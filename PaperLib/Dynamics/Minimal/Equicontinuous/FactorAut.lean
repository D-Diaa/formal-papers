module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Coalescence
public import PaperLib.Dynamics.Minimal.OpenFactor
public import PaperLib.Dynamics.Topological.Odometer.CanonicalForm

import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Dynamical Endomorphisms, Automorphisms, Maximal Equicontinuous Factors, and Odometer Symmetries

This module develops dynamical endomorphisms and automorphisms of discrete-time homeomorphism
systems $(X, T)$, Auslander coalescence and commutativity in the minimal equicontinuous setting,
proximal and almost one-to-one extensions, maximal equicontinuous factors (including universal
factorization across arbitrary target universes), factor homomorphisms on endomorphism and
automorphism groups with proximal injectivity, inverse-limit odometer automorphism groups, and
product minimality lifting across almost one-to-one extensions:

1. **Dynamical Endomorphisms & Automorphisms (`Dynamics.DynEnd`, `Dynamics.DynAut`)**:
   - `DynEnd T`: continuous surjective self-maps of $X$ commuting with $T$, forming a `Monoid`
     under composition and containing the shift powers `DynEnd.ofZPow T n`.
   - `DynAut T`: homeomorphisms of $X$ commuting with $T$, forming a `Group` under composition,
     injectively embedded into `DynEnd T` via `DynAut.toDynEnd`, and containing
     `DynAut.ofZPow T n`.
   - `Dynamics.IsCoalescentDyn T`: bijectivity of `DynAut.toDynEnd`, equivalent on compact
     Hausdorff spaces to every dynamical endomorphism being bijective.
2. **Minimal Equicontinuous Coalescence & Commutativity**:
   - `Dynamics.isCoalescentDyn_of_isMinimal_of_uniformEquicontinuous` and
     `Dynamics.DynEnd.comm_of_isMinimal_of_uniformEquicontinuous`.
3. **Proximal Extensions & Almost One-to-One Extensions**:
   - `Dynamics.IsProximalExtension` and `Topology.IsAlmostOneToOne.isProximalExtension`.
4. **Maximal Equicontinuous Factor**:
   - `Dynamics.IsMaximalEquicontinuousFactor`, the universe-free universal property
     `Dynamics.IsMaximalEquicontinuousFactor.factors_through`, and
     `Topology.IsAlmostOneToOne.isMaximalEquicontinuousFactor`.
5. **Factor Homomorphisms & Proximal Injectivity**:
   - `Dynamics.IsMaximalEquicontinuousFactor.liftEnd`, `Dynamics.DynEnd.factorHom`,
     `Dynamics.DynAut.factorHom`, `Dynamics.DynEnd.factorHom_injective_of_isProximalExtension`,
     and `Dynamics.DynAut.factorHom_injective_of_isProximalExtension`.
6. **Inverse-Limit Odometer Dynamics & Automorphisms (`Dynamics.InvLimOdometer`)**:
   - `InvLimOdometer.instUniformSpace`, `InvLimOdometer.instIsUniformAddGroup`,
     `InvLimOdometer.addOneHomeomorph`, `InvLimOdometer.isUniformEquicontinuous_addOne`,
     `InvLimOdometer.isMinimal_addOneHomeomorph`, `InvLimOdometer.dynEndEquiv`, and
     `InvLimOdometer.dynAutMulEquiv`.
7. **Minimal & Disjoint Product Lifting for Almost One-to-One Extensions**:
   - `Topology.IsAlmostOneToOne.prod`, `Dynamics.isMinimal_prodHomeomorph_of_isAlmostOneToOne`,
     and `Dynamics.areDisjoint_of_isAlmostOneToOne`.

## Main declarations

- `Dynamics.DynEnd`, `Dynamics.DynEnd.ofZPow`, `Dynamics.DynAut`, `Dynamics.DynAut.toDynEnd`,
  `Dynamics.DynAut.ofZPow`, `Dynamics.IsCoalescentDyn`,
  `Dynamics.isCoalescentDyn_iff_forall_bijective`: dynamical endomorphism monoid, automorphism
  group, and coalescence predicate.
- `Dynamics.isCoalescentDyn_of_isMinimal_of_uniformEquicontinuous`,
  `Dynamics.DynEnd.comm_of_isMinimal_of_uniformEquicontinuous`,
  `Dynamics.DynAut.comm_of_isMinimal_of_uniformEquicontinuous`: coalescence and commutativity of
  minimal uniformly equicontinuous homeomorphisms.
- `Dynamics.IsProximalExtension`, `Topology.IsAlmostOneToOne.isProximalExtension`: proximal
  extensions and proximality of minimal almost one-to-one extensions.
- `Dynamics.IsMaximalEquicontinuousFactor`,
  `Dynamics.IsMaximalEquicontinuousFactor.factors_through`,
  `Topology.IsAlmostOneToOne.isMaximalEquicontinuousFactor`: maximal equicontinuous factor
  predicate, universe-free factorization, and almost one-to-one characterization.
- `Dynamics.IsMaximalEquicontinuousFactor.liftEnd`, `Dynamics.DynEnd.factorHom`,
  `Dynamics.DynAut.factorHom`, `Dynamics.DynEnd.factorHom_injective_of_isProximalExtension`,
  `Dynamics.DynAut.factorHom_injective_of_isProximalExtension`: induced factor homomorphisms and
  injectivity on proximal extensions.
- `Dynamics.InvLimOdometer.instUniformSpace`, `Dynamics.InvLimOdometer.instIsUniformAddGroup`,
  `Dynamics.InvLimOdometer.addOneHomeomorph`,
  `Dynamics.InvLimOdometer.isUniformEquicontinuous_addOne`,
  `Dynamics.InvLimOdometer.isMinimal_addOneHomeomorph`, `Dynamics.InvLimOdometer.dynEndEquiv`,
  `Dynamics.InvLimOdometer.dynAutMulEquiv`: odometer equicontinuity, minimality, and endomorphism
  and automorphism group identifications.
- `Topology.IsAlmostOneToOne.prod`, `Dynamics.isMinimal_prodHomeomorph_of_isAlmostOneToOne`,
  `Dynamics.areDisjoint_of_isAlmostOneToOne`: product minimality and disjointness transfer across
  almost one-to-one extensions.
-/

public section

open Filter Function Set TopologicalSpace UniformSpace
open scoped Topology Uniformity Pointwise

universe u v w

/-! ### Section 1: Dynamical Endomorphisms and Automorphisms -/

namespace Dynamics

section EndAndAut

variable {X : Type*} [TopologicalSpace X]

/-- A *dynamical endomorphism* of a homeomorphism system $(X, T)$ is a continuous surjective
self-map $\varphi : X \to X$ that commutes with $T$. -/
structure DynEnd (T : X ≃ₜ X) where
  /-- The underlying self-map of $X$. -/
  toFun : X → X
  /-- Continuity of the underlying self-map. -/
  continuous_toFun : Continuous toFun
  /-- Surjectivity of the underlying self-map. -/
  surjective_toFun : Function.Surjective toFun
  /-- Commutation $\varphi \circ T = T \circ \varphi$ with the system homeomorphism. -/
  comm_toFun : Function.Semiconj toFun T T

instance {T : X ≃ₜ X} : FunLike (DynEnd T) X X where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `Dynamics.DynEnd`. -/
@[ext]
theorem DynEnd.ext {T : X ≃ₜ X} {f g : DynEnd T} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
lemma DynEnd.coe_mk {T : X ≃ₜ X} (f : X → X) (hc : Continuous f) (hs : Function.Surjective f)
    (hcomm : Function.Semiconj f T T) (x : X) :
    (⟨f, hc, hs, hcomm⟩ : DynEnd T) x = f x :=
  rfl

/-- Every dynamical endomorphism is continuous. -/
@[fun_prop]
theorem DynEnd.continuous {T : X ≃ₜ X} (f : DynEnd T) : Continuous f :=
  f.continuous_toFun

/-- Every dynamical endomorphism is surjective. -/
theorem DynEnd.surjective {T : X ≃ₜ X} (f : DynEnd T) : Function.Surjective f :=
  f.surjective_toFun

/-- Every dynamical endomorphism commutes with $T$. -/
theorem DynEnd.semiconj {T : X ≃ₜ X} (f : DynEnd T) : Function.Semiconj f T T :=
  f.comm_toFun

/-- Every dynamical endomorphism commutes with all integer powers $T^n$. -/
theorem DynEnd.semiconj_zpow {T : X ≃ₜ X} (f : DynEnd T) (n : ℤ) :
    Function.Semiconj f ⇑(T ^ n) ⇑(T ^ n) :=
  fun x ↦ Homeomorph.semiconj_zpow f.semiconj n x

instance {T : X ≃ₜ X} : Monoid (DynEnd T) where
  mul f g :=
    { toFun := f ∘ g
      continuous_toFun := f.continuous.comp g.continuous
      surjective_toFun := f.surjective.comp g.surjective
      comm_toFun := f.semiconj.comp_left g.semiconj }
  one :=
    { toFun := id
      continuous_toFun := continuous_id
      surjective_toFun := Function.surjective_id
      comm_toFun := Function.Semiconj.id_left }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp, grind =]
lemma DynEnd.one_apply {T : X ≃ₜ X} (x : X) : (1 : DynEnd T) x = x :=
  rfl

@[simp, grind =]
lemma DynEnd.mul_apply {T : X ≃ₜ X} (f g : DynEnd T) (x : X) : (f * g) x = f (g x) :=
  rfl

/-- The integer power $T^n$ regarded as a dynamical endomorphism of $(X, T)$. -/
@[expose]
def DynEnd.ofZPow (T : X ≃ₜ X) (n : ℤ) : DynEnd T where
  toFun := ⇑(T ^ n)
  continuous_toFun := (T ^ n).continuous
  surjective_toFun := (T ^ n).surjective
  comm_toFun x := by
    have hmul : (T ^ n) * T = T * (T ^ n) := by
      calc
        (T ^ n) * T = (T ^ n) * (T ^ (1 : ℤ)) := by rw [zpow_one]
        _ = T ^ (n + 1) := (zpow_add T n 1).symm
        _ = T ^ (1 + n) := by rw [add_comm]
        _ = (T ^ (1 : ℤ)) * (T ^ n) := zpow_add T 1 n
        _ = T * (T ^ n) := by rw [zpow_one]
    exact DFunLike.congr_fun hmul x

@[simp, grind =]
lemma DynEnd.ofZPow_apply (T : X ≃ₜ X) (n : ℤ) (x : X) : DynEnd.ofZPow T n x = (T ^ n) x :=
  rfl

/-- `DynEnd.ofZPow T 0` is the identity endomorphism. -/
theorem DynEnd.ofZPow_zero (T : X ≃ₜ X) : DynEnd.ofZPow T 0 = 1 := by
  ext x
  simp

/-- `DynEnd.ofZPow` turns integer addition into endomorphism composition. -/
theorem DynEnd.ofZPow_add (T : X ≃ₜ X) (m n : ℤ) :
    DynEnd.ofZPow T (m + n) = DynEnd.ofZPow T m * DynEnd.ofZPow T n := by
  ext x
  simp [zpow_add]

/-- A *dynamical automorphism* of a homeomorphism system $(X, T)$ is a homeomorphism of $X$
that commutes with $T$. -/
structure DynAut (T : X ≃ₜ X) where
  /-- The underlying homeomorphism of $X$. -/
  toHomeomorph : X ≃ₜ X
  /-- Commutation $\varphi \circ T = T \circ \varphi$ with the system homeomorphism. -/
  comm_toHomeomorph : Function.Semiconj toHomeomorph T T

instance {T : X ≃ₜ X} : EquivLike (DynAut T) X X where
  coe f := f.toHomeomorph
  inv f := f.toHomeomorph.symm
  left_inv f := f.toHomeomorph.left_inv
  right_inv f := f.toHomeomorph.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr
    exact Homeomorph.ext (congrFun h)

/-- Extensionality for `Dynamics.DynAut`. -/
@[ext]
theorem DynAut.ext {T : X ≃ₜ X} {f g : DynAut T} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
lemma DynAut.coe_toHomeomorph {T : X ≃ₜ X} (f : DynAut T) :
    (f.toHomeomorph : X → X) = f :=
  rfl

/-- Every dynamical automorphism is continuous. -/
@[fun_prop]
theorem DynAut.continuous {T : X ≃ₜ X} (f : DynAut T) : Continuous f :=
  f.toHomeomorph.continuous

/-- Every dynamical automorphism is bijective. -/
theorem DynAut.bijective {T : X ≃ₜ X} (f : DynAut T) : Function.Bijective f :=
  f.toHomeomorph.bijective

/-- Every dynamical automorphism commutes with $T$. -/
theorem DynAut.semiconj {T : X ≃ₜ X} (f : DynAut T) : Function.Semiconj f T T :=
  f.comm_toHomeomorph

/-- Every dynamical automorphism commutes with all integer powers $T^n$. -/
theorem DynAut.semiconj_zpow {T : X ≃ₜ X} (f : DynAut T) (n : ℤ) :
    Function.Semiconj f ⇑(T ^ n) ⇑(T ^ n) :=
  fun x ↦ Homeomorph.semiconj_zpow f.semiconj n x

instance {T : X ≃ₜ X} : Group (DynAut T) where
  mul f g :=
    { toHomeomorph := g.toHomeomorph.trans f.toHomeomorph
      comm_toHomeomorph := f.semiconj.comp_left g.semiconj }
  one :=
    { toHomeomorph := Homeomorph.refl X
      comm_toHomeomorph := Function.Semiconj.id_left }
  inv f :=
    { toHomeomorph := f.toHomeomorph.symm
      comm_toHomeomorph := fun x ↦ by
        apply f.toHomeomorph.injective
        have hcomm : f.toHomeomorph (T (f.toHomeomorph.symm x)) =
            T (f.toHomeomorph (f.toHomeomorph.symm x)) :=
          f.semiconj (f.toHomeomorph.symm x)
        rw [f.toHomeomorph.apply_symm_apply, hcomm, f.toHomeomorph.apply_symm_apply] }
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel f := by
    ext x
    exact f.toHomeomorph.symm_apply_apply x

@[simp, grind =]
lemma DynAut.one_apply {T : X ≃ₜ X} (x : X) : (1 : DynAut T) x = x :=
  rfl

@[simp, grind =]
lemma DynAut.mul_apply {T : X ≃ₜ X} (f g : DynAut T) (x : X) : (f * g) x = f (g x) :=
  rfl

@[simp, grind =]
lemma DynAut.inv_apply {T : X ≃ₜ X} (f : DynAut T) (x : X) :
    (f⁻¹ : DynAut T) x = f.toHomeomorph.symm x :=
  rfl

/-- Canonical monoid homomorphism embedding dynamical automorphisms into dynamical endomorphisms.
-/
@[expose]
def DynAut.toDynEnd {T : X ≃ₜ X} : DynAut T →* DynEnd T where
  toFun f :=
    { toFun := f
      continuous_toFun := f.continuous
      surjective_toFun := f.bijective.surjective
      comm_toFun := f.semiconj }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma DynAut.coe_toDynEnd {T : X ≃ₜ X} (f : DynAut T) : (f.toDynEnd : X → X) = f :=
  rfl

/-- `DynAut.toDynEnd` is injective. -/
theorem DynAut.toDynEnd_injective {T : X ≃ₜ X} :
    Function.Injective (DynAut.toDynEnd (T := T)) :=
  fun _ _ h ↦ DynAut.ext fun x ↦ DFunLike.congr_fun h x

/-- The integer power $T^n$ regarded as a dynamical automorphism of $(X, T)$. -/
@[expose]
def DynAut.ofZPow (T : X ≃ₜ X) (n : ℤ) : DynAut T where
  toHomeomorph := T ^ n
  comm_toHomeomorph x := (DynEnd.ofZPow T n).semiconj x

@[simp, grind =]
lemma DynAut.ofZPow_apply (T : X ≃ₜ X) (n : ℤ) (x : X) : DynAut.ofZPow T n x = (T ^ n) x :=
  rfl

@[simp, grind =]
lemma DynAut.toDynEnd_ofZPow (T : X ≃ₜ X) (n : ℤ) :
    (DynAut.ofZPow T n).toDynEnd = DynEnd.ofZPow T n :=
  rfl

/-- A homeomorphism system $(X, T)$ is *coalescent* if every dynamical endomorphism of $(X, T)$
comes from a unique dynamical automorphism, i.e., `DynAut.toDynEnd` is bijective. -/
@[expose]
def IsCoalescentDyn (T : X ≃ₜ X) : Prop :=
  Function.Bijective (DynAut.toDynEnd (T := T))

/-- Definitional unfolding of `Dynamics.IsCoalescentDyn`. -/
lemma isCoalescentDyn_def (T : X ≃ₜ X) :
    IsCoalescentDyn T = Function.Bijective (DynAut.toDynEnd (T := T)) :=
  rfl

/-- Characterization of `Dynamics.IsCoalescentDyn`. -/
@[simp, grind =]
lemma isCoalescentDyn_iff (T : X ≃ₜ X) :
    IsCoalescentDyn T ↔ Function.Bijective (DynAut.toDynEnd (T := T)) :=
  Iff.rfl

/-- On a compact Hausdorff space, $(X, T)$ is coalescent if and only if every dynamical
endomorphism of $(X, T)$ is bijective. -/
theorem isCoalescentDyn_iff_forall_bijective [CompactSpace X] [T2Space X] (T : X ≃ₜ X) :
    IsCoalescentDyn T ↔ ∀ φ : DynEnd T, Function.Bijective φ := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ⟨DynAut.toDynEnd_injective, fun φ ↦ ?_⟩⟩
  · obtain ⟨ψ, rfl⟩ := h.surjective φ
    exact ψ.bijective
  · let e : X ≃ₜ X :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ (h φ)) φ.continuous
    refine ⟨⟨e, fun x ↦ φ.semiconj x⟩, ?_⟩
    ext x
    rfl

end EndAndAut

/-! ### Section 2: Coalescence and Commutativity of Minimal Equicontinuous Systems -/

section MinimalEquicontinuousEnd

variable {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]

/-- Every minimal uniformly equicontinuous homeomorphism on a compact Hausdorff uniform space is
coalescent (`Dynamics.IsCoalescentDyn`). -/
theorem isCoalescentDyn_of_isMinimal_of_uniformEquicontinuous {T : X ≃ₜ X} (hmin : T.IsMinimal)
    (h_ue : UniformEquicontinuous (fun k : ℤ ↦ ⇑(T ^ k))) :
    IsCoalescentDyn T := by
  rw [isCoalescentDyn_iff_forall_bijective]
  intro φ
  let instAct : AddAction ℤ X := T.flow.toAddAction
  have instMin : @AddAction.IsMinimal ℤ X _ _ instAct := hmin
  have instUE : @AddAction.IsUniformEquicontinuous ℤ X _ instAct.toVAdd := ⟨h_ue⟩
  exact @AddAction.bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous
    ℤ X _ _ _ _ instAct instMin instUE φ φ.continuous fun k x ↦ φ.semiconj_zpow k x

/-- Any two dynamical endomorphisms of a minimal uniformly equicontinuous homeomorphism on a
compact Hausdorff uniform space commute. -/
theorem DynEnd.comm_of_isMinimal_of_uniformEquicontinuous {T : X ≃ₜ X} (hmin : T.IsMinimal)
    (h_ue : UniformEquicontinuous (fun k : ℤ ↦ ⇑(T ^ k))) (φ ψ : DynEnd T) :
    φ * ψ = ψ * φ := by
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    let instAct : AddAction ℤ X := T.flow.toAddAction
    have : @AddAction.IsMinimal ℤ X _ _ instAct := hmin
    have : @AddAction.IsUniformEquicontinuous ℤ X _ instAct.toVAdd := ⟨h_ue⟩
    have : MulAction.IsMinimal (Multiplicative ℤ) X :=
      MulAction.isMinimal_multiplicative_iff.mpr inferInstance
    obtain ⟨p, hp, -⟩ := MulAction.EllisSemigroup.existsUnique_eq_of_equivariant
      (G := Multiplicative ℤ) φ.continuous fun g x ↦ φ.semiconj_zpow (Multiplicative.toAdd g) x
    obtain ⟨q, hq, -⟩ := MulAction.EllisSemigroup.existsUnique_eq_of_equivariant
      (G := Multiplicative ℤ) ψ.continuous fun g x ↦ ψ.semiconj_zpow (Multiplicative.toAdd g) x
    ext x
    calc
      (φ * ψ) x = φ (ψ x) := rfl
      _ = p (q x) := by rw [hq x, hp (q x)]
      _ = (p * q) x := rfl
      _ = (q * p) x := by rw [MulAction.EllisSemigroup.mul_comm]
      _ = q (p x) := rfl
      _ = ψ (φ x) := by rw [hp x, hq (p x)]
      _ = (ψ * φ) x := rfl
  · rw [not_nonempty_iff] at hne
    ext x
    exact hne.elim x

/-- Any two dynamical automorphisms of a minimal uniformly equicontinuous homeomorphism on a
compact Hausdorff uniform space commute. -/
theorem DynAut.comm_of_isMinimal_of_uniformEquicontinuous {T : X ≃ₜ X} (hmin : T.IsMinimal)
    (h_ue : UniformEquicontinuous (fun k : ℤ ↦ ⇑(T ^ k))) (φ ψ : DynAut T) :
    φ * ψ = ψ * φ := by
  apply DynAut.toDynEnd_injective
  rw [map_mul, map_mul]
  exact DynEnd.comm_of_isMinimal_of_uniformEquicontinuous hmin h_ue φ.toDynEnd ψ.toDynEnd

end MinimalEquicontinuousEnd

/-! ### Section 3: Proximal Extensions and Almost One-to-One Extensions -/

section ProximalExtensions

/-- A factor map $\pi : (X, T) \to (Y, S)$ from a uniform space $X$ to a topological space $Y$ is a
*proximal extension* if $\pi$ is continuous, surjective, semiconjugate, and every fiber pair
$\pi(x_1) = \pi(x_2)$ is proximal under the $\mathbb{Z}$-action of $T$. -/
@[expose]
def IsProximalExtension {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    (T : X ≃ₜ X) (S : Y ≃ₜ Y) (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T S ∧
    ∀ x₁ x₂ : X, π x₁ = π x₂ → @AddAction.Proximal ℤ X _ T.flow.toAddAction.toVAdd x₁ x₂

/-- Definitional unfolding of `Dynamics.IsProximalExtension`. -/
lemma isProximalExtension_def {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    (T : X ≃ₜ X) (S : Y ≃ₜ Y) (π : X → Y) :
    IsProximalExtension T S π =
      (Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T S ∧
        ∀ x₁ x₂ : X, π x₁ = π x₂ → @AddAction.Proximal ℤ X _ T.flow.toAddAction.toVAdd x₁ x₂) :=
  rfl

/-- Characterization of `Dynamics.IsProximalExtension`. -/
@[simp, grind =]
lemma isProximalExtension_iff {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} :
    IsProximalExtension T S π ↔
      Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T S ∧
        ∀ x₁ x₂ : X, π x₁ = π x₂ → @AddAction.Proximal ℤ X _ T.flow.toAddAction.toVAdd x₁ x₂ :=
  Iff.rfl

/-- A proximal extension map is continuous. -/
theorem IsProximalExtension.continuous {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} (h : IsProximalExtension T S π) : Continuous π :=
  h.1

/-- A proximal extension map is surjective. -/
theorem IsProximalExtension.surjective {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} (h : IsProximalExtension T S π) :
    Function.Surjective π :=
  h.2.1

/-- A proximal extension map semiconjugates $T$ to $S$. -/
theorem IsProximalExtension.semiconj {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} (h : IsProximalExtension T S π) :
    Function.Semiconj π T S :=
  h.2.2.1

/-- Points in the same fiber of a proximal extension are proximal under $T$. -/
theorem IsProximalExtension.proximal {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} (h : IsProximalExtension T S π) {x₁ x₂ : X}
    (hπ : π x₁ = π x₂) :
    @AddAction.Proximal ℤ X _ T.flow.toAddAction.toVAdd x₁ x₂ :=
  h.2.2.2 x₁ x₂ hπ

end ProximalExtensions

end Dynamics

namespace Topology

/-- Every almost one-to-one factor map out of a minimal compact Hausdorff system onto a Hausdorff
system is a proximal extension. -/
theorem IsAlmostOneToOne.isProximalExtension {X Y : Type*} [UniformSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (hmin : T.IsMinimal) (hsemi : Function.Semiconj π T S) (hπ : IsAlmostOneToOne π) :
    Dynamics.IsProximalExtension T S π := by
  refine ⟨hπ.continuous, hπ.surjective, hsemi, fun x₁ x₂ hπx ↦ ?_⟩
  let _ : AddAction ℤ X := T.flow.toAddAction
  rw [AddAction.proximal_iff_exists_mem_closure_orbit_diagonal]
  let K : Set (X × X) := closure (AddAction.orbit ℤ (x₁, x₂))
  have hKne : K.Nonempty := ⟨(x₁, x₂), subset_closure (AddAction.mem_orbit_self (x₁, x₂))⟩
  have hKcl : IsClosed K := isClosed_closure
  have hKcpt : IsCompact K := hKcl.isCompact
  have hKinv : ∀ n : ℤ, n +ᵥ K ⊆ K := by
    intro n
    have hcont : Continuous fun p : X × X ↦ n +ᵥ p :=
      ((T ^ n).continuous.comp continuous_fst).prodMk ((T ^ n).continuous.comp continuous_snd)
    have horb_inv : AddAction.orbit ℤ (x₁, x₂) ⊆ (fun p : X × X ↦ n +ᵥ p) ⁻¹' K := by
      rintro _ ⟨m, rfl⟩
      refine subset_closure ⟨n + m, ?_⟩
      dsimp only
      rw [add_vadd]
    rintro _ ⟨p, hpK, rfl⟩
    exact closure_minimal horb_inv (hKcl.preimage hcont) hpK
  obtain ⟨M, hMK, hMmin⟩ :=
    AddAction.exists_isMinimalSet_of_isCompact_isClosed hKne hKcpt hKcl hKinv
  have hMmin' : AddAction.IsMinimalSet ℤ M := hMmin
  have hM_eq : ∀ p : X × X, p ∈ M → π p.1 = π p.2 := by
    have hcl_eq : IsClosed {p : X × X | π p.1 = π p.2} :=
      isClosed_eq (hπ.continuous.comp continuous_fst) (hπ.continuous.comp continuous_snd)
    have horb_eq : AddAction.orbit ℤ (x₁, x₂) ⊆ {p : X × X | π p.1 = π p.2} := by
      rintro _ ⟨n, rfl⟩
      change π ((T ^ n) x₁) = π ((T ^ n) x₂)
      rw [Homeomorph.semiconj_zpow hsemi n x₁, Homeomorph.semiconj_zpow hsemi n x₂, hπx]
    exact fun p hpM ↦ closure_minimal horb_eq hcl_eq (hMK hpM)
  have hfst_cl : IsClosed (Prod.fst '' M) :=
    (hMmin'.isClosed.isCompact.image continuous_fst).isClosed
  have hfst_ne : (Prod.fst '' M).Nonempty := hMmin'.nonempty.image Prod.fst
  have hfst_inv : ∀ n : ℤ, n +ᵥ (Prod.fst '' M) ⊆ Prod.fst '' M := by
    rintro n _ ⟨_, ⟨p, hpM, rfl⟩, rfl⟩
    exact ⟨n +ᵥ p, hMmin'.2.2.1 n ⟨p, hpM, rfl⟩, rfl⟩
  have hfst_univ : Prod.fst '' M = Set.univ := by
    have : ContinuousConstVAdd ℤ X := ⟨fun k ↦ (T ^ k).continuous⟩
    have hmin_X : AddAction.IsMinimal ℤ X := hmin
    have huniv_min : AddAction.IsMinimalSet ℤ (Set.univ : Set X) :=
      AddAction.isMinimalSet_univ_iff.mpr ⟨⟨x₁⟩, hmin_X⟩
    exact huniv_min.eq_of_subset (Set.subset_univ _) hfst_ne hfst_cl hfst_inv
  have : Nonempty X := ⟨x₁⟩
  rcases hπ.2.2 with ⟨Ω, hΩ_dense, _, hΩ_fib⟩
  obtain ⟨z₁, hz₁Ω⟩ := hΩ_dense.nonempty
  obtain ⟨⟨w₁, z₂⟩, hwM, hw₁⟩ : z₁ ∈ Prod.fst '' M := hfst_univ.symm ▸ Set.mem_univ z₁
  change w₁ = z₁ at hw₁
  rw [hw₁] at hwM
  have hz_eq : z₂ = z₁ := by
    have hmem : z₂ ∈ π ⁻¹' {π z₁} := (hM_eq (z₁, z₂) hwM).symm
    rw [hΩ_fib z₁ hz₁Ω, Set.mem_singleton_iff] at hmem
    exact hmem
  exact ⟨z₁, hMK (hz_eq ▸ hwM)⟩

end Topology

/-! ### Section 4: Maximal Equicontinuous Factor -/

section MaximalEquicontinuousFactor

namespace Dynamics

/-- A factor map $\pi : (X, T) \to (Y, S)$ between uniform homeomorphism systems is a
*maximal equicontinuous factor* if $(Y, S)$ is uniformly equicontinuous and every continuous
surjective semiconjugacy $q : (X, T) \to (Z, R)$ onto a compact Hausdorff uniformly equicontinuous
system (in the universe of $X$) factors uniquely through $\pi$. -/
@[expose]
def IsMaximalEquicontinuousFactor {X : Type u} {Y : Type v} [UniformSpace X] [UniformSpace Y]
    (T : X ≃ₜ X) (S : Y ≃ₜ Y) (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T S ∧
    UniformEquicontinuous (fun k : ℤ ↦ ⇑(S ^ k)) ∧
    ∀ {Z : Type u} [UniformSpace Z] [CompactSpace Z] [T2Space Z] (R : Z ≃ₜ Z) (q : X → Z),
      Continuous q → Function.Surjective q → Function.Semiconj q T R →
      UniformEquicontinuous (fun k : ℤ ↦ ⇑(R ^ k)) →
      ∃! ψ : Y → Z, Continuous ψ ∧ Function.Semiconj ψ S R ∧ ψ ∘ π = q

/-- Definitional unfolding of `Dynamics.IsMaximalEquicontinuousFactor`. -/
lemma isMaximalEquicontinuousFactor_def {X : Type u} {Y : Type v}
    [UniformSpace X] [UniformSpace Y] (T : X ≃ₜ X) (S : Y ≃ₜ Y) (π : X → Y) :
    IsMaximalEquicontinuousFactor T S π =
      (Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T S ∧
        UniformEquicontinuous (fun k : ℤ ↦ ⇑(S ^ k)) ∧
        ∀ {Z : Type u} [UniformSpace Z] [CompactSpace Z] [T2Space Z] (R : Z ≃ₜ Z) (q : X → Z),
          Continuous q → Function.Surjective q → Function.Semiconj q T R →
          UniformEquicontinuous (fun k : ℤ ↦ ⇑(R ^ k)) →
          ∃! ψ : Y → Z, Continuous ψ ∧ Function.Semiconj ψ S R ∧ ψ ∘ π = q) :=
  rfl

/-- Characterization of `Dynamics.IsMaximalEquicontinuousFactor`. -/
@[simp, grind =]
lemma isMaximalEquicontinuousFactor_iff {X : Type u} {Y : Type v}
    [UniformSpace X] [UniformSpace Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} :
    IsMaximalEquicontinuousFactor T S π ↔
      Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T S ∧
        UniformEquicontinuous (fun k : ℤ ↦ ⇑(S ^ k)) ∧
        ∀ {Z : Type u} [UniformSpace Z] [CompactSpace Z] [T2Space Z] (R : Z ≃ₜ Z) (q : X → Z),
          Continuous q → Function.Surjective q → Function.Semiconj q T R →
          UniformEquicontinuous (fun k : ℤ ↦ ⇑(R ^ k)) →
          ∃! ψ : Y → Z, Continuous ψ ∧ Function.Semiconj ψ S R ∧ ψ ∘ π = q :=
  Iff.rfl

/-- A maximal equicontinuous factor map is continuous. -/
theorem IsMaximalEquicontinuousFactor.continuous {X : Type u} {Y : Type v}
    [UniformSpace X] [UniformSpace Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (h : IsMaximalEquicontinuousFactor T S π) : Continuous π :=
  h.1

/-- A maximal equicontinuous factor map is surjective. -/
theorem IsMaximalEquicontinuousFactor.surjective {X : Type u} {Y : Type v}
    [UniformSpace X] [UniformSpace Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (h : IsMaximalEquicontinuousFactor T S π) : Function.Surjective π :=
  h.2.1

/-- A maximal equicontinuous factor map semiconjugates $T$ to $S$. -/
theorem IsMaximalEquicontinuousFactor.semiconj {X : Type u} {Y : Type v}
    [UniformSpace X] [UniformSpace Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (h : IsMaximalEquicontinuousFactor T S π) : Function.Semiconj π T S :=
  h.2.2.1

/-- The target of a maximal equicontinuous factor is uniformly equicontinuous. -/
theorem IsMaximalEquicontinuousFactor.uniformEquicontinuous {X : Type u} {Y : Type v}
    [UniformSpace X] [UniformSpace Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}
    (h : IsMaximalEquicontinuousFactor T S π) :
    UniformEquicontinuous (fun k : ℤ ↦ ⇑(S ^ k)) :=
  h.2.2.2.1

/-- **Universe-Free Universal Property of the Maximal Equicontinuous Factor**: if $X$ is compact,
any continuous surjective semiconjugacy $q : (X, T) \to (Z, R)$ onto a Hausdorff uniformly
equicontinuous system in *any* universe $w$ factors uniquely through $\pi$. -/
theorem IsMaximalEquicontinuousFactor.factors_through {X : Type u} {Y : Type v} {Z : Type w}
    [UniformSpace X] [CompactSpace X] [UniformSpace Y] [UniformSpace Z]
    [T2Space Z] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {R : Z ≃ₜ Z} {π : X → Y}
    (hmef : IsMaximalEquicontinuousFactor T S π) {q : X → Z} (hqc : Continuous q)
    (hqs : Function.Surjective q) (hqsemi : Function.Semiconj q T R)
    (hq_ue : UniformEquicontinuous (fun k : ℤ ↦ ⇑(R ^ k))) :
    ∃! ψ : Y → Z, Continuous ψ ∧ Function.Semiconj ψ S R ∧ ψ ∘ π = q := by
  let Z' := Quotient (Setoid.ker q)
  let i : Z' → Z := Quotient.lift q fun _ _ h ↦ h
  have hi_cont : Continuous i := continuous_quot_lift _ hqc
  have hi_bij : Function.Bijective i :=
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun _ _ h ↦ Quotient.sound h) hab,
      fun z ↦ let ⟨x, hx⟩ := hqs z; ⟨Quotient.mk _ x, hx⟩⟩
  let e : Z' ≃ₜ Z := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective i hi_bij) hi_cont
  let instU : UniformSpace Z' := UniformSpace.comap e ‹UniformSpace Z›
  have htop_eq : (inferInstance : TopologicalSpace Z') = instU.toTopologicalSpace :=
    e.isInducing.eq_induced
  let instU' : UniformSpace Z' := instU.replaceTopology htop_eq
  have he_unif : @IsUniformInducing Z' Z instU' ‹UniformSpace Z› e := ⟨rfl⟩
  have hT2' : T2Space Z' := e.symm.t2Space
  let R' : Z' ≃ₜ Z' := (e.trans R).trans e.symm
  have hR'_apply : ∀ z' : Z', R' z' = e.symm (R (e z')) := fun _ ↦ rfl
  have hR'_zpow : ∀ (k : ℤ) (z' : Z'), (R' ^ k) z' = e.symm ((R ^ k) (e z')) := by
    intro k z'
    have hsemi_e : Function.Semiconj e.symm R R' := fun z ↦ by
      simp [R']
    have hstep := Homeomorph.semiconj_zpow hsemi_e k (e z')
    rw [e.symm_apply_apply] at hstep
    exact hstep.symm
  let q' : X → Z' := fun x ↦ e.symm (q x)
  have hq'_cont : Continuous q' := e.symm.continuous.comp hqc
  have hq'_surj : Function.Surjective q' := e.symm.surjective.comp hqs
  have hq'_semi : Function.Semiconj q' T R' := fun x ↦ by
    simp [q', hR'_apply, hqsemi x]
  have hq'_ue : @UniformEquicontinuous ℤ Z' Z' instU' instU' (fun k : ℤ ↦ ⇑(R' ^ k)) := by
    intro V hV
    rw [← he_unif.comap_uniformity, Filter.mem_comap] at hV
    rcases hV with ⟨W, hW, hWV⟩
    rw [← he_unif.comap_uniformity]
    refine Filter.mem_comap.mpr
      ⟨{p : Z × Z | ∀ k : ℤ, ((R ^ k) p.1, (R ^ k) p.2) ∈ W}, hq_ue W hW, ?_⟩
    rintro ⟨z₁', z₂'⟩ hz k
    apply hWV
    change (e ((R' ^ k) z₁'), e ((R' ^ k) z₂')) ∈ W
    rw [hR'_zpow, hR'_zpow, e.apply_symm_apply, e.apply_symm_apply]
    exact hz k
  obtain ⟨ψ', ⟨hψ'c, hψ'semi, hψ'comp⟩, hψ'uniq⟩ :=
    @hmef.2.2.2.2 Z' instU' inferInstance hT2' R' q' hq'_cont hq'_surj hq'_semi hq'_ue
  refine ⟨e ∘ ψ', ⟨e.continuous.comp hψ'c, fun y ↦ ?_, ?_⟩, fun ψ ⟨hψc, hψsemi, hψcomp⟩ ↦ ?_⟩
  · change e (ψ' (S y)) = R (e (ψ' y))
    rw [hψ'semi y, hR'_apply, e.apply_symm_apply]
  · ext x
    have hx := congrFun hψ'comp x
    change ψ' (π x) = e.symm (q x) at hx
    change e (ψ' (π x)) = q x
    rw [hx, e.apply_symm_apply]
  · have hsub : e.symm ∘ ψ = ψ' := by
      refine hψ'uniq (e.symm ∘ ψ) ⟨e.symm.continuous.comp hψc, fun y ↦ ?_, ?_⟩
      · change e.symm (ψ (S y)) = R' (e.symm (ψ y))
        rw [hψsemi y, hR'_apply, e.apply_symm_apply]
      · ext x
        have hx := congrFun hψcomp x
        change ψ (π x) = q x at hx
        change e.symm (ψ (π x)) = e.symm (q x)
        rw [hx]
    ext y
    have hy := congrFun hsub y
    change e.symm (ψ y) = ψ' y at hy
    change ψ y = e (ψ' y)
    rw [← hy, e.apply_symm_apply]

end Dynamics

namespace Topology

/-- **Maximal Equicontinuous Factor Property of Almost One-to-One Equicontinuous Extensions**:
if $(X, T)$ is minimal compact Hausdorff, $(Y, S)$ is a Hausdorff uniformly equicontinuous system,
and $\pi : (X, T) \to (Y, S)$ is an almost one-to-one factor map, then $(Y, S)$ is the maximal
equicontinuous factor of $(X, T)$. -/
theorem IsAlmostOneToOne.isMaximalEquicontinuousFactor {X : Type u} {Y : Type v}
    [UniformSpace X] [CompactSpace X] [T2Space X] [UniformSpace Y] [T2Space Y]
    {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y} (hmin : T.IsMinimal)
    (hsemi : Function.Semiconj π T S) (hπ : IsAlmostOneToOne π)
    (hS_ue : UniformEquicontinuous (fun k : ℤ ↦ ⇑(S ^ k))) :
    Dynamics.IsMaximalEquicontinuousFactor T S π := by
  have hprox : Dynamics.IsProximalExtension T S π := hπ.isProximalExtension hmin hsemi
  refine ⟨hπ.continuous, hπ.surjective, hsemi, hS_ue, ?_⟩
  intro Z _ _ _ R q hqc hqs hqsemi hq_ue
  have hq_uc : UniformContinuous q := CompactSpace.uniformContinuous_of_continuous hqc
  let instActX : AddAction ℤ X := T.flow.toAddAction
  let instActZ : AddAction ℤ Z := R.flow.toAddAction
  have hdistZ : @AddAction.IsDistal ℤ Z _ instActZ.toVAdd :=
    @AddAction.IsUniformEquicontinuous.isDistal ℤ Z _ _ _ instActZ ⟨hq_ue⟩
  have hfib_eq : ∀ x₁ x₂ : X, π x₁ = π x₂ → q x₁ = q x₂ := by
    intro x₁ x₂ hπx
    have hpx : @AddAction.Proximal ℤ X _ instActX.toVAdd x₁ x₂ := hprox.proximal hπx
    have hpz : @AddAction.Proximal ℤ Z _ instActZ.toVAdd (q x₁) (q x₂) :=
      @AddAction.Proximal.map_of_uniformContinuous ℤ ℤ X Z _ _ instActX.toVAdd instActZ.toVAdd
        id q hq_uc (fun k x ↦ Homeomorph.semiconj_zpow hqsemi k x) x₁ x₂ hpx
    exact @AddAction.IsDistal.eq_of_proximal ℤ Z _ instActZ.toVAdd hdistZ (q x₁) (q x₂) hpz
  let ψ : Y → Z := fun y ↦ q (Function.surjInv hπ.surjective y)
  have hψcomp : ψ ∘ π = q := by
    ext x
    exact hfib_eq _ _ (Function.surjInv_eq hπ.surjective (π x))
  have hψc : Continuous ψ := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : ψ ⁻¹' F = π '' (q ⁻¹' F) := by
      ext y
      constructor
      · intro hy
        exact ⟨Function.surjInv hπ.surjective y, hy, Function.surjInv_eq hπ.surjective y⟩
      · rintro ⟨x, hxF, rfl⟩
        have hcomp := congrFun hψcomp x
        change ψ (π x) = q x at hcomp
        rw [Set.mem_preimage, hcomp]
        exact hxF
    rw [hpre]
    exact ((hF.preimage hqc).isCompact.image hπ.continuous).isClosed
  have hψsemi : Function.Semiconj ψ S R := by
    intro y
    obtain ⟨x, rfl⟩ := hπ.surjective y
    have hx₁ : ψ (π x) = q x := congrFun hψcomp x
    have hx₂ : ψ (π (T x)) = q (T x) := congrFun hψcomp (T x)
    rw [← hsemi x, hx₂, hqsemi x, hx₁]
  refine ⟨ψ, ⟨hψc, hψsemi, hψcomp⟩, fun ψ' ⟨_, _, hψ'comp⟩ ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hπ.surjective y
  exact (congrFun hψ'comp x).trans (congrFun hψcomp x).symm

end Topology

end MaximalEquicontinuousFactor

/-! ### Section 5: Factor Homomorphisms and Proximal Injectivity -/

section FactorHomomorphisms

namespace Dynamics

section FactorHomDefs

variable {X : Type u} {Y : Type v} [UniformSpace X] [CompactSpace X] [UniformSpace Y]
  [T2Space Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}

private lemma existsUnique_liftEnd_spec (hmef : IsMaximalEquicontinuousFactor T S π)
    (φ : DynEnd T) :
    ∃! ψ : Y → Y, Continuous ψ ∧ Function.Semiconj ψ S S ∧ ψ ∘ π = π ∘ φ :=
  hmef.factors_through (hmef.continuous.comp φ.continuous) (hmef.surjective.comp φ.surjective)
    (hmef.semiconj.comp_left φ.semiconj) hmef.uniformEquicontinuous

/-- Unique endomorphism on the maximal equicontinuous factor $(Y, S)$ induced by a dynamical
endomorphism $\varphi$ of $(X, T)$. -/
noncomputable def IsMaximalEquicontinuousFactor.liftEnd
    (hmef : IsMaximalEquicontinuousFactor T S π) (φ : DynEnd T) : DynEnd S where
  toFun := Classical.choose (existsUnique_liftEnd_spec hmef φ)
  continuous_toFun := (Classical.choose_spec (existsUnique_liftEnd_spec hmef φ)).1.1
  surjective_toFun := by
    have hcomp : Classical.choose (existsUnique_liftEnd_spec hmef φ) ∘ π = π ∘ φ :=
      (Classical.choose_spec (existsUnique_liftEnd_spec hmef φ)).1.2.2
    have hsurj : Function.Surjective (π ∘ φ) := hmef.surjective.comp φ.surjective
    rw [← hcomp] at hsurj
    exact hsurj.of_comp
  comm_toFun := (Classical.choose_spec (existsUnique_liftEnd_spec hmef φ)).1.2.1

/-- Equivariance $\pi_*(\varphi)(\pi(x)) = \pi(\varphi(x))$ of
`Dynamics.IsMaximalEquicontinuousFactor.liftEnd`. -/
theorem IsMaximalEquicontinuousFactor.liftEnd_apply
    (hmef : IsMaximalEquicontinuousFactor T S π) (φ : DynEnd T) (x : X) :
    hmef.liftEnd φ (π x) = π (φ x) :=
  congrFun (Classical.choose_spec (existsUnique_liftEnd_spec hmef φ)).1.2.2 x

private lemma liftEnd_unique (hmef : IsMaximalEquicontinuousFactor T S π) (φ : DynEnd T)
    (ψ : Y → Y) (hψc : Continuous ψ) (hψs : Function.Semiconj ψ S S) (hcomp : ψ ∘ π = π ∘ φ) :
    ψ = hmef.liftEnd φ :=
  (Classical.choose_spec (existsUnique_liftEnd_spec hmef φ)).2 ψ ⟨hψc, hψs, hcomp⟩

/-- Induced monoid homomorphism `DynEnd T →* DynEnd S` onto the maximal equicontinuous factor. -/
noncomputable def DynEnd.factorHom (hmef : IsMaximalEquicontinuousFactor T S π) :
    DynEnd T →* DynEnd S where
  toFun := hmef.liftEnd
  map_one' := by
    have huniq := liftEnd_unique hmef 1 id continuous_id Function.Semiconj.id_left rfl
    ext y
    exact (congrFun huniq y).symm
  map_mul' φ₁ φ₂ := by
    have hcomp : (hmef.liftEnd φ₁ * hmef.liftEnd φ₂) ∘ π = π ∘ (φ₁ * φ₂) := by
      ext x
      simp [IsMaximalEquicontinuousFactor.liftEnd_apply]
    have huniq := liftEnd_unique hmef (φ₁ * φ₂) (hmef.liftEnd φ₁ * hmef.liftEnd φ₂)
      (hmef.liftEnd φ₁ * hmef.liftEnd φ₂).continuous
      (hmef.liftEnd φ₁ * hmef.liftEnd φ₂).semiconj hcomp
    ext y
    exact (congrFun huniq y).symm

/-- Equivariance `DynEnd.factorHom hmef φ (π x) = π (φ x)`. -/
theorem DynEnd.factorHom_apply (hmef : IsMaximalEquicontinuousFactor T S π)
    (φ : DynEnd T) (x : X) :
    DynEnd.factorHom hmef φ (π x) = π (φ x) :=
  hmef.liftEnd_apply φ x

/-- Induced group homomorphism `DynAut T →* DynAut S` onto the maximal equicontinuous factor. -/
noncomputable def DynAut.factorHom (hmef : IsMaximalEquicontinuousFactor T S π) :
    DynAut T →* DynAut S where
  toFun φ :=
    { toHomeomorph :=
        { toFun := DynEnd.factorHom hmef φ.toDynEnd
          invFun := DynEnd.factorHom hmef φ⁻¹.toDynEnd
          left_inv y := by
            change (DynEnd.factorHom hmef φ⁻¹.toDynEnd * DynEnd.factorHom hmef φ.toDynEnd) y = y
            rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, DynEnd.one_apply]
          right_inv y := by
            change (DynEnd.factorHom hmef φ.toDynEnd * DynEnd.factorHom hmef φ⁻¹.toDynEnd) y = y
            rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, DynEnd.one_apply]
          continuous_toFun := (DynEnd.factorHom hmef φ.toDynEnd).continuous
          continuous_invFun := (DynEnd.factorHom hmef φ⁻¹.toDynEnd).continuous }
      comm_toHomeomorph := (DynEnd.factorHom hmef φ.toDynEnd).semiconj }
  map_one' := by
    ext y
    exact congrFun (congrArg DFunLike.coe (map_one (DynEnd.factorHom hmef))) y
  map_mul' φ₁ φ₂ := by
    ext y
    exact congrFun
      (congrArg DFunLike.coe (map_mul (DynEnd.factorHom hmef) φ₁.toDynEnd φ₂.toDynEnd)) y

/-- Equivariance `DynAut.factorHom hmef φ (π x) = π (φ x)`. -/
theorem DynAut.factorHom_apply (hmef : IsMaximalEquicontinuousFactor T S π)
    (φ : DynAut T) (x : X) :
    DynAut.factorHom hmef φ (π x) = π (φ x) :=
  DynEnd.factorHom_apply hmef φ.toDynEnd x

/-- Compatibility of `DynAut.factorHom` and `DynEnd.factorHom`. -/
@[simp, grind =]
theorem DynAut.toDynEnd_factorHom (hmef : IsMaximalEquicontinuousFactor T S π) (φ : DynAut T) :
    (DynAut.factorHom hmef φ).toDynEnd = DynEnd.factorHom hmef φ.toDynEnd := by
  ext y
  rfl

end FactorHomDefs

section ProximalInjectivity

variable {X : Type u} {Y : Type v} [UniformSpace X] [CompactSpace X] [T2Space X]
  [UniformSpace Y] [T2Space Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y} {π : X → Y}

/-- **Injectivity of Factor Homomorphisms on Proximal Extensions**: if $(X, T)$ is minimal
compact Hausdorff and $\pi : (X, T) \to (Y, S)$ is both a proximal extension and the maximal
equicontinuous factor, then `DynEnd.factorHom hmef : DynEnd T →* DynEnd S` is injective. -/
theorem DynEnd.factorHom_injective_of_isProximalExtension (hmin : T.IsMinimal)
    (hprox : IsProximalExtension T S π) (hmef : IsMaximalEquicontinuousFactor T S π) :
    Function.Injective (DynEnd.factorHom hmef) := by
  intro φ₁ φ₂ hφ
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hπx₀ : π (φ₁ x₀) = π (φ₂ x₀) := by
      rw [← DynEnd.factorHom_apply hmef φ₁ x₀, ← DynEnd.factorHom_apply hmef φ₂ x₀, hφ]
    have hprox₀ : @AddAction.Proximal ℤ X _ T.flow.toAddAction.toVAdd (φ₁ x₀) (φ₂ x₀) :=
      hprox.proximal hπx₀
    let _ : AddAction ℤ X := T.flow.toAddAction
    obtain ⟨z, hz⟩ := AddAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp hprox₀
    let G : Set (X × X) := Set.range fun w : X ↦ (φ₁ w, φ₂ w)
    have hGcl : IsClosed G := (isCompact_range (φ₁.continuous.prodMk φ₂.continuous)).isClosed
    have horb_sub : AddAction.orbit ℤ (φ₁ x₀, φ₂ x₀) ⊆ G := by
      rintro _ ⟨n, rfl⟩
      refine ⟨(T ^ n) x₀, Prod.ext ?_ ?_⟩
      · change φ₁ ((T ^ n) x₀) = (T ^ n) (φ₁ x₀)
        exact φ₁.semiconj_zpow n x₀
      · change φ₂ ((T ^ n) x₀) = (T ^ n) (φ₂ x₀)
        exact φ₂.semiconj_zpow n x₀
    obtain ⟨w, hw⟩ : (z, z) ∈ G := closure_minimal horb_sub hGcl hz
    have hφw : φ₁ w = φ₂ w := (Prod.mk.inj hw).1.trans (Prod.mk.inj hw).2.symm
    have h_eq_set : IsClosed {x : X | φ₁ x = φ₂ x} := isClosed_eq φ₁.continuous φ₂.continuous
    have horb_w : Set.range (fun n : ℤ ↦ (T ^ n) w) ⊆ {x : X | φ₁ x = φ₂ x} := by
      rintro _ ⟨n, rfl⟩
      change φ₁ ((T ^ n) w) = φ₂ ((T ^ n) w)
      rw [φ₁.semiconj_zpow n w, φ₂.semiconj_zpow n w, hφw]
    have huniv_sub : (Set.univ : Set X) ⊆ {x : X | φ₁ x = φ₂ x} := by
      rw [← (Homeomorph.isMinimal_iff_forall_dense_orbit.mp hmin w).closure_eq]
      exact closure_minimal horb_w h_eq_set
    ext x
    exact huniv_sub (Set.mem_univ x)
  · rw [not_nonempty_iff] at hne
    ext x
    exact hne.elim x

/-- **Injectivity of Automorphism Factor Homomorphisms on Proximal Extensions**: if $(X, T)$ is
minimal compact Hausdorff and $\pi : (X, T) \to (Y, S)$ is both a proximal extension and the
maximal equicontinuous factor, then `DynAut.factorHom hmef : DynAut T →* DynAut S` is injective. -/
theorem DynAut.factorHom_injective_of_isProximalExtension (hmin : T.IsMinimal)
    (hprox : IsProximalExtension T S π) (hmef : IsMaximalEquicontinuousFactor T S π) :
    Function.Injective (DynAut.factorHom hmef) := by
  intro φ₁ φ₂ hφ
  apply DynAut.toDynEnd_injective
  apply DynEnd.factorHom_injective_of_isProximalExtension hmin hprox hmef
  rw [← DynAut.toDynEnd_factorHom, ← DynAut.toDynEnd_factorHom, hφ]

end ProximalInjectivity

end Dynamics

end FactorHomomorphisms

/-! ### Section 6: Inverse-Limit Odometer Dynamics and Automorphism Group -/

section InvLimOdometerAut

namespace Dynamics

namespace InvLimOdometer

/-- Canonical uniform structure on the compact abelian topological group `InvLimOdometer s`,
compatible definitionally with its subspace product topology. -/
instance instUniformSpace (s : ℕ → ℕ) : UniformSpace (PaperLib.Dynamics.InvLimOdometer s) :=
  (IsTopologicalAddGroup.rightUniformSpace (PaperLib.Dynamics.InvLimOdometer s)).replaceTopology
    rfl

/-- `InvLimOdometer s` is a uniform additive group. -/
instance instIsUniformAddGroup (s : ℕ → ℕ) :
    IsUniformAddGroup (PaperLib.Dynamics.InvLimOdometer s) :=
  isUniformAddGroup_of_addCommGroup

/-- The $+\tilde{1}$ translation map on `InvLimOdometer s` bundled as a homeomorphism. -/
@[expose]
def addOneHomeomorph (s : ℕ → ℕ) :
    PaperLib.Dynamics.InvLimOdometer s ≃ₜ PaperLib.Dynamics.InvLimOdometer s :=
  Homeomorph.addRight (PaperLib.Dynamics.InvLimOdometer.one s)

@[simp, grind =]
lemma addOneHomeomorph_apply (s : ℕ → ℕ) (z : PaperLib.Dynamics.InvLimOdometer s) :
    addOneHomeomorph s z = PaperLib.Dynamics.InvLimOdometer.addOne s z :=
  rfl

@[simp, grind =]
lemma addOneHomeomorph_symm_apply (s : ℕ → ℕ) (z : PaperLib.Dynamics.InvLimOdometer s) :
    (addOneHomeomorph s).symm z = z - PaperLib.Dynamics.InvLimOdometer.one s :=
  (sub_eq_add_neg z (PaperLib.Dynamics.InvLimOdometer.one s)).symm

/-- Integer powers of `InvLimOdometer.addOneHomeomorph s` translate by $k \cdot \tilde{1}$. -/
@[simp, grind =]
theorem addOneHomeomorph_zpow_apply (s : ℕ → ℕ) (k : ℤ)
    (z : PaperLib.Dynamics.InvLimOdometer s) :
    ((addOneHomeomorph s) ^ k) z = z + k • PaperLib.Dynamics.InvLimOdometer.one s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hsmul : PaperLib.Dynamics.InvLimOdometer.one s +
        (m : ℤ) • PaperLib.Dynamics.InvLimOdometer.one s =
        (1 + (m : ℤ)) • PaperLib.Dynamics.InvLimOdometer.one s := by
      rw [add_zsmul, one_zsmul]
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, addOneHomeomorph_apply,
      PaperLib.Dynamics.InvLimOdometer.addOne_def, ih, add_assoc,
      add_comm ((m : ℤ) • PaperLib.Dynamics.InvLimOdometer.one s)
        (PaperLib.Dynamics.InvLimOdometer.one s), hsmul]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    change (addOneHomeomorph s).symm (((addOneHomeomorph s) ^ (-(m : ℤ))) z) = _
    rw [addOneHomeomorph_symm_apply, ih, sub_eq_add_neg, add_assoc,
      add_comm ((-(m : ℤ)) • PaperLib.Dynamics.InvLimOdometer.one s)
        (-PaperLib.Dynamics.InvLimOdometer.one s),
      ← neg_one_zsmul, ← add_zsmul, add_comm (-1 : ℤ) (-(m : ℤ))]

/-- All integer powers of `InvLimOdometer.addOneHomeomorph s` form a uniformly equicontinuous
family on `InvLimOdometer s`. -/
theorem isUniformEquicontinuous_addOne (s : ℕ → ℕ) :
    UniformEquicontinuous (fun k : ℤ ↦ ⇑((addOneHomeomorph s) ^ k)) := by
  intro V hV
  rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hV
  rcases hV with ⟨W, hW, hWV⟩
  have hU : (fun p : PaperLib.Dynamics.InvLimOdometer s × PaperLib.Dynamics.InvLimOdometer s ↦
      p.2 - p.1) ⁻¹' W ∈ 𝓤 (PaperLib.Dynamics.InvLimOdometer s) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_comap.mpr ⟨W, hW, Subset.rfl⟩
  filter_upwards [hU] with pq hpq k
  apply hWV
  change ((addOneHomeomorph s) ^ k) pq.2 - ((addOneHomeomorph s) ^ k) pq.1 ∈ W
  rw [addOneHomeomorph_zpow_apply, addOneHomeomorph_zpow_apply, add_sub_add_right_eq_sub]
  exact hpq

/-- When every base entry is strictly positive, `InvLimOdometer.addOneHomeomorph s` is minimal. -/
theorem isMinimal_addOneHomeomorph {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    (addOneHomeomorph s).IsMinimal := by
  rw [Homeomorph.isMinimal_iff_forall_dense_orbit]
  intro z
  have horb0 : Dense (Set.range fun n : ℤ ↦ ((addOneHomeomorph s) ^ n) 0) := by
    refine (PaperLib.Dynamics.InvLimOdometer.dense_forwardOrbit_zero hs).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    dsimp only
    rw [addOneHomeomorph_zpow_apply, natCast_zsmul, PaperLib.Dynamics.InvLimOdometer.iterate_apply]
  have himg : (Homeomorph.addLeft z) '' (Set.range fun n : ℤ ↦ ((addOneHomeomorph s) ^ n) 0) =
      Set.range fun n : ℤ ↦ ((addOneHomeomorph s) ^ n) z := by
    ext w
    simp only [Set.mem_image, Set.mem_range, addOneHomeomorph_zpow_apply, zero_add]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ ↦ ⟨n, h⟩,
      fun ⟨n, h⟩ ↦ ⟨n • PaperLib.Dynamics.InvLimOdometer.one s, ⟨n, rfl⟩, h⟩⟩
  rw [← himg]
  exact (Homeomorph.addLeft z).surjective.denseRange.dense_image
    (Homeomorph.addLeft z).continuous horb0

/-- Evaluation at `0` identifies the dynamical endomorphism monoid of
`(InvLimOdometer s, addOneHomeomorph s)` with `InvLimOdometer s` (inverse $a \mapsto (z \mapsto
z + a)$). -/
@[expose]
noncomputable def dynEndEquiv {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    DynEnd (addOneHomeomorph s) ≃ PaperLib.Dynamics.InvLimOdometer s where
  toFun φ := φ 0
  invFun a :=
    { toFun := fun z ↦ z + a
      continuous_toFun := continuous_id.add continuous_const
      surjective_toFun := (Homeomorph.addRight a).surjective
      comm_toFun := fun z ↦ by
        change (z + PaperLib.Dynamics.InvLimOdometer.one s) + a =
          (z + a) + PaperLib.Dynamics.InvLimOdometer.one s
        rw [add_assoc, add_comm (PaperLib.Dynamics.InvLimOdometer.one s) a, ← add_assoc] }
  left_inv φ := by
    have : CompactSpace (PaperLib.Dynamics.InvLimOdometer s) :=
      PaperLib.Dynamics.compactSpace_invLimOdometer_of_pos hs
    let instAct : AddAction ℤ (PaperLib.Dynamics.InvLimOdometer s) :=
      (addOneHomeomorph s).flow.toAddAction
    have instMin : @AddAction.IsMinimal ℤ (PaperLib.Dynamics.InvLimOdometer s) _ _ instAct :=
      isMinimal_addOneHomeomorph hs
    have instUE :
        @AddAction.IsUniformEquicontinuous ℤ (PaperLib.Dynamics.InvLimOdometer s) _
          instAct.toVAdd :=
      ⟨isUniformEquicontinuous_addOne s⟩
    have heq : (fun z : PaperLib.Dynamics.InvLimOdometer s ↦ z + φ 0) =
        (φ : PaperLib.Dynamics.InvLimOdometer s → PaperLib.Dynamics.InvLimOdometer s) :=
      @AddAction.eq_of_equivariant_apply_eq ℤ (PaperLib.Dynamics.InvLimOdometer s) _ _ _ _
        instAct instMin instUE
        (fun z ↦ z + φ 0) φ (continuous_id.add continuous_const)
        (fun k z ↦ by
          change ((addOneHomeomorph s) ^ k) z + φ 0 = ((addOneHomeomorph s) ^ k) (z + φ 0)
          simp only [addOneHomeomorph_zpow_apply]
          rw [add_assoc, add_comm (k • PaperLib.Dynamics.InvLimOdometer.one s) (φ 0), ← add_assoc])
        φ.continuous (fun k z ↦ φ.semiconj_zpow k z) 0 (zero_add (φ 0))
    refine DynEnd.ext fun z ↦ congrFun heq z
  right_inv a := zero_add a

@[simp, grind =]
lemma dynEndEquiv_apply {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (φ : DynEnd (addOneHomeomorph s)) :
    dynEndEquiv hs φ = φ 0 :=
  rfl

@[simp, grind =]
lemma dynEndEquiv_symm_apply {s : ℕ → ℕ} (hs : ∀ k, 0 < s k)
    (a z : PaperLib.Dynamics.InvLimOdometer s) :
    (dynEndEquiv hs).symm a z = z + a :=
  rfl

/-- Evaluation at `0` yields a group isomorphism
`DynAut (addOneHomeomorph s) ≃* Multiplicative (InvLimOdometer s)` when all base entries are
strictly positive. -/
@[expose]
noncomputable def dynAutMulEquiv {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    DynAut (addOneHomeomorph s) ≃* Multiplicative (PaperLib.Dynamics.InvLimOdometer s) where
  toFun φ := Multiplicative.ofAdd (φ 0)
  invFun a :=
    { toHomeomorph := Homeomorph.addRight (Multiplicative.toAdd a)
      comm_toHomeomorph := fun z ↦ by
        change (z + PaperLib.Dynamics.InvLimOdometer.one s) + Multiplicative.toAdd a =
          (z + Multiplicative.toAdd a) + PaperLib.Dynamics.InvLimOdometer.one s
        rw [add_assoc, add_comm (PaperLib.Dynamics.InvLimOdometer.one s) _, ← add_assoc] }
  left_inv φ := DynAut.toDynEnd_injective ((dynEndEquiv hs).left_inv φ.toDynEnd)
  right_inv a := Multiplicative.ofAdd.injective (zero_add (Multiplicative.toAdd a))
  map_mul' φ ψ := by
    apply Multiplicative.ext
    have hφ : φ.toDynEnd = (dynEndEquiv hs).symm (φ 0) :=
      ((dynEndEquiv hs).left_inv φ.toDynEnd).symm
    have hval : φ (ψ 0) = ψ 0 + φ 0 := DFunLike.congr_fun hφ (ψ 0)
    change φ (ψ 0) = φ 0 + ψ 0
    rw [hval, add_comm]

@[simp, grind =]
lemma dynAutMulEquiv_apply {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (φ : DynAut (addOneHomeomorph s)) :
    dynAutMulEquiv hs φ = Multiplicative.ofAdd (φ 0) :=
  rfl

@[simp, grind =]
lemma dynAutMulEquiv_symm_apply {s : ℕ → ℕ} (hs : ∀ k, 0 < s k)
    (a : Multiplicative (PaperLib.Dynamics.InvLimOdometer s))
    (z : PaperLib.Dynamics.InvLimOdometer s) :
    (dynAutMulEquiv hs).symm a z = z + Multiplicative.toAdd a :=
  rfl

end InvLimOdometer

end Dynamics

end InvLimOdometerAut

/-! ### Section 7: Minimal and Disjoint Product Lifting for Almost One-to-One Extensions -/

section AlmostOneToOneProduct

namespace Topology

/-- The Cartesian product of two almost one-to-one maps is almost one-to-one. -/
theorem IsAlmostOneToOne.prod {X₁ Y₁ X₂ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace Y₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₂] {π₁ : X₁ → Y₁} {π₂ : X₂ → Y₂}
    (h₁ : Topology.IsAlmostOneToOne π₁) (h₂ : Topology.IsAlmostOneToOne π₂) :
    Topology.IsAlmostOneToOne (Prod.map π₁ π₂) := by
  rcases h₁.2.2 with ⟨Ω₁, hΩ₁_dense, hΩ₁_gdelta, hΩ₁_fib⟩
  rcases h₂.2.2 with ⟨Ω₂, hΩ₂_dense, hΩ₂_gdelta, hΩ₂_fib⟩
  have hprod_eq : Ω₁ ×ˢ Ω₂ = (Prod.fst ⁻¹' Ω₁) ∩ (Prod.snd ⁻¹' Ω₂) := by
    ext ⟨x₁, x₂⟩
    simp
  have hprod_gdelta : IsGδ (Ω₁ ×ˢ Ω₂) := by
    rw [hprod_eq]
    exact (hΩ₁_gdelta.preimage continuous_fst).inter (hΩ₂_gdelta.preimage continuous_snd)
  refine ⟨h₁.continuous.prodMap h₂.continuous, h₁.surjective.prodMap h₂.surjective,
    Ω₁ ×ˢ Ω₂, hΩ₁_dense.prod hΩ₂_dense, hprod_gdelta, ?_⟩
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  ext ⟨z₁, z₂⟩
  simp only [Set.mem_preimage, Prod.map_apply, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hz₁, hz₂⟩
    have hz₁' : z₁ ∈ π₁ ⁻¹' {π₁ x₁} := hz₁
    have hz₂' : z₂ ∈ π₂ ⁻¹' {π₂ x₂} := hz₂
    rw [hΩ₁_fib x₁ hx₁, Set.mem_singleton_iff] at hz₁'
    rw [hΩ₂_fib x₂ hx₂, Set.mem_singleton_iff] at hz₂'
    exact ⟨hz₁', hz₂'⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

end Topology

namespace Dynamics

/-- **Product Minimality Lifting Across Almost One-to-One Extensions**: if $\pi_1 : (X_1, T_1) \to
(Y_1, S_1)$ and $\pi_2 : (X_2, T_2) \to (Y_2, S_2)$ are almost one-to-one factor maps from compact
spaces onto Hausdorff spaces and $(Y_1 \times Y_2, S_1 \times S_2)$ is minimal, then
$(X_1 \times X_2, T_1 \times T_2)$ is minimal. -/
theorem isMinimal_prodHomeomorph_of_isAlmostOneToOne {X₁ Y₁ X₂ Y₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [TopologicalSpace Y₁] [T2Space Y₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [TopologicalSpace Y₂] [T2Space Y₂]
    {T₁ : X₁ ≃ₜ X₁} {S₁ : Y₁ ≃ₜ Y₁} {π₁ : X₁ → Y₁}
    {T₂ : X₂ ≃ₜ X₂} {S₂ : Y₂ ≃ₜ Y₂} {π₂ : X₂ → Y₂}
    (hsemi₁ : Function.Semiconj π₁ T₁ S₁) (hπ₁ : Topology.IsAlmostOneToOne π₁)
    (hsemi₂ : Function.Semiconj π₂ T₂ S₂) (hπ₂ : Topology.IsAlmostOneToOne π₂)
    (hY_min : (S₁.prodCongr S₂).IsMinimal) :
    (T₁.prodCongr T₂).IsMinimal := by
  rw [Homeomorph.isMinimal_iff_forall_dense_orbit]
  rintro ⟨x₁, x₂⟩
  rw [dense_iff_inter_open]
  intro U hUo ⟨⟨z₁, z₂⟩, hzU⟩
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hz₁U₁, hz₂U₂, hU₁₂⟩ := isOpen_prod_iff.mp hUo z₁ z₂ hzU
  obtain ⟨W₁, hW₁o, hW₁ne, hW₁sub⟩ :=
    hπ₁.exists_nonempty_open_preimage_subset hU₁o ⟨z₁, hz₁U₁⟩
  obtain ⟨W₂, hW₂o, hW₂ne, hW₂sub⟩ :=
    hπ₂.exists_nonempty_open_preimage_subset hU₂o ⟨z₂, hz₂U₂⟩
  obtain ⟨_, hyW, ⟨n, rfl⟩⟩ :=
    (Homeomorph.isMinimal_iff_forall_dense_orbit.mp hY_min (π₁ x₁, π₂ x₂)).inter_open_nonempty
      (W₁ ×ˢ W₂) (hW₁o.prod hW₂o) (hW₁ne.prod hW₂ne)
  have hsemi_prod : Function.Semiconj (Prod.map π₁ π₂) (T₁.prodCongr T₂) (S₁.prodCongr S₂) :=
    fun ⟨a, b⟩ ↦ Prod.ext (hsemi₁ a) (hsemi₂ b)
  have hmem_W : Prod.map π₁ π₂ (((T₁.prodCongr T₂) ^ n) (x₁, x₂)) ∈ W₁ ×ˢ W₂ := by
    rw [Homeomorph.semiconj_zpow hsemi_prod n (x₁, x₂)]
    exact hyW
  refine ⟨((T₁.prodCongr T₂) ^ n) (x₁, x₂), hU₁₂ ⟨hW₁sub hmem_W.1, hW₂sub hmem_W.2⟩, ⟨n, rfl⟩⟩

private lemma prodCongr_zpow_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (T₁ : X₁ ≃ₜ X₁) (T₂ : X₂ ≃ₜ X₂) (n : ℤ) (p : X₁ × X₂) :
    ((T₁.prodCongr T₂) ^ n) p = ((T₁ ^ n) p.1, (T₂ ^ n) p.2) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih, zpow_add, zpow_one,
      zpow_add, zpow_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
    rfl
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih,
      zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
    rfl

/-- **Furstenberg Disjointness Lifting Across Almost One-to-One Extensions**: if $(X_1, T_1)$ and
$(X_2, T_2)$ are minimal compact Hausdorff systems admitting almost one-to-one factor maps onto
Hausdorff systems $(Y_1, S_1)$ and $(Y_2, S_2)$ whose product $(S_1 \times S_2)$ is minimal, then
$(X_1, T_1)$ and $(X_2, T_2)$ are Furstenberg-disjoint. -/
theorem areDisjoint_of_isAlmostOneToOne {X₁ Y₁ X₂ Y₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [Nonempty X₁] [T2Space X₁]
    [TopologicalSpace Y₁] [T2Space Y₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y₂] [T2Space Y₂]
    {T₁ : X₁ ≃ₜ X₁} {S₁ : Y₁ ≃ₜ Y₁} {π₁ : X₁ → Y₁}
    {T₂ : X₂ ≃ₜ X₂} {S₂ : Y₂ ≃ₜ Y₂} {π₂ : X₂ → Y₂}
    (hT₁ : T₁.IsMinimal) (hT₂ : T₂.IsMinimal)
    (hsemi₁ : Function.Semiconj π₁ T₁ S₁) (hπ₁ : Topology.IsAlmostOneToOne π₁)
    (hsemi₂ : Function.Semiconj π₂ T₂ S₂) (hπ₂ : Topology.IsAlmostOneToOne π₂)
    (hY_min : (S₁.prodCongr S₂).IsMinimal) :
    @AddAction.AreDisjoint ℤ X₁ X₂ _ _ T₁.flow.toAddAction.toVAdd T₂.flow.toAddAction.toVAdd := by
  let _ : AddAction ℤ X₁ := T₁.flow.toAddAction
  let _ : AddAction ℤ X₂ := T₂.flow.toAddAction
  have : ContinuousConstVAdd ℤ X₁ := ⟨fun k ↦ (T₁ ^ k).continuous⟩
  have : ContinuousConstVAdd ℤ X₂ := ⟨fun k ↦ (T₂ ^ k).continuous⟩
  have hmin₁ : AddAction.IsMinimal ℤ X₁ := hT₁
  have hmin₂ : AddAction.IsMinimal ℤ X₂ := hT₂
  have hprod_min : (T₁.prodCongr T₂).IsMinimal :=
    isMinimal_prodHomeomorph_of_isAlmostOneToOne hsemi₁ hπ₁ hsemi₂ hπ₂ hY_min
  have hprod_act : AddAction.IsMinimal ℤ (X₁ × X₂) := by
    refine ⟨fun p ↦ ?_⟩
    have horb : AddAction.orbit ℤ p = Set.range fun n : ℤ ↦ ((T₁.prodCongr T₂) ^ n) p := by
      ext q
      simp only [AddAction.mem_orbit_iff, Set.mem_range]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, (prodCongr_zpow_apply T₁ T₂ n p).trans hn⟩,
        fun ⟨n, hn⟩ ↦ ⟨n, (prodCongr_zpow_apply T₁ T₂ n p).symm.trans hn⟩⟩
    rw [horb]
    exact Homeomorph.isMinimal_iff_forall_dense_orbit.mp hprod_min p
  exact AddAction.isMinimal_prod_iff_areDisjoint.mp hprod_act

end Dynamics

end AlmostOneToOneProduct

end
