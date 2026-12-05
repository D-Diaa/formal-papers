module

public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import PaperLib.Topology.CategoryTheory.Basic
public import PaperLib.Topology.Homeomorph.OpenPartialHomeomorph.Pseudogroup

/-!
# Topological Groupoid Actions, Open Bisections, and Induced Partial Homeomorphisms

This module develops continuous left actions of topological groupoids on `Quiver.Total X`, the
inverse monoid of open bisections of an étale topological groupoid, and the star-preserving monoid
homomorphism from open bisections into opposite open partial homeomorphisms on the action space:

1. **Geometric groupoid product and reductions (`Quiver.Total`)**: left-action composition
   `Quiver.Total.geomComp` ($\xi \eta = \eta \mathbin{\gg} \xi$ for $d(\xi) = r(\eta)$), inversion
   `Quiver.Total.geomInv`, unit section `Quiver.Total.unit`, reductions $\Xi_M$, $\Xi^N$, $\Xi_M^N$
   (`sourceSet`, `targetSet`, `reductionSet`), and setwise operations `setMul` and `setInv`.
2. **Continuous topological groupoid actions (`CategoryTheory.TopologicalGroupoidAction`)**:
   bundled continuous actions along $\rho : \Sigma \to X$, `IsSurjectiveAnchor`, `mkOfComposable`,
   setwise actions $\mathsf{A} \bullet M$ and $\xi \bullet M$, `OrbitRel`, `orbitSetoid`,
   $\mathfrak{O}_\sigma = \Xi_{\rho(\sigma)} \bullet \{\sigma\}$, closure of `IsInvariant` under
   union, intersection, complement, and `closure`, plus `unitSpaceAction` and `selfLeftAction`.
3. **Open bisections (`CategoryTheory.Bisection`)**: open arrow sets with injective source and
   target, forming a `Monoid`, `StarMul`, and `InverseSemigroup` without Hausdorffness via
   `TauCeti.eventually_exists_comp_eq`, with `star_mul_self`, `mul_star_self`,
   `opensOrderIsoIdempotents`, `naturalLE_iff_subset`, `exists_bisection_mem`, and the continuous
   unique source section `arrowAt`.
4. **Induced bisection partial homeomorphisms**: `bisectionPartialHomeomorph`, `bisectionOph`, and
   `bisectionMulHom : Bisection X →* (OpenPartialHomeo S)ᵐᵒᵖ`, with `[Nontrivial]` shift witnesses
   for `SingleObj (Multiplicative ℤ)` on `ℝ`.

## Main declarations

- `Quiver.Total.geomComp`, `Quiver.Total.geomInv`, `Quiver.Total.unit`, `Quiver.Total.sourceSet`,
  `Quiver.Total.targetSet`, `Quiver.Total.reductionSet`, `Quiver.Total.setMul`,
  `Quiver.Total.setInv`.
- `CategoryTheory.TopologicalGroupoidAction`,
  `CategoryTheory.TopologicalGroupoidAction.IsSurjectiveAnchor`,
  `CategoryTheory.TopologicalGroupoidAction.mkOfComposable`,
  `CategoryTheory.TopologicalGroupoidAction.unitSpaceAction`,
  `CategoryTheory.TopologicalGroupoidAction.selfLeftAction`.
- `CategoryTheory.Bisection`, `CategoryTheory.Bisection.instMonoid`,
  `CategoryTheory.Bisection.instInverseSemigroup`, `CategoryTheory.Bisection.star_mul_self`,
  `CategoryTheory.Bisection.mul_star_self`, `CategoryTheory.Bisection.opensOrderIsoIdempotents`,
  `CategoryTheory.Bisection.naturalLE_iff_subset`, `CategoryTheory.Bisection.exists_bisection_mem`,
  `CategoryTheory.Bisection.arrowAt`, `CategoryTheory.Bisection.continuous_arrowAt`.
- `CategoryTheory.TopologicalGroupoidAction.bisectionPartialHomeomorph`,
  `CategoryTheory.TopologicalGroupoidAction.bisectionOph`,
  `CategoryTheory.TopologicalGroupoidAction.bisectionMulHom`,
  `CategoryTheory.TopologicalGroupoidAction.intShiftAction`.
-/

@[expose] public section

open CategoryTheory Set Topology
open PaperLib (OpenPartialHomeo)

namespace Quiver.Total

section Quiver
variable {X : Type*} [Quiver X]
/-- Source-restricted arrow subset $\Xi_M = d^{-1}(M)$ for $M \subseteq X$. -/
def sourceSet (M : Set X) : Set (Quiver.Total X) := Quiver.Total.left ⁻¹' M

theorem sourceSet_def (M : Set X) : sourceSet M = Quiver.Total.left ⁻¹' M := rfl

@[simp, grind =] theorem mem_sourceSet_iff {M : Set X} {ξ : Quiver.Total X} :
    ξ ∈ sourceSet M ↔ ξ.left ∈ M := Iff.rfl

/-- Target-restricted arrow subset $\Xi^N = r^{-1}(N)$ for $N \subseteq X$. -/
def targetSet (N : Set X) : Set (Quiver.Total X) := Quiver.Total.right ⁻¹' N

theorem targetSet_def (N : Set X) : targetSet N = Quiver.Total.right ⁻¹' N := rfl

@[simp, grind =] theorem mem_targetSet_iff {N : Set X} {ξ : Quiver.Total X} :
    ξ ∈ targetSet N ↔ ξ.right ∈ N := Iff.rfl

/-- Two-sided reduction subset $\Xi_M^N = \Xi_M \cap \Xi^N$ of total arrows from $M$ into $N$. -/
def reductionSet (M N : Set X) : Set (Quiver.Total X) := sourceSet M ∩ targetSet N

theorem reductionSet_def (M N : Set X) : reductionSet M N = sourceSet M ∩ targetSet N := rfl

@[simp, grind =] theorem mem_reductionSet_iff {M N : Set X} {ξ : Quiver.Total X} :
    ξ ∈ reductionSet M N ↔ ξ.left ∈ M ∧ ξ.right ∈ N := Iff.rfl
end Quiver

section Category
variable {X : Type*} [Category X]
/-- Identity total arrow $\langle x, x, \mathbb{1}_x \rangle \in \mathrm{Total}(X)$ at $x \in X$. -/
def unit (x : X) : Quiver.Total X := ⟨x, x, 𝟙 x⟩

theorem unit_def (x : X) : unit x = ⟨x, x, 𝟙 x⟩ := rfl

@[simp, grind =] theorem unit_left (x : X) : (unit x).left = x := rfl

@[simp, grind =] theorem unit_right (x : X) : (unit x).right = x := rfl

@[simp, grind =] theorem unit_hom (x : X) : (unit x).hom = 𝟙 x := rfl

/-- The unit section `Quiver.Total.unit` is injective on objects. -/
theorem unit_injective : Function.Injective (unit (X := X)) :=
  fun _ _ h ↦ congrArg Quiver.Total.left h

@[simp, grind =] theorem unit_inj {x y : X} : unit x = unit y ↔ x = y := unit_injective.eq_iff

/-- Geometric left-action product $\xi \eta = \eta \mathbin{\gg} \xi$ for $d(\xi) = r(\eta)$. -/
def geomComp {ξ η : Quiver.Total X} (h : ξ.left = η.right) : Quiver.Total X := η.comp ξ h.symm

theorem geomComp_def {ξ η : Quiver.Total X} (h : ξ.left = η.right) :
    geomComp h = η.comp ξ h.symm := rfl

@[simp, grind =] theorem geomComp_left {ξ η : Quiver.Total X} (h : ξ.left = η.right) :
    (geomComp h).left = η.left := Quiver.Total.comp_left η ξ h.symm

@[simp, grind =] theorem geomComp_right {ξ η : Quiver.Total X} (h : ξ.left = η.right) :
    (geomComp h).right = ξ.right := Quiver.Total.comp_right η ξ h.symm

/-- Geometric composition depends only on the two total arrows, not on the proof. -/
theorem geomComp_congr {ξ ξ' η η' : Quiver.Total X} (hξ : ξ = ξ') (hη : η = η')
    (h : ξ.left = η.right) (h' : ξ'.left = η'.right) : geomComp h = geomComp h' := by
  subst hξ hη; rfl

@[simp, grind =] theorem geomComp_unit_right (ξ : Quiver.Total X) {x : X}
    (h : ξ.left = (unit x).right) : geomComp h = ξ := by
  rcases ξ with ⟨a, b, f⟩; dsimp only [unit_right] at h; subst h
  simp [geomComp_def, Quiver.Total.comp_def, unit_def]

@[simp, grind =] theorem unit_geomComp_left (ξ : Quiver.Total X) {y : X}
    (h : (unit y).left = ξ.right) : geomComp h = ξ := by
  rcases ξ with ⟨a, b, f⟩; dsimp only [unit_left] at h; subst h
  simp [geomComp_def, Quiver.Total.comp_def, unit_def]

/-- Associativity $(\xi \eta) \zeta = \xi (\eta \zeta)$ of the geometric product. -/
theorem geomComp_assoc {ξ η ζ : Quiver.Total X} (hξη : ξ.left = η.right)
    (hηζ : η.left = ζ.right) :
    geomComp (ξ := geomComp hξη) (η := ζ) ((geomComp_left hξη).trans hηζ) =
      geomComp (ξ := ξ) (η := geomComp hηζ) (hξη.trans (geomComp_right hηζ).symm) := by
  rcases ξ with ⟨x₂, x₃, f⟩; rcases η with ⟨x₁, x₂', g⟩; rcases ζ with ⟨x₀, x₁', k⟩
  dsimp only at hξη hηζ; subst hξη hηζ; simp [geomComp_def, Quiver.Total.comp_def, Category.assoc]

/-- Setwise geometric product $\mathsf{A}\mathsf{B}$ of subsets of `Quiver.Total X`. -/
def setMul (A B : Set (Quiver.Total X)) : Set (Quiver.Total X) :=
  {ζ | ∃ ξ ∈ A, ∃ η ∈ B, ∃ h : ξ.left = η.right, geomComp h = ζ}

theorem setMul_def (A B : Set (Quiver.Total X)) :
    setMul A B = {ζ | ∃ ξ ∈ A, ∃ η ∈ B, ∃ h : ξ.left = η.right, geomComp h = ζ} := rfl

@[simp, grind =] theorem mem_setMul_iff {A B : Set (Quiver.Total X)} {ζ : Quiver.Total X} :
    ζ ∈ setMul A B ↔ ∃ ξ ∈ A, ∃ η ∈ B, ∃ h : ξ.left = η.right, geomComp h = ζ := Iff.rfl

/-- Associativity of setwise geometric arrow multiplication. -/
theorem setMul_assoc (A B C : Set (Quiver.Total X)) :
    setMul (setMul A B) C = setMul A (setMul B C) := by
  ext w; simp only [mem_setMul_iff]; constructor
  · rintro ⟨_, ⟨ξ, hξ, η, hη, hξη, rfl⟩, ζ, hζ, hηζ, rfl⟩
    have hηζ' : η.left = ζ.right := (geomComp_left hξη).symm.trans hηζ
    exact ⟨ξ, hξ, geomComp hηζ', ⟨η, hη, ζ, hζ, hηζ', rfl⟩, hξη.trans (geomComp_right hηζ').symm,
      (geomComp_assoc hξη hηζ').symm.trans (geomComp_congr rfl rfl _ hηζ)⟩
  · rintro ⟨ξ, hξ, _, ⟨η, hη, ζ, hζ, hηζ, rfl⟩, hξη, rfl⟩
    have hξη' : ξ.left = η.right := hξη.trans (geomComp_right hηζ)
    exact ⟨geomComp hξη', ⟨ξ, hξ, η, hη, hξη', rfl⟩, ζ, hζ, (geomComp_left hξη').trans hηζ,
      (geomComp_assoc hξη' hηζ).trans (geomComp_congr rfl rfl _ hξη)⟩

/-- Right multiplication of a set of arrows by `unit '' U` restricts sources to `U`. -/
theorem setMul_unit_image (A : Set (Quiver.Total X)) (U : Set X) :
    setMul A (unit '' U) = A ∩ sourceSet U := by
  ext ξ; simp only [mem_setMul_iff, mem_image, mem_inter_iff, mem_sourceSet_iff]; constructor
  · rintro ⟨α, hα, _, ⟨x, hxU, rfl⟩, h, rfl⟩; rw [geomComp_unit_right]; exact ⟨hα, h.symm ▸ hxU⟩
  · exact fun ⟨hξA, hξU⟩ ↦ ⟨ξ, hξA, unit ξ.left, ⟨ξ.left, hξU, rfl⟩, rfl, geomComp_unit_right ξ rfl⟩

/-- Left multiplication of a set of arrows by `unit '' U` restricts targets to `U`. -/
theorem unit_image_setMul (U : Set X) (A : Set (Quiver.Total X)) :
    setMul (unit '' U) A = A ∩ targetSet U := by
  ext ξ; simp only [mem_setMul_iff, mem_image, mem_inter_iff, mem_targetSet_iff]; constructor
  · rintro ⟨_, ⟨y, hyU, rfl⟩, α, hα, h, rfl⟩; rw [unit_geomComp_left]; exact ⟨hα, h ▸ hyU⟩
  · exact fun ⟨hξA, hξU⟩ ↦
      ⟨unit ξ.right, ⟨ξ.right, hξU, rfl⟩, ξ, hξA, rfl, unit_geomComp_left ξ rfl⟩

@[simp, grind =] theorem setMul_range_unit (A : Set (Quiver.Total X)) :
    setMul A (Set.range unit) = A := by
  rw [← image_univ, setMul_unit_image, sourceSet_def, preimage_univ, inter_univ]

@[simp, grind =] theorem range_unit_setMul (A : Set (Quiver.Total X)) :
    setMul (Set.range unit) A = A := by
  rw [← image_univ, unit_image_setMul, targetSet_def, preimage_univ, inter_univ]
end Category

section Groupoid
variable {X : Type*} [Category X] [IsGroupoid X]
/-- Total-arrow inverse $\xi^{-1} = \langle r(\xi), d(\xi), \xi^{-1} \rangle$ in a groupoid. -/
noncomputable def geomInv (ξ : Quiver.Total X) : Quiver.Total X := ⟨ξ.right, ξ.left, inv ξ.hom⟩

theorem geomInv_def (ξ : Quiver.Total X) : ξ.geomInv = ⟨ξ.right, ξ.left, inv ξ.hom⟩ := rfl

@[simp, grind =] theorem geomInv_left (ξ : Quiver.Total X) : ξ.geomInv.left = ξ.right := rfl

@[simp, grind =] theorem geomInv_right (ξ : Quiver.Total X) : ξ.geomInv.right = ξ.left := rfl

@[simp, grind =] theorem geomInv_geomInv (ξ : Quiver.Total X) : ξ.geomInv.geomInv = ξ := by
  rcases ξ with ⟨a, b, f⟩; simp [geomInv_def]

@[simp, grind =] theorem geomInv_unit (x : X) : (unit x).geomInv = unit x := by
  simp [unit_def, geomInv_def]

@[simp, grind =] theorem geomInv_geomComp_self (ξ : Quiver.Total X) :
    geomComp (ξ := ξ.geomInv) (η := ξ) rfl = unit ξ.left := by
  rcases ξ with ⟨a, b, f⟩; simp [geomComp_def, geomInv_def, unit_def, Quiver.Total.comp_def]

@[simp, grind =] theorem self_geomComp_geomInv (ξ : Quiver.Total X) :
    geomComp (ξ := ξ) (η := ξ.geomInv) rfl = unit ξ.right := by
  rcases ξ with ⟨a, b, f⟩; simp [geomComp_def, geomInv_def, unit_def, Quiver.Total.comp_def]

/-- Inversion reverses geometric arrow products: $(\xi \eta)^{-1} = \eta^{-1} \xi^{-1}$. -/
theorem geomInv_geomComp {ξ η : Quiver.Total X} (h : ξ.left = η.right) :
    (geomComp h).geomInv = geomComp (ξ := η.geomInv) (η := ξ.geomInv) h.symm := by
  rcases ξ with ⟨x₂, x₃, f⟩; rcases η with ⟨x₁, x₂', g⟩
  dsimp only at h; subst h; simp [geomComp_def, geomInv_def, Quiver.Total.comp_def]

/-- Conjugation formula $(\xi \cdot x) \cdot \xi^{-1} = r(\xi)$ for $d(\xi) = x$. -/
theorem geomComp_unit_geomInv (ξ : Quiver.Total X) {x : X} (hx : ξ.left = x) :
    geomComp (ξ := geomComp (ξ := ξ) (η := unit x) hx) (η := ξ.geomInv)
      ((geomComp_left (ξ := ξ) (η := unit x) hx).trans hx.symm) = unit ξ.right := by
  rcases ξ with ⟨a, b, f⟩; dsimp only at hx; subst hx
  simp [geomComp_def, geomInv_def, unit_def, Quiver.Total.comp_def]

/-- Setwise arrow inverse $\mathsf{A}^{-1} = \{\xi^{-1} \mid \xi \in \mathsf{A}\}$. -/
noncomputable def setInv (A : Set (Quiver.Total X)) : Set (Quiver.Total X) := geomInv '' A

theorem setInv_def (A : Set (Quiver.Total X)) : setInv A = geomInv '' A := rfl

@[simp, grind =] theorem mem_setInv_iff {A : Set (Quiver.Total X)} {ξ : Quiver.Total X} :
    ξ ∈ setInv A ↔ ξ.geomInv ∈ A :=
  ⟨fun ⟨η, hη, h⟩ ↦ h ▸ (geomInv_geomInv η).symm ▸ hη, fun h ↦ ⟨ξ.geomInv, h, geomInv_geomInv ξ⟩⟩

@[simp, grind =] theorem setInv_setInv (A : Set (Quiver.Total X)) : setInv (setInv A) = A := by
  ext ξ; simp

/-- Setwise arrow inversion is anti-multiplicative. -/
theorem setInv_setMul (A B : Set (Quiver.Total X)) :
    setInv (setMul A B) = setMul (setInv B) (setInv A) := by
  ext ζ; simp only [mem_setInv_iff, mem_setMul_iff]; constructor
  · rintro ⟨ξ, hξ, η, hη, h, hcomp⟩
    refine ⟨η.geomInv, by simpa using hη, ξ.geomInv, by simpa using hξ, h.symm, ?_⟩
    have hinv := congrArg geomInv hcomp; rwa [geomInv_geomInv, geomInv_geomComp] at hinv
  · rintro ⟨η', hη', ξ', hξ', h', rfl⟩
    exact ⟨ξ'.geomInv, hξ', η'.geomInv, hη', h'.symm, (geomInv_geomComp h').symm⟩

@[simp, grind =] theorem left_image_setInv (A : Set (Quiver.Total X)) :
    Quiver.Total.left '' setInv A = Quiver.Total.right '' A := by
  ext x; simp only [mem_image, mem_setInv_iff]
  exact ⟨fun ⟨ξ, hξ, hx⟩ ↦ ⟨ξ.geomInv, hξ, hx⟩, fun ⟨ξ, hξ, hx⟩ ↦ ⟨ξ.geomInv, by simpa, hx⟩⟩

@[simp, grind =] theorem right_image_setInv (A : Set (Quiver.Total X)) :
    Quiver.Total.right '' setInv A = Quiver.Total.left '' A := by
  simpa only [setInv_setInv] using (left_image_setInv (setInv A)).symm

/-- Continuity of geometric composition on $\{(\xi, \eta) \mid d(\xi) = r(\eta)\}$. -/
theorem continuous_geomComp [TopologicalSpace X] [TopologicalSpace (Quiver.Total X)]
    [TauCeti.IsTopologicalGroupoid X] :
    Continuous (fun p : {p : Quiver.Total X × Quiver.Total X // p.1.left = p.2.right} ↦
      geomComp p.2) :=
  TauCeti.IsTopologicalGroupoid.continuous_comp.comp
    (((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk fun p ↦ p.2.symm)
end Groupoid

end Quiver.Total

namespace CategoryTheory

/-- A continuous left action of a topological groupoid `X` on a topological space `S` along a
continuous anchor map `anchor : S → X`, defined on $\{(\xi, \sigma) \mid d(\xi) = \rho(\sigma)\}$.
Surjectivity of `anchor` is separated as `TopologicalGroupoidAction.IsSurjectiveAnchor`. -/
@[ext]
structure TopologicalGroupoidAction (X S : Type*) [Category X] [IsGroupoid X]
    [TopologicalSpace X] [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X]
    [TopologicalSpace S] where
  /-- The anchor map $\rho : \Sigma \to X$ into the unit space. -/
  anchor : S → X
  /-- Continuity of the anchor map $\rho : \Sigma \to X$. -/
  continuous_anchor : Continuous anchor
  /-- Continuous action map $\kappa : \Xi \bowtie \Sigma \to \Sigma$. -/
  act : {p : Quiver.Total X × S // p.1.left = anchor p.2} → S
  /-- Continuity of the action map on the subspace $\Xi \bowtie \Sigma$. -/
  continuous_act : Continuous act
  /-- Units act as the identity: $\rho(\sigma) \bullet \sigma = \sigma$. -/
  act_unit : ∀ σ : S, act ⟨(Quiver.Total.unit (anchor σ), σ), rfl⟩ = σ
  /-- Equivariance of the anchor map: $\rho(\xi \bullet \sigma) = r(\xi)$. -/
  anchor_act : ∀ (ξ : Quiver.Total X) (σ : S) (h : ξ.left = anchor σ),
    anchor (act ⟨(ξ, σ), h⟩) = ξ.right
  /-- Associativity $(\xi \eta) \bullet \sigma = \xi \bullet (\eta \bullet \sigma)$. -/
  act_geomComp : ∀ {ξ η : Quiver.Total X} {σ : S} (hξη : ξ.left = η.right)
    (hη : η.left = anchor σ),
    act ⟨(Quiver.Total.geomComp hξη, σ), (Quiver.Total.geomComp_left hξη).trans hη⟩ =
      act ⟨(ξ, act ⟨(η, σ), hη⟩), hξη.trans (anchor_act η σ hη).symm⟩

namespace TopologicalGroupoidAction

section Basic
variable {X S : Type*} [Category X] [IsGroupoid X] [TopologicalSpace X]
  [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X] [TopologicalSpace S]

/-- Surjectivity predicate on the anchor map $\rho : \Sigma \to X$ of a groupoid action. -/
def IsSurjectiveAnchor (κ : TopologicalGroupoidAction X S) : Prop := Function.Surjective κ.anchor

theorem isSurjectiveAnchor_def (κ : TopologicalGroupoidAction X S) :
    κ.IsSurjectiveAnchor = Function.Surjective κ.anchor := rfl

@[simp, grind =] theorem isSurjectiveAnchor_iff {κ : TopologicalGroupoidAction X S} :
    κ.IsSurjectiveAnchor ↔ Function.Surjective κ.anchor := Iff.rfl

/-- Constructs a `TopologicalGroupoidAction` from the composable-pair condition, recovering
`anchor_act` by specializing $\xi = \mathrm{unit}(r(\eta))$. -/
def mkOfComposable (ρ : S → X) (hρ : Continuous ρ)
    (α : {p : Quiver.Total X × S // p.1.left = ρ p.2} → S) (hα : Continuous α)
    (h1 : ∀ σ : S, α ⟨(Quiver.Total.unit (ρ σ), σ), rfl⟩ = σ)
    (hcomp : ∀ {ξ η : Quiver.Total X} {σ : S},
      ξ.left = η.right → (hη : η.left = ρ σ) → ξ.left = ρ (α ⟨(η, σ), hη⟩))
    (hmul : ∀ {ξ η : Quiver.Total X} {σ : S} (hξη : ξ.left = η.right) (hη : η.left = ρ σ),
      α ⟨(Quiver.Total.geomComp hξη, σ), (Quiver.Total.geomComp_left hξη).trans hη⟩ =
        α ⟨(ξ, α ⟨(η, σ), hη⟩), hcomp hξη hη⟩) :
    TopologicalGroupoidAction X S where
  anchor := ρ
  continuous_anchor := hρ
  act := α
  continuous_act := hα
  act_unit := h1
  anchor_act η _ hη := (hcomp (ξ := Quiver.Total.unit η.right) rfl hη).symm
  act_geomComp := hmul

/-- Pointwise partial action $\xi \bullet_\kappa \sigma$ for $d(\xi) = \rho(\sigma)$. -/
def smul (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X) (σ : S)
    (h : ξ.left = κ.anchor σ) : S := κ.act ⟨(ξ, σ), h⟩

theorem smul_def (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X) (σ : S)
    (h : ξ.left = κ.anchor σ) : κ.smul ξ σ h = κ.act ⟨(ξ, σ), h⟩ := rfl

@[simp, grind =] theorem act_mk (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X) (σ : S)
    (h : ξ.left = κ.anchor σ) : κ.act ⟨(ξ, σ), h⟩ = κ.smul ξ σ h := rfl

/-- `smul` depends only on the arrow and the point, not on the proof of anchor compatibility. -/
theorem smul_congr (κ : TopologicalGroupoidAction X S) {ξ ξ' : Quiver.Total X} {σ σ' : S}
    (hξ : ξ = ξ') (hσ : σ = σ') (h : ξ.left = κ.anchor σ) (h' : ξ'.left = κ.anchor σ') :
    κ.smul ξ σ h = κ.smul ξ' σ' h' := by subst hξ hσ; rfl

@[simp, grind =] theorem smul_unit (κ : TopologicalGroupoidAction X S) (σ : S) :
    κ.smul (Quiver.Total.unit (κ.anchor σ)) σ rfl = σ := κ.act_unit σ

@[simp, grind =] theorem anchor_smul (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X)
    (σ : S) (h : ξ.left = κ.anchor σ) : κ.anchor (κ.smul ξ σ h) = ξ.right := κ.anchor_act ξ σ h

/-- Associativity $(\xi \eta) \bullet \sigma = \xi \bullet (\eta \bullet \sigma)$ for `smul`. -/
theorem smul_geomComp (κ : TopologicalGroupoidAction X S) {ξ η : Quiver.Total X} {σ : S}
    (hξη : ξ.left = η.right) (hη : η.left = κ.anchor σ) :
    κ.smul (Quiver.Total.geomComp hξη) σ ((Quiver.Total.geomComp_left hξη).trans hη) =
      κ.smul ξ (κ.smul η σ hη) (hξη.trans (κ.anchor_smul η σ hη).symm) := κ.act_geomComp hξη hη

/-- Inversion cancellation $\xi^{-1} \bullet (\xi \bullet \sigma) = \sigma$. -/
@[simp, grind =] theorem smul_geomInv_smul (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X)
    (σ : S) (h : ξ.left = κ.anchor σ) :
    κ.smul ξ.geomInv (κ.smul ξ σ h) (κ.anchor_smul ξ σ h).symm = σ := by
  rw [← κ.smul_geomComp (ξ := ξ.geomInv) (η := ξ) rfl h]
  exact (κ.smul_congr ((Quiver.Total.geomInv_geomComp_self ξ).trans (congrArg _ h))
    rfl _ rfl).trans (κ.smul_unit σ)

/-- Setwise groupoid action $\mathsf{A} \bullet M$. -/
def setAction (κ : TopologicalGroupoidAction X S) (A : Set (Quiver.Total X)) (M : Set S) : Set S :=
  {τ | ∃ ξ ∈ A, ∃ σ ∈ M, ∃ h : ξ.left = κ.anchor σ, κ.smul ξ σ h = τ}

theorem setAction_def (κ : TopologicalGroupoidAction X S) (A : Set (Quiver.Total X)) (M : Set S) :
    κ.setAction A M = {τ | ∃ ξ ∈ A, ∃ σ ∈ M, ∃ h : ξ.left = κ.anchor σ, κ.smul ξ σ h = τ} := rfl

@[simp, grind =] theorem mem_setAction_iff {κ : TopologicalGroupoidAction X S}
    {A : Set (Quiver.Total X)} {M : Set S} {τ : S} :
    τ ∈ κ.setAction A M ↔ ∃ ξ ∈ A, ∃ σ ∈ M, ∃ h : ξ.left = κ.anchor σ, κ.smul ξ σ h = τ := Iff.rfl

/-- Single-arrow image $\xi \bullet M = \{\xi\} \bullet M$. -/
def arrowImage (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X) (M : Set S) : Set S :=
  κ.setAction {ξ} M

theorem arrowImage_def (κ : TopologicalGroupoidAction X S) (ξ : Quiver.Total X) (M : Set S) :
    κ.arrowImage ξ M = κ.setAction {ξ} M := rfl

@[simp, grind =] theorem mem_arrowImage_iff {κ : TopologicalGroupoidAction X S}
    {ξ : Quiver.Total X} {M : Set S} {τ : S} :
    τ ∈ κ.arrowImage ξ M ↔ ∃ σ ∈ M, ∃ h : ξ.left = κ.anchor σ, κ.smul ξ σ h = τ := by
  simp [arrowImage_def]

/-- Compatibility $(\mathsf{A}\mathsf{B}) \bullet M = \mathsf{A} \bullet (\mathsf{B} \bullet M)$. -/
theorem setAction_setMul (κ : TopologicalGroupoidAction X S) (A B : Set (Quiver.Total X))
    (M : Set S) : κ.setAction (Quiver.Total.setMul A B) M = κ.setAction A (κ.setAction B M) := by
  ext τ; simp only [mem_setAction_iff, Quiver.Total.mem_setMul_iff]; constructor
  · rintro ⟨_, ⟨ξ, hξ, η, hη, hξη, rfl⟩, σ, hσ, hcomp_σ, rfl⟩
    have hησ : η.left = κ.anchor σ := (Quiver.Total.geomComp_left hξη).symm.trans hcomp_σ
    exact ⟨ξ, hξ, κ.smul η σ hησ, ⟨η, hη, σ, hσ, hησ, rfl⟩,
      hξη.trans (κ.anchor_smul η σ hησ).symm,
      (κ.smul_geomComp hξη hησ).symm.trans (κ.smul_congr rfl rfl _ hcomp_σ)⟩
  · rintro ⟨ξ, hξ, _, ⟨η, hη, σ, hσ, hησ, rfl⟩, hξ', rfl⟩
    have hξη : ξ.left = η.right := hξ'.trans (κ.anchor_smul η σ hησ)
    exact ⟨Quiver.Total.geomComp hξη, ⟨ξ, hξ, η, hη, hξη, rfl⟩, σ, hσ,
      (Quiver.Total.geomComp_left hξη).trans hησ, κ.smul_geomComp hξη hησ⟩

/-- Orbit equivalence relation $\sigma \mathrel{\sim_\kappa} \tau$. -/
def OrbitRel (κ : TopologicalGroupoidAction X S) (σ τ : S) : Prop :=
  ∃ (ξ : Quiver.Total X) (h : ξ.left = κ.anchor σ), κ.smul ξ σ h = τ

theorem orbitRel_def (κ : TopologicalGroupoidAction X S) (σ τ : S) :
    κ.OrbitRel σ τ = ∃ (ξ : Quiver.Total X) (h : ξ.left = κ.anchor σ), κ.smul ξ σ h = τ := rfl

@[simp, grind =] theorem orbitRel_iff {κ : TopologicalGroupoidAction X S} {σ τ : S} :
    κ.OrbitRel σ τ ↔ ∃ (ξ : Quiver.Total X) (h : ξ.left = κ.anchor σ), κ.smul ξ σ h = τ := Iff.rfl

/-- Reflexivity of `OrbitRel` via the unit arrow at $\rho(\sigma)$. -/
@[refl] theorem OrbitRel.refl (κ : TopologicalGroupoidAction X S) (σ : S) : κ.OrbitRel σ σ :=
  ⟨Quiver.Total.unit (κ.anchor σ), rfl, κ.smul_unit σ⟩

/-- Symmetry of `OrbitRel` via arrow inversion `Quiver.Total.geomInv`. -/
theorem OrbitRel.symm {κ : TopologicalGroupoidAction X S} {σ τ : S} (h : κ.OrbitRel σ τ) :
    κ.OrbitRel τ σ :=
  let ⟨ξ, hξ, hτ⟩ := h; hτ ▸ ⟨ξ.geomInv, (κ.anchor_smul ξ σ hξ).symm, κ.smul_geomInv_smul ξ σ hξ⟩

/-- Transitivity of `OrbitRel` via geometric arrow composition `Quiver.Total.geomComp`. -/
theorem OrbitRel.trans {κ : TopologicalGroupoidAction X S} {σ τ υ : S} (h₁ : κ.OrbitRel σ τ)
    (h₂ : κ.OrbitRel τ υ) : κ.OrbitRel σ υ := by
  rcases h₁ with ⟨η, hη, rfl⟩; rcases h₂ with ⟨ξ, hξ, rfl⟩
  have hξη : ξ.left = η.right := hξ.trans (κ.anchor_smul η σ hη)
  exact ⟨Quiver.Total.geomComp hξη, (Quiver.Total.geomComp_left hξη).trans hη,
    κ.smul_geomComp hξη hη⟩

/-- `OrbitRel` is an equivalence relation on `S`. -/
theorem equivalence_orbitRel (κ : TopologicalGroupoidAction X S) : _root_.Equivalence κ.OrbitRel :=
  ⟨OrbitRel.refl κ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Orbit equivalence bundled as a `Setoid`. -/
def orbitSetoid (κ : TopologicalGroupoidAction X S) : Setoid S :=
  ⟨κ.OrbitRel, equivalence_orbitRel κ⟩

theorem orbitSetoid_def (κ : TopologicalGroupoidAction X S) :
    κ.orbitSetoid = ⟨κ.OrbitRel, equivalence_orbitRel κ⟩ := rfl

/-- Orbit $\mathfrak{O}_\sigma = \{\tau \in \Sigma \mid \sigma \mathrel{\sim_\kappa} \tau\}$. -/
def orbit (κ : TopologicalGroupoidAction X S) (σ : S) : Set S := {τ | κ.OrbitRel σ τ}

theorem orbit_def (κ : TopologicalGroupoidAction X S) (σ : S) :
    κ.orbit σ = {τ | κ.OrbitRel σ τ} := rfl

@[simp, grind =] theorem mem_orbit_iff {κ : TopologicalGroupoidAction X S} {σ τ : S} :
    τ ∈ κ.orbit σ ↔ κ.OrbitRel σ τ := Iff.rfl

/-- Source-fiber description $\mathfrak{O}_\sigma = \Xi_{\rho(\sigma)} \bullet \{\sigma\}$. -/
theorem orbit_eq_setAction_sourceSet (κ : TopologicalGroupoidAction X S) (σ : S) :
    κ.orbit σ = κ.setAction (Quiver.Total.sourceSet {κ.anchor σ}) {σ} := by
  ext τ; simp only [mem_orbit_iff, orbitRel_iff, mem_setAction_iff, Quiver.Total.mem_sourceSet_iff,
    mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨ξ, h, hτ⟩ ↦ ⟨ξ, h, h, hτ⟩, fun ⟨ξ, _, h, hτ⟩ ↦ ⟨ξ, h, hτ⟩⟩

/-- Invariance of $M \subseteq \Sigma$: $\xi \bullet M \subseteq M$ for every arrow $\xi$. -/
def IsInvariant (κ : TopologicalGroupoidAction X S) (M : Set S) : Prop :=
  ∀ ξ : Quiver.Total X, κ.arrowImage ξ M ⊆ M

theorem isInvariant_def (κ : TopologicalGroupoidAction X S) (M : Set S) :
    κ.IsInvariant M = ∀ ξ : Quiver.Total X, κ.arrowImage ξ M ⊆ M := rfl

@[simp, grind =] theorem isInvariant_iff {κ : TopologicalGroupoidAction X S} {M : Set S} :
    κ.IsInvariant M ↔ ∀ ξ : Quiver.Total X, κ.arrowImage ξ M ⊆ M := Iff.rfl

/-- A subset $M \subseteq \Sigma$ is $\kappa$-invariant iff it is saturated under `OrbitRel`. -/
theorem isInvariant_iff_orbitRel {κ : TopologicalGroupoidAction X S} {M : Set S} :
    κ.IsInvariant M ↔ ∀ ⦃σ τ : S⦄, σ ∈ M → κ.OrbitRel σ τ → τ ∈ M :=
  ⟨fun hM σ _ hσ ⟨ξ, hξ, hτ⟩ ↦ hτ ▸ hM ξ (mem_arrowImage_iff.mpr ⟨σ, hσ, hξ, rfl⟩),
    fun hsat _ _ hτ ↦
      let ⟨_, hσ, hξ, hEq⟩ := mem_arrowImage_iff.mp hτ; hEq ▸ hsat hσ ⟨_, hξ, rfl⟩⟩

/-- Binary unions of invariant subsets are invariant. -/
theorem IsInvariant.union {κ : TopologicalGroupoidAction X S} {M N : Set S}
    (hM : κ.IsInvariant M) (hN : κ.IsInvariant N) : κ.IsInvariant (M ∪ N) :=
  isInvariant_iff_orbitRel.mpr fun _ _ hστ hrel ↦
    hστ.elim (fun h ↦ Or.inl (isInvariant_iff_orbitRel.mp hM h hrel))
      (fun h ↦ Or.inr (isInvariant_iff_orbitRel.mp hN h hrel))

/-- Binary intersections of invariant subsets are invariant. -/
theorem IsInvariant.inter {κ : TopologicalGroupoidAction X S} {M N : Set S}
    (hM : κ.IsInvariant M) (hN : κ.IsInvariant N) : κ.IsInvariant (M ∩ N) :=
  isInvariant_iff_orbitRel.mpr fun _ _ hστ hrel ↦
    ⟨isInvariant_iff_orbitRel.mp hM hστ.1 hrel, isInvariant_iff_orbitRel.mp hN hστ.2 hrel⟩

/-- Complements of invariant subsets are invariant. -/
theorem IsInvariant.compl {κ : TopologicalGroupoidAction X S} {M : Set S}
    (hM : κ.IsInvariant M) : κ.IsInvariant Mᶜ :=
  isInvariant_iff_orbitRel.mpr fun _ _ hσ hrel hτ ↦
    hσ (isInvariant_iff_orbitRel.mp hM hτ hrel.symm)

/-- When the groupoid source map is open, topological `closure` preserves invariance. -/
theorem IsInvariant.closure_of_isOpenMap_source {κ : TopologicalGroupoidAction X S}
    (hs : IsOpenMap (Quiver.Total.left : Quiver.Total X → X)) {M : Set S}
    (hM : κ.IsInvariant M) : κ.IsInvariant (closure M) := by
  rw [isInvariant_iff_orbitRel]; rintro σ _ hσ ⟨ξ, hξ, rfl⟩
  refine mem_closure_iff.mpr fun W hW hτW ↦ ?_
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (hW.preimage κ.continuous_act)
  let p₀ : {p : Quiver.Total X × S // p.1.left = κ.anchor p.2} := ⟨(ξ, σ), hξ⟩
  have hp₀ : p₀ ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact hτW
  obtain ⟨U, V, hU, hξU, hV, hσV, hUV⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds hp₀)
  have hV' : IsOpen (V ∩ κ.anchor ⁻¹' (Quiver.Total.left '' U)) :=
    hV.inter ((hs U hU).preimage κ.continuous_anchor)
  obtain ⟨σ', ⟨hσ'V, ξ', hξ'U, hξ'⟩, hσ'M⟩ := mem_closure_iff.mp hσ _ hV' ⟨hσV, ⟨ξ, hξU, hξ⟩⟩
  refine ⟨κ.smul ξ' σ' hξ', ?_, isInvariant_iff_orbitRel.mp hM hσ'M ⟨ξ', hξ', rfl⟩⟩
  have hmem : (⟨(ξ', σ'), hξ'⟩ : {p : Quiver.Total X × S // p.1.left = κ.anchor p.2}) ∈
      Subtype.val ⁻¹' O := hUV ⟨hξ'U, hσ'V⟩
  rwa [hOeq] at hmem

/-- Over an étale topological groupoid, topological `closure` preserves invariance. -/
theorem IsInvariant.closure {κ : TopologicalGroupoidAction X S} [IsEtaleCategory X] {M : Set S}
    (hM : κ.IsInvariant M) : κ.IsInvariant (closure M) :=
  hM.closure_of_isOpenMap_source (IsEtaleCategory.isLocalHomeomorph_source (C := X)).isOpenMap
end Basic

section CanonicalExamples
variable {X : Type*} [Category X] [IsGroupoid X] [TopologicalSpace X]
  [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X]

variable (X) in
/-- Canonical continuous action of a topological groupoid `X` on its unit space `X`. -/
def unitSpaceAction : TopologicalGroupoidAction X X where
  anchor := id
  continuous_anchor := continuous_id
  act p := p.1.1.right
  continuous_act := TauCeti.IsTopologicalGroupoid.continuous_target.comp
    (continuous_fst.comp continuous_subtype_val)
  act_unit _ := rfl
  anchor_act _ _ _ := rfl
  act_geomComp hξη _ := Quiver.Total.geomComp_right hξη

variable (X) in
@[simp, grind =] theorem unitSpaceAction_anchor : (unitSpaceAction X).anchor = (id : X → X) := rfl

@[simp, grind =] theorem unitSpaceAction_smul (ξ : Quiver.Total X) (x : X) (h : ξ.left = x) :
    (unitSpaceAction X).smul ξ x h = ξ.right := rfl

variable (X) in
/-- The canonical action on the unit space has surjective anchor. -/
theorem isSurjectiveAnchor_unitSpaceAction : (unitSpaceAction X).IsSurjectiveAnchor :=
  Function.surjective_id

/-- Conjugation formula $\xi x \xi^{-1} = \xi * x$ for the canonical action on the unit space. -/
theorem unit_unitSpaceAction_smul_eq_conj (ξ : Quiver.Total X) (x : X) (h : ξ.left = x) :
    Quiver.Total.unit ((unitSpaceAction X).smul ξ x h) =
      Quiver.Total.geomComp (ξ := Quiver.Total.geomComp (ξ := ξ) (η := Quiver.Total.unit x) h)
        (η := ξ.geomInv)
        ((Quiver.Total.geomComp_left (ξ := ξ) (η := Quiver.Total.unit x) h).trans h.symm) :=
  (Quiver.Total.geomComp_unit_geomInv ξ h).symm

variable (X) in
/-- Canonical continuous left action of `X` on `Quiver.Total X` along $r = \mathrm{right}$. -/
def selfLeftAction : TopologicalGroupoidAction X (Quiver.Total X) where
  anchor := Quiver.Total.right
  continuous_anchor := TauCeti.IsTopologicalGroupoid.continuous_target
  act p := Quiver.Total.geomComp p.2
  continuous_act := Quiver.Total.continuous_geomComp
  act_unit η := Quiver.Total.unit_geomComp_left η rfl
  anchor_act _ _ h := Quiver.Total.geomComp_right h
  act_geomComp hξη hη := Quiver.Total.geomComp_assoc hξη hη

variable (X) in
@[simp, grind =] theorem selfLeftAction_anchor :
    (selfLeftAction X).anchor = (Quiver.Total.right : Quiver.Total X → X) := rfl

@[simp, grind =] theorem selfLeftAction_smul (ξ η : Quiver.Total X) (h : ξ.left = η.right) :
    (selfLeftAction X).smul ξ η h = Quiver.Total.geomComp h := rfl

variable (X) in
/-- The left multiplication action of a topological groupoid on itself has surjective anchor. -/
theorem isSurjectiveAnchor_selfLeftAction : (selfLeftAction X).IsSurjectiveAnchor :=
  fun x ↦ ⟨Quiver.Total.unit x, rfl⟩
end CanonicalExamples

end TopologicalGroupoidAction

/-- An open bisection of an étale topological groupoid `X`: an open subset of `Quiver.Total X` on
which both `Quiver.Total.left` and `Quiver.Total.right` are injective. -/
@[ext]
structure Bisection (X : Type*) [Category X] [IsGroupoid X] [TopologicalSpace X]
    [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X] [IsEtaleCategory X] where
  /-- Underlying open subset of total arrows $\mathsf{A} \subseteq \mathrm{Total}(X)$. -/
  carrier : Set (Quiver.Total X)
  /-- Openness of `carrier` in `Quiver.Total X`. -/
  isOpen' : IsOpen carrier
  /-- Source injectivity on `carrier`. -/
  injOn_left' : Set.InjOn Quiver.Total.left carrier
  /-- Target injectivity on `carrier`. -/
  injOn_right' : Set.InjOn Quiver.Total.right carrier

namespace Bisection

variable {X : Type*} [Category X] [IsGroupoid X] [TopologicalSpace X]
  [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X] [IsEtaleCategory X]

/-- `SetLike` instance viewing `Bisection X` as subsets of `Quiver.Total X`. -/
instance instSetLike : SetLike (Bisection X) (Quiver.Total X) where
  coe := carrier
  coe_injective _ _ := Bisection.ext

@[simp, grind =] theorem coe_mk (c : Set (Quiver.Total X)) (ho : IsOpen c)
    (hl : Set.InjOn Quiver.Total.left c) (hr : Set.InjOn Quiver.Total.right c) :
    ((⟨c, ho, hl, hr⟩ : Bisection X) : Set (Quiver.Total X)) = c := rfl

@[simp, grind =] theorem mem_mk {c : Set (Quiver.Total X)} {ho : IsOpen c}
    {hl : Set.InjOn Quiver.Total.left c} {hr : Set.InjOn Quiver.Total.right c}
    {ξ : Quiver.Total X} : ξ ∈ (⟨c, ho, hl, hr⟩ : Bisection X) ↔ ξ ∈ c := Iff.rfl

/-- Every bundled `Bisection X` is open in `Quiver.Total X`. -/
theorem isOpen (A : Bisection X) : IsOpen (A : Set (Quiver.Total X)) := A.isOpen'

/-- The source map `Quiver.Total.left` is injective on every bisection. -/
theorem injOn_left (A : Bisection X) : Set.InjOn Quiver.Total.left (A : Set (Quiver.Total X)) :=
  A.injOn_left'

/-- The target map `Quiver.Total.right` is injective on every bisection. -/
theorem injOn_right (A : Bisection X) : Set.InjOn Quiver.Total.right (A : Set (Quiver.Total X)) :=
  A.injOn_right'

/-- Source domain $d(\mathsf{A}) \subseteq X$ of an open bisection $\mathsf{A}$. -/
def sourceDom (A : Bisection X) : Set X := Quiver.Total.left '' (A : Set (Quiver.Total X))

theorem sourceDom_def (A : Bisection X) :
    A.sourceDom = Quiver.Total.left '' (A : Set (Quiver.Total X)) := rfl

@[simp, grind =] theorem mem_sourceDom_iff {A : Bisection X} {x : X} :
    x ∈ A.sourceDom ↔ ∃ ξ ∈ A, ξ.left = x := Iff.rfl

/-- The source domain $d(\mathsf{A})$ of an open bisection is open in $X$. -/
theorem isOpen_sourceDom (A : Bisection X) : IsOpen A.sourceDom :=
  (IsEtaleCategory.isLocalHomeomorph_source (C := X)).isOpenMap (A : Set (Quiver.Total X)) A.isOpen

/-- Target domain $r(\mathsf{A}) \subseteq X$ of an open bisection $\mathsf{A}$. -/
def targetDom (A : Bisection X) : Set X := Quiver.Total.right '' (A : Set (Quiver.Total X))

theorem targetDom_def (A : Bisection X) :
    A.targetDom = Quiver.Total.right '' (A : Set (Quiver.Total X)) := rfl

@[simp, grind =] theorem mem_targetDom_iff {A : Bisection X} {y : X} :
    y ∈ A.targetDom ↔ ∃ ξ ∈ A, ξ.right = y := Iff.rfl

/-- The target domain $r(\mathsf{A})$ of an open bisection is open in $X$. -/
theorem isOpen_targetDom (A : Bisection X) : IsOpen A.targetDom :=
  (IsEtaleCategory.isLocalHomeomorph_target (C := X)).isOpenMap (A : Set (Quiver.Total X)) A.isOpen

/-- Empty bisection $\emptyset \in \mathrm{Bis}(\Xi)$. -/
instance instEmptyCollection : EmptyCollection (Bisection X) where
  emptyCollection := ⟨∅, isOpen_empty, Set.injOn_empty _, Set.injOn_empty _⟩

@[simp, norm_cast, grind =] theorem coe_empty :
    ((∅ : Bisection X) : Set (Quiver.Total X)) = ∅ := rfl

/-- Inclusion partial order on `Bisection X`. -/
instance instPartialOrder : PartialOrder (Bisection X) := PartialOrder.ofSetLike (Bisection X)

/-- Bottom (empty) bisection on `Bisection X`. -/
instance instOrderBot : OrderBot (Bisection X) where
  bot := ∅
  bot_le _ _ := False.elim

@[simp, norm_cast, grind =] theorem coe_bot :
    ((⊥ : Bisection X) : Set (Quiver.Total X)) = ∅ := rfl

@[simp] theorem notMem_bot (ξ : Quiver.Total X) : ξ ∉ (⊥ : Bisection X) := id

/-- Binary intersection of open bisections. -/
instance instInter : Inter (Bisection X) where
  inter A B := ⟨(A : Set (Quiver.Total X)) ∩ B, A.isOpen.inter B.isOpen,
    A.injOn_left.mono inter_subset_left, A.injOn_right.mono inter_subset_left⟩

@[simp, norm_cast, grind =] theorem coe_inter (A B : Bisection X) :
    ((A ∩ B : Bisection X) : Set (Quiver.Total X)) = (A : Set (Quiver.Total X)) ∩ B := rfl

@[simp, grind =] theorem mem_inter_iff {A B : Bisection X} {ξ : Quiver.Total X} :
    ξ ∈ (A ∩ B : Bisection X) ↔ ξ ∈ A ∧ ξ ∈ B := Iff.rfl

/-- Semilattice-infimum structure on `Bisection X` given by binary set intersection. -/
instance instSemilatticeInf : SemilatticeInf (Bisection X) where
  inf A B := A ∩ B
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂

@[simp, norm_cast, grind =] theorem coe_inf (A B : Bisection X) :
    ((A ⊓ B : Bisection X) : Set (Quiver.Total X)) = (A : Set (Quiver.Total X)) ∩ B := rfl

/-- Unit bisection $\mathrm{unit}(U) \in \mathrm{Bis}(\Xi)$ for $U \in \Omega(X)$. -/
def ofOpen (U : TopologicalSpace.Opens X) : Bisection X where
  carrier := Quiver.Total.unit '' (U : Set X)
  isOpen' :=
    (IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := X)).isOpenMap U U.isOpen
  injOn_left' := by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ (h : x = y); exact congrArg _ h
  injOn_right' := by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ (h : x = y); exact congrArg _ h

theorem ofOpen_def (U : TopologicalSpace.Opens X) :
    (ofOpen U : Set (Quiver.Total X)) = Quiver.Total.unit '' (U : Set X) := rfl

@[simp, norm_cast, grind =] theorem coe_ofOpen (U : TopologicalSpace.Opens X) :
    ((ofOpen U : Bisection X) : Set (Quiver.Total X)) = Quiver.Total.unit '' (U : Set X) := rfl

@[simp, grind =] theorem mem_ofOpen_iff {U : TopologicalSpace.Opens X} {ξ : Quiver.Total X} :
    ξ ∈ ofOpen U ↔ ∃ x ∈ U, Quiver.Total.unit x = ξ := Iff.rfl

@[simp, grind =] theorem sourceDom_ofOpen (U : TopologicalSpace.Opens X) :
    (ofOpen U).sourceDom = (U : Set X) :=
  Set.ext fun x ↦ ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩

@[simp, grind =] theorem targetDom_ofOpen (U : TopologicalSpace.Opens X) :
    (ofOpen U).targetDom = (U : Set X) :=
  Set.ext fun x ↦ ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩

@[simp, grind =] theorem ofOpen_le_ofOpen_iff {U V : TopologicalSpace.Opens X} :
    ofOpen U ≤ ofOpen V ↔ U ≤ V := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩; exact Quiver.Total.unit_injective hyx ▸ hy
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩

/-- Semigroup structure on `Bisection X` under geometric product `Quiver.Total.setMul`, proved open
without Hausdorffness via `TauCeti.eventually_exists_comp_eq` and openness of the étale source. -/
instance instSemigroup : Semigroup (Bisection X) where
  mul A B :=
    { carrier := Quiver.Total.setMul A B
      isOpen' := isOpen_iff_mem_nhds.mpr <| by
        rintro _ ⟨ξ, hξ, η, hη, h, rfl⟩
        filter_upwards [TauCeti.eventually_exists_comp_eq
          (IsEtaleCategory.isLocalHomeomorph_source (C := X)).isOpenMap h.symm
          (B.isOpen.mem_nhds hη) (A.isOpen.mem_nhds hξ)] with c ⟨η', hη', ξ', hξ', h', hc⟩
        exact ⟨ξ', hξ', η', hη', h'.symm, hc⟩
      injOn_left' := by
        rintro _ ⟨ξ₁, hξ₁, η₁, hη₁, h₁, rfl⟩ _ ⟨ξ₂, hξ₂, η₂, hη₂, h₂, rfl⟩ hl
        rw [Quiver.Total.geomComp_left, Quiver.Total.geomComp_left] at hl
        have hη : η₁ = η₂ := B.injOn_left hη₁ hη₂ hl; subst hη
        exact Quiver.Total.geomComp_congr (A.injOn_left hξ₁ hξ₂ (h₁.trans h₂.symm)) rfl h₁ h₂
      injOn_right' := by
        rintro _ ⟨ξ₁, hξ₁, η₁, hη₁, h₁, rfl⟩ _ ⟨ξ₂, hξ₂, η₂, hη₂, h₂, rfl⟩ hr
        rw [Quiver.Total.geomComp_right, Quiver.Total.geomComp_right] at hr
        have hξ : ξ₁ = ξ₂ := A.injOn_right hξ₁ hξ₂ hr; subst hξ
        exact Quiver.Total.geomComp_congr rfl (B.injOn_right hη₁ hη₂ (h₁.symm.trans h₂)) h₁ h₂ }
  mul_assoc A B C := SetLike.ext' (Quiver.Total.setMul_assoc (A : Set (Quiver.Total X)) B C)

@[simp, norm_cast, grind =] theorem coe_mul (A B : Bisection X) :
    ((A * B : Bisection X) : Set (Quiver.Total X)) = Quiver.Total.setMul A B := rfl

@[simp, grind =] theorem mem_mul_iff {A B : Bisection X} {ζ : Quiver.Total X} :
    ζ ∈ A * B ↔ ∃ ξ ∈ A, ∃ η ∈ B, ∃ h : ξ.left = η.right, Quiver.Total.geomComp h = ζ := Iff.rfl

/-- Multiplicative identity bisection $1 = \mathrm{range}(\mathrm{unit})$. -/
instance instOne : One (Bisection X) where
  one :=
    { carrier := Set.range Quiver.Total.unit
      isOpen' :=
        (IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := X)).isOpen_range
      injOn_left' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ (h : x = y); exact congrArg _ h
      injOn_right' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ (h : x = y); exact congrArg _ h }

@[simp, norm_cast, grind =] theorem coe_one :
    ((1 : Bisection X) : Set (Quiver.Total X)) = Set.range Quiver.Total.unit := rfl

@[simp, grind =] theorem mem_one_iff {ξ : Quiver.Total X} :
    ξ ∈ (1 : Bisection X) ↔ ξ ∈ Set.range Quiver.Total.unit := Iff.rfl

@[simp, grind =] theorem sourceDom_one : (1 : Bisection X).sourceDom = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨Quiver.Total.unit x, ⟨x, rfl⟩, rfl⟩⟩

@[simp, grind =] theorem targetDom_one : (1 : Bisection X).targetDom = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨Quiver.Total.unit x, ⟨x, rfl⟩, rfl⟩⟩

/-- Monoid structure on open bisections `Bisection X` of an étale topological groupoid. -/
instance instMonoid : Monoid (Bisection X) where
  one_mul A := SetLike.ext' (Quiver.Total.range_unit_setMul (A : Set (Quiver.Total X)))
  mul_one A := SetLike.ext' (Quiver.Total.setMul_range_unit (A : Set (Quiver.Total X)))

@[simp, grind =] theorem ofOpen_mul_ofOpen (U V : TopologicalSpace.Opens X) :
    ofOpen U * ofOpen V = ofOpen (U ⊓ V) := by
  apply SetLike.ext; intro ξ
  simp only [mem_mul_iff, mem_ofOpen_iff, TopologicalSpace.Opens.mem_inf]; constructor
  · rintro ⟨_, ⟨x, hxU, rfl⟩, _, ⟨y, hyV, rfl⟩, (hxy : x = y), rfl⟩
    subst hxy; exact ⟨x, ⟨hxU, hyV⟩, (Quiver.Total.unit_geomComp_left _ rfl).symm⟩
  · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
    exact ⟨_, ⟨x, hxU, rfl⟩, _, ⟨x, hxV, rfl⟩, rfl, Quiver.Total.unit_geomComp_left _ rfl⟩

/-- Involutive anti-multiplicative `StarMul` structure on `Bisection X` given by `setInv`. -/
noncomputable instance instStarMul : StarMul (Bisection X) where
  star A :=
    { carrier := Quiver.Total.setInv A
      isOpen' := by
        have h_eq : Quiver.Total.setInv (A : Set (Quiver.Total X)) =
            ⇑(TauCeti.IsTopologicalGroupoid.inverseHomeomorph X) ''
              (A : Set (Quiver.Total X)) := by
          ext a; simp only [Quiver.Total.setInv_def, mem_image,
            TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply, Quiver.Total.geomInv_def]
        exact h_eq ▸ (TauCeti.IsTopologicalGroupoid.inverseHomeomorph X).isOpenMap _ A.isOpen
      injOn_left' := fun a ha b hb h ↦ by
        simpa using congrArg Quiver.Total.geomInv
          (A.injOn_right (Quiver.Total.mem_setInv_iff.mp ha) (Quiver.Total.mem_setInv_iff.mp hb) h)
      injOn_right' := fun a ha b hb h ↦ by
        simpa using congrArg Quiver.Total.geomInv
          (A.injOn_left (Quiver.Total.mem_setInv_iff.mp ha) (Quiver.Total.mem_setInv_iff.mp hb) h) }
  star_involutive A := SetLike.ext' (Quiver.Total.setInv_setInv (A : Set (Quiver.Total X)))
  star_mul A B := SetLike.ext' (Quiver.Total.setInv_setMul (A : Set (Quiver.Total X)) B)

@[simp, norm_cast, grind =] theorem coe_star (A : Bisection X) :
    ((star A : Bisection X) : Set (Quiver.Total X)) = Quiver.Total.setInv A := rfl

@[simp, grind =] theorem mem_star_iff {A : Bisection X} {ξ : Quiver.Total X} :
    ξ ∈ star A ↔ ξ.geomInv ∈ A := Quiver.Total.mem_setInv_iff

@[simp, grind =] theorem sourceDom_star (A : Bisection X) : (star A).sourceDom = A.targetDom :=
  Quiver.Total.left_image_setInv (A : Set (Quiver.Total X))

@[simp, grind =] theorem targetDom_star (A : Bisection X) : (star A).targetDom = A.sourceDom :=
  Quiver.Total.right_image_setInv (A : Set (Quiver.Total X))

/-- Source-idempotent law $\mathsf{A}^{-1} \mathsf{A} = \mathrm{unit}(d(\mathsf{A}))$. -/
theorem star_mul_self (A : Bisection X) :
    star A * A = ofOpen ⟨Quiver.Total.left '' (A : Set (Quiver.Total X)),
      (IsEtaleCategory.isLocalHomeomorph_source (C := X)).isOpenMap
        (A : Set (Quiver.Total X)) A.isOpen⟩ := by
  apply SetLike.ext; intro ζ
  simp only [mem_mul_iff, mem_star_iff, mem_ofOpen_iff, TopologicalSpace.Opens.mem_mk, mem_image,
    SetLike.mem_coe]; constructor
  · rintro ⟨α, hα, η, hη, h, rfl⟩
    have hα_eq : α = η.geomInv := by
      simpa using congrArg Quiver.Total.geomInv (A.injOn_right hα hη h)
    subst hα_eq
    exact ⟨η.left, ⟨η, hη, rfl⟩,
      (Quiver.Total.geomInv_geomComp_self η).symm.trans (Quiver.Total.geomComp_congr rfl rfl _ h)⟩
  · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact ⟨ξ.geomInv, by simpa using hξ, ξ, hξ, rfl, Quiver.Total.geomInv_geomComp_self ξ⟩

/-- Target-idempotent law $\mathsf{A} \mathsf{A}^{-1} = \mathrm{unit}(r(\mathsf{A}))$. -/
theorem mul_star_self (A : Bisection X) :
    A * star A = ofOpen ⟨Quiver.Total.right '' (A : Set (Quiver.Total X)),
      (IsEtaleCategory.isLocalHomeomorph_target (C := X)).isOpenMap
        (A : Set (Quiver.Total X)) A.isOpen⟩ := by
  have h := star_mul_self (star A); rw [star_star] at h
  exact h.trans (congrArg ofOpen (TopologicalSpace.Opens.ext
    (Quiver.Total.left_image_setInv (A : Set (Quiver.Total X)))))

/-- Every idempotent bisection $E$ ($E^2 = E$) equals `ofOpen` of its source domain. -/
theorem eq_ofOpen_sourceDom_of_mul_self {E : Bisection X} (hE : E * E = E) :
    E = ofOpen ⟨E.sourceDom, E.isOpen_sourceDom⟩ := by
  have h_unit : ∀ ζ ∈ E, ζ = Quiver.Total.unit ζ.left := fun ζ hζ ↦ by
    rcases mem_mul_iff.mp (hE.symm ▸ hζ) with ⟨ξ, hξ, η, hη, hξη, hcomp⟩
    have hη_eq : η = ζ := E.injOn_left hη hζ
      ((Quiver.Total.geomComp_left hξη).symm.trans (congrArg Quiver.Total.left hcomp))
    have hξ_eq : ξ = ζ := E.injOn_right hξ hζ
      ((Quiver.Total.geomComp_right hξη).symm.trans (congrArg Quiver.Total.right hcomp))
    have hξη' : ζ.left = ζ.right := (congrArg Quiver.Total.left hξ_eq).symm.trans
      (hξη.trans (congrArg Quiver.Total.right hη_eq))
    have hcomp' : Quiver.Total.geomComp hξη' = ζ :=
      (Quiver.Total.geomComp_congr hξ_eq.symm hη_eq.symm hξη' hξη).trans hcomp
    rcases ζ with ⟨x, y, f⟩; dsimp only at hξη'; subst hξη'
    have hf : f ≫ f = f := by simpa [Quiver.Total.geomComp_def, Quiver.Total.comp_def] using hcomp'
    simp [Quiver.Total.unit_def, (cancel_epi f).mp (hf.trans (Category.comp_id f).symm)]
  apply SetLike.ext; intro ζ
  simp only [mem_ofOpen_iff, TopologicalSpace.Opens.mem_mk, mem_sourceDom_iff]
  exact ⟨fun hζ ↦ ⟨ζ.left, ⟨ζ, hζ, rfl⟩, (h_unit ζ hζ).symm⟩,
    fun ⟨_, ⟨ξ, hξ, rfl⟩, hEq⟩ ↦ hEq ▸ h_unit ξ hξ ▸ hξ⟩

/-- Open bisections of an étale topological groupoid form an inverse semigroup. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (Bisection X) where
  mul_star_mul_self A := by
    apply SetLike.ext'
    simp only [mul_star_self, coe_mul, coe_ofOpen, Quiver.Total.unit_image_setMul,
      TopologicalSpace.Opens.coe_mk]
    exact Set.ext fun ξ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ξ, h, rfl⟩⟩
  comm_of_idempotent {E F} hE hF := by
    rw [eq_ofOpen_sourceDom_of_mul_self hE, eq_ofOpen_sourceDom_of_mul_self hF,
      ofOpen_mul_ofOpen, ofOpen_mul_ofOpen, inf_comm]

/-- An open bisection is idempotent iff it equals `ofOpen U` for some $U \in \Omega(X)$. -/
theorem mem_idempotents_iff {E : Bisection X} :
    E ∈ InverseSemigroup.idempotents (Bisection X) ↔
      ∃ U : TopologicalSpace.Opens X, E = ofOpen U :=
  ⟨fun hE ↦ ⟨⟨E.sourceDom, E.isOpen_sourceDom⟩,
      eq_ofOpen_sourceDom_of_mul_self (InverseSemigroup.mem_idempotents_iff.mp hE)⟩,
    fun ⟨U, hU⟩ ↦ hU ▸ by rw [InverseSemigroup.mem_idempotents_iff, ofOpen_mul_ofOpen, inf_idem]⟩

variable (X) in
/-- Order isomorphism $\Omega(X) \simeq_o E(\mathrm{Bis}(\Xi))$ between opens and idempotents. -/
def opensOrderIsoIdempotents :
    TopologicalSpace.Opens X ≃o InverseSemigroup.idempotents (Bisection X) where
  toFun U := ⟨ofOpen U, mem_idempotents_iff.mpr ⟨U, rfl⟩⟩
  invFun E := ⟨E.val.sourceDom, E.val.isOpen_sourceDom⟩
  left_inv U := TopologicalSpace.Opens.ext (sourceDom_ofOpen U)
  right_inv E := Subtype.ext
    (eq_ofOpen_sourceDom_of_mul_self (InverseSemigroup.mem_idempotents_iff.mp E.prop)).symm
  map_rel_iff' := ofOpen_le_ofOpen_iff

@[simp, grind =] theorem coe_opensOrderIsoIdempotents_apply (U : TopologicalSpace.Opens X) :
    ((opensOrderIsoIdempotents X U : InverseSemigroup.idempotents (Bisection X)) : Bisection X) =
      ofOpen U := rfl

@[simp, grind =] theorem coe_opensOrderIsoIdempotents_symm_apply
    (E : InverseSemigroup.idempotents (Bisection X)) :
    (((opensOrderIsoIdempotents X).symm E : TopologicalSpace.Opens X) : Set X) =
      E.val.sourceDom := rfl

/-- On `Bisection X`, `InverseSemigroup.NaturalLE` coincides with subset inclusion. -/
theorem naturalLE_iff_subset {A B : Bisection X} :
    InverseSemigroup.NaturalLE A B ↔ (A : Set (Quiver.Total X)) ⊆ B := by
  rw [InverseSemigroup.naturalLE_iff, mul_assoc, star_mul_self, ← SetLike.coe_set_eq, coe_mul,
    coe_ofOpen, Quiver.Total.setMul_unit_image]
  refine ⟨fun h ξ hξ ↦ (h ▸ hξ).1, fun hAB ↦ Set.ext fun ξ ↦ ⟨fun hξ ↦ ⟨hAB hξ, ξ, hξ, rfl⟩, ?_⟩⟩
  rintro ⟨hξB, η, hηA, hηξ⟩; exact B.injOn_left hξB (hAB hηA) hηξ.symm ▸ hηA

/-- Open bisections cover the total arrow space of an étale topological groupoid. -/
theorem exists_bisection_mem (ξ : Quiver.Total X) : ∃ A : Bisection X, ξ ∈ A := by
  obtain ⟨S, hS, hsS⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp
    (IsEtaleCategory.isLocalHomeomorph_source (C := X)) ξ
  obtain ⟨T, hT, htT⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp
    (IsEtaleCategory.isLocalHomeomorph_target (C := X)) ξ
  obtain ⟨W, hWsub, hW, hξW⟩ := mem_nhds_iff.mp (Filter.inter_mem hS hT)
  exact ⟨⟨W, hW, fun a ha b hb h ↦ congrArg Subtype.val
      (@hsS.injective ⟨a, (hWsub ha).1⟩ ⟨b, (hWsub hb).1⟩ h),
    fun a ha b hb h ↦ congrArg Subtype.val
      (@htT.injective ⟨a, (hWsub ha).2⟩ ⟨b, (hWsub hb).2⟩ h)⟩, hξW⟩

/-- Unique arrow $\xi_x^{\mathsf{A}} \in \mathsf{A}$ with source $x$ for $x \in d(\mathsf{A})$. -/
noncomputable def arrowAt (A : Bisection X) (x : X) (hx : x ∈ A.sourceDom) : Quiver.Total X :=
  hx.choose

theorem arrowAt_def (A : Bisection X) (x : X) (hx : x ∈ A.sourceDom) :
    A.arrowAt x hx = hx.choose := rfl

/-- The section value `A.arrowAt x hx` belongs to the bisection `A`. -/
theorem arrowAt_mem (A : Bisection X) {x : X} (hx : x ∈ A.sourceDom) : A.arrowAt x hx ∈ A :=
  hx.choose_spec.1

@[simp, grind =] theorem arrowAt_left (A : Bisection X) {x : X} (hx : x ∈ A.sourceDom) :
    (A.arrowAt x hx).left = x := hx.choose_spec.2

/-- The target of `A.arrowAt x hx` belongs to `A.targetDom`. -/
theorem arrowAt_right_mem_targetDom (A : Bisection X) {x : X} (hx : x ∈ A.sourceDom) :
    (A.arrowAt x hx).right ∈ A.targetDom := ⟨A.arrowAt x hx, A.arrowAt_mem hx, rfl⟩

/-- Uniqueness of the source section: any $\xi \in \mathsf{A}$ with $d(\xi) = x$ equals
`A.arrowAt x hx`. -/
theorem eq_arrowAt_of_mem (A : Bisection X) {ξ : Quiver.Total X} {x : X} (hξ : ξ ∈ A)
    (hl : ξ.left = x) (hx : x ∈ A.sourceDom := ⟨ξ, hξ, hl⟩) : ξ = A.arrowAt x hx :=
  A.injOn_left hξ (A.arrowAt_mem hx) (hl.trans (A.arrowAt_left hx).symm)

/-- Continuity of the unique source section $x \mapsto \xi_x^{\mathsf{A}}$ on $d(\mathsf{A})$. -/
theorem continuous_arrowAt (A : Bisection X) :
    Continuous (fun x : A.sourceDom ↦ A.arrowAt x.1 x.2) := by
  refine continuous_subtype_val.comp (f := fun x : A.sourceDom ↦
    (⟨A.arrowAt x.1 x.2, A.arrowAt_mem x.2⟩ : A)) (continuous_def.mpr fun U hU ↦ ?_)
  have hopen : IsOpen (Quiver.Total.left '' ((Subtype.val : A → Quiver.Total X) '' U)) :=
    (IsEtaleCategory.isLocalHomeomorph_source (C := X)).isOpenMap _
      (A.isOpen.isOpenMap_subtype_val U hU)
  convert hopen.preimage (continuous_subtype_val : Continuous (Subtype.val : A.sourceDom → X))
  ext ⟨x, hx⟩; simp only [mem_preimage, mem_image]; constructor
  · exact fun hmem ↦ ⟨_, ⟨⟨A.arrowAt x hx, A.arrowAt_mem hx⟩, hmem, rfl⟩, A.arrowAt_left hx⟩
  · rintro ⟨_, ⟨⟨ξ, hξA⟩, hξU, rfl⟩, hξl⟩
    have h_eq : (⟨A.arrowAt x hx, A.arrowAt_mem hx⟩ : A) = ⟨ξ, hξA⟩ :=
      Subtype.ext (A.eq_arrowAt_of_mem hξA hξl hx).symm
    rwa [h_eq]

@[simp, grind =] theorem arrowAt_one (x : X) (hx : x ∈ (1 : Bisection X).sourceDom) :
    (1 : Bisection X).arrowAt x hx = Quiver.Total.unit x :=
  ((1 : Bisection X).eq_arrowAt_of_mem ⟨x, rfl⟩ rfl hx).symm

/-- Source domain characterization for a product bisection $\mathsf{A}\mathsf{B}$. -/
theorem mem_sourceDom_mul_iff (A B : Bisection X) {x : X} :
    x ∈ (A * B).sourceDom ↔ ∃ hxB : x ∈ B.sourceDom, (B.arrowAt x hxB).right ∈ A.sourceDom := by
  rw [mem_sourceDom_iff]; constructor
  · rintro ⟨_, ⟨ξ, hξA, η, hηB, hξη, rfl⟩, hleft⟩
    rw [Quiver.Total.geomComp_left] at hleft
    have hxB : x ∈ B.sourceDom := ⟨η, hηB, hleft⟩
    exact ⟨hxB, by rw [← B.eq_arrowAt_of_mem hηB hleft hxB, ← hξη]; exact ⟨ξ, hξA, rfl⟩⟩
  · rintro ⟨hxB, hxA⟩
    exact ⟨Quiver.Total.geomComp (A.arrowAt_left hxA),
      ⟨A.arrowAt _ hxA, A.arrowAt_mem hxA, B.arrowAt x hxB, B.arrowAt_mem hxB,
        A.arrowAt_left hxA, rfl⟩,
      (Quiver.Total.geomComp_left (A.arrowAt_left hxA)).trans (B.arrowAt_left hxB)⟩

/-- Multiplicativity $\xi_x^{\mathsf{A}\mathsf{B}} = \xi_{r(\xi_x^{\mathsf{B}})}^{\mathsf{A}}
\xi_x^{\mathsf{B}}$ of the unique source section. -/
theorem arrowAt_mul (A B : Bisection X) {x : X} (hxB : x ∈ B.sourceDom)
    (hxA : (B.arrowAt x hxB).right ∈ A.sourceDom)
    (hxAB : x ∈ (A * B).sourceDom := (mem_sourceDom_mul_iff A B).mpr ⟨hxB, hxA⟩) :
    (A * B).arrowAt x hxAB = Quiver.Total.geomComp (A.arrowAt_left hxA) :=
  ((A * B).eq_arrowAt_of_mem
    (mem_mul_iff.mpr ⟨A.arrowAt _ hxA, A.arrowAt_mem hxA, B.arrowAt x hxB, B.arrowAt_mem hxB,
      A.arrowAt_left hxA, rfl⟩)
    ((Quiver.Total.geomComp_left (A.arrowAt_left hxA)).trans (B.arrowAt_left hxB)) hxAB).symm

end Bisection

namespace TopologicalGroupoidAction

section BisectionAction
variable {X S : Type*} [Category X] [IsGroupoid X] [TopologicalSpace X]
  [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X] [IsEtaleCategory X]
  [TopologicalSpace S]

/-- Totalized evaluation of a bisection `A` on `S`, acting via `A.arrowAt` on
`κ.anchor ⁻¹' A.sourceDom` and as the identity outside. -/
noncomputable def bisectionFun (κ : TopologicalGroupoidAction X S) (A : Bisection X) (σ : S) :
    S := by
  classical
  exact if hσ : κ.anchor σ ∈ A.sourceDom then
    κ.smul (A.arrowAt (κ.anchor σ) hσ) σ (A.arrowAt_left hσ) else σ

/-- On `κ.anchor ⁻¹' A.sourceDom`, `bisectionFun` acts via `A.arrowAt`. -/
theorem bisectionFun_of_mem (κ : TopologicalGroupoidAction X S) (A : Bisection X)
    {σ : S} (hσ : κ.anchor σ ∈ A.sourceDom) :
    κ.bisectionFun A σ = κ.smul (A.arrowAt (κ.anchor σ) hσ) σ (A.arrowAt_left hσ) := by
  classical simp only [bisectionFun, hσ, ↓reduceDIte]

/-- Continuity of `bisectionFun` on `κ.anchor ⁻¹' A.sourceDom`. -/
theorem continuousOn_bisectionFun (κ : TopologicalGroupoidAction X S) (A : Bisection X) :
    ContinuousOn (κ.bisectionFun A) (κ.anchor ⁻¹' A.sourceDom) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hα : Continuous (fun s : κ.anchor ⁻¹' A.sourceDom ↦ (⟨κ.anchor s.1, s.2⟩ : A.sourceDom)) :=
    (κ.continuous_anchor.comp continuous_subtype_val).subtype_mk _
  have hγ : Continuous (fun s : κ.anchor ⁻¹' A.sourceDom ↦
      (⟨(A.arrowAt (κ.anchor s.1) s.2, s.1), A.arrowAt_left s.2⟩ :
        {p : Quiver.Total X × S // p.1.left = κ.anchor p.2})) :=
    ((A.continuous_arrowAt.comp hα).prodMk continuous_subtype_val).subtype_mk _
  exact (κ.continuous_act.comp hγ).congr fun s ↦ (κ.bisectionFun_of_mem A s.2).symm

/-- Left-inverse law `(star A) (A σ) = σ` for `bisectionFun` on `κ.anchor ⁻¹' A.sourceDom`. -/
theorem bisectionFun_star_bisectionFun (κ : TopologicalGroupoidAction X S) (A : Bisection X)
    {σ : S} (hσ : κ.anchor σ ∈ A.sourceDom) :
    κ.bisectionFun (star A) (κ.bisectionFun A σ) = σ := by
  rw [κ.bisectionFun_of_mem A hσ]
  set ξ := A.arrowAt (κ.anchor σ) hσ
  have hτ : κ.anchor (κ.smul ξ σ (A.arrowAt_left hσ)) ∈ (star A).sourceDom := by
    rw [κ.anchor_smul, Bisection.sourceDom_star]; exact A.arrowAt_right_mem_targetDom hσ
  rw [κ.bisectionFun_of_mem (star A) hτ]
  have hstar : (star A).arrowAt (κ.anchor (κ.smul ξ σ (A.arrowAt_left hσ))) hτ = ξ.geomInv :=
    ((star A).eq_arrowAt_of_mem (Bisection.mem_star_iff.mpr
      (by simpa using A.arrowAt_mem hσ)) (κ.anchor_smul _ _ _).symm hτ).symm
  exact (κ.smul_congr hstar rfl _ (κ.anchor_smul _ _ _).symm).trans
    (κ.smul_geomInv_smul ξ σ (A.arrowAt_left hσ))

/-- Open partial homeomorphism $\theta_{\mathsf{A}}$ on $\Sigma$ induced by an open bisection
$\mathsf{A}$. -/
noncomputable def bisectionPartialHomeomorph (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) : OpenPartialHomeomorph S S where
  toFun := κ.bisectionFun A
  invFun := κ.bisectionFun (star A)
  source := κ.anchor ⁻¹' A.sourceDom
  target := κ.anchor ⁻¹' A.targetDom
  map_source' σ hσ := by
    rw [mem_preimage, κ.bisectionFun_of_mem A hσ, κ.anchor_smul]
    exact A.arrowAt_right_mem_targetDom hσ
  map_target' τ hτ := by
    have hτ' : κ.anchor τ ∈ (star A).sourceDom := by rwa [Bisection.sourceDom_star]
    rw [mem_preimage, κ.bisectionFun_of_mem (star A) hτ', κ.anchor_smul, ← Bisection.targetDom_star]
    exact (star A).arrowAt_right_mem_targetDom hτ'
  left_inv' σ hσ := κ.bisectionFun_star_bisectionFun A hσ
  right_inv' τ hτ := by
    have hτ' : κ.anchor τ ∈ (star A).sourceDom := by rwa [Bisection.sourceDom_star]
    simpa only [star_star] using κ.bisectionFun_star_bisectionFun (star A) hτ'
  open_source := A.isOpen_sourceDom.preimage κ.continuous_anchor
  open_target := A.isOpen_targetDom.preimage κ.continuous_anchor
  continuousOn_toFun := κ.continuousOn_bisectionFun A
  continuousOn_invFun := Bisection.sourceDom_star A ▸ κ.continuousOn_bisectionFun (star A)

@[simp, grind =] theorem bisectionPartialHomeomorph_source (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) : (κ.bisectionPartialHomeomorph A).source = κ.anchor ⁻¹' A.sourceDom := rfl

@[simp, grind =] theorem bisectionPartialHomeomorph_target (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) : (κ.bisectionPartialHomeomorph A).target = κ.anchor ⁻¹' A.targetDom := rfl

/-- Evaluation of `κ.bisectionPartialHomeomorph A` on a point $\sigma$ in its source. -/
theorem bisectionPartialHomeomorph_apply (κ : TopologicalGroupoidAction X S) (A : Bisection X)
    {σ : S} (hσ : κ.anchor σ ∈ A.sourceDom) :
    κ.bisectionPartialHomeomorph A σ =
      κ.smul (A.arrowAt (κ.anchor σ) hσ) σ (A.arrowAt_left hσ) := κ.bisectionFun_of_mem A hσ

@[simp, grind =] theorem bisectionPartialHomeomorph_symm (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) :
    (κ.bisectionPartialHomeomorph A).symm = κ.bisectionPartialHomeomorph (star A) := by
  ext σ
  · rfl
  · change κ.bisectionFun A σ = κ.bisectionFun (star (star A)) σ
    rw [star_star]
  · simp

/-- `κ.bisectionPartialHomeomorph 1` is source-equivalent to `OpenPartialHomeomorph.refl S`. -/
theorem bisectionPartialHomeomorph_one_eqOnSource (κ : TopologicalGroupoidAction X S) :
    κ.bisectionPartialHomeomorph 1 ≈ OpenPartialHomeomorph.refl S := by
  refine ⟨by simp, fun σ _ ↦ ?_⟩
  have hσ' : κ.anchor σ ∈ (1 : Bisection X).sourceDom := by simp
  exact (κ.bisectionPartialHomeomorph_apply 1 hσ').trans
    ((κ.smul_congr (Bisection.arrowAt_one _ hσ') rfl _ rfl).trans (κ.smul_unit σ))

/-- Multiplication of bisections corresponds up to `EqOnSource` to opposite `trans`. -/
theorem bisectionPartialHomeomorph_mul_eqOnSource (κ : TopologicalGroupoidAction X S)
    (A B : Bisection X) :
    κ.bisectionPartialHomeomorph (A * B) ≈
      (κ.bisectionPartialHomeomorph B).trans (κ.bisectionPartialHomeomorph A) := by
  refine ⟨?_, fun σ hσ ↦ ?_⟩
  · ext σ; simp only [bisectionPartialHomeomorph_source, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, mem_preimage, Bisection.mem_sourceDom_mul_iff]
    exact ⟨fun ⟨hσB, hσA⟩ ↦ ⟨hσB, by rwa [κ.bisectionPartialHomeomorph_apply B hσB, κ.anchor_smul]⟩,
      fun ⟨hσB, hσA⟩ ↦ ⟨hσB, by rwa [κ.bisectionPartialHomeomorph_apply B hσB, κ.anchor_smul]
        at hσA⟩⟩
  · have hσAB : κ.anchor σ ∈ (A * B).sourceDom := hσ
    rcases (Bisection.mem_sourceDom_mul_iff A B).mp hσAB with ⟨hσB, hσA⟩
    set τ := κ.bisectionPartialHomeomorph B σ
    have hτ : τ = κ.smul (B.arrowAt (κ.anchor σ) hσB) σ (B.arrowAt_left hσB) :=
      κ.bisectionPartialHomeomorph_apply B hσB
    have hσA' : κ.anchor τ ∈ A.sourceDom := by rwa [hτ, κ.anchor_smul]
    rw [κ.bisectionPartialHomeomorph_apply (A * B) hσAB, OpenPartialHomeomorph.trans_apply,
      show κ.bisectionPartialHomeomorph B σ = τ from rfl, κ.bisectionPartialHomeomorph_apply A hσA']
    exact ((κ.smul_congr (Bisection.arrowAt_mul A B hσB hσA hσAB) rfl _ _).trans
      (κ.smul_geomComp (A.arrowAt_left hσA) (B.arrowAt_left hσB))).trans
      (κ.smul_congr (A.eq_arrowAt_of_mem (A.arrowAt_mem hσA)
        ((A.arrowAt_left hσA).trans (hτ ▸ κ.anchor_smul _ _ _).symm) hσA') hτ.symm _ _)

/-- Orbit equivalence under a continuous étale groupoid action coincides with the orbit relation of
its induced open-bisection partial homeomorphisms. -/
theorem orbitRel_iff_exists_bisectionPartialHomeomorph (κ : TopologicalGroupoidAction X S)
    {σ τ : S} :
    κ.OrbitRel σ τ ↔ ∃ A : Bisection X, σ ∈ (κ.bisectionPartialHomeomorph A).source ∧
      κ.bisectionPartialHomeomorph A σ = τ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨A, hξA⟩ := Bisection.exists_bisection_mem ξ
    have hσ : κ.anchor σ ∈ A.sourceDom := ⟨ξ, hξA, hξ⟩
    exact ⟨A, hσ, (κ.bisectionPartialHomeomorph_apply A hσ).trans
      (κ.smul_congr (A.eq_arrowAt_of_mem hξA hξ hσ).symm rfl _ hξ)⟩
  · rintro ⟨A, hσ, rfl⟩
    exact ⟨A.arrowAt (κ.anchor σ) hσ, A.arrowAt_left hσ,
      (κ.bisectionPartialHomeomorph_apply A hσ).symm⟩

/-- Opposite open partial homeomorphism element in `(OpenPartialHomeo S)ᵐᵒᵖ` induced by `A`. -/
noncomputable def bisectionOph (κ : TopologicalGroupoidAction X S) (A : Bisection X) :
    (OpenPartialHomeo S)ᵐᵒᵖ :=
  MulOpposite.op (OpenPartialHomeo.ofOpenPartialHomeomorph (κ.bisectionPartialHomeomorph A))

theorem bisectionOph_def (κ : TopologicalGroupoidAction X S) (A : Bisection X) :
    κ.bisectionOph A =
      MulOpposite.op
        (OpenPartialHomeo.ofOpenPartialHomeomorph (κ.bisectionPartialHomeomorph A)) := rfl

@[simp, grind =] theorem bisectionOph_one (κ : TopologicalGroupoidAction X S) :
    κ.bisectionOph 1 = 1 := by
  rw [bisectionOph_def,
    OpenPartialHomeo.ofOpenPartialHomeomorph_eq_iff.mpr κ.bisectionPartialHomeomorph_one_eqOnSource,
    OpenPartialHomeo.ofOpenPartialHomeomorph_refl, MulOpposite.op_one]

/-- Multiplicativity $\theta_{\mathsf{A}\mathsf{B}} = \theta_{\mathsf{A}} \theta_{\mathsf{B}}$ in
`(OpenPartialHomeo S)ᵐᵒᵖ`. -/
theorem bisectionOph_mul (κ : TopologicalGroupoidAction X S) (A B : Bisection X) :
    κ.bisectionOph (A * B) = κ.bisectionOph A * κ.bisectionOph B := by
  rw [bisectionOph_def, bisectionOph_def, bisectionOph_def, ← MulOpposite.op_mul,
    ← OpenPartialHomeo.ofOpenPartialHomeomorph_trans]
  exact congrArg MulOpposite.op (OpenPartialHomeo.ofOpenPartialHomeomorph_eq_iff.mpr
    (κ.bisectionPartialHomeomorph_mul_eqOnSource A B))

/-- Star compatibility $\theta_{\mathsf{A}^{-1}} = \theta_{\mathsf{A}}^*$ in
`(OpenPartialHomeo S)ᵐᵒᵖ`. -/
@[simp, grind =] theorem bisectionOph_star (κ : TopologicalGroupoidAction X S) (A : Bisection X) :
    κ.bisectionOph (star A) = star (κ.bisectionOph A) := by
  rw [bisectionOph_def, ← κ.bisectionPartialHomeomorph_symm,
    OpenPartialHomeo.ofOpenPartialHomeomorph_symm, MulOpposite.op_star, bisectionOph_def]

/-- Monoid homomorphism `Bisection X →* (OpenPartialHomeo S)ᵐᵒᵖ` packaging the genuine left action
of open bisections on $\Sigma$. -/
noncomputable def bisectionMulHom (κ : TopologicalGroupoidAction X S) :
    Bisection X →* (OpenPartialHomeo S)ᵐᵒᵖ where
  toFun := κ.bisectionOph
  map_one' := κ.bisectionOph_one
  map_mul' := κ.bisectionOph_mul

theorem bisectionMulHom_def (κ : TopologicalGroupoidAction X S) :
    ⇑κ.bisectionMulHom = κ.bisectionOph := rfl

@[simp, grind =] theorem bisectionMulHom_apply (κ : TopologicalGroupoidAction X S)
    (A : Bisection X) : κ.bisectionMulHom A = κ.bisectionOph A := rfl
end BisectionAction

end TopologicalGroupoidAction

section Witnesses

/-- Over any nonempty étale topological groupoid, `Bisection X` is nontrivial (`⊥ ≠ 1`). -/
instance Bisection.instNontrivial {X : Type*} [Category X] [IsGroupoid X] [TopologicalSpace X]
    [TopologicalSpace (Quiver.Total X)] [TauCeti.IsTopologicalGroupoid X] [IsEtaleCategory X]
    [Nonempty X] : Nontrivial (Bisection X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨⊥, 1, fun h ↦ notMem_bot (Quiver.Total.unit x₀) (h ▸ ⟨x₀, rfl⟩)⟩⟩

/-- Singleton open bisection $\{\langle *, *, g \rangle\}$ of `SingleObj G` for discrete `G`. -/
def Bisection.singleObjSingleton {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) : Bisection (SingleObj G) where
  carrier := {⟨SingleObj.star G, SingleObj.star G, g⟩}
  isOpen' :=
    have : DiscreteTopology (Quiver.Total (SingleObj G)) :=
      (TauCeti.OneObjectGroupoid.arrowHomeomorph G).isEmbedding.discreteTopology
    isOpen_discrete _
  injOn_left' := Set.injOn_singleton _ _
  injOn_right' := Set.injOn_singleton _ _

@[simp, norm_cast, grind =] theorem Bisection.coe_singleObjSingleton {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (g : G) :
    ((Bisection.singleObjSingleton g : Bisection (SingleObj G)) :
      Set (Quiver.Total (SingleObj G))) = {⟨SingleObj.star G, SingleObj.star G, g⟩} := rfl

/-- Continuous shift action of the discrete one-object étale groupoid
`SingleObj (Multiplicative ℤ)` on `ℝ` sending $(k, r) \mapsto r + k$. -/
def TopologicalGroupoidAction.intShiftAction :
    TopologicalGroupoidAction (SingleObj (Multiplicative ℤ)) ℝ where
  anchor _ := SingleObj.star (Multiplicative ℤ)
  continuous_anchor := continuous_const
  act p := p.1.2 +
    ((Multiplicative.toAdd
      (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative ℤ) p.1.1) : ℤ) : ℝ)
  continuous_act := by
    have : DiscreteTopology (Quiver.Total (SingleObj (Multiplicative ℤ))) :=
      (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative ℤ)).isEmbedding.discreteTopology
    exact (continuous_snd.comp continuous_subtype_val).add
      ((continuous_of_discreteTopology (f := fun ξ : Quiver.Total (SingleObj (Multiplicative ℤ)) ↦
        ((Multiplicative.toAdd
          (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative ℤ) ξ) : ℤ) : ℝ))).comp
        (continuous_fst.comp continuous_subtype_val))
  act_unit _ := by
    rw [Quiver.Total.unit_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
      SingleObj.id_as_one, toAdd_one, Int.cast_zero, add_zero]
  anchor_act _ _ _ := Subsingleton.elim _ _
  act_geomComp hξη _ := by
    rw [Quiver.Total.geomComp_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp, toAdd_mul,
      Int.cast_add]; ring

/-- The integer shift action of `SingleObj (Multiplicative ℤ)` on `ℝ` has surjective anchor. -/
theorem TopologicalGroupoidAction.isSurjectiveAnchor_intShiftAction :
    TopologicalGroupoidAction.intShiftAction.IsSurjectiveAnchor :=
  fun x ↦ ⟨0, Subsingleton.elim _ x⟩

/-- Non-vacuity and faithfulness witness: distinct integer labels yield nonempty distinct open
bisections of `SingleObj (Multiplicative ℤ)` whose induced elements in `(OpenPartialHomeo ℝ)ᵐᵒᵖ`
under `intShiftAction` are distinct. -/
theorem TopologicalGroupoidAction.bisectionOph_singleObjSingleton_ne :
    let A₀ : Bisection (SingleObj (Multiplicative ℤ)) := Bisection.singleObjSingleton 1
    let A₁ : Bisection (SingleObj (Multiplicative ℤ)) :=
      Bisection.singleObjSingleton (Multiplicative.ofAdd (1 : ℤ))
    (A₀ : Set (Quiver.Total (SingleObj (Multiplicative ℤ)))).Nonempty ∧
      (A₁ : Set (Quiver.Total (SingleObj (Multiplicative ℤ)))).Nonempty ∧ A₀ ≠ A₁ ∧
      TopologicalGroupoidAction.intShiftAction.bisectionOph A₀ ≠
        TopologicalGroupoidAction.intShiftAction.bisectionOph A₁ := by
  intro A₀ A₁
  let ξ₀ : Quiver.Total (SingleObj (Multiplicative ℤ)) := ⟨SingleObj.star _, SingleObj.star _, 1⟩
  let ξ₁ : Quiver.Total (SingleObj (Multiplicative ℤ)) :=
    ⟨SingleObj.star _, SingleObj.star _, Multiplicative.ofAdd (1 : ℤ)⟩
  refine ⟨⟨ξ₀, rfl⟩, ⟨ξ₁, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := congrArg (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative ℤ))
      (Set.mem_singleton_iff.mp (h ▸ rfl : ξ₁ ∈ (A₀ : Set _)))
    rw [TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
      TauCeti.OneObjectGroupoid.arrowHomeomorph_apply] at heq
    change Multiplicative.ofAdd (1 : ℤ) = 1 at heq
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrArg Multiplicative.toAdd heq)
  · have heq := OpenPartialHomeo.ofOpenPartialHomeomorph_eq_iff.mp (MulOpposite.op_injective h)
    have h0 : TopologicalGroupoidAction.intShiftAction.anchor (0 : ℝ) ∈ A₀.sourceDom :=
      ⟨ξ₀, rfl, rfl⟩
    have h1 : TopologicalGroupoidAction.intShiftAction.anchor (0 : ℝ) ∈ A₁.sourceDom :=
      ⟨ξ₁, rfl, rfl⟩
    have eval_eq : TopologicalGroupoidAction.intShiftAction.bisectionPartialHomeomorph A₀ 0 =
        TopologicalGroupoidAction.intShiftAction.bisectionPartialHomeomorph A₁ 0 := heq.2 h0
    rw [TopologicalGroupoidAction.intShiftAction.bisectionPartialHomeomorph_apply A₀ h0,
      TopologicalGroupoidAction.intShiftAction.bisectionPartialHomeomorph_apply A₁ h1,
      TopologicalGroupoidAction.smul_def, TopologicalGroupoidAction.smul_def] at eval_eq
    have eval_eq' : TopologicalGroupoidAction.intShiftAction.act ⟨(ξ₀, 0), rfl⟩ =
        TopologicalGroupoidAction.intShiftAction.act ⟨(ξ₁, 0), rfl⟩ :=
      (TopologicalGroupoidAction.intShiftAction.smul_congr (A₀.eq_arrowAt_of_mem rfl rfl h0)
        rfl rfl _).trans (eval_eq.trans
        (TopologicalGroupoidAction.intShiftAction.smul_congr
          (A₁.eq_arrowAt_of_mem rfl rfl h1).symm rfl _ rfl))
    dsimp only [TopologicalGroupoidAction.intShiftAction, ξ₀, ξ₁] at eval_eq'
    rw [TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
      TauCeti.OneObjectGroupoid.arrowHomeomorph_apply] at eval_eq'
    change (0 : ℝ) + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) =
      0 + ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℝ) at eval_eq'
    rw [toAdd_one, toAdd_ofAdd] at eval_eq'; norm_num at eval_eq'

end Witnesses

end CategoryTheory
