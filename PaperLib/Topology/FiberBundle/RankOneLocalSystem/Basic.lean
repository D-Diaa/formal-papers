module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sets.Closeds
import PaperLib.Topology.FiberBundle.GroupCocycle.Mobius

/-!
# Rank-One Transition Cocycles and Locally Constant Sections

Open-cover rank-one transition cocycles ($R^\times$-torsor $1$-cocycles) relative to an open cover
$U : I \to \mathrm{Opens}(X)$, locally constant cocycles, Čech $1$-cocycles in
`LocallyConstant ↥(U i ⊓ U j) Rˣ`, clopen transition fibers, coboundary cocycles, local/global
sections, locally constant and compactly supported locally constant sections and $R$-submodules,
the canonical $R$-linear equivalence over a unique chart, the non-coboundary Möbius local system
on `AddCircle (1 : ℝ)`, and separating realizations on $\mathbb{Z} \times [0, 1]$, all inside
`namespace PaperLib.RankOneLocalSystem`.

All results are proved under standard Lean axioms.

## Main definitions
- `PaperLib.RankOneLocalSystem.RankOneCocycle`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantCocycle`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.trivial`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.pullback`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.mapUnits`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.tensor`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.inv`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.ofLocallyConstant`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.transitionLocallyConstant`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.transitionFiberClopens`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.ofCoboundary`
- `PaperLib.RankOneLocalSystem.IsSectionOn`, `PaperLib.RankOneLocalSystem.IsSection`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantSection`,
  `PaperLib.RankOneLocalSystem.sectionSupport`,
  `PaperLib.RankOneLocalSystem.IsCompactlySupportedLocallyConstantSection`,
  `PaperLib.RankOneLocalSystem.pullbackSection`,
  `PaperLib.RankOneLocalSystem.locallyConstantSectionSubmodule`,
  `PaperLib.RankOneLocalSystem.compactlySupportedLocallyConstantSectionSubmodule`,
  `PaperLib.RankOneLocalSystem.trivialLocallyConstantSectionLinearEquiv`

## Main results
- `PaperLib.RankOneLocalSystem.RankOneCocycle.iSup_toOpens_transitionFiberClopens`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.comap_toOpens_transitionFiberClopens`
- `PaperLib.RankOneLocalSystem.RankOneCocycle.tensor_inv_eq_trivial`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.inv_tensor_eq_trivial`
- `PaperLib.RankOneLocalSystem.exists_isLocallyConstantCocycle_not_isCoboundary`

## References
- P. Deligne, *Équations Différentielles à Points Singuliers Réguliers*, Lecture Notes in
  Mathematics 163, Springer, Berlin, 1970, DOI:10.1007/bfb0061194.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer, Berlin, 2006, DOI:10.1007/3-540-27950-4.
- D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer-Verlag,
  New York, 1994, DOI:10.1007/978-1-4757-2261-1.
-/

public section

namespace PaperLib.RankOneLocalSystem

section TransitionCocycle

/-- A `RankOneCocycle` on a topological space $X$ over a semiring $R$ relative to an open cover
$U : I \to \mathrm{Opens}(X)$ consists of a covering proof $\bigsqcup_i U_i = \top$ together with
transitions $g_{ij} : U_i \cap U_j \to R^\times$ satisfying $g_{ii}(x) = 1$ and
$g_{ij}(x) g_{jk}(x) = g_{ik}(x)$ on triple overlaps. -/
structure RankOneCocycle {I X : Type*} [TopologicalSpace X]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] where
  /-- The open sets $U_i$ cover $X$. -/
  cover' : ⨆ i, U i = ⊤
  /-- Transition map $g_{ij} : U_i \cap U_j \to R^\times$ between charts $i$ and $j$. -/
  transition : ∀ i j : I, ↥(U i ⊓ U j) → Rˣ
  /-- Reflexivity of the chart transition cocycle: $g_{ii}(x) = 1$. -/
  transition_self' : ∀ (i : I) (x : ↥(U i ⊓ U i)), transition i i x = 1
  /-- Multiplicative $1$-cocycle law: $g_{ij}(x) g_{jk}(x) = g_{ik}(x)$ on triple overlaps. -/
  transition_mul' : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    transition i j ⟨x, hi, hj⟩ * transition j k ⟨x, hj, hk⟩ = transition i k ⟨x, hi, hk⟩

namespace RankOneCocycle

variable {I X Y Z R S T : Type*}

/-- The open cover underlying a `RankOneCocycle` covers $X$. -/
lemma cover [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) : ⨆ i, U i = ⊤ := L.cover'

/-- Two rank-one transition cocycles coincide when their chart transition maps agree pointwise. -/
@[ext] lemma ext [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R}
    (h : ∀ (i j : I) (x : ↥(U i ⊓ U j)), L₁.transition i j x = L₂.transition i j x) :
    L₁ = L₂ := by
  cases L₁; cases L₂; simp only [mk.injEq]; funext i j x; exact h i j x

@[simp] lemma mk_transition [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (hU : ⨆ i, U i = ⊤) (transition : ∀ i j : I, ↥(U i ⊓ U j) → Rˣ)
    (h_self : ∀ (i : I) (x : ↥(U i ⊓ U i)), transition i i x = 1)
    (h_mul : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      transition i j ⟨x, hi, hj⟩ * transition j k ⟨x, hj, hk⟩ = transition i k ⟨x, hi, hk⟩)
    (i j : I) (x : ↥(U i ⊓ U j)) :
    (mk hU transition h_self h_mul).transition i j x = transition i j x := rfl

@[simp, grind =] lemma transition_self [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (i : I) (x : ↥(U i ⊓ U i)) :
    L.transition i i x = 1 := L.transition_self' i x

/-- Multiplicative $1$-cocycle law $g_{ij}(x) g_{jk}(x) = g_{ik}(x)$ across three charts. -/
lemma transition_mul [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    L.transition i j ⟨x, hi, hj⟩ * L.transition j k ⟨x, hj, hk⟩ =
      L.transition i k ⟨x, hi, hk⟩ :=
  L.transition_mul' i j k x hi hj hk

@[simp, grind =] lemma transition_mul_symm [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (i j : I) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) :
    L.transition i j ⟨x, hi, hj⟩ * L.transition j i ⟨x, hj, hi⟩ = 1 := by
  rw [L.transition_mul i j i x hi hj hi, L.transition_self i ⟨x, hi, hi⟩]

/-- Inverting the transition factor $g_{ij}(x)$ exchanges charts $i$ and $j$. -/
lemma transition_inv [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    (L.transition i j ⟨x, hi, hj⟩)⁻¹ = L.transition j i ⟨x, hj, hi⟩ :=
  inv_eq_of_mul_eq_one_right (L.transition_mul_symm i j x hi hj)

/-- Pulling back an open cover of $Y$ along a continuous map $f : C(X, Y)$ yields an open cover of
$X$. -/
lemma iSup_comap_eq_top [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (hV : ⨆ i, V i = ⊤) (f : C(X, Y)) :
    ⨆ i, TopologicalSpace.Opens.comap f (V i) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  have hV' : (⋃ i, (V i : Set Y)) = Set.univ := by
    simpa only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top] using
      congrArg (fun o : TopologicalSpace.Opens Y ↦ (o : Set Y)) hV
  simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_comap,
    TopologicalSpace.Opens.coe_top, ← Set.preimage_iUnion, hV', Set.preimage_univ]

/-- The trivial rank-one transition cocycle $\underline{R}$ relative to an open cover $U$ with
constant transition $1$. -/
def trivial [TopologicalSpace X] (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R]
    (hU : ⨆ i, U i = ⊤) : RankOneCocycle U R :=
  ⟨hU, fun _ _ _ ↦ 1, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ mul_one 1⟩

lemma trivial_def [TopologicalSpace X] (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R]
    (hU : ⨆ i, U i = ⊤) :
    trivial U R hU = ⟨hU, fun _ _ _ ↦ 1, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ mul_one 1⟩ := by rfl

@[simp, grind =] lemma trivial_transition [TopologicalSpace X] (U : I → TopologicalSpace.Opens X)
    (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤) (i j : I) (x : ↥(U i ⊓ U j)) :
    (trivial U R hU).transition i j x = 1 := by rfl

/-- Pulled-back rank-one transition cocycle $f^*\mathcal{L}$ along a continuous map
$f : C(X, Y)$. -/
def pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (L : RankOneCocycle V R) :
    RankOneCocycle (fun i ↦ TopologicalSpace.Opens.comap f (V i)) R :=
  ⟨iSup_comap_eq_top L.cover f,
    fun i j x ↦ L.transition i j ⟨f x.1, x.2.1, x.2.2⟩,
    fun i x ↦ L.transition_self i ⟨f x.1, x.2.1, x.2.2⟩,
    fun i j k x hi hj hk ↦ L.transition_mul i j k (f x) hi hj hk⟩

lemma pullback_def [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (L : RankOneCocycle V R) :
    L.pullback f = ⟨iSup_comap_eq_top L.cover f,
      fun i j x ↦ L.transition i j ⟨f x.1, x.2.1, x.2.2⟩,
      fun i x ↦ L.transition_self i ⟨f x.1, x.2.1, x.2.2⟩,
      fun i j k x hi hj hk ↦ L.transition_mul i j k (f x) hi hj hk⟩ := by rfl

@[simp, grind =] lemma pullback_transition [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (L : RankOneCocycle V R) (i j : I)
    (x : ↥(TopologicalSpace.Opens.comap f (V i) ⊓ TopologicalSpace.Opens.comap f (V j))) :
    (L.pullback f).transition i j x = L.transition i j ⟨f x.1, x.2.1, x.2.2⟩ := by rfl

@[simp, grind =] lemma pullback_id [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    L.pullback (ContinuousMap.id X) = L :=
  ext fun _ _ _ ↦ rfl

/-- Contravariant functoriality of `RankOneCocycle.pullback` under continuous map composition. -/
lemma pullback_comp [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Semiring R]
    {W : I → TopologicalSpace.Opens Z} (g : C(Y, Z)) (f : C(X, Y)) (L : RankOneCocycle W R) :
    (L.pullback g).pullback f = L.pullback (g.comp f) :=
  ext fun _ _ _ ↦ rfl

@[simp, grind =] lemma pullback_trivial [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (hV : ⨆ i, V i = ⊤) (f : C(X, Y)) :
    (trivial V R hV).pullback f =
      trivial (fun i ↦ TopologicalSpace.Opens.comap f (V i)) R (iSup_comap_eq_top hV f) :=
  ext fun _ _ _ ↦ rfl

/-- Unit push-out of a rank-one cocycle $\mathcal{L}$ along $\rho : R^\times \to S^\times$. -/
def mapUnits [TopologicalSpace X] [Semiring R] [Semiring S] {U : I → TopologicalSpace.Opens X}
    (ρ : Rˣ →* Sˣ) (L : RankOneCocycle U R) : RankOneCocycle U S where
  cover' := L.cover
  transition i j x := ρ (L.transition i j x)
  transition_self' i x := by rw [L.transition_self, map_one]
  transition_mul' i j k x hi hj hk := by rw [← map_mul, L.transition_mul i j k x hi hj hk]

lemma mapUnits_def [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} (ρ : Rˣ →* Sˣ) (L : RankOneCocycle U R) :
    L.mapUnits ρ = ⟨L.cover, fun i j x ↦ ρ (L.transition i j x),
      fun i x ↦ by rw [L.transition_self, map_one],
      fun i j k x hi hj hk ↦ by rw [← map_mul, L.transition_mul i j k x hi hj hk]⟩ := by rfl

@[simp, grind =] lemma mapUnits_transition [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} (ρ : Rˣ →* Sˣ) (L : RankOneCocycle U R) (i j : I)
    (x : ↥(U i ⊓ U j)) :
    (L.mapUnits ρ).transition i j x = ρ (L.transition i j x) := by rfl

@[simp, grind =] lemma mapUnits_id [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    L.mapUnits (MonoidHom.id Rˣ) = L := ext fun _ _ _ ↦ rfl

/-- Covariant functoriality of `RankOneCocycle.mapUnits` under homomorphism composition. -/
lemma mapUnits_comp [TopologicalSpace X] [Semiring R] [Semiring S] [Semiring T]
    {U : I → TopologicalSpace.Opens X} (σ : Sˣ →* Tˣ) (ρ : Rˣ →* Sˣ) (L : RankOneCocycle U R) :
    (L.mapUnits ρ).mapUnits σ = L.mapUnits (σ.comp ρ) := ext fun _ _ _ ↦ rfl

@[simp, grind =] lemma mapUnits_trivial [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} (hU : ⨆ i, U i = ⊤) (ρ : Rˣ →* Sˣ) :
    (trivial U R hU).mapUnits ρ = trivial U S hU := ext fun _ _ _ ↦ map_one ρ

/-- Base pullback commutes with unit push-out along $\rho : R^\times \to S^\times$. -/
lemma pullback_mapUnits [TopologicalSpace X] [TopologicalSpace Y] [Semiring R] [Semiring S]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (ρ : Rˣ →* Sˣ) (L : RankOneCocycle V R) :
    (L.mapUnits ρ).pullback f = (L.pullback f).mapUnits ρ := ext fun _ _ _ ↦ rfl

end RankOneCocycle

end TransitionCocycle

section CommTransitionCocycle

namespace RankOneCocycle

variable {I X Y R S : Type*} [CommSemiring R]

/-- Tensor product $\mathcal{L}_1 \otimes_R \mathcal{L}_2$ over a commutative semiring $R$. -/
def tensor [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U R) : RankOneCocycle U R where
  cover' := L₁.cover
  transition i j x := L₁.transition i j x * L₂.transition i j x
  transition_self' i x := by simp
  transition_mul' i j k x hi hj hk := by
    rw [mul_mul_mul_comm, L₁.transition_mul i j k x hi hj hk, L₂.transition_mul i j k x hi hj hk]

lemma tensor_def [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U R) :
    L₁.tensor L₂ = ⟨L₁.cover, fun i j x ↦ L₁.transition i j x * L₂.transition i j x,
      fun _ _ ↦ by simp, fun i j k x hi hj hk ↦ by
        rw [mul_mul_mul_comm, L₁.transition_mul i j k x hi hj hk,
          L₂.transition_mul i j k x hi hj hk]⟩ := by rfl

@[simp, grind =] lemma tensor_transition [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U R) (i j : I) (x : ↥(U i ⊓ U j)) :
    (L₁.tensor L₂).transition i j x = L₁.transition i j x * L₂.transition i j x := by rfl

/-- Dual rank-one transition cocycle $\mathcal{L}^{-1}$ over a commutative semiring $R$. -/
def inv [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) : RankOneCocycle U R :=
  ⟨L.cover, fun i j x ↦ (L.transition i j x)⁻¹, fun _ _ ↦ by simp,
    fun i j k x hi hj hk ↦ by rw [← mul_inv, L.transition_mul i j k x hi hj hk]⟩

lemma inv_def [TopologicalSpace X] {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    L.inv = ⟨L.cover, fun i j x ↦ (L.transition i j x)⁻¹, fun _ _ ↦ by simp,
      fun i j k x hi hj hk ↦ by rw [← mul_inv, L.transition_mul i j k x hi hj hk]⟩ := by rfl

@[simp, grind =] lemma inv_transition [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (i j : I) (x : ↥(U i ⊓ U j)) :
    L.inv.transition i j x = (L.transition i j x)⁻¹ := by rfl

@[simp, grind =] lemma tensor_trivial [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (hU : ⨆ i, U i = ⊤) :
    L.tensor (trivial U R hU) = L :=
  ext fun _ _ _ ↦ mul_one _

@[simp, grind =] lemma trivial_tensor [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (hU : ⨆ i, U i = ⊤) (L : RankOneCocycle U R) :
    (trivial U R hU).tensor L = L :=
  ext fun _ _ _ ↦ one_mul _

/-- Commutativity of tensor product of rank-one transition cocycles over a commutative semiring. -/
lemma tensor_comm [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U R) : L₁.tensor L₂ = L₂.tensor L₁ :=
  ext fun _ _ _ ↦ mul_comm _ _

/-- Associativity of tensor product of rank-one transition cocycles over a commutative semiring. -/
lemma tensor_assoc [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ L₃ : RankOneCocycle U R) :
    (L₁.tensor L₂).tensor L₃ = L₁.tensor (L₂.tensor L₃) := ext fun _ _ _ ↦ mul_assoc _ _ _

/-- Over a commutative semiring $R$, $\mathcal{L} \otimes_R \mathcal{L}^{-1} = \underline{R}$. -/
@[simp, grind =] lemma tensor_inv_eq_trivial [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    L.tensor L.inv = trivial U R L.cover := ext fun _ _ _ ↦ mul_inv_cancel _

/-- Over a commutative semiring $R$, $\mathcal{L}^{-1} \otimes_R \mathcal{L} = \underline{R}$. -/
@[simp, grind =] lemma inv_tensor_eq_trivial [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    L.inv.tensor L = trivial U R L.cover := ext fun _ _ _ ↦ inv_mul_cancel _

@[simp, grind =] lemma inv_inv [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) : L.inv.inv = L :=
  ext fun _ _ _ ↦ _root_.inv_inv _

@[simp, grind =] lemma inv_trivial [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (hU : ⨆ i, U i = ⊤) :
    (trivial U R hU).inv = trivial U R hU := ext fun _ _ _ ↦ inv_one

/-- Base pullback distributes over tensor product of rank-one transition cocycles. -/
lemma pullback_tensor [TopologicalSpace X] [TopologicalSpace Y] {V : I → TopologicalSpace.Opens Y}
    (f : C(X, Y)) (L₁ L₂ : RankOneCocycle V R) :
    (L₁.tensor L₂).pullback f = (L₁.pullback f).tensor (L₂.pullback f) := ext fun _ _ _ ↦ rfl

/-- Base pullback commutes with dualizing a rank-one transition cocycle. -/
lemma pullback_inv [TopologicalSpace X] [TopologicalSpace Y] {V : I → TopologicalSpace.Opens Y}
    (f : C(X, Y)) (L : RankOneCocycle V R) :
    L.inv.pullback f = (L.pullback f).inv := ext fun _ _ _ ↦ rfl

/-- Unit push-out distributes over tensor product of rank-one transition cocycles. -/
lemma mapUnits_tensor [TopologicalSpace X] [CommSemiring S] {U : I → TopologicalSpace.Opens X}
    (ρ : Rˣ →* Sˣ) (L₁ L₂ : RankOneCocycle U R) :
    (L₁.tensor L₂).mapUnits ρ = (L₁.mapUnits ρ).tensor (L₂.mapUnits ρ) :=
  ext fun _ _ _ ↦ map_mul ρ _ _

/-- Unit push-out commutes with dualizing a rank-one transition cocycle. -/
lemma mapUnits_inv [TopologicalSpace X] [CommSemiring S] {U : I → TopologicalSpace.Opens X}
    (ρ : Rˣ →* Sˣ) (L : RankOneCocycle U R) :
    L.inv.mapUnits ρ = (L.mapUnits ρ).inv := ext fun _ _ _ ↦ map_inv ρ _

end RankOneCocycle

end CommTransitionCocycle

section LocallyConstantCocycle

variable {I X Y R S : Type*}

/-- A map $g : X \to R^\times$ is locally constant whenever $x \mapsto (g(x) : R)$ is. -/
lemma isLocallyConstant_units_of_val [TopologicalSpace X] [Semiring R] {g : X → Rˣ}
    (hg : IsLocallyConstant (fun x : X ↦ (g x : R))) : IsLocallyConstant g := fun s ↦ by
  convert hg (Units.val '' s) using 1; ext x; simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun hx ↦ ⟨g x, hx, rfl⟩, fun ⟨u, hu, heq⟩ ↦ Units.ext heq ▸ hu⟩

/-- A map $g : X \to R^\times$ is locally constant iff $x \mapsto (g(x) : R)$ is. -/
lemma isLocallyConstant_units_iff_val [TopologicalSpace X] [Semiring R] {g : X → Rˣ} :
    IsLocallyConstant g ↔ IsLocallyConstant (fun x : X ↦ (g x : R)) :=
  ⟨fun hg ↦ hg.comp Units.val, isLocallyConstant_units_of_val⟩

/-- Mixin class for a cocycle with locally constant transitions
$x \mapsto (g_{ij}(x) : R)$ on $U_i \cap U_j$. -/
class IsLocallyConstantCocycle [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) : Prop where
  /-- Each chart transition map $x \mapsto (g_{ij}(x) : R)$ is locally constant on
  $U_i \cap U_j$. -/
  isLocallyConstant_transition :
    ∀ i j : I, IsLocallyConstant (fun x : ↥(U i ⊓ U j) ↦ (L.transition i j x : R))

@[grind =] lemma isLocallyConstantCocycle_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    IsLocallyConstantCocycle L ↔
      ∀ i j : I, IsLocallyConstant (fun x : ↥(U i ⊓ U j) ↦ (L.transition i j x : R)) :=
  ⟨fun h ↦ h.isLocallyConstant_transition, fun h ↦ ⟨h⟩⟩

/-- Each $R$-valued transition map of a locally constant rank-one cocycle is locally constant. -/
lemma IsLocallyConstantCocycle.isLocallyConstant [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (hL : IsLocallyConstantCocycle L)
    (i j : I) :
    IsLocallyConstant (fun x : ↥(U i ⊓ U j) ↦ (L.transition i j x : R)) :=
  hL.isLocallyConstant_transition i j

/-- Each $R^\times$-valued transition map of a locally constant cocycle is locally constant. -/
lemma IsLocallyConstantCocycle.isLocallyConstant_units [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (hL : IsLocallyConstantCocycle L)
    (i j : I) :
    IsLocallyConstant (L.transition i j) :=
  isLocallyConstant_units_of_val (hL.isLocallyConstant i j)

namespace RankOneCocycle

/-- Rank-one cocycle built from a Čech $1$-cocycle in `LocallyConstant ↥(U i ⊓ U j) Rˣ`. -/
def ofLocallyConstant [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (g : ∀ i j : I, LocallyConstant ↥(U i ⊓ U j) Rˣ)
    (h_self : ∀ i : I, g i i = 1)
    (h_mul : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      g i j ⟨x, hi, hj⟩ * g j k ⟨x, hj, hk⟩ = g i k ⟨x, hi, hk⟩) :
    RankOneCocycle U R :=
  ⟨hU, fun i j x ↦ g i j x, fun i x ↦ DFunLike.congr_fun (h_self i) x, h_mul⟩

lemma ofLocallyConstant_def [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (g : ∀ i j : I, LocallyConstant ↥(U i ⊓ U j) Rˣ)
    (h_self : ∀ i : I, g i i = 1)
    (h_mul : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      g i j ⟨x, hi, hj⟩ * g j k ⟨x, hj, hk⟩ = g i k ⟨x, hi, hk⟩) :
    ofLocallyConstant U hU g h_self h_mul =
      ⟨hU, fun i j x ↦ g i j x, fun i x ↦ DFunLike.congr_fun (h_self i) x, h_mul⟩ := by rfl

@[simp, grind =] lemma ofLocallyConstant_transition [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (g : ∀ i j : I, LocallyConstant ↥(U i ⊓ U j) Rˣ)
    (h_self : ∀ i : I, g i i = 1)
    (h_mul : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      g i j ⟨x, hi, hj⟩ * g j k ⟨x, hj, hk⟩ = g i k ⟨x, hi, hk⟩)
    (i j : I) (x : ↥(U i ⊓ U j)) :
    (ofLocallyConstant U hU g h_self h_mul).transition i j x = g i j x := by rfl

/-- Every `RankOneCocycle.ofLocallyConstant` cocycle satisfies `IsLocallyConstantCocycle`. -/
instance instIsLocallyConstantCocycleOfLocallyConstant [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (g : ∀ i j : I, LocallyConstant ↥(U i ⊓ U j) Rˣ)
    (h_self : ∀ i : I, g i i = 1)
    (h_mul : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      g i j ⟨x, hi, hj⟩ * g j k ⟨x, hj, hk⟩ = g i k ⟨x, hi, hk⟩) :
    IsLocallyConstantCocycle (ofLocallyConstant U hU g h_self h_mul) :=
  ⟨fun i j ↦ (g i j).isLocallyConstant.comp Units.val⟩

/-- Bundled `LocallyConstant ↥(U i ⊓ U j) Rˣ` chart transition map of a locally constant
rank-one cocycle. -/
def transitionLocallyConstant [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    [hL : IsLocallyConstantCocycle L] (i j : I) : LocallyConstant ↥(U i ⊓ U j) Rˣ :=
  ⟨L.transition i j, hL.isLocallyConstant_units i j⟩

lemma transitionLocallyConstant_def [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    [hL : IsLocallyConstantCocycle L] (i j : I) :
    L.transitionLocallyConstant i j =
      ⟨L.transition i j, hL.isLocallyConstant_units i j⟩ := by rfl

@[simp, grind =] lemma transitionLocallyConstant_apply [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) [IsLocallyConstantCocycle L]
    (i j : I) (x : ↥(U i ⊓ U j)) :
    L.transitionLocallyConstant i j x = L.transition i j x := by rfl

@[simp, grind =] lemma transitionLocallyConstant_self [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) [IsLocallyConstantCocycle L]
    (i : I) :
    L.transitionLocallyConstant i i = 1 :=
  DFunLike.ext _ _ fun x ↦ L.transition_self i x

/-- Bundled `LocallyConstant` transitions satisfy the multiplicative $1$-cocycle law on triple
overlaps. -/
lemma transitionLocallyConstant_mul [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) [IsLocallyConstantCocycle L]
    (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    L.transitionLocallyConstant i j ⟨x, hi, hj⟩ * L.transitionLocallyConstant j k ⟨x, hj, hk⟩ =
      L.transitionLocallyConstant i k ⟨x, hi, hk⟩ :=
  L.transition_mul i j k x hi hj hk

/-- Reassembling the bundled `LocallyConstant` transitions of `L` recovers `L`. -/
@[simp, grind =] lemma ofLocallyConstant_transitionLocallyConstant [TopologicalSpace X]
    [Semiring R] {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    [IsLocallyConstantCocycle L] :
    ofLocallyConstant U L.cover L.transitionLocallyConstant L.transitionLocallyConstant_self
      L.transitionLocallyConstant_mul = L :=
  ext fun _ _ _ ↦ rfl

/-- Clopen transition fiber $g_{ij}^{-1}(\{u\}) \subseteq U_i \cap U_j$ built directly via
`IsLocallyConstant.isClopen_fiber`. -/
def transitionFiberClopens [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    [IsLocallyConstantCocycle L] (i j : I) (u : Rˣ) :
    TopologicalSpace.Clopens ↥(U i ⊓ U j) :=
  ⟨(L.transitionLocallyConstant i j) ⁻¹' {u},
    (L.transitionLocallyConstant i j).isLocallyConstant.isClopen_fiber u⟩

lemma transitionFiberClopens_def [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    [IsLocallyConstantCocycle L] (i j : I) (u : Rˣ) :
    L.transitionFiberClopens i j u =
      ⟨(L.transitionLocallyConstant i j) ⁻¹' {u},
        (L.transitionLocallyConstant i j).isLocallyConstant.isClopen_fiber u⟩ := by rfl

/-- Membership in `transitionFiberClopens` over $u \in R^\times$ holds iff $g_{ij}(x) = u$. -/
@[simp, grind =] lemma mem_transitionFiberClopens [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} [IsLocallyConstantCocycle L]
    {i j : I} {u : Rˣ} {x : ↥(U i ⊓ U j)} :
    x ∈ L.transitionFiberClopens i j u ↔ L.transition i j x = u := by rfl

/-- Underlying set of the clopen transition fiber `transitionFiberClopens` over $u \in R^\times$. -/
@[simp, grind =] lemma coe_transitionFiberClopens [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) [IsLocallyConstantCocycle L]
    (i j : I) (u : Rˣ) :
    (L.transitionFiberClopens i j u : Set ↥(U i ⊓ U j)) = L.transition i j ⁻¹' {u} := by rfl

/-- Distinct units $u \ne v$ in $R^\times$ have disjoint clopen transition fibers. -/
lemma pairwise_disjoint_transitionFiberClopens [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) [IsLocallyConstantCocycle L]
    (i j : I) :
    Pairwise fun u v : Rˣ ↦
      Disjoint (L.transitionFiberClopens i j u) (L.transitionFiberClopens i j v) := fun _ _ huv ↦
  TopologicalSpace.Clopens.coe_disjoint.mp <| by
    simp only [coe_transitionFiberClopens]
    exact Set.disjoint_left.mpr fun _ hxu hxv ↦ huv (hxu.symm.trans hxv)

/-- For fixed charts $i, j \in I$, the open transition fibers cover $U_i \cap U_j$. -/
lemma iSup_toOpens_transitionFiberClopens [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) [IsLocallyConstantCocycle L]
    (i j : I) :
    ⨆ u : Rˣ, (L.transitionFiberClopens i j u).toOpens = ⊤ := by
  apply TopologicalSpace.Opens.ext
  ext x
  simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion,
    TopologicalSpace.Clopens.coe_toOpens, coe_transitionFiberClopens, Set.mem_preimage,
    Set.mem_singleton_iff, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  exact ⟨L.transition i j x, rfl⟩

/-- Coboundary cocycle relative to $U$ with transitions $g_{ij}(x) = s_i(x) s_j(x)^{-1}$. -/
def ofCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) : RankOneCocycle U R :=
  ⟨hU, fun i j x ↦ s i ⟨x.1, x.2.1⟩ * (s j ⟨x.1, x.2.2⟩)⁻¹,
    fun i x ↦ mul_inv_cancel (s i ⟨x.1, x.2.1⟩),
    fun i j k x hi hj hk ↦ by
      rw [mul_assoc, ← mul_assoc (s j ⟨x, hj⟩)⁻¹, inv_mul_cancel, one_mul]⟩

lemma ofCoboundary_def [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    ofCoboundary U hU s =
      ⟨hU, fun i j x ↦ s i ⟨x.1, x.2.1⟩ * (s j ⟨x.1, x.2.2⟩)⁻¹,
        fun i x ↦ mul_inv_cancel (s i ⟨x.1, x.2.1⟩),
        fun i j k x hi hj hk ↦ by
          rw [mul_assoc, ← mul_assoc (s j ⟨x, hj⟩)⁻¹, inv_mul_cancel, one_mul]⟩ := by rfl

@[simp, grind =] lemma ofCoboundary_transition [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) (i j : I) (x : ↥(U i ⊓ U j)) :
    (ofCoboundary U hU s).transition i j x = s i ⟨x.1, x.2.1⟩ * (s j ⟨x.1, x.2.2⟩)⁻¹ := by rfl

/-- Every coboundary cocycle `RankOneCocycle.ofCoboundary` has locally constant transitions. -/
instance instIsLocallyConstantCocycleOfCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    IsLocallyConstantCocycle (ofCoboundary U hU s) :=
  ⟨fun i j ↦
    (((s i).isLocallyConstant.comp_continuous (continuous_subtype_val.subtype_mk _)).comp
        Units.val).mul
      (((s j).isLocallyConstant.comp_continuous (continuous_subtype_val.subtype_mk _)).comp
        fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R))⟩

/-- The trivial cocycle $\underline{R}$ relative to $U$ has locally constant transitions. -/
instance instIsLocallyConstantCocycleTrivial [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) :
    IsLocallyConstantCocycle (trivial U R hU) :=
  ⟨fun _ _ ↦ IsLocallyConstant.const 1⟩

/-- The trivial cocycle $\underline{R}$ relative to $U$ satisfies `IsLocallyConstantCocycle`. -/
lemma isLocallyConstantCocycle_trivial [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) :
    IsLocallyConstantCocycle (trivial U R hU) := inferInstance

/-- Unit push-out along $\rho : R^\times \to S^\times$ preserves `IsLocallyConstantCocycle`. -/
instance instIsLocallyConstantCocycleMapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} (ρ : Rˣ →* Sˣ) (L : RankOneCocycle U R)
    [hL : IsLocallyConstantCocycle L] :
    IsLocallyConstantCocycle (L.mapUnits ρ) :=
  ⟨fun i j ↦ (hL.isLocallyConstant_units i j).comp fun u : Rˣ ↦ (ρ u : S)⟩

end RankOneCocycle

/-- Pushing a locally constant cocycle forward along $\rho : R^\times \to S^\times$. -/
lemma IsLocallyConstantCocycle.mapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} (ρ : Rˣ →* Sˣ) {L : RankOneCocycle U R}
    (hL : IsLocallyConstantCocycle L) :
    IsLocallyConstantCocycle (L.mapUnits ρ) :=
  ⟨fun i j ↦ (hL.isLocallyConstant_units i j).comp fun u : Rˣ ↦ (ρ u : S)⟩

/-- Pulling back a locally constant cocycle along a continuous map $f : C(X, Y)$. -/
lemma IsLocallyConstantCocycle.pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V R}
    (hL : IsLocallyConstantCocycle L) : IsLocallyConstantCocycle (L.pullback f) :=
  ⟨fun i j ↦ (hL.isLocallyConstant i j).comp_continuous
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩

namespace RankOneCocycle

/-- Pulling back a locally constant cocycle along `f : C(Y, X)` preserves local constancy. -/
instance instIsLocallyConstantCocyclePullbackContinuousMap [TopologicalSpace X]
    [TopologicalSpace Y] [Semiring R] {U : I → TopologicalSpace.Opens X} (f : C(Y, X))
    (L : RankOneCocycle U R) [hL : IsLocallyConstantCocycle L] :
    IsLocallyConstantCocycle (L.pullback f) := hL.pullback f

/-- The transition fiber of $f^*\mathcal{L}$ over $u \in R^\times$ is the preimage under the
overlap restriction of $f$ of the transition fiber of $\mathcal{L}$. -/
lemma coe_transitionFiberClopens_pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (f : C(Y, X)) (L : RankOneCocycle U R)
    [IsLocallyConstantCocycle L] (i j : I) (u : Rˣ) :
    ((L.pullback f).transitionFiberClopens i j u :
        Set ↥(TopologicalSpace.Opens.comap f (U i) ⊓ TopologicalSpace.Opens.comap f (U j))) =
      (fun y : ↥(TopologicalSpace.Opens.comap f (U i) ⊓ TopologicalSpace.Opens.comap f (U j)) ↦
          (⟨f y.1, y.2.1, y.2.2⟩ : ↥(U i ⊓ U j))) ⁻¹'
        (L.transitionFiberClopens i j u : Set ↥(U i ⊓ U j)) := by
  ext y
  simp only [SetLike.mem_coe, mem_transitionFiberClopens, Set.mem_preimage, pullback_transition]

/-- Along `f : C(Y, X)`, the preimage of an open transition fiber of `L` is the open transition
fiber of `L.pullback f`. -/
lemma comap_toOpens_transitionFiberClopens [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (f : C(Y, X)) (L : RankOneCocycle U R)
    [IsLocallyConstantCocycle L] (i j : I) (u : Rˣ) :
    TopologicalSpace.Opens.comap
        ⟨fun y : ↥(TopologicalSpace.Opens.comap f (U i) ⊓ TopologicalSpace.Opens.comap f (U j)) ↦
            (⟨f y.1, y.2.1, y.2.2⟩ : ↥(U i ⊓ U j)),
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
        (L.transitionFiberClopens i j u).toOpens =
      ((L.pullback f).transitionFiberClopens i j u).toOpens := by
  apply TopologicalSpace.Opens.ext
  ext y
  simp only [TopologicalSpace.Opens.coe_comap, Set.mem_preimage, ContinuousMap.coe_mk,
    TopologicalSpace.Clopens.coe_toOpens, coe_transitionFiberClopens, Set.mem_singleton_iff,
    pullback_transition]

end RankOneCocycle

end LocallyConstantCocycle

section CommLocallyConstantCocycle

variable {I X R : Type*} [TopologicalSpace X] [CommSemiring R]

namespace RankOneCocycle

/-- Tensor product of locally constant cocycles over a commutative semiring is locally constant. -/
instance instIsLocallyConstantCocycleTensor {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U R) [h₁ : IsLocallyConstantCocycle L₁]
    [h₂ : IsLocallyConstantCocycle L₂] :
    IsLocallyConstantCocycle (L₁.tensor L₂) :=
  ⟨fun i j ↦ (h₁.isLocallyConstant i j).mul (h₂.isLocallyConstant i j)⟩

/-- Dual $\mathcal{L}^{-1}$ of a locally constant cocycle over a commutative semiring. -/
instance instIsLocallyConstantCocycleInv {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) [hL : IsLocallyConstantCocycle L] :
    IsLocallyConstantCocycle L.inv :=
  ⟨fun i j ↦ (hL.isLocallyConstant_units i j).comp fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)⟩

end RankOneCocycle

/-- Closure of `IsLocallyConstantCocycle` under tensor product over a commutative semiring. -/
lemma IsLocallyConstantCocycle.tensor {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (h₁ : IsLocallyConstantCocycle L₁)
    (h₂ : IsLocallyConstantCocycle L₂) :
    IsLocallyConstantCocycle (L₁.tensor L₂) :=
  ⟨fun i j ↦ (h₁.isLocallyConstant i j).mul (h₂.isLocallyConstant i j)⟩

/-- Closure of `IsLocallyConstantCocycle` under dualizing over a commutative semiring. -/
lemma IsLocallyConstantCocycle.inv {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (hL : IsLocallyConstantCocycle L) :
    IsLocallyConstantCocycle L.inv :=
  ⟨fun i j ↦ (hL.isLocallyConstant_units i j).comp fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)⟩

end CommLocallyConstantCocycle

section LocalSystemSections

variable {I X Y R : Type*}

/-- A chart-domain family $\varphi : \forall i, U_i \to R$ satisfies `IsSectionOn` on
$W \subseteq X$ if $\varphi_i(x) = g_{ij}(x) \varphi_j(x)$ for all $i, j \in I$ and
$x \in W \cap U_i \cap U_j$. -/
def IsSectionOn [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (W : Set X) (φ : ∀ i : I, ↥(U i) → R) : Prop :=
  ∀ (i j : I) (x : X), x ∈ W → ∀ (hi : x ∈ U i) (hj : x ∈ U j),
    φ i ⟨x, hi⟩ = (L.transition i j ⟨x, hi, hj⟩ : R) * φ j ⟨x, hj⟩

@[grind =] lemma isSectionOn_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (W : Set X)
    (φ : ∀ i : I, ↥(U i) → R) :
    IsSectionOn L W φ ↔
      ∀ (i j : I) (x : X), x ∈ W → ∀ (hi : x ∈ U i) (hj : x ∈ U j),
        φ i ⟨x, hi⟩ = (L.transition i j ⟨x, hi, hj⟩ : R) * φ j ⟨x, hj⟩ := by rfl

/-- A chart-domain family $\varphi : \forall i, U_i \to R$ satisfies `IsSection` if
$\varphi_i(x) = g_{ij}(x) \varphi_j(x)$ for all $i, j \in I$ and $x \in U_i \cap U_j$. -/
def IsSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (φ : ∀ i : I, ↥(U i) → R) : Prop :=
  ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
    φ i ⟨x, hi⟩ = (L.transition i j ⟨x, hi, hj⟩ : R) * φ j ⟨x, hj⟩

@[grind =] lemma isSection_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (φ : ∀ i : I, ↥(U i) → R) :
    IsSection L φ ↔
      ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
        φ i ⟨x, hi⟩ = (L.transition i j ⟨x, hi, hj⟩ : R) * φ j ⟨x, hj⟩ := by rfl

/-- A chart family is a section on `Set.univ` if and only if it is a global section. -/
lemma isSectionOn_univ_iff [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {φ : ∀ i : I, ↥(U i) → R} :
    IsSectionOn L Set.univ φ ↔ IsSection L φ := by
  simp only [isSectionOn_iff, isSection_iff, Set.mem_univ, forall_const]

/-- Every global section restricts to a local section on any subset $W \subseteq X$. -/
lemma IsSection.isSectionOn [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {φ : ∀ i : I, ↥(U i) → R} (hφ : IsSection L φ) (W : Set X) :
    IsSectionOn L W φ :=
  fun i j x _ hi hj ↦ hφ i j x hi hj

/-- A chart-domain family $\varphi : \forall i, U_i \to R$ satisfies `IsLocallyConstantSection` if
it is a global section of $\mathcal{L}$ whose chart components $\varphi_i : U_i \to R$ are locally
constant. -/
def IsLocallyConstantSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) (φ : ∀ i : I, ↥(U i) → R) : Prop :=
  IsSection L φ ∧ ∀ i : I, IsLocallyConstant (φ i)

@[grind =] lemma isLocallyConstantSection_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (φ : ∀ i : I, ↥(U i) → R) :
    IsLocallyConstantSection L φ ↔
      IsSection L φ ∧ ∀ i : I, IsLocallyConstant (φ i) := by rfl

/-- Every locally constant section of $\mathcal{L}$ is a global section. -/
lemma IsLocallyConstantSection.isSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {φ : ∀ i : I, ↥(U i) → R}
    (hφ : IsLocallyConstantSection L φ) : IsSection L φ := hφ.1

/-- Each chart component $\varphi_i : U_i \to R$ of a locally constant section is locally
constant. -/
lemma IsLocallyConstantSection.isLocallyConstant [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {φ : ∀ i : I, ↥(U i) → R}
    (hφ : IsLocallyConstantSection L φ) (i : I) : IsLocallyConstant (φ i) := hφ.2 i

/-- Global support in $X$ of a chart-domain family $\varphi : \forall i, U_i \to R$. -/
def sectionSupport [TopologicalSpace X] [Zero R] (U : I → TopologicalSpace.Opens X)
    (φ : ∀ i : I, ↥(U i) → R) : Set X :=
  {x : X | ∃ (i : I) (hi : x ∈ U i), φ i ⟨x, hi⟩ ≠ 0}

/-- Membership in `sectionSupport U φ` means some chart containing $x$ evaluates nonzero at $x$. -/
lemma mem_sectionSupport [TopologicalSpace X] [Zero R] {U : I → TopologicalSpace.Opens X}
    {φ : ∀ i : I, ↥(U i) → R} {x : X} :
    x ∈ sectionSupport U φ ↔ ∃ (i : I) (hi : x ∈ U i), φ i ⟨x, hi⟩ ≠ 0 := by rfl

/-- The zero chart family has empty global support. -/
@[simp, grind =] lemma sectionSupport_zero [TopologicalSpace X] [Zero R]
    (U : I → TopologicalSpace.Opens X) :
    sectionSupport U (0 : ∀ i : I, ↥(U i) → R) = ∅ := by
  ext x
  simp only [mem_sectionSupport, Pi.zero_apply, ne_eq, not_true_eq_false, exists_false,
    Set.mem_empty_iff_false]

/-- The global support of a sum of chart families is contained in the union of their supports. -/
lemma sectionSupport_add_subset [TopologicalSpace X] [AddZeroClass R]
    {U : I → TopologicalSpace.Opens X} (φ₁ φ₂ : ∀ i : I, ↥(U i) → R) :
    sectionSupport U (φ₁ + φ₂) ⊆ sectionSupport U φ₁ ∪ sectionSupport U φ₂ := by
  intro x ⟨i, hi, hne⟩
  by_cases h1 : φ₁ i ⟨x, hi⟩ = 0
  · refine Or.inr ⟨i, hi, fun h2 ↦ hne ?_⟩
    simp only [Pi.add_apply, h1, h2, add_zero]
  · exact Or.inl ⟨i, hi, h1⟩

/-- Scaling a chart family by $c \in R$ does not enlarge its global support. -/
lemma sectionSupport_smul_subset [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (c : R) (φ : ∀ i : I, ↥(U i) → R) :
    sectionSupport U (c • φ) ⊆ sectionSupport U φ := by
  intro x ⟨i, hi, hne⟩
  refine ⟨i, hi, fun h0 ↦ hne ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

/-- A chart-domain family $\varphi : \forall i, U_i \to R$ satisfies
`IsCompactlySupportedLocallyConstantSection` if it is a locally constant global section of
$\mathcal{L}$ whose global support `sectionSupport U φ` has compact closure in $X$. -/
def IsCompactlySupportedLocallyConstantSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    (φ : ∀ i : I, ↥(U i) → R) : Prop :=
  IsLocallyConstantSection L φ ∧ IsCompact (closure (sectionSupport U φ))

@[grind =] lemma isCompactlySupportedLocallyConstantSection_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (φ : ∀ i : I, ↥(U i) → R) :
    IsCompactlySupportedLocallyConstantSection L φ ↔
      IsLocallyConstantSection L φ ∧ IsCompact (closure (sectionSupport U φ)) := by rfl

/-- Every compactly supported locally constant section of $\mathcal{L}$ is locally constant. -/
lemma IsCompactlySupportedLocallyConstantSection.isLocallyConstantSection [TopologicalSpace X]
    [Semiring R] {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    {φ : ∀ i : I, ↥(U i) → R} (hφ : IsCompactlySupportedLocallyConstantSection L φ) :
    IsLocallyConstantSection L φ := hφ.1

/-- The global support of a compactly supported locally constant section has compact closure. -/
lemma IsCompactlySupportedLocallyConstantSection.isCompact_closure_sectionSupport
    [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    {φ : ∀ i : I, ↥(U i) → R} (hφ : IsCompactlySupportedLocallyConstantSection L φ) :
    IsCompact (closure (sectionSupport U φ)) := hφ.2

/-- Local sections of $\mathcal{L}$ on $W \subseteq X$ are closed under pointwise addition. -/
lemma IsSectionOn.add [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {W : Set X} {φ₁ φ₂ : ∀ i : I, ↥(U i) → R}
    (h₁ : IsSectionOn L W φ₁) (h₂ : IsSectionOn L W φ₂) :
    IsSectionOn L W (φ₁ + φ₂) := fun i j x hx hi hj ↦ by
  simp only [Pi.add_apply, h₁ i j x hx hi hj, h₂ i j x hx hi hj, mul_add]

/-- Global sections of $\mathcal{L}$ on $X$ are closed under pointwise addition. -/
lemma IsSection.add [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {φ₁ φ₂ : ∀ i : I, ↥(U i) → R}
    (h₁ : IsSection L φ₁) (h₂ : IsSection L φ₂) : IsSection L (φ₁ + φ₂) := fun i j x hi hj ↦ by
  simp only [Pi.add_apply, h₁ i j x hi hj, h₂ i j x hi hj, mul_add]

/-- Locally constant global sections of $\mathcal{L}$ are closed under pointwise addition. -/
lemma IsLocallyConstantSection.add [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {φ₁ φ₂ : ∀ i : I, ↥(U i) → R}
    (h₁ : IsLocallyConstantSection L φ₁) (h₂ : IsLocallyConstantSection L φ₂) :
    IsLocallyConstantSection L (φ₁ + φ₂) :=
  ⟨h₁.isSection.add h₂.isSection, fun i ↦ (h₁.isLocallyConstant i).add (h₂.isLocallyConstant i)⟩

/-- Compactly supported locally constant sections of $\mathcal{L}$ are closed under pointwise
addition. -/
lemma IsCompactlySupportedLocallyConstantSection.add [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {φ₁ φ₂ : ∀ i : I, ↥(U i) → R}
    (h₁ : IsCompactlySupportedLocallyConstantSection L φ₁)
    (h₂ : IsCompactlySupportedLocallyConstantSection L φ₂) :
    IsCompactlySupportedLocallyConstantSection L (φ₁ + φ₂) := by
  refine ⟨h₁.isLocallyConstantSection.add h₂.isLocallyConstantSection, ?_⟩
  refine IsCompact.of_isClosed_subset
    (h₁.isCompact_closure_sectionSupport.union h₂.isCompact_closure_sectionSupport)
    isClosed_closure ?_
  rw [← closure_union]
  exact closure_mono (sectionSupport_add_subset φ₁ φ₂)

/-- Pulled-back chart-domain family $(f^*\varphi)_i(x) = \varphi_i(f(x))$ along
$f : C(X, Y)$. -/
def pullbackSection [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (φ : ∀ i : I, ↥(V i) → R) :
    ∀ i : I, ↥(TopologicalSpace.Opens.comap f (V i)) → R :=
  fun i x ↦ φ i ⟨f x.1, x.2⟩

lemma pullbackSection_def [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (φ : ∀ i : I, ↥(V i) → R) :
    pullbackSection f φ = fun i x ↦ φ i ⟨f x.1, x.2⟩ := by rfl

@[simp, grind =] lemma pullbackSection_apply [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (φ : ∀ i : I, ↥(V i) → R) (i : I)
    (x : ↥(TopologicalSpace.Opens.comap f (V i))) :
    pullbackSection f φ i x = φ i ⟨f x.1, x.2⟩ := by rfl

@[simp, grind =] lemma pullbackSection_id [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → R) :
    pullbackSection (ContinuousMap.id X) φ = φ := by rfl

/-- Pulling back a section on $W \subseteq Y$ along $f : C(X, Y)$ gives a section on
$f^{-1}(W)$. -/
lemma IsSectionOn.pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V R} {W : Set Y}
    {φ : ∀ i : I, ↥(V i) → R} (hφ : IsSectionOn L W φ) :
    IsSectionOn (L.pullback f) (f ⁻¹' W) (pullbackSection f φ) :=
  fun i j x hx hi hj ↦ hφ i j (f x) hx hi hj

/-- Pulling back a global section along $f : C(X, Y)$ gives a global section of
$f^*\mathcal{L}$. -/
lemma IsSection.pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V R}
    {φ : ∀ i : I, ↥(V i) → R} (hφ : IsSection L φ) :
    IsSection (L.pullback f) (pullbackSection f φ) :=
  fun i j x hi hj ↦ hφ i j (f x) hi hj

/-- Pulling back a locally constant section along $f : C(X, Y)$ preserves local constancy. -/
lemma IsLocallyConstantSection.pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V R}
    {φ : ∀ i : I, ↥(V i) → R} (hφ : IsLocallyConstantSection L φ) :
    IsLocallyConstantSection (L.pullback f) (pullbackSection f φ) :=
  ⟨hφ.isSection.pullback f, fun i ↦
    (hφ.isLocallyConstant i).comp_continuous
      ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩

end LocalSystemSections

section CommLocalSystemSections

variable {I X R : Type*} [TopologicalSpace X] [CommSemiring R]

/-- Over a commutative semiring $R$, pointwise multiplication maps local sections of
$\mathcal{L}_1$ and $\mathcal{L}_2$ on $W \subseteq X$ to a local section of
$\mathcal{L}_1 \otimes_R \mathcal{L}_2$ on $W$. -/
lemma IsSectionOn.mul {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R} {W : Set X}
    {φ₁ φ₂ : ∀ i : I, ↥(U i) → R} (h₁ : IsSectionOn L₁ W φ₁) (h₂ : IsSectionOn L₂ W φ₂) :
    IsSectionOn (L₁.tensor L₂) W (φ₁ * φ₂) := fun i j x hx hi hj ↦ by
  simp only [Pi.mul_apply, h₁ i j x hx hi hj, h₂ i j x hx hi hj, RankOneCocycle.tensor_transition,
    Units.val_mul, mul_mul_mul_comm]

/-- Pointwise multiplication over a commutative semiring $R$ maps global sections of $\mathcal{L}_1$
and $\mathcal{L}_2$ to a global section of $\mathcal{L}_1 \otimes_R \mathcal{L}_2$. -/
lemma IsSection.mul {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {φ₁ φ₂ : ∀ i : I, ↥(U i) → R} (h₁ : IsSection L₁ φ₁) (h₂ : IsSection L₂ φ₂) :
    IsSection (L₁.tensor L₂) (φ₁ * φ₂) :=
  fun i j x hi hj ↦
    (h₁.isSectionOn Set.univ).mul (h₂.isSectionOn Set.univ) i j x (Set.mem_univ x) hi hj

/-- Locally constant global sections of $\mathcal{L}$ over a commutative semiring $R$ are closed
under scalar multiplication. -/
lemma IsLocallyConstantSection.smul {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (c : R) {φ : ∀ i : I, ↥(U i) → R} (hφ : IsLocallyConstantSection L φ) :
    IsLocallyConstantSection L (c • φ) :=
  ⟨fun i j x hi hj ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hφ.isSection i j x hi hj, mul_left_comm],
    fun i ↦ (IsLocallyConstant.const c).mul (hφ.isLocallyConstant i)⟩

/-- Pointwise multiplication over a commutative semiring $R$ maps locally constant sections of
$\mathcal{L}_1$ and $\mathcal{L}_2$ to a locally constant section of
$\mathcal{L}_1 \otimes_R \mathcal{L}_2$. -/
lemma IsLocallyConstantSection.mul {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {φ₁ φ₂ : ∀ i : I, ↥(U i) → R} (h₁ : IsLocallyConstantSection L₁ φ₁)
    (h₂ : IsLocallyConstantSection L₂ φ₂) :
    IsLocallyConstantSection (L₁.tensor L₂) (φ₁ * φ₂) :=
  ⟨h₁.isSection.mul h₂.isSection, fun i ↦ (h₁.isLocallyConstant i).mul (h₂.isLocallyConstant i)⟩

/-- Compactly supported locally constant sections of $\mathcal{L}$ over a commutative semiring $R$
are closed under scalar multiplication. -/
lemma IsCompactlySupportedLocallyConstantSection.smul {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (c : R) {φ : ∀ i : I, ↥(U i) → R}
    (hφ : IsCompactlySupportedLocallyConstantSection L φ) :
    IsCompactlySupportedLocallyConstantSection L (c • φ) :=
  ⟨hφ.isLocallyConstantSection.smul c,
    IsCompact.of_isClosed_subset hφ.isCompact_closure_sectionSupport isClosed_closure
      (closure_mono (sectionSupport_smul_subset c φ))⟩

/-- The $R$-submodule of locally constant global sections of $\mathcal{L}$ over a commutative
semiring $R$. -/
def locallyConstantSectionSubmodule {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    Submodule R (∀ i : I, ↥(U i) → R) where
  carrier := {φ : ∀ i : I, ↥(U i) → R | IsLocallyConstantSection L φ}
  add_mem' ha hb := ha.add hb
  zero_mem' := ⟨fun _ _ _ _ _ ↦ by simp, fun _ ↦ IsLocallyConstant.const 0⟩
  smul_mem' c _ hφ := hφ.smul c

lemma locallyConstantSectionSubmodule_def {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) :
    (locallyConstantSectionSubmodule L : Set (∀ i : I, ↥(U i) → R)) =
      {φ : ∀ i : I, ↥(U i) → R | IsLocallyConstantSection L φ} := by rfl

/-- Membership in `locallyConstantSectionSubmodule` is equivalent to
`IsLocallyConstantSection`. -/
@[simp, grind =] lemma mem_locallyConstantSectionSubmodule_iff {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {φ : ∀ i : I, ↥(U i) → R} :
    φ ∈ locallyConstantSectionSubmodule L ↔ IsLocallyConstantSection L φ := by rfl

/-- The $R$-submodule of compactly supported locally constant global sections of $\mathcal{L}$
over a commutative semiring $R$. -/
def compactlySupportedLocallyConstantSectionSubmodule {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) : Submodule R (∀ i : I, ↥(U i) → R) where
  carrier := {φ : ∀ i : I, ↥(U i) → R | IsCompactlySupportedLocallyConstantSection L φ}
  add_mem' ha hb := ha.add hb
  zero_mem' := ⟨(locallyConstantSectionSubmodule L).zero_mem, by
    rw [sectionSupport_zero, closure_empty]; exact isCompact_empty⟩
  smul_mem' c _ hφ := hφ.smul c

lemma compactlySupportedLocallyConstantSectionSubmodule_def {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) :
    (compactlySupportedLocallyConstantSectionSubmodule L : Set (∀ i : I, ↥(U i) → R)) =
      {φ : ∀ i : I, ↥(U i) → R | IsCompactlySupportedLocallyConstantSection L φ} := by rfl

/-- Membership in `compactlySupportedLocallyConstantSectionSubmodule` is equivalent to
`IsCompactlySupportedLocallyConstantSection`. -/
@[simp, grind =] lemma mem_compactlySupportedLocallyConstantSectionSubmodule_iff
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {φ : ∀ i : I, ↥(U i) → R} :
    φ ∈ compactlySupportedLocallyConstantSectionSubmodule L ↔
      IsCompactlySupportedLocallyConstantSection L φ := by rfl

end CommLocalSystemSections

section TrivialLinearEquiv

variable {I X : Type*} [TopologicalSpace X]

/-- Over a unique chart index type $I$, locally constant sections of the trivial cocycle
$\underline{R}$ relative to a covering $U$ are canonically $R$-linearly equivalent to
`LocallyConstant X R`. -/
def trivialLocallyConstantSectionLinearEquiv [Unique I] (U : I → TopologicalSpace.Opens X)
    (R : Type*) [CommSemiring R] (hU : ⨆ i, U i = ⊤) :
    locallyConstantSectionSubmodule (RankOneCocycle.trivial U R hU) ≃ₗ[R]
      LocallyConstant X R where
  toFun φ :=
    ⟨fun x : X ↦ φ.1 default ⟨x, ((iSup_unique (f := U)).symm.trans hU).symm ▸ trivial⟩,
      (φ.2.isLocallyConstant default).comp_continuous (continuous_id.subtype_mk _)⟩
  invFun f :=
    ⟨fun _ x ↦ f x.1,
      ⟨fun _ _ _ _ _ ↦ (one_mul _).symm,
        fun _ ↦ f.isLocallyConstant.comp_continuous continuous_subtype_val⟩⟩
  left_inv φ := by
    ext i x
    obtain rfl := Subsingleton.elim i default
    rfl
  right_inv _ := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

lemma trivialLocallyConstantSectionLinearEquiv_def [Unique I] (U : I → TopologicalSpace.Opens X)
    (R : Type*) [CommSemiring R] (hU : ⨆ i, U i = ⊤) :
    (trivialLocallyConstantSectionLinearEquiv U R hU :
        locallyConstantSectionSubmodule (RankOneCocycle.trivial U R hU) → LocallyConstant X R) =
      fun φ ↦
        ⟨fun x : X ↦ φ.1 default ⟨x, ((iSup_unique (f := U)).symm.trans hU).symm ▸ trivial⟩,
          ((mem_locallyConstantSectionSubmodule_iff.mp φ.2).isLocallyConstant
            default).comp_continuous (continuous_id.subtype_mk _)⟩ := by rfl

@[simp, grind =] lemma trivialLocallyConstantSectionLinearEquiv_apply [Unique I]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [CommSemiring R] (hU : ⨆ i, U i = ⊤)
    (φ : locallyConstantSectionSubmodule (RankOneCocycle.trivial U R hU)) (x : X) :
    trivialLocallyConstantSectionLinearEquiv U R hU φ x =
      φ.1 default ⟨x, ((iSup_unique (f := U)).symm.trans hU).symm ▸ trivial⟩ := by rfl

@[simp, grind =] lemma trivialLocallyConstantSectionLinearEquiv_symm_apply [Unique I]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [CommSemiring R] (hU : ⨆ i, U i = ⊤)
    (f : LocallyConstant X R) (i : I) (x : ↥(U i)) :
    ((trivialLocallyConstantSectionLinearEquiv U R hU).symm f).1 i x = f x.1 := by rfl

end TrivialLinearEquiv

section NonVacuityWitnesses

private noncomputable def mobiusTwoArcCover :
    Fin 2 → TopologicalSpace.Opens (AddCircle (1 : ℝ)) :=
  fun i ↦ ⟨TauCeti.twoArcCircleCover i, TauCeti.isOpen_twoArcCircleCover i⟩

private lemma iSup_mobiusTwoArcCover : ⨆ i, mobiusTwoArcCover i = ⊤ := by
  apply TopologicalSpace.Opens.ext
  simpa only [mobiusTwoArcCover, TopologicalSpace.Opens.coe_iSup,
    TopologicalSpace.Opens.coe_mk, TopologicalSpace.Opens.coe_top] using
    TauCeti.iUnion_twoArcCircleCover

private noncomputable def mobiusRankOneCocycle : RankOneCocycle mobiusTwoArcCover ℤ where
  cover' := iSup_mobiusTwoArcCover
  transition i j x := TauCeti.mobiusCircleCocycle i j x.1
  transition_self' i x := TauCeti.mobiusCircleCocycle_self i x.1
  transition_mul' i j k x hi hj hk :=
    (mul_comm _ _).trans
      (TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle.mul_eq i j k x ⟨⟨hi, hj⟩, hk⟩)

private lemma isLocallyConstantCocycle_mobiusRankOneCocycle :
    IsLocallyConstantCocycle mobiusRankOneCocycle := by
  refine ⟨fun i j s ↦ ?_⟩
  have hcont :
      Continuous fun x : ↥(mobiusTwoArcCover i ⊓ mobiusTwoArcCover j) ↦
        (TauCeti.mobiusCircleCocycle i j x.1 : ℤ) :=
    continuous_of_discreteTopology.comp
      (TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle.continuousOn i j).domRestrict
  exact (isOpen_discrete s).preimage hcont

/-- Non-triviality witness: the Möbius local system on the circle `AddCircle (1 : ℝ)` over
$\mathbb{Z}$ relative to the two-arc open cover is a locally constant rank-one cocycle that is not
a coboundary. -/
lemma exists_isLocallyConstantCocycle_not_isCoboundary :
    ∃ (U : Fin 2 → TopologicalSpace.Opens (AddCircle (1 : ℝ))) (L : RankOneCocycle U ℤ),
      IsLocallyConstantCocycle L ∧
        ¬ ∃ (s : ∀ i : Fin 2, LocallyConstant ↥(U i) ℤˣ),
          L = RankOneCocycle.ofCoboundary U L.cover s := by
  refine ⟨mobiusTwoArcCover, mobiusRankOneCocycle, isLocallyConstantCocycle_mobiusRankOneCocycle,
    fun ⟨s, hs⟩ ↦ ?_⟩
  let xPos : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  let xNeg : AddCircle (1 : ℝ) := ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
  have hxPosP : xPos ∈ TauCeti.twoArcOverlapPos := by
    rw [TauCeti.twoArcOverlapPos_def]; exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hxNegN : xNeg ∈ TauCeti.twoArcOverlapNeg := by
    rw [TauCeti.twoArcOverlapNeg_def]; exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hxPosInter : xPos ∈ TauCeti.twoArcCircleCover 0 ∩ TauCeti.twoArcCircleCover 1 := by
    rw [TauCeti.twoArcCircleCover_inter_eq_union]; exact Or.inl hxPosP
  have hxNegInter : xNeg ∈ TauCeti.twoArcCircleCover 0 ∩ TauCeti.twoArcCircleCover 1 := by
    rw [TauCeti.twoArcCircleCover_inter_eq_union]; exact Or.inr hxNegN
  have : PreconnectedSpace ↥(mobiusTwoArcCover 0) :=
    isPreconnected_iff_preconnectedSpace.mp (TauCeti.isConnected_twoArcCircleCover 0).isPreconnected
  have : PreconnectedSpace ↥(mobiusTwoArcCover 1) :=
    isPreconnected_iff_preconnectedSpace.mp (TauCeti.isConnected_twoArcCircleCover 1).isPreconnected
  have h0eq : s 0 ⟨xPos, hxPosInter.1⟩ = s 0 ⟨xNeg, hxNegInter.1⟩ :=
    (s 0).isLocallyConstant.apply_eq_of_preconnectedSpace _ _
  have h1eq : s 1 ⟨xPos, hxPosInter.2⟩ = s 1 ⟨xNeg, hxNegInter.2⟩ :=
    (s 1).isLocallyConstant.apply_eq_of_preconnectedSpace _ _
  have hPos : mobiusRankOneCocycle.transition 0 1 ⟨xPos, hxPosInter.1, hxPosInter.2⟩ =
      s 0 ⟨xPos, hxPosInter.1⟩ * (s 1 ⟨xPos, hxPosInter.2⟩)⁻¹ := by
    rw [hs]; rfl
  have hNeg : mobiusRankOneCocycle.transition 0 1 ⟨xNeg, hxNegInter.1, hxNegInter.2⟩ =
      s 0 ⟨xNeg, hxNegInter.1⟩ * (s 1 ⟨xNeg, hxNegInter.2⟩)⁻¹ := by
    rw [hs]; rfl
  have heq : TauCeti.mobiusCircleCocycle 0 1 xPos = TauCeti.mobiusCircleCocycle 0 1 xNeg := by
    change mobiusRankOneCocycle.transition 0 1 ⟨xPos, hxPosInter.1, hxPosInter.2⟩ =
      mobiusRankOneCocycle.transition 0 1 ⟨xNeg, hxNegInter.1, hxNegInter.2⟩
    rw [hPos, hNeg, h0eq, h1eq]
  rw [TauCeti.mobiusCircleCocycle_of_mem_pos (by decide) hxPosP,
    TauCeti.mobiusCircleCocycle_of_mem_neg (by decide) hxNegN] at heq
  exact absurd (congrArg Units.val heq) (by decide)

/-- Constant-`⊤` open cover of $\mathbb{Z} \times [0, 1]$ indexed by $\mathbb{Z}$. -/
@[expose] def intUnitIntervalCover :
    ℤ → TopologicalSpace.Opens (ℤ × Set.Icc (0 : ℝ) 1) := fun _ ↦ ⊤

lemma intUnitIntervalCover_def :
    intUnitIntervalCover =
      fun _ : ℤ ↦ (⊤ : TopologicalSpace.Opens (ℤ × Set.Icc (0 : ℝ) 1)) := by rfl

@[simp, grind =] lemma intUnitIntervalCover_apply (i : ℤ) : intUnitIntervalCover i = ⊤ := by rfl

/-- The constant-`⊤` open cover `intUnitIntervalCover` covers $\mathbb{Z} \times [0, 1]$. -/
lemma iSup_intUnitIntervalCover : ⨆ i, intUnitIntervalCover i = ⊤ := iSup_const

/-- Reference point $(0, 0) \in \mathbb{Z} \times [0, 1]$ in the zero-indexed component. -/
def intUnitIntervalBase : ℤ × Set.Icc (0 : ℝ) 1 := (0, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)

@[simp, grind =] lemma intUnitIntervalBase_eq :
    intUnitIntervalBase = (0, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by rfl

/-- Shifted reference point $(1, 0) \in \mathbb{Z} \times [0, 1]$ in the unit-indexed component. -/
def intUnitIntervalShift : ℤ × Set.Icc (0 : ℝ) 1 := (1, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)

@[simp, grind =] lemma intUnitIntervalShift_eq :
    intUnitIntervalShift = (1, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by rfl

/-- Any locally constant map on $\mathbb{Z} \times [0, 1]$ takes equal values at $(0, 0)$ and
$(0, 1)$ along the connected slice $\{0\} \times [0, 1]$. -/
lemma isLocallyConstant_apply_intUnitIntervalBase_eq_one {Y : Type*}
    {f : ℤ × Set.Icc (0 : ℝ) 1 → Y} (hf : IsLocallyConstant f) :
    f intUnitIntervalBase = f (0, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hlc : IsLocallyConstant (fun t : Set.Icc (0 : ℝ) 1 ↦ f (0, t)) :=
    hf.comp_continuous
      ((continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) 1 ↦ (0 : ℤ)).prodMk continuous_id)
  exact hlc.apply_eq_of_preconnectedSpace t₀ t₁

/-- The product space $\mathbb{Z} \times [0, 1]$ does not carry the discrete topology. -/
lemma not_discreteTopology_int_prod_Icc : ¬ DiscreteTopology (ℤ × Set.Icc (0 : ℝ) 1) := by
  intro h
  have hlc : IsLocallyConstant (id : ℤ × Set.Icc (0 : ℝ) 1 → ℤ × Set.Icc (0 : ℝ) 1) :=
    fun s ↦ isOpen_discrete s
  have h01 : (0 : ℝ) = 1 :=
    congr_arg (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ))
      (isLocallyConstant_apply_intUnitIntervalBase_eq_one hlc)
  norm_num at h01

/-- The product space $\mathbb{Z} \times [0, 1]$ is not compact. -/
lemma not_compactSpace_int_prod_Icc : ¬ CompactSpace (ℤ × Set.Icc (0 : ℝ) 1) := fun _ ↦ by
  have himg : Prod.fst '' (Set.univ : Set (ℤ × Set.Icc (0 : ℝ) 1)) = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ ⟨(n, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩), trivial, rfl⟩
  exact Set.infinite_univ ((himg ▸ isCompact_univ.image continuous_fst).finite_of_discrete)

/-- The compact clopen component $W = \{0\} \times [0, 1] \subseteq \mathbb{Z} \times [0, 1]$. -/
def zeroUnitIntervalComponent : Set (ℤ × Set.Icc (0 : ℝ) 1) := {0} ×ˢ Set.univ

@[simp, grind =]
lemma zeroUnitIntervalComponent_eq : zeroUnitIntervalComponent = {0} ×ˢ Set.univ := by rfl

/-- The component $\{0\} \times [0, 1] \subseteq \mathbb{Z} \times [0, 1]$ contains at least two
distinct points. -/
lemma nontrivial_zeroUnitIntervalComponent : Nontrivial zeroUnitIntervalComponent := by
  refine ⟨⟨(0, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩), ⟨rfl, trivial⟩⟩,
    ⟨(0, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩), ⟨rfl, trivial⟩⟩, fun h ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := congr_arg (fun x : zeroUnitIntervalComponent ↦ (x.1.2 : ℝ)) h
  norm_num at h01

/-- The component $\{0\} \times [0, 1]$ is clopen in $\mathbb{Z} \times [0, 1]$. -/
lemma isClopen_zeroUnitIntervalComponent : IsClopen zeroUnitIntervalComponent :=
  ⟨isClosed_singleton.prod isClosed_univ, (isOpen_discrete ({0} : Set ℤ)).prod isOpen_univ⟩

/-- The component $\{0\} \times [0, 1]$ is compact in $\mathbb{Z} \times [0, 1]$. -/
lemma isCompact_zeroUnitIntervalComponent : IsCompact zeroUnitIntervalComponent :=
  isCompact_singleton.prod isCompact_univ

/-- The basepoint $(0, 0)$ lies in $\{0\} \times [0, 1]$. -/
lemma intUnitIntervalBase_mem_zeroUnitIntervalComponent :
    intUnitIntervalBase ∈ zeroUnitIntervalComponent := ⟨rfl, trivial⟩

private lemma isLocallyConstant_comp_fst {Y : Type*} (f : ℤ → Y) :
    IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦ f p.1) :=
  fun s ↦ (isOpen_discrete (f ⁻¹' s)).preimage continuous_fst

/-- Spatially varying rank-one real transition cocycle on $\mathbb{Z} \times [0, 1]$ relative to
`intUnitIntervalCover` with transitions
$g_{ij}(n, t) = 2^{(|n| + 1)(i - j)} \in \mathbb{R}^\times$. -/
noncomputable def intUnitIntervalTorsor : RankOneCocycle intUnitIntervalCover ℝ where
  cover' := iSup_intUnitIntervalCover
  transition i j p := (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * (i - j))
  transition_self' _ _ := by simp
  transition_mul' i j k _ _ _ _ := by rw [← zpow_add, ← mul_add, sub_add_sub_cancel]

lemma intUnitIntervalTorsor_def :
    intUnitIntervalTorsor =
      ⟨iSup_intUnitIntervalCover,
        fun i j p ↦ (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * (i - j)),
        fun _ _ ↦ by simp,
        fun i j k _ _ _ _ ↦ by rw [← zpow_add, ← mul_add, sub_add_sub_cancel]⟩ := by rfl

@[simp, grind =] lemma intUnitIntervalTorsor_transition_eq (i j : ℤ)
    (p : ↥(intUnitIntervalCover i ⊓ intUnitIntervalCover j)) :
    intUnitIntervalTorsor.transition i j p =
      (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * (i - j)) := by rfl

namespace RankOneCocycle

/-- `intUnitIntervalTorsor` has locally constant transition maps on
$\mathbb{Z} \times [0, 1]$. -/
instance instIsLocallyConstantCocycleIntUnitIntervalTorsor :
    IsLocallyConstantCocycle intUnitIntervalTorsor :=
  ⟨fun i j ↦
    (isLocallyConstant_comp_fst fun n : ℤ ↦
      (((Units.mk0 (2 : ℝ) two_ne_zero) ^
        (((n.natAbs : ℤ) + 1) * (i - j)) : ℝˣ) : ℝ)).comp_continuous
      continuous_subtype_val⟩

end RankOneCocycle

/-- `intUnitIntervalTorsor` satisfies `IsLocallyConstantCocycle` on
$\mathbb{Z} \times [0, 1]$. -/
lemma isLocallyConstantCocycle_intUnitIntervalTorsor :
    IsLocallyConstantCocycle intUnitIntervalTorsor := inferInstance

/-- Transition factor $g_{1, 0}(0, 0) = 2 \ne 1$ of `intUnitIntervalTorsor`. -/
lemma intUnitIntervalTorsor_transition_ne_one :
    (intUnitIntervalTorsor.transition 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠ 1 := by
  norm_num [intUnitIntervalTorsor_transition_eq, intUnitIntervalBase_eq]

/-- Spatial variation $g_{1, 0}(0, 0) \ne g_{1, 0}(1, 0)$ of `intUnitIntervalTorsor`. -/
lemma intUnitIntervalTorsor_transition_ne_shift :
    (intUnitIntervalTorsor.transition 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠
      (intUnitIntervalTorsor.transition 1 0 ⟨intUnitIntervalShift, trivial, trivial⟩ : ℝ) := by
  norm_num [intUnitIntervalTorsor_transition_eq, intUnitIntervalBase_eq, intUnitIntervalShift_eq]

/-- Spatially varying locally constant section $\varphi_i(n, t) = 2^{(|n| + 1) i}$ of
`intUnitIntervalTorsor` on $\mathbb{Z} \times [0, 1]$. -/
noncomputable def witnessLocallyConstantSection :
    ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ :=
  fun i p ↦ (2 : ℝ) ^ (((p.1.1.natAbs : ℤ) + 1) * i)

lemma witnessLocallyConstantSection_def :
    witnessLocallyConstantSection = fun i (p : ↥(intUnitIntervalCover i)) ↦
      (2 : ℝ) ^ (((p.1.1.natAbs : ℤ) + 1) * i) := by rfl

@[simp, grind =] lemma witnessLocallyConstantSection_apply (i : ℤ)
    (p : ↥(intUnitIntervalCover i)) :
    witnessLocallyConstantSection i p = (2 : ℝ) ^ (((p.1.1.natAbs : ℤ) + 1) * i) := by rfl

/-- `witnessLocallyConstantSection` is a global section of `intUnitIntervalTorsor`. -/
lemma isSection_witnessLocallyConstantSection :
    IsSection intUnitIntervalTorsor witnessLocallyConstantSection :=
  fun i j _ _ _ ↦ by
    simp only [witnessLocallyConstantSection_apply, intUnitIntervalTorsor_transition_eq,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      ← mul_add, sub_add_cancel]

/-- `witnessLocallyConstantSection` is a locally constant global section of
`intUnitIntervalTorsor`. -/
lemma isLocallyConstantSection_witnessLocallyConstantSection :
    IsLocallyConstantSection intUnitIntervalTorsor witnessLocallyConstantSection :=
  ⟨isSection_witnessLocallyConstantSection,
    fun i ↦ (isLocallyConstant_comp_fst
      (fun n : ℤ ↦ (2 : ℝ) ^ (((n.natAbs : ℤ) + 1) * i))).comp_continuous continuous_subtype_val⟩

/-- `witnessLocallyConstantSection` is a section of `intUnitIntervalTorsor` on
$\{0\} \times [0, 1]$. -/
lemma isSectionOn_witnessLocallyConstantSection :
    IsSectionOn intUnitIntervalTorsor zeroUnitIntervalComponent witnessLocallyConstantSection :=
  isSection_witnessLocallyConstantSection.isSectionOn zeroUnitIntervalComponent

/-- `witnessLocallyConstantSection` is not identically zero on $\mathbb{Z} \times [0, 1]$. -/
lemma witnessLocallyConstantSection_ne_zero : witnessLocallyConstantSection ≠ 0 := fun h0 ↦ by
  have h1 := congr_fun (congr_fun h0 0) ⟨intUnitIntervalBase, trivial⟩
  norm_num [witnessLocallyConstantSection_apply, intUnitIntervalBase_eq] at h1

/-- Compactly supported locally constant section
$\psi_i(n, t) = 2^i \cdot \mathbf{1}_{\{0\} \times [0, 1]}(n, t)$ of `intUnitIntervalTorsor` on
$\mathbb{Z} \times [0, 1]$. -/
noncomputable def witnessCompactlySupportedSection :
    ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ :=
  fun i p ↦ if p.1.1 = 0 then (2 : ℝ) ^ i else 0

lemma witnessCompactlySupportedSection_def :
    witnessCompactlySupportedSection = fun i (p : ↥(intUnitIntervalCover i)) ↦
      if p.1.1 = 0 then (2 : ℝ) ^ i else 0 := by rfl

@[simp, grind =] lemma witnessCompactlySupportedSection_apply (i : ℤ)
    (p : ↥(intUnitIntervalCover i)) :
    witnessCompactlySupportedSection i p = if p.1.1 = 0 then (2 : ℝ) ^ i else 0 := by rfl

/-- `witnessCompactlySupportedSection` is a compactly supported locally constant section of
`intUnitIntervalTorsor` supported on $\{0\} \times [0, 1]$. -/
lemma isCompactlySupportedLocallyConstantSection_witnessCompactlySupportedSection :
    IsCompactlySupportedLocallyConstantSection intUnitIntervalTorsor
      witnessCompactlySupportedSection := by
  refine ⟨⟨fun i j p _ _ ↦ ?_,
    fun i ↦ (isLocallyConstant_comp_fst
      (fun n : ℤ ↦ if n = 0 then (2 : ℝ) ^ i else 0)).comp_continuous continuous_subtype_val⟩, ?_⟩
  · by_cases hp : p.1 = 0
    · simp only [witnessCompactlySupportedSection_apply, intUnitIntervalTorsor_transition_eq, hp,
        Int.natAbs_zero, Nat.cast_zero, zero_add, one_mul, ↓reduceIte, Units.val_zpow_eq_zpow_val,
        Units.val_mk0, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_add_cancel]
    · simp [witnessCompactlySupportedSection_apply, hp]
  · refine IsCompact.of_isClosed_subset isCompact_zeroUnitIntervalComponent isClosed_closure ?_
    rw [← isClopen_zeroUnitIntervalComponent.isClosed.closure_eq]
    refine closure_mono fun p ⟨i, hi, hne⟩ ↦ ?_
    by_contra hp
    have hp0 : p.1 ≠ 0 := fun h0 ↦ hp ⟨h0, trivial⟩
    exact hne (by simp [witnessCompactlySupportedSection_apply, hp0])

/-- `witnessCompactlySupportedSection` is not identically zero on $\mathbb{Z} \times [0, 1]$. -/
lemma witnessCompactlySupportedSection_ne_zero : witnessCompactlySupportedSection ≠ 0 := fun h0 ↦ by
  have h1 := congr_fun (congr_fun h0 0) ⟨intUnitIntervalBase, trivial⟩
  norm_num [witnessCompactlySupportedSection_apply, intUnitIntervalBase_eq] at h1

private noncomputable def continuousNonLocallyConstantUnit (p : ℤ × Set.Icc (0 : ℝ) 1) : ℝˣ :=
  Units.mk0 ((p.2 : ℝ) + 1) (ne_of_gt (add_pos_of_nonneg_of_pos p.2.2.1 zero_lt_one))

/-- Non-vacuity witness for `IsLocallyConstantCocycle` on $\mathbb{Z} \times [0, 1]$ with a
spatially varying non-identically-$1$ transition cocycle. -/
lemma exists_isLocallyConstantCocycle_nontrivial :
    ∃ L : RankOneCocycle intUnitIntervalCover ℝ,
      (L.transition 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠ 1 ∧
      (L.transition 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠
        (L.transition 1 0 ⟨intUnitIntervalShift, trivial, trivial⟩ : ℝ) ∧
      IsLocallyConstantCocycle L :=
  ⟨intUnitIntervalTorsor, intUnitIntervalTorsor_transition_ne_one,
    intUnitIntervalTorsor_transition_ne_shift, isLocallyConstantCocycle_intUnitIntervalTorsor⟩

/-- Non-tautology witness for `IsLocallyConstantCocycle` on $\mathbb{Z} \times [0, 1]$ via the
continuous non-locally-constant transition $1$-cocycle $g_{ij}(n, t) = (t + 1)^{i - j}$. -/
lemma exists_not_isLocallyConstantCocycle :
    ∃ L : RankOneCocycle intUnitIntervalCover ℝ, ¬ IsLocallyConstantCocycle L := by
  refine ⟨⟨iSup_intUnitIntervalCover,
    fun i j p ↦ continuousNonLocallyConstantUnit p.1 ^ (i - j), fun _ _ ↦ by simp,
    fun i j k _ _ _ _ ↦ by rw [← zpow_add, sub_add_sub_cancel]⟩, fun h ↦ ?_⟩
  have hlc : IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦
      ((continuousNonLocallyConstantUnit p ^ ((1 : ℤ) - 0) : ℝˣ) : ℝ)) :=
    (h.isLocallyConstant 1 0).comp_continuous
      (continuous_id.subtype_mk fun _ ↦ ⟨trivial, trivial⟩)
  have heq := isLocallyConstant_apply_intUnitIntervalBase_eq_one hlc
  norm_num [continuousNonLocallyConstantUnit, intUnitIntervalBase_eq] at heq

/-- Non-vacuity witness for `IsSectionOn` on $\{0\} \times [0, 1]$ with a nonzero section. -/
lemma exists_isSectionOn_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsSectionOn intUnitIntervalTorsor zeroUnitIntervalComponent φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isSectionOn_witnessLocallyConstantSection⟩

/-- Non-tautology witness for `IsSectionOn` on $\{0\} \times [0, 1]$. -/
lemma exists_not_isSectionOn :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      ¬ IsSectionOn (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        zeroUnitIntervalComponent φ := by
  refine ⟨fun i _ ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have heq := h 0 1 intUnitIntervalBase intUnitIntervalBase_mem_zeroUnitIntervalComponent
    trivial trivial
  norm_num [RankOneCocycle.trivial_transition] at heq

/-- Non-vacuity witness for `IsSection` on $\mathbb{Z} \times [0, 1]$ with a nonzero section. -/
lemma exists_isSection_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ, φ ≠ 0 ∧ IsSection intUnitIntervalTorsor φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isSection_witnessLocallyConstantSection⟩

/-- Non-tautology witness for `IsSection` on $\mathbb{Z} \times [0, 1]$. -/
lemma exists_not_isSection :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      ¬ IsSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover) φ := by
  refine ⟨fun i _ ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have heq := h 0 1 intUnitIntervalBase trivial trivial
  norm_num [RankOneCocycle.trivial_transition] at heq

/-- Non-vacuity witness for `IsLocallyConstantSection` on $\mathbb{Z} \times [0, 1]$ with a
nonzero locally constant section. -/
lemma exists_isLocallyConstantSection_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsLocallyConstantSection intUnitIntervalTorsor φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isLocallyConstantSection_witnessLocallyConstantSection⟩

/-- Separating witness for `IsLocallyConstantSection` on $\mathbb{Z} \times [0, 1]$: the
continuous global section $(n, t) \mapsto t$ of $\underline{\mathbb{R}}$ is not locally constant
along $[0, 1]$. -/
lemma exists_not_isLocallyConstantSection :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      IsSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover) φ ∧
        ¬ IsLocallyConstantSection
          (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover) φ := by
  refine ⟨fun _ p ↦ (p.1.2 : ℝ), fun _ _ _ _ _ ↦ (one_mul _).symm, fun h ↦ ?_⟩
  have hlc : IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    (h.isLocallyConstant 0).comp_continuous (continuous_id.subtype_mk fun _ ↦ trivial)
  have heq := isLocallyConstant_apply_intUnitIntervalBase_eq_one hlc
  norm_num [intUnitIntervalBase_eq] at heq

/-- Non-vacuity witness for `IsCompactlySupportedLocallyConstantSection` on
$\mathbb{Z} \times [0, 1]$ with a nonzero compactly supported section supported on
$\{0\} \times [0, 1]$. -/
lemma exists_isCompactlySupportedLocallyConstantSection_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsCompactlySupportedLocallyConstantSection intUnitIntervalTorsor φ :=
  ⟨witnessCompactlySupportedSection, witnessCompactlySupportedSection_ne_zero,
    isCompactlySupportedLocallyConstantSection_witnessCompactlySupportedSection⟩

/-- Separating witness for `IsCompactlySupportedLocallyConstantSection` on
$\mathbb{Z} \times [0, 1]$: the constant locally constant global section $1$ of
$\underline{\mathbb{R}}$ does not have compact support. -/
lemma exists_not_isCompactlySupportedLocallyConstantSection :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      IsLocallyConstantSection
          (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover) φ ∧
        ¬ IsCompactlySupportedLocallyConstantSection
          (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover) φ := by
  refine ⟨fun _ _ ↦ 1, ⟨fun _ _ _ _ _ ↦ (one_mul _).symm, fun _ ↦ IsLocallyConstant.const 1⟩,
    fun h ↦ ?_⟩
  have hsupp : sectionSupport intUnitIntervalCover
      (fun (_ : ℤ) (_ : ↥(intUnitIntervalCover _)) ↦ (1 : ℝ)) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ ⟨0, trivial, one_ne_zero⟩
  have hcomp : IsCompact (Set.univ : Set (ℤ × Set.Icc (0 : ℝ) 1)) := by
    have hc := h.isCompact_closure_sectionSupport
    rwa [hsupp, closure_univ] at hc
  exact not_compactSpace_int_prod_Icc ⟨hcomp⟩

end NonVacuityWitnesses

end PaperLib.RankOneLocalSystem
