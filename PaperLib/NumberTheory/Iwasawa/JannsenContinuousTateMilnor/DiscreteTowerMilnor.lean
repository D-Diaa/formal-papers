/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.ContinuousCochainCohomology
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.LimOneMilnor
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Naturality

/-!
# Discrete `G`-Module Towers, Jannsen's Milnor Sequence, and Long Exact Sequences

This module develops countable inverse systems (towers) of discrete continuous `G`-modules,
their inverse-limit topological `G`-modules, Mittag-Leffler inheritance on continuous cochains,
Jannsen's Milnor short exact sequence
`0 → lim¹ H^k_cont(G, T_n) → H^{k+1}_cont(G, lim T) → lim H^{k+1}_cont(G, T_n) → 0`,
automatic isomorphism under finiteness of levelwise cohomology, and the long exact cohomology
sequence for strict short exact sequences of towers, all under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.DiscreteGModuleTower`,
  `DiscreteGModuleTower.LimModule`, `DiscreteGModuleTower.cochainComplexTower`:
  countable towers of discrete continuous `G`-modules, their inverse-limit topological `G`-module,
  and the induced tower of continuous cochain complexes.
* `PaperLib.NumberTheory.JannsenCohomology.ShortExactDiscreteGModuleTower`,
  `ShortExactDiscreteGModuleTower.connectingCohomology`:
  levelwise short exact sequences of discrete `G`-module towers and their connecting homomorphisms.

## Main results

* `PaperLib.NumberTheory.JannsenCohomology.DiscreteGModuleTower.contCochainComplexLimIso`,
  `DiscreteGModuleTower.isMittagLeffler_cochainComplexTower_term`:
  identification `C^•_cont(G, lim T) ≅ lim C^•_cont(G, T_n)` and Mittag-Leffler inheritance.
* `PaperLib.NumberTheory.JannsenCohomology.DiscreteGModuleTower.jannsenMilnorZeroEquiv`,
  `DiscreteGModuleTower.jannsen_milnor_shortExact`,
  `DiscreteGModuleTower.jannsenMilnorIsoOfIsMittagLeffler`,
  `DiscreteGModuleTower.jannsenMilnorIsoOfFinite`:
  Jannsen's Milnor short exact sequence and automatic isomorphism under finiteness.
* `PaperLib.NumberTheory.JannsenCohomology.ShortExactDiscreteGModuleTower.longExact_at_A`,
  `longExact_at_B`, `longExact_at_C`, `longExact_zero_injective`:
  long exact cohomology sequence for strict short exact sequences of towers.

## References

* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter II.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti

universe u v w

/-! ## Section 1: Discrete `G`-Module Towers, Inverse Limits, and Jannsen's Milnor Sequence -/

/-- A countable inverse system (tower) of discrete continuous `G`-modules over `R`. -/
structure DiscreteGModuleTower (R : Type u) [Ring R] (G : Type v) [Group G]
    [TopologicalSpace G] where
  /-- The underlying `R`-module at level `n`. -/
  obj : ℕ → Type w
  /-- Additive commutative group structure at each level. -/
  addCommGroup : ∀ n, AddCommGroup (obj n)
  /-- `R`-module structure at each level. -/
  module : ∀ n, Module R (obj n)
  /-- Topology at each level. -/
  topologicalSpace : ∀ n, TopologicalSpace (obj n)
  /-- Discreteness at each level. -/
  discreteTopology : ∀ n, DiscreteTopology (obj n)
  /-- `G`-action at each level. -/
  distribMulAction : ∀ n, DistribMulAction G (obj n)
  /-- Commutativity of the `G`-action and `R`-module structure at each level. -/
  smulCommClass : ∀ n, SMulCommClass G R (obj n)
  /-- Continuity of the `G`-action at each level. -/
  continuousSMul : ∀ n, ContinuousSMul G (obj n)
  /-- Transition `R`-linear map `obj (n + 1) →ₗ[R] obj n`. -/
  transition : ∀ n, obj (n + 1) →ₗ[R] obj n
  /-- `G`-equivariance of the transition maps. -/
  transition_smul : ∀ n (g : G) (x : obj (n + 1)), transition n (g • x) = g • transition n x

namespace DiscreteGModuleTower

section Basic

variable {R : Type u} [Ring R] {G : Type v} [Group G] [TopologicalSpace G]
  (T : DiscreteGModuleTower.{u, v, w} R G)

instance instAddCommGroupObj (n : ℕ) : AddCommGroup (T.obj n) := T.addCommGroup n

instance instModuleObj (n : ℕ) : Module R (T.obj n) := T.module n

instance instTopologicalSpaceObj (n : ℕ) : TopologicalSpace (T.obj n) := T.topologicalSpace n

instance instDiscreteTopologyObj (n : ℕ) : DiscreteTopology (T.obj n) := T.discreteTopology n

instance instContinuousConstSMulObj (n : ℕ) : ContinuousConstSMul R (T.obj n) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

instance instDistribMulActionObj (n : ℕ) : DistribMulAction G (T.obj n) := T.distribMulAction n

instance instSMulCommClassObj (n : ℕ) : SMulCommClass G R (T.obj n) := T.smulCommClass n

instance instContinuousSMulObj (n : ℕ) : ContinuousSMul G (T.obj n) := T.continuousSMul n

/-- The underlying `TauCeti.ModuleTower R` of a discrete `G`-module tower. -/
@[expose]
def toModuleTower : TauCeti.ModuleTower.{w} R := mkModuleTower R T.obj T.transition

@[simp]
theorem toModuleTower_obj (n : ℕ) : T.toModuleTower.obj (op n) = ModuleCat.of R (T.obj n) := rfl

@[simp]
theorem toModuleTower_transition (n : ℕ) : T.toModuleTower.transition n = T.transition n :=
  mkModuleTower_transition R T.obj T.transition n

/-- The inverse-limit topological `G`-module `lim T` with the subspace topology from
`∏ₙ T.obj n`. -/
def LimModule : Type w := T.toModuleTower.lim

instance instAddCommGroupLimModule : AddCommGroup T.LimModule :=
  inferInstanceAs (AddCommGroup T.toModuleTower.lim)

instance instModuleLimModule : Module R T.LimModule :=
  inferInstanceAs (Module R T.toModuleTower.lim)

/-- Canonical `R`-linear equivalence `T.LimModule ≃ₗ[R] T.toModuleTower.lim`. -/
def limModuleEquiv : T.LimModule ≃ₗ[R] T.toModuleTower.lim := LinearEquiv.refl R _

/-- The coordinate map `T.LimModule → ∀ n, T.obj n`. -/
def limToPi (x : T.LimModule) (n : ℕ) : T.obj n :=
  (T.limModuleEquiv x : T.toModuleTower.Product) n

@[ext]
theorem limModule_ext {x y : T.LimModule} (h : ∀ n, T.limToPi x n = T.limToPi y n) : x = y :=
  T.limModuleEquiv.injective (Subtype.ext (funext h))

/-- The coordinate embedding `T.limToPi : T.LimModule → ∀ n, T.obj n` is injective. -/
theorem limToPi_injective : Function.Injective T.limToPi := fun _ _ h ↦
  T.limModule_ext (congrFun h)

@[simp]
theorem limToPi_add (x y : T.LimModule) (n : ℕ) :
    T.limToPi (x + y) n = T.limToPi x n + T.limToPi y n := by rfl

@[simp]
theorem limToPi_neg (x : T.LimModule) (n : ℕ) : T.limToPi (-x) n = -T.limToPi x n := by rfl

@[simp]
theorem limToPi_smul_scalar (r : R) (x : T.LimModule) (n : ℕ) :
    T.limToPi (r • x) n = r • T.limToPi x n := by rfl

/-- Adjacent coordinates of an element in `T.LimModule` are compatible under `T.transition`. -/
theorem transition_limToPi_succ (x : T.LimModule) (n : ℕ) :
    T.transition n (T.limToPi x (n + 1)) = T.limToPi x n := by
  have h := T.toModuleTower.transition_coe_lim_succ (T.limModuleEquiv x) n
  rwa [T.toModuleTower_transition] at h

/-- Construct an element of `T.LimModule` from a compatible sequence in `∀ n, T.obj n`. -/
def mkLim (x : ∀ n, T.obj n) (hx : ∀ n, T.transition n (x (n + 1)) = x n) : T.LimModule :=
  T.limModuleEquiv.symm ⟨x, T.toModuleTower.mem_lim.2 fun n ↦ by
    rw [T.toModuleTower_transition]; exact hx n⟩

@[simp]
theorem limToPi_mkLim (x : ∀ n, T.obj n) (hx : ∀ n, T.transition n (x (n + 1)) = x n) (n : ℕ) :
    T.limToPi (T.mkLim x hx) n = x n := by
  rfl

instance instTopologicalSpaceLimModule : TopologicalSpace T.LimModule :=
  TopologicalSpace.induced T.limToPi Pi.topologicalSpace

/-- The coordinate map `T.limToPi` induces the inverse-limit topology on `T.LimModule`. -/
theorem isInducing_limToPi : Topology.IsInducing T.limToPi := ⟨rfl⟩

/-- The coordinate map `T.limToPi` is a topological embedding into the product `∀ n, T.obj n`. -/
theorem isEmbedding_limToPi : Topology.IsEmbedding T.limToPi :=
  ⟨T.isInducing_limToPi, T.limToPi_injective⟩

/-- A map into `T.LimModule` is continuous iff every coordinate composition is continuous. -/
theorem continuous_iff_coord {X : Type*} [TopologicalSpace X] {f : X → T.LimModule} :
    Continuous f ↔ ∀ n, Continuous fun x ↦ T.limToPi (f x) n := by
  rw [T.isInducing_limToPi.continuous_iff, continuous_pi_iff]; rfl

private theorem continuous_limToPi_coord (n : ℕ) : Continuous fun x : T.LimModule ↦ T.limToPi x n :=
  (continuous_apply (A := fun i ↦ T.obj i) n).comp T.isInducing_limToPi.continuous

instance instIsTopologicalAddGroupLimModule : IsTopologicalAddGroup T.LimModule where
  continuous_add := T.continuous_iff_coord.2 fun n ↦ by
    have h : (fun x : T.LimModule × T.LimModule ↦ T.limToPi (x.1 + x.2) n) =
        fun x ↦ T.limToPi x.1 n + T.limToPi x.2 n := funext fun _ ↦ T.limToPi_add _ _ n
    rw [h]
    exact ((T.continuous_limToPi_coord n).comp continuous_fst).add
      ((T.continuous_limToPi_coord n).comp continuous_snd)
  continuous_neg := T.continuous_iff_coord.2 fun n ↦ by
    have h : (fun x : T.LimModule ↦ T.limToPi (-x) n) = fun x ↦ -T.limToPi x n :=
      funext fun _ ↦ T.limToPi_neg _ n
    rw [h]
    exact (T.continuous_limToPi_coord n).neg

instance instContinuousConstSMulLimModule : ContinuousConstSMul R T.LimModule where
  continuous_const_smul r := T.continuous_iff_coord.2 fun n ↦ by
    have h : (fun x : T.LimModule ↦ T.limToPi (r • x) n) = (fun y : T.obj n ↦ r • y) ∘
        fun x ↦ T.limToPi x n := funext fun _ ↦ T.limToPi_smul_scalar r _ n
    rw [h]
    exact (continuous_of_discreteTopology (α := T.obj n)).comp (T.continuous_limToPi_coord n)

instance instT2SpaceLimModule : T2Space T.LimModule := T.isEmbedding_limToPi.t2Space

instance instTotallyDisconnectedSpaceLimModule : TotallyDisconnectedSpace T.LimModule :=
  ⟨T.isEmbedding_limToPi.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance instSMulLimModule : SMul G T.LimModule where
  smul g x := T.mkLim (fun n ↦ g • T.limToPi x n) fun n ↦ by
    rw [T.transition_smul, T.transition_limToPi_succ]

@[simp]
theorem limToPi_smul (g : G) (x : T.LimModule) (n : ℕ) :
    T.limToPi (g • x) n = g • T.limToPi x n := by
  rfl

instance instDistribMulActionLimModule : DistribMulAction G T.LimModule where
  one_smul x := T.limModule_ext fun n ↦ by rw [limToPi_smul, one_smul]
  mul_smul g h x := T.limModule_ext fun n ↦ by simp only [limToPi_smul, mul_smul]
  smul_zero g := T.limModule_ext fun n ↦ by
    rw [limToPi_smul]; change g • (0 : T.obj n) = 0; exact smul_zero g
  smul_add g x y := T.limModule_ext fun n ↦ by simp only [limToPi_smul, limToPi_add, smul_add]

instance instSMulCommClassLimModule : SMulCommClass G R T.LimModule :=
  ⟨fun g r x ↦ T.limModule_ext fun n ↦ by simp only [limToPi_smul, limToPi_smul_scalar, smul_comm]⟩

instance instContinuousSMulLimModule : ContinuousSMul G T.LimModule where
  continuous_smul := T.continuous_iff_coord.2 fun n ↦ by
    have h : (fun x : G × T.LimModule ↦ T.limToPi (x.1 • x.2) n) =
        fun x ↦ x.1 • T.limToPi x.2 n := funext fun _ ↦ T.limToPi_smul _ _ n
    rw [h]
    exact continuous_fst.smul ((T.continuous_limToPi_coord n).comp continuous_snd)

instance instCompactSpaceLimModule [∀ n, Finite (T.obj n)] : CompactSpace T.LimModule := by
  have hclosed : IsClosed (Set.range T.limToPi) := by
    have heq : Set.range T.limToPi =
        ⋂ n : ℕ, {x : ∀ k, T.obj k | T.transition n (x (n + 1)) = x n} := by
      ext x
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy⟩ n ↦ hy ▸ T.transition_limToPi_succ y n,
        fun hx ↦ ⟨T.mkLim x hx, funext fun n ↦ T.limToPi_mkLim x hx n⟩⟩
    rw [heq]
    exact isClosed_iInter fun n ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply (n + 1)))
        (continuous_apply n)
  exact (Topology.IsClosedEmbedding.mk T.isEmbedding_limToPi hclosed).compactSpace

/-- The canonical projection `lim T →ₗ[R] T.obj n`. -/
def limProj (n : ℕ) : T.LimModule →ₗ[R] T.obj n where
  toFun x := T.limToPi x n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem limProj_apply (n : ℕ) (x : T.LimModule) : T.limProj n x = T.limToPi x n := by rfl

/-- The canonical projection `T.limProj n : T.LimModule → T.obj n` is continuous. -/
@[fun_prop]
theorem continuous_limProj (n : ℕ) : Continuous (T.limProj n) := by
  have h : (T.limProj n : T.LimModule → T.obj n) = fun x ↦ T.limToPi x n :=
    funext (T.limProj_apply n)
  rw [h]
  exact T.continuous_limToPi_coord n

/-- The canonical projection `T.limProj n` is `G`-equivariant. -/
theorem limProj_smul (n : ℕ) (g : G) (x : T.LimModule) :
    T.limProj n (g • x) = g • T.limProj n x := by
  rw [limProj_apply, limProj_apply, limToPi_smul]

/-- The projections `T.limProj` commute with the transition maps `T.transition`. -/
theorem transition_comp_limProj (n : ℕ) : T.transition n ∘ₗ T.limProj (n + 1) = T.limProj n :=
  LinearMap.ext fun x ↦ T.transition_limToPi_succ x n

end Basic

/-- Construct a constant `DiscreteGModuleTower` from a single discrete `G`-module `M`. -/
def const (R : Type u) [Ring R] (G : Type v) [Group G] [TopologicalSpace G]
    (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M] :
    DiscreteGModuleTower.{u, v, w} R G where
  obj _ := M; addCommGroup _ := inferInstance; module _ := inferInstance
  topologicalSpace _ := inferInstance; discreteTopology _ := inferInstance
  distribMulAction _ := inferInstance; smulCommClass _ := inferInstance
  continuousSMul _ := inferInstance; transition _ := LinearMap.id; transition_smul _ _ _ := rfl

section Milnor

variable {R : Type u} [Ring R] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (T : DiscreteGModuleTower.{u, v, w} R G)

/-- The tower of continuous inhomogeneous cochain complexes `(C^•_cont(G, T_n))_{n ∈ ℕ}`. -/
@[expose]
def cochainComplexTower : TauCeti.ComplexTower.{max v w} R (ComplexShape.up ℕ) :=
  Functor.ofOpSequence (X := fun n ↦ contCochainComplex R G (T.obj n)) fun n ↦
    contCochainComplexCoeffMap R G (T.transition n) continuous_of_discreteTopology
      (T.transition_smul n)

@[simp]
theorem cochainComplexTower_obj (n : ℕ) :
    T.cochainComplexTower.obj (op n) = contCochainComplex R G (T.obj n) := rfl

/-- Pointwise evaluation of the transition map on the `k`-cochain tower of `T`. -/
theorem cochainComplexTower_term_transition_apply (k n : ℕ) (c : ContCochain G (T.obj (n + 1)) k)
    (g : Fin k → G) :
    (show ContCochain G (T.obj n) k from (T.cochainComplexTower.term k).transition n c) g =
      T.transition n (c g) := by
  have h1 : (T.cochainComplexTower.term k).transition n =
      ((T.cochainComplexTower.map (homOfLE (Nat.le_succ n)).op).f k).hom :=
    (T.cochainComplexTower.term k).transition_def n
  have h2 : T.cochainComplexTower.map (homOfLE (Nat.le_succ n)).op =
      contCochainComplexCoeffMap R G (T.transition n) continuous_of_discreteTopology
        (T.transition_smul n) :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  have h3 := congrArg (fun φ : ContCochain G (T.obj (n + 1)) k →ₗ[R] ContCochain G (T.obj n) k ↦
      φ c g) (h1.trans (congrArg (fun ψ ↦ (ψ.f k).hom) h2))
  have h4 := congrArg (fun φ : ContCochain G (T.obj (n + 1)) k →ₗ[R] ContCochain G (T.obj n) k ↦
      φ c g) (contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) (T.transition n)
        continuous_of_discreteTopology (T.transition_smul n) k)
  exact (h3.trans h4).trans (contCochainMap_apply _ _ _ _ _ _)

private theorem cochainComplexTower_term_transitionOfLE_apply {k m n : ℕ} (hmn : m ≤ n)
    (c : ContCochain G (T.obj n) k) (g : Fin k → G) :
    (show ContCochain G (T.obj m) k from (T.cochainComplexTower.term k).transitionOfLE hmn c) g =
      T.toModuleTower.transitionOfLE hmn (c g) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [ModuleTower.transitionOfLE_refl, ModuleTower.transitionOfLE_refl]; rfl
  | succ n hmn ih =>
    have h1 := ModuleTower.transitionOfLE_transition (F := T.cochainComplexTower.term k) hmn c
    have h2 := ModuleTower.transitionOfLE_transition (F := T.toModuleTower) hmn (c g)
    have h1g := congrArg (fun d : ContCochain G (T.obj m) k ↦ d g) h1
    rw [← h1g, ← h2]
    let c' : ContCochain G (T.obj n) k := (T.cochainComplexTower.term k).transition n c
    refine (ih c').trans (congrArg (T.toModuleTower.transitionOfLE hmn) ?_)
    rw [T.toModuleTower_transition]
    exact T.cochainComplexTower_term_transition_apply k n c g

private def contCochainLimEquiv (k : ℕ) :
    ContCochain G T.LimModule k ≃ₗ[R] (T.cochainComplexTower.term k).lim where
  toFun c :=
    ⟨fun n ↦ contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k c,
      (T.cochainComplexTower.term k).mem_lim.2 fun n ↦ ContinuousMap.ext fun g ↦ by
        refine (T.cochainComplexTower_term_transition_apply k n _ g).trans ?_
        rw [contCochainMap_apply, contCochainMap_apply]
        exact T.transition_limToPi_succ (c g) n⟩
  invFun s :=
    ⟨fun g ↦ T.mkLim (fun n ↦ (show ContCochain G (T.obj n) k from s.1 n) g) fun n ↦ by
        have hs := (T.cochainComplexTower.term k).transition_coe_lim_succ s n
        have hg := congrArg (fun d : ContCochain G (T.obj n) k ↦ d g) hs
        exact (T.cochainComplexTower_term_transition_apply k n (s.1 (n + 1)) g).symm.trans hg,
      T.continuous_iff_coord.2 fun n ↦
        (show ContCochain G (T.obj n) k from s.1 n).continuous⟩
  left_inv c := ContinuousMap.ext fun g ↦ T.limModule_ext fun n ↦ by
    change contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k c g =
      T.limToPi (c g) n
    rw [contCochainMap_apply]; rfl
  right_inv s := Subtype.ext <| funext fun n ↦ ContinuousMap.ext fun g ↦ by
    change contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k _ g =
      (show ContCochain G (T.obj n) k from s.1 n) g
    rw [contCochainMap_apply]; rfl
  map_add' c₁ c₂ := Subtype.ext <| funext fun n ↦ ContinuousMap.ext fun g ↦ by
    change contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k
        (c₁ + c₂) g =
      contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k c₁ g +
      contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k c₂ g
    rw [map_add]; rfl
  map_smul' r c := Subtype.ext <| funext fun n ↦ ContinuousMap.ext fun g ↦ by
    change contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k
        (r • c) g =
      r • contCochainMap (ContinuousMonoidHom.id G) (T.limProj n) (T.continuous_limProj n) k c g
    rw [map_smul]; rfl

/-- Canonical isomorphism of cochain complexes `C^•_cont(G, lim T) ≅ lim C^•_cont(G, T_n)`. -/
def contCochainComplexLimIso :
    contCochainComplex R G T.LimModule ≅ T.cochainComplexTower.limComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (T.contCochainLimEquiv k).toModuleIso)
    fun i j hij ↦ by
      rcases hij with rfl
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (c : ContCochain G T.LimModule i) ↦
        Subtype.ext <| funext fun n ↦ ContinuousMap.ext fun g ↦ ?_
      have hL := congrArg (fun d : ContCochain G (T.obj n) (i + 1) ↦ d g)
        (T.cochainComplexTower.limComplex_d_hom_apply i (i + 1) (T.contCochainLimEquiv i c) n)
      have hL1 : (show ContCochain G (T.obj n) (i + 1) from
          ((T.cochainComplexTower.limComplex.d i (i + 1)).hom
            (T.contCochainLimEquiv i c)).1 n) g =
          (show ContCochain G (T.obj n) (i + 1) from
            ((T.cochainComplexTower.obj (op n)).d i (i + 1)).hom
              ((T.contCochainLimEquiv i c).1 n)) g := by
        have hπ1 := congrArg (fun d : ContCochain G (T.obj n) (i + 1) ↦ d g)
          (ModuleTower.limπ_apply (F := T.cochainComplexTower.term (i + 1)) n
            ((T.cochainComplexTower.limComplex.d i (i + 1)).hom (T.contCochainLimEquiv i c)))
        have hπ2 := congrArg (fun d : ContCochain G (T.obj n) i ↦
            (show ContCochain G (T.obj n) (i + 1) from
              ((T.cochainComplexTower.obj (op n)).d i (i + 1)).hom d) g)
          (ModuleTower.limπ_apply (F := T.cochainComplexTower.term i) n (T.contCochainLimEquiv i c))
        exact hπ1.symm.trans (hL.trans hπ2)
      have hcomm := (contCochainComplexCoeffMap R G (T.limProj n) (T.continuous_limProj n)
        (T.limProj_smul n)).comm i (i + 1)
      have hcg := congrArg (fun ψ ↦ (show ContCochain G (T.obj n) (i + 1) from ψ.hom c) g) hcomm
      have hmid : (show ContCochain G (T.obj n) (i + 1) from
          ((T.cochainComplexTower.obj (op n)).d i (i + 1)).hom
            ((T.contCochainLimEquiv i c).1 n)) g =
          (show ContCochain G (T.obj n) (i + 1) from
            (((contCochainComplexCoeffMap R G (T.limProj n) (T.continuous_limProj n)
              (T.limProj_smul n)).f i ≫
                (contCochainComplex R G (T.obj n)).d i (i + 1)).hom c)) g := by
        have hf := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) (T.limProj n)
          (T.continuous_limProj n) (T.limProj_smul n) i
        exact congrArg (fun φ : ContCochain G T.LimModule i →ₗ[R] ContCochain G (T.obj n) i ↦
            (show ContCochain G (T.obj n) (i + 1) from
              ((contCochainComplex R G (T.obj n)).d i (i + 1)).hom (φ c)) g) hf.symm
      have hR : (show ContCochain G (T.obj n) (i + 1) from
          (((contCochainComplex R G T.LimModule).d i (i + 1) ≫
            (contCochainComplexCoeffMap R G (T.limProj n) (T.continuous_limProj n)
              (T.limProj_smul n)).f (i + 1)).hom c)) g =
          (show ContCochain G (T.obj n) (i + 1) from
            (T.contCochainLimEquiv (i + 1)
              (((contCochainComplex R G T.LimModule).d i (i + 1)).hom c)).1 n) g := by
        have hf := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) (T.limProj n)
          (T.continuous_limProj n) (T.limProj_smul n) (i + 1)
        exact congrArg (fun φ : ContCochain G T.LimModule (i + 1) →ₗ[R]
            ContCochain G (T.obj n) (i + 1) ↦
            φ (((contCochainComplex R G T.LimModule).d i (i + 1)).hom c) g) hf
      exact (hL1.trans hmid).trans (hcg.trans hR)

/-- **Mittag-Leffler inheritance on continuous cochains**: if `T` is a Mittag-Leffler tower of
discrete `G`-modules, then `(C^k_cont(G, T_n))` is Mittag-Leffler for every `k : ℕ`. -/
theorem isMittagLeffler_cochainComplexTower_term (hML : T.toModuleTower.IsMittagLeffler)
    (k : ℕ) : (T.cochainComplexTower.term k).IsMittagLeffler := by
  rw [ModuleTower.isMittagLeffler_iff_ranges] at hML ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hML n
  refine ⟨m, hnm, fun r hmr ↦ le_antisymm
    ((T.cochainComplexTower.term k).range_transitionOfLE_le hnm hmr) ?_⟩
  rintro _ ⟨h, rfl⟩
  have hlift : ∀ y : T.obj m,
      ∃ z : T.obj r, T.toModuleTower.transitionOfLE (hnm.trans hmr) z =
        T.toModuleTower.transitionOfLE hnm y := fun y ↦ by
    have hmem : T.toModuleTower.transitionOfLE hnm y ∈
        LinearMap.range (T.toModuleTower.transitionOfLE (hnm.trans hmr)) := by
      rw [hm r hmr]; exact ⟨y, rfl⟩
    exact hmem
  let σ : T.obj m → T.obj r := fun y ↦ Classical.choose (hlift y)
  let h0 : ContCochain G (T.obj m) k := h
  have hcont : Continuous (σ ∘ h0) :=
    (continuous_of_discreteTopology (α := T.obj m)).comp h0.continuous
  let h' : ContCochain G (T.obj r) k := ⟨fun g ↦ σ (h0 g), hcont⟩
  refine ⟨h', ContinuousMap.ext fun g ↦ ?_⟩
  rw [T.cochainComplexTower_term_transitionOfLE_apply (hnm.trans hmr) h' g,
    T.cochainComplexTower_term_transitionOfLE_apply hnm h0 g]
  exact Classical.choose_spec (hlift (h0 g))

/-- The canonical homology isomorphism
`H^k_cont(G, lim T) ≃ₗ[R] H^k(lim C^•_cont(G, T_n))`. -/
def contCohomologyLimEquiv (k : ℕ) :
    contCohomology R G T.LimModule k ≃ₗ[R] T.cochainComplexTower.limComplex.homology k :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{max v w} R) (ComplexShape.up ℕ) k).mapIso
    T.contCochainComplexLimIso).toLinearEquiv

/-- The Milnor comparison homomorphism `H^k_cont(G, lim T) →ₗ[R] lim H^k_cont(G, T_n)`. -/
def jannsenComparisonMap (k : ℕ) :
    contCohomology R G T.LimModule k →ₗ[R] (T.cochainComplexTower.homology k).lim :=
  T.cochainComplexTower.homologyToLim k ∘ₗ (T.contCohomologyLimEquiv k).toLinearMap

/-- **Jannsen's Milnor exact sequence in degree `0`**:
`H⁰_cont(G, lim T) ≃ₗ[R] lim H⁰_cont(G, T_n)` for any Mittag-Leffler tower `T`. -/
def jannsenMilnorZeroEquiv (hML : T.toModuleTower.IsMittagLeffler) :
    contCohomology R G T.LimModule 0 ≃ₗ[R] (T.cochainComplexTower.homology 0).lim :=
  (T.contCohomologyLimEquiv 0).trans
    (milnorZeroEquiv T.cochainComplexTower
      (shift_surjective_of_term_isMittagLeffler T.cochainComplexTower
        (T.isMittagLeffler_cochainComplexTower_term hML)))

/-- The `lim¹`-insertion map `lim¹ H^k_cont(G, T_n) →ₗ[R] H^{k+1}_cont(G, lim T)`. -/
def jannsenLimOneMap (hML : T.toModuleTower.IsMittagLeffler) (k : ℕ) :
    (T.cochainComplexTower.homology k).limOne →ₗ[R] contCohomology R G T.LimModule (k + 1) :=
  (T.contCohomologyLimEquiv (k + 1)).symm.toLinearMap ∘ₗ
    T.cochainComplexTower.limOneToHomology
      (shift_surjective_of_term_isMittagLeffler T.cochainComplexTower
        (T.isMittagLeffler_cochainComplexTower_term hML))
      (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl)

/-- **Jannsen's Milnor exact sequence**:
`0 → lim¹ H^k_cont(G, T_n) → H^{k+1}_cont(G, lim T) → lim H^{k+1}_cont(G, T_n) → 0`. -/
theorem jannsen_milnor_shortExact (hML : T.toModuleTower.IsMittagLeffler) (k : ℕ) :
    Function.Injective (T.jannsenLimOneMap hML k) ∧
      Function.Exact (T.jannsenLimOneMap hML k) (T.jannsenComparisonMap (k + 1)) ∧
      Function.Surjective (T.jannsenComparisonMap (k + 1)) := by
  have hshift := shift_surjective_of_term_isMittagLeffler T.cochainComplexTower
    (T.isMittagLeffler_cochainComplexTower_term hML)
  obtain ⟨hinj, hex, hsurj⟩ := milnor_shortExact T.cochainComplexTower hshift k
  refine ⟨(T.contCohomologyLimEquiv (k + 1)).symm.injective.comp hinj, fun x ↦ ?_,
    hsurj.comp (T.contCohomologyLimEquiv (k + 1)).surjective⟩
  change T.cochainComplexTower.homologyToLim (k + 1) (T.contCohomologyLimEquiv (k + 1) x) = 0 ↔ _
  rw [hex (T.contCohomologyLimEquiv (k + 1) x)]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · change (T.contCohomologyLimEquiv (k + 1)).symm _ = x; rw [ha, LinearEquiv.symm_apply_apply]
  · rw [← ha]; exact (LinearEquiv.apply_symm_apply _ _).symm

/-- If `H^k_cont(G, T_n)` is Mittag-Leffler, then
`H^{k+1}_cont(G, lim T) ≃ₗ[R] lim H^{k+1}_cont(G, T_n)`. -/
def jannsenMilnorIsoOfIsMittagLeffler (hML : T.toModuleTower.IsMittagLeffler) (k : ℕ)
    (hH : (T.cochainComplexTower.homology k).IsMittagLeffler) :
    contCohomology R G T.LimModule (k + 1) ≃ₗ[R] (T.cochainComplexTower.homology (k + 1)).lim :=
  (T.contCohomologyLimEquiv (k + 1)).trans
    (milnorIsoOfIsMittagLeffler T.cochainComplexTower
      (shift_surjective_of_term_isMittagLeffler T.cochainComplexTower
        (T.isMittagLeffler_cochainComplexTower_term hML))
      k hH)

/-- If each level `H^k_cont(G, T_n)` is finite, then
`H^{k+1}_cont(G, lim T) ≃ₗ[R] lim H^{k+1}_cont(G, T_n)`. -/
def jannsenMilnorIsoOfFinite (hML : T.toModuleTower.IsMittagLeffler) (k : ℕ)
    (hfin : ∀ n, Finite (contCohomology R G (T.obj n) k)) :
    contCohomology R G T.LimModule (k + 1) ≃ₗ[R] (T.cochainComplexTower.homology (k + 1)).lim :=
  have : ∀ n, Finite ((T.cochainComplexTower.homology k).obj (op n)) := fun n ↦ hfin n
  T.jannsenMilnorIsoOfIsMittagLeffler hML k (isMittagLeffler_of_finite _)

end Milnor

end DiscreteGModuleTower

/-! ## Section 3: Strict Short Exact Sequences of Towers & Long Exact Cohomology Sequence -/

/-- A levelwise `G`-equivariant short exact sequence `0 → A → B → C → 0` of discrete `G`-module
towers over `R`. -/
structure ShortExactDiscreteGModuleTower (R : Type u) [Ring R] (G : Type v) [Group G]
    [TopologicalSpace G] (A B C : DiscreteGModuleTower.{u, v, w} R G) where
  /-- Levelwise injective morphism `A_n →ₗ[R] B_n`. -/
  f : ∀ n, A.obj n →ₗ[R] B.obj n
  /-- Levelwise surjective morphism `B_n →ₗ[R] C_n`. -/
  g : ∀ n, B.obj n →ₗ[R] C.obj n
  /-- `G`-equivariance of `f`. -/
  f_smul : ∀ n (γ : G) (a : A.obj n), f n (γ • a) = γ • f n a
  /-- `G`-equivariance of `g`. -/
  g_smul : ∀ n (γ : G) (b : B.obj n), g n (γ • b) = γ • g n b
  /-- Compatibility of `f` with transitions. -/
  f_comm : ∀ n, f n ∘ₗ A.transition n = B.transition n ∘ₗ f (n + 1)
  /-- Compatibility of `g` with transitions. -/
  g_comm : ∀ n, g n ∘ₗ B.transition n = C.transition n ∘ₗ g (n + 1)
  /-- Levelwise injectivity of `f`. -/
  hf : ∀ n, Function.Injective (f n)
  /-- Levelwise exactness at `B_n`. -/
  hfg : ∀ n, Function.Exact (f n) (g n)
  /-- Levelwise surjectivity of `g`. -/
  hg : ∀ n, Function.Surjective (g n)

namespace ShortExactDiscreteGModuleTower

variable {R : Type u} [Ring R] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C : DiscreteGModuleTower.{u, v, w} R G}
  (S : ShortExactDiscreteGModuleTower R G A B C)

/-- The induced `R`-linear map `lim A →ₗ[R] lim B`. -/
def limF : A.LimModule →ₗ[R] B.LimModule where
  toFun x := B.mkLim (fun n ↦ S.f n (A.limToPi x n)) fun n ↦ by
    have hcomm := LinearMap.congr_fun (S.f_comm n) (A.limToPi x (n + 1))
    simpa only [LinearMap.comp_apply, A.transition_limToPi_succ] using hcomm.symm
  map_add' _ _ := B.limModule_ext fun _ ↦ map_add _ _ _
  map_smul' _ _ := B.limModule_ext fun _ ↦ map_smul _ _ _

/-- The induced `R`-linear map `lim B →ₗ[R] lim C`. -/
def limG : B.LimModule →ₗ[R] C.LimModule where
  toFun x := C.mkLim (fun n ↦ S.g n (B.limToPi x n)) fun n ↦ by
    have hcomm := LinearMap.congr_fun (S.g_comm n) (B.limToPi x (n + 1))
    simpa only [LinearMap.comp_apply, B.transition_limToPi_succ] using hcomm.symm
  map_add' _ _ := C.limModule_ext fun _ ↦ map_add _ _ _
  map_smul' _ _ := C.limModule_ext fun _ ↦ map_smul _ _ _

/-- Continuity of `S.limF : A.LimModule → B.LimModule`. -/
@[fun_prop]
theorem continuous_limF : Continuous S.limF :=
  B.continuous_iff_coord.2 fun n ↦
    (continuous_of_discreteTopology (α := A.obj n)).comp (A.continuous_limProj n)

/-- Continuity of `S.limG : B.LimModule → C.LimModule`. -/
@[fun_prop]
theorem continuous_limG : Continuous S.limG :=
  C.continuous_iff_coord.2 fun n ↦
    (continuous_of_discreteTopology (α := B.obj n)).comp (B.continuous_limProj n)

/-- `G`-equivariance of `S.limF`. -/
theorem limF_smul (γ : G) (a : A.LimModule) : S.limF (γ • a) = γ • S.limF a :=
  B.limModule_ext fun n ↦ by
    rw [DiscreteGModuleTower.limToPi_smul]; exact S.f_smul n γ (A.limToPi a n)

/-- `G`-equivariance of `S.limG`. -/
theorem limG_smul (γ : G) (b : B.LimModule) : S.limG (γ • b) = γ • S.limG b :=
  C.limModule_ext fun n ↦ by
    rw [DiscreteGModuleTower.limToPi_smul]; exact S.g_smul n γ (B.limToPi b n)

/-- The composite `S.limG ∘ S.limF` vanishes on `A.LimModule`. -/
theorem limG_comp_limF : S.limG ∘ₗ S.limF = 0 :=
  LinearMap.ext fun a ↦ C.limModule_ext fun n ↦ (S.hfg n _).2 ⟨A.limToPi a n, rfl⟩

/-- Construct a constant `ShortExactDiscreteGModuleTower` from a single short exact sequence of
discrete `G`-modules. -/
def ofConst {M₁ M₂ M₃ : Type w} [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
    [DiscreteTopology M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁] [ContinuousSMul G M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction G M₂] [SMulCommClass G R M₂] [ContinuousSMul G M₂]
    [AddCommGroup M₃] [Module R M₃] [TopologicalSpace M₃] [DiscreteTopology M₃]
    [DistribMulAction G M₃] [SMulCommClass G R M₃] [ContinuousSMul G M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf_smul : ∀ (γ : G) (a : M₁), f (γ • a) = γ • f a)
    (hg_smul : ∀ (γ : G) (b : M₂), g (γ • b) = γ • g b)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ShortExactDiscreteGModuleTower R G
      (DiscreteGModuleTower.const R G M₁) (DiscreteGModuleTower.const R G M₂)
      (DiscreteGModuleTower.const R G M₃) where
  f _ := f; g _ := g; f_smul _ := hf_smul; g_smul _ := hg_smul
  f_comm _ := rfl; g_comm _ := rfl; hf _ := hf; hfg _ := hfg; hg _ := hg

section LongExact

variable [IsTopologicalGroup G]

/-- The induced short complex of continuous inhomogeneous cochain complexes
`0 → C^•_cont(G, lim A) → C^•_cont(G, lim B) → C^•_cont(G, lim C) → 0`. -/
@[expose]
def limCochainShortComplex : ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) where
  X₁ := contCochainComplex R G A.LimModule
  X₂ := contCochainComplex R G B.LimModule
  X₃ := contCochainComplex R G C.LimModule
  f := contCochainComplexCoeffMap R G S.limF S.continuous_limF S.limF_smul
  g := contCochainComplexCoeffMap R G S.limG S.continuous_limG S.limG_smul
  zero := by
    ext k : 1; apply ModuleCat.hom_ext
    have hF := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G)
      S.limF S.continuous_limF S.limF_smul k
    have hG := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G)
      S.limG S.continuous_limG S.limG_smul k
    refine LinearMap.ext fun (c : ContCochain G A.LimModule k) ↦ ContinuousMap.ext fun γ ↦ ?_
    have h1 : (show ContCochain G C.LimModule k from
        ((contCochainComplexCoeffMap R G S.limG S.continuous_limG S.limG_smul).f k).hom
          (((contCochainComplexCoeffMap R G S.limF S.continuous_limF S.limF_smul).f k).hom c)) γ =
        S.limG (S.limF (c γ)) := by
      have hG' := congrArg (fun φ : ContCochain G B.LimModule k →ₗ[R] ContCochain G C.LimModule k ↦
          φ (((contCochainComplexMap R (ContinuousMonoidHom.id G) S.limF
            S.continuous_limF S.limF_smul).f k).hom c) γ) hG
      have hF' := congrArg (fun φ : ContCochain G A.LimModule k →ₗ[R] ContCochain G B.LimModule k ↦
          φ c γ) hF
      exact hG'.trans <| (contCochainMap_apply _ _ _ _ _ _).trans <|
        congrArg S.limG (hF'.trans (contCochainMap_apply _ _ _ _ _ _))
    exact h1.trans (LinearMap.congr_fun S.limG_comp_limF (c γ))

private lemma cochainDegree_f_comm (k n : ℕ) :
    (show (A.cochainComplexTower.term k).obj (op n) →ₗ[R]
        (B.cochainComplexTower.term k).obj (op n) from
      contCochainMap (ContinuousMonoidHom.id G) (S.f n) continuous_of_discreteTopology k) ∘ₗ
        (A.cochainComplexTower.term k).transition n =
      (B.cochainComplexTower.term k).transition n ∘ₗ
        (show (A.cochainComplexTower.term k).obj (op (n + 1)) →ₗ[R]
            (B.cochainComplexTower.term k).obj (op (n + 1)) from
          contCochainMap (ContinuousMonoidHom.id G) (S.f (n + 1))
            continuous_of_discreteTopology k) := by
  refine LinearMap.ext fun (c : ContCochain G (A.obj (n + 1)) k) ↦ ContinuousMap.ext fun γ ↦ ?_
  let dA : ContCochain G (A.obj n) k := (A.cochainComplexTower.term k).transition n c
  change contCochainMap (ContinuousMonoidHom.id G) (S.f n) continuous_of_discreteTopology k dA γ =
    (show ContCochain G (B.obj n) k from (B.cochainComplexTower.term k).transition n
      (contCochainMap (ContinuousMonoidHom.id G) (S.f (n + 1))
        continuous_of_discreteTopology k c)) γ
  rw [contCochainMap_apply, B.cochainComplexTower_term_transition_apply, contCochainMap_apply]
  change S.f n (dA γ) = B.transition n (S.f (n + 1) (c γ))
  have hdA : dA γ = A.transition n (c γ) := A.cochainComplexTower_term_transition_apply k n c γ
  rw [hdA]
  exact LinearMap.congr_fun (S.f_comm n) (c γ)

private lemma cochainDegree_g_comm (k n : ℕ) :
    (show (B.cochainComplexTower.term k).obj (op n) →ₗ[R]
        (C.cochainComplexTower.term k).obj (op n) from
      contCochainMap (ContinuousMonoidHom.id G) (S.g n) continuous_of_discreteTopology k) ∘ₗ
        (B.cochainComplexTower.term k).transition n =
      (C.cochainComplexTower.term k).transition n ∘ₗ
        (show (B.cochainComplexTower.term k).obj (op (n + 1)) →ₗ[R]
            (C.cochainComplexTower.term k).obj (op (n + 1)) from
          contCochainMap (ContinuousMonoidHom.id G) (S.g (n + 1))
            continuous_of_discreteTopology k) := by
  refine LinearMap.ext fun (c : ContCochain G (B.obj (n + 1)) k) ↦ ContinuousMap.ext fun γ ↦ ?_
  let dB : ContCochain G (B.obj n) k := (B.cochainComplexTower.term k).transition n c
  change contCochainMap (ContinuousMonoidHom.id G) (S.g n) continuous_of_discreteTopology k dB γ =
    (show ContCochain G (C.obj n) k from (C.cochainComplexTower.term k).transition n
      (contCochainMap (ContinuousMonoidHom.id G) (S.g (n + 1))
        continuous_of_discreteTopology k c)) γ
  rw [contCochainMap_apply, C.cochainComplexTower_term_transition_apply, contCochainMap_apply]
  change S.g n (dB γ) = C.transition n (S.g (n + 1) (c γ))
  have hdB : dB γ = B.transition n (c γ) := B.cochainComplexTower_term_transition_apply k n c γ
  rw [hdB]
  exact LinearMap.congr_fun (S.g_comm n) (c γ)

private def cochainDegreeShortExactTower (k : ℕ) :
    ShortExactTower (A.cochainComplexTower.term k) (B.cochainComplexTower.term k)
      (C.cochainComplexTower.term k) where
  f := mkModuleTowerHom
    (fun n ↦ contCochainMap (ContinuousMonoidHom.id G) (S.f n) continuous_of_discreteTopology k)
    (S.cochainDegree_f_comm k)
  g := mkModuleTowerHom
    (fun n ↦ contCochainMap (ContinuousMonoidHom.id G) (S.g n) continuous_of_discreteTopology k)
    (S.cochainDegree_g_comm k)
  hf n c₁ c₂ h := by
    have hfn := mkModuleTowerHom_app_hom
      (F := A.cochainComplexTower.term k) (G := B.cochainComplexTower.term k)
      (fun m ↦ contCochainMap (ContinuousMonoidHom.id G) (S.f m) continuous_of_discreteTopology k)
      (S.cochainDegree_f_comm k) n
    let c₁' : ContCochain G (A.obj n) k := c₁
    let c₂' : ContCochain G (A.obj n) k := c₂
    have h' : contCochainMap (ContinuousMonoidHom.id G) (S.f n)
          continuous_of_discreteTopology k c₁' =
        contCochainMap (ContinuousMonoidHom.id G) (S.f n)
          continuous_of_discreteTopology k c₂' := by
      have h'' := h; rw [hfn] at h''; exact h''
    refine ContinuousMap.ext fun γ ↦ S.hf n ?_
    have hγ := congrArg (fun c : ContCochain G (B.obj n) k ↦ c γ) h'
    rw [contCochainMap_apply, contCochainMap_apply] at hγ
    exact hγ
  hfg n c := by
    have hfn := mkModuleTowerHom_app_hom
      (F := A.cochainComplexTower.term k) (G := B.cochainComplexTower.term k)
      (fun m ↦ contCochainMap (ContinuousMonoidHom.id G) (S.f m) continuous_of_discreteTopology k)
      (S.cochainDegree_f_comm k) n
    have hgn := mkModuleTowerHom_app_hom
      (F := B.cochainComplexTower.term k) (G := C.cochainComplexTower.term k)
      (fun m ↦ contCochainMap (ContinuousMonoidHom.id G) (S.g m) continuous_of_discreteTopology k)
      (S.cochainDegree_g_comm k) n
    let cB : ContCochain G (B.obj n) k := c
    change ((mkModuleTowerHom (F := B.cochainComplexTower.term k)
        (G := C.cochainComplexTower.term k) _ _).app (op n)).hom cB = 0 ↔
      cB ∈ Set.range ((mkModuleTowerHom (F := A.cochainComplexTower.term k)
        (G := B.cochainComplexTower.term k) _ _).app (op n)).hom
    rw [hgn, hfn]
    constructor
    · intro hc
      have hmem : ∀ γ, cB γ ∈ Set.range (S.f n) := fun γ ↦ by
        refine (S.hfg n (cB γ)).1 ?_
        have hγ : contCochainMap (ContinuousMonoidHom.id G) (S.g n)
            continuous_of_discreteTopology k cB γ = 0 :=
          congrArg (fun d : ContCochain G (C.obj n) k ↦ d γ) hc
        rw [contCochainMap_apply] at hγ
        exact hγ
      let a : ContCochain G (A.obj n) k :=
        ⟨fun γ ↦ Classical.choose (hmem γ), by
          classical
          let τ : B.obj n → A.obj n := fun b ↦
            if hb : b ∈ Set.range (S.f n) then Classical.choose hb else 0
          have hτ : (fun γ ↦ Classical.choose (hmem γ)) = τ ∘ cB := by
            funext γ; dsimp only [Function.comp_apply, τ]
            split_ifs with h
            · rfl
            · exact absurd (hmem γ) h
          rw [hτ]
          exact (continuous_of_discreteTopology (α := B.obj n)).comp cB.continuous⟩
      refine ⟨a, ContinuousMap.ext fun γ ↦ ?_⟩
      change contCochainMap (ContinuousMonoidHom.id G) (S.f n)
          continuous_of_discreteTopology k a γ = cB γ
      rw [contCochainMap_apply]
      exact Classical.choose_spec (hmem γ)
    · rintro ⟨a, ha⟩
      let aA : ContCochain G (A.obj n) k := a
      have ha' : contCochainMap (ContinuousMonoidHom.id G) (S.f n)
          continuous_of_discreteTopology k aA = cB := ha
      refine ContinuousMap.ext fun γ ↦ ?_
      change contCochainMap (ContinuousMonoidHom.id G) (S.g n)
          continuous_of_discreteTopology k cB γ = 0
      rw [contCochainMap_apply, ← ha', contCochainMap_apply]
      exact (S.hfg n _).2 ⟨aA γ, rfl⟩
  hg n c := by
    have hgn := mkModuleTowerHom_app_hom
      (F := B.cochainComplexTower.term k) (G := C.cochainComplexTower.term k)
      (fun m ↦ contCochainMap (ContinuousMonoidHom.id G) (S.g m) continuous_of_discreteTopology k)
      (S.cochainDegree_g_comm k) n
    let cC : ContCochain G (C.obj n) k := c
    change ∃ b, ((mkModuleTowerHom (F := B.cochainComplexTower.term k)
      (G := C.cochainComplexTower.term k) _ _).app (op n)).hom b = cC
    rw [hgn]
    let σ : C.obj n → B.obj n := fun y ↦ Classical.choose (S.hg n y)
    have hcont : Continuous (σ ∘ cC) :=
      (continuous_of_discreteTopology (α := C.obj n)).comp cC.continuous
    let bB : ContCochain G (B.obj n) k := ⟨fun γ ↦ σ (cC γ), hcont⟩
    refine ⟨bB, ContinuousMap.ext fun γ ↦ ?_⟩
    change contCochainMap (ContinuousMonoidHom.id G) (S.g n)
        continuous_of_discreteTopology k bB γ = cC γ
    rw [contCochainMap_apply]
    exact Classical.choose_spec (S.hg n (cC γ))

/-- If `A` is Mittag-Leffler, then the sequence of continuous cochain complexes
`0 → C^•_cont(G, lim A) → C^•_cont(G, lim B) → C^•_cont(G, lim C) → 0` is short exact. -/
theorem limCochainShortComplex_shortExact (hA : A.toModuleTower.IsMittagLeffler) :
    S.limCochainShortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦ ?_
  have hMLk := A.isMittagLeffler_cochainComplexTower_term hA k
  obtain ⟨hinj, hex, hsurj⟩ :=
    (S.cochainDegreeShortExactTower k).limShortExact_of_isMittagLeffler hMLk
  have hf_comm : ∀ c : ContCochain G A.LimModule k,
      B.contCochainLimEquiv k ((S.limCochainShortComplex.f.f k).hom c) =
        ModuleTower.limMap (S.cochainDegreeShortExactTower k).f (A.contCochainLimEquiv k c) :=
    fun c ↦ Subtype.ext <| funext fun n ↦ ContinuousMap.ext fun γ ↦ by
      rw [ModuleTower.coe_limMap_apply, ModuleTower.productMap_apply]
      rw [show ((S.cochainDegreeShortExactTower k).f.app (op n)).hom =
        contCochainMap (ContinuousMonoidHom.id G) (S.f n) continuous_of_discreteTopology k from
        mkModuleTowerHom_app_hom _ _ n]
      have hf := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) S.limF S.continuous_limF
        S.limF_smul k
      have h1 := congrArg (fun φ : ContCochain G A.LimModule k →ₗ[R] ContCochain G B.LimModule k ↦
          B.limProj n (φ c γ)) hf
      exact (contCochainMap_apply _ _ _ _ _ _).trans <| h1.trans <|
        (congrArg (B.limProj n) (contCochainMap_apply _ _ _ _ _ _)).trans <|
          (congrArg (S.f n) (contCochainMap_apply (ContinuousMonoidHom.id G) (A.limProj n)
            (A.continuous_limProj n) k c γ).symm).trans <|
              (contCochainMap_apply (ContinuousMonoidHom.id G) (S.f n)
                continuous_of_discreteTopology k _ γ).symm
  have hg_comm : ∀ c : ContCochain G B.LimModule k,
      C.contCochainLimEquiv k ((S.limCochainShortComplex.g.f k).hom c) =
        ModuleTower.limMap (S.cochainDegreeShortExactTower k).g (B.contCochainLimEquiv k c) :=
    fun c ↦ Subtype.ext <| funext fun n ↦ ContinuousMap.ext fun γ ↦ by
      rw [ModuleTower.coe_limMap_apply, ModuleTower.productMap_apply]
      rw [show ((S.cochainDegreeShortExactTower k).g.app (op n)).hom =
        contCochainMap (ContinuousMonoidHom.id G) (S.g n) continuous_of_discreteTopology k from
        mkModuleTowerHom_app_hom _ _ n]
      have hg := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) S.limG S.continuous_limG
        S.limG_smul k
      have h1 := congrArg (fun φ : ContCochain G B.LimModule k →ₗ[R] ContCochain G C.LimModule k ↦
          C.limProj n (φ c γ)) hg
      exact (contCochainMap_apply _ _ _ _ _ _).trans <| h1.trans <|
        (congrArg (C.limProj n) (contCochainMap_apply _ _ _ _ _ _)).trans <|
          (congrArg (S.g n) (contCochainMap_apply (ContinuousMonoidHom.id G) (B.limProj n)
            (B.continuous_limProj n) k c γ).symm).trans <|
              (contCochainMap_apply (ContinuousMonoidHom.id G) (S.g n)
                continuous_of_discreteTopology k _ γ).symm
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro b
    let b' : ContCochain G B.LimModule k := b
    let gb : ContCochain G C.LimModule k := (S.limCochainShortComplex.g.f k).hom b'
    change gb = 0 ↔ b' ∈ Set.range (S.limCochainShortComplex.f.f k).hom
    have hzero : gb = 0 ↔ C.contCochainLimEquiv k gb = 0 :=
      (C.contCochainLimEquiv k).map_eq_zero_iff.symm
    rw [hzero, show C.contCochainLimEquiv k gb =
      ModuleTower.limMap (S.cochainDegreeShortExactTower k).g (B.contCochainLimEquiv k b') from
      hg_comm b', hex]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨(A.contCochainLimEquiv k).symm a, (B.contCochainLimEquiv k).injective
      (by rw [hf_comm, LinearEquiv.apply_symm_apply, ha])⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ ⟨A.contCochainLimEquiv k a, (hf_comm a).symm⟩⟩
  · intro a₁ a₂ h
    let a₁' : ContCochain G A.LimModule k := a₁
    let a₂' : ContCochain G A.LimModule k := a₂
    have h' : (S.limCochainShortComplex.f.f k).hom a₁' =
        (S.limCochainShortComplex.f.f k).hom a₂' := h
    exact (A.contCochainLimEquiv k).injective (hinj (by rw [← hf_comm a₁', ← hf_comm a₂', h']))
  · intro c
    let c' : ContCochain G C.LimModule k := c
    obtain ⟨b, hb⟩ := hsurj (C.contCochainLimEquiv k c')
    refine ⟨(B.contCochainLimEquiv k).symm b, ?_⟩
    change (S.limCochainShortComplex.g.f k).hom ((B.contCochainLimEquiv k).symm b) = c'
    exact (C.contCochainLimEquiv k).injective (by rw [hg_comm, LinearEquiv.apply_symm_apply, hb])

/-- Connecting homomorphism `H^k_cont(G, lim C) →ₗ[R] H^{k+1}_cont(G, lim A)`. -/
def connectingCohomology (hA : A.toModuleTower.IsMittagLeffler) (k : ℕ) :
    contCohomology R G C.LimModule k →ₗ[R] contCohomology R G A.LimModule (k + 1) :=
  ((S.limCochainShortComplex_shortExact hA).δ k (k + 1) rfl).hom

/-- Exactness at `H^{k+1}_cont(G, lim A)` in the long exact cohomology sequence. -/
theorem longExact_at_A (hA : A.toModuleTower.IsMittagLeffler) (k : ℕ) :
    Function.Exact (S.connectingCohomology hA k)
      (contCohomologyCoeffMap R G S.limF S.continuous_limF S.limF_smul (k + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((S.limCochainShortComplex_shortExact hA).homology_exact₁ k (k + 1) rfl)

/-- Exactness at `H^k_cont(G, lim B)` in the long exact cohomology sequence. -/
theorem longExact_at_B (hA : A.toModuleTower.IsMittagLeffler) (k : ℕ) :
    Function.Exact
      (contCohomologyCoeffMap R G S.limF S.continuous_limF S.limF_smul k).hom
      (contCohomologyCoeffMap R G S.limG S.continuous_limG S.limG_smul k).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((S.limCochainShortComplex_shortExact hA).homology_exact₂ k)

/-- Exactness at `H^k_cont(G, lim C)` in the long exact cohomology sequence. -/
theorem longExact_at_C (hA : A.toModuleTower.IsMittagLeffler) (k : ℕ) :
    Function.Exact
      (contCohomologyCoeffMap R G S.limG S.continuous_limG S.limG_smul k).hom
      (S.connectingCohomology hA k) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((S.limCochainShortComplex_shortExact hA).homology_exact₃ k (k + 1) rfl)

/-- Injectivity of `H⁰_cont(G, lim A) → H⁰_cont(G, lim B)` in degree `0`. -/
theorem longExact_zero_injective :
    Function.Injective
      (contCohomologyCoeffMap R G S.limF S.continuous_limF S.limF_smul 0).hom := by
  have hmono_f0 : Mono (S.limCochainShortComplex.f.f 0) :=
    (ModuleCat.mono_iff_injective _).2 fun c₁ c₂ h ↦ ContinuousMap.ext fun γ ↦
      A.limModule_ext fun n ↦ S.hf n <| by
        have hγ := congrArg (fun c : ContCochain G B.LimModule 0 ↦ B.limToPi (c γ) n) h
        have hf0 := contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G)
          S.limF S.continuous_limF S.limF_smul 0
        have h1 := (congrArg (fun φ : ContCochain G A.LimModule 0 →ₗ[R]
            ContCochain G B.LimModule 0 ↦ B.limToPi (φ c₁ γ) n) hf0).trans <|
          congrArg (fun x ↦ B.limToPi x n) (contCochainMap_apply _ _ _ _ _ _)
        have h2 := (congrArg (fun φ : ContCochain G A.LimModule 0 →ₗ[R]
            ContCochain G B.LimModule 0 ↦ B.limToPi (φ c₂ γ) n) hf0).trans <|
          congrArg (fun x ↦ B.limToPi x n) (contCochainMap_apply _ _ _ _ _ _)
        exact h1.symm.trans (hγ.trans h2)
  have hmono : Mono (HomologicalComplex.homologyMap S.limCochainShortComplex.f 0) := by
    have h0 : ∀ i, ¬(ComplexShape.up ℕ).Rel i 0 := fun i hi ↦ Nat.succ_ne_zero i hi
    have : Mono (HomologicalComplex.cyclesMap S.limCochainShortComplex.f 0) :=
      mono_of_mono_fac (HomologicalComplex.cyclesMap_i S.limCochainShortComplex.f 0)
    have : IsIso (S.limCochainShortComplex.X₁.homologyπ 0) :=
      ShortComplex.isIso_homologyπ _ (S.limCochainShortComplex.X₁.shape _ _ (h0 _))
    have : IsIso (S.limCochainShortComplex.X₂.homologyπ 0) :=
      ShortComplex.isIso_homologyπ _ (S.limCochainShortComplex.X₂.shape _ _ (h0 _))
    have heq : HomologicalComplex.homologyMap S.limCochainShortComplex.f 0 =
        inv (S.limCochainShortComplex.X₁.homologyπ 0) ≫
          HomologicalComplex.cyclesMap S.limCochainShortComplex.f 0 ≫
          S.limCochainShortComplex.X₂.homologyπ 0 := by
      rw [IsIso.eq_inv_comp]
      exact HomologicalComplex.homologyπ_naturality S.limCochainShortComplex.f 0
    rw [heq]; infer_instance
  exact (ModuleCat.mono_iff_injective _).1 hmono

end LongExact

end ShortExactDiscreteGModuleTower

end PaperLib.NumberTheory.JannsenCohomology
