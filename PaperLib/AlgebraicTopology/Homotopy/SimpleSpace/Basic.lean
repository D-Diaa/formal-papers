module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# `n`-Simple Topological Spaces, Permanence, and Path-Independent Basepoint Transport

On a topological space `X`, transporting a generalized loop along a path `γ : Path x₀ x₁` defines a
basepoint-change bijection `TauCeti.homotopyGroupTransport γ : HomotopyGroup N X x₀ →
HomotopyGroup N X x₁` (a group isomorphism `TauCeti.homotopyGroupMulEquivOfPath γ` when `N` is
nonempty) that in general depends on the homotopy class of `γ`. At a single basepoint `x₀`, loops
give the monodromy action of `FundamentalGroup X x₀` on `HomotopyGroup N X x₀`.

This module develops the core theory of `N`-simple, `n`-simple, and homotopy-simple (abelian)
topological spaces on Mathlib and `TauCeti` homotopy-group carriers:

1. **Simplicity predicates (`TopologicalSpace.IsSimpleAt`, `TopologicalSpace.IsNSimpleAt`,
   `TopologicalSpace.IsNSimple`, `TopologicalSpace.IsHomotopySimple`)**: triviality of the
   monodromy action at a basepoint or globally across all basepoints and dimensions, with
   automorphism-homomorphism (`TauCeti.fundamentalGroupMulAut`) and cube-reindexing
   (`HomotopyGroup.congrEquiv`) characterizations;
2. **Low-dimensional characterizations, path-component invariance, and permanence**: universal
   `0`-simplicity, `1`-simplicity as commutativity of `FundamentalGroup X x₀`, homotopy-simplicity
   of simply connected spaces, invariance along `Joined` paths, and closure under binary products,
   indexed products, continuous retracts, homeomorphisms, homotopy equivalences, and weak homotopy
   equivalences (`ContinuousMap.IsWeakHomotopyEquivalence`);
3. **Path-independence of basepoint transport**: `IsNSimple n X` holds if and only if
   `TauCeti.homotopyGroupTransport γ₁ = TauCeti.homotopyGroupTransport γ₂` for all endpoints
   `x₀, x₁ : X` and paths `γ₁, γ₂ : Path x₀ x₁`, yielding the canonical path-independent group
   isomorphism `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv : π_ n X x₀ ≃* π_ n X x₁` on
   path-connected `n`-simple spaces (`n ≥ 1`) with reflexivity, symmetry, and cocycle transitivity.

## Main declarations

- `TopologicalSpace.IsSimpleAt`, `TopologicalSpace.IsNSimpleAt`, `TopologicalSpace.IsNSimple`,
  `TopologicalSpace.IsHomotopySimple`: local and global simplicity predicates on topological spaces.
- `TopologicalSpace.isNSimple_zero`, `TopologicalSpace.isNSimpleAt_one_iff_mul_comm`,
  `TopologicalSpace.commGroupFundamentalGroupOfIsNSimpleAtOne`,
  `TopologicalSpace.isHomotopySimple_of_simplyConnectedSpace`: low-dimensional and simply connected
  characterizations.
- `Joined.isSimpleAt_iff`, `Joined.isNSimpleAt_iff`, `TopologicalSpace.isNSimple_iff_isNSimpleAt`,
  `TopologicalSpace.IsNSimple.prod`, `TopologicalSpace.IsNSimple.pi`,
  `TopologicalSpace.IsNSimple.of_retract`, `Homeomorph.isNSimple_iff`,
  `ContinuousMap.HomotopyEquiv.isNSimple_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isNSimple_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isHomotopySimple_iff`: path-component invariance and
  categorical permanence.
- `TopologicalSpace.isNSimple_iff_forall_path_homotopyGroupTransport_eq`,
  `TopologicalSpace.IsNSimple.existsUnique_homotopyGroupMulEquiv`,
  `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv`,
  `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv_eq_of_path`,
  `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv_refl`,
  `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv_symm`,
  `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv_trans`: path-independence of basepoint
  transport and canonical isomorphism `π_ n X x₀ ≃* π_ n X x₁`.
-/

@[expose] public section

open scoped Topology Topology.Homotopy ContinuousMap

/-! ### Reindexing Equivariance Helpers -/

section ReindexHelpers

variable {M N X : Type*} [TopologicalSpace X] {x y : X}

private noncomputable def genLoopCongrHomotopyAlong (e : M ≃ N) {γ : Path x y}
    {f : Ω^ M X x} {g : Ω^ M X y} (h : TauCeti.GenLoop.HomotopyAlong γ f g) :
    TauCeti.GenLoop.HomotopyAlong γ (GenLoop.congr x e f) (GenLoop.congr y e g) where
  toContinuousMap := ⟨fun tz ↦ h (tz.1, fun m ↦ tz.2 (e m)),
    h.toHomotopy.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun m ↦ (continuous_apply (e m)).comp continuous_snd))⟩
  map_zero_left z := h.map_zero_left fun m ↦ z (e m)
  map_one_left z := h.map_one_left fun m ↦ z (e m)
  map_boundary t z hz := by
    obtain ⟨n, hn⟩ := hz
    exact h.map_boundary t (fun m ↦ z (e m)) ⟨e.symm n, by simpa using hn⟩

private theorem congrEquiv_homotopyGroupTransport [Fintype M] [Fintype N]
    (e : M ≃ N) (γ : Path x y) (a : HomotopyGroup M X x) :
    HomotopyGroup.congrEquiv e (TauCeti.homotopyGroupTransport γ a) =
      TauCeti.homotopyGroupTransport γ (HomotopyGroup.congrEquiv e a) := by
  induction a using Quotient.inductionOn with
  | h f =>
    rw [TauCeti.homotopyGroupTransport_mk, HomotopyGroup.congrEquiv_mk,
      HomotopyGroup.congrEquiv_mk, TauCeti.homotopyGroupTransport_mk]
    exact Quotient.sound
      (genLoopCongrHomotopyAlong e (TauCeti.GenLoop.collarHomotopyAlong γ f)).homotopic_transport

private theorem exists_loop_smul_eq_transport (N : Type*) [Fintype N] (γ : FundamentalGroup X x) :
    ∃ p : Path x x, ∀ a : HomotopyGroup N X x,
      γ • a = TauCeti.homotopyGroupTransport p a := by
  obtain ⟨q⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact ⟨p, fun a ↦ TauCeti.fundamentalGroup_smul_mk p a⟩

private theorem congrEquiv_smul [Fintype M] [Fintype N]
    (e : M ≃ N) (γ : FundamentalGroup X x) (a : HomotopyGroup M X x) :
    HomotopyGroup.congrEquiv e (γ • a) = γ • HomotopyGroup.congrEquiv e a := by
  obtain ⟨q⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hpM : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p) : FundamentalGroup X x) • a =
      TauCeti.homotopyGroupTransport p a :=
    TauCeti.fundamentalGroup_smul_mk p a
  have hpN : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p) : FundamentalGroup X x) •
      HomotopyGroup.congrEquiv e a =
      TauCeti.homotopyGroupTransport p (HomotopyGroup.congrEquiv e a) :=
    TauCeti.fundamentalGroup_smul_mk p (HomotopyGroup.congrEquiv e a)
  rw [hpM, hpN, congrEquiv_homotopyGroupTransport]

end ReindexHelpers

/-! ### Simplicity Predicates and Core API -/

namespace TopologicalSpace

/-- A topological space `X` is `N`-simple at a basepoint `x₀ : X` if the monodromy action of
`FundamentalGroup X x₀` on `HomotopyGroup N X x₀` is trivial. -/
def IsSimpleAt (N : Type*) [Fintype N] (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  ∀ (γ : FundamentalGroup X x₀) (a : HomotopyGroup N X x₀), γ • a = a

/-- A topological space `X` is `n`-simple at a basepoint `x₀ : X` if it is `(Fin n)`-simple at
`x₀`, i.e., `FundamentalGroup X x₀` acts trivially on `π_ n X x₀`. -/
def IsNSimpleAt (n : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  IsSimpleAt (Fin n) X x₀

/-- A topological space `X` is `n`-simple if it is `n`-simple at every basepoint `x₀ : X`. -/
def IsNSimple (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x₀ : X, IsNSimpleAt n X x₀

/-- A topological space `X` is homotopy-simple (or abelian) if it is `n`-simple for every
dimension `n : ℕ`. -/
def IsHomotopySimple (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, IsNSimple n X

section Defs

variable {M N X : Type*} [TopologicalSpace X]

/-- Explicit definitional unfolding of `TopologicalSpace.IsSimpleAt`. -/
theorem isSimpleAt_def [Fintype N] (x₀ : X) :
    IsSimpleAt N X x₀ = ∀ (γ : FundamentalGroup X x₀) (a : HomotopyGroup N X x₀), γ • a = a :=
  rfl

/-- Pointwise characterization of `TopologicalSpace.IsSimpleAt`. -/
@[grind =]
theorem isSimpleAt_iff [Fintype N] {x₀ : X} :
    IsSimpleAt N X x₀ ↔ ∀ (γ : FundamentalGroup X x₀) (a : HomotopyGroup N X x₀), γ • a = a :=
  Iff.rfl

/-- In positive dimensions (`[Nonempty N]`), `X` is `N`-simple at `x₀` if and only if the
monodromy representation `TauCeti.fundamentalGroupMulAut N x₀` into `MulAut` is trivial. -/
theorem isSimpleAt_iff_fundamentalGroupMulAut_eq_one [Fintype N] [Nonempty N] [DecidableEq N]
    {x₀ : X} :
    IsSimpleAt N X x₀ ↔ TauCeti.fundamentalGroupMulAut N x₀ = 1 := by
  rw [isSimpleAt_iff, MonoidHom.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [MulEquiv.ext_iff]
  exact forall_congr' fun a ↦ by simp

/-- Reindexing the cube directions along an equivalence `e : M ≃ N` preserves `IsSimpleAt`. -/
theorem isSimpleAt_congr_iff [Fintype M] [Fintype N] (e : M ≃ N) {x₀ : X} :
    IsSimpleAt M X x₀ ↔ IsSimpleAt N X x₀ := by
  refine ⟨fun h γ b ↦ ?_, fun h γ a ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (HomotopyGroup.congrEquiv e).surjective b
    rw [← congrEquiv_smul, h γ a]
  · apply (HomotopyGroup.congrEquiv e).injective
    rw [congrEquiv_smul, h γ (HomotopyGroup.congrEquiv e a)]

/-- Explicit definitional unfolding of `TopologicalSpace.IsNSimpleAt`. -/
theorem isNSimpleAt_def (n : ℕ) (x₀ : X) :
    IsNSimpleAt n X x₀ = IsSimpleAt (Fin n) X x₀ :=
  rfl

/-- Pointwise characterization of `TopologicalSpace.IsNSimpleAt`. -/
@[grind =]
theorem isNSimpleAt_iff {n : ℕ} {x₀ : X} :
    IsNSimpleAt n X x₀ ↔ ∀ (γ : FundamentalGroup X x₀) (a : π_ n X x₀), γ • a = a :=
  Iff.rfl

/-- For `n ≥ 1`, `X` is `n`-simple at `x₀` if and only if the monodromy homomorphism
`TauCeti.fundamentalGroupMulAut (Fin n) x₀` is trivial. -/
theorem isNSimpleAt_iff_fundamentalGroupMulAut_eq_one {n : ℕ} [NeZero n] {x₀ : X} :
    IsNSimpleAt n X x₀ ↔ TauCeti.fundamentalGroupMulAut (Fin n) x₀ = 1 :=
  isSimpleAt_iff_fundamentalGroupMulAut_eq_one

/-- For any finite index type `N` of cardinality `n`, `N`-simplicity at `x₀` coincides with
`n`-simplicity at `x₀`. -/
theorem isSimpleAt_iff_isNSimpleAt [Fintype N] {x₀ : X} :
    IsSimpleAt N X x₀ ↔ IsNSimpleAt (Fintype.card N) X x₀ :=
  isSimpleAt_congr_iff (Fintype.equivFin N)

/-- Explicit definitional unfolding of `TopologicalSpace.IsNSimple`. -/
theorem isNSimple_def (n : ℕ) :
    IsNSimple n X = ∀ x₀ : X, IsNSimpleAt n X x₀ :=
  rfl

/-- Pointwise characterization of `TopologicalSpace.IsNSimple`. -/
@[grind =]
theorem isNSimple_iff {n : ℕ} :
    IsNSimple n X ↔ ∀ (x₀ : X) (γ : FundamentalGroup X x₀) (a : π_ n X x₀), γ • a = a :=
  Iff.rfl

/-- Applying `IsNSimple` at a specific basepoint `x₀ : X` yields `IsNSimpleAt n X x₀`. -/
theorem IsNSimple.isNSimpleAt {n : ℕ} (h : IsNSimple n X) (x₀ : X) :
    IsNSimpleAt n X x₀ :=
  h x₀

/-- A `IsNSimple` space in dimension `Fintype.card N` is `N`-simple at every basepoint. -/
theorem IsNSimple.isSimpleAt [Fintype N] (h : IsNSimple (Fintype.card N) X) (x₀ : X) :
    IsSimpleAt N X x₀ :=
  isSimpleAt_iff_isNSimpleAt.2 (h x₀)

/-- Explicit definitional unfolding of `TopologicalSpace.IsHomotopySimple`. -/
theorem isHomotopySimple_def :
    IsHomotopySimple X = ∀ n : ℕ, IsNSimple n X :=
  rfl

/-- Dimensionwise characterization of `TopologicalSpace.IsHomotopySimple`. -/
@[grind =]
theorem isHomotopySimple_iff :
    IsHomotopySimple X ↔ ∀ n : ℕ, IsNSimple n X :=
  Iff.rfl

/-- A homotopy-simple space is `n`-simple in every dimension `n : ℕ`. -/
theorem IsHomotopySimple.isNSimple (h : IsHomotopySimple X) (n : ℕ) :
    IsNSimple n X :=
  h n

/-- A homotopy-simple space is `N`-simple at every basepoint `x₀ : X` for every finite index type
`N`. -/
theorem IsHomotopySimple.isSimpleAt [Fintype N] (h : IsHomotopySimple X) (x₀ : X) :
    IsSimpleAt N X x₀ :=
  (h (Fintype.card N)).isSimpleAt x₀

end Defs

/-! ### Dimension Zero, Dimension One, and Subsingleton Criteria -/

section LowDimensions

variable {N X : Type*} [TopologicalSpace X]

/-- For an empty index type `N`, every space `X` is `N`-simple at every basepoint `x₀ : X` because
transporting a `0`-dimensional generalized loop along a loop preserves its path component. -/
theorem isSimpleAt_of_isEmpty [Fintype N] [IsEmpty N] (x₀ : X) :
    IsSimpleAt N X x₀ := by
  intro γ a
  obtain ⟨p, hp⟩ := exists_loop_smul_eq_transport N γ
  rw [hp]
  induction a using Quotient.inductionOn with
  | h f =>
    rw [TauCeti.homotopyGroupTransport_mk]
    let H := TauCeti.GenLoop.collarHomotopyAlong p f
    apply (homotopyGroupEquivZerothHomotopyOfIsEmpty N x₀).injective
    rw [homotopyGroupEquivZerothHomotopyOfIsEmpty_mk,
      homotopyGroupEquivZerothHomotopyOfIsEmpty_mk]
    let c : Path (f 0) (TauCeti.GenLoop.transport p f 0) :=
      { toFun := fun t ↦ H (t, 0)
        continuous_toFun := H.toHomotopy.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero_left 0
        target' := H.map_one_left 0 }
    exact Quotient.sound ⟨c.symm⟩

/-- Every topological space `X` is `0`-simple at every basepoint `x₀ : X`. -/
@[simp]
theorem isNSimpleAt_zero (x₀ : X) : IsNSimpleAt 0 X x₀ :=
  isSimpleAt_of_isEmpty x₀

variable (X) in
/-- Every topological space `X` is `0`-simple. -/
@[simp]
theorem isNSimple_zero : IsNSimple 0 X :=
  fun x₀ ↦ isNSimpleAt_zero x₀

/-- A topological space `X` is `1`-simple at `x₀ : X` if and only if its fundamental group
`FundamentalGroup X x₀` is commutative. -/
theorem isNSimpleAt_one_iff_mul_comm {x₀ : X} :
    IsNSimpleAt 1 X x₀ ↔ ∀ g h : FundamentalGroup X x₀, g * h = h * g := by
  rw [isNSimpleAt_iff]
  constructor
  · intro hsimple g h
    let a : π_ 1 X x₀ := HomotopyGroup.pi1MulEquivFundamentalGroup.symm h
    have hact := congrArg HomotopyGroup.pi1MulEquivFundamentalGroup (hsimple g a)
    rw [TauCeti.pi1MulEquivFundamentalGroup_smul, MulEquiv.apply_symm_apply,
      MulAut.conj_apply] at hact
    exact mul_inv_eq_iff_eq_mul.1 hact
  · intro hcomm γ a
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    rw [TauCeti.pi1MulEquivFundamentalGroup_smul, MulAut.conj_apply,
      hcomm γ (HomotopyGroup.pi1MulEquivFundamentalGroup a), mul_inv_cancel_right]

/-- Commutative group structure on `FundamentalGroup X x₀` when `X` is `1`-simple at `x₀`. -/
@[instance_reducible]
noncomputable def commGroupFundamentalGroupOfIsNSimpleAtOne {x₀ : X} (h : IsNSimpleAt 1 X x₀) :
    CommGroup (FundamentalGroup X x₀) :=
  { (inferInstance : Group (FundamentalGroup X x₀)) with
    mul_comm := isNSimpleAt_one_iff_mul_comm.1 h }

/-- If `FundamentalGroup X x₀` is a subsingleton, then `X` is `N`-simple at `x₀` for every finite
index type `N`. -/
theorem isSimpleAt_of_subsingleton_fundamentalGroup [Fintype N] {x₀ : X}
    [Subsingleton (FundamentalGroup X x₀)] : IsSimpleAt N X x₀ :=
  fun γ a ↦ TauCeti.fundamentalGroup_smul_eq_self γ a

/-- If `HomotopyGroup N X x₀` is a subsingleton, then `X` is `N`-simple at `x₀`. -/
theorem isSimpleAt_of_subsingleton_homotopyGroup [Fintype N] {x₀ : X}
    [Subsingleton (HomotopyGroup N X x₀)] : IsSimpleAt N X x₀ :=
  fun _ _ ↦ Subsingleton.elim _ _

/-- If `π_ n X x₀` is a subsingleton, then `X` is `n`-simple at `x₀`. -/
theorem isNSimpleAt_of_subsingleton_homotopyGroup {n : ℕ} {x₀ : X}
    [Subsingleton (π_ n X x₀)] : IsNSimpleAt n X x₀ :=
  isSimpleAt_of_subsingleton_homotopyGroup

/-- Every simply connected space is homotopy-simple. -/
theorem isHomotopySimple_of_simplyConnectedSpace [SimplyConnectedSpace X] :
    IsHomotopySimple X :=
  fun _ _ ↦ isSimpleAt_of_subsingleton_fundamentalGroup

/-- Every subsingleton space is homotopy-simple. -/
theorem isHomotopySimple_of_subsingleton [Subsingleton X] :
    IsHomotopySimple X :=
  fun _ _ ↦ isNSimpleAt_of_subsingleton_homotopyGroup

end LowDimensions

end TopologicalSpace

/-! ### Path-Component Invariance and Permanence -/

section PathInvariance

variable {N X : Type*} [TopologicalSpace X]

private theorem smul_eq_of_path [Fintype N] {x₀ x₁ : X} (p : Path x₀ x₁)
    (γ : FundamentalGroup X x₁) (a : HomotopyGroup N X x₀) :
    TauCeti.homotopyGroupTransport p (((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm γ) •
      a) = γ • TauCeti.homotopyGroupTransport p a := by
  obtain ⟨q⟩ := γ
  obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hsymm : (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
      (CategoryTheory.End.of (Path.Homotopic.Quotient.mk ℓ)) =
      FundamentalGroup.fromPath (.mk (p.trans (ℓ.trans p.symm))) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  have hℓ : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk ℓ) : FundamentalGroup X x₁) •
      TauCeti.homotopyGroupTransport p a =
      TauCeti.homotopyGroupTransport ℓ (TauCeti.homotopyGroupTransport p a) :=
    TauCeti.fundamentalGroup_smul_mk ℓ (TauCeti.homotopyGroupTransport p a)
  rw [hsymm, hℓ, TauCeti.fundamentalGroup_smul_mk, TauCeti.homotopyGroupTransport_trans,
    TauCeti.homotopyGroupTransport_trans, Function.comp_apply, Function.comp_apply]
  have hcancel : TauCeti.homotopyGroupTransport p
      (TauCeti.homotopyGroupTransport p.symm
        (TauCeti.homotopyGroupTransport ℓ (TauCeti.homotopyGroupTransport p a))) =
      TauCeti.homotopyGroupTransport ℓ (TauCeti.homotopyGroupTransport p a) := by
    have := congrFun (TauCeti.homotopyGroupTransport_trans (N := N) p.symm p)
      (TauCeti.homotopyGroupTransport ℓ (TauCeti.homotopyGroupTransport p a))
    rw [TauCeti.homotopyGroupTransport_congr (Path.Homotopic.symm_trans p),
      TauCeti.homotopyGroupTransport_refl, id_eq] at this
    exact this.symm
  exact hcancel

/-- If `x₀` and `x₁` are joined by a path in `X`, then `X` is `N`-simple at `x₀` if and only if
`X` is `N`-simple at `x₁`. -/
theorem Joined.isSimpleAt_iff [Fintype N] {x₀ x₁ : X} (h : Joined x₀ x₁) :
    TopologicalSpace.IsSimpleAt N X x₀ ↔ TopologicalSpace.IsSimpleAt N X x₁ := by
  obtain ⟨p⟩ := h
  have forward : ∀ {u v : X} (q : Path u v),
      TopologicalSpace.IsSimpleAt N X u → TopologicalSpace.IsSimpleAt N X v := by
    intro u v q hu γ b
    obtain ⟨a, rfl⟩ := (TauCeti.homotopyGroupEquivOfPath q).surjective b
    rw [TauCeti.homotopyGroupEquivOfPath_apply, ← smul_eq_of_path q γ a, hu _ a]
  exact ⟨forward p, forward p.symm⟩

/-- If `x₀` and `x₁` are joined by a path in `X`, then `X` is `n`-simple at `x₀` if and only if
`X` is `n`-simple at `x₁`. -/
theorem Joined.isNSimpleAt_iff {n : ℕ} {x₀ x₁ : X} (h : Joined x₀ x₁) :
    TopologicalSpace.IsNSimpleAt n X x₀ ↔ TopologicalSpace.IsNSimpleAt n X x₁ :=
  h.isSimpleAt_iff

/-- On a path-connected space `X`, global `n`-simplicity is equivalent to `n`-simplicity at any
single basepoint `x₀ : X`. -/
theorem TopologicalSpace.isNSimple_iff_isNSimpleAt [PathConnectedSpace X] {n : ℕ} (x₀ : X) :
    TopologicalSpace.IsNSimple n X ↔ TopologicalSpace.IsNSimpleAt n X x₀ :=
  ⟨fun h ↦ h x₀, fun h x ↦ (PathConnectedSpace.joined x₀ x).isNSimpleAt_iff.1 h⟩

end PathInvariance

section Permanence

namespace TopologicalSpace

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Binary products preserve `IsSimpleAt` at the pair basepoint `(x₀, y₀)`. -/
theorem IsSimpleAt.prod [Fintype N] {x₀ : X} {y₀ : Y}
    (hX : IsSimpleAt N X x₀) (hY : IsSimpleAt N Y y₀) :
    IsSimpleAt N (X × Y) (x₀, y₀) := by
  intro γ a
  apply (HomotopyGroup.prodEquiv x₀ y₀).injective
  rw [HomotopyGroup.prodEquiv_apply, HomotopyGroup.prodEquiv_apply,
    TauCeti.map_fundamentalGroup_smul, TauCeti.map_fundamentalGroup_smul]
  exact Prod.ext (hX _ _) (hY _ _)

/-- Binary products preserve `IsNSimple`. -/
theorem IsNSimple.prod {n : ℕ} (hX : IsNSimple n X) (hY : IsNSimple n Y) :
    IsNSimple n (X × Y) :=
  fun ⟨x₀, y₀⟩ ↦ (hX x₀).prod (hY y₀)

/-- Binary products preserve `IsHomotopySimple`. -/
theorem IsHomotopySimple.prod (hX : IsHomotopySimple X) (hY : IsHomotopySimple Y) :
    IsHomotopySimple (X × Y) :=
  fun n ↦ (hX n).prod (hY n)

/-- Indexed products preserve `IsSimpleAt` at any coordinate tuple `z₀`. -/
theorem IsSimpleAt.pi [Fintype N] {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {z₀ : ∀ i, Z i} (hZ : ∀ i, IsSimpleAt N (Z i) (z₀ i)) :
    IsSimpleAt N (∀ i, Z i) z₀ := by
  intro γ a
  apply (HomotopyGroup.piEquiv z₀).injective
  ext i
  rw [HomotopyGroup.piEquiv_apply, HomotopyGroup.piEquiv_apply,
    TauCeti.map_fundamentalGroup_smul]
  exact hZ i _ _

/-- Indexed products preserve `IsNSimple`. -/
theorem IsNSimple.pi {n : ℕ} {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (hZ : ∀ i, IsNSimple n (Z i)) :
    IsNSimple n (∀ i, Z i) :=
  fun z₀ ↦ IsSimpleAt.pi fun i ↦ hZ i (z₀ i)

/-- Indexed products preserve `IsHomotopySimple`. -/
theorem IsHomotopySimple.pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (hZ : ∀ i, IsHomotopySimple (Z i)) :
    IsHomotopySimple (∀ i, Z i) :=
  fun n ↦ IsNSimple.pi fun i ↦ hZ i n

/-- If `s : C(X, Y)` admits a continuous left inverse `r : C(Y, X)` (`r.comp s = id`), then
`N`-simplicity of `Y` at `s x₀` implies `N`-simplicity of `X` at `x₀`. -/
theorem IsSimpleAt.of_retract [Fintype N] {s : C(X, Y)} {r : C(Y, X)}
    (hrs : r.comp s = ContinuousMap.id X) {x₀ : X} (hY : IsSimpleAt N Y (s x₀)) :
    IsSimpleAt N X x₀ := by
  intro γ a
  have hr : r (s x₀) = x₀ := DFunLike.congr_fun hrs x₀
  have hinj : Function.Injective (HomotopyGroup.map (N := N) s (rfl : s x₀ = s x₀)) :=
    fun u v huv ↦
      (HomotopyGroup.map_map_of_comp_eq_id r s rfl hr hrs u).symm.trans
        ((congrArg (HomotopyGroup.map r hr) huv).trans
          (HomotopyGroup.map_map_of_comp_eq_id r s rfl hr hrs v))
  apply hinj
  rw [TauCeti.map_fundamentalGroup_smul, hY _ _]

/-- Continuous retracts preserve `IsNSimple`. -/
theorem IsNSimple.of_retract {n : ℕ} {s : C(X, Y)} {r : C(Y, X)}
    (hrs : r.comp s = ContinuousMap.id X) (hY : IsNSimple n Y) :
    IsNSimple n X :=
  fun x₀ ↦ IsSimpleAt.of_retract hrs (hY (s x₀))

/-- Continuous retracts preserve `IsHomotopySimple`. -/
theorem IsHomotopySimple.of_retract {s : C(X, Y)} {r : C(Y, X)}
    (hrs : r.comp s = ContinuousMap.id X) (hY : IsHomotopySimple Y) :
    IsHomotopySimple X :=
  fun n ↦ IsNSimple.of_retract hrs (hY n)

end TopologicalSpace

/-- Weak homotopy equivalences reflect and preserve `IsSimpleAt` at corresponding basepoints. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isSimpleAt_iff {N X Y : Type*} [Fintype N]
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence)
    (x₀ : X) :
    TopologicalSpace.IsSimpleAt N X x₀ ↔ TopologicalSpace.IsSimpleAt N Y (f x₀) := by
  have hbij_pi1 : Function.Bijective (FundamentalGroup.map f x₀) := by
    simpa using hf.mapOfEq_bijective (x := x₀) (y := f x₀) rfl
  have hbij_piN : Function.Bijective (HomotopyGroup.map (N := N) f (rfl : f x₀ = f x₀)) :=
    hf.map_bijective N x₀
  refine ⟨fun hX δ b ↦ ?_, fun hY γ a ↦ ?_⟩
  · obtain ⟨γ, rfl⟩ := hbij_pi1.surjective δ
    obtain ⟨a, rfl⟩ := hbij_piN.surjective b
    rw [← TauCeti.map_fundamentalGroup_smul, hX γ a]
  · apply hbij_piN.injective
    rw [TauCeti.map_fundamentalGroup_smul, hY _ _]

/-- Weak homotopy equivalences preserve and reflect `IsNSimple`. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isNSimple_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence)
    {n : ℕ} :
    TopologicalSpace.IsNSimple n X ↔ TopologicalSpace.IsNSimple n Y := by
  refine ⟨fun hX y ↦ ?_, fun hY x ↦ (hf.isSimpleAt_iff x).2 (hY (f x))⟩
  obtain ⟨x, hx⟩ := hf.exists_joined y
  exact hx.isNSimpleAt_iff.1 ((hf.isSimpleAt_iff x).1 (hX x))

/-- Weak homotopy equivalences preserve and reflect `IsHomotopySimple`. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isHomotopySimple_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    TopologicalSpace.IsHomotopySimple X ↔ TopologicalSpace.IsHomotopySimple Y :=
  forall_congr' fun _ ↦ hf.isNSimple_iff

/-- Homotopy equivalences preserve and reflect `IsNSimple`. -/
theorem ContinuousMap.HomotopyEquiv.isNSimple_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) {n : ℕ} :
    TopologicalSpace.IsNSimple n X ↔ TopologicalSpace.IsNSimple n Y :=
  e.isWeakHomotopyEquivalence.isNSimple_iff

/-- Homotopy equivalences preserve and reflect `IsHomotopySimple`. -/
theorem ContinuousMap.HomotopyEquiv.isHomotopySimple_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    TopologicalSpace.IsHomotopySimple X ↔ TopologicalSpace.IsHomotopySimple Y :=
  e.isWeakHomotopyEquivalence.isHomotopySimple_iff

/-- Homeomorphisms preserve and reflect `IsSimpleAt` at corresponding basepoints. -/
theorem Homeomorph.isSimpleAt_iff {N X Y : Type*} [Fintype N]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x₀ : X) :
    TopologicalSpace.IsSimpleAt N X x₀ ↔ TopologicalSpace.IsSimpleAt N Y (e x₀) :=
  e.toHomotopyEquiv.isWeakHomotopyEquivalence.isSimpleAt_iff x₀

/-- Homeomorphisms preserve and reflect `IsNSimple`. -/
theorem Homeomorph.isNSimple_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {n : ℕ} :
    TopologicalSpace.IsNSimple n X ↔ TopologicalSpace.IsNSimple n Y :=
  e.toHomotopyEquiv.isNSimple_iff

/-- Homeomorphisms preserve and reflect `IsHomotopySimple`. -/
theorem Homeomorph.isHomotopySimple_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsHomotopySimple X ↔ TopologicalSpace.IsHomotopySimple Y :=
  e.toHomotopyEquiv.isHomotopySimple_iff

end Permanence

/-! ### Path-Independence of Basepoint Transport -/

namespace TopologicalSpace

section PathIndependence

variable {N X : Type*} [TopologicalSpace X]

/-- `X` is `N`-simple at `x₀` if and only if basepoint transport along every closed loop at `x₀`
is the identity map on `HomotopyGroup N X x₀`. -/
theorem isSimpleAt_iff_forall_loop_homotopyGroupTransport_eq_id [Fintype N] {x₀ : X} :
    IsSimpleAt N X x₀ ↔
      ∀ p : Path x₀ x₀, TauCeti.homotopyGroupTransport (N := N) p = id := by
  constructor
  · intro h p
    funext a
    rw [← TauCeti.fundamentalGroup_smul_mk p a, id_eq]
    exact h _ a
  · intro h γ a
    obtain ⟨p, hp⟩ := exists_loop_smul_eq_transport N γ
    rw [hp, h p, id_eq]

/-- A topological space `X` is `n`-simple if and only if for every pair of points `x₀, x₁ : X` and
every pair of paths `γ₁, γ₂ : Path x₀ x₁`, the basepoint-transport maps
`TauCeti.homotopyGroupTransport γ₁` and `TauCeti.homotopyGroupTransport γ₂` on `π_ n` coincide. -/
theorem isNSimple_iff_forall_path_homotopyGroupTransport_eq {n : ℕ} :
    IsNSimple n X ↔
      ∀ (x₀ x₁ : X) (γ₁ γ₂ : Path x₀ x₁),
        TauCeti.homotopyGroupTransport (N := Fin n) γ₁ =
          TauCeti.homotopyGroupTransport (N := Fin n) γ₂ := by
  constructor
  · intro h x₀ x₁ γ₁ γ₂
    funext a
    apply (TauCeti.homotopyGroupEquivOfPath γ₂).symm.injective
    rw [TauCeti.homotopyGroupEquivOfPath_symm_apply, TauCeti.homotopyGroupEquivOfPath_symm_apply]
    have h1 : TauCeti.homotopyGroupTransport γ₂.symm (TauCeti.homotopyGroupTransport γ₁ a) =
        (FundamentalGroup.fromPath (.mk (γ₁.trans γ₂.symm)) : FundamentalGroup X x₀) • a := by
      rw [TauCeti.fundamentalGroup_smul_mk, TauCeti.homotopyGroupTransport_trans,
        Function.comp_apply]
    have h2 : TauCeti.homotopyGroupTransport γ₂.symm (TauCeti.homotopyGroupTransport γ₂ a) = a := by
      have := (TauCeti.homotopyGroupEquivOfPath γ₂).symm_apply_apply a
      rwa [TauCeti.homotopyGroupEquivOfPath_apply,
        TauCeti.homotopyGroupEquivOfPath_symm_apply] at this
    rw [h1, h2]
    exact h x₀ _ a
  · intro h x₀
    rw [IsNSimpleAt, isSimpleAt_iff_forall_loop_homotopyGroupTransport_eq_id]
    intro p
    rw [h x₀ x₀ p (Path.refl x₀), TauCeti.homotopyGroupTransport_refl]

namespace IsNSimple

/-- On an `n`-simple space `X`, any two paths `γ₁, γ₂ : Path x₀ x₁` induce the same transport map
on `π_ n`. -/
theorem homotopyGroupTransport_eq {n : ℕ} (hX : IsNSimple n X) {x₀ x₁ : X}
    (γ₁ γ₂ : Path x₀ x₁) :
    TauCeti.homotopyGroupTransport (N := Fin n) γ₁ =
      TauCeti.homotopyGroupTransport (N := Fin n) γ₂ :=
  isNSimple_iff_forall_path_homotopyGroupTransport_eq.1 hX x₀ x₁ γ₁ γ₂

/-- On an `n`-simple space `X` (`n ≥ 1`), any two paths `γ₁, γ₂ : Path x₀ x₁` induce the same
group isomorphism `π_ n X x₀ ≃* π_ n X x₁`. -/
theorem homotopyGroupMulEquivOfPath_eq {n : ℕ} [NeZero n] (hX : IsNSimple n X) {x₀ x₁ : X}
    (γ₁ γ₂ : Path x₀ x₁) :
    TauCeti.homotopyGroupMulEquivOfPath (N := Fin n) γ₁ =
      TauCeti.homotopyGroupMulEquivOfPath (N := Fin n) γ₂ := by
  ext a
  simp only [TauCeti.homotopyGroupMulEquivOfPath_apply]
  exact congrFun (hX.homotopyGroupTransport_eq γ₁ γ₂) a

/-- On a path-connected `n`-simple space (`n ≥ 1`), there exists a unique group isomorphism
`π_ n X x₀ ≃* π_ n X x₁` agreeing with `TauCeti.homotopyGroupMulEquivOfPath γ` along every path
`γ : Path x₀ x₁`. -/
theorem existsUnique_homotopyGroupMulEquiv {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) (x₀ x₁ : X) :
    ∃! e : π_ n X x₀ ≃* π_ n X x₁,
      ∀ γ : Path x₀ x₁, e = TauCeti.homotopyGroupMulEquivOfPath (N := Fin n) γ := by
  refine ⟨TauCeti.homotopyGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ x₁),
    fun γ ↦ hX.homotopyGroupMulEquivOfPath_eq _ γ, fun e he ↦ ?_⟩
  exact he (PathConnectedSpace.somePath x₀ x₁)

/-- Canonical path-independent group isomorphism `π_ n X x₀ ≃* π_ n X x₁` between any two
basepoints of a path-connected `n`-simple space (`n ≥ 1`). -/
noncomputable def homotopyGroupMulEquiv {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) (x₀ x₁ : X) :
    π_ n X x₀ ≃* π_ n X x₁ :=
  (hX.existsUnique_homotopyGroupMulEquiv x₀ x₁).choose

/-- Explicit definitional unfolding of `TopologicalSpace.IsNSimple.homotopyGroupMulEquiv`. -/
theorem homotopyGroupMulEquiv_def {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) (x₀ x₁ : X) :
    hX.homotopyGroupMulEquiv x₀ x₁ = (hX.existsUnique_homotopyGroupMulEquiv x₀ x₁).choose :=
  rfl

/-- Along any path `γ : Path x₀ x₁`, `homotopyGroupMulEquiv` agrees with
`TauCeti.homotopyGroupMulEquivOfPath γ`. -/
theorem homotopyGroupMulEquiv_eq_of_path {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    hX.homotopyGroupMulEquiv x₀ x₁ = TauCeti.homotopyGroupMulEquivOfPath (N := Fin n) γ :=
  (hX.existsUnique_homotopyGroupMulEquiv x₀ x₁).choose_spec.1 γ

/-- Pointwise evaluation of `homotopyGroupMulEquiv` as transport along any path `γ : Path x₀ x₁`. -/
theorem homotopyGroupMulEquiv_apply_of_path {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) {x₀ x₁ : X} (γ : Path x₀ x₁) (a : π_ n X x₀) :
    hX.homotopyGroupMulEquiv x₀ x₁ a = TauCeti.homotopyGroupTransport (N := Fin n) γ a := by
  rw [hX.homotopyGroupMulEquiv_eq_of_path γ, TauCeti.homotopyGroupMulEquivOfPath_apply]

/-- At identical basepoints, `homotopyGroupMulEquiv` is the identity isomorphism. -/
@[simp, grind =]
theorem homotopyGroupMulEquiv_refl {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) (x₀ : X) :
    hX.homotopyGroupMulEquiv x₀ x₀ = MulEquiv.refl (π_ n X x₀) :=
  (hX.homotopyGroupMulEquiv_eq_of_path (Path.refl x₀)).trans
    TauCeti.homotopyGroupMulEquivOfPath_refl

/-- Swapping basepoints inverts `homotopyGroupMulEquiv`. -/
@[simp, grind =]
theorem homotopyGroupMulEquiv_symm {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) (x₀ x₁ : X) :
    (hX.homotopyGroupMulEquiv x₀ x₁).symm = hX.homotopyGroupMulEquiv x₁ x₀ := by
  let γ := PathConnectedSpace.somePath x₀ x₁
  rw [hX.homotopyGroupMulEquiv_eq_of_path γ, hX.homotopyGroupMulEquiv_eq_of_path γ.symm,
    TauCeti.homotopyGroupMulEquivOfPath_symm]

/-- Cocycle transitivity of `homotopyGroupMulEquiv` across any three basepoints `x₀, x₁, x₂ : X`. -/
@[simp, grind =]
theorem homotopyGroupMulEquiv_trans {n : ℕ} [NeZero n] [PathConnectedSpace X]
    (hX : IsNSimple n X) (x₀ x₁ x₂ : X) :
    (hX.homotopyGroupMulEquiv x₀ x₁).trans (hX.homotopyGroupMulEquiv x₁ x₂) =
      hX.homotopyGroupMulEquiv x₀ x₂ := by
  let γ₁ := PathConnectedSpace.somePath x₀ x₁
  let γ₂ := PathConnectedSpace.somePath x₁ x₂
  rw [hX.homotopyGroupMulEquiv_eq_of_path γ₁, hX.homotopyGroupMulEquiv_eq_of_path γ₂,
    hX.homotopyGroupMulEquiv_eq_of_path (γ₁.trans γ₂),
    TauCeti.homotopyGroupMulEquivOfPath_trans]

end IsNSimple

end PathIndependence

end TopologicalSpace
