module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Ring

/-!
# Periodic Submodule Chains, Residual Flag Windows, and Chain Stabilizers

Correspondence between periodic `ℤ`-indexed antitone submodule chains and finite residual quotient
chains over a commutative ring `R`, an `R`-module `V`, `τ : V ≃ₗ[R] V`, and a period `n : ℕ`.

## Main declarations

- `Module.IsPeriodicSubmoduleChain`, `Module.PeriodicSubmoduleChain`, `Module.IsShiftStable`,
  `Module.AnchoredPeriodicChain`, `Module.shiftCentralizer`, `Module.chainStabilizer`: periodic
  submodule chains, `τ`-stable anchors, `G_τ(V)` action, and chain stabilizers.
- `Module.windowIndex`, `Module.PeriodicSubmoduleChain.apply_add_zsmul`,
  `Module.PeriodicSubmoduleChain.apply_eq_ediv_emod`,
  `Module.PeriodicSubmoduleChain.ext_window_iff`, `Module.PeriodicSubmoduleChain.le_window_iff`,
  `Module.mem_chainStabilizer_iff_window`: `ℤ`-shift periodicity and window criteria (`0 < n`).
- `Module.shiftSubmodule`, `Module.ResidualSubmoduleChain`, `Module.anchoredChainOrderIsoResidual`,
  `Module.orbitPeriodicChain`, `Module.instUniqueAnchoredPeriodicChainOne`, `Module.residualAut`,
  `Module.anchoredChainOrderIsoResidual_act`, `Module.mem_chainStabilizer_anchored_iff`,
  `Module.IsPartialPeriodicChain`, `Module.restrictToShiftInvariant`: residual window order
  isomorphism, equivariant descent, partial chains, and concrete `ℤ`-witnesses on `Fin 2 → ℚ`.
-/

public section
namespace Module

/-! ### Periodic submodule chains, shift stability, and chain stabilizers -/

section PeriodicChainPredicate
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- `L : ℤ → Submodule R V` is an antitone `(n, τ)`-periodic submodule chain if `L` is antitone
and `L (i + n) = (L i).map τ` for every `i : ℤ`. -/
@[expose] def IsPeriodicSubmoduleChain (n : ℕ) (τ : V ≃ₗ[R] V) (L : ℤ → Submodule R V) : Prop :=
  Antitone L ∧ ∀ i : ℤ, L (i + (n : ℤ)) = (L i).map (τ : V →ₗ[R] V)

/-- Definitional unfolding of `Module.IsPeriodicSubmoduleChain`. -/
theorem isPeriodicSubmoduleChain_def (n : ℕ) (τ : V ≃ₗ[R] V) (L : ℤ → Submodule R V) :
    IsPeriodicSubmoduleChain n τ L =
      (Antitone L ∧ ∀ i : ℤ, L (i + (n : ℤ)) = (L i).map (τ : V →ₗ[R] V)) := rfl

/-- Logical equivalence unfolding `Module.IsPeriodicSubmoduleChain`. -/
@[grind =] theorem isPeriodicSubmoduleChain_iff {n : ℕ} {τ : V ≃ₗ[R] V}
    {L : ℤ → Submodule R V} : IsPeriodicSubmoduleChain n τ L ↔
      Antitone L ∧ ∀ i : ℤ, L (i + (n : ℤ)) = (L i).map (τ : V →ₗ[R] V) := Iff.rfl

/-- Antitonicity extracted from `Module.IsPeriodicSubmoduleChain`. -/
theorem IsPeriodicSubmoduleChain.antitone {n : ℕ} {τ : V ≃ₗ[R] V} {L : ℤ → Submodule R V}
    (hL : IsPeriodicSubmoduleChain n τ L) : Antitone L := hL.1

/-- Periodicity `L (i + n) = (L i).map τ` extracted from `Module.IsPeriodicSubmoduleChain`. -/
theorem IsPeriodicSubmoduleChain.apply_add_period {n : ℕ} {τ : V ≃ₗ[R] V} {L : ℤ → Submodule R V}
    (hL : IsPeriodicSubmoduleChain n τ L) (i : ℤ) :
    L (i + (n : ℤ)) = (L i).map (τ : V →ₗ[R] V) := hL.2 i
end PeriodicChainPredicate

/-- Bundled antitone `(n, τ)`-periodic `R`-submodule chains `ℤ → Submodule R V`. -/
structure PeriodicSubmoduleChain (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (τ : V ≃ₗ[R] V) where
  /-- The underlying `ℤ`-indexed family of `R`-submodules of `V`. -/
  toFun : ℤ → Submodule R V
  /-- Antitonicity `L j ≤ L i` whenever `i ≤ j`. -/
  antitone' : Antitone toFun
  /-- Periodicity `L (i + n) = (L i).map τ` for every `i : ℤ`. -/
  periodic' : ∀ i : ℤ, toFun (i + (n : ℤ)) = (toFun i).map (τ : V →ₗ[R] V)

namespace PeriodicSubmoduleChain
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {τ : V ≃ₗ[R] V}
/-- Function coercion evaluating `L : PeriodicSubmoduleChain R V n τ` at `i : ℤ`. -/
instance instCoeFun : CoeFun (PeriodicSubmoduleChain R V n τ) (fun _ ↦ ℤ → Submodule R V) :=
  ⟨PeriodicSubmoduleChain.toFun⟩

/-- Evaluating a constructed `Module.PeriodicSubmoduleChain` at `i : ℤ`. -/
@[simp] theorem mk_apply (toFun : ℤ → Submodule R V) (antitone' : Antitone toFun)
    (periodic' : ∀ i : ℤ, toFun (i + (n : ℤ)) = (toFun i).map (τ : V →ₗ[R] V)) (i : ℤ) :
    (mk toFun antitone' periodic') i = toFun i := rfl

/-- Pointwise extensionality for `Module.PeriodicSubmoduleChain`. -/
@[ext] theorem ext {L L' : PeriodicSubmoduleChain R V n τ} (h : ∀ i : ℤ, L i = L' i) : L = L' := by
  cases L; cases L'; simp only [mk.injEq]; exact funext h

/-- Every `L : PeriodicSubmoduleChain R V n τ` is antitone on `ℤ`. -/
theorem antitone (L : PeriodicSubmoduleChain R V n τ) : Antitone L := L.antitone'

/-- Periodicity `L (i + n) = (L i).map τ` for `L : PeriodicSubmoduleChain R V n τ`. -/
@[simp, grind =] theorem apply_add_period (L : PeriodicSubmoduleChain R V n τ) (i : ℤ) :
    L (i + (n : ℤ)) = (L i).map (τ : V →ₗ[R] V) := L.periodic' i

/-- Every `L : PeriodicSubmoduleChain R V n τ` satisfies `Module.IsPeriodicSubmoduleChain`. -/
theorem isPeriodicSubmoduleChain (L : PeriodicSubmoduleChain R V n τ) :
    IsPeriodicSubmoduleChain n τ L := ⟨L.antitone', L.periodic'⟩

/-- Pointwise submodule-inclusion partial order on `PeriodicSubmoduleChain R V n τ`. -/
instance instPartialOrder : PartialOrder (PeriodicSubmoduleChain R V n τ) where
  le L L' := ∀ i : ℤ, L i ≤ L' i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  le_antisymm _ _ h₁ h₂ := ext fun i ↦ le_antisymm (h₁ i) (h₂ i)

/-- Definitional unfolding of `≤` on `Module.PeriodicSubmoduleChain`. -/
theorem le_def (L L' : PeriodicSubmoduleChain R V n τ) : (L ≤ L') = ∀ i : ℤ, L i ≤ L' i := rfl

/-- Pointwise characterization of `≤` on `Module.PeriodicSubmoduleChain`. -/
@[grind =] theorem le_iff {L L' : PeriodicSubmoduleChain R V n τ} :
    L ≤ L' ↔ ∀ i : ℤ, L i ≤ L' i := Iff.rfl
end PeriodicSubmoduleChain

section ShiftStable
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- An `R`-submodule `L₀` of `V` is `τ`-stable if `L₀.map τ ≤ L₀`. -/
@[expose] def IsShiftStable (τ : V ≃ₗ[R] V) (L₀ : Submodule R V) : Prop :=
  L₀.map (τ : V →ₗ[R] V) ≤ L₀

/-- Definitional unfolding of `Module.IsShiftStable`. -/
theorem isShiftStable_def (τ : V ≃ₗ[R] V) (L₀ : Submodule R V) :
    IsShiftStable τ L₀ = (L₀.map (τ : V →ₗ[R] V) ≤ L₀) := rfl

/-- Logical equivalence unfolding `Module.IsShiftStable`. -/
@[simp, grind =] theorem isShiftStable_iff {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} :
    IsShiftStable τ L₀ ↔ L₀.map (τ : V →ₗ[R] V) ≤ L₀ := Iff.rfl

/-- Elementwise characterization of `Module.IsShiftStable`. -/
theorem isShiftStable_iff_forall_mem {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} :
    IsShiftStable τ L₀ ↔ ∀ v ∈ L₀, τ v ∈ L₀ := Submodule.map_le_iff_le_comap

/-- Closure of a `τ`-stable submodule under `τ`. -/
theorem IsShiftStable.apply_mem {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} (hL₀ : IsShiftStable τ L₀)
    {v : V} (hv : v ∈ L₀) : τ v ∈ L₀ := isShiftStable_iff_forall_mem.mp hL₀ v hv
end ShiftStable

/-- The subtype of antitone `(n, τ)`-periodic submodule chains `L` anchored at `L 0 = L₀`. -/
@[expose] def AnchoredPeriodicChain (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (τ : V ≃ₗ[R] V) (L₀ : Submodule R V) : Type _ :=
  {L : PeriodicSubmoduleChain R V n τ // L 0 = L₀}

/-- Definitional unfolding of `Module.AnchoredPeriodicChain`. -/
theorem anchoredPeriodicChain_def (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (τ : V ≃ₗ[R] V) (L₀ : Submodule R V) :
    AnchoredPeriodicChain R V n τ L₀ = {L : PeriodicSubmoduleChain R V n τ // L 0 = L₀} := rfl

namespace AnchoredPeriodicChain
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
/-- Pointwise partial order on `AnchoredPeriodicChain R V n τ L₀`. -/
instance instPartialOrder : PartialOrder (AnchoredPeriodicChain R V n τ L₀) :=
  inferInstanceAs (PartialOrder {L : PeriodicSubmoduleChain R V n τ // L 0 = L₀})

/-- Function coercion evaluating `L : AnchoredPeriodicChain R V n τ L₀` at `i : ℤ`. -/
instance instCoeFun : CoeFun (AnchoredPeriodicChain R V n τ L₀) (fun _ ↦ ℤ → Submodule R V) :=
  ⟨fun L ↦ L.1⟩

/-- Constructor for `Module.AnchoredPeriodicChain` from `L` and `L 0 = L₀`. -/
@[expose] def mk (L : PeriodicSubmoduleChain R V n τ) (hL : L 0 = L₀) :
    AnchoredPeriodicChain R V n τ L₀ := ⟨L, hL⟩

/-- Evaluating `AnchoredPeriodicChain.mk L hL` at `i : ℤ` yields `L i`. -/
@[simp, grind =] theorem mk_apply (L : PeriodicSubmoduleChain R V n τ) (hL : L 0 = L₀) (i : ℤ) :
    mk L hL i = L i := rfl

/-- Every `L : AnchoredPeriodicChain R V n τ L₀` satisfies `L 0 = L₀`. -/
@[simp, grind =] theorem apply_zero (L : AnchoredPeriodicChain R V n τ L₀) : L 0 = L₀ := L.2

/-- Pointwise extensionality for `Module.AnchoredPeriodicChain`. -/
@[ext] theorem ext {L L' : AnchoredPeriodicChain R V n τ L₀} (h : ∀ i : ℤ, L i = L' i) : L = L' :=
  Subtype.ext (PeriodicSubmoduleChain.ext h)

/-- Definitional unfolding of `≤` on `Module.AnchoredPeriodicChain`. -/
theorem le_def (L L' : AnchoredPeriodicChain R V n τ L₀) : (L ≤ L') = (L.1 ≤ L'.1) := rfl

/-- Pointwise characterization of `≤` on `Module.AnchoredPeriodicChain`. -/
@[grind =] theorem le_iff {L L' : AnchoredPeriodicChain R V n τ L₀} :
    L ≤ L' ↔ ∀ i : ℤ, L i ≤ L' i := Iff.rfl

/-- Any chain in `AnchoredPeriodicChain R V n τ L₀` witnesses `IsShiftStable τ L₀`. -/
theorem isShiftStable (L : AnchoredPeriodicChain R V n τ L₀) : IsShiftStable τ L₀ := by
  rw [isShiftStable_iff, ← L.apply_zero]; have hper := L.1.apply_add_period 0
  rw [zero_add] at hper; exact hper.symm.trans_le (L.1.antitone (Int.natCast_nonneg n))
end AnchoredPeriodicChain

section ShiftCentralizer
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- Subgroup `G_τ(V) = {g : V ≃ₗ[R] V | g * τ = τ * g}` of `τ`-commuting automorphisms of `V`. -/
@[expose] def shiftCentralizer (τ : V ≃ₗ[R] V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {g : V ≃ₗ[R] V | g * τ = τ * g}
  mul_mem' {g h} hg hh := by
    change (g * h) * τ = τ * (g * h); rw [mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  one_mem' := by simp
  inv_mem' {g} hg := by
    have hg' : g * τ = τ * g := hg; change g⁻¹ * τ = τ * g⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg', mul_assoc, mul_inv_cancel, mul_one]

/-- Definitional carrier of `Module.shiftCentralizer`. -/
theorem shiftCentralizer_def (τ : V ≃ₗ[R] V) :
    (shiftCentralizer τ : Set (V ≃ₗ[R] V)) = {g : V ≃ₗ[R] V | g * τ = τ * g} := rfl

/-- Membership characterization for `Module.shiftCentralizer`. -/
@[simp, grind =] theorem mem_shiftCentralizer_iff {τ g : V ≃ₗ[R] V} :
    g ∈ shiftCentralizer τ ↔ g * τ = τ * g := Iff.rfl

/-- Pointwise characterization of membership in `Module.shiftCentralizer`. -/
theorem mem_shiftCentralizer_iff_apply {τ g : V ≃ₗ[R] V} :
    g ∈ shiftCentralizer τ ↔ ∀ v : V, g (τ v) = τ (g v) := LinearEquiv.ext_iff

/-- Every `g : shiftCentralizer τ` commutes with every integer power `τ ^ k`. -/
theorem shiftCentralizer_commute_zpow {τ : V ≃ₗ[R] V} (g : shiftCentralizer τ) (k : ℤ) :
    Commute (g.1 : V ≃ₗ[R] V) (τ ^ k) := Commute.zpow_right g.2 k

private theorem linearMap_comp_tau_eq {τ : V ≃ₗ[R] V} (g : shiftCentralizer τ) :
    (g.1 : V →ₗ[R] V).comp (τ : V →ₗ[R] V) = (τ : V →ₗ[R] V).comp (g.1 : V →ₗ[R] V) :=
  LinearMap.ext fun v ↦ LinearEquiv.congr_fun g.2 v

namespace PeriodicSubmoduleChain
variable {n : ℕ} {τ : V ≃ₗ[R] V}
/-- Left action of `shiftCentralizer τ` on `PeriodicSubmoduleChain R V n τ` by submodule image. -/
instance instSMulShiftCentralizer : SMul (shiftCentralizer τ) (PeriodicSubmoduleChain R V n τ) :=
  ⟨fun g L ↦ ⟨fun i ↦ (L i).map (g.1 : V →ₗ[R] V),
    fun _ _ hij ↦ Submodule.map_mono (L.antitone hij),
    fun i ↦ by simp only [L.apply_add_period, ← Submodule.map_comp, linearMap_comp_tau_eq g]⟩⟩

/-- Pointwise evaluation of the `shiftCentralizer τ`-action on `Module.PeriodicSubmoduleChain`. -/
@[simp, grind =] theorem smul_apply (g : shiftCentralizer τ) (L : PeriodicSubmoduleChain R V n τ)
    (i : ℤ) : (g • L) i = (L i).map (g.1 : V →ₗ[R] V) := rfl

/-- Left `MulAction` of `shiftCentralizer τ` on `PeriodicSubmoduleChain R V n τ`. -/
instance instMulActionShiftCentralizer :
    MulAction (shiftCentralizer τ) (PeriodicSubmoduleChain R V n τ) where
  one_smul L := ext fun i ↦ Submodule.map_id (L i)
  mul_smul _ _ _ := ext fun i ↦ by
    simp only [smul_apply, Subgroup.coe_mul, ← Submodule.map_comp]; congr 1
end PeriodicSubmoduleChain

/-- The parahoric chain stabilizer subgroup `MulAction.stabilizer (shiftCentralizer τ) L`. -/
@[expose] def chainStabilizer {n : ℕ} {τ : V ≃ₗ[R] V} (L : PeriodicSubmoduleChain R V n τ) :
    Subgroup (shiftCentralizer τ) := MulAction.stabilizer (shiftCentralizer τ) L

/-- Definitional unfolding of `Module.chainStabilizer`. -/
theorem chainStabilizer_def {n : ℕ} {τ : V ≃ₗ[R] V} (L : PeriodicSubmoduleChain R V n τ) :
    chainStabilizer L = MulAction.stabilizer (shiftCentralizer τ) L := rfl

/-- Membership characterization for `Module.chainStabilizer`. -/
@[simp, grind =] theorem mem_chainStabilizer_iff {n : ℕ} {τ : V ≃ₗ[R] V}
    {L : PeriodicSubmoduleChain R V n τ} {g : shiftCentralizer τ} :
    g ∈ chainStabilizer L ↔ g • L = L := Iff.rfl

/-- Elementwise characterization of `Module.chainStabilizer` across all `i : ℤ`. -/
theorem mem_chainStabilizer_iff_forall {n : ℕ} {τ : V ≃ₗ[R] V}
    {L : PeriodicSubmoduleChain R V n τ} {g : shiftCentralizer τ} :
    g ∈ chainStabilizer L ↔ ∀ i : ℤ, (L i).map (g.1 : V →ₗ[R] V) = L i := by
  rw [mem_chainStabilizer_iff, PeriodicSubmoduleChain.ext_iff]; rfl
end ShiftCentralizer

/-! ### Iterated shift periodicity and fundamental-window reconstruction -/

section PeriodicShift
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {τ : V ≃ₗ[R] V}
/-- The canonical fundamental-window remainder `(i % n)` in `Fin n` for `0 < n` and `i : ℤ`. -/
@[expose] def windowIndex {n : ℕ} (hn : 0 < n) (i : ℤ) : Fin n :=
  ⟨(i % (n : ℤ)).natAbs, by
    have hn' : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    rw [← Int.ofNat_lt, Int.natAbs_of_nonneg (Int.emod_nonneg i hn'.ne')]
    exact Int.emod_lt_of_pos i hn'⟩

/-- Definitional underlying natural value of `Module.windowIndex`. -/
theorem windowIndex_def {n : ℕ} (hn : 0 < n) (i : ℤ) :
    (windowIndex hn i).1 = (i % (n : ℤ)).natAbs := rfl

/-- Coercing `windowIndex hn i` to `ℤ` yields the Euclidean remainder `i % n`. -/
@[simp, grind =] theorem coe_windowIndex {n : ℕ} (hn : 0 < n) (i : ℤ) :
    ((windowIndex hn i : ℕ) : ℤ) = i % (n : ℤ) :=
  Int.natAbs_of_nonneg (Int.emod_nonneg i (Nat.cast_ne_zero.mpr hn.ne'))

/-- `windowIndex hn` is left-inverse to the coercion `Fin n → ℤ`. -/
@[simp, grind =] theorem windowIndex_coe_fin {n : ℕ} (hn : 0 < n) (r : Fin n) :
    windowIndex hn (r : ℤ) = r :=
  Fin.ext (Int.ofNat_inj.mp ((coe_windowIndex hn r).trans
    (Int.emod_eq_of_lt (Int.natCast_nonneg r.1) (Nat.cast_lt.mpr r.2))))

/-- The fundamental-window index of `0` is `⟨0, hn⟩`. -/
@[simp] theorem windowIndex_zero {n : ℕ} (hn : 0 < n) : windowIndex hn 0 = ⟨0, hn⟩ := by
  simpa using windowIndex_coe_fin hn ⟨0, hn⟩

/-- Shifting an integer index by the period `n` leaves `windowIndex hn` unchanged. -/
@[simp] theorem windowIndex_add_period {n : ℕ} (hn : 0 < n) (i : ℤ) :
    windowIndex hn (i + (n : ℤ)) = windowIndex hn i := by
  apply Fin.ext; rw [← Int.ofNat_inj, coe_windowIndex, coe_windowIndex, Int.add_emod_right]

namespace PeriodicSubmoduleChain
private theorem apply_add_nsmul_period (L : PeriodicSubmoduleChain R V n τ) (i : ℤ) (m : ℕ) :
    L (i + (m : ℤ) * (n : ℤ)) = (L i).map ((τ ^ m : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + ((m + 1 : ℕ) : ℤ) * (n : ℤ) = i + (m : ℤ) * (n : ℤ) + (n : ℤ) by push_cast; ring,
      L.apply_add_period, ih, ← Submodule.map_comp]
    congr 1; ext v; simp [pow_succ']

/-- Iterated `ℤ`-shift periodicity `L (i + k * n) = (L i).map (τ ^ k)` for all `i, k : ℤ`. -/
theorem apply_add_zsmul (L : PeriodicSubmoduleChain R V n τ) (i k : ℤ) :
    L (i + k * (n : ℤ)) = (L i).map ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  cases k with
  | ofNat m => simpa using L.apply_add_nsmul_period i m
  | negSucc m =>
    let j : ℤ := i + Int.negSucc m * (n : ℤ)
    have hj : j + ((m + 1 : ℕ) : ℤ) * (n : ℤ) = i := by
      dsimp [j]; change i + -((m + 1 : ℕ) : ℤ) * (n : ℤ) + ((m + 1 : ℕ) : ℤ) * (n : ℤ) = i; ring
    have hpos := L.apply_add_nsmul_period j (m + 1); rw [hj] at hpos
    have hz : τ ^ Int.negSucc m * τ ^ (m + 1 : ℕ) = 1 := by
      rw [← zpow_natCast τ (m + 1), ← zpow_add,
        show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    rw [hpos, ← Submodule.map_comp, show ((τ ^ Int.negSucc m : V ≃ₗ[R] V) : V →ₗ[R] V).comp
        ((τ ^ (m + 1) : V ≃ₗ[R] V) : V →ₗ[R] V) = LinearMap.id from
      LinearMap.ext fun v ↦ LinearEquiv.congr_fun hz v, Submodule.map_id]

/-- Fundamental-window reconstruction of `L i` from `windowIndex hn i : Fin n` for `0 < n`. -/
theorem apply_eq_windowIndex (hn : 0 < n) (L : PeriodicSubmoduleChain R V n τ) (i : ℤ) :
    L i = (L (windowIndex hn i)).map ((τ ^ (i / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  rw [← L.apply_add_zsmul (windowIndex hn i) (i / (n : ℤ)), coe_windowIndex hn i, mul_comm,
    Int.emod_add_mul_ediv]

/-- Euclidean-division reconstruction `L i = (L (i % n)).map (τ ^ (i / n))` for `0 < n`. -/
theorem apply_eq_ediv_emod (hn : 0 < n) (L : PeriodicSubmoduleChain R V n τ) (i : ℤ) :
    L i = (L (i % (n : ℤ))).map ((τ ^ (i / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  rw [← coe_windowIndex hn i]; exact L.apply_eq_windowIndex hn i

/-- Lower fundamental-window bound `(L 0).map τ ≤ L r` whenever `r ≤ n`. -/
theorem map_tau_apply_zero_le (L : PeriodicSubmoduleChain R V n τ) {r : ℤ} (hrn : r ≤ (n : ℤ)) :
    (L 0).map (τ : V →ₗ[R] V) ≤ L r := by
  have hper := L.apply_add_period 0; rw [zero_add] at hper
  exact hper.symm.trans_le (L.antitone hrn)

/-- Upper fundamental-window bound `L r ≤ L 0` whenever `0 ≤ r`. -/
theorem apply_le_apply_zero (L : PeriodicSubmoduleChain R V n τ) {r : ℤ} (hr0 : 0 ≤ r) :
    L r ≤ L 0 := L.antitone hr0

/-- Window order characterization: for `0 < n`, `L ≤ L'` iff `L r ≤ L' r` for all `r : Fin n`. -/
theorem le_window_iff (hn : 0 < n) {L L' : PeriodicSubmoduleChain R V n τ} :
    L ≤ L' ↔ ∀ r : Fin n, L r ≤ L' r :=
  ⟨fun h r ↦ h r, fun h i ↦ by
    rw [L.apply_eq_windowIndex hn i, L'.apply_eq_windowIndex hn i]
    exact Submodule.map_mono (h (windowIndex hn i))⟩

/-- Window extensionality: for `0 < n`, `L = L'` iff `L r = L' r` for all `r : Fin n`. -/
theorem ext_window_iff (hn : 0 < n) {L L' : PeriodicSubmoduleChain R V n τ} :
    L = L' ↔ ∀ r : Fin n, L r = L' r :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ le_antisymm
    ((le_window_iff hn).mpr fun r ↦ (h r).le) ((le_window_iff hn).mpr fun r ↦ (h r).ge)⟩
end PeriodicSubmoduleChain

/-- Window characterization of `Module.chainStabilizer` for `0 < n`. -/
theorem mem_chainStabilizer_iff_window (hn : 0 < n) {L : PeriodicSubmoduleChain R V n τ}
    {g : shiftCentralizer τ} :
    g ∈ chainStabilizer L ↔ ∀ r : Fin n, (L r).map (g.1 : V →ₗ[R] V) = L r := by
  rw [mem_chainStabilizer_iff, PeriodicSubmoduleChain.ext_window_iff hn]; rfl
end PeriodicShift

/-! ### Residual quotient windows, order equivalence, and equivariant descent -/

section ShiftSubmodule
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- Pullback `(L₀.map τ).comap L₀.subtype` in `L₀`, modeling `τ(L₀)` inside `L₀ / τ(L₀)`. -/
@[expose] def shiftSubmodule (τ : V ≃ₗ[R] V) (L₀ : Submodule R V) : Submodule R L₀ :=
  (L₀.map (τ : V →ₗ[R] V)).comap L₀.subtype

/-- Definitional unfolding of `Module.shiftSubmodule`. -/
theorem shiftSubmodule_def (τ : V ≃ₗ[R] V) (L₀ : Submodule R V) :
    shiftSubmodule τ L₀ = (L₀.map (τ : V →ₗ[R] V)).comap L₀.subtype := rfl

/-- Membership characterization for `Module.shiftSubmodule`. -/
@[simp, grind =] theorem mem_shiftSubmodule_iff {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} {x : L₀} :
    x ∈ shiftSubmodule τ L₀ ↔ (x : V) ∈ L₀.map (τ : V →ₗ[R] V) := Iff.rfl

/-- Image of `shiftSubmodule τ L₀` along `L₀.subtype` when `IsShiftStable τ L₀`. -/
theorem map_subtype_shiftSubmodule {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hL₀ : IsShiftStable τ L₀) :
    (shiftSubmodule τ L₀).map L₀.subtype = L₀.map (τ : V →ₗ[R] V) := by
  rw [shiftSubmodule_def, Submodule.map_comap_subtype]; exact inf_eq_right.mpr hL₀
end ShiftSubmodule

/-- Bundled residual antitone `R`-submodule chains `Fin n → Submodule R Q` pinned at `⊤` at `0`. -/
structure ResidualSubmoduleChain (R : Type*) [CommRing R] (Q : Type*) [AddCommGroup Q]
    [Module R Q] (n : ℕ) where
  /-- The underlying `Fin n`-indexed family of `R`-submodules of `Q`. -/
  toFun : Fin n → Submodule R Q
  /-- Pinned top condition `W ⟨0, h⟩ = ⊤` whenever `0 < n`. -/
  zero_eq_top : ∀ h : 0 < n, toFun ⟨0, h⟩ = ⊤
  /-- Antitonicity `W s ≤ W r` whenever `r ≤ s`. -/
  antitone' : Antitone toFun

namespace ResidualSubmoduleChain
variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
/-- Function coercion evaluating `W : ResidualSubmoduleChain R Q n` at `r : Fin n`. -/
instance instCoeFun : CoeFun (ResidualSubmoduleChain R Q n) (fun _ ↦ Fin n → Submodule R Q) :=
  ⟨ResidualSubmoduleChain.toFun⟩

/-- Evaluating a constructed `Module.ResidualSubmoduleChain` at `r : Fin n`. -/
@[simp] theorem mk_apply (toFun : Fin n → Submodule R Q)
    (zero_eq_top : ∀ h : 0 < n, toFun ⟨0, h⟩ = ⊤) (antitone' : Antitone toFun) (r : Fin n) :
    (mk toFun zero_eq_top antitone') r = toFun r := rfl

/-- Pointwise extensionality for `Module.ResidualSubmoduleChain`. -/
@[ext]
theorem ext {W W' : ResidualSubmoduleChain R Q n} (h : ∀ r : Fin n, W r = W' r) : W = W' := by
  cases W; cases W'; simp only [mk.injEq]; exact funext h

/-- Every `W : ResidualSubmoduleChain R Q n` is antitone on `Fin n`. -/
theorem antitone (W : ResidualSubmoduleChain R Q n) : Antitone W := W.antitone'

/-- Every `W : ResidualSubmoduleChain R Q n` is pinned at `⊤` at index `⟨0, hn⟩`. -/
@[simp, grind =] theorem apply_zero_mk (W : ResidualSubmoduleChain R Q n) (hn : 0 < n) :
    W ⟨0, hn⟩ = ⊤ := W.zero_eq_top hn

/-- Pointwise submodule-inclusion partial order on `ResidualSubmoduleChain R Q n`. -/
instance instPartialOrder : PartialOrder (ResidualSubmoduleChain R Q n) where
  le W W' := ∀ r : Fin n, W r ≤ W' r
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ r := (h₁ r).trans (h₂ r)
  le_antisymm _ _ h₁ h₂ := ext fun r ↦ le_antisymm (h₁ r) (h₂ r)

/-- Definitional unfolding of `≤` on `Module.ResidualSubmoduleChain`. -/
theorem le_def (W W' : ResidualSubmoduleChain R Q n) : (W ≤ W') = ∀ r : Fin n, W r ≤ W' r := rfl

/-- Pointwise characterization of `≤` on `Module.ResidualSubmoduleChain`. -/
@[grind =] theorem le_iff {W W' : ResidualSubmoduleChain R Q n} :
    W ≤ W' ↔ ∀ r : Fin n, W r ≤ W' r := Iff.rfl

/-- Left action of `Q ≃ₗ[R] Q` on `ResidualSubmoduleChain R Q n` by submodule image. -/
instance instSMulLinearEquiv : SMul (Q ≃ₗ[R] Q) (ResidualSubmoduleChain R Q n) :=
  ⟨fun e W ↦ ⟨fun r ↦ (W r).map (e : Q →ₗ[R] Q), fun hn ↦ by
      rw [W.apply_zero_mk hn, Submodule.map_top, LinearMap.range_eq_top]; exact e.surjective,
    fun _ _ hrs ↦ Submodule.map_mono (W.antitone hrs)⟩⟩

/-- Pointwise evaluation of the `(Q ≃ₗ[R] Q)`-action on `Module.ResidualSubmoduleChain`. -/
@[simp, grind =] theorem smul_apply (e : Q ≃ₗ[R] Q) (W : ResidualSubmoduleChain R Q n) (r : Fin n) :
    (e • W) r = (W r).map (e : Q →ₗ[R] Q) := rfl

/-- Left `MulAction` of `Q ≃ₗ[R] Q` on `ResidualSubmoduleChain R Q n`. -/
instance instMulActionLinearEquiv : MulAction (Q ≃ₗ[R] Q) (ResidualSubmoduleChain R Q n) where
  one_smul W := ext fun r ↦ Submodule.map_id (W r)
  mul_smul _ _ _ := ext fun r ↦ by simp only [smul_apply, ← Submodule.map_comp]; congr 1
end ResidualSubmoduleChain

section ResidualWindow
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
private def residualLiftSubmodule {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (U : Submodule R (L₀ ⧸ shiftSubmodule τ L₀)) : Submodule R V :=
  (U.comap (shiftSubmodule τ L₀).mkQ).map L₀.subtype

private theorem residualLiftSubmodule_mono {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} :
    Monotone (residualLiftSubmodule (τ := τ) (L₀ := L₀)) :=
  fun _ _ h ↦ Submodule.map_mono (Submodule.comap_mono h)

private theorem map_tau_le_residualLiftSubmodule {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hL₀ : IsShiftStable τ L₀) (U : Submodule R (L₀ ⧸ shiftSubmodule τ L₀)) :
    L₀.map (τ : V →ₗ[R] V) ≤ residualLiftSubmodule U := by
  rw [← map_subtype_shiftSubmodule hL₀]; refine Submodule.map_mono fun x hx ↦ ?_
  rw [Submodule.mem_comap, (shiftSubmodule τ L₀).mkQ_apply,
    (Submodule.Quotient.mk_eq_zero (shiftSubmodule τ L₀)).mpr hx]; exact U.zero_mem

private theorem map_comap_residualLiftSubmodule {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (U : Submodule R (L₀ ⧸ shiftSubmodule τ L₀)) :
    ((residualLiftSubmodule U).comap L₀.subtype).map (shiftSubmodule τ L₀).mkQ = U := by
  rw [residualLiftSubmodule, Submodule.comap_map_eq_of_injective L₀.injective_subtype,
    Submodule.map_comap_eq_of_surjective (shiftSubmodule τ L₀).mkQ_surjective]

private theorem residualLiftSubmodule_map_comap {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    {M : Submodule R V} (hlow : L₀.map (τ : V →ₗ[R] V) ≤ M) (hhigh : M ≤ L₀) :
    residualLiftSubmodule (((M.comap L₀.subtype).map (shiftSubmodule τ L₀).mkQ)) = M := by
  have hsub : shiftSubmodule τ L₀ ≤ M.comap L₀.subtype := Submodule.comap_mono hlow
  rw [residualLiftSubmodule, Submodule.comap_map_mkQ, sup_eq_right.mpr hsub,
    Submodule.map_comap_subtype]; exact inf_eq_right.mpr hhigh

private theorem anchored_window_bounds {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (L : AnchoredPeriodicChain R V n τ L₀) (r : Fin n) :
    L₀.map (τ : V →ₗ[R] V) ≤ L (r : ℤ) ∧ L (r : ℤ) ≤ L₀ :=
  ⟨by have h := L.1.map_tau_apply_zero_le (Nat.cast_le.mpr r.2.le); rwa [L.apply_zero] at h,
   by have h := L.1.apply_le_apply_zero (Int.natCast_nonneg r.1); rwa [L.apply_zero] at h⟩

private theorem zpow_add_one_linearMap (τ : V ≃ₗ[R] V) (k : ℤ) :
    ((τ ^ (k + 1) : V ≃ₗ[R] V) : V →ₗ[R] V) =
      (τ : V →ₗ[R] V).comp ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  have hz : τ ^ (k + 1) = τ * τ ^ k := by rw [zpow_add_one, ((Commute.refl τ).zpow_right k).eq]
  exact LinearMap.ext fun v ↦ LinearEquiv.congr_fun hz v

private theorem residualReconstruct_antitone {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hn : 0 < n) (hL₀ : IsShiftStable τ L₀)
    (W : ResidualSubmoduleChain R (L₀ ⧸ shiftSubmodule τ L₀) n) :
    Antitone (fun i : ℤ ↦ (residualLiftSubmodule (W (windowIndex hn i))).map
      ((τ ^ (i / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V)) :=
  antitone_int_of_succ_le fun i ↦ by
    have hn' : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    let r : Fin n := windowIndex hn i; let q : ℤ := i / (n : ℤ)
    have hi : i = (r : ℤ) + q * (n : ℤ) := by
      dsimp [r, q]; rw [coe_windowIndex hn i, mul_comm, Int.emod_add_mul_ediv]
    by_cases hlt : r.1 + 1 < n
    · let r' : Fin n := ⟨r.1 + 1, hlt⟩
      have hi1 : i + 1 = (r' : ℤ) + q * (n : ℤ) := by
        rw [hi]; change (r : ℤ) + q * (n : ℤ) + 1 = ((r.1 + 1 : ℕ) : ℤ) + q * (n : ℤ)
        push_cast; ring
      have hrem : windowIndex hn (i + 1) = r' := Fin.ext (Int.ofNat_inj.mp (by
        rw [coe_windowIndex, hi1, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg r'.1) (Nat.cast_lt.mpr r'.2)))
      rw [hrem, show (i + 1) / (n : ℤ) = q by
        rw [hi1, Int.add_mul_ediv_right _ _ hn'.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r'.1) (Nat.cast_lt.mpr r'.2), zero_add]]
      exact Submodule.map_mono
        (residualLiftSubmodule_mono (W.antitone (Fin.le_def.mpr (Nat.le_succ r.1))))
    · have hrn : (r : ℤ) + 1 = (n : ℤ) := by exact_mod_cast Nat.le_antisymm r.2 (Nat.not_lt.mp hlt)
      have hi1 : i + 1 = (q + 1) * (n : ℤ) := by
        rw [hi, show (r : ℤ) + q * (n : ℤ) + 1 = ((r : ℤ) + 1) + q * (n : ℤ) by ring, hrn]; ring
      have hrem : windowIndex hn (i + 1) = ⟨0, hn⟩ := Fin.ext (Int.ofNat_inj.mp (by
        rw [coe_windowIndex, hi1, Int.mul_emod_left]; rfl))
      rw [hrem, show (i + 1) / (n : ℤ) = q + 1 by rw [hi1, Int.mul_ediv_cancel _ hn'.ne'],
        W.apply_zero_mk hn, show residualLiftSubmodule (τ := τ) (L₀ := L₀) ⊤ = L₀ by
          simp [residualLiftSubmodule],
        show ((τ ^ (q + 1) : V ≃ₗ[R] V) : V →ₗ[R] V) =
          ((τ ^ q : V ≃ₗ[R] V) : V →ₗ[R] V).comp (τ : V →ₗ[R] V) from
            LinearMap.ext fun v ↦ by simp [zpow_add_one], Submodule.map_comp]
      exact Submodule.map_mono (map_tau_le_residualLiftSubmodule hL₀ (W r))

/-- Fundamental-window order isomorphism `Φ_{n, τ, L₀}` identifying `(n, τ)`-periodic chains
anchored at a `τ`-stable `L₀` (`0 < n`) with residual chains in `L₀ ⧸ shiftSubmodule τ L₀`. -/
def anchoredChainOrderIsoResidual {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hn : 0 < n) (hL₀ : IsShiftStable τ L₀) :
    AnchoredPeriodicChain R V n τ L₀ ≃o
      ResidualSubmoduleChain R (L₀ ⧸ shiftSubmodule τ L₀) n where
  toFun L := ⟨fun r ↦ ((L (r : ℤ)).comap L₀.subtype).map (shiftSubmodule τ L₀).mkQ,
    fun _ ↦ by
      change ((L 0).comap L₀.subtype).map (shiftSubmodule τ L₀).mkQ = ⊤; rw [L.apply_zero]; simp,
    fun _ _ hrs ↦ Submodule.map_mono
      (Submodule.comap_mono (L.1.antitone (Nat.cast_le.mpr (Fin.le_def.mp hrs))))⟩
  invFun W := ⟨⟨fun i ↦
      (((W (windowIndex hn i)).comap (shiftSubmodule τ L₀).mkQ).map L₀.subtype).map
        ((τ ^ (i / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V),
    residualReconstruct_antitone hn hL₀ W, fun i ↦ by
      have hediv : (i + (n : ℤ)) / (n : ℤ) = i / (n : ℤ) + 1 := by
        simpa using Int.add_mul_ediv_right i 1 (Nat.cast_ne_zero.mpr hn.ne')
      rw [windowIndex_add_period hn i, hediv, zpow_add_one_linearMap, Submodule.map_comp]⟩,
    by simp [windowIndex_zero hn, W.apply_zero_mk hn, Int.zero_ediv]⟩
  left_inv L := Subtype.ext ((PeriodicSubmoduleChain.ext_window_iff hn).mpr fun r ↦ by
    change (residualLiftSubmodule ((((L (windowIndex hn (r : ℤ) : ℤ)).comap L₀.subtype).map
      (shiftSubmodule τ L₀).mkQ))).map ((τ ^ ((r : ℤ) / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V) =
        L (r : ℤ)
    rw [windowIndex_coe_fin hn r,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.1) (Nat.cast_lt.mpr r.2), zpow_zero]
    obtain ⟨hlow, hhigh⟩ := anchored_window_bounds L r
    simpa using residualLiftSubmodule_map_comap hlow hhigh)
  right_inv W := ResidualSubmoduleChain.ext fun r ↦ by
    change (((residualLiftSubmodule (W (windowIndex hn (r : ℤ)))).map
      ((τ ^ ((r : ℤ) / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V)).comap L₀.subtype).map
        (shiftSubmodule τ L₀).mkQ = W r
    rw [windowIndex_coe_fin hn r,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.1) (Nat.cast_lt.mpr r.2), zpow_zero]
    exact (congrArg (fun M : Submodule R V ↦ (M.comap L₀.subtype).map (shiftSubmodule τ L₀).mkQ)
      (Submodule.map_id _)).trans (map_comap_residualLiftSubmodule (W r))
  map_rel_iff' {L L'} :=
    ⟨fun h ↦ (PeriodicSubmoduleChain.le_window_iff hn).mpr fun r ↦ by
      obtain ⟨hlow, hhigh⟩ := anchored_window_bounds L r
      obtain ⟨hlow', hhigh'⟩ := anchored_window_bounds L' r
      rw [← residualLiftSubmodule_map_comap hlow hhigh,
        ← residualLiftSubmodule_map_comap hlow' hhigh']
      exact residualLiftSubmodule_mono (h r),
     fun h r ↦ Submodule.map_mono (Submodule.comap_mono (h (r : ℤ)))⟩

/-- Forward evaluation of `anchoredChainOrderIsoResidual` at `r : Fin n`. -/
@[simp, grind =] theorem anchoredChainOrderIsoResidual_apply {n : ℕ} {τ : V ≃ₗ[R] V}
    {L₀ : Submodule R V} (hn : 0 < n) (hL₀ : IsShiftStable τ L₀)
    (L : AnchoredPeriodicChain R V n τ L₀) (r : Fin n) :
    anchoredChainOrderIsoResidual hn hL₀ L r =
      ((L (r : ℤ)).comap L₀.subtype).map (shiftSubmodule τ L₀).mkQ := by rfl

/-- Evaluation of `(anchoredChainOrderIsoResidual hn hL₀).symm W` at an arbitrary `i : ℤ`. -/
theorem anchoredChainOrderIsoResidual_symm_apply {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hn : 0 < n) (hL₀ : IsShiftStable τ L₀)
    (W : ResidualSubmoduleChain R (L₀ ⧸ shiftSubmodule τ L₀) n) (i : ℤ) :
    (anchoredChainOrderIsoResidual hn hL₀).symm W i =
      (((W (windowIndex hn i)).comap (shiftSubmodule τ L₀).mkQ).map L₀.subtype).map
        ((τ ^ (i / (n : ℤ)) : V ≃ₗ[R] V) : V →ₗ[R] V) := by rfl

/-- Evaluation of `(anchoredChainOrderIsoResidual hn hL₀).symm W` on the window `r : Fin n`. -/
@[simp, grind =] theorem anchoredChainOrderIsoResidual_symm_apply_coe {n : ℕ} {τ : V ≃ₗ[R] V}
    {L₀ : Submodule R V} (hn : 0 < n) (hL₀ : IsShiftStable τ L₀)
    (W : ResidualSubmoduleChain R (L₀ ⧸ shiftSubmodule τ L₀) n) (r : Fin n) :
    (anchoredChainOrderIsoResidual hn hL₀).symm W (r : ℤ) =
      ((W r).comap (shiftSubmodule τ L₀).mkQ).map L₀.subtype := by
  rw [anchoredChainOrderIsoResidual_symm_apply, windowIndex_coe_fin hn r,
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.1) (Nat.cast_lt.mpr r.2), zpow_zero]
  exact Submodule.map_id _

/-- Evaluation of `(anchoredChainOrderIsoResidual hn hL₀).symm W` at `(r : ℤ) + q * (n : ℤ)`. -/
@[simp, grind =] theorem anchoredChainOrderIsoResidual_symm_apply_add_zsmul {n : ℕ}
    {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} (hn : 0 < n) (hL₀ : IsShiftStable τ L₀)
    (W : ResidualSubmoduleChain R (L₀ ⧸ shiftSubmodule τ L₀) n) (r : Fin n) (q : ℤ) :
    (anchoredChainOrderIsoResidual hn hL₀).symm W ((r : ℤ) + q * (n : ℤ)) =
      (((W r).comap (shiftSubmodule τ L₀).mkQ).map L₀.subtype).map
        ((τ ^ q : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  let L := (anchoredChainOrderIsoResidual hn hL₀).symm W
  change L.1 ((r : ℤ) + q * (n : ℤ)) = _; rw [L.1.apply_add_zsmul]
  exact congrArg (Submodule.map ((τ ^ q : V ≃ₗ[R] V) : V →ₗ[R] V))
    (anchoredChainOrderIsoResidual_symm_apply_coe hn hL₀ W r)

/-- The canonical `(1, τ)`-periodic chain `k ↦ L₀.map (τ ^ k)` generated by a `τ`-stable `L₀`. -/
@[expose] def orbitPeriodicChain {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hL₀ : IsShiftStable τ L₀) : AnchoredPeriodicChain R V 1 τ L₀ :=
  ⟨⟨fun k ↦ L₀.map ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V), antitone_int_of_succ_le fun k ↦ by
      rw [show ((τ ^ (k + 1) : V ≃ₗ[R] V) : V →ₗ[R] V) =
          ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V).comp (τ : V →ₗ[R] V) from
        LinearMap.ext fun v ↦ by simp [zpow_add_one], Submodule.map_comp]
      exact Submodule.map_mono hL₀,
    fun k ↦ by rw [Nat.cast_one, zpow_add_one_linearMap, Submodule.map_comp]⟩, by simp⟩

/-- Definitional underlying function of `Module.orbitPeriodicChain`. -/
theorem orbitPeriodicChain_def {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hL₀ : IsShiftStable τ L₀) :
    (orbitPeriodicChain hL₀ : ℤ → Submodule R V) =
      fun k ↦ L₀.map ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V) := rfl

/-- Evaluating `orbitPeriodicChain hL₀` at `k : ℤ` yields `L₀.map (τ ^ k)`. -/
@[simp, grind =] theorem orbitPeriodicChain_apply {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hL₀ : IsShiftStable τ L₀) (k : ℤ) :
    orbitPeriodicChain hL₀ k = L₀.map ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V) := rfl

/-- Every `(1, τ)`-periodic chain anchored at `L₀` is given by `k ↦ L₀.map (τ ^ k)`. -/
theorem anchoredPeriodicChain_one_apply {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (L : AnchoredPeriodicChain R V 1 τ L₀) (k : ℤ) :
    L k = L₀.map ((τ ^ k : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  simpa [L.apply_zero] using L.1.apply_add_zsmul 0 k

/-- Uniqueness of `(1, τ)`-periodic submodule chains anchored at a `τ`-stable submodule `L₀`. -/
@[expose, instance_reducible] def instUniqueAnchoredPeriodicChainOne {τ : V ≃ₗ[R] V}
    {L₀ : Submodule R V} (hL₀ : IsShiftStable τ L₀) :
    Unique (AnchoredPeriodicChain R V 1 τ L₀) :=
  ⟨⟨orbitPeriodicChain hL₀⟩, fun L ↦ AnchoredPeriodicChain.ext (anchoredPeriodicChain_one_apply L)⟩

/-- The default element of `instUniqueAnchoredPeriodicChainOne hL₀` is `orbitPeriodicChain hL₀`. -/
@[simp] theorem default_instUniqueAnchoredPeriodicChainOne {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hL₀ : IsShiftStable τ L₀) :
    (instUniqueAnchoredPeriodicChainOne hL₀).default = orbitPeriodicChain hL₀ := rfl

/-! ### Residual automorphism descent and equivariant intertwining -/

private theorem mem_of_map_eq {e : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (he : L₀.map (e : V →ₗ[R] V) = L₀) {v : V} (hv : v ∈ L₀) : e v ∈ L₀ :=
  he ▸ Submodule.mem_map_of_mem hv

private theorem symm_mem_of_map_eq {e : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (he : L₀.map (e : V →ₗ[R] V) = L₀) {v : V} (hv : v ∈ L₀) : e.symm v ∈ L₀ := by
  refine mem_of_map_eq ?_ hv; nth_rw 1 [← he]; rw [← Submodule.map_comp]
  rw [show (e.symm : V →ₗ[R] V).comp (e : V →ₗ[R] V) = LinearMap.id by ext x; simp,
    Submodule.map_id]

/-- Restriction of `e : V ≃ₗ[R] V` stabilizing `L₀` (`L₀.map e = L₀`) to `L₀ ≃ₗ[R] L₀`. -/
def submoduleRestrictAut {e : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (he : L₀.map (e : V →ₗ[R] V) = L₀) : L₀ ≃ₗ[R] L₀ :=
  { toFun := fun x ↦ ⟨e x.1, mem_of_map_eq he x.2⟩
    invFun := fun x ↦ ⟨e.symm x.1, symm_mem_of_map_eq he x.2⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
    map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }

/-- Coercing `submoduleRestrictAut he x` to `V` yields `e x`. -/
@[simp, grind =] theorem submoduleRestrictAut_coe {e : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (he : L₀.map (e : V →ₗ[R] V) = L₀) (x : L₀) :
    ((submoduleRestrictAut he x : L₀) : V) = e x.1 := by rfl

private theorem map_submoduleRestrictAut_comap {e : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (he : L₀.map (e : V →ₗ[R] V) = L₀) (M : Submodule R V) :
    (M.comap L₀.subtype).map (submoduleRestrictAut he : L₀ →ₗ[R] L₀) =
      (M.map (e : V →ₗ[R] V)).comap L₀.subtype := by
  ext x; refine ⟨fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ Submodule.mem_map_of_mem hy, ?_⟩
  rintro ⟨v, hv, hveq⟩; change e v = x.1 at hveq
  exact ⟨⟨v, (show v = e.symm x.1 by rw [← hveq, e.symm_apply_apply]) ▸
    symm_mem_of_map_eq he x.2⟩, hv, Subtype.ext hveq⟩

private theorem map_submoduleRestrictAut_shiftSubmodule {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    {g : shiftCentralizer τ} (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀) :
    (shiftSubmodule τ L₀).map (submoduleRestrictAut hg : L₀ →ₗ[R] L₀) = shiftSubmodule τ L₀ := by
  rw [shiftSubmodule_def, map_submoduleRestrictAut_comap hg, ← Submodule.map_comp,
    linearMap_comp_tau_eq g, Submodule.map_comp, hg]

/-- Descent of `g : shiftCentralizer τ` stabilizing `L₀` to an automorphism of
`L₀ ⧸ shiftSubmodule τ L₀`. -/
def residualAut {τ : V ≃ₗ[R] V} {L₀ : Submodule R V} {g : shiftCentralizer τ}
    (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀) :
    (L₀ ⧸ shiftSubmodule τ L₀) ≃ₗ[R] (L₀ ⧸ shiftSubmodule τ L₀) :=
  Submodule.Quotient.equiv (shiftSubmodule τ L₀) (shiftSubmodule τ L₀)
    (submoduleRestrictAut hg) (map_submoduleRestrictAut_shiftSubmodule hg)

/-- Action of `residualAut hg` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem residualAut_mk {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    {g : shiftCentralizer τ} (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀) (x : L₀) :
    residualAut hg (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (submoduleRestrictAut hg x) := by
  change Submodule.Quotient.equiv _ _ _ _ (Submodule.Quotient.mk x) = _
  simp [Submodule.Quotient.equiv_apply]

/-- Compatibility of `residualAut hg` with `(shiftSubmodule τ L₀).mkQ`. -/
theorem residualAut_mkQ {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    {g : shiftCentralizer τ} (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀) (x : L₀) :
    residualAut hg ((shiftSubmodule τ L₀).mkQ x) =
      (shiftSubmodule τ L₀).mkQ (submoduleRestrictAut hg x) := residualAut_mk hg x

/-- The identity automorphism `1 : shiftCentralizer τ` descends to `LinearEquiv.refl`. -/
@[simp] theorem residualAut_one {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (h1 : L₀.map (((1 : shiftCentralizer τ).1 : V ≃ₗ[R] V) : V →ₗ[R] V) = L₀ :=
      Submodule.map_id L₀) :
    residualAut (τ := τ) (g := 1) h1 = LinearEquiv.refl R (L₀ ⧸ shiftSubmodule τ L₀) := by
  ext x; obtain ⟨y, rfl⟩ := (shiftSubmodule τ L₀).mkQ_surjective x
  rw [residualAut_mkQ, show submoduleRestrictAut h1 y = y by apply Subtype.ext; rfl]; rfl

/-- Action of an `L₀`-stabilizing `g : shiftCentralizer τ` on `AnchoredPeriodicChain R V n τ L₀`. -/
@[expose] def AnchoredPeriodicChain.act {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    {g : shiftCentralizer τ} (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀)
    (L : AnchoredPeriodicChain R V n τ L₀) : AnchoredPeriodicChain R V n τ L₀ :=
  ⟨g • L.1, by change (L 0).map (g.1 : V →ₗ[R] V) = L₀; rw [L.apply_zero, hg]⟩

/-- Underlying `PeriodicSubmoduleChain` of `AnchoredPeriodicChain.act hg L`. -/
@[simp, grind =] theorem AnchoredPeriodicChain.act_val {n : ℕ} {τ : V ≃ₗ[R] V}
    {L₀ : Submodule R V} {g : shiftCentralizer τ} (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀)
    (L : AnchoredPeriodicChain R V n τ L₀) : (AnchoredPeriodicChain.act hg L).1 = g • L.1 := rfl

/-- Pointwise evaluation of `AnchoredPeriodicChain.act hg L` at `i : ℤ`. -/
@[simp, grind =] theorem AnchoredPeriodicChain.act_apply {n : ℕ} {τ : V ≃ₗ[R] V}
    {L₀ : Submodule R V} {g : shiftCentralizer τ} (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀)
    (L : AnchoredPeriodicChain R V n τ L₀) (i : ℤ) :
    AnchoredPeriodicChain.act hg L i = (L i).map (g.1 : V →ₗ[R] V) := rfl

/-- `anchoredChainOrderIsoResidual` intertwines `AnchoredPeriodicChain.act hg` with
`residualAut hg` on `ResidualSubmoduleChain`. -/
theorem anchoredChainOrderIsoResidual_act {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hn : 0 < n) (hL₀ : IsShiftStable τ L₀) {g : shiftCentralizer τ}
    (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀) (L : AnchoredPeriodicChain R V n τ L₀) :
    anchoredChainOrderIsoResidual hn hL₀ (AnchoredPeriodicChain.act hg L) =
      residualAut hg • anchoredChainOrderIsoResidual hn hL₀ L :=
by
  apply ResidualSubmoduleChain.ext; intro r
  simp only [anchoredChainOrderIsoResidual_apply, AnchoredPeriodicChain.act_apply,
    ResidualSubmoduleChain.smul_apply, ← map_submoduleRestrictAut_comap hg, ← Submodule.map_comp]
  exact congrArg (Submodule.map · ((L (r : ℤ)).comap L₀.subtype))
    (LinearMap.ext fun x ↦ (residualAut_mkQ hg x).symm)

/-- Pointwise intertwining formula for `anchoredChainOrderIsoResidual` under `g • L.1`. -/
theorem anchoredChainOrderIsoResidual_act_apply {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hn : 0 < n) (hL₀ : IsShiftStable τ L₀) {g : shiftCentralizer τ}
    (hg : L₀.map (g.1 : V →ₗ[R] V) = L₀) (L : AnchoredPeriodicChain R V n τ L₀) (r : Fin n) :
    anchoredChainOrderIsoResidual hn hL₀ (AnchoredPeriodicChain.act hg L) r =
      (anchoredChainOrderIsoResidual hn hL₀ L r).map
        (residualAut hg : (L₀ ⧸ shiftSubmodule τ L₀) →ₗ[R] (L₀ ⧸ shiftSubmodule τ L₀)) := by
  rw [anchoredChainOrderIsoResidual_act]; rfl

/-- Residual characterization of `chainStabilizer L.1` for `L : AnchoredPeriodicChain R V n τ L₀`
(`0 < n`): `g ∈ chainStabilizer L.1` iff `g` stabilizes `L₀` and `residualAut` fixes every
residual subspace `anchoredChainOrderIsoResidual hn hL₀ L r` (`r : Fin n`). -/
theorem mem_chainStabilizer_anchored_iff {n : ℕ} {τ : V ≃ₗ[R] V} {L₀ : Submodule R V}
    (hn : 0 < n) (hL₀ : IsShiftStable τ L₀) (L : AnchoredPeriodicChain R V n τ L₀)
    {g : shiftCentralizer τ} :
    g ∈ chainStabilizer L.1 ↔ ∃ hg : L₀.map (g.1 : V →ₗ[R] V) = L₀, ∀ r : Fin n,
      (anchoredChainOrderIsoResidual hn hL₀ L r).map
          (residualAut hg : (L₀ ⧸ shiftSubmodule τ L₀) →ₗ[R] (L₀ ⧸ shiftSubmodule τ L₀)) =
        anchoredChainOrderIsoResidual hn hL₀ L r := by
  refine ⟨fun hstab ↦ ?_, fun ⟨hg, hres⟩ ↦ ?_⟩
  · have hg : L₀.map (g.1 : V →ₗ[R] V) = L₀ := by
      simpa [L.apply_zero] using (mem_chainStabilizer_iff_forall.mp hstab) 0
    refine ⟨hg, fun r ↦ ?_⟩
    rw [← anchoredChainOrderIsoResidual_act_apply hn hL₀ hg L r,
      show AnchoredPeriodicChain.act hg L = L from Subtype.ext hstab]
  · rw [mem_chainStabilizer_iff]
    have heq : anchoredChainOrderIsoResidual hn hL₀ (AnchoredPeriodicChain.act hg L) =
        anchoredChainOrderIsoResidual hn hL₀ L :=
      (anchoredChainOrderIsoResidual_act hn hL₀ hg L).trans (ResidualSubmoduleChain.ext hres)
    exact congrArg Subtype.val ((anchoredChainOrderIsoResidual hn hL₀).injective heq)
end ResidualWindow

/-! ### Shift-invariant partial periodic chains -/

section PartialPeriodicChain
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- Partial antitone `(n, τ)`-periodic chain on a `(+ n)`-shift-invariant subset `Jtilde`. -/
@[expose] def IsPartialPeriodicChain (n : ℕ) (τ : V ≃ₗ[R] V) {Jtilde : Set ℤ}
    (hJ : ∀ i : ℤ, i ∈ Jtilde ↔ i + (n : ℤ) ∈ Jtilde) (L : Jtilde → Submodule R V) : Prop :=
  Antitone L ∧ ∀ i : Jtilde, L ⟨(i : ℤ) + (n : ℤ), (hJ i.1).mp i.2⟩ = (L i).map (τ : V →ₗ[R] V)

/-- Definitional unfolding of `Module.IsPartialPeriodicChain`. -/
theorem isPartialPeriodicChain_def (n : ℕ) (τ : V ≃ₗ[R] V) {Jtilde : Set ℤ}
    (hJ : ∀ i : ℤ, i ∈ Jtilde ↔ i + (n : ℤ) ∈ Jtilde) (L : Jtilde → Submodule R V) :
    IsPartialPeriodicChain n τ hJ L = (Antitone L ∧
      ∀ i : Jtilde, L ⟨(i : ℤ) + (n : ℤ), (hJ i.1).mp i.2⟩ = (L i).map (τ : V →ₗ[R] V)) := rfl

/-- Logical equivalence unfolding `Module.IsPartialPeriodicChain`. -/
@[grind =] theorem isPartialPeriodicChain_iff {n : ℕ} {τ : V ≃ₗ[R] V} {Jtilde : Set ℤ}
    {hJ : ∀ i : ℤ, i ∈ Jtilde ↔ i + (n : ℤ) ∈ Jtilde} {L : Jtilde → Submodule R V} :
    IsPartialPeriodicChain n τ hJ L ↔ Antitone L ∧
      ∀ i : Jtilde, L ⟨(i : ℤ) + (n : ℤ), (hJ i.1).mp i.2⟩ = (L i).map (τ : V →ₗ[R] V) := Iff.rfl

/-- Backward periodicity `L ⟨i - n, ...⟩ = (L i).map τ.symm` on `Jtilde`. -/
theorem IsPartialPeriodicChain.apply_sub_period {n : ℕ} {τ : V ≃ₗ[R] V} {Jtilde : Set ℤ}
    {hJ : ∀ i : ℤ, i ∈ Jtilde ↔ i + (n : ℤ) ∈ Jtilde} {L : Jtilde → Submodule R V}
    (hL : IsPartialPeriodicChain n τ hJ L) (i : Jtilde) :
    L ⟨(i : ℤ) - (n : ℤ), (hJ ((i : ℤ) - (n : ℤ))).mpr (by simp [i.2])⟩ =
      (L i).map (τ.symm : V →ₗ[R] V) := by
  let j : Jtilde := ⟨(i : ℤ) - (n : ℤ), (hJ ((i : ℤ) - (n : ℤ))).mpr (by simp [i.2])⟩
  have hper := hL.2 j
  rw [show (⟨(j : ℤ) + (n : ℤ), (hJ j.1).mp j.2⟩ : Jtilde) = i from
    Subtype.ext (sub_add_cancel (i : ℤ) (n : ℤ))] at hper
  rw [hper, ← Submodule.map_comp,
    show (τ.symm : V →ₗ[R] V).comp (τ : V →ₗ[R] V) = LinearMap.id by ext v; simp, Submodule.map_id]

/-- Restriction of `L : PeriodicSubmoduleChain R V n τ` to a subset `Jtilde : Set ℤ`. -/
@[expose] def restrictToShiftInvariant {n : ℕ} {τ : V ≃ₗ[R] V} (Jtilde : Set ℤ)
    (L : PeriodicSubmoduleChain R V n τ) : Jtilde → Submodule R V := fun i ↦ L i.1

/-- Definitional unfolding of `Module.restrictToShiftInvariant`. -/
theorem restrictToShiftInvariant_def {n : ℕ} {τ : V ≃ₗ[R] V} (Jtilde : Set ℤ)
    (L : PeriodicSubmoduleChain R V n τ) :
    restrictToShiftInvariant Jtilde L = fun i ↦ L i.1 := rfl

/-- Evaluating `restrictToShiftInvariant Jtilde L` at `i : Jtilde` yields `L i.1`. -/
@[simp, grind =] theorem restrictToShiftInvariant_apply {n : ℕ} {τ : V ≃ₗ[R] V} (Jtilde : Set ℤ)
    (L : PeriodicSubmoduleChain R V n τ) (i : Jtilde) :
    restrictToShiftInvariant Jtilde L i = L i.1 := rfl

/-- Restricting `L` to a `(+ n)`-shift-invariant `Jtilde` yields a partial periodic chain. -/
theorem isPartialPeriodicChain_restrictToShiftInvariant {n : ℕ} {τ : V ≃ₗ[R] V} {Jtilde : Set ℤ}
    (hJ : ∀ i : ℤ, i ∈ Jtilde ↔ i + (n : ℤ) ∈ Jtilde) (L : PeriodicSubmoduleChain R V n τ) :
    IsPartialPeriodicChain n τ hJ (restrictToShiftInvariant Jtilde L) :=
  ⟨fun _ _ hij ↦ L.antitone hij, fun i ↦ L.apply_add_period i.1⟩
end PartialPeriodicChain

/-! ### Concrete nontriviality, positive, and negative witnesses over `ℤ` on `Fin 2 → ℚ` -/

section ConcreteWitnesses
/-- The `ℤ`-linear automorphism `v ↦ 2 • v` on `Fin 2 → ℚ` with inverse `v ↦ 2⁻¹ • v`. -/
@[expose] def mulTwoAutRat : (Fin 2 → ℚ) ≃ₗ[ℤ] (Fin 2 → ℚ) :=
  { toFun := fun v j ↦ 2 * v j, invFun := fun v j ↦ 2⁻¹ * v j
    left_inv := fun _ ↦ funext fun _ ↦ by ring, right_inv := fun _ ↦ funext fun _ ↦ by ring
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, zsmul_eq_mul, RingHom.id_apply]; ring }

/-- Definitional unfolding of `Module.mulTwoAutRat`. -/
theorem mulTwoAutRat_def (v : Fin 2 → ℚ) : mulTwoAutRat v = fun j ↦ 2 * v j := rfl

/-- Coordinate evaluation of `Module.mulTwoAutRat`. -/
@[simp, grind =] theorem mulTwoAutRat_apply (v : Fin 2 → ℚ) (j : Fin 2) :
    mulTwoAutRat v j = 2 * v j := rfl

/-- Coordinate evaluation of `Module.mulTwoAutRat.symm`. -/
@[simp, grind =] theorem mulTwoAutRat_symm_apply (v : Fin 2 → ℚ) (j : Fin 2) :
    mulTwoAutRat.symm v j = 2⁻¹ * v j := rfl

/-- The standard `ℤ`-lattice `ℤ² ⊆ ℚ²` inside `Fin 2 → ℚ` of vectors with integral coordinates. -/
@[expose] def stdIntLatticeRat : Submodule ℤ (Fin 2 → ℚ) where
  carrier := {v : Fin 2 → ℚ | ∀ j : Fin 2, ∃ z : ℤ, v j = (z : ℚ)}
  add_mem' {u v} hu hv j := by
    rcases hu j with ⟨z₁, hz₁⟩; rcases hv j with ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by simp [Pi.add_apply, hz₁, hz₂]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' c {v} hv j := by rcases hv j with ⟨z, hz⟩; exact ⟨c * z, by simp [hz, zsmul_eq_mul]⟩

/-- Definitional carrier of `Module.stdIntLatticeRat`. -/
theorem stdIntLatticeRat_def : (stdIntLatticeRat : Set (Fin 2 → ℚ)) =
    {v : Fin 2 → ℚ | ∀ j : Fin 2, ∃ z : ℤ, v j = (z : ℚ)} := rfl

/-- Membership characterization for `Module.stdIntLatticeRat`. -/
@[grind =] theorem mem_stdIntLatticeRat_iff {v : Fin 2 → ℚ} :
    v ∈ stdIntLatticeRat ↔ ∀ j : Fin 2, ∃ z : ℤ, v j = (z : ℚ) := Iff.rfl

/-- `stdIntLatticeRat` (`ℤ² ⊆ ℚ²`) is stable under `mulTwoAutRat` (`2 • id`). -/
theorem isShiftStable_stdIntLatticeRat : IsShiftStable mulTwoAutRat stdIntLatticeRat := by
  rw [isShiftStable_iff_forall_mem]; intro v hv j; rcases hv j with ⟨z, hz⟩
  exact ⟨2 * z, by rw [mulTwoAutRat_apply, hz]; push_cast; rfl⟩

private theorem half_not_int_cast (z : ℤ) (hz : (2⁻¹ : ℚ) = (z : ℚ)) : False := by
  have hmul : (1 : ℚ) = ((2 * z : ℤ) : ℚ) := by
    rw [show (1 : ℚ) = 2 * (2⁻¹ : ℚ) by ring, hz]; push_cast; rfl
  have hz' : (1 : ℤ) = 2 * z := Int.cast_inj.mp hmul
  omega

private theorem oneVec_mem_stdIntLatticeRat : (fun _ : Fin 2 ↦ (1 : ℚ)) ∈ stdIntLatticeRat :=
  fun _ ↦ ⟨1, by simp⟩

private theorem oneVec_not_mem_map_mulTwoAutRat : (fun _ : Fin 2 ↦ (1 : ℚ)) ∉
      stdIntLatticeRat.map (mulTwoAutRat : (Fin 2 → ℚ) →ₗ[ℤ] (Fin 2 → ℚ)) := by
  rintro ⟨v, hv, hveq⟩; rcases hv 0 with ⟨z, hz⟩
  have h0 : mulTwoAutRat v 0 = 1 := congrFun hveq 0; rw [mulTwoAutRat_apply, hz] at h0
  have hcast : ((2 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; exact h0
  have hz' : 2 * z = 1 := Int.cast_inj.mp hcast
  omega

/-- Positive non-vacuity witness for `Module.IsShiftStable` over `ℤ` on `Fin 2 → ℚ`. -/
theorem exists_isShiftStable_two_rat :
    ∃ L₀ : Submodule ℤ (Fin 2 → ℚ), L₀ ≠ ⊥ ∧ L₀ ≠ ⊤ ∧ IsShiftStable mulTwoAutRat L₀ :=
  ⟨stdIntLatticeRat, fun hbot ↦ by
      have h1 := oneVec_mem_stdIntLatticeRat
      rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero (congrFun h1 0),
    fun htop ↦ by
      have hhalf : (fun _ : Fin 2 ↦ (2⁻¹ : ℚ)) ∈ stdIntLatticeRat := htop.symm ▸ trivial
      rcases hhalf 0 with ⟨z, hz⟩; exact half_not_int_cast z hz,
    isShiftStable_stdIntLatticeRat⟩

/-- Negative non-tautology witness for `Module.IsShiftStable` over `ℤ` on `Fin 2 → ℚ`. -/
theorem exists_not_isShiftStable_two_rat :
    ∃ L₀ : Submodule ℤ (Fin 2 → ℚ), ¬ IsShiftStable mulTwoAutRat.symm L₀ :=
  ⟨stdIntLatticeRat, fun h ↦ by
    have hmem := h.apply_mem oneVec_mem_stdIntLatticeRat 0
    rw [mulTwoAutRat_symm_apply, mul_one] at hmem
    rcases hmem with ⟨z, hz⟩; exact half_not_int_cast z hz⟩

/-- Nontriviality of `(2, 2 • id)`-periodic submodule chains anchored at `ℤ² ⊆ ℚ²`. -/
scoped instance instNontrivialAnchoredPeriodicChain_two_rat :
    Nontrivial (AnchoredPeriodicChain ℤ (Fin 2 → ℚ) 2 mulTwoAutRat stdIntLatticeRat) := by
  let Q := ↥stdIntLatticeRat ⧸ shiftSubmodule mulTwoAutRat stdIntLatticeRat
  let Wtop : ResidualSubmoduleChain ℤ Q 2 := ⟨fun _ ↦ ⊤, fun _ ↦ rfl, antitone_const⟩
  let Wbot : ResidualSubmoduleChain ℤ Q 2 :=
    ⟨fun r ↦ if r.1 = 0 then ⊤ else ⊥, fun _ ↦ rfl, fun r s hrs ↦ by
      change (if s.1 = 0 then (⊤ : Submodule ℤ Q) else ⊥) ≤ if r.1 = 0 then ⊤ else ⊥
      by_cases hs : s.1 = 0
      · simp [Nat.eq_zero_of_le_zero (hs ▸ Fin.le_def.mp hrs), hs]
      · simp [hs]⟩
  have hne : Wbot ≠ Wtop := fun heq ↦ oneVec_not_mem_map_mulTwoAutRat (by
    have h1 : (⊥ : Submodule ℤ Q) = ⊤ := congrArg (fun W ↦ W 1) heq
    have hx : (shiftSubmodule mulTwoAutRat stdIntLatticeRat).mkQ
        ⟨fun _ ↦ 1, oneVec_mem_stdIntLatticeRat⟩ ∈ (⊤ : Submodule ℤ Q) := trivial
    rwa [← h1, Submodule.mem_bot, (shiftSubmodule mulTwoAutRat stdIntLatticeRat).mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_shiftSubmodule_iff] at hx)
  let Φ := anchoredChainOrderIsoResidual (by decide : 0 < 2) isShiftStable_stdIntLatticeRat
  exact ⟨⟨Φ.symm Wbot, Φ.symm Wtop, fun h ↦ hne (Φ.symm.injective h)⟩⟩

/-- Positive non-vacuity witness for `Module.IsPeriodicSubmoduleChain` over `ℤ` on `Fin 2 → ℚ`. -/
theorem exists_isPeriodicSubmoduleChain_two_rat : ∃ L : ℤ → Submodule ℤ (Fin 2 → ℚ),
    IsPeriodicSubmoduleChain 2 mulTwoAutRat L ∧ L 0 = stdIntLatticeRat := by
  let L := (anchoredChainOrderIsoResidual (by decide : 0 < 2) isShiftStable_stdIntLatticeRat).symm
    ⟨fun _ ↦ ⊤, fun _ ↦ rfl, antitone_const⟩
  exact ⟨L, L.1.isPeriodicSubmoduleChain, L.apply_zero⟩

/-- Negative witness: `i ↦ stdIntLatticeRat` is antitone on `ℤ` but not `(2, 2 • id)`-periodic. -/
theorem exists_antitone_not_isPeriodicSubmoduleChain_two_rat : ∃ L : ℤ → Submodule ℤ (Fin 2 → ℚ),
    Antitone L ∧ ¬ IsPeriodicSubmoduleChain 2 mulTwoAutRat L :=
  ⟨fun _ ↦ stdIntLatticeRat, antitone_const, fun hper ↦
    oneVec_not_mem_map_mulTwoAutRat ((hper.2 0).symm ▸ oneVec_mem_stdIntLatticeRat)⟩

/-- Positive non-vacuity witness for `Module.IsPartialPeriodicChain` on `{i : ℤ | i % 2 = 0}`. -/
theorem exists_isPartialPeriodicChain_two_rat :
    ∃ L : {i : ℤ | i % 2 = 0} → Submodule ℤ (Fin 2 → ℚ),
      IsPartialPeriodicChain 2 mulTwoAutRat (fun i ↦ by simp [Int.add_emod_right]) L := by
  rcases exists_isPeriodicSubmoduleChain_two_rat with ⟨L, hL, _⟩
  exact ⟨restrictToShiftInvariant {i : ℤ | i % 2 = 0} ⟨L, hL.1, hL.2⟩,
    isPartialPeriodicChain_restrictToShiftInvariant _ ⟨L, hL.1, hL.2⟩⟩

/-- Negative non-tautology witness for `Module.IsPartialPeriodicChain` on `{i : ℤ | i % 2 = 0}`. -/
theorem exists_not_isPartialPeriodicChain_two_rat :
    ∃ L : {i : ℤ | i % 2 = 0} → Submodule ℤ (Fin 2 → ℚ),
      Antitone L ∧
        ¬ IsPartialPeriodicChain 2 mulTwoAutRat (fun i ↦ by simp [Int.add_emod_right]) L :=
  ⟨fun _ ↦ stdIntLatticeRat, antitone_const, fun hper ↦
    oneVec_not_mem_map_mulTwoAutRat ((hper.2 ⟨0, by simp⟩).symm ▸ oneVec_mem_stdIntLatticeRat)⟩
end ConcreteWitnesses
end Module
