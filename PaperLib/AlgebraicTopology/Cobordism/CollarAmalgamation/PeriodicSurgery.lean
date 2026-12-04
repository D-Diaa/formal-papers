/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cobordism.CollarAmalgamation.Basic

/-!
# Cyclic Collar Surgery Closure and Periodic Collar Tiling Recognition

This module develops cyclic collar surgery closures $B^{\mathrm{cl}}$ identifying the incoming and
outgoing open collars of a collared self-cobordism $B \colon H \to H$, periodic orbit quotients
$X / \langle \tau^n \rangle$, $\mathbb{Z}$-periodic collar tilings (`IsPeriodicCollarTiling`), the
recognition theorem $(B_0^{\circ n})^{\mathrm{cl}} \xrightarrow{\sim} X / \langle \tau^n \rangle$
for all $n > 0$, and concrete cylinder witnesses on `Bool × ℝ`. All constructions and theorems are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.ClosureStep`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.closureSetoid`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosure`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosureMk`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosureDesc`: cyclic surgery
  closure $B^{\mathrm{cl}}$ of a self-cobordism and its universal descent map.
- `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordismIso.surgeryClosureHomeomorph`: induced
  homeomorphism $B_1^{\mathrm{cl}} \xrightarrow{\sim} B_2^{\mathrm{cl}}$ for a collar-preserving
  cobordism isomorphism.
- `PaperLib.AlgebraicTopology.Cobordism.periodicOrbitSetoid`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.mk`: periodic orbit quotient
  $X / \langle \tau^n \rangle$ of a self-homeomorphism $\tau \colon X \xrightarrow{\sim} X$.
- `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.shiftedCollar`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.shiftedSlice`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.multiSlice`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.baseCobordism`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.multiSliceCobordism`:
  $\mathbb{Z}$-periodic collar tilings and their associated base and multi-slice cobordisms.
- `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.iterCompIso`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.multiSliceClosureHomeomorph`,
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling.periodicSurgeryHomeomorph`: iterated
  amalgamation and periodic collar surgery recognition homeomorphisms.
- `PaperLib.AlgebraicTopology.Cobordism.realCylinderBaseCollar`,
  `PaperLib.AlgebraicTopology.Cobordism.realCylinderShift`: concrete cylinder base collar and unit
  vertical shift on `Bool × ℝ`.

## Main results

- `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.isQuotientMap_surgeryClosureMk`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.continuous_surgeryClosureMk`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surjective_surgeryClosureMk`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosure_ind`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosureMk_left_eq_right`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosureDesc_mk`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.surgeryClosureDesc_unique`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordism.continuous_surgeryClosureDesc`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordismIso.surgeryClosureHomeomorph_mk`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordismIso.surgeryClosureHomeomorph_refl`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordismIso.surgeryClosureHomeomorph_symm`,
  `PaperLib.AlgebraicTopology.Cobordism.CollaredCobordismIso.surgeryClosureHomeomorph_trans`
- `PaperLib.AlgebraicTopology.Cobordism.Homeomorph.zpow_add_apply`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.isQuotientMap_mk`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.continuous_mk`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.surjective_mk`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.ind`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.mk_zpow`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.mk_eq_mk_iff`,
  `PaperLib.AlgebraicTopology.Cobordism.PeriodicQuotient.isOpenMap_mk`
- `PaperLib.AlgebraicTopology.Cobordism.isPeriodicCollarTiling_iff` and the slice, openness,
  overlap, and recognition results in
  `PaperLib.AlgebraicTopology.Cobordism.IsPeriodicCollarTiling`: `shiftedCollar_apply`,
  `shiftedCollar_zero`, `shiftedCollar_one`, `shiftedCollar_add`, `range_shiftedCollar_add`,
  `mem_shiftedSlice_iff`, `shiftedSlice_zero`, `shiftedSlice_one`, `shiftedSlice_add`,
  `mem_multiSlice_iff`, `multiSlice_zero`, `multiSlice_one`, `multiSlice_succ`,
  `isOpen_baseSlice`, `range_baseCollar_subset`, `range_shiftedCollar_one_subset`,
  `iUnion_shiftedSlice`, `baseSlice_inter_shiftedSlice_one`, `mem_shiftedSlice_of_le_of_le`,
  `isOpen_shiftedSlice`, `isOpen_multiSlice`, `shiftedSlice_inter_succ`,
  `multiSlice_inter_shiftedSlice`, `range_baseCollar_subset_multiSlice`,
  `range_shiftedCollar_subset_multiSlice`, `multiSliceClosureHomeomorph_mk`
- `PaperLib.AlgebraicTopology.Cobordism.realCylinderBaseCollar_apply`,
  `PaperLib.AlgebraicTopology.Cobordism.realCylinderShift_apply`,
  `PaperLib.AlgebraicTopology.Cobordism.isPeriodicCollarTiling_realCylinder`,
  `PaperLib.AlgebraicTopology.Cobordism.not_isPeriodicCollarTiling_unitRealCylinder`,
  `PaperLib.AlgebraicTopology.Cobordism.exists_isPeriodicCollarTiling`,
  `PaperLib.AlgebraicTopology.Cobordism.exists_not_isPeriodicCollarTiling`

## References

* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ, Ch.
  2, §22, ISBN 0-13-181629-2.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  0 and Ch. 1, §1.3, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

cobordism, open collar, surgery closure, periodic quotient, collar tiling
-/

public section

namespace PaperLib.AlgebraicTopology.Cobordism

section PeriodicSurgery

universe u v

/-! ### Cyclic Collar Surgery Closure -/

namespace CollaredCobordism

/-- Elementary cyclic collar-closing relation $L(p) \sim_0 R(p)$ on $B \colon H \to H$. -/
inductive ClosureStep {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H) :
    B.carrier → B.carrier → Prop
  /-- Direct identification of corresponding left and right collar points. -/
  | glue (p : H × OpenUnitInterval) : ClosureStep B (B.leftCollar p) (B.rightCollar p)

/-- Equivalence setoid on `B.carrier` generated by `ClosureStep`. -/
def closureSetoid {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H) :
    Setoid B.carrier := Relation.EqvGen.setoid (ClosureStep B)

/-- Cyclic surgery closure $B^{\mathrm{cl}} = X / {\simeq_B}$ identifying $L(p)$ with $R(p)$. -/
def surgeryClosure {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H) : Type u :=
  Quotient (closureSetoid B)

/-- Quotient topology on `surgeryClosure`. -/
instance instTopologicalSpaceSurgeryClosure {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) : TopologicalSpace (surgeryClosure B) :=
  inferInstanceAs (TopologicalSpace (Quotient (closureSetoid B)))

/-- Canonical quotient map $X \to B^{\mathrm{cl}}$ onto `surgeryClosure`. -/
def surgeryClosureMk {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H) :
    B.carrier → surgeryClosure B := Quotient.mk (closureSetoid B)

/-- `surgeryClosureMk` is a quotient map. -/
theorem isQuotientMap_surgeryClosureMk {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) : Topology.IsQuotientMap (surgeryClosureMk B) :=
  isQuotientMap_quot_mk

/-- `surgeryClosureMk` is continuous. -/
@[fun_prop]
theorem continuous_surgeryClosureMk {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) : Continuous (surgeryClosureMk B) :=
  (isQuotientMap_surgeryClosureMk B).continuous

/-- `surgeryClosureMk` is surjective. -/
theorem surjective_surgeryClosureMk {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) : Function.Surjective (surgeryClosureMk B) :=
  Quotient.mk_surjective

/-- Induction principle on `surgeryClosure B`. -/
theorem surgeryClosure_ind {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H)
    {motive : surgeryClosure B → Prop}
    (h : ∀ x : B.carrier, motive (surgeryClosureMk B x)) (q : surgeryClosure B) : motive q :=
  Quotient.ind h q

/-- The surgery closure quotient identifies corresponding left and right collar points. -/
@[simp, grind =]
theorem surgeryClosureMk_left_eq_right {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) (p : H × OpenUnitInterval) :
    surgeryClosureMk B (B.leftCollar p) = surgeryClosureMk B (B.rightCollar p) :=
  Quotient.sound (.rel _ _ (.glue p))

/-- Universal descent out of `surgeryClosure` for maps equalizing $L$ and $R$. -/
def surgeryClosureDesc {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H)
    {Z : Type*} (f : B.carrier → Z)
    (hf : ∀ p : H × OpenUnitInterval, f (B.leftCollar p) = f (B.rightCollar p)) :
    surgeryClosure B → Z :=
  Quotient.lift f fun _ _ h ↦ by
    induction h with
    | rel _ _ hstep => rcases hstep with ⟨p⟩; exact hf p
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Evaluating `surgeryClosureDesc` on a quotient class recovers $f(x)$. -/
@[simp, grind =]
theorem surgeryClosureDesc_mk {H : Type u} [TopologicalSpace H] (B : _root_.CollaredCobordism H H)
    {Z : Type*} (f : B.carrier → Z)
    (hf : ∀ p : H × OpenUnitInterval, f (B.leftCollar p) = f (B.rightCollar p)) (x : B.carrier) :
    surgeryClosureDesc B f hf (surgeryClosureMk B x) = f x := by
  unfold surgeryClosureDesc surgeryClosureMk
  rfl

/-- Uniqueness of universal descent out of `surgeryClosure`. -/
theorem surgeryClosureDesc_unique {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) {Z : Type*} {f : B.carrier → Z}
    {hf : ∀ p : H × OpenUnitInterval, f (B.leftCollar p) = f (B.rightCollar p)}
    {g : surgeryClosure B → Z} (hg : ∀ x : B.carrier, g (surgeryClosureMk B x) = f x) :
    g = surgeryClosureDesc B f hf := by
  ext q
  induction q using surgeryClosure_ind B with
  | h x => exact (hg x).trans (surgeryClosureDesc_mk B f hf x).symm

/-- `surgeryClosureDesc` is continuous whenever $f$ is continuous. -/
@[fun_prop]
theorem continuous_surgeryClosureDesc {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) {Z : Type*} [TopologicalSpace Z] {f : B.carrier → Z}
    (hcont : Continuous f)
    (hf : ∀ p : H × OpenUnitInterval, f (B.leftCollar p) = f (B.rightCollar p)) :
    Continuous (surgeryClosureDesc B f hf) :=
  (isQuotientMap_surgeryClosureMk B).continuous_iff.mpr hcont

end CollaredCobordism

namespace CollaredCobordismIso

/-- Every collar-preserving isomorphism $B_1 \xrightarrow{\sim} B_2$ induces a homeomorphism
$B_1^{\mathrm{cl}} \xrightarrow{\sim} B_2^{\mathrm{cl}}$. -/
def surgeryClosureHomeomorph {H : Type u} [TopologicalSpace H]
    {B₁ B₂ : _root_.CollaredCobordism H H} (e : _root_.CollaredCobordismIso B₁ B₂) :
    CollaredCobordism.surgeryClosure B₁ ≃ₜ CollaredCobordism.surgeryClosure B₂ where
  toFun := CollaredCobordism.surgeryClosureDesc B₁
    (fun x ↦ CollaredCobordism.surgeryClosureMk B₂ (e.toHomeomorph x)) fun p ↦ by
      rw [e.leftCollar_comm p, e.rightCollar_comm p]
      exact CollaredCobordism.surgeryClosureMk_left_eq_right B₂ p
  invFun := CollaredCobordism.surgeryClosureDesc B₂
    (fun y ↦ CollaredCobordism.surgeryClosureMk B₁ (e.symm.toHomeomorph y)) fun p ↦ by
      rw [e.symm.leftCollar_comm p, e.symm.rightCollar_comm p]
      exact CollaredCobordism.surgeryClosureMk_left_eq_right B₁ p
  left_inv := Quotient.ind fun x ↦
    congrArg (CollaredCobordism.surgeryClosureMk B₁) (e.toHomeomorph.symm_apply_apply x)
  right_inv := Quotient.ind fun y ↦
    congrArg (CollaredCobordism.surgeryClosureMk B₂) (e.toHomeomorph.apply_symm_apply y)
  continuous_toFun := CollaredCobordism.continuous_surgeryClosureDesc B₁
    ((CollaredCobordism.continuous_surgeryClosureMk B₂).comp e.toHomeomorph.continuous) _
  continuous_invFun := CollaredCobordism.continuous_surgeryClosureDesc B₂
    ((CollaredCobordism.continuous_surgeryClosureMk B₁).comp e.toHomeomorph.continuous_symm) _

/-- Evaluating `surgeryClosureHomeomorph` on a quotient class applies $e$. -/
@[simp, grind =]
theorem surgeryClosureHomeomorph_mk {H : Type u} [TopologicalSpace H]
    {B₁ B₂ : _root_.CollaredCobordism H H} (e : _root_.CollaredCobordismIso B₁ B₂)
    (x : B₁.carrier) :
    surgeryClosureHomeomorph e (CollaredCobordism.surgeryClosureMk B₁ x) =
      CollaredCobordism.surgeryClosureMk B₂ (e.toHomeomorph x) := by
  unfold surgeryClosureHomeomorph
  rfl

/-- `surgeryClosureHomeomorph` sends the identity cobordism isomorphism to `Homeomorph.refl`. -/
@[simp]
theorem surgeryClosureHomeomorph_refl {H : Type u} [TopologicalSpace H]
    (B : _root_.CollaredCobordism H H) :
    surgeryClosureHomeomorph (_root_.CollaredCobordismIso.refl B) =
      Homeomorph.refl (CollaredCobordism.surgeryClosure B) := by
  ext q
  induction q using CollaredCobordism.surgeryClosure_ind B with
  | h x => rfl

/-- `surgeryClosureHomeomorph` commutes with taking inverses. -/
theorem surgeryClosureHomeomorph_symm {H : Type u} [TopologicalSpace H]
    {B₁ B₂ : _root_.CollaredCobordism H H} (e : _root_.CollaredCobordismIso B₁ B₂) :
    (surgeryClosureHomeomorph e).symm = surgeryClosureHomeomorph e.symm := by
  ext q
  induction q using CollaredCobordism.surgeryClosure_ind B₂ with
  | h y => rfl

/-- `surgeryClosureHomeomorph` respects composition of collar-preserving isomorphisms. -/
theorem surgeryClosureHomeomorph_trans {H : Type u} [TopologicalSpace H]
    {B₁ B₂ B₃ : _root_.CollaredCobordism H H} (e₁ : _root_.CollaredCobordismIso B₁ B₂)
    (e₂ : _root_.CollaredCobordismIso B₂ B₃) :
    (surgeryClosureHomeomorph e₁).trans (surgeryClosureHomeomorph e₂) =
      surgeryClosureHomeomorph (e₁.trans e₂) := by
  ext q
  induction q using CollaredCobordism.surgeryClosure_ind B₁ with
  | h x => rfl

end CollaredCobordismIso

/-! ### Periodic Orbit Quotients -/

/-- Group-power evaluation law $(\tau^{a + b})(x) = \tau^a(\tau^b(x))$ for homeomorphisms. -/
theorem Homeomorph.zpow_add_apply {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (a b : ℤ)
    (x : X) : (τ ^ (a + b)) x = (τ ^ a) ((τ ^ b) x) :=
  congrArg (fun g : X ≃ₜ X ↦ g x) (zpow_add τ a b)

/-- Equivalence setoid on $X$ identifying points in the same $\langle \tau^n \rangle$-orbit. -/
def periodicOrbitSetoid {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) : Setoid X where
  r x y := ∃ k : ℤ, (τ ^ (k * (n : ℤ))) x = y
  iseqv := ⟨fun x ↦ ⟨0, by simp⟩,
    fun {x y} ⟨k, hk⟩ ↦ ⟨-k, by
      have hz := Homeomorph.zpow_add_apply τ ((-k) * (n : ℤ)) (k * (n : ℤ)) x
      rw [show (-k) * (n : ℤ) + k * (n : ℤ) = 0 by ring, zpow_zero,
        _root_.Homeomorph.one_apply, hk] at hz
      exact hz.symm⟩,
    fun {x y z} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₂ + k₁, by
      rw [show (k₂ + k₁) * (n : ℤ) = k₂ * (n : ℤ) + k₁ * (n : ℤ) by ring,
        Homeomorph.zpow_add_apply, hk₁, hk₂]⟩⟩

/-- Periodic orbit quotient $X / \langle \tau^n \rangle$ by $x \sim_n y \iff \exists k \in
\mathbb{Z},\; \tau^{k n}(x) = y$. -/
def PeriodicQuotient {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) : Type u :=
  Quotient (periodicOrbitSetoid τ n)

namespace PeriodicQuotient

/-- Quotient topology on `PeriodicQuotient`. -/
instance instTopologicalSpace {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) :
    TopologicalSpace (PeriodicQuotient τ n) :=
  inferInstanceAs (TopologicalSpace (Quotient (periodicOrbitSetoid τ n)))

/-- Canonical orbit quotient projection $q_n \colon X \to X / \langle \tau^n \rangle$. -/
def mk {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) : X → PeriodicQuotient τ n :=
  Quotient.mk (periodicOrbitSetoid τ n)

/-- `PeriodicQuotient.mk` is a quotient map. -/
theorem isQuotientMap_mk {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) :
    Topology.IsQuotientMap (mk τ n) := isQuotientMap_quot_mk

/-- `PeriodicQuotient.mk` is continuous. -/
@[fun_prop]
theorem continuous_mk {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) :
    Continuous (mk τ n) :=
  (isQuotientMap_mk τ n).continuous

/-- `PeriodicQuotient.mk` is surjective. -/
theorem surjective_mk {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) :
    Function.Surjective (mk τ n) :=
  Quotient.mk_surjective

/-- Induction principle on `PeriodicQuotient τ n`. -/
theorem ind {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ)
    {motive : PeriodicQuotient τ n → Prop} (h : ∀ x : X, motive (mk τ n x))
    (q : PeriodicQuotient τ n) : motive q :=
  Quotient.ind h q

/-- The periodic orbit quotient projection is invariant under $\tau^{k n}$ for
$k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem mk_zpow {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) (k : ℤ) (x : X) :
    mk τ n ((τ ^ (k * (n : ℤ))) x) = mk τ n x :=
  (@Quotient.sound X (periodicOrbitSetoid τ n) _ _ ⟨k, rfl⟩).symm

/-- Orbit-equivalence characterization of equality in `PeriodicQuotient`. -/
theorem mk_eq_mk_iff {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) {x y : X} :
    mk τ n x = mk τ n y ↔ ∃ k : ℤ, (τ ^ (k * (n : ℤ))) x = y :=
  Quotient.eq

/-- For every $(\tau, n)$, the orbit quotient projection $q_n$ is an open map. -/
theorem isOpenMap_mk {X : Type u} [TopologicalSpace X] (τ : X ≃ₜ X) (n : ℕ) :
    IsOpenMap (mk τ n) := fun U hU ↦ by
  refine ((isQuotientMap_mk τ n).isCoinducing.isOpen_preimage (s := mk τ n '' U)).mp ?_
  convert isOpen_iUnion fun k : ℤ ↦ (τ ^ (k * (n : ℤ))).isOpenMap U hU using 1
  ext y
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  exact ⟨fun ⟨x, hxU, heq⟩ ↦ let ⟨k, hk⟩ := Quotient.exact heq; ⟨k, x, hxU, hk⟩,
    fun ⟨k, x, hxU, hy⟩ ↦ hy ▸ ⟨x, hxU, (mk_zpow τ n k x).symm⟩⟩

end PeriodicQuotient

/-! ### Periodic Collar Tilings and Recognition Theorem -/

/-- A triple $(\tau, C_0, U_0)$ forms a *$\mathbb{Z}$-periodic collar tiling* of $X$ over $H$ if
$U_0$ is open, $\mathrm{im}(C_0) \cup \mathrm{im}(\tau \circ C_0) \subseteq U_0$,
$\bigcup_{k \in \mathbb{Z}} \tau^k(U_0) = X$, $U_0 \cap \tau(U_0) = \mathrm{im}(\tau \circ C_0)$,
and $\{k \in \mathbb{Z} \mid x \in \tau^k(U_0)\}$ is order-convex for every $x \in X$. -/
def IsPeriodicCollarTiling {H : Type u} {X : Type v} [TopologicalSpace H] [TopologicalSpace X]
    (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (U₀ : Set X) : Prop :=
  IsOpen U₀ ∧ Set.range C₀ ⊆ U₀ ∧ Set.range (C₀.mapTarget τ) ⊆ U₀ ∧
    (⋃ k : ℤ, (τ ^ k) '' U₀) = Set.univ ∧ U₀ ∩ (τ '' U₀) = Set.range (C₀.mapTarget τ) ∧
    ∀ (x : X) {i j k : ℤ}, i ≤ j → j ≤ k →
      x ∈ (τ ^ i) '' U₀ → x ∈ (τ ^ k) '' U₀ → x ∈ (τ ^ j) '' U₀

/-- Characterization of `IsPeriodicCollarTiling` by its six defining tiling conditions. -/
theorem isPeriodicCollarTiling_iff {H : Type u} {X : Type v} [TopologicalSpace H]
    [TopologicalSpace X] (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (U₀ : Set X) :
    IsPeriodicCollarTiling τ C₀ U₀ ↔
      IsOpen U₀ ∧ Set.range C₀ ⊆ U₀ ∧ Set.range (C₀.mapTarget τ) ⊆ U₀ ∧
        (⋃ k : ℤ, (τ ^ k) '' U₀) = Set.univ ∧ U₀ ∩ (τ '' U₀) = Set.range (C₀.mapTarget τ) ∧
        ∀ (x : X) {i j k : ℤ}, i ≤ j → j ≤ k →
          x ∈ (τ ^ i) '' U₀ → x ∈ (τ ^ k) '' U₀ → x ∈ (τ ^ j) '' U₀ := Iff.rfl

namespace IsPeriodicCollarTiling

section TilingOperations

variable {H : Type u} {X : Type v} [TopologicalSpace H] [TopologicalSpace X]

/-- Shifted open collar $C_k = \tau^k \circ C_0$ at integer level $k \in \mathbb{Z}$. -/
def shiftedCollar (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (k : ℤ) : OpenCollar H X :=
  C₀.mapTarget (τ ^ k)

/-- Evaluation formula $C_k(p) = \tau^k(C_0(p))$ for the shifted collar at level $k$. -/
@[simp, grind =]
theorem shiftedCollar_apply (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (k : ℤ)
    (p : H × OpenUnitInterval) : shiftedCollar τ C₀ k p = (τ ^ k) (C₀ p) := by
  unfold shiftedCollar
  rfl

/-- At level $0$, the shifted collar `shiftedCollar τ C₀ 0` equals $C_0$. -/
@[simp, grind =]
theorem shiftedCollar_zero (τ : X ≃ₜ X) (C₀ : OpenCollar H X) :
    shiftedCollar τ C₀ 0 = C₀ := by
  ext p
  simp

/-- At level $1$, the shifted collar `shiftedCollar τ C₀ 1` equals $C_0$ postcomposed with
$\tau$. -/
@[simp, grind =]
theorem shiftedCollar_one (τ : X ≃ₜ X) (C₀ : OpenCollar H X) :
    shiftedCollar τ C₀ 1 = C₀.mapTarget τ := by
  ext p
  simp

/-- Shifting a collar by $a + b$ equals transporting the $b$-shifted collar by $\tau^a$. -/
theorem shiftedCollar_add (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (a b : ℤ) :
    shiftedCollar τ C₀ (a + b) = (shiftedCollar τ C₀ b).mapTarget (τ ^ a) := by
  ext p
  simp [Homeomorph.zpow_add_apply]

/-- Image transformation of `shiftedCollar` under an additive shift $a + b$. -/
theorem range_shiftedCollar_add (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (a b : ℤ) :
    Set.range (shiftedCollar τ C₀ (a + b)) = (τ ^ a) '' Set.range (shiftedCollar τ C₀ b) := by
  rw [shiftedCollar_add, OpenCollar.range_mapTarget]

/-- Shifted slice $U_k = \tau^k(U_0)$ at integer level $k \in \mathbb{Z}$. -/
def shiftedSlice (τ : X ≃ₜ X) (U₀ : Set X) (k : ℤ) : Set X := (τ ^ k) '' U₀

/-- Membership characterization $x \in U_k \iff x \in \tau^k(U_0)$ for a shifted slice. -/
@[simp, grind =]
theorem mem_shiftedSlice_iff {τ : X ≃ₜ X} {U₀ : Set X} {k : ℤ} {x : X} :
    x ∈ shiftedSlice τ U₀ k ↔ x ∈ (τ ^ k) '' U₀ := Iff.rfl

/-- At level $0$, the shifted slice `shiftedSlice τ U₀ 0` equals $U_0$. -/
theorem shiftedSlice_zero (τ : X ≃ₜ X) (U₀ : Set X) : shiftedSlice τ U₀ 0 = U₀ := by
  ext x
  simp [shiftedSlice]

/-- At level $1$, the shifted slice `shiftedSlice τ U₀ 1` equals $\tau(U_0)$. -/
theorem shiftedSlice_one (τ : X ≃ₜ X) (U₀ : Set X) : shiftedSlice τ U₀ 1 = τ '' U₀ := by
  simp [shiftedSlice]

/-- Shifting a slice by $a + b$ equals applying $\tau^a$ to the $b$-shifted slice. -/
theorem shiftedSlice_add (τ : X ≃ₜ X) (U₀ : Set X) (a b : ℤ) :
    shiftedSlice τ U₀ (a + b) = (τ ^ a) '' shiftedSlice τ U₀ b := by
  ext x
  simp only [shiftedSlice, Set.mem_image]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨(τ ^ b) u, ⟨u, hu, rfl⟩,
      (Homeomorph.zpow_add_apply τ a b u).symm.trans hx⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, hx⟩ ↦ ⟨u, hu, (Homeomorph.zpow_add_apply τ a b u).trans hx⟩⟩

/-- Multi-slice union $U_{[0, n)} = \bigcup_{j = 0}^{n - 1} U_j$. -/
def multiSlice (τ : X ≃ₜ X) (U₀ : Set X) (n : ℕ) : Set X :=
  ⋃ j : Fin n, shiftedSlice τ U₀ (j : ℤ)

/-- Membership characterization $x \in U_{[0, n)} \iff \exists j < n,\; x \in U_j$. -/
theorem mem_multiSlice_iff {τ : X ≃ₜ X} {U₀ : Set X} {n : ℕ} {x : X} :
    x ∈ multiSlice τ U₀ n ↔ ∃ j : Fin n, x ∈ shiftedSlice τ U₀ (j : ℤ) := Set.mem_iUnion

/-- The $0$-fold multi-slice `multiSlice τ U₀ 0` is empty. -/
@[simp]
theorem multiSlice_zero (τ : X ≃ₜ X) (U₀ : Set X) : multiSlice τ U₀ 0 = ∅ := by
  simp [multiSlice]

/-- The $1$-fold multi-slice `multiSlice τ U₀ 1` equals $U_0$. -/
@[simp]
theorem multiSlice_one (τ : X ≃ₜ X) (U₀ : Set X) : multiSlice τ U₀ 1 = U₀ := by
  ext x
  simp [mem_multiSlice_iff, shiftedSlice_zero]

/-- Recursive decomposition $U_{[0, m + 1)} = U_{[0, m)} \cup U_m$ for multi-slices. -/
theorem multiSlice_succ (τ : X ≃ₜ X) (U₀ : Set X) (m : ℕ) :
    multiSlice τ U₀ (m + 1) = multiSlice τ U₀ m ∪ shiftedSlice τ U₀ (m : ℤ) := by
  ext x
  simp only [mem_multiSlice_iff, Set.mem_union]
  refine ⟨fun ⟨⟨j, hj⟩, hx⟩ ↦ ?_, fun h ↦
    h.elim (fun ⟨⟨j, hj⟩, hx⟩ ↦ ⟨⟨j, Nat.lt_succ_of_lt hj⟩, hx⟩)
      fun hx ↦ ⟨⟨m, Nat.lt_succ_self m⟩, hx⟩⟩
  by_cases hjm : j < m
  · exact Or.inl ⟨⟨j, hjm⟩, hx⟩
  · have hjeq : j = m := by omega
    subst hjeq
    exact Or.inr hx

variable {τ : X ≃ₜ X} {C₀ : OpenCollar H X} {U₀ : Set X}

/-- The base slice $U_0$ of a periodic collar tiling is open. -/
theorem isOpen_baseSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) : IsOpen U₀ := hT.1

/-- The base collar image $\mathrm{im}(C_0)$ lies inside $U_0$. -/
theorem range_baseCollar_subset (hT : IsPeriodicCollarTiling τ C₀ U₀) : Set.range C₀ ⊆ U₀ := hT.2.1

/-- The unit-shifted collar image $\mathrm{im}(C_1)$ lies inside $U_0$. -/
theorem range_shiftedCollar_one_subset (hT : IsPeriodicCollarTiling τ C₀ U₀) :
    Set.range (shiftedCollar τ C₀ 1) ⊆ U₀ := by
  simpa using hT.2.2.1

/-- The $\mathbb{Z}$-translates $U_k = \tau^k(U_0)$ cover $X$. -/
theorem iUnion_shiftedSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) :
    (⋃ k : ℤ, shiftedSlice τ U₀ k) = Set.univ := hT.2.2.2.1

/-- Adjacent slices $U_0$ and $U_1$ intersect in $\mathrm{im}(C_1)$. -/
theorem baseSlice_inter_shiftedSlice_one (hT : IsPeriodicCollarTiling τ C₀ U₀) :
    U₀ ∩ shiftedSlice τ U₀ 1 = Set.range (shiftedCollar τ C₀ 1) := by
  simpa [shiftedSlice] using hT.2.2.2.2.1

/-- Order-convexity of $\{k \in \mathbb{Z} \mid x \in U_k\}$ for a periodic collar tiling. -/
theorem mem_shiftedSlice_of_le_of_le (hT : IsPeriodicCollarTiling τ C₀ U₀) (x : X) {i j k : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) (hxi : x ∈ shiftedSlice τ U₀ i) (hxk : x ∈ shiftedSlice τ U₀ k) :
    x ∈ shiftedSlice τ U₀ j := hT.2.2.2.2.2 x hij hjk hxi hxk

/-- Every shifted slice $U_k$ ($k \in \mathbb{Z}$) is open in $X$. -/
theorem isOpen_shiftedSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) (k : ℤ) :
    IsOpen (shiftedSlice τ U₀ k) := (τ ^ k).isOpenMap U₀ hT.isOpen_baseSlice

/-- Every finite multi-slice union $U_{[0, n)}$ is open in $X$. -/
theorem isOpen_multiSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ) :
    IsOpen (multiSlice τ U₀ n) := isOpen_iUnion fun j ↦ hT.isOpen_shiftedSlice (j : ℤ)

/-- Adjacent shifted slices $U_k$ and $U_{k+1}$ intersect in $\mathrm{im}(C_{k+1})$. -/
theorem shiftedSlice_inter_succ (hT : IsPeriodicCollarTiling τ C₀ U₀) (k : ℤ) :
    shiftedSlice τ U₀ k ∩ shiftedSlice τ U₀ (k + 1) = Set.range (shiftedCollar τ C₀ (k + 1)) := by
  rw [shiftedSlice, shiftedSlice_add, ← Set.image_inter (τ ^ k).injective,
    hT.baseSlice_inter_shiftedSlice_one, ← range_shiftedCollar_add]

/-- For $m > 0$, the multi-slice $U_{[0, m)}$ and next slice $U_m$ intersect in $\mathrm{im}(C_m)$.
-/
theorem multiSlice_inter_shiftedSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) {m : ℕ} (hm : 0 < m) :
    multiSlice τ U₀ m ∩ shiftedSlice τ U₀ (m : ℤ) = Set.range (shiftedCollar τ C₀ (m : ℤ)) := by
  have hm1 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_) fun x hx ↦ ?_
  · rcases mem_multiSlice_iff.mp hx₁ with ⟨⟨j, hj⟩, hxj⟩
    rw [← hm1, ← hT.shiftedSlice_inter_succ]
    exact ⟨hT.mem_shiftedSlice_of_le_of_le x (by omega) (by omega) hxj hx₂, by rwa [hm1]⟩
  · rw [← hm1, ← hT.shiftedSlice_inter_succ] at hx
    exact ⟨mem_multiSlice_iff.mpr ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, hx.1⟩, by
      have hx2 := hx.2; rwa [hm1] at hx2⟩

/-- For $n > 0$, $\mathrm{im}(C_0)$ is contained in $U_{[0, n)}$. -/
theorem range_baseCollar_subset_multiSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) {n : ℕ}
    (hn : 0 < n) : Set.range C₀ ⊆ multiSlice τ U₀ n := fun x hx ↦
  mem_multiSlice_iff.mpr ⟨⟨0, hn⟩, by simpa [shiftedSlice] using hT.range_baseCollar_subset hx⟩

/-- For $n > 0$, $\mathrm{im}(C_n)$ is contained in $U_{[0, n)}$. -/
theorem range_shiftedCollar_subset_multiSlice (hT : IsPeriodicCollarTiling τ C₀ U₀) {n : ℕ}
    (hn : 0 < n) : Set.range (shiftedCollar τ C₀ (n : ℤ)) ⊆ multiSlice τ U₀ n := fun x hx ↦ by
  have hm : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
  rw [← hm, ← hT.shiftedSlice_inter_succ] at hx
  exact mem_multiSlice_iff.mpr ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, hx.1⟩

end TilingOperations

section Recognition

variable {H X : Type u} [TopologicalSpace H] [TopologicalSpace X]
  {τ : X ≃ₜ X} {C₀ : OpenCollar H X} {U₀ : Set X}

/-- Base collared cobordism $B_0 = (U_0, C_0|^{U_0}, C_1|^{U_0})$ of a periodic collar tiling. -/
@[expose]
def baseCobordism (hT : IsPeriodicCollarTiling τ C₀ U₀) : _root_.CollaredCobordism H H :=
  _root_.CollaredCobordism.ofOpenSubspace U₀ hT.isOpen_baseSlice
    C₀ hT.range_baseCollar_subset (shiftedCollar τ C₀ 1) hT.range_shiftedCollar_one_subset

/-- Multi-slice collared cobordism $B_{[0, n)} = (U_{[0, n)}, C_0|^{U_{[0, n)}},
C_n|^{U_{[0, n)}})$ ($n > 0$). -/
@[expose]
def multiSliceCobordism (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ) (hn : 0 < n) :
    _root_.CollaredCobordism H H :=
  _root_.CollaredCobordism.ofOpenSubspace (multiSlice τ U₀ n) (hT.isOpen_multiSlice n)
    C₀ (hT.range_baseCollar_subset_multiSlice hn)
    (shiftedCollar τ C₀ (n : ℤ)) (hT.range_shiftedCollar_subset_multiSlice hn)

private noncomputable def iterCompIsoStep (hT : IsPeriodicCollarTiling τ C₀ U₀) {m : ℕ}
    (hm : 0 < m)
    (ih : _root_.CollaredCobordismIso (hT.baseCobordism.iterComp m)
      (hT.multiSliceCobordism m hm)) :
    _root_.CollaredCobordismIso ((hT.baseCobordism.iterComp m).comp hT.baseCobordism)
      (hT.multiSliceCobordism (m + 1) (Nat.succ_pos m)) := by
  -- Step 1: Decompose `U_{[0, m+1)}` as the open cover `U₁ ∪ U₂` with overlap `im(C_m)`.
  have hcov_sub := multiSlice_succ τ U₀ m
  have hinter := hT.multiSlice_inter_shiftedSlice hm
  have hW : IsOpen (multiSlice τ U₀ (m + 1)) := hT.isOpen_multiSlice (m + 1)
  let U₁ : Set (multiSlice τ U₀ (m + 1)) := Subtype.val ⁻¹' multiSlice τ U₀ m
  let U₂ : Set (multiSlice τ U₀ (m + 1)) := Subtype.val ⁻¹' shiftedSlice τ U₀ (m : ℤ)
  have hU₁ : IsOpen U₁ := (hT.isOpen_multiSlice m).preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := (hT.isOpen_shiftedSlice (m : ℤ)).preimage continuous_subtype_val
  have hcovW : U₁ ∪ U₂ = Set.univ := by
    ext ⟨x, hx⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hcov_sub.subset hx⟩
  let L_W := (hT.multiSliceCobordism (m + 1) (Nat.succ_pos m)).leftCollar
  let R_W := (hT.multiSliceCobordism (m + 1) (Nat.succ_pos m)).rightCollar
  have hM_sub : Set.range (shiftedCollar τ C₀ (m : ℤ)) ⊆ multiSlice τ U₀ (m + 1) := by
    rw [hcov_sub, ← hinter]
    exact Set.inter_subset_left.trans Set.subset_union_left
  let M_W := (shiftedCollar τ C₀ (m : ℤ)).codRestrict hW hM_sub
  have hLW : Set.range L_W ⊆ U₁ := by
    rintro _ ⟨p, rfl⟩
    exact hT.range_baseCollar_subset_multiSlice hm ⟨p, rfl⟩
  have hRW : Set.range R_W ⊆ U₂ := by
    rintro _ ⟨p, rfl⟩
    change (τ ^ ((m + 1 : ℕ) : ℤ)) (C₀ p) ∈ shiftedSlice τ U₀ (m : ℤ)
    refine ⟨shiftedCollar τ C₀ 1 p, hT.range_shiftedCollar_one_subset ⟨p, rfl⟩, ?_⟩
    rw [shiftedCollar_apply, Nat.cast_add, Nat.cast_one]
    exact (Homeomorph.zpow_add_apply τ (m : ℤ) 1 (C₀ p)).symm
  have hMW : Set.range M_W = U₁ ∩ U₂ := by
    ext ⟨x, hx⟩
    exact ⟨fun ⟨p, hp⟩ ↦ hinter.symm.subset ⟨p, congrArg Subtype.val hp⟩,
      fun hmem ↦ let ⟨p, hp⟩ := hinter.subset hmem; ⟨p, Subtype.ext hp⟩⟩
  -- Step 2: Identify the left open subpiece `U₁` with `B_{[0, m)}` and the right `U₂` with `B_0`.
  let eLeft : (hT.multiSliceCobordism m hm).carrier ≃ₜ U₁ :=
    ⟨⟨fun x ↦ ⟨⟨x.1, hcov_sub.symm.subset (Or.inl x.2)⟩, x.2⟩, fun y ↦ ⟨y.1.1, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _,
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
  let isoLeft : _root_.CollaredCobordismIso (hT.multiSliceCobordism m hm)
      (_root_.CollaredCobordism.ofOpenSubspace U₁ hU₁ L_W hLW M_W
        (hMW.subset.trans Set.inter_subset_left)) := ⟨eLeft, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hinvU₂ : ∀ y : U₂, (τ ^ (m : ℤ)).symm y.1.1 ∈ U₀ := fun y ↦ by
    rcases y.2 with ⟨u, hu, hy⟩
    rw [← hy, Homeomorph.symm_apply_apply]
    exact hu
  let eRight : hT.baseCobordism.carrier ≃ₜ U₂ :=
    ⟨⟨fun x ↦ ⟨⟨(τ ^ (m : ℤ)) x.1, hcov_sub.symm.subset (Or.inr ⟨x.1, x.2, rfl⟩)⟩,
        ⟨x.1, x.2, rfl⟩⟩,
      fun y ↦ ⟨(τ ^ (m : ℤ)).symm y.1.1, hinvU₂ y⟩,
      fun x ↦ Subtype.ext (Homeomorph.symm_apply_apply _ x.1),
      fun y ↦ Subtype.ext (Subtype.ext (Homeomorph.apply_symm_apply _ y.1.1))⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        ((τ ^ (m : ℤ)).continuous.comp continuous_subtype_val) _) _,
      Continuous.subtype_mk ((τ ^ (m : ℤ)).continuous_symm.comp
        (continuous_subtype_val.comp continuous_subtype_val)) hinvU₂⟩
  let isoRight : _root_.CollaredCobordismIso hT.baseCobordism
      (_root_.CollaredCobordism.ofOpenSubspace U₂ hU₂ M_W
        (hMW.subset.trans Set.inter_subset_right) R_W hRW) :=
    ⟨eRight, fun _ ↦ rfl, fun p ↦ Subtype.ext (Subtype.ext
      (Homeomorph.zpow_add_apply τ (m : ℤ) 1 (C₀ p)).symm)⟩
  -- Step 3: Glue the left and right identifications by subspace amalgamation recognition.
  exact ((ih.trans isoLeft).compCongr isoRight).trans
    (_root_.CollaredCobordism.subspaceCompIso hU₁ hU₂ hcovW L_W hLW M_W hMW R_W hRW)

/-- Canonical collar-preserving isomorphism $B_0^{\circ n} \xrightarrow{\sim} B_{[0, n)}$ ($n > 0$).
-/
noncomputable def iterCompIso (hT : IsPeriodicCollarTiling τ C₀ U₀) : ∀ (n : ℕ) (hn : 0 < n),
    _root_.CollaredCobordismIso (hT.baseCobordism.iterComp n) (hT.multiSliceCobordism n hn)
  | 0, hn => absurd hn (lt_irrefl 0)
  | 1, _ => (_root_.CollaredCobordism.idCompIso hT.baseCobordism).trans
      ⟨Homeomorph.setCongr (multiSlice_one τ U₀).symm,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  | n + 2, _ => iterCompIsoStep hT (Nat.succ_pos n) (iterCompIso hT (n + 1) (Nat.succ_pos n))

private lemma multiSliceClosure_compat (τ : X ≃ₜ X) (C₀ : OpenCollar H X) (U₀ : Set X)
    (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ) (hn : 0 < n) (p : H × OpenUnitInterval) :
    PeriodicQuotient.mk τ n ((hT.multiSliceCobordism n hn).leftCollar p).1 =
      PeriodicQuotient.mk τ n ((hT.multiSliceCobordism n hn).rightCollar p).1 := by
  have hm := PeriodicQuotient.mk_zpow τ n 1 (C₀ p)
  rw [one_mul] at hm
  exact hm.symm

private lemma multiSliceClosure_surjective (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) :
    Function.Surjective (CollaredCobordism.surgeryClosureDesc (hT.multiSliceCobordism n hn)
      (fun w ↦ PeriodicQuotient.mk τ n w.1) (multiSliceClosure_compat τ C₀ U₀ hT n hn)) :=
  PeriodicQuotient.ind τ n fun x ↦ by
    rcases Set.mem_iUnion.mp (hT.iUnion_shiftedSlice ▸ Set.mem_univ x) with ⟨k, u, hu, rfl⟩
    let r : ℤ := k % (n : ℤ)
    let d : ℤ := k / (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
    have hrn : r < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hr_cast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    let Bₙ := hT.multiSliceCobordism n hn
    let w : Bₙ.carrier := ⟨(τ ^ r) u, mem_multiSlice_iff.mpr
      ⟨⟨r.toNat, by omega⟩, u, hu, by change (τ ^ ((r.toNat : ℕ) : ℤ)) u = (τ ^ r) u; rw [hr_cast]⟩⟩
    refine ⟨CollaredCobordism.surgeryClosureMk Bₙ w, Quotient.sound ⟨d, ?_⟩⟩
    change (τ ^ (d * (n : ℤ))) ((τ ^ r) u) = (τ ^ k) u
    rw [(Int.ediv_mul_add_emod k (n : ℤ)).symm, Homeomorph.zpow_add_apply]

private lemma surgeryClosureMk_eq_of_zpow_nat_mul (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) :
    ∀ (m : ℕ) (w₁ w₂ : (hT.multiSliceCobordism n hn).carrier),
      (τ ^ ((m : ℤ) * (n : ℤ))) w₁.1 = w₂.1 →
      CollaredCobordism.surgeryClosureMk (hT.multiSliceCobordism n hn) w₁ =
        CollaredCobordism.surgeryClosureMk (hT.multiSliceCobordism n hn) w₂
  | 0, w₁, w₂, hw => by
      simp only [Nat.cast_zero, zero_mul, zpow_zero, Homeomorph.one_apply] at hw
      exact congrArg (CollaredCobordism.surgeryClosureMk _) (Subtype.ext hw)
  | m + 1, w₁, w₂, hw => by
      let Bₙ := hT.multiSliceCobordism n hn
      rcases mem_multiSlice_iff.mp w₁.2 with ⟨⟨r₁, hr₁⟩, u₁, hu₁, hw₁⟩
      rcases mem_multiSlice_iff.mp w₂.2 with ⟨⟨r₂, hr₂⟩, hx₂⟩
      have hw₂_shift : w₂.1 ∈ shiftedSlice τ U₀ ((r₁ : ℤ) + ((m + 1 : ℕ) : ℤ) * (n : ℤ)) :=
        ⟨u₁, hu₁, by
          rw [show (r₁ : ℤ) + ((m + 1 : ℕ) : ℤ) * (n : ℤ) =
            ((m + 1 : ℕ) : ℤ) * (n : ℤ) + (r₁ : ℤ) by ring,
            Homeomorph.zpow_add_apply, hw₁, hw]⟩
      have hpos_mn : (n : ℤ) ≤ (r₁ : ℤ) + ((m + 1 : ℕ) : ℤ) * (n : ℤ) := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by omega)
          (show (0 : ℤ) ≤ (n : ℤ) by omega)
        linarith
      have hw₂_n1 : w₂.1 ∈ shiftedSlice τ U₀ ((n - 1 : ℕ) : ℤ) :=
        hT.mem_shiftedSlice_of_le_of_le w₂.1 (by omega) (by omega) hx₂ hw₂_shift
      have hw₂_n : w₂.1 ∈ shiftedSlice τ U₀ (n : ℤ) :=
        hT.mem_shiftedSlice_of_le_of_le w₂.1 (by omega) hpos_mn hx₂ hw₂_shift
      have hm1 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      have hw₂_col : w₂.1 ∈ Set.range (shiftedCollar τ C₀ (n : ℤ)) := by
        rw [← hm1, ← hT.shiftedSlice_inter_succ]
        exact ⟨hw₂_n1, hm1.symm ▸ hw₂_n⟩
      rcases hw₂_col with ⟨p, hp⟩
      let w' : Bₙ.carrier := ⟨C₀ p, hT.range_baseCollar_subset_multiSlice hn ⟨p, rfl⟩⟩
      have hglue : CollaredCobordism.surgeryClosureMk Bₙ w' =
          CollaredCobordism.surgeryClosureMk Bₙ w₂ := by
        have hw2 : w₂ = Bₙ.rightCollar p := Subtype.ext hp.symm
        rw [show w' = Bₙ.leftCollar p from rfl, hw2]
        exact CollaredCobordism.surgeryClosureMk_left_eq_right Bₙ p
      refine (surgeryClosureMk_eq_of_zpow_nat_mul hT n hn m w₁ w'
        ((τ ^ (n : ℤ)).injective ?_)).trans hglue
      rw [← Homeomorph.zpow_add_apply,
        show (n : ℤ) + (m : ℤ) * (n : ℤ) = ((m + 1 : ℕ) : ℤ) * (n : ℤ) by push_cast; ring,
        hw, ← hp]
      rfl

private lemma multiSliceClosure_injective (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) :
    Function.Injective (CollaredCobordism.surgeryClosureDesc (hT.multiSliceCobordism n hn)
      (fun w ↦ PeriodicQuotient.mk τ n w.1) (multiSliceClosure_compat τ C₀ U₀ hT n hn)) := by
  let Bₙ := hT.multiSliceCobordism n hn
  intro q₁ q₂ heq
  induction q₁ using CollaredCobordism.surgeryClosure_ind Bₙ with | h w₁ =>
  induction q₂ using CollaredCobordism.surgeryClosure_ind Bₙ with | h w₂ =>
  rcases (PeriodicQuotient.mk_eq_mk_iff τ n).mp heq with ⟨k, hk⟩
  by_cases hk0 : 0 ≤ k
  · exact surgeryClosureMk_eq_of_zpow_nat_mul hT n hn k.toNat w₁ w₂
      (by simpa [Int.toNat_of_nonneg hk0] using hk)
  · have hneg : 0 ≤ -k := by omega
    refine (surgeryClosureMk_eq_of_zpow_nat_mul hT n hn (-k).toNat w₂ w₁ ?_).symm
    rw [Int.toNat_of_nonneg hneg, ← hk, ← Homeomorph.zpow_add_apply,
      show (-k) * (n : ℤ) + k * (n : ℤ) = 0 by ring, zpow_zero, Homeomorph.one_apply]

private lemma isOpenMap_multiSliceClosure (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) :
    IsOpenMap (CollaredCobordism.surgeryClosureDesc (hT.multiSliceCobordism n hn)
      (fun w ↦ PeriodicQuotient.mk τ n w.1) (multiSliceClosure_compat τ C₀ U₀ hT n hn)) := by
  let Bₙ := hT.multiSliceCobordism n hn
  let φ := CollaredCobordism.surgeryClosureDesc Bₙ
    (fun w ↦ PeriodicQuotient.mk τ n w.1) (multiSliceClosure_compat τ C₀ U₀ hT n hn)
  intro V hV
  have himg : φ '' V =
      PeriodicQuotient.mk τ n ''
        (Subtype.val '' (CollaredCobordism.surgeryClosureMk Bₙ ⁻¹' V)) := by
    ext q
    refine ⟨?_, fun ⟨_, ⟨w, hwV, rfl⟩, hq⟩ ↦
      hq ▸ ⟨CollaredCobordism.surgeryClosureMk Bₙ w, hwV, rfl⟩⟩
    rintro ⟨z, hzV, rfl⟩
    induction z using CollaredCobordism.surgeryClosure_ind Bₙ with
    | h w => exact ⟨w.1, ⟨w, hzV, rfl⟩, rfl⟩
  rw [himg]
  exact PeriodicQuotient.isOpenMap_mk τ n _
    ((hT.isOpen_multiSlice n).isOpenMap_subtype_val _
      (hV.preimage (CollaredCobordism.continuous_surgeryClosureMk Bₙ)))

/-- Canonical homeomorphism $B_{[0, n)}^{\mathrm{cl}} \xrightarrow{\sim} X / \langle \tau^n \rangle$
($n > 0$). -/
noncomputable def multiSliceClosureHomeomorph (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) :
    CollaredCobordism.surgeryClosure (hT.multiSliceCobordism n hn) ≃ₜ PeriodicQuotient τ n :=
  let Bₙ := hT.multiSliceCobordism n hn
  let φ := CollaredCobordism.surgeryClosureDesc Bₙ
    (fun w ↦ PeriodicQuotient.mk τ n w.1) (multiSliceClosure_compat τ C₀ U₀ hT n hn)
  have hcont : Continuous φ := CollaredCobordism.continuous_surgeryClosureDesc Bₙ
    ((PeriodicQuotient.continuous_mk τ n).comp continuous_subtype_val) _
  (Equiv.ofBijective φ
    ⟨multiSliceClosure_injective hT n hn,
      multiSliceClosure_surjective hT n hn⟩).toHomeomorphOfContinuousOpen
    hcont (isOpenMap_multiSliceClosure hT n hn)

/-- Evaluating `multiSliceClosureHomeomorph` on a surgery closure class recovers the periodic orbit
class. -/
@[simp, grind =]
theorem multiSliceClosureHomeomorph_mk (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) (w : (hT.multiSliceCobordism n hn).carrier) :
    hT.multiSliceClosureHomeomorph n hn
        (CollaredCobordism.surgeryClosureMk (hT.multiSliceCobordism n hn) w) =
      PeriodicQuotient.mk τ n w.1 := by
  unfold multiSliceClosureHomeomorph
  rfl

/-- Periodic collar surgery recognition theorem: $(B_0^{\circ n})^{\mathrm{cl}} \xrightarrow{\sim}
X / \langle \tau^n \rangle$ for all $n > 0$. -/
noncomputable def periodicSurgeryHomeomorph (hT : IsPeriodicCollarTiling τ C₀ U₀) (n : ℕ)
    (hn : 0 < n) :
    CollaredCobordism.surgeryClosure (hT.baseCobordism.iterComp n) ≃ₜ PeriodicQuotient τ n :=
  (CollaredCobordismIso.surgeryClosureHomeomorph (hT.iterCompIso n hn)).trans
    (hT.multiSliceClosureHomeomorph n hn)

end Recognition

end IsPeriodicCollarTiling

end PeriodicSurgery

/-! ### Concrete Cylinder Periodic-Tiling Witnesses on `Bool × ℝ` -/

section CylinderTilingWitnesses

/-- Base open collar `Bool × (0, 1) → Bool × ℝ` sending $(b, t) \mapsto (b, t)$. -/
def realCylinderBaseCollar : _root_.OpenCollar Bool (Bool × ℝ) :=
  ⟨fun p ↦ (p.1, (p.2 : ℝ)),
    Topology.IsOpenEmbedding.id.prodMap _root_.OpenUnitInterval.isOpenEmbedding_coe⟩

/-- Evaluation formula for the base open collar on `Bool × ℝ`. -/
@[simp, grind =]
theorem realCylinderBaseCollar_apply (p : Bool × OpenUnitInterval) :
    realCylinderBaseCollar p = (p.1, (p.2 : ℝ)) := by
  unfold realCylinderBaseCollar
  rfl

/-- Unit vertical shift homeomorphism $\tau(b, r) = (b, r + 1)$ on `Bool × ℝ`. -/
def realCylinderShift : (Bool × ℝ) ≃ₜ (Bool × ℝ) :=
  (Homeomorph.refl Bool).prodCongr (Homeomorph.addRight (1 : ℝ))

/-- Evaluation formula for the unit vertical shift homeomorphism on `Bool × ℝ`. -/
@[simp, grind =]
theorem realCylinderShift_apply (p : Bool × ℝ) :
    realCylinderShift p = (p.1, p.2 + 1) := by
  unfold realCylinderShift
  rfl

private lemma realCylinderShift_zpow_apply (k : ℤ) : ∀ p : Bool × ℝ,
    (realCylinderShift ^ k) p = (p.1, p.2 + (k : ℝ)) := by
  induction k using Int.induction_on with
  | zero => intro p; simp
  | succ m ih =>
      intro p
      rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, Homeomorph.zpow_add_apply, ih,
        zpow_one, realCylinderShift_apply]
      ext <;> [rfl; (push_cast; ring)]
  | pred m ih =>
      intro p
      apply realCylinderShift.injective
      have h1 : (realCylinderShift ^ (1 : ℤ)) ((realCylinderShift ^ (-(m : ℤ) - 1)) p) =
          (realCylinderShift ^ (-(m : ℤ))) p := by
        rw [← Homeomorph.zpow_add_apply, show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by ring]
      have hstep : realCylinderShift ((realCylinderShift ^ (-(m : ℤ) - 1)) p) =
          (realCylinderShift ^ (-(m : ℤ))) p := by
        simpa [zpow_one] using h1
      rw [hstep, ih, realCylinderShift_apply]
      ext <;> [rfl; (push_cast; ring)]

private lemma mem_realCylinderShift_slice_iff (k : ℤ) (p : Bool × ℝ) :
    p ∈ (realCylinderShift ^ k) '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 2) ↔
      (k : ℝ) < p.2 ∧ p.2 < (k : ℝ) + 2 := by
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_Ioo, true_and]
  exact ⟨fun ⟨⟨b, r⟩, ⟨hr0, hr2⟩, heq⟩ ↦ by
      rw [realCylinderShift_zpow_apply] at heq
      have hr : r + (k : ℝ) = p.2 := (Prod.mk.inj heq).2
      exact ⟨by linarith, by linarith⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨(p.1, p.2 - (k : ℝ)), ⟨by linarith, by linarith⟩, by
      rw [realCylinderShift_zpow_apply]; ext <;> simp⟩⟩

/-- On `Bool × ℝ`, `Set.univ ×ˢ Set.Ioo (0 : ℝ) 2` forms a $\mathbb{Z}$-periodic collar tiling. -/
theorem isPeriodicCollarTiling_realCylinder :
    IsPeriodicCollarTiling realCylinderShift realCylinderBaseCollar
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 2) := by
  refine ⟨isOpen_univ.prod isOpen_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨b, t⟩, rfl⟩
    simp only [realCylinderBaseCollar_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioo, true_and]
    exact ⟨t.2.1, by linarith [t.2.2]⟩
  · rintro _ ⟨⟨b, t⟩, rfl⟩
    simp only [OpenCollar.mapTarget_apply, realCylinderBaseCollar_apply, realCylinderShift_apply,
      Set.mem_prod, Set.mem_univ, Set.mem_Ioo, true_and]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · ext ⟨b, r⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_realCylinderShift_slice_iff]
    refine ⟨⌊r⌋ - 1, ?_, ?_⟩ <;> push_cast <;>
      linarith [Int.floor_le r, Int.lt_floor_add_one r]
  · ext ⟨b, r⟩
    have h1 : realCylinderShift '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 2) =
        (realCylinderShift ^ (1 : ℤ)) '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 2) := by simp
    rw [Set.mem_inter_iff, h1, mem_realCylinderShift_slice_iff 1, Set.mem_prod, Set.mem_Ioo,
      Int.cast_one, Set.mem_range]
    simp only [Set.mem_univ, true_and]
    refine ⟨fun ⟨⟨_, hr2⟩, ⟨hr1, _⟩⟩ ↦ ⟨(b, ⟨r - 1, ⟨by linarith, by linarith⟩⟩), ?_⟩,
      fun ⟨⟨b', t⟩, heq⟩ ↦ ?_⟩
    · simp only [OpenCollar.mapTarget_apply, realCylinderBaseCollar_apply, realCylinderShift_apply]
      ext <;> simp
    · simp only [OpenCollar.mapTarget_apply, realCylinderBaseCollar_apply,
        realCylinderShift_apply] at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  · intro p i j k hij hjk hpi hpk
    rw [mem_realCylinderShift_slice_iff] at hpi hpk ⊢
    have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    exact ⟨by linarith [hpk.1], by linarith [hpi.2]⟩

/-- On `Bool × ℝ`, `Set.univ ×ˢ Set.Ioo (0 : ℝ) 1` does not form a $\mathbb{Z}$-periodic collar
tiling. -/
theorem not_isPeriodicCollarTiling_unitRealCylinder :
    ¬ IsPeriodicCollarTiling realCylinderShift realCylinderBaseCollar
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  intro hT
  have hmem : (false, (1 : ℝ)) ∈ ⋃ k : ℤ, (realCylinderShift ^ k) ''
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := hT.iUnion_shiftedSlice ▸ Set.mem_univ _
  rcases Set.mem_iUnion.mp hmem with ⟨k, ⟨b, r⟩, ⟨_, hr0, hr1⟩, heq⟩
  rw [realCylinderShift_zpow_apply] at heq
  have hr : r + (k : ℝ) = 1 := (Prod.mk.inj heq).2
  have hk0 : (0 : ℤ) < 1 - k := by exact_mod_cast (show (0 : ℝ) < 1 - (k : ℝ) by linarith)
  have hk1 : 1 - k < (1 : ℤ) := by exact_mod_cast (show 1 - (k : ℝ) < 1 by linarith)
  omega

/-- Positive satisfiability witness for `IsPeriodicCollarTiling` on `Bool × ℝ`. -/
theorem exists_isPeriodicCollarTiling :
    ∃ U₀ : Set (Bool × ℝ), IsPeriodicCollarTiling realCylinderShift realCylinderBaseCollar U₀ :=
  ⟨Set.univ ×ˢ Set.Ioo (0 : ℝ) 2, isPeriodicCollarTiling_realCylinder⟩

/-- Negative witness showing `IsPeriodicCollarTiling` is non-tautological on `Bool × ℝ`. -/
theorem exists_not_isPeriodicCollarTiling :
    ∃ U₀ : Set (Bool × ℝ), ¬ IsPeriodicCollarTiling realCylinderShift realCylinderBaseCollar U₀ :=
  ⟨Set.univ ×ˢ Set.Ioo (0 : ℝ) 1, not_isPeriodicCollarTiling_unitRealCylinder⟩

-- Sanity check: the recognition theorem yields a concrete surgery closure homeomorphism on
-- `Bool × ℝ` for every positive period `n`.
example (n : ℕ) (hn : 0 < n) :
    Nonempty (CollaredCobordism.surgeryClosure
        (isPeriodicCollarTiling_realCylinder.baseCobordism.iterComp n) ≃ₜ
      PeriodicQuotient realCylinderShift n) :=
  ⟨isPeriodicCollarTiling_realCylinder.periodicSurgeryHomeomorph n hn⟩

end CylinderTilingWitnesses

end PaperLib.AlgebraicTopology.Cobordism

end
