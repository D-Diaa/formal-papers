module

public import PaperLib.Order.Lattice.MacNeilleCompletion
public import PaperLib.Order.Lattice.ResiduatedLattice
public import PaperLib.Order.Lattice.ResiduatedNucleus
public import Mathlib.Order.Closure
public import Mathlib.Order.CompleteLattice.Defs

import Mathlib.Order.GaloisConnection.Basic

/-!
# Residuated Frames, Dual Residuated Lattices, and Analytic Quasiequations

Nuclear residuated frames $\mathbf{W} = \langle W, W', N, \cdot, 1, \backslash', /' \rangle$
(Galatos–Jipsen 2013), polarity Galois connections and nuclei, dual complete residuated lattices
$\mathbf{W}^+$, the Galatos–Jipsen / Ciabattoni–Galatos–Terui correspondence for analytic
quasiequations, and the MacNeille residuated frame of a residuated lattice under standard Lean
axioms.

## Main declarations

- `Order.ResiduatedFrame`, `Order.ResiduatedFrame.ofExists`: nuclear residuated frames and
  `Classical.choose` constructor from existential residuals.
- `Order.ResiduatedFrame.rightPolar`, `Order.ResiduatedFrame.leftPolar`,
  `Order.ResiduatedFrame.closure`, `Order.ResiduatedFrame.closureOperator`,
  `Order.ResiduatedFrame.setMul`, `Order.ResiduatedFrame.closure_setMul`: polarity Galois
  connection, closure operator, and nucleus property.
- `Order.ResiduatedFrame.DualAlgebra`,
  `Order.ResiduatedFrame.DualAlgebra.instCompleteLattice`,
  `Order.ResiduatedFrame.DualAlgebra.instResiduatedLattice`,
  `Order.ResiduatedFrame.DualAlgebra.principal`: dual complete residuated lattice $\mathbf{W}^+$
  (Galatos–Jipsen 2013).
- `Order.AnalyticQuasiequation`, `Order.AnalyticQuasiequation.evalWord`,
  `Order.ResiduatedFrame.SatisfiesAnalyticQE`, `ResiduatedLattice.SatisfiesAnalyticQE`,
  `Order.ResiduatedFrame.satisfiesAnalyticQE_dualAlgebra_iff`: analytic quasiequations and the
  Ciabattoni–Galatos–Terui / Galatos–Jipsen transfer theorem.
- `Order.ResiduatedFrame.macNeilleFrame`, `Order.ResiduatedFrame.macNeilleDualOrderIso`,
  `Order.ResiduatedFrame.dualAlgebra_macNeilleFrame_satisfiesAnalyticQE_iff`,
  `Order.ResiduatedFrame.subsetFrame`, `Order.ResiduatedFrame.exists_separating_analyticQE_witness`:
  MacNeille residuated frames, Dedekind cut isomorphism, and separating witnesses.
-/

@[expose] public section

universe u v

namespace Order

/-- A *residuated frame* $\mathbf{W} = \langle W, W', N, \cdot, 1, \backslash', /' \rangle$
consists of a monoid $\langle W; \cdot, 1 \rangle$, a co-carrier $W'$, a polarity relation
$N \subseteq W \times W'$, and nuclear residuals $\backslash' : W \times W' \to W'$ and
$/' : W' \times W \to W'$ satisfying $(x \cdot y) \mathrel{N} z \iff x \mathrel{N} (z /' y)$ and
$(x \cdot y) \mathrel{N} z \iff y \mathrel{N} (x \backslash' z)$. -/
structure ResiduatedFrame where
  /-- Primary element carrier $W$ of the residuated frame. -/
  Carrier : Type u
  /-- Co-carrier $W'$ of the residuated frame. -/
  CoCarrier : Type v
  /-- Polarity relation $N \subseteq W \times W'$. -/
  relSet : Set (Carrier × CoCarrier)
  /-- Monoidal multiplication on `Carrier`. -/
  mul : Carrier → Carrier → Carrier
  /-- Monoidal identity on `Carrier`. -/
  one : Carrier
  /-- Associativity of `mul`. -/
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)
  /-- Left unit law for `mul`. -/
  one_mul : ∀ x : Carrier, mul one x = x
  /-- Right unit law for `mul`. -/
  mul_one : ∀ x : Carrier, mul x one = x
  /-- Left nuclear residual $x \backslash' z \in W'$. -/
  ldiv' : Carrier → CoCarrier → CoCarrier
  /-- Right nuclear residual $z /' y \in W'$. -/
  rdiv' : CoCarrier → Carrier → CoCarrier
  /-- Right nuclear residuation: $(x \cdot y) \mathrel{N} z \iff x \mathrel{N} (z /' y)$. -/
  mul_rel_iff_rdiv :
    ∀ (x y : Carrier) (z : CoCarrier), (mul x y, z) ∈ relSet ↔ (x, rdiv' z y) ∈ relSet
  /-- Left nuclear residuation:
  $(x \cdot y) \mathrel{N} z \iff y \mathrel{N} (x \backslash' z)$. -/
  mul_rel_iff_ldiv :
    ∀ (x y : Carrier) (z : CoCarrier), (mul x y, z) ∈ relSet ↔ (y, ldiv' x z) ∈ relSet

namespace ResiduatedFrame

/-- Polarity relation $x \mathrel{N} z$ of a residuated frame. -/
def rel (W : ResiduatedFrame.{u, v}) (x : W.Carrier) (z : W.CoCarrier) : Prop :=
  (x, z) ∈ W.relSet

/-- Construct a `ResiduatedFrame` via `Classical.choose` from existential residuals. -/
noncomputable def ofExists {W : Type u} {W' : Type v} (rel : W → W' → Prop)
    (mul : W → W → W) (one : W)
    (mul_assoc : ∀ x y z : W, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x : W, mul one x = x) (mul_one : ∀ x : W, mul x one = x)
    (h_rdiv : ∀ (y : W) (z : W'), ∃ z' : W', ∀ x : W, rel (mul x y) z ↔ rel x z')
    (h_ldiv : ∀ (x : W) (z : W'), ∃ z' : W', ∀ y : W, rel (mul x y) z ↔ rel y z') :
    ResiduatedFrame.{u, v} where
  Carrier := W; CoCarrier := W'; relSet := {p : W × W' | rel p.1 p.2}
  mul := mul; one := one
  mul_assoc := mul_assoc; one_mul := one_mul; mul_one := mul_one
  ldiv' x z := Classical.choose (h_ldiv x z); rdiv' z y := Classical.choose (h_rdiv y z)
  mul_rel_iff_rdiv x y z := Classical.choose_spec (h_rdiv y z) x
  mul_rel_iff_ldiv x y z := Classical.choose_spec (h_ldiv x z) y

/-- Right polar $X^\triangleright = \{z \in W' \mid \forall x \in X,\, x \mathrel{N} z\}$. -/
def rightPolar (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) : Set W.CoCarrier :=
  {z : W.CoCarrier | ∀ x ∈ X, W.rel x z}

/-- Membership criterion for `ResiduatedFrame.rightPolar`. -/
@[simp, grind =] lemma mem_rightPolar_iff {W : ResiduatedFrame.{u, v}} {X : Set W.Carrier}
    {z : W.CoCarrier} : z ∈ W.rightPolar X ↔ ∀ x ∈ X, W.rel x z := Iff.rfl

/-- Left polar $Y^\triangleleft = \{x \in W \mid \forall z \in Y,\, x \mathrel{N} z\}$. -/
def leftPolar (W : ResiduatedFrame.{u, v}) (Y : Set W.CoCarrier) : Set W.Carrier :=
  {x : W.Carrier | ∀ z ∈ Y, W.rel x z}

/-- Membership criterion for `ResiduatedFrame.leftPolar`. -/
@[simp, grind =] lemma mem_leftPolar_iff {W : ResiduatedFrame.{u, v}} {Y : Set W.CoCarrier}
    {x : W.Carrier} : x ∈ W.leftPolar Y ↔ ∀ z ∈ Y, W.rel x z := Iff.rfl

/-- Polarity Galois equivalence:
$Y \subseteq X^\triangleright \iff X \subseteq Y^\triangleleft$. -/
theorem subset_rightPolar_iff_subset_leftPolar (W : ResiduatedFrame.{u, v})
    (X : Set W.Carrier) (Y : Set W.CoCarrier) : Y ⊆ W.rightPolar X ↔ X ⊆ W.leftPolar Y :=
  ⟨fun h _ hx _ hz ↦ h hz _ hx, fun h _ hz _ hx ↦ h hx _ hz⟩

/-- Galois connection $(({-}^\triangleright)^\partial, ({-}^\triangleleft)^\partial)$ between
$\mathcal{P}(W)$ and $\mathcal{P}(W')^\partial$. -/
theorem galoisConnection_polar (W : ResiduatedFrame.{u, v}) :
    GaloisConnection (OrderDual.toDual ∘ W.rightPolar) (W.leftPolar ∘ OrderDual.ofDual) :=
  fun _ _ ↦ W.subset_rightPolar_iff_subset_leftPolar _ _

/-- Polar closure operator $\gamma(X) = (X^\triangleright)^\triangleleft$ on subsets of `W`. -/
def closure (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) : Set W.Carrier :=
  W.leftPolar (W.rightPolar X)

/-- Membership criterion for `ResiduatedFrame.closure`. -/
@[simp, grind =] lemma mem_closure_iff {W : ResiduatedFrame.{u, v}} {X : Set W.Carrier}
    {x : W.Carrier} :
    x ∈ W.closure X ↔ ∀ z : W.CoCarrier, (∀ y ∈ X, W.rel y z) → W.rel x z := Iff.rfl

/-- Extensiveness of `W.closure`: $X \subseteq \gamma(X)$. -/
lemma subset_closure (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) : X ⊆ W.closure X :=
  W.galoisConnection_polar.le_u_l X

/-- Monotonicity of `W.closure`: $X \subseteq Y \implies \gamma(X) \subseteq \gamma(Y)$. -/
lemma closure_mono (W : ResiduatedFrame.{u, v}) {X Y : Set W.Carrier} (h : X ⊆ Y) :
    W.closure X ⊆ W.closure Y :=
  W.galoisConnection_polar.monotone_u (W.galoisConnection_polar.monotone_l h)

/-- Idempotence of `W.closure`: $\gamma(\gamma(X)) = \gamma(X)$. -/
@[simp] lemma closure_closure (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) :
    W.closure (W.closure X) = W.closure X :=
  Set.Subset.antisymm (W.galoisConnection_polar.monotone_u fun _ hz _ hx ↦ hx _ hz)
    (W.subset_closure (W.closure X))

/-- Every left polar $Y^\triangleleft$ is fixed by `W.closure`. -/
@[simp] lemma closure_leftPolar (W : ResiduatedFrame.{u, v}) (Y : Set W.CoCarrier) :
    W.closure (W.leftPolar Y) = W.leftPolar Y :=
  Set.Subset.antisymm (W.galoisConnection_polar.monotone_u fun _ hz _ hx ↦ hx _ hz)
    (W.subset_closure (W.leftPolar Y))

/-- Right polar invariance under closure: $\gamma(X)^\triangleright = X^\triangleright$. -/
@[simp] lemma rightPolar_closure (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) :
    W.rightPolar (W.closure X) = W.rightPolar X := W.galoisConnection_polar.l_u_l_eq_l X

/-- Minimality of closure into a closed set: $\gamma(Y) = Y \implies (\gamma(X) \subseteq Y \iff
X \subseteq Y)$. -/
lemma closure_subset_iff {W : ResiduatedFrame.{u, v}} {X Y : Set W.Carrier}
    (hY : W.closure Y = Y) : W.closure X ⊆ Y ↔ X ⊆ Y :=
  ⟨fun h ↦ (W.subset_closure X).trans h, fun h ↦ hY ▸ W.closure_mono h⟩

/-- Bundled `ClosureOperator (Set W.Carrier)` induced by `ResiduatedFrame.closure`. -/
def closureOperator (W : ResiduatedFrame.{u, v}) : ClosureOperator (Set W.Carrier) where
  toFun := W.closure; monotone' _ _ h := W.closure_mono h
  le_closure' := W.subset_closure; idempotent' := W.closure_closure

/-- Pointwise evaluation of `ResiduatedFrame.closureOperator`. -/
@[simp, grind =] lemma closureOperator_apply (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) :
    W.closureOperator X = W.closure X := rfl

/-- Closedness predicate characterization for `ResiduatedFrame.closureOperator`. -/
@[simp, grind =] lemma isClosed_closureOperator_iff (W : ResiduatedFrame.{u, v})
    (X : Set W.Carrier) : W.closureOperator.IsClosed X ↔ W.closure X = X := Iff.rfl

/-- `ResiduatedFrame.closure` satisfies `ResiduatedLattice.IsClosureOperator`. -/
lemma isClosureOperator_closure (W : ResiduatedFrame.{u, v}) :
    ResiduatedLattice.IsClosureOperator W.closure := W.closureOperator.isClosureOperator

/-- Complex multiplication $X \cdot Y = \{x \cdot y \mid x \in X,\, y \in Y\}$. -/
def setMul (W : ResiduatedFrame.{u, v}) (X Y : Set W.Carrier) : Set W.Carrier :=
  {w : W.Carrier | ∃ x ∈ X, ∃ y ∈ Y, W.mul x y = w}

/-- Membership criterion for `ResiduatedFrame.setMul`. -/
@[simp, grind =] lemma mem_setMul_iff {W : ResiduatedFrame.{u, v}} {X Y : Set W.Carrier}
    {w : W.Carrier} : w ∈ W.setMul X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, W.mul x y = w := Iff.rfl

private lemma setMul_mono (W : ResiduatedFrame.{u, v}) {X₁ X₂ Y₁ Y₂ : Set W.Carrier}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) : W.setMul X₁ Y₁ ⊆ W.setMul X₂ Y₂ :=
  fun _ ⟨x, hx, y, hy, hw⟩ ↦ ⟨x, hX hx, y, hY hy, hw⟩

private lemma setMul_assoc (W : ResiduatedFrame.{u, v}) (X Y Z : Set W.Carrier) :
    W.setMul (W.setMul X Y) Z = W.setMul X (W.setMul Y Z) :=
  Set.Subset.antisymm
    (by rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
        exact ⟨x, hx, W.mul y z, ⟨y, hy, z, hz, rfl⟩, (W.mul_assoc x y z).symm⟩)
    (by rintro _ ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
        exact ⟨W.mul x y, ⟨x, hx, y, hy, rfl⟩, z, hz, W.mul_assoc x y z⟩)

private lemma singleton_one_setMul (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) :
    W.setMul {W.one} X = X :=
  Set.Subset.antisymm (by rintro _ ⟨_, rfl, y, hy, rfl⟩; simpa [W.one_mul] using hy)
    fun w hw ↦ ⟨W.one, rfl, w, hw, W.one_mul w⟩

private lemma setMul_singleton_one (W : ResiduatedFrame.{u, v}) (X : Set W.Carrier) :
    W.setMul X {W.one} = X :=
  Set.Subset.antisymm (by rintro _ ⟨x, hx, _, rfl, rfl⟩; simpa [W.mul_one] using hx)
    fun w hw ↦ ⟨w, hw, W.one, rfl, W.mul_one w⟩

/-- Submultiplicativity of polar closure:
$\gamma(X) \cdot \gamma(Y) \subseteq \gamma(X \cdot Y)$. -/
theorem setMul_closure_subset (W : ResiduatedFrame.{u, v}) (X Y : Set W.Carrier) :
    W.setMul (W.closure X) (W.closure Y) ⊆ W.closure (W.setMul X Y) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ z hz
  refine (W.mul_rel_iff_rdiv x y z).mpr (hx (W.rdiv' z y) fun a ha ↦ ?_)
  refine (W.mul_rel_iff_rdiv a y z).mp ((W.mul_rel_iff_ldiv a y z).mpr ?_)
  refine hy (W.ldiv' a z) fun b hb ↦ (W.mul_rel_iff_ldiv a b z).mp ?_
  exact hz (W.mul a b) ⟨a, ha, b, hb, rfl⟩

/-- Left nuclear absorption: $\gamma(\gamma(X) \cdot Y) = \gamma(X \cdot Y)$. -/
theorem closure_setMul_left (W : ResiduatedFrame.{u, v}) (X Y : Set W.Carrier) :
    W.closure (W.setMul (W.closure X) Y) = W.closure (W.setMul X Y) :=
  Set.Subset.antisymm
    ((W.closure_mono (W.setMul_mono le_rfl (W.subset_closure Y))).trans
      ((W.closure_mono (W.setMul_closure_subset X Y)).trans (W.closure_closure _).le))
    (W.closure_mono (W.setMul_mono (W.subset_closure X) le_rfl))

/-- Right nuclear absorption: $\gamma(X \cdot \gamma(Y)) = \gamma(X \cdot Y)$. -/
theorem closure_setMul_right (W : ResiduatedFrame.{u, v}) (X Y : Set W.Carrier) :
    W.closure (W.setMul X (W.closure Y)) = W.closure (W.setMul X Y) :=
  Set.Subset.antisymm
    ((W.closure_mono (W.setMul_mono (W.subset_closure X) le_rfl)).trans
      ((W.closure_mono (W.setMul_closure_subset X Y)).trans (W.closure_closure _).le))
    (W.closure_mono (W.setMul_mono le_rfl (W.subset_closure Y)))

/-- **Nucleus property of polar closure**:
$\gamma(\gamma(X) \cdot \gamma(Y)) = \gamma(X \cdot Y)$. -/
@[simp] theorem closure_setMul (W : ResiduatedFrame.{u, v}) (X Y : Set W.Carrier) :
    W.closure (W.setMul (W.closure X) (W.closure Y)) = W.closure (W.setMul X Y) := by
  rw [W.closure_setMul_left, W.closure_setMul_right]

/-- The *dual residuated lattice* $\mathbf{W}^+$ of a residuated frame $\mathbf{W}$, consisting
of all polar-closed subsets $X = (X^\triangleright)^\triangleleft \subseteq W$. -/
structure DualAlgebra (W : ResiduatedFrame.{u, v}) : Type u where
  /-- Underlying polar-closed subset of `W.Carrier`. -/
  carrier : Set W.Carrier
  /-- Closure invariance proof $W.\mathrm{closure}\;\mathrm{carrier} = \mathrm{carrier}$. -/
  closed : W.closure carrier = carrier

namespace DualAlgebra

/-- Two elements of `DualAlgebra W` are equal iff their underlying subsets coincide. -/
@[ext] lemma ext {W : ResiduatedFrame.{u, v}} {X Y : DualAlgebra W} (h : X.carrier = Y.carrier) :
    X = Y := by cases X; cases Y; cases h; rfl

/-- `SetLike` instance identifying each element of `DualAlgebra W` with its underlying set. -/
instance instSetLike (W : ResiduatedFrame.{u, v}) : SetLike (DualAlgebra W) W.Carrier where
  coe := carrier; coe_injective _ _ h := ext h

/-- Coercion of `DualAlgebra.mk s hs` to `Set W.Carrier` is `s`. -/
@[simp, grind =] lemma coe_mk {W : ResiduatedFrame.{u, v}} (s : Set W.Carrier)
    (hs : W.closure s = s) : ((⟨s, hs⟩ : DualAlgebra W) : Set W.Carrier) = s := rfl

/-- Membership in `DualAlgebra.mk s hs` coincides with membership in `s`. -/
@[simp, grind =] lemma mem_mk {W : ResiduatedFrame.{u, v}} {s : Set W.Carrier}
    {hs : W.closure s = s} {x : W.Carrier} : x ∈ (⟨s, hs⟩ : DualAlgebra W) ↔ x ∈ s := Iff.rfl

/-- Every element of `DualAlgebra W` is fixed under `W.closure`. -/
@[simp] lemma closure_coe {W : ResiduatedFrame.{u, v}} (X : DualAlgebra W) :
    W.closure (X : Set W.Carrier) = X := X.closed

/-- Complete lattice structure on `DualAlgebra W` ordered by subset inclusion. -/
@[instance_reducible]
instance instCompleteLattice (W : ResiduatedFrame.{u, v}) : CompleteLattice (DualAlgebra W) where
  le X Y := (X : Set W.Carrier) ⊆ Y
  lt X Y := (X : Set W.Carrier) ⊆ Y ∧ ¬ (Y : Set W.Carrier) ⊆ X
  le_refl _ _ h := h; le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl; le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup X Y := ⟨W.closure ((X : Set W.Carrier) ∪ Y), W.closure_closure _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (W.subset_closure _)
  le_sup_right _ _ := Set.subset_union_right.trans (W.subset_closure _)
  sup_le _ _ Z hX hY := (W.closure_subset_iff Z.closure_coe).mpr (Set.union_subset hX hY)
  inf X Y := ⟨(X : Set W.Carrier) ∩ Y, Set.Subset.antisymm
    (Set.subset_inter ((W.closure_mono Set.inter_subset_left).trans X.closure_coe.le)
      ((W.closure_mono Set.inter_subset_right).trans Y.closure_coe.le)) (W.subset_closure _)⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup S := ⟨W.closure (⋃ X ∈ S, (X : Set W.Carrier)), W.closure_closure _⟩
  isLUB_sSup _ := ⟨fun _ hX ↦ (Set.subset_biUnion_of_mem hX).trans (W.subset_closure _),
    fun Z hZ ↦ (W.closure_subset_iff Z.closure_coe).mpr (Set.iUnion₂_subset hZ)⟩
  sInf S := ⟨⋂ X ∈ S, (X : Set W.Carrier), Set.Subset.antisymm
    (Set.subset_iInter₂ fun X hX ↦ (W.closure_mono (Set.biInter_subset_of_mem hX)).trans
      X.closure_coe.le) (W.subset_closure _)⟩
  isGLB_sInf _ := ⟨fun _ hX ↦ Set.biInter_subset_of_mem hX, fun _ hL ↦ Set.subset_iInter₂ hL⟩
  top := ⟨Set.univ, Set.Subset.antisymm (Set.subset_univ _) (W.subset_closure _)⟩
  le_top _ := Set.subset_univ _
  bot := ⟨W.closure ∅, W.closure_closure ∅⟩
  bot_le X := (W.closure_subset_iff X.closure_coe).mpr (Set.empty_subset _)

/-- Residuated lattice structure on `DualAlgebra W` (Galatos–Jipsen 2013), sharing its
lattice reduct with `instCompleteLattice W`. -/
@[instance_reducible]
instance instResiduatedLattice (W : ResiduatedFrame.{u, v}) :
    ResiduatedLattice (DualAlgebra W) where
  __ := instCompleteLattice W
  mul X Y := ⟨W.closure (W.setMul X Y), W.closure_closure _⟩
  one := ⟨W.closure {W.one}, W.closure_closure _⟩
  mul_assoc X Y Z := ext <| by
    change W.closure (W.setMul (W.closure (W.setMul X Y)) Z) =
      W.closure (W.setMul X (W.closure (W.setMul Y Z)))
    rw [W.closure_setMul_left, W.setMul_assoc, W.closure_setMul_right]
  one_mul X := ext <| by
    change W.closure (W.setMul (W.closure {W.one}) X) = (X : Set W.Carrier)
    rw [W.closure_setMul_left, W.singleton_one_setMul, X.closure_coe]
  mul_one X := ext <| by
    change W.closure (W.setMul X (W.closure {W.one})) = (X : Set W.Carrier)
    rw [W.closure_setMul_right, W.setMul_singleton_one, X.closure_coe]
  ldiv X Z := ⟨{y : W.Carrier | ∀ x ∈ X, W.mul x y ∈ Z}, Set.Subset.antisymm
    (fun y hy x hx ↦ by
      rw [← SetLike.mem_coe, ← Z.closure_coe, W.mem_closure_iff]
      intro z hz
      exact (W.mul_rel_iff_ldiv x y z).mpr <| hy (W.ldiv' x z) fun s hs ↦
        (W.mul_rel_iff_ldiv x s z).mp (hz (W.mul x s) (hs x hx)))
    (W.subset_closure _)⟩
  rdiv Z Y := ⟨{x : W.Carrier | ∀ y ∈ Y, W.mul x y ∈ Z}, Set.Subset.antisymm
    (fun x hx y hy ↦ by
      rw [← SetLike.mem_coe, ← Z.closure_coe, W.mem_closure_iff]
      intro z hz
      exact (W.mul_rel_iff_rdiv x y z).mpr <| hx (W.rdiv' z y) fun s hs ↦
        (W.mul_rel_iff_rdiv s y z).mp (hz (W.mul s y) (hs y hy)))
    (W.subset_closure _)⟩
  mul_le_iff_le_rdiv X Y Z := by
    change W.closure (W.setMul X Y) ⊆ Z ↔ (X : Set W.Carrier) ⊆ {x | ∀ y ∈ Y, W.mul x y ∈ Z}
    rw [W.closure_subset_iff Z.closure_coe]
    exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
      by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h hx y hy⟩
  mul_le_iff_le_ldiv X Y Z := by
    change W.closure (W.setMul X Y) ⊆ Z ↔ (Y : Set W.Carrier) ⊆ {y | ∀ x ∈ X, W.mul x y ∈ Z}
    rw [W.closure_subset_iff Z.closure_coe]
    exact ⟨fun h y hy x hx ↦ h ⟨x, hx, y, hy, rfl⟩,
      by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h hy x hx⟩

/-- Underlying set of an arbitrary supremum `sSup S` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_sSup {W : ResiduatedFrame.{u, v}} (S : Set (DualAlgebra W)) :
    ((sSup S : DualAlgebra W) : Set W.Carrier) = W.closure (⋃ X ∈ S, (X : Set W.Carrier)) := rfl

/-- Underlying set of an indexed supremum `⨆ i, f i` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_iSup {W : ResiduatedFrame.{u, v}} {ι : Sort*}
    (f : ι → DualAlgebra W) :
    ((⨆ i, f i : DualAlgebra W) : Set W.Carrier) = W.closure (⋃ i, (f i : Set W.Carrier)) := by
  rw [iSup, coe_sSup]; congr 1; ext x; simp

/-- Underlying set of an arbitrary infimum `sInf S` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_sInf {W : ResiduatedFrame.{u, v}} (S : Set (DualAlgebra W)) :
    ((sInf S : DualAlgebra W) : Set W.Carrier) = ⋂ X ∈ S, (X : Set W.Carrier) := rfl

/-- Underlying set of an indexed infimum `⨅ i, f i` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_iInf {W : ResiduatedFrame.{u, v}} {ι : Sort*}
    (f : ι → DualAlgebra W) :
    ((⨅ i, f i : DualAlgebra W) : Set W.Carrier) = ⋂ i, (f i : Set W.Carrier) := by
  rw [iInf, coe_sInf]; ext x; simp

/-- Underlying set of a binary join `X ⊔ Y` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_sup {W : ResiduatedFrame.{u, v}} (X Y : DualAlgebra W) :
    ((X ⊔ Y : DualAlgebra W) : Set W.Carrier) = W.closure ((X : Set W.Carrier) ∪ Y) := rfl

/-- Underlying set of a binary meet `X ⊓ Y` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_inf {W : ResiduatedFrame.{u, v}} (X Y : DualAlgebra W) :
    ((X ⊓ Y : DualAlgebra W) : Set W.Carrier) = (X : Set W.Carrier) ∩ Y := rfl

/-- Underlying set of the top element `⊤` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_top (W : ResiduatedFrame.{u, v}) :
    ((⊤ : DualAlgebra W) : Set W.Carrier) = Set.univ := rfl

/-- Underlying set of the bottom element `⊥` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_bot (W : ResiduatedFrame.{u, v}) :
    ((⊥ : DualAlgebra W) : Set W.Carrier) = W.closure ∅ := rfl

/-- Underlying set of a product `X * Y` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_mul {W : ResiduatedFrame.{u, v}} (X Y : DualAlgebra W) :
    ((X * Y : DualAlgebra W) : Set W.Carrier) = W.closure (W.setMul X Y) := rfl

/-- Underlying set of the monoidal identity `1` in `DualAlgebra W`. -/
@[simp, grind =] lemma coe_one (W : ResiduatedFrame.{u, v}) :
    ((1 : DualAlgebra W) : Set W.Carrier) = W.closure {W.one} := rfl

/-- Membership criterion for left division `ldiv X Z` in `DualAlgebra W`. -/
@[simp, grind =] lemma mem_ldiv_iff {W : ResiduatedFrame.{u, v}} {X Z : DualAlgebra W}
    {y : W.Carrier} : y ∈ ldiv X Z ↔ ∀ x ∈ X, W.mul x y ∈ Z := Iff.rfl

/-- Membership criterion for right division `rdiv Z Y` in `DualAlgebra W`. -/
@[simp, grind =] lemma mem_rdiv_iff {W : ResiduatedFrame.{u, v}} {Z Y : DualAlgebra W}
    {x : W.Carrier} : x ∈ rdiv Z Y ↔ ∀ y ∈ Y, W.mul x y ∈ Z := Iff.rfl

/-- Order comparison in `DualAlgebra W` coincides with subset inclusion. -/
lemma le_iff_subset {W : ResiduatedFrame.{u, v}} {X Y : DualAlgebra W} :
    X ≤ Y ↔ (X : Set W.Carrier) ⊆ Y := Iff.rfl

/-- Principal closed element $\gamma(\{x\}) \in \mathbf{W}^+$ generated by $x \in W$. -/
def principal (W : ResiduatedFrame.{u, v}) (x : W.Carrier) : DualAlgebra W :=
  ⟨W.closure {x}, W.closure_closure {x}⟩

/-- Underlying set of `DualAlgebra.principal W x`. -/
@[simp, grind =] lemma coe_principal (W : ResiduatedFrame.{u, v}) (x : W.Carrier) :
    ((principal W x : DualAlgebra W) : Set W.Carrier) = W.closure {x} := rfl

/-- `DualAlgebra.principal W` sends `W.one` to `1 : DualAlgebra W`. -/
lemma principal_one (W : ResiduatedFrame.{u, v}) : principal W W.one = 1 := rfl

/-- `DualAlgebra.principal W` preserves multiplication. -/
lemma principal_mul (W : ResiduatedFrame.{u, v}) (x y : W.Carrier) :
    principal W (W.mul x y) = principal W x * principal W y := by
  apply SetLike.coe_injective
  rw [coe_principal, coe_mul, coe_principal, coe_principal, W.closure_setMul]; congr 1; ext w
  exact ⟨fun h ↦ ⟨x, rfl, y, rfl, h.symm⟩, by rintro ⟨_, rfl, _, rfl, rfl⟩; rfl⟩

end DualAlgebra

end ResiduatedFrame

/-- An *analytic quasiequation* of arity $n$ with $m$ premises
$w_0, \dots, w_{m-1} \in \{x_0, \dots, x_{n-1}\}^*$, representing
$\bigl(\bigwedge_{i < m} w_i(x_0, \dots, x_{n-1}) \le y\bigr) \implies
x_0 \cdot x_1 \cdots x_{n-1} \le y$. -/
@[ext]
structure AnalyticQuasiequation where
  /-- Number of object variables $x_0, \dots, x_{\mathrm{arity}-1}$. -/
  arity : ℕ
  /-- Number of premise words. -/
  numPremises : ℕ
  /-- Premise words $w_i \in (\mathrm{Fin}\;\mathrm{arity})^*$ for $i < \mathrm{numPremises}$. -/
  premises : Fin numPremises → List (Fin arity)

namespace AnalyticQuasiequation

/-- Evaluate a word $w \in (\mathrm{Fin}\;n)^*$ in a monoid $M$ under
$\rho : \mathrm{Fin}\;n \to M$. -/
def evalWord {M : Type*} [Monoid M] {n : ℕ} (ρ : Fin n → M) : List (Fin n) → M
  | [] => 1
  | i :: rest => ρ i * evalWord ρ rest

/-- Evaluation of the empty word in a monoid is `1`. -/
@[simp, grind =] lemma evalWord_nil {M : Type*} [Monoid M] {n : ℕ} (ρ : Fin n → M) :
    evalWord ρ [] = 1 := rfl

/-- Evaluation of `i :: rest` in a monoid is `ρ i * evalWord ρ rest`. -/
@[simp, grind =] lemma evalWord_cons {M : Type*} [Monoid M] {n : ℕ} (ρ : Fin n → M) (i : Fin n)
    (rest : List (Fin n)) : evalWord ρ (i :: rest) = ρ i * evalWord ρ rest := rfl

/-- Evaluation of a concatenated word `w₁ ++ w₂` in a monoid. -/
@[simp, grind =] lemma evalWord_append {M : Type*} [Monoid M] {n : ℕ} (ρ : Fin n → M)
    (w₁ w₂ : List (Fin n)) : evalWord ρ (w₁ ++ w₂) = evalWord ρ w₁ * evalWord ρ w₂ := by
  induction w₁ with | nil => simp | cons _ _ ih => simp [ih, _root_.mul_assoc]

end AnalyticQuasiequation

export AnalyticQuasiequation (evalWord)

namespace ResiduatedFrame

/-- Evaluate a word $w \in (\mathrm{Fin}\;n)^*$ in a residuated frame `W`. -/
def frameEvalWord (W : ResiduatedFrame.{u, v}) {n : ℕ} (v : Fin n → W.Carrier) :
    List (Fin n) → W.Carrier
  | [] => W.one
  | i :: rest => W.mul (v i) (W.frameEvalWord v rest)

/-- Evaluation of the empty word in a residuated frame is `W.one`. -/
@[simp, grind =] lemma frameEvalWord_nil (W : ResiduatedFrame.{u, v}) {n : ℕ}
    (v : Fin n → W.Carrier) : W.frameEvalWord v [] = W.one := rfl

/-- Evaluation of `i :: rest` in a residuated frame. -/
@[simp, grind =] lemma frameEvalWord_cons (W : ResiduatedFrame.{u, v}) {n : ℕ}
    (v : Fin n → W.Carrier) (i : Fin n) (rest : List (Fin n)) :
    W.frameEvalWord v (i :: rest) = W.mul (v i) (W.frameEvalWord v rest) := rfl

/-- Evaluation of a concatenated word `w₁ ++ w₂` in a residuated frame. -/
@[simp, grind =] lemma frameEvalWord_append (W : ResiduatedFrame.{u, v}) {n : ℕ}
    (v : Fin n → W.Carrier) (w₁ w₂ : List (Fin n)) :
    W.frameEvalWord v (w₁ ++ w₂) = W.mul (W.frameEvalWord v w₁) (W.frameEvalWord v w₂) := by
  induction w₁ with | nil => simp [W.one_mul] | cons _ _ ih => simp [ih, W.mul_assoc]

/-- Reindexing a word via `List.map f` commutes with `frameEvalWord`. -/
lemma frameEvalWord_map (W : ResiduatedFrame.{u, v}) {m n : ℕ} (f : Fin m → Fin n)
    (v : Fin n → W.Carrier) (w : List (Fin m)) :
    W.frameEvalWord v (w.map f) = W.frameEvalWord (v ∘ f) w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- Frame validity of an `AnalyticQuasiequation`. -/
def SatisfiesAnalyticQE (W : ResiduatedFrame.{u, v}) (q : AnalyticQuasiequation) : Prop :=
  ∀ (v : Fin q.arity → W.Carrier) (z : W.CoCarrier),
    (∀ i : Fin q.numPremises, W.rel (W.frameEvalWord v (q.premises i)) z) →
    W.rel (W.frameEvalWord v (List.finRange q.arity)) z

/-- Definitional unfolding of `ResiduatedFrame.SatisfiesAnalyticQE`. -/
@[simp, grind =] lemma satisfiesAnalyticQE_iff (W : ResiduatedFrame.{u, v})
    (q : AnalyticQuasiequation) :
    W.SatisfiesAnalyticQE q ↔
      ∀ (v : Fin q.arity → W.Carrier) (z : W.CoCarrier),
        (∀ i : Fin q.numPremises, W.rel (W.frameEvalWord v (q.premises i)) z) →
        W.rel (W.frameEvalWord v (List.finRange q.arity)) z := Iff.rfl

end ResiduatedFrame

end Order

/-- Algebraic validity of an `Order.AnalyticQuasiequation` in a residuated lattice `A`. -/
def ResiduatedLattice.SatisfiesAnalyticQE (A : Type*) [ResiduatedLattice A]
    (q : Order.AnalyticQuasiequation) : Prop :=
  ∀ (ρ : Fin q.arity → A) (y : A),
    (∀ i : Fin q.numPremises, Order.evalWord ρ (q.premises i) ≤ y) →
    Order.evalWord ρ (List.finRange q.arity) ≤ y

/-- Definitional unfolding of `ResiduatedLattice.SatisfiesAnalyticQE`. -/
@[simp, grind =] lemma ResiduatedLattice.satisfiesAnalyticQE_iff (A : Type*) [ResiduatedLattice A]
    (q : Order.AnalyticQuasiequation) :
    ResiduatedLattice.SatisfiesAnalyticQE A q ↔
      ∀ (ρ : Fin q.arity → A) (y : A),
        (∀ i : Fin q.numPremises, Order.evalWord ρ (q.premises i) ≤ y) →
        Order.evalWord ρ (List.finRange q.arity) ≤ y := Iff.rfl

namespace Order

namespace ResiduatedFrame

private def wordSet (W : ResiduatedFrame.{u, v}) {n : ℕ} (Φ : Fin n → DualAlgebra W) :
    List (Fin n) → Set W.Carrier
  | [] => {W.one}
  | i :: rest => W.setMul (Φ i : Set W.Carrier) (W.wordSet Φ rest)

private lemma coe_evalWord_eq_closure_wordSet (W : ResiduatedFrame.{u, v}) {n : ℕ}
    (Φ : Fin n → DualAlgebra W) :
    ∀ w : List (Fin n), ((evalWord Φ w : DualAlgebra W) : Set W.Carrier) = W.closure (W.wordSet Φ w)
  | [] => DualAlgebra.coe_one W
  | i :: rest => by
    rw [AnalyticQuasiequation.evalWord_cons, DualAlgebra.coe_mul,
      coe_evalWord_eq_closure_wordSet W Φ rest, W.closure_setMul_right]; rfl

private lemma frameEvalWord_mem_wordSet (W : ResiduatedFrame.{u, v}) {n : ℕ}
    (Φ : Fin n → DualAlgebra W) (v : Fin n → W.Carrier) (hv : ∀ j, v j ∈ Φ j) :
    ∀ w : List (Fin n), W.frameEvalWord v w ∈ W.wordSet Φ w
  | [] => rfl
  | i :: rest => ⟨v i, hv i, W.frameEvalWord v rest, frameEvalWord_mem_wordSet W Φ v hv rest, rfl⟩

private lemma wordSet_map (W : ResiduatedFrame.{u, v}) {m n : ℕ} (f : Fin m → Fin n)
    (Φ : Fin n → DualAlgebra W) :
    ∀ w : List (Fin m), W.wordSet Φ (w.map f) = W.wordSet (Φ ∘ f) w
  | [] => rfl
  | _ :: rest => by simp [wordSet, wordSet_map W f Φ rest]

private lemma exists_valuation_of_mem_wordSet_finRange (W : ResiduatedFrame.{u, v}) :
    ∀ {n : ℕ} (Φ : Fin n → DualAlgebra W) {u : W.Carrier},
      u ∈ W.wordSet Φ (List.finRange n) →
      ∃ v : Fin n → W.Carrier, (∀ j, v j ∈ Φ j) ∧ W.frameEvalWord v (List.finRange n) = u
  | 0, _, _, hu => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, hu.symm⟩
  | _ + 1, Φ, _, hu => by
    rw [List.finRange_succ, wordSet, W.wordSet_map] at hu
    rcases hu with ⟨x₀, hx₀, u', hu', rfl⟩
    obtain ⟨v', hv', huv'⟩ := exists_valuation_of_mem_wordSet_finRange W (Φ ∘ Fin.succ) hu'
    refine ⟨Fin.cases x₀ v', Fin.cases hx₀ hv', ?_⟩
    rw [List.finRange_succ, W.frameEvalWord_cons, W.frameEvalWord_map, ← huv']; rfl

private lemma evalWord_principal (W : ResiduatedFrame.{u, v}) {n : ℕ}
    (v : Fin n → W.Carrier) : ∀ w : List (Fin n),
    evalWord (fun j ↦ DualAlgebra.principal W (v j)) w =
      DualAlgebra.principal W (W.frameEvalWord v w)
  | [] => (DualAlgebra.principal_one W).symm
  | i :: rest => by
    rw [AnalyticQuasiequation.evalWord_cons, evalWord_principal W v rest,
      ← DualAlgebra.principal_mul, W.frameEvalWord_cons]

/-- **Galatos–Jipsen / Ciabattoni–Galatos–Terui Theorem**: a residuated frame `W` satisfies an
analytic quasiequation `q` if and only if `DualAlgebra W` satisfies `q`. -/
theorem satisfiesAnalyticQE_dualAlgebra_iff (W : ResiduatedFrame.{u, v})
    (q : AnalyticQuasiequation) :
    W.SatisfiesAnalyticQE q ↔ ResiduatedLattice.SatisfiesAnalyticQE (DualAlgebra W) q := by
  refine ⟨fun hW Φ Y hprem ↦ ?_, fun hA v z hprem ↦ ?_⟩
  · rw [DualAlgebra.le_iff_subset, W.coe_evalWord_eq_closure_wordSet,
      W.closure_subset_iff Y.closure_coe]
    intro u hu; obtain ⟨v, hv, rfl⟩ := W.exists_valuation_of_mem_wordSet_finRange Φ hu
    rw [← Y.closure_coe, W.mem_closure_iff]
    refine fun z hz ↦ hW v z fun i ↦ hz _ (hprem i ?_)
    rw [W.coe_evalWord_eq_closure_wordSet]
    exact W.subset_closure _ (W.frameEvalWord_mem_wordSet Φ v hv (q.premises i))
  · let Φ : Fin q.arity → DualAlgebra W := fun j ↦ DualAlgebra.principal W (v j)
    let Y : DualAlgebra W := ⟨W.leftPolar {z}, W.closure_leftPolar {z}⟩
    have hconc := hA Φ Y fun i ↦ by
      rw [W.evalWord_principal, DualAlgebra.le_iff_subset, DualAlgebra.coe_principal,
        W.closure_subset_iff Y.closure_coe]
      rintro _ rfl _ rfl; exact hprem i
    rw [W.evalWord_principal, DualAlgebra.le_iff_subset, DualAlgebra.coe_principal,
      W.closure_subset_iff Y.closure_coe] at hconc
    exact hconc (Set.mem_singleton _) z rfl

/-- The MacNeille residuated frame $\mathbf{W}(A) = \langle A, A, {\le}, \cdot, 1, \backslash, /
\rangle$ of a residuated lattice $A$. -/
def macNeilleFrame (A : Type u) [ResiduatedLattice A] : ResiduatedFrame.{u, u} where
  Carrier := A; CoCarrier := A; relSet := {p : A × A | p.1 ≤ p.2}
  mul := (· * ·); one := 1
  mul_assoc := _root_.mul_assoc; one_mul := _root_.one_mul; mul_one := _root_.mul_one
  ldiv' := ldiv; rdiv' := rdiv
  mul_rel_iff_rdiv := ResiduatedLattice.mul_le_iff_le_rdiv
  mul_rel_iff_ldiv := ResiduatedLattice.mul_le_iff_le_ldiv

/-- The polar closure operator of `macNeilleFrame A` coincides with `Order.dmClosure A`. -/
lemma macNeilleFrame_closure_eq_dmClosure (A : Type u) [ResiduatedLattice A] (X : Set A) :
    (macNeilleFrame A).closure X = Order.dmClosure A X := rfl

/-- Word evaluation in `macNeilleFrame A` agrees with monoid word evaluation in `A`. -/
lemma macNeilleFrame_frameEvalWord (A : Type u) [ResiduatedLattice A] {n : ℕ}
    (v : Fin n → A) (w : List (Fin n)) : (macNeilleFrame A).frameEvalWord v w = evalWord v w := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    change (macNeilleFrame A).mul (v i) ((macNeilleFrame A).frameEvalWord v rest) =
      v i * evalWord v rest
    rw [ih]; rfl

/-- Canonical order isomorphism between `DualAlgebra (macNeilleFrame A)` and `DedekindCut A`. -/
def macNeilleDualOrderIso (A : Type u) [ResiduatedLattice A] :
    DualAlgebra (macNeilleFrame A) ≃o DedekindCut A where
  toFun X :=
    { extent := X.carrier, intent := upperBounds X.carrier
      upperPolar_extent := rfl, lowerPolar_intent := X.closed }
  invFun C := ⟨C.left, C.isNormalCut_left⟩
  left_inv _ := DualAlgebra.ext rfl; right_inv _ := DedekindCut.ext rfl
  map_rel_iff' := Iff.rfl

/-- The left set of `macNeilleDualOrderIso A X` coincides with `X.carrier`. -/
@[simp, grind =] lemma left_macNeilleDualOrderIso_apply {A : Type u} [ResiduatedLattice A]
    (X : DualAlgebra (macNeilleFrame A)) : (macNeilleDualOrderIso A X).left = X.carrier := rfl

/-- The underlying set of `(macNeilleDualOrderIso A).symm C` is `C.left`. -/
@[simp, grind =] lemma coe_macNeilleDualOrderIso_symm_apply {A : Type u} [ResiduatedLattice A]
    (C : DedekindCut A) : ((macNeilleDualOrderIso A).symm C).carrier = C.left := rfl

/-- `macNeilleDualOrderIso A` sends principal closed elements to `DedekindCut.principal`. -/
lemma macNeilleDualOrderIso_principal (A : Type u) [ResiduatedLattice A] (a : A) :
    macNeilleDualOrderIso A (DualAlgebra.principal (macNeilleFrame A) a) =
      DedekindCut.principal a :=
  DedekindCut.ext
    ((macNeilleFrame_closure_eq_dmClosure A {a}).trans (Order.dmClosure_singleton a))

/-- A residuated lattice `A` satisfies `q` iff `macNeilleFrame A` satisfies `q`. -/
theorem macNeilleFrame_satisfiesAnalyticQE_iff (A : Type u) [ResiduatedLattice A]
    (q : AnalyticQuasiequation) :
    (macNeilleFrame A).SatisfiesAnalyticQE q ↔ ResiduatedLattice.SatisfiesAnalyticQE A q := by
  refine ⟨fun h ρ y hprem ↦ ?_, fun h (v : Fin q.arity → A) (z : A) hprem ↦ ?_⟩
  · have h1 : (macNeilleFrame A).rel
        ((macNeilleFrame A).frameEvalWord ρ (List.finRange q.arity)) y :=
      h ρ y fun i ↦ by rw [macNeilleFrame_frameEvalWord]; exact hprem i
    rwa [macNeilleFrame_frameEvalWord] at h1
  · have h1 : evalWord v (List.finRange q.arity) ≤ z := h v z fun i ↦ by
      have hi := hprem i; rwa [macNeilleFrame_frameEvalWord] at hi
    exact (macNeilleFrame_frameEvalWord A v (List.finRange q.arity)).symm ▸ h1

/-- Preservation of analytic quasiequations under Dedekind–MacNeille completion:
`DualAlgebra (macNeilleFrame A)` satisfies `q` if and only if `A` satisfies `q`. -/
theorem dualAlgebra_macNeilleFrame_satisfiesAnalyticQE_iff (A : Type u) [ResiduatedLattice A]
    (q : AnalyticQuasiequation) :
    ResiduatedLattice.SatisfiesAnalyticQE (DualAlgebra (macNeilleFrame A)) q ↔
      ResiduatedLattice.SatisfiesAnalyticQE A q :=
  (satisfiesAnalyticQE_dualAlgebra_iff (macNeilleFrame A) q).symm.trans
    (macNeilleFrame_satisfiesAnalyticQE_iff A q)

/-- The subset residuated frame $\mathbf{W}_{\mathcal{P}}(M) = \langle M, \mathcal{P}(M),
{\in}, \cdot, 1, \backslash', /' \rangle$ associated with any monoid $M$. -/
def subsetFrame (M : Type u) [Monoid M] : ResiduatedFrame.{u, u} where
  Carrier := M; CoCarrier := Set M; relSet := {p : M × Set M | p.1 ∈ p.2}
  mul := (· * ·); one := 1
  mul_assoc := _root_.mul_assoc; one_mul := _root_.one_mul; mul_one := _root_.mul_one
  ldiv' x Z := {y : M | x * y ∈ Z}; rdiv' Z y := {x : M | x * y ∈ Z}
  mul_rel_iff_rdiv _ _ _ := Iff.rfl; mul_rel_iff_ldiv _ _ _ := Iff.rfl

/-- Every subset of $M$ is closed in `subsetFrame M`. -/
@[simp, grind =] lemma closure_subsetFrame (M : Type u) [Monoid M] (X : Set M) :
    (subsetFrame M).closure X = X :=
  Set.Subset.antisymm (fun _ hx ↦ hx X fun _ hy ↦ hy) ((subsetFrame M).subset_closure X)

/-- Construct a residuated frame on any group $G$ with equality polarity via `ofExists`. -/
noncomputable def groupFrameOfExists (G : Type u) [Group G] : ResiduatedFrame.{u, u} :=
  ofExists (fun x z : G ↦ x = z) (· * ·) 1 _root_.mul_assoc _root_.one_mul _root_.mul_one
    (fun y z ↦ ⟨z * y⁻¹, fun _ ↦ eq_mul_inv_iff_mul_eq.symm⟩)
    (fun x z ↦ ⟨x⁻¹ * z, fun _ ↦ eq_inv_mul_iff_mul_eq.symm⟩)

namespace DualAlgebra

/-- `DualAlgebra (subsetFrame M)` is nontrivial whenever `M` is nonempty, witnessed by
$\emptyset \ne M$. -/
instance instNontrivialSubsetFrame (M : Type u) [Monoid M] [Nonempty M] :
    Nontrivial (DualAlgebra (subsetFrame M)) := by
  refine ⟨⟨∅, closure_subsetFrame M ∅⟩, ⟨Set.univ, closure_subsetFrame M Set.univ⟩, fun h ↦ ?_⟩
  obtain ⟨m⟩ := ‹Nonempty M›
  have hc : (∅ : Set M) = Set.univ := congrArg DualAlgebra.carrier h
  exact absurd (hc ▸ Set.mem_univ m) (Set.notMem_empty m)

end DualAlgebra

private lemma mem_mul_subsetFrame {M : Type u} [Monoid M]
    (X Y : DualAlgebra (subsetFrame M)) (w : (subsetFrame M).Carrier) :
    w ∈ (X * Y).carrier ↔ ∃ x ∈ X.carrier, ∃ y ∈ Y.carrier, (subsetFrame M).mul x y = w := by
  have hcl : (subsetFrame M).closure ((subsetFrame M).setMul X.carrier Y.carrier) =
      (subsetFrame M).setMul X.carrier Y.carrier := closure_subsetFrame M _
  change w ∈ (subsetFrame M).closure ((subsetFrame M).setMul X.carrier Y.carrier) ↔ _
  rw [hcl]; rfl

/-- Non-commutativity witness: `DualAlgebra (subsetFrame (Function.End ℤ))` is not
commutative. -/
theorem not_isComm_dualAlgebra_subsetFrame_end_int :
    ¬ ResiduatedLattice.IsComm (DualAlgebra (subsetFrame (Function.End ℤ))) := by
  intro h
  let f : (subsetFrame (Function.End ℤ)).Carrier := fun n : ℤ ↦ n + 1
  let g : (subsetFrame (Function.End ℤ)).Carrier := fun n : ℤ ↦ -n
  let F : DualAlgebra (subsetFrame (Function.End ℤ)) := ⟨{f}, closure_subsetFrame _ _⟩
  let G : DualAlgebra (subsetFrame (Function.End ℤ)) := ⟨{g}, closure_subsetFrame _ _⟩
  have hfg := (mem_mul_subsetFrame F G _).mpr ⟨f, rfl, g, rfl, rfl⟩
  rw [h F G, mem_mul_subsetFrame] at hfg
  rcases hfg with ⟨x, rfl : x = g, y, rfl : y = f, heq⟩
  exact absurd (congrFun heq 0 : g (f 0) = f (g 0)) (by decide)

end ResiduatedFrame

/-- The commutativity analytic quasiequation
$x_1 \cdot x_0 \le y \implies x_0 \cdot x_1 \le y$. -/
@[reducible] def AnalyticQuasiequation.commutativity : AnalyticQuasiequation where
  arity := 2; numPremises := 1; premises := fun _ ↦ [1, 0]

end Order

/-- A residuated lattice `A` satisfies `Order.AnalyticQuasiequation.commutativity` iff `A` is
commutative. -/
theorem ResiduatedLattice.satisfiesAnalyticQE_commutativity_iff (A : Type*)
    [ResiduatedLattice A] :
    ResiduatedLattice.SatisfiesAnalyticQE A Order.AnalyticQuasiequation.commutativity ↔
      ResiduatedLattice.IsComm A := by
  refine ⟨fun h a b ↦ ?_, fun h ρ y hprem ↦ ?_⟩
  · have hle : ∀ x y : A, x * y ≤ y * x := fun x y ↦ by
      have h1 := h (fun i : Fin 2 ↦ if i.val = 0 then x else y) (y * x) fun _ ↦ by
        change y * (x * 1) ≤ y * x; rw [mul_one]
      change x * (y * 1) ≤ y * x at h1; rwa [mul_one] at h1
    exact le_antisymm (hle a b) (hle b a)
  · have hp := hprem 0
    change ρ 1 * (ρ 0 * 1) ≤ y at hp; change ρ 0 * (ρ 1 * 1) ≤ y
    rwa [mul_one, h (ρ 0) (ρ 1), ← mul_one (ρ 0)]

namespace Order.ResiduatedFrame

/-- Positive analytic quasiequation witness: `macNeilleFrame ResiduatedLattice.NonposIntRL`
satisfies `AnalyticQuasiequation.commutativity`. -/
theorem macNeilleFrame_nonposIntRL_satisfiesAnalyticQE_commutativity :
    (macNeilleFrame ResiduatedLattice.NonposIntRL).SatisfiesAnalyticQE
      AnalyticQuasiequation.commutativity :=
  (macNeilleFrame_satisfiesAnalyticQE_iff _ _).mpr
    ((ResiduatedLattice.satisfiesAnalyticQE_commutativity_iff _).mpr
      ResiduatedLattice.NonposIntRL.isComm)

/-- Negative analytic quasiequation witness: `subsetFrame (Function.End ℤ)` fails
`AnalyticQuasiequation.commutativity`. -/
theorem not_subsetFrame_end_int_satisfiesAnalyticQE_commutativity :
    ¬ (subsetFrame (Function.End ℤ)).SatisfiesAnalyticQE AnalyticQuasiequation.commutativity := by
  rw [satisfiesAnalyticQE_dualAlgebra_iff,
    ResiduatedLattice.satisfiesAnalyticQE_commutativity_iff]
  exact not_isComm_dualAlgebra_subsetFrame_end_int

/-- Separating witness: there exist nontrivial residuated frames $W_1, W_2$ and an analytic
quasiequation $q$ satisfied by $W_1$ and refuted by $W_2$. -/
theorem exists_separating_analyticQE_witness :
    ∃ (W₁ W₂ : ResiduatedFrame.{0, 0}) (q : AnalyticQuasiequation),
      Nontrivial (DualAlgebra W₁) ∧ Nontrivial (DualAlgebra W₂) ∧
      W₁.SatisfiesAnalyticQE q ∧ ¬ W₂.SatisfiesAnalyticQE q := by
  refine ⟨macNeilleFrame ResiduatedLattice.NonposIntRL, subsetFrame (Function.End ℤ),
    AnalyticQuasiequation.commutativity, ?_, inferInstance,
    macNeilleFrame_nonposIntRL_satisfiesAnalyticQE_commutativity,
    not_subsetFrame_end_int_satisfiesAnalyticQE_commutativity⟩
  let A := ResiduatedLattice.NonposIntRL
  let x₁ : A := 1
  let x₂ : A := ⟨-1, by decide⟩
  refine ⟨DualAlgebra.principal (macNeilleFrame A) x₁,
    DualAlgebra.principal (macNeilleFrame A) x₂, fun h ↦ ?_⟩
  have hx₁ : x₁ ∈ (DualAlgebra.principal (macNeilleFrame A) x₂).carrier := by
    have hmem : x₁ ∈ (DualAlgebra.principal (macNeilleFrame A) x₁).carrier :=
      (macNeilleFrame A).subset_closure {x₁} rfl
    rwa [h] at hmem
  change x₁ ∈ Order.dmClosure A {x₂} at hx₁
  rw [Order.dmClosure_singleton, Set.mem_Iic] at hx₁
  exact absurd hx₁ (by decide)

/-- Non-identity closure witness: in `macNeilleFrame ResiduatedLattice.IntRL`, `{⟨1⟩}` is not
polar-closed. -/
theorem macNeilleFrame_intRL_closure_strict :
    (macNeilleFrame ResiduatedLattice.IntRL).closure ({⟨1⟩} : Set ResiduatedLattice.IntRL) ≠
      ({⟨1⟩} : Set ResiduatedLattice.IntRL) := by
  rw [macNeilleFrame_closure_eq_dmClosure, Order.dmClosure_singleton]
  intro h
  have h0 : (⟨0⟩ : ResiduatedLattice.IntRL) ∈ ({⟨1⟩} : Set ResiduatedLattice.IntRL) :=
    h ▸ (by decide : (⟨0⟩ : ResiduatedLattice.IntRL) ≤ ⟨1⟩)
  exact absurd (Set.mem_singleton_iff.mp h0) (by decide)

end Order.ResiduatedFrame

end
