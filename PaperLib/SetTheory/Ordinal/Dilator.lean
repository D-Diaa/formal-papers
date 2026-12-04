module

public import PaperLib.SetTheory.Ordinal.FormalCantor

/-!
# Girard–Freund Praedilators, Dilators, Trace Codes, and $1$-Fixed Points

This module formalizes finitary order functors in the sense of Girard and Freund:
- `Order.Praedilator` and the functoriality/support-pullback mixin `Order.IsPraedilator` for
  finitary order functors $D$ on linear orders with finite supports $\mathrm{supp}_X(d)$, together
  with the well-order preservation class `Order.IsDilator`;
- fundamental praedilator and dilator instances: the identity dilator (`Order.Praedilator.id`),
  constant praedilators (`Order.Praedilator.const`), and the formal Cantor normal form dilator
  $X \mapsto \omega^X$ (`Order.CantorNormalForm.praedilator`);
- **Girard trace codes** (`Order.Praedilator.traceCode`, `Order.Praedilator.traceCode_unique`,
  `Order.Praedilator.supp_traceCode_eq_univ`) and support congruence
  (`Order.Praedilator.map_congr_of_supp`);
- **$1$-fixed points** (`Order.Praedilator.IsOneFixedPoint`), automatic well-founded height
  (`Order.Praedilator.wellFoundedHeight`, `Order.Praedilator.isOneFixedPoint_wellFoundedHeight`),
  rigidity of $1$-fixed point embeddings (`Order.Praedilator.IsOneFixedPoint.orderEmbedding_ext`),
  and $\varepsilon_0$ as a canonical nontrivial $1$-fixed point of $X \mapsto \omega^X$
  (`Order.CantorNormalForm.isOneFixedPoint_epsilonZero`).

## Main declarations

- `Order.Praedilator`, `Order.IsPraedilator`, `Order.IsDilator`: data of a finitary order functor
  and its praedilator and dilator laws.
- `Order.Praedilator.id`, `Order.Praedilator.const`, `Order.CantorNormalForm.praedilator`:
  identity, constant, and formal Cantor normal form praedilators and dilators.
- `Order.Praedilator.mapIso`, `Order.Praedilator.traceCode`,
  `Order.Praedilator.traceCode_unique`, `Order.Praedilator.supp_traceCode_eq_univ`,
  `Order.Praedilator.map_congr_of_supp`: action on order isomorphisms, Girard trace codes, and
  support congruence.
- `Order.Praedilator.IsOneFixedPoint`, `Order.Praedilator.wellFoundedHeight`,
  `Order.Praedilator.isOneFixedPoint_wellFoundedHeight`,
  `Order.Praedilator.IsOneFixedPoint.orderEmbedding_ext`: $1$-fixed points, automatic recursive
  height on well-founded fixed points, and rigidity of $1$-fixed point embeddings.
- `Order.CantorNormalForm.epsilonZero_fixedPoint_range`,
  `Order.CantorNormalForm.isOneFixedPoint_epsilonZero`,
  `Order.CantorNormalForm.exists_isOneFixedPoint_nontrivial`: $\varepsilon_0$ as a canonical
  nontrivial $1$-fixed point of the Cantor normal form dilator.
-/

@[expose] public section

section PraedilatorAndFixedPoints

universe u

namespace Order

/-- Underlying data of a Girard–Freund praedilator (finitary order functor): an assignment sending
each linear order `X` to a linear order `D.Obj X`, each order embedding `f : X ↪o Y` to an order
embedding `D.map f : D.Obj X ↪o D.Obj Y`, and each element `d : D.Obj X` to a finite support
`D.supp d : Finset X`. The functoriality, support-naturality, and support-pullback laws are
packaged in the mixin class `Order.IsPraedilator`. -/
structure Praedilator : Type (u + 1) where
  /-- Action of the praedilator on linear orders. -/
  Obj (X : Type u) [LinearOrder X] : Type u
  /-- The linear order structure on `Obj X`. -/
  instLinearOrderObj (X : Type u) [LinearOrder X] : LinearOrder (Obj X)
  /-- Action of the praedilator on order embeddings. -/
  map {X Y : Type u} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) :
    @OrderEmbedding (Obj X) (Obj Y) (instLinearOrderObj X).toLE (instLinearOrderObj Y).toLE
  /-- Finite support function $\mathrm{supp}_X : D(X) \to \mathrm{Finset}\;X$. -/
  supp {X : Type u} [LinearOrder X] : Obj X → Finset X

attribute [instance] Praedilator.instLinearOrderObj

/-- Mixin class asserting that `D : Order.Praedilator` satisfies the Girard–Freund praedilator laws:
functoriality (`map_id'`, `map_comp'`), naturality of finite supports (`supp_map'`), and the
support-pullback range characterization (`mem_range_map_iff'`). -/
class IsPraedilator (D : Praedilator.{u}) : Prop where
  /-- Functorial preservation of identity order embeddings. -/
  map_id' (X : Type u) [LinearOrder X] : D.map (.refl (· ≤ ·) : X ↪o X) = .refl (· ≤ ·)
  /-- Functorial preservation of composition of order embeddings. -/
  map_comp' {X Y Z : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (f : X ↪o Y) (g : Y ↪o Z) : (D.map f).trans (D.map g) = D.map (f.trans g)
  /-- Naturality of finite supports along order embeddings. -/
  supp_map' {X Y : Type u} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (d : D.Obj X) :
    D.supp (D.map f d) = (D.supp d).map f.toEmbedding
  /-- Support-pullback range characterization: `d ∈ Set.range (D.map f)` if and only if
  `↑(D.supp d) ⊆ Set.range f`. -/
  mem_range_map_iff' {X Y : Type u} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (d : D.Obj Y) :
    d ∈ Set.range (D.map f) ↔ (↑(D.supp d) : Set Y) ⊆ Set.range f

/-- A Girard dilator (`Order.IsDilator D`) is a praedilator `D` (`Order.IsPraedilator D`) that
preserves well-foundedness: whenever `X` is a well-ordered linear order, `D.Obj X` is well-founded
with respect to `<`. -/
class IsDilator (D : Praedilator.{u}) : Prop extends IsPraedilator D where
  /-- Well-order preservation: `D.Obj X` is well-founded whenever `X` is well-founded. -/
  wellFoundedLT (X : Type u) [LinearOrder X] [WellFoundedLT X] : WellFoundedLT (D.Obj X)

namespace Praedilator

/- Safe instance deriving `WellFoundedLT (D.Obj X)` from `[IsDilator D]` and `[WellFoundedLT X]`. -/
/-- Evaluating a Girard dilator `D` on a well-ordered linear order `X` produces a well-ordered
linear order `D.Obj X`. -/
instance instWellFoundedLTObj (D : Praedilator.{u}) [IsDilator D] (X : Type u)
    [LinearOrder X] [WellFoundedLT X] : WellFoundedLT (D.Obj X) :=
  IsDilator.wellFoundedLT X

@[simp, grind =]
theorem map_refl (D : Praedilator.{u}) [IsPraedilator D] (X : Type u) [LinearOrder X] :
    D.map (.refl (· ≤ ·) : X ↪o X) = .refl (· ≤ ·) :=
  IsPraedilator.map_id' X

/-- Pointwise evaluation of `D.map (.refl (· ≤ ·))` on an element `x : D.Obj X`. -/
theorem map_refl_apply (D : Praedilator.{u}) [IsPraedilator D] {X : Type u} [LinearOrder X]
    (x : D.Obj X) :
    D.map (.refl (· ≤ ·) : X ↪o X) x = x := by
  rw [D.map_refl X]
  rfl

/-- Functorial composition law for `D.map` on order embeddings. -/
theorem map_trans (D : Praedilator.{u}) [IsPraedilator D] {X Y Z : Type u}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z] (f : X ↪o Y) (g : Y ↪o Z) :
    (D.map f).trans (D.map g) = D.map (f.trans g) :=
  IsPraedilator.map_comp' f g

/-- Pointwise functorial composition law for `D.map` on order embeddings. -/
theorem map_trans_apply (D : Praedilator.{u}) [IsPraedilator D] {X Y Z : Type u}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z] (f : X ↪o Y) (g : Y ↪o Z) (x : D.Obj X) :
    D.map g (D.map f x) = D.map (f.trans g) x := by
  rw [← D.map_trans f g]
  rfl

@[simp, grind =]
theorem supp_map (D : Praedilator.{u}) [IsPraedilator D] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (d : D.Obj X) :
    D.supp (D.map f d) = (D.supp d).map f.toEmbedding :=
  IsPraedilator.supp_map' f d

/-- Support-pullback range characterization for a praedilator `D`: an element `d : D.Obj Y` lies in
`Set.range (D.map f)` if and only if `↑(D.supp d) ⊆ Set.range f`. -/
theorem mem_range_map_iff (D : Praedilator.{u}) [IsPraedilator D] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (d : D.Obj Y) :
    d ∈ Set.range (D.map f) ↔ (↑(D.supp d) : Set Y) ⊆ Set.range f :=
  IsPraedilator.mem_range_map_iff' f d

/-- The identity praedilator $D(X) = X$ with singleton support $\mathrm{supp}_X(x) = \{x\}$. -/
def id : Praedilator.{u} where
  Obj X _ := X
  instLinearOrderObj _ inst := inst
  map f := f
  supp x := {x}

/-- Action of `Praedilator.id` on an order embedding `f`. -/
@[simp, grind =]
theorem id_map {X Y : Type u} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) :
    id.{u}.map f = f := rfl

/-- Support of an element under the identity praedilator `Praedilator.id`. -/
@[simp, grind =]
theorem id_supp {X : Type u} [LinearOrder X] (x : id.{u}.Obj X) :
    id.{u}.supp x = {x} := rfl

/-- The identity functor `Praedilator.id` satisfies the praedilator laws (`IsPraedilator`). -/
instance instIsPraedilatorId : IsPraedilator id.{u} where
  map_id' _ _ := rfl
  map_comp' _ _ := rfl
  supp_map' _ _ := rfl
  mem_range_map_iff' _ d :=
    ⟨fun ⟨x, hx⟩ _ hs ↦ ⟨x, hx.trans (Finset.mem_singleton.mp hs).symm⟩,
      fun h ↦ h (Finset.mem_coe.mpr (Finset.mem_singleton_self d))⟩

/-- The identity praedilator `Praedilator.id` is a Girard dilator. -/
instance instIsDilatorId : IsDilator id.{u} where
  wellFoundedLT _ _ hX := hX

/-- Unfolding identity for `Order.Praedilator.id`.
-/
lemma id_def : id.{u} = ⟨fun X _ ↦ X, fun _ inst ↦ inst, fun f ↦ f, fun x ↦ {x}⟩ := rfl

/-- The constant praedilator $D_A(X) = A$ with empty support $\mathrm{supp}_X(a) = \emptyset$ for
a fixed linear order $A$. -/
def const (A : Type u) [LinearOrder A] : Praedilator.{u} where
  Obj _ _ := A
  instLinearOrderObj _ _ := inferInstance
  map _ := .refl (· ≤ ·)
  supp _ := ∅

/-- Unfolding identity for `Order.Praedilator.const`. -/
lemma const_def (A : Type u) [LinearOrder A] :
    const A = ⟨fun _ _ ↦ A, fun _ _ ↦ inferInstance, fun _ ↦ .refl (· ≤ ·), fun _ ↦ ∅⟩ := rfl

/-- Action of `Praedilator.const A` on an order embedding `f`. -/
@[simp, grind =]
theorem const_map (A : Type u) [LinearOrder A] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (f : X ↪o Y) :
    (const A).map f = .refl (· ≤ ·) := rfl

/-- Support of an element under the constant praedilator `Praedilator.const A`. -/
@[simp, grind =]
theorem const_supp (A : Type u) [LinearOrder A] {X : Type u} [LinearOrder X]
    (a : (const A).Obj X) :
    (const A).supp a = ∅ := rfl

/-- For any linear order $A$, `Praedilator.const A` satisfies the praedilator laws
(`IsPraedilator`). -/
instance instIsPraedilatorConst (A : Type u) [LinearOrder A] : IsPraedilator (const A) where
  map_id' _ _ := rfl
  map_comp' _ _ := rfl
  supp_map' _ _ := rfl
  mem_range_map_iff' _ d :=
    ⟨fun _ _ hs ↦ False.elim (Finset.notMem_empty _ hs), fun _ ↦ ⟨d, rfl⟩⟩

/-- For any well-ordered linear order $A$, the constant praedilator `Praedilator.const A` is a
Girard dilator. -/
instance instIsDilatorConst (A : Type u) [LinearOrder A] [WellFoundedLT A] :
    IsDilator (const A) where
  wellFoundedLT _ _ _ := inferInstanceAs (WellFoundedLT A)

/-- Functorial action of a praedilator `D` on an order isomorphism $e : X \simeq_o Y$. -/
def mapIso (D : Praedilator.{u}) [IsPraedilator D] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) : D.Obj X ≃o D.Obj Y where
  toFun := D.map e.toOrderEmbedding
  invFun := D.map e.symm.toOrderEmbedding
  left_inv x := by
    rw [D.map_trans_apply]
    have htrans : e.toOrderEmbedding.trans e.symm.toOrderEmbedding = .refl (· ≤ ·) := by
      ext z
      exact e.symm_apply_apply z
    rw [htrans, D.map_refl_apply]
  right_inv y := by
    rw [D.map_trans_apply]
    have htrans : e.symm.toOrderEmbedding.trans e.toOrderEmbedding = .refl (· ≤ ·) := by
      ext z
      exact e.apply_symm_apply z
    rw [htrans, D.map_refl_apply]
  map_rel_iff' := (D.map e.toOrderEmbedding).map_rel_iff

@[simp, grind =]
theorem mapIso_apply (D : Praedilator.{u}) [IsPraedilator D] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) (x : D.Obj X) :
    D.mapIso e x = D.map e.toOrderEmbedding x := rfl

@[simp, grind =]
theorem mapIso_symm_apply (D : Praedilator.{u}) [IsPraedilator D] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) (y : D.Obj Y) :
    (D.mapIso e).symm y = D.map e.symm.toOrderEmbedding y := rfl

/-- The canonical subtype order embedding $\iota_d : \mathrm{supp}_X(d) \hookrightarrow_o X$ of the
finite support of an element $d \in D(X)$. -/
def subtypeSuppOrderEmbedding (D : Praedilator.{u}) {X : Type u} [LinearOrder X]
    (d : D.Obj X) : {s : X // s ∈ D.supp d} ↪o X :=
  OrderEmbedding.subtype (· ∈ D.supp d)

/-- Unfolding identity for `Order.Praedilator.subtypeSuppOrderEmbedding`. -/
lemma subtypeSuppOrderEmbedding_def (D : Praedilator.{u}) {X : Type u} [LinearOrder X]
    (d : D.Obj X) :
    D.subtypeSuppOrderEmbedding d = OrderEmbedding.subtype (· ∈ D.supp d) := rfl

@[simp, grind =]
theorem coe_subtypeSuppOrderEmbedding (D : Praedilator.{u}) {X : Type u} [LinearOrder X]
    (d : D.Obj X) (s : {s : X // s ∈ D.supp d}) :
    D.subtypeSuppOrderEmbedding d s = s.1 := rfl

/-- Every element $d \in D(X)$ lies in the range of $D(\iota_d)$ where
$\iota_d : \mathrm{supp}_X(d) \hookrightarrow_o X$ is the support inclusion embedding. -/
theorem mem_range_subtypeSuppOrderEmbedding (D : Praedilator.{u}) [IsPraedilator D]
    {X : Type u} [LinearOrder X] (d : D.Obj X) :
    d ∈ Set.range (D.map (D.subtypeSuppOrderEmbedding d)) :=
  (D.mem_range_map_iff (D.subtypeSuppOrderEmbedding d) d).mpr (fun s hs ↦ ⟨⟨s, hs⟩, rfl⟩)

/-- **Girard Trace Code**: for any praedilator `D` and $d \in D(X)$, the unique trace preimage
$c_d \in D(\mathrm{supp}_X(d))$ such that $D(\iota_d)(c_d) = d$. -/
noncomputable def traceCode (D : Praedilator.{u}) [IsPraedilator D] {X : Type u}
    [LinearOrder X] (d : D.Obj X) : D.Obj {s : X // s ∈ D.supp d} :=
  (D.mem_range_subtypeSuppOrderEmbedding d).choose

/-- Unfolding identity for `Order.Praedilator.traceCode`. -/
lemma traceCode_def (D : Praedilator.{u}) [IsPraedilator D] {X : Type u}
    [LinearOrder X] (d : D.Obj X) :
    D.traceCode d = (D.mem_range_subtypeSuppOrderEmbedding d).choose := rfl

/-- Applying $D(\iota_d)$ to the Girard trace preimage `D.traceCode d` recovers $d$. -/
@[simp, grind =]
theorem map_subtypeSuppOrderEmbedding_traceCode (D : Praedilator.{u}) [IsPraedilator D]
    {X : Type u} [LinearOrder X] (d : D.Obj X) :
    D.map (D.subtypeSuppOrderEmbedding d) (D.traceCode d) = d :=
  (D.mem_range_subtypeSuppOrderEmbedding d).choose_spec

/-- Uniqueness of the trace preimage `traceCode`: any $c \in D(\mathrm{supp}_X(d))$ mapping to $d$
under $D(\iota_d)$ equals `D.traceCode d`. -/
theorem traceCode_unique (D : Praedilator.{u}) [IsPraedilator D] {X : Type u}
    [LinearOrder X] (d : D.Obj X) (c : D.Obj {s : X // s ∈ D.supp d})
    (hc : D.map (D.subtypeSuppOrderEmbedding d) c = d) : c = D.traceCode d :=
  (D.map (D.subtypeSuppOrderEmbedding d)).injective
    (hc.trans (D.map_subtypeSuppOrderEmbedding_traceCode d).symm)

/-- The trace preimage `D.traceCode d` has full support inside $\mathrm{supp}_X(d)$:
$\mathrm{supp}(\mathrm{traceCode}\;d) = \mathrm{Finset.univ}$. -/
@[simp, grind =]
theorem supp_traceCode_eq_univ (D : Praedilator.{u}) [IsPraedilator D] {X : Type u}
    [LinearOrder X] (d : D.Obj X) :
    D.supp (D.traceCode d) = Finset.univ := by
  ext s
  simp only [Finset.mem_univ, iff_true]
  have hs : s.1 ∈ D.supp (D.map (D.subtypeSuppOrderEmbedding d) (D.traceCode d)) := by
    rw [map_subtypeSuppOrderEmbedding_traceCode]
    exact s.2
  rw [D.supp_map, Finset.mem_map] at hs
  rcases hs with ⟨s', hs', heq⟩
  have hss' : s' = s := Subtype.ext heq
  rwa [← hss']

/-- If two order embeddings $g_1, g_2 : X \hookrightarrow_o Y$ agree on every element of the
support $\mathrm{supp}_X(d)$ of $d \in D(X)$, then $D(g_1)(d) = D(g_2)(d)$. -/
theorem map_congr_of_supp (D : Praedilator.{u}) [IsPraedilator D] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {d : D.Obj X} {g₁ g₂ : X ↪o Y}
    (h : ∀ s ∈ D.supp d, g₁ s = g₂ s) :
    D.map g₁ d = D.map g₂ d := by
  have htrans : (D.subtypeSuppOrderEmbedding d).trans g₁ =
      (D.subtypeSuppOrderEmbedding d).trans g₂ := by
    ext s
    exact h s.1 s.2
  conv_lhs => rw [← D.map_subtypeSuppOrderEmbedding_traceCode d]
  conv_rhs => rw [← D.map_subtypeSuppOrderEmbedding_traceCode d]
  rw [D.map_trans_apply, D.map_trans_apply, htrans]

/-- An order embedding $\pi : \Omega \hookrightarrow_o D(\Omega)$ together with a height function
$h : \Omega \to \mathbb{N}$ on a linear order $\Omega$ forms a $1$-fixed point of a praedilator
`D` if $\mathrm{Set.range}\;\pi = \{\alpha \in D(\Omega) \mid \forall s \in
\mathrm{supp}_\Omega(\alpha),\; \pi(s) < \alpha\}$ and $h(s) < h(t)$ whenever
$s \in \mathrm{supp}_\Omega(\pi(t))$. -/
def IsOneFixedPoint (D : Praedilator.{u}) {Ω : Type u} [LinearOrder Ω]
    (π : Ω ↪o D.Obj Ω) (h : Ω → ℕ) : Prop :=
  (∀ α : D.Obj Ω, α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α) ∧
  (∀ (t : Ω) {s : Ω}, s ∈ D.supp (π t) → h s < h t)

/-- Unfolding characterization of `Order.Praedilator.IsOneFixedPoint`. -/
@[simp, grind =]
theorem isOneFixedPoint_iff (D : Praedilator.{u}) {Ω : Type u} [LinearOrder Ω]
    (π : Ω ↪o D.Obj Ω) (h : Ω → ℕ) :
    D.IsOneFixedPoint π h ↔
      (∀ α : D.Obj Ω, α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α) ∧
      (∀ (t : Ω) {s : Ω}, s ∈ D.supp (π t) → h s < h t) :=
  Iff.rfl

/-- Range characterization projection of a $1$-fixed point `hF : D.IsOneFixedPoint π h`. -/
theorem IsOneFixedPoint.mem_range_iff {D : Praedilator.{u}} {Ω : Type u} [LinearOrder Ω]
    {π : Ω ↪o D.Obj Ω} {h : Ω → ℕ} (hF : D.IsOneFixedPoint π h) (α : D.Obj Ω) :
    α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α :=
  hF.1 α

/-- Support-height decrease projection of a $1$-fixed point `hF : D.IsOneFixedPoint π h`. -/
theorem IsOneFixedPoint.height_lt_of_mem_supp {D : Praedilator.{u}} {Ω : Type u} [LinearOrder Ω]
    {π : Ω ↪o D.Obj Ω} {h : Ω → ℕ} (hF : D.IsOneFixedPoint π h) (t : Ω) {s : Ω}
    (hs : s ∈ D.supp (π t)) : h s < h t :=
  hF.2 t hs

/-- **Rigidity of $1$-Fixed Point Embeddings**: if $(\Omega_1, \pi_1, h_1)$ is a $1$-fixed point
of a praedilator `D` and $\pi_2 : \Omega_2 \hookrightarrow_o D(\Omega_2)$ is an order embedding,
any two order embeddings $g_1, g_2 : \Omega_1 \hookrightarrow_o \Omega_2$ satisfying
$\pi_2 \circ g_i = D(g_i) \circ \pi_1$ are equal. -/
theorem IsOneFixedPoint.orderEmbedding_ext {D : Praedilator.{u}} [IsPraedilator D]
    {Ω₁ Ω₂ : Type u} [LinearOrder Ω₁] [LinearOrder Ω₂] {π₁ : Ω₁ ↪o D.Obj Ω₁} {h₁ : Ω₁ → ℕ}
    (hF₁ : D.IsOneFixedPoint π₁ h₁) (π₂ : Ω₂ ↪o D.Obj Ω₂) {g₁ g₂ : Ω₁ ↪o Ω₂}
    (hg₁ : ∀ t : Ω₁, π₂ (g₁ t) = D.map g₁ (π₁ t))
    (hg₂ : ∀ t : Ω₁, π₂ (g₂ t) = D.map g₂ (π₁ t)) : g₁ = g₂ := by
  have hall : ∀ n : ℕ, ∀ t : Ω₁, h₁ t < n → g₁ t = g₂ t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      exact False.elim (Nat.not_lt_zero _ ht)
    | succ n ih =>
      intro t ht
      apply π₂.injective
      rw [hg₁ t, hg₂ t]
      refine D.map_congr_of_supp (fun s hs ↦ ?_)
      exact ih s (Nat.lt_of_lt_of_le (hF₁.height_lt_of_mem_supp t hs) (Nat.le_of_lt_succ ht))
  ext t
  exact hall (h₁ t + 1) t (Nat.lt_succ_self _)

/-- When $\Omega$ is well-founded with respect to `<` and $\pi : \Omega \hookrightarrow_o D(\Omega)$
satisfies $\mathrm{Set.range}\;\pi = \{\alpha \in D(\Omega) \mid \forall s \in
\mathrm{supp}_\Omega(\alpha),\; \pi(s) < \alpha\}$, the canonical height function
$h(t) := \sup \{h(s) + 1 \mid s \in \mathrm{supp}_\Omega(\pi(t))\}$ is defined by well-founded
recursion on $\Omega$. -/
noncomputable def wellFoundedHeight (D : Praedilator.{u}) {Ω : Type u} [LinearOrder Ω]
    [WellFoundedLT Ω] (π : Ω ↪o D.Obj Ω)
    (hπ : ∀ α : D.Obj Ω, α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α) : Ω → ℕ :=
  (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).fix (fun t rec ↦
    (D.supp (π t)).attach.sup (fun s ↦
      rec s.1 (π.lt_iff_lt.mp ((hπ (π t)).mp ⟨t, rfl⟩ s.1 s.2)) + 1))

/-- Unfolding identity for `Order.Praedilator.wellFoundedHeight`. -/
lemma wellFoundedHeight_def (D : Praedilator.{u}) {Ω : Type u} [LinearOrder Ω]
    [WellFoundedLT Ω] (π : Ω ↪o D.Obj Ω)
    (hπ : ∀ α : D.Obj Ω, α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α) :
    D.wellFoundedHeight π hπ =
      (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).fix (fun t rec ↦
        (D.supp (π t)).attach.sup (fun s ↦
          rec s.1 (π.lt_iff_lt.mp ((hπ (π t)).mp ⟨t, rfl⟩ s.1 s.2)) + 1)) := rfl

/-- Unfolding equation for `wellFoundedHeight`:
$h(t) = \sup_{s \in \mathrm{supp}_\Omega(\pi(t))} (h(s) + 1)$. -/
theorem wellFoundedHeight_eq (D : Praedilator.{u}) {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (π : Ω ↪o D.Obj Ω)
    (hπ : ∀ α : D.Obj Ω, α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α) (t : Ω) :
    D.wellFoundedHeight π hπ t =
      (D.supp (π t)).sup (fun s ↦ D.wellFoundedHeight π hπ s + 1) := by
  conv_lhs =>
    unfold wellFoundedHeight
    rw [WellFounded.fix_eq]
  exact Finset.sup_attach (D.supp (π t)) (fun s ↦ D.wellFoundedHeight π hπ s + 1)

/-- **Automatic Height on Well-Founded Fixed Points**: if $\Omega$ is a well-ordered linear order
and $\pi : \Omega \hookrightarrow_o D(\Omega)$ satisfies $\mathrm{Set.range}\;\pi = \{\alpha \in
D(\Omega) \mid \forall s \in \mathrm{supp}_\Omega(\alpha),\; \pi(s) < \alpha\}$, then equipping
$(\Omega, \pi)$ with `D.wellFoundedHeight π hπ` yields a $1$-fixed point of `D`. -/
theorem isOneFixedPoint_wellFoundedHeight (D : Praedilator.{u}) {Ω : Type u} [LinearOrder Ω]
    [WellFoundedLT Ω] (π : Ω ↪o D.Obj Ω)
    (hπ : ∀ α : D.Obj Ω, α ∈ Set.range π ↔ ∀ s ∈ D.supp α, π s < α) :
    D.IsOneFixedPoint π (D.wellFoundedHeight π hπ) :=
  ⟨hπ, fun t {_} hs ↦ by
    rw [D.wellFoundedHeight_eq π hπ t]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun r ↦ D.wellFoundedHeight π hπ r + 1) hs)⟩

/-- On any linear order $A$, the identity embedding and constant-zero height form a $1$-fixed point
of the constant praedilator `Praedilator.const A`. -/
theorem isOneFixedPoint_const (A : Type u) [LinearOrder A] :
    (const A).IsOneFixedPoint (.refl (· ≤ ·)) (fun _ ↦ 0) :=
  ⟨fun α ↦ ⟨fun _ _ hs ↦ False.elim (Finset.notMem_empty _ hs), fun _ ↦ ⟨α, rfl⟩⟩,
    fun _ {_} hs ↦ False.elim (Finset.notMem_empty _ hs)⟩

/-- `Praedilator.IsOneFixedPoint` is non-tautological: the identity embedding on `ULift ℕ` fails
to be a $1$-fixed point of `Praedilator.id` for any height function. -/
theorem exists_not_isOneFixedPoint :
    ∃ (π : ULift.{u} ℕ ↪o id.{u}.Obj (ULift.{u} ℕ)) (h : ULift.{u} ℕ → ℕ),
      ¬ id.{u}.IsOneFixedPoint π h := by
  refine ⟨.refl (· ≤ ·), fun _ ↦ 0, fun hF ↦ ?_⟩
  have hlt := hF.height_lt_of_mem_supp (ULift.up 0) (Finset.mem_singleton_self (ULift.up 0))
  exact lt_irrefl 0 hlt

end Praedilator

namespace CantorNormalForm

/-- The formal Cantor normal form functor $X \mapsto \omega^X$ packaged as a Girard–Freund
praedilator (`Order.Praedilator`). -/
noncomputable def praedilator : Praedilator.{u} where
  Obj X _ := CantorNormalForm X
  instLinearOrderObj _ _ := inferInstance
  map f := CantorNormalForm.map f
  supp c := CantorNormalForm.supp c

/-- Unfolding identity for `Order.CantorNormalForm.praedilator`. -/
lemma praedilator_def :
    praedilator.{u} =
      ⟨fun X _ ↦ CantorNormalForm X, fun _ _ ↦ inferInstance,
        fun f ↦ CantorNormalForm.map f, fun c ↦ CantorNormalForm.supp c⟩ := rfl

/-- Action of `CantorNormalForm.praedilator` on an order embedding `f`. -/
@[simp, grind =]
theorem praedilator_map {X Y : Type u} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) :
    praedilator.{u}.map f = CantorNormalForm.map f := rfl

/-- Support of an element under `CantorNormalForm.praedilator`. -/
@[simp, grind =]
theorem praedilator_supp {X : Type u} [LinearOrder X] (c : praedilator.{u}.Obj X) :
    praedilator.{u}.supp c = CantorNormalForm.supp c := rfl

/-- The formal Cantor normal form functor `CantorNormalForm.praedilator` ($X \mapsto \omega^X$)
satisfies the Girard–Freund praedilator laws (`Order.IsPraedilator`). -/
instance instIsPraedilatorPraedilator : IsPraedilator praedilator.{u} where
  map_id' _ _ := CantorNormalForm.map_id
  map_comp' f g := CantorNormalForm.map_comp f g
  supp_map' f c := CantorNormalForm.supp_map f c
  mem_range_map_iff' f d := CantorNormalForm.mem_range_map_iff f d

/-- By Girard–Hirst's Theorem, `CantorNormalForm.praedilator` ($X \mapsto \omega^X$) is a Girard
dilator (`Order.IsDilator`). -/
instance instIsDilatorPraedilator : IsDilator praedilator.{u} where
  wellFoundedLT _ _ _ := inferInstanceAs (WellFoundedLT (CantorNormalForm _))

open Ordinal

/-- Every formal Cantor normal form $\alpha \in \omega^{\mathrm{ToType}(\varepsilon_0)}$ satisfies
the fixed-point range criterion $\alpha \in \mathrm{Set.range}(\pi) \iff \forall s \in
\mathrm{supp}(\alpha),\; \pi(s) < \alpha$ for
$\pi = \mathrm{epsilonZeroToTypeOrderIso}^{-1}$. -/
theorem epsilonZero_fixedPoint_range
    (α : praedilator.{u}.Obj (epsilon.{u} 0).ToType) :
    α ∈ Set.range epsilonZeroToTypeOrderIso.symm.toOrderEmbedding ↔
      ∀ s ∈ praedilator.{u}.supp α, epsilonZeroToTypeOrderIso.symm.toOrderEmbedding s < α := by
  let α' : CantorNormalForm (epsilon.{u} 0).ToType := α
  refine ⟨fun _ s hs ↦ ?_,
    fun _ ↦ ⟨epsilonZeroToTypeOrderIso α', epsilonZeroToTypeOrderIso.symm_apply_apply α'⟩⟩
  change epsilonZeroToTypeOrderIso.symm s < α'
  rw [← epsilonZeroToTypeOrderIso.lt_iff_lt, epsilonZeroToTypeOrderIso.apply_symm_apply,
    epsilonZeroToTypeOrderIso_apply, ← ToType.mk.symm.lt_iff_lt, ToType.mk.symm_apply_apply,
    ← Subtype.coe_lt_coe]
  let s₀ : Set.Iio (epsilon.{u} 0) := ToType.mk.symm s
  have hs₀_supp : s₀.1 ∈
      CantorNormalForm.supp
        (CantorNormalForm.map (OrderEmbedding.subtype (· ∈ Set.Iio (epsilon.{u} 0)))
          (CantorNormalForm.mapIso ToType.mk.symm α')) := by
    rw [CantorNormalForm.mem_supp_iff, CantorNormalForm.toList_map]
    refine List.mem_map_of_mem ?_
    rw [CantorNormalForm.mapIso_apply, CantorNormalForm.toList_map]
    exact List.mem_map_of_mem (CantorNormalForm.mem_supp_iff.mp hs)
  have hopow_le :
      ω ^ s₀.1 ≤ (epsilonZeroOrderIso (CantorNormalForm.mapIso ToType.mk.symm α')).1 := by
    rw [coe_epsilonZeroOrderIso]
    exact opow_le_evalOrdinal_of_mem_supp hs₀_supp
  have hs₀_lt_opow : s₀.1 < ω ^ s₀.1 :=
    lt_of_not_ge fun h ↦ (epsilon_zero_le_of_omega0_opow_le h).not_gt s₀.2
  exact hs₀_lt_opow.trans_le hopow_le

/-- **$\varepsilon_0$ as a Canonical $1$-Fixed Point**: `(Ordinal.epsilon 0).ToType` equipped with
`epsilonZeroToTypeOrderIso.symm.toOrderEmbedding` and its recursive Cantor tree-height is a
$1$-fixed point of `CantorNormalForm.praedilator`. -/
theorem isOneFixedPoint_epsilonZero :
    praedilator.{u}.IsOneFixedPoint epsilonZeroToTypeOrderIso.symm.toOrderEmbedding
      (praedilator.{u}.wellFoundedHeight epsilonZeroToTypeOrderIso.symm.toOrderEmbedding
        epsilonZero_fixedPoint_range) :=
  praedilator.{u}.isOneFixedPoint_wellFoundedHeight
    epsilonZeroToTypeOrderIso.symm.toOrderEmbedding epsilonZero_fixedPoint_range

/-- Nontrivial witness for `Praedilator.IsOneFixedPoint`: the Cantor normal form dilator admits a
$1$-fixed point on the nontrivial well-ordered carrier `(Ordinal.epsilon 0).ToType`. -/
theorem exists_isOneFixedPoint_nontrivial :
    ∃ (Ω : Type u) (_ : LinearOrder Ω) (_ : Nontrivial Ω)
      (π : Ω ↪o praedilator.{u}.Obj Ω) (h : Ω → ℕ),
      praedilator.{u}.IsOneFixedPoint π h := by
  have h1 : (1 : Ordinal.{u}) < epsilon.{u} 0 := by simpa using natCast_lt_epsilon 1 0
  have hnt : Nontrivial (epsilon.{u} 0).ToType :=
    ⟨⟨ToType.mk ⟨0, epsilon_pos 0⟩, ToType.mk ⟨1, h1⟩, fun h ↦ by
      have hval := congrArg Subtype.val (ToType.mk.injective h)
      simp at hval⟩⟩
  exact ⟨(epsilon.{u} 0).ToType, inferInstance, hnt,
    epsilonZeroToTypeOrderIso.symm.toOrderEmbedding,
    praedilator.{u}.wellFoundedHeight epsilonZeroToTypeOrderIso.symm.toOrderEmbedding
      epsilonZero_fixedPoint_range,
    isOneFixedPoint_epsilonZero⟩

end CantorNormalForm

namespace Praedilator

/-- Non-vacuity of `Order.IsPraedilator`: there exists an `Order.Praedilator` satisfying
`Order.IsPraedilator`. -/
theorem exists_isPraedilator : ∃ D : Praedilator.{u}, IsPraedilator D :=
  ⟨CantorNormalForm.praedilator, inferInstance⟩

/-- Non-tautology of `Order.IsPraedilator`: assigning empty support to the identity action on
linear orders violates the support-pullback range axiom along the strict shift on `ULift ℤ`, hence
fails `Order.IsPraedilator`. -/
theorem exists_not_isPraedilator : ∃ D : Praedilator.{u}, ¬ IsPraedilator D := by
  let D₀ : Praedilator.{u} :=
    { Obj := fun X _ ↦ X
      instLinearOrderObj := fun _ inst ↦ inst
      map := fun f ↦ f
      supp := fun _ ↦ ∅ }
  refine ⟨D₀, fun hD ↦ ?_⟩
  let f : ULift.{u} ℕ ↪o ULift.{u} ℤ :=
    { toFun := fun n ↦ ULift.up ((n.down : ℤ) + 1)
      inj' := fun a b h ↦ ULift.ext (by
        have h' : (a.down : ℤ) + 1 = (b.down : ℤ) + 1 := congrArg ULift.down h
        omega)
      map_rel_iff' := @fun a b ↦ by
        change (a.down : ℤ) + 1 ≤ (b.down : ℤ) + 1 ↔ a.down ≤ b.down
        omega }
  have hmem : (ULift.up 0 : D₀.Obj (ULift.{u} ℤ)) ∈ Set.range (D₀.map f) :=
    (@IsPraedilator.mem_range_map_iff' D₀ hD (ULift.{u} ℕ) (ULift.{u} ℤ) _ _ f (ULift.up 0)).mpr
      (fun _ hs ↦ False.elim (Finset.notMem_empty _ hs))
  rcases hmem with ⟨n, hn⟩
  have hn' : (n.down : ℤ) + 1 = 0 := congrArg ULift.down hn
  omega

/-- Non-vacuity of `Order.IsDilator`: there exists an `Order.Praedilator` satisfying
`Order.IsDilator`. -/
theorem exists_isDilator : ∃ D : Praedilator.{u}, IsDilator D :=
  ⟨CantorNormalForm.praedilator, inferInstance⟩

/-- Non-tautology of `Order.IsDilator`: `Praedilator.const (ULift ℤ)` satisfies
`Order.IsPraedilator` on a nontrivial carrier while failing to preserve well-foundedness, hence
fails `Order.IsDilator`. -/
theorem exists_not_isDilator : ∃ D : Praedilator.{u}, IsPraedilator D ∧ ¬ IsDilator D := by
  refine ⟨const (ULift.{u} ℤ), inferInstance, fun hD ↦ ?_⟩
  have hwf : WellFoundedLT (ULift.{u} ℤ) := @IsDilator.wellFoundedLT _ hD (ULift.{u} ℕ) _ _
  have hdesc : ∀ x : ULift.{u} ℤ, Acc (· < ·) x → ∀ n : ℤ, ULift.up n ≠ x := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro n hnx
      subst hnx
      have hlt : n - 1 < n := by omega
      exact ih (ULift.up (n - 1)) hlt (n - 1) rfl
  exact hdesc (ULift.up 0) (hwf.apply (ULift.up 0)) 0 rfl

end Praedilator

end Order

end PraedilatorAndFixedPoints
