module

public import Mathlib.Order.Circular.ZMod

/-!
# Circular Arcs, Cyclic Separation, and Monotone Circle Maps

This module develops closed circular arcs, cyclic separation pairs, cyclic-order-preserving maps,
circular order equivalences, and monotone circle maps (cyclic-order-preserving maps whose point
fibers are carriers of closed circular arcs), establishing reflection of strict cyclic betweenness
across fiber arcs and concrete finite-circle witnesses.

## Main declarations

- `Order.Circular.ClosedArc`, `Order.Circular.ClosedArc.IsProper`,
  `Order.Circular.ClosedArc.singleton`, `Order.Circular.ClosedArc.carrier`,
  `Order.Circular.ClosedArc.interiorSet`: closed circular arcs (including singleton arcs), proper
  arcs, carriers, and open interiors.
- `Order.Circular.AreCyclicallySeparated`: cyclic separation of point pairs $(a, c)$ and $(b, d)$
  into opposite open circular arcs.
- `Order.Circular.PreservesCyclicOrder`, `Order.Circular.CircleOrderEquiv`: cyclic-order-preserving
  maps and orientation-preserving circular order equivalences.
- `Order.Circular.IsMonotoneCircleMap`, `Order.Circular.MonotoneCircleMap`,
  `Order.Circular.MonotoneCircleMap.fiberArc`: unbundled and bundled monotone circle maps with
  closed-arc fibers.
- `Order.Circular.MonotoneCircleMap.sbtw_of_sbtw_of_mem_fiberArc`,
  `Order.Circular.MonotoneCircleMap.preservesCyclicOrder_of_exists_sbtw_fiberArc`: reflection of
  strict cyclic betweenness across fiber arcs and the family fiber-arc criterion for cyclic-order
  preservation.
- `Order.Circular.decidableBtwFin`, `Order.Circular.decidableSbtwFin`,
  `Order.Circular.collapseArcMap`: decidability helpers on `Fin n` and a concrete non-injective
  monotone circle map from `Fin 4` to `Fin 3`.
-/

namespace Order.Circular

@[expose] public section

section CircularArcsAndSeparation

/-- A closed arc (including degenerate singleton arcs) on a carrier $S$, specified by its leftmost
endpoint $\partial_l I$ and rightmost endpoint $\partial_r I$. -/
@[ext]
structure ClosedArc (S : Type*) where
  /-- The leftmost (clockwise starting) endpoint $\partial_l I$. -/
  leftEndpoint : S
  /-- The rightmost (counterclockwise ending) endpoint $\partial_r I$. -/
  rightEndpoint : S

namespace ClosedArc

variable {S : Type*}

/-- Left endpoint projection of a `ClosedArc` constructor. -/
@[simp]
lemma mk_leftEndpoint (a b : S) : (⟨a, b⟩ : ClosedArc S).leftEndpoint = a := rfl

/-- Right endpoint projection of a `ClosedArc` constructor. -/
@[simp]
lemma mk_rightEndpoint (a b : S) : (⟨a, b⟩ : ClosedArc S).rightEndpoint = b := rfl

/-- A closed arc $I$ is proper when its leftmost and rightmost endpoints are distinct. -/
def IsProper (I : ClosedArc S) : Prop :=
  I.leftEndpoint ≠ I.rightEndpoint

/-- Definitional formula for `ClosedArc.IsProper`. -/
lemma isProper_def (I : ClosedArc S) : I.IsProper = (I.leftEndpoint ≠ I.rightEndpoint) := rfl

/-- Unfolding characterization of `ClosedArc.IsProper`. -/
@[simp, grind =]
lemma isProper_iff (I : ClosedArc S) : I.IsProper ↔ I.leftEndpoint ≠ I.rightEndpoint := Iff.rfl

/-- The degenerate singleton closed arc at a point $x \in S$. -/
@[simps]
def singleton (x : S) : ClosedArc S := ⟨x, x⟩

/-- Definitional formula for `ClosedArc.singleton`. -/
lemma singleton_def (x : S) : singleton x = ⟨x, x⟩ := rfl

/-- When $S$ is nontrivial, the type `ClosedArc S` of closed arcs on $S$ is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (ClosedArc S) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  exact ⟨⟨x, x⟩, ⟨y, y⟩, fun h ↦ hxy (congrArg leftEndpoint h)⟩

end ClosedArc

variable {S : Type*} [CircularOrder S]

/-- In a circular order, strict cyclic betweenness `sbtw a b c` holds if and only if `btw a b c`
holds and $a, b, c$ are pairwise distinct ($a \neq b$, $b \neq c$, and $c \neq a$). -/
theorem sbtw_iff_btw_and_ne {a b c : S} :
    sbtw a b c ↔ btw a b c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  rw [sbtw_iff_btw_not_btw]
  refine ⟨fun ⟨hbtw, hnot⟩ ↦ ⟨hbtw, ?_, ?_, ?_⟩, fun ⟨hbtw, hab, hbc, hca⟩ ↦ ⟨hbtw, ?_⟩⟩
  · rintro rfl; exact hnot (btw_refl_right c a)
  · rintro rfl; exact hnot (btw_refl_left b a)
  · rintro rfl; exact hnot (btw_refl_left_right c b)
  · intro hcba
    rcases btw_antisymm hbtw hcba with rfl | rfl | rfl
    · exact hab rfl
    · exact hbc rfl
    · exact hca rfl

/-- If `sbtw a b c` holds in a circular order, then the outer endpoints $a$ and $c$ are distinct. -/
lemma ne_endpoints_of_sbtw {a b c : S} (h : sbtw a b c) : a ≠ c :=
  (sbtw_iff_btw_and_ne.mp h).2.2.2.symm

/-- If `sbtw a b c` holds in a circular order, then $a \neq b$. -/
lemma ne_left_of_sbtw {a b c : S} (h : sbtw a b c) : a ≠ b :=
  (sbtw_iff_btw_and_ne.mp h).2.1

/-- If `sbtw a b c` holds in a circular order, then $b \neq c$. -/
lemma ne_right_of_sbtw {a b c : S} (h : sbtw a b c) : b ≠ c :=
  (sbtw_iff_btw_and_ne.mp h).2.2.1

/-- In a circular order, the open circular interval `Set.cIoo a a` with equal endpoints is empty. -/
@[simp]
lemma cIoo_self (a : S) : Set.cIoo a a = ∅ := by
  ext x; simp [sbtw_irrefl_left_right]

/-- In a circular order, the closed circular interval `Set.cIcc a a` with equal endpoints is the
entire carrier `Set.univ`. -/
@[simp]
lemma cIcc_self (a : S) : Set.cIcc a a = Set.univ := by
  ext x; simp [btw_refl_left_right]

namespace ClosedArc

/-- The underlying point set of a closed arc $I$ on $S$: `{I.leftEndpoint}` when the endpoints
coincide, and `{x | btw I.leftEndpoint x I.rightEndpoint}` when $I$ is proper. -/
def carrier (I : ClosedArc S) : Set S :=
  { x : S | x = I.leftEndpoint ∨
    (I.leftEndpoint ≠ I.rightEndpoint ∧ btw I.leftEndpoint x I.rightEndpoint) }

/-- Definitional formula for `ClosedArc.carrier`. -/
lemma carrier_def (I : ClosedArc S) :
    I.carrier = { x : S | x = I.leftEndpoint ∨
      (I.leftEndpoint ≠ I.rightEndpoint ∧ btw I.leftEndpoint x I.rightEndpoint) } := rfl

/-- Membership characterization of `ClosedArc.carrier`. -/
@[grind =]
lemma mem_carrier_iff (I : ClosedArc S) {x : S} :
    x ∈ I.carrier ↔ x = I.leftEndpoint ∨
      (I.leftEndpoint ≠ I.rightEndpoint ∧ btw I.leftEndpoint x I.rightEndpoint) := Iff.rfl

/-- The open interior `Set.cIoo I.leftEndpoint I.rightEndpoint` of a closed arc $I$. -/
def interiorSet (I : ClosedArc S) : Set S :=
  Set.cIoo I.leftEndpoint I.rightEndpoint

/-- Definitional formula for `ClosedArc.interiorSet`. -/
lemma interiorSet_def (I : ClosedArc S) :
    I.interiorSet = Set.cIoo I.leftEndpoint I.rightEndpoint := rfl

/-- Membership characterization of `ClosedArc.interiorSet` via strict cyclic betweenness. -/
@[grind =]
lemma mem_interiorSet_iff (I : ClosedArc S) {x : S} :
    x ∈ I.interiorSet ↔ sbtw I.leftEndpoint x I.rightEndpoint := Set.mem_cIoo

/-- The carrier of the singleton closed arc `ClosedArc.singleton a` is `{a}`. -/
@[simp]
lemma carrier_singleton (a : S) : (singleton a).carrier = {a} := by
  ext x; simp [singleton, carrier]

/-- The open interior of the singleton closed arc `ClosedArc.singleton a` is empty. -/
@[simp]
lemma interiorSet_singleton (a : S) : (singleton a).interiorSet = ∅ :=
  cIoo_self a

/-- When $I$ is a proper closed arc, its carrier coincides with the closed circular interval
`Set.cIcc I.leftEndpoint I.rightEndpoint`. -/
theorem carrier_eq_cIcc_of_isProper {I : ClosedArc S} (h : I.IsProper) :
    I.carrier = Set.cIcc I.leftEndpoint I.rightEndpoint := by
  ext x
  simp only [carrier, Set.mem_cIcc, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ hx.elim (fun h1 ↦ h1 ▸ btw_refl_left _ _) And.right, fun hx ↦ Or.inr ⟨h, hx⟩⟩

/-- The leftmost endpoint of any closed arc $I$ belongs to `I.carrier`. -/
@[simp]
lemma leftEndpoint_mem_carrier (I : ClosedArc S) : I.leftEndpoint ∈ I.carrier :=
  Or.inl rfl

/-- The rightmost endpoint of any closed arc $I$ belongs to `I.carrier`. -/
@[simp]
lemma rightEndpoint_mem_carrier (I : ClosedArc S) : I.rightEndpoint ∈ I.carrier :=
  (eq_or_ne I.leftEndpoint I.rightEndpoint).elim (fun h ↦ Or.inl h.symm)
    (fun h ↦ Or.inr ⟨h, btw_refl_right _ _⟩)

/-- The carrier of every closed arc $I$ is nonempty. -/
lemma carrier_nonempty (I : ClosedArc S) : I.carrier.Nonempty :=
  ⟨I.leftEndpoint, I.leftEndpoint_mem_carrier⟩

/-- The open interior of any closed arc $I$ is contained in `I.carrier`. -/
lemma interiorSet_subset_carrier (I : ClosedArc S) : I.interiorSet ⊆ I.carrier :=
  fun _ hx ↦ Or.inr ⟨ne_endpoints_of_sbtw hx, hx.btw⟩

/-- The leftmost endpoint of $I$ does not belong to its open interior `I.interiorSet`. -/
@[simp]
lemma leftEndpoint_notMem_interiorSet (I : ClosedArc S) : I.leftEndpoint ∉ I.interiorSet :=
  sbtw_irrefl_left

/-- The rightmost endpoint of $I$ does not belong to its open interior `I.interiorSet`. -/
@[simp]
lemma rightEndpoint_notMem_interiorSet (I : ClosedArc S) : I.rightEndpoint ∉ I.interiorSet :=
  sbtw_irrefl_right

end ClosedArc

/-- Two pairs $(a, c)$ and $(b, d)$ in a cyclically ordered set $S$ are *cyclically separated* if
$b$ and $d$ lie in opposite open circular arcs between $a$ and $c$. -/
def AreCyclicallySeparated (a b c d : S) : Prop :=
  (sbtw a b c ∧ sbtw c d a) ∨ (sbtw a d c ∧ sbtw c b a)

/-- Definitional formula for `AreCyclicallySeparated`. -/
lemma areCyclicallySeparated_def (a b c d : S) :
    AreCyclicallySeparated a b c d =
      ((sbtw a b c ∧ sbtw c d a) ∨ (sbtw a d c ∧ sbtw c b a)) := rfl

/-- Unfolding characterization of `AreCyclicallySeparated`. -/
@[simp, grind =]
lemma areCyclicallySeparated_iff {a b c d : S} :
    AreCyclicallySeparated a b c d ↔
      (sbtw a b c ∧ sbtw c d a) ∨ (sbtw a d c ∧ sbtw c b a) := Iff.rfl

/-- Cyclic separation of $(a, c)$ and $(b, d)$ is symmetric with respect to swapping $b$ and $d$. -/
theorem AreCyclicallySeparated.symm_pair {a b c d : S}
    (h : AreCyclicallySeparated a b c d) : AreCyclicallySeparated a d c b :=
  h.symm

/-- Cyclic separation is preserved under cyclic shift `(a, b, c, d) ↦ (b, c, d, a)`, i.e.
interchanging the roles of the two pairs. -/
theorem AreCyclicallySeparated.comm_pairs {a b c d : S}
    (h : AreCyclicallySeparated a b c d) : AreCyclicallySeparated b c d a := by
  rcases h with ⟨habc, hcda⟩ | ⟨hadc, hcba⟩
  · exact Or.inl ⟨(hcda.trans_right habc.cyclic_right).cyclic_right,
      (habc.trans_right hcda.cyclic_right).cyclic_right⟩
  · exact Or.inr ⟨(hadc.trans_right hcba.cyclic_right).cyclic_right,
      (hcba.trans_right hadc.cyclic_right).cyclic_right⟩

/-- Characterization of cyclic separation via membership in the complementary open circular
intervals `Set.cIoo a c` and `Set.cIoo c a`. -/
theorem areCyclicallySeparated_iff_mem_cIoo {a b c d : S} :
    AreCyclicallySeparated a b c d ↔
      (b ∈ Set.cIoo a c ∧ d ∈ Set.cIoo c a) ∨ (d ∈ Set.cIoo a c ∧ b ∈ Set.cIoo c a) :=
  Iff.rfl

end CircularArcsAndSeparation

section MonotoneCircleMaps

/-- An orientation-preserving circular order equivalence between $S_1$ and $S_2$. -/
@[ext]
structure CircleOrderEquiv (S₁ S₂ : Type*) [CircularOrder S₁] [CircularOrder S₂]
    extends S₁ ≃ S₂ where
  /-- Preservation of non-strict cyclic betweenness `btw` by the forward map. -/
  map_btw' : ∀ {a b c : S₁}, btw a b c → btw (toFun a) (toFun b) (toFun c)

/-- Bundled monotone map between cyclically ordered sets $S_1$ and $S_2$: a cyclic-order-preserving
map whose point preimages are carriers of closed circular arcs. -/
@[ext]
structure MonotoneCircleMap (S₁ S₂ : Type*) [CircularOrder S₁] [CircularOrder S₂] where
  /-- The underlying map from $S_1$ to $S_2$. -/
  toFun : S₁ → S₂
  /-- Preservation of non-strict cyclic betweenness `btw` by `toFun`. -/
  map_btw' : ∀ {a b c : S₁}, btw a b c → btw (toFun a) (toFun b) (toFun c)
  /-- Existence of a closed arc representing each point fiber $g^{-1}(\{\xi\})$. -/
  exists_fiberArc' : ∀ ξ : S₂, ∃ I : ClosedArc S₁, toFun ⁻¹' {ξ} = I.carrier

variable {S₁ S₂ S₃ : Type*} [CircularOrder S₁] [CircularOrder S₂] [CircularOrder S₃]

/-- A map $f : S_1 \to S_2$ between cyclically ordered sets *preserves the cyclic order* if it
preserves non-strict cyclic betweenness `btw`. -/
def PreservesCyclicOrder (f : S₁ → S₂) : Prop :=
  ∀ ⦃a b c : S₁⦄, btw a b c → btw (f a) (f b) (f c)

/-- Definitional unfolding of `PreservesCyclicOrder`. -/
lemma preservesCyclicOrder_def (f : S₁ → S₂) :
    PreservesCyclicOrder f = (∀ ⦃a b c : S₁⦄, btw a b c → btw (f a) (f b) (f c)) := rfl

/-- Unfolding `PreservesCyclicOrder f` as preservation of non-strict cyclic betweenness `btw`. -/
@[simp, grind =]
lemma preservesCyclicOrder_iff {f : S₁ → S₂} :
    PreservesCyclicOrder f ↔ ∀ ⦃a b c : S₁⦄, btw a b c → btw (f a) (f b) (f c) := Iff.rfl

/-- The identity map on $S_1$ preserves the cyclic order. -/
lemma PreservesCyclicOrder.id : PreservesCyclicOrder (fun x : S₁ ↦ x) :=
  fun _ _ _ h ↦ h

/-- The composition of cyclic-order-preserving maps preserves the cyclic order. -/
lemma PreservesCyclicOrder.comp {g : S₂ → S₃} {f : S₁ → S₂}
    (hg : PreservesCyclicOrder g) (hf : PreservesCyclicOrder f) :
    PreservesCyclicOrder (g ∘ f) :=
  fun _ _ _ h ↦ hg (hf h)

/-- Any cyclic-order-preserving map reflects strict cyclic betweenness `sbtw`. -/
theorem PreservesCyclicOrder.sbtw_of_sbtw {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    {a b c : S₁} (h : sbtw (f a) (f b) (f c)) : sbtw a b c := by
  rw [sbtw_iff_not_btw] at h ⊢
  exact fun hcba ↦ h (hf hcba)

/-- Any cyclic-order-preserving map reflects strict cyclic betweenness `sbtw` into `btw`. -/
theorem PreservesCyclicOrder.btw_of_sbtw {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    {a b c : S₁} (h : sbtw (f a) (f b) (f c)) : btw a b c :=
  (hf.sbtw_of_sbtw h).btw

/-- An injective cyclic-order-preserving map preserves and reflects non-strict cyclic betweenness
`btw`. -/
theorem PreservesCyclicOrder.btw_iff_of_injective {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    (hinj : Function.Injective f) {a b c : S₁} :
    btw (f a) (f b) (f c) ↔ btw a b c := by
  refine ⟨fun h ↦ ?_, fun h ↦ hf h⟩
  rcases btw_total a b c with habc | hcba
  · exact habc
  · rcases btw_antisymm h (hf hcba) with hfab | hfbc | hfca
    · rw [hinj hfab]; exact btw_refl_left b c
    · rw [hinj hfbc]; exact btw_refl_right a c
    · rw [hinj hfca]; exact btw_refl_left_right a b

/-- An injective cyclic-order-preserving map preserves and reflects strict cyclic betweenness
`sbtw`. -/
theorem PreservesCyclicOrder.sbtw_iff_of_injective {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    (hinj : Function.Injective f) {a b c : S₁} :
    sbtw (f a) (f b) (f c) ↔ sbtw a b c := by
  rw [sbtw_iff_not_btw, sbtw_iff_not_btw, hf.btw_iff_of_injective hinj]

/-- If the forward map of a bijection $e : S_1 \simeq S_2$ preserves the cyclic order, then its
inverse $e^{-1}$ also preserves the cyclic order. -/
theorem PreservesCyclicOrder.symm_of_equiv {e : S₁ ≃ S₂} (he : PreservesCyclicOrder e) :
    PreservesCyclicOrder e.symm := by
  intro a b c h
  rwa [← he.btw_iff_of_injective e.injective, e.apply_symm_apply, e.apply_symm_apply,
    e.apply_symm_apply]

namespace CircleOrderEquiv

/-- `EquivLike` instance for `CircleOrderEquiv`. -/
instance instEquivLike : EquivLike (CircleOrderEquiv S₁ S₂) S₁ S₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h₁ h₂ := CircleOrderEquiv.ext h₁ h₂

/-- Applying a `CircleOrderEquiv` constructed from `e` evaluates `e`. -/
@[simp, grind =]
lemma mk_apply (e : S₁ ≃ S₂)
    (h : ∀ {a b c : S₁}, btw a b c → btw (e a) (e b) (e c)) (x : S₁) :
    (⟨e, h⟩ : CircleOrderEquiv S₁ S₂) x = e x := rfl

/-- A circular order equivalence preserves `btw`. -/
lemma map_btw (e : CircleOrderEquiv S₁ S₂) {a b c : S₁} (h : btw a b c) :
    btw (e a) (e b) (e c) :=
  e.map_btw' h

/-- The forward map of any `CircleOrderEquiv` preserves the cyclic order. -/
lemma preservesCyclicOrder (e : CircleOrderEquiv S₁ S₂) : PreservesCyclicOrder e :=
  fun _ _ _ h ↦ e.map_btw h

/-- A circular order equivalence preserves and reflects `btw`. -/
@[simp]
lemma map_btw_iff (e : CircleOrderEquiv S₁ S₂) {a b c : S₁} :
    btw (e a) (e b) (e c) ↔ btw a b c :=
  e.preservesCyclicOrder.btw_iff_of_injective (EquivLike.injective e)

/-- A circular order equivalence preserves and reflects strict cyclic betweenness `sbtw`. -/
@[simp]
lemma map_sbtw_iff (e : CircleOrderEquiv S₁ S₂) {a b c : S₁} :
    sbtw (e a) (e b) (e c) ↔ sbtw a b c :=
  e.preservesCyclicOrder.sbtw_iff_of_injective (EquivLike.injective e)

/-- Coercing the underlying `Equiv` of a `CircleOrderEquiv` agrees with coercing the
equivalence itself. -/
@[simp, grind =]
lemma coe_toEquiv (e : CircleOrderEquiv S₁ S₂) : ⇑e.toEquiv = e := rfl

/-- The underlying `Equiv` of a `CircleOrderEquiv` constructed from `e` is `e`. -/
@[simp]
lemma mk_toEquiv (e : S₁ ≃ S₂)
    (h : ∀ {a b c : S₁}, btw a b c → btw (e a) (e b) (e c)) :
    (⟨e, h⟩ : CircleOrderEquiv S₁ S₂).toEquiv = e := rfl

variable (S₁) in
/-- The identity circular order equivalence on $S_1$. -/
def refl : CircleOrderEquiv S₁ S₁ where
  toEquiv := Equiv.refl S₁
  map_btw' h := h

/-- Definitional unfolding of `CircleOrderEquiv.refl`. -/
lemma refl_def : refl S₁ = ⟨Equiv.refl S₁, fun h ↦ h⟩ := rfl

/-- The identity `CircleOrderEquiv` acts as the identity function. -/
@[simp, grind =]
lemma refl_apply (x : S₁) : refl S₁ x = x := rfl

/-- The inverse of a `CircleOrderEquiv`, which preserves the cyclic order. -/
def symm (e : CircleOrderEquiv S₁ S₂) : CircleOrderEquiv S₂ S₁ where
  toEquiv := e.toEquiv.symm
  map_btw' h := PreservesCyclicOrder.symm_of_equiv (e := e.toEquiv) e.preservesCyclicOrder h

/-- Definitional unfolding of `CircleOrderEquiv.symm`. -/
lemma symm_def (e : CircleOrderEquiv S₁ S₂) :
    e.symm = ⟨e.toEquiv.symm,
      fun h ↦ PreservesCyclicOrder.symm_of_equiv (e := e.toEquiv) e.preservesCyclicOrder h⟩ := rfl

/-- Applying the inverse of a `CircleOrderEquiv` constructed from `e` evaluates `e.symm`. -/
@[simp, grind =]
lemma symm_apply (e : S₁ ≃ S₂)
    (h : ∀ {a b c : S₁}, btw a b c → btw (e a) (e b) (e c)) (y : S₂) :
    (⟨e, h⟩ : CircleOrderEquiv S₁ S₂).symm y = e.symm y := rfl

/-- Applying the inverse of `e.toEquiv` agrees with applying `e.symm`. -/
@[simp, grind =]
lemma toEquiv_symm_apply (e : CircleOrderEquiv S₁ S₂) (y : S₂) :
    e.toEquiv.symm y = e.symm y := rfl

/-- Taking the inverse of a `CircleOrderEquiv` twice recovers the original equivalence. -/
@[simp]
lemma symm_symm (e : CircleOrderEquiv S₁ S₂) : e.symm.symm = e := rfl

/-- Composing a `CircleOrderEquiv` with its inverse on the left yields the identity. -/
@[simp]
lemma symm_apply_apply (e : CircleOrderEquiv S₁ S₂) (x : S₁) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Composing a `CircleOrderEquiv` with its inverse on the right yields the identity. -/
@[simp]
lemma apply_symm_apply (e : CircleOrderEquiv S₁ S₂) (y : S₂) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- The inverse of any `CircleOrderEquiv` preserves the cyclic order. -/
lemma preservesCyclicOrder_symm (e : CircleOrderEquiv S₁ S₂) : PreservesCyclicOrder e.symm :=
  e.symm.preservesCyclicOrder

/-- Composition of two `CircleOrderEquiv`s. -/
def trans (e₁ : CircleOrderEquiv S₁ S₂) (e₂ : CircleOrderEquiv S₂ S₃) :
    CircleOrderEquiv S₁ S₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_btw' h := e₂.map_btw (e₁.map_btw h)

/-- Definitional unfolding of `CircleOrderEquiv.trans`. -/
lemma trans_def (e₁ : CircleOrderEquiv S₁ S₂) (e₂ : CircleOrderEquiv S₂ S₃) :
    e₁.trans e₂ = ⟨e₁.toEquiv.trans e₂.toEquiv, fun h ↦ e₂.map_btw (e₁.map_btw h)⟩ := rfl

/-- Applying the composition `e₁.trans e₂` applies `e₁` followed by `e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : CircleOrderEquiv S₁ S₂) (e₂ : CircleOrderEquiv S₂ S₃) (x : S₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

end CircleOrderEquiv

/-- A map $g : S_1 \to S_2$ between cyclically ordered sets is a *monotone circle map* if it
preserves the cyclic order and each point fiber $g^{-1}(\{\xi\})$ is the carrier of a closed arc on
$S_1$. -/
def IsMonotoneCircleMap (g : S₁ → S₂) : Prop :=
  PreservesCyclicOrder g ∧ ∀ ξ : S₂, ∃ I : ClosedArc S₁, g ⁻¹' {ξ} = I.carrier

/-- Definitional unfolding of `IsMonotoneCircleMap`. -/
lemma isMonotoneCircleMap_def (g : S₁ → S₂) :
    IsMonotoneCircleMap g =
      (PreservesCyclicOrder g ∧ ∀ ξ : S₂, ∃ I : ClosedArc S₁, g ⁻¹' {ξ} = I.carrier) := rfl

/-- Characterization of `IsMonotoneCircleMap g` as cyclic-order preservation with closed-arc
point fibers. -/
@[simp, grind =]
lemma isMonotoneCircleMap_iff {g : S₁ → S₂} :
    IsMonotoneCircleMap g ↔
      PreservesCyclicOrder g ∧ ∀ ξ : S₂, ∃ I : ClosedArc S₁, g ⁻¹' {ξ} = I.carrier := Iff.rfl

namespace MonotoneCircleMap

/-- `FunLike` instance for `MonotoneCircleMap`. -/
instance instFunLike : FunLike (MonotoneCircleMap S₁ S₂) S₁ S₂ where
  coe g := g.toFun
  coe_injective _ _ h := MonotoneCircleMap.ext h

/-- The underlying function field `g.toFun` coincides with the function coercion of `g`. -/
@[simp, grind =]
lemma toFun_eq_coe (g : MonotoneCircleMap S₁ S₂) : g.toFun = g := rfl

/-- Applying a `MonotoneCircleMap` constructed from `toFun` evaluates `toFun`. -/
@[simp, grind =]
lemma mk_apply (toFun : S₁ → S₂)
    (map_btw' : ∀ {a b c : S₁}, btw a b c → btw (toFun a) (toFun b) (toFun c))
    (exists_fiberArc' : ∀ ξ : S₂, ∃ I : ClosedArc S₁, toFun ⁻¹' {ξ} = I.carrier) (x : S₁) :
    (⟨toFun, map_btw', exists_fiberArc'⟩ : MonotoneCircleMap S₁ S₂) x = toFun x := rfl

/-- A `MonotoneCircleMap` preserves `btw`. -/
lemma map_btw (g : MonotoneCircleMap S₁ S₂) {a b c : S₁} (h : btw a b c) :
    btw (g a) (g b) (g c) :=
  g.map_btw' h

/-- Every `MonotoneCircleMap` preserves the cyclic order. -/
lemma preservesCyclicOrder (g : MonotoneCircleMap S₁ S₂) : PreservesCyclicOrder g :=
  fun _ _ _ h ↦ g.map_btw h

/-- Chosen closed arc $V_\xi$ on $S_1$ whose carrier equals the point fiber $g^{-1}(\{\xi\})$. -/
noncomputable def fiberArc (g : MonotoneCircleMap S₁ S₂) (ξ : S₂) : ClosedArc S₁ :=
  (g.exists_fiberArc' ξ).choose

/-- Definitional unfolding of `MonotoneCircleMap.fiberArc`. -/
lemma fiberArc_def (g : MonotoneCircleMap S₁ S₂) (ξ : S₂) :
    g.fiberArc ξ = (g.exists_fiberArc' ξ).choose := rfl

/-- Every point preimage of a `MonotoneCircleMap` equals the carrier of its chosen `fiberArc`. -/
lemma preimage_eq_carrier (g : MonotoneCircleMap S₁ S₂) (ξ : S₂) :
    g ⁻¹' {ξ} = (g.fiberArc ξ).carrier :=
  (g.exists_fiberArc' ξ).choose_spec

/-- Every bundled `MonotoneCircleMap` satisfies the unbundled predicate `IsMonotoneCircleMap`. -/
lemma isMonotoneCircleMap (g : MonotoneCircleMap S₁ S₂) : IsMonotoneCircleMap g :=
  ⟨g.preservesCyclicOrder, g.exists_fiberArc'⟩

variable (S₁) in
/-- The identity `MonotoneCircleMap` on $S_1$, whose fiber arcs are singletons. -/
protected def id : MonotoneCircleMap S₁ S₁ where
  toFun x := x
  map_btw' h := h
  exists_fiberArc' ξ := ⟨ClosedArc.singleton ξ, by ext x; simp [ClosedArc.carrier_singleton]⟩

/-- Definitional unfolding of `MonotoneCircleMap.id`. -/
lemma id_def :
    MonotoneCircleMap.id S₁ =
      ⟨fun x ↦ x, fun h ↦ h,
        fun ξ ↦ ⟨ClosedArc.singleton ξ, by ext x; simp [ClosedArc.carrier_singleton]⟩⟩ := rfl

/-- The identity `MonotoneCircleMap` acts as the identity function. -/
@[simp, grind =]
lemma id_apply (x : S₁) : MonotoneCircleMap.id S₁ x = x := rfl

/-- Membership in `(g.fiberArc ξ).carrier` is equivalent to `g x = ξ`. -/
@[grind =]
lemma mem_fiberArc_carrier_iff (g : MonotoneCircleMap S₁ S₂) {ξ : S₂} {x : S₁} :
    x ∈ (g.fiberArc ξ).carrier ↔ g x = ξ := by
  rw [← g.preimage_eq_carrier ξ, Set.mem_preimage, Set.mem_singleton_iff]

/-- Every `MonotoneCircleMap` is surjective. -/
theorem surjective (g : MonotoneCircleMap S₁ S₂) : Function.Surjective g :=
  fun ξ ↦ ⟨(g.fiberArc ξ).leftEndpoint,
    g.mem_fiberArc_carrier_iff.mp (ClosedArc.leftEndpoint_mem_carrier _)⟩

/-- Distinct points in $S_2$ have disjoint fiber arc carriers. -/
theorem disjoint_fiberArc_carrier (g : MonotoneCircleMap S₁ S₂) {ξ₁ ξ₂ : S₂} (hne : ξ₁ ≠ ξ₂) :
    Disjoint (g.fiberArc ξ₁).carrier (g.fiberArc ξ₂).carrier :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((g.mem_fiberArc_carrier_iff.mp hx₁).symm.trans (g.mem_fiberArc_carrier_iff.mp hx₂))

/-- Reflection of strict cyclic betweenness `sbtw` into `btw` across fiber arcs of a monotone
circle map. -/
theorem btw_of_sbtw_of_mem_fiberArc (f : MonotoneCircleMap S₁ S₂) {x₁ x₂ x₃ : S₁} {y₁ y₂ y₃ : S₂}
    (hy : sbtw y₁ y₂ y₃) (hx₁ : x₁ ∈ (f.fiberArc y₁).carrier)
    (hx₂ : x₂ ∈ (f.fiberArc y₂).carrier) (hx₃ : x₃ ∈ (f.fiberArc y₃).carrier) :
    btw x₁ x₂ x₃ := by
  rw [f.mem_fiberArc_carrier_iff] at hx₁ hx₂ hx₃
  subst hx₁ hx₂ hx₃
  exact f.preservesCyclicOrder.btw_of_sbtw hy

/-- Reflection of strict cyclic betweenness `sbtw` across fiber arcs of a monotone circle map. -/
theorem sbtw_of_sbtw_of_mem_fiberArc (f : MonotoneCircleMap S₁ S₂) {x₁ x₂ x₃ : S₁} {y₁ y₂ y₃ : S₂}
    (hy : sbtw y₁ y₂ y₃) (hx₁ : x₁ ∈ (f.fiberArc y₁).carrier)
    (hx₂ : x₂ ∈ (f.fiberArc y₂).carrier) (hx₃ : x₃ ∈ (f.fiberArc y₃).carrier) :
    sbtw x₁ x₂ x₃ :=
  sbtw_iff_btw_and_ne.mpr ⟨f.btw_of_sbtw_of_mem_fiberArc hy hx₁ hx₂ hx₃,
    (f.disjoint_fiberArc_carrier (ne_left_of_sbtw hy)).ne_of_mem hx₁ hx₂,
    (f.disjoint_fiberArc_carrier (ne_right_of_sbtw hy)).ne_of_mem hx₂ hx₃,
    (f.disjoint_fiberArc_carrier (ne_endpoints_of_sbtw hy).symm).ne_of_mem hx₃ hx₁⟩

/-- Family fiber-arc criterion for cyclic-order preservation: if $(I_\lambda : S_1 \to C_\lambda)$
is a family of monotone circle maps, $T_0(x)$ lies in the fiber arc of $I_\lambda$ over
$\mathrm{eval}(x)_\lambda$ for all $x$ and $\lambda$, and every strictly ordered triple in $X$ has
strictly ordered evaluations at some index $\lambda$, then $T_0$ preserves the cyclic order. -/
theorem preservesCyclicOrder_of_exists_sbtw_fiberArc
    {X Leaf : Type*} {LeafCircle : Leaf → Type*}
    [CircularOrder X] [∀ lam : Leaf, CircularOrder (LeafCircle lam)]
    (I : ∀ lam : Leaf, MonotoneCircleMap S₁ (LeafCircle lam))
    (eval : X → ∀ lam : Leaf, LeafCircle lam) {T₀ : X → S₁}
    (hmem : ∀ (x : X) (lam : Leaf), T₀ x ∈ ((I lam).fiberArc (eval x lam)).carrier)
    (hsbtw : ∀ ⦃x₁ x₂ x₃ : X⦄, sbtw x₁ x₂ x₃ →
      ∃ lam : Leaf, sbtw (eval x₁ lam) (eval x₂ lam) (eval x₃ lam)) :
    PreservesCyclicOrder T₀ := by
  intro x₁ x₂ x₃ hbtw
  rcases eq_or_ne x₁ x₂ with rfl | h12; · exact btw_refl_left _ _
  rcases eq_or_ne x₂ x₃ with rfl | h23; · exact btw_refl_right _ _
  rcases eq_or_ne x₃ x₁ with rfl | h31; · exact btw_refl_left_right _ _
  obtain ⟨lam, hlam⟩ := hsbtw (sbtw_iff_btw_and_ne.mpr ⟨hbtw, h12, h23, h31⟩)
  exact (I lam).btw_of_sbtw_of_mem_fiberArc hlam (hmem x₁ lam) (hmem x₂ lam) (hmem x₃ lam)

end MonotoneCircleMap

/-- A map $g : S_1 \to S_2$ satisfies `IsMonotoneCircleMap` if and only if it is the underlying
function of a bundled `MonotoneCircleMap`. -/
theorem isMonotoneCircleMap_iff_exists_monotoneCircleMap {g : S₁ → S₂} :
    IsMonotoneCircleMap g ↔ ∃ G : MonotoneCircleMap S₁ S₂, ⇑G = g :=
  ⟨fun ⟨hpres, hfib⟩ ↦ ⟨⟨g, fun h ↦ hpres h, hfib⟩, rfl⟩,
    fun ⟨G, hG⟩ ↦ hG ▸ G.isMonotoneCircleMap⟩

end MonotoneCircleMaps

section NonVacuityWitnesses

/-- Decidability of `btw` on `Fin n` via `Fin.btw_iff` (exported as an `@[instance_reducible] def`
for local activation rather than a global instance). -/
@[instance_reducible]
def decidableBtwFin {n : ℕ} (a b c : Fin n) : Decidable (btw a b c) :=
  decidable_of_iff ((a ≤ b ∧ b ≤ c) ∨ (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b)) Fin.btw_iff.symm

/-- Decidability of `sbtw` on `Fin n` via `Fin.sbtw_iff` (exported as an `@[instance_reducible] def`
for local activation rather than a global instance). -/
@[instance_reducible]
def decidableSbtwFin {n : ℕ} (a b c : Fin n) : Decidable (sbtw a b c) :=
  decidable_of_iff ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) Fin.sbtw_iff.symm

attribute [local instance] decidableBtwFin decidableSbtwFin

/-- Underlying map from `Fin 4` to `Fin 3` collapsing the proper closed arc `⟨0, 1⟩` onto `0`. -/
@[simp]
def collapseArcFun : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

/-- Closed fiber arc assignment on `Fin 3` for `collapseArcFun`. -/
@[simp]
def collapseArcFiber : Fin 3 → ClosedArc (Fin 4)
  | 0 => ⟨0, 1⟩
  | 1 => ⟨2, 2⟩
  | 2 => ⟨3, 3⟩

/-- Non-injective bundled monotone circle map from `Fin 4` to `Fin 3` collapsing the proper closed
arc `⟨0, 1⟩` onto `0`. -/
@[simp]
def collapseArcMap : MonotoneCircleMap (Fin 4) (Fin 3) where
  toFun := collapseArcFun
  map_btw' := by
    intro a b c; revert a b c; decide
  exists_fiberArc' ξ := ⟨collapseArcFiber ξ, by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ClosedArc.carrier, Set.mem_ofPred_eq]
    revert ξ x; decide⟩

/-- Positive witness on `Fin 4`: the closed arc `⟨0, 1⟩` is proper. -/
theorem isProper_finFour_zero_one : (⟨0, 1⟩ : ClosedArc (Fin 4)).IsProper := by
  simp only [ClosedArc.isProper_iff]; decide

/-- Negative witness: no singleton closed arc `ClosedArc.singleton x` is proper. -/
theorem not_isProper_singleton {S : Type*} (x : S) : ¬ (ClosedArc.singleton x).IsProper :=
  fun h ↦ h rfl

/-- Positive witness on `Fin 4`: the alternating quadruple `(0, 1, 2, 3)` is cyclically
separated. -/
theorem areCyclicallySeparated_finFour : AreCyclicallySeparated (0 : Fin 4) 1 2 3 := by
  simp only [areCyclicallySeparated_iff]; decide

/-- Negative witness on `Fin 4`: the non-alternating quadruple `(0, 2, 1, 3)` is not cyclically
separated. -/
theorem not_areCyclicallySeparated_finFour : ¬ AreCyclicallySeparated (0 : Fin 4) 2 1 3 := by
  simp only [areCyclicallySeparated_iff]; decide

/-- Positive witness on `Fin 4 → Fin 3`: `collapseArcMap` satisfies `IsMonotoneCircleMap`. -/
theorem isMonotoneCircleMap_collapseArcMap : IsMonotoneCircleMap collapseArcMap :=
  collapseArcMap.isMonotoneCircleMap

/-- Negative witness on `Fin 4`: the transposition swapping `1` and `2` does not preserve the
canonical cyclic order. -/
theorem not_preservesCyclicOrder_swap_finFour :
    ¬ PreservesCyclicOrder (Equiv.swap (1 : Fin 4) 2) := by
  simp only [preservesCyclicOrder_iff]; decide

/-- Negative witness on `Fin 4`: the transposition swapping `1` and `2` is not a monotone circle
map. -/
theorem not_isMonotoneCircleMap_swap_finFour :
    ¬ IsMonotoneCircleMap (Equiv.swap (1 : Fin 4) 2) :=
  fun h ↦ not_preservesCyclicOrder_swap_finFour h.1

end NonVacuityWitnesses

end

end Order.Circular
