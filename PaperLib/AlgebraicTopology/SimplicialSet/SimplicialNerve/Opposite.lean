module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.CategoryTheory.Enriched.OppositeFunctor

/-!
# The simplicial nerve of an opposite simplicial category

For a linear order $J$, a path from $i$ to $j$ in the order dual $J^{\mathrm{od}}$ is a subset of
the interval $[i, j]_{J^{\mathrm{od}}} = [j, i]_J$ containing both endpoints, ordered by subset
inclusion. Preimage under the order-reversing involution $J \leftrightarrow J^{\mathrm{od}}$
therefore defines a covariant isomorphism of path posets from
$\mathrm{Path}_{J^{\mathrm{od}}}(i, j)$ to $\mathrm{Path}_J(j, i)$
(`CategoryTheory.SimplicialThickening.Path.dualFunctor` and
`CategoryTheory.SimplicialThickening.Path.dualInverse`). Passing to nerves on mapping spaces yields
mutually inverse simplicial functors `CategoryTheory.SimplicialThickening.toOpDual` and
`CategoryTheory.SimplicialThickening.fromOpDual` identifying the simplicial thickening of
$J^{\mathrm{od}}$ with the opposite simplicial category of the simplicial thickening of $J$,
naturally in monotone maps.

Combining this identification with the order-reversing involution `Fin.rev` on
$\mathrm{Fin}(n + 1)$ and opposite enriched functors yields the natural isomorphism
`CategoryTheory.SimplicialNerve.opIso` between `SimplicialNerve Cᵒᵖ` and `(SimplicialNerve C).op`
for any simplicial category `C`, compatible with enriched functoriality, with vertices and edges,
and with the comparison map `CategoryTheory.SimplicialNerve.fromNerve` from the ordinary nerve.

## Main declarations

* `CategoryTheory.EnrichedFunctor.unop`, `CategoryTheory.EnrichedFunctor.opEquiv`: recovery of an
  enriched functor `C ⥤ D` from an enriched functor `Cᵒᵖ ⥤ Dᵒᵖ` over a braided monoidal base.
* `CategoryTheory.SimplicialThickening.Path.dualEquiv`,
  `CategoryTheory.SimplicialThickening.Path.dualFunctor`,
  `CategoryTheory.SimplicialThickening.Path.dualInverse`: the covariant isomorphism between path
  posets in $J^{\mathrm{od}}$ and reversed-endpoint path posets in $J$.
* `CategoryTheory.SimplicialThickening.toOpDual`,
  `CategoryTheory.SimplicialThickening.fromOpDual`: mutually inverse simplicial functors between
  `SimplicialThickening Jᵒᵈ` and `(SimplicialThickening J)ᵒᵖ`.
* `CategoryTheory.SimplicialNerve.opIso`: the natural isomorphism
  `SimplicialNerve Cᵒᵖ ≅ (SimplicialNerve C).op`, together with naturality in simplicial functors,
  compatibility with `SimplicialNerve.fromNerve` and `CategoryTheory.nerve.opIso`, and explicit
  action on vertices and edges.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory BraidedCategory
  Opposite Simplicial

universe v₁ u₁ v u u₂ u₃

namespace CategoryTheory.EnrichedFunctor

section Unop

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type u₂} {D : Type u₃} [EnrichedCategory V C] [EnrichedCategory V D]

/-- Recover a `V`-enriched functor `C ⥤ D` from a `V`-enriched functor `Cᵒᵖ ⥤ Dᵒᵖ` by unwrapping
objects and reversing source and target on enriched hom-objects. -/
@[expose]
def unop (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) : EnrichedFunctor V C D where
  obj X := (F.obj (Opposite.op X)).unop
  map X Y := F.map (Opposite.op Y) (Opposite.op X)
  map_id X := F.map_id (Opposite.op X)
  map_comp X Y Z := by
    have h := F.map_comp (Opposite.op Z) (Opposite.op Y) (Opposite.op X)
    rw [eComp_op_eq_assoc, tensorHom_eComp_op_eq] at h
    exact (cancel_epi (β_ _ _).hom).1 h

/-- On objects, `F.unop` sends `X` to `(F.obj (Opposite.op X)).unop`. -/
@[simp, grind =]
lemma unop_obj (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) (X : C) :
    F.unop.obj X = (F.obj (Opposite.op X)).unop :=
  rfl

/-- On enriched hom-objects, `F.unop` acts on `X ⟶[V] Y` by
`F.map (Opposite.op Y) (Opposite.op X)`. -/
@[simp, grind =]
lemma unop_map (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) (X Y : C) :
    F.unop.map X Y = F.map (Opposite.op Y) (Opposite.op X) :=
  rfl

/-- Taking the opposite of an enriched functor `F` and unwrapping recovers `F`. -/
@[simp, grind =]
lemma unop_op (F : EnrichedFunctor V C D) : F.op.unop = F :=
  rfl

/-- Unwrapping an enriched functor `F : Cᵒᵖ ⥤ Dᵒᵖ` and taking the opposite recovers `F`. -/
@[simp, grind =]
lemma op_unop (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) : F.unop.op = F :=
  rfl

/-- Unwrapping the identity enriched functor on `Cᵒᵖ` yields the identity enriched functor
on `C`. -/
@[simp, grind =]
lemma unop_id : (EnrichedFunctor.id V Cᵒᵖ).unop = EnrichedFunctor.id V C :=
  rfl

/-- Unwrapping preserves composition of enriched functors between opposite enriched categories. -/
@[simp, grind =]
lemma unop_comp {E : Type*} [EnrichedCategory V E]
    (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) (G : EnrichedFunctor V Dᵒᵖ Eᵒᵖ) :
    (F.comp V G).unop = F.unop.comp V G.unop :=
  rfl

/-- Equivalence between `V`-enriched functors `C ⥤ D` and `V`-enriched functors `Cᵒᵖ ⥤ Dᵒᵖ` when
`V` is braided monoidal. -/
@[expose]
def opEquiv : EnrichedFunctor V C D ≃ EnrichedFunctor V Cᵒᵖ Dᵒᵖ where
  toFun := op
  invFun := unop
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit structural unfolding of `CategoryTheory.EnrichedFunctor.opEquiv`. -/
lemma opEquiv_def :
    (opEquiv : EnrichedFunctor V C D ≃ EnrichedFunctor V Cᵒᵖ Dᵒᵖ) =
      ⟨op, unop, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Forward application of `opEquiv` sends an enriched functor `F` to `F.op`. -/
@[simp, grind =]
lemma opEquiv_apply (F : EnrichedFunctor V C D) : opEquiv F = F.op :=
  rfl

/-- Inverse application of `opEquiv` sends an opposite enriched functor `F` to `F.unop`. -/
@[simp, grind =]
lemma opEquiv_symm_apply (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) : opEquiv.symm F = F.unop :=
  rfl

end Unop

end CategoryTheory.EnrichedFunctor

namespace CategoryTheory.SimplicialThickening

section OrderDual

variable {J : Type u} [LinearOrder J]

/-- Bijection between paths from `OrderDual.toDual i` to `OrderDual.toDual j` in `Jᵒᵈ` and paths
from `j` to `i` in `J`, given by preimage of the underlying subset under `OrderDual.toDual`. -/
@[expose]
def Path.dualEquiv {i j : J} :
    Path (OrderDual.toDual i) (OrderDual.toDual j) ≃ Path j i where
  toFun p :=
    { I := OrderDual.toDual ⁻¹' p.I
      left := p.right
      right := p.left
      left_le k hk := p.le_right (OrderDual.toDual k) hk
      le_right k hk := p.left_le (OrderDual.toDual k) hk }
  invFun q :=
    { I := OrderDual.ofDual ⁻¹' q.I
      left := q.right
      right := q.left
      left_le k hk := q.le_right (OrderDual.ofDual k) hk
      le_right k hk := q.left_le (OrderDual.ofDual k) hk }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying vertex set of `Path.dualEquiv p` is the preimage `OrderDual.toDual ⁻¹' p.I`. -/
@[simp, grind =]
lemma Path.dualEquiv_I {i j : J} (p : Path (OrderDual.toDual i) (OrderDual.toDual j)) :
    (Path.dualEquiv p).I = OrderDual.toDual ⁻¹' p.I :=
  rfl

/-- The underlying vertex set of `Path.dualEquiv.symm q` is the preimage
`OrderDual.ofDual ⁻¹' q.I`. -/
@[simp, grind =]
lemma Path.dualEquiv_symm_I {i j : J} (q : Path j i) :
    (Path.dualEquiv.symm q).I = OrderDual.ofDual ⁻¹' q.I :=
  rfl

/-- `Path.dualEquiv` preserves and reflects subset inclusion of underlying vertex sets. -/
@[grind =]
lemma Path.dualEquiv_I_subset_iff {i j : J}
    {p q : Path (OrderDual.toDual i) (OrderDual.toDual j)} :
    (Path.dualEquiv p).I ⊆ (Path.dualEquiv q).I ↔ p.I ⊆ q.I :=
  ⟨fun h _ hx ↦ h hx, fun h _ hx ↦ h hx⟩

/-- `Path.dualEquiv.symm` preserves and reflects subset inclusion of underlying vertex sets. -/
@[grind =]
lemma Path.dualEquiv_symm_I_subset_iff {i j : J} {p q : Path j i} :
    (Path.dualEquiv.symm p).I ⊆ (Path.dualEquiv.symm q).I ↔ p.I ⊆ q.I :=
  ⟨fun h _ hx ↦ h hx, fun h _ hx ↦ h hx⟩

/-- `Path.dualEquiv` maps the full-interval path in `Jᵒᵈ` to the full-interval path in `J`. -/
@[simp, grind =]
lemma Path.dualEquiv_Icc {i j : J} (h : OrderDual.toDual i ≤ OrderDual.toDual j) :
    Path.dualEquiv (Path.Icc h) = Path.Icc (OrderDual.toDual_le_toDual.1 h) := by
  ext k
  simp only [Path.dualEquiv_I, Path.Icc_I, Set.mem_preimage, Set.mem_Icc]
  exact and_comm

/-- Covariant functor from the poset of paths between `OrderDual.toDual i` and `OrderDual.toDual j`
in `Jᵒᵈ` to the poset of paths from `j` to `i` in `J`. Subset inclusion is preserved covariantly. -/
@[expose]
def Path.dualFunctor {i j : J} :
    Path (OrderDual.toDual i) (OrderDual.toDual j) ⥤ Path j i where
  obj := Path.dualEquiv
  map h := InducedCategory.homMk (homOfLE (Set.preimage_mono h.hom.le))

/-- Explicit structural unfolding of `CategoryTheory.SimplicialThickening.Path.dualFunctor`. -/
lemma Path.dualFunctor_def {i j : J} :
    Path.dualFunctor (i := i) (j := j) =
      { obj := Path.dualEquiv
        map := fun h ↦ InducedCategory.homMk (homOfLE (Set.preimage_mono h.hom.le)) } :=
  rfl

/-- On objects, `Path.dualFunctor` acts by `Path.dualEquiv`. -/
@[simp, grind =]
lemma Path.dualFunctor_obj {i j : J} (p : Path (OrderDual.toDual i) (OrderDual.toDual j)) :
    Path.dualFunctor.obj p = Path.dualEquiv p :=
  rfl

/-- Inverse covariant functor from `Path j i` in `J` to
`Path (OrderDual.toDual i) (OrderDual.toDual j)` in `Jᵒᵈ`. -/
@[expose]
def Path.dualInverse {i j : J} :
    Path j i ⥤ Path (OrderDual.toDual i) (OrderDual.toDual j) where
  obj := Path.dualEquiv.symm
  map h := InducedCategory.homMk (homOfLE (Set.preimage_mono h.hom.le))

/-- Explicit structural unfolding of `CategoryTheory.SimplicialThickening.Path.dualInverse`. -/
lemma Path.dualInverse_def {i j : J} :
    Path.dualInverse (i := i) (j := j) =
      { obj := Path.dualEquiv.symm
        map := fun h ↦ InducedCategory.homMk (homOfLE (Set.preimage_mono h.hom.le)) } :=
  rfl

/-- On objects, `Path.dualInverse` acts by `Path.dualEquiv.symm`. -/
@[simp, grind =]
lemma Path.dualInverse_obj {i j : J} (q : Path j i) :
    Path.dualInverse.obj q = Path.dualEquiv.symm q :=
  rfl

/-- Composing `Path.dualFunctor` with `Path.dualInverse` yields the identity functor on
`Path (OrderDual.toDual i) (OrderDual.toDual j)`. -/
@[simp, grind =]
lemma Path.dualFunctor_comp_dualInverse {i j : J} :
    Path.dualFunctor (i := i) (j := j) ⋙ Path.dualInverse = 𝟭 _ :=
  rfl

/-- Composing `Path.dualInverse` with `Path.dualFunctor` yields the identity functor on
`Path j i`. -/
@[simp, grind =]
lemma Path.dualInverse_comp_dualFunctor {i j : J} :
    Path.dualInverse (i := i) (j := j) ⋙ Path.dualFunctor = 𝟭 _ :=
  rfl

variable (J) in
/-- Simplicial functor from the simplicial thickening of the order dual `Jᵒᵈ` to the opposite
simplicial category of `SimplicialThickening J`, acting on mapping nerves via `Path.dualFunctor`. -/
@[expose]
def toOpDual :
    EnrichedFunctor SSet (SimplicialThickening Jᵒᵈ) (SimplicialThickening J)ᵒᵖ where
  obj x := op ⟨OrderDual.ofDual x.as⟩
  map x y := nerveMap (Path.dualFunctor (i := OrderDual.ofDual x.as) (j := OrderDual.ofDual y.as))
  map_id x := by
    ext n u
    exact nerve.ext_of_isThin (C := Path (OrderDual.ofDual x.as) (OrderDual.ofDual x.as))
      (funext fun _ ↦ Subsingleton.elim _ _)
  map_comp x y z := by
    ext n ⟨p, q⟩
    refine nerve.ext_of_isThin (C := Path (OrderDual.ofDual z.as) (OrderDual.ofDual x.as))
      (funext fun t ↦ Path.ext ?_)
    ext k
    change OrderDual.toDual k ∈ (p.obj t).I ∨ OrderDual.toDual k ∈ (q.obj t).I ↔
      OrderDual.toDual k ∈ (q.obj t).I ∨ OrderDual.toDual k ∈ (p.obj t).I
    exact or_comm

/-- On objects, `toOpDual J` sends `x : SimplicialThickening Jᵒᵈ` to
`op ⟨OrderDual.ofDual x.as⟩`. -/
@[simp, grind =]
lemma toOpDual_obj (x : SimplicialThickening Jᵒᵈ) :
    (toOpDual J).obj x = op ⟨OrderDual.ofDual x.as⟩ :=
  rfl

/-- On mapping simplicial sets, `toOpDual J` acts by `nerveMap Path.dualFunctor`. -/
@[simp, grind =]
lemma toOpDual_map (x y : SimplicialThickening Jᵒᵈ) :
    (toOpDual J).map x y =
      nerveMap (Path.dualFunctor (i := OrderDual.ofDual x.as) (j := OrderDual.ofDual y.as)) :=
  rfl

variable (J) in
/-- Inverse simplicial functor from `(SimplicialThickening J)ᵒᵖ` to `SimplicialThickening Jᵒᵈ`,
acting on mapping nerves via `Path.dualInverse`. -/
@[expose]
def fromOpDual :
    EnrichedFunctor SSet (SimplicialThickening J)ᵒᵖ (SimplicialThickening Jᵒᵈ) where
  obj x := ⟨OrderDual.toDual x.unop.as⟩
  map x y := nerveMap (Path.dualInverse (i := x.unop.as) (j := y.unop.as))
  map_id x := by
    ext n u
    exact nerve.ext_of_isThin
      (C := Path (OrderDual.toDual x.unop.as) (OrderDual.toDual x.unop.as))
      (funext fun _ ↦ Subsingleton.elim _ _)
  map_comp x y z := by
    ext n ⟨p, q⟩
    refine nerve.ext_of_isThin
      (C := Path (OrderDual.toDual x.unop.as) (OrderDual.toDual z.unop.as))
      (funext fun t ↦ Path.ext ?_)
    ext k
    change OrderDual.ofDual k ∈ (q.obj t).I ∨ OrderDual.ofDual k ∈ (p.obj t).I ↔
      OrderDual.ofDual k ∈ (p.obj t).I ∨ OrderDual.ofDual k ∈ (q.obj t).I
    exact or_comm

/-- On objects, `fromOpDual J` sends `x : (SimplicialThickening J)ᵒᵖ` to
`⟨OrderDual.toDual x.unop.as⟩`. -/
@[simp, grind =]
lemma fromOpDual_obj (x : (SimplicialThickening J)ᵒᵖ) :
    (fromOpDual J).obj x = ⟨OrderDual.toDual x.unop.as⟩ :=
  rfl

/-- On mapping simplicial sets, `fromOpDual J` acts by `nerveMap Path.dualInverse`. -/
@[simp, grind =]
lemma fromOpDual_map (x y : (SimplicialThickening J)ᵒᵖ) :
    (fromOpDual J).map x y = nerveMap (Path.dualInverse (i := x.unop.as) (j := y.unop.as)) :=
  rfl

variable (J) in
/-- `toOpDual J` followed by `fromOpDual J` is strictly the identity enriched functor on
`SimplicialThickening Jᵒᵈ`. -/
@[simp, grind =]
theorem toOpDual_comp_fromOpDual :
    (toOpDual J).comp SSet (fromOpDual J) = EnrichedFunctor.id SSet _ := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun x y ↦ ?_
  ext n p
  exact nerve.ext_of_isThin (C := Path x.as y.as) rfl

variable (J) in
/-- `fromOpDual J` followed by `toOpDual J` is strictly the identity enriched functor on
`(SimplicialThickening J)ᵒᵖ`. -/
@[simp, grind =]
theorem fromOpDual_comp_toOpDual :
    (fromOpDual J).comp SSet (toOpDual J) = EnrichedFunctor.id SSet _ := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun x y ↦ ?_
  ext n p
  exact nerve.ext_of_isThin (C := Path y.unop.as x.unop.as) rfl

/-- Naturality of `toOpDual` with respect to an order-preserving map `f : J →o K`: applying
`SimplicialThickening.functor f.dual` and `toOpDual K` equals `toOpDual J` followed by the opposite
enriched functor `(SimplicialThickening.functor f).op`. -/
theorem functor_dual_comp_toOpDual {K : Type u} [LinearOrder K] (f : J →o K) :
    (functor f.dual).comp SSet (toOpDual K) = (toOpDual J).comp SSet (functor f).op := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun x y ↦ ?_
  ext n p
  refine nerve.ext_of_isThin (C := Path (f (OrderDual.ofDual y.as)) (f (OrderDual.ofDual x.as)))
    (funext fun t ↦ Path.ext ?_)
  ext k
  change OrderDual.toDual k ∈ f.dual '' ((p.obj t).I) ↔
    k ∈ f '' (OrderDual.toDual ⁻¹' (p.obj t).I)
  constructor
  · rintro ⟨a, ha, hfa⟩
    exact ⟨OrderDual.ofDual a, ha, congrArg OrderDual.ofDual hfa⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨OrderDual.toDual a, ha, rfl⟩

/-- Naturality of `fromOpDual` with respect to an order-preserving map `f : J →o K`. -/
theorem fromOpDual_comp_functor_dual {K : Type u} [LinearOrder K] (f : J →o K) :
    (fromOpDual J).comp SSet (functor f.dual) = (functor f).op.comp SSet (fromOpDual K) := by
  rw [← EnrichedFunctor.comp_id ((fromOpDual J).comp SSet (functor f.dual)),
    ← toOpDual_comp_fromOpDual K, ← EnrichedFunctor.comp_assoc,
    EnrichedFunctor.comp_assoc (fromOpDual J), functor_dual_comp_toOpDual,
    ← EnrichedFunctor.comp_assoc (fromOpDual J), fromOpDual_comp_toOpDual,
    EnrichedFunctor.id_comp]

end OrderDual

end CategoryTheory.SimplicialThickening

namespace CategoryTheory.SimplicialNerve

section OpIso

private def revUliftOrderHom (n : ℕ) :
    ULift.{v} (Fin (n + 1)) →o (ULift.{v} (Fin (n + 1)))ᵒᵈ where
  toFun i := OrderDual.toDual ⟨i.down.rev⟩
  monotone' _ _ h := Fin.rev_le_rev.2 h

private def revUliftOrderHomInv (n : ℕ) :
    (ULift.{v} (Fin (n + 1)))ᵒᵈ →o ULift.{v} (Fin (n + 1)) where
  toFun i := ⟨(OrderDual.ofDual i).down.rev⟩
  monotone' _ _ h := Fin.rev_le_rev.2 h

private def revThickeningToOp (n : ℕ) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1))))
      (SimplicialThickening (ULift.{v} (Fin (n + 1))))ᵒᵖ :=
  (SimplicialThickening.functor (revUliftOrderHom.{v} n)).comp SSet
    (SimplicialThickening.toOpDual _)

private def revThickeningFromOp (n : ℕ) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1))))ᵒᵖ
      (SimplicialThickening (ULift.{v} (Fin (n + 1)))) :=
  (SimplicialThickening.fromOpDual _).comp SSet
    (SimplicialThickening.functor (revUliftOrderHomInv.{v} n))

private lemma revThickeningToOp_comp_fromOp (n : ℕ) :
    (revThickeningToOp.{v} n).comp SSet (revThickeningFromOp.{v} n) =
      EnrichedFunctor.id SSet _ := by
  simp only [revThickeningToOp, revThickeningFromOp, EnrichedFunctor.comp_assoc,
    ← EnrichedFunctor.comp_assoc (SimplicialThickening.toOpDual _),
    SimplicialThickening.toOpDual_comp_fromOpDual, EnrichedFunctor.id_comp,
    ← SimplicialThickening.functor_comp]
  have h : (revUliftOrderHomInv.{v} n).comp (revUliftOrderHom.{v} n) = OrderHom.id := by
    apply OrderHom.ext
    funext ⟨i⟩
    exact congrArg ULift.up (Fin.rev_rev i)
  rw [h, SimplicialThickening.functor_id]

private lemma revThickeningFromOp_comp_toOp (n : ℕ) :
    (revThickeningFromOp.{v} n).comp SSet (revThickeningToOp.{v} n) =
      EnrichedFunctor.id SSet _ := by
  simp only [revThickeningToOp, revThickeningFromOp, EnrichedFunctor.comp_assoc,
    ← EnrichedFunctor.comp_assoc (SimplicialThickening.functor _),
    ← SimplicialThickening.functor_comp]
  have h : (revUliftOrderHom.{v} n).comp (revUliftOrderHomInv.{v} n) = OrderHom.id := by
    apply OrderHom.ext
    funext i
    exact congrArg (fun k ↦ OrderDual.toDual (ULift.up k))
      (Fin.rev_rev (OrderDual.ofDual i).down)
  rw [h, SimplicialThickening.functor_id, EnrichedFunctor.id_comp,
    SimplicialThickening.fromOpDual_comp_toOpDual]

private lemma functor_op_comp_revThickeningFromOp {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (SimplicialThickening.functor (SimplexCategory.rev.map f).toOrderHom.uliftMap).op.comp SSet
      (revThickeningFromOp.{v} n) =
      (revThickeningFromOp.{v} m).comp SSet
        (SimplicialThickening.functor f.toOrderHom.uliftMap) := by
  let g : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1)) :=
    (SimplexCategory.rev.map f).toOrderHom.uliftMap
  change (SimplicialThickening.functor g).op.comp SSet (revThickeningFromOp.{v} n) =
    (revThickeningFromOp.{v} m).comp SSet (SimplicialThickening.functor f.toOrderHom.uliftMap)
  rw [revThickeningFromOp, revThickeningFromOp, ← EnrichedFunctor.comp_assoc,
    ← SimplicialThickening.fromOpDual_comp_functor_dual g,
    EnrichedFunctor.comp_assoc, EnrichedFunctor.comp_assoc,
    ← SimplicialThickening.functor_comp, ← SimplicialThickening.functor_comp]
  congr 2
  apply OrderHom.ext
  funext i
  exact congrArg ULift.up (Fin.rev_rev (f.toOrderHom (OrderDual.ofDual i).down.rev))

private def opObjSimplexEquiv (C : Type u) [Category.{v} C] [SimplicialCategory C] (n : ℕ) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) Cᵒᵖ ≃
      EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C where
  toFun G := ((revThickeningFromOp.{v} n).comp SSet G).unop
  invFun H := (revThickeningToOp.{v} n).comp SSet H.op
  left_inv G := by
    dsimp only
    rw [EnrichedFunctor.op_unop, ← EnrichedFunctor.comp_assoc, revThickeningToOp_comp_fromOp,
      EnrichedFunctor.id_comp]
  right_inv H := by
    dsimp only
    rw [← EnrichedFunctor.comp_assoc, revThickeningFromOp_comp_toOp, EnrichedFunctor.id_comp,
      EnrichedFunctor.unop_op]

private lemma opObjSimplexEquiv_naturality {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (G : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (m + 1)))) Cᵒᵖ) :
    opObjSimplexEquiv C n
        ((SimplicialThickening.functor f.toOrderHom.uliftMap).comp SSet G) =
      (SimplicialThickening.functor (SimplexCategory.rev.map f).toOrderHom.uliftMap).comp SSet
        (opObjSimplexEquiv C m G) := by
  change ((revThickeningFromOp.{v} n).comp SSet
      ((SimplicialThickening.functor f.toOrderHom.uliftMap).comp SSet G)).unop =
    (SimplicialThickening.functor (SimplexCategory.rev.map f).toOrderHom.uliftMap).comp SSet
      ((revThickeningFromOp.{v} m).comp SSet G).unop
  rw [← EnrichedFunctor.comp_assoc, ← functor_op_comp_revThickeningFromOp,
    EnrichedFunctor.comp_assoc, EnrichedFunctor.unop_comp, EnrichedFunctor.unop_op]

/-- The simplicial nerve of the opposite simplicial category `Cᵒᵖ` is naturally isomorphic to the
opposite `(SimplicialNerve C).op` of the simplicial nerve of `C`. -/
def opIso (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    SimplicialNerve Cᵒᵖ ≅ (SimplicialNerve C).op :=
  NatIso.ofComponents
    (fun Δ ↦ ((opObjSimplexEquiv C Δ.unop.len).trans (SimplicialNerve C).opObjEquiv.symm).toIso)
    (fun {Δ₁ Δ₂} f ↦ by
      ext G
      induction Δ₁ using Opposite.rec with | op m
      induction Δ₂ using Opposite.rec with | op n
      induction m using SimplexCategory.rec with | _ m
      induction n using SimplexCategory.rec with | _ n
      obtain ⟨f, rfl⟩ : ∃ g : ⦋n⦌ ⟶ ⦋m⦌, g.op = f := ⟨f.unop, rfl⟩
      apply (SimplicialNerve C).opObjEquiv.injective
      exact opObjSimplexEquiv_naturality f G)

section API

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C]
  [Category.{v} D] [SimplicialCategory D]

/-- Vertex `i` of the image of an `n`-simplex `G` of `SimplicialNerve Cᵒᵖ` under `opIso` is the
unwrapping of vertex `i.rev` of `G`. -/
@[simp, grind =]
lemma opIso_hom_app_obj {n : ℕ} (G : SimplicialNerve Cᵒᵖ _⦋n⦌) (i : ULift.{v} (Fin (n + 1))) :
    ((SimplicialNerve C).opObjEquiv ((opIso C).hom.app (op ⦋n⦌) G)).obj ⟨i⟩ =
      (G.obj ⟨⟨i.down.rev⟩⟩).unop := by
  rfl

/-- Vertex `i` of the image of an `n`-simplex `H` of `(SimplicialNerve C).op` under
`(opIso C).inv` is `op` of vertex `i.rev` of `H`. -/
@[simp, grind =]
lemma opIso_inv_app_obj {n : ℕ} (H : (SimplicialNerve C).op _⦋n⦌) (i : ULift.{v} (Fin (n + 1))) :
    ((opIso C).inv.app (op ⦋n⦌) H).obj ⟨i⟩ =
      op (((SimplicialNerve C).opObjEquiv H).obj ⟨⟨i.down.rev⟩⟩) := by
  rfl

/-- Naturality of `SimplicialNerve.opIso` with respect to an enriched functor `F : C ⥤ D`:
postcomposing with `F.op` corresponds under `opIso` to
`SSet.opFunctor.map (simplicialNerveMap F)`. -/
@[reassoc (attr := simp)]
theorem simplicialNerveMap_op_comp_opIso_hom (F : EnrichedFunctor SSet C D) :
    simplicialNerveMap F.op ≫ (opIso D).hom =
      (opIso C).hom ≫ SSet.opFunctor.map (simplicialNerveMap F) := by
  ext ⟨n⟩ G
  induction n using SimplexCategory.rec with | _ n
  apply (SimplicialNerve D).opObjEquiv.injective
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    SSet.opFunctor_map, simplicialNerveMap_app]
  let G' : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) Cᵒᵖ := G
  change ((revThickeningFromOp.{v} n).comp SSet (G'.comp SSet F.op)).unop =
    (((revThickeningFromOp.{v} n).comp SSet G').unop).comp SSet F
  rw [← EnrichedFunctor.comp_assoc, EnrichedFunctor.unop_comp, EnrichedFunctor.unop_op]

/-- Inverse naturality of `SimplicialNerve.opIso` with respect to an enriched functor
`F : C ⥤ D`. -/
@[reassoc (attr := simp)]
theorem opIso_inv_comp_simplicialNerveMap_op (F : EnrichedFunctor SSet C D) :
    (opIso C).inv ≫ simplicialNerveMap F.op =
      SSet.opFunctor.map (simplicialNerveMap F) ≫ (opIso D).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, simplicialNerveMap_op_comp_opIso_hom]

variable (C) in
/-- Compatibility of `SimplicialNerve.opIso` with `SimplicialNerve.fromNerve` and
`CategoryTheory.nerve.opIso`. -/
@[reassoc (attr := simp)]
theorem fromNerve_comp_opIso_hom :
    fromNerve Cᵒᵖ ≫ (opIso C).hom =
      (nerve.opIso C).hom ≫ SSet.opFunctor.map (fromNerve C) := by
  ext ⟨m⟩ G
  induction m using SimplexCategory.rec with | _ m
  apply (SimplicialNerve C).opObjEquiv.injective
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    SSet.opFunctor_map, Equiv.apply_symm_apply]
  have hG : (nerve C).opObjEquiv ((nerve.opIso C).hom.app (op ⦋m⦌) G) =
      ((ComposableArrows.opEquivalence C m).inverse.obj G).unop :=
    Functor.ext (fun i ↦ nerve.opIso_hom_app_obj C G i) (fun i j f ↦ by
      rw [Subsingleton.elim f (homOfLE (leOfHom f)), nerve.opIso_hom_app_map C G (leOfHom f)]
      rfl)
  rw [hG]
  refine (congrArg (opObjSimplexEquiv C m) (fromNerve_app_apply Cᵒᵖ (op ⦋m⦌) G)).trans
    (?_ : opObjSimplexEquiv C m _ = (fromNerve C).app (op ⦋m⦌)
      ((ComposableArrows.opEquivalence C m).inverse.obj G).unop)
  refine (?_ : opObjSimplexEquiv C m _ = SimplicialThickening.ofFunctor _).trans
    (fromNerve_app_apply C (op ⦋m⦌) ((ComposableArrows.opEquivalence C m).inverse.obj G).unop).symm
  refine EnrichedFunctor.ext SSet (fun ⟨⟨i⟩⟩ ↦ rfl) fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ↦ ?_
  ext k p
  rfl

variable (C) in
/-- Inverse compatibility of `(opIso C).inv` with `SimplicialNerve.fromNerve` and
`CategoryTheory.nerve.opIso`. -/
@[reassoc (attr := simp)]
theorem opFunctor_map_fromNerve_comp_opIso_inv :
    SSet.opFunctor.map (fromNerve C) ≫ (opIso C).inv =
      (nerve.opIso C).inv ≫ fromNerve Cᵒᵖ := by
  rw [Iso.comp_inv_eq, Category.assoc, fromNerve_comp_opIso_hom C, Iso.inv_hom_id_assoc]

/-- On vertices, `(opIso C).hom` identifies `(vertexEquiv Cᵒᵖ).symm x` with
`(vertexEquiv C).symm x.unop` across `SSet.opObjEquiv`. -/
@[simp, grind =]
theorem opIso_hom_app_vertexEquiv_symm (x : Cᵒᵖ) :
    (opIso C).hom.app (op ⦋0⦌) ((vertexEquiv Cᵒᵖ).symm x) =
      (SimplicialNerve C).opObjEquiv.symm ((vertexEquiv C).symm x.unop) := by
  rw [vertexEquiv_symm_apply, vertexEquiv_symm_apply]
  let s : nerve Cᵒᵖ _⦋0⦌ := nerveEquiv.symm x
  have h : ((fromNerve Cᵒᵖ ≫ (opIso C).hom).app (op ⦋0⦌)) s =
      (((nerve.opIso C).hom ≫ SSet.opFunctor.map (fromNerve C)).app (op ⦋0⦌)) s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fromNerve_comp_opIso_hom C) (op ⦋0⦌)) s
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.opFunctor_map] at h
  refine h.trans ?_
  rw [nerve.opIso_hom_app_nerveEquiv_symm]
  exact congrArg (fun t ↦ (SimplicialNerve C).opObjEquiv.symm ((fromNerve C).app (op ⦋0⦌) t))
    (Equiv.apply_symm_apply _ _)

/-- On vertices, `(opIso C).inv` sends the opposite vertex corresponding to `x : C` to
`(vertexEquiv Cᵒᵖ).symm (op x)`. -/
@[simp, grind =]
theorem opIso_inv_app_opObjEquiv_symm_vertexEquiv_symm (x : C) :
    (opIso C).inv.app (op ⦋0⦌) ((SimplicialNerve C).opObjEquiv.symm ((vertexEquiv C).symm x)) =
      (vertexEquiv Cᵒᵖ).symm (op x) := by
  apply ((opIso C).app (op ⦋0⦌)).toEquiv.injective
  simp

/-- Evaluating `vertexEquiv C` on the image of a vertex `v` of `SimplicialNerve Cᵒᵖ` under
`(opIso C).hom` and `SSet.opObjEquiv` yields `(vertexEquiv Cᵒᵖ v).unop`. -/
@[grind =]
theorem vertexEquiv_opObjEquiv_opIso_hom_app (v : SimplicialNerve Cᵒᵖ _⦋0⦌) :
    vertexEquiv C ((SimplicialNerve C).opObjEquiv ((opIso C).hom.app (op ⦋0⦌) v)) =
      (vertexEquiv Cᵒᵖ v).unop := by
  simp [Fin.rev]

/-- Evaluating `vertexEquiv Cᵒᵖ` on `(opIso C).inv.app (op ⦋0⦌) v` yields
`op (vertexEquiv C ((SimplicialNerve C).opObjEquiv v))`. -/
@[grind =]
theorem vertexEquiv_opIso_inv_app (v : (SimplicialNerve C).op _⦋0⦌) :
    vertexEquiv Cᵒᵖ ((opIso C).inv.app (op ⦋0⦌) v) =
      op (vertexEquiv C ((SimplicialNerve C).opObjEquiv v)) := by
  simp [Fin.rev]

/-- On `1`-simplices arising from `fromNerve` and `ComposableArrows.mk₁`, `(opIso C).hom` maps
`f.op` to the `opObjEquiv.symm` image of `f`. -/
@[simp, grind =]
theorem opIso_hom_app_fromNerve_mk₁ {x y : C} (f : x ⟶ y) :
    (opIso C).hom.app (op ⦋1⦌) ((fromNerve Cᵒᵖ).app (op ⦋1⦌) (ComposableArrows.mk₁ f.op)) =
      (SimplicialNerve C).opObjEquiv.symm
        ((fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let s : nerve Cᵒᵖ _⦋1⦌ := ComposableArrows.mk₁ f.op
  have h : ((fromNerve Cᵒᵖ ≫ (opIso C).hom).app (op ⦋1⦌)) s =
      (((nerve.opIso C).hom ≫ SSet.opFunctor.map (fromNerve C)).app (op ⦋1⦌)) s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fromNerve_comp_opIso_hom C) (op ⦋1⦌)) s
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.opFunctor_map] at h
  exact h.trans (congrArg
    (fun t ↦ (SimplicialNerve C).opObjEquiv.symm ((fromNerve C).app (op ⦋1⦌) t))
    (ComposableArrows.ext₁ (nerve.opIso_hom_app_obj C s 0) (nerve.opIso_hom_app_obj C s 1)
      (nerve.opIso_hom_app_map C s (Fin.zero_le 1))))

/-- Inverse action of `(opIso C).inv` on the `opObjEquiv.symm` image of the `1`-simplex
`fromNerve (ComposableArrows.mk₁ f)`. -/
@[simp, grind =]
theorem opIso_inv_app_opObjEquiv_symm_fromNerve_mk₁ {x y : C} (f : x ⟶ y) :
    (opIso C).inv.app (op ⦋1⦌)
        ((SimplicialNerve C).opObjEquiv.symm
          ((fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      (fromNerve Cᵒᵖ).app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) := by
  rw [← opIso_hom_app_fromNerve_mk₁ f, Iso.hom_inv_id_app_apply]

/-- On `1`-simplices, `(opIso C).hom` maps the edge of an opposite morphism `f.op` in `Cᵒᵖ` to the
reversed edge `SSet.Edge.opEquiv (edgeMk f)` in `(SimplicialNerve C).op`. -/
@[grind =]
theorem opIso_hom_app_edgeMk_edge {x y : C} (f : x ⟶ y) :
    (opIso C).hom.app (op ⦋1⦌) (edgeMk f.op).edge = (SSet.Edge.opEquiv (edgeMk f)).edge := by
  simp

/-- On `1`-simplices, `(opIso C).inv` maps the reversed edge `SSet.Edge.opEquiv (edgeMk f)` in
`(SimplicialNerve C).op` back to `(edgeMk f.op).edge` in `SimplicialNerve Cᵒᵖ`. -/
@[grind =]
theorem opIso_inv_app_opEquiv_edgeMk_edge {x y : C} (f : x ⟶ y) :
    (opIso C).inv.app (op ⦋1⦌) (SSet.Edge.opEquiv (edgeMk f)).edge = (edgeMk f.op).edge := by
  simp

/-- Equivalence between edges in `SimplicialNerve Cᵒᵖ` from `op y` to `op x` and edges in
`(SimplicialNerve C).op` from `y` to `x`, induced by `SimplicialNerve.opIso`. -/
def opEdgeEquiv {x y : C} :
    (SimplicialNerve Cᵒᵖ).Edge ((vertexEquiv Cᵒᵖ).symm (op y))
      ((vertexEquiv Cᵒᵖ).symm (op x)) ≃
      (SimplicialNerve C).op.Edge
        ((SimplicialNerve C).opObjEquiv.symm ((vertexEquiv C).symm y))
        ((SimplicialNerve C).opObjEquiv.symm ((vertexEquiv C).symm x)) where
  toFun e := SSet.Edge.mk ((opIso C).hom.app (op ⦋1⦌) e.edge)
    (by rw [← SSet.δ_naturality_apply, e.src_eq, opIso_hom_app_vertexEquiv_symm])
    (by rw [← SSet.δ_naturality_apply, e.tgt_eq, opIso_hom_app_vertexEquiv_symm])
  invFun e := SSet.Edge.mk ((opIso C).inv.app (op ⦋1⦌) e.edge)
    (by rw [← SSet.δ_naturality_apply, e.src_eq, opIso_inv_app_opObjEquiv_symm_vertexEquiv_symm])
    (by rw [← SSet.δ_naturality_apply, e.tgt_eq, opIso_inv_app_opObjEquiv_symm_vertexEquiv_symm])
  left_inv e := SSet.Edge.ext (Iso.hom_inv_id_app_apply (opIso C) (op ⦋1⦌) e.edge)
  right_inv e := SSet.Edge.ext (Iso.inv_hom_id_app_apply (opIso C) (op ⦋1⦌) e.edge)

/-- The underlying `1`-simplex of `opEdgeEquiv e` is `(opIso C).hom.app (op ⦋1⦌) e.edge`. -/
@[simp, grind =]
lemma opEdgeEquiv_edge {x y : C}
    (e : (SimplicialNerve Cᵒᵖ).Edge ((vertexEquiv Cᵒᵖ).symm (op y))
      ((vertexEquiv Cᵒᵖ).symm (op x))) :
    (opEdgeEquiv e).edge = (opIso C).hom.app (op ⦋1⦌) e.edge := by
  rfl

/-- The underlying `1`-simplex of `opEdgeEquiv.symm e` is `(opIso C).inv.app (op ⦋1⦌) e.edge`. -/
@[simp, grind =]
lemma opEdgeEquiv_symm_edge {x y : C}
    (e : (SimplicialNerve C).op.Edge
      ((SimplicialNerve C).opObjEquiv.symm ((vertexEquiv C).symm y))
      ((SimplicialNerve C).opObjEquiv.symm ((vertexEquiv C).symm x))) :
    (opEdgeEquiv.symm e).edge = (opIso C).inv.app (op ⦋1⦌) e.edge := by
  rfl

/-- Under `opEdgeEquiv`, the edge of an opposite morphism `f.op` maps to the reversed edge
`SSet.Edge.opEquiv (edgeMk f)`. -/
@[simp, grind =]
theorem opEdgeEquiv_edgeMk {x y : C} (f : x ⟶ y) :
    opEdgeEquiv (edgeMk f.op) = SSet.Edge.opEquiv (edgeMk f) :=
  SSet.Edge.ext (opIso_hom_app_edgeMk_edge f)

/-- Under `opEdgeEquiv.symm`, the reversed edge `SSet.Edge.opEquiv (edgeMk f)` maps back to
`edgeMk f.op`. -/
@[simp, grind =]
theorem opEdgeEquiv_symm_opEquiv_edgeMk {x y : C} (f : x ⟶ y) :
    opEdgeEquiv.symm (SSet.Edge.opEquiv (edgeMk f)) = edgeMk f.op :=
  SSet.Edge.ext (opIso_inv_app_opEquiv_edgeMk_edge f)

end API

section NonVacuity

/-- `SimplicialThickening (Fin 2)` has two distinct objects, giving a nontrivial carrier for
opposite-nerve edge reversal. -/
scoped instance instNontrivialSimplicialThickeningFinTwo :
    Nontrivial (SimplicialThickening (Fin 2)) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

/-- Non-vacuity witness on the nontrivial simplicial category `SimplicialThickening (Fin 2)`:
there is a unique directed morphism `0 ⟶ 1` and no morphism `1 ⟶ 0`, while in
`SimplicialNerve (SimplicialThickening (Fin 2))ᵒᵖ` the opposite morphism produces an edge from
`op ⟨1⟩` to `op ⟨0⟩` whose image under `opIso` is `SSet.Edge.opEquiv` of the original edge, and no
edge exists in the reverse direction. -/
theorem exists_nontrivial_edge_reversal_fin_two :
    ∃ (f : (⟨0⟩ : SimplicialThickening (Fin 2)) ⟶ ⟨1⟩),
      IsEmpty ((⟨1⟩ : SimplicialThickening (Fin 2)) ⟶ ⟨0⟩) ∧
      IsEmpty ((SimplicialNerve (SimplicialThickening (Fin 2))ᵒᵖ).Edge
        ((vertexEquiv _).symm (op ⟨0⟩)) ((vertexEquiv _).symm (op ⟨1⟩))) ∧
      (opIso (SimplicialThickening (Fin 2))).hom.app (op ⦋1⦌) (edgeMk f.op).edge =
        (SSet.Edge.opEquiv (edgeMk f)).edge := by
  refine ⟨SimplicialThickening.Path.Icc (Fin.zero_le 1), ?_, ?_,
    opIso_hom_app_edgeMk_edge _⟩
  · exact ⟨fun p ↦ absurd (SimplicialThickening.Path.le p) (by decide)⟩
  · refine ⟨fun e ↦ ?_⟩
    have hf : (op (⟨0⟩ : SimplicialThickening (Fin 2))) ⟶ op ⟨1⟩ := homEquiv e
    exact absurd (SimplicialThickening.Path.le hf.unop) (by decide)

end NonVacuity

end OpIso

end CategoryTheory.SimplicialNerve
