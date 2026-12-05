module

public import TauCeti.Topology.CompactOpen
public import TauCeti.Topology.Homotopy.HomotopyEquiv
public import TauCeti.Topology.MappingSpace.Evaluation

/-!
# Based Mapping Spaces, Exponential Homeomorphisms, and Homotopy Functoriality

Point-set, exponential, and homotopy-functoriality foundations for compact-open mapping spaces
`C(B, X)` and based mapping spaces `TauCeti.BasedMap B X b₀ x₀`:

1. **Based mapping spaces and closed embeddings**: canonical basepoint `PaperLib.BasedMap.const`,
   pointwise extensionality `PaperLib.BasedMap.ext`, subsingleton collapse
   `PaperLib.BasedMap.instUniqueOfSubsingleton`, closed evaluation fibers and closed subtype
   embeddings when `{x₀}` is closed (in particular when `X` is `T₁`), closed constant-map
   embeddings for nonempty `B` and Hausdorff `X`, and concrete witnesses on `(ℝ, ℝ)`.
2. **Pointed functoriality and congruence**: bundled continuous postcomposition
   `PaperLib.BasedMap.mapContinuousMap`, contravariant pointed precomposition
   `PaperLib.BasedMap.precomp` and `PaperLib.BasedMap.precompContinuousMap`, strict commutation
   `PaperLib.BasedMap.map_precomp`, and pointed homeomorphism congruence
   `PaperLib.BasedMap.congrHomeomorph`.
3. **Exponential homeomorphisms**: unconditional coproduct decompositions
   `PaperLib.Homeomorph.sumContinuousMapProd` and `PaperLib.Homeomorph.sigmaContinuousMapPi` on all
   topological spaces, alongside regular-domain target-product homeomorphisms
   `PaperLib.Homeomorph.continuousMapProd` and `PaperLib.BasedMap.prodHomeomorph`.
4. **Parameterized composition and homotopy functoriality**: unconditional postcomposition
   continuity `PaperLib.ContinuousMap.continuous_postcomp_prod`, locally-compact-parameter
   precomposition continuity `PaperLib.ContinuousMap.continuous_precomp_prod`, bundled
   postcomposition `PaperLib.ContinuousMap.compLeftContinuousMap`, and induced homotopies and
   homotopy equivalences on unbased and based mapping spaces
   (`PaperLib.ContinuousMap.HomotopyEquiv.arrowCongr`,
   `PaperLib.ContinuousMap.HomotopyEquiv.constContinuousMap`,
   `PaperLib.BasedMap.mapHomotopyEquiv`, `PaperLib.BasedMap.precompHomotopyEquiv`).

## Main definitions

* `PaperLib.BasedMap.const`, `PaperLib.BasedMap.mapContinuousMap`, `PaperLib.BasedMap.precomp`,
  `PaperLib.BasedMap.precompContinuousMap`, `PaperLib.BasedMap.congrHomeomorph`.
* `PaperLib.ContinuousMap.inl`, `PaperLib.ContinuousMap.inr`, `PaperLib.ContinuousMap.sumElim`,
  `PaperLib.Homeomorph.sumContinuousMapProd`, `PaperLib.Homeomorph.sigmaContinuousMapPi`,
  `PaperLib.Homeomorph.continuousMapProd`, `PaperLib.BasedMap.prodHomeomorph`.
* `PaperLib.ContinuousMap.compLeftContinuousMap`,
  `PaperLib.ContinuousMap.Homotopy.compLeftContinuousMap`,
  `PaperLib.ContinuousMap.Homotopy.compRightContinuousMap`,
  `PaperLib.ContinuousMap.HomotopyEquiv.arrowCongr`,
  `PaperLib.ContinuousMap.HomotopyEquiv.constContinuousMap`,
  `PaperLib.BasedMap.homotopyMapOfHomotopyRel`,
  `PaperLib.BasedMap.homotopyPrecompOfHomotopyRel`,
  `PaperLib.BasedMap.mapHomotopyEquiv`, `PaperLib.BasedMap.precompHomotopyEquiv`.

## Main results

* `PaperLib.BasedMap.ext`, `PaperLib.BasedMap.instUniqueOfSubsingleton`,
  `PaperLib.isClosed_setOf_eval_eq`, `PaperLib.nonempty_setOf_eval_eq`,
  `PaperLib.setOf_eval_eq_ne_univ`, `PaperLib.BasedMap.isClosedEmbedding_subtypeVal`,
  `PaperLib.ContinuousMap.range_const_eq_setOf_forall_eq`,
  `PaperLib.ContinuousMap.isClosed_range_const`,
  `PaperLib.ContinuousMap.isClosedEmbedding_const`, `PaperLib.BasedMap.instNontrivialSelf`,
  `PaperLib.BasedMap.instNontrivialRealZero`.
* `PaperLib.BasedMap.continuous_precomp`, `PaperLib.BasedMap.map_precomp`,
  `PaperLib.ContinuousMap.continuous_postcomp_prod`,
  `PaperLib.ContinuousMap.continuous_precomp_prod`,
  `PaperLib.ContinuousMap.Homotopic.compLeftContinuousMap`,
  `PaperLib.ContinuousMap.Homotopic.compRightContinuousMap`.

## References

* R. H. Fox, *On topologies for function spaces*, Bull. Amer. Math. Soc. 51 (1945), 429–432,
  DOI `10.1090/s0002-9904-1945-08370-0`.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer, 1978,
  DOI `10.1007/978-1-4612-6318-0`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, ISBN `0-13-181629-2`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

namespace PaperLib

open Set Topology unitInterval TauCeti
open scoped ContinuousMap

/-! ### Closed evaluation fibers and constant-map closed embeddings -/

section ClosedEval
variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- If `{x₀}` is closed in `X`, then `{f : C(B, X) | f b₀ = x₀}` is closed in `C(B, X)`. -/
theorem isClosed_setOf_eval_eq {b₀ : B} {x₀ : X} (hx : IsClosed ({x₀} : Set X)) :
    IsClosed {f : C(B, X) | f b₀ = x₀} := by
  have heq : {f : C(B, X) | f b₀ = x₀} = mappingSpaceEval b₀ ⁻¹' ({x₀} : Set X) := by
    ext f; simp
  exact heq ▸ hx.preimage (mappingSpaceEval b₀).continuous

/-- In a `T₁` target space `X`, `{f : C(B, X) | f b₀ = x₀}` is closed in `C(B, X)`. -/
theorem isClosed_setOf_eval_eq_of_t1Space [T1Space X] (b₀ : B) (x₀ : X) :
    IsClosed {f : C(B, X) | f b₀ = x₀} :=
  isClosed_setOf_eval_eq isClosed_singleton

/-- For every `b₀ : B` and `x₀ : X`, the evaluation fiber `{f : C(B, X) | f b₀ = x₀}` is
nonempty. -/
theorem nonempty_setOf_eval_eq (b₀ : B) (x₀ : X) :
    ({f : C(B, X) | f b₀ = x₀} : Set C(B, X)).Nonempty :=
  ⟨_root_.ContinuousMap.const B x₀, rfl⟩

/-- When `X` is nontrivial, the evaluation fiber `{f : C(B, X) | f b₀ = x₀}` is a proper subset
of `C(B, X)`. -/
theorem setOf_eval_eq_ne_univ [Nontrivial X] (b₀ : B) (x₀ : X) :
    ({f : C(B, X) | f b₀ = x₀} : Set C(B, X)) ≠ Set.univ := by
  obtain ⟨x₁, hx₁⟩ := exists_ne x₀
  intro h
  have hmem : _root_.ContinuousMap.const B x₁ ∈ ({f : C(B, X) | f b₀ = x₀} : Set C(B, X)) :=
    h ▸ Set.mem_univ _
  exact hx₁ hmem
end ClosedEval

namespace ContinuousMap
section ConstClosedEmbedding
variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- When `B` is nonempty, `Set.range (_root_.ContinuousMap.const B)` equals
`{f : C(B, X) | ∀ b₁ b₂, f b₁ = f b₂}`. -/
theorem range_const_eq_setOf_forall_eq [Nonempty B] :
    Set.range (_root_.ContinuousMap.const B : X → C(B, X)) =
      {f : C(B, X) | ∀ b₁ b₂, f b₁ = f b₂} := by
  refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩ _ _; rfl) fun f hf ↦ ?_
  obtain ⟨b₀⟩ := ‹Nonempty B›
  exact ⟨f b₀, _root_.ContinuousMap.ext fun b ↦ (hf b b₀).symm⟩

/-- When `B` is nonempty and `X` is Hausdorff, `Set.range (ContinuousMap.const B : X → C(B, X))` is
closed. -/
theorem isClosed_range_const [Nonempty B] [T2Space X] :
    IsClosed (Set.range (_root_.ContinuousMap.const B : X → C(B, X))) := by
  rw [range_const_eq_setOf_forall_eq]
  have heq : {f : C(B, X) | ∀ b₁ b₂, f b₁ = f b₂} =
      ⋂ (b₁ : B) (b₂ : B), {f : C(B, X) | f b₁ = f b₂} := by ext f; simp
  rw [heq]
  exact isClosed_iInter fun b₁ ↦ isClosed_iInter fun b₂ ↦
    isClosed_eq (continuous_eval_const b₁) (continuous_eval_const b₂)

/-- When `B` is nonempty and `X` is Hausdorff, `ContinuousMap.const B : X → C(B, X)` is a closed
embedding. -/
theorem isClosedEmbedding_const [Nonempty B] [T2Space X] :
    IsClosedEmbedding (_root_.ContinuousMap.const B : X → C(B, X)) :=
  ⟨_root_.ContinuousMap.isEmbedding_const, isClosed_range_const⟩
end ConstClosedEmbedding
end ContinuousMap

/-! ### Based mapping space foundations, functoriality, and congruence -/

namespace BasedMap
section Foundations
variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

variable (B) in
/-- Canonical basepoint of `TauCeti.BasedMap B X b₀ x₀`: the constant map with value `x₀`. -/
def const (b₀ : B) (x₀ : X) : TauCeti.BasedMap B X b₀ x₀ := ⟨_root_.ContinuousMap.const B x₀, rfl⟩

/-- Definitional formula for `PaperLib.BasedMap.const`. -/
theorem const_def (b₀ : B) (x₀ : X) :
    const B b₀ x₀ = ⟨_root_.ContinuousMap.const B x₀, rfl⟩ := (rfl)

@[simp, grind =] theorem val_const (b₀ : B) (x₀ : X) :
    (const B b₀ x₀).1 = _root_.ContinuousMap.const B x₀ := (rfl)

@[grind =] theorem const_apply (b₀ : B) (x₀ : X) (b : B) :
    (const B b₀ x₀).1 b = x₀ := (rfl)

/-- Every based mapping space is inhabited by `PaperLib.BasedMap.const`. -/
scoped instance instInhabited (b₀ : B) (x₀ : X) :
    Inhabited (TauCeti.BasedMap B X b₀ x₀) := ⟨const B b₀ x₀⟩

/-- Every based mapping space is nonempty via `PaperLib.BasedMap.const`. -/
scoped instance instNonempty (b₀ : B) (x₀ : X) :
    Nonempty (TauCeti.BasedMap B X b₀ x₀) := ⟨const B b₀ x₀⟩

/-- Two based maps agree if and only if their underlying continuous maps agree pointwise. -/
@[scoped ext] theorem ext {b₀ : B} {x₀ : X} {f g : TauCeti.BasedMap B X b₀ x₀}
    (h : ∀ b, f.1 b = g.1 b) : f = g := Subtype.ext (_root_.ContinuousMap.ext h)

/-- Over a subsingleton domain `B`, every based map equals `PaperLib.BasedMap.const B b₀ x₀`. -/
theorem eq_const_of_subsingleton [Subsingleton B] {b₀ : B} {x₀ : X}
    (f : TauCeti.BasedMap B X b₀ x₀) : f = const B b₀ x₀ := by
  ext b; exact (congrArg f.1 (Subsingleton.elim b b₀)).trans f.2

/-- Over a subsingleton `B`, `TauCeti.BasedMap B X b₀ x₀` has unique element `const B b₀ x₀`. -/
scoped instance instUniqueOfSubsingleton [Subsingleton B] (b₀ : B) (x₀ : X) :
    Unique (TauCeti.BasedMap B X b₀ x₀) where
  default := const B b₀ x₀
  uniq := eq_const_of_subsingleton

/-- If `{x₀}` is closed in `X`, subtype inclusion `TauCeti.BasedMap B X b₀ x₀ → C(B, X)` is a
closed embedding. -/
theorem isClosedEmbedding_subtypeVal {b₀ : B} {x₀ : X} (hx : IsClosed ({x₀} : Set X)) :
    IsClosedEmbedding (Subtype.val : TauCeti.BasedMap B X b₀ x₀ → C(B, X)) :=
  (isClosed_setOf_eval_eq hx).isClosedEmbedding_subtypeVal

/-- In a `T₁` target space `X`, subtype inclusion `TauCeti.BasedMap B X b₀ x₀ → C(B, X)` is a
closed embedding. -/
theorem isClosedEmbedding_subtypeVal_of_t1Space [T1Space X] (b₀ : B) (x₀ : X) :
    IsClosedEmbedding (Subtype.val : TauCeti.BasedMap B X b₀ x₀ → C(B, X)) :=
  isClosedEmbedding_subtypeVal isClosed_singleton
end Foundations
section RealWitnesses

/-- The identity map on `ℝ` viewed as an element of `TauCeti.BasedMap ℝ ℝ 0 0`. -/
def idRealZero : TauCeti.BasedMap ℝ ℝ 0 0 := ⟨_root_.ContinuousMap.id ℝ, rfl⟩

/-- Definitional formula for `PaperLib.BasedMap.idRealZero`. -/
theorem idRealZero_def : idRealZero = ⟨_root_.ContinuousMap.id ℝ, rfl⟩ := (rfl)

@[simp, grind =] theorem val_idRealZero : idRealZero.1 = _root_.ContinuousMap.id ℝ := (rfl)

@[grind =] theorem idRealZero_apply (x : ℝ) : idRealZero.1 x = x := (rfl)

/-- On `(ℝ, 0)`, `idRealZero` is distinct from `PaperLib.BasedMap.const ℝ 0 0`. -/
theorem idRealZero_ne_const : idRealZero ≠ const ℝ 0 0 := fun h ↦ by
  have h1 := congrArg (fun f : TauCeti.BasedMap ℝ ℝ 0 0 ↦ f.1 1) h
  norm_num [idRealZero] at h1

/-- Concrete nontriviality witness on `TauCeti.BasedMap ℝ ℝ 0 0`. -/
scoped instance instNontrivialRealZero : Nontrivial (TauCeti.BasedMap ℝ ℝ 0 0) :=
  ⟨⟨idRealZero, const ℝ 0 0, idRealZero_ne_const⟩⟩

/-- The evaluation fiber `{f : C(ℝ, ℝ) | f 0 = 0}` is nonempty. -/
theorem nonempty_setOf_eval_zero_eq_zero_real :
    ({f : C(ℝ, ℝ) | f 0 = 0} : Set C(ℝ, ℝ)).Nonempty :=
  ⟨_root_.ContinuousMap.const ℝ 0, rfl⟩

/-- The evaluation fiber `{f : C(ℝ, ℝ) | f 0 = 0}` is a proper subset of `C(ℝ, ℝ)`. -/
theorem setOf_eval_zero_eq_zero_ne_univ_real :
    ({f : C(ℝ, ℝ) | f 0 = 0} : Set C(ℝ, ℝ)) ≠ Set.univ := fun h ↦ by
  have hmem : _root_.ContinuousMap.const ℝ (1 : ℝ) ∈
      ({f : C(ℝ, ℝ) | f 0 = 0} : Set C(ℝ, ℝ)) :=
    h ▸ Set.mem_univ _
  norm_num at hmem
end RealWitnesses
section Postcomp
variable {B X Y Z : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {b₀ : B} {x₀ : X} {y₀ : Y} {z₀ : Z}
/-- Pointed postcomposition sends `PaperLib.BasedMap.const B b₀ x₀` to
`PaperLib.BasedMap.const B b₀ y₀`. -/
@[simp, grind =] theorem map_const (g : C(X, Y)) (hg : g x₀ = y₀) :
    TauCeti.BasedMap.map g hg (const B b₀ x₀) = const B b₀ y₀ := by
  ext b; rw [TauCeti.BasedMap.map_apply, const_apply, const_apply, hg]

/-- Pointed postcomposition `TauCeti.BasedMap.map g hg` bundled as a continuous map. -/
def mapContinuousMap (g : C(X, Y)) (hg : g x₀ = y₀) :
    C(TauCeti.BasedMap B X b₀ x₀, TauCeti.BasedMap B Y b₀ y₀) :=
  ⟨TauCeti.BasedMap.map g hg, TauCeti.BasedMap.continuous_map g hg⟩

/-- Definitional formula for `PaperLib.BasedMap.mapContinuousMap`. -/
theorem mapContinuousMap_def (g : C(X, Y)) (hg : g x₀ = y₀) :
    mapContinuousMap (B := B) (b₀ := b₀) g hg =
      ⟨TauCeti.BasedMap.map g hg, TauCeti.BasedMap.continuous_map g hg⟩ := (rfl)

@[simp, grind =] theorem mapContinuousMap_apply (g : C(X, Y)) (hg : g x₀ = y₀)
    (f : TauCeti.BasedMap B X b₀ x₀) :
    mapContinuousMap g hg f = TauCeti.BasedMap.map g hg f := (rfl)

/-- Identity law for bundled pointed postcomposition `PaperLib.BasedMap.mapContinuousMap`. -/
@[grind =] theorem mapContinuousMap_id :
    mapContinuousMap (B := B) (b₀ := b₀) (x₀ := x₀) (_root_.ContinuousMap.id X) rfl =
      _root_.ContinuousMap.id (TauCeti.BasedMap B X b₀ x₀) :=
  _root_.ContinuousMap.ext TauCeti.BasedMap.map_id

/-- Functorial composition law for bundled pointed postcomposition
`PaperLib.BasedMap.mapContinuousMap`. -/
@[simp, grind =] theorem mapContinuousMap_comp (g₂ : C(Y, Z)) (hg₂ : g₂ y₀ = z₀)
    (g₁ : C(X, Y)) (hg₁ : g₁ x₀ = y₀) :
    (mapContinuousMap (B := B) (b₀ := b₀) g₂ hg₂).comp (mapContinuousMap g₁ hg₁) =
      mapContinuousMap (g₂.comp g₁) (by rw [_root_.ContinuousMap.comp_apply, hg₁, hg₂]) := by
  apply _root_.ContinuousMap.ext; intro f; simp
end Postcomp
section Precomp
variable {B B' B'' X Y : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace B''] [TopologicalSpace X] [TopologicalSpace Y]
  {b₀ : B} {b₀' : B'} {b₀'' : B''} {x₀ : X} {y₀ : Y}

/-- Contravariant pointed precomposition along `h : C(B', B)` satisfying `h b₀' = b₀`. -/
def precomp (h : C(B', B)) (hh : h b₀' = b₀) (f : TauCeti.BasedMap B X b₀ x₀) :
    TauCeti.BasedMap B' X b₀' x₀ :=
  ⟨f.1.comp h, by rw [_root_.ContinuousMap.comp_apply, hh, f.2]⟩

/-- Definitional formula for `PaperLib.BasedMap.precomp`. -/
theorem precomp_def (h : C(B', B)) (hh : h b₀' = b₀) (f : TauCeti.BasedMap B X b₀ x₀) :
    precomp h hh f = ⟨f.1.comp h, by rw [_root_.ContinuousMap.comp_apply, hh, f.2]⟩ := (rfl)

@[simp, grind =] theorem val_precomp (h : C(B', B)) (hh : h b₀' = b₀)
    (f : TauCeti.BasedMap B X b₀ x₀) : (precomp h hh f).1 = f.1.comp h := (rfl)

@[grind =] theorem precomp_apply (h : C(B', B)) (hh : h b₀' = b₀)
    (f : TauCeti.BasedMap B X b₀ x₀) (b' : B') : (precomp h hh f).1 b' = f.1 (h b') := (rfl)

/-- Pointed precomposition with `ContinuousMap.id B` is the identity on
`TauCeti.BasedMap B X b₀ x₀`. -/
@[grind =] theorem precomp_id (f : TauCeti.BasedMap B X b₀ x₀) :
    precomp (_root_.ContinuousMap.id B) rfl f = f := by ext b; rfl

/-- Contravariant composition law for pointed precomposition `PaperLib.BasedMap.precomp`. -/
@[simp, grind =] theorem precomp_comp (h₁ : C(B', B)) (hh₁ : h₁ b₀' = b₀)
    (h₂ : C(B'', B')) (hh₂ : h₂ b₀'' = b₀') (f : TauCeti.BasedMap B X b₀ x₀) :
    precomp h₂ hh₂ (precomp h₁ hh₁ f) =
      precomp (h₁.comp h₂) (by rw [_root_.ContinuousMap.comp_apply, hh₂, hh₁]) f := by
  ext b''; rfl

/-- Pointed precomposition maps `PaperLib.BasedMap.const B b₀ x₀` to
`PaperLib.BasedMap.const B' b₀' x₀`. -/
@[simp, grind =] theorem precomp_const (h : C(B', B)) (hh : h b₀' = b₀) :
    precomp h hh (const B b₀ x₀) = const B' b₀' x₀ := by ext b'; rfl

/-- Pointed postcomposition and pointed precomposition commute strictly. -/
theorem map_precomp (g : C(X, Y)) (hg : g x₀ = y₀) (h : C(B', B)) (hh : h b₀' = b₀)
    (f : TauCeti.BasedMap B X b₀ x₀) :
    TauCeti.BasedMap.map g hg (precomp h hh f) =
      precomp h hh (TauCeti.BasedMap.map g hg f) := by ext b'; simp

/-- Pointed precomposition along `h : C(B', B)` is continuous. -/
theorem continuous_precomp (h : C(B', B)) (hh : h b₀' = b₀) :
    Continuous (precomp (X := X) (x₀ := x₀) h hh) :=
  continuous_induced_rng.mpr
    ((_root_.ContinuousMap.continuous_precomp h).comp continuous_subtype_val)

/-- Contravariant pointed precomposition bundled as a continuous map. -/
def precompContinuousMap (h : C(B', B)) (hh : h b₀' = b₀) :
    C(TauCeti.BasedMap B X b₀ x₀, TauCeti.BasedMap B' X b₀' x₀) :=
  ⟨precomp h hh, continuous_precomp h hh⟩

/-- Definitional formula for `PaperLib.BasedMap.precompContinuousMap`. -/
theorem precompContinuousMap_def (h : C(B', B)) (hh : h b₀' = b₀) :
    precompContinuousMap (X := X) (x₀ := x₀) h hh =
      ⟨precomp h hh, continuous_precomp h hh⟩ := (rfl)

@[simp, grind =] theorem precompContinuousMap_apply (h : C(B', B)) (hh : h b₀' = b₀)
    (f : TauCeti.BasedMap B X b₀ x₀) : precompContinuousMap h hh f = precomp h hh f := (rfl)

/-- Identity law for bundled pointed precomposition
`PaperLib.BasedMap.precompContinuousMap`. -/
@[simp, grind =] theorem precompContinuousMap_id :
    precompContinuousMap (X := X) (b₀ := b₀) (x₀ := x₀) (_root_.ContinuousMap.id B) rfl =
      _root_.ContinuousMap.id (TauCeti.BasedMap B X b₀ x₀) :=
  _root_.ContinuousMap.ext precomp_id

/-- Contravariant composition law for `PaperLib.BasedMap.precompContinuousMap`. -/
@[simp, grind =] theorem precompContinuousMap_comp (h₁ : C(B', B)) (hh₁ : h₁ b₀' = b₀)
    (h₂ : C(B'', B')) (hh₂ : h₂ b₀'' = b₀') :
    (precompContinuousMap (X := X) (x₀ := x₀) h₂ hh₂).comp
      (precompContinuousMap h₁ hh₁) =
      precompContinuousMap (h₁.comp h₂)
        (by rw [_root_.ContinuousMap.comp_apply, hh₂, hh₁]) := by
  apply _root_.ContinuousMap.ext; intro f; simp

/-- Bundled pointed postcomposition and precomposition commute strictly. -/
theorem mapContinuousMap_comp_precompContinuousMap (g : C(X, Y)) (hg : g x₀ = y₀)
    (h : C(B', B)) (hh : h b₀' = b₀) :
    (mapContinuousMap g hg).comp (precompContinuousMap h hh) =
      (precompContinuousMap h hh).comp (mapContinuousMap g hg) :=
  _root_.ContinuousMap.ext (map_precomp g hg h hh)
end Precomp
section CongrHomeomorph
variable {B B' B'' X Y Z : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace B''] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {b₀ : B} {b₀' : B'} {b₀'' : B''} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Homeomorphism of based mapping spaces induced by pointed homeomorphisms `φ : B ≃ₜ B'`
and `ψ : X ≃ₜ Y`, sending `f` to `ψ ∘ f ∘ φ⁻¹`. -/
def congrHomeomorph (φ : B ≃ₜ B') (hφ : φ b₀ = b₀') (ψ : X ≃ₜ Y)
    (hψ : ψ x₀ = y₀) :
    TauCeti.BasedMap B X b₀ x₀ ≃ₜ TauCeti.BasedMap B' Y b₀' y₀ where
  toFun f :=
    TauCeti.BasedMap.map (ψ : C(X, Y)) hψ
      (precomp (φ.symm : C(B', B)) (φ.symm_apply_eq.mpr hφ.symm) f)
  invFun f :=
    TauCeti.BasedMap.map (ψ.symm : C(Y, X)) (ψ.symm_apply_eq.mpr hψ.symm)
      (precomp (φ : C(B, B')) hφ f)
  left_inv f := by ext b; simp
  right_inv f := by ext b'; simp
  continuous_toFun := (TauCeti.BasedMap.continuous_map _ _).comp (continuous_precomp _ _)
  continuous_invFun := (TauCeti.BasedMap.continuous_map _ _).comp (continuous_precomp _ _)

/-- Definitional formula for `PaperLib.BasedMap.congrHomeomorph`. -/
theorem congrHomeomorph_def (φ : B ≃ₜ B') (hφ : φ b₀ = b₀') (ψ : X ≃ₜ Y)
    (hψ : ψ x₀ = y₀) (f : TauCeti.BasedMap B X b₀ x₀) :
    congrHomeomorph φ hφ ψ hψ f =
      TauCeti.BasedMap.map (ψ : C(X, Y)) hψ
        (precomp (φ.symm : C(B', B)) (φ.symm_apply_eq.mpr hφ.symm) f) := (rfl)

@[simp, grind =] theorem congrHomeomorph_apply (φ : B ≃ₜ B') (hφ : φ b₀ = b₀')
    (ψ : X ≃ₜ Y) (hψ : ψ x₀ = y₀) (f : TauCeti.BasedMap B X b₀ x₀) (b' : B') :
    (congrHomeomorph φ hφ ψ hψ f).1 b' = ψ (f.1 (φ.symm b')) := by
  rw [congrHomeomorph_def]; simp

/-- Pointwise evaluation formula for `(PaperLib.BasedMap.congrHomeomorph φ hφ ψ hψ).symm`. -/
@[grind =] theorem congrHomeomorph_symm_apply (φ : B ≃ₜ B') (hφ : φ b₀ = b₀')
    (ψ : X ≃ₜ Y) (hψ : ψ x₀ = y₀) (f : TauCeti.BasedMap B' Y b₀' y₀) (b : B) :
    ((congrHomeomorph φ hφ ψ hψ).symm f).1 b = ψ.symm (f.1 (φ b)) := by
  change (TauCeti.BasedMap.map (ψ.symm : C(Y, X)) _ (precomp (φ : C(B, B')) hφ f)).1 b = _; simp

/-- `PaperLib.BasedMap.congrHomeomorph` maps `const B b₀ x₀` to `const B' b₀' y₀`. -/
@[simp, grind =] theorem congrHomeomorph_const (φ : B ≃ₜ B') (hφ : φ b₀ = b₀')
    (ψ : X ≃ₜ Y) (hψ : ψ x₀ = y₀) :
    congrHomeomorph φ hφ ψ hψ (const B b₀ x₀) = const B' b₀' y₀ := by ext b'; simp [hψ]

/-- Identity homeomorphisms induce `Homeomorph.refl` on `TauCeti.BasedMap B X b₀ x₀`. -/
@[grind =] theorem congrHomeomorph_refl :
    congrHomeomorph (_root_.Homeomorph.refl B) (rfl : _root_.Homeomorph.refl B b₀ = b₀)
      (_root_.Homeomorph.refl X) (rfl : _root_.Homeomorph.refl X x₀ = x₀) =
      _root_.Homeomorph.refl (TauCeti.BasedMap B X b₀ x₀) := by
  apply _root_.Homeomorph.ext; intro f; ext b
  exact congrHomeomorph_apply (_root_.Homeomorph.refl B) rfl (_root_.Homeomorph.refl X) rfl f b

/-- Symmetry of `PaperLib.BasedMap.congrHomeomorph` inverts both factor homeomorphisms. -/
@[simp, grind =] theorem congrHomeomorph_symm (φ : B ≃ₜ B') (hφ : φ b₀ = b₀')
    (ψ : X ≃ₜ Y) (hψ : ψ x₀ = y₀) :
    (congrHomeomorph φ hφ ψ hψ).symm =
      congrHomeomorph φ.symm (φ.symm_apply_eq.mpr hφ.symm) ψ.symm
        (ψ.symm_apply_eq.mpr hψ.symm) := by
  apply _root_.Homeomorph.ext; intro f; ext b; simp [congrHomeomorph_symm_apply]

/-- Transitivity of `PaperLib.BasedMap.congrHomeomorph` under composition of homeomorphisms. -/
@[simp, grind =] theorem congrHomeomorph_trans (φ₁ : B ≃ₜ B') (hφ₁ : φ₁ b₀ = b₀')
    (ψ₁ : X ≃ₜ Y) (hψ₁ : ψ₁ x₀ = y₀) (φ₂ : B' ≃ₜ B'')
    (hφ₂ : φ₂ b₀' = b₀'')
    (ψ₂ : Y ≃ₜ Z) (hψ₂ : ψ₂ y₀ = z₀) :
    (congrHomeomorph φ₁ hφ₁ ψ₁ hψ₁).trans (congrHomeomorph φ₂ hφ₂ ψ₂ hψ₂) =
      congrHomeomorph (φ₁.trans φ₂) (by simp [hφ₁, hφ₂]) (ψ₁.trans ψ₂)
        (by simp [hψ₁, hψ₂]) := by apply _root_.Homeomorph.ext; intro f; ext b''; simp
end CongrHomeomorph
end BasedMap

/-! ### Coproduct and regular-domain target-product exponential homeomorphisms -/

namespace ContinuousMap
section SumMaps
variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

variable (A B) in
/-- Left coproduct injection `Sum.inl : A → A ⊕ B` bundled as a continuous map. -/
def inl : C(A, A ⊕ B) := ⟨Sum.inl, continuous_inl⟩

variable (A B) in
/-- Definitional formula for `PaperLib.ContinuousMap.inl`. -/
theorem inl_def : inl A B = ⟨Sum.inl, continuous_inl⟩ := (rfl)

@[simp, grind =] theorem coe_inl : ⇑(inl A B) = (Sum.inl : A → A ⊕ B) := (rfl)

@[simp, grind =] theorem inl_apply (a : A) : inl A B a = Sum.inl a := (rfl)

variable (A B) in
/-- Right coproduct injection `Sum.inr : B → A ⊕ B` bundled as a continuous map. -/
def inr : C(B, A ⊕ B) := ⟨Sum.inr, continuous_inr⟩

variable (A B) in
/-- Definitional formula for `PaperLib.ContinuousMap.inr`. -/
theorem inr_def : inr A B = ⟨Sum.inr, continuous_inr⟩ := (rfl)

@[simp, grind =] theorem coe_inr : ⇑(inr A B) = (Sum.inr : B → A ⊕ B) := (rfl)

@[simp, grind =] theorem inr_apply (b : B) : inr A B b = Sum.inr b := (rfl)

/-- Binary coproduct elimination `Sum.elim f g : A ⊕ B → X` bundled as a continuous map. -/
def sumElim (f : C(A, X)) (g : C(B, X)) : C(A ⊕ B, X) :=
  ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩

/-- Definitional formula for `PaperLib.ContinuousMap.sumElim`. -/
theorem sumElim_def (f : C(A, X)) (g : C(B, X)) :
    sumElim f g = ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩ := (rfl)

@[simp, grind =] theorem coe_sumElim (f : C(A, X)) (g : C(B, X)) :
    ⇑(sumElim f g) = Sum.elim f g := (rfl)

@[simp, grind =] theorem sumElim_inl (f : C(A, X)) (g : C(B, X)) (a : A) :
    sumElim f g (Sum.inl a) = f a := (rfl)

@[simp, grind =] theorem sumElim_inr (f : C(A, X)) (g : C(B, X)) (b : B) :
    sumElim f g (Sum.inr b) = g b := (rfl)

@[simp, grind =] theorem sumElim_comp_inl (f : C(A, X)) (g : C(B, X)) :
    (sumElim f g).comp (inl A B) = f := by ext a; rfl

@[simp, grind =] theorem sumElim_comp_inr (f : C(A, X)) (g : C(B, X)) :
    (sumElim f g).comp (inr A B) = g := by ext b; rfl
end SumMaps
end ContinuousMap

namespace Homeomorph
section ExponentialHomeomorphs

/-- Binary coproduct exponential homeomorphism `C(A ⊕ B, X) ≃ₜ C(A, X) × C(B, X)` on all
topological spaces `A`, `B`, and `X`. -/
def sumContinuousMapProd (A B X : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] : C(A ⊕ B, X) ≃ₜ C(A, X) × C(B, X) where
  toFun f := (f.comp (PaperLib.ContinuousMap.inl A B), f.comp (PaperLib.ContinuousMap.inr A B))
  invFun p := PaperLib.ContinuousMap.sumElim p.1 p.2
  left_inv f := by ext (a | b) <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun :=
    (_root_.ContinuousMap.continuous_precomp _).prodMk (_root_.ContinuousMap.continuous_precomp _)
  continuous_invFun := by
    refine _root_.ContinuousMap.continuous_compactOpen.mpr fun K hK U hU ↦ ?_
    have hKA : IsCompact (Sum.inl ⁻¹' K) := IsClosedEmbedding.inl.isCompact_preimage hK
    have hKB : IsCompact (Sum.inr ⁻¹' K) := IsClosedEmbedding.inr.isCompact_preimage hK
    have heq :
        {p : C(A, X) × C(B, X) | MapsTo (PaperLib.ContinuousMap.sumElim p.1 p.2) K U} =
        {f : C(A, X) | MapsTo f (Sum.inl ⁻¹' K) U} ×ˢ
          {g : C(B, X) | MapsTo g (Sum.inr ⁻¹' K) U} := by
      ext ⟨f, g⟩
      simp only [mem_ofPred_eq, mem_prod, MapsTo, Sum.forall, PaperLib.ContinuousMap.coe_sumElim,
        Sum.elim_inl, Sum.elim_inr, mem_preimage]
    rw [heq]
    exact (_root_.ContinuousMap.isOpen_setOfPred_mapsTo hKA hU).prod
      (_root_.ContinuousMap.isOpen_setOfPred_mapsTo hKB hU)

/-- Definitional formula for `PaperLib.Homeomorph.sumContinuousMapProd`. -/
theorem sumContinuousMapProd_def {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (f : C(A ⊕ B, X)) :
    sumContinuousMapProd A B X f =
      (f.comp (PaperLib.ContinuousMap.inl A B), f.comp (PaperLib.ContinuousMap.inr A B)) := (rfl)

@[simp, grind =] theorem sumContinuousMapProd_apply_fst {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] (f : C(A ⊕ B, X)) :
    (sumContinuousMapProd A B X f).1 = f.comp (PaperLib.ContinuousMap.inl A B) := (rfl)

@[simp, grind =] theorem sumContinuousMapProd_apply_snd {A B X : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] (f : C(A ⊕ B, X)) :
    (sumContinuousMapProd A B X f).2 = f.comp (PaperLib.ContinuousMap.inr A B) := (rfl)

@[simp, grind =] theorem sumContinuousMapProd_symm_apply_inl {A B X : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (p : C(A, X) × C(B, X)) (a : A) :
    (sumContinuousMapProd A B X).symm p (Sum.inl a) = p.1 a := (rfl)

@[simp, grind =] theorem sumContinuousMapProd_symm_apply_inr {A B X : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (p : C(A, X) × C(B, X)) (b : B) :
    (sumContinuousMapProd A B X).symm p (Sum.inr b) = p.2 b := (rfl)

/-- Indexed coproduct exponential homeomorphism `C(Σ i, B i, X) ≃ₜ ∀ i, C(B i, X)` on all
topological spaces `B i` and `X`. -/
def sigmaContinuousMapPi {ι : Type*} (B : ι → Type*) (X : Type*)
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X] :
    C(Σ i, B i, X) ≃ₜ ∀ i, C(B i, X) where
  toFun f i := f.comp (_root_.ContinuousMap.sigmaMk i)
  invFun := _root_.ContinuousMap.sigma
  left_inv f := by ext ⟨i, b⟩; rfl
  right_inv p := by ext i b; rfl
  continuous_toFun := continuous_pi fun _ ↦ _root_.ContinuousMap.continuous_precomp _
  continuous_invFun := by
    refine _root_.ContinuousMap.continuous_compactOpen.mpr fun K hK U hU ↦ ?_
    have hcover : K ⊆ ⋃ i, Set.range (Sigma.mk i) := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x.1, x.2, rfl⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i ↦ Set.range (Sigma.mk i))
      (fun _ ↦ IsOpenEmbedding.sigmaMk.isOpen_range) hcover
    have heq : {p : ∀ i, C(B i, X) | MapsTo (_root_.ContinuousMap.sigma p) K U} =
        (t : Set ι).pi fun i ↦ {f : C(B i, X) | MapsTo f (Sigma.mk i ⁻¹' K) U} := by
      ext p
      simp only [mem_ofPred_eq, mem_pi, Finset.mem_coe, MapsTo, Sigma.forall,
        _root_.ContinuousMap.sigma_apply, mem_preimage]
      refine ⟨fun hp i _ b hb ↦ hp i b hb, fun hp i b hb ↦ ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hb)
      obtain ⟨jt, ⟨b', hb'⟩⟩ := Set.mem_iUnion.mp hj
      cases hb'
      exact hp i jt hb
    rw [heq]
    exact isOpen_set_pi t.finite_toSet fun i _ ↦
      _root_.ContinuousMap.isOpen_setOfPred_mapsTo
        (IsClosedEmbedding.sigmaMk.isCompact_preimage hK) hU

/-- Definitional formula for `PaperLib.Homeomorph.sigmaContinuousMapPi`. -/
theorem sigmaContinuousMapPi_def {ι : Type*} {B : ι → Type*} {X : Type*}
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X] (f : C(Σ i, B i, X)) (i : ι) :
    sigmaContinuousMapPi B X f i = f.comp (_root_.ContinuousMap.sigmaMk i) := (rfl)

@[simp, grind =] theorem sigmaContinuousMapPi_apply {ι : Type*} {B : ι → Type*} {X : Type*}
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X] (f : C(Σ i, B i, X)) (i : ι) (b : B i) :
    sigmaContinuousMapPi B X f i b = f ⟨i, b⟩ := (rfl)

@[simp, grind =] theorem sigmaContinuousMapPi_symm_apply {ι : Type*} {B : ι → Type*}
    {X : Type*} [∀ i, TopologicalSpace (B i)] [TopologicalSpace X]
    (p : ∀ i, C(B i, X)) (x : Σ i, B i) :
    (sigmaContinuousMapPi B X).symm p x = p x.1 x.2 := (rfl)

/-- Target-product exponential homeomorphism `C(B, X × Y) ≃ₜ C(B, X) × C(B, Y)` over a regular
domain space `B` and arbitrary topological spaces `X` and `Y`. -/
def continuousMapProd {B X Y : Type*} [TopologicalSpace B] [RegularSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] :
    C(B, X × Y) ≃ₜ C(B, X) × C(B, Y) where
  toFun f := (_root_.ContinuousMap.fst.comp f, _root_.ContinuousMap.snd.comp f)
  invFun p := p.1.prodMk p.2
  left_inv f := by ext b <;> rfl
  right_inv p := by ext b <;> rfl
  continuous_toFun :=
    (_root_.ContinuousMap.continuous_postcomp _).prodMk
      (_root_.ContinuousMap.continuous_postcomp _)
  continuous_invFun := _root_.ContinuousMap.continuous_prodMk'

/-- Definitional formula for `PaperLib.Homeomorph.continuousMapProd`. -/
theorem continuousMapProd_def {B X Y : Type*} [TopologicalSpace B] [RegularSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(B, X × Y)) :
    continuousMapProd f = (_root_.ContinuousMap.fst.comp f, _root_.ContinuousMap.snd.comp f) :=
      (rfl)

@[simp, grind =] theorem continuousMapProd_apply_fst {B X Y : Type*} [TopologicalSpace B]
    [RegularSpace B] [TopologicalSpace X] [TopologicalSpace Y] (f : C(B, X × Y)) :
    (continuousMapProd f).1 = _root_.ContinuousMap.fst.comp f := (rfl)

@[simp, grind =] theorem continuousMapProd_apply_snd {B X Y : Type*} [TopologicalSpace B]
    [RegularSpace B] [TopologicalSpace X] [TopologicalSpace Y] (f : C(B, X × Y)) :
    (continuousMapProd f).2 = _root_.ContinuousMap.snd.comp f := (rfl)

@[simp, grind =] theorem continuousMapProd_symm_apply {B X Y : Type*} [TopologicalSpace B]
    [RegularSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(B, X) × C(B, Y)) (b : B) : continuousMapProd.symm p b = (p.1 b, p.2 b) := (rfl)
end ExponentialHomeomorphs
end Homeomorph

namespace BasedMap
section ProdHomeomorph
variable {B X Y : Type*} [TopologicalSpace B] [RegularSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointed target-product homeomorphism over a regular domain space `B`:
`BasedMap B (X × Y) b₀ (x₀, y₀) ≃ₜ BasedMap B X b₀ x₀ × BasedMap B Y b₀ y₀`. -/
def prodHomeomorph (b₀ : B) (x₀ : X) (y₀ : Y) :
    TauCeti.BasedMap B (X × Y) b₀ (x₀, y₀) ≃ₜ
      TauCeti.BasedMap B X b₀ x₀ × TauCeti.BasedMap B Y b₀ y₀ where
  toFun f :=
    (TauCeti.BasedMap.map _root_.ContinuousMap.fst rfl f,
      TauCeti.BasedMap.map _root_.ContinuousMap.snd rfl f)
  invFun p := ⟨p.1.1.prodMk p.2.1, by rw [_root_.ContinuousMap.prod_eval, p.1.2, p.2.2]⟩
  left_inv f := ext fun b ↦ Prod.ext (TauCeti.BasedMap.map_apply _root_.ContinuousMap.fst rfl f b)
    (TauCeti.BasedMap.map_apply _root_.ContinuousMap.snd rfl f b)
  right_inv p := Prod.ext
    (ext fun b ↦ TauCeti.BasedMap.map_apply _root_.ContinuousMap.fst rfl ⟨p.1.1.prodMk p.2.1, _⟩ b)
    (ext fun b ↦ TauCeti.BasedMap.map_apply _root_.ContinuousMap.snd rfl ⟨p.1.1.prodMk p.2.1, _⟩ b)
  continuous_toFun :=
    (TauCeti.BasedMap.continuous_map _ _).prodMk (TauCeti.BasedMap.continuous_map _ _)
  continuous_invFun :=
    (_root_.ContinuousMap.continuous_prodMk'.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk
      fun p ↦ Prod.ext p.1.2 p.2.2

/-- Definitional formula for `PaperLib.BasedMap.prodHomeomorph`. -/
theorem prodHomeomorph_def (b₀ : B) (x₀ : X) (y₀ : Y)
    (f : TauCeti.BasedMap B (X × Y) b₀ (x₀, y₀)) :
    prodHomeomorph b₀ x₀ y₀ f =
      (TauCeti.BasedMap.map _root_.ContinuousMap.fst rfl f,
        TauCeti.BasedMap.map _root_.ContinuousMap.snd rfl f) := (rfl)

@[simp, grind =] theorem prodHomeomorph_apply_fst (b₀ : B) (x₀ : X) (y₀ : Y)
    (f : TauCeti.BasedMap B (X × Y) b₀ (x₀, y₀)) (b : B) :
    (prodHomeomorph b₀ x₀ y₀ f).1.1 b = (f.1 b).1 := by rw [prodHomeomorph_def]; simp

@[simp, grind =] theorem prodHomeomorph_apply_snd (b₀ : B) (x₀ : X) (y₀ : Y)
    (f : TauCeti.BasedMap B (X × Y) b₀ (x₀, y₀)) (b : B) :
    (prodHomeomorph b₀ x₀ y₀ f).2.1 b = (f.1 b).2 := by rw [prodHomeomorph_def]; simp

@[simp, grind =] theorem prodHomeomorph_symm_apply (b₀ : B) (x₀ : X) (y₀ : Y)
    (p : TauCeti.BasedMap B X b₀ x₀ × TauCeti.BasedMap B Y b₀ y₀) (b : B) :
    ((prodHomeomorph b₀ x₀ y₀).symm p).1 b = (p.1.1 b, p.2.1 b) := (rfl)

@[simp, grind =] theorem prodHomeomorph_const (b₀ : B) (x₀ : X) (y₀ : Y) :
    prodHomeomorph b₀ x₀ y₀ (const B b₀ (x₀, y₀)) =
      (const B b₀ x₀, const B b₀ y₀) :=
  Prod.ext (ext fun b ↦ prodHomeomorph_apply_fst b₀ x₀ y₀ (const B b₀ (x₀, y₀)) b)
    (ext fun b ↦ prodHomeomorph_apply_snd b₀ x₀ y₀ (const B b₀ (x₀, y₀)) b)
end ProdHomeomorph
end BasedMap

/-! ### Parameterized composition continuity and homotopy functoriality -/

namespace ContinuousMap
section ParameterizedComp

/-- Parameterized postcomposition `(p, f) ↦ (a ↦ G(p, f(a)))` is jointly continuous from
`P × C(A, X)` to `C(A, Y)` for every `G : C(P × X, Y)` with no assumptions on `P`, `A`, `X`, `Y`.
-/
theorem continuous_postcomp_prod {P A X Y : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] (G : C(P × X, Y)) :
    Continuous (fun q : P × C(A, X) ↦ (G.curry q.1).comp q.2) := by
  simp_rw [continuous_iff_continuousAt, ContinuousAt, _root_.ContinuousMap.tendsto_nhds_compactOpen]
  rintro ⟨p₀, f₀⟩ K hK U hU hKU
  obtain ⟨S, V, hS, hV, hpS, hKV, hSV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := p₀)) (hK.image f₀.continuous)
      (hU.preimage G.continuous) (by
        rintro ⟨p, x⟩ ⟨hp, a, ha, rfl⟩
        rw [mem_singleton_iff] at hp; subst hp; exact hKU ha)
  refine Filter.eventually_of_mem (prod_mem_nhds (hS.mem_nhds (hpS rfl))
    (_root_.ContinuousMap.eventually_mapsTo hK hV (mapsTo_iff_image_subset.mpr hKV))) ?_
  rintro ⟨p, f⟩ ⟨hp, hf⟩ a ha
  exact hSV ⟨hp, hf ha⟩

/-- Parameterized precomposition `(p, f) ↦ (a ↦ f(H(p, a)))` is jointly continuous from
`P × C(B, X)` to `C(A, X)` whenever `P` is locally compact, with no assumptions on `A`, `B`, `X`.
-/
theorem continuous_precomp_prod {P A B X : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] (H : C(P × A, B)) :
    Continuous (fun q : P × C(B, X) ↦ q.2.comp (H.curry q.1)) := by
  simp_rw [continuous_iff_continuousAt, ContinuousAt, _root_.ContinuousMap.tendsto_nhds_compactOpen]
  rintro ⟨p₀, f₀⟩ K hK U hU hKU
  obtain ⟨S, V, hS, _, hpS, hKV, hSV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := p₀)) hK
      ((hU.preimage f₀.continuous).preimage H.continuous) (by
        rintro ⟨p, a⟩ ⟨hp, ha⟩
        rw [mem_singleton_iff] at hp; subst hp; exact hKU ha)
  obtain ⟨J, hJc, hpJ, hJS⟩ := exists_compact_subset hS (hpS rfl)
  have hMc : IsCompact (H '' (J ×ˢ K)) := (hJc.prod hK).image H.continuous
  have hMU : MapsTo f₀ (H '' (J ×ˢ K)) U := by
    rintro _ ⟨⟨p, a⟩, ⟨hp, ha⟩, rfl⟩
    exact hSV ⟨hJS hp, hKV ha⟩
  refine Filter.eventually_of_mem (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hpJ)
    (_root_.ContinuousMap.eventually_mapsTo hMc hU hMU)) ?_
  rintro ⟨p, f⟩ ⟨hp, hf⟩ a ha
  exact hf ⟨(p, a), ⟨hp, ha⟩, rfl⟩
end ParameterizedComp
section CompLeftContinuousMap
variable {A X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

variable (A) in
/-- Postcomposition by `g : C(X, Y)` bundled as a continuous map `C(C(A, X), C(A, Y))`. -/
def compLeftContinuousMap (g : C(X, Y)) : C(C(A, X), C(A, Y)) where
  toFun f := g.comp f
  continuous_toFun := _root_.ContinuousMap.continuous_postcomp g

variable (A) in
/-- Definitional formula for `PaperLib.ContinuousMap.compLeftContinuousMap`. -/
theorem compLeftContinuousMap_def (g : C(X, Y)) :
    compLeftContinuousMap A g = ⟨fun f ↦ g.comp f, _root_.ContinuousMap.continuous_postcomp g⟩ :=
  (rfl)

@[simp, grind =] theorem compLeftContinuousMap_apply (g : C(X, Y)) (f : C(A, X)) :
    compLeftContinuousMap A g f = g.comp f := (rfl)

@[simp, grind =] theorem compLeftContinuousMap_id :
    compLeftContinuousMap A (_root_.ContinuousMap.id X) = _root_.ContinuousMap.id C(A, X) := by
  ext f a; rfl

@[simp, grind =] theorem compLeftContinuousMap_comp (g₂ : C(Y, Z)) (g₁ : C(X, Y)) :
    (compLeftContinuousMap A g₂).comp (compLeftContinuousMap A g₁) =
      compLeftContinuousMap A (g₂.comp g₁) := by ext f a; rfl

theorem compRightContinuousMap_id :
    _root_.ContinuousMap.compRightContinuousMap X (_root_.ContinuousMap.id A) =
      _root_.ContinuousMap.id C(A, X) := by ext f a; rfl

theorem compRightContinuousMap_comp {B C : Type*} [TopologicalSpace B]
    [TopologicalSpace C] (h₁ : C(B, C)) (h₂ : C(A, B)) :
    (_root_.ContinuousMap.compRightContinuousMap X h₂).comp
        (_root_.ContinuousMap.compRightContinuousMap X h₁) =
      _root_.ContinuousMap.compRightContinuousMap X (h₁.comp h₂) := by ext f a; rfl
end CompLeftContinuousMap

namespace Homotopy
section UnbasedMappingSpace
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

variable (A) in
/-- A homotopy `G` between `g₀, g₁ : C(X, Y)` induces a homotopy between postcomposition maps on
`C(A, X)` for arbitrary spaces `A`, `X`, and `Y`. -/
def compLeftContinuousMap {g₀ g₁ : C(X, Y)} (G : g₀.Homotopy g₁) :
    (PaperLib.ContinuousMap.compLeftContinuousMap A g₀).Homotopy
      (PaperLib.ContinuousMap.compLeftContinuousMap A g₁) where
  toFun q := (G.toContinuousMap.curry q.1).comp q.2
  continuous_toFun := continuous_postcomp_prod G.toContinuousMap
  map_zero_left f := by ext a; exact G.apply_zero (f a)
  map_one_left f := by ext a; exact G.apply_one (f a)

/-- Definitional formula for `PaperLib.ContinuousMap.Homotopy.compLeftContinuousMap`. -/
theorem compLeftContinuousMap_def {g₀ g₁ : C(X, Y)} (G : g₀.Homotopy g₁)
    (q : I × C(A, X)) :
    compLeftContinuousMap A G q = (G.toContinuousMap.curry q.1).comp q.2 := (rfl)

@[simp, grind =] theorem compLeftContinuousMap_apply {g₀ g₁ : C(X, Y)} (G : g₀.Homotopy g₁)
    (q : I × C(A, X)) (a : A) : compLeftContinuousMap A G q a = G (q.1, q.2 a) := (rfl)

variable (X) in
/-- A homotopy `H` between `h₀, h₁ : C(A, B)` induces a homotopy between precomposition maps
`C(B, X) → C(A, X)` for arbitrary spaces `A`, `B`, and `X`. -/
def compRightContinuousMap {h₀ h₁ : C(A, B)} (H : h₀.Homotopy h₁) :
    (_root_.ContinuousMap.compRightContinuousMap X h₀).Homotopy
      (_root_.ContinuousMap.compRightContinuousMap X h₁) where
  toFun q := q.2.comp (H.toContinuousMap.curry q.1)
  continuous_toFun := continuous_precomp_prod H.toContinuousMap
  map_zero_left f := by ext a; exact congrArg f (H.apply_zero a)
  map_one_left f := by ext a; exact congrArg f (H.apply_one a)

/-- Definitional formula for `PaperLib.ContinuousMap.Homotopy.compRightContinuousMap`. -/
theorem compRightContinuousMap_def {h₀ h₁ : C(A, B)} (H : h₀.Homotopy h₁)
    (q : I × C(B, X)) :
    compRightContinuousMap X H q = q.2.comp (H.toContinuousMap.curry q.1) := (rfl)

@[simp, grind =] theorem compRightContinuousMap_apply {h₀ h₁ : C(A, B)} (H : h₀.Homotopy h₁)
    (q : I × C(B, X)) (a : A) : compRightContinuousMap X H q a = q.2 (H (q.1, a)) := (rfl)
end UnbasedMappingSpace
end Homotopy

namespace Homotopic
section UnbasedMappingSpace
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

variable (A) in
/-- Homotopic maps `g₀, g₁ : C(X, Y)` induce homotopic postcomposition maps on `C(A, X)`. -/
theorem compLeftContinuousMap {g₀ g₁ : C(X, Y)} (h : g₀.Homotopic g₁) :
    (PaperLib.ContinuousMap.compLeftContinuousMap A g₀).Homotopic
      (PaperLib.ContinuousMap.compLeftContinuousMap A g₁) :=
  h.map (Homotopy.compLeftContinuousMap A)

variable (X) in
/-- Homotopic maps `h₀, h₁ : C(A, B)` induce homotopic precomposition maps on `C(B, X)`. -/
theorem compRightContinuousMap {h₀ h₁ : C(A, B)} (h : h₀.Homotopic h₁) :
    (_root_.ContinuousMap.compRightContinuousMap X h₀).Homotopic
      (_root_.ContinuousMap.compRightContinuousMap X h₁) :=
  h.map (Homotopy.compRightContinuousMap X)
end UnbasedMappingSpace
end Homotopic

namespace HomotopyEquiv
section UnbasedCongr
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopy equivalences `φ : A ≃ₕ B` and `ψ : X ≃ₕ Y` induce a homotopy equivalence
`C(A, X) ≃ₕ C(B, Y)` with no compactness or separation assumptions on `A`, `B`, `X`, or `Y`. -/
def arrowCongr (φ : A ≃ₕ B) (ψ : X ≃ₕ Y) : C(A, X) ≃ₕ C(B, Y) where
  toFun :=
    (compLeftContinuousMap B ψ.toFun).comp (_root_.ContinuousMap.compRightContinuousMap X φ.invFun)
  invFun :=
    (compLeftContinuousMap A ψ.invFun).comp (_root_.ContinuousMap.compRightContinuousMap Y φ.toFun)
  left_inv := by
    have hcomp :
        ((compLeftContinuousMap A ψ.invFun).comp
            (_root_.ContinuousMap.compRightContinuousMap Y φ.toFun)).comp
          ((compLeftContinuousMap B ψ.toFun).comp
            (_root_.ContinuousMap.compRightContinuousMap X φ.invFun)) =
        (compLeftContinuousMap A (ψ.invFun.comp ψ.toFun)).comp
          (_root_.ContinuousMap.compRightContinuousMap X (φ.invFun.comp φ.toFun)) := by
      ext f a; rfl
    have hid :
        (compLeftContinuousMap A (_root_.ContinuousMap.id X)).comp
          (_root_.ContinuousMap.compRightContinuousMap X (_root_.ContinuousMap.id A)) =
          _root_.ContinuousMap.id C(A, X) := by
      ext f a; rfl
    rw [hcomp, ← hid]
    exact _root_.ContinuousMap.Homotopic.comp (Homotopic.compLeftContinuousMap A ψ.left_inv)
      (Homotopic.compRightContinuousMap X φ.left_inv)
  right_inv := by
    have hcomp :
        ((compLeftContinuousMap B ψ.toFun).comp
            (_root_.ContinuousMap.compRightContinuousMap X φ.invFun)).comp
          ((compLeftContinuousMap A ψ.invFun).comp
            (_root_.ContinuousMap.compRightContinuousMap Y φ.toFun)) =
        (compLeftContinuousMap B (ψ.toFun.comp ψ.invFun)).comp
          (_root_.ContinuousMap.compRightContinuousMap Y (φ.toFun.comp φ.invFun)) := by
      ext f b; rfl
    have hid :
        (compLeftContinuousMap B (_root_.ContinuousMap.id Y)).comp
          (_root_.ContinuousMap.compRightContinuousMap Y (_root_.ContinuousMap.id B)) =
          _root_.ContinuousMap.id C(B, Y) := by
      ext f b; rfl
    rw [hcomp, ← hid]
    exact _root_.ContinuousMap.Homotopic.comp (Homotopic.compLeftContinuousMap B ψ.right_inv)
      (Homotopic.compRightContinuousMap Y φ.right_inv)

/-- Forward-map formula for `PaperLib.ContinuousMap.HomotopyEquiv.arrowCongr`. -/
theorem arrowCongr_def (φ : A ≃ₕ B) (ψ : X ≃ₕ Y) :
    (arrowCongr φ ψ).toFun =
      (compLeftContinuousMap B ψ.toFun).comp
        (_root_.ContinuousMap.compRightContinuousMap X φ.invFun) := (rfl)

@[simp, grind =] theorem arrowCongr_apply (φ : A ≃ₕ B) (ψ : X ≃ₕ Y) (f : C(A, X))
    (b : B) : arrowCongr φ ψ f b = ψ (f (φ.symm b)) := (rfl)

@[grind =] theorem arrowCongr_symm_apply (φ : A ≃ₕ B) (ψ : X ≃ₕ Y)
    (g : C(B, Y)) (a : A) : (arrowCongr φ ψ).symm g a = ψ.symm (g (φ a)) := (rfl)

@[simp, grind =] theorem arrowCongr_symm (φ : A ≃ₕ B) (ψ : X ≃ₕ Y) :
    (arrowCongr φ ψ).symm = arrowCongr φ.symm ψ.symm := (rfl)

variable (B X) in
/-- Over a contractible space `B` with `b₀ : B`, `ContinuousMap.const'` and
`TauCeti.mappingSpaceEval b₀` form a homotopy equivalence `X ≃ₕ C(B, X)` for every `X`. -/
noncomputable def constContinuousMap [ContractibleSpace B] (b₀ : B) : X ≃ₕ C(B, X) where
  toFun := _root_.ContinuousMap.const'
  invFun := TauCeti.mappingSpaceEval b₀
  left_inv := by rw [TauCeti.mappingSpaceEval_comp_const']
  right_inv := by
    obtain ⟨p, hp⟩ := id_nullhomotopic B
    obtain ⟨γ⟩ := PathConnectedSpace.joined p b₀
    have hp₀ : (_root_.ContinuousMap.const B p).Homotopic (_root_.ContinuousMap.const B b₀) :=
      ⟨{ toFun := fun q ↦ γ q.1
         continuous_toFun := γ.continuous.comp continuous_fst
         map_zero_left := fun _ ↦ γ.source
         map_one_left := fun _ ↦ γ.target }⟩
    have hid : (_root_.ContinuousMap.const B b₀).Homotopic (_root_.ContinuousMap.id B) :=
      (hp.trans hp₀).symm
    have hcomp : _root_.ContinuousMap.const'.comp (TauCeti.mappingSpaceEval (X := X) b₀) =
        _root_.ContinuousMap.compRightContinuousMap X (_root_.ContinuousMap.const B b₀) := by
      ext f b; simp
    rw [hcomp, ← compRightContinuousMap_id]
    exact Homotopic.compRightContinuousMap X hid

variable (B X) in
/-- Forward-map formula for `PaperLib.ContinuousMap.HomotopyEquiv.constContinuousMap`. -/
theorem constContinuousMap_def [ContractibleSpace B] (b₀ : B) :
    (constContinuousMap B X b₀).toFun = _root_.ContinuousMap.const' := (rfl)

@[simp, grind =] theorem constContinuousMap_apply [ContractibleSpace B] (b₀ : B) (x : X) :
    constContinuousMap B X b₀ x = _root_.ContinuousMap.const B x := (rfl)

@[simp, grind =] theorem constContinuousMap_symm_apply [ContractibleSpace B] (b₀ : B)
    (f : C(B, X)) : (constContinuousMap B X b₀).symm f = f b₀ := by
  change TauCeti.mappingSpaceEval b₀ f = f b₀; simp
end UnbasedCongr
end HomotopyEquiv
end ContinuousMap

/-! ### Pointed homotopies and pointed homotopy equivalences on based mapping spaces -/

namespace BasedMap
section PointedHomotopy
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {a₀ : A} {b₀ : B} {x₀ : X} {y₀ : Y}

/-- A homotopy `G` from `g₀` to `g₁` relative to `{x₀}` induces a homotopy between pointed
postcomposition maps on `TauCeti.BasedMap A X a₀ x₀` relative to `{const A a₀ x₀}`. -/
def homotopyMapOfHomotopyRel {g₀ g₁ : C(X, Y)} (hg₀ : g₀ x₀ = y₀)
    (hg₁ : g₁ x₀ = y₀) (G : g₀.HomotopyRel g₁ {x₀}) :
    (mapContinuousMap (B := A) (b₀ := a₀) g₀ hg₀).HomotopyRel
      (mapContinuousMap g₁ hg₁) {const A a₀ x₀} where
  toFun q := ⟨(G.toContinuousMap.curry q.1).comp q.2.1, by
    simpa [q.2.2, hg₀] using G.eq_fst q.1 (Set.mem_singleton x₀)⟩
  continuous_toFun :=
    ((PaperLib.ContinuousMap.continuous_postcomp_prod G.toContinuousMap).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      fun q ↦ by simpa [q.2.2, hg₀] using G.eq_fst q.1 (Set.mem_singleton x₀)
  map_zero_left f := by ext a; simp
  map_one_left f := by ext a; simp
  prop' t f hf := by
    rw [Set.mem_singleton_iff] at hf; subst hf; ext a
    simpa [hg₀] using G.eq_fst t (Set.mem_singleton x₀)

/-- Underlying-map formula for `PaperLib.BasedMap.homotopyMapOfHomotopyRel`. -/
theorem homotopyMapOfHomotopyRel_def {g₀ g₁ : C(X, Y)} (hg₀ : g₀ x₀ = y₀)
    (hg₁ : g₁ x₀ = y₀) (G : g₀.HomotopyRel g₁ {x₀})
    (q : I × TauCeti.BasedMap A X a₀ x₀) :
    (homotopyMapOfHomotopyRel hg₀ hg₁ G q).1 =
      (G.toContinuousMap.curry q.1).comp q.2.1 := (rfl)

@[simp, grind =] theorem homotopyMapOfHomotopyRel_apply {g₀ g₁ : C(X, Y)}
    (hg₀ : g₀ x₀ = y₀) (hg₁ : g₁ x₀ = y₀) (G : g₀.HomotopyRel g₁ {x₀})
    (q : I × TauCeti.BasedMap A X a₀ x₀) (a : A) :
    (homotopyMapOfHomotopyRel hg₀ hg₁ G q).1 a = G (q.1, q.2.1 a) := (rfl)

/-- Homotopies relative to `{x₀}` induce pointed homotopies of postcomposition maps fixing
`PaperLib.BasedMap.const`. -/
theorem homotopicRel_mapContinuousMap {g₀ g₁ : C(X, Y)} (hg₀ : g₀ x₀ = y₀)
    (hg₁ : g₁ x₀ = y₀) (hG : g₀.HomotopicRel g₁ {x₀}) :
    (mapContinuousMap (B := A) (b₀ := a₀) g₀ hg₀).HomotopicRel
      (mapContinuousMap g₁ hg₁) {const A a₀ x₀} :=
  hG.map (homotopyMapOfHomotopyRel hg₀ hg₁)

/-- Homotopies relative to `{x₀}` induce homotopies of pointed postcomposition maps on
`TauCeti.BasedMap`. -/
theorem homotopic_mapContinuousMap {g₀ g₁ : C(X, Y)} (hg₀ : g₀ x₀ = y₀)
    (hg₁ : g₁ x₀ = y₀) (hG : g₀.HomotopicRel g₁ {x₀}) :
    (mapContinuousMap (B := A) (b₀ := a₀) g₀ hg₀).Homotopic (mapContinuousMap g₁ hg₁) :=
  (homotopicRel_mapContinuousMap hg₀ hg₁ hG).homotopic

/-- A homotopy `H` from `h₀` to `h₁` relative to `{a₀}` induces a homotopy between pointed
precomposition maps on `TauCeti.BasedMap B X b₀ x₀` fixing `const B b₀ x₀`. -/
def homotopyPrecompOfHomotopyRel {h₀ h₁ : C(A, B)} (hh₀ : h₀ a₀ = b₀)
    (hh₁ : h₁ a₀ = b₀) (H : h₀.HomotopyRel h₁ {a₀}) :
    (precompContinuousMap (X := X) (x₀ := x₀) h₀ hh₀).HomotopyRel
      (precompContinuousMap h₁ hh₁) {const B b₀ x₀} where
  toFun q := ⟨q.2.1.comp (H.toContinuousMap.curry q.1), by
    have ha : H (q.1, a₀) = b₀ := (H.eq_fst q.1 (Set.mem_singleton a₀)).trans hh₀
    simpa [ha] using q.2.2⟩
  continuous_toFun :=
    ((PaperLib.ContinuousMap.continuous_precomp_prod H.toContinuousMap).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      fun q ↦ by
        have ha : H (q.1, a₀) = b₀ := (H.eq_fst q.1 (Set.mem_singleton a₀)).trans hh₀
        simpa [ha] using q.2.2
  map_zero_left f := by ext a; exact congrArg f.1 (H.apply_zero a)
  map_one_left f := by ext a; exact congrArg f.1 (H.apply_one a)
  prop' t f hf := by rw [Set.mem_singleton_iff] at hf; subst hf; ext a; simp

/-- Underlying-map formula for `PaperLib.BasedMap.homotopyPrecompOfHomotopyRel`. -/
theorem homotopyPrecompOfHomotopyRel_def {h₀ h₁ : C(A, B)} (hh₀ : h₀ a₀ = b₀)
    (hh₁ : h₁ a₀ = b₀) (H : h₀.HomotopyRel h₁ {a₀})
    (q : I × TauCeti.BasedMap B X b₀ x₀) :
    (homotopyPrecompOfHomotopyRel hh₀ hh₁ H q).1 =
      q.2.1.comp (H.toContinuousMap.curry q.1) := (rfl)

@[simp, grind =] theorem homotopyPrecompOfHomotopyRel_apply {h₀ h₁ : C(A, B)}
    (hh₀ : h₀ a₀ = b₀) (hh₁ : h₁ a₀ = b₀) (H : h₀.HomotopyRel h₁ {a₀})
    (q : I × TauCeti.BasedMap B X b₀ x₀) (a : A) :
    (homotopyPrecompOfHomotopyRel hh₀ hh₁ H q).1 a = q.2.1 (H (q.1, a)) := (rfl)

/-- Homotopies relative to `{a₀}` induce pointed homotopies of precomposition maps fixing
`PaperLib.BasedMap.const`. -/
theorem homotopicRel_precompContinuousMap {h₀ h₁ : C(A, B)} (hh₀ : h₀ a₀ = b₀)
    (hh₁ : h₁ a₀ = b₀) (hH : h₀.HomotopicRel h₁ {a₀}) :
    (precompContinuousMap (X := X) (x₀ := x₀) h₀ hh₀).HomotopicRel
      (precompContinuousMap h₁ hh₁) {const B b₀ x₀} :=
  hH.map (homotopyPrecompOfHomotopyRel hh₀ hh₁)

/-- Homotopies relative to `{a₀}` induce homotopies of pointed precomposition maps on
`TauCeti.BasedMap`. -/
theorem homotopic_precompContinuousMap {h₀ h₁ : C(A, B)} (hh₀ : h₀ a₀ = b₀)
    (hh₁ : h₁ a₀ = b₀) (hH : h₀.HomotopicRel h₁ {a₀}) :
    (precompContinuousMap (X := X) (x₀ := x₀) h₀ hh₀).Homotopic
      (precompContinuousMap h₁ hh₁) :=
  (homotopicRel_precompContinuousMap hh₀ hh₁ hH).homotopic

/-- Pointed homotopy inverse maps `g : C(X, Y)` and `g' : C(Y, X)` relative to `{x₀}` and `{y₀}`
induce a homotopy equivalence `TauCeti.BasedMap B X b₀ x₀ ≃ₕ TauCeti.BasedMap B Y b₀ y₀`. -/
def mapHomotopyEquiv (g : C(X, Y)) (g' : C(Y, X)) (hg : g x₀ = y₀) (hg' : g' y₀ = x₀)
    (hl : (g'.comp g).HomotopicRel (_root_.ContinuousMap.id X) {x₀})
    (hr : (g.comp g').HomotopicRel (_root_.ContinuousMap.id Y) {y₀}) :
    TauCeti.BasedMap B X b₀ x₀ ≃ₕ TauCeti.BasedMap B Y b₀ y₀ where
  toFun := mapContinuousMap g hg
  invFun := mapContinuousMap g' hg'
  left_inv := by
    rw [mapContinuousMap_comp, ← mapContinuousMap_id]
    exact homotopic_mapContinuousMap _ _ hl
  right_inv := by
    rw [mapContinuousMap_comp, ← mapContinuousMap_id]
    exact homotopic_mapContinuousMap _ _ hr

/-- Forward-map formula for `PaperLib.BasedMap.mapHomotopyEquiv`. -/
theorem mapHomotopyEquiv_def (g : C(X, Y)) (g' : C(Y, X)) (hg : g x₀ = y₀)
    (hg' : g' y₀ = x₀) (hl : (g'.comp g).HomotopicRel (_root_.ContinuousMap.id X) {x₀})
    (hr : (g.comp g').HomotopicRel (_root_.ContinuousMap.id Y) {y₀}) :
    (mapHomotopyEquiv (B := B) (b₀ := b₀) g g' hg hg' hl hr).toFun =
      mapContinuousMap g hg := (rfl)

@[simp, grind =] theorem mapHomotopyEquiv_apply (g : C(X, Y)) (g' : C(Y, X))
    (hg : g x₀ = y₀) (hg' : g' y₀ = x₀)
    (hl : (g'.comp g).HomotopicRel (_root_.ContinuousMap.id X) {x₀})
    (hr : (g.comp g').HomotopicRel (_root_.ContinuousMap.id Y) {y₀})
    (f : TauCeti.BasedMap B X b₀ x₀) :
    mapHomotopyEquiv g g' hg hg' hl hr f = TauCeti.BasedMap.map g hg f := (rfl)

@[simp, grind =] theorem mapHomotopyEquiv_symm_apply (g : C(X, Y)) (g' : C(Y, X))
    (hg : g x₀ = y₀) (hg' : g' y₀ = x₀)
    (hl : (g'.comp g).HomotopicRel (_root_.ContinuousMap.id X) {x₀})
    (hr : (g.comp g').HomotopicRel (_root_.ContinuousMap.id Y) {y₀})
    (f : TauCeti.BasedMap B Y b₀ y₀) :
    (mapHomotopyEquiv g g' hg hg' hl hr).symm f = TauCeti.BasedMap.map g' hg' f := (rfl)

/-- `PaperLib.BasedMap.mapHomotopyEquiv` maps `const B b₀ x₀` to `const B b₀ y₀`. -/
@[grind =] theorem mapHomotopyEquiv_const (g : C(X, Y)) (g' : C(Y, X))
    (hg : g x₀ = y₀) (hg' : g' y₀ = x₀)
    (hl : (g'.comp g).HomotopicRel (_root_.ContinuousMap.id X) {x₀})
    (hr : (g.comp g').HomotopicRel (_root_.ContinuousMap.id Y) {y₀}) :
    mapHomotopyEquiv g g' hg hg' hl hr (const B b₀ x₀) = const B b₀ y₀ := by simp

/-- Pointed homotopy inverse maps `h : C(A, B)` and `h' : C(B, A)` relative to `{a₀}` and `{b₀}`
induce a homotopy equivalence `TauCeti.BasedMap B X b₀ x₀ ≃ₕ TauCeti.BasedMap A X a₀ x₀`. -/
def precompHomotopyEquiv (h : C(A, B)) (h' : C(B, A)) (hh : h a₀ = b₀) (hh' : h' b₀ = a₀)
    (hl : (h'.comp h).HomotopicRel (_root_.ContinuousMap.id A) {a₀})
    (hr : (h.comp h').HomotopicRel (_root_.ContinuousMap.id B) {b₀}) :
    TauCeti.BasedMap B X b₀ x₀ ≃ₕ TauCeti.BasedMap A X a₀ x₀ where
  toFun := precompContinuousMap h hh
  invFun := precompContinuousMap h' hh'
  left_inv := by
    rw [precompContinuousMap_comp, ← precompContinuousMap_id]
    exact homotopic_precompContinuousMap _ _ hr
  right_inv := by
    rw [precompContinuousMap_comp, ← precompContinuousMap_id]
    exact homotopic_precompContinuousMap _ _ hl

/-- Forward-map formula for `PaperLib.BasedMap.precompHomotopyEquiv`. -/
theorem precompHomotopyEquiv_def (h : C(A, B)) (h' : C(B, A)) (hh : h a₀ = b₀)
    (hh' : h' b₀ = a₀) (hl : (h'.comp h).HomotopicRel (_root_.ContinuousMap.id A) {a₀})
    (hr : (h.comp h').HomotopicRel (_root_.ContinuousMap.id B) {b₀}) :
    (precompHomotopyEquiv (X := X) (x₀ := x₀) h h' hh hh' hl hr).toFun =
      precompContinuousMap h hh := (rfl)

@[simp, grind =] theorem precompHomotopyEquiv_apply (h : C(A, B)) (h' : C(B, A))
    (hh : h a₀ = b₀) (hh' : h' b₀ = a₀)
    (hl : (h'.comp h).HomotopicRel (_root_.ContinuousMap.id A) {a₀})
    (hr : (h.comp h').HomotopicRel (_root_.ContinuousMap.id B) {b₀})
    (f : TauCeti.BasedMap B X b₀ x₀) :
    precompHomotopyEquiv h h' hh hh' hl hr f = precomp h hh f := (rfl)

@[simp, grind =] theorem precompHomotopyEquiv_symm_apply (h : C(A, B)) (h' : C(B, A))
    (hh : h a₀ = b₀) (hh' : h' b₀ = a₀)
    (hl : (h'.comp h).HomotopicRel (_root_.ContinuousMap.id A) {a₀})
    (hr : (h.comp h').HomotopicRel (_root_.ContinuousMap.id B) {b₀})
    (f : TauCeti.BasedMap A X a₀ x₀) :
    (precompHomotopyEquiv h h' hh hh' hl hr).symm f = precomp h' hh' f := (rfl)

/-- `PaperLib.BasedMap.precompHomotopyEquiv` maps `const B b₀ x₀` to `const A a₀ x₀`. -/
@[grind =] theorem precompHomotopyEquiv_const (h : C(A, B)) (h' : C(B, A))
    (hh : h a₀ = b₀) (hh' : h' b₀ = a₀)
    (hl : (h'.comp h).HomotopicRel (_root_.ContinuousMap.id A) {a₀})
    (hr : (h.comp h').HomotopicRel (_root_.ContinuousMap.id B) {b₀}) :
    precompHomotopyEquiv h h' hh hh' hl hr (const B b₀ x₀) = const A a₀ x₀ := by simp
end PointedHomotopy
end BasedMap

end PaperLib
