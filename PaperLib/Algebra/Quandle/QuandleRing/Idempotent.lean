module

public import PaperLib.Algebra.Quandle.Covering
public import PaperLib.Algebra.Quandle.HomQuandle
public import PaperLib.Algebra.Quandle.QuandleRing.Basic

/-!
# Idempotents of Quandle Rings and Idempotent Quandles

This module develops the theory of nonzero idempotents `PaperLib.QuandleRing.idempotents k S` in
shelf and quandle rings `PaperLib.QuandleRing k S`, characterizing trivial and nontrivial
idempotents, proving the idempotent structure theorems for trivial shelves over integral domains
and commutative quandles over `ZMod 2`, introducing the idempotent quandle predicate
`PaperLib.QuandleRing.IsIdempotentQuandle` and its induced `Quandle` structure, proving the
covering-induced idempotent quandle theorem without involutory assumptions, analyzing mediality
and augmentation obstructions (including a `ZMod 2`-dihedral counterexample where the product of
two nonzero idempotents vanishes), and recording the canonical open conjectures on integral
quandle ring idempotents.

## Main definitions

- `PaperLib.QuandleRing.idempotents`, `PaperLib.QuandleRing.IsTrivialIdempotent`,
  `PaperLib.QuandleRing.HasOnlyTrivialIdempotents`: nonzero idempotents and trivial-idempotent
  predicates.
- `PaperLib.QuandleRing.IsIdempotentQuandle`,
  `PaperLib.QuandleRing.IsIdempotentQuandle.toQuandle`: idempotent quandle predicate and induced
  `Quandle` structure.
- `PaperLib.QuandleRing.AugmentationOneConjecture`,
  `PaperLib.QuandleRing.FiniteLatinTrivialIdempotentsConjecture`: canonical open conjectures on
  integral quandle ring idempotents.

## Main results

- `PaperLib.QuandleRing.mem_idempotents_iff`, `PaperLib.QuandleRing.of_mem_idempotents`,
  `PaperLib.QuandleRing.zero_not_mem_idempotents`,
  `PaperLib.QuandleRing.isTrivialIdempotent_iff`, `PaperLib.QuandleRing.isTrivialIdempotent_of`,
  `PaperLib.QuandleRing.hasOnlyTrivialIdempotents_iff`,
  `PaperLib.QuandleRing.hasOnlyTrivialIdempotents_congr`,
  `PaperLib.QuandleRing.hasOnlyTrivialIdempotents_of_isEmpty`,
  `PaperLib.QuandleRing.isIdempotentElem_map`,
  `PaperLib.QuandleRing.map_mem_idempotents_of_injective`,
  `PaperLib.QuandleRing.mapEquiv_mem_idempotents_iff`,
  `PaperLib.QuandleRing.augmentation_eq_zero_or_one_of_mem_idempotents`: core idempotent API,
  functoriality, and integral-domain augmentation dichotomy.
- `PaperLib.QuandleRing.isIdempotentQuandle_iff`,
  `PaperLib.QuandleRing.IsIdempotentQuandle.bijOn_mul_right`,
  `PaperLib.QuandleRing.IsIdempotentQuandle.mul_mem`,
  `PaperLib.QuandleRing.IsIdempotentQuandle.right_distrib`,
  `PaperLib.QuandleRing.isIdempotentQuandle_iff_exists_quandle`,
  `PaperLib.QuandleRing.isIdempotentQuandle_congr`,
  `PaperLib.QuandleRing.medial_toQuandle_of_medial`: idempotent quandle characterization,
  equivalence invariance, and preservation of mediality.
- `PaperLib.QuandleRing.mem_idempotents_iff_augmentation_eq_one_of_isTrivial`,
  `PaperLib.QuandleRing.idempotents_eq_finset_sum_of_isTrivial`,
  `PaperLib.QuandleRing.mul_mem_idempotents_of_isTrivial`,
  `PaperLib.QuandleRing.isIdempotentQuandle_of_isTrivial`,
  `PaperLib.QuandleRing.isTrivial_toQuandle_of_isTrivial`: exact idempotent description and
  trivial idempotent quandle structure for trivial shelves over integral domains.
- `PaperLib.QuandleRing.isIdempotentElem_of_isCommutative_zmod_two`,
  `PaperLib.QuandleRing.mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two`,
  `PaperLib.QuandleRing.mem_idempotents_iff_exists_nonempty_finset_of_isCommutative_zmod_two`,
  `PaperLib.QuandleRing.card_idempotents_zmod_two_of_isCommutative`,
  `PaperLib.QuandleRing.fintypeCard_idempotents_zmod_two_of_isCommutative`: idempotent
  classification and exact cardinality `2 ^ |X| - 1` for commutative quandles over `ZMod 2`.
- `PaperLib.QuandleRing.mul_eq_zero_of_map_eq_zero_of_isCovering`,
  `PaperLib.QuandleRing.mul_eq_map_innerAut_of_map_eq_of_isCovering`,
  `PaperLib.QuandleRing.isIdempotentQuandle_of_isCovering_of_hasOnlyTrivialIdempotents`,
  `PaperLib.QuandleRing.isIdempotentQuandle_of_hasOnlyTrivialIdempotents`: covering kernel
  annihilation, inner-automorphism right multiplication, and covering-induced idempotent quandle
  theorem.
- `PaperLib.QuandleRing.mul_right_distrib_of_medial_of_isIdempotentElem`,
  `PaperLib.QuandleRing.mul_left_distrib_of_medial_of_isIdempotentElem`,
  `PaperLib.QuandleRing.isIdempotentElem_mul_of_medial`,
  `PaperLib.QuandleRing.mul_mem_idempotents_of_medial_of_augmentation_eq_one`,
  `PaperLib.QuandleRing.exists_medial_idempotents_mul_eq_zero`,
  `PaperLib.QuandleRing.augmentation_eq_one_of_isIdempotentQuandle`: medial distributivity,
  augmentation-one closure, zero-product obstruction over `ZMod 2`, and augmentation necessity.
- `PaperLib.QuandleRing.hasOnlyTrivialIdempotents_int_dihedral_three`,
  `PaperLib.QuandleRing.isIdempotentQuandle_int_dihedral_six`,
  `PaperLib.QuandleRing.not_hasOnlyTrivialIdempotents_zmod_two_dihedral_three`,
  `PaperLib.QuandleRing.not_isIdempotentQuandle_zmod_two_dihedral_three`: concrete dihedral
  quandle ring results and sharpness witnesses.

## References

- K. Bonvallet, B. Hartley, D. S. Passman, and M. K. Smith, *Group rings with simple augmentation
  ideals*, Proceedings of the American Mathematical Society **56** (1976), 79-82,
  DOI `10.1090/s0002-9939-1976-0399145-0`.
- R. Brauer, *On the Algebraic Structure of Group Rings*, Journal of the Mathematical Society of
  Japan **3** (1951), 237-251, DOI `10.2969/jmsj/00310237`.
- M. Elhamdadi and S. Nelson, *Quandles*, American Mathematical Society, Providence, RI, 2015,
  DOI `10.1090/stml/074`.
- N. Jacobson, *Structure of Rings*, American Mathematical Society, Providence, RI, 1956,
  DOI `10.1090/coll/037`.
- D. Joyce, *A classifying invariant of knots, the knot quandle*, Journal of Pure and Applied
  Algebra **23** (1982), 37-65, DOI `10.1016/0022-4049(82)90077-9`.
- I. B. S. Passi, *Group Rings and Their Augmentation Ideals*, Springer-Verlag, Berlin, 1979,
  DOI `10.1007/bfb0067186`.
-/

public section

open scoped Quandles

namespace PaperLib.QuandleRing

/-! ### Core Idempotent API -/

section Core
variable (k S : Type*) [Semiring k] [Shelf S]

/-- The set of nonzero idempotent elements `u ≠ 0 ∧ u * u = u` of `PaperLib.QuandleRing k S`. -/
def idempotents : Set (QuandleRing k S) := {u | u ≠ 0 ∧ IsIdempotentElem u}

/-- Definitional unfolding of `PaperLib.QuandleRing.idempotents`. -/
theorem idempotents_def : idempotents k S = {u | u ≠ 0 ∧ IsIdempotentElem u} := by rfl

variable {k S}

/-- Membership in `PaperLib.QuandleRing.idempotents k S` means being nonzero and idempotent. -/
@[simp, grind =] theorem mem_idempotents_iff {u : QuandleRing k S} :
    u ∈ idempotents k S ↔ u ≠ 0 ∧ IsIdempotentElem u := by rfl

/-- `0` is never in `PaperLib.QuandleRing.idempotents k S`. -/
theorem zero_not_mem_idempotents : (0 : QuandleRing k S) ∉ idempotents k S := fun h ↦ h.1 rfl

/-- Every basis element `of k x` in a quandle ring over `[Nontrivial k]` lies in `idempotents`. -/
theorem of_mem_idempotents [Nontrivial k] {Q : Type*} [Quandle Q] (x : Q) :
    of k x ∈ idempotents k Q :=
  ⟨of_ne_zero x, isIdempotentElem_of x⟩

end Core

section TrivialIdempotent
variable {k S : Type*} [Semiring k]

/-- An element `u : PaperLib.QuandleRing k S` is a trivial idempotent if `u = of k x` for some
`x : S`. -/
def IsTrivialIdempotent (u : QuandleRing k S) : Prop := ∃ x : S, u = of k x

/-- Definitional unfolding of `PaperLib.QuandleRing.IsTrivialIdempotent`. -/
theorem isTrivialIdempotent_def (u : QuandleRing k S) :
    IsTrivialIdempotent u = (∃ x : S, u = of k x) := by rfl

/-- Characterization of `PaperLib.QuandleRing.IsTrivialIdempotent u` as equality with some
`of k x`. -/
@[grind =] theorem isTrivialIdempotent_iff {u : QuandleRing k S} :
    IsTrivialIdempotent u ↔ ∃ x : S, u = of k x := by rfl

/-- Every basis element `of k x` is a trivial idempotent. -/
theorem isTrivialIdempotent_of (x : S) : IsTrivialIdempotent (of k x) := ⟨x, rfl⟩

end TrivialIdempotent

section HasOnlyTrivial
variable (k S : Type*) [Semiring k] [Shelf S]

/-- `PaperLib.QuandleRing k S` has only trivial idempotents if every `u ∈ idempotents k S` is
`of k x`. -/
def HasOnlyTrivialIdempotents : Prop := ∀ u ∈ idempotents k S, IsTrivialIdempotent u

/-- Definitional unfolding of `PaperLib.QuandleRing.HasOnlyTrivialIdempotents`. -/
theorem hasOnlyTrivialIdempotents_def :
    HasOnlyTrivialIdempotents k S = (∀ u ∈ idempotents k S, IsTrivialIdempotent u) := by rfl

/-- Characterization of `PaperLib.QuandleRing.HasOnlyTrivialIdempotents k S` via basis elements. -/
@[grind =] theorem hasOnlyTrivialIdempotents_iff :
    HasOnlyTrivialIdempotents k S ↔ ∀ u ∈ idempotents k S, ∃ x : S, u = of k x := by rfl

/-- The shelf ring of an empty shelf has no nonzero idempotents, hence only trivial idempotents. -/
theorem hasOnlyTrivialIdempotents_of_isEmpty [IsEmpty S] : HasOnlyTrivialIdempotents k S :=
  fun _ hu ↦ (hu.1 (ext isEmptyElim)).elim

end HasOnlyTrivial

section Functoriality
variable {k S₁ S₂ : Type*} [CommSemiring k] [Shelf S₁] [Shelf S₂]

/-- The induced algebra homomorphism `PaperLib.QuandleRing.map k f` preserves idempotent elements.
-/
theorem isIdempotentElem_map (f : S₁ →◃ S₂) {u : QuandleRing k S₁} (hu : IsIdempotentElem u) :
    IsIdempotentElem (map k f u) :=
  (map_mul (map k f) u u).symm.trans (congrArg (map k f) hu.eq)

/-- An injective shelf homomorphism maps `idempotents k S₁` into `idempotents k S₂`. -/
theorem map_mem_idempotents_of_injective {f : S₁ →◃ S₂} (hf : Function.Injective f)
    {u : QuandleRing k S₁} (hu : u ∈ idempotents k S₁) :
    map k f u ∈ idempotents k S₂ :=
  ⟨fun h ↦ hu.1 (map_injective_of_injective hf (h.trans (map_zero _).symm)),
    isIdempotentElem_map f hu.2⟩

/-- A shelf equivalence `e : S₁ ≃◃ S₂` induces an algebra equivalence preserving idempotency. -/
@[simp, grind =] theorem isIdempotentElem_mapEquiv_iff (e : S₁ ≃◃ S₂) {u : QuandleRing k S₁} :
    IsIdempotentElem (mapEquiv k e u) ↔ IsIdempotentElem u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback := isIdempotentElem_map (k := k) e.symm.toShelfHom h
    simpa only [← toNonUnitalAlgHom_mapEquiv, ← mapEquiv_symm,
      NonUnitalAlgEquiv.toNonUnitalAlgHom_apply, NonUnitalAlgEquiv.symm_apply_apply] using hback
  · simpa only [← toNonUnitalAlgHom_mapEquiv,
      NonUnitalAlgEquiv.toNonUnitalAlgHom_apply] using isIdempotentElem_map e.toShelfHom h

/-- A shelf equivalence `e : S₁ ≃◃ S₂` preserves membership in `idempotents`. -/
@[grind =] theorem mapEquiv_mem_idempotents_iff (e : S₁ ≃◃ S₂) {u : QuandleRing k S₁} :
    mapEquiv k e u ∈ idempotents k S₂ ↔ u ∈ idempotents k S₁ := by
  simp [mem_idempotents_iff]

/-- A shelf equivalence preserves the property of being a trivial idempotent. -/
@[grind =] theorem isTrivialIdempotent_mapEquiv_iff (e : S₁ ≃◃ S₂) {u : QuandleRing k S₁} :
    IsTrivialIdempotent (mapEquiv k e u) ↔ IsTrivialIdempotent u := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, EquivLike.injective (mapEquiv k e) ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, hx ▸ mapEquiv_of e x⟩⟩
  rw [hy, mapEquiv_of, e.apply_symm_apply]

/-- `HasOnlyTrivialIdempotents k` is invariant under shelf equivalence. -/
theorem hasOnlyTrivialIdempotents_congr (e : S₁ ≃◃ S₂) :
    HasOnlyTrivialIdempotents k S₁ ↔ HasOnlyTrivialIdempotents k S₂ := by
  refine ⟨fun h₁ v hv ↦ ?_, fun h₂ u hu ↦ (isTrivialIdempotent_mapEquiv_iff e).mp
    (h₂ _ ((mapEquiv_mem_idempotents_iff e).mpr hu))⟩
  have hback := (isTrivialIdempotent_mapEquiv_iff e).mpr
    (h₁ _ ((mapEquiv_mem_idempotents_iff e.symm).mpr hv))
  simpa only [← mapEquiv_symm, NonUnitalAlgEquiv.apply_symm_apply] using hback

end Functoriality

section AugmentationDichotomy
variable {k S : Type*} [CommRing k] [IsDomain k] [Shelf S]

/-- Over an integral domain `k`, every nonzero idempotent in `PaperLib.QuandleRing k S` has
augmentation `0` or `1`. -/
theorem augmentation_eq_zero_or_one_of_mem_idempotents {u : QuandleRing k S}
    (hu : u ∈ idempotents k S) :
    augmentation k S u = 0 ∨ augmentation k S u = 1 :=
  augmentation_eq_zero_or_one_of_isIdempotentElem hu.2

end AugmentationDichotomy

/-! ### Idempotent Quandle Predicate and Induced Quandle Structure -/

section IdempotentQuandle
variable (k S : Type*) [Semiring k] [Shelf S]

/-- Predicate asserting that `idempotents k S` forms a quandle under right-action ring
multiplication `(u ◃ v).1 = v.1 * u.1`: every right multiplication `· * v` restricts to a
bijection on `idempotents k S`, and right multiplication by idempotents is right-distributive. -/
def IsIdempotentQuandle : Prop :=
  (∀ v ∈ idempotents k S, Set.BijOn (· * v) (idempotents k S) (idempotents k S)) ∧
    ∀ u ∈ idempotents k S, ∀ v ∈ idempotents k S, ∀ w ∈ idempotents k S,
      (u * v) * w = (u * w) * (v * w)

/-- Definitional unfolding of `PaperLib.QuandleRing.IsIdempotentQuandle`. -/
theorem isIdempotentQuandle_def :
    IsIdempotentQuandle k S =
      ((∀ v ∈ idempotents k S, Set.BijOn (· * v) (idempotents k S) (idempotents k S)) ∧
        ∀ u ∈ idempotents k S, ∀ v ∈ idempotents k S, ∀ w ∈ idempotents k S,
          (u * v) * w = (u * w) * (v * w)) := by rfl

/-- Characterization of `PaperLib.QuandleRing.IsIdempotentQuandle k S`. -/
@[grind =] theorem isIdempotentQuandle_iff :
    IsIdempotentQuandle k S ↔
      (∀ v ∈ idempotents k S, Set.BijOn (· * v) (idempotents k S) (idempotents k S)) ∧
        ∀ u ∈ idempotents k S, ∀ v ∈ idempotents k S, ∀ w ∈ idempotents k S,
          (u * v) * w = (u * w) * (v * w) := by rfl

variable {k S}

/-- Right multiplication by `v ∈ idempotents k S` is a bijection on `idempotents k S` under
`IsIdempotentQuandle k S`. -/
theorem IsIdempotentQuandle.bijOn_mul_right (h : IsIdempotentQuandle k S)
    {v : QuandleRing k S} (hv : v ∈ idempotents k S) :
    Set.BijOn (· * v) (idempotents k S) (idempotents k S) := h.1 v hv

/-- `idempotents k S` is closed under multiplication whenever `IsIdempotentQuandle k S` holds. -/
theorem IsIdempotentQuandle.mul_mem (h : IsIdempotentQuandle k S)
    {u v : QuandleRing k S} (hu : u ∈ idempotents k S) (hv : v ∈ idempotents k S) :
    u * v ∈ idempotents k S := (h.1 v hv).mapsTo hu

/-- Right-distributivity of multiplication on `idempotents k S` under `IsIdempotentQuandle k S`. -/
theorem IsIdempotentQuandle.right_distrib (h : IsIdempotentQuandle k S)
    {u v w : QuandleRing k S} (hu : u ∈ idempotents k S) (hv : v ∈ idempotents k S)
    (hw : w ∈ idempotents k S) : (u * v) * w = (u * w) * (v * w) := h.2 u hu v hv w hw

/-- The canonical `Quandle` structure on `idempotents k S` induced by `IsIdempotentQuandle k S`,
with left-action shelf operation `(u ◃ v).1 = v.1 * u.1`. -/
@[instance_reducible]
noncomputable def IsIdempotentQuandle.toQuandle (h : IsIdempotentQuandle k S) :
    Quandle (idempotents k S) where
  act u v := ⟨v.1 * u.1, h.mul_mem v.2 u.2⟩
  self_distrib {x y z} := Subtype.ext (h.right_distrib z.2 y.2 x.2)
  invAct u v := ((h.bijOn_mul_right u.2).equiv (· * u.1)).symm v
  left_inv u v := ((h.bijOn_mul_right u.2).equiv (· * u.1)).symm_apply_apply v
  right_inv u v := ((h.bijOn_mul_right u.2).equiv (· * u.1)).apply_symm_apply v
  fix {x} := Subtype.ext x.2.2.eq

/-- The underlying ring element of `u ◃ v` in `h.toQuandle` is `v.1 * u.1`. -/
theorem IsIdempotentQuandle.toQuandle_act_val (h : IsIdempotentQuandle k S)
    (u v : idempotents k S) :
    (@Shelf.act (idempotents k S) h.toQuandle.toShelf u v).1 = v.1 * u.1 := by rfl

/-- `IsIdempotentQuandle k S` holds iff `idempotents k S` carries a `Quandle` structure whose
shelf action is given by ring multiplication `(u ◃ v).1 = v.1 * u.1`. -/
theorem isIdempotentQuandle_iff_exists_quandle :
    IsIdempotentQuandle k S ↔
      ∃ q : Quandle (idempotents k S),
        ∀ u v : idempotents k S, (@Shelf.act (idempotents k S) q.toShelf u v).1 = v.1 * u.1 := by
  refine ⟨fun h ↦ ⟨h.toQuandle, fun _ _ ↦ rfl⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  let _ : Quandle (idempotents k S) := q
  refine ⟨fun v hv ↦ ⟨?_, ?_, ?_⟩, fun u hu v hv w hw ↦ ?_⟩
  · intro u hu
    change u * v ∈ idempotents k S
    rw [← hq ⟨v, hv⟩ ⟨u, hu⟩]
    exact ((⟨v, hv⟩ : idempotents k S) ◃ ⟨u, hu⟩).2
  · intro u₁ hu₁ u₂ hu₂ (heq : u₁ * v = u₂ * v)
    have hact : (⟨v, hv⟩ : idempotents k S) ◃ ⟨u₁, hu₁⟩ = ⟨v, hv⟩ ◃ ⟨u₂, hu₂⟩ :=
      Subtype.ext (by rw [hq, hq, heq])
    exact congrArg Subtype.val ((Rack.left_cancel (⟨v, hv⟩ : idempotents k S)).mp hact)
  · intro w hw
    refine ⟨((⟨v, hv⟩ : idempotents k S) ◃⁻¹ ⟨w, hw⟩).1,
      ((⟨v, hv⟩ : idempotents k S) ◃⁻¹ ⟨w, hw⟩).2, ?_⟩
    change ((⟨v, hv⟩ : idempotents k S) ◃⁻¹ ⟨w, hw⟩).1 * v = w
    rw [← hq ⟨v, hv⟩ (⟨v, hv⟩ ◃⁻¹ ⟨w, hw⟩), Rack.act_invAct_eq]
  · simpa only [hq] using congrArg Subtype.val
      (Shelf.self_distrib (x := (⟨w, hw⟩ : idempotents k S)) (y := ⟨v, hv⟩) (z := ⟨u, hu⟩))

end IdempotentQuandle

section IdempotentQuandleFunctoriality
variable {k S₁ S₂ : Type*} [CommSemiring k] [Shelf S₁] [Shelf S₂]

private lemma isIdempotentQuandle_of_equiv (e : S₁ ≃◃ S₂) (h : IsIdempotentQuandle k S₁) :
    IsIdempotentQuandle k S₂ := by
  let φ := mapEquiv k e
  have hmem : ∀ u : QuandleRing k S₁, φ u ∈ idempotents k S₂ ↔ u ∈ idempotents k S₁ :=
    fun _ ↦ mapEquiv_mem_idempotents_iff e
  have hsymm : ∀ v : QuandleRing k S₂, φ.symm v ∈ idempotents k S₁ ↔ v ∈ idempotents k S₂ :=
    fun v ↦ by simpa only [φ, mapEquiv_symm] using mapEquiv_mem_idempotents_iff e.symm
  refine ⟨fun v hv ↦ ⟨?_, ?_, ?_⟩, fun u hu v hv w hw ↦ ?_⟩
  · intro u hu
    change u * v ∈ idempotents k S₂
    simpa only [map_mul, NonUnitalAlgEquiv.apply_symm_apply] using
      (hmem _).mpr (h.mul_mem ((hsymm u).mpr hu) ((hsymm v).mpr hv))
  · intro u₁ hu₁ u₂ hu₂ (heq : u₁ * v = u₂ * v)
    have hmul : φ.symm u₁ * φ.symm v = φ.symm u₂ * φ.symm v := by rw [← map_mul, ← map_mul, heq]
    exact EquivLike.injective φ.symm <|
      (h.bijOn_mul_right ((hsymm v).mpr hv)).injOn
        ((hsymm u₁).mpr hu₁) ((hsymm u₂).mpr hu₂) hmul
  · intro w hw
    obtain ⟨u₁, hu₁, hu₁v : u₁ * φ.symm v = φ.symm w⟩ :=
      (h.bijOn_mul_right ((hsymm v).mpr hv)).surjOn ((hsymm w).mpr hw)
    refine ⟨φ u₁, (hmem u₁).mpr hu₁, ?_⟩
    change φ u₁ * v = w
    calc φ u₁ * v = φ (u₁ * φ.symm v) := by rw [map_mul, NonUnitalAlgEquiv.apply_symm_apply]
      _ = w := by rw [hu₁v, NonUnitalAlgEquiv.apply_symm_apply]
  · apply EquivLike.injective φ.symm
    simp only [map_mul]
    exact h.right_distrib ((hsymm u).mpr hu) ((hsymm v).mpr hv) ((hsymm w).mpr hw)

/-- `IsIdempotentQuandle k` is invariant under shelf equivalence. -/
theorem isIdempotentQuandle_congr (e : S₁ ≃◃ S₂) :
    IsIdempotentQuandle k S₁ ↔ IsIdempotentQuandle k S₂ :=
  ⟨isIdempotentQuandle_of_equiv e, isIdempotentQuandle_of_equiv e.symm⟩

/-- If `S₁` is a medial shelf and `IsIdempotentQuandle k S₁` holds, then the induced quandle
`h.toQuandle` on `idempotents k S₁` is medial. -/
theorem medial_toQuandle_of_medial [Shelf.Medial S₁] (h : IsIdempotentQuandle k S₁) :
    @Shelf.Medial (idempotents k S₁) h.toQuandle.toShelf := by
  let _ : Quandle (idempotents k S₁) := h.toQuandle
  exact ⟨fun x y z w ↦ Subtype.ext
    (mul_medial_of_medial Shelf.Medial.medial w.1 z.1 y.1 x.1)⟩

end IdempotentQuandleFunctoriality

/-! ### Trivial Shelves over Integral Domains -/

section TrivialShelf
variable {k S : Type*} [CommRing k] [IsDomain k] [Shelf S]

/-- Over an integral domain `k`, an element of the shelf ring of a trivial shelf is a nonzero
idempotent iff its augmentation equals `1`. -/
theorem mem_idempotents_iff_augmentation_eq_one_of_isTrivial (hS : Shelf.IsTrivial S)
    {u : QuandleRing k S} :
    u ∈ idempotents k S ↔ augmentation k S u = 1 := by
  refine ⟨fun ⟨hu0, hu⟩ ↦ ?_, fun h1 ↦ ⟨fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at h1), ?_⟩⟩
  · rcases augmentation_eq_zero_or_one_of_isIdempotentElem hu with h0 | h1
    · exfalso
      have huu : u = u * u := hu.eq.symm
      rw [mul_eq_augmentation_smul hS, h0, zero_smul] at huu
      exact hu0 huu
    · exact h1
  · change u * u = u
    rw [mul_eq_augmentation_smul hS, h1, one_smul]

/-- Explicit finset-sum description of `idempotents k S` for a trivial shelf `S` over an integral
domain `k`: the nonzero idempotents are precisely the linear combinations whose coefficients sum
to `1`. -/
theorem idempotents_eq_finset_sum_of_isTrivial (hS : Shelf.IsTrivial S) :
    idempotents k S =
      {u : QuandleRing k S | ∃ (F : Finset S) (α : S → k),
        (∑ x ∈ F, α x = 1) ∧ u = ∑ x ∈ F, α x • of k x} := by
  ext u
  rw [mem_idempotents_iff_augmentation_eq_one_of_isTrivial hS, Set.mem_ofPred_eq]
  refine ⟨fun h1 ↦ ⟨support u, coeff u, by rw [← augmentation_eq_sum_support, h1],
    (sum_support_smul_of u).symm⟩, fun ⟨F, α, hsum, hu⟩ ↦ ?_⟩
  rw [hu, map_sum]
  simpa only [map_smul, augmentation_of, smul_eq_mul, mul_one] using hsum

/-- Over an integral domain `k`, multiplication in the shelf ring of a trivial shelf is closed on
`idempotents k S`. -/
theorem mul_mem_idempotents_of_isTrivial (hS : Shelf.IsTrivial S)
    {u v : QuandleRing k S} (hu : u ∈ idempotents k S) (hv : v ∈ idempotents k S) :
    u * v ∈ idempotents k S := by
  rw [mul_eq_augmentation_smul hS,
    (mem_idempotents_iff_augmentation_eq_one_of_isTrivial hS).mp hv, one_smul]
  exact hu

/-- Over an integral domain `k`, the nonzero idempotents of the shelf ring of a trivial shelf form
an idempotent quandle. -/
theorem isIdempotentQuandle_of_isTrivial (hS : Shelf.IsTrivial S) :
    IsIdempotentQuandle k S := by
  have hmul_eq : ∀ u : QuandleRing k S, ∀ v ∈ idempotents k S, u * v = u := fun u v hv ↦ by
    rw [mul_eq_augmentation_smul hS,
      (mem_idempotents_iff_augmentation_eq_one_of_isTrivial hS).mp hv, one_smul]
  exact ⟨fun v hv ↦ (Set.bijOn_id (idempotents k S)).congr fun u _ ↦ (hmul_eq u v hv).symm,
    fun u _ v hv w hw ↦ by rw [hmul_eq u v hv, hmul_eq u w hw, hmul_eq v w hw, hmul_eq u v hv]⟩

/-- Over an integral domain `k`, the induced idempotent quandle of a trivial shelf is itself a
trivial quandle. -/
theorem isTrivial_toQuandle_of_isTrivial (hS : Shelf.IsTrivial S) :
    @Shelf.IsTrivial (idempotents k S)
      (isIdempotentQuandle_of_isTrivial (k := k) hS).toQuandle.toShelf := fun u v ↦
  Subtype.ext <| by
    change v.1 * u.1 = v.1
    rw [mul_eq_augmentation_smul hS,
      (mem_idempotents_iff_augmentation_eq_one_of_isTrivial hS).mp u.2, one_smul]

end TrivialShelf

/-! ### Commutative Quandles over `ZMod 2` -/

section CommutativeZModTwo
variable {X : Type*} [Quandle X]

private lemma zmod_two_mul_self (r : ZMod 2) : r * r = r := by fin_cases r <;> rfl

private lemma zmod_two_add_self (r : ZMod 2) : r + r = 0 := by fin_cases r <;> rfl

private lemma zmod_two_eq_one_of_ne_zero {r : ZMod 2} (hr : r ≠ 0) : r = 1 := by
  fin_cases r <;> trivial

/-- Every element of `QuandleRing (ZMod 2) X` is idempotent whenever `X` is a commutative quandle.
-/
theorem isIdempotentElem_of_isCommutative_zmod_two (hX : Shelf.IsCommutative X)
    (u : QuandleRing (ZMod 2) X) : IsIdempotentElem u := by
  induction u using induction_on with
  | zero => exact IsIdempotentElem.zero
  | single x r =>
    change single x r * single x r = single x r
    rw [single_mul_single, Quandle.fix, zmod_two_mul_self]
  | add u v ihu ihv =>
    change (u + v) * (u + v) = u + v
    have hcancel : u * v + u * v = 0 := ext fun x ↦ by rw [coeff_add, coeff_zero, zmod_two_add_self]
    calc (u + v) * (u + v)
        = (u * u + u * v) + (v * u + v * v) := by rw [add_mul, mul_add, mul_add]
      _ = (u + u * v) + (u * v + v) := by rw [ihu.eq, ihv.eq, mul_comm_of_isCommutative hX v u]
      _ = (u + v) + (u * v + u * v) := by abel
      _ = u + v := by rw [hcancel, add_zero]

/-- For a commutative quandle `X`, `u ∈ idempotents (ZMod 2) X` iff `u ≠ 0`. -/
theorem mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two (hX : Shelf.IsCommutative X)
    (u : QuandleRing (ZMod 2) X) : u ∈ idempotents (ZMod 2) X ↔ u ≠ 0 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isIdempotentElem_of_isCommutative_zmod_two hX u⟩⟩

/-- For a commutative quandle `X`, the nonzero idempotents of `QuandleRing (ZMod 2) X` are
precisely the sums `∑ x ∈ F, of (ZMod 2) x` over nonempty finite subsets `F : Finset X`. -/
theorem mem_idempotents_iff_exists_nonempty_finset_of_isCommutative_zmod_two
    (hX : Shelf.IsCommutative X) (u : QuandleRing (ZMod 2) X) :
    u ∈ idempotents (ZMod 2) X ↔ ∃ F : Finset X, F.Nonempty ∧ u = ∑ x ∈ F, of (ZMod 2) x := by
  rw [mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two hX]
  refine ⟨fun hu0 ↦ ⟨support u, Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ hu0 ?_, ?_⟩, ?_⟩
  · rw [← sum_support_single u, hempty, Finset.sum_empty]
  · conv_lhs => rw [← sum_support_smul_of u]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [zmod_two_eq_one_of_ne_zero (mem_support_iff.mp hx), one_smul]
  · rintro ⟨F, ⟨x₀, hx₀⟩, rfl⟩ h0
    have hc := congrArg (fun v ↦ coeff v x₀) h0
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single x₀ (fun _ _ hne ↦ coeff_of_of_ne hne)
      (fun hnot ↦ (hnot hx₀).elim), coeff_of_self] at hc
    exact one_ne_zero hc

/-- For a finite commutative quandle `X`, the `Nat.card` of `idempotents (ZMod 2) X` equals
`2 ^ Fintype.card X - 1`. -/
theorem card_idempotents_zmod_two_of_isCommutative [Fintype X] (hX : Shelf.IsCommutative X) :
    Nat.card (idempotents (ZMod 2) X) = 2 ^ Fintype.card X - 1 := by
  classical
  let eFun : QuandleRing (ZMod 2) X ≃ (X → ZMod 2) :=
    (basis (ZMod 2) X).repr.toEquiv.trans Finsupp.equivFunOnFinite
  let _ : Fintype (QuandleRing (ZMod 2) X) := Fintype.ofEquiv (X → ZMod 2) eFun.symm
  have hcardAll : Fintype.card (QuandleRing (ZMod 2) X) = 2 ^ Fintype.card X := by
    rw [Fintype.card_congr eFun, Fintype.card_fun, ZMod.card]
  have heq : idempotents (ZMod 2) X ≃ {u : QuandleRing (ZMod 2) X // u ≠ 0} :=
    Equiv.subtypeEquivRight (mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two hX)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, hcardAll]

/-- `Fintype.card` version of `QuandleRing.card_idempotents_zmod_two_of_isCommutative`. -/
theorem fintypeCard_idempotents_zmod_two_of_isCommutative [Fintype X]
    [Fintype (idempotents (ZMod 2) X)] (hX : Shelf.IsCommutative X) :
    Fintype.card (idempotents (ZMod 2) X) = 2 ^ Fintype.card X - 1 := by
  rw [← Nat.card_eq_fintype_card, card_idempotents_zmod_two_of_isCommutative hX]

end CommutativeZModTwo

/-! ### Covering Morphisms and Covering-Induced Idempotent Quandles -/

section Covering
variable {k X Y : Type*} [CommSemiring k] [Shelf X] [Shelf Y]

private lemma coeff_map_eq_sum_filter [DecidableEq Y] (p : X →◃ Y) (z : QuandleRing k X) (y : Y) :
    coeff (map k p z) y = ∑ x ∈ (support z).filter (fun x ↦ p x = y), coeff z x := by
  conv_lhs => rw [← sum_support_single z, map_sum, coeff_sum]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_single, coeff_single_apply]

private lemma single_mul_eq_sum_image_of_isCovering [DecidableEq Y] {p : X →◃ Y}
    (hp : p.IsCovering) {s : Y → X} (hs : Function.RightInverse s p)
    (a : X) (r : k) (z : QuandleRing k X) :
    single a r * z =
      ∑ y ∈ (support z).image p, single (s y ◃ a) (r * coeff (map k p z) y) := by
  conv_lhs => rw [← sum_support_single z, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := (support z).image p)
    (fun x hx ↦ Finset.mem_image_of_mem p hx)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [coeff_map_eq_sum_filter, Finset.mul_sum]
  have hterm :
      ∑ x ∈ (support z).filter (fun x ↦ p x = y), single a r * single x (coeff z x) =
        ∑ x ∈ (support z).filter (fun x ↦ p x = y), single (s y ◃ a) (r * coeff z x) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [single_mul_single, hp.act_eq_of_map_eq ((Finset.mem_filter.mp hx).2.trans (hs y).symm) a]
  rw [hterm]
  clear hterm
  induction ((support z).filter (fun x ↦ p x = y)) using Finset.cons_induction with
  | empty => simp
  | cons x t _ ih => rw [Finset.sum_cons, Finset.sum_cons, single_add, ih]

/-- If `p : X →◃ Y` is a shelf covering and `map k p z = 0`, then `z` is a right annihilator in
`QuandleRing k X`: `u * z = 0` for every `u`. -/
theorem mul_eq_zero_of_map_eq_zero_of_isCovering {p : X →◃ Y} (hp : p.IsCovering)
    {z : QuandleRing k X} (hz : map k p z = 0) (u : QuandleRing k X) : u * z = 0 := by
  classical
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  induction u using induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, ih₁, ih₂, add_zero]
  | single a r => rw [single_mul_eq_sum_image_of_isCovering hp hs a r z, hz]; simp

/-- If `p : X →◃ Y` is a shelf covering and `map k p v = of k (p x₀)`, then right multiplication by
`v` on `QuandleRing k X` coincides with right multiplication by `of k x₀`. -/
theorem mul_eq_mul_of_of_map_eq_of_isCovering {p : X →◃ Y} (hp : p.IsCovering)
    {v : QuandleRing k X} {x₀ : X} (hv : map k p v = of k (p x₀)) (u : QuandleRing k X) :
    u * v = u * of k x₀ := by
  classical
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  induction u using induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, add_mul, ih₁, ih₂]
  | single a r =>
    rw [single_mul_eq_sum_image_of_isCovering hp hs a r v, of_def, single_mul_single, mul_one]
    by_cases hmem : p x₀ ∈ (support v).image p
    · rw [Finset.sum_eq_single (p x₀)]
      · rw [hv, coeff_of_self, mul_one, hp.act_eq_of_map_eq (hs (p x₀)) a]
      · intro y _ hne; rw [hv, coeff_of_of_ne (Ne.symm hne), mul_zero, single_zero]
      · exact fun hnot ↦ (hnot hmem).elim
    · have hfilt : (support v).filter (fun x ↦ p x = p x₀) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx hpx ↦ hmem (Finset.mem_image.mpr ⟨x, hx, hpx⟩)
      have h10 : (1 : k) = 0 := by
        have hc := coeff_map_eq_sum_filter p v (p x₀)
        rwa [hv, coeff_of_self, hfilt, Finset.sum_empty] at hc
      have hr0 : r = 0 := by rw [← mul_one r, h10, mul_zero]
      subst hr0; simp

end Covering

section CoveringRack
variable {k X Y : Type*} [CommSemiring k] [Rack X] [Rack Y]

/-- If `p : X →◃ Y` is a rack covering and `map k p v = of k (p x₀)`, then right multiplication by
`v` on `QuandleRing k X` coincides with the algebra automorphism induced by `Rack.innerAut x₀`. -/
theorem mul_eq_map_innerAut_of_map_eq_of_isCovering {p : X →◃ Y} (hp : p.IsCovering)
    {v : QuandleRing k X} {x₀ : X} (hv : map k p v = of k (p x₀)) (u : QuandleRing k X) :
    u * v = map k (Rack.innerAut x₀).toShelfHom u := by
  rw [mul_eq_mul_of_of_map_eq_of_isCovering hp hv u, map_innerAut_eq_mul_of]

/-- Covering-induced idempotent quandle theorem: if `p : X →◃ Y` is any rack covering (without
requiring `X` to be involutory) and `QuandleRing k Y` has only trivial idempotents, then
`idempotents k X` forms a quandle under ring multiplication (`IsIdempotentQuandle k X`). -/
theorem isIdempotentQuandle_of_isCovering_of_hasOnlyTrivialIdempotents {p : X →◃ Y}
    (hp : p.IsCovering) (hY : HasOnlyTrivialIdempotents k Y) :
    IsIdempotentQuandle k X := by
  have hinner : ∀ v ∈ idempotents k X, ∃ x₀ : X,
      ∀ u : QuandleRing k X, u * v = mapEquiv k (Rack.innerAut x₀) u := fun v hv ↦ by
    have hmap_ne : map k p v ≠ 0 := fun h0 ↦
      hv.1 (hv.2.eq.symm.trans (mul_eq_zero_of_map_eq_zero_of_isCovering hp h0 v))
    obtain ⟨y, hy⟩ := hY _ ⟨hmap_ne, isIdempotentElem_map p hv.2⟩
    obtain ⟨x₀, rfl⟩ := hp.surjective y
    exact ⟨x₀, fun u ↦ by
      simpa only [← toNonUnitalAlgHom_mapEquiv, NonUnitalAlgEquiv.toNonUnitalAlgHom_apply] using
        mul_eq_map_innerAut_of_map_eq_of_isCovering hp hy u⟩
  refine ⟨fun v hv ↦ ?_, fun u _ v _ w hw ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hinner v hv
    let φ := mapEquiv k (Rack.innerAut x₀)
    refine ⟨fun u hu ↦ ?_, fun u₁ _ u₂ _ (heq : u₁ * v = u₂ * v) ↦ ?_, fun w hw ↦ ?_⟩
    · change u * v ∈ idempotents k X
      rw [hx₀ u]; exact (mapEquiv_mem_idempotents_iff (Rack.innerAut x₀)).mpr hu
    · rw [hx₀ u₁, hx₀ u₂] at heq; exact EquivLike.injective φ heq
    · refine ⟨φ.symm w, by
        simpa only [φ, mapEquiv_symm] using
          (mapEquiv_mem_idempotents_iff (Rack.innerAut x₀).symm).mpr hw, ?_⟩
      change φ.symm w * v = w
      rw [hx₀ (φ.symm w)]; exact NonUnitalAlgEquiv.apply_symm_apply φ w
  · obtain ⟨x₀, hx₀⟩ := hinner w hw
    rw [hx₀ (u * v), hx₀ u, hx₀ v, map_mul]

/-- Any rack whose rack ring has only trivial idempotents satisfies `IsIdempotentQuandle k X`. -/
theorem isIdempotentQuandle_of_hasOnlyTrivialIdempotents (hX : HasOnlyTrivialIdempotents k X) :
    IsIdempotentQuandle k X :=
  isIdempotentQuandle_of_isCovering_of_hasOnlyTrivialIdempotents (ShelfHom.isCovering_id X) hX

end CoveringRack

/-! ### Mediality and Augmentation Properties -/

section MedialProperties
variable {k X : Type*} [CommSemiring k] [Shelf X] [Shelf.Medial X]

/-- In the shelf ring of a medial shelf, right multiplication by any idempotent is distributive:
`(u * v) * w = (u * w) * (v * w)`. -/
theorem mul_right_distrib_of_medial_of_isIdempotentElem {w : QuandleRing k X}
    (hw : IsIdempotentElem w) (u v : QuandleRing k X) :
    (u * v) * w = (u * w) * (v * w) := by
  calc (u * v) * w = (u * v) * (w * w) := by rw [hw.eq]
    _ = (u * w) * (v * w) := mul_medial_of_medial Shelf.Medial.medial u v w w

/-- In the shelf ring of a medial shelf, left multiplication by any idempotent is distributive:
`w * (u * v) = (w * u) * (w * v)`. -/
theorem mul_left_distrib_of_medial_of_isIdempotentElem {w : QuandleRing k X}
    (hw : IsIdempotentElem w) (u v : QuandleRing k X) :
    w * (u * v) = (w * u) * (w * v) := by
  calc w * (u * v) = (w * w) * (u * v) := by rw [hw.eq]
    _ = (w * u) * (w * v) := mul_medial_of_medial Shelf.Medial.medial w w u v

/-- In the shelf ring of a medial shelf, the product of two idempotents is idempotent. -/
theorem isIdempotentElem_mul_of_medial {u v : QuandleRing k X}
    (hu : IsIdempotentElem u) (hv : IsIdempotentElem v) : IsIdempotentElem (u * v) := by
  change (u * v) * (u * v) = u * v
  rw [mul_medial_of_medial Shelf.Medial.medial u v u v, hu.eq, hv.eq]

/-- Over a nontrivial commutative semiring, the product of two augmentation-one nonzero idempotents
in the shelf ring of a medial shelf is again a nonzero idempotent. -/
theorem mul_mem_idempotents_of_medial_of_augmentation_eq_one [Nontrivial k]
    {u v : QuandleRing k X} (hu : u ∈ idempotents k X) (hv : v ∈ idempotents k X)
    (hεu : augmentation k X u = 1) (hεv : augmentation k X v = 1) :
    u * v ∈ idempotents k X := by
  refine ⟨fun h0 ↦ ?_, isIdempotentElem_mul_of_medial hu.2 hv.2⟩
  have hε := congrArg (augmentation k X) h0
  rw [map_mul, hεu, hεv, mul_one, map_zero] at hε
  exact one_ne_zero hε

end MedialProperties

section AugmentationNecessity
variable {k X : Type*} [CommRing k] [IsDomain k] [Quandle X]

/-- Over an integral domain `k`, if `idempotents k X` forms a quandle under ring multiplication,
then every nonzero idempotent has augmentation `1`. -/
theorem augmentation_eq_one_of_isIdempotentQuandle (h : IsIdempotentQuandle k X)
    {u : QuandleRing k X} (hu : u ∈ idempotents k X) :
    augmentation k X u = 1 := by
  rcases augmentation_eq_zero_or_one_of_mem_idempotents hu with h0 | h1
  · exfalso
    have hsupp : (support u).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦
      hu.1 (by rw [← sum_support_single u, hempty, Finset.sum_empty])
    obtain ⟨x₀, _⟩ := hsupp
    obtain ⟨v, _, hvu⟩ := (h.bijOn_mul_right hu).surjOn (of_mem_idempotents (k := k) x₀)
    have hε := congrArg (augmentation k X) hvu
    rw [map_mul, h0, mul_zero, augmentation_of] at hε
    exact zero_ne_one hε
  · exact h1

end AugmentationNecessity

section MedialZeroProductCounterexample

private lemma d3_act (a b c : ZMod 3) (h : 2 * a - b = c) :
    (Quandle.Dihedral.ofZMod a : Quandle.Dihedral 3) ◃ Quandle.Dihedral.ofZMod b =
      Quandle.Dihedral.ofZMod c :=
  Quandle.Dihedral.ext h

private lemma d3_ne {a b : ZMod 3} (h : a ≠ b) :
    (Quandle.Dihedral.ofZMod a : Quandle.Dihedral 3) ≠ Quandle.Dihedral.ofZMod b :=
  fun hab ↦ h (congrArg Quandle.Dihedral.toZMod hab)

/-- Counterexample showing that `idempotents k X` need not be closed under multiplication even when
`X` is a medial quandle: in `QuandleRing (ZMod 2) (Quandle.Dihedral 3)`, both `e_0 + e_1` and
`e_0 + e_1 + e_2` are nonzero idempotents whose product vanishes. -/
theorem exists_medial_idempotents_mul_eq_zero :
    ∃ u v : QuandleRing (ZMod 2) (Quandle.Dihedral 3),
      u ∈ idempotents (ZMod 2) (Quandle.Dihedral 3) ∧
      v ∈ idempotents (ZMod 2) (Quandle.Dihedral 3) ∧
      u * v = 0 ∧
      u * v ∉ idempotents (ZMod 2) (Quandle.Dihedral 3) := by
  let e0 : QuandleRing (ZMod 2) (Quandle.Dihedral 3) := of (ZMod 2) (Quandle.Dihedral.ofZMod 0)
  let e1 : QuandleRing (ZMod 2) (Quandle.Dihedral 3) := of (ZMod 2) (Quandle.Dihedral.ofZMod 1)
  let e2 : QuandleRing (ZMod 2) (Quandle.Dihedral 3) := of (ZMod 2) (Quandle.Dihedral.ofZMod 2)
  let u := e0 + e1
  let v := e0 + e1 + e2
  have hu0 : u ≠ 0 := by
    intro h
    have hc := congrArg (fun w ↦ coeff w (Quandle.Dihedral.ofZMod 0)) h
    simp [u, e0, e1, coeff_of_of_ne (d3_ne (by decide : (1 : ZMod 3) ≠ 0))] at hc
  have hv0 : v ≠ 0 := by
    intro h
    have hc := congrArg (fun w ↦ coeff w (Quandle.Dihedral.ofZMod 0)) h
    simp [v, e0, e1, e2, coeff_of_of_ne (d3_ne (by decide : (1 : ZMod 3) ≠ 0)),
      coeff_of_of_ne (d3_ne (by decide : (2 : ZMod 3) ≠ 0))] at hc
  have huv : u * v = 0 := by
    have he0v : e0 * v = e0 + e1 + e2 := by
      simp only [v, e0, e1, e2, mul_add, of_mul_of,
        d3_act 0 0 0 (by decide), d3_act 1 0 2 (by decide), d3_act 2 0 1 (by decide)]
      abel
    have he1v : e1 * v = e0 + e1 + e2 := by
      simp only [v, e0, e1, e2, mul_add, of_mul_of,
        d3_act 0 1 2 (by decide), d3_act 1 1 1 (by decide), d3_act 2 1 0 (by decide)]
      abel
    calc u * v = (e0 + e1 + e2) + (e0 + e1 + e2) := by rw [add_mul, he0v, he1v]
      _ = 0 := ext fun _ ↦ by rw [coeff_add, coeff_zero, zmod_two_add_self]
  exact ⟨u, v,
    (mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two
      Quandle.isCommutative_dihedral_three u).mpr hu0,
    (mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two
      Quandle.isCommutative_dihedral_three v).mpr hv0,
    huv, huv ▸ zero_not_mem_idempotents⟩

end MedialZeroProductCounterexample

/-! ### Canonical Open Conjectures on Integral Quandle Ring Idempotents -/

section OpenConjectures

/-- Open conjecture: every nonzero idempotent in the integral quandle ring
`PaperLib.QuandleRing ℤ X` of any quandle `X` has augmentation `1`. -/
def AugmentationOneConjecture.{u} : Prop :=
  ∀ (X : Type u) [Quandle X] (u : QuandleRing ℤ X),
    u ∈ idempotents ℤ X → augmentation ℤ X u = 1

/-- Definitional unfolding of `PaperLib.QuandleRing.AugmentationOneConjecture`. -/
theorem augmentationOneConjecture_def.{u} :
    AugmentationOneConjecture.{u} =
      (∀ (X : Type u) [Quandle X] (u : QuandleRing ℤ X),
        u ∈ idempotents ℤ X → augmentation ℤ X u = 1) := by rfl

/-- Unconditional verification of the augmentation-one property for every trivial shelf over `ℤ`. -/
theorem augmentation_eq_one_int_of_isTrivial {X : Type*} [Shelf X] (hX : Shelf.IsTrivial X)
    {u : QuandleRing ℤ X} (hu : u ∈ idempotents ℤ X) :
    augmentation ℤ X u = 1 :=
  (mem_idempotents_iff_augmentation_eq_one_of_isTrivial hX).mp hu

/-- Unconditional verification of the augmentation-one property whenever `IsIdempotentQuandle ℤ X`
holds. -/
theorem augmentation_eq_one_int_of_isIdempotentQuandle {X : Type*} [Quandle X]
    (hX : IsIdempotentQuandle ℤ X) {u : QuandleRing ℤ X} (hu : u ∈ idempotents ℤ X) :
    augmentation ℤ X u = 1 :=
  augmentation_eq_one_of_isIdempotentQuandle hX hu

/-- Conditional consequence of `AugmentationOneConjecture`: for every medial quandle `X`,
`idempotents ℤ X` is closed under multiplication in `PaperLib.QuandleRing ℤ X`. -/
theorem mul_mem_idempotents_of_medial_of_augmentationOneConjecture.{u}
    (hConj : AugmentationOneConjecture.{u}) (X : Type u) [Quandle X] [Shelf.Medial X]
    {u v : QuandleRing ℤ X} (hu : u ∈ idempotents ℤ X) (hv : v ∈ idempotents ℤ X) :
    u * v ∈ idempotents ℤ X :=
  mul_mem_idempotents_of_medial_of_augmentation_eq_one hu hv (hConj X u hu) (hConj X v hv)

/-- Sharpness witness showing that `AugmentationOneConjecture` fails if `ℤ` is replaced by
`ZMod 2`: in `PaperLib.QuandleRing (ZMod 2) (Quandle.Dihedral 3)`, the nonzero idempotent
`e_0 + e_1` has augmentation `0`. -/
theorem exists_idempotent_augmentation_zero_zmod_two :
    ∃ u ∈ idempotents (ZMod 2) (Quandle.Dihedral 3),
      augmentation (ZMod 2) (Quandle.Dihedral 3) u = 0 := by
  let u : QuandleRing (ZMod 2) (Quandle.Dihedral 3) :=
    of (ZMod 2) (Quandle.Dihedral.ofZMod 0) + of (ZMod 2) (Quandle.Dihedral.ofZMod 1)
  have hu0 : u ≠ 0 := by
    intro h
    have hc := congrArg (fun w ↦ coeff w (Quandle.Dihedral.ofZMod 0)) h
    simp [u, coeff_of_of_ne (d3_ne (by decide : (1 : ZMod 3) ≠ 0))] at hc
  refine ⟨u, (mem_idempotents_iff_ne_zero_of_isCommutative_zmod_two
    Quandle.isCommutative_dihedral_three u).mpr hu0, ?_⟩
  simp only [u, map_add, augmentation_of]; decide

/-- Open conjecture: the integral quandle ring `PaperLib.QuandleRing ℤ X` of every finite Latin
quandle `X` has only trivial idempotents. -/
def FiniteLatinTrivialIdempotentsConjecture.{u} : Prop :=
  ∀ (X : Type u) [Finite X] [Quandle X],
    Shelf.IsLatin X → HasOnlyTrivialIdempotents ℤ X

/-- Definitional unfolding of `PaperLib.QuandleRing.FiniteLatinTrivialIdempotentsConjecture`. -/
theorem finiteLatinTrivialIdempotentsConjecture_def.{u} :
    FiniteLatinTrivialIdempotentsConjecture.{u} =
      (∀ (X : Type u) [Finite X] [Quandle X],
        Shelf.IsLatin X → HasOnlyTrivialIdempotents ℤ X) := by rfl

/-- Conditional consequence of `FiniteLatinTrivialIdempotentsConjecture`: for every finite Latin
quandle `X`, `idempotents ℤ X` forms a quandle under ring multiplication and every nonzero
idempotent has augmentation `1`. -/
theorem isIdempotentQuandle_and_augmentation_of_finiteLatinConjecture.{u}
    (hConj : FiniteLatinTrivialIdempotentsConjecture.{u}) (X : Type u) [Finite X] [Quandle X]
    (hLat : Shelf.IsLatin X) :
    IsIdempotentQuandle ℤ X ∧ ∀ u ∈ idempotents ℤ X, augmentation ℤ X u = 1 := by
  have hIQ : IsIdempotentQuandle ℤ X :=
    isIdempotentQuandle_of_hasOnlyTrivialIdempotents (hConj X hLat)
  exact ⟨hIQ, fun _ hu ↦ augmentation_eq_one_of_isIdempotentQuandle hIQ hu⟩

/-- Sharpness witness showing that `FiniteLatinTrivialIdempotentsConjecture` fails if `ℤ` is
replaced by `ZMod 2`: `Quandle.Dihedral 3` is a finite Latin quandle whose `ZMod 2`-quandle ring
admits nontrivial idempotents. -/
theorem not_hasOnlyTrivialIdempotents_zmod_two_dihedral_three :
    Finite (Quandle.Dihedral 3) ∧
    Shelf.IsLatin (Quandle.Dihedral 3) ∧
    ¬ HasOnlyTrivialIdempotents (ZMod 2) (Quandle.Dihedral 3) := by
  refine ⟨inferInstance, Quandle.isLatin_dihedral_three, fun htriv ↦ ?_⟩
  obtain ⟨u, hu, hε0⟩ := exists_idempotent_augmentation_zero_zmod_two
  obtain ⟨x, rfl⟩ := htriv u hu
  rw [augmentation_of] at hε0
  exact one_ne_zero hε0

end OpenConjectures

/-! ### Nontrivial Witnesses -/

section Witnesses

private lemma int_dihedral_three_system {α β γ : ℤ}
    (hα : α = α * α + 2 * β * γ) (hβ : β = β * β + 2 * γ * α) (hγ : γ = γ * γ + 2 * α * β)
    (hnot0 : ¬ (α = 0 ∧ β = 0 ∧ γ = 0)) :
    (α = 1 ∧ β = 0 ∧ γ = 0) ∨ (α = 0 ∧ β = 1 ∧ γ = 0) ∨ (α = 0 ∧ β = 0 ∧ γ = 1) := by
  have hpair : ∀ a b : ℤ, b = b * b + 2 * a * a → a = 0 ∧ (b = 0 ∨ b = 1) := fun a b hab ↦ by
    have hle : b * (1 - b) ≤ 0 := by nlinarith
    have ha0 : a = 0 := by nlinarith
    rcases mul_eq_zero.mp (show b * (1 - b) = 0 by nlinarith) with hb0 | hb1
    · exact ⟨ha0, Or.inl hb0⟩
    · exact ⟨ha0, Or.inr (by linarith)⟩
  by_cases hab : α = β
  · obtain ⟨ha0, hc0 | hc1⟩ := hpair α γ (by rw [← hab] at hγ; exact hγ)
    · exact absurd ⟨ha0, hab.symm.trans ha0, hc0⟩ hnot0
    · exact Or.inr (Or.inr ⟨ha0, hab.symm.trans ha0, hc1⟩)
  · by_cases hbc : β = γ
    · obtain ⟨hb0, ha0 | ha1⟩ := hpair β α (by rw [← hbc] at hα; exact hα)
      · exact absurd ⟨ha0, hb0, hbc.symm.trans hb0⟩ hnot0
      · exact Or.inl ⟨ha1, hb0, hbc.symm.trans hb0⟩
    · by_cases hac : α = γ
      · obtain ⟨ha0, hb0 | hb1⟩ := hpair α β (by rw [← hac] at hβ; exact hβ)
        · exact absurd ⟨ha0, hb0, hac.symm.trans ha0⟩ hnot0
        · exact Or.inr (Or.inl ⟨ha0, hb1, hac.symm.trans ha0⟩)
      · exfalso
        have h1 : α + β - 2 * γ = 1 := by
          rcases mul_eq_zero.mp (show (α - β) * (1 - (α + β - 2 * γ)) = 0 by nlinarith) with h | h
          · exact absurd (sub_eq_zero.mp h) hab
          · linarith
        have h2 : β + γ - 2 * α = 1 := by
          rcases mul_eq_zero.mp (show (β - γ) * (1 - (β + γ - 2 * α)) = 0 by nlinarith) with h | h
          · exact absurd (sub_eq_zero.mp h) hbc
          · linarith
        have hε : (α + β + γ) * (1 - (α + β + γ)) = 0 := by nlinarith
        rcases mul_eq_zero.mp hε with h0 | h1' <;> omega

/-- The integral quandle ring `PaperLib.QuandleRing ℤ (Quandle.Dihedral 3)` has only trivial
idempotents. -/
theorem hasOnlyTrivialIdempotents_int_dihedral_three :
    HasOnlyTrivialIdempotents ℤ (Quandle.Dihedral 3) := by
  intro u hu
  have hc01 := coeff_of_of_ne (k := ℤ) (d3_ne (by decide : (0 : ZMod 3) ≠ 1))
  have hc02 := coeff_of_of_ne (k := ℤ) (d3_ne (by decide : (0 : ZMod 3) ≠ 2))
  have hc10 := coeff_of_of_ne (k := ℤ) (d3_ne (by decide : (1 : ZMod 3) ≠ 0))
  have hc12 := coeff_of_of_ne (k := ℤ) (d3_ne (by decide : (1 : ZMod 3) ≠ 2))
  have hc20 := coeff_of_of_ne (k := ℤ) (d3_ne (by decide : (2 : ZMod 3) ≠ 0))
  have hc21 := coeff_of_of_ne (k := ℤ) (d3_ne (by decide : (2 : ZMod 3) ≠ 1))
  let α : ℤ := coeff u (Quandle.Dihedral.ofZMod 0)
  let β : ℤ := coeff u (Quandle.Dihedral.ofZMod 1)
  let γ : ℤ := coeff u (Quandle.Dihedral.ofZMod 2)
  have hu_expand : u = α • of ℤ (Quandle.Dihedral.ofZMod 0) +
      β • of ℤ (Quandle.Dihedral.ofZMod 1) + γ • of ℤ (Quandle.Dihedral.ofZMod 2) := by
    ext x
    have hz : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    rcases hz (Quandle.Dihedral.toZMod x) with hx | hx | hx
    · rw [show x = Quandle.Dihedral.ofZMod 0 from Quandle.Dihedral.ext hx]; simp [α, hc10, hc20]
    · rw [show x = Quandle.Dihedral.ofZMod 1 from Quandle.Dihedral.ext hx]; simp [β, hc01, hc21]
    · rw [show x = Quandle.Dihedral.ofZMod 2 from Quandle.Dihedral.ext hx]; simp [γ, hc02, hc12]
  have hmul : u * u =
      (α * α + 2 * β * γ) • of ℤ (Quandle.Dihedral.ofZMod 0) +
      (β * β + 2 * γ * α) • of ℤ (Quandle.Dihedral.ofZMod 1) +
      (γ * γ + 2 * α * β) • of ℤ (Quandle.Dihedral.ofZMod 2) := by
    conv_lhs => rw [hu_expand]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, of_mul_of,
      d3_act 0 0 0 (by decide), d3_act 1 0 2 (by decide), d3_act 2 0 1 (by decide),
      d3_act 0 1 2 (by decide), d3_act 1 1 1 (by decide), d3_act 2 1 0 (by decide),
      d3_act 0 2 1 (by decide), d3_act 1 2 0 (by decide), d3_act 2 2 2 (by decide)]
    ext x; simp only [coeff_add, coeff_smul]; ring
  have hcoeff (a : ZMod 3) :=
    (congrArg (fun w ↦ coeff w (Quandle.Dihedral.ofZMod a)) (hmul.symm.trans hu.2.eq)).symm
  have hα : α = α * α + 2 * β * γ := by simpa [α, hc10, hc20] using hcoeff 0
  have hβ : β = β * β + 2 * γ * α := by simpa [β, hc01, hc21] using hcoeff 1
  have hγ : γ = γ * γ + 2 * α * β := by simpa [γ, hc02, hc12] using hcoeff 2
  have hnot0 : ¬ (α = 0 ∧ β = 0 ∧ γ = 0) := fun ⟨h0, h1, h2⟩ ↦
    hu.1 (by rw [hu_expand, h0, h1, h2]; simp)
  rcases int_dihedral_three_system hα hβ hγ hnot0 with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact ⟨Quandle.Dihedral.ofZMod 0, by rw [hu_expand, h0, h1, h2]; simp⟩
  · exact ⟨Quandle.Dihedral.ofZMod 1, by rw [hu_expand, h0, h1, h2]; simp⟩
  · exact ⟨Quandle.Dihedral.ofZMod 2, by rw [hu_expand, h0, h1, h2]; simp⟩

/-- Via the dihedral covering `dihedralModHom 6 3 : Dihedral 6 →◃ Dihedral 3` and
`hasOnlyTrivialIdempotents_int_dihedral_three`, the integral quandle ring of `Quandle.Dihedral 6`
satisfies `IsIdempotentQuandle ℤ (Quandle.Dihedral 6)`. -/
theorem isIdempotentQuandle_int_dihedral_six :
    IsIdempotentQuandle ℤ (Quandle.Dihedral 6) :=
  isIdempotentQuandle_of_isCovering_of_hasOnlyTrivialIdempotents
    Quandle.isCovering_dihedralModHom_six_three hasOnlyTrivialIdempotents_int_dihedral_three

/-- The integral quandle ring of the nontrivial trivial quandle `Shelf.Trivial Bool` has
`IsIdempotentQuandle` yet admits nontrivial idempotents such as `2 • e_true + (-1) • e_false`. -/
private theorem witness_int_trivial_bool :
    IsIdempotentQuandle ℤ (Shelf.Trivial Bool) ∧
    ¬ HasOnlyTrivialIdempotents ℤ (Shelf.Trivial Bool) := by
  refine ⟨isIdempotentQuandle_of_isTrivial (Shelf.Trivial.isTrivial Bool), fun htriv ↦ ?_⟩
  let bt : Shelf.Trivial Bool := Shelf.Trivial.ofVal true
  let bf : Shelf.Trivial Bool := Shelf.Trivial.ofVal false
  have htf : bt ≠ bf := fun h ↦ absurd (congrArg Shelf.Trivial.val h) (by decide)
  let u : QuandleRing ℤ (Shelf.Trivial Bool) := (2 : ℤ) • of ℤ bt + (-1 : ℤ) • of ℤ bf
  have hu : u ∈ idempotents ℤ (Shelf.Trivial Bool) := by
    rw [mem_idempotents_iff_augmentation_eq_one_of_isTrivial (Shelf.Trivial.isTrivial Bool)]
    simp [u]
  obtain ⟨x, hx⟩ := htriv u hu
  have hc := congrArg (fun w ↦ coeff w bt) hx
  simp only [u, coeff_add, coeff_smul, coeff_of_self, coeff_of_of_ne htf.symm, mul_one, mul_zero,
    add_zero] at hc
  by_cases hxb : x = bt
  · subst hxb; rw [coeff_of_self] at hc; omega
  · rw [coeff_of_of_ne hxb] at hc; omega

/-- `PaperLib.QuandleRing (ZMod 2) (Quandle.Dihedral 3)` fails `IsIdempotentQuandle` (its nonzero
idempotents are not closed under multiplication). -/
theorem not_isIdempotentQuandle_zmod_two_dihedral_three :
    ¬ IsIdempotentQuandle (ZMod 2) (Quandle.Dihedral 3) := by
  intro hIQ
  obtain ⟨u, v, hu, hv, _, hnot⟩ := exists_medial_idempotents_mul_eq_zero
  exact hnot (hIQ.mul_mem hu hv)

/-- Nontrivial positive and negative witnesses separating `HasOnlyTrivialIdempotents` and
`IsIdempotentQuandle` on nontrivial quandles: `Quandle.Dihedral 3` over `ℤ` satisfies both,
`Shelf.Trivial Bool` over `ℤ` satisfies `IsIdempotentQuandle` but not `HasOnlyTrivialIdempotents`,
and `Quandle.Dihedral 3` over `ZMod 2` fails both. -/
private theorem exists_nontrivial_idempotent_witnesses :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      HasOnlyTrivialIdempotents ℤ Q ∧ IsIdempotentQuandle ℤ Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      IsIdempotentQuandle ℤ Q ∧ ¬ HasOnlyTrivialIdempotents ℤ Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      ¬ HasOnlyTrivialIdempotents (ZMod 2) Q ∧ ¬ IsIdempotentQuandle (ZMod 2) Q) := by
  have : Fact (1 < 3) := ⟨by decide⟩
  exact ⟨⟨Quandle.Dihedral 3, inferInstance, inferInstance,
      hasOnlyTrivialIdempotents_int_dihedral_three,
      isIdempotentQuandle_of_hasOnlyTrivialIdempotents
        hasOnlyTrivialIdempotents_int_dihedral_three⟩,
    ⟨Shelf.Trivial Bool, inferInstance, inferInstance, witness_int_trivial_bool⟩,
    ⟨Quandle.Dihedral 3, inferInstance, inferInstance,
      not_hasOnlyTrivialIdempotents_zmod_two_dihedral_three.2.2,
      not_isIdempotentQuandle_zmod_two_dihedral_three⟩⟩

end Witnesses

end PaperLib.QuandleRing
