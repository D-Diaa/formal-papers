module

public import PaperLib.Order.BooleanAlgebra.BooleanPoset.Basic
public import PaperLib.Order.Lattice.InvolutionKleeneLattice
public import PaperLib.Order.Lattice.Orthoposet.Constructions

/-!
# Mub/Mlb-Complete Posets, Paraorthomodular Posets, and Tkadlec's Theorem

This module develops minimal-upper-bound (`PaperLib.Order.IsMubComplete`) and maximal-lower-bound
(`PaperLib.Order.IsMlbComplete`) completeness for partially ordered sets in the sense of Abramsky
and Jung, Tkadlec's maximality property (`PaperLib.Order.HasMaximalityProperty`) and weakly Boolean
orthomodular posets (`PaperLib.Order.IsWeaklyBooleanPoset`), posets with antitone involution
(`PaperLib.Order.IsAntitoneInvolution`), orthogonal posets (`PaperLib.Order.IsOrthogonalPoset`),
paraorthomodular and sharply paraorthomodular posets (`PaperLib.Order.IsParaorthomodularPoset`,
`PaperLib.Order.IsSharplyParaorthomodularPoset`, `PaperLib.Order.IsRegularPoset`), and Tkadlec's
theorem that every weakly Boolean orthomodular poset with the maximality property is a Boolean
algebra (`PaperLib.OrthomodularPoset.toBooleanAlgebraOfWeaklyBoolean`).

## Main definitions

- `PaperLib.Order.IsMubComplete`, `PaperLib.Order.IsMlbComplete`,
  `PaperLib.Order.IsMlubComplete`, `PaperLib.Order.HasMaximalityProperty`: domain-theoretic
  mub/mlb-completeness on finite subsets and Tkadlec's binary lower-cone maximality property.
- `PaperLib.Order.IsAntitoneInvolution`, `PaperLib.Order.IsAntitoneInvolution.complOrderIso`,
  `PaperLib.Order.IsOrthogonalPoset`, `PaperLib.Order.IsParaorthomodularPoset`,
  `PaperLib.Order.IsSharplyParaorthomodularPoset`, `PaperLib.Order.IsRegularPoset`: antitone
  involutions, order self-duality, orthogonal posets, and paraorthomodular hierarchies.
- `PaperLib.Order.IsParaorthomodularPoset.toOrthomodularPoset`: Kalmbach's promotion of an
  orthogonal paraorthomodular orthoposet to an `OrthomodularPoset`.
- `PaperLib.Order.IsWeaklyBooleanPoset`,
  `PaperLib.OrthomodularPoset.toBooleanAlgebraOfWeaklyBoolean`: weakly Boolean orthomodular
  posets and Tkadlec's `BooleanAlgebra` structure.

## Main results

- `PaperLib.Order.IsMubComplete.of_wellFoundedLT`,
  `PaperLib.Order.IsMlbComplete.of_wellFoundedGT`,
  `PaperLib.Order.instIsSaturatedPosetOfIsMlubComplete`: mub/mlb-completeness from chain
  conditions, finite posets, and bounded lattices, and saturation of mlub-complete posets.
- `PaperLib.Order.IsAntitoneInvolution.minimalElements_upperBounds_image_compl`,
  `PaperLib.Order.IsAntitoneInvolution.maximalElements_lowerBounds_image_compl`,
  `PaperLib.Order.IsAntitoneInvolution.isMubComplete_iff_isMlbComplete`: De Morgan dualities for
  minimal upper and maximal lower bounds and equivalence of mub- and mlb-completeness.
- `PaperLib.Order.IsOrthogonalPoset.exists_isGLB_of_compl_le`,
  `PaperLib.Order.IsParaorthomodularPoset.iff_lowerBounds_eq_singleton_bot`,
  `PaperLib.Order.IsParaorthomodularPoset.eq_of_le_of_isLUB_compl_top`: orthogonal meet existence
  and dual characterizations of paraorthomodularity.
- `PaperLib.KleeneLattice.le_inv_of_inf_eq_bot`: in any Kleene lattice, `x ⊓ y = ⊥` implies
  `x ≤ inv y`.
- `PaperLib.BooleanPoset.isWeaklyBooleanPoset_of_orthomodularPoset`,
  `PaperLib.OrthomodularPoset.le_compl_of_isGLB_bot`,
  `PaperLib.OrthomodularPoset.exists_booleanAlgebra_of_weaklyBoolean`: Tkadlec's theorem that
  every weakly Boolean orthomodular poset with the maximality property is a `BooleanAlgebra`.

## References

- S. Abramsky and A. Jung, *Domain Theory*, in *Handbook of Logic in Computer Science, Vol. 3:
  Semantic Structures*, Clarendon Press, Oxford, 1994, ISBN `0-19-853762-X`.
- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*,
  Kluwer Academic Publishers, 1991.
- G. Kalmbach, *Orthomodular Lattices*, 1984, `doi:10.1016/s0304-0208(08)73817-9`.
- J. Tkadlec, *Conditions that Force an Orthomodular Poset to Be a Boolean Algebra*,
  Tatra Mountains Mathematical Publications, 1997.
- I. Chajda, D. Fazio, H. Länger, A. Ledda, and J. Paseka, *Implication in Sharply
  Paraorthomodular and Relatively Paraorthomodular Posets*, in *Janusz Czelakowski on Logical
  Consequence*, 2024, `doi:10.1007/978-3-031-44490-6_15`.
-/

public section

namespace PaperLib

open _root_.Order

namespace Order

section Completeness

variable (P : Type*) [PartialOrder P]

/-- A partially ordered set is *mub-complete* (Abramsky–Jung) if for every finite subset `M` of
`P` and every upper bound `x` of `M`, there exists a minimal upper bound of `M` below `x`. -/
@[mk_iff isMubComplete_def]
class IsMubComplete : Prop where
  /-- Every upper bound of a finite subset dominates a minimal upper bound of that subset. -/
  exists_mem_minimalElements_upperBounds_le :
    ∀ ⦃M : Set P⦄, M.Finite → ∀ ⦃x : P⦄, x ∈ upperBounds M →
      ∃ m ∈ minimalElements (upperBounds M), m ≤ x

/-- A partially ordered set is *mlb-complete* if for every finite subset `M` of `P` and every
lower bound `x` of `M`, there exists a maximal lower bound of `M` above `x`. -/
@[mk_iff isMlbComplete_def]
class IsMlbComplete : Prop where
  /-- Every lower bound of a finite subset lies below a maximal lower bound of that subset. -/
  exists_mem_maximalElements_lowerBounds_ge :
    ∀ ⦃M : Set P⦄, M.Finite → ∀ ⦃x : P⦄, x ∈ lowerBounds M →
      ∃ m ∈ maximalElements (lowerBounds M), x ≤ m

/-- A partially ordered set is *mlub-complete* if it is both mub-complete and mlb-complete. -/
@[mk_iff isMlubComplete_def]
class IsMlubComplete : Prop extends IsMubComplete P, IsMlbComplete P

/-- A partially ordered set has the *maximality property* (Tkadlec) if every binary lower cone
`lowerBounds {a, b}` possesses at least one maximal element. -/
@[mk_iff hasMaximalityProperty_def]
class HasMaximalityProperty : Prop where
  /-- Every binary lower cone has a maximal element. -/
  maximalElements_lowerBounds_nonempty :
    ∀ a b : P, (maximalElements (lowerBounds {a, b})).Nonempty

variable {P}

theorem isMubComplete_iff :
    IsMubComplete P ↔
      ∀ M : Set P, M.Finite → ∀ x ∈ upperBounds M,
        ∃ m ∈ minimalElements (upperBounds M), m ≤ x :=
  isMubComplete_def P

theorem isMlbComplete_iff :
    IsMlbComplete P ↔
      ∀ M : Set P, M.Finite → ∀ x ∈ lowerBounds M,
        ∃ m ∈ maximalElements (lowerBounds M), x ≤ m :=
  isMlbComplete_def P

theorem isMlubComplete_iff : IsMlubComplete P ↔ IsMubComplete P ∧ IsMlbComplete P :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ @IsMlubComplete.mk P _ h₁ h₂⟩

theorem hasMaximalityProperty_iff :
    HasMaximalityProperty P ↔ ∀ a b : P, (maximalElements (lowerBounds {a, b})).Nonempty :=
  hasMaximalityProperty_def P

/-- Every poset satisfying the descending chain condition (`WellFoundedLT`) is mub-complete. -/
theorem IsMubComplete.of_wellFoundedLT [WellFoundedLT P] : IsMubComplete P :=
  ⟨fun _ _ _ hx ↦ exists_mem_minimalElements_le_of_wellFoundedLT hx⟩

/-- Every poset satisfying the ascending chain condition (`WellFoundedGT`) is mlb-complete. -/
theorem IsMlbComplete.of_wellFoundedGT [WellFoundedGT P] : IsMlbComplete P := by
  refine ⟨fun M _ x hx ↦ ?_⟩
  have hDual :=
    exists_mem_minimalElements_le_of_wellFoundedLT (P := Pᵒᵈ)
      (s := OrderDual.ofDual ⁻¹' lowerBounds M) hx
  obtain ⟨m, hm, hle⟩ := hDual
  exact ⟨OrderDual.ofDual m, mem_minimalElements_ofDual_iff.mp hm, hle⟩

/-- Every finite partially ordered set is mub-complete. -/
instance instIsMubCompleteOfFinite [Finite P] : IsMubComplete P :=
  have : WellFoundedLT P := Finite.to_wellFoundedLT
  IsMubComplete.of_wellFoundedLT

/-- Every finite partially ordered set is mlb-complete. -/
instance instIsMlbCompleteOfFinite [Finite P] : IsMlbComplete P :=
  have : WellFoundedGT P := Finite.to_wellFoundedGT
  IsMlbComplete.of_wellFoundedGT

/-- Every finite partially ordered set is mlub-complete. -/
instance instIsMlubCompleteOfFinite [Finite P] : IsMlubComplete P :=
  { toIsMubComplete := inferInstance, toIsMlbComplete := inferInstance }

/-- Every bounded lattice is mub-complete. -/
instance instIsMubCompleteOfBoundedLattice {L : Type*} [Lattice L] [BoundedOrder L] :
    IsMubComplete L := by
  refine ⟨fun M hM x hx ↦ ?_⟩
  classical
  refine ⟨hM.toFinset.sup id, ?_, ?_⟩
  · have hlub : IsLUB M (hM.toFinset.sup id) := by
      refine ⟨fun a ha ↦ Finset.le_sup (f := id) (hM.mem_toFinset.mpr ha), fun b hb ↦ ?_⟩
      exact Finset.sup_le fun a ha ↦ hb (hM.mem_toFinset.mp ha)
    rw [minimalElements_upperBounds_eq_singleton_of_isLUB hlub]
    exact Set.mem_singleton _
  · exact Finset.sup_le fun a ha ↦ hx (hM.mem_toFinset.mp ha)

/-- Every bounded lattice is mlb-complete. -/
instance instIsMlbCompleteOfBoundedLattice {L : Type*} [Lattice L] [BoundedOrder L] :
    IsMlbComplete L := by
  refine ⟨fun M hM x hx ↦ ?_⟩
  classical
  refine ⟨hM.toFinset.inf id, ?_, ?_⟩
  · have hglb : IsGLB M (hM.toFinset.inf id) := by
      refine ⟨fun a ha ↦ Finset.inf_le (f := id) (hM.mem_toFinset.mpr ha), fun b hb ↦ ?_⟩
      exact Finset.le_inf fun a ha ↦ hb (hM.mem_toFinset.mp ha)
    rw [maximalElements_lowerBounds_eq_singleton_of_isGLB hglb]
    exact Set.mem_singleton _
  · exact Finset.le_inf fun a ha ↦ hx (hM.mem_toFinset.mp ha)

/-- Every bounded lattice is mlub-complete. -/
instance instIsMlubCompleteOfBoundedLattice {L : Type*} [Lattice L] [BoundedOrder L] :
    IsMlubComplete L :=
  { toIsMubComplete := inferInstance, toIsMlbComplete := inferInstance }

/-- Every mlb-complete poset with a bottom element satisfies Tkadlec's maximality property. -/
instance instHasMaximalityPropertyOfIsMlbComplete [OrderBot P] [IsMlbComplete P] :
    HasMaximalityProperty P := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨m, hm, _⟩ :=
    IsMlbComplete.exists_mem_maximalElements_lowerBounds_ge
      (Set.toFinite ({a, b} : Set P)) (x := ⊥) (by simp [lowerBounds])
  exact ⟨m, hm⟩

/-- In a mub-complete poset with top, every binary upper cone has a minimal element. -/
theorem IsMubComplete.minimalElements_upperBounds_pair_nonempty [OrderTop P] [IsMubComplete P]
    (a b : P) : (minimalElements (upperBounds {a, b})).Nonempty := by
  obtain ⟨m, hm, _⟩ :=
    IsMubComplete.exists_mem_minimalElements_upperBounds_le
      (Set.toFinite ({a, b} : Set P)) (x := ⊤) (by simp [upperBounds])
  exact ⟨m, hm⟩

/-- In an mlb-complete poset with bottom, every binary lower cone has a maximal element. -/
theorem IsMlbComplete.maximalElements_lowerBounds_pair_nonempty [OrderBot P] [IsMlbComplete P]
    (a b : P) : (maximalElements (lowerBounds {a, b})).Nonempty :=
  HasMaximalityProperty.maximalElements_lowerBounds_nonempty a b

/-- Every mlub-complete poset is a saturated poset (`PaperLib.Order.IsSaturatedPoset`). -/
instance instIsSaturatedPosetOfIsMlubComplete [IsMlubComplete P] : IsSaturatedPoset P := by
  rw [isSaturatedPoset_iff]
  refine ⟨fun a b x hx ↦ ?_, fun a b x hx ↦ ?_⟩
  · exact IsMlbComplete.exists_mem_maximalElements_lowerBounds_ge (Set.toFinite _) hx
  · exact IsMubComplete.exists_mem_minimalElements_upperBounds_le (Set.toFinite _) hx

end Completeness

section InvolutionAndParaorthomodular

/-- A unary operation `ᶜ` on a poset `P` is an *antitone involution* if `xᶜᶜ = x` for all `x`
and `x ≤ y` implies `yᶜ ≤ xᶜ`. -/
@[mk_iff isAntitoneInvolution_def]
class IsAntitoneInvolution (P : Type*) [PartialOrder P] [Compl P] : Prop where
  /-- Double complementation is the identity. -/
  compl_compl : ∀ x : P, xᶜᶜ = x
  /-- Complementation reverses the partial order. -/
  compl_anti : ∀ ⦃x y : P⦄, x ≤ y → yᶜ ≤ xᶜ

/-- A bounded poset with antitone involution is an *orthogonal poset* if every orthogonal pair
`x ≤ yᶜ` admits a least upper bound `x ⊔ y`. -/
@[mk_iff isOrthogonalPoset_def]
class IsOrthogonalPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop extends
    IsAntitoneInvolution P where
  /-- Orthogonal elements admit a least upper bound. -/
  exists_isLUB_of_le_compl : ∀ ⦃x y : P⦄, x ≤ yᶜ → ∃ z : P, IsLUB {x, y} z

/-- A bounded poset with antitone involution is *paraorthomodular* if `x ≤ y` and
`IsGLB {xᶜ, y} ⊥` together imply `x = y`. -/
@[mk_iff isParaorthomodularPoset_def]
class IsParaorthomodularPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop
    extends IsAntitoneInvolution P where
  /-- The paraorthomodular cancellation law `(P)`. -/
  eq_of_le_of_isGLB_compl_bot : ∀ ⦃x y : P⦄, x ≤ y → IsGLB {xᶜ, y} ⊥ → x = y

/-- An orthogonal paraorthomodular poset is *sharply paraorthomodular*. -/
@[mk_iff isSharplyParaorthomodularPoset_def]
class IsSharplyParaorthomodularPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop
    extends IsOrthogonalPoset P, IsParaorthomodularPoset P

/-- A sharply paraorthomodular poset is *regular* (Kleene-regular) if `x ⊓ xᶜ ≤ y ⊔ yᶜ` holds for
all `x, y : P` (where `x ⊓ xᶜ` and `y ⊔ yᶜ` exist by orthogonality). -/
@[mk_iff isRegularPoset_def]
class IsRegularPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop extends
    IsSharplyParaorthomodularPoset P where
  /-- Every self-meet lies below every self-join. -/
  kleene_regular : ∀ ⦃x y u v : P⦄, IsGLB {x, xᶜ} u → IsLUB {y, yᶜ} v → u ≤ v

namespace IsAntitoneInvolution

section Unbounded

variable {P : Type*} [PartialOrder P] [Compl P] [IsAntitoneInvolution P]

@[simp]
theorem compl_compl_eq (x : P) : xᶜᶜ = x :=
  IsAntitoneInvolution.compl_compl x

theorem involutive_compl : Function.Involutive (Compl.compl : P → P) :=
  compl_compl_eq

theorem bijective_compl : Function.Bijective (Compl.compl : P → P) :=
  involutive_compl.bijective

@[simp]
theorem compl_inj {x y : P} : xᶜ = yᶜ ↔ x = y :=
  bijective_compl.injective.eq_iff

@[simp]
theorem compl_le_compl_iff {x y : P} : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using IsAntitoneInvolution.compl_anti h,
    fun h ↦ IsAntitoneInvolution.compl_anti h⟩

theorem le_compl_iff_le_compl {x y : P} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, compl_compl_eq]

theorem compl_le_iff_compl_le {x y : P} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, compl_compl_eq]

/-- Order isomorphism between a poset with antitone involution and its order dual. -/
def complOrderIso : P ≃o Pᵒᵈ where
  toFun x := OrderDual.toDual xᶜ
  invFun x := (OrderDual.ofDual x)ᶜ
  left_inv := compl_compl_eq
  right_inv x := OrderDual.toDual.injective (compl_compl_eq (OrderDual.ofDual x))
  map_rel_iff' {a b} := compl_le_compl_iff (x := b) (y := a)

@[simp]
theorem complOrderIso_apply (x : P) : complOrderIso x = OrderDual.toDual xᶜ := by
  rfl

@[simp]
theorem complOrderIso_symm_apply (x : Pᵒᵈ) :
    complOrderIso.symm x = (OrderDual.ofDual x)ᶜ := by
  rfl

theorem mem_lowerBounds_image_compl_iff {s : Set P} {a : P} :
    aᶜ ∈ lowerBounds (Compl.compl '' s) ↔ a ∈ upperBounds s := by
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, compl_le_compl_iff]

theorem mem_upperBounds_image_compl_iff {s : Set P} {a : P} :
    aᶜ ∈ upperBounds (Compl.compl '' s) ↔ a ∈ lowerBounds s := by
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, compl_le_compl_iff]

theorem isGLB_image_compl_iff {s : Set P} {a : P} :
    IsGLB (Compl.compl '' s) aᶜ ↔ IsLUB s a := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨mem_lowerBounds_image_compl_iff.mp h₁, fun b hb ↦ ?_⟩
    exact compl_le_compl_iff.mp (h₂ (mem_lowerBounds_image_compl_iff.mpr hb))
  · rintro ⟨h₁, h₂⟩
    refine ⟨mem_lowerBounds_image_compl_iff.mpr h₁, fun b hb ↦ ?_⟩
    have hb' : bᶜ ∈ upperBounds s := by
      simpa using mem_lowerBounds_image_compl_iff (a := bᶜ).mp (by simpa using hb)
    exact le_compl_iff_le_compl.mp (h₂ hb')

theorem isLUB_image_compl_iff {s : Set P} {a : P} :
    IsLUB (Compl.compl '' s) aᶜ ↔ IsGLB s a := by
  rw [← isGLB_image_compl_iff (s := Compl.compl '' s) (a := aᶜ), compl_compl_eq]
  have himg : Compl.compl '' (Compl.compl '' s) = s := by
    ext x
    simp [involutive_compl.eq_iff]
  rw [himg]

theorem isGLB_compl_pair_iff {x y z : P} : IsGLB {xᶜ, yᶜ} zᶜ ↔ IsLUB {x, y} z := by
  simpa [Set.image_pair] using isGLB_image_compl_iff (s := {x, y}) (a := z)

theorem isLUB_compl_pair_iff {x y z : P} : IsGLB {x, y} z ↔ IsLUB {xᶜ, yᶜ} zᶜ := by
  simpa [Set.image_pair] using (isLUB_image_compl_iff (s := {x, y}) (a := z)).symm

/-- De Morgan duality between minimal upper bounds and maximal lower bounds. -/
theorem minimalElements_upperBounds_image_compl (s : Set P) :
    minimalElements (upperBounds (Compl.compl '' s)) =
      Compl.compl '' maximalElements (lowerBounds s) := by
  ext x
  constructor
  · intro hx
    rw [mem_minimalElements_iff] at hx
    refine ⟨xᶜ, ?_, compl_compl_eq x⟩
    rw [mem_maximalElements_iff]
    refine ⟨mem_upperBounds_image_compl_iff.mp (by simpa using hx.1), fun y hy hxy ↦ ?_⟩
    have hy' : yᶜ ∈ upperBounds (Compl.compl '' s) := mem_upperBounds_image_compl_iff.mpr hy
    have heq : yᶜ = x := hx.2 yᶜ hy' (compl_le_iff_compl_le.mpr hxy)
    exact ((congrArg Compl.compl heq).symm.trans (compl_compl_eq y)).symm
  · rintro ⟨y, hy, rfl⟩
    rw [mem_maximalElements_iff] at hy
    rw [mem_minimalElements_iff]
    refine ⟨mem_upperBounds_image_compl_iff.mpr hy.1, fun z hz hzy ↦ ?_⟩
    have hz' : zᶜ ∈ lowerBounds s :=
      mem_upperBounds_image_compl_iff.mp (by simpa using hz)
    have heq : zᶜ = y := hy.2 zᶜ hz' (le_compl_iff_le_compl.mpr hzy)
    exact ((congrArg Compl.compl heq).symm.trans (compl_compl_eq z)).symm

/-- De Morgan duality between maximal lower bounds and minimal upper bounds. -/
theorem maximalElements_lowerBounds_image_compl (s : Set P) :
    maximalElements (lowerBounds (Compl.compl '' s)) =
      Compl.compl '' minimalElements (upperBounds s) := by
  have h := minimalElements_upperBounds_image_compl (s := Compl.compl '' s)
  have himg : Compl.compl '' (Compl.compl '' s) = s := by
    ext x
    simp [involutive_compl.eq_iff]
  rw [himg] at h
  ext x
  constructor
  · intro hx
    refine ⟨xᶜ, ?_, compl_compl_eq x⟩
    rw [h]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [h] at hy
    rcases hy with ⟨z, hz, hzy⟩
    have hzx : z = yᶜ := by
      simpa using congrArg Compl.compl hzy
    rwa [← hzx]

/-- De Morgan duality for element-set join and meet cones. -/
theorem compl_image_elemSupSet (a : P) (B : Set P) :
    Compl.compl '' elemSupSet a B = elemInfSet aᶜ (Compl.compl '' B) := by
  ext x
  constructor
  · rintro ⟨w, ⟨b, hb, hw⟩, rfl⟩
    exact ⟨bᶜ, ⟨b, hb, rfl⟩, isGLB_compl_pair_iff.mpr hw⟩
  · rintro ⟨c, ⟨b, hb, rfl⟩, hx⟩
    refine ⟨xᶜ, ⟨b, hb, ?_⟩, compl_compl_eq x⟩
    exact isGLB_compl_pair_iff.mp (by simpa using hx)

/-- Dual De Morgan law for element-set meet and join cones. -/
theorem compl_image_elemInfSet (a : P) (B : Set P) :
    Compl.compl '' elemInfSet a B = elemSupSet aᶜ (Compl.compl '' B) := by
  ext x
  constructor
  · rintro ⟨w, ⟨b, hb, hw⟩, rfl⟩
    exact ⟨bᶜ, ⟨b, hb, rfl⟩, isLUB_compl_pair_iff.mp hw⟩
  · rintro ⟨c, ⟨b, hb, rfl⟩, hx⟩
    refine ⟨xᶜ, ⟨b, hb, ?_⟩, compl_compl_eq x⟩
    exact isLUB_compl_pair_iff.mpr (by simpa using hx)

/-- A poset with antitone involution is mub-complete if and only if it is mlb-complete. -/
theorem isMubComplete_iff_isMlbComplete : IsMubComplete P ↔ IsMlbComplete P := by
  constructor
  · intro h
    refine ⟨fun M hM x hx ↦ ?_⟩
    have hx' : xᶜ ∈ upperBounds (Compl.compl '' M) :=
      mem_upperBounds_image_compl_iff.mpr hx
    obtain ⟨m, hm, hmx⟩ :=
      IsMubComplete.exists_mem_minimalElements_upperBounds_le (hM.image Compl.compl) hx'
    rw [minimalElements_upperBounds_image_compl] at hm
    rcases hm with ⟨w, hw, rfl⟩
    exact ⟨w, hw, compl_le_compl_iff.mp hmx⟩
  · intro h
    refine ⟨fun M hM x hx ↦ ?_⟩
    have hx' : xᶜ ∈ lowerBounds (Compl.compl '' M) :=
      mem_lowerBounds_image_compl_iff.mpr hx
    obtain ⟨m, hm, hxm⟩ :=
      IsMlbComplete.exists_mem_maximalElements_lowerBounds_ge (hM.image Compl.compl) hx'
    rw [maximalElements_lowerBounds_image_compl] at hm
    rcases hm with ⟨w, hw, rfl⟩
    exact ⟨w, hw, compl_le_compl_iff.mp hxm⟩

end Unbounded

section Bounded

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [IsAntitoneInvolution P]

@[simp]
theorem compl_bot : (⊥ : P)ᶜ = ⊤ :=
  top_unique <| le_compl_iff_le_compl.mpr bot_le

@[simp]
theorem compl_top : (⊤ : P)ᶜ = ⊥ := by
  rw [← compl_bot (P := P), compl_compl_eq]

@[simp]
theorem compl_eq_top {x : P} : xᶜ = ⊤ ↔ x = ⊥ := by
  rw [← compl_bot (P := P), compl_inj]

@[simp]
theorem compl_eq_bot {x : P} : xᶜ = ⊥ ↔ x = ⊤ := by
  rw [← compl_top (P := P), compl_inj]

end Bounded

end IsAntitoneInvolution

/-- Every `Orthoposet` carries an antitone involution. -/
instance instIsAntitoneInvolutionOfOrthoposet {P : Type*} [Orthoposet P] :
    IsAntitoneInvolution P where
  compl_compl := Orthoposet.compl_compl
  compl_anti := @Orthoposet.compl_anti P _

/-- Every `PaperLib.BooleanPoset` carries an antitone involution. -/
instance instIsAntitoneInvolutionOfBooleanPoset {B : Type*} [BooleanPoset B] :
    IsAntitoneInvolution B :=
  inferInstance

/-- Every bounded lattice with antitone involution is an orthogonal poset. -/
instance instIsOrthogonalPosetOfLattice {L : Type*} [Lattice L] [BoundedOrder L] [Compl L]
    [IsAntitoneInvolution L] : IsOrthogonalPoset L where
  exists_isLUB_of_le_compl _ _ _ := ⟨_, isLUB_pair⟩

/-- Every `OrthomodularPoset` is an orthogonal poset. -/
instance instIsOrthogonalPosetOfOrthomodularPoset {P : Type*} [OrthomodularPoset P] :
    IsOrthogonalPoset P where
  exists_isLUB_of_le_compl := @OrthomodularPoset.exists_sup_of_le_compl P _

/-- Every `OrthomodularPoset` is a paraorthomodular poset. -/
instance instIsParaorthomodularPosetOfOrthomodularPoset {P : Type*} [OrthomodularPoset P] :
    IsParaorthomodularPoset P where
  eq_of_le_of_isGLB_compl_bot {x y} hxy hbot := by
    have hbot' : IsGLB {y, xᶜ} ⊥ := by simpa [Set.pair_comm] using hbot
    exact PaperLib.OrthomodularPoset.eq_of_le_of_isGLB_compl_bot hxy hbot'

/-- Every `OrthomodularPoset` is a sharply paraorthomodular poset. -/
instance instIsSharplyParaorthomodularPosetOfOrthomodularPoset {P : Type*}
    [OrthomodularPoset P] : IsSharplyParaorthomodularPoset P where
  toIsOrthogonalPoset := inferInstance
  eq_of_le_of_isGLB_compl_bot := IsParaorthomodularPoset.eq_of_le_of_isGLB_compl_bot

namespace IsOrthogonalPoset

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [IsOrthogonalPoset P]

/-- Dual orthogonal meet existence: if `yᶜ ≤ x`, then `x ⊓ y` exists. -/
theorem exists_isGLB_of_compl_le {x y : P} (h : yᶜ ≤ x) : ∃ z : P, IsGLB {x, y} z := by
  have h' : xᶜ ≤ yᶜᶜ := by
    rw [IsAntitoneInvolution.compl_compl_eq]
    exact IsAntitoneInvolution.compl_le_iff_compl_le.mp h
  obtain ⟨u, hu⟩ := exists_isLUB_of_le_compl h'
  refine ⟨uᶜ, ?_⟩
  have hglb := IsAntitoneInvolution.isGLB_compl_pair_iff.mpr hu
  simpa [IsAntitoneInvolution.compl_compl_eq] using hglb

/-- In any orthogonal poset, `x ⊔ xᶜ` exists for every `x` (since `x ≤ xᶜᶜ`). -/
theorem exists_isLUB_compl_self (x : P) : ∃ z : P, IsLUB {x, xᶜ} z :=
  exists_isLUB_of_le_compl (by simp)

/-- In any orthogonal poset, `x ⊓ xᶜ` exists for every `x`. -/
theorem exists_isGLB_compl_self (x : P) : ∃ z : P, IsGLB {x, xᶜ} z := by
  obtain ⟨u, hu⟩ := exists_isLUB_compl_self xᶜ
  refine ⟨uᶜ, ?_⟩
  have h := IsAntitoneInvolution.isGLB_compl_pair_iff.mpr hu
  simpa [Set.pair_comm] using h

/-- If `x ≤ y` in an orthogonal poset, then `x ⊔ yᶜ` exists. -/
theorem exists_isLUB_compl_of_le {x y : P} (h : x ≤ y) : ∃ z : P, IsLUB {x, yᶜ} z :=
  exists_isLUB_of_le_compl (by simpa using h)

/-- If `x ≤ y` in an orthogonal poset, then `y ⊓ xᶜ` exists. -/
theorem exists_isGLB_compl_of_le {x y : P} (h : x ≤ y) : ∃ z : P, IsGLB {y, xᶜ} z :=
  exists_isGLB_of_compl_le (by simpa using h)

end IsOrthogonalPoset

namespace IsParaorthomodularPoset

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]

/-- Equivalent lower-cone formulation of paraorthomodularity: `lowerBounds {xᶜ, y} = {⊥}`. -/
theorem iff_lowerBounds_eq_singleton_bot [IsAntitoneInvolution P] :
    IsParaorthomodularPoset P ↔
      ∀ ⦃x y : P⦄, x ≤ y → lowerBounds {xᶜ, y} = {⊥} → x = y := by
  rw [isParaorthomodularPoset_def]
  constructor
  · intro h x y hxy hcone
    exact h.2 hxy (isGLB_pair_bot_iff_lowerBounds_eq_singleton.mpr hcone)
  · intro h
    exact ⟨inferInstance, fun x y hxy hglb ↦
      h hxy (isGLB_pair_bot_iff_lowerBounds_eq_singleton.mp hglb)⟩

/-- Dual paraorthomodular cancellation law: `x ≤ y` and `IsLUB {x, yᶜ} ⊤` imply `x = y`. -/
theorem eq_of_le_of_isLUB_compl_top [IsParaorthomodularPoset P] {x y : P} (hxy : x ≤ y)
    (htop : IsLUB {x, yᶜ} ⊤) : x = y := by
  have hbot : IsGLB {(yᶜ)ᶜ, xᶜ} ⊥ := by
    simpa [Set.pair_comm, IsAntitoneInvolution.compl_top] using
      IsAntitoneInvolution.isGLB_compl_pair_iff.mpr htop
  have heq := eq_of_le_of_isGLB_compl_bot (IsAntitoneInvolution.compl_anti hxy) hbot
  exact IsAntitoneInvolution.compl_inj.mp heq.symm

/-- An `Orthoposet` that is orthogonal and paraorthomodular is an `OrthomodularPoset` (Kalmbach). -/
@[instance_reducible, expose]
def toOrthomodularPoset {P : Type*} [Orthoposet P] [IsOrthogonalPoset P]
    [IsParaorthomodularPoset P] : OrthomodularPoset P where
  exists_sup_of_le_compl := @IsOrthogonalPoset.exists_isLUB_of_le_compl P _ _ _ _
  orthomodular {x y} hxy := by
    obtain ⟨z, hz⟩ := IsOrthogonalPoset.exists_isGLB_compl_of_le hxy
    have hzx_le : z ≤ xᶜ := hz.1 (by simp)
    have hzy_le : z ≤ y := hz.1 (by simp)
    have hxz : x ≤ zᶜ := IsAntitoneInvolution.le_compl_iff_le_compl.mpr hzx_le
    obtain ⟨u, hu⟩ := IsOrthogonalPoset.exists_isLUB_of_le_compl hxz
    have huy : u ≤ y := hu.2 (by
      rintro a (rfl | rfl)
      · exact hxy
      · exact hzy_le)
    have hbot : IsGLB {uᶜ, y} ⊥ := by
      refine ⟨by simp [lowerBounds], fun w hw ↦ ?_⟩
      have hwu : w ≤ uᶜ := hw (by simp)
      have hwy : w ≤ y := hw (by simp)
      have h₁ : x ≤ u := hu.1 (by simp)
      have h₂ : z ≤ u := hu.1 (by simp)
      have hwx : w ≤ xᶜ := le_trans hwu (IsAntitoneInvolution.compl_anti h₁)
      have hwz_c : w ≤ zᶜ := le_trans hwu (IsAntitoneInvolution.compl_anti h₂)
      have hwz : w ≤ z := hz.2 (by
        rintro a (rfl | rfl)
        · exact hwy
        · exact hwx)
      exact (Orthoposet.isGLB_compl z).2 (by
        rintro a (rfl | rfl)
        · exact hwz
        · exact hwz_c)
    have huy_eq : u = y := eq_of_le_of_isGLB_compl_bot huy hbot
    exact ⟨z, hz, huy_eq ▸ hu⟩

end IsParaorthomodularPoset

end InvolutionAndParaorthomodular

end Order

section KleeneBridge

/-- In any Kleene lattice, `x ⊓ y = ⊥` implies `x ≤ inv y`. -/
theorem KleeneLattice.le_inv_of_inf_eq_bot {L : Type*} [_root_.KleeneLattice L] {x y : L}
    (h : x ⊓ y = ⊥) : x ≤ InvolutionLattice.inv y := by
  have htop : InvolutionLattice.inv x ⊔ InvolutionLattice.inv y = ⊤ := by
    rw [← InvolutionLattice.inv_inf, h, InvolutionLattice.inv_bot]
  have hx : x = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv y) := by
    calc
      x = x ⊓ ⊤ := (inf_top_eq x).symm
      _ = x ⊓ (InvolutionLattice.inv x ⊔ InvolutionLattice.inv y) := by rw [htop]
      _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv y) := inf_sup_left _ _ _
  have hreg : x ⊓ InvolutionLattice.inv x ≤ x ⊓ InvolutionLattice.inv y := by
    calc
      x ⊓ InvolutionLattice.inv x = x ⊓ (x ⊓ InvolutionLattice.inv x) := by
        rw [← inf_assoc, inf_idem]
      _ ≤ x ⊓ (y ⊔ InvolutionLattice.inv y) :=
        inf_le_inf_left x (PseudoKleeneAlgebra.inf_inv_le_sup_inv x y)
      _ = (x ⊓ y) ⊔ (x ⊓ InvolutionLattice.inv y) := inf_sup_left _ _ _
      _ = x ⊓ InvolutionLattice.inv y := by rw [h, bot_sup_eq]
  calc
    x = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv y) := hx
    _ = x ⊓ InvolutionLattice.inv y := sup_eq_right.mpr hreg
    _ ≤ InvolutionLattice.inv y := inf_le_right

end KleeneBridge

section Tkadlec

namespace Order

/-- An orthomodular poset is *weakly Boolean* (Tkadlec) if `a ⊓ b = ⊥` and `a ⊓ bᶜ = ⊥`
together force `a = ⊥`. -/
@[mk_iff isWeaklyBooleanPoset_def]
class IsWeaklyBooleanPoset (P : Type*) [OrthomodularPoset P] : Prop where
  /-- Only `⊥` is disjoint from both `b` and `bᶜ`. -/
  eq_bot_of_isGLB_compl : ∀ ⦃a b : P⦄, IsGLB {a, b} ⊥ → IsGLB {a, bᶜ} ⊥ → a = ⊥

theorem isWeaklyBooleanPoset_iff (P : Type*) [OrthomodularPoset P] :
    IsWeaklyBooleanPoset P ↔ ∀ a b : P, IsGLB {a, b} ⊥ → IsGLB {a, bᶜ} ⊥ → a = ⊥ :=
  isWeaklyBooleanPoset_def P

end Order

/-- Every distributive orthomodular poset (equivalently, orthogonal Boolean poset) is weakly
Boolean. -/
theorem BooleanPoset.isWeaklyBooleanPoset_of_orthomodularPoset {P : Type*}
    [OrthomodularPoset P] [Order.IsDistributivePoset P] : Order.IsWeaklyBooleanPoset P := by
  refine ⟨fun a b h₁ h₂ ↦ ?_⟩
  have htop : upperBounds ({b, bᶜ} : Set P) = {⊤} :=
    Order.isLUB_pair_top_iff_upperBounds_eq_singleton.mp (Orthoposet.isLUB_compl b)
  have hbot₁ : lowerBounds ({b, a} : Set P) = {⊥} := by
    simpa [Set.pair_comm] using
      Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mp h₁
  have hbot₂ : lowerBounds ({bᶜ, a} : Set P) = {⊥} := by
    simpa [Set.pair_comm] using
      Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mp h₂
  have hdist := Order.isDistributivePoset_iff.mp ‹Order.IsDistributivePoset P› b bᶜ a
  rw [htop, hbot₁, hbot₂, Set.union_self] at hdist
  have ha : a ∈ lowerBounds (upperBounds ({⊥} : Set P)) := by
    rw [← hdist]
    exact fun z hz ↦ by
      rcases hz with rfl | hza
      · exact le_top
      · exact Set.mem_singleton_iff.mp hza ▸ le_rfl
  have hbot_u : upperBounds ({⊥} : Set P) = Set.univ := by
    ext z
    simp [upperBounds]
  rw [hbot_u] at ha
  exact le_bot_iff.mp (ha (Set.mem_univ ⊥))

/-- Typeclass instance witnessing that every distributive orthomodular poset is weakly Boolean. -/
instance BooleanPoset.instIsWeaklyBooleanPosetOfOrthomodularPoset {P : Type*}
    [OrthomodularPoset P] [Order.IsDistributivePoset P] : Order.IsWeaklyBooleanPoset P :=
  BooleanPoset.isWeaklyBooleanPoset_of_orthomodularPoset

namespace OrthomodularPoset

variable {P : Type*} [OrthomodularPoset P]

/-- In a weakly Boolean orthomodular poset with the maximality property, disjointness
`IsGLB {u, v} ⊥` implies orthogonality `u ≤ vᶜ`. -/
theorem le_compl_of_isGLB_bot [Order.IsWeaklyBooleanPoset P] [Order.HasMaximalityProperty P]
    {u v : P} (huv : IsGLB {u, v} ⊥) : u ≤ vᶜ := by
  obtain ⟨w, hw⟩ := Order.HasMaximalityProperty.maximalElements_lowerBounds_nonempty u vᶜ
  rw [_root_.Order.mem_maximalElements_iff] at hw
  have hwu : w ≤ u := hw.1 (by simp)
  have hwv : w ≤ vᶜ := hw.1 (by simp)
  obtain ⟨u₁, hu₁_glb, hu₁_lub⟩ := OrthomodularPoset.orthomodular hwu
  have hu₁_u : u₁ ≤ u := hu₁_glb.1 (by simp)
  have hu₁_wc : u₁ ≤ wᶜ := hu₁_glb.1 (by simp)
  have hdisj₁ : IsGLB {u₁, v} ⊥ := by
    refine ⟨by simp [lowerBounds], fun z hz ↦ ?_⟩
    have hzu₁ : z ≤ u₁ := hz (by simp)
    have hzv : z ≤ v := hz (by simp)
    exact huv.2 (by
      rintro t (rfl | rfl)
      · exact le_trans hzu₁ hu₁_u
      · exact hzv)
  have hdisj₂ : IsGLB {u₁, vᶜ} ⊥ := by
    refine ⟨by simp [lowerBounds], fun z hz ↦ ?_⟩
    have hzu₁ : z ≤ u₁ := hz (by simp)
    have hzv : z ≤ vᶜ := hz (by simp)
    have hzw : Orthoposet.Orthogonal w z :=
      Orthoposet.le_compl_iff_le_compl.mpr (le_trans hzu₁ hu₁_wc)
    obtain ⟨s, hs⟩ := OrthomodularPoset.exists_sup_of_le_compl hzw
    have hs_mem : s ∈ lowerBounds {u, vᶜ} := by
      rintro t (rfl | rfl)
      · exact hs.2 (by
          rintro q (rfl | rfl)
          · exact hwu
          · exact le_trans hzu₁ hu₁_u)
      · exact hs.2 (by
          rintro q (rfl | rfl)
          · exact hwv
          · exact hzv)
    have hws : s = w := hw.2 s hs_mem (hs.1 (Set.mem_insert w {z}))
    have hzw_le : z ≤ w := hws ▸ hs.1 (by simp)
    exact (Orthoposet.isGLB_compl w).2 (by
      rintro q (rfl | rfl)
      · exact hzw_le
      · exact le_trans hzu₁ hu₁_wc)
  have hu₁_bot : u₁ = ⊥ := Order.IsWeaklyBooleanPoset.eq_bot_of_isGLB_compl hdisj₁ hdisj₂
  rw [hu₁_bot] at hu₁_lub
  have huw : u = w := le_antisymm
    (hu₁_lub.2 (by
      rintro q (rfl | rfl)
      · exact le_rfl
      · exact bot_le))
    hwu
  exact huw ▸ hwv

/-- **Tkadlec's Theorem**: every weakly Boolean orthomodular poset with the maximality property
is a Boolean algebra (with the same partial order, bounds, and complementation). -/
@[instance_reducible, expose]
noncomputable def toBooleanAlgebraOfWeaklyBoolean [Order.IsWeaklyBooleanPoset P]
    [Order.HasMaximalityProperty P] : BooleanAlgebra P :=
  let exists_isGLB_pair : ∀ a b : P, ∃ c : P, IsGLB {a, b} c := fun a b ↦ by
    obtain ⟨c, hc⟩ := Order.HasMaximalityProperty.maximalElements_lowerBounds_nonempty a b
    rw [_root_.Order.mem_maximalElements_iff] at hc
    have hca : c ≤ a := hc.1 (by simp)
    have hcb : c ≤ b := hc.1 (by simp)
    obtain ⟨a₁, ha₁_glb, _⟩ := OrthomodularPoset.orthomodular hca
    obtain ⟨b₁, hb₁_glb, _⟩ := OrthomodularPoset.orthomodular hcb
    have ha₁_a : a₁ ≤ a := ha₁_glb.1 (by simp)
    have ha₁_cc : a₁ ≤ cᶜ := ha₁_glb.1 (by simp)
    have hb₁_b : b₁ ≤ b := hb₁_glb.1 (by simp)
    have hab₁ : IsGLB {a₁, b₁} ⊥ := by
      refine ⟨by simp [lowerBounds], fun z hz ↦ ?_⟩
      have hza₁ : z ≤ a₁ := hz (by simp)
      have hzb₁ : z ≤ b₁ := hz (by simp)
      have hzc : Orthoposet.Orthogonal c z :=
        Orthoposet.le_compl_iff_le_compl.mpr (le_trans hza₁ ha₁_cc)
      obtain ⟨s, hs⟩ := OrthomodularPoset.exists_sup_of_le_compl hzc
      have hs_mem : s ∈ lowerBounds {a, b} := by
        rintro t (rfl | rfl)
        · exact hs.2 (by
            rintro q (rfl | rfl)
            · exact hca
            · exact le_trans hza₁ ha₁_a)
        · exact hs.2 (by
            rintro q (rfl | rfl)
            · exact hcb
            · exact le_trans hzb₁ hb₁_b)
      have hsc : s = c := hc.2 s hs_mem (hs.1 (Set.mem_insert c {z}))
      have hzc_le : z ≤ c := hsc ▸ hs.1 (by simp)
      exact (Orthoposet.isGLB_compl c).2 (by
        rintro q (rfl | rfl)
        · exact hzc_le
        · exact le_trans hza₁ ha₁_cc)
    refine ⟨c, hc.1, fun d hd ↦ ?_⟩
    have hda : d ≤ a := hd (by simp)
    have hdb : d ≤ b := hd (by simp)
    have hdc : IsGLB {d, cᶜ} ⊥ := by
      refine ⟨by simp [lowerBounds], fun z hz ↦ ?_⟩
      have hzd : z ≤ d := hz (by simp)
      have hzc : z ≤ cᶜ := hz (by simp)
      have hza₁ : z ≤ a₁ := ha₁_glb.2 (by
        rintro q (rfl | rfl)
        · exact le_trans hzd hda
        · exact hzc)
      have hzb₁ : z ≤ b₁ := hb₁_glb.2 (by
        rintro q (rfl | rfl)
        · exact le_trans hzd hdb
        · exact hzc)
      exact hab₁.2 (by
        rintro q (rfl | rfl)
        · exact hza₁
        · exact hzb₁)
    simpa using le_compl_of_isGLB_bot hdc
  let hsup : ∀ x y : P, ∃ z : P, IsLUB {x, y} z := fun x y ↦ by
    obtain ⟨g, hg⟩ := exists_isGLB_pair xᶜ yᶜ
    exact ⟨gᶜ, Orthoposet.isGLB_compl_pair_iff.mp (by simpa using hg)⟩
  let instOML : ComplOrthomodularLattice P :=
    toComplOrthomodularLatticeOfExistsIsLUB hsup
  let hle_compl : ∀ u v : P, @Min.min P instOML.toMin u v = ⊥ → u ≤ vᶜ := fun u v huv ↦ by
    have hglb : IsGLB {u, v} ⊥ := by
      rw [← huv]
      exact @isGLB_pair P instOML.toSemilatticeInf u v
    exact le_compl_of_isGLB_bot hglb
  let hdist : ∀ z x y : P,
      @Min.min P instOML.toMin z (@Max.max P instOML.toMax x y) ≤
        @Max.max P instOML.toMax (@Min.min P instOML.toMin z x)
          (@Min.min P instOML.toMin z y) := fun z x y ↦ by
    let : ComplOrthomodularLattice P := instOML
    let lhs := z ⊓ (x ⊔ y)
    let rhs := (z ⊓ x) ⊔ (z ⊓ y)
    have hrhs_le : rhs ≤ lhs :=
      sup_le (inf_le_inf_left z le_sup_left) (inf_le_inf_left z le_sup_right)
    let w := lhs ⊓ rhsᶜ
    have hwx : w ⊓ x = ⊥ := by
      apply le_bot_iff.mp
      have h₁ : w ⊓ x ≤ rhs := by
        have hwz : w ≤ z := le_trans inf_le_left inf_le_left
        exact le_trans (le_inf (le_trans inf_le_left hwz) inf_le_right) le_sup_left
      have h₂ : w ⊓ x ≤ rhsᶜ := le_trans inf_le_left inf_le_right
      have h₃ : w ⊓ x ≤ rhs ⊓ rhsᶜ := le_inf h₁ h₂
      rwa [_root_.Ortholattice.inf_compl_eq_bot] at h₃
    have hwy : w ⊓ y = ⊥ := by
      apply le_bot_iff.mp
      have h₁ : w ⊓ y ≤ rhs := by
        have hwz : w ≤ z := le_trans inf_le_left inf_le_left
        exact le_trans (le_inf (le_trans inf_le_left hwz) inf_le_right) le_sup_right
      have h₂ : w ⊓ y ≤ rhsᶜ := le_trans inf_le_left inf_le_right
      have h₃ : w ⊓ y ≤ rhs ⊓ rhsᶜ := le_inf h₁ h₂
      rwa [_root_.Ortholattice.inf_compl_eq_bot] at h₃
    have hw_xyc : w ≤ (x ⊔ y)ᶜ := by
      rw [_root_.Ortholattice.compl_sup]
      exact le_inf (hle_compl w x hwx) (hle_compl w y hwy)
    have hw_bot : w = ⊥ := by
      apply le_bot_iff.mp
      have hw_xy : w ≤ x ⊔ y := le_trans inf_le_left inf_le_right
      have h₃ : w ≤ (x ⊔ y) ⊓ (x ⊔ y)ᶜ := le_inf hw_xy hw_xyc
      rwa [_root_.Ortholattice.inf_compl_eq_bot] at h₃
    have hom : lhs = rhs ⊔ w := ComplOrthomodularLattice.orthomodular hrhs_le
    rw [hw_bot, sup_bot_eq] at hom
    exact hom.le
  { @DistribLattice.ofInfSupLe P instOML.toLattice hdist,
    (inferInstance : BoundedOrder P),
    (inferInstance : Compl P) with
    sdiff := fun x y ↦ @Min.min P instOML.toMin x yᶜ
    himp := fun x y ↦ @Max.max P instOML.toMax xᶜ y
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun x y ↦ @sup_comm P instOML.toSemilatticeSup xᶜ y
    inf_compl_le_bot :=
      fun x ↦ (@_root_.Ortholattice.inf_compl_eq_bot P instOML.toOrtholattice x).le
    top_le_sup_compl :=
      fun x ↦ (@_root_.Ortholattice.sup_compl_eq_top P instOML.toOrtholattice x).ge }

/-- Existential compatibility form of Tkadlec's theorem: there exists a `BooleanAlgebra` structure
on `P` extending its given `PartialOrder`, `BoundedOrder`, and `Compl`. -/
theorem exists_booleanAlgebra_of_weaklyBoolean [Order.IsWeaklyBooleanPoset P]
    [Order.HasMaximalityProperty P] :
    ∃ inst : BooleanAlgebra P,
      inst.toPartialOrder = (inferInstance : PartialOrder P) ∧
      inst.toBoundedOrder = (inferInstance : BoundedOrder P) ∧
      inst.toCompl = (inferInstance : Compl P) :=
  ⟨toBooleanAlgebraOfWeaklyBoolean, rfl, rfl, rfl⟩

end OrthomodularPoset

end Tkadlec

end PaperLib
