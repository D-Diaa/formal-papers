module

public import PaperLib.Algebra.Order.ConePart
public import PaperLib.Algebra.Order.OrderUnit

/-!
# The Interior Birkhoff–Thompson Part of Order Units

For a pointed cone $C \subseteq E$ in a module over a strictly ordered ring $R$, the order units of
$C$—whenever they exist—do not merely belong to $C$: they form a single distinguished
Birkhoff–Thompson part of $C$, which we call the *interior part* of $C$. Moreover, relative to any
chosen order unit $u \in E$, an arbitrary vector $x \in E$ is an order unit of $C$ if and only if
$x$ lies in the same Birkhoff–Thompson part of $C$ as $u$, and if and only if $x \in C$ and $x$
cone-dominates $u$ relative to $C$.

This module establishes:

1. **Mutual part equivalence and cone-dominance characterizations of order units**:
   `PaperLib.PointedCone.IsOrderUnit.dominates`, `PaperLib.PointedCone.IsOrderUnit.samePart`,
   `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_of_dominates`,
   `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_of_samePart_left`,
   `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_of_samePart_right`,
   `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_samePart`,
   `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_samePart_right`,
   `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_mem_and_dominates`, and the four-way
   equivalence `PaperLib.PointedCone.IsOrderUnit.tfae_isOrderUnit`, together with carrier-set and
   part-subcone identities `PaperLib.PointedCone.IsOrderUnit.setOf_isOrderUnit_eq_setOf_samePart`
   and `PaperLib.PointedCone.IsOrderUnit.coe_partConvexCone_eq_setOf_isOrderUnit`.
2. **The distinguished interior part in $\mathrm{Part}(C)$**:
   `PaperLib.PointedCone.IsOrderUnit.interiorPart`, canonical independence of the chosen order unit
   (`PaperLib.PointedCone.IsOrderUnit.interiorPart_eq`), the membership criterion
   `PaperLib.PointedCone.IsOrderUnit.toPart_eq_interiorPart_iff`, separation from the apex part on
   salient cones over nontrivial modules
   (`PaperLib.PointedCone.IsOrderUnit.interiorPart_ne_toPart_zero`,
   `PaperLib.PointedCone.IsOrderUnit.nontrivial_part_of_salient`), and functoriality under
   surjective cone-preserving linear maps
   (`PaperLib.PointedCone.IsOrderUnit.part_map_interiorPart`).
3. **Concrete non-degeneracy witnesses on $\mathbb{Q} \times \mathbb{Q}$**: exact characterization
   of the order units (and hence the interior Birkhoff–Thompson part) of the standard quadrant cone
   $\mathbb{Q}_{\ge 0} \times \mathbb{Q}_{\ge 0}$ as the open first quadrant
   $\{(x, y) \in \mathbb{Q} \times \mathbb{Q} \mid 0 < x \land 0 < y\}$
   (`PaperLib.PointedCone.isOrderUnit_prod_positive_rat_iff`,
   `PaperLib.PointedCone.setOf_isOrderUnit_prod_positive_rat`).

## Main declarations

- `PaperLib.PointedCone.IsOrderUnit.dominates`: every order unit of $C$ cone-dominates every
  ambient vector relative to $C$.
- `PaperLib.PointedCone.IsOrderUnit.samePart`: any two order units of $C$ lie in the same
  Birkhoff–Thompson part of $C$.
- `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_of_dominates`,
  `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_of_samePart_left`,
  `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_of_samePart_right`: transfer of the order-unit
  property across cone dominance and Birkhoff–Thompson part equivalence.
- `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_samePart`,
  `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_samePart_right`,
  `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_mem_and_dominates`,
  `PaperLib.PointedCone.IsOrderUnit.tfae_isOrderUnit`: exact part and cone-dominance equivalences
  for order units.
- `PaperLib.PointedCone.IsOrderUnit.setOf_isOrderUnit_eq_setOf_samePart`,
  `PaperLib.PointedCone.IsOrderUnit.coe_partConvexCone_eq_setOf_isOrderUnit`: set-level and
  convex-subcone identifications of the set of order units with the Birkhoff–Thompson part of an
  order unit.
- `PaperLib.PointedCone.IsOrderUnit.interiorPart`,
  `PaperLib.PointedCone.IsOrderUnit.interiorPart_eq`,
  `PaperLib.PointedCone.IsOrderUnit.toPart_eq_interiorPart_iff`,
  `PaperLib.PointedCone.IsOrderUnit.interiorPart_eq_toPart_iff`: canonical interior part in
  `Part C` and its representative characterizations.
- `PaperLib.PointedCone.IsOrderUnit.interiorPart_ne_toPart_zero`,
  `PaperLib.PointedCone.IsOrderUnit.nontrivial_part_of_salient`: separation of the interior part
  from the apex part `toPart C 0` and nontriviality of `Part C` for salient cones over nontrivial
  modules.
- `PaperLib.PointedCone.IsOrderUnit.part_map_interiorPart`: functoriality of `interiorPart` along
  surjective cone-monotone linear maps.
- `PaperLib.PointedCone.isOrderUnit_positive_iff`,
  `PaperLib.PointedCone.isOrderUnit_prod_positive_rat_iff`,
  `PaperLib.PointedCone.setOf_isOrderUnit_prod_positive_rat`: characterization of order units of
  `PointedCone.positive R R` over linearly ordered fields and of the standard quadrant cone on
  `ℚ × ℚ`.
-/

public section

namespace PaperLib.PointedCone

section OrderedRing

variable {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over an ordered ring $R$, every order unit $u$ of a pointed cone $C$ cone-dominates every
ambient vector $x \in E$ relative to $C$. -/
theorem IsOrderUnit.dominates {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) :
    Dominates C u x :=
  (dominates_iff C u x).mpr (hu.exists_nonneg_smul_sub_mem x)

/-- Upward cone-dominance transfer of order units: over an ordered ring $R$, if $u$ is an order
unit of $C$, $x \in C$, and $x$ cone-dominates $u$ relative to $C$, then $x$ is an order unit of
$C$. -/
theorem IsOrderUnit.isOrderUnit_of_dominates {C : PointedCone R E} {u x : E}
    (hu : IsOrderUnit C u) (hxC : x ∈ C) (hdom : Dominates C x u) :
    IsOrderUnit C x :=
  (isOrderUnit_iff C x).mpr
    ⟨hxC, fun z ↦ (dominates_iff C x z).mp (hdom.trans (hu.dominates z))⟩

/-- Over an ordered ring $R$, given an order unit $u$ of $C$, an element $x \in E$ is an order
unit of $C$ if and only if $x \in C$ and $x$ cone-dominates $u$ relative to $C$. -/
theorem IsOrderUnit.isOrderUnit_iff_mem_and_dominates {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) :
    IsOrderUnit C x ↔ x ∈ C ∧ Dominates C x u :=
  ⟨fun hx ↦ ⟨hx.mem, hx.dominates u⟩,
   fun ⟨hxC, hdom⟩ ↦ hu.isOrderUnit_of_dominates hxC hdom⟩

end OrderedRing

section StrictOrderedRing

variable {R E F : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Any two order units of a pointed cone $C$ over a strictly ordered ring $R$ lie in the same
Birkhoff–Thompson part of $C$. -/
theorem IsOrderUnit.samePart {C : PointedCone R E} {u v : E}
    (hu : IsOrderUnit C u) (hv : IsOrderUnit C v) :
    SamePart C u v := by
  rw [samePart_iff]
  obtain ⟨r₁, hr₁, h₁⟩ := hu.exists_nonneg_smul_sub_mem v
  obtain ⟨r₂, hr₂, h₂⟩ := hv.exists_nonneg_smul_sub_mem u
  have ha : 0 < r₂ + 1 := add_pos_of_nonneg_of_pos hr₂ zero_lt_one
  have hb : 0 < r₁ + 1 := add_pos_of_nonneg_of_pos hr₁ zero_lt_one
  refine ⟨hu.mem, hv.mem, r₂ + 1, r₁ + 1, ha, hb, ?_, ?_⟩
  · have hbu : (r₁ + 1) • u - v = (r₁ • u - v) + u := by
      rw [add_smul, one_smul]
      abel
    rw [hbu]
    exact C.add_mem h₁ hu.mem
  · have hav : (r₂ + 1) • v - u = (r₂ • v - u) + v := by
      rw [add_smul, one_smul]
      abel
    rw [hav]
    exact C.add_mem h₂ hv.mem

/-- If $u$ is an order unit of $C$ and $x$ lies in the same Birkhoff–Thompson part of $C$ as $u$
(`SamePart C x u`), then $x$ is an order unit of $C$. -/
theorem IsOrderUnit.isOrderUnit_of_samePart_left {C : PointedCone R E} {u x : E}
    (hu : IsOrderUnit C u) (hx : SamePart C x u) :
    IsOrderUnit C x :=
  hu.isOrderUnit_of_dominates hx.left_mem hx.dominates

/-- If $u$ is an order unit of $C$ and $u$ lies in the same Birkhoff–Thompson part of $C$ as $x$
(`SamePart C u x`), then $x$ is an order unit of $C$. -/
theorem IsOrderUnit.isOrderUnit_of_samePart_right {C : PointedCone R E} {u x : E}
    (hu : IsOrderUnit C u) (hx : SamePart C u x) :
    IsOrderUnit C x :=
  hu.isOrderUnit_of_samePart_left hx.symm

/-- Given an order unit $u$ of $C$, an element $x \in E$ is an order unit of $C$ if and only if $x$
lies in the same Birkhoff–Thompson part of $C$ as $u$ (`SamePart C x u`). -/
theorem IsOrderUnit.isOrderUnit_iff_samePart {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) :
    IsOrderUnit C x ↔ SamePart C x u :=
  ⟨fun hx ↦ hx.samePart hu, hu.isOrderUnit_of_samePart_left⟩

/-- Symmetric form of `PaperLib.PointedCone.IsOrderUnit.isOrderUnit_iff_samePart`: given an order
unit $u$ of $C$, $x \in E$ is an order unit of $C$ if and only if `SamePart C u x`. -/
theorem IsOrderUnit.isOrderUnit_iff_samePart_right {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) :
    IsOrderUnit C x ↔ SamePart C u x :=
  (hu.isOrderUnit_iff_samePart x).trans samePart_comm

/-- Four-way equivalence characterizing order units of $C$ relative to a fixed order unit $u$:
being an order unit, lying in the same Birkhoff–Thompson part as $u$ (in either argument order),
and belonging to $C$ while cone-dominating $u$. -/
theorem IsOrderUnit.tfae_isOrderUnit {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : E) :
    List.TFAE [IsOrderUnit C x, SamePart C x u, SamePart C u x, x ∈ C ∧ Dominates C x u] := by
  refine List.tfae_of_forall (b := IsOrderUnit C x) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (hu.isOrderUnit_iff_samePart x).symm
  · exact (hu.isOrderUnit_iff_samePart_right x).symm
  · exact (hu.isOrderUnit_iff_mem_and_dominates x).symm

/-- The set of all order units of $C$ coincides with the Birkhoff–Thompson part of any chosen order
unit $u$ of $C$. -/
theorem IsOrderUnit.setOf_isOrderUnit_eq_setOf_samePart {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) :
    {x : E | IsOrderUnit C x} = {x : E | SamePart C u x} := by
  ext x
  exact hu.isOrderUnit_iff_samePart_right x

/-- The distinguished *interior Birkhoff–Thompson part* in `Part C` determined by an order unit $u$
of $C$. -/
@[expose]
def IsOrderUnit.interiorPart {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) : Part C :=
  toPart C ⟨u, hu.mem⟩

/-- Definitional equality for `PaperLib.PointedCone.IsOrderUnit.interiorPart`. -/
theorem IsOrderUnit.interiorPart_def {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) :
    hu.interiorPart = toPart C ⟨u, hu.mem⟩ :=
  rfl

/-- Canonical uniqueness of the interior Birkhoff–Thompson part: any two order units $u, v$ of $C$
determine the exact same element of `Part C`. -/
theorem IsOrderUnit.interiorPart_eq {C : PointedCone R E} {u v : E}
    (hu : IsOrderUnit C u) (hv : IsOrderUnit C v) :
    hu.interiorPart = hv.interiorPart := by
  rw [IsOrderUnit.interiorPart_def, IsOrderUnit.interiorPart_def, toPart_eq_iff]
  exact hu.samePart hv

/-- A cone element `x : C` projects to the interior part `hu.interiorPart` in `Part C` if and only
if `(x : E)` is an order unit of $C$. -/
@[simp, grind =]
theorem IsOrderUnit.toPart_eq_interiorPart_iff {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : C) :
    toPart C x = hu.interiorPart ↔ IsOrderUnit C (x : E) := by
  rw [IsOrderUnit.interiorPart_def, toPart_eq_iff, ← hu.isOrderUnit_iff_samePart]

/-- Symmetric form of `PaperLib.PointedCone.IsOrderUnit.toPart_eq_interiorPart_iff`. -/
@[simp]
theorem IsOrderUnit.interiorPart_eq_toPart_iff {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) (x : C) :
    hu.interiorPart = toPart C x ↔ IsOrderUnit C (x : E) := by
  rw [eq_comm, hu.toPart_eq_interiorPart_iff]

/-- Over a nontrivial module $E$, for any salient pointed cone $C$ admitting an order unit $u$, the
interior part `hu.interiorPart` is distinct from the apex part `toPart C 0`. -/
theorem IsOrderUnit.interiorPart_ne_toPart_zero [Nontrivial E] {C : PointedCone R E} {u : E}
    (hC : (C : ConvexCone R E).Salient) (hu : IsOrderUnit C u) :
    hu.interiorPart ≠ toPart C 0 := by
  rw [ne_eq, hu.interiorPart_eq_toPart_iff]
  intro h0
  exact (IsOrderUnit.ne_zero_of_salient hC h0) rfl

/-- Over a nontrivial module $E$, any salient pointed cone $C$ admitting an order unit has at least
two distinct Birkhoff–Thompson parts (the apex part and the interior part). -/
theorem IsOrderUnit.nontrivial_part_of_salient [Nontrivial E] {C : PointedCone R E} {u : E}
    (hC : (C : ConvexCone R E).Salient) (hu : IsOrderUnit C u) :
    Nontrivial (Part C) :=
  ⟨⟨hu.interiorPart, toPart C 0, hu.interiorPart_ne_toPart_zero hC⟩⟩

/-- Functoriality of the interior Birkhoff–Thompson part along surjective cone-preserving linear
maps: if $f : E \to F$ is surjective and satisfies $f(C) \subseteq D$, then `Part.map f` carries
the interior part of $C$ to the interior part of $D$. -/
@[simp]
theorem IsOrderUnit.part_map_interiorPart {C : PointedCone R E} {D : PointedCone R F} {u : E}
    (hu : IsOrderUnit C u) {f : E →ₗ[R] F} (hf : Function.Surjective f) (hCD : C.map f ≤ D) :
    Part.map f hCD hu.interiorPart =
      (hu.map_of_surjective hf fun _ hz ↦
        hCD (_root_.PointedCone.mem_map.mpr ⟨_, hz, rfl⟩)).interiorPart := by
  rw [IsOrderUnit.interiorPart_def, Part.map_toPart, IsOrderUnit.interiorPart_def]

end StrictOrderedRing

section LinearOrderedField

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a linearly ordered field $R$, the carrier set of the Birkhoff–Thompson part subcone
`partConvexCone C u` generated by an order unit $u$ coincides with the set of all order units of
$C$. -/
theorem IsOrderUnit.coe_partConvexCone_eq_setOf_isOrderUnit {C : PointedCone R E} {u : E}
    (hu : IsOrderUnit C u) :
    (partConvexCone C u : Set E) = {x : E | IsOrderUnit C x} := by
  rw [coe_partConvexCone, hu.setOf_isOrderUnit_eq_setOf_samePart]

/-- Over a linearly ordered field $R$, an element $r \in R$ is an order unit of the standard
positive cone `PointedCone.positive R R` if and only if $0 < r$. -/
theorem isOrderUnit_positive_iff {r : R} :
    IsOrderUnit (_root_.PointedCone.positive R R) r ↔ 0 < r := by
  constructor
  · intro hr
    have hle : 0 ≤ r := (_root_.PointedCone.mem_positive R R).mp hr.mem
    have hne : r ≠ 0 := by
      rintro rfl
      have htop : _root_.PointedCone.positive R R = ⊤ := (isOrderUnit_zero_iff _).mp hr
      have hneg : (-1 : R) ∈ _root_.PointedCone.positive R R := by simp [htop]
      have hneg' : (0 : R) ≤ -1 := (_root_.PointedCone.mem_positive R R).mp hneg
      exact not_le_of_gt (neg_neg_of_pos zero_lt_one) hneg'
    exact lt_of_le_of_ne hle hne.symm
  · intro hr
    have h1 : IsOrderUnit (_root_.PointedCone.positive R R) (1 : R) := by
      rw [isOrderUnit_iff]
      refine ⟨by simp, fun x ↦ ⟨max x 0, le_max_right x 0, ?_⟩⟩
      simp only [_root_.PointedCone.mem_positive, smul_eq_mul, mul_one, sub_nonneg]
      exact le_max_left x 0
    simpa using
      (isOrderUnit_smul_iff_of_pos (C := _root_.PointedCone.positive R R) hr (u := (1 : R))).mpr
        h1

end LinearOrderedField

section QuadrantWitnessesRat

/-- On $\mathbb{Q} \times \mathbb{Q}$, a pair $p = (p_1, p_2)$ is an order unit of the standard
quadrant cone $\mathbb{Q}_{\ge 0} \times \mathbb{Q}_{\ge 0}$ if and only if $0 < p_1$ and
$0 < p_2$. -/
theorem isOrderUnit_prod_positive_rat_iff {p : ℚ × ℚ} :
    IsOrderUnit ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ)) p ↔
      0 < p.1 ∧ 0 < p.2 := by
  rw [isOrderUnit_prod_iff, isOrderUnit_positive_iff, isOrderUnit_positive_iff]

/-- The set of order units (equivalently, the interior Birkhoff–Thompson part) of the standard
quadrant cone $\mathbb{Q}_{\ge 0} \times \mathbb{Q}_{\ge 0}$ is the open first quadrant
$\{p \in \mathbb{Q} \times \mathbb{Q} \mid 0 < p_1 \land 0 < p_2\}$. -/
theorem setOf_isOrderUnit_prod_positive_rat :
    {p : ℚ × ℚ |
        IsOrderUnit ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ)) p} =
      {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2} := by
  ext p
  exact isOrderUnit_prod_positive_rat_iff

end QuadrantWitnessesRat

end PaperLib.PointedCone
