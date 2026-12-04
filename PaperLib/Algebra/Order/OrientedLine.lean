module

public import PaperLib.Algebra.Order.InteriorPart
public import PaperLib.Algebra.Order.OrientationPreserving

/-!
# Intrinsic Cone, Order-Unit, Archimedean, and Part Structure of an Oriented Line

On a vector space $E$ over a linearly ordered field $R$ equipped with an orientation
$\omega \in \mathcal{O}_R(E, \iota)$ indexed by a singleton type $\iota$, the positive pointed cone
$C_\omega = \mathrm{positivePointedCone}(\omega) \subseteq E$ synthesizes the orientation,
order-unit, Archimedean, and Birkhoff–Thompson part theories into a canonical two-part geometry:

1. **Order units of $C_\omega$**: an ambient vector $v \in E$ is an order unit of $C_\omega$ if and
   only if $v \in C_\omega$ and $v \ne 0$, and if and only if $v = \beta(*)$ for some singleton
   $\iota$-basis $\beta$ of $E$ with orientation $\omega$. In particular, when $E$ admits a
   singleton $\iota$-basis $b$, $C_\omega$ possesses an order unit and its set of order units is
   $C_\omega \setminus \{0\}$.
2. **Archimedean property**: over an Archimedean linearly ordered field $R$, $C_\omega$ is an
   Archimedean pointed cone in $E$.
3. **Two-part Birkhoff–Thompson stratification**: relative to any singleton $\iota$-basis $\beta$ of
   $E$ with $\mathrm{ori}(\beta) = \omega$, every $x \in C_\omega$ is exclusively either $0$ or in
   the same Birkhoff–Thompson part of $C_\omega$ as $\beta(*)$; the part quotient
   $\mathrm{Part}(C_\omega)$ is explicitly equivalent to `Bool` (independently of the chosen
   positively oriented basis $\beta$) and, whenever $E$ admits a singleton $\iota$-basis $b$, has
   cardinality $\mathrm{Nat.card}(\mathrm{Part}(C_\omega)) = 2$.
4. **Canonical oriented line over $\mathbb{Q}$**: for the singleton basis on $E = \mathbb{Q}$
   indexed by `Fin 1`, the positive pointed cone coincides with $\mathbb{Q}_{\ge 0}$, exhibiting
   concrete positive and negative non-degeneracy witnesses for cone membership, order units,
   Birkhoff–Thompson part equivalence, and the two-element quotient $\mathrm{Part}(C_\omega)$.

## Main declarations

- `PaperLib.Orientation.isOrderUnit_positivePointedCone_basis_apply`,
  `PaperLib.Orientation.isOrderUnit_positivePointedCone_orientation_apply`: the unique vector of a
  singleton basis with orientation `o` is an order unit of `positivePointedCone o`.
- `PaperLib.Orientation.isOrderUnit_positivePointedCone_iff_mem_and_ne_zero`,
  `PaperLib.Orientation.isOrderUnit_positivePointedCone_iff_exists_basis`,
  `PaperLib.Orientation.tfae_isOrderUnit_positivePointedCone`,
  `PaperLib.Orientation.setOf_isOrderUnit_positivePointedCone`,
  `PaperLib.Orientation.exists_isOrderUnit_positivePointedCone`: full equivalences, carrier-set
  identity, and existence for order units of `positivePointedCone o`.
- `PaperLib.Orientation.isArchimedean_positivePointedCone`: Archimedean property of
  `positivePointedCone o` over Archimedean linearly ordered fields.
- `PaperLib.Orientation.samePart_positivePointedCone_basis_iff`,
  `PaperLib.Orientation.samePart_positivePointedCone_orientation_iff`,
  `PaperLib.Orientation.eq_zero_or_samePart_of_mem_positivePointedCone`,
  `PaperLib.Orientation.not_eq_zero_and_samePart_positivePointedCone`: exhaustive and mutually
  exclusive two-part dichotomy on `positivePointedCone o`.
- `PaperLib.Orientation.eq_toPart_zero_or_eq_interiorPart_of_positivePointedCone`,
  `PaperLib.Orientation.positivePointedConePartEquivBool`,
  `PaperLib.Orientation.positivePointedConePartEquivBool_eq`: explicit canonical equivalence
  `PaperLib.PointedCone.Part (positivePointedCone o) ≃ Bool` and its independence of the chosen
  positively oriented basis.
- `PaperLib.Orientation.instFinitePartPositivePointedCone`,
  `PaperLib.Orientation.nontrivial_part_positivePointedCone`,
  `PaperLib.Orientation.natCard_part_positivePointedCone`: finiteness, nontriviality, and exact
  cardinality `Nat.card (PaperLib.PointedCone.Part (positivePointedCone o)) = 2` for an oriented
  line.
- `PaperLib.Orientation.positivePointedCone_eq_positive_of_singleton`,
  `PaperLib.Orientation.positivePointedCone_singleton_orientation`,
  `PaperLib.Orientation.isOrderUnit_positivePointedCone_singleton_rat_one`,
  `PaperLib.Orientation.not_isOrderUnit_positivePointedCone_singleton_rat_zero`,
  `PaperLib.Orientation.not_mem_positivePointedCone_singleton_rat_neg_one`,
  `PaperLib.Orientation.samePart_positivePointedCone_singleton_rat_two_one`,
  `PaperLib.Orientation.natCard_part_positivePointedCone_singleton_rat`,
  `PaperLib.Orientation.toPart_zero_ne_interiorPart_singleton_rat`: canonical identification on `R`
  and concrete positive/negative separation witnesses over `ℚ`.
-/

public section

namespace PaperLib.Orientation

open PaperLib.PointedCone

/-! ### 1. Order units of the positive pointed cone of an oriented line -/

section OrderUnits

variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Unique ι]

private lemma nontrivial_of_orientation (o : _root_.Orientation R E ι) : Nontrivial E := by
  induction o using Module.Ray.ind with | h f hf =>
  obtain ⟨m, hm⟩ := DFunLike.ne_iff.mp hf
  refine ⟨⟨m default, 0, fun h0 ↦ hm ?_⟩⟩
  exact f.map_coord_zero default h0

/-- For any singleton `ι`-basis `β` of `E` with orientation `o`, its basis vector `β default` is an
order unit of `positivePointedCone o`. -/
theorem isOrderUnit_positivePointedCone_basis_apply {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    IsOrderUnit (positivePointedCone o) (β default) := by
  rw [isOrderUnit_iff]
  refine ⟨mem_positivePointedCone_iff.mpr (Or.inr ⟨β, rfl, hβ⟩), fun x ↦ ?_⟩
  rcases mem_positivePointedCone_or_neg β o x with hx | hnx
  · rw [positivePointedCone_eq_hull_of_orientation_eq β hβ,
      _root_.PointedCone.mem_hull_singleton] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r, hr, by simp⟩
  · exact ⟨0, le_rfl, by simpa using hnx⟩

/-- For any singleton `ι`-basis `β` of `E`, its basis vector `β default` is an order unit of
`positivePointedCone β.orientation`. -/
@[simp]
theorem isOrderUnit_positivePointedCone_orientation_apply (β : Module.Basis ι R E) :
    IsOrderUnit (positivePointedCone β.orientation) (β default) :=
  isOrderUnit_positivePointedCone_basis_apply β rfl

/-- An ambient vector `v ∈ E` is an order unit of `positivePointedCone o` if and only if
`v ∈ positivePointedCone o` and `v ≠ 0`. -/
theorem isOrderUnit_positivePointedCone_iff_mem_and_ne_zero (o : _root_.Orientation R E ι)
    (v : E) :
    IsOrderUnit (positivePointedCone o) v ↔ v ∈ positivePointedCone o ∧ v ≠ 0 := by
  have : Nontrivial E := nontrivial_of_orientation o
  refine ⟨fun hv ↦ ⟨hv.mem, hv.ne_zero_of_salient (salient_positivePointedCone o)⟩, ?_⟩
  rintro ⟨hv, hne⟩
  rcases mem_positivePointedCone_iff.mp hv with rfl | ⟨β, rfl, hβ⟩
  · exact absurd rfl hne
  · exact isOrderUnit_positivePointedCone_basis_apply β hβ

/-- An ambient vector `v ∈ E` is an order unit of `positivePointedCone o` if and only if `v` is the
basis vector `β default` of some singleton `ι`-basis `β` of `E` with orientation `o`. -/
@[grind =]
theorem isOrderUnit_positivePointedCone_iff_exists_basis (o : _root_.Orientation R E ι) (v : E) :
    IsOrderUnit (positivePointedCone o) v ↔
      ∃ β : Module.Basis ι R E, β default = v ∧ β.orientation = o := by
  rw [isOrderUnit_positivePointedCone_iff_mem_and_ne_zero, mem_positivePointedCone_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | hβ, hne⟩
    · exact absurd rfl hne
    · exact hβ
  · rintro ⟨β, rfl, hβ⟩
    exact ⟨Or.inr ⟨β, rfl, hβ⟩, β.ne_zero default⟩

/-- Three-way equivalence characterizing order units of `positivePointedCone o`: being an order
unit, belonging to `positivePointedCone o \ {0}`, and arising as `β default` for a singleton
`ι`-basis `β` of `E` with orientation `o`. -/
theorem tfae_isOrderUnit_positivePointedCone (o : _root_.Orientation R E ι) (v : E) :
    List.TFAE
      [IsOrderUnit (positivePointedCone o) v,
       v ∈ positivePointedCone o ∧ v ≠ 0,
       ∃ β : Module.Basis ι R E, β default = v ∧ β.orientation = o] := by
  refine List.tfae_of_forall (b := IsOrderUnit (positivePointedCone o) v) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isOrderUnit_positivePointedCone_iff_mem_and_ne_zero o v).symm
  · exact (isOrderUnit_positivePointedCone_iff_exists_basis o v).symm

/-- The set of order units of `positivePointedCone o` equals the punctured cone
`(positivePointedCone o : Set E) \ {0}`. -/
theorem setOf_isOrderUnit_positivePointedCone (o : _root_.Orientation R E ι) :
    {v : E | IsOrderUnit (positivePointedCone o) v} = (positivePointedCone o : Set E) \ {0} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  exact isOrderUnit_positivePointedCone_iff_mem_and_ne_zero o v

/-- On an `R`-vector space `E` admitting a singleton `ι`-basis `b`, the positive pointed cone
`positivePointedCone o` admits an order unit. -/
theorem exists_isOrderUnit_positivePointedCone (b : Module.Basis ι R E)
    (o : _root_.Orientation R E ι) :
    ∃ v : E, IsOrderUnit (positivePointedCone o) v :=
  ⟨(b.adjustToOrientation o) default,
   isOrderUnit_positivePointedCone_basis_apply
     (b.adjustToOrientation o) (b.orientation_adjustToOrientation o)⟩

end OrderUnits

/-! ### 2. Archimedean property of the positive pointed cone -/

section Archimedean

variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup E] [Module R E] [Unique ι]

/-- Over an Archimedean linearly ordered field `R`, the positive pointed cone
`positivePointedCone o` of any singleton-indexed orientation `o` is Archimedean. -/
@[simp]
theorem isArchimedean_positivePointedCone (o : _root_.Orientation R E ι) :
    IsArchimedean (positivePointedCone o) := by
  rcases Classical.em (∃ β : Module.Basis ι R E, β.orientation = o) with ⟨β, hβ⟩ | h
  · have hu : IsOrderUnit (positivePointedCone o) (β default) :=
      isOrderUnit_positivePointedCone_basis_apply β hβ
    rw [isArchimedean_iff_forall_pos_smul_mem hu]
    intro x hx
    let s : R := β.repr x default
    have hsx : s • β default = x := by
      simpa [s] using β.sum_repr x
    rcases le_or_gt 0 s with hs | hs
    · rw [← hsx]
      exact (positivePointedCone o).smul_mem hs hu.mem
    · exfalso
      have hε : 0 < -s / 2 := div_pos (neg_pos.mpr hs) zero_lt_two
      have hpos : (s / 2) • β default ∈ positivePointedCone o := by
        have hmem : x + (-s / 2) • β default ∈ positivePointedCone o := hx (-s / 2) hε
        have heq : x + (-s / 2) • β default = (s / 2) • β default := by
          rw [← hsx, ← add_smul]
          congr 1
          ring
        rwa [heq] at hmem
      have hneg : -((s / 2) • β default) ∈ positivePointedCone o := by
        have heq : -((s / 2) • β default) = (-s / 2) • β default := by
          rw [← neg_smul, neg_div]
        rw [heq]
        exact (positivePointedCone o).smul_mem hε.le hu.mem
      have hne : (s / 2) • β default ≠ 0 :=
        smul_ne_zero (div_ne_zero hs.ne two_ne_zero) (β.ne_zero default)
      exact salient_positivePointedCone o _ hpos hne hneg
  · have hbot : positivePointedCone o = ⊥ := by
      ext v
      rw [mem_positivePointedCone_iff, Submodule.mem_bot]
      refine ⟨?_, fun hv ↦ Or.inl hv⟩
      rintro (rfl | ⟨β, _, hβ⟩)
      · rfl
      · exact absurd ⟨β, hβ⟩ h
    rw [hbot]
    exact isArchimedean_bot

end Archimedean

/-! ### 3. Two-part Birkhoff–Thompson stratification of an oriented line -/

section TwoPartStratification

variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Unique ι]

/-- Given a singleton `ι`-basis `β` with orientation `o`, a vector `x ∈ E` lies in the same
Birkhoff–Thompson part of `positivePointedCone o` as `β default` if and only if
`x ∈ positivePointedCone o` and `x ≠ 0`. -/
@[grind =]
theorem samePart_positivePointedCone_basis_iff {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) (x : E) :
    SamePart (positivePointedCone o) x (β default) ↔ x ∈ positivePointedCone o ∧ x ≠ 0 := by
  rw [← (isOrderUnit_positivePointedCone_basis_apply β hβ).isOrderUnit_iff_samePart,
    isOrderUnit_positivePointedCone_iff_mem_and_ne_zero]

/-- For any singleton `ι`-basis `β` of `E`, a vector `x ∈ E` lies in the same Birkhoff–Thompson
part of `positivePointedCone β.orientation` as `β default` if and only if `x` is `β' default` for
some singleton `ι`-basis `β'` with the same orientation as `β`. -/
@[grind =]
theorem samePart_positivePointedCone_orientation_iff (β : Module.Basis ι R E) (x : E) :
    SamePart (positivePointedCone β.orientation) x (β default) ↔
      ∃ β' : Module.Basis ι R E, β' default = x ∧ β'.orientation = β.orientation := by
  rw [← (isOrderUnit_positivePointedCone_orientation_apply β).isOrderUnit_iff_samePart,
    isOrderUnit_positivePointedCone_iff_exists_basis]

/-- Zero never lies in the same Birkhoff–Thompson part of `positivePointedCone o` as `β default`.
-/
theorem not_samePart_positivePointedCone_zero_left (o : _root_.Orientation R E ι)
    (β : Module.Basis ι R E) :
    ¬ SamePart (positivePointedCone o) 0 (β default) := by
  rw [samePart_zero_left_iff_eq_zero (salient_positivePointedCone o)]
  exact β.ne_zero default

/-- `β default` never lies in the same Birkhoff–Thompson part of `positivePointedCone o` as `0`. -/
theorem not_samePart_positivePointedCone_zero_right (o : _root_.Orientation R E ι)
    (β : Module.Basis ι R E) :
    ¬ SamePart (positivePointedCone o) (β default) 0 := by
  rw [samePart_zero_right_iff_eq_zero (salient_positivePointedCone o)]
  exact β.ne_zero default

/-- Mutual exclusivity of the apex `{0}` and the Birkhoff–Thompson part of `β default` in
`positivePointedCone o`. -/
theorem not_eq_zero_and_samePart_positivePointedCone (o : _root_.Orientation R E ι)
    (β : Module.Basis ι R E) (x : E) :
    ¬ (x = 0 ∧ SamePart (positivePointedCone o) x (β default)) := by
  rintro ⟨rfl, hsp⟩
  exact not_samePart_positivePointedCone_zero_left o β hsp

/-- Two-part cone dichotomy: given a singleton `ι`-basis `β` with orientation `o`, every element
`x ∈ positivePointedCone o` either equals `0` or lies in the same Birkhoff–Thompson part of
`positivePointedCone o` as `β default`. -/
theorem eq_zero_or_samePart_of_mem_positivePointedCone {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) {x : E}
    (hx : x ∈ positivePointedCone o) :
    x = 0 ∨ SamePart (positivePointedCone o) x (β default) := by
  rcases eq_or_ne x 0 with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr ((samePart_positivePointedCone_basis_iff β hβ x).mpr ⟨hx, hne⟩)

/-- Exhaustive two-element classification of `PointedCone.Part (positivePointedCone o)`: given a
singleton `ι`-basis `β` with orientation `o`, every Birkhoff–Thompson part of
`positivePointedCone o` is either the apex part `toPart (positivePointedCone o) 0` or the interior
part determined by `β default`. -/
theorem eq_toPart_zero_or_eq_interiorPart_of_positivePointedCone {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o)
    (p : PointedCone.Part (positivePointedCone o)) :
    p = toPart (positivePointedCone o) 0 ∨
      p = (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart := by
  induction p using PointedCone.Part.ind with | toPart x =>
  rcases eq_zero_or_samePart_of_mem_positivePointedCone β hβ x.2 with hx0 | hsp
  · left
    have hx : x = 0 := Subtype.ext hx0
    rw [hx]
  · right
    rw [(isOrderUnit_positivePointedCone_basis_apply β hβ).toPart_eq_interiorPart_iff,
      (isOrderUnit_positivePointedCone_basis_apply β hβ).isOrderUnit_iff_samePart]
    exact hsp

/-- Explicit equivalence `PointedCone.Part (positivePointedCone o) ≃ Bool` sending the apex part
`toPart (positivePointedCone o) 0` to `false` and the interior part
`(isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart` to `true`. -/
@[expose] noncomputable def positivePointedConePartEquivBool {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    PointedCone.Part (positivePointedCone o) ≃ Bool where
  toFun p :=
    @decide (p = (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart)
      (Classical.propDecidable _)
  invFun b :=
    cond b (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart
      (toPart (positivePointedCone o) 0)
  left_inv p := by
    have : Nontrivial E := nontrivial_of_orientation o
    have hne :
        toPart (positivePointedCone o) 0 ≠
          (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart :=
      ((isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart_ne_toPart_zero
        (salient_positivePointedCone o)).symm
    rcases eq_toPart_zero_or_eq_interiorPart_of_positivePointedCone β hβ p with rfl | rfl
    · simp [hne]
    · simp
  right_inv b := by
    have : Nontrivial E := nontrivial_of_orientation o
    have hne :
        toPart (positivePointedCone o) 0 ≠
          (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart :=
      ((isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart_ne_toPart_zero
        (salient_positivePointedCone o)).symm
    cases b <;> simp [hne]

/-- Definitional forward evaluation of
`PaperLib.Orientation.positivePointedConePartEquivBool`. -/
theorem positivePointedConePartEquivBool_def {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o)
    (p : PointedCone.Part (positivePointedCone o)) :
    positivePointedConePartEquivBool β hβ p =
      @decide (p = (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart)
        (Classical.propDecidable _) :=
  rfl

/-- `positivePointedConePartEquivBool` evaluates to `true` on `p` if and only if `p` is the
interior Birkhoff–Thompson part of `positivePointedCone o`. -/
theorem positivePointedConePartEquivBool_apply_eq_true_iff {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o)
    (p : PointedCone.Part (positivePointedCone o)) :
    positivePointedConePartEquivBool β hβ p = true ↔
      p = (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart := by
  rw [positivePointedConePartEquivBool_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `positivePointedConePartEquivBool` sends the apex part `toPart (positivePointedCone o) 0` to
`false`. -/
@[simp]
theorem positivePointedConePartEquivBool_toPart_zero {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    positivePointedConePartEquivBool β hβ (toPart (positivePointedCone o) 0) = false := by
  have : Nontrivial E := nontrivial_of_orientation o
  rw [positivePointedConePartEquivBool_def]
  exact @decide_eq_false _ (Classical.propDecidable _)
    ((isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart_ne_toPart_zero
      (salient_positivePointedCone o)).symm

/-- `positivePointedConePartEquivBool` sends the interior part of `positivePointedCone o` to
`true`. -/
@[simp]
theorem positivePointedConePartEquivBool_interiorPart {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    positivePointedConePartEquivBool β hβ
      (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart = true := by
  rw [positivePointedConePartEquivBool_def]
  exact @decide_eq_true _ (Classical.propDecidable _) rfl

/-- The inverse of `positivePointedConePartEquivBool` sends `false` to the apex part
`toPart (positivePointedCone o) 0`. -/
@[simp]
theorem positivePointedConePartEquivBool_symm_false {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    (positivePointedConePartEquivBool β hβ).symm false = toPart (positivePointedCone o) 0 :=
  rfl

/-- The inverse of `positivePointedConePartEquivBool` sends `true` to the interior part
`(isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart`. -/
@[simp]
theorem positivePointedConePartEquivBool_symm_true {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    (positivePointedConePartEquivBool β hβ).symm true =
      (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart :=
  rfl

/-- Explicit formula for `(positivePointedConePartEquivBool β hβ).symm` on `b : Bool`. -/
theorem positivePointedConePartEquivBool_symm_apply {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) (b : Bool) :
    (positivePointedConePartEquivBool β hβ).symm b =
      cond b (isOrderUnit_positivePointedCone_basis_apply β hβ).interiorPart
        (toPart (positivePointedCone o) 0) :=
  rfl

/-- Canonical independence of the chosen positively oriented basis: any two singleton `ι`-bases
`β₁` and `β₂` with orientation `o` induce the exact same equivalence
`PointedCone.Part (positivePointedCone o) ≃ Bool`. -/
theorem positivePointedConePartEquivBool_eq {o : _root_.Orientation R E ι}
    (β₁ β₂ : Module.Basis ι R E) (hβ₁ : β₁.orientation = o) (hβ₂ : β₂.orientation = o) :
    positivePointedConePartEquivBool β₁ hβ₁ = positivePointedConePartEquivBool β₂ hβ₂ := by
  ext p
  rw [Bool.eq_iff_iff, positivePointedConePartEquivBool_apply_eq_true_iff,
    positivePointedConePartEquivBool_apply_eq_true_iff,
    (isOrderUnit_positivePointedCone_basis_apply β₁ hβ₁).interiorPart_eq
      (isOrderUnit_positivePointedCone_basis_apply β₂ hβ₂)]

/-- The Birkhoff–Thompson part quotient `PointedCone.Part (positivePointedCone o)` of any
singleton-indexed orientation `o` is finite. -/
instance instFinitePartPositivePointedCone (o : _root_.Orientation R E ι) :
    Finite (PointedCone.Part (positivePointedCone o)) := by
  rcases Classical.em (∃ β : Module.Basis ι R E, β.orientation = o) with ⟨β, hβ⟩ | h
  · exact Finite.of_equiv Bool (positivePointedConePartEquivBool β hβ).symm
  · let _ : Subsingleton (PointedCone.Part (positivePointedCone o)) := ⟨by
      intro p q
      induction p using PointedCone.Part.ind with | toPart x =>
      induction q using PointedCone.Part.ind with | toPart y =>
      have hx0 : x = 0 := by
        ext
        rcases mem_positivePointedCone_iff.mp x.2 with hx | ⟨β, _, hβ⟩
        · exact hx
        · exact absurd ⟨β, hβ⟩ h
      have hy0 : y = 0 := by
        ext
        rcases mem_positivePointedCone_iff.mp y.2 with hy | ⟨β, _, hβ⟩
        · exact hy
        · exact absurd ⟨β, hβ⟩ h
      rw [hx0, hy0]⟩
    exact Finite.of_subsingleton

/-- On an `R`-vector space `E` admitting a singleton `ι`-basis `b`, the Birkhoff–Thompson part
quotient `PointedCone.Part (positivePointedCone o)` is nontrivial. -/
theorem nontrivial_part_positivePointedCone (b : Module.Basis ι R E)
    (o : _root_.Orientation R E ι) :
    Nontrivial (PointedCone.Part (positivePointedCone o)) := by
  have : Nontrivial E := nontrivial_of_orientation o
  obtain ⟨u, hu⟩ := exists_isOrderUnit_positivePointedCone b o
  exact hu.nontrivial_part_of_salient (salient_positivePointedCone o)

/-- On an `R`-vector space `E` admitting a singleton `ι`-basis `b`, the Birkhoff–Thompson part
quotient `PointedCone.Part (positivePointedCone o)` has cardinality `2`. -/
theorem natCard_part_positivePointedCone (b : Module.Basis ι R E)
    (o : _root_.Orientation R E ι) :
    Nat.card (PointedCone.Part (positivePointedCone o)) = 2 := by
  have hcongr :=
    Nat.card_congr
      (positivePointedConePartEquivBool (b.adjustToOrientation o)
        (b.orientation_adjustToOrientation o))
  simpa using hcongr

end TwoPartStratification

/-! ### 4. Canonical oriented line on `R` and concrete separation witnesses over `ℚ` -/

section CanonicalSingletonAndRatWitnesses

/-- For any linearly ordered field `R`, singleton index type `ι`, and orientation `o` equal to
`(Module.Basis.singleton ι R).orientation`, the positive pointed cone `positivePointedCone o` is
`PointedCone.positive R R`. -/
theorem positivePointedCone_eq_positive_of_singleton {ι R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Unique ι] {o : _root_.Orientation R R ι}
    (ho : (Module.Basis.singleton ι R).orientation = o) :
    positivePointedCone o = _root_.PointedCone.positive R R := by
  rw [positivePointedCone_eq_hull_of_orientation_eq (Module.Basis.singleton ι R) ho]
  ext x
  rw [_root_.PointedCone.mem_hull_singleton, _root_.PointedCone.mem_positive,
    Module.Basis.singleton_apply]
  refine ⟨?_, fun hx ↦ ⟨x, hx, by simp⟩⟩
  rintro ⟨r, hr, rfl⟩
  simpa using hr

/-- For any linearly ordered field `R` and singleton index type `ι`, the positive pointed cone of
`(Module.Basis.singleton ι R).orientation` is the standard nonnegative cone
`PointedCone.positive R R`. -/
theorem positivePointedCone_singleton_orientation (ι R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Unique ι] :
    positivePointedCone (Module.Basis.singleton ι R).orientation =
      _root_.PointedCone.positive R R :=
  positivePointedCone_eq_positive_of_singleton rfl

private lemma singleton_fin_one_rat_orientation_eq :
    @Module.Basis.orientation ℚ _ _ _ ℚ _ _ (Fin 1) Unique.fintype
      (fun a b ↦ decidableEq_of_subsingleton a b) (Module.Basis.singleton (Fin 1) ℚ) =
      (Module.Basis.singleton (Fin 1) ℚ).orientation := by
  congr!

private lemma positivePointedCone_singleton_fin_one_rat :
    positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation =
      _root_.PointedCone.positive ℚ ℚ :=
  positivePointedCone_eq_positive_of_singleton singleton_fin_one_rat_orientation_eq

/-- Positive order-unit witness on `ℚ`: `1 : ℚ` is an order unit of the positive pointed cone of
`(Module.Basis.singleton (Fin 1) ℚ).orientation`. -/
theorem isOrderUnit_positivePointedCone_singleton_rat_one :
    IsOrderUnit (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation) (1 : ℚ) := by
  have hu :=
    isOrderUnit_positivePointedCone_basis_apply (Module.Basis.singleton (Fin 1) ℚ)
      singleton_fin_one_rat_orientation_eq
  rwa [Module.Basis.singleton_apply] at hu

/-- Boundary non-tautology witness on `ℚ`: `0 : ℚ` belongs to the positive pointed cone of
`(Module.Basis.singleton (Fin 1) ℚ).orientation` yet is not an order unit. -/
theorem not_isOrderUnit_positivePointedCone_singleton_rat_zero :
    (0 : ℚ) ∈ positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation ∧
      ¬ IsOrderUnit (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation)
          (0 : ℚ) := by
  refine ⟨Submodule.zero_mem _, ?_⟩
  rw [isOrderUnit_positivePointedCone_iff_mem_and_ne_zero]
  rintro ⟨_, hne⟩
  exact hne rfl

/-- Negative half-line separation witness on `ℚ`: `-1 : ℚ` neither belongs to the positive pointed
cone of `(Module.Basis.singleton (Fin 1) ℚ).orientation` nor is an order unit. -/
theorem not_mem_positivePointedCone_singleton_rat_neg_one :
    (-1 : ℚ) ∉ positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation ∧
      ¬ IsOrderUnit (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation)
          (-1 : ℚ) := by
  have hnotmem :
      (-1 : ℚ) ∉ positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation := by
    rw [positivePointedCone_singleton_fin_one_rat, _root_.PointedCone.mem_positive]
    norm_num
  exact ⟨hnotmem, fun hu ↦ hnotmem hu.mem⟩

/-- Positive and negative Birkhoff–Thompson part witnesses on `ℚ`: `2 : ℚ` lies in the same part
of `positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation` as `1 : ℚ`, whereas
`0 : ℚ` does not. -/
theorem samePart_positivePointedCone_singleton_rat_two_one :
    SamePart (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation) (2 : ℚ) (1 : ℚ) ∧
      ¬ SamePart (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation)
          (0 : ℚ) (1 : ℚ) := by
  have h1 : (Module.Basis.singleton (Fin 1) ℚ) default = (1 : ℚ) :=
    Module.Basis.singleton_apply (Fin 1) ℚ default
  refine ⟨?_, ?_⟩
  · rw [← h1, samePart_positivePointedCone_basis_iff (Module.Basis.singleton (Fin 1) ℚ)
        singleton_fin_one_rat_orientation_eq,
      positivePointedCone_singleton_fin_one_rat, _root_.PointedCone.mem_positive]
    norm_num
  · rw [← h1]
    exact not_samePart_positivePointedCone_zero_left
      (Module.Basis.singleton (Fin 1) ℚ).orientation (Module.Basis.singleton (Fin 1) ℚ)

/-- Concrete cardinality witness on `ℚ`: the Birkhoff–Thompson part quotient of
`positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation` has cardinality `2`. -/
theorem natCard_part_positivePointedCone_singleton_rat :
    Nat.card
      (PointedCone.Part (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation)) =
        2 :=
  natCard_part_positivePointedCone (Module.Basis.singleton (Fin 1) ℚ)
    (Module.Basis.singleton (Fin 1) ℚ).orientation

/-- Explicit distinctness and exhaustion of the apex part and positive interior part in
`PointedCone.Part (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation)`. -/
theorem toPart_zero_ne_interiorPart_singleton_rat :
    toPart (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation) 0 ≠
        isOrderUnit_positivePointedCone_singleton_rat_one.interiorPart ∧
      ∀ p : PointedCone.Part (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation),
        p = toPart (positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation) 0 ∨
          p = isOrderUnit_positivePointedCone_singleton_rat_one.interiorPart := by
  have hpart :
      isOrderUnit_positivePointedCone_singleton_rat_one.interiorPart =
        (isOrderUnit_positivePointedCone_basis_apply
          (Module.Basis.singleton (Fin 1) ℚ) singleton_fin_one_rat_orientation_eq).interiorPart :=
    isOrderUnit_positivePointedCone_singleton_rat_one.interiorPart_eq _
  refine ⟨?_, fun p ↦ ?_⟩
  · exact (isOrderUnit_positivePointedCone_singleton_rat_one.interiorPart_ne_toPart_zero
      (salient_positivePointedCone (Module.Basis.singleton (Fin 1) ℚ).orientation)).symm
  · rw [hpart]
    exact eq_toPart_zero_or_eq_interiorPart_of_positivePointedCone
      (Module.Basis.singleton (Fin 1) ℚ) singleton_fin_one_rat_orientation_eq p

end CanonicalSingletonAndRatWitnesses

end PaperLib.Orientation
