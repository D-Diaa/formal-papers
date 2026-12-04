module

public import PaperLib.Order.CompleteLattice.CanonicalExtension

/-!
# Proto-Subordination Algebras and Slanted Algebras

This module develops the general theory of proto-subordination relations on partially ordered sets
and lattices together with their associated slanted algebras on canonical extensions (cf.
Bezhanishvili–Bezhanishvili–Sourabh–Venema 2017, Celani 2020, and De Domenico et al. 2021).

## Main declarations

- `Order.SubordinationRel`, `Order.subordImage`, `Order.subordPreimage`, `Order.subordSetImage`,
  `Order.subordSetPreimage`: direct and inverse images of elements and subsets under a binary
  subordination relation `r : A → A → Prop`.
- `Order.SubordSI`, `Order.SubordWO`, `Order.SubordBot`, `Order.SubordTop`, `Order.SubordAnd`,
  `Order.SubordOr`, `Order.SubordDD`, `Order.SubordUD`, `Order.SubordDense`, `Order.SubordTrans`,
  `Order.SubordCut`, `Order.SubordAntitone`, `Order.SubordS9Forward`, `Order.SubordS9Backward`,
  `Order.SubordS9`, `Order.SubordSL1`, `Order.SubordSL2`, `Order.SubordSL2Dual`,
  `Order.IsSubordinationAlgebra`: relational properties of proto-subordination algebras and their
  lattice equivalences (`Order.subordUD_iff_subordOr`, `Order.subordDD_iff_subordAnd`).
- `Order.SlantedAlgebra`, `Order.SlantedAlgebra.IsTense`, `Order.SlantedAlgebra.IsMonotone`,
  `Order.SlantedAlgebra.IsRegular`, `Order.SlantedAlgebra.IsNormal`,
  `Order.SlantedAlgebra.diamondSigma`, `Order.SlantedAlgebra.boxPi`: slanted algebras on a poset
  `A` with values in a canonical extension `e : A →o L` and their `σ`/`π` canonical extensions.
- `Order.subordDiamond`, `Order.subordBox`, `Order.subordSlantedAlgebra`: slanted modal operators
  induced by a subordination relation, together with their fundamental compactness characterizations
  (`Order.subordDiamond_le_emb_iff`, `Order.emb_le_subordBox_iff`,
  `Order.subordDiamond_sigmaExt_eq`, `Order.subordBox_piExt_eq`).
-/

public section

open Set

universe u v

namespace Order

/-! ### Binary subordination relations and direct/inverse images -/

/-- A binary subordination relation on a carrier `A`. -/
abbrev SubordinationRel (A : Type u) : Type u := A → A → Prop

section Images

variable {A : Type u}

/-- The direct image `r[a] = {b | r a b}` of an element `a : A` under `r`. -/
def subordImage (r : A → A → Prop) (a : A) : Set A := {b | r a b}

/-- The inverse image `r⁻¹[b] = {a | r a b}` of an element `b : A` under `r`. -/
def subordPreimage (r : A → A → Prop) (b : A) : Set A := {a | r a b}

/-- The direct image `r[S] = {b | ∃ a ∈ S, r a b}` of a subset `S : Set A` under `r`. -/
def subordSetImage (r : A → A → Prop) (S : Set A) : Set A := {b | ∃ a ∈ S, r a b}

/-- The inverse image `r⁻¹[S] = {a | ∃ b ∈ S, r a b}` of a subset `S : Set A` under `r`. -/
def subordSetPreimage (r : A → A → Prop) (S : Set A) : Set A := {a | ∃ b ∈ S, r a b}

@[simp]
lemma mem_subordImage_iff {r : A → A → Prop} {a b : A} : b ∈ subordImage r a ↔ r a b := Iff.rfl

@[simp]
lemma mem_subordPreimage_iff {r : A → A → Prop} {a b : A} : a ∈ subordPreimage r b ↔ r a b :=
  Iff.rfl

@[simp]
lemma mem_subordSetImage_iff {r : A → A → Prop} {S : Set A} {b : A} :
    b ∈ subordSetImage r S ↔ ∃ a ∈ S, r a b := Iff.rfl

@[simp]
lemma mem_subordSetPreimage_iff {r : A → A → Prop} {S : Set A} {a : A} :
    a ∈ subordSetPreimage r S ↔ ∃ b ∈ S, r a b := Iff.rfl

end Images

/-! ### Structural properties of proto-subordination relations -/

section Axioms

variable {A : Type u}

/-- Strengthening of the input `(SI)`: `a ≤ b` and `r b x` imply `r a x`. -/
def SubordSI [LE A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b x : A⦄, a ≤ b → r b x → r a x

/-- Weakening of the output `(WO)`: `r b x` and `x ≤ y` imply `r b y`. -/
def SubordWO [LE A] (r : A → A → Prop) : Prop :=
  ∀ ⦃b x y : A⦄, r b x → x ≤ y → r b y

/-- Bottom preservation `(⊥)`: `r ⊥ ⊥`. -/
def SubordBot [Bot A] (r : A → A → Prop) : Prop :=
  r ⊥ ⊥

/-- Top preservation `(⊤)`: `r ⊤ ⊤`. -/
def SubordTop [Top A] (r : A → A → Prop) : Prop :=
  r ⊤ ⊤

/-- Conjunction of outputs `(AND)`: `r a x` and `r a y` imply `r a (x ⊓ y)`. -/
def SubordAnd [Min A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a x y : A⦄, r a x → r a y → r a (x ⊓ y)

/-- Disjunction of inputs `(OR)`: `r a x` and `r b x` imply `r (a ⊔ b) x`. -/
def SubordOr [Max A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b x : A⦄, r a x → r b x → r (a ⊔ b) x

/-- Down-directedness of direct images `(DD)`: `r a x₁` and `r a x₂` imply
`∃ x, r a x ∧ x ≤ x₁ ∧ x ≤ x₂`. -/
def SubordDD [LE A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a x₁ x₂ : A⦄, r a x₁ → r a x₂ → ∃ x : A, r a x ∧ x ≤ x₁ ∧ x ≤ x₂

/-- Up-directedness of inverse images `(UD)`: `r a₁ x` and `r a₂ x` imply
`∃ a, r a x ∧ a₁ ≤ a ∧ a₂ ≤ a`. -/
def SubordUD [LE A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a₁ a₂ x : A⦄, r a₁ x → r a₂ x → ∃ a : A, r a x ∧ a₁ ≤ a ∧ a₂ ≤ a

/-- Interpolation / density `(D)`: `r a c` implies `∃ b, r a b ∧ r b c`. -/
def SubordDense (r : A → A → Prop) : Prop :=
  ∀ ⦃a c : A⦄, r a c → ∃ b : A, r a b ∧ r b c

/-- Transitivity `(T)`: `r a b` and `r b c` imply `r a c`. -/
def SubordTrans (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a b → r b c → r a c

/-- Cumulative transitivity `(CT)`: `r a b` and `r (a ⊓ b) c` imply `r a c`. -/
def SubordCut [Min A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a b → r (a ⊓ b) c → r a c

/-- Contraposition `(S6)` with respect to `neg : A → A`: `r a b` implies `r (neg b) (neg a)`. -/
def SubordAntitone (r : A → A → Prop) (neg : A → A) : Prop :=
  ∀ ⦃a b : A⦄, r a b → r (neg b) (neg a)

/-- Forward axiom `(S9 ⇒)`: `(∃ c, r c b ∧ r x (a ⊔ c))` implies
`∃ a' b', r a' a ∧ r b' b ∧ x ≤ a' ⊔ b'`. -/
def SubordS9Forward [LE A] [Max A] (r : A → A → Prop) : Prop :=
  ∀ ⦃x a b : A⦄, (∃ c : A, r c b ∧ r x (a ⊔ c)) →
    ∃ a' b' : A, r a' a ∧ r b' b ∧ x ≤ a' ⊔ b'

/-- Backward axiom `(S9 ⇐)`: `(∃ a' b', r a' a ∧ r b' b ∧ x ≤ a' ⊔ b')` implies
`∃ c, r c b ∧ r x (a ⊔ c)`. -/
def SubordS9Backward [LE A] [Max A] (r : A → A → Prop) : Prop :=
  ∀ ⦃x a b : A⦄, (∃ a' b' : A, r a' a ∧ r b' b ∧ x ≤ a' ⊔ b') →
    ∃ c : A, r c b ∧ r x (a ⊔ c)

/-- Combined equivalence axiom `(S9)` (`(S9 ⇒)` and `(S9 ⇐)`). -/
def SubordS9 [LE A] [Max A] (r : A → A → Prop) : Prop :=
  SubordS9Forward r ∧ SubordS9Backward r

/-- Join-splitting property `(SL1)`: `r a (b ⊔ c)` implies
`∃ b' c', r b' b ∧ r c' c ∧ r a (b' ⊔ c')`. -/
def SubordSL1 [Max A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a (b ⊔ c) → ∃ b' c' : A, r b' b ∧ r c' c ∧ r a (b' ⊔ c')

/-- Meet-splitting property `(SL2)` in input position: `r (b ⊓ c) a` implies
`∃ b' c', r b' b ∧ r c' c ∧ r (b' ⊓ c') a`. -/
def SubordSL2 [Min A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r (b ⊓ c) a → ∃ b' c' : A, r b' b ∧ r c' c ∧ r (b' ⊓ c') a

/-- Dual meet-splitting property `(SL2')` in output position: `r (a ⊓ b) c` implies
`∃ e f, r a e ∧ r b f ∧ r (e ⊓ f) c`. -/
def SubordSL2Dual [Min A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r (a ⊓ b) c → ∃ e f : A, r a e ∧ r b f ∧ r (e ⊓ f) c

/-- A subordination relation on a bounded lattice satisfies `(SI)`, `(WO)`, `(OR)`, `(AND)`, `(⊥)`,
and `(⊤)`. -/
class IsSubordinationAlgebra [Lattice A] [BoundedOrder A] (r : A → A → Prop) : Prop where
  si : SubordSI r
  wo : SubordWO r
  or : SubordOr r
  and : SubordAnd r
  bot : SubordBot r
  top : SubordTop r

lemma subordSI_iff [LE A] {r : A → A → Prop} :
    SubordSI r ↔ ∀ ⦃a b x : A⦄, a ≤ b → r b x → r a x := Iff.rfl

lemma subordWO_iff [LE A] {r : A → A → Prop} :
    SubordWO r ↔ ∀ ⦃b x y : A⦄, r b x → x ≤ y → r b y := Iff.rfl

lemma subordBot_iff [Bot A] {r : A → A → Prop} :
    SubordBot r ↔ r ⊥ ⊥ := Iff.rfl

lemma subordTop_iff [Top A] {r : A → A → Prop} :
    SubordTop r ↔ r ⊤ ⊤ := Iff.rfl

lemma subordAnd_iff [Min A] {r : A → A → Prop} :
    SubordAnd r ↔ ∀ ⦃a x y : A⦄, r a x → r a y → r a (x ⊓ y) := Iff.rfl

lemma subordOr_iff [Max A] {r : A → A → Prop} :
    SubordOr r ↔ ∀ ⦃a b x : A⦄, r a x → r b x → r (a ⊔ b) x := Iff.rfl

lemma subordDD_iff [LE A] {r : A → A → Prop} :
    SubordDD r ↔ ∀ ⦃a x₁ x₂ : A⦄, r a x₁ → r a x₂ → ∃ x : A, r a x ∧ x ≤ x₁ ∧ x ≤ x₂ := Iff.rfl

lemma subordUD_iff [LE A] {r : A → A → Prop} :
    SubordUD r ↔ ∀ ⦃a₁ a₂ x : A⦄, r a₁ x → r a₂ x → ∃ a : A, r a x ∧ a₁ ≤ a ∧ a₂ ≤ a := Iff.rfl

lemma subordDense_iff {r : A → A → Prop} :
    SubordDense r ↔ ∀ ⦃a c : A⦄, r a c → ∃ b : A, r a b ∧ r b c := Iff.rfl

lemma subordTrans_iff {r : A → A → Prop} :
    SubordTrans r ↔ ∀ ⦃a b c : A⦄, r a b → r b c → r a c := Iff.rfl

lemma subordCut_iff [Min A] {r : A → A → Prop} :
    SubordCut r ↔ ∀ ⦃a b c : A⦄, r a b → r (a ⊓ b) c → r a c := Iff.rfl

lemma subordAntitone_iff {r : A → A → Prop} {neg : A → A} :
    SubordAntitone r neg ↔ ∀ ⦃a b : A⦄, r a b → r (neg b) (neg a) := Iff.rfl

lemma subordS9Forward_iff [LE A] [Max A] {r : A → A → Prop} :
    SubordS9Forward r ↔ ∀ ⦃x a b : A⦄, (∃ c : A, r c b ∧ r x (a ⊔ c)) →
      ∃ a' b' : A, r a' a ∧ r b' b ∧ x ≤ a' ⊔ b' := Iff.rfl

lemma subordS9Backward_iff [LE A] [Max A] {r : A → A → Prop} :
    SubordS9Backward r ↔ ∀ ⦃x a b : A⦄, (∃ a' b' : A, r a' a ∧ r b' b ∧ x ≤ a' ⊔ b') →
      ∃ c : A, r c b ∧ r x (a ⊔ c) := Iff.rfl

lemma subordS9_iff [LE A] [Max A] {r : A → A → Prop} :
    SubordS9 r ↔ SubordS9Forward r ∧ SubordS9Backward r := Iff.rfl

lemma subordSL1_iff [Max A] {r : A → A → Prop} :
    SubordSL1 r ↔ ∀ ⦃a b c : A⦄, r a (b ⊔ c) → ∃ b' c' : A, r b' b ∧ r c' c ∧ r a (b' ⊔ c') :=
  Iff.rfl

lemma subordSL2_iff [Min A] {r : A → A → Prop} :
    SubordSL2 r ↔ ∀ ⦃a b c : A⦄, r (b ⊓ c) a → ∃ b' c' : A, r b' b ∧ r c' c ∧ r (b' ⊓ c') a :=
  Iff.rfl

lemma subordSL2Dual_iff [Min A] {r : A → A → Prop} :
    SubordSL2Dual r ↔ ∀ ⦃a b c : A⦄, r (a ⊓ b) c → ∃ e f : A, r a e ∧ r b f ∧ r (e ⊓ f) c :=
  Iff.rfl

end Axioms

/-! ### Lattice equivalences between `(UD)`/`(OR)` and `(DD)`/`(AND)` -/

section LatticeEquiv

variable {A : Type u}

/-- In a join-semilattice, `(OR)` implies `(UD)`. -/
lemma SubordOr.subordUD [SemilatticeSup A] {r : A → A → Prop} (hor : SubordOr r) :
    SubordUD r :=
  fun _ _ _ ha₁ ha₂ ↦ ⟨_, hor ha₁ ha₂, le_sup_left, le_sup_right⟩

/-- In a meet-semilattice, `(AND)` implies `(DD)`. -/
lemma SubordAnd.subordDD [SemilatticeInf A] {r : A → A → Prop} (hand : SubordAnd r) :
    SubordDD r :=
  fun _ _ _ hx₁ hx₂ ↦ ⟨_, hand hx₁ hx₂, inf_le_left, inf_le_right⟩

/-- Under `(SI)` in a join-semilattice, `(UD)` is equivalent to `(OR)`. -/
theorem subordUD_iff_subordOr [SemilatticeSup A] {r : A → A → Prop} (hsi : SubordSI r) :
    SubordUD r ↔ SubordOr r := by
  refine ⟨fun hud a b x ha hb ↦ ?_, SubordOr.subordUD⟩
  obtain ⟨c, hc, hac, hbc⟩ := hud ha hb
  exact hsi (sup_le hac hbc) hc

/-- Under `(WO)` in a meet-semilattice, `(DD)` is equivalent to `(AND)`. -/
theorem subordDD_iff_subordAnd [SemilatticeInf A] {r : A → A → Prop} (hwo : SubordWO r) :
    SubordDD r ↔ SubordAnd r := by
  refine ⟨fun hdd a x y hx hy ↦ ?_, SubordAnd.subordDD⟩
  obtain ⟨z, hz, hzx, hzy⟩ := hdd hx hy
  exact hwo hz (le_inf hzx hzy)

end LatticeEquiv

/-! ### Slanted algebras and their `σ`/`π` canonical extensions -/

/-- A slanted algebra over a poset `A` relative to a completion `e : A →o L` consists of maps
`diamond, box : A → L` taking values in closed and open elements of `L`, respectively. -/
@[ext]
structure SlantedAlgebra (A : Type u) (L : Type v) [PartialOrder A] [CompleteLattice L]
    (e : A →o L) where
  /-- The possibility-like slanted operator `Diamond : A → L`. -/
  diamond : A → L
  /-- The necessity-like slanted operator `Box : A → L`. -/
  box : A → L
  /-- Every `diamond a` is a closed element of `L`. -/
  isClosedElem_diamond : ∀ a : A, IsClosedElem e (diamond a)
  /-- Every `box a` is an open element of `L`. -/
  isOpenElem_box : ∀ a : A, IsOpenElem e (box a)

namespace SlantedAlgebra

section Defs

variable {A : Type u} {L : Type v} [PartialOrder A] [CompleteLattice L] {e : A →o L}

/-- A slanted algebra is tense if `diamond a ≤ e b ↔ e a ≤ box b` for all `a, b : A`. -/
def IsTense (S : SlantedAlgebra A L e) : Prop :=
  ∀ a b : A, S.diamond a ≤ e b ↔ e a ≤ S.box b

/-- A slanted algebra is monotone if both `diamond` and `box` are monotone. -/
def IsMonotone (S : SlantedAlgebra A L e) : Prop :=
  Monotone S.diamond ∧ Monotone S.box

/-- A slanted algebra on a lattice is regular if `diamond` preserves binary joins and `box`
preserves binary meets. -/
def IsRegular {A : Type u} [Lattice A] {e : A →o L} (S : SlantedAlgebra A L e) : Prop :=
  (∀ a b : A, S.diamond (a ⊔ b) = S.diamond a ⊔ S.diamond b) ∧
  (∀ a b : A, S.box (a ⊓ b) = S.box a ⊓ S.box b)

/-- A slanted algebra on a bounded lattice is normal if it is regular, `diamond ⊥ = ⊥`, and
`box ⊤ = ⊤`. -/
def IsNormal {A : Type u} [Lattice A] [BoundedOrder A] {e : A →o L}
    (S : SlantedAlgebra A L e) : Prop :=
  S.IsRegular ∧ S.diamond ⊥ = ⊥ ∧ S.box ⊤ = ⊤

lemma isTense_iff (S : SlantedAlgebra A L e) :
    S.IsTense ↔ ∀ a b : A, S.diamond a ≤ e b ↔ e a ≤ S.box b := Iff.rfl

lemma isMonotone_iff (S : SlantedAlgebra A L e) :
    S.IsMonotone ↔ Monotone S.diamond ∧ Monotone S.box := Iff.rfl

lemma isRegular_iff {A : Type u} [Lattice A] {e : A →o L} (S : SlantedAlgebra A L e) :
    S.IsRegular ↔
      (∀ a b : A, S.diamond (a ⊔ b) = S.diamond a ⊔ S.diamond b) ∧
      (∀ a b : A, S.box (a ⊓ b) = S.box a ⊓ S.box b) := Iff.rfl

lemma isNormal_iff {A : Type u} [Lattice A] [BoundedOrder A] {e : A →o L}
    (S : SlantedAlgebra A L e) :
    S.IsNormal ↔ S.IsRegular ∧ S.diamond ⊥ = ⊥ ∧ S.box ⊤ = ⊤ := Iff.rfl

/-- The `σ`-canonical extension `Diamond^σ : L → L` of `S.diamond`. -/
noncomputable def diamondSigma (S : SlantedAlgebra A L e) : L → L :=
  sigmaExt e S.diamond

/-- The `π`-canonical extension `Box^π : L → L` of `S.box`. -/
noncomputable def boxPi (S : SlantedAlgebra A L e) : L → L :=
  piExt e S.box

theorem diamondSigma_monotone (S : SlantedAlgebra A L e) : Monotone S.diamondSigma :=
  sigmaExt_monotone e S.diamond

theorem boxPi_monotone (S : SlantedAlgebra A L e) : Monotone S.boxPi :=
  piExt_monotone e S.box

theorem diamondSigma_emb (S : SlantedAlgebra A L e) (he : IsCanonicalExtension e)
    (hmon : Monotone S.diamond) (a : A) :
    S.diamondSigma (e a) = S.diamond a :=
  sigmaExt_emb he hmon a

theorem boxPi_emb (S : SlantedAlgebra A L e) (he : IsCanonicalExtension e)
    (hmon : Monotone S.box) (a : A) :
    S.boxPi (e a) = S.box a :=
  piExt_emb he hmon a

end Defs

end SlantedAlgebra

/-! ### Slanted operators induced by a proto-subordination relation -/

section SubordOperators

variable {A : Type u} {L : Type v} [PartialOrder A] [CompleteLattice L]

/-- The possibility-like slanted operator `Diamond a = sInf (e '' r[a])` associated with a
subordination relation `r`. -/
noncomputable def subordDiamond (e : A →o L) (r : A → A → Prop) (a : A) : L :=
  sInf (e '' subordImage r a)

/-- The necessity-like slanted operator `Box a = sSup (e '' r⁻¹[a])` associated with a
subordination relation `r`. -/
noncomputable def subordBox (e : A →o L) (r : A → A → Prop) (a : A) : L :=
  sSup (e '' subordPreimage r a)

lemma subordDiamond_def (e : A →o L) (r : A → A → Prop) (a : A) :
    subordDiamond e r a = sInf (e '' subordImage r a) := by
  unfold subordDiamond
  rfl

lemma subordBox_def (e : A →o L) (r : A → A → Prop) (a : A) :
    subordBox e r a = sSup (e '' subordPreimage r a) := by
  unfold subordBox
  rfl

/-- If `r a b`, then `subordDiamond e r a ≤ e b`. -/
lemma subordDiamond_le_of_rel (e : A →o L) {r : A → A → Prop} {a b : A} (h : r a b) :
    subordDiamond e r a ≤ e b :=
  sInf_le (mem_image_of_mem e h)

/-- If `r a b`, then `e a ≤ subordBox e r b`. -/
lemma le_subordBox_of_rel (e : A →o L) {r : A → A → Prop} {a b : A} (h : r a b) :
    e a ≤ subordBox e r b :=
  le_sSup (mem_image_of_mem e h)

/-- Under `(WO)` and `(DD)`, when `r[a]` is nonempty, `subordDiamond e r a ≤ e b ↔ r a b`. -/
theorem subordDiamond_le_emb_iff {e : A →o L} (he : IsCanonicalExtension e) {r : A → A → Prop}
    (hwo : SubordWO r) (hdd : SubordDD r) {a : A} (hne : (subordImage r a).Nonempty) (b : A) :
    subordDiamond e r a ≤ e b ↔ r a b := by
  refine ⟨fun hle ↦ ?_, subordDiamond_le_of_rel e⟩
  have hdir : DirectedOn (· ≥ ·) (subordImage r a) :=
    fun _ hx₁ _ hx₂ ↦ hdd hx₁ hx₂
  obtain ⟨c, hac, hcb⟩ := (he.sInf_image_le_emb_iff hne hdir b).mp hle
  exact hwo hac hcb

/-- Under `(SI)` and `(UD)`, when `r⁻¹[b]` is nonempty, `e a ≤ subordBox e r b ↔ r a b`. -/
theorem emb_le_subordBox_iff {e : A →o L} (he : IsCanonicalExtension e) {r : A → A → Prop}
    (hsi : SubordSI r) (hud : SubordUD r) (a : A) {b : A} (hne : (subordPreimage r b).Nonempty) :
    e a ≤ subordBox e r b ↔ r a b := by
  refine ⟨fun hle ↦ ?_, le_subordBox_of_rel e⟩
  have hdir : DirectedOn (· ≤ ·) (subordPreimage r b) :=
    fun _ hx₁ _ hx₂ ↦ hud hx₁ hx₂
  obtain ⟨c, hcb, hac⟩ := (he.emb_le_sSup_image_iff hne hdir a).mp hle
  exact hsi hac hcb

/-- If `r` satisfies `(SI)`, then `subordDiamond e r` is monotone. -/
theorem subordDiamond_monotone (e : A →o L) {r : A → A → Prop} (hsi : SubordSI r) :
    Monotone (subordDiamond e r) := by
  intro a b hab
  refine sInf_le_sInf (image_mono fun x hbx ↦ hsi hab hbx)

/-- If `r` satisfies `(WO)`, then `subordBox e r` is monotone. -/
theorem subordBox_monotone (e : A →o L) {r : A → A → Prop} (hwo : SubordWO r) :
    Monotone (subordBox e r) := by
  intro a b hab
  refine sSup_le_sSup (image_mono fun x hxa ↦ hwo hxa hab)

/-- Under `(⊥)`, `subordDiamond e r ⊥ ≤ e ⊥`. -/
theorem subordDiamond_bot_le [Bot A] (e : A →o L) {r : A → A → Prop} (hbot : SubordBot r) :
    subordDiamond e r ⊥ ≤ e ⊥ :=
  subordDiamond_le_of_rel e hbot

/-- Under `(⊤)`, `e ⊤ ≤ subordBox e r ⊤`. -/
theorem top_le_subordBox_top [Top A] (e : A →o L) {r : A → A → Prop} (htop : SubordTop r) :
    e ⊤ ≤ subordBox e r ⊤ :=
  le_subordBox_of_rel e htop

/-- When `r[a]` and `r⁻¹[a]` are nonempty for every `a` and `r` satisfies `(DD)` and `(UD)`,
`subordDiamond` and `subordBox` form a `SlantedAlgebra`. -/
noncomputable def subordSlantedAlgebra (e : A →o L) {r : A → A → Prop}
    (hdd : SubordDD r) (hud : SubordUD r)
    (hneD : ∀ a : A, (subordImage r a).Nonempty)
    (hneB : ∀ a : A, (subordPreimage r a).Nonempty) : SlantedAlgebra A L e where
  diamond := subordDiamond e r
  box := subordBox e r
  isClosedElem_diamond a :=
    isClosedElem_iff.mpr ⟨subordImage r a, hneD a, fun _ hx₁ _ hx₂ ↦ hdd hx₁ hx₂, rfl⟩
  isOpenElem_box a :=
    isOpenElem_iff.mpr ⟨subordPreimage r a, hneB a, fun _ hx₁ _ hx₂ ↦ hud hx₁ hx₂, rfl⟩

@[simp]
lemma subordSlantedAlgebra_diamond (e : A →o L) {r : A → A → Prop}
    (hdd : SubordDD r) (hud : SubordUD r)
    (hneD : ∀ a : A, (subordImage r a).Nonempty)
    (hneB : ∀ a : A, (subordPreimage r a).Nonempty) :
    (subordSlantedAlgebra e hdd hud hneD hneB).diamond = subordDiamond e r := by
  unfold subordSlantedAlgebra
  rfl

@[simp]
lemma subordSlantedAlgebra_box (e : A →o L) {r : A → A → Prop}
    (hdd : SubordDD r) (hud : SubordUD r)
    (hneD : ∀ a : A, (subordImage r a).Nonempty)
    (hneB : ∀ a : A, (subordPreimage r a).Nonempty) :
    (subordSlantedAlgebra e hdd hud hneD hneB).box = subordBox e r := by
  unfold subordSlantedAlgebra
  rfl

/-- If `D` is down-directed and `r` satisfies `(SI)` and `(DD)`, then `r[D]` is down-directed. -/
lemma subordSetImage_directedOn {r : A → A → Prop} (hsi : SubordSI r) (hdd : SubordDD r)
    {D : Set A} (hDdir : DirectedOn (· ≥ ·) D) :
    DirectedOn (· ≥ ·) (subordSetImage r D) := by
  rintro c₁ ⟨a₁, ha₁, hac₁⟩ c₂ ⟨a₂, ha₂, hac₂⟩
  obtain ⟨a, haD, haa₁, haa₂⟩ := hDdir a₁ ha₁ a₂ ha₂
  obtain ⟨c, hac, hcc₁, hcc₂⟩ := hdd (hsi haa₁ hac₁) (hsi haa₂ hac₂)
  exact ⟨c, ⟨a, haD, hac⟩, hcc₁, hcc₂⟩

/-- If `U` is up-directed and `r` satisfies `(WO)` and `(UD)`, then `r⁻¹[U]` is up-directed. -/
lemma subordSetPreimage_directedOn {r : A → A → Prop} (hwo : SubordWO r) (hud : SubordUD r)
    {U : Set A} (hUdir : DirectedOn (· ≤ ·) U) :
    DirectedOn (· ≤ ·) (subordSetPreimage r U) := by
  rintro c₁ ⟨a₁, ha₁, hca₁⟩ c₂ ⟨a₂, ha₂, hca₂⟩
  obtain ⟨a, haU, ha₁a, ha₂a⟩ := hUdir a₁ ha₁ a₂ ha₂
  obtain ⟨c, hca, hc₁c, hc₂c⟩ := hud (hwo hca₁ ha₁a) (hwo hca₂ ha₂a)
  exact ⟨c, ⟨a, haU, hca⟩, hc₁c, hc₂c⟩

/-- For a closed element `k = sInf (e '' D)` with `D` nonempty down-directed, under `(SI)`,
`sigmaExt e (subordDiamond e r) k = sInf (e '' subordSetImage r D)`. -/
theorem subordDiamond_sigmaExt_eq {e : A →o L} (he : IsCanonicalExtension e) {r : A → A → Prop}
    (hsi : SubordSI r) {D : Set A} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≥ ·) D) :
    sigmaExt e (subordDiamond e r) (sInf (e '' D)) = sInf (e '' subordSetImage r D) := by
  have hkClosed : IsClosedElem e (sInf (e '' D)) := isClosedElem_iff.mpr ⟨D, hDne, hDdir, rfl⟩
  rw [sigmaExt_of_isClosedElem e (subordDiamond e r) hkClosed]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨c, ⟨d, hdD, hdc⟩, rfl⟩
    have hd_ge : sInf (e '' D) ≤ e d := sInf_le (mem_image_of_mem e hdD)
    have hle : sInf {subordDiamond e r a | (a : A) (_ : sInf (e '' D) ≤ e a)} ≤
        subordDiamond e r d := sInf_le ⟨d, hd_ge, rfl⟩
    exact hle.trans (subordDiamond_le_of_rel e hdc)
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨d, hdD, hda⟩ := (he.sInf_image_le_emb_iff hDne hDdir a).mp ha
    refine le_sInf ?_
    rintro _ ⟨c, hac, rfl⟩
    exact sInf_le (mem_image_of_mem e ⟨d, hdD, hsi hda hac⟩)

/-- For an open element `o = sSup (e '' U)` with `U` nonempty up-directed, under `(WO)`,
`piExt e (subordBox e r) o = sSup (e '' subordSetPreimage r U)`. -/
theorem subordBox_piExt_eq {e : A →o L} (he : IsCanonicalExtension e) {r : A → A → Prop}
    (hwo : SubordWO r) {U : Set A} (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U) :
    piExt e (subordBox e r) (sSup (e '' U)) = sSup (e '' subordSetPreimage r U) := by
  have hoOpen : IsOpenElem e (sSup (e '' U)) := isOpenElem_iff.mpr ⟨U, hUne, hUdir, rfl⟩
  rw [piExt_of_isOpenElem e (subordBox e r) hoOpen]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, huU, hau⟩ := (he.emb_le_sSup_image_iff hUne hUdir a).mp ha
    refine sSup_le ?_
    rintro _ ⟨c, hca, rfl⟩
    exact le_sSup (mem_image_of_mem e ⟨u, huU, hwo hca hau⟩)
  · refine sSup_le ?_
    rintro _ ⟨c, ⟨u, huU, hcu⟩, rfl⟩
    have hu_le : e u ≤ sSup (e '' U) := le_sSup (mem_image_of_mem e huU)
    exact (le_subordBox_of_rel e hcu).trans
      (le_sSup ⟨u, hu_le, rfl⟩ : subordBox e r u ≤
        sSup {subordBox e r a | (a : A) (_ : e a ≤ sSup (e '' U))})

end SubordOperators

section DistribSubord

variable {A : Type u} {L : Type v} [DistribLattice A] [CompletelyDistribLattice L]

/-- In a completely distributive canonical extension of a distributive lattice, `(WO)` and `(OR)`
imply `subordDiamond e r (a ⊔ b) ≤ subordDiamond e r a ⊔ subordDiamond e r b`. -/
theorem subordDiamond_sup_le {e : A →o L} (he : IsCanonicalExtension e) {r : A → A → Prop}
    (hwo : SubordWO r) (hor : SubordOr r) (a b : A) :
    subordDiamond e r (a ⊔ b) ≤ subordDiamond e r a ⊔ subordDiamond e r b := by
  rw [subordDiamond, subordDiamond, sInf_sup_eq]
  refine le_iInf₂ ?_
  rintro _ ⟨c, hac, rfl⟩
  rw [subordDiamond, sup_sInf_eq]
  refine le_iInf₂ ?_
  rintro _ ⟨d, hbd, rfl⟩
  rw [← he.map_sup]
  exact subordDiamond_le_of_rel e (hor (hwo hac le_sup_left) (hwo hbd le_sup_right))

/-- In a completely distributive canonical extension of a distributive lattice, `(SI)` and `(AND)`
imply `subordBox e r a ⊓ subordBox e r b ≤ subordBox e r (a ⊓ b)`. -/
theorem inf_le_subordBox {e : A →o L} (he : IsCanonicalExtension e) {r : A → A → Prop}
    (hsi : SubordSI r) (hand : SubordAnd r) (a b : A) :
    subordBox e r a ⊓ subordBox e r b ≤ subordBox e r (a ⊓ b) := by
  rw [subordBox, subordBox, sSup_inf_eq]
  refine iSup₂_le ?_
  rintro _ ⟨c, hca, rfl⟩
  rw [subordBox, inf_sSup_eq]
  refine iSup₂_le ?_
  rintro _ ⟨d, hdb, rfl⟩
  rw [← he.map_inf]
  exact le_subordBox_of_rel e (hand (hsi inf_le_left hca) (hsi inf_le_right hdb))

end DistribSubord

end Order
