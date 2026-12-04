module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Tactic.FinCases

/-!
# Affine Algebras and Affine Sets

This module develops the order-theoretic algebraic semantics of classical affine logic—complete
affine algebras (`LinearLogic.AffineAlgebra`) and affine-valued subsets (`LinearLogic.AffineSet`)—
following Girard (1987) and Shulman (2022, *Bull. Symb. Log.* 28(3)).

An affine algebra is a complete lattice `Ω` equipped with an involutive order-reversing linear
negation `neg`, an associative commutative multiplicative conjunction `mand` with unit `⊤`
(reflecting affine weakening, `a ⊗ b ≤ a`), a residuated linear implication `linimp` compatible
with negation (`a ⊸ b = ¬(a ⊗ ¬b)`), and an exponential comonad `ofCourse` (`!`). From these
primitives we derive multiplicative disjunction `mor` (`⅋`), the dual exponential `whynot` (`?`),
linear bi-implication `liniff`, validity `Valid`, Boolean embedding `ofBool`, and finite iterated
products and sums (`bigMand`, `bigMor`).

We also develop the calculus of `Ω`-valued predicates `X → Ω` in `LinearLogic.AffineSet`:
internal inclusion `subset`, complement `compl`, multiplicative and additive intersections and
unions (`mcap`, `mcup`, `acap`, `acup`), exponential modalities (`bang`, `whynotSet`), indexed
families (`iInterFam`, `iUnionFam`), finite multiplicative intersections and unions (`bigMcap`,
`bigMcup`), and the internal decidability predicate `isDecidable`.

Finally, we construct canonical models from arbitrary `CompleteBooleanAlgebra`s (including `Bool`
and `Prop`) and a concrete three-element non-Boolean, non-idempotent affine algebra on `Fin 3`
demonstrating strict separation between multiplicative and additive connectives and failure of
additive excluded middle.

## Main declarations

- `LinearLogic.AffineAlgebra`: typeclass of complete affine algebras.
- `LinearLogic.AffineAlgebra.mor`, `LinearLogic.AffineAlgebra.whynot`,
  `LinearLogic.AffineAlgebra.liniff`, `LinearLogic.AffineAlgebra.Valid`,
  `LinearLogic.AffineAlgebra.ofBool`, `LinearLogic.AffineAlgebra.bigMand`,
  `LinearLogic.AffineAlgebra.bigMor`: derived operations and complete algebraic calculus,
  including `iSup_mand_distrib`, `sup_mand_distrib`, `le_neg_iff_le_neg`, `neg_le_iff_neg_le`,
  `linimp_neg`, `linimp_neg_comm`, `le_iff_linimp_eq_top`, `mand_mor_le`, `ofCourse_mand`,
  `mand_ofCourse_whynot_le`, `whynot_mor`, and `bigMor_append`.
- `LinearLogic.AffineSet.subset`, `LinearLogic.AffineSet.compl`, `LinearLogic.AffineSet.mcap`,
  `LinearLogic.AffineSet.mcup`, `LinearLogic.AffineSet.acap`, `LinearLogic.AffineSet.acup`,
  `LinearLogic.AffineSet.bang`, `LinearLogic.AffineSet.whynotSet`,
  `LinearLogic.AffineSet.iInterFam`, `LinearLogic.AffineSet.iUnionFam`,
  `LinearLogic.AffineSet.univ`, `LinearLogic.AffineSet.empty`, `LinearLogic.AffineSet.bigMcap`,
  `LinearLogic.AffineSet.bigMcup`, `LinearLogic.AffineSet.isDecidable`: `Ω`-valued subset
  operations and internal inclusion/complement/decidability calculus (`bigMcup_snoc`,
  `bigMcup_append`).
- `LinearLogic.AffineAlgebra.ofCompleteBooleanAlgebra`,
  `LinearLogic.AffineAlgebra.instAffineAlgebraBool` (`bool_excluded_middle`, `bool_mand_eq_inf`),
  `LinearLogic.AffineAlgebra.instAffineAlgebraProp`,
  `LinearLogic.AffineAlgebra.instAffineAlgebraFin3`,
  `LinearLogic.AffineAlgebra.exists_not_boolean_fin3`: Boolean models and three-element separation
  witness.
-/

public section

namespace LinearLogic

universe u v

/-- A complete affine algebra `(Ω, ≤, ¬, ⊗, ⊸, !)` in the sense of affine linear logic:
a complete lattice equipped with an involutive order-reversing linear negation `neg`, a
commutative associative multiplicative conjunction `mand` with unit `⊤`, its right adjoint
`linimp` compatible with `neg` and `mand`, and an exponential comonad `ofCourse`. -/
class AffineAlgebra (Ω : Type u) extends CompleteLattice Ω where
  /-- Linear negation `¬a`. -/
  neg : Ω → Ω
  /-- Multiplicative conjunction (tensor) `a ⊗ b`. -/
  mand : Ω → Ω → Ω
  /-- Linear implication `a ⊸ b`. -/
  linimp : Ω → Ω → Ω
  /-- Exponential modality `!a`. -/
  ofCourse : Ω → Ω
  /-- Double negation involution `¬(¬a) = a`. -/
  neg_neg : ∀ a : Ω, neg (neg a) = a
  /-- Negation is an order-reversing involution: `¬a ≤ ¬b ↔ b ≤ a`. -/
  neg_le_neg_iff : ∀ a b : Ω, neg a ≤ neg b ↔ b ≤ a
  /-- Commutativity of multiplicative conjunction. -/
  mand_comm : ∀ a b : Ω, mand a b = mand b a
  /-- Associativity of multiplicative conjunction. -/
  mand_assoc : ∀ a b c : Ω, mand (mand a b) c = mand a (mand b c)
  /-- Top `⊤` is the left unit of multiplicative conjunction (affine weakening). -/
  top_mand : ∀ a : Ω, mand ⊤ a = a
  /-- Residuation adjunction `a ⊗ b ≤ c ↔ b ≤ (a ⊸ c)`. -/
  mand_le_iff_le_linimp : ∀ a b c : Ω, mand a b ≤ c ↔ b ≤ linimp a c
  /-- Compatibility of linear implication with negation and tensor: `a ⊸ b = ¬(a ⊗ ¬b)`. -/
  linimp_eq_neg_mand_neg : ∀ a b : Ω, linimp a b = neg (mand a (neg b))
  /-- Dereliction for the exponential modality: `!a ≤ a`. -/
  ofCourse_le : ∀ a : Ω, ofCourse a ≤ a
  /-- Digging for the exponential modality: `!a ≤ !!a`. -/
  ofCourse_le_idem : ∀ a : Ω, ofCourse a ≤ ofCourse (ofCourse a)
  /-- Contraction for the exponential modality: `!a ≤ !a ⊗ !a`. -/
  ofCourse_le_mand_self : ∀ a : Ω, ofCourse a ≤ mand (ofCourse a) (ofCourse a)
  /-- Preservation of the top unit by the exponential modality: `⊤ ≤ !⊤`. -/
  ofCourse_top : ⊤ ≤ ofCourse (⊤ : Ω)
  /-- Lax monoidality of the exponential modality: `!a ⊗ !b ≤ !(a ⊗ b)`. -/
  mand_ofCourse_le : ∀ a b : Ω, mand (ofCourse a) (ofCourse b) ≤ ofCourse (mand a b)
  /-- Monotonicity of the exponential modality. -/
  ofCourse_mono : ∀ {a b : Ω}, a ≤ b → ofCourse a ≤ ofCourse b

namespace AffineAlgebra

attribute [simp, grind =] neg_neg top_mand

section Operations

variable {Ω : Type u} [AffineAlgebra Ω]

/-- Multiplicative disjunction (par) `a ⅋ b := ¬(¬a ⊗ ¬b)`. -/
def mor (a b : Ω) : Ω := neg (mand (neg a) (neg b))

/-- Definitional equation for `mor`. -/
theorem mor_def (a b : Ω) : mor a b = neg (mand (neg a) (neg b)) := by rfl

/-- Dual exponential modality `?a := ¬(!¬a)`. -/
def whynot (a : Ω) : Ω := neg (ofCourse (neg a))

/-- Definitional equation for `whynot`. -/
theorem whynot_def (a : Ω) : whynot a = neg (ofCourse (neg a)) := by rfl

/-- Linear bi-implication `(a ⊸ b) ⊓ (b ⊸ a)`. -/
def liniff (a b : Ω) : Ω := linimp a b ⊓ linimp b a

/-- Definitional equation for `liniff`. -/
theorem liniff_def (a b : Ω) : liniff a b = linimp a b ⊓ linimp b a := by rfl

/-- Validity predicate in an affine algebra: `⊤ ≤ a`. -/
def Valid (a : Ω) : Prop := ⊤ ≤ a

/-- Definitional equation for `Valid`. -/
theorem valid_def (a : Ω) : Valid a = (⊤ ≤ a) := by rfl

/-- Embedding of `Bool` into an affine algebra (`true ↦ ⊤`, `false ↦ ⊥`). -/
def ofBool (b : Bool) : Ω := if b then ⊤ else ⊥

/-- Definitional equation for `ofBool`. -/
theorem ofBool_def (b : Bool) : (ofBool b : Ω) = if b then ⊤ else ⊥ := by rfl

/-- `ofBool true` evaluates to `⊤`. -/
@[simp, grind =]
theorem ofBool_true : (ofBool true : Ω) = ⊤ := by rfl

/-- `ofBool false` evaluates to `⊥`. -/
@[simp, grind =]
theorem ofBool_false : (ofBool false : Ω) = ⊥ := by rfl

/-- Finite iterated multiplicative conjunction `⨂ i, P i`. -/
def bigMand : {n : ℕ} → (Fin n → Ω) → Ω
  | 0, _ => ⊤
  | _ + 1, P => mand (P 0) (bigMand (P ∘ Fin.succ))

/-- Empty iterated multiplicative conjunction evaluates to `⊤`. -/
@[simp, grind =]
theorem bigMand_zero (P : Fin 0 → Ω) : bigMand P = ⊤ := by rfl

/-- Step equation for `bigMand` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem bigMand_succ {n : ℕ} (P : Fin (n + 1) → Ω) :
    bigMand P = mand (P 0) (bigMand (P ∘ Fin.succ)) := by rfl

/-- Finite iterated multiplicative disjunction `⅋ i, P i`. -/
def bigMor : {n : ℕ} → (Fin n → Ω) → Ω
  | 0, _ => ⊥
  | _ + 1, P => mor (P 0) (bigMor (P ∘ Fin.succ))

/-- Empty iterated multiplicative disjunction evaluates to `⊥`. -/
@[simp, grind =]
theorem bigMor_zero (P : Fin 0 → Ω) : bigMor P = ⊥ := by rfl

/-- Step equation for `bigMor` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem bigMor_succ {n : ℕ} (P : Fin (n + 1) → Ω) :
    bigMor P = mor (P 0) (bigMor (P ∘ Fin.succ)) := by rfl

end Operations

section Calculus

variable {Ω : Type u} [AffineAlgebra Ω]

/-! ### Multiplicative conjunction and residuation -/

/-- `⊤` is the right unit of `mand`. -/
@[simp, grind =]
theorem mand_top (a : Ω) : mand a ⊤ = a := by
  rw [mand_comm, top_mand]

/-- Right multiplication `mand a` and linear implication `linimp a` form a Galois connection. -/
theorem galoisConnection_mand_linimp (a : Ω) : GaloisConnection (mand a) (linimp a) :=
  fun _ _ ↦ mand_le_iff_le_linimp a _ _

/-- `mand` is monotone in its second argument. -/
theorem mand_mono_right {a b₁ b₂ : Ω} (hb : b₁ ≤ b₂) : mand a b₁ ≤ mand a b₂ :=
  (galoisConnection_mand_linimp a).monotone_l hb

/-- `mand` is monotone in its first argument. -/
theorem mand_mono_left {a₁ a₂ b : Ω} (ha : a₁ ≤ a₂) : mand a₁ b ≤ mand a₂ b := by
  rw [mand_comm a₁ b, mand_comm a₂ b]
  exact mand_mono_right ha

/-- `mand` is monotone in both arguments. -/
theorem mand_mono {a₁ a₂ b₁ b₂ : Ω} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    mand a₁ b₁ ≤ mand a₂ b₂ :=
  le_trans (mand_mono_left ha) (mand_mono_right hb)

/-- Affine weakening on the right: `mand a b ≤ a`. -/
theorem mand_le_left (a b : Ω) : mand a b ≤ a := by
  calc
    mand a b ≤ mand a ⊤ := mand_mono_right le_top
    _ = a := mand_top a

/-- Affine weakening on the left: `mand a b ≤ b`. -/
theorem mand_le_right (a b : Ω) : mand a b ≤ b := by
  calc
    mand a b ≤ mand ⊤ b := mand_mono_left le_top
    _ = b := top_mand b

/-- `⊥` is a right absorbing element for `mand`. -/
@[simp, grind =]
theorem mand_bot (a : Ω) : mand a ⊥ = ⊥ :=
  le_antisymm (mand_le_right a ⊥) bot_le

/-- `⊥` is a left absorbing element for `mand`. -/
@[simp, grind =]
theorem bot_mand (a : Ω) : mand ⊥ a = ⊥ := by
  rw [mand_comm, mand_bot]

/-- `mand` distributes over arbitrary indexed suprema on the right. -/
theorem mand_iSup_distrib {ι : Sort*} (a : Ω) (f : ι → Ω) :
    mand a (⨆ i, f i) = ⨆ i, mand a (f i) :=
  (galoisConnection_mand_linimp a).l_iSup

/-- `mand` distributes over arbitrary indexed suprema on the left. -/
theorem iSup_mand_distrib {ι : Sort*} (f : ι → Ω) (a : Ω) :
    mand (⨆ i, f i) a = ⨆ i, mand (f i) a := by
  simpa only [mand_comm _ a] using mand_iSup_distrib a f

/-- `mand` distributes over binary joins on the right. -/
theorem mand_sup_distrib (a b c : Ω) : mand a (b ⊔ c) = mand a b ⊔ mand a c :=
  (galoisConnection_mand_linimp a).l_sup

/-- `mand` distributes over binary joins on the left. -/
theorem sup_mand_distrib (a b c : Ω) : mand (a ⊔ b) c = mand a c ⊔ mand b c := by
  simpa only [mand_comm _ c] using mand_sup_distrib c a b

/-! ### Negation and De Morgan laws -/

/-- Contraposition on the right: `a ≤ neg b ↔ b ≤ neg a`. -/
theorem le_neg_iff_le_neg {a b : Ω} : a ≤ neg b ↔ b ≤ neg a := by
  rw [← neg_le_neg_iff (a := neg b) (b := a), neg_neg]

/-- Contraposition on the left: `neg a ≤ b ↔ neg b ≤ a`. -/
theorem neg_le_iff_neg_le {a b : Ω} : neg a ≤ b ↔ neg b ≤ a := by
  rw [← neg_le_neg_iff (a := b) (b := neg a), neg_neg]

/-- Linear negation is injective. -/
@[simp, grind =]
theorem neg_inj {a b : Ω} : neg a = neg b ↔ a = b :=
  ⟨fun h ↦ by rw [← neg_neg a, h, neg_neg], congrArg neg⟩

/-- Linear negation sends `⊤` to `⊥`. -/
@[simp, grind =]
theorem neg_top : neg (⊤ : Ω) = ⊥ :=
  le_antisymm (neg_le_iff_neg_le.mpr le_top) bot_le

/-- Linear negation sends `⊥` to `⊤`. -/
@[simp, grind =]
theorem neg_bot : neg (⊥ : Ω) = ⊤ := by
  rw [← neg_top, neg_neg]

/-- De Morgan law for binary meets: `neg (a ⊓ b) = neg a ⊔ neg b`. -/
@[simp, grind =]
theorem neg_inf (a b : Ω) : neg (a ⊓ b) = neg a ⊔ neg b := by
  apply le_antisymm
  · exact neg_le_iff_neg_le.mpr
      (le_inf (neg_le_iff_neg_le.mp le_sup_left) (neg_le_iff_neg_le.mp le_sup_right))
  · exact sup_le ((neg_le_neg_iff _ _).mpr inf_le_left) ((neg_le_neg_iff _ _).mpr inf_le_right)

/-- De Morgan law for binary joins: `neg (a ⊔ b) = neg a ⊓ neg b`. -/
@[simp, grind =]
theorem neg_sup (a b : Ω) : neg (a ⊔ b) = neg a ⊓ neg b := by
  apply le_antisymm
  · exact le_inf ((neg_le_neg_iff _ _).mpr le_sup_left) ((neg_le_neg_iff _ _).mpr le_sup_right)
  · exact le_neg_iff_le_neg.mpr
      (sup_le (le_neg_iff_le_neg.mp inf_le_left) (le_neg_iff_le_neg.mp inf_le_right))

/-- De Morgan law for indexed infima: `neg (⨅ i, f i) = ⨆ i, neg (f i)`. -/
theorem neg_iInf {ι : Sort*} (f : ι → Ω) : neg (⨅ i, f i) = ⨆ i, neg (f i) := by
  apply le_antisymm
  · exact neg_le_iff_neg_le.mpr
      (le_iInf fun i ↦ neg_le_iff_neg_le.mp (le_iSup (fun j ↦ neg (f j)) i))
  · exact iSup_le fun i ↦ (neg_le_neg_iff _ _).mpr (iInf_le f i)

/-- De Morgan law for indexed suprema: `neg (⨆ i, f i) = ⨅ i, neg (f i)`. -/
theorem neg_iSup {ι : Sort*} (f : ι → Ω) : neg (⨆ i, f i) = ⨅ i, neg (f i) := by
  apply le_antisymm
  · exact le_iInf fun i ↦ (neg_le_neg_iff _ _).mpr (le_iSup f i)
  · exact le_neg_iff_le_neg.mpr
      (iSup_le fun i ↦ le_neg_iff_le_neg.mp (iInf_le (fun j ↦ neg (f j)) i))

/-- De Morgan law for `mand`: `neg (mand a b) = mor (neg a) (neg b)`. -/
theorem neg_mand (a b : Ω) : neg (mand a b) = mor (neg a) (neg b) := by
  rw [mor_def, neg_neg, neg_neg]

/-- De Morgan law for `mor`: `neg (mor a b) = mand (neg a) (neg b)`. -/
@[simp, grind =]
theorem neg_mor (a b : Ω) : neg (mor a b) = mand (neg a) (neg b) := by
  rw [mor_def, neg_neg]

/-- Duality between `ofCourse` and `whynot`: `neg (ofCourse a) = whynot (neg a)`. -/
theorem neg_ofCourse (a : Ω) : neg (ofCourse a) = whynot (neg a) := by
  rw [whynot_def, neg_neg]

/-- Duality between `whynot` and `ofCourse`: `neg (whynot a) = ofCourse (neg a)`. -/
@[simp, grind =]
theorem neg_whynot (a : Ω) : neg (whynot a) = ofCourse (neg a) := by
  rw [whynot_def, neg_neg]

/-! ### Multiplicative disjunction (`mor`) -/

/-- Commutativity of `mor`. -/
theorem mor_comm (a b : Ω) : mor a b = mor b a := by
  simp only [mor_def, mand_comm]

/-- Associativity of `mor`. -/
theorem mor_assoc (a b c : Ω) : mor (mor a b) c = mor a (mor b c) := by
  simp only [mor_def, neg_neg, mand_assoc]

/-- `⊥` is the left unit of `mor`. -/
@[simp, grind =]
theorem bot_mor (a : Ω) : mor ⊥ a = a := by
  simp only [mor_def, neg_bot, top_mand, neg_neg]

/-- `⊥` is the right unit of `mor`. -/
@[simp, grind =]
theorem mor_bot (a : Ω) : mor a ⊥ = a := by
  rw [mor_comm, bot_mor]

/-- `⊤` is a left absorbing element for `mor`. -/
@[simp, grind =]
theorem top_mor (a : Ω) : mor ⊤ a = ⊤ := by
  simp only [mor_def, neg_top, bot_mand, neg_bot]

/-- `⊤` is a right absorbing element for `mor`. -/
@[simp, grind =]
theorem mor_top (a : Ω) : mor a ⊤ = ⊤ := by
  rw [mor_comm, top_mor]

/-- `mor` is monotone in both arguments. -/
theorem mor_mono {a₁ a₂ b₁ b₂ : Ω} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    mor a₁ b₁ ≤ mor a₂ b₂ := by
  simp only [mor_def]
  exact (neg_le_neg_iff _ _).mpr
    (mand_mono ((neg_le_neg_iff _ _).mpr ha) ((neg_le_neg_iff _ _).mpr hb))

/-- `a ≤ mor a b` (dual weakening on the right). -/
theorem le_mor_left (a b : Ω) : a ≤ mor a b := by
  calc
    a = mor a ⊥ := (mor_bot a).symm
    _ ≤ mor a b := mor_mono le_rfl bot_le

/-- `b ≤ mor a b` (dual weakening on the left). -/
theorem le_mor_right (a b : Ω) : b ≤ mor a b := by
  rw [mor_comm]
  exact le_mor_left b a

/-- `mor` distributes over arbitrary indexed infima on the right. -/
theorem mor_iInf_distrib {ι : Sort*} (a : Ω) (f : ι → Ω) :
    mor a (⨅ i, f i) = ⨅ i, mor a (f i) := by
  simp only [mor_def, neg_iInf, mand_iSup_distrib, neg_iSup]

/-- `mor` distributes over arbitrary indexed infima on the left. -/
theorem iInf_mor_distrib {ι : Sort*} (f : ι → Ω) (a : Ω) :
    mor (⨅ i, f i) a = ⨅ i, mor (f i) a := by
  simpa only [mor_comm _ a] using mor_iInf_distrib a f

/-! ### Linear implication and bi-implication -/

/-- Classical linear implication decomposition `a ⊸ b = ¬a ⅋ b`. -/
theorem linimp_eq_mor_neg (a b : Ω) : linimp a b = mor (neg a) b := by
  rw [linimp_eq_neg_mand_neg, mor_def, neg_neg]

/-- Linear implication into a negation: `a ⊸ ¬b = ¬(a ⊗ b)`. -/
theorem linimp_neg (a b : Ω) : linimp a (neg b) = neg (mand a b) := by
  rw [linimp_eq_neg_mand_neg, neg_neg]

/-- Contraposition symmetry for negated consequents: `a ⊸ ¬b = b ⊸ ¬a`. -/
theorem linimp_neg_comm (a b : Ω) : linimp a (neg b) = linimp b (neg a) := by
  rw [linimp_neg, linimp_neg, mand_comm]

/-- Contraposition for linear implication: `¬a ⊸ ¬b = b ⊸ a`. -/
@[simp, grind =]
theorem linimp_neg_neg (a b : Ω) : linimp (neg a) (neg b) = linimp b a := by
  rw [linimp_eq_neg_mand_neg, neg_neg, mand_comm, ← linimp_eq_neg_mand_neg]

/-- `linimp a ⊥ = neg a`. -/
@[simp, grind =]
theorem linimp_bot (a : Ω) : linimp a ⊥ = neg a := by
  rw [linimp_eq_neg_mand_neg, neg_bot, mand_top]

/-- `linimp ⊥ a = ⊤`. -/
@[simp, grind =]
theorem bot_linimp (a : Ω) : linimp ⊥ a = ⊤ := by
  rw [linimp_eq_neg_mand_neg, bot_mand, neg_bot]

/-- Modus ponens: `mand a (linimp a b) ≤ b`. -/
theorem mand_linimp_le (a b : Ω) : mand a (linimp a b) ≤ b :=
  (mand_le_iff_le_linimp a (linimp a b) b).mpr le_rfl

/-- Commuted modus ponens: `mand (linimp a b) a ≤ b`. -/
theorem linimp_mand_le (a b : Ω) : mand (linimp a b) a ≤ b := by
  rw [mand_comm]
  exact mand_linimp_le a b

/-- `linimp` is antitone in its first argument. -/
theorem linimp_anti_left {a₁ a₂ b : Ω} (ha : a₁ ≤ a₂) : linimp a₂ b ≤ linimp a₁ b :=
  (mand_le_iff_le_linimp a₁ (linimp a₂ b) b).mp
    (le_trans (mand_mono_left ha) (mand_linimp_le a₂ b))

/-- `linimp` is monotone in its second argument. -/
theorem linimp_mono_right {a b₁ b₂ : Ω} (hb : b₁ ≤ b₂) : linimp a b₁ ≤ linimp a b₂ :=
  (galoisConnection_mand_linimp a).monotone_u hb

/-- `linimp` is antitone in its first argument and monotone in its second argument. -/
theorem linimp_mono {a₁ a₂ b₁ b₂ : Ω} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    linimp a₁ b₁ ≤ linimp a₂ b₂ :=
  le_trans (linimp_anti_left ha) (linimp_mono_right hb)

/-- Internal transitivity of linear implication: `(a ⊸ b) ⊗ (b ⊸ c) ≤ a ⊸ c`. -/
theorem linimp_trans_mand (a b c : Ω) : mand (linimp a b) (linimp b c) ≤ linimp a c := by
  rw [← mand_le_iff_le_linimp, ← mand_assoc]
  exact le_trans (mand_mono_left (mand_linimp_le a b)) (mand_linimp_le b c)

/-- `linimp ⊤ a = a`. -/
@[simp, grind =]
theorem top_linimp (a : Ω) : linimp ⊤ a = a := by
  apply le_antisymm
  · simpa only [top_mand] using mand_linimp_le ⊤ a
  · exact (mand_le_iff_le_linimp ⊤ a a).mp (by rw [top_mand])

/-- `linimp a ⊤ = ⊤`. -/
@[simp, grind =]
theorem linimp_top (a : Ω) : linimp a ⊤ = ⊤ :=
  top_le_iff.mp ((mand_le_iff_le_linimp a ⊤ ⊤).mp le_top)

/-- `linimp` preserves indexed infima in its consequent. -/
theorem linimp_iInf {ι : Sort*} (a : Ω) (f : ι → Ω) :
    linimp a (⨅ i, f i) = ⨅ i, linimp a (f i) :=
  (galoisConnection_mand_linimp a).u_iInf

/-- `linimp` turns indexed suprema in its antecedent into indexed infima. -/
theorem iSup_linimp {ι : Sort*} (f : ι → Ω) (b : Ω) :
    linimp (⨆ i, f i) b = ⨅ i, linimp (f i) b := by
  apply le_antisymm
  · exact le_iInf fun i ↦ linimp_anti_left (le_iSup f i)
  · rw [← mand_le_iff_le_linimp, iSup_mand_distrib]
    exact iSup_le fun i ↦ (mand_le_iff_le_linimp (f i) _ b).mpr (iInf_le _ i)

/-- `linimp a a = ⊤`. -/
@[simp, grind =]
theorem linimp_self (a : Ω) : linimp a a = ⊤ :=
  top_le_iff.mp ((mand_le_iff_le_linimp a ⊤ a).mp (mand_top a).le)

/-- `a ≤ b` holds if and only if `linimp a b = ⊤`. -/
theorem le_iff_linimp_eq_top {a b : Ω} : a ≤ b ↔ linimp a b = ⊤ := by
  rw [← top_le_iff, ← mand_le_iff_le_linimp, mand_top]

/-- `a ⊗ ¬a = ⊥` in every affine algebra. -/
@[simp, grind =]
theorem mand_neg_self (a : Ω) : mand a (neg a) = ⊥ :=
  le_bot_iff.mp ((mand_le_iff_le_linimp a (neg a) ⊥).mpr (by rw [linimp_bot]))

/-- For any decidable element (`a ⊔ ¬a = ⊤`), `mand a b` coincides with `a ⊓ b`. -/
theorem mand_eq_inf_of_decidable {a : Ω} (ha : a ⊔ neg a = ⊤) (b : Ω) :
    mand a b = a ⊓ b := by
  apply le_antisymm (le_inf (mand_le_left a b) (mand_le_right a b))
  calc
    a ⊓ b = mand (a ⊓ b) ⊤ := (mand_top (a ⊓ b)).symm
    _ = mand (a ⊓ b) (a ⊔ neg a) := by rw [ha]
    _ = mand (a ⊓ b) a ⊔ mand (a ⊓ b) (neg a) := mand_sup_distrib _ _ _
    _ ≤ mand b a ⊔ mand a (neg a) :=
      sup_le_sup (mand_mono_left inf_le_right) (mand_mono_left inf_le_left)
    _ = mand a b := by rw [mand_comm b a, mand_neg_self, sup_bot_eq]

/-- Commutativity of `liniff`. -/
theorem liniff_comm (a b : Ω) : liniff a b = liniff b a := by
  simp only [liniff_def, inf_comm]

/-- Reflexivity of `liniff`: `liniff a a = ⊤`. -/
@[simp, grind =]
theorem liniff_self (a : Ω) : liniff a a = ⊤ := by
  simp only [liniff_def, linimp_self, inf_idem]

/-! ### Exponential modalities (`ofCourse` and `whynot`) -/

/-- Idempotence of the exponential modality: `!!a = !a`. -/
@[simp, grind =]
theorem ofCourse_ofCourse (a : Ω) : ofCourse (ofCourse a) = ofCourse a :=
  le_antisymm (ofCourse_le (ofCourse a)) (ofCourse_le_idem a)

/-- Multiplicative idempotence of `!a`: `!a ⊗ !a = !a`. -/
@[simp, grind =]
theorem ofCourse_idem (a : Ω) : mand (ofCourse a) (ofCourse a) = ofCourse a :=
  le_antisymm (mand_le_left (ofCourse a) (ofCourse a)) (ofCourse_le_mand_self a)

/-- `!⊤ = ⊤`. -/
@[simp, grind =]
theorem ofCourse_top_eq : ofCourse (⊤ : Ω) = ⊤ :=
  top_le_iff.mp ofCourse_top

/-- Lax monoidal compatibility with linear implication: `!(a ⊸ b) ≤ !a ⊸ !b`. -/
theorem ofCourse_linimp (a b : Ω) : ofCourse (linimp a b) ≤ linimp (ofCourse a) (ofCourse b) :=
  (mand_le_iff_le_linimp (ofCourse a) (ofCourse (linimp a b)) (ofCourse b)).mp
    (le_trans (mand_ofCourse_le a (linimp a b)) (ofCourse_mono (mand_linimp_le a b)))

/-- Exponential isomorphism for additive conjunction: `!(a ⊓ b) = !a ⊗ !b`. -/
theorem ofCourse_inf (a b : Ω) : ofCourse (a ⊓ b) = mand (ofCourse a) (ofCourse b) := by
  apply le_antisymm
  · exact le_trans (ofCourse_le_mand_self (a ⊓ b))
      (mand_mono (ofCourse_mono inf_le_left) (ofCourse_mono inf_le_right))
  · have hle : mand (ofCourse a) (ofCourse b) ≤ a ⊓ b :=
      le_inf (le_trans (mand_le_left _ _) (ofCourse_le a))
        (le_trans (mand_le_right _ _) (ofCourse_le b))
    calc
      mand (ofCourse a) (ofCourse b)
          = mand (ofCourse (ofCourse a)) (ofCourse (ofCourse b)) := by
            rw [ofCourse_ofCourse, ofCourse_ofCourse]
      _ ≤ ofCourse (mand (ofCourse a) (ofCourse b)) := mand_ofCourse_le _ _
      _ ≤ ofCourse (a ⊓ b) := ofCourse_mono hle

/-- Extensivity of `whynot`: `a ≤ ?a`. -/
theorem le_whynot (a : Ω) : a ≤ whynot a := by
  conv_lhs => rw [← neg_neg a]
  rw [whynot_def]
  exact (neg_le_neg_iff _ _).mpr (ofCourse_le (neg a))

/-- Monotonicity of `whynot`. -/
theorem whynot_mono {a b : Ω} (h : a ≤ b) : whynot a ≤ whynot b := by
  simp only [whynot_def]
  exact (neg_le_neg_iff _ _).mpr (ofCourse_mono ((neg_le_neg_iff _ _).mpr h))

/-- Idempotence of `whynot`: `??a = ?a`. -/
@[simp, grind =]
theorem whynot_whynot (a : Ω) : whynot (whynot a) = whynot a := by
  simp only [whynot_def, neg_neg, ofCourse_ofCourse]

/-- `?⊥ = ⊥`. -/
@[simp, grind =]
theorem whynot_bot : whynot (⊥ : Ω) = ⊥ := by
  simp only [whynot_def, neg_bot, ofCourse_top_eq, neg_top]

/-- `?⊤ = ⊤`. -/
@[simp, grind =]
theorem whynot_top : whynot (⊤ : Ω) = ⊤ :=
  top_le_iff.mp (le_whynot ⊤)

/-- Dual lax compatibility: `?(a ⅋ b) ≤ ?a ⅋ ?b`. -/
theorem whynot_mor (a b : Ω) : whynot (mor a b) ≤ mor (whynot a) (whynot b) := by
  simp only [whynot_def, mor_def, neg_neg]
  exact (neg_le_neg_iff _ _).mpr (mand_ofCourse_le (neg a) (neg b))

/-- Dual exponential isomorphism for additive disjunction: `?(a ⊔ b) = ?a ⅋ ?b`. -/
theorem whynot_sup (a b : Ω) : whynot (a ⊔ b) = mor (whynot a) (whynot b) := by
  simp only [whynot_def, mor_def, neg_sup, neg_neg, ofCourse_inf]

/-- Multiplicative idempotence of `?a`: `?a ⅋ ?a = ?a`. -/
@[simp, grind =]
theorem mor_whynot_self (a : Ω) : mor (whynot a) (whynot a) = whynot a := by
  simp only [mor_def, whynot_def, neg_neg, ofCourse_idem]

/-- Exponential compatibility with `mand` in affine logic: `!(a ⊗ b) = !a ⊗ !b`. -/
theorem ofCourse_mand (a b : Ω) : ofCourse (mand a b) = mand (ofCourse a) (ofCourse b) := by
  apply le_antisymm
  · calc
      ofCourse (mand a b) ≤ mand (ofCourse (mand a b)) (ofCourse (mand a b)) :=
        ofCourse_le_mand_self _
      _ ≤ mand (ofCourse a) (ofCourse b) :=
        mand_mono (ofCourse_mono (mand_le_left a b)) (ofCourse_mono (mand_le_right a b))
  · exact mand_ofCourse_le a b

/-- Weak (linear) distributivity: `a ⊗ (b ⅋ c) ≤ (a ⊗ b) ⅋ c`. -/
theorem mand_mor_le (a b c : Ω) : mand a (mor b c) ≤ mor (mand a b) c := by
  have h1 : mand a (neg (mand a b)) ≤ neg b := by
    rw [← linimp_bot b, ← mand_le_iff_le_linimp, ← mand_assoc, mand_comm b a, mand_neg_self]
  have h2 : mand a (mand (neg (mand a b)) (neg c)) ≤ mand (neg b) (neg c) := by
    rw [← mand_assoc]
    exact mand_mono_left h1
  have h3 : mor b c ≤ linimp a (mor (mand a b) c) := by
    rw [mor_def b c, mor_def (mand a b) c, linimp_eq_neg_mand_neg, neg_neg]
    exact (neg_le_neg_iff _ _).mpr h2
  exact (mand_le_iff_le_linimp a (mor b c) (mor (mand a b) c)).mpr h3

/-- Compatibility of `ofCourse` and `whynot` under `mand`: `!a ⊗ ?b ≤ ?(a ⊗ b)`. -/
theorem mand_ofCourse_whynot_le (a b : Ω) :
    mand (ofCourse a) (whynot b) ≤ whynot (mand a b) := by
  have h1 : mand a (neg (mand a b)) ≤ neg b := by
    rw [← linimp_bot b, ← mand_le_iff_le_linimp, ← mand_assoc, mand_comm b a, mand_neg_self]
  rw [mand_comm, mand_le_iff_le_linimp, whynot_def, whynot_def, linimp_neg_neg,
    ← mand_le_iff_le_linimp, mand_comm]
  exact le_trans (mand_ofCourse_le a (neg (mand a b))) (ofCourse_mono h1)

/-! ### Validity and iterated multiplicative connectives -/

/-- `Valid a` holds if and only if `a = ⊤`. -/
theorem valid_iff {a : Ω} : Valid a ↔ a = ⊤ := by
  rw [valid_def, top_le_iff]

/-- `⊤` is valid. -/
@[simp]
theorem valid_top : Valid (⊤ : Ω) := le_rfl

/-- `linimp a b` is valid if and only if `a ≤ b`. -/
theorem valid_linimp_iff {a b : Ω} : Valid (linimp a b) ↔ a ≤ b := by
  rw [valid_iff, le_iff_linimp_eq_top]

/-- `ofCourse a` is valid if and only if `a` is valid. -/
theorem valid_ofCourse_iff {a : Ω} : Valid (ofCourse a) ↔ Valid a := by
  constructor
  · intro h
    exact le_trans h (ofCourse_le a)
  · intro h
    exact le_trans ofCourse_top (ofCourse_mono h)

/-- `mand a b` is valid if and only if both `a` and `b` are valid. -/
theorem valid_mand_iff {a b : Ω} : Valid (mand a b) ↔ Valid a ∧ Valid b := by
  constructor
  · intro h
    exact ⟨le_trans h (mand_le_left a b), le_trans h (mand_le_right a b)⟩
  · rintro ⟨ha, hb⟩
    calc
      ⊤ = mand ⊤ ⊤ := (top_mand ⊤).symm
      _ ≤ mand a b := mand_mono ha hb

/-- `liniff a b` is valid if and only if `a = b`. -/
theorem valid_liniff_iff {a b : Ω} : Valid (liniff a b) ↔ a = b := by
  rw [valid_def, liniff_def, le_inf_iff]
  change (Valid (linimp a b) ∧ Valid (linimp b a)) ↔ a = b
  rw [valid_linimp_iff, valid_linimp_iff, le_antisymm_iff]

/-- De Morgan duality for `bigMand`: `neg (bigMand P) = bigMor (fun i ↦ neg (P i))`. -/
theorem neg_bigMand : ∀ {n : ℕ} (P : Fin n → Ω), neg (bigMand P) = bigMor (fun i ↦ neg (P i))
  | 0, _ => neg_top
  | _ + 1, P => by
    simp only [bigMand_succ, bigMor_succ, neg_mand]
    rw [neg_bigMand (P ∘ Fin.succ)]
    rfl

/-- De Morgan duality for `bigMor`: `neg (bigMor P) = bigMand (fun i ↦ neg (P i))`. -/
theorem neg_bigMor {n : ℕ} (P : Fin n → Ω) : neg (bigMor P) = bigMand (fun i ↦ neg (P i)) := by
  have h := congrArg neg (neg_bigMand (fun i ↦ neg (P i)))
  simp only [neg_neg] at h
  exact h.symm

/-- Monotonicity of `bigMand`. -/
theorem bigMand_mono : ∀ {n : ℕ} {P Q : Fin n → Ω}, (∀ i, P i ≤ Q i) → bigMand P ≤ bigMand Q
  | 0, _, _, _ => le_rfl
  | _ + 1, _, _, h => mand_mono (h 0) (bigMand_mono (fun i ↦ h i.succ))

/-- Monotonicity of `bigMor`. -/
theorem bigMor_mono : ∀ {n : ℕ} {P Q : Fin n → Ω}, (∀ i, P i ≤ Q i) → bigMor P ≤ bigMor Q
  | 0, _, _, _ => le_rfl
  | _ + 1, _, _, h => mor_mono (h 0) (bigMor_mono (fun i ↦ h i.succ))

/-- Projection bound for `bigMand`: `bigMand P ≤ P i`. -/
theorem bigMand_le_apply : ∀ {n : ℕ} (P : Fin n → Ω) (i : Fin n), bigMand P ≤ P i
  | 0, _, i => Fin.elim0 i
  | _ + 1, P, i => Fin.cases (mand_le_left _ _)
      (fun j ↦ le_trans (mand_le_right _ _) (bigMand_le_apply (P ∘ Fin.succ) j)) i

/-- Injection bound for `bigMor`: `P i ≤ bigMor P`. -/
theorem apply_le_bigMor {n : ℕ} (P : Fin n → Ω) (i : Fin n) : P i ≤ bigMor P := by
  rw [← neg_le_neg_iff, neg_bigMor]
  exact bigMand_le_apply (fun j ↦ neg (P j)) i

/-- Congruence for `bigMand` along equal arities. -/
theorem bigMand_congr {m n : ℕ} (h : m = n) {P : Fin m → Ω} {Q : Fin n → Ω}
    (hpq : ∀ i : Fin m, P i = Q (Fin.cast h i)) : bigMand P = bigMand Q := by
  subst h
  congr 1
  exact funext hpq

/-- Congruence for `bigMor` along equal arities. -/
theorem bigMor_congr {m n : ℕ} (h : m = n) {P : Fin m → Ω} {Q : Fin n → Ω}
    (hpq : ∀ i : Fin m, P i = Q (Fin.cast h i)) : bigMor P = bigMor Q := by
  subst h
  congr 1
  exact funext hpq

/-- Snoc equation for `bigMand`: appending a tail element multiplies on the right. -/
theorem bigMand_snoc : ∀ {n : ℕ} (P : Fin n → Ω) (a : Ω),
    bigMand (Fin.snoc P a) = mand (bigMand P) a
  | 0, P, a => by
    simp only [bigMand_succ, Fin.snoc_zero, bigMand_zero, mand_top, top_mand]
  | n + 1, P, a => by
    have h0 : (Fin.snoc P a : Fin (n + 2) → Ω) 0 = P 0 := by
      have hc : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc]
    have hsucc : (Fin.snoc P a) ∘ Fin.succ = Fin.snoc (P ∘ Fin.succ) a := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.succ_last, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [bigMand_succ, h0, hsucc, bigMand_snoc (P ∘ Fin.succ) a, bigMand_succ, mand_assoc]

/-- Snoc equation for `bigMor`: appending a tail element takes `mor` on the right. -/
theorem bigMor_snoc {n : ℕ} (P : Fin n → Ω) (a : Ω) :
    bigMor (Fin.snoc P a) = mor (bigMor P) a := by
  apply neg_inj.mp
  rw [neg_bigMor, bigMand_congr rfl (P := fun i ↦ neg (Fin.snoc P a i))
    (Q := Fin.snoc (fun i ↦ neg (P i)) (neg a)) (fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)]
  rw [bigMand_snoc, neg_mor, neg_bigMor]

/-- Append equation for `bigMand`: `bigMand (Fin.append P Q) = mand (bigMand P) (bigMand Q)`. -/
theorem bigMand_append : ∀ {m n : ℕ} (P : Fin m → Ω) (Q : Fin n → Ω),
    bigMand (Fin.append P Q) = mand (bigMand P) (bigMand Q)
  | 0, n, P, Q => by
    rw [bigMand_zero, top_mand]
    refine bigMand_congr (Nat.zero_add n) fun i ↦ ?_
    have hi : Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) = i := Fin.ext (Nat.zero_add _)
    conv_lhs => rw [← hi]
    exact Fin.append_right P Q _
  | m + 1, n, P, Q => by
    have hstep : bigMand (Fin.cons (P 0) (Fin.append (P ∘ Fin.succ) Q)) =
        bigMand (Fin.append P Q) := by
      refine bigMand_congr (Nat.succ_add m n).symm fun j ↦ ?_
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · have hj : Fin.cast (Nat.succ_add m n).symm (0 : Fin (m + n + 1)) =
            Fin.castAdd n (0 : Fin (m + 1)) := Fin.ext rfl
        rw [Fin.cons_zero, hj, Fin.append_left]
      · rw [Fin.cons_succ]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
        · have hk : Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n a).succ =
              Fin.castAdd n a.succ := by
            ext; simp
          rw [Fin.append_left, hk, Fin.append_left]
          rfl
        · have hk : Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m b).succ =
              Fin.natAdd (m + 1) b := by
            ext; simp; omega
          rw [Fin.append_right, hk, Fin.append_right]
    rw [← hstep, bigMand_succ, Fin.cons_zero]
    have htail : (Fin.cons (P 0) (Fin.append (P ∘ Fin.succ) Q)) ∘ Fin.succ =
        Fin.append (P ∘ Fin.succ) Q := by
      ext i; simp
    rw [htail, bigMand_append (P ∘ Fin.succ) Q, bigMand_succ, mand_assoc]

/-- Append equation for `bigMor`: `bigMor (Fin.append P Q) = mor (bigMor P) (bigMor Q)`. -/
theorem bigMor_append {m n : ℕ} (P : Fin m → Ω) (Q : Fin n → Ω) :
    bigMor (Fin.append P Q) = mor (bigMor P) (bigMor Q) := by
  apply neg_inj.mp
  rw [neg_bigMor, bigMand_congr rfl (P := fun i ↦ neg (Fin.append P Q i))
    (Q := Fin.append (fun i ↦ neg (P i)) (fun i ↦ neg (Q i))) (fun i ↦ by
      refine Fin.addCases ?_ ?_ i <;> simp)]
  rw [bigMand_append, neg_mor, neg_bigMor, neg_bigMor]

/-- Exponential distribution across `bigMand`: `⨂ i, !P i ≤ !(⨂ i, P i)`. -/
theorem bigMand_ofCourse : ∀ {n : ℕ} (P : Fin n → Ω),
    bigMand (fun i ↦ ofCourse (P i)) ≤ ofCourse (bigMand P)
  | 0, _ => ofCourse_top
  | _ + 1, P => by
    calc
      bigMand (fun i ↦ ofCourse (P i))
          = mand (ofCourse (P 0)) (bigMand (fun i ↦ ofCourse ((P ∘ Fin.succ) i))) := rfl
      _ ≤ mand (ofCourse (P 0)) (ofCourse (bigMand (P ∘ Fin.succ))) :=
        mand_mono_right (bigMand_ofCourse (P ∘ Fin.succ))
      _ ≤ ofCourse (mand (P 0) (bigMand (P ∘ Fin.succ))) := mand_ofCourse_le _ _

/-- Universal introduction into `bigMand` from an exponential antecedent:
if `!a ≤ P i` for all `i`, then `!a ≤ bigMand P`. -/
theorem ofCourse_le_bigMand_of_forall : ∀ {n : ℕ} {a : Ω} {P : Fin n → Ω},
    (∀ i, ofCourse a ≤ P i) → ofCourse a ≤ bigMand P
  | 0, _, _, _ => le_top
  | _ + 1, a, P, h => by
    calc
      ofCourse a ≤ mand (ofCourse a) (ofCourse a) := ofCourse_le_mand_self a
      _ ≤ mand (P 0) (bigMand (P ∘ Fin.succ)) :=
        mand_mono (h 0) (ofCourse_le_bigMand_of_forall (fun i ↦ h i.succ))

end Calculus

end AffineAlgebra

/-! ### Affine sets (`X → Ω`) -/

namespace AffineSet

open AffineAlgebra

section Defs

variable {Ω : Type u} [AffineAlgebra Ω] {X : Type v}

/-- Internal truth value of inclusion `s ⊆ t` for `Ω`-valued subsets `s, t : X → Ω`. -/
def subset (s t : X → Ω) : Ω := ⨅ x : X, linimp (s x) (t x)

/-- Definitional equation for `AffineSet.subset`. -/
theorem subset_def (s t : X → Ω) : subset s t = ⨅ x : X, linimp (s x) (t x) := by rfl

/-- Pointwise complement `compl s x = neg (s x)`. -/
def compl (s : X → Ω) : X → Ω := fun x ↦ neg (s x)

/-- Definitional equation for `AffineSet.compl`. -/
theorem compl_def (s : X → Ω) : compl s = fun x ↦ neg (s x) := by rfl

/-- Pointwise evaluation of `AffineSet.compl`. -/
@[simp, grind =]
theorem compl_apply (s : X → Ω) (x : X) : compl s x = neg (s x) := by rfl

/-- Multiplicative intersection `mcap s t x = mand (s x) (t x)`. -/
def mcap (s t : X → Ω) : X → Ω := fun x ↦ mand (s x) (t x)

/-- Definitional equation for `AffineSet.mcap`. -/
theorem mcap_def (s t : X → Ω) : mcap s t = fun x ↦ mand (s x) (t x) := by rfl

/-- Pointwise evaluation of `AffineSet.mcap`. -/
@[simp, grind =]
theorem mcap_apply (s t : X → Ω) (x : X) : mcap s t x = mand (s x) (t x) := by rfl

/-- Multiplicative union `mcup s t x = mor (s x) (t x)`. -/
def mcup (s t : X → Ω) : X → Ω := fun x ↦ mor (s x) (t x)

/-- Definitional equation for `AffineSet.mcup`. -/
theorem mcup_def (s t : X → Ω) : mcup s t = fun x ↦ mor (s x) (t x) := by rfl

/-- Pointwise evaluation of `AffineSet.mcup`. -/
@[simp, grind =]
theorem mcup_apply (s t : X → Ω) (x : X) : mcup s t x = mor (s x) (t x) := by rfl

/-- Additive intersection `acap s t x = s x ⊓ t x`. -/
def acap (s t : X → Ω) : X → Ω := fun x ↦ s x ⊓ t x

/-- Definitional equation for `AffineSet.acap`. -/
theorem acap_def (s t : X → Ω) : acap s t = fun x ↦ s x ⊓ t x := by rfl

/-- Pointwise evaluation of `AffineSet.acap`. -/
@[simp, grind =]
theorem acap_apply (s t : X → Ω) (x : X) : acap s t x = s x ⊓ t x := by rfl

/-- Additive union `acup s t x = s x ⊔ t x`. -/
def acup (s t : X → Ω) : X → Ω := fun x ↦ s x ⊔ t x

/-- Definitional equation for `AffineSet.acup`. -/
theorem acup_def (s t : X → Ω) : acup s t = fun x ↦ s x ⊔ t x := by rfl

/-- Pointwise evaluation of `AffineSet.acup`. -/
@[simp, grind =]
theorem acup_apply (s t : X → Ω) (x : X) : acup s t x = s x ⊔ t x := by rfl

/-- Pointwise exponential `bang s x = ofCourse (s x)`. -/
def bang (s : X → Ω) : X → Ω := fun x ↦ ofCourse (s x)

/-- Definitional equation for `AffineSet.bang`. -/
theorem bang_def (s : X → Ω) : bang s = fun x ↦ ofCourse (s x) := by rfl

/-- Pointwise evaluation of `AffineSet.bang`. -/
@[simp, grind =]
theorem bang_apply (s : X → Ω) (x : X) : bang s x = ofCourse (s x) := by rfl

/-- Pointwise dual exponential `whynotSet s x = whynot (s x)`. -/
def whynotSet (s : X → Ω) : X → Ω := fun x ↦ whynot (s x)

/-- Definitional equation for `AffineSet.whynotSet`. -/
theorem whynotSet_def (s : X → Ω) : whynotSet s = fun x ↦ whynot (s x) := by rfl

/-- Pointwise evaluation of `AffineSet.whynotSet`. -/
@[simp, grind =]
theorem whynotSet_apply (s : X → Ω) (x : X) : whynotSet s x = whynot (s x) := by rfl

/-- Indexed additive intersection `iInterFam f x = ⨅ i, f i x`. -/
def iInterFam {ι : Sort*} (f : ι → X → Ω) : X → Ω := fun x ↦ ⨅ i, f i x

/-- Definitional equation for `AffineSet.iInterFam`. -/
theorem iInterFam_def {ι : Sort*} (f : ι → X → Ω) : iInterFam f = fun x ↦ ⨅ i, f i x := by rfl

/-- Pointwise evaluation of `AffineSet.iInterFam`. -/
@[simp, grind =]
theorem iInterFam_apply {ι : Sort*} (f : ι → X → Ω) (x : X) : iInterFam f x = ⨅ i, f i x := by
  rfl

/-- Indexed additive union `iUnionFam f x = ⨆ i, f i x`. -/
def iUnionFam {ι : Sort*} (f : ι → X → Ω) : X → Ω := fun x ↦ ⨆ i, f i x

/-- Definitional equation for `AffineSet.iUnionFam`. -/
theorem iUnionFam_def {ι : Sort*} (f : ι → X → Ω) : iUnionFam f = fun x ↦ ⨆ i, f i x := by rfl

/-- Pointwise evaluation of `AffineSet.iUnionFam`. -/
@[simp, grind =]
theorem iUnionFam_apply {ι : Sort*} (f : ι → X → Ω) (x : X) : iUnionFam f x = ⨆ i, f i x := by
  rfl

/-- Universal `Ω`-valued subset `univ x = ⊤`. -/
def univ : X → Ω := fun _ ↦ ⊤

/-- Definitional equation for `AffineSet.univ`. -/
theorem univ_def : (univ : X → Ω) = fun _ ↦ ⊤ := by rfl

/-- Pointwise evaluation of `AffineSet.univ`. -/
@[simp, grind =]
theorem univ_apply (x : X) : (univ : X → Ω) x = ⊤ := by rfl

/-- Empty `Ω`-valued subset `empty x = ⊥`. -/
def empty : X → Ω := fun _ ↦ ⊥

/-- Definitional equation for `AffineSet.empty`. -/
theorem empty_def : (empty : X → Ω) = fun _ ↦ ⊥ := by rfl

/-- Pointwise evaluation of `AffineSet.empty`. -/
@[simp, grind =]
theorem empty_apply (x : X) : (empty : X → Ω) x = ⊥ := by rfl

/-- Finite iterated multiplicative intersection `bigMcap f x = bigMand (fun i ↦ f i x)`. -/
def bigMcap {n : ℕ} (f : Fin n → X → Ω) : X → Ω := fun x ↦ bigMand (fun i ↦ f i x)

/-- Definitional equation for `AffineSet.bigMcap`. -/
theorem bigMcap_def {n : ℕ} (f : Fin n → X → Ω) :
    bigMcap f = fun x ↦ bigMand (fun i ↦ f i x) := by rfl

/-- Pointwise evaluation of `AffineSet.bigMcap`. -/
@[simp, grind =]
theorem bigMcap_apply {n : ℕ} (f : Fin n → X → Ω) (x : X) :
    bigMcap f x = bigMand (fun i ↦ f i x) := by rfl

/-- Finite iterated multiplicative union `bigMcup f x = bigMor (fun i ↦ f i x)`. -/
def bigMcup {n : ℕ} (f : Fin n → X → Ω) : X → Ω := fun x ↦ bigMor (fun i ↦ f i x)

/-- Definitional equation for `AffineSet.bigMcup`. -/
theorem bigMcup_def {n : ℕ} (f : Fin n → X → Ω) :
    bigMcup f = fun x ↦ bigMor (fun i ↦ f i x) := by rfl

/-- Pointwise evaluation of `AffineSet.bigMcup`. -/
@[simp, grind =]
theorem bigMcup_apply {n : ℕ} (f : Fin n → X → Ω) (x : X) :
    bigMcup f x = bigMor (fun i ↦ f i x) := by rfl

/-- Internal truth value asserting that `s : X → Ω` is decidable: `⨅ x, s x ⊔ neg (s x)`. -/
def isDecidable (s : X → Ω) : Ω := ⨅ x : X, s x ⊔ neg (s x)

/-- Definitional equation for `AffineSet.isDecidable`. -/
theorem isDecidable_def (s : X → Ω) : isDecidable s = ⨅ x : X, s x ⊔ neg (s x) := by rfl

end Defs

section Calculus

variable {Ω : Type u} [AffineAlgebra Ω] {X : Type v}

/-- `Valid (subset s t)` holds if and only if `s ≤ t` pointwise. -/
theorem valid_subset_iff {s t : X → Ω} : Valid (subset s t) ↔ s ≤ t := by
  rw [valid_def, subset_def, le_iInf_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← valid_def, valid_linimp_iff]

/-- `subset s t = ⊤` holds if and only if `s ≤ t` pointwise. -/
theorem subset_eq_top_iff {s t : X → Ω} : subset s t = ⊤ ↔ s ≤ t := by
  rw [← valid_iff, valid_subset_iff]

/-- Internal inclusion is reflexive: `subset s s = ⊤`. -/
@[simp, grind =]
theorem subset_self (s : X → Ω) : subset s s = ⊤ :=
  subset_eq_top_iff.mpr le_rfl

/-- Validity of internal inclusion reflexivity: `Valid (subset s s)`. -/
theorem subset_refl (s : X → Ω) : Valid (subset s s) :=
  valid_subset_iff.mpr le_rfl

/-- Internal transitivity of subset inclusion under `mand`. -/
theorem subset_trans_mand (s t u : X → Ω) : mand (subset s t) (subset t u) ≤ subset s u := by
  rw [subset_def s u, le_iInf_iff]
  intro x
  rw [subset_def s t, subset_def t u]
  exact le_trans (mand_mono (iInf_le _ x) (iInf_le _ x)) (linimp_trans_mand (s x) (t x) (u x))

/-- Antisymmetry for valid internal subset inclusions. -/
theorem subset_antisymm {s t : X → Ω} (hst : Valid (subset s t)) (hts : Valid (subset t s)) :
    s = t :=
  le_antisymm (valid_subset_iff.mp hst) (valid_subset_iff.mp hts)

/-- Double complement involution: `compl (compl s) = s`. -/
@[simp, grind =]
theorem compl_compl (s : X → Ω) : compl (compl s) = s := by
  ext x
  simp

/-- Internal contraposition identity: `subset (compl t) (compl s) = subset s t`. -/
@[simp, grind =]
theorem subset_compl_compl (s t : X → Ω) : subset (compl t) (compl s) = subset s t := by
  simp only [subset_def, compl_apply, linimp_neg_neg]

/-- Validity contraposition equivalence for complements. -/
theorem compl_subset_compl_iff (s t : X → Ω) :
    Valid (subset (compl t) (compl s)) ↔ Valid (subset s t) := by
  rw [subset_compl_compl]

/-- Pointwise order contraposition for complements. -/
theorem compl_le_compl_iff {s t : X → Ω} : compl t ≤ compl s ↔ s ≤ t := by
  simp only [Pi.le_def, compl_apply, neg_le_neg_iff]

/-- Internal symmetry of subset into complement: `subset s (compl t) = subset t (compl s)`. -/
theorem subset_compl_comm (s t : X → Ω) : subset s (compl t) = subset t (compl s) := by
  simp only [subset_def, compl_apply, linimp_neg_comm]

/-- Validity symmetry for inclusion into a complement. -/
theorem subset_compl_iff (s t : X → Ω) :
    Valid (subset s (compl t)) ↔ Valid (subset t (compl s)) := by
  rw [subset_compl_comm]

/-- Pointwise order symmetry for inclusion into a complement. -/
theorem le_compl_iff_le_compl {s t : X → Ω} : s ≤ compl t ↔ t ≤ compl s := by
  simp only [Pi.le_def, compl_apply, le_neg_iff_le_neg]

/-- De Morgan law: `compl (mcap s t) = mcup (compl s) (compl t)`. -/
@[simp, grind =]
theorem compl_mcap (s t : X → Ω) : compl (mcap s t) = mcup (compl s) (compl t) := by
  ext x
  simp [neg_mand]

/-- De Morgan law: `compl (mcup s t) = mcap (compl s) (compl t)`. -/
@[simp, grind =]
theorem compl_mcup (s t : X → Ω) : compl (mcup s t) = mcap (compl s) (compl t) := by
  ext x
  simp

/-- De Morgan law: `compl (acap s t) = acup (compl s) (compl t)`. -/
@[simp, grind =]
theorem compl_acap (s t : X → Ω) : compl (acap s t) = acup (compl s) (compl t) := by
  ext x
  simp

/-- De Morgan law: `compl (acup s t) = acap (compl s) (compl t)`. -/
@[simp, grind =]
theorem compl_acup (s t : X → Ω) : compl (acup s t) = acap (compl s) (compl t) := by
  ext x
  simp

/-- Complement swaps `bang` and `whynotSet`. -/
@[simp, grind =]
theorem compl_bang (s : X → Ω) : compl (bang s) = whynotSet (compl s) := by
  ext x
  simp [neg_ofCourse]

/-- Complement swaps `whynotSet` and `bang`. -/
@[simp, grind =]
theorem compl_whynotSet (s : X → Ω) : compl (whynotSet s) = bang (compl s) := by
  ext x
  simp

/-- `compl univ = empty`. -/
@[simp, grind =]
theorem compl_univ : compl (univ : X → Ω) = empty := by
  ext x
  simp

/-- `compl empty = univ`. -/
@[simp, grind =]
theorem compl_empty : compl (empty : X → Ω) = univ := by
  ext x
  simp

/-- De Morgan law for indexed intersections. -/
theorem compl_iInterFam {ι : Sort*} (f : ι → X → Ω) :
    compl (iInterFam f) = iUnionFam (fun i ↦ compl (f i)) := by
  ext x
  simp [neg_iInf]

/-- De Morgan law for indexed unions. -/
theorem compl_iUnionFam {ι : Sort*} (f : ι → X → Ω) :
    compl (iUnionFam f) = iInterFam (fun i ↦ compl (f i)) := by
  ext x
  simp [neg_iSup]

/-- De Morgan law for finite multiplicative intersections. -/
theorem compl_bigMcap {n : ℕ} (f : Fin n → X → Ω) :
    compl (bigMcap f) = bigMcup (fun i ↦ compl (f i)) := by
  ext x
  simp [neg_bigMand]

/-- De Morgan law for finite multiplicative unions. -/
theorem compl_bigMcup {n : ℕ} (f : Fin n → X → Ω) :
    compl (bigMcup f) = bigMcap (fun i ↦ compl (f i)) := by
  ext x
  simp [neg_bigMor]

/-- Multiplicative intersection is contained in additive intersection. -/
theorem mcap_le_acap (s t : X → Ω) : mcap s t ≤ acap s t :=
  fun x ↦ le_inf (mand_le_left (s x) (t x)) (mand_le_right (s x) (t x))

/-- Additive union is contained in multiplicative union. -/
theorem acup_le_mcup (s t : X → Ω) : acup s t ≤ mcup s t :=
  fun x ↦ sup_le (le_mor_left (s x) (t x)) (le_mor_right (s x) (t x))

/-- Left projection bound `mcap s t ≤ s`. -/
theorem mcap_le_left (s t : X → Ω) : mcap s t ≤ s :=
  fun x ↦ mand_le_left (s x) (t x)

/-- Right projection bound `mcap s t ≤ t`. -/
theorem mcap_le_right (s t : X → Ω) : mcap s t ≤ t :=
  fun x ↦ mand_le_right (s x) (t x)

/-- Valid internal inclusion `Valid (subset (mcap s t) s)`. -/
theorem mcap_subset_left (s t : X → Ω) : Valid (subset (mcap s t) s) :=
  valid_subset_iff.mpr (mcap_le_left s t)

/-- Valid internal inclusion `Valid (subset (mcap s t) t)`. -/
theorem mcap_subset_right (s t : X → Ω) : Valid (subset (mcap s t) t) :=
  valid_subset_iff.mpr (mcap_le_right s t)

/-- Left injection bound `s ≤ mcup s t`. -/
theorem le_mcup_left (s t : X → Ω) : s ≤ mcup s t :=
  fun x ↦ le_mor_left (s x) (t x)

/-- Right injection bound `t ≤ mcup s t`. -/
theorem le_mcup_right (s t : X → Ω) : t ≤ mcup s t :=
  fun x ↦ le_mor_right (s x) (t x)

/-- Valid internal inclusion `Valid (subset s (mcup s t))`. -/
theorem subset_mcup_left (s t : X → Ω) : Valid (subset s (mcup s t)) :=
  valid_subset_iff.mpr (le_mcup_left s t)

/-- Valid internal inclusion `Valid (subset t (mcup s t))`. -/
theorem subset_mcup_right (s t : X → Ω) : Valid (subset t (mcup s t)) :=
  valid_subset_iff.mpr (le_mcup_right s t)

/-- Commutativity of `mcap`. -/
theorem mcap_comm (s t : X → Ω) : mcap s t = mcap t s := by
  ext x
  simp [mand_comm]

/-- Associativity of `mcap`. -/
theorem mcap_assoc (s t u : X → Ω) : mcap (mcap s t) u = mcap s (mcap t u) := by
  ext x
  simp [mand_assoc]

/-- Commutativity of `mcup`. -/
theorem mcup_comm (s t : X → Ω) : mcup s t = mcup t s := by
  ext x
  simp [mor_comm]

/-- Associativity of `mcup`. -/
theorem mcup_assoc (s t u : X → Ω) : mcup (mcup s t) u = mcup s (mcup t u) := by
  ext x
  simp [mor_assoc]

/-- Monotonicity of `mcap`. -/
theorem mcap_mono {s₁ s₂ t₁ t₂ : X → Ω} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    mcap s₁ t₁ ≤ mcap s₂ t₂ :=
  fun x ↦ mand_mono (hs x) (ht x)

/-- Monotonicity of `mcup`. -/
theorem mcup_mono {s₁ s₂ t₁ t₂ : X → Ω} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    mcup s₁ t₁ ≤ mcup s₂ t₂ :=
  fun x ↦ mor_mono (hs x) (ht x)

/-- `univ` is the left unit of `mcap`. -/
@[simp, grind =]
theorem univ_mcap (s : X → Ω) : mcap univ s = s := by
  ext x
  simp

/-- `univ` is the right unit of `mcap`. -/
@[simp, grind =]
theorem mcap_univ (s : X → Ω) : mcap s univ = s := by
  ext x
  simp

/-- `empty` is the left unit of `mcup`. -/
@[simp, grind =]
theorem empty_mcup (s : X → Ω) : mcup empty s = s := by
  ext x
  simp

/-- `empty` is the right unit of `mcup`. -/
@[simp, grind =]
theorem mcup_empty (s : X → Ω) : mcup s empty = s := by
  ext x
  simp

/-- `empty` is absorbing for `mcap`. -/
@[simp, grind =]
theorem mcap_empty (s : X → Ω) : mcap s empty = empty := by
  ext x
  simp

/-- `empty` is left absorbing for `mcap`. -/
@[simp, grind =]
theorem empty_mcap (s : X → Ω) : mcap empty s = empty := by
  ext x
  simp

/-- `univ` is absorbing for `mcup`. -/
@[simp, grind =]
theorem mcup_univ (s : X → Ω) : mcup s univ = univ := by
  ext x
  simp

/-- `univ` is left absorbing for `mcup`. -/
@[simp, grind =]
theorem univ_mcup (s : X → Ω) : mcup univ s = univ := by
  ext x
  simp

/-- `iInterFam` projection bound: `iInterFam f ≤ f i`. -/
theorem iInterFam_le {ι : Sort*} (f : ι → X → Ω) (i : ι) : iInterFam f ≤ f i :=
  fun x ↦ iInf_le (fun j ↦ f j x) i

/-- `iInterFam` greatest lower bound property. -/
theorem le_iInterFam {ι : Sort*} {s : X → Ω} {f : ι → X → Ω} (h : ∀ i, s ≤ f i) :
    s ≤ iInterFam f :=
  fun x ↦ le_iInf fun i ↦ h i x

/-- `iUnionFam` injection bound: `f i ≤ iUnionFam f`. -/
theorem le_iUnionFam {ι : Sort*} (f : ι → X → Ω) (i : ι) : f i ≤ iUnionFam f :=
  fun x ↦ le_iSup (fun j ↦ f j x) i

/-- `iUnionFam` least upper bound property. -/
theorem iUnionFam_le {ι : Sort*} {f : ι → X → Ω} {s : X → Ω} (h : ∀ i, f i ≤ s) :
    iUnionFam f ≤ s :=
  fun x ↦ iSup_le fun i ↦ h i x

/-- `bigMcap` on `Fin 0` equals `univ`. -/
@[simp, grind =]
theorem bigMcap_zero (f : Fin 0 → X → Ω) : bigMcap f = univ := by
  ext x
  simp

/-- `bigMcap` on `Fin (n + 1)` splits off index `0`. -/
@[simp, grind =]
theorem bigMcap_succ {n : ℕ} (f : Fin (n + 1) → X → Ω) :
    bigMcap f = mcap (f 0) (bigMcap (f ∘ Fin.succ)) := by
  ext x
  simp
  rfl

/-- `bigMcup` on `Fin 0` equals `empty`. -/
@[simp, grind =]
theorem bigMcup_zero (f : Fin 0 → X → Ω) : bigMcup f = empty := by
  ext x
  simp

/-- `bigMcup` on `Fin (n + 1)` splits off index `0`. -/
@[simp, grind =]
theorem bigMcup_succ {n : ℕ} (f : Fin (n + 1) → X → Ω) :
    bigMcup f = mcup (f 0) (bigMcup (f ∘ Fin.succ)) := by
  ext x
  simp
  rfl

/-- `bigMcap` projection bound: `bigMcap f ≤ f i`. -/
theorem bigMcap_le {n : ℕ} (f : Fin n → X → Ω) (i : Fin n) : bigMcap f ≤ f i :=
  fun x ↦ bigMand_le_apply (fun j ↦ f j x) i

/-- `bigMcup` injection bound: `f i ≤ bigMcup f`. -/
theorem le_bigMcup {n : ℕ} (f : Fin n → X → Ω) (i : Fin n) : f i ≤ bigMcup f :=
  fun x ↦ apply_le_bigMor (fun j ↦ f j x) i

/-- Snoc equation for `bigMcup`: appending a tail subset takes `mcup` on the right. -/
theorem bigMcup_snoc {n : ℕ} (f : Fin n → X → Ω) (s : X → Ω) :
    bigMcup (Fin.snoc f s) = mcup (bigMcup f) s := by
  ext x
  simp only [bigMcup_apply, mcup_apply, ← bigMor_snoc]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Append equation for `bigMcup`: `bigMcup (Fin.append f g) = mcup (bigMcup f) (bigMcup g)`. -/
theorem bigMcup_append {m n : ℕ} (f : Fin m → X → Ω) (g : Fin n → X → Ω) :
    bigMcup (Fin.append f g) = mcup (bigMcup f) (bigMcup g) := by
  ext x
  simp only [bigMcup_apply, mcup_apply, ← bigMor_append]
  congr 1
  ext i
  refine Fin.addCases ?_ ?_ i <;> simp

/-- `bang s ≤ s`. -/
theorem bang_le (s : X → Ω) : bang s ≤ s :=
  fun x ↦ ofCourse_le (s x)

/-- `bang (bang s) = bang s`. -/
@[simp, grind =]
theorem bang_bang (s : X → Ω) : bang (bang s) = bang s := by
  ext x
  simp

/-- `bang (acap s t) = mcap (bang s) (bang t)`. -/
theorem bang_acap (s t : X → Ω) : bang (acap s t) = mcap (bang s) (bang t) := by
  ext x
  simp [ofCourse_inf]

/-- `s ≤ whynotSet s`. -/
theorem le_whynotSet (s : X → Ω) : s ≤ whynotSet s :=
  fun x ↦ le_whynot (s x)

/-- `whynotSet (whynotSet s) = whynotSet s`. -/
@[simp, grind =]
theorem whynotSet_whynotSet (s : X → Ω) : whynotSet (whynotSet s) = whynotSet s := by
  ext x
  simp

/-- `whynotSet (acup s t) = mcup (whynotSet s) (whynotSet t)`. -/
theorem whynotSet_acup (s t : X → Ω) :
    whynotSet (acup s t) = mcup (whynotSet s) (whynotSet t) := by
  ext x
  simp [whynot_sup]

/-- Validity of `isDecidable s` holds if and only if excluded middle holds pointwise. -/
theorem valid_isDecidable_iff {s : X → Ω} :
    Valid (isDecidable s) ↔ ∀ x : X, s x ⊔ neg (s x) = ⊤ := by
  simp only [valid_def, isDecidable_def, le_iInf_iff, top_le_iff]

/-- Complement preserves internal decidability: `isDecidable (compl s) = isDecidable s`. -/
@[simp, grind =]
theorem isDecidable_compl (s : X → Ω) : isDecidable (compl s) = isDecidable s := by
  simp only [isDecidable_def, compl_apply, neg_neg, sup_comm]

/-- `univ` is internally decidable: `isDecidable univ = ⊤`. -/
@[simp, grind =]
theorem isDecidable_univ : isDecidable (univ : X → Ω) = ⊤ := by
  simp [isDecidable_def]

/-- `empty` is internally decidable: `isDecidable empty = ⊤`. -/
@[simp, grind =]
theorem isDecidable_empty : isDecidable (empty : X → Ω) = ⊤ := by
  simp [isDecidable_def]

/-- Internal decidability collapses additive intersection into multiplicative intersection:
`isDecidable s ≤ subset (acap s t) (mcap s t)`. -/
theorem isDecidable_le_subset_acap_mcap (s t : X → Ω) :
    isDecidable s ≤ subset (acap s t) (mcap s t) := by
  rw [subset_def, le_iInf_iff]
  intro x
  rw [← mand_le_iff_le_linimp]
  calc
    mand (acap s t x) (isDecidable s)
        ≤ mand (s x ⊓ t x) (s x ⊔ neg (s x)) := mand_mono_right (iInf_le _ x)
    _ = mand (s x ⊓ t x) (s x) ⊔ mand (s x ⊓ t x) (neg (s x)) := mand_sup_distrib _ _ _
    _ ≤ mand (t x) (s x) ⊔ mand (s x) (neg (s x)) :=
      sup_le_sup (mand_mono_left inf_le_right) (mand_mono_left inf_le_left)
    _ = mcap s t x := by rw [mand_comm (t x) (s x), mand_neg_self, sup_bot_eq, mcap_apply]

/-- Internal decidability is preserved by `mand` across `acap`. -/
theorem mand_isDecidable_le_acap (s t : X → Ω) :
    mand (isDecidable s) (isDecidable t) ≤ isDecidable (acap s t) := by
  rw [isDecidable_def (acap s t), le_iInf_iff]
  intro x
  calc
    mand (isDecidable s) (isDecidable t)
        ≤ mand (s x ⊔ neg (s x)) (t x ⊔ neg (t x)) := mand_mono (iInf_le _ x) (iInf_le _ x)
    _ = (mand (s x) (t x) ⊔ mand (s x) (neg (t x))) ⊔
          (mand (neg (s x)) (t x) ⊔ mand (neg (s x)) (neg (t x))) := by
        rw [sup_mand_distrib, mand_sup_distrib, mand_sup_distrib]
    _ ≤ ((s x ⊓ t x) ⊔ neg (t x)) ⊔ (neg (s x) ⊔ neg (s x)) :=
      sup_le_sup
        (sup_le_sup (le_inf (mand_le_left _ _) (mand_le_right _ _)) (mand_le_right _ _))
        (sup_le_sup (mand_le_left _ _) (mand_le_left _ _))
    _ = acap s t x ⊔ neg (acap s t x) := by
      simp only [acap_apply, neg_inf, sup_idem, sup_assoc]
      ac_rfl

/-- Internal decidability is preserved by `mand` across `mcap`. -/
theorem mand_isDecidable_le_mcap (s t : X → Ω) :
    mand (isDecidable s) (isDecidable t) ≤ isDecidable (mcap s t) := by
  rw [isDecidable_def (mcap s t), le_iInf_iff]
  intro x
  have h1 : neg (s x) ≤ neg (mand (s x) (t x)) := (neg_le_neg_iff _ _).mpr (mand_le_left _ _)
  have h2 : neg (t x) ≤ neg (mand (s x) (t x)) := (neg_le_neg_iff _ _).mpr (mand_le_right _ _)
  calc
    mand (isDecidable s) (isDecidable t)
        ≤ mand (s x ⊔ neg (s x)) (t x ⊔ neg (t x)) := mand_mono (iInf_le _ x) (iInf_le _ x)
    _ = (mand (s x) (t x) ⊔ mand (s x) (neg (t x))) ⊔
          (mand (neg (s x)) (t x) ⊔ mand (neg (s x)) (neg (t x))) := by
        rw [sup_mand_distrib, mand_sup_distrib, mand_sup_distrib]
    _ ≤ (mand (s x) (t x) ⊔ neg (t x)) ⊔ (neg (s x) ⊔ neg (s x)) :=
      sup_le_sup (sup_le_sup le_rfl (mand_le_right _ _))
        (sup_le_sup (mand_le_left _ _) (mand_le_left _ _))
    _ ≤ mcap s t x ⊔ neg (mcap s t x) := by
      simp only [mcap_apply, sup_idem]
      exact sup_le (sup_le le_sup_left (le_trans h2 le_sup_right)) (le_trans h1 le_sup_right)

end Calculus

end AffineSet

/-! ### Canonical Boolean models and three-element separation witness -/

namespace AffineAlgebra

/-- Every `CompleteBooleanAlgebra` carries a canonical affine algebra structure with `neg = compl`,
`mand = (· ⊓ ·)`, `linimp = (· ⇨ ·)`, and `ofCourse = id`. -/
@[expose, instance_reducible]
def ofCompleteBooleanAlgebra (B : Type u) [CompleteBooleanAlgebra B] : AffineAlgebra B where
  neg := compl
  mand := (· ⊓ ·)
  linimp := (· ⇨ ·)
  ofCourse := id
  neg_neg := compl_compl
  neg_le_neg_iff _ _ := compl_le_compl_iff_le
  mand_comm := inf_comm
  mand_assoc := inf_assoc
  top_mand := top_inf_eq
  mand_le_iff_le_linimp _ _ _ := by rw [inf_comm, le_himp_iff]
  linimp_eq_neg_mand_neg a b := by rw [himp_eq, compl_inf, compl_compl, sup_comm]
  ofCourse_le _ := le_rfl
  ofCourse_le_idem _ := le_rfl
  ofCourse_le_mand_self _ := le_inf le_rfl le_rfl
  ofCourse_top := le_rfl
  mand_ofCourse_le _ _ := le_rfl
  ofCourse_mono h := h

/-- The canonical two-element Boolean affine algebra on `Bool`. -/
noncomputable instance instAffineAlgebraBool : AffineAlgebra Bool :=
  ofCompleteBooleanAlgebra Bool

/-- In the two-element Boolean affine algebra, excluded middle holds for every element. -/
theorem bool_excluded_middle (a : Bool) : a ⊔ neg a = ⊤ := by
  cases a <;> rfl

/-- In the two-element Boolean affine algebra, `mand` coincides with lattice meet `⊓`. -/
theorem bool_mand_eq_inf (a b : Bool) : mand a b = a ⊓ b := by rfl

/-- The canonical classical affine algebra on `Prop`. -/
instance instAffineAlgebraProp : AffineAlgebra Prop :=
  ofCompleteBooleanAlgebra Prop

/-- Concrete three-element non-Boolean, non-idempotent affine algebra on `Fin 3` (`0 < 1 < 2`):
`neg i = 2 - i`, `mand` has unit `2`, zero `0`, and `1 ⊗ 1 = 0`, and `ofCourse` sends `2 ↦ 2`
and `0, 1 ↦ 0`. -/
noncomputable instance instAffineAlgebraFin3 : AffineAlgebra (Fin 3) where
  neg a := 2 - a
  mand a b := if a = 2 then b else if b = 2 then a else 0
  linimp a b := 2 - (if a = 2 then 2 - b else if 2 - b = 2 then a else 0)
  ofCourse a := if a = 2 then 2 else 0
  neg_neg a := by fin_cases a <;> rfl
  neg_le_neg_iff a b := by fin_cases a <;> fin_cases b <;> decide
  mand_comm a b := by fin_cases a <;> fin_cases b <;> rfl
  mand_assoc a b c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  top_mand a := by fin_cases a <;> rfl
  mand_le_iff_le_linimp a b c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  linimp_eq_neg_mand_neg _ _ := by rfl
  ofCourse_le a := by fin_cases a <;> decide
  ofCourse_le_idem a := by fin_cases a <;> decide
  ofCourse_le_mand_self a := by fin_cases a <;> decide
  ofCourse_top := by decide
  mand_ofCourse_le a b := by fin_cases a <;> fin_cases b <;> decide
  ofCourse_mono {a b} hab := by fin_cases a <;> fin_cases b <;> revert hab <;> decide

/-- `Fin 3` witnesses non-vacuity and strict separation of `AffineAlgebra` from Boolean algebras
and idempotent residuated lattices: at `1 : Fin 3`, `1 ⊔ ¬1 = 1 ≠ ⊤` and `1 ⊗ 1 = 0 ≠ 1 = 1 ⊓ 1`. -/
theorem exists_not_boolean_fin3 :
    ∃ a : Fin 3, a ⊔ neg a ≠ ⊤ ∧ mand a a ≠ a ⊓ a :=
  ⟨1, by decide, by decide⟩

/-- In the three-element affine algebra `Fin 3`, the exponential modality `!` is strictly
smaller than the identity at `1`. -/
theorem exists_ofCourse_lt_fin3 : ∃ a : Fin 3, ofCourse a < a :=
  ⟨1, by decide⟩

end AffineAlgebra

end LinearLogic
