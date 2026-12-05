module

public import PaperLib.Logic.NonClassical.BasicHoop.Filters
public import PaperLib.Logic.NonClassical.BasicHoop.Subvarieties
public import Mathlib.Order.Hom.Lattice

/-!
# External Joins and the Montagna–Ugolini Product-Triple Algebra Construction

This module formalizes external joins (`PaperLib.BasicHoop.ExternalJoin B C`) between a Boolean
algebra `B` and a basic hoop `C`, the canonical external join
`PaperLib.BasicHoop.ExternalJoin.ofMaximalFilter` induced by any maximal filter (ultrafilter) of
`B`, and the Montagna–Ugolini product-triple algebra `PaperLib.BasicHoop.ProductTripleAlg e`
(`B ⊗_{∨_e} C`).

Given an external join `e : PaperLib.BasicHoop.ExternalJoin B C`, we quotient `B × C` by the
congruence `(b₁, c₁) ~ (b₂, c₂) ↔ b₁ = b₂ ∧ e.op b₁ᶜ c₁ = e.op b₂ᶜ c₂` and equip the quotient
`PaperLib.BasicHoop.ProductTripleAlg e` with its canonical `BLAlgebra` structure. When `C` is a
cancellative basic hoop (`PaperLib.BasicHoop.IsCancellativeHoop C`), we prove that
`ProductTripleAlg e` is a product BL-algebra (`PaperLib.BLAlgebra.IsProductAlgebra`). We further
establish the canonical embeddings of `B` onto the Boolean skeleton
`PaperLib.BLAlgebra.booleanSkeleton (ProductTripleAlg e)` and of `C` onto the radical
`PaperLib.BLAlgebra.radical (ProductTripleAlg e)` (which also coincides with the dense subreduct
when `C` is cancellative), verify the multiplicative and meet decompositions
`mk e b c = mk e b 1 * mk e ⊤ c = mk e b 1 ⊓ mk e ⊤ c` and the join recovery
`mk e b 1 ⊔ mk e ⊤ c = mk e ⊤ (e.op b c)`, and verify non-vacuity on
`(Bool × Bool, ResiduatedLattice.NonposIntRL)`.

## Main declarations

- `PaperLib.BasicHoop.ExternalJoin`, `PaperLib.BasicHoop.ExternalJoin.hEnd`,
  `PaperLib.BasicHoop.ExternalJoin.kHom`: external joins between a Boolean algebra `B` and a basic
  hoop `C`, their induced hoop endomorphisms `h_b` and lattice homomorphisms `k_c`, and derived
  equational laws.
- `PaperLib.BasicHoop.ExternalJoin.filterOp`,
  `PaperLib.BasicHoop.ExternalJoin.ofMaximalFilter`: the external join induced by a maximal filter
  `M` of a Boolean algebra `B`.
- `PaperLib.BasicHoop.ProductTripleAlg`, `PaperLib.BasicHoop.ProductTripleAlg.mk`,
  `PaperLib.BasicHoop.ProductTripleAlg.fst`, `PaperLib.BasicHoop.ProductTripleAlg.snd`,
  `PaperLib.BasicHoop.ProductTripleAlg.instBLAlgebra`: the Montagna–Ugolini product-triple quotient
  algebra `B ⊗_{∨_e} C`, its coordinate projections, and its `BLAlgebra` structure.
- `PaperLib.BasicHoop.ProductTripleAlg.isProductAlgebra`: `ProductTripleAlg e` is a product
  BL-algebra whenever `C` is a cancellative basic hoop.
- `PaperLib.BasicHoop.ProductTripleAlg.cancEmbed`,
  `PaperLib.BasicHoop.ProductTripleAlg.boolEmbed`,
  `PaperLib.BasicHoop.ProductTripleAlg.topSliceFilter`,
  `PaperLib.BasicHoop.ProductTripleAlg.radical_eq_topSliceFilter`,
  `PaperLib.BasicHoop.ProductTripleAlg.mem_booleanSkeleton_iff`,
  `PaperLib.BasicHoop.ProductTripleAlg.boolEquivSkeleton`,
  `PaperLib.BasicHoop.ProductTripleAlg.cancEquivTopSlice`: structural identification of the radical,
  dense subreduct, and Boolean skeleton of `ProductTripleAlg e`, together with multiplicative, meet,
  and join decompositions.

## References

* P. Hájek, L. Godo, and F. Esteva, *A complete many-valued logic with product-conjunction*,
  Archive for Mathematical Logic **35** (1996), 191–208, doi:10.1007/bf01268618.
* P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra **181** (2003), 105–129, doi:10.1016/s0022-4049(02)00329-8.
* W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis **43**
  (2000), 233–257, doi:10.1007/s000120050156.
* U. Höhle, *Metamathematics of fuzzy logic*, Fuzzy Sets and Systems **132** (2002),
  doi:10.1016/s0165-0114(02)00356-1.
-/

public section

namespace PaperLib

open BasicHoop

namespace BasicHoop

section ExternalJoinDef

/-- An external join between a Boolean algebra `B` and a basic hoop `C` is a binary operation
`op : B → C → C` such that each slice `op b` is a hoop endomorphism of `C`, each slice
`fun b ↦ op b c` is a lattice homomorphism `B → C`, `⊥` acts as the identity and `⊤` acts
constantly as `1`, joins satisfy `op b₁ c₁ ⊔ op b₂ c₂ = op (b₁ ⊔ b₂) (c₁ ⊔ c₂) =
op b₁ (op b₂ (c₁ ⊔ c₂))`, and right multiplication satisfies
`op b c₁ * c₂ = op bᶜ c₂ ⊓ op b (c₁ * c₂)`. -/
@[ext]
structure ExternalJoin (B C : Type*) [_root_.BooleanAlgebra B] [BasicHoop C] where
  /-- Underlying binary external-join map `B → C → C`. -/
  op : B → C → C
  /-- Each right slice `op b` preserves `1`. -/
  op_one_right : ∀ b : B, op b 1 = 1
  /-- Each right slice `op b` preserves hoop multiplication `*`. -/
  op_mul : ∀ (b : B) (c₁ c₂ : C), op b (c₁ * c₂) = op b c₁ * op b c₂
  /-- Each right slice `op b` preserves hoop residuation `↠`. -/
  op_resid : ∀ (b : B) (c₁ c₂ : C), op b (c₁ ↠ c₂) = (op b c₁ ↠ op b c₂)
  /-- Each left slice `fun b ↦ op b c` preserves lattice meet `⊓`. -/
  op_inf_left : ∀ (b₁ b₂ : B) (c : C), op (b₁ ⊓ b₂) c = op b₁ c ⊓ op b₂ c
  /-- Each left slice `fun b ↦ op b c` preserves lattice join `⊔`. -/
  op_sup_left : ∀ (b₁ b₂ : B) (c : C), op (b₁ ⊔ b₂) c = op b₁ c ⊔ op b₂ c
  /-- The bottom element `⊥ ∈ B` acts as the identity on `C`. -/
  bot_op : ∀ c : C, op ⊥ c = c
  /-- The top element `⊤ ∈ B` acts constantly as `1` on `C`. -/
  top_op : ∀ c : C, op ⊤ c = 1
  /-- Joint-join law: `op b₁ c₁ ⊔ op b₂ c₂ = op (b₁ ⊔ b₂) (c₁ ⊔ c₂)`. -/
  op_sup_eq_op_sup : ∀ (b₁ b₂ : B) (c₁ c₂ : C), op b₁ c₁ ⊔ op b₂ c₂ = op (b₁ ⊔ b₂) (c₁ ⊔ c₂)
  /-- Iterated-join law: `op (b₁ ⊔ b₂) (c₁ ⊔ c₂) = op b₁ (op b₂ (c₁ ⊔ c₂))`. -/
  op_sup_eq_op_op : ∀ (b₁ b₂ : B) (c₁ c₂ : C), op (b₁ ⊔ b₂) (c₁ ⊔ c₂) = op b₁ (op b₂ (c₁ ⊔ c₂))
  /-- Mixed multiplication-meet law: `op b c₁ * c₂ = op bᶜ c₂ ⊓ op b (c₁ * c₂)`. -/
  op_mul_right : ∀ (b : B) (c₁ c₂ : C), op b c₁ * c₂ = op bᶜ c₂ ⊓ op b (c₁ * c₂)

namespace ExternalJoin

attribute [simp, grind =] op_one_right bot_op top_op

section DerivedLaws

variable {B C : Type*} [_root_.BooleanAlgebra B] [BasicHoop C] (e : ExternalJoin B C)

/-- The hoop endomorphism `h_b : C → C` (`c ↦ e.op b c`) associated to `b : B`. -/
@[expose]
def hEnd (b : B) : BasicHoop.Hom C C where
  toFun := e.op b
  map_one' := e.op_one_right b
  map_mul' := e.op_mul b
  map_resid' := e.op_resid b

lemma hEnd_def (b : B) :
    e.hEnd b = ⟨e.op b, e.op_one_right b, e.op_mul b, e.op_resid b⟩ := rfl

@[simp, grind =] lemma hEnd_apply (b : B) (c : C) : e.hEnd b c = e.op b c := rfl

/-- The lattice homomorphism `k_c : B → C` (`b ↦ e.op b c`) associated to `c : C`. -/
@[expose]
def kHom (c : C) : LatticeHom B C where
  toFun b := e.op b c
  map_sup' b₁ b₂ := e.op_sup_left b₁ b₂ c
  map_inf' b₁ b₂ := e.op_inf_left b₁ b₂ c

lemma kHom_def (c : C) :
    e.kHom c = ⟨⟨fun b ↦ e.op b c, fun b₁ b₂ ↦ e.op_sup_left b₁ b₂ c⟩,
      fun b₁ b₂ ↦ e.op_inf_left b₁ b₂ c⟩ := rfl

@[simp, grind =] lemma kHom_apply (c : C) (b : B) : e.kHom c b = e.op b c := rfl

/-- Each right slice `e.op b` preserves lattice meet `⊓`. -/
theorem op_inf_right (b : B) (c₁ c₂ : C) : e.op b (c₁ ⊓ c₂) = e.op b c₁ ⊓ e.op b c₂ :=
  (e.hEnd b).map_inf c₁ c₂

/-- Each right slice `e.op b` preserves lattice join `⊔`. -/
theorem op_sup_right (b : B) (c₁ c₂ : C) : e.op b (c₁ ⊔ c₂) = e.op b c₁ ⊔ e.op b c₂ :=
  (e.hEnd b).map_sup c₁ c₂

/-- Each left slice `fun b ↦ e.op b c` is monotone. -/
theorem monotone_left (c : C) : Monotone (fun b ↦ e.op b c) := fun b₁ b₂ hab ↦ by
  dsimp only
  rw [← sup_eq_right.mpr hab, e.op_sup_left]
  exact le_sup_left (a := e.op b₁ c) (b := e.op b₂ c)

/-- Each right slice `e.op b` is monotone. -/
theorem monotone_right (b : B) : Monotone (e.op b) :=
  (e.hEnd b).monotone

/-- Joint monotonicity of `e.op` in both arguments. -/
lemma op_le_op {b₁ b₂ : B} {c₁ c₂ : C} (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    e.op b₁ c₁ ≤ e.op b₂ c₂ :=
  (e.monotone_left c₁ hb).trans (e.monotone_right b₂ hc)

/-- Every external join is inflationary in its hoop argument: `c ≤ e.op b c`. -/
theorem le_op (b : B) (c : C) : c ≤ e.op b c :=
  (e.bot_op c).symm.trans_le (e.monotone_left c bot_le)

/-- Iterated external joins combine via Boolean join: `e.op b₁ (e.op b₂ c) = e.op (b₁ ⊔ b₂) c`. -/
theorem op_op_eq_op_sup (b₁ b₂ : B) (c : C) : e.op b₁ (e.op b₂ c) = e.op (b₁ ⊔ b₂) c := by
  have h := (e.op_sup_eq_op_op b₁ b₂ c c).symm
  rwa [sup_idem] at h

/-- Idempotence of each right slice: `e.op b (e.op b c) = e.op b c`. -/
@[simp, grind =]
theorem op_op_self (b : B) (c : C) : e.op b (e.op b c) = e.op b c := by
  rw [e.op_op_eq_op_sup, sup_idem]

/-- Commutativity of iterated external joins: `e.op b₁ (e.op b₂ c) = e.op b₂ (e.op b₁ c)`. -/
theorem op_op_comm (b₁ b₂ : B) (c : C) : e.op b₁ (e.op b₂ c) = e.op b₂ (e.op b₁ c) := by
  rw [e.op_op_eq_op_sup, sup_comm, ← e.op_op_eq_op_sup]

/-- Complementary external joins collapse to `1`: `e.op bᶜ (e.op b c) = 1`. -/
@[simp, grind =]
theorem op_compl_op (b : B) (c : C) : e.op bᶜ (e.op b c) = 1 := by
  rw [e.op_op_eq_op_sup, compl_sup_eq_top, e.top_op]

/-- Complementary external joins collapse to `1`: `e.op b (e.op bᶜ c) = 1`. -/
@[simp, grind =]
theorem op_op_compl (b : B) (c : C) : e.op b (e.op bᶜ c) = 1 := by
  rw [e.op_op_eq_op_sup, sup_compl_eq_top, e.top_op]

/-- Applying `e.op bᶜ` absorbs an `e.op b` factor in a product:
`e.op bᶜ (e.op b c₁ * c₂) = e.op bᶜ c₂`. -/
theorem op_compl_mul_eq (b : B) (c₁ c₂ : C) : e.op bᶜ (e.op b c₁ * c₂) = e.op bᶜ c₂ := by
  rw [e.op_mul, e.op_compl_op, one_mul]

end DerivedLaws

section FilterOp

variable {B C : Type*} [BasicHoop C]

/-- The binary operation `B → C → C` induced by a subset `M ⊆ B`, sending `(b, c)` to `1` if
`b ∈ M` and to `c` otherwise. -/
@[expose]
noncomputable def filterOp (M : Set B) (b : B) (c : C) : C :=
  by classical exact if b ∈ M then 1 else c

lemma filterOp_def (M : Set B) (b : B) (c : C) :
    filterOp M b c = @ite C (b ∈ M) (Classical.propDecidable _) 1 c := rfl

@[simp, grind =]
lemma filterOp_of_mem {M : Set B} {b : B} (hb : b ∈ M) (c : C) : filterOp M b c = 1 := by
  classical
  dsimp only [filterOp]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hb h

@[simp, grind =]
lemma filterOp_of_notMem {M : Set B} {b : B} (hb : b ∉ M) (c : C) : filterOp M b c = c := by
  classical
  dsimp only [filterOp]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hb

end FilterOp

section MaximalFilterExternalJoin

variable {B C : Type*} [_root_.BooleanAlgebra B] [BasicHoop C]

/-- Every maximal filter `M` of a Boolean algebra `B` induces an external join
`ExternalJoin.ofMaximalFilter M hM : ExternalJoin B C` given by `b ∨_M c = 1` for `b ∈ M` and
`b ∨_M c = c` for `b ∉ M`. -/
@[expose]
noncomputable def ofMaximalFilter (M : Set B)
    (hM : @BLAlgebra.IsMaximalFilter B (BooleanAlgebra.toBLAlgebra B) M) :
    ExternalJoin B C where
  op := filterOp M
  op_one_right b := by by_cases hb : b ∈ M <;> simp [hb]
  op_mul b c₁ c₂ := by by_cases hb : b ∈ M <;> simp [hb]
  op_resid b c₁ c₂ := by by_cases hb : b ∈ M <;> simp [hb]
  op_inf_left b₁ b₂ c := by
    let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
    by_cases hb₁ : b₁ ∈ M
    · by_cases hb₂ : b₂ ∈ M
      · have hinf : b₁ ⊓ b₂ ∈ M := hM.isFilter.mul_mem hb₁ hb₂
        simp [hb₁, hb₂, hinf]
      · have hinf : b₁ ⊓ b₂ ∉ M := fun h ↦ hb₂ (hM.isFilter.mem_of_le h inf_le_right)
        simp [hb₁, hb₂, hinf, one_eq_top]
    · have hinf : b₁ ⊓ b₂ ∉ M := fun h ↦ hb₁ (hM.isFilter.mem_of_le h inf_le_left)
      by_cases hb₂ : b₂ ∈ M <;> simp [hb₁, hb₂, hinf, one_eq_top]
  op_sup_left b₁ b₂ c := by
    have hsup := BooleanAlgebra.IsMaximalFilter.sup_mem_iff hM (a := b₁) (b := b₂)
    by_cases hb₁ : b₁ ∈ M
    · have h12 : b₁ ⊔ b₂ ∈ M := hsup.mpr (Or.inl hb₁)
      simp [hb₁, h12, one_eq_top]
    · by_cases hb₂ : b₂ ∈ M
      · have h12 : b₁ ⊔ b₂ ∈ M := hsup.mpr (Or.inr hb₂)
        simp [hb₁, hb₂, h12, one_eq_top]
      · have h12 : b₁ ⊔ b₂ ∉ M := fun h ↦ (hsup.mp h).elim hb₁ hb₂
        simp [hb₁, hb₂, h12]
  bot_op c := by
    let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
    have hbot : (⊥ : B) ∉ M := hM.zero_notMem
    exact filterOp_of_notMem hbot c
  top_op c := by
    let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
    have htop : (⊤ : B) ∈ M := hM.isFilter.one_mem
    exact filterOp_of_mem htop c
  op_sup_eq_op_sup b₁ b₂ c₁ c₂ := by
    have hsup := BooleanAlgebra.IsMaximalFilter.sup_mem_iff hM (a := b₁) (b := b₂)
    by_cases hb₁ : b₁ ∈ M
    · have h12 : b₁ ⊔ b₂ ∈ M := hsup.mpr (Or.inl hb₁)
      simp [hb₁, h12, one_eq_top]
    · by_cases hb₂ : b₂ ∈ M
      · have h12 : b₁ ⊔ b₂ ∈ M := hsup.mpr (Or.inr hb₂)
        simp [hb₁, hb₂, h12, one_eq_top]
      · have h12 : b₁ ⊔ b₂ ∉ M := fun h ↦ (hsup.mp h).elim hb₁ hb₂
        simp [hb₁, hb₂, h12]
  op_sup_eq_op_op b₁ b₂ c₁ c₂ := by
    have hsup := BooleanAlgebra.IsMaximalFilter.sup_mem_iff hM (a := b₁) (b := b₂)
    by_cases hb₁ : b₁ ∈ M
    · have h12 : b₁ ⊔ b₂ ∈ M := hsup.mpr (Or.inl hb₁)
      simp [hb₁, h12]
    · by_cases hb₂ : b₂ ∈ M
      · have h12 : b₁ ⊔ b₂ ∈ M := hsup.mpr (Or.inr hb₂)
        simp [hb₁, hb₂, h12]
      · have h12 : b₁ ⊔ b₂ ∉ M := fun h ↦ (hsup.mp h).elim hb₁ hb₂
        simp [hb₁, hb₂, h12]
  op_mul_right b c₁ c₂ := by
    have hcompl := BooleanAlgebra.IsMaximalFilter.compl_mem_iff_not_mem hM (a := b)
    by_cases hb : b ∈ M
    · have hbc : bᶜ ∉ M := fun h ↦ hcompl.mp h hb
      rw [filterOp_of_mem hb, filterOp_of_notMem hbc, filterOp_of_mem hb, one_mul, one_eq_top,
        inf_top_eq]
    · have hbc : bᶜ ∈ M := hcompl.mpr hb
      rw [filterOp_of_notMem hb, filterOp_of_mem hbc, filterOp_of_notMem hb, one_eq_top,
        top_inf_eq]

@[simp, grind =]
lemma ofMaximalFilter_op (M : Set B)
    (hM : @BLAlgebra.IsMaximalFilter B (BooleanAlgebra.toBLAlgebra B) M) (b : B) (c : C) :
    (ofMaximalFilter (C := C) M hM).op b c = filterOp M b c := rfl

end MaximalFilterExternalJoin

end ExternalJoin

end ExternalJoinDef

section ProductTripleConstruction

variable {B C : Type*} [_root_.BooleanAlgebra B] [BasicHoop C]

/-- Equivalence relation on `B × C` defining the Montagna–Ugolini product-triple quotient:
`(b₁, c₁) ~ (b₂, c₂)` iff `b₁ = b₂` and `e.op b₁ᶜ c₁ = e.op b₂ᶜ c₂`. -/
@[expose]
def ProductTripleAlg.rel (e : ExternalJoin B C) (p q : B × C) : Prop :=
  p.1 = q.1 ∧ e.op p.1ᶜ p.2 = e.op q.1ᶜ q.2

@[grind =]
lemma ProductTripleAlg.rel_iff (e : ExternalJoin B C) {p q : B × C} :
    ProductTripleAlg.rel e p q ↔ p.1 = q.1 ∧ e.op p.1ᶜ p.2 = e.op q.1ᶜ q.2 := Iff.rfl

/-- Setoid on `B × C` induced by `ProductTripleAlg.rel e`. -/
@[expose]
def ProductTripleAlg.setoid (e : ExternalJoin B C) : Setoid (B × C) where
  r := ProductTripleAlg.rel e
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, rfl⟩,
     fun h ↦ ⟨h.1.symm, h.2.symm⟩,
     fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

/-- The Montagna–Ugolini product-triple algebra `B ⊗_{∨_e} C` associated to an external join
`e : ExternalJoin B C`, realized as the quotient of `B × C` modulo `ProductTripleAlg.setoid e`. -/
@[expose]
def ProductTripleAlg (e : ExternalJoin B C) : Type _ :=
  Quotient (ProductTripleAlg.setoid e)

namespace ProductTripleAlg

variable {e : ExternalJoin B C}

/-- Quotient class `[b, c]` in `ProductTripleAlg e`. -/
@[expose]
def mk (e : ExternalJoin B C) (b : B) (c : C) : ProductTripleAlg e :=
  Quotient.mk (ProductTripleAlg.setoid e) (b, c)

lemma mk_def (e : ExternalJoin B C) (b : B) (c : C) :
    mk e b c = Quotient.mk (ProductTripleAlg.setoid e) (b, c) := rfl

/-- Induction principle for `ProductTripleAlg e` on pair representatives `mk e b c`. -/
theorem ind {motive : ProductTripleAlg e → Prop} (h : ∀ (b : B) (c : C), motive (mk e b c))
    (x : ProductTripleAlg e) : motive x :=
  Quotient.ind (fun ⟨b, c⟩ ↦ h b c) x

/-- Quotient soundness for `ProductTripleAlg.mk`. -/
theorem sound {b₁ b₂ : B} {c₁ c₂ : C} (hb : b₁ = b₂) (hc : e.op b₁ᶜ c₁ = e.op b₂ᶜ c₂) :
    mk e b₁ c₁ = mk e b₂ c₂ :=
  Quotient.sound ⟨hb, hc⟩

/-- Equality criterion in `ProductTripleAlg e`:
`mk e b₁ c₁ = mk e b₂ c₂ ↔ b₁ = b₂ ∧ e.op b₁ᶜ c₁ = e.op b₂ᶜ c₂`. -/
@[grind =]
theorem mk_eq_mk_iff {b₁ b₂ : B} {c₁ c₂ : C} :
    mk e b₁ c₁ = mk e b₂ c₂ ↔ b₁ = b₂ ∧ e.op b₁ᶜ c₁ = e.op b₂ᶜ c₂ :=
  Quotient.eq (r := ProductTripleAlg.setoid e)

/-- Replacing `c` by `e.op bᶜ c` does not change the class `mk e b c`. -/
lemma mk_eq_mk_op_compl (b : B) (c : C) : mk e b c = mk e b (e.op bᶜ c) :=
  sound rfl (e.op_op_self bᶜ c).symm

/-- First (Boolean) coordinate projection `ProductTripleAlg e → B`. -/
@[expose]
def fst (x : ProductTripleAlg e) : B :=
  Quotient.lift (s := setoid e) _root_.Prod.fst (fun _ _ h ↦ h.1) x

lemma fst_def (x : ProductTripleAlg e) :
    x.fst = Quotient.lift (s := setoid e) _root_.Prod.fst (fun _ _ h ↦ h.1) x := rfl

@[simp, grind =]
lemma fst_mk (b : B) (c : C) : (mk e b c).fst = b := rfl

/-- Canonicalized second (hoop) coordinate `ProductTripleAlg e → C`, sending `mk e b c` to
`e.op bᶜ c`. -/
@[expose]
def snd (x : ProductTripleAlg e) : C :=
  Quotient.lift (s := setoid e) (fun p : B × C ↦ e.op p.1ᶜ p.2) (fun _ _ h ↦ h.2) x

lemma snd_def (x : ProductTripleAlg e) :
    x.snd = Quotient.lift (s := setoid e) (fun p : B × C ↦ e.op p.1ᶜ p.2) (fun _ _ h ↦ h.2) x :=
  rfl

@[simp, grind =]
lemma snd_mk (b : B) (c : C) : (mk e b c).snd = e.op bᶜ c := rfl

/-- Reconstruction of any element of `ProductTripleAlg e` from its `fst` and `snd` coordinates. -/
theorem mk_fst_snd (x : ProductTripleAlg e) : mk e x.fst x.snd = x := by
  induction x using ind with | h b c =>
  exact (mk_eq_mk_op_compl b c).symm

private lemma pairLe_trans {p q r : B × C}
    (hpq : p.1 ≤ q.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ q.2)
    (hqr : q.1 ≤ r.1 ∧ e.op q.1ᶜ q.2 ≤ e.op q.1ᶜ r.2) :
    p.1 ≤ r.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ r.2 := by
  refine ⟨hpq.1.trans hqr.1, ?_⟩
  have hsup : p.1ᶜ ⊔ q.1ᶜ = p.1ᶜ := sup_eq_left.mpr (compl_le_compl hpq.1)
  calc
    e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ q.2 := hpq.2
    _ = e.op (p.1ᶜ ⊔ q.1ᶜ) q.2 := by rw [hsup]
    _ = e.op p.1ᶜ (e.op q.1ᶜ q.2) := (e.op_op_eq_op_sup p.1ᶜ q.1ᶜ q.2).symm
    _ ≤ e.op p.1ᶜ (e.op q.1ᶜ r.2) := e.monotone_right p.1ᶜ hqr.2
    _ = e.op (p.1ᶜ ⊔ q.1ᶜ) r.2 := e.op_op_eq_op_sup p.1ᶜ q.1ᶜ r.2
    _ = e.op p.1ᶜ r.2 := by rw [hsup]

private lemma rel_iff_le_and_le {p q : B × C} :
    rel e p q ↔ (p.1 ≤ q.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ q.2) ∧
      (q.1 ≤ p.1 ∧ e.op q.1ᶜ q.2 ≤ e.op q.1ᶜ p.2) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.le, h1 ▸ h2.le⟩, ⟨h1.ge, h1 ▸ h2.ge⟩⟩
  · rintro ⟨⟨hpq1, hpq2⟩, ⟨hqp1, hqp2⟩⟩
    have h1 : p.1 = q.1 := le_antisymm hpq1 hqp1
    refine ⟨h1, le_antisymm ?_ ?_⟩
    · rw [← h1]; exact hpq2
    · rw [h1]; exact hqp2

/-- Compatibility of the pair preorder with `ProductTripleAlg.rel e`. -/
theorem rel_le_congr {p₁ p₂ q₁ q₂ : B × C} (hp : rel e p₁ p₂) (hq : rel e q₁ q₂) :
    (p₁.1 ≤ q₁.1 ∧ e.op p₁.1ᶜ p₁.2 ≤ e.op p₁.1ᶜ q₁.2) ↔
      (p₂.1 ≤ q₂.1 ∧ e.op p₂.1ᶜ p₂.2 ≤ e.op p₂.1ᶜ q₂.2) := by
  have hp' := rel_iff_le_and_le.mp hp
  have hq' := rel_iff_le_and_le.mp hq
  exact ⟨fun h ↦ pairLe_trans hp'.2 (pairLe_trans h hq'.1),
    fun h ↦ pairLe_trans hp'.1 (pairLe_trans h hq'.2)⟩

private lemma pairLe_inf {p q r : B × C}
    (hp : r.1 ≤ p.1 ∧ e.op r.1ᶜ r.2 ≤ e.op r.1ᶜ p.2)
    (hq : r.1 ≤ q.1 ∧ e.op r.1ᶜ r.2 ≤ e.op r.1ᶜ q.2) :
    r.1 ≤ p.1 ⊓ q.1 ∧ e.op r.1ᶜ r.2 ≤ e.op r.1ᶜ (p.2 ⊓ q.2) := by
  refine ⟨le_inf hp.1 hq.1, ?_⟩
  rw [e.op_inf_right]
  exact le_inf hp.2 hq.2

/-- Compatibility of coordinatewise meet with `ProductTripleAlg.rel e`. -/
theorem rel_inf_congr {p₁ p₂ q₁ q₂ : B × C} (hp : rel e p₁ p₂) (hq : rel e q₁ q₂) :
    rel e (p₁.1 ⊓ q₁.1, p₁.2 ⊓ q₁.2) (p₂.1 ⊓ q₂.1, p₂.2 ⊓ q₂.2) := by
  rw [rel_iff_le_and_le]
  have hp' := rel_iff_le_and_le.mp hp
  have hq' := rel_iff_le_and_le.mp hq
  exact ⟨pairLe_inf
      (pairLe_trans ⟨inf_le_left, e.monotone_right _ inf_le_left⟩ hp'.1)
      (pairLe_trans ⟨inf_le_right, e.monotone_right _ inf_le_right⟩ hq'.1),
    pairLe_inf
      (pairLe_trans ⟨inf_le_left, e.monotone_right _ inf_le_left⟩ hp'.2)
      (pairLe_trans ⟨inf_le_right, e.monotone_right _ inf_le_right⟩ hq'.2)⟩

private lemma bool_sup_meet_id (a b : B) :
    ((aᶜ ⊔ bᶜ) ⊓ (a ⊔ bᶜ)) ⊓ (aᶜ ⊔ b) = (a ⊔ b)ᶜ := by
  rw [← sup_inf_right, compl_inf_eq_bot, bot_sup_eq, inf_sup_left, compl_inf_self, sup_bot_eq,
    inf_comm, compl_sup]

private lemma pairLe_sup_left (p q : B × C) :
    p.1 ≤ p.1 ⊔ q.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ
      (e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ⊓ e.op (p.1 ⊔ q.1ᶜ) q.2 ⊓ e.op (p.1ᶜ ⊔ q.1) p.2) := by
  refine ⟨le_sup_left, ?_⟩
  rw [e.op_inf_right, e.op_inf_right, e.op_op_eq_op_sup, e.op_op_eq_op_sup, e.op_op_eq_op_sup]
  refine le_inf (le_inf ?_ ?_) ?_
  · rw [← sup_assoc, sup_idem]
    exact e.op_le_op le_sup_left le_sup_left
  · rw [← sup_assoc, compl_sup_eq_top, top_sup_eq, e.top_op]
    exact le_one _
  · rw [← sup_assoc, sup_idem]
    exact e.monotone_left p.2 le_sup_left

private lemma pairLe_sup_right (p q : B × C) :
    q.1 ≤ p.1 ⊔ q.1 ∧ e.op q.1ᶜ q.2 ≤ e.op q.1ᶜ
      (e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ⊓ e.op (p.1 ⊔ q.1ᶜ) q.2 ⊓ e.op (p.1ᶜ ⊔ q.1) p.2) := by
  refine ⟨le_sup_right, ?_⟩
  rw [e.op_inf_right, e.op_inf_right, e.op_op_eq_op_sup, e.op_op_eq_op_sup, e.op_op_eq_op_sup]
  refine le_inf (le_inf ?_ ?_) ?_
  · rw [sup_left_comm, sup_idem]
    exact e.op_le_op le_sup_right le_sup_right
  · rw [sup_left_comm, sup_idem]
    exact e.monotone_left q.2 le_sup_right
  · rw [sup_left_comm, compl_sup_eq_top, sup_top_eq, e.top_op]
    exact le_one _

private lemma pairSup_le {p q r : B × C}
    (hp : p.1 ≤ r.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ r.2)
    (hq : q.1 ≤ r.1 ∧ e.op q.1ᶜ q.2 ≤ e.op q.1ᶜ r.2) :
    p.1 ⊔ q.1 ≤ r.1 ∧ e.op (p.1 ⊔ q.1)ᶜ
      (e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ⊓ e.op (p.1 ⊔ q.1ᶜ) q.2 ⊓ e.op (p.1ᶜ ⊔ q.1) p.2) ≤
      e.op (p.1 ⊔ q.1)ᶜ r.2 := by
  refine ⟨sup_le hp.1 hq.1, ?_⟩
  have h1 : e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ≤ e.op (p.1ᶜ ⊔ q.1ᶜ) r.2 := by
    rw [← e.op_sup_eq_op_sup, e.op_sup_left]
    exact sup_le_sup hp.2 hq.2
  have h2 : e.op (p.1 ⊔ q.1ᶜ) q.2 ≤ e.op (p.1 ⊔ q.1ᶜ) r.2 := by
    rw [← e.op_op_eq_op_sup, ← e.op_op_eq_op_sup]
    exact e.monotone_right p.1 hq.2
  have h3 : e.op (p.1ᶜ ⊔ q.1) p.2 ≤ e.op (p.1ᶜ ⊔ q.1) r.2 := by
    rw [sup_comm p.1ᶜ q.1, ← e.op_op_eq_op_sup, ← e.op_op_eq_op_sup]
    exact e.monotone_right q.1 hp.2
  have hinner : e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ⊓ e.op (p.1 ⊔ q.1ᶜ) q.2 ⊓ e.op (p.1ᶜ ⊔ q.1) p.2 ≤
      e.op (p.1 ⊔ q.1)ᶜ r.2 := by
    calc
      e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ⊓ e.op (p.1 ⊔ q.1ᶜ) q.2 ⊓ e.op (p.1ᶜ ⊔ q.1) p.2
        ≤ e.op (p.1ᶜ ⊔ q.1ᶜ) r.2 ⊓ e.op (p.1 ⊔ q.1ᶜ) r.2 ⊓ e.op (p.1ᶜ ⊔ q.1) r.2 :=
          inf_le_inf (inf_le_inf h1 h2) h3
      _ = e.op (((p.1ᶜ ⊔ q.1ᶜ) ⊓ (p.1 ⊔ q.1ᶜ)) ⊓ (p.1ᶜ ⊔ q.1)) r.2 := by
          rw [← e.op_inf_left, ← e.op_inf_left]
      _ = e.op (p.1 ⊔ q.1)ᶜ r.2 := by rw [bool_sup_meet_id]
  exact (e.monotone_right (p.1 ⊔ q.1)ᶜ hinner).trans_eq (e.op_op_self _ _)

/-- Compatibility of the product-triple join operation with `ProductTripleAlg.rel e`. -/
theorem rel_sup_congr {p₁ p₂ q₁ q₂ : B × C} (hp : rel e p₁ p₂) (hq : rel e q₁ q₂) :
    rel e
      (p₁.1 ⊔ q₁.1, e.op (p₁.1ᶜ ⊔ q₁.1ᶜ) (p₁.2 ⊔ q₁.2) ⊓ e.op (p₁.1 ⊔ q₁.1ᶜ) q₁.2 ⊓
        e.op (p₁.1ᶜ ⊔ q₁.1) p₁.2)
      (p₂.1 ⊔ q₂.1, e.op (p₂.1ᶜ ⊔ q₂.1ᶜ) (p₂.2 ⊔ q₂.2) ⊓ e.op (p₂.1 ⊔ q₂.1ᶜ) q₂.2 ⊓
        e.op (p₂.1ᶜ ⊔ q₂.1) p₂.2) := by
  rw [rel_iff_le_and_le]
  have hp' := rel_iff_le_and_le.mp hp
  have hq' := rel_iff_le_and_le.mp hq
  exact ⟨pairSup_le (pairLe_trans hp'.1 (pairLe_sup_left p₂ q₂))
      (pairLe_trans hq'.1 (pairLe_sup_right p₂ q₂)),
    pairSup_le (pairLe_trans hp'.2 (pairLe_sup_left p₁ q₁))
      (pairLe_trans hq'.2 (pairLe_sup_right p₁ q₁))⟩

/-- Compatibility of coordinatewise multiplication with `ProductTripleAlg.rel e`. -/
theorem rel_mul_congr {p₁ p₂ q₁ q₂ : B × C} (hp : rel e p₁ p₂) (hq : rel e q₁ q₂) :
    rel e (p₁.1 ⊓ q₁.1, p₁.2 * q₁.2) (p₂.1 ⊓ q₂.1, p₂.2 * q₂.2) := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  refine ⟨congrArg₂ (· ⊓ ·) hp1 hq1, ?_⟩
  change e.op (p₁.1 ⊓ q₁.1)ᶜ (p₁.2 * q₁.2) = e.op (p₂.1 ⊓ q₂.1)ᶜ (p₂.2 * q₂.2)
  rw [compl_inf, compl_inf, e.op_mul, e.op_mul]
  have hl : e.op (p₁.1ᶜ ⊔ q₁.1ᶜ) p₁.2 = e.op (p₂.1ᶜ ⊔ q₂.1ᶜ) p₂.2 := by
    rw [sup_comm p₁.1ᶜ q₁.1ᶜ, sup_comm p₂.1ᶜ q₂.1ᶜ, ← e.op_op_eq_op_sup, ← e.op_op_eq_op_sup,
      hq1, hp2]
  have hr : e.op (p₁.1ᶜ ⊔ q₁.1ᶜ) q₁.2 = e.op (p₂.1ᶜ ⊔ q₂.1ᶜ) q₂.2 := by
    rw [← e.op_op_eq_op_sup, ← e.op_op_eq_op_sup, hp1, hq2]
  rw [hl, hr]

private lemma bool_compl_himp_sup (a b : B) : (a ⇨ b)ᶜ ⊔ aᶜ = aᶜ ⊔ bᶜ := by
  rw [himp_eq, compl_sup, compl_compl, sup_inf_right, sup_compl_eq_top, inf_top_eq, sup_comm]

/-- Compatibility of the product-triple residuation operation with `ProductTripleAlg.rel e`. -/
theorem rel_resid_congr {p₁ p₂ q₁ q₂ : B × C} (hp : rel e p₁ p₂) (hq : rel e q₁ q₂) :
    rel e (p₁.1 ⇨ q₁.1, e.op p₁.1ᶜ (p₁.2 ↠ q₁.2))
      (p₂.1 ⇨ q₂.1, e.op p₂.1ᶜ (p₂.2 ↠ q₂.2)) := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  refine ⟨congrArg₂ (· ⇨ ·) hp1 hq1, ?_⟩
  change e.op (p₁.1 ⇨ q₁.1)ᶜ (e.op p₁.1ᶜ (p₁.2 ↠ q₁.2)) =
    e.op (p₂.1 ⇨ q₂.1)ᶜ (e.op p₂.1ᶜ (p₂.2 ↠ q₂.2))
  rw [e.op_op_eq_op_sup, e.op_op_eq_op_sup, bool_compl_himp_sup, bool_compl_himp_sup,
    e.op_resid, e.op_resid]
  have hl : e.op (p₁.1ᶜ ⊔ q₁.1ᶜ) p₁.2 = e.op (p₂.1ᶜ ⊔ q₂.1ᶜ) p₂.2 := by
    rw [sup_comm p₁.1ᶜ q₁.1ᶜ, sup_comm p₂.1ᶜ q₂.1ᶜ, ← e.op_op_eq_op_sup, ← e.op_op_eq_op_sup,
      hq1, hp2]
  have hr : e.op (p₁.1ᶜ ⊔ q₁.1ᶜ) q₁.2 = e.op (p₂.1ᶜ ⊔ q₂.1ᶜ) q₂.2 := by
    rw [← e.op_op_eq_op_sup, ← e.op_op_eq_op_sup, hp1, hq2]
  rw [hl, hr]

/-- Canonical `BLAlgebra` structure on the product-triple quotient `ProductTripleAlg e`. -/
instance instBLAlgebra : BLAlgebra (ProductTripleAlg e) where
  le x y := Quotient.liftOn₂ x y
    (fun p q : B × C ↦ p.1 ≤ q.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ q.2)
    fun _ _ _ _ hp hq ↦ propext (rel_le_congr hp hq)
  lt x y :=
    Quotient.liftOn₂ x y (fun p q : B × C ↦ p.1 ≤ q.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ q.2)
      (fun _ _ _ _ hp hq ↦ propext (rel_le_congr hp hq)) ∧
    ¬ Quotient.liftOn₂ y x (fun p q : B × C ↦ p.1 ≤ q.1 ∧ e.op p.1ᶜ p.2 ≤ e.op p.1ᶜ q.2)
      (fun _ _ _ _ hp hq ↦ propext (rel_le_congr hp hq))
  le_refl x := by induction x using ind with | h b c => exact ⟨le_rfl, le_rfl⟩
  le_trans x y z := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    induction z using ind with | h b₃ c₃ =>
    exact pairLe_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    intro h₁ h₂
    exact Quotient.sound (rel_iff_le_and_le.mpr ⟨h₁, h₂⟩)
  inf x y := Quotient.liftOn₂ x y
    (fun p q : B × C ↦ mk e (p.1 ⊓ q.1) (p.2 ⊓ q.2))
    fun _ _ _ _ hp hq ↦ Quotient.sound (rel_inf_congr hp hq)
  inf_le_left x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    exact ⟨inf_le_left, e.monotone_right _ inf_le_left⟩
  inf_le_right x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    exact ⟨inf_le_right, e.monotone_right _ inf_le_right⟩
  le_inf x y z := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    induction z using ind with | h b₃ c₃ =>
    exact pairLe_inf
  sup x y := Quotient.liftOn₂ x y
    (fun p q : B × C ↦ mk e (p.1 ⊔ q.1)
      (e.op (p.1ᶜ ⊔ q.1ᶜ) (p.2 ⊔ q.2) ⊓ e.op (p.1 ⊔ q.1ᶜ) q.2 ⊓ e.op (p.1ᶜ ⊔ q.1) p.2))
    fun _ _ _ _ hp hq ↦ Quotient.sound (rel_sup_congr hp hq)
  le_sup_left x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    exact pairLe_sup_left (b₁, c₁) (b₂, c₂)
  le_sup_right x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    exact pairLe_sup_right (b₁, c₁) (b₂, c₂)
  sup_le x y z := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    induction z using ind with | h b₃ c₃ =>
    exact pairSup_le
  top := mk e ⊤ 1
  le_top x := by
    induction x using ind with | h b c =>
    exact ⟨le_top, by rw [e.op_one_right]; exact le_one _⟩
  bot := mk e ⊥ 1
  bot_le x := by
    induction x using ind with | h b c =>
    exact ⟨bot_le, by rw [compl_bot, e.top_op, e.top_op]⟩
  zero := mk e ⊥ 1
  one := mk e ⊤ 1
  mul x y := Quotient.liftOn₂ x y
    (fun p q : B × C ↦ mk e (p.1 ⊓ q.1) (p.2 * q.2))
    fun _ _ _ _ hp hq ↦ Quotient.sound (rel_mul_congr hp hq)
  mul_assoc x y z := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    induction z using ind with | h b₃ c₃ =>
    exact sound (inf_assoc b₁ b₂ b₃) (by rw [inf_assoc, mul_assoc])
  one_mul x := by
    induction x using ind with | h b c =>
    exact sound (top_inf_eq b) (by rw [top_inf_eq, one_mul])
  mul_one x := by
    induction x using ind with | h b c =>
    exact sound (inf_top_eq b) (by rw [inf_top_eq, mul_one])
  mul_comm x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    exact sound (inf_comm b₁ b₂) (by rw [inf_comm, mul_comm])
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid x y := Quotient.liftOn₂ x y
    (fun p q : B × C ↦ mk e (p.1 ⇨ q.1) (e.op p.1ᶜ (p.2 ↠ q.2)))
    fun _ _ _ _ hp hq ↦ Quotient.sound (rel_resid_congr hp hq)
  le_resid_iff x y z := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    induction z using ind with | h b₃ c₃ =>
    change (b₃ ≤ b₁ ⇨ b₂ ∧ e.op b₃ᶜ c₃ ≤ e.op b₃ᶜ (e.op b₁ᶜ (c₁ ↠ c₂))) ↔
      (b₃ ⊓ b₁ ≤ b₂ ∧ e.op (b₃ ⊓ b₁)ᶜ (c₃ * c₁) ≤ e.op (b₃ ⊓ b₁)ᶜ c₂)
    rw [le_himp_iff, compl_inf, e.op_mul, ← BasicHoop.le_resid_iff, ← e.op_resid,
      e.op_op_eq_op_sup]
    refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ (e.monotone_left c₃ le_sup_left).trans h⟩
    have hstep := e.monotone_right b₁ᶜ h
    rw [e.op_op_eq_op_sup, e.op_op_eq_op_sup, sup_comm b₁ᶜ b₃ᶜ, ← sup_assoc,
      sup_comm b₁ᶜ b₃ᶜ, sup_assoc, sup_idem] at hstep
    exact hstep
  inf_eq_mul_resid x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    have hb : b₁ ⊓ (b₁ ⇨ b₂) = b₁ ⊓ b₂ := by
      rw [himp_eq, inf_sup_left, inf_compl_self, sup_bot_eq, inf_comm]
    refine sound hb.symm ?_
    dsimp only
    rw [hb, compl_inf, e.op_mul, e.op_op_eq_op_sup, sup_comm (b₁ᶜ ⊔ b₂ᶜ) b₁ᶜ, ← sup_assoc,
      sup_idem, ← e.op_mul, ← BasicHoop.inf_eq_mul_resid]
  resid_sup_resid x y := by
    induction x using ind with | h b₁ c₁ =>
    induction y using ind with | h b₂ c₂ =>
    have hb : (b₁ ⇨ b₂) ⊔ (b₂ ⇨ b₁) = ⊤ := by
      rw [himp_eq, himp_eq]
      calc
        (b₂ ⊔ b₁ᶜ) ⊔ (b₁ ⊔ b₂ᶜ) = (b₁ ⊔ b₁ᶜ) ⊔ (b₂ ⊔ b₂ᶜ) := by ac_rfl
        _ = ⊤ := by rw [sup_compl_eq_top, sup_compl_eq_top, top_sup_eq]
    refine sound hb ?_
    rw [hb, compl_top, e.bot_op, e.bot_op]
    have h1 : e.op ((b₁ ⇨ b₂)ᶜ ⊔ (b₂ ⇨ b₁)ᶜ)
        (e.op b₁ᶜ (c₁ ↠ c₂) ⊔ e.op b₂ᶜ (c₂ ↠ c₁)) = 1 := by
      rw [e.op_sup_eq_op_sup, BasicHoop.resid_sup_resid, e.op_one_right, e.op_one_right]
    have h2 : e.op ((b₁ ⇨ b₂) ⊔ (b₂ ⇨ b₁)ᶜ) (e.op b₂ᶜ (c₂ ↠ c₁)) = 1 := by
      rw [e.op_op_eq_op_sup, himp_eq]
      have htop : (b₂ ⊔ b₁ᶜ) ⊔ (b₂ ⇨ b₁)ᶜ ⊔ b₂ᶜ = ⊤ := by
        calc
          (b₂ ⊔ b₁ᶜ) ⊔ (b₂ ⇨ b₁)ᶜ ⊔ b₂ᶜ = (b₂ ⊔ b₂ᶜ) ⊔ (b₁ᶜ ⊔ (b₂ ⇨ b₁)ᶜ) := by ac_rfl
          _ = ⊤ := by rw [sup_compl_eq_top, top_sup_eq]
      rw [htop, e.top_op]
    have h3 : e.op ((b₁ ⇨ b₂)ᶜ ⊔ (b₂ ⇨ b₁)) (e.op b₁ᶜ (c₁ ↠ c₂)) = 1 := by
      rw [e.op_op_eq_op_sup, himp_eq (x := b₂) (y := b₁)]
      have htop : (b₁ ⇨ b₂)ᶜ ⊔ (b₁ ⊔ b₂ᶜ) ⊔ b₁ᶜ = ⊤ := by
        calc
          (b₁ ⇨ b₂)ᶜ ⊔ (b₁ ⊔ b₂ᶜ) ⊔ b₁ᶜ = (b₁ ⊔ b₁ᶜ) ⊔ ((b₁ ⇨ b₂)ᶜ ⊔ b₂ᶜ) := by ac_rfl
          _ = ⊤ := by rw [sup_compl_eq_top, top_sup_eq]
      rw [htop, e.top_op]
    change (e.op ((b₁ ⇨ b₂)ᶜ ⊔ (b₂ ⇨ b₁)ᶜ) (e.op b₁ᶜ (c₁ ↠ c₂) ⊔ e.op b₂ᶜ (c₂ ↠ c₁)) ⊓
      e.op ((b₁ ⇨ b₂) ⊔ (b₂ ⇨ b₁)ᶜ) (e.op b₂ᶜ (c₂ ↠ c₁)) ⊓
      e.op ((b₁ ⇨ b₂)ᶜ ⊔ (b₂ ⇨ b₁)) (e.op b₁ᶜ (c₁ ↠ c₂))) = 1
    rw [h1, h2, h3, inf_idem, inf_idem]

lemma zero_eq_mk : (0 : ProductTripleAlg e) = mk e ⊥ 1 := rfl

lemma one_eq_mk : (1 : ProductTripleAlg e) = mk e ⊤ 1 := rfl

@[simp, grind =]
lemma mk_top_one : mk e ⊤ 1 = 1 := rfl

@[simp, grind =]
lemma mk_bot (c : C) : mk e ⊥ c = 0 :=
  sound rfl (by rw [compl_bot, e.top_op, e.top_op])

@[simp, grind =]
lemma mk_mul_mk (b₁ b₂ : B) (c₁ c₂ : C) :
    mk e b₁ c₁ * mk e b₂ c₂ = mk e (b₁ ⊓ b₂) (c₁ * c₂) := rfl

@[simp, grind =]
lemma mk_inf_mk (b₁ b₂ : B) (c₁ c₂ : C) :
    mk e b₁ c₁ ⊓ mk e b₂ c₂ = mk e (b₁ ⊓ b₂) (c₁ ⊓ c₂) := rfl

@[simp, grind =]
lemma mk_sup_mk (b₁ b₂ : B) (c₁ c₂ : C) :
    mk e b₁ c₁ ⊔ mk e b₂ c₂ =
      mk e (b₁ ⊔ b₂)
        (e.op (b₁ᶜ ⊔ b₂ᶜ) (c₁ ⊔ c₂) ⊓ e.op (b₁ ⊔ b₂ᶜ) c₂ ⊓ e.op (b₁ᶜ ⊔ b₂) c₁) := rfl

@[simp, grind =]
lemma mk_resid_mk (b₁ b₂ : B) (c₁ c₂ : C) :
    BLAlgebra.resid (mk e b₁ c₁) (mk e b₂ c₂) =
      mk e (b₁ ⇨ b₂) (e.op b₁ᶜ (c₁ ↠ c₂)) := rfl

@[grind =]
lemma mk_le_mk_iff {b₁ b₂ : B} {c₁ c₂ : C} :
    mk e b₁ c₁ ≤ mk e b₂ c₂ ↔ b₁ ≤ b₂ ∧ e.op b₁ᶜ c₁ ≤ e.op b₁ᶜ c₂ := Iff.rfl

/-- Residual negation in `ProductTripleAlg e` acts on the Boolean coordinate:
`neg (mk e b c) = mk e bᶜ 1`. -/
@[simp, grind =]
theorem neg_mk (b : B) (c : C) : BLAlgebra.neg (mk e b c) = mk e bᶜ 1 := by
  rw [BLAlgebra.neg_def, zero_eq_mk, mk_resid_mk, himp_bot, BasicHoop.resid_one,
    e.op_one_right]

/-- Natural-number powers in `ProductTripleAlg e` act coordinatewise for positive exponents. -/
lemma mk_pow_succ (b : B) (c : C) (n : ℕ) :
    mk e b c ^ (n + 1) = mk e b (c ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (mk e b c), ih, mk_mul_mk, inf_idem, ← pow_succ]

/-- Whenever `C` is a cancellative basic hoop, `ProductTripleAlg e` is a product BL-algebra. -/
theorem isProductAlgebra (hC : BasicHoop.IsCancellativeHoop C) :
    BLAlgebra.IsProductAlgebra (ProductTripleAlg e) := by
  intro x y
  induction x using ind with | h b₁ c₁ =>
  induction y using ind with | h b₂ c₂ =>
  rw [neg_mk, mk_mul_mk, mk_resid_mk, hC c₁ c₂, mk_resid_mk, mk_sup_mk, one_eq_mk]
  have hb₁ : b₁ ⇨ (b₁ ⊓ b₂) = b₁ᶜ ⊔ b₂ := by
    rw [himp_eq, sup_inf_right, sup_compl_eq_top, top_inf_eq, sup_comm]
  have hb₂ : (b₁ᶜ ⊔ b₂) ⇨ b₂ = b₁ ⊔ b₂ := by
    rw [himp_eq, compl_sup, compl_compl, sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_comm]
  have hb₃ : b₁ᶜ ⊔ (b₁ ⊔ b₂) = ⊤ := by
    rw [← sup_assoc, compl_sup_eq_top, top_sup_eq]
  rw [hb₁, hb₂]
  refine sound hb₃ ?_
  rw [hb₃, compl_top, e.bot_op, e.bot_op]
  have ht1 : e.op (b₁ᶜᶜ ⊔ (b₁ ⊔ b₂)ᶜ)
      (1 ⊔ e.op (b₁ᶜ ⊔ b₂)ᶜ (e.op b₁ᶜ c₂ ↠ c₂)) = 1 := by
    rw [BasicHoop.one_eq_top, top_sup_eq, ← BasicHoop.one_eq_top, e.op_one_right]
  have ht3 : e.op (b₁ᶜᶜ ⊔ (b₁ ⊔ b₂)) 1 = 1 := e.op_one_right _
  have ht2 : e.op (b₁ᶜ ⊔ (b₁ ⊔ b₂)ᶜ) (e.op (b₁ᶜ ⊔ b₂)ᶜ (e.op b₁ᶜ c₂ ↠ c₂)) = 1 := by
    rw [e.op_op_eq_op_sup, compl_sup, compl_sup, compl_compl]
    have hbool : (b₁ᶜ ⊔ (b₁ᶜ ⊓ b₂ᶜ)) ⊔ (b₁ ⊓ b₂ᶜ) = b₁ᶜ ⊔ b₂ᶜ := by
      rw [sup_inf_self, sup_inf_left, compl_sup_eq_top, top_inf_eq]
    rw [hbool, e.op_resid, e.op_op_eq_op_sup, sup_comm (b₁ᶜ ⊔ b₂ᶜ), ← sup_assoc, sup_idem,
      BasicHoop.resid_self]
  rw [ht1, ht2, ht3, inf_idem, inf_idem]

/-- Canonical hoop embedding `C → ProductTripleAlg e` sending `c ↦ mk e ⊤ c`. -/
@[expose]
def cancEmbed (e : ExternalJoin B C) :
    @BasicHoop.Hom C (ProductTripleAlg e) _ (BLAlgebra.toBasicHoop (ProductTripleAlg e)) :=
  @BasicHoop.Hom.mk C (ProductTripleAlg e) _ (BLAlgebra.toBasicHoop (ProductTripleAlg e))
    (fun c ↦ mk e ⊤ c) rfl
    (fun c₁ c₂ ↦ by rw [mk_mul_mk, top_inf_eq])
    (fun c₁ c₂ ↦ by
      change mk e ⊤ (c₁ ↠ c₂) = BLAlgebra.resid (mk e ⊤ c₁) (mk e ⊤ c₂)
      rw [mk_resid_mk, himp_self, compl_top, e.bot_op])

lemma cancEmbed_def (e : ExternalJoin B C) :
    cancEmbed e =
      @BasicHoop.Hom.mk C (ProductTripleAlg e) _ (BLAlgebra.toBasicHoop (ProductTripleAlg e))
        (fun c ↦ mk e ⊤ c) rfl
        (fun c₁ c₂ ↦ by rw [mk_mul_mk, top_inf_eq])
        (fun c₁ c₂ ↦ by
          change mk e ⊤ (c₁ ↠ c₂) = BLAlgebra.resid (mk e ⊤ c₁) (mk e ⊤ c₂)
          rw [mk_resid_mk, himp_self, compl_top, e.bot_op]) := rfl

@[simp, grind =] lemma cancEmbed_apply (e : ExternalJoin B C) (c : C) :
    cancEmbed e c = mk e ⊤ c := rfl

/-- The canonical hoop embedding `cancEmbed e : C → ProductTripleAlg e` is injective. -/
theorem cancEmbed_injective (e : ExternalJoin B C) : Function.Injective (cancEmbed e) := by
  intro c₁ c₂ h
  have h2 := (mk_eq_mk_iff.mp h).2
  simpa only [compl_top, e.bot_op] using h2

/-- Canonical order embedding `B →o ProductTripleAlg e` sending `b ↦ mk e b 1`. -/
@[expose]
def boolEmbed (e : ExternalJoin B C) : B →o ProductTripleAlg e where
  toFun b := mk e b 1
  monotone' _ _ hab := ⟨hab, le_rfl⟩

lemma boolEmbed_def (e : ExternalJoin B C) :
    boolEmbed e = ⟨fun b ↦ mk e b 1, fun _ _ hab ↦ ⟨hab, le_rfl⟩⟩ := rfl

@[simp, grind =] lemma boolEmbed_apply (e : ExternalJoin B C) (b : B) :
    boolEmbed e b = mk e b 1 := rfl

/-- The canonical Boolean embedding `boolEmbed e : B →o ProductTripleAlg e` is injective. -/
theorem boolEmbed_injective (e : ExternalJoin B C) : Function.Injective (boolEmbed e) :=
  fun _ _ h ↦ (mk_eq_mk_iff.mp h).1

lemma boolEmbed_bot (e : ExternalJoin B C) : boolEmbed e ⊥ = 0 := rfl

@[simp, grind =] lemma boolEmbed_top (e : ExternalJoin B C) : boolEmbed e ⊤ = 1 := rfl

@[simp, grind =] lemma boolEmbed_inf (e : ExternalJoin B C) (b₁ b₂ : B) :
    boolEmbed e (b₁ ⊓ b₂) = boolEmbed e b₁ ⊓ boolEmbed e b₂ := by
  simp only [boolEmbed_apply, mk_inf_mk, inf_idem]

@[simp, grind =] lemma boolEmbed_sup (e : ExternalJoin B C) (b₁ b₂ : B) :
    boolEmbed e (b₁ ⊔ b₂) = boolEmbed e b₁ ⊔ boolEmbed e b₂ := by
  simp only [boolEmbed_apply, mk_sup_mk, sup_idem, e.op_one_right, inf_idem]

@[simp, grind =] lemma boolEmbed_compl (e : ExternalJoin B C) (b : B) :
    boolEmbed e bᶜ = BLAlgebra.neg (boolEmbed e b) := by
  rw [boolEmbed_apply, boolEmbed_apply, neg_mk]

/-- Multiplicative decomposition `mk e b c = mk e b 1 * mk e ⊤ c` in `ProductTripleAlg e`. -/
theorem mk_eq_bool_mul_canc (b : B) (c : C) : mk e b c = mk e b 1 * mk e ⊤ c := by
  rw [mk_mul_mk, inf_top_eq, one_mul]

/-- Meet decomposition `mk e b c = mk e b 1 ⊓ mk e ⊤ c` in `ProductTripleAlg e`. -/
theorem mk_eq_bool_inf_canc (b : B) (c : C) : mk e b c = mk e b 1 ⊓ mk e ⊤ c := by
  rw [mk_inf_mk, inf_top_eq, BasicHoop.one_eq_top, top_inf_eq]

/-- Internal join recovery of the external join: `mk e b 1 ⊔ mk e ⊤ c = mk e ⊤ (e.op b c)`. -/
theorem bool_sup_canc (b : B) (c : C) : mk e b 1 ⊔ mk e ⊤ c = mk e ⊤ (e.op b c) := by
  rw [mk_sup_mk, sup_top_eq, compl_top, sup_bot_eq, sup_bot_eq, sup_top_eq,
    BasicHoop.one_eq_top, top_sup_eq, ← BasicHoop.one_eq_top, e.op_one_right, e.op_one_right,
    BasicHoop.one_eq_top, top_inf_eq, inf_top_eq]

/-- Characterization of the Boolean skeleton of `ProductTripleAlg e`: an element is complemented
if and only if it lies in the range of `boolEmbed e`. -/
theorem mem_booleanSkeleton_iff {x : ProductTripleAlg e} :
    x ∈ BLAlgebra.booleanSkeleton (ProductTripleAlg e) ↔ ∃ b : B, x = mk e b 1 := by
  induction x using ind with | h b c =>
  rw [BLAlgebra.mem_booleanSkeleton_iff, BLAlgebra.isComplemented_iff_sup_neg_eq_one]
  constructor
  · intro h
    rw [neg_mk, mk_sup_mk, sup_compl_eq_top, one_eq_mk, mk_eq_mk_iff] at h
    have h2 := h.2
    rw [compl_top, e.bot_op, e.bot_op, compl_compl, sup_idem, compl_sup_eq_top,
      e.top_op, e.op_one_right, sup_idem, BasicHoop.one_eq_top, top_inf_eq, top_inf_eq,
      ← BasicHoop.one_eq_top] at h2
    exact ⟨b, sound rfl (h2.trans (e.op_one_right bᶜ).symm)⟩
  · rintro ⟨b', hb'⟩
    rw [hb', neg_mk, mk_sup_mk, sup_compl_eq_top, sup_idem, e.op_one_right, e.op_one_right,
      e.op_one_right, inf_idem, inf_idem, mk_top_one]

/-- Order isomorphism between `B` and the Boolean skeleton `BLAlgebra.booleanSkeleton
(ProductTripleAlg e)` induced by `boolEmbed e`. -/
@[expose]
def boolEquivSkeleton (e : ExternalJoin B C) :
    B ≃o BLAlgebra.booleanSkeleton (ProductTripleAlg e) where
  toFun b := ⟨mk e b 1, mem_booleanSkeleton_iff.mpr ⟨b, rfl⟩⟩
  invFun x := x.1.fst
  left_inv _ := rfl
  right_inv x := Subtype.ext <| by
    change mk e x.1.fst 1 = x.1
    rcases mem_booleanSkeleton_iff.mp x.2 with ⟨b, hb⟩
    rw [hb, fst_mk]
  map_rel_iff' {b₁ b₂} := by
    change mk e b₁ 1 ≤ mk e b₂ 1 ↔ b₁ ≤ b₂
    simp only [mk_le_mk_iff, le_rfl, and_true]

@[simp, grind =]
lemma boolEquivSkeleton_apply (e : ExternalJoin B C) (b : B) :
    (boolEquivSkeleton e b : ProductTripleAlg e) = mk e b 1 := rfl

@[simp, grind =]
lemma boolEquivSkeleton_symm_apply (e : ExternalJoin B C)
    (x : BLAlgebra.booleanSkeleton (ProductTripleAlg e)) :
    (boolEquivSkeleton e).symm x = x.1.fst := rfl

/-- The top-slice subset `{mk e ⊤ c | c : C}` of `ProductTripleAlg e`. -/
@[expose]
def topSliceFilter (e : ExternalJoin B C) : Set (ProductTripleAlg e) :=
  {x | ∃ c : C, x = mk e ⊤ c}

lemma topSliceFilter_def (e : ExternalJoin B C) :
    topSliceFilter e = {x | ∃ c : C, x = mk e ⊤ c} := rfl

@[grind =]
lemma mem_topSliceFilter_iff {x : ProductTripleAlg e} :
    x ∈ topSliceFilter e ↔ ∃ c : C, x = mk e ⊤ c := Iff.rfl

/-- A class `mk e b c` belongs to `topSliceFilter e` if and only if `b = ⊤`. -/
theorem mk_mem_topSliceFilter_iff {b : B} {c : C} :
    mk e b c ∈ topSliceFilter e ↔ b = ⊤ := by
  constructor
  · rintro ⟨c', hc'⟩
    exact (mk_eq_mk_iff.mp hc').1
  · rintro rfl
    exact ⟨c, rfl⟩

/-- `topSliceFilter e` is a filter of `ProductTripleAlg e`. -/
theorem isFilter_topSliceFilter (e : ExternalJoin B C) :
    BLAlgebra.IsFilter (topSliceFilter e) := by
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ * c₂, by rw [mk_mul_mk, top_inf_eq]⟩
  · intro x y hx hxy
    induction y using ind with | h b₂ c₂ =>
    rcases hx with ⟨c₁, rfl⟩
    exact mk_mem_topSliceFilter_iff.mpr (top_le_iff.mp (mk_le_mk_iff.mp hxy).1)

/-- The radical of `ProductTripleAlg e` coincides with `topSliceFilter e = {mk e ⊤ c | c : C}`. -/
theorem radical_eq_topSliceFilter (e : ExternalJoin B C) :
    BLAlgebra.radical (ProductTripleAlg e) = topSliceFilter e := by
  ext x
  induction x using ind with | h b c =>
  rw [BLAlgebra.mem_radical_iff_forall_exists_pow_neg_pow_eq_zero, mk_mem_topSliceFilter_iff]
  constructor
  · intro h
    rcases h 1 with ⟨k, hk⟩
    rw [pow_one, neg_mk, zero_eq_mk] at hk
    cases k with
    | zero =>
      rw [pow_zero, one_eq_mk, mk_eq_mk_iff] at hk
      exact top_le_iff.mp (hk.1.symm ▸ bot_le)
    | succ m =>
      rw [mk_pow_succ, one_pow, mk_eq_mk_iff] at hk
      exact compl_eq_bot.mp hk.1
  · rintro rfl n
    refine ⟨1, ?_⟩
    rw [pow_one]
    cases n with
    | zero => rw [pow_zero, BLAlgebra.neg_one]
    | succ m => rw [mk_pow_succ, neg_mk, compl_top, mk_bot]

/-- When `C` is cancellative, the dense subreduct of the product BL-algebra `ProductTripleAlg e`
coincides with `topSliceFilter e`. -/
theorem denseSubreduct_eq_topSliceFilter (hC : BasicHoop.IsCancellativeHoop C) :
    ((isProductAlgebra (e := e) hC).denseSubreduct : Set (ProductTripleAlg e)) =
      topSliceFilter e := by
  ext x
  induction x using ind with | h b c =>
  rw [SetLike.mem_coe, BLAlgebra.IsProductAlgebra.mem_denseSubreduct_iff, neg_mk, zero_eq_mk,
    mk_eq_mk_iff, mk_mem_topSliceFilter_iff]
  exact ⟨fun h ↦ compl_eq_bot.mp h.1, fun hb ↦ ⟨by rw [hb, compl_top], by simp⟩⟩

/-- Canonical hoop isomorphism between `C` and the `0`-free subreduct determined by the filter
`topSliceFilter e` of `ProductTripleAlg e`. -/
@[expose]
def cancEquivTopSlice (e : ExternalJoin B C) :
    BasicHoop.Equiv C
      (BLAlgebra.IsFilter.toZeroFreeSubreduct (isFilter_topSliceFilter e)) where
  toFun c := ⟨mk e ⊤ c, ⟨c, rfl⟩⟩
  invFun x := x.1.snd
  left_inv c := by
    change (mk e ⊤ c).snd = c
    rw [snd_mk, compl_top, e.bot_op]
  right_inv x := Subtype.ext <| by
    change mk e ⊤ x.1.snd = x.1
    rcases x.2 with ⟨c, hc⟩
    rw [hc, snd_mk, compl_top, e.bot_op]
  map_one' := Subtype.ext rfl
  map_mul' c₁ c₂ := Subtype.ext (by
    change mk e ⊤ (c₁ * c₂) = mk e ⊤ c₁ * mk e ⊤ c₂
    rw [mk_mul_mk, top_inf_eq])
  map_resid' c₁ c₂ := Subtype.ext (by
    change mk e ⊤ (c₁ ↠ c₂) = BLAlgebra.resid (mk e ⊤ c₁) (mk e ⊤ c₂)
    rw [mk_resid_mk, himp_self, compl_top, e.bot_op])

@[simp, grind =]
lemma cancEquivTopSlice_apply (e : ExternalJoin B C) (c : C) :
    (cancEquivTopSlice e c : ProductTripleAlg e) = mk e ⊤ c := rfl

@[simp, grind =]
lemma cancEquivTopSlice_symm_apply (e : ExternalJoin B C)
    (x : BLAlgebra.IsFilter.toZeroFreeSubreduct (isFilter_topSliceFilter e)) :
    (cancEquivTopSlice e).symm x = x.1.snd := rfl

end ProductTripleAlg

end ProductTripleConstruction

section NonVacuityWitness

namespace ProductTripleAlg

/-- Maximal filter `{p : Bool × Bool | p.1 = true}` on the four-element Boolean algebra
`Bool × Bool`. -/
private def firstTrueFilter : Set (Bool × Bool) := {p : Bool × Bool | p.1 = true}

private lemma firstTrueFilter_def : firstTrueFilter = {p : Bool × Bool | p.1 = true} := rfl

private lemma mem_firstTrueFilter_iff {p : Bool × Bool} : p ∈ firstTrueFilter ↔ p.1 = true :=
  Iff.rfl

/-- `firstTrueFilter` is a maximal filter of the Boolean algebra `Bool × Bool`. -/
private theorem isMaximalFilter_firstTrueFilter :
    @BLAlgebra.IsMaximalFilter (Bool × Bool) (BooleanAlgebra.toBLAlgebra (Bool × Bool))
      firstTrueFilter := by
  let _ : BLAlgebra (Bool × Bool) := BooleanAlgebra.toBLAlgebra (Bool × Bool)
  have hF : BLAlgebra.IsFilter firstTrueFilter := by
    refine ⟨rfl, fun a b ha hb ↦ ?_, fun a b ha hab ↦ ?_⟩
    · change (a.1 && b.1) = true
      rw [ha, hb]; rfl
    · have h1 : a.1 ≤ b.1 := hab.1
      rw [ha] at h1
      cases hb1 : b.1
      · rw [hb1] at h1; exact absurd h1 (by decide)
      · exact hb1
  have hP : BLAlgebra.IsProperFilter firstTrueFilter :=
    ⟨hF, fun h ↦ Bool.false_ne_true h⟩
  refine (BooleanAlgebra.isMaximalFilter_iff_mem_or_compl_mem hP).mpr fun p ↦ ?_
  cases hp : p.1
  · right; change (!p.1) = true; rw [hp]; rfl
  · left; exact hp

/-- Concrete external join between `Bool × Bool` and `_root_.ResiduatedLattice.NonposIntRL`
induced by `firstTrueFilter`. -/
private noncomputable def witnessExternalJoin :
    ExternalJoin (Bool × Bool) _root_.ResiduatedLattice.NonposIntRL :=
  ExternalJoin.ofMaximalFilter firstTrueFilter isMaximalFilter_firstTrueFilter

/-- The concrete product-triple algebra `ProductTripleAlg witnessExternalJoin` is a product
BL-algebra. -/
private theorem isProductAlgebra_witness :
    BLAlgebra.IsProductAlgebra (ProductTripleAlg witnessExternalJoin) :=
  isProductAlgebra ResiduatedLattice.NonposIntRL.isCancellativeHoop

/-- `ProductTripleAlg witnessExternalJoin` is nontrivial and contains a nontrivial complemented
element strictly between `0` and `1`, while its external join acts nontrivially on `-1`. -/
private theorem witness_nontrivial_and_proper_boolean :
    Nontrivial (ProductTripleAlg witnessExternalJoin) ∧
      let b : Bool × Bool := (true, false)
      let x : ProductTripleAlg witnessExternalJoin := mk witnessExternalJoin b 1
      x ∈ BLAlgebra.booleanSkeleton (ProductTripleAlg witnessExternalJoin) ∧
        x ≠ 0 ∧ x ≠ 1 ∧
        witnessExternalJoin.op b ⟨-1, by decide⟩ = 1 ∧
        witnessExternalJoin.op (false, true) ⟨-1, by decide⟩ = ⟨-1, by decide⟩ := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩, mem_booleanSkeleton_iff.mpr ⟨(true, false), rfl⟩,
    fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · rw [zero_eq_mk, one_eq_mk, mk_eq_mk_iff] at h
    exact Bool.false_ne_true (congrArg _root_.Prod.fst h.1)
  · rw [zero_eq_mk, mk_eq_mk_iff] at h
    exact Bool.false_ne_true (congrArg _root_.Prod.fst h.1).symm
  · rw [one_eq_mk, mk_eq_mk_iff] at h
    exact Bool.false_ne_true (congrArg _root_.Prod.snd h.1)
  · exact ExternalJoin.filterOp_of_mem (M := firstTrueFilter) rfl _
  · exact ExternalJoin.filterOp_of_notMem (M := firstTrueFilter) Bool.false_ne_true _

/-- `ProductTripleAlg witnessExternalJoin` is not an MV-algebra (`neg (neg [⊤, -1]) = 1 ≠ [⊤, -1]`).
-/
private theorem not_isMVAlgebra_witness :
    ¬ BLAlgebra.IsMVAlgebra (ProductTripleAlg witnessExternalJoin) := fun h ↦ by
  let c : _root_.ResiduatedLattice.NonposIntRL := ⟨-1, by decide⟩
  have hx := h (mk witnessExternalJoin ⊤ c)
  rw [neg_mk, compl_top, mk_bot, BLAlgebra.neg_zero, one_eq_mk, mk_eq_mk_iff] at hx
  have h2 := hx.2
  rw [compl_top, witnessExternalJoin.bot_op, witnessExternalJoin.bot_op] at h2
  exact absurd (congrArg Subtype.val h2) (by decide)

/-- `ProductTripleAlg witnessExternalJoin` is not a Gödel BL-algebra
(`[⊤, -1] * [⊤, -1] = [⊤, -2] ≠ [⊤, -1]`). -/
private theorem not_isGodelAlgebra_witness :
    ¬ BLAlgebra.IsGodelAlgebra (ProductTripleAlg witnessExternalJoin) := fun h ↦ by
  let c : _root_.ResiduatedLattice.NonposIntRL := ⟨-1, by decide⟩
  have hx := h (mk witnessExternalJoin ⊤ c)
  rw [mk_mul_mk, top_inf_eq, mk_eq_mk_iff] at hx
  have h2 := hx.2
  rw [compl_top, witnessExternalJoin.bot_op, witnessExternalJoin.bot_op] at h2
  exact absurd (congrArg Subtype.val h2) (by decide)

end ProductTripleAlg

end NonVacuityWitness

end BasicHoop

end PaperLib
