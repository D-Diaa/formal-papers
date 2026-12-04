module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Meta.Megatheorem
public import PaperLib.ModelTheory.Algebra.AlgebraicExtensionFp
public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower
public import PaperLib.RingTheory.Valuation.TameField

import PaperLib.ModelTheory.Algebra.EquicharHenselianExistential
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.AnscombeFehmDefinability
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.AnscombeFehmPAC

/-!
# Anscombe–Fehm Existential and Universal $\emptyset$-Definability of Henselian Valuations

This module formalizes the characterizations of Anscombe and Fehm (2017, *Proc. Lond. Math. Soc.*
(3) **115**(2), 293–322, Corollary 5.3 and Corollary 6.21) for parameter-free existential and
universal $\mathcal{L}_{\mathrm{ring}}$-definability of Henselian valuation rings via absence of
embedded residues and $\mathbb{Z}$-largeness, together with unconditional base cases, converse
directions, and hypothesis-sharpness counterexamples proved under standard Lean axioms.

## Main declarations

- **Unconditional results under standard Lean axioms**:
  - `Field.not_isZLarge_of_finite`: no finite field is $\mathbb{Z}$-large (sharpness of
    `[Infinite F]` in Anscombe–Fehm Corollary 6.21).
  - `Field.hasEmbeddedResidue_hahnSeries_int`: `HahnSeries ℤ F` always has embedded residue.
  - `ValuationSubring.isExistentialZeroDefinable_top_and_hasEmbeddedResidue`: `(ℚ((ℤ)), ⊤)` is
    Henselian, equal-characteristic, and $\exists$-$\emptyset$-definable while its residue field
    `ℚ((ℤ))` has embedded residue (sharpness of `A ≠ ⊤` in `(0^∃) ⇒ (2^∃)`).
  - `ValuationSubring.isUniversalZeroDefinable_top_and_isZLarge`: `(AlgebraicClosure ℚ, ⊤)` is
    Henselian, equal-characteristic, and $\forall$-$\emptyset$-definable while its residue field is
    $\mathbb{Z}$-large (sharpness of `A ≠ ⊤` in `(0^∀) ⇒ (2^∀)`).
  - `Field.exists_existentialFormula_of_not_hasEmbeddedResidue` (AF17 Cor 5.3, `(2^∃) ⇒ (1^∃)`)
  - `Field.exists_universalFormula_of_not_isZLarge` (AF17 Cor 5.3, `(2^∀) ⇒ (1^∀)`)
  - `Field.isZLarge_of_infinite_isAlgebraic_zmod` (AF17 Cor 6.21)
  - `ValuationSubring.isExistentialZeroDefinable_of_isAlgebraic_zmod` (AF17 Cor 6.2, deduced from
    `AlgebraicExtensionFp.not_hasEmbeddedResidue_of_isAlgebraic_zmod` + `(2^∃) ⇒ (1^∃)`)
- **Corollaries (`@[megatheorem_corollary]`, deduced from existential AKE)**:
  - `ValuationSubring.not_hasEmbeddedResidue_of_isExistentialZeroDefinable` (AF17 Cor 5.3,
    `(0^∃) ⇒ (2^∃)`)
  - `ValuationSubring.not_isZLarge_of_isUniversalZeroDefinable` (AF17 Cor 5.3, `(0^∀) ⇒ (2^∀)`)
  - `Field.existentialZeroDefinable_iff_not_hasEmbeddedResidue` (full `(0^∃) ↔ (2^∃)` equivalence)
  - `Field.universalZeroDefinable_iff_not_isZLarge` (full `(0^∀) ↔ (2^∀)` equivalence)
-/

public section

noncomputable section

universe u v

open FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing

/-! ### 1. Unconditional Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

namespace Field

/-- **Unconditional base case & sharpness of `[Infinite F]`**: no finite field is $\mathbb{Z}$-large
under standard Lean axioms, because any elementarily equivalent field is also finite and its
subfields admit no nontrivial valuation subrings. -/
theorem not_isZLarge_of_finite {F : Type u} [_root_.Field F] [Finite F] :
    ¬ PaperLib.Field.IsZLarge F := by
  rintro ⟨K', hK', E, A, hFK', hne, _, _⟩
  have _ : Finite K' := hFK'.finite_iff.mp ‹Finite F›
  have _ : Finite E := Subtype.finite
  apply hne
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0
  · exact hx0 ▸ A.zero_mem
  · rcases A.mem_or_inv_mem x with hx | hxi
    · exact hx
    · let u : Eˣ := Units.mk0 x hx0
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
      have hpowx : x ^ n = 1 := congrArg Units.val hpow
      have hxeq : x = (x⁻¹) ^ (n - 1) := by
        have h1 : x * x ^ (n - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hn, hpowx]
        have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
        exact mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)
      rw [hxeq]
      exact pow_mem hxi (n - 1)

/-- For every field `F` in `Type 0`, `HahnSeries ℤ F` has embedded residue (`F` embeds into
`HahnSeries ℤ F` as constant series). -/
theorem hasEmbeddedResidue_hahnSeries_int (F : Type) [_root_.Field F] :
    PaperLib.Field.HasEmbeddedResidue (HahnSeries ℤ F) := by
  refine ⟨HahnSeries ℤ F, inferInstance, (HahnSeries.valuation ℤ F).valuationSubring,
    RingElemEquiv.refl _, HahnSeries.ne_top_valuationSubring_of_nontrivial ℤ F, ?_⟩
  exact ⟨HahnSeries.C.comp (HahnSeries.residueFieldValuationSubringEquiv ℤ F).toRingHom⟩

end Field

namespace ValuationSubring

private noncomputable def residueFieldTopEquiv (K : Type u) [_root_.Field K] :
    ResidueField (⊤ : ValuationSubring K) ≃+* K :=
  let topEquiv : (⊤ : ValuationSubring K) ≃+* K :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, ValuationSubring.mem_top x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  (ResidueField.mapEquiv topEquiv).trans
    (RingEquiv.ofBijective (IsLocalRing.residue K)
      ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩).symm

/-- The trivial valuation subring `⊤` is both $\exists$-$\emptyset$-definable and
$\forall$-$\emptyset$-definable in any field `K` (defined by `x = x`). -/
theorem isExistentialAndUniversalZeroDefinable_top (K : Type u) [_root_.Field K] :
    (⊤ : ValuationSubring K).IsExistentialZeroDefinable ∧
      (⊤ : ValuationSubring K).IsUniversalZeroDefinable := by
  let φ : Language.ring.Formula (Fin 1) :=
    BoundedFormula.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inl (0 : Fin 1)))
  have hQF : BoundedFormula.IsQF φ :=
    BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
  have hReal : ∀ x : K, x ∈ (⊤ : ValuationSubring K) ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x] :=
    fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ ValuationSubring.mem_top _⟩
  exact ⟨⟨φ, hQF.isExistential, hReal⟩, ⟨φ, hQF.isUniversal, hReal⟩⟩

/-- **Sharpness of `A ≠ ⊤` in `(0^∃) ⇒ (2^∃)`**: on `K = HahnSeries ℤ ℚ`, the trivial valuation
subring `⊤` is Henselian, equal-characteristic, and $\exists$-$\emptyset$-definable, yet its residue
field has embedded residue. -/
theorem isExistentialZeroDefinable_top_and_hasEmbeddedResidue :
    (⊤ : ValuationSubring (HahnSeries ℤ ℚ)).IsExistentialZeroDefinable ∧
      PaperLib.Field.HasEmbeddedResidue (ResidueField (⊤ : ValuationSubring (HahnSeries ℤ ℚ))) := by
  refine ⟨(isExistentialAndUniversalZeroDefinable_top (HahnSeries ℤ ℚ)).1, ?_⟩
  let e := residueFieldTopEquiv (HahnSeries ℤ ℚ)
  exact (Field.hasEmbeddedResidue_hahnSeries_int ℚ).of_ringElemEquiv
    (RingElemEquiv.of_ringEquiv e.symm)

/-- **Sharpness of `A ≠ ⊤` in `(0^∀) ⇒ (2^∀)`**: on `K = AlgebraicClosure ℚ`, the trivial valuation
subring `⊤` is Henselian, equal-characteristic, and $\forall$-$\emptyset$-definable, yet its residue
field is $\mathbb{Z}$-large. -/
theorem isUniversalZeroDefinable_top_and_isZLarge :
    (⊤ : ValuationSubring (AlgebraicClosure ℚ)).IsUniversalZeroDefinable ∧
      PaperLib.Field.IsZLarge (ResidueField (⊤ : ValuationSubring (AlgebraicClosure ℚ))) := by
  refine ⟨(isExistentialAndUniversalZeroDefinable_top (AlgebraicClosure ℚ)).2, ?_⟩
  let e := residueFieldTopEquiv (AlgebraicClosure ℚ)
  let _ : IsAlgClosed (ResidueField (⊤ : ValuationSubring (AlgebraicClosure ℚ))) :=
    IsAlgClosed.of_ringEquiv (AlgebraicClosure ℚ)
      (ResidueField (⊤ : ValuationSubring (AlgebraicClosure ℚ))) e.symm
  exact PaperLib.Field.isZLarge_of_isAlgClosed

/-! ### 2. Anscombe–Fehm Pillars on Existential and Universal $\emptyset$-Definability -/

/-- **Anscombe–Fehm Existential Obstruction (`(0^∃) ⇒ (2^∃)`)** (S. Anscombe and A. Fehm,
*Characterizing diophantine henselian valuation rings and valuation ideals*, Proc. Lond. Math. Soc.
(3) **115** (2017), no. 2, 293–322, Corollary 5.3):
if `(K, A)` is a nontrivially Henselian valued field of equal characteristic
(`ringChar K = ringChar (ResidueField A)`) and `A` is $\exists$-$\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$, then `ResidueField A` does not have embedded residue. -/
@[megatheorem_corollary]
theorem not_hasEmbeddedResidue_of_isExistentialZeroDefinable {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} [HenselianLocalRing A] (hA_ne : A ≠ ⊤)
    (hchar : ringChar K = ringChar (ResidueField A))
    (hDef : A.IsExistentialZeroDefinable) :
    ¬ PaperLib.Field.HasEmbeddedResidue (ResidueField A) :=
  PaperLib.ValuationSubring.not_hasEmbeddedResidue_of_existentialAKE hA_ne hchar hDef

/-- **Anscombe–Fehm Universal Obstruction (`(0^∀) ⇒ (2^∀)`)** (S. Anscombe and A. Fehm,
Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322, Corollary 5.3):
if `(K, A)` is a nontrivially Henselian valued field of equal characteristic
(`ringChar K = ringChar (ResidueField A)`) and `A` is $\forall$-$\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$, then `ResidueField A` is not $\mathbb{Z}$-large. -/
@[megatheorem_corollary]
theorem not_isZLarge_of_isUniversalZeroDefinable {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} [HenselianLocalRing A] (hA_ne : A ≠ ⊤)
    (hchar : ringChar K = ringChar (ResidueField A))
    (hDef : A.IsUniversalZeroDefinable) :
    ¬ PaperLib.Field.IsZLarge (ResidueField A) :=
  PaperLib.ValuationSubring.not_isZLarge_of_existentialAKE hA_ne hchar hDef

end ValuationSubring

namespace Field

/-- **Anscombe–Fehm Uniform Existential $\emptyset$-Definability (`(2^∃) ⇒ (1^∃)`)** (S. Anscombe
and A. Fehm, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322, Corollary 5.3):
if a field `F` does not have embedded residue, there exists a parameter-free existential
$\mathcal{L}_{\mathrm{ring}}$-formula `ψ : Language.ring.Formula (Fin 1)` that defines the valuation
subring `B` in every Henselian valued field `(L, B)` whose residue field is
$\mathcal{L}_{\mathrm{ring}}$-elementarily equivalent to `F`. -/
theorem exists_existentialFormula_of_not_hasEmbeddedResidue {F : Type u} [_root_.Field F]
    (hF : ¬ PaperLib.Field.HasEmbeddedResidue F) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsExistential phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L) [HenselianLocalRing B],
        RingElemEquiv (ResidueField B) F →
          ∀ x : L, x ∈ B ↔
            @Language.Formula.Realize Language.ring L
              (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] :=
  PaperLib.Field.exists_existentialFormula_of_not_hasEmbeddedResidue_unconditional.{u, v} hF

/-- **Anscombe–Fehm Uniform Universal $\emptyset$-Definability (`(2^∀) ⇒ (1^∀)`)** (S. Anscombe and
A. Fehm, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322, Corollary 5.3):
if a field `F` is not $\mathbb{Z}$-large, there exists a parameter-free universal
$\mathcal{L}_{\mathrm{ring}}$-formula `psi` that defines the valuation subring `B` in every
Henselian valued field `(L, B)` whose residue field is $\mathcal{L}_{\mathrm{ring}}$-elementarily
equivalent to `F`. -/
theorem exists_universalFormula_of_not_isZLarge {F : Type u} [_root_.Field F]
    (hF : ¬ PaperLib.Field.IsZLarge F) :
    ∃ psi : {phi : Language.ring.Formula (Fin 1) // BoundedFormula.IsUniversal phi},
      ∀ {L : Type v} [_root_.Field L] (B : ValuationSubring L) [HenselianLocalRing B],
        RingElemEquiv (ResidueField B) F →
          ∀ x : L, x ∈ B ↔
            @Language.Formula.Realize Language.ring L
              (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ psi.1 ![x] :=
  PaperLib.Field.exists_universalFormula_of_not_isZLarge_unconditional.{u, v} hF

/-- **$\mathbb{Z}$-Largeness of Infinite Algebraic Extensions of $\mathbb{F}_p$** (S. Anscombe and
A. Fehm, Proc. Lond. Math. Soc. (3) **115** (2017), no. 2, 293–322, Corollary 6.21; via Fried and
Jarden, *Field Arithmetic*, 3rd ed., Springer, 2008, Corollary 11.2.4):
every infinite algebraic extension `F` of `𝔽_p` is pseudo-algebraically closed, hence large, and in
particular $\mathbb{Z}$-large. -/
theorem isZLarge_of_infinite_isAlgebraic_zmod {p : ℕ} [Fact p.Prime] (F : Type u)
    [_root_.Field F] [CharP F p] [Infinite F] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] :
    PaperLib.Field.IsZLarge F := by
  have _ : (p : F) = 0 := CharP.cast_eq_zero F p
  exact PaperLib.Field.isZLarge_of_infinite_isAlgebraic_zmod_unconditional (p := p) F

/-! ### 3. Full Three-Way Corollaries (`Fact 5.2` & `Fact 6.3`) -/

/-- Additive commutative group structure on `ULift ℤ`. -/
local instance instAddCommGroupULiftInt : AddCommGroup (ULift.{u} ℤ) where
  zero := ⟨0⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul z a := ⟨z • a.down⟩
  add_assoc _ _ _ := ULift.ext (add_assoc _ _ _)
  zero_add _ := ULift.ext (zero_add _)
  add_zero _ := ULift.ext (add_zero _)
  neg_add_cancel _ := ULift.ext (neg_add_cancel _)
  add_comm _ _ := ULift.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ULift.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ULift.ext (zero_nsmul _)
  nsmul_succ _ _ := ULift.ext (succ_nsmul _ _)
  zsmul_zero' _ := ULift.ext (zero_zsmul _)
  zsmul_succ' _ _ := ULift.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ULift.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Linear order structure on `ULift ℤ`. -/
local instance instLinearOrderULiftInt : LinearOrder (ULift.{u} ℤ) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  min a b := if a.down ≤ b.down then a else b
  max a b := if a.down ≤ b.down then b else a
  le_refl a := le_refl a.down
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  le_total a b := le_total a.down b.down
  toDecidableLE a b := inferInstanceAs (Decidable (a.down ≤ b.down))
  compare a b := compareOfLessAndEq a b
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare_eq_compareOfLessAndEq _ _ := rfl

local instance instIsOrderedCancelAddMonoidULiftInt :
    IsOrderedCancelAddMonoid (ULift.{u} ℤ) where
  add_le_add_left a b h c := by
    change a.down + c.down ≤ b.down + c.down
    have h' : a.down ≤ b.down := h
    omega
  le_of_add_le_add_left a b c h := by
    change b.down ≤ c.down
    have h' : a.down + b.down ≤ a.down + c.down := h
    omega

local instance instNontrivialULiftInt : Nontrivial (ULift.{u} ℤ) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩

private lemma ringChar_eq_of_injective {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (hf : Function.Injective f) : ringChar R = ringChar S := by
  let p := ringChar S
  have hcS : CharP S p := ringChar.charP S
  have hcR : CharP R p :=
    ⟨fun n ↦ (map_eq_zero_iff f hf).symm.trans
      ((iff_of_eq (congrArg (· = 0) (map_natCast f n))).trans
        (@CharP.cast_eq_zero_iff S _ p hcS n))⟩
  exact @ringChar.eq R _ p hcR

/-- **Full Anscombe–Fehm Existential Equivalence (`(0^∃) ↔ (1^∃) ↔ (2^∃)`)**: for any field `F`,
existence of some equal-characteristic nontrivially Henselian `(K, A)` with `ResidueField A ≡ F` and
`A` $\exists$-$\emptyset$-definable, uniform $\exists$-$\emptyset$-definability across all Henselian
`(L, B)` with `ResidueField B ≡ F`, and `¬ Field.HasEmbeddedResidue F` are pairwise equivalent. -/
@[megatheorem_corollary]
theorem existentialZeroDefinable_iff_not_hasEmbeddedResidue (F : Type u) [_root_.Field F] :
    (∃ (K : Type u) (_ : _root_.Field K) (A : ValuationSubring K) (_ : HenselianLocalRing A),
      A ≠ ⊤ ∧ ringChar K = ringChar (ResidueField A) ∧
      RingElemEquiv (ResidueField A) F ∧ A.IsExistentialZeroDefinable) ↔
    ¬ PaperLib.Field.HasEmbeddedResidue F := by
  constructor
  · rintro ⟨K, _, A, _, hne, hchar, hRes, hDef⟩
    intro hEmb
    exact A.not_hasEmbeddedResidue_of_isExistentialZeroDefinable hne hchar hDef
      (hEmb.of_ringElemEquiv hRes.symm)
  · intro hNotEmb
    obtain ⟨⟨ψ, hEx⟩, hψ⟩ := exists_existentialFormula_of_not_hasEmbeddedResidue.{u, u} hNotEmb
    let K : Type u := HahnSeries (ULift.{u} ℤ) F
    let A := (HahnSeries.valuation (ULift.{u} ℤ) F).valuationSubring
    let eRes := HahnSeries.residueFieldValuationSubringEquiv (ULift.{u} ℤ) F
    have hResEquiv : RingElemEquiv (ResidueField A) F := RingElemEquiv.of_ringEquiv eRes
    have hchar : ringChar K = ringChar (ResidueField A) :=
      (ringChar_eq_of_injective (HahnSeries.C : F →+* K) HahnSeries.C_injective).symm.trans
        (ringChar_eq_of_injective eRes.toRingHom eRes.injective).symm
    exact ⟨K, inferInstance, A, inferInstance,
      HahnSeries.ne_top_valuationSubring_of_nontrivial (ULift.{u} ℤ) F, hchar, hResEquiv,
      ⟨ψ, hEx, hψ A hResEquiv⟩⟩

/-- **Full Anscombe–Fehm Universal Equivalence (`(0^∀) ↔ (2^∀)`)**. -/
@[megatheorem_corollary]
theorem universalZeroDefinable_iff_not_isZLarge (F : Type u) [_root_.Field F] :
    (∃ (K : Type u) (_ : _root_.Field K) (A : ValuationSubring K) (_ : HenselianLocalRing A),
      A ≠ ⊤ ∧ ringChar K = ringChar (ResidueField A) ∧
      RingElemEquiv (ResidueField A) F ∧ A.IsUniversalZeroDefinable) ↔
    ¬ PaperLib.Field.IsZLarge F := by
  constructor
  · rintro ⟨K, _, A, _, hne, hchar, hRes, hDef⟩
    intro hZL
    exact A.not_isZLarge_of_isUniversalZeroDefinable hne hchar hDef
      (hZL.of_ringElemEquiv hRes.symm)
  · intro hNotZL
    obtain ⟨⟨ψ, hUniv⟩, hψ⟩ := exists_universalFormula_of_not_isZLarge.{u, u} hNotZL
    let K : Type u := HahnSeries (ULift.{u} ℤ) F
    let A := (HahnSeries.valuation (ULift.{u} ℤ) F).valuationSubring
    let eRes := HahnSeries.residueFieldValuationSubringEquiv (ULift.{u} ℤ) F
    have hResEquiv : RingElemEquiv (ResidueField A) F := RingElemEquiv.of_ringEquiv eRes
    have hchar : ringChar K = ringChar (ResidueField A) :=
      (ringChar_eq_of_injective (HahnSeries.C : F →+* K) HahnSeries.C_injective).symm.trans
        (ringChar_eq_of_injective eRes.toRingHom eRes.injective).symm
    exact ⟨K, inferInstance, A, inferInstance,
      HahnSeries.ne_top_valuationSubring_of_nontrivial (ULift.{u} ℤ) F, hchar, hResEquiv,
      ⟨ψ, hUniv, hψ A hResEquiv⟩⟩

end Field

namespace ValuationSubring

/-- **Anscombe–Fehm Classical Existential Definability (`Fact 6.3` / AF17 Corollary 6.2)**:
for any Henselian valuation subring `A` whose residue field is a non-algebraically-closed algebraic
extension of `𝔽_p`, `A` is $\exists$-$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$
(deduced from `Field.not_hasEmbeddedResidue_of_isAlgebraic_zmod` and `(2^∃) ⇒ (1^∃)`). -/
theorem isExistentialZeroDefinable_of_isAlgebraic_zmod {p : ℕ} [Fact p.Prime] {K : Type u}
    [_root_.Field K] (A : ValuationSubring K) [HenselianLocalRing A]
    [Algebra (ZMod p) (ResidueField A)] [Algebra.IsAlgebraic (ZMod p) (ResidueField A)]
    (hNotAlg : ¬ IsAlgClosed (ResidueField A)) :
    A.IsExistentialZeroDefinable := by
  have hNotEmb : ¬ PaperLib.Field.HasEmbeddedResidue (ResidueField A) :=
    Field.not_hasEmbeddedResidue_of_isAlgebraic_zmod (p := p) hNotAlg
  obtain ⟨⟨ψ, hEx⟩, hψ⟩ :=
    Field.exists_existentialFormula_of_not_hasEmbeddedResidue.{u, u} hNotEmb
  exact ⟨ψ, hEx, hψ A (RingElemEquiv.refl _)⟩

end ValuationSubring
