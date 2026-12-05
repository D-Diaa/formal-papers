module

public import PaperLib.Algebra.CharP.Two
public import PaperLib.Dynamics.Teichmuller.ConeMeasure
public import PaperLib.Dynamics.Teichmuller.PeriodCoordinate

/-!
# Quadratic Differentials, Orientation Double Covers, and Anti-Invariant Cohomology

This module develops the combinatorial, cohomological, and flat-geometric foundations of strata
of meromorphic quadratic differentials with at most simple poles, their canonical branched
orientation double covers into Abelian strata, and their anti-invariant period coordinates.

## Main declarations

* `Dynamics.IsAdmissibleQuadStratum`, `Dynamics.oddSingularityFinset`,
  `Dynamics.evenSingularityFinset`, `Dynamics.oddSingularityCard`, `Dynamics.evenSingularityCard`,
  `Dynamics.LiftedSingularity`, `Dynamics.liftedSingularityProj`,
  `Dynamics.liftedSingularityInvolution`, `Dynamics.liftedAbelianOrderInt`,
  `Dynamics.liftedAbelianOrder`, `Dynamics.doubleCoverGenusInt`, `Dynamics.doubleCoverGenus`.
* `Dynamics.even_oddSingularityCard`, `Dynamics.one_le_card_of_isAdmissibleQuadStratum`,
  `Dynamics.four_le_card_and_oddSingularityCard_of_genus_zero`, `Dynamics.one_le_doubleCoverGenus`,
  `Dynamics.riemann_hurwitz_doubleCoverGenus_int`, `Dynamics.riemann_hurwitz_doubleCoverGenus_nat`,
  `Dynamics.card_liftedSingularity`, `Dynamics.sum_liftedAbelianOrder_int`,
  `Dynamics.sum_liftedAbelianOrder`.
* `Dynamics.involutionPositiveSpace`, `Dynamics.involutionNegativeSpace`, `Dynamics.fieldEvenProj`,
  `Dynamics.fieldOddProj`, `Dynamics.fieldInvolutionEigenspaceEquiv`,
  `Dynamics.isCompl_involutionPositiveSpace_involutionNegativeSpace`,
  `Dynamics.finrank_involutionNegativeSpace_eq_sub`,
  `Dynamics.cover_and_antiInvariant_period_finrank`.
* `Dynamics.halfTranslationMap`, `Dynamics.coverCoordProj`, `Dynamics.liftedHalfTranslationMap`,
  `Dynamics.coverDeckInvolution`, `Dynamics.planarGLPosLinearEquiv`, `Dynamics.coverGLPosEquiv`,
  `Dynamics.planarGLPos_conj_halfTranslationMap`,
  `Dynamics.coverGLPosEquiv_comm_coverDeckInvolution`,
  `Dynamics.liftedHalfTranslationMap_comm_coverDeckInvolution`,
  `Dynamics.coverGLPos_conj_liftedHalfTranslationMap`,
  `Dynamics.prodMatTwoRealAct_mem_antiInvariant_prod`.
* `Dynamics.pillowcaseQuadOrder`, `Dynamics.genusTwoTripleQuadOrder`,
  `Dynamics.nonAdmissibleQuadOrder`, `Dynamics.exists_isAdmissibleQuadStratum_fin_four`,
  `Dynamics.exists_not_isAdmissibleQuadStratum_fin_four`.
-/

@[expose] public section

open scoped MatrixGroups

namespace Dynamics

section QuadStratum

variable {S : Type*} [Fintype S]

/-- Predicate that `(g, μ)` is an admissible meromorphic quadratic differential stratum profile on
`[Fintype S]`: `-1 ≤ μ s`, `∑ s, μ s = 4 * g - 4`, and `¬ (g = 1 ∧ IsEmpty S)`. -/
def IsAdmissibleQuadStratum (g : ℕ) (μ : S → ℤ) : Prop :=
  (∀ s, -1 ≤ μ s) ∧ (∑ s, μ s = 4 * (g : ℤ) - 4) ∧ ¬ (g = 1 ∧ IsEmpty S)

/-- Definitional expansion of `Dynamics.IsAdmissibleQuadStratum`. -/
theorem isAdmissibleQuadStratum_def (g : ℕ) (μ : S → ℤ) :
    IsAdmissibleQuadStratum g μ =
      ((∀ s, -1 ≤ μ s) ∧ (∑ s, μ s = 4 * (g : ℤ) - 4) ∧ ¬ (g = 1 ∧ IsEmpty S)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleQuadStratum`. -/
@[simp, grind =] theorem isAdmissibleQuadStratum_iff {g : ℕ} {μ : S → ℤ} :
    IsAdmissibleQuadStratum g μ ↔
      (∀ s, -1 ≤ μ s) ∧ (∑ s, μ s = 4 * (g : ℤ) - 4) ∧ ¬ (g = 1 ∧ IsEmpty S) := Iff.rfl

/-- Transfer of `IsAdmissibleQuadStratum` across a bijection of singularity index types. -/
theorem IsAdmissibleQuadStratum.congr {T : Type*} [Fintype T] {g : ℕ} {μ : S → ℤ}
    (e : T ≃ S) (h : IsAdmissibleQuadStratum g μ) : IsAdmissibleQuadStratum g (μ ∘ e) :=
  ⟨fun t ↦ h.1 (e t),
    by rw [Function.comp_def, Fintype.sum_equiv e _ μ (fun _ ↦ rfl), h.2.1],
    fun ⟨hg1, _⟩ ↦ h.2.2 ⟨hg1, e.symm.isEmpty⟩⟩

/-- Equivalence invariance of `IsAdmissibleQuadStratum` along `e : T ≃ S`. -/
theorem isAdmissibleQuadStratum_comp_equiv_iff {T : Type*} [Fintype T] {g : ℕ} {μ : S → ℤ}
    (e : T ≃ S) : IsAdmissibleQuadStratum g (μ ∘ e) ↔ IsAdmissibleQuadStratum g μ :=
  ⟨fun h ↦ by have h' := h.congr e.symm; convert h' using 1; ext s; simp, fun h ↦ h.congr e⟩

/-- The finite set of singularities `s : S` at which `μ s` is odd. -/
def oddSingularityFinset (μ : S → ℤ) : Finset S := Finset.univ.filter fun s ↦ Odd (μ s)

/-- Definitional expansion of `Dynamics.oddSingularityFinset`. -/
theorem oddSingularityFinset_def (μ : S → ℤ) :
    oddSingularityFinset μ = Finset.univ.filter fun s ↦ Odd (μ s) := rfl

/-- Membership characterization for `Dynamics.oddSingularityFinset`. -/
@[simp, grind =] theorem mem_oddSingularityFinset_iff {μ : S → ℤ} {s : S} :
    s ∈ oddSingularityFinset μ ↔ Odd (μ s) := by simp [oddSingularityFinset]

/-- The finite set of singularities `s : S` at which `μ s` is even. -/
def evenSingularityFinset (μ : S → ℤ) : Finset S := Finset.univ.filter fun s ↦ Even (μ s)

/-- Definitional expansion of `Dynamics.evenSingularityFinset`. -/
theorem evenSingularityFinset_def (μ : S → ℤ) :
    evenSingularityFinset μ = Finset.univ.filter fun s ↦ Even (μ s) := rfl

/-- Membership characterization for `Dynamics.evenSingularityFinset`. -/
@[simp, grind =] theorem mem_evenSingularityFinset_iff {μ : S → ℤ} {s : S} :
    s ∈ evenSingularityFinset μ ↔ Even (μ s) := by simp [evenSingularityFinset]

/-- Number of odd-order singularities of `μ`. -/
def oddSingularityCard (μ : S → ℤ) : ℕ := (oddSingularityFinset μ).card

/-- Definitional expansion of `Dynamics.oddSingularityCard`. -/
theorem oddSingularityCard_def (μ : S → ℤ) :
    oddSingularityCard μ = (oddSingularityFinset μ).card := rfl

/-- Identification of `Fintype.card {s : S // Odd (μ s)}` with `oddSingularityCard μ`. -/
theorem oddSingularityCard_eq_card_subtype (μ : S → ℤ) :
    Fintype.card {s : S // Odd (μ s)} = oddSingularityCard μ :=
  Fintype.card_subtype (fun s ↦ Odd (μ s))

/-- Number of even-order singularities of `μ`. -/
def evenSingularityCard (μ : S → ℤ) : ℕ := (evenSingularityFinset μ).card

/-- Definitional expansion of `Dynamics.evenSingularityCard`. -/
theorem evenSingularityCard_def (μ : S → ℤ) :
    evenSingularityCard μ = (evenSingularityFinset μ).card := rfl

/-- Identification of `Fintype.card {s : S // Even (μ s)}` with `evenSingularityCard μ`. -/
theorem evenSingularityCard_eq_card_subtype (μ : S → ℤ) :
    Fintype.card {s : S // Even (μ s)} = evenSingularityCard μ :=
  Fintype.card_subtype (fun s ↦ Even (μ s))

/-- The odd and even singularity counts partition `Fintype.card S`. -/
theorem oddSingularityCard_add_evenSingularityCard (μ : S → ℤ) :
    oddSingularityCard μ + evenSingularityCard μ = Fintype.card S := by
  have h : evenSingularityFinset μ = Finset.univ.filter fun s : S ↦ ¬ Odd (μ s) := by
    ext s; simp [evenSingularityFinset, Int.not_odd_iff_even]
  rw [oddSingularityCard, evenSingularityCard, oddSingularityFinset, h,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- The odd singularity count never exceeds `Fintype.card S`. -/
theorem oddSingularityCard_le_card (μ : S → ℤ) : oddSingularityCard μ ≤ Fintype.card S := by
  have h := oddSingularityCard_add_evenSingularityCard μ; omega

end QuadStratum

section DoubleCoverDefs

/-- The lifted singularity type `S_odd ⊔ (S_even × Bool)` on the orientation double cover. -/
def LiftedSingularity {S : Type*} (μ : S → ℤ) : Type _ :=
  {s : S // Odd (μ s)} ⊕ ({s : S // Even (μ s)} × Bool)

/-- Definitional expansion of `Dynamics.LiftedSingularity`. -/
theorem liftedSingularity_def {S : Type*} (μ : S → ℤ) :
    LiftedSingularity μ = ({s : S // Odd (μ s)} ⊕ ({s : S // Even (μ s)} × Bool)) := rfl

/-- Finite type instance on `LiftedSingularity μ` when `S` is finite. -/
instance instFintypeLiftedSingularity {S : Type*} [Fintype S] (μ : S → ℤ) :
    Fintype (LiftedSingularity μ) := instFintypeSum _ _

/-- Canonical projection from `LiftedSingularity μ` to the base singularity set `S`. -/
def liftedSingularityProj {S : Type*} (μ : S → ℤ) : LiftedSingularity μ → S
  | Sum.inl s => s.1 | Sum.inr p => p.1.1

/-- Definitional expansion of `Dynamics.liftedSingularityProj`. -/
theorem liftedSingularityProj_def {S : Type*} (μ : S → ℤ) (x : LiftedSingularity μ) :
    liftedSingularityProj μ x = match x with | Sum.inl s => s.1 | Sum.inr p => p.1.1 := rfl

/-- Evaluation of `Dynamics.liftedSingularityProj` on an odd-order ramification point. -/
@[simp, grind =] theorem liftedSingularityProj_inl {S : Type*} (μ : S → ℤ)
    (s : {s : S // Odd (μ s)}) : liftedSingularityProj μ (Sum.inl s) = s.1 := rfl

/-- Evaluation of `Dynamics.liftedSingularityProj` on a sheet lift of an even-order singularity. -/
@[simp, grind =] theorem liftedSingularityProj_inr {S : Type*} (μ : S → ℤ)
    (p : {s : S // Even (μ s)} × Bool) : liftedSingularityProj μ (Sum.inr p) = p.1.1 := rfl

/-- Deck involution on `LiftedSingularity μ`, fixing odd-order ramification points and swapping
the two sheets `(s, b) ↔ (s, !b)` over even-order singularities. -/
def liftedSingularityInvolution {S : Type*} (μ : S → ℤ) :
    LiftedSingularity μ ≃ LiftedSingularity μ where
  toFun | Sum.inl s => Sum.inl s | Sum.inr (s, b) => Sum.inr (s, !b)
  invFun | Sum.inl s => Sum.inl s | Sum.inr (s, b) => Sum.inr (s, !b)
  left_inv | Sum.inl _ => rfl | Sum.inr (_, b) => by cases b <;> rfl
  right_inv | Sum.inl _ => rfl | Sum.inr (_, b) => by cases b <;> rfl

/-- Definitional expansion of `Dynamics.liftedSingularityInvolution`. -/
theorem liftedSingularityInvolution_def {S : Type*} (μ : S → ℤ) (x : LiftedSingularity μ) :
    liftedSingularityInvolution μ x =
      match x with | Sum.inl s => Sum.inl s | Sum.inr (s, b) => Sum.inr (s, !b) := rfl

/-- `Dynamics.liftedSingularityInvolution` fixes every odd-order ramification point. -/
@[simp, grind =] theorem liftedSingularityInvolution_inl {S : Type*} (μ : S → ℤ)
    (s : {s : S // Odd (μ s)}) : liftedSingularityInvolution μ (Sum.inl s) = Sum.inl s := rfl

/-- `Dynamics.liftedSingularityInvolution` swaps sheets over an even-order singularity. -/
@[simp, grind =] theorem liftedSingularityInvolution_inr {S : Type*} (μ : S → ℤ)
    (s : {s : S // Even (μ s)}) (b : Bool) :
    liftedSingularityInvolution μ (Sum.inr (s, b)) = Sum.inr (s, !b) := rfl

/-- `Dynamics.liftedSingularityInvolution` is self-inverse. -/
@[simp, grind =] theorem liftedSingularityInvolution_symm {S : Type*} (μ : S → ℤ) :
    (liftedSingularityInvolution μ).symm = liftedSingularityInvolution μ := rfl

/-- Involutive property of `Dynamics.liftedSingularityInvolution`. -/
@[simp, grind =] theorem liftedSingularityInvolution_apply_apply {S : Type*} (μ : S → ℤ)
    (x : LiftedSingularity μ) :
    liftedSingularityInvolution μ (liftedSingularityInvolution μ x) = x :=
  (liftedSingularityInvolution μ).left_inv x

/-- `Dynamics.liftedSingularityInvolution` preserves fibers of `Dynamics.liftedSingularityProj`. -/
@[simp, grind =] theorem liftedSingularityProj_involution {S : Type*} (μ : S → ℤ)
    (x : LiftedSingularity μ) :
    liftedSingularityProj μ (liftedSingularityInvolution μ x) = liftedSingularityProj μ x := by
  rcases x with s | ⟨s, b⟩ <;> rfl

/-- Integer-valued lifted Abelian zero-order profile on `LiftedSingularity μ`. -/
def liftedAbelianOrderInt {S : Type*} (μ : S → ℤ) : LiftedSingularity μ → ℤ
  | Sum.inl s => μ s.1 + 1 | Sum.inr p => μ p.1.1 / 2

/-- Definitional expansion of `Dynamics.liftedAbelianOrderInt`. -/
theorem liftedAbelianOrderInt_def {S : Type*} (μ : S → ℤ) (x : LiftedSingularity μ) :
    liftedAbelianOrderInt μ x =
      match x with | Sum.inl s => μ s.1 + 1 | Sum.inr p => μ p.1.1 / 2 := rfl

/-- Value of `Dynamics.liftedAbelianOrderInt` at an odd-order ramification point. -/
@[simp, grind =] theorem liftedAbelianOrderInt_inl {S : Type*} (μ : S → ℤ)
    (s : {s : S // Odd (μ s)}) : liftedAbelianOrderInt μ (Sum.inl s) = μ s.1 + 1 := rfl

/-- Value of `Dynamics.liftedAbelianOrderInt` at a sheet lift of an even-order singularity. -/
@[simp, grind =] theorem liftedAbelianOrderInt_inr {S : Type*} (μ : S → ℤ)
    (p : {s : S // Even (μ s)} × Bool) : liftedAbelianOrderInt μ (Sum.inr p) = μ p.1.1 / 2 := rfl

/-- Natural-number lifted Abelian zero-order profile `κ̂(μ) : LiftedSingularity μ → ℕ` via
`Int.natAbs` (exact whenever `-1 ≤ μ s`). -/
def liftedAbelianOrder {S : Type*} (μ : S → ℤ) (x : LiftedSingularity μ) : ℕ :=
  (liftedAbelianOrderInt μ x).natAbs

/-- Definitional expansion of `Dynamics.liftedAbelianOrder`. -/
theorem liftedAbelianOrder_def {S : Type*} (μ : S → ℤ) (x : LiftedSingularity μ) :
    liftedAbelianOrder μ x = (liftedAbelianOrderInt μ x).natAbs := rfl

/-- Value of `Dynamics.liftedAbelianOrder` at an odd-order ramification point. -/
@[simp, grind =] theorem liftedAbelianOrder_inl {S : Type*} (μ : S → ℤ)
    (s : {s : S // Odd (μ s)}) : liftedAbelianOrder μ (Sum.inl s) = (μ s.1 + 1).natAbs := rfl

/-- Value of `Dynamics.liftedAbelianOrder` at a sheet lift of an even-order singularity. -/
@[simp, grind =] theorem liftedAbelianOrder_inr {S : Type*} (μ : S → ℤ)
    (p : {s : S // Even (μ s)} × Bool) :
    liftedAbelianOrder μ (Sum.inr p) = (μ p.1.1 / 2).natAbs := rfl

/-- Deck-involution invariance of `Dynamics.liftedAbelianOrderInt`. -/
@[simp, grind =] theorem liftedAbelianOrderInt_involution {S : Type*} (μ : S → ℤ)
    (x : LiftedSingularity μ) :
    liftedAbelianOrderInt μ (liftedSingularityInvolution μ x) = liftedAbelianOrderInt μ x := by
  rcases x with s | ⟨s, b⟩ <;> rfl

/-- Deck-involution invariance of `liftedAbelianOrder`. -/
@[simp, grind =] theorem liftedAbelianOrder_involution {S : Type*} (μ : S → ℤ)
    (x : LiftedSingularity μ) :
    liftedAbelianOrder μ (liftedSingularityInvolution μ x) = liftedAbelianOrder μ x := by
  rw [liftedAbelianOrder_def, liftedAbelianOrder_def, liftedAbelianOrderInt_involution]

/-- Nonnegativity of `liftedAbelianOrderInt μ x` whenever `-1 ≤ μ s` for all `s`. -/
theorem liftedAbelianOrderInt_nonneg {S : Type*} {μ : S → ℤ} (hpoles : ∀ s, -1 ≤ μ s)
    (x : LiftedSingularity μ) : 0 ≤ liftedAbelianOrderInt μ x := by
  rcases x with ⟨s, _⟩ | ⟨⟨s, ⟨k, hk⟩⟩, _⟩
  · have hs := hpoles s; simp only [liftedAbelianOrderInt_inl]; omega
  · have hs := hpoles s; simp only [liftedAbelianOrderInt_inr]; omega

/-- Exact integer coercion `((liftedAbelianOrder μ x : ℕ) : ℤ) = liftedAbelianOrderInt μ x` when
`∀ s, -1 ≤ μ s`. -/
theorem coe_liftedAbelianOrder {S : Type*} {μ : S → ℤ} (hpoles : ∀ s, -1 ≤ μ s)
    (x : LiftedSingularity μ) : ((liftedAbelianOrder μ x : ℕ) : ℤ) = liftedAbelianOrderInt μ x :=
  Int.natAbs_of_nonneg (liftedAbelianOrderInt_nonneg hpoles x)

/-- Signed orientation double-cover genus `2 * g - 1 + n_odd / 2 : ℤ`. -/
def doubleCoverGenusInt {S : Type*} [Fintype S] (g : ℕ) (μ : S → ℤ) : ℤ :=
  2 * (g : ℤ) - 1 + (oddSingularityCard μ / 2 : ℕ)

/-- Definitional expansion of `Dynamics.doubleCoverGenusInt`. -/
theorem doubleCoverGenusInt_def {S : Type*} [Fintype S] (g : ℕ) (μ : S → ℤ) :
    doubleCoverGenusInt g μ = 2 * (g : ℤ) - 1 + (oddSingularityCard μ / 2 : ℕ) := rfl

/-- Orientation double-cover genus `ĝ(g, μ) : ℕ` via `Int.natAbs`. -/
def doubleCoverGenus {S : Type*} [Fintype S] (g : ℕ) (μ : S → ℤ) : ℕ :=
  (doubleCoverGenusInt g μ).natAbs

/-- Definitional expansion of `Dynamics.doubleCoverGenus`. -/
theorem doubleCoverGenus_def {S : Type*} [Fintype S] (g : ℕ) (μ : S → ℤ) :
    doubleCoverGenus g μ = (doubleCoverGenusInt g μ).natAbs := rfl

end DoubleCoverDefs

section DoubleCoverTheorems

variable {S : Type*} [Fintype S]

private lemma sum_eq_odd_add_even (μ : S → ℤ) :
    ∑ s : S, μ s =
      (∑ s ∈ oddSingularityFinset μ, μ s) + (∑ s ∈ evenSingularityFinset μ, μ s) := by
  have hcomp : evenSingularityFinset μ = (Finset.univ.filter fun s : S ↦ ¬ Odd (μ s)) := by
    ext s; simp [evenSingularityFinset, Int.not_odd_iff_even]
  rw [oddSingularityFinset, hcomp,
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (fun s ↦ Odd (μ s))]

/-- On a genus-`0` surface, any admissible quadratic stratum profile has `4 ≤ Fintype.card S`. -/
theorem four_le_card_of_isAdmissibleQuadStratum_zero {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum 0 μ) : 4 ≤ Fintype.card S := by
  have hlow : -(Fintype.card S : ℤ) ≤ ∑ s : S, μ s :=
    (by simp : -(Fintype.card S : ℤ) = ∑ _s : S, (-1 : ℤ)).trans_le
      (Finset.sum_le_sum fun s _ ↦ hadm.1 s)
  have hsum := hadm.2.1; omega

/-- On a genus-`0` surface, any admissible quadratic stratum profile has at least `4` odd-order
singularities. -/
theorem four_le_oddSingularityCard_of_isAdmissibleQuadStratum_zero {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum 0 μ) : 4 ≤ oddSingularityCard μ := by
  have hsplit := sum_eq_odd_add_even μ
  have heven_nonneg : 0 ≤ ∑ s ∈ evenSingularityFinset μ, μ s := Finset.sum_nonneg fun s hs ↦ by
    have hge := hadm.1 s; rcases mem_evenSingularityFinset_iff.mp hs with ⟨k, hk⟩; omega
  have hodd_low : -(oddSingularityCard μ : ℤ) ≤ ∑ s ∈ oddSingularityFinset μ, μ s :=
    (by simp [oddSingularityCard] :
      -(oddSingularityCard μ : ℤ) = ∑ _s ∈ oddSingularityFinset μ, (-1 : ℤ)).trans_le
      (Finset.sum_le_sum fun s _ ↦ hadm.1 s)
  have hsum := hadm.2.1; omega

/-- Combined genus-`0` lower bound `4 ≤ Fintype.card S ∧ 4 ≤ oddSingularityCard μ`. -/
theorem four_le_card_and_oddSingularityCard_of_genus_zero {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hg : g = 0) :
    4 ≤ Fintype.card S ∧ 4 ≤ oddSingularityCard μ :=
  ⟨four_le_card_of_isAdmissibleQuadStratum_zero (hg ▸ hadm),
    four_le_oddSingularityCard_of_isAdmissibleQuadStratum_zero (hg ▸ hadm)⟩

/-- Every admissible quadratic stratum profile has `1 ≤ Fintype.card S`. -/
theorem one_le_card_of_isAdmissibleQuadStratum {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) : 1 ≤ Fintype.card S := by
  by_contra hlt
  have hemp : IsEmpty S := Fintype.card_eq_zero_iff.mp (by omega)
  have hzero : ∑ s : S, μ s = 0 := by simp
  exact hadm.2.2 ⟨by have := hadm.2.1; omega, hemp⟩

/-- For any admissible quadratic stratum profile, `oddSingularityCard μ` is even. -/
theorem even_oddSingularityCard {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) : Even (oddSingularityCard μ) := by
  have hmod : (∑ s : S, μ s) % 2 = (oddSingularityCard μ : ℤ) % 2 := by
    rw [sum_eq_odd_add_even μ, Int.add_emod]
    have heven : (∑ s ∈ evenSingularityFinset μ, μ s) % 2 = 0 :=
      Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun s hs ↦
        even_iff_two_dvd.mp (mem_evenSingularityFinset_iff.mp hs))
    have hodd : (∑ s ∈ oddSingularityFinset μ, μ s) % 2 = (oddSingularityCard μ : ℤ) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_congr rfl fun s hs ↦
        Int.odd_iff.mp (mem_oddSingularityFinset_iff.mp hs), Finset.sum_const, nsmul_eq_mul,
        mul_one, oddSingularityCard]
    rw [heven, hodd, add_zero, Int.emod_emod]
  rw [hadm.2.1] at hmod; rw [Nat.even_iff]; omega

/-- For any admissible quadratic stratum profile, `1 ≤ doubleCoverGenusInt g μ`. -/
theorem one_le_doubleCoverGenusInt {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) : 1 ≤ doubleCoverGenusInt g μ := by
  rw [doubleCoverGenusInt_def]
  rcases eq_or_ne g 0 with rfl | hg
  · have h4 := four_le_oddSingularityCard_of_isAdmissibleQuadStratum_zero hadm; omega
  · omega

/-- Coercion of `doubleCoverGenus g μ` to `ℤ` equals `doubleCoverGenusInt g μ` when admissible. -/
theorem coe_doubleCoverGenus {g : ℕ} {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ) :
    (doubleCoverGenus g μ : ℤ) = doubleCoverGenusInt g μ := by
  rw [doubleCoverGenus_def, Int.natAbs_of_nonneg]
  have h1 := one_le_doubleCoverGenusInt hadm; omega

/-- The orientation double cover of an admissible quadratic differential has genus at least `1`. -/
theorem one_le_doubleCoverGenus {g : ℕ} {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ) :
    1 ≤ doubleCoverGenus g μ := by
  have hcoe := coe_doubleCoverGenus hadm
  have h1 := one_le_doubleCoverGenusInt hadm; omega

/-- Riemann–Hurwitz identity in `ℤ`:
`2 * doubleCoverGenus g μ - 2 = 2 * (2 * g - 2) + oddSingularityCard μ`. -/
theorem riemann_hurwitz_doubleCoverGenus_int {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    2 * (doubleCoverGenus g μ : ℤ) - 2 = 2 * (2 * (g : ℤ) - 2) + oddSingularityCard μ := by
  rw [coe_doubleCoverGenus hadm, doubleCoverGenusInt_def]
  rcases even_oddSingularityCard hadm with ⟨r, hr⟩; omega

/-- Subtraction-free `ℕ` form of Riemann–Hurwitz:
`2 * doubleCoverGenus g μ + 2 = 4 * g + oddSingularityCard μ`. -/
theorem riemann_hurwitz_doubleCoverGenus_nat {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    2 * doubleCoverGenus g μ + 2 = 4 * g + oddSingularityCard μ := by
  have hint := riemann_hurwitz_doubleCoverGenus_int hadm; omega

/-- Cardinality decomposition `Fintype.card (LiftedSingularity μ) = oddSingularityCard μ +
2 * evenSingularityCard μ`. -/
theorem card_liftedSingularity (μ : S → ℤ) :
    Fintype.card (LiftedSingularity μ) = oddSingularityCard μ + 2 * evenSingularityCard μ := by
  change Fintype.card ({s : S // Odd (μ s)} ⊕ ({s : S // Even (μ s)} × Bool)) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    oddSingularityCard_eq_card_subtype, evenSingularityCard_eq_card_subtype]; ring

/-- Additive identity `Fintype.card (LiftedSingularity μ) + oddSingularityCard μ =
2 * Fintype.card S`. -/
theorem card_liftedSingularity_add_oddSingularityCard (μ : S → ℤ) :
    Fintype.card (LiftedSingularity μ) + oddSingularityCard μ = 2 * Fintype.card S := by
  have hcard := card_liftedSingularity μ
  have hpart := oddSingularityCard_add_evenSingularityCard μ; omega

/-- Natural-number identity `Fintype.card (LiftedSingularity μ) = 2 * Fintype.card S -
oddSingularityCard μ`. -/
theorem card_liftedSingularity_eq_two_mul_sub (μ : S → ℤ) :
    Fintype.card (LiftedSingularity μ) = 2 * Fintype.card S - oddSingularityCard μ := by
  have h := card_liftedSingularity_add_oddSingularityCard μ; omega

/-- Lower bound `Fintype.card S ≤ Fintype.card (LiftedSingularity μ)`. -/
theorem card_le_card_liftedSingularity (μ : S → ℤ) :
    Fintype.card S ≤ Fintype.card (LiftedSingularity μ) := by
  have hcard := card_liftedSingularity μ
  have hpart := oddSingularityCard_add_evenSingularityCard μ; omega

/-- For any admissible quadratic stratum profile, `1 ≤ Fintype.card (LiftedSingularity μ)`. -/
theorem one_le_card_liftedSingularity {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) : 1 ≤ Fintype.card (LiftedSingularity μ) :=
  (one_le_card_of_isAdmissibleQuadStratum hadm).trans (card_le_card_liftedSingularity μ)

private lemma sum_liftedAbelianOrderInt_eq (μ : S → ℤ) :
    ∑ x : LiftedSingularity μ, liftedAbelianOrderInt μ x =
      (∑ s : S, μ s) + oddSingularityCard μ := by
  have hsum_eq : ∑ x : LiftedSingularity μ, liftedAbelianOrderInt μ x =
      (∑ s : {s : S // Odd (μ s)}, liftedAbelianOrderInt μ (Sum.inl s)) +
        ∑ p : {s : S // Even (μ s)} × Bool, liftedAbelianOrderInt μ (Sum.inr p) :=
    Fintype.sum_sum_type _
  rw [hsum_eq, Fintype.sum_prod_type]
  have hodd : ∑ s : {s : S // Odd (μ s)}, liftedAbelianOrderInt μ (Sum.inl s) =
      (∑ s : {s : S // Odd (μ s)}, μ s.1) + oddSingularityCard μ := by
    simp only [liftedAbelianOrderInt_inl, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, oddSingularityCard_eq_card_subtype, nsmul_eq_mul, mul_one]
  have heven : ∑ s : {s : S // Even (μ s)}, ∑ b : Bool, liftedAbelianOrderInt μ (Sum.inr (s, b)) =
      ∑ s : {s : S // ¬ Odd (μ s)}, μ s.1 := by
    have h2 : ∀ s : {s : S // Even (μ s)},
        ∑ b : Bool, liftedAbelianOrderInt μ (Sum.inr (s, b)) = μ s.1 := fun s ↦ by
      rcases s.2 with ⟨k, hk⟩; simp only [liftedAbelianOrderInt_inr, Fintype.sum_bool]; omega
    simp_rw [h2]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun s ↦ Int.not_odd_iff_even.symm) _ _ fun _ ↦ rfl
  rw [hodd, heven]
  have htot := Fintype.sum_subtype_add_sum_subtype (fun s : S ↦ Odd (μ s)) μ; omega

/-- Lifted Abelian Gauss–Bonnet identity in `ℤ`:
`(∑ x, liftedAbelianOrder μ x : ℤ) = 2 * doubleCoverGenus g μ - 2`. -/
theorem sum_liftedAbelianOrder_int {g : ℕ} {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ) :
    (∑ x : LiftedSingularity μ, (liftedAbelianOrder μ x : ℤ)) =
      2 * (doubleCoverGenus g μ : ℤ) - 2 := by
  simp_rw [coe_liftedAbelianOrder hadm.1]
  rw [sum_liftedAbelianOrderInt_eq, hadm.2.1, riemann_hurwitz_doubleCoverGenus_int hadm]; ring

/-- Lifted Abelian Gauss–Bonnet identity in `ℕ`:
`∑ x, liftedAbelianOrder μ x = 2 * doubleCoverGenus g μ - 2` (with `1 ≤ doubleCoverGenus g μ`). -/
theorem sum_liftedAbelianOrder {g : ℕ} {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ) :
    ∑ x : LiftedSingularity μ, liftedAbelianOrder μ x = 2 * doubleCoverGenus g μ - 2 := by
  have hint := sum_liftedAbelianOrder_int hadm
  have h1 := one_le_doubleCoverGenus hadm
  rw [← Nat.cast_sum] at hint; omega

end DoubleCoverTheorems

section InvolutionSplitting

variable {K W : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup W] [Module K W]

/-- Invariant (`+1`) eigenspace `ker (T - 1)` of `T : Module.End K W`. -/
abbrev involutionPositiveSpace (T : Module.End K W) : Submodule K W := LinearMap.ker (T - 1)

/-- Anti-invariant (`-1`) eigenspace `ker (T + 1)` of `T : Module.End K W`. -/
abbrev involutionNegativeSpace (T : Module.End K W) : Submodule K W := LinearMap.ker (T + 1)

/-- Even projection `(1 / 2) • (1 + T)` bridged directly to `Module.End.evenProj`. -/
noncomputable def fieldEvenProj (T : Module.End K W) : Module.End K W := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.evenProj T

/-- Pointwise evaluation `fieldEvenProj T w = 2⁻¹ • (w + T w)`. -/
@[simp, grind =] theorem fieldEvenProj_apply (T : Module.End K W) (w : W) :
    fieldEvenProj T w = (2 : K)⁻¹ • (w + T w) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  change Module.End.evenProj T w = (2 : K)⁻¹ • (w + T w)
  simpa only [invOf_eq_inv] using Module.End.evenProj_apply T w

/-- Odd projection `(1 / 2) • (1 - T)` bridged directly to `Module.End.oddProj`. -/
noncomputable def fieldOddProj (T : Module.End K W) : Module.End K W := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.oddProj T

/-- Pointwise evaluation `fieldOddProj T w = 2⁻¹ • (w - T w)`. -/
@[simp, grind =] theorem fieldOddProj_apply (T : Module.End K W) (w : W) :
    fieldOddProj T w = (2 : K)⁻¹ • (w - T w) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  change Module.End.oddProj T w = (2 : K)⁻¹ • (w - T w)
  simpa only [invOf_eq_inv] using Module.End.oddProj_apply T w

/-- Complementary sum `fieldEvenProj T + fieldOddProj T = 1`. -/
@[simp] theorem fieldEvenProj_add_fieldOddProj (T : Module.End K W) :
    fieldEvenProj T + fieldOddProj T = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.evenProj_add_oddProj T

/-- Idempotence of `fieldEvenProj T` when `T ^ 2 = 1`. -/
theorem isIdempotentElem_fieldEvenProj {T : Module.End K W} (hT : T ^ 2 = 1) :
    IsIdempotentElem (fieldEvenProj T) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.isIdempotentElem_evenProj hT

/-- Idempotence of `fieldOddProj T` when `T ^ 2 = 1`. -/
theorem isIdempotentElem_fieldOddProj {T : Module.End K W} (hT : T ^ 2 = 1) :
    IsIdempotentElem (fieldOddProj T) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.isIdempotentElem_oddProj hT

/-- Over any field `K` with `[NeZero (2 : K)]`, `T ^ 2 = 1` implies
`IsCompl (involutionPositiveSpace T) (involutionNegativeSpace T)`. -/
theorem isCompl_involutionPositiveSpace_involutionNegativeSpace
    {T : Module.End K W} (hT : T ^ 2 = 1) :
    IsCompl (involutionPositiveSpace T) (involutionNegativeSpace T) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.isCompl_ker_sub_one_ker_add_one hT

/-- Explicit `K`-linear eigenspace decomposition
`W ≃ₗ[K] involutionPositiveSpace T × involutionNegativeSpace T`, bridged directly to
`Module.End.involutionEigenspaceEquiv`. -/
noncomputable def fieldInvolutionEigenspaceEquiv {T : Module.End K W} (hT : T ^ 2 = 1) :
    W ≃ₗ[K] involutionPositiveSpace T × involutionNegativeSpace T := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.involutionEigenspaceEquiv hT

/-- The first coordinate of `fieldInvolutionEigenspaceEquiv hT w` coerces to `fieldEvenProj T w`. -/
@[simp, grind =] theorem coe_fst_fieldInvolutionEigenspaceEquiv {T : Module.End K W}
    (hT : T ^ 2 = 1) (w : W) :
    ((fieldInvolutionEigenspaceEquiv hT w).1 : W) = fieldEvenProj T w := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.coe_fst_involutionEigenspaceEquiv hT w

/-- The second coordinate of `fieldInvolutionEigenspaceEquiv hT w` coerces to `fieldOddProj T w`. -/
@[simp, grind =] theorem coe_snd_fieldInvolutionEigenspaceEquiv {T : Module.End K W}
    (hT : T ^ 2 = 1) (w : W) :
    ((fieldInvolutionEigenspaceEquiv hT w).2 : W) = fieldOddProj T w := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.coe_snd_involutionEigenspaceEquiv hT w

/-- Coordinate characterization of `Dynamics.fieldInvolutionEigenspaceEquiv`. -/
theorem fieldInvolutionEigenspaceEquiv_def {T : Module.End K W} (hT : T ^ 2 = 1) (w : W) :
    ((fieldInvolutionEigenspaceEquiv hT w).1 : W) = fieldEvenProj T w ∧
      ((fieldInvolutionEigenspaceEquiv hT w).2 : W) = fieldOddProj T w :=
  ⟨coe_fst_fieldInvolutionEigenspaceEquiv hT w, coe_snd_fieldInvolutionEigenspaceEquiv hT w⟩

/-- Inverse evaluation of `Dynamics.fieldInvolutionEigenspaceEquiv` as addition of components. -/
@[simp, grind =] theorem fieldInvolutionEigenspaceEquiv_symm_apply {T : Module.End K W}
    (hT : T ^ 2 = 1) (p : involutionPositiveSpace T × involutionNegativeSpace T) :
    (fieldInvolutionEigenspaceEquiv hT).symm p = (p.1 : W) + (p.2 : W) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  exact Module.End.involutionEigenspaceEquiv_symm_apply hT p

/-- Subtraction-free dimension identity `finrank K (ker (T + 1)) + finrank K W₀ = finrank K W`
whenever `W₀ ≃ₗ[K] ker (T - 1)` and `T ^ 2 = 1` on a finite-dimensional space `W`. -/
theorem finrank_involutionNegativeSpace_add_eq {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    [FiniteDimensional K W] {T : Module.End K W} (hT : T ^ 2 = 1)
    (e : W₀ ≃ₗ[K] LinearMap.ker (T - 1)) :
    Module.finrank K (LinearMap.ker (T + 1)) + Module.finrank K W₀ = Module.finrank K W := by
  have hprod : Module.finrank K W =
      Module.finrank K (LinearMap.ker (T - 1) × LinearMap.ker (T + 1)) :=
    (fieldInvolutionEigenspaceEquiv hT).finrank_eq
  rw [Module.finrank_prod, ← e.finrank_eq] at hprod; omega

/-- Dimension formula `finrank K (ker (T + 1)) = finrank K W - finrank K W₀` when
`W₀ ≃ₗ[K] ker (T - 1)` and `T ^ 2 = 1` on a finite-dimensional space `W`. -/
theorem finrank_involutionNegativeSpace_eq_sub {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    [FiniteDimensional K W] {T : Module.End K W} (hT : T ^ 2 = 1)
    (e : W₀ ≃ₗ[K] LinearMap.ker (T - 1)) :
    Module.finrank K (LinearMap.ker (T + 1)) = Module.finrank K W - Module.finrank K W₀ := by
  have h := finrank_involutionNegativeSpace_add_eq hT e; omega

/-- Exact `ℤ` identity for the relative cohomology rank `2 * ĝ + |Ŝ(μ)| - 1` of the orientation
double cover of an admissible quadratic stratum profile. -/
theorem cover_cohomology_rank_int {S : Type*} [Fintype S] {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    2 * (doubleCoverGenus g μ : ℤ) + Fintype.card (LiftedSingularity μ) - 1 =
      4 * (g : ℤ) + 2 * Fintype.card S - 3 := by
  have hrh := riemann_hurwitz_doubleCoverGenus_int hadm
  have hcard := card_liftedSingularity_add_oddSingularityCard μ; omega

/-- Subtraction-free `ℕ` identity `(2 * doubleCoverGenus g μ + |Ŝ(μ)| - 1) + 3 =
4 * g + 2 * Fintype.card S` for admissible `(g, μ)`. -/
theorem cover_cohomology_rank_add_three {S : Type*} [Fintype S] {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    (2 * doubleCoverGenus g μ + Fintype.card (LiftedSingularity μ) - 1) + 3 =
      4 * g + 2 * Fintype.card S := by
  have hint := cover_cohomology_rank_int hadm
  have h1 := one_le_card_liftedSingularity hadm; omega

/-- Natural-number identity `2 * doubleCoverGenus g μ + Fintype.card (LiftedSingularity μ) - 1 =
4 * g + 2 * Fintype.card S - 3` for admissible `(g, μ)`. -/
theorem cover_cohomology_rank_nat {S : Type*} [Fintype S] {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    2 * doubleCoverGenus g μ + Fintype.card (LiftedSingularity μ) - 1 =
      4 * g + 2 * Fintype.card S - 3 := by
  have h := cover_cohomology_rank_add_three hadm; omega

/-- Exact `ℤ` identity and positivity `1 ≤ 2 * (g : ℤ) + Fintype.card S - 2` for the anti-invariant
period dimension of any admissible quadratic stratum profile `(g, μ)`. -/
theorem antiInvariant_period_rank_int {S : Type*} [Fintype S] {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    1 ≤ 2 * (g : ℤ) + Fintype.card S - 2 ∧
      (2 * (doubleCoverGenus g μ : ℤ) + Fintype.card (LiftedSingularity μ) - 1) -
          (2 * (g : ℤ) + Fintype.card S - 1) =
        2 * (g : ℤ) + Fintype.card S - 2 := by
  have hcov := cover_cohomology_rank_int hadm
  rcases eq_or_ne g 0 with rfl | hg
  · have h4 := four_le_card_of_isAdmissibleQuadStratum_zero hadm; omega
  · have h1 := one_le_card_of_isAdmissibleQuadStratum hadm; omega

/-- Subtraction-free `ℕ` identity `(2 * g + Fintype.card S - 2) + 2 = 2 * g + Fintype.card S` for
admissible `(g, μ)`. -/
theorem antiInvariant_period_rank_add_two {S : Type*} [Fintype S] {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) :
    (2 * g + Fintype.card S - 2) + 2 = 2 * g + Fintype.card S := by
  have hpos := (antiInvariant_period_rank_int hadm).1; omega

/-- Cohomological cover rank and anti-invariant period dimension theorem for admissible `(g, μ)`. -/
theorem cover_and_antiInvariant_period_finrank {S W₀ : Type*} [Fintype S]
    [AddCommGroup W₀] [Module K W₀] [FiniteDimensional K W]
    {g : ℕ} {μ : S → ℤ} (hadm : IsAdmissibleQuadStratum g μ)
    {T : Module.End K W} (hT : T ^ 2 = 1) (e : W₀ ≃ₗ[K] LinearMap.ker (T - 1))
    (hW : Module.finrank K W = 2 * doubleCoverGenus g μ + Fintype.card (LiftedSingularity μ) - 1)
    (hW₀ : Module.finrank K W₀ = 2 * g + Fintype.card S - 1) :
    Module.finrank K W = 4 * g + 2 * Fintype.card S - 3 ∧
      Module.finrank K (LinearMap.ker (T + 1)) = 2 * g + Fintype.card S - 2 ∧
      Module.finrank K (LinearMap.ker (T + 1)) + 2 = 2 * g + Fintype.card S := by
  have hcov : Module.finrank K W = 4 * g + 2 * Fintype.card S - 3 :=
    hW.trans (cover_cohomology_rank_nat hadm)
  have hadd := finrank_involutionNegativeSpace_add_eq hT e
  have htwo := antiInvariant_period_rank_add_two hadm
  have h1 := one_le_card_of_isAdmissibleQuadStratum hadm
  refine ⟨hcov, ?_, ?_⟩ <;> omega

end InvolutionSplitting

section HalfTranslation

/-- Planar half-translation chart transition `z ↦ ε • z + c` on `ℂ` (`ε : ℤˣ`, `c : ℂ`). -/
def halfTranslationMap (ε : ℤˣ) (c : ℂ) (z : ℂ) : ℂ := (ε : ℤ) • z + c

/-- Pointwise evaluation of `Dynamics.halfTranslationMap`. -/
@[simp, grind =] theorem halfTranslationMap_apply (ε : ℤˣ) (c z : ℂ) :
    halfTranslationMap ε c z = (ε : ℤ) • z + c := rfl

/-- At `(1, 0)`, `Dynamics.halfTranslationMap` is the identity map. -/
@[simp] theorem halfTranslationMap_one_zero : halfTranslationMap 1 0 = id := by ext z; simp

/-- Composition law for planar half-translation chart transitions. -/
theorem halfTranslationMap_comp (ε₁ ε₂ : ℤˣ) (c₁ c₂ : ℂ) :
    halfTranslationMap ε₁ c₁ ∘ halfTranslationMap ε₂ c₂ =
      halfTranslationMap (ε₁ * ε₂) ((ε₁ : ℤ) • c₂ + c₁) := by
  ext z; simp [smul_add, mul_smul, add_assoc]

private lemma zsmul_inv_zsmul_units (ε : ℤˣ) (c : ℂ) :
    (ε : ℤ) • (((ε⁻¹ : ℤˣ) : ℤ) • c) = c := by
  have hε : ((ε : ℤ) * ((ε⁻¹ : ℤˣ) : ℤ)) = 1 := by exact_mod_cast Units.mul_inv ε
  rw [← mul_smul, hε, one_smul]

/-- Bundled bijection `ℂ ≃ ℂ` defined by a half-translation chart transition `(ε, c)`. -/
def halfTranslationEquiv (ε : ℤˣ) (c : ℂ) : ℂ ≃ ℂ where
  toFun := halfTranslationMap ε c
  invFun := halfTranslationMap ε⁻¹ (-(((ε⁻¹ : ℤˣ) : ℤ) • c))
  left_inv z := by
    change (halfTranslationMap ε⁻¹ (-(((ε⁻¹ : ℤˣ) : ℤ) • c)) ∘ halfTranslationMap ε c) z = z
    rw [halfTranslationMap_comp, inv_mul_cancel, add_neg_cancel, halfTranslationMap_one_zero, id_eq]
  right_inv z := by
    change (halfTranslationMap ε c ∘ halfTranslationMap ε⁻¹ (-(((ε⁻¹ : ℤˣ) : ℤ) • c))) z = z
    rw [halfTranslationMap_comp, mul_inv_cancel, smul_neg, zsmul_inv_zsmul_units, neg_add_cancel,
      halfTranslationMap_one_zero, id_eq]

/-- Forward evaluation of `Dynamics.halfTranslationEquiv`. -/
@[simp, grind =] theorem halfTranslationEquiv_apply (ε : ℤˣ) (c z : ℂ) :
    halfTranslationEquiv ε c z = (ε : ℤ) • z + c := rfl

/-- Inverse evaluation of `Dynamics.halfTranslationEquiv`. -/
@[simp, grind =] theorem halfTranslationEquiv_symm_apply (ε : ℤˣ) (c z : ℂ) :
    (halfTranslationEquiv ε c).symm z = ((ε⁻¹ : ℤˣ) : ℤ) • z + -(((ε⁻¹ : ℤˣ) : ℤ) • c) := rfl

private lemma int_units_sq (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

/-- Covering projection `π(w, δ) = δ • w` from lifted Abelian translation coordinates `ℂ × ℤˣ`
onto downstairs half-translation coordinates `ℂ`. -/
def coverCoordProj (p : ℂ × ℤˣ) : ℂ := (p.2 : ℤ) • p.1

/-- Pointwise evaluation of `Dynamics.coverCoordProj`. -/
@[simp, grind =] theorem coverCoordProj_apply (p : ℂ × ℤˣ) :
    coverCoordProj p = (p.2 : ℤ) • p.1 := rfl

/-- Canonical orientation double-cover lift `(w, δ) ↦ (w + (ε * δ) • c, ε * δ)` in lifted Abelian
translation coordinates `ℂ × ℤˣ`, acting as a pure translation on each sheet. -/
def liftedHalfTranslationMap (ε : ℤˣ) (c : ℂ) (p : ℂ × ℤˣ) : ℂ × ℤˣ :=
  (p.1 + ((ε * p.2 : ℤˣ) : ℤ) • c, ε * p.2)

/-- Pointwise evaluation of `Dynamics.liftedHalfTranslationMap`. -/
@[simp, grind =] theorem liftedHalfTranslationMap_apply (ε : ℤˣ) (c : ℂ) (p : ℂ × ℤˣ) :
    liftedHalfTranslationMap ε c p = (p.1 + ((ε * p.2 : ℤˣ) : ℤ) • c, ε * p.2) := rfl

/-- At `(1, 0)`, `Dynamics.liftedHalfTranslationMap` is the identity map. -/
@[simp] theorem liftedHalfTranslationMap_one_zero : liftedHalfTranslationMap 1 0 = id := by
  ext p <;> simp

/-- Composition law for lifted orientation-cover transitions, realizing a group homomorphism from
planar half-translations to sheetwise translations on `ℂ × ℤˣ`. -/
theorem liftedHalfTranslationMap_comp (ε₁ ε₂ : ℤˣ) (c₁ c₂ : ℂ) :
    liftedHalfTranslationMap ε₁ c₁ ∘ liftedHalfTranslationMap ε₂ c₂ =
      liftedHalfTranslationMap (ε₁ * ε₂) ((ε₁ : ℤ) • c₂ + c₁) := by
  ext p
  · simp only [Function.comp_apply, liftedHalfTranslationMap_apply, smul_add, add_assoc]
    congr 1
    congr 1
    · rw [← mul_smul]
      have hu : ε₁ * ε₂ * p.2 * ε₁ = ε₂ * p.2 := by
        rw [mul_assoc ε₁ ε₂ p.2, mul_comm (ε₁ * (ε₂ * p.2)) ε₁, ← mul_assoc, int_units_sq, one_mul]
      have hmul : (((ε₁ * ε₂ * p.2 : ℤˣ) : ℤ) * (ε₁ : ℤ)) = ((ε₂ * p.2 : ℤˣ) : ℤ) := by
        rw [← Units.val_mul, hu]
      rw [hmul]
    · rw [mul_assoc]
  · simp [mul_assoc]

/-- The orientation lift `liftedHalfTranslationMap ε c` covers `halfTranslationMap ε c` under
`coverCoordProj`: `π(ĥ_{ε, c}(w, δ)) = h_{ε, c}(π(w, δ))`. -/
theorem coverCoordProj_liftedHalfTranslationMap (ε : ℤˣ) (c : ℂ) (p : ℂ × ℤˣ) :
    coverCoordProj (liftedHalfTranslationMap ε c p) =
      halfTranslationMap ε c (coverCoordProj p) := by
  simp only [coverCoordProj_apply, liftedHalfTranslationMap_apply, halfTranslationMap_apply,
    smul_add, ← mul_smul]
  have hsq : ((ε * p.2 : ℤˣ) : ℤ) * ((ε * p.2 : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, int_units_sq, Units.val_one]
  rw [hsq, one_smul, Units.val_mul]

/-- Bundled orientation-cover transition equivalence `ℂ × ℤˣ ≃ ℂ × ℤˣ`. -/
def liftedHalfTranslationEquiv (ε : ℤˣ) (c : ℂ) : (ℂ × ℤˣ) ≃ (ℂ × ℤˣ) where
  toFun := liftedHalfTranslationMap ε c
  invFun := liftedHalfTranslationMap ε⁻¹ (-(((ε⁻¹ : ℤˣ) : ℤ) • c))
  left_inv p := by
    change (liftedHalfTranslationMap ε⁻¹ (-(((ε⁻¹ : ℤˣ) : ℤ) • c)) ∘
      liftedHalfTranslationMap ε c) p = p
    rw [liftedHalfTranslationMap_comp, inv_mul_cancel, add_neg_cancel,
      liftedHalfTranslationMap_one_zero, id_eq]
  right_inv p := by
    change (liftedHalfTranslationMap ε c ∘
      liftedHalfTranslationMap ε⁻¹ (-(((ε⁻¹ : ℤˣ) : ℤ) • c))) p = p
    rw [liftedHalfTranslationMap_comp, mul_inv_cancel, smul_neg, zsmul_inv_zsmul_units,
      neg_add_cancel, liftedHalfTranslationMap_one_zero, id_eq]

/-- Forward evaluation of `Dynamics.liftedHalfTranslationEquiv`. -/
@[simp, grind =] theorem liftedHalfTranslationEquiv_apply (ε : ℤˣ) (c : ℂ) (p : ℂ × ℤˣ) :
    liftedHalfTranslationEquiv ε c p = (p.1 + ((ε * p.2 : ℤˣ) : ℤ) • c, ε * p.2) := rfl

/-- Inverse evaluation of `Dynamics.liftedHalfTranslationEquiv`. -/
@[simp, grind =] theorem liftedHalfTranslationEquiv_symm_apply (ε : ℤˣ) (c : ℂ) (p : ℂ × ℤˣ) :
    (liftedHalfTranslationEquiv ε c).symm p =
      (p.1 + ((ε⁻¹ * p.2 : ℤˣ) : ℤ) • -(((ε⁻¹ : ℤˣ) : ℤ) • c), ε⁻¹ * p.2) := rfl

/-- Canonical orientation double-cover deck involution `τ(w, δ) = (-w, -δ)` on `ℂ × ℤˣ`. -/
def coverDeckInvolution : (ℂ × ℤˣ) ≃ (ℂ × ℤˣ) where
  toFun p := (-p.1, -p.2)
  invFun p := (-p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Pointwise evaluation of `Dynamics.coverDeckInvolution`. -/
@[simp, grind =] theorem coverDeckInvolution_apply (p : ℂ × ℤˣ) :
    coverDeckInvolution p = (-p.1, -p.2) := rfl

/-- `Dynamics.coverDeckInvolution` is self-inverse. -/
@[simp, grind =] theorem coverDeckInvolution_symm :
    coverDeckInvolution.symm = coverDeckInvolution := rfl

/-- Involutive property `coverDeckInvolution (coverDeckInvolution p) = p`. -/
theorem coverDeckInvolution_apply_apply (p : ℂ × ℤˣ) :
    coverDeckInvolution (coverDeckInvolution p) = p := coverDeckInvolution.left_inv p

/-- `coverDeckInvolution` preserves fibers of the covering projection `coverCoordProj`. -/
theorem coverCoordProj_coverDeckInvolution (p : ℂ × ℤˣ) :
    coverCoordProj (coverDeckInvolution p) = coverCoordProj p := by
  simp [coverCoordProj_apply, coverDeckInvolution_apply]

/-- Exact commutation `τ ∘ ĥ_{ε, c} = ĥ_{ε, c} ∘ τ` of lifted transitions with
`coverDeckInvolution` for every `(ε, c)`. -/
theorem liftedHalfTranslationMap_comm_coverDeckInvolution (ε : ℤˣ) (c : ℂ) :
    coverDeckInvolution ∘ liftedHalfTranslationMap ε c =
      liftedHalfTranslationMap ε c ∘ coverDeckInvolution := by
  ext p
  · simp [coverDeckInvolution_apply, liftedHalfTranslationMap_apply, mul_neg, neg_add_rev,
      add_comm]
  · simp [coverDeckInvolution_apply, liftedHalfTranslationMap_apply, mul_neg]

/-- Planar `ℝ`-linear post-composition automorphism `ℂ ≃ₗ[ℝ] ℂ` induced by `A : GL(2, ℝ)⁺`,
reusing the canonical `Dynamics.matTwoRealAct` action. -/
noncomputable def planarGLPosLinearEquiv (A : GL(2, ℝ)⁺) : ℂ ≃ₗ[ℝ] ℂ where
  toFun := matTwoRealAct A.1.1
  invFun := matTwoRealAct A⁻¹.1.1
  map_add' := map_add (matTwoRealAct A.1.1)
  map_smul' := map_smul (matTwoRealAct A.1.1)
  left_inv z := by
    rw [← matTwoRealAct_mul]
    have h : A⁻¹.1.1 * A.1.1 = 1 := congrArg (fun g : GL(2, ℝ)⁺ ↦ g.1.1) (inv_mul_cancel A)
    rw [h, matTwoRealAct_one]
  right_inv z := by
    rw [← matTwoRealAct_mul]
    have h : A.1.1 * A⁻¹.1.1 = 1 := congrArg (fun g : GL(2, ℝ)⁺ ↦ g.1.1) (mul_inv_cancel A)
    rw [h, matTwoRealAct_one]

/-- Pointwise evaluation of `Dynamics.planarGLPosLinearEquiv` via `Dynamics.matTwoRealAct`. -/
@[simp, grind =] theorem planarGLPosLinearEquiv_apply (A : GL(2, ℝ)⁺) (z : ℂ) :
    planarGLPosLinearEquiv A z = matTwoRealAct A.1.1 z := rfl

/-- The identity matrix in `GL(2, ℝ)⁺` acts as `LinearEquiv.refl ℝ ℂ`. -/
@[simp] theorem planarGLPosLinearEquiv_one : planarGLPosLinearEquiv 1 = LinearEquiv.refl ℝ ℂ := by
  ext z; exact matTwoRealAct_one z

/-- Multiplicativity of `planarGLPosLinearEquiv` under matrix multiplication in `GL(2, ℝ)⁺`. -/
theorem planarGLPosLinearEquiv_mul (A B : GL(2, ℝ)⁺) :
    planarGLPosLinearEquiv (A * B) =
      (planarGLPosLinearEquiv B).trans (planarGLPosLinearEquiv A) := by
  ext z; exact matTwoRealAct_mul A.1.1 B.1.1 z

/-- Inversion formula `(planarGLPosLinearEquiv A).symm = planarGLPosLinearEquiv A⁻¹`. -/
@[simp] theorem planarGLPosLinearEquiv_symm (A : GL(2, ℝ)⁺) :
    (planarGLPosLinearEquiv A).symm = planarGLPosLinearEquiv A⁻¹ := rfl

/-- Post-composition action `(A × id)(w, δ) = (A w, δ)` of `A : GL(2, ℝ)⁺` on `ℂ × ℤˣ`. -/
noncomputable def coverGLPosEquiv (A : GL(2, ℝ)⁺) : (ℂ × ℤˣ) ≃ (ℂ × ℤˣ) :=
  (planarGLPosLinearEquiv A).toEquiv.prodCongr (Equiv.refl ℤˣ)

/-- Definitional expansion of `Dynamics.coverGLPosEquiv`. -/
theorem coverGLPosEquiv_def (A : GL(2, ℝ)⁺) :
    coverGLPosEquiv A = (planarGLPosLinearEquiv A).toEquiv.prodCongr (Equiv.refl ℤˣ) := rfl

/-- Pointwise evaluation of `Dynamics.coverGLPosEquiv`. -/
@[simp, grind =] theorem coverGLPosEquiv_apply (A : GL(2, ℝ)⁺) (p : ℂ × ℤˣ) :
    coverGLPosEquiv A p = (planarGLPosLinearEquiv A p.1, p.2) := rfl

/-- Inversion formula `(coverGLPosEquiv A).symm = coverGLPosEquiv A⁻¹`. -/
@[simp, grind =] theorem coverGLPosEquiv_symm (A : GL(2, ℝ)⁺) :
    (coverGLPosEquiv A).symm = coverGLPosEquiv A⁻¹ := by ext p <;> simp [coverGLPosEquiv_def]

/-- `GL(2, ℝ)⁺` post-composition conjugates any half-translation chart transition `h_{ε, c}` into
`h_{ε, A c}`: `(A ∘ h_{ε, c} ∘ A⁻¹)(z) = h_{ε, A c}(z)`. -/
theorem planarGLPos_conj_halfTranslationMap (A : GL(2, ℝ)⁺) (ε : ℤˣ) (c : ℂ) :
    (planarGLPosLinearEquiv A) ∘ halfTranslationMap ε c ∘ (planarGLPosLinearEquiv A⁻¹) =
      halfTranslationMap ε (planarGLPosLinearEquiv A c) := by
  ext z; simp only [Function.comp_apply, halfTranslationMap_apply, map_add, map_zsmul]
  rw [← planarGLPosLinearEquiv_symm, LinearEquiv.apply_symm_apply]

/-- Bundled equivalence form of `GL(2, ℝ)⁺` conjugation on `halfTranslationEquiv`. -/
theorem planarGLPos_conj_halfTranslationEquiv (A : GL(2, ℝ)⁺) (ε : ℤˣ) (c : ℂ) :
    (planarGLPosLinearEquiv A⁻¹).toEquiv.trans
        ((halfTranslationEquiv ε c).trans (planarGLPosLinearEquiv A).toEquiv) =
      halfTranslationEquiv ε (planarGLPosLinearEquiv A c) := by
  ext z; simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, halfTranslationEquiv_apply]
  exact congrFun (planarGLPos_conj_halfTranslationMap A ε c) z

/-- `GL(2, ℝ)⁺` post-composition on `ℂ × ℤˣ` commutes with `coverDeckInvolution`. -/
theorem coverGLPosEquiv_comm_coverDeckInvolution (A : GL(2, ℝ)⁺) :
    coverGLPosEquiv A ∘ coverDeckInvolution = coverDeckInvolution ∘ coverGLPosEquiv A := by
  ext p <;> simp

/-- `GL(2, ℝ)⁺` post-composition intertwines canonical orientation lifts of half-translation
transitions: `(A × id) ∘ ĥ_{ε, c} ∘ (A⁻¹ × id) = ĥ_{ε, A c}`. -/
theorem coverGLPos_conj_liftedHalfTranslationMap (A : GL(2, ℝ)⁺) (ε : ℤˣ) (c : ℂ) :
    coverGLPosEquiv A ∘ liftedHalfTranslationMap ε c ∘ coverGLPosEquiv A⁻¹ =
      liftedHalfTranslationMap ε (planarGLPosLinearEquiv A c) := by
  ext p
  · simp only [Function.comp_apply, coverGLPosEquiv_apply, liftedHalfTranslationMap_apply, map_add,
      map_zsmul]
    rw [← planarGLPosLinearEquiv_symm, LinearEquiv.apply_symm_apply]
  · simp

/-- Bundled equivalence form of `GL(2, ℝ)⁺` conjugation on `liftedHalfTranslationEquiv`. -/
theorem coverGLPos_conj_liftedHalfTranslationEquiv (A : GL(2, ℝ)⁺) (ε : ℤˣ) (c : ℂ) :
    (coverGLPosEquiv A⁻¹).trans ((liftedHalfTranslationEquiv ε c).trans (coverGLPosEquiv A)) =
      liftedHalfTranslationEquiv ε (planarGLPosLinearEquiv A c) := by
  ext p
  · exact congrArg Prod.fst (congrFun (coverGLPos_conj_liftedHalfTranslationMap A ε c) p)
  · simp

/-- `prodMatTwoRealAct W B` commutes with `LinearMap.prodMap T T` for every `T : Module.End R W`.
-/
theorem prodMatTwoRealAct_comm_prodMap {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    (B : Matrix (Fin 2) (Fin 2) R) (T : Module.End R W) :
    (prodMatTwoRealAct W B).comp (T.prodMap T) = (T.prodMap T).comp (prodMatTwoRealAct W B) := by
  ext p <;> simp

/-- Every `2 × 2` matrix operator `prodMatTwoRealAct W B` preserves the anti-invariant period space
`W_- × W_- = ker (T + 1) × ker (T + 1)`. -/
theorem prodMatTwoRealAct_mem_antiInvariant_prod {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] (B : Matrix (Fin 2) (Fin 2) R) (T : Module.End R W) {p : W × W}
    (hp₁ : p.1 ∈ LinearMap.ker (T + 1)) (hp₂ : p.2 ∈ LinearMap.ker (T + 1)) :
    (prodMatTwoRealAct W B p).1 ∈ LinearMap.ker (T + 1) ∧
      (prodMatTwoRealAct W B p).2 ∈ LinearMap.ker (T + 1) :=
  ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hp₁) (Submodule.smul_mem _ _ hp₂),
    Submodule.add_mem _ (Submodule.smul_mem _ _ hp₁) (Submodule.smul_mem _ _ hp₂)⟩

end HalfTranslation

section Witnesses

/-- Pillowcase quadratic stratum profile `Q(-1, -1, -1, -1)` on `Fin 4` at genus `g = 0`. -/
def pillowcaseQuadOrder : Fin 4 → ℤ := fun _ ↦ -1

/-- Pointwise evaluation of `Dynamics.pillowcaseQuadOrder`. -/
@[simp, grind =] theorem pillowcaseQuadOrder_apply (i : Fin 4) : pillowcaseQuadOrder i = -1 := rfl

/-- The pillowcase profile `Q(-1, -1, -1, -1)` (`g = 0`, `S = Fin 4`) is admissible (`ĝ = 1`). -/
theorem isAdmissibleQuadStratum_pillowcaseQuadOrder :
    IsAdmissibleQuadStratum 0 pillowcaseQuadOrder := ⟨fun _ ↦ le_rfl, by simp, by simp⟩

/-- The orientation double cover of the pillowcase stratum `Q(-1, -1, -1, -1)` has genus `1`. -/
@[simp] theorem doubleCoverGenus_pillowcaseQuadOrder :
    doubleCoverGenus 0 pillowcaseQuadOrder = 1 := by
  have hrh := riemann_hurwitz_doubleCoverGenus_nat isAdmissibleQuadStratum_pillowcaseQuadOrder
  have hodd : oddSingularityCard pillowcaseQuadOrder = 4 := by decide
  omega

/-- Genus-`2` quadratic stratum profile `Q(1, 1, 2)` on `Fin 3`. -/
def genusTwoTripleQuadOrder : Fin 3 → ℤ | 0 => 1 | 1 => 1 | 2 => 2

/-- Definitional expansion of `Dynamics.genusTwoTripleQuadOrder`. -/
theorem genusTwoTripleQuadOrder_def (i : Fin 3) :
    genusTwoTripleQuadOrder i = match i with | 0 => 1 | 1 => 1 | 2 => 2 := rfl

/-- Zeroth singularity order of `Dynamics.genusTwoTripleQuadOrder` is `1`. -/
@[simp] theorem genusTwoTripleQuadOrder_zero : genusTwoTripleQuadOrder 0 = 1 := rfl

/-- First singularity order of `Dynamics.genusTwoTripleQuadOrder` is `1`. -/
@[simp] theorem genusTwoTripleQuadOrder_one : genusTwoTripleQuadOrder 1 = 1 := rfl

/-- Second singularity order of `Dynamics.genusTwoTripleQuadOrder` is `2`. -/
@[simp] theorem genusTwoTripleQuadOrder_two : genusTwoTripleQuadOrder 2 = 2 := rfl

/-- The profile `Q(1, 1, 2)` (`g = 2`, `S = Fin 3`) is admissible (`ĝ = 4`). -/
theorem isAdmissibleQuadStratum_genusTwoTripleQuadOrder :
    IsAdmissibleQuadStratum 2 genusTwoTripleQuadOrder := by
  refine ⟨by decide, ?_, by simp⟩
  rw [Fin.sum_univ_three]; rfl

/-- The orientation double cover of `Q(1, 1, 2)` at genus `2` has genus `4`. -/
@[simp] theorem doubleCoverGenus_genusTwoTripleQuadOrder :
    doubleCoverGenus 2 genusTwoTripleQuadOrder = 4 := by
  have hrh := riemann_hurwitz_doubleCoverGenus_nat isAdmissibleQuadStratum_genusTwoTripleQuadOrder
  have hodd : oddSingularityCard genusTwoTripleQuadOrder = 2 := by decide
  omega

/-- Non-admissible singularity order profile `μ = 0` on `Fin 4` at genus `g = 0`. -/
def nonAdmissibleQuadOrder : Fin 4 → ℤ := fun _ ↦ 0

/-- Pointwise evaluation of `Dynamics.nonAdmissibleQuadOrder`. -/
@[simp, grind =] theorem nonAdmissibleQuadOrder_apply (i : Fin 4) : nonAdmissibleQuadOrder i = 0 :=
  rfl

/-- Concrete negative witness on `Fin 4`: `nonAdmissibleQuadOrder` is not admissible. -/
theorem not_isAdmissibleQuadStratum_nonAdmissibleQuadOrder :
    ¬ IsAdmissibleQuadStratum 0 nonAdmissibleQuadOrder := by
  intro h; have hsum := h.2.1; simp at hsum

/-- Positive `[Nontrivial]` witness for `IsAdmissibleQuadStratum` on `Fin 4`. -/
theorem exists_isAdmissibleQuadStratum_fin_four : ∃ μ : Fin 4 → ℤ, IsAdmissibleQuadStratum 0 μ :=
  ⟨pillowcaseQuadOrder, isAdmissibleQuadStratum_pillowcaseQuadOrder⟩

/-- Negative `[Nontrivial]` witness for `IsAdmissibleQuadStratum` on `Fin 4`. -/
theorem exists_not_isAdmissibleQuadStratum_fin_four :
    ∃ μ : Fin 4 → ℤ, ¬ IsAdmissibleQuadStratum 0 μ :=
  ⟨nonAdmissibleQuadOrder, not_isAdmissibleQuadStratum_nonAdmissibleQuadOrder⟩

end Witnesses

end Dynamics

end
