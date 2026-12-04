module

public import PaperLib.ModelTheory.NIP.VCDimensionAlternation.SauerShelah

import PaperLib.ModelTheory.LinearOrder.DenseOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sauer–Shelah–Perles Shattering Density, Dual VC Bounds, and Alternation Rank

Extends `PaperLib.ModelTheory.NIP.VCDimensionAlternation.SauerShelah` with:
1. Combinatorial Sauer–Shelah–Perles polynomial shattering density bounds (`(n + 1) ^ d` and exact
   binomial sums for abstract finite set families and formula trace families) together with Shelah's
   exponential dual VC-dimension bound `formulaDualVCDim M φ < 2 ^ (formulaVCDim M φ + 1)`.
2. Quantitative primal-VC indiscernible alternation bounds, Boolean closure of alternation bounds,
   and an unrestricted-arity characterization `formulaIsNIP_iff_boundedIndiscernibleAlt` removing
   finiteness hypotheses on object variable index types.

## Main definitions

- `PaperLib.ModelTheory.NIPSimpleImaginaries.traceFamilyOnFinset`: restriction traces of a
  finite set family onto a base finset.

## Main results

- `PaperLib.ModelTheory.NIPSimpleImaginaries.sauerShelahPerles_shatterDensity_polyBound`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.dualVCDim_lt_two_pow_vcDim_add_one`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.vcDim_lt_two_pow_dualVCDim_add_one`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.not_hasAlternationAt_of_vcDim_le`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.formulaIsNIP_iff_boundedIndiscernibleAlt`

## References

- N. Sauer, *On the density of families of sets*, J. Combin. Theory Ser. A 13 (1972), 145–147.
- S. Shelah, *A combinatorial problem; stability and order for models and theories in infinitary
  languages*, Pacific J. Math. 41 (1972), 247–261.
- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic 44, Cambridge Univ. Press, 2015.
-/

public section

universe u v u₁ u₂ u₃ w

namespace PaperLib.ModelTheory.NIPSimpleImaginaries

open FirstOrder FirstOrder.Language ModelTheory.TypesNIPSimple

/-! ### 1. Sauer–Shelah–Perles Polynomial Density & Dual VC Exponential Bound -/

section SauerShelahDensity

private lemma iic_eq_range_succ (d : ℕ) : Finset.Iic d = Finset.range (d + 1) :=
  Finset.ext fun _ ↦ by simp only [Finset.mem_Iic, Finset.mem_range]; omega

/-- Elementary polynomial upper bound on partial binomial sums:
`∑ k ∈ Finset.Iic d, n.choose k ≤ (n + 1) ^ d` for all `n d : ℕ`. -/
theorem sum_choose_le_succ_pow (n d : ℕ) :
    ∑ k ∈ Finset.Iic d, n.choose k ≤ (n + 1) ^ d := by
  rw [iic_eq_range_succ]
  induction n generalizing d with
  | zero =>
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range d, (0 : ℕ).choose (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Nat.choose_zero_succ k
    rw [hrest]; simp
  | succ n ihn =>
    cases d with
    | zero => simp
    | succ d =>
      rw [Finset.sum_range_succ']
      have hpascal : ∀ k ∈ Finset.range (d + 1),
          (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := fun k _ ↦ by
        rw [Nat.choose_succ_succ, Nat.add_comm]
      rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib, Nat.choose_zero_right]
      have hsum1 : ∑ k ∈ Finset.range (d + 1), n.choose k ≤ (n + 1) ^ d := ihn d
      have hsum2 : ∑ k ∈ Finset.range (d + 1), n.choose (k + 1) + 1 =
          ∑ k ∈ Finset.range (d + 2), n.choose k := by
        symm; rw [Finset.sum_range_succ', Nat.choose_zero_right]
      have hsum2_le : ∑ k ∈ Finset.range (d + 1), n.choose (k + 1) + 1 ≤ (n + 1) ^ (d + 1) := by
        rw [hsum2]; exact ihn (d + 1)
      have hpow : (n + 1) ^ d + (n + 1) ^ (d + 1) ≤ (n + 1 + 1) ^ (d + 1) := by
        have hstep : (n + 1) ^ d + (n + 1) ^ (d + 1) = (n + 1) ^ d * (n + 2) := by ring
        rw [hstep, show n + 1 + 1 = n + 2 by ring, pow_succ]
        exact Nat.mul_le_mul_right (n + 2) (Nat.pow_le_pow_left (Nat.le_succ (n + 1)) d)
      omega

/-- Restriction trace family `{F ∩ A | F ∈ ℱ}` of a finite set family `ℱ` onto `A`. -/
@[expose] def traceFamilyOnFinset {γ : Type*} [DecidableEq γ]
    (ℱ : Finset (Finset γ)) (A : Finset γ) : Finset (Finset γ) :=
  ℱ.image (· ∩ A)

/-- Membership characterization for `traceFamilyOnFinset`. -/
theorem mem_traceFamilyOnFinset_iff {γ : Type*} [DecidableEq γ]
    {ℱ : Finset (Finset γ)} {A U : Finset γ} :
    U ∈ traceFamilyOnFinset ℱ A ↔ ∃ F ∈ ℱ, F ∩ A = U := by
  simp [traceFamilyOnFinset]

/-- Monotonicity of `traceFamilyOnFinset` in the set family `ℱ`. -/
theorem traceFamilyOnFinset_mono {γ : Type*} [DecidableEq γ]
    {ℱ₁ ℱ₂ : Finset (Finset γ)} (h : ℱ₁ ⊆ ℱ₂) (A : Finset γ) :
    traceFamilyOnFinset ℱ₁ A ⊆ traceFamilyOnFinset ℱ₂ A :=
  Finset.image_subset_image h

/-- Every trace in `traceFamilyOnFinset ℱ A` is a subset of `A`. -/
theorem subset_of_mem_traceFamilyOnFinset {γ : Type*} [DecidableEq γ]
    {ℱ : Finset (Finset γ)} {A U : Finset γ} (hU : U ∈ traceFamilyOnFinset ℱ A) :
    U ⊆ A := by
  rcases mem_traceFamilyOnFinset_iff.mp hU with ⟨_, _, rfl⟩
  exact Finset.inter_subset_right

/-- **Combinatorial Sauer–Shelah–Perles Lemma**: if `ℱ : Finset (Finset γ)` shatters no
`(d + 1)`-element subset of `A`, then `|(traceFamilyOnFinset ℱ A)| ≤ ∑ k ≤ d, A.card.choose k`. -/
theorem card_traceFamilyOnFinset_le_sum_choose {γ : Type*} [DecidableEq γ]
    (ℱ : Finset (Finset γ)) (A : Finset γ) (d : ℕ)
    (hno : ∀ S ⊆ A, S.card = d + 1 → ¬ (∀ U ⊆ S, ∃ F ∈ ℱ, F ∩ S = U)) :
    (traceFamilyOnFinset ℱ A).card ≤ ∑ k ∈ Finset.Iic d, A.card.choose k := by
  let toSub (U : Finset γ) : Finset ↥A := Finset.univ.filter fun x : ↥A ↦ x.1 ∈ U
  let 𝒜 : Finset (Finset ↥A) := (traceFamilyOnFinset ℱ A).image toSub
  have hinj : Set.InjOn toSub (traceFamilyOnFinset ℱ A : Set (Finset γ)) := by
    intro U₁ hU₁ U₂ hU₂ hEq
    ext x
    by_cases hx : x ∈ A
    · simpa [toSub] using Finset.ext_iff.mp hEq ⟨x, hx⟩
    · exact iff_of_false
        (fun h ↦ hx (subset_of_mem_traceFamilyOnFinset (Finset.mem_coe.mp hU₁) h))
        (fun h ↦ hx (subset_of_mem_traceFamilyOnFinset (Finset.mem_coe.mp hU₂) h))
  have h𝒜_vc : 𝒜.vcDim ≤ d := by
    by_contra hlt
    have hge : d + 1 ≤ 𝒜.shatterer.sup Finset.card := by
      change ¬ (𝒜.shatterer.sup Finset.card ≤ d) at hlt; omega
    obtain ⟨s, hs_mem, hs_card⟩ := (Finset.le_sup_iff (Nat.succ_pos d)).mp hge
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_card
    refine hno (s'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ (by simpa using hs'_card) ?_
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩
      exact y.2
    · intro U hU
      obtain ⟨v, hv𝒜, hsv⟩ := ((Finset.mem_shatterer.mp hs_mem).mono_right hs'_sub)
        (t := s'.filter fun x : ↥A ↦ x.1 ∈ U) (Finset.filter_subset _ _)
      rcases Finset.mem_image.mp hv𝒜 with ⟨W, hW_mem, rfl⟩
      rcases mem_traceFamilyOnFinset_iff.mp hW_mem with ⟨F, hF_mem, rfl⟩
      refine ⟨F, hF_mem, Finset.ext fun x ↦ ?_⟩
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases Finset.mem_inter.mp hx with ⟨hxF, hxS⟩
        rcases Finset.mem_map.mp hxS with ⟨y, hy_s', rfl⟩
        have hy_inter : y ∈ s' ∩ toSub (F ∩ A) := Finset.mem_inter.mpr ⟨hy_s',
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨hxF, y.2⟩⟩⟩
        rw [hsv] at hy_inter
        exact (Finset.mem_filter.mp hy_inter).2
      · have hxS := hU hx
        rcases Finset.mem_map.mp hxS with ⟨y, hy_s', rfl⟩
        have hy_filt : y ∈ s'.filter fun x : ↥A ↦ x.1 ∈ U := Finset.mem_filter.mpr ⟨hy_s', hx⟩
        rw [← hsv] at hy_filt
        have hy_FA : y.1 ∈ F ∩ A := (Finset.mem_filter.mp (Finset.mem_inter.mp hy_filt).2).2
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy_FA).1, hxS⟩
  rw [← Finset.card_image_of_injOn hinj, ← Fintype.card_coe A]
  exact (Finset.card_le_card_shatterer 𝒜).trans (Finset.card_shatterer_le_sum_vcDim.trans
    (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr h𝒜_vc)))

/-- **Sauer–Shelah–Perles Polynomial Shattering Density Bound**:
for both abstract finite set families of VC-dimension `≤ d` and first-order formulas with
`formulaVCDim M φ ≤ d`, the number of induced traces on any finite base `A` (respectively `X`)
is bounded by `∑ k ≤ d, |A|.choose k ≤ (|A| + 1) ^ d`. -/
theorem sauerShelahPerles_shatterDensity_polyBound {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {γ : Type*} [DecidableEq γ] :
    (∀ (ℱ : Finset (Finset γ)) (A : Finset γ) (d : ℕ),
      (∀ S ⊆ A, S.card = d + 1 → ¬ (∀ U ⊆ S, ∃ F ∈ ℱ, F ∩ S = U)) →
      (traceFamilyOnFinset ℱ A).card ≤ ∑ k ∈ Finset.Iic d, A.card.choose k ∧
        (traceFamilyOnFinset ℱ A).card ≤ (A.card + 1) ^ d) ∧
    (∀ (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (d : ℕ),
      formulaVCDim M φ ≤ (d : ℕ∞) → ∀ X : Finset (α → M),
        (formulaTraceFinset M φ X).card ≤ ∑ k ∈ Finset.Iic d, X.card.choose k ∧
        (formulaTraceFinset M φ X).card ≤ (X.card + 1) ^ d) := by
  refine ⟨fun ℱ A d hno ↦ ?_, fun M _ φ d hvc X ↦ ?_⟩
  · have hsum := card_traceFamilyOnFinset_le_sum_choose ℱ A d hno
    exact ⟨hsum, hsum.trans (sum_choose_le_succ_pow A.card d)⟩
  · have hsum := card_formulaTraceFinset_le_sum_choose hvc X
    exact ⟨hsum, hsum.trans (sum_choose_le_succ_pow X.card d)⟩

/-- If `φ.opp` shatters a parameter set of cardinality `2 ^ (d + 1)`, then `φ` shatters an
object set of cardinality `d + 1`. -/
theorem hasShatteredFinsetOfCard_of_opp_two_pow {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ}
    (h : HasShatteredFinsetOfCard M (φ.relabel Sum.swap) (2 ^ (d + 1))) :
    HasShatteredFinsetOfCard M φ (d + 1) := by
  classical
  obtain ⟨B, hBcard, hBshat⟩ := h
  change FormulaShatters M (φ.relabel Sum.swap) B at hBshat
  rw [formulaShatters_iff] at hBshat
  let eBit : (Fin (d + 1) → Bool) ≃ Fin (2 ^ (d + 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  let eB : Fin (2 ^ (d + 1)) ≃ ↥B := (B.equivFinOfCardEq hBcard).symm
  let bOf : (Fin (d + 1) → Bool) → β → M := fun ε ↦ (eB (eBit ε)).1
  have hb_mem (ε : Fin (d + 1) → Bool) : bOf ε ∈ B := (eB (eBit ε)).2
  have hb_inj : Function.Injective bOf := fun ε₁ ε₂ hEq ↦
    eBit.injective (eB.injective (Subtype.ext hEq))
  have hrow (i : Fin (d + 1)) :
      ∃ a : α → M, ∀ b ∈ B, φ.Realize (Sum.elim a b) ↔
        ∃ ε : Fin (d + 1) → Bool, bOf ε = b ∧ ε i = true := by
    let U : Finset (β → M) := B.filter fun b ↦ ∃ ε : Fin (d + 1) → Bool, bOf ε = b ∧ ε i = true
    obtain ⟨a, ha⟩ := hBshat U (Finset.filter_subset _ _)
    refine ⟨a, fun b hbB ↦ ?_⟩
    have h1 := ha b hbB
    rw [Formula.realize_relabel, show Sum.elim b a ∘ Sum.swap = Sum.elim a b from
      funext fun z ↦ by cases z <;> rfl] at h1
    simpa [U, hbB] using h1
  choose a ha using hrow
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    let ε : Fin (d + 1) → Bool := fun k ↦ decide (k = i)
    have htrue : φ.Realize (Sum.elim (a i) (bOf ε)) :=
      (ha i (bOf ε) (hb_mem ε)).mpr ⟨ε, rfl, by simp [ε]⟩
    have hfalse : ¬ φ.Realize (Sum.elim (a j) (bOf ε)) := by
      rw [ha j (bOf ε) (hb_mem ε)]
      rintro ⟨ε', hε', hj⟩
      have hεeq : ε' = ε := hb_inj hε'
      subst hεeq
      simp [ε, Ne.symm hne] at hj
    exact hfalse (hij ▸ htrue)
  refine ⟨Finset.univ.image a, by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin],
    formulaShatters_iff.mpr fun V _ ↦ ?_⟩
  let ε : Fin (d + 1) → Bool := fun i ↦ decide (a i ∈ V)
  refine ⟨bOf ε, fun x hx ↦ ?_⟩
  rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
  rw [ha i (bOf ε) (hb_mem ε)]
  refine ⟨fun ⟨ε', hε', hi⟩ ↦ ?_, fun hxV ↦ ⟨ε, rfl, by simp [ε, hxV]⟩⟩
  have hεeq : ε' = ε := hb_inj hε'
  subst hεeq
  simpa [ε] using hi

/-- **Dual VC-Dimension Exponential Bound** (Simon, *A Guide to NIP Theories*, Lemma 6.3):
if `formulaVCDim M φ ≤ d`, then `formulaDualVCDim M φ < 2 ^ (d + 1)`. -/
theorem dualVCDim_lt_two_pow_vcDim_add_one {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hvc : formulaVCDim M φ ≤ (d : ℕ∞)) :
    formulaDualVCDim M φ < ((2 ^ (d + 1) : ℕ) : ℕ∞) := by
  have hno : ¬ HasShatteredFinsetOfCard M φ (d + 1) := formulaVCDim_le_coe_iff.mp hvc
  have hpow_pos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hdual : formulaDualVCDim M φ ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
    rw [formulaDualVCDim_le_coe_iff, Nat.sub_add_cancel hpow_pos]
    exact fun hshat ↦ hno (hasShatteredFinsetOfCard_of_opp_two_pow hshat)
  exact hdual.trans_lt (ENat.natCast_lt_natCast.mpr (by omega))

/-- Dual version of `dualVCDim_lt_two_pow_vcDim_add_one`:
if `formulaDualVCDim M φ ≤ d`, then `formulaVCDim M φ < 2 ^ (d + 1)`. -/
theorem vcDim_lt_two_pow_dualVCDim_add_one {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hdvc : formulaDualVCDim M φ ≤ (d : ℕ∞)) :
    formulaVCDim M φ < ((2 ^ (d + 1) : ℕ) : ℕ∞) := by
  rw [← formulaDualVCDim_swap M φ]
  rw [formulaDualVCDim_def] at hdvc
  exact dualVCDim_lt_two_pow_vcDim_add_one hdvc

end SauerShelahDensity

/-! ### 2. Quantitative Indiscernible Alternation & Boolean Closure -/

section AlternationRank

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Negating a formula preserves `HasAlternationAt` at the same step count `k`. -/
theorem hasAlternationAt_not_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {I : Type u₃} [LinearOrder I] {b : I → β → M} {a : α → M} {k : ℕ} :
    HasAlternationAt M (∼φ) b a k ↔ HasAlternationAt M φ b a k := by
  simp only [hasAlternationAt_iff, Formula.realize_not]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun r ↦ by
    by_cases h1 : φ.Realize (Sum.elim a (b (f r.castSucc))) <;>
      by_cases h2 : φ.Realize (Sum.elim a (b (f r.succ))) <;> simp [h1, h2]

private lemma not_hasAlternationAt_congr_var {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {α' : Type*} (g : α' → α)
    {φ' : L.Formula (α' ⊕ β)}
    (hrel : ∀ (a : α → M) (b : β → M),
      φ.Realize (Sum.elim a b) ↔ φ'.Realize (Sum.elim (a ∘ g) b))
    {I : Type u₃} [LinearOrder I] {b : I → β → M} {a : α → M} {k : ℕ} :
    HasAlternationAt M φ b a k ↔ HasAlternationAt M φ' b (a ∘ g) k := by
  simp only [hasAlternationAt_iff]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun r ↦ by
    rw [hrel, hrel]

private lemma formula_restrict_left {γ : Type*} [DecidableEq γ] [DecidableEq β]
    (φ : L.Formula (γ ⊕ β)) :
    ∃ φ' : L.Formula ({x : γ // Sum.inl x ∈ φ.freeVarFinset} ⊕ β),
      ∀ {M : Type w} [L.Structure M] (a : γ → M) (b : β → M),
        φ.Realize (Sum.elim a b) ↔
          φ'.Realize (Sum.elim (fun x : {x : γ // Sum.inl x ∈ φ.freeVarFinset} ↦ a x.1) b) := by
  let A := {x : γ // Sum.inl x ∈ φ.freeVarFinset}
  let f : ↥φ.freeVarFinset → A ⊕ β := fun z ↦ match z with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
    | ⟨Sum.inr y, _⟩ => Sum.inr y
  refine ⟨φ.restrictFreeVar f, fun {M} _ a b ↦ ?_⟩
  exact (BoundedFormula.realize_restrictFreeVar (L := L) (M := M) (φ := φ) (f := f)
    (v := Sum.elim (fun x : A ↦ a x.1) b) (xs := default) (v' := Sum.elim a b)
    fun z ↦ by rcases z with ⟨x | y, hz⟩ <;> rfl).symm

/-- **Unrestricted-Arity Dual-VC Alternation Bound**: drops `[Finite α]` by restricting to the
finite set of free object variables occurring in `φ`. -/
theorem not_hasAlternationAt_of_dualVCDim_le_general {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hdvc : formulaDualVCDim M φ ≤ (d : ℕ∞))
    {I : Type u₃} [LinearOrder I] {b : I → β → M} (hb : IsOrderIndiscernible (L := L) M ∅ b)
    (a : α → M) : ¬ HasAlternationAt M φ b a (2 * d + 1) := by
  classical
  obtain ⟨φ', hφ'⟩ := formula_restrict_left φ
  let A := {x : α // Sum.inl x ∈ φ.freeVarFinset}
  have : Finite A := Finite.of_injective
    (fun x : A ↦ (⟨Sum.inl x.1, x.2⟩ : ↥φ.freeVarFinset))
    fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  have hdvc' : formulaDualVCDim M φ' ≤ (d : ℕ∞) := by
    rw [formulaDualVCDim_le_coe_iff] at hdvc ⊢
    rintro ⟨B, hBcard, hBshat⟩
    refine hdvc ⟨B, hBcard, formulaShatters_iff.mpr fun U hU ↦ ?_⟩
    obtain ⟨a', ha'⟩ := (formulaShatters_iff.mp hBshat) U hU
    let a0 : α → M := fun x ↦
      if hx : Sum.inl x ∈ φ.freeVarFinset then a' ⟨x, hx⟩ else a x
    refine ⟨a0, fun b hbB ↦ ?_⟩
    have hstep := ha' b hbB
    rw [Formula.realize_relabel] at hstep ⊢
    have hcomp : Sum.elim b a0 ∘ Sum.swap = Sum.elim a0 b := funext fun z ↦ by cases z <;> rfl
    have hcomp' : Sum.elim b a' ∘ Sum.swap = Sum.elim a' b := funext fun z ↦ by cases z <;> rfl
    rw [hcomp, hφ']
    have ha0_eq : (fun x : A ↦ a0 x.1) = a' := funext fun ⟨x, hx⟩ ↦ by simp [a0, hx]
    rw [ha0_eq, ← hcomp']
    exact hstep
  have hmain := not_hasAlternationAt_of_dualVCDim_le hdvc' hb (a ∘ fun x : A ↦ x.1)
  rwa [← not_hasAlternationAt_congr_var (fun x : A ↦ x.1) hφ'] at hmain

/-- **Primal-VC Quantitative Alternation Bound**: if `formulaVCDim M φ ≤ d`, then along every
`∅`-order-indiscernible sequence `b`, `φ(a; b_i)` cannot alternate `2 * (2 ^ (d + 1) - 1) + 1`
times. -/
theorem not_hasAlternationAt_of_vcDim_le {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hvc : formulaVCDim M φ ≤ (d : ℕ∞))
    {I : Type u₃} [LinearOrder I] {b : I → β → M} (hb : IsOrderIndiscernible (L := L) M ∅ b)
    (a : α → M) : ¬ HasAlternationAt M φ b a (2 * (2 ^ (d + 1) - 1) + 1) := by
  have hdvc_lt := dualVCDim_lt_two_pow_vcDim_add_one hvc
  have hdvc_le : formulaDualVCDim M φ ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hdvc_lt.ne_top
    rw [← hm] at hdvc_lt ⊢
    exact ENat.natCast_le_natCast.mpr (Nat.le_pred_of_lt (ENat.natCast_lt_natCast.mp hdvc_lt))
  exact not_hasAlternationAt_of_dualVCDim_le_general hdvc_le hb a

private lemma alternation_const_between {P : ℕ → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hno : ∀ t, k₁ ≤ t → t < k₂ → (P t ↔ P (t + 1))) : P k₁ ↔ P k₂ := by
  induction k₂ with
  | zero => rw [Nat.le_zero.mp hk]
  | succ k₂ ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) fun t ht1 ht2 ↦
        hno t ht1 (lt_trans ht2 (Nat.lt_succ_self k₂))).trans
        (hno k₂ (Nat.lt_succ_iff.mp hlt) (Nat.lt_succ_self k₂))

private lemma alternation_extract_subseq {I : Type u₃} [LinearOrder I]
    {P : I → Prop} [DecidablePred P] {M m : ℕ} (f : Fin (M + 1) → I) (hf : StrictMono f)
    (hno : ¬ ∃ h : Fin (m + 2) → I, StrictMono h ∧ ∀ r : Fin (m + 1),
      (P (h r.castSucc) ↔ ¬ P (h r.succ))) :
    (Finset.univ.filter fun r : Fin M ↦ ¬ (P (f r.castSucc) ↔ P (f r.succ))).card ≤ m := by
  by_contra hgt
  let S := Finset.univ.filter fun r : Fin M ↦ ¬ (P (f r.castSucc) ↔ P (f r.succ))
  have hm : m + 1 ≤ S.card := by change ¬ (S.card ≤ m) at hgt; omega
  let e : Fin S.card ↪o Fin M := S.orderEmbOfFin rfl
  let idx (k : Fin (m + 1)) : Fin M := e ⟨k.val, k.isLt.trans_le hm⟩
  let h : Fin (m + 2) → I := fun k ↦
    if hk : k.val < m + 1 then f (idx ⟨k.val, hk⟩).castSucc
    else f (idx ⟨m, Nat.lt_succ_self m⟩).succ
  have h_mono : StrictMono h := by
    intro i j hij
    by_cases hi : i.val < m + 1 <;> by_cases hj : j.val < m + 1
    · simp only [h, hi, hj, ↓reduceDIte]
      exact hf (Fin.castSucc_lt_castSucc_iff.mpr (e.strictMono (Fin.mk_lt_mk.mpr hij)))
    · simp only [h, hi, hj, ↓reduceDIte]
      exact hf (Fin.castSucc_lt_succ_iff.mpr (e.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hi))))
    · omega
    · omega
  refine hno ⟨h, h_mono, fun r ↦ ?_⟩
  have hr_mem : idx r ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have hr_flip : ¬ (P (f (idx r).castSucc) ↔ P (f (idx r).succ)) := (Finset.mem_filter.mp hr_mem).2
  have h_lhs : h r.castSucc = f (idx r).castSucc := by
    dsimp only [h]; split_ifs with hlt
    · rfl
    · have := r.isLt; simp only [Fin.val_castSucc] at hlt; omega
  rw [h_lhs]
  by_cases hr1 : r.val + 1 < m + 1
  · have h_rhs : h r.succ = f (idx ⟨r.val + 1, hr1⟩).castSucc := by
      dsimp only [h]; split_ifs with hlt
      · rfl
      · simp only [Fin.val_succ] at hlt; omega
    rw [h_rhs]
    have hlt_idx : (idx r).val + 1 ≤ (idx ⟨r.val + 1, hr1⟩).val :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val))
    let Q : ℕ → Prop := fun t ↦ P (f ⟨min t M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    have hq : Q ((idx r).val + 1) ↔ Q (idx ⟨r.val + 1, hr1⟩).val := by
      refine alternation_const_between hlt_idx fun t ht1 ht2 ↦ ?_
      have htM : t < M := lt_of_lt_of_le ht2 (Nat.le_of_lt (idx _).isLt)
      have ht_not : (⟨t, htM⟩ : Fin M) ∉ S := by
        intro htS
        obtain ⟨j, hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨⟨t, htM⟩, htS⟩
        have hj_eq : e j = ⟨t, htM⟩ := by simpa [e] using congrArg Subtype.val hj
        have h1 : j < ⟨r.val + 1, hr1.trans_le hm⟩ := by
          rw [← e.lt_iff_lt, hj_eq]; exact Fin.mk_lt_mk.mpr ht2
        have h2 : ⟨r.val, r.isLt.trans_le hm⟩ < j := by
          rw [← e.lt_iff_lt, hj_eq]; exact Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le ht1)
        rw [Fin.lt_def] at h1 h2; dsimp at h1 h2; omega
      have hstep : P (f (⟨t, htM⟩ : Fin M).castSucc) ↔ P (f (⟨t, htM⟩ : Fin M).succ) := by
        by_contra hcon; exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
      have hmin1 : min t M = t := Nat.min_eq_left htM.le
      have hmin2 : min (t + 1) M = t + 1 := Nat.min_eq_left htM
      simpa [Q, hmin1, hmin2] using hstep
    have hconst : P (f (idx r).succ) ↔ P (f (idx ⟨r.val + 1, hr1⟩).castSucc) := by
      have hmin1 : min ((idx r).val + 1) M = (idx r).val + 1 := Nat.min_eq_left (idx r).isLt
      have hmin2 : min (idx ⟨r.val + 1, hr1⟩).val M = (idx ⟨r.val + 1, hr1⟩).val :=
        Nat.min_eq_left (idx ⟨r.val + 1, hr1⟩).isLt.le
      have hsucc : (idx r).succ = ⟨(idx r).val + 1, Nat.succ_lt_succ (idx r).isLt⟩ := rfl
      have hcast : (idx ⟨r.val + 1, hr1⟩).castSucc =
          ⟨(idx ⟨r.val + 1, hr1⟩).val, (idx ⟨r.val + 1, hr1⟩).isLt.trans (Nat.lt_succ_self _)⟩ :=
        rfl
      simpa [Q, hmin1, hmin2, hsucc, hcast] using hq
    rw [← hconst]
    by_cases h1 : P (f (idx r).castSucc) <;> by_cases h2 : P (f (idx r).succ) <;> simp_all
  · have hrm : r.val = m := by omega
    have h_rhs : h r.succ = f (idx ⟨m, Nat.lt_succ_self m⟩).succ := by
      dsimp only [h]; split_ifs with hlt
      · simp at hlt; omega
      · rfl
    have hr_eq : idx r = idx ⟨m, Nat.lt_succ_self m⟩ := by congr 1; exact Fin.ext hrm
    rw [h_rhs, ← hr_eq]
    by_cases h1 : P (f (idx r).castSucc) <;> by_cases h2 : P (f (idx r).succ) <;> simp_all

/-- **Conjunction Bound on Indiscernible Alternation**: if `φ₁` has no `(N₁ + 1)`-alternation
and `φ₂` has no `(N₂ + 1)`-alternation along `b` at `a`, then `φ₁ ⊓ φ₂` has no
`(N₁ + N₂ + 1)`-alternation along `b` at `a`. -/
theorem not_hasAlternationAt_inf {M : Type w} [L.Structure M]
    {φ₁ φ₂ : L.Formula (α ⊕ β)} {I : Type u₃} [LinearOrder I] {b : I → β → M} {a : α → M}
    {N₁ N₂ : ℕ} (h₁ : ¬ HasAlternationAt M φ₁ b a (N₁ + 1))
    (h₂ : ¬ HasAlternationAt M φ₂ b a (N₂ + 1)) :
    ¬ HasAlternationAt M (φ₁ ⊓ φ₂) b a (N₁ + N₂ + 1) := by
  classical
  rw [hasAlternationAt_iff]
  rintro ⟨f, hf, halt⟩
  let P₁ : I → Prop := fun i ↦ φ₁.Realize (Sum.elim a (b i))
  let P₂ : I → Prop := fun i ↦ φ₂.Realize (Sum.elim a (b i))
  let S₁ := Finset.univ.filter fun r : Fin (N₁ + N₂ + 1) ↦
    ¬ (P₁ (f r.castSucc) ↔ P₁ (f r.succ))
  let S₂ := Finset.univ.filter fun r : Fin (N₁ + N₂ + 1) ↦
    ¬ (P₂ (f r.castSucc) ↔ P₂ (f r.succ))
  have huniv : Finset.univ ⊆ S₁ ∪ S₂ := by
    intro r _
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_not, S₁, S₂] at hnot
    have hr := halt r
    simp only [Formula.realize_inf] at hr
    change (P₁ (f r.castSucc) ∧ P₂ (f r.castSucc) ↔ ¬ (P₁ (f r.succ) ∧ P₂ (f r.succ))) at hr
    rw [hnot.1, hnot.2] at hr
    tauto
  have hcard1 : S₁.card ≤ N₁ := alternation_extract_subseq f hf fun h ↦
    h₁ (hasAlternationAt_iff.mpr h)
  have hcard2 : S₂.card ≤ N₂ := alternation_extract_subseq f hf fun h ↦
    h₂ (hasAlternationAt_iff.mpr h)
  have hle : N₁ + N₂ + 1 ≤ S₁.card + S₂.card :=
    (Finset.card_fin _).symm.trans_le
      ((Finset.card_le_card huniv).trans (Finset.card_union_le S₁ S₂))
  omega

/-- **Disjunction Bound on Indiscernible Alternation**. -/
theorem not_hasAlternationAt_sup {M : Type w} [L.Structure M]
    {φ₁ φ₂ : L.Formula (α ⊕ β)} {I : Type u₃} [LinearOrder I] {b : I → β → M} {a : α → M}
    {N₁ N₂ : ℕ} (h₁ : ¬ HasAlternationAt M φ₁ b a (N₁ + 1))
    (h₂ : ¬ HasAlternationAt M φ₂ b a (N₂ + 1)) :
    ¬ HasAlternationAt M (φ₁ ⊔ φ₂) b a (N₁ + N₂ + 1) := by
  have hinf := not_hasAlternationAt_inf (hasAlternationAt_not_iff.not.mpr h₁)
    (hasAlternationAt_not_iff.not.mpr h₂)
  rw [hasAlternationAt_iff]
  intro ⟨f, hf, halt⟩
  refine hinf (hasAlternationAt_iff.mpr ⟨f, hf, fun r ↦ ?_⟩)
  have hr := halt r
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not] at hr ⊢
  tauto

/-- **Unrestricted-Arity Indiscernible Alternation Characterization of NIP**: for arbitrary
object/parameter index types `α : Type u₁`, `β : Type u₂`, a formula `φ : L.Formula (α ⊕ β)`
is NIP in `T` iff its alternation count along `∅`-order-indiscernible sequences in models of `T`
is uniformly bounded. -/
theorem formulaIsNIP_iff_boundedIndiscernibleAlt (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    IsNIPFormula T φ ↔
      ∃ N : ℕ, ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
        {I : Type u₃} [LinearOrder I] (b : I → β → M),
        IsOrderIndiscernible (L := L) M ∅ b → ∀ a : α → M, ¬ HasAlternationAt M φ b a (N + 1) := by
  classical
  obtain ⟨φ', hφ'⟩ := formula_restrict_left φ
  let A := {x : α // Sum.inl x ∈ φ.freeVarFinset}
  have : Finite A := Finite.of_injective
    (fun x : A ↦ (⟨Sum.inl x.1, x.2⟩ : ↥φ.freeVarFinset))
    fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  have hnip_iff : IsNIPFormula T φ ↔ IsNIPFormula T φ' := by
    refine ⟨fun hnip hip' ↦ hnip fun d ↦ ?_, fun hnip' hip ↦ hnip' fun d ↦ ?_⟩
    · obtain ⟨M, hStr, hNe, hMod, S', hScard, hSshat⟩ := hip' d
      let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
      let lift (a' : A → M) : α → M := fun x ↦
        if hx : Sum.inl x ∈ φ.freeVarFinset then a' ⟨x, hx⟩ else Classical.arbitrary M
      have hlift_inj : Function.Injective lift := by
        intro a₁ a₂ heq; ext ⟨x, hx⟩; simpa [lift, hx] using congrFun heq x
      refine ⟨M, hStr, hNe, hMod, S'.image lift,
        by rw [Finset.card_image_of_injective _ hlift_inj, hScard],
        formulaShatters_iff.mpr fun U _ ↦ ?_⟩
      obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hSshat) (S'.filter fun a' ↦ lift a' ∈ U)
        (Finset.filter_subset _ _)
      refine ⟨b, fun a ha ↦ ?_⟩
      rcases Finset.mem_image.mp ha with ⟨a', ha'S, rfl⟩
      rw [hφ', show (fun x : A ↦ lift a' x.1) = a' from
        funext fun ⟨x, hx⟩ ↦ by simp [lift, hx], hb a' ha'S, Finset.mem_filter]
      exact ⟨And.right, fun h ↦ ⟨ha'S, h⟩⟩
    · obtain ⟨M, hStr, hNe, hMod, S, hScard, hSshat⟩ := hip d
      let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
      let proj (a : α → M) : A → M := fun x ↦ a x.1
      have hinj : Set.InjOn proj (S : Set (α → M)) := by
        intro a₁ ha₁ a₂ ha₂ heq
        by_contra hne
        obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hSshat) {a₁}
          (Finset.singleton_subset_iff.mpr ha₁)
        have h1 := (hb a₁ ha₁).mpr (Finset.mem_singleton_self a₁)
        have heq_real : φ.Realize (Sum.elim a₁ b) ↔ φ.Realize (Sum.elim a₂ b) := by
          rw [hφ', hφ']; exact iff_of_eq (congrArg (fun u ↦ φ'.Realize (Sum.elim u b)) heq)
        exact hne (Finset.mem_singleton.mp ((hb a₂ ha₂).mp (heq_real.mp h1))).symm
      refine ⟨M, hStr, hNe, hMod, S.image proj, by rw [Finset.card_image_of_injOn hinj, hScard],
        formulaShatters_iff.mpr fun U _ ↦ ?_⟩
      obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hSshat) (S.filter fun a ↦ proj a ∈ U)
        (Finset.filter_subset _ _)
      refine ⟨b, fun a' ha' ↦ ?_⟩
      rcases Finset.mem_image.mp ha' with ⟨a, haS, rfl⟩
      rw [← hφ', hb a haS, Finset.mem_filter]
      exact ⟨And.right, fun h ↦ ⟨haS, h⟩⟩
  refine ⟨fun hnip ↦ ?_, fun ⟨N, hN⟩ ↦ hnip_iff.mpr ?_⟩
  · obtain ⟨N, hN⟩ := indiscernibleAlternationBound_of_isNIP (hnip_iff.mp hnip)
    refine ⟨N, fun M _ _ _ I _ b hb a ↦ ?_⟩
    rw [not_hasAlternationAt_congr_var (fun x : A ↦ x.1) hφ']
    exact hN M b hb (a ∘ fun x : A ↦ x.1)
  · rw [isNIPFormula_iff_bounded_indiscernibleAlternation]
    refine ⟨N, fun M _ _ _ b hb a' ↦ ?_⟩
    let a : α → M := fun x ↦
      if hx : Sum.inl x ∈ φ.freeVarFinset then a' ⟨x, hx⟩ else Classical.arbitrary M
    have hb' : IsOrderIndiscernible (L := L) M ∅ (b ∘ ULift.down : ULift.{u₃} ℕ → β → M) :=
      fun n f g hf hg ψ ↦ hb n (ULift.down ∘ f) (ULift.down ∘ g)
        (fun _ _ h ↦ hf h) (fun _ _ h ↦ hg h) ψ
    have hno := hN M (b ∘ ULift.down) hb' a
    rw [not_hasAlternationAt_congr_var (fun x : A ↦ x.1) hφ'] at hno
    have ha_eq : (a ∘ fun x : A ↦ x.1) = a' := funext fun ⟨x, hx⟩ ↦ by simp [a, hx]
    rw [ha_eq] at hno
    rw [hasAlternationAt_iff]
    rintro ⟨f, hf, halt⟩
    refine hno (hasAlternationAt_iff.mpr ⟨ULift.up ∘ f,
      fun _ _ h ↦ ULift.down_lt.mp (hf h), fun r ↦ halt r⟩)

/- Non-vacuity and sharpness witnesses for `SauerShelahDensity`. -/

example : (traceFamilyOnFinset ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset ℕ)) {0, 1}).card ≤
    (Finset.Iic 2).sum (fun k ↦ ({0, 1} : Finset ℕ).card.choose k) :=
  card_traceFamilyOnFinset_le_sum_choose _ _ 2 (fun S hS hScard _ ↦ by
    have hle : S.card ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card hS
    have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
    omega)

example : let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    formulaDualVCDim (M := ℚ) (leFormula : Language.order.Formula (Unit ⊕ Unit)) <
      ((2 ^ (1 + 1) : ℕ) : ℕ∞) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have hvc : formulaVCDim (M := ℚ)
      (leFormula : Language.order.Formula (Unit ⊕ Unit)) ≤ (1 : ℕ∞) := by
    rw [← ENat.natCast_one, formulaVCDim_le_coe_iff]
    rintro ⟨S, hScard, hSshat⟩
    obtain ⟨a₀, a₁, hne, hEq⟩ := Finset.card_eq_two.mp hScard
    have hle : a₀ () ≤ a₁ () ∨ a₁ () ≤ a₀ () := le_total _ _
    rcases hle with h | h
    · obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hSshat) {a₁} (by simp [hEq])
      have ha₁ : a₁ () ≤ b () := by
        have hstep := (hb a₁ (by simp [hEq])).mpr (Finset.mem_singleton_self _)
        rw [leFormula_def] at hstep
        simpa [Formula.Realize, Term.realize_le, Term.realize_var] using hstep
      have ha₀ : ¬ (a₀ () ≤ b ()) := fun h' ↦
        hne (Finset.mem_singleton.mp ((hb a₀ (by simp [hEq])).mp (by
          rw [leFormula_def]
          simpa [Formula.Realize, Term.realize_le, Term.realize_var] using h')))
      exact ha₀ (h.trans ha₁)
    · obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hSshat) {a₀} (by simp [hEq])
      have ha₀ : a₀ () ≤ b () := by
        have hstep := (hb a₀ (by simp [hEq])).mpr (Finset.mem_singleton_self _)
        rw [leFormula_def] at hstep
        simpa [Formula.Realize, Term.realize_le, Term.realize_var] using hstep
      have ha₁ : ¬ (a₁ () ≤ b ()) := fun h' ↦
        hne (Finset.mem_singleton.mp ((hb a₁ (by simp [hEq])).mp (by
          rw [leFormula_def]
          simpa [Formula.Realize, Term.realize_le, Term.realize_var] using h'))).symm
      exact ha₁ (h.trans ha₀)
  exact dualVCDim_lt_two_pow_vcDim_add_one hvc

end AlternationRank

end PaperLib.ModelTheory.NIPSimpleImaginaries
