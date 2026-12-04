module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Int.Interval
import PaperLib.GroupTheory.BoundedCohomology.HammingQuasimorphism.Basic

/-!
# Almost Homomorphisms into Torsion-Free Abelian Groups and Cyclic Sharpness

This module develops the quantitative stability theory of almost homomorphisms from finite abelian
groups into torsion-free abelian groups: zero sets and (restricted) additive defect sets, the
clamped-tail staircase inequality over arbitrary linear orders and finite index sets, the quadratic
lower bound on additive defect sets avoiding a forbidden sum locus, and exact cyclic sharpness
witnesses (along with a `ZMod 2` torsion counterexample showing torsion-freeness is necessary).

## Main declarations

* `PaperLib.AddGroup.zeroSet`, `PaperLib.AddGroup.addDefectSet`,
  `PaperLib.AddGroup.addDefectSetAvoid`: the zero locus, additive defect set, and sum-avoiding
  restricted defect set of a map `f : A → H`, with `@[simp]` membership, negation invariance,
  functorial postcomposition, and monotonicity APIs.
* `PaperLib.Finset.half_max_mul_add_one_le_sum_clamped`,
  `PaperLib.AddCommGroup.clampedStaircase_fin_le`: the clamped-tail staircase inequality over
  finite subsets of a linear order and over `Fin k`.
* `PaperLib.AddCommGroup.ncard_addDefectSetAvoid_ge`,
  `PaperLib.AddCommGroup.ncard_addDefectSet_ge`: quadratic lower bounds on
  `|addDefectSetAvoid f S|` and `|addDefectSet f|` for maps from a finite abelian group `A` into a
  torsion-free abelian group `H`.
* `PaperLib.ZMod.centeredRep`, `PaperLib.ZMod.centeredRepEven`,
  `PaperLib.ZMod.ncard_addDefectSet_centeredRep`,
  `PaperLib.ZMod.ncard_addDefectSet_centeredRep_eq_bound`,
  `PaperLib.ZMod.ncard_addDefectSet_centeredRepEven`,
  `PaperLib.ZMod.ncard_addDefectSet_centeredRepEven_eq_ceil_bound`: odd and even cyclic sharpness
  witnesses matching the quadratic bound (up to integer ceiling in the even case).

## References

* D. Kazhdan and T. Ziegler, *Approximate cohomology*, Selecta Math. (2017),
  `doi:10.1007/s00029-017-0335-5`.
* W. T. Gowers and O. Hatami, *Inverse and stability theorems for approximate representations of
  finite groups*, Sb. Math. (2017), `doi:10.1070/sm8872`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer (1996),
  `doi:10.1007/978-1-4419-8594-1`.
* S. Lang, *Algebra*, Springer (2002), `doi:10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib

namespace AddGroup

section ZeroSet

variable {A H H' : Type*}

/-- The **zero set** `{b : A | f b = 0}` of a map `f : A → H`. -/
def zeroSet [Zero H] (f : A → H) : Set A :=
  {b | f b = 0}

/-- Definitional unfolding of `PaperLib.AddGroup.zeroSet`. -/
theorem zeroSet_def [Zero H] (f : A → H) : zeroSet f = {b | f b = 0} := by rfl

/-- Membership characterization for `PaperLib.AddGroup.zeroSet`. -/
@[simp, grind =]
theorem mem_zeroSet_iff [Zero H] {f : A → H} {b : A} : b ∈ zeroSet f ↔ f b = 0 := Iff.rfl

/-- Pointwise negation preserves the zero set of a map into an additive group. -/
@[simp]
theorem zeroSet_neg [AddGroup H] (f : A → H) : zeroSet (-f) = zeroSet f := by
  ext b
  simp

/-- Postcomposing with a map `φ` satisfying `φ h = 0 ↔ h = 0` preserves the zero set. -/
theorem zeroSet_comp_eq [Zero H] [Zero H'] {φ : H → H'} (hφ : ∀ h : H, φ h = 0 ↔ h = 0)
    (f : A → H) : zeroSet (φ ∘ f) = zeroSet f := by
  ext b
  simp [hφ]

end ZeroSet

section DefectSet

variable {A H H' : Type*}

/-- The **additive defect set** `{(b, c) : A × A | f (b + c) ≠ f b + f c}` of a map
`f : A → H`. -/
def addDefectSet [Add A] [Add H] (f : A → H) : Set (A × A) :=
  {p | f (p.1 + p.2) ≠ f p.1 + f p.2}

/-- Definitional unfolding of `PaperLib.AddGroup.addDefectSet`. -/
theorem addDefectSet_def [Add A] [Add H] (f : A → H) :
    addDefectSet f = {p | f (p.1 + p.2) ≠ f p.1 + f p.2} := by rfl

/-- Membership characterization for `PaperLib.AddGroup.addDefectSet`. -/
@[simp, grind =]
theorem mem_addDefectSet_iff [Add A] [Add H] {f : A → H} {p : A × A} :
    p ∈ addDefectSet f ↔ f (p.1 + p.2) ≠ f p.1 + f p.2 := Iff.rfl

/-- Pointwise negation preserves the additive defect set when `H` is an abelian group. -/
@[simp]
theorem addDefectSet_neg [Add A] [AddCommGroup H] (f : A → H) :
    addDefectSet (-f) = addDefectSet f := by
  ext p
  simp only [mem_addDefectSet_iff, Pi.neg_apply, ne_eq]
  rw [← neg_add, neg_inj]

/-- Postcomposing `f` with an additive homomorphism `φ : H →+ H'` can only shrink its additive
defect set. -/
theorem addDefectSet_comp_subset [Add A] [AddZeroClass H] [AddZeroClass H'] (φ : H →+ H')
    (f : A → H) : addDefectSet (φ ∘ f) ⊆ addDefectSet f := by
  intro p hp
  simp only [mem_addDefectSet_iff, Function.comp_apply, ne_eq] at hp ⊢
  intro h
  apply hp
  rw [h, map_add]

/-- The **restricted additive defect set** avoiding a forbidden sum set `S : Set A`:
`{(b, c) : A × A | f (b + c) ≠ f b + f c ∧ b + c ∉ S}`. -/
def addDefectSetAvoid [Add A] [Add H] (f : A → H) (S : Set A) : Set (A × A) :=
  {p | f (p.1 + p.2) ≠ f p.1 + f p.2 ∧ p.1 + p.2 ∉ S}

/-- Definitional unfolding of `PaperLib.AddGroup.addDefectSetAvoid`. -/
theorem addDefectSetAvoid_def [Add A] [Add H] (f : A → H) (S : Set A) :
    addDefectSetAvoid f S = {p | f (p.1 + p.2) ≠ f p.1 + f p.2 ∧ p.1 + p.2 ∉ S} := by rfl

/-- Membership characterization for `PaperLib.AddGroup.addDefectSetAvoid`. -/
@[simp, grind =]
theorem mem_addDefectSetAvoid_iff [Add A] [Add H] {f : A → H} {S : Set A} {p : A × A} :
    p ∈ addDefectSetAvoid f S ↔ f (p.1 + p.2) ≠ f p.1 + f p.2 ∧ p.1 + p.2 ∉ S := Iff.rfl

/-- Avoiding the empty set recovers the full additive defect set. -/
@[simp]
theorem addDefectSetAvoid_empty [Add A] [Add H] (f : A → H) :
    addDefectSetAvoid f ∅ = addDefectSet f := by
  ext p
  simp

/-- The restricted defect set is contained in the unrestricted additive defect set. -/
theorem addDefectSetAvoid_subset_addDefectSet [Add A] [Add H] (f : A → H) (S : Set A) :
    addDefectSetAvoid f S ⊆ addDefectSet f :=
  fun _ hp ↦ hp.1

/-- Pointwise negation preserves the restricted defect set when `H` is an abelian group. -/
@[simp]
theorem addDefectSetAvoid_neg [Add A] [AddCommGroup H] (f : A → H) (S : Set A) :
    addDefectSetAvoid (-f) S = addDefectSetAvoid f S := by
  ext p
  simp only [mem_addDefectSetAvoid_iff, Pi.neg_apply, ne_eq]
  rw [← neg_add, neg_inj]

/-- Postcomposing `f` with an additive homomorphism `φ : H →+ H'` shrinks its restricted defect
set. -/
theorem addDefectSetAvoid_comp_subset [Add A] [AddZeroClass H] [AddZeroClass H'] (φ : H →+ H')
    (f : A → H) (S : Set A) : addDefectSetAvoid (φ ∘ f) S ⊆ addDefectSetAvoid f S := by
  intro p hp
  refine ⟨addDefectSet_comp_subset φ f hp.1, hp.2⟩

/-- Enlarging the forbidden sum set `S₁ ⊆ S₂` shrinks the restricted defect set. -/
theorem addDefectSetAvoid_mono [Add A] [Add H] (f : A → H) {S₁ S₂ : Set A} (hS : S₁ ⊆ S₂) :
    addDefectSetAvoid f S₂ ⊆ addDefectSetAvoid f S₁ :=
  fun _ hp ↦ ⟨hp.1, fun h ↦ hp.2 (hS h)⟩

end DefectSet

end AddGroup

namespace Finset

/-- **Clamped-tail staircase inequality** over a finite subset `L` of a linear order: for any
multiplicity function `c : α → ℕ` and real shift `s ≥ 0`,
`(1 / 2) * max ((∑ x ∈ L, c x) - s) 0 * (max ((∑ x ∈ L, c x) - s) 0 + 1)` is bounded above by
`∑ x ∈ L, c x * max ((∑ y ∈ L with y ≤ x, c y) - s) 0`. -/
theorem half_max_mul_add_one_le_sum_clamped {α : Type*} [LinearOrder α]
    (L : Finset α) (c : α → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * max ((∑ x ∈ L, (c x : ℝ)) - s) 0 *
        (max ((∑ x ∈ L, (c x : ℝ)) - s) 0 + 1) ≤
      ∑ x ∈ L, (c x : ℝ) * max ((∑ y ∈ L with y ≤ x, (c y : ℝ)) - s) 0 := by
  classical
  suffices h : ∀ (n : ℕ) (L : Finset α), L.card = n →
      (1 / 2 : ℝ) * max ((∑ x ∈ L, (c x : ℝ)) - s) 0 *
          (max ((∑ x ∈ L, (c x : ℝ)) - s) 0 + 1) ≤
        ∑ x ∈ L, (c x : ℝ) * max ((∑ y ∈ L with y ≤ x, (c y : ℝ)) - s) 0 from
    h L.card L rfl
  intro n
  induction n with
  | zero =>
    intro L hcard
    rw [Finset.card_eq_zero.mp hcard]
    simp [hs]
  | succ k ih =>
    intro L hcard
    have hL : L.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ : α := L.max' hL
    have hx₀ : x₀ ∈ L := L.max'_mem hL
    let L' : Finset α := L.erase x₀
    have hcard' : L'.card = k := by
      rw [Finset.card_erase_of_mem hx₀, hcard]
      rfl
    have hsum_L : ∑ x ∈ L, (c x : ℝ) = (c x₀ : ℝ) + ∑ x ∈ L', (c x : ℝ) :=
      (Finset.add_sum_erase L (fun x ↦ (c x : ℝ)) hx₀).symm
    have hfilter_x₀ : L.filter (fun y ↦ y ≤ x₀) = L :=
      Finset.filter_true_of_mem fun y hy ↦ L.le_max' y hy
    have hfilter_L' : ∀ x ∈ L', L.filter (fun y ↦ y ≤ x) = L'.filter (fun y ↦ y ≤ x) := by
      intro x hx
      ext y
      simp only [Finset.mem_filter, L', Finset.mem_erase]
      constructor
      · rintro ⟨hy, hyx⟩
        refine ⟨⟨fun h ↦ ?_, hy⟩, hyx⟩
        subst h
        have hx' : x ∈ L := Finset.erase_subset _ _ hx
        exact (Finset.mem_erase.mp hx).1 (le_antisymm (L.le_max' x hx') hyx)
      · rintro ⟨⟨_, hy⟩, hyx⟩
        exact ⟨hy, hyx⟩
    have hsplit_rhs :
        ∑ x ∈ L, (c x : ℝ) * max ((∑ y ∈ L with y ≤ x, (c y : ℝ)) - s) 0 =
          (c x₀ : ℝ) * max ((c x₀ : ℝ) + (∑ x ∈ L', (c x : ℝ)) - s) 0 +
            ∑ x ∈ L', (c x : ℝ) * max ((∑ y ∈ L' with y ≤ x, (c y : ℝ)) - s) 0 := by
      rw [← Finset.add_sum_erase L _ hx₀, hfilter_x₀, hsum_L]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hfilter_L' x hx]
    rw [hsplit_rhs, hsum_L]
    let R₁ : ℝ := ∑ x ∈ L', (c x : ℝ)
    change (1 / 2 : ℝ) * max ((c x₀ : ℝ) + R₁ - s) 0 *
        (max ((c x₀ : ℝ) + R₁ - s) 0 + 1) ≤
      (c x₀ : ℝ) * max ((c x₀ : ℝ) + R₁ - s) 0 +
        ∑ x ∈ L', (c x : ℝ) * max ((∑ y ∈ L' with y ≤ x, (c y : ℝ)) - s) 0
    have hih := ih L' hcard'
    change (1 / 2 : ℝ) * max (R₁ - s) 0 * (max (R₁ - s) 0 + 1) ≤
      ∑ x ∈ L', (c x : ℝ) * max ((∑ y ∈ L' with y ≤ x, (c y : ℝ)) - s) 0 at hih
    have hsum_nonneg :
        0 ≤ ∑ x ∈ L', (c x : ℝ) * max ((∑ y ∈ L' with y ≤ x, (c y : ℝ)) - s) 0 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    by_cases hR₁ : R₁ ≤ s
    · by_cases htot : (c x₀ : ℝ) + R₁ ≤ s
      · rw [max_eq_right (sub_nonpos.mpr htot)]
        linarith
      · push Not at htot
        have hc₀_pos : (0 : ℝ) < c x₀ := by linarith
        have hc₀_nat : 1 ≤ c x₀ := by
          by_contra hle
          have h0 : c x₀ = 0 := by omega
          rw [h0, Nat.cast_zero] at hc₀_pos
          exact lt_irrefl 0 hc₀_pos
        have hc₀_ge_one : (1 : ℝ) ≤ c x₀ := by exact_mod_cast hc₀_nat
        rw [max_eq_left (sub_nonneg.mpr htot.le)]
        nlinarith
    · push Not at hR₁
      have htot : s ≤ (c x₀ : ℝ) + R₁ := by
        have : (0 : ℝ) ≤ c x₀ := Nat.cast_nonneg _
        linarith
      rw [max_eq_left (sub_nonneg.mpr hR₁.le)] at hih
      rw [max_eq_left (sub_nonneg.mpr htot)]
      have hsq : (c x₀ : ℝ) ≤ (c x₀ : ℝ) ^ 2 := by
        have hn : c x₀ ≤ c x₀ ^ 2 := by
          rw [sq]
          exact Nat.le_mul_self (c x₀)
        exact_mod_cast hn
      nlinarith

end Finset

namespace AddCommGroup

/-- **Clamped-tail staircase inequality** on `Fin k`: for any `n : Fin k → ℕ` and real shift
`s ≥ 0`, `(1 / 2) * max ((∑ i, n i) - s) 0 * (max ((∑ i, n i) - s) 0 + 1)` is at most
`∑ i : Fin k, n i * max ((∑ j : Fin k with i ≤ j, n j) - s) 0`. -/
theorem clampedStaircase_fin_le {k : ℕ} (n : Fin k → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * max ((∑ i : Fin k, (n i : ℝ)) - s) 0 *
        (max ((∑ i : Fin k, (n i : ℝ)) - s) 0 + 1) ≤
      ∑ i : Fin k, (n i : ℝ) * max ((∑ j ∈ Finset.univ with i ≤ j, (n j : ℝ)) - s) 0 := by
  have h := Finset.half_max_mul_add_one_le_sum_clamped (L := (Finset.univ : Finset (Fin k)ᵒᵈ))
    (c := fun x : (Fin k)ᵒᵈ ↦ n (OrderDual.ofDual x)) hs
  have hsum_tot :
      ∑ x ∈ (Finset.univ : Finset (Fin k)ᵒᵈ), (n (OrderDual.ofDual x) : ℝ) =
        ∑ i : Fin k, (n i : ℝ) :=
    Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl
  have hsum_rhs :
      ∑ x ∈ (Finset.univ : Finset (Fin k)ᵒᵈ),
          (n (OrderDual.ofDual x) : ℝ) *
            max ((∑ y ∈ (Finset.univ : Finset (Fin k)ᵒᵈ) with y ≤ x,
              (n (OrderDual.ofDual y) : ℝ)) - s) 0 =
        ∑ i : Fin k, (n i : ℝ) * max ((∑ j ∈ Finset.univ with i ≤ j, (n j : ℝ)) - s) 0 := by
    refine Fintype.sum_equiv OrderDual.ofDual _ _ fun x ↦ ?_
    have hinner :
        ∑ y ∈ (Finset.univ : Finset (Fin k)ᵒᵈ) with y ≤ x, (n (OrderDual.ofDual y) : ℝ) =
          ∑ j ∈ Finset.univ with OrderDual.ofDual x ≤ j, (n j : ℝ) := by
      refine Finset.sum_equiv OrderDual.ofDual ?_ fun _ _ ↦ rfl
      intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hinner]
  rw [hsum_tot, hsum_rhs] at h
  exact h

private lemma ncard_pos_inter_addDefectSetAvoid_ge {A : Type*} [AddCommGroup A] [Finite A]
    (g : A → ℚ) (S : Set A) {s : ℝ} (hs : 0 ≤ s) (hS : (S.ncard : ℝ) ≤ s) :
    (1 / 2 : ℝ) * max (({b : A | 0 < g b}.ncard : ℝ) - s) 0 *
        (max (({b : A | 0 < g b}.ncard : ℝ) - s) 0 + 1) ≤
      ((({b : A | 0 < g b} ×ˢ {b : A | 0 < g b}) ∩
        AddGroup.addDefectSetAvoid g S).ncard : ℝ) := by
  classical
  let B : Set A := {b | 0 < g b}
  let Bfin : Finset A := (Set.toFinite B).toFinset
  let Sfin : Finset A := (Set.toFinite S).toFinset
  let E : Set (A × A) := (B ×ˢ B) ∩ AddGroup.addDefectSetAvoid g S
  let Efin : Finset (A × A) := (Set.toFinite E).toFinset
  have hB_card : B.ncard = Bfin.card := Set.ncard_eq_toFinset_card B (Set.toFinite B)
  have hS_card : S.ncard = Sfin.card := Set.ncard_eq_toFinset_card S (Set.toFinite S)
  have hE_card : E.ncard = Efin.card := Set.ncard_eq_toFinset_card E (Set.toFinite E)
  let L : Finset ℚ := Bfin.image g
  let c : ℚ → ℕ := fun μ ↦ (Bfin.filter (fun b ↦ g b = μ)).card
  have hsum_c : ∑ μ ∈ L, (c μ : ℝ) = (Bfin.card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := g) (s := Bfin) (t := L) fun b hb ↦ Finset.mem_image_of_mem g hb).symm
  let U : A → Finset A := fun x ↦ Bfin.filter (fun b ↦ (b, x) ∈ AddGroup.addDefectSetAvoid g S)
  have hE_eq_filter :
      Efin = (Bfin ×ˢ Bfin).filter (fun p ↦ p ∈ AddGroup.addDefectSetAvoid g S) := by
    ext ⟨b, x⟩
    simp [Efin, Bfin, E]
  have hE_sum_nat : Efin.card = ∑ x ∈ Bfin, (U x).card := by
    rw [hE_eq_filter, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter]
  have hE_sum : (Efin.card : ℝ) = ∑ x ∈ Bfin, ((U x).card : ℝ) := by
    exact_mod_cast hE_sum_nat
  have hE_fiber :
      (Efin.card : ℝ) = ∑ μ ∈ L, ∑ x ∈ Bfin with g x = μ, ((U x).card : ℝ) := by
    rw [hE_sum]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun b hb ↦ Finset.mem_image_of_mem g hb) (fun x ↦ ((U x).card : ℝ))).symm
  have hfiber_lb : ∀ μ ∈ L, ∀ x ∈ Bfin, g x = μ →
      max ((∑ ν ∈ L with ν ≤ μ, (c ν : ℝ)) - s) 0 ≤ ((U x).card : ℝ) := by
    intro μ _hμ x hx hgx
    refine max_le ?_ (Nat.cast_nonneg _)
    let Rle : Finset A := Bfin.filter (fun b ↦ g b ≤ μ)
    let Rgt : Finset A := Bfin.filter (fun b ↦ μ < g b)
    have hRle_sum : ∑ ν ∈ L with ν ≤ μ, c ν = Rle.card := by
      have hmaps : ∀ b ∈ Rle, g b ∈ L.filter (· ≤ μ) := by
        intro b hb
        simp only [Rle, Finset.mem_filter] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hb.1, hb.2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      dsimp only [c]
      congr 1
      ext b
      simp only [Rle, Finset.mem_filter] at hν ⊢
      exact ⟨fun h ↦ ⟨⟨h.1, h.2 ▸ hν.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    have hB_split : Rle.card + Rgt.card = Bfin.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Bfin) (p := fun b ↦ g b ≤ μ)
      simpa [Rle, Rgt, not_le] using h
    have hsub_sdiff : (Bfin \ U x).image (· + x) ⊆ Sfin ∪ Rgt := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hbB : b ∈ Bfin := (Finset.mem_sdiff.mp hb).1
      have hbu : b ∉ U x := (Finset.mem_sdiff.mp hb).2
      have hnot : ¬ (g (b + x) ≠ g b + g x ∧ b + x ∉ S) := by
        intro hmem
        exact hbu (Finset.mem_filter.mpr ⟨hbB, hmem⟩)
      by_cases hbS : b + x ∈ S
      · exact Finset.mem_union_left Rgt (by simpa [Sfin] using hbS)
      · have heq : g (b + x) = g b + g x := by
          by_contra hne
          exact hnot ⟨hne, hbS⟩
        have hgb : 0 < g b := by simpa [Bfin, B] using hbB
        have hgt : μ < g (b + x) := by linarith
        have hpos : 0 < g (b + x) := by
          have hgμ : 0 < μ := by
            rw [← hgx]
            simpa [Bfin, B] using hx
          linarith
        exact Finset.mem_union_right Sfin
          (Finset.mem_filter.mpr ⟨by simpa [Bfin, B] using hpos, hgt⟩)
    have hsdiff_card : (Bfin \ U x).card ≤ Sfin.card + Rgt.card := by
      calc (Bfin \ U x).card
          = ((Bfin \ U x).image (· + x)).card :=
            (Finset.card_image_of_injective _ (add_left_injective x)).symm
        _ ≤ (Sfin ∪ Rgt).card := Finset.card_le_card hsub_sdiff
        _ ≤ Sfin.card + Rgt.card := Finset.card_union_le _ _
    have hU_sub : U x ⊆ Bfin := Finset.filter_subset _ _
    have hU_split : (Bfin \ U x).card + (U x).card = Bfin.card :=
      Finset.card_sdiff_add_card_eq_card hU_sub
    have hRle_nat : Rle.card ≤ Sfin.card + (U x).card := by omega
    have hRle_real : (Rle.card : ℝ) ≤ (Sfin.card : ℝ) + ((U x).card : ℝ) := by
      exact_mod_cast hRle_nat
    have hRle_cast : ∑ ν ∈ L with ν ≤ μ, (c ν : ℝ) = (Rle.card : ℝ) := by
      exact_mod_cast hRle_sum
    rw [hRle_cast]
    linarith [hS_card ▸ hS]
  have hrhs_lb :
      ∑ μ ∈ L, (c μ : ℝ) * max ((∑ ν ∈ L with ν ≤ μ, (c ν : ℝ)) - s) 0 ≤ (Efin.card : ℝ) := by
    rw [hE_fiber]
    refine Finset.sum_le_sum fun μ hμ ↦ ?_
    have hconst :
        (c μ : ℝ) * max ((∑ ν ∈ L with ν ≤ μ, (c ν : ℝ)) - s) 0 =
          ∑ _x ∈ Bfin with g _x = μ, max ((∑ ν ∈ L with ν ≤ μ, (c ν : ℝ)) - s) 0 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun x hx ↦
      hfiber_lb μ hμ x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hstair := Finset.half_max_mul_add_one_le_sum_clamped L c hs
  rw [hsum_c] at hstair
  rw [hB_card, hE_card]
  exact hstair.trans hrhs_lb

/-- **Almost-homomorphism defect lower bound (sum-avoiding form)**: for any finite abelian group
`A`, torsion-free abelian group `H`, fractions `q ∈ [0, 1]` and `p ∈ [0, (1 - q)/2]`, subset
`S : Set A` with `S.ncard ≤ p * Nat.card A`, and map `f : A → H` with
`(PaperLib.AddGroup.zeroSet f).ncard ≤ q * Nat.card A`, the restricted additive defect set satisfies
`(Nat.card A * (1 - q - 2 * p) / 2) * (Nat.card A * (1 - q - 2 * p) / 2 + 1) ≤
  (PaperLib.AddGroup.addDefectSetAvoid f S).ncard`. -/
theorem ncard_addDefectSetAvoid_ge {A H : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup H] [IsAddTorsionFree H] {q p : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) ((1 - q) / 2))
    {S : Set A} (hS : (S.ncard : ℝ) ≤ p * Nat.card A)
    {f : A → H} (hf : ((AddGroup.zeroSet f).ncard : ℝ) ≤ q * Nat.card A) :
    ((Nat.card A : ℝ) * (1 - q - 2 * p) / 2) *
        ((Nat.card A : ℝ) * (1 - q - 2 * p) / 2 + 1) ≤
      ((AddGroup.addDefectSetAvoid f S).ncard : ℝ) := by
  rcases eq_or_lt_of_le hq.2 with rfl | -
  · have hp0 : p = 0 := le_antisymm (by linarith [hp.2]) hp.1
    rw [hp0]
    norm_num
  let T : Set H := (f '' Set.univ) \ {0}
  have hT_fin : T.Finite := (Set.finite_univ.image f).sdiff
  have hT_ne : ∀ h ∈ T, h ≠ 0 := fun _ hh ↦ by simpa [T] using hh.2
  obtain ⟨φ, hφ⟩ := AddCommGroup.exists_addMonoidHom_rat_ne_zero_set hT_fin hT_ne
  let g : A → ℚ := φ ∘ f
  have hzero_eq : AddGroup.zeroSet g = AddGroup.zeroSet f := by
    ext b
    simp only [AddGroup.mem_zeroSet_iff, g, Function.comp_apply]
    constructor
    · intro hgb
      by_contra hfb
      exact hφ (f b) ⟨⟨b, Set.mem_univ b, rfl⟩, hfb⟩ hgb
    · intro hfb
      rw [hfb, map_zero]
  have hP_sub : AddGroup.addDefectSetAvoid g S ⊆ AddGroup.addDefectSetAvoid f S :=
    AddGroup.addDefectSetAvoid_comp_subset φ f S
  have hP_le : ((AddGroup.addDefectSetAvoid g S).ncard : ℝ) ≤
      ((AddGroup.addDefectSetAvoid f S).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hP_sub (Set.toFinite _)
  let Bp : Set A := {b | 0 < g b}
  let Bn : Set A := {b | 0 < (-g) b}
  let Ep : Set (A × A) := (Bp ×ˢ Bp) ∩ AddGroup.addDefectSetAvoid g S
  let En : Set (A × A) := (Bn ×ˢ Bn) ∩ AddGroup.addDefectSetAvoid (-g) S
  have hdisj_E : Disjoint Ep En := by
    rw [Set.disjoint_left]
    intro p hpE hnE
    have h1 : 0 < g p.1 := hpE.1.1
    have h2 : 0 < (-g) p.1 := hnE.1.1
    simp only [Pi.neg_apply, Left.neg_pos_iff] at h2
    linarith
  have hE_union_sub : Ep ∪ En ⊆ AddGroup.addDefectSetAvoid g S := by
    refine Set.union_subset Set.inter_subset_right ?_
    rw [← AddGroup.addDefectSetAvoid_neg g S]
    exact Set.inter_subset_right
  have hE_ncard : Ep.ncard + En.ncard ≤ (AddGroup.addDefectSetAvoid g S).ncard := by
    rw [← Set.ncard_union_eq hdisj_E (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hE_union_sub (Set.toFinite _)
  have hdisj_B : Disjoint Bp Bn := by
    rw [Set.disjoint_left]
    intro b hb1 hb2
    simp only [Bn, Pi.neg_apply, Left.neg_pos_iff, Set.mem_ofPred_eq] at hb2
    have : 0 < g b := hb1
    linarith
  have hdisj_BZ : Disjoint (Bp ∪ Bn) (AddGroup.zeroSet g) := by
    rw [Set.disjoint_left]
    intro b hb hbz
    rw [AddGroup.mem_zeroSet_iff] at hbz
    rcases hb with hb | hb
    · have : 0 < g b := hb; linarith
    · simp only [Bn, Pi.neg_apply, Left.neg_pos_iff, Set.mem_ofPred_eq] at hb; linarith
  have hB_union : Bp ∪ Bn ∪ AddGroup.zeroSet g = Set.univ := by
    ext b
    simp only [Set.mem_union, Set.mem_ofPred_eq, AddGroup.mem_zeroSet_iff, Set.mem_univ, iff_true,
      Bp, Bn, Pi.neg_apply, Left.neg_pos_iff]
    rcases lt_trichotomy (g b) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  have hcard_split : Bp.ncard + Bn.ncard + (AddGroup.zeroSet g).ncard = Nat.card A := by
    rw [← Set.ncard_univ, ← hB_union,
      Set.ncard_union_eq hdisj_BZ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_B (Set.toFinite _) (Set.toFinite _)]
  have hs_nonneg : 0 ≤ p * Nat.card A := mul_nonneg hp.1 (Nat.cast_nonneg _)
  have hEp := ncard_pos_inter_addDefectSetAvoid_ge g S hs_nonneg hS
  have hEn := ncard_pos_inter_addDefectSetAvoid_ge (-g) S hs_nonneg hS
  have hE_real : ((Ep.ncard : ℝ) + (En.ncard : ℝ)) ≤
      ((AddGroup.addDefectSetAvoid g S).ncard : ℝ) := by
    exact_mod_cast hE_ncard
  have hcard_real : (Bp.ncard : ℝ) + (Bn.ncard : ℝ) + ((AddGroup.zeroSet f).ncard : ℝ) =
      (Nat.card A : ℝ) := by
    rw [← hzero_eq]
    exact_mod_cast hcard_split
  let m : ℝ := max ((Bp.ncard : ℝ) - p * Nat.card A) 0
  let m' : ℝ := max ((Bn.ncard : ℝ) - p * Nat.card A) 0
  let t : ℝ := (Nat.card A : ℝ) * (1 - q - 2 * p) / 2
  have ht_nonneg : 0 ≤ t := by
    have h1 : 0 ≤ 1 - q - 2 * p := by linarith [hp.2]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (by norm_num)
  have hmm' : 2 * t ≤ m + m' := by
    have hm : (Bp.ncard : ℝ) - p * Nat.card A ≤ m := le_max_left _ _
    have hm' : (Bn.ncard : ℝ) - p * Nat.card A ≤ m' := le_max_left _ _
    have ht_eq : 2 * t = (Nat.card A : ℝ) * (1 - q - 2 * p) := by
      dsimp [t]
      ring
    rw [ht_eq]
    linarith
  have hcs : ((m + m') / 2) * ((m + m') / 2 + 1) ≤
      (1 / 2 : ℝ) * m * (m + 1) + (1 / 2 : ℝ) * m' * (m' + 1) := by
    nlinarith [sq_nonneg (m - m')]
  have hmono : t * (t + 1) ≤ ((m + m') / 2) * ((m + m') / 2 + 1) := by
    nlinarith
  have hsum_E : (1 / 2 : ℝ) * m * (m + 1) + (1 / 2 : ℝ) * m' * (m' + 1) ≤
      (Ep.ncard : ℝ) + (En.ncard : ℝ) := add_le_add hEp hEn
  exact hmono.trans (hcs.trans (hsum_E.trans (hE_real.trans hP_le)))

/-- **Almost-homomorphism defect lower bound**: for any finite abelian group `A`, torsion-free
abelian group `H`, `q ∈ [0, 1]`, and map `f : A → H` with
`(PaperLib.AddGroup.zeroSet f).ncard ≤ q * Nat.card A`, the additive defect set satisfies
`(Nat.card A * (1 - q) / 2) * (Nat.card A * (1 - q) / 2 + 1) ≤
  (PaperLib.AddGroup.addDefectSet f).ncard`. -/
theorem ncard_addDefectSet_ge {A H : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup H] [IsAddTorsionFree H] {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {f : A → H} (hf : ((AddGroup.zeroSet f).ncard : ℝ) ≤ q * Nat.card A) :
    ((Nat.card A : ℝ) * (1 - q) / 2) * ((Nat.card A : ℝ) * (1 - q) / 2 + 1) ≤
      ((AddGroup.addDefectSet f).ncard : ℝ) := by
  have hp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((1 - q) / 2) := ⟨le_rfl, by linarith [hq.2]⟩
  have hS : ((∅ : Set A).ncard : ℝ) ≤ (0 : ℝ) * Nat.card A := by simp
  simpa using ncard_addDefectSetAvoid_ge hq hp hS hf

end AddCommGroup

namespace ZMod

/-- Centered residue representative `ZMod (2 * k + 1) → ℤ` taking values in `{-k, ..., k}`. -/
def centeredRep (k : ℕ) (x : ZMod (2 * k + 1)) : ℤ :=
  if ZMod.val x ≤ k then (ZMod.val x : ℤ) else (ZMod.val x : ℤ) - (2 * k + 1 : ℕ)

/-- Definitional unfolding of `PaperLib.ZMod.centeredRep`. -/
theorem centeredRep_def (k : ℕ) (x : ZMod (2 * k + 1)) :
    centeredRep k x =
      if ZMod.val x ≤ k then (ZMod.val x : ℤ) else (ZMod.val x : ℤ) - (2 * k + 1 : ℕ) := by rfl

/-- Centered residue representative `ZMod (2 * k) → ℤ`, taking values in `{-k, ..., k - 1}` when
`k ≠ 0`. -/
def centeredRepEven (k : ℕ) (x : ZMod (2 * k)) : ℤ :=
  if ZMod.val x < k then (ZMod.val x : ℤ) else (ZMod.val x : ℤ) - (2 * k : ℕ)

/-- Definitional unfolding of `PaperLib.ZMod.centeredRepEven`. -/
theorem centeredRepEven_def (k : ℕ) (x : ZMod (2 * k)) :
    centeredRepEven k x =
      if ZMod.val x < k then (ZMod.val x : ℤ) else (ZMod.val x : ℤ) - (2 * k : ℕ) := by rfl

private lemma sum_Icc_toNat_eq {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∑ u ∈ Finset.Icc a b, u.toNat = ∑ m ∈ Finset.range (b.toNat + 1), m := by
  have hfilter :
      ∑ u ∈ Finset.Icc a b, u.toNat = ∑ u ∈ (Finset.Icc a b).filter (0 ≤ ·), u.toNat := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu
    · rfl
    · exact Int.toNat_of_nonpos (le_of_not_ge hu)
  have hIcc : (Finset.Icc a b).filter (0 ≤ ·) = Finset.Icc 0 b := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, hub⟩, hu0⟩ ↦ ⟨hu0, hub⟩, fun ⟨hu0, hub⟩ ↦ ⟨⟨ha.trans hu0, hub⟩, hu0⟩⟩
  have himg : Finset.Icc (0 : ℤ) b = (Finset.range (b.toNat + 1)).image ((↑) : ℕ → ℤ) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hu0, hub⟩
      refine ⟨u.toNat, ?_, Int.toNat_of_nonneg hu0⟩
      omega
    · rintro ⟨m, hm, rfl⟩
      exact ⟨Int.natCast_nonneg m, by omega⟩
  rw [hfilter, hIcc, himg, Finset.sum_image (fun x _ y _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact Int.toNat_natCast m

private lemma ncard_addDefectSet_of_centered {N : ℕ} {a b : ℤ}
    (ha0 : a ≤ 0) (h0b : 0 ≤ b) (f : ZMod N → ℤ)
    (hcoe : ∀ x : ZMod N, (f x : ZMod N) = x)
    (hmem : ∀ x : ZMod N, f x ∈ Set.Icc a b)
    (hinv : ∀ u ∈ Set.Icc a b, f (u : ZMod N) = u) :
    (AddGroup.addDefectSet f).ncard =
      (∑ m ∈ Finset.range (b.toNat + 1), m) + (∑ m ∈ Finset.range ((-a).toNat + 1), m) := by
  classical
  let I : Finset ℤ := Finset.Icc a b
  have hinj : Function.Injective (fun p : ZMod N × ZMod N ↦ (f p.1, f p.2)) := by
    intro p q hpq
    dsimp only at hpq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
    dsimp only at h1 h2
    ext
    · rw [← hcoe p.1, ← hcoe q.1, h1]
    · rw [← hcoe p.2, ← hcoe q.2, h2]
  have hdefect_iff : ∀ p : ZMod N × ZMod N,
      p ∈ AddGroup.addDefectSet f ↔ ¬ (f p.1 + f p.2 ∈ Set.Icc a b) := by
    intro p
    rw [AddGroup.mem_addDefectSet_iff, ne_eq, not_iff_not]
    constructor
    · intro h
      rw [← h]
      exact hmem (p.1 + p.2)
    · intro h
      have hsum : p.1 + p.2 = ((f p.1 + f p.2 : ℤ) : ZMod N) := by
        rw [Int.cast_add, hcoe, hcoe]
      rw [hsum]
      exact hinv _ h
  let Phi : Finset (ℤ × ℤ) := (I ×ˢ I).filter (fun p ↦ b < p.1 + p.2)
  let Plo : Finset (ℤ × ℤ) := (I ×ˢ I).filter (fun p ↦ p.1 + p.2 < a)
  have himg : (fun p : ZMod N × ZMod N ↦ (f p.1, f p.2)) '' AddGroup.addDefectSet f =
      ((Phi ∪ Plo : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Phi, Plo, I, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
      have hnot := (hdefect_iff (x, y)).mp hxy
      have hx_mem := Set.mem_Icc.mp (hmem x)
      have hy_mem := Set.mem_Icc.mp (hmem y)
      rw [Set.mem_Icc] at hnot
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inr ⟨⟨hx_mem, hy_mem⟩, Int.lt_of_not_ge hlt⟩
      · exact Or.inl ⟨⟨hx_mem, hy_mem⟩, Int.lt_of_not_ge hgt⟩
    · rintro (⟨⟨hu, hv⟩, huv⟩ | ⟨⟨hu, hv⟩, huv⟩)
      · refine ⟨((u : ZMod N), (v : ZMod N)), ?_, Prod.ext (hinv u hu) (hinv v hv)⟩
        rw [hdefect_iff, hinv u hu, hinv v hv]
        exact fun hmem_uv ↦ by rw [Set.mem_Icc] at hmem_uv; omega
      · refine ⟨((u : ZMod N), (v : ZMod N)), ?_, Prod.ext (hinv u hu) (hinv v hv)⟩
        rw [hdefect_iff, hinv u hu, hinv v hv]
        exact fun hmem_uv ↦ by rw [Set.mem_Icc] at hmem_uv; omega
  have hncard_eq : (AddGroup.addDefectSet f).ncard = Phi.card + Plo.card := by
    rw [← Set.ncard_image_of_injective (AddGroup.addDefectSet f) hinj, himg,
      Set.ncard_coe_finset, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hPhi_card : Phi.card = ∑ m ∈ Finset.range (b.toNat + 1), m := by
    dsimp only [Phi]
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ u ∈ I, (∑ v ∈ I, if b < u + v then 1 else 0) = u.toNat := by
      intro u hu
      have huI : a ≤ u ∧ u ≤ b := Finset.mem_Icc.mp hu
      rw [← Finset.card_filter]
      by_cases hu0 : u ≤ 0
      · have hempty : I.filter (fun v ↦ b < u + v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv
          have hvI := Finset.mem_Icc.mp hv
          omega
        rw [hempty, Finset.card_empty, Int.toNat_of_nonpos hu0]
      · have hIcc_eq : I.filter (fun v ↦ b < u + v) = Finset.Icc (b + 1 - u) b := by
          ext v
          simp only [Finset.mem_filter, I, Finset.mem_Icc]
          omega
        rw [hIcc_eq, Int.card_Icc]
        congr 1
        omega
    rw [Finset.sum_congr rfl hrow, sum_Icc_toNat_eq ha0 h0b]
  have hPlo_card : Plo.card = ∑ m ∈ Finset.range ((-a).toNat + 1), m := by
    dsimp only [Plo]
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ u ∈ I, (∑ v ∈ I, if u + v < a then 1 else 0) = (-u).toNat := by
      intro u hu
      have huI := Finset.mem_Icc.mp hu
      rw [← Finset.card_filter]
      by_cases hu0 : 0 ≤ u
      · have hempty : I.filter (fun v ↦ u + v < a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv
          have hvI := Finset.mem_Icc.mp hv
          omega
        rw [hempty, Finset.card_empty, Int.toNat_of_nonpos (neg_nonpos.mpr hu0)]
      · have hIcc_eq : I.filter (fun v ↦ u + v < a) = Finset.Icc a (a - 1 - u) := by
          ext v
          simp only [Finset.mem_filter, I, Finset.mem_Icc]
          omega
        rw [hIcc_eq, Int.card_Icc]
        congr 1
        omega
    rw [Finset.sum_congr rfl hrow]
    have hneg_sum : ∑ u ∈ I, (-u).toNat = ∑ w ∈ Finset.Icc (-b) (-a), w.toNat := by
      refine Finset.sum_equiv (Equiv.neg ℤ) ?_ fun _ _ ↦ rfl
      intro u
      simp only [I, Finset.mem_Icc, Equiv.neg_apply]
      omega
    rw [hneg_sum, sum_Icc_toNat_eq (neg_nonpos.mpr h0b) (neg_nonneg.mpr ha0)]
  rw [hncard_eq, hPhi_card, hPlo_card]

private lemma coe_centeredRep (k : ℕ) (x : ZMod (2 * k + 1)) :
    (centeredRep k x : ZMod (2 * k + 1)) = x := by
  rw [centeredRep_def]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

private lemma centeredRep_mem_Icc (k : ℕ) (x : ZMod (2 * k + 1)) :
    centeredRep k x ∈ Set.Icc (-(k : ℤ)) k := by
  have hx : ZMod.val x < 2 * k + 1 := ZMod.val_lt x
  rw [centeredRep_def, Set.mem_Icc]
  split_ifs with h <;> omega

private lemma centeredRep_intCast {k : ℕ} {u : ℤ} (hu : u ∈ Set.Icc (-(k : ℤ)) k) :
    centeredRep k (u : ZMod (2 * k + 1)) = u := by
  rw [Set.mem_Icc] at hu
  rw [centeredRep_def]
  by_cases hu0 : 0 ≤ u
  · have hcast : (u : ZMod (2 * k + 1)) = (u.toNat : ZMod (2 * k + 1)) := by
      rw [← Int.cast_natCast (R := ZMod (2 * k + 1)), Int.toNat_of_nonneg hu0]
    have hval : ZMod.val (u : ZMod (2 * k + 1)) = u.toNat := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    split_ifs <;> omega
  · let m : ℕ := (u + (2 * k + 1 : ℕ)).toNat
    have hm_cast : (m : ℤ) = u + (2 * k + 1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have hcast : (u : ZMod (2 * k + 1)) = (m : ZMod (2 * k + 1)) := by
      have hu_eq : u = (m : ℤ) - (2 * k + 1 : ℕ) := by omega
      rw [hu_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    have hval : ZMod.val (u : ZMod (2 * k + 1)) = m := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    split_ifs <;> omega

/-- The zero set of `PaperLib.ZMod.centeredRep k` is the singleton `{0}`. -/
theorem zeroSet_centeredRep (k : ℕ) : AddGroup.zeroSet (centeredRep k) = {0} := by
  ext x
  rw [AddGroup.mem_zeroSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rw [← coe_centeredRep k x, hx, Int.cast_zero]
  · rintro rfl
    simpa using centeredRep_intCast (k := k) (u := 0) ⟨by omega, by omega⟩

/-- The zero set of `PaperLib.ZMod.centeredRep k` has cardinality `1`. -/
theorem ncard_zeroSet_centeredRep (k : ℕ) : (AddGroup.zeroSet (centeredRep k)).ncard = 1 := by
  rw [zeroSet_centeredRep, Set.ncard_singleton]

/-- Exact additive defect count for the odd centered representative:
`(PaperLib.AddGroup.addDefectSet (centeredRep k)).ncard = k * (k + 1)` (in `ℝ`). -/
theorem ncard_addDefectSet_centeredRep (k : ℕ) :
    ((AddGroup.addDefectSet (centeredRep k)).ncard : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
  have hcard : (AddGroup.addDefectSet (centeredRep k)).ncard = k * (k + 1) := by
    have h := ncard_addDefectSet_of_centered (N := 2 * k + 1) (a := -(k : ℤ)) (b := k)
      (by omega) (by omega) (centeredRep k) (coe_centeredRep k) (centeredRep_mem_Icc k)
      (fun u hu ↦ centeredRep_intCast hu)
    have htoNat1 : (k : ℤ).toNat = k := Int.toNat_natCast k
    have htoNat2 : (-(-(k : ℤ))).toNat = k := by simp
    rw [h, htoNat1, htoNat2, ← two_mul, mul_comm 2, Finset.sum_range_id_mul_two (k + 1),
      Nat.add_sub_cancel, Nat.mul_comm]
  rw [hcard]
  push_cast
  ring

/-- Sharpness of `PaperLib.AddCommGroup.ncard_addDefectSet_ge` on `ZMod (2 * k + 1)` via
`PaperLib.ZMod.centeredRep k` at `q = 1 / (2 * k + 1)`. -/
theorem ncard_addDefectSet_centeredRep_eq_bound (k : ℕ) :
    let q : ℝ := 1 / ((2 * k + 1 : ℕ) : ℝ)
    q ∈ Set.Icc (0 : ℝ) 1 ∧
      ((AddGroup.zeroSet (centeredRep k)).ncard : ℝ) ≤ q * Nat.card (ZMod (2 * k + 1)) ∧
      ((AddGroup.addDefectSet (centeredRep k)).ncard : ℝ) =
        ((Nat.card (ZMod (2 * k + 1)) : ℝ) * (1 - q) / 2) *
          ((Nat.card (ZMod (2 * k + 1)) : ℝ) * (1 - q) / 2 + 1) := by
  dsimp only
  have hpos : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
  refine ⟨⟨by positivity, div_le_one_of_le₀ (by norm_cast; omega) hpos.le⟩, ?_, ?_⟩
  · rw [ncard_zeroSet_centeredRep, Nat.card_zmod, Nat.cast_one, one_div_mul_cancel hne]
  · rw [ncard_addDefectSet_centeredRep, Nat.card_zmod]
    field_simp [hne]
    push_cast
    ring

private lemma coe_centeredRepEven {k : ℕ} [NeZero k] (x : ZMod (2 * k)) :
    (centeredRepEven k x : ZMod (2 * k)) = x := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [centeredRepEven_def]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

private lemma centeredRepEven_mem_Icc {k : ℕ} [NeZero k] (x : ZMod (2 * k)) :
    centeredRepEven k x ∈ Set.Icc (-(k : ℤ)) ((k : ℤ) - 1) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have : NeZero (2 * k) := ⟨by omega⟩
  have hx : ZMod.val x < 2 * k := ZMod.val_lt x
  rw [centeredRepEven_def, Set.mem_Icc]
  split_ifs with h <;> omega

private lemma centeredRepEven_intCast {k : ℕ} [NeZero k] {u : ℤ}
    (hu : u ∈ Set.Icc (-(k : ℤ)) ((k : ℤ) - 1)) :
    centeredRepEven k (u : ZMod (2 * k)) = u := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [Set.mem_Icc] at hu
  rw [centeredRepEven_def]
  by_cases hu0 : 0 ≤ u
  · have hcast : (u : ZMod (2 * k)) = (u.toNat : ZMod (2 * k)) := by
      rw [← Int.cast_natCast (R := ZMod (2 * k)), Int.toNat_of_nonneg hu0]
    have hval : ZMod.val (u : ZMod (2 * k)) = u.toNat := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    split_ifs <;> omega
  · let m : ℕ := (u + (2 * k : ℕ)).toNat
    have hm_cast : (m : ℤ) = u + (2 * k : ℕ) := Int.toNat_of_nonneg (by omega)
    have hcast : (u : ZMod (2 * k)) = (m : ZMod (2 * k)) := by
      have hu_eq : u = (m : ℤ) - (2 * k : ℕ) := by omega
      rw [hu_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    have hval : ZMod.val (u : ZMod (2 * k)) = m := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    split_ifs <;> omega

/-- For `k ≠ 0` (`[NeZero k]`), the zero set of `PaperLib.ZMod.centeredRepEven k` is `{0}`. -/
theorem zeroSet_centeredRepEven {k : ℕ} [NeZero k] :
    AddGroup.zeroSet (centeredRepEven k) = {0} := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  ext x
  rw [AddGroup.mem_zeroSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rw [← coe_centeredRepEven x, hx, Int.cast_zero]
  · rintro rfl
    simpa using centeredRepEven_intCast (k := k) (u := 0) ⟨by omega, by omega⟩

/-- For `k ≠ 0` (`[NeZero k]`), the zero set of `PaperLib.ZMod.centeredRepEven k` has cardinality
`1`. -/
theorem ncard_zeroSet_centeredRepEven {k : ℕ} [NeZero k] :
    (AddGroup.zeroSet (centeredRepEven k)).ncard = 1 := by
  rw [zeroSet_centeredRepEven, Set.ncard_singleton]

/-- Exact additive defect count for the even centered representative when `k ≠ 0` (`[NeZero k]`):
`(PaperLib.AddGroup.addDefectSet (centeredRepEven k)).ncard = k ^ 2`. -/
theorem ncard_addDefectSet_centeredRepEven {k : ℕ} [NeZero k] :
    (AddGroup.addDefectSet (centeredRepEven k)).ncard = k ^ 2 := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have h := ncard_addDefectSet_of_centered (N := 2 * k) (a := -(k : ℤ)) (b := (k : ℤ) - 1)
    (by omega) (by omega) (centeredRepEven k) coe_centeredRepEven
    centeredRepEven_mem_Icc (fun u hu ↦ centeredRepEven_intCast hu)
  have htoNat1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have htoNat2 : (-(-(k : ℤ))).toNat = k := by simp
  rw [h, htoNat1, htoNat2, Nat.sub_add_cancel hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have hsum1 := Finset.sum_range_id_mul_two (m + 1)
  have hsum2 := Finset.sum_range_id_mul_two (m + 2)
  have hsub1 : m + 1 - 1 = m := by omega
  have hsub2 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1] at hsum1
  rw [hsub2] at hsum2
  nlinarith

/-- Sharpness up to ceiling of `PaperLib.AddCommGroup.ncard_addDefectSet_ge` on `ZMod (2 * k)`
(`k ≠ 0`, `[NeZero k]`) via `PaperLib.ZMod.centeredRepEven k` at `q = 1 / (2 * k)`. -/
theorem ncard_addDefectSet_centeredRepEven_eq_ceil_bound {k : ℕ} [NeZero k] :
    let q : ℝ := 1 / ((2 * k : ℕ) : ℝ)
    q ∈ Set.Icc (0 : ℝ) 1 ∧
      ((AddGroup.zeroSet (centeredRepEven k)).ncard : ℝ) ≤ q * Nat.card (ZMod (2 * k)) ∧
      (AddGroup.addDefectSet (centeredRepEven k)).ncard = Nat.ceil ((k : ℝ) ^ 2 - 1 / 4) ∧
      (AddGroup.addDefectSet (centeredRepEven k)).ncard =
        Nat.ceil (((Nat.card (ZMod (2 * k)) : ℝ) * (1 - q) / 2) *
          ((Nat.card (ZMod (2 * k)) : ℝ) * (1 - q) / 2 + 1)) := by
  dsimp only
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk_pos : (0 : ℝ) < (2 * k : ℕ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  have hne : ((2 * k : ℕ) : ℝ) ≠ 0 := hk_pos.ne'
  have hq_mem : 1 / ((2 * k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by norm_cast; omega) hk_pos.le⟩
  have hzero : ((AddGroup.zeroSet (centeredRepEven k)).ncard : ℝ) ≤
      (1 / ((2 * k : ℕ) : ℝ)) * Nat.card (ZMod (2 * k)) := by
    rw [ncard_zeroSet_centeredRepEven, Nat.card_zmod, Nat.cast_one, one_div_mul_cancel hne]
  have hceil : k ^ 2 = Nat.ceil ((k : ℝ) ^ 2 - 1 / 4) := by
    have hsq_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne k)
    refine ((Nat.ceil_eq_iff hsq_ne).mpr ⟨?_, ?_⟩).symm
    · have hsub : ((k ^ 2 - 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 - 1 := by
        have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
      linarith
    · push_cast
      linarith
  have hbound_eq :
      ((Nat.card (ZMod (2 * k)) : ℝ) * (1 - 1 / ((2 * k : ℕ) : ℝ)) / 2) *
          ((Nat.card (ZMod (2 * k)) : ℝ) * (1 - 1 / ((2 * k : ℕ) : ℝ)) / 2 + 1) =
        (k : ℝ) ^ 2 - 1 / 4 := by
    rw [Nat.card_zmod]
    field_simp [hne]
    push_cast
    ring
  refine ⟨hq_mem, hzero, ?_, ?_⟩
  · rw [ncard_addDefectSet_centeredRepEven, hceil]
  · rw [ncard_addDefectSet_centeredRepEven, hbound_eq, hceil]

/- Torsion sharpness counterexample: `ZMod 2` fails to be torsion-free, and `id : ZMod 2 → ZMod 2`
satisfies `(PaperLib.AddGroup.zeroSet id).ncard = 1 ≤ (1 / 2) * Nat.card (ZMod 2)` while
`PaperLib.AddGroup.addDefectSet id = ∅`, strictly violating the lower bounds of
`PaperLib.AddCommGroup.ncard_addDefectSet_ge` (at `q = 1 / 2`) and
`PaperLib.AddCommGroup.ncard_addDefectSetAvoid_ge` (for all `p ∈ [0, 1 / 4)` and `S = ∅`). -/
example :
    ¬ IsAddTorsionFree (ZMod 2) ∧
      (AddGroup.zeroSet (id : ZMod 2 → ZMod 2)).ncard = 1 ∧
      ((AddGroup.zeroSet (id : ZMod 2 → ZMod 2)).ncard : ℝ) ≤
        (1 / 2 : ℝ) * Nat.card (ZMod 2) ∧
      AddGroup.addDefectSet (id : ZMod 2 → ZMod 2) = ∅ ∧
      ((AddGroup.addDefectSet (id : ZMod 2 → ZMod 2)).ncard : ℝ) <
        ((Nat.card (ZMod 2) : ℝ) * (1 - (1 / 2 : ℝ)) / 2) *
          ((Nat.card (ZMod 2) : ℝ) * (1 - (1 / 2 : ℝ)) / 2 + 1) ∧
      ∀ p ∈ Set.Ico (0 : ℝ) (1 / 4),
        ((∅ : Set (ZMod 2)).ncard : ℝ) ≤ p * Nat.card (ZMod 2) ∧
        ((AddGroup.addDefectSetAvoid (id : ZMod 2 → ZMod 2) ∅).ncard : ℝ) <
          ((Nat.card (ZMod 2) : ℝ) * (1 - (1 / 2 : ℝ) - 2 * p) / 2) *
            ((Nat.card (ZMod 2) : ℝ) * (1 - (1 / 2 : ℝ) - 2 * p) / 2 + 1) := by
  have hnot_tf : ¬ IsAddTorsionFree (ZMod 2) := by
    intro htf
    have h20 : (2 : ℕ) = 0 := IsAddTorsionFree.nsmul_left_injective
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (by decide : (2 : ℕ) • (1 : ZMod 2) = (0 : ℕ) • 1)
    exact absurd h20 (by norm_num)
  have hzero_set : AddGroup.zeroSet (id : ZMod 2 → ZMod 2) = {0} := by
    ext x
    simp
  have hzero_ncard : (AddGroup.zeroSet (id : ZMod 2 → ZMod 2)).ncard = 1 := by
    rw [hzero_set, Set.ncard_singleton]
  have hdefect_empty : AddGroup.addDefectSet (id : ZMod 2 → ZMod 2) = ∅ := by
    ext p
    simp
  refine ⟨hnot_tf, hzero_ncard, ?_, hdefect_empty, ?_, ?_⟩
  · rw [hzero_ncard, Nat.card_zmod]
    norm_num
  · rw [hdefect_empty, Set.ncard_empty, Nat.card_zmod]
    norm_num
  · intro p hp
    rw [Set.mem_Ico] at hp
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_empty, Nat.cast_zero, Nat.card_zmod]
      exact mul_nonneg hp.1 (by norm_num)
    · rw [AddGroup.addDefectSetAvoid_empty, hdefect_empty, Set.ncard_empty, Nat.card_zmod]
      norm_num
      nlinarith [hp.1, hp.2]

end ZMod

end PaperLib
