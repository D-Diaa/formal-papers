module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Additive Character Bounds over Multiplicative Subgroups

This module formalizes finite subsets of a monoid induced by subgroups of its unit group,
multiplicative subgroup finsets, difference representation counts on finite additive and abelian
groups, fourth-moment character orthogonality, and Konyagin's additive character sum bound over
multiplicative subgroups of a finite field in terms of additive energy.

## Main declarations

- `Subgroup.unitsFinset`: finite subset of a monoid `R` obtained by coercing a subgroup `H ≤ Rˣ`.
- `Finset.IsMulSubgroupFinset`: predicate characterizing nonempty zero-avoiding finite subsets
  `G ⊆ R` invariant under left pointwise multiplication by their elements, with bridge
  `Subgroup.isMulSubgroupFinset_unitsFinset`.
- `Finset.diffRepCount`, `Finset.sum_diffRepCount`, `Finset.sum_diffRepCount_sq`: difference
  representation counts `r_G(z)` on additive groups and their first- and second-moment identities
  with `#G ^ 2` and `G.addEnergy G`.
- `AddChar.sum_norm_sum_pow_four_eq_card_mul_addEnergy`: fourth-moment orthogonality identity
  relating additive character sums over a finite field to additive energy.
- `AddChar.norm_sum_pow_eight_le_card_mul_addEnergy_sq`,
  `AddChar.norm_sum_le_rpow_card_mul_rpow_addEnergy`,
  `AddChar.norm_sum_mulShift_pow_eight_le`, `AddChar.norm_sum_mulShift_le`,
  `AddChar.norm_sum_unitsFinset_pow_eight_le`, `AddChar.norm_sum_unitsFinset_le`,
  `AddChar.norm_sum_mulShift_unitsFinset_le`: Konyagin's eighth-power and real-power additive
  character bounds over multiplicative subgroup finsets, nonzero multiplicative shifts, and unit
  subgroups.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Subgroup

section Monoid

variable {R : Type*} [Monoid R] [Finite Rˣ]

/-- Given a monoid `R` with finite unit group `Rˣ` and a subgroup `H ≤ Rˣ`, `H.unitsFinset` is the
finite subset of `R` obtained by coercing every unit in `H` to `R`. -/
noncomputable def unitsFinset (H : Subgroup Rˣ) : Finset R :=
  (H : Set Rˣ).toFinite.toFinset.map ⟨Units.val, Units.val_injective⟩

/-- Explicit unfolding of `Subgroup.unitsFinset` as the mapped finset of `H ≤ Rˣ`. -/
lemma unitsFinset_def (H : Subgroup Rˣ) :
    H.unitsFinset = (H : Set Rˣ).toFinite.toFinset.map ⟨Units.val, Units.val_injective⟩ :=
  rfl

/-- Membership in `H.unitsFinset` is equivalent to being the coercion of an element of `H`. -/
@[simp, grind =]
lemma mem_unitsFinset_iff (H : Subgroup Rˣ) {x : R} :
    x ∈ H.unitsFinset ↔ ∃ u ∈ H, (u : R) = x := by
  simp [unitsFinset]

/-- A coerced unit `(u : R)` belongs to `H.unitsFinset` if and only if `u ∈ H`. -/
@[grind =]
lemma coe_mem_unitsFinset_iff (H : Subgroup Rˣ) (u : Rˣ) :
    (u : R) ∈ H.unitsFinset ↔ u ∈ H := by
  simp [← Units.ext_iff]

/-- The multiplicative identity `1 : R` belongs to `H.unitsFinset` for any `H ≤ Rˣ`. -/
lemma one_mem_unitsFinset (H : Subgroup Rˣ) : (1 : R) ∈ H.unitsFinset :=
  (mem_unitsFinset_iff H).mpr ⟨1, H.one_mem, Units.val_one⟩

/-- For any subgroup `H ≤ Rˣ`, `H.unitsFinset` is nonempty. -/
lemma unitsFinset_nonempty (H : Subgroup Rˣ) : H.unitsFinset.Nonempty :=
  ⟨1, H.one_mem_unitsFinset⟩

/-- For any subgroup `H ≤ Rˣ`, `H.unitsFinset` has positive cardinality. -/
lemma card_unitsFinset_pos (H : Subgroup Rˣ) : 0 < #H.unitsFinset :=
  H.unitsFinset_nonempty.card_pos

/-- The cardinality of `H.unitsFinset` equals `Nat.card H`. -/
lemma card_unitsFinset (H : Subgroup Rˣ) : #H.unitsFinset = Nat.card H := by
  rw [unitsFinset, Finset.card_map]
  exact (Set.ncard_eq_toFinset_card (H : Set Rˣ) (H : Set Rˣ).toFinite).symm.trans
    (Nat.card_coe_set_eq (H : Set Rˣ)).symm

/-- For the trivial subgroup `⊥ ≤ Rˣ`, `unitsFinset` is `{1}`. -/
@[simp, grind =]
lemma unitsFinset_bot : (⊥ : Subgroup Rˣ).unitsFinset = {1} := by
  ext x
  simp [eq_comm]

end Monoid

/-- In a nontrivial monoid with zero `R`, `0 ∉ H.unitsFinset` for any subgroup `H ≤ Rˣ`. -/
lemma zero_notMem_unitsFinset {R : Type*} [MonoidWithZero R] [Nontrivial R] [Finite Rˣ]
    (H : Subgroup Rˣ) :
    (0 : R) ∉ H.unitsFinset := by
  rw [mem_unitsFinset_iff]
  rintro ⟨u, -, hu⟩
  exact Units.ne_zero u hu

/-- In a finite group with zero `R`, `(⊤ : Subgroup Rˣ).unitsFinset` is `Finset.univ.erase 0`. -/
@[simp, grind =]
lemma unitsFinset_top {R : Type*} [GroupWithZero R] [Fintype R] [DecidableEq R] :
    (⊤ : Subgroup Rˣ).unitsFinset = Finset.univ.erase 0 := by
  ext x
  rw [mem_unitsFinset_iff, Finset.mem_erase]
  refine ⟨?_, fun hx ↦ ⟨Units.mk0 x hx.1, mem_top _, rfl⟩⟩
  rintro ⟨u, -, rfl⟩
  exact ⟨Units.ne_zero u, Finset.mem_univ _⟩

end Subgroup

namespace Finset

section MulSubgroupFinset

section MonoidWithZero

variable {R : Type*} [MonoidWithZero R] [DecidableEq R]

/-- Given a monoid with zero `R` with decidable equality, `G.IsMulSubgroupFinset` asserts that the
finite subset `G : Finset R` is nonempty, does not contain `0`, and is invariant under left
pointwise multiplication by each of its elements (`g • G = G` for all `g ∈ G`). -/
def IsMulSubgroupFinset (G : Finset R) : Prop :=
  G.Nonempty ∧ (0 : R) ∉ G ∧ ∀ g ∈ G, g • G = G

/-- Characterization of `Finset.IsMulSubgroupFinset` by nonemptiness, zero-avoidance, and left
pointwise multiplication invariance. -/
@[grind =]
lemma isMulSubgroupFinset_iff {G : Finset R} :
    G.IsMulSubgroupFinset ↔ G.Nonempty ∧ (0 : R) ∉ G ∧ ∀ g ∈ G, g • G = G :=
  Iff.rfl

/-- Every multiplicative subgroup finset is nonempty. -/
lemma IsMulSubgroupFinset.nonempty {G : Finset R} (hG : G.IsMulSubgroupFinset) : G.Nonempty :=
  hG.1

/-- Zero does not belong to any multiplicative subgroup finset. -/
lemma IsMulSubgroupFinset.zero_notMem {G : Finset R} (hG : G.IsMulSubgroupFinset) : (0 : R) ∉ G :=
  hG.2.1

/-- Left pointwise multiplication by any `g ∈ G` fixes a multiplicative subgroup finset `G`. -/
lemma IsMulSubgroupFinset.smul_eq {G : Finset R} (hG : G.IsMulSubgroupFinset) {g : R}
    (hg : g ∈ G) : g • G = G :=
  hG.2.2 g hg

/-- Every element of a multiplicative subgroup finset is nonzero. -/
lemma IsMulSubgroupFinset.ne_zero_of_mem {G : Finset R} (hG : G.IsMulSubgroupFinset) {g : R}
    (hg : g ∈ G) : g ≠ 0 :=
  fun h ↦ hG.zero_notMem (h ▸ hg)

/-- A multiplicative subgroup finset is closed under multiplication. -/
lemma IsMulSubgroupFinset.mul_mem {G : Finset R} (hG : G.IsMulSubgroupFinset) {g x : R}
    (hg : g ∈ G) (hx : x ∈ G) : g * x ∈ G := by
  rw [← hG.smul_eq hg]
  exact smul_mem_smul_finset hx

end MonoidWithZero

section GroupWithZero

variable {R : Type*} [GroupWithZero R] [DecidableEq R] {G : Finset R}

/-- In a group with zero, every multiplicative subgroup finset contains `1`. -/
lemma IsMulSubgroupFinset.one_mem (hG : G.IsMulSubgroupFinset) : (1 : R) ∈ G := by
  obtain ⟨g, hg⟩ := hG.nonempty
  have hmem : g ∈ g • G := (hG.smul_eq hg).symm ▸ hg
  obtain ⟨y, hy, hgy⟩ := mem_smul_finset.mp hmem
  have hy1 : y = 1 := mul_left_cancel₀ (hG.ne_zero_of_mem hg) (by simpa [smul_eq_mul] using hgy)
  exact hy1 ▸ hy

/-- In a group with zero, every multiplicative subgroup finset is closed under inversion. -/
lemma IsMulSubgroupFinset.inv_mem (hG : G.IsMulSubgroupFinset) {g : R} (hg : g ∈ G) : g⁻¹ ∈ G := by
  have hmem : (1 : R) ∈ g • G := (hG.smul_eq hg).symm ▸ hG.one_mem
  obtain ⟨y, hy, hgy⟩ := mem_smul_finset.mp hmem
  have hy_inv : y = g⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [smul_eq_mul] using hgy)
  exact hy_inv ▸ hy

end GroupWithZero

/-- Every subgroup `H ≤ Rˣ` of a nontrivial monoid with zero `R` with finite unit group induces a
multiplicative subgroup finset `H.unitsFinset`. -/
lemma _root_.Subgroup.isMulSubgroupFinset_unitsFinset {R : Type*} [MonoidWithZero R] [Nontrivial R]
    [Finite Rˣ] [DecidableEq R] (H : Subgroup Rˣ) :
    H.unitsFinset.IsMulSubgroupFinset := by
  refine ⟨H.unitsFinset_nonempty, H.zero_notMem_unitsFinset, fun g hg ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := (Subgroup.mem_unitsFinset_iff H).mp hg
  ext x
  rw [mem_smul_finset, Subgroup.mem_unitsFinset_iff]
  refine ⟨?_, fun ⟨v, hv, hvx⟩ ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (Subgroup.mem_unitsFinset_iff H).mp hy
    exact ⟨u * v, H.mul_mem hu hv, rfl⟩
  · refine ⟨((u⁻¹ * v : Rˣ) : R),
      (Subgroup.coe_mem_unitsFinset_iff H _).mpr (H.mul_mem (H.inv_mem hu) hv), ?_⟩
    simpa [smul_eq_mul, Units.val_mul] using hvx

/-- Nontrivial satisfiability witness for `Finset.IsMulSubgroupFinset` over `ZMod 5`. -/
lemma exists_isMulSubgroupFinset : ∃ G : Finset (ZMod 5), G.IsMulSubgroupFinset := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨(⊤ : Subgroup (ZMod 5)ˣ).unitsFinset, Subgroup.isMulSubgroupFinset_unitsFinset ⊤⟩

/-- Nontrivial refutability witness for `Finset.IsMulSubgroupFinset` over `ZMod 5`. -/
lemma exists_not_isMulSubgroupFinset : ∃ G : Finset (ZMod 5), ¬ G.IsMulSubgroupFinset :=
  ⟨{0}, fun h ↦ h.zero_notMem (mem_singleton_self 0)⟩

end MulSubgroupFinset

section DiffRepCount

/-- For a finite subset `G` of an additive group `A` and an element `z : A`, `G.diffRepCount z` is
the difference representation count `#{p ∈ G ×ˢ G | p.1 - p.2 = z}`. -/
def diffRepCount {A : Type*} [AddGroup A] [DecidableEq A] (G : Finset A) (z : A) : ℕ :=
  #{p ∈ G ×ˢ G | p.1 - p.2 = z}

/-- Explicit unfolding of `Finset.diffRepCount` as the cardinality of a filtered product. -/
lemma diffRepCount_def {A : Type*} [AddGroup A] [DecidableEq A] (G : Finset A) (z : A) :
    G.diffRepCount z = #{p ∈ G ×ˢ G | p.1 - p.2 = z} :=
  rfl

/-- The difference representation count of the empty finset is `0` at every element. -/
@[simp, grind =]
lemma diffRepCount_empty {A : Type*} [AddGroup A] [DecidableEq A] (z : A) :
    (∅ : Finset A).diffRepCount z = 0 := by
  simp [diffRepCount]

/-- Over any finite additive group `A`, summing `G.diffRepCount z` over all `z : A` yields
`#G ^ 2`. -/
lemma sum_diffRepCount {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] (G : Finset A) :
    ∑ z : A, G.diffRepCount z = #G ^ 2 := by
  have h := card_eq_sum_card_fiberwise (s := G ×ˢ G) (t := univ)
    (f := fun p : A × A ↦ p.1 - p.2) (fun _ _ ↦ mem_univ _)
  rw [card_product, ← sq] at h
  exact h.symm

/-- Over any finite additive commutative group `A`, summing `G.diffRepCount z ^ 2` over all
`z : A` equals the additive energy `G.addEnergy G`. -/
lemma sum_diffRepCount_sq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : Finset A) :
    ∑ z : A, G.diffRepCount z ^ 2 = G.addEnergy G := by
  have hbij : ∀ z : A, G.diffRepCount z = #{p ∈ G ×ˢ (-G) | p.1 + p.2 = z} := by
    intro z
    refine card_bij (fun p _ ↦ (p.1, -p.2)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
      (fun q hq ↦ ?_)
    · rw [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.1, mem_neg.mpr (by simpa using hp.1.2)⟩, by rw [← sub_eq_add_neg, hp.2]⟩
    · simp only [Prod.mk.injEq, neg_inj] at heq
      exact Prod.ext heq.1 heq.2
    · rw [mem_filter, mem_product] at hq
      refine ⟨(q.1, -q.2), ?_, by simp⟩
      rw [mem_filter, mem_product]
      exact ⟨⟨hq.1.1, by simpa using hq.1.2⟩, by rw [sub_neg_eq_add, hq.2]⟩
  have hsum : ∑ z : A, G.diffRepCount z ^ 2 = G.addEnergy (-G) := by
    rw [addEnergy_eq_sum_sq]
    exact sum_congr rfl fun z _ ↦ by rw [hbij z]
  rw [hsum, addEnergy_eq_card_filter, addEnergy_eq_card_filter]
  refine card_bij (fun p _ ↦ ((p.1.1, -p.2.2), (p.2.1, -p.1.2)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_filter, mem_product, mem_product, mem_product] at hp ⊢
    refine ⟨⟨⟨hp.1.1.1, by simpa using hp.1.2.2⟩, ⟨hp.1.2.1, by simpa using hp.1.1.2⟩⟩, ?_⟩
    simpa only [← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add] using hp.2
  · simp only [Prod.mk.injEq, neg_inj] at heq
    exact Prod.ext (Prod.ext heq.1.1 heq.2.2) (Prod.ext heq.2.1 heq.1.2)
  · rw [mem_filter, mem_product, mem_product, mem_product] at hq
    refine ⟨((q.1.1, -q.2.2), (q.2.1, -q.1.2)), ?_, by simp⟩
    rw [mem_filter, mem_product, mem_product, mem_product]
    refine ⟨⟨⟨hq.1.1.1, mem_neg.mpr (by simpa using hq.1.2.2)⟩,
      ⟨hq.1.2.1, mem_neg.mpr (by simpa using hq.1.1.2)⟩⟩, ?_⟩
    simpa only [← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add] using hq.2

end DiffRepCount

end Finset

namespace AddChar

private lemma star_apply_eq_map_neg {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (x : F) :
    star (ψ x) = ψ (-x) := by
  have hchar : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  rw [RCLike.star_def, starComp_apply hchar, inv_apply]

section KonyaginBound

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Fourth-moment orthogonality for additive character sums over a finite field `F`: for any
`G : Finset F` and any nontrivial additive character `ψ : AddChar F ℂ` (`ψ ≠ 1`),
`∑ x : F, ‖∑ g ∈ G, ψ (x * g)‖ ^ 4 = (Fintype.card F : ℝ) * (G.addEnergy G : ℝ)`. -/
theorem sum_norm_sum_pow_four_eq_card_mul_addEnergy (G : Finset F) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) :
    ∑ x : F, ‖∑ g ∈ G, ψ (x * g)‖ ^ 4 = (Fintype.card F : ℝ) * (G.addEnergy G : ℝ) := by
  have hprim : ψ.IsPrimitive := IsPrimitive.of_ne_one hψ
  have hnorm_sq : ∀ x : F, (‖∑ g ∈ G, ψ (x * g)‖ : ℂ) ^ 2 =
      (∑ g₁ ∈ G, ψ (x * g₁)) * ∑ g₂ ∈ G, ψ (-(x * g₂)) := by
    intro x
    have hconj : star (∑ g ∈ G, ψ (x * g)) = ∑ g₂ ∈ G, ψ (-(x * g₂)) := by
      rw [star_sum]
      exact sum_congr rfl fun g₂ _ ↦ star_apply_eq_map_neg ψ (x * g₂)
    calc (‖∑ g ∈ G, ψ (x * g)‖ : ℂ) ^ 2
        = ((‖∑ g ∈ G, ψ (x * g)‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (Complex.normSq (∑ g ∈ G, ψ (x * g)) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
      _ = (∑ g ∈ G, ψ (x * g)) * star (∑ g ∈ G, ψ (x * g)) := (Complex.mul_conj _).symm
      _ = (∑ g₁ ∈ G, ψ (x * g₁)) * ∑ g₂ ∈ G, ψ (-(x * g₂)) := by rw [hconj]
  have hnorm_four : ∀ x : F, (‖∑ g ∈ G, ψ (x * g)‖ : ℂ) ^ 4 =
      ∑ p ∈ (G ×ˢ G) ×ˢ (G ×ˢ G), ψ (x * (p.1.1 + p.2.1 - p.1.2 - p.2.2)) := by
    intro x
    have h4 : (‖∑ g ∈ G, ψ (x * g)‖ : ℂ) ^ 4 =
        (‖∑ g ∈ G, ψ (x * g)‖ : ℂ) ^ 2 * (‖∑ g ∈ G, ψ (x * g)‖ : ℂ) ^ 2 := by ring
    rw [h4, hnorm_sq x]
    have hprod1 : (∑ g₁ ∈ G, ψ (x * g₁)) * (∑ g₂ ∈ G, ψ (-(x * g₂))) =
        ∑ q ∈ G ×ˢ G, ψ (x * q.1 - x * q.2) := by
      rw [sum_mul_sum, ← sum_product']
      refine sum_congr rfl fun q _ ↦ ?_
      rw [← map_add_eq_mul, sub_eq_add_neg]
    rw [hprod1, sum_mul_sum, ← sum_product']
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← map_add_eq_mul]
    congr 1
    ring
  have hsum_c : ((∑ x : F, ‖∑ g ∈ G, ψ (x * g)‖ ^ 4 : ℝ) : ℂ) =
      ((Fintype.card F : ℝ) * (G.addEnergy G : ℝ) : ℝ) := by
    push_cast
    rw [sum_congr rfl fun x _ ↦ hnorm_four x, sum_comm]
    have hinner : ∀ p ∈ (G ×ˢ G) ×ˢ (G ×ˢ G),
        ∑ x : F, ψ (x * (p.1.1 + p.2.1 - p.1.2 - p.2.2)) =
          if p.1.1 + p.2.1 = p.1.2 + p.2.2 then (Fintype.card F : ℂ) else 0 := by
      intro p _
      have hms := sum_mulShift (p.1.1 + p.2.1 - p.1.2 - p.2.2) hprim
      have heq : (p.1.1 + p.2.1 - p.1.2 - p.2.2 = 0) ↔ p.1.1 + p.2.1 = p.1.2 + p.2.2 := by
        constructor <;> intro h <;> linear_combination h
      rw [hms]
      simp only [heq]
      split_ifs <;> simp
    rw [sum_congr rfl hinner, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
  exact Complex.ofReal_injective hsum_c

private lemma sum_diffRepCount_mul_sum {G : Finset F} (hG : G.IsMulSubgroupFinset)
    (ψ : AddChar F ℂ) :
    ∑ z : F, (G.diffRepCount z : ℂ) * ∑ g ∈ G, ψ (z * g) =
      (#G : ℂ) * ((‖∑ g ∈ G, ψ g‖ ^ 2 : ℝ) : ℂ) := by
  have hfib : ∑ z : F, (G.diffRepCount z : ℂ) * ∑ g ∈ G, ψ (z * g) =
      ∑ p ∈ G ×ˢ G, ∑ h ∈ G, ψ ((p.1 - p.2) * h) := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : F × F ↦ p.1 - p.2) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun z _ ↦ ?_
    have hcongr : ∀ p ∈ ({p ∈ G ×ˢ G | p.1 - p.2 = z} : Finset (F × F)),
        ∑ h ∈ G, ψ ((p.1 - p.2) * h) = ∑ h ∈ G, ψ (z * h) := by
      intro p hp
      rw [(mem_filter.mp hp).2]
    rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul, diffRepCount_def]
  rw [hfib, sum_comm]
  have hperm : ∀ h ∈ G, ∑ p ∈ G ×ˢ G, ψ ((p.1 - p.2) * h) =
      ((‖∑ g ∈ G, ψ g‖ ^ 2 : ℝ) : ℂ) := by
    intro h hh
    have hh0 : h ≠ 0 := hG.ne_zero_of_mem hh
    have hbij : ∑ p ∈ G ×ˢ G, ψ ((p.1 - p.2) * h) = ∑ q ∈ G ×ˢ G, ψ (q.1 - q.2) := by
      refine sum_bij (fun p _ ↦ (h * p.1, h * p.2)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
      · rw [mem_product] at hp ⊢
        exact ⟨hG.mul_mem hh hp.1, hG.mul_mem hh hp.2⟩
      · simp only [Prod.mk.injEq] at heq
        exact Prod.ext (mul_left_cancel₀ hh0 heq.1) (mul_left_cancel₀ hh0 heq.2)
      · rw [mem_product] at hq
        refine ⟨(h⁻¹ * q.1, h⁻¹ * q.2), mem_product.mpr
          ⟨hG.mul_mem (hG.inv_mem hh) hq.1, hG.mul_mem (hG.inv_mem hh) hq.2⟩, ?_⟩
        simp [mul_inv_cancel_left₀ hh0]
      · congr 1
        ring
    rw [hbij]
    have hconj : star (∑ g ∈ G, ψ g) = ∑ g₂ ∈ G, ψ (-g₂) := by
      rw [star_sum]
      exact sum_congr rfl fun g₂ _ ↦ star_apply_eq_map_neg ψ g₂
    calc ∑ q ∈ G ×ˢ G, ψ (q.1 - q.2)
        = (∑ g₁ ∈ G, ψ g₁) * ∑ g₂ ∈ G, ψ (-g₂) := by
          rw [sum_mul_sum, ← sum_product']
          refine sum_congr rfl fun q _ ↦ ?_
          rw [sub_eq_add_neg, map_add_eq_mul]
      _ = (∑ g ∈ G, ψ g) * star (∑ g ∈ G, ψ g) := by rw [← hconj]
      _ = (Complex.normSq (∑ g ∈ G, ψ g) : ℂ) := Complex.mul_conj _
      _ = ((‖∑ g ∈ G, ψ g‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl hperm, sum_const, nsmul_eq_mul]

/-- Konyagin's additive character bound in eighth-power form: over a finite field `F`, for any
multiplicative subgroup finset `G : Finset F` (`G.IsMulSubgroupFinset`) and any nontrivial additive
character `ψ : AddChar F ℂ` (`ψ ≠ 1`),
`‖∑ g ∈ G, ψ g‖ ^ 8 ≤ (Fintype.card F : ℝ) * (G.addEnergy G : ℝ) ^ 2`. -/
theorem norm_sum_pow_eight_le_card_mul_addEnergy_sq {G : Finset F} (hG : G.IsMulSubgroupFinset)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ g ∈ G, ψ g‖ ^ 8 ≤ (Fintype.card F : ℝ) * (G.addEnergy G : ℝ) ^ 2 := by
  set M : ℝ := ‖∑ g ∈ G, ψ g‖
  have hG_pos : (0 : ℝ) < (#G : ℝ) := Nat.cast_pos.mpr hG.nonempty.card_pos
  have hstep3 : (#G : ℝ) * M ^ 2 ≤ ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ := by
    have hid := sum_diffRepCount_mul_sum hG ψ
    have hnorm_lhs : ‖(#G : ℂ) * ((M ^ 2 : ℝ) : ℂ)‖ = (#G : ℝ) * M ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg (sq_nonneg M)]
    rw [← hnorm_lhs, ← hid]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [norm_mul, Complex.norm_natCast]
  have hcs1 : (∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖) ^ 2 ≤
      (#G : ℝ) ^ 2 * ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq (univ : Finset F)
      (fun z : F ↦ Real.sqrt (G.diffRepCount z : ℝ))
      (fun z : F ↦ Real.sqrt (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖)
    have hrew1 : (∑ z : F, Real.sqrt (G.diffRepCount z : ℝ) *
        (Real.sqrt (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖)) =
        ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ := by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hrew2 : ∑ z : F, Real.sqrt (G.diffRepCount z : ℝ) ^ 2 = (#G : ℝ) ^ 2 := by
      have hsq : ∀ z ∈ (univ : Finset F),
          Real.sqrt (G.diffRepCount z : ℝ) ^ 2 = (G.diffRepCount z : ℝ) :=
        fun z _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      rw [sum_congr rfl hsq]
      exact_mod_cast G.sum_diffRepCount
    have hrew3 : ∑ z : F, (Real.sqrt (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖) ^ 2 =
        ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2 := by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hrew1, hrew2, hrew3] at h1
    exact h1
  have hstep4 : (#G : ℝ) ^ 2 * M ^ 4 ≤
      (#G : ℝ) ^ 2 * ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2 := by
    have hsq_le : ((#G : ℝ) * M ^ 2) ^ 2 ≤
        (∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep3 2
    calc (#G : ℝ) ^ 2 * M ^ 4 = ((#G : ℝ) * M ^ 2) ^ 2 := by ring
      _ ≤ (∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖) ^ 2 := hsq_le
      _ ≤ (#G : ℝ) ^ 2 * ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2 := hcs1
  have hstep4_cancel : M ^ 4 ≤ ∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2 :=
    le_of_mul_le_mul_left hstep4 (pow_pos hG_pos 2)
  have hcs2 : (∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2) ^ 2 ≤
      (G.addEnergy G : ℝ) * ((Fintype.card F : ℝ) * (G.addEnergy G : ℝ)) := by
    have h2 := sum_mul_sq_le_sq_mul_sq (univ : Finset F)
      (fun z : F ↦ (G.diffRepCount z : ℝ))
      (fun z : F ↦ ‖∑ g ∈ G, ψ (z * g)‖ ^ 2)
    have hrew_r : ∑ z : F, (G.diffRepCount z : ℝ) ^ 2 = (G.addEnergy G : ℝ) := by
      exact_mod_cast G.sum_diffRepCount_sq
    have hrew_s : ∑ z : F, (‖∑ g ∈ G, ψ (z * g)‖ ^ 2) ^ 2 =
        (Fintype.card F : ℝ) * (G.addEnergy G : ℝ) := by
      have hp4 : ∀ z ∈ (univ : Finset F),
          (‖∑ g ∈ G, ψ (z * g)‖ ^ 2) ^ 2 = ‖∑ g ∈ G, ψ (z * g)‖ ^ 4 :=
        fun _ _ ↦ by ring
      rw [sum_congr rfl hp4, sum_norm_sum_pow_four_eq_card_mul_addEnergy G hψ]
    rw [hrew_r, hrew_s] at h2
    exact h2
  calc M ^ 8 = (M ^ 4) ^ 2 := by ring
    _ ≤ (∑ z : F, (G.diffRepCount z : ℝ) * ‖∑ g ∈ G, ψ (z * g)‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hstep4_cancel 2
    _ ≤ (G.addEnergy G : ℝ) * ((Fintype.card F : ℝ) * (G.addEnergy G : ℝ)) := hcs2
    _ = (Fintype.card F : ℝ) * (G.addEnergy G : ℝ) ^ 2 := by ring

/-- Konyagin's additive character bound: over a finite field `F`, for any multiplicative subgroup
finset `G : Finset F` (`G.IsMulSubgroupFinset`) and any nontrivial additive character
`ψ : AddChar F ℂ` (`ψ ≠ 1`),
`‖∑ g ∈ G, ψ g‖ ≤ (Fintype.card F : ℝ) ^ (1 / 8) * (G.addEnergy G : ℝ) ^ (1 / 4)`. -/
theorem norm_sum_le_rpow_card_mul_rpow_addEnergy {G : Finset F} (hG : G.IsMulSubgroupFinset)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ g ∈ G, ψ g‖ ≤
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) * (G.addEnergy G : ℝ) ^ ((1 : ℝ) / 4) := by
  have h8 := norm_sum_pow_eight_le_card_mul_addEnergy_sq hG hψ
  have hrpow := Real.rpow_le_rpow (by positivity) h8 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 8)
  have hnorm_nonneg : 0 ≤ ‖∑ g ∈ G, ψ g‖ := norm_nonneg _
  have hlhs : (‖∑ g ∈ G, ψ g‖ ^ 8) ^ ((1 : ℝ) / 8) = ‖∑ g ∈ G, ψ g‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_nonneg]
    norm_num
  have hrhs : ((Fintype.card F : ℝ) * (G.addEnergy G : ℝ) ^ 2) ^ ((1 : ℝ) / 8) =
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) * (G.addEnergy G : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_natCast (G.addEnergy G : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [hlhs, hrhs] at hrpow
  exact hrpow

/-- Eighth-power Konyagin bound for a nonzero multiplicative shift `ψ.mulShift a` (`a ≠ 0`) of a
nontrivial additive character `ψ` over a multiplicative subgroup finset `G : Finset F`. -/
theorem norm_sum_mulShift_pow_eight_le {G : Finset F} (hG : G.IsMulSubgroupFinset)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ‖∑ g ∈ G, ψ.mulShift a g‖ ^ 8 ≤ (Fintype.card F : ℝ) * (G.addEnergy G : ℝ) ^ 2 :=
  norm_sum_pow_eight_le_card_mul_addEnergy_sq hG (IsPrimitive.of_ne_one hψ ha)

/-- Konyagin bound for a nonzero multiplicative shift `ψ.mulShift a` (`a ≠ 0`) of a nontrivial
additive character `ψ` over a multiplicative subgroup finset `G : Finset F`. -/
theorem norm_sum_mulShift_le {G : Finset F} (hG : G.IsMulSubgroupFinset)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ‖∑ g ∈ G, ψ.mulShift a g‖ ≤
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) * (G.addEnergy G : ℝ) ^ ((1 : ℝ) / 4) :=
  norm_sum_le_rpow_card_mul_rpow_addEnergy hG (IsPrimitive.of_ne_one hψ ha)

/-- Eighth-power Konyagin additive character bound for any unit subgroup `H ≤ Fˣ` of a finite
field `F` and any nontrivial additive character `ψ : AddChar F ℂ`. -/
theorem norm_sum_unitsFinset_pow_eight_le (H : Subgroup Fˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ g ∈ H.unitsFinset, ψ g‖ ^ 8 ≤
      (Fintype.card F : ℝ) * (H.unitsFinset.addEnergy H.unitsFinset : ℝ) ^ 2 :=
  norm_sum_pow_eight_le_card_mul_addEnergy_sq H.isMulSubgroupFinset_unitsFinset hψ

/-- Konyagin additive character bound for any unit subgroup `H ≤ Fˣ` of a finite field `F` and any
nontrivial additive character `ψ : AddChar F ℂ`. -/
theorem norm_sum_unitsFinset_le (H : Subgroup Fˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ g ∈ H.unitsFinset, ψ g‖ ≤
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) *
        (H.unitsFinset.addEnergy H.unitsFinset : ℝ) ^ ((1 : ℝ) / 4) :=
  norm_sum_le_rpow_card_mul_rpow_addEnergy H.isMulSubgroupFinset_unitsFinset hψ

/-- Konyagin additive character bound for a nonzero multiplicative shift `ψ.mulShift a` (`a ≠ 0`)
over the unit subgroup finset `H.unitsFinset` of `H ≤ Fˣ`. -/
theorem norm_sum_mulShift_unitsFinset_le (H : Subgroup Fˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {a : F} (ha : a ≠ 0) :
    ‖∑ g ∈ H.unitsFinset, ψ.mulShift a g‖ ≤
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) *
        (H.unitsFinset.addEnergy H.unitsFinset : ℝ) ^ ((1 : ℝ) / 4) :=
  norm_sum_unitsFinset_le H (IsPrimitive.of_ne_one hψ ha)

end KonyaginBound

end AddChar
