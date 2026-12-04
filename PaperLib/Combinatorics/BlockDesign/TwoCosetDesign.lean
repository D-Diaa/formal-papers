module

public import PaperLib.Combinatorics.BlockDesign.ParallelLineDesign

/-!
# Two-Coset Blocks and Ternary Parallel Line Pairs

Stabilizers, orbit disjointness, and difference-multiplicity formulas for two-coset blocks
`Finset.twoCosetBlock` in finite abelian groups and ternary parallel line pairs
`Finset.twoParallelLines` in $\mathbb{F}_3$-vector spaces, together with counterexamples for
$\mathrm{AG}(2, 2)$ and $\mathrm{AG}(3, 2)$.

## Main declarations

- `Finset.twoCosetBlock`, `Finset.card_twoCosetBlock`, `Finset.addStabilizer_twoCosetBlock`,
  `Finset.card_addStabilizer_twoCosetBlock`, `Finset.addDiffCount_twoCosetBlock`,
  `Finset.disjoint_differenceSetDevelopment_twoCosetBlock`: two-coset blocks $H \cup (y + H)$
  with $y \notin H$ and $2y \notin H$, exact cardinality, stabilizer $H$, piecewise difference
  multiplicity, and translate-orbit disjointness for $H_1 \ne H_2$.
- `Finset.twoParallelLines`, `Finset.card_twoParallelLines`, `Finset.sum_twoParallelLines`,
  `Finset.addStabilizer_twoParallelLines`, `Finset.card_addStabilizer_twoParallelLines`,
  `Finset.addDiffCount_twoParallelLines`, `Finset.twoParallelLines_eq_twoCosetBlock`,
  `Finset.twoParallelLines_mem_parallelLineUnions`,
  `Finset.disjoint_differenceSetDevelopment_twoParallelLines`: ternary parallel line pairs
  $\{0, x, 2x\} \cup \{y, x + y, 2x + y\}$, zero-sum and parallel-pair union bridges,
  stabilizer $\{0, x, 2x\}$, orbit disjointness, and exact difference counts.
- `Finset.not_isAdditiveDesign_affineLines_zmod_two`, `Finset.skewLines_nonzero_sum_zmod_two`:
  counterexamples on `Fin 2 → ZMod 2` and `Fin 3 → ZMod 2`.
-/

open scoped Pointwise

namespace Finset

section AuxDiffCount

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma addDiffCount_union_left {A₁ A₂ B : Finset G} (hdisj : Disjoint A₁ A₂) (d : G) :
    addDiffCount (A₁ ∪ A₂) B d = addDiffCount A₁ B d + addDiffCount A₂ B d := by
  rw [addDiffCount_def, addDiffCount_def, addDiffCount_def, union_product, filter_union]
  refine card_union_of_disjoint ?_
  rw [disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  rw [mem_filter, mem_product] at h1 h2
  exact disjoint_left.mp hdisj h1.1.1 h2.1.1

private lemma addDiffCount_union_right {A B₁ B₂ : Finset G} (hdisj : Disjoint B₁ B₂) (d : G) :
    addDiffCount A (B₁ ∪ B₂) d = addDiffCount A B₁ d + addDiffCount A B₂ d := by
  rw [addDiffCount_def, addDiffCount_def, addDiffCount_def, product_union, filter_union]
  refine card_union_of_disjoint ?_
  rw [disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  rw [mem_filter, mem_product] at h1 h2
  exact disjoint_left.mp hdisj h1.1.2 h2.1.2

private lemma addDiffCount_image_add_left_shift (A B : Finset G) (y d : G) :
    addDiffCount (A.image (· + y)) B d = addDiffCount A B (d - y) := by
  rw [addDiffCount_eq_card_filter_sub, addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun p _ ↦ (p.1 - y, p.2)) ?_ ?_ ?_
  · rintro ⟨a', b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    rcases mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
    simp only [add_sub_cancel_right]
    exact ⟨⟨ha, hp.1.2⟩, by rw [← hp.2, add_sub_right_comm, add_sub_cancel_right]⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    injection heq with ha hb
    exact Prod.ext (sub_left_inj.mp ha) hb
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(a + y, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hp.1.1, hp.1.2⟩,
      by dsimp only; rw [add_sub_right_comm, hp.2, sub_add_cancel]⟩,
      Prod.ext (add_sub_cancel_right a y) rfl⟩

private lemma addDiffCount_image_add_right_shift (A B : Finset G) (y d : G) :
    addDiffCount A (B.image (· + y)) d = addDiffCount A B (d + y) := by
  rw [addDiffCount_eq_card_filter_sub, addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - y)) ?_ ?_ ?_
  · rintro ⟨a, b'⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    rcases mem_image.mp hp.1.2 with ⟨b, hb, rfl⟩
    simp only [add_sub_cancel_right]
    exact ⟨⟨hp.1.1, hb⟩, by rw [← hp.2, sub_add_eq_sub_sub, sub_add_cancel]⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    injection heq with ha hb
    exact Prod.ext ha (sub_left_inj.mp hb)
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(a, b + y), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, mem_image_of_mem _ hp.1.2⟩,
      by dsimp only; rw [sub_add_eq_sub_sub, hp.2, add_sub_cancel_right]⟩,
      Prod.ext rfl (add_sub_cancel_right b y)⟩

private lemma addStabilizer_image_add_right (Δ : Finset G) (g : G) :
    (Δ.image (· + g)).addStabilizer = Δ.addStabilizer := by
  rcases Δ.eq_empty_or_nonempty with rfl | hΔ
  · simp
  ext a
  rw [mem_addStabilizer_iff (hΔ.image _), mem_addStabilizer_iff hΔ]
  have hvadd : a +ᵥ (Δ.image (· + g)) = (a +ᵥ Δ).image (· + g) := by
    ext z
    simp only [mem_vadd_finset, mem_image, vadd_eq_add]
    exact ⟨fun ⟨b, ⟨x, hx, hbx⟩, hbz⟩ ↦ ⟨a + x, ⟨x, hx, rfl⟩, by rw [← hbz, ← hbx]; abel⟩,
      fun ⟨b, ⟨x, hx, hbx⟩, hbz⟩ ↦ ⟨x + g, ⟨x, hx, rfl⟩, by rw [← hbz, ← hbx]; abel⟩⟩
  rw [hvadd]
  exact ⟨fun h ↦ image_injective (add_left_injective g) h, fun h ↦ by rw [h]⟩

end AuxDiffCount

section GeneralTwoCoset

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma card_filter_mem_addSubgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    #((Finset.univ : Finset G).filter (· ∈ H)) = Nat.card H := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [DecidableEq G]

/-- Two-coset block `C(H, y) = H ∪ (y + H)` in a finite abelian group `G`. -/
@[expose] public noncomputable def twoCosetBlock (H : AddSubgroup G) (y : G) : Finset G :=
  by classical
  let H_fin : Finset G := (Finset.univ : Finset G).filter (· ∈ H)
  exact H_fin ∪ H_fin.image (· + y)

/-- Definitional unfolding of `Finset.twoCosetBlock`. -/
public lemma twoCosetBlock_def (H : AddSubgroup G) (y : G) :
    twoCosetBlock H y =
      (by classical exact
        let H_fin : Finset G := (Finset.univ : Finset G).filter (· ∈ H)
        H_fin ∪ H_fin.image (· + y)) :=
  rfl

/-- Characterization of membership in `Finset.twoCosetBlock H y`. -/
@[simp, grind =]
public lemma mem_twoCosetBlock_iff {H : AddSubgroup G} {y z : G} :
    z ∈ twoCosetBlock H y ↔ z ∈ H ∨ z - y ∈ H := by
  classical
  rw [twoCosetBlock_def]
  simp only [mem_union, mem_filter, mem_univ, true_and, mem_image]
  refine or_congr_right ⟨fun ⟨h, hh, heq⟩ ↦ ?_, fun hz ↦ ⟨z - y, hz, sub_add_cancel z y⟩⟩
  rwa [← heq, add_sub_cancel_right]

/-- Every `Finset.twoCosetBlock H y` is nonempty (containing `0`). -/
public lemma twoCosetBlock_nonempty (H : AddSubgroup G) (y : G) : (twoCosetBlock H y).Nonempty :=
  ⟨0, mem_twoCosetBlock_iff.mpr (Or.inl H.zero_mem)⟩

/-- When `y ∉ H`, `Finset.twoCosetBlock H y` has cardinality `2 * Nat.card H`. -/
public theorem card_twoCosetBlock {H : AddSubgroup G} {y : G} (hy : y ∉ H) :
    #(twoCosetBlock H y) = 2 * Nat.card H := by
  classical
  let H_fin : Finset G := (Finset.univ : Finset G).filter (· ∈ H)
  have hdisj : Disjoint H_fin (H_fin.image (· + y)) := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    rw [mem_filter] at hz₁
    rcases mem_image.mp hz₂ with ⟨h, hh, rfl⟩
    rw [mem_filter] at hh
    exact hy ((add_sub_cancel_left h y).symm ▸ H.sub_mem hz₁.2 hh.2)
  have heq : twoCosetBlock H y = H_fin ∪ H_fin.image (· + y) := by
    ext z
    simp only [mem_twoCosetBlock_iff, mem_union, mem_filter, mem_univ, true_and, mem_image, H_fin]
    exact ⟨fun h ↦ h.elim Or.inl (fun hz ↦ Or.inr ⟨z - y, hz, sub_add_cancel z y⟩),
      fun h ↦ h.elim Or.inl (fun ⟨a, ha, hae⟩ ↦ Or.inr (hae ▸ by simpa using ha))⟩
  rw [heq, card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective y),
    card_filter_mem_addSubgroup H, two_mul]

/-- Characterization of `(twoCosetBlock H y).addStabilizer` when `y ∉ H` and `2 • y ∉ H`. -/
@[grind =]
public lemma mem_addStabilizer_twoCosetBlock_iff {H : AddSubgroup G} {y : G}
    (hy₁ : y ∉ H) (hy₂ : 2 • y ∉ H) {g : G} :
    g ∈ (twoCosetBlock H y).addStabilizer ↔ g ∈ H := by
  rw [mem_addStabilizer_iff (twoCosetBlock_nonempty H y)]
  constructor
  · intro hstab
    have hg_mem : g ∈ twoCosetBlock H y := hstab ▸ mem_vadd_finset.mpr
      ⟨0, mem_twoCosetBlock_iff.mpr (Or.inl H.zero_mem), add_zero g⟩
    rcases mem_twoCosetBlock_iff.mp hg_mem with hgH | hgyH
    · exact hgH
    · have hgy_mem : g + y ∈ twoCosetBlock H y := hstab ▸ mem_vadd_finset.mpr
        ⟨y, mem_twoCosetBlock_iff.mpr (Or.inr (by simp [H.zero_mem])), rfl⟩
      rcases mem_twoCosetBlock_iff.mp hgy_mem with h1 | h2
      · exfalso; apply hy₂
        have heq : 2 • y = (g + y) - (g - y) := by rw [two_smul]; abel
        exact heq ▸ H.sub_mem h1 hgyH
      · exfalso; apply hy₁
        have hg' : g ∈ H := by simpa using h2
        exact (show y = g - (g - y) by abel) ▸ H.sub_mem hg' hgyH
  · intro hgH
    ext z
    simp only [mem_vadd_finset, vadd_eq_add, mem_twoCosetBlock_iff]
    constructor
    · rintro ⟨a, haH | hayH, rfl⟩
      · left; exact H.add_mem hgH haH
      · right; exact (show g + a - y = g + (a - y) by abel) ▸ H.add_mem hgH hayH
    · intro hz
      refine ⟨z - g, ?_, add_sub_cancel g z⟩
      rcases hz with hzH | hzyH
      · left; exact H.sub_mem hzH hgH
      · right; exact (show z - g - y = (z - y) - g by abel) ▸ H.sub_mem hzyH hgH

/-- When `y ∉ H` and `2 • y ∉ H`,
`(twoCosetBlock H y).addStabilizer = Finset.univ.filter (· ∈ H)`. -/
public theorem addStabilizer_twoCosetBlock {H : AddSubgroup G} [DecidablePred (· ∈ H)] {y : G}
    (hy₁ : y ∉ H) (hy₂ : 2 • y ∉ H) :
    (twoCosetBlock H y).addStabilizer = (Finset.univ : Finset G).filter (· ∈ H) := by
  ext g
  simp [mem_addStabilizer_twoCosetBlock_iff hy₁ hy₂]

/-- When `y ∉ H` and `2 • y ∉ H`, `#(twoCosetBlock H y).addStabilizer = Nat.card H`. -/
public theorem card_addStabilizer_twoCosetBlock {H : AddSubgroup G} {y : G}
    (hy₁ : y ∉ H) (hy₂ : 2 • y ∉ H) :
    #(twoCosetBlock H y).addStabilizer = Nat.card H := by
  classical
  rw [addStabilizer_twoCosetBlock hy₁ hy₂, card_filter_mem_addSubgroup]

private lemma addDiffCount_filter_addSubgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)] (d : G) :
    addDiffCount ((Finset.univ : Finset G).filter (· ∈ H))
      ((Finset.univ : Finset G).filter (· ∈ H)) d =
      if d ∈ H then Nat.card H else 0 := by
  split_ifs with hd
  · rw [addDiffCount_eq_card_filter_sub, ← card_filter_mem_addSubgroup H]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp; exact (mem_filter.mp hp).1 |> mem_product.mp |>.2
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂)
      rw [mem_filter] at hp₁ hp₂
      exact Prod.ext (sub_left_inj.mp (hp₁.2.trans hp₂.2.symm)) rfl
    · intro b hb
      rw [mem_filter] at hb
      exact ⟨(d + b, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        H.add_mem hd hb.2⟩, mem_filter.mpr ⟨mem_univ _, hb.2⟩⟩, add_sub_cancel_right d b⟩, rfl⟩
  · rw [addDiffCount_eq_card_filter_sub, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, b⟩ hp heq
    rw [mem_product, mem_filter, mem_filter] at hp
    exact hd (heq ▸ H.sub_mem hp.1.2 hp.2.2)

/-- Exact piecewise difference multiplicity for `Finset.twoCosetBlock H y` when `y ∉ H` and
`2 • y ∉ H`. -/
public theorem addDiffCount_twoCosetBlock {H : AddSubgroup G} [DecidablePred (· ∈ H)] {y : G}
    (hy₁ : y ∉ H) (hy₂ : 2 • y ∉ H) (d : G) :
    addDiffCount (twoCosetBlock H y) (twoCosetBlock H y) d =
      if d ∈ H then 2 * Nat.card H
      else if d - y ∈ H ∨ d + y ∈ H then Nat.card H else 0 := by
  let H₀ : Finset G := (Finset.univ : Finset G).filter (· ∈ H)
  let H₁ : Finset G := H₀.image (· + y)
  have heqC : twoCosetBlock H y = H₀ ∪ H₁ := by
    ext z
    simp only [mem_twoCosetBlock_iff, mem_union, mem_filter, mem_univ, true_and, mem_image, H₀, H₁]
    exact ⟨fun h ↦ h.elim Or.inl (fun hz ↦ Or.inr ⟨z - y, hz, sub_add_cancel z y⟩),
      fun h ↦ h.elim Or.inl (fun ⟨a, ha, hae⟩ ↦ Or.inr (hae ▸ by simpa using ha))⟩
  have hdisj : Disjoint H₀ H₁ := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    rw [mem_filter] at hz₁
    rcases mem_image.mp hz₂ with ⟨h, hh, rfl⟩
    rw [mem_filter] at hh
    exact hy₁ ((add_sub_cancel_left h y).symm ▸ H.sub_mem hz₁.2 hh.2)
  rw [heqC, addDiffCount_union_left hdisj, addDiffCount_union_right hdisj,
    addDiffCount_union_right hdisj, addDiffCount_image_add_right,
    addDiffCount_image_add_left_shift, addDiffCount_image_add_right_shift,
    addDiffCount_filter_addSubgroup H d, addDiffCount_filter_addSubgroup H (d - y),
    addDiffCount_filter_addSubgroup H (d + y)]
  have h01 : d ∈ H → d - y ∉ H := fun h1 h2 ↦ hy₁ (by simpa using H.sub_mem h1 h2)
  have h02 : d ∈ H → d + y ∉ H := fun h1 h2 ↦ hy₁ (by simpa using H.sub_mem h2 h1)
  have h12 : d - y ∈ H → d + y ∉ H := fun h1 h2 ↦
    hy₂ (by rw [two_smul]; exact (show y + y = (d + y) - (d - y) by abel) ▸ H.sub_mem h2 h1)
  by_cases hd0 : d ∈ H
  · simp [hd0, h01 hd0, h02 hd0, two_mul]
  · by_cases hd1 : d - y ∈ H
    · simp [hd0, hd1, h12 hd1]
    · by_cases hd2 : d + y ∈ H <;> simp [hd0, hd1, hd2]

/-- Two-coset blocks for distinct subgroups `H₁ ≠ H₂` generate disjoint translate developments. -/
public theorem disjoint_differenceSetDevelopment_twoCosetBlock {H₁ H₂ : AddSubgroup G} {y₁ y₂ : G}
    (hy₁ : y₁ ∉ H₁) (hy₁' : 2 • y₁ ∉ H₁) (hy₂ : y₂ ∉ H₂) (hy₂' : 2 • y₂ ∉ H₂)
    (hne : H₁ ≠ H₂) :
    Disjoint (twoCosetBlock H₁ y₁).differenceSetDevelopment
      (twoCosetBlock H₂ y₂).differenceSetDevelopment := by
  rw [disjoint_left]
  intro β hβ₁ hβ₂
  rcases mem_differenceSetDevelopment_iff.mp hβ₁ with ⟨g₁, rfl⟩
  rcases mem_differenceSetDevelopment_iff.mp hβ₂ with ⟨g₂, hg₂⟩
  have hstab : ((twoCosetBlock H₁ y₁).image (· + g₁)).addStabilizer =
      ((twoCosetBlock H₂ y₂).image (· + g₂)).addStabilizer := by rw [hg₂]
  rw [addStabilizer_image_add_right, addStabilizer_image_add_right] at hstab
  apply hne
  ext g
  have hg_iff : g ∈ (twoCosetBlock H₁ y₁).addStabilizer ↔
      g ∈ (twoCosetBlock H₂ y₂).addStabilizer := by rw [hstab]
  rwa [mem_addStabilizer_twoCosetBlock_iff hy₁ hy₁',
    mem_addStabilizer_twoCosetBlock_iff hy₂ hy₂'] at hg_iff

end GeneralTwoCoset

section TernaryParallelLinePairs

/-- The ternary parallel line pair `B(x, y) = {0, x, 2 • x} ∪ {y, x + y, 2 • x + y}` in an
`F_3`-vector space `V`. -/
def twoParallelLines {V : Type*} [AddCommGroup V] [DecidableEq V]
    (x y : V) : Finset V :=
  ({0, x, 2 • x} : Finset V) ∪ {y, x + y, 2 • x + y}

/-- Definitional unfolding of `Finset.twoParallelLines`. -/
lemma twoParallelLines_def {V : Type*} [AddCommGroup V] [DecidableEq V]
    (x y : V) :
    twoParallelLines x y = ({0, x, 2 • x} : Finset V) ∪ {y, x + y, 2 • x + y} :=
  rfl

/-- Characterization of membership in `Finset.twoParallelLines x y`. -/
@[simp, grind =]
lemma mem_twoParallelLines_iff {V : Type*} [AddCommGroup V] [DecidableEq V]
    {x y z : V} :
    z ∈ twoParallelLines x y ↔
      z = 0 ∨ z = x ∨ z = 2 • x ∨ z = y ∨ z = x + y ∨ z = 2 • x + y := by
  simp only [twoParallelLines_def, mem_union, mem_insert, mem_singleton]
  tauto

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

omit [Module (ZMod 3) V] in
private lemma zmod3_two_smul (v : V) [Module (ZMod 3) V] : (2 : ZMod 3) • v = 2 • v := by
  rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) from rfl, Nat.cast_smul_eq_nsmul]

private lemma three_nsmul_eq_zero (v : V) : 3 • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3 v, ZMod.natCast_self, zero_smul]

private lemma neg_eq_two_smul (v : V) : -v = 2 • v := by
  symm
  refine eq_neg_of_add_eq_zero_right ?_
  calc v + 2 • v = 1 • v + 2 • v := by rw [one_smul]
    _ = ((1 : ℕ) + 2) • v := (add_smul (1 : ℕ) 2 v).symm
    _ = 3 • v := rfl
    _ = 0 := three_nsmul_eq_zero v

variable [DecidableEq V]

private lemma affineLineFinset_zmod3_eq (a x : V) :
    affineLineFinset (ZMod 3) a x = {a, a + x, a + 2 • x} := by
  ext z
  rw [mem_affineLineFinset_iff]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have ht_cases : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
    rcases ht_cases t with rfl | rfl | rfl
    · left; simpa using ht.symm
    · right; left; simpa using ht.symm
    · right; right; rw [← ht, zmod3_two_smul]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [zmod3_two_smul]⟩

private lemma twoParallelLines_eq_union_affineLineFinset (x y : V) :
    twoParallelLines x y =
      affineLineFinset (ZMod 3) 0 x ∪ affineLineFinset (ZMod 3) y x := by
  rw [twoParallelLines_def, affineLineFinset_zmod3_eq 0 x, affineLineFinset_zmod3_eq y x]
  simp only [zero_add]
  ext z
  simp only [mem_union, mem_insert, mem_singleton, add_comm y x, add_comm y (2 • x)]

private lemma mem_line3_iff_exists_smul {x z : V} :
    z ∈ ({0, x, 2 • x} : Finset V) ↔ ∃ t : ZMod 3, t • x = z := by
  have h := mem_affineLineFinset_iff (F := ZMod 3) (a := (0 : V)) (v := x) (x := z)
  rw [affineLineFinset_zmod3_eq 0 x] at h
  simpa using h

private lemma line3_add_line3 {x a b : V} (ha : a ∈ ({0, x, 2 • x} : Finset V))
    (hb : b ∈ ({0, x, 2 • x} : Finset V)) : a + b ∈ ({0, x, 2 • x} : Finset V) := by
  rcases mem_line3_iff_exists_smul.mp ha with ⟨t₁, rfl⟩
  rcases mem_line3_iff_exists_smul.mp hb with ⟨t₂, rfl⟩
  exact mem_line3_iff_exists_smul.mpr ⟨t₁ + t₂, add_smul t₁ t₂ x⟩

private lemma line3_sub_line3 {x a b : V} (ha : a ∈ ({0, x, 2 • x} : Finset V))
    (hb : b ∈ ({0, x, 2 • x} : Finset V)) : a - b ∈ ({0, x, 2 • x} : Finset V) := by
  rcases mem_line3_iff_exists_smul.mp ha with ⟨t₁, rfl⟩
  rcases mem_line3_iff_exists_smul.mp hb with ⟨t₂, rfl⟩
  exact mem_line3_iff_exists_smul.mpr ⟨t₁ - t₂, sub_smul t₁ t₂ x⟩

private lemma card_line3 {x : V} (hx : x ≠ 0) : ({0, x, 2 • x} : Finset V).card = 3 := by
  have h := card_affineLineFinset (ZMod 3) (0 : V) hx
  rw [affineLineFinset_zmod3_eq 0 x, ZMod.card 3] at h
  simpa using h

private lemma disjoint_line3_shift {x y : V} (hy : y ∉ ({0, x, 2 • x} : Finset V)) :
    Disjoint ({0, x, 2 • x} : Finset V) ({y, x + y, 2 • x + y} : Finset V) := by
  rw [disjoint_left]
  intro z hz₁ hz₂
  apply hy
  have hshift : ({y, x + y, 2 • x + y} : Finset V) = ({0, x, 2 • x} : Finset V).image (· + y) := by
    ext w; simp [add_comm]
  rw [hshift] at hz₂
  rcases mem_image.mp hz₂ with ⟨a, ha, rfl⟩
  exact (show y = (a + y) - a by abel) ▸ line3_sub_line3 hz₁ ha

/-- When `x ≠ 0` and `y ∉ {0, x, 2 • x}`, `Finset.twoParallelLines x y` has cardinality `6`. -/
theorem card_twoParallelLines {x y : V} (hx : x ≠ 0)
    (hy : y ∉ ({0, x, 2 • x} : Finset V)) : #(twoParallelLines x y) = 6 := by
  have hshift : ({y, x + y, 2 • x + y} : Finset V) = ({0, x, 2 • x} : Finset V).image (· + y) := by
    ext w; simp
  rw [twoParallelLines_def, card_union_of_disjoint (disjoint_line3_shift hy), card_line3 hx,
    hshift, card_image_of_injective _ (add_left_injective y), card_line3 hx]

/-- Every ternary parallel line pair `Finset.twoParallelLines x y` (`x ≠ 0`, `y ∉ {0, x, 2 • x}`)
sums to `0`. -/
theorem sum_twoParallelLines {x y : V} (hx : x ≠ 0)
    (hy : y ∉ ({0, x, 2 • x} : Finset V)) : ∑ z ∈ twoParallelLines x y, z = 0 := by
  have hdisj : Disjoint (affineLineFinset (ZMod 3) 0 x) (affineLineFinset (ZMod 3) y x) :=
    (eq_or_disjoint_affineLineFinset (ZMod 3)).resolve_left fun heq ↦ hy <| by
      have hm := heq ▸ mem_affineLineFinset_self (ZMod 3) y x
      rw [affineLineFinset_zmod3_eq 0 x] at hm
      simpa using hm
  have h3 : 2 < Fintype.card (ZMod 3) := by rw [ZMod.card]; decide
  rw [twoParallelLines_eq_union_affineLineFinset, sum_union hdisj,
    sum_affineLineFinset_eq_zero h3 0 hx, sum_affineLineFinset_eq_zero h3 y hx, add_zero]

/-- When `x ≠ 0` and `y ∉ {0, x, 2 • x}`, `(twoParallelLines x y).addStabilizer = {0, x, 2 • x}`. -/
theorem addStabilizer_twoParallelLines {x y : V} (hx : x ≠ 0)
    (hy : y ∉ ({0, x, 2 • x} : Finset V)) :
    (twoParallelLines x y).addStabilizer = {0, x, 2 • x} := by
  have hne : (twoParallelLines x y).Nonempty := ⟨0, mem_twoParallelLines_iff.mpr (Or.inl rfl)⟩
  have hshift : ({y, x + y, 2 • x + y} : Finset V) = ({0, x, 2 • x} : Finset V).image (· + y) := by
    ext w; simp
  have hsub : ({0, x, 2 • x} : Finset V) ⊆ (twoParallelLines x y).addStabilizer := by
    intro g hg
    rw [mem_addStabilizer_iff hne]
    ext z
    simp only [mem_vadd_finset, vadd_eq_add, twoParallelLines_def, mem_union, hshift, mem_image]
    constructor
    · rintro ⟨w, hwL₀ | ⟨a, ha, rfl⟩, rfl⟩
      · left; exact line3_add_line3 hg hwL₀
      · right; exact ⟨g + a, line3_add_line3 hg ha, by abel⟩
    · rintro (hzL₀ | ⟨a, ha, rfl⟩)
      · exact ⟨z - g, Or.inl (line3_sub_line3 hzL₀ hg), add_sub_cancel g z⟩
      · exact ⟨(a - g) + y, Or.inr ⟨a - g, line3_sub_line3 ha hg, rfl⟩, by abel⟩
  have hstab_sub : (twoParallelLines x y).addStabilizer ⊆ twoParallelLines x y := by
    intro g hg
    rw [mem_addStabilizer_iff hne] at hg
    exact hg ▸ mem_vadd_finset.mpr ⟨0, mem_twoParallelLines_iff.mpr (Or.inl rfl), add_zero g⟩
  have hy_notMem : y ∉ (twoParallelLines x y).addStabilizer := by
    intro hystab
    rw [mem_addStabilizer_iff hne] at hystab
    have h2y : 2 • y ∈ twoParallelLines x y := by
      rw [← hystab, two_smul]
      exact mem_vadd_finset.mpr
        ⟨y, mem_twoParallelLines_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    rw [twoParallelLines_def, mem_union, hshift] at h2y
    rcases h2y with h1 | h2
    · rw [← neg_eq_two_smul y] at h1
      rcases mem_line3_iff_exists_smul.mp h1 with ⟨t, ht⟩
      exact hy (mem_line3_iff_exists_smul.mpr ⟨-t, by rw [neg_smul, ht, neg_neg]⟩)
    · rcases mem_image.mp h2 with ⟨b, hb, hbeq⟩
      have hyb : y = b := by
        calc y = (2 • y) - y := by rw [two_smul]; abel
          _ = (b + y) - y := by rw [hbeq]
          _ = b := add_sub_cancel_right b y
      exact hy (hyb ▸ hb)
  have hlt6 : #(twoParallelLines x y).addStabilizer < 6 := by
    rw [← card_twoParallelLines hx hy]
    exact card_lt_card (ssubset_iff_subset_ne.mpr ⟨hstab_sub, fun heq ↦ hy_notMem <| by
      rw [heq]
      exact mem_twoParallelLines_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  have hdvd : #(twoParallelLines x y).addStabilizer ∣ 6 := by
    rw [← card_twoParallelLines hx hy]
    exact card_addStabilizer_dvd_card hne
  have hle3 : #(twoParallelLines x y).addStabilizer ≤ 3 := by
    rcases Nat.le_of_dvd (by decide) hdvd with _
    have hdiv_le : ∀ n : ℕ, n ∣ 6 → n < 6 → n ≤ 3 := fun n hn hlt ↦ by
      rcases hn with ⟨k, hk⟩
      have hk_gt : 2 ≤ k := by nlinarith
      nlinarith
    exact hdiv_le _ hdvd hlt6
  exact (eq_of_subset_of_card_le hsub (by rw [card_line3 hx]; exact hle3)).symm

/-- When `x ≠ 0` and `y ∉ {0, x, 2 • x}`, `#(twoParallelLines x y).addStabilizer = 3`. -/
theorem card_addStabilizer_twoParallelLines {x y : V} (hx : x ≠ 0)
    (hy : y ∉ ({0, x, 2 • x} : Finset V)) :
    #(twoParallelLines x y).addStabilizer = 3 := by
  rw [addStabilizer_twoParallelLines hx hy, card_line3 hx]

/-- Exact piecewise difference multiplicity for `Finset.twoParallelLines x y` at any `d ≠ 0`. -/
theorem addDiffCount_twoParallelLines {x y : V} (hx : x ≠ 0)
    (hy : y ∉ ({0, x, 2 • x} : Finset V)) {d : V} (hd : d ≠ 0) :
    addDiffCount (twoParallelLines x y) (twoParallelLines x y) d =
      (if d = x ∨ d = 2 • x then 6 else 0) +
        (if d = y ∨ d = y + x ∨ d = y + 2 • x then 3 else 0) +
        (if d = -y ∨ d = -y + x ∨ d = -y + 2 • x then 3 else 0) := by
  let L₀ : Finset V := {0, x, 2 • x}
  have hshift : ({y, x + y, 2 • x + y} : Finset V) = L₀.image (· + y) := by ext w; simp [L₀]
  have hdiffL₀ : ∀ e : V, addDiffCount L₀ L₀ e = if e ∈ L₀ then 3 else 0 := by
    intro e
    split_ifs with he
    · rw [addDiffCount_eq_card_filter_sub, ← card_line3 hx]
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp; exact (mem_filter.mp hp).1 |> mem_product.mp |>.2
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂)
        rw [mem_filter] at hp₁ hp₂
        exact Prod.ext (sub_left_inj.mp (hp₁.2.trans hp₂.2.symm)) rfl
      · intro b hb
        exact ⟨(e + b, b), mem_filter.mpr ⟨mem_product.mpr ⟨line3_add_line3 he hb, hb⟩,
          add_sub_cancel_right e b⟩, rfl⟩
    · rw [addDiffCount_eq_card_filter_sub, card_eq_zero, filter_eq_empty_iff]
      rintro ⟨a, b⟩ hp heq
      rw [mem_product] at hp
      exact he (heq ▸ line3_sub_line3 hp.1 hp.2)
  rw [twoParallelLines_def, hshift, addDiffCount_union_left (hshift ▸ disjoint_line3_shift hy),
    addDiffCount_union_right (hshift ▸ disjoint_line3_shift hy),
    addDiffCount_union_right (hshift ▸ disjoint_line3_shift hy),
    addDiffCount_image_add_right, addDiffCount_image_add_left_shift,
    addDiffCount_image_add_right_shift, hdiffL₀ d, hdiffL₀ (d - y), hdiffL₀ (d + y)]
  have hd_iff : d ∈ L₀ ↔ d = x ∨ d = 2 • x := by
    simp only [L₀, mem_insert, mem_singleton, hd, false_or]
  have hdy_iff : d - y ∈ L₀ ↔ d = y ∨ d = y + x ∨ d = y + 2 • x := by
    simp only [L₀, mem_insert, mem_singleton, sub_eq_zero]
    exact or_congr_right (or_congr
      ⟨fun h ↦ (eq_add_of_sub_eq h).trans (add_comm _ _), fun h ↦ by rw [h, add_sub_cancel_left]⟩
      ⟨fun h ↦ (eq_add_of_sub_eq h).trans (add_comm _ _), fun h ↦ by rw [h, add_sub_cancel_left]⟩)
  have hdy'_iff : d + y ∈ L₀ ↔ d = -y ∨ d = -y + x ∨ d = -y + 2 • x := by
    simp only [L₀, mem_insert, mem_singleton, add_eq_zero_iff_eq_neg]
    exact or_congr_right (or_congr
      ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
      ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩)
  simp only [hd_iff, hdy_iff, hdy'_iff]
  by_cases h1 : d = x ∨ d = 2 • x <;> simp [h1] <;> omega

/-- When `[Fintype V]`, `Finset.twoParallelLines x y` coincides with
`Finset.twoCosetBlock (Submodule.span (ZMod 3) {x}).toAddSubgroup y`. -/
theorem twoParallelLines_eq_twoCosetBlock [Fintype V] (x y : V) :
    twoParallelLines x y =
      twoCosetBlock (Submodule.span (ZMod 3) {x}).toAddSubgroup y := by
  ext z
  rw [mem_twoParallelLines_iff, mem_twoCosetBlock_iff]
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton, ← mem_line3_iff_exists_smul,
    mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · left; left; rfl
    · left; right; left; rfl
    · left; right; right; rfl
    · right; left; simp
    · right; right; left; simp
    · right; right; right; simp
  · rintro ((rfl | rfl | rfl) | (h0 | hx | h2x))
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; exact eq_of_sub_eq_zero h0
    · right; right; right; right; left; exact eq_add_of_sub_eq hx
    · right; right; right; right; right; exact eq_add_of_sub_eq h2x

section TernaryFiniteSpace

variable [Fintype V]

/-- For any `g : V`, the translate `(twoParallelLines x y).image (· + g)` is the union of the
two disjoint parallel affine lines `affineLineFinset (ZMod 3) g x` and
`affineLineFinset (ZMod 3) (y + g) x` and belongs to `Finset.parallelLinePairUnions (ZMod 3) V`. -/
theorem twoParallelLines_mem_parallelLineUnions {x y : V} (hx : x ≠ 0)
    (hy : y ∉ ({0, x, 2 • x} : Finset V)) (g : V) :
    (twoParallelLines x y).image (· + g) =
      affineLineFinset (ZMod 3) g x ∪ affineLineFinset (ZMod 3) (y + g) x ∧
      Disjoint (affineLineFinset (ZMod 3) g x) (affineLineFinset (ZMod 3) (y + g) x) ∧
      (twoParallelLines x y).image (· + g) ∈ parallelLinePairUnions (ZMod 3) V := by
  have hline_img : ∀ a : V, (affineLineFinset (ZMod 3) a x).image (· + g) =
      affineLineFinset (ZMod 3) (a + g) x := fun a ↦ by
    ext z
    simp only [mem_image, mem_affineLineFinset_iff]
    exact ⟨fun ⟨a₀, ⟨t, ht⟩, hzg⟩ ↦ ⟨t, by rw [← hzg, ← ht]; abel⟩,
      fun ⟨t, ht⟩ ↦ ⟨a + t • x, ⟨t, rfl⟩, by rw [← ht]; abel⟩⟩
  have heq : (twoParallelLines x y).image (· + g) =
      affineLineFinset (ZMod 3) g x ∪ affineLineFinset (ZMod 3) (y + g) x := by
    rw [twoParallelLines_eq_union_affineLineFinset, image_union, hline_img 0, hline_img y, zero_add]
  have hne : affineLineFinset (ZMod 3) g x ≠ affineLineFinset (ZMod 3) (y + g) x := fun h ↦ hy <| by
    have hm := h ▸ mem_affineLineFinset_self (ZMod 3) (y + g) x
    rcases mem_affineLineFinset_iff.mp hm with ⟨t, ht⟩
    exact mem_line3_iff_exists_smul.mpr ⟨t, by
      calc t • x = (g + t • x) - g := (add_sub_cancel_left g _).symm
        _ = (y + g) - g := by rw [ht]
        _ = y := add_sub_cancel_right y g⟩
  have hdisj := (eq_or_disjoint_affineLineFinset (ZMod 3) (a₁ := g) (a₂ := y + g)
    (v := x)).resolve_left hne
  have hmem : (twoParallelLines x y).image (· + g) ∈ parallelLinePairUnions (ZMod 3) V := by
    rw [heq, mem_parallelLinePairUnions_iff]
    exact ⟨{affineLineFinset (ZMod 3) g x, affineLineFinset (ZMod 3) (y + g) x},
      mem_unorderedParallelLinePairs_iff.mpr ⟨card_pair hne, g, y + g, x, hx, rfl⟩,
      by simp [biUnion_insert]⟩
  exact ⟨heq, hdisj, hmem⟩

/-- When `x₂ ∉ {0, x₁, 2 • x₁}`, the developments of `Finset.twoParallelLines x₁ y₁` and
`Finset.twoParallelLines x₂ y₂` are disjoint. -/
theorem disjoint_differenceSetDevelopment_twoParallelLines {x₁ x₂ y₁ y₂ : V}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ∉ ({0, x₁, 2 • x₁} : Finset V))
    (hy₂ : y₂ ∉ ({0, x₂, 2 • x₂} : Finset V))
    (hx₁₂ : x₂ ∉ ({0, x₁, 2 • x₁} : Finset V)) :
    Disjoint (twoParallelLines x₁ y₁).differenceSetDevelopment
      (twoParallelLines x₂ y₂).differenceSetDevelopment := by
  rw [disjoint_left]
  intro β hβ₁ hβ₂
  rcases mem_differenceSetDevelopment_iff.mp hβ₁ with ⟨g₁, rfl⟩
  rcases mem_differenceSetDevelopment_iff.mp hβ₂ with ⟨g₂, hg₂⟩
  have hstab : ((twoParallelLines x₁ y₁).image (· + g₁)).addStabilizer =
      ((twoParallelLines x₂ y₂).image (· + g₂)).addStabilizer := by rw [hg₂]
  rw [addStabilizer_image_add_right, addStabilizer_image_add_right,
    addStabilizer_twoParallelLines hx₁ hy₁, addStabilizer_twoParallelLines hx₂ hy₂] at hstab
  apply hx₁₂
  rw [hstab]
  simp

end TernaryFiniteSpace

end TernaryParallelLinePairs

section Witnesses

/-- Positive `[Nontrivial]` witness: in `AG(2, 3)` (`Fin 2 → ZMod 3`), `Finset.affineLines` is a
strictly additive `(9, 3, 1)`-BIBD and `Finset.parallelLinePairUnions` is a strictly additive
`(9, 6, 5)`-BIBD whose indexed form is simple. -/
theorem zmod_three_affine_and_parallelPair_witness :
    Nontrivial (Fin 2 → ZMod 3) ∧
      (affineLines (ZMod 3) (Fin 2 → ZMod 3)).IsBIBD 9 3 1 ∧
      (affineLines (ZMod 3) (Fin 2 → ZMod 3)).IsStrictlyAdditiveDesign ∧
      (parallelLinePairUnions (ZMod 3) (Fin 2 → ZMod 3)).IsBIBD 9 6 5 ∧
      (parallelLinePairUnions (ZMod 3) (Fin 2 → ZMod 3)).IsStrictlyAdditiveDesign ∧
      BlockIncidence.IsSimple (BlockIncidence.parallelLinePairs (ZMod 3) (Fin 2 → ZMod 3)) := by
  have hdim : Module.finrank (ZMod 3) (Fin 2 → ZMod 3) = 2 := Module.finrank_fin_fun (ZMod 3)
  have hV9 : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hF3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨inferInstance, ?_, isStrictlyAdditiveDesign_affineLines (by rw [hF3]; decide), ?_,
    isStrictlyAdditiveDesign_parallelLinePairUnions,
    BlockIncidence.isSimple_parallelLinePairs hdim (by rw [hF3]; decide)⟩
  · simpa [hV9, hF3] using isBIBD_affineLines (F := ZMod 3) (V := Fin 2 → ZMod 3) (by omega)
  · simpa [hV9, hF3] using isBIBD_parallelLinePairUnions (F := ZMod 3) (V := Fin 2 → ZMod 3) hdim
      (by rw [hF3]; decide)

/-- Negative `[Nontrivial]` witness: `AG(2, 2)` (`Fin 2 → ZMod 2`) affine lines form a
`(4, 2, 1)`-BIBD that is neither additive nor strictly additive. -/
theorem not_isAdditiveDesign_affineLines_zmod_two :
    Nontrivial (Fin 2 → ZMod 2) ∧
      (affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsBIBD 4 2 1 ∧
      ¬ (affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsAdditiveDesign ∧
      ¬ (affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsStrictlyAdditiveDesign := by
  have hdim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  have hV4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hF2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨inferInstance, ?_,
    not_isAdditiveDesign_affineLines_of_card_eq_two hF2 (by omega),
    not_isStrictlyAdditiveDesign_affineLines_of_card_eq_two hF2 (by omega)⟩
  simpa [hV4, hF2] using isBIBD_affineLines (F := ZMod 2) (V := Fin 2 → ZMod 2) (by omega)

/-- Negative `[Nontrivial]` witness: in `AG(3, 2)` (`Fin 3 → ZMod 2`), two disjoint skew lines
need not sum to `0`. -/
theorem skewLines_nonzero_sum_zmod_two :
    ∃ L₁ L₂ : Finset (Fin 3 → ZMod 2),
      L₁ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) ∧
      L₂ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) ∧
      Disjoint L₁ L₂ ∧ (∑ x ∈ L₁ ∪ L₂, x) ≠ 0 := by
  let L₁ := affineLineFinset (ZMod 2) (![0, 0, 0] : Fin 3 → ZMod 2) ![1, 0, 0]
  let L₂ := affineLineFinset (ZMod 2) (![0, 1, 0] : Fin 3 → ZMod 2) ![0, 0, 1]
  refine ⟨L₁, L₂, mem_affineLines_iff.mpr ⟨_, _, by decide, rfl⟩,
    mem_affineLines_iff.mpr ⟨_, _, by decide, rfl⟩, ?_, ?_⟩
  · decide
  · decide

/-- Separating `[Nontrivial]` witness in `AG(2, 2)`: the indexed family
`BlockIncidence.parallelLinePairs` is a non-simple `(4, 4, 3)`-BIBD, whereas the set family
`Finset.parallelLinePairUnions` collapses to `{Finset.univ}` (`card = 1`, `(4, 4, 1)`-BIBD,
not `(4, 4, 3)`). -/
theorem parallelLinePairUnions_zmod_two_witness :
    Nontrivial (Fin 2 → ZMod 2) ∧
      BlockIncidence.IsBIBD (BlockIncidence.parallelLinePairs (ZMod 2) (Fin 2 → ZMod 2)) 4 4 3 ∧
      ¬ BlockIncidence.IsSimple (BlockIncidence.parallelLinePairs (ZMod 2) (Fin 2 → ZMod 2)) ∧
      #(parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)) = 1 ∧
      (parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)).IsBIBD 4 4 1 ∧
      ¬ (parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)).IsBIBD 4 4 3 := by
  have hdim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  have hV4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hF2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hprops := parallelLinePairUnions_props_of_card_eq_two (F := ZMod 2) (V := Fin 2 → ZMod 2)
    hdim hF2
  refine ⟨inferInstance, ?_,
    BlockIncidence.not_isSimple_parallelLinePairs_of_card_eq_two hdim hF2, hprops⟩
  simpa [hV4, hF2] using BlockIncidence.isBIBD_parallelLinePairs (F := ZMod 2)
    (V := Fin 2 → ZMod 2) hdim

/-- Concrete `[Nontrivial]` witness for `Finset.twoParallelLines` on `Fin 2 → ZMod 3`. -/
theorem twoParallelLines_zmod_three_witness :
    #(twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1]) = 6 ∧
      (∑ z ∈ twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1], z) = 0 ∧
      #(twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1]).addStabilizer = 3 ∧
      addDiffCount (twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1])
        (twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1]) ![1, 0] = 6 ∧
      addDiffCount (twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1])
        (twoParallelLines (![1, 0] : Fin 2 → ZMod 3) ![0, 1]) ![0, 1] = 3 := by
  let x : Fin 2 → ZMod 3 := ![1, 0]
  let y : Fin 2 → ZMod 3 := ![0, 1]
  have hx : x ≠ 0 := by decide
  have hy : y ∉ ({0, x, 2 • x} : Finset (Fin 2 → ZMod 3)) := by decide
  have hy0 : y ≠ 0 := by decide
  refine ⟨card_twoParallelLines hx hy, sum_twoParallelLines hx hy,
    card_addStabilizer_twoParallelLines hx hy, ?_, ?_⟩
  · rw [addDiffCount_twoParallelLines hx hy hx]; decide
  · rw [addDiffCount_twoParallelLines hx hy hy0]; decide

end Witnesses

end Finset
