module

public import PaperLib.SetTheory.Descriptive.CantorEngelking

/-!
# Gaps, Bridges, and Newhouse Thickness of Linear Cantor Sets

Foundational theory of gaps, bounded gaps, stopping sets, bridges, local thickness, and Newhouse
thickness $\tau(K)$ for nonempty compact subsets and Cantor sets $K \subset \mathbb{R}$:

1. **Cantor set helpers & witnesses**: `PaperLib.Descriptive.IsCantorSet` boundedness/extremal API,
   `PaperLib.Descriptive.isCantorSet_cantorSet`, affine/reflection/translation invariance,
   `cantorSet` gap witnesses, and affine `sInf`/`sSup` formulas.
2. **Gaps, bounded gaps, bridges, and thickness**: `IsCantorGap`, `BoundedGap`, endpoint predicates,
   `rightStoppingSet`, `rightBridgeEndpoint`, `rightBridge`, `leftStoppingSet`,
   `leftBridgeEndpoint`, `leftBridge`, `bridge`, `localThickness`, and `thickness`.
3. **Classification, large-gap finiteness, Cantor density, and affine invariance**: component
   classification of $\mathbb{R} \setminus K$, finiteness of gaps $\ge \eta > 0$, stopping-set
   attainment and interior gap-length bounds, Cantor endpoint exclusivity and positivity, and
   invariance under nondegenerate affine maps and reflection.
4. **Gap-bounded clopen interval sections**: Cantor structure, gap characterization, bridge and
   local thickness preservation, and $\tau(K) \le \tau(K \cap [c, d])$.

Formalized under standard Lean axioms.

## Main declarations

- Cantor helpers & witnesses: `PaperLib.Descriptive.IsCantorSet.bddBelow`,
  `PaperLib.Descriptive.IsCantorSet.bddAbove`, `PaperLib.Descriptive.IsCantorSet.csInf_mem`,
  `PaperLib.Descriptive.IsCantorSet.csSup_mem`, `PaperLib.Descriptive.IsCantorSet.csInf_lt_csSup`,
  `PaperLib.Descriptive.IsCantorSet.subset_Icc_csInf_csSup`,
  `PaperLib.Descriptive.isCantorSet_cantorSet`, `PaperLib.Dynamics.isCantorSet_affine_image_iff`,
  `PaperLib.Dynamics.isCantorSet_neg_image_iff`,
  `PaperLib.Dynamics.isCantorSet_add_const_image_iff`,
  `PaperLib.Dynamics.isCantorSet_smul_image_iff`, `PaperLib.Dynamics.one_mem_cantorSet`,
  `PaperLib.Dynamics.third_mem_cantorSet`, `PaperLib.Dynamics.two_thirds_mem_cantorSet`,
  `PaperLib.Dynamics.csInf_cantorSet`, `PaperLib.Dynamics.csSup_cantorSet`,
  `PaperLib.Dynamics.sInf_affine_image_of_pos`, `PaperLib.Dynamics.sSup_affine_image_of_pos`,
  `PaperLib.Dynamics.sInf_affine_image_of_neg`, `PaperLib.Dynamics.sSup_affine_image_of_neg`,
  `PaperLib.Dynamics.sInf_neg_image`, `PaperLib.Dynamics.sSup_neg_image`.
- Definitions (`def:nt-basic-bounded-gap-bridge`): `PaperLib.Dynamics.IsCantorGap`,
  `PaperLib.Dynamics.BoundedGap`, `PaperLib.Dynamics.boundedGap_cantorSet_third_two_thirds`,
  `PaperLib.Dynamics.not_boundedGap_cantorSet_zero_one`, `PaperLib.Dynamics.IsLeftGapEndpoint`,
  `PaperLib.Dynamics.IsRightGapEndpoint`, `PaperLib.Dynamics.IsBoundedGapEndpoint`,
  `PaperLib.Dynamics.rightStoppingSet`, `PaperLib.Dynamics.rightBridgeEndpoint`,
  `PaperLib.Dynamics.rightBridge`, `PaperLib.Dynamics.leftStoppingSet`,
  `PaperLib.Dynamics.leftBridgeEndpoint`, `PaperLib.Dynamics.leftBridge`,
  `PaperLib.Dynamics.bridge`, `PaperLib.Dynamics.localThickness`, `PaperLib.Dynamics.thickness`.
- Proposition `prop:nt-basic-gap-density`:
  `PaperLib.Dynamics.exists_boundedGap_mem_of_mem_Ioo_sdiff`,
  `PaperLib.Dynamics.existsUnique_boundedGap_mem_of_mem_Ioo_sdiff`,
  `PaperLib.Dynamics.connectedComponentIn_compl_eq_Ioo_of_boundedGap`,
  `PaperLib.Dynamics.connectedComponentIn_compl_eq_Iio_of_lt_sInf`,
  `PaperLib.Dynamics.connectedComponentIn_compl_eq_Ioi_of_sSup_lt`,
  `PaperLib.Dynamics.isCantorGap_iff_of_isCompact_nonempty`,
  `PaperLib.Dynamics.finite_boundedGap_gt`, `PaperLib.Dynamics.finite_boundedGap_ge`,
  `PaperLib.Dynamics.gap_length_lt_of_lt_rightBridgeEndpoint`,
  `PaperLib.Dynamics.gap_length_lt_of_leftBridgeEndpoint_lt`,
  `PaperLib.Dynamics.exists_isCompact_boundedGap_lt_rightBridgeEndpoint_ge`,
  `PaperLib.Dynamics.exists_boundedGap_subset_Icc_of_lt`,
  `PaperLib.Dynamics.exists_boundedGap_subset_Ioo_of_lt`,
  `PaperLib.Dynamics.exists_boundedGap_of_isCantorSet`,
  `PaperLib.Dynamics.not_isBoundedGapEndpoint_csInf`,
  `PaperLib.Dynamics.not_isBoundedGapEndpoint_csSup`,
  `PaperLib.Dynamics.not_isLeftGapEndpoint_and_isRightGapEndpoint`,
  `PaperLib.Dynamics.localThickness_pos`, `PaperLib.Dynamics.thickness_nonneg`,
  `PaperLib.Dynamics.thickness_le_localThickness`, `PaperLib.Dynamics.le_thickness_iff`,
  `PaperLib.Dynamics.exists_localThickness_lt_of_thickness_lt`,
  `PaperLib.Dynamics.thickness_affine_image_of_pos`, `PaperLib.Dynamics.thickness_neg_image`,
  `PaperLib.Dynamics.thickness_affine_image`, `PaperLib.Dynamics.thickness_smul_image`,
  `PaperLib.Dynamics.thickness_add_const_image`.
- Proposition `prop:nt-basic-clopen-section-thickness`:
  `PaperLib.Dynamics.isCantorSet_inter_Icc_of_gap_bounded`,
  `PaperLib.Dynamics.csInf_inter_Icc_eq`, `PaperLib.Dynamics.csSup_inter_Icc_eq`,
  `PaperLib.Dynamics.boundedGap_inter_Icc_iff_of_gap_bounded`,
  `PaperLib.Dynamics.rightBridgeEndpoint_inter_Icc_eq`,
  `PaperLib.Dynamics.leftBridgeEndpoint_inter_Icc_eq`, `PaperLib.Dynamics.bridge_inter_Icc_eq`,
  `PaperLib.Dynamics.localThickness_inter_Icc_eq`,
  `PaperLib.Dynamics.thickness_le_thickness_inter_Icc`.
-/

public section

open Filter Set Topology

/-! ### Section 1: Cantor Set Helpers on `ℝ`, Ternary Witnesses, and Affine `sInf`/`sSup` -/

namespace PaperLib.Descriptive

open _root_.Descriptive

/-- A Cantor subset of `ℝ` is bounded below. -/
theorem IsCantorSet.bddBelow {K : Set ℝ} (hK : IsCantorSet K) :
    BddBelow K := hK.isCompact.bddBelow
/-- A Cantor subset of `ℝ` is bounded above. -/
theorem IsCantorSet.bddAbove {K : Set ℝ} (hK : IsCantorSet K) :
    BddAbove K := hK.isCompact.bddAbove
/-- The infimum of a Cantor subset of `ℝ` belongs to the set. -/
theorem IsCantorSet.csInf_mem {K : Set ℝ} (hK : IsCantorSet K) :
    sInf K ∈ K := hK.isCompact.sInf_mem hK.nonempty
/-- The supremum of a Cantor subset of `ℝ` belongs to the set. -/
theorem IsCantorSet.csSup_mem {K : Set ℝ} (hK : IsCantorSet K) :
    sSup K ∈ K := hK.isCompact.sSup_mem hK.nonempty

/-- Every Cantor subset of `ℝ` satisfies `sInf K < sSup K`. -/
theorem IsCantorSet.csInf_lt_csSup {K : Set ℝ} (hK : IsCantorSet K) : sInf K < sSup K := by
  refine lt_of_le_of_ne (csInf_le (IsCantorSet.bddBelow hK) (IsCantorSet.csSup_mem hK)) fun heq ↦
    not_isCantorSet_singleton (sInf K) ?_
  have hsub : K = {sInf K} := Subset.antisymm
    (fun x hx ↦ mem_singleton_iff.mpr
      (le_antisymm (heq ▸ le_csSup (IsCantorSet.bddAbove hK) hx)
        (csInf_le (IsCantorSet.bddBelow hK) hx)))
    (singleton_subset_iff.mpr (IsCantorSet.csInf_mem hK))
  rwa [← hsub]

/-- Every Cantor subset of `ℝ` is contained in `[sInf K, sSup K]`. -/
theorem IsCantorSet.subset_Icc_csInf_csSup {K : Set ℝ} (hK : IsCantorSet K) :
    K ⊆ Set.Icc (sInf K) (sSup K) :=
  fun _ hx ↦ ⟨csInf_le (IsCantorSet.bddBelow hK) hx, le_csSup (IsCantorSet.bddAbove hK) hx⟩

/-- The classical middle-thirds Cantor set `cantorSet` is a Cantor set in `ℝ`. -/
theorem isCantorSet_cantorSet : IsCantorSet cantorSet :=
  isCantorSet_of_homeomorph_cantorSpace ⟨cantorSetHomeomorphNatToBool⟩

end PaperLib.Descriptive

namespace PaperLib.Dynamics

section CantorHelpers

/-- A nondegenerate affine map `x ↦ c * x + d` (`c ≠ 0`) preserves `Descriptive.IsCantorSet`. -/
theorem isCantorSet_affine_image_iff {K : Set ℝ} {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    Descriptive.IsCantorSet ((fun x ↦ c * x + d) '' K) ↔ Descriptive.IsCantorSet K :=
  ((Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addRight d)).isCantorSet_image_iff

/-- Reflection `x ↦ -x` preserves `Descriptive.IsCantorSet`. -/
theorem isCantorSet_neg_image_iff {K : Set ℝ} :
    Descriptive.IsCantorSet (Neg.neg '' K) ↔ Descriptive.IsCantorSet K :=
  (Homeomorph.neg ℝ).isCantorSet_image_iff

/-- Translation `x ↦ x + d` preserves `Descriptive.IsCantorSet`. -/
theorem isCantorSet_add_const_image_iff {K : Set ℝ} (d : ℝ) :
    Descriptive.IsCantorSet ((fun x ↦ x + d) '' K) ↔ Descriptive.IsCantorSet K :=
  (Homeomorph.addRight d).isCantorSet_image_iff

/-- Nonzero scalar multiplication `(c • ·)` preserves `Descriptive.IsCantorSet`. -/
theorem isCantorSet_smul_image_iff {K : Set ℝ} {c : ℝ} (hc : c ≠ 0) :
    Descriptive.IsCantorSet ((c • ·) '' K) ↔ Descriptive.IsCantorSet K := by
  simpa [smul_eq_mul] using isCantorSet_affine_image_iff (K := K) hc 0

private lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp [preCantorSet]
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- `1` belongs to `cantorSet`. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := Set.mem_iInter.mpr one_mem_preCantorSet
/-- `1 / 3` belongs to `cantorSet`. -/
theorem third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet := Set.mem_iInter.mpr fun n ↦ by
  cases n with
  | zero => simp [preCantorSet]; norm_num
  | succ n => exact Or.inl ⟨1, one_mem_preCantorSet n, by norm_num⟩
/-- `2 / 3` belongs to `cantorSet`. -/
theorem two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := Set.mem_iInter.mpr fun n ↦ by
  cases n with
  | zero => simp [preCantorSet]; norm_num
  | succ n => exact Or.inr ⟨0, zero_mem_preCantorSet n, by norm_num⟩
/-- `sInf cantorSet = 0`. -/
theorem csInf_cantorSet : sInf cantorSet = 0 :=
  IsLeast.csInf_eq ⟨zero_mem_cantorSet, fun _ hx ↦ (cantorSet_subset_unitInterval hx).1⟩
/-- `sSup cantorSet = 1`. -/
theorem csSup_cantorSet : sSup cantorSet = 1 :=
  IsGreatest.csSup_eq ⟨one_mem_cantorSet, fun _ hx ↦ (cantorSet_subset_unitInterval hx).2⟩

/-- For nonempty compact `K ⊆ ℝ` and `c > 0`, `sInf ((c * · + d) '' K) = c * sInf K + d`. -/
theorem sInf_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : sInf ((fun x ↦ c * x + d) '' K) = c * sInf K + d :=
  IsLeast.csInf_eq ⟨⟨sInf K, hK.sInf_mem hne, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (csInf_le hK.bddBelow hx) hc.le]⟩

/-- For nonempty compact `K ⊆ ℝ` and `c > 0`, `sSup ((c * · + d) '' K) = c * sSup K + d`. -/
theorem sSup_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : sSup ((fun x ↦ c * x + d) '' K) = c * sSup K + d :=
  IsGreatest.csSup_eq ⟨⟨sSup K, hK.sSup_mem hne, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (le_csSup hK.bddAbove hx) hc.le]⟩

/-- For nonempty compact `K ⊆ ℝ` and `c < 0`, `sInf ((c * · + d) '' K) = c * sSup K + d`. -/
theorem sInf_affine_image_of_neg {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) {c : ℝ}
    (hc : c < 0) (d : ℝ) : sInf ((fun x ↦ c * x + d) '' K) = c * sSup K + d :=
  IsLeast.csInf_eq ⟨⟨sSup K, hK.sSup_mem hne, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonpos_left (le_csSup hK.bddAbove hx) hc.le]⟩

/-- For nonempty compact `K ⊆ ℝ` and `c < 0`, `sSup ((c * · + d) '' K) = c * sInf K + d`. -/
theorem sSup_affine_image_of_neg {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) {c : ℝ}
    (hc : c < 0) (d : ℝ) : sSup ((fun x ↦ c * x + d) '' K) = c * sInf K + d :=
  IsGreatest.csSup_eq ⟨⟨sInf K, hK.sInf_mem hne, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonpos_left (csInf_le hK.bddBelow hx) hc.le]⟩

/-- For nonempty compact `K ⊆ ℝ`, `sInf (Neg.neg '' K) = -sSup K`. -/
theorem sInf_neg_image {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    sInf (Neg.neg '' K) = -sSup K :=
  IsLeast.csInf_eq ⟨⟨sSup K, hK.sSup_mem hne, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (le_csSup hK.bddAbove hx)⟩

/-- For nonempty compact `K ⊆ ℝ`, `sSup (Neg.neg '' K) = -sInf K`. -/
theorem sSup_neg_image {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    sSup (Neg.neg '' K) = -sInf K :=
  IsGreatest.csSup_eq ⟨⟨sInf K, hK.sInf_mem hne, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (csInf_le hK.bddBelow hx)⟩

end CantorHelpers

/-! ### Section 2: Gaps, Bounded Gaps, Endpoints, Bridges, and Thickness Definitions -/

section Definitions

/-- A **gap** of `K ⊆ ℝ` is a connected component of `Kᶜ`. -/
def IsCantorGap (K U : Set ℝ) : Prop := ∃ x ∈ Kᶜ, U = connectedComponentIn Kᶜ x
lemma isCantorGap_def (K U : Set ℝ) : IsCantorGap K U = (∃ x ∈ Kᶜ, U = connectedComponentIn Kᶜ x) :=
  by rfl
@[grind =] theorem isCantorGap_iff {K U : Set ℝ} :
    IsCantorGap K U ↔ ∃ x ∈ Kᶜ, U = connectedComponentIn Kᶜ x := Iff.rfl

/-- `(a, b)` defines a **bounded gap** of `K ⊆ ℝ` if `a < b`, `a ∈ K`, `b ∈ K`, and
`Disjoint (Set.Ioo a b) K`. -/
def BoundedGap (K : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ a ∈ K ∧ b ∈ K ∧ Disjoint (Set.Ioo a b) K
lemma boundedGap_def (K : Set ℝ) (a b : ℝ) :
    BoundedGap K a b = (a < b ∧ a ∈ K ∧ b ∈ K ∧ Disjoint (Set.Ioo a b) K) := by rfl
@[grind =] theorem boundedGap_iff {K : Set ℝ} {a b : ℝ} :
    BoundedGap K a b ↔ a < b ∧ a ∈ K ∧ b ∈ K ∧ Disjoint (Set.Ioo a b) K := Iff.rfl

namespace BoundedGap
variable {K : Set ℝ} {a b a₁ b₁ a₂ b₂ : ℝ}
lemma lt (h : BoundedGap K a b) : a < b := h.1
lemma left_mem (h : BoundedGap K a b) : a ∈ K := h.2.1
lemma right_mem (h : BoundedGap K a b) : b ∈ K := h.2.2.1
lemma disjoint (h : BoundedGap K a b) : Disjoint (Set.Ioo a b) K := h.2.2.2
lemma sub_pos (h : BoundedGap K a b) : 0 < b - a := _root_.sub_pos.mpr h.1
lemma notMem_of_mem (h : BoundedGap K a b) {x : ℝ} (hx : x ∈ Set.Ioo a b) : x ∉ K :=
  Set.disjoint_left.mp h.disjoint hx
lemma Ioo_subset_compl (h : BoundedGap K a b) : Set.Ioo a b ⊆ Kᶜ := h.disjoint.subset_compl_right

/-- Two bounded gaps of `K` that share a point must coincide. -/
theorem eq_of_mem_inter (h₁ : BoundedGap K a₁ b₁) (h₂ : BoundedGap K a₂ b₂) {x : ℝ}
    (hx₁ : x ∈ Set.Ioo a₁ b₁) (hx₂ : x ∈ Set.Ioo a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd h₂.left_mem (h₁.notMem_of_mem ⟨hlt, hx₂.1.trans hx₁.2⟩)
    · rfl
    · exact absurd h₁.left_mem (h₂.notMem_of_mem ⟨hgt, hx₁.1.trans hx₂.2⟩)
  · rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · exact absurd h₁.right_mem (h₂.notMem_of_mem ⟨hx₂.1.trans hx₁.2, hlt⟩)
    · rfl
    · exact absurd h₂.right_mem (h₁.notMem_of_mem ⟨hx₁.1.trans hx₂.2, hgt⟩)

/-- Distinct bounded gaps of `K` have disjoint open intervals. -/
theorem disjoint_of_ne (h₁ : BoundedGap K a₁ b₁) (h₂ : BoundedGap K a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    let ⟨ha, hb⟩ := h₁.eq_of_mem_inter h₂ hx₁ hx₂; hne (Prod.ext ha hb)

/-- Two bounded gaps with the same right endpoint have the same left endpoint. -/
theorem eq_left_of_right_eq (h₁ : BoundedGap K a₁ b) (h₂ : BoundedGap K a₂ b) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact absurd h₂.left_mem (h₁.notMem_of_mem ⟨hlt, h₂.lt⟩)
  · rfl
  · exact absurd h₁.left_mem (h₂.notMem_of_mem ⟨hgt, h₁.lt⟩)

/-- Two bounded gaps with the same left endpoint have the same right endpoint. -/
theorem eq_right_of_left_eq (h₁ : BoundedGap K a b₁) (h₂ : BoundedGap K a b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd h₁.right_mem (h₂.notMem_of_mem ⟨h₁.lt, hlt⟩)
  · rfl
  · exact absurd h₂.right_mem (h₁.notMem_of_mem ⟨h₂.lt, hgt⟩)
end BoundedGap

/-- Positive witness: `(1 / 3, 2 / 3)` is a bounded gap of `cantorSet`. -/
theorem boundedGap_cantorSet_third_two_thirds : BoundedGap cantorSet (1 / 3) (2 / 3) := by
  refine ⟨by norm_num, third_mem_cantorSet, two_thirds_mem_cantorSet,
    Set.disjoint_left.mpr fun x hx hxK ↦ ?_⟩
  rcases Set.mem_iInter.mp hxK 1 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · linarith [(preCantorSet_subset_unitInterval hy).2, hx.1]
  · linarith [(preCantorSet_subset_unitInterval hy).1, hx.2]

/-- Negative witness: `(0, 1)` is not a bounded gap of `cantorSet` (witnessed by `1 / 4`). -/
theorem not_boundedGap_cantorSet_zero_one : ¬ BoundedGap cantorSet 0 1 := fun h ↦
  h.notMem_of_mem (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1) quarter_mem_cantorSet

/-- `u` is a **left gap endpoint** of `K` if `(u, b)` is a bounded gap of `K` for some `b`. -/
@[expose] def IsLeftGapEndpoint (K : Set ℝ) (u : ℝ) : Prop := ∃ b : ℝ, BoundedGap K u b
lemma isLeftGapEndpoint_def (K : Set ℝ) (u : ℝ) :
    IsLeftGapEndpoint K u = (∃ b : ℝ, BoundedGap K u b) := by rfl
@[grind =] theorem isLeftGapEndpoint_iff {K : Set ℝ} {u : ℝ} :
    IsLeftGapEndpoint K u ↔ ∃ b : ℝ, BoundedGap K u b := Iff.rfl
lemma IsLeftGapEndpoint.mem {K : Set ℝ} {u : ℝ} (h : IsLeftGapEndpoint K u) : u ∈ K :=
  let ⟨_, hb⟩ := h; hb.left_mem

/-- `u` is a **right gap endpoint** of `K` if `(a, u)` is a bounded gap of `K` for some `a`. -/
@[expose] def IsRightGapEndpoint (K : Set ℝ) (u : ℝ) : Prop := ∃ a : ℝ, BoundedGap K a u
lemma isRightGapEndpoint_def (K : Set ℝ) (u : ℝ) :
    IsRightGapEndpoint K u = (∃ a : ℝ, BoundedGap K a u) := by rfl
@[grind =] theorem isRightGapEndpoint_iff {K : Set ℝ} {u : ℝ} :
    IsRightGapEndpoint K u ↔ ∃ a : ℝ, BoundedGap K a u := Iff.rfl
lemma IsRightGapEndpoint.mem {K : Set ℝ} {u : ℝ} (h : IsRightGapEndpoint K u) : u ∈ K :=
  let ⟨_, ha⟩ := h; ha.right_mem

/-- `u` is a **bounded-gap endpoint** of `K` if it is a left or right gap endpoint of `K`. -/
def IsBoundedGapEndpoint (K : Set ℝ) (u : ℝ) : Prop :=
  IsLeftGapEndpoint K u ∨ IsRightGapEndpoint K u
lemma isBoundedGapEndpoint_def (K : Set ℝ) (u : ℝ) :
    IsBoundedGapEndpoint K u = (IsLeftGapEndpoint K u ∨ IsRightGapEndpoint K u) := by rfl
@[simp, grind =] theorem isBoundedGapEndpoint_iff {K : Set ℝ} {u : ℝ} :
    IsBoundedGapEndpoint K u ↔ IsLeftGapEndpoint K u ∨ IsRightGapEndpoint K u := Iff.rfl
lemma IsBoundedGapEndpoint.mem {K : Set ℝ} {u : ℝ} (h : IsBoundedGapEndpoint K u) : u ∈ K :=
  h.elim (·.mem) (·.mem)

/-- The **right stopping set** $S_{\ge}^+(K, u, L)$ at threshold $L$. -/
noncomputable def rightStoppingSet (K : Set ℝ) (u L : ℝ) : Set ℝ :=
  insert (sSup K) {a : ℝ | u < a ∧ ∃ b : ℝ, BoundedGap K a b ∧ L ≤ b - a}
lemma rightStoppingSet_def (K : Set ℝ) (u L : ℝ) :
    rightStoppingSet K u L =
      insert (sSup K) {a : ℝ | u < a ∧ ∃ b : ℝ, BoundedGap K a b ∧ L ≤ b - a} := by rfl
@[grind =] theorem mem_rightStoppingSet_iff {K : Set ℝ} {u L x : ℝ} :
    x ∈ rightStoppingSet K u L ↔
      x = sSup K ∨ (u < x ∧ ∃ b : ℝ, BoundedGap K x b ∧ L ≤ b - x) := Iff.rfl

/-- The **right bridge endpoint** $e_{\ge}^+(K, u, L) := \inf S_{\ge}^+(K, u, L)$. -/
noncomputable def rightBridgeEndpoint (K : Set ℝ) (u L : ℝ) : ℝ := sInf (rightStoppingSet K u L)
lemma rightBridgeEndpoint_def (K : Set ℝ) (u L : ℝ) :
    rightBridgeEndpoint K u L = sInf (rightStoppingSet K u L) := by rfl

/-- The **right bridge** $B_{\ge}^+(K, u, L) := (u, e_{\ge}^+(K, u, L))$. -/
noncomputable def rightBridge (K : Set ℝ) (u L : ℝ) : Set ℝ :=
  Set.Ioo u (rightBridgeEndpoint K u L)
lemma rightBridge_def (K : Set ℝ) (u L : ℝ) :
    rightBridge K u L = Set.Ioo u (rightBridgeEndpoint K u L) := by rfl
@[simp, grind =] theorem mem_rightBridge_iff {K : Set ℝ} {u L x : ℝ} :
    x ∈ rightBridge K u L ↔ u < x ∧ x < rightBridgeEndpoint K u L := Iff.rfl

/-- The **left stopping set** $S_{\ge}^-(K, u, L)$ at threshold $L$. -/
noncomputable def leftStoppingSet (K : Set ℝ) (u L : ℝ) : Set ℝ :=
  insert (sInf K) {b : ℝ | b < u ∧ ∃ a : ℝ, BoundedGap K a b ∧ L ≤ b - a}
lemma leftStoppingSet_def (K : Set ℝ) (u L : ℝ) :
    leftStoppingSet K u L =
      insert (sInf K) {b : ℝ | b < u ∧ ∃ a : ℝ, BoundedGap K a b ∧ L ≤ b - a} := by rfl
@[grind =] theorem mem_leftStoppingSet_iff {K : Set ℝ} {u L x : ℝ} :
    x ∈ leftStoppingSet K u L ↔
      x = sInf K ∨ (x < u ∧ ∃ a : ℝ, BoundedGap K a x ∧ L ≤ x - a) := Iff.rfl

/-- The **left bridge endpoint** $e_{\ge}^-(K, u, L) := \sup S_{\ge}^-(K, u, L)$. -/
noncomputable def leftBridgeEndpoint (K : Set ℝ) (u L : ℝ) : ℝ := sSup (leftStoppingSet K u L)
lemma leftBridgeEndpoint_def (K : Set ℝ) (u L : ℝ) :
    leftBridgeEndpoint K u L = sSup (leftStoppingSet K u L) := by rfl

/-- The **left bridge** $B_{\ge}^-(K, u, L) := (e_{\ge}^-(K, u, L), u)$. -/
noncomputable def leftBridge (K : Set ℝ) (u L : ℝ) : Set ℝ :=
  Set.Ioo (leftBridgeEndpoint K u L) u
lemma leftBridge_def (K : Set ℝ) (u L : ℝ) :
    leftBridge K u L = Set.Ioo (leftBridgeEndpoint K u L) u := by rfl
@[simp, grind =] theorem mem_leftBridge_iff {K : Set ℝ} {u L x : ℝ} :
    x ∈ leftBridge K u L ↔ leftBridgeEndpoint K u L < x ∧ x < u := Iff.rfl

/-- The **bridge** $B(K, u)$, choosing right-gap endpoints first, then left-gap endpoints, else `∅`.
-/
noncomputable def bridge (K : Set ℝ) (u : ℝ) : Set ℝ :=
  @dite (Set ℝ) (IsRightGapEndpoint K u) (Classical.propDecidable _)
    (fun hR ↦ rightBridge K u (u - hR.choose))
    (fun _ ↦ @dite (Set ℝ) (IsLeftGapEndpoint K u) (Classical.propDecidable _)
      (fun hL ↦ leftBridge K u (hL.choose - u)) (fun _ ↦ ∅))
lemma bridge_def (K : Set ℝ) (u : ℝ) :
    bridge K u = @dite (Set ℝ) (IsRightGapEndpoint K u) (Classical.propDecidable _)
      (fun hR ↦ rightBridge K u (u - hR.choose))
      (fun _ ↦ @dite (Set ℝ) (IsLeftGapEndpoint K u) (Classical.propDecidable _)
        (fun hL ↦ leftBridge K u (hL.choose - u)) (fun _ ↦ ∅)) := by rfl

/-- The **local thickness** $\tau(K, u)$, choosing right-gap endpoints first, then left-gap
endpoints, else `0`. -/
noncomputable def localThickness (K : Set ℝ) (u : ℝ) : ℝ :=
  @dite ℝ (IsRightGapEndpoint K u) (Classical.propDecidable _)
    (fun hR ↦ (rightBridgeEndpoint K u (u - hR.choose) - u) / (u - hR.choose))
    (fun _ ↦ @dite ℝ (IsLeftGapEndpoint K u) (Classical.propDecidable _)
      (fun hL ↦ (u - leftBridgeEndpoint K u (hL.choose - u)) / (hL.choose - u)) (fun _ ↦ 0))
lemma localThickness_def (K : Set ℝ) (u : ℝ) :
    localThickness K u = @dite ℝ (IsRightGapEndpoint K u) (Classical.propDecidable _)
      (fun hR ↦ (rightBridgeEndpoint K u (u - hR.choose) - u) / (u - hR.choose))
      (fun _ ↦ @dite ℝ (IsLeftGapEndpoint K u) (Classical.propDecidable _)
        (fun hL ↦ (u - leftBridgeEndpoint K u (hL.choose - u)) / (hL.choose - u))
        (fun _ ↦ 0)) := by rfl

/-- Evaluation of `bridge` at the right endpoint of a bounded gap `(a, b)`. -/
theorem bridge_of_boundedGap_right {K : Set ℝ} {a b : ℝ} (h : BoundedGap K a b) :
    bridge K b = rightBridge K b (b - a) := by
  have hR : IsRightGapEndpoint K b := ⟨a, h⟩
  rw [bridge_def]; split_ifs
  rw [hR.choose_spec.eq_left_of_right_eq h]

/-- Evaluation of `localThickness` at the right endpoint of a bounded gap `(a, b)`. -/
theorem localThickness_of_boundedGap_right {K : Set ℝ} {a b : ℝ} (h : BoundedGap K a b) :
    localThickness K b = (rightBridgeEndpoint K b (b - a) - b) / (b - a) := by
  have hR : IsRightGapEndpoint K b := ⟨a, h⟩
  rw [localThickness_def]; split_ifs
  rw [hR.choose_spec.eq_left_of_right_eq h]

/-- Evaluation of `bridge` at a left gap endpoint `a` that is not also a right gap endpoint. -/
theorem bridge_of_boundedGap_left {K : Set ℝ} {a b : ℝ} (h : BoundedGap K a b)
    (hnR : ¬ IsRightGapEndpoint K a) : bridge K a = leftBridge K a (b - a) := by
  have hL : IsLeftGapEndpoint K a := ⟨b, h⟩
  rw [bridge_def]; split_ifs
  rw [hL.choose_spec.eq_right_of_left_eq h]

/-- Evaluation of `localThickness` at a left gap endpoint `a` not also a right gap endpoint. -/
theorem localThickness_of_boundedGap_left {K : Set ℝ} {a b : ℝ} (h : BoundedGap K a b)
    (hnR : ¬ IsRightGapEndpoint K a) :
    localThickness K a = (a - leftBridgeEndpoint K a (b - a)) / (b - a) := by
  have hL : IsLeftGapEndpoint K a := ⟨b, h⟩
  rw [localThickness_def]; split_ifs
  rw [hL.choose_spec.eq_right_of_left_eq h]

/-- Outside bounded-gap endpoints, `bridge` is empty. -/
theorem bridge_of_not_isBoundedGapEndpoint {K : Set ℝ} {u : ℝ} (hu : ¬ IsBoundedGapEndpoint K u) :
    bridge K u = ∅ := by
  have h1 : ¬ IsRightGapEndpoint K u := fun h ↦ hu (Or.inr h)
  have h2 : ¬ IsLeftGapEndpoint K u := fun h ↦ hu (Or.inl h)
  rw [bridge_def]; split_ifs; rfl

/-- Outside bounded-gap endpoints, `localThickness` is `0`. -/
theorem localThickness_of_not_isBoundedGapEndpoint {K : Set ℝ} {u : ℝ}
    (hu : ¬ IsBoundedGapEndpoint K u) : localThickness K u = 0 := by
  have h1 : ¬ IsRightGapEndpoint K u := fun h ↦ hu (Or.inr h)
  have h2 : ¬ IsLeftGapEndpoint K u := fun h ↦ hu (Or.inl h)
  rw [localThickness_def]; split_ifs; rfl

/-- The **Newhouse thickness** $\tau(K)$ of `K ⊆ ℝ`. -/
noncomputable def thickness (K : Set ℝ) : ℝ :=
  sInf (localThickness K '' {u : ℝ | IsBoundedGapEndpoint K u})
lemma thickness_def (K : Set ℝ) :
    thickness K = sInf (localThickness K '' {u : ℝ | IsBoundedGapEndpoint K u}) := by rfl

end Definitions

/-! ### Section 3: Gap Classification (`prop:newhouse-gap-density-basic`(1)) -/

section GapClassification

/-- Every point `x ∈ (sInf K, sSup K) \ K` of a nonempty compact `K ⊆ ℝ` lies in a bounded gap. -/
theorem exists_boundedGap_mem_of_mem_Ioo_sdiff {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {x : ℝ} (hx : x ∈ Set.Ioo (sInf K) (sSup K) \ K) :
    ∃ a b : ℝ, BoundedGap K a b ∧ x ∈ Set.Ioo a b := by
  let S₁ : Set ℝ := K ∩ Set.Iic x
  let S₂ : Set ℝ := K ∩ Set.Ici x
  have ha : sSup S₁ ∈ S₁ := (hK.isClosed.inter isClosed_Iic).csSup_mem
    ⟨sInf K, hK.sInf_mem hne, hx.1.1.le⟩ ⟨x, fun _ hy ↦ hy.2⟩
  have hb : sInf S₂ ∈ S₂ := (hK.isClosed.inter isClosed_Ici).csInf_mem
    ⟨sSup K, hK.sSup_mem hne, hx.1.2.le⟩ ⟨x, fun _ hy ↦ hy.2⟩
  have hax : sSup S₁ < x := lt_of_le_of_ne ha.2 fun h ↦ hx.2 (h ▸ ha.1)
  have hxb : x < sInf S₂ := lt_of_le_of_ne hb.2 fun h ↦ hx.2 (h.symm ▸ hb.1)
  refine ⟨sSup S₁, sInf S₂, ⟨hax.trans hxb, ha.1, hb.1, Set.disjoint_left.mpr fun y hy hyK ↦ ?_⟩,
    hax, hxb⟩
  rcases le_total y x with hyx | hxy
  · exact hy.1.not_ge (le_csSup ⟨x, fun _ hz ↦ hz.2⟩ ⟨hyK, hyx⟩)
  · exact hy.2.not_ge (csInf_le ⟨x, fun _ hz ↦ hz.2⟩ ⟨hyK, hxy⟩)

/-- Uniqueness version of `exists_boundedGap_mem_of_mem_Ioo_sdiff`. -/
theorem existsUnique_boundedGap_mem_of_mem_Ioo_sdiff {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {x : ℝ} (hx : x ∈ Set.Ioo (sInf K) (sSup K) \ K) :
    ∃! p : ℝ × ℝ, BoundedGap K p.1 p.2 ∧ x ∈ Set.Ioo p.1 p.2 := by
  obtain ⟨a, b, hgap, hxab⟩ := exists_boundedGap_mem_of_mem_Ioo_sdiff hK hne hx
  exact ⟨(a, b), ⟨hgap, hxab⟩, fun ⟨a', b'⟩ ⟨hgap', hxab'⟩ ↦
    let ⟨ha, hb⟩ := hgap'.eq_of_mem_inter hgap hxab' hxab; Prod.ext ha hb⟩

/-- A bounded gap `(a, b)` equals the connected component of `Kᶜ` containing `x ∈ (a, b)`. -/
theorem connectedComponentIn_compl_eq_Ioo_of_boundedGap {K : Set ℝ} {a b x : ℝ}
    (hgap : BoundedGap K a b) (hx : x ∈ Set.Ioo a b) :
    connectedComponentIn Kᶜ x = Set.Ioo a b := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (isPreconnected_Ioo.subset_connectedComponentIn hx hgap.Ioo_subset_compl)
  have hord : (connectedComponentIn Kᶜ x).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  have hxcc : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn (hgap.Ioo_subset_compl hx)
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · exact connectedComponentIn_subset _ _ (hord.out hy hxcc ⟨not_lt.mp h, hx.1.le⟩) hgap.left_mem
  · exact connectedComponentIn_subset _ _ (hord.out hxcc hy ⟨hx.2.le, not_lt.mp h⟩) hgap.right_mem

/-- For `x < sInf K` of a nonempty compact `K`, `connectedComponentIn Kᶜ x = Set.Iio (sInf K)`. -/
theorem connectedComponentIn_compl_eq_Iio_of_lt_sInf {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {x : ℝ} (hx : x < sInf K) :
    connectedComponentIn Kᶜ x = Set.Iio (sInf K) := by
  have hsub : Set.Iio (sInf K) ⊆ Kᶜ := fun y hy hyK ↦ hy.not_ge (csInf_le hK.bddBelow hyK)
  refine Subset.antisymm (fun y hy ↦ by_contra fun h ↦ ?_)
    (isPreconnected_Iio.subset_connectedComponentIn hx hsub)
  have hord : (connectedComponentIn Kᶜ x).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  exact connectedComponentIn_subset _ _
    (hord.out (mem_connectedComponentIn (hsub hx)) hy ⟨hx.le, not_lt.mp h⟩) (hK.sInf_mem hne)

/-- For `sSup K < x` of a nonempty compact `K`, `connectedComponentIn Kᶜ x = Set.Ioi (sSup K)`. -/
theorem connectedComponentIn_compl_eq_Ioi_of_sSup_lt {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {x : ℝ} (hx : sSup K < x) :
    connectedComponentIn Kᶜ x = Set.Ioi (sSup K) := by
  have hsub : Set.Ioi (sSup K) ⊆ Kᶜ := fun y hy hyK ↦ hy.not_ge (le_csSup hK.bddAbove hyK)
  refine Subset.antisymm (fun y hy ↦ by_contra fun h ↦ ?_)
    (isPreconnected_Ioi.subset_connectedComponentIn hx hsub)
  have hord : (connectedComponentIn Kᶜ x).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  exact connectedComponentIn_subset _ _
    (hord.out hy (mem_connectedComponentIn (hsub hx)) ⟨not_lt.mp h, hx.le⟩) (hK.sSup_mem hne)

/-- Complete classification of gaps of a nonempty compact subset `K ⊆ ℝ`. -/
theorem isCantorGap_iff_of_isCompact_nonempty {K U : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    IsCantorGap K U ↔
      U = Set.Iio (sInf K) ∨ U = Set.Ioi (sSup K) ∨ ∃ a b, BoundedGap K a b ∧ U = Set.Ioo a b := by
  constructor
  · rintro ⟨x, hxK, rfl⟩
    rcases lt_trichotomy x (sInf K) with hlt | rfl | hgt_inf
    · exact Or.inl (connectedComponentIn_compl_eq_Iio_of_lt_sInf hK hne hlt)
    · exact absurd (hK.sInf_mem hne) hxK
    · rcases lt_trichotomy x (sSup K) with hlt_sup | rfl | hgt
      · obtain ⟨a, b, hgap, hxab⟩ :=
          exists_boundedGap_mem_of_mem_Ioo_sdiff hK hne ⟨⟨hgt_inf, hlt_sup⟩, hxK⟩
        exact Or.inr (Or.inr ⟨a, b, hgap,
          connectedComponentIn_compl_eq_Ioo_of_boundedGap hgap hxab⟩)
      · exact absurd (hK.sSup_mem hne) hxK
      · exact Or.inr (Or.inl (connectedComponentIn_compl_eq_Ioi_of_sSup_lt hK hne hgt))
  · rintro (rfl | rfl | ⟨a, b, hgap, rfl⟩)
    · exact ⟨sInf K - 1, fun h ↦ by linarith [csInf_le hK.bddBelow h],
        (connectedComponentIn_compl_eq_Iio_of_lt_sInf hK hne (sub_one_lt _)).symm⟩
    · exact ⟨sSup K + 1, fun h ↦ by linarith [le_csSup hK.bddAbove h],
        (connectedComponentIn_compl_eq_Ioi_of_sSup_lt hK hne (lt_add_one _)).symm⟩
    · exact ⟨(a + b) / 2, hgap.notMem_of_mem ⟨by linarith [hgap.lt], by linarith [hgap.lt]⟩,
        (connectedComponentIn_compl_eq_Ioo_of_boundedGap hgap
          ⟨by linarith [hgap.lt], by linarith [hgap.lt]⟩).symm⟩

end GapClassification

/-! ### Section 4: Finiteness of Large Gaps & Stopping Sets (`prop:nt-basic-gap-density` (2)) -/

section LargeGapFiniteness

/-- For a compact `K ⊆ ℝ` and `η > 0`, only finitely many bounded gaps have length `> η`. -/
theorem finite_boundedGap_gt {K : Set ℝ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    {p : ℝ × ℝ | BoundedGap K p.1 p.2 ∧ η < p.2 - p.1}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [BoundedGap]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | BoundedGap K p.1 p.2 ∧ η < p.2 - p.1}
  let f : ℝ × ℝ → ℤ := fun p ↦ ⌊p.1 / η⌋ + 1
  have hmem_Ioo : ∀ p ∈ S, (f p : ℝ) * η ∈ Set.Ioo p.1 p.2 := fun p hp ↦ by
    have hlt : p.1 / η < (f p : ℝ) := by push_cast [f]; exact Int.lt_floor_add_one _
    have hle : (f p : ℝ) ≤ p.1 / η + 1 := by push_cast [f]; linarith [Int.floor_le (p.1 / η)]
    refine ⟨?_, ?_⟩
    · calc p.1 = (p.1 / η) * η := by field_simp [hη.ne']
        _ < (f p : ℝ) * η := mul_lt_mul_of_pos_right hlt hη
    · calc (f p : ℝ) * η ≤ (p.1 / η + 1) * η := mul_le_mul_of_nonneg_right hle hη.le
        _ = p.1 + η := by field_simp [hη.ne']
        _ < p.2 := by linarith [hp.2]
  have hinj : S.InjOn f := fun p hp q hq heq ↦
    let ⟨h1, h2⟩ := hp.1.eq_of_mem_inter hq.1 (hmem_Ioo p hp) (heq ▸ hmem_Ioo q hq)
    Prod.ext h1 h2
  have himg : f '' S ⊆ Set.Icc (⌊sInf K / η⌋ + 1) (⌊sSup K / η⌋ + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    have hm : sInf K ≤ p.1 := csInf_le hK.bddBelow hp.1.left_mem
    have hM : p.1 ≤ sSup K := hp.1.lt.le.trans (le_csSup hK.bddAbove hp.1.right_mem)
    exact ⟨add_le_add_left (Int.floor_mono (div_le_div_of_nonneg_right hm hη.le)) 1,
      add_le_add_left (Int.floor_mono (div_le_div_of_nonneg_right hM hη.le)) 1⟩
  exact ((Set.finite_Icc _ _).subset himg).of_finite_image hinj

/-- For a compact `K ⊆ ℝ` and `η > 0`, only finitely many bounded gaps have length `≥ η`. -/
theorem finite_boundedGap_ge {K : Set ℝ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    {p : ℝ × ℝ | BoundedGap K p.1 p.2 ∧ η ≤ p.2 - p.1}.Finite :=
  (finite_boundedGap_gt hK (half_pos hη)).subset fun _ ⟨hgap, hlen⟩ ↦
    ⟨hgap, (half_lt_self hη).trans_le hlen⟩

theorem rightStoppingSet_nonempty (K : Set ℝ) (u L : ℝ) : (rightStoppingSet K u L).Nonempty :=
  ⟨sSup K, Set.mem_insert _ _⟩

theorem rightStoppingSet_subset_of_isCompact {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (u L : ℝ) : rightStoppingSet K u L ⊆ K := by
  rintro x (rfl | ⟨_, _, hgap, _⟩) <;> [exact hK.sSup_mem hne; exact hgap.left_mem]

theorem rightStoppingSet_bddBelow {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    BddBelow (rightStoppingSet K u L) :=
  hK.bddBelow.mono (rightStoppingSet_subset_of_isCompact hK hne u L)

/-- For compact `K ⊆ ℝ` and `L > 0`, the right stopping set `rightStoppingSet K u L` is finite.
-/
theorem rightStoppingSet_finite {K : Set ℝ} (hK : IsCompact K) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    (rightStoppingSet K u L).Finite := by
  refine ((finite_boundedGap_ge hK hL).image Prod.fst |>.subset ?_).insert (sSup K)
  rintro a ⟨_, b, hgap, hlen⟩; exact ⟨(a, b), ⟨hgap, hlen⟩, rfl⟩

/-- For compact `K ⊆ ℝ` and `L > 0`, `rightBridgeEndpoint K u L` lies in `rightStoppingSet`. -/
theorem rightBridgeEndpoint_mem_rightStoppingSet {K : Set ℝ} (hK : IsCompact K) (u : ℝ)
    {L : ℝ} (hL : 0 < L) : rightBridgeEndpoint K u L ∈ rightStoppingSet K u L :=
  (rightStoppingSet_nonempty K u L).csInf_mem (rightStoppingSet_finite hK u hL)

theorem rightBridgeEndpoint_mem_of_isCompact {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (u : ℝ) {L : ℝ} (hL : 0 < L) : rightBridgeEndpoint K u L ∈ K :=
  rightStoppingSet_subset_of_isCompact hK hne u L (rightBridgeEndpoint_mem_rightStoppingSet hK u hL)

/-- For compact `K ⊆ ℝ` with `u < sSup K` and `L > 0`, `u < rightBridgeEndpoint K u L`. -/
theorem lt_rightBridgeEndpoint_of_lt {K : Set ℝ} (hK : IsCompact K) (u : ℝ) (hu : u < sSup K)
    {L : ℝ} (hL : 0 < L) : u < rightBridgeEndpoint K u L := by
  rcases mem_rightStoppingSet_iff.mp (rightBridgeEndpoint_mem_rightStoppingSet hK u hL) with
    heq | ⟨hua, _⟩ <;> [rwa [heq]; exact hua]

theorem rightBridgeEndpoint_le_sSup {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    rightBridgeEndpoint K u L ≤ sSup K :=
  csInf_le (rightStoppingSet_bddBelow hK hne u L) (Set.mem_insert _ _)

theorem rightBridgeEndpoint_le_of_boundedGap {K : Set ℝ} (hK : IsCompact K) {u L c d : ℝ}
    (huc : u < c) (hgap : BoundedGap K c d) (hlen : L ≤ d - c) :
    rightBridgeEndpoint K u L ≤ c :=
  csInf_le (rightStoppingSet_bddBelow hK ⟨c, hgap.left_mem⟩ u L) (Or.inr ⟨huc, d, hgap, hlen⟩)

/-- Every bounded gap `(c, d)` strictly right of `u` with `c < e_≥^+(K, u, L)` has length `< L`.
-/
theorem gap_length_lt_of_lt_rightBridgeEndpoint {K : Set ℝ} (hK : IsCompact K) {u L c d : ℝ}
    (huc : u < c) (hca : c < rightBridgeEndpoint K u L) (hgap : BoundedGap K c d) :
    d - c < L :=
  by_contra fun hle ↦
    hca.not_ge (rightBridgeEndpoint_le_of_boundedGap hK huc hgap (not_lt.mp hle))

/-- If `u ∈ K` is not a left gap endpoint and `(c, d)` is a bounded gap with `u < d`, then
`u < c`. -/
theorem lt_of_boundedGap_of_mem_of_not_isLeftGapEndpoint {K : Set ℝ} {u c d : ℝ} (hu : u ∈ K)
    (hnL : ¬ IsLeftGapEndpoint K u) (hgap : BoundedGap K c d) (hud : u < d) : u < c := by
  rcases lt_trichotomy u c with huc | rfl | hcu
  · exact huc
  · exact absurd ⟨d, hgap⟩ hnL
  · exact absurd hu (hgap.notMem_of_mem ⟨hcu, hud⟩)

/-- If `u ∈ K` is not a left gap endpoint, every bounded gap `(c, d)` with `c < e_≥^+(K, u, L)`
and `u < d` has length `< L`. -/
theorem gap_length_lt_of_lt_rightBridgeEndpoint_of_mem {K : Set ℝ} (hK : IsCompact K)
    {u L c d : ℝ} (hu : u ∈ K) (hnL : ¬ IsLeftGapEndpoint K u) (hud : u < d)
    (hca : c < rightBridgeEndpoint K u L) (hgap : BoundedGap K c d) : d - c < L :=
  gap_length_lt_of_lt_rightBridgeEndpoint hK
    (lt_of_boundedGap_of_mem_of_not_isLeftGapEndpoint hu hnL hgap hud) hca hgap

theorem leftStoppingSet_nonempty (K : Set ℝ) (u L : ℝ) : (leftStoppingSet K u L).Nonempty :=
  ⟨sInf K, Set.mem_insert _ _⟩

theorem leftStoppingSet_subset_of_isCompact {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (u L : ℝ) : leftStoppingSet K u L ⊆ K := by
  rintro x (rfl | ⟨_, _, hgap, _⟩) <;> [exact hK.sInf_mem hne; exact hgap.right_mem]

theorem leftStoppingSet_bddAbove {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    BddAbove (leftStoppingSet K u L) :=
  hK.bddAbove.mono (leftStoppingSet_subset_of_isCompact hK hne u L)

/-- For compact `K ⊆ ℝ` and `L > 0`, the left stopping set `leftStoppingSet K u L` is finite. -/
theorem leftStoppingSet_finite {K : Set ℝ} (hK : IsCompact K) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    (leftStoppingSet K u L).Finite := by
  refine ((finite_boundedGap_ge hK hL).image Prod.snd |>.subset ?_).insert (sInf K)
  rintro b ⟨_, a, hgap, hlen⟩; exact ⟨(a, b), ⟨hgap, hlen⟩, rfl⟩

/-- For compact `K ⊆ ℝ` and `L > 0`, `leftBridgeEndpoint K u L` lies in `leftStoppingSet`. -/
theorem leftBridgeEndpoint_mem_leftStoppingSet {K : Set ℝ} (hK : IsCompact K) (u : ℝ)
    {L : ℝ} (hL : 0 < L) : leftBridgeEndpoint K u L ∈ leftStoppingSet K u L :=
  (leftStoppingSet_nonempty K u L).csSup_mem (leftStoppingSet_finite hK u hL)

theorem leftBridgeEndpoint_mem_of_isCompact {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (u : ℝ) {L : ℝ} (hL : 0 < L) : leftBridgeEndpoint K u L ∈ K :=
  leftStoppingSet_subset_of_isCompact hK hne u L (leftBridgeEndpoint_mem_leftStoppingSet hK u hL)

/-- For compact `K ⊆ ℝ` with `sInf K < u` and `L > 0`, `leftBridgeEndpoint K u L < u`. -/
theorem leftBridgeEndpoint_lt_of_lt {K : Set ℝ} (hK : IsCompact K) (u : ℝ) (hu : sInf K < u)
    {L : ℝ} (hL : 0 < L) : leftBridgeEndpoint K u L < u := by
  rcases mem_leftStoppingSet_iff.mp (leftBridgeEndpoint_mem_leftStoppingSet hK u hL) with
    heq | ⟨hbu, _⟩ <;> [rwa [heq]; exact hbu]

theorem csInf_le_leftBridgeEndpoint {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    sInf K ≤ leftBridgeEndpoint K u L :=
  le_csSup (leftStoppingSet_bddAbove hK hne u L) (Set.mem_insert _ _)

theorem le_leftBridgeEndpoint_of_boundedGap {K : Set ℝ} (hK : IsCompact K) {u L c d : ℝ}
    (hdu : d < u) (hgap : BoundedGap K c d) (hlen : L ≤ d - c) :
    d ≤ leftBridgeEndpoint K u L :=
  le_csSup (leftStoppingSet_bddAbove hK ⟨c, hgap.left_mem⟩ u L) (Or.inr ⟨hdu, c, hgap, hlen⟩)

/-- Every bounded gap `(c, d)` strictly left of `u` with `e_≥^-(K, u, L) < d` has length `< L`.
-/
theorem gap_length_lt_of_leftBridgeEndpoint_lt {K : Set ℝ} (hK : IsCompact K) {u L c d : ℝ}
    (hdu : d < u) (had : leftBridgeEndpoint K u L < d) (hgap : BoundedGap K c d) :
    d - c < L :=
  by_contra fun hle ↦
    had.not_ge (le_leftBridgeEndpoint_of_boundedGap hK hdu hgap (not_lt.mp hle))

/-- If `u ∈ K` is not a right gap endpoint and `(c, d)` is a bounded gap with `c < u`, then
`d < u`. -/
theorem lt_of_boundedGap_of_mem_of_not_isRightGapEndpoint {K : Set ℝ} {u c d : ℝ} (hu : u ∈ K)
    (hnR : ¬ IsRightGapEndpoint K u) (hgap : BoundedGap K c d) (hcu : c < u) : d < u := by
  rcases lt_trichotomy d u with hdu | rfl | hud
  · exact hdu
  · exact absurd ⟨c, hgap⟩ hnR
  · exact absurd hu (hgap.notMem_of_mem ⟨hcu, hud⟩)

/-- If `u ∈ K` is not a right gap endpoint, every bounded gap `(c, d)` with `e_≥^-(K, u, L) < d`
and `c < u` has length `< L`. -/
theorem gap_length_lt_of_leftBridgeEndpoint_lt_of_mem {K : Set ℝ} (hK : IsCompact K)
    {u L c d : ℝ} (hu : u ∈ K) (hnR : ¬ IsRightGapEndpoint K u) (hcu : c < u)
    (had : leftBridgeEndpoint K u L < d) (hgap : BoundedGap K c d) : d - c < L :=
  gap_length_lt_of_leftBridgeEndpoint_lt hK
    (lt_of_boundedGap_of_mem_of_not_isRightGapEndpoint hu hnR hgap hcu) had hgap

/-- Sharpness witness for `gap_length_lt_of_lt_rightBridgeEndpoint` when `u = c` is itself a left
gap endpoint on the compact set `K = {0} ∪ [1, 2]`. -/
theorem exists_isCompact_boundedGap_lt_rightBridgeEndpoint_ge :
    ∃ (K : Set ℝ) (u L c d : ℝ), IsCompact K ∧ K.Nonempty ∧ u < sSup K ∧ 0 < L ∧
      BoundedGap K c d ∧ c < rightBridgeEndpoint K u L ∧ u < d ∧ L ≤ d - c := by
  let K : Set ℝ := insert (0 : ℝ) (Set.Icc 1 2)
  have hsup : sSup K = 2 := IsGreatest.csSup_eq ⟨Or.inr ⟨by norm_num, le_rfl⟩, by
    rintro x (rfl | hx)
    · norm_num
    · exact hx.2⟩
  have hgap : BoundedGap K 0 1 := ⟨zero_lt_one, Or.inl rfl, Or.inr ⟨le_rfl, by norm_num⟩,
    Set.disjoint_left.mpr fun x hx hxK ↦ by
      rcases hxK with rfl | h
      · linarith [hx.1]
      · linarith [hx.2, h.1]⟩
  have hset : rightStoppingSet K 0 (1 / 2) = {2} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr (hsup ▸ Set.mem_insert _ _))
    rcases mem_rightStoppingSet_iff.mp hx with rfl | ⟨hx0, b, hgb, _⟩
    · exact mem_singleton_iff.mpr hsup
    · exfalso
      have hx1 : (1 : ℝ) ≤ x := by
        rcases hgb.left_mem with rfl | hxIcc
        · exact absurd rfl hx0.ne
        · exact hxIcc.1
      have hb2 : b ≤ 2 := by
        rcases hgb.right_mem with rfl | hbIcc
        · linarith [hgb.lt]
        · exact hbIcc.2
      exact hgb.notMem_of_mem ⟨lt_add_of_pos_right x (half_pos hgb.sub_pos), by linarith⟩
        (Or.inr ⟨by linarith, by linarith⟩)
  refine ⟨K, 0, 1 / 2, 0, 1, isCompact_Icc.insert 0, ⟨0, Or.inl rfl⟩, by linarith, by norm_num,
    hgap, ?_, zero_lt_one, by norm_num⟩
  rw [rightBridgeEndpoint_def, hset, csInf_singleton]; norm_num

end LargeGapFiniteness

/-! ### Section 5: Cantor Endpoint Exclusivity & Density (`prop:newhouse-gap-density-basic`(3)) -/

section CantorExclusivity

/-- Between any two distinct points `x < y` of a Cantor set `K ⊆ ℝ` lies a bounded gap `(a, b)`
with `x ≤ a < b ≤ y`. -/
theorem exists_boundedGap_subset_Icc_of_lt {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : x < y) :
    ∃ a b : ℝ, BoundedGap K a b ∧ x ≤ a ∧ b ≤ y := by
  have hnot : ¬ Set.Icc x y ⊆ K := fun hsub ↦ hxy.ne (hK.isTotallyDisconnected (Set.Icc x y) hsub
    isPreconnected_Icc ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩)
  obtain ⟨z, hzIcc, hzK⟩ := Set.not_subset.mp hnot
  have hzIoo : z ∈ Set.Ioo (sInf K) (sSup K) \ K :=
    ⟨⟨(csInf_le hK.isCompact.bddBelow hx).trans_lt (lt_of_le_of_ne hzIcc.1 fun h ↦ hzK (h ▸ hx)),
      (lt_of_le_of_ne hzIcc.2 fun h ↦ hzK (h ▸ hy)).trans_le (le_csSup hK.isCompact.bddAbove hy)⟩,
      hzK⟩
  obtain ⟨a, b, hgap, hza, hzb⟩ :=
    exists_boundedGap_mem_of_mem_Ioo_sdiff hK.isCompact hK.nonempty hzIoo
  exact ⟨a, b, hgap,
    by_contra fun h ↦ hgap.notMem_of_mem ⟨not_le.mp h, hzIcc.1.trans_lt hzb⟩ hx,
    by_contra fun h ↦ hgap.notMem_of_mem ⟨hza.trans_le hzIcc.2, not_le.mp h⟩ hy⟩

/-- Strict interior version of `exists_boundedGap_subset_Icc_of_lt` when `x` is not a left gap
endpoint and `y` is not a right gap endpoint. -/
theorem exists_boundedGap_subset_Ioo_of_lt {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : x < y) (hnLx : ¬ IsLeftGapEndpoint K x)
    (hnRy : ¬ IsRightGapEndpoint K y) :
    ∃ a b : ℝ, BoundedGap K a b ∧ x < a ∧ b < y := by
  obtain ⟨a, b, hgap, hxa, hby⟩ := exists_boundedGap_subset_Icc_of_lt hK hx hy hxy
  exact ⟨a, b, hgap, lt_of_le_of_ne hxa fun h ↦ hnLx ⟨b, h ▸ hgap⟩,
    lt_of_le_of_ne hby fun h ↦ hnRy ⟨a, h ▸ hgap⟩⟩

/-- Every Cantor set `K ⊆ ℝ` admits at least one bounded gap. -/
theorem exists_boundedGap_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ∃ a b : ℝ, BoundedGap K a b :=
  let ⟨a, b, hgap, _⟩ :=
    exists_boundedGap_subset_Icc_of_lt hK (PaperLib.Descriptive.IsCantorSet.csInf_mem hK)
      (PaperLib.Descriptive.IsCantorSet.csSup_mem hK)
      (PaperLib.Descriptive.IsCantorSet.csInf_lt_csSup hK)
  ⟨a, b, hgap⟩

theorem not_isLeftGapEndpoint_csInf {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ¬ IsLeftGapEndpoint K (sInf K) := by
  rintro ⟨b, hgap⟩
  obtain ⟨y, ⟨hyIio, hyK⟩, hyne⟩ := preperfect_iff_nhds.mp hK.preperfect (sInf K)
    (PaperLib.Descriptive.IsCantorSet.csInf_mem hK)
    (Set.Iio b) (isOpen_Iio.mem_nhds hgap.lt)
  exact hgap.notMem_of_mem
    ⟨lt_of_le_of_ne (csInf_le hK.isCompact.bddBelow hyK) hyne.symm, hyIio⟩ hyK

theorem not_isRightGapEndpoint_csInf {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ¬ IsRightGapEndpoint K (sInf K) := fun ⟨_, hgap⟩ ↦
  hgap.lt.not_ge (csInf_le hK.isCompact.bddBelow hgap.left_mem)

/-- `sInf K` of a Cantor set `K ⊆ ℝ` is never a bounded-gap endpoint. -/
theorem not_isBoundedGapEndpoint_csInf {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ¬ IsBoundedGapEndpoint K (sInf K) :=
  fun h ↦ h.elim (not_isLeftGapEndpoint_csInf hK) (not_isRightGapEndpoint_csInf hK)

theorem not_isRightGapEndpoint_csSup {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ¬ IsRightGapEndpoint K (sSup K) := by
  rintro ⟨a, hgap⟩
  obtain ⟨y, ⟨hyIoi, hyK⟩, hyne⟩ := preperfect_iff_nhds.mp hK.preperfect (sSup K)
    (PaperLib.Descriptive.IsCantorSet.csSup_mem hK)
    (Set.Ioi a) (isOpen_Ioi.mem_nhds hgap.lt)
  exact hgap.notMem_of_mem
    ⟨hyIoi, lt_of_le_of_ne (le_csSup hK.isCompact.bddAbove hyK) hyne⟩ hyK

theorem not_isLeftGapEndpoint_csSup {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ¬ IsLeftGapEndpoint K (sSup K) := fun ⟨_, hgap⟩ ↦
  hgap.lt.not_ge (le_csSup hK.isCompact.bddAbove hgap.right_mem)

/-- `sSup K` of a Cantor set `K ⊆ ℝ` is never a bounded-gap endpoint. -/
theorem not_isBoundedGapEndpoint_csSup {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    ¬ IsBoundedGapEndpoint K (sSup K) :=
  fun h ↦ h.elim (not_isLeftGapEndpoint_csSup hK) (not_isRightGapEndpoint_csSup hK)

theorem csInf_lt_of_isBoundedGapEndpoint {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {u : ℝ}
    (hu : IsBoundedGapEndpoint K u) : sInf K < u :=
  lt_of_le_of_ne (csInf_le hK.isCompact.bddBelow hu.mem)
    (fun h ↦ not_isBoundedGapEndpoint_csInf hK (h ▸ hu))

theorem lt_csSup_of_isBoundedGapEndpoint {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {u : ℝ}
    (hu : IsBoundedGapEndpoint K u) : u < sSup K :=
  lt_of_le_of_ne (le_csSup hK.isCompact.bddAbove hu.mem)
    (fun h ↦ not_isBoundedGapEndpoint_csSup hK (h ▸ hu))

theorem not_isRightGapEndpoint_of_isLeftGapEndpoint {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {u : ℝ} (hL : IsLeftGapEndpoint K u) : ¬ IsRightGapEndpoint K u := by
  rintro ⟨a, ha⟩; obtain ⟨b, hb⟩ := hL
  obtain ⟨y, ⟨hyIoo, hyK⟩, hyne⟩ := preperfect_iff_nhds.mp hK.preperfect u ha.right_mem
    (Set.Ioo a b) (isOpen_Ioo.mem_nhds ⟨ha.lt, hb.lt⟩)
  rcases lt_or_gt_of_ne hyne with hyu | huy
  · exact ha.notMem_of_mem ⟨hyIoo.1, hyu⟩ hyK
  · exact hb.notMem_of_mem ⟨huy, hyIoo.2⟩ hyK

theorem not_isLeftGapEndpoint_of_isRightGapEndpoint {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {u : ℝ} (hR : IsRightGapEndpoint K u) : ¬ IsLeftGapEndpoint K u :=
  fun hL ↦ not_isRightGapEndpoint_of_isLeftGapEndpoint hK hL hR

/-- No point of a Cantor set `K ⊆ ℝ` is simultaneously a left and right gap endpoint. -/
theorem not_isLeftGapEndpoint_and_isRightGapEndpoint {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {u : ℝ} : ¬ (IsLeftGapEndpoint K u ∧ IsRightGapEndpoint K u) :=
  fun ⟨hL, hR⟩ ↦ not_isRightGapEndpoint_of_isLeftGapEndpoint hK hL hR

/-- For a Cantor set `K` and bounded gap `(a, b)`, `bridge K a = leftBridge K a (b - a)`. -/
theorem bridge_of_boundedGap_left_of_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {a b : ℝ} (h : BoundedGap K a b) : bridge K a = leftBridge K a (b - a) :=
  bridge_of_boundedGap_left h (not_isRightGapEndpoint_of_isLeftGapEndpoint hK ⟨b, h⟩)

/-- For a Cantor set `K` and bounded gap `(a, b)`,
`localThickness K a = (a - leftBridgeEndpoint K a (b - a)) / (b - a)`. -/
theorem localThickness_of_boundedGap_left_of_isCantorSet {K : Set ℝ}
    (hK : Descriptive.IsCantorSet K) {a b : ℝ} (h : BoundedGap K a b) :
    localThickness K a = (a - leftBridgeEndpoint K a (b - a)) / (b - a) :=
  localThickness_of_boundedGap_left h (not_isRightGapEndpoint_of_isLeftGapEndpoint hK ⟨b, h⟩)

/-- At every bounded-gap endpoint `u` of a Cantor set `K`, `0 < localThickness K u`. -/
theorem localThickness_pos {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {u : ℝ}
    (hu : IsBoundedGapEndpoint K u) : 0 < localThickness K u := by
  rcases hu with ⟨b, hgap⟩ | ⟨a, hgap⟩
  · rw [localThickness_of_boundedGap_left_of_isCantorSet hK hgap]
    exact div_pos (sub_pos.mpr (leftBridgeEndpoint_lt_of_lt hK.isCompact u
      (csInf_lt_of_isBoundedGapEndpoint hK (Or.inl ⟨b, hgap⟩)) hgap.sub_pos)) hgap.sub_pos
  · rw [localThickness_of_boundedGap_right hgap]
    exact div_pos (sub_pos.mpr (lt_rightBridgeEndpoint_of_lt hK.isCompact u
      (lt_csSup_of_isBoundedGapEndpoint hK (Or.inr ⟨a, hgap⟩)) hgap.sub_pos)) hgap.sub_pos

/-- At every `u : ℝ` for a Cantor set `K`, `0 ≤ localThickness K u`. -/
theorem localThickness_nonneg {K : Set ℝ} (hK : Descriptive.IsCantorSet K) (u : ℝ) :
    0 ≤ localThickness K u := by
  by_cases hu : IsBoundedGapEndpoint K u
  · exact (localThickness_pos hK hu).le
  · rw [localThickness_of_not_isBoundedGapEndpoint hu]

private lemma localThickness_image_nonempty {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    (localThickness K '' {u : ℝ | IsBoundedGapEndpoint K u}).Nonempty :=
  let ⟨_, b, hgap⟩ := exists_boundedGap_of_isCantorSet hK
  ⟨_, ⟨b, Or.inr ⟨_, hgap⟩, rfl⟩⟩

private lemma localThickness_image_bddBelow {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    BddBelow (localThickness K '' {u : ℝ | IsBoundedGapEndpoint K u}) :=
  ⟨0, by rintro _ ⟨u, _, rfl⟩; exact localThickness_nonneg hK u⟩

/-- The Newhouse thickness of any Cantor set `K ⊆ ℝ` is nonnegative. -/
theorem thickness_nonneg {K : Set ℝ} (hK : Descriptive.IsCantorSet K) : 0 ≤ thickness K :=
  le_csInf (localThickness_image_nonempty hK)
    (by rintro _ ⟨u, _, rfl⟩; exact localThickness_nonneg hK u)

/-- `thickness K ≤ localThickness K u` at every bounded-gap endpoint `u`. -/
theorem thickness_le_localThickness {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {u : ℝ}
    (hu : IsBoundedGapEndpoint K u) : thickness K ≤ localThickness K u :=
  csInf_le (localThickness_image_bddBelow hK) ⟨u, hu, rfl⟩

/-- Lower-bound characterization for `thickness K`. -/
theorem le_thickness_iff {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {t : ℝ} :
    t ≤ thickness K ↔ ∀ u : ℝ, IsBoundedGapEndpoint K u → t ≤ localThickness K u := by
  rw [thickness_def, le_csInf_iff (localThickness_image_bddBelow hK)
    (localThickness_image_nonempty hK)]
  exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

/-- If `thickness K < t`, some bounded-gap endpoint has `localThickness K u < t`. -/
theorem exists_localThickness_lt_of_thickness_lt {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {t : ℝ} (ht : thickness K < t) :
    ∃ u : ℝ, IsBoundedGapEndpoint K u ∧ localThickness K u < t := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := (csInf_lt_iff (localThickness_image_bddBelow hK)
    (localThickness_image_nonempty hK)).mp ht
  exact ⟨u, hu, hlt⟩

end CantorExclusivity

/-! ### Section 6: Affine Invariance and Reflection (`prop:newhouse-gap-density-basic`(4)) -/

section AffineInvariance

private lemma csInf_affine_image_of_pos_set {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S)
    {c : ℝ} (hc : 0 < c) (d : ℝ) : sInf ((fun x ↦ c * x + d) '' S) = c * sInf S + d := by
  have ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow ((fun x ↦ c * x + d) '' S) :=
    ⟨c * m + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hm hx) hc.le]⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ by
    rw [← hx_eq]; linarith [mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc.le])
  have hle : (sInf ((fun x ↦ c * x + d) '' S) - d) / c ≤ sInf S := le_csInf hne fun x hx ↦ by
    rw [div_le_iff₀ hc]; linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
  rw [div_le_iff₀ hc] at hle; linarith

private lemma csSup_affine_image_of_pos_set {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    {c : ℝ} (hc : 0 < c) (d : ℝ) : sSup ((fun x ↦ c * x + d) '' S) = c * sSup S + d := by
  have ⟨m, hm⟩ := hbdd
  have hbdd' : BddAbove ((fun x ↦ c * x + d) '' S) :=
    ⟨c * m + d, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hm hx) hc.le]⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ by
    rw [← hx_eq]; linarith [mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc.le]) ?_
  have hle : sSup S ≤ (sSup ((fun x ↦ c * x + d) '' S) - d) / c := csSup_le hne fun x hx ↦ by
    rw [le_div_iff₀ hc]; linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
  rw [le_div_iff₀ hc] at hle; linarith

private lemma csInf_neg_image_set {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sInf (Neg.neg '' S) = -sSup S := by
  have ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Neg.neg '' S) := ⟨-m, by rintro _ ⟨x, hx, rfl⟩; linarith [hm hx]⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ by
    rw [← hx_eq]; linarith [le_csSup hbdd hx])
  have hle : sSup S ≤ -sInf (Neg.neg '' S) :=
    csSup_le hne fun x hx ↦ by linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
  linarith

private lemma csSup_neg_image_set {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sSup (Neg.neg '' S) = -sInf S := by
  have ⟨m, hm⟩ := hbdd
  have hbdd' : BddAbove (Neg.neg '' S) := ⟨-m, by rintro _ ⟨x, hx, rfl⟩; linarith [hm hx]⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ by
    rw [← hx_eq]; linarith [csInf_le hbdd hx]) ?_
  have hle : -sSup (Neg.neg '' S) ≤ sInf S :=
    le_csInf hne fun x hx ↦ by linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
  linarith

theorem boundedGap_affine_image_of_pos_iff {K : Set ℝ} {c d a b : ℝ} (hc : 0 < c) :
    BoundedGap ((fun x ↦ c * x + d) '' K) (c * a + d) (c * b + d) ↔ BoundedGap K a b := by
  simp only [boundedGap_iff, Set.mem_image]
  have inj : Function.Injective (fun x : ℝ ↦ c * x + d) :=
    fun x y h ↦ mul_left_cancel₀ hc.ne' (by linarith)
  constructor
  · rintro ⟨hlt, ⟨a', ha', haeq⟩, ⟨b', hb', hbeq⟩, hdisj⟩
    obtain rfl := inj haeq; obtain rfl := inj hbeq
    exact ⟨lt_of_mul_lt_mul_left (by linarith) hc.le, ha', hb',
      Set.disjoint_left.mpr fun x hx hxK ↦ Set.disjoint_left.mp hdisj
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ ⟨x, hxK, rfl⟩⟩
  · rintro ⟨hlt, ha, hb, hdisj⟩
    refine ⟨by nlinarith, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ hy ⟨x, hxK, rfl⟩
    exact Set.disjoint_left.mp hdisj ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ hxK

theorem boundedGap_affine_image_of_pos {K : Set ℝ} {c d a b : ℝ} (hc : 0 < c) :
    BoundedGap ((fun x ↦ c * x + d) '' K) a b ↔
      ∃ a' b' : ℝ, BoundedGap K a' b' ∧ c * a' + d = a ∧ c * b' + d = b := by
  constructor
  · intro h
    refine ⟨(a - d) / c, (b - d) / c, ?_, by field_simp [hc.ne']; ring,
      by field_simp [hc.ne']; ring⟩
    rw [← boundedGap_affine_image_of_pos_iff (K := K) (d := d) hc]
    convert h using 1 <;> field_simp [hc.ne'] <;> ring
  · rintro ⟨a', b', hgap, rfl, rfl⟩; exact (boundedGap_affine_image_of_pos_iff hc).mpr hgap

theorem isLeftGapEndpoint_affine_image_of_pos_iff {K : Set ℝ} {c d u : ℝ} (hc : 0 < c) :
    IsLeftGapEndpoint ((fun x ↦ c * x + d) '' K) (c * u + d) ↔ IsLeftGapEndpoint K u :=
  ⟨fun ⟨_, hgap⟩ ↦ let ⟨a', b', h, ha', _⟩ := (boundedGap_affine_image_of_pos hc).mp hgap
    ⟨b', (mul_left_cancel₀ hc.ne' (by linarith) : a' = u) ▸ h⟩,
   fun ⟨b, hgap⟩ ↦ ⟨c * b + d, (boundedGap_affine_image_of_pos_iff hc).mpr hgap⟩⟩

theorem isRightGapEndpoint_affine_image_of_pos_iff {K : Set ℝ} {c d u : ℝ} (hc : 0 < c) :
    IsRightGapEndpoint ((fun x ↦ c * x + d) '' K) (c * u + d) ↔ IsRightGapEndpoint K u :=
  ⟨fun ⟨_, hgap⟩ ↦ let ⟨a', b', h, _, hb'⟩ := (boundedGap_affine_image_of_pos hc).mp hgap
    ⟨a', (mul_left_cancel₀ hc.ne' (by linarith) : b' = u) ▸ h⟩,
   fun ⟨a, hgap⟩ ↦ ⟨c * a + d, (boundedGap_affine_image_of_pos_iff hc).mpr hgap⟩⟩

theorem isBoundedGapEndpoint_affine_image_of_pos_iff {K : Set ℝ} {c d u : ℝ} (hc : 0 < c) :
    IsBoundedGapEndpoint ((fun x ↦ c * x + d) '' K) (c * u + d) ↔ IsBoundedGapEndpoint K u := by
  simp only [isBoundedGapEndpoint_iff, isLeftGapEndpoint_affine_image_of_pos_iff hc,
    isRightGapEndpoint_affine_image_of_pos_iff hc]

theorem rightStoppingSet_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) (d u L : ℝ) :
    rightStoppingSet ((fun x ↦ c * x + d) '' K) (c * u + d) (c * L) =
      (fun x ↦ c * x + d) '' rightStoppingSet K u L := by
  ext y; rw [mem_rightStoppingSet_iff, sSup_affine_image_of_pos hK hne hc d, Set.mem_image]
  constructor
  · rintro (rfl | ⟨hy, b, hgap, hlen⟩)
    · exact ⟨sSup K, Or.inl rfl, rfl⟩
    · obtain ⟨a', b', hgap', rfl, rfl⟩ := (boundedGap_affine_image_of_pos hc).mp hgap
      exact ⟨a', Or.inr ⟨lt_of_mul_lt_mul_left (by linarith) hc.le, b', hgap',
        le_of_mul_le_mul_left (by linarith) hc⟩, rfl⟩
  · rintro ⟨x, rfl | ⟨hx, b, hgap, hlen⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by nlinarith, c * b + d, (boundedGap_affine_image_of_pos_iff hc).mpr hgap,
        by nlinarith⟩

theorem leftStoppingSet_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) (d u L : ℝ) :
    leftStoppingSet ((fun x ↦ c * x + d) '' K) (c * u + d) (c * L) =
      (fun x ↦ c * x + d) '' leftStoppingSet K u L := by
  ext y; rw [mem_leftStoppingSet_iff, sInf_affine_image_of_pos hK hne hc d, Set.mem_image]
  constructor
  · rintro (rfl | ⟨hy, a, hgap, hlen⟩)
    · exact ⟨sInf K, Or.inl rfl, rfl⟩
    · obtain ⟨a', b', hgap', rfl, rfl⟩ := (boundedGap_affine_image_of_pos hc).mp hgap
      exact ⟨b', Or.inr ⟨lt_of_mul_lt_mul_left (by linarith) hc.le, a', hgap',
        le_of_mul_le_mul_left (by linarith) hc⟩, rfl⟩
  · rintro ⟨x, rfl | ⟨hx, a, hgap, hlen⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by nlinarith, c * a + d, (boundedGap_affine_image_of_pos_iff hc).mpr hgap,
        by nlinarith⟩

/-- Right bridge endpoints transform covariantly under positive affine maps `x ↦ c * x + d`. -/
theorem rightBridgeEndpoint_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) (d u L : ℝ) :
    rightBridgeEndpoint ((fun x ↦ c * x + d) '' K) (c * u + d) (c * L) =
      c * rightBridgeEndpoint K u L + d := by
  rw [rightBridgeEndpoint_def, rightStoppingSet_affine_image_of_pos hK hne hc d u L]
  exact csInf_affine_image_of_pos_set (rightStoppingSet_nonempty K u L)
    (rightStoppingSet_bddBelow hK hne u L) hc d

/-- Left bridge endpoints transform covariantly under positive affine maps `x ↦ c * x + d`. -/
theorem leftBridgeEndpoint_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) (d u L : ℝ) :
    leftBridgeEndpoint ((fun x ↦ c * x + d) '' K) (c * u + d) (c * L) =
      c * leftBridgeEndpoint K u L + d := by
  rw [leftBridgeEndpoint_def, leftStoppingSet_affine_image_of_pos hK hne hc d u L]
  exact csSup_affine_image_of_pos_set (leftStoppingSet_nonempty K u L)
    (leftStoppingSet_bddAbove hK hne u L) hc d

/-- Positive affine invariance of local thickness for nonempty compact `K ⊆ ℝ`. -/
theorem localThickness_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) (d u : ℝ) :
    localThickness ((fun x ↦ c * x + d) '' K) (c * u + d) = localThickness K u := by
  by_cases hR : IsRightGapEndpoint K u
  · obtain ⟨a, hgap⟩ := hR
    rw [localThickness_of_boundedGap_right ((boundedGap_affine_image_of_pos_iff hc).mpr hgap),
      localThickness_of_boundedGap_right hgap, show c * u + d - (c * a + d) = c * (u - a) by ring,
      rightBridgeEndpoint_affine_image_of_pos hK hne hc d u (u - a)]
    field_simp [hc.ne']; ring
  · by_cases hL : IsLeftGapEndpoint K u
    · obtain ⟨b, hgap⟩ := hL
      rw [localThickness_of_boundedGap_left ((boundedGap_affine_image_of_pos_iff hc).mpr hgap)
          ((isRightGapEndpoint_affine_image_of_pos_iff hc).not.mpr hR),
        localThickness_of_boundedGap_left hgap hR,
        show c * b + d - (c * u + d) = c * (b - u) by ring,
        leftBridgeEndpoint_affine_image_of_pos hK hne hc d u (b - u)]
      field_simp [hc.ne']; ring
    · have hnB : ¬ IsBoundedGapEndpoint K u := fun h ↦ h.elim hL hR
      rw [localThickness_of_not_isBoundedGapEndpoint
          ((isBoundedGapEndpoint_affine_image_of_pos_iff hc).not.mpr hnB),
        localThickness_of_not_isBoundedGapEndpoint hnB]

/-- Positive affine invariance of Newhouse thickness for nonempty compact `K ⊆ ℝ`. -/
theorem thickness_affine_image_of_pos {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) (d : ℝ) : thickness ((fun x ↦ c * x + d) '' K) = thickness K := by
  let K' := (fun x ↦ c * x + d) '' K
  have heq : localThickness K' '' {v : ℝ | IsBoundedGapEndpoint K' v} =
      localThickness K '' {u : ℝ | IsBoundedGapEndpoint K u} := by
    ext y; constructor
    · rintro ⟨v, hv, rfl⟩
      have huv : c * ((v - d) / c) + d = v := by field_simp [hc.ne']; ring
      exact ⟨(v - d) / c, (isBoundedGapEndpoint_affine_image_of_pos_iff hc).mp (huv ▸ hv),
        (huv ▸ localThickness_affine_image_of_pos hK hne hc d ((v - d) / c)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨c * u + d, (isBoundedGapEndpoint_affine_image_of_pos_iff hc).mpr hu,
        localThickness_affine_image_of_pos hK hne hc d u⟩
  rw [thickness_def, thickness_def, heq]

theorem boundedGap_neg_image_iff {K : Set ℝ} {a b : ℝ} :
    BoundedGap (Neg.neg '' K) a b ↔ BoundedGap K (-b) (-a) := by
  simp only [boundedGap_iff, Set.mem_image]; constructor
  · rintro ⟨hlt, ⟨a', ha', haeq⟩, ⟨b', hb', hbeq⟩, hdisj⟩
    refine ⟨by linarith, (by linarith : -b = b') ▸ hb', (by linarith : -a = a') ▸ ha',
      Set.disjoint_left.mpr fun x hx hxK ↦ Set.disjoint_left.mp hdisj
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨x, hxK, rfl⟩⟩
  · rintro ⟨hlt, hb, ha, hdisj⟩
    refine ⟨by linarith, ⟨-a, ha, neg_neg a⟩, ⟨-b, hb, neg_neg b⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ hy ⟨x, hxK, rfl⟩
    exact Set.disjoint_left.mp hdisj ⟨by linarith [hy.2], by linarith [hy.1]⟩ hxK

theorem isLeftGapEndpoint_neg_image_iff {K : Set ℝ} {u : ℝ} :
    IsLeftGapEndpoint (Neg.neg '' K) u ↔ IsRightGapEndpoint K (-u) :=
  ⟨fun ⟨b, h⟩ ↦ ⟨-b, boundedGap_neg_image_iff.mp h⟩,
   fun ⟨a, h⟩ ↦ ⟨-a, boundedGap_neg_image_iff.mpr (by simpa using h)⟩⟩

theorem isRightGapEndpoint_neg_image_iff {K : Set ℝ} {u : ℝ} :
    IsRightGapEndpoint (Neg.neg '' K) u ↔ IsLeftGapEndpoint K (-u) :=
  ⟨fun ⟨a, h⟩ ↦ ⟨-a, boundedGap_neg_image_iff.mp h⟩,
   fun ⟨b, h⟩ ↦ ⟨-b, boundedGap_neg_image_iff.mpr (by simpa using h)⟩⟩

theorem isBoundedGapEndpoint_neg_image_iff {K : Set ℝ} {u : ℝ} :
    IsBoundedGapEndpoint (Neg.neg '' K) u ↔ IsBoundedGapEndpoint K (-u) := by
  simp only [isBoundedGapEndpoint_iff, isLeftGapEndpoint_neg_image_iff,
    isRightGapEndpoint_neg_image_iff, or_comm]

theorem rightStoppingSet_neg_image {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    rightStoppingSet (Neg.neg '' K) u L = Neg.neg '' leftStoppingSet K (-u) L := by
  ext y; rw [mem_rightStoppingSet_iff, sSup_neg_image hK hne, Set.mem_image]; constructor
  · rintro (rfl | ⟨hy, b, hgap, hlen⟩)
    · exact ⟨sInf K, Or.inl rfl, rfl⟩
    · exact ⟨-y, Or.inr ⟨by linarith, -b, boundedGap_neg_image_iff.mp hgap, by linarith⟩, neg_neg y⟩
  · rintro ⟨x, rfl | ⟨hx, a, hgap, hlen⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith, -a, boundedGap_neg_image_iff.mpr (by simpa using hgap),
        by linarith⟩

theorem leftStoppingSet_neg_image {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    leftStoppingSet (Neg.neg '' K) u L = Neg.neg '' rightStoppingSet K (-u) L := by
  ext y; rw [mem_leftStoppingSet_iff, sInf_neg_image hK hne, Set.mem_image]; constructor
  · rintro (rfl | ⟨hy, a, hgap, hlen⟩)
    · exact ⟨sSup K, Or.inl rfl, rfl⟩
    · exact ⟨-y, Or.inr ⟨by linarith, -a, boundedGap_neg_image_iff.mp hgap, by linarith⟩, neg_neg y⟩
  · rintro ⟨x, rfl | ⟨hx, b, hgap, hlen⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith, -b, boundedGap_neg_image_iff.mpr (by simpa using hgap),
        by linarith⟩

/-- Reflection `x ↦ -x` sends right bridge endpoints of `-K` to negated left bridge endpoints. -/
theorem rightBridgeEndpoint_neg_image {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    rightBridgeEndpoint (Neg.neg '' K) u L = -leftBridgeEndpoint K (-u) L := by
  rw [rightBridgeEndpoint_def, rightStoppingSet_neg_image hK hne u L, leftBridgeEndpoint_def]
  exact csInf_neg_image_set (leftStoppingSet_nonempty K (-u) L)
    (leftStoppingSet_bddAbove hK hne (-u) L)

/-- Reflection `x ↦ -x` sends left bridge endpoints of `-K` to negated right bridge endpoints. -/
theorem leftBridgeEndpoint_neg_image {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (u L : ℝ) :
    leftBridgeEndpoint (Neg.neg '' K) u L = -rightBridgeEndpoint K (-u) L := by
  rw [leftBridgeEndpoint_def, leftStoppingSet_neg_image hK hne u L, rightBridgeEndpoint_def]
  exact csSup_neg_image_set (rightStoppingSet_nonempty K (-u) L)
    (rightStoppingSet_bddBelow hK hne (-u) L)

/-- Local thickness is invariant under reflection `x ↦ -x` on Cantor sets. -/
theorem localThickness_neg_image {K : Set ℝ} (hK : Descriptive.IsCantorSet K) (u : ℝ) :
    localThickness (Neg.neg '' K) u = localThickness K (-u) := by
  by_cases hR : IsRightGapEndpoint (Neg.neg '' K) u
  · obtain ⟨a, hgap⟩ := hR
    have hgap' : BoundedGap K (-u) (-a) := boundedGap_neg_image_iff.mp hgap
    rw [localThickness_of_boundedGap_right hgap,
      localThickness_of_boundedGap_left_of_isCantorSet hK hgap',
      rightBridgeEndpoint_neg_image hK.isCompact hK.nonempty, show -a - -u = u - a by ring]
    ring
  · by_cases hL : IsLeftGapEndpoint (Neg.neg '' K) u
    · obtain ⟨b, hgap⟩ := hL
      have hgap' : BoundedGap K (-b) (-u) := boundedGap_neg_image_iff.mp hgap
      rw [localThickness_of_boundedGap_left hgap hR, localThickness_of_boundedGap_right hgap',
        leftBridgeEndpoint_neg_image hK.isCompact hK.nonempty, show -u - -b = b - u by ring]
      ring
    · have hnB : ¬ IsBoundedGapEndpoint (Neg.neg '' K) u := fun h ↦ h.elim hL hR
      rw [localThickness_of_not_isBoundedGapEndpoint hnB,
        localThickness_of_not_isBoundedGapEndpoint (isBoundedGapEndpoint_neg_image_iff.not.mp hnB)]

/-- Newhouse thickness is invariant under reflection `x ↦ -x` on Cantor sets. -/
theorem thickness_neg_image {K : Set ℝ} (hK : Descriptive.IsCantorSet K) :
    thickness (Neg.neg '' K) = thickness K := by
  have heq : localThickness (Neg.neg '' K) '' {u : ℝ | IsBoundedGapEndpoint (Neg.neg '' K) u} =
      localThickness K '' {u : ℝ | IsBoundedGapEndpoint K u} := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, isBoundedGapEndpoint_neg_image_iff.mp hu, (localThickness_neg_image hK u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, isBoundedGapEndpoint_neg_image_iff.mpr (by simpa using hu),
        by simpa using localThickness_neg_image hK (-u)⟩
  rw [thickness_def, thickness_def, heq]

private lemma affine_image_eq_neg (K : Set ℝ) (c d : ℝ) :
    (fun x ↦ c * x + d) '' K = (fun y ↦ (-c) * y + d) '' (Neg.neg '' K) := by
  ext y; simp [Set.mem_image]

/-- Local thickness is invariant under any nondegenerate affine map `x ↦ c * x + d` (`c ≠ 0`). -/
theorem localThickness_affine_image {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {c : ℝ}
    (hc : c ≠ 0) (d u : ℝ) :
    localThickness ((fun x ↦ c * x + d) '' K) (c * u + d) = localThickness K u := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hKneg : Descriptive.IsCantorSet (Neg.neg '' K) := isCantorSet_neg_image_iff.mpr hK
    rw [affine_image_eq_neg, show c * u + d = (-c) * (-u) + d by ring,
      localThickness_affine_image_of_pos hKneg.isCompact hKneg.nonempty (neg_pos.mpr hc_neg) d (-u),
      localThickness_neg_image hK (-u), neg_neg]
  · exact localThickness_affine_image_of_pos hK.isCompact hK.nonempty hc_pos d u

/-- Newhouse thickness is invariant under any nondegenerate affine map `x ↦ c * x + d` (`c ≠ 0`).
-/
theorem thickness_affine_image {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {c : ℝ} (hc : c ≠ 0)
    (d : ℝ) : thickness ((fun x ↦ c * x + d) '' K) = thickness K := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hKneg : Descriptive.IsCantorSet (Neg.neg '' K) := isCantorSet_neg_image_iff.mpr hK
    rw [affine_image_eq_neg,
      thickness_affine_image_of_pos hKneg.isCompact hKneg.nonempty (neg_pos.mpr hc_neg) d,
      thickness_neg_image hK]
  · exact thickness_affine_image_of_pos hK.isCompact hK.nonempty hc_pos d

theorem boundedGap_smul_image_of_pos_iff {K : Set ℝ} {c a b : ℝ} (hc : 0 < c) :
    BoundedGap ((c • ·) '' K) (c * a) (c * b) ↔ BoundedGap K a b := by
  simpa [smul_eq_mul] using boundedGap_affine_image_of_pos_iff (K := K) (d := 0) hc

/-- Nonzero scaling preserves Newhouse thickness of Cantor sets. -/
theorem thickness_smul_image {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {c : ℝ} (hc : c ≠ 0) :
    thickness ((c • ·) '' K) = thickness K := by
  simpa [smul_eq_mul] using thickness_affine_image hK hc 0

/-- Translation preserves Newhouse thickness of Cantor sets. -/
theorem thickness_add_const_image {K : Set ℝ} (hK : Descriptive.IsCantorSet K) (d : ℝ) :
    thickness ((fun x ↦ x + d) '' K) = thickness K := by
  simpa using thickness_affine_image hK one_ne_zero d

end AffineInvariance

/-! ### Section 7: Clopen Interval Sections (`prop:newhouse-clopen-section-thickness`) -/

section ClopenSections

private lemma exists_mem_inter_Icc_of_preperfect {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {c d x : ℝ} (hxK : x ∈ K) (U : Set ℝ) (hU : U ∈ 𝓝 x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hside : ∀ y ∈ K, y ≠ x → |y - x| < r₀ → y ∈ Set.Icc c d) :
    ∃ y ∈ U ∩ (K ∩ Set.Icc c d), y ≠ x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y, ⟨hyB, hyK⟩, hyne⟩ := preperfect_iff_nhds.mp hK.preperfect x hxK
    (Metric.ball x (min r r₀)) (Metric.ball_mem_nhds x (lt_min hr hr₀))
  have hdist : |y - x| < min r r₀ := by simpa [Real.dist_eq] using hyB
  refine ⟨y, ⟨hball ?_, hyK, hside y hyK hyne (hdist.trans_le (min_le_right _ _))⟩, hyne⟩
  rw [Metric.mem_ball, Real.dist_eq]; exact hdist.trans_le (min_le_left _ _)

/-- If `c ∈ K` (`c < d`) and `c, d` are extremal points or incident to exterior bounded gaps,
then `K ∩ [c, d]` is a Cantor set. -/
theorem isCantorSet_inter_Icc_of_gap_bounded {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {c d : ℝ} (hc : c ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀) :
    Descriptive.IsCantorSet (K ∩ Set.Icc c d) := by
  refine ⟨⟨c, hc, left_mem_Icc.mpr hcd.le⟩, hK.isCompact.inter_right isClosed_Icc,
    ⟨hK.isClosed.inter isClosed_Icc, preperfect_iff_nhds.mpr fun x ⟨hxK, hxc, hxd⟩ U hU ↦ ?_⟩,
    fun _ ht ↦ hK.isTotallyDisconnected _ (ht.trans inter_subset_left)⟩
  rcases eq_or_lt_of_le hxc with hcx_eq | hcx
  · rcases hleft with hc_inf | ⟨a₀, ha₀⟩
    · refine exists_mem_inter_Icc_of_preperfect hK hxK U hU (sub_pos.mpr hcd) fun y hyK _ hlt ↦
        ⟨by linarith [csInf_le hK.isCompact.bddBelow hyK], by linarith [(abs_lt.mp hlt).2]⟩
    · refine exists_mem_inter_Icc_of_preperfect hK hxK U hU
        (lt_min (sub_pos.mpr hcd) ha₀.sub_pos) fun y hyK hyne hlt ↦ ?_
      have h1 := abs_lt.mp (hlt.trans_le (min_le_left _ _))
      have h2 := abs_lt.mp (hlt.trans_le (min_le_right _ _))
      rcases lt_or_gt_of_ne hyne with hyx | hxy
      · exact absurd hyK (ha₀.notMem_of_mem ⟨by linarith, hcx_eq ▸ hyx⟩)
      · exact ⟨(hcx_eq ▸ hxy).le, by linarith⟩
  · rcases eq_or_lt_of_le hxd with hxd_eq | hxd_lt
    · rcases hright with hd_sup | ⟨b₀, hb₀⟩
      · refine exists_mem_inter_Icc_of_preperfect hK hxK U hU (sub_pos.mpr hcx) fun y hyK _ hlt ↦
          ⟨by linarith [(abs_lt.mp hlt).1], by linarith [le_csSup hK.isCompact.bddAbove hyK]⟩
      · refine exists_mem_inter_Icc_of_preperfect hK hxK U hU
          (lt_min (sub_pos.mpr hcx) hb₀.sub_pos) fun y hyK hyne hlt ↦ ?_
        have h1 := abs_lt.mp (hlt.trans_le (min_le_left _ _))
        have h2 := abs_lt.mp (hlt.trans_le (min_le_right _ _))
        rcases lt_or_gt_of_ne hyne with hyx | hxy
        · exact ⟨by linarith, (hxd_eq ▸ hyx).le⟩
        · exact absurd hyK (hb₀.notMem_of_mem ⟨hxd_eq ▸ hxy, by linarith⟩)
    · refine exists_mem_inter_Icc_of_preperfect hK hxK U hU
        (lt_min (sub_pos.mpr hcx) (sub_pos.mpr hxd_lt)) fun y _ _ hlt ↦
        ⟨by linarith [(abs_lt.mp (hlt.trans_le (min_le_left _ _))).1],
         by linarith [(abs_lt.mp (hlt.trans_le (min_le_right _ _))).2]⟩

/-- If `c ∈ K` and `c ≤ d`, then `sInf (K ∩ [c, d]) = c`. -/
theorem csInf_inter_Icc_eq {K : Set ℝ} {c d : ℝ} (hc : c ∈ K) (hcd : c ≤ d) :
    sInf (K ∩ Set.Icc c d) = c :=
  IsLeast.csInf_eq ⟨⟨hc, left_mem_Icc.mpr hcd⟩, fun _ hx ↦ hx.2.1⟩

/-- If `d ∈ K` and `c ≤ d`, then `sSup (K ∩ [c, d]) = d`. -/
theorem csSup_inter_Icc_eq {K : Set ℝ} {c d : ℝ} (hd : d ∈ K) (hcd : c ≤ d) :
    sSup (K ∩ Set.Icc c d) = d :=
  IsGreatest.csSup_eq ⟨⟨hd, right_mem_Icc.mpr hcd⟩, fun _ hx ↦ hx.2.2⟩

/-- Bounded gaps of a gap-bounded section `K ∩ [c, d]` are precisely the bounded gaps of `K`
contained in `(c, d)`. -/
theorem boundedGap_inter_Icc_iff_of_gap_bounded {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {c d : ℝ} (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀) {a b : ℝ} :
    BoundedGap (K ∩ Set.Icc c d) a b ↔ BoundedGap K a b ∧ c < a ∧ b < d := by
  have hK' := isCantorSet_inter_Icc_of_gap_bounded hK hc hcd hleft hright
  have hc_inf : sInf (K ∩ Set.Icc c d) = c := csInf_inter_Icc_eq hc hcd.le
  have hd_sup : sSup (K ∩ Set.Icc c d) = d := csSup_inter_Icc_eq hd hcd.le
  constructor
  · intro hgap
    have hca : c < a := hc_inf ▸ csInf_lt_of_isBoundedGapEndpoint hK' (Or.inl ⟨b, hgap⟩)
    have hbd : b < d := hd_sup ▸ lt_csSup_of_isBoundedGapEndpoint hK' (Or.inr ⟨a, hgap⟩)
    exact ⟨⟨hgap.lt, hgap.left_mem.1, hgap.right_mem.1, Set.disjoint_left.mpr fun x hx hxK ↦
      hgap.notMem_of_mem hx ⟨hxK, (hca.trans hx.1).le, (hx.2.trans hbd).le⟩⟩, hca, hbd⟩
  · rintro ⟨hgap, hca, hbd⟩
    exact ⟨hgap.lt, ⟨hgap.left_mem, hca.le, (hgap.lt.trans hbd).le⟩,
      ⟨hgap.right_mem, (hca.trans hgap.lt).le, hbd.le⟩, hgap.disjoint.mono_right inter_subset_left⟩

/-- Preservation of right bridge endpoints on gap-bounded clopen sections `K ∩ [c, d]`. -/
theorem rightBridgeEndpoint_inter_Icc_eq {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {c d a b : ℝ} (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀ ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ b₀ - d)
    (hgap : BoundedGap K a b) (hca : c < a) (hbd : b < d) :
    rightBridgeEndpoint (K ∩ Set.Icc c d) b (b - a) = rightBridgeEndpoint K b (b - a) := by
  let K' := K ∩ Set.Icc c d
  have hK' := isCantorSet_inter_Icc_of_gap_bounded hK hc hcd hleft
    (hright.imp id fun ⟨b₀, hb₀, _⟩ ↦ ⟨b₀, hb₀⟩)
  have hb_gap : ∀ p q, BoundedGap K' p q ↔ BoundedGap K p q ∧ c < p ∧ q < d :=
    fun _ _ ↦ boundedGap_inter_Icc_iff_of_gap_bounded hK hc hd hcd hleft
      (hright.imp id fun ⟨b₀, hb₀, _⟩ ↦ ⟨b₀, hb₀⟩)
  have hd_sup : sSup K' = d := csSup_inter_Icc_eq hd hcd.le
  rcases hright with hd_eq | ⟨b₀, hb₀, hlen₀⟩
  · have hset : rightStoppingSet K' b (b - a) = rightStoppingSet K b (b - a) := by
      ext x; simp only [mem_rightStoppingSet_iff, hd_sup, ← hd_eq, hb_gap]; constructor
      · rintro (rfl | ⟨hbx, q, ⟨hq, _, _⟩, hlen⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hbx, q, hq, hlen⟩
      · rintro (rfl | ⟨hbx, q, hq, hlen⟩)
        · exact Or.inl rfl
        · have hqd : q < sSup K := lt_of_le_of_ne (le_csSup hK.isCompact.bddAbove hq.right_mem)
            fun h ↦ not_isRightGapEndpoint_csSup hK ⟨x, h ▸ hq⟩
          exact Or.inr ⟨hbx, q, ⟨hq, hca.trans (hgap.lt.trans hbx), hd_eq ▸ hqd⟩, hlen⟩
    simpa [rightBridgeEndpoint_def] using congrArg sInf hset
  · have hsub : rightStoppingSet K' b (b - a) ⊆ rightStoppingSet K b (b - a) := by
      rintro x hx
      rcases mem_rightStoppingSet_iff.mp hx with rfl | ⟨hbx, q, hq', hlen⟩
      · exact hd_sup ▸ Or.inr ⟨hbd, b₀, hb₀, hlen₀ a b hgap hca hbd⟩
      · exact Or.inr ⟨hbx, q, ((hb_gap x q).mp hq').1, hlen⟩
    refine le_antisymm (le_csInf (rightStoppingSet_nonempty K b (b - a)) fun x hx ↦ ?_)
      (csInf_le_csInf (rightStoppingSet_bddBelow hK.isCompact hK.nonempty b (b - a))
        (rightStoppingSet_nonempty K' b (b - a)) hsub)
    have hd_in : d ∈ rightStoppingSet K' b (b - a) := by rw [← hd_sup]; exact Set.mem_insert _ _
    rcases le_or_gt d x with hdx | hxd
    · exact (csInf_le (rightStoppingSet_bddBelow hK'.isCompact hK'.nonempty b (b - a)) hd_in).trans
        hdx
    · refine csInf_le (rightStoppingSet_bddBelow hK'.isCompact hK'.nonempty b (b - a)) ?_
      rcases mem_rightStoppingSet_iff.mp hx with rfl | ⟨hbx, q, hq, hlen⟩
      · exact absurd (le_csSup hK.isCompact.bddAbove hd) hxd.not_ge
      · have hqd : q < d := by
          rcases lt_trichotomy q d with hqd | rfl | hdq
          · exact hqd
          · exact absurd ⟨⟨b₀, hb₀⟩, ⟨x, hq⟩⟩ (not_isLeftGapEndpoint_and_isRightGapEndpoint hK)
          · exact absurd hd (hq.notMem_of_mem ⟨hxd, hdq⟩)
        exact Or.inr ⟨hbx, q, (hb_gap x q).mpr ⟨hq, hca.trans (hgap.lt.trans hbx), hqd⟩, hlen⟩

/-- Preservation of left bridge endpoints on gap-bounded clopen sections `K ∩ [c, d]`. -/
theorem leftBridgeEndpoint_inter_Icc_eq {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {c d a b : ℝ} (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ c - a₀)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀)
    (hgap : BoundedGap K a b) (hca : c < a) (hbd : b < d) :
    leftBridgeEndpoint (K ∩ Set.Icc c d) a (b - a) = leftBridgeEndpoint K a (b - a) := by
  have hK' := isCantorSet_inter_Icc_of_gap_bounded hK hc hcd
    (hleft.imp id fun ⟨a₀, ha₀, _⟩ ↦ ⟨a₀, ha₀⟩) hright
  have himg : Neg.neg '' (K ∩ Set.Icc c d) = (Neg.neg '' K) ∩ Set.Icc (-d) (-c) := by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨x, ⟨hxK, hcx, hxd⟩, hy⟩ ↦ ⟨⟨x, hxK, hy⟩, by linarith, by linarith⟩,
      fun ⟨⟨x, hxK, hy⟩, hdy, hyc⟩ ↦ ⟨x, ⟨hxK, by linarith [hyc, hy], by linarith [hdy, hy]⟩, hy⟩⟩
  have hleft_neg : -c = sSup (Neg.neg '' K) ∨ ∃ b₀' : ℝ, BoundedGap (Neg.neg '' K) (-c) b₀' ∧
      ∀ p q : ℝ, BoundedGap (Neg.neg '' K) p q → -d < p → q < -c → q - p ≤ b₀' - (-c) := by
    rcases hleft with rfl | ⟨a₀, ha₀, hlen₀⟩
    · exact Or.inl (sSup_neg_image hK.isCompact hK.nonempty).symm
    · refine Or.inr
        ⟨-a₀, boundedGap_neg_image_iff.mpr (by simpa using ha₀), fun p q hpq hdp hqc ↦ ?_⟩
      linarith [hlen₀ (-q) (-p) (boundedGap_neg_image_iff.mp hpq) (by linarith) (by linarith)]
  have hright_neg : -d = sInf (Neg.neg '' K) ∨ ∃ a₀' : ℝ, BoundedGap (Neg.neg '' K) a₀' (-d) := by
    rcases hright with rfl | ⟨b₀, hb₀⟩
    · exact Or.inl (sInf_neg_image hK.isCompact hK.nonempty).symm
    · exact Or.inr ⟨-b₀, boundedGap_neg_image_iff.mpr (by simpa using hb₀)⟩
  have hbridge_neg := rightBridgeEndpoint_inter_Icc_eq (isCantorSet_neg_image_iff.mpr hK)
    (⟨d, hd, rfl⟩ : -d ∈ Neg.neg '' K) (⟨c, hc, rfl⟩ : -c ∈ Neg.neg '' K) (neg_lt_neg hcd)
    hright_neg hleft_neg (boundedGap_neg_image_iff.mpr (by simpa using hgap))
    (neg_lt_neg hbd) (neg_lt_neg hca)
  have hL1 := rightBridgeEndpoint_neg_image hK'.isCompact hK'.nonempty (-a) (b - a)
  have hL2 := rightBridgeEndpoint_neg_image hK.isCompact hK.nonempty (-a) (b - a)
  rw [neg_neg, himg] at hL1; rw [neg_neg] at hL2
  rw [show -a - -b = b - a by ring] at hbridge_neg
  linarith

private lemma inter_Icc_section_isCantorSet {K : Set ℝ} (hK : Descriptive.IsCantorSet K)
    {c d : ℝ} (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ c - a₀)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀ ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ b₀ - d) :
    Descriptive.IsCantorSet (K ∩ Set.Icc c d) ∧
      (∀ a b, BoundedGap (K ∩ Set.Icc c d) a b ↔ BoundedGap K a b ∧ c < a ∧ b < d) :=
  let hleft₀ : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c :=
    hleft.imp id fun ⟨a₀, ha₀, _⟩ ↦ ⟨a₀, ha₀⟩
  let hright₀ : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀ :=
    hright.imp id fun ⟨b₀, hb₀, _⟩ ↦ ⟨b₀, hb₀⟩
  ⟨isCantorSet_inter_Icc_of_gap_bounded hK hc hcd hleft₀ hright₀,
   fun _ _ ↦ boundedGap_inter_Icc_iff_of_gap_bounded hK hc hd hcd hleft₀ hright₀⟩

/-- On a gap-bounded clopen section `K' = K ∩ [c, d]`, bridges agree with those of `K`. -/
theorem bridge_inter_Icc_eq {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {c d : ℝ}
    (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ c - a₀)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀ ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ b₀ - d)
    {u : ℝ} (hu : IsBoundedGapEndpoint (K ∩ Set.Icc c d) u) :
    bridge (K ∩ Set.Icc c d) u = bridge K u := by
  obtain ⟨hK', hb⟩ := inter_Icc_section_isCantorSet hK hc hd hcd hleft hright
  rcases hu with ⟨b, hgap'⟩ | ⟨a, hgap'⟩
  · obtain ⟨hgap, hcu, hbd⟩ := (hb u b).mp hgap'
    rw [bridge_of_boundedGap_left_of_isCantorSet hK' hgap',
      bridge_of_boundedGap_left_of_isCantorSet hK hgap, leftBridge_def, leftBridge_def,
      leftBridgeEndpoint_inter_Icc_eq hK hc hd hcd hleft
        (hright.imp id fun ⟨b₀, hb₀, _⟩ ↦ ⟨b₀, hb₀⟩) hgap hcu hbd]
  · obtain ⟨hgap, hca, hud⟩ := (hb a u).mp hgap'
    rw [bridge_of_boundedGap_right hgap', bridge_of_boundedGap_right hgap,
      rightBridge_def, rightBridge_def,
      rightBridgeEndpoint_inter_Icc_eq hK hc hd hcd
        (hleft.imp id fun ⟨a₀, ha₀, _⟩ ↦ ⟨a₀, ha₀⟩) hright hgap hca hud]

/-- On a gap-bounded clopen section `K' = K ∩ [c, d]`, local thicknesses agree with those of `K`.
-/
theorem localThickness_inter_Icc_eq {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {c d : ℝ}
    (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ c - a₀)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀ ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ b₀ - d)
    {u : ℝ} (hu : IsBoundedGapEndpoint (K ∩ Set.Icc c d) u) :
    localThickness (K ∩ Set.Icc c d) u = localThickness K u := by
  obtain ⟨hK', hb⟩ := inter_Icc_section_isCantorSet hK hc hd hcd hleft hright
  rcases hu with ⟨b, hgap'⟩ | ⟨a, hgap'⟩
  · obtain ⟨hgap, hcu, hbd⟩ := (hb u b).mp hgap'
    rw [localThickness_of_boundedGap_left_of_isCantorSet hK' hgap',
      localThickness_of_boundedGap_left_of_isCantorSet hK hgap,
      leftBridgeEndpoint_inter_Icc_eq hK hc hd hcd hleft
        (hright.imp id fun ⟨b₀, hb₀, _⟩ ↦ ⟨b₀, hb₀⟩) hgap hcu hbd]
  · obtain ⟨hgap, hca, hud⟩ := (hb a u).mp hgap'
    rw [localThickness_of_boundedGap_right hgap', localThickness_of_boundedGap_right hgap,
      rightBridgeEndpoint_inter_Icc_eq hK hc hd hcd
        (hleft.imp id fun ⟨a₀, ha₀, _⟩ ↦ ⟨a₀, ha₀⟩) hright hgap hca hud]

/-- Thickness monotonicity on gap-bounded clopen sections: `τ(K) ≤ τ(K ∩ [c, d])`. -/
theorem thickness_le_thickness_inter_Icc {K : Set ℝ} (hK : Descriptive.IsCantorSet K) {c d : ℝ}
    (hc : c ∈ K) (hd : d ∈ K) (hcd : c < d)
    (hleft : c = sInf K ∨ ∃ a₀ : ℝ, BoundedGap K a₀ c ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ c - a₀)
    (hright : d = sSup K ∨ ∃ b₀ : ℝ, BoundedGap K d b₀ ∧
      ∀ p q : ℝ, BoundedGap K p q → c < p → q < d → q - p ≤ b₀ - d) :
    thickness K ≤ thickness (K ∩ Set.Icc c d) := by
  obtain ⟨hK', hb⟩ := inter_Icc_section_isCantorSet hK hc hd hcd hleft hright
  refine (le_thickness_iff hK').mpr fun u hu' ↦ ?_
  have hu : IsBoundedGapEndpoint K u := by
    rcases hu' with ⟨b, hgap'⟩ | ⟨a, hgap'⟩
    · exact Or.inl ⟨b, ((hb u b).mp hgap').1⟩
    · exact Or.inr ⟨a, ((hb a u).mp hgap').1⟩
  rw [localThickness_inter_Icc_eq hK hc hd hcd hleft hright hu']
  exact thickness_le_localThickness hK hu

end ClopenSections

end PaperLib.Dynamics
