module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankTwentyFour
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.Shell
import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform

/-!
# Theta-Series Shell Counts and Mod-`2L` Norm-`8` Orthogonal Frames in Rank `24`

This module establishes the first half of Conway's uniqueness proof (under standard Lean
axioms) for rootless even
unimodular `ℤ`-lattices `L` of rank `24`:

1. **Exact low-weight representation numbers**:
   Using `ZLattice.IsEven.representationNumber_four_of_rootless` and
   `ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four` together with
   `τ(2) = -24`, `τ(3) = 252`, and `τ(4) = -1472`, we prove `r_L(2) = 0`, `r_L(4) = 196560`,
   `r_L(6) = 16773120`, and `r_L(8) = 398034000`.
2. **Mod-`2L` coset geometry and orthogonal norm-`8` frame extraction**:
   In `L ⧸ 2L` (`|L ⧸ 2L| = 2^24 = 16777216`), distinct non-antipodal lattice vectors `u, v` in the
   same `2L`-coset satisfy `16 ≤ ‖u‖^2 + ‖v‖^2`, with equality `‖u‖^2 = ‖v‖^2 = 8` forcing
   `⟪u, v⟫ = 0`. Counting the disjoint images of `{0}`, the norm-`4` shell (`98280` cosets), and the
   norm-`6` shell (`8386560` cosets) leaves at most `8292375` cosets for the `398034000 =
   48 * 8292375` norm-`8` vectors, producing a single `2L`-coset containing `24` pairwise orthogonal
   norm-`8` vectors `f : Fin 24 → L`.

## Main declarations

* `EuclideanGeometry.representationNumber_two_of_four_le_norm_sq`,
  `EuclideanGeometry.representationNumber_four_of_four_le_norm_sq`,
  `EuclideanGeometry.representationNumber_six_of_four_le_norm_sq`,
  `EuclideanGeometry.representationNumber_eight_of_four_le_norm_sq`.
* `EuclideanGeometry.IsNormEightFrame`,
  `EuclideanGeometry.exists_isNormEightFrame_of_four_le_norm_sq`.
-/

public section

open ModularForm Module Submodule UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators Pointwise RealInnerProductSpace

namespace EuclideanGeometry

section ShellCounts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
/-- A lattice whose nonzero vectors all have squared norm at least `4` has zero vectors of squared
norm `2`. -/
theorem representationNumber_two_of_four_le_norm_sq
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ZLattice.representationNumber L 2 = 0 := by
  rw [ZLattice.representationNumber_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  intro v hv
  rw [ZLattice.mem_shell] at hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    norm_num at hv
  have hge4 := hmin v hv.1 hv0
  linarith [hv.2]

/-- Every rootless (`∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖^2`) even unimodular `ℤ`-lattice of rank `24` has
`196560` vectors of squared norm `4`. -/
theorem representationNumber_four_of_four_le_norm_sq (hEven : ZLattice.IsEven L)
    (hUnimod : ZLattice.IsUnimodular L) (hr : Module.finrank ℝ E = 24)
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ZLattice.representationNumber L 4 = 196560 :=
  hEven.representationNumber_four_of_rootless hUnimod hr
    (representationNumber_two_of_four_le_norm_sq hmin)

private lemma sigma_eleven_three : σ 11 3 = 177148 := by
  have hd : Nat.divisors 3 = {1, 3} := Nat.Prime.divisors (by decide)
  simp [ArithmeticFunction.sigma_apply, hd]

private lemma sigma_eleven_four : σ 11 4 = 4196353 := by
  have hd : Nat.divisors 4 = {1, 2, 4} := by decide
  simp [ArithmeticFunction.sigma_apply, hd]

private lemma discriminant_coeff_four :
    (qExpansion 1 ModularForm.discriminant).coeff 4 = -1472 := by
  have h := TauCeti.ModularForm.discriminant_qExpansion_coeff_prime_pow_add_two
    (p := 2) (by decide) 0
  norm_num [discriminant_qExpansion_coeff_one,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_two] at h
  exact h

/-- Every rootless even unimodular `ℤ`-lattice of rank `24` has `16773120` vectors of squared norm
`6`. -/
theorem representationNumber_six_of_four_le_norm_sq (hEven : ZLattice.IsEven L)
    (hUnimod : ZLattice.IsUnimodular L) (hr : Module.finrank ℝ E = 24)
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ZLattice.representationNumber L 6 = 16773120 := by
  have h := hEven.representationNumber_two_mul_of_finrank_eq_twenty_four hUnimod hr
    (m := 3) (by decide)
  norm_num [representationNumber_two_of_four_le_norm_sq hmin, sigma_eleven_three,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_three] at h
  exact_mod_cast h

/-- Every rootless even unimodular `ℤ`-lattice of rank `24` has `398034000` vectors of squared norm
`8`. -/
theorem representationNumber_eight_of_four_le_norm_sq (hEven : ZLattice.IsEven L)
    (hUnimod : ZLattice.IsUnimodular L) (hr : Module.finrank ℝ E = 24)
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ZLattice.representationNumber L 8 = 398034000 := by
  have h := hEven.representationNumber_two_mul_of_finrank_eq_twenty_four hUnimod hr
    (m := 4) (by decide)
  norm_num [representationNumber_two_of_four_le_norm_sq hmin, sigma_eleven_four,
    discriminant_coeff_four] at h
  exact_mod_cast h

end ShellCounts

/-! ### Mod-`2L` coset separation and norm-`8` orthogonal frames -/

section NormEightFrame

/-- A `24`-tuple `f : Fin 24 → L` is a Conway norm-`8` frame for `L` if the vectors `f i` have
squared norm `8`, are pairwise orthogonal, and all lie in a single coset of `2L`. -/
def IsNormEightFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (f : Fin 24 → L) : Prop :=
  (∀ i j : Fin 24, ⟪(f i : E), (f j : E)⟫ = if i = j then 8 else 0) ∧
  (∀ i j : Fin 24, ∃ w : L, (2 : ℕ) • w = f i - f j)

/-- Unfolding identity for `EuclideanGeometry.IsNormEightFrame`. -/
theorem isNormEightFrame_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (f : Fin 24 → L) :
    IsNormEightFrame L f ↔
      (∀ i j : Fin 24, ⟪(f i : E), (f j : E)⟫ = if i = j then 8 else 0) ∧
      (∀ i j : Fin 24, ∃ w : L, (2 : ℕ) • w = f i - f j) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma sixteen_le_norm_sq_of_mem_two_smul
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) {z : L} (hz0 : z ≠ 0)
    (hz2 : z ∈ ((2 : ℝ) • L).submoduleOf L) :
    16 ≤ ‖(z : E)‖ ^ 2 := by
  obtain ⟨w, hw_eq⟩ := ZLattice.mem_smul_submoduleOf_iff.mp hz2
  have hcoe : (z : E) = (2 : ℝ) • (w : E) := by
    rw [← hw_eq, Submodule.coe_smul_of_tower, two_nsmul, two_smul]
  have hw0 : (w : E) ≠ 0 := by
    intro h0
    apply hz0
    apply Subtype.ext
    rw [hcoe, h0, smul_zero, Submodule.coe_zero]
  have hw4 : 4 ≤ ‖(w : E)‖ ^ 2 := hmin w.1 w.2 hw0
  have hnorm : ‖(z : E)‖ ^ 2 = 4 * ‖(w : E)‖ ^ 2 := by
    rw [hcoe, norm_smul, Real.norm_ofNat]
    ring
  linarith

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma coset_pair_norm_sum_and_orth
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) {u v : L}
    (hquot : (Submodule.Quotient.mk u : L ⧸ ((2 : ℝ) • L).submoduleOf L) =
      Submodule.Quotient.mk v)
    (hne : u ≠ v) (hneg : u ≠ -v) :
    16 ≤ ‖(u : E)‖ ^ 2 + ‖(v : E)‖ ^ 2 ∧
    (‖(u : E)‖ ^ 2 = 8 → ‖(v : E)‖ ^ 2 = 8 → ⟪(u : E), (v : E)⟫ = 0) := by
  have hsub_mem : u - v ∈ ((2 : ℝ) • L).submoduleOf L :=
    (Submodule.Quotient.eq (((2 : ℝ) • L).submoduleOf L)).mp hquot
  have hadd_mem : u + v ∈ ((2 : ℝ) • L).submoduleOf L := by
    obtain ⟨w, hw⟩ := ZLattice.mem_smul_submoduleOf_iff.mp hsub_mem
    refine ZLattice.mem_smul_submoduleOf_iff.mpr ⟨w + v, ?_⟩
    rw [smul_add, hw, two_nsmul]
    abel
  have hsub16 : 16 ≤ ‖(u : E) - (v : E)‖ ^ 2 :=
    sixteen_le_norm_sq_of_mem_two_smul hmin (sub_ne_zero.mpr hne) hsub_mem
  have hadd_ne : u + v ≠ 0 := fun h0 ↦ hneg (eq_neg_of_add_eq_zero_left h0)
  have hadd16 : 16 ≤ ‖(u : E) + (v : E)‖ ^ 2 :=
    sixteen_le_norm_sq_of_mem_two_smul hmin hadd_ne hadd_mem
  have hp_add := norm_add_sq_real (u : E) (v : E)
  have hp_sub := norm_sub_sq_real (u : E) (v : E)
  refine ⟨by linarith, fun hu8 hv8 ↦ by linarith⟩

variable (L) in
private noncomputable def shellFinset (t : ℝ) : Finset L :=
  (ZLattice.finite_shell L t).toFinset.preimage Subtype.val Subtype.val_injective.injOn

private lemma mem_shellFinset_iff {t : ℝ} {x : L} :
    x ∈ shellFinset L t ↔ ‖(x : E)‖ ^ 2 = t := by
  simp [shellFinset, ZLattice.mem_shell]

variable (L) in
private lemma card_shellFinset (t : ℝ) :
    (shellFinset L t).card = ZLattice.representationNumber L t := by
  classical
  rw [ZLattice.representationNumber_def, ← Set.ncard_coe_finset (shellFinset L t)]
  have himg : Subtype.val '' (shellFinset L t : Set L) = ZLattice.shell L t := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, ZLattice.mem_shell]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, mem_shellFinset_iff.mp hx⟩
    · rintro ⟨hvL, hvt⟩
      exact ⟨⟨v, hvL⟩, mem_shellFinset_iff.mpr hvt, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma zero_notMem_image_shellFinset
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) {t : ℝ} (ht0 : 0 < t) (ht16 : t < 16)
    [DecidableEq (L ⧸ ((2 : ℝ) • L).submoduleOf L)] :
    (0 : L ⧸ ((2 : ℝ) • L).submoduleOf L) ∉
      (shellFinset L t).image
        (Submodule.Quotient.mk : L → L ⧸ ((2 : ℝ) • L).submoduleOf L) := by
  intro hmem
  obtain ⟨u, hu_mem, hu_zero⟩ := Finset.mem_image.mp hmem
  have hut : ‖(u : E)‖ ^ 2 = t := mem_shellFinset_iff.mp hu_mem
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hut
    linarith
  have hmem2 : u ∈ ((2 : ℝ) • L).submoduleOf L :=
    (Submodule.Quotient.mk_eq_zero _).mp hu_zero
  have h16 := sixteen_le_norm_sq_of_mem_two_smul hmin hu0 hmem2
  linarith

private lemma two_mul_card_image_shellFinset
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) {t : ℝ} (ht0 : 0 < t) (ht8 : t < 8)
    [DecidableEq (L ⧸ ((2 : ℝ) • L).submoduleOf L)] :
    2 * ((shellFinset L t).image
      (Submodule.Quotient.mk : L → L ⧸ ((2 : ℝ) • L).submoduleOf L)).card =
      (shellFinset L t).card := by
  classical
  let π : L → L ⧸ ((2 : ℝ) • L).submoduleOf L := Submodule.Quotient.mk
  rw [Finset.card_eq_sum_card_image π (shellFinset L t)]
  have hfib : ∀ q ∈ (shellFinset L t).image π,
      ((shellFinset L t).filter fun x ↦ π x = q).card = 2 := by
    intro q hq
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hq
    have hut : ‖(u : E)‖ ^ 2 = t := mem_shellFinset_iff.mp hu_mem
    have hne_neg : u ≠ -u := by
      intro h_eq
      have h2u : (2 : ℝ) • (u : E) = 0 := by
        have hval : (u : E) + (u : E) = 0 := by
          have := congrArg Subtype.val h_eq
          simpa [eq_neg_iff_add_eq_zero] using this
        simpa [two_smul] using hval
      have hu0 : (u : E) = 0 := (smul_eq_zero.mp h2u).resolve_left (by norm_num)
      simp [hu0] at hut
      linarith
    have hset : ((shellFinset L t).filter fun x ↦ π x = π u) = {u, -u} := by
      ext v
      simp only [Finset.mem_filter, mem_shellFinset_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hvt, hp⟩ ↦ ?_, ?_⟩
      · by_contra! hboth
        have h16 := (coset_pair_norm_sum_and_orth hmin hp hboth.1 hboth.2).1
        linarith
      · rintro (rfl | rfl)
        · exact ⟨hut, rfl⟩
        · refine ⟨by rw [Submodule.coe_neg, norm_neg]; exact hut, ?_⟩
          rw [Submodule.Quotient.eq]
          exact ZLattice.mem_smul_submoduleOf_iff.mpr ⟨-u, by rw [two_nsmul, sub_eq_add_neg]⟩
    rw [hset, Finset.card_pair hne_neg]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma disjoint_image_shellFinset
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) {s t : ℝ} (hst : s ≠ t) (hsum : s + t < 16)
    [DecidableEq (L ⧸ ((2 : ℝ) • L).submoduleOf L)] :
    Disjoint
      ((shellFinset L s).image (Submodule.Quotient.mk : L → L ⧸ ((2 : ℝ) • L).submoduleOf L))
      ((shellFinset L t).image (Submodule.Quotient.mk : L → L ⧸ ((2 : ℝ) • L).submoduleOf L)) := by
  rw [Finset.disjoint_left]
  intro q hqs hqt
  obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hqs
  obtain ⟨v, hvt, huv⟩ := Finset.mem_image.mp hqt
  have hns : ‖(u : E)‖ ^ 2 = s := mem_shellFinset_iff.mp hus
  have hnt : ‖(v : E)‖ ^ 2 = t := mem_shellFinset_iff.mp hvt
  have hne : u ≠ v := fun h ↦ hst (by rw [← hns, ← hnt, h])
  have hneg : u ≠ -v := fun h ↦ hst (by rw [← hns, ← hnt, h]; simp)
  have h16 := (coset_pair_norm_sum_and_orth hmin huv.symm hne hneg).1
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma greedy_nonAntipodal_family {F : Finset L}
    (hF : 47 ≤ F.card) :
    ∀ n : ℕ, n ≤ 24 →
      ∃ g : Fin n → L,
        (∀ i : Fin n, g i ∈ F) ∧
        (∀ i j : Fin n, i ≠ j → g i ≠ g j ∧ g i ≠ -g j) := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨g, hgF, hgp⟩ := ih (by omega)
    let forb : Finset L := (Finset.univ.image g) ∪ (Finset.univ.image fun i ↦ -g i)
    have hforb_card : forb.card < F.card := by
      have hc1 : (Finset.univ.image g).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have hc2 : (Finset.univ.image fun i ↦ -g i).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have hu : forb.card ≤ (Finset.univ.image g).card +
          (Finset.univ.image fun i ↦ -g i).card := Finset.card_union_le _ _
      omega
    obtain ⟨x, hxF, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_card
    have hx_ne : ∀ i : Fin m, x ≠ g i ∧ x ≠ -g i := by
      intro i
      refine ⟨fun h ↦ hx_not ?_, fun h ↦ hx_not ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
    let g' : Fin (m + 1) → L := Fin.snoc g x
    refine ⟨g', ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa [g'] using hxF) (fun k ↦ by simpa [g'] using hgF k) i
    · intro i j
      refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun b _ ↦ ?_) j
        simpa [g'] using hx_ne b
      · refine Fin.lastCases ?_ (fun b hab ↦ ?_) j
        · intro _
          obtain ⟨h1, h2⟩ := hx_ne a
          dsimp only [g']
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          refine ⟨fun h ↦ h1 h.symm, fun h ↦ h2 ?_⟩
          simpa using congrArg Neg.neg h.symm
        · have hab' : a ≠ b := fun h ↦ hab (congrArg Fin.castSucc h)
          simpa [g'] using hgp a b hab'

/-- Every rootless even unimodular `ℤ`-lattice `L` of rank `24` contains a Conway norm-`8`
orthogonal frame `f : Fin 24 → L` in a single coset of `2L`. -/
theorem exists_isNormEightFrame_of_four_le_norm_sq [IsZLattice ℝ L] (hEven : ZLattice.IsEven L)
    (hUnimod : ZLattice.IsUnimodular L) (hr : Module.finrank ℝ E = 24)
    (hmin : ∀ x ∈ L, x ≠ 0 → 4 ≤ ‖x‖ ^ 2) :
    ∃ f : Fin 24 → L, IsNormEightFrame L f := by
  classical
  let Q₂ := L ⧸ ((2 : ℝ) • L).submoduleOf L
  let π : L → Q₂ := Submodule.Quotient.mk
  have hQ₂_card : Nat.card Q₂ = 16777216 := by
    have hc := ZLattice.card_quotient_smul_submoduleOf L 2
    rw [hr] at hc
    norm_num at hc
    exact hc
  have _ : Finite Q₂ := Nat.finite_of_card_ne_zero (by omega)
  have hcard4 : (shellFinset L 4).card = 196560 := by
    rw [card_shellFinset, representationNumber_four_of_four_le_norm_sq hEven hUnimod hr hmin]
  have hcard6 : (shellFinset L 6).card = 16773120 := by
    rw [card_shellFinset, representationNumber_six_of_four_le_norm_sq hEven hUnimod hr hmin]
  have hcard8 : (shellFinset L 8).card = 398034000 := by
    rw [card_shellFinset, representationNumber_eight_of_four_le_norm_sq hEven hUnimod hr hmin]
  let I₄ : Finset Q₂ := (shellFinset L 4).image π
  let I₆ : Finset Q₂ := (shellFinset L 6).image π
  let I₈ : Finset Q₂ := (shellFinset L 8).image π
  have hI4_card : I₄.card = 98280 := by
    have h2 := two_mul_card_image_shellFinset hmin (t := 4) (by norm_num) (by norm_num)
    change 2 * I₄.card = (shellFinset L 4).card at h2
    omega
  have hI6_card : I₆.card = 8386560 := by
    have h2 := two_mul_card_image_shellFinset hmin (t := 6) (by norm_num) (by norm_num)
    change 2 * I₆.card = (shellFinset L 6).card at h2
    omega
  have hz4 : (0 : Q₂) ∉ I₄ :=
    zero_notMem_image_shellFinset hmin (t := 4) (by norm_num) (by norm_num)
  have hz6 : (0 : Q₂) ∉ I₆ :=
    zero_notMem_image_shellFinset hmin (t := 6) (by norm_num) (by norm_num)
  have hz8 : (0 : Q₂) ∉ I₈ :=
    zero_notMem_image_shellFinset hmin (t := 8) (by norm_num) (by norm_num)
  have hd46 : Disjoint I₄ I₆ :=
    disjoint_image_shellFinset hmin (by norm_num) (by norm_num)
  have hd48 : Disjoint I₄ I₈ :=
    disjoint_image_shellFinset hmin (by norm_num) (by norm_num)
  have hd68 : Disjoint I₆ I₈ :=
    disjoint_image_shellFinset hmin (by norm_num) (by norm_num)
  have hI8_le : I₈.card ≤ 8292375 := by
    let U : Finset Q₂ := ({0} : Finset Q₂) ∪ I₄ ∪ I₆ ∪ I₈
    have hU_le : U.card ≤ Nat.card Q₂ := by
      have hnc : Nat.card (U : Set Q₂) = U.card := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [← hnc]
      exact Finite.card_subtype_le (· ∈ (U : Set Q₂))
    have hd_04 : Disjoint ({0} : Finset Q₂) I₄ := Finset.disjoint_singleton_left.mpr hz4
    have hd_046 : Disjoint (({0} : Finset Q₂) ∪ I₄) I₆ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hz6, hd46⟩
    have hd_all : Disjoint (({0} : Finset Q₂) ∪ I₄ ∪ I₆) I₈ :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hz8, hd48⟩, hd68⟩
    have hU_eq : U.card = 1 + I₄.card + I₆.card + I₈.card := by
      dsimp only [U]
      rw [Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hd_046,
        Finset.card_union_of_disjoint hd_04, Finset.card_singleton]
    omega
  have hex_q : ∃ q₀ ∈ I₈, 47 ≤ ((shellFinset L 8).filter fun x ↦ π x = q₀).card := by
    by_contra! hall
    have hsum := Finset.card_eq_sum_card_image π (shellFinset L 8)
    change (shellFinset L 8).card = ∑ q ∈ I₈, ((shellFinset L 8).filter fun x ↦ π x = q).card
      at hsum
    have hle : (∑ q ∈ I₈, ((shellFinset L 8).filter fun x ↦ π x = q).card) ≤
        ∑ _q ∈ I₈, 46 := Finset.sum_le_sum fun q hq ↦ Nat.le_of_lt_succ (hall q hq)
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega
  obtain ⟨q₀, _, hq₀_card⟩ := hex_q
  obtain ⟨f, hf_mem, hf_pair⟩ := greedy_nonAntipodal_family hq₀_card 24 le_rfl
  refine ⟨f, ?_, ?_⟩
  · intro i j
    have hfi := Finset.mem_filter.mp (hf_mem i)
    have hfj := Finset.mem_filter.mp (hf_mem j)
    have hni : ‖(f i : E)‖ ^ 2 = 8 := mem_shellFinset_iff.mp hfi.1
    have hnj : ‖(f j : E)‖ ^ 2 = 8 := mem_shellFinset_iff.mp hfj.1
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hni]
    · rw [ite_eq_right hij]
      obtain ⟨hne, hneg⟩ := hf_pair i j hij
      exact (coset_pair_norm_sum_and_orth hmin (hfi.2.trans hfj.2.symm) hne hneg).2 hni hnj
  · intro i j
    have hfi := (Finset.mem_filter.mp (hf_mem i)).2
    have hfj := (Finset.mem_filter.mp (hf_mem j)).2
    have hquot : π (f i) = π (f j) := hfi.trans hfj.symm
    exact ZLattice.mem_smul_submoduleOf_iff.mp ((Submodule.Quotient.eq _).mp hquot)

/-- Witness that `Fin 24 → ℝ` is nontrivial. -/
instance nontrivial_real_fin24_normEight : Nontrivial (Fin 24 → ℝ) := inferInstance

end NormEightFrame

end EuclideanGeometry
