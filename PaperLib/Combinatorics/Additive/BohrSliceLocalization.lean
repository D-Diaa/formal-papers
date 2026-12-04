module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.BohrRegularity

/-!
# Multi-Scale Regular Bohr-Set Slice Localization on Prime `ZMod p`

This module develops translation-invariant linear-equation solution counts on cyclic groups `ZMod q`
together with multi-scale regular Bohr-set slice localization and heavy-sumset solution counting on
prime `ZMod p`:

1. **Solution counts (`ZMod.linEqSolCount`)**: subset monotonicity and translation invariance for
   zero-sum coefficient tuples `∑ i, c i = 0`.
2. **Dilated regular Bohr sets (`ZMod.IsRegularBohrSet`)**: preservation of Bourgain regularity
   under invertible scalar multiplication on prime `ZMod p`, additive closure of Bohr radii
   (`ZMod.sum_mem_bohrSet`), and density-increment pullback onto unit-dilated frequency sets
   (`ZMod.translate_bohrSet_density_increment`).
3. **Simultaneous interior Bohr slices (`ZMod.exists_simultaneous_bohr_slices_or_increment`)**:
   either a rank-preserving regular Bohr-set density increment occurs, or a single translate
   `A - t₀` admits simultaneous dense interior slices across all `s` scaled Bohr scales.
4. **Heavy-remainder solution lower bound (`ZMod.linEqSolCount_ge_of_heavy_remainder`)**: when a
   popular sumset `L` captures at least `1 / 8` of difference pairs for every remainder tuple, the
   set `A'` contains at least `(α ^ s / 2 ^ (s + 4)) * |B_rem| ^ (s - 1)` solutions.

## Main declarations

* `ZMod.linEqSolCount`: count of solutions `x ∈ A^s` to `∑ i, c i * x i = 0` in `ZMod q`.
* `ZMod.linEqSolCount_mono`, `ZMod.linEqSolCount_image_add_left`, `ZMod.linEqSolCount_image_sub`:
  subset monotonicity and translation invariance.
* `ZMod.IsRegularBohrSet`, `ZMod.isRegularBohrSet_empty`: Bourgain regularity predicate on `ZMod q`.
* `ZMod.sum_mem_bohrSet`: finite sums of Bohr-set elements lie in a scaled Bohr set.
* `ZMod.translate_bohrSet_density_increment`: pullback of a dilated translate intersection to a
  rank-preserving regular Bohr-set density increment.
* `ZMod.exists_simultaneous_bohr_slices_or_increment`: multi-scale regular Bohr-set slice dichotomy.
* `ZMod.linEqSolCount_ge_of_heavy_remainder`: heavy-sumset lower bound on `ZMod.linEqSolCount`.
-/

@[expose] public section

open scoped BigOperators

namespace ZMod

section SolutionCount

/-- Unweighted count of solutions `x ∈ A^s` to `∑ i : Fin s, c i * x i = 0` in `ZMod q`. -/
def linEqSolCount {q s : ℕ} (c : Fin s → ZMod q) (A : Finset (ZMod q)) : ℕ :=
  ((Fintype.piFinset fun _ : Fin s ↦ A).filter fun x ↦ ∑ i, c i * x i = 0).card

/-- Definitional unfolding of `ZMod.linEqSolCount`. -/
theorem linEqSolCount_def {q s : ℕ} (c : Fin s → ZMod q) (A : Finset (ZMod q)) :
    linEqSolCount c A =
      ((Fintype.piFinset fun _ : Fin s ↦ A).filter fun x ↦ ∑ i, c i * x i = 0).card := rfl

/-- Subset monotonicity of `ZMod.linEqSolCount`. -/
theorem linEqSolCount_mono {q s : ℕ} (c : Fin s → ZMod q) {A B : Finset (ZMod q)} (hAB : A ⊆ B) :
    linEqSolCount c A ≤ linEqSolCount c B := by
  rw [linEqSolCount_def, linEqSolCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
  exact ⟨fun i ↦ hAB (hx.1 i), hx.2⟩

/-- Left-translation invariance of `ZMod.linEqSolCount` when `∑ i, c i = 0`. -/
theorem linEqSolCount_image_add_left {q s : ℕ} {c : Fin s → ZMod q} (hc_sum : ∑ i, c i = 0)
    (t : ZMod q) (A : Finset (ZMod q)) :
    linEqSolCount c (A.image (t + ·)) = linEqSolCount c A := by
  rw [linEqSolCount_def, linEqSolCount_def]
  refine Finset.card_bij' (fun x _ i ↦ x i - t) (fun x _ i ↦ t + x i) ?_ ?_
    (fun x _ ↦ by ext i; ring) (fun x _ ↦ by ext i; ring)
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image] at hx ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hx.1 i
      rw [← hyx, add_sub_cancel_left]
      exact hy
    · have hsum : ∑ i, c i * (x i - t) = ∑ i, c i * x i - (∑ i, c i) * t := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsum, hx.2, hc_sum, zero_mul, sub_zero]
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image] at hx ⊢
    refine ⟨fun i ↦ ⟨x i, hx.1 i, rfl⟩, ?_⟩
    have hsum : ∑ i, c i * (t + x i) = (∑ i, c i) * t + ∑ i, c i * x i := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum, hx.2, hc_sum, zero_mul, zero_add]

/-- Right-subtraction invariance of `ZMod.linEqSolCount` when `∑ i, c i = 0`. -/
theorem linEqSolCount_image_sub {q s : ℕ} {c : Fin s → ZMod q} (hc_sum : ∑ i, c i = 0)
    (t : ZMod q) (A : Finset (ZMod q)) :
    linEqSolCount c (A.image (· - t)) = linEqSolCount c A := by
  have heq : A.image (· - t) = A.image ((-t) + ·) := by
    simp_rw [sub_eq_neg_add]
  rw [heq, linEqSolCount_image_add_left hc_sum]

end SolutionCount

section DilatedBohrSets

/-- Bourgain regularity of a cyclic Bohr set `bohrSet q Γ ρ`: for every small relative dilation
`0 < κ ≤ (1000 * (|Γ| + 1))⁻¹`, the boundary annulus has cardinality at most
`600 * |Γ| * κ * |bohrSet q Γ ρ|`. -/
def IsRegularBohrSet {q : ℕ} [NeZero q] (Γ : Finset (ZMod q)) (ρ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ →
    ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
      600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ)

/-- The empty-frequency Bohr set `bohrSet q ∅ ρ = univ` is Bourgain-regular at every radius `ρ`. -/
theorem isRegularBohrSet_empty {q : ℕ} [NeZero q] (ρ : ℝ) :
    IsRegularBohrSet (q := q) ∅ ρ := by
  intro κ _ _
  simp

private lemma bohrSet_image_inv_mul {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    (Γ : Finset (ZMod p)) (r : ℝ) :
    (bohrSet p Γ r).image (u⁻¹ * ·) = bohrSet p (Γ.image (u * ·)) r := by
  ext y
  simp only [Finset.mem_image, mem_bohrSet]
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨γ, hγ, rfl⟩
    have harg : u * γ * (u⁻¹ * x) = γ * x := by
      calc u * γ * (u⁻¹ * x) = γ * (u * (u⁻¹ * x)) := by ring
        _ = γ * x := by rw [mul_inv_cancel_left₀ hu]
    rw [harg]
    exact hx γ hγ
  · intro hy
    refine ⟨u * y, fun γ hγ ↦ ?_, inv_mul_cancel_left₀ hu y⟩
    have h := hy (u * γ) ⟨γ, hγ, rfl⟩
    rwa [show u * γ * y = γ * (u * y) by ring] at h

private lemma card_image_mul {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    (S : Finset (ZMod p)) :
    (S.image (u * ·)).card = S.card :=
  Finset.card_image_of_injective S (mul_right_injective₀ hu)

private lemma isRegularBohrSet_image_mul {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {Γ : Finset (ZMod p)} {ρ : ℝ} (hreg : IsRegularBohrSet Γ ρ) :
    IsRegularBohrSet (Γ.image (u * ·)) ρ := by
  have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero hu
  intro κ hκ hκ_le
  rw [card_image_mul hu] at hκ_le ⊢
  rw [← bohrSet_image_inv_mul hu, ← bohrSet_image_inv_mul hu, ← bohrSet_image_inv_mul hu,
    ← Finset.image_sdiff _ _ (mul_right_injective₀ hu_inv),
    card_image_mul hu_inv, card_image_mul hu_inv]
  exact hreg κ hκ hκ_le

private lemma norm_stdAddChar_natCast_mul_sub_one_le {q : ℕ} [NeZero q] :
    ∀ (n : ℕ) (z : ZMod q),
      ‖ZMod.stdAddChar ((n : ZMod q) * z) - 1‖ ≤ (n : ℝ) * ‖ZMod.stdAddChar z - 1‖
  | 0, z => by simp
  | n + 1, z => by
      have harg : (((n + 1 : ℕ) : ZMod q) * z) = (n : ZMod q) * z + z := by push_cast; ring
      rw [harg]
      have h1 := norm_stdAddChar_add_sub_one_le ((n : ZMod q) * z) z
      have h2 := norm_stdAddChar_natCast_mul_sub_one_le n z
      push_cast; linarith

private lemma norm_stdAddChar_intCast_mul_sub_one_le_natAbs {q : ℕ} [NeZero q]
    (k : ℤ) (z : ZMod q) :
    ‖ZMod.stdAddChar ((k : ZMod q) * z) - 1‖ ≤ (k.natAbs : ℝ) * ‖ZMod.stdAddChar z - 1‖ := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]
    simpa using norm_stdAddChar_natCast_mul_sub_one_le k.natAbs z
  · conv_lhs => rw [hk]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, norm_stdAddChar_neg_sub_one]
    exact norm_stdAddChar_natCast_mul_sub_one_le k.natAbs z

private lemma bohrSet_prod_inv_subset {p s : ℕ} [Fact p.Prime]
    (a : Fin s → ℤ) (ha_p : ∀ j, (a j : ZMod p) ≠ 0)
    (Γ₀ : Finset (ZMod p)) (r : ℝ)
    (i : Fin s) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let c_prod : ZMod p := ∏ j : Fin s, (a j : ZMod p)
    let Γ := Γ₀.image (c_prod⁻¹ * ·)
    let u : ZMod p := (sgn : ZMod p) * (a i : ZMod p)
    bohrSet p (Γ.image (u * ·)) r ⊆
      bohrSet p Γ₀ (((∏ j : Fin s, a j).natAbs : ℝ) * r) := by
  classical
  intro c_prod Γ u x hx
  have ha_ne : ∀ j, a j ≠ 0 := fun j h0 ↦ ha_p j (by simp [h0])
  have hc_prod_ne : c_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha_p j
  let P_i : ℤ := sgn * ∏ j ∈ Finset.univ.erase i, a j
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hprod_int : (sgn * a i) * P_i = ∏ j : Fin s, a j := by
    dsimp only [P_i]
    calc (sgn * a i) * (sgn * ∏ j ∈ Finset.univ.erase i, a j)
        = (sgn * sgn) * (a i * ∏ j ∈ Finset.univ.erase i, a j) := by ring
      _ = 1 * ∏ j : Fin s, a j := by rw [hsgn_sq, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      _ = ∏ j : Fin s, a j := one_mul _
  have huP : u * (P_i : ZMod p) = c_prod := by
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hprod_int
    push_cast at hcast
    exact hcast
  have hP_le : P_i.natAbs ≤ (∏ j : Fin s, a j).natAbs := by
    have hsgn_abs : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> rfl
    have hai_pos : 1 ≤ (a i).natAbs := Int.natAbs_pos.mpr (ha_ne i)
    have hmul_abs := congrArg Int.natAbs hprod_int
    rw [Int.natAbs_mul, Int.natAbs_mul, hsgn_abs, one_mul] at hmul_abs
    rw [← hmul_abs]
    exact Nat.le_mul_of_pos_left _ hai_pos
  rw [mem_bohrSet] at hx ⊢
  intro γ₀ hγ₀
  have hmem : u * (c_prod⁻¹ * γ₀) ∈ Γ.image (u * ·) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hγ₀)
  have hx_γ := hx _ hmem
  have hγ_eq : γ₀ * x = (P_i : ZMod p) * ((u * (c_prod⁻¹ * γ₀)) * x) := by
    calc γ₀ * x = (u * (P_i : ZMod p)) * c_prod⁻¹ * γ₀ * x := by
          rw [huP, mul_inv_cancel₀ hc_prod_ne, one_mul]
      _ = (P_i : ZMod p) * ((u * (c_prod⁻¹ * γ₀)) * x) := by ring
  rw [hγ_eq]
  calc ‖ZMod.stdAddChar ((P_i : ZMod p) * ((u * (c_prod⁻¹ * γ₀)) * x)) - 1‖
      ≤ (P_i.natAbs : ℝ) * ‖ZMod.stdAddChar ((u * (c_prod⁻¹ * γ₀)) * x) - 1‖ :=
        norm_stdAddChar_intCast_mul_sub_one_le_natAbs P_i _
    _ ≤ (((∏ j : Fin s, a j).natAbs : ℝ)) * r :=
        mul_le_mul (Nat.cast_le.mpr hP_le) hx_γ (norm_nonneg _) (Nat.cast_nonneg _)

/-- Every finite sum of elements from `bohrSet q Γ r` over an index set `S` lies in
`bohrSet q Γ (|S| * r)`. -/
theorem sum_mem_bohrSet {q : ℕ} [NeZero q] {ι : Type*} (S : Finset ι)
    (Γ : Finset (ZMod q)) (r : ℝ) {f : ι → ZMod q}
    (hf : ∀ i ∈ S, f i ∈ bohrSet q Γ r) :
    (∑ i ∈ S, f i) ∈ bohrSet q Γ ((S.card : ℝ) * r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_mem_bohrSet Γ le_rfl
  | @insert i₀ T hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.card_insert_of_notMem hi₀]
    have h1 := add_mem_bohrSet (hf i₀ (Finset.mem_insert_self i₀ T))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact bohrSet_mono subset_rfl (by push_cast; ring_nf; exact le_rfl) h1

/-- Pulling back a dense intersection of `u * (A - t₀)` with `t + bohrSet p Γ' ρ'` by `u⁻¹` yields a
subset `A_next ⊆ bohrSet p (Γ'.image (u * ·)) ρ'` of a rank-preserving regular Bohr set with at
most as many zero-sum linear-equation solutions as `A`. -/
theorem translate_bohrSet_density_increment {p s : ℕ} [Fact p.Prime]
    {c : Fin s → ZMod p} (hc_sum : ∑ i, c i = 0)
    {u : ZMod p} (hu : u ≠ 0) {Γ' : Finset (ZMod p)} {ρ' : ℝ}
    (hreg' : IsRegularBohrSet Γ' ρ')
    {A : Finset (ZMod p)} {t₀ t : ZMod p} {β : ℝ}
    (hdens : β ≤ ((((A.image (· - t₀)).image (u * ·) ∩ (bohrSet p Γ' ρ').image (t + ·)).card : ℝ) /
      ((bohrSet p Γ' ρ').card : ℝ))) :
    ∃ A_next : Finset (ZMod p),
      IsRegularBohrSet (Γ'.image (u * ·)) ρ' ∧
      (Γ'.image (u * ·)).card = Γ'.card ∧
      A_next ⊆ bohrSet p (Γ'.image (u * ·)) ρ' ∧
      linEqSolCount c A_next ≤ linEqSolCount c A ∧
      β * ((bohrSet p (Γ'.image (u * ·)) ρ').card : ℝ) ≤ (A_next.card : ℝ) := by
  classical
  have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero hu
  set B' := bohrSet p Γ' ρ'
  set Γ_next := Γ'.image (u * ·)
  set B_next := bohrSet p Γ_next ρ'
  have hB_eq : B'.image (u⁻¹ * ·) = B_next := bohrSet_image_inv_mul hu Γ' ρ'
  have hB_card : B_next.card = B'.card := by
    rw [← hB_eq, card_image_mul hu_inv]
  let shift : ZMod p := t₀ + u⁻¹ * t
  let A_next : Finset (ZMod p) := (A.image (· - shift)) ∩ B_next
  refine ⟨A_next, isRegularBohrSet_image_mul hu hreg', card_image_mul hu Γ',
    Finset.inter_subset_right, ?_, ?_⟩
  · calc linEqSolCount c A_next
        ≤ linEqSolCount c (A.image (· - shift)) := linEqSolCount_mono c Finset.inter_subset_left
      _ = linEqSolCount c A := linEqSolCount_image_sub hc_sum shift A
  · have hbij : (((A.image (· - t₀)).image (u * ·) ∩ B'.image (t + ·)).image
        (fun w ↦ u⁻¹ * (w - t))) ⊆ A_next := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwA
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, hbw⟩ := Finset.mem_image.mp hwB
      rw [Finset.mem_inter]
      refine ⟨Finset.mem_image.mpr ⟨a₀, ha₀, ?_⟩, ?_⟩
      · dsimp only [shift]
        calc a₀ - (t₀ + u⁻¹ * t)
            = (a₀ - t₀) - u⁻¹ * t := by ring
          _ = u⁻¹ * (u * (a₀ - t₀) - t) := by
                rw [mul_sub, inv_mul_cancel_left₀ hu]
      · rw [← hB_eq]
        refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
        rw [← hbw]
        congr 1; ring
    have hinj : Function.Injective (fun w : ZMod p ↦ u⁻¹ * (w - t)) :=
      fun _ _ h ↦ sub_left_injective (mul_right_injective₀ hu_inv h)
    have hcard_ge : ((A.image (· - t₀)).image (u * ·) ∩ B'.image (t + ·)).card ≤ A_next.card := by
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hbij
    rw [hB_card]
    rcases B'.eq_empty_or_nonempty with hemp | hB'_ne
    · rw [hemp] at hcard_ge ⊢
      simp
    · have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr hB'_ne.card_pos
      have hmul := (le_div_iff₀ hB'_pos).mp hdens
      exact hmul.trans (Nat.cast_le.mpr hcard_ge)

end DilatedBohrSets

section MultiScaleLocalization

private lemma bohr_sub_avg_density_ge {p : ℕ} [Fact p.Prime]
    {Γ₀ : Finset (ZMod p)} {ρ₀ κ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hκ₀ : 0 < κ₀)
    (hκ₀_le : κ₀ ≤ (1000 * ((Γ₀.card : ℝ) + 1))⁻¹)
    (hreg₀ : IsRegularBohrSet Γ₀ ρ₀)
    {A H : Finset (ZMod p)} (hA : A ⊆ bohrSet p Γ₀ ρ₀)
    (hH_ne : H.Nonempty) (hH_sub : H ⊆ bohrSet p Γ₀ (κ₀ * ρ₀)) :
    let B₀ := bohrSet p Γ₀ ρ₀
    let α := (A.card : ℝ) / (B₀.card : ℝ)
    α - 1200 * (Γ₀.card : ℝ) * κ₀ ≤
      (B₀.card : ℝ)⁻¹ * ∑ t ∈ B₀, ((A ∩ H.image (t + ·)).card : ℝ) / (H.card : ℝ) := by
  classical
  intro B₀ α
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH_ne.card_pos
  let indA : ZMod p → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have hind_le : ∀ x : ZMod p, |indA x| ≤ 1 := fun x ↦ by
    dsimp only [indA]; split_ifs <;> norm_num
  have h0_eq : bohrAvg B₀ indA 0 = α := by
    rw [bohrAvg_apply]
    simp only [zero_add, indA, Finset.sum_boole]
    have hfilt : B₀.filter (· ∈ A) = A := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hA hx, hx⟩⟩
    rw [hfilt]; dsimp only [α]; ring
  have hpt : ∀ h ∈ H, α - 1200 * (Γ₀.card : ℝ) * κ₀ ≤ bohrAvg B₀ indA h := fun h hh ↦ by
    have hbd := abs_bohrAvg_add_sub_le Γ₀ hρ₀ hκ₀ zero_le_one (hreg₀ κ₀ hκ₀ hκ₀_le)
      hind_le 0 (hH_sub hh)
    rw [zero_add, h0_eq, mul_one] at hbd
    linarith [(abs_le.mp hbd).1]
  have hswap : (B₀.card : ℝ)⁻¹ *
      (∑ t ∈ B₀, ((A ∩ H.image (t + ·)).card : ℝ) / (H.card : ℝ)) =
      (H.card : ℝ)⁻¹ * ∑ h ∈ H, bohrAvg B₀ indA h := by
    have hcard_t : ∀ t : ZMod p,
        ((A ∩ H.image (t + ·)).card : ℝ) = ∑ h ∈ H, indA (t + h) := fun t ↦ by
      have himg : (H.filter fun h ↦ t + h ∈ A).image (t + ·) = A ∩ H.image (t + ·) := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨h, ⟨hh, ha⟩, hy⟩ ↦ ⟨hy ▸ ha, ⟨h, hh, hy⟩⟩,
          fun ⟨ha, ⟨h, hh, hy⟩⟩ ↦ ⟨h, ⟨hh, hy.symm ▸ ha⟩, hy⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (add_right_injective t)]
      simp [indA, Finset.sum_boole]
    calc (B₀.card : ℝ)⁻¹ *
            (∑ t ∈ B₀, ((A ∩ H.image (t + ·)).card : ℝ) / (H.card : ℝ))
        = (B₀.card : ℝ)⁻¹ * ((∑ t ∈ B₀, ∑ h ∈ H, indA (t + h)) * (H.card : ℝ)⁻¹) := by
            simp_rw [hcard_t, div_eq_mul_inv, ← Finset.sum_mul]
      _ = (H.card : ℝ)⁻¹ * ((B₀.card : ℝ)⁻¹ * ∑ h ∈ H, ∑ t ∈ B₀, indA (t + h)) := by
            rw [Finset.sum_comm]; ring
      _ = (H.card : ℝ)⁻¹ * ∑ h ∈ H, bohrAvg B₀ indA h := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [bohrAvg_apply]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ by rw [add_comm]
  rw [hswap]
  calc α - 1200 * (Γ₀.card : ℝ) * κ₀
      = (H.card : ℝ)⁻¹ * ∑ _h ∈ H, (α - 1200 * (Γ₀.card : ℝ) * κ₀) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hH_pos.ne', one_mul]
    _ ≤ (H.card : ℝ)⁻¹ * ∑ h ∈ H, bohrAvg B₀ indA h :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_pos.mpr hH_pos).le

private lemma trimmed_slice_card_ge {p : ℕ} [Fact p.Prime]
    {u : ZMod p} (hu : u ≠ 0) {Γ : Finset (ZMod p)} {r κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hκ_le : κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹)
    (hreg : IsRegularBohrSet Γ r)
    {A' : Finset (ZMod p)} {β : ℝ}
    (hdens : β * ((bohrSet p Γ r).card : ℝ) ≤
      ((A' ∩ (bohrSet p Γ r).image (u⁻¹ * ·)).card : ℝ)) :
    (β - 600 * (Γ.card : ℝ) * κ) * ((bohrSet p Γ r).card : ℝ) ≤
      ((A' ∩ (bohrSet p Γ ((1 - κ) * r)).image (u⁻¹ * ·)).card : ℝ) := by
  classical
  have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero hu
  set B_full := (bohrSet p Γ r).image (u⁻¹ * ·)
  set B_in := (bohrSet p Γ ((1 - κ) * r)).image (u⁻¹ * ·)
  have hsub_r : bohrSet p Γ ((1 - κ) * r) ⊆ bohrSet p Γ r :=
    bohrSet_mono subset_rfl (by nlinarith)
  have hsub_hi : bohrSet p Γ r ⊆ bohrSet p Γ (r * (1 + κ)) :=
    bohrSet_mono subset_rfl (by nlinarith)
  have hdiff_sub : (A' ∩ B_full) \ (A' ∩ B_in) ⊆
      (bohrSet p Γ r \ bohrSet p Γ ((1 - κ) * r)).image (u⁻¹ * ·) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx.1.2
    refine Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, fun hin ↦ ?_⟩, rfl⟩
    exact hx.2 ⟨hx.1.1, Finset.mem_image_of_mem _ hin⟩
  have hbd_card : (((A' ∩ B_full) \ (A' ∩ B_in)).card : ℝ) ≤
      600 * (Γ.card : ℝ) * κ * ((bohrSet p Γ r).card : ℝ) := by
    have h1 := Finset.card_le_card hdiff_sub
    rw [card_image_mul hu_inv] at h1
    have h2 : bohrSet p Γ r \ bohrSet p Γ ((1 - κ) * r) ⊆
        bohrSet p Γ (r * (1 + κ)) \ bohrSet p Γ (r * (1 - κ)) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy ⊢
      exact ⟨hsub_hi hy.1, by rw [show r * (1 - κ) = (1 - κ) * r by ring]; exact hy.2⟩
    exact (Nat.cast_le.mpr (h1.trans (Finset.card_le_card h2))).trans (hreg κ hκ hκ_le)
  have hinter_sub : A' ∩ B_in ⊆ A' ∩ B_full :=
    Finset.inter_subset_inter subset_rfl (Finset.image_subset_image hsub_r)
  have hsdiff : ((A' ∩ B_full).card : ℝ) - ((A' ∩ B_in).card : ℝ) =
      (((A' ∩ B_full) \ (A' ∩ B_in)).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hinter_sub, Nat.cast_sub (Finset.card_le_card hinter_sub)]
  linarith

private lemma trimmed_slices_of_good_translate {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    {c : Fin s → ZMod p} (hc_ne : ∀ i, c i ≠ 0)
    {Γ : Finset (ZMod p)} {ρ ρ₁ ρ_rem κ α : ℝ}
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁)
    (hκ_pos : 0 < κ) (hΓ_small3 : 3 * κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹)
    (h1800 : 600 * (Γ.card : ℝ) * (3 * κ) ≤ (1 / 100) * α)
    (hreg_B : IsRegularBohrSet Γ ρ) (hreg_B₁ : IsRegularBohrSet Γ ρ₁)
    {A : Finset (ZMod p)} (t₀ : ZMod p)
    (hA'_card : ∀ j : Fin s,
      let rad_j := if j.1 = 0 ∨ j.1 = 2 then ρ₁ else if j.1 = 1 ∨ j.1 = 3 then ρ else ρ_rem
      let u_j : ZMod p := (if j.1 = 3 then (-1 : ℤ) else 1) * c j
      (97 / 100) * α * ((bohrSet p Γ rad_j).card : ℝ) ≤
        ((A.image (· - t₀) ∩ (bohrSet p Γ rad_j).image (u_j⁻¹ * ·)).card : ℝ) ∧
      ((A.image (· - t₀) ∩ (bohrSet p Γ rad_j).image (u_j⁻¹ * ·)).card : ℝ) ≤
        2 * α * ((bohrSet p Γ rad_j).card : ℝ)) :
    ∃ X : Fin s → Finset (ZMod p),
      (∀ i, X i ⊆ A.image (· - t₀)) ∧
      ((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ₁)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨0, by omega⟩).card : ℝ) ∧
      ((X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨1, by omega⟩).card : ℝ) ∧
      (((X ⟨1, by omega⟩).card : ℝ) ≤ 2 * α * ((bohrSet p Γ ρ).card : ℝ)) ∧
      ((X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ₁)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨2, by omega⟩).card : ℝ) ∧
      ((X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·) ⊆ bohrSet p Γ ((1 - 3 * κ) * ρ)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨3, by omega⟩).card : ℝ) ∧
      (((X ⟨3, by omega⟩).card : ℝ) ≤ 2 * α * ((bohrSet p Γ ρ).card : ℝ)) ∧
      ∀ i : Fin s, 4 ≤ i.1 →
        (X i).image (c i * ·) ⊆ bohrSet p Γ ρ_rem ∧
        (24 / 25) * α * ((bohrSet p Γ ρ_rem).card : ℝ) ≤ ((X i).card : ℝ) := by
  classical
  set A' := A.image (· - t₀)
  let u_i : Fin s → ZMod p := fun i ↦ (if i.1 = 3 then (-1 : ℤ) else 1) * c i
  have hu_ne : ∀ i : Fin s, u_i i ≠ 0 := fun i ↦ by
    dsimp only [u_i]; split_ifs <;> simp [hc_ne i]
  let X : Fin s → Finset (ZMod p) := fun i ↦
    if i.1 = 0 ∨ i.1 = 2 then
      A' ∩ (bohrSet p Γ ((1 - κ) * ρ₁)).image ((u_i i)⁻¹ * ·)
    else if i.1 = 1 then
      A' ∩ (bohrSet p Γ ((1 - κ) * ρ)).image ((u_i i)⁻¹ * ·)
    else if i.1 = 3 then
      A' ∩ (bohrSet p Γ ((1 - 3 * κ) * ρ)).image ((u_i i)⁻¹ * ·)
    else
      A' ∩ (bohrSet p Γ ρ_rem).image ((u_i i)⁻¹ * ·)
  have hX_sub_A' : ∀ i : Fin s, X i ⊆ A' := fun i ↦ by
    dsimp only [X]; split_ifs <;> exact Finset.inter_subset_left
  have himg_sub : ∀ (i : Fin s) (r_sub : ℝ),
      (A' ∩ (bohrSet p Γ r_sub).image ((u_i i)⁻¹ * ·)).image (u_i i * ·) ⊆
        bohrSet p Γ r_sub := fun i r_sub y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    rwa [mul_inv_cancel_left₀ (hu_ne i)]
  have hΓ_small1 : κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ := by linarith
  have h600 : 600 * (Γ.card : ℝ) * κ ≤ (1 / 100) * α := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Γ.card, hκ_pos.le, h1800]
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let i₂ : Fin s := ⟨2, by omega⟩
  let i₃ : Fin s := ⟨3, by omega⟩
  have hu0 : u_i i₀ = c i₀ := by simp [u_i, i₀]
  have hu1 : u_i i₁ = c i₁ := by simp [u_i, i₁]
  have hu2 : u_i i₂ = c i₂ := by simp [u_i, i₂]
  have hu3 : u_i i₃ = -c i₃ := by simp [u_i, i₃]
  refine ⟨X, hX_sub_A', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi4 ↦ ?_⟩
  · dsimp only [X, i₀]; simp only [true_or, ↓reduceIte]; rw [← hu0]; exact himg_sub i₀ _
  · dsimp only [X, i₀]; simp only [true_or, ↓reduceIte]
    have h := trimmed_slice_card_ge (hu_ne i₀) hρ₁ hκ_pos hΓ_small1 hreg_B₁
      (by simpa [u_i, i₀] using (hA'_card i₀).1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (bohrSet p Γ ρ₁).card, h600]
  · dsimp only [X, i₁]; simp only [show ¬(1 = 0 ∨ 1 = 2) by decide, ↓reduceIte]
    rw [← hu1]; exact himg_sub i₁ _
  · dsimp only [X, i₁]; simp only [show ¬(1 = 0 ∨ 1 = 2) by decide, ↓reduceIte]
    have h := trimmed_slice_card_ge (hu_ne i₁) hρ hκ_pos hΓ_small1 hreg_B
      (by simpa [u_i, i₁] using (hA'_card i₁).1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (bohrSet p Γ ρ).card, h600]
  · dsimp only [X, i₁]; simp only [show ¬(1 = 0 ∨ 1 = 2) by decide, ↓reduceIte]
    have hsub : bohrSet p Γ ((1 - κ) * ρ) ⊆ bohrSet p Γ ρ :=
      bohrSet_mono subset_rfl (by nlinarith)
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter subset_rfl (Finset.image_subset_image hsub)))).trans
      (by simpa [u_i, i₁] using (hA'_card i₁).2)
  · dsimp only [X, i₂]; simp only [or_true, ↓reduceIte]; rw [← hu2]; exact himg_sub i₂ _
  · dsimp only [X, i₂]; simp only [or_true, ↓reduceIte]
    have h := trimmed_slice_card_ge (hu_ne i₂) hρ₁ hκ_pos hΓ_small1 hreg_B₁
      (by simpa [u_i, i₂] using (hA'_card i₂).1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (bohrSet p Γ ρ₁).card, h600]
  · dsimp only [X, i₃]
    simp only [show ¬(3 = 0 ∨ 3 = 2) by decide, show ¬(3 = 1) by decide, ↓reduceIte]
    rw [← hu3]; exact himg_sub i₃ _
  · dsimp only [X, i₃]
    simp only [show ¬(3 = 0 ∨ 3 = 2) by decide, show ¬(3 = 1) by decide, ↓reduceIte]
    have h := trimmed_slice_card_ge (hu_ne i₃) hρ (by positivity : 0 < 3 * κ) hΓ_small3 hreg_B
      (by simpa [u_i, i₃] using (hA'_card i₃).1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (bohrSet p Γ ρ).card, h1800]
  · dsimp only [X, i₃]
    simp only [show ¬(3 = 0 ∨ 3 = 2) by decide, show ¬(3 = 1) by decide, ↓reduceIte]
    have hsub : bohrSet p Γ ((1 - 3 * κ) * ρ) ⊆ bohrSet p Γ ρ :=
      bohrSet_mono subset_rfl (by nlinarith)
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter subset_rfl (Finset.image_subset_image hsub)))).trans
      (by simpa [u_i, i₃] using (hA'_card i₃).2)
  · have hne02 : ¬(i.1 = 0 ∨ i.1 = 2) := by omega
    have hne1 : ¬(i.1 = 1) := by omega
    have hne3 : ¬(i.1 = 3) := by omega
    have hui : u_i i = c i := by simp [u_i, hne3]
    dsimp only [X]
    simp only [hne02, hne1, hne3, ↓reduceIte]
    refine ⟨by rw [← hui]; exact himg_sub i _, ?_⟩
    have h := (hA'_card i).1
    simp only [hne02, hne1, hne3, or_self, ↓reduceIte, Int.cast_one, one_mul] at h
    rw [hui]
    nlinarith [Nat.cast_nonneg (α := ℝ) (bohrSet p Γ ρ_rem).card]

/-- **Multi-scale regular Bohr-set slice localization**: given a dense subset `A` of a regular Bohr
set `B₀ = bohrSet p Γ₀ ρ₀` and three regular sub-radii `ρ, ρ₁, ρ_rem` on the product-rescaled
frequency set `Γ = Γ₀.image ((∏ j, c j)⁻¹ * ·)`, either some dilated sub-Bohr translate increases
the relative density of `A` by `1 + 1 / (50 * s)` at unchanged rank `|Γ₀|`, or there exists a
common shift `t₀` and subsets `X i ⊆ A - t₀` whose coefficient-scaled images lie inside the
corresponding interior Bohr sets with relative density at least `(24 / 25) * α`. -/
theorem exists_simultaneous_bohr_slices_or_increment {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    (a : Fin s → ℤ) (ha_p : ∀ i, (a i : ZMod p) ≠ 0) (ha_sum : ∑ i, a i = 0)
    {Γ₀ : Finset (ZMod p)} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1)
    (hreg₀ : IsRegularBohrSet Γ₀ ρ₀)
    {A : Finset (ZMod p)} (hA_sub : A ⊆ bohrSet p Γ₀ ρ₀) (hA_ne : A.Nonempty)
    {ρ ρ₁ ρ_rem : ℝ}
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) (hρ_rem : 0 < ρ_rem)
    (hρ_hi : (((∏ j : Fin s, a j).natAbs : ℝ)) * ρ ≤
      (A.card : ℝ) / ((bohrSet p Γ₀ ρ₀).card : ℝ) /
        (200000 * (s : ℝ) * ((Γ₀.card : ℝ) + 1)) * ρ₀)
    (hρ₁_hi : ρ₁ ≤ ρ) (hρ_rem_hi : ρ_rem ≤ ρ)
    (hreg_B : IsRegularBohrSet (Γ₀.image ((∏ j : Fin s, (a j : ZMod p))⁻¹ * ·)) ρ)
    (hreg_B₁ : IsRegularBohrSet (Γ₀.image ((∏ j : Fin s, (a j : ZMod p))⁻¹ * ·)) ρ₁)
    (hreg_rem : IsRegularBohrSet (Γ₀.image ((∏ j : Fin s, (a j : ZMod p))⁻¹ * ·)) ρ_rem) :
    let B₀ := bohrSet p Γ₀ ρ₀
    let α := (A.card : ℝ) / (B₀.card : ℝ)
    let c : Fin s → ZMod p := fun i ↦ (a i : ZMod p)
    let Γ := Γ₀.image ((∏ j : Fin s, c j)⁻¹ * ·)
    let κ := α / (200000 * (s : ℝ) * ((Γ₀.card : ℝ) + 1))
    (∃ (Γ_next : Finset (ZMod p)) (ρ_next : ℝ) (A_next : Finset (ZMod p)),
      Γ_next.card = Γ₀.card ∧
      min ρ₁ ρ_rem ≤ ρ_next ∧ ρ_next ≤ 1 ∧
      IsRegularBohrSet Γ_next ρ_next ∧
      A_next ⊆ bohrSet p Γ_next ρ_next ∧
      linEqSolCount c A_next ≤ linEqSolCount c A ∧
      (1 + 1 / (50 * (s : ℝ))) * α * ((bohrSet p Γ_next ρ_next).card : ℝ) ≤ (A_next.card : ℝ)) ∨
    (∃ (t₀ : ZMod p) (X : Fin s → Finset (ZMod p)),
      (∀ i, X i ⊆ A.image (· - t₀)) ∧
      ((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ₁)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨0, by omega⟩).card : ℝ) ∧
      ((X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨1, by omega⟩).card : ℝ) ∧
      (((X ⟨1, by omega⟩).card : ℝ) ≤ 2 * α * ((bohrSet p Γ ρ).card : ℝ)) ∧
      ((X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ⊆ bohrSet p Γ ((1 - κ) * ρ₁)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ₁).card : ℝ) ≤ ((X ⟨2, by omega⟩).card : ℝ) ∧
      ((X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·) ⊆ bohrSet p Γ ((1 - 3 * κ) * ρ)) ∧
      (24 / 25) * α * ((bohrSet p Γ ρ).card : ℝ) ≤ ((X ⟨3, by omega⟩).card : ℝ) ∧
      (((X ⟨3, by omega⟩).card : ℝ) ≤ 2 * α * ((bohrSet p Γ ρ).card : ℝ)) ∧
      ∀ i : Fin s, 4 ≤ i.1 →
        (X i).image (c i * ·) ⊆ bohrSet p Γ ρ_rem ∧
        (24 / 25) * α * ((bohrSet p Γ ρ_rem).card : ℝ) ≤ ((X i).card : ℝ)) := by
  classical
  intro B₀ α c Γ κ
  have hc_sum : ∑ i : Fin s, c i = 0 := by
    dsimp only [c]; rw [← Int.cast_sum, ha_sum, Int.cast_zero]
  have hB₀_ne : B₀.Nonempty := bohrSet_nonempty Γ₀ hρ₀.le
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) := Nat.cast_pos.mpr hB₀_ne.card_pos
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hB₀_pos
  have hα1 : α ≤ 1 := (div_le_one hB₀_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA_sub))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_ge5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hc_prod_ne : (∏ j : Fin s, c j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha_p j
  have hΓ_card : Γ.card = Γ₀.card := card_image_mul (inv_ne_zero hc_prod_ne) Γ₀
  have hκ_pos : 0 < κ := by positivity
  have h3κ_small : 3 * κ ≤ (1000 * ((Γ₀.card : ℝ) + 1))⁻¹ := by
    dsimp only [κ]
    have hnum : 3 * α / (200000 * (s : ℝ)) ≤ (1000 : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 3 * (α / (200000 * (s : ℝ) * ((Γ₀.card : ℝ) + 1)))
        = (3 * α / (200000 * (s : ℝ))) / ((Γ₀.card : ℝ) + 1) := by rw [mul_div_assoc', div_div]
      _ ≤ (1000 : ℝ)⁻¹ / ((Γ₀.card : ℝ) + 1) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (1000 * ((Γ₀.card : ℝ) + 1))⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  have hκ_small : κ ≤ (1000 * ((Γ₀.card : ℝ) + 1))⁻¹ := by linarith
  have h1200_κ : 1200 * (Γ₀.card : ℝ) * κ ≤ (3 / 500) * (α / (s : ℝ)) := by
    dsimp only [κ]
    have hd1 : (Γ₀.card : ℝ) / ((Γ₀.card : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc 1200 * (Γ₀.card : ℝ) * (α / (200000 * (s : ℝ) * ((Γ₀.card : ℝ) + 1)))
        = (3 / 500) * (α / (s : ℝ)) * ((Γ₀.card : ℝ) / ((Γ₀.card : ℝ) + 1)) := by
            field_simp [hs_pos.ne']; ring
      _ ≤ (3 / 500) * (α / (s : ℝ)) * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = (3 / 500) * (α / (s : ℝ)) := mul_one _
  have hρ_le_one : ρ ≤ 1 := by
    have ha_ne : ∀ j, a j ≠ 0 := fun j h0 ↦ ha_p j (by simp [h0])
    have hM1 : (1 : ℝ) ≤ ((∏ j : Fin s, a j).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha_ne j)
    have hκ1 : κ ≤ 1 := by
      have : κ ≤ (1000 : ℝ)⁻¹ := hκ_small.trans
        (inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) Γ₀.card]))
      linarith
    have hprod1 : κ * ρ₀ ≤ 1 := by nlinarith
    nlinarith [hρ_hi]
  let rad : Fin s → ℝ := fun i ↦
    if i.1 = 0 ∨ i.1 = 2 then ρ₁ else if i.1 = 1 ∨ i.1 = 3 then ρ else ρ_rem
  let sgn : Fin s → ℤ := fun i ↦ if i.1 = 3 then -1 else 1
  let u_i : Fin s → ZMod p := fun i ↦ (sgn i : ZMod p) * c i
  have hu_ne : ∀ i : Fin s, u_i i ≠ 0 := fun i ↦
    mul_ne_zero (by dsimp only [sgn]; split_ifs <;> norm_num) (ha_p i)
  let H : Fin s → Finset (ZMod p) := fun i ↦ bohrSet p (Γ.image (u_i i * ·)) (rad i)
  have hrad_pos : ∀ i : Fin s, 0 < rad i := fun i ↦ by
    dsimp only [rad]; split_ifs <;> assumption
  have hrad_le_ρ : ∀ i : Fin s, rad i ≤ ρ := fun i ↦ by
    dsimp only [rad]; split_ifs
    · exact hρ₁_hi
    · exact le_rfl
    · exact hρ_rem_hi
  have hH_reg : ∀ i : Fin s, IsRegularBohrSet (Γ.image (u_i i * ·)) (rad i) := fun i ↦ by
    refine isRegularBohrSet_image_mul (hu_ne i) ?_
    dsimp only [rad]; split_ifs
    · exact hreg_B₁
    · exact hreg_B
    · exact hreg_rem
  have hH_sub : ∀ i : Fin s, H i ⊆ bohrSet p Γ₀ (κ * ρ₀) := fun i ↦ by
    have hsgn : sgn i = 1 ∨ sgn i = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have h1 := bohrSet_prod_inv_subset a ha_p Γ₀ (rad i) i hsgn
    have h2 : (((∏ j : Fin s, a j).natAbs : ℝ)) * rad i ≤ κ * ρ₀ :=
      (mul_le_mul_of_nonneg_left (hrad_le_ρ i) (Nat.cast_nonneg _)).trans hρ_hi
    exact h1.trans (bohrSet_mono subset_rfl h2)
  let μ_i : Fin s → ZMod p → ℝ := fun i t ↦
    ((A ∩ (H i).image (t + ·)).card : ℝ) / ((H i).card : ℝ)
  by_cases hinc : ∃ (i : Fin s) (t : ZMod p), (1 + 1 / (50 * (s : ℝ))) * α ≤ μ_i i t
  · left
    obtain ⟨i, t, hge⟩ := hinc
    set Γ_next := Γ.image (u_i i * ·)
    let A_next := (A.image (· - t)) ∩ H i
    have hH_pos : (0 : ℝ) < ((H i).card : ℝ) :=
      Nat.cast_pos.mpr (bohrSet_nonempty _ (hrad_pos i).le).card_pos
    have hcard_eq : (A ∩ (H i).image (t + ·)).card = A_next.card := by
      have himg : A_next.image (t + ·) = A ∩ (H i).image (t + ·) := by
        ext y; simp only [A_next, Finset.mem_image, Finset.mem_inter]
        constructor
        · rintro ⟨z, ⟨⟨a₀, ha₀, rfl⟩, hzH⟩, rfl⟩
          exact ⟨by convert ha₀ using 1; ring, ⟨a₀ - t, hzH, rfl⟩⟩
        · rintro ⟨hyA, ⟨z, hzH, rfl⟩⟩
          exact ⟨z, ⟨⟨t + z, hyA, by ring⟩, hzH⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (add_right_injective t)]
    refine ⟨Γ_next, rad i, A_next, (card_image_mul (hu_ne i) Γ).trans hΓ_card, ?_,
      (hrad_le_ρ i).trans hρ_le_one, hH_reg i, Finset.inter_subset_right, ?_, ?_⟩
    · dsimp only [rad]; split_ifs
      · exact min_le_left _ _
      · exact (min_le_left _ _).trans hρ₁_hi
      · exact min_le_right _ _
    · exact (linEqSolCount_mono c Finset.inter_subset_left).trans_eq
        (linEqSolCount_image_sub hc_sum t A)
    · rw [← hcard_eq]
      exact (le_div_iff₀ hH_pos).mp hge
  · right
    push Not at hinc
    have havg_sum : ((s : ℝ) - 3 / 500) * α ≤
        (B₀.card : ℝ)⁻¹ * ∑ t ∈ B₀, ∑ i : Fin s, μ_i i t := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ((s : ℝ) - 3 / 500) * α
          = ∑ _i : Fin s, (α - (3 / 500) * (α / (s : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hs_pos.ne']
        _ ≤ ∑ i : Fin s, (B₀.card : ℝ)⁻¹ * ∑ t ∈ B₀, μ_i i t := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h := bohr_sub_avg_density_ge hρ₀ hκ_pos hκ_small hreg₀ hA_sub
              (bohrSet_nonempty _ (hrad_pos i).le) (hH_sub i)
            linarith [h1200_κ]
    obtain ⟨t₀, _, ht₀_ge⟩ : ∃ t₀ ∈ B₀,
        ((s : ℝ) - 3 / 500) * α ≤ ∑ i : Fin s, μ_i i t₀ := by
      have hsum_ge : (∑ _t ∈ B₀, ((s : ℝ) - 3 / 500) * α) ≤
          ∑ t ∈ B₀, ∑ i : Fin s, μ_i i t := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := (le_inv_mul_iff₀ hB₀_pos).mp havg_sum
        linarith
      exact Finset.exists_le_of_sum_le hB₀_ne hsum_ge
    have hμ_ge : ∀ j : Fin s, (97 / 100) * α ≤ μ_i j t₀ := fun j ↦ by
      have herase : (∑ i ∈ Finset.univ.erase j, μ_i i t₀) ≤
          ((s : ℝ) - 1) * ((1 + 1 / (50 * (s : ℝ))) * α) := by
        calc (∑ i ∈ Finset.univ.erase j, μ_i i t₀)
            ≤ ∑ _i ∈ Finset.univ.erase j, ((1 + 1 / (50 * (s : ℝ))) * α) :=
              Finset.sum_le_sum fun i _ ↦ (hinc i t₀).le
          _ = ((s : ℝ) - 1) * ((1 + 1 / (50 * (s : ℝ))) * α) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ μ_i i t₀) (Finset.mem_univ j)
      have hprod_expand : ((s : ℝ) - 1) * (1 + 1 / (50 * (s : ℝ))) ≤ (s : ℝ) - 49 / 50 := by
        have h1 : ((s : ℝ) - 1) / (50 * (s : ℝ)) ≤ 1 / 50 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [show ((s : ℝ) - 1) * (1 + 1 / (50 * (s : ℝ))) =
          (s : ℝ) - 1 + ((s : ℝ) - 1) / (50 * (s : ℝ)) by ring]
      have hmul_α := mul_le_mul_of_nonneg_right hprod_expand hα0.le
      linarith
    have hA'_inter_card : ∀ j : Fin s,
        (97 / 100) * α * ((bohrSet p Γ (rad j)).card : ℝ) ≤
          ((A.image (· - t₀) ∩ (bohrSet p Γ (rad j)).image ((u_i j)⁻¹ * ·)).card : ℝ) ∧
        ((A.image (· - t₀) ∩ (bohrSet p Γ (rad j)).image ((u_i j)⁻¹ * ·)).card : ℝ) ≤
          2 * α * ((bohrSet p Γ (rad j)).card : ℝ) := fun j ↦ by
      have hH_eq : H j = (bohrSet p Γ (rad j)).image ((u_i j)⁻¹ * ·) :=
        (bohrSet_image_inv_mul (hu_ne j) Γ (rad j)).symm
      have hH_card : (H j).card = (bohrSet p Γ (rad j)).card := by
        rw [hH_eq, card_image_mul (inv_ne_zero (hu_ne j))]
      have hH_pos : (0 : ℝ) < ((bohrSet p Γ (rad j)).card : ℝ) :=
        Nat.cast_pos.mpr (bohrSet_nonempty Γ (hrad_pos j).le).card_pos
      have hinter_eq : (A.image (· - t₀) ∩ H j).card = (A ∩ (H j).image (t₀ + ·)).card := by
        have himg : (A.image (· - t₀) ∩ H j).image (t₀ + ·) = A ∩ (H j).image (t₀ + ·) := by
          ext y; simp only [Finset.mem_image, Finset.mem_inter]
          constructor
          · rintro ⟨z, ⟨⟨a₀, ha₀, rfl⟩, hzH⟩, rfl⟩
            exact ⟨by convert ha₀ using 1; ring, ⟨a₀ - t₀, hzH, rfl⟩⟩
          · rintro ⟨hyA, ⟨z, hzH, rfl⟩⟩
            exact ⟨z, ⟨⟨t₀ + z, hyA, by ring⟩, hzH⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ (add_right_injective t₀)]
      have hlo := (le_div_iff₀ (by rwa [hH_card] : (0 : ℝ) < ((H j).card : ℝ))).mp (hμ_ge j)
      have hhi := (div_le_iff₀ (by rwa [hH_card] : (0 : ℝ) < ((H j).card : ℝ))).mp
        ((hinc j t₀).le.trans (by
          have : 1 + 1 / (50 * (s : ℝ)) ≤ 2 := by
            have : 1 / (50 * (s : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            linarith
          exact mul_le_mul_of_nonneg_right this hα0.le))
      rw [← hinter_eq, hH_card, hH_eq] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hΓ_small3 : 3 * κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ := by rwa [hΓ_card]
    have h1800 : 600 * (Γ.card : ℝ) * (3 * κ) ≤ (1 / 100) * α := by
      rw [hΓ_card]
      have : 1800 * (Γ₀.card : ℝ) * κ ≤ (9 / 1000) * (α / (s : ℝ)) := by linarith [h1200_κ]
      have hdiv : α / (s : ℝ) ≤ α := div_le_self hα0.le (by linarith)
      linarith
    obtain ⟨X, hX⟩ := trimmed_slices_of_good_translate hs ha_p hρ hρ₁ hκ_pos hΓ_small3 h1800
      hreg_B hreg_B₁ t₀ fun j ↦ by
        simpa only [rad, u_i, sgn, Int.cast_ite, Int.cast_neg, Int.cast_one] using hA'_inter_card j
    exact ⟨t₀, X, hX⟩

end MultiScaleLocalization

section HeavyRemainderCounting

private lemma card_heavy_quad_rem_filter_ge {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    {c : Fin s → ZMod p} (hc_ne : ∀ i, c i ≠ 0)
    {B L : Finset (ZMod p)} (hB_ne : B.Nonempty)
    (X : Fin s → Finset (ZMod p))
    (hL_rep : ∀ z ∈ L,
      (((X ⟨0, by omega⟩).card : ℝ) * ((X ⟨1, by omega⟩).card : ℝ)) / (2 * (B.card : ℝ)) ≤
        ((((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ×ˢ
          (X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·)).filter
          fun q ↦ q.1 + q.2 = z).card : ℝ))
    (hrem_all : ∀ x_R ∈ (Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0}),
      (1 / 8 : ℝ) * ((X ⟨2, by omega⟩).card : ℝ) * ((X ⟨3, by omega⟩).card : ℝ) ≤
        ((((X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ×ˢ
          (X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·)).filter
          fun q ↦ q.2 - q.1 - ∑ i : Fin s, c i * x_R i ∈ L).card : ℝ)) :
    let i₀ : Fin s := ⟨0, by omega⟩
    let i₁ : Fin s := ⟨1, by omega⟩
    let i₂ : Fin s := ⟨2, by omega⟩
    let i₃ : Fin s := ⟨3, by omega⟩
    let R_dom := Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0}
    let P_all := ((X i₀ ×ˢ X i₁) ×ˢ (X i₂ ×ˢ X i₃)) ×ˢ R_dom
    (((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) *
      (R_dom.card : ℝ)) / (16 * (B.card : ℝ)) ≤
      ((P_all.filter fun q ↦
        c i₀ * q.1.1.1 + c i₁ * q.1.1.2 + c i₂ * q.1.2.1 + c i₃ * q.1.2.2 +
          ∑ i : Fin s, c i * q.2 i = 0).card : ℝ) := by
  classical
  intro i₀ i₁ i₂ i₃ R_dom P_all
  set Q := P_all.filter fun q ↦
    c i₀ * q.1.1.1 + c i₁ * q.1.1.2 + c i₂ * q.1.2.1 + c i₃ * q.1.2.2 +
      ∑ i : Fin s, c i * q.2 i = 0
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have h01_count : ∀ z ∈ L,
      (((X i₀).card : ℝ) * ((X i₁).card : ℝ)) / (2 * (B.card : ℝ)) ≤
        (((X i₀ ×ˢ X i₁).filter fun p01 ↦ c i₀ * p01.1 + c i₁ * p01.2 = z).card : ℝ) := by
    intro z hz
    have hcard_eq : ((X i₀ ×ˢ X i₁).filter fun p01 ↦ c i₀ * p01.1 + c i₁ * p01.2 = z).card =
        (((X i₀).image (c i₀ * ·) ×ˢ (X i₁).image (c i₁ * ·)).filter
          fun q ↦ q.1 + q.2 = z).card := by
      refine Finset.card_bij' (fun p _ ↦ (c i₀ * p.1, c i₁ * p.2))
        (fun q _ ↦ ((c i₀)⁻¹ * q.1, (c i₁)⁻¹ * q.2)) ?_ ?_
        (fun p _ ↦ by simp [inv_mul_cancel_left₀ (hc_ne _)])
        (fun q _ ↦ by simp [mul_inv_cancel_left₀ (hc_ne _)])
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, hp.2⟩
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
        obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.mem_image.mp hq.1.1
        obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.mem_image.mp hq.1.2
        rw [← hx₀_eq, ← hx₁_eq] at hq ⊢
        simp [inv_mul_cancel_left₀ (hc_ne _), hx₀, hx₁, hq.2]
    rw [hcard_eq]
    exact hL_rep z hz
  have h23_count : ∀ x_R ∈ R_dom,
      (1 / 8 : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) ≤
        (((X i₂ ×ˢ X i₃).filter fun p23 ↦
          (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i ∈ L).card : ℝ) := by
    intro x_R hx_R
    have hcard_eq : ((X i₂ ×ˢ X i₃).filter fun p23 ↦
        (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i ∈ L).card =
        (((X i₂).image (c i₂ * ·) ×ˢ (X i₃).image ((-c i₃) * ·)).filter
          fun q ↦ q.2 - q.1 - ∑ i : Fin s, c i * x_R i ∈ L).card := by
      refine Finset.card_bij' (fun p _ ↦ (c i₂ * p.1, (-c i₃) * p.2))
        (fun q _ ↦ ((c i₂)⁻¹ * q.1, (-c i₃)⁻¹ * q.2)) ?_ ?_
        (fun p _ ↦ Prod.ext (inv_mul_cancel_left₀ (hc_ne i₂) p.1)
          (inv_mul_cancel_left₀ (neg_ne_zero.mpr (hc_ne i₃)) p.2))
        (fun q _ ↦ Prod.ext (mul_inv_cancel_left₀ (hc_ne i₂) q.1)
          (mul_inv_cancel_left₀ (neg_ne_zero.mpr (hc_ne i₃)) q.2))
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, hp.2⟩
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
        obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.mem_image.mp hq.1.1
        obtain ⟨x₃, hx₃, hx₃_eq⟩ := Finset.mem_image.mp hq.1.2
        dsimp only
        rw [← hx₂_eq, ← hx₃_eq] at hq ⊢
        rw [inv_mul_cancel_left₀ (hc_ne i₂), inv_mul_cancel_left₀ (neg_ne_zero.mpr (hc_ne i₃))]
        exact ⟨⟨hx₂, hx₃⟩, hq.2⟩
    rw [hcard_eq]
    exact hrem_all x_R hx_R
  have hQ_sum : (Q.card : ℝ) =
      ∑ x_R ∈ R_dom, ∑ p23 ∈ X i₂ ×ˢ X i₃,
        (((X i₀ ×ˢ X i₁).filter fun p01 ↦
          c i₀ * p01.1 + c i₁ * p01.2 =
            (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i).card : ℝ) := by
    have h1 : Q.card = ∑ q ∈ P_all,
        if c i₀ * q.1.1.1 + c i₁ * q.1.1.2 + c i₂ * q.1.2.1 + c i₃ * q.1.2.2 +
          ∑ i : Fin s, c i * q.2 i = 0 then 1 else 0 := Finset.card_filter _ _
    rw [h1, Nat.cast_sum]
    simp only [P_all]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x_R _ ↦ ?_
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p23 _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p01 _ ↦ ?_
    have heq_iff : (c i₀ * p01.1 + c i₁ * p01.2 + c i₂ * p23.1 + c i₃ * p23.2 +
        ∑ i : Fin s, c i * x_R i = 0) ↔
        (c i₀ * p01.1 + c i₁ * p01.2 =
          (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i) := by
      constructor <;> intro h
      · calc c i₀ * p01.1 + c i₁ * p01.2
            = (c i₀ * p01.1 + c i₁ * p01.2 + c i₂ * p23.1 + c i₃ * p23.2 +
                ∑ i : Fin s, c i * x_R i) +
                ((-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i) := by ring
          _ = (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i := by rw [h, zero_add]
      · rw [show c i₀ * p01.1 + c i₁ * p01.2 + c i₂ * p23.1 + c i₃ * p23.2 +
            ∑ i : Fin s, c i * x_R i =
          (c i₀ * p01.1 + c i₁ * p01.2) -
            ((-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i) by ring, h, sub_self]
    split_ifs with ha hb hb
    · simp
    · exact absurd (heq_iff.mp ha) hb
    · exact absurd (heq_iff.mpr hb) ha
    · simp
  rw [hQ_sum]
  have hx_R_lo : ∀ x_R ∈ R_dom,
      (((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ)) /
        (16 * (B.card : ℝ)) ≤
      ∑ p23 ∈ X i₂ ×ˢ X i₃,
        (((X i₀ ×ˢ X i₁).filter fun p01 ↦
          c i₀ * p01.1 + c i₁ * p01.2 =
            (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i).card : ℝ) := by
    intro x_R hx_R
    let S23 := (X i₂ ×ˢ X i₃).filter fun p23 ↦
      (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i ∈ L
    calc (((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ)) /
            (16 * (B.card : ℝ))
        = ((1 / 8 : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ)) *
            ((((X i₀).card : ℝ) * ((X i₁).card : ℝ)) / (2 * (B.card : ℝ))) := by ring
      _ ≤ (S23.card : ℝ) *
            ((((X i₀).card : ℝ) * ((X i₁).card : ℝ)) / (2 * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_right (h23_count x_R hx_R) (by positivity)
      _ = ∑ _p23 ∈ S23,
            ((((X i₀).card : ℝ) * ((X i₁).card : ℝ)) / (2 * (B.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p23 ∈ S23,
            (((X i₀ ×ˢ X i₁).filter fun p01 ↦
              c i₀ * p01.1 + c i₁ * p01.2 =
                (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i).card : ℝ) :=
          Finset.sum_le_sum fun p23 hp23 ↦ h01_count _ (Finset.mem_filter.mp hp23).2
      _ ≤ ∑ p23 ∈ X i₂ ×ˢ X i₃,
            (((X i₀ ×ˢ X i₁).filter fun p01 ↦
              c i₀ * p01.1 + c i₁ * p01.2 =
                (-c i₃) * p23.2 - c i₂ * p23.1 - ∑ i : Fin s, c i * x_R i).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
  calc (((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) *
          (R_dom.card : ℝ)) / (16 * (B.card : ℝ))
      = ∑ _x_R ∈ R_dom,
          ((((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ)) /
            (16 * (B.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hx_R_lo

/-- **Heavy-remainder solution lower bound**: if every element of `L` has at least
`(|X 0| * |X 1|) / (2 * |B|)` representations in `c 0 * X 0 + c 1 * X 1` and every remainder tuple
`x_R` places at least `(1 / 8) * |X 2| * |X 3|` shifted differences into `L`, then `A'` contains at
least `(α ^ s / 2 ^ (s + 4)) * |B_rem| ^ (s - 1)` solutions to `∑ i, c i * x i = 0`. -/
theorem linEqSolCount_ge_of_heavy_remainder {p s : ℕ} [Fact p.Prime] (hs : 5 ≤ s)
    {c : Fin s → ZMod p} (hc_ne : ∀ i, c i ≠ 0)
    {A' B L : Finset (ZMod p)} (hB_ne : B.Nonempty)
    {X : Fin s → Finset (ZMod p)} (hX_sub : ∀ i, X i ⊆ A')
    {α : ℝ} (hα0 : 0 < α)
    (hX1_ge : (1 / 2) * α * (B.card : ℝ) ≤ ((X ⟨1, by omega⟩).card : ℝ))
    {B_rem : Finset (ZMod p)}
    (hX_rem_ge : ∀ i : Fin s, i ≠ ⟨1, by omega⟩ →
      (1 / 2) * α * (B_rem.card : ℝ) ≤ ((X i).card : ℝ))
    (hL_rep : ∀ z ∈ L,
      (((X ⟨0, by omega⟩).card : ℝ) * ((X ⟨1, by omega⟩).card : ℝ)) / (2 * (B.card : ℝ)) ≤
        ((((X ⟨0, by omega⟩).image (c ⟨0, by omega⟩ * ·) ×ˢ
          (X ⟨1, by omega⟩).image (c ⟨1, by omega⟩ * ·)).filter
          fun q ↦ q.1 + q.2 = z).card : ℝ))
    (hrem_all : ∀ x_R ∈ (Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0}),
      (1 / 8 : ℝ) * ((X ⟨2, by omega⟩).card : ℝ) * ((X ⟨3, by omega⟩).card : ℝ) ≤
        ((((X ⟨2, by omega⟩).image (c ⟨2, by omega⟩ * ·) ×ˢ
          (X ⟨3, by omega⟩).image ((-c ⟨3, by omega⟩) * ·)).filter
          fun q ↦ q.2 - q.1 - ∑ i : Fin s, c i * x_R i ∈ L).card : ℝ)) :
    (α ^ s / 2 ^ (s + 4)) * (B_rem.card : ℝ) ^ (s - 1) ≤ (linEqSolCount c A' : ℝ) := by
  classical
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let i₂ : Fin s := ⟨2, by omega⟩
  let i₃ : Fin s := ⟨3, by omega⟩
  set R_dom : Finset (Fin s → ZMod p) :=
    Fintype.piFinset fun i : Fin s ↦ if 4 ≤ i.1 then X i else {0}
  let assemble : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) × (Fin s → ZMod p) → (Fin s → ZMod p) :=
    fun q i ↦
      if i.1 = 0 then q.1.1.1
      else if i.1 = 1 then q.1.1.2
      else if i.1 = 2 then q.1.2.1
      else if i.1 = 3 then q.1.2.2
      else q.2 i
  have hassemble_add : ∀ (x₀ x₁ x₂ x₃ : ZMod p) (x_R : Fin s → ZMod p),
      x_R ∈ R_dom → ∀ i : Fin s,
      assemble (((x₀, x₁), (x₂, x₃)), x_R) i =
        (if i = i₀ then x₀ else 0) + (if i = i₁ then x₁ else 0) +
          (if i = i₂ then x₂ else 0) + (if i = i₃ then x₃ else 0) + x_R i := by
    intro x₀ x₁ x₂ x₃ x_R hx_R i
    have hx_mem := Fintype.mem_piFinset.mp hx_R i
    by_cases h0 : i.1 = 0
    · have hi : i = i₀ := Fin.ext h0
      subst hi; simp_all [assemble, i₀, i₁, i₂, i₃]
    by_cases h1 : i.1 = 1
    · have hi : i = i₁ := Fin.ext h1
      subst hi; simp_all [assemble, i₀, i₁, i₂, i₃]
    by_cases h2 : i.1 = 2
    · have hi : i = i₂ := Fin.ext h2
      subst hi; simp_all [assemble, i₀, i₁, i₂, i₃]
    by_cases h3 : i.1 = 3
    · have hi : i = i₃ := Fin.ext h3
      subst hi; simp_all [assemble, i₀, i₁, i₂, i₃]
    have hne0 : i ≠ i₀ := fun h ↦ h0 (congrArg Fin.val h)
    have hne1 : i ≠ i₁ := fun h ↦ h1 (congrArg Fin.val h)
    have hne2 : i ≠ i₂ := fun h ↦ h2 (congrArg Fin.val h)
    have hne3 : i ≠ i₃ := fun h ↦ h3 (congrArg Fin.val h)
    simp [assemble, h0, h1, h2, h3, hne0, hne1, hne2, hne3]
  have hassemble_sum : ∀ (x₀ x₁ x₂ x₃ : ZMod p) (x_R : Fin s → ZMod p),
      x_R ∈ R_dom →
      (∑ i : Fin s, c i * assemble (((x₀, x₁), (x₂, x₃)), x_R) i) =
        c i₀ * x₀ + c i₁ * x₁ + c i₂ * x₂ + c i₃ * x₃ + ∑ i : Fin s, c i * x_R i := by
    intro x₀ x₁ x₂ x₃ x_R hx_R
    simp_rw [hassemble_add x₀ x₁ x₂ x₃ x_R hx_R, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp [Finset.sum_ite_eq']
  set P_all := ((X i₀ ×ˢ X i₁) ×ˢ (X i₂ ×ˢ X i₃)) ×ˢ R_dom
  let Q := P_all.filter fun q ↦
    c i₀ * q.1.1.1 + c i₁ * q.1.1.2 + c i₂ * q.1.2.1 + c i₃ * q.1.2.2 +
      ∑ i : Fin s, c i * q.2 i = 0
  have hQ_le : Q.card ≤ linEqSolCount c A' := by
    rw [linEqSolCount_def]
    refine Finset.card_le_card_of_injOn assemble ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, P_all, Finset.mem_product, Q] at hq
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [assemble]
        split_ifs with h0 h1 h2 h3
        · exact hX_sub i₀ hq.1.1.1.1
        · exact hX_sub i₁ hq.1.1.1.2
        · exact hX_sub i₂ hq.1.1.2.1
        · exact hX_sub i₃ hq.1.1.2.2
        · have h4 : 4 ≤ i.1 := by omega
          have hm := Fintype.mem_piFinset.mp hq.1.2 i
          simp only [h4, ↓reduceIte] at hm
          exact hX_sub i hm
      · rw [hassemble_sum _ _ _ _ _ hq.1.2]
        exact hq.2
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, P_all, Finset.mem_product, Q] at hq₁ hq₂
      have he0 : q₁.1.1.1 = q₂.1.1.1 := by simpa [assemble, i₀] using congr_fun heq i₀
      have he1 : q₁.1.1.2 = q₂.1.1.2 := by simpa [assemble, i₁] using congr_fun heq i₁
      have he2 : q₁.1.2.1 = q₂.1.2.1 := by simpa [assemble, i₂] using congr_fun heq i₂
      have he3 : q₁.1.2.2 = q₂.1.2.2 := by simpa [assemble, i₃] using congr_fun heq i₃
      have heR : q₁.2 = q₂.2 := by
        ext i
        by_cases h4 : 4 ≤ i.1
        · have hi := congr_fun heq i
          have hn0 : i.1 ≠ 0 := by omega
          have hn1 : i.1 ≠ 1 := by omega
          have hn2 : i.1 ≠ 2 := by omega
          have hn3 : i.1 ≠ 3 := by omega
          simpa [assemble, hn0, hn1, hn2, hn3] using hi
        · have hm1 := Fintype.mem_piFinset.mp hq₁.1.2 i
          have hm2 := Fintype.mem_piFinset.mp hq₂.1.2 i
          simp only [h4, ↓reduceIte, Finset.mem_singleton] at hm1 hm2
          rw [hm1, hm2]
      ext <;> simp [he0, he1, he2, he3, heR]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hQ_ge : (((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) *
      (R_dom.card : ℝ)) / (16 * (B.card : ℝ)) ≤ (Q.card : ℝ) :=
    card_heavy_quad_rem_filter_ge hs hc_ne hB_ne X hL_rep hrem_all
  have hprod_eq :
      ((X i₀).card : ℝ) * ((X i₁).card : ℝ) * ((X i₂).card : ℝ) * ((X i₃).card : ℝ) *
        (R_dom.card : ℝ) = ∏ i : Fin s, ((X i).card : ℝ) := by
    have hR_card : (R_dom.card : ℝ) =
        ∏ i : Fin s, if 4 ≤ i.1 then ((X i).card : ℝ) else 1 := by
      dsimp only [R_dom]
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hR_card]
    have hsplit4 : ∀ f : Fin s → ℝ,
        (∏ i : Fin s, f i) =
          f i₀ * f i₁ * f i₂ * f i₃ * ∏ i : Fin s, if 4 ≤ i.1 then f i else 1 := fun f ↦ by
      have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin s ↦ i.1 < 4) f).symm
      have h4_set : (Finset.univ.filter fun i : Fin s ↦ i.1 < 4) = {i₀, i₁, i₂, i₃} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hlt
          interval_cases hv : i.1
          · left; exact Fin.ext hv
          · right; left; exact Fin.ext hv
          · right; right; left; exact Fin.ext hv
          · right; right; right; exact Fin.ext hv
        · rintro (rfl | rfl | rfl | rfl) <;> simp [i₀, i₁, i₂, i₃]
      have hprod4 : (∏ i ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin s)), f i) =
          f i₀ * f i₁ * f i₂ * f i₃ := by
        rw [Finset.prod_insert (by simp [i₀, i₁, i₂, i₃]),
          Finset.prod_insert (by simp [i₁, i₂, i₃]),
          Finset.prod_insert (by simp [i₂, i₃]), Finset.prod_singleton]
        ring
      have hprod_ge4 : (∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ ¬ i.1 < 4), f i) =
          ∏ i : Fin s, if 4 ≤ i.1 then f i else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 2; ext i; omega
      rw [hpart, h4_set, hprod4, hprod_ge4]
    rw [hsplit4 (fun i ↦ ((X i).card : ℝ))]
  have hprod_ge :
      ((1 / 2) * α * (B.card : ℝ)) * ((1 / 2) * α * (B_rem.card : ℝ)) ^ (s - 1) ≤
        ∏ i : Fin s, ((X i).card : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin s ↦ ((X i).card : ℝ))
      (Finset.mem_univ i₁)]
    have herase_ge :
        ((1 / 2) * α * (B_rem.card : ℝ)) ^ (s - 1) ≤
          ∏ i ∈ Finset.univ.erase i₁, ((X i).card : ℝ) := by
      have hcard_er : (Finset.univ.erase i₁).card = s - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_er, ← Finset.prod_const]
      exact Finset.prod_le_prod₀
        (fun _ _ ↦ by positivity)
        (fun i hi ↦ hX_rem_ge i (Finset.ne_of_mem_erase hi))
    exact mul_le_mul hX1_ge herase_ge (by positivity) (Nat.cast_nonneg _)
  have halg :
      (((1 / 2) * α * (B.card : ℝ)) * ((1 / 2) * α * (B_rem.card : ℝ)) ^ (s - 1)) /
        (16 * (B.card : ℝ)) =
      (α ^ s / 2 ^ (s + 4)) * (B_rem.card : ℝ) ^ (s - 1) := by
    have hs1 : (s - 1) + 1 = s := by omega
    have hs4 : 4 + 1 + (s - 1) = s + 4 := by omega
    rw [mul_pow, mul_pow]
    calc (1 / 2 * α * (B.card : ℝ) *
            ((1 / 2) ^ (s - 1) * α ^ (s - 1) * (B_rem.card : ℝ) ^ (s - 1))) /
            (16 * (B.card : ℝ))
        = ((1 / 16) * (1 / 2) * (1 / 2) ^ (s - 1)) * (α ^ (s - 1) * α) *
            (B_rem.card : ℝ) ^ (s - 1) * ((B.card : ℝ) / (B.card : ℝ)) := by ring
      _ = (1 / 2 ^ (s + 4)) * α ^ s * (B_rem.card : ℝ) ^ (s - 1) * 1 := by
          rw [div_self hB_pos.ne', ← pow_succ, hs1,
            show (1 / 16 : ℝ) * (1 / 2) * (1 / 2) ^ (s - 1) =
              (1 / 2) ^ (4 + 1 + (s - 1)) by rw [pow_add, pow_add]; norm_num,
            hs4, one_div_pow]
      _ = (α ^ s / 2 ^ (s + 4)) * (B_rem.card : ℝ) ^ (s - 1) := by ring
  calc (α ^ s / 2 ^ (s + 4)) * (B_rem.card : ℝ) ^ (s - 1)
      = (((1 / 2) * α * (B.card : ℝ)) * ((1 / 2) * α * (B_rem.card : ℝ)) ^ (s - 1)) /
          (16 * (B.card : ℝ)) := halg.symm
    _ ≤ (∏ i : Fin s, ((X i).card : ℝ)) / (16 * (B.card : ℝ)) :=
        div_le_div_of_nonneg_right hprod_ge (by positivity)
    _ ≤ (Q.card : ℝ) := by rwa [← hprod_eq]
    _ ≤ (linEqSolCount c A' : ℝ) := Nat.cast_le.mpr hQ_le

end HeavyRemainderCounting

end ZMod
