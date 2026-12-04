module

public import PaperLib.NumberTheory.FlatExponentialSum.GridPowerIneq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.SchoenBSG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Modular Digit Cubes, Freiman Isomorphism, and Subcubic Additive Energy

This module develops the additive-combinatorial geometry of base-`2 * M` modular digit cubes
`digitCube p M r ⊆ ZMod p` for arbitrary parameters `(p, M, r)` satisfying `2 ≤ M` and
`(2 * M) ^ r ≤ p`, proved unconditionally under standard Lean axioms:

1. **Exact cardinality and Freiman `2`-isomorphism**: when `2 ≤ M` and `(2 * M) ^ r ≤ p`,
   base-`2 * M` digit evaluation embeds `FlatExponentialSum.gridBox M r` injectively without
   modular wrap-around onto `digitCube p M r`, yielding `(digitCube p M r).card = M ^ r`
   (`PaperLib.card_digitCube`) and an additive Freiman `2`-isomorphism
   (`PaperLib.isAddFreimanIso_digitCube`).
2. **Difference-set expansion**: transferring the product-grid sumset power inequality on
   `FlatExponentialSum.gridBox M r` via reflection and no-carry evaluation gives
   `#B ^ (2 * gridSumsetExp M) ≤ #(B - B)` for every subset `B ⊆ digitCube p M r`
   (`PaperLib.card_sub_digitCube_ge`).
3. **Unconditional subcubic additive energy**: combining difference-set expansion with Schoen's
   `K ^ 4` Balog–Szemerédi–Gowers theorem gives
   `E(S, S) ≤ 12 * #S ^ (3 - (2 * gridSumsetExp M - 1) / (3 + 2 * gridSumsetExp M))`
   for every subset `S ⊆ digitCube p M r` (`PaperLib.addEnergy_digitCube_le`).

## Main declarations

* `PaperLib.digitCube`: the base-`2 * M` modular digit cube in `ZMod p`.
* `PaperLib.mem_digitCube`: membership characterization for `digitCube p M r`.
* `PaperLib.card_digitCube`: exact cardinality `(digitCube p M r).card = M ^ r`.
* `PaperLib.isAddFreimanIso_digitCube`: additive Freiman `2`-isomorphism from
  `FlatExponentialSum.gridBox M r` onto `digitCube p M r`.
* `PaperLib.card_sub_digitCube_ge`: difference-set expansion
  `#B ^ (2 * FlatExponentialSum.gridSumsetExp M) ≤ #(B - B)` for `B ⊆ digitCube p M r`.
* `PaperLib.addEnergy_digitCube_le`: unconditional subcubic additive energy bound for arbitrary
  subsets `S ⊆ digitCube p M r`.
-/

public section

open scoped Pointwise

namespace PaperLib

open FlatExponentialSum

/-- The base-`2 * M` modular digit cube
`{∑ j < r, x_j * (2 * M) ^ j | x ∈ {0, …, M - 1} ^ r}` inside `ZMod p`. -/
@[expose]
def digitCube (p M r : ℕ) : Finset (ZMod p) :=
  (FlatExponentialSum.gridBox M r).image fun x ↦
    ∑ j : Fin r, (x j : ZMod p) * (2 * M : ZMod p) ^ (j : ℕ)

/-- Membership characterization for `PaperLib.digitCube`. -/
lemma mem_digitCube {p M r : ℕ} {z : ZMod p} :
    z ∈ digitCube p M r ↔
      ∃ x ∈ FlatExponentialSum.gridBox M r,
        (∑ j : Fin r, (x j : ZMod p) * (2 * M : ZMod p) ^ (j : ℕ)) = z :=
  Finset.mem_image

private def intBaseEval (B r : ℕ) (u : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, u j * (B : ℤ) ^ (j : ℕ)

private lemma intBaseEval_succ (B r : ℕ) (u : Fin (r + 1) → ℤ) :
    intBaseEval B (r + 1) u = u 0 + (B : ℤ) * intBaseEval B r (u ∘ Fin.succ) := by
  dsimp [intBaseEval]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_succ, pow_succ']
  ring

private lemma intBaseEval_bounds {B r : ℕ} (hB : 1 ≤ B) {u : Fin r → ℤ}
    (hu : ∀ j, 0 ≤ u j ∧ u j < (B : ℤ)) :
    0 ≤ intBaseEval B r u ∧ intBaseEval B r u < (B : ℤ) ^ r := by
  induction r with
  | zero => simp [intBaseEval]
  | succ r ih =>
    rw [intBaseEval_succ]
    obtain ⟨ih0, ih1⟩ := ih (u := u ∘ Fin.succ) fun j ↦ hu j.succ
    have hu0 := hu 0
    have hB_pos : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    refine ⟨by nlinarith, ?_⟩
    have hpow : (B : ℤ) ^ (r + 1) = (B : ℤ) * (B : ℤ) ^ r := pow_succ' (B : ℤ) r
    have ih_le : intBaseEval B r (u ∘ Fin.succ) ≤ (B : ℤ) ^ r - 1 := by omega
    have hu0_le : u 0 ≤ (B : ℤ) - 1 := by omega
    nlinarith

private lemma intBaseEval_injOn {B r : ℕ} {u v : Fin r → ℤ}
    (hu : ∀ j, 0 ≤ u j ∧ u j < (B : ℤ)) (hv : ∀ j, 0 ≤ v j ∧ v j < (B : ℤ))
    (heq : intBaseEval B r u = intBaseEval B r v) : u = v := by
  induction r with
  | zero => ext j; exact Fin.elim0 j
  | succ r ih =>
    rw [intBaseEval_succ, intBaseEval_succ] at heq
    have hu0 := hu 0
    have hv0 := hv 0
    set Su := intBaseEval B r (u ∘ Fin.succ)
    set Sv := intBaseEval B r (v ∘ Fin.succ)
    have hS_eq : Su = Sv := by nlinarith
    have hu0_eq : u 0 = v 0 := by nlinarith
    have htail : u ∘ Fin.succ = v ∘ Fin.succ :=
      ih (fun j ↦ hu j.succ) (fun j ↦ hv j.succ) hS_eq
    ext j
    refine Fin.cases hu0_eq (fun j' ↦ congr_fun htail j') j

private def digitEval (p M r : ℕ) (u : Fin r → ℤ) : ZMod p :=
  ∑ j : Fin r, (u j : ZMod p) * (2 * M : ZMod p) ^ (j : ℕ)

private lemma intCast_intBaseEval_eq (p M r : ℕ) (u : Fin r → ℤ) :
    ((intBaseEval (2 * M) r u : ℤ) : ZMod p) = digitEval p M r u := by
  dsimp [intBaseEval, digitEval]
  push_cast
  rfl

private lemma digitEval_zero (p M r : ℕ) : digitEval p M r 0 = 0 := by
  simp [digitEval]

private lemma digitEval_add (p M r : ℕ) (u v : Fin r → ℤ) :
    digitEval p M r (u + v) = digitEval p M r u + digitEval p M r v := by
  dsimp [digitEval]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (((u j + v j : ℤ) : ZMod p) * (2 * M : ZMod p) ^ (j : ℕ)) = _
  push_cast
  ring

private lemma digitEval_multiset_sum (p M r : ℕ) (s : Multiset (Fin r → ℤ)) :
    (s.map (digitEval p M r)).sum = digitEval p M r s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [digitEval_zero]
  | cons a s ih => simp [digitEval_add, ih]

private lemma digitEval_injOn_two_mul {p M r : ℕ} (hM : 1 ≤ M) (hp : (2 * M) ^ r ≤ p)
    {u v : Fin r → ℤ} (hu : ∀ j, 0 ≤ u j ∧ u j < 2 * (M : ℤ))
    (hv : ∀ j, 0 ≤ v j ∧ v j < 2 * (M : ℤ))
    (heq : digitEval p M r u = digitEval p M r v) : u = v := by
  have h2M : 1 ≤ 2 * M := by omega
  have hcast : ((intBaseEval (2 * M) r u : ℤ) : ZMod p) =
      ((intBaseEval (2 * M) r v : ℤ) : ZMod p) := by
    rwa [intCast_intBaseEval_eq, intCast_intBaseEval_eq]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
  rcases hcast with ⟨q, hq⟩
  have hu_b := intBaseEval_bounds h2M (by simpa using hu)
  have hv_b := intBaseEval_bounds h2M (by simpa using hv)
  have hp_bound : ((2 * M : ℕ) : ℤ) ^ r ≤ (p : ℤ) := by exact_mod_cast hp
  have hq0 : q = 0 := by
    by_contra hne
    have hq_split : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq_split with hlt | hgt <;> nlinarith
  have heval_eq : intBaseEval (2 * M) r u = intBaseEval (2 * M) r v := by
    rw [hq0, mul_zero] at hq
    linarith
  exact intBaseEval_injOn (by simpa using hu) (by simpa using hv) heval_eq

private lemma mem_gridBox_bounds {M r : ℕ} {x : Fin r → ℤ} (hx : x ∈ gridBox M r) (j : Fin r) :
    0 ≤ x j ∧ x j < (M : ℤ) := by
  have := (Fintype.mem_piFinset.1 (gridBox_def M r ▸ hx)) j
  exact Finset.mem_Ico.1 this

/-- When `2 ≤ M` and `(2 * M) ^ r ≤ p`, base-`2 * M` evaluation is injective on `gridBox M r`,
so `(digitCube p M r).card = M ^ r`. -/
theorem card_digitCube {p M r : ℕ} (hM : 2 ≤ M) (hp : (2 * M) ^ r ≤ p) :
    (digitCube p M r).card = M ^ r := by
  change ((gridBox M r).image (digitEval p M r)).card = M ^ r
  rw [Finset.card_image_of_injOn, card_gridBox]
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  refine digitEval_injOn_two_mul (by omega) hp (fun j ↦ ?_) (fun j ↦ ?_) hxy
  · have h := mem_gridBox_bounds hx j; omega
  · have h := mem_gridBox_bounds hy j; omega

/-- Base-`2 * M` digit evaluation induces an additive Freiman `2`-isomorphism from
`FlatExponentialSum.gridBox M r` onto `digitCube p M r` whenever `2 ≤ M` and `(2 * M) ^ r ≤ p`. -/
theorem isAddFreimanIso_digitCube {p M r : ℕ} (hM : 2 ≤ M) (hp : (2 * M) ^ r ≤ p) :
    IsAddFreimanIso 2 (FlatExponentialSum.gridBox M r : Set (Fin r → ℤ))
      (digitCube p M r : Set (ZMod p))
      (fun x ↦ ∑ j : Fin r, (x j : ZMod p) * (2 * M : ZMod p) ^ (j : ℕ)) := by
  change IsAddFreimanIso 2 (gridBox M r : Set (Fin r → ℤ)) (digitCube p M r : Set (ZMod p))
    (digitEval p M r)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))
  · intro x hx y hy hxy
    refine digitEval_injOn_two_mul (by omega) hp (fun j ↦ ?_) (fun j ↦ ?_) hxy
    · have h := mem_gridBox_bounds (Finset.mem_coe.1 hx) j; omega
    · have h := mem_gridBox_bounds (Finset.mem_coe.1 hy) j; omega
  · intro z hz
    dsimp [digitCube] at hz
    rw [Finset.coe_image] at hz
    exact hz
  · intro s t hsA htA hs ht
    rw [digitEval_multiset_sum, digitEval_multiset_sum]
    rcases Multiset.card_eq_two.1 hs with ⟨x₁, x₂, rfl⟩
    rcases Multiset.card_eq_two.1 ht with ⟨y₁, y₂, rfl⟩
    have hx₁ := hsA (Multiset.mem_cons_self x₁ {x₂})
    have hx₂ := hsA (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self x₂))
    have hy₁ := htA (Multiset.mem_cons_self y₁ {y₂})
    have hy₂ := htA (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y₂))
    rw [Multiset.sum_pair, Multiset.sum_pair]
    refine ⟨fun heq ↦ digitEval_injOn_two_mul (by omega) hp (fun j ↦ ?_) (fun j ↦ ?_) heq,
      congr_arg (digitEval p M r)⟩
    · have h1 := mem_gridBox_bounds (Finset.mem_coe.1 hx₁) j
      have h2 := mem_gridBox_bounds (Finset.mem_coe.1 hx₂) j
      simp only [Pi.add_apply]; omega
    · have h1 := mem_gridBox_bounds (Finset.mem_coe.1 hy₁) j
      have h2 := mem_gridBox_bounds (Finset.mem_coe.1 hy₂) j
      simp only [Pi.add_apply]; omega

/-- Difference-set expansion `#B ^ (2 * gridSumsetExp M) ≤ #(B - B)` for any subset `B`
of the modular digit cube `digitCube p M r` whenever `2 ≤ M` and `(2 * M) ^ r ≤ p`. -/
theorem card_sub_digitCube_ge {p M r : ℕ} (hM : 2 ≤ M) (hp : (2 * M) ^ r ≤ p)
    {B : Finset (ZMod p)} (hB : B ⊆ digitCube p M r) :
    (B.card : ℝ) ^ (2 * FlatExponentialSum.gridSumsetExp M) ≤ ((B - B).card : ℝ) := by
  classical
  let B0 : Finset (Fin r → ℤ) := (gridBox M r).filter fun x ↦ digitEval p M r x ∈ B
  have hB0_sub : B0 ⊆ gridBox M r := Finset.filter_subset _ _
  have hinj_box : Set.InjOn (digitEval p M r) (gridBox M r : Set (Fin r → ℤ)) :=
    (isAddFreimanIso_digitCube hM hp).bijOn.injOn
  have hB0_img : B0.image (digitEval p M r) = B := by
    ext z
    simp only [B0, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨x, ⟨_, hxB⟩, hxz⟩ ↦ hxz ▸ hxB, fun hz ↦ ?_⟩
    have hz_dc := hB hz
    dsimp [digitCube] at hz_dc
    rcases Finset.mem_image.1 hz_dc with ⟨x, hx_grid, rfl⟩
    exact ⟨x, ⟨hx_grid, hz⟩, rfl⟩
  have hB0_card : B0.card = B.card := by
    rw [← hB0_img, Finset.card_image_of_injOn (hinj_box.mono (Finset.coe_subset.2 hB0_sub))]
  let topVec : Fin r → ℤ := fun _ ↦ (M : ℤ) - 1
  let B1 : Finset (Fin r → ℤ) := B0.image fun x ↦ topVec - x
  have hB1_sub : B1 ⊆ gridBox M r := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    rw [gridBox_def, Fintype.mem_piFinset]
    intro j
    have hxj := mem_gridBox_bounds (hB0_sub hx) j
    rw [Finset.mem_Ico]
    dsimp [topVec]
    omega
  have hB1_card : B1.card = B.card := by
    rw [← hB0_card]
    refine Finset.card_image_of_injective _ fun x y hxy ↦ ?_
    ext j
    have := congr_fun hxy j
    dsimp [topVec] at this
    omega
  have hgrid_ineq := card_add_gridBox_ge hM hB0_sub hB1_sub
  rw [hB0_card, hB1_card, ← sq, ← Real.rpow_natCast (B.card : ℝ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (2 : ℕ) * gridSumsetExp M = 2 * gridSumsetExp M by
      norm_num] at hgrid_ineq
  have hadd_le_sub : (B0 + B1).card ≤ (B - B).card := by
    refine Finset.card_le_card_of_injOn (fun z ↦ digitEval p M r z - digitEval p M r topVec) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      rcases Finset.mem_add.1 hz with ⟨x, hx, y', hy', rfl⟩
      rcases Finset.mem_image.1 hy' with ⟨y, hy, rfl⟩
      have hxB : digitEval p M r x ∈ B := (Finset.mem_filter.1 hx).2
      have hyB : digitEval p M r y ∈ B := (Finset.mem_filter.1 hy).2
      have heval : digitEval p M r (x + (topVec - y)) - digitEval p M r topVec =
          digitEval p M r x - digitEval p M r y := by
        have h1 : x + (topVec - y) + y = x + topVec := by abel
        have h2 : digitEval p M r (x + (topVec - y)) + digitEval p M r y =
            digitEval p M r x + digitEval p M r topVec := by
          rw [← digitEval_add, h1, digitEval_add]
        calc digitEval p M r (x + (topVec - y)) - digitEval p M r topVec
            = (digitEval p M r (x + (topVec - y)) + digitEval p M r y) -
                digitEval p M r y - digitEval p M r topVec := by abel
          _ = (digitEval p M r x + digitEval p M r topVec) -
                digitEval p M r y - digitEval p M r topVec := by rw [h2]
          _ = digitEval p M r x - digitEval p M r y := by abel
      dsimp
      rw [heval]
      exact Finset.sub_mem_sub hxB hyB
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [Finset.mem_coe] at hz₁ hz₂
      have heval_eq : digitEval p M r z₁ = digitEval p M r z₂ := sub_left_injective heq
      have hbound : ∀ z ∈ B0 + B1, ∀ j, 0 ≤ z j ∧ z j < 2 * (M : ℤ) := by
        intro z hz j
        rcases Finset.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
        have hxj := mem_gridBox_bounds (hB0_sub hx) j
        have hyj := mem_gridBox_bounds (hB1_sub hy) j
        simp only [Pi.add_apply]
        omega
      exact digitEval_injOn_two_mul (by omega) hp (hbound z₁ hz₁) (hbound z₂ hz₂) heval_eq
  exact hgrid_ineq.trans (by exact_mod_cast hadd_le_sub)

private lemma addEnergy_pos_of_nonempty {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) : 0 < Finset.addEnergy S S := by
  obtain ⟨a, ha⟩ := hS
  have hmem : ((a, a), (a, a)) ∈ (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
      fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2) := by
    simp [ha]
  exact Finset.card_pos.2 ⟨_, hmem⟩

private lemma addEnergy_le_card_cube {α : Type*} [AddCommGroup α] [DecidableEq α]
    (S : Finset α) : Finset.addEnergy S S ≤ S.card ^ 3 := by
  have hinj : Set.InjOn (fun q : (α × α) × (α × α) ↦ (q.1.1, q.2.1, q.1.2))
      ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2) :
        Set ((α × α) × (α × α))) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    have h1 : q₁.1.1 = q₂.1.1 := congr_arg (fun p ↦ p.1) heq
    have h2 : q₁.2.1 = q₂.2.1 := congr_arg (fun p ↦ p.2.1) heq
    have h3 : q₁.1.2 = q₂.1.2 := congr_arg (fun p ↦ p.2.2) heq
    have h4 : q₁.2.2 = q₂.2.2 := by
      have ha : q₁.1.1 + q₁.2.1 = q₁.1.2 + q₁.2.2 := hq₁.2
      have hb : q₂.1.1 + q₂.2.1 = q₂.1.2 + q₂.2.2 := hq₂.2
      rw [← h1, ← h2, ← h3, ha] at hb
      exact add_left_cancel hb
    exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have hsub : ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2).image
      fun q ↦ (q.1.1, q.2.1, q.1.2)) ⊆ S ×ˢ (S ×ˢ S) := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
    have hq' := (Finset.mem_filter.1 hq).1
    rcases Finset.mem_product.1 hq' with ⟨hq1, hq2⟩
    rcases Finset.mem_product.1 hq1 with ⟨ha1, ha2⟩
    rcases Finset.mem_product.1 hq2 with ⟨hb1, _⟩
    exact Finset.mem_product.2 ⟨ha1, Finset.mem_product.2 ⟨hb1, ha2⟩⟩
  calc Finset.addEnergy S S
      = ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2).image
          fun q ↦ (q.1.1, q.2.1, q.1.2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S ×ˢ (S ×ˢ S)).card := Finset.card_le_card hsub
    _ = S.card ^ 3 := by simp [Finset.card_product]; ring

/-- Unconditional subcubic additive energy bound for any subset `S` of the modular digit cube
`digitCube p M r` whenever `2 ≤ M` and `(2 * M) ^ r ≤ p`. -/
theorem addEnergy_digitCube_le {p M r : ℕ} (hM : 2 ≤ M) (hp : (2 * M) ^ r ≤ p)
    {S : Finset (ZMod p)} (hS : S ⊆ digitCube p M r) :
    (Finset.addEnergy S S : ℝ) ≤
      12 * (S.card : ℝ) ^
        (3 - (2 * FlatExponentialSum.gridSumsetExp M - 1) /
          (3 + 2 * FlatExponentialSum.gridSumsetExp M)) := by
  by_cases hS_empty : S = ∅
  · subst hS_empty
    simp only [Finset.addEnergy_empty_left, Nat.cast_zero, Finset.card_empty]
    positivity
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS_empty
    set τ : ℝ := gridSumsetExp M
    have hτ := gridSumsetExp_mem_Ioo hM
    set δ : ℝ := 2 * τ - 1
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hτ.1]
    have hδ_lt : δ < 1 := by dsimp [δ]; linarith [hτ.2]
    have h4δ_pos : 0 < 4 + δ := by linarith
    have h32τ : 3 + 2 * τ = 4 + δ := by dsimp [δ]; ring
    set E : ℝ := (Finset.addEnergy S S : ℝ)
    set N : ℝ := (S.card : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.2 hS_ne.card_pos
    have hE_pos : 0 < E := Nat.cast_pos.2 (addEnergy_pos_of_nonempty hS_ne)
    have hE_le : E ≤ N ^ 3 := by dsimp [E, N]; exact_mod_cast addEnergy_le_card_cube S
    set K : ℝ := N ^ 3 / E
    have hK_ge1 : 1 ≤ K := (one_le_div hE_pos).2 hE_le
    have hK_pos : 0 < K := by positivity
    have hE_eq : N ^ 3 / K = E := by
      dsimp [K]
      field_simp [hE_pos.ne', hN_pos.ne']
    obtain ⟨B, hBS, hB_lb, hB_sub_ub⟩ :=
      Finset.schoen_balog_szemeredi_gowers_sub hK_ge1 hS_ne hE_eq.le
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB_lb
    have hsub_ge := card_sub_digitCube_ge hM hp (hBS.trans hS)
    have hB_split : (B.card : ℝ) ^ (2 * τ) = (B.card : ℝ) ^ δ * (B.card : ℝ) := by
      rw [show 2 * τ = δ + 1 by dsimp [δ]; ring, Real.rpow_add hB_pos, Real.rpow_one]
    have hBδ_le : (B.card : ℝ) ^ δ ≤ 4096 * K ^ 4 := by
      have h1 : (B.card : ℝ) ^ δ * (B.card : ℝ) ≤ (4096 * K ^ 4) * (B.card : ℝ) := by
        calc (B.card : ℝ) ^ δ * (B.card : ℝ)
            = (B.card : ℝ) ^ (2 * τ) := hB_split.symm
          _ ≤ ((B - B).card : ℝ) := hsub_ge
          _ ≤ 4096 * K ^ 4 * (B.card : ℝ) := hB_sub_ub
      exact le_of_mul_le_mul_right h1 hB_pos
    have hNK_pow : (N / (4 * K)) ^ δ ≤ (B.card : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) hB_lb hδ_pos.le
    have hN_pow : N ^ δ ≤ 4096 * 4 ^ δ * K ^ (4 + δ) := by
      have hdiv_pow : (N / (4 * K)) ^ δ = N ^ δ / ((4 : ℝ) ^ δ * K ^ δ) := by
        rw [Real.div_rpow hN_pos.le (by positivity), Real.mul_rpow (by positivity) hK_pos.le]
      have h1 : N ^ δ / ((4 : ℝ) ^ δ * K ^ δ) ≤ 4096 * K ^ 4 := hdiv_pow ▸ hNK_pow.trans hBδ_le
      have h2 := (div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ δ * K ^ δ)).1 h1
      calc N ^ δ ≤ 4096 * K ^ 4 * ((4 : ℝ) ^ δ * K ^ δ) := h2
        _ = 4096 * (4 : ℝ) ^ δ * (K ^ 4 * K ^ δ) := by ring
        _ = 4096 * (4 : ℝ) ^ δ * K ^ (4 + δ) := by
            rw [← Real.rpow_natCast K 4, ← Real.rpow_add hK_pos]
            norm_num
    have hconst_le : 4096 * (4 : ℝ) ^ δ ≤ (12 : ℝ) ^ (4 + δ) := by
      have h4_lt : (4 : ℝ) ^ δ ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_lt.le
      have h12_ge : (12 : ℝ) ^ (4 : ℝ) ≤ (12 : ℝ) ^ (4 + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h12_4 : (12 : ℝ) ^ (4 : ℝ) = 20736 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      nlinarith
    have hN_12K : N ^ δ ≤ (12 * K) ^ (4 + δ) := by
      calc N ^ δ ≤ 4096 * (4 : ℝ) ^ δ * K ^ (4 + δ) := hN_pow
        _ ≤ (12 : ℝ) ^ (4 + δ) * K ^ (4 + δ) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = (12 * K) ^ (4 + δ) := (Real.mul_rpow (by positivity) hK_pos.le).symm
    have h12K_eq : (12 * K) ^ (4 + δ) =
        (12 : ℝ) ^ (4 + δ) * N ^ (3 * (4 + δ)) / E ^ (4 + δ) := by
      dsimp [K]
      rw [show 12 * (N ^ 3 / E) = (12 * N ^ 3) / E by ring]
      rw [Real.div_rpow (by positivity) hE_pos.le, Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_natCast N 3, ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [h12K_eq] at hN_12K
    have hE_pow : E ^ (4 + δ) ≤ (12 * N ^ (3 - δ / (4 + δ))) ^ (4 + δ) := by
      have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hE_pos (4 + δ))).1 hN_12K
      have h2 : E ^ (4 + δ) ≤ (12 : ℝ) ^ (4 + δ) * N ^ (3 * (4 + δ)) / N ^ δ :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hN_pos δ)).2 (by linarith)
      have hN_exp : N ^ (3 * (4 + δ)) / N ^ δ = (N ^ (3 - δ / (4 + δ))) ^ (4 + δ) := by
        rw [← Real.rpow_sub hN_pos, ← Real.rpow_mul hN_pos.le]
        congr 1
        field_simp [h4δ_pos.ne']
      calc E ^ (4 + δ)
          ≤ (12 : ℝ) ^ (4 + δ) * N ^ (3 * (4 + δ)) / N ^ δ := h2
        _ = (12 : ℝ) ^ (4 + δ) * (N ^ (3 * (4 + δ)) / N ^ δ) := by ring
        _ = (12 : ℝ) ^ (4 + δ) * (N ^ (3 - δ / (4 + δ))) ^ (4 + δ) := by rw [hN_exp]
        _ = (12 * N ^ (3 - δ / (4 + δ))) ^ (4 + δ) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
    have hfinal := Real.rpow_le_rpow (by positivity) hE_pow (one_div_pos.2 h4δ_pos).le
    rw [← Real.rpow_mul hE_pos.le, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel h4δ_pos.ne', Real.rpow_one, Real.rpow_one] at hfinal
    simpa [h32τ, δ, τ, E, N] using hfinal

example :
    Nontrivial (ZMod 17) ∧
      (digitCube 17 2 2).card = 4 ∧
      (4 : ℝ) ^ (2 * FlatExponentialSum.gridSumsetExp 2) ≤
        ((digitCube 17 2 2 - digitCube 17 2 2).card : ℝ) ∧
      (Finset.addEnergy (digitCube 17 2 2) (digitCube 17 2 2) : ℝ) ≤
        12 * (4 : ℝ) ^
          (3 - (2 * FlatExponentialSum.gridSumsetExp 2 - 1) /
            (3 + 2 * FlatExponentialSum.gridSumsetExp 2)) := by
  have h17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hcard : (digitCube 17 2 2).card = 4 := card_digitCube (by decide) (by decide)
  have hsub := card_sub_digitCube_ge (by decide) (by decide) (Finset.Subset.refl (digitCube 17 2 2))
  have henergy := addEnergy_digitCube_le (by decide) (by decide)
    (Finset.Subset.refl (digitCube 17 2 2))
  rw [hcard] at hsub henergy
  norm_num at hsub henergy
  exact ⟨inferInstance, hcard, hsub, henergy⟩

end PaperLib
