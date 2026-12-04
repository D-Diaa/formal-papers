module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Jordan
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.GroupAction.FinRotate

/-!
# Primitivity Obstructions, Cyclic Block Systems, and Generation by Full Cycles

This module develops reusable criteria for transitivity, primitivity, and full-group or
alternating-group generation in finite symmetric groups `Equiv.Perm α` and `Equiv.Perm (Fin n)`:
1. **Intransitivity, fiber-permuting blocks, and Wielandt's swap-primitivity criterion**: proper
   nonempty generator-invariant subsets on finite sets obstruct pretransitivity (`closure S < ⊤`);
   fiber-permuting generators preserve singleton fibers as blocks and obstruct preprimitivity when a
   fiber is nontrivial and proper; and a subgroup containing a transposition equals `⊤` iff it acts
   preprimitively (Wielandt, *Finite Permutation Groups*, 1964).
2. **Block classification of cyclic rotations and Janusz's theorem**: blocks of
   `Subgroup.zpowers (finRotate n)` containing `0` equal `{x : Fin n | d ∣ x.val}` (`d ∣ n`),
   general nontrivial blocks are residue classes modulo `1 < d < n`, and a full cycle `σ` with a
   transposition `Equiv.swap a b` (`(σ ^ q) a = b`) generates `Equiv.Perm α` iff
   `Int.gcd q (Fintype.card α) = 1` (G. J. Janusz, *L'Enseignement Mathématique (2)* 38 (1992),
   41–53, Corollary 4).
3. **Iradmusa–Taleb theorem & adjacent swaps**: for `a < c < b` in `Fin n`,
   `Subgroup.closure {finRotate n, [a, b, c].formPerm}` acts preprimitively iff
   `Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1`, generating `⊤` when `Even n` and
   `alternatingGroup (Fin n)` when `Odd n` (M. N. Iradmusa and R. Taleb, *Bull. Iranian Math.
   Soc.* 44 (2018), 1457–1470, Theorems 1.1 & 1.3); linearly adjacent swaps generate
   `Equiv.Perm (Fin n)`; plus explicit benchmark witnesses on `Fin 4`, `Fin 5`, and `Fin 6`.

## Main declarations

- `Equiv.Perm.not_isPretransitive_of_invariant_set`, `Equiv.Perm.closure_lt_top_of_invariant_set`,
  `Equiv.Perm.isBlock_preimage_singleton_of_fiber_perm`,
  `Equiv.Perm.not_isPreprimitive_of_fiber_perm`, `Equiv.Perm.closure_lt_top_of_fiber_perm`,
  `Equiv.Perm.closure_lt_top_of_fiber_equiv`:
  invariant-subset and fiber-permuting obstructions.
- `Equiv.Perm.isPreprimitive_top`, `Equiv.Perm.lt_top_of_not_isPreprimitive`,
  `Equiv.Perm.lt_top_of_not_isPretransitive`,
  `Equiv.Perm.eq_top_iff_isPreprimitive_of_isSwap_mem`,
  `Equiv.Perm.eq_top_of_alternatingGroup_le_of_sign_eq_neg_one`: Wielandt's swap-primitivity
  criterion and odd-permutation lifting over `alternatingGroup α`.
- `Equiv.Perm.exists_dvd_of_isBlock_zpowers_finRotate_zero_mem`,
  `Equiv.Perm.exists_dvd_lt_of_isBlock_zpowers_finRotate_zero_mem`,
  `Equiv.Perm.exists_mod_eq_of_isBlock_zpowers_finRotate`,
  `Equiv.Perm.closure_fullCycle_swap_eq_top_iff`, `Equiv.Perm.closure_finRotate_swap_eq_top_iff`:
  `finRotate n` block classification and Janusz's full-cycle + transposition theorem.
- `Equiv.Perm.isThreeCycle_formPerm_three`, `Equiv.Perm.formPerm_three_swap_eq_inv`,
  `Equiv.Perm.closure_pair_formPerm_three_swap`,
  `Equiv.Perm.closure_finRotate_formPerm_three_comm`,
  `Equiv.Perm.isPreprimitive_closure_finRotate_formPerm_three_iff`,
  `Equiv.Perm.closure_finRotate_formPerm_three_eq_top_iff_of_even`,
  `Equiv.Perm.closure_finRotate_formPerm_three_eq_alternatingGroup_iff_of_odd`: three-cycle
  orientation invariance and the Iradmusa–Taleb theorem.
- `Equiv.Perm.eq_top_of_adjacent_swaps_mem`, `Equiv.Perm.closure_adjacent_swaps_eq_top`, and
  concrete witnesses `Equiv.Perm.closure_finRotate_four_swap_zero_two_lt_top`,
  `Equiv.Perm.closure_finRotate_four_formPerm_zero_three_one_eq_top`,
  `Equiv.Perm.closure_finRotate_five_swap_zero_two_eq_top`,
  `Equiv.Perm.closure_finRotate_five_formPerm_zero_four_two_eq_alternatingGroup`,
  `Equiv.Perm.not_isPreprimitive_closure_finRotate_six_formPerm_zero_four_two`,
  `Equiv.Perm.closure_finRotate_six_formPerm_zero_four_two_lt_top`,
  `Equiv.Perm.closure_finRotate_six_swap_zero_three_lt_top`,
  `Equiv.Perm.closure_finRotate_six_swap_zero_four_lt_top`,
  `Equiv.Perm.closure_finRotate_six_formPerm_zero_four_three_eq_top`.
-/

public section

open scoped Pointwise

namespace Equiv.Perm

/-! ### 1. Intransitivity, Fiber-Permuting Partitions & Wielandt's Criterion -/

section PrimitivityCriteria

/-- The top subgroup `⊤ : Subgroup (Equiv.Perm α)` acts preprimitively on `α`. -/
theorem isPreprimitive_top (α : Type*) :
    MulAction.IsPreprimitive (⊤ : Subgroup (Equiv.Perm α)) α where
  exists_smul_eq x y :=
    let ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm α) x y
    ⟨⟨g, Subgroup.mem_top g⟩, hg⟩
  isTrivialBlock_of_isBlock hB :=
    MulAction.IsPreprimitive.isTrivialBlock_of_isBlock (MulAction.isBlock_top.mp hB)

/-- Any subgroup of `Equiv.Perm α` whose action on `α` is not preprimitive is a proper subgroup. -/
theorem lt_top_of_not_isPreprimitive {α : Type*} {H : Subgroup (Equiv.Perm α)}
    (h : ¬ MulAction.IsPreprimitive H α) : H < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ h (htop ▸ isPreprimitive_top α)

/-- Any subgroup of `Equiv.Perm α` whose action on `α` is not pretransitive is a proper subgroup. -/
theorem lt_top_of_not_isPretransitive {α : Type*} {H : Subgroup (Equiv.Perm α)}
    (h : ¬ MulAction.IsPretransitive H α) : H < ⊤ :=
  lt_top_of_not_isPreprimitive fun hprim ↦ h hprim.toIsPretransitive

/-- On a finite type `α`, if every generator in `S : Set (Equiv.Perm α)` maps a nonempty proper
subset `Δ : Set α` into itself, then `Subgroup.closure S` does not act pretransitively on `α` and
`Subgroup.closure S < ⊤`. -/
theorem not_isPretransitive_of_invariant_set {α : Type*} [Finite α] {S : Set (Equiv.Perm α)}
    {Δ : Set α} (hΔ_ne : Δ.Nonempty) (hΔ_univ : Δ ≠ _root_.Set.univ)
    (hinv : ∀ g ∈ S, ∀ x ∈ Δ, g x ∈ Δ) :
    ¬ MulAction.IsPretransitive ↥(Subgroup.closure S) α ∧ Subgroup.closure S < ⊤ := by
  have hnt : ¬ MulAction.IsPretransitive ↥(Subgroup.closure S) α := by
    have hle : Subgroup.closure S ≤ MulAction.stabilizer (Equiv.Perm α) Δ :=
      (MulAction.stabilizer (Equiv.Perm α) Δ).closure_le.mpr fun g hg ↦
        (MulAction.mem_stabilizer_set' Δ.toFinite).mpr fun x hx ↦ hinv g hg x hx
    obtain ⟨x₀, hx₀⟩ := hΔ_ne
    obtain ⟨y₀, hy₀⟩ := _root_.Set.nonempty_compl.mpr hΔ_univ
    intro htrans
    obtain ⟨⟨h, hh⟩, hxy⟩ := htrans.exists_smul_eq x₀ y₀
    exact hy₀ ((hle hh : h • Δ = Δ) ▸ ⟨x₀, hx₀, hxy⟩)
  exact ⟨hnt, lt_top_of_not_isPretransitive hnt⟩

/-- On a finite type `α`, if every generator in `S : Set (Equiv.Perm α)` maps a nonempty proper
subset `Δ : Set α` into itself, then `Subgroup.closure S < ⊤`. -/
theorem closure_lt_top_of_invariant_set {α : Type*} [Finite α] {S : Set (Equiv.Perm α)}
    {Δ : Set α} (hΔ_ne : Δ.Nonempty) (hΔ_univ : Δ ≠ _root_.Set.univ)
    (hinv : ∀ g ∈ S, ∀ x ∈ Δ, g x ∈ Δ) :
    Subgroup.closure S < ⊤ :=
  (not_isPretransitive_of_invariant_set hΔ_ne hΔ_univ hinv).2

private def fiberPermSubgroup {α β : Type*} (f : α → β) : Subgroup (Equiv.Perm α) where
  carrier := {g : Equiv.Perm α | ∃ π : Equiv.Perm β, ∀ x, f (g x) = π (f x)}
  one_mem' := ⟨1, fun _ ↦ rfl⟩
  mul_mem' := fun {_ _} ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ ↦
    ⟨π₁ * π₂, fun x ↦ by simp only [coe_mul, Function.comp_apply, hπ₁, hπ₂]⟩
  inv_mem' := fun {g} ⟨π, hπ⟩ ↦ ⟨π⁻¹, fun x ↦ π.injective (by simpa using (hπ (g⁻¹ x)).symm)⟩

/-- If every generator in `S : Set (Equiv.Perm α)` intertwines `f : α → β` with some permutation of
`β`, then every singleton fiber `f ⁻¹' {b}` is a block for `Subgroup.closure S`. -/
theorem isBlock_preimage_singleton_of_fiber_perm {α β : Type*} {S : Set (Equiv.Perm α)}
    {f : α → β} (hf : ∀ g ∈ S, ∃ π : Equiv.Perm β, ∀ x, f (g x) = π (f x)) (b : β) :
    MulAction.IsBlock ↥(Subgroup.closure S) (f ⁻¹' {b}) := by
  have hle : Subgroup.closure S ≤ fiberPermSubgroup f := (fiberPermSubgroup f).closure_le.mpr hf
  rw [MulAction.isBlock_iff_smul_eq_of_mem]; rintro ⟨h, hh⟩ a ha hha
  obtain ⟨π, hπ⟩ := hle hh
  have ha_eq : f a = b := by simpa using ha
  have hha_eq : f (h a) = b := by simpa [Subgroup.smul_def, Perm.smul_def] using hha
  have hπb : π b = b := (congrArg π ha_eq.symm).trans ((hπ a).symm.trans hha_eq)
  ext w; simp only [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, Perm.smul_def,
    Set.mem_preimage, Set.mem_singleton_iff]
  have hhw : h (h⁻¹ w) = w := by simp
  exact ⟨fun hw ↦ by have h1 := congrArg π hw; rwa [← hπ (h⁻¹ w), hhw, hπb] at h1,
    fun hw ↦ π.injective (by rw [← hπ (h⁻¹ w), hhw, hw, hπb])⟩

/-- If every generator in `S : Set (Equiv.Perm α)` intertwines `f : α → β` with a permutation of
`β`, and `f` identifies two distinct points `x₁ ≠ x₂` while separating `y` from `x₁`, then
`Subgroup.closure S` does not act preprimitively on `α`. -/
theorem not_isPreprimitive_of_fiber_perm {α β : Type*} {S : Set (Equiv.Perm α)} {f : α → β}
    (hf : ∀ g ∈ S, ∃ π : Equiv.Perm β, ∀ x, f (g x) = π (f x)) {x₁ x₂ y : α}
    (hx : x₁ ≠ x₂) (hfx : f x₁ = f x₂) (hfy : f y ≠ f x₁) :
    ¬ MulAction.IsPreprimitive ↥(Subgroup.closure S) α := by
  intro hprim
  have hB := isBlock_preimage_singleton_of_fiber_perm hf (f x₁)
  rcases hprim.isTrivialBlock_of_isBlock hB with hsub | huniv
  · exact hx (hsub (by simp) (by simp [hfx.symm]))
  · exact hfy (by simpa using _root_.Set.eq_univ_iff_forall.mp huniv y)

/-- If every generator in `S : Set (Equiv.Perm α)` intertwines `f : α → β` with a permutation of
`β`, and `f` identifies two distinct points `x₁ ≠ x₂` while separating `y` from `x₁`, then
`Subgroup.closure S` is not preprimitive on `α` and `Subgroup.closure S < ⊤`. -/
theorem closure_lt_top_of_fiber_perm {α β : Type*} {S : Set (Equiv.Perm α)} {f : α → β}
    (hf : ∀ g ∈ S, ∃ π : Equiv.Perm β, ∀ x, f (g x) = π (f x)) {x₁ x₂ y : α}
    (hx : x₁ ≠ x₂) (hfx : f x₁ = f x₂) (hfy : f y ≠ f x₁) :
    ¬ MulAction.IsPreprimitive ↥(Subgroup.closure S) α ∧ Subgroup.closure S < ⊤ :=
  have hnp := not_isPreprimitive_of_fiber_perm hf hx hfx hfy
  ⟨hnp, lt_top_of_not_isPreprimitive hnp⟩

/-- If every generator in `S : Set (Equiv.Perm α)` preserves fiber equality of `f : α → β`
(`f x = f y ↔ f (g x) = f (g y)`) and `f` identifies two distinct points `x₁ ≠ x₂` while
separating `z` from `x₁`, then `Subgroup.closure S < ⊤`. -/
theorem closure_lt_top_of_fiber_equiv {α β : Type*} {S : Set (Equiv.Perm α)} (f : α → β)
    {x₁ x₂ z : α} (hx12 : x₁ ≠ x₂) (hfx : f x₁ = f x₂) (hfz : f x₁ ≠ f z)
    (hfiber : ∀ g ∈ S, ∀ x y : α, f x = f y ↔ f (g x) = f (g y)) :
    Subgroup.closure S < ⊤ := by
  classical
  rw [lt_top_iff_ne_top]; intro htop
  have hmem : Equiv.swap x₂ z ∈ Subgroup.closure S := by rw [htop]; exact Subgroup.mem_top _
  have hpres : ∀ σ ∈ Subgroup.closure S, ∀ x y : α, f x = f y ↔ f (σ x) = f (σ y) := by
    intro σ hσ; induction hσ using Subgroup.closure_induction with
    | mem g hg => exact hfiber g hg
    | one => exact fun _ _ ↦ Iff.rfl
    | mul σ₁ σ₂ _ _ ih₁ ih₂ => exact fun x y ↦ (ih₂ x y).trans (ih₁ (σ₂ x) (σ₂ y))
    | inv σ₁ _ ih₁ => exact fun x y ↦ by simpa using (ih₁ (σ₁⁻¹ x) (σ₁⁻¹ y)).symm
  have hswap := (hpres _ hmem x₁ x₂).mp hfx
  rw [Equiv.swap_apply_of_ne_of_ne hx12 (fun h ↦ hfz (h ▸ rfl)), Equiv.swap_apply_left] at hswap
  exact hfz hswap

/-- Wielandt's swap-primitivity criterion: a subgroup `H` of `Equiv.Perm α` on a finite type `α`
that contains a transposition equals `⊤` if and only if `H` acts preprimitively on `α`. -/
theorem eq_top_iff_isPreprimitive_of_isSwap_mem {α : Type*} [Finite α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} (hswap : ∃ g ∈ H, g.IsSwap) :
    H = ⊤ ↔ MulAction.IsPreprimitive H α := by
  refine ⟨fun htop ↦ htop ▸ isPreprimitive_top α, fun hprim ↦ ?_⟩
  obtain ⟨g, hgH, hg_swap⟩ := hswap
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim g hg_swap hgH

/-- If a subgroup `H` of `Equiv.Perm α` contains `alternatingGroup α` together with at least one odd
permutation, then `H = ⊤`. -/
theorem eq_top_of_alternatingGroup_le_of_sign_eq_neg_one {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} (halt : alternatingGroup α ≤ H)
    (hodd : ∃ g ∈ H, Equiv.Perm.sign g = -1) : H = ⊤ := by
  rw [eq_top_iff]; intro σ _; obtain ⟨g, hgH, hgsign⟩ := hodd
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg1
  · exact halt (mem_alternatingGroup.mpr h1)
  · have hmul : σ * g ∈ alternatingGroup α := by
      rw [mem_alternatingGroup, map_mul, hneg1, hgsign]; rfl
    simpa only [mul_inv_cancel_right] using H.mul_mem (halt hmul) (H.inv_mem hgH)
end PrimitivityCriteria

/-! ### 2. Block Classification of `finRotate n` & Janusz's Theorem -/

section FinRotateBlocksAndJanusz

private lemma finRotate_pow_apply_add {n : ℕ} (x y : Fin n) :
    (finRotate n ^ y.val) x = x + y := by ext; rw [Fin.coe_finRotate_pow, Fin.val_add]

private lemma finRotate_val_cast_zmod {n d : ℕ} (hdn : d ∣ n) (x : Fin n) :
    ((finRotate n x).val : ZMod d) = (x.val : ZMod d) + 1 := by
  rw [Fin.coe_finRotate_eq_ite]; split_ifs with hlast
  · have hx1 : ((x.val + 1 : ℕ) : ZMod d) = 0 := by
      rw [hlast, (ZMod.natCast_eq_zero_iff n d).mpr hdn]
    push_cast at hx1; rw [Nat.cast_zero, hx1.symm]
  · push_cast; rfl

private lemma finRotate_pow_val_cast_zmod {n d : ℕ} (hdn : d ∣ n) (k : ℕ) (x : Fin n) :
    (((finRotate n ^ k) x).val : ZMod d) = (x.val : ZMod d) + (k : ZMod d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, finRotate_val_cast_zmod hdn, ih]; push_cast; ring

private def addSubgroupOfBlockZero {n : ℕ} [NeZero n] {B : Set (Fin n)} (h0 : (0 : Fin n) ∈ B)
    (hB : MulAction.IsBlock (Subgroup.zpowers (finRotate n)) B) : AddSubgroup (Fin n) where
  carrier := B
  zero_mem' := h0
  add_mem' := by
    intro x y hx hy
    let g : Subgroup.zpowers (finRotate n) := ⟨finRotate n ^ y.val, Subgroup.npow_mem_zpowers _ _⟩
    have hg0 : g • (0 : Fin n) = y := by
      simp [g, Subgroup.smul_def, Perm.smul_def, finRotate_pow_apply_add]
    simpa [g, Subgroup.smul_def, Perm.smul_def, finRotate_pow_apply_add] using
      ((hB.smul_eq_of_mem h0 (hg0 ▸ hy)) ▸ Set.smul_mem_smul_set hx : g • x ∈ B)
  neg_mem' := by
    intro x hx
    let g : Subgroup.zpowers (finRotate n) :=
      ⟨(finRotate n ^ x.val)⁻¹, Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)⟩
    have hgx : g • x = 0 := by
      change (finRotate n ^ x.val)⁻¹ x = 0
      rw [Perm.inv_eq_iff_eq, finRotate_pow_apply_add, zero_add]
    have hg0 : g • (0 : Fin n) ∈ B := (hB.smul_eq_of_mem hx (hgx ▸ h0)) ▸ Set.smul_mem_smul_set h0
    have hg0_eq : g • (0 : Fin n) = -x := by
      change (finRotate n ^ x.val)⁻¹ 0 = -x
      rw [Perm.inv_eq_iff_eq, finRotate_pow_apply_add, neg_add_cancel]
    rwa [← hg0_eq]

/-- Every block `B` of `Subgroup.zpowers (finRotate n)` on a nonempty `Fin n` containing `0` has the
form `{x : Fin n | d ∣ x.val}` for some divisor `d ∣ n`. -/
theorem exists_dvd_of_isBlock_zpowers_finRotate_zero_mem {n : ℕ} [NeZero n] {B : Set (Fin n)}
    (h0 : (0 : Fin n) ∈ B) (hB : MulAction.IsBlock (Subgroup.zpowers (finRotate n)) B) :
    ∃ d : ℕ, d ∣ n ∧ B = {x : Fin n | d ∣ x.val} := by
  classical
  let A := addSubgroupOfBlockZero h0 hB
  let φ : ℕ → Fin n := fun k ↦ k • (1 : Fin n)
  have hφ_add : ∀ a b : ℕ, φ (a + b) = φ a + φ b := fun a b ↦ add_nsmul (1 : Fin n) a b
  have hφ_val : ∀ k : ℕ, (φ k).val = k % n := fun k ↦ by
    induction k with
    | zero => simp [φ]
    | succ k ih =>
      rw [hφ_add, Fin.val_add, ih, show (φ 1).val = 1 % n by simp [φ]]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  have hn_pos : 0 < n := NeZero.pos n
  have hφ_n : φ n ∈ A :=
    (Fin.ext (by rw [hφ_val, Nat.mod_self, Fin.val_zero]) : φ n = 0).symm ▸ h0
  have hex : ∃ k : ℕ, 0 < k ∧ φ k ∈ A := ⟨n, hn_pos, hφ_n⟩
  let d : ℕ := Nat.find hex
  obtain ⟨hd_pos, hd_mem⟩ := Nat.find_spec hex
  have hd_mul_mem : ∀ q : ℕ, φ (d * q) ∈ A := fun q ↦ by
    induction q with
    | zero => simp [φ]
    | succ q ih => rw [Nat.mul_succ, hφ_add]; exact A.add_mem ih hd_mem
  have hdvd_of_mem : ∀ m : ℕ, φ m ∈ A → d ∣ m := fun m hm ↦ by
    by_contra hndvd
    have hr_pos : 0 < m % d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
    have hm_eq : φ (d * (m / d)) + φ (m % d) = φ m := by rw [← hφ_add, Nat.div_add_mod]
    have hr_mem : φ (m % d) ∈ A := by
      have hsub := A.sub_mem hm (hd_mul_mem (m / d))
      rwa [← hm_eq, add_sub_cancel_left] at hsub
    exact Nat.find_min hex (Nat.mod_lt m hd_pos) ⟨hr_pos, hr_mem⟩
  refine ⟨d, hdvd_of_mem n hφ_n, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]
  have hx_cast : φ x.val = x := Fin.ext (by rw [hφ_val, Nat.mod_eq_of_lt x.isLt])
  refine ⟨fun hx ↦ hdvd_of_mem x.val (hx_cast.symm ▸ hx), fun ⟨q, hq⟩ ↦ ?_⟩
  have hmem : φ x.val ∈ A := hq ▸ hd_mul_mem q
  rwa [hx_cast] at hmem

/-- Every nontrivial proper block `B` of `Subgroup.zpowers (finRotate n)` containing `0` equals
`{x : Fin n | d ∣ x.val}` for some proper nontrivial divisor `d ∣ n` with `1 < d` and `d < n`. -/
theorem exists_dvd_lt_of_isBlock_zpowers_finRotate_zero_mem {n : ℕ} [NeZero n] {B : Set (Fin n)}
    (h0 : (0 : Fin n) ∈ B) (hB : MulAction.IsBlock (Subgroup.zpowers (finRotate n)) B)
    (hsub : ¬ B.Subsingleton) (huniv : B ≠ _root_.Set.univ) :
    ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧ B = {x : Fin n | d ∣ x.val} := by
  obtain ⟨d, hdn, rfl⟩ := exists_dvd_of_isBlock_zpowers_finRotate_zero_mem h0 hB
  have hn_pos : 0 < n := NeZero.pos n
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn_pos
  have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hdn
  have hd_ne_one : d ≠ 1 := fun h1 ↦ huniv (by subst h1; ext; simp)
  have hd_ne_n : d ≠ n := fun hn_eq ↦ hsub fun x hx y hy ↦ Fin.ext <| by
    subst hn_eq
    exact (Nat.eq_zero_of_dvd_of_lt hx x.isLt).trans (Nat.eq_zero_of_dvd_of_lt hy y.isLt).symm
  exact ⟨d, hdn, by omega, by omega, rfl⟩

/-- Every nontrivial proper block `B` of `Subgroup.zpowers (finRotate n)` is a modular residue class
`{x : Fin n | x.val % d = r}` for some divisor `d ∣ n` with `1 < d < n` and residue `r < d`. -/
theorem exists_mod_eq_of_isBlock_zpowers_finRotate {n : ℕ} {B : Set (Fin n)}
    (hB : MulAction.IsBlock (Subgroup.zpowers (finRotate n)) B)
    (hsub : ¬ B.Subsingleton) (huniv : B ≠ _root_.Set.univ) :
    ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧ ∃ r < d, B = {x : Fin n | x.val % d = r} := by
  obtain ⟨b, hb⟩ := (_root_.Set.not_subsingleton_iff.mp hsub).nonempty
  have : NeZero n := NeZero.of_pos b.pos
  let g : Subgroup.zpowers (finRotate n) := ⟨finRotate n ^ b.val, Subgroup.npow_mem_zpowers _ _⟩
  let B₀ : Set (Fin n) := g⁻¹ • B
  have h0 : (0 : Fin n) ∈ B₀ := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    simpa [g, Subgroup.smul_def, Perm.smul_def, finRotate_pow_apply_add] using hb
  have hnt₀ : ¬ MulAction.IsTrivialBlock B₀ := by
    rw [MulAction.IsTrivialBlock.smul_iff]; exact fun htriv ↦ htriv.elim hsub huniv
  obtain ⟨d, hdn, hd1, hdn_lt, hB₀_eq⟩ :=
    exists_dvd_lt_of_isBlock_zpowers_finRotate_zero_mem h0 (hB.translate g⁻¹)
      (fun hs ↦ hnt₀ (Or.inl hs)) (fun hu ↦ hnt₀ (Or.inr hu))
  have : NeZero d := ⟨by omega⟩
  refine ⟨d, hdn, hd1, hdn_lt, b.val % d, Nat.mod_lt _ (by omega), ?_⟩
  rw [show B = g • B₀ by simp [B₀], hB₀_eq]; ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun hmod ↦ ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩⟩
  · rintro ⟨y, hy_dvd, rfl⟩
    have hcast : (((g • y : Fin n).val : ℕ) : ZMod d) = (b.val : ZMod d) := by
      change (((finRotate n ^ b.val) y).val : ZMod d) = (b.val : ZMod d)
      rw [finRotate_pow_val_cast_zmod hdn, (ZMod.natCast_eq_zero_iff y.val d).mpr hy_dvd, zero_add]
    exact (ZMod.natCast_eq_natCast_iff' _ _ d).mp hcast
  · have hcast : (x.val : ZMod d) = (b.val : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff' _ _ d).mpr hmod
    let y : Fin n := g⁻¹ • x
    have hy_cast : (x.val : ZMod d) = (y.val : ZMod d) + (b.val : ZMod d) := by
      have hgy : g • y = x := smul_inv_smul g x
      rw [← hgy]; exact finRotate_pow_val_cast_zmod hdn b.val y
    exact (ZMod.natCast_eq_zero_iff y.val d).mp (by simpa [hcast] using hy_cast.symm)

/-- Janusz's theorem: if `σ : Equiv.Perm α` is a single cycle with full support `Finset.univ`,
`a ≠ b`, and `(σ ^ q) a = b` for `q : ℤ`, then `σ` and `Equiv.swap a b` generate `Equiv.Perm α`
if and only if `Int.gcd q (Fintype.card α) = 1`. -/
theorem closure_fullCycle_swap_eq_top_iff {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hσ_cyc : σ.IsCycle) (hσ_supp : σ.support = Finset.univ)
    {a b : α} (hab : a ≠ b) {q : ℤ} (hq : (σ ^ q) a = b) :
    Subgroup.closure ({σ, Equiv.swap a b} : Set (Equiv.Perm α)) = ⊤ ↔
      Int.gcd q (Fintype.card α) = 1 := by
  let n : ℕ := Fintype.card α
  have hn2 : 2 ≤ n := by have : Nontrivial α := ⟨⟨a, b, hab⟩⟩; exact Fintype.one_lt_card
  have hord : orderOf σ = n := by rw [hσ_cyc.orderOf, hσ_supp, Finset.card_univ]
  have hn_int_pos : (0 : ℤ) < (n : ℤ) := by omega
  let r : ℕ := (q % (n : ℤ)).toNat
  have hr_cast : (r : ℤ) = q % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg q hn_int_pos.ne')
  have hr_lt : r < n := by have := Int.emod_lt_of_pos q hn_int_pos; omega
  have hσr : (σ ^ r) a = b := by
    have hz : σ ^ (r : ℤ) = σ ^ q := by rw [hr_cast, ← hord, zpow_mod_orderOf]
    rw [← zpow_natCast, hz, hq]
  have hgcd_eq : Nat.gcd r n = Int.gcd q (n : ℤ) := by
    apply Nat.dvd_antisymm
    · have h1 : ((Nat.gcd r n : ℕ) : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left r n)
      have h2 : ((Nat.gcd r n : ℕ) : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right r n)
      refine Int.dvd_gcd ?_ h2
      rw [show q = (n : ℤ) * (q / (n : ℤ)) + (r : ℤ) by rw [hr_cast, Int.emod_def]; ring]
      exact dvd_add (dvd_mul_of_dvd_left h2 _) h1
    · refine Nat.dvd_gcd ?_ (Int.ofNat_dvd.mp (Int.gcd_dvd_right q (n : ℤ)))
      rw [← Int.ofNat_dvd, hr_cast, Int.emod_def]
      exact dvd_sub (Int.gcd_dvd_left q (n : ℤ))
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right q (n : ℤ)) _)
  refine ⟨fun htop ↦ ?_, fun hcop ↦ ?_⟩
  · by_contra hne1
    let d : ℕ := Nat.gcd r n
    have hd_ne1 : d ≠ 1 := by simpa [d, n, hgcd_eq] using hne1
    have hdn : d ∣ n := Nat.gcd_dvd_right r n
    have hdr : d ∣ r := Nat.gcd_dvd_left r n
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd1 : 1 < d := by omega
    have hr_ne0 : r ≠ 0 := fun hr0 ↦ hab (by simpa [hr0] using hσr)
    have hd_lt_n : d < n := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) hdr) hr_lt
    have hsurj : Function.Surjective (fun i : Fin n ↦ (σ ^ i.val) a) := fun y ↦ by
      obtain ⟨k, hk_lt, hk_eq⟩ := (hσ_cyc.sameCycle
        (mem_support.mp (hσ_supp.symm ▸ Finset.mem_univ a))
        (mem_support.mp (hσ_supp.symm ▸ Finset.mem_univ y))).exists_pow_eq'
      exact ⟨⟨k, hord ▸ hk_lt⟩, hk_eq⟩
    let e : Fin n ≃ α := Equiv.ofBijective _
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, Fintype.card_fin n⟩)
    have he_apply : ∀ i : Fin n, e i = (σ ^ i.val) a := fun _ ↦ rfl
    have hconj_σ : e.symm.permCongr σ = finRotate n := by
      apply Equiv.ext; intro i; apply e.injective
      rw [Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply, he_apply, he_apply,
        Fin.coe_finRotate_eq_ite]
      split_ifs with hlast
      · rw [pow_zero, one_apply, ← mul_apply, ← pow_succ', hlast, ← hord, pow_orderOf_eq_one,
          one_apply]
      · rw [pow_succ', mul_apply]
    let rFin : Fin n := ⟨r, hr_lt⟩
    let zFin : Fin n := ⟨0, by omega⟩
    have he0 : e zFin = a := by simp [he_apply, zFin]
    have her : e rFin = b := by simpa [he_apply, rFin] using hσr
    have hconj_swap : e.symm.permCongr (Equiv.swap a b) = Equiv.swap zFin rFin := by
      apply Equiv.ext; intro x; apply e.injective
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      by_cases hx0 : x = zFin
      · subst hx0; rw [he0, Equiv.swap_apply_left, Equiv.swap_apply_left, her]
      · by_cases hxr : x = rFin
        · subst hxr; rw [her, Equiv.swap_apply_right, Equiv.swap_apply_right, he0]
        · rw [Equiv.swap_apply_of_ne_of_ne (he0 ▸ e.injective.ne hx0) (her ▸ e.injective.ne hxr),
            Equiv.swap_apply_of_ne_of_ne hx0 hxr]
    let f : Fin n → ZMod d := fun x ↦ (x.val : ZMod d)
    have hf_gens : ∀ g ∈ ({finRotate n, Equiv.swap zFin rFin} : Set (Equiv.Perm (Fin n))),
        ∃ π : Equiv.Perm (ZMod d), ∀ x, f (g x) = π (f x) := fun g hg ↦ by
      rcases Set.mem_insert_iff.mp hg with rfl | hg_swap
      · exact ⟨Equiv.addRight 1, fun x ↦ finRotate_val_cast_zmod hdn x⟩
      · rw [Set.mem_singleton_iff.mp hg_swap]; refine ⟨1, fun x ↦ ?_⟩
        have hfr : f rFin = f zFin := by
          simp only [f, rFin, zFin, Nat.cast_zero]; exact (ZMod.natCast_eq_zero_iff r d).mpr hdr
        by_cases hx0 : x = zFin
        · subst hx0; simp [hfr]
        · by_cases hxr : x = rFin
          · subst hxr; simp [hfr]
          · simp [Equiv.swap_apply_of_ne_of_ne hx0 hxr]
    have : Fact (1 < d) := ⟨hd1⟩
    have hlt_fin :
        Subgroup.closure ({finRotate n, Equiv.swap zFin rFin} : Set (Equiv.Perm (Fin n))) < ⊤ :=
      (closure_lt_top_of_fiber_perm hf_gens
        (x₁ := zFin) (x₂ := ⟨d, hd_lt_n⟩) (y := ⟨1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [zFin] at this; omega)
        (by simp [f, zFin]) (by simp [f, zFin])).2
    have hmap_top :
        (Subgroup.closure ({σ, Equiv.swap a b} : Set (Equiv.Perm α))).map
          e.symm.permCongrHom.toMonoidHom = ⊤ :=
      htop ▸ Subgroup.map_top_of_surjective _ e.symm.permCongrHom.surjective
    have hmap_eq :
        (Subgroup.closure ({σ, Equiv.swap a b} : Set (Equiv.Perm α))).map
          e.symm.permCongrHom.toMonoidHom =
          Subgroup.closure ({finRotate n, Equiv.swap zFin rFin} : Set (Equiv.Perm (Fin n))) := by
      rw [MonoidHom.map_closure]; congr 1; ext g
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        MulEquiv.coe_toMonoidHom, permCongrHom_coe]
      exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩; exacts [Or.inl hconj_σ, Or.inr hconj_swap],
        by rintro (rfl | rfl); exacts [⟨σ, Or.inl rfl, hconj_σ⟩, ⟨_, Or.inr rfl, hconj_swap⟩]⟩
    exact hlt_fin.ne (hmap_eq.symm.trans hmap_top)
  · rw [← hσr]
    exact closure_cycle_coprime_swap (Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans hcop))
      hσ_cyc hσ_supp a

/-- Specialization of Janusz's theorem to `finRotate n`: for `a < b` in `Fin n`, `finRotate n` and
`Equiv.swap a b` generate `Equiv.Perm (Fin n)` if and only if `Nat.gcd (b.val - a.val) n = 1`. -/
theorem closure_finRotate_swap_eq_top_iff {n : ℕ} {a b : Fin n} (hab : a < b) :
    Subgroup.closure ({finRotate n, Equiv.swap a b} : Set (Equiv.Perm (Fin n))) = ⊤ ↔
      Nat.gcd (b.val - a.val) n = 1 := by
  have hn2 : 2 ≤ n := by omega
  have hpow : (finRotate n ^ ((b.val - a.val : ℕ) : ℤ)) a = b := by
    rw [zpow_natCast]; ext
    rw [Fin.coe_finRotate_pow, Nat.add_sub_of_le hab.le, Nat.mod_eq_of_lt b.isLt]
  rw [closure_fullCycle_swap_eq_top_iff (isCycle_finRotate_of_le hn2)
    (support_finRotate_of_le hn2) hab.ne hpow, Fintype.card_fin, Int.gcd_natCast_natCast]

end FinRotateBlocksAndJanusz

/-! ### 3. Iradmusa–Taleb Theorem (Full Cycle + 3-Cycle Generation) -/

section IradmusaTaleb

/-- For pairwise distinct elements `a, b, c : α` on a finite type, `[a, b, c].formPerm` is a
three-cycle. -/
theorem isThreeCycle_formPerm_three {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].formPerm.IsThreeCycle := by
  have hnodup : ([a, b, c] : List α).Nodup := by simp [hab, hac, hbc]
  have hsupp : [a, b, c].formPerm.support = {a, b, c} := by
    rw [List.support_formPerm_of_nodup _ hnodup (by simp)]; ext; simp
  rw [← card_support_eq_three_iff, hsupp, Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- Reversing the orientation of a three-element `formPerm` on pairwise distinct elements gives its
inverse: `[a, c, b].formPerm = ([a, b, c].formPerm)⁻¹`. -/
theorem formPerm_three_swap_eq_inv {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, c, b].formPerm = ([a, b, c].formPerm)⁻¹ := by
  have hnodup : ([c, b, a] : List α).Nodup := by simp [hab.symm, hac.symm, hbc.symm]
  rw [← List.formPerm_reverse, show ([a, b, c] : List α).reverse = [c, b, a] from rfl,
    ← List.formPerm_rotate [c, b, a] hnodup 2]
  rfl

/-- Pairing any permutation `g` with `[a, c, b].formPerm` generates the same subgroup as pairing `g`
with `[a, b, c].formPerm` when `a, b, c` are pairwise distinct. -/
theorem closure_pair_formPerm_three_swap {α : Type*} [DecidableEq α] (g : Equiv.Perm α)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Subgroup.closure ({g, [a, c, b].formPerm} : Set (Equiv.Perm α)) =
      Subgroup.closure ({g, [a, b, c].formPerm} : Set (Equiv.Perm α)) := by
  rw [formPerm_three_swap_eq_inv hab hac hbc]
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro x hx <;>
    rcases Set.mem_insert_iff.mp hx with rfl | hx_mem
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hx_mem]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hx_mem, ← inv_inv [a, b, c].formPerm]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))

/-- On `Fin n` with `a < c < b`, `finRotate n` generates the same subgroup with `[a, c, b].formPerm`
as with `[a, b, c].formPerm`. -/
theorem closure_finRotate_formPerm_three_comm {n : ℕ} {a c b : Fin n}
    (hac : a < c) (hcb : c < b) :
    Subgroup.closure ({finRotate n, [a, c, b].formPerm} : Set (Equiv.Perm (Fin n))) =
      Subgroup.closure ({finRotate n, [a, b, c].formPerm} : Set (Equiv.Perm (Fin n))) :=
  closure_pair_formPerm_three_swap (finRotate n) (hac.trans hcb).ne hac.ne hcb.ne.symm

private lemma formPerm_three_apply_first {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c].formPerm a = b :=
  List.formPerm_apply_head a b [c] (by simp [hab, hac, hbc])

private lemma formPerm_three_apply_second {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c].formPerm b = c := by
  simpa using List.formPerm_apply_lt_getElem [a, b, c] (by simp [hab, hac, hbc]) 1
    (Nat.lt_succ_self 2)

private lemma formPerm_three_apply_third {α : Type*} [DecidableEq α] {a b c : α} :
    [a, b, c].formPerm c = a := by simp

/-- Primitivity part of the Iradmusa–Taleb theorem: for `a < c < b` in `Fin n`, the subgroup
generated by `finRotate n` and `[a, b, c].formPerm` acts preprimitively on `Fin n` if and only if
`Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1`. -/
theorem isPreprimitive_closure_finRotate_formPerm_three_iff {n : ℕ} {a c b : Fin n}
    (hac : a < c) (hcb : c < b) :
    MulAction.IsPreprimitive
        ↥(Subgroup.closure ({finRotate n, [a, b, c].formPerm} : Set (Equiv.Perm (Fin n))))
        (Fin n) ↔
      Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1 := by
  have hab_lt : a < b := hac.trans hcb
  have hab : a ≠ b := hab_lt.ne
  have hac_ne : a ≠ c := hac.ne
  have hbc : b ≠ c := hcb.ne.symm
  have hn3 : 3 ≤ n := by omega
  let τ : Equiv.Perm (Fin n) := [a, b, c].formPerm
  let G : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {finRotate n, τ}
  have hrot_mem : finRotate n ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have hτ_mem : τ ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hτa : τ a = b := formPerm_three_apply_first hab hac_ne hbc
  have hτb : τ b = c := formPerm_three_apply_second hab hac_ne hbc
  have hτc : τ c = a := formPerm_three_apply_third
  refine ⟨fun hprim ↦ ?_, fun hcop ↦ ?_⟩
  · by_contra hne1
    let d : ℕ := Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n)
    have hdb : d ∣ b.val - a.val := Nat.gcd_dvd_left _ _
    have hdc_n : d ∣ Nat.gcd (c.val - a.val) n := Nat.gcd_dvd_right _ _
    have hdc : d ∣ c.val - a.val := dvd_trans hdc_n (Nat.gcd_dvd_left _ _)
    have hdn : d ∣ n := dvd_trans hdc_n (Nat.gcd_dvd_right _ _)
    have hd1 : 1 < d := by have := Nat.pos_of_dvd_of_pos hdn (by omega); omega
    have hd_lt_n : d < n := by have := Nat.le_of_dvd (by omega) hdc; omega
    let f : Fin n → ZMod d := fun x ↦ (x.val : ZMod d)
    have hfb : f b = f a := by
      simp only [f]; rw [(Nat.add_sub_of_le hab_lt.le).symm, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ d).mpr hdb, add_zero]
    have hfc : f c = f a := by
      simp only [f]; rw [(Nat.add_sub_of_le hac.le).symm, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ d).mpr hdc, add_zero]
    have hf_gens : ∀ g ∈ ({finRotate n, τ} : Set (Equiv.Perm (Fin n))),
        ∃ π : Equiv.Perm (ZMod d), ∀ x, f (g x) = π (f x) := fun g hg ↦ by
      rcases Set.mem_insert_iff.mp hg with rfl | hgτ
      · exact ⟨Equiv.addRight 1, fun x ↦ finRotate_val_cast_zmod hdn x⟩
      · rw [Set.mem_singleton_iff.mp hgτ]; refine ⟨1, fun x ↦ ?_⟩
        by_cases hxa : x = a
        · rw [hxa, hτa, hfb]; rfl
        · by_cases hxb : x = b
          · rw [hxb, hτb, hfc, hfb]; rfl
          · by_cases hxc : x = c
            · rw [hxc, hτc, hfc]; rfl
            · rw [show τ x = x from List.formPerm_apply_of_notMem (by simp [hxa, hxb, hxc])]; rfl
    have : Fact (1 < d) := ⟨hd1⟩
    exact not_isPreprimitive_of_fiber_perm hf_gens
      (x₁ := ⟨0, by omega⟩) (x₂ := ⟨d, hd_lt_n⟩) (y := ⟨1, by omega⟩)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (by simp [f]) (by simp [f]) hprim
  · have : MulAction.IsPretransitive G (Fin n) := TauCeti.isPretransitive_of_finRotate_mem hrot_mem
    refine { isTrivialBlock_of_isBlock := fun {B} hB ↦ ?_ }
    by_contra hnt
    have hzpow_le : Subgroup.zpowers (finRotate n) ≤ G := Subgroup.zpowers_le.mpr hrot_mem
    have hB_zpow : MulAction.IsBlock (Subgroup.zpowers (finRotate n)) B :=
      fun g₁ g₂ hne ↦ hB (g₁ := ⟨g₁.1, hzpow_le g₁.2⟩) (g₂ := ⟨g₂.1, hzpow_le g₂.2⟩) hne
    obtain ⟨m, hmn, hm1, hmn_lt, r₀, hr₀_lt, hB_eq⟩ :=
      exists_mod_eq_of_isBlock_zpowers_finRotate hB_zpow
        (fun hs ↦ hnt (Or.inl hs)) (fun hu ↦ hnt (Or.inr hu))
    have : NeZero m := ⟨by omega⟩
    let Bcoset : ZMod m → Set (Fin n) := fun u ↦ {x : Fin n | (x.val : ZMod m) = u}
    have hB_coset : B = Bcoset (r₀ : ZMod m) := by
      rw [hB_eq]; ext x
      simp only [Set.mem_ofPred_eq, Bcoset, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr₀_lt]
    have hBcoset_block : ∀ u : ZMod m, MulAction.IsBlock G (Bcoset u) := fun u ↦ by
      let k : ℕ := (u - (r₀ : ZMod m)).val
      let gk : G := ⟨finRotate n ^ k, G.pow_mem hrot_mem k⟩
      have hgk_eq : gk • Bcoset (r₀ : ZMod m) = Bcoset u := by
        ext x; simp only [Bcoset, Set.mem_ofPred_eq]
        refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ?_⟩
        · rw [← hzx]; change (((finRotate n ^ k) z).val : ZMod m) = u
          rw [finRotate_pow_val_cast_zmod hmn, hz, ZMod.natCast_zmod_val, add_sub_cancel]
        · refine ⟨(finRotate n ^ k)⁻¹ x, ?_, by simp [gk, Subgroup.smul_def, Perm.smul_def]⟩
          simp only [Set.mem_ofPred_eq]
          have hkx : (x.val : ZMod m) =
              (((finRotate n ^ k)⁻¹ x).val : ZMod m) + (k : ZMod m) := by
            simpa using finRotate_pow_val_cast_zmod hmn k ((finRotate n ^ k)⁻¹ x)
          rw [hx, ZMod.natCast_zmod_val] at hkx
          exact add_right_cancel (hkx.symm.trans (add_sub_cancel _ _).symm)
      exact hgk_eq ▸ hB_coset ▸ hB.translate gk
    have h2m_le : 2 * m ≤ n := by
      obtain ⟨q, rfl⟩ := hmn
      rcases q with _ | _ | q
      · simp at hmn_lt
      · simp at hmn_lt
      · exact (Nat.mul_comm 2 m).trans_le (Nat.mul_le_mul_left m (Nat.le_add_left 2 q))
    have hτ3 : τ.IsThreeCycle := isThreeCycle_formPerm_three hab hac_ne hbc
    let τG : G := ⟨τ, hτ_mem⟩
    have hτ_fix : ∀ u : ZMod m, τG • Bcoset u = Bcoset u := fun u ↦
      ((hBcoset_block u).smul_eq_or_disjoint τG).resolve_right fun hdisj ↦ by
        have hr_lt : u.val < m := ZMod.val_lt u
        let x₀ : Fin n := ⟨u.val, by omega⟩
        let x₁ : Fin n := ⟨m + u.val, by omega⟩
        have hx₀ : x₀ ∈ Bcoset u := by simp [Bcoset, x₀]
        have hx₁ : x₁ ∈ Bcoset u := by simp [Bcoset, x₁, Nat.cast_add]
        have hx₀₁_ne : x₀ ≠ x₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [x₀, x₁] at this; omega
        have hτx₀ : τ x₀ ∈ τG • Bcoset u := ⟨x₀, hx₀, rfl⟩
        have hτx₁ : τ x₁ ∈ τG • Bcoset u := ⟨x₁, hx₁, rfl⟩
        have hne_c : ∀ y ∈ Bcoset u, ∀ z ∈ τG • Bcoset u, y ≠ z :=
          fun y hy z hz hyz ↦ Set.disjoint_left.mp hdisj (hyz ▸ hz) hy
        have hs₀ : x₀ ∈ τ.support := mem_support.mpr (hne_c x₀ hx₀ (τ x₀) hτx₀).symm
        have hs₁ : x₁ ∈ τ.support := mem_support.mpr (hne_c x₁ hx₁ (τ x₁) hτx₁).symm
        have hS₄_sub : ({x₀, x₁, τ x₀, τ x₁} : Finset (Fin n)) ⊆ τ.support := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hs₀
          · exact hs₁
          · exact mem_support.mpr fun hf ↦ mem_support.mp hs₀ (τ.injective hf)
          · exact mem_support.mpr fun hf ↦ mem_support.mp hs₁ (τ.injective hf)
        have hcard4 : ({x₀, x₁, τ x₀, τ x₁} : Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hx₀₁_ne, hne_c x₀ hx₀ (τ x₀) hτx₀,
              hne_c x₀ hx₀ (τ x₁) hτx₁]),
            Finset.card_insert_of_notMem (by simp [hne_c x₁ hx₁ (τ x₀) hτx₀,
              hne_c x₁ hx₁ (τ x₁) hτx₁]),
            Finset.card_pair (τ.injective.ne hx₀₁_ne)]
        have hle3 := (Finset.card_le_card hS₄_sub).trans_eq hτ3.card_support
        omega
    let ua : ZMod m := (a.val : ZMod m)
    have hb_mem : b ∈ Bcoset ua := (hτ_fix ua) ▸ ⟨a, rfl, hτa⟩
    have hc_mem : c ∈ Bcoset ua := (hτ_fix ua) ▸ ⟨b, hb_mem, hτb⟩
    have hba_dvd : m ∣ b.val - a.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hab_lt.le,
        show (b.val : ZMod m) = ua from hb_mem, sub_self]
    have hca_dvd : m ∣ c.val - a.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hac.le,
        show (c.val : ZMod m) = ua from hc_mem, sub_self]
    have hm_dvd_gcd : m ∣ 1 :=
      hcop ▸ Nat.dvd_gcd hba_dvd (Nat.dvd_gcd hca_dvd hmn)
    exact absurd (Nat.le_of_dvd Nat.one_pos hm_dvd_gcd) (by omega)

/-- Even-degree case of the Iradmusa–Taleb theorem: when `Even n` and `a < c < b` in `Fin n`,
`finRotate n` and `[a, b, c].formPerm` generate `Equiv.Perm (Fin n)` if and only if
`Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1`. -/
theorem closure_finRotate_formPerm_three_eq_top_iff_of_even {n : ℕ} (hn : Even n)
    {a c b : Fin n} (hac : a < c) (hcb : c < b) :
    Subgroup.closure ({finRotate n, [a, b, c].formPerm} : Set (Equiv.Perm (Fin n))) = ⊤ ↔
      Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1 := by
  rw [← isPreprimitive_closure_finRotate_formPerm_three_iff hac hcb]
  refine ⟨fun htop ↦ htop ▸ isPreprimitive_top (Fin n), fun hprim ↦ ?_⟩
  have hτ3 : [a, b, c].formPerm.IsThreeCycle :=
    isThreeCycle_formPerm_three (hac.trans hcb).ne hac.ne hcb.ne.symm
  have halt : alternatingGroup (Fin n) ≤
      Subgroup.closure ({finRotate n, [a, b, c].formPerm} : Set (Equiv.Perm (Fin n))) :=
    alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hτ3
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, rfl⟩ := hn
  have hsign : Equiv.Perm.sign (finRotate (k + k)) = -1 := by
    rw [sign_finRotate]
    exact Odd.neg_one_pow ⟨k - 1, by omega⟩
  exact eq_top_of_alternatingGroup_le_of_sign_eq_neg_one halt
    ⟨finRotate (k + k), Subgroup.subset_closure (Set.mem_insert _ _), hsign⟩

/-- Odd-degree case of the Iradmusa–Taleb theorem: when `Odd n` and `a < c < b` in `Fin n`,
`finRotate n` and `[a, b, c].formPerm` generate `alternatingGroup (Fin n)` if and only if
`Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1`. -/
theorem closure_finRotate_formPerm_three_eq_alternatingGroup_iff_of_odd {n : ℕ} (hn : Odd n)
    {a c b : Fin n} (hac : a < c) (hcb : c < b) :
    Subgroup.closure ({finRotate n, [a, b, c].formPerm} : Set (Equiv.Perm (Fin n))) =
        alternatingGroup (Fin n) ↔
      Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1 := by
  have hn3 : 3 ≤ n := by omega
  have hτ3 : [a, b, c].formPerm.IsThreeCycle :=
    isThreeCycle_formPerm_three (hac.trans hcb).ne hac.ne hcb.ne.symm
  rw [← isPreprimitive_closure_finRotate_formPerm_three_iff hac hcb]
  refine ⟨fun heq ↦ ?_, fun hprim ↦ le_antisymm ?_ ?_⟩
  · rw [heq]
    exact alternatingGroup.isPreprimitive_of_three_le_card (Fin n) (by simp [hn3])
  · rw [Subgroup.closure_le]; intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hgτ
    · obtain ⟨k, rfl⟩ := hn; exact finRotate_bit1_mem_alternatingGroup
    · exact Set.mem_singleton_iff.mp hgτ ▸ hτ3.mem_alternatingGroup
  · exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hτ3
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))

end IradmusaTaleb

/-! ### 4. Generation by Linearly Adjacent Transpositions -/

section AdjacentSwaps

/-- Any subgroup `H` of `Equiv.Perm (Fin n)` containing every linearly adjacent transposition
`Equiv.swap ⟨i, _⟩ ⟨i + 1, _⟩` (`i + 1 < n`) equals `⊤`. -/
theorem eq_top_of_adjacent_swaps_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < n),
      Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩ ∈ H) : H = ⊤ := by
  have hlt : ∀ (d : ℕ) (i j : Fin n), i < j → j.val - i.val = d → Equiv.swap i j ∈ H := by
    intro d; induction d with
    | zero => intro i j hij hd; omega
    | succ d ih =>
      intro i j hij hd; rcases d with _ | d
      · have hi' : i.val + 1 < n := by omega
        have hmem := hadj i.val hi'
        rwa [show (⟨i.val, Nat.lt_of_succ_lt hi'⟩ : Fin n) = i from rfl,
          show (⟨i.val + 1, hi'⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at hmem
      · let k : Fin n := ⟨j.val - 1, by omega⟩
        have hik_lt : i < k := Fin.lt_def.mpr (by dsimp [k]; omega)
        have hik_mem : Equiv.swap i k ∈ H := ih i k hik_lt (by dsimp [k]; omega)
        have hk' : k.val + 1 < n := by dsimp [k]; omega
        have hkj_mem : Equiv.swap k j ∈ H := by
          have hmem := hadj k.val hk'
          rwa [show (⟨k.val, Nat.lt_of_succ_lt hk'⟩ : Fin n) = k from rfl,
            show (⟨k.val + 1, hk'⟩ : Fin n) = j from Fin.ext (by dsimp [k]; omega)] at hmem
        have hconj : Equiv.swap k j * Equiv.swap i k * (Equiv.swap k j)⁻¹ = Equiv.swap i j := by
          rw [mul_swap_eq_swap_mul, mul_inv_cancel_right,
            Equiv.swap_apply_of_ne_of_ne hik_lt.ne hij.ne, Equiv.swap_apply_left]
        exact hconj ▸ H.mul_mem (H.mul_mem hkj_mem hik_mem) (H.inv_mem hkj_mem)
  rw [eq_top_iff, ← closure_isSwap, H.closure_le]
  rintro σ ⟨x, y, _, rfl⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt (y.val - x.val) x y hxy rfl
  · rw [Equiv.swap_self]; exact H.one_mem
  · rw [Equiv.swap_comm]; exact hlt (x.val - y.val) y x hyx rfl

/-- The set of linearly adjacent transpositions `(i, i + 1)` (`i + 1 < n`) generates
`Equiv.Perm (Fin n)`. -/
theorem closure_adjacent_swaps_eq_top (n : ℕ) :
    Subgroup.closure {σ : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
      σ = Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ⟨i + 1, hi⟩} = ⊤ :=
  eq_top_of_adjacent_swaps_mem fun i hi ↦ Subgroup.subset_closure ⟨i, hi, rfl⟩

end AdjacentSwaps

/-! ### 5. Concrete Benchmark Witnesses on `Fin 4`, `Fin 5`, and `Fin 6` -/

section BenchmarkWitnesses

/-- Negative Janusz witness on `Fin 4`: `finRotate 4` and the antipodal transposition
`Equiv.swap 0 2` (`gcd(2, 4) = 2 ≠ 1`) generate a proper subgroup of `Equiv.Perm (Fin 4)`. -/
theorem closure_finRotate_four_swap_zero_two_lt_top :
    Subgroup.closure ({finRotate 4, Equiv.swap (0 : Fin 4) 2} : Set (Equiv.Perm (Fin 4))) < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, closure_finRotate_swap_eq_top_iff (a := 0) (b := 2) (by decide)]
  decide

/-- Positive even-degree Iradmusa–Taleb witness on `Fin 4`: `finRotate 4` and `[0, 3, 1].formPerm`
(`a = 0 < c = 1 < b = 3`, `gcd(3, gcd(1, 4)) = 1`) generate `Equiv.Perm (Fin 4)`. -/
theorem closure_finRotate_four_formPerm_zero_three_one_eq_top :
    Subgroup.closure ({finRotate 4, [(0 : Fin 4), 3, 1].formPerm} : Set (Equiv.Perm (Fin 4))) =
      ⊤ := by
  rw [closure_finRotate_formPerm_three_eq_top_iff_of_even (by decide) (a := 0) (c := 1) (b := 3)
    (by decide) (by decide)]; decide

/-- Positive Janusz witness on `Fin 5`: `finRotate 5` and the non-adjacent transposition
`Equiv.swap 0 2` (`gcd(2, 5) = 1`) generate `Equiv.Perm (Fin 5)`. -/
theorem closure_finRotate_five_swap_zero_two_eq_top :
    Subgroup.closure ({finRotate 5, Equiv.swap (0 : Fin 5) 2} : Set (Equiv.Perm (Fin 5))) = ⊤ := by
  rw [closure_finRotate_swap_eq_top_iff (a := 0) (b := 2) (by decide)]; decide

/-- Positive odd-degree Iradmusa–Taleb witness on `Fin 5`: `finRotate 5` and `[0, 4, 2].formPerm`
(`a = 0 < c = 2 < b = 4`, `gcd(4, gcd(2, 5)) = 1`) generate `alternatingGroup (Fin 5)`. -/
theorem closure_finRotate_five_formPerm_zero_four_two_eq_alternatingGroup :
    Subgroup.closure ({finRotate 5, [(0 : Fin 5), 4, 2].formPerm} : Set (Equiv.Perm (Fin 5))) =
      alternatingGroup (Fin 5) := by
  rw [closure_finRotate_formPerm_three_eq_alternatingGroup_iff_of_odd (by decide)
    (a := 0) (c := 2) (b := 4) (by decide) (by decide)]; decide

/-- Negative Iradmusa–Taleb primitivity witness on `Fin 6`: `finRotate 6` and `[0, 4, 2].formPerm`
(`a = 0 < c = 2 < b = 4`, `gcd(4, gcd(2, 6)) = 2 ≠ 1`) preserve the parity block system and hence
fail to act preprimitively on `Fin 6`. -/
theorem not_isPreprimitive_closure_finRotate_six_formPerm_zero_four_two :
    ¬ MulAction.IsPreprimitive
      ↥(Subgroup.closure ({finRotate 6, [(0 : Fin 6), 4, 2].formPerm} : Set (Equiv.Perm (Fin 6))))
      (Fin 6) := by
  rw [isPreprimitive_closure_finRotate_formPerm_three_iff (a := 0) (c := 2) (b := 4)
    (by decide) (by decide)]; decide

/-- Negative Iradmusa–Taleb generation witness on `Fin 6`: `finRotate 6` and `[0, 4, 2].formPerm`
generate a proper subgroup of `Equiv.Perm (Fin 6)`. -/
theorem closure_finRotate_six_formPerm_zero_four_two_lt_top :
    Subgroup.closure ({finRotate 6, [(0 : Fin 6), 4, 2].formPerm} : Set (Equiv.Perm (Fin 6))) <
      ⊤ :=
  lt_top_of_not_isPreprimitive not_isPreprimitive_closure_finRotate_six_formPerm_zero_four_two

/-- Negative Janusz witness on `Fin 6` at step `3`: `finRotate 6` and `Equiv.swap 0 3`
(`gcd(3, 6) = 3 ≠ 1`) generate a proper subgroup of `Equiv.Perm (Fin 6)`. -/
theorem closure_finRotate_six_swap_zero_three_lt_top :
    Subgroup.closure ({finRotate 6, Equiv.swap (0 : Fin 6) 3} : Set (Equiv.Perm (Fin 6))) < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, closure_finRotate_swap_eq_top_iff (a := 0) (b := 3) (by decide)]
  decide

/-- Negative Janusz witness on `Fin 6` at step `4`: `finRotate 6` and `Equiv.swap 0 4`
(`gcd(4, 6) = 2 ≠ 1`) generate a proper subgroup of `Equiv.Perm (Fin 6)`. -/
theorem closure_finRotate_six_swap_zero_four_lt_top :
    Subgroup.closure ({finRotate 6, Equiv.swap (0 : Fin 6) 4} : Set (Equiv.Perm (Fin 6))) < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, closure_finRotate_swap_eq_top_iff (a := 0) (b := 4) (by decide)]
  decide

/-- Positive joint-coprimality Iradmusa–Taleb witness on `Fin 6`: although neither step `3` nor
step `4` is individually coprime to `6`, `finRotate 6` and `[0, 4, 3].formPerm` (`a = 0 < c = 3 <
b = 4`, `gcd(4, gcd(3, 6)) = gcd(4, 3) = 1`) generate all of `Equiv.Perm (Fin 6)`. -/
theorem closure_finRotate_six_formPerm_zero_four_three_eq_top :
    Subgroup.closure ({finRotate 6, [(0 : Fin 6), 4, 3].formPerm} : Set (Equiv.Perm (Fin 6))) =
      ⊤ := by
  rw [closure_finRotate_formPerm_three_eq_top_iff_of_even (by decide) (a := 0) (c := 3) (b := 4)
    (by decide) (by decide)]; decide

end BenchmarkWitnesses
end Equiv.Perm
