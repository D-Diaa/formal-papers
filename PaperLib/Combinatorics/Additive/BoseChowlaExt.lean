module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Bertrand

/-!
# Signed-Difference Characterizations and the Bose–Chowla Sidon Construction

This module develops signed-difference and modular-difference characterizations of additive Sidon
sets ($B_2$-sets), the finite-field algebraic Bose–Chowla Sidon construction, explicit computable
and unconditional dense Sidon subsets of `{1, ..., k}` via prime powers and Bertrand's postulate,
and concrete finite-field witnesses.

## Main declarations

* `Set.isAddSidon_iff_sub_inj_on_ne`, `Set.isAddSidon_nat_iff_int_sub`,
  `Set.isAddSidon_nat_iff_strict_sub`: signed-difference and strictly-ordered-difference
  characterizations of additive Sidon sets in commutative groups and in `ℕ`.
* `Finset.card_filter_int_sub_le_one_of_isAddSidon`,
  `Finset.card_filter_zmod_sub_le_two_of_isAddSidon_Icc`: upper bounds of `1` on nonzero
  `ℤ`-difference fibers and `2` on nonzero `ZMod k`-difference fibers for Sidon subsets of
  `Finset.Icc 1 k`.
* `IsPrimitiveRoot.of_forall_pow_ne_one`: elementary primitive-element criterion in a finite field
  of cardinality `n + 1`.
* `Finset.boseChowlaExponents`, `Finset.boseChowlaExponents_def`,
  `Finset.mem_boseChowlaExponents_iff`, `Finset.boseChowlaExponents_subset_Icc_pred`,
  `Finset.boseChowlaExponents_subset_Icc`, `Finset.card_boseChowlaExponents`,
  `Finset.boseChowlaExponents_mod_add_inj`, `Finset.isAddSidon_boseChowlaExponents`:
  the Bose–Chowla construction `{t ∈ Icc 1 (|F|^2 - 1) | ∃ x : F, θ^t = β + algebraMap F E x}`,
  its cardinality `|F|`, and its modular and integer Sidon properties.
* `Finset.primeBoseChowlaSidon`, `Finset.explicitBoseChowlaSidon`,
  `Finset.isAddSidon_explicitBoseChowlaSidon`,
  `Finset.sqrt_le_two_mul_card_explicitBoseChowlaSidon`,
  `Finset.card_explicitBoseChowlaSidon_le_sqrt`, `Finset.explicitBoseChowlaSidon_nonempty`:
  computable explicit Bose–Chowla Sidon subsets of `Finset.Icc 1 (p ^ 2)` and `Finset.Icc 1 k` of
  size in `[√k / 2, √k]`.
* `Nat.exists_isAddSidon_Icc_sq_of_isPrimePow`, `Nat.exists_isAddSidon_Icc_sqrt`: unconditional
  existence of `q`-element Sidon subsets of `Finset.Icc 1 (q ^ 2)` for every prime power `q`,
  and `≥ √k / 2`-element Sidon subsets of `Finset.Icc 1 k` for all `k ≥ 1`.
* `Finset.boseChowlaExponents_zmod_three_eq`, `Finset.exists_boseChowla_witness_three`,
  `Finset.exists_card_filter_zmod_sub_eq_two_witness`: concrete `q = 3` Bose–Chowla witness in
  $\mathbb{F}_9 / \mathbb{F}_3$ and modular difference-multiplicity tightness witness.
-/

@[expose] public section

open Finset

namespace Set

section SignedDiff

/-- A subset of an additive commutative group is an additive Sidon set if and only if all
nonzero differences of its elements have unique representations. -/
theorem isAddSidon_iff_sub_inj_on_ne {G : Type*} [AddCommGroup G] {S : Set G} :
    IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → a - b = c - d → a = c ∧ b = d :=
  isAddSidon_iff_sub_eq_sub

/-- A subset `S` of `ℕ` is an additive Sidon set if and only if all nonzero signed integer
differences `(a : ℤ) - b` (`a, b ∈ S`, `a ≠ b`) uniquely determine `(a, b)`. -/
theorem isAddSidon_nat_iff_int_sub {S : Set ℕ} :
    IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → (a : ℤ) - b = (c : ℤ) - d → a = c ∧ b = d := by
  rw [isAddSidon_iff]
  refine ⟨fun hS a ha b hb c hc d hd hab hsub ↦ ?_, fun h a ha b hb c hc d hd hadd ↦ ?_⟩
  · have hadd : a + d = c + b := by omega
    rcases hS ha hd hc hb hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, by omega⟩
    · have hsub : (a : ℤ) - c = (d : ℤ) - b := by omega
      obtain ⟨rfl, rfl⟩ := h ha hc hd hb hac hsub
      exact Or.inr ⟨rfl, rfl⟩

/-- A subset `S` of `ℕ` is an additive Sidon set if and only if all positive strict differences
`b - a` (`a, b ∈ S`, `a < b`) uniquely determine `(a, b)`. -/
theorem isAddSidon_nat_iff_strict_sub {S : Set ℕ} :
    IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a < b → c < d → b - a = d - c → a = c ∧ b = d := by
  rw [isAddSidon_iff]
  refine ⟨fun hS a ha b hb c hc d hd hab hcd hsub ↦ ?_, fun h a ha b hb c hc d hd hadd ↦ ?_⟩
  · have hadd : b + c = d + a := by omega
    rcases hS hb hc hd ha hadd with ⟨rfl, rfl⟩ | ⟨hba, _⟩
    · exact ⟨rfl, rfl⟩
    · omega
  · rcases lt_trichotomy a c with hac | rfl | hca
    · have hdb : d < b := by omega
      have hsub : c - a = b - d := by omega
      obtain ⟨rfl, rfl⟩ := h ha hc hd hb hac hdb hsub
      exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · have hbd : b < d := by omega
      have hsub : a - c = d - b := by omega
      obtain ⟨rfl, rfl⟩ := h hc ha hb hd hca hbd hsub
      exact Or.inr ⟨rfl, rfl⟩

end SignedDiff

end Set

namespace Finset

section DiffFibers

/-- For any finite additive Sidon set `A : Finset ℕ` and any nonzero integer `δ ≠ 0`, at most one
ordered pair `(a, b) ∈ A ×ˢ A` satisfies `(a : ℤ) - b = δ`. -/
theorem card_filter_int_sub_le_one_of_isAddSidon {A : Finset ℕ}
    (hA : Set.IsAddSidon (A : Set ℕ)) {δ : ℤ} (hδ : δ ≠ 0) :
    #((A ×ˢ A).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = δ) ≤ 1 := by
  refine card_le_one.mpr ?_
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  simp only [mem_filter, mem_product] at hab hcd
  have hne : a ≠ b := by
    rintro rfl
    simp only [sub_self] at hab
    exact hδ hab.2.symm
  obtain ⟨rfl, rfl⟩ := (Set.isAddSidon_nat_iff_int_sub.mp hA) hab.1.1 hab.1.2 hcd.1.1 hcd.1.2
    hne (hab.2.trans hcd.2.symm)
  rfl

/-- For any `k ≥ 1`, any additive Sidon subset `S ⊆ Finset.Icc 1 k`, and any nonzero residue
`δ : ZMod k`, at most two ordered pairs `(a, b) ∈ S ×ˢ S` satisfy `(a : ZMod k) - (b : ZMod k) = δ`.
-/
theorem card_filter_zmod_sub_le_two_of_isAddSidon_Icc {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 k) (hS : Set.IsAddSidon (S : Set ℕ)) {δ : ZMod k}
    (hδ : δ ≠ 0) :
    #((S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ZMod k) - (p.2 : ZMod k) = δ) ≤ 2 := by
  have : NeZero k := ⟨by omega⟩
  let t : ℕ := δ.val
  have ht_pos : 0 < t := ZMod.val_pos.mpr hδ
  have ht_lt : t < k := ZMod.val_lt δ
  have ht_cast : (t : ZMod k) = δ := ZMod.natCast_zmod_val δ
  let F₁ : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = (t : ℤ)
  let F₂ : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = (t : ℤ) - k
  have hsub : ((S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ZMod k) - (p.2 : ZMod k) = δ) ⊆ F₁ ∪ F₂ := by
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product] at hab
    have ha := mem_Icc.mp (hS_sub hab.1.1)
    have hb := mem_Icc.mp (hS_sub hab.1.2)
    have hmod : (((a : ℤ) - b - t : ℤ) : ZMod k) = 0 := by
      push_cast
      rw [ht_cast, hab.2, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - b - t) k).mp hmod
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
    have hlow : -2 * (k : ℤ) < (k : ℤ) * m := by
      have : (1 - (k : ℤ) : ℤ) ≤ (a : ℤ) - b := by omega
      have : (t : ℤ) ≤ k - 1 := by omega
      linarith
    have hhigh : (k : ℤ) * m < (k : ℤ) := by
      have : (a : ℤ) - b ≤ k - 1 := by omega
      have : (1 : ℤ) ≤ t := by omega
      linarith
    have hm_low : -2 < m := by nlinarith
    have hm_high : m < 1 := by nlinarith
    have hm_cases : m = 0 ∨ m = -1 := by omega
    rw [mem_union]
    rcases hm_cases with rfl | rfl
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr hab.1, by linarith⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr hab.1, by linarith⟩)
  have hF₁ : #F₁ ≤ 1 := card_filter_int_sub_le_one_of_isAddSidon hS (by omega)
  have hF₂ : #F₂ ≤ 1 := card_filter_int_sub_le_one_of_isAddSidon hS (by omega)
  exact (card_le_card hsub).trans ((card_union_le F₁ F₂).trans (by omega))

end DiffFibers

end Finset

/-- Primitive-element criterion in a finite field `E` of cardinality `n + 1` (`1 ≤ n`):
if `θ ≠ 0` and `θ ^ t ≠ 1` for all `1 ≤ t ≤ n - 1`, then `θ` is a primitive `n`-th root of unity.
-/
theorem isPrimitiveRoot_of_forall_pow_ne_one {E : Type*} [Field E] [Fintype E] {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card E = n + 1) {θ : E} (hθ0 : θ ≠ 0)
    (hpow : ∀ t ∈ Finset.Icc 1 (n - 1), θ ^ t ≠ 1) :
    IsPrimitiveRoot θ n := by
  classical
  refine IsPrimitiveRoot.mk_of_lt θ hn ?_ fun t ht0 htn ↦ ?_
  · have hunit : (Units.mk0 θ hθ0) ^ Fintype.card Eˣ = 1 := pow_card_eq_one
    have hcard_u : Fintype.card Eˣ = n := by
      rw [Fintype.card_units, hcard, Nat.add_sub_cancel]
    rw [hcard_u, ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at hunit
    exact hunit
  · exact hpow t (Finset.mem_Icc.mpr ⟨ht0, Nat.le_pred_of_lt htn⟩)

namespace Finset

section BoseChowla

/-- The Bose–Chowla exponent set `{t ∈ [1, |F|^2 - 1] | ∃ x : F, θ^t = β + algebraMap F E x}`
associated to a finite commutative semiring `F`, an `F`-algebra `E`, and elements `β, θ : E`. -/
def boseChowlaExponents (F : Type*) [CommSemiring F] [Fintype F] {E : Type*} [Semiring E]
    [Algebra F E] [DecidableEq E] (β θ : E) : Finset ℕ :=
  (Finset.Icc 1 (Fintype.card F ^ 2 - 1)).filter fun t ↦
    ∃ x : F, θ ^ t = β + algebraMap F E x

/-- Definitional equality unfolding `Finset.boseChowlaExponents`. -/
theorem boseChowlaExponents_def (F : Type*) [CommSemiring F] [Fintype F] {E : Type*} [Semiring E]
    [Algebra F E] [DecidableEq E] (β θ : E) :
    boseChowlaExponents F β θ =
      (Finset.Icc 1 (Fintype.card F ^ 2 - 1)).filter fun t ↦
        ∃ x : F, θ ^ t = β + algebraMap F E x :=
  rfl

/-- Membership characterization for `Finset.boseChowlaExponents`. -/
@[simp, grind =]
theorem mem_boseChowlaExponents_iff {F : Type*} [CommSemiring F] [Fintype F] {E : Type*}
    [Semiring E] [Algebra F E] [DecidableEq E] {β θ : E} {t : ℕ} :
    t ∈ boseChowlaExponents F β θ ↔
      1 ≤ t ∧ t ≤ Fintype.card F ^ 2 - 1 ∧ ∃ x : F, θ ^ t = β + algebraMap F E x := by
  simp only [boseChowlaExponents_def, mem_filter, mem_Icc, and_assoc]

/-- The Bose–Chowla exponent set is contained in `Finset.Icc 1 (Fintype.card F ^ 2 - 1)`. -/
theorem boseChowlaExponents_subset_Icc_pred (F : Type*) [CommSemiring F] [Fintype F] {E : Type*}
    [Semiring E] [Algebra F E] [DecidableEq E] (β θ : E) :
    boseChowlaExponents F β θ ⊆ Finset.Icc 1 (Fintype.card F ^ 2 - 1) :=
  filter_subset _ _

/-- The Bose–Chowla exponent set is contained in `Finset.Icc 1 (Fintype.card F ^ 2)`. -/
theorem boseChowlaExponents_subset_Icc (F : Type*) [CommSemiring F] [Fintype F] {E : Type*}
    [Semiring E] [Algebra F E] [DecidableEq E] (β θ : E) :
    boseChowlaExponents F β θ ⊆ Finset.Icc 1 (Fintype.card F ^ 2) :=
  (boseChowlaExponents_subset_Icc_pred F β θ).trans (Icc_subset_Icc_right (Nat.sub_le _ _))

private lemma one_lt_card_sq {F : Type*} [Field F] [Fintype F] : 4 ≤ Fintype.card F ^ 2 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  nlinarith

private lemma pow_inj_on_Icc {E : Type*} [CommMonoid E] {θ : E} {m : ℕ}
    (hθ : IsPrimitiveRoot θ m) :
    Set.InjOn (fun t : ℕ ↦ θ ^ t) (Finset.Icc 1 m : Set ℕ) := by
  intro i hi j hj hij
  simp only [mem_coe, mem_Icc] at hi hj
  rcases eq_or_lt_of_le hi.2 with him_eq | him <;> rcases eq_or_lt_of_le hj.2 with hjm_eq | hjm
  · exact him_eq.trans hjm_eq.symm
  · subst him_eq
    have h1 : θ ^ j = 1 := hij.symm.trans hθ.pow_eq_one
    have hle : i ≤ j := Nat.le_of_dvd hj.1 (hθ.dvd_of_pow_eq_one j h1)
    omega
  · subst hjm_eq
    have h1 : θ ^ i = 1 := hij.trans hθ.pow_eq_one
    have hle : j ≤ i := Nat.le_of_dvd hi.1 (hθ.dvd_of_pow_eq_one i h1)
    omega
  · exact hθ.pow_inj him hjm hij

private lemma pow_ne_zero_of_isPrimitiveRoot {E : Type*} [Field E] {θ : E} {m : ℕ}
    (hm : 1 ≤ m) (hθ : IsPrimitiveRoot θ m) (t : ℕ) : θ ^ t ≠ 0 := by
  have hθ0 : θ ≠ 0 := by
    intro h0
    have h1 := hθ.pow_eq_one
    rw [h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  exact pow_ne_zero t hθ0

/-- When `E / F` is a quadratic extension (`Fintype.card E = Fintype.card F ^ 2`),
`β ∉ Set.range (algebraMap F E)`, and `θ` is a primitive `(Fintype.card F ^ 2 - 1)`-th root of
unity in `E`, the Bose–Chowla set `Finset.boseChowlaExponents F β θ` has cardinality
`Fintype.card F`. -/
theorem card_boseChowlaExponents {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Fintype E] [Algebra F E] [DecidableEq E] {β θ : E}
    (hcard : Fintype.card E = Fintype.card F ^ 2) (hβ : β ∉ Set.range (algebraMap F E))
    (hθ : IsPrimitiveRoot θ (Fintype.card F ^ 2 - 1)) :
    #(boseChowlaExponents F β θ) = Fintype.card F := by
  have hq4 : 4 ≤ Fintype.card F ^ 2 := one_lt_card_sq
  let T : Finset ℕ := Finset.Icc 1 (Fintype.card F ^ 2 - 1)
  have hT_inj : Set.InjOn (fun t : ℕ ↦ θ ^ t) (T : Set ℕ) := pow_inj_on_Icc hθ
  have hT_sub : T.image (fun t : ℕ ↦ θ ^ t) ⊆ (Finset.univ : Finset E).erase 0 := by
    intro z hz
    rcases mem_image.mp hz with ⟨t, _, rfl⟩
    exact mem_erase.mpr ⟨pow_ne_zero_of_isPrimitiveRoot (by omega) hθ t, mem_univ _⟩
  have hT_card : #(T.image (fun t : ℕ ↦ θ ^ t)) = #((Finset.univ : Finset E).erase 0) := by
    rw [card_image_of_injOn hT_inj, card_erase_of_mem (mem_univ (0 : E)), card_univ, hcard]
    simp [T]
  have hT_img : T.image (fun t : ℕ ↦ θ ^ t) = (Finset.univ : Finset E).erase 0 :=
    eq_of_subset_of_card_le hT_sub hT_card.ge
  let S_E : Finset E := (Finset.univ : Finset F).image fun x ↦ β + algebraMap F E x
  have hS_inj : Function.Injective fun x : F ↦ β + algebraMap F E x :=
    (add_right_injective β).comp (algebraMap F E).injective
  have h_img_eq : (boseChowlaExponents F β θ).image (fun t : ℕ ↦ θ ^ t) = S_E := by
    ext z
    simp only [mem_image, mem_boseChowlaExponents_iff, S_E, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨_, _, x, htx⟩, rfl⟩
      exact ⟨x, htx.symm⟩
    · rintro ⟨x, rfl⟩
      have hnz : β + algebraMap F E x ≠ 0 := by
        intro h0
        apply hβ
        refine ⟨-x, ?_⟩
        rw [map_neg]
        linear_combination -h0
      have hmem : β + algebraMap F E x ∈ (Finset.univ : Finset E).erase 0 :=
        mem_erase.mpr ⟨hnz, mem_univ _⟩
      rw [← hT_img, mem_image] at hmem
      rcases hmem with ⟨t, htT, htz⟩
      rcases mem_Icc.mp htT with ⟨ht1, ht2⟩
      exact ⟨t, ⟨ht1, ht2, x, htz⟩, htz⟩
  have h_inj_on : Set.InjOn (fun t : ℕ ↦ θ ^ t) (boseChowlaExponents F β θ : Set ℕ) :=
    hT_inj.mono (boseChowlaExponents_subset_Icc_pred F β θ)
  calc
    #(boseChowlaExponents F β θ)
      = #((boseChowlaExponents F β θ).image (fun t : ℕ ↦ θ ^ t)) :=
        (card_image_of_injOn h_inj_on).symm
    _ = #S_E := by rw [h_img_eq]
    _ = Fintype.card F := by rw [card_image_of_injective _ hS_inj, card_univ]

/-- Modular Sidon property of the Bose–Chowla construction: if `β ∉ Set.range (algebraMap F E)`
and `IsPrimitiveRoot θ (Fintype.card F ^ 2 - 1)`, then pairwise sums in
`Finset.boseChowlaExponents F β θ` are unique modulo `Fintype.card F ^ 2 - 1` up to
permutation. -/
theorem boseChowlaExponents_mod_add_inj {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [DecidableEq E] {β θ : E}
    (hβ : β ∉ Set.range (algebraMap F E)) (hθ : IsPrimitiveRoot θ (Fintype.card F ^ 2 - 1))
    {t₁ t₂ t₃ t₄ : ℕ} (ht₁ : t₁ ∈ boseChowlaExponents F β θ)
    (ht₂ : t₂ ∈ boseChowlaExponents F β θ) (ht₃ : t₃ ∈ boseChowlaExponents F β θ)
    (ht₄ : t₄ ∈ boseChowlaExponents F β θ)
    (hmod : (t₁ + t₂) % (Fintype.card F ^ 2 - 1) = (t₃ + t₄) % (Fintype.card F ^ 2 - 1)) :
    (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) := by
  let m := Fintype.card F ^ 2 - 1
  have hm_pow : ∀ n : ℕ, θ ^ n = θ ^ (n % m) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hθ.pow_eq_one, one_pow, one_mul]
  have hpow_eq : θ ^ (t₁ + t₂) = θ ^ (t₃ + t₄) := by
    rw [hm_pow (t₁ + t₂), hm_pow (t₃ + t₄), hmod]
  obtain ⟨_, _, x₁, hx₁⟩ := mem_boseChowlaExponents_iff.mp ht₁
  obtain ⟨_, _, x₂, hx₂⟩ := mem_boseChowlaExponents_iff.mp ht₂
  obtain ⟨_, _, x₃, hx₃⟩ := mem_boseChowlaExponents_iff.mp ht₃
  obtain ⟨_, _, x₄, hx₄⟩ := mem_boseChowlaExponents_iff.mp ht₄
  have hmul :
      (β + algebraMap F E x₁) * (β + algebraMap F E x₂) =
        (β + algebraMap F E x₃) * (β + algebraMap F E x₄) := by
    rw [← hx₁, ← hx₂, ← hx₃, ← hx₄, ← pow_add, ← pow_add, hpow_eq]
  have hlin :
      algebraMap F E ((x₁ + x₂) - (x₃ + x₄)) * β = algebraMap F E (x₃ * x₄ - x₁ * x₂) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination hmul
  have hsum : x₁ + x₂ = x₃ + x₄ := by
    by_contra hne
    have hdiff_ne : (x₁ + x₂) - (x₃ + x₄) ≠ 0 := sub_ne_zero.mpr hne
    apply hβ
    refine ⟨((x₁ + x₂) - (x₃ + x₄))⁻¹ * (x₃ * x₄ - x₁ * x₂), ?_⟩
    rw [map_mul, map_inv₀]
    have hmap_ne : algebraMap F E ((x₁ + x₂) - (x₃ + x₄)) ≠ 0 :=
      (map_ne_zero (algebraMap F E)).mpr hdiff_ne
    calc
      (algebraMap F E ((x₁ + x₂) - (x₃ + x₄)))⁻¹ * algebraMap F E (x₃ * x₄ - x₁ * x₂)
        = (algebraMap F E ((x₁ + x₂) - (x₃ + x₄)))⁻¹ *
            (algebraMap F E ((x₁ + x₂) - (x₃ + x₄)) * β) := by rw [hlin]
      _ = β := inv_mul_cancel_left₀ hmap_ne β
  have hprod : x₁ * x₂ = x₃ * x₄ := by
    rw [hsum, sub_self, map_zero, zero_mul] at hlin
    have h0 : x₃ * x₄ - x₁ * x₂ = 0 := (algebraMap F E).injective (by simpa using hlin.symm)
    exact (sub_eq_zero.mp h0).symm
  have hquad : (x₁ - x₃) * (x₁ - x₄) = 0 := by
    linear_combination x₁ * hsum - hprod
  have h_inj := pow_inj_on_Icc hθ
  have ht₁I : t₁ ∈ Finset.Icc 1 m := boseChowlaExponents_subset_Icc_pred F β θ ht₁
  have ht₂I : t₂ ∈ Finset.Icc 1 m := boseChowlaExponents_subset_Icc_pred F β θ ht₂
  have ht₃I : t₃ ∈ Finset.Icc 1 m := boseChowlaExponents_subset_Icc_pred F β θ ht₃
  have ht₄I : t₄ ∈ Finset.Icc 1 m := boseChowlaExponents_subset_Icc_pred F β θ ht₄
  rcases mul_eq_zero.mp hquad with h13 | h14
  · have hx13 : x₁ = x₃ := sub_eq_zero.mp h13
    have hx24 : x₂ = x₄ := by linear_combination hsum - hx13
    have ht13 : t₁ = t₃ := h_inj ht₁I ht₃I (show θ ^ t₁ = θ ^ t₃ by rw [hx₁, hx₃, hx13])
    have ht24 : t₂ = t₄ := h_inj ht₂I ht₄I (show θ ^ t₂ = θ ^ t₄ by rw [hx₂, hx₄, hx24])
    exact Or.inl ⟨ht13, ht24⟩
  · have hx14 : x₁ = x₄ := sub_eq_zero.mp h14
    have hx23 : x₂ = x₃ := by linear_combination hsum - hx14
    have ht14 : t₁ = t₄ := h_inj ht₁I ht₄I (show θ ^ t₁ = θ ^ t₄ by rw [hx₁, hx₄, hx14])
    have ht23 : t₂ = t₃ := h_inj ht₂I ht₃I (show θ ^ t₂ = θ ^ t₃ by rw [hx₂, hx₃, hx23])
    exact Or.inr ⟨ht14, ht23⟩

/-- The Bose–Chowla construction `Finset.boseChowlaExponents F β θ` is an additive Sidon set in
`ℕ` whenever `β ∉ Set.range (algebraMap F E)` and `IsPrimitiveRoot θ (Fintype.card F ^ 2 - 1)`.
-/
theorem isAddSidon_boseChowlaExponents {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [DecidableEq E] {β θ : E}
    (hβ : β ∉ Set.range (algebraMap F E)) (hθ : IsPrimitiveRoot θ (Fintype.card F ^ 2 - 1)) :
    Set.IsAddSidon ((boseChowlaExponents F β θ : Finset ℕ) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ t₃ ht₃ t₄ ht₄ hsum
  exact boseChowlaExponents_mod_add_inj hβ hθ ht₁ ht₂ ht₃ ht₄
    (congrArg (· % (Fintype.card F ^ 2 - 1)) hsum)

end BoseChowla

section ExplicitBoseChowla

/-- Computable Bose–Chowla exponent set in `{1, ..., p ^ 2 - 1}` over `ZMod p`, formed by
choosing the least encoded parameter pair `(a, b) : ZMod p × ZMod p` with `r ^ 2 ≠ a + b * r` for
all `r : ZMod p` and the least encoded primitive `(p ^ 2 - 1)`-th root of unity in
`QuadraticAlgebra (ZMod p) a b`. -/
def primeBoseChowlaSidon (p : ℕ) [NeZero p] : Finset ℕ :=
  let ab := ((Finset.range (p ^ 2)).filter fun i ↦
    ∀ r : ZMod p, r ^ 2 ≠ (i / p : ℕ) + (i % p : ℕ) * r).min.untopD 0
  let a : ZMod p := (ab / p : ℕ)
  let b : ZMod p := (ab % p : ℕ)
  let θIdx := ((Finset.range (p ^ 2)).filter fun j ↦
    let z : QuadraticAlgebra (ZMod p) a b := ⟨(j / p : ℕ), (j % p : ℕ)⟩
    z ^ (p ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo 0 (p ^ 2 - 1), z ^ d ≠ 1).min.untopD 0
  let θ : QuadraticAlgebra (ZMod p) a b := ⟨(θIdx / p : ℕ), (θIdx % p : ℕ)⟩
  boseChowlaExponents (ZMod p) QuadraticAlgebra.omega θ

/-- Definitional equality unfolding `Finset.primeBoseChowlaSidon`. -/
theorem primeBoseChowlaSidon_def (p : ℕ) [NeZero p] :
    primeBoseChowlaSidon p =
      let ab := ((Finset.range (p ^ 2)).filter fun i ↦
        ∀ r : ZMod p, r ^ 2 ≠ (i / p : ℕ) + (i % p : ℕ) * r).min.untopD 0
      let a : ZMod p := (ab / p : ℕ)
      let b : ZMod p := (ab % p : ℕ)
      let θIdx := ((Finset.range (p ^ 2)).filter fun j ↦
        let z : QuadraticAlgebra (ZMod p) a b := ⟨(j / p : ℕ), (j % p : ℕ)⟩
        z ^ (p ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo 0 (p ^ 2 - 1), z ^ d ≠ 1).min.untopD 0
      let θ : QuadraticAlgebra (ZMod p) a b := ⟨(θIdx / p : ℕ), (θIdx % p : ℕ)⟩
      boseChowlaExponents (ZMod p) QuadraticAlgebra.omega θ :=
  rfl

/-- For every nonzero modulus `p`, `Finset.primeBoseChowlaSidon p` is contained in
`Finset.Icc 1 (p ^ 2)`. -/
theorem primeBoseChowlaSidon_subset_Icc (p : ℕ) [NeZero p] :
    primeBoseChowlaSidon p ⊆ Finset.Icc 1 (p ^ 2) := by
  simpa only [primeBoseChowlaSidon_def, ZMod.card] using
    boseChowlaExponents_subset_Icc (ZMod p) _ _

private lemma untopD_min_mem {s : Finset ℕ} (hs : s.Nonempty) : s.min.untopD 0 ∈ s := by
  rw [← coe_min' hs, WithTop.untopD_coe]
  exact min'_mem s hs

private lemma zmod_pair_encode {p : ℕ} [NeZero p] (x y : ZMod p) :
    x.val * p + y.val < p ^ 2 ∧
      (((x.val * p + y.val) / p : ℕ) : ZMod p) = x ∧
      (((x.val * p + y.val) % p : ℕ) : ZMod p) = y := by
  have hp : 0 < p := NeZero.pos p
  have hx : x.val < p := ZMod.val_lt x
  have hy : y.val < p := ZMod.val_lt y
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hy, add_zero, ZMod.natCast_zmod_val]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy, ZMod.natCast_zmod_val]

private lemma exists_irreducible_quadratic_zmod_two :
    3 ∈ (Finset.range (2 ^ 2)).filter fun i ↦
      ∀ r : ZMod 2, r ^ 2 ≠ (i / 2 : ℕ) + (i % 2 : ℕ) * r := by
  decide

private lemma exists_irreducible_quadratic_zmod (p : ℕ) [Fact p.Prime] :
    ((Finset.range (p ^ 2)).filter fun i ↦
      ∀ r : ZMod p, r ^ 2 ≠ (i / p : ℕ) + (i % p : ℕ) * r).Nonempty := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ⟨3, exists_irreducible_quadratic_zmod_two⟩
  · have h1 : (1 : ZMod p) ≠ -1 := by
      intro h
      have h20 : (2 : ZMod p) = 0 := by linear_combination h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
    have hnot_inj : ¬ Function.Injective (fun r : ZMod p ↦ r ^ 2) := fun hinj ↦
      h1 (hinj (by ring : (1 : ZMod p) ^ 2 = (-1) ^ 2))
    have hnot_surj : ¬ Function.Surjective (fun r : ZMod p ↦ r ^ 2) :=
      mt Finite.injective_iff_surjective.mpr hnot_inj
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨a, ha⟩ := hnot_surj
    obtain ⟨hlt, hdiv, hmod⟩ := zmod_pair_encode a 0
    refine ⟨a.val * p + (0 : ZMod p).val, mem_filter.mpr ⟨mem_range.mpr hlt, fun r ↦ ?_⟩⟩
    rw [hdiv, hmod, zero_mul, add_zero]
    exact ha r

private lemma exists_primitiveRoot_quadraticAlgebra (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hab : ∀ r : ZMod p, r ^ 2 ≠ a + b * r) :
    ((Finset.range (p ^ 2)).filter fun j ↦
      let z : QuadraticAlgebra (ZMod p) a b := ⟨(j / p : ℕ), (j % p : ℕ)⟩
      z ^ (p ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo 0 (p ^ 2 - 1), z ^ d ≠ 1).Nonempty := by
  have : Fact (∀ r : ZMod p, r ^ 2 ≠ a + b * r) := ⟨hab⟩
  let E := QuadraticAlgebra (ZMod p) a b
  let : Fintype E := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd a b).symm
  have hcardE : Fintype.card E = p ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd a b), Fintype.card_prod, ZMod.card, sq]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf u = p ^ 2 - 1 := by
    classical
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardE]
  have hprim : IsPrimitiveRoot (u : E) (p ^ 2 - 1) :=
    (IsPrimitiveRoot.coe_units_iff).mpr (hord ▸ IsPrimitiveRoot.orderOf u)
  obtain ⟨hlt, hdiv, hmod⟩ := zmod_pair_encode (u : E).re (u : E).im
  refine ⟨(u : E).re.val * p + (u : E).im.val, mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩⟩
  have hmk : (⟨(((u : E).re.val * p + (u : E).im.val) / p : ℕ),
      (((u : E).re.val * p + (u : E).im.val) % p : ℕ)⟩ : E) = (u : E) := by
    rw [hdiv, hmod, QuadraticAlgebra.mk_eta]
  rw [hmk]
  refine ⟨hprim.pow_eq_one, fun d hd hpow ↦ ?_⟩
  rcases mem_Ioo.mp hd with ⟨hd0, hdp⟩
  have hle : p ^ 2 - 1 ≤ d := Nat.le_of_dvd hd0 (hprim.dvd_of_pow_eq_one d hpow)
  omega

private lemma omega_notMem_range_algebraMap {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R a b) ∉
      Set.range (algebraMap R (QuadraticAlgebra R a b)) := by
  rintro ⟨x, hx⟩
  have him := congrArg QuadraticAlgebra.im hx
  simp only [QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_omega] at him
  exact zero_ne_one him

private lemma primeBoseChowlaSidon_spec (p : ℕ) [Fact p.Prime] :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod p) E) (_ : DecidableEq E)
      (β θ : E),
      primeBoseChowlaSidon p = boseChowlaExponents (ZMod p) β θ ∧
      Fintype.card E = Fintype.card (ZMod p) ^ 2 ∧
      β ∉ Set.range (algebraMap (ZMod p) E) ∧
      IsPrimitiveRoot θ (Fintype.card (ZMod p) ^ 2 - 1) := by
  have hp : p.Prime := Fact.out
  let ab := ((Finset.range (p ^ 2)).filter fun i ↦
    ∀ r : ZMod p, r ^ 2 ≠ (i / p : ℕ) + (i % p : ℕ) * r).min.untopD 0
  have hab_mem := untopD_min_mem (exists_irreducible_quadratic_zmod p)
  have hab : ∀ r : ZMod p, r ^ 2 ≠ (ab / p : ℕ) + (ab % p : ℕ) * r := (mem_filter.mp hab_mem).2
  let a : ZMod p := (ab / p : ℕ)
  let b : ZMod p := (ab % p : ℕ)
  have : Fact (∀ r : ZMod p, r ^ 2 ≠ a + b * r) := ⟨hab⟩
  let E := QuadraticAlgebra (ZMod p) a b
  let : Fintype E := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd a b).symm
  have hcard : Fintype.card E = Fintype.card (ZMod p) ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd a b), Fintype.card_prod, sq]
  have hθ_mem := untopD_min_mem (exists_primitiveRoot_quadraticAlgebra p a b hab)
  rcases (mem_filter.mp hθ_mem).2 with ⟨hθ1, hθd⟩
  let θIdx := ((Finset.range (p ^ 2)).filter fun j ↦
    let z : E := ⟨(j / p : ℕ), (j % p : ℕ)⟩
    z ^ (p ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo 0 (p ^ 2 - 1), z ^ d ≠ 1).min.untopD 0
  let θ : E := ⟨(θIdx / p : ℕ), (θIdx % p : ℕ)⟩
  have hθ : IsPrimitiveRoot θ (Fintype.card (ZMod p) ^ 2 - 1) := by
    rw [ZMod.card]
    have hp4 : 4 ≤ p ^ 2 := by
      have := hp.two_le
      nlinarith
    exact IsPrimitiveRoot.mk_of_lt θ (by omega) hθ1 fun d hd0 hdp ↦
      hθd d (mem_Ioo.mpr ⟨hd0, hdp⟩)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    QuadraticAlgebra.omega, θ, rfl, hcard, omega_notMem_range_algebraMap a b, hθ⟩

/-- For every prime `p`, the computable Bose–Chowla construction `Finset.primeBoseChowlaSidon p`
has cardinality `p`. -/
@[simp]
theorem card_primeBoseChowlaSidon (p : ℕ) [Fact p.Prime] :
    #(primeBoseChowlaSidon p) = p := by
  obtain ⟨E, _, _, _, _, β, θ, heq, hcard, hβ, hθ⟩ := primeBoseChowlaSidon_spec p
  rw [heq, card_boseChowlaExponents hcard hβ hθ, ZMod.card]

/-- For every prime `p`, the computable Bose–Chowla construction `Finset.primeBoseChowlaSidon p`
is an additive Sidon set in `ℕ`. -/
theorem isAddSidon_primeBoseChowlaSidon (p : ℕ) [Fact p.Prime] :
    Set.IsAddSidon ((primeBoseChowlaSidon p : Finset ℕ) : Set ℕ) := by
  obtain ⟨E, _, _, _, _, β, θ, heq, _, hβ, hθ⟩ := primeBoseChowlaSidon_spec p
  rw [heq]
  exact isAddSidon_boseChowlaExponents hβ hθ

/-- Computable explicit additive Sidon subset of `Finset.Icc 1 k` of size in `[√k / 2, √k]`:
returns `∅` at `k = 0`, `{1}` for `1 ≤ k < 4`, and `Finset.primeBoseChowlaSidon p` for the
largest prime `p ≤ Nat.sqrt k` when `4 ≤ k`. -/
def explicitBoseChowlaSidon (k : ℕ) : Finset ℕ :=
  if k = 0 then ∅
  else if k < 4 then {1}
  else
    let p := max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)
    have : NeZero p := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (le_max_left _ _))⟩
    primeBoseChowlaSidon p

/-- Definitional equality unfolding `Finset.explicitBoseChowlaSidon`. -/
theorem explicitBoseChowlaSidon_def (k : ℕ) :
    explicitBoseChowlaSidon k =
      if k = 0 then ∅
      else if k < 4 then {1}
      else
        let p := max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)
        have : NeZero p := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (le_max_left _ _))⟩
        primeBoseChowlaSidon p :=
  rfl

/-- At `k = 0`, `Finset.explicitBoseChowlaSidon 0` is empty. -/
@[simp]
theorem explicitBoseChowlaSidon_zero : explicitBoseChowlaSidon 0 = ∅ :=
  rfl

private lemma largest_prime_le_sqrt_spec {k : ℕ} (hk : 4 ≤ k) :
    let p := max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)
    p.Prime ∧ p ≤ k.sqrt ∧ k.sqrt + 1 ≤ 2 * p := by
  let S := (Finset.Icc 2 k.sqrt).filter Nat.Prime
  have hs2 : 2 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have h2_mem : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hs2⟩, Nat.prime_two⟩
  have hS_ne : S.Nonempty := ⟨2, h2_mem⟩
  have hunbot : S.max.unbotD 0 = S.max' hS_ne := by
    rw [← coe_max' hS_ne, WithBot.unbotD_coe]
  have h2_le : 2 ≤ S.max' hS_ne := le_max' S 2 h2_mem
  have hp_eq : max 2 (S.max.unbotD 0) = S.max' hS_ne := by
    rw [hunbot, max_eq_right h2_le]
  have hp_mem : S.max' hS_ne ∈ S := max'_mem S hS_ne
  rcases mem_filter.mp hp_mem with ⟨hp_Icc, hp_prime⟩
  rcases mem_Icc.mp hp_Icc with ⟨_, hp_le⟩
  obtain ⟨q, hq_prime, hmq, hq2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k.sqrt / 2) (by omega)
  have hq_mem : q ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq_prime.two_le, by omega⟩, hq_prime⟩
  have hq_le : q ≤ S.max' hS_ne := le_max' S q hq_mem
  refine ⟨?_, ?_, ?_⟩
  · simpa only [S, hp_eq] using hp_prime
  · simpa only [S, hp_eq] using hp_le
  · change k.sqrt + 1 ≤ 2 * max 2 (S.max.unbotD 0)
    rw [hp_eq]
    omega

/-- For every `k : ℕ`, `Finset.explicitBoseChowlaSidon k` is contained in `Finset.Icc 1 k`. -/
theorem explicitBoseChowlaSidon_subset_Icc (k : ℕ) :
    explicitBoseChowlaSidon k ⊆ Finset.Icc 1 k := by
  rw [explicitBoseChowlaSidon_def]
  split_ifs with hk0 hk4
  · exact empty_subset _
  · intro x hx
    rw [mem_singleton] at hx
    subst hx
    exact mem_Icc.mpr ⟨le_rfl, by omega⟩
  · obtain ⟨_, hp_le, _⟩ := largest_prime_le_sqrt_spec (by omega : 4 ≤ k)
    let p := max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)
    have : NeZero p := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (le_max_left _ _))⟩
    have hp2_le : p ^ 2 ≤ k := (Nat.pow_le_pow_left hp_le 2).trans (Nat.sqrt_le' k)
    exact (primeBoseChowlaSidon_subset_Icc p).trans (Icc_subset_Icc_right hp2_le)

/-- For every `k : ℕ`, `Finset.explicitBoseChowlaSidon k` is an additive Sidon set in `ℕ`. -/
theorem isAddSidon_explicitBoseChowlaSidon (k : ℕ) :
    Set.IsAddSidon ((explicitBoseChowlaSidon k : Finset ℕ) : Set ℕ) := by
  rw [explicitBoseChowlaSidon_def]
  split_ifs with hk0 hk4
  · simp
  · simp
  · obtain ⟨hp, _, _⟩ := largest_prime_le_sqrt_spec (by omega : 4 ≤ k)
    have : Fact (max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)).Prime := ⟨hp⟩
    exact isAddSidon_primeBoseChowlaSidon _

/-- Lower bound on the cardinality of `Finset.explicitBoseChowlaSidon k`:
`Real.sqrt k ≤ 2 * #(Finset.explicitBoseChowlaSidon k)` for every `k : ℕ`. -/
theorem sqrt_le_two_mul_card_explicitBoseChowlaSidon (k : ℕ) :
    Real.sqrt k ≤ 2 * (#(explicitBoseChowlaSidon k) : ℝ) := by
  rw [explicitBoseChowlaSidon_def]
  split_ifs with hk0 hk4
  · subst hk0
    simp
  · rw [card_singleton, Nat.cast_one, mul_one, Real.sqrt_le_left (by norm_num)]
    exact_mod_cast (by omega : k ≤ 4)
  · obtain ⟨hp, _, hs_le⟩ := largest_prime_le_sqrt_spec (by omega : 4 ≤ k)
    let p := max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)
    have : Fact p.Prime := ⟨hp⟩
    change Real.sqrt k ≤ 2 * (#(primeBoseChowlaSidon p) : ℝ)
    rw [card_primeBoseChowlaSidon p, Real.sqrt_le_left (by positivity)]
    have hk_nat : k ≤ (2 * p) ^ 2 :=
      (Nat.lt_succ_sqrt' k).le.trans (Nat.pow_le_pow_left hs_le 2)
    exact_mod_cast hk_nat

/-- Upper bound on the cardinality of `Finset.explicitBoseChowlaSidon k`:
`#(Finset.explicitBoseChowlaSidon k) ≤ Real.sqrt k` for every `k : ℕ`. -/
theorem card_explicitBoseChowlaSidon_le_sqrt (k : ℕ) :
    (#(explicitBoseChowlaSidon k) : ℝ) ≤ Real.sqrt k := by
  rw [explicitBoseChowlaSidon_def]
  split_ifs with hk0 hk4
  · subst hk0
    simp
  · rw [card_singleton, Nat.cast_one, Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)]
    exact_mod_cast (by omega : 1 ≤ k)
  · obtain ⟨hp, hp_le, _⟩ := largest_prime_le_sqrt_spec (by omega : 4 ≤ k)
    let p := max 2 (((Finset.Icc 2 k.sqrt).filter Nat.Prime).max.unbotD 0)
    have : Fact p.Prime := ⟨hp⟩
    change (#(primeBoseChowlaSidon p) : ℝ) ≤ Real.sqrt k
    rw [card_primeBoseChowlaSidon p, Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg k)]
    have hp2_le : p ^ 2 ≤ k := (Nat.pow_le_pow_left hp_le 2).trans (Nat.sqrt_le' k)
    exact_mod_cast hp2_le

/-- For every `k ≥ 1`, `Finset.explicitBoseChowlaSidon k` has at least one element. -/
theorem one_le_card_explicitBoseChowlaSidon {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ #(explicitBoseChowlaSidon k) := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)]
    exact_mod_cast hk
  have h2 := sqrt_le_two_mul_card_explicitBoseChowlaSidon k
  have hpos : (0 : ℝ) < (#(explicitBoseChowlaSidon k) : ℝ) := by linarith
  have hpos_nat : 0 < #(explicitBoseChowlaSidon k) := by exact_mod_cast hpos
  omega

/-- For every `k ≥ 1`, `Finset.explicitBoseChowlaSidon k` is nonempty. -/
theorem explicitBoseChowlaSidon_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (explicitBoseChowlaSidon k).Nonempty :=
  card_pos.mp (one_le_card_explicitBoseChowlaSidon hk)

end ExplicitBoseChowla

end Finset

namespace Nat

section Existence

/-- Unconditional prime-power Bose–Chowla theorem: for every prime power `q`, there exists an
additive Sidon set `S ⊆ Finset.Icc 1 (q ^ 2)` with `#S = q`. -/
theorem exists_isAddSidon_Icc_sq_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (q ^ 2) ∧ #S = q ∧ Set.IsAddSidon (S : Set ℕ) := by
  classical
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero k := ⟨hk_pos.ne'⟩
  let F := GaloisField p k
  let E := FiniteField.Extension F p 2
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  have hcardF : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk_pos.ne', hpk]
  have hcardE : Fintype.card E = Fintype.card F ^ 2 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, FiniteField.natCard_extension]
  have hβ_ex : ∃ β : E, β ∉ Set.range (algebraMap F E) := by
    by_contra h_all
    push Not at h_all
    have hsurj : Function.Surjective (algebraMap F E) := fun y ↦ h_all y
    have hle : Fintype.card E ≤ Fintype.card F := Fintype.card_le_of_surjective _ hsurj
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    nlinarith
  obtain ⟨β, hβ⟩ := hβ_ex
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf u = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardE]
  have hθ : IsPrimitiveRoot (u : E) (Fintype.card F ^ 2 - 1) :=
    (IsPrimitiveRoot.coe_units_iff).mpr (hord ▸ IsPrimitiveRoot.orderOf u)
  refine ⟨Finset.boseChowlaExponents F β (u : E), ?_, ?_, ?_⟩
  · simpa only [hcardF] using Finset.boseChowlaExponents_subset_Icc F β (u : E)
  · rw [Finset.card_boseChowlaExponents hcardE hβ hθ, hcardF]
  · exact Finset.isAddSidon_boseChowlaExponents hβ hθ

/-- Unconditional interval Sidon existence via Bertrand's postulate: for every `k ≥ 1`, there
exists an additive Sidon set `S ⊆ Finset.Icc 1 k` with `#S ≥ Real.sqrt k / 2`. -/
theorem exists_isAddSidon_Icc_sqrt {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ Set.IsAddSidon (S : Set ℕ) ∧
      Real.sqrt k / 2 ≤ (#S : ℝ) := by
  rcases lt_or_ge k 4 with hk4 | hk4
  · refine ⟨{1}, ?_, by simp, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    · have hsq : Real.sqrt k ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        exact_mod_cast (by omega : k ≤ 4)
      simp only [Finset.card_singleton, Nat.cast_one]
      linarith
  · refine ⟨Finset.explicitBoseChowlaSidon k, Finset.explicitBoseChowlaSidon_subset_Icc k,
      Finset.isAddSidon_explicitBoseChowlaSidon k, ?_⟩
    have h := Finset.sqrt_le_two_mul_card_explicitBoseChowlaSidon k
    linarith

end Existence

end Nat

namespace Finset

section Witnesses

private lemma zmod_two_ab_filter_eq :
    ((Finset.range (2 ^ 2)).filter fun i ↦
      ∀ r : ZMod 2, r ^ 2 ≠ (i / 2 : ℕ) + (i % 2 : ℕ) * r) = {3} := by
  decide

private lemma zmod_two_theta_filter_eq :
    ((Finset.range (2 ^ 2)).filter fun j ↦
      let z : QuadraticAlgebra (ZMod 2) ((3 / 2 : ℕ) : ZMod 2) ((3 % 2 : ℕ) : ZMod 2) :=
        ⟨(j / 2 : ℕ), (j % 2 : ℕ)⟩
      z ^ (2 ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo (0 : ℕ) (2 ^ 2 - 1), z ^ d ≠ 1) = {1, 3} := by
  decide

private lemma primeBoseChowlaSidon_two : primeBoseChowlaSidon 2 = {1, 2} := by
  let S_ab := (Finset.range (2 ^ 2)).filter fun i ↦
    ∀ r : ZMod 2, r ^ 2 ≠ (i / 2 : ℕ) + (i % 2 : ℕ) * r
  have hab : S_ab.min.untopD 0 = 3 := by
    rw [show S_ab = {3} from zmod_two_ab_filter_eq, min_singleton, WithTop.untopD_coe]
  let S_θ := (Finset.range (2 ^ 2)).filter fun j ↦
    let z : QuadraticAlgebra (ZMod 2) ((3 / 2 : ℕ) : ZMod 2) ((3 % 2 : ℕ) : ZMod 2) :=
      ⟨(j / 2 : ℕ), (j % 2 : ℕ)⟩
    z ^ (2 ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo (0 : ℕ) (2 ^ 2 - 1), z ^ d ≠ 1
  have hθ_ne : S_θ.Nonempty := by
    rw [show S_θ = {1, 3} from zmod_two_theta_filter_eq]
    exact insert_nonempty 1 {3}
  have hθIdx : S_θ.min.untopD 0 = 1 := by
    rw [← coe_min' hθ_ne, WithTop.untopD_coe]
    have hpair : ({1, 3} : Finset ℕ).min' (insert_nonempty 1 {3}) = 1 := by simp
    simpa only [show S_θ = {1, 3} from zmod_two_theta_filter_eq] using hpair
  rw [primeBoseChowlaSidon_def]
  change (let a : ZMod 2 := (S_ab.min.untopD 0 / 2 : ℕ)
    let b : ZMod 2 := (S_ab.min.untopD 0 % 2 : ℕ)
    let θIdx := ((Finset.range (2 ^ 2)).filter fun j ↦
      let z : QuadraticAlgebra (ZMod 2) a b := ⟨(j / 2 : ℕ), (j % 2 : ℕ)⟩
      z ^ (2 ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo (0 : ℕ) (2 ^ 2 - 1), z ^ d ≠ 1).min.untopD 0
    boseChowlaExponents (ZMod 2) QuadraticAlgebra.omega
      (⟨(θIdx / 2 : ℕ), (θIdx % 2 : ℕ)⟩ : QuadraticAlgebra (ZMod 2) a b)) = {1, 2}
  rw [hab]
  dsimp only
  rw [show ((Finset.range (2 ^ 2)).filter fun j ↦
    let z : QuadraticAlgebra (ZMod 2) ((3 / 2 : ℕ) : ZMod 2) ((3 % 2 : ℕ) : ZMod 2) :=
      ⟨(j / 2 : ℕ), (j % 2 : ℕ)⟩
    z ^ (2 ^ 2 - 1) = 1 ∧ ∀ d ∈ Finset.Ioo (0 : ℕ) (2 ^ 2 - 1), z ^ d ≠ 1) = S_θ from rfl, hθIdx]
  decide

/-- Concrete witness for `Finset.explicitBoseChowlaSidon` at the first prime-field threshold
`k = 4` (`p = 2`, $\mathbb{F}_4 / \mathbb{F}_2$), yielding `{1, 2}`. -/
theorem explicitBoseChowlaSidon_four : explicitBoseChowlaSidon 4 = {1, 2} := by
  obtain ⟨hp, hp_le, _⟩ := largest_prime_le_sqrt_spec (by decide : 4 ≤ 4)
  have hsqrt : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  have hp_eq : max 2 (((Finset.Icc 2 (Nat.sqrt 4)).filter Nat.Prime).max.unbotD 0) = 2 :=
    le_antisymm (hp_le.trans_eq hsqrt) hp.two_le
  rw [explicitBoseChowlaSidon_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, lt_self_iff_false]
  generalize_proofs hnz
  revert hnz
  rw [hp_eq]
  intro _
  exact primeBoseChowlaSidon_two

/-- Non-vacuity witness for `Finset.boseChowlaExponents`: over `F = ZMod 3` inside the quadratic
extension `E = QuadraticAlgebra (ZMod 3) 1 2` (`|E| = 9`) with `β = θ = QuadraticAlgebra.omega`,
the Bose–Chowla construction yields the `3`-element Sidon set `{1, 6, 7}`. -/
theorem boseChowlaExponents_zmod_three_eq :
    boseChowlaExponents (ZMod 3) (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 3) 1 2)
      QuadraticAlgebra.omega = {1, 6, 7} := by
  decide

private lemma zmod_three_quadratic_no_root : ∀ r : ZMod 3, r ^ 2 ≠ 1 + 2 * r := by
  decide

private lemma zmod_three_omega_pow_ne_one :
    ∀ t ∈ Finset.Icc 1 (3 ^ 2 - 1 - 1),
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 3) 1 2) ^ t ≠ 1 := by
  decide

/-- Joint intended-domain non-vacuity witness for the Bose–Chowla construction at `q = 3`:
`QuadraticAlgebra (ZMod 3) 1 2` satisfies all hypotheses of `Finset.card_boseChowlaExponents` and
`Finset.isAddSidon_boseChowlaExponents`, producing `{1, 6, 7}`. -/
theorem exists_boseChowla_witness_three :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (_ : DecidableEq E)
      (β θ : E),
      Fintype.card E = Fintype.card (ZMod 3) ^ 2 ∧
      β ∉ Set.range (algebraMap (ZMod 3) E) ∧
      IsPrimitiveRoot θ (Fintype.card (ZMod 3) ^ 2 - 1) ∧
      boseChowlaExponents (ZMod 3) β θ = {1, 6, 7} ∧
      #(boseChowlaExponents (ZMod 3) β θ) = 3 ∧
      Set.IsAddSidon ((boseChowlaExponents (ZMod 3) β θ : Finset ℕ) : Set ℕ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (∀ r : ZMod 3, r ^ 2 ≠ 1 + 2 * r) := ⟨zmod_three_quadratic_no_root⟩
  let E := QuadraticAlgebra (ZMod 3) 1 2
  let : Fintype E := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd 1 2).symm
  let θ : E := QuadraticAlgebra.omega
  have hcard : Fintype.card E = Fintype.card (ZMod 3) ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd 1 2), Fintype.card_prod, ZMod.card]
    norm_num
  have hβ : θ ∉ Set.range (algebraMap (ZMod 3) E) :=
    omega_notMem_range_algebraMap 1 2
  have hθ0 : θ ≠ 0 := by
    intro h0
    have him := congrArg QuadraticAlgebra.im h0
    simp only [QuadraticAlgebra.im_omega, QuadraticAlgebra.im_zero, θ] at him
    exact one_ne_zero him
  have hθ : IsPrimitiveRoot θ (Fintype.card (ZMod 3) ^ 2 - 1) := by
    rw [ZMod.card]
    exact isPrimitiveRoot_of_forall_pow_ne_one (by decide) (by simpa [ZMod.card] using hcard) hθ0
      zmod_three_omega_pow_ne_one
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, θ, θ, hcard, hβ, hθ,
    boseChowlaExponents_zmod_three_eq,
    by simpa [ZMod.card] using card_boseChowlaExponents hcard hβ hθ,
    isAddSidon_boseChowlaExponents hβ hθ⟩

/-- Tightness witness for `Finset.card_filter_zmod_sub_le_two_of_isAddSidon_Icc`:
`{1, 2, 4} ⊆ Finset.Icc 1 4` is an additive Sidon set with two ordered pairs `(4, 2)` and
`(2, 4)` having difference `2 : ZMod 4`. -/
theorem exists_card_filter_zmod_sub_eq_two_witness :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 4 ∧ Set.IsAddSidon (S : Set ℕ) ∧
      #((S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ZMod 4) - (p.2 : ZMod 4) = 2) = 2 :=
  ⟨{1, 2, 4}, by decide⟩

end Witnesses

end Finset
