module

public import PaperLib.Combinatorics.DifferenceSet.DennistonGaloisRing

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.Identities

/-!
# Davis–Xiang Galois-Ring Denniston Partial Difference Sets

This module formalizes Davis and Xiang's (2000) Denniston partial difference sets in the
additive group of `(TruncatedWittVector 2 2 F) × F ≅ C_4^t × C_2^t`:

1. **Davis–Xiang coset construction and shear stabilizer**:
   constructs `galoisRingDennistonFinset φ w` as a union of cosets of trace hyperplanes
   `K_u = {galoisRingTwoMul (u ^ 2 * z) | φ z = 0}`, proves `#D = (q - 1) ^ 2 * (q / 2)`, and
   constructs the elementary abelian family of order-`2` shear automorphisms
   `galoisRingShearAddAut F v` fixing every coset and stabilizing `D` setwise for all `v : F`.
2. **Type II regular PDS theorems**:
   proves `isPartialDifferenceSet_galoisRingDennistonFinset`,
   `isRegularPDS_galoisRingDennistonFinset`, `isTypeIIPDS_galoisRingDennistonFinset`, and the
   expanded power-of-two specialization `isTypeIIPDS_galoisRingDennistonFinset_pow_two`.

## Main declarations

- `Finset.galoisRingCosetCenter`, `Finset.galoisRingCosetFinset`,
  `Finset.galoisRingFiberFinset`, `Finset.galoisRingDennistonFinset`: Davis–Xiang construction in
  `(TruncatedWittVector 2 2 F) × F`.
- `Finset.galoisRingShearAddAut`, `Finset.galoisRingShearAddAut_mem_coset`,
  `Finset.map_galoisRingShearAddAut_galoisRingDennistonFinset`: order-`2` shear automorphisms.
- `Finset.isPartialDifferenceSet_galoisRingDennistonFinset`,
  `Finset.isRegularPDS_galoisRingDennistonFinset`,
  `Finset.isTypeIIPDS_galoisRingDennistonFinset`,
  `Finset.isTypeIIPDS_galoisRingDennistonFinset_pow_two`: Davis–Xiang Type II regular PDS theorems.
-/

@[expose] public section

/-! ### Davis–Xiang Denniston PDS in `(TruncatedWittVector 2 2 F) × F` -/

namespace Finset

section DavisXiangGaloisRing

open TruncatedWittVector

section CosetCenter

variable {F : Type*} [Field F]

/-- The Davis–Xiang coset center in `TruncatedWittVector 2 2 F`:
`teichmullerTwo x + teichmullerTwo (x ^ 2 * u⁻¹) + 2 * teichmullerTwo (x * (1 + w) + u * w)`. -/
noncomputable def galoisRingCosetCenter (w x u : F) : TruncatedWittVector 2 2 F :=
  teichmullerTwo x + teichmullerTwo (x ^ 2 * u⁻¹) +
    (2 : TruncatedWittVector 2 2 F) * teichmullerTwo (x * (1 + w) + u * w)

lemma galoisRingCosetCenter_def (w x u : F) :
    galoisRingCosetCenter w x u =
      teichmullerTwo x + teichmullerTwo (x ^ 2 * u⁻¹) +
        (2 : TruncatedWittVector 2 2 F) * teichmullerTwo (x * (1 + w) + u * w) := rfl

variable [CharP F 2]

@[simp, grind =]
lemma coeff_zero_galoisRingCosetCenter (w x u : F) :
    (galoisRingCosetCenter w x u).coeff 0 = x + x ^ 2 * u⁻¹ := by
  rw [galoisRingCosetCenter, coeff_zero_add_two, coeff_zero_add_two, coeff_zero_two_mul, add_zero,
    coeff_zero_teichmullerTwo, coeff_zero_teichmullerTwo]

@[simp, grind =]
lemma coeff_one_galoisRingCosetCenter (w x u : F) :
    (galoisRingCosetCenter w x u).coeff 1 = x ^ 3 * u⁻¹ + (x * (1 + w) + u * w) ^ 2 := by
  rw [galoisRingCosetCenter, coeff_one_add_two, coeff_one_add_two, coeff_zero_add_two,
    coeff_zero_two_mul, mul_zero, add_zero, coeff_one_two_mul, coeff_zero_teichmullerTwo,
    coeff_zero_teichmullerTwo, coeff_zero_teichmullerTwo, coeff_one_teichmullerTwo,
    coeff_one_teichmullerTwo, zero_add, zero_add]
  ring

end CosetCenter

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  [DecidableEq (TruncatedWittVector 2 2 F)]

/-- The Davis–Xiang coset `(c(w, x, u) + K_u) × {x}` in `(TruncatedWittVector 2 2 F) × F`,
where `K_u = {2 * teichmullerTwo (u * z) | φ z = 0} = {galoisRingTwoMul (u ^ 2 * z) | φ z = 0}`. -/
noncomputable def galoisRingCosetFinset (φ : F →+ ZMod 2) (w x u : F) :
    Finset (TruncatedWittVector 2 2 F × F) :=
  ((univ : Finset F).filter fun z ↦ φ z = 0).image fun z ↦
    (galoisRingCosetCenter w x u + galoisRingTwoMul (u ^ 2 * z), x)

/-- The Davis–Xiang fiber `E_x × {x} = ⋃_{u ≠ 0} galoisRingCosetFinset φ w x u`. -/
noncomputable def galoisRingFiberFinset (φ : F →+ ZMod 2) (w x : F) :
    Finset (TruncatedWittVector 2 2 F × F) :=
  ((univ : Finset F).erase 0).biUnion fun u ↦ galoisRingCosetFinset φ w x u

/-- The Davis–Xiang Denniston subset `D = ⋃_{x ≠ 0} (E_x × {x})` in
`(TruncatedWittVector 2 2 F) × F`. -/
noncomputable def galoisRingDennistonFinset (φ : F →+ ZMod 2) (w : F) :
    Finset (TruncatedWittVector 2 2 F × F) :=
  ((univ : Finset F).erase 0).biUnion fun x ↦ galoisRingFiberFinset φ w x

private lemma mem_galoisRingCosetFinset_coords_iff (φ : F →+ ZMod 2) (w x : F) {u : F}
    (hu : u ≠ 0) (p : TruncatedWittVector 2 2 F × F) :
    p ∈ galoisRingCosetFinset φ w x u ↔
      p.2 = x ∧ p.1.coeff 0 = x + x ^ 2 * u⁻¹ ∧
        φ ((u ^ 2)⁻¹ * (p.1.coeff 1 + (galoisRingCosetCenter w x u).coeff 1)) = 0 := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp only [galoisRingCosetFinset, mem_image, mem_filter, mem_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨z, hz, hp1, hp2⟩
    refine ⟨hp2.symm, ?_, ?_⟩
    · rw [← hp1, coeff_zero_add_two, coeff_zero_galoisRingCosetCenter, coeff_zero_galoisRingTwoMul,
        add_zero]
    · rw [← hp1, coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
        mul_zero, add_zero]
      have hcancel : (galoisRingCosetCenter w x u).coeff 1 + u ^ 2 * z +
          (galoisRingCosetCenter w x u).coeff 1 = u ^ 2 * z := by
        linear_combination (galoisRingCosetCenter w x u).coeff 1 * h2
      rw [hcancel, inv_mul_cancel_left₀ hu2]; exact hz
  · rintro ⟨hp2, hx0, hφ⟩
    refine ⟨(u ^ 2)⁻¹ * (p.1.coeff 1 + (galoisRingCosetCenter w x u).coeff 1), hφ, ?_, hp2.symm⟩
    ext i; fin_cases i
    · change (galoisRingCosetCenter w x u + galoisRingTwoMul _).coeff 0 = p.1.coeff 0
      rw [coeff_zero_add_two, coeff_zero_galoisRingCosetCenter, coeff_zero_galoisRingTwoMul,
        add_zero, hx0]
    · change (galoisRingCosetCenter w x u + galoisRingTwoMul _).coeff 1 = p.1.coeff 1
      rw [coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
        mul_zero, add_zero, mul_inv_cancel_left₀ hu2]
      linear_combination (galoisRingCosetCenter w x u).coeff 1 * h2

end DavisXiangGaloisRing

section GaloisRingShearAut

open TruncatedWittVector

/-- **Shear automorphisms of `(TruncatedWittVector 2 2 F) × F`**:
`ψ(v)(r, s) = (r + galoisRingTwoMul (r.coeff 0 ^ 2 * v ^ 2 + (v ^ 2 + v) * s ^ 2), s)`.
Every `galoisRingShearAddAut F v` has order dividing `2` and stabilizes
`galoisRingDennistonFinset φ w` setwise for **all** `v : F`. -/
noncomputable def galoisRingShearAddAut (F : Type*) [Field F] [CharP F 2] (v : F) :
    AddAut (TruncatedWittVector 2 2 F × F) := by
  let f : TruncatedWittVector 2 2 F × F → TruncatedWittVector 2 2 F × F := fun p ↦
    (p.1 + galoisRingTwoMul (p.1.coeff 0 ^ 2 * v ^ 2 + (v ^ 2 + v) * p.2 ^ 2), p.2)
  have hinv : Function.LeftInverse f f := fun p ↦ by
    refine Prod.ext (TruncatedWittVector.ext fun i ↦ ?_) rfl
    fin_cases i
    · change (p.1 + galoisRingTwoMul _ + galoisRingTwoMul _).coeff 0 = p.1.coeff 0
      simp only [coeff_zero_add_two, coeff_zero_galoisRingTwoMul, add_zero]
    · change (p.1 + galoisRingTwoMul _ + galoisRingTwoMul _).coeff 1 = p.1.coeff 1
      dsimp only [f]
      simp only [coeff_one_add_two, coeff_zero_add_two, coeff_zero_galoisRingTwoMul,
        coeff_one_galoisRingTwoMul, mul_zero, add_zero]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨⟨f, f, hinv, hinv⟩, fun p q ↦ Prod.ext (TruncatedWittVector.ext fun i ↦ ?_) rfl⟩
  fin_cases i
  · change ((p + q).1 + galoisRingTwoMul _).coeff 0 =
        ((p.1 + galoisRingTwoMul _) + (q.1 + galoisRingTwoMul _)).coeff 0
    simp only [Prod.fst_add, coeff_zero_add_two, coeff_zero_galoisRingTwoMul, add_zero]
  · change ((p + q).1 + galoisRingTwoMul _).coeff 1 =
        ((p.1 + galoisRingTwoMul _) + (q.1 + galoisRingTwoMul _)).coeff 1
    simp only [Prod.fst_add, Prod.snd_add, coeff_one_add_two, coeff_zero_add_two,
      coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul, mul_zero, add_zero, CharTwo.add_sq]
    ring

variable {F : Type*} [Field F] [CharP F 2]

@[simp, grind =]
lemma galoisRingShearAddAut_fst_coeff_zero (v : F) (p : TruncatedWittVector 2 2 F × F) :
    (galoisRingShearAddAut F v p).1.coeff 0 = p.1.coeff 0 := by
  change (p.1 + galoisRingTwoMul _).coeff 0 = p.1.coeff 0
  simp only [coeff_zero_add_two, coeff_zero_galoisRingTwoMul, add_zero]

@[simp, grind =]
lemma galoisRingShearAddAut_fst_coeff_one (v : F) (p : TruncatedWittVector 2 2 F × F) :
    (galoisRingShearAddAut F v p).1.coeff 1 =
      p.1.coeff 1 + (p.1.coeff 0 ^ 2 * v ^ 2 + (v ^ 2 + v) * p.2 ^ 2) := by
  change (p.1 + galoisRingTwoMul _).coeff 1 = _
  simp only [coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
    mul_zero, add_zero]

@[simp, grind =]
lemma galoisRingShearAddAut_snd (v : F) (p : TruncatedWittVector 2 2 F × F) :
    (galoisRingShearAddAut F v p).2 = p.2 := rfl

@[simp]
lemma galoisRingShearAddAut_zero :
    galoisRingShearAddAut F 0 = AddEquiv.refl (TruncatedWittVector 2 2 F × F) := by
  ext p : 1
  refine Prod.ext (TruncatedWittVector.ext fun i ↦ ?_) rfl
  fin_cases i
  · change (galoisRingShearAddAut F 0 p).1.coeff 0 = p.1.coeff 0
    rw [galoisRingShearAddAut_fst_coeff_zero]
  · change (galoisRingShearAddAut F 0 p).1.coeff 1 = p.1.coeff 1
    rw [galoisRingShearAddAut_fst_coeff_one]; simp

@[simp]
lemma galoisRingShearAddAut_trans (v₁ v₂ : F) :
    (galoisRingShearAddAut F v₁).trans (galoisRingShearAddAut F v₂) =
      galoisRingShearAddAut F (v₁ + v₂) := by
  ext p : 1
  refine Prod.ext (TruncatedWittVector.ext fun i ↦ ?_) rfl
  fin_cases i
  · change (galoisRingShearAddAut F v₂ (galoisRingShearAddAut F v₁ p)).1.coeff 0 =
      (galoisRingShearAddAut F (v₁ + v₂) p).1.coeff 0
    simp
  · change (galoisRingShearAddAut F v₂ (galoisRingShearAddAut F v₁ p)).1.coeff 1 =
      (galoisRingShearAddAut F (v₁ + v₂) p).1.coeff 1
    simp only [galoisRingShearAddAut_fst_coeff_one, galoisRingShearAddAut_fst_coeff_zero,
      galoisRingShearAddAut_snd, CharTwo.add_sq]
    ring

/-- At `v = 1`, `galoisRingShearAddAut F 1` equals negation `p ↦ -p`. -/
lemma galoisRingShearAddAut_one (p : TruncatedWittVector 2 2 F × F) :
    galoisRingShearAddAut F 1 p = -p := by
  refine Prod.ext (TruncatedWittVector.ext fun i ↦ ?_) (CharTwo.neg_eq p.2).symm
  fin_cases i
  · change (galoisRingShearAddAut F 1 p).1.coeff 0 = (-p.1).coeff 0
    rw [galoisRingShearAddAut_fst_coeff_zero, coeff_zero_neg_two]
  · change (galoisRingShearAddAut F 1 p).1.coeff 1 = (-p.1).coeff 1
    rw [galoisRingShearAddAut_fst_coeff_one, coeff_one_neg_two]
    simp [CharTwo.add_self_eq_zero]

end GaloisRingShearAut

section DavisXiangGaloisRing

open TruncatedWittVector

private lemma map_add_sq_eq_zero_of_frob {F : Type*} [Field F] {φ : F →+ ZMod 2}
    (hφ : ∀ z : F, φ (z ^ 2) = φ z) (z : F) : φ (z + z ^ 2) = 0 := by
  rw [map_add, hφ, CharTwo.add_self_eq_zero]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  [DecidableEq (TruncatedWittVector 2 2 F)]

/-- **Shear stabilizer of Davis–Xiang cosets**: for every `v : F`, `galoisRingShearAddAut F v`
fixes each Davis–Xiang coset `galoisRingCosetFinset φ w x u` setwise. -/
theorem galoisRingShearAddAut_mem_coset {φ : F →+ ZMod 2} (hφ : ∀ z : F, φ (z ^ 2) = φ z)
    (w x v : F) {u : F} (hu : u ≠ 0) {p : TruncatedWittVector 2 2 F × F}
    (hp : p ∈ galoisRingCosetFinset φ w x u) :
    galoisRingShearAddAut F v p ∈ galoisRingCosetFinset φ w x u := by
  rw [mem_galoisRingCosetFinset_coords_iff φ w x hu] at hp ⊢
  rcases hp with ⟨hp2, hx0, hφp⟩
  refine ⟨hp2, by rw [galoisRingShearAddAut_fst_coeff_zero, hx0], ?_⟩
  rw [galoisRingShearAddAut_fst_coeff_one, hp2, hx0]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsplit :
      (u ^ 2)⁻¹ * (p.1.coeff 1 + ((x + x ^ 2 * u⁻¹) ^ 2 * v ^ 2 + (v ^ 2 + v) * x ^ 2) +
        (galoisRingCosetCenter w x u).coeff 1) =
      (u ^ 2)⁻¹ * (p.1.coeff 1 + (galoisRingCosetCenter w x u).coeff 1) +
        ((x ^ 2 * (u ^ 2)⁻¹ * v) + (x ^ 2 * (u ^ 2)⁻¹ * v) ^ 2) := by
    rw [CharTwo.add_sq]; linear_combination (u ^ 2)⁻¹ * x ^ 2 * v ^ 2 * h2
  rw [hsplit, map_add, hφp, map_add_sq_eq_zero_of_frob hφ, add_zero]

/-- For every `v : F`, `galoisRingShearAddAut F v` stabilizes `galoisRingDennistonFinset φ w`
setwise. -/
theorem map_galoisRingShearAddAut_galoisRingDennistonFinset {φ : F →+ ZMod 2}
    (hφ : ∀ z : F, φ (z ^ 2) = φ z) (w v : F) :
    (galoisRingDennistonFinset φ w).map (galoisRingShearAddAut F v).toEmbedding =
      galoisRingDennistonFinset φ w := by
  have hmem : ∀ p ∈ galoisRingDennistonFinset φ w,
      galoisRingShearAddAut F v p ∈ galoisRingDennistonFinset φ w := by
    intro p hp
    simp only [galoisRingDennistonFinset, galoisRingFiberFinset, mem_biUnion, mem_erase, mem_univ,
      and_true] at hp ⊢
    rcases hp with ⟨x, hx, u, hu, hpu⟩
    exact ⟨x, hx, u, hu, galoisRingShearAddAut_mem_coset hφ w x v hu hpu⟩
  ext p
  simp only [mem_map]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hmem q hq, fun hp ↦
    ⟨(galoisRingShearAddAut F v).symm p, hmem p hp,
      (galoisRingShearAddAut F v).apply_symm_apply p⟩⟩

omit [DecidableEq F] [DecidableEq (TruncatedWittVector 2 2 F)] in
private lemma card_filter_ker_mul_two {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1) :
    2 * #((univ : Finset F).filter fun z ↦ φ z = 0) = Fintype.card F := by
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun z : F ↦ φ z = 0)
  rw [card_univ] at hpart
  have hbij : #((univ : Finset F).filter fun z ↦ φ z = 0) =
      #((univ : Finset F).filter fun z ↦ ¬ φ z = 0) := by
    refine card_bij (fun z _ ↦ z + w) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [map_add, hz, hw, zero_add]; decide
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (φ y) with h0 | h1
      · exact (hy h0).elim
      · refine ⟨y + w, ?_, by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
        simp only [mem_filter, mem_univ, true_and, map_add, h1, hw]; decide
  omega

omit [Fintype F] [DecidableEq F] [DecidableEq (TruncatedWittVector 2 2 F)] in
private lemma exists_ker_mul_eq_one {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1)
    {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) : ∃ v : F, φ v = 0 ∧ φ (a * v) = 1 := by
  have h1a : 1 + a ≠ 0 := fun h ↦ ha1 (CharTwo.add_eq_zero.mp h).symm
  let z₀ := (1 + a)⁻¹ * w
  let y := a⁻¹ * w
  have hz₀ : φ z₀ + φ (a * z₀) = 1 := by
    have hmul : z₀ + a * z₀ = w := by
      calc z₀ + a * z₀ = (1 + a) * ((1 + a)⁻¹ * w) := by ring
        _ = w := mul_inv_cancel_left₀ h1a w
    rw [← map_add, hmul, hw]
  have hy : φ (a * y) = 1 := by dsimp [y]; rw [mul_inv_cancel_left₀ ha0, hw]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (φ y) with hy0 | hy1
  · exact ⟨y, hy0, hy⟩
  · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (φ z₀) with hz0 | hz1
    · rw [hz0, zero_add] at hz₀; exact ⟨z₀, hz0, hz₀⟩
    · have haz₀ : φ (a * z₀) = 0 := by
        rw [hz1] at hz₀; exact add_left_cancel (hz₀.trans (by decide : (1 : ZMod 2) = 1 + 0))
      exact ⟨y + z₀, by rw [map_add, hy1, hz1]; decide,
        by rw [mul_add, map_add, hy, haz₀, add_zero]⟩

omit [DecidableEq F] [DecidableEq (TruncatedWittVector 2 2 F)] in
private lemma card_filter_ker_and_mul_eq {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1)
    {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (c : ZMod 2) :
    #((univ : Finset F).filter fun z ↦ φ z = 0 ∧ φ (a * z) = c) = Fintype.card F / 4 := by
  obtain ⟨v, hv0, hva⟩ := exists_ker_mul_eq_one hw ha0 ha1
  let K := (univ : Finset F).filter fun z ↦ φ z = 0
  have hrew : (univ : Finset F).filter (fun z ↦ φ z = 0 ∧ φ (a * z) = c) =
      K.filter fun z ↦ φ (a * z) = c := by ext z; simp [K]
  rw [hrew]
  have hpart := card_filter_add_card_filter_not (s := K) (fun z : F ↦ φ (a * z) = c)
  have hbij : #(K.filter fun z ↦ φ (a * z) = c) = #(K.filter fun z ↦ ¬ φ (a * z) = c) := by
    refine card_bij (fun z _ ↦ z + v) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro z hz; simp only [K, mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨by rw [map_add, hz.1, hv0, add_zero], ?_⟩
      rw [mul_add, map_add, hz.2, hva]; exact (by decide : ∀ x : ZMod 2, x + 1 ≠ x) c
    · intro y hy; simp only [K, mem_filter, mem_univ, true_and] at hy
      refine ⟨y + v, ?_, by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
      simp only [K, mem_filter, mem_univ, true_and, map_add, hy.1, hv0, add_zero, mul_add, hva,
        true_and]
      exact (by decide : ∀ b d : ZMod 2, b ≠ d → b + 1 = d) _ c hy.2
  have hK := card_filter_ker_mul_two hw
  change 2 * #K = Fintype.card F at hK; omega

omit [DecidableEq F] [DecidableEq (TruncatedWittVector 2 2 F)] in
private lemma card_four_div_or_eq_two {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1) :
    Fintype.card F = 2 ∨ 4 * (Fintype.card F / 4) = Fintype.card F := by
  by_cases h : ∃ a : F, a ≠ 0 ∧ a ≠ 1
  · rcases h with ⟨a, ha0, ha1⟩
    have h0 := card_filter_ker_and_mul_eq hw ha0 ha1 0
    have h1 := card_filter_ker_and_mul_eq hw ha0 ha1 1
    let K := (univ : Finset F).filter fun z ↦ φ z = 0
    have hpart := card_filter_add_card_filter_not (s := K) (fun z : F ↦ φ (a * z) = 0)
    have heq0 : K.filter (fun z ↦ φ (a * z) = 0) =
        (univ : Finset F).filter fun z ↦ φ z = 0 ∧ φ (a * z) = 0 := by ext z; simp [K]
    have heq1 : K.filter (fun z ↦ ¬ φ (a * z) = 0) =
        (univ : Finset F).filter fun z ↦ φ z = 0 ∧ φ (a * z) = 1 := by
      ext z
      simp only [K, mem_filter, mem_univ, true_and,
        (by decide : ∀ b : ZMod 2, ¬ b = 0 ↔ b = 1)]
    rw [heq0, heq1, h0, h1] at hpart
    have hK := card_filter_ker_mul_two hw; change 2 * #K = Fintype.card F at hK; right; omega
  · classical
    push Not at h
    have hle : Fintype.card F ≤ 2 :=
      Fintype.card_le_of_injective (fun x : F ↦ decide (x = 1)) fun x y hxy ↦ by
        rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
        · rfl
        · simp [h y hy0] at hxy
        · simp [h x hx0] at hxy
        · rw [h x hx0, h y hy0]
    have hK := card_filter_ker_mul_two hw
    have hpos : 0 < #((univ : Finset F).filter fun z ↦ φ z = 0) :=
      card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, map_zero φ⟩⟩
    left; omega

private lemma card_galoisRingCosetFinset {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1)
    (x : F) {u : F} (hu : u ≠ 0) :
    #(galoisRingCosetFinset φ w x u) = Fintype.card F / 2 := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  unfold galoisRingCosetFinset
  rw [card_image_of_injective]
  · have hK := card_filter_ker_mul_two hw; omega
  · intro z₁ z₂ h
    exact mul_left_cancel₀ hu2 (galoisRingTwoMul_injective (add_left_cancel (Prod.ext_iff.mp h).1))

private lemma disjoint_galoisRingCosetFinset (φ : F →+ ZMod 2) (w : F) {x : F} (hx : x ≠ 0)
    {u₁ u₂ : F} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hne : u₁ ≠ u₂) :
    Disjoint (galoisRingCosetFinset φ w x u₁) (galoisRingCosetFinset φ w x u₂) :=
  disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <| inv_injective <| mul_left_cancel₀ (pow_ne_zero 2 hx) <|
    add_left_cancel (((mem_galoisRingCosetFinset_coords_iff φ w x hu₁ p).mp hp₁).2.1.symm.trans
      ((mem_galoisRingCosetFinset_coords_iff φ w x hu₂ p).mp hp₂).2.1)

private lemma snd_of_mem_galoisRingFiberFinset {φ : F →+ ZMod 2} {w x : F}
    {p : TruncatedWittVector 2 2 F × F} (hp : p ∈ galoisRingFiberFinset φ w x) : p.2 = x := by
  simp only [galoisRingFiberFinset, mem_biUnion, mem_erase, mem_univ, and_true] at hp
  rcases hp with ⟨u, hu, hpu⟩
  exact ((mem_galoisRingCosetFinset_coords_iff φ w x hu p).mp hpu).1

/-- Cardinality of `galoisRingDennistonFinset φ w`: `#D = (|F| - 1) ^ 2 * (|F| / 2)`. -/
theorem card_galoisRingDennistonFinset {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1) :
    #(galoisRingDennistonFinset φ w) = (Fintype.card F - 1) ^ 2 * (Fintype.card F / 2) := by
  have hfib : ∀ x : F, x ≠ 0 →
      #(galoisRingFiberFinset φ w x) = (Fintype.card F - 1) * (Fintype.card F / 2) := fun x hx ↦ by
    unfold galoisRingFiberFinset
    rw [card_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦
        disjoint_galoisRingCosetFinset φ w hx (ne_of_mem_erase hu₁) (ne_of_mem_erase hu₂) hne,
      sum_congr rfl fun u hu ↦ card_galoisRingCosetFinset hw x (ne_of_mem_erase hu),
      sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul]
  unfold galoisRingDennistonFinset
  rw [card_biUnion fun x₁ _ x₂ _ hne ↦ disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((snd_of_mem_galoisRingFiberFinset hp₁).symm.trans
        (snd_of_mem_galoisRingFiberFinset hp₂)),
    sum_congr rfl fun x hx ↦ hfib x (ne_of_mem_erase hx),
    sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul]; ring

private lemma mem_galoisRingDennistonFinset_iff_mem_fiber (φ : F →+ ZMod 2) (w : F)
    (p : TruncatedWittVector 2 2 F × F) :
    p ∈ galoisRingDennistonFinset φ w ↔ p.2 ≠ 0 ∧ p ∈ galoisRingFiberFinset φ w p.2 := by
  simp only [galoisRingDennistonFinset, mem_biUnion, mem_erase, mem_univ, and_true]
  exact ⟨fun ⟨x, hx, hpx⟩ ↦ by
      have hsnd := snd_of_mem_galoisRingFiberFinset hpx; subst hsnd; exact ⟨hx, hpx⟩,
    fun ⟨hp2, hp⟩ ↦ ⟨p.2, hp2, hp⟩⟩

private lemma mem_galoisRingFiberFinset_iff_mem_coset (φ : F →+ ZMod 2) (w : F) {x : F}
    (hx : x ≠ 0) (p : TruncatedWittVector 2 2 F × F) :
    p ∈ galoisRingFiberFinset φ w x ↔
      p.1.coeff 0 + x ≠ 0 ∧
        p ∈ galoisRingCosetFinset φ w x (x ^ 2 * (p.1.coeff 0 + x)⁻¹) := by
  simp only [galoisRingFiberFinset, mem_biUnion, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨u, hu, hpu⟩
    have hx0 := ((mem_galoisRingCosetFinset_coords_iff φ w x hu p).mp hpu).2.1
    have hsum : p.1.coeff 0 + x = x ^ 2 * u⁻¹ := by
      rw [hx0]; calc
        x + x ^ 2 * u⁻¹ + x = (x + x) + x ^ 2 * u⁻¹ := by ring
        _ = x ^ 2 * u⁻¹ := by rw [CharTwo.add_self_eq_zero, zero_add]
    have hne : p.1.coeff 0 + x ≠ 0 :=
      hsum ▸ mul_ne_zero (pow_ne_zero 2 hx) (inv_ne_zero hu)
    have hu_eq : x ^ 2 * (p.1.coeff 0 + x)⁻¹ = u := by
      rw [hsum, mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx)]
    rw [hu_eq]; exact ⟨hne, hpu⟩
  · rintro ⟨hne, hpu⟩
    exact ⟨x ^ 2 * (p.1.coeff 0 + x)⁻¹, mul_ne_zero (pow_ne_zero 2 hx) (inv_ne_zero hne), hpu⟩

omit [Fintype F] [DecidableEq F] [DecidableEq (TruncatedWittVector 2 2 F)] in
/-- Key Davis–Xiang center-difference identity in Witt coordinates (zero square roots):
`φ (u⁻² * ((c(x₁, u) - g.1).1 + c(x₁ + g.2, u).1)) = φ (u⁻² * (g.1.1 + c(g.2, u).1)) + 1`. -/
private lemma map_center_diff_eq_add_one {φ : F →+ ZMod 2} (hφ : ∀ z : F, φ (z ^ 2) = φ z)
    {w : F} (hw : φ w = 1) (x₁ : F) (g : TruncatedWittVector 2 2 F × F) {u : F} (hu : u ≠ 0)
    (hc0 : (galoisRingCosetCenter w x₁ u - galoisRingCosetCenter w (x₁ + g.2) u).coeff 0 =
      g.1.coeff 0) :
    φ ((u ^ 2)⁻¹ * ((galoisRingCosetCenter w x₁ u - g.1).coeff 1 +
        (galoisRingCosetCenter w (x₁ + g.2) u).coeff 1)) =
      φ ((u ^ 2)⁻¹ * (g.1.coeff 1 + (galoisRingCosetCenter w g.2 u).coeff 1)) + 1 := by
  let x₂ := x₁ + g.2
  let c₁ := galoisRingCosetCenter w x₁ u
  let c₂ := galoisRingCosetCenter w x₂ u
  let cg := galoisRingCosetCenter w g.2 u
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hc1g_x0 : (c₁ - g.1).coeff 0 = c₂.coeff 0 := by
    rw [coeff_zero_sub_two, ← hc0, coeff_zero_sub_two]; linear_combination c₁.coeff 0 * h2
  have hx1_swap : (c₁ - g.1).coeff 1 + c₂.coeff 1 = g.1.coeff 1 + (c₁ - c₂).coeff 1 := by
    have hsub1 : ∀ r s : TruncatedWittVector 2 2 F, r.coeff 0 = s.coeff 0 →
        (r - s).coeff 1 = r.coeff 1 + s.coeff 1 := fun r s hrs ↦ by
      rw [coeff_one_sub_two, hrs, ← sq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [← hsub1 (c₁ - g.1) c₂ hc1g_x0, sub_right_comm c₁ g.1 c₂, hsub1 (c₁ - c₂) g.1 hc0, add_comm]
  have hcenter :
      (u ^ 2)⁻¹ * ((c₁ - c₂).coeff 1 + cg.coeff 1) =
        w ^ 2 + (x₁ * g.2 * (u ^ 2)⁻¹ + (x₁ * g.2 * (u ^ 2)⁻¹) ^ 2) +
          (g.2 ^ 2 * (u ^ 2)⁻¹ + (g.2 ^ 2 * (u ^ 2)⁻¹) ^ 2) := by
    have hc₁₀ : c₁.coeff 0 = x₁ + x₁ ^ 2 * u⁻¹ := coeff_zero_galoisRingCosetCenter w x₁ u
    have hc₂₀ : c₂.coeff 0 = x₂ + x₂ ^ 2 * u⁻¹ := coeff_zero_galoisRingCosetCenter w x₂ u
    have hc₁₁ : c₁.coeff 1 = x₁ ^ 3 * u⁻¹ + (x₁ * (1 + w) + u * w) ^ 2 :=
      coeff_one_galoisRingCosetCenter w x₁ u
    have hc₂₁ : c₂.coeff 1 = x₂ ^ 3 * u⁻¹ + (x₂ * (1 + w) + u * w) ^ 2 :=
      coeff_one_galoisRingCosetCenter w x₂ u
    have hcg₁ : cg.coeff 1 = g.2 ^ 3 * u⁻¹ + (g.2 * (1 + w) + u * w) ^ 2 :=
      coeff_one_galoisRingCosetCenter w g.2 u
    rw [coeff_one_sub_two, hc₁₀, hc₂₀, hc₁₁, hc₂₁, hcg₁]; dsimp [x₂]
    field_simp [hu]; simp only [CharTwo.add_sq, mul_add, add_mul]
    linear_combination
      (x₁ ^ 4 + x₁ ^ 3 * g.2 + x₁ * g.2 ^ 3 + x₁ ^ 3 * u + x₁ ^ 2 * g.2 * u +
        x₁ * g.2 ^ 2 * u + g.2 ^ 3 * u + x₁ ^ 2 * u ^ 2 + x₁ * g.2 * u ^ 2 +
        g.2 ^ 2 * u ^ 2 + x₁ ^ 2 * w * u ^ 2 + g.2 ^ 2 * w * u ^ 2 +
        x₁ * g.2 * w ^ 2 * u ^ 2 + x₁ * w * u ^ 3 + g.2 * w * u ^ 3 +
        x₁ ^ 2 * g.2 * u ^ 3 + x₁ * g.2 ^ 2 * u ^ 3 + x₁ ^ 2 * g.2 ^ 2) * h2 +
      (u * x₁ * g.2 ^ 2 + u * x₁ ^ 2 * g.2 * 2 + u * x₁ ^ 3 - u ^ 2 * x₁ * w ^ 2 * g.2 -
        u ^ 2 * x₁ * g.2 + u ^ 2 * x₁ ^ 2 - u ^ 2 * x₁ ^ 2 * w + u ^ 2 * x₁ ^ 2 * w ^ 2 -
        u ^ 2 * w * g.2 ^ 2 + u ^ 2 * w ^ 2 * g.2 ^ 2 - u ^ 3 * x₁ * w -
        u ^ 3 * x₁ * g.2 ^ 2 - u ^ 3 * x₁ ^ 2 * g.2 - u ^ 3 * w * g.2 + u ^ 4 * w ^ 2 -
        x₁ * g.2 ^ 3) * h2
  have hdecomp : (u ^ 2)⁻¹ * ((c₁ - g.1).coeff 1 + c₂.coeff 1) =
      (u ^ 2)⁻¹ * (g.1.coeff 1 + cg.coeff 1) + (u ^ 2)⁻¹ * ((c₁ - c₂).coeff 1 + cg.coeff 1) := by
    rw [hx1_swap]; linear_combination -(u ^ 2)⁻¹ * cg.coeff 1 * h2
  rw [hdecomp, hcenter, map_add, map_add, map_add, hφ w, hw,
    map_add_sq_eq_zero_of_frob hφ, map_add_sq_eq_zero_of_frob hφ, add_zero, add_zero]

private lemma card_coset_filter_sub_mem (φ : F →+ ZMod 2) (w x₁ : F)
    {u₁ : F} (hu₁ : u₁ ≠ 0) (x₂ : F) {u₂ : F} (hu₂ : u₂ ≠ 0)
    (g : TruncatedWittVector 2 2 F × F) (hsnd : x₁ + g.2 = x₂)
    (hx0 : x₁ + x₁ ^ 2 * u₁⁻¹ + g.1.coeff 0 = x₂ + x₂ ^ 2 * u₂⁻¹) :
    #((galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
        p₁ - g ∈ galoisRingCosetFinset φ w x₂ u₂) =
      #((univ : Finset F).filter fun z ↦
        φ z = 0 ∧ φ ((u₂ ^ 2)⁻¹ * u₁ ^ 2 * z) =
          φ ((u₂ ^ 2)⁻¹ * ((galoisRingCosetCenter w x₁ u₁ - g.1).coeff 1 +
            (galoisRingCosetCenter w x₂ u₂).coeff 1))) := by
  have hu₁2 : u₁ ^ 2 ≠ 0 := pow_ne_zero 2 hu₁
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let c₁ := galoisRingCosetCenter w x₁ u₁
  let c₂ := galoisRingCosetCenter w x₂ u₂
  let y₀ := (c₁ - g.1).coeff 1 + c₂.coeff 1
  refine card_bij (fun p₁ _ ↦ (u₁ ^ 2)⁻¹ * (p₁.1.coeff 1 + c₁.coeff 1)) ?_ ?_ ?_
  · intro p₁ hp₁; rw [mem_filter] at hp₁ ⊢
    obtain ⟨-, hp₁_x0, hp₁_φ⟩ := (mem_galoisRingCosetFinset_coords_iff φ w x₁ hu₁ p₁).mp hp₁.1
    obtain ⟨-, -, hp₂_φ⟩ :=
      (mem_galoisRingCosetFinset_coords_iff φ w x₂ hu₂ (p₁ - g)).mp hp₁.2
    refine ⟨mem_univ _, hp₁_φ, ?_⟩
    let z := (u₁ ^ 2)⁻¹ * (p₁.1.coeff 1 + c₁.coeff 1)
    have hp₁_eq : p₁.1 = c₁ + galoisRingTwoMul (u₁ ^ 2 * z) := by
      ext i; fin_cases i
      · change p₁.1.coeff 0 = (c₁ + galoisRingTwoMul (u₁ ^ 2 * z)).coeff 0
        rw [coeff_zero_add_two, coeff_zero_galoisRingCosetCenter, coeff_zero_galoisRingTwoMul,
          add_zero, hp₁_x0]
      · change p₁.1.coeff 1 = (c₁ + galoisRingTwoMul (u₁ ^ 2 * z)).coeff 1
        rw [coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
          mul_zero, add_zero, mul_inv_cancel_left₀ hu₁2]
        linear_combination -c₁.coeff 1 * h2
    have hsub_x1 : (p₁ - g).1.coeff 1 = (c₁ - g.1).coeff 1 + u₁ ^ 2 * z := by
      change (p₁.1 - g.1).coeff 1 = _
      have h1 : p₁.1 - g.1 = (c₁ - g.1) + galoisRingTwoMul (u₁ ^ 2 * z) := by
        rw [hp₁_eq, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
      rw [h1, coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
        mul_zero, add_zero]
    have hsplit : (u₂ ^ 2)⁻¹ * ((p₁ - g).1.coeff 1 + c₂.coeff 1) =
        (u₂ ^ 2)⁻¹ * u₁ ^ 2 * z + (u₂ ^ 2)⁻¹ * y₀ := by rw [hsub_x1]; dsimp [y₀]; ring
    rw [hsplit, map_add, CharTwo.add_eq_zero] at hp₂_φ; exact hp₂_φ
  · intro a ha b hb hab; rw [mem_filter] at ha hb
    obtain ⟨ha_snd, ha_x0, -⟩ := (mem_galoisRingCosetFinset_coords_iff φ w x₁ hu₁ a).mp ha.1
    obtain ⟨hb_snd, hb_x0, -⟩ := (mem_galoisRingCosetFinset_coords_iff φ w x₁ hu₁ b).mp hb.1
    have hx1 : a.1.coeff 1 = b.1.coeff 1 :=
      add_right_cancel (mul_left_cancel₀ (inv_ne_zero hu₁2) hab)
    refine Prod.ext (TruncatedWittVector.ext fun i ↦ ?_) (ha_snd.trans hb_snd.symm)
    fin_cases i
    · exact ha_x0.trans hb_x0.symm
    · exact hx1
  · intro z hz; rw [mem_filter] at hz
    let p₁ : TruncatedWittVector 2 2 F × F := (c₁ + galoisRingTwoMul (u₁ ^ 2 * z), x₁)
    have hp₁_mem : p₁ ∈ galoisRingCosetFinset φ w x₁ u₁ := by
      simp only [galoisRingCosetFinset, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨z, hz.2.1, rfl⟩
    have hp₁_x1 : (u₁ ^ 2)⁻¹ * (p₁.1.coeff 1 + c₁.coeff 1) = z := by
      dsimp only [p₁]
      rw [coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
        mul_zero, add_zero]
      have hcancel : c₁.coeff 1 + u₁ ^ 2 * z + c₁.coeff 1 = u₁ ^ 2 * z := by
        linear_combination c₁.coeff 1 * h2
      rw [hcancel, inv_mul_cancel_left₀ hu₁2]
    refine ⟨p₁, mem_filter.mpr ⟨hp₁_mem, ?_⟩, hp₁_x1⟩
    rw [mem_galoisRingCosetFinset_coords_iff φ w x₂ hu₂]
    have hsub_x1 : (p₁ - g).1.coeff 1 = (c₁ - g.1).coeff 1 + u₁ ^ 2 * z := by
      change (p₁.1 - g.1).coeff 1 = _
      have h1 : p₁.1 - g.1 = (c₁ - g.1) + galoisRingTwoMul (u₁ ^ 2 * z) := by
        dsimp only [p₁]; rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
      rw [h1, coeff_one_add_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
        mul_zero, add_zero]
    refine ⟨by change x₁ - g.2 = x₂; rw [CharTwo.sub_eq_add, hsnd], ?_, ?_⟩
    · change (p₁.1 - g.1).coeff 0 = x₂ + x₂ ^ 2 * u₂⁻¹
      rw [coeff_zero_sub_two]; dsimp only [p₁, c₁]
      rw [coeff_zero_add_two, coeff_zero_galoisRingCosetCenter, coeff_zero_galoisRingTwoMul,
        add_zero, hx0]
    · have hsplit : (u₂ ^ 2)⁻¹ * ((p₁ - g).1.coeff 1 + c₂.coeff 1) =
          (u₂ ^ 2)⁻¹ * u₁ ^ 2 * z + (u₂ ^ 2)⁻¹ * y₀ := by rw [hsub_x1]; dsimp [y₀]; ring
      rw [hsplit, map_add, hz.2.2, CharTwo.add_self_eq_zero]

private lemma card_coset_filter_sub_mem_of_ne {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1)
    (x₁ : F) {u₁ : F} (hu₁ : u₁ ≠ 0) (x₂ : F) {u₂ : F} (hu₂ : u₂ ≠ 0) (hne : u₁ ≠ u₂)
    (g : TruncatedWittVector 2 2 F × F) (hsnd : x₁ + g.2 = x₂)
    (hx0 : x₁ + x₁ ^ 2 * u₁⁻¹ + g.1.coeff 0 = x₂ + x₂ ^ 2 * u₂⁻¹) :
    #((galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
        p₁ - g ∈ galoisRingCosetFinset φ w x₂ u₂) = Fintype.card F / 4 := by
  rw [card_coset_filter_sub_mem φ w x₁ hu₁ x₂ hu₂ g hsnd hx0]
  have ha0 : (u₂ ^ 2)⁻¹ * u₁ ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hu₂)) (pow_ne_zero 2 hu₁)
  have ha1 : (u₂ ^ 2)⁻¹ * u₁ ^ 2 ≠ 1 := fun h1 ↦ by
    have hsq : u₁ ^ 2 = u₂ ^ 2 := ((inv_mul_eq_one₀ (pow_ne_zero 2 hu₂)).mp h1).symm
    have hadd : (u₁ + u₂) ^ 2 = 0 := by rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
    exact hne (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hadd))
  exact card_filter_ker_and_mul_eq hw ha0 ha1 _

private lemma card_coset_filter_sub_mem_self {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1)
    (x₁ x₂ : F) {u : F} (hu : u ≠ 0) (g : TruncatedWittVector 2 2 F × F)
    (hsnd : x₁ + g.2 = x₂) (hx0 : x₁ + x₁ ^ 2 * u⁻¹ + g.1.coeff 0 = x₂ + x₂ ^ 2 * u⁻¹) :
    #((galoisRingCosetFinset φ w x₁ u).filter fun p₁ ↦
        p₁ - g ∈ galoisRingCosetFinset φ w x₂ u) =
      if φ ((u ^ 2)⁻¹ * ((galoisRingCosetCenter w x₁ u - g.1).coeff 1 +
          (galoisRingCosetCenter w x₂ u).coeff 1)) = 0 then Fintype.card F / 2 else 0 := by
  rw [card_coset_filter_sub_mem φ w x₁ hu x₂ hu g hsnd hx0,
    inv_mul_cancel₀ (pow_ne_zero 2 hu)]
  simp only [one_mul]
  split_ifs with hφ'
  · have hrew : (univ : Finset F).filter (fun z ↦ φ z = 0 ∧ φ z =
        φ ((u ^ 2)⁻¹ * ((galoisRingCosetCenter w x₁ u - g.1).coeff 1 +
          (galoisRingCosetCenter w x₂ u).coeff 1))) =
        (univ : Finset F).filter fun z ↦ φ z = 0 := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans hφ'.symm⟩⟩
    rw [hrew]; have hK := card_filter_ker_mul_two hw; omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro z _ ⟨hz0, hzeq⟩; exact hφ' (hzeq.symm.trans hz0)

private lemma filter_coset_sub_denniston_eq_empty (φ : F →+ ZMod 2) (w x₁ : F)
    {u₁ : F} (hu₁ : u₁ ≠ 0) (g : TruncatedWittVector 2 2 F × F)
    (hd : (g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹ = 0) :
    (galoisRingCosetFinset φ w x₁ u₁).filter
        (fun p₁ ↦ p₁ - g ∈ galoisRingDennistonFinset φ w) = ∅ := by
  rw [filter_eq_empty_iff]
  intro p₁ hp₁ hmem
  obtain ⟨hp₁_snd, hp₁_x0, -⟩ := (mem_galoisRingCosetFinset_coords_iff φ w x₁ hu₁ p₁).mp hp₁
  obtain ⟨hgsnd, hgfib⟩ := (mem_galoisRingDennistonFinset_iff_mem_fiber φ w (p₁ - g)).mp hmem
  obtain ⟨hne, -⟩ := (mem_galoisRingFiberFinset_iff_mem_coset φ w hgsnd (p₁ - g)).mp hgfib
  apply hne; change (p₁.1 - g.1).coeff 0 + (p₁.2 - g.2) = 0
  rw [coeff_zero_sub_two, CharTwo.sub_eq_add, hp₁_x0, hp₁_snd]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination hd + x₁ * h2

private lemma filter_coset_sub_denniston_eq_coset (φ : F →+ ZMod 2) (w x₁ : F)
    {u₁ : F} (hu₁ : u₁ ≠ 0) (g : TruncatedWittVector 2 2 F × F) (hx₂ : x₁ + g.2 ≠ 0)
    (hd : (g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹ ≠ 0) :
    (galoisRingCosetFinset φ w x₁ u₁).filter
        (fun p₁ ↦ p₁ - g ∈ galoisRingDennistonFinset φ w) =
      (galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
        p₁ - g ∈ galoisRingCosetFinset φ w (x₁ + g.2)
          ((x₁ + g.2) ^ 2 * ((g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹)⁻¹) := by
  refine filter_congr fun p₁ hp₁ ↦ ?_
  obtain ⟨hp₁_snd, hp₁_x0, -⟩ :=
    (mem_galoisRingCosetFinset_coords_iff φ w x₁ hu₁ p₁).mp hp₁
  have hsnd : (p₁ - g).2 = x₁ + g.2 := by
    change p₁.2 - g.2 = x₁ + g.2; rw [CharTwo.sub_eq_add, hp₁_snd]
  have hx0_sum :
      (p₁ - g).1.coeff 0 + (x₁ + g.2) = (g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹ := by
    change (p₁.1 - g.1).coeff 0 + (x₁ + g.2) = _
    rw [coeff_zero_sub_two, hp₁_x0]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2; linear_combination x₁ * h2
  rw [mem_galoisRingDennistonFinset_iff_mem_fiber, hsnd,
    mem_galoisRingFiberFinset_iff_mem_coset φ w hx₂, hx0_sum]; simp [hx₂, hd]

private lemma addDiffCount_galoisRingDenniston_eq_sum (φ : F →+ ZMod 2) (w : F)
    (g : TruncatedWittVector 2 2 F × F) :
    addDiffCount (galoisRingDennistonFinset φ w) (galoisRingDennistonFinset φ w) g =
      ∑ x₁ ∈ ((univ : Finset F).erase 0).erase g.2,
        ∑ u₁ ∈ (univ : Finset F).erase 0,
          #((galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
            p₁ - g ∈ galoisRingDennistonFinset φ w) := by
  have h1 : addDiffCount (galoisRingDennistonFinset φ w) (galoisRingDennistonFinset φ w) g =
      #((galoisRingDennistonFinset φ w).filter fun p₁ ↦
        p₁ - g ∈ galoisRingDennistonFinset φ w) := by
    rw [addDiffCount_eq_card_filter_sub]
    refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨p₁, p₂⟩ hp; rw [mem_filter] at hp; obtain ⟨hp12, hsub⟩ := hp
      rw [mem_product] at hp12
      exact mem_filter.mpr ⟨hp12.1, by rw [← hsub, sub_sub_cancel]; exact hp12.2⟩
    · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb (rfl : a₁ = b₁); rw [mem_filter] at ha hb
      exact Prod.ext rfl (by
        have ha'' : a₂ = a₁ - g := by rw [← ha.2]; simp
        have hb'' : b₂ = a₁ - g := by rw [← hb.2]; simp
        exact ha''.trans hb''.symm)
    · intro p₁ hp₁; rw [mem_filter] at hp₁
      exact ⟨(p₁, p₁ - g), mem_filter.mpr ⟨mem_product.mpr hp₁, sub_sub_cancel p₁ g⟩, rfl⟩
  rw [h1]
  have hbi :
      (galoisRingDennistonFinset φ w).filter
          (fun p₁ ↦ p₁ - g ∈ galoisRingDennistonFinset φ w) =
        ((univ : Finset F).erase 0).biUnion fun x ↦
          (galoisRingFiberFinset φ w x).filter
            fun p₁ ↦ p₁ - g ∈ galoisRingDennistonFinset φ w := by
    unfold galoisRingDennistonFinset; rw [filter_biUnion]
  rw [hbi, card_biUnion fun x₁ _ x₂ _ hne ↦ (disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((snd_of_mem_galoisRingFiberFinset hp₁).symm.trans
        (snd_of_mem_galoisRingFiberFinset hp₂))).mono (filter_subset _ _) (filter_subset _ _)]
  have hempty : ∀ p₁ ∈ galoisRingFiberFinset φ w g.2,
      p₁ - g ∉ galoisRingDennistonFinset φ w := fun p₁ hp₁ hmem ↦
    ((mem_galoisRingDennistonFinset_iff_mem_fiber φ w (p₁ - g)).mp hmem).1
      (by change p₁.2 - g.2 = 0; rw [snd_of_mem_galoisRingFiberFinset hp₁, sub_self])
  have herase :
      ∑ x₁ ∈ (univ : Finset F).erase 0,
          #((galoisRingFiberFinset φ w x₁).filter fun p₁ ↦
            p₁ - g ∈ galoisRingDennistonFinset φ w) =
        ∑ x₁ ∈ ((univ : Finset F).erase 0).erase g.2,
          #((galoisRingFiberFinset φ w x₁).filter fun p₁ ↦
            p₁ - g ∈ galoisRingDennistonFinset φ w) := by
    by_cases hg2 : g.2 ∈ (univ : Finset F).erase 0
    · rw [← add_sum_erase _ _ hg2, filter_eq_empty_iff.mpr hempty, card_empty, zero_add]
    · rw [erase_eq_of_notMem hg2]
  rw [herase]
  refine sum_congr rfl fun x₁ hx₁ ↦ ?_
  have hx₁0 : x₁ ≠ 0 := ne_of_mem_erase (mem_erase.mp hx₁).2
  unfold galoisRingFiberFinset
  rw [filter_biUnion, card_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦
    (disjoint_galoisRingCosetFinset φ w hx₁0 (ne_of_mem_erase hu₁)
      (ne_of_mem_erase hu₂) hne).mono (filter_subset _ _) (filter_subset _ _)]

private lemma fiber_sum_of_snd_ne_of_d_ne {φ : F →+ ZMod 2} (hφ : ∀ z : F, φ (z ^ 2) = φ z)
    {w : F} (hw : φ w = 1) {g : TruncatedWittVector 2 2 F × F} (hg2 : g.2 ≠ 0)
    (hd : g.1.coeff 0 + g.2 ≠ 0) {x₁ : F}
    (hx₁ : x₁ ∈ ((univ : Finset F).erase 0).erase g.2) :
    ∑ u₁ ∈ (univ : Finset F).erase 0,
        #((galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
          p₁ - g ∈ galoisRingDennistonFinset φ w) =
      (Fintype.card F - 3) * (Fintype.card F / 4) +
        if g ∈ galoisRingDennistonFinset φ w then 0 else Fintype.card F / 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hx₁g : x₁ ≠ g.2 := (mem_erase.mp hx₁).1
  have hx₁0 : x₁ ≠ 0 := ne_of_mem_erase (mem_erase.mp hx₁).2
  have hx₂ : x₁ + g.2 ≠ 0 := fun h0 ↦ hx₁g (CharTwo.add_eq_zero.mp h0)
  let d := g.1.coeff 0 + g.2
  let u_bad := x₁ ^ 2 * d⁻¹
  let u₀ := g.2 ^ 2 * d⁻¹
  have hu_bad0 : u_bad ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx₁0) (inv_ne_zero hd)
  have hu₀0 : u₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hg2) (inv_ne_zero hd)
  have hu₀_bad : u₀ ≠ u_bad := fun heq ↦ by
    have hsq : (g.2 + x₁) ^ 2 = 0 := by
      rw [CharTwo.add_sq, mul_right_cancel₀ (inv_ne_zero hd) heq, CharTwo.add_self_eq_zero]
    exact hx₁g (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  have hbad_mem : u_bad ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨hu_bad0, mem_univ _⟩
  have hu₀_mem : u₀ ∈ ((univ : Finset F).erase 0).erase u_bad :=
    mem_erase.mpr ⟨hu₀_bad, mem_erase.mpr ⟨hu₀0, mem_univ _⟩⟩
  rw [← add_sum_erase _ _ hbad_mem, ← add_sum_erase _ _ hu₀_mem]
  have hterm_bad : #((galoisRingCosetFinset φ w x₁ u_bad).filter fun p₁ ↦
      p₁ - g ∈ galoisRingDennistonFinset φ w) = 0 := by
    rw [filter_coset_sub_denniston_eq_empty φ w x₁ hu_bad0 g, card_empty]
    dsimp [u_bad, d]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx₁0),
      CharTwo.add_self_eq_zero]
  have hd_u₀ : d + x₁ ^ 2 * u₀⁻¹ = (x₁ + g.2) ^ 2 * u₀⁻¹ := by
    have hdu₀ : d = g.2 ^ 2 * u₀⁻¹ := by
      dsimp [u₀]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hg2)]
    rw [CharTwo.add_sq]; linear_combination hdu₀
  have hd_u₀_ne : d + x₁ ^ 2 * u₀⁻¹ ≠ 0 :=
    hd_u₀ ▸ mul_ne_zero (pow_ne_zero 2 hx₂) (inv_ne_zero hu₀0)
  have hu₂_u₀ : (x₁ + g.2) ^ 2 * (d + x₁ ^ 2 * u₀⁻¹)⁻¹ = u₀ := by
    rw [hd_u₀, mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx₂)]
  have hc0_u₀ : (galoisRingCosetCenter w x₁ u₀ -
      galoisRingCosetCenter w (x₁ + g.2) u₀).coeff 0 = g.1.coeff 0 := by
    rw [coeff_zero_sub_two, coeff_zero_galoisRingCosetCenter, coeff_zero_galoisRingCosetCenter,
      CharTwo.add_sq]
    have hdu₀ : g.2 ^ 2 * u₀⁻¹ = g.1.coeff 0 + g.2 := by
      dsimp [u₀, d]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hg2)]
    linear_combination hdu₀ + (x₁ + x₁ ^ 2 * u₀⁻¹ + g.2) * h2
  have hx0_u₀ :
      x₁ + x₁ ^ 2 * u₀⁻¹ + g.1.coeff 0 = (x₁ + g.2) + (x₁ + g.2) ^ 2 * u₀⁻¹ := by
    rw [← hc0_u₀, coeff_zero_sub_two, coeff_zero_galoisRingCosetCenter,
      coeff_zero_galoisRingCosetCenter]
    linear_combination (x₁ + x₁ ^ 2 * u₀⁻¹) * h2
  have hterm_u₀ : #((galoisRingCosetFinset φ w x₁ u₀).filter fun p₁ ↦
      p₁ - g ∈ galoisRingDennistonFinset φ w) =
      if g ∈ galoisRingDennistonFinset φ w then 0 else Fintype.card F / 2 := by
    rw [filter_coset_sub_denniston_eq_coset φ w x₁ hu₀0 g hx₂ hd_u₀_ne, hu₂_u₀,
      card_coset_filter_sub_mem_self hw x₁ (x₁ + g.2) hu₀0 g rfl hx0_u₀,
      map_center_diff_eq_add_one hφ hw x₁ g hu₀0 hc0_u₀]
    have hg_iff : g ∈ galoisRingDennistonFinset φ w ↔
        φ ((u₀ ^ 2)⁻¹ * (g.1.coeff 1 + (galoisRingCosetCenter w g.2 u₀).coeff 1)) = 0 := by
      rw [mem_galoisRingDennistonFinset_iff_mem_fiber,
        mem_galoisRingFiberFinset_iff_mem_coset φ w hg2]
      change (g.2 ≠ 0 ∧ (g.1.coeff 0 + g.2 ≠ 0 ∧ g ∈ galoisRingCosetFinset φ w g.2 u₀)) ↔ _
      rw [mem_galoisRingCosetFinset_coords_iff φ w g.2 hu₀0]
      have hgx0 : g.1.coeff 0 = g.2 + g.2 ^ 2 * u₀⁻¹ := by
        dsimp [u₀, d]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hg2)]
        linear_combination -g.2 * h2
      exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨hg2, hd, rfl, hgx0, h⟩⟩
    split_ifs with h1 hg hg
    · rw [hg_iff.mp hg, zero_add] at h1; exact (one_ne_zero h1).elim
    · rfl
    · rfl
    · have hne :
          φ ((u₀ ^ 2)⁻¹ * (g.1.coeff 1 + (galoisRingCosetCenter w g.2 u₀).coeff 1)) ≠ 0 :=
        fun h0 ↦ hg (hg_iff.mpr h0)
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
          (φ ((u₀ ^ 2)⁻¹ * (g.1.coeff 1 + (galoisRingCosetCenter w g.2 u₀).coeff 1))) with
        h0 | h1'
      · exact (hne h0).elim
      · exact (h1 (by rw [h1']; decide)).elim
  have hsum_rest :
      ∑ u₁ ∈ (((univ : Finset F).erase 0).erase u_bad).erase u₀,
          #((galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
            p₁ - g ∈ galoisRingDennistonFinset φ w) =
        (Fintype.card F - 3) * (Fintype.card F / 4) := by
    trans ∑ _u₁ ∈ (((univ : Finset F).erase 0).erase u_bad).erase u₀, (Fintype.card F / 4)
    · refine sum_congr rfl fun u₁ hu₁ ↦ ?_
      have hu₁_u₀ : u₁ ≠ u₀ := (mem_erase.mp hu₁).1
      have hu₁_bad : u₁ ≠ u_bad := (mem_erase.mp (mem_erase.mp hu₁).2).1
      have hu₁0 : u₁ ≠ 0 := ne_of_mem_erase (mem_erase.mp (mem_erase.mp hu₁).2).2
      have hd_u₁ : d + x₁ ^ 2 * u₁⁻¹ ≠ 0 := fun h0 ↦ hu₁_bad <| by
        have h1 : x₁ ^ 2 * u₁⁻¹ = d := (CharTwo.add_eq_zero.mp h0).symm
        dsimp [u_bad]; rw [← h1]; field_simp [hu₁0, hd]
      let u₂ := (x₁ + g.2) ^ 2 * (d + x₁ ^ 2 * u₁⁻¹)⁻¹
      have hu₂0 : u₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx₂) (inv_ne_zero hd_u₁)
      have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ hu₁_u₀ <| by
        have h1 : u₁ * (d + x₁ ^ 2 * u₁⁻¹) = (x₁ + g.2) ^ 2 := by
          have := congrArg (· * (d + x₁ ^ 2 * u₁⁻¹)) heq
          dsimp [u₂] at this; exact this.trans (inv_mul_cancel_right₀ hd_u₁ _)
        have h1' : x₁ ^ 2 + u₁ * d = x₁ ^ 2 + g.2 ^ 2 := by
          rw [← CharTwo.add_sq, add_comm, ← h1]; field_simp [hu₁0]
        have h2' : u₁ * d = g.2 ^ 2 := add_left_cancel h1'
        dsimp [u₀]; rw [← h2', mul_inv_cancel_right₀ hd]
      have hx0_u₁ :
          x₁ + x₁ ^ 2 * u₁⁻¹ + g.1.coeff 0 = (x₁ + g.2) + (x₁ + g.2) ^ 2 * u₂⁻¹ := by
        have hu₂_inv : (x₁ + g.2) ^ 2 * u₂⁻¹ = d + x₁ ^ 2 * u₁⁻¹ := by
          dsimp [u₂]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx₂)]
        rw [hu₂_inv]; dsimp [d]; linear_combination -g.2 * h2
      rw [filter_coset_sub_denniston_eq_coset φ w x₁ hu₁0 g hx₂ hd_u₁]
      exact card_coset_filter_sub_mem_of_ne hw x₁ hu₁0 (x₁ + g.2) hu₂0 hu₁₂ g rfl hx0_u₁
    · rw [sum_const, card_erase_of_mem hu₀_mem, card_erase_of_mem hbad_mem,
        card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul]; rfl
  rw [hterm_bad, zero_add, hterm_u₀, hsum_rest, add_comm]

omit [DecidableEq F] [DecidableEq (TruncatedWittVector 2 2 F)] in
private lemma mu_arith_identities {φ : F →+ ZMod 2} {w : F} (hw : φ w = 1) :
    (Fintype.card F - 2) * ((Fintype.card F - 1) * (Fintype.card F / 4)) =
      (Fintype.card F - 1) * (Fintype.card F / 2) * (Fintype.card F / 2 - 1) ∧
    (Fintype.card F - 1) * ((Fintype.card F - 2) * (Fintype.card F / 4)) =
      (Fintype.card F - 1) * (Fintype.card F / 2) * (Fintype.card F / 2 - 1) ∧
    (Fintype.card F - 2) *
        ((Fintype.card F - 3) * (Fintype.card F / 4) + Fintype.card F / 2) =
      (Fintype.card F - 1) * (Fintype.card F / 2) * (Fintype.card F / 2 - 1) := by
  rcases card_four_div_or_eq_two hw with h2 | h4
  · rw [h2]; decide
  · generalize Fintype.card F / 4 = m at h4 ⊢
    rw [← h4]
    rcases m with _ | m
    · exact (Fintype.card_ne_zero (by omega : Fintype.card F = 0)).elim
    · rw [show 4 * (m + 1) / 2 = 2 * m + 2 by omega, show 4 * (m + 1) - 1 = 4 * m + 3 by omega,
        show 4 * (m + 1) - 2 = 4 * m + 2 by omega, show 4 * (m + 1) - 3 = 4 * m + 1 by omega,
        show (2 * m + 2) - 1 = 2 * m + 1 by omega]
      exact ⟨by ring, by ring, by ring⟩

/-- **Davis–Xiang theorem in `(TruncatedWittVector 2 2 F) × F`**:
for any finite field `F` of characteristic `2`, Frobenius-invariant `φ : F →+ ZMod 2`, and `w : F`
with `φ w = 1`, `galoisRingDennistonFinset φ w` is an additive partial difference set with
parameters `(|F| ^ 3, (|F| - 1) ^ 2 * (|F| / 2), (|F| - 2) * ((|F| - 3) * (|F| / 4)),
(|F| - 1) * (|F| / 2) * (|F| / 2 - 1))`. -/
theorem isPartialDifferenceSet_galoisRingDennistonFinset {φ : F →+ ZMod 2}
    (hφ : ∀ z : F, φ (z ^ 2) = φ z) {w : F} (hw : φ w = 1) :
    (galoisRingDennistonFinset φ w).IsPartialDifferenceSet
      (Fintype.card F ^ 3)
      ((Fintype.card F - 1) ^ 2 * (Fintype.card F / 2))
      ((Fintype.card F - 2) * ((Fintype.card F - 3) * (Fintype.card F / 4)))
      ((Fintype.card F - 1) * (Fintype.card F / 2) * (Fintype.card F / 2 - 1)) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  refine ⟨by rw [Fintype.card_prod, card_lengthTwo]; ring,
    card_galoisRingDennistonFinset hw, fun g hg0 ↦ ?_⟩
  constructor
  · intro hg
    obtain ⟨hg2, hgfib⟩ := (mem_galoisRingDennistonFinset_iff_mem_fiber φ w g).mp hg
    obtain ⟨hd, -⟩ := (mem_galoisRingFiberFinset_iff_mem_coset φ w hg2 g).mp hgfib
    rw [addDiffCount_galoisRingDenniston_eq_sum]
    trans ∑ _x₁ ∈ ((univ : Finset F).erase 0).erase g.2,
        ((Fintype.card F - 3) * (Fintype.card F / 4))
    · refine sum_congr rfl fun x₁ hx₁ ↦ ?_
      rw [fiber_sum_of_snd_ne_of_d_ne hφ hw hg2 hd hx₁]; simp [hg]
    · have hg2_mem : g.2 ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨hg2, mem_univ _⟩
      rw [sum_const, card_erase_of_mem hg2_mem, card_erase_of_mem (mem_univ (0 : F)),
        card_univ, smul_eq_mul]; rfl
  · intro hg
    rw [addDiffCount_galoisRingDenniston_eq_sum]
    by_cases hg2 : g.2 = 0
    · rw [hg2, erase_idem]
      by_cases hgx0 : g.1.coeff 0 = 0
      · have hgx1 : g.1.coeff 1 ≠ 0 := fun h1 ↦ hg0 <| Prod.ext
            (TruncatedWittVector.ext fun i ↦ by fin_cases i <;> simp [hgx0, h1]) hg2
        trans ∑ _x₁ ∈ (univ : Finset F).erase (0 : F),
            ((Fintype.card F / 2) * (Fintype.card F / 2 - 1))
        · refine sum_congr rfl fun x₁ hx₁ ↦ ?_
          have hx₁0 : x₁ ≠ 0 := ne_of_mem_erase hx₁
          have hx₂ : x₁ + g.2 ≠ 0 := by rwa [hg2, add_zero]
          have hsum :
              ∑ u₁ ∈ (univ : Finset F).erase (0 : F),
                  #((galoisRingCosetFinset φ w x₁ u₁).filter fun p₁ ↦
                    p₁ - g ∈ galoisRingDennistonFinset φ w) =
                ∑ u₁ ∈ (univ : Finset F).erase (0 : F),
                  if φ ((u₁ ^ 2)⁻¹ * g.1.coeff 1) = 0 then Fintype.card F / 2 else 0 := by
            refine sum_congr rfl fun u₁ hu₁ ↦ ?_
            have hu₁0 : u₁ ≠ 0 := ne_of_mem_erase hu₁
            have hd_u₁ : (g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹ ≠ 0 := by
              rw [hgx0, hg2, add_zero, zero_add]
              exact mul_ne_zero (pow_ne_zero 2 hx₁0) (inv_ne_zero hu₁0)
            have hu₂_eq :
                (x₁ + g.2) ^ 2 * ((g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹)⁻¹ = u₁ := by
              simp only [hgx0, hg2, add_zero, zero_add, mul_inv, inv_inv,
                mul_inv_cancel_left₀ (pow_ne_zero 2 hx₁0)]
            have hx0_u₁ : x₁ + x₁ ^ 2 * u₁⁻¹ + g.1.coeff 0 =
                (x₁ + g.2) + (x₁ + g.2) ^ 2 * u₁⁻¹ := by simp only [hgx0, hg2, add_zero]
            rw [filter_coset_sub_denniston_eq_coset φ w x₁ hu₁0 g hx₂ hd_u₁, hu₂_eq,
              card_coset_filter_sub_mem_self hw x₁ (x₁ + g.2) hu₁0 g rfl hx0_u₁]
            have hcx1 : (galoisRingCosetCenter w x₁ u₁ - g.1).coeff 1 +
                (galoisRingCosetCenter w (x₁ + g.2) u₁).coeff 1 = g.1.coeff 1 := by
              rw [hg2, add_zero, coeff_one_sub_two, hgx0, zero_pow two_ne_zero, mul_zero,
                add_zero, add_zero]
              linear_combination (galoisRingCosetCenter w x₁ u₁).coeff 1 * h2
            rw [hcx1]
          rw [hsum, ← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 1
          have hsq_bij : Function.Bijective (fun u : F ↦ u ^ 2) := by
            have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
            let _ : Algebra (ZMod 2) F := (ZMod.castHom dvd_rfl F).toAlgebra
            simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using
              (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective
          have hbij : #(((univ : Finset F).erase 0).filter fun u₁ ↦
              φ ((u₁ ^ 2)⁻¹ * g.1.coeff 1) = 0) =
              #(((univ : Finset F).filter fun z ↦ φ z = 0).erase 0) := by
            refine card_bij (fun u₁ _ ↦ (u₁ ^ 2)⁻¹ * g.1.coeff 1) ?_ ?_ ?_
            · intro u₁ hu₁; rw [mem_filter, mem_erase] at hu₁
              exact mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hu₁.1.1)) hgx1,
                mem_filter.mpr ⟨mem_univ _, hu₁.2⟩⟩
            · intro a _ b _ hab; exact hsq_bij.1 (inv_injective (mul_right_cancel₀ hgx1 hab))
            · intro z hz; rw [mem_erase, mem_filter] at hz
              obtain ⟨u₁, hu₁⟩ := hsq_bij.2 (g.1.coeff 1 * z⁻¹); dsimp only at hu₁
              have hu₁0 : u₁ ≠ 0 := fun h0 ↦
                mul_ne_zero hgx1 (inv_ne_zero hz.1) (by rw [← hu₁, h0, zero_pow two_ne_zero])
              have hval : (u₁ ^ 2)⁻¹ * g.1.coeff 1 = z := by
                rw [hu₁, mul_inv, inv_inv, mul_comm (g.1.coeff 1)⁻¹,
                  inv_mul_cancel_right₀ hgx1]
              exact ⟨u₁, mem_filter.mpr ⟨mem_erase.mpr ⟨hu₁0, mem_univ _⟩,
                by rw [hval]; exact hz.2.2⟩, hval⟩
          have hK := card_filter_ker_mul_two hw
          have h0K : (0 : F) ∈ (univ : Finset F).filter fun z ↦ φ z = 0 :=
            mem_filter.mpr ⟨mem_univ 0, map_zero φ⟩
          rw [hbij, card_erase_of_mem h0K]; omega
        · rw [sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul, mul_assoc]
      · trans ∑ _x₁ ∈ (univ : Finset F).erase (0 : F),
            ((Fintype.card F - 2) * (Fintype.card F / 4))
        · refine sum_congr rfl fun x₁ hx₁ ↦ ?_
          have hx₁0 : x₁ ≠ 0 := ne_of_mem_erase hx₁
          have hx₂ : x₁ + g.2 ≠ 0 := by rwa [hg2, add_zero]
          have hd : g.1.coeff 0 + g.2 ≠ 0 := by rwa [hg2, add_zero]
          let d := g.1.coeff 0 + g.2
          let u_bad := x₁ ^ 2 * d⁻¹
          have hu_bad0 : u_bad ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx₁0) (inv_ne_zero hd)
          have hbad_mem : u_bad ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨hu_bad0, mem_univ _⟩
          rw [← add_sum_erase _ _ hbad_mem]
          have hterm_bad : #((galoisRingCosetFinset φ w x₁ u_bad).filter fun p₁ ↦
              p₁ - g ∈ galoisRingDennistonFinset φ w) = 0 := by
            rw [filter_coset_sub_denniston_eq_empty φ w x₁ hu_bad0 g, card_empty]
            dsimp [u_bad, d]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx₁0),
              CharTwo.add_self_eq_zero]
          rw [hterm_bad, zero_add]
          trans ∑ _u₁ ∈ ((univ : Finset F).erase 0).erase u_bad, (Fintype.card F / 4)
          · refine sum_congr rfl fun u₁ hu₁ ↦ ?_
            have hu₁_bad : u₁ ≠ u_bad := (mem_erase.mp hu₁).1
            have hu₁0 : u₁ ≠ 0 := ne_of_mem_erase (mem_erase.mp hu₁).2
            have hd_u₁ : d + x₁ ^ 2 * u₁⁻¹ ≠ 0 := fun h0 ↦ hu₁_bad <| by
              have h1 : x₁ ^ 2 * u₁⁻¹ = d := (CharTwo.add_eq_zero.mp h0).symm
              dsimp [u_bad]; rw [← h1]; field_simp [hu₁0, hd]
            let u₂ := (x₁ + g.2) ^ 2 * (d + x₁ ^ 2 * u₁⁻¹)⁻¹
            have hu₂0 : u₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx₂) (inv_ne_zero hd_u₁)
            have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ mul_ne_zero hu₁0 hd <| by
              have h1 : u₁ * (d + x₁ ^ 2 * u₁⁻¹) = x₁ ^ 2 := by
                have := congrArg (· * (d + x₁ ^ 2 * u₁⁻¹)) heq; dsimp [u₂] at this
                rwa [inv_mul_cancel_right₀ hd_u₁, hg2, add_zero] at this
              have h1' : x₁ ^ 2 + u₁ * d = x₁ ^ 2 := by
                rwa [add_comm, mul_add, mul_comm (x₁ ^ 2), mul_inv_cancel_left₀ hu₁0] at h1
              exact add_left_cancel (h1'.trans (add_zero _).symm)
            have hx0_u₁ :
                x₁ + x₁ ^ 2 * u₁⁻¹ + g.1.coeff 0 = (x₁ + g.2) + (x₁ + g.2) ^ 2 * u₂⁻¹ := by
              have hu₂_inv : (x₁ + g.2) ^ 2 * u₂⁻¹ = d + x₁ ^ 2 * u₁⁻¹ := by
                dsimp [u₂]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx₂)]
              rw [hu₂_inv]; dsimp [d]; linear_combination -g.2 * h2
            rw [filter_coset_sub_denniston_eq_coset φ w x₁ hu₁0 g hx₂ hd_u₁]
            exact card_coset_filter_sub_mem_of_ne hw x₁ hu₁0 (x₁ + g.2) hu₂0 hu₁₂ g rfl hx0_u₁
          · rw [sum_const, card_erase_of_mem hbad_mem, card_erase_of_mem (mem_univ (0 : F)),
              card_univ, smul_eq_mul]; rfl
        · rw [sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul]
          exact (mu_arith_identities hw).2.1
    · have hg2_mem : g.2 ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨hg2, mem_univ _⟩
      by_cases hd : g.1.coeff 0 + g.2 = 0
      · trans ∑ _x₁ ∈ ((univ : Finset F).erase 0).erase g.2,
            ((Fintype.card F - 1) * (Fintype.card F / 4))
        · refine sum_congr rfl fun x₁ hx₁ ↦ ?_
          have hx₁g : x₁ ≠ g.2 := (mem_erase.mp hx₁).1
          have hx₁0 : x₁ ≠ 0 := ne_of_mem_erase (mem_erase.mp hx₁).2
          have hx₂ : x₁ + g.2 ≠ 0 := fun h0 ↦ hx₁g (CharTwo.add_eq_zero.mp h0)
          trans ∑ _u₁ ∈ (univ : Finset F).erase (0 : F), (Fintype.card F / 4)
          · refine sum_congr rfl fun u₁ hu₁ ↦ ?_
            have hu₁0 : u₁ ≠ 0 := ne_of_mem_erase hu₁
            have hd_u₁ : (g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹ ≠ 0 := by
              rw [hd, zero_add]; exact mul_ne_zero (pow_ne_zero 2 hx₁0) (inv_ne_zero hu₁0)
            let u₂ := (x₁ + g.2) ^ 2 * ((g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹)⁻¹
            have hu₂0 : u₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx₂) (inv_ne_zero hd_u₁)
            have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ pow_ne_zero 2 hg2 <| by
              have h1 : u₁ * (x₁ ^ 2 * u₁⁻¹) = (x₁ + g.2) ^ 2 := by
                have := congrArg (· * ((g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹)) heq
                dsimp [u₂] at this
                rwa [inv_mul_cancel_right₀ hd_u₁, hd, zero_add] at this
              have hsq : x₁ ^ 2 = x₁ ^ 2 + g.2 ^ 2 := by
                rw [← CharTwo.add_sq, ← h1]; field_simp [hu₁0]
              exact add_left_cancel (hsq.symm.trans (add_zero _).symm)
            have hx0_u₁ :
                x₁ + x₁ ^ 2 * u₁⁻¹ + g.1.coeff 0 = (x₁ + g.2) + (x₁ + g.2) ^ 2 * u₂⁻¹ := by
              have hu₂_inv :
                  (x₁ + g.2) ^ 2 * u₂⁻¹ = (g.1.coeff 0 + g.2) + x₁ ^ 2 * u₁⁻¹ := by
                dsimp [u₂]; rw [mul_inv, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hx₂)]
              rw [hu₂_inv]; linear_combination -g.2 * h2
            rw [filter_coset_sub_denniston_eq_coset φ w x₁ hu₁0 g hx₂ hd_u₁]
            exact card_coset_filter_sub_mem_of_ne hw x₁ hu₁0 (x₁ + g.2) hu₂0 hu₁₂ g rfl hx0_u₁
          · rw [sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul]
        · rw [sum_const, card_erase_of_mem hg2_mem, card_erase_of_mem (mem_univ (0 : F)),
            card_univ, smul_eq_mul]
          exact (mu_arith_identities hw).1
      · trans ∑ _x₁ ∈ ((univ : Finset F).erase 0).erase g.2,
            ((Fintype.card F - 3) * (Fintype.card F / 4) + Fintype.card F / 2)
        · refine sum_congr rfl fun x₁ hx₁ ↦ ?_
          rw [fiber_sum_of_snd_ne_of_d_ne hφ hw hg2 hd hx₁]; simp [hg]
        · rw [sum_const, card_erase_of_mem hg2_mem, card_erase_of_mem (mem_univ (0 : F)),
            card_univ, smul_eq_mul]
          exact (mu_arith_identities hw).2.2

/-- `galoisRingDennistonFinset φ w` is a regular PDS in `(TruncatedWittVector 2 2 F) × F`. -/
theorem isRegularPDS_galoisRingDennistonFinset {φ : F →+ ZMod 2}
    (hφ : ∀ z : F, φ (z ^ 2) = φ z) {w : F} (hw : φ w = 1) :
    (galoisRingDennistonFinset φ w).IsRegularPDS
      (Fintype.card F ^ 3)
      ((Fintype.card F - 1) ^ 2 * (Fintype.card F / 2))
      ((Fintype.card F - 2) * ((Fintype.card F - 3) * (Fintype.card F / 4)))
      ((Fintype.card F - 1) * (Fintype.card F / 2) * (Fintype.card F / 2 - 1)) :=
  ⟨isPartialDifferenceSet_galoisRingDennistonFinset hφ hw,
    fun h0 ↦ ((mem_galoisRingDennistonFinset_iff_mem_fiber φ w 0).mp h0).1 rfl,
    fun p hp ↦ by
      rw [← galoisRingShearAddAut_one p,
        ← map_galoisRingShearAddAut_galoisRingDennistonFinset hφ w 1]
      exact mem_map_of_mem _ hp⟩

/-- `galoisRingDennistonFinset φ w` is a Type II regular PDS in
`(TruncatedWittVector 2 2 F) × F` whenever `4 ≤ Fintype.card F`. -/
theorem isTypeIIPDS_galoisRingDennistonFinset {φ : F →+ ZMod 2}
    (hφ : ∀ z : F, φ (z ^ 2) = φ z) {w : F} (hw : φ w = 1) (hF4 : 4 ≤ Fintype.card F) :
    (galoisRingDennistonFinset φ w).IsTypeIIPDS
      (Fintype.card F ^ 3)
      ((Fintype.card F - 1) ^ 2 * (Fintype.card F / 2))
      ((Fintype.card F - 2) * ((Fintype.card F - 3) * (Fintype.card F / 4)))
      ((Fintype.card F - 1) * (Fintype.card F / 2) * (Fintype.card F / 2 - 1)) := by
  refine ⟨isRegularPDS_galoisRingDennistonFinset hφ hw, ?_⟩
  rcases card_four_div_or_eq_two hw with h2 | h4
  · omega
  · generalize Fintype.card F / 4 = m at h4
    have hm1 : 1 ≤ m := by omega
    have hdisc := isSquare_pdsDiscriminant_denniston (q := Fintype.card F)
      (m := Fintype.card F / 2) (by omega) (by omega)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
    have hq : Fintype.card F = 4 * (n + 1) := h4.symm
    have hq2 : 4 * (n + 1) / 2 = 2 * (n + 1) := by omega
    have hk : ((4 * (n + 1) + 1) * (2 * (n + 1) - 1) + 1) * (4 * (n + 1) - 1) =
        (4 * (n + 1) - 1) ^ 2 * (2 * (n + 1)) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
        show 4 * (n + 1) - 1 = 4 * n + 3 by omega]; ring
    have hlam : (4 * (n + 1) - 2 * (n + 1)) +
        ((4 * (n + 1) + 1) * (2 * (n + 1) - 1) + 1) * (2 * (n + 1) - 2) =
        (4 * (n + 1) - 2) * ((4 * (n + 1) - 3) * (n + 1)) := by
      rw [show 4 * (n + 1) - 2 * (n + 1) = 2 * (n + 1) by omega,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) - 2 = 2 * n by omega,
        show 4 * (n + 1) - 2 = 4 * n + 2 by omega,
        show 4 * (n + 1) - 3 = 4 * n + 1 by omega]; ring
    have hmu : ((4 * (n + 1) + 1) * (2 * (n + 1) - 1) + 1) * (2 * (n + 1) - 1) =
        (4 * (n + 1) - 1) * (2 * (n + 1)) * (2 * (n + 1) - 1) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
        show 4 * (n + 1) - 1 = 4 * n + 3 by omega]; ring
    rw [hq, hq2] at hdisc ⊢
    rwa [hk, hlam, hmu] at hdisc

/-- `galoisRingDennistonFinset φ w` is a Type II regular PDS in
`(TruncatedWittVector 2 2 F) × F` whenever `Fintype.card F = 2 ^ t` with `2 ≤ t`. -/
theorem isTypeIIPDS_galoisRingDennistonFinset_pow_two {φ : F →+ ZMod 2}
    (hφ : ∀ z : F, φ (z ^ 2) = φ z) {w : F} (hw : φ w = 1) {t : ℕ}
    (hF : Fintype.card F = 2 ^ t) (ht : 2 ≤ t) :
    (galoisRingDennistonFinset φ w).IsTypeIIPDS
      (2 ^ (3 * t))
      ((2 ^ (2 * t - 1) - 2 ^ (t - 1)) * (2 ^ t - 1))
      (2 ^ (t - 1) + (2 ^ (2 * t - 1) - 2 ^ (t - 1)) * (2 ^ (t - 1) - 2))
      ((2 ^ (2 * t - 1) - 2 ^ (t - 1)) * (2 ^ (t - 1) - 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, (Nat.sub_add_cancel ht).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ r = n + 1 :=
    ⟨2 ^ r - 1, (Nat.sub_add_cancel (Nat.one_le_pow r 2 (by decide))).symm⟩
  have h_t : 2 ^ (r + 2) = 4 * (n + 1) := by rw [pow_add, hn]; ring
  have h_t1 : 2 ^ (r + 2 - 1) = 2 * (n + 1) := by
    rw [show r + 2 - 1 = r + 1 by omega, pow_add, hn]; ring
  have h_2t1 : 2 ^ (2 * (r + 2) - 1) = 8 * (n + 1) ^ 2 := by
    rw [show 2 * (r + 2) - 1 = r + r + 3 by omega, pow_add, pow_add, hn]; ring
  have hs_sub : 8 * (n + 1) ^ 2 - 2 * (n + 1) = (4 * n + 3) * (2 * (n + 1)) :=
    Nat.sub_eq_of_eq_add (by ring)
  have ht2 := isTypeIIPDS_galoisRingDennistonFinset hφ hw (by rw [hF, h_t]; omega)
  have hv : (2 ^ (r + 2)) ^ 3 = 2 ^ (3 * (r + 2)) := by rw [← pow_mul, mul_comm]
  have hk : (2 ^ (r + 2) - 1) ^ 2 * (2 ^ (r + 2) / 2) =
      (2 ^ (2 * (r + 2) - 1) - 2 ^ (r + 2 - 1)) * (2 ^ (r + 2) - 1) := by
    rw [h_t, h_t1, h_2t1, show 4 * (n + 1) / 2 = 2 * (n + 1) by omega,
      show 4 * (n + 1) - 1 = 4 * n + 3 by omega, hs_sub]; ring
  have hlam : (2 ^ (r + 2) - 2) * ((2 ^ (r + 2) - 3) * (2 ^ (r + 2) / 4)) =
      2 ^ (r + 2 - 1) + (2 ^ (2 * (r + 2) - 1) - 2 ^ (r + 2 - 1)) * (2 ^ (r + 2 - 1) - 2) := by
    rw [h_t, h_t1, h_2t1, show 4 * (n + 1) / 4 = n + 1 by omega,
      show 4 * (n + 1) - 2 = 4 * n + 2 by omega, show 4 * (n + 1) - 3 = 4 * n + 1 by omega,
      show 2 * (n + 1) - 2 = 2 * n by omega, hs_sub]; ring
  have hmu : (2 ^ (r + 2) - 1) * (2 ^ (r + 2) / 2) * (2 ^ (r + 2) / 2 - 1) =
      (2 ^ (2 * (r + 2) - 1) - 2 ^ (r + 2 - 1)) * (2 ^ (r + 2 - 1) - 1) := by
    rw [h_t, h_t1, h_2t1, show 4 * (n + 1) / 2 = 2 * (n + 1) by omega,
      show 4 * (n + 1) - 1 = 4 * n + 3 by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, hs_sub]
  rwa [hF, hv, hk, hlam, hmu] at ht2

end DavisXiangGaloisRing

end Finset
