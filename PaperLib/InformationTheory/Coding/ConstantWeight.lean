module

public import PaperLib.Combinatorics.BlockDesign.Packing
public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Constant-Weight Codes and `t`-Packing Correspondence

This module develops constant-weight codes over finite pointed alphabets, the extremal
constant-weight code cardinalities $A_q(n, d, w)$ and $A(n, d, w) = A_2(n, d, w)$, the
$G$-equivariant binary support bijection `(V → ZMod 2) ≃ Finset V`, and the exact correspondence
between binary constant-weight codes of weight `w` and even minimum distance `2 * δ` (`δ ≤ w`) and
combinatorial `(w - δ + 1)`-`(Fintype.card V, w, 1)`-packings:

1. **Constant-weight codes and extremal cardinalities**:
   `Coding.IsConstantWeightCode`, `Coding.maxConstantWeightCodeCard`, and
   `Coding.binaryMaxConstantWeightCodeCard`, together with heredity under subsets and distance
   relaxation, invariance under coordinate equivalences and zero-preserving Hamming isometries,
   attainment, universal upper bounds on arbitrary finite pointed carriers, comparison with
   `TauCeti.maxPrescribedDistCodeCard`, and transport between `Fin n → Fin 2` and `V → ZMod 2`.
2. **Binary support bijection and coordinate-action equivariance**:
   `Coding.binarySupportEquiv` reusing `PaperLib.InformationTheory.Coding.wordSupport`, its
   Hamming-weight compatibility, and equivariance of `wordSupport`, `binarySupportEquiv`,
   `hammingNorm`, and `hammingDist` under the left coordinate action
   `x ↦ fun i ↦ x (g⁻¹ • i)` of a group `G` acting on `V`.
3. **Weight–distance–intersection identity, `t`-packing equivalence, and Johnson bound**:
   `Coding.hammingDist_add_two_mul_card_inter_wordSupport`,
   `Coding.two_mul_le_hammingDist_iff_card_inter_wordSupport_lt`,
   `Coding.isConstantWeightCode_binary_iff_isTPacking`,
   `Coding.binaryMaxConstantWeightCodeCard_eq_packingNum`, and the resulting binomial and real
   quotient Johnson upper bounds (`Coding.binaryMaxConstantWeightCodeCard_mul_choose_le`,
   `Coding.binaryMaxConstantWeightCodeCard_le_choose_div`).
4. **Concrete positive and negative witnesses**:
   disjoint-pair vs. overlapping-triple constant-weight witnesses on `Fin 4 → ZMod 2` proving
   `binaryMaxConstantWeightCodeCard 4 4 2 = 2`, and the cyclic Fano constant-weight code on
   `ZMod 7 → ZMod 2` from translates of `{0, 1, 3}` proving
   `binaryMaxConstantWeightCodeCard 7 4 3 = 7`.

## Main declarations

* `Coding.IsConstantWeightCode`, `Coding.isConstantWeightCode_def`,
  `Coding.isConstantWeightCode_iff`, `Coding.isConstantWeightCode_empty`,
  `Coding.isConstantWeightCode_singleton`, `Coding.IsConstantWeightCode.subset`,
  `Coding.IsConstantWeightCode.mono_dist`, `Coding.IsConstantWeightCode.image_coordEquiv`,
  `Coding.IsConstantWeightCode.image_hammingIsometry`.
* `Coding.maxConstantWeightCodeCard`, `Coding.maxConstantWeightCodeCard_def`,
  `Coding.binaryMaxConstantWeightCodeCard`,
  `Coding.IsConstantWeightCode.card_le_maxConstantWeightCodeCard_fin`,
  `Coding.IsConstantWeightCode.card_le_maxConstantWeightCodeCard`,
  `Coding.exists_isConstantWeightCode_card_eq`, `Coding.maxConstantWeightCodeCard_eq_iff`,
  `Coding.maxConstantWeightCodeCard_mono_dist`, `Coding.maxConstantWeightCodeCard_mono_alphabet`,
  `Coding.maxConstantWeightCodeCard_le_maxPrescribedDistCodeCard`,
  `Coding.exists_isConstantWeightCode_zmod_card_eq`, `Coding.isConstantWeightCode_zmod_max_iff`.
* `Coding.binarySupportEquiv`, `Coding.binarySupportEquiv_apply`,
  `Coding.binarySupportEquiv_symm_apply`, `Coding.mem_binarySupportEquiv`,
  `Coding.card_binarySupportEquiv`, `Coding.hammingNorm_binarySupportEquiv_symm`,
  `Coding.wordSupport_comp_inv_smul`, `Coding.binarySupportEquiv_comp_inv_smul`,
  `Coding.hammingNorm_comp_inv_smul`, `Coding.hammingDist_comp_inv_smul`.
* `Coding.hammingDist_add_two_mul_card_inter_wordSupport`,
  `Coding.two_mul_le_hammingDist_iff_card_inter_wordSupport_le`,
  `Coding.two_mul_le_hammingDist_iff_card_inter_wordSupport_lt`,
  `Coding.isConstantWeightCode_binary_iff_isTPacking`,
  `Coding.isConstantWeightCode_image_binarySupportEquiv_symm_iff`,
  `Coding.binaryMaxConstantWeightCodeCard_eq_packingNum`,
  `Coding.freeInvariantPackingNum_le_binaryMaxConstantWeightCodeCard`,
  `Coding.binaryMaxConstantWeightCodeCard_mul_choose_le`,
  `Coding.binaryMaxConstantWeightCodeCard_le_choose_div`.
* `Coding.isConstantWeightCode_disjointPairs_fin_four`,
  `Coding.not_isConstantWeightCode_insert_fin_four`,
  `Coding.binaryMaxConstantWeightCodeCard_four_four_two`,
  `Coding.fanoWeightThreeCode`, `Coding.card_fanoWeightThreeCode`,
  `Coding.isConstantWeightCode_fanoWeightThreeCode`,
  `Coding.binaryMaxConstantWeightCodeCard_seven_four_three`.
-/

@[expose] public section

open scoped Pointwise

namespace Coding

open Finset PaperLib.InformationTheory.Coding TauCeti

/-! ### 1. Constant-Weight Codes and Extremal Cardinalities -/

section ConstantWeightDefs

variable {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]

/-- A finite code `C ⊆ ι → α` is a *constant-weight code* of weight `w` and minimum distance `d`
if every codeword in `C` has Hamming weight `w` and distinct codewords in `C` have Hamming distance
at least `d` (`IsPrescribedDistCode (Set.Ici d) C`). -/
def IsConstantWeightCode (w d : ℕ) (C : Finset (ι → α)) : Prop :=
  (∀ x ∈ C, hammingNorm x = w) ∧ IsPrescribedDistCode (Set.Ici d) C

/-- Definitional expansion of `Coding.IsConstantWeightCode`. -/
theorem isConstantWeightCode_def (w d : ℕ) (C : Finset (ι → α)) :
  IsConstantWeightCode w d C =
      ((∀ x ∈ C, hammingNorm x = w) ∧ IsPrescribedDistCode (Set.Ici d) C) :=
  rfl

/-- Characterization of `IsConstantWeightCode w d C` by codeword Hamming weights and pairwise
minimum Hamming distance. -/
@[simp, grind =]
theorem isConstantWeightCode_iff {w d : ℕ} {C : Finset (ι → α)} :
    IsConstantWeightCode w d C ↔
      (∀ x ∈ C, hammingNorm x = w) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  simp [isConstantWeightCode_def]

/-- Every codeword of a constant-weight `(w, d)`-code has Hamming weight `w`. -/
theorem IsConstantWeightCode.hammingNorm_eq {w d : ℕ} {C : Finset (ι → α)}
    (hC : IsConstantWeightCode w d C) {x : ι → α} (hx : x ∈ C) :
    hammingNorm x = w :=
  hC.1 x hx

/-- Every constant-weight `(w, d)`-code is a `(Set.Ici d)`-prescribed-distance code. -/
theorem IsConstantWeightCode.isPrescribedDistCode {w d : ℕ} {C : Finset (ι → α)}
    (hC : IsConstantWeightCode w d C) :
    IsPrescribedDistCode (Set.Ici d) C :=
  hC.2

/-- Distinct codewords in a constant-weight `(w, d)`-code have Hamming distance at least `d`. -/
theorem IsConstantWeightCode.le_hammingDist {w d : ℕ} {C : Finset (ι → α)}
    (hC : IsConstantWeightCode w d C) {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    d ≤ hammingDist x y :=
  (isConstantWeightCode_iff.mp hC).2 x hx y hy hne

/-- The empty code is vacuously a constant-weight `(w, d)`-code for all `w, d : ℕ`. -/
theorem isConstantWeightCode_empty (w d : ℕ) :
    IsConstantWeightCode w d (∅ : Finset (ι → α)) := by
  simp

/-- A singleton code `{x}` is a constant-weight `(w, d)`-code iff `hammingNorm x = w`. -/
@[grind =]
theorem isConstantWeightCode_singleton_iff {w d : ℕ} {x : ι → α} :
    IsConstantWeightCode w d ({x} : Finset (ι → α)) ↔ hammingNorm x = w := by
  simp

/-- Every singleton `{x}` of Hamming weight `w` is a constant-weight `(w, d)`-code. -/
theorem isConstantWeightCode_singleton (d : ℕ) {w : ℕ} {x : ι → α} (hx : hammingNorm x = w) :
    IsConstantWeightCode w d ({x} : Finset (ι → α)) :=
  isConstantWeightCode_singleton_iff.mpr hx

/-- Every subcode of a constant-weight `(w, d)`-code is a constant-weight `(w, d)`-code. -/
theorem IsConstantWeightCode.subset {w d : ℕ} {C₁ C₂ : Finset (ι → α)}
    (hC : IsConstantWeightCode w d C₂) (hsub : C₁ ⊆ C₂) :
    IsConstantWeightCode w d C₁ :=
  ⟨fun _ hx ↦ hC.hammingNorm_eq (hsub hx), hC.isPrescribedDistCode.subset hsub⟩

/-- Relaxing the minimum distance threshold from `d₂` to `d₁ ≤ d₂` preserves
`IsConstantWeightCode`. -/
theorem IsConstantWeightCode.mono_dist {w d₁ d₂ : ℕ} {C : Finset (ι → α)}
    (hC : IsConstantWeightCode w d₂ C) (hd : d₁ ≤ d₂) :
    IsConstantWeightCode w d₁ C :=
  ⟨hC.1, hC.isPrescribedDistCode.mono (Set.Ici_subset_Ici.mpr hd)⟩

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves
`IsConstantWeightCode w d`. -/
theorem IsConstantWeightCode.image_coordEquiv {κ : Type*} [Fintype κ]
    {w d : ℕ} {C : Finset (ι → α)} (hC : IsConstantWeightCode w d C) (e : κ ≃ ι) :
    IsConstantWeightCode w d (C.image fun x ↦ x ∘ e) := by
  refine ⟨?_, hC.isPrescribedDistCode.image_coordEquiv e⟩
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rw [Equiv.hammingNorm_comp e x]
  exact hC.hammingNorm_eq hx

/-- Applying a Hamming isometry `hammingIsometry e σ` whose coordinatewise symbol bijections fix `0`
preserves `IsConstantWeightCode w d`. -/
theorem IsConstantWeightCode.image_hammingIsometry {κ β : Type*}
    [Fintype κ] [Zero β] [DecidableEq β]
    {w d : ℕ} {C : Finset (ι → α)} (hC : IsConstantWeightCode w d C)
    (e : κ ≃ ι) (σ : κ → α ≃ β) (hσ0 : ∀ j, σ j 0 = 0) :
    IsConstantWeightCode w d (C.image (hammingIsometry e σ)) := by
  refine ⟨?_, hC.isPrescribedDistCode.image_hammingIsometry e σ⟩
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rw [hammingNorm_hammingIsometry e σ hσ0 x]
  exact hC.hammingNorm_eq hx

end ConstantWeightDefs

section ExtremalConstantWeight

/-- The extremal cardinality $A_q(n, d, w)$ of a constant-weight code of block length `n`, minimum
distance `d`, and Hamming weight `w` over an alphabet of size `q`, defined as the maximum
cardinality of a constant-weight `(w, d)`-code in `Fin n → Fin q` for `q ≠ 0` (and `0` when
`q = 0`). -/
noncomputable def maxConstantWeightCodeCard (q n d w : ℕ) : ℕ :=
  if hq : q = 0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    by
      classical
      exact (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦ IsConstantWeightCode w d C).sup
        Finset.card

/-- At `q = 0`, `maxConstantWeightCodeCard 0 n d w = 0`. -/
@[simp]
theorem maxConstantWeightCodeCard_zero (n d w : ℕ) :
    maxConstantWeightCodeCard 0 n d w = 0 :=
  rfl

/-- Definitional expansion of `Coding.maxConstantWeightCodeCard` for a nonempty alphabet
(`[NeZero q]`) and any `DecidablePred` instance on `IsConstantWeightCode w d`. -/
theorem maxConstantWeightCodeCard_def (q n d w : ℕ) [NeZero q]
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦ IsConstantWeightCode w d C] :
    maxConstantWeightCodeCard q n d w =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦ IsConstantWeightCode w d C).sup
        Finset.card := by
  rcases ‹NeZero q› with ⟨hq⟩
  unfold maxConstantWeightCodeCard
  rw [dite_eq_right_of_eq_false (eq_false hq)]
  dsimp only
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- The binary extremal constant-weight code cardinality $A(n, d, w) := A_2(n, d, w)$. -/
noncomputable abbrev binaryMaxConstantWeightCodeCard (n d w : ℕ) : ℕ :=
  maxConstantWeightCodeCard 2 n d w

/-- Every constant-weight `(w, d)`-code in `Fin n → Fin q` (`[NeZero q]`) has cardinality at most
`maxConstantWeightCodeCard q n d w`. -/
theorem IsConstantWeightCode.card_le_maxConstantWeightCodeCard_fin {q n d w : ℕ} [NeZero q]
    {C : Finset (Fin n → Fin q)} (hC : IsConstantWeightCode w d C) :
    C.card ≤ maxConstantWeightCodeCard q n d w := by
  classical
  rw [maxConstantWeightCodeCard_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- Every constant-weight `(w, d)`-code in `ι → α` over a finite pointed alphabet `α` with
`Fintype.card ι = n` and `Fintype.card α = q` has cardinality at most
`maxConstantWeightCodeCard q n d w`. -/
theorem IsConstantWeightCode.card_le_maxConstantWeightCodeCard {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α] {q n d w : ℕ}
    {C : Finset (ι → α)} (hC : IsConstantWeightCode w d C)
    (hn : Fintype.card ι = n) (hq : Fintype.card α = q) :
    C.card ≤ maxConstantWeightCodeCard q n d w := by
  have hq0 : q ≠ 0 := by
    rw [← hq]
    exact Fintype.card_ne_zero
  let _ : NeZero q := ⟨hq0⟩
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let σ₀ : α ≃ Fin q := Fintype.equivFinOfCardEq hq
  let σ : α ≃ Fin q := σ₀.trans (Equiv.swap (σ₀ 0) 0)
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_left (σ₀ 0) 0
  let C' : Finset (Fin n → Fin q) := C.image (hammingIsometry e (fun _ ↦ σ))
  have hC' : IsConstantWeightCode w d C' :=
    hC.image_hammingIsometry e (fun _ ↦ σ) (fun _ ↦ hσ0)
  calc
    C.card = C'.card := (card_image_hammingIsometry C e (fun _ ↦ σ)).symm
    _ ≤ maxConstantWeightCodeCard q n d w := hC'.card_le_maxConstantWeightCodeCard_fin

/-- For every `[NeZero q]`, `maxConstantWeightCodeCard q n d w` is attained by some constant-weight
`(w, d)`-code in `Fin n → Fin q`. -/
theorem exists_isConstantWeightCode_card_eq (q n d w : ℕ) [NeZero q] :
    ∃ C : Finset (Fin n → Fin q),
      IsConstantWeightCode w d C ∧ C.card = maxConstantWeightCodeCard q n d w := by
  classical
  let S : Finset (Finset (Fin n → Fin q)) :=
    Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦ IsConstantWeightCode w d C
  have hne : S.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isConstantWeightCode_empty w d⟩⟩
  obtain ⟨C, hCS, hsup⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  refine ⟨C, (Finset.mem_filter.mp hCS).2, ?_⟩
  rw [maxConstantWeightCodeCard_def]
  exact hsup.symm

/-- Extremal characterization of `maxConstantWeightCodeCard q n d w = M` (`[NeZero q]`): attainment
by a constant-weight `(w, d)`-code of size `M` together with the universal upper bound `≤ M`. -/
theorem maxConstantWeightCodeCard_eq_iff (q n d w : ℕ) [NeZero q] (M : ℕ) :
    maxConstantWeightCodeCard q n d w = M ↔
      (∃ C : Finset (Fin n → Fin q), IsConstantWeightCode w d C ∧ C.card = M) ∧
      (∀ C : Finset (Fin n → Fin q), IsConstantWeightCode w d C → C.card ≤ M) := by
  constructor
  · rintro rfl
    exact ⟨exists_isConstantWeightCode_card_eq q n d w,
      fun _ hC ↦ hC.card_le_maxConstantWeightCodeCard_fin⟩
  · rintro ⟨⟨C, hC, hcard⟩, hub⟩
    obtain ⟨C₀, hC₀, hcard₀⟩ := exists_isConstantWeightCode_card_eq q n d w
    exact le_antisymm
      (hcard₀ ▸ hub C₀ hC₀) (hcard ▸ hC.card_le_maxConstantWeightCodeCard_fin)

/-- Lowering the minimum distance threshold from `d₂` to `d₁ ≤ d₂` can only increase or preserve
`maxConstantWeightCodeCard`. -/
theorem maxConstantWeightCodeCard_mono_dist (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (w : ℕ) :
    maxConstantWeightCodeCard q n d₂ w ≤ maxConstantWeightCodeCard q n d₁ w := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · let _ : NeZero q := ⟨hq⟩
    obtain ⟨C, hC, hcard⟩ := exists_isConstantWeightCode_card_eq q n d₂ w
    exact hcard ▸ (hC.mono_dist hd).card_le_maxConstantWeightCodeCard_fin

/-- For `1 ≤ q ≤ r` (`[NeZero q]`), `maxConstantWeightCodeCard q n d w` is monotone in the alphabet
size. -/
theorem maxConstantWeightCodeCard_mono_alphabet {q r : ℕ} [NeZero q] (hqr : q ≤ r)
    (n d w : ℕ) :
    maxConstantWeightCodeCard q n d w ≤ maxConstantWeightCodeCard r n d w := by
  have hr0 : r ≠ 0 := by
    have hq0 : q ≠ 0 := NeZero.ne q
    omega
  let _ : NeZero r := ⟨hr0⟩
  obtain ⟨C, hC, hcard⟩ := exists_isConstantWeightCode_card_eq q n d w
  let C' : Finset (Fin n → Fin r) := C.image fun x i ↦ Fin.castLE hqr (x i)
  have hcast0 : Fin.castLE hqr (0 : Fin q) = (0 : Fin r) := by
    ext
    simp
  have hC' : IsConstantWeightCode w d C' := by
    refine ⟨?_, hC.isPrescribedDistCode.image_symbolInj
      (fun _ ↦ Fin.castLE hqr) (fun _ ↦ Fin.castLE_injective hqr)⟩
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [hammingNorm_comp (fun _ ↦ Fin.castLE hqr)
      (fun _ ↦ Fin.castLE_injective hqr) (fun _ ↦ hcast0), hC.hammingNorm_eq hx]
  have hcard' : C'.card = C.card :=
    Finset.card_image_of_injective C fun x y hxy ↦
      funext fun i ↦ Fin.castLE_injective hqr (congrFun hxy i)
  calc
    maxConstantWeightCodeCard q n d w = C.card := hcard.symm
    _ = C'.card := hcard'.symm
    _ ≤ maxConstantWeightCodeCard r n d w := hC'.card_le_maxConstantWeightCodeCard_fin

/-- Every constant-weight `(w, d)`-code is a `(Set.Ici d)`-distance code, so
`maxConstantWeightCodeCard q n d w ≤ maxPrescribedDistCodeCard q n (Set.Ici d)`. -/
theorem maxConstantWeightCodeCard_le_maxPrescribedDistCodeCard (q n d w : ℕ) :
    maxConstantWeightCodeCard q n d w ≤ maxPrescribedDistCodeCard q n (Set.Ici d) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · let _ : NeZero q := ⟨hq⟩
    obtain ⟨C, hC, hcard⟩ := exists_isConstantWeightCode_card_eq q n d w
    exact hcard ▸ hC.isPrescribedDistCode.card_le_maxPrescribedDistCodeCard_fin

private def finTwoEquivZModTwo : Fin 2 ≃ ZMod 2 where
  toFun a := a.val
  invFun b := ⟨b.val, b.val_lt⟩
  left_inv a := by
    ext
    simp [Nat.mod_eq_of_lt a.isLt]
  right_inv b := by
    simp

/-- For any finite coordinate type `V` with `Fintype.card V = n`, `binaryMaxConstantWeightCodeCard`
is attained by a binary constant-weight `(w, d)`-code in `V → ZMod 2`. -/
theorem exists_isConstantWeightCode_zmod_card_eq {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (d w : ℕ) :
    ∃ C : Finset (V → ZMod 2),
      IsConstantWeightCode w d C ∧ C.card = binaryMaxConstantWeightCodeCard n d w := by
  obtain ⟨C₀, hC₀, hcard₀⟩ := exists_isConstantWeightCode_card_eq 2 n d w
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hσ0 : finTwoEquivZModTwo 0 = 0 := rfl
  refine ⟨C₀.image (hammingIsometry e (fun _ ↦ finTwoEquivZModTwo)),
    hC₀.image_hammingIsometry e (fun _ ↦ finTwoEquivZModTwo) (fun _ ↦ hσ0), ?_⟩
  rw [card_image_hammingIsometry, hcard₀]

/-- Extremal characterization of `binaryMaxConstantWeightCodeCard n d w = M` in terms of binary
constant-weight `(w, d)`-codes in `V → ZMod 2` whenever `Fintype.card V = n`. -/
theorem isConstantWeightCode_zmod_max_iff {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (d w M : ℕ) :
    binaryMaxConstantWeightCodeCard n d w = M ↔
      (∃ C : Finset (V → ZMod 2), IsConstantWeightCode w d C ∧ C.card = M) ∧
      (∀ C : Finset (V → ZMod 2), IsConstantWeightCode w d C → C.card ≤ M) := by
  constructor
  · rintro rfl
    exact ⟨exists_isConstantWeightCode_zmod_card_eq hn d w,
      fun _ hC ↦ hC.card_le_maxConstantWeightCodeCard hn (ZMod.card 2)⟩
  · rintro ⟨⟨C, hC, hcard⟩, hub⟩
    obtain ⟨C₀, hC₀, hcard₀⟩ := exists_isConstantWeightCode_zmod_card_eq hn d w
    exact le_antisymm
      (hcard₀ ▸ hub C₀ hC₀)
      (hcard ▸ hC.card_le_maxConstantWeightCodeCard hn (ZMod.card 2))

end ExtremalConstantWeight

/-! ### 2. Binary Support Bijection and Coordinate-Action Equivariance -/

section BinarySupportEquiv

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- Canonical bijection `(V → ZMod 2) ≃ Finset V` mapping each binary word `x` to its coordinate
support `wordSupport x` and each subset `S ⊆ V` to its `{0, 1}`-indicator word
`fun i ↦ if i ∈ S then 1 else 0`. -/
def binarySupportEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    (V → ZMod 2) ≃ Finset V where
  toFun := wordSupport
  invFun S i := if i ∈ S then 1 else 0
  left_inv x := by
    ext i
    simp only [mem_wordSupport]
    rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
  right_inv S := by
    ext i
    simp only [mem_wordSupport]
    by_cases hi : i ∈ S <;> simp [hi]

/-- Evaluation of `Coding.binarySupportEquiv` as `PaperLib.InformationTheory.Coding.wordSupport`. -/
@[simp, grind =]
theorem binarySupportEquiv_apply (V : Type*) [Fintype V] [DecidableEq V] (x : V → ZMod 2) :
    binarySupportEquiv V x = wordSupport x :=
  rfl

/-- Coordinate evaluation of `(binarySupportEquiv V).symm`. -/
@[simp, grind =]
theorem binarySupportEquiv_symm_apply (V : Type*) [Fintype V] [DecidableEq V]
    (S : Finset V) (i : V) :
    (binarySupportEquiv V).symm S i = if i ∈ S then 1 else 0 :=
  rfl

/-- Coordinate support of the indicator word `(binarySupportEquiv V).symm S` equals `S`. -/
@[simp, grind =]
theorem wordSupport_binarySupportEquiv_symm (V : Type*) [Fintype V] [DecidableEq V]
    (S : Finset V) :
    wordSupport ((binarySupportEquiv V).symm S) = S :=
  (binarySupportEquiv V).apply_symm_apply S

/-- Membership in `binarySupportEquiv V x` coincides with nonvanishing of `x i`. -/
@[grind =]
theorem mem_binarySupportEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ZMod 2} {i : V} :
    i ∈ binarySupportEquiv V x ↔ x i ≠ 0 :=
  mem_wordSupport

/-- The cardinality of `binarySupportEquiv V x` equals `hammingNorm x`. -/
@[simp, grind =]
theorem card_binarySupportEquiv (V : Type*) [Fintype V] [DecidableEq V] (x : V → ZMod 2) :
    #(binarySupportEquiv V x) = hammingNorm x :=
  card_wordSupport x

/-- The Hamming weight of the indicator word `(binarySupportEquiv V).symm S` equals `#S`. -/
@[simp, grind =]
theorem hammingNorm_binarySupportEquiv_symm (V : Type*) [Fintype V] [DecidableEq V]
    (S : Finset V) :
    hammingNorm ((binarySupportEquiv V).symm S) = #S := by
  rw [← card_binarySupportEquiv V ((binarySupportEquiv V).symm S),
    (binarySupportEquiv V).apply_symm_apply]

/-- Coordinate support is `G`-equivariant under the left coordinate action
`x ↦ fun i ↦ x (g⁻¹ • i)`. -/
theorem wordSupport_comp_inv_smul {G V α : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq V] [Zero α] [DecidableEq α] (g : G) (x : V → α) :
    wordSupport (fun i ↦ x (g⁻¹ • i)) = g • wordSupport x := by
  ext i
  simp only [mem_wordSupport, Finset.mem_smul_finset]
  constructor
  · intro hi
    exact ⟨g⁻¹ • i, hi, smul_inv_smul g i⟩
  · rintro ⟨j, hj, rfl⟩
    rwa [inv_smul_smul]

/-- `binarySupportEquiv V` is `G`-equivariant under the left coordinate action
`x ↦ fun i ↦ x (g⁻¹ • i)`. -/
theorem binarySupportEquiv_comp_inv_smul {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq V] (g : G) (x : V → ZMod 2) :
    binarySupportEquiv V (fun i ↦ x (g⁻¹ • i)) = g • binarySupportEquiv V x :=
  wordSupport_comp_inv_smul g x

/-- Precomposing a word with `i ↦ g⁻¹ • i` preserves Hamming weight. -/
theorem hammingNorm_comp_inv_smul {G V α : Type*} [Group G] [MulAction G V]
    [Fintype V] [Zero α] [DecidableEq α] (g : G) (x : V → α) :
    hammingNorm (fun i ↦ x (g⁻¹ • i)) = hammingNorm x :=
  Equiv.hammingNorm_comp (MulAction.toPerm g⁻¹) x

/-- Precomposing words with `i ↦ g⁻¹ • i` preserves Hamming distance. -/
theorem hammingDist_comp_inv_smul {G V α : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq α] (g : G) (x y : V → α) :
    hammingDist (fun i ↦ x (g⁻¹ • i)) (fun i ↦ y (g⁻¹ • i)) = hammingDist x y :=
  Equiv.hammingDist_comp (MulAction.toPerm g⁻¹) x y

end BinarySupportEquiv

/-! ### 3. Weight–Distance–Intersection Identity, `t`-Packing Equivalence, and Johnson Bound -/

section PackingCorrespondence

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b
  decide

/-- **Binary weight–distance–intersection identity**: for binary words `x, y : V → ZMod 2`,
`hammingDist x y + 2 * #(wordSupport x ∩ wordSupport y) = hammingNorm x + hammingNorm y`. -/
theorem hammingDist_add_two_mul_card_inter_wordSupport {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V → ZMod 2) :
    hammingDist x y + 2 * #(wordSupport x ∩ wordSupport y) =
      hammingNorm x + hammingNorm y := by
  have hsub : x - y = x + y := funext fun i ↦ zmod2_sub_eq_add (x i) (y i)
  have hinter : wordSupport x ∩ wordSupport y =
      Finset.univ.filter (fun i ↦ x i ≠ 0 ∧ y i ≠ 0) := by
    ext i
    simp [mem_wordSupport]
  rw [hammingDist_eq_hammingNorm_sub, hsub, hinter]
  exact hammingNorm_add_add_two_mul_card_support_inter x y

/-- For binary words `x, y : V → ZMod 2` of equal Hamming weight `w` and `δ ≤ w`,
`2 * δ ≤ hammingDist x y ↔ #(wordSupport x ∩ wordSupport y) ≤ w - δ`. -/
theorem two_mul_le_hammingDist_iff_card_inter_wordSupport_le {V : Type*}
    [Fintype V] [DecidableEq V] {x y : V → ZMod 2} {w δ : ℕ}
    (hx : hammingNorm x = w) (hy : hammingNorm y = w) (hδ : δ ≤ w) :
    2 * δ ≤ hammingDist x y ↔ #(wordSupport x ∩ wordSupport y) ≤ w - δ := by
  have hident := hammingDist_add_two_mul_card_inter_wordSupport x y
  rw [hx, hy] at hident
  omega

/-- For binary words `x, y : V → ZMod 2` of equal Hamming weight `w` and `δ ≤ w`,
`2 * δ ≤ hammingDist x y ↔ #(wordSupport x ∩ wordSupport y) < w - δ + 1`. -/
theorem two_mul_le_hammingDist_iff_card_inter_wordSupport_lt {V : Type*}
    [Fintype V] [DecidableEq V] {x y : V → ZMod 2} {w δ : ℕ}
    (hx : hammingNorm x = w) (hy : hammingNorm y = w) (hδ : δ ≤ w) :
    2 * δ ≤ hammingDist x y ↔ #(wordSupport x ∩ wordSupport y) < w - δ + 1 := by
  rw [two_mul_le_hammingDist_iff_card_inter_wordSupport_le hx hy hδ]
  omega

/-- **Constant-weight / `t`-packing equivalence**: for `δ ≤ w`, a binary code
`C : Finset (V → ZMod 2)` is a constant-weight `(w, 2 * δ)`-code if and only if its support family
`C.image (binarySupportEquiv V)` is a `(w - δ + 1)`-`(Fintype.card V, w, 1)`-packing on `V`. -/
theorem isConstantWeightCode_binary_iff_isTPacking {V : Type*} [Fintype V] [DecidableEq V]
    {w δ : ℕ} (hδ : δ ≤ w) {C : Finset (V → ZMod 2)} :
    IsConstantWeightCode w (2 * δ) C ↔
      (C.image (binarySupportEquiv V)).IsTPacking (w - δ + 1) (Fintype.card V) w := by
  rw [isConstantWeightCode_iff, Finset.isTPacking_iff_pairwise_inter_card_lt]
  constructor
  · rintro ⟨hwt, hdist⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨x, hx, rfl⟩
      rw [card_binarySupportEquiv]
      exact hwt x hx
    · intro β₁ h₁ β₂ h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg (binarySupportEquiv V) h)
      rw [binarySupportEquiv_apply, binarySupportEquiv_apply]
      exact (two_mul_le_hammingDist_iff_card_inter_wordSupport_lt
        (hwt x hx) (hwt y hy) hδ).mp (hdist x hx y hy hxy)
  · rintro ⟨-, hblock, hpair⟩
    have hwt : ∀ x ∈ C, hammingNorm x = w := fun x hx ↦ by
      rw [← card_binarySupportEquiv V x]
      exact hblock _ (Finset.mem_image_of_mem _ hx)
    refine ⟨hwt, fun x hx y hy hxy ↦ ?_⟩
    have hlt := hpair
      (Finset.mem_image_of_mem (binarySupportEquiv V) hx)
      (Finset.mem_image_of_mem (binarySupportEquiv V) hy)
      ((binarySupportEquiv V).injective.ne hxy)
    rw [binarySupportEquiv_apply, binarySupportEquiv_apply] at hlt
    exact (two_mul_le_hammingDist_iff_card_inter_wordSupport_lt
      (hwt x hx) (hwt y hy) hδ).mpr hlt

/-- Inverse-direction packing correspondence: for `δ ≤ w`, the indicator code
`B.image (binarySupportEquiv V).symm` of a block family `B : Finset (Finset V)` is a
constant-weight `(w, 2 * δ)`-code iff `B` is a `(w - δ + 1)`-`(Fintype.card V, w, 1)`-packing. -/
theorem isConstantWeightCode_image_binarySupportEquiv_symm_iff {V : Type*}
    [Fintype V] [DecidableEq V] {w δ : ℕ} (hδ : δ ≤ w) {B : Finset (Finset V)} :
    IsConstantWeightCode w (2 * δ) (B.image (binarySupportEquiv V).symm) ↔
      B.IsTPacking (w - δ + 1) (Fintype.card V) w := by
  have himg : (B.image (binarySupportEquiv V).symm).image (binarySupportEquiv V) = B := by
    ext S
    simp
  rw [isConstantWeightCode_binary_iff_isTPacking hδ, himg]

/-- **Extremal constant-weight / packing-number identity**: for any finite coordinate type `V` and
`δ ≤ w`, `binaryMaxConstantWeightCodeCard (Fintype.card V) (2 * δ) w` equals
`Finset.packingNum V w (w - δ + 1)`. -/
theorem binaryMaxConstantWeightCodeCard_eq_packingNum (V : Type*) [Fintype V]
    {w δ : ℕ} (hδ : δ ≤ w) :
    binaryMaxConstantWeightCodeCard (Fintype.card V) (2 * δ) w =
      Finset.packingNum V w (w - δ + 1) := by
  classical
  rw [isConstantWeightCode_zmod_max_iff rfl]
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB, hcard⟩ := Finset.exists_isTPacking_card_eq_packingNum V w (w - δ + 1)
    refine ⟨B.image (binarySupportEquiv V).symm,
      (isConstantWeightCode_image_binarySupportEquiv_symm_iff hδ).mpr hB, ?_⟩
    rw [Finset.card_image_of_injective B (binarySupportEquiv V).symm.injective, hcard]
  · intro C hC
    have hB : (C.image (binarySupportEquiv V)).IsTPacking (w - δ + 1) (Fintype.card V) w :=
      (isConstantWeightCode_binary_iff_isTPacking hδ).mp hC
    calc
      C.card = (C.image (binarySupportEquiv V)).card :=
        (Finset.card_image_of_injective C (binarySupportEquiv V).injective).symm
      _ ≤ Finset.packingNum V w (w - δ + 1) := hB.card_le_packingNum

/-- Every free `G`-invariant `(w - δ + 1)`-packing on `V` (`δ ≤ w`) gives a lower bound on
`binaryMaxConstantWeightCodeCard (Fintype.card V) (2 * δ) w`. -/
theorem freeInvariantPackingNum_le_binaryMaxConstantWeightCodeCard (G V : Type*) [Group G]
    [Fintype V] [DecidableEq V] [MulAction G V] {w δ : ℕ} (hδ : δ ≤ w) :
    Finset.freeInvariantPackingNum G V w (w - δ + 1) ≤
      binaryMaxConstantWeightCodeCard (Fintype.card V) (2 * δ) w := by
  rw [binaryMaxConstantWeightCodeCard_eq_packingNum V hδ]
  exact Finset.freeInvariantPackingNum_le_packingNum G V w (w - δ + 1)

/-- **Johnson-type binomial upper bound** on $A(n, 2\delta, w)$ (`δ ≤ w`):
`binaryMaxConstantWeightCodeCard n (2 * δ) w * w.choose (w - δ + 1) ≤ n.choose (w - δ + 1)`. -/
theorem binaryMaxConstantWeightCodeCard_mul_choose_le (n : ℕ) {w δ : ℕ} (hδ : δ ≤ w) :
    binaryMaxConstantWeightCodeCard n (2 * δ) w * w.choose (w - δ + 1) ≤
      n.choose (w - δ + 1) := by
  have hle := Finset.packingNum_mul_choose_le (Fin n) w (w - δ + 1)
  rw [← binaryMaxConstantWeightCodeCard_eq_packingNum (Fin n) hδ, Fintype.card_fin] at hle
  exact hle

/-- **Real quotient Johnson upper bound** on $A(n, 2\delta, w)$ (`1 ≤ δ` and `δ ≤ w`):
`(binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ≤ n.choose (w - δ + 1) / w.choose (w - δ + 1)`.
-/
theorem binaryMaxConstantWeightCodeCard_le_choose_div (n : ℕ) {w δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδw : δ ≤ w) :
    (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ≤
      (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) := by
  have htw : w - δ + 1 ≤ w := by omega
  have hle := Finset.packingNum_le_choose_div (Fin n) (k := w) (t := w - δ + 1) htw
  rwa [← binaryMaxConstantWeightCodeCard_eq_packingNum (Fin n) hδw, Fintype.card_fin] at hle

end PackingCorrespondence

/-! ### 4. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- **Positive witness on `Fin 4 → ZMod 2`**: the disjoint weight-`2` pair code
`{![1, 1, 0, 0], ![0, 0, 1, 1]}` satisfies `IsConstantWeightCode 2 4`. -/
theorem isConstantWeightCode_disjointPairs_fin_four :
    IsConstantWeightCode 2 4 ({![1, 1, 0, 0], ![0, 0, 1, 1]} : Finset (Fin 4 → ZMod 2)) := by
  rw [isConstantWeightCode_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne

/-- **Negative witness on `Fin 4 → ZMod 2`**: adjoining `![1, 0, 1, 0]` to the disjoint weight-`2`
pair code produces a weight-`2` code failing minimum distance `4`
(`hammingDist ![1, 0, 1, 0] ![1, 1, 0, 0] = 2 < 4`). -/
theorem not_isConstantWeightCode_insert_fin_four :
    ¬ IsConstantWeightCode 2 4
        ({![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 0, 1, 1]} : Finset (Fin 4 → ZMod 2)) := by
  rw [isConstantWeightCode_iff]
  rintro ⟨-, hdist⟩
  have hle := hdist ![1, 0, 1, 0] (by simp) ![1, 1, 0, 0] (by simp) (by decide)
  revert hle
  decide

/-- Exact extremal binary constant-weight code size $A(4, 4, 2) = 2$. -/
theorem binaryMaxConstantWeightCodeCard_four_four_two :
    binaryMaxConstantWeightCodeCard 4 4 2 = 2 := by
  have heq := binaryMaxConstantWeightCodeCard_eq_packingNum (Fin 4) (w := 2) (δ := 2) (by decide)
  simpa [Fintype.card_fin] using heq.trans Finset.packingNum_fin_four_two_one

/-- The cyclic Fano constant-weight binary code of length `7`, weight `3`, and minimum distance
`4` in `ZMod 7 → ZMod 2`, formed by the `{0, 1}`-indicators of the `7` translates
`{a, a + 1, a + 3}` (`a : ZMod 7`) of the planar difference set `{0, 1, 3}`. -/
def fanoWeightThreeCode : Finset (ZMod 7 → ZMod 2) :=
  (Finset.univ : Finset (ZMod 7)).image fun a ↦
    (binarySupportEquiv (ZMod 7)).symm {a, a + 1, a + 3}

/-- Definitional expansion of `Coding.fanoWeightThreeCode`. -/
theorem fanoWeightThreeCode_def :
    fanoWeightThreeCode =
      (Finset.univ : Finset (ZMod 7)).image fun a ↦
        (binarySupportEquiv (ZMod 7)).symm {a, a + 1, a + 3} :=
  rfl

private lemma card_fanoTranslate (a : ZMod 7) :
    #({a, a + 1, a + 3} : Finset (ZMod 7)) = 3 := by
  revert a
  decide

private lemma card_inter_fanoTranslate_lt {a b : ZMod 7} (hne : a ≠ b) :
    #(({a, a + 1, a + 3} : Finset (ZMod 7)) ∩ {b, b + 1, b + 3}) < 2 := by
  revert a b hne
  decide

private lemma fanoTranslate_injective :
    Function.Injective (fun a : ZMod 7 ↦ ({a, a + 1, a + 3} : Finset (ZMod 7))) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hlt := card_inter_fanoTranslate_lt hne
  rw [hab, Finset.inter_self, card_fanoTranslate] at hlt
  omega

/-- `Coding.fanoWeightThreeCode` contains exactly `7` codewords. -/
@[simp]
theorem card_fanoWeightThreeCode : fanoWeightThreeCode.card = 7 := by
  rw [fanoWeightThreeCode_def, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · exact (binarySupportEquiv (ZMod 7)).symm.injective.comp fanoTranslate_injective

/-- **Positive Fano witness on `ZMod 7 → ZMod 2`**: `fanoWeightThreeCode` is a
constant-weight binary code of weight `3` and minimum distance `4`. -/
theorem isConstantWeightCode_fanoWeightThreeCode :
    IsConstantWeightCode 3 4 fanoWeightThreeCode := by
  have hpack :
      ((Finset.univ : Finset (ZMod 7)).image
        (fun a : ZMod 7 ↦ ({a, a + 1, a + 3} : Finset (ZMod 7)))).IsTPacking
        (3 - 2 + 1) (Fintype.card (ZMod 7)) 3 := by
    rw [Finset.isTPacking_iff_pairwise_inter_card_lt]
    refine ⟨rfl, ?_, ?_⟩
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨a, -, rfl⟩
      exact card_fanoTranslate a
    · intro β₁ h₁ β₂ h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨a, -, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨b, -, rfl⟩
      have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
      exact card_inter_fanoTranslate_lt hab
  have himg :
      ((Finset.univ : Finset (ZMod 7)).image
        (fun a : ZMod 7 ↦ ({a, a + 1, a + 3} : Finset (ZMod 7)))).image
          (binarySupportEquiv (ZMod 7)).symm = fanoWeightThreeCode := by
    rw [Finset.image_image, fanoWeightThreeCode_def]
    rfl
  rw [show (4 : ℕ) = 2 * 2 by rfl, ← himg]
  exact (isConstantWeightCode_image_binarySupportEquiv_symm_iff (by decide : 2 ≤ 3)).mpr hpack

/-- Exact extremal binary constant-weight code size $A(7, 4, 3) = 7$. -/
theorem binaryMaxConstantWeightCodeCard_seven_four_three :
    binaryMaxConstantWeightCodeCard 7 4 3 = 7 := by
  refine le_antisymm ?_ ?_
  · have hub := binaryMaxConstantWeightCodeCard_mul_choose_le 7 (w := 3) (δ := 2) (by decide)
    rw [show 2 * 2 = 4 by rfl, show 3 - 2 + 1 = 2 by rfl,
      show Nat.choose 3 2 = 3 by decide, show Nat.choose 7 2 = 21 by decide] at hub
    omega
  · have hlb := isConstantWeightCode_fanoWeightThreeCode.card_le_maxConstantWeightCodeCard
      (ZMod.card 7) (ZMod.card 2)
    rwa [card_fanoWeightThreeCode] at hlb

end ConcreteWitnesses

end Coding
