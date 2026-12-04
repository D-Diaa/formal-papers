module

public import PaperLib.InformationTheory.Coding.StreamingCode.MultiBurst

import Mathlib.Algebra.Field.ZMod

/-!
# Li–Khisti–Girod Interleaved Systematic Codes for Multiple Burst Erasures

This module formalizes the `b`-fold interleaved systematic linear block code construction of
Li, Khisti, and Girod for delay-constrained recovery from multiple burst erasures, together with its
diagonal-embedding application to rate-optimal `(z, b, w, w - 1)` multiple burst-erasure
sliding-window (`MBSW`) streaming codes under `b ∣ w - 1`:

1. **`b`-fold interleaved parity-check matrices**:
   `PaperLib.InformationTheory.interleavedBlockParityMatrix` interleaves an `m × z` matrix `P₀`
   into an `(m * b) × (z * b)` block parity matrix placing `P₀ j l` at entries
   `(j * b + s, l * b + s)` for each residue `s < b` and `0` across distinct residues modulo `b`,
   and `PaperLib.InformationTheory.interleavedBlockParityCheck` forms the systematic
   `(z * b) × (m * b + z * b)` parity-check matrix `[-Pᵀ | I_{z * b}]`.
2. **Delay-`τ*` recovery for `(z, b)` block multi-bursts**:
   `PaperLib.InformationTheory.isCoordDelayRecoverable_checkedBy_interleavedBlockParityCheck`
   proves that when `P₀` is totally nonsingular, every systematic coordinate `i < m * b` is
   recoverable within delay `τ* = m * b + (z - 1) * b` against every `(z, b)` block multi-burst
   by slicing codewords along each residue class modulo `b` into `[m + z, m]` MDS subcodes checked
   by `P₀ᵀ`.
3. **Explicit systematic block codes and rate-optimal `(z, b, w, w - 1)` erasure streaming codes**:
   `PaperLib.InformationTheory.exists_delayDecodable_systematic_of_dvd` constructs a `k`-dimensional
   systematic `[k + z * b, k]` code over any field `F` with
   `((k / b + z - 1 : ℕ) : ENat) ≤ ENat.card F` that is delay-`(k + (z - 1) * b)` decodable for
   all `(z, b)`-bursts whenever `1 ≤ z`, `1 ≤ b`, `b ≤ k`, and `b ∣ k + (z - 1) * b`. Combining
   with diagonal embedding yields rate-optimal `(z, b, w, w - 1)` erasure streaming codes
   (`PaperLib.InformationTheory.exists_rateOptimal_mbswStreamingCode_of_dvd`) whenever `b ∣ w - 1`
   and `(((w - 1) / b : ℕ) : ENat) ≤ ENat.card F`, witnessed over `GaloisField 2 2` and `ZMod 5`
   for `(z, b, w) = (2, 2, 7)` at rate `1 / 2`.

## Main declarations

* `PaperLib.InformationTheory.interleavedBlockParityMatrix`,
  `PaperLib.InformationTheory.interleavedBlockParityMatrix_def`,
  `PaperLib.InformationTheory.interleavedBlockParityMatrix_apply`.
* `PaperLib.InformationTheory.interleavedBlockParityCheck`,
  `PaperLib.InformationTheory.interleavedBlockParityCheck_def`,
  `PaperLib.InformationTheory.interleavedBlockParityCheck_apply_lt`,
  `PaperLib.InformationTheory.interleavedBlockParityCheck_apply_ge`.
* `PaperLib.InformationTheory.isCoordDelayRecoverable_checkedBy_interleavedBlockParityCheck`.
* `PaperLib.InformationTheory.exists_delayDecodable_systematic_of_dvd`.
* `PaperLib.InformationTheory.exists_rateOptimal_mbswStreamingCode_of_dvd`.
* `PaperLib.InformationTheory.exists_mbswStreamingCode_two_two_seven_gf4`,
  `PaperLib.InformationTheory.exists_mbswStreamingCode_two_two_seven_zmod5`.
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory

/-! ### 1. `b`-fold interleaved parity-check matrices -/

section InterleavedMatrix

/-- The `(m * b) × (z * b)` parity matrix obtained by `b`-fold interleaving of an `m × z`
matrix `P₀`, placing `P₀ j l` at entries `(j * b + s, l * b + s)` for `s < b` and `0` across
distinct residue classes modulo `b`. -/
def interleavedBlockParityMatrix {F : Type*} [Zero F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) : Matrix (Fin (m * b)) (Fin (z * b)) F :=
  Matrix.of fun u v ↦
    if u.1 % b = v.1 % b then
      P₀ ⟨u.1 / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ u.2)⟩
        ⟨v.1 / b, Nat.div_lt_of_lt_mul (mul_comm z b ▸ v.2)⟩
    else 0

/-- Explicit unfolding equation for `interleavedBlockParityMatrix`. -/
theorem interleavedBlockParityMatrix_def {F : Type*} [Zero F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) :
    interleavedBlockParityMatrix b P₀ =
      Matrix.of fun u v ↦
        if u.1 % b = v.1 % b then
          P₀ ⟨u.1 / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ u.2)⟩
            ⟨v.1 / b, Nat.div_lt_of_lt_mul (mul_comm z b ▸ v.2)⟩
        else 0 := by rfl

/-- Entry evaluation formula for `interleavedBlockParityMatrix`. -/
@[simp, grind =]
theorem interleavedBlockParityMatrix_apply {F : Type*} [Zero F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) (u : Fin (m * b)) (v : Fin (z * b)) :
    interleavedBlockParityMatrix b P₀ u v =
      if u.1 % b = v.1 % b then
        P₀ ⟨u.1 / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ u.2)⟩
          ⟨v.1 / b, Nat.div_lt_of_lt_mul (mul_comm z b ▸ v.2)⟩
      else 0 := by rfl

/-- Systematic `(z * b) × (m * b + z * b)` parity-check matrix `[-Pᵀ | I_{z * b}]` associated
to `P = interleavedBlockParityMatrix b P₀`. -/
def interleavedBlockParityCheck {F : Type*} [Ring F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) : Matrix (Fin (z * b)) (Fin (m * b + z * b)) F :=
  systematicParityCheckLeft (interleavedBlockParityMatrix b P₀)

/-- Explicit unfolding equation for `interleavedBlockParityCheck`. -/
theorem interleavedBlockParityCheck_def {F : Type*} [Ring F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) :
    interleavedBlockParityCheck b P₀ =
      systematicParityCheckLeft (interleavedBlockParityMatrix b P₀) := by rfl

/-- Left-block (systematic) entry evaluation for `interleavedBlockParityCheck`. -/
@[simp, grind =]
theorem interleavedBlockParityCheck_apply_lt {F : Type*} [Ring F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) (a : Fin (z * b)) {j : Fin (m * b + z * b)}
    (h : j.1 < m * b) :
    interleavedBlockParityCheck b P₀ a j =
      -interleavedBlockParityMatrix b P₀ ⟨j.1, h⟩ a := by
  rw [interleavedBlockParityCheck_def, systematicParityCheckLeft_apply_lt _ a h]

/-- Right-block (identity) entry evaluation for `interleavedBlockParityCheck`. -/
@[simp, grind =]
theorem interleavedBlockParityCheck_apply_ge {F : Type*} [Ring F] {m z : ℕ} (b : ℕ)
    (P₀ : Matrix (Fin m) (Fin z) F) (a : Fin (z * b)) {j : Fin (m * b + z * b)}
    (h : m * b ≤ j.1) :
    interleavedBlockParityCheck b P₀ a j = if a.1 = j.1 - m * b then 1 else 0 := by
  rw [interleavedBlockParityCheck_def, systematicParityCheckLeft_apply_ge _ a h]

end InterleavedMatrix

/-! ### 2. Delay-`τ*` recovery against `(z, b)` block multi-bursts -/

section DelayRecovery

private def blockIndexEquiv (m b : ℕ) : Fin m × Fin b ≃ Fin (m * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have hp1 : (p.1.1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b p.1.2
    rw [Nat.add_mul, one_mul] at hp1
    have hp2 := p.2.2
    omega⟩
  invFun u :=
    (⟨u.1 / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ u.2)⟩,
     ⟨u.1 % b, Nat.mod_lt u.1 (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ u.2))⟩)
  left_inv p := by
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ p.2.2)
    ext
    · dsimp only
      rw [mul_comm p.1.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [mul_comm p.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv u := Fin.ext (by dsimp only; rw [mul_comm (u.1 / b) b, Nat.div_add_mod])

private def sliceBlock {m z : ℕ} (q : Fin (z + m)) : ℕ :=
  if q.1 < z then m + q.1 else q.1 - z

private lemma sliceBlock_lt {m z : ℕ} (q : Fin (z + m)) : sliceBlock q < m + z := by
  dsimp only [sliceBlock]; split_ifs <;> omega

private lemma sliceBlock_le {m z : ℕ} (q : Fin (z + m)) : sliceBlock q ≤ m + (z - 1) := by
  dsimp only [sliceBlock]; split_ifs <;> omega

private lemma sliceBlock_injective {m z : ℕ} :
    Function.Injective (sliceBlock (m := m) (z := z)) := by
  intro q₁ q₂ h
  dsimp only [sliceBlock] at h
  ext
  split_ifs at h <;> omega

private def sliceIndex {m z b : ℕ} (s : Fin b) (q : Fin (z + m)) : Fin (m * b + z * b) :=
  ⟨sliceBlock q * b + s.1, by
    have h1 : (sliceBlock q + 1) * b ≤ (m + z) * b :=
      Nat.mul_le_mul_right b (sliceBlock_lt q)
    rw [Nat.add_mul, Nat.add_mul, one_mul] at h1
    have hs := s.2
    omega⟩

private lemma sliceIndex_castAdd {m z b : ℕ} (s : Fin b) (l : Fin z) :
    sliceIndex (m := m) s (Fin.castAdd m l) =
      Fin.natAdd (m * b) (blockIndexEquiv z b (l, s)) := by
  ext
  simp only [sliceIndex, sliceBlock, Fin.val_castAdd, Fin.val_natAdd, l.2, ↓reduceIte,
    Nat.add_mul, add_assoc]
  rfl

private lemma sliceIndex_natAdd {m z b : ℕ} (s : Fin b) (j : Fin m) :
    sliceIndex (m := m) (z := z) s (Fin.natAdd z j) =
      Fin.castAdd (z * b) (blockIndexEquiv m b (j, s)) := by
  ext
  simp only [sliceIndex, sliceBlock, Fin.val_natAdd, Fin.val_castAdd,
    show ¬ z + j.1 < z by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rfl

private lemma val_sliceIndex_le_min {m z b : ℕ} {i : Fin (m * b + z * b)} (hi : i.1 < m * b)
    (q : Fin (z + m)) :
    let hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    let s : Fin b := ⟨i.1 % b, Nat.mod_lt i.1 hb⟩
    (sliceIndex s q).1 ≤ min (i.1 + (m * b + (z - 1) * b)) (m * b + z * b - 1) := by
  intro hb s
  have h1 : (sliceIndex s q).1 ≤ i.1 + (m * b + (z - 1) * b) := by
    have hmul : sliceBlock q * b ≤ (m + (z - 1)) * b :=
      Nat.mul_le_mul_right b (sliceBlock_le q)
    rw [Nat.add_mul] at hmul
    have hdm : (i.1 / b) * b + i.1 % b = i.1 := by rw [mul_comm]; exact Nat.div_add_mod i.1 b
    dsimp only [sliceIndex, s]
    omega
  have h2 : (sliceIndex s q).1 ≤ m * b + z * b - 1 := by
    have hmul : (sliceBlock q + 1) * b ≤ (m + z) * b :=
      Nat.mul_le_mul_right b (sliceBlock_lt q)
    rw [Nat.add_mul, Nat.add_mul, one_mul] at hmul
    have hs := s.2
    dsimp only [sliceIndex]
    omega
  exact le_min h1 h2

private lemma ncard_preimage_sliceIndex_le {m z b : ℕ} {E : Set (Fin (m * b + z * b))}
    (hE : IsBlockMultiBurst z b (m * b + z * b) E) (s : Fin b) :
    ({q : Fin (z + m) | sliceIndex s q ∈ E}).ncard ≤ z := by
  classical
  rw [isBlockMultiBurst_def, isMultiBurstPattern_def] at hE
  obtain ⟨r, hr, a, ha⟩ := hE
  let Es : Set (Fin (z + m)) := {q : Fin (z + m) | sliceIndex s q ∈ E}
  let φ : Es → Fin r := fun q ↦
    Classical.choose (Set.mem_iUnion.mp (ha ⟨sliceIndex s q.1, q.2, rfl⟩))
  have hφ : Function.Injective φ := by
    intro q₁ q₂ hk
    have h1 := Classical.choose_spec (Set.mem_iUnion.mp (ha ⟨sliceIndex s q₁.1, q₁.2, rfl⟩))
    have h2 := Classical.choose_spec (Set.mem_iUnion.mp (ha ⟨sliceIndex s q₂.1, q₂.2, rfl⟩))
    change (sliceIndex s q₁.1).1 ∈ Set.Ico (a (φ q₁)) (a (φ q₁) + b) at h1
    change (sliceIndex s q₂.1).1 ∈ Set.Ico (a (φ q₂)) (a (φ q₂) + b) at h2
    rw [← hk] at h2
    have hlt_imp : ∀ u v : Fin (z + m), ∀ k : Fin r,
        (sliceIndex s u).1 ∈ Set.Ico (a k) (a k + b) →
        (sliceIndex s v).1 ∈ Set.Ico (a k) (a k + b) →
        ¬ sliceBlock u < sliceBlock v := by
      intro u v k ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ huv
      have hmul : (sliceBlock u + 1) * b ≤ sliceBlock v * b :=
        Nat.mul_le_mul_right b huv
      rw [Nat.add_mul, one_mul] at hmul
      dsimp only [sliceIndex] at hu1 hu2 hv1 hv2
      omega
    have hblk : sliceBlock q₁.1 = sliceBlock q₂.1 :=
      le_antisymm (not_lt.mp (hlt_imp q₂.1 q₁.1 (φ q₁) h2 h1))
        (not_lt.mp (hlt_imp q₁.1 q₂.1 (φ q₁) h1 h2))
    exact Subtype.ext (sliceBlock_injective hblk)
  rw [Set.ncard_def]
  exact (Nat.card_le_card_of_injective φ hφ).trans (by rw [Nat.card_fin]; exact hr)

private lemma sliceVec_mem_checkedBy {F : Type*} [Field F] {m z b : ℕ}
    (P₀ : Matrix (Fin m) (Fin z) F) {c : Fin (m * b + z * b) → F}
    (hc : c ∈ (interleavedBlockParityCheck b P₀).checkedBy) (s : Fin b) :
    (fun q : Fin (z + m) ↦ if q.1 < z then -c (sliceIndex s q) else c (sliceIndex s q)) ∈
      (PaperLib.Matrix.systematicParityCheck P₀ᵀ).checkedBy := by
  rw [interleavedBlockParityCheck_def, mem_checkedBy_systematicParityCheckLeft_iff] at hc
  rw [Matrix.mem_checkedBy_iff]
  ext l
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.zero_apply, Fin.sum_univ_add]
  have hleft : (∑ x : Fin z,
      PaperLib.Matrix.systematicParityCheck P₀ᵀ l (Fin.castAdd m x) *
        (if (Fin.castAdd m x).1 < z then -c (sliceIndex s (Fin.castAdd m x))
         else c (sliceIndex s (Fin.castAdd m x)))) =
      -c (sliceIndex s (Fin.castAdd m l)) := by
    rw [Finset.sum_eq_single l]
    · rw [PaperLib.Matrix.systematicParityCheck_apply_lt P₀ᵀ l (by simp)]
      simp only [Fin.val_castAdd, ↓reduceIte, one_mul, l.2]
    · intro x _ hxl
      rw [PaperLib.Matrix.systematicParityCheck_apply_lt P₀ᵀ l (by simp)]
      have hne : l.1 ≠ x.1 := fun h ↦ hxl (Fin.ext h.symm)
      simp only [Fin.val_castAdd, hne, ↓reduceIte, zero_mul]
    · simp
  have hright : (∑ j : Fin m,
      PaperLib.Matrix.systematicParityCheck P₀ᵀ l (Fin.natAdd z j) *
        (if (Fin.natAdd z j).1 < z then -c (sliceIndex s (Fin.natAdd z j))
         else c (sliceIndex s (Fin.natAdd z j)))) =
      ∑ j : Fin m, c (sliceIndex s (Fin.natAdd z j)) * P₀ j l := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PaperLib.Matrix.systematicParityCheck_apply_ge P₀ᵀ l (by simp)]
    simp only [Fin.val_natAdd, add_tsub_cancel_left, Fin.eta, Matrix.transpose_apply,
      show ¬ z + j.1 < z by omega, ↓reduceIte, mul_comm]
  have hslice_eq : c (sliceIndex s (Fin.castAdd m l)) =
      ∑ j : Fin m, c (sliceIndex s (Fin.natAdd z j)) * P₀ j l := by
    have hcv := hc (blockIndexEquiv z b (l, s))
    rw [← sliceIndex_castAdd] at hcv
    rw [hcv, ← Equiv.sum_comp (blockIndexEquiv m b), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · rw [← sliceIndex_natAdd s j, interleavedBlockParityMatrix_apply]
      have hmod1 : (blockIndexEquiv m b (j, s)).1 % b = s.1 :=
        congrArg Fin.val (congrArg Prod.snd ((blockIndexEquiv m b).left_inv (j, s)))
      have hmod2 : (blockIndexEquiv z b (l, s)).1 % b = s.1 :=
        congrArg Fin.val (congrArg Prod.snd ((blockIndexEquiv z b).left_inv (l, s)))
      have hdiv1 : (⟨(blockIndexEquiv m b (j, s)).1 / b,
          Nat.div_lt_of_lt_mul (mul_comm m b ▸ (blockIndexEquiv m b (j, s)).2)⟩ :
          Fin m) = j :=
        congrArg Prod.fst ((blockIndexEquiv m b).left_inv (j, s))
      have hdiv2 : (⟨(blockIndexEquiv z b (l, s)).1 / b,
          Nat.div_lt_of_lt_mul (mul_comm z b ▸ (blockIndexEquiv z b (l, s)).2)⟩ :
          Fin z) = l :=
        congrArg Prod.fst ((blockIndexEquiv z b).left_inv (l, s))
      have heq : (blockIndexEquiv m b (j, s)).1 % b = (blockIndexEquiv z b (l, s)).1 % b :=
        hmod1.trans hmod2.symm
      simp only [heq, ↓reduceIte, hdiv1, hdiv2]
    · intro s' _ hs'
      rw [interleavedBlockParityMatrix_apply]
      have hmod1 : (blockIndexEquiv m b (j, s')).1 % b = s'.1 :=
        congrArg Fin.val (congrArg Prod.snd ((blockIndexEquiv m b).left_inv (j, s')))
      have hmod2 : (blockIndexEquiv z b (l, s)).1 % b = s.1 :=
        congrArg Fin.val (congrArg Prod.snd ((blockIndexEquiv z b).left_inv (l, s)))
      have hne : (blockIndexEquiv m b (j, s')).1 % b ≠ (blockIndexEquiv z b (l, s)).1 % b := by
        rw [hmod1, hmod2]; exact fun h ↦ hs' (Fin.ext h)
      simp only [hne, ↓reduceIte, mul_zero]
    · simp
  rw [hleft, hright, hslice_eq, neg_add_cancel]

/-- **Delay-`τ*` recovery of `interleavedBlockParityCheck`**: if `P₀ : Matrix (Fin m) (Fin z) F`
is totally nonsingular, then every systematic coordinate `i < m * b` of
`(interleavedBlockParityCheck b P₀).checkedBy` is recoverable within delay
`τ* = m * b + (z - 1) * b` against every `(z, b)` block multi-burst `E`. -/
theorem isCoordDelayRecoverable_checkedBy_interleavedBlockParityCheck
    {F : Type*} [Field F] {m z b : ℕ} {P₀ : Matrix (Fin m) (Fin z) F}
    (hP₀ : PaperLib.Matrix.IsTotallyNonsingular P₀) {E : Set (Fin (m * b + z * b))}
    (hE : IsBlockMultiBurst z b (m * b + z * b) E)
    {i : Fin (m * b + z * b)} (hi : i.1 < m * b) :
    IsCoordDelayRecoverable (interleavedBlockParityCheck b P₀).checkedBy
      (m * b + (z - 1) * b) i E := by
  rw [isCoordDelayRecoverable_iff_ker]
  intro c hc hobs
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  let j₀ : Fin m := ⟨i.1 / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ hi)⟩
  let s : Fin b := ⟨i.1 % b, Nat.mod_lt i.1 hb⟩
  let Es : Set (Fin (z + m)) := {q : Fin (z + m) | sliceIndex s q ∈ E}
  have hrec :
      IsSubsetRecoverableFromCompl (PaperLib.Matrix.systematicParityCheck P₀ᵀ).checkedBy Es :=
    isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col.mpr
      (PaperLib.Matrix.linearIndepOn_col_systematicParityCheck hP₀.transpose
        (ncard_preimage_sliceIndex_le hE s))
  let w : Fin (z + m) → F := fun q ↦ if q.1 < z then -c (sliceIndex s q) else c (sliceIndex s q)
  have hw0 : w = 0 := by
    refine hrec.eq_zero (sliceVec_mem_checkedBy P₀ hc s) fun q hq ↦ ?_
    have hc0 : c (sliceIndex s q) = 0 := hobs (sliceIndex s q) (val_sliceIndex_le_min hi q) hq
    dsimp only [w]
    split_ifs <;> simp [hc0]
  have hwi : w (Fin.natAdd z j₀) = 0 := congrFun hw0 (Fin.natAdd z j₀)
  have hidx_eq : sliceIndex s (Fin.natAdd z j₀) = i := by
    ext
    simp only [sliceIndex, sliceBlock, Fin.val_natAdd, show ¬ z + j₀.1 < z by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, j₀, s]
    rw [mul_comm (i.1 / b) b, Nat.div_add_mod]
  simpa [w, hidx_eq] using hwi

end DelayRecovery

/-! ### 3. Systematic block codes and rate-optimal `(z, b, w, w - 1)` streaming codes -/

section Achievability

/-- **Existence of delay-`τ*` `(z, b)`-burst decodable systematic linear block codes**: over any
field `F` with `((k / b + z - 1 : ℕ) : ENat) ≤ ENat.card F`, whenever `1 ≤ z`, `1 ≤ b`, `b ≤ k`,
and `b ∣ k + (z - 1) * b`, there exists a `k × (z * b)` parity matrix `P` such that
`(systematicParityCheckLeft P).checkedBy` is a `k`-dimensional systematic linear code in which
every systematic coordinate `i < k` is recoverable within delay `k + (z - 1) * b` against every
`(z, b)` block multi-burst. -/
theorem exists_delayDecodable_systematic_of_dvd {F : Type*} [Field F] {k z b : ℕ}
    (hz : 1 ≤ z) (hb : 1 ≤ b) (hbk : b ≤ k) (hdvd : b ∣ k + (z - 1) * b)
    (hcard : ((k / b + z - 1 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ P : Matrix (Fin k) (Fin (z * b)) F,
      Module.finrank F (systematicParityCheckLeft P).checkedBy = k ∧
      (∀ E : Set (Fin (k + z * b)), IsBlockMultiBurst z b (k + z * b) E →
        ∀ i : Fin (k + z * b), i.1 < k →
          IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy
            (k + (z - 1) * b) i E) := by
  obtain ⟨m, hk_eq, P₀, hP₀⟩ :
      ∃ m : ℕ, k = m * b ∧ ∃ P₀ : Matrix (Fin m) (Fin z) F,
        PaperLib.Matrix.IsTotallyNonsingular P₀ := by
    have hbk_dvd : b ∣ k := (Nat.dvd_add_left (dvd_mul_left b (z - 1))).mp hdvd
    have _hm_pos : 0 < k / b := Nat.div_pos hbk hb
    obtain ⟨_, hP₀⟩ := PaperLib.Matrix.exists_explicitSuperregularMatrix_of_le_enatCard
      (r := k / b) (m := z) hz hcard
    exact ⟨k / b, (Nat.div_mul_cancel hbk_dvd).symm, _, hP₀⟩
  subst hk_eq
  exact ⟨interleavedBlockParityMatrix b P₀, finrank_checkedBy_systematicParityCheckLeft _,
    fun E hE i hi ↦ isCoordDelayRecoverable_checkedBy_interleavedBlockParityCheck hP₀ hE hi⟩

private lemma delayDecodable_of_mbsw_params {F : Type*} [Field F] {z' b w : ℕ}
    (hz' : 1 ≤ z') (hb : 1 ≤ b) (hw : z' * b < w) (hdvd : b ∣ w - 1)
    (hcard : (((w - 1) / b : ℕ) : ENat) ≤ ENat.card F) :
    ∃ P : Matrix (Fin (w - 1 - (z' - 1) * b)) (Fin (z' * b)) F,
      ∀ E : Set (Fin (w - 1 - (z' - 1) * b + z' * b)),
        IsBlockMultiBurst z' b (w - 1 - (z' - 1) * b + z' * b) E →
        ∀ i : Fin (w - 1 - (z' - 1) * b + z' * b), i.1 < w - 1 - (z' - 1) * b →
          IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy (w - 1) i E := by
  have hzb_split : (z' - 1) * b + b = z' * b := by
    calc (z' - 1) * b + b = (z' - 1) * b + 1 * b := by rw [one_mul]
      _ = (z' - 1 + 1) * b := (Nat.add_mul (z' - 1) 1 b).symm
      _ = z' * b := by rw [Nat.sub_add_cancel hz']
  have hk_add : w - 1 - (z' - 1) * b + (z' - 1) * b = w - 1 := by omega
  have hdiv : (w - 1) / b = (w - 1 - (z' - 1) * b) / b + (z' - 1) := by
    conv_lhs => rw [← hk_add]
    exact Nat.add_mul_div_right _ _ hb
  have hcard' : (((w - 1 - (z' - 1) * b) / b + z' - 1 : ℕ) : ENat) ≤ ENat.card F := by
    rw [Nat.add_sub_assoc hz', ← hdiv]
    exact hcard
  obtain ⟨P, _, hdec⟩ := exists_delayDecodable_systematic_of_dvd hz' hb (by omega)
    (by rw [hk_add]; exact hdvd) hcard'
  exact ⟨P, fun E hE i hi ↦ by simpa [hk_add] using hdec E hE i hi⟩

private lemma exists_mbswStreamingCode_of_eq {F : Type*} [Field F]
    {k r n z b w : ℕ} (hn : k + r = n) (hkn : k ≤ n) (hw : 0 < w)
    (P : Matrix (Fin k) (Fin r) F)
    (hdec : ∀ E : Set (Fin (k + r)), IsBlockMultiBurst z b (k + r) E →
      ∀ i : Fin (k + r), i.1 < k →
        IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy (w - 1) i E) :
    ∃ enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder hkn enc ∧
      IsMBSWStreamingCode z b w (w - 1) enc := by
  subst hn
  exact ⟨_, isCausalPacketEncoder_diagonalEmbed_systematicParityCheckLeft P,
    isSystematicPacketEncoder_diagonalEmbed_systematicParityCheckLeft P,
    isMBSWStreamingCode_diagonalEmbed_of_delayDecodable hw P hdec⟩

/-- **Rate-optimal `(z, b, w, w - 1)` MBSW streaming code achievability under `b ∣ w - 1`**: over
any field `F` with `(((w - 1) / b : ℕ) : ENat) ≤ ENat.card F`, whenever `1 ≤ z`, `1 ≤ b`,
`z * b < w`, and `b ∣ w - 1`, `b`-fold interleaving and diagonal embedding yield an explicit
`F`-linear, causal, systematic `(z, b, w, w - 1)` streaming code of optimal rate
`(w - 1 - (z - 1) * b) / (w - 1 + b)`. -/
theorem exists_rateOptimal_mbswStreamingCode_of_dvd {F : Type*} [Field F] {z b w : ℕ}
    (hz : 1 ≤ z) (hb : 1 ≤ b) (hw : z * b < w) (hdvd : b ∣ w - 1)
    (hcard : (((w - 1) / b : ℕ) : ENat) ≤ ENat.card F) :
    ∃ enc : (ℕ → Fin (w - 1 - (z - 1) * b) → F) →ₗ[F] (ℕ → Fin (w - 1 + b) → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by omega : w - 1 - (z - 1) * b ≤ w - 1 + b) enc ∧
      IsMBSWStreamingCode z b w (w - 1) enc := by
  have hzb_split : (z - 1) * b + b = z * b := by
    calc (z - 1) * b + b = (z - 1) * b + 1 * b := by rw [one_mul]
      _ = (z - 1 + 1) * b := (Nat.add_mul (z - 1) 1 b).symm
      _ = z * b := by rw [Nat.sub_add_cancel hz]
  obtain ⟨P, hdec⟩ := delayDecodable_of_mbsw_params hz hb hw hdvd hcard
  exact exists_mbswStreamingCode_of_eq (by omega) (by omega) (by omega) P hdec

end Achievability

/-! ### 4. Concrete rate-`1 / 2` erasure witnesses over `GaloisField 2 2` and `ZMod 5` -/

section Witnesses

/-- Concrete witness over `GaloisField 2 2` for `(z, b, w) = (2, 2, 7)`: an explicit
`GaloisField 2 2`-linear, causal, systematic `(2, 2, 7, 6)` MBSW streaming code of rate
`4 / 8 = 1 / 2` (attaining `ENat.card (GaloisField 2 2) = 4 ≥ 3 = (7 - 1) / 2`). -/
theorem exists_mbswStreamingCode_two_two_seven_gf4 :
    ∃ enc : (ℕ → Fin 4 → GaloisField 2 2) →ₗ[GaloisField 2 2]
      (ℕ → Fin 8 → GaloisField 2 2),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by decide : 4 ≤ 8) enc ∧
      IsMBSWStreamingCode 2 2 7 6 enc ∧
      ((4 : ℚ) / (8 : ℚ) = 1 / 2) := by
  have hcard : (((7 - 1) / 2 : ℕ) : ENat) ≤ ENat.card (GaloisField 2 2) := by
    rw [ENat.card_eq_coe_natCard, GaloisField.card 2 2 (by decide)]
    norm_num
  obtain ⟨enc, hcausal, hsys, hcode⟩ := exists_rateOptimal_mbswStreamingCode_of_dvd
    (F := GaloisField 2 2) (z := 2) (b := 2) (w := 7)
    (by decide) (by decide) (by decide) (by decide) hcard
  exact ⟨enc, hcausal, hsys, hcode, by norm_num⟩

local instance instFactPrimeFiveLiKhistiGirod : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete witness over `ZMod 5` for `(z, b, w) = (2, 2, 7)`: an explicit
`ZMod 5`-linear, causal, systematic `(2, 2, 7, 6)` MBSW streaming code of rate
`4 / 8 = 1 / 2`. -/
theorem exists_mbswStreamingCode_two_two_seven_zmod5 :
    ∃ enc : (ℕ → Fin 4 → ZMod 5) →ₗ[ZMod 5] (ℕ → Fin 8 → ZMod 5),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by decide : 4 ≤ 8) enc ∧
      IsMBSWStreamingCode 2 2 7 6 enc ∧
      ((4 : ℚ) / (8 : ℚ) = 1 / 2) := by
  have hcard : (((7 - 1) / 2 : ℕ) : ENat) ≤ ENat.card (ZMod 5) := by
    rw [ENat.card_eq_coe_natCard, Nat.card_zmod 5]
    norm_num
  obtain ⟨enc, hcausal, hsys, hcode⟩ := exists_rateOptimal_mbswStreamingCode_of_dvd
    (F := ZMod 5) (z := 2) (b := 2) (w := 7)
    (by decide) (by decide) (by decide) (by decide) hcard
  exact ⟨enc, hcausal, hsys, hcode, by norm_num⟩

end Witnesses

end PaperLib.InformationTheory
