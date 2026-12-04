module

public import PaperLib.Combinatorics.Permutation.ColoredPermutation.Basic
public import PaperLib.Combinatorics.SignedPermutation.Inversion

/-!
# Bremke–Malle Length Function, $\widetilde{\mathrm{inv}}$, and Colored Mahonian Distribution

This module develops the Bremke–Malle length function `PaperLib.ColoredPerm.length` on
`PaperLib.ColoredPerm c n` ($G_{c,n} \cong C_c \wr S_n$), defined by
$$L(\pi) = \mathrm{col}(\pi) + c \cdot \sum_{t_j \neq 0}
  \lvert\{i < j \mid \pi_i < \pi_j\}\rvert + \mathrm{inv}(\lvert\pi\rvert),$$
proves that at $c = 2$ it coincides with the type-$B_n$ Coxeter length `SignedPerm.invCount` via
`PaperLib.ColoredPerm.equivSignedPerm`, establishes the even-$c$ parity reduction
$L(\pi) \equiv \mathrm{col}(\pi) + \mathrm{inv}(\lvert\pi\rvert) \pmod{2}$, constructs the
last-coordinate insertion bijection `PaperLib.ColoredPerm.insertLast` /
`PaperLib.ColoredPerm.insertLastEquiv` yielding the Mahonian product formula
$\sum_{\pi \in G_{c,n}} q^{L(\pi)} = \prod_{i=1}^n [ci]_q$, and studies the statistic
$\widetilde{\mathrm{inv}}(\pi) = c \cdot \mathrm{inv}(\lvert\pi\rvert) + \mathrm{col}(\pi)$ of
Ahmia–Ramírez–Villamizar, proving its identical Mahonian distribution and establishing the sharp
threshold ($c \le 2$ vs $c \ge 3$, $n \ge 1$) for invariance under group inversion
$\pi \mapsto \pi^{-1}$.

## Main definitions

- `PaperLib.ColoredPerm.bremkeAscentSum`: Bremke–Malle colored ascent count on
  `PaperLib.ColoredPerm c n`.
- `PaperLib.ColoredPerm.length`: Bremke–Malle reduced-word length function
  $L(\pi) = \mathrm{col}(\pi) + c \cdot A(\pi) + \mathrm{inv}(\lvert\pi\rvert)$.
- `PaperLib.ColoredPerm.insertLast`, `PaperLib.ColoredPerm.insertLastEquiv`: last-coordinate
  insertion map and canonical bijection
  `PaperLib.ColoredPerm c n × Fin (n + 1) × Fin c ≃ PaperLib.ColoredPerm c (n + 1)`.
- `PaperLib.ColoredPerm.tildeInv`: modified inversion statistic
  $\widetilde{\mathrm{inv}}(\pi) = c \cdot \mathrm{inv}(\lvert\pi\rvert) + \mathrm{col}(\pi)$.

## Main results

- `PaperLib.ColoredPerm.bremkeAscentSum_zero`, `PaperLib.ColoredPerm.bremkeAscentSum_one`,
  `PaperLib.ColoredPerm.bremkeAscentSum_of_color_zero`,
  `PaperLib.ColoredPerm.bremkeAscentSum_of_c_one`,
  `PaperLib.ColoredPerm.bremkeAscentSum_add_invCount_le`: specialization identities and triangular
  bound with `PaperLib.Equiv.Perm.invCount`.
- `PaperLib.ColoredPerm.length_zero`, `PaperLib.ColoredPerm.length_one`,
  `PaperLib.ColoredPerm.length_of_color_zero`, `PaperLib.ColoredPerm.length_of_c_one`,
  `PaperLib.ColoredPerm.length_eq_zero_iff`, `PaperLib.ColoredPerm.length_le`: length
  specializations, vanishing criterion, and sharp upper bound.
- `PaperLib.ColoredPerm.equivSignedPerm_invCount`,
  `PaperLib.ColoredPerm.length_equivSignedPerm_symm`,
  `PaperLib.ColoredPerm.length_mod_two_of_even`, `PaperLib.ColoredPerm.neg_one_pow_length_of_even`:
  $c = 2$ type-$B$ Coxeter bridge and even-$c$ parity reduction.
- `PaperLib.ColoredPerm.embedSucc_eq_insertLast`, `PaperLib.ColoredPerm.insertLast_colorSum`,
  `PaperLib.ColoredPerm.bremkeAscentSum_insertLast`,
  `PaperLib.ColoredPerm.perm_invCount_insertLast`, `PaperLib.ColoredPerm.length_insertLast`,
  `PaperLib.ColoredPerm.length_embedSucc`, `PaperLib.ColoredPerm.sum_pow_length`: insertion
  coordinate laws and Mahonian generating-polynomial factorization $\prod_{i=1}^n [ci]_q$.
- `PaperLib.ColoredPerm.tildeInv_zero`, `PaperLib.ColoredPerm.tildeInv_one`,
  `PaperLib.ColoredPerm.tildeInv_of_color_zero`, `PaperLib.ColoredPerm.tildeInv_of_c_one`,
  `PaperLib.ColoredPerm.tildeInv_eq_zero_iff`, `PaperLib.ColoredPerm.tildeInv_le`,
  `PaperLib.ColoredPerm.tildeInv_embedSucc`, `PaperLib.ColoredPerm.sum_pow_tildeInv`,
  `PaperLib.ColoredPerm.sum_pow_length_eq_sum_pow_tildeInv`,
  `PaperLib.ColoredPerm.card_filter_length_eq_card_filter_tildeInv`: specializations, Mahonian
  factorization, and equidistribution of `PaperLib.ColoredPerm.tildeInv` with
  `PaperLib.ColoredPerm.length`.
- `PaperLib.ColoredPerm.tildeInv_inv_eq_of_le_two`, `PaperLib.ColoredPerm.exists_tildeInv_inv_ne`:
  inversion symmetry for $c \le 2$ and strict asymmetry witnesses for $c \ge 3$, $n \ge 1$.

## References

- Riccardo Biagioli and Fabrizio Caselli, *Invariant algebras and major indices for classical Weyl
  groups*, Proceedings of the London Mathematical Society (2004),
  doi:`10.1112/s0024611503014552`.
- Anders Björner and Francesco Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in
  Mathematics 231, Springer (2005), ISBN `3-540-44238-3`.
- Kirsten Bremke and Gunter Malle, *Reduced words and a length function for G(e,1,n)*,
  Indagationes Mathematicae (1997), doi:`10.1016/s0019-3577(97)81551-0`.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge Studies in Advanced Mathematics 49,
  Cambridge University Press (1997), doi:`10.1017/cbo9780511805967`.
- Einar Steingrímsson, *Permutation Statistics of Indexed Permutations*, European Journal of
  Combinatorics (1994), doi:`10.1006/eujc.1994.1021`.
-/

public section

namespace PaperLib.ColoredPerm

section BremkeMalleLength

/-- The Bremke–Malle colored ascent sum
$\sum_{t_j \neq 0} \lvert\{i < j \mid \pi.\mathrm{perm}\ i < \pi.\mathrm{perm}\ j\}\rvert$
of `π : ColoredPerm c n`. -/
def bremkeAscentSum {c n : ℕ} (π : ColoredPerm c n) : ℕ :=
  ∑ j : Fin n, if (π.color j).val ≠ 0 then
    (Finset.univ.filter fun i : Fin n ↦ i < j ∧ π.perm i < π.perm j).card
  else 0

lemma bremkeAscentSum_def {c n : ℕ} (π : ColoredPerm c n) :
    π.bremkeAscentSum = ∑ j : Fin n, if (π.color j).val ≠ 0 then
      (Finset.univ.filter fun i : Fin n ↦ i < j ∧ π.perm i < π.perm j).card
    else 0 := by rfl

/-- Every colored permutation on `Fin 0` has `bremkeAscentSum = 0`. -/
@[simp, grind =] theorem bremkeAscentSum_zero {c : ℕ} (π : ColoredPerm c 0) :
    π.bremkeAscentSum = 0 := by
  simp [bremkeAscentSum_def]

/-- The identity colored permutation has `bremkeAscentSum = 0`. -/
@[simp, grind =] theorem bremkeAscentSum_one (c n : ℕ) [NeZero c] :
    (1 : ColoredPerm c n).bremkeAscentSum = 0 := by
  simp [bremkeAscentSum_def]

/-- Every color-zero colored permutation `⟨σ, 0⟩` has `bremkeAscentSum = 0`. -/
@[simp, grind =] theorem bremkeAscentSum_of_color_zero {c n : ℕ} [NeZero c]
    (σ : Equiv.Perm (Fin n)) :
    (⟨σ, 0⟩ : ColoredPerm c n).bremkeAscentSum = 0 := by
  simp [bremkeAscentSum_def]

/-- Every `1`-colored permutation has `bremkeAscentSum = 0`. -/
@[simp, grind =] theorem bremkeAscentSum_of_c_one {n : ℕ} (π : ColoredPerm 1 n) :
    π.bremkeAscentSum = 0 := by
  simp [bremkeAscentSum_def, Fin.val_eq_zero]

private lemma card_filter_lt_perm_add_gt_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ i < σ j).card +
      (Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ j < σ i).card =
        (Finset.univ.filter fun i : Fin n ↦ i < j).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin n ↦ i < j) (fun i ↦ σ i < σ j)
  have h2 : ((Finset.univ.filter fun i : Fin n ↦ i < j).filter fun i ↦ ¬ σ i < σ j) =
      Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ j < σ i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact and_congr_right fun hi ↦
      ⟨fun hle ↦ lt_of_le_of_ne hle (σ.injective.ne hi.ne).symm, fun hlt ↦ hlt.le⟩
  rwa [Finset.filter_filter, h2] at hpart

/-- The sum `π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm` is bounded above by
`n.choose 2`. -/
theorem bremkeAscentSum_add_invCount_le {c n : ℕ} (π : ColoredPerm c n) :
    π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm ≤ n.choose 2 := by
  rw [bremkeAscentSum_def, PaperLib.Equiv.Perm.invCount_eq_card_filter, Finset.card_filter,
    Fintype.sum_prod_type_right]
  simp_rw [← Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  have hle : ∑ j : Fin n,
      ((if (π.color j).val ≠ 0 then
          (Finset.univ.filter fun i : Fin n ↦ i < j ∧ π.perm i < π.perm j).card else 0) +
        (Finset.univ.filter fun i : Fin n ↦ i < j ∧ π.perm j < π.perm i).card) ≤
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ i < j).card := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsplit := card_filter_lt_perm_add_gt_perm π.perm j
    split_ifs <;> omega
  refine hle.trans_eq ?_
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type_right
      (f := fun p : Fin n × Fin n ↦ if p.1 < p.2 then (1 : ℕ) else 0),
    ← Finset.card_filter, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The Bremke–Malle length function on `ColoredPerm c n`:
$L(\pi) = \mathrm{col}(\pi) + c \cdot \mathrm{bremkeAscentSum}(\pi) +
\mathrm{inv}(\lvert\pi\rvert)$. -/
def length {c n : ℕ} (π : ColoredPerm c n) : ℕ :=
  π.colorSum + c * π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm

lemma length_def {c n : ℕ} (π : ColoredPerm c n) :
    π.length = π.colorSum + c * π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm := by
  rfl

/-- Every colored permutation on `Fin 0` has length `0`. -/
@[simp, grind =] theorem length_zero {c : ℕ} (π : ColoredPerm c 0) : π.length = 0 := by
  rw [length_def, bremkeAscentSum_zero, mul_zero, add_zero, PaperLib.Equiv.Perm.invCount_zero,
    add_zero, colorSum_def]
  simp

/-- The identity colored permutation has length `0`. -/
@[simp, grind =] theorem length_one (c n : ℕ) [NeZero c] : (1 : ColoredPerm c n).length = 0 := by
  simp [length_def]

/-- The length of an uncolored permutation `⟨σ, 0⟩` equals `PaperLib.Equiv.Perm.invCount σ`. -/
@[simp, grind =] theorem length_of_color_zero {c n : ℕ} [NeZero c] (σ : Equiv.Perm (Fin n)) :
    (⟨σ, 0⟩ : ColoredPerm c n).length = PaperLib.Equiv.Perm.invCount σ := by
  rw [length_def, bremkeAscentSum_of_color_zero, mul_zero, add_zero, colorSum_def]
  simp

/-- Every `1`-colored permutation has length equal to `PaperLib.Equiv.Perm.invCount π.perm`. -/
@[simp, grind =] theorem length_of_c_one {n : ℕ} (π : ColoredPerm 1 n) :
    π.length = PaperLib.Equiv.Perm.invCount π.perm := by
  simp [length_def]

/-- A colored permutation has Bremke–Malle length `0` if and only if it is the identity `1`. -/
@[simp, grind =] theorem length_eq_zero_iff {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    π.length = 0 ↔ π = 1 := by
  constructor
  · intro h
    rw [length_def, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at h
    have hperm : π.perm = 1 := PaperLib.Equiv.Perm.invCount_eq_zero_iff.mp h.2
    have hcol : π.color = 0 := by
      have hs := h.1.1
      rw [colorSum_def, Finset.sum_eq_zero_iff] at hs
      funext i
      exact Fin.ext (hs i (Finset.mem_univ i))
    exact ColoredPerm.ext hperm hcol
  · rintro rfl; exact length_one c n

/-- Sharp upper bound on the Bremke–Malle length: `π.length ≤ c * n.choose 2 + n * (c - 1)`. -/
theorem length_le {c n : ℕ} (π : ColoredPerm c n) :
    π.length ≤ c * n.choose 2 + n * (c - 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [length_zero]
    · exact Fin.elim0 (π.color ⟨0, hn⟩)
  · have hcol := π.colorSum_le
    have hasc := π.bremkeAscentSum_add_invCount_le
    have hmul :
        c * π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm ≤ c * n.choose 2 := by
      calc c * π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm
          ≤ c * π.bremkeAscentSum + c * PaperLib.Equiv.Perm.invCount π.perm := by
            gcongr; exact Nat.le_mul_of_pos_left _ hc
        _ = c * (π.bremkeAscentSum + PaperLib.Equiv.Perm.invCount π.perm) := by rw [mul_add]
        _ ≤ c * n.choose 2 := Nat.mul_le_mul_left c hasc
    rw [length_def]
    omega

end BremkeMalleLength

section SignedPermBridgeAndParity

/-- At `c = 2`, the Bremke–Malle length on `ColoredPerm 2 n` agrees with the type-$B_n$ Coxeter
inversion count on `SignedPerm n` under `ColoredPerm.equivSignedPerm`. -/
theorem equivSignedPerm_invCount {n : ℕ} (π : ColoredPerm 2 n) :
    (equivSignedPerm n π).invCount = π.length := by
  have hterm : ∀ i : Fin n, (equivSignedPerm n π).invEntry i =
      (π.color i.rev).val +
      2 * (if (π.color i.rev).val ≠ 0 then
        (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ π.perm j < π.perm i.rev).card else 0) +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ π.perm i.rev < π.perm j).card := by
    intro i
    have hf1 :
        (Finset.univ.filter fun j : Fin n ↦
          j < i.rev ∧ (equivSignedPerm n π).perm j < (equivSignedPerm n π).perm i.rev) =
        Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ π.perm j < π.perm i.rev :=
      Finset.filter_congr fun j _ ↦ by rw [equivSignedPerm_perm]
    have hf2 :
        (Finset.univ.filter fun j : Fin n ↦
          j < i.rev ∧ (equivSignedPerm n π).perm i.rev < (equivSignedPerm n π).perm j) =
        Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ π.perm i.rev < π.perm j :=
      Finset.filter_congr fun j _ ↦ by rw [equivSignedPerm_perm]
    have hlt := (π.color i.rev).isLt
    rw [SignedPerm.invEntry_eq, hf1, hf2, equivSignedPerm_sign]
    rcases (by omega : (π.color i.rev).val = 0 ∨ (π.color i.rev).val = 1) with hc | hc
    · have h0 : π.color i.rev = 0 := Fin.ext hc
      simp [h0]
    · have h1 : π.color i.rev = 1 := Fin.ext hc
      simp [h1]
  rw [← SignedPerm.sum_invEntry_eq_invCount (equivSignedPerm n π)]
  simp_rw [hterm]
  refine (Fintype.sum_equiv (Fin.revPerm : Fin n ≃ Fin n)
    (fun i ↦ (π.color i.rev).val +
      2 * (if (π.color i.rev).val ≠ 0 then
        (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ π.perm j < π.perm i.rev).card else 0) +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ π.perm i.rev < π.perm j).card)
    (fun p : Fin n ↦ (π.color p).val +
      2 * (if (π.color p).val ≠ 0 then
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ π.perm j < π.perm p).card else 0) +
      (Finset.univ.filter fun j : Fin n ↦ j < p ∧ π.perm p < π.perm j).card)
    fun _ ↦ rfl).trans ?_
  simp_rw [Finset.sum_add_distrib]
  rw [← colorSum_def, ← Finset.mul_sum, ← bremkeAscentSum_def, length_def]
  congr 1
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type_right (f := fun p : Fin n × Fin n ↦
      if p.1 < p.2 ∧ π.perm p.2 < π.perm p.1 then (1 : ℕ) else 0),
    ← Finset.card_filter, PaperLib.Equiv.Perm.invCount_eq_card_filter]

/-- At `c = 2`, the length of `(equivSignedPerm n).symm w` equals `w.invCount`. -/
theorem length_equivSignedPerm_symm {n : ℕ} (w : SignedPerm n) :
    ((equivSignedPerm n).symm w).length = w.invCount := by
  rw [← equivSignedPerm_invCount, MulEquiv.apply_symm_apply]

/-- Parity reduction for even `c`:
`π.length ≡ π.colorSum + PaperLib.Equiv.Perm.invCount π.perm [MOD 2]`. -/
theorem length_mod_two_of_even {c n : ℕ} (hc : Even c) (π : ColoredPerm c n) :
    π.length ≡ π.colorSum + PaperLib.Equiv.Perm.invCount π.perm [MOD 2] := by
  obtain ⟨k, rfl⟩ := hc
  have hmul : (k + k) * π.bremkeAscentSum = 2 * (k * π.bremkeAscentSum) := by ring
  rw [length_def, Nat.ModEq, hmul, add_right_comm, Nat.add_mul_mod_self_left]

/-- Alternating sign identity for even `c`: in any ring `R`,
`(-1 : R) ^ π.length = (-1 : R) ^ (π.colorSum + PaperLib.Equiv.Perm.invCount π.perm)`. -/
theorem neg_one_pow_length_of_even {R : Type*} [Ring R] {c n : ℕ} (hc : Even c)
    (π : ColoredPerm c n) :
    (-1 : R) ^ π.length = (-1 : R) ^ (π.colorSum + PaperLib.Equiv.Perm.invCount π.perm) := by
  obtain ⟨k, rfl⟩ := hc
  have hmul : (k + k) * π.bremkeAscentSum = 2 * (k * π.bremkeAscentSum) := by ring
  rw [length_def, hmul, add_right_comm, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

end SignedPermBridgeAndParity

section InsertLastAndMahonian

/-- Inserting a new maximum-index entry `(j, t)` at the last position `Fin.last n` of
`π : ColoredPerm c n`, mapping the remaining values `Fin n` order-preservingly into
`Fin (n + 1) \ {j}` via `j.succAbove`. -/
def insertLast {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1)) (t : Fin c) :
    ColoredPerm c (n + 1) where
  perm := SignedPerm.insertLastPerm ⟨π.perm, fun _ ↦ false⟩ j
  color := Fin.lastCases t π.color

lemma insertLast_def {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1)) (t : Fin c) :
    insertLast π j t =
      ⟨SignedPerm.insertLastPerm ⟨π.perm, fun _ ↦ false⟩ j, Fin.lastCases t π.color⟩ := by
  rfl

@[simp, grind =] lemma insertLast_perm_last {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) :
    (insertLast π j t).perm (Fin.last n) = j := by
  rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_perm_castSucc {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) (k : Fin n) :
    (insertLast π j t).perm k.castSucc = j.succAbove (π.perm k) := by
  rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_color_last {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) :
    (insertLast π j t).color (Fin.last n) = t := by
  rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_color_castSucc {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) (k : Fin n) :
    (insertLast π j t).color k.castSucc = π.color k := by
  rw [insertLast_def]; simp

/-- The canonical embedding `embedSucc π` coincides with `insertLast π (Fin.last n) 0`. -/
theorem embedSucc_eq_insertLast {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    embedSucc π = insertLast π (Fin.last n) 0 := by
  refine ColoredPerm.ext (Equiv.Perm.ext (Fin.lastCases ?_ fun k ↦ ?_))
    (funext (Fin.lastCases ?_ fun k ↦ ?_)) <;> simp

/-- Color sum of `insertLast π j t`. -/
@[simp, grind =] theorem insertLast_colorSum {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) :
    (insertLast π j t).colorSum = π.colorSum + t.val := by
  rw [colorSum_def, colorSum_def, Fin.sum_univ_castSucc]
  simp

/-- Bremke–Malle ascent sum shift under `insertLast`: adding `(j, t)` at `Fin.last n` adds
`j.val` when `t.val ≠ 0` and `0` when `t.val = 0`. -/
theorem bremkeAscentSum_insertLast {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) :
    (insertLast π j t).bremkeAscentSum =
      π.bremkeAscentSum + if t.val = 0 then 0 else j.val := by
  rw [bremkeAscentSum_def, bremkeAscentSum_def, Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin n,
      (Finset.univ.filter fun i : Fin (n + 1) ↦
        i < k.castSucc ∧ (insertLast π j t).perm i < (insertLast π j t).perm k.castSucc).card =
      (Finset.univ.filter fun a : Fin n ↦ a < k ∧ π.perm a < π.perm k).card := fun k ↦
    (Finset.card_bij (fun a _ ↦ a.castSucc)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr ha.1, by simpa using ha.2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.1.ne_top
        simp only [insertLast_perm_castSucc, Fin.succAbove_lt_succAbove_iff] at hi
        exact ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mp hi.1, hi.2⟩, rfl⟩)).symm
  have hlast :
      (Finset.univ.filter fun i : Fin (n + 1) ↦
        i < Fin.last n ∧ (insertLast π j t).perm i < (insertLast π j t).perm (Fin.last n)).card =
      j.val := by
    have hbij :
        (Finset.univ.filter fun i : Fin (n + 1) ↦
          i < Fin.last n ∧
            (insertLast π j t).perm i < (insertLast π j t).perm (Fin.last n)).card =
          (Finset.univ.filter fun y : Fin n ↦ j.succAbove y < j).card :=
      (Finset.card_bij (fun y _ ↦ (π.perm.symm y).castSucc)
        (fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ⟨Fin.castSucc_lt_last _, by simpa using hy⟩)
        (fun _ _ _ _ h ↦ π.perm.symm.injective (Fin.castSucc_injective n h))
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.1.ne_top
          exact ⟨π.perm a, by simpa using hi.2, by simp⟩)).symm
    have hfilt : (Finset.univ.filter fun y : Fin n ↦ j.succAbove y < j) =
        Finset.univ.filter fun y : Fin n ↦ y.val < j.val := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAbove_lt_iff]; rfl
    rw [hbij, hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ j.isLt)]
  simp only [insertLast_color_castSucc, insertLast_color_last, hcast, hlast]
  by_cases ht : t.val = 0
  · simp [ht]
  · simp [ht]

/-- Underlying-permutation inversion shift under `insertLast`:
`PaperLib.Equiv.Perm.invCount (insertLast π j t).perm =`
`PaperLib.Equiv.Perm.invCount π.perm + (n - j.val)`. -/
theorem perm_invCount_insertLast {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1)) (t : Fin c) :
    PaperLib.Equiv.Perm.invCount (insertLast π j t).perm =
      PaperLib.Equiv.Perm.invCount π.perm + (n - j.val) := by
  let w : SignedPerm n := ⟨π.perm, fun _ ↦ false⟩
  let u : SignedPerm (n + 1) := SignedPerm.insertLast w j false
  have hu_perm : (insertLast π j t).perm = u.perm := by
    ext k
    induction k using Fin.lastCases <;> simp [u, w]
  have hw_pos : ∀ k : Fin n, ¬ w.IsNegative k := fun k ↦ by simp [w]
  have hu_pos : ∀ k : Fin (n + 1), ¬ u.IsNegative k := Fin.lastCases
    (by simp [u]) (fun k ↦ by simp [u, w])
  have hw_inv : w.invCount = PaperLib.Equiv.Perm.invCount π.perm :=
    SignedPerm.invCount_eq_perm_invCount_of_forall_not_isNegative hw_pos
  have hu_inv : u.invCount = PaperLib.Equiv.Perm.invCount (insertLast π j t).perm := by
    rw [hu_perm]
    exact SignedPerm.invCount_eq_perm_invCount_of_forall_not_isNegative hu_pos
  rw [← hu_inv, ← hw_inv, SignedPerm.invCount_insertLast w j false]
  simp [add_comm]

/-- Bremke–Malle length shift under last-coordinate insertion `insertLast`:
`(insertLast π j t).length = π.length + if t.val = 0 then n - j.val else
(n + 1) + (c - 1) * j.val + (t.val - 1)`. -/
theorem length_insertLast {c n : ℕ} (π : ColoredPerm c n) (j : Fin (n + 1)) (t : Fin c) :
    (insertLast π j t).length =
      π.length + if t.val = 0 then n - j.val else (n + 1) + (c - 1) * j.val + (t.val - 1) := by
  rw [length_def, length_def, insertLast_colorSum, bremkeAscentSum_insertLast,
    perm_invCount_insertLast]
  have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have htc : t.val < c := t.isLt
  by_cases ht : t.val = 0
  · simp only [ht, ↓reduceIte, add_zero]; omega
  · have hc : 1 ≤ c := by omega
    have hmul : c * j.val = (c - 1) * j.val + j.val := by
      calc c * j.val = ((c - 1) + 1) * j.val := by rw [Nat.sub_add_cancel hc]
        _ = (c - 1) * j.val + j.val := by rw [add_mul, one_mul]
    simp only [ht, ↓reduceIte, mul_add]
    omega

/-- Embedding via `embedSucc` preserves the Bremke–Malle length. -/
@[simp, grind =] theorem length_embedSucc {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).length = π.length := by
  rw [embedSucc_eq_insertLast, length_insertLast]
  simp

private lemma insertLast_injective (c n : ℕ) :
    Function.Injective (fun p : ColoredPerm c n × Fin (n + 1) × Fin c ↦
      insertLast p.1 p.2.1 p.2.2) := by
  rintro ⟨π₁, j₁, t₁⟩ ⟨π₂, j₂, t₂⟩ h
  have hj : j₁ = j₂ := by
    simpa only [insertLast_perm_last] using
      congrArg (fun u : ColoredPerm c (n + 1) ↦ u.perm (Fin.last n)) h
  have ht : t₁ = t₂ := by
    simpa only [insertLast_color_last] using
      congrArg (fun u : ColoredPerm c (n + 1) ↦ u.color (Fin.last n)) h
  subst hj ht
  refine Prod.ext (ColoredPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_)) rfl
  · exact Fin.succAbove_right_injective
      (by simpa only [insertLast_perm_castSucc] using
        congrArg (fun u : ColoredPerm c (n + 1) ↦ u.perm k.castSucc) h)
  · simpa only [insertLast_color_castSucc] using
      congrArg (fun u : ColoredPerm c (n + 1) ↦ u.color k.castSucc) h

/-- Canonical bijection `ColoredPerm c n × Fin (n + 1) × Fin c ≃ ColoredPerm c (n + 1)`
decomposing a colored permutation by its last coordinate `Fin.last n`. -/
noncomputable def insertLastEquiv (c n : ℕ) :
    ColoredPerm c n × Fin (n + 1) × Fin c ≃ ColoredPerm c (n + 1) :=
  Equiv.ofBijective
    (fun p : ColoredPerm c n × Fin (n + 1) × Fin c ↦ insertLast p.1 p.2.1 p.2.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨insertLast_injective c n, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ColoredPerm.card_eq, ColoredPerm.card_eq, Nat.factorial_succ, pow_succ]
    ring

@[simp, grind =] lemma insertLastEquiv_apply (c n : ℕ) (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) :
    insertLastEquiv c n (π, j, t) = insertLast π j t := by rfl

@[simp] lemma insertLastEquiv_symm_insertLast (c n : ℕ) (π : ColoredPerm c n) (j : Fin (n + 1))
    (t : Fin c) :
    (insertLastEquiv c n).symm (insertLast π j t) = (π, j, t) :=
  (insertLastEquiv c n).symm_apply_apply (π, j, t)

private def insertLengthDelta (c n : ℕ) (j : Fin (n + 1)) (t : Fin c) : Fin (c * (n + 1)) :=
  ⟨if t.val = 0 then n - j.val else (n + 1) + (c - 1) * j.val + (t.val - 1), by
    have hj := j.isLt
    have ht := t.isLt
    have hc : 1 ≤ c := by omega
    split_ifs with h
    · calc n - j.val < n + 1 := by omega
        _ = 1 * (n + 1) := (one_mul _).symm
        _ ≤ c * (n + 1) := Nat.mul_le_mul_right _ hc
    · have hjle : j.val ≤ n := Nat.le_of_lt_succ hj
      have h1 : (c - 1) * j.val ≤ (c - 1) * n := Nat.mul_le_mul_left _ hjle
      have h2 : (n + 1) + (c - 1) * j.val + (t.val - 1) <
          (n + 1) + (c - 1) * n + (c - 1) := by omega
      have h3 : (n + 1) + (c - 1) * n + (c - 1) = c * (n + 1) := by zify [hc]; ring
      omega⟩

private lemma insertLengthDelta_injective (c n : ℕ) :
    Function.Injective (Function.uncurry (insertLengthDelta c n)) := by
  intro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
  have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
  have hv :
      (if t₁.val = 0 then n - j₁.val else (n + 1) + (c - 1) * j₁.val + (t₁.val - 1)) =
      if t₂.val = 0 then n - j₂.val else (n + 1) + (c - 1) * j₂.val + (t₂.val - 1) := by
    simpa [insertLengthDelta] using congrArg Fin.val h
  rw [Prod.mk.injEq]
  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
  · simp only [h1, h2, ↓reduceIte] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · simp only [h1, h2, ↓reduceIte] at hv; omega
  · simp only [h1, h2, ↓reduceIte] at hv; omega
  · simp only [h1, h2, ↓reduceIte] at hv
    have hj_eq : j₁.val = j₂.val := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exfalso
        have hstep : (c - 1) * j₁.val + (c - 1) ≤ (c - 1) * j₂.val := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · exact heq
      · exfalso
        have hstep : (c - 1) * j₂.val + (c - 1) ≤ (c - 1) * j₁.val := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgt
        omega
    exact ⟨Fin.ext hj_eq, Fin.ext (by rw [hj_eq] at hv; omega)⟩

private noncomputable def insertLengthDeltaEquiv (c n : ℕ) :
    Fin (n + 1) × Fin c ≃ Fin (c * (n + 1)) :=
  Equiv.ofBijective (Function.uncurry (insertLengthDelta c n)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨insertLengthDelta_injective c n, by simp [mul_comm]⟩

/-- Mahonian generating polynomial for the Bremke–Malle length over any commutative semiring `R`:
$\sum_{\pi \in G_{c,n}} q^{L(\pi)} = \prod_{i=1}^n [ci]_q$. -/
theorem sum_pow_length {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∑ π : ColoredPerm c n, q ^ π.length) = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (c * i) := by
  induction n with
  | zero =>
    have hcard : Fintype.card (ColoredPerm c 0) = 1 := by simp
    simp [hcard]
  | succ n ih =>
    rw [← (insertLastEquiv c n).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ π : ColoredPerm c n,
        (∑ x : Fin (n + 1) × Fin c, q ^ (insertLastEquiv c n (π, x)).length) =
          q ^ π.length * QAnalogue.qInt q (c * (n + 1)) := by
      intro π
      simp_rw [show ∀ x : Fin (n + 1) × Fin c,
          insertLastEquiv c n (π, x) = insertLast π x.1 x.2 from fun _ ↦ rfl,
        length_insertLast, pow_add, ← Finset.mul_sum]
      congr 1
      calc (∑ x : Fin (n + 1) × Fin c,
              q ^ if x.2.val = 0 then n - x.1.val else (n + 1) + (c - 1) * x.1.val + (x.2.val - 1))
          = ∑ r : Fin (c * (n + 1)), q ^ r.val :=
            Fintype.sum_equiv (insertLengthDeltaEquiv c n) _ _ fun ⟨_, _⟩ ↦ rfl
        _ = QAnalogue.qInt q (c * (n + 1)) := by
            rw [Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
    simp_rw [hstep, ← Finset.sum_mul, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

end InsertLastAndMahonian

section TildeInv

/-- The Ahmia–Ramírez–Villamizar inversion statistic
$\widetilde{\mathrm{inv}}(\pi) = c \cdot \mathrm{inv}(\lvert\pi\rvert) + \mathrm{col}(\pi)$
on `ColoredPerm c n`. -/
def tildeInv {c n : ℕ} (π : ColoredPerm c n) : ℕ :=
  c * PaperLib.Equiv.Perm.invCount π.perm + π.colorSum

lemma tildeInv_def {c n : ℕ} (π : ColoredPerm c n) :
    π.tildeInv = c * PaperLib.Equiv.Perm.invCount π.perm + π.colorSum := by rfl

/-- Every colored permutation on `Fin 0` has `tildeInv = 0`. -/
@[simp, grind =] theorem tildeInv_zero {c : ℕ} (π : ColoredPerm c 0) : π.tildeInv = 0 := by
  rw [tildeInv_def, PaperLib.Equiv.Perm.invCount_zero, mul_zero, zero_add, colorSum_def]
  simp

/-- The identity colored permutation has `tildeInv = 0`. -/
@[simp, grind =] theorem tildeInv_one (c n : ℕ) [NeZero c] :
    (1 : ColoredPerm c n).tildeInv = 0 := by
  simp [tildeInv_def]

/-- For an uncolored permutation `⟨σ, 0⟩`, `tildeInv` equals
`c * PaperLib.Equiv.Perm.invCount σ`. -/
@[simp, grind =] theorem tildeInv_of_color_zero {c n : ℕ} [NeZero c] (σ : Equiv.Perm (Fin n)) :
    (⟨σ, 0⟩ : ColoredPerm c n).tildeInv = c * PaperLib.Equiv.Perm.invCount σ := by
  rw [tildeInv_def, colorSum_def]
  simp

/-- For `c = 1`, `tildeInv` coincides with `PaperLib.Equiv.Perm.invCount π.perm`. -/
@[simp, grind =] theorem tildeInv_of_c_one {n : ℕ} (π : ColoredPerm 1 n) :
    π.tildeInv = PaperLib.Equiv.Perm.invCount π.perm := by
  simp [tildeInv_def]

/-- A colored permutation has `tildeInv = 0` if and only if it is the identity `1`. -/
@[simp, grind =] theorem tildeInv_eq_zero_iff {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    π.tildeInv = 0 ↔ π = 1 := by
  constructor
  · intro h
    rw [tildeInv_def, Nat.add_eq_zero_iff, mul_eq_zero] at h
    have hperm : π.perm = 1 :=
      PaperLib.Equiv.Perm.invCount_eq_zero_iff.mp (h.1.resolve_left (NeZero.ne c))
    have hcol : π.color = 0 := by
      have hs := h.2
      rw [colorSum_def, Finset.sum_eq_zero_iff] at hs
      funext i
      exact Fin.ext (hs i (Finset.mem_univ i))
    exact ColoredPerm.ext hperm hcol
  · rintro rfl; exact tildeInv_one c n

/-- Sharp upper bound on `tildeInv`: `π.tildeInv ≤ c * n.choose 2 + n * (c - 1)`. -/
theorem tildeInv_le {c n : ℕ} (π : ColoredPerm c n) :
    π.tildeInv ≤ c * n.choose 2 + n * (c - 1) := by
  rw [tildeInv_def]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left c (PaperLib.Equiv.Perm.invCount_le_choose_two π.perm)) π.colorSum_le

/-- Embedding via `embedSucc` preserves `tildeInv`. -/
@[simp, grind =] theorem tildeInv_embedSucc {c n : ℕ} [NeZero c] (π : ColoredPerm c n) :
    (embedSucc π).tildeInv = π.tildeInv := by
  rw [tildeInv_def, tildeInv_def, embedSucc_colorSum, embedSucc_eq_insertLast,
    perm_invCount_insertLast, Fin.val_last, Nat.sub_self, add_zero]

/-- Mahonian generating polynomial for `tildeInv` over any commutative semiring `R`:
$\sum_{\pi \in G_{c,n}} q^{\widetilde{\mathrm{inv}}(\pi)} = \prod_{i=1}^n [ci]_q$. -/
theorem sum_pow_tildeInv {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∑ π : ColoredPerm c n, q ^ π.tildeInv) = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (c * i) := by
  rw [← (equivProd c n).symm.sum_comp, Fintype.sum_prod_type]
  have hprod :
      (∑ σ : Equiv.Perm (Fin n), ∑ t : Fin n → Fin c,
        q ^ ((equivProd c n).symm (σ, t)).tildeInv) =
      (∑ σ : Equiv.Perm (Fin n), (q ^ c) ^ PaperLib.Equiv.Perm.invCount σ) *
        ∑ t : Fin n → Fin c, ∏ i : Fin n, q ^ (t i).val := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [tildeInv_def, equivProd_symm_apply, colorSum_def, pow_add, pow_mul,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, PaperLib.Equiv.Perm.sum_pow_invCount (q ^ c) n]
  have hcol : (∑ t : Fin n → Fin c, ∏ i : Fin n, q ^ (t i).val) =
      ∏ _i ∈ Finset.Icc 1 n, QAnalogue.qInt q c := by
    rw [← Fintype.prod_sum fun (_ : Fin n) (x : Fin c) ↦ q ^ x.val]
    simp only [Fin.sum_univ_eq_sum_range, ← QAnalogue.qInt_def, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcol, mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (QAnalogue.qInt_mul q c i).symm

/-- Generating-polynomial equidistribution of `ColoredPerm.length` and `ColoredPerm.tildeInv`
over any commutative semiring `R`. -/
theorem sum_pow_length_eq_sum_pow_tildeInv {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∑ π : ColoredPerm c n, q ^ π.length) = ∑ π : ColoredPerm c n, q ^ π.tildeInv := by
  rw [sum_pow_length, sum_pow_tildeInv]

/-- Fiberwise equidistribution of `ColoredPerm.length` and `ColoredPerm.tildeInv` on
`ColoredPerm c n`. -/
theorem card_filter_length_eq_card_filter_tildeInv (c n k : ℕ) :
    (Finset.univ.filter fun π : ColoredPerm c n ↦ π.length = k).card =
      (Finset.univ.filter fun π : ColoredPerm c n ↦ π.tildeInv = k).card := by
  have hpoly := congrArg (fun p : Polynomial ℕ ↦ p.coeff k)
    (sum_pow_length_eq_sum_pow_tildeInv (Polynomial.X : Polynomial ℕ) c n)
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]
    using hpoly

private lemma neg_val_eq_of_le_two {c : ℕ} [NeZero c] (hc : c ≤ 2) (x : Fin c) :
    (-x).val = x.val := by
  have hcpos : 0 < c := NeZero.pos c
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · fin_cases x; rfl
  · fin_cases x <;> rfl

/-- When `c ≤ 2` (with `[NeZero c]`), `tildeInv` is invariant under group inversion:
`π⁻¹.tildeInv = π.tildeInv`. -/
theorem tildeInv_inv_eq_of_le_two {c n : ℕ} [NeZero c] (hc : c ≤ 2) (π : ColoredPerm c n) :
    π⁻¹.tildeInv = π.tildeInv := by
  rw [tildeInv_def, tildeInv_def, inv_perm, PaperLib.Equiv.Perm.invCount_inv]
  congr 1
  rw [colorSum_def, colorSum_def]
  simp_rw [inv_color, neg_val_eq_of_le_two hc]
  exact Fintype.sum_equiv π.perm⁻¹ (fun i ↦ (π.color (π.perm⁻¹ i)).val)
    (fun j ↦ (π.color j).val) fun _ ↦ rfl

/-- For every `c ≥ 3` and `n ≥ 1`, there exists `π : ColoredPerm c n` with
`π⁻¹.tildeInv ≠ π.tildeInv`. -/
theorem exists_tildeInv_inv_ne {c n : ℕ} [NeZero c] (hc : 3 ≤ c) (hn : 1 ≤ n) :
    ∃ π : ColoredPerm c n, π⁻¹.tildeInv ≠ π.tildeInv := by
  let i₀ : Fin n := ⟨0, hn⟩
  let t₁ : Fin c := ⟨1, by omega⟩
  let π : ColoredPerm c n := ⟨1, fun i ↦ if i = i₀ then t₁ else 0⟩
  have hcol : π.colorSum = 1 := by
    rw [colorSum_def]
    have hpt : (∑ i : Fin n, (π.color i).val) = ∑ i : Fin n, if i = i₀ then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [π]; split_ifs <;> simp [t₁]
    rw [hpt, Finset.sum_ite_eq']
    simp
  have hcol_inv : π⁻¹.colorSum = c - 1 := by
    rw [colorSum_def]
    have hpt : (∑ i : Fin n, (π⁻¹.color i).val) = ∑ i : Fin n, if i = i₀ then c - 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inv_color]
        change (-(if i = i₀ then t₁ else 0)).val = if i = i₀ then c - 1 else 0
        split_ifs with h
        · have ht1 : t₁ ≠ 0 := fun he ↦ by
            have := congrArg Fin.val he; dsimp [t₁] at this; omega
          rw [Fin.val_neg, ite_eq_right ht1]
        · simp
    rw [hpt, Finset.sum_ite_eq']
    simp
  refine ⟨π, ?_⟩
  rw [tildeInv_def, tildeInv_def, inv_perm, PaperLib.Equiv.Perm.invCount_inv, hcol, hcol_inv]
  omega

end TildeInv

section Witnesses

/-- Concrete `ColoredPerm 4 5` witness: $\pi = 2^{[3]} 1^{[1]} 3 4^{[2]} 5 \in G_{4,5}$ has
`colorSum = 6`, `bremkeAscentSum = 3`, `PaperLib.Equiv.Perm.invCount π.perm = 1`, `length = 19`,
and `tildeInv = 10`. -/
private theorem length_witness_finFourFive :
    let π : ColoredPerm 4 5 :=
      ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 3 else if i = 1 then 1 else if i = 3 then 2 else 0⟩
    π.colorSum = 6 ∧ π.bremkeAscentSum = 3 ∧ PaperLib.Equiv.Perm.invCount π.perm = 1 ∧
      π.length = 19 ∧ π.tildeInv = 10 := by
  intro π
  rw [length_def, tildeInv_def, colorSum_def, bremkeAscentSum_def,
    PaperLib.Equiv.Perm.invCount_eq_card_filter]
  decide

/-- Concrete `ColoredPerm 3 2` witnesses verifying `length`, `tildeInv`, and inversion asymmetry
of `tildeInv`: $1\,2^{[1]}$ has `length = 4`, `tildeInv = 1`, and $(1\,2^{[1]})^{-1}$ has
`tildeInv = 2`, while $2^{[2]}\,1^{[1]}$ has `length = 4` and `tildeInv = 6`. -/
private theorem length_tildeInv_witness_finThreeTwo :
    let π₁ : ColoredPerm 3 2 := ⟨1, fun i ↦ if i = 1 then 1 else 0⟩
    let π₂ : ColoredPerm 3 2 := ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 2 else 1⟩
    π₁.length = 4 ∧ π₁.tildeInv = 1 ∧ π₁⁻¹.tildeInv = 2 ∧ π₁⁻¹.tildeInv ≠ π₁.tildeInv ∧
      π₂.length = 4 ∧ π₂.tildeInv = 6 := by
  intro π₁ π₂
  rw [length_def, length_def, tildeInv_def, tildeInv_def, tildeInv_def, colorSum_def, colorSum_def,
    colorSum_def, bremkeAscentSum_def, bremkeAscentSum_def,
    PaperLib.Equiv.Perm.invCount_eq_card_filter, PaperLib.Equiv.Perm.invCount_eq_card_filter,
    PaperLib.Equiv.Perm.invCount_eq_card_filter]
  decide

/-- Concrete `ColoredPerm 2 2` witnesses: $2^{[1]}\,1$ has `length = 2` matching
`(equivSignedPerm 2 π).invCount` and `tildeInv = 3 = π⁻¹.tildeInv`, while $1\,2^{[1]}$ has
`length = 3` and `tildeInv = 1`. -/
private theorem length_equivSignedPerm_witness_finTwoTwo :
    let π₁ : ColoredPerm 2 2 := ⟨Equiv.swap 0 1, fun i ↦ if i = 0 then 1 else 0⟩
    let π₂ : ColoredPerm 2 2 := ⟨1, fun i ↦ if i = 1 then 1 else 0⟩
    π₁.length = 2 ∧ (equivSignedPerm 2 π₁).invCount = 2 ∧
      π₁.tildeInv = 3 ∧ π₁⁻¹.tildeInv = π₁.tildeInv ∧
      π₂.length = 3 ∧ π₂.tildeInv = 1 := by
  intro π₁ π₂
  refine ⟨?_, ?_, ?_, tildeInv_inv_eq_of_le_two le_rfl π₁, ?_, ?_⟩
  · rw [length_def, colorSum_def, bremkeAscentSum_def,
      PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  · rw [equivSignedPerm_invCount, length_def, colorSum_def, bremkeAscentSum_def,
      PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  · rw [tildeInv_def, colorSum_def, PaperLib.Equiv.Perm.invCount_eq_card_filter]; decide
  · rw [length_def, colorSum_def, bremkeAscentSum_def,
      PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  · rw [tildeInv_def, colorSum_def, PaperLib.Equiv.Perm.invCount_eq_card_filter]; decide

end Witnesses

end PaperLib.ColoredPerm
