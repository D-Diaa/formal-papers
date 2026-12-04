module

public import PaperLib.RepresentationTheory.Braid.KrammerBurauSquare.LinearEquiv
public import PaperLib.RepresentationTheory.Braid.SquierForm
public import PaperLib.RepresentationTheory.Tensor.BinarySquare

/-!
# Row-Pairing Evaluation for the Divided-Power Symmetric Square Action

This module establishes the coordinate-level action of the elementary braid generator `sigma i` in
`(reducedBurauColRep n q).symmetricTensorsSubrep` on the basis images
`krammerToSymmetricTensorsVec q p`, decomposing the rank-one perturbation through the linear
row-pairing vector `rowPairVec` and quadratic diagonal pairing `rowPairDiag`, and evaluating both
across all seven relative-position cases of a strand pair `p` against `{strand i, strandSucc i}`.

## Main declarations

- `TauCeti.BraidGroup.rowPairVec`, `TauCeti.BraidGroup.rowPairDiag`: linear and quadratic
  contractions of the `i`-th reduced Burau column row `reducedBurauColRow (q : R) i` against the
  pure-tensor coordinates of `krammerToSymmetricTensorsVec q p`.
- `TauCeti.BraidGroup.tensorCoord_subrep_sigma_krammerVec`: explicit `(r, s)` coordinate formula
  for `(reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)` applied to
  `krammerToSymmetricTensorsVec q p` in terms of `rowPairVec` and `rowPairDiag`.
- `TauCeti.BraidGroup.rowPairVec_of_disjoint`, `TauCeti.BraidGroup.rowPairDiag_of_disjoint`,
  `TauCeti.BraidGroup.rowPairVec_adjPair`, `TauCeti.BraidGroup.rowPairDiag_adjPair`,
  `TauCeti.BraidGroup.rowPairVec_of_straddle`, `TauCeti.BraidGroup.rowPairDiag_of_straddle`,
  `TauCeti.BraidGroup.rowPairVec_of_lt_eq_strand`,
  `TauCeti.BraidGroup.rowPairDiag_of_lt_eq_strand`,
  `TauCeti.BraidGroup.rowPairVec_of_lt_eq_strandSucc`,
  `TauCeti.BraidGroup.rowPairDiag_of_lt_eq_strandSucc`,
  `TauCeti.BraidGroup.rowPairVec_of_eq_strand_lt`,
  `TauCeti.BraidGroup.rowPairDiag_of_eq_strand_lt`,
  `TauCeti.BraidGroup.rowPairVec_of_eq_strandSucc_lt`,
  `TauCeti.BraidGroup.rowPairDiag_of_eq_strandSucc_lt`:
  closed-form evaluations of `rowPairVec` and `rowPairDiag` across all seven strand-pair positions.
-/

public section

open scoped TensorProduct
open Matrix TauCeti.KnotTheory

namespace TauCeti.BraidGroup

section KrammerBurauSquare

variable {R : Type*} [CommRing R]

private theorem tensorCoord_map_reducedBurauColRep_sigma {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    (z : (Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) (r s : Fin (n - 1)) :
    tensorCoordLinearMap r s
      (TensorProduct.map (reducedBurauColRep n q (sigma i))
        (reducedBurauColRep n q (sigma i)) z) =
      tensorCoordLinearMap r s z -
        (if r = i then
          ∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * tensorCoordLinearMap a s z
         else 0) -
        (if s = i then
          ∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b * tensorCoordLinearMap r b z
         else 0) +
        (if r = i ∧ s = i then
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            reducedBurauColRow (q : R) i a * reducedBurauColRow (q : R) i b *
              tensorCoordLinearMap a b z
         else 0) := by
  let L : ((Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) →ₗ[R] R :=
    (tensorCoordLinearMap r s).comp
      (TensorProduct.map (reducedBurauColRep n q (sigma i))
        (reducedBurauColRep n q (sigma i)))
  let R_map : ((Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) →ₗ[R] R :=
    tensorCoordLinearMap r s -
      (if r = i then
        ∑ a : Fin (n - 1), (reducedBurauColRow (q : R) i a) • tensorCoordLinearMap a s
       else 0) -
      (if s = i then
        ∑ b : Fin (n - 1), (reducedBurauColRow (q : R) i b) • tensorCoordLinearMap r b
       else 0) +
      (if r = i ∧ s = i then
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          (reducedBurauColRow (q : R) i a * reducedBurauColRow (q : R) i b) •
            tensorCoordLinearMap a b
       else 0)
  suffices hLR : L = R_map by
    have hz := DFunLike.congr_fun hLR z
    simp only [L, R_map, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply] at hz
    rw [hz]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
    · split_ifs <;> simp [LinearMap.sum_apply, smul_eq_mul]
    · split_ifs <;> simp [LinearMap.sum_apply, smul_eq_mul]
    · split_ifs <;> simp [LinearMap.sum_apply, smul_eq_mul, mul_assoc]
  apply TensorProduct.ext'
  intro u v
  simp only [L, R_map, LinearMap.comp_apply, TensorProduct.map_tmul,
    reducedBurauColRep_sigma_apply, tensorCoordLinearMap_tmul,
    LinearMap.add_apply, LinearMap.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, dotProduct]
  by_cases hri : r = i <;> by_cases hsi : s = i
  · simp only [hri, hsi, and_self, ↓reduceIte, LinearMap.sum_apply, LinearMap.smul_apply,
      tensorCoordLinearMap_tmul, smul_eq_mul]
    have h1 : (∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * (u a * v i)) =
        (∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * u a) * v i := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have h2 : (∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b * (u i * v b)) =
        u i * (∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b * v b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    have h3 : (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
        reducedBurauColRow (q : R) i a * reducedBurauColRow (q : R) i b * (u a * v b)) =
        (∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * u a) *
          (∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b * v b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1, h2, h3]; ring
  · simp only [hri, hsi, and_false, ↓reduceIte, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, tensorCoordLinearMap_tmul, smul_eq_mul]
    have h1 : (∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * (u a * v s)) =
        (∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * u a) * v s := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1]; ring
  · simp only [hri, hsi, false_and, ↓reduceIte, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, tensorCoordLinearMap_tmul, smul_eq_mul]
    have h2 : (∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b * (u r * v b)) =
        u r * (∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b * v b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h2]; ring
  · simp [hri, hsi]

private theorem sum_reducedBurauColRow_mul {n : ℕ} (t : R) (i : Fin (n - 1))
    (f : Fin (n - 1) → R) :
    (∑ a : Fin (n - 1), reducedBurauColRow t i a * f a) =
      (if hi0 : 1 ≤ (i : ℕ) then -f ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (t + 1) * f i +
        (if hi1 : (i : ℕ) + 1 < n - 1 then -t * f ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  have hterm : ∀ a : Fin (n - 1),
      reducedBurauColRow t i a * f a =
        (if (a : ℕ) + 1 = (i : ℕ) then -f a else 0) +
          (if a = i then (t + 1) * f a else 0) +
          (if (i : ℕ) + 1 = (a : ℕ) then -t * f a else 0) := by
    intro a
    by_cases heq : a = i
    · subst heq; simp
    · by_cases hprev : (a : ℕ) + 1 = (i : ℕ)
      · have hnext : ¬ ((i : ℕ) + 1 = (a : ℕ)) := by omega
        rw [reducedBurauColRow_of_succ_rev t hprev]
        simp [heq, hprev, hnext]
      · by_cases hnext : (i : ℕ) + 1 = (a : ℕ)
        · rw [reducedBurauColRow_of_succ t hnext]
          simp [heq, hprev, hnext]
        · have hdist : (i : ℕ) + 2 ≤ a ∨ (a : ℕ) + 2 ≤ i := by omega
          rw [reducedBurauColRow_of_not_adjacent t hdist]
          simp [heq, hprev, hnext]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases hi0 : 1 ≤ (i : ℕ)
    · rw [dite_eq_left hi0, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp [show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
      · intro a _ ha
        have hne : (a : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ ha (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hi0, Finset.sum_eq_zero]
      intro a _; have hne : (a : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [hne]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [hai]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · by_cases hi1 : (i : ℕ) + 1 < n - 1
    · rw [dite_eq_left hi1, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
      · simp
      · intro a _ ha
        have hne : (i : ℕ) + 1 ≠ (a : ℕ) := fun h ↦ ha (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hi1, Finset.sum_eq_zero]
      intro a _; have hne : (i : ℕ) + 1 ≠ (a : ℕ) := by have := a.isLt; omega
      simp [hne]

/-- Linear contraction of the `i`-th reduced Burau column row `reducedBurauColRow (q : R) i`
against the first tensor index of `krammerToSymmetricTensorsVec q p`, evaluated at column `c`. -/
def rowPairVec {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) (p : StrandPair n)
    (c : Fin (n - 1)) : R :=
  ∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a *
    tensorCoordLinearMap a c (krammerToSymmetricTensorsVec q p).1

/-- Definitional unfolding of `rowPairVec`. -/
theorem rowPairVec_def {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) (p : StrandPair n)
    (c : Fin (n - 1)) :
    rowPairVec q i p c =
      ∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a *
        tensorCoordLinearMap a c (krammerToSymmetricTensorsVec q p).1 := (rfl)

/-- Quadratic diagonal contraction of `reducedBurauColRow (q : R) i` against both tensor indices of
`krammerToSymmetricTensorsVec q p`. -/
def rowPairDiag {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) (p : StrandPair n) : R :=
  ∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * rowPairVec q i p a

/-- Definitional unfolding of `rowPairDiag`. -/
theorem rowPairDiag_def {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) (p : StrandPair n) :
    rowPairDiag q i p =
      ∑ a : Fin (n - 1), reducedBurauColRow (q : R) i a * rowPairVec q i p a := (rfl)

/-- Pure-tensor `(r, s)` coordinate of the `sigma i` action on `krammerToSymmetricTensorsVec q p`
inside `(reducedBurauColRep n q).symmetricTensorsSubrep`, expressed via `rowPairVec` and
`rowPairDiag`. -/
theorem tensorCoord_subrep_sigma_krammerVec {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    (p : StrandPair n) (r s : Fin (n - 1)) :
    tensorCoordLinearMap r s
      ((reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensorsVec q p)).1 =
      tensorCoordLinearMap r s (krammerToSymmetricTensorsVec q p).1 -
        (if r = i then rowPairVec q i p s else 0) -
        (if s = i then rowPairVec q i p r else 0) +
        (if r = i ∧ s = i then rowPairDiag q i p else 0) := by
  have hcoe : (((reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensorsVec q p)) : (Fin (n - 1) → R) ⊗[R] (Fin (n - 1) → R)) =
      TensorProduct.map (reducedBurauColRep n q (sigma i))
        (reducedBurauColRep n q (sigma i)) (krammerToSymmetricTensorsVec q p).1 := rfl
  rw [hcoe, tensorCoord_map_reducedBurauColRep_sigma]
  have hsymm_p : ∀ a b : Fin (n - 1),
      tensorCoordLinearMap a b (krammerToSymmetricTensorsVec q p).1 =
        tensorCoordLinearMap b a (krammerToSymmetricTensorsVec q p).1 := fun a b ↦ by
    conv_lhs => rw [← TauCeti.mem_symmetricTensors.mp (krammerToSymmetricTensorsVec q p).2]
    exact tensorCoordLinearMap_comm a b _
  have hrow_r : (∑ b : Fin (n - 1), reducedBurauColRow (q : R) i b *
      tensorCoordLinearMap r b (krammerToSymmetricTensorsVec q p).1) = rowPairVec q i p r :=
    Finset.sum_congr rfl fun b _ ↦ by rw [hsymm_p r b]
  have hgamma : (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
      reducedBurauColRow (q : R) i a * reducedBurauColRow (q : R) i b *
        tensorCoordLinearMap a b (krammerToSymmetricTensorsVec q p).1) = rowPairDiag q i p := by
    rw [rowPairDiag_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [rowPairVec_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [hsymm_p a b]; ring
  rw [hrow_r, hgamma]
  rfl

/-- For a strand pair `p` disjoint from `{strand i, strandSucc i}`, the row-pairing vector
`rowPairVec q i p` vanishes identically. -/
theorem rowPairVec_of_disjoint {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 < strand i ∨ strandSucc i < p.1.1) (c : Fin (n - 1)) :
    rowPairVec q i p c = 0 := by
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i]
  have hdisj : (p.1.2 : ℕ) < i ∨ (i : ℕ) + 1 < p.1.1 := by
    rcases h with hk | hj
    · left; rwa [Fin.lt_def, val_strand] at hk
    · right; rwa [Fin.lt_def, val_strandSucc] at hj
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -tensorCoordLinearMap ⟨(i : ℕ) - 1, by omega⟩ c (krammerToSymmetricTensorsVec q p).1
     else 0) = 0 := by
    split_ifs with hi0
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right (by dsimp only; omega),
        neg_zero]
    · rfl
  have h1 : tensorCoordLinearMap i c (krammerToSymmetricTensorsVec q p).1 = 0 := by
    rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right]; omega
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * tensorCoordLinearMap ⟨(i : ℕ) + 1, hi1⟩ c (krammerToSymmetricTensorsVec q p).1
     else 0) = 0 := by
    split_ifs with hi1
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right (by dsimp only; omega),
        mul_zero]
    · rfl
  rw [h0, h1, h2]; ring

/-- For a strand pair `p` disjoint from `{strand i, strandSucc i}`, the diagonal pairing
`rowPairDiag q i p` vanishes. -/
theorem rowPairDiag_of_disjoint {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 < strand i ∨ strandSucc i < p.1.1) :
    rowPairDiag q i p = 0 := by
  rw [rowPairDiag_def]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [rowPairVec_of_disjoint q i h, mul_zero]

/-- Evaluation of `rowPairVec` on the adjacent strand pair
`adjPair i = (strand i, strandSucc i)`. -/
theorem rowPairVec_adjPair {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) (c : Fin (n - 1)) :
    rowPairVec q i (adjPair i) c =
      if c = i then ((q : R) + 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0 := by
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -tensorCoordLinearMap ⟨(i : ℕ) - 1, by omega⟩ c
        (krammerToSymmetricTensorsVec q (adjPair i)).1 else 0) = 0 := by
    split_ifs with hi0
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec,
        ite_eq_right (by simp [val_strand, val_strandSucc]; omega), neg_zero]
    · rfl
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * tensorCoordLinearMap ⟨(i : ℕ) + 1, hi1⟩ c
        (krammerToSymmetricTensorsVec q (adjPair i)).1 else 0) = 0 := by
    split_ifs with hi1
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec,
        ite_eq_right (by simp [val_strand, val_strandSucc]), mul_zero]
    · rfl
  rw [h0, h2, zero_add, add_zero, tensorCoord_coe_krammerToSymmetricTensorsVec]
  simp only [adjPair_fst, adjPair_snd, val_strand, val_strandSucc]
  by_cases hci : c = i
  · subst hci; simp [max_self]
  · have hne : (c : ℕ) ≠ i := fun h ↦ hci (Fin.ext h)
    have hnot : ¬ (((i : ℕ) ≤ i ∧ (i : ℕ) < (i : ℕ) + 1) ∧
        ((i : ℕ) ≤ c ∧ (c : ℕ) < (i : ℕ) + 1)) := by omega
    rw [ite_eq_right hci, ite_eq_right hnot, mul_zero]

/-- Evaluation of `rowPairDiag` on the adjacent strand pair
`adjPair i = (strand i, strandSucc i)`. -/
theorem rowPairDiag_adjPair {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) :
    rowPairDiag q i (adjPair i) = ((q : R) + 1) ^ 2 * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
  rw [rowPairDiag_def, sum_reducedBurauColRow_mul (q : R) i]
  simp only [rowPairVec_adjPair]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -(if (⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) = i then
        ((q : R) + 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0) else 0) = 0 := by
    split_ifs with hi0 h
    · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
    · simp
    · rfl
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * (if (⟨(i : ℕ) + 1, hi1⟩ : Fin (n - 1)) = i then
        ((q : R) + 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0) else 0) = 0 := by
    split_ifs with hi1 h
    · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
    · simp
    · rfl
  rw [h0, h2]; simp; ring

/-- Evaluation of `rowPairVec` on a strand pair `p` strictly straddling `{strand i, strandSucc i}`
(`p.1.1 < strand i` and `strandSucc i < p.1.2`). -/
theorem rowPairVec_of_straddle {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 < strand i) (h₂ : strandSucc i < p.1.2) (c : Fin (n - 1)) :
    rowPairVec q i p c = if c = i then ((q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0 := by
  have hj_lt : (p.1.1 : ℕ) < i := by rwa [Fin.lt_def, val_strand] at h₁
  have hk_gt : (i : ℕ) + 1 < p.1.2 := by rwa [Fin.lt_def, val_strandSucc] at h₂
  have hi0 : 1 ≤ (i : ℕ) := by omega
  have hi1 : (i : ℕ) + 1 < n - 1 := by have := p.1.2.isLt; omega
  have hq_succ : (q : R) * ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) + 1) = ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
    rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  have hq_pred : (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) = ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1) := by
    conv_lhs => rhs; rw [show (i : ℕ) = ((i : ℕ) - 1) + 1 by omega]
    rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi0, dite_eq_left hi1]
  simp only [tensorCoord_coe_krammerToSymmetricTensorsVec]
  by_cases hc_in : (p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < p.1.2
  · have hc0 : ((p.1.1 : ℕ) ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < p.1.2) ∧
        ((p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < p.1.2) := ⟨⟨by omega, by omega⟩, hc_in⟩
    have hc1 : ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < p.1.2) ∧
        ((p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < p.1.2) := ⟨⟨by omega, by omega⟩, hc_in⟩
    have hc2 : ((p.1.1 : ℕ) ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < p.1.2) ∧
        ((p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < p.1.2) := ⟨⟨by omega, by omega⟩, hc_in⟩
    rw [ite_eq_left hc0, ite_eq_left hc1, ite_eq_left hc2]
    rcases lt_trichotomy (c : ℕ) (i : ℕ) with hlt | heq | hgt
    · have hci : c ≠ i := fun h ↦ hlt.ne (congrArg Fin.val h)
      rw [ite_eq_right hci, show max ((i : ℕ) - 1) (c : ℕ) = (i : ℕ) - 1 by omega,
        show max (i : ℕ) (c : ℕ) = i by omega,
        show max ((i : ℕ) + 1) (c : ℕ) = (i : ℕ) + 1 by omega]
      linear_combination hq_pred - hq_succ
    · have hci : c = i := Fin.ext heq
      rw [ite_eq_left hci, show max ((i : ℕ) - 1) (c : ℕ) = i by omega,
        show max (i : ℕ) (c : ℕ) = i by omega,
        show max ((i : ℕ) + 1) (c : ℕ) = (i : ℕ) + 1 by omega]
      linear_combination -hq_succ
    · have hci : c ≠ i := fun h ↦ hgt.ne' (congrArg Fin.val h)
      rw [ite_eq_right hci, show max ((i : ℕ) - 1) (c : ℕ) = c by omega,
        show max (i : ℕ) (c : ℕ) = c by omega,
        show max ((i : ℕ) + 1) (c : ℕ) = c by omega]
      ring
  · have hci : c ≠ i := fun h ↦ hc_in (h ▸ ⟨by omega, by omega⟩)
    rw [ite_eq_right hci, ite_eq_right (fun h ↦ hc_in h.2),
      ite_eq_right (fun h ↦ hc_in h.2), ite_eq_right (fun h ↦ hc_in h.2)]
    ring

/-- Evaluation of `rowPairDiag` on a strand pair `p` strictly straddling `{strand i, strandSucc i}`
(`p.1.1 < strand i` and `strandSucc i < p.1.2`). -/
theorem rowPairDiag_of_straddle {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 < strand i) (h₂ : strandSucc i < p.1.2) :
    rowPairDiag q i p = ((q : R) + 1) * ((q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
  rw [rowPairDiag_def, sum_reducedBurauColRow_mul (q : R) i]
  simp only [rowPairVec_of_straddle q i h₁ h₂]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -(if (⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) = i then
        ((q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0) else 0) = 0 := by
    split_ifs with hi0 h
    · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
    · simp
    · rfl
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * (if (⟨(i : ℕ) + 1, hi1⟩ : Fin (n - 1)) = i then
        ((q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0) else 0) = 0 := by
    split_ifs with hi1 h
    · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
    · simp
    · rfl
  rw [h0, h2]; simp; ring

/-- Evaluation of `rowPairVec` on a strand pair `p` ending at `strand i` (`p.1.2 = strand i`). -/
theorem rowPairVec_of_lt_eq_strand {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 = strand i) (c : Fin (n - 1)) :
    rowPairVec q i p c =
      if (p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < i then -(((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1)) else 0 := by
  have hj_lt : (p.1.1 : ℕ) < i := by
    have : (p.1.1 : ℕ) < p.1.2 := p.2
    have hk : (p.1.2 : ℕ) = i := (congrArg Fin.val h).trans (val_strand i)
    omega
  have hk : (p.1.2 : ℕ) = i := (congrArg Fin.val h).trans (val_strand i)
  have hi0 : 1 ≤ (i : ℕ) := by omega
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi0]
  have h1 : tensorCoordLinearMap i c (krammerToSymmetricTensorsVec q p).1 = 0 := by
    rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right]; omega
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * tensorCoordLinearMap ⟨(i : ℕ) + 1, hi1⟩ c (krammerToSymmetricTensorsVec q p).1
     else 0) = 0 := by
    split_ifs with hi1
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right (by dsimp only; omega),
        mul_zero]
    · rfl
  rw [h1, h2, mul_zero, add_zero, add_zero, tensorCoord_coe_krammerToSymmetricTensorsVec]
  simp only [hk]
  by_cases hc : (p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < i
  · rw [ite_eq_left hc, ite_eq_left ⟨⟨by omega, by omega⟩, hc⟩,
      show max ((i : ℕ) - 1) (c : ℕ) = (i : ℕ) - 1 by omega]
  · rw [ite_eq_right hc, ite_eq_right (fun hh ↦ hc hh.2), neg_zero]

/-- Evaluation of `rowPairDiag` on a strand pair `p` ending at `strand i` (`p.1.2 = strand i`). -/
theorem rowPairDiag_of_lt_eq_strand {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 = strand i) :
    rowPairDiag q i p = ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1) := by
  have hj_lt : (p.1.1 : ℕ) < i := by
    have : (p.1.1 : ℕ) < p.1.2 := p.2
    have hk : (p.1.2 : ℕ) = i := (congrArg Fin.val h).trans (val_strand i)
    omega
  have hi0 : 1 ≤ (i : ℕ) := by omega
  rw [rowPairDiag_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi0]
  simp only [rowPairVec_of_lt_eq_strand q i h]
  have hc0 : (p.1.1 : ℕ) ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < i := by omega
  have hci : ¬ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i) := by omega
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * (if (p.1.1 : ℕ) ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < i then
        -(((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1)) else 0) else 0) = 0 := by
    split_ifs with hi1 hc2
    · omega
    · simp
    · rfl
  rw [ite_eq_left hc0, ite_eq_right hci, h2]; ring

/-- Evaluation of `rowPairVec` on a strand pair `p` starting strictly before `strand i` and ending
at `strandSucc i` (`p.1.1 < strand i` and `p.1.2 = strandSucc i`). -/
theorem rowPairVec_of_lt_eq_strandSucc {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) (c : Fin (n - 1)) :
    rowPairVec q i p c =
      if (p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < i then ((q⁻¹ : Rˣ) : R) ^ (i : ℕ)
      else if c = i then ((q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ)) else 0 := by
  have hj_lt : (p.1.1 : ℕ) < i := by rwa [Fin.lt_def, val_strand] at h₁
  have hk : (p.1.2 : ℕ) = (i : ℕ) + 1 := (congrArg Fin.val h₂).trans (val_strandSucc i)
  have hi0 : 1 ≤ (i : ℕ) := by omega
  have hq_pred : (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) = ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1) := by
    conv_lhs => rhs; rw [show (i : ℕ) = ((i : ℕ) - 1) + 1 by omega]
    rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi0]
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * tensorCoordLinearMap ⟨(i : ℕ) + 1, hi1⟩ c (krammerToSymmetricTensorsVec q p).1
     else 0) = 0 := by
    split_ifs with hi1
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right (by simp [hk]), mul_zero]
    · rfl
  rw [h2, add_zero, tensorCoord_coe_krammerToSymmetricTensorsVec,
    tensorCoord_coe_krammerToSymmetricTensorsVec]
  simp only [hk]
  by_cases hc_lt : (p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < i
  · rw [ite_eq_left hc_lt, ite_eq_left ⟨⟨by omega, by omega⟩, ⟨hc_lt.1, by omega⟩⟩,
      ite_eq_left ⟨⟨by omega, by omega⟩, ⟨hc_lt.1, by omega⟩⟩,
      show max ((i : ℕ) - 1) (c : ℕ) = (i : ℕ) - 1 by omega,
      show max (i : ℕ) (c : ℕ) = i by omega]
    linear_combination hq_pred
  · rw [ite_eq_right hc_lt]
    by_cases hci : c = i
    · subst hci
      rw [ite_eq_left rfl, ite_eq_left ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ite_eq_left ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        show max ((c : ℕ) - 1) (c : ℕ) = c by omega, max_self]
      ring
    · have hne : (c : ℕ) ≠ i := fun hh ↦ hci (Fin.ext hh)
      have hnot : ¬ ((p.1.1 : ℕ) ≤ c ∧ (c : ℕ) < (i : ℕ) + 1) := by omega
      rw [ite_eq_right hci, ite_eq_right (fun hh ↦ hnot hh.2), ite_eq_right (fun hh ↦ hnot hh.2)]
      ring

/-- Evaluation of `rowPairDiag` on a strand pair `p` starting strictly before `strand i` and ending
at `strandSucc i` (`p.1.1 < strand i` and `p.1.2 = strandSucc i`). -/
theorem rowPairDiag_of_lt_eq_strandSucc {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    rowPairDiag q i p = ((q : R) ^ 2 + (q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
  have hj_lt : (p.1.1 : ℕ) < i := by rwa [Fin.lt_def, val_strand] at h₁
  have hi0 : 1 ≤ (i : ℕ) := by omega
  rw [rowPairDiag_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi0]
  simp only [rowPairVec_of_lt_eq_strandSucc q i h₁ h₂]
  have hc0 : (p.1.1 : ℕ) ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < i := by omega
  have hci : ¬ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i) := by omega
  have h2 : (if hi1 : (i : ℕ) + 1 < n - 1 then
      -(q : R) * (if (p.1.1 : ℕ) ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < i then
        ((q⁻¹ : Rˣ) : R) ^ (i : ℕ)
       else if (⟨(i : ℕ) + 1, hi1⟩ : Fin (n - 1)) = i then
         (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0) else 0) = 0 := by
    split_ifs with hi1 hc2 heq
    · omega
    · exact absurd (congrArg Fin.val heq) (by dsimp only; omega)
    · simp
    · rfl
  rw [ite_eq_left hc0, ite_eq_right hci, h2]; simp; ring

/-- Evaluation of `rowPairVec` on a strand pair `p` starting at `strand i` and ending strictly
beyond `strandSucc i` (`p.1.1 = strand i` and `strandSucc i < p.1.2`). -/
theorem rowPairVec_of_eq_strand_lt {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) (c : Fin (n - 1)) :
    rowPairVec q i p c =
      if c = i then (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ)
      else if (i : ℕ) + 1 ≤ c ∧ (c : ℕ) < p.1.2 then ((q⁻¹ : Rˣ) : R) ^ (c : ℕ) else 0 := by
  have hj : (p.1.1 : ℕ) = i := (congrArg Fin.val h₁).trans (val_strand i)
  have hk_gt : (i : ℕ) + 1 < p.1.2 := by rwa [Fin.lt_def, val_strandSucc] at h₂
  have hi1 : (i : ℕ) + 1 < n - 1 := by have := p.1.2.isLt; omega
  have hq_succ : (q : R) * ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) + 1) = ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
    rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi1]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -tensorCoordLinearMap ⟨(i : ℕ) - 1, by omega⟩ c (krammerToSymmetricTensorsVec q p).1
     else 0) = 0 := by
    split_ifs with hi0
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec,
        ite_eq_right (by dsimp only; omega), neg_zero]
    · rfl
  rw [h0, zero_add, tensorCoord_coe_krammerToSymmetricTensorsVec,
    tensorCoord_coe_krammerToSymmetricTensorsVec]
  simp only [hj]
  by_cases hci : c = i
  · subst hci
    rw [ite_eq_left rfl, ite_eq_left ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩,
      ite_eq_left ⟨⟨by omega, hk_gt⟩, ⟨le_rfl, by omega⟩⟩, max_self,
      show max ((c : ℕ) + 1) (c : ℕ) = (c : ℕ) + 1 by omega]
    linear_combination -hq_succ
  · rw [ite_eq_right hci]
    have hne : (c : ℕ) ≠ i := fun hh ↦ hci (Fin.ext hh)
    by_cases hc_gt : (i : ℕ) + 1 ≤ c ∧ (c : ℕ) < p.1.2
    · rw [ite_eq_left hc_gt, ite_eq_left ⟨⟨le_rfl, by omega⟩, ⟨by omega, hc_gt.2⟩⟩,
        ite_eq_left ⟨⟨by omega, hk_gt⟩, ⟨by omega, hc_gt.2⟩⟩,
        show max (i : ℕ) (c : ℕ) = c by omega, show max ((i : ℕ) + 1) (c : ℕ) = c by omega]
      ring
    · have hnot : ¬ ((i : ℕ) ≤ c ∧ (c : ℕ) < p.1.2) := by omega
      rw [ite_eq_right hc_gt, ite_eq_right (fun hh ↦ hnot hh.2), ite_eq_right (fun hh ↦ hnot hh.2)]
      ring

/-- Evaluation of `rowPairDiag` on a strand pair `p` starting at `strand i` and ending strictly
beyond `strandSucc i` (`p.1.1 = strand i` and `strandSucc i < p.1.2`). -/
theorem rowPairDiag_of_eq_strand_lt {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    rowPairDiag q i p = ((q : R) ^ 2 + (q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
  have hk_gt : (i : ℕ) + 1 < p.1.2 := by rwa [Fin.lt_def, val_strandSucc] at h₂
  have hi1 : (i : ℕ) + 1 < n - 1 := by have := p.1.2.isLt; omega
  have hq_succ : (q : R) * ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) + 1) = ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
    rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  rw [rowPairDiag_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi1]
  simp only [rowPairVec_of_eq_strand_lt q i h₁ h₂]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -(if (⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) = i then
        (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ)
       else if (i : ℕ) + 1 ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < p.1.2 then
         ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1) else 0) else 0) = 0 := by
    split_ifs with hi0 heq hc
    · exact absurd (congrArg Fin.val heq) (by dsimp only; omega)
    · omega
    · simp
    · rfl
  have hne1 : (⟨(i : ℕ) + 1, hi1⟩ : Fin (n - 1)) ≠ i := fun hh ↦ by
    have := congrArg Fin.val hh; dsimp only at this; omega
  have hc1 : (i : ℕ) + 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < p.1.2 := ⟨le_rfl, hk_gt⟩
  rw [h0, zero_add, ite_eq_right hne1]
  simp only [↓reduceIte, ite_eq_left hc1]
  linear_combination -hq_succ

/-- Evaluation of `rowPairVec` on a strand pair `p` starting at `strandSucc i`
(`p.1.1 = strandSucc i`). -/
theorem rowPairVec_of_eq_strandSucc_lt {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.1 = strandSucc i) (c : Fin (n - 1)) :
    rowPairVec q i p c =
      if (i : ℕ) + 1 ≤ c ∧ (c : ℕ) < p.1.2 then -(q : R) * ((q⁻¹ : Rˣ) : R) ^ (c : ℕ) else 0 := by
  have hj : (p.1.1 : ℕ) = (i : ℕ) + 1 := (congrArg Fin.val h).trans (val_strandSucc i)
  have hk_gt : (i : ℕ) + 1 < p.1.2 := by have : (p.1.1 : ℕ) < p.1.2 := p.2; omega
  have hi1 : (i : ℕ) + 1 < n - 1 := by have := p.1.2.isLt; omega
  rw [rowPairVec_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi1]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -tensorCoordLinearMap ⟨(i : ℕ) - 1, by omega⟩ c (krammerToSymmetricTensorsVec q p).1
     else 0) = 0 := by
    split_ifs with hi0
    · rw [tensorCoord_coe_krammerToSymmetricTensorsVec,
        ite_eq_right (by dsimp only; omega), neg_zero]
    · rfl
  have h1 : tensorCoordLinearMap i c (krammerToSymmetricTensorsVec q p).1 = 0 := by
    rw [tensorCoord_coe_krammerToSymmetricTensorsVec, ite_eq_right]; omega
  rw [h0, h1, mul_zero, add_zero, zero_add, tensorCoord_coe_krammerToSymmetricTensorsVec]
  simp only [hj]
  by_cases hc_gt : (i : ℕ) + 1 ≤ c ∧ (c : ℕ) < p.1.2
  · rw [ite_eq_left hc_gt, ite_eq_left ⟨⟨le_rfl, hk_gt⟩, hc_gt⟩,
      show max ((i : ℕ) + 1) (c : ℕ) = c by omega]
  · rw [ite_eq_right hc_gt, ite_eq_right (fun hh ↦ hc_gt hh.2), mul_zero]

/-- Evaluation of `rowPairDiag` on a strand pair `p` starting at `strandSucc i`
(`p.1.1 = strandSucc i`). -/
theorem rowPairDiag_of_eq_strandSucc_lt {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    rowPairDiag q i p = (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
  have hj : (p.1.1 : ℕ) = (i : ℕ) + 1 := (congrArg Fin.val h).trans (val_strandSucc i)
  have hk_gt : (i : ℕ) + 1 < p.1.2 := by have : (p.1.1 : ℕ) < p.1.2 := p.2; omega
  have hi1 : (i : ℕ) + 1 < n - 1 := by have := p.1.2.isLt; omega
  have hq_succ : (q : R) * ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) + 1) = ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) := by
    rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  rw [rowPairDiag_def, sum_reducedBurauColRow_mul (q : R) i, dite_eq_left hi1]
  simp only [rowPairVec_of_eq_strandSucc_lt q i h]
  have h0 : (if hi0 : 1 ≤ (i : ℕ) then
      -(if (i : ℕ) + 1 ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < p.1.2 then
        -(q : R) * ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1) else 0) else 0) = 0 := by
    split_ifs with hi0 hc
    · omega
    · simp
    · rfl
  have hci : ¬ ((i : ℕ) + 1 ≤ i ∧ (i : ℕ) < p.1.2) := by omega
  have hc1 : (i : ℕ) + 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < p.1.2 := ⟨le_rfl, hk_gt⟩
  rw [h0, zero_add, ite_eq_right hci, mul_zero, zero_add]
  simp only [ite_eq_left hc1]
  linear_combination (q : R) * hq_succ

end KrammerBurauSquare

end TauCeti.BraidGroup
