module

public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import Mathlib.Algebra.Star.Rat
public import TauCeti.Algebra.CayleyDickson.Imaginary

import PaperLib.Algebra.NonAssoc.Malcev.Alternative
import Mathlib.Tactic.FinCases

/-!
# The 7-Dimensional Imaginary Octonion Malcev Algebra

This module constructs the $7$-dimensional non-Lie Malcev algebra `StructurableAlgebra.ImagOct R`
over an arbitrary commutative ring `R` using the explicit Fano multiplication table of the basis
$e_2, \ldots, e_8$, bridges it
directly to the imaginary octonions `TauCeti.CayleyDickson.imaginary R` inside the Cayley--Dickson
double `TauCeti.CayleyDickson ℍ[R]`, and equips it with `MalcevRing` and `MalcevAlgebra R`
instances from `PaperLib.Algebra.NonAssoc.Malcev.Basic`.

## Main declarations

- `StructurableAlgebra.octTarget`, `StructurableAlgebra.octSign`, `StructurableAlgebra.octStruct`:
  target index, sign, and structure constants of the $7$-dimensional octonion Fano multiplication
  table matching the paper basis $e_2, \ldots, e_8$.
- `StructurableAlgebra.octBasis`, `StructurableAlgebra.octBasis_mem_imaginary`,
  `StructurableAlgebra.octBasis_mul_self`, `StructurableAlgebra.octBasis_mul_ne`,
  `StructurableAlgebra.octEmbed`, `StructurableAlgebra.octBasisEquiv`: explicit permutation bridge
  from `Fin 7 → R` to `TauCeti.CayleyDickson.imaginary R`.
- `StructurableAlgebra.ImagOct`, `StructurableAlgebra.ImagOct.basisVec`,
  `StructurableAlgebra.ImagOct.linearEquiv`, `StructurableAlgebra.ImagOct.finrank_imagOct`:
  the $7$-dimensional carrier and its linear basis API.
- `StructurableAlgebra.malcevBracket`, `StructurableAlgebra.malcevForm`,
  `StructurableAlgebra.instMalcevRing`, `StructurableAlgebra.instMalcevAlgebra`: the Malcev
  bracket, proved equal under `octEmbed` to the Cayley--Dickson commutator
  `x * y - y * x = 2 • TauCeti.CayleyDickson.cross`, the symmetric invariant bilinear form
  `(x, y) = -4 ∑ i, x_i y_i`, the paper identity `[[x, y], y] = (y, y) x - (x, y) y`, the basis
  double-bracket identity `[[e_j, e_i], e_i] = -4 e_j` ($i \neq j$), the polarized Fano
  contraction identity `octStruct_contract_symm`, and the non-Lie Malcev witness
  `exists_malcevJacobian_ne_zero`.
-/

@[expose] public section

namespace StructurableAlgebra

open TauCeti
open scoped Quaternion

/-! ### 1. Explicit 7D octonion Fano structure constants -/

/-- Target basis index $k(i, j)$ such that $e_i e_j = \epsilon(i, j) e_{k(i, j)}$ for $i \neq j$
(indexing `0` = $e_2$, $\ldots$, `6` = $e_8$). -/
def octTarget (i j : Fin 7) : Fin 7 :=
  match i, j with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 4 | 0, 4 => 3 | 0, 5 => 6 | 0, 6 => 5
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 6 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 3
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 3 | 2, 6 => 4
  | 3, 0 => 4 | 3, 1 => 6 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 0 | 3, 5 => 2 | 3, 6 => 1
  | 4, 0 => 3 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 0 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2
  | 5, 0 => 6 | 5, 1 => 4 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 0
  | 6, 0 => 5 | 6, 1 => 3 | 6, 2 => 4 | 6, 3 => 1 | 6, 4 => 2 | 6, 5 => 0 | 6, 6 => 0

/-- Sign $\epsilon(i, j) \in \{-1, 0, 1\}$ such that $e_i e_j = \epsilon(i, j) e_{k(i, j)}$. -/
def octSign (i j : Fin 7) : ℤ :=
  match i, j with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => 1 | 0, 4 => -1 | 0, 5 => 1 | 0, 6 => -1
  | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => -1 | 1, 4 => -1 | 1, 5 => 1 | 1, 6 => 1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 0 | 2, 3 => -1 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => -1
  | 3, 0 => -1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => -1 | 3, 6 => -1
  | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => 0 | 4, 5 => -1 | 4, 6 => 1
  | 5, 0 => -1 | 5, 1 => -1 | 5, 2 => -1 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 1
  | 6, 0 => 1 | 6, 1 => -1 | 6, 2 => 1 | 6, 3 => 1 | 6, 4 => -1 | 6, 5 => -1 | 6, 6 => 0

/-- Oriented Fano structure constants $\gamma(i, j, k) \in \{-1, 0, 1\}$ for the imaginary
octonion basis $e_2, \ldots, e_8$ indexed by `Fin 7`. -/
def octStruct (i j k : Fin 7) : ℤ :=
  if k = octTarget i j then octSign i j else 0

/-- Definitional unfolding of `octStruct`. -/
theorem octStruct_def (i j k : Fin 7) :
    octStruct i j k = if k = octTarget i j then octSign i j else 0 := rfl

@[simp, grind =] theorem octStruct_self_left (i k : Fin 7) : octStruct i i k = 0 := by
  revert i k; decide

@[simp, grind =] theorem octStruct_self_right (i r : Fin 7) : octStruct i r i = 0 := by
  revert i r; decide

@[simp, grind =] theorem octStruct_self_middle (i r : Fin 7) : octStruct r i i = 0 := by
  revert i r; decide

/-- Symmetry of `octTarget`. -/
theorem octTarget_comm (i j : Fin 7) : octTarget j i = octTarget i j := by revert i j; decide

/-- Skew-symmetry of `octSign`. -/
theorem octSign_swap (i j : Fin 7) : octSign j i = -octSign i j := by revert i j; decide

@[simp, grind =] theorem octSign_self (i : Fin 7) : octSign i i = 0 := by revert i; decide

/-- For distinct `i, j`, `octSign i j * octSign i j = 1`. -/
theorem octSign_mul_self {i j : Fin 7} (hij : i ≠ j) : octSign i j * octSign i j = 1 := by
  revert i j hij; decide

/-- Skew-symmetry of `octStruct` in its first two indices. -/
theorem octStruct_swap (i j k : Fin 7) : octStruct j i k = -octStruct i j k := by
  rw [octStruct_def, octStruct_def, octTarget_comm, octSign_swap]
  split_ifs <;> simp

private lemma octTarget_cycle {i j : Fin 7} (hij : i ≠ j) :
    octTarget j (octTarget i j) = i := by
  revert i j hij; decide

private lemma octSign_cycle {i j : Fin 7} (hij : i ≠ j) :
    octSign j (octTarget i j) = octSign i j := by
  revert i j hij; decide

private lemma octTarget_self_eq_zero (j : Fin 7) : octTarget j j = 0 := by
  revert j; decide

/-- Cyclic invariance of `octStruct`. -/
theorem octStruct_cycle (i j k : Fin 7) : octStruct j k i = octStruct i j k := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hk : k = octTarget i j
    · subst hk
      rw [octStruct_def, octStruct_def, octTarget_cycle hij, octSign_cycle hij]
      simp
    · rw [octStruct_def, octStruct_def]
      simp only [hk, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk; simp [octSign_self]
      · by_cases hji : i = octTarget j k
        · exfalso
          subst hji
          have h1 : octTarget (octTarget j k) j = k := by
            calc
              octTarget (octTarget j k) j = octTarget j (octTarget j k) :=
                octTarget_comm j (octTarget j k)
              _ = octTarget j (octTarget k j) := by rw [octTarget_comm k j]
              _ = k := octTarget_cycle (Ne.symm hjk)
          exact hk h1.symm
        · simp [hji]

/-- Skew-symmetry of `octStruct` in its first and third indices. -/
theorem octStruct_swap_outer (i j k : Fin 7) : octStruct k j i = -octStruct i j k := by
  calc
    octStruct k j i = octStruct i k j := octStruct_cycle i k j
    _ = -octStruct k i j := octStruct_swap k i j
    _ = -octStruct i j k := congrArg Neg.neg (octStruct_cycle k i j).symm

/-- For distinct `i, j`, `octStruct k j (octTarget i j)` is nonzero only at `k = i`. -/
theorem octStruct_target_right {i j k : Fin 7} (hij : i ≠ j) :
    octStruct k j (octTarget i j) = if k = i then octSign i j else 0 := by
  by_cases hki : k = i
  · subst hki; simp [octStruct_def]
  · simp only [hki, ↓reduceIte]
    rw [octStruct_cycle, octStruct_cycle, octStruct_def]
    have h1 : octTarget j (octTarget i j) = i := octTarget_cycle hij
    rw [h1]
    simp [hki]

/-- For distinct `i, j`, `octStruct i k (octTarget i j)` is nonzero only at `k = j`. -/
theorem octStruct_target_left {i j k : Fin 7} (hij : i ≠ j) :
    octStruct i k (octTarget i j) = if k = j then octSign i j else 0 := by
  rw [octStruct_swap, ← octTarget_comm i j, octStruct_target_right (Ne.symm hij), octSign_swap]
  split_ifs <;> ring

/-- For `i ≠ 0`, `octStruct (octTarget 0 i) r 0` is nonzero only at `r = i`. -/
theorem octStruct_target_zero_left {i r : Fin 7} (hi : i ≠ 0) :
    octStruct (octTarget 0 i) r 0 = if r = i then -octSign 0 i else 0 := by
  revert i r hi; decide

/-- For `i ≠ 0`, `octStruct (octTarget 0 i) r i` is nonzero only at `r = 0`. -/
theorem octStruct_target_zero_right {i r : Fin 7} (hi : i ≠ 0) :
    octStruct (octTarget 0 i) r i = if r = 0 then octSign 0 i else 0 := by
  revert i r hi; decide

/-! ### 2. Bridge to `TauCeti.CayleyDickson.imaginary R` -/

section CayleyDicksonBridge

/-- The seven standard imaginary basis elements $e_2, \ldots, e_8$ embedded into the Cayley--Dickson
double `CayleyDickson ℍ[R]` via the permutation
$(i, 0), (j, 0), (k, 0), (0, k), (0, j), (0, 1), (0, i)$. -/
def octBasis (R : Type*) [CommRing R] (i : Fin 7) : CayleyDickson ℍ[R] :=
  match i with
  | 0 => ⟨⟨0, 1, 0, 0⟩, 0⟩
  | 1 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 2 => ⟨⟨0, 0, 0, 1⟩, 0⟩
  | 3 => ⟨0, ⟨0, 0, 0, 1⟩⟩
  | 4 => ⟨0, ⟨0, 0, 1, 0⟩⟩
  | 5 => ⟨0, ⟨1, 0, 0, 0⟩⟩
  | 6 => ⟨0, ⟨0, 1, 0, 0⟩⟩

/-- Definitional unfolding of `octBasis`. -/
theorem octBasis_def (R : Type*) [CommRing R] (i : Fin 7) :
    octBasis R i = match i with
      | 0 => ⟨⟨0, 1, 0, 0⟩, 0⟩
      | 1 => ⟨⟨0, 0, 1, 0⟩, 0⟩
      | 2 => ⟨⟨0, 0, 0, 1⟩, 0⟩
      | 3 => ⟨0, ⟨0, 0, 0, 1⟩⟩
      | 4 => ⟨0, ⟨0, 0, 1, 0⟩⟩
      | 5 => ⟨0, ⟨1, 0, 0, 0⟩⟩
      | 6 => ⟨0, ⟨0, 1, 0, 0⟩⟩ := rfl

/-- Explicit `R`-linear embedding of `Fin 7 → R` into `CayleyDickson ℍ[R]` sending `x` to
`∑ i, x i • octBasis R i`. -/
def octEmbed (R : Type*) [CommRing R] : (Fin 7 → R) →ₗ[R] CayleyDickson ℍ[R] where
  toFun x := ⟨⟨0, x 0, x 1, x 2⟩, ⟨x 5, x 6, x 4, x 3⟩⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional unfolding of `octEmbed`. -/
theorem octEmbed_def (R : Type*) [CommRing R] (x : Fin 7 → R) :
    octEmbed R x = ⟨⟨0, x 0, x 1, x 2⟩, ⟨x 5, x 6, x 4, x 3⟩⟩ := rfl

variable {R : Type*} [CommRing R]

/-- Every basis unit `octBasis R i` lies in the imaginary subspace `CayleyDickson.imaginary R`. -/
theorem octBasis_mem_imaginary (i : Fin 7) :
    octBasis R i ∈ CayleyDickson.imaginary R := by
  fin_cases i <;> simp [octBasis_def, CayleyDickson.mem_imaginary]

@[simp, grind =] theorem octBasis_fst_re (i : Fin 7) : (octBasis R i).fst.re = 0 := by
  fin_cases i <;> rfl

/-- Every basis unit `octBasis R i` squares to `-1` in `CayleyDickson ℍ[R]`. -/
@[simp] theorem octBasis_mul_self (i : Fin 7) : octBasis R i * octBasis R i = -1 := by
  fin_cases i <;> ext <;> simp [octBasis_def]

/-- Distinct basis units multiply according to the standard Fano multiplication table:
`octBasis R i * octBasis R j = octSign i j • octBasis R (octTarget i j)` for `i ≠ j`. -/
theorem octBasis_mul_ne {i j : Fin 7} (hij : i ≠ j) :
    octBasis R i * octBasis R j = octSign i j • octBasis R (octTarget i j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (ext <;> simp [octBasis_def, octTarget, octSign])

/-- The Cayley--Dickson inner product `imaginaryForm` on `octBasis`:
`imaginaryForm (octBasis R i) (octBasis R j)` is `1` if `i = j` and `0` otherwise. -/
@[simp, grind =] theorem imaginaryForm_octBasis (i j : Fin 7) :
    CayleyDickson.imaginaryForm (octBasis R i) (octBasis R j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [CayleyDickson.imaginaryForm_apply, octBasis_def]

@[simp, grind =] theorem octEmbed_fst_re (x : Fin 7 → R) : (octEmbed R x).fst.re = 0 := rfl

/-- Every embedded vector `octEmbed R x` lies in `CayleyDickson.imaginary R`. -/
theorem octEmbed_mem_imaginary (x : Fin 7 → R) :
    octEmbed R x ∈ CayleyDickson.imaginary R := by
  simp [CayleyDickson.mem_imaginary, octEmbed_def]

/-- `octEmbed R` expands in the basis `octBasis R`. -/
theorem octEmbed_eq_sum (x : Fin 7 → R) :
    octEmbed R x = ∑ i : Fin 7, x i • octBasis R i := by
  rw [Fin.sum_univ_seven]
  ext <;> simp [octEmbed_def, octBasis_def]

/-- `octEmbed R` sends `Pi.single i 1` to `octBasis R i`. -/
@[simp, grind =] theorem octEmbed_single (i : Fin 7) :
    octEmbed R (Pi.single i 1) = octBasis R i := by
  fin_cases i <;> ext <;> simp [octEmbed_def, octBasis_def]

/-- `octEmbed R` is injective over any commutative ring `R`. -/
theorem octEmbed_injective : Function.Injective (octEmbed R) := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.fst.imI) h
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.fst.imJ) h
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.fst.imK) h
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.snd.imK) h
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.snd.imJ) h
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.snd.re) h
  · exact congrArg (fun z : CayleyDickson ℍ[R] ↦ z.snd.imI) h

end CayleyDicksonBridge

/-- Linear equivalence `(Fin 7 → R) ≃ₗ[R] CayleyDickson.imaginary R` when `2` is invertible. -/
def octBasisEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (Fin 7 → R) ≃ₗ[R] CayleyDickson.imaginary R where
  toFun x := ⟨octEmbed R x, octEmbed_mem_imaginary x⟩
  invFun v i :=
    match i with
    | 0 => v.1.fst.imI
    | 1 => v.1.fst.imJ
    | 2 => v.1.fst.imK
    | 3 => v.1.snd.imK
    | 4 => v.1.snd.imJ
    | 5 => v.1.snd.re
    | 6 => v.1.snd.imI
  map_add' x y := Subtype.ext ((octEmbed R).map_add x y)
  map_smul' r x := Subtype.ext ((octEmbed R).map_smul r x)
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv v := by
    apply Subtype.ext
    have hre : v.1.fst.re = 0 := CayleyDickson.mem_imaginary_iff_re.mp v.2
    ext <;> simp [octEmbed_def, hre]

@[simp, grind =] theorem octBasisEquiv_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x : Fin 7 → R) : (octBasisEquiv R x : CayleyDickson ℍ[R]) = octEmbed R x := rfl

@[grind =] theorem octBasisEquiv_single {R : Type*} [CommRing R] [Invertible (2 : R)]
    (i : Fin 7) : (octBasisEquiv R (Pi.single i 1) : CayleyDickson ℍ[R]) = octBasis R i :=
  octEmbed_single i

/-- Polarized `TauCeti.CayleyDickson.normSq_cross`:
`g(u × v, w × t) + g(u × t, w × v) = 2 g(u, w) g(v, t) - g(u, v) g(w, t) - g(u, t) g(w, v)`. -/
private lemma imaginaryForm_cross_polarized {K : Type*} [Field K] [Invertible (2 : K)]
    {u v w t : CayleyDickson ℍ[K]}
    (hu : u ∈ CayleyDickson.imaginary K) (hv : v ∈ CayleyDickson.imaginary K)
    (hw : w ∈ CayleyDickson.imaginary K) (ht : t ∈ CayleyDickson.imaginary K) :
    (2 : K) * (CayleyDickson.imaginaryForm (CayleyDickson.cross u v) (CayleyDickson.cross w t) +
      CayleyDickson.imaginaryForm (CayleyDickson.cross u t) (CayleyDickson.cross w v)) =
      (2 : K) * (2 * CayleyDickson.imaginaryForm u w * CayleyDickson.imaginaryForm v t -
        CayleyDickson.imaginaryForm u v * CayleyDickson.imaginaryForm w t -
        CayleyDickson.imaginaryForm u t * CayleyDickson.imaginaryForm w v) := by
  have hsq (a b : CayleyDickson ℍ[K]) (ha : a ∈ CayleyDickson.imaginary K)
      (hb : b ∈ CayleyDickson.imaginary K) :
      CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross a b) =
        CayleyDickson.imaginaryForm a a * CayleyDickson.imaginaryForm b b -
          CayleyDickson.imaginaryForm a b ^ 2 := by
    rw [CayleyDickson.imaginaryForm_self_of_mem (CayleyDickson.cross_mem_imaginary a b),
      CayleyDickson.normSq_cross ha hb]
  have hpol1 (a c b : CayleyDickson ℍ[K]) (ha : a ∈ CayleyDickson.imaginary K)
      (hc : c ∈ CayleyDickson.imaginary K) (hb : b ∈ CayleyDickson.imaginary K) :
      (2 : K) * CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross c b) =
        (2 : K) * (CayleyDickson.imaginaryForm a c * CayleyDickson.imaginaryForm b b -
          CayleyDickson.imaginaryForm a b * CayleyDickson.imaginaryForm c b) := by
    have h1 := hsq (a + c) b (add_mem ha hc) hb
    have h2 := hsq a b ha hb
    have h3 := hsq c b hc hb
    simp only [map_add, LinearMap.add_apply] at h1
    rw [CayleyDickson.imaginaryForm_comm (CayleyDickson.cross c b) (CayleyDickson.cross a b),
      CayleyDickson.imaginaryForm_comm c a] at h1
    have hsub := congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) h3
    calc
      (2 : K) * CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross c b)
        = (CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross a b) +
            CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross c b) +
            (CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross c b) +
              CayleyDickson.imaginaryForm (CayleyDickson.cross c b) (CayleyDickson.cross c b))) -
          CayleyDickson.imaginaryForm (CayleyDickson.cross a b) (CayleyDickson.cross a b) -
          CayleyDickson.imaginaryForm (CayleyDickson.cross c b) (CayleyDickson.cross c b) := by ring
      _ = _ := by rw [hsub]; ring
  have h4 := hpol1 u w (v + t) hu hw (add_mem hv ht)
  have h5 := hpol1 u w v hu hw hv
  have h6 := hpol1 u w t hu hw ht
  simp only [map_add, LinearMap.add_apply] at h4
  rw [CayleyDickson.imaginaryForm_comm t v] at h4
  have hsub := congrArg₂ (· - ·) (congrArg₂ (· - ·) h4 h5) h6
  calc
    (2 : K) * (CayleyDickson.imaginaryForm (CayleyDickson.cross u v) (CayleyDickson.cross w t) +
        CayleyDickson.imaginaryForm (CayleyDickson.cross u t) (CayleyDickson.cross w v))
      = (2 : K) * (CayleyDickson.imaginaryForm (CayleyDickson.cross u v) (CayleyDickson.cross w v) +
          CayleyDickson.imaginaryForm (CayleyDickson.cross u t) (CayleyDickson.cross w v) +
          (CayleyDickson.imaginaryForm (CayleyDickson.cross u v) (CayleyDickson.cross w t) +
            CayleyDickson.imaginaryForm (CayleyDickson.cross u t) (CayleyDickson.cross w t))) -
        (2 : K) * CayleyDickson.imaginaryForm (CayleyDickson.cross u v) (CayleyDickson.cross w v) -
        (2 : K) *
          CayleyDickson.imaginaryForm (CayleyDickson.cross u t) (CayleyDickson.cross w t) := by
      ring
    _ = _ := by rw [hsub]; ring

/-- Symmetric Fano contraction identity derived via `TauCeti.CayleyDickson.normSq_cross`:
$\sum_k (\gamma(i, k, p)\gamma(j, k, q) + \gamma(j, k, p)\gamma(i, k, q)) =
2\delta_{ij}\delta_{pq} - \delta_{ip}\delta_{jq} - \delta_{jp}\delta_{iq}$. -/
theorem octStruct_contract_symm (i j p q : Fin 7) :
    (∑ k : Fin 7, (octStruct i k p * octStruct j k q + octStruct j k p * octStruct i k q)) =
      2 * (if i = j then 1 else 0) * (if p = q then 1 else 0) -
        ((if i = p ∧ j = q then 1 else 0) + (if j = p ∧ i = q then 1 else 0)) := by
  let instInv2 : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hcross (a c : Fin 7) :
      CayleyDickson.cross (octBasis ℚ a) (octBasis ℚ c) =
        (octSign a c : ℚ) • octBasis ℚ (octTarget a c) := by
    by_cases hac : a = c
    · subst hac; simp [octSign_self]
    · rw [CayleyDickson.cross_apply, octBasis_mul_ne hac, octBasis_mul_ne (Ne.symm hac),
        octTarget_comm a c, octSign_swap a c, neg_zsmul, sub_neg_eq_add]
      have h2 : octSign a c • octBasis ℚ (octTarget a c) +
          octSign a c • octBasis ℚ (octTarget a c) =
          ((2 : ℚ) * (octSign a c : ℚ)) • octBasis ℚ (octTarget a c) := by
        rw [mul_smul, two_smul, Int.cast_smul_eq_zsmul]
      rw [h2, smul_smul, ← mul_assoc, invOf_mul_self, one_mul]
  have hsum (a b c d : Fin 7) :
      ((∑ k : Fin 7, octStruct a k c * octStruct b k d : ℤ) : ℚ) =
        CayleyDickson.imaginaryForm
          (CayleyDickson.cross (octBasis ℚ a) (octBasis ℚ c))
          (CayleyDickson.cross (octBasis ℚ b) (octBasis ℚ d)) := by
    rw [hcross, hcross, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      imaginaryForm_octBasis]
    have hlhs (k : Fin 7) : octStruct a k c = -octStruct a c k := by
      rw [octStruct_swap_outer, octStruct_cycle, octStruct_cycle]
    have hrhs (k : Fin 7) : octStruct b k d = -octStruct b d k := by
      rw [octStruct_swap_outer, octStruct_cycle, octStruct_cycle]
    simp_rw [hlhs, hrhs, neg_mul_neg]
    push_cast
    rw [Finset.sum_eq_single (octTarget a c)]
    · rw [octStruct_def, octStruct_def]
      by_cases ht : octTarget a c = octTarget b d <;> simp [ht, mul_comm]
    · intro k _ hk; rw [octStruct_def]; simp [hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hq :
      (2 : ℚ) * ((∑ k : Fin 7,
          (octStruct i k p * octStruct j k q + octStruct j k p * octStruct i k q) : ℤ) : ℚ) =
      (2 : ℚ) * ((2 * (if i = j then 1 else 0) * (if p = q then 1 else 0) -
          ((if i = p ∧ j = q then 1 else 0) + (if j = p ∧ i = q then 1 else 0)) : ℤ) : ℚ) := by
    rw [Finset.sum_add_distrib, Int.cast_add, hsum i j p q, hsum j i p q,
      CayleyDickson.imaginaryForm_comm (CayleyDickson.cross (octBasis ℚ j) (octBasis ℚ p))]
    have hp := imaginaryForm_cross_polarized (octBasis_mem_imaginary (R := ℚ) i)
      (octBasis_mem_imaginary p) (octBasis_mem_imaginary j) (octBasis_mem_imaginary q)
    rw [hp]
    simp only [imaginaryForm_octBasis, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    by_cases hij : i = j <;> by_cases hpq : p = q <;>
      by_cases hip : i = p <;> by_cases hjq : j = q <;>
      by_cases hjp : j = p <;> by_cases hiq : i = q <;> simp_all; norm_num
  exact Int.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hq)

/-! ### 3. The 7-dimensional Malcev algebra `ImagOct` -/

/-- The $7$-dimensional imaginary octonion Malcev algebra $S^{(-)}$ over `R`, with coordinates
indexed by `Fin 7` corresponding to the standard imaginary octonion basis $e_2, \ldots, e_8$. -/
@[ext]
structure ImagOct (R : Type*) where
  /-- Coordinate function `Fin 7 → R`. -/
  toFun : Fin 7 → R

namespace ImagOct

variable {R : Type*}

/-- Zero element of `ImagOct R`. -/
instance [Zero R] : Zero (ImagOct R) := ⟨⟨0⟩⟩

/-- Inhabited instance on `ImagOct R` with default `0`. -/
instance [Zero R] : Inhabited (ImagOct R) := ⟨0⟩

/-- Coordinatewise addition on `ImagOct R`. -/
instance [Add R] : Add (ImagOct R) := ⟨fun x y ↦ ⟨fun i ↦ x.toFun i + y.toFun i⟩⟩

/-- Coordinatewise negation on `ImagOct R`. -/
instance [Neg R] : Neg (ImagOct R) := ⟨fun x ↦ ⟨fun i ↦ -x.toFun i⟩⟩

/-- Coordinatewise subtraction on `ImagOct R`. -/
instance [Sub R] : Sub (ImagOct R) := ⟨fun x y ↦ ⟨fun i ↦ x.toFun i - y.toFun i⟩⟩

/-- Coordinatewise scalar multiplication on `ImagOct R`. -/
instance {S : Type*} [SMul S R] : SMul S (ImagOct R) :=
  ⟨fun s x ↦ ⟨fun i ↦ s • x.toFun i⟩⟩

@[simp, grind =] theorem zero_toFun [Zero R] (i : Fin 7) : (0 : ImagOct R).toFun i = 0 := rfl

@[simp, grind =] theorem add_toFun [Add R] (x y : ImagOct R) (i : Fin 7) :
    (x + y).toFun i = x.toFun i + y.toFun i := rfl

@[simp, grind =] theorem neg_toFun [Neg R] (x : ImagOct R) (i : Fin 7) :
    (-x).toFun i = -x.toFun i := rfl

@[simp, grind =] theorem sub_toFun [Sub R] (x y : ImagOct R) (i : Fin 7) :
    (x - y).toFun i = x.toFun i - y.toFun i := rfl

@[simp, grind =] theorem smul_toFun {S : Type*} [SMul S R] (s : S) (x : ImagOct R) (i : Fin 7) :
    (s • x).toFun i = s • x.toFun i := rfl

/-- Additive commutative monoid structure on `ImagOct R`. -/
instance [AddCommMonoid R] : AddCommMonoid (ImagOct R) :=
  Function.Injective.addCommMonoid toFun (fun _ _ h ↦ ImagOct.ext h) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `ImagOct R`. -/
instance [AddCommGroup R] : AddCommGroup (ImagOct R) :=
  Function.Injective.addCommGroup toFun (fun _ _ h ↦ ImagOct.ext h) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `ImagOct R`. -/
instance [Semiring R] : Module R (ImagOct R) :=
  Function.Injective.module R ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ h ↦ ImagOct.ext h)
    (fun _ _ ↦ rfl)

/-- Nontriviality of `ImagOct R` whenever `1 ≠ 0` in `R`. -/
instance [Zero R] [One R] [NeZero (1 : R)] : Nontrivial (ImagOct R) :=
  ⟨⟨0, ⟨fun _ ↦ 1⟩, fun h ↦ (NeZero.ne (1 : R)) (congrArg (fun x ↦ x.toFun 0) h).symm⟩⟩

/-- Canonical linear equivalence between `ImagOct R` and `Fin 7 → R`. -/
def linearEquiv (R : Type*) [Semiring R] : ImagOct R ≃ₗ[R] (Fin 7 → R) where
  toFun := toFun
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem linearEquiv_apply [Semiring R] (x : ImagOct R) :
    linearEquiv R x = x.toFun := rfl

@[simp, grind =] theorem linearEquiv_symm_apply [Semiring R] (f : Fin 7 → R) :
    (linearEquiv R).symm f = ⟨f⟩ := rfl

/-- Standard basis vector $e_i$ (`i : Fin 7`) of `ImagOct R`. -/
def basisVec [Zero R] [One R] (i : Fin 7) : ImagOct R := ⟨Pi.single i 1⟩

/-- Definitional unfolding of `ImagOct.basisVec`. -/
theorem basisVec_def [Zero R] [One R] (i : Fin 7) :
    basisVec (R := R) i = ⟨Pi.single i 1⟩ := rfl

@[simp, grind =] theorem basisVec_toFun [Zero R] [One R] (i j : Fin 7) :
    (basisVec (R := R) i).toFun j = if j = i then 1 else 0 := by
  simp [basisVec_def, Pi.single_apply]

/-- Module basis of `ImagOct R` indexed by `Fin 7`. -/
noncomputable def basis (R : Type*) [Semiring R] : Module.Basis (Fin 7) R (ImagOct R) :=
  Module.Basis.ofEquivFun (linearEquiv R)

@[simp] theorem basis_apply [Semiring R] (i : Fin 7) : basis R i = basisVec i := by
  ext j; simp [basis, basisVec_toFun, Pi.single_apply]

/-- `ImagOct K` has dimension $7$ over any field `K`. -/
theorem finrank_imagOct (K : Type*) [Field K] : Module.finrank K (ImagOct K) = 7 := by
  rw [(linearEquiv K).finrank_eq, Module.finrank_fin_fun]

end ImagOct

section MalcevStructure

variable {R : Type*} [CommRing R]

/-- Commutator bracket `[x, y]` on `ImagOct R`, matching the commutator in `CayleyDickson ℍ[R]`:
$[x, y]_k = \sum_{i, j} 2 \gamma(i, j, k) x_i y_j$. -/
def malcevBracket (x y : ImagOct R) : ImagOct R :=
  ⟨fun k ↦ ∑ i : Fin 7, ∑ j : Fin 7, (2 : R) * (octStruct i j k : R) * x.toFun i * y.toFun j⟩

/-- Definitional unfolding of `malcevBracket`. -/
theorem malcevBracket_def (x y : ImagOct R) :
    malcevBracket x y =
      ⟨fun k ↦ ∑ i : Fin 7, ∑ j : Fin 7,
        (2 : R) * (octStruct i j k : R) * x.toFun i * y.toFun j⟩ := rfl

/-- Coordinate formula for `malcevBracket x y`. -/
@[simp, grind =] theorem malcevBracket_apply (x y : ImagOct R) (k : Fin 7) :
    (malcevBracket x y).toFun k =
      ∑ i : Fin 7, ∑ j : Fin 7, (2 : R) * (octStruct i j k : R) * x.toFun i * y.toFun j := rfl

/-- Bracket notation `⁅x, y⁆` on `ImagOct R` given by `malcevBracket`. -/
instance : Bracket (ImagOct R) (ImagOct R) := ⟨malcevBracket⟩

/-- Evaluates the bracket `[x, y]` on `ImagOct R` via `malcevBracket`. -/
theorem imagOct_bracket_def (x y : ImagOct R) : ⁅x, y⁆ = malcevBracket x y := rfl

/-- Compact explicit coordinate formulas for `malcevBracket x y` at each `k : Fin 7`. -/
theorem malcevBracket_explicit (x y : ImagOct R) (k : Fin 7) :
    (malcevBracket x y).toFun k = match k with
      | 0 => 2 * (x.toFun 1 * y.toFun 2 + x.toFun 3 * y.toFun 4 + x.toFun 5 * y.toFun 6 -
          (x.toFun 2 * y.toFun 1 + x.toFun 4 * y.toFun 3 + x.toFun 6 * y.toFun 5))
      | 1 => 2 * (x.toFun 2 * y.toFun 0 + x.toFun 5 * y.toFun 4 + x.toFun 6 * y.toFun 3 -
          (x.toFun 0 * y.toFun 2 + x.toFun 3 * y.toFun 6 + x.toFun 4 * y.toFun 5))
      | 2 => 2 * (x.toFun 0 * y.toFun 1 + x.toFun 4 * y.toFun 6 + x.toFun 5 * y.toFun 3 -
          (x.toFun 1 * y.toFun 0 + x.toFun 3 * y.toFun 5 + x.toFun 6 * y.toFun 4))
      | 3 => 2 * (x.toFun 1 * y.toFun 6 + x.toFun 2 * y.toFun 5 + x.toFun 4 * y.toFun 0 -
          (x.toFun 0 * y.toFun 4 + x.toFun 5 * y.toFun 2 + x.toFun 6 * y.toFun 1))
      | 4 => 2 * (x.toFun 0 * y.toFun 3 + x.toFun 1 * y.toFun 5 + x.toFun 6 * y.toFun 2 -
          (x.toFun 2 * y.toFun 6 + x.toFun 3 * y.toFun 0 + x.toFun 5 * y.toFun 1))
      | 5 => 2 * (x.toFun 3 * y.toFun 2 + x.toFun 4 * y.toFun 1 + x.toFun 6 * y.toFun 0 -
          (x.toFun 0 * y.toFun 6 + x.toFun 1 * y.toFun 4 + x.toFun 2 * y.toFun 3))
      | 6 => 2 * (x.toFun 0 * y.toFun 5 + x.toFun 2 * y.toFun 4 + x.toFun 3 * y.toFun 1 -
          (x.toFun 1 * y.toFun 3 + x.toFun 4 * y.toFun 2 + x.toFun 5 * y.toFun 0)) := by
  have heval (i j c : Fin 7) :
      (octStruct i j c : R) = ((octStruct i j c : ℤ) : R) := rfl
  fin_cases k
  all_goals
    rw [malcevBracket_apply, Fin.sum_univ_seven]
    simp only [Fin.sum_univ_seven]
    change _ = _
    norm_num [octStruct, octTarget, octSign]
    ring

/-- `octEmbed` maps `malcevBracket x y` to the Cayley--Dickson commutator `x * y - y * x`. -/
theorem octEmbed_malcevBracket (x y : ImagOct R) :
    octEmbed R (malcevBracket x y).toFun =
      octEmbed R x.toFun * octEmbed R y.toFun - octEmbed R y.toFun * octEmbed R x.toFun := by
  have h0 := malcevBracket_explicit x y 0
  have h1 := malcevBracket_explicit x y 1
  have h2 := malcevBracket_explicit x y 2
  have h3 := malcevBracket_explicit x y 3
  have h4 := malcevBracket_explicit x y 4
  have h5 := malcevBracket_explicit x y 5
  have h6 := malcevBracket_explicit x y 6
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  ext <;> simp only [octEmbed_def, CayleyDickson.sub_fst, CayleyDickson.sub_snd,
      CayleyDickson.mul_fst, CayleyDickson.mul_snd]
  · simp; ring
  · rw [h0]; simp; ring
  · rw [h1]; simp; ring
  · rw [h2]; simp; ring
  · rw [h5]; simp; ring
  · rw [h6]; simp; ring
  · rw [h4]; simp; ring
  · rw [h3]; simp; ring

/-- Over a ring where `2` is invertible, `octBasisEquiv` carries `malcevBracket x y` to
`2 • CayleyDickson.cross`. -/
theorem octBasisEquiv_malcevBracket [Invertible (2 : R)] (x y : ImagOct R) :
    (octBasisEquiv R (malcevBracket x y).toFun : CayleyDickson ℍ[R]) =
      (2 : R) • CayleyDickson.cross (octEmbed R x.toFun) (octEmbed R y.toFun) := by
  rw [octBasisEquiv_apply, octEmbed_malcevBracket, CayleyDickson.cross_apply,
    smul_smul, mul_invOf_self, one_smul]

/-- Additivity of `malcevBracket` in its first argument. -/
theorem malcevBracket_add_left (x₁ x₂ y : ImagOct R) :
    malcevBracket (x₁ + x₂) y = malcevBracket x₁ y + malcevBracket x₂ y := by
  ext k; simp only [malcevBracket_apply, ImagOct.add_toFun, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additivity of `malcevBracket` in its second argument. -/
theorem malcevBracket_add_right (x y₁ y₂ : ImagOct R) :
    malcevBracket x (y₁ + y₂) = malcevBracket x y₁ + malcevBracket x y₂ := by
  ext k; simp only [malcevBracket_apply, ImagOct.add_toFun, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `R`-linearity of `malcevBracket` in its first argument. -/
@[simp, grind =] theorem malcevBracket_smul_left (r : R) (x y : ImagOct R) :
    malcevBracket (r • x) y = r • malcevBracket x y := by
  ext k; simp only [malcevBracket_apply, ImagOct.smul_toFun, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `R`-linearity of `malcevBracket` in its second argument. -/
@[simp, grind =] theorem malcevBracket_smul_right (r : R) (x y : ImagOct R) :
    malcevBracket x (r • y) = r • malcevBracket x y := by
  ext k; simp only [malcevBracket_apply, ImagOct.smul_toFun, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Diagonal vanishing `[x, x] = 0` of `malcevBracket`. -/
@[simp, grind =] theorem malcevBracket_self (x : ImagOct R) : malcevBracket x x = 0 := by
  ext k
  fin_cases k <;> (rw [malcevBracket_explicit]; dsimp only; rw [ImagOct.zero_toFun]; ring)

/-- Antisymmetry `[y, x] = -[x, y]` of `malcevBracket`. -/
theorem malcevBracket_swap (x y : ImagOct R) : malcevBracket y x = -malcevBracket x y := by
  ext k
  fin_cases k <;>
    (rw [ImagOct.neg_toFun, malcevBracket_explicit, malcevBracket_explicit]; dsimp only; ring)

@[simp] theorem malcevBracket_zero_left (y : ImagOct R) : malcevBracket 0 y = 0 := by
  have h := malcevBracket_smul_left (0 : R) (0 : ImagOct R) y; rwa [zero_smul, zero_smul] at h

@[simp] theorem malcevBracket_zero_right (x : ImagOct R) : malcevBracket x 0 = 0 := by
  have h := malcevBracket_smul_right (0 : R) x (0 : ImagOct R); rwa [zero_smul, zero_smul] at h

@[simp] theorem malcevBracket_neg_left (x y : ImagOct R) :
    malcevBracket (-x) y = -malcevBracket x y := by
  have h := malcevBracket_smul_left (-1 : R) x y; rwa [neg_one_smul, neg_one_smul] at h

@[simp] theorem malcevBracket_neg_right (x y : ImagOct R) :
    malcevBracket x (-y) = -malcevBracket x y := by
  have h := malcevBracket_smul_right (-1 : R) x y; rwa [neg_one_smul, neg_one_smul] at h

/-- `ImagOct R` is a `MalcevRing` via the commutator subalgebra of the alternative octonions
`CayleyDickson ℍ[R]` (`AltMalcev (CayleyDickson ℍ[R])`), over every commutative ring `R`. -/
instance instMalcevRing : MalcevRing (ImagOct R) where
  add_lie := malcevBracket_add_left
  lie_add := malcevBracket_add_right
  lie_self := malcevBracket_self
  malcev_jacobi x y z := by
    apply ImagOct.ext
    apply octEmbed_injective
    let f : ImagOct R → AltMalcev (CayleyDickson ℍ[R]) := fun u ↦ AltMalcev.of (octEmbed R u.toFun)
    have hf_add (u v : ImagOct R) : f (u + v) = f u + f v := by
      have hmap : (u + v).toFun = u.toFun + v.toFun := rfl
      simp only [f, hmap, map_add, AltMalcev.of_add]
    have hf_lie (u v : ImagOct R) : f ⁅u, v⁆ = ⁅f u, f v⁆ := by
      simp only [f, imagOct_bracket_def, octEmbed_malcevBracket, AltMalcev.lie_def,
        AltMalcev.toRing_of]
    have hf_jac (u v w : ImagOct R) :
        f (malcevJacobian u v w) = malcevJacobian (f u) (f v) (f w) := by
      simp only [malcevJacobian_apply, hf_add, hf_lie]
    have hjac := MalcevRing.malcev_jacobi (f x) (f y) (f z)
    rw [← hf_lie x z, ← hf_jac x y ⁅x, z⁆, ← hf_jac x y z,
      ← hf_lie (malcevJacobian x y z) x] at hjac
    exact congrArg AltMalcev.toRing hjac

/-- `ImagOct R` is a `MalcevAlgebra R` over every commutative ring `R`. -/
instance instMalcevAlgebra : MalcevAlgebra R (ImagOct R) where
  __ := (inferInstance : Module R (ImagOct R))
  smul_lie := malcevBracket_smul_left
  lie_smul := malcevBracket_smul_right

/-- Symmetric bilinear invariant form `(x, y) = -4 ∑ i, x_i y_i` on `ImagOct R`. -/
def malcevForm (x y : ImagOct R) : R :=
  -(4 : R) * ∑ i : Fin 7, x.toFun i * y.toFun i

/-- Definitional unfolding of `malcevForm`. -/
theorem malcevForm_def (x y : ImagOct R) :
    malcevForm x y = -(4 : R) * ∑ i : Fin 7, x.toFun i * y.toFun i := rfl

@[grind =] theorem malcevForm_apply (x y : ImagOct R) :
    malcevForm x y = -(4 : R) * ∑ i : Fin 7, x.toFun i * y.toFun i := rfl

/-- `malcevForm` equals `-4` times `CayleyDickson.imaginaryForm` under `octEmbed R`. -/
theorem malcevForm_eq_imaginaryForm (x y : ImagOct R) :
    malcevForm x y =
      -(4 : R) * CayleyDickson.imaginaryForm (octEmbed R x.toFun) (octEmbed R y.toFun) := by
  simp only [malcevForm_apply, CayleyDickson.imaginaryForm_apply, octEmbed_def,
    Fin.sum_univ_seven, CayleyDickson.mul_fst]
  simp; ring

/-- Symmetry `(x, y) = (y, x)` of `malcevForm`. -/
theorem malcevForm_comm (x y : ImagOct R) : malcevForm x y = malcevForm y x := by
  simp only [malcevForm_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem malcevForm_zero_left (y : ImagOct R) : malcevForm 0 y = 0 := by
  simp [malcevForm_apply]

@[simp] theorem malcevForm_zero_right (x : ImagOct R) : malcevForm x 0 = 0 := by
  simp [malcevForm_apply]

/-- Additivity of `malcevForm` in its first argument. -/
theorem malcevForm_add_left (x₁ x₂ y : ImagOct R) :
    malcevForm (x₁ + x₂) y = malcevForm x₁ y + malcevForm x₂ y := by
  simp only [malcevForm_apply, ImagOct.add_toFun, add_mul, Finset.sum_add_distrib, mul_add]

/-- Additivity of `malcevForm` in its second argument. -/
theorem malcevForm_add_right (x y₁ y₂ : ImagOct R) :
    malcevForm x (y₁ + y₂) = malcevForm x y₁ + malcevForm x y₂ := by
  simp only [malcevForm_apply, ImagOct.add_toFun, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem malcevForm_smul_left (r : R) (x y : ImagOct R) :
    malcevForm (r • x) y = r * malcevForm x y := by
  simp only [malcevForm_apply, ImagOct.smul_toFun, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

@[simp, grind =] theorem malcevForm_smul_right (r : R) (x y : ImagOct R) :
    malcevForm x (r • y) = r * malcevForm x y := by
  rw [malcevForm_comm, malcevForm_smul_left, malcevForm_comm]

/-- Basis values of `malcevForm`: `(e_i, e_i) = -4` and `(e_i, e_j) = 0` for `i ≠ j`. -/
@[grind =] theorem malcevForm_basisVec (i j : Fin 7) :
    malcevForm (ImagOct.basisVec (R := R) i) (ImagOct.basisVec j) =
      if i = j then -(4 : R) else 0 := by
  rw [malcevForm_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro r _ hri; simp [hri]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Basis contraction `(e_i, x) = -4 * x_i`. -/
@[simp] theorem malcevForm_basisVec_left (i : Fin 7) (x : ImagOct R) :
    malcevForm (ImagOct.basisVec i) x = -(4 : R) * x.toFun i := by
  rw [malcevForm_apply, Finset.sum_eq_single i]
  · simp
  · intro r _ hri; simp [hri]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Double-bracket identity `[[x, y], y] = (y, y) x - (x, y) y` on `ImagOct R`. -/
theorem malcevBracket_double_right (x y : ImagOct R) :
    malcevBracket (malcevBracket x y) y = malcevForm y y • x - malcevForm x y • y := by
  have h0 := malcevBracket_explicit x y 0
  have h1 := malcevBracket_explicit x y 1
  have h2 := malcevBracket_explicit x y 2
  have h3 := malcevBracket_explicit x y 3
  have h4 := malcevBracket_explicit x y 4
  have h5 := malcevBracket_explicit x y 5
  have h6 := malcevBracket_explicit x y 6
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  ext k
  fin_cases k <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
     rw [malcevBracket_explicit]; dsimp only
     simp only [h0, h1, h2, h3, h4, h5, h6, ImagOct.sub_toFun, ImagOct.smul_toFun, smul_eq_mul,
       malcevForm_apply, Fin.sum_univ_seven]
     ring)

/-- Basis double-bracket identity `[[e_j, e_i], e_i] = -4 • e_j` for distinct `i ≠ j`. -/
theorem malcevBracket_basis_double {i j : Fin 7} (hij : i ≠ j) :
    malcevBracket (malcevBracket (ImagOct.basisVec (R := R) j) (ImagOct.basisVec i))
      (ImagOct.basisVec i) = -(4 : R) • ImagOct.basisVec j := by
  rw [malcevBracket_double_right, malcevForm_basisVec, malcevForm_basisVec]
  simp [hij.symm]

/-- Coordinate evaluation of `[e_i, e_j]` at `k`. -/
theorem malcevBracket_basis_basis (i j k : Fin 7) :
    (malcevBracket (ImagOct.basisVec (R := R) i) (ImagOct.basisVec j)).toFun k =
      (2 : R) * (octStruct i j k : R) := by
  rw [malcevBracket_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro a _ hai; simp [hai]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Expansion of `[s, e_j]` along basis coordinates. -/
theorem malcevBracket_basis_right (s : ImagOct R) (j k : Fin 7) :
    (malcevBracket s (ImagOct.basisVec j)).toFun k =
      ∑ i : Fin 7, (2 : R) * (octStruct i j k : R) * s.toFun i := by
  rw [malcevBracket_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- For distinct `i, j : Fin 7`, the `octTarget i j` coordinate of `[s, e_j]` is
`2 * octSign i j * s_i`. -/
theorem malcevBracket_basis_target_apply (s : ImagOct R) {i j : Fin 7} (hij : i ≠ j) :
    (malcevBracket s (ImagOct.basisVec j)).toFun (octTarget i j) =
      (2 : R) * (octSign i j : R) * s.toFun i := by
  rw [malcevBracket_basis_right, Finset.sum_eq_single i]
  · rw [octStruct_target_right hij]; simp
  · intro r _ hri; rw [octStruct_target_right hij]; simp [hri]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Non-Lie Malcev witness: over any commutative ring `R` in which `(12 : R) ≠ 0`, `ImagOct R` is
a non-Lie Malcev algebra (`malcevJacobian ≠ 0`). -/
theorem exists_malcevJacobian_ne_zero (h12 : (12 : R) ≠ 0) :
    ∃ x y z : ImagOct R, malcevJacobian x y z ≠ 0 := by
  refine ⟨ImagOct.basisVec 0, ImagOct.basisVec 3, ImagOct.basisVec 1, ?_⟩
  intro h
  have h5 := congrArg (fun u : ImagOct R ↦ u.toFun 5) h
  have hcalc : (malcevJacobian (ImagOct.basisVec (R := R) 0) (ImagOct.basisVec 3)
      (ImagOct.basisVec 1)).toFun 5 = (12 : R) := by
    simp only [malcevJacobian_apply, imagOct_bracket_def, ImagOct.add_toFun,
      malcevBracket_explicit, ImagOct.basisVec_toFun, Fin.isValue]
    norm_num
  rw [hcalc, ImagOct.zero_toFun] at h5
  exact h12 h5

/-- Negative Lie-bracket witness on `ImagOct ℚ`: `ImagOct ℚ` is not a Lie algebra. -/
theorem exists_malcevJacobian_ne_zero_rat :
    ∃ x y z : ImagOct ℚ, malcevJacobian x y z ≠ 0 :=
  exists_malcevJacobian_ne_zero (by norm_num)

end MalcevStructure

end StructurableAlgebra
