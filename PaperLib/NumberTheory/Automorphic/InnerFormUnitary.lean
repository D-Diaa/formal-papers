/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Inner Forms, Harish-Chandra Discrete Packets, and Strong Base Change

Algebraic, cohomological, and combinatorial foundations for global Hermitian inner forms of
unitary groups $G / F^+$, their Harish-Chandra discrete-series $L$-packets and regular
cohomological Hodge--Tate infinity types, and weak-to-strong isobaric conjugate self-dual base
change from $G(\mathbb{A}_{F^+})$ to $\mathrm{GL}_n(\mathbb{A}_E)$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Landherr--Kottwitz Classification and Clozel's Rank Parity Dichotomy**: diagonal signature
   Gram matrices `sigGramMat`, global invariant tables `ArchSignature`, symmetric-space complex
   dimension `shimuraHalfDim`, quasi-split normalized Kottwitz--Landherr reciprocity
   `archDiscParity` / `IsLandherrBalanced`, and Clozel's odd-versus-even rank scaling dichotomy
   (`scaleHasseAt`).
2. **Harish-Chandra Discrete-Series Packets and Regular Cohomological Weights**: global discrete
   packet cardinalities `globalPacketCard`, dominant (`Antitone`) and regular Hodge--Tate
   (`StrictAnti`) weights, bijection `hodgeShiftN` / `cohomFromHodge`, contragredient involution
   `dualWeightN`, and Shin's reflection identity.
3. **Weak-to-Strong Isobaric Base Change and Inner-Form Rigidity**: unramified Satake matrices
   `satakeDiagMat`, Frobenius and Euler polynomials `frobCharPoly` and `localEulerPoly`, multiset
   root determination over integral domains, single-split-place cuspidality `IsIsobaricPart`, and
   Jacquet--Langlands inner-form transfer `SameInnerDescent` on `SplitSatakePacket`.
4. **Closed Ground Realizations and Sharpness Counterexamples**: multi-place ground inner forms
   and cuspidal packets in ranks `3` and `4` over `ℚ` and `ZMod 17`, plus five counterexamples
   including rational quasi-split normalization sharpness (`U(1, 1)`, `U(2, 1)`, `U(2, 0)`).

## Main definitions

* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.sigGramDiag`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.sigGramMat`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.ArchSignature`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.IsAdmissibleSig`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.IsTotallyDefinite`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.IsShimuraSig`
* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.archDiscParity`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.finiteHasseSum`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.IsLandherrBalanced`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.scaleHasseAt`
* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.globalPacketCard`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.hodgeShiftN`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.cohomFromHodge`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.dualWeightN`
* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.conjSatake`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.satakeDiagMat`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.frobCharPoly`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.localEulerPoly`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.satakeMultiset`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.IsIsobaricPart`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.SplitSatakePacket`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.SameWeakTransfer`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.SameInnerDescent`

## Main results

* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.det_sigGramMat`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.odd_rank_landherr_compensation`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.scaleHasseAt_eq_self_of_even`
* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.antitone_iff_strictAnti_hodgeShiftN`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.hodgeShiftN_dual_reflection`
* `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.localEulerPoly_eq_iff_satakeMultiset_eq`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.weak_to_strong_split_rigidity`,
  `PaperLib.NumberTheory.Automorphic.InnerFormUnitary.inner_descent_definite_to_shimura`

## References

* W. Landherr (1936), *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen
  Zahlkörper*, Abh. Math. Sem. Univ. Hamburg **11**, 245--248, `doi:10.1007/BF02940728`,
  `Zbl 0013.24302`.
* R. E. Kottwitz (1984), *Stable trace formula: cuspidal tempered terms*, Duke Math. J. **51**,
  no. 3, 611--650, `doi:10.1215/S0012-7094-84-05129-9`, `MR0757954`, `Zbl 0576.22015`;
  R. E. Kottwitz (1992), *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  **5**, no. 2, 373--444, `doi:10.1090/S0894-0347-1992-1124982-1`, `MR1124982`, `Zbl 0796.14014`.
* L. Clozel (1991), *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. Inst. Hautes Études Sci. **73**, 97--145,
  `doi:10.1007/BF02699257`.
* M. Harris and J.-P. Labesse (2004), *Conditional base change for unitary groups*, Asian J. Math.
  **8**, no. 4, 653--684.
* J.-P. Labesse (2011), *Changement de base CM et séries discrètes*, Ch. `[L.IV.A]` in *On the
  Stabilization of the Trace Formula*, Vol. 1, International Press, 429--470,
  `ISBN 978-1-57146-227-5`, `MR2856380`, `Zbl 1255.11027`.
* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173**, no. 3, 1645--1741, `doi:10.4007/annals.2011.173.3.9`, `MR2800722`,
  `Zbl 1269.11053`.
* C. P. Mok (2015), *Endoscopic classification of representations of quasi-split unitary groups*,
  Mem. Amer. Math. Soc. **235**, no. 1108, `doi:10.1090/memo/1108`, `ISBN 978-1-4704-1041-4`,
  `MR3338302`, `Zbl 1316.22018`.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.InnerFormUnitary

/-! ### Pillar 1: Landherr--Kottwitz Classification and Clozel's Rank Parity Dichotomy -/

/-- Diagonal entries `(-1, …, -1, 1, …, 1)` of the real signature-`(n - q, q)` Gram form. -/
@[expose]
def sigGramDiag (n q : ℕ) : Fin n → ℤ := fun i ↦ if i.val < q then -1 else 1

/-- Unfolding formula for `sigGramDiag` at coordinate `i`. -/
@[scoped simp] theorem sigGramDiag_apply (n q : ℕ) (i : Fin n) :
    sigGramDiag n q i = if i.val < q then -1 else 1 := rfl

/-- Standard diagonal signature-`(n - q, q)` Gram matrix over `ℤ`. -/
@[expose]
def sigGramMat (n q : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (sigGramDiag n q)

/-- Every diagonal entry of `sigGramMat n q` squares to `1`. -/
theorem sigGramDiag_sq (n q : ℕ) (i : Fin n) : sigGramDiag n q i * sigGramDiag n q i = 1 := by
  simp only [sigGramDiag_apply]
  split_ifs
  · norm_num
  · norm_num

/-- `sigGramMat n q` is symmetric and involutive (`sigGramMat n q * sigGramMat n q = 1`). -/
theorem sigGramMat_transpose_and_sq (n q : ℕ) :
    (sigGramMat n q).transpose = sigGramMat n q ∧ sigGramMat n q * sigGramMat n q = 1 := by
  refine ⟨Matrix.diagonal_transpose (sigGramDiag n q), ?_⟩
  rw [sigGramMat, Matrix.diagonal_mul_diagonal]
  have hsq : (fun i : Fin n ↦ sigGramDiag n q i * sigGramDiag n q i) = fun _ ↦ 1 :=
    funext (sigGramDiag_sq n q)
  rw [hsq, Matrix.diagonal_one]

/-- Exact Landherr--Kottwitz real discriminant sign: for `q ≤ n`, the signature-`(n - q, q)`
diagonal Gram matrix has determinant `(-1) ^ q`. -/
theorem det_sigGramMat (n q : ℕ) (hq : q ≤ n) : (sigGramMat n q).det = (-1 : ℤ) ^ q := by
  rw [sigGramMat, Matrix.det_diagonal]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < q)]
  have hneg :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < q), sigGramDiag n q i) =
        (-1 : ℤ) ^ q := by
    have hval :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < q), sigGramDiag n q i) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < q), (-1 : ℤ) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [Finset.mem_filter] at hi
      simp [sigGramDiag_apply, hi.2]
    have hset :
        Finset.univ.filter (fun i : Fin n ↦ i.val < q) =
          Finset.map (Fin.castLEEmb hq) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hval, Finset.prod_const, hset, Finset.card_map, Finset.card_fin]
  have hpos :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < q), sigGramDiag n q i) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i hi
    rw [Finset.mem_filter] at hi
    simp [sigGramDiag_apply, hi.2]
  rw [hneg, hpos, mul_one]

/-- Scalar rescaling of `sigGramMat n q` by `c : ℤ` multiplies its determinant by `c ^ n`,
yielding `c ^ n * (-1) ^ q` when `q ≤ n`. -/
theorem det_smul_gram (n q : ℕ) (hq : q ≤ n) (c : ℤ) :
    (c • sigGramMat n q).det = c ^ n * (-1 : ℤ) ^ q := by
  rw [Matrix.det_smul, Fintype.card_fin, det_sigGramMat n q hq]

/-- Global Landherr--Kottwitz local invariant table of a unitary inner form `G / F⁺` over a
totally real field of degree `g` with `r` tracked nonsplit finite places. -/
@[ext]
structure ArchSignature (g r : ℕ) where
  /-- Rank `n = dim_E V` of the global Hermitian space. -/
  rank : ℕ
  /-- Negative inertia index `q_v` at each real place `v : Fin g`. -/
  negInertia : Fin g → ℕ
  /-- Local Hasse/discriminant class in `ZMod 2` at each tracked nonsplit finite place. -/
  finiteHasse : Fin r → ZMod 2

/-- Admissibility of a global unitary signature: `1 ≤ rank`, `1 ≤ g`, and `q_v ≤ rank`. -/
@[expose]
def IsAdmissibleSig {g r : ℕ} (sig : ArchSignature g r) : Prop :=
  1 ≤ sig.rank ∧ 1 ≤ g ∧ ∀ v : Fin g, sig.negInertia v ≤ sig.rank

/-- Positive inertia index `p_v = rank - q_v` at a real place `v`. -/
@[expose]
def posInertia {g r : ℕ} (sig : ArchSignature g r) (v : Fin g) : ℕ :=
  sig.rank - sig.negInertia v

/-- Unfolding formula for `posInertia`. -/
@[scoped simp]
theorem posInertia_apply {g r : ℕ} (sig : ArchSignature g r) (v : Fin g) :
    posInertia sig v = sig.rank - sig.negInertia v := rfl

/-- When `negInertia v ≤ rank`, positive and negative inertias sum to `rank`. -/
theorem posInertia_add_negInertia {g r : ℕ} (sig : ArchSignature g r) (v : Fin g)
    (hv : sig.negInertia v ≤ sig.rank) :
    posInertia sig v + sig.negInertia v = sig.rank ∧ posInertia sig v ≤ sig.rank := by
  simp only [posInertia_apply]
  omega

/-- Real split rank `min(p_v, q_v)` of the local unitary group `U(p_v, q_v)` at place `v`. -/
@[expose]
def localSplitRank {g r : ℕ} (sig : ArchSignature g r) (v : Fin g) : ℕ :=
  min (posInertia sig v) (sig.negInertia v)

/-- Unfolding formula for `localSplitRank`. -/
@[scoped simp]
theorem localSplitRank_apply {g r : ℕ} (sig : ArchSignature g r) (v : Fin g) :
    localSplitRank sig v = min (posInertia sig v) (sig.negInertia v) := rfl

/-- Twice the local real split rank `min(p_v, q_v)` never exceeds the ambient rank `n`. -/
theorem two_mul_localSplitRank_le {g r : ℕ} (sig : ArchSignature g r) (v : Fin g)
    (hv : sig.negInertia v ≤ sig.rank) : 2 * localSplitRank sig v ≤ sig.rank := by
  simp only [localSplitRank_apply, posInertia_apply]
  omega

/-- Complex dimension `∑_v p_v q_v` of the Hermitian symmetric domain attached to `sig`. -/
@[expose]
def shimuraHalfDim {g r : ℕ} (sig : ArchSignature g r) : ℕ :=
  ∑ v : Fin g, posInertia sig v * sig.negInertia v

/-- Total definiteness (compactness at every real place): `q_v = 0` or `q_v = n` for all `v`. -/
@[expose]
def IsTotallyDefinite {g r : ℕ} (sig : ArchSignature g r) : Prop :=
  ∀ v : Fin g, sig.negInertia v = 0 ∨ sig.negInertia v = sig.rank

/-- Under `∀ v, negInertia v ≤ rank`, `shimuraHalfDim sig = 0` iff `sig` is totally definite. -/
theorem shimuraHalfDim_eq_zero_iff {g r : ℕ} (sig : ArchSignature g r)
    (hbnd : ∀ v : Fin g, sig.negInertia v ≤ sig.rank) :
    shimuraHalfDim sig = 0 ↔ IsTotallyDefinite sig := by
  rw [shimuraHalfDim, Finset.sum_eq_zero_iff]
  constructor
  · intro h v
    have hv := h v (Finset.mem_univ v)
    rw [mul_eq_zero, posInertia_apply] at hv
    have hle := hbnd v
    rcases hv with hp | hq
    · right
      omega
    · exact Or.inl hq
  · intro h v _
    rcases h v with h0 | hrk
    · rw [h0, mul_zero]
    · rw [posInertia_apply, hrk, Nat.sub_self, zero_mul]

/-- Total definiteness is equivalent to vanishing real split rank `min(p_v, q_v) = 0` everywhere. -/
theorem isTotallyDefinite_iff_localSplitRank_zero {g r : ℕ} (sig : ArchSignature g r)
    (hbnd : ∀ v : Fin g, sig.negInertia v ≤ sig.rank) :
    IsTotallyDefinite sig ↔ ∀ v : Fin g, localSplitRank sig v = 0 := by
  constructor
  · intro hdef v
    rw [localSplitRank_apply, posInertia_apply]
    rcases hdef v with h0 | hrk
    · rw [h0]
      exact Nat.min_eq_right (Nat.zero_le _)
    · rw [hrk, Nat.sub_self]
      exact Nat.min_eq_left (Nat.zero_le _)
  · intro hsp v
    have hv := hsp v
    rw [localSplitRank_apply, posInertia_apply] at hv
    have hle := hbnd v
    by_cases hq : sig.negInertia v = 0
    · exact Or.inl hq
    · right
      omega

/-- Distinguished Shimura signature `(n - 1, 1) × (n, 0)^{g - 1}` concentrated at place `v₀`. -/
@[expose]
def IsShimuraSig {g r : ℕ} (sig : ArchSignature g r) (v₀ : Fin g) : Prop :=
  IsAdmissibleSig sig ∧ sig.negInertia v₀ = 1 ∧ ∀ v : Fin g, v ≠ v₀ → sig.negInertia v = 0

/-- For a Shimura signature `(n - 1, 1) × (n, 0)^{g - 1}`, `shimuraHalfDim sig = sig.rank - 1`
and `∑_v q_v = 1`. -/
theorem shimuraHalfDim_of_isShimuraSig {g r : ℕ} (sig : ArchSignature g r) (v₀ : Fin g)
    (hshim : IsShimuraSig sig v₀) :
    1 ≤ sig.rank ∧ shimuraHalfDim sig = sig.rank - 1 ∧ (∑ v : Fin g, sig.negInertia v) = 1 := by
  rcases hshim with ⟨⟨hrk, _, _⟩, hv₀, hrest⟩
  refine ⟨hrk, ?_, ?_⟩
  · rw [shimuraHalfDim, Finset.sum_eq_single v₀]
    · rw [posInertia_apply, hv₀, mul_one]
    · intro v _ hne
      rw [hrest v hne, mul_zero]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ v₀))
  · rw [Finset.sum_eq_single v₀]
    · exact hv₀
    · exact fun v _ hne ↦ hrest v hne
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ v₀))

/-- At the noncompact place `v₀` of a Shimura signature of rank `n ≥ 2`, `localSplitRank = 1`. -/
theorem localSplitRank_of_isShimuraSig {g r : ℕ} (sig : ArchSignature g r) (v₀ : Fin g)
    (hshim : IsShimuraSig sig v₀) (hrk2 : 2 ≤ sig.rank) : localSplitRank sig v₀ = 1 := by
  rcases hshim with ⟨_, hv₀, _⟩
  rw [localSplitRank_apply, posInertia_apply, hv₀]
  omega

/-- Global archimedean Kottwitz--Landherr discriminant parity
`∑_v ((q_v + rank * (rank - 1) / 2 : ℕ) : ZMod 2)` in `ZMod 2`, matching the quasi-split
normalization `(-1)^{n(n - 1)/2} det Φ_v` at each real place `v`. -/
@[expose]
def archDiscParity {g r : ℕ} (sig : ArchSignature g r) : ZMod 2 :=
  ∑ v : Fin g, ((sig.negInertia v + sig.rank * (sig.rank - 1) / 2 : ℕ) : ZMod 2)

/-- Decomposition of `archDiscParity sig` into the sum of negative inertia parities plus the
total quasi-split normalization shift `g * (sig.rank * (sig.rank - 1) / 2)`. -/
theorem archDiscParity_eq_sum_add {g r : ℕ} (sig : ArchSignature g r) :
    archDiscParity sig =
      (∑ v : Fin g, (sig.negInertia v : ZMod 2)) +
        ((g * (sig.rank * (sig.rank - 1) / 2) : ℕ) : ZMod 2) := by
  simp only [archDiscParity, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]

private theorem even_mul_tri_iff (g n : ℕ) :
    Even (g * (n * (n - 1) / 2)) ↔ Even g ∨ n % 4 = 0 ∨ n % 4 = 1 := by
  rw [Nat.even_mul]
  suffices htri : Even (n * (n - 1) / 2) ↔ n % 4 = 0 ∨ n % 4 = 1 by rw [htri]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  set q := n / 4
  set r := n % 4
  have hdecomp : n = 4 * q + r := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdecomp]
  interval_cases r
  · simp only [add_zero]
    have hmul : 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) := by ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
    exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨q * (4 * q - 1), by ring⟩⟩
  · simp only [Nat.add_sub_cancel]
    have hmul : (4 * q + 1) * (4 * q) = 2 * (2 * ((4 * q + 1) * q)) := by ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
    exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨(4 * q + 1) * q, by ring⟩⟩
  · have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [hsub]
    have hmul : (4 * q + 2) * (4 * q + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
    refine ⟨fun hev ↦ ?_, fun h ↦ by simp at h⟩
    obtain ⟨m, hm⟩ := hev
    omega
  · have hsub : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    rw [hsub]
    have hmul : (4 * q + 3) * (4 * q + 2) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
    refine ⟨fun hev ↦ ?_, fun h ↦ by simp at h⟩
    obtain ⟨m, hm⟩ := hev
    omega

/-- The quasi-split Landherr shift `g * (sig.rank * (sig.rank - 1) / 2)` is even iff `g` is
even or `sig.rank % 4 = 0 ∨ sig.rank % 4 = 1`. -/
theorem even_quasiSplitShift_iff {g r : ℕ} (sig : ArchSignature g r) :
    Even (g * (sig.rank * (sig.rank - 1) / 2)) ↔
      Even g ∨ sig.rank % 4 = 0 ∨ sig.rank % 4 = 1 :=
  even_mul_tri_iff g sig.rank

/-- Sum of finite nonsplit Hasse/discriminant invariants `∑_w finiteHasse w` in `ZMod 2`. -/
@[expose]
def finiteHasseSum {g r : ℕ} (sig : ArchSignature g r) : ZMod 2 :=
  ∑ w : Fin r, sig.finiteHasse w

/-- Kottwitz--Landherr global reciprocity condition `archDiscParity + finiteHasseSum = 0`. -/
@[expose]
def IsLandherrBalanced {g r : ℕ} (sig : ArchSignature g r) : Prop :=
  archDiscParity sig + finiteHasseSum sig = 0

/-- Global Landherr reciprocity holds iff `finiteHasseSum sig = archDiscParity sig`. -/
theorem isLandherrBalanced_iff_eq {g r : ℕ} (sig : ArchSignature g r) :
    IsLandherrBalanced sig ↔ finiteHasseSum sig = archDiscParity sig := by
  rw [IsLandherrBalanced]
  constructor
  · intro h
    calc
      finiteHasseSum sig = archDiscParity sig + archDiscParity sig + finiteHasseSum sig := by
        rw [CharTwo.add_self_eq_zero, zero_add]
      _ = archDiscParity sig + (archDiscParity sig + finiteHasseSum sig) := by ring
      _ = archDiscParity sig := by rw [h, add_zero]
  · intro h
    rw [h]
    exact CharTwo.add_self_eq_zero (archDiscParity sig)

/-- Rescaling a rank-`n` Hermitian form `Φ ↦ c • Φ` at a nonsplit finite place `w₀` where `c` is
a local non-norm from `E_{w₀}` shifts `finiteHasse w₀` by `(rank : ZMod 2)`. -/
@[expose]
def scaleHasseAt {g r : ℕ} (sig : ArchSignature g r) (w₀ : Fin r) : ArchSignature g r where
  rank := sig.rank
  negInertia := sig.negInertia
  finiteHasse := fun w ↦
    if w = w₀ then sig.finiteHasse w + (sig.rank : ZMod 2) else sig.finiteHasse w

/-- Twice rescaling at the same nonsplit finite place `w₀` acts as the identity. -/
@[scoped simp] theorem scaleHasseAt_involutive {g r : ℕ} (sig : ArchSignature g r) (w₀ : Fin r) :
    scaleHasseAt (scaleHasseAt sig w₀) w₀ = sig := by
  refine ArchSignature.ext rfl rfl ?_
  funext w
  simp only [scaleHasseAt]
  split_ifs
  · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rfl

/-- Rescaling at `w₀` preserves `archDiscParity` and shifts `finiteHasseSum` by `(rank : ZMod 2)`.
-/
theorem finiteHasseSum_scaleHasseAt {g r : ℕ} (sig : ArchSignature g r) (w₀ : Fin r) :
    archDiscParity (scaleHasseAt sig w₀) = archDiscParity sig ∧
      finiteHasseSum (scaleHasseAt sig w₀) = finiteHasseSum sig + (sig.rank : ZMod 2) := by
  refine ⟨rfl, ?_⟩
  simp only [finiteHasseSum, scaleHasseAt]
  have hsplit :
      (∑ w : Fin r,
          (if w = w₀ then sig.finiteHasse w + (sig.rank : ZMod 2) else sig.finiteHasse w)) =
        (∑ w : Fin r, sig.finiteHasse w) +
          ∑ w : Fin r, (if w = w₀ then (sig.rank : ZMod 2) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    split_ifs
    · rfl
    · rw [add_zero]
  rw [hsplit, Finset.sum_ite_eq' Finset.univ w₀]
  simp

/-- Clozel's odd-rank compensation theorem: when `Odd sig.rank`, either `sig` or
`scaleHasseAt sig w₀` satisfies `IsLandherrBalanced`. -/
theorem odd_rank_landherr_compensation {g r : ℕ} (sig : ArchSignature g r) (w₀ : Fin r)
    (hodd : Odd sig.rank) :
    IsLandherrBalanced sig ∨ IsLandherrBalanced (scaleHasseAt sig w₀) := by
  have hrk1 : (sig.rank : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod sig.rank 2, Nat.odd_iff.mp hodd, Nat.cast_one]
  generalize hs : archDiscParity sig + finiteHasseSum sig = s
  rcases (by fin_cases s <;> [left; right] <;> rfl : s = 0 ∨ s = 1) with rfl | rfl
  · exact Or.inl hs
  · right
    obtain ⟨harch, hfin⟩ := finiteHasseSum_scaleHasseAt sig w₀
    rw [IsLandherrBalanced, harch, hfin, hrk1, ← add_assoc, hs]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)

/-- When `Odd sig.rank`, `scaleHasseAt sig w₀` is Landherr-balanced iff `sig` is not. -/
theorem isLandherrBalanced_scaleHasseAt_odd_iff {g r : ℕ} (sig : ArchSignature g r) (w₀ : Fin r)
    (hodd : Odd sig.rank) :
    IsLandherrBalanced (scaleHasseAt sig w₀) ↔ ¬ IsLandherrBalanced sig := by
  have hrk1 : (sig.rank : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod sig.rank 2, Nat.odd_iff.mp hodd, Nat.cast_one]
  obtain ⟨harch, hfin⟩ := finiteHasseSum_scaleHasseAt sig w₀
  rw [IsLandherrBalanced, IsLandherrBalanced, harch, hfin, hrk1, ← add_assoc]
  generalize hs : archDiscParity sig + finiteHasseSum sig = s
  rcases (by fin_cases s <;> [left; right] <;> rfl : s = 0 ∨ s = 1) with rfl | rfl <;> decide

/-- Clozel's even-rank scaling invariance theorem: when `Even sig.rank`, `scaleHasseAt sig w₀ = sig`
and the Landherr obstruction is invariant under scalar rescaling. -/
theorem scaleHasseAt_eq_self_of_even {g r : ℕ} (sig : ArchSignature g r) (w₀ : Fin r)
    (heven : Even sig.rank) :
    scaleHasseAt sig w₀ = sig ∧
      (IsLandherrBalanced (scaleHasseAt sig w₀) ↔ IsLandherrBalanced sig) := by
  have heq : scaleHasseAt sig w₀ = sig := by
    refine ArchSignature.ext rfl rfl ?_
    funext w
    simp only [scaleHasseAt]
    split_ifs
    · rw [(ZMod.natCast_eq_zero_iff sig.rank 2).mpr heven.two_dvd, add_zero]
    · rfl
  exact ⟨heq, by rw [heq]⟩

/-- Exact archimedean parity of a Shimura signature `(n - 1, 1) × (n, 0)^{g - 1}`:
`archDiscParity sig = 1 + (g * (n * (n - 1) / 2) : ZMod 2)`. -/
theorem archDiscParity_of_isShimuraSig_eq {g r : ℕ} (sig : ArchSignature g r) (v₀ : Fin g)
    (hshim : IsShimuraSig sig v₀) :
    archDiscParity sig = 1 + ((g * (sig.rank * (sig.rank - 1) / 2) : ℕ) : ZMod 2) := by
  rcases hshim with ⟨_, hv₀, hrest⟩
  rw [archDiscParity_eq_sum_add, Finset.sum_eq_single v₀]
  · rw [hv₀, Nat.cast_one]
  · intro v _ hne
    rw [hrest v hne, Nat.cast_zero]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ v₀))

/-- When `Even (g * (sig.rank * (sig.rank - 1) / 2))` (i.e. `Even g` or
`sig.rank % 4 ∈ {0, 1}`), every Shimura signature `(n - 1, 1) × (n, 0)^{g - 1}` has
`archDiscParity sig = 1`. -/
theorem archDiscParity_of_isShimuraSig {g r : ℕ} (sig : ArchSignature g r) (v₀ : Fin g)
    (hshim : IsShimuraSig sig v₀)
    (hpar : Even (g * (sig.rank * (sig.rank - 1) / 2))) : archDiscParity sig = 1 := by
  rw [archDiscParity_of_isShimuraSig_eq sig v₀ hshim,
    (ZMod.natCast_eq_zero_iff _ 2).mpr hpar.two_dvd, add_zero]

/-- Unramified Shimura parity obstruction: under `Even (g * (sig.rank * (sig.rank - 1) / 2))`,
no Shimura signature `(n - 1, 1) × (n, 0)^{g - 1}` can have `finiteHasse = 0` at all finite
nonsplit places. -/
theorem not_isLandherrBalanced_of_shimura_unramified {g r : ℕ} (sig : ArchSignature g r)
    (v₀ : Fin g) (hshim : IsShimuraSig sig v₀)
    (hpar : Even (g * (sig.rank * (sig.rank - 1) / 2)))
    (hunram : ∀ w : Fin r, sig.finiteHasse w = 0) :
    ¬ IsLandherrBalanced sig := by
  rw [IsLandherrBalanced, archDiscParity_of_isShimuraSig sig v₀ hshim hpar]
  have hfin : finiteHasseSum sig = 0 := Finset.sum_eq_zero (fun w _ ↦ hunram w)
  rw [hfin, add_zero]
  exact one_ne_zero

/-- Under `Even (g * (sig.rank * (sig.rank - 1) / 2))`, any Landherr-balanced Shimura unitary
inner form must carry `finiteHasse w = 1` at some nonsplit finite place `w`. -/
theorem exists_ramified_place_of_shimura_landherr {g r : ℕ} (sig : ArchSignature g r)
    (v₀ : Fin g) (hshim : IsShimuraSig sig v₀)
    (hpar : Even (g * (sig.rank * (sig.rank - 1) / 2)))
    (hbal : IsLandherrBalanced sig) :
    ∃ w : Fin r, sig.finiteHasse w = 1 := by
  by_contra hno
  have hunram : ∀ w : Fin r, sig.finiteHasse w = 0 := by
    intro w
    by_contra hne
    refine hno ⟨w, ?_⟩
    generalize hw : sig.finiteHasse w = x
    rcases (by fin_cases x <;> [left; right] <;> rfl : x = 0 ∨ x = 1) with rfl | rfl
    · exact absurd hw hne
    · rfl
  exact not_isLandherrBalanced_of_shimura_unramified sig v₀ hshim hpar hunram hbal

/-- Unramified realizability for quasi-split-parity Shimura signatures: when
`Odd (g * (sig.rank * (sig.rank - 1) / 2))` (e.g. `U(1, 1)` or `U(2, 1)` over `ℚ`), a Shimura
signature satisfies Landherr reciprocity unramified everywhere. -/
theorem isLandherrBalanced_of_shimura_unramified_of_odd_shift {g r : ℕ}
    (sig : ArchSignature g r) (v₀ : Fin g) (hshim : IsShimuraSig sig v₀)
    (hodd : Odd (g * (sig.rank * (sig.rank - 1) / 2)))
    (hunram : ∀ w : Fin r, sig.finiteHasse w = 0) :
    archDiscParity sig = 0 ∧ IsLandherrBalanced sig := by
  have ha : archDiscParity sig = 0 := by
    rw [archDiscParity_of_isShimuraSig_eq sig v₀ hshim,
      ← ZMod.natCast_mod _ 2, Nat.odd_iff.mp hodd, Nat.cast_one]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  have hf : finiteHasseSum sig = 0 := Finset.sum_eq_zero (fun w _ ↦ hunram w)
  exact ⟨ha, by rw [IsLandherrBalanced, ha, hf, add_zero]⟩

/-- Unramified realizability for totally positive-definite signatures `(n, 0)^g` when
`Even (g * (sig.rank * (sig.rank - 1) / 2))`. -/
theorem isLandherrBalanced_of_posDef_unramified {g r : ℕ} (sig : ArchSignature g r)
    (hpos : ∀ v : Fin g, sig.negInertia v = 0)
    (hpar : Even (g * (sig.rank * (sig.rank - 1) / 2)))
    (hunram : ∀ w : Fin r, sig.finiteHasse w = 0) : IsLandherrBalanced sig := by
  rw [IsLandherrBalanced, archDiscParity_eq_sum_add, finiteHasseSum]
  have ha : (∑ v : Fin g, (sig.negInertia v : ZMod 2)) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [hpos v, Nat.cast_zero]
  have hs : ((g * (sig.rank * (sig.rank - 1) / 2) : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 2).mpr hpar.two_dvd
  have hf : (∑ w : Fin r, sig.finiteHasse w) = 0 := Finset.sum_eq_zero (fun w _ ↦ hunram w)
  rw [ha, hs, hf, add_zero, add_zero]

/-- Unramified obstruction for totally positive-definite signatures `(n, 0)^g` when
`Odd (g * (sig.rank * (sig.rank - 1) / 2))` (e.g. `U(2, 0)/ℚ` or `U(3, 0)/ℚ`). -/
theorem not_isLandherrBalanced_of_posDef_unramified_of_odd_shift {g r : ℕ}
    (sig : ArchSignature g r) (hpos : ∀ v : Fin g, sig.negInertia v = 0)
    (hodd : Odd (g * (sig.rank * (sig.rank - 1) / 2)))
    (hunram : ∀ w : Fin r, sig.finiteHasse w = 0) : ¬ IsLandherrBalanced sig := by
  rw [IsLandherrBalanced, archDiscParity_eq_sum_add, finiteHasseSum]
  have ha : (∑ v : Fin g, (sig.negInertia v : ZMod 2)) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [hpos v, Nat.cast_zero]
  have hs : ((g * (sig.rank * (sig.rank - 1) / 2) : ℕ) : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod _ 2, Nat.odd_iff.mp hodd, Nat.cast_one]
  have hf : (∑ w : Fin r, sig.finiteHasse w) = 0 := Finset.sum_eq_zero (fun w _ ↦ hunram w)
  rw [ha, hs, hf, zero_add, add_zero]
  exact one_ne_zero

/-- Clozel--Harris--Labesse paired-Shimura realizability: under
`Even (g * (sig.rank * (sig.rank - 1) / 2))`, `(n - 1, 1)^2 × (n, 0)^{g - 2}` at `v₁ ≠ v₂` has
`archDiscParity = 0` and satisfies Landherr reciprocity unramified everywhere. -/
theorem isLandherrBalanced_of_paired_shimura {g r : ℕ} (sig : ArchSignature g r)
    (v₁ v₂ : Fin g) (hne : v₁ ≠ v₂)
    (hv₁ : sig.negInertia v₁ = 1) (hv₂ : sig.negInertia v₂ = 1)
    (hrest : ∀ v : Fin g, v ≠ v₁ → v ≠ v₂ → sig.negInertia v = 0)
    (hpar : Even (g * (sig.rank * (sig.rank - 1) / 2)))
    (hunram : ∀ w : Fin r, sig.finiteHasse w = 0) :
    archDiscParity sig = 0 ∧ IsLandherrBalanced sig := by
  have ha : archDiscParity sig = 0 := by
    rw [archDiscParity_eq_sum_add, (ZMod.natCast_eq_zero_iff _ 2).mpr hpar.two_dvd, add_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({v₁, v₂} : Finset (Fin g)))]
    · rw [Finset.sum_pair hne, hv₁, hv₂, Nat.cast_one]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    · intro v _ hvnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnot
      rw [hrest v hvnot.1 hvnot.2, Nat.cast_zero]
  have hf : finiteHasseSum sig = 0 := Finset.sum_eq_zero (fun w _ ↦ hunram w)
  exact ⟨ha, by rw [IsLandherrBalanced, ha, hf, add_zero]⟩

/-! ### Pillar 2: Harish-Chandra Discrete-Series Packets and Regular Cohomological Weights -/

/-- Global archimedean discrete-series `L`-packet cardinality `∏_v Nat.choose rank p_v`, where
`Nat.choose n p_v` is the local discrete-series `L`-packet cardinality on `U(p_v, n - p_v)`. -/
@[expose]
def globalPacketCard {g r : ℕ} (sig : ArchSignature g r) : ℕ :=
  ∏ v : Fin g, Nat.choose sig.rank (posInertia sig v)

/-- Every admissible unitary signature has strictly positive global archimedean packet size. -/
theorem globalPacketCard_pos {g r : ℕ} (sig : ArchSignature g r) (hsig : IsAdmissibleSig sig) :
    1 ≤ globalPacketCard sig := by
  rcases hsig with ⟨_, _, hbnd⟩
  rw [globalPacketCard]
  refine Finset.one_le_prod ?_
  intro v _
  exact Nat.choose_pos (posInertia_add_negInertia sig v (hbnd v)).2

/-- On any totally definite unitary group, `globalPacketCard sig = 1`. -/
theorem globalPacketCard_of_totallyDefinite {g r : ℕ} (sig : ArchSignature g r)
    (hdef : IsTotallyDefinite sig) : globalPacketCard sig = 1 := by
  rw [globalPacketCard]
  refine Finset.prod_eq_one ?_
  intro v _
  rcases hdef v with h0 | hrk
  · rw [posInertia_apply, h0, Nat.sub_zero, Nat.choose_self]
  · rw [posInertia_apply, hrk, Nat.sub_self, Nat.choose_zero_right]

/-- On a Shimura signature `(n - 1, 1) × (n, 0)^{g - 1}`, `globalPacketCard sig = sig.rank`. -/
theorem globalPacketCard_of_isShimuraSig {g r : ℕ} (sig : ArchSignature g r) (v₀ : Fin g)
    (hshim : IsShimuraSig sig v₀) : globalPacketCard sig = sig.rank := by
  rcases hshim with ⟨⟨hrk, _, _⟩, hv₀, hrest⟩
  rw [globalPacketCard, Finset.prod_eq_single v₀]
  · rw [posInertia_apply, hv₀, Nat.choose_symm hrk, Nat.choose_one_right]
  · intro v _ hne
    rw [posInertia_apply, hrest v hne, Nat.sub_zero, Nat.choose_self]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ v₀))

/-- Shin's `ρ`-shifted cohomological-to-Hodge--Tate map `h_i(wt) = wt_i + (n - 1 - i)`. -/
@[expose]
def hodgeShiftN (n : ℕ) (wt : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ wt i + ((n : ℤ) - 1 - (i.val : ℤ))

/-- Inverse map recovering the cohomological highest weight `wt_i = h_i - (n - 1 - i)`. -/
@[expose]
def cohomFromHodge (n : ℕ) (ht : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ ht i - ((n : ℤ) - 1 - (i.val : ℤ))

/-- Contragredient highest weight `(wt^∨)_i = -wt_{n - 1 - i}` of an algebraic `GL_n`-weight. -/
@[expose]
def dualWeightN (n : ℕ) (wt : Fin n → ℤ) : Fin n → ℤ := fun i ↦ -wt (Fin.rev i)

/-- Coordinate evaluation of `hodgeShiftN`. -/
@[scoped simp] theorem hodgeShiftN_apply (n : ℕ) (wt : Fin n → ℤ) (i : Fin n) :
    hodgeShiftN n wt i = wt i + ((n : ℤ) - 1 - (i.val : ℤ)) := rfl

/-- Coordinate evaluation of `cohomFromHodge`. -/
@[scoped simp] theorem cohomFromHodge_apply (n : ℕ) (ht : Fin n → ℤ) (i : Fin n) :
    cohomFromHodge n ht i = ht i - ((n : ℤ) - 1 - (i.val : ℤ)) := rfl

/-- Coordinate evaluation of `dualWeightN`. -/
@[scoped simp] theorem dualWeightN_apply (n : ℕ) (wt : Fin n → ℤ) (i : Fin n) :
    dualWeightN n wt i = -wt (Fin.rev i) := rfl

/-- `cohomFromHodge n` is a left inverse to `hodgeShiftN n`. -/
@[scoped simp] theorem cohomFromHodge_hodgeShiftN (n : ℕ) (wt : Fin n → ℤ) :
    cohomFromHodge n (hodgeShiftN n wt) = wt := by
  funext i
  simp only [cohomFromHodge_apply, hodgeShiftN_apply]
  ring

/-- `cohomFromHodge n` is a right inverse to `hodgeShiftN n`. -/
@[scoped simp] theorem hodgeShiftN_cohomFromHodge (n : ℕ) (ht : Fin n → ℤ) :
    hodgeShiftN n (cohomFromHodge n ht) = ht := by
  funext i
  simp only [hodgeShiftN_apply, cohomFromHodge_apply]
  ring

/-- `hodgeShiftN n` is a bijection on `Fin n → ℤ`. -/
theorem hodgeShiftN_bijective (n : ℕ) : Function.Bijective (hodgeShiftN n) := by
  refine ⟨?_, fun ht ↦ ⟨cohomFromHodge n ht, hodgeShiftN_cohomFromHodge n ht⟩⟩
  intro wt₁ wt₂ h
  rw [← cohomFromHodge_hodgeShiftN n wt₁, h, cohomFromHodge_hodgeShiftN n wt₂]

/-- Contragredient weight duality `dualWeightN n` is an involution. -/
@[scoped simp] theorem dualWeightN_involutive (n : ℕ) (wt : Fin n → ℤ) :
    dualWeightN n (dualWeightN n wt) = wt := by
  funext i
  simp [dualWeightN_apply, Fin.rev_rev]

/-- `dualWeightN n wt` is dominant (`Antitone`) if and only if `wt` is dominant. -/
theorem antitone_dualWeightN_iff (n : ℕ) (wt : Fin n → ℤ) :
    Antitone (dualWeightN n wt) ↔ Antitone wt := by
  constructor
  · intro h i j hij
    have hstep := h (Fin.rev_le_rev.mpr hij)
    simp only [dualWeightN_apply, Fin.rev_rev] at hstep
    omega
  · intro h i j hij
    have hstep := h (Fin.rev_le_rev.mpr hij)
    simp only [dualWeightN_apply]
    omega

/-- Exact cohomological dominance-to-regularity equivalence: `wt` is dominant (`Antitone wt`)
iff `hodgeShiftN n wt` is strictly decreasing (`StrictAnti (hodgeShiftN n wt)`). -/
theorem antitone_iff_strictAnti_hodgeShiftN (n : ℕ) (wt : Fin n → ℤ) :
    Antitone wt ↔ StrictAnti (hodgeShiftN n wt) := by
  constructor
  · intro hdom i j hij
    have hle : wt j ≤ wt i := hdom (le_of_lt hij)
    have hilt : i.val < j.val := hij
    simp only [hodgeShiftN_apply]
    omega
  · intro hreg
    cases n with
    | zero => exact fun i ↦ i.elim0
    | succ m =>
        rw [Fin.antitone_iff_succ_le]
        intro k
        have hlt := hreg (Fin.castSucc_lt_succ (i := k))
        simp only [hodgeShiftN_apply, Fin.val_castSucc, Fin.val_succ] at hlt
        omega

/-- Any dominant (`Antitone`) cohomological weight yields `n` pairwise distinct Hodge--Tate
numbers. -/
theorem injective_hodgeShiftN_of_antitone (n : ℕ) (wt : Fin n → ℤ) (hdom : Antitone wt) :
    Function.Injective (hodgeShiftN n wt) :=
  ((antitone_iff_strictAnti_hodgeShiftN n wt).mp hdom).injective

/-- Parallel trivial weight `0 : Fin n → ℤ` is dominant, self-dual, and Hodge--Tate regular. -/
theorem strictAnti_hodgeShiftN_zero (n : ℕ) :
    Antitone (0 : Fin n → ℤ) ∧ dualWeightN n 0 = 0 ∧ StrictAnti (hodgeShiftN n 0) := by
  have hdom : Antitone (0 : Fin n → ℤ) := fun _ _ _ ↦ le_rfl
  have hdual : dualWeightN n 0 = 0 := by
    funext i
    simp [dualWeightN_apply]
  exact ⟨hdom, hdual, (antitone_iff_strictAnti_hodgeShiftN n 0).mp hdom⟩

/-- Shin's twisted conjugate-self-dual Hodge--Tate reflection law:
`hodgeShiftN n (dualWeightN n wt) i + hodgeShiftN n wt (Fin.rev i) = n - 1`. -/
theorem hodgeShiftN_dual_reflection (n : ℕ) (wt : Fin n → ℤ) (i : Fin n) :
    hodgeShiftN n (dualWeightN n wt) i + hodgeShiftN n wt (Fin.rev i) = (n : ℤ) - 1 := by
  simp only [hodgeShiftN_apply, dualWeightN_apply, Fin.val_rev]
  have hilt : i.val + 1 ≤ n := i.isLt
  omega

/-- Symmetric Hodge filtration law for self-dual cohomological weights (`dualWeightN n wt = wt`). -/
theorem hodgeShiftN_self_dual_sum (n : ℕ) (wt : Fin n → ℤ)
    (hsd : dualWeightN n wt = wt) (i : Fin n) :
    hodgeShiftN n wt i + hodgeShiftN n wt (Fin.rev i) = (n : ℤ) - 1 := by
  calc
    hodgeShiftN n wt i + hodgeShiftN n wt (Fin.rev i)
        = hodgeShiftN n (dualWeightN n wt) i + hodgeShiftN n wt (Fin.rev i) := by rw [hsd]
    _ = (n : ℤ) - 1 := hodgeShiftN_dual_reflection n wt i

/-! ### Pillar 3: Weak-to-Strong Isobaric Conjugate Self-Dual Base Change and Inner-Form Rigidity -/

/-- Conjugate-dual Satake parameter tuple `(α_{n - 1 - i}⁻¹)` at the conjugate split place `w̄`. -/
@[expose]
def conjSatake {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) : Fin n → Rˣ :=
  fun i ↦ (α (Fin.rev i))⁻¹

/-- Coordinate evaluation of `conjSatake`. -/
@[scoped simp] theorem conjSatake_apply {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ)
    (i : Fin n) : conjSatake n α i = (α (Fin.rev i))⁻¹ := rfl

/-- Conjugate-dual Satake inversion is an involution. -/
@[scoped simp] theorem conjSatake_involutive {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) :
    conjSatake n (conjSatake n α) = α := funext fun i ↦ by simp [conjSatake_apply, Fin.rev_rev]

/-- Semisimple diagonal Satake matrix `diag(α_0, …, α_{n - 1}) ∈ M_n(R)`. -/
@[expose]
def satakeDiagMat {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i ↦ (α i : R))

/-- The determinant of `satakeDiagMat n α` is the unit `∏_i α_i`. -/
theorem det_satakeDiagMat {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) :
    (satakeDiagMat n α).det = ∏ i : Fin n, (α i : R) ∧ IsUnit (satakeDiagMat n α).det := by
  have hdet : (satakeDiagMat n α).det = ∏ i : Fin n, (α i : R) := by
    rw [satakeDiagMat, Matrix.det_diagonal]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact Finset.prod_induction (fun i : Fin n ↦ (α i : R)) IsUnit
    (fun _ _ ha hb ↦ ha.mul hb) isUnit_one (fun i _ ↦ (α i).isUnit)

/-- Monic Frobenius characteristic polynomial `∏_{i : Fin n} (X - α_i) ∈ R[X]`. -/
@[expose]
noncomputable def frobCharPoly {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) :
    Polynomial R := ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : R))

/-- Inverse local Satake Euler polynomial `∏_{i : Fin n} (1 - α_i X) ∈ R[X]`. -/
@[expose]
noncomputable def localEulerPoly {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) :
    Polynomial R := ∏ i : Fin n, (1 - Polynomial.C (α i : R) * Polynomial.X)

/-- Unordered multiset `{α_0, …, α_{n - 1}}` of unramified Satake parameters in `Multiset Rˣ`. -/
@[expose]
def satakeMultiset {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) : Multiset Rˣ :=
  Multiset.map α Finset.univ.val

/-- Cardinality of `satakeMultiset n α` equals `n`. -/
@[scoped simp] theorem card_satakeMultiset {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) :
    (satakeMultiset n α).card = n := by simp [satakeMultiset]

/-- Matrix-determinant formulas expressing `frobCharPoly n α` and `localEulerPoly n α` via
`satakeDiagMat n α` over `R[X]`. -/
theorem det_eq_frobCharPoly_and_localEulerPoly {R : Type*} [CommRing R] (n : ℕ)
    (α : Fin n → Rˣ) :
    ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        (satakeDiagMat n α).map Polynomial.C).det = frobCharPoly n α ∧
      ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
          (Polynomial.X : Polynomial R) • (satakeDiagMat n α).map Polynomial.C).det =
        localEulerPoly n α := by
  constructor
  · have hdiag :
        (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
            (satakeDiagMat n α).map Polynomial.C =
          Matrix.diagonal (fun i : Fin n ↦ Polynomial.X - Polynomial.C (α i : R)) := by
      refine Matrix.ext fun i j ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simp only [satakeDiagMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
      · simp only [satakeDiagMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.map_apply, Matrix.diagonal_apply, ite_eq_right hij, map_zero, smul_zero, sub_zero]
    rw [hdiag, Matrix.det_diagonal, frobCharPoly]
  · have hdiag :
        (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
            (Polynomial.X : Polynomial R) • (satakeDiagMat n α).map Polynomial.C =
          Matrix.diagonal (fun i : Fin n ↦ 1 - Polynomial.C (α i : R) * Polynomial.X) := by
      refine Matrix.ext fun i j ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simp only [satakeDiagMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        ring
      · simp only [satakeDiagMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.map_apply, Matrix.diagonal_apply, ite_eq_right hij, map_zero, smul_zero, sub_zero]
    rw [hdiag, Matrix.det_diagonal, localEulerPoly]

/-- Exact factorization of `frobCharPoly` and `localEulerPoly` through `satakeMultiset n α`. -/
theorem frobCharPoly_and_localEulerPoly_of_satakeMultiset {R : Type*} [CommRing R] (n : ℕ)
    (α : Fin n → Rˣ) :
    frobCharPoly n α =
        (Multiset.map (fun u : Rˣ ↦ Polynomial.X - Polynomial.C (u : R))
          (satakeMultiset n α)).prod ∧
      localEulerPoly n α =
        (Multiset.map (fun u : Rˣ ↦ 1 - Polynomial.C (u : R) * Polynomial.X)
          (satakeMultiset n α)).prod := by
  constructor
  · rw [frobCharPoly, Finset.prod, satakeMultiset, Multiset.map_map]
    rfl
  · rw [localEulerPoly, Finset.prod, satakeMultiset, Multiset.map_map]
    rfl

/-- Reciprocal identity relating `localEulerPoly n α` and `frobCharPoly n (fun i ↦ (α i)⁻¹)`
over any commutative ring `R`. -/
theorem localEulerPoly_eq_C_mul_frobCharPoly_inv {R : Type*} [CommRing R] (n : ℕ)
    (α : Fin n → Rˣ) :
    localEulerPoly n α =
      Polynomial.C (∏ i : Fin n, -(α i : R)) * frobCharPoly n (fun i ↦ (α i)⁻¹) := by
  rw [localEulerPoly, frobCharPoly, map_prod Polynomial.C, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  have hC : Polynomial.C (α i : R) * Polynomial.C (((α i)⁻¹ : Rˣ) : R) = 1 := by
    rw [← Polynomial.C_mul, Units.mul_inv (α i), Polynomial.C_1]
  calc
    1 - Polynomial.C (α i : R) * Polynomial.X
        = Polynomial.C (α i : R) * Polynomial.C (((α i)⁻¹ : Rˣ) : R) -
            Polynomial.C (α i : R) * Polynomial.X := by rw [hC]
    _ = Polynomial.C (-(α i : R)) *
          (Polynomial.X - Polynomial.C (((α i)⁻¹ : Rˣ) : R)) := by
          rw [map_neg]
          ring

/-- Over an integral domain `K`, the root multisets of `frobCharPoly n α` and `localEulerPoly n α`
recover the Satake parameters and inverse Satake parameters respectively. -/
theorem roots_frobCharPoly_and_localEulerPoly {K : Type*} [CommRing K] [IsDomain K] (n : ℕ)
    (α : Fin n → Kˣ) :
    (frobCharPoly n α).roots = Multiset.map (fun u : Kˣ ↦ (u : K)) (satakeMultiset n α) ∧
      (localEulerPoly n α).roots =
        Multiset.map (fun u : Kˣ ↦ ((u⁻¹ : Kˣ) : K)) (satakeMultiset n α) := by
  have hfrob :
      ∀ β : Fin n → Kˣ,
        (frobCharPoly n β).roots = Multiset.map (fun u : Kˣ ↦ (u : K)) (satakeMultiset n β) := by
    intro β
    have hfac :
        frobCharPoly n β =
          ((Multiset.map (fun u : Kˣ ↦ (u : K)) (satakeMultiset n β)).map
            (fun a : K ↦ Polynomial.X - Polynomial.C a)).prod := by
      rw [(frobCharPoly_and_localEulerPoly_of_satakeMultiset n β).1, Multiset.map_map]
      rfl
    rw [hfac, Polynomial.roots_multiset_prod_X_sub_C]
  refine ⟨hfrob α, ?_⟩
  rw [localEulerPoly_eq_C_mul_frobCharPoly_inv]
  have hlead_unit : (∏ i : Fin n, -(α i : K)) = ((∏ i : Fin n, -α i : Kˣ) : K) := by
    refine Eq.trans ?_ (map_prod (Units.coeHom K) (fun i : Fin n ↦ -α i) Finset.univ).symm
    exact Finset.prod_congr rfl (fun i _ ↦ (Units.val_neg (α i)).symm)
  have hlead_ne : (∏ i : Fin n, -(α i : K)) ≠ 0 := by
    rw [hlead_unit]
    exact Units.ne_zero _
  rw [Polynomial.roots_C_mul _ hlead_ne, hfrob (fun i ↦ (α i)⁻¹), satakeMultiset, satakeMultiset,
    Multiset.map_map, Multiset.map_map]
  rfl

/-- Local Satake polynomial determination over an integral domain `K`: `localEulerPoly` equality
holds iff `satakeMultiset` equality holds. -/
theorem localEulerPoly_eq_iff_satakeMultiset_eq {K : Type*} [CommRing K] [IsDomain K] (n : ℕ)
    (α β : Fin n → Kˣ) :
    localEulerPoly n α = localEulerPoly n β ↔ satakeMultiset n α = satakeMultiset n β := by
  constructor
  · intro heq
    have hroots := congrArg Polynomial.roots heq
    rw [(roots_frobCharPoly_and_localEulerPoly n α).2,
      (roots_frobCharPoly_and_localEulerPoly n β).2] at hroots
    exact Multiset.map_injective (fun _ _ hu ↦ inv_injective (Units.ext hu)) hroots
  · intro hms
    rw [(frobCharPoly_and_localEulerPoly_of_satakeMultiset n α).2,
      (frobCharPoly_and_localEulerPoly_of_satakeMultiset n β).2, hms]

/-- Equivalence between equality of Frobenius characteristic polynomials and equality of inverse
local Euler polynomials over an integral domain `K`. -/
theorem frobCharPoly_eq_iff_localEulerPoly_eq {K : Type*} [CommRing K] [IsDomain K] (n : ℕ)
    (α β : Fin n → Kˣ) :
    frobCharPoly n α = frobCharPoly n β ↔ localEulerPoly n α = localEulerPoly n β := by
  rw [localEulerPoly_eq_iff_satakeMultiset_eq]
  constructor
  · intro hf
    have hroots := congrArg Polynomial.roots hf
    rw [(roots_frobCharPoly_and_localEulerPoly n α).1,
      (roots_frobCharPoly_and_localEulerPoly n β).1] at hroots
    exact Multiset.map_injective (fun _ _ h ↦ Units.ext h) hroots
  · intro hms
    rw [(frobCharPoly_and_localEulerPoly_of_satakeMultiset n α).1,
      (frobCharPoly_and_localEulerPoly_of_satakeMultiset n β).1, hms]

/-- The unordered Satake multiset of `conjSatake n α` is the elementwise inverse of
`satakeMultiset n α`. -/
theorem satakeMultiset_conjSatake {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → Rˣ) :
    satakeMultiset n (conjSatake n α) = Multiset.map Inv.inv (satakeMultiset n α) := by
  have hval : Multiset.map Fin.rev Finset.univ.val = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.univ_map_equiv_to_embedding Fin.revPerm)
  have hstep1 :
      satakeMultiset n (conjSatake n α) =
        Multiset.map (fun i : Fin n ↦ (α i)⁻¹) (Multiset.map Fin.rev Finset.univ.val) := by
    rw [satakeMultiset, Multiset.map_map]
    rfl
  have hstep2 :
      Multiset.map (fun i : Fin n ↦ (α i)⁻¹) (Finset.univ : Finset (Fin n)).val =
        Multiset.map Inv.inv (satakeMultiset n α) := by
    rw [satakeMultiset, Multiset.map_map]
    rfl
  rw [hstep1, hval, hstep2]

/-- Conjugate-dual split determination: over an integral domain `K`, matching local Euler factors
at a split place `w` forces matching Satake multisets and polynomials at `w̄`. -/
theorem conjSatake_determined_of_localEulerPoly_eq {K : Type*} [CommRing K] [IsDomain K] (n : ℕ)
    (α β : Fin n → Kˣ) (heq : localEulerPoly n α = localEulerPoly n β) :
    satakeMultiset n (conjSatake n α) = satakeMultiset n (conjSatake n β) ∧
      localEulerPoly n (conjSatake n α) = localEulerPoly n (conjSatake n β) ∧
      frobCharPoly n (conjSatake n α) = frobCharPoly n (conjSatake n β) := by
  have hms : satakeMultiset n α = satakeMultiset n β :=
    (localEulerPoly_eq_iff_satakeMultiset_eq n α β).mp heq
  have hconj : satakeMultiset n (conjSatake n α) = satakeMultiset n (conjSatake n β) := by
    rw [satakeMultiset_conjSatake, satakeMultiset_conjSatake, hms]
  have heul : localEulerPoly n (conjSatake n α) = localEulerPoly n (conjSatake n β) :=
    (localEulerPoly_eq_iff_satakeMultiset_eq n (conjSatake n α) (conjSatake n β)).mpr hconj
  have hfrob : frobCharPoly n (conjSatake n α) = frobCharPoly n (conjSatake n β) :=
    (frobCharPoly_eq_iff_localEulerPoly_eq n (conjSatake n α) (conjSatake n β)).mpr heul
  exact ⟨hconj, heul, hfrob⟩

/-- Positive rank-`n` isobaric partition `parts = [n_1, …, n_r]` on `GL_n(𝔸_E)`. -/
@[expose]
def IsIsobaricPart (n : ℕ) (parts : List ℕ) : Prop :=
  1 ≤ n ∧ (∀ d ∈ parts, 1 ≤ d) ∧ parts.sum = n

/-- Singleton partition `[n]` is a valid rank-`n` isobaric partition iff `1 ≤ n`. -/
theorem isIsobaricPart_singleton_iff (n : ℕ) : IsIsobaricPart n [n] ↔ 1 ≤ n := by
  rw [IsIsobaricPart]
  simp only [List.mem_singleton, forall_eq, List.sum_cons, List.sum_nil, add_zero, and_true]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- Every summand rank `d ∈ parts` satisfies `d ≤ n`, and `parts.length ≤ n`. -/
theorem mem_and_length_le_of_isIsobaricPart (n : ℕ) (parts : List ℕ)
    (hiso : IsIsobaricPart n parts) : (∀ d ∈ parts, d ≤ n) ∧ parts.length ≤ n := by
  rcases hiso with ⟨_, hpos, hsum⟩
  rw [← hsum]
  exact ⟨fun _ hd ↦ List.le_sum_of_mem hd, List.length_le_sum_of_one_le parts hpos⟩

/-- Harris--Labesse / Shin single-place cuspidality criterion: if `IsIsobaricPart n parts` and
every block has rank `n ≤ d`, then `parts = [n]`. -/
theorem eq_singleton_of_isIsobaricPart_of_le (n : ℕ) (parts : List ℕ)
    (hiso : IsIsobaricPart n parts) (hind : ∀ d ∈ parts, n ≤ d) : parts = [n] := by
  rcases hiso with ⟨hn, hpos, hsum⟩
  cases parts with
  | nil =>
      simp only [List.sum_nil] at hsum
      omega
  | cons d tail =>
      have hge : n ≤ d := hind d List.mem_cons_self
      simp only [List.sum_cons] at hsum
      have hd_eq : d = n := by omega
      have htail_zero : tail.sum = 0 := by omega
      cases tail with
      | nil => rw [hd_eq]
      | cons d₂ tail₂ =>
          have hd₂_pos : 1 ≤ d₂ := hpos d₂ (List.mem_cons_of_mem d List.mem_cons_self)
          simp only [List.sum_cons] at htail_zero
          omega

/-- Under `IsIsobaricPart n parts`, `parts.length = 1` iff `parts = [n]`. -/
theorem length_eq_one_iff_eq_singleton (n : ℕ) (parts : List ℕ) (hiso : IsIsobaricPart n parts) :
    parts.length = 1 ↔ parts = [n] := by
  rcases hiso with ⟨_, _, hsum⟩
  constructor
  · intro hlen
    cases parts with
    | nil => simp at hlen
    | cons d tail =>
        cases tail with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            rw [hsum]
        | cons d₂ tail₂ => simp at hlen
  · intro heq
    rw [heq]
    rfl

/-- Global unramified split-place base-change packet of rank `n` across `m` tracked split places. -/
@[ext]
structure SplitSatakePacket (n m : ℕ) (R : Type*) [CommRing R] where
  /-- Unramified Satake tuple `α_w : Fin n → Rˣ` at each split place `w : Fin m`. -/
  splitSatake : Fin m → Fin n → Rˣ
  /-- Algebraic cohomological highest weight `(a_0 ≥ ⋯ ≥ a_{n - 1})` in `ℤ^n`. -/
  cohomWeight : Fin n → ℤ
  /-- Ranks `[n_1, …, n_r]` of the cuspidal conjugate self-dual isobaric summands. -/
  isobaricRanks : List ℕ

/-- Induced conjugate-split Satake family `(w, i) ↦ (splitSatake w (Fin.rev i))⁻¹`. -/
@[expose]
def conjSplitSatake {n m : ℕ} {R : Type*} [CommRing R] (pkt : SplitSatakePacket n m R) :
    Fin m → Fin n → Rˣ := fun w ↦ conjSatake n (pkt.splitSatake w)

/-- Coordinate evaluation of `conjSplitSatake`. -/
@[scoped simp]
theorem conjSplitSatake_apply {n m : ℕ} {R : Type*} [CommRing R]
    (pkt : SplitSatakePacket n m R) (w : Fin m) (i : Fin n) :
    conjSplitSatake pkt w i = (pkt.splitSatake w (Fin.rev i))⁻¹ := rfl

/-- Regularity predicate for a global split-place base-change packet. -/
@[expose]
def IsPacketRegular {n m : ℕ} {R : Type*} [CommRing R] (pkt : SplitSatakePacket n m R) : Prop :=
  2 ≤ n ∧ 2 ≤ m ∧ Antitone pkt.cohomWeight ∧ IsIsobaricPart n pkt.isobaricRanks

/-- Global cuspidality predicate (`isobaricRanks = [n]`) for a regular split-place packet. -/
@[expose]
def IsCuspidalPacket {n m : ℕ} {R : Type*} [CommRing R] (pkt : SplitSatakePacket n m R) : Prop :=
  IsPacketRegular pkt ∧ pkt.isobaricRanks = [n]

/-- Weak base-change equivalence: matching cohomological weights and split Euler polynomials. -/
@[expose]
def SameWeakTransfer {n m : ℕ} {R : Type*} [CommRing R]
    (pkt₁ pkt₂ : SplitSatakePacket n m R) : Prop :=
  pkt₁.cohomWeight = pkt₂.cohomWeight ∧
    ∀ w : Fin m, localEulerPoly n (pkt₁.splitSatake w) = localEulerPoly n (pkt₂.splitSatake w)

/-- Symmetry and transitivity of `SameWeakTransfer` on `SplitSatakePacket n m R`. -/
theorem sameWeakTransfer_symm_and_trans {n m : ℕ} {R : Type*} [CommRing R]
    (pkt₁ pkt₂ pkt₃ : SplitSatakePacket n m R) :
    (SameWeakTransfer pkt₁ pkt₂ → SameWeakTransfer pkt₂ pkt₁) ∧
      (SameWeakTransfer pkt₁ pkt₂ → SameWeakTransfer pkt₂ pkt₃ → SameWeakTransfer pkt₁ pkt₃) :=
  ⟨fun ⟨hwt, heul⟩ ↦ ⟨hwt.symm, fun w ↦ (heul w).symm⟩,
    fun ⟨hwt₁, heul₁⟩ ⟨hwt₂, heul₂⟩ ↦ ⟨hwt₁.trans hwt₂, fun w ↦ (heul₁ w).trans (heul₂ w)⟩⟩

/-- Inner-form Jacquet--Langlands--Kottwitz transfer equivalence between two inner forms of
common rank `n`. -/
@[expose]
def SameInnerDescent {n m g r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    (sig₁ : ArchSignature g r₁) (sig₂ : ArchSignature g r₂)
    (pkt₁ pkt₂ : SplitSatakePacket n m R) : Prop :=
  sig₁.rank = n ∧ sig₂.rank = n ∧
    (IsLandherrBalanced sig₁ ∧ IsLandherrBalanced sig₂) ∧
    (SameWeakTransfer pkt₁ pkt₂ ∧ pkt₁.isobaricRanks = pkt₂.isobaricRanks)

/-- Weak-to-strong determination theorem (Harris--Labesse Thm. 3.1.3 & Shin Thm. 5.5) over any
integral domain `K`. -/
theorem weak_to_strong_split_rigidity {n m : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (pkt₁ pkt₂ : SplitSatakePacket n m K) (hweak : SameWeakTransfer pkt₁ pkt₂) :
    hodgeShiftN n pkt₁.cohomWeight = hodgeShiftN n pkt₂.cohomWeight ∧
      (∀ w : Fin m, satakeMultiset n (pkt₁.splitSatake w) = satakeMultiset n (pkt₂.splitSatake w)) ∧
      (∀ w : Fin m,
        localEulerPoly n (conjSplitSatake pkt₁ w) = localEulerPoly n (conjSplitSatake pkt₂ w)) ∧
      (∀ w : Fin m,
        frobCharPoly n (conjSplitSatake pkt₁ w) = frobCharPoly n (conjSplitSatake pkt₂ w)) := by
  rcases hweak with ⟨hwt, heul⟩
  refine ⟨by rw [hwt], ?_, ?_, ?_⟩
  · exact fun w ↦
      (localEulerPoly_eq_iff_satakeMultiset_eq n (pkt₁.splitSatake w) (pkt₂.splitSatake w)).mp
        (heul w)
  · exact fun w ↦ (conjSatake_determined_of_localEulerPoly_eq n
      (pkt₁.splitSatake w) (pkt₂.splitSatake w) (heul w)).2.1
  · exact fun w ↦ (conjSatake_determined_of_localEulerPoly_eq n
      (pkt₁.splitSatake w) (pkt₂.splitSatake w) (heul w)).2.2

/-- Single-split-place cuspidality for `SplitSatakePacket`. -/
theorem isCuspidalPacket_of_single_block {n m : ℕ} {R : Type*} [CommRing R]
    (pkt : SplitSatakePacket n m R) (hreg : IsPacketRegular pkt)
    (hind : ∀ d ∈ pkt.isobaricRanks, n ≤ d) :
    IsCuspidalPacket pkt ∧
      StrictAnti (hodgeShiftN n pkt.cohomWeight) ∧
      Function.Injective (hodgeShiftN n pkt.cohomWeight) := by
  have hcusp_eq : pkt.isobaricRanks = [n] :=
    eq_singleton_of_isIsobaricPart_of_le n pkt.isobaricRanks hreg.2.2.2 hind
  exact ⟨⟨hreg, hcusp_eq⟩,
    (antitone_iff_strictAnti_hodgeShiftN n pkt.cohomWeight).mp hreg.2.2.1,
    injective_hodgeShiftN_of_antitone n pkt.cohomWeight hreg.2.2.1⟩

/-- Jacquet--Langlands--Kottwitz inner-form descent stability between a totally definite unitary
group `sig₁` (packet size `1`) and a Shimura unitary inner form `sig₂` (packet size `n`). -/
theorem inner_descent_definite_to_shimura {n m g r₁ r₂ : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (sig₁ : ArchSignature g r₁) (sig₂ : ArchSignature g r₂) (v₀ : Fin g)
    (pkt₁ pkt₂ : SplitSatakePacket n m K)
    (hdef : IsTotallyDefinite sig₁) (hshim : IsShimuraSig sig₂ v₀)
    (hcusp : IsCuspidalPacket pkt₁)
    (hdesc : SameInnerDescent sig₁ sig₂ pkt₁ pkt₂) :
    globalPacketCard sig₁ = 1 ∧
      globalPacketCard sig₂ = n ∧
      IsCuspidalPacket pkt₂ ∧
      (∀ w : Fin m, frobCharPoly n (pkt₁.splitSatake w) = frobCharPoly n (pkt₂.splitSatake w)) := by
  rcases hdesc with ⟨_, hrk₂, _, ⟨hweak, hiso_eq⟩⟩
  rcases hcusp with ⟨⟨hn2, hm2, hdom₁, hiso₁⟩, hsing₁⟩
  have hreg₂ : IsPacketRegular pkt₂ := by
    refine ⟨hn2, hm2, ?_, ?_⟩
    · rw [← hweak.1]
      exact hdom₁
    · rw [← hiso_eq]
      exact hiso₁
  refine ⟨globalPacketCard_of_totallyDefinite sig₁ hdef, ?_, ⟨hreg₂, hiso_eq.symm.trans hsing₁⟩, ?_⟩
  · rw [← hrk₂]
    exact globalPacketCard_of_isShimuraSig sig₂ v₀ hshim
  · exact fun w ↦ (frobCharPoly_eq_iff_localEulerPoly_eq n
      (pkt₁.splitSatake w) (pkt₂.splitSatake w)).mpr (hweak.2 w)

/-! ### Pillar 4: Closed Multi-Place Ground Realizations (`n = 3, 4` over `ℚ` and `ZMod 17`) -/

/-- Ground rank-`3` Shimura signature `(2, 1) × (3, 0)` over `g = 2` with classes `![1, 0, 0]`. -/
@[expose]
def shimuraSigThree : ArchSignature 2 3 where
  rank := 3
  negInertia := ![1, 0]
  finiteHasse := ![1, 0, 0]

/-- Inhabited instance for `ArchSignature 2 3` witnessed by `shimuraSigThree`. -/
scoped instance instInhabitedSig : Inhabited (ArchSignature 2 3) where
  default := shimuraSigThree

/-- Ground rank-`4` Shimura signature `(3, 1) × (4, 0)^2` over `g = 3` with classes `![1, 0]`. -/
@[expose]
def shimuraSigFour : ArchSignature 3 2 where
  rank := 4
  negInertia := ![1, 0, 0]
  finiteHasse := ![1, 0]

/-- Ground rank-`3` mixed-definite compact signature `(0, 3) × (3, 0)` with classes `![1, 0, 0]`. -/
@[expose]
def compactSigThree : ArchSignature 2 3 where
  rank := 3
  negInertia := ![3, 0]
  finiteHasse := ![1, 0, 0]

/-- Ground rank-`4` paired-Shimura signature `(3, 1)^2 × (4, 0)` with classes `![1, 0, 1, 0]`. -/
@[expose]
def pairedShimuraFour : ArchSignature 3 4 where
  rank := 4
  negInertia := ![1, 1, 0]
  finiteHasse := ![1, 0, 1, 0]

/-- Ground rank-`3` Shimura signature over `g = 2` with cancelling classes `![1, 0, 1]`. -/
@[expose]
def shimuraTwoRam : ArchSignature 2 3 :=
  { rank := 3, negInertia := ![1, 0], finiteHasse := ![1, 0, 1] }

private theorem isShimuraSig_vec2 {r : ℕ} (sig : ArchSignature 2 r) (hrk : 1 ≤ sig.rank)
    (hneg : sig.negInertia = ![1, 0]) : IsShimuraSig sig 0 := by
  refine ⟨⟨hrk, by omega, ?_⟩, ?_, ?_⟩
  · intro v
    rw [hneg]
    fin_cases v
    · exact hrk
    · exact Nat.zero_le _
  · rw [hneg]
    rfl
  · intro v hne
    rw [hneg]
    fin_cases v
    · exact False.elim (hne rfl)
    · rfl

/-- Complete ground verification for `shimuraSigThree`: Shimura at `v₀ = 0`, Landherr-balanced,
complex ball dimension `2`, and packet size `3`. -/
theorem ground_shimuraSigThree_verified :
    shimuraHalfDim shimuraSigThree = 2 ∧ globalPacketCard shimuraSigThree = 3 ∧
      IsShimuraSig shimuraSigThree 0 ∧ IsLandherrBalanced shimuraSigThree := by
  have hshim : IsShimuraSig shimuraSigThree 0 :=
    isShimuraSig_vec2 shimuraSigThree (by norm_num [shimuraSigThree]) rfl
  have hbal : IsLandherrBalanced shimuraSigThree := by
    rw [IsLandherrBalanced,
      archDiscParity_of_isShimuraSig shimuraSigThree 0 hshim ⟨3, by norm_num [shimuraSigThree]⟩]
    have hfin : finiteHasseSum shimuraSigThree = 1 := by
      simp [finiteHasseSum, shimuraSigThree, Fin.sum_univ_three]
    rw [hfin]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  refine ⟨?_, globalPacketCard_of_isShimuraSig shimuraSigThree 0 hshim, hshim, hbal⟩
  simpa [shimuraSigThree] using (shimuraHalfDim_of_isShimuraSig shimuraSigThree 0 hshim).2.1

/-- Complete ground verification for `shimuraSigFour`: Shimura at `v₀ = 0`, Landherr-balanced,
complex ball dimension `3`, and packet size `4`. -/
theorem ground_shimuraSigFour_verified :
    shimuraHalfDim shimuraSigFour = 3 ∧ globalPacketCard shimuraSigFour = 4 ∧
      IsShimuraSig shimuraSigFour 0 ∧ IsLandherrBalanced shimuraSigFour := by
  have hshim : IsShimuraSig shimuraSigFour 0 := by
    refine ⟨⟨by norm_num [shimuraSigFour], by norm_num, fun v ↦ ?_⟩, rfl, fun v hne ↦ ?_⟩
    · fin_cases v
      exacts [by norm_num [shimuraSigFour], by norm_num [shimuraSigFour],
        by norm_num [shimuraSigFour]]
    · fin_cases v
      exacts [False.elim (hne rfl), rfl, rfl]
  have hbal : IsLandherrBalanced shimuraSigFour := by
    rw [IsLandherrBalanced,
      archDiscParity_of_isShimuraSig shimuraSigFour 0 hshim ⟨9, by norm_num [shimuraSigFour]⟩]
    have hfin : finiteHasseSum shimuraSigFour = 1 := by
      simp [finiteHasseSum, shimuraSigFour, Fin.sum_univ_two]
    rw [hfin]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  refine ⟨?_, globalPacketCard_of_isShimuraSig shimuraSigFour 0 hshim, hshim, hbal⟩
  simpa [shimuraSigFour] using (shimuraHalfDim_of_isShimuraSig shimuraSigFour 0 hshim).2.1

/-- Complete ground verification for `compactSigThree` and `pairedShimuraFour`. -/
theorem ground_compact_and_paired_verified :
    shimuraHalfDim compactSigThree = 0 ∧ shimuraHalfDim pairedShimuraFour = 6 ∧
      IsTotallyDefinite compactSigThree ∧ IsLandherrBalanced pairedShimuraFour := by
  have hdef : IsTotallyDefinite compactSigThree := fun v ↦ by
    fin_cases v
    exacts [Or.inr rfl, Or.inl rfl]
  have hbnd : ∀ v : Fin 2, compactSigThree.negInertia v ≤ compactSigThree.rank := fun v ↦ by
    fin_cases v
    exacts [by norm_num [compactSigThree], by norm_num [compactSigThree]]
  have hbal_p : IsLandherrBalanced pairedShimuraFour := by
    have ha : archDiscParity pairedShimuraFour = 0 := by
      rw [archDiscParity, Fin.sum_univ_three]
      change ((7 : ℕ) : ZMod 2) + ((7 : ℕ) : ZMod 2) + ((6 : ℕ) : ZMod 2) = 0
      decide
    have hf : finiteHasseSum pairedShimuraFour = 0 := by
      rw [finiteHasseSum, Fin.sum_univ_four]
      change (1 : ZMod 2) + 0 + 1 + 0 = 0
      decide
    rw [IsLandherrBalanced, ha, hf, add_zero]
  have hdim_p : shimuraHalfDim pairedShimuraFour = 6 := by
    simp [shimuraHalfDim, posInertia, pairedShimuraFour, Fin.sum_univ_three]
  exact ⟨(shimuraHalfDim_eq_zero_iff compactSigThree hbnd).mpr hdef, hdim_p, hdef, hbal_p⟩

/-- Ground Gram determinants, admissibility of `pairedShimuraFour`, and odd-rank rescaling balance
of `scaleHasseAt shimuraTwoRam 1`. -/
theorem ground_sigGramMat_det :
    (sigGramMat 3 1).det = -1 ∧ (sigGramMat 4 2).det = 1 ∧
      IsAdmissibleSig pairedShimuraFour ∧ IsLandherrBalanced (scaleHasseAt shimuraTwoRam 1) := by
  have hadm : IsAdmissibleSig pairedShimuraFour := by
    refine ⟨by norm_num [pairedShimuraFour], by omega, fun v ↦ ?_⟩
    fin_cases v
    exacts [by norm_num [pairedShimuraFour], by norm_num [pairedShimuraFour],
      by norm_num [pairedShimuraFour]]
  have hbal : IsLandherrBalanced (scaleHasseAt shimuraTwoRam 1) := by
    have hshim : IsShimuraSig shimuraTwoRam 0 :=
      isShimuraSig_vec2 shimuraTwoRam (by norm_num [shimuraTwoRam]) rfl
    have hnot : ¬ IsLandherrBalanced shimuraTwoRam := by
      rw [IsLandherrBalanced,
        archDiscParity_of_isShimuraSig shimuraTwoRam 0 hshim ⟨3, by norm_num [shimuraTwoRam]⟩]
      have hfin : finiteHasseSum shimuraTwoRam = 0 := by
        rw [finiteHasseSum, Fin.sum_univ_three]
        change (1 : ZMod 2) + 0 + 1 = 0
        decide
      rw [hfin, add_zero]
      exact one_ne_zero
    exact (isLandherrBalanced_scaleHasseAt_odd_iff shimuraTwoRam 1 ⟨1, rfl⟩).mpr hnot
  exact ⟨(det_sigGramMat 3 1 (by omega)).trans (by norm_num),
    (det_sigGramMat 4 2 (by omega)).trans (by norm_num), hadm, hbal⟩

/-- Positive natural number `k ≥ 1` bundled as a multiplicative unit in `ℚˣ`. -/
@[expose]
def natPosUnit (k : ℕ) (hk : 1 ≤ k) : ℚˣ := Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr (by omega))

/-- Underlying rational coercion of `natPosUnit k hk`. -/
@[scoped simp] theorem val_natPosUnit (k : ℕ) (hk : 1 ≤ k) : (natPosUnit k hk : ℚ) = (k : ℚ) := rfl

/-- Ground rank-`3` cuspidal split-place Satake packet over `ℚ` across `m = 2` split places. -/
@[expose]
def ratPacketThree : SplitSatakePacket 3 2 ℚ :=
  { splitSatake := ![![natPosUnit 2 (by omega), natPosUnit 3 (by omega), natPosUnit 5 (by omega)],
      ![natPosUnit 7 (by omega), natPosUnit 11 (by omega), natPosUnit 13 (by omega)]]
    cohomWeight := ![3, 0, -3]
    isobaricRanks := [3] }

/-- Weyl-permuted ground rank-`3` split-place Satake packet over `ℚ`. -/
@[expose]
def permRatPacket : SplitSatakePacket 3 2 ℚ :=
  { splitSatake := ![![natPosUnit 5 (by omega), natPosUnit 2 (by omega), natPosUnit 3 (by omega)],
      ![natPosUnit 11 (by omega), natPosUnit 13 (by omega), natPosUnit 7 (by omega)]]
    cohomWeight := ![3, 0, -3]
    isobaricRanks := [3] }

/-- Ground rank-`4` cuspidal split-place Satake packet over `ℚ` across `m = 3` split places. -/
@[expose]
def ratPacketFour : SplitSatakePacket 4 3 ℚ :=
  { splitSatake := ![![natPosUnit 2 (by omega), natPosUnit 3 (by omega),
        natPosUnit 5 (by omega), natPosUnit 7 (by omega)],
      ![natPosUnit 11 (by omega), natPosUnit 13 (by omega),
        natPosUnit 17 (by omega), natPosUnit 19 (by omega)],
      ![natPosUnit 23 (by omega), natPosUnit 29 (by omega),
        natPosUnit 31 (by omega), natPosUnit 37 (by omega)]]
    cohomWeight := ![5, 2, 0, -3]
    isobaricRanks := [4] }

/-- Ground rank-`3` modular cuspidal Satake packet over `ZMod 17` across `m = 2` split places. -/
@[expose]
def modPacketThree : SplitSatakePacket 3 2 (ZMod 17) :=
  { splitSatake :=
      ![![Units.mkOfMulEqOne (2 : ZMod 17) 9 rfl, Units.mkOfMulEqOne (3 : ZMod 17) 6 rfl,
          Units.mkOfMulEqOne (5 : ZMod 17) 7 rfl],
        ![Units.mkOfMulEqOne (4 : ZMod 17) 13 rfl, Units.mkOfMulEqOne (8 : ZMod 17) 15 rfl,
          Units.mkOfMulEqOne (10 : ZMod 17) 12 rfl]]
    cohomWeight := ![4, 1, -2]
    isobaricRanks := [3] }

/-- Ground verification of `ratPacketThree`, `permRatPacket`, and inner-form descent between
`compactSigThree` and `shimuraSigThree`. -/
theorem ground_ratPacketThree_inner_descent :
    hodgeShiftN 3 ratPacketThree.cohomWeight = ![5, 1, -3] ∧
      (satakeDiagMat 3 (ratPacketThree.splitSatake 0)).det = (30 : ℚ) ∧
      IsCuspidalPacket ratPacketThree ∧
      SameInnerDescent compactSigThree shimuraSigThree permRatPacket ratPacketThree := by
  have hdom : Antitone ratPacketThree.cohomWeight := by
    rw [Fin.antitone_iff_succ_le]
    intro k
    fin_cases k <;> norm_num [ratPacketThree]
  have hiso : IsIsobaricPart 3 ratPacketThree.isobaricRanks :=
    (isIsobaricPart_singleton_iff 3).mpr (by omega)
  have hht : hodgeShiftN 3 ratPacketThree.cohomWeight = ![5, 1, -3] := by
    ext i
    fin_cases i <;> norm_num [hodgeShiftN, ratPacketThree]
  have hweak : SameWeakTransfer permRatPacket ratPacketThree := by
    refine ⟨rfl, fun w ↦ ?_⟩
    fin_cases w
    · rw [localEulerPoly, localEulerPoly, Fin.prod_univ_three, Fin.prod_univ_three]
      dsimp [permRatPacket, ratPacketThree, natPosUnit]
      ring
    · rw [localEulerPoly, localEulerPoly, Fin.prod_univ_three, Fin.prod_univ_three]
      dsimp [permRatPacket, ratPacketThree, natPosUnit]
      ring
  have hbal_c : IsLandherrBalanced compactSigThree := by
    rw [IsLandherrBalanced, archDiscParity, finiteHasseSum, Fin.sum_univ_two, Fin.sum_univ_three]
    change ((6 : ℕ) : ZMod 2) + ((3 : ℕ) : ZMod 2) + ((1 : ZMod 2) + 0 + 0) = 0
    decide
  have hdet : (satakeDiagMat 3 (ratPacketThree.splitSatake 0)).det = (30 : ℚ) := by
    rw [(det_satakeDiagMat 3 (ratPacketThree.splitSatake 0)).1, Fin.prod_univ_three]
    norm_num [ratPacketThree, val_natPosUnit]
  exact ⟨hht, hdet, ⟨⟨by omega, by omega, hdom, hiso⟩, rfl⟩,
    ⟨rfl, rfl, ⟨hbal_c, ground_shimuraSigThree_verified.2.2.2⟩, ⟨hweak, rfl⟩⟩⟩

/-- Ground verification of `ratPacketFour`, dominant weight, and `cohomFromHodge`/`hodgeShiftN`. -/
theorem ground_ratPacketFour_verified :
    hodgeShiftN 4 ratPacketFour.cohomWeight = ![8, 4, 1, -3] ∧
      cohomFromHodge 4 ![8, 4, 1, -3] = ratPacketFour.cohomWeight ∧
      Antitone ratPacketFour.cohomWeight ∧ IsCuspidalPacket ratPacketFour := by
  have hdom : Antitone ratPacketFour.cohomWeight := by
    rw [Fin.antitone_iff_succ_le]
    intro k
    fin_cases k <;> norm_num [ratPacketFour]
  have hht : hodgeShiftN 4 ratPacketFour.cohomWeight = ![8, 4, 1, -3] := by
    ext i
    fin_cases i <;> norm_num [hodgeShiftN, ratPacketFour]
  have hiso := (isIsobaricPart_singleton_iff 4).mpr (by omega)
  exact ⟨hht, by rw [← hht, cohomFromHodge_hodgeShiftN], hdom,
    ⟨⟨by omega, by omega, hdom, hiso⟩, rfl⟩⟩

/-- Ground verification of `modPacketThree` over `ZMod 17`. -/
theorem ground_modPacketThree_verified :
    (fun i : Fin 3 ↦ (conjSplitSatake modPacketThree 0 i : ZMod 17)) = ![7, 6, 9] ∧
      (fun i : Fin 3 ↦ (conjSplitSatake modPacketThree 1 i : ZMod 17)) = ![12, 15, 13] ∧
      IsPacketRegular modPacketThree ∧ IsCuspidalPacket modPacketThree := by
  have hdom : Antitone modPacketThree.cohomWeight := by
    rw [Fin.antitone_iff_succ_le]
    intro k
    fin_cases k <;> norm_num [modPacketThree]
  have hiso : IsIsobaricPart 3 modPacketThree.isobaricRanks :=
    (isIsobaricPart_singleton_iff 3).mpr (by omega)
  have hreg : IsPacketRegular modPacketThree := ⟨by omega, by omega, hdom, hiso⟩
  refine ⟨?_, ?_, hreg, ⟨hreg, rfl⟩⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

/-! ### Sharpness Counterexamples -/

/-- Sharpness counterexample 1 (Landherr reciprocity obstruction and odd-rank repair):
`shimuraTwoRam` fails `IsLandherrBalanced`, while `scaleHasseAt shimuraTwoRam 1`
restores Landherr reciprocity. -/
theorem sharpness_unramified_shimura_obstruction :
    IsShimuraSig shimuraTwoRam 0 ∧ finiteHasseSum shimuraTwoRam = 0 ∧
      ¬ IsLandherrBalanced shimuraTwoRam ∧
      IsLandherrBalanced (scaleHasseAt shimuraTwoRam 1) := by
  have hshim : IsShimuraSig shimuraTwoRam 0 :=
    isShimuraSig_vec2 shimuraTwoRam (by norm_num [shimuraTwoRam]) rfl
  have hnot : ¬ IsLandherrBalanced shimuraTwoRam :=
    (isLandherrBalanced_scaleHasseAt_odd_iff shimuraTwoRam 1 ⟨1, rfl⟩).mp
      ground_sigGramMat_det.2.2.2
  have hfin : finiteHasseSum shimuraTwoRam = 0 := by
    rw [finiteHasseSum, Fin.sum_univ_three]
    change (1 : ZMod 2) + 0 + 1 = 0
    decide
  exact ⟨hshim, hfin, hnot, ground_sigGramMat_det.2.2.2⟩

/-- Sharpness counterexample 2 (Even-rank Clozel scaling obstruction): an even-rank (`n = 4`)
Shimura signature with cancelling finite Hasse classes `![1, 0, 1]` cannot be balanced by
scalar rescaling at any nonsplit place `w₀`. -/
theorem sharpness_even_rank_scaling_obstruction :
    ∀ w₀ : Fin 3,
      ¬ IsLandherrBalanced
          (scaleHasseAt { rank := 4, negInertia := ![1, 0], finiteHasse := ![1, 0, 1] } w₀) := by
  intro w₀
  let sig4 : ArchSignature 2 3 := { rank := 4, negInertia := ![1, 0], finiteHasse := ![1, 0, 1] }
  rw [(scaleHasseAt_eq_self_of_even sig4 w₀ ⟨2, rfl⟩).2]
  rw [IsLandherrBalanced, archDiscParity, finiteHasseSum, Fin.sum_univ_two, Fin.sum_univ_three]
  dsimp only [sig4]
  change ((7 : ℕ) : ZMod 2) + ((6 : ℕ) : ZMod 2) + ((1 : ZMod 2) + 0 + 1) = 0 → False
  decide

/-- Sharpness counterexample 3 (Non-dominant weight Hodge--Tate collision): `![0, 1, 0]` fails
`Antitone` and collides at `0, 1` (`hodgeShiftN 3 ![0, 1, 0] = ![2, 2, 0]`). -/
theorem sharpness_nondominant_hodge_collision :
    ¬ Antitone (![0, 1, 0] : Fin 3 → ℤ) ∧ hodgeShiftN 3 ![0, 1, 0] 0 = 2 ∧
      hodgeShiftN 3 ![0, 1, 0] 1 = 2 ∧ ¬ StrictAnti (hodgeShiftN 3 ![0, 1, 0]) := by
  have h0 : hodgeShiftN 3 ![0, 1, 0] 0 = 2 := by norm_num [hodgeShiftN]
  have h1 : hodgeShiftN 3 ![0, 1, 0] 1 = 2 := by norm_num [hodgeShiftN]
  have hnot_reg : ¬ StrictAnti (hodgeShiftN 3 ![0, 1, 0]) := by
    intro hreg
    have hlt := hreg (by decide : (0 : Fin 3) < 1)
    rw [h0, h1] at hlt
    exact lt_irrefl 2 hlt
  exact ⟨fun hdom ↦ hnot_reg ((antitone_iff_strictAnti_hodgeShiftN 3 ![0, 1, 0]).mp hdom),
    h0, h1, hnot_reg⟩

/-- Sharpness counterexample 4 (Endoscopic `(n - 1) ⊞ 1` decomposable base change): for `n ≥ 2`,
`[n - 1, 1]` satisfies `IsIsobaricPart n [n - 1, 1]` yet `[n - 1, 1] ≠ [n]`. -/
theorem sharpness_endoscopic_two_block_partition (n : ℕ) (hn : 2 ≤ n) :
    IsIsobaricPart n [n - 1, 1] ∧ [n - 1, 1] ≠ [n] ∧
      ¬ (∀ d ∈ ([n - 1, 1] : List ℕ), n ≤ d) := by
  have hiso : IsIsobaricPart n [n - 1, 1] := by
    refine ⟨by omega, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · omega
      · omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      omega
  have hne : ([n - 1, 1] : List ℕ) ≠ [n] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
  exact ⟨hiso, hne, fun hind ↦ hne (eq_singleton_of_isIsobaricPart_of_le n [n - 1, 1] hiso hind)⟩

/-- Sharpness counterexample 5 (Quasi-split normalization at odd `g` and `rank % 4 ∈ {2, 3}`):
over `ℚ` (`g = 1`, `r = 0`), quasi-split `U(1, 1)` and `U(2, 1)` are unramified and
Landherr-balanced, while definite `U(2, 0)` violates Landherr reciprocity when unramified. -/
theorem sharpness_quasisplit_normalization_rational :
    IsShimuraSig (⟨2, ![1], Fin.elim0⟩ : ArchSignature 1 0) 0 ∧
      IsLandherrBalanced (⟨2, ![1], Fin.elim0⟩ : ArchSignature 1 0) ∧
      IsShimuraSig (⟨3, ![1], Fin.elim0⟩ : ArchSignature 1 0) 0 ∧
      IsLandherrBalanced (⟨3, ![1], Fin.elim0⟩ : ArchSignature 1 0) ∧
      IsTotallyDefinite (⟨2, ![0], Fin.elim0⟩ : ArchSignature 1 0) ∧
      ¬ IsLandherrBalanced (⟨2, ![0], Fin.elim0⟩ : ArchSignature 1 0) := by
  have hu11_shim : IsShimuraSig (⟨2, ![1], Fin.elim0⟩ : ArchSignature 1 0) 0 :=
    ⟨⟨by decide, by decide, fun v ↦ by fin_cases v; decide⟩, rfl,
      fun v hne ↦ by fin_cases v; exact absurd rfl hne⟩
  have hu21_shim : IsShimuraSig (⟨3, ![1], Fin.elim0⟩ : ArchSignature 1 0) 0 :=
    ⟨⟨by decide, by decide, fun v ↦ by fin_cases v; decide⟩, rfl,
      fun v hne ↦ by fin_cases v; exact absurd rfl hne⟩
  exact ⟨hu11_shim,
    (isLandherrBalanced_of_shimura_unramified_of_odd_shift _ 0 hu11_shim ⟨0, rfl⟩
      (fun w ↦ Fin.elim0 w)).2,
    hu21_shim,
    (isLandherrBalanced_of_shimura_unramified_of_odd_shift _ 0 hu21_shim ⟨1, rfl⟩
      (fun w ↦ Fin.elim0 w)).2,
    fun v ↦ by fin_cases v; exact Or.inl rfl,
    not_isLandherrBalanced_of_posDef_unramified_of_odd_shift _
      (fun v ↦ by fin_cases v; rfl) ⟨0, rfl⟩ (fun w ↦ Fin.elim0 w)⟩

end PaperLib.NumberTheory.Automorphic.InnerFormUnitary
