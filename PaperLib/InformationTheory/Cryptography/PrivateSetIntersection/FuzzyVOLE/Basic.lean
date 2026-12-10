/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.Basic
public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.VOLEPSI
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Field.ZMod

import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Fuzzy Private Set Intersection from VOLE: Construction and Correctness

This module formalizes the core definitions, metric/grid primitives, linear OKVS non-member
separation lemmas, additive secret sharing, unified execution distribution `fuzzyVOLEExecDist`,
and exact correctness theorems (both $L_\infty$ and general $L_p$ with no-wraparound guards) for
the VOLE-based fuzzy OPRF and fuzzy PSI construction of van Baarsen and Pu ([vanBaarsenP2025],
ePrint 2025/911 / ASIACRYPT 2025; building on [vanBaarsenP2024], [RindalS2021], and
[GarimellaPRTY2021]). Out-of-ball uniformity, false-positive bounds, sender privacy, receiver
privacy, and the concrete non-vacuity witness live in the companion module
`PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE.Security`.

Two structural security hazards are prevented directly in the protocol definition:
1. **1D projection collisions**: first-layer 1D OKVS keys are cell-tagged pairs
   `(gridCell (2 * δ + 1) x, x j)`. Under `2δ`-separation, `gridCell (2 * δ + 1)` is injective on
   the sender set `X`, so each cell holds at most one sender point and 1D keys never collide.
2. **VOLE direction**: the **sender** encodes first-layer stores `P_j` and sends masked stores
   `A_j = P_j - u_j`, while the **receiver** holds `(Δ_j, w_j)`, forms
   `K_j = w_j + Δ_j • A_j = v_j + Δ_j • P_j`, computes VOLE-OPRF keys
   `r_{k, j, t} = decode K_j (G k, t) - Δ_j * H (G k, t)` for `|t - Y k j| ≤ δ`, and encodes
   second-layer stores `Q_{k, j}` keyed by `r_{k, j, t}` with values `payload k j t + s_{k, j}`,
   where `∑ j, s_{k, j} = targets k`.

## Main definitions

* `PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE.distLinf`,
  `ballLinf`, `distLpPow`, `IsSeparated`, `gridCell`, `Key1D`, `senderKey1D`, `senderKeys`,
  `interval1D`, `cellCoverLinf`: metric balls, `2δ`-separation, and spatial grid covering.
* `comapOKVS`, `rightInvOrZero`, `SeparatesNonMember`, `SeparatesBatch`, `additiveSharesFun`,
  `additiveSharesDist`: OKVS pullback, right inverses, non-member separation, and additive sharing.
* `senderOPRFKey`, `receiverOPRFKey`, `receiverOPRFKeys`, `FuzzyVOLEExec`, `fuzzyVOLERound1Dist`,
  `receiverQueryPhase2Dist`, `fuzzyVOLEExecDist`, `fuzzyVOLELinf`, `fuzzyVOLELp`,
  `senderCoordDecode`, `fuzzyVOLEEval`, `fuzzyVOLELinfPSIOutput`, `fuzzyMatches`,
  `receiverRound1View`, `senderQueryView`: unified execution distribution, outputs, and views.

## Main results

* `gridCell_injective_of_separated`, `senderKeys_injective_of_separated`,
  `mem_cellCoverLinf_of_mem_ballLinf`, `card_cellCoverLinf_le`: zero 1D projection collisions and
  `≤ 2^d` spatial cell cover.
* `vandermondeOKVS_surjective_of_le`, `vandermondeOKVS_separatesNonMember`,
  `vandermondeOKVS_separatesBatch`, `encodeDist_decode_uniform`, `encodeDist_batchDecode_uniform`,
  `additiveSharesDist_map_restrict_uniform`: OKVS non-member uniformity and share secrecy.
* `fuzzyVOLEEval_correct_of_mem_support`, `fuzzyVOLELinf_correct`,
  `fuzzyMatches_subset_fuzzyVOLELinfPSIOutput`: exact $L_\infty$ correctness and zero false
  negatives on the unified execution distribution.
* `fuzzyVOLELp_correct`, `fuzzyVOLELp_zmod_val_eq_distLpPow`, `fuzzyVOLELp_threshold_iff_zmod`,
  `fuzzyVOLELp_cast_injective_of_lt_char`: exact general-$L_p$ distance-share recovery with
  no-wraparound guards.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*, ASIACRYPT 2025,
  LNCS, pp. 327–360, ePrint 2025/911][vanBaarsenP2025]
* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection with Large Hyperballs*, EUROCRYPT 2024,
  LNCS 14655, pp. 340–369][vanBaarsenP2024]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*,
  EUROCRYPT 2021, LNCS, pp. 901–930][RindalS2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*, CRYPTO 2021, LNCS, pp. 395–425][GarimellaPRTY2021]
-/

public section

open Matrix Cslib.Crypto.Protocols.VOLE Cslib.Probability
open PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore
open scoped ENNReal

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE

/-! ### 1. Metric geometry, 2δ-separation, and spatial grid -/

section MetricGeometry

variable {d : ℕ}

/-- The $L_\infty$ distance between two integer lattice points in `ℤ^d`. -/
@[expose] def distLinf (x y : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun j ↦ (x j - y j).natAbs

/-- The closed $L_\infty$ ball of radius `δ` around `y`. -/
@[expose] def ballLinf (δ : ℕ) (y : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {x | distLinf x y ≤ δ}

/-- The $p$-th power of the $L_p$ distance: `∑ j, |x j - y j|^p`. -/
@[expose] def distLpPow (p : ℕ) (x y : Fin d → ℤ) : ℕ :=
  ∑ j : Fin d, (x j - y j).natAbs ^ p

/-- A finite list of points is `2δ`-separated when distinct points are strictly more than `2 * δ`
apart in $L_\infty$. -/
@[expose] def IsSeparated (δ : ℕ) {nX : ℕ} (X : Fin nX → (Fin d → ℤ)) : Prop :=
  ∀ a b, a ≠ b → 2 * δ < distLinf (X a) (X b)

/-- Coordinatewise Euclidean floor division into grid cells of width `w`. -/
@[expose] def gridCell (w : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun j ↦ x j / (w : ℤ)

/-- 1D OKVS key type: a grid cell paired with a single coordinate value. -/
abbrev Key1D (d : ℕ) : Type :=
  (Fin d → ℤ) × ℤ

/-- The cell-tagged 1D OKVS key `(gridCell (2 * δ + 1) x, x j)` of a point `x` in coordinate `j`. -/
@[expose] def senderKey1D (δ : ℕ) (x : Fin d → ℤ) (j : Fin d) : Key1D d :=
  (gridCell (2 * δ + 1) x, x j)

/-- The list of cell-tagged 1D keys for all sender points in coordinate `j`. -/
@[expose] def senderKeys (δ : ℕ) {nX : ℕ} (X : Fin nX → (Fin d → ℤ)) (j : Fin d) :
    Fin nX → Key1D d :=
  fun a ↦ senderKey1D δ (X a) j

/-- Enumerating the `2 * δ + 1` integer points in `[c - δ, c + δ]`. -/
@[expose] def interval1D (δ : ℕ) (c : ℤ) : Fin (2 * δ + 1) → ℤ :=
  fun i ↦ c - (δ : ℤ) + (i : ℤ)

/-- The finite set of grid cells of width `2 * δ + 1` that can intersect `ballLinf δ y`. -/
@[expose] def cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦
    {(y j - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ), (y j + (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ)}

/-- Characterization of `distLinf x y ≤ δ` coordinatewise. -/
theorem distLinf_le_iff (x y : Fin d → ℤ) (δ : ℕ) :
    distLinf x y ≤ δ ↔ ∀ j : Fin d, (x j - y j).natAbs ≤ δ := by
  simp [distLinf]

/-- Characterization of membership in `ballLinf δ y`. -/
theorem mem_ballLinf_iff (δ : ℕ) (x y : Fin d → ℤ) :
    x ∈ ballLinf δ y ↔ ∀ j : Fin d, (x j - y j).natAbs ≤ δ :=
  distLinf_le_iff x y δ

/-- `distLinf` is symmetric. -/
theorem distLinf_symm (x y : Fin d → ℤ) : distLinf x y = distLinf y x := by
  simp only [distLinf]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- `distLinf x x = 0`. -/
@[simp]
theorem distLinf_self (x : Fin d → ℤ) : distLinf x x = 0 := by
  simp [distLinf]

/-- `distLpPow` is symmetric. -/
theorem distLpPow_symm (p : ℕ) (x y : Fin d → ℤ) : distLpPow p x y = distLpPow p y x := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- On `ballLinf δ y`, the $p$-th power $L_p$ distance is bounded by `d * δ ^ p`. -/
theorem distLpPow_le_of_mem_ballLinf {p δ : ℕ} {x y : Fin d → ℤ} (h : x ∈ ballLinf δ y) :
    distLpPow p x y ≤ d * δ ^ p := by
  rw [mem_ballLinf_iff] at h
  calc distLpPow p x y
      ≤ ∑ _j : Fin d, δ ^ p := Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (h j) p
    _ = d * δ ^ p := by simp

/-- Two points in the same grid cell of width `2 * δ + 1` have $L_\infty$ distance at most
`2 * δ`. -/
theorem distLinf_le_of_gridCell_eq {δ : ℕ} {x x' : Fin d → ℤ}
    (h : gridCell (2 * δ + 1) x = gridCell (2 * δ + 1) x') :
    distLinf x x' ≤ 2 * δ := by
  rw [distLinf_le_iff]
  intro j
  have hq : x j / ((2 * δ + 1 : ℕ) : ℤ) = x' j / ((2 * δ + 1 : ℕ) : ℤ) := congrFun h j
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := by positivity
  have hx := Int.emod_add_mul_ediv (x j) w
  have hx' := Int.emod_add_mul_ediv (x' j) w
  rw [hq] at hx
  have hdiff : x j - x' j = x j % w - x' j % w := by linarith
  have hr1 : 0 ≤ x j % w := Int.emod_nonneg _ hw.ne'
  have hr2 : x j % w < w := Int.emod_lt_of_pos _ hw
  have hr3 : 0 ≤ x' j % w := Int.emod_nonneg _ hw.ne'
  have hr4 : x' j % w < w := Int.emod_lt_of_pos _ hw
  omega

/-- **Zero bucket overflows**: on a `2δ`-separated set `X`, `gridCell (2 * δ + 1)` is injective
(every cell contains at most one point of `X`). -/
theorem gridCell_injective_of_separated {δ nX : ℕ} {X : Fin nX → (Fin d → ℤ)}
    (hsep : IsSeparated δ X) : Function.Injective (fun a ↦ gridCell (2 * δ + 1) (X a)) := by
  intro a b hab
  by_contra hne
  exact absurd (distLinf_le_of_gridCell_eq hab) (not_le.2 (hsep a b hne))

/-- **Zero 1D projection collisions**: on a `2δ`-separated set `X`, the cell-tagged 1D keys
`senderKeys δ X j` are injective in every coordinate `j`. -/
theorem senderKeys_injective_of_separated {δ nX : ℕ} {X : Fin nX → (Fin d → ℤ)}
    (hsep : IsSeparated δ X) (j : Fin d) : Function.Injective (senderKeys δ X j) :=
  fun _ _ hab ↦ gridCell_injective_of_separated hsep (congrArg Prod.fst hab)

/-- `interval1D δ c` enumerates `2 * δ + 1` distinct integers. -/
theorem interval1D_injective (δ : ℕ) (c : ℤ) : Function.Injective (interval1D δ c) := by
  intro i₁ i₂ h
  simp only [interval1D] at h
  exact Fin.ext (by omega)

/-- Exact characterization of the range of `interval1D δ c`: it is `{t | |t - c| ≤ δ}`. -/
theorem exists_interval1D_eq_iff (δ : ℕ) (c t : ℤ) :
    (∃ i : Fin (2 * δ + 1), interval1D δ c i = t) ↔ (t - c).natAbs ≤ δ := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [interval1D]
    have hi := i.isLt
    omega
  · intro h
    refine ⟨⟨(t - c + (δ : ℤ)).toNat, by omega⟩, ?_⟩
    simp only [interval1D]
    omega

/-- Every point `x ∈ ballLinf δ y` has its grid cell inside `cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_mem_ballLinf {δ : ℕ} {x y : Fin d → ℤ} (h : x ∈ ballLinf δ y) :
    gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y := by
  rw [mem_ballLinf_iff] at h
  simp only [cellCoverLinf, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    gridCell]
  intro j
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := by positivity
  have hj := h j
  have h1 : (y j - (δ : ℤ)) / w ≤ x j / w := Int.ediv_le_ediv hw (by omega)
  have h2 : x j / w ≤ (y j + (δ : ℤ)) / w := Int.ediv_le_ediv hw (by omega)
  have hgap : (y j + (δ : ℤ)) / w ≤ (y j - (δ : ℤ)) / w + 1 := by
    calc (y j + (δ : ℤ)) / w
        ≤ ((y j - (δ : ℤ)) + w) / w := Int.ediv_le_ediv hw (by omega)
      _ = (y j - (δ : ℤ)) / w + w / w := Int.add_ediv_of_dvd_right (dvd_refl w)
      _ = (y j - (δ : ℤ)) / w + 1 := by rw [Int.ediv_self hw.ne']
  omega

/-- Each $L_\infty$ ball of radius `δ` intersects at most `2 ^ d` grid cells of width
`2 * δ + 1`. -/
theorem card_cellCoverLinf_le (δ : ℕ) (y : Fin d → ℤ) :
    (cellCoverLinf δ y).card ≤ 2 ^ d := by
  simp only [cellCoverLinf, Fintype.card_piFinset]
  calc ∏ j : Fin d, ({(y j - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ),
          (y j + (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ)} : Finset ℤ).card
      ≤ ∏ _j : Fin d, 2 := Finset.prod_le_prod fun _ _ ↦ Finset.card_le_two
    _ = 2 ^ d := by simp

end MetricGeometry

/-! ### 2. Linear OKVS separation, uniformity, and additive secret sharing -/

section OKVSAndSharing

variable {K K' F : Type*} [Field F] {m n : ℕ}

/-- Pull back a linear OKVS along a key map `φ : K' → K`. -/
@[expose] def comapOKVS (O : LinearOKVS K F m) (φ : K' → K) : LinearOKVS K' F m where
  row k := O.row (φ k)

/-- Decoding a pulled-back OKVS decodes the underlying OKVS at the mapped key. -/
@[simp]
theorem comapOKVS_decode (O : LinearOKVS K F m) (φ : K' → K) (P : Fin m → F) (k : K') :
    (comapOKVS O φ).decode P k = O.decode P (φ k) := rfl

/-- The row matrix of a pulled-back OKVS equals the row matrix of the composed keys. -/
theorem comapOKVS_rowMatrix (O : LinearOKVS K F m) (φ : K' → K) (keys : Fin n → K') :
    (comapOKVS O φ).rowMatrix keys = O.rowMatrix (φ ∘ keys) := rfl

/-- A deterministic right inverse of `M` when `M` has full row rank, and `0` otherwise. -/
noncomputable def rightInvOrZero (M : Matrix (Fin n) (Fin m) F) : Matrix (Fin m) (Fin n) F :=
  letI := Classical.dec (∃ R : Matrix (Fin m) (Fin n) F, M * R = 1)
  if h : ∃ R : Matrix (Fin m) (Fin n) F, M * R = 1 then Classical.choose h else 0

/-- Whenever `M.mulVec` is surjective, `rightInvOrZero M` is a right inverse of `M`. -/
theorem mul_rightInvOrZero_of_surjective {M : Matrix (Fin n) (Fin m) F}
    (hM : Function.Surjective M.mulVec) : M * rightInvOrZero M = 1 := by
  have hex : ∃ R : Matrix (Fin m) (Fin n) F, M * R = 1 := (exists_rightInv_of_rowRank M).1 hM
  classical
  simp only [rightInvOrZero, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- An OKVS *separates non-member keys* at load `n` if for any `n` encoded keys `keys` and any
key `z` not in their range, some store vanishes on all `keys i` while decoding to a nonzero value
at `z`. -/
@[expose] def SeparatesNonMember (O : LinearOKVS K F m) (n : ℕ) : Prop :=
  ∀ (keys : Fin n → K) (z : K), (∀ i, keys i ≠ z) →
    ∃ u : Fin m → F, (∀ i, O.decode u (keys i) = 0) ∧ O.decode u z ≠ 0

/-- An OKVS *separates batches of size `r`* at load `n` if for any `n` encoded keys `keys` and
any finite family of at most `r` distinct non-member keys `miss`, arbitrary values on `miss` can be
realized by a store vanishing on `keys`. -/
@[expose] def SeparatesBatch (O : LinearOKVS K F m) (n r : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (keys : Fin n → K) (miss : ι → K),
    Fintype.card ι ≤ r → Function.Injective miss → (∀ i a, keys i ≠ miss a) →
    ∀ w : ι → F, ∃ u : Fin m → F,
      (∀ i, O.decode u (keys i) = 0) ∧ ∀ a, O.decode u (miss a) = w a

/-- Batch separation for `r ≥ 1` implies single-key non-member separation. -/
theorem SeparatesBatch.separatesNonMember {O : LinearOKVS K F m} {r : ℕ}
    (h : SeparatesBatch O n r) (hr : 1 ≤ r) : SeparatesNonMember O n := by
  intro keys z hz
  obtain ⟨u, hu0, hu1⟩ := h (ι := Fin 1) keys (fun _ ↦ z) (by simpa using hr)
    (fun a b _ ↦ Subsingleton.elim a b) (fun i _ ↦ hz i) (fun _ ↦ 1)
  exact ⟨u, hu0, by rw [hu1 0]; exact one_ne_zero⟩

/-- Decoding `vandermondeOKVS F m` on the coefficient vector of a polynomial of degree `< m`
equals polynomial evaluation. -/
private theorem vandermondeOKVS_decode_coeff {m : ℕ} (p : Polynomial F)
    (hp : p.natDegree < m) (x : F) :
    (vandermondeOKVS F m).decode (fun j : Fin m ↦ p.coeff j) x = p.eval x := by
  simp only [LinearOKVS.decode_def, vandermondeOKVS]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j * p.coeff j) m, Polynomial.eval_eq_sum_range' hp]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- A rectangular Vandermonde OKVS (`n ≤ m`) encodes at any `n` distinct keys. -/
theorem vandermondeOKVS_surjective_of_le {n m : ℕ} (hnm : n ≤ m) {keys : Fin n → F}
    (hkeys : Function.Injective keys) :
    Function.Surjective ((vandermondeOKVS F m).rowMatrix keys).mulVec := by
  refine surjective_mulVec_of_det_submatrix_ne_zero _ (Fin.castLE hnm) ?_
  have hsub : ((vandermondeOKVS F m).rowMatrix keys).submatrix id (Fin.castLE hnm) =
      Matrix.vandermonde keys := by
    ext i j
    simp [vandermondeOKVS, Matrix.vandermonde]
  rw [hsub]
  exact det_vandermonde_ne_zero_iff.2 hkeys

/-- Degree bound for a product of linear factors `∏ i ∈ s, (X - C (f i))`. -/
private theorem natDegree_prod_X_sub_C_le {α : Type*} (s : Finset α) (f : α → F) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree ≤ s.card := by
  have h1 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree ≤
      ∑ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree :=
    Polynomial.natDegree_prod_le s fun i ↦ Polynomial.X - Polynomial.C (f i)
  have h2 : ∑ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree ≤ ∑ _i ∈ s, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_X_sub_C (f i)).le
  exact h1.trans (h2.trans (by simp))

/-- `vandermondeOKVS F m` separates non-member keys whenever `n < m`, witnessed by the vanishing
polynomial `∏ i, (X - keys i)`. -/
theorem vandermondeOKVS_separatesNonMember {n m : ℕ} (hnm : n < m) :
    SeparatesNonMember (vandermondeOKVS F m) n := by
  intro keys z hz
  set p : Polynomial F := ∏ i : Fin n, (Polynomial.X - Polynomial.C (keys i))
  have hdeg : p.natDegree < m :=
    lt_of_le_of_lt ((natDegree_prod_X_sub_C_le (Finset.univ : Finset (Fin n)) keys).trans_eq
      (by simp)) hnm
  refine ⟨fun j ↦ p.coeff j, fun i ↦ ?_, ?_⟩
  · rw [vandermondeOKVS_decode_coeff p hdeg]
    simp [p, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
  · rw [vandermondeOKVS_decode_coeff p hdeg]
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 (hz i).symm

/-- `vandermondeOKVS F m` separates batches of size `r` whenever `n + r ≤ m`, via Lagrange
polynomials vanishing on `keys`. -/
theorem vandermondeOKVS_separatesBatch {n r m : ℕ} (hnm : n + r ≤ m) :
    SeparatesBatch (vandermondeOKVS F m) n r := by
  classical
  intro ι _ keys miss hcard hmiss hdisj w
  by_cases hι : IsEmpty ι
  · exact ⟨0, fun i ↦ by simp [LinearOKVS.decode], fun a ↦ (hι.false a).elim⟩
  have hne : Nonempty ι := not_isEmpty_iff.1 hι
  have hm0 : 0 < m := lt_of_lt_of_le (Nat.add_pos_right n (Fintype.card_pos_iff.2 hne))
    ((Nat.add_le_add_left hcard n).trans hnm)
  set base : Polynomial F := ∏ i : Fin n, (Polynomial.X - Polynomial.C (keys i))
  let q : ι → Polynomial F := fun a ↦
    base * ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (miss b))
  have hqa_ne : ∀ a : ι, (q a).eval (miss a) ≠ 0 := fun a ↦ by
    simp only [q, base, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 (hdisj i a).symm) ?_
    exact Finset.prod_ne_zero_iff.2 fun b hb ↦
      sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hb).1 (hmiss h.symm)
  have hq_deg : ∀ a : ι, (q a).natDegree < m := fun a ↦ by
    have h1 : base.natDegree ≤ n :=
      (natDegree_prod_X_sub_C_le (Finset.univ : Finset (Fin n)) keys).trans_eq (by simp)
    have h2 : (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (miss b))).natDegree ≤
        Fintype.card ι - 1 := by
      have hc : (Finset.univ.erase a).card = Fintype.card ι - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      exact hc ▸ natDegree_prod_X_sub_C_le (Finset.univ.erase a) miss
    have hle : (q a).natDegree ≤ base.natDegree +
        (∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (miss b))).natDegree :=
      Polynomial.natDegree_mul_le
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 hne
    omega
  set p : Polynomial F := ∑ a : ι, Polynomial.C (w a / (q a).eval (miss a)) * q a
  have hp_deg : p.natDegree < m := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun a _ ↦ ?_)
      (Nat.sub_lt hm0 Nat.one_pos)
    have hle : (Polynomial.C (w a / (q a).eval (miss a)) * q a).natDegree ≤ (q a).natDegree := by
      simpa using Polynomial.natDegree_mul_le (p := Polynomial.C (w a / (q a).eval (miss a)))
        (q := q a)
    exact Nat.le_sub_one_of_lt (lt_of_le_of_lt hle (hq_deg a))
  refine ⟨fun j ↦ p.coeff j, fun i ↦ ?_, fun a ↦ ?_⟩
  · rw [vandermondeOKVS_decode_coeff p hp_deg, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by
      simp [q, base, Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i)]
  · rw [vandermondeOKVS_decode_coeff p hp_deg, ← Polynomial.coe_evalRingHom, map_sum]
    rw [Finset.sum_eq_single a]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      exact div_mul_cancel₀ (w a) (hqa_ne a)
    · intro b _ hba
      have hmem : a ∈ Finset.univ.erase b := Finset.mem_erase.2 ⟨hba.symm, Finset.mem_univ a⟩
      simp only [Polynomial.coe_evalRingHom, q, Polynomial.eval_mul, Polynomial.eval_prod]
      have hz : ∏ x ∈ Finset.univ.erase b, Polynomial.eval (miss a)
          (Polynomial.X - Polynomial.C (miss x)) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [hz, mul_zero, mul_zero]
    · intro ha; exact (ha (Finset.mem_univ a)).elim

omit [Field F] in
/-- A PMF on a finite additive group invariant under all right translations is uniform. -/
private theorem eq_uniformOfFintype_of_map_add {G : Type*} [AddGroup G] [Fintype G]
    [Nonempty G] (D : PMF G) (hD : ∀ t : G, D.map (· + t) = D) :
    D = PMF.uniformOfFintype G := by
  have hconst : ∀ x : G, D x = D 0 := fun x ↦ by
    have h := congrArg (fun q : PMF G ↦ q x) (hD x)
    rw [← h, show (· + x) = (Equiv.addRight x : G → G) from rfl, PMF.map_equiv_apply]
    simp
  have hsum : ∑ x : G, D x = 1 := by rw [← D.tsum_coe, tsum_fintype]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  ext x
  rw [hconst, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

omit [Field F] in
/-- Every surjective additive group homomorphism between finite groups pushes the uniform
distribution to the uniform distribution. -/
theorem addMonoidHom_map_uniform {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) :
    (PMF.uniformOfFintype G).map f = PMF.uniformOfFintype H := by
  apply eq_uniformOfFintype_of_map_add
  intro t
  obtain ⟨g, rfl⟩ := hf t
  rw [PMF.map_comp]
  have hfun : ((· + f g) ∘ ⇑f) = (⇑f ∘ (· + g)) := funext fun x ↦ by simp
  rw [hfun, ← PMF.map_comp, show (· + g) = (Equiv.addRight g : G → G) from rfl,
    PMF.uniformOfFintype_map_equiv]

/-- **Single-key non-member uniformity**: under `SeparatesNonMember O n`, decoding an affine-fiber
OKVS store `encodeDist (O.rowMatrix keys) R v` at any key `z` outside `keys` yields an exact
uniform field element, for every `R` and every value vector `v`. -/
theorem encodeDist_decode_uniform [Fintype F] (O : LinearOKVS K F m)
    (hsep : SeparatesNonMember O n) (keys : Fin n → K) (R : Matrix (Fin m) (Fin n) F)
    (v : Fin n → F) {z : K} (hz : ∀ i, keys i ≠ z) :
    (encodeDist (O.rowMatrix keys) R v).map (fun Q ↦ O.decode Q z) =
      PMF.uniformOfFintype F := by
  let L : (Fin m → F) →+ F :=
    { toFun := fun u ↦ O.decode (u - R *ᵥ (O.rowMatrix keys *ᵥ u)) z
      map_zero' := by simp [LinearOKVS.decode]
      map_add' := fun u₁ u₂ ↦ by
        simp only [mulVec_add, LinearOKVS.decode_sub, LinearOKVS.decode_add]
        ring }
  have hL : Function.Surjective L := by
    obtain ⟨u₀, hu0, huz⟩ := hsep keys z hz
    intro y
    refine ⟨(y / O.decode u₀ z) • u₀, ?_⟩
    have hM0 : O.rowMatrix keys *ᵥ ((y / O.decode u₀ z) • u₀) = 0 := by
      funext i
      change O.decode ((y / O.decode u₀ z) • u₀) (keys i) = 0
      rw [LinearOKVS.decode_smul, hu0 i, mul_zero]
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hM0, mulVec_zero, sub_zero,
      LinearOKVS.decode_smul, div_mul_cancel₀ y huz]
  rw [encodeDist, PMF.map_comp]
  have hfun : ((fun Q ↦ O.decode Q z) ∘
        fun u ↦ R *ᵥ v + (u - R *ᵥ (O.rowMatrix keys *ᵥ u))) =
      ((O.decode (R *ᵥ v) z + ·) ∘ ⇑L) := funext fun u ↦ by simp [L]
  rw [hfun, ← PMF.map_comp, addMonoidHom_map_uniform L hL,
    show (O.decode (R *ᵥ v) z + ·) = (Equiv.addLeft (O.decode (R *ᵥ v) z) : F → F) from rfl,
    PMF.uniformOfFintype_map_equiv]

/-- **Batch non-member uniformity**: under `SeparatesBatch O n r`, decoding an affine-fiber OKVS
store at up to `r` distinct non-member keys `miss : ι → K` simultaneously yields the exact uniform
distribution on `ι → F`, for every `R` and every value vector `v`. -/
theorem encodeDist_batchDecode_uniform [Fintype F] {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (O : LinearOKVS K F m) (hsep : SeparatesBatch O n r) (keys : Fin n → K)
    (R : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (miss : ι → K) (hcard : Fintype.card ι ≤ r)
    (hmiss : Function.Injective miss) (hdisj : ∀ i a, keys i ≠ miss a) :
    (encodeDist (O.rowMatrix keys) R v).map (fun Q a ↦ O.decode Q (miss a)) =
      PMF.uniformOfFintype (ι → F) := by
  let L : (Fin m → F) →+ (ι → F) :=
    { toFun := fun u a ↦ O.decode (u - R *ᵥ (O.rowMatrix keys *ᵥ u)) (miss a)
      map_zero' := by funext a; simp [LinearOKVS.decode]
      map_add' := fun u₁ u₂ ↦ by
        funext a
        simp only [Pi.add_apply, mulVec_add, LinearOKVS.decode_sub, LinearOKVS.decode_add]
        ring }
  have hL : Function.Surjective L := by
    intro w
    obtain ⟨u, hu0, huw⟩ := hsep keys miss hcard hmiss hdisj w
    refine ⟨u, funext fun a ↦ ?_⟩
    have hM0 : O.rowMatrix keys *ᵥ u = 0 := funext fun i ↦ hu0 i
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hM0, mulVec_zero, sub_zero, huw a]
  rw [encodeDist, PMF.map_comp]
  have hfun : ((fun Q a ↦ O.decode Q (miss a)) ∘
        fun u ↦ R *ᵥ v + (u - R *ᵥ (O.rowMatrix keys *ᵥ u))) =
      ((fun w a ↦ O.decode (R *ᵥ v) (miss a) + w a) ∘ ⇑L) := funext fun u ↦ funext fun a ↦ by
    simp [L]
  rw [hfun, ← PMF.map_comp, addMonoidHom_map_uniform L hL]
  exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft (fun a ↦ O.decode (R *ᵥ v) (miss a)))

/-- Deterministic map turning a vector `r : Fin d → G` into additive shares summing to `target`. -/
@[expose] def additiveSharesFun {G : Type*} [AddCommGroup G] (d : ℕ) [NeZero d]
    (target : G) (r : Fin d → G) : Fin d → G :=
  Function.update r 0 (target - ∑ j ∈ Finset.univ.erase (0 : Fin d), r j)

/-- Uniform `d`-out-of-`d` additive secret sharing of `target : G`. -/
@[expose] noncomputable def additiveSharesDist {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) [NeZero d] (target : G) : PMF (Fin d → G) :=
  (PMF.uniformOfFintype (Fin d → G)).map (additiveSharesFun d target)

omit [Field F] in
/-- The shares produced by `additiveSharesFun` always sum to `target`. -/
theorem sum_additiveSharesFun {G : Type*} [AddCommGroup G] (d : ℕ) [NeZero d]
    (target : G) (r : Fin d → G) : ∑ j : Fin d, additiveSharesFun d target r j = target := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
  have herase : ∑ j ∈ Finset.univ.erase (0 : Fin d), additiveSharesFun d target r j =
      ∑ j ∈ Finset.univ.erase (0 : Fin d), r j :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [additiveSharesFun, Function.update_of_ne (Finset.mem_erase.1 hj).1]
  rw [herase, additiveSharesFun, Function.update_self, sub_add_cancel]

omit [Field F] in
/-- Every share vector in the support of `additiveSharesDist d target` sums to `target`. -/
theorem sum_eq_of_mem_support_additiveSharesDist {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) [NeZero d] {target : G} {s : Fin d → G}
    (hs : s ∈ (additiveSharesDist d target).support) : ∑ j : Fin d, s j = target := by
  simp only [additiveSharesDist, PMF.mem_support_map_iff] at hs
  obtain ⟨r, -, rfl⟩ := hs
  exact sum_additiveSharesFun d target r

omit [Field F] in
/-- Every vector summing to `target` lies in the support of `additiveSharesDist d target`. -/
theorem mem_support_additiveSharesDist_of_sum_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) [NeZero d] {target : G} {s : Fin d → G} (hs : ∑ j : Fin d, s j = target) :
    s ∈ (additiveSharesDist d target).support := by
  rw [additiveSharesDist, PMF.mem_support_map_iff]
  refine ⟨s, PMF.mem_support_uniformOfFintype s, ?_⟩
  funext j
  by_cases hj : j = 0
  · subst hj
    simp only [additiveSharesFun, Function.update_self]
    have hsplit := Finset.add_sum_erase Finset.univ s (Finset.mem_univ (0 : Fin d))
    rw [hs] at hsplit
    exact (eq_sub_of_add_eq hsplit).symm
  · simp [additiveSharesFun, hj]

omit [Field F] in
/-- **Secrecy of proper subsets of additive shares**: restricting `additiveSharesDist d target` to
any subset `S` omitting at least one coordinate `j*` yields the exact uniform distribution on
`S → G`, completely independent of `target`. -/
theorem additiveSharesDist_map_restrict_uniform {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} [NeZero d] (target : G) {S : Finset (Fin d)} {jStar : Fin d} (hjStar : jStar ∉ S) :
    (additiveSharesDist d target).map S.restrict = PMF.uniformOfFintype (S → G) := by
  let L : (Fin d → G) →+ (S → G) :=
    { toFun := fun r j ↦ if j.1 = 0 then -(∑ i ∈ Finset.univ.erase (0 : Fin d), r i) else r j.1
      map_zero' := by funext j; simp
      map_add' := fun r₁ r₂ ↦ by
        funext j
        by_cases h0 : j.1 = 0
        · simp only [Pi.add_apply, h0, ↓reduceIte, Finset.sum_add_distrib]
          abel
        · simp [h0] }
  have hL : Function.Surjective L := by
    intro w
    by_cases h0S : (0 : Fin d) ∈ S
    · have hj0 : jStar ≠ 0 := fun h ↦ hjStar (h ▸ h0S)
      let base : Fin d → G := fun i ↦
        if hi : i ∈ S then (if i = 0 then 0 else w ⟨i, hi⟩) else 0
      let r : Fin d → G := Function.update base jStar
        (-(w ⟨0, h0S⟩ + ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase jStar, base i))
      refine ⟨r, funext fun ⟨j, hj⟩ ↦ ?_⟩
      have hne : j ≠ jStar := fun h ↦ hjStar (h ▸ hj)
      by_cases h0 : j = 0
      · subst h0
        have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin d), r i = -w ⟨0, h0S⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0, Finset.mem_univ jStar⟩)]
          have her : ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase jStar, r i =
              ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase jStar, base i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [r, Function.update_of_ne (Finset.mem_erase.1 hi).1]
          rw [her, show r jStar = _ from Function.update_self _ _ _]
          abel
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ↓reduceIte, hsum, neg_neg]
      · simp [L, h0, r, Function.update_of_ne hne, base, hj]
    · refine ⟨fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else 0, funext fun ⟨j, hj⟩ ↦ ?_⟩
      have h0 : j ≠ 0 := fun h ↦ h0S (h ▸ hj)
      simp [L, h0, hj]
  rw [additiveSharesDist, PMF.map_comp]
  let c : S → G := fun j ↦ if j.1 = 0 then target else 0
  have hfun : (S.restrict ∘ additiveSharesFun d target) = ((c + ·) ∘ ⇑L) := by
    funext r ⟨j, hj⟩
    by_cases h0 : j = 0
    · subst h0
      simp only [Function.comp_apply, Finset.restrict, additiveSharesFun, Function.update_self,
        Pi.add_apply, c, L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ↓reduceIte, sub_eq_add_neg]
    · simp [Finset.restrict, additiveSharesFun, c, L, h0]
  rw [hfun, ← PMF.map_comp, addMonoidHom_map_uniform L hL]
  exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft c)

end OKVSAndSharing

/-! ### 3. Unified VOLE fuzzy OPRF / mapping protocol and L_∞ correctness -/

section Protocol

variable {F : Type*} [Field F] {d mP mQ nX nY : ℕ}

/-- The sender's 1D VOLE-OPRF key `decode v_j (gridCell (2 * δ + 1) x, x j)` at point `x` and
coordinate `j` (reusing `VOLEPSI.receiverOPRF`). -/
@[expose] def senderOPRFKey (O_P : LinearOKVS (Key1D d) F mP) (δ : ℕ)
    (c_j : VOLECorrelation F mP) (x : Fin d → ℤ) (j : Fin d) : F :=
  receiverOPRF O_P c_j (senderKey1D δ x j)

/-- The receiver's 1D VOLE-OPRF key `decode K_j (g, t) - Δ_j * H (g, t)` at cell `g` and
coordinate value `t` (reusing `VOLEPSI.senderOPRF`). -/
@[expose] def receiverOPRFKey (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F)
    (c_j : VOLECorrelation F mP) (P_j : Fin mP → F) (g : Fin d → ℤ) (t : ℤ) : F :=
  senderOPRF O_P H c_j P_j (g, t)

/-- The `2 * δ + 1` VOLE-OPRF keys computed by the receiver for cell `g` and coordinate center
`y_j`. -/
@[expose] def receiverOPRFKeys (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (δ : ℕ)
    (c_j : VOLECorrelation F mP) (P_j : Fin mP → F) (g : Fin d → ℤ) (y_j : ℤ) :
    Fin (2 * δ + 1) → F :=
  fun i ↦ receiverOPRFKey O_P H c_j P_j g (interval1D δ y_j i)

/-- A complete execution state of the VOLE fuzzy mapping protocol: the sender's stores `P_j`, the
`d` ideal VOLE correlations `c_j`, the receiver's additive shares `s_{k, j}`, and the receiver's
second-layer stores `Q_{k, j}`. -/
@[ext]
structure FuzzyVOLEExec (F : Type*) (d mP mQ nY : ℕ) where
  /-- Sender's per-coordinate first-layer OKVS stores `P_j`. -/
  storeP : Fin d → (Fin mP → F)
  /-- Per-coordinate VOLE correlations `c_j`. -/
  vole : Fin d → VOLECorrelation F mP
  /-- Receiver's per-query additive secret shares `s_{k, j}`. -/
  shares : Fin nY → Fin d → F
  /-- Receiver's per-query, per-coordinate second-layer OKVS stores `Q_{k, j}`. -/
  storeQ : Fin nY → Fin d → (Fin mQ → F)
  deriving DecidableEq

/-- Tuple equivalence for `FuzzyVOLEExec`. -/
def FuzzyVOLEExec.equivTuple (F : Type*) (d mP mQ nY : ℕ) :
    FuzzyVOLEExec F d mP mQ nY ≃
      ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) ×
      ((Fin nY → Fin d → F) × (Fin nY → Fin d → Fin mQ → F)) where
  toFun e := ((e.storeP, e.vole), (e.shares, e.storeQ))
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] : Fintype (FuzzyVOLEExec F d mP mQ nY) :=
  Fintype.ofEquiv _ (FuzzyVOLEExec.equivTuple F d mP mQ nY).symm

/-- The Round-1 distribution: sender encodes `P_j` on cell-tagged keys `senderKeys δ X j` and the
ideal VOLE functionality draws `d` independent correlations `c_j`. -/
@[expose] noncomputable def fuzzyVOLERound1Dist [Fintype F]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) :
    PMF ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
  (PMF.pi fun j : Fin d ↦
    let M := O_P.rowMatrix (senderKeys δ X j)
    encodeDist M (rightInvOrZero M) (H ∘ senderKeys δ X j)).bind fun P ↦
    (PMF.pi fun _j : Fin d ↦ voleIdealDist F mP).map fun c ↦ (P, c)

/-- Receiver's Phase-2 distribution for a single query `k` given `(P, c)`: sample additive shares
`s` summing to `target` and encode `Q_j` at the VOLE-OPRF keys `receiverOPRFKeys`. -/
@[expose] noncomputable def receiverQueryPhase2Dist [Fintype F] [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (y g : Fin d → ℤ) (target : F) (payload : Fin d → ℤ → F)
    (P : Fin d → Fin mP → F) (c : Fin d → VOLECorrelation F mP) :
    PMF ((Fin d → F) × (Fin d → Fin mQ → F)) :=
  (additiveSharesDist d target).bind fun s ↦
    (PMF.pi fun j : Fin d ↦
      let r := receiverOPRFKeys O_P H δ (c j) (P j) g (y j)
      let M := O_Q.rowMatrix r
      encodeDist M (rightInvOrZero M)
        (fun i ↦ payload j (interval1D δ (y j) i) + s j)).map fun Q ↦ (s, Q)

/-- **Unified execution distribution** for VOLE-based fuzzy OPRF and general-$L_p$ distance-sharing
fuzzy mapping, shared across correctness, false-positive bounds, sender privacy, and receiver
privacy. -/
@[expose] noncomputable def fuzzyVOLEExecDist [Fintype F] [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ))
    (targets : Fin nY → F) (payload : Fin nY → Fin d → ℤ → F) :
    PMF (FuzzyVOLEExec F d mP mQ nY) :=
  (fuzzyVOLERound1Dist O_P H δ X).bind fun pc ↦
    (PMF.pi fun k : Fin nY ↦
      receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k) pc.1 pc.2).map
      fun sq ↦ ⟨pc.1, pc.2, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩

/-- Zero payload for $L_\infty$ fuzzy OPRF / PSI. -/
@[expose] def linfPayload (nY d : ℕ) : Fin nY → Fin d → ℤ → F :=
  fun _ _ _ ↦ 0

/-- Coordinatewise $p$-th power distance payload `|t - Y k j|^p` for $L_p$ fuzzy mapping. -/
@[expose] def lpPayload (p : ℕ) (Y : Fin nY → (Fin d → ℤ)) : Fin nY → Fin d → ℤ → F :=
  fun k j t ↦ ((t - Y k j).natAbs ^ p : F)

/-- The unified execution distribution for VOLE-based $L_\infty$ fuzzy OPRF & PSI. -/
@[expose] noncomputable def fuzzyVOLELinf [Fintype F] [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) (keys : Fin nY → F) :
    PMF (FuzzyVOLEExec F d mP mQ nY) :=
  fuzzyVOLEExecDist O_P H O_Q δ X Y G keys (linfPayload nY d)

/-- The unified execution distribution for VOLE-based general-$L_p$ distance-sharing fuzzy
mapping. -/
@[expose] noncomputable def fuzzyVOLELp [Fintype F] [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ p : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) (masks : Fin nY → F) :
    PMF (FuzzyVOLEExec F d mP mQ nY) :=
  fuzzyVOLEExecDist O_P H O_Q δ X Y G masks (lpPayload p Y)

/-- Sender's single-coordinate decoding of `Q_{k, j}` at its VOLE-OPRF key for point `x`. -/
@[expose] def senderCoordDecode (O_P : LinearOKVS (Key1D d) F mP) (O_Q : LinearOKVS F F mQ)
    (δ : ℕ) (e : FuzzyVOLEExec F d mP mQ nY) (x : Fin d → ℤ) (k : Fin nY) (j : Fin d) : F :=
  O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) x j)

/-- Sender's summed evaluation `∑ j, decode Q_{k, j} (decode v_j (gridCell x, x j))`. -/
@[expose] def fuzzyVOLEEval (O_P : LinearOKVS (Key1D d) F mP) (O_Q : LinearOKVS F F mQ)
    (δ : ℕ) (e : FuzzyVOLEExec F d mP mQ nY) (x : Fin d → ℤ) (k : Fin nY) : F :=
  ∑ j : Fin d, senderCoordDecode O_P O_Q δ e x k j

/-- Pair-level $L_\infty$ PSI output: index pairs `(a, k)` whose evaluation matches `keys k`. -/
@[expose] def fuzzyVOLELinfPSIOutput [DecidableEq F]
    (O_P : LinearOKVS (Key1D d) F mP) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (e : FuzzyVOLEExec F d mP mQ nY) (X : Fin nX → (Fin d → ℤ)) (keys : Fin nY → F) :
    Finset (Fin nX × Fin nY) :=
  Finset.univ.filter fun p ↦ fuzzyVOLEEval O_P O_Q δ e (X p.1) p.2 = keys p.2

/-- The true cell-aligned $L_\infty$ fuzzy match pairs `(a, k)`. -/
@[expose] def fuzzyMatches (δ : ℕ) (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) :
    Finset (Fin nX × Fin nY) :=
  Finset.univ.filter fun p ↦
    gridCell (2 * δ + 1) (X p.1) = G p.2 ∧ distLinf (X p.1) (Y p.2) ≤ δ

/-- Receiver's entire Round-1 view: per-coordinate VOLE receiver share `(Δ_j, w_j)` and masked
sender store `A_j = P_j - u_j`. -/
@[expose] def receiverRound1View (e : FuzzyVOLEExec F d mP mQ nY) :
    Fin d → (F × (Fin mP → F)) × (Fin mP → F) :=
  fun j ↦ ((e.vole j).receiverView, voleReceiverMessage (e.vole j) (e.storeP j))

/-- Sender's full query view of Receiver's query `k` across all coordinates `j` and sender points
`a`. -/
@[expose] def senderQueryView (O_P : LinearOKVS (Key1D d) F mP) (O_Q : LinearOKVS F F mQ)
    (δ : ℕ) (e : FuzzyVOLEExec F d mP mQ nY) (X : Fin nX → (Fin d → ℤ)) (k : Fin nY) :
    Fin d → Fin nX → F :=
  fun j a ↦ senderCoordDecode O_P O_Q δ e (X a) k j

/-- Extracting invariants from membership in the support of `fuzzyVOLEExecDist`. -/
theorem invariants_of_mem_support_fuzzyVOLEExecDist [Fintype F] [NeZero d]
    {O_P : LinearOKVS (Key1D d) F mP} {H : Key1D d → F} {O_Q : LinearOKVS F F mQ} {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    {targets : Fin nY → F} {payload : Fin nY → Fin d → ℤ → F}
    {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).support) :
    (∀ j, e.storeP j ∈ (encodeDist (O_P.rowMatrix (senderKeys δ X j))
        (rightInvOrZero (O_P.rowMatrix (senderKeys δ X j))) (H ∘ senderKeys δ X j)).support) ∧
    (∀ j, (e.vole j).Valid) ∧
    (∀ k, ∑ j : Fin d, e.shares k j = targets k) ∧
    (∀ k j, e.storeQ k j ∈ (encodeDist
        (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)))
        (rightInvOrZero (O_Q.rowMatrix
          (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))))
        (fun i ↦ payload k j (interval1D δ (Y k j) i) + e.shares k j)).support) := by
  simp only [fuzzyVOLEExecDist, fuzzyVOLERound1Dist, receiverQueryPhase2Dist,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pi_iff] at he
  obtain ⟨⟨P, c⟩, ⟨P', hP', c', hc', hpc⟩, sq, hsq, rfl⟩ := he
  cases hpc
  refine ⟨hP', fun j ↦ valid_of_mem_support_voleIdealDist (hc' j), fun k ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨s, hs, Q, -, hsqk⟩ := hsq k
    dsimp only
    rw [congrArg Prod.fst hsqk.symm]
    exact sum_eq_of_mem_support_additiveSharesDist d hs
  · obtain ⟨s, -, Q, hQ, hsqk⟩ := hsq k
    dsimp only
    rw [congrArg Prod.fst hsqk.symm, congrArg Prod.snd hsqk.symm]
    exact hQ j

/-- **Unified exact correctness** for any payload: on every supported execution where `O_P` and
`O_Q` have full row rank, a cell-aligned match `X a ∈ ballLinf δ (Y k)` evaluates to
`(∑ j, payload k j (X a j)) + targets k`. -/
theorem fuzzyVOLEEval_correct_of_mem_support [Fintype F] [NeZero d]
    {O_P : LinearOKVS (Key1D d) F mP} {H : Key1D d → F} {O_Q : LinearOKVS F F mQ} {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    {targets : Fin nY → F} {payload : Fin nY → Fin d → ℤ → F}
    {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).support)
    {a : Fin nX} {k : Fin nY}
    (hcell : gridCell (2 * δ + 1) (X a) = G k) (hball : X a ∈ ballLinf δ (Y k))
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hQ_rank : ∀ j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))).mulVec) :
    fuzzyVOLEEval O_P O_Q δ e (X a) k = (∑ j : Fin d, payload k j (X a j)) + targets k := by
  obtain ⟨hP, hV, hS, hQ⟩ := invariants_of_mem_support_fuzzyVOLEExecDist he
  rw [mem_ballLinf_iff] at hball
  have hcoord : ∀ j : Fin d,
      senderCoordDecode O_P O_Q δ e (X a) k j = payload k j (X a j) + e.shares k j := fun j ↦ by
    obtain ⟨i, hi⟩ := (exists_interval1D_eq_iff δ (Y k j) (X a j)).2 (hball j)
    have hkey : (G k, interval1D δ (Y k j) i) = senderKeys δ X j a :=
      Prod.ext hcell.symm hi
    have hPenc : ∀ a', O_P.decode (e.storeP j) (senderKeys δ X j a') = H (senderKeys δ X j a') :=
      encodeDist_correct O_P (senderKeys δ X j) (mul_rightInvOrZero_of_surjective (hP_rank j))
        (H ∘ senderKeys δ X j) (e.storeP j) (hP j)
    have hoprf : receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j) i =
        senderOPRFKey O_P δ (e.vole j) (X a) j := by
      simp only [receiverOPRFKeys, receiverOPRFKey, senderOPRFKey, hkey]
      exact voleOPRF_eq_on_mem O_P H (hV j) hPenc a
    rw [senderCoordDecode, ← hoprf, encodeDist_correct O_Q _
      (mul_rightInvOrZero_of_surjective (hQ_rank j)) _ (e.storeQ k j) (hQ k j) i, hi]
  rw [fuzzyVOLEEval, Finset.sum_congr rfl fun j _ ↦ hcoord j, Finset.sum_add_distrib, hS k]

/-- **Exact $L_\infty$ correctness (`fuzzyVOLELinf_correct`)**: when `X a ∈ ballLinf δ (Y k)` in
cell `G k`, the sender's summed decoding equals `keys k` identically. -/
theorem fuzzyVOLELinf_correct [Fintype F] [NeZero d]
    {O_P : LinearOKVS (Key1D d) F mP} {H : Key1D d → F} {O_Q : LinearOKVS F F mQ} {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} {keys : Fin nY → F}
    {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (fuzzyVOLELinf O_P H O_Q δ X Y G keys).support)
    {a : Fin nX} {k : Fin nY}
    (hcell : gridCell (2 * δ + 1) (X a) = G k) (hball : X a ∈ ballLinf δ (Y k))
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hQ_rank : ∀ j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))).mulVec) :
    fuzzyVOLEEval O_P O_Q δ e (X a) k = keys k := by
  simpa [linfPayload] using
    fuzzyVOLEEval_correct_of_mem_support he hcell hball hP_rank hQ_rank

/-- **Zero false negatives**: on every supported full-rank execution, the $L_\infty$ PSI output
contains every cell-aligned true match. -/
theorem fuzzyMatches_subset_fuzzyVOLELinfPSIOutput [Fintype F] [DecidableEq F] [NeZero d]
    {O_P : LinearOKVS (Key1D d) F mP} {H : Key1D d → F} {O_Q : LinearOKVS F F mQ} {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} {keys : Fin nY → F}
    {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (fuzzyVOLELinf O_P H O_Q δ X Y G keys).support)
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hQ_rank : ∀ k j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))).mulVec) :
    fuzzyMatches δ X Y G ⊆ fuzzyVOLELinfPSIOutput O_P O_Q δ e X keys := by
  intro ⟨a, k⟩ hp
  simp only [fuzzyMatches, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [fuzzyVOLELinfPSIOutput, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fuzzyVOLELinf_correct he hp.1 hp.2 hP_rank (hQ_rank k)

end Protocol

/-! ### 4. General-Lp distance-sharing VOLE fuzzy mapping -/

section LpMapping

variable {F : Type*} [Field F] {d mP mQ nX nY : ℕ}

/-- **General-$L_p$ distance-sharing correctness (`fuzzyVOLELp_correct`)**: encoding
`((t - Y k j).natAbs ^ p : F) + s_{k, j}` into `Q_{k, j}` recovers the exact masked $p$-th power
$L_p$ distance `((distLpPow p (X a) (Y k) : ℕ) : F) + masks k` on `ballLinf δ (Y k)`. -/
theorem fuzzyVOLELp_correct [Fintype F] [NeZero d]
    {O_P : LinearOKVS (Key1D d) F mP} {H : Key1D d → F} {O_Q : LinearOKVS F F mQ} {δ p : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} {masks : Fin nY → F}
    {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (fuzzyVOLELp O_P H O_Q δ p X Y G masks).support)
    {a : Fin nX} {k : Fin nY}
    (hcell : gridCell (2 * δ + 1) (X a) = G k) (hball : X a ∈ ballLinf δ (Y k))
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hQ_rank : ∀ j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))).mulVec) :
    fuzzyVOLEEval O_P O_Q δ e (X a) k = ((distLpPow p (X a) (Y k) : ℕ) : F) + masks k := by
  have h := fuzzyVOLEEval_correct_of_mem_support he hcell hball hP_rank hQ_rank
  simpa [lpPayload, distLpPow, Nat.cast_sum, Nat.cast_pow] using h

/-- **No-wraparound guard over `ZMod q` (`fuzzyVOLELp_zmod_val_eq_distLpPow`)**: when `q` is prime
and `d * δ ^ p < q`, unmasking the `fuzzyVOLELp` output over `ZMod q` recovers the exact natural
number `distLpPow p (X a) (Y k)` with zero modular wraparound. -/
theorem fuzzyVOLELp_zmod_val_eq_distLpPow [NeZero d] {q : ℕ} [Fact q.Prime]
    {O_P : LinearOKVS (Key1D d) (ZMod q) mP} {H : Key1D d → ZMod q}
    {O_Q : LinearOKVS (ZMod q) (ZMod q) mQ} {δ p : ℕ}
    (hguard : d * δ ^ p < q)
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} {masks : Fin nY → ZMod q}
    {e : FuzzyVOLEExec (ZMod q) d mP mQ nY}
    (he : e ∈ (fuzzyVOLELp O_P H O_Q δ p X Y G masks).support)
    {a : Fin nX} {k : Fin nY}
    (hcell : gridCell (2 * δ + 1) (X a) = G k) (hball : X a ∈ ballLinf δ (Y k))
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hQ_rank : ∀ j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))).mulVec) :
    (fuzzyVOLEEval O_P O_Q δ e (X a) k - masks k).val = distLpPow p (X a) (Y k) := by
  rw [fuzzyVOLELp_correct he hcell hball hP_rank hQ_rank, add_sub_cancel_right]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (distLpPow_le_of_mem_ballLinf hball) hguard)

/-- **Exact $L_p$ threshold decision over `ZMod q`**: under `d * δ ^ p < q`, comparing the
unmasked `ZMod q` share against `τ ^ p` decides `distLpPow p (X a) (Y k) ≤ τ ^ p` exactly. -/
theorem fuzzyVOLELp_threshold_iff_zmod [NeZero d] {q : ℕ} [Fact q.Prime]
    {O_P : LinearOKVS (Key1D d) (ZMod q) mP} {H : Key1D d → ZMod q}
    {O_Q : LinearOKVS (ZMod q) (ZMod q) mQ} {δ p τ : ℕ}
    (hguard : d * δ ^ p < q)
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} {masks : Fin nY → ZMod q}
    {e : FuzzyVOLEExec (ZMod q) d mP mQ nY}
    (he : e ∈ (fuzzyVOLELp O_P H O_Q δ p X Y G masks).support)
    {a : Fin nX} {k : Fin nY}
    (hcell : gridCell (2 * δ + 1) (X a) = G k) (hball : X a ∈ ballLinf δ (Y k))
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hQ_rank : ∀ j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))).mulVec) :
    (fuzzyVOLEEval O_P O_Q δ e (X a) k - masks k).val ≤ τ ^ p ↔
      distLpPow p (X a) (Y k) ≤ τ ^ p := by
  rw [fuzzyVOLELp_zmod_val_eq_distLpPow hguard he hcell hball hP_rank hQ_rank]

/-- **Characteristic no-wraparound guard over any field `F`**: if `ringChar F = 0` or
`d * δ ^ p < ringChar F`, the cast `ℕ → F` is injective on `[0, d * δ ^ p]`, so
`fuzzyVOLELp_correct` uniquely identifies `distLpPow p (X a) (Y k)`. -/
theorem fuzzyVOLELp_cast_injective_of_lt_char {δ p m₁ m₂ : ℕ}
    (hchar : ringChar F = 0 ∨ d * δ ^ p < ringChar F)
    (hm₁ : m₁ ≤ d * δ ^ p) (hm₂ : m₂ ≤ d * δ ^ p)
    (heq : (m₁ : F) = (m₂ : F)) : m₁ = m₂ := by
  rcases hchar with h0 | hlt
  · have : CharP F 0 := ⟨fun x ↦ by simpa [h0] using ringChar.spec F x⟩
    have : CharZero F := CharP.charP_to_charZero F
    exact Nat.cast_injective heq
  · have haux : ∀ a b : ℕ, a ≤ b → b ≤ d * δ ^ p → (a : F) = (b : F) → a = b := by
      intro a b hab hb heq'
      have hsub : ((b - a : ℕ) : F) = 0 := by rw [Nat.cast_sub hab, heq', sub_self]
      have hdvd : ringChar F ∣ b - a := (CharP.cast_eq_zero_iff F (ringChar F) (b - a)).1 hsub
      have hlt' : b - a < ringChar F := lt_of_le_of_lt (Nat.sub_le b a) (lt_of_le_of_lt hb hlt)
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
    rcases le_total m₁ m₂ with hle | hle
    · exact haux m₁ m₂ hle hm₂ heq
    · exact (haux m₂ m₁ hle hm₁ heq.symm).symm

end LpMapping

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE
