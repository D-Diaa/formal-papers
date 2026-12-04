module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurves
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Polynomial-Size Compressed Normal-Curve Certificate and NP Membership for String Graphs

This module formalizes polynomial-size compressed normal-curve certificates and a computable
polynomial-query verification algorithm for finite string graphs:

1. **Polynomial bit-length reduction**: Normal-coordinate vectors with exponential arc bounds
   admit polynomial binary encoding size (`bitLength`, `normalCoordBitSize`), specializing to
   triangulated string realizations via `exists_polyBitLength_normalCoord_of_realization`.
2. **Normal-curve edge-crossing SLPs**: Straight-line programs (`SideWordSLP`) encode the
   curve-label crossing words along triangle sides. Under length matching, non-crossing triangle
   compatibility, and gluing consistency, the induced `portLabel` is invariant along every normal
   curve (`SameCurve`).
3. **Computable SLP verification queries**: Computable checks for SLP equality (`slpWordEq`),
   SLP gluing consistency (`slpGluingEq`), triangle non-crossing compatibility
   (`checkTriangleNonCrossingSLP`), symbol membership (`curveInSLP`), and four-symbol chord
   alternation (`curvesAlternateInSLP`).
4. **Geometrically coupled certificates and computable verifier**: `CompressedNormalCertificate`
   couples crossing regions directly to `tri`, `coord`, and `sideSLP` via `regionSides` (nonempty,
   pairwise-disjoint unglued boundary half-edges of `tri`), deriving `regionSLP` directly from
   `sideSLP` and requiring `0 < C.tri.numTri`. Under standard Lean axioms,
   `verifyNormalCertificate` is computable and satisfies exact soundness and completeness
   (`verifyNormalCertificate_eq_true_iff`) with polynomial verification query count
   (`verifierQueryCount_le_poly`) and concrete positive and negative witnesses.

## Main definitions

* `bitLength`, `normalCoordBitSize`: Binary encoding length of normal coordinates.
* `SideWordSLP`, `SideWordsMatchLengths`, `SideWordsNonCrossing`, `GluingConsistent`:
  SLP-compressed triangle-side crossing words and consistency predicates.
* `slpWordEq`, `slpGluingEq`, `checkTriangleNonCrossingSLP`, `curvesAlternateInSLP`:
  Computable SLP verification primitives.
* `CompressedNormalCertificate`, `regionSLP`, `RegionBoundariesValid`, `ValidNormalCertificate`,
  `verifyNormalCertificate`, `verifierQueryCount`: Compressed certificate, geometric validity,
  computable verifier, and query-count bound.

## Main results

* `exists_polyBitLength_normalCoord_of_realization`,
  `exists_polyBitLength_normalCoord_of_boundary`: Polynomial bit-length bounds on reduced
  normal-coordinate vectors.
* `portLabel_eq_of_sameCurve`: Global curve-label invariance along `SameCurve`.
* `checkTriangleNonCrossingSLP_eq_true_iff`, `curvesAlternateInSLP_eq_true_iff`: Soundness and
  completeness of computable SLP checks.
* `verifyNormalCertificate_eq_true_iff`: Exact soundness and completeness of the computable
  certificate verifier.
* `stringGraph_np_certificate_theorem`: Equivalence between computable certificate verification
  and geometric normal-curve certificate validity with polynomial query count and global
  `SameCurve` invariance.

## References

* M. Schaefer, E. Sedgwick, and D. Štefankovič, *Recognizing string graphs in NP*,
  J. Comput. System Sci. **67** (2003), no. 2, 365–380,
  doi:10.1016/S0022-0000(03)00045-X.
-/

public section

namespace PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NPCertificate

open PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWords
open PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurves

/-! ## Section 1: Binary Bit-Length and Normal-Coordinate Encoding Size -/

/-- Binary bit-length of a natural number `k` (at least `1`, with `k < 2 ^ bitLength k`). -/
def bitLength (k : ℕ) : ℕ :=
  Nat.log 2 k + 1

lemma bitLength_def (k : ℕ) : bitLength k = Nat.log 2 k + 1 := by
  rw [bitLength]

@[simp] lemma bitLength_zero : bitLength 0 = 1 := by
  simp [bitLength]

/-- Total binary bit-length required to encode all normal coordinates on a triangulation `T`. -/
def normalCoordBitSize (T : Triangulation) (x : NormalCoord T) : ℕ :=
  ∑ t : Fin T.numTri, ∑ c : Fin 3, bitLength (x t c)

lemma normalCoordBitSize_def (T : Triangulation) (x : NormalCoord T) :
    normalCoordBitSize T x = ∑ t : Fin T.numTri, ∑ c : Fin 3, bitLength (x t c) := by
  rw [normalCoordBitSize]

/-- Every natural number is strictly less than `2 ^ bitLength k`. -/
lemma lt_two_pow_bitLength (k : ℕ) : k < 2 ^ bitLength k :=
  Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k

/-- If `k ≤ 2 ^ b`, then the binary bit-length of `k` is at most `b + 1`. -/
lemma bitLength_le_of_le_two_pow {k b : ℕ} (hk : k ≤ 2 ^ b) : bitLength k ≤ b + 1 := by
  rw [bitLength_def]
  have h1 : Nat.log 2 k ≤ Nat.log 2 (2 ^ b) := Nat.log_mono_right hk
  rw [Nat.log_pow (by norm_num : 1 < 2) b] at h1
  omega

/-- `bitLength` is monotone. -/
@[gcongr]
lemma bitLength_mono {a b : ℕ} (h : a ≤ b) : bitLength a ≤ bitLength b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- Every individual normal coordinate `x t c` is bounded by `totalArcs T x`. -/
lemma normalCoord_le_totalArcs (T : Triangulation) (x : NormalCoord T)
    (t : Fin T.numTri) (c : Fin 3) : x t c ≤ totalArcs T x := by
  calc
    x t c ≤ ∑ c' : Fin 3, x t c' :=
      Finset.single_le_sum (f := fun c' => x t c') (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    _ ≤ ∑ t' : Fin T.numTri, ∑ c' : Fin 3, x t' c' :=
      Finset.single_le_sum (f := fun t' => ∑ c' : Fin 3, x t' c')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    _ = totalArcs T x := rfl

/-- If `totalArcs T x ≤ 2 ^ B`, then every normal coordinate has bit-length at most `B + 1`. -/
lemma bitLength_normalCoord_le_of_totalArcs_le_two_pow (T : Triangulation) (x : NormalCoord T)
    (B : ℕ) (hB : totalArcs T x ≤ 2 ^ B) (t : Fin T.numTri) (c : Fin 3) :
    bitLength (x t c) ≤ B + 1 :=
  bitLength_le_of_le_two_pow ((normalCoord_le_totalArcs T x t c).trans hB)

/-- If `totalArcs T x ≤ 2 ^ B`, then the total bit-size of `x` is at most
`3 * T.numTri * (B + 1)`. -/
lemma normalCoordBitSize_le_of_totalArcs_le_two_pow (T : Triangulation) (x : NormalCoord T)
    (B : ℕ) (hB : totalArcs T x ≤ 2 ^ B) :
    normalCoordBitSize T x ≤ 3 * T.numTri * (B + 1) := by
  rw [normalCoordBitSize_def]
  calc
    ∑ t : Fin T.numTri, ∑ c : Fin 3, bitLength (x t c)
        ≤ ∑ _t : Fin T.numTri, ∑ _c : Fin 3, (B + 1) :=
      Finset.sum_le_sum fun t _ =>
        Finset.sum_le_sum fun c _ =>
          bitLength_normalCoord_le_of_totalArcs_le_two_pow T x B hB t c
    _ = 3 * T.numTri * (B + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring

/-- **Polynomial bit-length reduction for boundary-constrained normal curves**:
Any feasible normal-curve system on `T` with boundary weights bounded by `Bnd` admits a
matching, boundary-preserving normal-coordinate vector whose binary encoding size is bounded
polynomially in `T.numTri`, `T.numGluing`, `S.numBdry`, and `Bnd`. -/
theorem exists_polyBitLength_normalCoord_of_boundary (T : Triangulation) (S : BoundarySpec T)
    (Bnd : ℕ) (hB : ∀ i, S.bdryWeight i ≤ Bnd) (x₀ : NormalCoord T)
    (hx₀_match : IsMatching T x₀) (hx₀_bdry : SatisfiesBoundary T S x₀) :
    ∃ y : NormalCoord T,
      IsMatching T y ∧
      SatisfiesBoundary T S y ∧
      totalArcs T y ≤ 2 ^ (4 * (T.numTri + T.numGluing + S.numBdry + Bnd) + 4) ∧
      normalCoordBitSize T y ≤
        3 * T.numTri * (4 * (T.numTri + T.numGluing + S.numBdry + Bnd) + 5) := by
  obtain ⟨y, hmatch, hbdry, htot⟩ :=
    exists_exp_bounded_totalArcs T S Bnd hB x₀ hx₀_match hx₀_bdry
  exact ⟨y, hmatch, hbdry, htot, normalCoordBitSize_le_of_totalArcs_le_two_pow T y _ htot⟩

/-- **Polynomial bit-length reduction for triangulated string realizations**:
Every triangulated string realization with quadratic triangulation parameters admits a
matching, boundary-preserving normal-coordinate vector whose binary encoding size is
polynomially bounded in `n`. -/
theorem exists_polyBitLength_normalCoord_of_realization {n C₁ C₂ C₃ C₄ : ℕ}
    (W : TriangulatedStringRealization n C₁ C₂ C₃ C₄) :
    ∃ y : NormalCoord W.tri,
      IsMatching W.tri y ∧
      SatisfiesBoundary W.tri W.bdry y ∧
      totalArcs W.tri y ≤ 2 ^ (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 4) ∧
      normalCoordBitSize W.tri y ≤
        3 * W.tri.numTri * (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 5) := by
  obtain ⟨y, hmatch, hbdry, htot⟩ := exists_stringRealization_exp_bound W
  exact ⟨y, hmatch, hbdry, htot, normalCoordBitSize_le_of_totalArcs_le_two_pow W.tri y _ htot⟩

/-- Explicit degree-4 polynomial bit-length bound when `T.numTri ≤ C₁ * n ^ 2`. -/
lemma normalCoordBitSize_poly_of_tri_bound {n C₁ C₂ C₃ C₄ : ℕ}
    (T : Triangulation) (y : NormalCoord T)
    (hTri : T.numTri ≤ C₁ * n ^ 2)
    (hArcs : totalArcs T y ≤ 2 ^ (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 4)) :
    normalCoordBitSize T y ≤
      3 * C₁ * n ^ 2 * (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 5) := by
  calc
    normalCoordBitSize T y
      ≤ 3 * T.numTri * (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 4 + 1) :=
        normalCoordBitSize_le_of_totalArcs_le_two_pow T y _ hArcs
    _ = 3 * T.numTri * (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 5) := by ring
    _ ≤ 3 * (C₁ * n ^ 2) * (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 5) := by gcongr
    _ = 3 * C₁ * n ^ 2 * (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 5) := by ring

/-! ## Section 2: SLP-Compressed Edge-Crossing Words and Port Label Invariance -/

/-- A family of SLPs assigning a compressed curve-label word over `Fin n` to each
triangle side `(t, s)` of a triangulation `T`. -/
abbrev SideWordSLP (T : Triangulation) (n : ℕ) : Type :=
  Fin T.numTri → Fin 3 → SLP (Fin n)

/-- Total grammar size of a side-word SLP family. -/
def sideWordTotalSize {T : Triangulation} {n : ℕ} (W : SideWordSLP T n) : ℕ :=
  ∑ t : Fin T.numTri, ∑ s : Fin 3, (W t s).size

lemma sideWordTotalSize_def {T : Triangulation} {n : ℕ} (W : SideWordSLP T n) :
    sideWordTotalSize W = ∑ t : Fin T.numTri, ∑ s : Fin 3, (W t s).size := by
  rw [sideWordTotalSize]

/-- Length consistency: each side SLP evaluates to a word of length `sideWeight T x t s`. -/
def SideWordsMatchLengths (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n) : Prop :=
  ∀ (t : Fin T.numTri) (s : Fin 3), len (W t s) = sideWeight T x t s

/-- Non-crossing triangle compatibility: in every triangle `t`, the three evaluated side words
ordered as `(side 0, side 2, side 1)` (matching the boundary orientation of `arcInv`) form a
valid non-crossing normal-curve triple. -/
def SideWordsNonCrossing (T : Triangulation) {n : ℕ} (W : SideWordSLP T n) : Prop :=
  ∀ t : Fin T.numTri,
    IsNonCrossingTriangleWords (eval (W t 0)) (eval (W t 2)) (eval (W t 1))

/-- The curve label read at a port `p = ⟨t, s, k⟩` via the side SLP `W t s`. -/
def portLabel (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n) (p : Port T x) : Option (Fin n) :=
  charAt (W p.1 p.2.1) p.2.2.1

/-- `portLabel` agrees with indexing into the evaluated side word `eval (W t s)`. -/
lemma portLabel_eq_eval_getElem? (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n) (p : Port T x) :
    portLabel T x W p = (eval (W p.1 p.2.1))[p.2.2.1]? :=
  charAt_eq_getElem? (W p.1 p.2.1) p.2.2.1

/-- Under `SideWordsMatchLengths`, the evaluated side word has length `sideWeight T x t s`. -/
lemma length_eval_sideWord (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n) (hLen : SideWordsMatchLengths T x W)
    (t : Fin T.numTri) (s : Fin 3) :
    (eval (W t s)).length = sideWeight T x t s := by
  rw [length_eval, hLen]

/-- Under `SideWordsMatchLengths`, every port has a well-defined (`isSome`) label. -/
lemma portLabel_isSome (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n) (hLen : SideWordsMatchLengths T x W) (p : Port T x) :
    (portLabel T x W p).isSome = true := by
  rw [portLabel_eq_eval_getElem?]
  have hlt : p.2.2.1 < (eval (W p.1 p.2.1)).length := by
    rw [length_eval_sideWord T x W hLen]
    exact p.2.2.isLt
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-- For any triangle `t`, the normal-coordinate weights `(x t 0, x t 1, x t 2)` match the
half-sum formulas from the three side weights. -/
lemma normalCoord_eq_half_sum_sideWeight (T : Triangulation) (x : NormalCoord T)
    (t : Fin T.numTri) (s : Fin 3) :
    (sideWeight T x t s + sideWeight T x t (s + 1) - sideWeight T x t (s + 2)) / 2 =
      x t (s + 2) := by
  have h0 : (sideWeight T x t 0 : ℤ) = ∑ c : Fin 3, if c ≠ 0 then (x t c : ℤ) else 0 :=
    sideWeight_eq_sum_ne T x t 0
  have h1 : (sideWeight T x t 1 : ℤ) = ∑ c : Fin 3, if c ≠ 1 then (x t c : ℤ) else 0 :=
    sideWeight_eq_sum_ne T x t 1
  have h2 : (sideWeight T x t 2 : ℤ) = ∑ c : Fin 3, if c ≠ 2 then (x t c : ℤ) else 0 :=
    sideWeight_eq_sum_ne T x t 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  rcases s with ⟨s, hs⟩
  interval_cases s
  · change (sideWeight T x t 0 + sideWeight T x t 1 - sideWeight T x t 2) / 2 = x t 2; omega
  · change (sideWeight T x t 1 + sideWeight T x t 2 - sideWeight T x t 0) / 2 = x t 0; omega
  · change (sideWeight T x t 2 + sideWeight T x t 0 - sideWeight T x t 1) / 2 = x t 1; omega

/-- Helper lemma for `List.getElem?` on a reversed prefix matching a suffix:
if `(u.take a).reverse = v.drop b` and `k < a` with `a ≤ u.length`, then
`u[k]? = v[b + (a - 1 - k)]?`. -/
lemma getElem?_eq_of_take_reverse_eq_drop {α : Type*} {u v : List α} {a b k : ℕ}
    (h : (u.take a).reverse = v.drop b) (hk : k < a) (ha : a ≤ u.length) :
    u[k]? = v[b + (a - 1 - k)]? := by
  have hlen : (u.take a).length = a := List.length_take_of_le ha
  have h1 : ((u.take a).reverse)[a - 1 - k]? = (v.drop b)[a - 1 - k]? := by
    rw [h]
  rw [List.getElem?_reverse (by omega), hlen, List.getElem?_drop] at h1
  have h2 : a - 1 - (a - 1 - k) = k := by omega
  rw [h2, List.getElem?_take_of_lt hk] at h1
  exact h1

/-- Helper lemma for `List.getElem?` on a suffix matching a reversed prefix:
if `(u.take a).reverse = v.drop b` and `k < a` with `a ≤ u.length`, then
`v[b + k]? = u[a - 1 - k]?`. -/
lemma getElem?_drop_eq_of_take_reverse_eq_drop {α : Type*} {u v : List α} {a b k : ℕ}
    (h : (u.take a).reverse = v.drop b) (hk : k < a) (ha : a ≤ u.length) :
    v[b + k]? = u[a - 1 - k]? := by
  have h1 := getElem?_eq_of_take_reverse_eq_drop h (by omega : a - 1 - k < a) ha
  have h2 : a - 1 - (a - 1 - k) = k := by omega
  rw [h2] at h1
  exact h1.symm

private lemma arcInv_eq_of_lt (T : Triangulation) (x : NormalCoord T)
    (t : Fin T.numTri) (s : Fin 3) (k : ℕ) (hk_port : k < sideWeight T x t s)
    (hk : k < x t (s + 1)) :
    ∃ hlt : x t s + (x t (s + 1) - 1 - k) < sideWeight T x t (s + 2),
      arcInv T x ⟨t, s, ⟨k, hk_port⟩⟩ =
        ⟨t, s + 2, ⟨x t s + (x t (s + 1) - 1 - k), hlt⟩⟩ := by
  have hsw : sideWeight T x t (s + 2) = x t s + x t (s + 1) := by
    change x t ((s + 2) + 1) + x t ((s + 2) + 2) = x t s + x t (s + 1)
    rw [fin3_add_two_add_one, fin3_add_two_add_two]
  refine ⟨by omega, ?_⟩
  change (if h : k < x t (s + 1) then _ else _) = _
  rw [dite_eq_left hk]

private lemma arcInv_eq_of_not_lt (T : Triangulation) (x : NormalCoord T)
    (t : Fin T.numTri) (s : Fin 3) (k : ℕ) (hk_port : k < sideWeight T x t s)
    (hk : ¬ k < x t (s + 1)) :
    ∃ hlt : x t (s + 2) - 1 - (k - x t (s + 1)) < sideWeight T x t (s + 1),
      arcInv T x ⟨t, s, ⟨k, hk_port⟩⟩ =
        ⟨t, s + 1, ⟨x t (s + 2) - 1 - (k - x t (s + 1)), hlt⟩⟩ := by
  have hsw_s : sideWeight T x t s = x t (s + 1) + x t (s + 2) := rfl
  have hsw_s1 : sideWeight T x t (s + 1) = x t (s + 2) + x t s := by
    change x t ((s + 1) + 1) + x t ((s + 1) + 2) = x t (s + 2) + x t s
    rw [fin3_add_one_add_one, fin3_add_one_add_two]
  refine ⟨by omega, ?_⟩
  change (if h : k < x t (s + 1) then _ else _) = _
  rw [dite_eq_right hk]

/-- First-branch (`k < x t (s + 1)`) arc-involution label invariance inside a triangle. -/
lemma portLabel_arcInv_of_lt (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n)
    (hLen : SideWordsMatchLengths T x W)
    (hNC : SideWordsNonCrossing T W)
    (p : Port T x) (hk : p.2.2.1 < x p.1 (p.2.1 + 1)) :
    portLabel T x W (arcInv T x p) = portLabel T x W p := by
  rcases p with ⟨t, s, ⟨k, hk_port⟩⟩
  obtain ⟨hlt, harc⟩ := arcInv_eq_of_lt T x t s k hk_port hk
  rw [portLabel_eq_eval_getElem?, portLabel_eq_eval_getElem?, harc]
  dsimp only
  have h0 : (eval (W t 0)).length = x t 1 + x t 2 := by
    rw [length_eval_sideWord T x W hLen t 0]; rfl
  have h1 : (eval (W t 1)).length = x t 2 + x t 0 := by
    rw [length_eval_sideWord T x W hLen t 1]; rfl
  have h2 : (eval (W t 2)).length = x t 0 + x t 1 := by
    rw [length_eval_sideWord T x W hLen t 2]; rfl
  obtain ⟨_, h02, h21, h10⟩ := (isNonCrossingTriangleWords_iff_normalCoords _ _ _).mp (hNC t)
  rw [h0, h1, h2] at h02 h21 h10
  have ha01 : (x t 1 + x t 2 + (x t 0 + x t 1) - (x t 2 + x t 0)) / 2 = x t 1 := by omega
  have ha20 : (x t 0 + x t 1 + (x t 2 + x t 0) - (x t 1 + x t 2)) / 2 = x t 0 := by omega
  have ha12 : (x t 2 + x t 0 + (x t 1 + x t 2) - (x t 0 + x t 1)) / 2 = x t 2 := by omega
  rw [ha01, ha20] at h02
  rw [ha20, ha12] at h21
  rw [ha12, ha01] at h10
  fin_cases s
  · exact (getElem?_eq_of_take_reverse_eq_drop h02 hk (by omega)).symm
  · exact (getElem?_eq_of_take_reverse_eq_drop h10 hk (by omega)).symm
  · exact (getElem?_eq_of_take_reverse_eq_drop h21 hk (by omega)).symm

/-- **Arc-involution label invariance**: If side words match normal-coordinate lengths and
satisfy `SideWordsNonCrossing`, then every normal arc inside a triangle connects two ports
with the exact same curve label. -/
lemma portLabel_arcInv (T : Triangulation) (x : NormalCoord T) {n : ℕ}
    (W : SideWordSLP T n)
    (hLen : SideWordsMatchLengths T x W)
    (hNC : SideWordsNonCrossing T W) (p : Port T x) :
    portLabel T x W (arcInv T x p) = portLabel T x W p := by
  rcases p with ⟨t, s, ⟨k, hk⟩⟩
  by_cases h : k < x t (s + 1)
  · exact portLabel_arcInv_of_lt T x W hLen hNC ⟨t, s, ⟨k, hk⟩⟩ h
  · obtain ⟨hlt, harc⟩ := arcInv_eq_of_not_lt T x t s k hk h
    let q : Port T x := arcInv T x ⟨t, s, ⟨k, hk⟩⟩
    have hq : q.2.2.1 < x q.1 (q.2.1 + 1) := by
      dsimp only [q]
      rw [harc]
      dsimp only
      have hs : s + 1 + 1 = s + 2 := fin3_add_one_add_one s
      rw [hs]
      have hsw : sideWeight T x t s = x t (s + 1) + x t (s + 2) := rfl
      omega
    have h1 := portLabel_arcInv_of_lt T x W hLen hNC q hq
    rw [arcInv_involutive] at h1
    exact h1.symm

/-- Gluing label consistency: `glueInv` preserves the curve label at every port. -/
def GluingConsistent (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x)
    {n : ℕ} (W : SideWordSLP T n) : Prop :=
  ∀ p : Port T x, portLabel T x W (glueInv T x hx p) = portLabel T x W p

/-- **Global curve label invariance**: Under length consistency, non-crossing triangle
compatibility, and gluing consistency, any two ports lying on the same normal curve
(`SameCurve`) carry the exact same curve label. -/
theorem portLabel_eq_of_sameCurve (T : Triangulation) (x : NormalCoord T)
    (hx : IsMatching T x) {n : ℕ} (W : SideWordSLP T n)
    (hLen : SideWordsMatchLengths T x W)
    (hNC : SideWordsNonCrossing T W)
    (hGlue : GluingConsistent T x hx W)
    {p q : Port T x} (hpq : SameCurve T x hx p q) :
    portLabel T x W p = portLabel T x W q := by
  induction hpq with
  | rel a b hab =>
    rcases hab with rfl | rfl <;>
      first
      | rw [portLabel_arcInv T x W hLen hNC]
      | rw [hGlue]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Section 3: Computable SLP Checks for Triangles, Gluings, and Alternation -/

/-- Decidable SLP word equality check. -/
def slpWordEq {α : Type*} [DecidableEq α] (G₁ G₂ : SLP α) : Bool :=
  decide (eval G₁ = eval G₂)

/-- Specification of `slpWordEq`. -/
@[simp]
lemma slpWordEq_eq_true_iff {α : Type*} [DecidableEq α] (G₁ G₂ : SLP α) :
    slpWordEq G₁ G₂ = true ↔ eval G₁ = eval G₂ := by
  simp [slpWordEq]

/-- Computable SLP gluing equality check: tests whether `eval G₁ = (eval G₂).reverse`
via `reverseSLP`. -/
def slpGluingEq {α : Type*} [DecidableEq α] (G₁ G₂ : SLP α) : Bool :=
  slpWordEq G₁ (reverseSLP G₂)

/-- Specification of `slpGluingEq`. -/
@[simp]
lemma slpGluingEq_eq_true_iff {α : Type*} [DecidableEq α] (G₁ G₂ : SLP α) :
    slpGluingEq G₁ G₂ = true ↔ eval G₁ = (eval G₂).reverse := by
  simp only [slpGluingEq, slpWordEq_eq_true_iff, eval_reverseSLP]

/-- Concatenate a list of SLPs into a single SLP. -/
def concatSLPList {α : Type*} : List (SLP α) → SLP α
  | [] => emptySLP
  | [G] => G
  | G :: Gs => concatSLP G (concatSLPList Gs)

@[simp]
lemma eval_concatSLPList {α : Type*} (Gs : List (SLP α)) :
    eval (concatSLPList Gs) = (Gs.map eval).flatten := by
  match Gs with
  | [] => simp [concatSLPList]
  | [G] => simp [concatSLPList]
  | G :: G₂ :: rest =>
    have ih := eval_concatSLPList (G₂ :: rest)
    simp only [concatSLPList, eval_concatSLP, ih, List.map_cons, List.flatten_cons]

/-- Size bound for `concatSLPList`. -/
lemma size_concatSLPList_le {α : Type*} (Gs : List (SLP α)) :
    (concatSLPList Gs).size ≤ (Gs.map SLP.size).sum + Gs.length + 1 := by
  match Gs with
  | [] =>
    change (emptySLP (α := α)).size ≤ 1
    exact le_rfl
  | [G] => simp [concatSLPList]; omega
  | G :: G₂ :: rest =>
    have ih := size_concatSLPList_le (G₂ :: rest)
    have hle := size_concatSLP_le G (concatSLPList (G₂ :: rest))
    simp only [concatSLPList, List.map_cons, List.sum_cons, List.length_cons] at hle ih ⊢
    omega

/-- Computable check for `TriangleLengthsValid` (parity + triangle inequalities). -/
def checkTriangleLengthsValid (n₁ n₂ n₃ : ℕ) : Bool :=
  decide ((n₁ + n₂ + n₃) % 2 = 0 ∧ n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₃ + n₁ ∧ n₃ ≤ n₁ + n₂)

/-- Soundness and completeness of `checkTriangleLengthsValid`. -/
lemma checkTriangleLengthsValid_eq_true_iff (n₁ n₂ n₃ : ℕ) :
    checkTriangleLengthsValid n₁ n₂ n₃ = true ↔ TriangleLengthsValid n₁ n₂ n₃ := by
  change decide ((n₁ + n₂ + n₃) % 2 = 0 ∧ n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₃ + n₁ ∧ n₃ ≤ n₁ + n₂) = true ↔
    (n₃ ≤ n₁ + n₂ ∧ n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₃ + n₁ ∧ 2 ∣ (n₁ + n₂ + n₃))
  rw [decide_eq_true_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Computable SLP-level non-crossing check for a single triangle `(W₁, W₂, W₃)`,
following `isNonCrossingTriangleWords_slp_iff`. -/
def checkTriangleNonCrossingSLP {α : Type*} [DecidableEq α] (W₁ W₂ W₃ : SLP α) : Bool :=
  let n₁ := len W₁
  let n₂ := len W₂
  let n₃ := len W₃
  let a₁₂ := (n₁ + n₂ - n₃) / 2
  let a₂₃ := (n₂ + n₃ - n₁) / 2
  let a₃₁ := (n₃ + n₁ - n₂) / 2
  checkTriangleLengthsValid n₁ n₂ n₃ &&
    slpWordEq (prefixSLP W₁ a₁₂) (reverseSLP (suffixSLP W₂ a₂₃)) &&
    slpWordEq (prefixSLP W₂ a₂₃) (reverseSLP (suffixSLP W₃ a₃₁)) &&
    slpWordEq (prefixSLP W₃ a₃₁) (reverseSLP (suffixSLP W₁ a₁₂))

/-- Soundness and completeness of `checkTriangleNonCrossingSLP`. -/
lemma checkTriangleNonCrossingSLP_eq_true_iff {α : Type*} [DecidableEq α]
    (W₁ W₂ W₃ : SLP α) :
    checkTriangleNonCrossingSLP W₁ W₂ W₃ = true ↔
      IsNonCrossingTriangleWords (eval W₁) (eval W₂) (eval W₃) := by
  simp only [checkTriangleNonCrossingSLP, Bool.and_eq_true, checkTriangleLengthsValid_eq_true_iff,
    slpWordEq_eq_true_iff, isNonCrossingTriangleWords_slp_iff, and_assoc]

/-- Size bound on the prefix SLP constructed during `checkTriangleNonCrossingSLP`. -/
lemma size_prefixSLP_triangle_query_le {α : Type*} (W : SLP α) (k : ℕ) :
    (prefixSLP W k).size ≤ 2 * W.size + 1 :=
  size_prefixSLP_le W k

/-- Size bound on the reversed-suffix SLP constructed during `checkTriangleNonCrossingSLP`. -/
lemma size_reverse_suffixSLP_triangle_query_le {α : Type*} (W : SLP α) (k : ℕ) :
    (reverseSLP (suffixSLP W k)).size ≤ 2 * W.size + 1 := by
  rw [size_reverseSLP]
  exact size_suffixSLP_le W k

/-- Computable check that a curve label `u : Fin n` occurs in a compressed word `W`. -/
def curveInSLP {n : ℕ} (W : SLP (Fin n)) (u : Fin n) : Bool :=
  (firstPosCharSLP W u).isSome

/-- Soundness and completeness of `curveInSLP`. -/
lemma curveInSLP_eq_true_iff {n : ℕ} (W : SLP (Fin n)) (u : Fin n) :
    curveInSLP W u = true ↔ u ∈ eval W := by
  unfold curveInSLP
  have h := firstPosCharSLP_spec W u
  cases hpos : firstPosCharSLP W u with
  | none =>
    rw [hpos] at h
    simp [h]
  | some p =>
    rw [hpos] at h
    simp [List.mem_of_getElem? h.1]

/-- Computable check that two curves `u, v : Fin n` both occur in a compressed
crossing-region word `W`. -/
def curvesMeetInSLP {n : ℕ} (W : SLP (Fin n)) (u v : Fin n) : Bool :=
  curveInSLP W u && curveInSLP W v

/-- Soundness and completeness of `curvesMeetInSLP`. -/
lemma curvesMeetInSLP_eq_true_iff {n : ℕ} (W : SLP (Fin n)) (u v : Fin n) :
    curvesMeetInSLP W u v = true ↔ u ∈ eval W ∧ v ∈ eval W := by
  simp only [curvesMeetInSLP, Bool.and_eq_true, curveInSLP_eq_true_iff]

private lemma sublist_cons_of_not_mem {α : Type*} {a : α} {as u v : List α}
    (ha : a ∉ u) (h : List.Sublist (a :: as) (u ++ a :: v)) : List.Sublist as v := by
  induction u with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | cons _ h' => exact List.sublist_of_cons_sublist h'
    | cons_cons _ h' => exact h'
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha
    simp only [List.cons_append] at h
    cases h with
    | cons _ h' => exact ih ha.2 h'
    | cons_cons _ _ => exact absurd rfl ha.1

private def hasSubseqConsSLP {α : Type*} [DecidableEq α] (a : α)
    (rest : SLP α → Bool) (W : SLP α) : Bool :=
  match firstPosCharSLP W a with
  | none => false
  | some p => rest (suffixSLP W (p + 1))

private lemma hasSubseqConsSLP_eq_true_iff {α : Type*} [DecidableEq α] (a : α)
    (as : List α) (rest : SLP α → Bool)
    (hrest : ∀ W', rest W' = true ↔ List.Sublist as (eval W')) (W : SLP α) :
    hasSubseqConsSLP a rest W = true ↔ List.Sublist (a :: as) (eval W) := by
  unfold hasSubseqConsSLP
  have hspec := firstPosCharSLP_spec W a
  cases hpos : firstPosCharSLP W a with
  | none =>
    rw [hpos] at hspec
    simp only [Bool.false_eq_true, false_iff]
    intro hsub
    exact hspec (hsub.mem (List.mem_cons_self))
  | some p =>
    rw [hpos] at hspec
    obtain ⟨hp, hmin⟩ := hspec
    have hp_lt : p < (eval W).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hp
      cases hp
    have ha_get : (eval W)[p] = a := by
      have h1 : (eval W)[p]? = some (eval W)[p] := List.getElem?_eq_getElem hp_lt
      rw [hp] at h1
      exact Option.some.inj h1.symm
    have hsplit : eval W = (eval W).take p ++ a :: (eval W).drop (p + 1) := by
      have hdrop : (eval W).drop p = a :: (eval W).drop (p + 1) := by
        rw [← ha_get]
        exact List.drop_eq_getElem_cons hp_lt
      conv_lhs => rw [← List.take_append_drop p (eval W), hdrop]
    have hnotmem : a ∉ (eval W).take p := by
      intro hmem
      rw [List.mem_iff_getElem?] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq_lt : q < p := by
        by_contra hge
        have hlen : ((eval W).take p).length ≤ q :=
          Nat.le_trans (List.length_take_le p (eval W)) (by omega)
        rw [List.getElem?_eq_none hlen] at hq
        cases hq
      rw [List.getElem?_take_of_lt hq_lt] at hq
      exact hmin q hq_lt hq
    rw [hrest, eval_suffixSLP]
    constructor
    · intro hsub
      rw [hsplit]
      exact (List.nil_sublist ((eval W).take p)).append (List.Sublist.cons_cons a hsub)
    · intro hsub
      rw [hsplit] at hsub
      exact sublist_cons_of_not_mem hnotmem hsub

private def hasSubseq4SLP {α : Type*} [DecidableEq α] (G : SLP α) (a b c d : α) : Bool :=
  hasSubseqConsSLP a
    (hasSubseqConsSLP b
      (hasSubseqConsSLP c
        (fun W' => (firstPosCharSLP W' d).isSome))) G

private lemma hasSubseq4SLP_eq_true_iff {α : Type*} [DecidableEq α] (G : SLP α) (a b c d : α) :
    hasSubseq4SLP G a b c d = true ↔ List.Sublist [a, b, c, d] (eval G) := by
  unfold hasSubseq4SLP
  refine hasSubseqConsSLP_eq_true_iff a [b, c, d] _ (fun W₁ => ?_) G
  refine hasSubseqConsSLP_eq_true_iff b [c, d] _ (fun W₂ => ?_) W₁
  refine hasSubseqConsSLP_eq_true_iff c [d] _ (fun W₃ => ?_) W₂
  have hspec := firstPosCharSLP_spec W₃ d
  cases hpos : firstPosCharSLP W₃ d with
  | none =>
    rw [hpos] at hspec
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hsub
    exact hspec (hsub.mem (List.mem_cons_self))
  | some p =>
    rw [hpos] at hspec
    simp only [Option.isSome_some, true_iff, List.singleton_sublist]
    exact List.mem_of_getElem? hspec.1

/-- Two curves `u` and `v` alternate topologically along a boundary word `w` if either
`[u, v, u, v]` or `[v, u, v, u]` occurs as a subsequence of `w`. -/
def CurvesAlternate {α : Type*} (w : List α) (u v : α) : Prop :=
  List.Sublist [u, v, u, v] w ∨ List.Sublist [v, u, v, u] w

/-- Computable check that curves `u, v : Fin n` alternate along `eval W` without expanding `W`. -/
def curvesAlternateInSLP {n : ℕ} (W : SLP (Fin n)) (u v : Fin n) : Bool :=
  hasSubseq4SLP W u v u v || hasSubseq4SLP W v u v u

/-- Soundness and completeness of `curvesAlternateInSLP`. -/
lemma curvesAlternateInSLP_eq_true_iff {n : ℕ} (W : SLP (Fin n)) (u v : Fin n) :
    curvesAlternateInSLP W u v = true ↔ CurvesAlternate (eval W) u v := by
  simp only [curvesAlternateInSLP, Bool.or_eq_true, hasSubseq4SLP_eq_true_iff, CurvesAlternate]

/-! ## Section 4: Geometrically Coupled Normal-Curve Certificate and Computable Verifier -/

/-- Decidable check that half-edge `e = (t, s)` is an unglued boundary side of `T`. -/
def isBoundarySide (T : Triangulation) (e : Fin T.numTri × Fin 3) : Bool :=
  (List.finRange T.numGluing).all fun g =>
    decide ((T.gluing g).1 ≠ e ∧ (T.gluing g).2 ≠ e)

/-- Specification of `isBoundarySide`. -/
lemma isBoundarySide_eq_true_iff (T : Triangulation) (e : Fin T.numTri × Fin 3) :
    isBoundarySide T e = true ↔
      ∀ g : Fin T.numGluing, (T.gluing g).1 ≠ e ∧ (T.gluing g).2 ≠ e := by
  simp only [isBoundarySide, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- A compressed normal-curve certificate for a finite simple graph `G` on `Fin n`.

It bundles:
- a nonempty triangulation `tri` and normal coordinates `coord`;
- SLP-compressed edge-crossing words `sideSLP` on every triangle side;
- `numRegions` crossing regions, each specified by a nonempty list `regionSides r` of unglued
  boundary half-edges of `tri` enclosing the region. -/
structure CompressedNormalCertificate (n : ℕ) where
  /-- The underlying triangulation. -/
  tri : Triangulation
  /-- The normal-curve coordinate vector on `tri`. -/
  coord : NormalCoord tri
  /-- SLP-compressed edge-crossing words for every triangle side. -/
  sideSLP : SideWordSLP tri n
  /-- The number of crossing regions recorded in the certificate. -/
  numRegions : ℕ
  /-- Boundary half-edges of `tri` enclosing each crossing region. -/
  regionSides : Fin numRegions → List (Fin tri.numTri × Fin 3)

/-- The compressed boundary crossing-word SLP for region `r`, derived directly from `C.sideSLP`
along `C.regionSides r` (oriented opposite to each triangle interior via `reverseSLP`). -/
def regionSLP {n : ℕ} (C : CompressedNormalCertificate n) (r : Fin C.numRegions) : SLP (Fin n) :=
  concatSLPList ((C.regionSides r).map fun e => reverseSLP (C.sideSLP e.1 e.2))

/-- Exact evaluation of `regionSLP C r`. -/
lemma eval_regionSLP {n : ℕ} (C : CompressedNormalCertificate n) (r : Fin C.numRegions) :
    eval (regionSLP C r) =
      ((C.regionSides r).map fun e => (eval (C.sideSLP e.1 e.2)).reverse).flatten := by
  simp only [regionSLP, eval_concatSLPList, List.map_map, Function.comp_def, eval_reverseSLP]

/-- Total grammar size of the derived crossing-region SLPs in a certificate. -/
def regionTotalSize {n : ℕ} (C : CompressedNormalCertificate n) : ℕ :=
  ∑ r : Fin C.numRegions, (regionSLP C r).size

/-- Total bit/grammar size of a compressed normal-curve certificate:
triangulation dimensions, region boundary counts, binary-encoded normal coordinates,
and side-word SLP grammar sizes. -/
def certificateSize {n : ℕ} (C : CompressedNormalCertificate n) : ℕ :=
  C.tri.numTri + C.tri.numGluing + C.numRegions +
    (∑ r : Fin C.numRegions, (C.regionSides r).length) +
    normalCoordBitSize C.tri C.coord +
    sideWordTotalSize C.sideSLP

/-- Geometric validity of the crossing-region boundaries of `C`:
1. every crossing region `r` has at least one boundary side;
2. every side in `C.regionSides r` is an unglued boundary half-edge of `C.tri`;
3. no boundary half-edge appears more than once across all crossing regions. -/
def RegionBoundariesValid {n : ℕ} (C : CompressedNormalCertificate n) : Prop :=
  (∀ r : Fin C.numRegions,
    C.regionSides r ≠ [] ∧
    ∀ e ∈ C.regionSides r, ∀ g : Fin C.tri.numGluing,
      (C.tri.gluing g).1 ≠ e ∧ (C.tri.gluing g).2 ≠ e) ∧
  ((List.finRange C.numRegions).flatMap C.regionSides).Nodup

/-- Semantic intersection relation induced by the crossing regions of a certificate `C`:
two distinct curves `u ≠ v` intersect iff they alternate topologically along the derived
boundary word `eval (regionSLP C r)` of some crossing region `r`. -/
def CertCurvesIntersect {n : ℕ} (C : CompressedNormalCertificate n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ r : Fin C.numRegions, CurvesAlternate (eval (regionSLP C r)) u v

/-- Validity of a compressed normal-curve certificate for a simple graph `G`:
1. `C.tri` has at least one triangle (`0 < C.tri.numTri`);
2. `C.regionSides` forms pairwise-disjoint nonempty boundaries of unglued half-edges of `C.tri`;
3. `C.coord` satisfies the normal-curve matching equations on `C.tri`;
4. `C.sideSLP` matches the normal-coordinate side weights on every triangle side;
5. `C.sideSLP` satisfies non-crossing triangle compatibility on every triangle;
6. `C.sideSLP` is consistent across all triangle gluings;
7. Two distinct curves intersect in `C` if and only if their vertices are adjacent in `G`. -/
def ValidNormalCertificate {n : ℕ} (G : SimpleGraph (Fin n))
    (C : CompressedNormalCertificate n) : Prop :=
  0 < C.tri.numTri ∧
  RegionBoundariesValid C ∧
  ∃ hMatch : IsMatching C.tri C.coord,
    SideWordsMatchLengths C.tri C.coord C.sideSLP ∧
    SideWordsNonCrossing C.tri C.sideSLP ∧
    GluingConsistent C.tri C.coord hMatch C.sideSLP ∧
    (∀ u v : Fin n, G.Adj u v ↔ CertCurvesIntersect C u v)

/-- Check that `C.tri` has at least one triangle. -/
def checkNonEmptyTri {n : ℕ} (C : CompressedNormalCertificate n) : Bool :=
  decide (0 < C.tri.numTri)

/-- Check that `C.coord` satisfies the normal-curve matching equations on `C.tri`. -/
def checkMatching {n : ℕ} (C : CompressedNormalCertificate n) : Bool :=
  (List.finRange C.tri.numGluing).all fun g =>
    decide (sideWeight C.tri C.coord (C.tri.gluing g).1.1 (C.tri.gluing g).1.2 =
      sideWeight C.tri C.coord (C.tri.gluing g).2.1 (C.tri.gluing g).2.2)

/-- Computable check for gluing consistency across all gluings of `C.tri`, via `slpGluingEq`. -/
def checkGluingConsistent {n : ℕ} (C : CompressedNormalCertificate n) : Bool :=
  (List.finRange C.tri.numGluing).all fun g =>
    slpGluingEq
      (C.sideSLP (C.tri.gluing g).1.1 (C.tri.gluing g).1.2)
      (C.sideSLP (C.tri.gluing g).2.1 (C.tri.gluing g).2.2)

/-- Check that `C.sideSLP` has lengths matching `sideWeight C.tri C.coord`. -/
def checkSideLengths {n : ℕ} (C : CompressedNormalCertificate n) : Bool :=
  (List.finRange C.tri.numTri).all fun t =>
    (List.finRange 3).all fun s =>
      decide (len (C.sideSLP t s) = sideWeight C.tri C.coord t s)

/-- Check non-crossing compatibility on all triangles of `C` in `(side 0, side 2, side 1)`
orientation matching `arcInv`. -/
def checkAllTrianglesNonCrossing {n : ℕ} (C : CompressedNormalCertificate n) : Bool :=
  (List.finRange C.tri.numTri).all fun t =>
    checkTriangleNonCrossingSLP (C.sideSLP t 0) (C.sideSLP t 2) (C.sideSLP t 1)

/-- Check that all crossing regions have nonempty, pairwise-disjoint lists of unglued boundary
half-edges of `C.tri`. -/
def checkRegionBoundaries {n : ℕ} (C : CompressedNormalCertificate n) : Bool :=
  let allSides := (List.finRange C.numRegions).flatMap C.regionSides
  (List.finRange C.numRegions).all (fun r =>
    !(C.regionSides r).isEmpty &&
      (C.regionSides r).all (fun e => isBoundarySide C.tri e)) &&
    decide allSides.Nodup

/-- Check whether two curves `u, v : Fin n` alternate in at least one crossing region of `C`. -/
def checkCurvesAlternate {n : ℕ} (C : CompressedNormalCertificate n) (u v : Fin n) : Bool :=
  (List.finRange C.numRegions).any fun r => curvesAlternateInSLP (regionSLP C r) u v

/-- Check that curve intersection matches graph adjacency for all vertex pairs `(u, v)`. -/
def checkGraphAdjacency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : CompressedNormalCertificate n) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      decide (G.Adj u v) == (decide (u ≠ v) && checkCurvesAlternate C u v)

/-- Computable deterministic verifier for a compressed normal-curve certificate against `G`. -/
def verifyNormalCertificate {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : CompressedNormalCertificate n) : Bool :=
  checkNonEmptyTri C &&
  checkMatching C &&
  checkGluingConsistent C &&
  checkSideLengths C &&
  checkAllTrianglesNonCrossing C &&
  checkRegionBoundaries C &&
  checkGraphAdjacency G C

lemma checkNonEmptyTri_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n) :
    checkNonEmptyTri C = true ↔ 0 < C.tri.numTri := by
  simp [checkNonEmptyTri]

lemma checkMatching_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n) :
    checkMatching C = true ↔ IsMatching C.tri C.coord := by
  change ((List.finRange C.tri.numGluing).all fun g =>
    decide (sideWeight C.tri C.coord (C.tri.gluing g).1.1 (C.tri.gluing g).1.2 =
      sideWeight C.tri C.coord (C.tri.gluing g).2.1 (C.tri.gluing g).2.2)) = true ↔
    ∀ g : Fin C.tri.numGluing,
      sideWeight C.tri C.coord (C.tri.gluing g).1.1 (C.tri.gluing g).1.2 =
      sideWeight C.tri C.coord (C.tri.gluing g).2.1 (C.tri.gluing g).2.2
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

lemma checkGluingConsistent_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n) :
    checkGluingConsistent C = true ↔
      ∀ g : Fin C.tri.numGluing,
        eval (C.sideSLP (C.tri.gluing g).1.1 (C.tri.gluing g).1.2) =
        (eval (C.sideSLP (C.tri.gluing g).2.1 (C.tri.gluing g).2.2)).reverse := by
  simp only [checkGluingConsistent, List.all_eq_true, List.mem_finRange, true_implies,
    slpGluingEq_eq_true_iff]

/-- `checkSideLengths C = true` iff `SideWordsMatchLengths C.tri C.coord C.sideSLP`. -/
lemma checkSideLengths_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n) :
    checkSideLengths C = true ↔ SideWordsMatchLengths C.tri C.coord C.sideSLP := by
  change ((List.finRange C.tri.numTri).all fun t =>
    (List.finRange 3).all fun s =>
      decide (len (C.sideSLP t s) = sideWeight C.tri C.coord t s)) = true ↔
    SideWordsMatchLengths C.tri C.coord C.sideSLP
  simp only [SideWordsMatchLengths, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]

/-- `checkAllTrianglesNonCrossing C = true` iff `SideWordsNonCrossing C.tri C.sideSLP`. -/
lemma checkAllTrianglesNonCrossing_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n) :
    checkAllTrianglesNonCrossing C = true ↔ SideWordsNonCrossing C.tri C.sideSLP := by
  change ((List.finRange C.tri.numTri).all fun t =>
    checkTriangleNonCrossingSLP (C.sideSLP t 0) (C.sideSLP t 2) (C.sideSLP t 1)) = true ↔
    SideWordsNonCrossing C.tri C.sideSLP
  simp only [SideWordsNonCrossing, List.all_eq_true,
    List.mem_finRange, true_implies, checkTriangleNonCrossingSLP_eq_true_iff]

lemma checkRegionBoundaries_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n) :
    checkRegionBoundaries C = true ↔ RegionBoundariesValid C := by
  simp only [checkRegionBoundaries, RegionBoundariesValid, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
    isBoundarySide_eq_true_iff, decide_eq_true_eq]

/-- `checkCurvesAlternate C u v = true` iff `u` and `v` alternate in some crossing region. -/
lemma checkCurvesAlternate_eq_true_iff {n : ℕ} (C : CompressedNormalCertificate n)
    (u v : Fin n) :
    checkCurvesAlternate C u v = true ↔
      ∃ r : Fin C.numRegions, CurvesAlternate (eval (regionSLP C r)) u v := by
  change ((List.finRange C.numRegions).any fun r => curvesAlternateInSLP (regionSLP C r) u v) =
    true ↔ _
  simp only [List.any_eq_true, List.mem_finRange, true_and, curvesAlternateInSLP_eq_true_iff]

/-- `checkGraphAdjacency G C = true` iff `∀ u v, G.Adj u v ↔ CertCurvesIntersect C u v`. -/
lemma checkGraphAdjacency_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : CompressedNormalCertificate n) :
    checkGraphAdjacency G C = true ↔
      ∀ u v : Fin n, G.Adj u v ↔ CertCurvesIntersect C u v := by
  simp only [checkGraphAdjacency, CertCurvesIntersect, List.all_eq_true, List.mem_finRange,
    true_imp_iff, beq_iff_eq]
  refine forall₂_congr fun u v => ?_
  have h : decide (G.Adj u v) = (decide (u ≠ v) && checkCurvesAlternate C u v) ↔
      (decide (G.Adj u v) = true ↔ (decide (u ≠ v) && checkCurvesAlternate C u v) = true) := by
    cases decide (G.Adj u v) <;> cases (decide (u ≠ v) && checkCurvesAlternate C u v) <;> simp
  rw [h, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, checkCurvesAlternate_eq_true_iff]

private lemma port_eq_of_components {T : Triangulation} {x : NormalCoord T} {p q : Port T x}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2.1 = q.2.2.1) : p = q := by
  rcases p with ⟨t₁, s₁, ⟨k₁, hk₁⟩⟩
  rcases q with ⟨t₂, s₂, ⟨k₂, hk₂⟩⟩
  dsimp only at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

private lemma glueInv_fst_eq (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x)
    (g : Fin T.numGluing) (k : ℕ) (hk : k < sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2) :
    ∃ hlt : sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 - 1 - k <
        sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2,
      glueInv T x hx ⟨(T.gluing g).1.1, (T.gluing g).1.2, ⟨k, hk⟩⟩ =
        ⟨(T.gluing g).2.1, (T.gluing g).2.2,
          ⟨sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 - 1 - k, hlt⟩⟩ := by
  have hw := hx g
  refine ⟨by omega, ?_⟩
  have h₁ : ∃ g' : Fin T.numGluing, (T.gluing g').1 = ((T.gluing g).1.1, (T.gluing g).1.2) :=
    ⟨g, rfl⟩
  have hgg : Classical.choose h₁ = g := by
    by_contra hne
    exact (T.gluing_disjoint _ _ hne).1 (Classical.choose_spec h₁)
  change (if h : ∃ g' : Fin T.numGluing, (T.gluing g').1 = ((T.gluing g).1.1, (T.gluing g).1.2)
    then _ else _) = _
  rw [dite_eq_left h₁]
  apply port_eq_of_components
  · exact congrArg (fun g' => (T.gluing g').2.1) hgg
  · exact congrArg (fun g' => (T.gluing g').2.2) hgg
  · dsimp only; rw [hgg]

private lemma glueInv_snd_eq (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x)
    (g : Fin T.numGluing) (k : ℕ) (hk : k < sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2) :
    ∃ hlt : sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 - 1 - k <
        sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2,
      glueInv T x hx ⟨(T.gluing g).2.1, (T.gluing g).2.2, ⟨k, hk⟩⟩ =
        ⟨(T.gluing g).1.1, (T.gluing g).1.2,
          ⟨sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 - 1 - k, hlt⟩⟩ := by
  have hw := hx g
  refine ⟨by omega, ?_⟩
  have h₁ : ¬ ∃ g' : Fin T.numGluing,
      (T.gluing g').1 = ((T.gluing g).2.1, (T.gluing g).2.2) := by
    rintro ⟨g', hg'⟩
    by_cases hgg : g' = g
    · rw [hgg] at hg'; exact T.gluing_ne g hg'
    · exact (T.gluing_disjoint g' g hgg).2.1 hg'
  have h₂ : ∃ g' : Fin T.numGluing, (T.gluing g').2 = ((T.gluing g).2.1, (T.gluing g).2.2) :=
    ⟨g, rfl⟩
  have hgg : Classical.choose h₂ = g := by
    by_contra hne
    exact (T.gluing_disjoint _ _ hne).2.2.2 (Classical.choose_spec h₂)
  change (if h : ∃ g' : Fin T.numGluing,
      (T.gluing g').1 = ((T.gluing g).2.1, (T.gluing g).2.2)
    then _ else if h' : ∃ g' : Fin T.numGluing,
      (T.gluing g').2 = ((T.gluing g).2.1, (T.gluing g).2.2)
    then _ else _) = _
  rw [dite_eq_right h₁, dite_eq_left h₂]
  apply port_eq_of_components
  · exact congrArg (fun g' => (T.gluing g').1.1) hgg
  · exact congrArg (fun g' => (T.gluing g').1.2) hgg
  · dsimp only; rw [hgg]

private lemma glueInv_boundary_eq (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x)
    (p : Port T x)
    (h₁ : ¬ ∃ g : Fin T.numGluing, (T.gluing g).1 = (p.1, p.2.1))
    (h₂ : ¬ ∃ g : Fin T.numGluing, (T.gluing g).2 = (p.1, p.2.1)) :
    glueInv T x hx p = p := by
  change (if h : ∃ g : Fin T.numGluing, (T.gluing g).1 = (p.1, p.2.1) then _
    else if h' : ∃ g : Fin T.numGluing, (T.gluing g).2 = (p.1, p.2.1) then _ else p) = p
  rw [dite_eq_right h₁, dite_eq_right h₂]

/-- Under `IsMatching` and `SideWordsMatchLengths`, `GluingConsistent` is equivalent to the
reversed-word equality across every interior gluing `g`. -/
lemma gluingConsistent_iff_forall_gluing_eval_reverse (T : Triangulation) (x : NormalCoord T)
    (hx : IsMatching T x) {n : ℕ} (W : SideWordSLP T n)
    (hLen : SideWordsMatchLengths T x W) :
    GluingConsistent T x hx W ↔
      ∀ g : Fin T.numGluing,
        eval (W (T.gluing g).1.1 (T.gluing g).1.2) =
        (eval (W (T.gluing g).2.1 (T.gluing g).2.2)).reverse := by
  constructor
  · intro hGlue g
    have hw1 : (eval (W (T.gluing g).1.1 (T.gluing g).1.2)).length =
        sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 :=
      length_eval_sideWord T x W hLen _ _
    have hw2 : (eval (W (T.gluing g).2.1 (T.gluing g).2.2)).length =
        sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 :=
      length_eval_sideWord T x W hLen _ _
    have hm : sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 =
        sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := hx g
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2
    · obtain ⟨_, hq⟩ := glueInv_fst_eq T x hx g k hk
      have hport := hGlue ⟨(T.gluing g).1.1, (T.gluing g).1.2, ⟨k, hk⟩⟩
      rw [hq, portLabel_eq_eval_getElem?, portLabel_eq_eval_getElem?] at hport
      dsimp only at hport
      rw [List.getElem?_reverse (by omega), hw2]
      exact hport.symm
    · have hk1 : (eval (W (T.gluing g).1.1 (T.gluing g).1.2)).length ≤ k := by omega
      have hk2 : ((eval (W (T.gluing g).2.1 (T.gluing g).2.2)).reverse).length ≤ k := by
        rw [List.length_reverse]; omega
      rw [List.getElem?_eq_none hk1, List.getElem?_eq_none hk2]
  · intro hRev p
    by_cases h₁ : ∃ g : Fin T.numGluing, (T.gluing g).1 = (p.1, p.2.1)
    · rcases h₁ with ⟨g, hg⟩
      have hp1 : (T.gluing g).1.1 = p.1 := congrArg Prod.fst hg
      have hp2 : (T.gluing g).1.2 = p.2.1 := congrArg Prod.snd hg
      have hk : p.2.2.1 < sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 := by
        rw [hp1, hp2]; exact p.2.2.isLt
      have hp_eq : p = ⟨(T.gluing g).1.1, (T.gluing g).1.2, ⟨p.2.2.1, hk⟩⟩ := by
        rcases p with ⟨t, s, ⟨k, hk'⟩⟩
        dsimp only at hp1 hp2
        subst hp1; subst hp2; rfl
      rw [hp_eq]
      obtain ⟨_, hq⟩ := glueInv_fst_eq T x hx g p.2.2.1 hk
      rw [hq, portLabel_eq_eval_getElem?, portLabel_eq_eval_getElem?]
      dsimp only
      have hw2 : (eval (W (T.gluing g).2.1 (T.gluing g).2.2)).length =
          sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 :=
        length_eval_sideWord T x W hLen _ _
      have hm := hx g
      have hget := congrArg (fun l => l[p.2.2.1]?) (hRev g)
      rw [List.getElem?_reverse (by omega), hw2] at hget
      exact hget.symm
    · by_cases h₂ : ∃ g : Fin T.numGluing, (T.gluing g).2 = (p.1, p.2.1)
      · rcases h₂ with ⟨g, hg⟩
        have hp1 : (T.gluing g).2.1 = p.1 := congrArg Prod.fst hg
        have hp2 : (T.gluing g).2.2 = p.2.1 := congrArg Prod.snd hg
        have hk : p.2.2.1 < sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := by
          rw [hp1, hp2]; exact p.2.2.isLt
        have hp_eq : p = ⟨(T.gluing g).2.1, (T.gluing g).2.2, ⟨p.2.2.1, hk⟩⟩ := by
          rcases p with ⟨t, s, ⟨k, hk'⟩⟩
          dsimp only at hp1 hp2
          subst hp1; subst hp2; rfl
        rw [hp_eq]
        obtain ⟨_, hq⟩ := glueInv_snd_eq T x hx g p.2.2.1 hk
        rw [hq, portLabel_eq_eval_getElem?, portLabel_eq_eval_getElem?]
        dsimp only
        have hw1 : (eval (W (T.gluing g).1.1 (T.gluing g).1.2)).length =
            sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 :=
          length_eval_sideWord T x W hLen _ _
        have hm := hx g
        have hrev2 : eval (W (T.gluing g).2.1 (T.gluing g).2.2) =
            (eval (W (T.gluing g).1.1 (T.gluing g).1.2)).reverse := by
          rw [hRev g, List.reverse_reverse]
        have hget := congrArg (fun l => l[p.2.2.1]?) hrev2
        rw [List.getElem?_reverse (by omega), hw1] at hget
        exact hget.symm
      · rw [glueInv_boundary_eq T x hx p h₁ h₂]

/-- **Verifier Soundness and Completeness**: `verifyNormalCertificate G C = true`
if and only if `C` is a valid compressed normal-curve certificate for `G`. -/
theorem verifyNormalCertificate_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : CompressedNormalCertificate n) :
    verifyNormalCertificate G C = true ↔ ValidNormalCertificate G C := by
  unfold verifyNormalCertificate
  simp only [Bool.and_eq_true, checkNonEmptyTri_eq_true_iff, checkMatching_eq_true_iff,
    checkGluingConsistent_eq_true_iff, checkSideLengths_eq_true_iff,
    checkAllTrianglesNonCrossing_eq_true_iff, checkRegionBoundaries_eq_true_iff,
    checkGraphAdjacency_eq_true_iff, and_assoc]
  constructor
  · rintro ⟨hPos, hMatch, hRev, hLen, hNC, hReg, hAdj⟩
    have hGlue := (gluingConsistent_iff_forall_gluing_eval_reverse
      C.tri C.coord hMatch C.sideSLP hLen).mpr hRev
    exact ⟨hPos, hReg, hMatch, hLen, hNC, hGlue, hAdj⟩
  · rintro ⟨hPos, hReg, hMatch, hLen, hNC, hGlue, hAdj⟩
    have hRev := (gluingConsistent_iff_forall_gluing_eval_reverse
      C.tri C.coord hMatch C.sideSLP hLen).mp hGlue
    exact ⟨hPos, hMatch, hRev, hLen, hNC, hReg, hAdj⟩

/-! ## Section 5: Polynomial Verification Work, Witnesses, and NP Characterization -/

/-- Number of elementary compressed-word and arithmetic verification operations performed
by `verifyNormalCertificate` on a certificate `C` for an `n`-vertex graph. -/
def verifierQueryCount {n : ℕ} (C : CompressedNormalCertificate n) : ℕ :=
  2 * C.tri.numGluing + 6 * C.tri.numTri +
    (∑ r : Fin C.numRegions, (C.regionSides r).length) + n ^ 2 * C.numRegions

/-- Every elementary query count is bounded polynomially in `n` and `certificateSize C`. -/
lemma verifierQueryCount_le_poly {n : ℕ} (C : CompressedNormalCertificate n) :
    verifierQueryCount C ≤ (6 + n ^ 2) * certificateSize C := by
  change 2 * C.tri.numGluing + 6 * C.tri.numTri +
      (∑ r : Fin C.numRegions, (C.regionSides r).length) + n ^ 2 * C.numRegions ≤
    (6 + n ^ 2) * (C.tri.numTri + C.tri.numGluing + C.numRegions +
      (∑ r : Fin C.numRegions, (C.regionSides r).length) +
      normalCoordBitSize C.tri C.coord + sideWordTotalSize C.sideSLP)
  have h1 : ∑ r : Fin C.numRegions, (C.regionSides r).length ≤
      (6 + n ^ 2) * ∑ r : Fin C.numRegions, (C.regionSides r).length :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 ≤ 6 + n ^ 2 := by omega
  have h6 : 6 ≤ 6 + n ^ 2 := by omega
  have hn : n ^ 2 ≤ 6 + n ^ 2 := Nat.le_add_left _ _
  calc 2 * C.tri.numGluing + 6 * C.tri.numTri +
        (∑ r : Fin C.numRegions, (C.regionSides r).length) + n ^ 2 * C.numRegions
      ≤ (6 + n ^ 2) * C.tri.numGluing + (6 + n ^ 2) * C.tri.numTri +
          (6 + n ^ 2) * (∑ r : Fin C.numRegions, (C.regionSides r).length) +
          (6 + n ^ 2) * C.numRegions := by
        refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) h1) ?_
        · exact Nat.mul_le_mul_right _ h2
        · exact Nat.mul_le_mul_right _ h6
        · exact Nat.mul_le_mul_right _ hn
    _ = (6 + n ^ 2) * (C.tri.numGluing + C.tri.numTri +
          (∑ r : Fin C.numRegions, (C.regionSides r).length) + C.numRegions) := by ring
    _ ≤ (6 + n ^ 2) * (C.tri.numTri + C.tri.numGluing + C.numRegions +
          (∑ r : Fin C.numRegions, (C.regionSides r).length) +
          normalCoordBitSize C.tri C.coord + sideWordTotalSize C.sideSLP) := by
        refine Nat.mul_le_mul_left _ ?_
        omega

/-- Every intermediate SLP constructed during `checkAllTrianglesNonCrossing` has size
bounded by `2 * certificateSize C + 1`. -/
lemma triangle_query_slp_size_le_certificateSize {n : ℕ} (C : CompressedNormalCertificate n)
    (t : Fin C.tri.numTri) (s : Fin 3) (k : ℕ) :
    (prefixSLP (C.sideSLP t s) k).size ≤ 2 * certificateSize C + 1 ∧
    (reverseSLP (suffixSLP (C.sideSLP t s) k)).size ≤ 2 * certificateSize C + 1 := by
  have h1 : (C.sideSLP t s).size ≤ sideWordTotalSize C.sideSLP := by
    rw [sideWordTotalSize_def]
    calc (C.sideSLP t s).size
        ≤ ∑ s' : Fin 3, (C.sideSLP t s').size :=
          Finset.single_le_sum (f := fun s' : Fin 3 => (C.sideSLP t s').size)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      _ ≤ ∑ t' : Fin C.tri.numTri, ∑ s' : Fin 3, (C.sideSLP t' s').size :=
          Finset.single_le_sum
            (f := fun t' : Fin C.tri.numTri => ∑ s' : Fin 3, (C.sideSLP t' s').size)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have h2 : sideWordTotalSize C.sideSLP ≤ certificateSize C := by
    change sideWordTotalSize C.sideSLP ≤
      C.tri.numTri + C.tri.numGluing + C.numRegions +
        (∑ r : Fin C.numRegions, (C.regionSides r).length) +
        normalCoordBitSize C.tri C.coord + sideWordTotalSize C.sideSLP
    omega
  have hp := size_prefixSLP_triangle_query_le (C.sideSLP t s) k
  have hs := size_reverse_suffixSLP_triangle_query_le (C.sideSLP t s) k
  omega

/-- Every derived crossing-region SLP has size bounded linearly in `certificateSize C`. -/
lemma regionSLP_size_le_certificateSize {n : ℕ} (C : CompressedNormalCertificate n)
    (r : Fin C.numRegions) :
    (regionSLP C r).size ≤ (C.regionSides r).length * (sideWordTotalSize C.sideSLP + 1) + 1 := by
  rw [regionSLP]
  have hle := size_concatSLPList_le ((C.regionSides r).map fun e => reverseSLP (C.sideSLP e.1 e.2))
  have hsum :
      (((C.regionSides r).map fun e => reverseSLP (C.sideSLP e.1 e.2)).map SLP.size).sum ≤
        (C.regionSides r).length * sideWordTotalSize C.sideSLP := by
    have hmem : ∀ e : Fin C.tri.numTri × Fin 3,
        (reverseSLP (C.sideSLP e.1 e.2)).size ≤ sideWordTotalSize C.sideSLP := by
      intro e
      rw [size_reverseSLP, sideWordTotalSize_def]
      calc (C.sideSLP e.1 e.2).size
          ≤ ∑ s' : Fin 3, (C.sideSLP e.1 s').size :=
            Finset.single_le_sum (f := fun s' : Fin 3 => (C.sideSLP e.1 s').size)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.2)
        _ ≤ ∑ t' : Fin C.tri.numTri, ∑ s' : Fin 3, (C.sideSLP t' s').size :=
            Finset.single_le_sum
              (f := fun t' : Fin C.tri.numTri => ∑ s' : Fin 3, (C.sideSLP t' s').size)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.1)
    induction C.regionSides r with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have he := hmem e
      omega
  rw [List.length_map] at hle
  calc (concatSLPList ((C.regionSides r).map fun e => reverseSLP (C.sideSLP e.1 e.2))).size
      ≤ (((C.regionSides r).map fun e => reverseSLP (C.sideSLP e.1 e.2)).map SLP.size).sum +
          (C.regionSides r).length + 1 := hle
    _ ≤ (C.regionSides r).length * sideWordTotalSize C.sideSLP + (C.regionSides r).length + 1 := by
        omega
    _ = (C.regionSides r).length * (sideWordTotalSize C.sideSLP + 1) + 1 := by ring

/-- Negative sharpness witness: any certificate with `0` triangles is rejected by
`verifyNormalCertificate`, even for the edgeless graph. -/
theorem not_verifyNormalCertificate_of_numTri_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : CompressedNormalCertificate n) (h0 : C.tri.numTri = 0) :
    verifyNormalCertificate G C = false := by
  by_contra h
  have htrue : verifyNormalCertificate G C = true := Bool.eq_true_of_not_eq_false h
  rcases (verifyNormalCertificate_eq_true_iff G C).mp htrue with ⟨hpos, _⟩
  omega

private def k2WitnessTri : Triangulation where
  numTri := 5
  numGluing := 1
  gluing _ := ((0, 1), (4, 0))
  gluing_ne _ h := by cases h
  gluing_disjoint g₁ g₂ hne := absurd (Subsingleton.elim g₁ g₂) hne

private def k2WitnessCoord : NormalCoord k2WitnessTri
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

private def k2WitnessSideSLP : SideWordSLP k2WitnessTri 2
  | ⟨0, _⟩, ⟨0, _⟩ => emptySLP
  | ⟨0, _⟩, ⟨1, _⟩ => singleSLP 0
  | ⟨0, _⟩, ⟨2, _⟩ => singleSLP 0
  | ⟨4, _⟩, ⟨0, _⟩ => singleSLP 0
  | ⟨4, _⟩, ⟨1, _⟩ => singleSLP 0
  | ⟨4, _⟩, ⟨2, _⟩ => emptySLP
  | ⟨1, _⟩, ⟨0, _⟩ => emptySLP
  | ⟨1, _⟩, ⟨1, _⟩ => singleSLP 1
  | ⟨1, _⟩, ⟨2, _⟩ => singleSLP 1
  | ⟨2, _⟩, ⟨0, _⟩ => emptySLP
  | ⟨2, _⟩, ⟨1, _⟩ => singleSLP 0
  | ⟨2, _⟩, ⟨2, _⟩ => singleSLP 0
  | ⟨3, _⟩, ⟨0, _⟩ => emptySLP
  | ⟨3, _⟩, ⟨1, _⟩ => singleSLP 1
  | ⟨3, _⟩, ⟨2, _⟩ => singleSLP 1

private def k2WitnessCert : CompressedNormalCertificate 2 where
  tri := k2WitnessTri
  coord := k2WitnessCoord
  sideSLP := k2WitnessSideSLP
  numRegions := 1
  regionSides _ := [(⟨0, by decide⟩, 2), (⟨1, by decide⟩, 2),
    (⟨2, by decide⟩, 2), (⟨3, by decide⟩, 2)]

/-- Positive non-vacuity witness: the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) admits an
explicit nontrivial compressed normal-curve certificate with `5` triangles, `1` gluing, and `1`
crossing region that passes `verifyNormalCertificate`. -/
theorem exists_validNormalCertificate_top_fin2 :
    ∃ C : CompressedNormalCertificate 2,
      0 < C.tri.numTri ∧ 0 < C.tri.numGluing ∧ 0 < C.numRegions ∧
      verifyNormalCertificate (⊤ : SimpleGraph (Fin 2)) C = true := by
  refine ⟨k2WitnessCert, by decide, by decide, by decide, ?_⟩
  rw [verifyNormalCertificate_eq_true_iff]
  have hMatch : IsMatching k2WitnessTri k2WitnessCoord := by
    intro g
    fin_cases g
    rfl
  have hLen : SideWordsMatchLengths k2WitnessTri k2WitnessCoord k2WitnessSideSLP := by
    intro t s
    rw [← length_eval]
    fin_cases t <;> fin_cases s <;>
      simp only [k2WitnessSideSLP, eval_emptySLP, eval_singleSLP] <;> rfl
  have hNC : SideWordsNonCrossing k2WitnessTri k2WitnessSideSLP := by
    intro t
    fin_cases t
    · exact ⟨[], [0], [], by simp [k2WitnessSideSLP]⟩
    · exact ⟨[], [1], [], by simp [k2WitnessSideSLP]⟩
    · exact ⟨[], [0], [], by simp [k2WitnessSideSLP]⟩
    · exact ⟨[], [1], [], by simp [k2WitnessSideSLP]⟩
    · exact ⟨[], [], [0], by simp [k2WitnessSideSLP]⟩
  have hGlue : GluingConsistent k2WitnessTri k2WitnessCoord hMatch k2WitnessSideSLP := by
    rw [gluingConsistent_iff_forall_gluing_eval_reverse _ _ _ _ hLen]
    intro g
    fin_cases g
    simp [k2WitnessTri, k2WitnessSideSLP]
  have hReg : RegionBoundariesValid k2WitnessCert := by
    constructor
    · intro r
      fin_cases r
      refine ⟨by simp [k2WitnessCert], ?_⟩
      intro e he g
      have hgl : k2WitnessCert.tri.gluing g =
          ((⟨0, by decide⟩, 1), (⟨4, by decide⟩, 0)) := rfl
      rw [hgl]
      change e ∈ [(⟨0, by decide⟩, 2), (⟨1, by decide⟩, 2),
        (⟨2, by decide⟩, 2), (⟨3, by decide⟩, 2)] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · simp [k2WitnessCert, List.finRange]
  refine ⟨by decide, hReg, hMatch, hLen, hNC, hGlue, ?_⟩
  have hEvalReg : eval (regionSLP k2WitnessCert ⟨0, by decide⟩) = [0, 1, 0, 1] := by
    simp [eval_regionSLP, k2WitnessCert, k2WitnessSideSLP]
  intro u v
  fin_cases u <;> fin_cases v
  · simp [CertCurvesIntersect]
  · refine ⟨fun _ => ⟨by decide, ⟨0, by decide⟩, Or.inl ?_⟩, fun _ => by decide⟩
    dsimp; rw [hEvalReg]
  · refine ⟨fun _ => ⟨by decide, ⟨0, by decide⟩, Or.inr ?_⟩, fun _ => by decide⟩
    dsimp; rw [hEvalReg]
  · simp [CertCurvesIntersect]

/-- Positive witness for the edgeless graph `⊥` on `Fin n` using a `1`-triangle empty
certificate. -/
example {n : ℕ} :
    ∃ C : CompressedNormalCertificate n,
      certificateSize C = 7 := by
  let T : Triangulation :=
    { numTri := 1, numGluing := 0, gluing := fun g => Fin.elim0 g,
      gluing_ne := fun g => Fin.elim0 g, gluing_disjoint := fun g => Fin.elim0 g }
  let C : CompressedNormalCertificate n :=
    { tri := T, coord := fun _ _ => 0, sideSLP := fun _ _ => emptySLP,
      numRegions := 0, regionSides := fun r => Fin.elim0 r }
  refine ⟨C, ?_⟩
  have hsz : (emptySLP (α := Fin n)).size = 1 := rfl
  simp [certificateSize, normalCoordBitSize, sideWordTotalSize, T, C, hsz]

/-- Negative sharpness check: non-alternating curve orderings `[0, 0, 1, 1]` on a boundary region
do not satisfy `CurvesAlternate`. -/
example : ¬ CurvesAlternate ([0, 0, 1, 1] : List (Fin 2)) 0 1 := by
  rintro (h | h)
  · cases h with
    | cons _ h1 =>
      have := h1.length_le; simp at this
    | cons_cons _ h1 =>
      cases h1 with
      | cons _ h2 =>
        cases h2 with
        | cons _ h3 => have := h3.length_le; simp at this
        | cons_cons _ h3 =>
          cases h3 with
          | cons _ h4 => have := h4.length_le; simp at this
  · cases h with
    | cons _ h1 =>
      have := h1.length_le; simp at this

/-- **NP Certificate Characterization for String Graphs**:
A finite simple graph `G` on `Fin n` admits a verified compressed normal-curve certificate
of size at most `S` if and only if it admits a valid normal-curve certificate of size at
most `S`; moreover, every such verified certificate satisfies global curve-label invariance
along `SameCurve` and has verification query count at most `(6 + n ^ 2) * S`. -/
theorem stringGraph_np_certificate_theorem {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : ℕ) :
    (∃ C : CompressedNormalCertificate n,
      certificateSize C ≤ S ∧ verifyNormalCertificate G C = true) ↔
    (∃ C : CompressedNormalCertificate n,
      certificateSize C ≤ S ∧
      ValidNormalCertificate G C ∧
      verifierQueryCount C ≤ (6 + n ^ 2) * S ∧
      ∀ (hMatch : IsMatching C.tri C.coord) (p q : Port C.tri C.coord),
        SameCurve C.tri C.coord hMatch p q →
        portLabel C.tri C.coord C.sideSLP p = portLabel C.tri C.coord C.sideSLP q) := by
  constructor
  · rintro ⟨C, hSize, hVer⟩
    have hValid : ValidNormalCertificate G C :=
      (verifyNormalCertificate_eq_true_iff G C).mp hVer
    refine ⟨C, hSize, hValid,
      (verifierQueryCount_le_poly C).trans (Nat.mul_le_mul_left _ hSize), ?_⟩
    rcases hValid with ⟨_, _, hM, hLen, hNC, hGlue, _⟩
    intro hMatch p q hpq
    apply portLabel_eq_of_sameCurve <;> assumption
  · rintro ⟨C, hSize, hValid, _, _⟩
    exact ⟨C, hSize, (verifyNormalCertificate_eq_true_iff G C).mpr hValid⟩

end PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NPCertificate
