module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
public import PaperLib.Computability.KolmogorovComplexity.OraclePrefixBounds

import PaperLib.Computability.KolmogorovComplexity.PrefixCode

/-!
# Point Kolmogorov Complexity, Dyadic Grid Equivalence, and Geometric Complexity Bounds

Relativized Kolmogorov complexity for points in `EuclideanSpace ℝ (Fin d)` built on
`Computability.oraclePrefixComplexityCond` and `Computability.oraclePrefixComplexity`:
canonical Euclidean embeddings (`ratVecToEuclidean`, `realToEuclid1`, `pairEuclidean`), rational
vector encodings (`encodeRat`/`decodeRat`, `encodeRatVecBits`/`decodeRatVecBits`), shifted dyadic
approximations (`dyadicShift`, `dyadicApprox`), point complexities (`oraclePointComplexity`,
`oraclePointComplexityGivenRat`, `oraclePointComplexityCond`, `oraclePointComplexityCondEq`),
canonical point oracle (`pointOracle`), dyadic grid equivalence, dimension upper bounds, and
geometric/arithmetic bounds for affine combinations $x + t z$ and dyadic reals.
-/

public section

namespace Computability

open Encodable Denumerable InformationTheory

section EmbeddingsAndEncodings

/-- Canonical embedding of `q : Fin d → ℚ` into `EuclideanSpace ℝ (Fin d)`. -/
def ratVecToEuclidean {d : ℕ} (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (q i : ℝ)
/-- Definitional equality unfolding `Computability.ratVecToEuclidean`. -/
lemma ratVecToEuclidean_def {d : ℕ} (q : Fin d → ℚ) :
    ratVecToEuclidean q = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (q i : ℝ) := by rfl
/-- Coordinate evaluation of `Computability.ratVecToEuclidean`. -/
@[simp] lemma ratVecToEuclidean_apply {d : ℕ} (q : Fin d → ℚ) (i : Fin d) :
    ratVecToEuclidean q i = (q i : ℝ) := by rfl

/-- Canonical embedding of a real scalar `t : ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def realToEuclid1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t
/-- Definitional equality unfolding `Computability.realToEuclid1`. -/
lemma realToEuclid1_def (t : ℝ) :
    realToEuclid1 t = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t := by rfl
/-- Coordinate evaluation of `Computability.realToEuclid1`. -/
@[simp] lemma realToEuclid1_apply (t : ℝ) (i : Fin 1) : realToEuclid1 t i = t := by rfl
/-- Norm of `Computability.realToEuclid1 t` equals `|t|`. -/
@[simp] lemma norm_realToEuclid1 (t : ℝ) : ‖realToEuclid1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
/-- Distance between `Computability.realToEuclid1 a` and `Computability.realToEuclid1 b`. -/
@[simp] lemma dist_realToEuclid1 (a b : ℝ) :
    dist (realToEuclid1 a) (realToEuclid1 b) = |a - b| := by
  rw [dist_eq_norm, show realToEuclid1 a - realToEuclid1 b = realToEuclid1 (a - b) by ext i; simp,
    norm_realToEuclid1]
/-- Distance between `Computability.realToEuclid1 t` and a rational 1-vector equals `|t - q 0|`. -/
@[simp] lemma dist_realToEuclid1_ratVecToEuclidean (t : ℝ) (q : Fin 1 → ℚ) :
    dist (realToEuclid1 t) (ratVecToEuclidean q) = |t - (q 0 : ℝ)| := by
  rw [show ratVecToEuclidean q = realToEuclid1 (q 0 : ℝ) by ext i; rw [Fin.eq_zero i]; simp,
    dist_realToEuclid1]

private def ratToTriple (q : ℚ) : Bool × ℕ × ℕ := (decide (q.num < 0), q.num.natAbs, q.den)
private def signedToInt (s : Bool) (a : ℕ) : ℤ := if s then -(a : ℤ) else (a : ℤ)
private lemma signedToInt_ratToTriple (q : ℚ) :
    signedToInt (ratToTriple q).1 (ratToTriple q).2.1 = q.num := by
  simp only [signedToInt, ratToTriple, decide_eq_true_eq]; split_ifs <;> omega

/-- Canonical binary encoding of `q : ℚ` via `(decide (q.num < 0), q.num.natAbs, q.den)`. -/
def encodeRat (q : ℚ) : List Bool := natAsString (encode (ratToTriple q))
/-- Definitional equality unfolding `Computability.encodeRat`. -/
lemma encodeRat_def (q : ℚ) :
    encodeRat q = natAsString (encode (decide (q.num < 0), q.num.natAbs, q.den)) := by rfl
/-- Partial inverse decoding `List Bool` into `Option ℚ`. -/
def decodeRat (s : List Bool) : Option ℚ :=
  (decode (α := Bool × ℕ × ℕ) s.length).bind fun t ↦
    if t.2.2 = 0 then none else some (Rat.divInt (if t.1 then -(t.2.1 : ℤ) else (t.2.1 : ℤ)) t.2.2)
/-- Definitional equality unfolding `Computability.decodeRat`. -/
lemma decodeRat_def (s : List Bool) :
    decodeRat s = (decode (α := Bool × ℕ × ℕ) s.length).bind fun t ↦
      if t.2.2 = 0 then none
      else some (Rat.divInt (if t.1 then -(t.2.1 : ℤ) else (t.2.1 : ℤ)) t.2.2) := by rfl
/-- `Computability.decodeRat` is a left inverse to `Computability.encodeRat`. -/
@[simp] lemma decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = some q := by
  simp only [decodeRat, encodeRat, length_natAsString, encodek, Option.bind_some]
  have hden : (ratToTriple q).2.2 ≠ 0 := q.den_nz
  simp only [hden, ↓reduceIte]; congr 1
  change Rat.divInt (signedToInt (ratToTriple q).1 (ratToTriple q).2.1) q.den = q
  rw [signedToInt_ratToTriple, Rat.num_divInt_den]
/-- `Computability.encodeRat` is injective on `ℚ`. -/
lemma encodeRat_injective : Function.Injective encodeRat := fun _ _ h ↦ by
  simpa using congr_arg decodeRat h

/-- Canonical binary encoding of `q : Fin d → ℚ`. -/
def encodeRatVecBits {d : ℕ} (q : Fin d → ℚ) : List Bool :=
  natAsString (encode (List.ofFn fun i : Fin d ↦ ratToTriple (q i)))
/-- Definitional equality unfolding `Computability.encodeRatVecBits`. -/
lemma encodeRatVecBits_def {d : ℕ} (q : Fin d → ℚ) :
    encodeRatVecBits q = natAsString (encode (List.ofFn fun i : Fin d ↦
      (decide ((q i).num < 0), (q i).num.natAbs, (q i).den))) := by rfl
/-- Partial inverse decoding `List Bool` into `Option (Fin d → ℚ)`. -/
def decodeRatVecBits (d : ℕ) (s : List Bool) : Option (Fin d → ℚ) :=
  (decode (α := List (Bool × ℕ × ℕ)) s.length).bind fun L ↦
    if h : L.length = d then
      if ∀ i : Fin d, (L[i.1]'(h ▸ i.2)).2.2 ≠ 0 then
        some fun i : Fin d ↦ let t := L[i.1]'(h ▸ i.2)
          Rat.divInt (if t.1 then -(t.2.1 : ℤ) else (t.2.1 : ℤ)) t.2.2
      else none
    else none
/-- Definitional equality unfolding `Computability.decodeRatVecBits`. -/
lemma decodeRatVecBits_def (d : ℕ) (s : List Bool) :
    decodeRatVecBits d s = (decode (α := List (Bool × ℕ × ℕ)) s.length).bind fun L ↦
      if h : L.length = d then
        if ∀ i : Fin d, (L[i.1]'(h ▸ i.2)).2.2 ≠ 0 then
          some fun i : Fin d ↦ let t := L[i.1]'(h ▸ i.2)
            Rat.divInt (if t.1 then -(t.2.1 : ℤ) else (t.2.1 : ℤ)) t.2.2
        else none
      else none := by rfl
/-- `Computability.decodeRatVecBits d` is a left inverse to `Computability.encodeRatVecBits`. -/
@[simp] lemma decodeRatVecBits_encodeRatVecBits {d : ℕ} (q : Fin d → ℚ) :
    decodeRatVecBits d (encodeRatVecBits q) = some q := by
  simp only [decodeRatVecBits, encodeRatVecBits, length_natAsString, encodek, Option.bind_some]
  split_ifs with hlen hden
  · congr 1; funext i
    simp only [List.getElem_ofFn, Fin.eta]
    change Rat.divInt (signedToInt (ratToTriple (q i)).1 (ratToTriple (q i)).2.1) (q i).den = q i
    rw [signedToInt_ratToTriple, Rat.num_divInt_den]
  · exfalso; exact hden fun i ↦ by simp [ratToTriple]
  · exact (hlen (by simp)).elim
/-- `Computability.encodeRatVecBits` is injective on `Fin d → ℚ`. -/
lemma encodeRatVecBits_injective {d : ℕ} : Function.Injective (encodeRatVecBits (d := d)) :=
    fun _ _ h ↦ by
  simpa using congr_arg (decodeRatVecBits d) h

/-- Concatenation of `x : EuclideanSpace ℝ (Fin m)` and `y : EuclideanSpace ℝ (Fin n)` via
`Fin.append`. -/
def pairEuclidean {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  (WithLp.equiv 2 (Fin (m + n) → ℝ)).symm
    (Fin.append (WithLp.equiv 2 (Fin m → ℝ) x) (WithLp.equiv 2 (Fin n → ℝ) y))
/-- Definitional equality unfolding `Computability.pairEuclidean`. -/
lemma pairEuclidean_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    pairEuclidean x y = (WithLp.equiv 2 (Fin (m + n) → ℝ)).symm
      (Fin.append (WithLp.equiv 2 (Fin m → ℝ) x) (WithLp.equiv 2 (Fin n → ℝ) y)) := by rfl
/-- Evaluation of `Computability.pairEuclidean x y` on the first `m` coordinates. -/
@[simp] lemma pairEuclidean_apply_castAdd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) : pairEuclidean x y (Fin.castAdd n i) = x i :=
  Fin.append_left _ _ i
/-- Evaluation of `Computability.pairEuclidean x y` on the last `n` coordinates. -/
@[simp] lemma pairEuclidean_apply_natAdd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) : pairEuclidean x y (Fin.natAdd m j) = y j :=
  Fin.append_right _ _ j
private lemma norm_sq_pairEuclidean {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : ‖pairEuclidean x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]; simp
private lemma pairEuclidean_sub {m n : ℕ} (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    pairEuclidean x y - pairEuclidean x' y' = pairEuclidean (x - x') (y - y') := by
  ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
/-- Left projection is 1-Lipschitz with respect to `Computability.pairEuclidean`. -/
lemma dist_left_le_dist_pairEuclidean {m n : ℕ} (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist x x' ≤ dist (pairEuclidean x y) (pairEuclidean x' y') := by
  rw [dist_eq_norm, dist_eq_norm, pairEuclidean_sub]
  nlinarith [norm_sq_pairEuclidean (x - x') (y - y'), sq_nonneg ‖y - y'‖,
    norm_nonneg (x - x'), norm_nonneg (pairEuclidean (x - x') (y - y'))]
/-- Right projection is 1-Lipschitz with respect to `Computability.pairEuclidean`. -/
lemma dist_right_le_dist_pairEuclidean {m n : ℕ} (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist y y' ≤ dist (pairEuclidean x y) (pairEuclidean x' y') := by
  rw [dist_eq_norm, dist_eq_norm, pairEuclidean_sub]
  nlinarith [norm_sq_pairEuclidean (x - x') (y - y'), sq_nonneg ‖x - x'‖,
    norm_nonneg (y - y'), norm_nonneg (pairEuclidean (x - x') (y - y'))]
/-- Norm of `Computability.pairEuclidean x y` is bounded by `‖x‖ + ‖y‖`. -/
lemma norm_pairEuclidean_le_add {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : ‖pairEuclidean x y‖ ≤ ‖x‖ + ‖y‖ := by
  nlinarith [norm_sq_pairEuclidean x y, norm_nonneg (pairEuclidean x y),
    norm_nonneg x, norm_nonneg y]
/-- Distance between paired Euclidean vectors is bounded by the sum of component distances. -/
lemma dist_pairEuclidean_le_add {m n : ℕ} (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist (pairEuclidean x y) (pairEuclidean x' y') ≤ dist x x' + dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, pairEuclidean_sub]
  exact norm_pairEuclidean_le_add (x - x') (y - y')
/-- `Computability.pairEuclidean` is compatible with `Fin.append` on rational vectors. -/
lemma pairEuclidean_ratVecToEuclidean {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) :
    pairEuclidean (ratVecToEuclidean p) (ratVecToEuclidean q) =
      ratVecToEuclidean (Fin.append p q) := by
  ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
end EmbeddingsAndEncodings

section PrivatePrimrecHelpers
private lemma ofFn_getElem?_getD {α : Type*} {d : ℕ} (f : Fin d → α) (a : α) (i : Fin d) :
    ((List.ofFn f)[i.1]?).getD a = f i := by
  rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
private lemma ofFn_append {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
  have hidx : idx < m + n := by simpa using h₁
  rw [List.getElem_ofFn]
  by_cases hm : idx < m
  · rw [List.getElem_append_left (by simpa using hm), List.getElem_ofFn,
      show (⟨idx, hidx⟩ : Fin (m + n)) = Fin.castAdd n ⟨idx, hm⟩ by ext; rfl, Fin.append_left]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    simp only [List.length_ofFn,
      show (⟨idx, hidx⟩ : Fin (m + n)) = Fin.natAdd m ⟨idx - m, by omega⟩ by ext; simp; omega,
      Fin.append_right]
private def decodeTriples (u : List Bool) : List (Bool × ℕ × ℕ) :=
  (decode (α := List (Bool × ℕ × ℕ)) u.length).getD []
private lemma primrec_decodeTriples : Primrec decodeTriples :=
  Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.list_length)
private def encodeTriples (L : List (Bool × ℕ × ℕ)) : List Bool := natAsString (encode L)
private lemma primrec_encodeTriples : Primrec encodeTriples :=
  primrec_natAsString.comp Primrec.encode
private lemma decodeTriples_encodeRatVecBits {d : ℕ} (q : Fin d → ℚ) :
    decodeTriples (encodeRatVecBits q) = List.ofFn fun i : Fin d ↦ ratToTriple (q i) := by
  simp [decodeTriples, encodeRatVecBits]
private def getTriple (L : List (Bool × ℕ × ℕ)) (i : ℕ) : Bool × ℕ × ℕ :=
  (L[i]?).getD (false, 0, 1)
private lemma primrec_getTriple : Primrec₂ getTriple :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (false, 0, 1))).to₂
private def sliceBits (w : List Bool) (bw i : ℕ) : ℕ := ofBits ((w.drop (i * bw)).take bw)
private lemma primrec_sliceBits :
    Primrec (fun p : List Bool × ℕ × ℕ ↦ sliceBits p.1 p.2.1 p.2.2) := by
  have hmul : Primrec (fun p : List Bool × ℕ × ℕ ↦ p.2.2 * p.2.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact primrec_ofBits.comp (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_drop.comp hmul Primrec.fst))
private lemma primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
  (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', pow_succ']
private def gcdStep (xy : ℕ × ℕ) : ℕ × ℕ := if xy.2 = 0 then xy else (xy.2, xy.1 % xy.2)
private lemma primrec_gcdStep : Primrec gcdStep :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.id
    (Primrec.snd.pair (Primrec.nat_mod.comp Primrec.fst Primrec.snd))
private lemma iterate_gcdStep_fst (k a b : ℕ) (hb : b ≤ k) :
    (gcdStep^[k] (a, b)).1 = Nat.gcd a b := by
  induction k generalizing a b with
  | zero => rw [show b = 0 by omega]; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : b = 0
    · subst h0; simpa [gcdStep] using ih a 0 (Nat.zero_le k)
    · have hm : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
      rw [show gcdStep (a, b) = (b, a % b) by simp [gcdStep, h0], ih b (a % b) (by omega),
        Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
private lemma primrec_nat_gcd : Primrec₂ Nat.gcd := by
  have h : Primrec (fun p : ℕ × ℕ ↦ (gcdStep^[p.2] p).1) :=
    Primrec.fst.comp (Primrec.nat_iterate Primrec.snd Primrec.id
      (primrec_gcdStep.comp Primrec.snd).to₂)
  exact (Primrec.of_eq h (g := fun p : ℕ × ℕ ↦ Nat.gcd p.1 p.2) fun ⟨a, b⟩ ↦
    iterate_gcdStep_fst b a b le_rfl).to₂
private def signedNorm (s : Bool) (a : ℕ) : Bool × ℕ := if a = 0 then (false, 0) else (s, a)
private lemma signedToInt_signedNorm (s : Bool) (a : ℕ) :
    signedToInt (signedNorm s a).1 (signedNorm s a).2 = signedToInt s a := by
  simp only [signedNorm, signedToInt]; split_ifs <;> simp_all
private lemma primrec_signedNorm : Primrec₂ signedNorm :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const (false, 0)) Primrec.id).to₂
private def signedAdd (x y : Bool × ℕ) : Bool × ℕ :=
  if x.1 = y.1 then signedNorm x.1 (x.2 + y.2)
  else if y.2 ≤ x.2 then signedNorm x.1 (x.2 - y.2) else signedNorm y.1 (y.2 - x.2)
private lemma signedToInt_signedAdd (x y : Bool × ℕ) :
    signedToInt (signedAdd x y).1 (signedAdd x y).2 =
      signedToInt x.1 x.2 + signedToInt y.1 y.2 := by
  rcases x with ⟨sx, ax⟩; rcases y with ⟨sy, ay⟩; simp only [signedAdd]
  split_ifs with h1 h2
  · rw [signedToInt_signedNorm]; subst h1; cases sx <;> simp [signedToInt]; omega
  · rw [signedToInt_signedNorm]; cases sx <;> cases sy <;> simp_all [signedToInt] <;> omega
  · rw [signedToInt_signedNorm]; cases sx <;> cases sy <;> simp_all [signedToInt] <;> omega
private lemma primrec_signedAdd : Primrec₂ signedAdd := by
  have hs₁ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have ha₁ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hs₂ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have ha₂ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp hs₁ hs₂)
    (primrec_signedNorm.comp hs₁ (Primrec.nat_add.comp ha₁ ha₂))
    (Primrec.ite (Primrec.nat_le.comp ha₂ ha₁)
      (primrec_signedNorm.comp hs₁ (Primrec.nat_sub.comp ha₁ ha₂))
      (primrec_signedNorm.comp hs₂ (Primrec.nat_sub.comp ha₂ ha₁)))).to₂
private def signedMul (x y : Bool × ℕ) : Bool × ℕ := signedNorm (xor x.1 y.1) (x.2 * y.2)
private lemma signedToInt_signedMul (x y : Bool × ℕ) :
    signedToInt (signedMul x y).1 (signedMul x y).2 =
      signedToInt x.1 x.2 * signedToInt y.1 y.2 := by
  rcases x with ⟨sx, ax⟩; rcases y with ⟨sy, ay⟩
  simp only [signedMul, signedToInt_signedNorm]; cases sx <;> cases sy <;> simp [signedToInt]
private lemma primrec_signedMul : Primrec₂ signedMul := by
  have hxor : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ xor p.1.1 p.2.1) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.const false) (Primrec.const true)).of_eq fun ⟨⟨s₁, _⟩, ⟨s₂, _⟩⟩ ↦ by
      cases s₁ <;> cases s₂ <;> rfl
  exact (primrec_signedNorm.comp hxor
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
private def signedFloorDivNat (x : Bool × ℕ) (b : ℕ) : Bool × ℕ :=
  if b = 0 then (false, 0) else if x.1 = false then (false, x.2 / b)
  else if x.2 = 0 then (false, 0) else (true, (x.2 + b - 1) / b)
private lemma signedToInt_signedFloorDivNat (x : Bool × ℕ) {b : ℕ} (hb : b ≠ 0) :
    signedToInt (signedFloorDivNat x b).1 (signedFloorDivNat x b).2 =
      ⌊(signedToInt x.1 x.2 : ℚ) / (b : ℚ)⌋ := by
  rcases x with ⟨s, a⟩
  have hbpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  simp only [signedFloorDivNat, hb, ↓reduceIte]
  cases s with
  | false =>
    simp only [signedToInt, Bool.false_eq_true, ↓reduceIte]; symm; rw [Int.floor_eq_iff]
    have h1 : (a / b : ℕ) * b ≤ a := Nat.div_mul_le_self a b
    have h2 : a < (a / b + 1) * b := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (Nat.pos_of_ne_zero hb)
    exact ⟨(le_div_iff₀ hbpos).mpr (by exact_mod_cast h1),
      (div_lt_iff₀ hbpos).mpr (by exact_mod_cast h2)⟩
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases ha : a = 0
    · subst ha; simp [signedToInt]
    · simp only [ha, ↓reduceIte, signedToInt]; symm; rw [Int.floor_eq_iff]
      set q : ℕ := (a + b - 1) / b
      have h1 : q * b ≤ a + b - 1 := Nat.div_mul_le_self (a + b - 1) b
      have h2 : a + b - 1 < q * b + b := Nat.lt_div_mul_add (Nat.pos_of_ne_zero hb)
      have hle : (a : ℚ) ≤ (q : ℚ) * (b : ℚ) := by exact_mod_cast (show a ≤ q * b by omega)
      have hlt : (q : ℚ) * (b : ℚ) < (a : ℚ) + (b : ℚ) := by
        exact_mod_cast (show q * b < a + b by omega)
      exact ⟨(le_div_iff₀ hbpos).mpr (by push_cast; linarith),
        (div_lt_iff₀ hbpos).mpr (by push_cast; linarith)⟩
private lemma primrec_signedFloorDivNat : Primrec₂ signedFloorDivNat := by
  have hs : Primrec (fun p : (Bool × ℕ) × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : (Bool × ℕ) × ℕ ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hceil : Primrec (fun p : (Bool × ℕ) × ℕ ↦ (p.1.2 + p.2 - 1) / p.2) :=
    Primrec.nat_div.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp ha Primrec.snd) (Primrec.const 1)) Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (false, 0))
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const false))
      ((Primrec.const false).pair (Primrec.nat_div.comp ha Primrec.snd))
      (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const (false, 0))
        ((Primrec.const true).pair hceil)))).to₂
private def ratNorm (x : Bool × ℕ) (b : ℕ) : Bool × ℕ × ℕ :=
  if b = 0 then (false, 0, 1)
  else let g := Nat.gcd x.2 b; (if x.2 = 0 then false else x.1, x.2 / g, b / g)
private lemma ratNorm_eq_ratToTriple (x : Bool × ℕ) {b : ℕ} (hb : b ≠ 0) :
    ratNorm x b = ratToTriple (Rat.divInt (signedToInt x.1 x.2) b) := by
  rcases x with ⟨s, a⟩; set g := Nat.gcd a b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hda := Nat.gcd_dvd_left a b; have hdb := Nat.gcd_dvd_right a b
  have hcop := Nat.coprime_div_gcd_div_gcd hgpos
  have hbg : 0 < b / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdb) hgpos
  set z' : ℤ := signedToInt (if a = 0 then false else s) (a / g)
  have hz' : z'.natAbs = a / g := by
    simp only [z', signedToInt]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hq : Rat.divInt (signedToInt s a) b =
      (⟨z', b / g, Nat.ne_of_gt hbg, by rwa [hz']⟩ : ℚ) := by
    rw [Rat.divInt_eq_div]
    have hcast : ((⟨z', b / g, Nat.ne_of_gt hbg, by rwa [hz']⟩ : ℚ) : ℚ) =
        (z' : ℚ) / (b / g : ℕ) := by
      simpa using (Rat.num_div_den ⟨z', b / g, Nat.ne_of_gt hbg, by rwa [hz']⟩).symm
    rw [hcast, div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast (Nat.ne_of_gt hbg))]
    have ha_q : ((a / g : ℕ) : ℚ) * (g : ℚ) = (a : ℚ) := by exact_mod_cast Nat.div_mul_cancel hda
    have hb_q : ((b / g : ℕ) : ℚ) * (g : ℚ) = (b : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdb
    refine mul_right_cancel₀ (b := (g : ℚ)) (by exact_mod_cast (Nat.ne_of_gt hgpos)) ?_
    by_cases ha0 : a = 0
    · subst ha0; simp [z', signedToInt]
    · cases s <;>
        simp only [z', signedToInt, ha0, ↓reduceIte, Bool.false_eq_true, Int.cast_neg,
          Int.cast_natCast]
      · linear_combination (a : ℚ) * hb_q - (b : ℚ) * ha_q
      · linear_combination -(a : ℚ) * hb_q + (b : ℚ) * ha_q
  rw [hq]; simp only [ratNorm, hb, ↓reduceIte, ratToTriple, hz']
  refine Prod.ext ?_ rfl; simp only [z', signedToInt]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hag : 0 < a / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hda) hgpos
    cases s
    · simp only [ha0, ↓reduceIte, Bool.false_eq_true]
      exact (decide_eq_false (not_lt.mpr (Int.natCast_nonneg _))).symm
    · simp only [ha0, ↓reduceIte, Left.neg_neg_iff, Nat.cast_pos, hag, decide_true]
private lemma primrec_ratNorm : Primrec₂ ratNorm := by
  have ha : Primrec (fun p : (Bool × ℕ) × ℕ ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hg : Primrec (fun p : (Bool × ℕ) × ℕ ↦ Nat.gcd p.1.2 p.2) :=
    primrec_nat_gcd.comp ha Primrec.snd
  have hs' : Primrec (fun p : (Bool × ℕ) × ℕ ↦ if p.1.2 = 0 then false else p.1.1) :=
    Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const false)
      (Primrec.fst.comp Primrec.fst)
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (false, 0, 1))
    (hs'.pair ((Primrec.nat_div.comp ha hg).pair (Primrec.nat_div.comp Primrec.snd hg)))).to₂
private def splitSelfDelim (u : List Bool) : Option (List Bool × List Bool) :=
  (decodeWithIndex u).bind fun np ↦
    if np.1 ≤ np.2.length then some (np.2.take np.1, np.2.drop np.1) else none
private lemma splitSelfDelim_append (s rest : List Bool) :
    splitSelfDelim (selfDelim s ++ rest) = some (s, rest) := by
  rw [show selfDelim s ++ rest = encodeWithIndex s.length (s ++ rest) by
    simp [selfDelim_def, encodeWithIndex_def, List.append_assoc],
    splitSelfDelim, decodeWithIndex_encodeWithIndex]; simp
private lemma splitSelfDelim_pairStrings (x y : List Bool) :
    splitSelfDelim (pairStrings x y) = some (x, y) := by
  rw [pairStrings_def, splitSelfDelim, decodeWithIndex_encodeWithIndex]; simp
private lemma eq_selfDelim_append_of_splitSelfDelim {u s rest : List Bool}
    (h : splitSelfDelim u = some (s, rest)) : u = selfDelim s ++ rest := by
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨n, r⟩, hd, hif⟩
  dsimp only at hif; split_ifs at hif with hle
  simp only [Option.some.injEq, Prod.mk.injEq] at hif; rcases hif with ⟨rfl, rfl⟩
  rw [decodeWithIndex_eq_some_iff.mp hd, selfDelim_def, encodeWithIndex_def, encodeWithIndex_def,
    List.length_take, min_eq_left hle, List.append_assoc, List.cons_append, List.take_append_drop]
private lemma eq_left_of_selfDelim_append_prefix {s₁ s₂ t₁ t₂ : List Bool}
    (hpref : selfDelim s₁ ++ t₁ <+: selfDelim s₂ ++ t₂) : s₁ = s₂ := by
  have hsd : selfDelim s₁ = selfDelim s₂ := by
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hpref)
        (List.prefix_append _ _) with h1 | h2
    · exact isPrefixFree_range_selfDelim _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ h1
    · exact (isPrefixFree_range_selfDelim _ ⟨s₂, rfl⟩ _ ⟨s₁, rfl⟩ h2).symm
  simpa using congr_arg decodeSelfDelim hsd
private lemma primrec_splitSelfDelim : Primrec splitSelfDelim := by
  have hn : Primrec (fun q : List Bool × (ℕ × List Bool) ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun q : List Bool × (ℕ × List Bool) ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.option_bind primrec_decodeWithIndex <|
    (Primrec.ite (Primrec.nat_le.comp hn (Primrec.list_length.comp hr))
      (Primrec.option_some.comp
        ((Primrec.list_take.comp hn hr).pair (Primrec.list_drop.comp hn hr)))
      (Primrec.const none)).to₂
private lemma isPrefixFree_twoSelfDelim_len (lenFn : List Bool → List Bool → ℕ)
    (out : List Bool → List Bool → List Bool → List Bool) :
    IsPrefixFree {p : List Bool | ((splitSelfDelim p).bind fun p₁ ↦
      (splitSelfDelim p₁.2).bind fun p₂ ↦
        if p₂.2.length = lenFn p₁.1 p₂.1 then some (out p₁.1 p₂.1 p₂.2) else none).isSome} := by
  intro p₁ hp₁ p₂ hp₂ hpref
  simp only [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hp₁ hp₂
  rcases hp₁ with ⟨_, h₁⟩; rcases hp₂ with ⟨_, h₂⟩
  rcases Option.bind_eq_some_iff.mp h₁ with ⟨⟨a₁, _⟩, ha₁, hb₁⟩
  rcases Option.bind_eq_some_iff.mp hb₁ with ⟨⟨b₁, c₁⟩, hbb₁, hc₁⟩
  rcases Option.bind_eq_some_iff.mp h₂ with ⟨⟨a₂, _⟩, ha₂, hb₂⟩
  rcases Option.bind_eq_some_iff.mp hb₂ with ⟨⟨b₂, c₂⟩, hbb₂, hc₂⟩
  dsimp only at hbb₁ hbb₂ hc₁ hc₂
  have hl₁ : c₁.length = lenFn a₁ b₁ := by split_ifs at hc₁ with h; exact h
  have hl₂ : c₂.length = lenFn a₂ b₂ := by split_ifs at hc₂ with h; exact h
  rw [eq_selfDelim_append_of_splitSelfDelim ha₁, eq_selfDelim_append_of_splitSelfDelim hbb₁,
    eq_selfDelim_append_of_splitSelfDelim ha₂, eq_selfDelim_append_of_splitSelfDelim hbb₂]
    at hpref ⊢
  obtain rfl : a₁ = a₂ := eq_left_of_selfDelim_append_prefix hpref
  have hpref' := (List.prefix_append_right_inj (selfDelim a₁)).mp hpref
  obtain rfl : b₁ = b₂ := eq_left_of_selfDelim_append_prefix hpref'
  rw [((List.prefix_append_right_inj (selfDelim b₁)).mp hpref').eq_of_length (by omega)]
private def fixedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, j => j.bodd :: fixedBits b j.div2
private lemma length_fixedBits (b j : ℕ) : (fixedBits b j).length = b := by
  induction b generalizing j with | zero => rfl | succ b ih => simp [fixedBits, ih]
private lemma ofBits_fixedBits {b j : ℕ} (hj : j < 2 ^ b) : ofBits (fixedBits b j) = j := by
  induction b generalizing j with
  | zero => rw [show j = 0 by omega]; rfl
  | succ b ih =>
    simp only [fixedBits, ofBits_cons]
    rw [ih (by rw [Nat.div2_val, pow_succ] at *; omega), Nat.bit_bodd_div2]

private def packFixed {d : ℕ} (bw : ℕ) (f : Fin d → ℕ) : List Bool :=
  ((List.finRange d).map fun i ↦ fixedBits bw (f i)).flatten
private lemma length_packFixed {d : ℕ} (bw : ℕ) (f : Fin d → ℕ) :
    (packFixed bw f).length = d * bw := by
  rw [packFixed, List.length_flatten, List.map_map,
    show (List.length ∘ fun i : Fin d ↦ fixedBits bw (f i)) = fun _ ↦ bw from
      funext fun i ↦ length_fixedBits bw (f i),
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
private lemma unpack_packFixed {d : ℕ} (bw : ℕ) (f : Fin d → ℕ) (i : Fin d)
    (hf : f i < 2 ^ bw) : sliceBits (packFixed bw f) bw i.1 = f i := by
  let chunks := (List.finRange d).map fun j ↦ fixedBits bw (f j)
  have hi : i.1 < chunks.length := by simp [chunks]
  have hsplit : chunks = chunks.take i.1 ++ [fixedBits bw (f i)] ++ chunks.drop (i.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop i.1 chunks]
    rw [List.drop_eq_getElem_cons hi, show chunks[i.1]'hi = fixedBits bw (f i) by simp [chunks]]
    simp [List.append_assoc]
  have hpref : (chunks.take i.1).flatten.length = i.1 * bw := by
    rw [List.length_flatten, ← List.map_take, List.map_map,
      show (List.length ∘ fun j : Fin d ↦ fixedBits bw (f j)) = fun _ ↦ bw from
        funext fun j ↦ length_fixedBits bw (f j),
      List.map_const', List.sum_replicate, List.length_take, List.length_finRange,
      min_eq_left (Nat.le_of_lt i.2), smul_eq_mul]
  have hpack : packFixed bw f =
      (chunks.take i.1).flatten ++ (fixedBits bw (f i) ++ (chunks.drop (i.1 + 1)).flatten) := by
    change chunks.flatten = _; conv_lhs => rw [hsplit]
    simp [List.flatten_append, List.append_assoc]
  rw [sliceBits, hpack, ← hpref, List.drop_left, List.take_left' (length_fixedBits bw (f i)),
    ofBits_fixedBits hf]

private lemma exists_const_oraclePrefixComplexity_of_primrec_parser
    {parse : List Bool → Option (List Bool)} (hparse : Primrec parse)
    (hpf_parse : IsPrefixFree {p : List Bool | (parse p).isSome}) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (p x y : List Bool),
      parse p = some x → oraclePrefixComplexityCond A x y ≤ p.length + c := by
  obtain ⟨cP, hcP⟩ := exists_code_machine_of_primrec_stage
    (stage := fun _ p _ _ ↦ parse p) (hparse.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    (bound := fun _ _ ↦ 0) (Primrec.const 0).to₂ .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cP + 1, fun A p x y hpx ↦ ?_⟩
  have hA : ∀ z, TauCeti.Oracle.Single.Code.eval A.oracle .oracle z =
      Part.some (A.indicator 1 z) := fun z ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]
  have hEq : ∀ q y', evalOraclePlainCode A cP q y' = Part.ofOption (parse q) := fun q y' ↦ by
    rw [evalOraclePlainCode_def, hcP A (A.indicator 1) hA q y']; ext z
    rw [Nat.rfindOpt, Part.mem_bind_iff, Part.mem_ofOption]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦
      ⟨0, Nat.mem_rfind.mpr ⟨by simp [Option.mem_def.mp hz],
        fun {t} ht ↦ (Nat.not_lt_zero t ht).elim⟩, hz⟩⟩
  have hpf : IsPrefixFree {q : List Bool | (evalOraclePlainCode A cP q y).Dom} := by
    convert hpf_parse using 1; ext q; simp [hEq q y]
  have hmem : x ∈ evalOraclePrefixCode A cP p y := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf, hEq p y]; simp [hpx]
  exact oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem

private def transformListStage (f g : List Bool → List Bool → List Bool → List Bool)
    (L : List ℕ) (u y : List Bool) (s : ℕ) : Option (List Bool) :=
  (splitSelfDelim u).bind fun p₁ ↦ (splitSelfDelim p₁.2).bind fun p₂ ↦
    (univListPrefixStage L p₂.2 (g p₁.1 p₂.1 y) s).map (f p₁.1 p₂.1)
private lemma oraclePrefixComplexityCond_prepend_transform_le
    {f g : List Bool → List Bool → List Bool → List Bool}
    (hf : Primrec (fun t : (List Bool × List Bool) × List Bool ↦ f t.1.1 t.1.2 t.2))
    (hg : Primrec (fun t : (List Bool × List Bool) × List Bool ↦ g t.1.1 t.1.2 t.2)) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (w₁ w₂ x y : List Bool),
      oraclePrefixComplexityCond A (f w₁ w₂ x) y ≤
        oraclePrefixComplexityCond A x (g w₁ w₂ y) + 2 * w₁.length + 2 * w₂.length + c := by
  have hst : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      transformListStage f g q.1 q.2.1.1 q.2.1.2 q.2.2) := by
    let Q := List ℕ × (List Bool × List Bool) × ℕ
    let R := (Q × (List Bool × List Bool)) × (List Bool × List Bool)
    have hu : Primrec (fun q : Q ↦ q.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hy : Primrec (fun q : Q ↦ q.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hs : Primrec (fun q : Q ↦ q.2.2) := Primrec.snd.comp Primrec.snd
    have hw₁ : Primrec (fun r : R ↦ r.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hw₂ : Primrec (fun r : R ↦ r.2.1) := Primrec.fst.comp Primrec.snd
    have hg' : Primrec (fun r : R ↦ g r.1.2.1 r.2.1 r.1.1.2.1.2) :=
      hg.comp ((hw₁.pair hw₂).pair (hy.comp (Primrec.fst.comp Primrec.fst)))
    have huv : Primrec (fun r : R ↦
        univListPrefixStage r.1.1.1 r.2.2 (g r.1.2.1 r.2.1 r.1.1.2.1.2) r.1.1.2.2) :=
      primrec_univListPrefixStage.comp <| (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair <|
        ((Primrec.snd.comp Primrec.snd).pair hg').pair (hs.comp (Primrec.fst.comp Primrec.fst))
    have hf' : Primrec₂ (fun (r : R) (z : List Bool) ↦ f r.1.2.1 r.2.1 z) :=
      (hf.comp (((hw₁.comp Primrec.fst).pair (hw₂.comp Primrec.fst)).pair Primrec.snd)).to₂
    exact Primrec.option_bind (primrec_splitSelfDelim.comp hu) <|
      Primrec.option_bind (primrec_splitSelfDelim.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.option_map huv hf')
  obtain ⟨cT, hcT⟩ := exists_code_machine_of_primrec_stage
    (stage := transformListStage f g) hst (bound := fun _ s ↦ s) Primrec.snd.to₂ .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cT + 3, fun A w₁ w₂ x y ↦ ?_⟩
  have hA : ∀ z, TauCeti.Oracle.Single.Code.eval A.oracle .oracle z =
      Part.some (A.indicator 1 z) := fun z ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]
  have hstage : ∀ u y' s, transformListStage f g ((List.range s).map (A.indicator 1)) u y' s =
      (splitSelfDelim u).bind fun p₁ ↦ (splitSelfDelim p₁.2).bind fun p₂ ↦
        (univOraclePrefixStage A p₂.2 (g p₁.1 p₂.1 y') s).map (f p₁.1 p₂.1) := fun u y' s ↦ by
    simp only [transformListStage]
    cases splitSelfDelim u with
    | none => rfl
    | some p₁ =>
      simp only [Option.bind_some]
      cases splitSelfDelim p₁.2 with
      | none => rfl
      | some p₂ => simp [univListPrefixStage_range_map_of_le A p₂.2 _ le_rfl]
  have hdecomp : ∀ {u y' z : List Bool} {s : ℕ},
      z ∈ transformListStage f g ((List.range s).map (A.indicator 1)) u y' s →
      ∃ v₁ v₂ p a : List Bool, u = selfDelim v₁ ++ (selfDelim v₂ ++ p) ∧
        a ∈ univOraclePrefixMachine A p (g v₁ v₂ y') ∧ z = f v₁ v₂ a := by
    intro u y' z s hz; rw [hstage, Option.mem_def] at hz
    rcases Option.bind_eq_some_iff.mp hz with ⟨⟨v₁, r₁⟩, h₁, hb₁⟩
    rcases Option.bind_eq_some_iff.mp hb₁ with ⟨⟨v₂, p⟩, h₂, hm⟩
    rcases Option.map_eq_some_iff.mp hm with ⟨a, ha, rfl⟩; dsimp only at h₂ ha
    exact ⟨v₁, v₂, p, a, by rw [eq_selfDelim_append_of_splitSelfDelim h₁,
      eq_selfDelim_append_of_splitSelfDelim h₂], mem_univOraclePrefixMachine_of_stage ha, rfl⟩
  have hpf : IsPrefixFree {u : List Bool | (evalOraclePlainCode A cT u y).Dom} := by
    intro u₁ hu₁ u₂ hu₂ hpref
    change (evalOraclePlainCode A cT u₁ y).Dom at hu₁
    change (evalOraclePlainCode A cT u₂ y).Dom at hu₂
    rw [evalOraclePlainCode_def, hcT A (A.indicator 1) hA u₁ y] at hu₁
    rw [evalOraclePlainCode_def, hcT A (A.indicator 1) hA u₂ y] at hu₂
    rcases Nat.rfindOpt_dom.mp hu₁ with ⟨_, _, hz₁⟩; rcases Nat.rfindOpt_dom.mp hu₂ with ⟨_, _, hz₂⟩
    rcases hdecomp hz₁ with ⟨v₁, v₂, p₁, _, rfl, hp₁, _⟩
    rcases hdecomp hz₂ with ⟨v₁', v₂', p₂, _, rfl, hp₂, _⟩
    obtain rfl : v₁ = v₁' := eq_left_of_selfDelim_append_prefix hpref
    have hpref' := (List.prefix_append_right_inj (selfDelim v₁)).mp hpref
    obtain rfl : v₂ = v₂' := eq_left_of_selfDelim_append_prefix hpref'
    rw [isPrefixFree_dom_univOraclePrefixMachine A (g v₁ v₂ y) p₁ hp₁.fst p₂ hp₂.fst
      ((List.prefix_append_right_inj (selfDelim v₂)).mp hpref')]
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A x (g w₁ w₂ y)
  obtain ⟨s0, hs0⟩ := mem_univOraclePrefixMachine_iff.mp hp
  let u0 : List Bool := selfDelim w₁ ++ (selfDelim w₂ ++ p)
  have hdom : (evalOraclePlainCode A cT u0 y).Dom := by
    rw [evalOraclePlainCode_def, hcT A (A.indicator 1) hA u0 y]
    refine Nat.rfindOpt_dom.mpr ⟨s0, f w₁ w₂ x, ?_⟩
    rw [hstage, Option.mem_def]; simp only [u0, splitSelfDelim_append, Option.bind_some]
    rw [Option.mem_def] at hs0; simp [hs0]
  have hmem : f w₁ w₂ x ∈ evalOraclePrefixCode A cT u0 y := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf]
    rcases Part.dom_iff_mem.mp hdom with ⟨z, hz⟩
    have hz' := hz; rw [evalOraclePlainCode_def, hcT A (A.indicator 1) hA u0 y] at hz'
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hz'
    rcases hdecomp hs' with ⟨v₁, v₂, p', a', hu_eq, ha', hzeq⟩
    obtain rfl : w₁ = v₁ := eq_left_of_selfDelim_append_prefix (by rw [← hu_eq])
    have hrest : selfDelim w₂ ++ p = selfDelim v₂ ++ p' := List.append_cancel_left hu_eq
    obtain rfl : w₂ = v₂ := eq_left_of_selfDelim_append_prefix (by rw [← hrest])
    obtain rfl : p = p' := List.append_cancel_left hrest
    obtain rfl : a' = x := Part.mem_unique ha' hp; rwa [← hzeq]
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem
  have hulen : u0.length = 2 * w₁.length + 1 + (2 * w₂.length + 1 + p.length) := by
    simp [u0, length_selfDelim]
  omega
private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h
private lemma lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
private lemma log2_mul_two_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Nat.log2 (m * 2 ^ k) = Nat.log2 m + k := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.log2_eq_log_two,
      Nat.log_mul_base (by omega : 1 < 2) (by positivity), ← Nat.log2_eq_log_two, ih]; omega
end PrivatePrimrecHelpers

section PointComplexity
/-- Dimension-dependent dyadic shift $\lceil \log_2(d + 1) \rceil$. -/
def dyadicShift (d : ℕ) : ℕ := Nat.clog 2 (d + 1)
/-- Definitional equality unfolding `Computability.dyadicShift`. -/
lemma dyadicShift_def (d : ℕ) : dyadicShift d = Nat.clog 2 (d + 1) := by rfl
/-- Coordinatewise floor dyadic approximation $(d_r(x))_i = \lfloor 2^r x_i \rfloor / 2^r$. -/
noncomputable def dyadicApprox {d : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℚ :=
  fun i ↦ (⌊(2 : ℝ) ^ r * x i⌋ : ℚ) / (2 : ℚ) ^ r
/-- Definitional equality unfolding `Computability.dyadicApprox`. -/
lemma dyadicApprox_def {d : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicApprox r x = fun i ↦ (⌊(2 : ℝ) ^ r * x i⌋ : ℚ) / (2 : ℚ) ^ r := by rfl
/-- Coordinate evaluation of `Computability.dyadicApprox`. -/
@[simp] lemma dyadicApprox_apply {d : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dyadicApprox r x i = (⌊(2 : ℝ) ^ r * x i⌋ : ℚ) / (2 : ℚ) ^ r := by rfl

private lemma abs_sub_dyadicApprox_lt {d : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - (dyadicApprox r x i : ℝ)| < (2 : ℝ)⁻¹ ^ r := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [show (dyadicApprox r x i : ℝ) = (⌊(2 : ℝ) ^ r * x i⌋ : ℝ) / (2 : ℝ) ^ r by
    simp [dyadicApprox]]
  have h1 := Int.floor_le ((2 : ℝ) ^ r * x i); have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ r * x i)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h2pos).mpr (by linarith))), inv_pow, ← one_div,
    sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]; linarith

/-- Half-ball distance bound:
$\mathrm{dist}(x, d_{r + \mathrm{dyadicShift}(d)}(x)) < \frac{1}{2} \cdot 2^{-r}$. -/
lemma dist_dyadicApprox_lt_half {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    dist x (ratVecToEuclidean (dyadicApprox (r + dyadicShift d) x)) <
      (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ r := by
  have hrpos : (0 : ℝ) < (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ r := by positivity
  cases d with
  | zero => rw [dist_eq_norm, EuclideanSpace.norm_eq]; simp
  | succ d' =>
    set k := dyadicShift (d' + 1); rw [dist_eq_norm]
    have hsum_lt : ‖x - ratVecToEuclidean (dyadicApprox (r + k) x)‖ ^ 2 <
        ((d' + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (r + k)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ((2 : ℝ)⁻¹ ^ (r + k)) ^ 2)
        Finset.univ_nonempty fun i _ ↦ ?_).trans_eq (by simp)
      simp only [PiLp.sub_apply, ratVecToEuclidean_apply, Real.norm_eq_abs]
      nlinarith [abs_sub_dyadicApprox_lt (r + k) x i,
        abs_nonneg (x i - (dyadicApprox (r + k) x i : ℝ))]
    have h4d : 4 * ((d' + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have hpow : ((d' + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp (le_refl k)
      nlinarith [sq_nonneg (((d' + 1 : ℕ) : ℝ) - 1)]
    have hbound : ((d' + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (r + k)) ^ 2 ≤
        ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ r) ^ 2 := by
      rw [show ((2 : ℝ)⁻¹ ^ (r + k)) ^ 2 = (((2 : ℝ) ^ k) ^ 2)⁻¹ * ((2 : ℝ)⁻¹ ^ r) ^ 2 by
        rw [pow_add, mul_pow, inv_pow, inv_pow, inv_pow]; ring, ← mul_assoc]
      have hstep : ((d' + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ k) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_right hstep (sq_nonneg _)).trans_eq (by ring)
    nlinarith [lt_of_lt_of_le hsum_lt hbound,
      norm_nonneg (x - ratVecToEuclidean (dyadicApprox (r + k) x))]
/-- Distance bound: $\mathrm{dist}(x, d_{r + \mathrm{dyadicShift}(d)}(x)) < 2^{-r}$. -/
theorem dist_dyadicApprox_lt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    dist x (ratVecToEuclidean (dyadicApprox (r + dyadicShift d) x)) < (2 : ℝ)⁻¹ ^ r := by
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
  linarith [dist_dyadicApprox_lt_half x r]
/-- Density of rational vectors in `EuclideanSpace ℝ (Fin d)` at every dyadic scale $2^{-r}$. -/
theorem exists_ratVec_dist_lt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∃ q : Fin d → ℚ, dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r :=
  ⟨dyadicApprox (r + dyadicShift d) x, dist_dyadicApprox_lt x r⟩

/-- Unconditional relativized point Kolmogorov complexity $K_r^A(x)$. -/
noncomputable def oraclePointComplexity {d : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  @Nat.find (fun k ↦ ∃ q : Fin d → ℚ, dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r ∧
      oraclePrefixComplexity A (encodeRatVecBits q) = k)
    (Classical.decPred _) ⟨_, _, dist_dyadicApprox_lt x r, rfl⟩
/-- Definitional equality unfolding `Computability.oraclePointComplexity`. -/
lemma oraclePointComplexity_def {d : ℕ} (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    oraclePointComplexity A r x =
      @Nat.find (fun k ↦ ∃ q : Fin d → ℚ, dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r ∧
          oraclePrefixComplexity A (encodeRatVecBits q) = k)
        (Classical.decPred _) ⟨_, _, dist_dyadicApprox_lt x r, rfl⟩ := by rfl
/-- Any rational vector `q` within $2^{-r}$ of `x` upper-bounds `oraclePointComplexity A r x`. -/
theorem oraclePointComplexity_le {d : ℕ} {A : Set ℕ} {r : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {q : Fin d → ℚ} (hq : dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r) :
    oraclePointComplexity A r x ≤ oraclePrefixComplexity A (encodeRatVecBits q) := by
  rw [oraclePointComplexity_def]; exact @Nat.find_min' _ (Classical.decPred _) _ _ ⟨q, hq, rfl⟩
/-- Attainment of `Computability.oraclePointComplexity A r x` by an optimal rational vector. -/
theorem exists_ratVec_oraclePointComplexity_eq {d : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ q : Fin d → ℚ, dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r ∧
      oraclePrefixComplexity A (encodeRatVecBits q) = oraclePointComplexity A r x := by
  rw [oraclePointComplexity_def]
  exact @Nat.find_spec (fun k ↦ ∃ q : Fin d → ℚ, dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r ∧
      oraclePrefixComplexity A (encodeRatVecBits q) = k) (Classical.decPred _) _
/-- Precision monotonicity: $r_1 \le r_2 \implies K_{r_1}^A(x) \le K_{r_2}^A(x)$. -/
theorem oraclePointComplexity_mono_r {d : ℕ} (A : Set ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    oraclePointComplexity A r₁ x ≤ oraclePointComplexity A r₂ x := by
  obtain ⟨q, hq, hqeq⟩ := exists_ratVec_oraclePointComplexity_eq A r₂ x
  rw [← hqeq]
  exact oraclePointComplexity_le
    (lt_of_lt_of_le hq (pow_le_pow_of_le_one (by positivity) (by norm_num) h))
/-- Point complexity is bounded above by the complexity of the shifted dyadic approximation. -/
theorem oraclePointComplexity_le_dyadic {d : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    oraclePointComplexity A r x ≤
      oraclePrefixComplexity A (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) :=
  oraclePointComplexity_le (dist_dyadicApprox_lt x r)

/-- Point complexity of `x` at precision `r` conditioned on a fixed rational vector `q`. -/
noncomputable def oraclePointComplexityGivenRat {d d' : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (q : Fin d' → ℚ) : ℕ :=
  @Nat.find (fun k ↦ ∃ p : Fin d → ℚ, dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r ∧
      oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q) = k)
    (Classical.decPred _) ⟨_, _, dist_dyadicApprox_lt x r, rfl⟩
/-- Definitional equality unfolding `Computability.oraclePointComplexityGivenRat`. -/
lemma oraclePointComplexityGivenRat_def {d d' : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (q : Fin d' → ℚ) :
    oraclePointComplexityGivenRat A r x q =
      @Nat.find (fun k ↦ ∃ p : Fin d → ℚ, dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r ∧
          oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q) = k)
        (Classical.decPred _) ⟨_, _, dist_dyadicApprox_lt x r, rfl⟩ := by rfl
/-- Any rational vector `p` within $2^{-r}$ of `x` upper-bounds
`Computability.oraclePointComplexityGivenRat A r x q`. -/
theorem oraclePointComplexityGivenRat_le {d d' : ℕ} {A : Set ℕ} {r : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {q : Fin d' → ℚ} {p : Fin d → ℚ}
    (hp : dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r) :
    oraclePointComplexityGivenRat A r x q ≤
      oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q) := by
  rw [oraclePointComplexityGivenRat_def]
  exact @Nat.find_min' _ (Classical.decPred _) _ _ ⟨p, hp, rfl⟩
/-- Attainment of `Computability.oraclePointComplexityGivenRat A r x q`. -/
theorem exists_ratVec_oraclePointComplexityGivenRat_eq {d d' : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (q : Fin d' → ℚ) :
    ∃ p : Fin d → ℚ, dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r ∧
      oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q) =
        oraclePointComplexityGivenRat A r x q := by
  rw [oraclePointComplexityGivenRat_def]
  exact @Nat.find_spec (fun k ↦ ∃ p : Fin d → ℚ, dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r ∧
      oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q) =
        k) (Classical.decPred _) _
/-- Uniform upper bound on `Computability.oraclePointComplexityGivenRat` independent of `q`, `A`. -/
theorem oraclePointComplexityGivenRat_le_oraclePointComplexity_add :
    ∃ c : ℕ, ∀ {d d' : ℕ} (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) (q : Fin d' → ℚ),
      oraclePointComplexityGivenRat A r x q ≤ oraclePointComplexity A r x + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityCond_le_oraclePrefixComplexity_add
  refine ⟨c, fun A r x q ↦ ?_⟩
  obtain ⟨p, hp, hpeq⟩ := exists_ratVec_oraclePointComplexity_eq A r x
  exact (oraclePointComplexityGivenRat_le hp).trans (by rw [← hpeq]; exact hc A _ _)

private lemma oraclePointComplexityCond_set_nonempty {d d' : ℕ} (A : Set ℕ) (r s : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) :
    {k : ℕ | ∃ q : Fin d' → ℚ, dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s ∧
      oraclePointComplexityGivenRat A r x q = k}.Nonempty :=
  ⟨_, _, dist_dyadicApprox_lt y s, rfl⟩
private lemma oraclePointComplexityCond_set_bddAbove {d d' : ℕ} (A : Set ℕ) (r s : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) :
    BddAbove {k : ℕ | ∃ q : Fin d' → ℚ, dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s ∧
      oraclePointComplexityGivenRat A r x q = k} := by
  obtain ⟨c, hc⟩ := oraclePointComplexityGivenRat_le_oraclePointComplexity_add
  exact ⟨oraclePointComplexity A r x + c, by rintro _ ⟨q, _, rfl⟩; exact hc A r x q⟩

/-- Conditional relativized point Kolmogorov complexity $K_{r,s}^A(x \mid y)$. -/
noncomputable def oraclePointComplexityCond {d d' : ℕ} (A : Set ℕ) (r s : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) : ℕ :=
  sSup {k : ℕ | ∃ q : Fin d' → ℚ, dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s ∧
    oraclePointComplexityGivenRat A r x q = k}
/-- Definitional equality unfolding `Computability.oraclePointComplexityCond`. -/
lemma oraclePointComplexityCond_def {d d' : ℕ} (A : Set ℕ) (r s : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) :
    oraclePointComplexityCond A r s x y =
      sSup {k : ℕ | ∃ q : Fin d' → ℚ, dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s ∧
        oraclePointComplexityGivenRat A r x q = k} := by rfl
/-- Equal-precision conditional point Kolmogorov complexity $K_r^A(x \mid y)$. -/
noncomputable def oraclePointComplexityCondEq {d d' : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) : ℕ :=
  oraclePointComplexityCond A r r x y
/-- Definitional equality unfolding `Computability.oraclePointComplexityCondEq`. -/
lemma oraclePointComplexityCondEq_def {d d' : ℕ} (A : Set ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) :
    oraclePointComplexityCondEq A r x y = oraclePointComplexityCond A r r x y := by rfl
/-- Every rational `q` within $2^{-s}$ of `y` satisfies
$K_r^A(x \mid q) \le K_{r,s}^A(x \mid y)$. -/
theorem oraclePointComplexityGivenRat_le_cond {d d' : ℕ} {A : Set ℕ} {r s : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d')} {q : Fin d' → ℚ}
    (hq : dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s) :
    oraclePointComplexityGivenRat A r x q ≤ oraclePointComplexityCond A r s x y :=
  le_csSup (oraclePointComplexityCond_set_bddAbove A r s x y) ⟨q, hq, rfl⟩
/-- Attainment of `Computability.oraclePointComplexityCond A r s x y`. -/
theorem exists_ratVec_oraclePointComplexityCond_eq {d d' : ℕ} (A : Set ℕ) (r s : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) :
    ∃ q : Fin d' → ℚ, dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s ∧
      oraclePointComplexityGivenRat A r x q = oraclePointComplexityCond A r s x y :=
  Nat.sSup_mem (oraclePointComplexityCond_set_nonempty A r s x y)
    (oraclePointComplexityCond_set_bddAbove A r s x y)
/-- Upper-bound criterion for `Computability.oraclePointComplexityCond`. -/
theorem oraclePointComplexityCond_le_of_forall {d d' : ℕ} {A : Set ℕ} {r s m : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d')}
    (h : ∀ q : Fin d' → ℚ, dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s →
      ∃ p : Fin d → ℚ, dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r ∧
        oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q) ≤ m) :
    oraclePointComplexityCond A r s x y ≤ m :=
  csSup_le (oraclePointComplexityCond_set_nonempty A r s x y) fun _ ⟨q, hq, heq⟩ ↦
    let ⟨_, hp, hpm⟩ := h q hq; heq ▸ (oraclePointComplexityGivenRat_le hp).trans hpm
/-- Lower-bound criterion for `Computability.oraclePointComplexityCond`. -/
theorem le_oraclePointComplexityCond_of_exists {d d' : ℕ} {A : Set ℕ} {r s m : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d')} {q : Fin d' → ℚ}
    (hq : dist y (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ s)
    (h : ∀ p : Fin d → ℚ, dist x (ratVecToEuclidean p) < (2 : ℝ)⁻¹ ^ r →
      m ≤ oraclePrefixComplexityCond A (encodeRatVecBits p) (encodeRatVecBits q)) :
    m ≤ oraclePointComplexityCond A r s x y := by
  obtain ⟨p, hp, hpeq⟩ := exists_ratVec_oraclePointComplexityGivenRat_eq A r x q
  exact (h p hp).trans (hpeq ▸ oraclePointComplexityGivenRat_le_cond hq)
end PointComplexity

section PointOracleAndMonotonicity
/-- Canonical set oracle encoding all shifted dyadic rational approximations of `x`. -/
noncomputable def pointOracle {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Set ℕ :=
  encodeFunOracle fun r ↦ encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)
/-- Definitional equality unfolding `Computability.pointOracle`. -/
lemma pointOracle_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    pointOracle x =
      encodeFunOracle fun r ↦ encodeRatVecBits (dyadicApprox (r + dyadicShift d) x) := by
  rfl
/-- Logarithmic self-complexity bound relative to `Computability.pointOracle x`. -/
theorem oraclePointComplexity_pointOracle_self (d : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      oraclePointComplexity (pointOracle x) r x ≤ 2 * Nat.log2 r + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexity_encodeFunOracle_le
  exact ⟨c, fun x r ↦ (oraclePointComplexity_le_dyadic (pointOracle x) r x).trans
    (hc (fun n ↦ encodeRatVecBits (dyadicApprox (n + dyadicShift d) x)) r)⟩
private lemma oraclePointComplexity_mono_of_cond {d : ℕ} {A B : Set ℕ}
    (h : ∃ c : ℕ, ∀ x y, oraclePrefixComplexityCond B x y ≤ oraclePrefixComplexityCond A x y + c) :
    ∃ c : ℕ, ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePointComplexity B r x ≤ oraclePointComplexity A r x + c := by
  obtain ⟨c, hc⟩ := h; refine ⟨c, fun r x ↦ ?_⟩
  obtain ⟨q, hq, hqeq⟩ := exists_ratVec_oraclePointComplexity_eq A r x
  have hmono := hc (encodeRatVecBits q) []; simp only [oraclePrefixComplexityCond_nil,
    hqeq] at hmono
  exact (oraclePointComplexity_le (A := B) hq).trans hmono
/-- Turing-reducibility monotonicity for `Computability.oraclePointComplexity`. -/
theorem oraclePointComplexity_mono_turingReducible {d : ℕ} {A B : Set ℕ}
    (h : TuringReducible A.oracle B.oracle) :
    ∃ c : ℕ, ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePointComplexity B r x ≤ oraclePointComplexity A r x + c :=
  oraclePointComplexity_mono_of_cond (oraclePrefixComplexityCond_mono_turingReducible h)
/-- Turing-join left monotonicity for `Computability.oraclePointComplexity`. -/
theorem oraclePointComplexity_turingJoin_left {d : ℕ} (A B : Set ℕ) :
    ∃ c : ℕ, ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePointComplexity (A.turingJoin B) r x ≤ oraclePointComplexity A r x + c :=
  oraclePointComplexity_mono_of_cond (oraclePrefixComplexityCond_turingJoin_left A B)
/-- Turing-join right monotonicity for `Computability.oraclePointComplexity`. -/
theorem oraclePointComplexity_turingJoin_right {d : ℕ} (A B : Set ℕ) :
    ∃ c : ℕ, ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePointComplexity (A.turingJoin B) r x ≤ oraclePointComplexity B r x + c :=
  oraclePointComplexity_mono_of_cond (oraclePrefixComplexityCond_turingJoin_right A B)
end PointOracleAndMonotonicity

section DyadicGridEquivalence
private def roundCoordTriple (m k off : ℕ) (t : Bool × ℕ × ℕ) : Bool × ℕ × ℕ :=
  ratNorm (signedAdd (signedAdd (signedFloorDivNat (t.1, t.2.1 * 2 ^ m) t.2.2) (false, off))
    (true, 2 ^ k)) (2 ^ m)
private lemma roundCoordTriple_eq {q : ℚ} {m k off : ℕ} {a : ℤ}
    (ha : ⌊(2 : ℚ) ^ m * q⌋ + (off : ℤ) - ((2 ^ k : ℕ) : ℤ) = a) :
    roundCoordTriple m k off (ratToTriple q) = ratToTriple ((a : ℚ) / (2 : ℚ) ^ m) := by
  have h2m : (2 : ℕ) ^ m ≠ 0 := by positivity
  have hden : (ratToTriple q).2.2 ≠ 0 := q.den_nz
  simp only [roundCoordTriple]
  rw [ratNorm_eq_ratToTriple _ h2m, signedToInt_signedAdd, signedToInt_signedAdd,
    signedToInt_signedFloorDivNat _ hden]
  have hnum : (signedToInt (ratToTriple q).1 ((ratToTriple q).2.1 * 2 ^ m) : ℚ) /
      ((ratToTriple q).2.2 : ℚ) = (2 : ℚ) ^ m * q := by
    rw [show signedToInt (ratToTriple q).1 ((ratToTriple q).2.1 * 2 ^ m) =
        signedToInt (ratToTriple q).1 (ratToTriple q).2.1 * (2 ^ m : ℕ) by
      cases (ratToTriple q).1 <;> simp [signedToInt], signedToInt_ratToTriple]
    simp only [ratToTriple, Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_div_right_comm, Rat.num_div_den, mul_comm]; norm_cast
  rw [hnum]; simp only [signedToInt, Bool.false_eq_true, ↓reduceIte]
  rw [show ⌊(2 : ℚ) ^ m * q⌋ + (off : ℤ) + -((2 ^ k : ℕ) : ℤ) = a by linarith,
    Rat.divInt_eq_div]; push_cast; rfl
private lemma primrec_roundCoordTriple :
    Primrec (fun p : (ℕ × ℕ × ℕ) × (Bool × ℕ × ℕ) ↦
      roundCoordTriple p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let P := (ℕ × ℕ × ℕ) × (Bool × ℕ × ℕ)
  have h2m : Primrec (fun p : P ↦ 2 ^ p.1.1) := primrec_two_pow.comp (Primrec.fst.comp Primrec.fst)
  have h2k : Primrec (fun p : P ↦ 2 ^ p.1.2.1) :=
    primrec_two_pow.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hoff : Primrec (fun p : P ↦ p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hfl : Primrec (fun p : P ↦ signedFloorDivNat (p.2.1, p.2.2.1 * 2 ^ p.1.1) p.2.2.2) :=
    primrec_signedFloorDivNat.comp ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) h2m))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact primrec_ratNorm.comp (primrec_signedAdd.comp
    (primrec_signedAdd.comp hfl ((Primrec.const false).pair hoff)) ((Primrec.const true).pair h2k))
    h2m
private def roundRatVecWord (d : ℕ) (w₁ w₂ u : List Bool) : List Bool :=
  let k := dyadicShift d; encodeTriples ((List.range d).map fun i ↦
    roundCoordTriple (ofBits w₁ + k) k (sliceBits w₂ (k + 2) i) (getTriple (decodeTriples u) i))
private lemma primrec_roundRatVecWord (d : ℕ) :
    Primrec (fun t : (List Bool × List Bool) × List Bool ↦
      roundRatVecWord d t.1.1 t.1.2 t.2) := by
  let k := dyadicShift d; let T := (List Bool × List Bool) × List Bool
  have hm : Primrec (fun ti : T × ℕ ↦ ofBits ti.1.1.1 + k) :=
    Primrec.nat_add.comp
      (primrec_ofBits.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const k)
  have hoff : Primrec (fun ti : T × ℕ ↦ sliceBits ti.1.1.2 (k + 2) ti.2) :=
    primrec_sliceBits.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.const (k + 2)).pair Primrec.snd))
  have htr : Primrec (fun ti : T × ℕ ↦ getTriple (decodeTriples ti.1.2) ti.2) :=
    primrec_getTriple.comp (primrec_decodeTriples.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact primrec_encodeTriples.comp (Primrec.list_map (Primrec.const (List.range d))
    (primrec_roundCoordTriple.comp ((hm.pair ((Primrec.const k).pair hoff)).pair htr)).to₂)
private lemma roundRatVecWord_of_offsets {d : ℕ} {q : Fin d → ℚ} {r : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {off : Fin d → ℕ}
    (hoff_lt : ∀ i, off i < 2 ^ (dyadicShift d + 2))
    (hoff_eq : ∀ i, ⌊(2 : ℚ) ^ (r + dyadicShift d) * q i⌋ + (off i : ℤ) -
        ((2 ^ dyadicShift d : ℕ) : ℤ) = ⌊(2 : ℝ) ^ (r + dyadicShift d) * x i⌋) :
    roundRatVecWord d r.bits (packFixed (dyadicShift d + 2) off) (encodeRatVecBits q) =
      encodeRatVecBits (dyadicApprox (r + dyadicShift d) x) := by
  simp only [roundRatVecWord, decodeTriples_encodeRatVecBits, encodeTriples, ofBits_bits]
  rw [encodeRatVecBits]; congr 2; refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  let idx : Fin d := ⟨i, by simpa using h₁⟩
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, getTriple]
  rw [ofFn_getElem?_getD _ _ idx, unpack_packFixed _ off idx (hoff_lt idx)]
  exact roundCoordTriple_eq (hoff_eq idx)
private lemma exists_offset_word_roundRatVec {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {q : Fin d → ℚ} {r : ℕ} (hq : dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r) :
    ∃ w₂ : List Bool, w₂.length = d * (dyadicShift d + 2) ∧
      roundRatVecWord d r.bits w₂ (encodeRatVecBits q) =
        encodeRatVecBits (dyadicApprox (r + dyadicShift d) x) := by
  let k := dyadicShift d; let m := r + k; let bw := k + 2
  have hoff_spec : ∀ i : Fin d, ∃ off : ℕ, off < 2 ^ bw ∧
      ⌊(2 : ℚ) ^ m * q i⌋ + (off : ℤ) - ((2 ^ k : ℕ) : ℤ) = ⌊(2 : ℝ) ^ m * x i⌋ := fun i ↦ by
    have hci : |x i - (q i : ℝ)| < (2 : ℝ)⁻¹ ^ r :=
      lt_of_le_of_lt (by rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - ratVecToEuclidean q) i) hq
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hcoord : |(2 : ℝ) ^ m * x i - (2 : ℝ) ^ m * (q i : ℝ)| < (2 : ℝ) ^ k := by
      have hmul := mul_lt_mul_of_pos_left hci h2m
      rw [show (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ r = (2 : ℝ) ^ k by
        simp only [m, pow_add, inv_pow]; field_simp] at hmul
      rwa [← mul_sub, abs_mul, abs_of_pos h2m]
    have hb1 : ((⌊(2 : ℚ) ^ m * q i⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ m * (q i : ℝ) := by
      exact_mod_cast Int.floor_le ((2 : ℚ) ^ m * q i)
    have hb2 : (2 : ℝ) ^ m * (q i : ℝ) < ((⌊(2 : ℚ) ^ m * q i⌋ : ℤ) : ℝ) + 1 := by
      exact_mod_cast Int.lt_floor_add_one ((2 : ℚ) ^ m * q i)
    have hc := abs_lt.mp hcoord
    have hup : ⌊(2 : ℝ) ^ m * x i⌋ < ⌊(2 : ℚ) ^ m * q i⌋ + 1 + ((2 ^ k : ℕ) : ℤ) :=
      Int.cast_lt (R := ℝ).mp (by push_cast; linarith [Int.floor_le ((2 : ℝ) ^ m * x i)])
    have hlo : ⌊(2 : ℚ) ^ m * q i⌋ < ⌊(2 : ℝ) ^ m * x i⌋ + 1 + ((2 ^ k : ℕ) : ℤ) :=
      Int.cast_lt (R := ℝ).mp (by push_cast; linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * x i)])
    refine ⟨(⌊(2 : ℝ) ^ m * x i⌋ - ⌊(2 : ℚ) ^ m * q i⌋ + ((2 ^ k : ℕ) : ℤ)).toNat, ?_, by omega⟩
    have : 0 < 2 ^ k := by positivity
    have hpow : 2 * 2 ^ k < 2 ^ bw := by simp only [bw, pow_add]; omega
    omega
  choose off hoff_lt hoff_eq using hoff_spec
  exact ⟨packFixed bw off, length_packFixed bw off, roundRatVecWord_of_offsets hoff_lt hoff_eq⟩

/-- Dyadic grid equivalence (unconditional). -/
theorem dyadicApprox_complexity_le_oraclePointComplexity_add_log (d : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePrefixComplexity A (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) ≤
        oraclePointComplexity A r x + 2 * Nat.log2 (r + 2) + c := by
  obtain ⟨cT, hcT⟩ := oraclePrefixComplexityCond_prepend_transform_le
    (f := roundRatVecWord d) (g := fun _ _ y ↦ y) (primrec_roundRatVecWord d) Primrec.snd
  refine ⟨2 * (d * (dyadicShift d + 2)) + cT + 2, fun A r x ↦ ?_⟩
  obtain ⟨q, hq, hqeq⟩ := exists_ratVec_oraclePointComplexity_eq A r x
  obtain ⟨w₂, hw₂_len, hround⟩ := exists_offset_word_roundRatVec hq
  have hle := hcT A r.bits w₂ (encodeRatVecBits q) []
  simp only [oraclePrefixComplexityCond_nil, hround, hqeq] at hle
  have := length_bits_le_log2_add_one r; have := log2_mono (show r ≤ r + 2 by omega); omega
/-- Dyadic grid equivalence (conditional upper bound). -/
theorem dyadic_cond_le_oraclePointComplexityCond (d d' : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r s : ℕ) (x : EuclideanSpace ℝ (Fin d))
      (y : EuclideanSpace ℝ (Fin d')),
      oraclePrefixComplexityCond A
          (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x))
          (encodeRatVecBits (dyadicApprox (s + dyadicShift d') y)) ≤
        oraclePointComplexityCond A r s x y + 2 * Nat.log2 (r + 2) + c := by
  obtain ⟨cT, hcT⟩ := oraclePrefixComplexityCond_prepend_transform_le
    (f := roundRatVecWord d) (g := fun _ _ y ↦ y) (primrec_roundRatVecWord d) Primrec.snd
  refine ⟨2 * (d * (dyadicShift d + 2)) + cT + 2, fun A r s x y ↦ ?_⟩
  let qy := dyadicApprox (s + dyadicShift d') y
  obtain ⟨p, hp, hpeq⟩ := exists_ratVec_oraclePointComplexityGivenRat_eq A r x qy
  obtain ⟨w₂, hw₂_len, hround⟩ := exists_offset_word_roundRatVec hp
  have hle := hcT A r.bits w₂ (encodeRatVecBits p) (encodeRatVecBits qy)
  rw [hround, hpeq] at hle; dsimp only [qy] at hle
  have hcond := oraclePointComplexityGivenRat_le_cond (A := A) (r := r) (x := x)
    (dist_dyadicApprox_lt y s)
  have := length_bits_le_log2_add_one r; have := log2_mono (show r ≤ r + 2 by omega); omega
/-- Dyadic grid equivalence (conditional lower bound). -/
theorem oraclePointComplexityCond_le_dyadic_cond (d d' : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r s : ℕ) (x : EuclideanSpace ℝ (Fin d))
      (y : EuclideanSpace ℝ (Fin d')),
      oraclePointComplexityCond A r s x y ≤
        oraclePrefixComplexityCond A
          (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x))
          (encodeRatVecBits (dyadicApprox (s + dyadicShift d') y)) +
        2 * Nat.log2 (s + 2) + c := by
  obtain ⟨cT, hcT⟩ := oraclePrefixComplexityCond_prepend_transform_le
    (f := fun _ _ x ↦ x) (g := roundRatVecWord d') Primrec.snd (primrec_roundRatVecWord d')
  refine ⟨2 * (d' * (dyadicShift d' + 2)) + cT + 2, fun A r s x y ↦
    oraclePointComplexityCond_le_of_forall fun q hq ↦ ?_⟩
  obtain ⟨w₂, hw₂_len, hround⟩ := exists_offset_word_roundRatVec hq
  refine ⟨dyadicApprox (r + dyadicShift d) x, dist_dyadicApprox_lt x r, ?_⟩
  have hle := hcT A s.bits w₂ (encodeRatVecBits (dyadicApprox (r +
    dyadicShift d) x)) (encodeRatVecBits q)
  rw [hround] at hle
  have := length_bits_le_log2_add_one s; have := log2_mono (show s ≤ s + 2 by omega); omega

private def splitAndRoundPairWord (m n : ℕ) (w₁ w₂ u : List Bool) : List Bool :=
  let L := decodeTriples u; let bx := m * (dyadicShift m + 2)
  pairStrings (roundRatVecWord n w₁ (w₂.drop bx) (encodeTriples (L.drop m)))
    (roundRatVecWord m w₁ (w₂.take bx) (encodeTriples (L.take m)))
private lemma primrec_splitAndRoundPairWord (m n : ℕ) :
    Primrec (fun t : (List Bool × List Bool) × List Bool ↦
      splitAndRoundPairWord m n t.1.1 t.1.2 t.2) := by
  let T := (List Bool × List Bool) × List Bool; let bx := m * (dyadicShift m + 2)
  have hw₁ : Primrec (fun t : T ↦ t.1.1) := Primrec.fst.comp Primrec.fst
  have hw₂ : Primrec (fun t : T ↦ t.1.2) := Primrec.snd.comp Primrec.fst
  have hL : Primrec (fun t : T ↦ decodeTriples t.2) := primrec_decodeTriples.comp Primrec.snd
  have hux : Primrec (fun t : T ↦ encodeTriples ((decodeTriples t.2).take m)) :=
    primrec_encodeTriples.comp (Primrec.list_take.comp (Primrec.const m) hL)
  have huy : Primrec (fun t : T ↦ encodeTriples ((decodeTriples t.2).drop m)) :=
    primrec_encodeTriples.comp (Primrec.list_drop.comp (Primrec.const m) hL)
  exact primrec_pairStrings.comp <|
    ((primrec_roundRatVecWord n).comp
      ((hw₁.pair (Primrec.list_drop.comp (Primrec.const bx) hw₂)).pair huy)).pair
      ((primrec_roundRatVecWord m).comp
        ((hw₁.pair (Primrec.list_take.comp (Primrec.const bx) hw₂)).pair hux))

/-- Dyadic grid equivalence for pairs (upper bound on pair of dyadic approximations). -/
theorem dyadicApprox_pair_complexity_le (m n : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)),
      oraclePrefixComplexityPair A
          (encodeRatVecBits (dyadicApprox (r + dyadicShift n) y))
          (encodeRatVecBits (dyadicApprox (r + dyadicShift m) x)) ≤
        oraclePointComplexity A r (pairEuclidean x y) + 2 * Nat.log2 (r + 2) + c := by
  obtain ⟨cT, hcT⟩ := oraclePrefixComplexityCond_prepend_transform_le
    (f := splitAndRoundPairWord m n) (g := fun _ _ y ↦ y)
    (primrec_splitAndRoundPairWord m n) Primrec.snd
  refine ⟨2 * (m * (dyadicShift m + 2) + n * (dyadicShift n + 2)) + cT + 2, fun A r x y ↦ ?_⟩
  obtain ⟨q, hq, hqeq⟩ := exists_ratVec_oraclePointComplexity_eq A r (pairEuclidean x y)
  let qx : Fin m → ℚ := fun i ↦ q (Fin.castAdd n i)
  let qy : Fin n → ℚ := fun j ↦ q (Fin.natAdd m j)
  have hq_app : q = Fin.append qx qy := by
    funext k; refine Fin.addCases (fun i ↦ by simp [qx]) (fun j ↦ by simp [qy]) k
  rw [hq_app, ← pairEuclidean_ratVecToEuclidean] at hq
  obtain ⟨wx, hwx_len, hrx⟩ := exists_offset_word_roundRatVec
    (lt_of_le_of_lt (dist_left_le_dist_pairEuclidean x _ y _) hq)
  obtain ⟨wy, hwy_len, hry⟩ := exists_offset_word_roundRatVec
    (lt_of_le_of_lt (dist_right_le_dist_pairEuclidean x _ y _) hq)
  have hsplit : (List.ofFn fun k : Fin (m + n) ↦ ratToTriple (q k)) =
      (List.ofFn fun i : Fin m ↦ ratToTriple (qx i)) ++
        (List.ofFn fun j : Fin n ↦ ratToTriple (qy j)) := by
    rw [hq_app, ← ofFn_append]; congr 1; funext k
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  have heval : splitAndRoundPairWord m n r.bits (wx ++ wy) (encodeRatVecBits q) =
      pairStrings (encodeRatVecBits (dyadicApprox (r + dyadicShift n) y))
        (encodeRatVecBits (dyadicApprox (r + dyadicShift m) x)) := by
    simp only [splitAndRoundPairWord, decodeTriples_encodeRatVecBits, hsplit,
      List.take_left' (show (List.ofFn fun i : Fin m ↦ ratToTriple (qx i)).length = m by simp),
      List.drop_left' (show (List.ofFn fun i : Fin m ↦ ratToTriple (qx i)).length = m by simp),
      ← hwx_len, List.take_left, List.drop_left]
    exact congr_arg₂ pairStrings hry hrx
  have hle := hcT A r.bits (wx ++ wy) (encodeRatVecBits q) []
  simp only [oraclePrefixComplexityCond_nil, heval, ← oraclePrefixComplexityPair_def, hqeq,
    List.length_append, hwx_len, hwy_len] at hle
  have := length_bits_le_log2_add_one r; have := log2_mono (show r ≤ r + 2 by omega); omega
/-- Dyadic grid equivalence for pairs (upper bound on point complexity of a pair). -/
theorem oraclePointComplexity_pair_le_dyadicApprox_pair (m n : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)),
      oraclePointComplexity A r (pairEuclidean x y) ≤
        oraclePrefixComplexityPair A
          (encodeRatVecBits (dyadicApprox (r + dyadicShift n) y))
          (encodeRatVecBits (dyadicApprox (r + dyadicShift m) x)) +
        2 * Nat.log2 (r + 2) + c := by
  let concatFn : List Bool → List Bool := fun u ↦
    ((splitSelfDelim u).map fun p ↦ encodeTriples (decodeTriples p.2 ++ decodeTriples p.1)).getD []
  have hconcat_prim : Primrec concatFn :=
    Primrec.option_getD_default.comp <| Primrec.option_map primrec_splitSelfDelim <|
      (primrec_encodeTriples.comp <| Primrec.list_append.comp
        (primrec_decodeTriples.comp (Primrec.snd.comp Primrec.snd))
        (primrec_decodeTriples.comp (Primrec.fst.comp Primrec.snd))).to₂
  obtain ⟨c, hc⟩ := oraclePrefixComplexityCond_map_le hconcat_prim.to_comp
  refine ⟨c, fun A r x y ↦ ?_⟩
  let qx := dyadicApprox (r + dyadicShift m) x; let qy := dyadicApprox (r + dyadicShift n) y
  have hdist : dist (pairEuclidean x y) (ratVecToEuclidean (Fin.append qx qy)) < (2 : ℝ)⁻¹ ^ r := by
    rw [← pairEuclidean_ratVecToEuclidean]
    linarith [dist_dyadicApprox_lt_half x r, dist_dyadicApprox_lt_half y r,
      dist_pairEuclidean_le_add x (ratVecToEuclidean qx) y (ratVecToEuclidean qy)]
  have hconcat_eq : concatFn (pairStrings (encodeRatVecBits qy) (encodeRatVecBits qx)) =
      encodeRatVecBits (Fin.append qx qy) := by
    simp only [concatFn, splitSelfDelim_pairStrings, Option.map_some, Option.getD_some,
      decodeTriples_encodeRatVecBits, encodeTriples]
    rw [encodeRatVecBits, ← ofFn_append]; congr 3; funext k
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  have h1 := oraclePointComplexity_le (A := A) hdist
  have h2 := hc A (pairStrings (encodeRatVecBits qy) (encodeRatVecBits qx)) []
  simp only [oraclePrefixComplexityCond_nil, hconcat_eq, ← oraclePrefixComplexityPair_def] at h2
  dsimp only [qx, qy] at h1 h2; omega
/-- Coarser dyadic approximations are computable from finer ones given the coarser precision `s`. -/
theorem dyadicApprox_of_finer_le (d : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r s : ℕ) (x : EuclideanSpace ℝ (Fin d)), s ≤ r →
      oraclePrefixComplexityPair A
          (encodeRatVecBits (dyadicApprox (s + dyadicShift d) x))
          (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) ≤
        oraclePrefixComplexity A (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) +
        2 * Nat.log2 (s + 2) + c := by
  obtain ⟨cT, hcT⟩ := oraclePrefixComplexityCond_prepend_transform_le
    (f := fun w₁ w₂ u ↦ pairStrings (roundRatVecWord d w₁ w₂ u) u) (g := fun _ _ y ↦ y)
    (primrec_pairStrings.comp ((primrec_roundRatVecWord d).pair Primrec.snd)) Primrec.snd
  refine ⟨2 * (d * (dyadicShift d + 2)) + cT + 2, fun A r s x hsr ↦ ?_⟩
  let qr := dyadicApprox (r + dyadicShift d) x
  have hfloor_eq : ∀ i : Fin d,
      ⌊(2 : ℚ) ^ (s + dyadicShift d) * qr i⌋ = ⌊(2 : ℝ) ^ (s + dyadicShift d) * x i⌋ := fun i ↦ by
    have hpow_q : (2 : ℚ) ^ (r + dyadicShift d) =
        (2 : ℚ) ^ (s + dyadicShift d) * ((2 ^ (r - s) : ℕ) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
    have hprod : (2 : ℚ) ^ (s + dyadicShift d) * qr i =
        (⌊(2 : ℝ) ^ (r + dyadicShift d) * x i⌋ : ℚ) / ((2 ^ (r - s) : ℕ) : ℚ) := by
      simp only [qr, dyadicApprox, hpow_q]; field_simp
    have hreal : (2 : ℝ) ^ (s + dyadicShift d) * x i =
        ((2 : ℝ) ^ (r + dyadicShift d) * x i) / ((2 ^ (r - s) : ℕ) : ℝ) := by
      rw [show (2 : ℝ) ^ (r + dyadicShift d) =
          (2 : ℝ) ^ (s + dyadicShift d) * ((2 ^ (r - s) : ℕ) : ℝ) by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega]; field_simp
    rw [hprod, Int.floor_div_natCast, Int.floor_intCast, hreal, Int.floor_div_natCast]
  have h2k_lt : 2 ^ dyadicShift d < 2 ^ (dyadicShift d + 2) := by
    have : 0 < 2 ^ dyadicShift d := by positivity
    rw [pow_add]; omega
  let w₂ := packFixed (dyadicShift d + 2) (fun _ : Fin d ↦ 2 ^ dyadicShift d)
  have hround : roundRatVecWord d s.bits w₂ (encodeRatVecBits qr) =
      encodeRatVecBits (dyadicApprox (s + dyadicShift d) x) :=
    roundRatVecWord_of_offsets (fun _ ↦ h2k_lt) (fun i ↦ by rw [hfloor_eq i]; omega)
  have hle := hcT A s.bits w₂ (encodeRatVecBits qr) []
  simp only [oraclePrefixComplexityCond_nil, hround, ← oraclePrefixComplexityPair_def, w₂,
    length_packFixed] at hle
  dsimp only [qr] at hle
  have := length_bits_le_log2_add_one s; have := log2_mono (show s ≤ s + 2 by omega); omega

private def parseDyadicGrid (d : ℕ) (p : List Bool) : Option (List Bool) :=
  (splitSelfDelim p).bind fun rPair ↦ (splitSelfDelim rPair.2).bind fun wPair ↦
    if wPair.2.length = d + d * ofBits wPair.1 then
      some (encodeTriples ((List.range d).map fun i ↦
        ratNorm (((wPair.2.take d)[i]?).getD false, sliceBits (wPair.2.drop d) (ofBits wPair.1) i)
          (2 ^ (ofBits rPair.1 + dyadicShift d))))
    else none
private lemma primrec_parseDyadicGrid (d : ℕ) : Primrec (parseDyadicGrid d) := by
  let k := dyadicShift d; let P := (List Bool × List Bool) × (List Bool × List Bool)
  have hw : Primrec (fun rw : P ↦ ofBits rw.2.1) :=
    primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)
  have h2m : Primrec (fun rw : P ↦ 2 ^ (ofBits rw.1.1 + k)) :=
    primrec_two_pow.comp
      (Primrec.nat_add.comp (primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const k))
  have hpay : Primrec (fun rw : P ↦ rw.2.2) := Primrec.snd.comp Primrec.snd
  have hs : Primrec (fun rwi : P × ℕ ↦ ((rwi.1.2.2.take d)[rwi.2]?).getD false) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp
      (Primrec.list_take.comp (Primrec.const d) (hpay.comp Primrec.fst)) Primrec.snd)
      (Primrec.const false)
  have ha : Primrec (fun rwi : P × ℕ ↦ sliceBits (rwi.1.2.2.drop d) (ofBits rwi.1.2.1) rwi.2) :=
    primrec_sliceBits.comp ((Primrec.list_drop.comp (Primrec.const d) (hpay.comp Primrec.fst)).pair
      ((hw.comp Primrec.fst).pair Primrec.snd))
  have hstep : Primrec₂ (fun (rw : P) (i : ℕ) ↦ ratNorm (((rw.2.2.take d)[i]?).getD false,
      sliceBits (rw.2.2.drop d) (ofBits rw.2.1) i) (2 ^ (ofBits rw.1.1 + k))) :=
    (primrec_ratNorm.comp (hs.pair ha) (h2m.comp Primrec.fst)).to₂
  have hcond : PrimrecPred (fun rw : P ↦ rw.2.2.length = d + d * ofBits rw.2.1) :=
    Primrec.eq.comp (Primrec.list_length.comp hpay)
      (Primrec.nat_add.comp (Primrec.const d) (Primrec.nat_mul.comp (Primrec.const d) hw))
  have hinner : Primrec₂ (fun (rPair wPair : List Bool × List Bool) ↦
      if wPair.2.length = d + d * ofBits wPair.1 then
        some (encodeTriples ((List.range d).map fun i ↦ ratNorm (((wPair.2.take d)[i]?).getD false,
          sliceBits (wPair.2.drop d) (ofBits wPair.1) i) (2 ^ (ofBits rPair.1 + k))))
      else none) :=
    (Primrec.ite hcond (Primrec.option_some.comp (primrec_encodeTriples.comp
      (Primrec.list_map (Primrec.const (List.range d)) hstep))) (Primrec.const none)).to₂
  exact Primrec.option_bind primrec_splitSelfDelim <|
    Primrec.option_bind (primrec_splitSelfDelim.comp (Primrec.snd.comp Primrec.snd))
      (hinner.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

/-- Dimension upper bound for the complexity of shifted dyadic approximations. -/
theorem oraclePrefixComplexity_dyadicApprox_le (d : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePrefixComplexity A (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) ≤
        d * r + d * Nat.log2 (Nat.ceil ‖x‖ + 2) + 2 * Nat.log2 (r + 2) +
        2 * Nat.log2 (r + Nat.log2 (Nat.ceil ‖x‖ + 2) + 4) + c := by
  have hpf_grid : IsPrefixFree {p : List Bool | (parseDyadicGrid d p).isSome} :=
    isPrefixFree_twoSelfDelim_len (fun _ w ↦ d + d * ofBits w) fun r w pay ↦
      encodeTriples ((List.range d).map fun i ↦ ratNorm (((pay.take d)[i]?).getD false,
        sliceBits (pay.drop d) (ofBits w) i) (2 ^ (ofBits r + dyadicShift d)))
  obtain ⟨cP, hcP⟩ := exists_const_oraclePrefixComplexity_of_primrec_parser
    (primrec_parseDyadicGrid d) hpf_grid
  let k := dyadicShift d; refine ⟨cP + 2 * k + d * (k + 2) + 6, fun A r x ↦ ?_⟩
  let m := r + k; let N := Nat.ceil ‖x‖; let L := Nat.log2 (N + 2); let w := r + k + L + 1
  have hmag_lt : ∀ i : Fin d, (⌊(2 : ℝ) ^ m * x i⌋).natAbs < 2 ^ w := fun i ↦ by
    set a : ℤ := ⌊(2 : ℝ) ^ m * x i⌋
    have hxi : |x i| ≤ (N : ℝ) :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans (Nat.le_ceil _)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have ha_lt : (a.natAbs : ℝ) < (2 : ℝ) ^ m * ((N : ℝ) + 2) := by
      rcases le_or_gt 0 a with hnn | hneg
      · have heq : (a.natAbs : ℝ) = (a : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hnn]
        linarith [Int.floor_le ((2 : ℝ) ^ m * x i),
          mul_le_mul_of_nonneg_left ((le_abs_self (x i)).trans hxi) (le_of_lt h2m_pos)]
      · have heq : (a.natAbs : ℝ) = -(a : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), show (a.natAbs : ℤ) = -a by omega, Int.cast_neg]
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * x i),
          mul_le_mul_of_nonneg_left (neg_le_of_abs_le hxi) (le_of_lt h2m_pos)]
    have ha_nat : a.natAbs < 2 ^ m * (N + 2) := by exact_mod_cast ha_lt
    have hmul : 2 ^ m * (N + 2) < 2 ^ m * 2 ^ (L + 1) :=
      Nat.mul_lt_mul_of_pos_left (lt_two_pow_log2_succ (N + 2)) (by positivity)
    exact (ha_nat.trans hmul).trans_eq (by rw [← pow_add]; simp only [m, w, L, add_assoc])
  let signs : List Bool := (List.finRange d).map fun i ↦ decide (⌊(2 : ℝ) ^ m * x i⌋ < 0)
  let mags : List Bool := packFixed w fun i ↦ (⌊(2 : ℝ) ^ m * x i⌋).natAbs
  have hsigns_len : signs.length = d := by simp [signs]
  let p : List Bool := selfDelim r.bits ++ (selfDelim w.bits ++ (signs ++ mags))
  have hparse : parseDyadicGrid d p = some (encodeRatVecBits (dyadicApprox m x)) := by
    simp only [p, parseDyadicGrid, splitSelfDelim_append, Option.bind_some, ofBits_bits,
      List.length_append, hsigns_len, mags, length_packFixed, ↓reduceIte,
      List.take_left' hsigns_len, List.drop_left' hsigns_len, encodeTriples, encodeRatVecBits]
    congr 3; refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
    let idx : Fin d := ⟨i, by simpa using h₁⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hsi_get : (signs[i]?).getD false = decide (⌊(2 : ℝ) ^ m * x idx⌋ < 0) := by
      rw [List.getElem?_eq_getElem (hsigns_len.symm ▸ idx.2), Option.getD_some]; simp [signs, idx]
    rw [hsi_get, unpack_packFixed w _ idx (hmag_lt idx), ratNorm_eq_ratToTriple _ (by positivity)]
    rw [show signedToInt (decide (⌊(2 : ℝ) ^ m * x idx⌋ < 0))
        (⌊(2 : ℝ) ^ m * x idx⌋).natAbs = ⌊(2 : ℝ) ^ m * x idx⌋ by
      simp only [signedToInt, decide_eq_true_eq]; split_ifs <;> omega, Rat.divInt_eq_div]
    push_cast; rfl
  have hle := hcP A p (encodeRatVecBits (dyadicApprox m x)) [] hparse
  rw [oraclePrefixComplexityCond_nil] at hle
  have hplen : p.length = 2 * r.bits.length + 1 + (2 * w.bits.length + 1 + (d + d * w)) := by
    simp [p, length_selfDelim, hsigns_len, mags, length_packFixed]
  have := length_bits_le_log2_add_one r; have := length_bits_le_log2_add_one w
  have := log2_mono (show r ≤ r + 2 by omega)
  have hw_log : Nat.log2 w ≤ Nat.log2 (r + L + 4) + k := by
    have h1k : 1 + k ≤ 2 ^ k := by
      induction k with | zero => simp | succ j ih => rw [pow_succ]; omega
    exact (log2_mono ((show w ≤ (r + L + 4) * (1 + k) by dsimp only [w]; nlinarith).trans
      (Nat.mul_le_mul_left _ h1k))).trans (by rw [log2_mul_two_pow (by omega) k])
  have hdw : d * w = d * r + d * L + d * (k + 1) := by dsimp only [w]; ring
  have hdk : d + d * (dyadicShift d + 1) = d * (dyadicShift d + 2) := by ring
  dsimp only [m, L, N, k] at hle hw_log hdw ⊢; omega

/-- Dimension upper bound for unconditional relativized point Kolmogorov complexity. -/
theorem oraclePointComplexity_le_dim_mul_add_log (d : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      oraclePointComplexity A r x ≤
        d * r + d * Nat.log2 (Nat.ceil ‖x‖ + 2) + 2 * Nat.log2 (r + 2) +
        2 * Nat.log2 (r + Nat.log2 (Nat.ceil ‖x‖ + 2) + 4) + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexity_dyadicApprox_le d
  exact ⟨c, fun A r x ↦ (oraclePointComplexity_le_dyadic A r x).trans (hc A r x)⟩
end DyadicGridEquivalence

section GeometricAndArithmeticBounds
private def affineCombTriple (tx tz tt : Bool × ℕ × ℕ) : Bool × ℕ × ℕ :=
  ratNorm (signedAdd (signedMul (tx.1, tx.2.1) (false, tt.2.2 * tz.2.2))
    (signedMul (signedMul (tt.1, tt.2.1) (tz.1, tz.2.1)) (false, tx.2.2)))
    (tx.2.2 * (tt.2.2 * tz.2.2))
private lemma affineCombTriple_eq (qx qz qt : ℚ) :
    affineCombTriple (ratToTriple qx) (ratToTriple qz) (ratToTriple qt) =
      ratToTriple (qx + qt * qz) := by
  have hx := qx.den_nz; have hz := qz.den_nz; have ht := qt.den_nz
  have hden : (ratToTriple qx).2.2 * ((ratToTriple qt).2.2 * (ratToTriple qz).2.2) ≠ 0 :=
    mul_ne_zero hx (mul_ne_zero ht hz)
  simp only [affineCombTriple]
  rw [ratNorm_eq_ratToTriple _ hden, signedToInt_signedAdd, signedToInt_signedMul,
    signedToInt_signedMul, signedToInt_signedMul, signedToInt_ratToTriple, signedToInt_ratToTriple,
    signedToInt_ratToTriple]
  simp only [signedToInt, Bool.false_eq_true, ↓reduceIte, Rat.divInt_eq_div]
  congr 1; simp only [ratToTriple]
  conv_rhs => rw [← Rat.num_div_den qx, ← Rat.num_div_den qz, ← Rat.num_div_den qt]
  push_cast; field_simp [hx, hz, ht]
private lemma primrec_affineCombTriple :
    Primrec (fun p : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) ↦
      affineCombTriple p.1 p.2.1 p.2.2) := by
  let P := (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)
  have htx1 : Primrec (fun p : P ↦ (p.1.1, p.1.2.1)) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have htxd : Primrec (fun p : P ↦ p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htz1 : Primrec (fun p : P ↦ (p.2.1.1, p.2.1.2.1)) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have htzd : Primrec (fun p : P ↦ p.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have htt1 : Primrec (fun p : P ↦ (p.2.2.1, p.2.2.2.1)) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have httd : Primrec (fun p : P ↦ p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdtz : Primrec (fun p : P ↦ p.2.2.2.2 * p.2.1.2.2) := Primrec.nat_mul.comp httd htzd
  have hnum := primrec_signedAdd.comp
    (primrec_signedMul.comp htx1 ((Primrec.const false).pair hdtz))
    (primrec_signedMul.comp (primrec_signedMul.comp htt1 htz1) ((Primrec.const false).pair htxd))
  exact primrec_ratNorm.comp hnum (Primrec.nat_mul.comp htxd hdtz)
private def affineCombInner (d : ℕ) (ux : List Bool) (tz : List Bool × List Bool) : List Bool :=
  encodeTriples ((List.range d).map fun i ↦ affineCombTriple (getTriple (decodeTriples ux) i)
    (getTriple (decodeTriples tz.2) i) (getTriple (decodeTriples tz.1) 0))
private def affineCombWord (d : ℕ) (u : List Bool) : List Bool :=
  ((splitSelfDelim u).bind fun xr ↦ (splitSelfDelim xr.2).map (affineCombInner d xr.1)).getD []
private lemma primrec_affineCombWord (d : ℕ) : Primrec (affineCombWord d) := by
  let P := List Bool × (List Bool × List Bool)
  have hxi : Primrec (fun pi : P × ℕ ↦ getTriple (decodeTriples pi.1.1) pi.2) :=
    primrec_getTriple.comp (primrec_decodeTriples.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hzi : Primrec (fun pi : P × ℕ ↦ getTriple (decodeTriples pi.1.2.2) pi.2) :=
    primrec_getTriple.comp
      (primrec_decodeTriples.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  have hti : Primrec (fun pi : P × ℕ ↦ getTriple (decodeTriples pi.1.2.1) 0) :=
    primrec_getTriple.comp (primrec_decodeTriples.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 0)
  have hstep : Primrec₂ (fun (p : P) (i : ℕ) ↦ affineCombTriple (getTriple (decodeTriples p.1) i)
      (getTriple (decodeTriples p.2.2) i) (getTriple (decodeTriples p.2.1) 0)) :=
    (primrec_affineCombTriple.comp (hxi.pair (hzi.pair hti))).to₂
  have hinner : Primrec₂ (affineCombInner d) :=
    (primrec_encodeTriples.comp (Primrec.list_map (Primrec.const (List.range d)) hstep)).to₂
  exact Primrec.option_getD_default.comp <| Primrec.option_bind primrec_splitSelfDelim <|
    Primrec.option_map (primrec_splitSelfDelim.comp (Primrec.snd.comp Primrec.snd))
      (hinner.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

/-- Geometric complexity bound for an affine combination $x + t z$ relative to
$A \oplus \mathrm{pointOracle}(x)$. -/
theorem oraclePointComplexity_add_smul_le (d : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x z : EuclideanSpace ℝ (Fin d)) (t : ℝ) (k₁ k₂ : ℕ),
      0 ≤ t → ‖z‖ + 1 ≤ (2 : ℝ) ^ k₁ → t + 1 ≤ (2 : ℝ) ^ k₂ →
      ∀ r : ℕ,
        oraclePointComplexity (A.turingJoin (pointOracle x)) r (x + t • z) ≤
          oraclePointComplexity (A.turingJoin (pointOracle x)) (r + k₁ + 2) (realToEuclid1 t) +
          oraclePointComplexity (A.turingJoin (pointOracle x)) (r + k₂ + 2) z +
          2 * Nat.log2 (r + 2) + c := by
  obtain ⟨cMap, hcMap⟩ := oraclePrefixComplexityCond_map_le (primrec_affineCombWord d).to_comp
  obtain ⟨cPair, hcPair⟩ := oraclePrefixComplexityPair_le_add_uncond
  obtain ⟨cLook, hcLook⟩ := oraclePrefixComplexity_encodeFunOracle_le
  obtain ⟨cJoin, hcJoin⟩ := oraclePrefixComplexityCond_turingJoin_right_uniform
  refine ⟨cMap + 2 * cPair + cLook + cJoin, fun A x z t k₁ k₂ ht hz_bd ht_bd r ↦ ?_⟩
  let B : Set ℕ := A.turingJoin (pointOracle x); let qx := dyadicApprox (r + 2 + dyadicShift d) x
  obtain ⟨qt, hqt_dist, hqt_eq⟩ :=
    exists_ratVec_oraclePointComplexity_eq B (r + k₁ + 2) (realToEuclid1 t)
  obtain ⟨qz, hqz_dist, hqz_eq⟩ := exists_ratVec_oraclePointComplexity_eq B (r + k₂ + 2) z
  let q : Fin d → ℚ := fun i ↦ qx i + qt 0 * qz i
  have hdist : dist (x + t • z) (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r := by
    rw [dist_eq_norm, show ratVecToEuclidean q =
        ratVecToEuclidean qx + (qt 0 : ℝ) • ratVecToEuclidean qz by ext i; simp [q],
      show (x + t • z) - (ratVecToEuclidean qx + (qt 0 : ℝ) • ratVecToEuclidean qz) =
        (x - ratVecToEuclidean qx) + (t - (qt 0 : ℝ)) • z +
          (qt 0 : ℝ) • (z - ratVecToEuclidean qz) by rw [sub_smul, smul_sub]; abel]
    have htri : ‖(x - ratVecToEuclidean qx) + (t - (qt 0 : ℝ)) • z +
        (qt 0 : ℝ) • (z - ratVecToEuclidean qz)‖ ≤ ‖x - ratVecToEuclidean qx‖ +
        |t - (qt 0 : ℝ)| * ‖z‖ + |(qt 0 : ℝ)| * ‖z - ratVecToEuclidean qz‖ := by
      have h1 := norm_add_le ((x - ratVecToEuclidean qx) + (t - (qt 0 : ℝ)) • z)
        ((qt 0 : ℝ) • (z - ratVecToEuclidean qz))
      have h2 := norm_add_le (x - ratVecToEuclidean qx) ((t - (qt 0 : ℝ)) • z)
      simp only [norm_smul, Real.norm_eq_abs] at h1 h2; linarith
    have h1 : ‖x - ratVecToEuclidean qx‖ < (2 : ℝ)⁻¹ ^ (r + 2) := by
      rw [← dist_eq_norm]; exact dist_dyadicApprox_lt x (r + 2)
    have ht_diff : |t - (qt 0 : ℝ)| < (2 : ℝ)⁻¹ ^ (r + k₁ + 2) := by
      simpa [dist_realToEuclid1_ratVecToEuclidean] using hqt_dist
    have hz_diff : ‖z - ratVecToEuclidean qz‖ < (2 : ℝ)⁻¹ ^ (r + k₂ + 2) := by rwa [← dist_eq_norm]
    have hqt_abs : |(qt 0 : ℝ)| ≤ (2 : ℝ) ^ k₂ := by
      have h1' : (2 : ℝ)⁻¹ ^ (r + k₁ + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have htri_t := abs_sub_le (qt 0 : ℝ) t 0
      rw [abs_sub_comm (qt 0 : ℝ) t, sub_zero, sub_zero, abs_of_nonneg ht] at htri_t; linarith
    have h2 : |t - (qt 0 : ℝ)| * ‖z‖ < (2 : ℝ)⁻¹ ^ (r + 2) := by
      rw [← show (2 : ℝ)⁻¹ ^ (r + k₁ + 2) * (2 : ℝ) ^ k₁ = (2 : ℝ)⁻¹ ^ (r + 2) by
        rw [show r + k₁ + 2 = (r + 2) + k₁ by omega, pow_add, mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (by norm_num), one_pow, mul_one]]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        (mul_lt_mul_of_pos_right ht_diff (by positivity))
    have h3 : |(qt 0 : ℝ)| * ‖z - ratVecToEuclidean qz‖ < (2 : ℝ)⁻¹ ^ (r + 2) := by
      rw [← show (2 : ℝ) ^ k₂ * (2 : ℝ)⁻¹ ^ (r + k₂ + 2) = (2 : ℝ)⁻¹ ^ (r + 2) by
        rw [show r + k₂ + 2 = (r + 2) + k₂ by omega, pow_add, mul_left_comm, ← mul_pow,
          mul_inv_cancel₀ (by norm_num), one_pow, mul_one]]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hqt_abs (norm_nonneg _))
        (mul_lt_mul_of_pos_left hz_diff (by positivity))
    have h4 : 3 * (2 : ℝ)⁻¹ ^ (r + 2) < (2 : ℝ)⁻¹ ^ r := by
      rw [pow_add]; have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
      norm_num; linarith
    linarith
  have hcomb : affineCombWord d
      (pairStrings (encodeRatVecBits qx)
        (pairStrings (encodeRatVecBits qt) (encodeRatVecBits qz))) =
      encodeRatVecBits q := by
    simp only [affineCombWord, splitSelfDelim_pairStrings, Option.bind_some, Option.map_some,
      Option.getD_some, affineCombInner, decodeTriples_encodeRatVecBits, encodeTriples]
    rw [encodeRatVecBits]; congr 2; refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
    let idx : Fin d := ⟨i, by simpa using h₁⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, getTriple]
    rw [ofFn_getElem?_getD _ _ idx, ofFn_getElem?_getD _ _ idx,
      show (0 : ℕ) = (0 : Fin 1).1 from rfl, ofFn_getElem?_getD]
    exact affineCombTriple_eq (qx idx) (qz idx) (qt 0)
  have hpt := oraclePointComplexity_le (A := B) hdist
  have hmap := hcMap B
    (pairStrings (encodeRatVecBits qx) (pairStrings (encodeRatVecBits qt) (encodeRatVecBits qz))) []
  simp only [oraclePrefixComplexityCond_nil, hcomb, ← oraclePrefixComplexityPair_def] at hmap
  have hp1 := hcPair B (encodeRatVecBits qx)
    (pairStrings (encodeRatVecBits qt) (encodeRatVecBits qz))
  have hp2 := hcPair B (encodeRatVecBits qt) (encodeRatVecBits qz)
  rw [← oraclePrefixComplexityPair_def] at hp1
  have hqx_join := hcJoin A (pointOracle x) (encodeRatVecBits qx) []
  simp only [oraclePrefixComplexityCond_nil] at hqx_join
  have hqx_look : oraclePrefixComplexity (pointOracle x) (encodeRatVecBits qx) ≤
      2 * Nat.log2 (r + 2) + cLook :=
    hcLook (fun n ↦ encodeRatVecBits (dyadicApprox (n + dyadicShift d) x)) (r + 2)
  dsimp only [B, qx] at hpt hmap hp1 hp2 hqt_eq hqz_eq hqx_join hqx_look; omega
private def parseNatDyadicReal (p : List Bool) : Option (List Bool) :=
  (splitSelfDelim p).bind fun aPair ↦ (splitSelfDelim aPair.2).bind fun lPair ↦
    if lPair.2.length = ofBits lPair.1 then
      some (encodeTriples [ratNorm (false, ofBits lPair.2) (2 ^ ofBits aPair.1)]) else none
private lemma primrec_parseNatDyadicReal : Primrec parseNatDyadicReal := by
  let P := (List Bool × List Bool) × (List Bool × List Bool)
  have hcond : PrimrecPred (fun al : P ↦ al.2.2.length = ofBits al.2.1) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (primrec_ofBits.comp (Primrec.fst.comp Primrec.snd))
  have htr : Primrec (fun al : P ↦ ratNorm (false, ofBits al.2.2) (2 ^ ofBits al.1.1)) :=
    primrec_ratNorm.comp
      ((Primrec.const false).pair (primrec_ofBits.comp (Primrec.snd.comp Primrec.snd)))
      (primrec_two_pow.comp (primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)))
  have hinner : Primrec₂ (fun (aPair lPair : List Bool × List Bool) ↦
      if lPair.2.length = ofBits lPair.1 then
        some (encodeTriples [ratNorm (false, ofBits lPair.2) (2 ^ ofBits aPair.1)]) else none) :=
    (Primrec.ite hcond (Primrec.option_some.comp (primrec_encodeTriples.comp
      (Primrec.list_cons.comp htr (Primrec.const [])))) (Primrec.const none)).to₂
  exact Primrec.option_bind primrec_splitSelfDelim <| Primrec.option_bind
    (primrec_splitSelfDelim.comp (Primrec.snd.comp Primrec.snd))
    (hinner.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

/-- Point complexity upper bound for a real number approximated within $2^{-b}$ by a nonnegative
dyadic rational $K \cdot 2^{-a}$. -/
theorem oraclePointComplexity_nat_dyadic_real_le :
    ∃ c : ℕ, ∀ (A : Set ℕ) (t : ℝ) (K a b : ℕ),
      |t - (K : ℝ) * (2 : ℝ) ^ (-(a : ℤ))| < (2 : ℝ)⁻¹ ^ b →
      oraclePointComplexity A b (realToEuclid1 t) ≤
        K.bits.length + 2 * Nat.log2 (a + 2) + 2 * Nat.log2 (K.bits.length + 2) + c := by
  have hpf_dyad : IsPrefixFree {p : List Bool | (parseNatDyadicReal p).isSome} :=
    isPrefixFree_twoSelfDelim_len (fun _ l ↦ ofBits l) fun a _ k ↦
      encodeTriples [ratNorm (false, ofBits k) (2 ^ ofBits a)]
  obtain ⟨cP, hcP⟩ := exists_const_oraclePrefixComplexity_of_primrec_parser
    primrec_parseNatDyadicReal hpf_dyad
  refine ⟨cP + 6, fun A t K a b ht ↦ ?_⟩
  let q : Fin 1 → ℚ := fun _ ↦ (K : ℚ) / (2 : ℚ) ^ a
  have hdist : dist (realToEuclid1 t) (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ b := by
    rw [dist_realToEuclid1_ratVecToEuclidean]
    rwa [show (q 0 : ℝ) = (K : ℝ) * (2 : ℝ) ^ (-(a : ℤ)) by
      simp [q, zpow_neg, zpow_natCast, div_eq_mul_inv]]
  let p : List Bool := selfDelim a.bits ++ (selfDelim K.bits.length.bits ++ K.bits)
  have hparse : parseNatDyadicReal p = some (encodeRatVecBits q) := by
    simp only [p, parseNatDyadicReal, splitSelfDelim_append, Option.bind_some, ofBits_bits,
      ↓reduceIte, encodeTriples, encodeRatVecBits]
    congr 3; rw [ratNorm_eq_ratToTriple _ (by positivity),
      show (List.ofFn fun i : Fin 1 ↦ ratToTriple (q i)) = [ratToTriple (q 0)] by
        simp [List.ofFn_succ]]
    congr 2; simp only [signedToInt, Bool.false_eq_true, ↓reduceIte, Rat.divInt_eq_div, q]
    push_cast; rfl
  have hpt := oraclePointComplexity_le (A := A) hdist
  have hle := hcP A p (encodeRatVecBits q) [] hparse; rw [oraclePrefixComplexityCond_nil] at hle
  have hplen : p.length = 2 * a.bits.length + 1 + (2 * K.bits.length.bits.length + 1 +
      K.bits.length) := by simp [p, length_selfDelim]
  have := length_bits_le_log2_add_one a; have := length_bits_le_log2_add_one K.bits.length
  have := log2_mono (show a ≤ a + 2 by omega)
  have := log2_mono (show K.bits.length ≤ K.bits.length + 2 by omega); omega
end GeometricAndArithmeticBounds
end Computability
