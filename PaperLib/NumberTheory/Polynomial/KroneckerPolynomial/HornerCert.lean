module

public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman
public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.RootCert

/-!
# Certified Horner-Tree Obstruction for Newman Polynomial Divisors

This module develops reusable certification infrastructure bridging binary bit-level divisibility
checks, invariant-set Hare–Mossinghoff obstructions, and balanced `BVec` Horner-prefix certificates:

1. **Binary bit-product bridge**: equivalence between `PaperLib.Polynomial.natBitsPoly n` and
   `intListToPoly` on `n.testBit`, plus blockwise `checkProdBitsBlock` certification of Newman
   divisors (`PaperLib.Polynomial.isNewmanPoly_and_dvd_natBitsPoly_of_checkProdBitsBlocks`).
2. **Invariant-set Hare–Mossinghoff criterion**: general closure-based non-existence criterion for
   Newman multiples (`PaperLib.Polynomial.not_exists_isNewmanPoly_aeval_zero_of_invariant_set` and
   `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_of_invariant_set`).
3. **`BVec` Hare–Mossinghoff certificate checker & soundness**: subtree-factoring
   `PaperLib.Polynomial.BVec.allIdx_pair`, integer $\ell^1$ norm `PaperLib.Polynomial.polyL1Z`,
   monic remainder step `PaperLib.Polynomial.remModMonicStep`, perturbation bound
   `PaperLib.Polynomial.norm_eval_sub_le_of_norm_le`, pure-`ℤ` checker
   (`PaperLib.Polynomial.checkHMBranch`, `PaperLib.Polynomial.checkHMLeaf`,
   `PaperLib.Polynomial.checkHMHeader`), and soundness
   `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_of_hmCert`.

## Main definitions

- `PaperLib.Polynomial.polyL1Z`, `PaperLib.Polynomial.remModMonicStep`
- `PaperLib.Polynomial.checkHMBranch`, `PaperLib.Polynomial.checkHMLeaf`,
  `PaperLib.Polynomial.checkHMHeader`

## Main results

- `PaperLib.Polynomial.natBitsPoly_eq_intListToPoly_ofFn`,
  `PaperLib.Polynomial.dvd_natBitsPoly_of_checkProdBitsBlocks`,
  `PaperLib.Polynomial.isNewmanPoly_and_dvd_natBitsPoly_of_checkProdBitsBlocks`
- `PaperLib.Polynomial.not_exists_isNewmanPoly_aeval_zero_of_invariant_set`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_of_invariant_set`
- `PaperLib.Polynomial.BVec.allIdx_pair`, `PaperLib.Polynomial.polyL1Z_nil`,
  `PaperLib.Polynomial.polyL1Z_cons`, `PaperLib.Polynomial.intListToPoly_remModMonicStep`,
  `PaperLib.Polynomial.norm_eval_sub_le_of_norm_le`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_of_hmCert`

## References

- K. G. Hare and M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman
  polynomials*, Rocky Mountain Journal of Mathematics **44** (2014), 113–138,
  DOI: `10.1216/rmj-2014-44-1-113`.
- A. M. Odlyzko and B. Poonen, *Zeros of polynomials with 0, 1 coefficients*,
  L'Enseignement Mathématique **39** (1993), 317–348, DOI: `10.5169/seals-60430`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*,
  CMS Books in Mathematics, Springer (2002), DOI: `10.1007/978-0-387-21652-2`.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer (1993),
  DOI: `10.1007/978-3-662-02945-9`.

## Tags

newman polynomial, hare-mossinghoff, horner tree, certificate, polynomial divisibility
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Binary Bit-Product Bridge -/

section BinaryBridge

/-- When `n < 2 ^ m`, `natBitsPoly n` agrees with `intListToPoly` on the `m`-bit indicator list
of `n.testBit`. -/
theorem natBitsPoly_eq_intListToPoly_ofFn {n m : ℕ} (hn : n < 2 ^ m) :
    natBitsPoly n =
      intListToPoly (List.ofFn fun k : Fin m ↦ if n.testBit k.1 then (1 : ℤ) else 0) := by
  ext k
  rw [coeff_natBitsPoly, coeff_intListToPoly]
  by_cases hk : k < m
  · simp [hk]
  · have hm_le : m ≤ k := Nat.le_of_not_lt hk
    have hbit : n.testBit k = false :=
      Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right two_pos hm_le))
    rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; exact hm_le), Option.getD_none,
      hbit]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- Blockwise `checkProdBitsBlock` certification implies `intListToPoly gList ∣ natBitsPoly n`.
-/
theorem dvd_natBitsPoly_of_checkProdBitsBlocks {gList : List ℤ} {chunks : List (List ℤ)}
    {n m h B : ℕ} (hchunks : ∀ c ∈ chunks, c.length = 16) (hn : n < 2 ^ m)
    (hm : m ≤ B * 2 ^ h) (hlen : gList.length + 16 * chunks.length - 1 ≤ B * 2 ^ h)
    (hblocks : ∀ base < B, checkProdBitsBlock gList chunks n h base = true) :
    intListToPoly gList ∣ natBitsPoly n := by
  rw [natBitsPoly_eq_intListToPoly_ofFn hn]
  exact dvd_of_checkProdBitsBlocks hchunks hn hm hlen hblocks

/-- Combined blockwise `checkProdBitsBlock` certification: an odd `n` with `n >>> d = 1`
produces a degree-`d` Newman polynomial `natBitsPoly n` divisible by `intListToPoly gList`. -/
theorem isNewmanPoly_and_dvd_natBitsPoly_of_checkProdBitsBlocks {gList : List ℤ}
    {chunks : List (List ℤ)} {n d h B : ℕ}
    (hchunks : ∀ c ∈ chunks, c.length = 16) (hodd : n % 2 = 1) (hshift : n >>> d = 1)
    (hm : d + 1 ≤ B * 2 ^ h) (hlen : gList.length + 16 * chunks.length - 1 ≤ B * 2 ^ h)
    (hblocks : ∀ base < B, checkProdBitsBlock gList chunks n h base = true) :
    IsNewmanPoly (natBitsPoly n) ∧ (natBitsPoly n).natDegree = d ∧
      intListToPoly gList ∣ natBitsPoly n := by
  rw [Nat.shiftRight_eq_div_pow] at hshift
  have hpow_pos : 0 < 2 ^ d := pow_pos two_pos d
  have hdiv_mod : 2 ^ d * (n / 2 ^ d) + n % 2 ^ d = n := Nat.div_add_mod n (2 ^ d)
  have hmod_lt : n % 2 ^ d < 2 ^ d := Nat.mod_lt n hpow_pos
  have hge : 2 ^ d ≤ n := by rw [hshift, mul_one] at hdiv_mod; omega
  have hlt : n < 2 ^ (d + 1) := by
    rw [hshift, mul_one] at hdiv_mod
    rw [pow_succ']
    omega
  have hn_ne : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hpow_pos hge)
  have hlog : Nat.log 2 n = d := (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hn_ne⟩)).mpr ⟨hge, hlt⟩
  exact ⟨natBitsPoly_isNewmanPoly_of_odd hodd,
    (natDegree_natBitsPoly_of_ne_zero hn_ne).trans hlog,
    dvd_natBitsPoly_of_checkProdBitsBlocks hchunks hlt hm hlen hblocks⟩

end BinaryBridge

/-! ### Invariant-Set Hare–Mossinghoff Criterion -/

section InvariantSet

/-- **Invariant-set Hare–Mossinghoff criterion**: if `1 < ‖β‖` and `S : Set ℂ` contains `1`,
avoids `0`, and is closed under `ω ↦ β * ω` and `ω ↦ β * ω + 1` whenever the image stays inside
`hareMossinghoffDisk β`, then no Newman polynomial vanishes at `β`. -/
theorem not_exists_isNewmanPoly_aeval_zero_of_invariant_set {β : ℂ} (hβ : 1 < ‖β‖)
    {S : Set ℂ} (h1 : (1 : ℂ) ∈ S)
    (hstep0 : ∀ ω ∈ S, β * ω ∈ hareMossinghoffDisk β → β * ω ∈ S)
    (hstep1 : ∀ ω ∈ S, β * ω + 1 ∈ hareMossinghoffDisk β → β * ω + 1 ∈ S)
    (h0 : (0 : ℂ) ∉ S) : ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ N.aeval β = 0 := by
  have hrec_sub : ∀ d : ℕ, hareMossinghoffRec β d ⊆ S := by
    intro d
    induction d with
    | zero =>
      rw [hareMossinghoffRec_zero]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact h1
    | succ d ih =>
      rw [hareMossinghoffRec_succ]
      intro z hz
      rcases hz with (hz_prev | ⟨⟨ω, hω, rfl⟩, hdisk⟩) | ⟨⟨ω, hω, rfl⟩, hdisk⟩
      · exact ih hz_prev
      · exact hstep0 ω (ih hω) hdisk
      · exact hstep1 ω (ih hω) hdisk
  rintro ⟨N, hN, hroot⟩
  apply h0
  apply hrec_sub N.natDegree
  rw [hareMossinghoffRec_eq_hareMossinghoffSet hβ, mem_hareMossinghoffSet_iff]
  exact ⟨⟨N, hN.mem_monicZeroOnePolys, hroot⟩, zero_mem_hareMossinghoffDisk hβ⟩

/-- Corollary of the invariant-set Hare–Mossinghoff criterion for divisors of Newman polynomials.
-/
theorem not_exists_isNewmanPoly_dvd_of_invariant_set {p : ℤ[X]} {β : ℂ} (hβ : 1 < ‖β‖)
    (hroot : p.aeval β = 0) {S : Set ℂ} (h1 : (1 : ℂ) ∈ S)
    (hstep0 : ∀ ω ∈ S, β * ω ∈ hareMossinghoffDisk β → β * ω ∈ S)
    (hstep1 : ∀ ω ∈ S, β * ω + 1 ∈ hareMossinghoffDisk β → β * ω + 1 ∈ S)
    (h0 : (0 : ℂ) ∉ S) : ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ p ∣ N := by
  rintro ⟨N, hN, q, rfl⟩
  exact not_exists_isNewmanPoly_aeval_zero_of_invariant_set hβ h1 hstep0 hstep1 h0
    ⟨p * q, hN, by rw [map_mul, hroot, zero_mul]⟩

end InvariantSet

/-! ### Balanced-Tree Hare–Mossinghoff Certificate Checker and Soundness -/

section HornerCertChecker

/-- Subtree splitting equation for `PaperLib.Polynomial.BVec.allIdx`, allowing large certificates to
be checked blockwise by subtree. -/
@[simp]
theorem BVec.allIdx_pair {α : Type*} (p : ℕ → α → Bool) (h base : ℕ) (l r : BVec α) :
    (BVec.pair l r).allIdx p (h + 1) base =
      (l.allIdx p h (2 * base) && r.allIdx p h (2 * base + 1)) := rfl

/-- Integer $\ell^1$ coefficient norm $\sum_i |c_i|$ of an integer coefficient list. -/
@[expose] def polyL1Z (cs : List ℤ) : ℤ :=
  (cs.map fun c ↦ (c.natAbs : ℤ)).sum

@[simp]
theorem polyL1Z_nil : polyL1Z [] = 0 := rfl

@[simp]
theorem polyL1Z_cons (c : ℤ) (cs : List ℤ) :
    polyL1Z (c :: cs) = (c.natAbs : ℤ) + polyL1Z cs := rfl

private lemma polyL1Z_nonneg (cs : List ℤ) : 0 ≤ polyL1Z cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [polyL1Z_cons]
    have hc : (0 : ℤ) ≤ c.natAbs := Int.natCast_nonneg _
    omega

/-- One-step Horner shift-and-reduce modulo a monic polynomial `pCoeffs`: computes the
length-`sCoeffs.length` coefficient list of `(b + X * S) - s_top * P`. -/
@[expose] def remModMonicStep (pCoeffs sCoeffs : List ℤ) (b : ℤ) : List ℤ :=
  let top := sCoeffs.getLastD 0
  (List.zipWith (fun x p ↦ x - top * p) (b :: sCoeffs) pCoeffs).take sCoeffs.length

private lemma getLastD_eq_getElem?_getD_int :
    ∀ l : List ℤ, l.getLastD 0 = l[l.length - 1]?.getD 0
  | [] | [_] => rfl
  | _ :: b :: t => by simpa [List.getLastD] using getLastD_eq_getElem?_getD_int (b :: t)

private lemma length_remModMonicStep {pCoeffs sCoeffs : List ℤ} {b : ℤ}
    (hp : pCoeffs.length = sCoeffs.length + 1) :
    (remModMonicStep pCoeffs sCoeffs b).length = sCoeffs.length := by
  simp [remModMonicStep, hp]

private lemma intListToPoly_replicate_zero (k : ℕ) :
    intListToPoly (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Algebraic correctness of `PaperLib.Polynomial.remModMonicStep` when `pCoeffs` is monic of length
`sCoeffs.length + 1` with `0 < sCoeffs.length`. -/
theorem intListToPoly_remModMonicStep {pCoeffs sCoeffs : List ℤ} (b : ℤ)
    (hs : 0 < sCoeffs.length) (hp : pCoeffs.length = sCoeffs.length + 1)
    (hlast : pCoeffs.getLastD 0 = 1) :
    intListToPoly (remModMonicStep pCoeffs sCoeffs b) =
      C b + X * intListToPoly sCoeffs - C (sCoeffs.getLastD 0) * intListToPoly pCoeffs := by
  ext k
  rw [← intListToPoly_cons b sCoeffs, coeff_sub, coeff_C_mul,
    coeff_intListToPoly, coeff_intListToPoly, coeff_intListToPoly, remModMonicStep]
  set top := sCoeffs.getLastD 0
  set d := sCoeffs.length
  rcases lt_trichotomy k d with hk_lt | rfl | hk_gt
  · have hk_zip : k < (List.zipWith (fun x p ↦ x - top * p) (b :: sCoeffs) pCoeffs).length := by
      simp only [List.length_zipWith, List.length_cons, hp]
      omega
    have hk_b : k < (b :: sCoeffs).length := by simp; omega
    have hk_p : k < pCoeffs.length := by omega
    rw [List.getElem?_take_of_lt hk_lt, List.getElem?_eq_getElem hk_zip,
      List.getElem?_eq_getElem hk_b, List.getElem?_eq_getElem hk_p]
    simp [List.getElem_zipWith]
  · have hk_take : ((List.zipWith (fun x p ↦ x - top * p) (b :: sCoeffs) pCoeffs).take d).length ≤
        d := by simp [List.length_take]
    rw [List.getElem?_eq_none hk_take, Option.getD_none]
    have h1 : (b :: sCoeffs)[d]?.getD 0 = top := by
      have hd_sub : d = (d - 1) + 1 := (Nat.sub_add_cancel hs).symm
      conv_lhs => rw [hd_sub, List.getElem?_cons_succ]
      exact (getLastD_eq_getElem?_getD_int sCoeffs).symm
    have h2 : pCoeffs[d]?.getD 0 = 1 := by
      rw [show d = pCoeffs.length - 1 by omega, ← getLastD_eq_getElem?_getD_int, hlast]
    rw [h1, h2, mul_one, sub_self]
  · have hk_take : ((List.zipWith (fun x p ↦ x - top * p) (b :: sCoeffs) pCoeffs).take d).length ≤
        k := le_trans (by simp [List.length_take]) hk_gt.le
    have hk_b : (b :: sCoeffs).length ≤ k := by simp; omega
    have hk_p : pCoeffs.length ≤ k := by omega
    rw [List.getElem?_eq_none hk_take, List.getElem?_eq_none hk_b, List.getElem?_eq_none hk_p]
    simp

private lemma map_intListToPoly_cons (a : ℤ) (l : List ℤ) :
    (intListToPoly (a :: l)).map (Int.castRingHom ℂ) =
      C (a : ℂ) + X * (intListToPoly l).map (Int.castRingHom ℂ) := by
  simp

private lemma norm_eval_intListToPoly_le {s : List ℤ} {d : ℕ} {M : ℝ} {β : ℂ}
    (hs : s.length ≤ d) (hM : 1 ≤ M) (hβ : ‖β‖ ≤ M) :
    ‖((intListToPoly s).map (Int.castRingHom ℂ)).eval β‖ ≤ M ^ (d - 1) * (polyL1Z s : ℝ) := by
  induction s generalizing d with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons] at hs
    have hd1 : 1 ≤ d := by omega
    rw [map_intListToPoly_cons, eval_add, eval_mul, eval_C, eval_X, polyL1Z_cons]
    have hpow_ge : (1 : ℝ) ≤ M ^ (d - 1) := one_le_pow₀ hM
    have hc_le : ‖(c : ℂ)‖ ≤ M ^ (d - 1) * |(c : ℝ)| := by
      rw [Complex.norm_intCast]
      exact le_mul_of_one_le_left (abs_nonneg _) hpow_ge
    cases cs with
    | nil =>
      simp only [intListToPoly_nil, _root_.Polynomial.map_zero, eval_zero, mul_zero, add_zero,
        polyL1Z_nil]
      push_cast
      exact hc_le
    | cons c' cs' =>
      have hd2 : 2 ≤ d := by simp only [List.length_cons] at hs; omega
      have hsub : ‖β * ((intListToPoly (c' :: cs')).map (Int.castRingHom ℂ)).eval β‖ ≤
          M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by
        have hih := ih (d := d - 1) (by simp only [List.length_cons] at hs ⊢; omega)
        have hM_nn : 0 ≤ M := zero_le_one.trans hM
        calc
          ‖β * ((intListToPoly (c' :: cs')).map (Int.castRingHom ℂ)).eval β‖
              = ‖β‖ * ‖((intListToPoly (c' :: cs')).map (Int.castRingHom ℂ)).eval β‖ :=
                norm_mul _ _
          _ ≤ M * (M ^ ((d - 1) - 1) * (polyL1Z (c' :: cs') : ℝ)) :=
                mul_le_mul hβ hih (norm_nonneg _) hM_nn
          _ = (M * M ^ ((d - 1) - 1)) * (polyL1Z (c' :: cs') : ℝ) := by ring
          _ = M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by
                rw [← pow_succ', show (d - 1) - 1 + 1 = d - 1 by omega]
      calc
        ‖(c : ℂ) + β * ((intListToPoly (c' :: cs')).map (Int.castRingHom ℂ)).eval β‖
            ≤ ‖(c : ℂ)‖ +
              ‖β * ((intListToPoly (c' :: cs')).map (Int.castRingHom ℂ)).eval β‖ := norm_add_le _ _
        _ ≤ M ^ (d - 1) * |(c : ℝ)| + M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) :=
              add_le_add hc_le hsub
        _ = M ^ (d - 1) * (((c : ℤ).natAbs + polyL1Z (c' :: cs') : ℤ) : ℝ) := by
              push_cast; ring

/-- Perturbation bound on polynomial evaluation for integer coefficient lists of length at most
`d`: `‖P(β) - P(w)‖ ≤ ε * d * M ^ (d - 1) * polyL1Z s` whenever `‖β‖, ‖w‖ ≤ M` (`1 ≤ M`) and
`‖β - w‖ ≤ ε` (`0 ≤ ε`). -/
theorem norm_eval_sub_le_of_norm_le {s : List ℤ} {d : ℕ} {M ε : ℝ} {β w : ℂ}
    (hs : s.length ≤ d) (hM : 1 ≤ M) (hβ : ‖β‖ ≤ M) (hw : ‖w‖ ≤ M)
    (hbw : ‖β - w‖ ≤ ε) (hε : 0 ≤ ε) :
    ‖((intListToPoly s).map (Int.castRingHom ℂ)).eval β -
        ((intListToPoly s).map (Int.castRingHom ℂ)).eval w‖ ≤
      ε * (d : ℝ) * M ^ (d - 1) * (polyL1Z s : ℝ) := by
  induction s generalizing d with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons] at hs
    simp only [map_intListToPoly_cons, eval_add, eval_mul, eval_C, eval_X, polyL1Z_cons]
    have hM_nn : 0 ≤ M := zero_le_one.trans hM
    cases cs with
    | nil =>
      simp only [intListToPoly_nil, _root_.Polynomial.map_zero, eval_zero, mul_zero, add_zero,
        polyL1Z_nil]
      rw [sub_self, norm_zero]
      have hc_nn : (0 : ℝ) ≤ ((c.natAbs + 0 : ℤ) : ℝ) := by
        exact_mod_cast Int.natCast_nonneg c.natAbs
      exact mul_nonneg (mul_nonneg (mul_nonneg hε (Nat.cast_nonneg d)) (pow_nonneg hM_nn _)) hc_nn
    | cons c' cs' =>
      have hd2 : 2 ≤ d := by simp only [List.length_cons] at hs; omega
      set P_C := (intListToPoly (c' :: cs')).map (Int.castRingHom ℂ)
      have hsplit : ((c : ℂ) + β * P_C.eval β) - ((c : ℂ) + w * P_C.eval w) =
          (β - w) * P_C.eval β + w * (P_C.eval β - P_C.eval w) := by ring
      have h1 : ‖(β - w) * P_C.eval β‖ ≤ ε * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by
        have hP := norm_eval_intListToPoly_le (s := c' :: cs') (d := d - 1)
          (by simp only [List.length_cons] at hs ⊢; omega) hM hβ
        have hpow_le : M ^ ((d - 1) - 1) ≤ M ^ (d - 1) :=
          pow_le_pow_right₀ hM (by omega)
        have hpoly_nn : (0 : ℝ) ≤ polyL1Z (c' :: cs') := by exact_mod_cast polyL1Z_nonneg _
        calc
          ‖(β - w) * P_C.eval β‖ = ‖β - w‖ * ‖P_C.eval β‖ := norm_mul _ _
          _ ≤ ε * (M ^ ((d - 1) - 1) * (polyL1Z (c' :: cs') : ℝ)) :=
                mul_le_mul hbw hP (norm_nonneg _) hε
          _ ≤ ε * (M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ)) := by gcongr
          _ = ε * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by ring
      have h2 : ‖w * (P_C.eval β - P_C.eval w)‖ ≤
          ε * ((d - 1 : ℕ) : ℝ) * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by
        have hih := ih (d := d - 1) (by simp only [List.length_cons] at hs ⊢; omega)
        calc
          ‖w * (P_C.eval β - P_C.eval w)‖ = ‖w‖ * ‖P_C.eval β - P_C.eval w‖ := norm_mul _ _
          _ ≤ M * (ε * ((d - 1 : ℕ) : ℝ) * M ^ ((d - 1) - 1) * (polyL1Z (c' :: cs') : ℝ)) :=
                mul_le_mul hw hih (norm_nonneg _) hM_nn
          _ = ε * ((d - 1 : ℕ) : ℝ) * (M * M ^ ((d - 1) - 1)) * (polyL1Z (c' :: cs') : ℝ) := by
                ring
          _ = ε * ((d - 1 : ℕ) : ℝ) * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by
                rw [← pow_succ', show (d - 1) - 1 + 1 = d - 1 by omega]
      have hd_cast : 1 + ((d - 1 : ℕ) : ℝ) = (d : ℝ) := by
        have : 1 ≤ d := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
        ring
      have hfac : 0 ≤ ε * (d : ℝ) * M ^ (d - 1) := by positivity
      calc
        ‖((c : ℂ) + β * P_C.eval β) - ((c : ℂ) + w * P_C.eval w)‖
            = ‖(β - w) * P_C.eval β + w * (P_C.eval β - P_C.eval w)‖ := by rw [hsplit]
        _ ≤ ‖(β - w) * P_C.eval β‖ + ‖w * (P_C.eval β - P_C.eval w)‖ := norm_add_le _ _
        _ ≤ ε * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) +
              ε * ((d - 1 : ℕ) : ℝ) * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) :=
              add_le_add h1 h2
        _ = ε * (1 + ((d - 1 : ℕ) : ℝ)) * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by ring
        _ = ε * (d : ℝ) * M ^ (d - 1) * (polyL1Z (c' :: cs') : ℝ) := by rw [hd_cast]
        _ ≤ ε * (d : ℝ) * M ^ (d - 1) * (((c : ℤ).natAbs + polyL1Z (c' :: cs') : ℤ) : ℝ) := by
              push_cast
              nlinarith [abs_nonneg (c : ℝ)]

/-- Pure-`ℤ` branch verifier for a Hare–Mossinghoff tree entry: either `some j` matches state `j`
at height `h`, or `none` certifies escape outside `hareMossinghoffDisk β`. -/
@[expose] def checkHMBranch (ar ai D Dpow2 errScale errDen R_num R_den : ℤ)
    (states : BVec (List ℤ × Option ℕ × Option ℕ)) (h : ℕ) (rem : List ℤ) : Option ℕ → Bool
  | some j => decide (j < 2 ^ h) && ((states.get h j).1 == rem)
  | none =>
    let (er, ei) := homEvalZ rem ar ai D
    let errE := errScale * polyL1Z rem
    decide ((R_num * errDen + errE * R_den) ^ 2 * Dpow2 <
      (er ^ 2 + ei ^ 2) * (R_den * errDen) ^ 2)

/-- Pure-`ℤ` leaf verifier for a Hare–Mossinghoff tree entry: certifies nonvanishing of the leaf
state at `β` and validates both `0`- and `1`-step branches. -/
@[expose] def checkHMLeaf (pCoeffs : List ℤ) (d : ℕ) (ar ai D Dpow2 errScale errDen R_num R_den : ℤ)
    (states : BVec (List ℤ × Option ℕ × Option ℕ)) (h : ℕ) :
    ℕ → List ℤ × Option ℕ × Option ℕ → Bool
  | _, entry =>
    let s := entry.1
    let (sr, si) := homEvalZ s ar ai D
    let errS := errScale * polyL1Z s
    (s.length == d) &&
    decide (errS ^ 2 * Dpow2 < (sr ^ 2 + si ^ 2) * errDen ^ 2) &&
    checkHMBranch ar ai D Dpow2 errScale errDen R_num R_den states h
      (remModMonicStep pCoeffs s 0) entry.2.1 &&
    checkHMBranch ar ai D Dpow2 errScale errDen R_num R_den states h
      (remModMonicStep pCoeffs s 1) entry.2.2

/-- Pure-`ℤ` header verifier for a Hare–Mossinghoff tree certificate: checks degree, monicity,
scaling invariants, root localization, annular modulus bounds, tree fullness, and initial state `1`.
-/
@[expose] def checkHMHeader (pCoeffs : List ℤ) (d : ℕ)
    (D E_num E_den ar ai B_lo B_den M_hi M_den Dpow2 errScale errDen R_num R_den : ℤ)
    (states : BVec (List ℤ × Option ℕ × Option ℕ)) (h : ℕ) : Bool :=
  decide (0 < d) && decide (0 < D) && decide (0 < E_num) && decide (0 < E_den) &&
  decide (0 < B_den) && decide (B_den < B_lo) && decide (0 < M_den) && decide (M_den ≤ M_hi) &&
  (pCoeffs.length == d + 1) && (pCoeffs.getLastD 0 == 1) &&
  (Dpow2 == D ^ (2 * (d - 1))) &&
  (errScale == E_num * (d : ℤ) * M_hi ^ (d - 1)) &&
  (errDen == E_den * M_den ^ (d - 1)) &&
  (R_num == B_lo) && (R_den == B_lo - B_den) &&
  checkRootProxZ pCoeffs d D E_num E_den (ar, ai) &&
  decide ((B_lo * E_den + E_num * B_den) ^ 2 * D ^ 2 ≤
    (ar ^ 2 + ai ^ 2) * B_den ^ 2 * E_den ^ 2) &&
  decide (E_num * M_den ≤ M_hi * E_den) &&
  decide ((ar ^ 2 + ai ^ 2) * M_den ^ 2 * E_den ^ 2 ≤
    (M_hi * E_den - E_num * M_den) ^ 2 * D ^ 2) &&
  states.isFull h &&
  ((states.get h 0).1 == 1 :: List.replicate (d - 1) 0)

private lemma norm_sq_int_add_mul_I' (x y : ℤ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  have h : (x : ℂ) + (y : ℂ) * Complex.I =
      Complex.ofReal (x : ℝ) + Complex.ofReal (y : ℝ) * Complex.I := by simp
  rw [h, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma norm_sq_scaled_point' (ar ai D : ℤ) (hD : (0 : ℝ) < D) :
    ‖((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)‖ ^ 2 =
      ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
  rw [norm_div, div_pow, norm_sq_int_add_mul_I']
  have hDn : ‖(D : ℂ)‖ = (D : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [hDn]

private lemma hm_header_bounds {D E_num E_den ar ai B_lo B_den M_hi M_den : ℤ} {β : ℂ}
    (hD : 0 < D) (hEnum : 0 < E_num) (hEden : 0 < E_den)
    (hBden : 0 < B_den) (hBlo : B_den < B_lo) (hMden : 0 < M_den)
    (hbw : ‖β - (((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ))‖ < (E_num : ℝ) / (E_den : ℝ))
    (hBlo_ineq : (B_lo * E_den + E_num * B_den) ^ 2 * D ^ 2 ≤
      (ar ^ 2 + ai ^ 2) * B_den ^ 2 * E_den ^ 2)
    (hEM_ineq : E_num * M_den ≤ M_hi * E_den)
    (hMhi_ineq : (ar ^ 2 + ai ^ 2) * M_den ^ 2 * E_den ^ 2 ≤
      (M_hi * E_den - E_num * M_den) ^ 2 * D ^ 2) :
    let w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
    1 < ‖β‖ ∧ ‖β‖ / (‖β‖ - 1) ≤ (B_lo : ℝ) / ((B_lo - B_den : ℤ) : ℝ) ∧
      ‖w‖ ≤ (M_hi : ℝ) / (M_den : ℝ) ∧ ‖β‖ ≤ (M_hi : ℝ) / (M_den : ℝ) := by
  set w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hEnum_R : (0 : ℝ) < E_num := Int.cast_pos.mpr hEnum
  have hEden_R : (0 : ℝ) < E_den := Int.cast_pos.mpr hEden
  have hBden_R : (0 : ℝ) < B_den := Int.cast_pos.mpr hBden
  have hBlo_gt : (B_den : ℝ) < B_lo := Int.cast_lt.mpr hBlo
  have hMden_R : (0 : ℝ) < M_den := Int.cast_pos.mpr hMden
  have hw_sq : ‖w‖ ^ 2 = ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / (D : ℝ) ^ 2 :=
    norm_sq_scaled_point' ar ai D hD_R
  have hBlo_R :
      ((B_lo : ℝ) * (E_den : ℝ) + (E_num : ℝ) * (B_den : ℝ)) ^ 2 * (D : ℝ) ^ 2 ≤
        ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) * (B_den : ℝ) ^ 2 * (E_den : ℝ) ^ 2 := by
    exact_mod_cast hBlo_ineq
  have hlo_sq : ((B_lo : ℝ) / (B_den : ℝ) + (E_num : ℝ) / (E_den : ℝ)) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hw_sq, div_add_div _ _ hBden_R.ne' hEden_R.ne', div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlo_w : (B_lo : ℝ) / (B_den : ℝ) + (E_num : ℝ) / (E_den : ℝ) ≤ ‖w‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) hlo_sq
  have htri_w : ‖w‖ ≤ ‖β‖ + ‖β - w‖ := by
    rw [norm_sub_rev β w]
    linarith [norm_le_norm_sub_add w β]
  have hBlo_lt_β : (B_lo : ℝ) / (B_den : ℝ) < ‖β‖ := by linarith
  have h1_lt_Blo : (1 : ℝ) < (B_lo : ℝ) / (B_den : ℝ) := (one_lt_div hBden_R).mpr hBlo_gt
  have h1_lt_β : 1 < ‖β‖ := h1_lt_Blo.trans hBlo_lt_β
  have hdisk_le : ‖β‖ / (‖β‖ - 1) ≤ (B_lo : ℝ) / ((B_lo - B_den : ℤ) : ℝ) := by
    have hRden_pos : (0 : ℝ) < ((B_lo - B_den : ℤ) : ℝ) := by push_cast; linarith
    rw [div_le_div_iff₀ (sub_pos.mpr h1_lt_β) hRden_pos]
    have hmul_le : (B_lo : ℝ) ≤ ‖β‖ * (B_den : ℝ) :=
      ((div_lt_iff₀ hBden_R).mp hBlo_lt_β).le
    push_cast
    linarith
  have hEM_R : (E_num : ℝ) * (M_den : ℝ) ≤ (M_hi : ℝ) * (E_den : ℝ) := by exact_mod_cast hEM_ineq
  have hMhi_R :
      ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) * (M_den : ℝ) ^ 2 * (E_den : ℝ) ^ 2 ≤
        ((M_hi : ℝ) * (E_den : ℝ) - (E_num : ℝ) * (M_den : ℝ)) ^ 2 * (D : ℝ) ^ 2 := by
    exact_mod_cast hMhi_ineq
  have hhi_sq : ‖w‖ ^ 2 ≤ ((M_hi : ℝ) / (M_den : ℝ) - (E_num : ℝ) / (E_den : ℝ)) ^ 2 := by
    rw [hw_sq, div_sub_div _ _ hMden_R.ne' hEden_R.ne', div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hdiff_nn : 0 ≤ (M_hi : ℝ) / (M_den : ℝ) - (E_num : ℝ) / (E_den : ℝ) := by
    rw [sub_nonneg, div_le_div_iff₀ hEden_R hMden_R]
    exact hEM_R
  have hhi_w : ‖w‖ ≤ (M_hi : ℝ) / (M_den : ℝ) - (E_num : ℝ) / (E_den : ℝ) :=
    le_of_pow_le_pow_left₀ two_ne_zero hdiff_nn hhi_sq
  have hw_le_M : ‖w‖ ≤ (M_hi : ℝ) / (M_den : ℝ) := by
    have hε_pos : (0 : ℝ) < (E_num : ℝ) / (E_den : ℝ) := div_pos hEnum_R hEden_R
    linarith
  have htri_β : ‖β‖ ≤ ‖β - w‖ + ‖w‖ := norm_le_norm_sub_add β w
  have hβ_le_M : ‖β‖ ≤ (M_hi : ℝ) / (M_den : ℝ) := by linarith
  exact ⟨h1_lt_β, hdisk_le, hw_le_M, hβ_le_M⟩

private lemma norm_eval_gt_of_homEvalZ_ineq {cs : List ℤ} {d : ℕ}
    {D E_num E_den ar ai M_hi M_den Dpow2 errScale errDen B_int C_den : ℤ} {β : ℂ}
    (hcs_len : cs.length = d) (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num) (hEden : 0 < E_den)
    (hMden : 0 < M_den) (hMle : M_den ≤ M_hi)
    (hDpow2 : Dpow2 = D ^ (2 * (d - 1)))
    (herrScale : errScale = E_num * (d : ℤ) * M_hi ^ (d - 1))
    (herrDen : errDen = E_den * M_den ^ (d - 1))
    (hβM : ‖β‖ ≤ (M_hi : ℝ) / (M_den : ℝ))
    (hwM : ‖((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)‖ ≤ (M_hi : ℝ) / (M_den : ℝ))
    (hbw : ‖β - (((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ))‖ ≤ (E_num : ℝ) / (E_den : ℝ))
    (hC : 0 < C_den)
    (hineq : (B_int * errDen + (errScale * polyL1Z cs) * C_den) ^ 2 * Dpow2 <
      ((homEvalZ cs ar ai D).1 ^ 2 + (homEvalZ cs ar ai D).2 ^ 2) * (C_den * errDen) ^ 2) :
    (B_int : ℝ) / (C_den : ℝ) < ‖((intListToPoly cs).map (Int.castRingHom ℂ)).eval β‖ := by
  set w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
  set P_C := (intListToPoly cs).map (Int.castRingHom ℂ)
  have hcs_ne : cs ≠ [] := fun h0 ↦ by simp [h0] at hcs_len; omega
  have heval := homEvalZ_spec hcs_ne (ar := ar) (ai := ai) hD.ne'
  set sr := (homEvalZ cs ar ai D).1
  set si := (homEvalZ cs ar ai D).2
  change (sr : ℂ) + (si : ℂ) * Complex.I = (D : ℂ) ^ (cs.length - 1) * P_C.eval w at heval
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hD_norm : ‖(D : ℂ)‖ = (D : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_of_nonneg hD_R.le]
  have hnorm_P : (sr : ℝ) ^ 2 + (si : ℝ) ^ 2 = (D : ℝ) ^ (2 * (d - 1)) * ‖P_C.eval w‖ ^ 2 := by
    rw [← norm_sq_int_add_mul_I' sr si, heval, norm_mul, norm_pow, hD_norm, mul_pow,
      ← pow_mul, hcs_len, mul_comm (d - 1) 2]
  have hDpow2_R : (Dpow2 : ℝ) = (D : ℝ) ^ (2 * (d - 1)) := by exact_mod_cast hDpow2
  have hineq_R :
      ((B_int : ℝ) * (errDen : ℝ) + ((errScale : ℝ) * (polyL1Z cs : ℝ)) * (C_den : ℝ)) ^ 2 *
          (D : ℝ) ^ (2 * (d - 1)) <
        ((D : ℝ) ^ (2 * (d - 1)) * ‖P_C.eval w‖ ^ 2) * ((C_den : ℝ) * (errDen : ℝ)) ^ 2 := by
    rw [← hnorm_P, ← hDpow2_R]
    exact_mod_cast hineq
  have hDpow_pos : 0 < (D : ℝ) ^ (2 * (d - 1)) := pow_pos hD_R _
  have hsq_lt :
      ((B_int : ℝ) * (errDen : ℝ) + ((errScale : ℝ) * (polyL1Z cs : ℝ)) * (C_den : ℝ)) ^ 2 <
        (‖P_C.eval w‖ * ((C_den : ℝ) * (errDen : ℝ))) ^ 2 := by
    have hmul :
        (D : ℝ) ^ (2 * (d - 1)) *
            ((B_int : ℝ) * (errDen : ℝ) + ((errScale : ℝ) * (polyL1Z cs : ℝ)) * (C_den : ℝ)) ^ 2 <
          (D : ℝ) ^ (2 * (d - 1)) * (‖P_C.eval w‖ * ((C_den : ℝ) * (errDen : ℝ))) ^ 2 := by
      linarith
    exact lt_of_mul_lt_mul_left hmul hDpow_pos.le
  have hEnum_R : (0 : ℝ) < E_num := Int.cast_pos.mpr hEnum
  have hEden_R : (0 : ℝ) < E_den := Int.cast_pos.mpr hEden
  have hMden_R : (0 : ℝ) < M_den := Int.cast_pos.mpr hMden
  have hC_R : (0 : ℝ) < C_den := Int.cast_pos.mpr hC
  have herrDen_pos : 0 < (errDen : ℝ) := by
    rw [herrDen]; push_cast; positivity
  have hlin_lt :
      (B_int : ℝ) * (errDen : ℝ) + ((errScale : ℝ) * (polyL1Z cs : ℝ)) * (C_den : ℝ) <
        ‖P_C.eval w‖ * ((C_den : ℝ) * (errDen : ℝ)) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hdiv_lt :
      (B_int : ℝ) / (C_den : ℝ) + ((errScale : ℝ) * (polyL1Z cs : ℝ)) / (errDen : ℝ) <
        ‖P_C.eval w‖ := by
    rw [div_add_div _ _ hC_R.ne' herrDen_pos.ne', div_lt_iff₀ (mul_pos hC_R herrDen_pos)]
    linarith
  have hM_ge : (1 : ℝ) ≤ (M_hi : ℝ) / (M_den : ℝ) :=
    (one_le_div hMden_R).mpr (Int.cast_le.mpr hMle)
  have hpert := norm_eval_sub_le_of_norm_le (s := cs) (d := d) hcs_len.le hM_ge hβM hwM hbw
    (div_pos hEnum_R hEden_R).le
  have herr_eq :
      ((E_num : ℝ) / (E_den : ℝ)) * (d : ℝ) * ((M_hi : ℝ) / (M_den : ℝ)) ^ (d - 1) *
          (polyL1Z cs : ℝ) =
        ((errScale : ℝ) * (polyL1Z cs : ℝ)) / (errDen : ℝ) := by
    rw [herrScale, herrDen]
    push_cast
    rw [div_pow]
    field_simp
  rw [herr_eq] at hpert
  have htri : ‖P_C.eval w‖ - ‖P_C.eval β‖ ≤ ‖P_C.eval β - P_C.eval w‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  linarith

private lemma hm_branch_step {pCoeffs s : List ℤ} {d : ℕ}
    {D E_num E_den ar ai M_hi M_den Dpow2 errScale errDen R_num R_den : ℤ}
    {states : BVec (List ℤ × Option ℕ × Option ℕ)} {h : ℕ} {β : ℂ}
    (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num) (hEden : 0 < E_den)
    (hMden : 0 < M_den) (hMle : M_den ≤ M_hi) (hpLen : pCoeffs.length = d + 1)
    (hpLast : pCoeffs.getLastD 0 = 1) (hDpow2 : Dpow2 = D ^ (2 * (d - 1)))
    (herrScale : errScale = E_num * (d : ℤ) * M_hi ^ (d - 1))
    (herrDen : errDen = E_den * M_den ^ (d - 1))
    (hRden_pos : 0 < R_den) (hs_len : s.length = d)
    (hβ_root : (intListToPoly pCoeffs).aeval β = 0)
    (hβ_dist : ‖β - (((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ))‖ < (E_num : ℝ) / (E_den : ℝ))
    (hdisk_le : ‖β‖ / (‖β‖ - 1) ≤ (R_num : ℝ) / (R_den : ℝ))
    (hw_le_M : ‖((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)‖ ≤ (M_hi : ℝ) / (M_den : ℝ))
    (hβ_le_M : ‖β‖ ≤ (M_hi : ℝ) / (M_den : ℝ))
    (b : ℤ) (nxt : Option ℕ)
    (hbr : checkHMBranch ar ai D Dpow2 errScale errDen R_num R_den states h
      (remModMonicStep pCoeffs s b) nxt = true)
    (hdisk : β * (intListToPoly s).aeval β + (b : ℂ) ∈ hareMossinghoffDisk β) :
    ∃ k < 2 ^ h, (intListToPoly (states.get h k).1).aeval β =
      β * (intListToPoly s).aeval β + (b : ℂ) := by
  have hstep_eval :
      (intListToPoly (remModMonicStep pCoeffs s b)).aeval β =
        β * (intListToPoly s).aeval β + (b : ℂ) := by
    rw [intListToPoly_remModMonicStep b (hs_len.symm ▸ hd) (by rw [hpLen, hs_len]) hpLast]
    simp only [map_sub, map_add, map_mul, aeval_X, eq_intCast, map_intCast, hβ_root, mul_zero,
      sub_zero]
    ring
  cases nxt with
  | some j =>
    simp only [checkHMBranch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbr
    refine ⟨j, hbr.1, ?_⟩
    rw [hbr.2, hstep_eval]
  | none =>
    exfalso
    simp only [checkHMBranch, decide_eq_true_eq] at hbr
    have hgt := norm_eval_gt_of_homEvalZ_ineq (cs := remModMonicStep pCoeffs s b)
      (by rw [length_remModMonicStep (by rw [hpLen, hs_len]), hs_len]) hd hD hEnum hEden hMden
      hMle hDpow2 herrScale herrDen hβ_le_M hw_le_M hβ_dist.le hRden_pos hbr
    have heval_eq :
        ((intListToPoly (remModMonicStep pCoeffs s b)).map (Int.castRingHom ℂ)).eval β =
          β * (intListToPoly s).aeval β + (b : ℂ) := by
      simpa [aeval_def, eval₂_eq_eval_map] using hstep_eval
    rw [heval_eq] at hgt
    rw [mem_hareMossinghoffDisk_iff] at hdisk
    linarith

/-- Soundness of the `BVec` Hare–Mossinghoff certificate: passing `checkHMHeader` and
`states.allIdx (checkHMLeaf ...) h 0` certifies that `intListToPoly pCoeffs` divides no Newman
polynomial. -/
theorem not_exists_isNewmanPoly_dvd_of_hmCert {pCoeffs : List ℤ} {d : ℕ}
    {D E_num E_den ar ai B_lo B_den M_hi M_den Dpow2 errScale errDen R_num R_den : ℤ}
    {states : BVec (List ℤ × Option ℕ × Option ℕ)} {h : ℕ}
    (hhdr : checkHMHeader pCoeffs d D E_num E_den ar ai B_lo B_den M_hi M_den
      Dpow2 errScale errDen R_num R_den states h = true)
    (hall : states.allIdx
      (checkHMLeaf pCoeffs d ar ai D Dpow2 errScale errDen R_num R_den states h) h 0 = true) :
    ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ intListToPoly pCoeffs ∣ N := by
  simp only [checkHMHeader, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhdr
  rcases hhdr with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hD⟩, hEnum⟩, hEden⟩, hBden⟩, hBlo⟩, hMden⟩, hMle⟩, hpLen⟩, hpLast⟩,
      hDpow2⟩, herrScale⟩, herrDen⟩, hRnum⟩, hRden⟩, hprox⟩, hBloIneq⟩, hEMIneq⟩, hMhiIneq⟩,
      _⟩, hinit⟩
  obtain ⟨β, hβ_root, hβ_dist⟩ := exists_root_of_checkRootProxZ hpLen hd hD hEnum hEden hprox
  obtain ⟨h1_lt_β, hdisk_le, hw_le_M, hβ_le_M⟩ := hm_header_bounds hD hEnum hEden hBden hBlo hMden
    hβ_dist hBloIneq hEMIneq hMhiIneq
  have hdisk_le_R : ‖β‖ / (‖β‖ - 1) ≤ (R_num : ℝ) / (R_den : ℝ) := by
    rwa [hRnum, hRden]
  have hRden_pos : 0 < R_den := by omega
  have hleaves := (BVec.allIdx_eq_true_iff _ h 0 states).mp hall |>.2
  let S : Set ℂ := {z : ℂ | ∃ k < 2 ^ h, (intListToPoly (states.get h k).1).aeval β = z}
  refine not_exists_isNewmanPoly_dvd_of_invariant_set h1_lt_β hβ_root (S := S) ?_ ?_ ?_ ?_
  · refine ⟨0, pow_pos two_pos h, ?_⟩
    rw [hinit, intListToPoly_cons, intListToPoly_replicate_zero, mul_zero, add_zero, map_one,
      map_one]
  · intro ω hω hdisk
    rcases hω with ⟨k, hk, rfl⟩
    have hleaf := hleaves k hk
    rw [Nat.zero_mul, Nat.zero_add] at hleaf
    simp only [checkHMLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨⟨hs_len, _⟩, hbr0⟩, _⟩
    obtain ⟨j, hj, heq⟩ := hm_branch_step hd hD hEnum hEden hMden hMle hpLen hpLast hDpow2
      herrScale herrDen hRden_pos hs_len hβ_root hβ_dist hdisk_le_R hw_le_M hβ_le_M
      0 _ hbr0 (by simpa using hdisk)
    exact ⟨j, hj, by simpa using heq⟩
  · intro ω hω hdisk
    rcases hω with ⟨k, hk, rfl⟩
    have hleaf := hleaves k hk
    rw [Nat.zero_mul, Nat.zero_add] at hleaf
    simp only [checkHMLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨⟨hs_len, _⟩, _⟩, hbr1⟩
    obtain ⟨j, hj, heq⟩ := hm_branch_step hd hD hEnum hEden hMden hMle hpLen hpLast hDpow2
      herrScale herrDen hRden_pos hs_len hβ_root hβ_dist hdisk_le_R hw_le_M hβ_le_M
      1 _ hbr1 (by simpa using hdisk)
    exact ⟨j, hj, by simpa using heq⟩
  · rintro ⟨k, hk, h0_eq⟩
    have hleaf := hleaves k hk
    rw [Nat.zero_mul, Nat.zero_add] at hleaf
    simp only [checkHMLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨⟨hs_len, hnz⟩, _⟩, _⟩
    have hgt := norm_eval_gt_of_homEvalZ_ineq (cs := (states.get h k).1) (B_int := 0) hs_len hd hD
      hEnum hEden hMden hMle hDpow2 herrScale herrDen hβ_le_M hw_le_M hβ_dist.le Int.zero_lt_one
      (by simpa only [zero_mul, zero_add, mul_one, one_mul] using hnz)
    have heval0 : ((intListToPoly (states.get h k).1).map (Int.castRingHom ℂ)).eval β = 0 := by
      simpa [aeval_def, eval₂_eq_eval_map] using h0_eq
    rw [heval0, norm_zero] at hgt
    norm_num at hgt

end HornerCertChecker

/-! ### Concrete Unit Witnesses -/

section ConcreteWitnesses

private def deg4StatesBVec : BVec (List ℤ × Option ℕ × Option ℕ) :=
  let s0 : List ℤ × Option ℕ × Option ℕ := ([1, 0, 0, 0], some 1, some 2)
  let pad2 := BVec.pair (BVec.leaf s0) (BVec.leaf s0)
  let pad4 := BVec.pair pad2 pad2
  let pad8 := BVec.pair pad4 pad4
  let lll := BVec.pair
    (BVec.pair (BVec.leaf s0) (BVec.leaf ([0, 1, 0, 0], some 3, some 4)))
    (BVec.pair (BVec.leaf ([1, 1, 0, 0], some 5, some 6))
      (BVec.leaf ([0, 0, 1, 0], some 7, some 8)))
  let llr := BVec.pair
    (BVec.pair (BVec.leaf ([1, 0, 1, 0], some 9, some 10))
      (BVec.leaf ([0, 1, 1, 0], some 11, none)))
    (BVec.pair (BVec.leaf ([1, 1, 1, 0], none, none))
      (BVec.leaf ([0, 0, 0, 1], some 12, some 13)))
  let lrl := BVec.pair
    (BVec.pair (BVec.leaf ([1, 0, 0, 1], some 14, some 11))
      (BVec.leaf ([0, 1, 0, 1], none, none)))
    (BVec.pair (BVec.leaf ([1, 1, 0, 1], none, none))
      (BVec.leaf ([0, 0, 1, 1], none, none)))
  let lrr := BVec.pair
    (BVec.pair (BVec.leaf ([-1, -1, 1, 1], some 15, some 16))
      (BVec.leaf ([0, -1, 1, 1], some 17, some 18)))
    (BVec.pair (BVec.leaf ([-1, 0, 1, 1], none, none))
      (BVec.leaf ([-1, -2, 0, 2], none, none)))
  let rll := BVec.pair
    (BVec.pair (BVec.leaf ([0, -2, 0, 2], none, some 15))
      (BVec.leaf ([-1, -1, 0, 2], none, none)))
    (BVec.pair (BVec.leaf ([0, -1, 0, 2], none, none)) (BVec.leaf s0))
  BVec.pair (BVec.pair (BVec.pair lll llr) (BVec.pair lrl lrr))
    (BVec.pair (BVec.pair rll pad4) pad8)

/-- Positive witness: $X^4 - X^3 - X^2 + X + 1$ divides no Newman polynomial, certified in
Lean via a 19-state balanced-tree Hare–Mossinghoff certificate. -/
private theorem hornerCert_witness_deg4_newman_free :
    ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ intListToPoly [1, 1, -1, -1, 1] ∣ N := by
  have hhdr : checkHMHeader [1, 1, -1, -1, 1] 4 268435456 1 1000000 320093283
      147069732 1312 1000 14 10 374144419156711147060143317175368453031918731001856
      10976 1000000000 1312 312 deg4StatesBVec 5 = true := by
    decide
  have hall : deg4StatesBVec.allIdx
      (checkHMLeaf [1, 1, -1, -1, 1] 4 320093283 147069732 268435456
        374144419156711147060143317175368453031918731001856 10976 1000000000 1312 312
        deg4StatesBVec 5) 5 0 = true := by
    decide
  exact not_exists_isNewmanPoly_dvd_of_hmCert hhdr hall

/-- Negative witness: marking the `0`-branch (`X`) of `[1, 0, 0, 0]` as `none` is rejected by
`checkHMLeaf` because the root modulus lies inside the Hare–Mossinghoff disk radius. -/
private theorem not_checkHMLeaf_deg4_bogus_escape :
    checkHMLeaf [1, 1, -1, -1, 1] 4 320093283 147069732 268435456
      374144419156711147060143317175368453031918731001856 10976 1000000000 1312 312
      (.leaf ([1, 0, 0, 0], none, none)) 0 0 ([1, 0, 0, 0], none, none) = false := by
  decide

end ConcreteWitnesses

end PaperLib.Polynomial
