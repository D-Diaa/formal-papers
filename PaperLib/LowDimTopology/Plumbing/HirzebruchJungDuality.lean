module

public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung
public import PaperLib.NumberTheory.GaussSum.DedekindSum

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Hirzebruch–Jung Duality, the Brieskorn–Hirzebruch Dedekind Identity, and Star-Shaped Plumbings

This module extends `PaperLib.LowDimTopology.Plumbing.HirzebruchJung` with five reusable
arithmetical and graph-theoretic components for cyclic quotient singularities, Dedekind sums, and
star-shaped (Seifert/Brieskorn) plumbings:

## Main declarations

1. **Modular inverse representative and reversal symmetry**: `hjInvRep p q := ((q : ZMod p)⁻¹).val`,
   its congruence, involution, and reflection API, and
   `hjExpand p (hjInvRep p q) = (hjExpand p q).reverse` with length and entry-sum invariance.
2. **Closed-form expansions and entry-sum rigidity**: `hjExpand p 1 = [p]`,
   `hjExpand p (p - 1) = List.replicate (p - 1) 2`, `hjExpand (2 * m + 1) 2 = [m + 1, 2]`,
   `hjExpand (4 * m) (2 * m + 1) = [2, m + 1, 2]`, and
   `2 * (hjExpand p q).length ≤ (hjExpand p q).sum` with equality iff `q = p - 1`.
3. **Riemenschneider duality**: `(hjExpand p q).sum + (hjExpand p (p - q)).sum =
   3 * ((hjExpand p q).length + (hjExpand p (p - q)).length) - 2`.
4. **Brieskorn–Hirzebruch Dedekind identity and cyclic Hitchin–Thorpe inequality**:
   `4 * GaussSum.dedekindSum q p = ((hjExpand p q).sum + (hjInvRep p q + q) / p) / 3 -
   (hjExpand p q).length` and the sharp inequality
   `2 * ((hjExpand p q).length + 1 - 1 / p) ≤ (hjExpand p q).sum + (hjInvRep p q + q) / p` with
   equality iff `q = p - 1`.
5. **Star-shaped (Brieskorn) plumbings and Schur-complement negative definiteness**: `starPlumbing`
   and `hjStarPlumbing` on `StarVertex len := Option (Σ i : Fin r, Fin (len i))`, acyclicity,
   connectivity, `∑ i, q i / p i < b → (hjStarPlumbing b p q).IsNegativeDefinite`, plus the
   Brieskorn `(2, 3, 5)` (`E₈`) positive witness and affine `Ẽ₆` (`(3, 3, 3)`) sharpness witness.
-/

public section

namespace TauCeti

/-! ### Part 1: Modular Inverse Representative and Reversal Symmetry of `hjExpand` -/

/-- The canonical modular inverse representative `q' ∈ {0, …, p - 1}` of `q` modulo `p`, defined as
`((q : ZMod p)⁻¹).val`. When `0 < q < p` and `Nat.Coprime p q`, `hjInvRep p q` is the unique
natural number `0 < q' < p` satisfying `(q * q') % p = 1`. -/
def hjInvRep (p q : ℕ) : ℕ :=
  ((q : ZMod p)⁻¹).val

/-- Definitional unfolding of `hjInvRep`. -/
theorem hjInvRep_def (p q : ℕ) : hjInvRep p q = ((q : ZMod p)⁻¹).val := by rfl

private lemma zmod_inv_mul_eq_one {p q : ℕ} (hcop : Nat.Coprime p q) :
    (q : ZMod p) * (q : ZMod p)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (q : ZMod p) ((ZMod.isUnit_iff_coprime q p).mpr hcop.symm)

private lemma zmod_hjInvRep_cast {p q : ℕ} [NeZero p] :
    (hjInvRep p q : ZMod p) = (q : ZMod p)⁻¹ :=
  ZMod.natCast_zmod_val _

/-- For `0 < q < p` with `Nat.Coprime p q`, `(q * hjInvRep p q) % p = 1`. -/
theorem mul_hjInvRep_mod {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (q * hjInvRep p q) % p = 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have hz : (((q * hjInvRep p q : ℕ) : ZMod p)).val = (1 : ZMod p).val := by
    rw [Nat.cast_mul, zmod_hjInvRep_cast, zmod_inv_mul_eq_one hcop]
  rwa [ZMod.val_natCast, ZMod.val_one p] at hz

/-- Commuted modular-inverse congruence `(hjInvRep p q * q) % p = 1` for `0 < q < p` coprime. -/
theorem hjInvRep_mul_mod {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (hjInvRep p q * q) % p = 1 := by
  rw [mul_comm, mul_hjInvRep_mod hq hqp hcop]

/-- For `0 < q < p`, `hjInvRep p q < p`. -/
theorem hjInvRep_lt {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    hjInvRep p q < p := by
  have : NeZero p := ⟨by omega⟩
  exact ZMod.val_lt _

/-- For `0 < q < p` with `Nat.Coprime p q`, `0 < hjInvRep p q`. -/
theorem hjInvRep_pos {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    0 < hjInvRep p q := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hm := mul_hjInvRep_mod hq hqp hcop
  rw [h0, mul_zero, Nat.zero_mod] at hm; exact zero_ne_one hm

/-- Uniqueness characterization of `hjInvRep p q`: for `0 < q < p` coprime, a natural number
`r < p` equals `hjInvRep p q` if and only if `(q * r) % p = 1`. -/
theorem eq_hjInvRep_iff {p q r : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hr : r < p) :
    r = hjInvRep p q ↔ (q * r) % p = 1 := by
  refine ⟨fun h ↦ h ▸ mul_hjInvRep_mod hq hqp hcop, fun hmod ↦ ?_⟩
  have : NeZero p := ⟨by omega⟩
  have hz : (q : ZMod p) * (r : ZMod p) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod, Nat.cast_one]
  have hinv : (r : ZMod p) = (q : ZMod p)⁻¹ := by
    calc (r : ZMod p) = (q : ZMod p)⁻¹ * ((q : ZMod p) * (r : ZMod p)) := by
          rw [← mul_assoc, mul_comm (q : ZMod p)⁻¹, zmod_inv_mul_eq_one hcop, one_mul]
      _ = (q : ZMod p)⁻¹ := by rw [hz, mul_one]
  calc r = (r : ZMod p).val := (ZMod.val_natCast_of_lt hr).symm
    _ = ((q : ZMod p)⁻¹).val := by rw [hinv]
    _ = hjInvRep p q := by rfl

/-- For `0 < q < p` with `Nat.Coprime p q`, `p` and `hjInvRep p q` are coprime. -/
theorem coprime_hjInvRep {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    Nat.Coprime p (hjInvRep p q) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdiv : (q * hjInvRep p q) / p * p + 1 = q * hjInvRep p q := by
    have hd := Nat.div_add_mod (q * hjInvRep p q) p
    rw [mul_comm, mul_hjInvRep_mod hq hqp hcop] at hd; exact hd
  exact Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left p _) _)).mp
      (hdiv.symm ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right p _) q))

/-- Involutive property of `hjInvRep`: for `0 < q < p` coprime,
`hjInvRep p (hjInvRep p q) = q`. -/
theorem hjInvRep_hjInvRep {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    hjInvRep p (hjInvRep p q) = q :=
  ((eq_hjInvRep_iff (hjInvRep_pos hq hqp hcop) (hjInvRep_lt hq hqp)
    (coprime_hjInvRep hq hqp hcop) hqp).mpr (hjInvRep_mul_mod hq hqp hcop)).symm

/-- For `2 ≤ p`, the modular inverse representative of `1` modulo `p` is `1`. -/
@[simp]
theorem hjInvRep_one {p : ℕ} (hp : 2 ≤ p) : hjInvRep p 1 = 1 :=
  ((eq_hjInvRep_iff zero_lt_one (by omega) (Nat.coprime_one_right p) (by omega)).mpr
    (by rw [one_mul, Nat.mod_eq_of_lt (by omega)])).symm

private lemma coprime_sub_self_right {p q : ℕ} (hle : q ≤ p) (hcop : Nat.Coprime p q) :
    Nat.Coprime p (p - q) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_coprimes hcop (Nat.gcd_dvd_left p (p - q))
    ((Nat.dvd_add_right (Nat.gcd_dvd_right p (p - q))).mp
      ((Nat.sub_add_cancel hle).symm ▸ Nat.gcd_dvd_left p (p - q)))

/-- Reflection rule for `hjInvRep`: for `0 < q < p` coprime,
`hjInvRep p (p - q) = p - hjInvRep p q`. -/
theorem hjInvRep_sub {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    hjInvRep p (p - q) = p - hjInvRep p q := by
  have hcop_sub := coprime_sub_self_right (le_of_lt hqp) hcop
  have hq'_pos := hjInvRep_pos hq hqp hcop
  have hq'_lt := hjInvRep_lt hq hqp
  refine ((eq_hjInvRep_iff (by omega) (by omega) hcop_sub (by omega)).mpr ?_).symm
  have : Fact (1 < p) := ⟨by omega⟩
  have hz : (((p - q) * (p - hjInvRep p q) : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hqp), Nat.cast_sub (le_of_lt hq'_lt),
      ZMod.natCast_self, zero_sub, zero_sub, neg_mul_neg, zmod_hjInvRep_cast,
      zmod_inv_mul_eq_one hcop]
  have hval := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_one p] at hval

/-- For `2 ≤ p`, the modular inverse representative of `p - 1` modulo `p` is `p - 1`. -/
@[simp]
theorem hjInvRep_pred {p : ℕ} (hp : 2 ≤ p) : hjInvRep p (p - 1) = p - 1 := by
  rw [hjInvRep_sub zero_lt_one (by omega) (Nat.coprime_one_right p), hjInvRep_one hp]

private def hjReflDiag : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

private lemma hjReflDiag_mul_self : hjReflDiag * hjReflDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hjReflDiag, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hjReflDiag_step (a : ℤ) :
    hjReflDiag * (hjStepMatrix a).transpose * hjReflDiag = hjStepMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hjReflDiag, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hjMatrix_reverse_eq_conj (l : List ℤ) :
    hjMatrix l.reverse = hjReflDiag * (hjMatrix l).transpose * hjReflDiag := by
  induction l with
  | nil => simp [hjReflDiag_mul_self]
  | cons a rest ih =>
    rw [List.reverse_cons, hjMatrix_append, hjMatrix_singleton, ih, hjMatrix_cons,
      Matrix.transpose_mul]
    calc hjReflDiag * (hjMatrix rest).transpose * hjReflDiag * hjStepMatrix a
        = hjReflDiag * (hjMatrix rest).transpose * hjReflDiag *
            (hjReflDiag * (hjStepMatrix a).transpose * hjReflDiag) := by rw [hjReflDiag_step]
      _ = hjReflDiag * ((hjMatrix rest).transpose * (hjStepMatrix a).transpose) *
            hjReflDiag := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc hjReflDiag hjReflDiag, hjReflDiag_mul_self, Matrix.one_mul]

private lemma hjExpand_unique_of_continuants {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) {l : List ℤ} (hne : l ≠ []) (htwo : ∀ x ∈ l, 2 ≤ x)
    (hp : minusContinuant l = (p : ℤ)) (hq_eq : minusContinuant l.tail = (q : ℤ)) :
    hjExpand p q = l :=
  (existsUnique_minusContinuant_eq hq hqp hcop).unique
    ⟨hjExpand_ne_nil hq hqp hcop, fun _ hx ↦ two_le_of_mem_hjExpand hq hqp hcop hx,
      minusContinuant_hjExpand hq hqp hcop, minusContinuant_tail_hjExpand hq hqp hcop⟩
    ⟨hne, htwo, hp, hq_eq⟩

/-- **Modular-inverse reversal symmetry of Hirzebruch–Jung expansions**: for every coprime pair
`0 < q < p`, the Hirzebruch–Jung expansion of `(p, hjInvRep p q)` is the reversal of
`hjExpand p q`. -/
theorem hjExpand_hjInvRep {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    hjExpand p (hjInvRep p q) = (hjExpand p q).reverse := by
  set l := hjExpand p q
  have hl_ne : l ≠ [] := hjExpand_ne_nil hq hqp hcop
  have hl_rev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hl_ne
  obtain ⟨a, rest, hrev⟩ := List.exists_cons_of_ne_nil hl_rev_ne
  have hl_two : ∀ x ∈ l.reverse, 2 ≤ x := fun x hx ↦
    two_le_of_mem_hjExpand hq hqp hcop (List.mem_reverse.mp hx)
  have hrest_two : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ hl_two x (hrev ▸ List.mem_cons_of_mem a hx)
  have hp_rev : minusContinuant l.reverse = (p : ℤ) := by
    rw [minusContinuant_reverse, minusContinuant_hjExpand hq hqp hcop]
  have htail_pos : 0 < minusContinuant l.reverse.tail := by
    rw [hrev, List.tail_cons]; exact minusContinuant_pos hrest_two
  have htail_lt : minusContinuant l.reverse.tail < (p : ℤ) := by
    rw [← hp_rev, hrev, List.tail_cons]
    exact minusContinuant_lt_cons (hl_two a (hrev ▸ List.mem_cons_self)) hrest_two
  have h01_l : hjMatrix l 0 1 = -minusContinuant l.reverse.tail := by
    have h10 : hjMatrix l.reverse 1 0 = minusContinuant l.reverse.tail := by
      rw [hrev, hjMatrix_cons_one_zero, List.tail_cons]
    have hconj : hjMatrix l.reverse 1 0 = -hjMatrix l 0 1 := by
      rw [hjMatrix_reverse_eq_conj]; simp [hjReflDiag, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have h10_l : hjMatrix l 1 0 = (q : ℤ) := by
    obtain ⟨b, s, hbs⟩ := List.exists_cons_of_ne_nil hl_ne
    have hq_eq : minusContinuant l.tail = (q : ℤ) := minusContinuant_tail_hjExpand hq hqp hcop
    rw [hbs, hjMatrix_cons_one_zero]; simpa [hbs] using hq_eq
  set m11 : ℤ := hjMatrix l 1 1
  have hdet : (p : ℤ) * m11 - -minusContinuant l.reverse.tail * (q : ℤ) = 1 := by
    have hd := det_hjMatrix l
    rwa [Matrix.det_fin_two, hjMatrix_zero_zero, minusContinuant_hjExpand hq hqp hcop, h01_l,
      h10_l] at hd
  set r := (minusContinuant l.reverse.tail).toNat
  have hrZ : (r : ℤ) = minusContinuant l.reverse.tail := Int.toNat_of_nonneg htail_pos.le
  have hmodN : (q * r) % p = 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    have hrel : ((q * r : ℕ) : ℤ) = 1 + (-m11) * (p : ℤ) := by push_cast; rw [hrZ]; linarith
    have hz : (((q * r : ℕ) : ℤ) : ZMod p) = 1 := by
      rw [hrel, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        mul_zero, add_zero]
    rw [Int.cast_natCast] at hz
    have hval := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_one p] at hval
  have hr_eq : r = hjInvRep p q := (eq_hjInvRep_iff hq hqp hcop (by omega)).mpr hmodN
  exact hjExpand_unique_of_continuants (hjInvRep_pos hq hqp hcop) (hjInvRep_lt hq hqp)
    (coprime_hjInvRep hq hqp hcop) hl_rev_ne hl_two hp_rev (by rw [← hr_eq, hrZ])

/-- For `0 < q < p` coprime, `hjExpand p (hjInvRep p q)` and `hjExpand p q` have equal length. -/
theorem length_hjExpand_hjInvRep {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (hjExpand p (hjInvRep p q)).length = (hjExpand p q).length := by
  rw [hjExpand_hjInvRep hq hqp hcop, List.length_reverse]

/-- For `0 < q < p` coprime, `hjExpand p (hjInvRep p q)` and `hjExpand p q` have equal entry
sum. -/
theorem sum_hjExpand_hjInvRep {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    (hjExpand p (hjInvRep p q)).sum = (hjExpand p q).sum := by
  rw [hjExpand_hjInvRep hq hqp hcop, List.sum_reverse]

/-! ### Part 2: Closed-Form Specializations and Entry-Sum Rigidity for `hjExpand` -/

/-- For `2 ≤ p`, the Hirzebruch–Jung expansion of `(p, 1)` is the singleton `[(p : ℤ)]`. -/
@[simp]
theorem hjExpand_one {p : ℕ} (hp : 2 ≤ p) : hjExpand p 1 = [(p : ℤ)] :=
  hjExpand_unique_of_continuants zero_lt_one (by omega) (Nat.coprime_one_right p)
    (List.cons_ne_nil _ _) (fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega) (by simp) (by simp)

/-- For `2 ≤ p`, the Hirzebruch–Jung expansion of `(p, p - 1)` is `List.replicate (p - 1) 2`. -/
@[simp]
theorem hjExpand_pred {p : ℕ} (hp : 2 ≤ p) :
    hjExpand p (p - 1) = List.replicate (p - 1) 2 := by
  have hcop := coprime_sub_self_right (by omega : 1 ≤ p) (Nat.coprime_one_right p)
  have hrep : p - 1 = (p - 2) + 1 := by omega
  refine hjExpand_unique_of_continuants (by omega) (by omega) hcop
    (by rw [hrep, List.replicate_succ]; exact List.cons_ne_nil _ _)
    (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]) ?_ ?_
  · rw [minusContinuant_replicate_two]; omega
  · rw [hrep, List.replicate_succ, List.tail_cons, minusContinuant_replicate_two]; omega

/-- For `1 ≤ m`, `hjExpand (2 * m + 1) 2 = [(m : ℤ) + 1, 2]`. -/
theorem hjExpand_two_mul_add_one_two {m : ℕ} (hm : 1 ≤ m) :
    hjExpand (2 * m + 1) 2 = [(m : ℤ) + 1, 2] := by
  have hcop : Nat.Coprime (2 * m + 1) 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2 * m + 1) 2) m)).mp (Nat.gcd_dvd_left _ _))
  refine hjExpand_unique_of_continuants (by omega) (by omega) hcop (List.cons_ne_nil _ _)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by rw [minusContinuant_cons_cons, minusContinuant_singleton, minusContinuant_nil]; omega)
    (by simp)

/-- For `1 ≤ m`, `hjExpand (4 * m) (2 * m + 1) = [2, (m : ℤ) + 1, 2]`. -/
theorem hjExpand_four_mul_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    hjExpand (4 * m) (2 * m + 1) = [2, (m : ℤ) + 1, 2] := by
  have hcop : Nat.Coprime (4 * m) (2 * m + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd2 : Nat.gcd (4 * m) (2 * m + 1) ∣ 2 :=
      (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp
        ((by ring : 2 * (2 * m + 1) = 4 * m + 2) ▸
          dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2)
    exact Nat.eq_one_of_dvd_one
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd2 m)).mp (Nat.gcd_dvd_right _ _))
  refine hjExpand_unique_of_continuants (by omega) (by omega) hcop (List.cons_ne_nil _ _)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (by rw [minusContinuant_cons_cons, minusContinuant_cons_cons, minusContinuant_singleton,
      minusContinuant_nil]; omega)
    (by simp only [List.tail_cons, minusContinuant_cons_cons, minusContinuant_singleton,
      minusContinuant_nil]; omega)

/-- For every `1 ≤ m`, `hjExpand (4 * m) (2 * m + 1)` has constant length `3`. -/
@[simp]
theorem length_hjExpand_four_mul_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    (hjExpand (4 * m) (2 * m + 1)).length = 3 := by
  rw [hjExpand_four_mul_two_mul_add_one hm]; rfl

private lemma two_mul_length_le_sum_of_two_le {l : List ℤ} (hl : ∀ x ∈ l, 2 ≤ x) :
    2 * (l.length : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hl a List.mem_cons_self
    have hih := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma eq_replicate_two_of_sum_eq_two_mul_length {l : List ℤ} (hl : ∀ x ∈ l, 2 ≤ x)
    (hsum : l.sum = 2 * (l.length : ℤ)) : l = List.replicate l.length 2 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hl a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    have hle := two_mul_length_le_sum_of_two_le hrest
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hsum
    have ha2 : a = 2 := by omega
    rw [ha2, List.length_cons, List.replicate_succ, ← ih hrest (by omega)]

/-- **Entry-sum lower bound**: for every coprime pair `0 < q < p`,
`2 * (hjExpand p q).length ≤ (hjExpand p q).sum`. -/
theorem two_mul_length_le_sum_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    2 * ((hjExpand p q).length : ℤ) ≤ (hjExpand p q).sum :=
  two_mul_length_le_sum_of_two_le fun _ hx ↦ two_le_of_mem_hjExpand hq hqp hcop hx

/-- **Entry-sum rigidity**: for `0 < q < p` coprime,
`(hjExpand p q).sum = 2 * (hjExpand p q).length` if and only if `q = p - 1` (the `A_{p - 1}`
chain of `-2`-spheres). -/
theorem sum_hjExpand_eq_two_mul_length_iff {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    (hjExpand p q).sum = 2 * ((hjExpand p q).length : ℤ) ↔ q = p - 1 := by
  refine ⟨fun hsum ↦ ?_, fun hq_eq ↦ ?_⟩
  · have hrep := eq_replicate_two_of_sum_eq_two_mul_length
      (fun _ hx ↦ two_le_of_mem_hjExpand hq hqp hcop hx) hsum
    have hp_eq := minusContinuant_hjExpand hq hqp hcop
    rw [hrep, minusContinuant_replicate_two] at hp_eq
    have hlen : (hjExpand p q).length = p - 1 := by omega
    have hq_cont := minusContinuant_tail_hjExpand hq hqp hcop
    have hp_sub : p - 1 = (p - 2) + 1 := by omega
    rw [hrep, hlen, hp_sub, List.replicate_succ, List.tail_cons,
      minusContinuant_replicate_two] at hq_cont
    omega
  · subst hq_eq
    rw [hjExpand_pred (by omega), List.sum_replicate, List.length_replicate, nsmul_eq_mul,
      mul_comm]

/-! ### Part 3: Riemenschneider Duality (`q` vs `p - q`) -/

private lemma coprime_add_left_of_coprime {m q : ℕ} (hcop : Nat.Coprime m q) :
    Nat.Coprime (m + q) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_coprimes hcop
    ((Nat.dvd_add_left (Nat.gcd_dvd_right (m + q) q)).mp (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_right _ _)

private lemma coprime_sub_left_of_coprime {p q : ℕ} (hle : q ≤ p) (hcop : Nat.Coprime p q) :
    Nat.Coprime (p - q) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd : Nat.gcd (p - q) q ∣ p - q + q :=
    dvd_add (Nat.gcd_dvd_left (p - q) q) (Nat.gcd_dvd_right (p - q) q)
  rw [Nat.sub_add_cancel hle] at hd
  exact Nat.eq_one_of_dvd_coprimes hcop hd (Nat.gcd_dvd_right (p - q) q)

private lemma hjExpand_add_left_of_lt {m q : ℕ} (hq : 0 < q) (hqm : q < m)
    (hcop : Nat.Coprime m q) :
    ∃ a : ℤ, ∃ rest : List ℤ,
      hjExpand m q = a :: rest ∧ hjExpand (m + q) q = (a + 1) :: rest := by
  obtain ⟨a, rest, hmq⟩ := List.exists_cons_of_ne_nil (hjExpand_ne_nil hq hqm hcop)
  refine ⟨a, rest, hmq, ?_⟩
  have htwo : ∀ x ∈ (a + 1) :: rest, 2 ≤ x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hxs
    · have ha := two_le_of_mem_hjExpand hq hqm hcop (hmq ▸ List.mem_cons_self); omega
    · exact two_le_of_mem_hjExpand hq hqm hcop (hmq ▸ List.mem_cons_of_mem a hxs)
  have hp_mq := minusContinuant_hjExpand hq hqm hcop
  have hq_mq := minusContinuant_tail_hjExpand hq hqm hcop
  rw [hmq] at hp_mq hq_mq; simp only [List.tail_cons] at hq_mq
  have hp_new : minusContinuant ((a + 1) :: rest) = ((m + q : ℕ) : ℤ) := by
    cases rest with
    | nil => rw [minusContinuant_nil] at hq_mq; rw [minusContinuant_singleton] at hp_mq ⊢; omega
    | cons b s => rw [minusContinuant_cons_cons] at hp_mq ⊢; push_cast; linarith
  exact hjExpand_unique_of_continuants hq (by omega) (coprime_add_left_of_coprime hcop)
    (List.cons_ne_nil _ _) htwo hp_new (by simpa using hq_mq)

private lemma hjExpand_two_sub_cons {m q : ℕ} (hq : 0 < q) (hqm : q < m)
    (hcop : Nat.Coprime m q) :
    hjExpand (m + q) m = 2 :: hjExpand m (m - q) := by
  have hcop_top : Nat.Coprime (m + q) m := add_comm m q ▸ coprime_add_left_of_coprime hcop.symm
  have hcop_sub := coprime_sub_self_right (le_of_lt hqm) hcop
  obtain ⟨b, s, hbs⟩ := List.exists_cons_of_ne_nil (hjExpand_ne_nil (by omega) (by omega) hcop_sub)
  have htwo : ∀ x ∈ (2 : ℤ) :: hjExpand m (m - q), 2 ≤ x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact le_rfl
    · exact two_le_of_mem_hjExpand (by omega) (by omega) hcop_sub hxs
  have hm_eq := minusContinuant_hjExpand (by omega) (by omega) hcop_sub
  have htail_eq := minusContinuant_tail_hjExpand (by omega) (by omega) hcop_sub
  have hp_new : minusContinuant ((2 : ℤ) :: hjExpand m (m - q)) = ((m + q : ℕ) : ℤ) := by
    rw [hbs] at hm_eq htail_eq ⊢; simp only [List.tail_cons] at htail_eq
    rw [minusContinuant_cons_cons, hm_eq, htail_eq]; omega
  exact hjExpand_unique_of_continuants (by omega) (by omega) hcop_top (List.cons_ne_nil _ _)
    htwo hp_new (by simpa using hm_eq)

/-- **Riemenschneider duality identity for Hirzebruch–Jung expansions**: for every coprime pair
`0 < q < p`, the entry sums and lengths of `hjExpand p q` and its dual `hjExpand p (p - q)`
satisfy
`(hjExpand p q).sum + (hjExpand p (p - q)).sum =
  3 * ((hjExpand p q).length + (hjExpand p (p - q)).length) - 2`. -/
theorem sum_hjExpand_add_sum_hjExpand_sub {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    (hjExpand p q).sum + (hjExpand p (p - q)).sum =
      3 * (((hjExpand p q).length + (hjExpand p (p - q)).length : ℕ) : ℤ) - 2 := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases hp2 : p = 2
    · have hq1 : q = 1 := by omega
      subst hp2 hq1; simp [hjExpand_one (le_refl 2)]
    · have hstep : ∀ {r : ℕ}, 0 < r → r < p → Nat.Coprime p r → 2 * r < p →
          (hjExpand p r).sum + (hjExpand p (p - r)).sum =
            3 * (((hjExpand p r).length + (hjExpand p (p - r)).length : ℕ) : ℤ) - 2 := by
        intro r hr hrp hcop_r h2r
        set m := p - r
        have hcop_m := coprime_sub_left_of_coprime (le_of_lt hrp) hcop_r
        have hp_eq : p = m + r := by omega
        obtain ⟨a, rest, hmr, hpr⟩ := hjExpand_add_left_of_lt hr (by omega) hcop_m
        have hpm := hjExpand_two_sub_cons hr (by omega) hcop_m
        rw [← hp_eq] at hpr hpm
        have hih := ih m (by omega) hr (by omega) hcop_m
        rw [hpr, hpm]; rw [hmr] at hih
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢; linarith
      have h2q_ne : 2 * q ≠ p := fun heq ↦ by
        have hq1 : q = 1 := Nat.eq_one_of_dvd_coprimes hcop ⟨2, by linarith⟩ (dvd_refl q); omega
      rcases lt_or_gt_of_ne h2q_ne with hlt | hgt
      · exact hstep hq hqp hcop hlt
      · have hsym := hstep (by omega : 0 < p - q) (by omega)
          (coprime_sub_self_right (le_of_lt hqp) hcop) (by omega)
        rw [Nat.sub_sub_self (le_of_lt hqp)] at hsym
        rw [add_comm (hjExpand p q).sum, add_comm (hjExpand p q).length]; exact hsym

/-! ### Part 4: Brieskorn–Hirzebruch Dedekind Identity and Cyclic Hitchin–Thorpe Inequality -/

private lemma ceiling_euclid_step_hjInvRep {p q : ℕ} (hq2 : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    let e := (p + q - 1) / q
    let r := e * q - p
    2 ≤ e ∧ 0 < r ∧ r < q ∧ p + r = e * q ∧ Nat.Coprime q r ∧
      hjExpand p q = (e : ℤ) :: hjExpand q r ∧
      p * hjInvRep q r + 1 = q * hjInvRep p q := by
  have hq : 0 < q := by omega
  set e := (p + q - 1) / q
  set r := e * q - p
  have hmod : e * q + (p + q - 1) % q = p + q - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (p + q - 1) q
  have hrem_lt := Nat.mod_lt (p + q - 1) hq
  have he2 : 2 ≤ e := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hrlt : r < q := by omega
  have hr0 : r ≠ 0 := fun h0 ↦ by
    have hq1 := Nat.eq_one_of_dvd_coprimes hcop ⟨e, by rw [(by omega : p = e * q), mul_comm]⟩
      (dvd_refl q)
    omega
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hpr : p + r = e * q := by omega
  have hcop_qr : Nat.Coprime q r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hgcd : Nat.gcd q r ∣ p := (Nat.dvd_add_iff_left (Nat.gcd_dvd_right q r)).mpr
      (hpr ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) e)
    exact Nat.eq_one_of_dvd_coprimes hcop.symm (Nat.gcd_dvd_left q r) hgcd
  have hexp : hjExpand p q = (e : ℤ) :: hjExpand q r := by
    rw [hjExpand_step hq hqp]; dsimp only; exact ite_eq_right hr0
  set q' := hjInvRep p q
  have hq'_lt := hjInvRep_lt hq hqp
  set m := (q * q') / p
  have hdiv : p * m + 1 = q * q' := by
    have hd := Nat.div_add_mod (q * q') p; rwa [mul_hjInvRep_mod hq hqp hcop] at hd
  have hm_lt : m < q := lt_of_mul_lt_mul_left (by nlinarith : p * m < p * q) (by omega)
  have hm_eq : m = hjInvRep q r := by
    refine (eq_hjInvRep_iff hrpos hrlt hcop_qr hm_lt).mpr ?_
    have : Fact (1 < q) := ⟨hq2⟩
    have hz : (((r * m : ℕ) : ℤ) : ZMod q) = 1 := by
      have hrelZ : ((r * m : ℕ) : ℤ) = 1 + ((e * m - q' : ℤ)) * (q : ℤ) := by
        have hprZ : (p : ℤ) + (r : ℤ) = (e : ℤ) * (q : ℤ) := by exact_mod_cast hpr
        have hdivZ : (p : ℤ) * (m : ℤ) + 1 = (q : ℤ) * (q' : ℤ) := by exact_mod_cast hdiv
        push_cast; linear_combination (m : ℤ) * hprZ - hdivZ
      rw [hrelZ, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        mul_zero, add_zero]
    rw [Int.cast_natCast] at hz
    have hval := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_one q] at hval
  exact ⟨he2, hrpos, hrlt, hpr, hcop_qr, hexp, hm_eq ▸ hdiv⟩

/-- **Brieskorn–Hirzebruch Dedekind sum formula**: for every coprime pair `0 < q < p`, four times
the classical Dedekind sum `GaussSum.dedekindSum q p` equals
`((hjExpand p q).sum + (hjInvRep p q + q) / p) / 3 - (hjExpand p q).length`. -/
theorem four_mul_dedekindSum_eq_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    4 * GaussSum.dedekindSum (q : ℤ) (p : ℤ) =
      (((hjExpand p q).sum : ℚ) + ((hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ)) / 3 -
        ((hjExpand p q).length : ℚ) := by
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_one, GaussSum.dedekindSum_one_left (by omega), hjExpand_one (by omega),
        hjInvRep_one (by omega)]
      simp only [List.sum_cons, List.sum_nil, add_zero, Int.cast_natCast, Nat.cast_one,
        List.length_singleton]
      field_simp; ring
    · obtain ⟨_, hrpos, hrlt, hpr, hcop_qr, hexp, hinv_rel⟩ :=
        ceiling_euclid_step_hjInvRep (by omega) hqp hcop
      set e := (p + q - 1) / q; set r := e * q - p
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp_mod_q : GaussSum.dedekindSum (p : ℤ) (q : ℤ) =
          -GaussSum.dedekindSum (r : ℤ) (q : ℤ) := by
        have hpZ : (p : ℤ) = -(r : ℤ) + (e : ℤ) * (q : ℤ) := by
          have : (p : ℤ) + (r : ℤ) = (e : ℤ) * (q : ℤ) := by exact_mod_cast hpr
          linarith
        rw [hpZ, GaussSum.dedekindSum_add_mul, GaussSum.dedekindSum_neg_left]
      have hrec := GaussSum.dedekindSum_reciprocity_nat q p hq (by omega) hcop.symm
      rw [hp_mod_q] at hrec
      have hih := ih r hrlt hrpos hrlt hcop_qr
      have hprQ : (p : ℚ) + (r : ℚ) = (e : ℚ) * (q : ℚ) := by exact_mod_cast hpr
      have hinvQ : (p : ℚ) * (hjInvRep q r : ℚ) + 1 = (q : ℚ) * (hjInvRep p q : ℚ) := by
        exact_mod_cast hinv_rel
      rw [hexp, List.sum_cons, List.length_cons, Int.cast_add, Int.cast_natCast, Nat.cast_add,
        Nat.cast_one]
      have hih_clear :
          12 * (q : ℚ) * GaussSum.dedekindSum (r : ℤ) (q : ℤ) =
            (q : ℚ) * ((hjExpand q r).sum : ℚ) + (hjInvRep q r : ℚ) + (r : ℚ) -
              3 * (q : ℚ) * ((hjExpand q r).length : ℚ) := by
        have hmul := congrArg ((3 * (q : ℚ)) * ·) hih; field_simp at hmul; linarith
      have h3p' :
          12 * (p : ℚ) * GaussSum.dedekindSum (q : ℤ) (p : ℤ) =
            (p : ℚ) * ((e : ℚ) + ((hjExpand q r).sum : ℚ)) + ((hjInvRep p q : ℚ) + (q : ℚ)) -
              3 * (p : ℚ) * (((hjExpand q r).length : ℚ) + 1) :=
        mul_left_cancel₀ hqQ (by
          linear_combination hrec + (p : ℚ) * hih_clear + hinvQ + (p : ℚ) * hprQ)
      field_simp; linear_combination h3p'

private lemma cyclic_hitchin_thorpe_int_aux {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    0 ≤ (p : ℤ) * ((hjExpand p q).sum - 2 * ((hjExpand p q).length : ℤ) - 2) +
        (hjInvRep p q : ℤ) + (q : ℤ) + 2 ∧
      ((p : ℤ) * ((hjExpand p q).sum - 2 * ((hjExpand p q).length : ℤ) - 2) +
          (hjInvRep p q : ℤ) + (q : ℤ) + 2 = 0 ↔ q = p - 1) := by
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    by_cases hpred : q = p - 1
    · subst hpred
      have h0 : (p : ℤ) * ((hjExpand p (p - 1)).sum - 2 * ((hjExpand p (p - 1)).length : ℤ) - 2) +
          (hjInvRep p (p - 1) : ℤ) + ((p - 1 : ℕ) : ℤ) + 2 = 0 := by
        rw [hjExpand_pred (by omega), hjInvRep_pred (by omega), List.sum_replicate,
          List.length_replicate, nsmul_eq_mul, mul_comm]; omega
      exact ⟨h0.ge, ⟨fun _ ↦ rfl, fun _ ↦ h0⟩⟩
    · suffices hpos : 0 < (p : ℤ) * ((hjExpand p q).sum - 2 * ((hjExpand p q).length : ℤ) - 2) +
          (hjInvRep p q : ℤ) + (q : ℤ) + 2 from
        ⟨hpos.le, ⟨fun h0 ↦ absurd h0 hpos.ne', fun h ↦ absurd h hpred⟩⟩
      by_cases hq1 : q = 1
      · subst hq1
        rw [hjExpand_one (by omega), hjInvRep_one (by omega)]
        simp only [List.sum_cons, List.sum_nil, add_zero, List.length_singleton, Nat.cast_one]
        have : (p : ℤ) * ((p : ℤ) - 2 * 1 - 2) + 1 + 1 + 2 = ((p : ℤ) - 2) ^ 2 := by ring
        rw [this]; exact sq_pos_of_ne_zero (by omega)
      · obtain ⟨he2, hrpos, hrlt, hpr, hcop_qr, hexp, hinv_rel⟩ :=
          ceiling_euclid_step_hjInvRep (by omega) hqp hcop
        set e := (p + q - 1) / q; set r := e * q - p
        obtain ⟨hih_nn, hih_zero⟩ := ih r hrlt hrpos hrlt hcop_qr
        set D : ℤ := (hjExpand q r).sum - 2 * ((hjExpand q r).length : ℤ)
        have hD_nn : 0 ≤ D := by linarith [two_mul_length_le_sum_hjExpand hrpos hrlt hcop_qr]
        have hlhs_eq :
            (p : ℤ) * ((hjExpand p q).sum - 2 * ((hjExpand p q).length : ℤ) - 2) +
                (hjInvRep p q : ℤ) + (q : ℤ) + 2 =
              (p : ℤ) * ((e : ℤ) - 4 + D) + (hjInvRep p q : ℤ) + (q : ℤ) + 2 := by
          rw [hexp, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; dsimp [D]; ring
        rw [hlhs_eq]
        have hq'_pos := hjInvRep_pos hq hqp hcop
        by_cases h4 : 4 ≤ (e : ℤ) + D
        · have : 0 ≤ (p : ℤ) * ((e : ℤ) - 4 + D) := mul_nonneg (by omega) (by omega); omega
        · by_cases hD0 : D = 0
          · have hr_eq : r = q - 1 :=
              (sum_hjExpand_eq_two_mul_length_iff hrpos hrlt hcop_qr).mp
                (by dsimp [D] at hD0; linarith)
            have he3 : e = 3 := by
              have hne2 : e ≠ 2 := fun h2 ↦ hpred (by rw [h2, hr_eq] at hpr; omega)
              omega
            have hp_eq : p = 2 * q + 1 := by rw [he3, hr_eq] at hpr; omega
            have hinvZ : (p : ℤ) * (hjInvRep q r : ℤ) + 1 = (q : ℤ) * (hjInvRep p q : ℤ) := by
              exact_mod_cast hinv_rel
            rw [show hjInvRep q r = q - 1 by rw [hr_eq]; exact hjInvRep_pred (by omega),
              hp_eq] at hinvZ
            have hq'_eq : (hjInvRep (2 * q + 1) q : ℤ) = 2 * (q : ℤ) - 1 :=
              mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) (by
                push_cast at hinvZ; rw [Nat.cast_sub (by omega : 1 ≤ q)] at hinvZ
                linear_combination -hinvZ)
            rw [hD0, he3, hp_eq, hq'_eq]; push_cast; omega
          · have hD1 : D = 1 := by omega
            have he2_eq : e = 2 := by omega
            have hr_ne : r ≠ q - 1 := fun h ↦ hD0 (by
              linarith [(sum_hjExpand_eq_two_mul_length_iff hrpos hrlt hcop_qr).mpr h])
            have hih_pos : 0 < (q : ℤ) * (D - 2) + (hjInvRep q r : ℤ) + (r : ℤ) + 2 :=
              lt_of_le_of_ne hih_nn (fun h0 ↦ hr_ne (hih_zero.mp h0.symm))
            rw [hD1] at hih_pos
            have hp_eqZ : (p : ℤ) = 2 * (q : ℤ) - (r : ℤ) := by
              have hprZ : (p : ℤ) + (r : ℤ) = (e : ℤ) * (q : ℤ) := by exact_mod_cast hpr
              rw [he2_eq, Nat.cast_ofNat] at hprZ; linarith
            have hinvZ : (p : ℤ) * (hjInvRep q r : ℤ) + 1 = (q : ℤ) * (hjInvRep p q : ℤ) := by
              exact_mod_cast hinv_rel
            have hqlhs :
                (q : ℤ) * ((p : ℤ) * ((e : ℤ) - 4 + D) + (hjInvRep p q : ℤ) + (q : ℤ) + 2) =
                  (q : ℤ) * ((hjInvRep q r : ℤ) + (r : ℤ) + 1 - (q : ℤ)) + (q : ℤ) +
                    (hjInvRep q r : ℤ) * ((q : ℤ) - (r : ℤ)) + 1 := by
              rw [he2_eq, hD1, Nat.cast_ofNat]
              linear_combination -hinvZ + ((hjInvRep q r : ℤ) - (q : ℤ)) * hp_eqZ
            have h1 := mul_nonneg (by omega : (0 : ℤ) ≤ q)
              (by omega : 0 ≤ (hjInvRep q r : ℤ) + (r : ℤ) + 1 - (q : ℤ))
            have h2 := mul_nonneg (by omega : (0 : ℤ) ≤ hjInvRep q r)
              (by omega : 0 ≤ (q : ℤ) - (r : ℤ))
            nlinarith

/-- **Cyclic Hitchin–Thorpe inequality for Hirzebruch–Jung expansions**: for every coprime pair
`0 < q < p`,
`2 * ((hjExpand p q).length + 1 - 1 / p) ≤ (hjExpand p q).sum + (hjInvRep p q + q) / p`. -/
theorem two_mul_length_add_one_sub_inv_le_sum_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    2 * (((hjExpand p q).length : ℚ) + 1 - 1 / (p : ℚ)) ≤
      ((hjExpand p q).sum : ℚ) + ((hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
  have hpQ : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hnn : (0 : ℚ) ≤ (p : ℚ) * (((hjExpand p q).sum : ℚ) - 2 * ((hjExpand p q).length : ℚ) - 2) +
      (hjInvRep p q : ℚ) + (q : ℚ) + 2 := by
    exact_mod_cast (cyclic_hitchin_thorpe_int_aux hq hqp hcop).1
  have hdiv : 0 ≤ (((hjExpand p q).sum : ℚ) + ((hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ)) -
      2 * (((hjExpand p q).length : ℚ) + 1 - 1 / (p : ℚ)) := by
    rw [show (((hjExpand p q).sum : ℚ) + ((hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ)) -
        2 * (((hjExpand p q).length : ℚ) + 1 - 1 / (p : ℚ)) =
        ((p : ℚ) * (((hjExpand p q).sum : ℚ) - 2 * ((hjExpand p q).length : ℚ) - 2) +
          (hjInvRep p q : ℚ) + (q : ℚ) + 2) / (p : ℚ) by field_simp; ring]
    exact div_nonneg hnn hp_pos.le
  linarith

/-- **Equality characterization in the cyclic Hitchin–Thorpe inequality**: for `0 < q < p` coprime,
`((hjExpand p q).sum : ℚ) + (hjInvRep p q + q) / p = 2 * ((hjExpand p q).length + 1 - 1 / p)`
holds if and only if `q = p - 1`. -/
theorem sum_hjExpand_add_div_eq_two_mul_iff {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    ((hjExpand p q).sum : ℚ) + ((hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ) =
      2 * (((hjExpand p q).length : ℚ) + 1 - 1 / (p : ℚ)) ↔ q = p - 1 := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← sub_eq_zero,
    show (((hjExpand p q).sum : ℚ) + ((hjInvRep p q : ℚ) + (q : ℚ)) / (p : ℚ)) -
      2 * (((hjExpand p q).length : ℚ) + 1 - 1 / (p : ℚ)) =
      ((p : ℚ) * (((hjExpand p q).sum : ℚ) - 2 * ((hjExpand p q).length : ℚ) - 2) +
        (hjInvRep p q : ℚ) + (q : ℚ) + 2) / (p : ℚ) by field_simp; ring,
    div_eq_zero_iff, or_iff_left hpQ]
  have hcast :
      ((p : ℚ) * (((hjExpand p q).sum : ℚ) - 2 * ((hjExpand p q).length : ℚ) - 2) +
        (hjInvRep p q : ℚ) + (q : ℚ) + 2 = 0) ↔
      ((p : ℤ) * ((hjExpand p q).sum - 2 * ((hjExpand p q).length : ℤ) - 2) +
        (hjInvRep p q : ℤ) + (q : ℤ) + 2 = 0) := by norm_cast
  exact hcast.trans (cyclic_hitchin_thorpe_int_aux hq hqp hcop).2

/-! ### Part 5: Star-Shaped (Brieskorn) Plumbings and Schur-Complement Definiteness -/

/-- Vertex set `Option (Σ i : Fin r, Fin (len i))` of a star-shaped plumbing graph with `r` arms of
lengths `len i`, where `none` is the central vertex and `some ⟨i, j⟩` is the `j`-th vertex along
the `i`-th arm. -/
abbrev StarVertex {r : ℕ} (len : Fin r → ℕ) : Type :=
  Option (Σ i : Fin r, Fin (len i))

/-- Cardinality of `StarVertex len`: one central vertex plus the sum of the `r` arm lengths. -/
theorem card_starVertex {r : ℕ} (len : Fin r → ℕ) :
    Fintype.card (StarVertex len) = 1 + ∑ i : Fin r, len i := by
  rw [Fintype.card_option, Fintype.card_sigma, add_comm]; simp

private def starAdj {r : ℕ} (len : Fin r → ℕ) (u v : StarVertex len) : Prop :=
  match u, v with
  | none, none => False
  | none, some ⟨_, j⟩ => j.1 = 0
  | some ⟨_, j⟩, none => j.1 = 0
  | some ⟨i, j⟩, some ⟨i', j'⟩ => i = i' ∧ (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)

/-- The underlying rooted-tree simple graph on `StarVertex len` of a star-shaped plumbing. -/
def starSimpleGraph {r : ℕ} (len : Fin r → ℕ) : SimpleGraph (StarVertex len) where
  Adj := starAdj len
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some x => dsimp [starAdj] at h; omega⟩

/-- The central vertex `none` is not adjacent to itself in `starSimpleGraph len`. -/
theorem starSimpleGraph_adj_none_none {r : ℕ} (len : Fin r → ℕ) :
    ¬ (starSimpleGraph len).Adj none none := by exact id

/-- `none` is adjacent to `some ⟨i, j⟩` in `starSimpleGraph len` iff `j.1 = 0`. -/
@[simp, grind =]
theorem starSimpleGraph_adj_none_some {r : ℕ} (len : Fin r → ℕ) (i : Fin r) (j : Fin (len i)) :
    (starSimpleGraph len).Adj none (some ⟨i, j⟩) ↔ j.1 = 0 := by exact Iff.rfl

/-- `some ⟨i, j⟩` is adjacent to `none` in `starSimpleGraph len` iff `j.1 = 0`. -/
@[simp, grind =]
theorem starSimpleGraph_adj_some_none {r : ℕ} (len : Fin r → ℕ) (i : Fin r) (j : Fin (len i)) :
    (starSimpleGraph len).Adj (some ⟨i, j⟩) none ↔ j.1 = 0 := by exact Iff.rfl

/-- `some ⟨i, j⟩` and `some ⟨i', j'⟩` are adjacent in `starSimpleGraph len` iff `i = i'` and
`j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1`. -/
@[simp, grind =]
theorem starSimpleGraph_adj_some_some {r : ℕ} (len : Fin r → ℕ)
    (i i' : Fin r) (j : Fin (len i)) (j' : Fin (len i')) :
    (starSimpleGraph len).Adj (some ⟨i, j⟩) (some ⟨i', j'⟩) ↔
      i = i' ∧ (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) := by exact Iff.rfl

/-- Decidable adjacency instance for `starSimpleGraph len`. -/
instance instDecidableAdjStarSimpleGraph {r : ℕ} (len : Fin r → ℕ) :
    DecidableRel (starSimpleGraph len).Adj
  | none, none => isFalse (starSimpleGraph_adj_none_none len)
  | none, some ⟨i, j⟩ => decidable_of_iff' _ (starSimpleGraph_adj_none_some len i j)
  | some ⟨i, j⟩, none => decidable_of_iff' _ (starSimpleGraph_adj_some_none len i j)
  | some ⟨i, j⟩, some ⟨i', j'⟩ =>
      decidable_of_iff' _ (starSimpleGraph_adj_some_some len i i' j j')

/-- The **star-shaped (Seifert/Brieskorn) plumbing** with central framing `-b` (`none`) and `r`
linear arms of lengths `len i` framed by `w i : Fin (len i) → ℤ`. -/
def starPlumbing (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) : PlumbingGraph (StarVertex len) where
  toSimpleGraph := starSimpleGraph len
  decidableAdj := instDecidableAdjStarSimpleGraph len
  weight := fun
    | none => -b
    | some ⟨i, j⟩ => w i j

/-- Definitional unfolding of `starPlumbing`. -/
theorem starPlumbing_def (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) :
    starPlumbing b len w =
      ⟨starSimpleGraph len, instDecidableAdjStarSimpleGraph len,
        fun | none => -b | some ⟨i, j⟩ => w i j⟩ := by rfl

/-- Framing weight of the central vertex `none` in `starPlumbing b len w`. -/
@[simp, grind =]
theorem starPlumbing_weight_none (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) : (starPlumbing b len w).weight none = -b := by rfl

/-- Framing weight of an arm vertex `some ⟨i, j⟩` in `starPlumbing b len w`. -/
@[simp, grind =]
theorem starPlumbing_weight_some (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) (i : Fin r) (j : Fin (len i)) :
    (starPlumbing b len w).weight (some ⟨i, j⟩) = w i j := by rfl

/-- The central vertex `none` is not adjacent to itself in `starPlumbing b len w`. -/
theorem starPlumbing_adj_none_none (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) :
    ¬ (starPlumbing b len w).toSimpleGraph.Adj none none := by exact id

/-- The central vertex `none` is adjacent to `some ⟨i, j⟩` iff `j.1 = 0`. -/
@[simp, grind =]
theorem starPlumbing_adj_none_some (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) (i : Fin r) (j : Fin (len i)) :
    (starPlumbing b len w).toSimpleGraph.Adj none (some ⟨i, j⟩) ↔ j.1 = 0 := by exact Iff.rfl

/-- An arm vertex `some ⟨i, j⟩` is adjacent to `none` iff `j.1 = 0`. -/
@[simp, grind =]
theorem starPlumbing_adj_some_none (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) (i : Fin r) (j : Fin (len i)) :
    (starPlumbing b len w).toSimpleGraph.Adj (some ⟨i, j⟩) none ↔ j.1 = 0 := by exact Iff.rfl

/-- Two arm vertices `some ⟨i, j⟩` and `some ⟨i', j'⟩` are adjacent iff they lie on the same arm
`i = i'` at consecutive positions `j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1`. -/
@[simp, grind =]
theorem starPlumbing_adj_some_some (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) (i i' : Fin r) (j : Fin (len i)) (j' : Fin (len i')) :
    (starPlumbing b len w).toSimpleGraph.Adj (some ⟨i, j⟩) (some ⟨i', j'⟩) ↔
      i = i' ∧ (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) := by exact Iff.rfl

private def starHeight {r : ℕ} {len : Fin r → ℕ} : StarVertex len → ℕ
  | none => 0
  | some ⟨_, j⟩ => j.1 + 1

/-- Every star-shaped plumbing graph has acyclic underlying graph. -/
theorem starPlumbing_isAcyclic (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) :
    (starPlumbing b len w).toSimpleGraph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq starHeight fun v u z hvu hvz hu hz ↦ ?_
  rcases v with _ | ⟨i, j⟩
  · rcases u with _ | _
    · exact absurd hvu id
    · simp [starHeight] at hu
  · rcases u with _ | ⟨i₁, j₁⟩ <;> rcases z with _ | ⟨i₂, j₂⟩
    · rfl
    · simp only [starPlumbing_adj_some_none, starPlumbing_adj_some_some, starHeight] at hvu hvz hz
      omega
    · simp only [starPlumbing_adj_some_some, starPlumbing_adj_some_none, starHeight] at hvu hvz hu
      omega
    · simp only [starPlumbing_adj_some_some, starHeight] at hvu hvz hu hz
      rcases hvu with ⟨rfl, _⟩; rcases hvz with ⟨rfl, _⟩
      have hj : j₁ = j₂ := Fin.ext (by omega)
      rw [hj]

private lemma starPlumbing_reachable_none (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) (i : Fin r) :
    ∀ (k : ℕ) (hk : k < len i),
      (starPlumbing b len w).toSimpleGraph.Reachable none (some ⟨i, ⟨k, hk⟩⟩)
  | 0, hk => SimpleGraph.Adj.reachable ((starPlumbing_adj_none_some b len w i ⟨0, hk⟩).mpr rfl)
  | k + 1, hk =>
    (starPlumbing_reachable_none b len w i k (by omega)).trans
      (SimpleGraph.Adj.reachable
        ((starPlumbing_adj_some_some b len w i i ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr ⟨rfl, Or.inl rfl⟩))

/-- Every star-shaped plumbing graph is connected (as a rooted tree at `none`). -/
theorem starPlumbing_connected (b : ℤ) {r : ℕ} (len : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (len i) → ℤ) :
    (starPlumbing b len w).toSimpleGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hr : ∀ z : StarVertex len, (starPlumbing b len w).toSimpleGraph.Reachable none z := fun
    | none => SimpleGraph.Reachable.refl none
    | some x => starPlumbing_reachable_none b len w x.1 x.2.1 x.2.2
  exact (hr u).symm.trans (hr v)

/-- A Hirzebruch–Jung star-shaped plumbing with central framing `-b` and `r` arms whose negated
framing lists are `hjExpand (p i) (q i)`. -/
def hjStarPlumbing (b : ℤ) {r : ℕ} (p q : Fin r → ℕ) :
    PlumbingGraph (StarVertex fun i ↦ (hjExpand (p i) (q i)).length) :=
  starPlumbing b (fun i ↦ (hjExpand (p i) (q i)).length)
    (fun i j ↦ -(hjExpand (p i) (q i))[j.1])

/-- Definitional unfolding of `hjStarPlumbing`. -/
theorem hjStarPlumbing_def (b : ℤ) {r : ℕ} (p q : Fin r → ℕ) :
    hjStarPlumbing b p q =
      starPlumbing b (fun i ↦ (hjExpand (p i) (q i)).length)
        (fun i j ↦ -(hjExpand (p i) (q i))[j.1]) := by rfl

private def chainQuadEnergy : ∀ (l : List ℤ), ℚ → (Fin l.length → ℚ) → ℚ
  | [], _, _ => 0
  | a :: rest, x₀, y =>
      (a : ℚ) * (y ⟨0, by simp⟩) ^ 2 - 2 * x₀ * y ⟨0, by simp⟩ +
        chainQuadEnergy rest (y ⟨0, by simp⟩) (fun j ↦ y j.succ)

private lemma chainQuadEnergy_lower_bound :
    ∀ (l : List ℤ), (∀ a ∈ l, 2 ≤ a) → ∀ (x₀ : ℚ) (y : Fin l.length → ℚ),
      -((if l = [] then (0 : ℚ) else (minusContinuant l.tail : ℚ)) / (minusContinuant l : ℚ)) *
          x₀ ^ 2 ≤ chainQuadEnergy l x₀ y ∧
        (x₀ = 0 → chainQuadEnergy l x₀ y ≤ 0 → y = 0)
  | [], _, _, _ => ⟨by simp [chainQuadEnergy], fun _ _ ↦ funext fun j ↦ Fin.elim0 j⟩
  | a :: rest, hl, x₀, y => by
    have hrest : ∀ c ∈ rest, 2 ≤ c := fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
    set y₀ : ℚ := y ⟨0, by simp⟩; set y' : Fin rest.length → ℚ := fun j ↦ y j.succ
    obtain ⟨hih_le, hih_zero⟩ := chainQuadEnergy_lower_bound rest hrest y₀ y'
    have hP_pos : (0 : ℚ) < (minusContinuant (a :: rest) : ℚ) := by
      exact_mod_cast minusContinuant_pos hl
    have hQ_pos : (0 : ℚ) < (minusContinuant rest : ℚ) := by
      exact_mod_cast minusContinuant_pos hrest
    have hP_ne := hP_pos.ne'; have hQ_ne := hQ_pos.ne'
    have hcoeff :
        (a : ℚ) - (if rest = [] then (0 : ℚ) else (minusContinuant rest.tail : ℚ)) /
            (minusContinuant rest : ℚ) =
          (minusContinuant (a :: rest) : ℚ) / (minusContinuant rest : ℚ) := by
      cases rest with
      | nil => simp
      | cons c s =>
        rw [ite_eq_right (List.cons_ne_nil c s), List.tail_cons, minusContinuant_cons_cons]
        push_cast; field_simp
    have hsq_id :
        ((a : ℚ) - (if rest = [] then (0 : ℚ) else (minusContinuant rest.tail : ℚ)) /
            (minusContinuant rest : ℚ)) * y₀ ^ 2 - 2 * x₀ * y₀ =
          ((minusContinuant (a :: rest) : ℚ) / (minusContinuant rest : ℚ)) *
              (y₀ - ((minusContinuant rest : ℚ) / (minusContinuant (a :: rest) : ℚ)) * x₀) ^ 2 -
            ((minusContinuant rest : ℚ) / (minusContinuant (a :: rest) : ℚ)) * x₀ ^ 2 := by
      rw [hcoeff]; field_simp; ring
    have hsq_nn : 0 ≤ ((minusContinuant (a :: rest) : ℚ) / (minusContinuant rest : ℚ)) *
        (y₀ - ((minusContinuant rest : ℚ) / (minusContinuant (a :: rest) : ℚ)) * x₀) ^ 2 :=
      mul_nonneg (div_nonneg hP_pos.le hQ_pos.le) (sq_nonneg _)
    refine ⟨by rw [ite_eq_right (List.cons_ne_nil a rest)]; simp only [List.tail_cons,
        chainQuadEnergy]; linarith, fun hx0 hle0 ↦ ?_⟩
    have hle0' : (a : ℚ) * y₀ ^ 2 - 2 * x₀ * y₀ + chainQuadEnergy rest y₀ y' ≤ 0 := hle0
    subst hx0
    have hy0 : y₀ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith :
        ((minusContinuant (a :: rest) : ℚ) / (minusContinuant rest : ℚ)) * y₀ ^ 2 ≤ 0)
        (div_pos hP_pos hQ_pos))
      (sq_nonneg y₀))
    have htail_le0 : chainQuadEnergy rest y₀ y' ≤ 0 := by
      have h0 : (a : ℚ) * y₀ ^ 2 - 2 * 0 * y₀ = 0 := by rw [hy0]; ring
      linarith
    have hy' : y' = 0 := hih_zero hy0 htail_le0
    ext ⟨k, hk⟩
    cases k with
    | zero => exact hy0
    | succ k => exact congrFun hy' ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma chainQuadEnergy_eq_sum :
    ∀ (l : List ℤ) (x₀ : ℚ) (y : Fin l.length → ℚ),
      chainQuadEnergy l x₀ y =
        (∑ j : Fin l.length, (l[j.1] : ℚ) * (y j) ^ 2) -
          2 * (∑ j : Fin l.length, if j.1 = 0 then x₀ * y j else 0) -
          (∑ j : Fin l.length, ∑ j' : Fin l.length,
            if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1 then y j * y j' else 0)
  | [], _, _ => by simp [chainQuadEnergy]
  | a :: rest, x₀, y => by
    rw [chainQuadEnergy, chainQuadEnergy_eq_sum rest (y ⟨0, by simp⟩) (fun j ↦ y j.succ)]
    simp only [List.length_cons, Fin.sum_univ_succ]
    have h0_ite : (∑ j : Fin rest.length, if j.succ.1 = 0 then x₀ * y j.succ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    have hrow0 : (∑ j' : Fin rest.length,
        if (0 : Fin (rest.length + 1)).1 + 1 = j'.succ.1 ∨
            j'.succ.1 + 1 = (0 : Fin (rest.length + 1)).1
        then y 0 * y j'.succ else 0) =
        ∑ j' : Fin rest.length, if j'.1 = 0 then y 0 * y j'.succ else 0 :=
      Finset.sum_congr rfl fun j' _ ↦
        if_congr (by simp only [Fin.val_zero, Fin.val_succ]; omega) rfl rfl
    have hcol0 : (∑ j : Fin rest.length,
        ((if j.succ.1 + 1 = (0 : Fin (rest.length + 1)).1 ∨
            (0 : Fin (rest.length + 1)).1 + 1 = j.succ.1
          then y j.succ * y 0 else 0) +
        ∑ j' : Fin rest.length,
          if j.succ.1 + 1 = j'.succ.1 ∨ j'.succ.1 + 1 = j.succ.1
          then y j.succ * y j'.succ else 0)) =
        (∑ j : Fin rest.length, if j.1 = 0 then y 0 * y j.succ else 0) +
        ∑ j : Fin rest.length, ∑ j' : Fin rest.length,
          if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1 then y j.succ * y j'.succ else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· + ·)
        (if_congr (by simp only [Fin.val_zero, Fin.val_succ]; omega) (mul_comm _ _) rfl)
        (Finset.sum_congr rfl fun j' _ ↦
          if_congr (by simp only [Fin.val_succ]; omega) rfl rfl)
    rw [h0_ite, hrow0, hcol0]
    simp only [Fin.val_zero, ↓reduceIte, zero_add, add_zero, Fin.zero_eta, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, one_ne_zero, or_self]
    ring

private lemma neg_starPlumbing_intersectionForm_eq_sum_arms (b : ℤ) {r : ℕ}
    (l : Fin r → List ℤ) (x : StarVertex (fun i ↦ (l i).length) → ℤ) :
    -((starPlumbing b (fun i ↦ (l i).length)
        (fun i j ↦ -(l i)[j.1])).intersectionForm x x : ℚ) =
      (b : ℚ) * (x none : ℚ) ^ 2 +
        ∑ i : Fin r, chainQuadEnergy (l i) (x none : ℚ) (fun j ↦ (x (some ⟨i, j⟩) : ℚ)) := by
  set P := starPlumbing b (fun i ↦ (l i).length) (fun i j ↦ -(l i)[j.1])
  rw [P.intersectionForm_self x]; push_cast
  simp only [Fintype.sum_option, Fintype.sum_sigma, P, starPlumbing_weight_none,
    starPlumbing_weight_some, starPlumbing_adj_none_none, starPlumbing_adj_none_some,
    starPlumbing_adj_some_none, starPlumbing_adj_some_some, Int.cast_neg, ↓reduceIte, zero_add]
  have hsome :
      (∑ i : Fin r, ∑ j : Fin (l i).length,
        ((if j.1 = 0 then (x (some ⟨i, j⟩) : ℚ) * (x none : ℚ) else 0) +
          ∑ i' : Fin r, ∑ j' : Fin (l i').length,
            if i = i' ∧ (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)
            then (x (some ⟨i, j⟩) : ℚ) * (x (some ⟨i', j'⟩) : ℚ) else 0)) =
      (∑ i : Fin r, ∑ j : Fin (l i).length,
        if j.1 = 0 then (x none : ℚ) * (x (some ⟨i, j⟩) : ℚ) else 0) +
      ∑ i : Fin r, ∑ j : Fin (l i).length, ∑ j' : Fin (l i).length,
        if j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1
        then (x (some ⟨i, j⟩) : ℚ) * (x (some ⟨i, j'⟩) : ℚ) else 0 := by
    simp_rw [Finset.sum_add_distrib]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        if_congr Iff.rfl (mul_comm _ _) rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun j' _ ↦ by simp
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsome]
  simp_rw [neg_mul, Finset.sum_neg_distrib, chainQuadEnergy_eq_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- **Schur-complement negative-definiteness theorem for star-shaped plumbings**: if each arm `i`
(`i : Fin r`) has coprime parameters `0 < q i < p i` and the rational Euler number
`(b : ℚ) - ∑ i, (q i : ℚ) / (p i : ℚ)` is strictly positive (i.e. `∑ i, q i / p i < b`), then
`hjStarPlumbing b p q` is negative definite. -/
theorem hjStarPlumbing_isNegativeDefinite {b : ℤ} {r : ℕ} {p q : Fin r → ℕ}
    (hq : ∀ i : Fin r, 0 < q i) (hqp : ∀ i : Fin r, q i < p i)
    (hcop : ∀ i : Fin r, Nat.Coprime (p i) (q i))
    (heuler : (∑ i : Fin r, (q i : ℚ) / (p i : ℚ)) < (b : ℚ)) :
    (hjStarPlumbing b p q).IsNegativeDefinite := by
  rw [(hjStarPlumbing b p q).isNegativeDefinite_iff_forall_intersectionForm_self_neg]
  intro x hx_ne; by_contra hnot_neg; push Not at hnot_neg
  have hform : -((hjStarPlumbing b p q).intersectionForm x x : ℚ) ≤ 0 := by
    have : (0 : ℚ) ≤ ((hjStarPlumbing b p q).intersectionForm x x : ℚ) := by exact_mod_cast hnot_neg
    linarith
  rw [hjStarPlumbing_def,
    neg_starPlumbing_intersectionForm_eq_sum_arms b (fun i ↦ hjExpand (p i) (q i)) x] at hform
  have harm_lb : ∀ i : Fin r,
      -((q i : ℚ) / (p i : ℚ)) * (x none : ℚ) ^ 2 ≤
        chainQuadEnergy (hjExpand (p i) (q i)) (x none : ℚ) (fun j ↦ (x (some ⟨i, j⟩) : ℚ)) :=
    fun i ↦ by
      have hlb := (chainQuadEnergy_lower_bound (hjExpand (p i) (q i))
        (fun _ ha ↦ two_le_of_mem_hjExpand (hq i) (hqp i) (hcop i) ha)
        (x none : ℚ) (fun j ↦ (x (some ⟨i, j⟩) : ℚ))).1
      rw [ite_eq_right (hjExpand_ne_nil (hq i) (hqp i) (hcop i)),
        minusContinuant_hjExpand (hq i) (hqp i) (hcop i),
        minusContinuant_tail_hjExpand (hq i) (hqp i) (hcop i)] at hlb
      simpa using hlb
  have hsum_lb : -(∑ i : Fin r, (q i : ℚ) / (p i : ℚ)) * (x none : ℚ) ^ 2 ≤
      ∑ i : Fin r, chainQuadEnergy (hjExpand (p i) (q i)) (x none : ℚ)
        (fun j ↦ (x (some ⟨i, j⟩) : ℚ)) := by
    simpa [neg_mul, Finset.sum_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ harm_lb i
  have hx0_Q : (x none : ℚ) = 0 := sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith :
      ((b : ℚ) - ∑ i : Fin r, (q i : ℚ) / (p i : ℚ)) * (x none : ℚ) ^ 2 ≤ 0) (by linarith))
    (sq_nonneg _))
  have hx0 : x none = 0 := by exact_mod_cast hx0_Q
  rw [hx0_Q] at hform
  have harm_nn : ∀ i : Fin r,
      0 ≤ chainQuadEnergy (hjExpand (p i) (q i)) 0 (fun j ↦ (x (some ⟨i, j⟩) : ℚ)) := fun i ↦ by
    have h := harm_lb i; rw [hx0_Q] at h; linarith
  have hsum0 : (∑ i : Fin r, chainQuadEnergy (hjExpand (p i) (q i)) 0
      (fun j ↦ (x (some ⟨i, j⟩) : ℚ))) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ harm_nn i)
  refine hx_ne (funext fun v ↦ ?_)
  rcases v with _ | ⟨i, j⟩
  · exact hx0
  · have harm0 : chainQuadEnergy (hjExpand (p i) (q i)) 0 (fun k ↦ (x (some ⟨i, k⟩) : ℚ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ harm_nn k).mp hsum0 i (Finset.mem_univ i)
    have hy0 := (chainQuadEnergy_lower_bound (hjExpand (p i) (q i))
      (fun _ ha ↦ two_le_of_mem_hjExpand (hq i) (hqp i) (hcop i) ha)
      0 (fun k ↦ (x (some ⟨i, k⟩) : ℚ))).2 rfl harm0.le
    have hxj : (x (some ⟨i, j⟩) : ℚ) = 0 := congrFun hy0 j
    exact_mod_cast hxj

/-- The Brieskorn `(2, 3, 5)` (`E₈`) star plumbing with central framing `-2` and three arms
`hjExpand 2 1 = [2]`, `hjExpand 3 2 = [2, 2]`, and `hjExpand 5 4 = [2, 2, 2, 2]`: its central
vertex has degree `3 > 2 = -weight none`, yet its rational Euler number
`2 - (1/2 + 2/3 + 4/5) = 1/30 > 0` makes it negative definite. -/
def brieskorn235StarPlumbing :
    PlumbingGraph (StarVertex fun i : Fin 3 ↦ (hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length) :=
  hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]

/-- `brieskorn235StarPlumbing` is negative definite by `hjStarPlumbing_isNegativeDefinite`. -/
theorem brieskorn235StarPlumbing_isNegativeDefinite :
    brieskorn235StarPlumbing.IsNegativeDefinite := by
  refine hjStarPlumbing_isNegativeDefinite (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · rw [Fin.sum_univ_three]; norm_num

private lemma chainQuadEnergy_congr_list {l₁ l₂ : List ℤ} (h : l₁ = l₂) (x₀ : ℚ) (f : ℕ → ℚ) :
    chainQuadEnergy l₁ x₀ (fun j ↦ f j.1) = chainQuadEnergy l₂ x₀ (fun j ↦ f j.1) := by
  subst h; rfl

/-- Sharpness witness for `hjStarPlumbing_isNegativeDefinite`: the affine `Ẽ₆` star plumbing with
central framing `-2` and three arms `(3, 2)` satisfies `2/3 + 2/3 + 2/3 = 2` (vanishing rational
Euler number) and is not negative definite. -/
theorem not_isNegativeDefinite_affineE6StarPlumbing :
    ¬ (hjStarPlumbing 2 ![3, 3, 3] ![2, 2, 2]).IsNegativeDefinite := by
  intro hneg
  have h32 : hjExpand 3 2 = [2, 2] := hjExpand_pred (by decide)
  let x : StarVertex (fun i : Fin 3 ↦ (hjExpand (![3, 3, 3] i) (![2, 2, 2] i)).length) → ℤ :=
    fun | none => 3 | some ⟨_, j⟩ => 2 - (j.1 : ℤ)
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 none; norm_num [x] at this
  have hneg_x := hneg.intersectionForm_self_neg hx_ne
  have harm : ∀ i : Fin 3,
      chainQuadEnergy (hjExpand (![3, 3, 3] i) (![2, 2, 2] i)) (x none : ℚ)
        (fun j ↦ (x (some ⟨i, j⟩) : ℚ)) = -6 := fun i ↦ by
    have heq : hjExpand (![3, 3, 3] i) (![2, 2, 2] i) = [2, 2] := by fin_cases i <;> simpa using h32
    have hfun : (fun j : Fin (hjExpand (![3, 3, 3] i) (![2, 2, 2] i)).length ↦
        (x (some ⟨i, j⟩) : ℚ)) = fun j ↦ (2 : ℚ) - (j.1 : ℚ) := funext fun j ↦ by simp [x]
    rw [hfun]; change chainQuadEnergy _ (3 : ℚ) (fun j ↦ (2 : ℚ) - (j.1 : ℚ)) = -6
    rw [chainQuadEnergy_congr_list heq 3 (fun k ↦ (2 : ℚ) - (k : ℚ))]; norm_num [chainQuadEnergy]
  have hzero_Q : -((hjStarPlumbing 2 ![3, 3, 3] ![2, 2, 2]).intersectionForm x x : ℚ) = 0 := by
    rw [hjStarPlumbing_def, neg_starPlumbing_intersectionForm_eq_sum_arms 2
      (fun i : Fin 3 ↦ hjExpand (![3, 3, 3] i) (![2, 2, 2] i)) x,
      Fin.sum_univ_three, harm 0, harm 1, harm 2]
    norm_num [x]
  have hzero : (hjStarPlumbing 2 ![3, 3, 3] ![2, 2, 2]).intersectionForm x x = 0 := by
    exact_mod_cast (by linarith :
      ((hjStarPlumbing 2 ![3, 3, 3] ![2, 2, 2]).intersectionForm x x : ℚ) = 0)
  omega

end TauCeti
