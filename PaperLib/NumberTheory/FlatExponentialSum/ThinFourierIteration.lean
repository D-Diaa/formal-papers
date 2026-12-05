module

public import PaperLib.NumberTheory.PrimeCounting.DyadicPrimeCount
public import PaperLib.NumberTheory.GaussSum.TwistedUnitNorm
public import PaperLib.NumberTheory.GaussSum.TwistedUnitSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Thin Fourier Iteration and Symmetric Residue Interval Bounds

Additive exponential `addExp`, normalized Fourier bias modulo $N$, modular inverse reciprocity,
and the dyadic prime-inverse residue iteration $r + s p^{-1} \bmod q$ with distinctness, zero-shift
collision witness, iterative Fourier bias bound, and symmetric residue interval bounds.

## Main declarations
- `FlatExponentialSum.addExp`, `FlatExponentialSum.multisetFourierBias`,
  `FlatExponentialSum.finsetFourierBias`, `FlatExponentialSum.modInvNat`,
  `FlatExponentialSum.modInv_reciprocity`.
- `FlatExponentialSum.iteratedResidueMultiset`, `FlatExponentialSum.iteratedResidueFinset`,
  `FlatExponentialSum.iteratedResidue_nodup`, `FlatExponentialSum.multisetFourierBias_iterated_le`,
  `FlatExponentialSum.ne_zero_of_mem_iteratedResidueFinset`,
  `FlatExponentialSum.iteratedResidue_not_nodup_of_zero_mem`.
- `FlatExponentialSum.symmIntervalFull`, `FlatExponentialSum.symmIntervalNonzero`,
  `FlatExponentialSum.multisetFourierBias_symmIntervalFull_le`,
  `FlatExponentialSum.multisetFourierBias_symmIntervalFull_fifteen_le`,
  `FlatExponentialSum.multisetFourierBias_symmInterval_fifteen_le`,
  `FlatExponentialSum.thinFourierIteration_witness`.
-/
@[expose] public section
namespace FlatExponentialSum
open Finset (Icc Ico Ioc)
open PaperLib.NumberTheory (dyadicPrimes mem_dyadicPrimes_iff dyadicPrimes_nonempty
  dyadicPrimes_eq_of_mem_Ico card_dyadicPrimes_le card_dyadicPrimes_gt)
open Real (cos exp log pi sin sqrt)
/-- The $1$-periodic complex exponential $e(x) = \exp(2 \pi i x)$ for $x \in \mathbb{R}$. -/
noncomputable def addExp (x : ℝ) : ℂ := Complex.exp (2 * pi * Complex.I * x)

/-- Definitional unfolding of `addExp`. -/
theorem addExp_def (x : ℝ) : addExp x = Complex.exp (2 * pi * Complex.I * x) := rfl

/-- `addExp` agrees pointwise with `CircleMethod.stdExp`. -/
theorem addExp_eq_stdExp (x : ℝ) : addExp x = CircleMethod.stdExp x :=
    by rw [addExp_def, CircleMethod.stdExp_def]

/-- Every value of `addExp` lies on the complex unit circle. -/
theorem norm_addExp (x : ℝ) : ‖addExp x‖ = 1 := by
  rw [addExp_def, show 2 * pi * Complex.I * (x : ℂ) =
    ((2 * pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * pi * x)

/-- Multiplying the argument of `addExp` by $n \in \mathbb{N}$ raises `addExp x` to the $n$-th
power. -/
theorem addExp_nat_mul (n : ℕ) (x : ℝ) : addExp ((n : ℝ) * x) = addExp x ^ n :=
    by rw [addExp_eq_stdExp, addExp_eq_stdExp, GaussSum.stdExp_nat_mul]

private lemma addExp_add (x y : ℝ) : addExp (x + y) = addExp x * addExp y :=
    by rw [addExp_def, addExp_def, addExp_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma addExp_intCast (m : ℤ) : addExp (m : ℝ) = 1 := by
  rw [addExp_eq_stdExp, show (m : ℝ) = (m : ℝ) / ((1 : ℕ) : ℝ) by simp,
    ← GaussSum.stdAddChar_intCast_eq_stdExp (m := 1) m,
    Subsingleton.elim (m : ZMod 1) 0, AddChar.map_zero_eq_one]

private lemma addExp_add_intCast (x : ℝ) (m : ℤ) : addExp (x + (m : ℝ)) = addExp x :=
    by rw [addExp_add, addExp_intCast, mul_one]

private lemma norm_addExp_sub_one (x : ℝ) : ‖addExp x - 1‖ = 2 * |sin (pi * x)| := by
  have hexp : addExp x - 1 = Complex.exp (((pi * x : ℝ) : ℂ) * Complex.I) * (2 * Complex.I * (sin
    (pi * x) : ℂ)) := by
    rw [addExp_def, show 2 * pi * Complex.I * (x : ℂ) =
      ((pi * x : ℝ) : ℂ) * Complex.I + ((pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    have h2 : (1 : ℂ) = Complex.exp (((pi * x : ℝ) : ℂ) * Complex.I) * Complex.exp ((-(pi * x : ℝ) :
      ℂ) * Complex.I) := by
      rw [← Complex.exp_add, show ((pi * x : ℝ) : ℂ) * Complex.I +
        (-(pi * x : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
    rw [h2, ← mul_sub]; congr 1; rw [Complex.exp_mul_I, Complex.exp_mul_I]; simp only
      [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
  rw [hexp, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
    Complex.norm_real]; norm_num

private lemma abs_sin_half {x : ℝ} (hx : |x| ≤ 1 / 2) : |sin (pi * x)| = sin (pi * |x|) := by
  have hsn : 0 ≤ sin (pi * |x|) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le
    (abs_nonneg x)) (by nlinarith [Real.pi_pos]); rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hsn ⊢; exact abs_of_nonneg hsn
  · rw [abs_of_nonpos h0] at hsn ⊢; rw [show pi * x = -(pi * (-x)) by ring, Real.sin_neg, abs_neg];
      exact abs_of_nonneg hsn

private lemma addExp_mul_val_div {N : ℕ} [NeZero N] (k : ℕ) (t : ZMod N) : addExp ((k : ℝ) * (t.val
    : ℝ) / (N : ℝ)) = ZMod.stdAddChar ((k : ZMod N) * t) := by
  rw [addExp_eq_stdExp,
    show (k : ℝ) * (t.val : ℝ) / (N : ℝ) = ((k * t.val : ℕ) : ℝ) / (N : ℝ) by push_cast; ring,
    ← GaussSum.stdAddChar_natCast_eq_stdExp, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- The normalized maximum nonzero-frequency Fourier coefficient of a multiset $T$ in
$\mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def multisetFourierBias (N : ℕ) (T : Multiset (ZMod N)) : ℝ := (1 / (T.card : ℝ)) *
    ((Ico 1 N).fold max 0 fun (k : ℕ) ↦ ‖(T.map fun (s : ZMod N) ↦ addExp ((k : ℝ) * (s.val : ℝ) /
    (N : ℝ))).sum‖)

/-- Definitional unfolding of `multisetFourierBias`. -/
theorem multisetFourierBias_def (N : ℕ) (T : Multiset (ZMod N)) : multisetFourierBias N T = (1 /
    (T.card : ℝ)) * ((Ico 1 N).fold max 0 fun (k : ℕ) ↦ ‖(T.map fun (s : ZMod N) ↦ addExp ((k : ℝ) *
    (s.val : ℝ) / (N : ℝ))).sum‖) := rfl
local notation "mBias" => multisetFourierBias
/-- The normalized maximum nonzero-frequency Fourier coefficient of a finset $S \subseteq
\mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def finsetFourierBias (N : ℕ) (S : Finset (ZMod N)) : ℝ := multisetFourierBias N S.val

/-- Definitional unfolding of `finsetFourierBias`. -/
theorem finsetFourierBias_def (N : ℕ) (S : Finset (ZMod N)) : finsetFourierBias N S =
    multisetFourierBias N S.val := rfl

private noncomputable def fSum (N k : ℕ) (T : Multiset (ZMod N)) : ℂ := (T.map fun (s : ZMod N) ↦
    addExp ((k : ℝ) * (s.val : ℝ) / (N : ℝ))).sum

private lemma le_fold_mem {α : Type*} (s : Finset α) (f : α → ℝ) {k : α} (hk : k ∈ s) : f k ≤ s.fold
    max 0 f := by classical rw [Finset.le_fold_max]; exact Or.inr ⟨k, hk, le_rfl⟩

/-- `multisetFourierBias` is always nonnegative. -/
theorem multisetFourierBias_nonneg (N : ℕ) (T : Multiset (ZMod N)) : 0 ≤ multisetFourierBias N T :=
    mul_nonneg (by positivity) (by classical rw [Finset.le_fold_max]; exact Or.inl le_rfl)

/-- `multisetFourierBias` never exceeds $1$. -/
theorem multisetFourierBias_le_one (N : ℕ) (T : Multiset (ZMod N)) : multisetFourierBias N T ≤ 1 :=
    by
  rw [multisetFourierBias_def]; rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · simp [h0]
  · have hcard : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hpos; rw [one_div, inv_mul_le_iff₀
      hcard, mul_one, Finset.fold_max_le]; exact ⟨hcard.le, fun k _ ↦ (norm_multiset_sum_le
      _).trans_eq (by rw [Multiset.map_map]; simp [norm_addExp])⟩

private lemma char_neg_conj {N : ℕ} [NeZero N] (x : ZMod N) : ZMod.stdAddChar (-x) = starRingEnd ℂ
    (ZMod.stdAddChar x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 :=
    (by rw [GaussSum.stdAddChar_eq_stdExp_val, ← addExp_eq_stdExp, norm_addExp]); have hmul :
    ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 :=
    (by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]); have hconj :
    ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 :=
    (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num)
  calc ZMod.stdAddChar (-x)
      = (ZMod.stdAddChar (-x) * ZMod.stdAddChar x) * starRingEnd ℂ (ZMod.stdAddChar x) := by
        linear_combination -ZMod.stdAddChar (-x) * hconj
    _ = starRingEnd ℂ (ZMod.stdAddChar x) := by rw [hmul, one_mul]

private lemma norm_charSum_le {N : ℕ} [NeZero N] (T : Multiset (ZMod N)) {c : ZMod N} (hc : c ≠ 0) :
    ‖(T.map fun (s : ZMod N) ↦ ZMod.stdAddChar (c * s)).sum‖ ≤ mBias N T * (T.card : ℝ) := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [Multiset.card_eq_zero.mp h0]; simp
  · have hc_pos : 1 ≤ c.val := Nat.pos_of_ne_zero fun hval ↦ hc
      (by rw [← ZMod.natCast_zmod_val c, hval, Nat.cast_zero]); have hc_mem : c.val ∈ Ico 1 N :=
      Finset.mem_Ico.mpr ⟨hc_pos, ZMod.val_lt c⟩; have heq : (T.map fun (s : ZMod N) ↦
      ZMod.stdAddChar (c * s)) = (T.map fun (s : ZMod N) ↦ addExp ((c.val : ℝ) * (s.val : ℝ) / (N :
      ℝ))) := by
      refine Multiset.map_congr rfl fun s _ ↦ ?_
      rw [addExp_mul_val_div, ZMod.natCast_zmod_val]
    rw [heq, multisetFourierBias_def]; have hcard_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      hpos.ne'; have hle := le_fold_mem (Ico 1 N) (fun (k : ℕ) ↦ ‖fSum N k T‖) hc_mem; dsimp [fSum]
      at hle; exact hle.trans_eq (by field_simp [hcard_ne])

/-- For $N \ge 1$ and $k \in \mathbb{N}$ not divisible by $N$, the exponential sum of any multiset
$T$ in $\mathbb{Z}/N\mathbb{Z}$ at frequency $k$ is bounded by $|f_T| \cdot |T|$. -/
theorem norm_sum_map_addExp_le_multisetFourierBias {N : ℕ} (hN : 1 ≤ N) (T : Multiset (ZMod N)) {k :
    ℕ} (hk : ¬ (N ∣ k)) : ‖(T.map fun (s : ZMod N) ↦ addExp ((k : ℝ) * (s.val : ℝ) / (N : ℝ))).sum‖
    ≤ multisetFourierBias N T * (T.card : ℝ) := by
  refine (fun (inst : NeZero N) ↦ ?_) ⟨by omega⟩
  rw [Multiset.map_congr rfl fun s _ ↦ addExp_mul_val_div k s]; exact norm_charSum_le T fun h0 ↦ hk
    ((ZMod.natCast_eq_zero_iff k N).mp h0)

private lemma bias_le_half {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {T : Multiset (ZMod q)} (hT : 0 <
    T.card) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k : ℕ, 1 ≤ k → 2 * k < q → ‖fSum q k T‖ ≤ B * (T.card :
    ℝ)) : mBias q T ≤ B := by
  refine (fun (inst : NeZero q) ↦ ?_) ⟨by omega⟩
  rw [multisetFourierBias_def, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hT), mul_comm _ B,
    Finset.fold_max_le]; refine ⟨mul_nonneg hB (Nat.cast_nonneg _), fun k hk ↦ ?_⟩; rcases
    Finset.mem_Ico.mp hk with ⟨hk1, hkq⟩; change ‖fSum q k T‖ ≤ B * (T.card : ℝ)
  by_cases h2k : 2 * k < q
  · exact hbound k hk1 h2k
  · have h2ne : 2 * k ≠ q := fun heq ↦ by
      rcases hq.eq_one_or_self_of_dvd 2 ⟨k, heq.symm⟩ with h1 | h2 <;> omega
    have heq1 : (T.map fun (s : ZMod q) ↦ addExp ((k : ℝ) * (s.val : ℝ) / (q : ℝ))) = (T.map fun (s
      : ZMod q) ↦ ZMod.stdAddChar ((k : ZMod q) * s)) := Multiset.map_congr rfl fun s _ ↦
      addExp_mul_val_div k s; have heq2 : (T.map fun (s : ZMod q) ↦ addExp (((q - k : ℕ) : ℝ) *
      (s.val : ℝ) / (q : ℝ))) = (T.map fun (s : ZMod q) ↦ ZMod.stdAddChar ((k : ZMod q) * s)).map
      (starRingEnd ℂ) := by
      rw [Multiset.map_map]; refine Multiset.map_congr rfl fun s _ ↦ ?_; simp only
        [Function.comp_def]; rw [addExp_mul_val_div]; have hcast : ((q - k : ℕ) : ZMod q) = -(k :
        ZMod q) := eq_neg_of_add_eq_zero_left
        (by rw [← Nat.cast_add, Nat.sub_add_cancel hkq.le, ZMod.natCast_self]); rw [hcast, neg_mul,
        char_neg_conj]
    have hnorm_eq : ‖fSum q k T‖ = ‖fSum q (q - k) T‖ :=
      (by dsimp [fSum]; rw [heq1, heq2, ← map_multiset_sum (starRingEnd ℂ), RCLike.norm_conj]); rw
      [hnorm_eq]; exact hbound (q - k) (by omega) (by omega)

/-- Canonical lift in $\{0, \dots, b - 1\}$ of the modular inverse of $a$ modulo $b$. -/
def modInvNat (a b : ℕ) : ℕ := ((a : ZMod b)⁻¹).val

/-- Definitional unfolding of `modInvNat`. -/
theorem modInvNat_def (a b : ℕ) : modInvNat a b = ((a : ZMod b)⁻¹).val := rfl
local notation "mInv" => modInvNat
private lemma modInv_mul {a b : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime a b) : ((mInv a b : ℕ) : ZMod b)
    * (a : ZMod b) = 1 := by
  refine (fun (inst : NeZero b) ↦ ?_) ⟨by omega⟩
  rw [modInvNat_def, ZMod.natCast_zmod_val, mul_comm]; exact ZMod.mul_inv_of_unit (a : ZMod b)
    ((ZMod.isUnit_iff_coprime a b).mpr hcop)

private lemma prime_cop_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Nat.Coprime p q
    ∧ ((p : ZMod q)⁻¹) * (p : ZMod q) = 1 := by
  have hcop : Nat.Coprime p q :=
    (hq.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hp.pos hd; omega).symm
  exact ⟨hcop, by
    rw [mul_comm]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p q).mpr hcop)⟩

/-- Modular inverse reciprocity for coprime positive integers $a, b$: $\frac{(a^{-1})_b}{b} +
\frac{(b^{-1})_a}{a} - \frac{1}{a b} \in \mathbb{Z}$. -/
theorem modInv_reciprocity {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) : ∃ m : ℤ,
    (modInvNat a b : ℝ) / (b : ℝ) + (modInvNat b a : ℝ) / (a : ℝ) - 1 / ((a : ℝ) * (b : ℝ)) = (m :
    ℝ) := by
  set N : ℤ := (mInv a b : ℤ) * (a : ℤ) + (mInv b a : ℤ) * (b : ℤ) - 1; have hb_dvd : (b : ℤ) ∣ N :=
    by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp [N]; push_cast; rw [ZMod.natCast_self, mul_zero,
      add_zero, modInv_mul hb hcop, sub_self]
  have ha_dvd : (a : ℤ) ∣ N := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp [N]; push_cast; rw [ZMod.natCast_self, mul_zero,
      zero_add, modInv_mul ha hcop.symm, sub_self]
  obtain ⟨m, hm⟩ : (((a * b : ℕ) : ℤ)) ∣ N := Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp ha_dvd) (Int.natCast_dvd.mp hb_dvd)); refine ⟨m, ?_⟩; have ha_ne : (a : ℝ) ≠
    0 := (by positivity); have hb_ne : (b : ℝ) ≠ 0 := (by positivity); have h1 : (N : ℝ) = (((a * b
    : ℕ) : ℤ) * m : ℤ) := (by exact_mod_cast hm); push_cast at h1
  calc (mInv a b : ℝ) / (b : ℝ) + (mInv b a : ℝ) / (a : ℝ) - 1 / ((a : ℝ) * (b : ℝ))
      = (N : ℝ) / ((a : ℝ) * (b : ℝ)) := by dsimp [N]; push_cast; field_simp [ha_ne, hb_ne]
    _ = (m : ℝ) := by rw [h1]; field_simp [ha_ne, hb_ne]

/-- Multiset of residues $r + s p^{-1} \bmod q$ in $\mathbb{Z}/q\mathbb{Z}$ for $1 \le r \le R$,
primes $p \in (P / 2, P]$, and $s \in S(p)$. -/
noncomputable def iteratedResidueMultiset (q R : ℕ) (P : ℝ) (S : ℕ → Multiset ℤ) : Multiset (ZMod q)
    := (Icc 1 R).val.bind fun (r : ℕ) ↦ (dyadicPrimes P).val.bind fun (p : ℕ) ↦ (S p).map fun (s :
    ℤ) ↦ (r : ZMod q) + (s : ZMod q) * ((p : ZMod q)⁻¹)

/-- Definitional unfolding of `iteratedResidueMultiset`. -/
theorem iteratedResidueMultiset_def (q R : ℕ) (P : ℝ) (S : ℕ → Multiset ℤ) : iteratedResidueMultiset
    q R P S = (Icc 1 R).val.bind fun (r : ℕ) ↦ (dyadicPrimes P).val.bind fun (p : ℕ) ↦ (S p).map fun
    (s : ℤ) ↦ (r : ZMod q) + (s : ZMod q) * ((p : ZMod q)⁻¹) := rfl
local notation "iterM" => iteratedResidueMultiset
/-- Finset of residues $r + s p^{-1} \bmod q$ in $\mathbb{Z}/q\mathbb{Z}$ obtained by deduplicating
`iteratedResidueMultiset`. -/
noncomputable def iteratedResidueFinset (q R : ℕ) (P : ℝ) (S : ℕ → Finset ℤ) : Finset (ZMod q) :=
    (iteratedResidueMultiset q R P fun p ↦ (S p).val).toFinset

/-- Definitional unfolding of `iteratedResidueFinset`. -/
theorem iteratedResidueFinset_def (q R : ℕ) (P : ℝ) (S : ℕ → Finset ℤ) : iteratedResidueFinset q R P
    S = (iteratedResidueMultiset q R P fun p ↦ (S p).val).toFinset := rfl

/-- Cardinality of `iteratedResidueMultiset`: $R \sum_{p \in \mathrm{dyadicPrimes}(P)} |S(p)|$. -/
@[simp] theorem card_iteratedResidueMultiset (q R : ℕ) (P : ℝ) (S : ℕ → Multiset ℤ) :
    (iteratedResidueMultiset q R P S).card = R * ∑ p ∈ dyadicPrimes P, (S p).card := by
  rw [iteratedResidueMultiset_def, Multiset.card_bind]
  have hinner : ∀ r : ℕ, ((dyadicPrimes P).val.bind fun (p : ℕ) ↦
      (S p).map fun (s : ℤ) ↦ (r : ZMod q) + (s : ZMod q) * ((p : ZMod q)⁻¹)).card =
      ∑ p ∈ dyadicPrimes P, (S p).card := fun _ ↦ by
    rw [Multiset.card_bind]; exact congr_arg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦
      Multiset.card_map _ _)
  rw [show (Multiset.card ∘ fun (r : ℕ) ↦ (dyadicPrimes P).val.bind fun (p : ℕ) ↦ (S p).map fun (s :
    ℤ) ↦ (r : ZMod q) + (s : ZMod q) * ((p : ZMod q)⁻¹)) = fun (_ : ℕ) ↦ ∑ p ∈ dyadicPrimes P, (S
    p).card from funext hinner]; change ((Icc 1 R).sum fun _ ↦ ∑ p ∈ dyadicPrimes P, (S p).card) =
    _; rw [Finset.sum_const, Nat.card_Icc, show R + 1 - 1 = R by omega, smul_eq_mul]

private lemma cast_natAbs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (by exact_mod_cast hz), ← Int.cast_natCast, Int.natAbs_of_nonneg hz]
  · rw [abs_of_nonpos (by exact_mod_cast hz), ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz,
      Int.cast_neg]

private lemma iter_tuple_inj {q R : ℕ} {P : ℝ} {S : ℕ → Finset ℤ} (hP : 4 ≤ P) (hR : 1 ≤ R) (hq :
    q.Prime) (hq_ge : (R : ℝ) * P ^ 2 ≤ (q : ℝ)) (hS : ∀ p ∈ dyadicPrimes P, ∀ s ∈ S p, s ≠ 0 ∧ |(s
    : ℝ)| < (p : ℝ) / 2) {r₁ r₂ p₁ p₂ : ℕ} {s₁ s₂ : ℤ} (hr₁ : r₁ ∈ (Icc 1 R).val) (hr₂ : r₂ ∈ (Icc 1
    R).val) (hp₁ : p₁ ∈ (dyadicPrimes P).val) (hp₂ : p₂ ∈ (dyadicPrimes P).val) (hs₁ : s₁ ∈ (S
    p₁).val) (hs₂ : s₂ ∈ (S p₂).val) (heq : (r₁ : ZMod q) + (s₁ : ZMod q) * ((p₁ : ZMod q)⁻¹) = (r₂
    : ZMod q) + (s₂ : ZMod q) * ((p₂ : ZMod q)⁻¹)) : r₁ = r₂ ∧ p₁ = p₂ ∧ s₁ = s₂ := by
  rcases mem_dyadicPrimes_iff.mp (Finset.mem_val.mp hp₁) with ⟨hp₁_pr, _, hp₁_hi⟩; rcases
    mem_dyadicPrimes_iff.mp (Finset.mem_val.mp hp₂) with ⟨hp₂_pr, _, hp₂_hi⟩; rcases
    Finset.mem_Icc.mp (Finset.mem_val.mp hr₁) with ⟨hr₁_lo, hr₁_hi⟩; rcases Finset.mem_Icc.mp
    (Finset.mem_val.mp hr₂) with ⟨hr₂_lo, hr₂_hi⟩; have hR1 : (1 : ℝ) ≤ (R : ℝ) :=
    (by exact_mod_cast hR); have hPq : P < (q : ℝ) := (by nlinarith); have hinv₁ := (prime_cop_inv
    hp₁_pr hq (by exact_mod_cast hp₁_hi.trans_lt hPq)).2; have hinv₂ := (prime_cop_inv hp₂_pr hq
    (by exact_mod_cast hp₂_hi.trans_lt hPq)).2; set D : ℤ := ((r₁ : ℤ) - (r₂ : ℤ)) * (p₁ : ℤ) * (p₂
    : ℤ) + (p₂ : ℤ) * s₁ - (p₁ : ℤ) * s₂; have hD_mod : (D : ZMod q) = 0 := by
    have hmul := congr_arg (fun z : ZMod q ↦ z * ((p₁ : ZMod q) * (p₂ : ZMod q))) heq; dsimp [D];
      push_cast; linear_combination hmul - (s₁ : ZMod q) * (p₂ : ZMod q) * hinv₁ + (s₂ : ZMod q) *
      (p₁ : ZMod q) * hinv₂
  have hq_dvd : q ∣ D.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp
    hD_mod); have hD_lt : D.natAbs < q := by
    have habs_r : |(r₁ : ℝ) - (r₂ : ℝ)| ≤ (R : ℝ) - 1 := abs_le.mpr
      ⟨by linarith [show (1 : ℝ) ≤ r₁ by exact_mod_cast hr₁_lo,
          show (r₂ : ℝ) ≤ R by exact_mod_cast hr₂_hi],
       by linarith [show (r₁ : ℝ) ≤ R by exact_mod_cast hr₁_hi,
          show (1 : ℝ) ≤ r₂ by exact_mod_cast hr₂_lo]⟩
    have hp₁_pos : (0 : ℝ) < p₁ := (by exact_mod_cast hp₁_pr.pos); have hp₂_pos : (0 : ℝ) < p₂ :=
      (by exact_mod_cast hp₂_pr.pos); have htri : |(D : ℝ)| ≤ |(r₁ : ℝ) - (r₂ : ℝ)| * ((p₁ : ℝ) *
      p₂) + (p₂ : ℝ) * |(s₁ : ℝ)| + (p₁ : ℝ) * |(s₂ : ℝ)| := by
      dsimp [D]; push_cast; have h1 := abs_sub (((r₁ : ℝ) - r₂) * p₁ * p₂ + p₂ * s₁) (p₁ * s₂); have
        h2 := abs_add_le (((r₁ : ℝ) - r₂) * p₁ * p₂) (p₂ * s₁); rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos hp₁_pos, abs_of_pos hp₂_pos] at h2; rw [abs_mul, abs_of_pos hp₁_pos] at h1;
        linarith
    have hD_real : |(D : ℝ)| < q := by
      have hrmul : |(r₁ : ℝ) - r₂| * ((p₁ : ℝ) * p₂) ≤ ((R : ℝ) - 1) * P ^ 2 := mul_le_mul habs_r
        (by nlinarith) (by positivity) (by linarith); nlinarith [abs_nonneg (s₁ : ℝ), abs_nonneg (s₂
        : ℝ), (hS p₁ (Finset.mem_val.mp hp₁) s₁ (Finset.mem_val.mp hs₁)).2, (hS p₂
        (Finset.mem_val.mp hp₂) s₂ (Finset.mem_val.mp hs₂)).2]
    exact_mod_cast (cast_natAbs D).trans_lt hD_real
  have hD0 : D = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hq_dvd hD_lt); have hp_eq : p₁
    = p₂ := by
    by_contra hne
    have hdvd_s₁ : p₁ ∣ s₁.natAbs := Int.natCast_dvd.mp ((((Nat.coprime_primes hp₁_pr hp₂_pr).mpr
      hne).isCoprime).dvd_of_dvd_mul_left
      ⟨s₂ - ((r₁ : ℤ) - r₂) * p₂, by dsimp [D] at hD0; linear_combination hD0⟩); have hs₁_p := hS p₁
      (Finset.mem_val.mp hp₁) s₁ (Finset.mem_val.mp hs₁); have hgeR : (p₁ : ℝ) ≤ |(s₁ : ℝ)| :=
      (by rw [← cast_natAbs]; exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hs₁_p.1) hdvd_s₁);
      linarith [hs₁_p.2]
  subst hp_eq; have hlin : ((r₁ : ℤ) - (r₂ : ℤ)) * (p₁ : ℤ) = s₂ - s₁ := mul_right_cancel₀
    (Nat.cast_ne_zero.mpr hp₁_pr.ne_zero) (by dsimp [D] at hD0; linear_combination hD0); have hr_eq
    : r₁ = r₂ := by
    by_contra hr_ne
    have h1R : (1 : ℝ) ≤ ((((r₁ : ℤ) - r₂).natAbs : ℕ) : ℝ) :=
      (by exact_mod_cast Int.natAbs_pos.mpr (show (r₁ : ℤ) - r₂ ≠ 0 by omega)); rw [cast_natAbs]
      at h1R; push_cast at h1R; have hp₁_pos : (0 : ℝ) < p₁ := (by exact_mod_cast hp₁_pr.pos); have
      hlinR : ((r₁ : ℝ) - r₂) * p₁ = (s₂ : ℝ) - s₁ := (by exact_mod_cast hlin); have habs_lhs : (p₁
      : ℝ) ≤ |((r₁ : ℝ) - r₂) * p₁| := (by rw [abs_mul, abs_of_pos hp₁_pos]; nlinarith); rw [hlinR]
      at habs_lhs; linarith [abs_sub (s₂ : ℝ) (s₁ : ℝ), (hS p₁ (Finset.mem_val.mp hp₁) s₁
      (Finset.mem_val.mp hs₁)).2, (hS p₁ (Finset.mem_val.mp hp₁) s₂ (Finset.mem_val.mp hs₂)).2]
  subst hr_eq; exact ⟨rfl, rfl, by omega⟩

/-- When $4 \le P$, $1 \le R$, $q$ is a prime with $R P^2 \le q$, and every $s \in S(p)$ for $p \in
(P / 2, P]$ satisfies $s \ne 0$ and $|s| < p / 2$, the multiset `iteratedResidueMultiset q R P (fun
p => (S p).val)` has no duplicate elements modulo $q$. -/
theorem iteratedResidue_nodup {q R : ℕ} {P : ℝ} {S : ℕ → Finset ℤ} (hP : 4 ≤ P) (hR : 1 ≤ R) (hq :
    q.Prime) (hq_ge : (R : ℝ) * P ^ 2 ≤ (q : ℝ)) (hS : ∀ p ∈ dyadicPrimes P, ∀ s ∈ S p, s ≠ 0 ∧ |(s
    : ℝ)| < (p : ℝ) / 2) : (iteratedResidueMultiset q R P fun p ↦ (S p).val).Nodup := by
  rw [iteratedResidueMultiset_def, Multiset.nodup_bind]; refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [Multiset.nodup_bind]; refine ⟨fun p hp ↦ (Multiset.nodup_map_iff_inj_on (S p).nodup).mpr fun
      s₁ hs₁ s₂ hs₂ heq ↦ (iter_tuple_inj hP hR hq hq_ge hS hr hr hp hp hs₁ hs₂ heq).2.2, ?_⟩;
      refine Multiset.Nodup.pairwise (fun p₁ hp₁ p₂ hp₂ hp_ne ↦ Multiset.disjoint_left.mpr fun ht₁
      ht₂ ↦ hp_ne ?_) (dyadicPrimes P).nodup; rcases Multiset.mem_map.mp ht₁ with ⟨s₁, hs₁, rfl⟩;
      rcases Multiset.mem_map.mp ht₂ with ⟨s₂, hs₂, heq⟩; exact (iter_tuple_inj hP hR hq hq_ge hS hr
      hr hp₁ hp₂ hs₁ hs₂ heq.symm).2.1
  · refine Multiset.Nodup.pairwise (fun r₁ hr₁ r₂ hr₂ hr_ne ↦ Multiset.disjoint_left.mpr fun ht₁ ht₂
      ↦ hr_ne ?_) (Icc 1 R).nodup
    rcases Multiset.mem_bind.mp ht₁ with ⟨p₁, hp₁, ht₁'⟩; rcases Multiset.mem_map.mp ht₁' with ⟨s₁,
      hs₁, rfl⟩; rcases Multiset.mem_bind.mp ht₂ with ⟨p₂, hp₂, ht₂'⟩; rcases Multiset.mem_map.mp
      ht₂' with ⟨s₂, hs₂, heq⟩; exact (iter_tuple_inj hP hR hq hq_ge hS hr₁ hr₂ hp₁ hp₂ hs₁ hs₂
      heq.symm).1

/-- When `iteratedResidueMultiset` has no duplicates, the underlying multiset of
`iteratedResidueFinset` equals `iteratedResidueMultiset` without multiplicity loss. -/
theorem iteratedResidueFinset_val_of_nodup {q R : ℕ} {P : ℝ} {S : ℕ → Finset ℤ} (hP : 4 ≤ P) (hR : 1
    ≤ R) (hq : q.Prime) (hq_ge : (R : ℝ) * P ^ 2 ≤ (q : ℝ)) (hS : ∀ p ∈ dyadicPrimes P, ∀ s ∈ S p, s
    ≠ 0 ∧ |(s : ℝ)| < (p : ℝ) / 2) : (iteratedResidueFinset q R P S).val = iteratedResidueMultiset q
    R P fun p ↦ (S p).val := by
  rw [iteratedResidueFinset_def, Multiset.toFinset_val]; exact Multiset.dedup_eq_self.mpr
    (iteratedResidue_nodup hP hR hq hq_ge hS)

/-- Under the distinctness hypotheses, the cardinality of `iteratedResidueFinset q R P S` equals $R
\sum_{p \in \mathrm{dyadicPrimes}(P)} |S(p)|$. -/
theorem card_iteratedResidueFinset {q R : ℕ} {P : ℝ} {S : ℕ → Finset ℤ} (hP : 4 ≤ P) (hR : 1 ≤ R)
    (hq : q.Prime) (hq_ge : (R : ℝ) * P ^ 2 ≤ (q : ℝ)) (hS : ∀ p ∈ dyadicPrimes P, ∀ s ∈ S p, s ≠ 0
    ∧ |(s : ℝ)| < (p : ℝ) / 2) : (iteratedResidueFinset q R P S).card = R * ∑ p ∈ dyadicPrimes P, (S
    p).card := by
  rw [Finset.card_def, iteratedResidueFinset_val_of_nodup hP hR hq hq_ge hS,
    card_iteratedResidueMultiset]; rfl

/-- Under the distinctness hypotheses, `finsetFourierBias` on `iteratedResidueFinset` coincides with
`multisetFourierBias` on `iteratedResidueMultiset`. -/
theorem finsetFourierBias_iteratedResidueFinset_eq {q R : ℕ} {P : ℝ} {S : ℕ → Finset ℤ} (hP : 4 ≤ P)
    (hR : 1 ≤ R) (hq : q.Prime) (hq_ge : (R : ℝ) * P ^ 2 ≤ (q : ℝ)) (hS : ∀ p ∈ dyadicPrimes P, ∀ s
    ∈ S p, s ≠ 0 ∧ |(s : ℝ)| < (p : ℝ) / 2) : finsetFourierBias q (iteratedResidueFinset q R P S) =
    multisetFourierBias q (iteratedResidueMultiset q R P fun p ↦ (S p).val) :=
    by rw [finsetFourierBias_def, iteratedResidueFinset_val_of_nodup hP hR hq hq_ge hS]

/-- Under $4 \le P$, $1 \le R$, prime $q \ge R P^2$, and $|s| < p / 2$ for $s \in S(p)$, every
residue in `iteratedResidueFinset q R P S` is nonzero in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem ne_zero_of_mem_iteratedResidueFinset {q R : ℕ} {P : ℝ} {S : ℕ → Finset ℤ} (hP : 4 ≤ P) (hR :
    1 ≤ R) (hq : q.Prime) (hq_ge : (R : ℝ) * P ^ 2 ≤ (q : ℝ)) (hS : ∀ p ∈ dyadicPrimes P, ∀ s ∈ S p,
    |(s : ℝ)| < (p : ℝ) / 2) {t : ZMod q} (ht : t ∈ iteratedResidueFinset q R P S) : t ≠ 0 := by
  rw [iteratedResidueFinset_def, Multiset.mem_toFinset, iteratedResidueMultiset_def,
    Multiset.mem_bind] at ht; rcases ht with ⟨r, hr, ht'⟩; rcases Multiset.mem_bind.mp ht' with ⟨p,
    hp, ht''⟩; rcases Multiset.mem_map.mp ht'' with ⟨s, hs, rfl⟩; rcases Finset.mem_Icc.mp
    (Finset.mem_val.mp hr) with ⟨hr_lo, hr_hi⟩; rcases mem_dyadicPrimes_iff.mp (Finset.mem_val.mp
    hp) with ⟨hp_pr, _, hp_hi⟩; intro h0; have hR1 : (1 : ℝ) ≤ (R : ℝ) := (by exact_mod_cast hR);
    have hPq : P < (q : ℝ) := (by nlinarith); have hinv := (prime_cop_inv hp_pr hq
    (by exact_mod_cast hp_hi.trans_lt hPq)).2; have hmul : (((r : ℤ) * (p : ℤ) + s : ℤ) : ZMod q) =
    0 := by
    have hm := congr_arg (fun z : ZMod q ↦ z * (p : ZMod q)) h0; simp only [zero_mul] at hm;
      push_cast; linear_combination hm - (s : ZMod q) * hinv
  have hdvd : q ∣ ((r : ℤ) * (p : ℤ) + s).natAbs := Int.natCast_dvd.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmul); have hslt := abs_lt.mp (hS p
    (Finset.mem_val.mp hp) s (Finset.mem_val.mp hs)); have hrR_lo : (1 : ℝ) ≤ r :=
    (by exact_mod_cast hr_lo); have hrR_hi : (r : ℝ) ≤ R := (by exact_mod_cast hr_hi); have hp_pos :
    (0 : ℝ) < p := (by exact_mod_cast hp_pr.pos); have hposR : (0 : ℝ) < (r : ℝ) * p + s :=
    (by nlinarith); have hrp : (r : ℝ) * p ≤ (R : ℝ) * P := mul_le_mul hrR_hi hp_hi hp_pos.le
    (by positivity); have hRP4 : (R : ℝ) * P * 4 ≤ (R : ℝ) * P ^ 2 := (mul_le_mul_of_nonneg_left hP
    (by positivity)).trans_eq (by ring); have hP_le_RP : P ≤ (R : ℝ) * P :=
    (by simpa using mul_le_mul_of_nonneg_right hR1 (by positivity : 0 ≤ P)); have hltR : (r : ℝ) * p
    + s < q := (by linarith [hslt.2]); have hposZ : (0 : ℤ) < (r : ℤ) * p + s :=
    (by exact_mod_cast (show (0 : ℝ) < (((r : ℤ) * p + s : ℤ) : ℝ) by push_cast; exact hposR)); have
    hltZ : ((r : ℤ) * p + s).natAbs < q := by
    have h1 : ((((r : ℤ) * p + s).natAbs : ℕ) : ℝ) < q :=
      (by rw [cast_natAbs]; push_cast; rw [abs_of_pos hposR]; exact hltR); exact_mod_cast h1
  have hge := Nat.le_of_dvd (Int.natAbs_pos.mpr hposZ.ne') hdvd; omega

/-- Counterexample when zero shifts are allowed: at $P = 14$, $R = 1$, $q = 197$, if $0 \in S(11)$
and $0 \in S(13)$, then $1 \in \mathbb{Z}/197\mathbb{Z}$ appears from both $p = 11$ and $p = 13$, so
`iteratedResidueMultiset` is not `Nodup`. -/
theorem iteratedResidue_not_nodup_of_zero_mem {S : ℕ → Finset ℤ} (h11 : (0 : ℤ) ∈ S 11) (h13 : (0 :
    ℤ) ∈ S 13) : ¬ (iteratedResidueMultiset 197 1 14 fun p ↦ (S p).val).Nodup := by
  intro hnodup; have hle1 := (Multiset.nodup_iff_count_le_one.mp hnodup) (1 : ZMod 197); rw
    [iteratedResidueMultiset_def, Multiset.count_bind, show Icc 1 1 = {1} by decide] at hle1; simp
    only [Finset.singleton_val, Multiset.map_singleton, Multiset.sum_singleton, Multiset.count_bind]
    at hle1; set f197 : ℕ → ℤ → ZMod 197 := fun p s ↦ ((1 : ℕ) : ZMod 197) + (s : ZMod 197) * ((p :
    ZMod 197)⁻¹); change (∑ p ∈ dyadicPrimes 14, Multiset.count (1 : ZMod 197) ((S p).val.map (f197
    p))) ≤ 1 at hle1
  have hsub : ({11, 13} : Finset ℕ) ⊆ dyadicPrimes 14 := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact mem_dyadicPrimes_iff.mpr ⟨by decide, by norm_num, by norm_num⟩
    · rw [Finset.mem_singleton.mp hp']; exact mem_dyadicPrimes_iff.mpr
        ⟨by decide, by norm_num, by norm_num⟩
  have hge := Finset.sum_le_sum_of_subset hsub (f := fun p ↦ Multiset.count (1 : ZMod 197) ((S
    p).val.map (f197 p))); rw [Finset.sum_pair (by decide)] at hge; have hc11 : 1 ≤ Multiset.count
    (1 : ZMod 197) ((S 11).val.map (f197 11)) := Multiset.count_pos.mpr (Multiset.mem_map.mpr
    ⟨0, h11, by simp [f197]⟩); have hc13 : 1 ≤ Multiset.count (1 : ZMod 197) ((S 13).val.map (f197
    13)) := Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨0, h13, by simp [f197]⟩); omega

private noncomputable def pSum (q p k : ℕ) (Sp : Multiset ℤ) : ℂ := (Sp.map fun (s : ℤ) ↦ addExp ((k
    : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ))).sum

private lemma card_pdiv_le {P : ℝ} (hP : 2 < P) {N : ℕ} (hN : 1 ≤ N) {D : Finset ℕ} (hD : ∀ p ∈ D,
    p.Prime ∧ P / 2 < (p : ℝ) ∧ p ∣ N) : (D.card : ℝ) ≤ log N / log (P / 2) := by
  have hP2_pos : 0 < P / 2 := (by linarith); have hboth : (∏ p ∈ D, p) ∣ N ∧ (P / 2) ^ D.card ≤ ((∏
    p ∈ D, p : ℕ) : ℝ) := by
    revert hD
    induction D using Finset.cons_induction with
    | empty => intro _; exact ⟨one_dvd N, by simp⟩
    | cons p s hps ih =>
      intro hd; rw [Finset.prod_cons, Finset.card_cons, pow_succ', Nat.cast_mul]; have hp := hd p
        (Finset.mem_cons_self p s); have hih := ih fun r hr ↦ hd r (Finset.mem_cons_of_mem hr); have
        hcop : Nat.Coprime p (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes
        hp.1 (hd r (Finset.mem_cons_of_mem hr)).1).mpr fun hpr ↦ hps (hpr ▸ hr); exact
        ⟨hcop.mul_dvd_of_dvd_of_dvd hp.2.2 hih.1, mul_le_mul hp.2.1.le hih.2 (pow_nonneg hP2_pos.le
        _) (by positivity)⟩
  have hpow_le : (P / 2) ^ D.card ≤ (N : ℝ) := hboth.2.trans
    (by exact_mod_cast Nat.le_of_dvd hN hboth.1); rw [le_div_iff₀ (Real.log_pos (by linarith)), ←
    Real.log_pow]; exact Real.log_le_log (pow_pos hP2_pos _) hpow_le

private noncomputable def geomSum (R k q : ℕ) : ℂ := ∑ r ∈ Icc 1 R, addExp ((k : ℝ) * (r : ℝ) / (q :
    ℝ))

private lemma iterSum_factor {q R : ℕ} [NeZero q] (P : ℝ) (S : ℕ → Multiset ℤ) (k : ℕ) : fSum q k
    (iterM q R P S) = geomSum R k q * ∑ p ∈ dyadicPrimes P, pSum q p k (S p) := by
  have hterm : ∀ (r p : ℕ) (s : ℤ),
      addExp ((k : ℝ) * (((r : ZMod q) + (s : ZMod q) * ((p : ZMod q)⁻¹)).val : ℝ) / (q : ℝ)) =
        addExp ((k : ℝ) * (r : ℝ) / (q : ℝ)) *
          addExp ((k : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ)) := fun r p s ↦ by
    rw [addExp_mul_val_div, show ((p : ZMod q)⁻¹) = ((mInv p q : ℕ) : ZMod q) by
      rw [modInvNat_def, ZMod.natCast_zmod_val], mul_add, AddChar.map_add_eq_mul]; congr 1
    · rw [← Nat.cast_mul, GaussSum.stdAddChar_natCast_eq_stdExp, ← addExp_eq_stdExp]; push_cast;
        ring
    · rw [show (k : ZMod q) * ((s : ZMod q) * ((mInv p q : ℕ) : ZMod q)) =
        (((k : ℤ) * s * (mInv p q : ℤ) : ℤ) : ZMod q) by push_cast; ring,
        GaussSum.stdAddChar_intCast_eq_stdExp, ← addExp_eq_stdExp]; push_cast; ring
  dsimp [fSum, pSum, geomSum]; rw [iteratedResidueMultiset_def, Multiset.map_bind,
    Multiset.sum_bind]
  have hinner : ∀ r : ℕ, (((dyadicPrimes P).val.bind fun p ↦ (S p).map fun s : ℤ ↦ (r : ZMod q) + (s
    : ZMod q) * ((p : ZMod q)⁻¹)).map fun t : ZMod q ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum
    = addExp ((k : ℝ) * (r : ℝ) / (q : ℝ)) * ∑ p ∈ dyadicPrimes P, pSum q p k (S p) := fun r ↦ by
      rw [Multiset.map_bind, Multiset.sum_bind]
      have hmap : ∀ p : ℕ, (((S p).map fun s : ℤ ↦ (r : ZMod q) + (s : ZMod q) *
          ((p : ZMod q)⁻¹)).map fun t : ZMod q ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum =
          addExp ((k : ℝ) * (r : ℝ) / (q : ℝ)) * pSum q p k (S p) := fun p ↦ by
        dsimp [pSum]; rw [Multiset.map_map, show (fun t : ZMod q ↦ addExp ((k : ℝ) * (t.val : ℝ) /
          (q : ℝ))) ∘ (fun s : ℤ ↦ (r : ZMod q) + (s : ZMod q) * ((p : ZMod q)⁻¹)) = _ from funext
          (hterm r p), Multiset.sum_map_mul_left]
      simp_rw [hmap]; change (∑ p ∈ dyadicPrimes P, addExp ((k : ℝ) * (r : ℝ) / (q : ℝ)) * _) = _;
        rw [← Finset.mul_sum]
  simp_rw [hinner]; change (∑ r ∈ Icc 1 R, addExp ((k : ℝ) * (r : ℝ) / (q : ℝ)) * _) = _; rw [←
    Finset.sum_mul]; rfl

private lemma norm_geomSum_le (R k q : ℕ) (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k < q) : ‖geomSum R k q‖
    ≤ min (R : ℝ) (1 / |sin (pi * (k / q : ℝ))|) := by
  dsimp [geomSum]; refine le_min ((norm_sum_le _ _).trans_eq (by simp [norm_addExp])) ?_; set z : ℂ
    := addExp (k / q : ℝ); have hz_sum : (∑ r ∈ Icc 1 R, addExp ((k : ℝ) * (r : ℝ) / (q : ℝ))) = z *
    ∑ j ∈ Finset.range R, z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
      (fun j hj ↦
        ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        fun r hr ↦ ?_
    rw [← pow_succ', show r - 1 + 1 = r by have := (Finset.mem_Icc.mp hr).1; omega,
      ← addExp_nat_mul]; congr 1; ring
  have hdiv : (k : ℝ) / (q : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hkq);
    have hsin_pos : 0 < |sin (pi * (k / q : ℝ))| := abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (by positivity)) (by nlinarith [Real.pi_pos])).ne'; have hprod_le : ‖z - 1‖
    * ‖∑ r ∈ Icc 1 R, addExp ((k : ℝ) * (r : ℝ) / (q : ℝ))‖ ≤ 2 := by
    rw [hz_sum, norm_mul, show ‖z‖ = 1 from norm_addExp _, one_mul, ← norm_mul, mul_geom_sum]; exact
      (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_addExp, one_pow, norm_one]; norm_num)
  rw [norm_addExp_sub_one] at hprod_le; rw [le_div_iff₀ hsin_pos]; linarith

private lemma norm_pSum_triv (q p k : ℕ) (Sp : Multiset ℤ) : ‖pSum q p k Sp‖ ≤ (Sp.card : ℝ) := by
  dsimp [pSum]; exact (norm_multiset_sum_le _).trans_eq
    (by rw [Multiset.map_map]; simp [norm_addExp])

private lemma norm_pSum_le {q p S_card k : ℕ} {ε : ℝ} {Sp : Multiset ℤ} (hp : p.Prime) (hq :
    q.Prime) (hpq : p < q) (hndvd : ¬ (p ∣ k)) (hcard : Sp.card = S_card) (habs : ∀ s ∈ Sp, |(s :
    ℝ)| < (p : ℝ) / 2) (hbias : mBias p (Sp.map Int.cast) ≤ ε) (h2k : 2 * k < q) : ‖pSum q p k Sp‖ ≤
    (ε + 2 * sin (pi * ((k : ℝ) / (2 * (q : ℝ))))) * (S_card : ℝ) := by
  have hcop := (prime_cop_inv hp hq hpq).1; obtain ⟨m_rec, hm_rec⟩ := modInv_reciprocity hp.pos
    hq.pos hcop
  have hterm : ∀ s : ℤ, addExp ((k : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ)) =
      addExp (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ) / (p : ℝ))) +
        addExp (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ) / (p : ℝ))) *
          (addExp ((k : ℝ) * (s : ℝ) / ((p : ℝ) * (q : ℝ))) - 1) := fun s ↦ by
    have hdiv : (mInv p q : ℝ) / (q : ℝ) =
        -((mInv q p : ℝ) / (p : ℝ)) + 1 / ((p : ℝ) * (q : ℝ)) + (m_rec : ℝ) := by linarith
    have harg : (k : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ) = (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ)
      / (p : ℝ)) + (k : ℝ) * (s : ℝ) / ((p : ℝ) * (q : ℝ))) + (((k : ℤ) * s * m_rec : ℤ) : ℝ) := by
      rw [show (k : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ) =
        (k : ℝ) * (s : ℝ) * ((mInv p q : ℝ) / (q : ℝ)) by ring, hdiv]; push_cast; ring
    rw [harg, addExp_add_intCast, addExp_add]; ring
  dsimp [pSum]; simp_rw [hterm]; rw [Multiset.sum_map_add]; have hfirst : ‖(Sp.map fun (s : ℤ) ↦
    addExp (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ) / (p : ℝ)))).sum‖ ≤ ε * (S_card : ℝ) := by
    refine (fun (inst : NeZero p) ↦ ?_) ⟨hp.ne_zero⟩
    set c : ZMod p := -((k : ZMod p) * ((mInv q p : ℕ) : ZMod p))
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hmul0 : (k : ZMod p) * ((mInv q p : ℕ) : ZMod p) = 0 := neg_eq_zero.mp hc0; have hk_ne :
        (k : ZMod p) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff k p).mp h0); exact hk_ne
        (by linear_combination (q : ZMod p) * hmul0 - (k : ZMod p) * modInv_mul hp.pos hcop.symm)
    have hmap_eq : (Sp.map fun (s : ℤ) ↦ addExp (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ) / (p : ℝ)))) =
      ((Sp.map (Int.cast : ℤ → ZMod p)).map fun (x : ZMod p) ↦ ZMod.stdAddChar (c * x)) := by
      rw [Multiset.map_map]; refine Multiset.map_congr rfl fun s _ ↦ ?_; simp only
        [Function.comp_def]
      rw [show c * (s : ZMod p) = ((-((k : ℤ) * s * (mInv q p : ℤ)) : ℤ) : ZMod p) by
        dsimp [c]; push_cast; ring, GaussSum.stdAddChar_intCast_eq_stdExp, ← addExp_eq_stdExp]
      congr 1; push_cast; ring
    rw [hmap_eq]; exact (norm_charSum_le _ hc_ne).trans
      (by rw [Multiset.card_map, hcard]; exact mul_le_mul_of_nonneg_right hbias (by positivity))
  have hsecond : ‖(Sp.map fun (s : ℤ) ↦ addExp (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ) / (p : ℝ))) *
    (addExp ((k : ℝ) * (s : ℝ) / ((p : ℝ) * (q : ℝ))) - 1)).sum‖ ≤ 2 * sin (pi * ((k : ℝ) / (2 * (q
    : ℝ)))) * (S_card : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := (by exact_mod_cast hp.pos); have hq_pos : (0 : ℝ) < (q : ℝ)
      := (by exact_mod_cast hq.pos); have hk2q_le : (k : ℝ) / (2 * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; have h2kR : 2 * (k : ℝ) < (q : ℝ) :=
        (by exact_mod_cast h2k); linarith
    have hpw : ∀ s ∈ Sp, ‖addExp (-((k : ℝ) * (s : ℝ) * (mInv q p : ℝ) / (p : ℝ))) *
        (addExp ((k : ℝ) * (s : ℝ) / ((p : ℝ) * (q : ℝ))) - 1)‖ ≤
        2 * sin (pi * ((k : ℝ) / (2 * (q : ℝ)))) := fun s hs ↦ by
      rw [norm_mul, norm_addExp, one_mul, norm_addExp_sub_one]; set v : ℝ := (k : ℝ) * (s : ℝ) / ((p
        : ℝ) * (q : ℝ)); have habs_v : |v| ≤ (k : ℝ) / (2 * (q : ℝ)) := by
        dsimp [v]; rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k), abs_of_pos
          (mul_pos hp_pos hq_pos)]; exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (habs s hs).le (by positivity)) (by positivity)).trans_eq
          (by field_simp [hp_pos.ne', hq_pos.ne'])
      rw [abs_sin_half (habs_v.trans hk2q_le)]; linarith [Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos, abs_nonneg v]) (by nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left habs_v Real.pi_pos.le)]
    calc _ ≤ (Sp.map fun _ ↦ 2 * sin (pi * ((k : ℝ) / (2 * (q : ℝ))))).sum :=
          (norm_multiset_sum_le _).trans
            (by rw [Multiset.map_map]; exact Multiset.sum_map_le_sum_map _ _ hpw)
      _ = 2 * sin (pi * ((k : ℝ) / (2 * (q : ℝ)))) * (S_card : ℝ) := by simp [hcard, mul_comm]
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

/-- Iterative Fourier bias bound over dyadic primes in $(P / 2, P]$: if $4 \le P$, $2 \le
S_{\mathrm{card}}$, $1 \le R$, $q > P$ is prime, and for each prime $p \in (P / 2, P]$, $S(p)$ is a
multiset of $S_{\mathrm{card}}$ integers in $(-p / 2, p / 2)$ with $|f_{S(p)}| \le \varepsilon$,
then $T = \mathrm{iteratedResidueMultiset}\ q\ R\ P\ S$ satisfies $|f_T| \le \varepsilon + \frac{2 /
\sqrt{3}}{R} + \frac{\log(q / 3)}{V \log(P / 2)}$, where $V = |\mathrm{dyadicPrimes}(P)|$. -/
theorem multisetFourierBias_iterated_le {q R S_card : ℕ} {P ε : ℝ} {S : ℕ → Multiset ℤ} (hP : 4 ≤ P)
    (hScard : 2 ≤ S_card) (hR : 1 ≤ R) (hq : q.Prime) (hqP : P < (q : ℝ)) (hcard : ∀ p ∈
    dyadicPrimes P, (S p).card = S_card) (habs : ∀ p ∈ dyadicPrimes P, ∀ s ∈ S p, |(s : ℝ)| < (p :
    ℝ) / 2) (hbias : ∀ p ∈ dyadicPrimes P, multisetFourierBias p ((S p).map Int.cast) ≤ ε) :
    multisetFourierBias q (iteratedResidueMultiset q R P S) ≤ ε + (2 / sqrt 3) / (R : ℝ) + log (q /
    3 : ℝ) / (((dyadicPrimes P).card : ℝ) * log (P / 2)) := by
  obtain ⟨p₀, hp₀⟩ := dyadicPrimes_nonempty hP; have hε_nonneg : 0 ≤ ε :=
    (multisetFourierBias_nonneg p₀ _).trans (hbias p₀ hp₀); have h4q : 4 < q :=
    (by exact_mod_cast hP.trans_lt hqP); have hq5 : 5 ≤ q := (by omega); have hV_pos_nat : 0 <
    (dyadicPrimes P).card := Finset.card_pos.mpr ⟨p₀, hp₀⟩; set V : ℝ := ((dyadicPrimes P).card :
    ℝ); have hV_pos : 0 < V := Nat.cast_pos.mpr hV_pos_nat; have hlP2_pos : 0 < log (P / 2) :=
    Real.log_pos (by linarith); have hlq3_nonneg : 0 ≤ log (q / 3 : ℝ) := Real.log_nonneg
    (by linarith [show (5 : ℝ) ≤ q by exact_mod_cast hq5]); have hTcard : (iterM q R P S).card = R *
    (dyadicPrimes P).card * S_card := by
    rw [card_iteratedResidueMultiset, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_assoc]
  have hT_pos : 0 < (iterM q R P S).card :=
    (by rw [hTcard]; exact Nat.mul_pos (Nat.mul_pos hR hV_pos_nat) (by omega)); refine bias_le_half
    hq hq5 hT_pos (by positivity) fun k hk1 h2k ↦ ?_; refine (fun (inst : NeZero q) ↦ ?_)
    ⟨hq.ne_zero⟩; rw [iterSum_factor, norm_mul, hTcard]; push_cast; have hA := norm_geomSum_le R k q
    hq.pos hk1 (by omega); have hB_triv : ∀ p ∈ dyadicPrimes P, ‖pSum q p k (S p)‖ ≤ (S_card : ℝ) :=
    fun p hp ↦ (norm_pSum_triv q p k (S p)).trans_eq (by rw [hcard p hp]); have hR_pos : (0 : ℝ) <
    (R : ℝ) := (by positivity)
  by_cases hkq3 : (q : ℝ) / 3 ≤ (k : ℝ)
  · have hk_div_ge : 1 / 3 ≤ (k : ℝ) / (q : ℝ) :=
      (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith); have hk_div_lt : (k : ℝ) /
      (q : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; have h2kR : 2 * (k : ℝ) < (q : ℝ) :=
        (by exact_mod_cast h2k); linarith
    have hsin_ge : sqrt 3 / 2 ≤ |sin (pi * (k / q : ℝ))| := by
      rw [← Real.sin_pi_div_three]; exact (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])).trans (le_abs_self _)
    have hA_le : ‖geomSum R k q‖ ≤ 2 / sqrt 3 := (hA.trans (min_le_right _ _)).trans
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) hsin_ge).trans_eq (by ring)); have
      hsum_triv : ‖∑ p ∈ dyadicPrimes P, pSum q p k (S p)‖ ≤ V * (S_card : ℝ) := (norm_sum_le _
      _).trans ((Finset.sum_le_sum hB_triv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    calc _ ≤ (2 / sqrt 3) * (V * (S_card : ℝ)) :=
          mul_le_mul hA_le hsum_triv (norm_nonneg _) (by positivity)
      _ = ((2 / sqrt 3) / (R : ℝ)) * ((R : ℝ) * V * (S_card : ℝ)) := by field_simp [hR_pos.ne']
      _ ≤ (ε + (2 / sqrt 3) / (R : ℝ) + log (q / 3 : ℝ) / (V * log (P / 2))) * ((R : ℝ) * V *
          (S_card : ℝ)) := mul_le_mul_of_nonneg_right
          (by linarith [show 0 ≤ log (q / 3 : ℝ) / (V * log (P / 2)) by positivity]) (by positivity)
  · have hkq3' : (k : ℝ) < (q : ℝ) / 3 := lt_of_not_ge hkq3; set D_dvd := (dyadicPrimes P).filter
      fun p ↦ p ∣ k; set D_ndvd := (dyadicPrimes P).filter fun p ↦ ¬ (p ∣ k)
    have hdvd_card : (D_dvd.card : ℝ) ≤ log (q / 3 : ℝ) / log (P / 2) :=
      (card_pdiv_le (P := P) (by linarith) hk1 fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_dv⟩; rcases mem_dyadicPrimes_iff.mp hp_dy
          with ⟨hp_pr, hp_lo, _⟩
        exact ⟨hp_pr, hp_lo, hp_dv⟩).trans
        (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hkq3'.le) hlP2_pos.le)
    set θ : ℝ := pi * ((k : ℝ) / (2 * (q : ℝ))); have hθ_pos : 0 < θ := (by dsimp [θ]; positivity);
      have hθ_le : θ ≤ pi / 6 := by
      dsimp [θ]; have hdiv : (k : ℝ) / (2 * (q : ℝ)) ≤ 1 / 6 :=
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith); nlinarith [Real.pi_pos]
    have hsin_pos : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos]);
      have hsum_B : ‖∑ p ∈ dyadicPrimes P, pSum q p k (S p)‖ ≤ ((ε + 2 * sin θ) * V + log (q / 3 :
      ℝ) / log (P / 2)) * (S_card : ℝ) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (dyadicPrimes P) (fun p ↦ p ∣ k) fun p ↦
        ‖pSum q p k (S p)‖).symm; have h1 : (∑ p ∈ D_dvd, ‖pSum q p k (S p)‖) ≤ (D_dvd.card : ℝ) *
        (S_card : ℝ) := (Finset.sum_le_sum fun p hp ↦ hB_triv p (Finset.mem_filter.mp
        hp).1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have h2 : (∑ p ∈ D_ndvd, ‖pSum q p k (S p)‖) ≤
          (D_ndvd.card : ℝ) * ((ε + 2 * sin θ) * (S_card : ℝ)) :=
        (Finset.sum_le_sum fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_ndv⟩; rcases mem_dyadicPrimes_iff.mp hp_dy
            with ⟨hp_pr, _, hp_hi⟩
          exact norm_pSum_le hp_pr hq (by exact_mod_cast hp_hi.trans_lt hqP)
            hp_ndv (hcard p hp_dy) (habs p hp_dy) (hbias p hp_dy) h2k).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hnd_le : (D_ndvd.card : ℝ) ≤ V := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      calc ‖∑ p ∈ dyadicPrimes P, pSum q p k (S p)‖
          ≤ (∑ p ∈ D_dvd, ‖pSum q p k (S p)‖) + ∑ p ∈ D_ndvd, ‖pSum q p k (S p)‖ := (norm_sum_le _
              _).trans_eq hsplit
        _ ≤ (log (q / 3 : ℝ) / log (P / 2)) * (S_card : ℝ) + V * ((ε + 2 * sin θ) * (S_card : ℝ)) :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_right hdvd_card (by positivity))) (h2.trans
            (mul_le_mul_of_nonneg_right hnd_le (by positivity)))
        _ = _ := by ring
    have hcos_ge : sqrt 3 / 2 ≤ cos θ := by
      rw [← Real.cos_pi_div_six]; exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le
        (by linarith [Real.pi_pos]) hθ_le
    have hsin2_pos : 0 < sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_pos]); have hA_sin : ‖geomSum R k q‖ ≤ 1 / sin (2 * θ) := (hA.trans
      (min_le_right _ _)).trans_eq
      (by rw [show pi * (k / q : ℝ) = 2 * θ by dsimp [θ]; ring, abs_of_pos hsin2_pos]); have htrig :
      ‖geomSum R k q‖ * (2 * sin θ) ≤ 2 / sqrt 3 := by
      have hcos_pos : 0 < cos θ := lt_of_lt_of_le (by positivity) hcos_ge
      calc _ ≤ (1 / sin (2 * θ)) * (2 * sin θ) :=
            mul_le_mul_of_nonneg_right hA_sin (by positivity)
        _ = 1 / cos θ := by rw [Real.sin_two_mul]; field_simp [hsin_pos.ne', hcos_pos.ne']
        _ ≤ 2 / sqrt 3 := (div_le_div_of_nonneg_left zero_le_one (by positivity) hcos_ge).trans_eq
            (by ring)
    calc _ ≤ ‖geomSum R k q‖ *
            ((ε * V + log (q / 3 : ℝ) / log (P / 2)) * (S_card : ℝ)) +
          (‖geomSum R k q‖ * (2 * sin θ)) * (V * (S_card : ℝ)) :=
          (mul_le_mul_of_nonneg_left hsum_B (norm_nonneg _)).trans_eq (by ring)
      _ ≤ (R : ℝ) * ((ε * V + log (q / 3 : ℝ) / log (P / 2)) * (S_card : ℝ)) + (2 / sqrt 3) * (V *
          (S_card : ℝ)) := add_le_add (mul_le_mul_of_nonneg_right (hA.trans (min_le_left _ _))
          (by positivity)) (mul_le_mul_of_nonneg_right htrig (by positivity))
      _ = _ := by field_simp [hR_pos.ne', hV_pos.ne', hlP2_pos.ne']; ring

/-- All integers in $(-p / 2, p / 2)$, realized as $\mathbb{Z} \cap [-\lfloor (p - 1)/2 \rfloor,
\lfloor (p - 1)/2 \rfloor]$. -/
def symmIntervalFull (p : ℕ) : Finset ℤ := Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)

/-- Definitional unfolding of `symmIntervalFull`. -/
theorem symmIntervalFull_def (p : ℕ) : symmIntervalFull p = Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1)
    / 2 : ℕ) : ℤ) := rfl
local notation "sFull" => symmIntervalFull
/-- Nonzero integers in $(-p / 2, p / 2)$, obtained by erasing $0$ from `symmIntervalFull p`. -/
def symmIntervalNonzero (p : ℕ) : Finset ℤ := (symmIntervalFull p).erase 0

/-- Definitional unfolding of `symmIntervalNonzero`. -/
theorem symmIntervalNonzero_def (p : ℕ) : symmIntervalNonzero p = (symmIntervalFull p).erase 0 :=
    rfl
local notation "sNz" => symmIntervalNonzero
/-- For odd $p$, `symmIntervalFull p` has cardinality $p$. -/
theorem card_symmIntervalFull_odd {p : ℕ} (hp : Odd p) : (symmIntervalFull p).card = p := by
  rcases hp with ⟨m, rfl⟩; rw
    [symmIntervalFull_def, show (2 * m + 1 - 1) / 2 = m by omega, Int.card_Icc]; omega

/-- For odd $p$, `symmIntervalNonzero p` has cardinality $p - 1$. -/
theorem card_symmIntervalNonzero_odd {p : ℕ} (hp : Odd p) : (symmIntervalNonzero p).card = p - 1 :=
    by
  have h0 : (0 : ℤ) ∈ sFull p := by
    rw [symmIntervalFull_def, Finset.mem_Icc]; exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _),
      Nat.cast_nonneg _⟩
  rw [symmIntervalNonzero_def, Finset.card_erase_of_mem h0, card_symmIntervalFull_odd hp]

/-- For odd $p$, every element $s \in \mathrm{symmIntervalFull}(p)$ satisfies $|s| < p / 2$. -/
theorem abs_lt_half_of_mem_symmIntervalFull {p : ℕ} (hp : Odd p) {s : ℤ} (hs : s ∈ symmIntervalFull
    p) : |(s : ℝ)| < (p : ℝ) / 2 := by
  rcases hp with ⟨m, rfl⟩; rw
    [symmIntervalFull_def, show (2 * m + 1 - 1) / 2 = m by omega, Finset.mem_Icc] at hs; have h1 :
    (-(m : ℤ) : ℝ) ≤ s := (by exact_mod_cast hs.1); have h2 : (s : ℝ) ≤ (m : ℤ) :=
    (by exact_mod_cast hs.2); push_cast at h1 h2 ⊢; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Every element of `symmIntervalNonzero p` is nonzero. -/
theorem ne_zero_of_mem_symmIntervalNonzero {p : ℕ} {s : ℤ} (hs : s ∈ symmIntervalNonzero p) : s ≠ 0
    := (Finset.mem_erase.mp hs).1

private lemma dyadic_ge3 {P : ℝ} (hP : 4 < P) {p : ℕ} (hp : p ∈ dyadicPrimes P) : 3 ≤ p := by
  have h2 : (2 : ℝ) < (p : ℝ) := (by linarith [(mem_dyadicPrimes_iff.mp hp).2.1]); have h2n : 2 < p
    := (by exact_mod_cast h2); omega

private lemma dyadic_P_ge_13 {P : ℝ} (hP0 : 0 ≤ P) (hcard : 3 ≤ (dyadicPrimes P).card) : 13 ≤ P :=
    by
  by_contra hlt
  have hn_lt : ⌊P⌋₊ < 13 := (Nat.floor_lt hP0).mpr (lt_of_not_ge hlt); have heq :=
    dyadicPrimes_eq_of_mem_Ico (Nat.floor_le hP0) (Nat.lt_floor_add_one P); have hlt3 : ∀ m < 13,
    ((Ioc (m / 2) m).filter Nat.Prime).card < 3 := (by decide); exact absurd (heq ▸ hcard)
    (not_le_of_gt (hlt3 ⌊P⌋₊ hn_lt))

private lemma dyadic_P_ge_31 {P : ℝ} (hP0 : 0 ≤ P) (hcard : 5 ≤ (dyadicPrimes P).card) : 31 ≤ P :=
    by
  by_contra hlt
  have hn_lt : ⌊P⌋₊ < 31 := (Nat.floor_lt hP0).mpr (lt_of_not_ge hlt); have heq :=
    dyadicPrimes_eq_of_mem_Ico (Nat.floor_le hP0) (Nat.lt_floor_add_one P); have hlt5 : ∀ m < 31,
    ((Ioc (m / 2) m).filter Nat.Prime).card < 5 := (by decide); exact absurd (heq ▸ hcard)
    (not_le_of_gt (hlt5 ⌊P⌋₊ hn_lt))

private lemma sin_ge_31_10 {u : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 12) : (31 / 10 : ℝ) * u ≤ sin (pi *
    u) := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp
  · have hx_pos : 0 < pi * u := mul_pos Real.pi_pos hupos; have hx_hi : pi * u ≤ 31416 / 120000 :=
      (by nlinarith [Real.pi_lt_d4]); nlinarith [Real.sin_gt_sub_cube hx_pos, Real.pi_gt_d4,
      pow_le_pow_left₀ hx_pos.le hx_hi 2]

private lemma inv_sin_le {u b : ℝ} (hb0 : 0 < b) (hb12 : b ≤ 1 / 12) (hu_lo : b ≤ u) (hu_hi : u < 1
    / 2) : 1 / sin (pi * u) ≤ (10 / 31 : ℝ) / b := by
  have hsin_ge : (31 / 10 : ℝ) * b ≤ sin (pi * u) := by
    by_cases hu12 : u ≤ 1 / 12
    · exact (mul_le_mul_of_nonneg_left hu_lo (by norm_num)).trans (sin_ge_31_10 (hb0.le.trans hu_lo)
        hu12)
    · have h12 := sin_ge_31_10 (by norm_num) (le_rfl : (1 / 12 : ℝ) ≤ 1 / 12); linarith
        [Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left (le_of_not_ge hu12) Real.pi_pos.le)]
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsin_ge) hb0]; nlinarith

private lemma log_lb {a b : ℕ} {x : ℝ} (hb : 1 ≤ b) (hx : 0 < x) (hpow : (68 / 25 : ℝ) ^ a ≤ x ^ b)
    : (a : ℝ) / (b : ℝ) ≤ log x := by
  have he_hi : exp 1 ≤ (68 / 25 : ℝ) := (by linarith [Real.exp_one_lt_d9]); rw
    [Real.le_log_iff_exp_le hx]; refine le_of_pow_le_pow_left₀ (by omega : b ≠ 0) hx.le ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity),
    show (a : ℝ) = (a : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_hi a).trans hpow

private lemma log_ub {a b : ℕ} {x : ℝ} (hb : 1 ≤ b) (hx : 0 < x) (hpow : x ^ b ≤ (679 / 250 : ℝ) ^
    a) : log x ≤ (a : ℝ) / (b : ℝ) := by
  have he_lo : (679 / 250 : ℝ) ≤ exp 1 := (by linarith [Real.exp_one_gt_d9]); rw
    [Real.log_le_iff_le_exp hx]; refine le_of_pow_le_pow_left₀ (by omega : b ≠ 0) (Real.exp_pos
    _).le ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity),
    show (a : ℝ) = (a : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
  exact hpow.trans (pow_le_pow_left₀ (by norm_num) he_lo a)

private def bVal (p u : ℕ) : ℤ := if u ≤ (p - 1) / 2 then (u : ℤ) else (u : ℤ) - (p : ℤ)

private def bLift (p k q : ℕ) : ℤ := bVal p ((k : ZMod p) * ((mInv q p : ℕ) : ZMod p)).val

private def balIdx (p k q : ℕ) : ℕ := if 0 < bLift p k q then 2 * (bLift p k q).natAbs - 1 else 2 *
    (bLift p k q).natAbs

private def bTgt (m k q : ℕ) : ℕ := if m % 2 = 1 then ((m + 1) / 2) * q - k else (m / 2) * q + k

private lemma bTgt_bounds {m k q : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (h2k : 2 * k < q) : 1 ≤ bTgt m k q
    ∧ (bTgt m k q : ℝ) ≤ (m + 1 : ℝ) * (q / 2 : ℝ) := by
  have h2kR : 2 * (k : ℝ) < (q : ℝ) := (by exact_mod_cast h2k); unfold bTgt; split_ifs with hodd
  · have ha1 : 1 ≤ (m + 1) / 2 := (by omega); have hq_le : q ≤ ((m + 1) / 2) * q :=
      Nat.le_mul_of_pos_left q ha1; have hk_le : k ≤ ((m + 1) / 2) * q := (by omega); refine
      ⟨by omega, ?_⟩; rw [Nat.cast_sub hk_le]; push_cast; have hm_eq : 2 * (((m + 1) / 2 : ℕ) : ℝ) =
      (m : ℝ) + 1 := (by exact_mod_cast (show 2 * ((m + 1) / 2) = m + 1 by omega)); nlinarith
      [(show (0 : ℝ) < k by positivity)]
  · refine ⟨by omega, ?_⟩
    push_cast; have hm_eq : 2 * ((m / 2 : ℕ) : ℝ) = (m : ℝ) :=
      (by exact_mod_cast (show 2 * (m / 2) = m by omega)); nlinarith

private lemma balIdx_props {p k q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p < q)
    (hk1 : 1 ≤ k) (h2k : 2 * k < q) (hndvd : ¬ (p ∣ k)) : 1 ≤ (bLift p k q).natAbs ∧ (bLift p k
    q).natAbs ≤ (p - 1) / 2 ∧ 1 ≤ balIdx p k q ∧ ((balIdx p k q : ℝ) / (2 * (p : ℝ)) ≤ |((k : ℝ) /
    (q : ℝ) - (bLift p k q : ℝ)) / (p : ℝ)|) ∧ p ∣ bTgt (balIdx p k q) k q := by
  refine (fun (inst : NeZero p) ↦ ?_) ⟨hp.ne_zero⟩
  have hcop := (prime_cop_inv hp hq hpq).1; set c : ZMod p := (k : ZMod p) * ((mInv q p : ℕ) : ZMod
    p); have hc_ne : c ≠ 0 := fun h0 ↦ (fun hk0 ↦ hndvd ((ZMod.natCast_eq_zero_iff k p).mp hk0))
    (by linear_combination (q : ZMod p) * h0 - (k : ZMod p) * modInv_mul hp.pos hcop.symm); have
    hu_pos : 1 ≤ c.val := Nat.pos_of_ne_zero fun hv ↦ hc_ne
    (by rw [← ZMod.natCast_zmod_val c, hv, Nat.cast_zero]); have hu_lt : c.val < p := ZMod.val_lt c;
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega); have hb_eq : bLift p k q =
    bVal p c.val := rfl; have hb_cast : ((bLift p k q : ℤ) : ZMod p) = c :=
    (by rw [hb_eq]; unfold bVal; split_ifs <;> simp)
  have hrange : 1 ≤ (bLift p k q).natAbs ∧ (bLift p k q).natAbs ≤ (p - 1) / 2 :=
    (by rw [hb_eq]; unfold bVal; split_ifs <;> omega)
  have hbq : ((bLift p k q : ZMod p) * (q : ZMod p)) = (k : ZMod p) :=
    (by rw [hb_cast]; dsimp [c]; linear_combination (k : ZMod p) * modInv_mul hp.pos hcop.symm);
    have hp_pos : (0 : ℝ) < (p : ℝ) := (by exact_mod_cast hp.pos); have hq_pos : (0 : ℝ) < (q : ℝ)
    := (by exact_mod_cast hq.pos); have h2kR : 2 * (k : ℝ) < (q : ℝ) := (by exact_mod_cast h2k);
    have hk_div_lt : (k : ℝ) / (q : ℝ) < 1 / 2 :=
    (by rw [div_lt_div_iff₀ hq_pos (by norm_num)]; linarith); have hk_div_pos : 0 < (k : ℝ) / (q :
    ℝ) := (by positivity); set b : ℤ := bLift p k q; set a : ℕ := b.natAbs; have ha1 : 1 ≤ a :=
    hrange.1; refine ⟨ha1, hrange.2, ?_, ?_, ?_⟩
  · unfold balIdx; split_ifs <;> omega
  · rw [abs_div, abs_of_pos hp_pos, div_le_div_iff₀ (by positivity) hp_pos]; unfold balIdx;
      split_ifs with hpos
    · have hb_a : (b : ℝ) = (a : ℝ) :=
        (by dsimp [a, b]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]); have hm_cast : ((2
        * a - 1 : ℕ) : ℝ) = 2 * (a : ℝ) - 1 := (by rw [Nat.cast_sub (by omega)]; push_cast; rfl);
        have hle := le_abs_self ((b : ℝ) - (k : ℝ) / (q : ℝ)); rw [abs_sub_comm] at hle; rw
        [hm_cast]; nlinarith
    · have hb_na : (b : ℝ) = -(a : ℝ) := by
        dsimp [a, b]; rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos),
          Int.cast_neg, neg_neg]
      have hle := le_abs_self ((k : ℝ) / (q : ℝ) - (b : ℝ)); push_cast; nlinarith
  · unfold balIdx bTgt; split_ifs with hpos hodd1 hodd2
    · have hq_le : q ≤ a * q := Nat.le_mul_of_pos_left q ha1; have hk_le : k ≤ a * q := (by omega);
        rw [show (2 * (bLift p k q).natAbs - 1 + 1) / 2 = a by dsimp [a, b]; omega]; have ha_eq :
        ((a : ℕ) : ℤ) = b := Int.natAbs_of_nonneg hpos.le; have hz : (((a * q - k : ℕ) : ℤ) : ZMod
        p) = 0 := (by rw [Nat.cast_sub hk_le, Nat.cast_mul, ha_eq]; push_cast; rw [hbq, sub_self]);
        exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
    · omega
    · omega
    · rw [show (2 * (bLift p k q).natAbs) / 2 = a by dsimp [a, b]; omega]; have ha_eq : ((a : ℕ) :
        ℤ) = -b := Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos); have hz : (((a * q + k : ℕ) : ℤ)
        : ZMod p) = 0 :=
        (by rw [Nat.cast_add, Nat.cast_mul, ha_eq]; push_cast; linear_combination -hbq); exact
        Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)

private lemma norm_pSum_full {p k q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hpq : p < q) (hk1 : 1 ≤ k) (h2k : 2 * k < q) (hndvd : ¬ (p ∣ k)) :
    let α : ℝ := ((k : ℝ) / (q : ℝ) - (bLift p k q : ℝ)) / (p : ℝ)
    |α| < 1 / 2 ∧ ‖pSum q p k (sFull p).val‖ ≤
      |sin (pi * (k / q : ℝ))| / sin (pi * |α|) := by
  refine (fun (inst : NeZero p) ↦ ?_) ⟨hp.ne_zero⟩
  intro α; have hbp := balIdx_props hp hp3 hq hpq hk1 h2k hndvd; have hp_pos : (0 : ℝ) < (p : ℝ) :=
    (by exact_mod_cast hp.pos); have hq_pos : (0 : ℝ) < (q : ℝ) := (by exact_mod_cast hq.pos); have
    hk_div_pos : 0 < (k : ℝ) / (q : ℝ) := (by positivity); have h2kR : 2 * (k : ℝ) < (q : ℝ) :=
    (by exact_mod_cast h2k); have hk_div_lt : (k : ℝ) / (q : ℝ) < 1 / 2 :=
    (by rw [div_lt_div_iff₀ hq_pos (by norm_num)]; linarith); set b : ℤ := bLift p k q; have hb_abs
    : |(b : ℝ)| = (b.natAbs : ℝ) := (cast_natAbs b).symm; have hp_odd_mod : p % 2 = 1 :=
    hp.eq_two_or_odd.resolve_left (by omega); have hm_le : (b.natAbs : ℝ) ≤ ((p : ℝ) - 1) / 2 := by
    have h1R : (b.natAbs : ℝ) ≤ (((p - 1) / 2 : ℕ) : ℝ) := (by exact_mod_cast hbp.2.1); have h2R : 2
      * (((p - 1) / 2 : ℕ) : ℝ) + 1 = (p : ℝ) :=
      (by exact_mod_cast (show 2 * ((p - 1) / 2) + 1 = p by omega)); linarith
  have hα_hi : |α| < 1 / 2 := by
    dsimp [α]; rw [abs_div, abs_of_pos hp_pos, div_lt_div_iff₀ hp_pos (by norm_num)]; have htri :=
      abs_sub (k / q : ℝ) (b : ℝ); rw [abs_of_pos hk_div_pos, hb_abs] at htri; linarith
  refine ⟨hα_hi, ?_⟩
  have hcop := (prime_cop_inv hp hq hpq).1; obtain ⟨m_rec, hm_rec⟩ := modInv_reciprocity hp.pos
    hq.pos hcop; have hb_mod : ((b : ℤ) : ZMod p) = (k : ZMod p) * ((mInv q p : ℕ) : ZMod p) :=
    (by dsimp [b]; unfold bLift bVal; split_ifs <;> simp)
  obtain ⟨n_mod, hn_mod⟩ : (p : ℤ) ∣ b - (k : ℤ) * (mInv q p : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; rw [hb_mod, sub_self]); have hterm : ∀
    s : ℤ, addExp ((k : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ)) = addExp ((s : ℝ) * α) := by
    intro s; have hmodR : (b : ℝ) - (k : ℝ) * (mInv q p : ℝ) = (p : ℝ) * (n_mod : ℝ) :=
      (by exact_mod_cast hn_mod); have harg : (k : ℝ) * (s : ℝ) * (mInv p q : ℝ) / (q : ℝ) = (s : ℝ)
      * α + ((s * ((k : ℤ) * m_rec + n_mod) : ℤ) : ℝ) := by
      dsimp [α]; push_cast; field_simp [hp_pos.ne', hq_pos.ne']; have hmR : (mInv p q : ℝ) * p +
        (mInv q p : ℝ) * q - 1 = m_rec * (p * q) := by
        have h1 := congr_arg (· * ((p : ℝ) * q)) hm_rec; field_simp [hp_pos.ne', hq_pos.ne'] at h1;
          linarith
      linear_combination (s : ℝ) * k * hmR + (s : ℝ) * q * hmodR
    rw [harg, addExp_add_intCast]
  set m_half : ℕ := (p - 1) / 2; have hp_eq : 2 * m_half + 1 = p := (by omega); have hsum_eq : pSum
    q p k (sFull p).val = addExp (-((m_half : ℝ) * α)) * ∑ j ∈ Finset.range p, addExp α ^ j := by
    dsimp [pSum]; simp_rw [hterm]; change (∑ s ∈ sFull p, addExp ((s : ℝ) * α)) = _; rw
      [symmIntervalFull_def, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ (s + (m_half : ℤ)).toNat)
      (fun s hs ↦ Finset.mem_range.mpr
        (by rcases Finset.mem_Icc.mp hs with ⟨_, _⟩; dsimp [m_half] at *; omega))
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        rcases Finset.mem_Icc.mp hs₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hs₂ with ⟨_, _⟩
        dsimp [m_half] at *; omega)
      (fun j hj ↦ ⟨(j : ℤ) - (m_half : ℤ), Finset.mem_Icc.mpr ⟨by dsimp [m_half] at *; omega,
        by have := Finset.mem_range.mp hj; dsimp [m_half] at *; omega⟩, by omega⟩)
      fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨hs1, _⟩; have hnatR : (((s + (m_half : ℤ)).toNat : ℕ) : ℝ) =
      (s : ℝ) + (m_half : ℝ) :=
      (by exact_mod_cast Int.toNat_of_nonneg (by dsimp [m_half] at *; omega)); rw [← addExp_nat_mul,
      hnatR, ← addExp_add]; congr 1; ring
  have hm1_pos : (0 : ℝ) < balIdx p k q := Nat.cast_pos.mpr hbp.2.2.1; have hα_pos : 0 < |α| :=
    lt_of_lt_of_le (div_pos hm1_pos (by positivity)) hbp.2.2.2.1; have hsinα_pos : 0 < sin (pi *
    |α|) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα_pos) (by nlinarith [Real.pi_pos]);
    have hmul : (addExp α - 1) * (∑ j ∈ Finset.range p, addExp α ^ j) = addExp (k / q : ℝ) - 1 := by
    rw [mul_geom_sum, ← addExp_nat_mul, show (p : ℝ) * α = (k : ℝ) / (q : ℝ) + ((-b : ℤ) : ℝ) by
      dsimp [α]; push_cast; field_simp [hp_pos.ne']; ring, addExp_add_intCast]
  have hnorm_eq : 2 * sin (pi * |α|) * ‖pSum q p k (sFull p).val‖ = 2 * |sin (pi * (k / q : ℝ))| :=
    by
    rw [hsum_eq, norm_mul, norm_addExp, one_mul, ← abs_sin_half hα_hi.le, ← norm_addExp_sub_one, ←
      norm_mul, hmul, norm_addExp_sub_one]
  rw [le_div_iff₀ hsinα_pos]; linarith

private lemma sum_tele_step (f g : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (hstep : ∀ m : ℕ, 1 ≤ m → f (m + 1) ≤
    g (m + 1) - g m) : (∑ a ∈ Icc 1 M, f a) ≤ f 1 + g M - g 1 := by
  induction M with
  | zero => omega
  | succ K ih =>
    rcases eq_or_lt_of_le hM with h1 | hgt
    · rw [show K = 0 by omega]; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]; linarith [ih (by omega), hstep K
        (by omega)]

private lemma inv_le_log_sub {m : ℕ} (hm : 1 ≤ m) : 1 / ((m + 1 : ℕ) : ℝ) ≤ log ((m + 1 : ℕ) : ℝ) -
    log m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) :=
    (by positivity); have hp := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos); rw
    [inv_div, Real.log_div hm1_pos.ne' hm_pos.ne'] at hp; have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) :
    ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := (by field_simp [hm1_pos.ne']; push_cast; ring); linarith

private noncomputable def quadU (u : ℝ) : ℝ := (70 / 100 : ℝ) + u ^ 2 / 2 + (76 / 100 : ℝ) * u

private lemma sum_telescopes {M : ℕ} (hM : 1 ≤ M) : (∑ m ∈ Icc 1 M, 1 / (m : ℝ)) ≤ 1 + log M ∧ (∑ m
    ∈ Icc 1 M, log (m + 1 : ℝ) / (m : ℝ)) ≤ quadU (log M) := by
  have h1 := sum_tele_step (fun m ↦ 1 / (m : ℝ)) (fun m ↦ log m) hM fun m hm ↦ inv_le_log_sub hm;
    have hl92 : log (9 / 2 : ℝ) ≤ 38 / 25 := by
    rw [show (9 / 2 : ℝ) = 2 * (2 * (9 / 8)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
  have h2 := sum_tele_step (fun m ↦ log (m + 1 : ℝ) / (m : ℝ)) (fun m ↦ (log m) ^ 2 / 2 + (76 / 100
    : ℝ) * log m) hM fun m hm ↦ by
      have hmR : (1 : ℝ) ≤ m := (by exact_mod_cast hm)
      have hlg := Real.log_le_log (by positivity)
        (show (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (9 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * m) by
          push_cast; nlinarith)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
        (by positivity)] at hlg; have hub : log (((m + 1 : ℕ) : ℝ) + 1) ≤ (log ((m + 1 : ℕ) : ℝ) +
        log m) / 2 + 76 / 100 := (by push_cast at hlg ⊢; linarith); have hnn : 0 ≤ (log ((m + 1 : ℕ)
        : ℝ) + log m) / 2 + 76 / 100 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (m + 1 : ℕ) by push_cast; linarith),
          Real.log_nonneg hmR]
      linarith [mul_le_mul hub (inv_le_log_sub hm) (by positivity) hnn,
        show log (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) =
          log (((m + 1 : ℕ) : ℝ) + 1) * (1 / ((m + 1 : ℕ) : ℝ)) by ring]
  simp only [Nat.cast_one, div_one, Real.log_one] at h1 h2; exact
    ⟨by linarith, by unfold quadU; norm_num at h2; linarith [Real.log_two_lt_d9]⟩

private lemma signed_quad_neg {u u₀ c : ℝ} (hu₀ : 0 ≤ u₀) (hu : u₀ ≤ u) (hQ : ∀ s : ℝ, 0 ≤ s → (40 /
    31 : ℝ) * (1 / 2 + (u₀ + s) / 4) * ((u₀ + s) + 4 / 3) + (10 / 31 : ℝ) * quadU (u₀ + s) - c *
    ((u₀ + s) + 4 / 3) ≤ (1 + ((u₀ + s) - 69315 / 100000) / 2) * ((u₀ + s) + 4 / 3)) : (40 / 31 : ℝ)
    * (1 / 2 + u / 4) - c + (10 / (31 * (u + 4 / 3))) * quadU u ≤ 1 + (u - log 2) / 2 := by
  have hu_pos : 0 < u + 4 / 3 := (by linarith); have hqs := hQ (u - u₀) (by linarith); rw
    [show u₀ + (u - u₀) = u by ring] at hqs; have hcancel : ((10 / (31 * (u + 4 / 3))) * quadU u) *
    (u + 4 / 3) = (10 / 31 : ℝ) * quadU u :=
    (by rw [div_mul_eq_div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hu_pos.ne']); have hmul : ((40
    / 31 : ℝ) * (1 / 2 + u / 4) - c + (10 / (31 * (u + 4 / 3))) * quadU u) * (u + 4 / 3) ≤ (1 + (u -
    69315 / 100000) / 2) * (u + 4 / 3) := (by rw [add_mul, sub_mul, hcancel]; linarith); linarith
    [le_of_mul_le_mul_right hmul hu_pos, Real.log_two_lt_d9]

private lemma signed_quad_all {M : ℕ} {u : ℝ} (hM2 : 2 ≤ M) (hu_def : log M = u) : (40 / 31 : ℝ) *
    (1 / 2 + u / 4) - (19 / 20 : ℝ) / (M + 3 : ℝ) + (10 / (31 * (u + 4 / 3))) * quadU u ≤ 1 + (u -
    log 2) / 2 := by
  have hM2R : (2 : ℝ) ≤ M := (by exact_mod_cast hM2); have hu_ge_l2 : log 2 ≤ u :=
    (by rw [← hu_def]; exact Real.log_le_log (by norm_num) hM2R); have hd_step : ∀ m_hi : ℕ, M ≤
    m_hi → (19 / 20 : ℝ) / (m_hi + 3 : ℝ) ≤ (19 / 20 : ℝ) / (M + 3 : ℝ) := fun m_hi hm ↦
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by linarith [show (M : ℝ) ≤ m_hi by exact_mod_cast hm]); have hulb : ∀ (a b m₀ : ℕ), 1 ≤ b → 0
    < m₀ → m₀ ≤ M → (68 / 25 : ℝ) ^ a ≤ (m₀ : ℝ) ^ b → (a : ℝ) / (b : ℝ) ≤ u := fun a b m₀ hb hm0 hm
    hp ↦ (log_lb hb (Nat.cast_pos.mpr hm0) hp).trans
    (by rw [← hu_def]; exact Real.log_le_log (Nat.cast_pos.mpr hm0) (by exact_mod_cast hm))
  by_cases h4 : M ≤ 4
  · linarith [hd_step 4 h4, signed_quad_neg (u := u) (c := (19 / 20 : ℝ) / 7)
      (u₀ := 69314 / 100000) (by norm_num) (by linarith [Real.log_two_gt_d9])
      fun s hs ↦ by unfold quadU; nlinarith [sq_nonneg s]]
  · by_cases h12 : M ≤ 12
    · linarith [hd_step 12 h12, signed_quad_neg (u := u) (c := (19 / 20 : ℝ) / 15) (by norm_num)
        (hulb 8 5 5 (by decide) (by decide) (by omega) (by norm_num))
        fun s hs ↦ by unfold quadU; nlinarith [sq_nonneg s]]
    · by_cases h24 : M ≤ 24
      · linarith [hd_step 24 h24, signed_quad_neg (u := u) (c := (19 / 20 : ℝ) / 27) (by norm_num)
          (hulb 5 2 13 (by decide) (by decide) (by omega) (by norm_num))
          fun s hs ↦ by unfold quadU; nlinarith [sq_nonneg s]]
      · by_cases h42 : M ≤ 42
        · linarith [hd_step 42 h42, signed_quad_neg (u := u) (c := (19 / 20 : ℝ) / 45) (by norm_num)
            (hulb 16 5 25 (by decide) (by decide) (by omega) (by norm_num))
            fun s hs ↦ by unfold quadU; nlinarith [sq_nonneg s]]
        · linarith [show (0 : ℝ) ≤ (19 / 20 : ℝ) / (M + 3 : ℝ) by positivity,
            signed_quad_neg (u := u) (c := 0) (by norm_num) (hulb 15 4 43 (by decide) (by decide)
              (by omega) (by norm_num)) fun s hs ↦ by unfold quadU; nlinarith [sq_nonneg s]]

private lemma abel_closure {P V W : ℝ} {M : ℕ} (hP13 : 13 ≤ P) (hW4 : 4 < W) (hWV : W < 2 * V) (hV :
    V = ((dyadicPrimes P).card : ℝ)) (hM : M = ⌊2 * V / W⌋₊) : 1 ≤ M ∧ (M : ℝ) + 1 ≤ P / 6 ∧ (40 /
    31 : ℝ) * (V / (M + 1 : ℝ) + (W / 4) * (log M + 1 / (M + 1 : ℝ)) + (1 / log (P / 2)) * quadU
    (log M)) ≤ W * (1 + log (1 + V / W) / 2) := by
  have hW_pos : 0 < W := (by linarith); have h2VW_gt1 : 1 < 2 * V / W := (one_lt_div hW_pos).mpr
    hWV; have hM1 : 1 ≤ M := (by rw [hM]; exact (Nat.one_le_floor_iff _).mpr h2VW_gt1.le); have
    hM_le : (M : ℝ) ≤ 2 * V / W := (by rw [hM]; exact Nat.floor_le (by positivity)); have hlt_M1 : 2
    * V / W < (M : ℝ) + 1 := (by rw [hM]; exact Nat.lt_floor_add_one _); have hV_ub : V ≤ (76 / 100
    : ℝ) * P / log P := (by rw [hV]; exact card_dyadicPrimes_le (by linarith)); refine ⟨hM1, ?_⟩
  by_cases hM_eq1 : M = 1
  · refine ⟨by rw [hM_eq1]; push_cast; linarith, ?_⟩
    rw [hM_eq1, Nat.cast_one, Real.log_one]; have hV_lt_W : V < W :=
      (by rw [hM_eq1, Nat.cast_one] at hlt_M1; linarith [(div_lt_iff₀ hW_pos).mp hlt_M1]); have
      hVW_gt : 1 / 2 < V / W := (by rw [div_lt_div_iff₀ (by norm_num) hW_pos]; linarith); have hl15
      : (2 / 5 : ℝ) ≤ log (1 + V / W) := (log_lb (a := 2) (b := 5) (x := 3 / 2) (by decide)
      (by norm_num) (by norm_num)).trans (Real.log_le_log (by norm_num) (by linarith)); have hL_ge :
      (9 / 5 : ℝ) ≤ log (P / 2) := (log_lb (a := 9) (b := 5) (x := 13 / 2) (by decide) (by norm_num)
      (by norm_num)).trans (Real.log_le_log (by norm_num) (by linarith)); have hrat : (1 / log (P /
      2)) * quadU 0 ≤ 7 / 18 := by
      rw [show quadU 0 = 7 / 10 by unfold quadU; norm_num, one_div_mul_eq_div]; exact
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge).trans_eq (by norm_num)
    nlinarith
  · have hM2 : 2 ≤ M := (by omega); have hM2R : (2 : ℝ) ≤ M := (by exact_mod_cast hM2); have
      hV_gt_2M : 2 * (M : ℝ) < V := (by nlinarith [(le_div_iff₀ hW_pos).mp hM_le]); have hP31 : 31 ≤
      P := dyadic_P_ge_31 (by linarith) (by
        have h4 : (4 : ℝ) < ((dyadicPrimes P).card : ℝ) := by rw [← hV]; linarith
        have h4n : 4 < (dyadicPrimes P).card := by exact_mod_cast h4
        omega)
    have hlP_103 : (10 / 3 : ℝ) ≤ log P := (log_lb (a := 10) (b := 3) (x := 31) (by decide)
      (by norm_num) (by norm_num)).trans (Real.log_le_log (by norm_num) hP31); have hV_lin : V ≤ (57
      / 250 : ℝ) * P := (hV_ub.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      hlP_103)).trans_eq (by ring); have hM1_P6 : (M : ℝ) + 1 ≤ P / 6 := by
      by_cases hM4 : M ≤ 4
      · linarith [show (M : ℝ) ≤ 4 by exact_mod_cast hM4]
      · linarith [show (5 : ℝ) ≤ M by exact_mod_cast (show 5 ≤ M by omega)]
    refine ⟨hM1_P6, ?_⟩
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, log M = u := ⟨_, rfl⟩; have hu_ge_l2 : log 2 ≤ u :=
      (by rw [← hu_def]; exact Real.log_le_log (by norm_num) hM2R); have hL_u : u + 4 / 3 ≤ log (P /
      2) := by
      have hm := Real.log_le_log (by positivity) (show (250 / 57 : ℝ) * M ≤ P / 2 by linarith); rw
        [Real.log_mul (by norm_num) (by positivity), hu_def] at hm; linarith [log_lb (a := 4) (b :=
        3) (x := 250 / 57) (by decide) (by norm_num) (by norm_num)]
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, 2 * V / W - (M : ℝ) = t := ⟨_, rfl⟩; have ht0 : 0 ≤ t :=
      (by rw [← ht_def]; linarith); have ht1 : t ≤ 1 := (by rw [← ht_def]; linarith); have hlog_pade
      : u - log 2 + (2 + t) / (M + 3 : ℝ) ≤ log (1 + V / W) := by
      have h1x : 1 + V / W = ((M : ℝ) / 2) * (((M : ℝ) + 2 + t) / (M : ℝ)) :=
        (by rw [← ht_def]; field_simp [hW_pos.ne', show (M : ℝ) ≠ 0 by positivity]; ring); have hpos
        : 0 < ((M : ℝ) + 2 + t) / (M : ℝ) := div_pos (by linarith) (by positivity); have hpade :=
        Real.one_sub_inv_le_log_of_pos hpos; rw [inv_div] at hpade; have hstep : (2 + t) / (M + 3 :
        ℝ) ≤ 1 - (M : ℝ) / ((M : ℝ) + 2 + t) := by
        rw [show 1 - (M : ℝ) / ((M : ℝ) + 2 + t) = (2 + t) / ((M : ℝ) + 2 + t) by
          field_simp [show (M : ℝ) + 2 + t ≠ 0 by linarith]; ring]
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      rw [h1x, Real.log_mul (by positivity) hpos.ne', Real.log_div (by positivity) (by norm_num),
        hu_def]; linarith
    have ht_rat : (40 / 31 : ℝ) * (((M : ℝ) + t) / (2 * (M + 1 : ℝ)) + 1 / (4 * (M + 1 : ℝ))) - (2 +
      t) / (2 * (M + 3 : ℝ)) ≤ (40 / 31 : ℝ) * (1 / 2) - (19 / 20 : ℝ) / (M + 3 : ℝ) := by
      rw [← sub_nonpos, show (40 / 31 : ℝ) * (((M : ℝ) + t) / (2 * (M + 1 : ℝ)) +
          1 / (4 * (M + 1 : ℝ))) - (2 + t) / (2 * (M + 3 : ℝ)) -
          ((40 / 31 : ℝ) * (1 / 2) - (19 / 20 : ℝ) / (M + 3 : ℝ)) =
          ((t - 1) * (90 * (M : ℝ) + 890) - (141 * (M : ℝ) - 259)) /
            (620 * (M + 1 : ℝ) * (M + 3 : ℝ)) by
        field_simp [(show (0 : ℝ) < (M : ℝ) + 1 by positivity).ne',
          (show (0 : ℝ) < (M : ℝ) + 3 by positivity).ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hquad_u := signed_quad_all hM2 hu_def; rw [hu_def]; have hu_nn : 0 ≤ u :=
      (by linarith [Real.log_two_gt_d9]); have hq_nn : 0 ≤ quadU u :=
      (by unfold quadU; nlinarith [sq_nonneg u]); have hL_term : (40 / 31 : ℝ) * ((1 / log (P / 2))
      * quadU u) ≤ W * ((10 / (31 * (u + 4 / 3))) * quadU u) := by
      have h1 : 10 / (31 * log (P / 2)) ≤ 10 / (31 * (u + 4 / 3)) := div_le_div_of_nonneg_left
        (by norm_num) (by positivity) (by linarith)
      calc _ = 4 * ((10 / (31 * log (P / 2))) * quadU u) := by ring
        _ ≤ W * ((10 / (31 * (u + 4 / 3))) * quadU u) := mul_le_mul hW4.le
            (mul_le_mul_of_nonneg_right h1 hq_nn) (mul_nonneg (div_nonneg (by norm_num)
            (by linarith)) hq_nn) hW_pos.le
    have hV_id : V / (M + 1 : ℝ) + (W / 4) * (u + 1 / (M + 1 : ℝ)) = W * (((M : ℝ) + t) / (2 * (M +
      1 : ℝ)) + 1 / (4 * (M + 1 : ℝ)) + u / 4) := by
      have hV_t : V = W * ((M : ℝ) + t) / 2 := (by rw [← ht_def]; field_simp [hW_pos.ne']; ring); rw
        [hV_t]; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]; ring
    have hm1 := mul_le_mul_of_nonneg_left hquad_u hW_pos.le; have hm2 := mul_le_mul_of_nonneg_left
      ht_rat hW_pos.le; have hm3 := mul_le_mul_of_nonneg_left hlog_pade
      (show 0 ≤ W / 2 by positivity)
    rw [show (2 + t) / (2 * (M + 3 : ℝ)) = ((2 + t) / (M + 3 : ℝ)) / 2 by
      rw [mul_comm 2 (M + 3 : ℝ), div_mul_eq_div_div]] at hm2
    rw [hV_id]; linear_combination hm1 + hm2 + hm3 + hL_term

private lemma abel_ndvd_bound {q R k : ℕ} {P V W : ℝ} (hP13 : 13 ≤ P) (hR : 1 ≤ R) (hq :
    q.Prime) (hqP : P < (q : ℝ)) (hk1 : 1 ≤ k) (h2k : 2 * k < q) (hW4 : 4 < W) (hWV : W < 2 * V) (hV
    : V = ((dyadicPrimes P).card : ℝ)) (hW : W = 4 * log (q / 2 : ℝ) / log (P / 2)) : ‖geomSum R k
    q‖ * (∑ p ∈ (dyadicPrimes P).filter (fun p ↦ ¬ (p ∣ k)), ‖pSum q p k (sFull p).val‖) ≤ ((W / ((R
    : ℝ) * V)) * (1 + log (1 + V / W) / 2)) * ((R : ℝ) * V * (P / 2)) := by
  have hL_pos : 0 < log (P / 2) := Real.log_pos (by linarith); have hV_pos : 0 < V := (by linarith);
    have hR_pos : (0 : ℝ) < R := (by positivity); have hq_pos : (0 : ℝ) < q :=
    (by exact_mod_cast hq.pos); have hP_ne : P ≠ 0 := (by linarith); set D_ndvd := (dyadicPrimes
    P).filter fun p ↦ ¬ (p ∣ k); set Pm : ℕ → Finset ℕ := fun m ↦ D_ndvd.filter fun p ↦ balIdx p k q
    = m; have hPm_bound : ∀ m : ℕ, 1 ≤ m → ((Pm m).card : ℝ) ≤ W / 4 + log (m + 1 : ℝ) / log (P / 2)
    := by
    intro m hm; obtain ⟨hN_pos, hN_ub⟩ := bTgt_bounds hm hk1 h2k
    have h1 := card_pdiv_le (P := P) (by linarith) hN_pos (D := Pm m) fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_nd, hidx⟩; rcases Finset.mem_filter.mp hp_nd with
        ⟨hp_dy, hp_ndv⟩; rcases mem_dyadicPrimes_iff.mp hp_dy with ⟨hp_pr, hp_lo, hp_hi⟩; have hdvd
        := (balIdx_props hp_pr (dyadic_ge3 (by linarith) hp_dy) hq
        (by exact_mod_cast hp_hi.trans_lt hqP) hk1 h2k hp_ndv).2.2.2.2; rw [hidx] at hdvd; exact
        ⟨hp_pr, hp_lo, hdvd⟩
    have hlg := Real.log_le_log (by positivity) hN_ub; rw [Real.log_mul (by positivity)
      (by positivity)] at hlg; exact h1.trans ((div_le_div_of_nonneg_right hlg hL_pos.le).trans_eq
      (by rw [hW]; ring))
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, ⌊2 * V / W⌋₊ = M := ⟨_, rfl⟩; obtain ⟨hM1, hM1_P6, hclos⟩ :=
    abel_closure hP13 hW4 hWV hV hM_def.symm; have hA := norm_geomSum_le R k q hq.pos hk1
    (by omega); have hk_div1 : (k : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr
    (by exact_mod_cast (show k < q by omega)); have hsin_kq_pos : 0 < |sin (pi * (k / q : ℝ))| :=
    abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by positivity))
    (by nlinarith [Real.pi_pos])).ne'; set g_ab : ℕ → ℝ := fun p ↦ if balIdx p k q ≤ M then 1 /
    (balIdx p k q : ℝ) else 1 / (M + 1 : ℝ); have hAB_pw : ∀ p ∈ D_ndvd, ‖geomSum R k q‖ * ‖pSum q p
    k (sFull p).val‖ ≤ (20 * P / 31) * g_ab p := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_ndv⟩; rcases mem_dyadicPrimes_iff.mp
      hp_dy with ⟨hp_pr, _, hp_hi⟩; have hp3 := dyadic_ge3 (by linarith) hp_dy; have hbp :=
      balIdx_props hp_pr hp3 hq (by exact_mod_cast hp_hi.trans_lt hqP) hk1 h2k hp_ndv; have hnp :=
      norm_pSum_full hp_pr hp3 hq (by exact_mod_cast hp_hi.trans_lt hqP) hk1 h2k hp_ndv
    have hcancel : ∀ x y : ℝ, x ≠ 0 → (1 / x) * (x / y) = 1 / y := fun x y hx ↦ by field_simp [hx]
    have hprod_sin : ‖geomSum R k q‖ * ‖pSum q p k (sFull p).val‖ ≤ 1 / sin (pi * |((k : ℝ) / (q :
      ℝ) - (bLift p k q : ℝ)) / (p : ℝ)|) := (mul_le_mul (hA.trans (min_le_right _ _)) hnp.2
      (norm_nonneg _) (by positivity)).trans_eq (hcancel _ _ hsin_kq_pos.ne'); refine
      hprod_sin.trans ?_; have hm1R : (1 : ℝ) ≤ balIdx p k q := (by exact_mod_cast hbp.2.2.1); dsimp
      [g_ab]; split_ifs with hleM
    · have hmM : (balIdx p k q : ℝ) ≤ M := (by exact_mod_cast hleM)
      have hb_lo : (balIdx p k q : ℝ) / (2 * P) ≤
          |((k : ℝ) / (q : ℝ) - (bLift p k q : ℝ)) / (p : ℝ)| :=
        (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)).trans hbp.2.2.2.1
      exact (inv_sin_le (div_pos (by linarith) (by linarith)) ((div_le_div_iff₀ (by linarith)
        (by norm_num)).mpr (by linarith)) hb_lo hnp.1).trans_eq
        (by field_simp [hP_ne, show (balIdx p k q : ℝ) ≠ 0 by linarith]; ring)
    · have hmM1 : (M : ℝ) + 1 ≤ balIdx p k q := (by exact_mod_cast (show M + 1 ≤ _ by omega))
      have hb_lo : (M + 1 : ℝ) / (2 * P) ≤
          |((k : ℝ) / (q : ℝ) - (bLift p k q : ℝ)) / (p : ℝ)| :=
        (div_le_div₀ (by linarith) hmM1 (by positivity) (by linarith)).trans hbp.2.2.2.1
      exact (inv_sin_le (div_pos (by positivity) (by linarith)) ((div_le_div_iff₀ (by linarith)
        (by norm_num)).mpr (by linarith)) hb_lo hnp.1).trans_eq
        (by field_simp [hP_ne, show (M : ℝ) + 1 ≠ 0 by positivity]; ring)
  have hab_sum : (∑ p ∈ D_ndvd, g_ab p) ≤ V / (M + 1 : ℝ) + ∑ m ∈ Icc 1 M, ((Pm m).card : ℝ) * (1 /
    (m : ℝ) - 1 / (M + 1 : ℝ)) := by
    have hrew : ∀ p ∈ D_ndvd, g_ab p = 1 / (M + 1 : ℝ) + ∑ m ∈ Icc 1 M,
        if balIdx p k q = m then 1 / (m : ℝ) - 1 / (M + 1 : ℝ) else 0 := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_ndv⟩; have hm1 := (balIdx_props
        (mem_dyadicPrimes_iff.mp hp_dy).1 (dyadic_ge3 (by linarith) hp_dy) hq
        (by exact_mod_cast (mem_dyadicPrimes_iff.mp hp_dy).2.2.trans_lt hqP) hk1 h2k hp_ndv).2.2.1;
        dsimp [g_ab]; rw [Finset.sum_ite_eq (Icc 1 M) (balIdx p k q)]; simp only [Finset.mem_Icc,
        hm1, true_and]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm]
    have hinner : ∀ m ∈ Icc 1 M,
        (∑ p ∈ D_ndvd, if balIdx p k q = m then 1 / (m : ℝ) - 1 / (M + 1 : ℝ) else 0) =
          ((Pm m).card : ℝ) * (1 / (m : ℝ) - 1 / (M + 1 : ℝ)) := fun m _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, mul_one_div]; have hnd_V : (D_ndvd.card : ℝ) ≤ V :=
      (by rw [hV]; exact Nat.cast_le.mpr (Finset.card_filter_le _ _)); linarith
      [div_le_div_of_nonneg_right hnd_V (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)]
  have htele := sum_telescopes hM1; have hPm_sum : (∑ m ∈ Icc 1 M, ((Pm m).card : ℝ) * (1 / (m : ℝ)
    - 1 / (M + 1 : ℝ))) ≤ (W / 4) * (log M + 1 / (M + 1 : ℝ)) + (1 / log (P / 2)) * quadU (log M) :=
    by
    have hterm_le : ∀ m ∈ Icc 1 M,
        ((Pm m).card : ℝ) * (1 / (m : ℝ) - 1 / (M + 1 : ℝ)) ≤
          (W / 4) * (1 / (m : ℝ) - 1 / (M + 1 : ℝ)) +
            (1 / log (P / 2)) * (log (m + 1 : ℝ) / (m : ℝ)) := fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩; have hm1R : (1 : ℝ) ≤ m :=
        (by exact_mod_cast hm1); have hmMR : (m : ℝ) ≤ M := (by exact_mod_cast hmM); have hdiff_nn :
        0 ≤ 1 / (m : ℝ) - 1 / (M + 1 : ℝ) := sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one
        (by linarith) (by linarith)); have hm1_bound := mul_le_mul_of_nonneg_right (hPm_bound m hm1)
        hdiff_nn; have hdrop : 0 ≤ (1 / log (P / 2)) * (log (m + 1 : ℝ) * (1 / (M + 1 : ℝ))) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))
      linarith [show (W / 4 + log (m + 1 : ℝ) / log (P / 2)) *
          (1 / (m : ℝ) - 1 / (M + 1 : ℝ)) =
          (W / 4) * (1 / (m : ℝ) - 1 / (M + 1 : ℝ)) +
            (1 / log (P / 2)) * (log (m + 1 : ℝ) / (m : ℝ)) -
            (1 / log (P / 2)) * (log (m + 1 : ℝ) * (1 / (M + 1 : ℝ))) by ring]
    have hsp := (Finset.sum_le_sum hterm_le).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]); have hsub1 : (∑ m ∈ Icc
      1 M, (1 / (m : ℝ) - 1 / (M + 1 : ℝ))) ≤ log M + 1 / (M + 1 : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show M + 1 - 1 = M by omega, nsmul_eq_mul, mul_one_div]
      have hid : 1 - (M : ℝ) / (M + 1 : ℝ) = 1 / (M + 1 : ℝ) :=
        (by field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]; ring); linarith [htele.1]
    exact hsp.trans (add_le_add (mul_le_mul_of_nonneg_left hsub1 (by linarith))
      (mul_le_mul_of_nonneg_left htele.2 (by positivity)))
  have hsum_final : (40 / 31 : ℝ) * (∑ p ∈ D_ndvd, g_ab p) ≤
      W * (1 + log (1 + V / W) / 2) := by linarith
  rw [Finset.mul_sum]
  calc _ ≤ ∑ p ∈ D_ndvd, (20 * P / 31) * g_ab p := Finset.sum_le_sum hAB_pw
    _ = (((40 / 31 : ℝ) * ∑ p ∈ D_ndvd, g_ab p) / ((R : ℝ) * V)) * ((R : ℝ) * V * (P / 2)) :=
        by rw [← Finset.mul_sum]; field_simp [hR_pos.ne', hV_pos.ne']; ring
    _ ≤ ((W / ((R : ℝ) * V)) * (1 + log (1 + V / W) / 2)) * ((R : ℝ) * V * (P / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show (W / ((R : ℝ) * V)) * (1 + log (1 + V / W) / 2) =
          (W * (1 + log (1 + V / W) / 2)) / ((R : ℝ) * V) by ring]
        exact div_le_div_of_nonneg_right hsum_final (by positivity)

/-- Refined Fourier bias bound for the full symmetric integer intervals $S(p) = \mathbb{Z} \cap (-p
/ 2, p / 2)$: for $4 \le P$, $1 \le R$, and prime $q > P$, $|f_T| \le \frac{W}{2 V} + \frac{W}{R
V}\left(1 + \frac{\log(1 + V / W)}{2}\right)$, where $V = |\mathrm{dyadicPrimes}(P)|$ and $W = 4
\frac{\log(q / 2)}{\log(P / 2)}$. -/
theorem multisetFourierBias_symmIntervalFull_le {q R : ℕ} {P : ℝ}
    (hP : 4 ≤ P) (hR : 1 ≤ R) (hq : q.Prime) (hqP : P < (q : ℝ)) :
    let V : ℝ := ((dyadicPrimes P).card : ℝ)
    let W : ℝ := 4 * log (q / 2 : ℝ) / log (P / 2)
    multisetFourierBias q (iteratedResidueMultiset q R P fun p ↦ (symmIntervalFull p).val) ≤
      W / (2 * V) + (W / ((R : ℝ) * V)) * (1 + log (1 + V / W) / 2) := by
  intro V W; obtain ⟨p₀, hp₀⟩ := dyadicPrimes_nonempty hP; have hV_pos : 0 < V := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨p₀, hp₀⟩); have hL_pos : 0 < log (P / 2) := Real.log_pos (by linarith);
    have hW_gt4 : 4 < W := by
    dsimp [W]; rw [lt_div_iff₀ hL_pos]; linarith [Real.log_lt_log (by linarith : (0 : ℝ) < P / 2)
      (by linarith : P / 2 < (q : ℝ) / 2)]
  have hW_pos : 0 < W := (by linarith); have hVW_nn : 0 ≤ V / W := div_nonneg hV_pos.le hW_pos.le;
    have hlogVW : 0 ≤ log (1 + V / W) := Real.log_nonneg (by linarith)
  by_cases htriv : 2 * V ≤ W
  · have h1 : 1 ≤ W / (2 * V) := (one_le_div (by positivity)).mpr htriv; have h2 : 0 ≤ (W / ((R : ℝ)
      * V)) * (1 + log (1 + V / W) / 2) := mul_nonneg (div_nonneg hW_pos.le (by positivity))
      (by linarith); linarith [multisetFourierBias_le_one q (iterM q R P fun p ↦ (sFull p).val)]
  · have hWV : W < 2 * V := lt_of_not_ge htriv
    have hP13 : 13 ≤ P := dyadic_P_ge_13 (by linarith) (by
      have h4R : (4 : ℝ) < ((2 * (dyadicPrimes P).card : ℕ) : ℝ) := by
        push_cast; exact hW_gt4.trans hWV
      have h4n : 4 < 2 * (dyadicPrimes P).card := (by exact_mod_cast h4R)
      omega)
    have hq5 : 5 ≤ q := (by have h13 : 13 < q := (by exact_mod_cast hP13.trans_lt hqP); omega); set
      T := iterM q R P fun p ↦ (sFull p).val
    have hp_card : ∀ p ∈ dyadicPrimes P, (sFull p).card = p := fun p hp ↦ by
      have hp3 := dyadic_ge3 (by linarith) hp; exact card_symmIntervalFull_odd (Nat.odd_iff.mpr
        ((mem_dyadicPrimes_iff.mp hp).1.eq_two_or_odd.resolve_left (by omega)))
    have hT_ge : (R : ℝ) * V * (P / 2) ≤ (T.card : ℝ) := by
      have hT_eq : T.card = R * ∑ p ∈ dyadicPrimes P, p :=
        (by rw [card_iteratedResidueMultiset]; exact congr_arg _ (Finset.sum_congr rfl hp_card)); rw
        [hT_eq]; push_cast; have hsum : V * (P / 2) ≤ ∑ p ∈ dyadicPrimes P, (p : ℝ) := by
        calc V * (P / 2) = (dyadicPrimes P).sum (fun _ ↦ P / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ dyadicPrimes P, (p : ℝ) := Finset.sum_le_sum fun p hp ↦ (mem_dyadicPrimes_iff.mp
              hp).2.1.le
      nlinarith [show (0 : ℝ) ≤ R by positivity]
    have hT_pos : 0 < T.card :=
      (by exact_mod_cast (show (0 : ℝ) < T.card from lt_of_lt_of_le (by positivity) hT_ge)); refine
      bias_le_half hq hq5 hT_pos (add_nonneg (div_nonneg hW_pos.le (by positivity)) (mul_nonneg
      (div_nonneg hW_pos.le (by positivity)) (by linarith))) fun k hk1 h2k ↦ ?_; refine (fun (inst :
      NeZero q) ↦ ?_) ⟨hq.ne_zero⟩; rw [iterSum_factor, norm_mul]; have hA := norm_geomSum_le R k q
      hq.pos hk1 (by omega); set D_dvd := (dyadicPrimes P).filter fun p ↦ p ∣ k; have hk_lt_q2 : (k
      : ℝ) < (q : ℝ) / 2 :=
      (by have h2kR : 2 * (k : ℝ) < (q : ℝ) := (by exact_mod_cast h2k); linarith); have hdvd_sum :
      ‖geomSum R k q‖ * (∑ p ∈ D_dvd, ‖pSum q p k (sFull p).val‖) ≤ (W / (2 * V)) * (T.card : ℝ) :=
      by
      have hd_card : (D_dvd.card : ℝ) ≤ W / 4 := by
        have h1 := card_pdiv_le (P := P) (by linarith) hk1 (D := D_dvd) fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hp_dy, hp_dv⟩; rcases mem_dyadicPrimes_iff.mp hp_dy
              with ⟨hp_pr, hp_lo, _⟩; exact ⟨hp_pr, hp_lo, hp_dv⟩
        have h2 := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hk_lt_q2.le)
          hL_pos.le; exact (h1.trans h2).trans_eq (by dsimp [W]; ring)
      have hs1 : (∑ p ∈ D_dvd, ‖pSum q p k (sFull p).val‖) ≤ (D_dvd.card : ℝ) * P := by
        calc (∑ p ∈ D_dvd, ‖pSum q p k (sFull p).val‖)
            ≤ D_dvd.sum (fun _ ↦ P) := Finset.sum_le_sum fun p hp ↦ by
              have hp_dy := (Finset.mem_filter.mp hp).1; exact (norm_pSum_triv _ _ _ _).trans
                ((Nat.cast_le.mpr (hp_card p hp_dy).le).trans (mem_dyadicPrimes_iff.mp hp_dy).2.2)
          _ = (D_dvd.card : ℝ) * P := by rw [Finset.sum_const, nsmul_eq_mul]
      calc ‖geomSum R k q‖ *
            (∑ p ∈ D_dvd, ‖pSum q p k (sFull p).val‖)
          ≤ (R : ℝ) * ((W / 4) * P) :=
            mul_le_mul (hA.trans (min_le_left _ _)) (hs1.trans (mul_le_mul_of_nonneg_right hd_card
              (by positivity))) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg R)
        _ = (W / (2 * V)) * ((R : ℝ) * V * (P / 2)) := by field_simp [hV_pos.ne']; ring
        _ ≤ (W / (2 * V)) * (T.card : ℝ) := mul_le_mul_of_nonneg_left hT_ge (div_nonneg hW_pos.le
            (by positivity))
    have hndvd_sum := (abel_ndvd_bound hP13 hR hq hqP hk1 h2k hW_gt4 hWV rfl rfl).trans
      (mul_le_mul_of_nonneg_left hT_ge (mul_nonneg (div_nonneg hW_pos.le (by positivity))
      (by linarith))); have hsp := (Finset.sum_filter_add_sum_filter_not (dyadicPrimes P) (fun p ↦ p
      ∣ k) fun p ↦ ‖pSum q p k (sFull p).val‖).symm
    calc _ ≤ ‖geomSum R k q‖ *
            ((∑ p ∈ D_dvd, ‖pSum q p k (sFull p).val‖) + ∑ p ∈ (dyadicPrimes P).filter (fun p ↦ ¬ (p
              ∣ k)), ‖pSum q p k (sFull p).val‖) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq hsp) (norm_nonneg _)
      _ ≤ _ := by rw [mul_add]; linarith

private lemma full_15_half {q R : ℕ} {P : ℝ} (hP : 250 ≤ P) (hq : q.Prime) (hqP : P < (q : ℝ)) (hR1
    : 1 ≤ R) (hR : 1 + log (1 + (26 / 100 : ℝ) * P / log (2 * (q : ℝ))) / 2 ≤ (R : ℝ)) : mBias q
    (iterM q R P fun p ↦ (sFull p).val) ≤ 15 * log (q / 2 : ℝ) / P := by
  have hmain := multisetFourierBias_symmIntervalFull_le (q := q) (R := R) (P := P) (by linarith) hR1
    hq hqP; set V : ℝ := ((dyadicPrimes P).card : ℝ); set W : ℝ := 4 * log (q / 2 : ℝ) / log (P /
    2); have hV_gt := card_dyadicPrimes_gt hP; have hV_le := card_dyadicPrimes_le
    (by linarith : 2 < P); have hL_pos : 0 < log (P / 2) := Real.log_pos (by linarith); have hq251 :
    (251 : ℝ) ≤ (q : ℝ) := by
    have h250 : 250 < q := (by exact_mod_cast hP.trans_lt hqP); exact_mod_cast
      (show 251 ≤ q by omega)
  have hlq2_pos : 0 < log (q / 2 : ℝ) := Real.log_pos (by linarith); have hV_pos : 0 < V := lt_trans
    (by positivity) hV_gt; have hWV_ub : W / V ≤ 10 * log (q / 2 : ℝ) / P :=
    (div_le_div_of_nonneg_left (by dsimp [W]; positivity) (by positivity) hV_gt.le).trans_eq
    (by dsimp [W]; field_simp [hL_pos.ne', (show (0 : ℝ) < P by linarith).ne']; ring); have hVW_ub :
    V / W ≤ (26 / 100 : ℝ) * P / log (2 * (q : ℝ)) := by
    have hW_pos : 0 < W := (by dsimp [W]; positivity); have h1 : V / W ≤ (19 / 100 : ℝ) * P / log (q
      / 2 : ℝ) := by
      calc V / W ≤ ((76 / 100 : ℝ) * P / log (P / 2)) / W :=
            div_le_div_of_nonneg_right (hV_le.trans (div_le_div_of_nonneg_left (by positivity)
              hL_pos (Real.log_le_log (by linarith) (by linarith)))) hW_pos.le
        _ = (19 / 100 : ℝ) * P / log (q / 2 : ℝ) :=
            by dsimp [W]; field_simp [hL_pos.ne', hlq2_pos.ne']; ring
    have hlq_7 : 7 * log 2 ≤ log q := by
      have hm := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 7 ≤ q by linarith); rw [Real.log_pow]
        at hm; push_cast at hm; exact hm
    have h2 : (19 / 100 : ℝ) / log (q / 2 : ℝ) ≤ (26 / 100 : ℝ) / log (2 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hlq2_pos (Real.log_pos (by linarith)), Real.log_div (by linarith)
        (by norm_num), Real.log_mul (by norm_num) (by linarith)]; linarith [Real.log_pos
        (show (1 : ℝ) < 2 by norm_num)]
    exact h1.trans ((show (19 / 100 : ℝ) * P / log (q / 2 : ℝ) =
      P * ((19 / 100 : ℝ) / log (q / 2 : ℝ)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq (by ring)))
  have hR_ge : 1 + log (1 + V / W) / 2 ≤ (R : ℝ) := (add_le_add_right (div_le_div_of_nonneg_right
    (Real.log_le_log (by dsimp [W]; positivity) (by linarith)) (by norm_num)) 1).trans hR; have
    hterm2 : (W / ((R : ℝ) * V)) * (1 + log (1 + V / W) / 2) ≤ W / V := (mul_le_mul_of_nonneg_left
    hR_ge (by dsimp [W]; positivity)).trans_eq
    (by field_simp [(show (0 : ℝ) < R by positivity).ne', hV_pos.ne']); change mBias q _ ≤ W / (2 *
    V) + (W / ((R : ℝ) * V)) * (1 + log (1 + V / W) / 2) at hmain; rw
    [show W / (2 * V) = (1 / 2 : ℝ) * (W / V) by ring] at hmain
  linarith [show (1 / 2 : ℝ) * (10 * log (q / 2 : ℝ) / P) +
    10 * log (q / 2 : ℝ) / P = 15 * log (q / 2 : ℝ) / P by ring]

/-- Explicit base-step Fourier bias bound for `symmIntervalFull`: for $250 \le P$, prime $q > P$,
and $R \ge 1 + \frac{1}{2} \log(1 + 0.26 P / \log(2 q))$, the iterated multiset over
`symmIntervalFull` satisfies $|f_T| \le 15 \frac{\log q}{P}$. -/
theorem multisetFourierBias_symmIntervalFull_fifteen_le {q R : ℕ} {P : ℝ} (hP : 250 ≤ P) (hq :
    q.Prime) (hqP : P < (q : ℝ)) (hR1 : 1 ≤ R) (hR : 1 + log (1 + (26 / 100 : ℝ) * P / log (2 * (q :
    ℝ))) / 2 ≤ (R : ℝ)) : multisetFourierBias q (iteratedResidueMultiset q R P fun p ↦
    (symmIntervalFull p).val) ≤ 15 * log q / P := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := (by exact_mod_cast hq.pos); exact (full_15_half hP hq hqP hR1
    hR).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by positivity) (by linarith)) (by norm_num)) (by linarith))

/-- Explicit base-step Fourier bias bound for `symmIntervalNonzero`: for $250 \le P$, prime $q > P$,
and $R \ge 1 + \frac{1}{2} \log(1 + 0.26 P / \log(2 q))$, the iterated multiset over nonzero
integers in $(-p / 2, p / 2)$ satisfies $|f_T| \le 15 \frac{\log q}{P}$. -/
theorem multisetFourierBias_symmInterval_fifteen_le {q R : ℕ} {P : ℝ} (hP : 250 ≤ P) (hq : q.Prime)
    (hqP : P < (q : ℝ)) (hR1 : 1 ≤ R) (hR : 1 + log (1 + (26 / 100 : ℝ) * P / log (2 * (q : ℝ))) / 2
    ≤ (R : ℝ)) : multisetFourierBias q (iteratedResidueMultiset q R P fun p ↦ (symmIntervalNonzero
    p).val) ≤ 15 * log q / P := by
  by_cases hbig : P ≤ 15 * log q
  · exact (multisetFourierBias_le_one q _).trans ((one_le_div (by linarith)).mpr hbig)
  · have hlt : 15 * log q < P := lt_of_not_ge hbig; have hq_pos : (0 : ℝ) < (q : ℝ) :=
      (by exact_mod_cast hq.pos); set T_full := iterM q R P fun p ↦ (sFull p).val; set T_nz := iterM
      q R P fun p ↦ (sNz p).val; have hfull_bias := full_15_half hP hq hqP hR1 hR; set V : ℝ :=
      ((dyadicPrimes P).card : ℝ); have hV_pos : 0 < V := lt_trans (div_pos (by linarith) (mul_pos
      (by norm_num) (Real.log_pos (by linarith)))) (card_dyadicPrimes_gt hP)
    have hp_odd : ∀ p ∈ dyadicPrimes P, Odd p := fun p hp ↦ by
      have hp3 := dyadic_ge3 (by linarith) hp; exact Nat.odd_iff.mpr ((mem_dyadicPrimes_iff.mp
        hp).1.eq_two_or_odd.resolve_left (by omega))
    have hc_nz : T_nz.card = R * ∑ p ∈ dyadicPrimes P, (p - 1) := by
      rw [card_iteratedResidueMultiset]; exact congr_arg _ (Finset.sum_congr rfl fun p hp ↦
        card_symmIntervalNonzero_odd (hp_odd p hp))
    have hTnz_ge : (R : ℝ) * V * ((P - 2) / 2) ≤ (T_nz.card : ℝ) := by
      rw [hc_nz]; push_cast; have hsum : V * ((P - 2) / 2) ≤ ∑ p ∈ dyadicPrimes P, ((p - 1 : ℕ) : ℝ)
        := by
        calc V * ((P - 2) / 2) = (dyadicPrimes P).sum (fun _ ↦ (P - 2) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
              rw [Nat.cast_sub (mem_dyadicPrimes_iff.mp hp).1.pos]; push_cast; linarith
                [(mem_dyadicPrimes_iff.mp hp).2.1]
      nlinarith [show (0 : ℝ) ≤ R by positivity]
    have hTnz_posR : (0 : ℝ) < T_nz.card := lt_of_lt_of_le (mul_pos (mul_pos (by positivity) hV_pos)
      (by linarith)) hTnz_ge; have hTnz_pos : 0 < T_nz.card := Nat.cast_pos.mp hTnz_posR; have
      hcard_rel : (T_full.card : ℝ) = (T_nz.card : ℝ) + (R : ℝ) * V := by
      have h1 : T_full.card = R * ∑ p ∈ dyadicPrimes P, p := by
        rw [card_iteratedResidueMultiset]; exact congr_arg _ (Finset.sum_congr rfl fun p hp ↦
          card_symmIntervalFull_odd (hp_odd p hp))
      have hadd : (∑ p ∈ dyadicPrimes P, (p - 1)) + (dyadicPrimes P).card = ∑ p ∈ dyadicPrimes P, p
        := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp
          ↦ Nat.sub_add_cancel (mem_dyadicPrimes_iff.mp hp).1.pos
      rw [show T_full.card = T_nz.card + R * (dyadicPrimes P).card by
        rw [h1, hc_nz, ← hadd, mul_add]]; push_cast; rfl
    have hq5 : 5 ≤ q := (by have h250 : 250 < q := (by exact_mod_cast hP.trans_lt hqP); omega); have
      hB_nn : 0 ≤ 15 * log q / P := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg
      (by exact_mod_cast hq.pos))) (by linarith); refine bias_le_half hq hq5 hTnz_pos hB_nn fun k
      hk1 h2k ↦ ?_; refine (fun (inst : NeZero q) ↦ ?_) ⟨hq.ne_zero⟩; have hdiff_sum : fSum q k
      T_full - fSum q k T_nz = geomSum R k q * (V : ℂ) := by
      rw [iterSum_factor, iterSum_factor, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      have hp_sub : ∀ p ∈ dyadicPrimes P, pSum q p k (sFull p).val -
          pSum q p k (sNz p).val = 1 := fun p _ ↦ by
        have h0 : (0 : ℤ) ∈ sFull p := by
          rw [symmIntervalFull_def, Finset.mem_Icc]; exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _),
            Nat.cast_nonneg _⟩
        dsimp [pSum]; change (∑ s ∈ sFull p, _) - (∑ s ∈ sNz p, _) = 1; rw [symmIntervalNonzero_def,
          ← Finset.sum_erase_add (sFull p) _ h0]; simp [addExp_def]
      rw [Finset.sum_congr rfl hp_sub, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hnorm_diff : ‖fSum q k T_full - fSum q k T_nz‖ ≤ (R : ℝ) * V := by
      rw [hdiff_sum, norm_mul, (Complex.norm_real V).trans (abs_of_pos hV_pos)]; exact
        mul_le_mul_of_nonneg_right ((norm_geomSum_le R k q hq.pos hk1 (by omega)).trans (min_le_left
        _ _)) hV_pos.le
    have hfull_k : ‖fSum q k T_full‖ ≤ (15 * log (q / 2 : ℝ) / P) * (T_full.card : ℝ) := by
      have hle := le_fold_mem (Ico 1 q) (fun (j : ℕ) ↦ ‖fSum q j T_full‖) (Finset.mem_Ico.mpr
        ⟨hk1, by omega⟩); have hfc_pos : (0 : ℝ) < T_full.card := (by rw [hcard_rel]; positivity);
        rw [multisetFourierBias_def, one_div, inv_mul_le_iff₀ hfc_pos, mul_comm] at hfull_bias;
        exact hle.trans hfull_bias
    have hnz_ub : ‖fSum q k T_nz‖ ≤ (15 * log (q / 2 : ℝ) / P) * (T_nz.card : ℝ) + ((15 * log (q / 2
      : ℝ) / P) + 1) * ((R : ℝ) * V) := by
      have htri : ‖fSum q k T_nz‖ ≤ ‖fSum q k T_full‖ + ‖fSum q k T_full - fSum q k T_nz‖ :=
        (by simpa using norm_sub_le (fSum q k T_full) (fSum q k T_full - fSum q k T_nz)); rw
        [hcard_rel] at hfull_k; linarith
    have hRV_le : (R : ℝ) * V ≤ (2 / (P - 2)) * (T_nz.card : ℝ) :=
      (by rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith); have hlq2_lt : log (q / 2 :
      ℝ) = log q - log 2 := Real.log_div hq_pos.ne' (by norm_num); have hl2_gt :=
      Real.log_two_gt_d9; have hcoef_lt2 : (15 * log (q / 2 : ℝ) / P) + 1 ≤ 2 :=
      (by rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith)]; linarith)
    have h1 := (mul_le_mul_of_nonneg_right hcoef_lt2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left hRV_le (by norm_num)); have h2 : 4 / (P - 2) ≤ 15 * log 2 / P :=
      (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith); have herr : ((15 * log (q /
      2 : ℝ) / P) + 1) * ((R : ℝ) * V) ≤ (15 * log 2 / P) * (T_nz.card : ℝ) := h1.trans ((show 2 *
      ((2 / (P - 2)) * (T_nz.card : ℝ)) = (4 / (P - 2)) * (T_nz.card : ℝ) by ring).trans_le
      (mul_le_mul_of_nonneg_right h2 (by positivity))); linarith [show (15 * log (q / 2 : ℝ) / P +
      15 * log 2 / P) * (T_nz.card : ℝ) = (15 * log q / P) * (T_nz.card : ℝ) by rw [hlq2_lt]; ring]

/-- Concrete instance of the symmetric nonzero residue iteration at $P = 250, q = 257, R = 3$. -/
theorem thinFourierIteration_witness : multisetFourierBias 257 (iteratedResidueMultiset 257 3 250
    fun p ↦ (symmIntervalNonzero p).val) ≤ 15 * log 257 / 250 := by
  refine multisetFourierBias_symmInterval_fifteen_le (P := 250) (q := 257) (R := 3) le_rfl
    (by norm_num) (by norm_num) (by decide) ?_
  rw [show 2 * ((257 : ℕ) : ℝ) = 514 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num]; have hl514 :
    (6 : ℝ) ≤ log 514 :=
    (by simpa using log_lb (a := 6) (b := 1) (x := 514) (by decide) (by norm_num) (by norm_num));
    have hdiv : (26 / 100 : ℝ) * 250 / log 514 ≤ 65 / 6 := (div_le_div_of_nonneg_left
    (show (0 : ℝ) ≤ (26 / 100) * 250 by norm_num) (by norm_num) hl514).trans_eq (by norm_num); have
    hl71 : log (71 / 6 : ℝ) ≤ 4 :=
    (by simpa using log_ub (a := 4) (b := 1) (x := 71 / 6) (by decide) (by norm_num) (by norm_num));
    have hlog_ub : log (1 + (26 / 100 : ℝ) * 250 / log 514) ≤ 4 := (Real.log_le_log (by positivity)
    (by linarith)).trans hl71; linarith
end FlatExponentialSum
