module

public import PaperLib.Data.Int.CoveringSystem
public import PaperLib.NumberTheory.Divisor.CompositeSequence.ModularPeriod
public import PaperLib.NumberTheory.ExplicitPrimeBounds.Pocklington
public import PaperLib.NumberTheory.Divisor.CompositeSequence.SierpinskiRiesel

/-!
# Exponential Covering Systems and Compositeness Certificates

This module bridges finite covering systems on `Fin M` to global covering systems of `ℤ`,
develops the core divisibility lemma for arithmetic progressions of exponential sequences
`(A * m + B) * b ^ k + c`, provides a kernel-fast decidable exponential covering table checker
`PaperLib.Nat.checkExpCoverTable` pairing congruence classes with `Nat.PocklingtonCert` primality
certificates and `PaperLib.Nat.fastPowMod` modular arithmetic, and proves soundness theorems
yielding compositeness in `ℤ` and `ℕ` as well as direct bridges to
`PaperLib.Nat.IsSierpinskiNumber` and `PaperLib.Nat.IsRieselNumber`.

## Main declarations

- `PaperLib.Int.CongruenceClass.coversAllInt_of_coversAllFin`,
  `PaperLib.Int.CongruenceClass.coversAllInt_iff_coversAllFin`,
  `PaperLib.Int.CongruenceClass.isCoveringSystem_of_coversAllFin`: finite-to-global covering system
  bridges when `0 < M` and every modulus divides `M`.
- `PaperLib.Int.CongruenceClass.checkCoversLinear`,
  `PaperLib.Int.CongruenceClass.checkCoversRange`,
  `PaperLib.Int.CongruenceClass.checkCoversAllFin`,
  `PaperLib.Int.CongruenceClass.checkCoversAllFin_eq_true_iff`,
  `PaperLib.Int.CongruenceClass.coversAllFin_of_checkCoversAllFin`,
  `PaperLib.Int.CongruenceClass.coversAllInt_of_checkCoversAllFin`,
  `PaperLib.Int.CongruenceClass.isCoveringSystem_of_checkCoversAllFin`: kernel-fast boolean checker
  for `CoversAllFin S M` and its soundness theorems.
- `PaperLib.Int.dvd_mul_pow_add_of_modEq`: fundamental covering divisibility criterion showing
  `(p : ℤ) ∣ (A * m + B) * (b : ℤ) ^ k + c` from `b ^ modb ≡ 1 [MOD p]`,
  `(p : ℤ) ∣ β * (b : ℤ) ^ a + c`, `(p : ℤ) ∣ A`, `(p : ℤ) ∣ B - β`, and `k ≡ a [ZMOD modb]`.
- `PaperLib.Nat.checkExpCoverTable`,
  `PaperLib.Nat.checkExpCoverTable_nil`,
  `PaperLib.Nat.isCoveringSystem_of_checkExpCoverTable`: decidable checker for exponential covering
  tables `(a, modb, p, β, cert)` using `PaperLib.Nat.fastPowMod` and `Nat.checkPocklingtonCert`.
- `PaperLib.Int.dvd_of_checkExpCoverTable`, `PaperLib.Nat.dvd_of_checkExpCoverTable`,
  `PaperLib.Int.isComposite_of_checkExpCoverTable`,
  `PaperLib.Int.isComposite_of_checkExpCoverTable_entry_lt`,
  `PaperLib.Nat.isComposite_add_of_checkExpCoverTable`,
  `PaperLib.Nat.isComposite_add_of_checkExpCoverTable_entry_lt`,
  `PaperLib.Nat.isComposite_sub_one_of_checkExpCoverTable`,
  `PaperLib.Nat.isComposite_sub_one_of_checkExpCoverTable_entry_lt`,
  `PaperLib.Nat.isSierpinskiNumber_of_checkExpCoverTable`,
  `PaperLib.Nat.isSierpinskiNumber_of_checkExpCoverTable_entry_lt`,
  `PaperLib.Nat.isRieselNumber_of_checkExpCoverTable`,
  `PaperLib.Nat.isRieselNumber_of_checkExpCoverTable_entry_lt`: soundness theorems for prime
  divisibility, compositeness in `ℤ` and `ℕ`, and Sierpiński / Riesel numbers.
- Positive and negative witnesses including `PaperLib.Nat.isSierpinskiNumber_78557` and sharpness
  counterexamples (`PaperLib.Nat.expCover_value_eq_prime_sharp`,
  `PaperLib.Nat.expCover_missing_class_sharp`).
-/

public section

open Int (CongruenceClass)
open Int.CongruenceClass (CoversAllFin CoversAllInt IsCoveringSystem
  coversAllInt_iff covers_emod_toNat_iff coversAllFin_of_coversAllInt covers_iff
  coversAllFin_iff parityCoveringSystem not_coversAllFin_zero_two)
open Nat (PocklingtonCert checkPocklingtonCert prime_of_checkPocklingtonCert)

namespace PaperLib

namespace Int

namespace CongruenceClass

/-! ### 1. Finite-to-Global Covering System Bridges -/

/-- If `0 < M`, every congruence class in `S` has modulus dividing `M`, and `S` covers all of
`Fin M`, then `S` covers all integers `ℤ`. -/
theorem coversAllInt_of_coversAllFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : CoversAllFin S M) :
    CoversAllInt S := by
  rw [coversAllInt_iff]
  intro z
  have hM0 : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  have hx : (z % (M : ℤ)).toNat < M :=
    (Int.toNat_lt (Int.emod_nonneg z hM0.ne')).mpr (Int.emod_lt_of_pos z hM0)
  obtain ⟨i, hi⟩ := h ⟨(z % (M : ℤ)).toNat, hx⟩
  exact ⟨i, (covers_emod_toNat_iff hM (hdvd _ (S.get_mem i)) z).mp hi⟩

/-- Equivalence between `CoversAllInt S` and `CoversAllFin S M` whenever `0 < M` and every
modulus in `S` divides `M`. -/
theorem coversAllInt_iff_coversAllFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) :
    CoversAllInt S ↔ CoversAllFin S M :=
  ⟨coversAllFin_of_coversAllInt, coversAllInt_of_coversAllFin hM hdvd⟩

/-- If `0 < M`, every modulus in `S` divides `M` (which guarantees positive moduli), and `S` covers
all of `Fin M`, then `S` is a covering system of `ℤ`. -/
theorem isCoveringSystem_of_coversAllFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : CoversAllFin S M) :
    IsCoveringSystem S :=
  ⟨fun c hc ↦ Nat.pos_of_dvd_of_pos (hdvd c hc) hM, coversAllInt_of_coversAllFin hM hdvd h⟩

/-- Structurally recursive linear fallback verifying that every `x ∈ [lo, lo + len)` is covered by
at least one congruence class in `S`. -/
@[expose] def checkCoversLinear (S : List CongruenceClass) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    S.any (fun c ↦ ((lo : ℤ) - c.residue) % (c.modulus : ℤ) == 0) &&
      checkCoversLinear S (lo + 1) len

/-- `checkCoversLinear` on an empty interval `[lo, lo + 0)` returns `true`. -/
@[simp, grind =]
theorem checkCoversLinear_zero (S : List CongruenceClass) (lo : ℕ) :
    checkCoversLinear S lo 0 = true :=
  rfl

/-- Fuel-bounded divide-and-conquer range checker verifying that every `x ∈ [lo, lo + len)` is
covered by at least one congruence class in `S`, using `O(log len)` recursion depth when `fuel`
suffices and falling back to `checkCoversLinear` at `fuel = 0`. -/
@[expose] def checkCoversRange (S : List CongruenceClass) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => checkCoversLinear S lo len
  | fuel + 1, lo, len =>
    if len ≤ 1 then
      if len = 0 then true
      else S.any (fun c ↦ ((lo : ℤ) - c.residue) % (c.modulus : ℤ) == 0)
    else
      let half := len / 2
      checkCoversRange S fuel lo half &&
        checkCoversRange S fuel (lo + half) (len - half)

/-- `checkCoversRange` on an empty interval `[lo, lo + 0)` always returns `true`. -/
@[simp, grind =]
theorem checkCoversRange_zero_len (S : List CongruenceClass) (fuel lo : ℕ) :
    checkCoversRange S fuel lo 0 = true := by
  cases fuel <;> simp [checkCoversRange]

/-- Kernel-fast boolean checker verifying that every `x < M` is covered by at least one
congruence class `c ∈ S` via `((x : ℤ) - c.residue) % c.modulus == 0` in `O(log M)` recursion
depth (for `M < 2 ^ 32`, falling back to `M` fuel above `2 ^ 32`). -/
@[expose] def checkCoversAllFin (S : List CongruenceClass) (M : ℕ) : Bool :=
  if M < 4294967296 then checkCoversRange S 32 0 M
  else checkCoversRange S M 0 M

/-- Base-case evaluation of `PaperLib.Int.CongruenceClass.checkCoversAllFin` at `M = 0`. -/
@[simp, grind =]
theorem checkCoversAllFin_zero (S : List CongruenceClass) :
    checkCoversAllFin S 0 = true :=
  rfl

/-- Remainder characterization of `Int.CongruenceClass.Covers` on natural numbers, valid for all
moduli (including `0`). -/
theorem covers_natCast_iff_sub_emod_eq_zero (c : CongruenceClass) (x : ℕ) :
    c.Covers (x : ℤ) ↔ ((x : ℤ) - c.residue) % (c.modulus : ℤ) = 0 := by
  rw [covers_iff, Int.modEq_iff_dvd, dvd_sub_comm, Int.dvd_iff_emod_eq_zero]

private lemma checkCoversLinear_eq_true_iff {S : List CongruenceClass} :
    ∀ lo len : ℕ,
      checkCoversLinear S lo len = true ↔
        ∀ x : ℕ, lo ≤ x → x < lo + len →
          ∃ c ∈ S, ((x : ℤ) - c.residue) % (c.modulus : ℤ) = 0 := by
  intro lo len
  induction len generalizing lo with
  | zero =>
    simp only [checkCoversLinear_zero, Nat.add_zero]
    exact ⟨fun _ x h1 h2 ↦ by omega, fun _ ↦ trivial⟩
  | succ k ih =>
    simp only [checkCoversLinear, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, ih (lo + 1)]
    constructor
    · rintro ⟨h0, hk⟩ x hlo hhi
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact h0
      · exact hk x (by omega) (by omega)
    · intro h
      exact ⟨h lo le_rfl (by omega), fun x h1 h2 ↦ h x (by omega) (by omega)⟩

private lemma checkCoversRange_eq_true_iff {S : List CongruenceClass} :
    ∀ fuel lo len : ℕ,
      checkCoversRange S fuel lo len = true ↔
        ∀ x : ℕ, lo ≤ x → x < lo + len →
          ∃ c ∈ S, ((x : ℤ) - c.residue) % (c.modulus : ℤ) = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len
    exact checkCoversLinear_eq_true_iff lo len
  | succ fuel ih =>
    intro lo len
    rw [checkCoversRange]
    split_ifs with h1 h0
    · subst h0
      simp only [Nat.add_zero]
      exact ⟨fun _ x h1 h2 ↦ by omega, fun _ ↦ trivial⟩
    · have hlen1 : len = 1 := by omega
      subst hlen1
      simp only [List.any_eq_true, beq_iff_eq]
      constructor
      · intro h x hlo hhi
        have hx : x = lo := by omega
        subst hx
        exact h
      · intro h
        exact h lo le_rfl (by omega)
    · simp only [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hl, hr⟩ x hlo hhi
        by_cases hlt : x < lo + len / 2
        · exact hl x hlo hlt
        · exact hr x (by omega) (by omega)
      · intro h
        exact ⟨fun x hx1 hx2 ↦ h x hx1 (by omega), fun x hx1 hx2 ↦ h x (by omega) (by omega)⟩

private lemma checkCoversAllFin_eq_true_iff_forall {S : List CongruenceClass} {M : ℕ} :
    checkCoversAllFin S M = true ↔
      ∀ x : ℕ, x < M → ∃ c ∈ S, ((x : ℤ) - c.residue) % (c.modulus : ℤ) = 0 := by
  rw [checkCoversAllFin]
  split_ifs
  · simpa using checkCoversRange_eq_true_iff (S := S) 32 0 M
  · simpa using checkCoversRange_eq_true_iff (S := S) M 0 M

/-- Exact equivalence between `checkCoversAllFin S M = true` and `CoversAllFin S M`. -/
theorem checkCoversAllFin_eq_true_iff (S : List CongruenceClass) (M : ℕ) :
    checkCoversAllFin S M = true ↔ CoversAllFin S M := by
  rw [checkCoversAllFin_eq_true_iff_forall, coversAllFin_iff]
  constructor
  · intro h ⟨x, hx⟩
    obtain ⟨c, hc, hrem⟩ := h x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨i, (covers_natCast_iff_sub_emod_eq_zero (S.get i) x).mpr hrem⟩
  · intro h x hx
    obtain ⟨i, hi⟩ := h ⟨x, hx⟩
    exact ⟨S.get i, S.get_mem i, (covers_natCast_iff_sub_emod_eq_zero (S.get i) x).mp hi⟩

/-- Soundness of `PaperLib.Int.CongruenceClass.checkCoversAllFin` for `CoversAllFin S M`. -/
theorem coversAllFin_of_checkCoversAllFin {S : List CongruenceClass} {M : ℕ}
    (h : checkCoversAllFin S M = true) : CoversAllFin S M :=
  (checkCoversAllFin_eq_true_iff S M).mp h

/-- Soundness of `PaperLib.Int.CongruenceClass.checkCoversAllFin` for `CoversAllInt S` when
`0 < M` and every modulus divides `M`. -/
theorem coversAllInt_of_checkCoversAllFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : checkCoversAllFin S M = true) :
    CoversAllInt S :=
  coversAllInt_of_coversAllFin hM hdvd (coversAllFin_of_checkCoversAllFin h)

/-- Soundness of `PaperLib.Int.CongruenceClass.checkCoversAllFin` for `IsCoveringSystem S` when
`0 < M` and every modulus divides `M`. -/
theorem isCoveringSystem_of_checkCoversAllFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : checkCoversAllFin S M = true) :
    IsCoveringSystem S :=
  isCoveringSystem_of_coversAllFin hM hdvd (coversAllFin_of_checkCoversAllFin h)

end CongruenceClass

/-! ### 2. Exponential Covering Divisibility -/

/-- Fundamental covering divisibility lemma: if `a < modb`, `b ^ modb ≡ 1 [MOD p]`,
`(p : ℤ) ∣ β * (b : ℤ) ^ a + c`, `(p : ℤ) ∣ A`, `(p : ℤ) ∣ B - β`, and
`(k : ℤ) ≡ (a : ℤ) [ZMOD (modb : ℤ)]`, then `(p : ℤ) ∣ (A * m + B) * (b : ℤ) ^ k + c`. -/
theorem dvd_mul_pow_add_of_modEq {b p a modb : ℕ} {c B β A m : ℤ} {k : ℕ}
    (ha : a < modb) (hb : b ^ modb ≡ 1 [MOD p])
    (hc : (p : ℤ) ∣ β * (b : ℤ) ^ a + c) (hA : (p : ℤ) ∣ A) (hB : (p : ℤ) ∣ B - β)
    (hk : (k : ℤ) ≡ (a : ℤ) [ZMOD (modb : ℤ)]) :
    (p : ℤ) ∣ (A * m + B) * (b : ℤ) ^ k + c := by
  have hk_nat : k ≡ a [MOD modb] := Int.natCast_modEq_iff.mp hk
  have hk_mod : k % modb = a := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hk_nat
  have hk_eq : k = a + modb * (k / modb) := by
    have hdiv := Nat.div_add_mod k modb
    omega
  have hpow_mod : (b : ℤ) ^ modb ≡ 1 [ZMOD (p : ℤ)] := by
    exact_mod_cast hb
  have hpow_k : (b : ℤ) ^ k ≡ (b : ℤ) ^ a [ZMOD (p : ℤ)] := by
    rw [hk_eq, pow_add, pow_mul]
    simpa using Int.ModEq.mul_left ((b : ℤ) ^ a) (Int.ModEq.pow (k / modb) hpow_mod)
  have hA0 : A ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hA
  have hBβ : B ≡ β [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd.mpr hB).symm
  have hAB : A * m + B ≡ β [ZMOD (p : ℤ)] := by
    simpa using (hA0.mul_right m).add hBβ
  have hmul : (A * m + B) * (b : ℤ) ^ k + c ≡ β * (b : ℤ) ^ a + c [ZMOD (p : ℤ)] :=
    (hAB.mul hpow_k).add_right c
  have hc0 : β * (b : ℤ) ^ a + c ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hc
  exact Int.modEq_zero_iff_dvd.mp (hmul.trans hc0)

end Int

namespace Nat

/-! ### 3. Exponential Covering Tables and Soundness Theorems -/

/-- Kernel-fast boolean checker for an exponential covering table
`entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)` with entries `(a, modb, p, β, cert)` for the
family `(A * m + B) * b ^ k + c`. Verifies `0 < M`, and for each entry `0 < modb`, `a < modb`,
`modb ∣ M`, `cert` certifies `p.Prime`, `b ^ modb ≡ 1 [MOD p]` via `PaperLib.Nat.fastPowMod`,
and `β * b ^ a + c ≡ 0 [ZMOD p]` via `PaperLib.Nat.fastPowMod`, together with `checkCoversAllFin`
over `Fin M`. -/
@[expose] def checkExpCoverTable (b : ℕ) (c : ℤ) (M : ℕ)
    (entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)) : Bool :=
  decide (0 < M) &&
    entries.all (fun (a, modb, p, β, cert) ↦
      decide (0 < modb) && decide (a < modb) &&
        (M % modb == 0) &&
        (cert.target == p) && checkPocklingtonCert cert &&
        (fastPowMod b modb p == 1) &&
        ((((β % p : ℕ) : ℤ) * ((fastPowMod b a p : ℕ) : ℤ) + c) % (p : ℤ) == 0)) &&
    PaperLib.Int.CongruenceClass.checkCoversAllFin
      (entries.map fun (a, modb, _, _, _) ↦ ⟨(a : ℤ), modb⟩) M

/-- An empty exponential covering table always fails `PaperLib.Nat.checkExpCoverTable`. -/
@[simp, grind =]
theorem checkExpCoverTable_nil (b : ℕ) (c : ℤ) (M : ℕ) :
    checkExpCoverTable b c M [] = false := by
  rw [checkExpCoverTable]
  rcases M with _ | k
  · simp
  · have hcov : PaperLib.Int.CongruenceClass.checkCoversAllFin [] (k + 1) = false := by
      rw [Bool.eq_false_iff]
      intro h
      have hf :=
        PaperLib.Int.CongruenceClass.coversAllFin_of_checkCoversAllFin h ⟨0, _root_.Nat.succ_pos k⟩
      obtain ⟨i, -⟩ := hf
      exact Fin.elim0 i
    simp [hcov]

private lemma checkExpCoverTable_global {b : ℕ} {c : ℤ} {M : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b c M entries = true) :
    0 < M ∧
      (∀ e ∈ entries,
        0 < e.2.1 ∧ e.1 < e.2.1 ∧ e.2.1 ∣ M ∧ e.2.2.1.Prime ∧
          b ^ e.2.1 ≡ 1 [MOD e.2.2.1] ∧
          (e.2.2.1 : ℤ) ∣ (e.2.2.2.1 : ℤ) * (b : ℤ) ^ e.1 + c) ∧
      CoversAllInt (entries.map fun (a, modb, _, _, _) ↦ ⟨(a : ℤ), modb⟩) := by
  rw [checkExpCoverTable, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hM, hent⟩, hcov⟩
  have hent_sound : ∀ e ∈ entries,
      0 < e.2.1 ∧ e.1 < e.2.1 ∧ e.2.1 ∣ M ∧ e.2.2.1.Prime ∧
        b ^ e.2.1 ≡ 1 [MOD e.2.2.1] ∧
        (e.2.2.1 : ℤ) ∣ (e.2.2.2.1 : ℤ) * (b : ℤ) ^ e.1 + c := by
    rintro ⟨a, modb, p, β, cert⟩ he
    have hrow := hent (a, modb, p, β, cert) he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨⟨⟨⟨⟨hmodb, ha⟩, hMdvd⟩, htarget⟩, hcert⟩, hpow1⟩, hrem0⟩
    have hp_prime : p.Prime := by
      have hp' := prime_of_checkPocklingtonCert hcert
      rwa [htarget] at hp'
    have hb_mod : b ^ modb ≡ 1 [MOD p] := by
      rw [fastPowMod_eq_pow_mod] at hpow1
      change b ^ modb % p = 1 % p
      rw [hpow1, _root_.Nat.mod_eq_of_lt hp_prime.one_lt]
    have hc_dvd : (p : ℤ) ∣ (β : ℤ) * (b : ℤ) ^ a + c := by
      rw [fastPowMod_eq_pow_mod] at hrem0
      have hdvd_rem : (p : ℤ) ∣ ((β % p : ℕ) : ℤ) * ((b ^ a % p : ℕ) : ℤ) + c :=
        _root_.Int.dvd_of_emod_eq_zero hrem0
      have hβ_mod : ((β % p : ℕ) : ℤ) ≡ (β : ℤ) [ZMOD (p : ℤ)] := by
        rw [_root_.Int.natCast_emod]
        exact _root_.Int.mod_modEq (β : ℤ) (p : ℤ)
      have hba_mod : ((b ^ a % p : ℕ) : ℤ) ≡ (b : ℤ) ^ a [ZMOD (p : ℤ)] := by
        rw [_root_.Int.natCast_emod, _root_.Nat.cast_pow]
        exact _root_.Int.mod_modEq ((b : ℤ) ^ a) (p : ℤ)
      have hcongr :
          ((β % p : ℕ) : ℤ) * ((b ^ a % p : ℕ) : ℤ) + c ≡
            (β : ℤ) * (b : ℤ) ^ a + c [ZMOD (p : ℤ)] :=
        (hβ_mod.mul hba_mod).add_right c
      exact _root_.Int.modEq_zero_iff_dvd.mp
        (hcongr.symm.trans (_root_.Int.modEq_zero_iff_dvd.mpr hdvd_rem))
    exact ⟨hmodb, ha, _root_.Nat.dvd_of_mod_eq_zero hMdvd, hp_prime, hb_mod, hc_dvd⟩
  have hdvd_map :
      ∀ c' ∈ entries.map (fun (a, modb, _, _, _) ↦ (⟨(a : ℤ), modb⟩ : CongruenceClass)),
        c'.modulus ∣ M := by
    intro c' hc'
    rw [List.mem_map] at hc'
    rcases hc' with ⟨⟨a, modb, p, β, cert⟩, he, rfl⟩
    exact (hent_sound (a, modb, p, β, cert) he).2.2.1
  exact ⟨hM, hent_sound,
    PaperLib.Int.CongruenceClass.coversAllInt_of_checkCoversAllFin hM hdvd_map hcov⟩

/-- The congruence classes `(a, modb)` of an accepted `PaperLib.Nat.checkExpCoverTable` form a
covering system of `ℤ`. -/
theorem isCoveringSystem_of_checkExpCoverTable {b : ℕ} {c : ℤ} {M : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b c M entries = true) :
    IsCoveringSystem (entries.map fun (a, modb, _, _, _) ↦ ⟨(a : ℤ), modb⟩) := by
  obtain ⟨-, hent, hcov⟩ := checkExpCoverTable_global hchk
  refine ⟨fun c' hc' ↦ ?_, hcov⟩
  rw [List.mem_map] at hc'
  rcases hc' with ⟨⟨a, modb, p, β, cert⟩, he, rfl⟩
  exact (hent (a, modb, p, β, cert) he).1

private lemma dvd_and_modEq_of_checkExpCoverTable {b : ℕ} {c : ℤ} {M : ℕ} {A B : ℤ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b c M entries = true)
    (hAB : ∀ e ∈ entries, (e.2.2.1 : ℤ) ∣ A ∧ (e.2.2.1 : ℤ) ∣ B - (e.2.2.2.1 : ℤ))
    (m : ℤ) (k : ℕ) :
    ∃ e ∈ entries, e.2.2.1.Prime ∧ e.1 ≤ k ∧
      (e.2.2.1 : ℤ) ∣ (A * m + B) * (b : ℤ) ^ k + c := by
  obtain ⟨-, hent, hcov⟩ := checkExpCoverTable_global hchk
  let S : List CongruenceClass :=
    entries.map fun (a, modb, _, _, _) ↦ ⟨(a : ℤ), modb⟩
  have hcov' : CoversAllInt S := hcov
  rw [coversAllInt_iff] at hcov'
  obtain ⟨i, hi⟩ := hcov' (k : ℤ)
  have hi_lt : i.1 < entries.length := by simpa [S] using i.2
  set e := entries[i.1]'hi_lt
  have he_mem : e ∈ entries := List.getElem_mem hi_lt
  have hS_get : S.get i = ⟨(e.1 : ℤ), e.2.1⟩ := by
    simp [S, e]
  rw [hS_get, covers_iff] at hi
  obtain ⟨-, ha, -, hp_prime, hb_mod, hc_dvd⟩ := hent e he_mem
  obtain ⟨hA_dvd, hB_dvd⟩ := hAB e he_mem
  have ha_le_k : e.1 ≤ k := by
    have hk_nat : k ≡ e.1 [MOD e.2.1] := _root_.Int.natCast_modEq_iff.mp hi
    have hk_mod : k % e.2.1 = e.1 := by
      simpa [_root_.Nat.ModEq, _root_.Nat.mod_eq_of_lt ha] using hk_nat
    have hdiv := _root_.Nat.div_add_mod k e.2.1
    omega
  exact ⟨e, he_mem, hp_prime, ha_le_k,
    PaperLib.Int.dvd_mul_pow_add_of_modEq ha hb_mod hc_dvd hA_dvd hB_dvd hi⟩

/-- Soundness of `PaperLib.Nat.checkExpCoverTable` over `ℕ`: if `hAB` holds for `A, B : ℕ`, then
for every `m, k : ℕ`, there exists an entry `e ∈ entries` with `e.2.2.1.Prime`, `e.1 ≤ k`, and
`(e.2.2.1 : ℤ) ∣ ((A : ℤ) * m + B) * (b : ℤ) ^ k + c`. -/
theorem dvd_of_checkExpCoverTable {b : ℕ} {c : ℤ} {M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b c M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (m k : ℕ) :
    ∃ e ∈ entries, e.2.2.1.Prime ∧ e.1 ≤ k ∧
      (e.2.2.1 : ℤ) ∣ ((A : ℤ) * m + B) * (b : ℤ) ^ k + c := by
  have hAB_int :
      ∀ e ∈ entries, (e.2.2.1 : ℤ) ∣ (A : ℤ) ∧ (e.2.2.1 : ℤ) ∣ (B : ℤ) - (e.2.2.2.1 : ℤ) := by
    intro e he
    obtain ⟨hA, hB⟩ := hAB e he
    refine ⟨_root_.Int.natCast_dvd_natCast.mpr hA, ?_⟩
    have hmod_int : (B : ℤ) ≡ (e.2.2.2.1 : ℤ) [ZMOD (e.2.2.1 : ℤ)] :=
      _root_.Int.natCast_modEq_iff.mpr hB
    exact dvd_sub_comm.mp (_root_.Int.modEq_iff_dvd.mp hmod_int)
  exact dvd_and_modEq_of_checkExpCoverTable hchk hAB_int (m : ℤ) k

end Nat

namespace Int

/-- Soundness of `PaperLib.Nat.checkExpCoverTable` over `ℤ`: for arbitrary `A B m : ℤ` and `k : ℕ`,
if every entry's prime divides `A` and `B - β`, then some entry `e ∈ entries` satisfies
`e.2.2.1.Prime`, `e.1 ≤ k`, and `(e.2.2.1 : ℤ) ∣ (A * m + B) * (b : ℤ) ^ k + c`. -/
theorem dvd_of_checkExpCoverTable {b : ℕ} {c : ℤ} {M : ℕ} {A B : ℤ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : PaperLib.Nat.checkExpCoverTable b c M entries = true)
    (hAB : ∀ e ∈ entries, (e.2.2.1 : ℤ) ∣ A ∧ (e.2.2.1 : ℤ) ∣ B - (e.2.2.2.1 : ℤ))
    (m : ℤ) (k : ℕ) :
    ∃ e ∈ entries, e.2.2.1.Prime ∧ e.1 ≤ k ∧
      (e.2.2.1 : ℤ) ∣ (A * m + B) * (b : ℤ) ^ k + c :=
  PaperLib.Nat.dvd_and_modEq_of_checkExpCoverTable hchk hAB m k

private lemma hAB_nat_to_int {A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1) :
    ∀ e ∈ entries, (e.2.2.1 : ℤ) ∣ (A : ℤ) ∧ (e.2.2.1 : ℤ) ∣ (B : ℤ) - (e.2.2.2.1 : ℤ) := by
  intro e he
  obtain ⟨hA, hB⟩ := hAB e he
  refine ⟨_root_.Int.natCast_dvd_natCast.mpr hA, ?_⟩
  exact dvd_sub_comm.mp (_root_.Int.modEq_iff_dvd.mp (_root_.Int.natCast_modEq_iff.mpr hB))

private lemma mul_pow_add_mono {b A B m k₀ k : ℕ} {c : ℤ} (hb : 1 ≤ b) (hk : k₀ ≤ k) :
    (B : ℤ) * (b : ℤ) ^ k₀ + c ≤ ((A : ℤ) * m + B) * (b : ℤ) ^ k + c := by
  have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hpow_le : (b : ℤ) ^ k₀ ≤ (b : ℤ) ^ k :=
    pow_le_pow_right₀ hb1 hk
  have hpow_nonneg : (0 : ℤ) ≤ (b : ℤ) ^ k₀ := by positivity
  have hcoeff_le : (B : ℤ) ≤ (A : ℤ) * m + B := by
    have hAm : (0 : ℤ) ≤ (A : ℤ) * m := by positivity
    linarith
  have hmul1 : (B : ℤ) * (b : ℤ) ^ k₀ ≤ ((A : ℤ) * m + B) * (b : ℤ) ^ k₀ :=
    mul_le_mul_of_nonneg_right hcoeff_le hpow_nonneg
  have hmul2 : ((A : ℤ) * m + B) * (b : ℤ) ^ k₀ ≤ ((A : ℤ) * m + B) * (b : ℤ) ^ k := by
    have hcoeff_nn : (0 : ℤ) ≤ (A : ℤ) * m + B := by positivity
    exact mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
  linarith

/-- Integer compositeness soundness of `PaperLib.Nat.checkExpCoverTable` above threshold exponent
`k₀`: if `1 ≤ b` and `(e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ k₀ + c` for every entry `e ∈ entries`,
then `((A : ℤ) * m + B) * (b : ℤ) ^ k + c` is composite in `ℤ` for all `m : ℕ` and `k ≥ k₀`. -/
theorem isComposite_of_checkExpCoverTable {b : ℕ} {c : ℤ} {M A B k₀ : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : PaperLib.Nat.checkExpCoverTable b c M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hb : 1 ≤ b)
    (hlt : ∀ e ∈ entries, (e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ k₀ + c)
    {m k : ℕ} (hk : k₀ ≤ k) :
    IsComposite (((A : ℤ) * m + B) * (b : ℤ) ^ k + c) := by
  obtain ⟨e, he, hp, -, hdvd⟩ := PaperLib.Nat.dvd_of_checkExpCoverTable hchk hAB m k
  have hlt_e : (e.2.2.1 : ℤ) < ((A : ℤ) * m + B) * (b : ℤ) ^ k + c :=
    lt_of_lt_of_le (hlt e he) (mul_pow_add_mono hb hk)
  exact isComposite_of_natPrime_dvd_of_lt hp hlt_e hdvd

/-- Entry-wise integer compositeness soundness of `PaperLib.Nat.checkExpCoverTable` for all
`k : ℕ`: if `1 ≤ b` and `(e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ e.1 + c` for every entry
`e ∈ entries`, then `((A : ℤ) * m + B) * (b : ℤ) ^ k + c` is composite in `ℤ` for all
`m, k : ℕ`. -/
theorem isComposite_of_checkExpCoverTable_entry_lt {b : ℕ} {c : ℤ} {M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : PaperLib.Nat.checkExpCoverTable b c M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hb : 1 ≤ b)
    (hlt : ∀ e ∈ entries, (e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ e.1 + c)
    (m k : ℕ) :
    IsComposite (((A : ℤ) * m + B) * (b : ℤ) ^ k + c) := by
  obtain ⟨e, he, hp, ha_le, hdvd⟩ :=
    PaperLib.Nat.dvd_and_modEq_of_checkExpCoverTable hchk (hAB_nat_to_int hAB) (m : ℤ) k
  have hlt_e : (e.2.2.1 : ℤ) < ((A : ℤ) * m + B) * (b : ℤ) ^ k + c :=
    lt_of_lt_of_le (hlt e he) (mul_pow_add_mono hb ha_le)
  exact isComposite_of_natPrime_dvd_of_lt hp hlt_e hdvd

end Int

namespace Nat

/-- Natural-number compositeness soundness for `(A * m + B) * b ^ k + c` (`c : ℕ`) above threshold
exponent `k₀`. -/
theorem isComposite_add_of_checkExpCoverTable {b c M A B k₀ : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b (c : ℤ) M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hb : 1 ≤ b)
    (hlt : ∀ e ∈ entries, e.2.2.1 < B * b ^ k₀ + c)
    {m k : ℕ} (hk : k₀ ≤ k) :
    IsComposite ((A * m + B) * b ^ k + c) := by
  rw [← PaperLib.Int.isComposite_natCast_iff]
  have hlt_int : ∀ e ∈ entries, (e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ k₀ + (c : ℤ) := by
    intro e he
    exact_mod_cast hlt e he
  simpa [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_pow] using
    PaperLib.Int.isComposite_of_checkExpCoverTable hchk hAB hb hlt_int hk

/-- Entry-wise natural-number compositeness soundness for `(A * m + B) * b ^ k + c` (`c : ℕ`)
for all `k : ℕ`. -/
theorem isComposite_add_of_checkExpCoverTable_entry_lt {b c M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b (c : ℤ) M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hb : 1 ≤ b)
    (hlt : ∀ e ∈ entries, e.2.2.1 < B * b ^ e.1 + c)
    (m k : ℕ) :
    IsComposite ((A * m + B) * b ^ k + c) := by
  rw [← PaperLib.Int.isComposite_natCast_iff]
  have hlt_int : ∀ e ∈ entries, (e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ e.1 + (c : ℤ) := by
    intro e he
    exact_mod_cast hlt e he
  simpa [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_pow] using
    PaperLib.Int.isComposite_of_checkExpCoverTable_entry_lt hchk hAB hb hlt_int m k

/-- Natural-number compositeness soundness for `(A * m + B) * b ^ k - 1` above threshold exponent
`k₀`, assuming `1 ≤ b` and `1 ≤ B` so subtraction in `ℕ` does not truncate. -/
theorem isComposite_sub_one_of_checkExpCoverTable {b M A B k₀ : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b (-1) M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hlt : ∀ e ∈ entries, e.2.2.1 + 1 < B * b ^ k₀)
    {m k : ℕ} (hk : k₀ ≤ k) :
    IsComposite ((A * m + B) * b ^ k - 1) := by
  have hge1 : 1 ≤ (A * m + B) * b ^ k :=
    _root_.Nat.mul_pos (by omega) (_root_.Nat.pow_pos (by omega))
  rw [← PaperLib.Int.isComposite_natCast_iff, _root_.Nat.cast_sub hge1]
  have hlt_int : ∀ e ∈ entries, (e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ k₀ + (-1) := by
    intro e he
    have hnat : (e.2.2.1 : ℤ) + 1 < (B : ℤ) * (b : ℤ) ^ k₀ := by
      exact_mod_cast hlt e he
    linarith
  simpa [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_pow, sub_eq_add_neg] using
    PaperLib.Int.isComposite_of_checkExpCoverTable hchk hAB hb hlt_int hk

/-- Entry-wise natural-number compositeness soundness for `(A * m + B) * b ^ k - 1` for all
`k : ℕ`, assuming `1 ≤ b` and `1 ≤ B`. -/
theorem isComposite_sub_one_of_checkExpCoverTable_entry_lt {b M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable b (-1) M entries = true)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hlt : ∀ e ∈ entries, e.2.2.1 + 1 < B * b ^ e.1)
    (m k : ℕ) :
    IsComposite ((A * m + B) * b ^ k - 1) := by
  have hge1 : 1 ≤ (A * m + B) * b ^ k :=
    _root_.Nat.mul_pos (by omega) (_root_.Nat.pow_pos (by omega))
  rw [← PaperLib.Int.isComposite_natCast_iff, _root_.Nat.cast_sub hge1]
  have hlt_int : ∀ e ∈ entries, (e.2.2.1 : ℤ) < (B : ℤ) * (b : ℤ) ^ e.1 + (-1) := by
    intro e he
    have hnat : (e.2.2.1 : ℤ) + 1 < (B : ℤ) * (b : ℤ) ^ e.1 := by
      exact_mod_cast hlt e he
    linarith
  simpa [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_pow, sub_eq_add_neg] using
    PaperLib.Int.isComposite_of_checkExpCoverTable_entry_lt hchk hAB hb hlt_int m k

private lemma odd_mul_add_of_dvd_of_mod_two {A B : ℕ}
    (hA2 : 2 ∣ A) (hB2 : B % 2 = 1) (m : ℕ) : Odd (A * m + B) := by
  rw [_root_.Nat.odd_iff]
  rcases hA2 with ⟨q, rfl⟩
  rw [_root_.Nat.mul_assoc, _root_.Nat.mul_add_mod_self_left, hB2]

/-- Direct bridge to `PaperLib.Nat.IsSierpinskiNumber` when `e.2.2.1 < B + 1` for every entry. -/
theorem isSierpinskiNumber_of_checkExpCoverTable {M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable 2 1 M entries = true)
    (hA2 : 2 ∣ A) (hB2 : B % 2 = 1)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hlt : ∀ e ∈ entries, e.2.2.1 < B + 1) (m : ℕ) :
    IsSierpinskiNumber (A * m + B) := by
  rw [isSierpinskiNumber_iff]
  refine ⟨odd_mul_add_of_dvd_of_mod_two hA2 hB2 m, fun k ↦ ?_⟩
  exact isComposite_add_of_checkExpCoverTable (k₀ := 0) hchk hAB (by decide)
    (fun e he ↦ by simpa using hlt e he) (_root_.Nat.zero_le k)

/-- Entry-wise bridge to `PaperLib.Nat.IsSierpinskiNumber` using `e.2.2.1 < B * 2 ^ e.1 + 1`. -/
theorem isSierpinskiNumber_of_checkExpCoverTable_entry_lt {M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable 2 1 M entries = true)
    (hA2 : 2 ∣ A) (hB2 : B % 2 = 1)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hlt : ∀ e ∈ entries, e.2.2.1 < B * 2 ^ e.1 + 1) (m : ℕ) :
    IsSierpinskiNumber (A * m + B) := by
  rw [isSierpinskiNumber_iff]
  refine ⟨odd_mul_add_of_dvd_of_mod_two hA2 hB2 m, fun k ↦ ?_⟩
  exact isComposite_add_of_checkExpCoverTable_entry_lt hchk hAB (by decide) hlt m k

/-- Direct bridge to `PaperLib.Nat.IsRieselNumber` when `e.2.2.1 + 1 < B` for every entry. -/
theorem isRieselNumber_of_checkExpCoverTable {M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable 2 (-1) M entries = true)
    (hA2 : 2 ∣ A) (hB2 : B % 2 = 1)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hlt : ∀ e ∈ entries, e.2.2.1 + 1 < B) (m : ℕ) :
    IsRieselNumber (A * m + B) := by
  rw [isRieselNumber_iff]
  refine ⟨odd_mul_add_of_dvd_of_mod_two hA2 hB2 m, fun k ↦ ?_⟩
  exact isComposite_sub_one_of_checkExpCoverTable (k₀ := 0) hchk hAB (by decide) (by omega)
    (fun e he ↦ by simpa using hlt e he) (_root_.Nat.zero_le k)

/-- Entry-wise bridge to `PaperLib.Nat.IsRieselNumber` using `e.2.2.1 + 1 < B * 2 ^ e.1`. -/
theorem isRieselNumber_of_checkExpCoverTable_entry_lt {M A B : ℕ}
    {entries : List (ℕ × ℕ × ℕ × ℕ × PocklingtonCert)}
    (hchk : checkExpCoverTable 2 (-1) M entries = true)
    (hA2 : 2 ∣ A) (hB2 : B % 2 = 1)
    (hAB : ∀ e ∈ entries, e.2.2.1 ∣ A ∧ B % e.2.2.1 = e.2.2.2.1 % e.2.2.1)
    (hlt : ∀ e ∈ entries, e.2.2.1 + 1 < B * 2 ^ e.1) (m : ℕ) :
    IsRieselNumber (A * m + B) := by
  rw [isRieselNumber_iff]
  refine ⟨odd_mul_add_of_dvd_of_mod_two hA2 hB2 m, fun k ↦ ?_⟩
  exact isComposite_sub_one_of_checkExpCoverTable_entry_lt hchk hAB (by decide) (by omega)
    hlt m k

end Nat

/-! ### 4. Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive finite covering check for the parity covering system `[0 (mod 2), 1 (mod 2)]`. -/
theorem Int.CongruenceClass.checkCoversAllFin_parity :
    PaperLib.Int.CongruenceClass.checkCoversAllFin parityCoveringSystem 2 = true :=
  rfl

/-- Negative finite covering check: `[0 (mod 2)]` fails `checkCoversAllFin` on `Fin 2`. -/
theorem Int.CongruenceClass.checkCoversAllFin_zero_two_false :
    PaperLib.Int.CongruenceClass.checkCoversAllFin [⟨0, 2⟩] 2 = false :=
  rfl

/-- Positive exponential covering check for `(15 * m + 11) * 4 ^ k + 1` using `M = 2` and
primes `3, 5`. -/
private theorem Nat.checkExpCoverTable_base4_witness :
    PaperLib.Nat.checkExpCoverTable 4 1 2
      [(0, 2, 3, 2, .small 3), (1, 2, 5, 1, .small 5)] = true :=
  rfl

/-- Every integer `(15 * m + 11) * 4 ^ k + 1` (`m, k : ℕ`) is composite. -/
theorem Nat.isComposite_fifteen_mul_add_eleven_pow_four (m k : ℕ) :
    PaperLib.Nat.IsComposite ((15 * m + 11) * 4 ^ k + 1) :=
  PaperLib.Nat.isComposite_add_of_checkExpCoverTable (k₀ := 0)
    Nat.checkExpCoverTable_base4_witness (by decide) (by decide) (by decide) (_root_.Nat.zero_le k)

/-- Selfridge's Sierpiński covering certifies that `78557` (and the full progression
`140100870 * m + 78557`) is a Sierpiński number. -/
theorem Nat.isSierpinskiNumber_progression_78557 (m : ℕ) :
    PaperLib.Nat.IsSierpinskiNumber (140100870 * m + 78557) :=
  PaperLib.Nat.isSierpinskiNumber_of_checkExpCoverTable (M := 36)
    (entries :=
      [ (0, 2, 3, 2, .small 3),
        (1, 4, 5, 2, .small 5),
        (1, 3, 7, 3, .small 7),
        (11, 12, 13, 11, .small 13),
        (3, 9, 73, 9, .small 73),
        (15, 18, 19, 11, .small 19),
        (27, 36, 37, 6, .small 37) ])
    rfl (by decide) (by decide) (by decide) (by decide) m

/-- Concrete base Sierpiński witness `78557`. -/
theorem Nat.isSierpinskiNumber_78557 : PaperLib.Nat.IsSierpinskiNumber (78557 : ℕ) := by
  simpa using Nat.isSierpinskiNumber_progression_78557 0

/-- Negative witness: dropping the odd congruence class makes `PaperLib.Nat.checkExpCoverTable`
reject the table because `CoversAllFin` fails. -/
theorem Nat.checkExpCoverTable_missing_class_false :
    PaperLib.Nat.checkExpCoverTable 2 1 2 [(0, 2, 3, 2, .small 3)] = false :=
  rfl

/-- Sharpness of the `e.2.2.1 < ...` inequality in
`PaperLib.Nat.isComposite_sub_one_of_checkExpCoverTable`:
the table `[(0, 2, 3, 1, .small 3), (1, 2, 5, 4, .small 5)]` passes `checkExpCoverTable 4 (-1) 2`,
and `A = 15, B = 4` satisfies the congruences, so every `(15 * m + 4) * 4 ^ k - 1` is composite
for `k ≥ 1`, yet at `m = 0, k = 0` the value `(15 * 0 + 4) * 4 ^ 0 - 1 = 3` equals the prime
divisor `p = 3` and is prime. -/
theorem Nat.expCover_value_eq_prime_sharp :
    PaperLib.Nat.checkExpCoverTable 4 (-1) 2
        [(0, 2, 3, 1, .small 3), (1, 2, 5, 4, .small 5)] = true ∧
      (∀ m k : ℕ, 1 ≤ k → PaperLib.Nat.IsComposite ((15 * m + 4) * 4 ^ k - 1)) ∧
      ((15 * 0 + 4) * 4 ^ 0 - 1).Prime := by
  have hchk :
      PaperLib.Nat.checkExpCoverTable 4 (-1) 2
          [(0, 2, 3, 1, .small 3), (1, 2, 5, 4, .small 5)] = true := rfl
  refine ⟨hchk, fun m k hk ↦ ?_, by decide⟩
  exact PaperLib.Nat.isComposite_sub_one_of_checkExpCoverTable (k₀ := 1) hchk
    (by decide) (by decide) (by decide) (by decide) hk

/-- Sharpness of `CoversAllFin` in exponential covering criteria: the singleton table
`[(0, 2, 3, 2, .small 3)]` satisfies `2 ^ 2 ≡ 1 [MOD 3]`, `(3 : ℤ) ∣ 2 * 2 ^ 0 + 1`, `3 ∣ 3`,
and `2 % 3 = 2 % 3`, yet fails to cover `k = 1`, where `(3 * 0 + 2) * 2 ^ 1 + 1 = 5` is prime. -/
theorem Nat.expCover_missing_class_sharp :
    ¬ CoversAllFin [⟨0, 2⟩] 2 ∧ ((3 * 0 + 2) * 2 ^ 1 + 1).Prime :=
  ⟨not_coversAllFin_zero_two, by decide⟩

end Witnesses

end PaperLib

