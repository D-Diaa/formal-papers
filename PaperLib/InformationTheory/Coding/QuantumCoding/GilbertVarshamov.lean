module

public import PaperLib.InformationTheory.Coding.QuantumCoding.Basic
public import PaperLib.InformationTheory.Coding.QuantumCoding.HermitianGeometry
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.InformationTheory.Coding.SpherePacking
import PaperLib.InformationTheory.Coding.QuantumCoding.Stabilizer
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Feng–Ma Finite Quantum Gilbert–Varshamov Bound

This module proves the finite Hermitian dual-containing Gilbert–Varshamov existence theorem and
Feng–Ma's finite quantum Gilbert–Varshamov bound for pure `[[n, k, d]]_q` stabilizer quantum
error-correcting codes over arbitrary prime-power alphabets `F`:

1. **Exact divisibility and real/integer GV inequality equivalence**:
   when `n % 2 = k % 2` and `k ≤ n`, `q ^ 2 - 1` divides `q ^ (n - k + 2) - 1`
   (`PaperLib.QuantumCoding.sq_sub_one_dvd_pow_sub_one`), and the cleared-denominator
   natural-number Gilbert–Varshamov inequality
   `∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i < q ^ (n - k + 2) - 1`
   is equivalent to the fractional real-number inequality
   `∑ i ∈ Finset.Icc 1 (d - 1), ((q : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ) <
     ((q : ℝ) ^ (n - k + 2) - 1) / ((q : ℝ) ^ 2 - 1)`
   (`PaperLib.QuantumCoding.quantum_gv_nat_iff_real`).
2. **Projective punctured Hamming ball and hyperplane counting**:
   counts the projective lines in `ℙ E (Fin n → E)` of nonzero words of Hamming norm at most
   `d - 1`, and counts `(t - 1)`-dimensional hyperplanes of a `t`-dimensional `E`-subspace via
   nonzero dual functionals in `ℙ E (Module.Dual E M)`.
3. **Classical Hermitian dual-containing Gilbert–Varshamov existence theorem**:
   follows the two-stage Feng–Ma method:
   * *Stage 1 (Maximal totally isotropic seed)*: double-counts incidences between low-weight
     projective points and `(n / 2)`-dimensional totally isotropic subspaces using unitary orbit
     constancy on `IsIsotropicProj` and `¬ IsIsotropicProj` from
     `PaperLib.InformationTheory.Coding.QuantumCoding.HermitianGeometry`, splitting into
     `Even n` and `Odd n` to locate a maximal totally isotropic subspace `M` whose Hermitian dual
     avoids all words of Hamming weight `1 ≤ wt(v) ≤ d - 1`.
   * *Stage 2 (Pigeonhole hyperplane descent)*: descends inductively from dimension `n / 2` down to
     `r = (n - k) / 2` by counting bad hyperplanes `M_t ⊓ (E ∙ v)^{\perp_h}` against the total
     hyperplane count `(q ^ (2 * t) - 1) / (q ^ 2 - 1)`, producing a Hermitian dual-containing
     `[n, (n + k) / 2]_{q^2}` linear code `C = M_r^{\perp_h}` of minimum Hamming distance `≥ d`
     (`PaperLib.QuantumCoding.exists_hermitian_dualContaining_code_gv` and
     `PaperLib.QuantumCoding.exists_hermitian_dualContaining_code_gv_real`).
4. **Feng–Ma finite quantum Gilbert–Varshamov theorem and concrete witness**:
   given any finite field `F` of prime characteristic `p` and trace-dual `ZMod p`-bases `(α, β)`,
   constructs the quadratic extension `E = GaloisField p (finrank (ZMod p) F * 2)` internally,
   applies the pure Ketkar Hermitian stabilizer construction from
   `PaperLib.InformationTheory.Coding.QuantumCoding.Stabilizer`, and transports `IsPureQECC`
   back to `F` via `FiniteField.algEquivOfCardEq` and
   `PaperLib.QuantumCoding.isPureQECC_map_algEquiv_iff`
   (`PaperLib.QuantumCoding.exists_isPureQECC_of_quantum_gv`,
   `PaperLib.QuantumCoding.feng_ma_quantum_gv_bound`), followed by a concrete `[[10, 2, 3]]_2`
   pure stabilizer QECC witness on `ZMod 2`.

All declarations are proved constructively under standard Lean axioms.

## Main declarations

* `PaperLib.QuantumCoding.sq_sub_one_dvd_pow_sub_one`,
  `PaperLib.QuantumCoding.quantum_gv_nat_iff_real`.
* `PaperLib.QuantumCoding.exists_hermitian_dualContaining_code_gv`,
  `PaperLib.QuantumCoding.exists_hermitian_dualContaining_code_gv_real`.
* `PaperLib.QuantumCoding.exists_isPureQECC_of_quantum_gv`,
  `PaperLib.QuantumCoding.feng_ma_quantum_gv_bound`.
* `PaperLib.QuantumCoding.exists_pure_qecc_ten_two_three_zmod_two`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace PaperLib.QuantumCoding

/-! ### 1. Exact Divisibility and Cleared-Denominator vs. Real Fraction Equivalence -/

section ArithmeticEquivalence

private lemma nat_sub_one_dvd_pow_sub_one (a r : ℕ) : (a - 1) ∣ (a ^ r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h1 : 1 ≤ a ^ r := Nat.one_le_pow r a ha
      have hdecomp : a ^ (r + 1) - 1 = a * (a ^ r - 1) + (a - 1) := by
        zify [show 1 ≤ a ^ (r + 1) by exact Nat.one_le_pow _ _ ha, h1, ha]
        rw [pow_succ']
        ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_right ih a) dvd_rfl

/-- Whenever `m` is even, `q ^ 2 - 1` divides `q ^ m - 1` in `ℕ`. -/
theorem sq_sub_one_dvd_pow_sub_one_of_even (q : ℕ) {m : ℕ} (hm : Even m) :
    (q ^ 2 - 1) ∣ (q ^ m - 1) := by
  obtain ⟨r, rfl⟩ := hm
  have hmul : q ^ (r + r) = (q ^ 2) ^ r := by
    rw [← two_mul, pow_mul]
  rw [hmul]
  exact nat_sub_one_dvd_pow_sub_one (q ^ 2) r

/-- Exact divisibility `(q ^ 2 - 1) ∣ (q ^ (n - k + 2) - 1)` when `k ≤ n` and `n % 2 = k % 2`. -/
theorem sq_sub_one_dvd_pow_sub_one (q : ℕ) {n k : ℕ} (hkn : k ≤ n) (hpar : n % 2 = k % 2) :
    (q ^ 2 - 1) ∣ (q ^ (n - k + 2) - 1) :=
  sq_sub_one_dvd_pow_sub_one_of_even q ⟨(n - k) / 2 + 1, by omega⟩

/-- Equivalence between the cleared-denominator natural-number Quantum Gilbert–Varshamov inequality
and the fractional real-number Quantum Gilbert–Varshamov inequality for `q ≥ 2`. -/
theorem quantum_gv_nat_iff_real {q n k d : ℕ} (hq : 2 ≤ q) :
    (∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i < q ^ (n - k + 2) - 1) ↔
      (∑ i ∈ Finset.Icc 1 (d - 1), ((q : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ) <
        ((q : ℝ) ^ (n - k + 2) - 1) / ((q : ℝ) ^ 2 - 1)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
  have hq2_nat : 1 ≤ q ^ 2 := by nlinarith
  have hpow_nat : 1 ≤ q ^ (n - k + 2) := Nat.one_le_pow _ _ (by omega)
  rw [lt_div_iff₀ hq2_pos]
  have hlhs : (∑ i ∈ Finset.Icc 1 (d - 1), ((q : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ)) *
      ((q : ℝ) ^ 2 - 1) =
      ((∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hsub : (i - 1) + 1 = i := by omega
    have hcast : ((q ^ 2 - 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub hq2_nat, Nat.cast_pow, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_pow, hcast]
    calc ((q : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ) * ((q : ℝ) ^ 2 - 1)
        = (((q : ℝ) ^ 2 - 1) ^ (i - 1) * ((q : ℝ) ^ 2 - 1)) * (n.choose i : ℝ) := by ring
      _ = ((q : ℝ) ^ 2 - 1) ^ i * (n.choose i : ℝ) := by rw [← pow_succ, hsub]
  have hrhs : ((q : ℝ) ^ (n - k + 2) - 1) = ((q ^ (n - k + 2) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpow_nat, Nat.cast_pow, Nat.cast_one]
  rw [hlhs, hrhs]
  exact Nat.cast_lt.symm

private lemma even_cross_ineq {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    q ^ n - 1 < (q ^ 2 - 1) * (q ^ (n - 1) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  have h1 : m + 1 - 1 = m := by omega
  rw [h1]
  have hqm : 2 ≤ q ^ m := le_trans hq (Nat.le_self_pow (by omega) q)
  zify [show 1 ≤ q ^ (m + 1) by exact Nat.one_le_pow _ _ (by omega),
    show 1 ≤ q ^ 2 by nlinarith]
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hqmZ : (2 : ℤ) ≤ (q : ℤ) ^ m := by exact_mod_cast hqm
  rw [pow_succ (q : ℤ) m]
  have hq2 : (q : ℤ) * ((q : ℤ) - 1) ≥ 2 := by nlinarith
  nlinarith

private lemma odd_cross_ineq {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (q + 1) * (q ^ (n - 1) - 1) < (q ^ 2 - 1) * (q ^ n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  have h1 : m + 1 - 1 = m := by omega
  rw [h1]
  have hqm : 2 ≤ q ^ m := le_trans hq (Nat.le_self_pow (by omega) q)
  zify [show 1 ≤ q ^ m by omega, show 1 ≤ q ^ 2 by nlinarith]
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hqmZ : (2 : ℤ) ≤ (q : ℤ) ^ m := by exact_mod_cast hqm
  rw [pow_succ (q : ℤ) m]
  have hdiff : ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ m * (q : ℤ) + 1) -
      ((q : ℤ) + 1) * ((q : ℤ) ^ m - 1) =
      (q : ℤ) ^ m * (((q : ℤ) + 1) * ((q : ℤ) * ((q : ℤ) - 1) - 1)) +
        (q : ℤ) * ((q : ℤ) + 1) := by ring
  have hfac : ((q : ℤ) + 1) * ((q : ℤ) * ((q : ℤ) - 1) - 1) ≥ 3 := by nlinarith
  nlinarith

end ArithmeticEquivalence

/-! ### 2. Projective Punctured Hamming Ball and Hyperplane Cardinalities -/

section ProjectiveAndHyperplaneCounts

private lemma hammingNorm_units_smul {E : Type*} [DivisionRing E] [DecidableEq E] {n : ℕ}
    (a : Eˣ) (v : Fin n → E) :
    hammingNorm ((a : E) • v) = hammingNorm v := by
  simp [hammingNorm, a.ne_zero]

/-- Exact cardinality of nonzero vectors in `Fin n → E` of Hamming norm at most `r` over a finite
field `E`. -/
theorem natCard_nonzero_hammingNorm_le {E : Type*} [Field E] [Finite E] [DecidableEq E]
    (n r : ℕ) :
    Nat.card {v : Fin n → E // v ≠ 0 ∧ hammingNorm v ≤ r} =
      ∑ i ∈ Finset.Icc 1 r, (Nat.card E - 1) ^ i * n.choose i := by
  classical
  let _ := Fintype.ofFinite E
  have hcard : Nat.card {v : Fin n → E // v ≠ 0 ∧ hammingNorm v ≤ r} =
      ((TauCeti.hammingBall (0 : Fin n → E) r).erase 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext v
    simp [TauCeti.mem_hammingBall, hammingDist_zero_left, and_comm]
  rw [hcard, Finset.card_erase_of_mem (TauCeti.self_mem_hammingBall 0 r),
    TauCeti.card_hammingBall, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    TauCeti.hammingBallVolume_def, Finset.sum_range_succ',
    Nat.choose_zero_right, pow_zero, mul_one, Nat.add_sub_cancel]
  have hbij : Finset.Icc 1 r = (Finset.range r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, hj⟩
      exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hbij, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Exact projective point count of the punctured Hamming ball
`{p : ℙ E (Fin n → E) // hammingNorm p.rep ≤ d - 1}` over a finite field `E`. -/
theorem natCard_proj_hammingNorm_le {E : Type*} [Field E] [Finite E] [DecidableEq E]
    (n d : ℕ) :
    Nat.card {p : ℙ E (Fin n → E) // hammingNorm p.rep ≤ d - 1} =
      ∑ i ∈ Finset.Icc 1 (d - 1), (Nat.card E - 1) ^ (i - 1) * n.choose i := by
  have hscale : ∀ (a : Eˣ) (v : Fin n → E),
      hammingNorm ((a : E) • v) ≤ d - 1 ↔ hammingNorm v ≤ d - 1 := by
    intro a v
    rw [hammingNorm_units_smul a v]
  have hfib := natCard_ne_zero_and_eq_mul_projectivization
    (P := fun v : Fin n → E ↦ hammingNorm v ≤ d - 1) hscale
  have hvec := natCard_nonzero_hammingNorm_le (E := E) n (d - 1)
  have hE : 1 < Nat.card E := Finite.one_lt_card
  refine Nat.mul_right_cancel (m := Nat.card E - 1) (by omega) ?_
  rw [← hfib, hvec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hsub : (i - 1) + 1 = i := by omega
  calc (Nat.card E - 1) ^ i * n.choose i
      = ((Nat.card E - 1) ^ (i - 1) * (Nat.card E - 1)) * n.choose i := by
        rw [← pow_succ, hsub]
    _ = (Nat.card E - 1) ^ (i - 1) * n.choose i * (Nat.card E - 1) := by ring

/-- Cardinality of `(t - 1)`-dimensional hyperplanes `{N : Submodule E (Fin n → E) // N ≤ M ∧
finrank E N = t - 1}` inside a `t`-dimensional subspace `M ≤ Fin n → E` (`t ≥ 1`) over a finite
field `E`: bijection with `ℙ E (Module.Dual E M)` gives `(|E| ^ t - 1) / (|E| - 1)`. -/
private lemma natCard_subspace_hyperplanes_mul {E : Type*} [Field E] {n t : ℕ}
    (ht : 1 ≤ t) (M : Submodule E (Fin n → E)) (hdim : Module.finrank E M = t) :
    Nat.card {N : Submodule E (Fin n → E) // N ≤ M ∧ Module.finrank E N = t - 1} *
      (Nat.card E - 1) = Nat.card E ^ t - 1 := by
  let toSub : ℙ E (Module.Dual E M) →
      {N : Submodule E (Fin n → E) // N ≤ M ∧ Module.finrank E N = t - 1} :=
    fun φ ↦ ⟨(LinearMap.ker φ.rep).map M.subtype, Submodule.map_subtype_le M _, by
      rw [Submodule.finrank_map_subtype_eq]
      have hrk := LinearMap.finrank_range_add_finrank_ker φ.rep
      have hne : φ.rep ≠ 0 := φ.rep_ne_zero
      have hsurj : Function.Surjective φ.rep := by
        intro c
        obtain ⟨x, hx⟩ : ∃ x : M, φ.rep x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (LinearMap.ext hall)
        refine ⟨(c * (φ.rep x)⁻¹) • x, ?_⟩
        rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx]
      have hrange : LinearMap.range φ.rep = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrange, finrank_top, Module.finrank_self, hdim] at hrk
      omega⟩
  have hbij : Function.Bijective toSub := by
    refine ⟨?_, ?_⟩
    · intro φ₁ φ₂ heq
      have hmap : (LinearMap.ker φ₁.rep).map M.subtype = (LinearMap.ker φ₂.rep).map M.subtype :=
        congrArg Subtype.val heq
      have hker : LinearMap.ker φ₁.rep = LinearMap.ker φ₂.rep :=
        Submodule.map_injective_of_injective M.injective_subtype hmap
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, φ₁.rep x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact φ₁.rep_ne_zero (LinearMap.ext hall)
      have hx₀₂ : φ₂.rep x₀ ≠ 0 := by
        intro h0
        have hmem : x₀ ∈ LinearMap.ker φ₁.rep := hker.symm ▸ h0
        exact hx₀ hmem
      let a : E := φ₁.rep x₀ * (φ₂.rep x₀)⁻¹
      have hfun : φ₁.rep = a • φ₂.rep := by
        ext x
        have hmem : x - (φ₁.rep x * (φ₁.rep x₀)⁻¹) • x₀ ∈ LinearMap.ker φ₁.rep := by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀,
            sub_self]
        rw [hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
        rw [LinearMap.smul_apply, smul_eq_mul, hmem]
        dsimp [a]
        field_simp [hx₀, hx₀₂]
      rw [← Projectivization.mk_rep φ₁, ← Projectivization.mk_rep φ₂,
        Projectivization.mk_eq_mk_iff']
      exact ⟨a, hfun.symm⟩
    · rintro ⟨N, hNM, hNdim⟩
      let H : Submodule E M := N.comap M.subtype
      have hmapH : H.map M.subtype = N := by
        rw [← M.range_subtype] at hNM
        exact Submodule.map_comap_eq_of_le hNM
      have hHdim : Module.finrank E H = t - 1 := by
        have hm := Submodule.finrank_map_subtype_eq M H
        rw [hmapH] at hm
        exact hm.symm.trans hNdim
      have hq_dim : Module.finrank E (M ⧸ H) = 1 := by
        have hq := Submodule.finrank_quotient_add_finrank H
        omega
      let eQ : (M ⧸ H) ≃ₗ[E] E :=
        LinearEquiv.ofFinrankEq (M ⧸ H) E (hq_dim.trans (Module.finrank_self E).symm)
      let f : Module.Dual E M := eQ.toLinearMap.comp H.mkQ
      have hker_f : LinearMap.ker f = H := by
        ext x
        simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
          map_eq_zero_iff eQ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hf_ne : f ≠ 0 := by
        intro hf0
        have htop : LinearMap.ker f = ⊤ := by rw [hf0, LinearMap.ker_zero]
        rw [hker_f] at htop
        rw [htop, finrank_top, hdim] at hHdim
        omega
      refine ⟨Projectivization.mk E f hf_ne, Subtype.ext ?_⟩
      dsimp [toSub]
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep E f hf_ne
      have hker_rep : LinearMap.ker (Projectivization.mk E f hf_ne).rep = LinearMap.ker f := by
        rw [← hu, Units.smul_def]
        ext x
        simp [u.ne_zero]
      rw [hker_rep, hker_f, hmapH]
  have hdual_dim : Module.finrank E (Module.Dual E M) = t := by
    rw [Subspace.dual_finrank_eq, hdim]
  have hP := Projectivization.card E (Module.Dual E M)
  rw [Module.natCard_eq_pow_finrank (K := E) (V := Module.Dual E M), hdual_dim] at hP
  rw [← Nat.card_congr (Equiv.ofBijective toSub hbij)]
  exact hP.symm

end ProjectiveAndHyperplaneCounts

/-! ### 3. Two-Stage Classical Hermitian Dual-Containing Gilbert–Varshamov Proof -/

section HermitianGV

variable {E : Type*} [Field E] [Finite E] {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]

/-- Action of a Hermitian-unitary equivalence on the finite type of maximal (`(n / 2)`-dimensional)
totally isotropic subspaces of `Fin n → E`. -/
private def unitaryMaxIsoEquiv {n : ℕ} {T : (Fin n → E) ≃ₗ[E] (Fin n → E)}
    (hT : IsHermitianUnitary σ T) :
    {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2} ≃
    {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2} where
  toFun := fun ⟨M, hM, hdim⟩ ↦ ⟨M.map T.toLinearMap, by
    rw [hT.galoisDual_map hσ.involutive M]
    exact Submodule.map_mono hM, by
    rw [LinearEquiv.finrank_map_eq T M, hdim]⟩
  invFun := fun ⟨M, hM, hdim⟩ ↦ ⟨M.map T.symm.toLinearMap, by
    rw [hT.symm.galoisDual_map hσ.involutive M]
    exact Submodule.map_mono hM, by
    rw [LinearEquiv.finrank_map_eq T.symm M, hdim]⟩
  left_inv := fun ⟨M, _, _⟩ ↦ Subtype.ext (by
    dsimp only
    rw [← Submodule.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, Submodule.map_id])
  right_inv := fun ⟨M, _, _⟩ ↦ Subtype.ext (by
    dsimp only
    rw [← Submodule.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, Submodule.map_id])

/-- Orbit constancy of maximal-isotropic dual-incidence counts: if a Hermitian-unitary equivalence
maps `p₁` to `p₂` in `ℙ E (Fin n → E)`, then `p₁` and `p₂` lie in `M^{\perp_h}` for the exact same
number of maximal totally isotropic subspaces `M`. -/
private lemma card_maxIso_incident_eq_of_unitary {n : ℕ}
    [Fintype {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2}]
    {p₁ p₂ : ℙ E (Fin n → E)}
    [DecidablePred fun M : {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2} ↦
      p₁.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1]
    [DecidablePred fun M : {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2} ↦
      p₂.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1]
    {T : (Fin n → E) ≃ₗ[E] (Fin n → E)} (hT : IsHermitianUnitary σ T)
    (hp : Projectivization.map T.toLinearMap T.injective p₁ = p₂) :
    (Finset.univ.filter fun M : {M : Submodule E (Fin n → E) //
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
          Module.finrank E M = n / 2} ↦
        p₁.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card =
      (Finset.univ.filter fun M : {M : Submodule E (Fin n → E) //
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
          Module.finrank E M = n / 2} ↦
        p₂.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card := by
  have hTp₁_ne : T p₁.rep ≠ 0 := by
    simpa only [LinearEquiv.coe_coe, map_zero] using T.injective.ne p₁.rep_ne_zero
  have hmk : Projectivization.mk E (T p₁.rep) hTp₁_ne = p₂ := by
    calc Projectivization.mk E (T p₁.rep) hTp₁_ne
        = Projectivization.map T.toLinearMap T.injective
            (Projectivization.mk E p₁.rep p₁.rep_ne_zero) := by
          rw [Projectivization.map_mk]
          rfl
      _ = Projectivization.map T.toLinearMap T.injective p₁ := by
          rw [Projectivization.mk_rep]
      _ = p₂ := hp
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E (T p₁.rep) hTp₁_ne
  rw [hmk, Units.smul_def] at ha
  refine Finset.card_bij (fun M _ ↦ unitaryMaxIsoEquiv (σ := σ) hT M) ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [unitaryMaxIsoEquiv]
    rw [← ha, hT.galoisDual_map hσ.involutive M.1, Submodule.smul_mem_iff _ a.ne_zero]
    exact ⟨p₁.rep, hM.2, rfl⟩
  · intro M₁ _ M₂ _ heq
    exact (unitaryMaxIsoEquiv (σ := σ) hT).injective heq
  · intro M₂ hM₂
    rw [Finset.mem_filter] at hM₂
    refine ⟨(unitaryMaxIsoEquiv (σ := σ) hT).symm M₂, ?_,
      (unitaryMaxIsoEquiv (σ := σ) hT).apply_symm_apply M₂⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmem : p₂.rep ∈
        (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual
          ((unitaryMaxIsoEquiv (σ := σ) hT ((unitaryMaxIsoEquiv (σ := σ) hT).symm M₂)).1) := by
      rw [(unitaryMaxIsoEquiv (σ := σ) hT).apply_symm_apply]
      exact hM₂.2
    dsimp [unitaryMaxIsoEquiv] at hmem
    rw [← ha, hT.galoisDual_map hσ.involutive, Submodule.smul_mem_iff _ a.ne_zero,
      Submodule.mem_map] at hmem
    obtain ⟨w, hw, hTw⟩ := hmem
    exact T.injective hTw ▸ hw

/-- Isotropic incidence equality for every maximal `(n / 2)`-dimensional totally isotropic
subspace (`n ≥ 1`): double-counting incidences between isotropic projective points and maximal
totally isotropic subspaces gives `c(p) * |P_iso| = |I_{n/2}(n)| * ((q ^ (2 * (n / 2)) - 1) /
(q ^ 2 - 1))`. -/
private lemma maxIso_incident_isotropic_mul {n : ℕ}
    [Fintype {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2}]
    {p₀ : ℙ E (Fin n → E)} (hp₀ : IsIsotropicProj σ p₀)
    [DecidablePred fun M : {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2} ↦
      p₀.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1] :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    (Finset.univ.filter fun M : {M : Submodule E (Fin n → E) //
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
          Module.finrank E M = n / 2} ↦
        p₀.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card *
      Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1) =
      Fintype.card {M : Submodule E (Fin n → E) //
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
          Module.finrank E M = n / 2} *
        (q ^ (2 * (n / 2)) - 1) := by
  dsimp only
  classical
  let _ := Fintype.ofFinite (ℙ E (Fin n → E))
  let IsoSub := {M : Submodule E (Fin n → E) //
    M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
      Module.finrank E M = n / 2}
  let Piso : Finset (ℙ E (Fin n → E)) := Finset.univ.filter (IsIsotropicProj σ)
  let rel : ℙ E (Fin n → E) → IsoSub → Prop := fun p M ↦
    p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1
  have hsum_swap : ∑ p ∈ Piso, (Finset.univ.filter (rel p)).card =
      ∑ M ∈ (Finset.univ : Finset IsoSub), (Piso.filter (fun p ↦ rel p M)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hconst_left : ∀ p ∈ Piso,
      (Finset.univ.filter (rel p)).card = (Finset.univ.filter (rel p₀)).card := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨T, hT, hTp⟩ :=
      exists_hermitianUnitary_projectivization_map_eq_of_isotropic hp.2 hp₀
    exact card_maxIso_incident_eq_of_unitary (σ := σ) hT hTp
  have hlhs : (∑ p ∈ Piso, (Finset.univ.filter (rel p)).card) *
      (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) =
      (Finset.univ.filter (rel p₀)).card *
        Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} *
        (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) := by
    rw [Finset.sum_congr rfl hconst_left, Finset.sum_const, smul_eq_mul, mul_comm Piso.card]
    have hPiso_card : Piso.card = Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hPiso_card]
  have hrhs_each : ∀ M : IsoSub,
      (Piso.filter (fun p ↦ rel p M)).card *
        (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ (2 * (n / 2)) - 1 := by
    intro M
    have hfilt : Piso.filter (fun p ↦ rel p M) =
        Finset.univ.filter (fun p : ℙ E (Fin n → E) ↦ p.rep ∈ M.1) := by
      ext p
      simp only [Piso, rel, Finset.mem_filter, Finset.mem_univ, true_and, isIsotropicProj_def,
        and_comm]
      exact mem_galoisDual_and_sesquilinearForm_self_eq_zero_iff hσ.involutive M.1 M.2.1 M.2.2
        p.rep
    have hcard_M : (Piso.filter (fun p ↦ rel p M)).card =
        Nat.card {p : ℙ E (Fin n → E) // p.rep ∈ M.1} := by
      rw [hfilt, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub := natCard_projectivization_mem_submodule_mul M.1
    rw [M.2.2, FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
      ← pow_mul] at hsub
    rw [hcard_M]
    exact hsub
  have hrhs : (∑ M ∈ (Finset.univ : Finset IsoSub), (Piso.filter (fun p ↦ rel p M)).card) *
      (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) =
      Fintype.card IsoSub *
        (Nat.card (σ.eqLocusField (RingHom.id E)) ^ (2 * (n / 2)) - 1) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun M _ ↦ hrhs_each M, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have h1 := congrArg (· * (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1)) hsum_swap
  rw [hlhs, hrhs] at h1
  convert h1 using 2

/-- Non-isotropic incidence equality in odd ambient dimension `n`: double-counting incidences
between non-isotropic projective points and maximal `(n / 2)`-dimensional totally isotropic
subspaces yields `c(p) * |P_noniso| = |I_{n/2}(n)| * q ^ (n - 1)`. -/
private lemma maxIso_incident_nonisotropic_odd_mul {n : ℕ} (hodd : Odd n)
    [Fintype {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2}]
    {p₀ : ℙ E (Fin n → E)} (hp₀ : ¬ IsIsotropicProj σ p₀)
    [DecidablePred fun M : {M : Submodule E (Fin n → E) //
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2} ↦
      p₀.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1] :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    (Finset.univ.filter fun M : {M : Submodule E (Fin n → E) //
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
          Module.finrank E M = n / 2} ↦
        p₀.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card *
      Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} =
      Fintype.card {M : Submodule E (Fin n → E) //
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
          Module.finrank E M = n / 2} *
        q ^ (n - 1) := by
  dsimp only
  classical
  let _ := Fintype.ofFinite (ℙ E (Fin n → E))
  let IsoSub := {M : Submodule E (Fin n → E) //
    M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
      Module.finrank E M = n / 2}
  let Pnon : Finset (ℙ E (Fin n → E)) := Finset.univ.filter (fun p ↦ ¬ IsIsotropicProj σ p)
  let rel : ℙ E (Fin n → E) → IsoSub → Prop := fun p M ↦
    p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1
  have hsum_swap : ∑ p ∈ Pnon, (Finset.univ.filter (rel p)).card =
      ∑ M ∈ (Finset.univ : Finset IsoSub), (Pnon.filter (fun p ↦ rel p M)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hconst_left : ∀ p ∈ Pnon,
      (Finset.univ.filter (rel p)).card = (Finset.univ.filter (rel p₀)).card := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨T, hT, hTp⟩ :=
      exists_hermitianUnitary_projectivization_map_eq_of_nonisotropic hp.2 hp₀
    exact card_maxIso_incident_eq_of_unitary (σ := σ) hT hTp
  have hlhs : ∑ p ∈ Pnon, (Finset.univ.filter (rel p)).card =
      (Finset.univ.filter (rel p₀)).card *
        Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} := by
    rw [Finset.sum_congr rfl hconst_left, Finset.sum_const, smul_eq_mul, mul_comm Pnon.card]
    have hPnon_card : Pnon.card = Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hPnon_card]
  obtain ⟨m, hm⟩ := hodd
  have hn2 : n / 2 = m := by omega
  have h2m : 2 * m = n - 1 := by omega
  have hrhs_each : ∀ M : IsoSub,
      (Pnon.filter (fun p ↦ rel p M)).card =
        Nat.card (σ.eqLocusField (RingHom.id E)) ^ (n - 1) := by
    intro M
    let DualSet : Finset (ℙ E (Fin n → E)) :=
      Finset.univ.filter (fun p ↦ rel p M)
    let MSet : Finset (ℙ E (Fin n → E)) :=
      Finset.univ.filter (fun p ↦ p.rep ∈ M.1)
    have hpart : Pnon.filter (fun p ↦ rel p M) = DualSet \ MSet := by
      ext p
      simp only [Pnon, DualSet, MSet, rel, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, isIsotropicProj_def]
      constructor
      · rintro ⟨hnon, horth⟩
        refine ⟨horth, fun hm_mem ↦ hnon ?_⟩
        exact ((mem_galoisDual_and_sesquilinearForm_self_eq_zero_iff hσ.involutive M.1
          M.2.1 M.2.2 p.rep).mpr hm_mem).2
      · rintro ⟨horth, hnotM⟩
        refine ⟨fun hiso ↦ hnotM ?_, horth⟩
        exact (mem_galoisDual_and_sesquilinearForm_self_eq_zero_iff hσ.involutive M.1
          M.2.1 M.2.2 p.rep).mp ⟨horth, hiso⟩
    have hsub_le : MSet ⊆ DualSet := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, M.2.1 hp.2⟩
    have hdim_dual :
        Module.finrank E ((σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1) =
          m + 1 := by
      have hsum := RingEquiv.finrank_add_finrank_galoisDual
        (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E) M.1
      rw [Fintype.card_fin, M.2.2] at hsum
      omega
    set q := Nat.card (σ.eqLocusField (RingHom.id E))
    have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    have hDual_mul : DualSet.card * (q ^ 2 - 1) = q ^ (2 * (m + 1)) - 1 := by
      have hc : DualSet.card = Nat.card {p : ℙ E (Fin n → E) //
          p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsub := natCard_projectivization_mem_submodule_mul
        ((σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1)
      rw [hdim_dual,
        FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
        ← pow_mul] at hsub
      rw [hc]
      exact hsub
    have hM_mul : MSet.card * (q ^ 2 - 1) = q ^ (2 * m) - 1 := by
      have hc : MSet.card = Nat.card {p : ℙ E (Fin n → E) // p.rep ∈ M.1} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsub := natCard_projectivization_mem_submodule_mul M.1
      rw [show Module.finrank E M.1 = m from M.2.2.trans hn2,
        FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
        ← pow_mul] at hsub
      rw [hc]
      exact hsub
    have hcard_sdiff : (DualSet \ MSet).card = DualSet.card - MSet.card :=
      Finset.card_sdiff_of_subset hsub_le
    rw [hpart, hcard_sdiff, ← h2m]
    have hq2_pos : 0 < q ^ 2 - 1 := by
      have h4 : 4 ≤ q ^ 2 := by nlinarith
      omega
    refine Nat.mul_right_cancel hq2_pos ?_
    have hle_card : MSet.card ≤ DualSet.card := Finset.card_le_card hsub_le
    zify [hle_card, show 1 ≤ q ^ 2 by nlinarith,
      show 1 ≤ q ^ (2 * (m + 1)) by exact Nat.one_le_pow _ _ (by omega),
      show 1 ≤ q ^ (2 * m) by exact Nat.one_le_pow _ _ (by omega)] at hDual_mul hM_mul ⊢
    have hexp : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hexp, pow_add] at hDual_mul
    linear_combination hDual_mul - hM_mul
  have hrhs : ∑ M ∈ (Finset.univ : Finset IsoSub), (Pnon.filter (fun p ↦ rel p M)).card =
      Fintype.card IsoSub * Nat.card (σ.eqLocusField (RingHom.id E)) ^ (n - 1) := by
    rw [Finset.sum_congr rfl fun M _ ↦ hrhs_each M, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hlhs, hrhs] at hsum_swap
  convert hsum_swap using 2

/-- **Stage 1 (Maximal totally isotropic seed)**: under the Quantum Gilbert–Varshamov inequality,
there exists a maximal `(n / 2)`-dimensional totally isotropic subspace `M ≤ Fin n → E` whose
Hermitian dual `M^{\perp_h}` contains no nonzero vector of Hamming norm at most `d - 1`. -/
private lemma exists_maximal_isotropic_dual_avoiding_ball [DecidableEq E]
    {n k d : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hpar : n % 2 = k % 2)
    (hgv : ∑ i ∈ Finset.Icc 1 (d - 1),
      (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) ^ i * n.choose i <
        Nat.card (σ.eqLocusField (RingHom.id E)) ^ (n - k + 2) - 1) :
    ∃ M : Submodule E (Fin n → E),
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2 ∧
        ∀ v ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M,
          v ≠ 0 → d ≤ hammingNorm v := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite (ℙ E (Fin n → E))
  let _ := Fintype.ofFinite (Submodule E (Fin n → E))
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hn2 : 2 ≤ n := by omega
  let IsoSub := {M : Submodule E (Fin n → E) //
    M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
      Module.finrank E M = n / 2}
  let _ := Fintype.ofFinite IsoSub
  obtain ⟨M_seed, hM_seed⟩ := exists_maximal_isotropic_subspace (σ := σ) n
  have hIso_pos : 0 < Fintype.card IsoSub :=
    Fintype.card_pos_iff.mpr ⟨⟨M_seed, hM_seed⟩⟩
  let Bproj : Finset (ℙ E (Fin n → E)) :=
    Finset.univ.filter fun p ↦ hammingNorm p.rep ≤ d - 1
  have hB_card_mul : Bproj.card * (q ^ 2 - 1) < q ^ (n - k + 2) - 1 := by
    have hB_eq : Bproj.card = Nat.card {p : ℙ E (Fin n → E) // hammingNorm p.rep ≤ d - 1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hB_eq, natCard_proj_hammingNorm_le,
      FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
      Finset.sum_mul]
    have hsum_eq : (∑ i ∈ Finset.Icc 1 (d - 1),
        (q ^ 2 - 1) ^ (i - 1) * n.choose i * (q ^ 2 - 1)) =
        ∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hsub : (i - 1) + 1 = i := by omega
      calc (q ^ 2 - 1) ^ (i - 1) * n.choose i * (q ^ 2 - 1)
          = ((q ^ 2 - 1) ^ (i - 1) * (q ^ 2 - 1)) * n.choose i := by ring
        _ = (q ^ 2 - 1) ^ i * n.choose i := by rw [← pow_succ, hsub]
    rw [hsum_eq]
    exact hgv
  let c : ℙ E (Fin n → E) → ℕ := fun p ↦
    (Finset.univ.filter fun M : IsoSub ↦
      p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card
  have hpoint_bound : ∀ p : ℙ E (Fin n → E),
      c p * (q ^ (n - k + 2) - 1) ≤ Fintype.card IsoSub * (q ^ 2 - 1) := by
    intro p
    rcases Nat.even_or_odd n with heven | hodd
    · have hexp_le : n - k + 2 ≤ n := by omega
      have hpow_le : q ^ (n - k + 2) - 1 ≤ q ^ n - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hexp_le) 1
      by_cases hp : IsIsotropicProj σ p
      · have hinc := maxIso_incident_isotropic_mul (σ := σ) hp
        dsimp only at hinc
        have hiso_card := natCard_isotropicProj_mul_of_even (σ := σ) (by omega) heven
        dsimp only at hiso_card
        have h2n : 2 * (n / 2) = n := by obtain ⟨m, rfl⟩ := heven; omega
        rw [h2n] at hinc
        have hinc' : c p * ((q ^ n - 1) * (q ^ (n - 1) + 1)) =
            Fintype.card IsoSub * (q ^ n - 1) := by
          calc c p * ((q ^ n - 1) * (q ^ (n - 1) + 1))
              = c p * (Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1)) := by
                rw [hiso_card]
            _ = c p * Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1) := by
                ring
            _ = Fintype.card IsoSub * (q ^ n - 1) := hinc
        have hqn_pos : 0 < q ^ n - 1 := by
          have : 2 ≤ q ^ n := le_trans hq (Nat.le_self_pow (by omega) q)
          omega
        have hc_eq : c p * (q ^ (n - 1) + 1) = Fintype.card IsoSub := by
          refine Nat.mul_right_cancel hqn_pos ?_
          calc c p * (q ^ (n - 1) + 1) * (q ^ n - 1)
              = c p * ((q ^ n - 1) * (q ^ (n - 1) + 1)) := by ring
            _ = Fintype.card IsoSub * (q ^ n - 1) := hinc'
        have hcross := le_of_lt (even_cross_ineq hq hn2)
        calc c p * (q ^ (n - k + 2) - 1)
            ≤ c p * (q ^ n - 1) := Nat.mul_le_mul_left _ hpow_le
          _ ≤ c p * ((q ^ 2 - 1) * (q ^ (n - 1) + 1)) := Nat.mul_le_mul_left _ hcross
          _ = (c p * (q ^ (n - 1) + 1)) * (q ^ 2 - 1) := by ring
          _ = Fintype.card IsoSub * (q ^ 2 - 1) := by rw [hc_eq]
      · have hc0 : c p = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro M _ hmem
          have hself := galoisDual_eq_self_of_even_of_finrank_eq_half hσ.involutive heven
            M.1 M.2.1 M.2.2
          rw [hself] at hmem
          exact hp ((isIsotropicProj_def σ p).mpr
            ((mem_galoisDual_and_sesquilinearForm_self_eq_zero_iff hσ.involutive
              M.1 M.2.1 M.2.2 p.rep).mpr hmem).2)
        simp [hc0]
    · have hk3 : 3 ≤ k := by
        obtain ⟨m, hm⟩ := hodd
        omega
      have hexp_le : n - k + 2 ≤ n - 1 := by omega
      have hpow_le : q ^ (n - k + 2) - 1 ≤ q ^ (n - 1) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hexp_le) 1
      have hcross := le_of_lt (odd_cross_ineq hq hn2)
      by_cases hp : IsIsotropicProj σ p
      · have hinc := maxIso_incident_isotropic_mul (σ := σ) hp
        dsimp only at hinc
        have hiso_card := natCard_isotropicProj_mul_of_odd (σ := σ) hodd
        dsimp only at hiso_card
        have h2n : 2 * (n / 2) = n - 1 := by obtain ⟨m, rfl⟩ := hodd; omega
        rw [h2n] at hinc
        have hinc' : c p * ((q ^ n + 1) * (q ^ (n - 1) - 1)) =
            Fintype.card IsoSub * (q ^ (n - 1) - 1) := by
          calc c p * ((q ^ n + 1) * (q ^ (n - 1) - 1))
              = c p * (Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1)) := by
                rw [hiso_card]
            _ = c p * Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1) := by
                ring
            _ = Fintype.card IsoSub * (q ^ (n - 1) - 1) := hinc
        have hqn1_pos : 0 < q ^ (n - 1) - 1 := by
          have : 2 ≤ q ^ (n - 1) := le_trans hq (Nat.le_self_pow (by omega) q)
          omega
        have hc_eq : c p * (q ^ n + 1) = Fintype.card IsoSub := by
          refine Nat.mul_right_cancel hqn1_pos ?_
          calc c p * (q ^ n + 1) * (q ^ (n - 1) - 1)
              = c p * ((q ^ n + 1) * (q ^ (n - 1) - 1)) := by ring
            _ = Fintype.card IsoSub * (q ^ (n - 1) - 1) := hinc'
        have hle_qp1 : q ^ (n - 1) - 1 ≤ (q + 1) * (q ^ (n - 1) - 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have hmul_ineq : c p * (q ^ (n - k + 2) - 1) * (q ^ n + 1) ≤
            Fintype.card IsoSub * (q ^ 2 - 1) * (q ^ n + 1) := by
          calc c p * (q ^ (n - k + 2) - 1) * (q ^ n + 1)
              ≤ c p * (q ^ (n - 1) - 1) * (q ^ n + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
            _ ≤ c p * ((q + 1) * (q ^ (n - 1) - 1)) * (q ^ n + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_qp1)
            _ ≤ c p * ((q ^ 2 - 1) * (q ^ n + 1)) * (q ^ n + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcross)
            _ = (c p * (q ^ n + 1)) * (q ^ 2 - 1) * (q ^ n + 1) := by ring
            _ = Fintype.card IsoSub * (q ^ 2 - 1) * (q ^ n + 1) := by rw [hc_eq]
        exact Nat.le_of_mul_le_mul_right hmul_ineq (by positivity)
      · have hinc := maxIso_incident_nonisotropic_odd_mul (σ := σ) hodd hp
        dsimp only at hinc
        have hnon_card := natCard_nonisotropicProj_mul_of_odd (σ := σ) hodd
        dsimp only at hnon_card
        have hinc' : c p * (q ^ (n - 1) * (q ^ n + 1)) =
            Fintype.card IsoSub * q ^ (n - 1) * (q + 1) := by
          calc c p * (q ^ (n - 1) * (q ^ n + 1))
              = c p * (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} * (q + 1)) := by
                rw [hnon_card]
            _ = c p * Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} * (q + 1) := by
                ring
            _ = Fintype.card IsoSub * q ^ (n - 1) * (q + 1) := by rw [hinc]
        have hqn1_pos : 0 < q ^ (n - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
        have hc_eq : c p * (q ^ n + 1) = Fintype.card IsoSub * (q + 1) := by
          refine Nat.mul_right_cancel hqn1_pos ?_
          calc c p * (q ^ n + 1) * q ^ (n - 1)
              = c p * (q ^ (n - 1) * (q ^ n + 1)) := by ring
            _ = Fintype.card IsoSub * q ^ (n - 1) * (q + 1) := hinc'
            _ = Fintype.card IsoSub * (q + 1) * q ^ (n - 1) := by ring
        have hmul_ineq : c p * (q ^ (n - k + 2) - 1) * (q ^ n + 1) ≤
            Fintype.card IsoSub * (q ^ 2 - 1) * (q ^ n + 1) := by
          calc c p * (q ^ (n - k + 2) - 1) * (q ^ n + 1)
              ≤ c p * (q ^ (n - 1) - 1) * (q ^ n + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
            _ = (c p * (q ^ n + 1)) * (q ^ (n - 1) - 1) := by ring
            _ = Fintype.card IsoSub * ((q + 1) * (q ^ (n - 1) - 1)) := by rw [hc_eq]; ring
            _ ≤ Fintype.card IsoSub * ((q ^ 2 - 1) * (q ^ n + 1)) :=
                Nat.mul_le_mul_left _ hcross
            _ = Fintype.card IsoSub * (q ^ 2 - 1) * (q ^ n + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul_ineq (by positivity)
  have hsum_lt : ∑ M ∈ (Finset.univ : Finset IsoSub),
      (Bproj.filter fun p ↦
        p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card <
      Fintype.card IsoSub := by
    have hswap : ∑ M ∈ (Finset.univ : Finset IsoSub),
        (Bproj.filter fun p ↦
          p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card =
        ∑ p ∈ Bproj, c p := by
      simp_rw [c, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hpow_pos : 0 < q ^ (n - k + 2) - 1 := by
      have : 2 ≤ q ^ (n - k + 2) := le_trans hq (Nat.le_self_pow (by omega) q)
      omega
    refine lt_of_mul_lt_mul_right (a := q ^ (n - k + 2) - 1) ?_ (by omega)
    rw [Finset.sum_mul]
    calc ∑ p ∈ Bproj, c p * (q ^ (n - k + 2) - 1)
        ≤ ∑ _p ∈ Bproj, Fintype.card IsoSub * (q ^ 2 - 1) :=
          Finset.sum_le_sum fun p _ ↦ hpoint_bound p
      _ = Fintype.card IsoSub * (Bproj.card * (q ^ 2 - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ < Fintype.card IsoSub * (q ^ (n - k + 2) - 1) :=
          Nat.mul_lt_mul_of_pos_left hB_card_mul hIso_pos
  have hex_zero : ∃ M : IsoSub,
      (Bproj.filter fun p ↦
        p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card = 0 := by
    by_contra hall
    push Not at hall
    have hge : Fintype.card IsoSub ≤ ∑ M ∈ (Finset.univ : Finset IsoSub),
        (Bproj.filter fun p ↦
          p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M.1).card := by
      calc Fintype.card IsoSub
          = ∑ _M ∈ (Finset.univ : Finset IsoSub), 1 := by simp
        _ ≤ ∑ M ∈ (Finset.univ : Finset IsoSub), _ :=
            Finset.sum_le_sum fun M _ ↦ Nat.pos_of_ne_zero (hall M)
    omega
  obtain ⟨M₀, hM₀_empty⟩ := hex_zero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hM₀_empty
  refine ⟨M₀.1, M₀.2.1, M₀.2.2, fun v hv hv0 ↦ ?_⟩
  by_contra hlt
  have hle : hammingNorm v ≤ d - 1 := by omega
  let p : ℙ E (Fin n → E) := Projectivization.mk E v hv0
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E v hv0
  have hp_B : p ∈ Bproj := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change hammingNorm (Projectivization.mk E v hv0).rep ≤ d - 1
    rw [← ha, Units.smul_def, hammingNorm_units_smul a v]
    exact hle
  have hp_orth : p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M₀.1 := by
    change (Projectivization.mk E v hv0).rep ∈ _
    rw [← ha, Units.smul_def]
    exact Submodule.smul_mem _ _ hv
  exact hM₀_empty hp_B hp_orth

/-- **Stage 2 (Single hyperplane descent step)**: given a totally isotropic subspace `M` of
dimension `t ≥ 1` whose Hermitian dual avoids `{v ≠ 0 | hammingNorm v ≤ d - 1}`, if
`#{[v] | hammingNorm v ≤ d - 1} * (q ^ 2 - 1) < q ^ (2 * t) - 1`, there exists a `(t - 1)`-
dimensional totally isotropic subspace `N ≤ M` whose Hermitian dual also avoids all such vectors. -/
private lemma exists_hyperplane_dual_avoiding_ball [DecidableEq E]
    {n d t : ℕ} (ht : 1 ≤ t) (hd : 2 ≤ d) (M : Submodule E (Fin n → E))
    (hM_iso : M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M)
    (hM_dim : Module.finrank E M = t)
    (hM_avoid : ∀ v ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M,
      v ≠ 0 → d ≤ hammingNorm v)
    (hbound : ∑ i ∈ Finset.Icc 1 (d - 1),
      (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) ^ i * n.choose i <
        Nat.card (σ.eqLocusField (RingHom.id E)) ^ (2 * t) - 1) :
    ∃ N : Submodule E (Fin n → E),
      N ≤ M ∧
      N ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual N ∧
      Module.finrank E N = t - 1 ∧
      ∀ v ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual N,
        v ≠ 0 → d ≤ hammingNorm v := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite (ℙ E (Fin n → E))
  let _ := Fintype.ofFinite (Submodule E (Fin n → E))
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  let Hyp := {N : Submodule E (Fin n → E) // N ≤ M ∧ Module.finrank E N = t - 1}
  let _ := Fintype.ofFinite Hyp
  let Bproj : Finset (ℙ E (Fin n → E)) :=
    Finset.univ.filter fun p ↦ hammingNorm p.rep ≤ d - 1
  have hHyp_mul : Fintype.card Hyp * (q ^ 2 - 1) = q ^ (2 * t) - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have hm := natCard_subspace_hyperplanes_mul ht M hM_dim
    rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
      ← pow_mul] at hm
    exact hm
  have hB_lt_Hyp : Bproj.card < Fintype.card Hyp := by
    have hB_mul : Bproj.card * (q ^ 2 - 1) =
        ∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i := by
      have hB_eq : Bproj.card = Nat.card {p : ℙ E (Fin n → E) // hammingNorm p.rep ≤ d - 1} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hB_eq, natCard_proj_hammingNorm_le,
        FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hsub : (i - 1) + 1 = i := by omega
      calc (q ^ 2 - 1) ^ (i - 1) * n.choose i * (q ^ 2 - 1)
          = ((q ^ 2 - 1) ^ (i - 1) * (q ^ 2 - 1)) * n.choose i := by ring
        _ = (q ^ 2 - 1) ^ i * n.choose i := by rw [← pow_succ, hsub]
    refine lt_of_mul_lt_mul_right (a := q ^ 2 - 1) ?_ (by omega)
    rw [hB_mul, hHyp_mul]
    exact hbound
  -- For each `p ∈ Bproj`, `p.rep ∉ M^{\perp_h}`, so `M ⊓ (E ∙ p.rep)^{\perp_h}` has dim `t - 1`.
  have hbad_hyp : ∀ p ∈ Bproj,
      let Np := M ⊓ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual
        (Submodule.span E {p.rep})
      Np ≤ M ∧ Module.finrank E Np = t - 1 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    dsimp only
    refine ⟨inf_le_left, ?_⟩
    have hnot_orth : p.rep ∉ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M := by
      intro horth
      have hdist_p := hM_avoid p.rep horth p.rep_ne_zero
      have hle_p : hammingNorm p.rep ≤ d - 1 := hp.2
      omega
    let φ : Module.Dual E M := (σ.sesquilinearForm.flip p.rep).comp M.subtype
    have hφ_ne : φ ≠ 0 := by
      intro h0
      apply hnot_orth
      rw [RingEquiv.galoisDual_def, Submodule.mem_orthogonalBilin]
      intro x hx
      exact DFunLike.congr_fun h0 ⟨x, hx⟩
    have hsurj : Function.Surjective φ := by
      intro c
      obtain ⟨x, hx⟩ : ∃ x : M, φ x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hφ_ne (LinearMap.ext hall)
      refine ⟨(c * (φ x)⁻¹) • x, ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hM_dim] at hrk
    have hmap_ker : (LinearMap.ker φ).map M.subtype =
        M ⊓ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual
          (Submodule.span E {p.rep}) := by
      ext x
      simp only [φ, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.flip_apply, Submodule.coe_subtype, Submodule.mem_inf,
        RingEquiv.galoisDual_def, Submodule.mem_orthogonalBilin_span, Set.mem_singleton_iff,
        forall_eq]
      constructor
      · rintro ⟨⟨u, huM⟩, hu0, rfl⟩
        refine ⟨huM, ?_⟩
        change σ.sesquilinearForm p.rep u = 0
        rw [σ.sesquilinearForm_swap hσ.involutive, hu0, map_zero]
      · rintro ⟨hxM, hxorth⟩
        refine ⟨⟨x, hxM⟩, ?_, rfl⟩
        change σ.sesquilinearForm p.rep x = 0 at hxorth
        rw [σ.sesquilinearForm_swap hσ.involutive, hxorth, map_zero]
    rw [← hmap_ker, Submodule.finrank_map_subtype_eq]
    omega
  let badMap : {p : ℙ E (Fin n → E) // p ∈ Bproj} → Hyp :=
    fun ⟨p, hp⟩ ↦ ⟨M ⊓ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual
      (Submodule.span E {p.rep}), hbad_hyp p hp⟩
  let badSet : Finset Hyp := Finset.univ.image badMap
  have hbad_lt : badSet.card < (Finset.univ : Finset Hyp).card := by
    have hle : badSet.card ≤ Bproj.card := by
      calc badSet.card ≤ Fintype.card {p : ℙ E (Fin n → E) // p ∈ Bproj} :=
            Finset.card_image_le
        _ = Bproj.card := Fintype.card_coe Bproj
    rw [Finset.card_univ]
    omega
  obtain ⟨N₀, _, hN₀_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hN₀_iso : N₀.1 ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual N₀.1 :=
    N₀.2.1.trans (hM_iso.trans (RingEquiv.galoisDual_antitone _ N₀.2.1))
  refine ⟨N₀.1, N₀.2.1, hN₀_iso, N₀.2.2, fun v hv hv0 ↦ ?_⟩
  by_contra hlt
  have hle : hammingNorm v ≤ d - 1 := by omega
  let p : ℙ E (Fin n → E) := Projectivization.mk E v hv0
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E v hv0
  have hp_B : p ∈ Bproj := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change hammingNorm (Projectivization.mk E v hv0).rep ≤ d - 1
    rw [← ha, Units.smul_def, hammingNorm_units_smul a v]
    exact hle
  have hp_orth : p.rep ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual N₀.1 := by
    change (Projectivization.mk E v hv0).rep ∈ _
    rw [← ha, Units.smul_def]
    exact Submodule.smul_mem _ _ hv
  have hN₀_le : N₀.1 ≤ (badMap ⟨p, hp_B⟩).1 := by
    refine le_inf N₀.2.1 ?_
    rw [le_galoisDual_eqLocusFieldAlgEquiv_comm hσ.involutive, Submodule.span_singleton_le_iff_mem]
    exact hp_orth
  have hN₀_eq : N₀ = badMap ⟨p, hp_B⟩ := by
    ext1
    exact Submodule.eq_of_le_of_finrank_eq hN₀_le (N₀.2.2.trans (badMap ⟨p, hp_B⟩).2.2.symm)
  exact hN₀_notBad (Finset.mem_image.mpr ⟨⟨p, hp_B⟩, Finset.mem_univ _, hN₀_eq.symm⟩)

/-- **Classical Hermitian dual-containing Gilbert–Varshamov theorem** (cleared-denominator `ℕ`
form): over a finite field `E` with a quadratic involution `σ` and fixed subfield of size `q`,
if `2 ≤ k`, `k < n`, `n % 2 = k % 2`, `2 ≤ d`, and
`∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i < q ^ (n - k + 2) - 1`, then there exists
an `[n, (n + k) / 2]_{q^2}` linear code `C ≤ Fin n → E` containing its Hermitian dual (`C^{\perp_h}
≤ C`) of minimum Hamming distance at least `d`. -/
theorem exists_hermitian_dualContaining_code_gv [DecidableEq E]
    {n k d : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hpar : n % 2 = k % 2) (hd : 2 ≤ d)
    (hgv : ∑ i ∈ Finset.Icc 1 (d - 1),
      (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 - 1) ^ i * n.choose i <
        Nat.card (σ.eqLocusField (RingHom.id E)) ^ (n - k + 2) - 1) :
    ∃ C : Submodule E (Fin n → E),
      Module.finrank E C = (n + k) / 2 ∧
      2 * Module.finrank E C - n = k ∧
      (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual C ≤ C ∧
      ∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v := by
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  let r := (n - k) / 2
  have hr_le : r ≤ n / 2 := by omega
  obtain ⟨M₀, hM₀_iso, hM₀_dim, hM₀_avoid⟩ :=
    exists_maximal_isotropic_dual_avoiding_ball (σ := σ) hk hkn hpar hgv
  -- Inductively descend `s` steps from `n / 2` to `n / 2 - s` for any `s ≤ n / 2 - r`.
  have hdesc : ∀ s ≤ n / 2 - r,
      ∃ M : Submodule E (Fin n → E),
        M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2 - s ∧
        ∀ v ∈ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M,
          v ≠ 0 → d ≤ hammingNorm v := by
    intro s hs
    induction s with
    | zero =>
      exact ⟨M₀, hM₀_iso, by simpa using hM₀_dim, hM₀_avoid⟩
    | succ s ih =>
      obtain ⟨M_s, hMs_iso, hMs_dim, hMs_avoid⟩ := ih (Nat.le_of_succ_le hs)
      have ht_ge : r + 1 ≤ n / 2 - s := by
        have h1 : s + 1 ≤ n / 2 - r := hs
        have h2 : r + (s + 1) ≤ n / 2 := by
          have := Nat.add_le_of_le_sub hr_le h1
          simpa only [Nat.add_comm] using this
        exact Nat.le_sub_of_add_le (by omega)
      have h2t_ge : n - k + 2 ≤ 2 * (n / 2 - s) := by
        have hnr : 2 * r = n - k := by omega
        omega
      have hgv_t : ∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i <
          q ^ (2 * (n / 2 - s)) - 1 :=
        lt_of_lt_of_le hgv (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h2t_ge) 1)
      obtain ⟨N, _, hN_iso, hN_dim, hN_avoid⟩ :=
        exists_hyperplane_dual_avoiding_ball (σ := σ) (by omega) hd M_s hMs_iso hMs_dim hMs_avoid
          hgv_t
      exact ⟨N, hN_iso, by omega, hN_avoid⟩
  obtain ⟨D, hD_iso, hD_dim, hD_avoid⟩ := hdesc (n / 2 - r) le_rfl
  have hD_dim' : Module.finrank E D = r := hD_dim.trans (Nat.sub_sub_self hr_le)
  let C := (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual D
  have hdual_C : (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual C = D :=
    RingEquiv.galoisDual_galoisDual (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E)
      hσ.involutive D
  have hC_dim : Module.finrank E C = (n + k) / 2 := by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual
      (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E) D
    rw [Fintype.card_fin] at hsum
    change Module.finrank E D + Module.finrank E C = n at hsum
    rw [hD_dim'] at hsum
    omega
  refine ⟨C, hC_dim, by omega, ?_, ?_⟩
  · rw [hdual_C]
    exact hD_iso
  · intro v hv hv0
    exact le_trans (Nat.le_refl d) (hD_avoid v hv hv0)

/-- **Classical Hermitian dual-containing Gilbert–Varshamov theorem** (fractional `ℝ` form). -/
theorem exists_hermitian_dualContaining_code_gv_real [DecidableEq E]
    {n k d : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hpar : n % 2 = k % 2) (hd : 2 ≤ d)
    (hgv : ∑ i ∈ Finset.Icc 1 (d - 1),
      ((Nat.card (σ.eqLocusField (RingHom.id E)) : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ) <
        ((Nat.card (σ.eqLocusField (RingHom.id E)) : ℝ) ^ (n - k + 2) - 1) /
          ((Nat.card (σ.eqLocusField (RingHom.id E)) : ℝ) ^ 2 - 1)) :
    ∃ C : Submodule E (Fin n → E),
      Module.finrank E C = (n + k) / 2 ∧
      2 * Module.finrank E C - n = k ∧
      (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual C ≤ C ∧
      ∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v := by
  have hq : 2 ≤ Nat.card (σ.eqLocusField (RingHom.id E)) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  exact exists_hermitian_dualContaining_code_gv hk hkn hpar hd
    ((quantum_gv_nat_iff_real hq).mpr hgv)

end HermitianGV

/-! ### 4. Feng–Ma Finite Quantum Gilbert–Varshamov Bound and Concrete Witness -/

section QuantumGV

/-- **Feng–Ma Finite Quantum Gilbert–Varshamov Bound** (cleared-denominator `ℕ` form): over any
finite field `F` of characteristic `p` with `q = Fintype.card F` and trace-dual `ZMod p`-bases
`(α, β)`, if `2 ≤ k`, `k < n`, `n % 2 = k % 2`, `2 ≤ d`, and
`∑ i ∈ Finset.Icc 1 (d - 1), (q ^ 2 - 1) ^ i * n.choose i < q ^ (n - k + 2) - 1`, then there exists
a pure `[[n, k, d]]_q` stabilizer quantum error-correcting code. -/
theorem exists_isPureQECC_of_quantum_gv {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {n k d : ℕ}
    (hk : 2 ≤ k) (hkn : k < n) (hpar : n % 2 = k % 2) (hd : 2 ≤ d)
    (hgv : ∑ i ∈ Finset.Icc 1 (d - 1),
      (Fintype.card F ^ 2 - 1) ^ i * n.choose i < Fintype.card F ^ (n - k + 2) - 1) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsPureQECC α β Q k d := by
  classical
  let m := Module.finrank (ZMod p) F
  have hm_pos : 0 < m := Module.finrank_pos
  have hcard_F : Fintype.card F = p ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card p]
  let E := GaloisField p (m * 2)
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  have hm2_ne : m * 2 ≠ 0 := by omega
  have hcard_E : Nat.card E = p ^ (m * 2) := GaloisField.card p (m * 2) hm2_ne
  let σ : E →+* E := iterateFrobenius E p m
  let _ : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hcard_E
  let K := σ.eqLocusField (RingHom.id E)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  let _ : Algebra (ZMod p) K := ZMod.algebraOfModule p K
  have hcard_K_nat : Nat.card K = Fintype.card F := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
    have hpow : p ^ (m * 2) = (p ^ m) ^ 2 := by rw [pow_mul]
    rw [hcard_E, hpow, ← hcard_F] at hsq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq.symm
  have hcard_FK : Fintype.card F = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card (α := K), hcard_K_nat]
  have hgv_K : ∑ i ∈ Finset.Icc 1 (d - 1),
      (Nat.card K ^ 2 - 1) ^ i * n.choose i < Nat.card K ^ (n - k + 2) - 1 := by
    simpa only [hcard_K_nat] using hgv
  obtain ⟨C, _, hk_dim, hdual, hdist⟩ :=
    exists_hermitian_dualContaining_code_gv (σ := σ) hk hkn hpar hd hgv_K
  let _ : Algebra.IsQuadraticExtension K E :=
    FiniteField.IsQuadraticInvolution.isQuadraticExtension_eqLocusField (σ := σ)
  let σ_alg : E ≃ₐ[K] E := σ.eqLocusFieldAlgEquiv
    (FiniteField.IsQuadraticInvolution.involutive (σ := σ))
  have hσ_ne_one : σ_alg ≠ 1 :=
    (RingHom.eqLocusFieldAlgEquiv_ne_one_iff σ _).mpr
      (FiniteField.IsQuadraticInvolution.ne_id (σ := σ))
  let e : F ≃ₐ[ZMod p] K := FiniteField.algEquivOfCardEq p hcard_FK
  have hαβ_K : FiniteField.IsTraceDualBasis p (α.map e.toLinearEquiv) (β.map e.toLinearEquiv) :=
    (isTraceDualBasis_map_algEquiv_iff e α β).mpr hαβ
  obtain ⟨Q, hQ⟩ :=
    exists_isPureQECC_of_galoisDual_le hαβ_K σ_alg hσ_ne_one C hdual hdist
  rw [hk_dim, isPureQECC_map_algEquiv_iff e α β Q k d] at hQ
  exact ⟨Q, hQ⟩

/-- **Feng–Ma Finite Quantum Gilbert–Varshamov Bound** (fractional `ℝ` form): over any finite field
`F` of characteristic `p` with `q = Fintype.card F` and trace-dual `ZMod p`-bases `(α, β)`, if
`2 ≤ k`, `k < n`, `n % 2 = k % 2`, `2 ≤ d`, and
`∑ i ∈ Finset.Icc 1 (d - 1), ((q : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ) <
  ((q : ℝ) ^ (n - k + 2) - 1) / ((q : ℝ) ^ 2 - 1)`,
then there exists a pure `[[n, k, d]]_q` stabilizer quantum error-correcting code. -/
theorem feng_ma_quantum_gv_bound {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {n k d : ℕ}
    (hk : 2 ≤ k) (hkn : k < n) (hpar : n % 2 = k % 2) (hd : 2 ≤ d)
    (hgv : ∑ i ∈ Finset.Icc 1 (d - 1),
      ((Fintype.card F : ℝ) ^ 2 - 1) ^ (i - 1) * (n.choose i : ℝ) <
        ((Fintype.card F : ℝ) ^ (n - k + 2) - 1) / ((Fintype.card F : ℝ) ^ 2 - 1)) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsPureQECC α β Q k d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact exists_isPureQECC_of_quantum_gv hαβ hk hkn hpar hd ((quantum_gv_nat_iff_real hq).mpr hgv)

/-- Concrete non-vacuous witness (`q = 2, n = 10, k = 2, d = 3`): since
`∑_{i=1}^2 (4 - 1)^{i - 1} C(10, i) = 10 + 3 * 45 = 145 < 341 = (2^{10} - 1) / 3`,
`feng_ma_quantum_gv_bound` guarantees a pure `[[10, 2, 3]]_2` stabilizer QECC on
`EuclideanSpace ℂ (Fin 10 → Unit → ZMod 2)`. -/
theorem exists_pure_qecc_ten_two_three_zmod_two :
    let α₂ := Module.Basis.singleton Unit (ZMod 2)
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 10 → Unit → ZMod 2)),
      IsPureQECC α₂ α₂ Q 2 3 := by
  let α₂ := Module.Basis.singleton Unit (ZMod 2)
  have hαβ : FiniteField.IsTraceDualBasis 2 α₂ α₂ := by
    rw [FiniteField.isTraceDualBasis_def]
    intro i j
    cases i; cases j
    simp [α₂]
  refine feng_ma_quantum_gv_bound hαβ (by decide) (by decide) (by decide) (by decide) ?_
  rw [ZMod.card 2]
  have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  have hc1 : Nat.choose 10 1 = 10 := by decide
  have hc2 : Nat.choose 10 2 = 45 := by decide
  rw [hIcc, Finset.sum_pair (by decide), hc1, hc2]
  norm_num

end QuantumGV

end PaperLib.QuantumCoding
