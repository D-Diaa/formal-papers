module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.PeterssonUnfolding
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ClassFieldHecke.RademacherExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.Petersson.Eigenbasis

/-!
# Kloosterman-Side Unfolding and the General-Level Petersson Trace Formula

Constructs the Nebentypus-twisted Kloosterman–Bessel expansion of the level-$N$, weight-$k$
holomorphic Poincaré series $P_{k,\chi,m}^{(N)} \in S_k(\Gamma_0(N), \chi)$ for $N \ge 1$,
$k \ge 3$, $m \ge 1$, and $\chi(-1) = (-1)^k$, and combines it with
`PaperLib.ModularForm.qExpansion_coeff_poincareSeriesGamma0Char_eq_spectral` to prove the full
general-level Nebentypus Petersson trace formula under standard Lean axioms.

## Main definitions

- `PaperLib.ModularForm.peterssonCharKloostermanSum`,
  `PaperLib.ModularForm.peterssonCharKloostermanTerm`: level-$N$ Nebentypus-twisted Kloosterman
  sum $S_\chi(m, n; c)$ ($0$ if $c = 0$ or $N \nmid c$) and Bessel-weighted Petersson summand.

## Main results

- `PaperLib.ModularForm.summable_norm_peterssonCharKloostermanTerm`: absolute convergence of the
  Petersson Kloosterman--Bessel series for $k \ge 3$.
- `PaperLib.ModularForm.qExpansion_coeff_poincareSeriesGamma0Char_eq_kloosterman`:
  Kloosterman--Bessel series identity for the $n$-th Fourier coefficient of $P_{k,\chi,m}^{(N)}$.
- `PaperLib.ModularForm.petersson_trace_formula_of_basis`,
  `PaperLib.ModularForm.petersson_trace_formula_diag_of_basis`,
  `PaperLib.ModularForm.petersson_trace_formula_levelOne_of_basis`: the general-level Nebentypus
  Petersson trace formula, diagonal specialization, and level-one specialization proved under
  standard Lean axioms.
- `PaperLib.ModularForm.exists_fin_peterssonOrthonormalBasis`: general non-emptiness of finite
  Petersson orthonormal bases.

## References

- H. Petersson, "Über die Entwicklungskoeffizienten der automorphen Formen", *Acta Math.* **58**
  (1932), 169–215.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**, 2004.
-/

public section

open Complex CongruenceSubgroup Filter Function MeasureTheory Set
open Matrix hiding one_zpow zpow_neg
open Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Real Topology

namespace PaperLib.ModularForm

open PaperLib.ModularForm

/-! ### 1. Nebentypus Kloosterman Sums and Petersson Summands -/

/-- Nebentypus-twisted Kloosterman sum $S_\chi(m, n; c)$ at level $N$ ($0$ if $c = 0$ or
$N \nmid c$). -/
@[expose]
noncomputable def peterssonCharKloostermanSum {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) : ℕ → ℂ
  | 0 => 0
  | c + 1 => if h : N ∣ c + 1 then ∑ x : (ZMod (c + 1))ˣ,
      χ⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
        ZMod.stdExpChar (c + 1) ((m : ZMod (c + 1)) * ↑x⁻¹ + (n : ZMod (c + 1)) * x) else 0

@[simp, grind =]
theorem peterssonCharKloostermanSum_zero {N : ℕ} (χ : MulChar (ZMod N) ℂ) (m n : ℤ) :
    peterssonCharKloostermanSum χ m n 0 = 0 := rfl

theorem peterssonCharKloostermanSum_succ {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) (c : ℕ) :
    peterssonCharKloostermanSum χ m n (c + 1) =
      if h : N ∣ c + 1 then ∑ x : (ZMod (c + 1))ˣ,
        χ⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
          ZMod.stdExpChar (c + 1)
            ((m : ZMod (c + 1)) * ↑x⁻¹ + (n : ZMod (c + 1)) * (x : ZMod (c + 1)))
      else 0 := rfl

/-- Explicit unit-sum formula for `peterssonCharKloostermanSum` at nonzero modulus `c`. -/
theorem peterssonCharKloostermanSum_eq_sum {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) (c : ℕ) [NeZero c] :
    peterssonCharKloostermanSum χ m n c =
      if h : N ∣ c then ∑ x : (ZMod c)ˣ,
        χ⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
          ZMod.stdExpChar c ((m : ZMod c) * ↑x⁻¹ + (n : ZMod c) * (x : ZMod c))
      else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne c)
  rfl

theorem peterssonCharKloostermanSum_of_not_dvd {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) {c : ℕ} (hc : ¬ N ∣ c) :
    peterssonCharKloostermanSum χ m n c = 0 := by
  rcases c with _ | k
  · exact absurd (dvd_zero N) hc
  · simp [peterssonCharKloostermanSum_succ, hc]

/-- Specialization of `peterssonCharKloostermanSum` at `χ = 1` to `Int.kloostermanSum`. -/
theorem peterssonCharKloostermanSum_one {N : ℕ} (m n : ℤ) (c : ℕ) [NeZero c] :
    peterssonCharKloostermanSum (1 : MulChar (ZMod N) ℂ) m n c =
      if N ∣ c then Int.kloostermanSum m n c else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne c)
  rw [peterssonCharKloostermanSum_succ]
  split_ifs with h
  · rw [Int.kloostermanSum_eq_sum, inv_one]
    refine Fintype.sum_equiv (Equiv.inv (ZMod (k + 1))ˣ) _ _ fun x ↦ ?_
    change (1 : MulChar (ZMod N) ℂ)
      (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x : ZMod N) * _ = _
    rw [MulChar.one_apply (Units.isUnit _), one_mul]
    simp [Equiv.inv_apply]
  · rfl

/-- Level-one specialization of `peterssonCharKloostermanSum` to `Int.kloostermanSum`. -/
theorem peterssonCharKloostermanSum_levelOne (χ : (ZMod 1)ˣ →* ℂˣ)
    (m n : ℤ) (c : ℕ) [NeZero c] :
    peterssonCharKloostermanSum (MulChar.ofUnitHom χ) m n c = Int.kloostermanSum m n c := by
  have hχ : MulChar.ofUnitHom χ = (1 : MulChar (ZMod 1) ℂ) := by
    ext x
    simp [Subsingleton.elim x 1]
  rw [hχ, peterssonCharKloostermanSum_one, ite_eq_left (one_dvd c)]

/-- Twisted symmetry $S_\chi(m, n; c) = S_{\chi^{-1}}(n, m; c)$. -/
theorem peterssonCharKloostermanSum_comm {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) (c : ℕ) :
    peterssonCharKloostermanSum χ m n c = peterssonCharKloostermanSum χ⁻¹ n m c := by
  rcases c with _ | k
  · rfl
  · rw [peterssonCharKloostermanSum_succ, peterssonCharKloostermanSum_succ]
    split_ifs with h
    · rw [inv_inv]
      refine Fintype.sum_equiv (Equiv.inv (ZMod (k + 1))ˣ) _ _ fun x ↦ ?_
      let u : (ZMod N)ˣ := Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x
      have hu : (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom (Equiv.inv _ x) : ZMod N) =
          ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        simp [u, Equiv.inv_apply]
      have hc : χ⁻¹ (u : ZMod N) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        rw [MulChar.inv_apply_eq_inv']
        exact (eq_inv_of_mul_eq_one_right (by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])).symm
      change χ⁻¹ (u : ZMod N) * _ =
        χ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom (Equiv.inv _ x) : ZMod N) * _
      rw [hu, hc]
      simp [Equiv.inv_apply, add_comm]
    · rfl

private lemma mulChar_ofUnitHom_inv_coe {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    (MulChar.ofUnitHom χ)⁻¹ (u : ZMod N) = ((χ⁻¹ u : ℂˣ) : ℂ) := by
  rw [MulChar.inv_apply_eq_inv', MulChar.ofUnitHom_coe, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val]

/-- Trivial modulus bound `‖peterssonCharKloostermanSum (MulChar.ofUnitHom χ) m n c‖ ≤ c`. -/
theorem norm_peterssonCharKloostermanSum_le {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (m n : ℤ) (c : ℕ) :
    ‖peterssonCharKloostermanSum (MulChar.ofUnitHom χ) m n c‖ ≤ c := by
  rcases c with _ | k
  · simp
  · rw [peterssonCharKloostermanSum_succ]
    split_ifs with h
    · refine (norm_sum_le _ _).trans ?_
      have ht : ∀ x : (ZMod (k + 1))ˣ,
          ‖(MulChar.ofUnitHom χ)⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
            ZMod.stdExpChar (k + 1)
              ((m : ZMod (k + 1)) * ↑x⁻¹ + (n : ZMod (k + 1)) * (x : ZMod (k + 1)))‖ ≤ 1 :=
        fun x ↦ by
          rw [norm_mul, ZMod.norm_stdExpChar, mul_one, mulChar_ofUnitHom_inv_coe]
          exact (Complex.norm_eq_one_of_pow_eq_one (by
            norm_cast
            rw [← map_pow, pow_card_eq_one, map_one, Units.val_one]) Fintype.card_pos.ne').le
      have hc : (Fintype.card (ZMod (k + 1))ˣ : ℝ) ≤ (k + 1 : ℕ) := by
        exact_mod_cast (Fintype.card_le_of_injective Units.val Units.val_injective).trans_eq
          (ZMod.card _)
      exact ((Finset.sum_le_sum fun x _ ↦ ht x).trans_eq (by simp)).trans hc
    · simp only [norm_zero]
      positivity

/-- The $c$-th Petersson Kloosterman–Bessel summand of weight $k$ and level $N$. -/
@[expose]
noncomputable def peterssonCharKloostermanTerm {N : ℕ} (k : ℕ) (χ : MulChar (ZMod N) ℂ)
    (m n c : ℕ) : ℂ :=
  (peterssonCharKloostermanSum χ (m : ℤ) (n : ℤ) c / (c : ℂ)) *
    (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c) : ℂ)

theorem peterssonCharKloostermanTerm_def {N : ℕ} (k : ℕ) (χ : MulChar (ZMod N) ℂ)
    (m n c : ℕ) :
    peterssonCharKloostermanTerm k χ m n c =
      (peterssonCharKloostermanSum χ (m : ℤ) (n : ℤ) c / (c : ℂ)) *
        (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c) : ℂ) := by
  unfold peterssonCharKloostermanTerm; rfl

@[simp, grind =]
theorem peterssonCharKloostermanTerm_zero {N : ℕ} (k : ℕ) (χ : MulChar (ZMod N) ℂ)
    (m n : ℕ) : peterssonCharKloostermanTerm k χ m n 0 = 0 := by
  simp [peterssonCharKloostermanTerm_def]

/-- Unconditional absolute convergence of the Petersson Kloosterman–Bessel series (`3 ≤ k`). -/
theorem summable_norm_peterssonCharKloostermanTerm {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Summable fun c : ℕ ↦ ‖peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c‖ := by
  let A : ℝ := 4 * Real.pi * Real.sqrt ((m : ℝ) * n)
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := (A / 2) ^ ((k : ℝ) - 1) / Real.Gamma k
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < k))).le
  refine ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun c ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc0
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_re : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    rw [peterssonCharKloostermanTerm_def, norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := Real.abs_besselJ_le_div_Gamma (ν := (k : ℝ) - 1) (x := A / c)
      (by linarith) (div_pos hA hc_pos)
    rw [show (k : ℝ) - 1 + 1 = (k : ℝ) by ring,
      show A / (c : ℝ) / 2 = (A / 2) * (c : ℝ)⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hc_pos.le), Real.inv_rpow hc_pos.le] at h1
    refine (mul_le_mul ((div_le_one hc_pos).mpr (norm_peterssonCharKloostermanSum_le χ m n c))
      (h1.trans ?_) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [div_eq_mul_inv, mul_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.rpow_natCast (c : ℝ) 2]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos 2) (Real.rpow_le_rpow_of_exponent_le hc1 hk_re)

/-! ### 2. Positive-`c` Bottom-Row Decomposition and Fiber Integration -/

private noncomputable def posGamma0Equiv (N : ℕ) :
    (Σ q : {c : ℕ // 1 ≤ c ∧ N ∣ c}, (ZMod q.1)ˣ × ℤ) ≃
      {v : gamma0BottomRow N // 0 < v.1 0} where
  toFun p :=
    let c : ℕ := p.1.1
    let hc1 : 1 ≤ c := p.1.2.1
    let hNc : N ∣ c := p.1.2.2
    let u : (ZMod c)ˣ := p.2.1
    let M : ℤ := p.2.2
    let h : ℕ := (u : ZMod c).val
    have : NeZero c := ⟨by omega⟩
    have hcop_nat : Nat.Coprime h c := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit
    have hcop_int : IsCoprime (c : ℤ) (M * (c : ℤ) + (h : ℤ)) := by
      have h1 : IsCoprime (c : ℤ) (h : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat.symm
      simpa [add_comm, mul_comm] using h1.add_mul_right_right M
    have hdvd : (N : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hNc
    ⟨⟨![(c : ℤ), M * (c : ℤ) + (h : ℤ)], ⟨hdvd, hcop_int⟩⟩,
      Nat.cast_pos.mpr (by omega)⟩
  invFun v :=
    let c : ℕ := (v.1.1 0).toNat
    have hv0 : 0 < v.1.1 0 := v.2
    have hc1 : 1 ≤ c := by omega
    have hc_eq : (c : ℤ) = v.1.1 0 := by omega
    have hNc : N ∣ c := Int.natCast_dvd_natCast.mp (hc_eq.symm ▸ v.1.2.1)
    let d : ℤ := v.1.1 1
    let M : ℤ := d / (c : ℤ)
    let r : ℕ := (d % (c : ℤ)).toNat
    have hr_lt : r < c := by
      have hmod := Int.emod_lt_of_pos d (by positivity : (0 : ℤ) < (c : ℤ))
      have hnn := Int.emod_nonneg d (by positivity : (c : ℤ) ≠ 0)
      omega
    have hd_eq : M * (c : ℤ) + (r : ℤ) = d := by
      have hnn := Int.emod_nonneg d (by positivity : (c : ℤ) ≠ 0)
      have hdiv := Int.mul_ediv_add_emod d (c : ℤ)
      rw [mul_comm, Int.toNat_of_nonneg hnn]
      exact hdiv
    have hcop_r : Nat.Coprime r c := by
      have hcop := v.1.2.2
      change IsCoprime (v.1.1 0) d at hcop
      rw [← hc_eq, ← hd_eq] at hcop
      have h1 : IsCoprime (c : ℤ) (r : ℤ) := by
        simpa [add_comm, mul_comm] using hcop.add_mul_right_right (-M)
      exact (Nat.isCoprime_iff_coprime.mp h1).symm
    ⟨⟨c, hc1, hNc⟩, (((ZMod.isUnit_iff_coprime r c).mpr hcop_r).unit, M)⟩
  left_inv p := by
    rcases p with ⟨⟨c, hc1, hNc⟩, u, M⟩
    have : NeZero c := ⟨by omega⟩
    have hval_lt : (u : ZMod c).val < c := ZMod.val_lt _
    have hc_eq : ((c : ℤ).toNat) = c := Int.toNat_natCast c
    have hmod_eq : (M * (c : ℤ) + ((u : ZMod c).val : ℤ)) % (c : ℤ) =
        ((u : ZMod c).val : ℤ) := by
      rw [Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hval_lt)]
    have hdiv_eq : (M * (c : ℤ) + ((u : ZMod c).val : ℤ)) / (c : ℤ) = M := by
      rw [Int.mul_add_ediv_right _ _ (by positivity),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hval_lt), add_zero]
    have hpair : ∀ {q₁ q₂ : {c : ℕ // 1 ≤ c ∧ N ∣ c}} (hq : q₁ = q₂) {r₁ : ℕ}
        (hcop₁ : Nat.Coprime r₁ q₁.1) {u₂ : (ZMod q₂.1)ˣ} {M₁ M₂ : ℤ},
        r₁ = (u₂ : ZMod q₂.1).val → M₁ = M₂ →
        HEq ((((ZMod.isUnit_iff_coprime r₁ q₁.1).mpr hcop₁).unit), M₁) (u₂, M₂) := by
      intro q₁ q₂ hq r₁ hcop₁ u₂ M₁ M₂ hr hM
      subst hq
      have : NeZero q₁.1 := ⟨by have := q₁.2.1; omega⟩
      simp only [heq_eq_eq]
      refine Prod.ext (Units.ext ?_) hM
      simp only [IsUnit.unit_spec, hr, ZMod.natCast_zmod_val]
    dsimp only
    have hq : (⟨(![(c : ℤ), M * (c : ℤ) + ((u : ZMod c).val : ℤ)] 0).toNat,
        (by simp; omega : 1 ≤ (![(c : ℤ), M * (c : ℤ) + ((u : ZMod c).val : ℤ)] 0).toNat),
        (by simp [hc_eq, hNc])⟩ : {c : ℕ // 1 ≤ c ∧ N ∣ c}) = ⟨c, hc1, hNc⟩ :=
      Subtype.ext (by simp [hc_eq])
    refine Sigma.ext hq ?_
    apply hpair hq
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc_eq, hmod_eq, Int.toNat_natCast]
      exact (ZMod.isUnit_iff_coprime _ _).mp (by simp)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc_eq, hmod_eq, Int.toNat_natCast]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc_eq]
      exact hdiv_eq
  right_inv v := by
    ext i
    have hv0 : 0 < v.1.1 0 := v.2
    let c : ℕ := (v.1.1 0).toNat
    have hc_eq : (c : ℤ) = v.1.1 0 := by omega
    have hc_ne : (c : ℤ) ≠ 0 := by omega
    have hnn := Int.emod_nonneg (v.1.1 1) hc_ne
    have hlt := Int.emod_lt_of_pos (v.1.1 1) (by omega : 0 < (c : ℤ))
    have hr_lt : (v.1.1 1 % (c : ℤ)).toNat < c := by omega
    fin_cases i
    · simpa [c] using hc_eq
    · change (v.1.1 1 / (c : ℤ)) * (c : ℤ) +
        (((IsUnit.unit _ : (ZMod c)ˣ) : ZMod c).val : ℤ) = v.1.1 1
      have : NeZero c := ⟨by omega⟩
      rw [IsUnit.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, Int.toNat_of_nonneg hnn]
      have hdiv := Int.mul_ediv_add_emod (v.1.1 1) (c : ℤ)
      linarith

private noncomputable def linePoint (x : ℝ) : ℍ := ⟨(x : ℂ) + I, by simp⟩

private lemma linePoint_mem_verticalStrip {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    linePoint x ∈ UpperHalfPlane.verticalStrip 1 1 := by
  refine ⟨?_, by simp [linePoint]⟩
  rw [show (linePoint x).re = x by simp [linePoint], abs_of_pos hx.1]
  exact hx.2

private lemma integral_exp_sub_mul_Ioc_eq_ite (m n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 1,
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((x : ℂ) + I))) =
      if m = n then 1 else 0 := by
  have hfun : (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((x : ℂ) + I))) =
      fun x : ℝ ↦ Complex.exp (2 * Real.pi * ((n : ℂ) - (m : ℂ))) *
        CircleMethod.stdExp (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) * x) := by
    ext x
    rw [← Complex.exp_add, CircleMethod.stdExp_def, ← Complex.exp_add]
    congr 1
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hmnC : (((((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) : ℂ) = (m : ℂ) - (n : ℂ) := by
      push_cast; rfl
    rw [Complex.ofReal_mul, hmnC]
    linear_combination 2 * (Real.pi : ℂ) * ((m : ℂ) - (n : ℂ)) * hI2
  rw [hfun, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    CircleMethod.integral_stdExp_intCast_mul ((m : ℤ) - (n : ℤ))]
  by_cases hmn : m = n
  · subst hmn
    simp
  · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hne]

private lemma gamma0BottomRowUnit_posGamma0Equiv {N : ℕ}
    (q : {c : ℕ // 1 ≤ c ∧ N ∣ c}) (u : (ZMod q.1)ˣ) (M : ℤ) :
    gamma0BottomRowUnit (posGamma0Equiv N ⟨q, u, M⟩).1 =
      Units.map (ZMod.castHom q.2.2 (ZMod N)).toMonoidHom u := by
  ext
  rw [coe_gamma0BottomRowUnit]
  have hv1 : (posGamma0Equiv N ⟨q, u, M⟩).1.1 1 = M * (q.1 : ℤ) + ((u : ZMod q.1).val : ℤ) := rfl
  rw [hv1]
  have hc0 : ((q.1 : ℕ) : ZMod N) = 0 := by
    rw [← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd_natCast.mpr q.2.2
  have : NeZero q.1 := ⟨by have := q.2.1; omega⟩
  push_cast
  rw [hc0, mul_zero, zero_add]
  simp [ZMod.castHom_apply]

private lemma single_poincareGamma0_fiber_integral {N k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (q : {c : ℕ // 1 ≤ c ∧ N ∣ c}) (u : (ZMod q.1)ˣ) :
    HasSum
      (fun M : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareSummandGamma0 k χ m (posGamma0Equiv N ⟨q, u, M⟩).1 (linePoint x))
      (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
        (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
        (((MulChar.ofUnitHom χ)⁻¹
            (Units.map (ZMod.castHom q.2.2 (ZMod N)).toMonoidHom u) *
            ZMod.stdExpChar q.1
              ((m : ZMod q.1) * ↑u⁻¹ + (n : ZMod q.1) * (u : ZMod q.1))) / (q.1 : ℂ) *
          (Real.besselJ ((k : ℝ) - 1)
            (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (q.1 : ℝ)) : ℂ))) := by
  let c : ℕ := q.1
  have hc1 : 1 ≤ c := q.2.1
  have hNc : N ∣ c := q.2.2
  have : NeZero c := ⟨by omega⟩
  let h : ℕ := (u : ZMod c).val
  let a : ℕ := ((u⁻¹ : (ZMod c)ˣ) : ZMod c).val
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd : (c : ℤ) ∣ (a : ℤ) * (h : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [a, h]
    simp [Units.inv_mul]
  let b_int : ℤ := ((a : ℤ) * (h : ℤ) - 1) / (c : ℤ)
  have hdet0 : (a : ℤ) * (h : ℤ) - b_int * (c : ℤ) = 1 := by
    have hmul : (c : ℤ) * b_int = (a : ℤ) * (h : ℤ) - 1 := Int.mul_ediv_cancel' hdvd
    linarith
  let w : (ZMod N)ˣ := Units.map (ZMod.castHom hNc (ZMod N)).toMonoidHom u
  let χw : ℂ := (MulChar.ofUnitHom χ)⁻¹ (w : ZMod N)
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((y : ℂ) + I)) *
      (((c : ℂ) * ((y : ℂ) + I) + (h : ℂ)) ^ (-(k : ℤ)) *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((a : ℂ) / (c : ℂ) -
          1 / ((c : ℂ) * ((c : ℂ) * ((y : ℂ) + I) + (h : ℂ))))))
  have hshift : ∀ M : ℤ, ∀ x : ℝ,
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
        poincareSummandGamma0 k χ m (posGamma0Equiv N ⟨q, u, M⟩).1 (linePoint x) =
      χw * g (x + (M : ℝ)) := by
    intro M x
    let γM : SL(2, ℤ) :=
      ⟨!![(a : ℤ), (a : ℤ) * M + b_int; (c : ℤ), M * (c : ℤ) + (h : ℤ)], by
        rw [Matrix.det_fin_two_of]
        linear_combination hdet0⟩
    have hγM_eq :
        Complex.exp (2 * Real.pi * I * (m : ℂ) *
          ((liftGamma0 (posGamma0Equiv N ⟨q, u, M⟩).1 • linePoint x : ℍ) : ℂ)) =
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((γM • linePoint x : ℍ) : ℂ)) := by
      rw [Subgroup.smul_def]
      exact exp_two_pi_I_smul_eq_of_bottom_row
        (by simp [γM, posGamma0Equiv, c])
        (by simp [γM, posGamma0Equiv, c, h]) (m : ℤ) (linePoint x)
    have hγM_val : ((γM • linePoint x : ℍ) : ℂ) =
        (a : ℂ) / (c : ℂ) -
          1 / ((c : ℂ) * ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ))) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [γM, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, linePoint, UpperHalfPlane.coe_mk]
      have hden_eq : ((c : ℤ) : ℂ) * ((x : ℂ) + I) + ((M * (c : ℤ) + (h : ℤ) : ℤ) : ℂ) =
          (c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ) := by
        push_cast; ring
      have hden_ne : (c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ) ≠ 0 := by
        rw [← hden_eq]
        have hd := UpperHalfPlane.denom_ne_zero γM (linePoint x)
        rw [ModularGroup.denom_apply] at hd
        simpa [γM, linePoint] using hd
      rw [hden_eq]
      apply mul_left_cancel₀ (mul_ne_zero hc_ne hden_ne)
      have h1 : (c : ℂ) * ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) *
          ((((a : ℤ) : ℂ) * ((x : ℂ) + I) + (((a : ℤ) * M + b_int : ℤ) : ℂ)) /
            ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ))) =
          (c : ℂ) * (((a : ℤ) : ℂ) * ((x : ℂ) + I) + (((a : ℤ) * M + b_int : ℤ) : ℂ)) := by
        rw [mul_assoc, mul_div_cancel₀ _ hden_ne]
      have h2 : (c : ℂ) * ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) *
          ((a : ℂ) / (c : ℂ) -
            1 / ((c : ℂ) * ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)))) =
          ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) * (a : ℂ) - 1 := by
        rw [mul_sub, mul_one_div_cancel (mul_ne_zero hc_ne hden_ne), mul_comm (c : ℂ), mul_assoc,
          mul_div_cancel₀ _ hc_ne]
      rw [h1, h2]
      have hdetC : (a : ℂ) * (h : ℂ) - (b_int : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet0
      push_cast
      linear_combination -hdetC
    have hexp_n : Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) =
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I)) := by
      rw [show -2 * (Real.pi : ℂ) * I * (n : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) =
          -2 * (Real.pi : ℂ) * I * (n : ℂ) * ((x : ℂ) + I) +
            ((-((n : ℤ) * M) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hpow_eq : (((posGamma0Equiv N ⟨q, u, M⟩).1.1 0 : ℂ) * (linePoint x : ℂ) +
          ((posGamma0Equiv N ⟨q, u, M⟩).1.1 1 : ℂ)) ^ (-(k : ℤ)) =
        ((c : ℂ) * (((x + (M : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) ^ (-(k : ℤ)) := by
      simp only [posGamma0Equiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        linePoint, UpperHalfPlane.coe_mk]
      congr 1; push_cast [c, h]; ring
    have hunit_eq : ((χ⁻¹ (gamma0BottomRowUnit (posGamma0Equiv N ⟨q, u, M⟩).1) : ℂˣ) : ℂ) =
        χw := by
      rw [gamma0BottomRowUnit_posGamma0Equiv]
      exact (mulChar_ofUnitHom_inv_coe χ w).symm
    rw [poincareSummandGamma0_def, hunit_eq, hpow_eq, hγM_eq, hγM_val, hexp_n]
    dsimp only [g]
    ring
  have hg_sub : ∀ t : ℝ, g (-t - (h : ℝ) / (c : ℝ)) =
      (c : ℂ) ^ (-(k : ℤ)) * I ^ (-(k : ℤ)) *
        Complex.exp (2 * Real.pi * I * (((m : ℂ) * (a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) *
        (Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
            ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
          (1 + (t : ℂ) * I) ^ k) := fun t ↦ by
    dsimp only [g]
    have hlin : (c : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I) + (h : ℂ) =
        (c : ℂ) * I * (1 + (t : ℂ) * I) := by
      push_cast
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      field_simp [hc_ne]
      linear_combination -(c : ℂ) * (t : ℂ) * hI2
    have hpowk : ((c : ℂ) * I * (1 + (t : ℂ) * I)) ^ (-(k : ℤ)) =
        (c : ℂ) ^ (-(k : ℤ)) * I ^ (-(k : ℤ)) * ((1 + (t : ℂ) * I) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, mul_pow, mul_pow,
        mul_inv, mul_inv]
    rw [hlin, hpowk]
    have hexp_comb :
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I)) *
          Complex.exp (2 * Real.pi * I * (m : ℂ) * ((a : ℂ) / (c : ℂ) -
            1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I))))) =
        Complex.exp (2 * Real.pi * I * (((m : ℂ) * (a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) *
          Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
            ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hden := TauCeti.RademacherProof.one_add_mul_I_ne_zero t
      have h1 : 2 * (Real.pi : ℂ) * I * (m : ℂ) *
          (1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I)))) =
          ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I) := by
        push_cast
        field_simp [hc_ne, hden, Complex.I_ne_zero]
      have h2 : -2 * (Real.pi : ℂ) * I * (n : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I) =
          2 * Real.pi * I * ((n : ℂ) * (h : ℂ) / (c : ℂ)) +
            ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) := by
        push_cast
        linear_combination -2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I_sq
      rw [h2, mul_sub, h1]
      ring
    calc Complex.exp (-2 * Real.pi * I * (n : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I)) *
          ((c : ℂ) ^ (-(k : ℤ)) * I ^ (-(k : ℤ)) * ((1 + (t : ℂ) * I) ^ k)⁻¹ *
            Complex.exp (2 * Real.pi * I * (m : ℂ) * ((a : ℂ) / (c : ℂ) -
              1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I))))))
        = (c : ℂ) ^ (-(k : ℤ)) * I ^ (-(k : ℤ)) *
            (Complex.exp (-2 * Real.pi * I * (n : ℂ) *
                (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I)) *
              Complex.exp (2 * Real.pi * I * (m : ℂ) * ((a : ℂ) / (c : ℂ) -
                1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I)))))) *
            ((1 + (t : ℂ) * I) ^ k)⁻¹ := by ring
      _ = (c : ℂ) ^ (-(k : ℤ)) * I ^ (-(k : ℤ)) *
            Complex.exp (2 * Real.pi * I * (((m : ℂ) * (a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) *
            (Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
                ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
              (1 + (t : ℂ) * I) ^ k) := by
          rw [hexp_comb, div_eq_mul_inv]; ring
  have hg_int : Integrable g := by
    have hsub_int : Integrable (fun t : ℝ ↦ g (-t - (h : ℝ) / (c : ℝ))) := by
      simp_rw [hg_sub]
      refine Integrable.const_mul ?_ _
      have hcont : Continuous (fun t : ℝ ↦
          Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
              ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
            (1 + (t : ℂ) * I) ^ k) := by
        refine Continuous.div (Complex.continuous_exp.comp (Continuous.sub (by fun_prop)
          (Continuous.div continuous_const (by fun_prop) fun t ↦
            TauCeti.RademacherProof.one_add_mul_I_ne_zero t)))
          (by fun_prop) fun t ↦ pow_ne_zero k (TauCeti.RademacherProof.one_add_mul_I_ne_zero t)
      refine (integrable_inv_one_add_sq.const_mul (Real.exp (2 * Real.pi * (n : ℝ)))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_div, Complex.norm_exp, div_eq_mul_inv, ← norm_inv]
      have hre : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
          ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)).re ≤
          2 * Real.pi * (n : ℝ) := by
        rw [Complex.sub_re]
        have h1 : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I)).re =
            2 * Real.pi * (n : ℝ) := by simp
        have h2 : 0 ≤ (((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) /
            (1 + (t : ℂ) * I)).re := by
          rw [div_eq_mul_inv, show (1 + (t : ℂ) * I)⁻¹ =
              ((1 - (t : ℂ) * I) / (((1 + t ^ 2 : ℝ) : ℂ))) by
            have hden := TauCeti.RademacherProof.one_add_mul_I_ne_zero t
            have hne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0)
            field_simp [hden, hne]
            push_cast
            have hI2 := Complex.I_sq
            linear_combination (t : ℂ) ^ 2 * hI2]
          have hre_div : (((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) *
              ((1 - (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ))).re =
              (2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2) / (1 + t ^ 2) := by
            rw [show ((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) *
                ((1 - (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ)) =
                (((2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) *
                  (1 - (t : ℂ) * I) by push_cast; ring,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            simp
          rw [hre_div]
          positivity
        linarith
      have hinvk := TauCeti.RademacherProof.norm_inv_one_add_mul_I_pow_le (m := k) (by omega) t
      rw [← inv_pow]
      exact mul_le_mul (Real.exp_le_exp.mpr hre) hinvk (norm_nonneg _) (Real.exp_nonneg _)
    have hneg : Integrable (fun y : ℝ ↦ g (y - (h : ℝ) / (c : ℝ))) := by
      simpa [sub_eq_add_neg] using hsub_int.comp_neg
    simpa [sub_add_cancel] using hneg.comp_add_right ((h : ℝ) / (c : ℝ))
  have hcover : (⋃ M : ℤ, Set.Ioc (M : ℝ) ((M : ℝ) + 1)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈y⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one y; push_cast; linarith
    · have := Int.le_ceil y; push_cast; linarith
  have hdisj : Pairwise (Disjoint on fun M : ℤ ↦ Set.Ioc (M : ℝ) ((M : ℝ) + 1)) := by
    intro M₁ M₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Ioc] at hy1 hy2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (M₁ : ℝ) + 1 ≤ (M₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
    · have : (M₂ : ℝ) + 1 ≤ (M₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  have hiU := MeasureTheory.hasSum_integral_iUnion (f := g) (μ := volume)
    (fun _ ↦ measurableSet_Ioc) hdisj (by rw [hcover]; exact hg_int.integrableOn)
  rw [hcover, MeasureTheory.setIntegral_univ] at hiU
  have heval : ∫ y : ℝ, g y =
      2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
        (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
        (ZMod.stdExpChar c ((m : ZMod c) * ↑u⁻¹ + (n : ZMod c) * (u : ZMod c)) / (c : ℂ) *
          (Real.besselJ ((k : ℝ) - 1)
            (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ)) : ℂ)) := by
    have hchg : ∫ y : ℝ, g y = ∫ t : ℝ, g (-t - (h : ℝ) / (c : ℝ)) := by
      have h1 : ∫ y : ℝ, g y = ∫ y : ℝ, g (y - (h : ℝ) / (c : ℝ)) :=
        (MeasureTheory.integral_sub_right_eq_self g ((h : ℝ) / (c : ℝ))).symm
      rw [h1, ← MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦ g (y - (h : ℝ) / (c : ℝ)))]
    rw [hchg]
    simp_rw [hg_sub]
    rw [integral_const_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA : (0 : ℝ) < 2 * Real.pi * (n : ℝ) := by positivity
    have hB : (0 : ℝ) < 2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2 := by positivity
    rw [TauCeti.RademacherProof.integral_exp_sub_inv_div_one_add_mul_I_pow k (by omega) hA hB]
    have hAB : (2 * Real.pi * (n : ℝ)) / (2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2) =
        ((n : ℝ) / (m : ℝ)) * (c : ℝ) ^ 2 := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi, hc_pos.ne', hm_pos.ne']
    have harg_pos : 0 < 4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ) := by positivity
    have harg : 2 * Real.sqrt ((2 * Real.pi * (n : ℝ)) * (2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2)) =
        4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ) := by
      rw [show (2 * Real.pi * (n : ℝ)) * (2 * Real.pi * (m : ℝ) / (c : ℝ) ^ 2) =
          (2 * Real.pi / (c : ℝ)) ^ 2 * ((m : ℝ) * n) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    have hrpow : (((n : ℝ) / (m : ℝ)) * (c : ℝ) ^ 2) ^ (((k - 1 : ℕ) : ℝ) / 2) =
        ((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) * (c : ℝ) ^ (k - 1) := by
      rw [Real.mul_rpow (div_nonneg hn_pos.le hm_pos.le) (sq_nonneg _), hk_sub,
        ← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul hc_pos.le, Nat.cast_ofNat]
      congr 1
      rw [show (2 : ℝ) * (((k : ℝ) - 1) / 2) = ((k - 1 : ℕ) : ℝ) by rw [hk_sub]; ring,
        Real.rpow_natCast]
    have hbessel : Complex.besselJ ((k - 1 : ℕ) : ℂ)
          ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ) : ℝ) : ℂ) =
        (Real.besselJ ((k : ℝ) - 1)
          (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ)) : ℂ) := by
      rw [show ((k - 1 : ℕ) : ℂ) = (((k : ℝ) - 1 : ℝ) : ℂ) by exact_mod_cast hk_sub]
      exact (Real.ofReal_besselJ_of_pos ((k : ℝ) - 1) harg_pos).symm
    have hchar : Complex.exp (2 * Real.pi * I *
          (((m : ℂ) * (a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) =
        ZMod.stdExpChar c ((m : ZMod c) * ↑u⁻¹ + (n : ZMod c) * (u : ZMod c)) := by
      have hcast : ((m : ZMod c) * ↑u⁻¹ + (n : ZMod c) * (u : ZMod c)) =
          ((m * a + n * h : ℕ) : ZMod c) := by
        push_cast [a, h]; simp
      rw [hcast, ZMod.stdExpChar_natCast, CircleMethod.stdExp_def]
      congr 1; push_cast; ring
    have hc_cancel : (c : ℂ) ^ (-(k : ℤ)) * (c : ℂ) ^ (k - 1) = (c : ℂ)⁻¹ := by
      rw [← zpow_natCast (c : ℂ) (k - 1), ← zpow_add₀ hc_ne, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one, show -(k : ℤ) + ((k : ℤ) - 1) = -1 by ring, _root_.zpow_neg_one]
    rw [hAB, harg, hrpow, hbessel, hchar]
    push_cast
    calc (c : ℂ) ^ (-(k : ℤ)) * I ^ (-(k : ℤ)) *
          ZMod.stdExpChar c ((m : ZMod c) * ↑u⁻¹ + (n : ZMod c) * (u : ZMod c)) *
          (2 * (Real.pi : ℂ) *
            ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) * (c : ℂ) ^ (k - 1)) *
            (Real.besselJ ((k : ℝ) - 1)
              (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ)) : ℂ))
        = 2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
            (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
            ((ZMod.stdExpChar c ((m : ZMod c) * ↑u⁻¹ + (n : ZMod c) * (u : ZMod c)) *
              ((c : ℂ) ^ (-(k : ℤ)) * (c : ℂ) ^ (k - 1))) *
              (Real.besselJ ((k : ℝ) - 1)
                (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (c : ℝ)) : ℂ)) := by ring
      _ = _ := by rw [hc_cancel, ← div_eq_mul_inv]
  rw [heval] at hiU
  have hiU_mul := hiU.mul_left χw
  have hpiece : ∀ M : ℤ,
      (∫ x in Set.Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareSummandGamma0 k χ m (posGamma0Equiv N ⟨q, u, M⟩).1 (linePoint x)) =
      χw * ∫ y in Set.Ioc (M : ℝ) ((M : ℝ) + 1), g y := fun M ↦ by
    simp_rw [hshift M]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by linarith : (M : ℝ) ≤ (M : ℝ) + 1),
      intervalIntegral.integral_comp_add_right]
    simp only [zero_add, add_comm (1 : ℝ)]
  simp_rw [hpiece]
  convert hiU_mul using 1
  simp only [χw, w, c, div_eq_mul_inv]
  ring

private lemma continuous_poincareSummandGamma0_linePoint {N k : ℕ}
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) (v : {v : gamma0BottomRow N // 0 < v.1 0}) :
    Continuous (fun x : ℝ ↦ poincareSummandGamma0 k χ m v.1 (linePoint x)) := by
  let γ : SL(2, ℤ) := liftGamma0 v.1
  let a : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ)
  let b : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)
  let c : ℂ := ((v.1.1 0 : ℤ) : ℂ)
  let d : ℂ := ((v.1.1 1 : ℤ) : ℂ)
  have hden : ∀ x : ℝ, c * ((x : ℂ) + I) + d ≠ 0 := fun x ↦ by
    have hd := UpperHalfPlane.denom_ne_zero γ (linePoint x)
    rw [ModularGroup.denom_apply] at hd
    simpa [γ, c, d, linePoint] using hd
  have hfun : (fun x : ℝ ↦ poincareSummandGamma0 k χ m v.1 (linePoint x)) =
      fun x : ℝ ↦ ((χ⁻¹ (gamma0BottomRowUnit v.1) : ℂˣ) : ℂ) *
        ((c * ((x : ℂ) + I) + d) ^ k)⁻¹ *
        Complex.exp (2 * Real.pi * I * (m : ℂ) *
          ((a * ((x : ℂ) + I) + b) / (c * ((x : ℂ) + I) + d))) := by
    ext x
    rw [poincareSummandGamma0_def, zpow_neg, zpow_natCast, Subgroup.smul_def,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [eq_intCast, Complex.ofReal_intCast, liftGamma0_bottom_zero, liftGamma0_bottom_one,
      linePoint, UpperHalfPlane.coe_mk, a, b, c, d, γ]
  rw [hfun]
  refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x ↦
    pow_ne_zero k (hden x))).mul ?_
  exact Complex.continuous_exp.comp (Continuous.const_mul
    (Continuous.div (by fun_prop) (by fun_prop) hden) _)

/-- **Kloosterman–Bessel expansion of Fourier coefficients of `poincareSeriesGamma0Char`**: for
`3 ≤ k`, `m, n ≥ 1`, and parity-compatible `χ(-1) = (-1)^k`, the difference
`a_n(P_{k,χ,m}^{(N)}) - δ_{m,n}` equals the convergent Kloosterman–Bessel series. -/
theorem qExpansion_coeff_poincareSeriesGamma0Char_eq_kloosterman {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasSum
      (fun c : ℕ ↦ 2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
        (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
        peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c)
      ((UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n -
        if m = n then 1 else 0) := by
  have hq := ModularFormClass.qExpansion_coeff_eq_intervalIntegral
    (poincareSeriesGamma0Char hk χ hm).1 one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) n one_pos
  simp only [Complex.ofReal_one, one_div, inv_one, one_mul] at hq
  rw [intervalIntegral.integral_of_le zero_le_one] at hq
  have hint_eq : (UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n =
      ∫ x in Set.Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareRawGamma0 k χ m (linePoint x) := by
    rw [hq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    change (Function.Periodic.qParam 1 ((x : ℂ) + (UpperHalfPlane.I : ℂ)) ^ n)⁻¹ *
      (poincareSeriesGamma0Char hk χ hm).1 (linePoint x) = _
    rw [poincareSeriesGamma0Char_apply]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
      ← Complex.exp_neg, linePoint, UpperHalfPlane.coe_I]
    congr 2; ring
  let F : (Σ q : {c : ℕ // 1 ≤ c ∧ N ∣ c}, (ZMod q.1)ˣ × ℤ) → ℝ → ℂ := fun p x ↦
    Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
      poincareSummandGamma0 k χ m (posGamma0Equiv N p).1 (linePoint x)
  let r1 : ℝ := EisensteinSeries.r ⟨⟨1, 1⟩, one_pos⟩ ^ (-(k : ℝ))
  have hbound_x : ∀ p, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ‖F p x‖ ≤ Real.exp (2 * Real.pi * (n : ℝ)) *
        (r1 * ‖(posGamma0Equiv N p).1.1‖ ^ (-(k : ℝ))) := by
    intro p x hx
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * I * (n : ℂ) * ((x : ℂ) + I)).re = 2 * Real.pi * (n : ℝ) := by
      have : -2 * (Real.pi : ℂ) * I * (n : ℂ) * ((x : ℂ) + I) =
          ((-2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (I * ((x : ℂ) + I)) := by push_cast; ring
      rw [this, Complex.mul_re]; simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine (norm_poincareSummandGamma0_le k χ m _ _).trans ?_
    have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (k : ℝ))
      (by positivity) (posGamma0Equiv N p).1.1 one_pos (linePoint_mem_verticalStrip hx)
    simpa only [EisensteinSeries.eisSummand, one_div, ← zpow_neg, norm_zpow, ← Real.rpow_intCast,
      Int.cast_neg, Int.cast_natCast, r1] using hb
  have hF_int : ∀ p, IntegrableOn (F p) (Set.Ioc (0 : ℝ) 1) := fun p ↦ by
    have hcont : Continuous (F p) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I))).mul
        (continuous_poincareSummandGamma0_linePoint χ m (posGamma0Equiv N p))
    exact hcont.integrableOn_Ioc
  have hsumm_norm_int : Summable fun p ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖F p x‖ := by
    have hsumm_v : Summable fun p : Σ q : {c : ℕ // 1 ≤ c ∧ N ∣ c}, (ZMod q.1)ˣ × ℤ ↦
        Real.exp (2 * Real.pi * (n : ℝ)) * (r1 * ‖(posGamma0Equiv N p).1.1‖ ^ (-(k : ℝ))) := by
      have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
      have h1 : Summable fun v : {v : gamma0BottomRow N // 0 < v.1 0} ↦
          ‖v.1.1‖ ^ (-(k : ℝ)) :=
        ((EisensteinSeries.summable_one_div_norm_rpow hk').subtype _).subtype _
      exact (((posGamma0Equiv N).summable_iff.mpr h1).mul_left r1).mul_left _
    refine hsumm_v.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    calc ∫ x in Set.Ioc (0 : ℝ) 1, ‖F p x‖
        ≤ ∫ _x in Set.Ioc (0 : ℝ) 1,
            Real.exp (2 * Real.pi * (n : ℝ)) *
              (r1 * ‖(posGamma0Equiv N p).1.1‖ ^ (-(k : ℝ))) :=
          MeasureTheory.setIntegral_mono_on (hF_int p).norm continuous_const.integrableOn_Ioc
            measurableSet_Ioc (hbound_x p)
      _ = Real.exp (2 * Real.pi * (n : ℝ)) * (r1 * ‖(posGamma0Equiv N p).1.1‖ ^ (-(k : ℝ))) := by
          simp
  have hsum_F := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsumm_norm_int
  have hval_tsum : (∫ x in Set.Ioc (0 : ℝ) 1, ∑' p, F p x) =
      (UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n -
        if m = n then 1 else 0 := by
    rw [hint_eq]
    have hpt : ∀ x : ℝ,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareRawGamma0 k χ m (linePoint x) =
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          Complex.exp (2 * Real.pi * I * (m : ℂ) * ((x : ℂ) + I)) + ∑' p, F p x := fun x ↦ by
      rw [poincareRawGamma0_eq_exp_add_pos_tsum hk χ hpar m (linePoint x), mul_add,
        ← (posGamma0Equiv N).tsum_eq, ← tsum_mul_left]
      rfl
    simp_rw [hpt]
    have h1int : IntegrableOn (fun x : ℝ ↦
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          Complex.exp (2 * Real.pi * I * (m : ℂ) * ((x : ℂ) + I))) (Set.Ioc (0 : ℝ) 1) :=
      (by fun_prop : Continuous _).integrableOn_Ioc
    have h2int : IntegrableOn (fun x : ℝ ↦ ∑' p, F p x) (Set.Ioc (0 : ℝ) 1) := by
      have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
            poincareRawGamma0 k χ m (linePoint x) -
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
            Complex.exp (2 * Real.pi * I * (m : ℂ) * ((x : ℂ) + I))) := by
        have hp_cont : Continuous (fun x : ℝ ↦ poincareRawGamma0 k χ m (linePoint x)) := by
          have h1 : Continuous (poincareRawGamma0 k χ m) :=
            (poincareRawGamma0_mdifferentiable hk χ m).continuous
          have h2 : Continuous linePoint :=
            continuous_induced_rng.mpr (by change Continuous (fun x : ℝ ↦ (x : ℂ) + I); fun_prop)
          exact h1.comp h2
        exact ((by fun_prop : Continuous _).mul hp_cont).sub (by fun_prop)
      refine hcont.integrableOn_Ioc.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [hpt x]
      ring
    rw [MeasureTheory.integral_add h1int h2int, integral_exp_sub_mul_Ioc_eq_ite m n]
    ring
  rw [hval_tsum] at hsum_F
  have hsub_sum : HasSum
      (fun q : {c : ℕ // 1 ≤ c ∧ N ∣ c} ↦
        2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
          (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
          peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n q.1)
      ((UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n -
        if m = n then 1 else 0) := by
    refine hsum_F.sigma fun q ↦ ?_
    have hfiber : ∀ u : (ZMod q.1)ˣ,
        HasSum (fun M : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F ⟨q, u, M⟩ x)
          (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
            (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
            (((MulChar.ofUnitHom χ)⁻¹
                (Units.map (ZMod.castHom q.2.2 (ZMod N)).toMonoidHom u) *
                ZMod.stdExpChar q.1
                  ((m : ZMod q.1) * ↑u⁻¹ + (n : ZMod q.1) * (u : ZMod q.1))) / (q.1 : ℂ) *
              (Real.besselJ ((k : ℝ) - 1)
                (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (q.1 : ℝ)) : ℂ))) :=
      fun u ↦ single_poincareGamma0_fiber_integral hk χ hm hn q u
    have : NeZero q.1 := ⟨by have := q.2.1; omega⟩
    have hprod : HasSum (fun p : (ZMod q.1)ˣ × ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F ⟨q, p⟩ x)
        (∑ u : (ZMod q.1)ˣ,
          2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
            (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
            (((MulChar.ofUnitHom χ)⁻¹
                (Units.map (ZMod.castHom q.2.2 (ZMod N)).toMonoidHom u) *
                ZMod.stdExpChar q.1
                  ((m : ZMod q.1) * ↑u⁻¹ + (n : ZMod q.1) * (u : ZMod q.1))) / (q.1 : ℂ) *
              (Real.besselJ ((k : ℝ) - 1)
                (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / (q.1 : ℝ)) : ℂ))) := by
      have hsumm_p : Summable fun p : (ZMod q.1)ˣ × ℤ ↦
          ∫ x in Set.Ioc (0 : ℝ) 1, F ⟨q, p⟩ x :=
        hsum_F.summable.comp_injective (sigma_mk_injective (i := q))
      have hsum_p := hsumm_p.hasSum
      have htot := hsum_p.prod_fiberwise hfiber
      rwa [htot.unique (hasSum_fintype _)] at hsum_p
    convert hprod using 1
    rw [peterssonCharKloostermanTerm_def, peterssonCharKloostermanSum_eq_sum, dite_eq_left q.2.2,
      Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Int.cast_natCast]
  refine (hasSum_subtype_iff_of_support_subset (s := {c : ℕ | 1 ≤ c ∧ N ∣ c}) ?_).mp hsub_sum
  intro c hc
  by_contra hnot
  apply hc
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hndvd : ¬ N ∣ c := fun hdvd ↦ hnot ⟨Nat.pos_of_ne_zero hc0, hdvd⟩
    simp [peterssonCharKloostermanTerm_def, peterssonCharKloostermanSum_of_not_dvd _ _ _ hndvd]

/-! ### 3. General-Level Nebentypus Petersson Trace Formula and Specializations -/

/-- **General-level Nebentypus Petersson trace formula** for $S_k(\Gamma_0(N), \chi)$ ($k \ge 3$,
$\chi(-1) = (-1)^k$, $m, n \ge 1$) proved under standard Lean axioms. -/
theorem petersson_trace_formula_of_basis {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ (TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ))
    (hB : ∀ i j : ι, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ)) ^ (k - 1)) *
      (((Gamma1 N).withCenter.index : ℂ) / ((Gamma0 N).withCenter.index : ℂ)) *
      ∑ i : ι, (starRingEnd ℂ ((UpperHalfPlane.qExpansion 1 (B i).1).coeff m) /
          (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
        ((UpperHalfPlane.qExpansion 1 (B i).1).coeff n /
          (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) =
    (if m = n then 1 else 0) + 2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
      ∑' c : ℕ, peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c := by
  have hspec := qExpansion_coeff_poincareSeriesGamma0Char_eq_spectral hk χ hpar B hB hm hn
  have hkl := qExpansion_coeff_poincareSeriesGamma0Char_eq_kloosterman hk χ hpar hm hn
  rw [← hspec]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let scale : ℂ := (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) *
    (((n : ℝ) ^ (-(((k : ℝ) - 1) / 2)) : ℝ) : ℂ)
  have hkl_mul := hkl.mul_left scale
  have hkl_eq : scale *
      ((UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n -
        if m = n then 1 else 0) =
      ∑' c : ℕ, scale * (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
        (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
        peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c) :=
    hkl_mul.tsum_eq.symm
  have hcancel_scale : scale * ((((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = 1 := by
    have hr : ((m : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-(((k : ℝ) - 1) / 2))) *
        ((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) = 1 := by
      rw [Real.div_rpow hn_pos.le hm_pos.le, Real.rpow_neg hn_pos.le]
      have hm0 : (m : ℝ) ^ (((k : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hn0 : (n : ℝ) ^ (((k : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hm0, hn0]
    simpa [scale, Complex.ofReal_mul] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr
  have hterm_eq : (fun c : ℕ ↦ scale * (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
        (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
        peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c)) =
      fun c : ℕ ↦ (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ))) *
        peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c := by
    ext c
    calc scale * (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
          (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ) *
          peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c)
        = (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ))) *
            (scale * (((n : ℝ) / (m : ℝ)) ^ (((k : ℝ) - 1) / 2) : ℝ)) *
            peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c := by ring
      _ = (2 * (Real.pi : ℂ) * I ^ (-(k : ℤ))) *
            peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c := by
          rw [hcancel_scale, mul_one]
  rw [hterm_eq, tsum_mul_left] at hkl_eq
  have hdelta : scale * (if m = n then (1 : ℂ) else 0) = if m = n then 1 else 0 := by
    by_cases hmn : m = n
    · subst hmn
      have hr : (m : ℝ) ^ (((k : ℝ) - 1) / 2) * (m : ℝ) ^ (-(((k : ℝ) - 1) / 2)) = 1 := by
        rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
      have hsc : scale = 1 := by
        simpa [scale, Complex.ofReal_mul] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr
      simp [hsc]
    · simp [hmn]
  have hdiff : scale * (UpperHalfPlane.qExpansion 1 (poincareSeriesGamma0Char hk χ hm).1).coeff n -
      (if m = n then (1 : ℂ) else 0) =
      2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
        ∑' c : ℕ, peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m n c := by
    rw [← hkl_eq, mul_sub, hdelta]
  dsimp only [scale] at hdiff
  linear_combination hdiff

/-- **Diagonal Petersson trace formula** ($m = n \ge 1$) for $S_k(\Gamma_0(N), \chi)$ under
standard Lean axioms. -/
theorem petersson_trace_formula_diag_of_basis {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ (TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ))
    (hB : ∀ i j : ι, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ)) ^ (k - 1)) *
      (((Gamma1 N).withCenter.index : ℂ) / ((Gamma0 N).withCenter.index : ℂ)) *
      ∑ i : ι, (((‖(UpperHalfPlane.qExpansion 1 (B i).1).coeff m‖ ^ 2 /
          (m : ℝ) ^ (k - 1) : ℝ) : ℂ)) =
    1 + 2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
      ∑' c : ℕ, peterssonCharKloostermanTerm k (MulChar.ofUnitHom χ) m m c := by
  have h := petersson_trace_formula_of_basis hk χ hpar B hB hm hm
  simp only [↓reduceIte] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : (m : ℝ) ^ (((k : ℝ) - 1) / 2) * (m : ℝ) ^ (((k : ℝ) - 1) / 2) = (m : ℝ) ^ (k - 1) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)),
      show ((k : ℝ) - 1) / 2 + ((k : ℝ) - 1) / 2 = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
      Real.rpow_natCast]
  rw [div_mul_div_comm, RCLike.conj_mul, ← Complex.ofReal_mul, hr, Complex.ofReal_div]
  simp

/-- **Level-one Petersson trace formula** on $S_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \ge 4$ even)
under standard Lean axioms. -/
theorem petersson_trace_formula_levelOne_of_basis {k : ℕ} (hk : 4 ≤ k)
    (heven : Even k) {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ (TauCeti.cuspFormCharSpace (N := 1) (k : ℤ) 1))
    (hB : ∀ i j : ι, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ)) ^ (k - 1)) *
      ∑ i : ι, (starRingEnd ℂ ((UpperHalfPlane.qExpansion 1 (B i).1).coeff m) /
          (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
        ((UpperHalfPlane.qExpansion 1 (B i).1).coeff n /
          (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) =
    (if m = n then 1 else 0) + 2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
      ∑' c : ℕ, if c = 0 then 0 else (Int.kloostermanSum (m : ℤ) (n : ℤ) c / (c : ℂ)) *
        (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c) : ℂ) := by
  have h := petersson_trace_formula_of_basis (by omega : 3 ≤ k) 1
    (by rw [MonoidHom.one_apply, Units.val_one, heven.neg_one_pow]) B hB hm hn
  have h1 : Gamma1 1 = ⊤ := eq_top_iff.mpr fun _ _ ↦ by
    rw [CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow]; simp
  have hwc : (⊤ : Subgroup SL(2, ℤ)).withCenter = ⊤ :=
    eq_top_iff.mpr ((⊤ : Subgroup SL(2, ℤ)).le_withCenter)
  have hidx : ((Gamma1 1).withCenter.index : ℂ) / ((Gamma0 1).withCenter.index : ℂ) = 1 := by
    rw [h1, CongruenceSubgroup.Gamma0_one_top, hwc, Subgroup.index_top]
    simp
  rw [hidx, mul_one] at h
  rw [h]
  congr 2
  refine tsum_congr fun c ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    simp only [Nat.succ_ne_zero, ↓reduceIte, peterssonCharKloostermanTerm_def]
    rw [peterssonCharKloostermanSum_levelOne]

/-! ### 4. Basis Existence and Level-One Weight-12 Witness -/

/-- Existence of a finite Petersson-orthonormal basis of `TauCeti.cuspFormCharSpace (N := N) k χ`
for every level `N ≥ 1`, weight `k : ℤ`, and character `χ : (ZMod N)ˣ →* ℂˣ`. -/
theorem exists_fin_peterssonOrthonormalBasis (N : ℕ) [NeZero N] (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    ∃ (d : ℕ) (B : Module.Basis (Fin d) ℂ (TauCeti.cuspFormCharSpace (N := N) k χ)),
      ∀ i j : Fin d, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
        @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := by
  obtain ⟨I, b, hfin, hdiag, hoff, -⟩ :=
    HeckeRing.GL2.exists_peterssonOrthonormalBasis_eigenformAwayFromLevel (N := N) (k := k) (χ := χ)
  let e := @Finite.equivFin I hfin
  refine ⟨Nat.card I, b.reindex e, fun i j ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp [hij, hoff _ _ (e.symm.injective.ne hij)]

/- Concrete non-degenerate witness ($N = 1$, $k = 12$, $m = n = 1$): normalizing the Ramanujan
discriminant `CuspForm.discriminant` yields a one-element Petersson-orthonormal basis and evaluates
the level-one Petersson trace formula explicitly in terms of `peterssonInnerCosets`. -/
example :
    let Δ₀ : CuspForm ((Gamma1 1).map (mapGL ℝ)) 12 :=
      (TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant
    CuspForm.peterssonInnerCosets Δ₀ Δ₀ ≠ 0 ∧
      ((Nat.factorial 10 : ℂ) / (4 * (Real.pi : ℂ)) ^ 11) /
          CuspForm.peterssonInnerCosets Δ₀ Δ₀ =
        1 + 2 * (Real.pi : ℂ) *
          ∑' c : ℕ, if c = 0 then 0 else
            (Int.kloostermanSum 1 1 c / (c : ℂ)) *
              (Real.besselJ 11 (4 * Real.pi / c) : ℂ) := by
  let Δ₀ : CuspForm ((Gamma1 1).map (mapGL ℝ)) 12 :=
    (TauCeti.cuspFormGamma1OneEquiv 12).symm CuspForm.discriminant
  let Δ₁ : TauCeti.cuspFormCharSpace (N := 1) ((12 : ℕ) : ℤ) 1 :=
    ⟨Δ₀, CuspForm.mem_cuspFormCharSpace_one_level_one Δ₀⟩
  have hqΔ : (UpperHalfPlane.qExpansion 1 Δ₀).coeff 1 = 1 := by
    rw [show (⇑Δ₀ : ℍ → ℂ) = ⇑CuspForm.discriminant from
      CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply CuspForm.discriminant]
    exact _root_.ModularForm.discriminant_qExpansion_coeff_one
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro h0
    have hq0 : (UpperHalfPlane.qExpansion 1 Δ₀).coeff 1 = 0 := by
      rw [h0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
    rw [hqΔ] at hq0
    exact one_ne_zero hq0
  have hpet_ne : CuspForm.peterssonInnerCosets Δ₀ Δ₀ ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero Δ₀).mp hΔ₀_ne
  let r : ℝ := (CuspForm.peterssonInnerCosets Δ₀ Δ₀).re
  have hr_eq : (r : ℂ) = CuspForm.peterssonInnerCosets Δ₀ Δ₀ :=
    Complex.ext rfl (CuspForm.peterssonInnerCosets_self_im Δ₀).symm
  have hr_nn : 0 ≤ r := CuspForm.peterssonInnerCosets_self_re_nonneg Δ₀
  have hr_ne : r ≠ 0 := fun h0 ↦ hpet_ne (by rw [← hr_eq, h0, Complex.ofReal_zero])
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nn hr_ne.symm
  let c : ℝ := Real.sqrt r
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hr_pos
  have hc_sq : c ^ 2 = r := Real.sq_sqrt hr_nn
  let e₀ : TauCeti.cuspFormCharSpace (N := 1) ((12 : ℕ) : ℤ) 1 := ((c⁻¹ : ℝ) : ℂ) • Δ₁
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hc_ne : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne')
    have hΔ₁_0 : Δ₁ = 0 := (smul_eq_zero.mp h0).resolve_left hc_ne
    exact hΔ₀_ne (congrArg Subtype.val hΔ₁_0)
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ e₀) :=
    linearIndependent_unique_iff.mpr he₀_ne
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (fun _ : Fin 1 ↦ e₀)) := by
    intro g _
    obtain ⟨α, hα⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
      (TauCeti.cuspFormGamma1OneEquiv 12 g.1)
    have hg_eq : g = α • Δ₁ := by
      ext z
      have h1 := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦
        (TauCeti.cuspFormGamma1OneEquiv 12).symm f) hα
      rw [LinearEquiv.symm_apply_apply, map_smul] at h1
      change g.1 z = (α • Δ₀) z
      rw [← h1]
    have he_eq : g = (α * (c : ℂ)) • e₀ := by
      rw [hg_eq, smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
        Complex.ofReal_one, mul_one]
    rw [he_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let B : Module.Basis (Fin 1) ℂ (TauCeti.cuspFormCharSpace (N := 1) ((12 : ℕ) : ℤ) 1) :=
    Module.Basis.mk hli hsp
  have hB0 : B 0 = e₀ := Module.Basis.mk_apply hli hsp 0
  have hB : ∀ i j : Fin 1, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := fun i j ↦ by
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    simp only [↓reduceIte, hB0]
    have he_coe : (e₀ : CuspForm ((Gamma1 1).map (mapGL ℝ)) 12) = ((c⁻¹ : ℝ) : ℂ) • Δ₀ := rfl
    rw [he_coe, CuspForm.peterssonInnerCosets_smul_left, CuspForm.peterssonInnerCosets_smul_right,
      Complex.conj_ofReal, ← hr_eq, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← hc_sq]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    exact_mod_cast (by field_simp [hc_ne] : c⁻¹ * c⁻¹ * c ^ 2 = 1)
  have htr := petersson_trace_formula_levelOne_of_basis (k := 12) (by decide) (by decide) B hB
    (m := 1) (n := 1) (by decide) (by decide)
  have hcoeff_e : (UpperHalfPlane.qExpansion 1 e₀.1).coeff 1 = ((c⁻¹ : ℝ) : ℂ) := by
    have he_coe : (e₀ : CuspForm ((Gamma1 1).map (mapGL ℝ)) 12) = ((c⁻¹ : ℝ) : ℂ) • Δ₀ := rfl
    change (UpperHalfPlane.qExpansion 1
      ⇑(e₀.1 : CuspForm ((Gamma1 1).map (mapGL ℝ)) 12)).coeff 1 = _
    rw [he_coe, show (⇑(((c⁻¹ : ℝ) : ℂ) • Δ₀) : ℍ → ℂ) = ((c⁻¹ : ℝ) : ℂ) • ⇑Δ₀ from rfl,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 1),
      map_smul, smul_eq_mul, hqΔ, mul_one]
  have hlhs : ∑ i : Fin 1,
      starRingEnd ℂ ((UpperHalfPlane.qExpansion 1 (B i).1).coeff 1) *
        (UpperHalfPlane.qExpansion 1 (B i).1).coeff 1 =
      (CuspForm.peterssonInnerCosets Δ₀ Δ₀)⁻¹ := by
    rw [Fin.sum_univ_one, hB0, hcoeff_e]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← hr_eq]
    have hr_inv : c⁻¹ * c⁻¹ = r⁻¹ := by rw [← hc_sq, sq, mul_inv]
    rw [hr_inv, Complex.ofReal_inv]
  have hI12 : (I ^ (-12 : ℤ) : ℂ) = 1 := by
    rw [zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (12 : ℕ) = 4 * 3 by decide, pow_mul, Complex.I_pow_four, one_pow, inv_one]
  simp only [Nat.reduceSub, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one, mul_one, Real.sqrt_one,
    Real.one_rpow, Complex.ofReal_one, div_one] at htr
  rw [hlhs, hI12, mul_one, ← div_eq_mul_inv, show (12 : ℝ) - 1 = 11 by norm_num] at htr
  exact ⟨hpet_ne, htr⟩

end PaperLib.ModularForm
