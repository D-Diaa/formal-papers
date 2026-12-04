module

public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
public import PaperLib.NumberTheory.DiophantineApproximation.PadicHankelVal
public import PaperLib.NumberTheory.DiophantineApproximation.PadicLogReduce
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.NumberTheory.DiophantineApproximation.LaurentAnalyticBound
import PaperLib.NumberTheory.DiophantineApproximation.PadicSublatBase
import PaperLib.NumberTheory.DiophantineApproximation.PadicSublatLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Index
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.NumberTheory.Padics.PadicValRat
import TauCeti.NumberTheory.Transcendental.Baker.Delta
import TauCeti.RingTheory.Binomial

/-!
# Sublattice $p$-Adic Interpolation Determinants and Two-Bucket Mahler Bounds

Odd-prime `ordKernel` valuation and congruence reduction, two-bucket rational Mahler determinant
valuation lower bound, coset-pigeonhole nonzero interpolation determinant on an index-$d$
sublattice, and sublattice $L^2$ Cauchy-Schwarz plus coset-parallelogram top-$N$ polynomial-cap
valuation upper bound over $\mathbb{Q}$.

## Main declarations

- `sublatCosetShift`, `sublatCosetShift_def`, `sublatCosetShift_one`, `sublatCosetShift_nonneg`.
- `ordKernel_addOrderOf_dvd`, `padicValRat_lte_odd_ordKernel`, `padicCongr_sublat_zpow`,
  `ordKernel_zpow_padicCongr_one`.
- `padicValRat_interp_det_ge_two_bucket`.
- `card_sublattice_diamond_ge`, `exists_rat_nonzero_interp_det_sublattice`.
- `padicValRat_interp_det_le_l2_sublattice`.
- `sublatCosetShift_ground_values`, `sublatCosetShift_symm_and_pos`,
  `padicValRat_two_bucket_sharpness_three`.
-/

public section

open Polynomial Finset
open scoped Matrix

namespace NumberTheory.DiophantineApproximation.PadicSublatDet

/-! ### 1. Coset Shift, Odd-Prime `ordKernel` Order Reduction, and Congruence Bridge -/

/-- Centered triangular coset-representative $\ell_1$-radius bound for an index-$d$ sublattice of
$\mathbb{Z} \times \mathbb{Z}$ with positive coordinate weights $a_1, a_2$. -/
@[expose] noncomputable def sublatCosetShift (d : ℕ) (a₁ a₂ : ℝ) : ℝ :=
  if d = 1 then 0 else (d : ℝ) * max a₁ a₂ / 2

/-- Definitional unfolding of `sublatCosetShift`. -/
theorem sublatCosetShift_def (d : ℕ) (a₁ a₂ : ℝ) :
    sublatCosetShift d a₁ a₂ =
      if d = 1 then 0 else (d : ℝ) * max a₁ a₂ / 2 := rfl

/-- At index $d = 1$, `sublatCosetShift 1 a₁ a₂ = 0`. -/
@[scoped simp]
theorem sublatCosetShift_one (a₁ a₂ : ℝ) : sublatCosetShift 1 a₁ a₂ = 0 := by
  simp [sublatCosetShift]

/-- Nonnegativity of `sublatCosetShift d a₁ a₂` whenever $a_1 \ge 0$ or $a_2 \ge 0$. -/
theorem sublatCosetShift_nonneg (d : ℕ) {a₁ a₂ : ℝ} (ha : 0 ≤ a₁ ∨ 0 ≤ a₂) :
    0 ≤ sublatCosetShift d a₁ a₂ := by
  rw [sublatCosetShift]
  split_ifs
  · exact le_rfl
  · rcases ha with ha₁ | ha₂
    · have hmax : 0 ≤ max a₁ a₂ := ha₁.trans (le_max_left a₁ a₂)
      positivity
    · have hmax : 0 ≤ max a₁ a₂ := ha₂.trans (le_max_right a₁ a₂)
      positivity

private theorem isPadicInt_unit_and_inv {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hv : padicValRat p x = 0) :
    PadicHankelVal.IsPadicInt p x ∧ PadicHankelVal.IsPadicInt p x⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hinv_v : padicValRat p x⁻¹ = 0 := by rw [padicValRat.inv, hv, neg_zero]
  exact ⟨(PadicHankelVal.isPadicInt_def p x).mpr ((padicValRat.eq_zero_iff hx).mp hv).2,
    (PadicHankelVal.isPadicInt_def p x⁻¹).mpr
      ((padicValRat.eq_zero_iff (inv_ne_zero hx)).mp hinv_v).2⟩

private theorem isPadicInt_zpow_of_val_zero {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hv : padicValRat p x = 0) (r : ℤ) :
    x ^ r ≠ 0 ∧ padicValRat p (x ^ r) = 0 ∧ PadicHankelVal.IsPadicInt p (x ^ r) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : x ^ r ≠ 0 := zpow_ne_zero r hx
  have hvr : padicValRat p (x ^ r) = 0 := by rw [padicValRat.zpow, hv, mul_zero]
  exact ⟨hne, hvr, (isPadicInt_unit_and_inv hp hne hvr).1⟩

private theorem padicCongr_zpow_units {p n : ℕ} (hp : p.Prime) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx_int : PadicHankelVal.IsPadicInt p x) (hxi : PadicHankelVal.IsPadicInt p x⁻¹)
    (hy_int : PadicHankelVal.IsPadicInt p y) (hyi : PadicHankelVal.IsPadicInt p y⁻¹)
    (hxy : PadicHankelVal.PadicCongr p n x y) (r : ℤ) :
    PadicHankelVal.PadicCongr p n (x ^ r) (y ^ r) := by
  cases r with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hxy.pow hp hx_int m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    have hdiff : PadicHankelVal.PadicCongr p n (x - y) 0 := by
      simpa only [sub_self] using hxy.sub hp (PadicHankelVal.padicCongr_refl hp n y)
    have hmul := (PadicHankelVal.padicCongr_refl hp n (-(x⁻¹ * y⁻¹))).mul hp
      (hxi.mul hp hyi).neg (hx_int.sub hp hy_int) hdiff
    have hid : -(x⁻¹ * y⁻¹) * (x - y) = x⁻¹ - y⁻¹ := by
      field_simp [hx, hy]
      ring
    rw [hid, mul_zero] at hmul
    exact (by simpa only [sub_add_cancel, zero_add] using
      hmul.add hp (PadicHankelVal.padicCongr_refl hp n y⁻¹) :
        PadicHankelVal.PadicCongr p n x⁻¹ y⁻¹).pow hp hxi (m + 1)

/-- Additive order properties of the exponent class `(d₁, -d₂)` in the quotient by
`PadicLogReduce.ordKernel p α₁ α₂` at an odd prime $p \ge 3$. -/
theorem ordKernel_addOrderOf_dvd {p g : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1 ≤ g)
    {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hord : 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1)) (d₁ d₂ : ℕ) :
    let L := PadicLogReduce.ordKernel p α₁ α₂
    let d : ℕ := Nat.card ((ℤ × ℤ) ⧸ L)
    let t_ord : ℕ := addOrderOf (QuotientAddGroup.mk ((d₁ : ℤ), -(d₂ : ℤ)) : (ℤ × ℤ) ⧸ L)
    1 ≤ t_ord ∧ t_ord ∣ d ∧ ∀ m : ℤ, m • ((d₁ : ℤ), -(d₂ : ℤ)) ∈ L → (t_ord : ℤ) ∣ m := by
  intro L d t_ord
  have heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1) :=
    fun hp2 ↦ absurd hp2 (by omega)
  obtain ⟨_, hd_pos, _, _⟩ :=
    PadicLogReduce.ordKernel_quotient_cyclic hp hg hα₁ hα₂ hv₁ hv₂ (fun _ ↦ hord) heven
  have : Finite ((ℤ × ℤ) ⧸ L) := Nat.finite_of_card_ne_zero (Nat.pos_iff_ne_zero.mp hd_pos)
  let q₀ : (ℤ × ℤ) ⧸ L := QuotientAddGroup.mk ((d₁ : ℤ), -(d₂ : ℤ))
  obtain ⟨hax1, hax2⟩ :=
    PadicLogReduce.ordKernel_mem_axes hp hg hα₁ hα₂ hv₁ hv₂ (fun _ ↦ hord) heven
  have hq0_ann : (PadicLogReduce.effOrder p g) • q₀ = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      show (PadicLogReduce.effOrder p g) • ((d₁ : ℤ), -(d₂ : ℤ)) =
        (d₁ : ℤ) • ((PadicLogReduce.effOrder p g : ℤ), (0 : ℤ)) -
          (d₂ : ℤ) • ((0 : ℤ), (PadicLogReduce.effOrder p g : ℤ)) from
        Prod.ext (by simp [mul_comm]) (by simp [mul_comm])]
    exact AddSubgroup.sub_mem _ (AddSubgroup.zsmul_mem _ hax1 _) (AddSubgroup.zsmul_mem _ hax2 _)
  have hg0_pos := (PadicLogReduce.effOrder_bounds hp hg).1
  have ht_pos : 1 ≤ t_ord := Nat.pos_of_ne_zero fun h0 ↦ by
    have hdvd0 : t_ord ∣ PadicLogReduce.effOrder p g := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq0_ann
    rw [h0, zero_dvd_iff] at hdvd0
    omega
  refine ⟨ht_pos, ⟨(AddSubgroup.zmultiples q₀).index, ?_⟩, fun m hm ↦ ?_⟩
  · change Nat.card ((ℤ × ℤ) ⧸ L) = addOrderOf q₀ * (AddSubgroup.zmultiples q₀).index
    rw [← Nat.card_zmultiples q₀]
    exact (AddSubgroup.zmultiples q₀).card_mul_index.symm
  · have hmq0 : m • q₀ = 0 := by rwa [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    have hnsmul : m.natAbs • q₀ = 0 := by
      rcases Int.natAbs_eq m with hm_eq | hm_eq
      · exact natCast_zsmul q₀ m.natAbs ▸ (hm_eq ▸ hmq0)
      · have hneg : (-m) • q₀ = 0 := by rw [neg_zsmul, hmq0, neg_zero]
        exact natCast_zsmul q₀ m.natAbs ▸ ((show (m.natAbs : ℤ) = -m by omega) ▸ hneg)
    exact Int.natCast_dvd.mpr (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsmul)

/-- **Odd-Prime `ordKernel` Valuation Reduction**: exact rational $p$-adic LTE identity reducing
$v_p(\alpha_1^{b_1} - \alpha_2^{b_2})$ to $v_p(\alpha_1^{t_{\mathrm{ord}} d_1} -
\alpha_2^{t_{\mathrm{ord}} d_2}) + v_p(\gcd(b_1, b_2))$ at an odd prime $p \ge 3$. -/
theorem padicValRat_lte_odd_ordKernel {p g b₁ b₂ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hord : 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (hval : 1 ≤ padicValRat p (α₁ ^ b₁ - α₂ ^ b₂)) :
    let L := PadicLogReduce.ordKernel p α₁ α₂
    let d₁ : ℕ := b₁ / Nat.gcd b₁ b₂
    let d₂ : ℕ := b₂ / Nat.gcd b₁ b₂
    let k : ℕ := padicValNat p (Nat.gcd b₁ b₂)
    let t_ord : ℕ := addOrderOf (QuotientAddGroup.mk ((d₁ : ℤ), -(d₂ : ℤ)) : (ℤ × ℤ) ⧸ L)
    padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) =
      padicValRat p (α₁ ^ (t_ord * d₁) - α₂ ^ (t_ord * d₂)) + (k : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro L d₁ d₂ k t_ord
  obtain ⟨hα₁, hα₂, h_ind⟩ := hindep
  obtain ⟨hd₁_pos, _, _⟩ := PadicLogReduce.coprime_exp_bounds hb₁ hb₂
  obtain ⟨hndvd_d₀, hb₁_eq, hb₂_eq⟩ := PadicLogReduce.coprime_exp_decomp hp hb₁ hb₂
  set d₀ := Nat.gcd b₁ b₂ / p ^ k
  have hd_eq : p ^ k * d₀ = Nat.gcd b₁ b₂ := by
    dsimp only [d₀, k]
    exact Nat.mul_div_cancel' (Nat.padicValNat_def ▸ pow_multiplicity_dvd p (Nat.gcd b₁ b₂))
  have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero fun h0 ↦
    (Nat.gcd_pos_of_pos_left b₂ hb₁).ne' (by rw [← hd_eq, h0, mul_zero])
  let W : ℚ := α₁ ^ d₁ * (α₂ ^ d₂)⁻¹
  have hW_ne : W ≠ 0 := mul_ne_zero (pow_ne_zero d₁ hα₁) (inv_ne_zero (pow_ne_zero d₂ hα₂))
  have hvW : padicValRat p W = 0 := by
    rw [padicValRat.mul (pow_ne_zero d₁ hα₁) (inv_ne_zero (pow_ne_zero d₂ hα₂)),
      padicValRat.pow, padicValRat.inv, padicValRat.pow, hv₁, hv₂, mul_zero, mul_zero, neg_zero,
      add_zero]
  have hW_ne1 : ∀ m : ℕ, 1 ≤ m → W ^ m ≠ 1 := fun m hm h1 ↦ by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm d₁ m, mul_comm d₂ m] at h1
    exact absurd (h_ind ((m * d₁ : ℕ) : ℤ) (-((m * d₂ : ℕ) : ℤ))
      (by rwa [zpow_neg, zpow_natCast, zpow_natCast])).1
      (by exact_mod_cast (Nat.mul_pos hm hd₁_pos).ne')
  have hval_m : ∀ m : ℕ, 1 ≤ m →
      padicValRat p (α₁ ^ (m * d₁) - α₂ ^ (m * d₂)) = padicValRat p (W ^ m - 1) := fun m hm ↦ by
    have hfac : α₁ ^ (m * d₁) - α₂ ^ (m * d₂) = (W ^ m - 1) * (α₂ ^ d₂) ^ m := by
      simp only [W, mul_pow, inv_pow, mul_comm m d₁, mul_comm m d₂, pow_mul]
      field_simp [pow_ne_zero m (pow_ne_zero d₂ hα₂)]
    rw [hfac, padicValRat.mul (sub_ne_zero.mpr (hW_ne1 m hm)) (pow_ne_zero m (pow_ne_zero d₂ hα₂)),
      padicValRat.pow, padicValRat.pow, hv₂, mul_zero, mul_zero, add_zero]
  have hb_val : padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) = padicValRat p (W ^ (p ^ k * d₀) - 1) :=
    (congrArg₂ (fun x y : ℕ ↦ padicValRat p (α₁ ^ x - α₂ ^ y)) hb₁_eq hb₂_eq).trans
      (hval_m (p ^ k * d₀) (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero k hp.ne_zero)) hd₀_pos))
  have hp2 : p ≠ 2 := by omega
  let v : ℤ × ℤ := ((d₁ : ℤ), -(d₂ : ℤ))
  have hzpow_v : ∀ m : ℕ, α₁ ^ ((m : ℤ) • v).1 * α₂ ^ ((m : ℤ) • v).2 = W ^ m := fun m ↦ by
    dsimp only [v, W, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [mul_neg, zpow_neg, ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast,
      mul_comm m d₁, mul_comm m d₂, pow_mul, pow_mul, ← inv_pow, mul_pow]
  have hmem_pkd : ((p ^ k * d₀ : ℕ) : ℤ) • v ∈ L :=
    (PadicLogReduce.mem_ordKernel_iff hp).mpr (hzpow_v _ ▸
      Or.inr (by simpa only [hp2, ↓reduceIte, ← hb_val] using hval))
  set g₀ := PadicLogReduce.effOrder p g
  obtain ⟨hax1, hax2⟩ := PadicLogReduce.ordKernel_mem_axes hp hg hα₁ hα₂ hv₁ hv₂
    (fun _ ↦ hord) (fun h2 ↦ absurd h2 hp2)
  have hmem_g0d : ((g₀ * d₀ : ℕ) : ℤ) • v ∈ L := by
    rw [Nat.cast_mul, mul_comm (g₀ : ℤ) (d₀ : ℤ), mul_smul]
    refine AddSubgroup.zsmul_mem L ?_ (d₀ : ℤ)
    rw [show (g₀ : ℤ) • v = (d₁ : ℤ) • ((g₀ : ℤ), (0 : ℤ)) - (d₂ : ℤ) • ((0 : ℤ), (g₀ : ℤ)) from
      Prod.ext (by simp [v, mul_comm]) (by simp [v, mul_comm])]
    exact AddSubgroup.sub_mem L (AddSubgroup.zsmul_mem L hax1 _) (AddSubgroup.zsmul_mem L hax2 _)
  have hbez := Nat.gcd_eq_gcd_ab (p ^ k * d₀) (g₀ * d₀)
  rw [Nat.gcd_mul_right, ((PadicLogReduce.effOrder_odd_prime hp hg hp3).1.pow_left k).gcd_eq_one,
    one_mul] at hbez
  have hmem_d0 : (d₀ : ℤ) • v ∈ L := by
    rw [hbez, add_smul, mul_comm ((p ^ k * d₀ : ℕ) : ℤ), mul_comm ((g₀ * d₀ : ℕ) : ℤ),
      mul_smul, mul_smul]
    exact AddSubgroup.add_mem L (AddSubgroup.zsmul_mem L hmem_pkd _)
      (AddSubgroup.zsmul_mem L hmem_g0d _)
  obtain ⟨ht_pos, _, ht_char⟩ := ordKernel_addOrderOf_dvd hp hp3 hg hα₁ hα₂ hv₁ hv₂ hord d₁ d₂
  have ht_dvd_d0 : t_ord ∣ d₀ := Int.natCast_dvd_natCast.mp (ht_char (d₀ : ℤ) hmem_d0)
  set d₀' : ℕ := d₀ / t_ord
  have htd0' : t_ord * d₀' = d₀ := Nat.mul_div_cancel' ht_dvd_d0
  have hd₀'_pos : 1 ≤ d₀' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at htd0'
    omega
  have hndvd' : ¬ p ∣ d₀' := fun hdvd ↦ hndvd_d₀ (htd0' ▸ dvd_mul_of_dvd_right hdvd t_ord)
  have hmem_t : (t_ord : ℤ) • v ∈ L := by
    rw [natCast_zsmul, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  have hm_t := (PadicLogReduce.mem_ordKernel_iff hp).mp hmem_t
  rw [hzpow_v] at hm_t
  have hlte := (PadicLogReduce.padicValRat_pow_prime_pow_sub_one (k := k) hp hd₀'_pos hndvd'
    (pow_ne_zero t_ord hW_ne) (by rw [padicValRat.pow, hvW, mul_zero]) (hW_ne1 t_ord ht_pos)
    (hm_t.resolve_left (hW_ne1 t_ord ht_pos))).2
  rw [← pow_mul, show t_ord * (p ^ k * d₀') = p ^ k * (t_ord * d₀') by ring, htd0'] at hlte
  rw [hb_val, hlte, hval_m t_ord ht_pos]

/-- **Sublattice Power Congruence Bridge**: if $v_p(\alpha_1^{t_{\mathrm{ord}} d_1} -
\alpha_2^{t_{\mathrm{ord}} d_2}) \ge n$ and $t_{\mathrm{ord}} \mid d$ for $p$-adic units
$\alpha_1, \alpha_2$, then $(\alpha_1^r \alpha_2^s)^{d d_1} \equiv (\alpha_2^d)^{r d_2 + s d_1}
\pmod{p^n}$ for all $(r, s) \in \mathbb{Z}^2$. -/
theorem padicCongr_sublat_zpow {p d t_ord d₁ d₂ n : ℕ} (hp : p.Prime) (ht_dvd : t_ord ∣ d)
    {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hn : (n : ℤ) ≤ padicValRat p (α₁ ^ (t_ord * d₁) - α₂ ^ (t_ord * d₂))) (r s : ℤ) :
    PadicHankelVal.PadicCongr p n ((α₁ ^ r * α₂ ^ s) ^ (d * d₁))
      ((α₂ ^ d) ^ (r * (d₂ : ℤ) + s * (d₁ : ℤ))) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q_d, rfl⟩ := ht_dvd
  have h1 := isPadicInt_unit_and_inv hp hα₁ hv₁
  have h2 := isPadicInt_unit_and_inv hp hα₂ hv₂
  have hbase : PadicHankelVal.PadicCongr p n (α₁ ^ (t_ord * d₁)) (α₂ ^ (t_ord * d₂)) :=
    (PadicHankelVal.padicCongr_def p n _ _).mpr ⟨(h1.1.pow hp _).sub hp (h2.1.pow hp _), Or.inr hn⟩
  have hpow_d := hbase.pow hp (h1.1.pow hp _) q_d
  rw [← pow_mul, ← pow_mul, show t_ord * d₁ * q_d = (t_ord * q_d) * d₁ by ring,
    show t_ord * d₂ * q_d = (t_ord * q_d) * d₂ by ring] at hpow_d
  set x_pow : ℚ := α₁ ^ ((t_ord * q_d) * d₁)
  set y_pow : ℚ := α₂ ^ ((t_ord * q_d) * d₂)
  have hzpow_r := padicCongr_zpow_units hp (pow_ne_zero ((t_ord * q_d) * d₁) hα₁)
    (pow_ne_zero ((t_ord * q_d) * d₂) hα₂)
    (h1.1.pow hp ((t_ord * q_d) * d₁))
    (inv_pow α₁ ((t_ord * q_d) * d₁) ▸ h1.2.pow hp ((t_ord * q_d) * d₁))
    (h2.1.pow hp ((t_ord * q_d) * d₂))
    (inv_pow α₂ ((t_ord * q_d) * d₂) ▸ h2.2.pow hp ((t_ord * q_d) * d₂)) hpow_d r
  obtain ⟨_, _, hs_int⟩ :=
    isPadicInt_zpow_of_val_zero hp hα₂ hv₂ (s * (((t_ord * q_d) * d₁ : ℕ) : ℤ))
  obtain ⟨_, _, hXr_int⟩ := isPadicInt_zpow_of_val_zero hp
    (pow_ne_zero ((t_ord * q_d) * d₁) hα₁)
    (by rw [padicValRat.pow, hv₁, mul_zero]) r
  have hmul := hzpow_r.mul hp hXr_int hs_int
    (PadicHankelVal.padicCongr_refl hp n (α₂ ^ (s * (((t_ord * q_d) * d₁ : ℕ) : ℤ))))
  have hlhs : x_pow ^ r * α₂ ^ (s * (((t_ord * q_d) * d₁ : ℕ) : ℤ)) =
      (α₁ ^ r * α₂ ^ s) ^ ((t_ord * q_d) * d₁) := by
    dsimp only [x_pow]
    rw [mul_pow, ← zpow_natCast (α₁ ^ r), ← zpow_natCast (α₂ ^ s), ← zpow_natCast α₁,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm (((t_ord * q_d) * d₁ : ℕ) : ℤ) r]
  have hrhs : y_pow ^ r * α₂ ^ (s * (((t_ord * q_d) * d₁ : ℕ) : ℤ)) =
      (α₂ ^ (t_ord * q_d)) ^ (r * (d₂ : ℤ) + s * (d₁ : ℤ)) := by
    dsimp only [y_pow]
    rw [← zpow_natCast α₂, ← zpow_natCast α₂ (t_ord * q_d), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα₂]
    congr 1
    push_cast
    ring
  rwa [hlhs, hrhs] at hmul

/-- Every element of `PadicLogReduce.ordKernel p α₁ α₂` produces a $p$-integral rational unit
congruent to $1$ modulo $p^{\nu_p}$. -/
theorem ordKernel_zpow_padicCongr_one {p : ℕ} (hp : p.Prime) {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0) {v : ℤ × ℤ}
    (hmem : v ∈ PadicLogReduce.ordKernel p α₁ α₂) :
    PadicHankelVal.IsPadicInt p (α₁ ^ v.1 * α₂ ^ v.2) ∧
      PadicHankelVal.PadicCongr p (if p = 2 then 2 else 1) (α₁ ^ v.1 * α₂ ^ v.2) 1 := by
  have hu_int := (isPadicInt_zpow_of_val_zero hp hα₁ hv₁ v.1).2.2.mul hp
    (isPadicInt_zpow_of_val_zero hp hα₂ hv₂ v.2).2.2
  refine ⟨hu_int, (PadicHankelVal.padicCongr_def _ _ _ _).mpr
    ⟨hu_int.sub hp (PadicHankelVal.isPadicInt_one hp), ?_⟩⟩
  rcases (PadicLogReduce.mem_ordKernel_iff hp).mp hmem with heq1 | hval
  · exact Or.inl heq1
  · right
    have hcast : ((if p = 2 then 2 else 1 : ℕ) : ℤ) = if p = 2 then (2 : ℤ) else 1 := by
      split_ifs
      · simp
      · simp
    rwa [hcast]

/-! ### 2. Two-Bucket Rational Mahler Determinant Valuation Lower Bound -/

private theorem padicCongr_sum {ι : Type*} {p n : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hfg : ∀ i ∈ s, PadicHankelVal.PadicCongr p n (f i) (g i)) :
    PadicHankelVal.PadicCongr p n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PadicHankelVal.padicCongr_refl hp n 0
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (hfg a (Finset.mem_insert_self a s)).add hp
      (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))

private theorem padicCongr_prod {ι : Type*} {p n : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PadicHankelVal.IsPadicInt p (f i))
    (hfg : ∀ i ∈ s, PadicHankelVal.PadicCongr p n (f i) (g i)) :
    PadicHankelVal.IsPadicInt p (∏ i ∈ s, f i) ∧
      PadicHankelVal.PadicCongr p n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨PadicHankelVal.isPadicInt_one hp, PadicHankelVal.padicCongr_refl hp n 1⟩
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    obtain ⟨hs_int, hs_congr⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
    exact ⟨(hf a (Finset.mem_insert_self a s)).mul hp hs_int,
      (hfg a (Finset.mem_insert_self a s)).mul hp (hf a (Finset.mem_insert_self a s))
        hs_int hs_congr⟩

private theorem padicCongr_prod_zero {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (m : ι → ℕ) (f : ι → ℚ) (hf : ∀ i ∈ s, PadicHankelVal.PadicCongr p (m i) (f i) 0) :
    PadicHankelVal.PadicCongr p (∑ i ∈ s, m i) (∏ i ∈ s, f i) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (PadicHankelVal.padicCongr_def p 0 1 0).mpr
      ⟨by simpa using PadicHankelVal.isPadicInt_one hp, Or.inr (by simp)⟩
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    obtain ⟨ha_int, ha_disj⟩ := (PadicHankelVal.padicCongr_def p _ _ 0).mp
      (hf a (Finset.mem_insert_self a s))
    obtain ⟨hs_int, hs_disj⟩ := (PadicHankelVal.padicCongr_def p _ _ 0).mp
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    rw [sub_zero] at ha_int ha_disj hs_int hs_disj
    refine (PadicHankelVal.padicCongr_def p _ _ 0).mpr ⟨by simpa using ha_int.mul hp hs_int, ?_⟩
    rcases eq_or_ne (f a) 0 with hfa0 | hfa_ne
    · exact Or.inl (by simp [hfa0])
    · rcases eq_or_ne (∏ i ∈ s, f i) 0 with hfs0 | hfs_ne
      · exact Or.inl (by simp [hfs0])
      · right
        rw [sub_zero, padicValRat.mul hfa_ne hfs_ne, Nat.cast_add]
        linarith [ha_disj.resolve_left hfa_ne, hs_disj.resolve_left hfs_ne]

private theorem padicCongr_pow_zero_local {p m : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : PadicHankelVal.PadicCongr p m x 0) (k : ℕ) :
    PadicHankelVal.PadicCongr p (m * k) (x ^ k) 0 := by
  have h := padicCongr_prod_zero hp (Finset.range k) (fun _ ↦ m) (fun _ ↦ x) fun _ _ ↦ hx
  rwa [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm k m, Finset.prod_const,
    Finset.card_range] at h

private theorem ne_zero_of_padicCongr_one {p ν : ℕ} (hp : p.Prime) (hν : 1 ≤ ν) {z : ℚ}
    (hz1 : PadicHankelVal.PadicCongr p ν z 1) : z ≠ 0 := fun h0 ↦ by
  have : Fact p.Prime := ⟨hp⟩
  rcases ((PadicHankelVal.padicCongr_def p ν z 1).mp hz1).2 with heq | hval
  · norm_num [h0] at heq
  · rw [h0, zero_sub, padicValRat.neg, padicValRat.one] at hval
    omega

private theorem det_sum_rows_univ {N : ℕ} {β : Type*} [Fintype β]
    (A : Fin N → β → Fin N → ℚ) :
    (Matrix.of fun i j : Fin N ↦ ∑ b : β, A i b j).det =
      ∑ f : Fin N → β, (Matrix.of fun i j : Fin N ↦ A i (f i) j).det := by
  classical
  simp only [Matrix.det_apply, Matrix.of_apply]
  have hrow : ∀ σ : Equiv.Perm (Fin N),
      Equiv.Perm.sign σ • (∏ i : Fin N, ∑ b : β, A (σ i) b i) =
        ∑ f : Fin N → β, Equiv.Perm.sign σ • ∏ i : Fin N, A (σ i) (f (σ i)) i := fun σ ↦ by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.smul_sum]
    let eσ : (Fin N → β) ≃ (Fin N → β) :=
      { toFun := fun f i ↦ f (σ i)
        invFun := fun g i ↦ g (σ.symm i)
        left_inv := fun f ↦ funext fun i ↦ by simp
        right_inv := fun g ↦ funext fun i ↦ by simp }
    exact (Equiv.sum_comp eσ fun g ↦ Equiv.Perm.sign σ • ∏ i : Fin N, A (σ i) (g i) i).symm
  simp_rw [hrow]
  exact Finset.sum_comm

/-- **Two-Bucket Rational Mahler Determinant Valuation Lower Bound**: when $u_j^c \equiv z^{x_j}
\pmod{p^n}$ for $c_{\mathrm{ord}} \in [1/3, 1]$ and $n \ge c_{\mathrm{ord}} \nu_p N$, any nonzero
$N \times N$ Baker-binomial interpolation determinant ($N \ge 3$) satisfies
$v_p(\det M) \ge \nu_p\bigl(\frac{1 + 2 c_{\mathrm{ord}} - c_{\mathrm{ord}}^2}{4} N^2 - \frac{N}{2}
- \sum_i k_i\bigr)$. -/
theorem padicValRat_interp_det_ge_two_bucket {p N c n : ℕ} (hp : p.Prime) (hN : 3 ≤ N)
    (hc : 1 ≤ c) (hcop : Nat.Coprime p c) (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ)
    (z : ℚ) (u : Fin N → ℚ) (hz : PadicHankelVal.IsPadicInt p z)
    (hz1 : PadicHankelVal.PadicCongr p (if p = 2 then 2 else 1) z 1)
    (hu : ∀ j : Fin N, PadicHankelVal.IsPadicInt p (u j) ∧
      PadicHankelVal.PadicCongr p (if p = 2 then 2 else 1) (u j) 1)
    (hpow : ∀ j : Fin N, PadicHankelVal.PadicCongr p n ((u j) ^ c) (z ^ (x j)))
    {c_ord : ℝ} (hc_lo : 1 / 3 ≤ c_ord) (hc_hi : c_ord ≤ 1)
    (hn : c_ord * (((if p = 2 then 2 else 1) * N : ℕ) : ℝ) ≤ (n : ℝ)) :
    let M : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) * (u j) ^ (w i)
    M.det ≠ 0 →
      (((if p = 2 then 2 else 1 : ℕ) : ℝ) *
        (((1 + 2 * c_ord - c_ord ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) -
          ∑ i : Fin N, (k i : ℝ))) ≤ (padicValRat p M.det : ℝ) := by
  classical
  intro M hdet
  let ν : ℕ := if p = 2 then 2 else 1
  have hν_pos : 1 ≤ ν := by
    dsimp only [ν]
    split_ifs
    · omega
    · omega
  have hn' : c_ord * (ν : ℝ) * (N : ℝ) ≤ (n : ℝ) := by
    change c_ord * (((ν * N : ℕ) : ℝ)) ≤ (n : ℝ) at hn
    rwa [Nat.cast_mul, ← mul_assoc] at hn
  let K : ℕ := ν * N ^ 2 + 1
  have hK_pos : 1 ≤ K := by omega
  let m₀ : ℕ := min n K
  obtain ⟨θ, hθ_int, hθ_1, hθc_z⟩ :=
    PadicSublatLift.exists_prime_coprime_root_mod (K := K) hp hK_pos hcop hz hz1
  have hθ_ne := ne_zero_of_padicCongr_one hp hν_pos hθ_1
  let v : Fin N → ℚ := fun j ↦ u j * θ ^ (-x j)
  have hz_ne := ne_zero_of_padicCongr_one hp hν_pos hz1
  have hθc_int := hθ_int.pow hp c
  have hθc_1 : PadicHankelVal.PadicCongr p ν (θ ^ c) 1 := by
    simpa only [one_pow] using hθ_1.pow hp hθ_int c
  have hv_props : ∀ j : Fin N, PadicHankelVal.IsPadicInt p (v j) ∧
      PadicHankelVal.PadicCongr p ν (v j) 1 ∧ PadicHankelVal.PadicCongr p m₀ (v j) 1 := fun j ↦ by
    have hθ_nx_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos hθ_int hθ_1 (-x j)
    have hθ_nx_1 := PadicHankelVal.padicCongr_zpow_one hp hν_pos hθ_int hθ_1 (-x j)
    have hv_int := (hu j).1.mul hp hθ_nx_int
    have hv_1 : PadicHankelVal.PadicCongr p ν (v j) 1 := by
      simpa only [mul_one] using (hu j).2.mul hp (hu j).1 hθ_nx_int hθ_nx_1
    have hθcx_congr := padicCongr_zpow_units hp (pow_ne_zero c hθ_ne) hz_ne hθc_int
      (by simpa [zpow_neg_one] using
        PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos hθc_int hθc_1 (-1))
      hz (by simpa [zpow_neg_one] using
        PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos hz hz1 (-1)) hθc_z (-x j)
    have hθcx_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos hθc_int hθc_1 (-x j)
    have hvc_1 : PadicHankelVal.PadicCongr p m₀ ((v j) ^ c) 1 := by
      rw [show (v j) ^ c = (u j) ^ c * (θ ^ c) ^ (-x j) by
        dsimp only [v]
        rw [mul_pow, ← zpow_natCast (θ ^ (-x j)) c, ← zpow_natCast θ c, ← zpow_mul, ← zpow_mul,
          mul_comm (-x j) (c : ℤ)]]
      have hm := ((hpow j).mono (min_le_left n K)).mul hp ((hu j).1.pow hp c) hθcx_int
        (hθcx_congr.mono (min_le_right n K))
      rwa [← zpow_add₀ hz_ne, add_neg_cancel, zpow_zero] at hm
    refine ⟨hv_int, hv_1, PadicHankelVal.padicCongr_of_pow_padicCongr hp hν_pos hc hcop hv_int
      (PadicHankelVal.isPadicInt_one hp) hv_1 (PadicHankelVal.padicCongr_refl hp ν 1) ?_⟩
    rwa [one_pow]
  let δ : Fin N → ℚ := fun j ↦ v j - 1
  have hδ_congr : ∀ j : Fin N, PadicHankelVal.PadicCongr p m₀ (δ j) 0 := fun j ↦ by
    simpa [δ] using (hv_props j).2.2.sub hp (PadicHankelVal.padicCongr_refl hp m₀ 1)
  let rowScalar : Fin N → Fin K × Fin K → ℚ := fun i mt ↦
    (θ ^ (w i) - 1) ^ mt.1.1 * (PadicHankelVal.binomPoly mt.2.1).eval (w i : ℚ)
  let polyRow : Fin N → ℕ → ℚ[X] := fun i m ↦
    Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i) * PadicHankelVal.binomPoly m
  let baseEntry : Fin N → Fin K × Fin K → Fin N → ℚ := fun i mt j ↦
    (polyRow i mt.1.1).eval (x j : ℚ) * (δ j) ^ mt.2.1
  let M_trunc : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
    ∑ mt : Fin K × Fin K, rowScalar i mt * baseEntry i mt j
  have hmc_int : ∀ (a : ℕ) (y : ℤ), PadicHankelVal.IsPadicInt p
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) a).eval (y : ℚ)) := fun a y ↦ by
    rw [PadicHankelVal.eval_multichoose_intCast]
    exact PadicHankelVal.isPadicInt_intCast hp _
  have hM_int : ∀ i j : Fin N, PadicHankelVal.IsPadicInt p (M i j) := fun i j ↦
    (hmc_int (k i) (x j)).mul hp
      (PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos (hu j).1 (hu j).2 (w i))
  have hM_congr_trunc : ∀ i j : Fin N, PadicHankelVal.PadicCongr p K (M i j) (M_trunc i j) :=
    fun i j ↦ by
      have hθx_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos hθ_int hθ_1 (x j)
      have hθx_1 := PadicHankelVal.padicCongr_zpow_one hp hν_pos hθ_int hθ_1 (x j)
      have hmah_θ : PadicHankelVal.PadicCongr p K ((θ ^ (x j)) ^ (w i))
          (PadicHankelVal.mahlerPow θ (w i) (x j : ℚ) K) := by
        simpa only [Nat.cast_one, div_one] using
          PadicHankelVal.padicCongr_zpow_mahlerPow (p := p) (c := 1) (n := K) hp le_rfl
            (Nat.coprime_one_right p) hK_pos hθ_int hθ_1 hθx_int hθx_1 (x j)
            (by simpa only [pow_one] using PadicHankelVal.padicCongr_refl hp K (θ ^ (x j))) (w i)
      have hvw_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos
        (hv_props j).1 (hv_props j).2.1 (w i)
      have hvw_1 := PadicHankelVal.padicCongr_zpow_one hp hν_pos
        (hv_props j).1 (hv_props j).2.1 (w i)
      have hmah_v : PadicHankelVal.PadicCongr p K ((v j) ^ (w i))
          (PadicHankelVal.mahlerPow (v j) 1 (w i : ℚ) K) := by
        simpa only [zpow_one, Nat.cast_one, div_one] using
          PadicHankelVal.padicCongr_zpow_mahlerPow (p := p) (c := 1) (n := K) hp le_rfl
            (Nat.coprime_one_right p) hK_pos (hv_props j).1 (hv_props j).2.1 hvw_int hvw_1 (w i)
            (by simpa only [pow_one] using PadicHankelVal.padicCongr_refl hp K ((v j) ^ (w i))) 1
      have hprod_mah := hmah_θ.mul hp
        (PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos hθx_int hθx_1 (w i))
        hvw_int hmah_v
      have hu_split : (u j) ^ (w i) = (θ ^ (x j)) ^ (w i) * (v j) ^ (w i) := by
        rw [show u j = θ ^ (x j) * v j by
          dsimp only [v]
          rw [mul_comm (u j), ← mul_assoc, ← zpow_add₀ hθ_ne, add_neg_cancel, zpow_zero, one_mul],
          mul_zpow]
      rw [← hu_split] at hprod_mah
      have hentry := (PadicHankelVal.padicCongr_refl hp K _).mul hp (hmc_int (k i) (x j))
        (PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos (hu j).1 (hu j).2 (w i))
        hprod_mah
      have hrhs_eq : (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) *
          (PadicHankelVal.mahlerPow θ (w i) (x j : ℚ) K *
            PadicHankelVal.mahlerPow (v j) 1 (w i : ℚ) K) = M_trunc i j := by
        dsimp only [M_trunc, Matrix.of_apply, rowScalar, baseEntry, polyRow]
        rw [PadicHankelVal.mahlerPow_def, PadicHankelVal.mahlerPow_def, zpow_one,
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Fintype.sum_mul_sum,
          Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun mt _ ↦ ?_
        simp only [Polynomial.eval_mul, δ]
        ring
      rwa [hrhs_eq] at hentry
  have hdet_congr_K : PadicHankelVal.PadicCongr p K M.det M_trunc.det := by
    rw [Matrix.det_apply, Matrix.det_apply]
    refine padicCongr_sum hp Finset.univ _ _ fun σ _ ↦ ?_
    obtain ⟨hp_int, hp_congr⟩ := padicCongr_prod hp Finset.univ (fun i ↦ M (σ i) i)
      (fun i ↦ M_trunc (σ i) i) (fun i _ ↦ hM_int (σ i) i) (fun i _ ↦ hM_congr_trunc (σ i) i)
    simpa only [Units.smul_def, zsmul_eq_mul] using
      (PadicHankelVal.padicCongr_refl hp K (Equiv.Perm.sign σ : ℚ)).mul hp
        (PadicHankelVal.isPadicInt_intCast hp _) hp_int hp_congr
  let B_real : ℝ := (ν : ℝ) *
    (((1 + 2 * c_ord - c_ord ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - ∑ i : Fin N, (k i : ℝ))
  let B_nat : ℕ := ⌈max 0 B_real⌉₊
  have hK_cast : (K : ℝ) = (ν : ℝ) * (N : ℝ) ^ 2 + 1 := by
    dsimp only [K]
    push_cast
    ring
  have hB_le_K : B_nat ≤ K := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg K) (by
    rw [hK_cast]
    dsimp only [B_real]
    have hquad : (1 + 2 * c_ord - c_ord ^ 2) / 4 ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - c_ord)]
    have hk_nn : 0 ≤ ∑ i : Fin N, (k i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith [sq_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) ν]))
  have hm0_ge : c_ord * (ν : ℝ) * (N : ℝ) ≤ (m₀ : ℝ) := by
    dsimp only [m₀]
    rw [Nat.cast_min, hK_cast]
    exact le_min hn' (by nlinarith [hc_hi, (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN),
      (show (1 : ℝ) ≤ (ν : ℝ) by exact_mod_cast hν_pos)])
  have htrunc_B : PadicHankelVal.PadicCongr p B_nat M_trunc.det 0 := by
    dsimp only [M_trunc]
    rw [det_sum_rows_univ (fun i mt j ↦ rowScalar i mt * baseEntry i mt j)]
    simpa using padicCongr_sum hp Finset.univ _ (fun _ ↦ 0) fun f _ ↦ by
      have hfac := Matrix.det_mul_column (fun i ↦ rowScalar i (f i))
        (Matrix.of fun i j : Fin N ↦ baseEntry i (f i) j)
      simp only [Matrix.of_apply] at hfac
      rw [hfac]
      by_cases hsmall : (∑ i : Fin N, ((k i + (f i).1.1 : ℕ) : ℝ)) +
          c_ord * (N : ℝ) * (∑ i : Fin N, ((f i).2.1 : ℝ)) <
          (1 + 2 * c_ord - c_ord ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2
      · have hdeg : ∀ i : Fin N, (polyRow i (f i).1.1).natDegree ≤ k i + (f i).1.1 := fun i ↦ by
          dsimp only [polyRow]
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [TauCeti.natDegree_multichoose_X_add_one, PadicHankelVal.natDegree_binomPoly]
        have hdet0 := PadicSublatLift.det_vanish_rat_two_bucket hdeg (fun j ↦ (x j : ℚ)) δ
          (fun i ↦ (f i).2.1) hc_lo hsmall
        dsimp only [baseEntry]
        rw [hdet0, mul_zero]
        exact PadicHankelVal.padicCongr_refl hp B_nat 0
      · push Not at hsmall
        have hrow_mod : PadicHankelVal.PadicCongr p (∑ i : Fin N, ν * (f i).1.1)
            (∏ i : Fin N, rowScalar i (f i)) 0 :=
          padicCongr_prod_zero hp Finset.univ (fun i ↦ ν * (f i).1.1) (fun i ↦ rowScalar i (f i))
            fun i _ ↦ by
              dsimp only [rowScalar]
              have hθw0 : PadicHankelVal.PadicCongr p ν (θ ^ (w i) - 1) 0 := by
                simpa using (PadicHankelVal.padicCongr_zpow_one hp hν_pos hθ_int hθ_1 (w i)).sub hp
                  (PadicHankelVal.padicCongr_refl hp ν 1)
              obtain ⟨zb, hzb⟩ := PadicHankelVal.eval_binomPoly_intCast_mem_int (f i).2.1 (w i)
              have hθw_int := ((PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν_pos
                hθ_int hθ_1 (w i)).sub hp (PadicHankelVal.isPadicInt_one hp)).pow hp (f i).1.1
              simpa only [zero_mul] using (padicCongr_pow_zero_local hp hθw0 (f i).1.1).mul hp
                hθw_int (hzb ▸ PadicHankelVal.isPadicInt_intCast hp zb)
                (PadicHankelVal.padicCongr_refl hp (ν * (f i).1.1) _)
        have hbase_mod : PadicHankelVal.PadicCongr p (∑ i : Fin N, m₀ * (f i).2.1)
            (Matrix.of fun i j : Fin N ↦ baseEntry i (f i) j).det 0 := by
          rw [Matrix.det_apply]
          simpa using padicCongr_sum hp Finset.univ _ (fun _ ↦ 0) fun σ _ ↦ by
            rw [← Equiv.sum_comp σ (fun i : Fin N ↦ m₀ * (f i).2.1)]
            have hprod_σ := padicCongr_prod_zero hp Finset.univ (fun i ↦ m₀ * (f (σ i)).2.1)
              (fun i ↦ baseEntry (σ i) (f (σ i)) i) fun i _ ↦ by
                dsimp only [baseEntry, polyRow]
                obtain ⟨zb, hzb⟩ :=
                  PadicHankelVal.eval_binomPoly_intCast_mem_int (f (σ i)).1.1 (x i)
                have hpoly_int : PadicHankelVal.IsPadicInt p
                    ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k (σ i)) *
                      PadicHankelVal.binomPoly (f (σ i)).1.1).eval (x i : ℚ)) := by
                  rw [Polynomial.eval_mul]
                  exact (hmc_int (k (σ i)) (x i)).mul hp
                    (hzb ▸ PadicHankelVal.isPadicInt_intCast hp zb)
                have hδ_int :=
                  ((hv_props i).1.sub hp (PadicHankelVal.isPadicInt_one hp)).pow hp (f (σ i)).2.1
                simpa only [mul_zero] using (PadicHankelVal.padicCongr_refl hp _ _).mul hp
                  hpoly_int hδ_int (padicCongr_pow_zero_local hp (hδ_congr i) (f (σ i)).2.1)
            have hp_int : PadicHankelVal.IsPadicInt p
                (∏ i : Fin N, baseEntry (σ i) (f (σ i)) i) := by
              simpa using ((PadicHankelVal.padicCongr_def _ _ _ _).mp hprod_σ).1
            simpa only [Units.smul_def, zsmul_eq_mul, mul_zero, Matrix.of_apply] using
              (PadicHankelVal.padicCongr_refl hp _ (Equiv.Perm.sign σ : ℚ)).mul hp
                (PadicHankelVal.isPadicInt_intCast hp _) hp_int hprod_σ
        have htot := padicCongr_prod_zero hp Finset.univ
          (![∑ i : Fin N, ν * (f i).1.1, ∑ i : Fin N, m₀ * (f i).2.1] : Fin 2 → ℕ)
          (![∏ i : Fin N, rowScalar i (f i),
            (Matrix.of fun i j : Fin N ↦ baseEntry i (f i) j).det] : Fin 2 → ℚ)
          fun idx_p _ ↦ by
            fin_cases idx_p
            · exact hrow_mod
            · exact hbase_mod
        simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at htot
        refine htot.mono (Nat.ceil_le.mpr (max_le (Nat.cast_nonneg _) ?_))
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        push_cast
        have hsplit_k : ∑ i : Fin N, ((k i + (f i).1.1 : ℕ) : ℝ) =
            (∑ i : Fin N, (k i : ℝ)) + ∑ i : Fin N, ((f i).1.1 : ℝ) := by
          push_cast
          exact Finset.sum_add_distrib
        rw [hsplit_k] at hsmall
        have hm0_mul := mul_le_mul_of_nonneg_right hm0_ge
          (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ Nat.cast_nonneg (f i).2.1)
        have hν_mul := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) ν)
        dsimp only [B_real]
        linarith
  have hM_B := (hdet_congr_K.mono hB_le_K).trans hp htrunc_B
  have hval_ge : (B_nat : ℤ) ≤ padicValRat p M.det := by
    simpa only [sub_zero] using
      ((PadicHankelVal.padicCongr_def p B_nat M.det 0).mp hM_B).2.resolve_left hdet
  exact ((le_max_right 0 B_real).trans (Nat.le_ceil _)).trans (by exact_mod_cast hval_ge)

/-! ### 3. Sublattice Diamond Pigeonhole and Nonzero Interpolation Determinant -/

/-- **Sublattice Lattice-Diamond Cardinality Lower Bound**: coset pigeonhole on
$\Omega_{T_{\mathrm{in}}}(a_1, a_2)$ shifted by a centered coset representative yields at least
$2 L_{\mathrm{req}} + 1$ points of $L$ inside $\Omega_T(a_1, a_2)$. -/
theorem card_sublattice_diamond_ge (L : AddSubgroup (ℤ × ℤ)) {d L_req : ℕ} (hd : 1 ≤ d)
    (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d) {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : (Real.sqrt (((d * L_req : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) +
      sublatCosetShift d a₁ a₂ ≤ T) :
    2 * L_req + 1 ≤
      Nat.card {p : ℤ × ℤ // p ∈ LaurentZero.latticeDiamond a₁ a₂ T ∧ p ∈ L} := by
  classical
  obtain ⟨R_cos, e_cos, hR_card, hR_norm, he_mk⟩ :=
    PadicSublatBase.exists_centered_coset_finset_shift L hd hcard ha₁ ha₂
  let T_in : ℝ := (Real.sqrt (((d * L_req : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂)
  have hcard_in : 2 * (d * L_req) + 1 ≤ (LaurentZero.latticeDiamond a₁ a₂ T_in).card :=
    LaurentZero.card_latticeDiamond_ge ha₁ ha₂ le_rfl
  let f_cos : (ℤ × ℤ) → ℤ × ℤ := fun v ↦ (e_cos (QuotientAddGroup.mk v)).1
  have hex_c : ∃ c₀ ∈ R_cos,
      2 * L_req < ((LaurentZero.latticeDiamond a₁ a₂ T_in).filter fun v ↦ f_cos v = c₀).card := by
    by_contra! hle
    have hsum : (LaurentZero.latticeDiamond a₁ a₂ T_in).card =
        ∑ c ∈ R_cos, ((LaurentZero.latticeDiamond a₁ a₂ T_in).filter fun v ↦ f_cos v = c).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact (congrArg Finset.card
        (Finset.filter_true_of_mem fun v _ ↦ (e_cos (QuotientAddGroup.mk v)).2)).symm
    have hbd : ∑ c ∈ R_cos,
        ((LaurentZero.latticeDiamond a₁ a₂ T_in).filter fun v ↦ f_cos v = c).card ≤
        d * (2 * L_req) :=
      (Finset.sum_le_sum hle).trans_eq (by rw [Finset.sum_const, hR_card, smul_eq_mul])
    nlinarith [hcard_in, hsum, hbd]
  obtain ⟨c₀, hc₀_mem, hfib_gt⟩ := hex_c
  set F := (LaurentZero.latticeDiamond a₁ a₂ T_in).filter fun v ↦ f_cos v = c₀
  set S_out := (LaurentZero.latticeDiamond a₁ a₂ T).filter (· ∈ L)
  have hle_card := Finset.card_le_card_of_injOn (fun v : ℤ × ℤ ↦ v - c₀)
    (s := F) (t := S_out) (fun v hv ↦ by
      rw [Finset.mem_coe] at hv ⊢
      rw [Finset.mem_filter] at hv ⊢
      rw [LaurentZero.mem_latticeDiamond ha₁ ha₂] at hv ⊢
      have htri1 : |((v - c₀).1 : ℝ)| ≤ |(v.1 : ℝ)| + |(c₀.1 : ℝ)| := by
        simpa only [Prod.fst_sub, Int.cast_sub] using abs_sub (v.1 : ℝ) (c₀.1 : ℝ)
      have htri2 : |((v - c₀).2 : ℝ)| ≤ |(v.2 : ℝ)| + |(c₀.2 : ℝ)| := by
        simpa only [Prod.snd_sub, Int.cast_sub] using abs_sub (v.2 : ℝ) (c₀.2 : ℝ)
      have hc_norm : a₁ * |(c₀.1 : ℝ)| + a₂ * |(c₀.2 : ℝ)| ≤ sublatCosetShift d a₁ a₂ :=
        hR_norm c₀ hc₀_mem
      dsimp only [T_in] at hv
      refine ⟨by nlinarith [hc_norm, hv.1, hT], ?_⟩
      have hmk : QuotientAddGroup.mk c₀ = (QuotientAddGroup.mk v : (ℤ × ℤ) ⧸ L) := by
        rw [← hv.2]
        exact he_mk (QuotientAddGroup.mk v)
      simpa only [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp hmk)
    fun _ _ _ _ h ↦ sub_left_injective h
  have hcard_eq : Nat.card {p : ℤ × ℤ // p ∈ LaurentZero.latticeDiamond a₁ a₂ T ∧ p ∈ L} =
      S_out.card := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter.symm)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

/-- **Sublattice Coset-Pigeonhole Nonzero Interpolation Determinant**: existence of $N$ distinct
points in $\Omega_{T_1 + T_2}(a_1, a_2) \cap L$ giving a nonzero rational Baker-binomial
interpolation determinant on $\mathcal{I}(M, q, c_0)$. -/
theorem exists_rat_nonzero_interp_det_sublattice {M q c₀ d t_ord : ℕ} (hM : 1 ≤ M) (hq : 3 ≤ q)
    (hd : 1 ≤ d) (ht : 1 ≤ t_ord) (L : AddSubgroup (ℤ × ℤ)) (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d)
    {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {d₁ d₂ : ℤ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hcop : Int.gcd d₁ d₂ = 1) (ht_dvd : ∀ m : ℤ, m • (d₁, -d₂) ∈ L → (t_ord : ℤ) ∣ m)
    (h2T : 2 * (((Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) +
        sublatCosetShift d a₁ a₂) +
      ((Real.sqrt (((d * (q * M ^ 2 + 2 * M * c₀) : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) +
        sublatCosetShift d a₁ a₂)) < (t_ord : ℝ) * ((d₁ : ℝ) * a₁ + (d₂ : ℝ) * a₂))
    (idx : Fin (LaurentZero.liftedTriSet M q c₀).card ≃ ↥(LaurentZero.liftedTriSet M q c₀)) :
    let ch : ℝ := sublatCosetShift d a₁ a₂
    let T₁ : ℝ := (Real.sqrt (((d * M : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) + ch
    let T₂ : ℝ :=
      (Real.sqrt (((d * (q * M ^ 2 + 2 * M * c₀) : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) +
        ch
    ∃ pts : Fin (LaurentZero.liftedTriSet M q c₀).card → ℤ × ℤ,
      Function.Injective pts ∧
      (∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ (T₁ + T₂) ∧ pts j ∈ L) ∧
      (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q c₀).card ↦
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
            (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
          (α₁ ^ (pts j).1 * α₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det ≠ 0 := by
  classical
  intro ch T₁ T₂
  let S₁ := (LaurentZero.latticeDiamond a₁ a₂ T₁).filter (· ∈ L)
  let S₂ := (LaurentZero.latticeDiamond a₁ a₂ T₂).filter (· ∈ L)
  let S₁₂ := (LaurentZero.latticeDiamond a₁ a₂ (T₁ + T₂)).filter (· ∈ L)
  have hncard : ∀ T : ℝ,
      Nat.card {p : ℤ × ℤ // p ∈ LaurentZero.latticeDiamond a₁ a₂ T ∧ p ∈ L} =
        ((LaurentZero.latticeDiamond a₁ a₂ T).filter (· ∈ L)).card := fun T ↦ by
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter.symm)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard₁ : 2 * M + 1 ≤ S₁.card :=
    hncard T₁ ▸ card_sublattice_diamond_ge L hd hcard ha₁ ha₂ (le_rfl : _ ≤ T₁)
  have hcard₂ : 2 * (q * M ^ 2 + 2 * M * c₀) + 1 ≤ S₂.card :=
    hncard T₂ ▸ card_sublattice_diamond_ge L hd hcard ha₁ ha₂ (le_rfl : _ ≤ T₂)
  have hsum_mem : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, p₁ + p₂ ∈ S₁₂ := fun p₁ hp₁ p₂ hp₂ ↦ by
    rw [Finset.mem_filter] at hp₁ hp₂ ⊢
    exact ⟨LaurentZero.add_mem_latticeDiamond ha₁ ha₂ hp₁.1 hp₂.1,
      AddSubgroup.add_mem L hp₁.2 hp₂.2⟩
  have hinj_x : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * d₂ + p.2 * d₁) (S₁₂ : Set (ℤ × ℤ)) :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, LaurentZero.mem_latticeDiamond ha₁ ha₂] at hp₁ hp₂
      let dr : ℤ := p₁.1 - p₂.1
      let ds : ℤ := p₁.2 - p₂.2
      have hrel : dr * d₂ = (-ds) * d₁ := by
        dsimp only [dr, ds]
        linarith
      obtain ⟨m, hm⟩ : d₁ ∣ dr :=
        (Int.isCoprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_right ⟨-ds, by linarith⟩
      have h0_mul : d₁ * (ds + d₂ * m) = 0 := by
        rw [hm] at hrel
        linarith
      have hds : ds = -d₂ * m := by linarith [(mul_eq_zero.mp h0_mul).resolve_left hd₁.ne']
      by_cases hm0 : m = 0
      · subst hm0
        exact Prod.ext (by omega) (by omega)
      · have hsub_L : m • (d₁, -d₂) ∈ L := by
          have heq_p : m • (d₁, -d₂) = p₁ - p₂ := by
            ext
            · dsimp only [Prod.smul_fst, smul_eq_mul, Prod.fst_sub, dr] at hm ⊢
              linarith
            · dsimp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub, ds] at hds ⊢
              linarith
          rw [heq_p]
          exact AddSubgroup.sub_mem L hp₁.2 hp₂.2
        obtain ⟨q_m, hq_m⟩ := ht_dvd m hsub_L
        have hq_abs : (1 : ℝ) ≤ |(q_m : ℝ)| := by
          exact_mod_cast Int.one_le_abs fun h0 ↦ hm0 (by rw [hq_m, h0, mul_zero])
        have ht_pos : (0 : ℝ) < (t_ord : ℝ) := Nat.cast_pos.mpr ht
        have hm_abs : (t_ord : ℝ) ≤ |(m : ℝ)| := by
          rw [show (m : ℝ) = (t_ord : ℝ) * (q_m : ℝ) by exact_mod_cast hq_m, abs_mul,
            abs_of_pos ht_pos]
          nlinarith
        have hdr_abs : |(dr : ℝ)| = |(m : ℝ)| * (d₁ : ℝ) := by
          rw [show (dr : ℝ) = (d₁ : ℝ) * (m : ℝ) by exact_mod_cast hm, abs_mul,
            abs_of_pos (by exact_mod_cast hd₁), mul_comm]
        have hds_abs : |(ds : ℝ)| = |(m : ℝ)| * (d₂ : ℝ) := by
          rw [show (ds : ℝ) = -(d₂ : ℝ) * (m : ℝ) by exact_mod_cast hds, abs_mul, abs_neg,
            abs_of_pos (by exact_mod_cast hd₂), mul_comm]
        have htri1 : |(dr : ℝ)| ≤ |(p₁.1 : ℝ)| + |(p₂.1 : ℝ)| := by
          simpa only [dr, Int.cast_sub] using abs_sub (p₁.1 : ℝ) (p₂.1 : ℝ)
        have htri2 : |(ds : ℝ)| ≤ |(p₁.2 : ℝ)| + |(p₂.2 : ℝ)| := by
          simpa only [ds, Int.cast_sub] using abs_sub (p₁.2 : ℝ) (p₂.2 : ℝ)
        have hd_pos : 0 < (d₁ : ℝ) * a₁ + (d₂ : ℝ) * a₂ := by
          have : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
          have : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂
          positivity
        dsimp only [T₁, T₂, ch] at hp₁ hp₂
        nlinarith
  let N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
  let rowVec : Fin N → (↥S₁₂ → ℚ) := fun i z ↦
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
        (((z.1.1 * d₂ + z.1.2 * d₁ : ℤ) : ℚ)) * (α₁ ^ z.1.1 * α₂ ^ z.1.2) ^ (idx i).1.2
  have hli_row : LinearIndependent ℚ rowVec := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    let P : (ℚ[X])[X] := ∑ i : Fin N, Polynomial.C (Polynomial.C (c i) *
      Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1) * Polynomial.X ^ (idx i).1.2
    have hP_Y : P.natDegree ≤ 2 * M :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ by
        dsimp only [Function.comp_apply]
        have hmem := (LaurentZero.mem_liftedTriSet.mp (idx i).2).1
        exact Polynomial.natDegree_mul_le.trans
          ((add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)).trans
            (by omega)))
    have hP_X : ∀ l, (P.coeff l).natDegree ≤ LaurentZero.liftedTriDeg M q c₀ l := fun l ↦ by
      simp only [P, Polynomial.finsetSum_coeff]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hl
      · subst hl
        rw [mul_one]
        have hkle := (LaurentZero.mem_liftedTriSet.mp (idx i).2).2
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, TauCeti.natDegree_multichoose_X_add_one ((idx i).1.1)]
        omega
      · simp
    have hvan : ∀ p ∈ S₁₂,
        P.evalEval ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ) (α₁ ^ p.1 * α₂ ^ p.2) = 0 :=
      fun p hp ↦ by
        simp only [P, PadicSublatBase.evalBivar_sum_rat]
        have hterm : ∀ i : Fin N,
            (Polynomial.C (Polynomial.C (c i) *
              Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1) *
                Polynomial.X ^ (idx i).1.2).evalEval
              ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ) (α₁ ^ p.1 * α₂ ^ p.2) = c i * rowVec i ⟨p, hp⟩ :=
          fun i ↦ by
            rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
              Polynomial.evalEval_X, Polynomial.eval_mul, Polynomial.eval_C]
            simp only [rowVec, mul_assoc]
        simp_rw [hterm]
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
          congr_fun hc ⟨p, hp⟩
    have hP0 : P = 0 := by
      by_contra hPne
      exact PadicSublatBase.zero_estimate_rat_sublattice hα₁ hα₂ hindep hM hq S₁ S₂ S₁₂ hcard₁
        hcard₂ hsum_mem hinj_x P hPne hP_Y hP_X hvan
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    let S_nz : Finset (Fin N) := Finset.univ.filter fun i ↦ c i ≠ 0
    obtain ⟨imax, himax_mem, himax_ge⟩ := Finset.exists_max_image S_nz (fun i ↦ (idx i).1.1)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let kmax := (idx imax).1.1
    let lmax := (idx imax).1.2
    have hcoeff0 : (P.coeff lmax).coeff kmax = 0 := by
      rw [hP0, Polynomial.coeff_zero, Polynomial.coeff_zero]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff0
    rw [Finset.sum_eq_single imax] at hcoeff0
    · simp only [lmax, ↓reduceIte, mul_one, Polynomial.coeff_C_mul] at hcoeff0
      have hne_q : Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax ≠ 0 :=
        Polynomial.degree_ne_bot.mp
          (TauCeti.degree_multichoose_X_add_one kmax ▸ WithBot.coe_ne_bot)
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne_q
      rw [Polynomial.leadingCoeff, TauCeti.natDegree_multichoose_X_add_one kmax] at hlc
      exact mul_ne_zero (Finset.mem_filter.mp himax_mem).2 hlc hcoeff0
    · intro i _ hi_ne
      split_ifs with hl
      · rw [mul_one, Polynomial.coeff_C_mul]
        by_cases hci : c i = 0
        · simp [hci]
        · have hk_le := himax_ge i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          have hk_ne : (idx i).1.1 ≠ kmax := fun hk_eq ↦
            hi_ne (idx.injective (Subtype.ext (Prod.ext hk_eq hl.symm)))
          have hdeg := TauCeti.natDegree_multichoose_X_add_one (idx i).1.1
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  obtain ⟨pts', hpts'_inj, hB_det⟩ :=
    PadicSublatBase.exists_det_ne_zero_of_row_li_rat rowVec hli_row
  refine ⟨fun j ↦ (pts' j).1, fun _ _ h ↦ hpts'_inj (Subtype.ext h),
    fun j ↦ Finset.mem_filter.mp (pts' j).2, ?_⟩
  let scale : Fin N → ℚ := fun j ↦ (α₁ ^ (pts' j).1.1 * α₂ ^ (pts' j).1.2) ^ (-(M : ℤ))
  let B : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ rowVec i (pts' j)
  have hmat_eq : (Matrix.of fun i j : Fin N ↦
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
            ((((pts' j).1.1 * d₂ + (pts' j).1.2 * d₁ : ℤ) : ℚ)) *
          (α₁ ^ (pts' j).1.1 * α₂ ^ (pts' j).1.2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))) =
      Matrix.of fun i j : Fin N ↦ scale j * B i j := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, B, rowVec, scale]
    let y : ℚ := α₁ ^ (pts' j).1.1 * α₂ ^ (pts' j).1.2
    have hy : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hα₁) (zpow_ne_zero _ hα₂)
    rw [show y ^ (((idx i).1.2 : ℤ) - (M : ℤ)) = y ^ (-(M : ℤ)) * y ^ (idx i).1.2 by
      rw [← zpow_natCast y (idx i).1.2, ← zpow_add₀ hy, neg_add_eq_sub]]
    ring
  rw [hmat_eq, Matrix.det_mul_row scale B]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    zpow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hα₁) (zpow_ne_zero _ hα₂))) hB_det

/-! ### 4. Sublattice $L^2$ Cauchy-Schwarz and Coset-Parallelogram Top-$N$ Valuation Bound -/

private theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has]
    let SA : ℝ := ∑ i ∈ s, f i ^ 2
    let SB : ℝ := ∑ i ∈ s, g i ^ 2
    let SC : ℝ := ∑ i ∈ s, f i * g i
    change (f a * g a + SC) ^ 2 ≤ (f a ^ 2 + SA) * (g a ^ 2 + SB)
    change SC ^ 2 ≤ SA * SB at ih
    have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSC_le : |SC| ≤ Real.sqrt SA * Real.sqrt SB :=
      (Real.abs_le_sqrt ih).trans_eq (Real.sqrt_mul hSA SB)
    have hprod : (f a * g a) * SC ≤ (|f a| * |g a|) * (Real.sqrt SA * Real.sqrt SB) := by
      have h1 := (le_abs_self ((f a * g a) * SC)).trans_eq (abs_mul (f a * g a) SC)
      rw [abs_mul (f a) (g a)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hSC_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have h2cross : 2 * ((|f a| * |g a|) * (Real.sqrt SA * Real.sqrt SB)) ≤
        f a ^ 2 * SB + g a ^ 2 * SA := by
      have hsq0 := sq_nonneg (|f a| * Real.sqrt SB - |g a| * Real.sqrt SA)
      have hexp : (|f a| * Real.sqrt SB - |g a| * Real.sqrt SA) ^ 2 =
          |f a| ^ 2 * Real.sqrt SB ^ 2 + |g a| ^ 2 * Real.sqrt SA ^ 2 -
            2 * ((|f a| * |g a|) * (Real.sqrt SA * Real.sqrt SB)) := by ring
      rw [hexp, sq_abs, sq_abs, Real.sq_sqrt hSA, Real.sq_sqrt hSB] at hsq0
      linarith
    have hexp_lhs : (f a * g a + SC) ^ 2 =
        f a ^ 2 * g a ^ 2 + 2 * ((f a * g a) * SC) + SC ^ 2 := by ring
    have hexp_rhs : (f a ^ 2 + SA) * (g a ^ 2 + SB) =
        f a ^ 2 * g a ^ 2 + (f a ^ 2 * SB + g a ^ 2 * SA) + SA * SB := by ring
    linarith

private theorem exists_int_mul_zpow_rat {α : ℚ} (hα : α ≠ 0) {K : ℕ} {e : ℤ}
    (he : e.natAbs ≤ K) :
    ∃ z : ℤ, (((α.num.natAbs * α.den) ^ K : ℕ) : ℚ) * α ^ e = (z : ℚ) := by
  let U : ℕ := α.num.natAbs
  let V : ℕ := α.den
  let N_num : ℤ := α.num
  let m : ℕ := e.natAbs
  have hm : m ≤ K := he
  have hnum_ne : (N_num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hα)
  have hden_ne : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.den_nz
  have hUV : (((α.num.natAbs * α.den) ^ K : ℕ) : ℚ) = (U : ℚ) ^ K * (V : ℚ) ^ K := by
    dsimp only [U, V]
    push_cast
    ring
  rcases le_or_gt 0 e with he0 | he0
  · refine ⟨(U : ℤ) ^ K * (V : ℤ) ^ (K - m) * N_num ^ m, ?_⟩
    have he_eq : e = (m : ℤ) := (Int.natAbs_of_nonneg he0).symm
    have hrat_eq : α = (N_num : ℚ) / (V : ℚ) := (Rat.num_div_den α).symm
    rw [hUV, he_eq, zpow_natCast, hrat_eq, div_pow,
      show (V : ℚ) ^ K = (V : ℚ) ^ (K - m) * (V : ℚ) ^ m by rw [← pow_add, Nat.sub_add_cancel hm]]
    push_cast
    field_simp [pow_ne_zero m hden_ne]
  · obtain ⟨s, hs⟩ : ∃ s : ℤ, (U : ℤ) = s * N_num := by
      dsimp only [U, N_num]
      rcases Int.natAbs_eq α.num with h | h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    refine ⟨(U : ℤ) ^ (K - m) * s ^ m * (V : ℤ) ^ (K + m), ?_⟩
    have he_eq : e = -(m : ℤ) := by
      dsimp only [m]
      linarith [Int.ofNat_natAbs_of_nonpos he0.le]
    have hUQ : (U : ℚ) = (s : ℚ) * (N_num : ℚ) := by exact_mod_cast hs
    have hrat_eq : α = (N_num : ℚ) / (V : ℚ) := (Rat.num_div_den α).symm
    rw [hUV, he_eq, zpow_neg, zpow_natCast, hrat_eq, div_pow, inv_div,
      show (U : ℚ) ^ K = (U : ℚ) ^ (K - m) * ((s : ℚ) ^ m * (N_num : ℚ) ^ m) by
        rw [← mul_pow, ← hUQ, ← pow_add, Nat.sub_add_cancel hm]]
    push_cast
    field_simp [pow_ne_zero m hnum_ne]
    rw [pow_add]
    ring

private theorem rat_log_num_mul_den_add_abs_log_eq {α : ℚ} (hα : α ≠ 0) :
    Real.log ((α.num.natAbs * α.den : ℕ) : ℝ) + |(Real.log |(α : ℝ)|)| =
      2 * Height.logHeight₁ α := by
  let U : ℕ := α.num.natAbs
  let V : ℕ := α.den
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hα))
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero α.den_nz)
  have habs_α : |(α : ℝ)| = (U : ℝ) / (V : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den α]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast, abs_of_pos hV_pos]
  rw [Nat.cast_mul, Real.log_mul hU_pos.ne' hV_pos.ne', habs_α,
    Real.log_div hU_pos.ne' hV_pos.ne', Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  rcases le_total U V with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log hU_pos (Nat.cast_le.mpr hle)))]
    ring
  · rw [max_eq_left hle, abs_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log hV_pos (Nat.cast_le.mpr hle)))]
    ring

private theorem pos_zpow_le_exp_abs_log_local {x : ℝ} (hx : 0 < x) (n : ℤ) :
    x ^ n ≤ Real.exp (|(n : ℝ)| * |Real.log x|) := by
  rw [show x ^ n = Real.exp ((n : ℝ) * Real.log x) by
    rw [mul_comm, Real.exp_mul, Real.exp_log hx, Real.rpow_intCast]]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul _ _))

/-- **Sublattice $L^2$ Cauchy-Schwarz and Coset-Parallelogram Top-$N$ Valuation Upper Bound**:
global denominator-clearing, Chebyshev, Jensen-Stirling, and sublattice top-$N$ polynomial-cap upper
bound on $v_p(\Delta) \log p$ over $\mathcal{I}(M, q, c_0)$. -/
theorem padicValRat_interp_det_le_l2_sublattice {p M q c₀ d : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    (hq : 1 ≤ q) (hc₀ : 1 ≤ c₀) (hd : 1 ≤ d) (L : AddSubgroup (ℤ × ℤ))
    (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d)
    (idx : Fin (LaurentZero.liftedTriSet M q c₀).card ≃ ↥(LaurentZero.liftedTriSet M q c₀))
    {a₁ a₂ T B_cheb : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T) (hB : 0 < B_cheb)
    {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hht₁ : Height.logHeight₁ α₁ ≤ a₁)
    (hht₂ : Height.logHeight₁ α₂ ≤ a₂) {d₁ d₂ : ℤ}
    {pts : Fin (LaurentZero.liftedTriSet M q c₀).card → ℤ × ℤ} (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T) (hpts_L : ∀ j, pts j ∈ L)
    (hx_le : ∀ j, |(((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℝ)| ≤ B_cheb)
    (hdet : (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q c₀).card ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
        (α₁ ^ (pts j).1 * α₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det ≠ 0) :
    let N : ℕ := (LaurentZero.liftedTriSet M q c₀).card
    let sum_dl : ℕ := ∑ l ∈ Finset.range (2 * M + 1), LaurentZero.liftedTriDeg M q c₀ l
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ)
    let ch : ℝ := sublatCosetShift d a₁ a₂
    let R : ℝ := T + (a₁ + a₂) / 2 + ch
    let L₂ : ℝ := (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
      ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3
    let sr2 : ℝ := 9 / 25 * (N : ℝ) * R ^ 2 + 1432 / 9375 * R ^ 4 / ((d : ℝ) * a₁ * a₂)
    (padicValRat p (Matrix.of fun i j : Fin N ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
        (α₁ ^ (pts j).1 * α₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det : ℝ) * Real.log p ≤
      (sum_k * Real.log (B_cheb / 2) -
        sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) +
        (N : ℝ) * Real.log (2 * (N : ℝ))) +
      2 * Real.sqrt (2 * L₂ * sr2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro N sum_dl sum_k ch R L₂ sr2
  let matQ : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j : Fin N ↦
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
        (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
      (α₁ ^ (pts j).1 * α₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))
  let Δ : ℚ := matQ.det
  have hΔ_ne : Δ ≠ 0 := hdet
  let S_x : ℝ := ∑ j : Fin N, (a₁ * ((pts j).1 : ℝ)) ^ 2
  let S_y : ℝ := ∑ j : Fin N, (a₂ * ((pts j).2 : ℝ)) ^ 2
  have hSx_nn : 0 ≤ S_x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy_nn : 0 ≤ S_y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL₂_sum : ∑ i : Fin N, |((idx i).1.2 : ℝ) - (M : ℝ)| ^ 2 = L₂ := by
    simp_rw [sq_abs]
    exact (Equiv.sum_comp idx (fun u : ↥(LaurentZero.liftedTriSet M q c₀) ↦
      ((u.1.2 : ℝ) - (M : ℝ)) ^ 2)).trans
      ((Finset.sum_coe_sort (LaurentZero.liftedTriSet M q c₀)
        (fun u : ℕ × ℕ ↦ ((u.2 : ℝ) - (M : ℝ)) ^ 2)).trans
        (PadicSublatLift.sum_liftedTriSet_l2_eq M q c₀))
  have hL₂_nn : 0 ≤ L₂ := hL₂_sum ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_axis : ∀ (c_coord : ℤ × ℤ → ℤ) {a : ℝ}, 0 < a →
      ∀ σ : Equiv.Perm (Fin N),
        ∑ i : Fin N, |((idx i).1.2 : ℝ) - (M : ℝ)| * |(c_coord (pts (σ i)) : ℝ)| ≤
          Real.sqrt L₂ * Real.sqrt (∑ j : Fin N, (a * (c_coord (pts j) : ℝ)) ^ 2) / a :=
    fun c_coord {a} ha σ ↦ by
      have hsq := finset_cauchy_schwarz_sq Finset.univ
        (fun i : Fin N ↦ |((idx i).1.2 : ℝ) - (M : ℝ)|)
        (fun i : Fin N ↦ a * |(c_coord (pts (σ i)) : ℝ)|)
      have hperm : ∑ i : Fin N, (a * |(c_coord (pts (σ i)) : ℝ)|) ^ 2 =
          ∑ j : Fin N, (a * (c_coord (pts j) : ℝ)) ^ 2 := by
        simp_rw [mul_pow, sq_abs, ← mul_pow]
        exact Equiv.sum_comp σ (fun j : Fin N ↦ (a * (c_coord (pts j) : ℝ)) ^ 2)
      rw [hL₂_sum, hperm] at hsq
      rw [le_div_iff₀ ha]
      have hmul_a : (∑ i : Fin N, |((idx i).1.2 : ℝ) - (M : ℝ)| * |(c_coord (pts (σ i)) : ℝ)|) *
          a = ∑ i : Fin N, |((idx i).1.2 : ℝ) - (M : ℝ)| * (a * |(c_coord (pts (σ i)) : ℝ)|) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact hmul_a.trans_le ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_mul hL₂_nn _))
  have hcs_r := hcs_axis Prod.fst ha₁
  have hcs_s := hcs_axis Prod.snd ha₂
  let K₁ : ℕ := ⌊Real.sqrt L₂ * Real.sqrt S_x / a₁⌋₊
  let K₂ : ℕ := ⌊Real.sqrt L₂ * Real.sqrt S_y / a₂⌋₊
  let B₁ : ℕ := α₁.num.natAbs * α₁.den
  let B₂ : ℕ := α₂.num.natAbs * α₂.den
  let D : ℕ := B₁ ^ K₁ * B₂ ^ K₂
  have hB₁_pos : 1 ≤ B₁ := Nat.mul_pos
    (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hα₁)) (Nat.pos_of_ne_zero α₁.den_nz)
  have hB₂_pos : 1 ≤ B₂ := Nat.mul_pos
    (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hα₂)) (Nat.pos_of_ne_zero α₂.den_nz)
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow K₁ B₁ hB₁_pos) (Nat.one_le_pow K₂ B₂ hB₂_pos)
  have hzpow_sum : ∀ {α : ℚ}, α ≠ 0 → ∀ (s : Finset (Fin N)) (f : Fin N → ℤ),
      ∏ i ∈ s, α ^ (f i) = α ^ (∑ i ∈ s, f i) := fun {α} hα s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, zpow_add₀ hα, ih]
  have hZ_exists : ∃ Z : ℤ, (D : ℚ) * Δ = (Z : ℚ) := by
    have hterm_int : ∀ σ : Equiv.Perm (Fin N), ∃ zσ : ℤ,
        (D : ℚ) * (Equiv.Perm.sign σ • ∏ i : Fin N, matQ.transpose (σ i) i) = (zσ : ℚ) :=
      fun σ ↦ by
        let e₁ : ℤ := ∑ i : Fin N, (pts (σ i)).1 * (((idx i).1.2 : ℤ) - (M : ℤ))
        let e₂ : ℤ := ∑ i : Fin N, (pts (σ i)).2 * (((idx i).1.2 : ℤ) - (M : ℤ))
        have habs_le : ∀ (c_coord : ℤ × ℤ → ℤ),
            |((∑ i : Fin N, c_coord (pts (σ i)) * (((idx i).1.2 : ℤ) - (M : ℤ)) : ℤ) : ℝ)| ≤
              ∑ i : Fin N, |((idx i).1.2 : ℝ) - (M : ℝ)| * |(c_coord (pts (σ i)) : ℝ)| :=
          fun c_coord ↦ by
            rw [Int.cast_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            push_cast
            rw [abs_mul, mul_comm]
        have he₁ : e₁.natAbs ≤ K₁ := (Nat.le_floor_iff (by positivity)).mpr
          ((by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] :
            (e₁.natAbs : ℝ) = |(e₁ : ℝ)|).trans_le ((habs_le Prod.fst).trans (hcs_r σ)))
        have he₂ : e₂.natAbs ≤ K₂ := (Nat.le_floor_iff (by positivity)).mpr
          ((by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] :
            (e₂.natAbs : ℝ) = |(e₂ : ℝ)|).trans_le ((habs_le Prod.snd).trans (hcs_s σ)))
        obtain ⟨z₁, hz₁⟩ := exists_int_mul_zpow_rat hα₁ he₁
        obtain ⟨z₂, hz₂⟩ := exists_int_mul_zpow_rat hα₂ he₂
        let z_mc : ℤ := ∏ i : Fin N,
          Int.multichoose (((pts (σ i)).1 * d₂ + (pts (σ i)).2 * d₁) + 1) (idx i).1.1
        refine ⟨(Equiv.Perm.sign σ : ℤ) * z_mc * z₁ * z₂, ?_⟩
        have hprod_eq : ∏ i : Fin N, matQ.transpose (σ i) i =
            (z_mc : ℚ) * (α₁ ^ e₁ * α₂ ^ e₂) := by
          have hentry : ∀ i : Fin N, matQ.transpose (σ i) i =
              (Int.multichoose (((pts (σ i)).1 * d₂ + (pts (σ i)).2 * d₁) + 1) (idx i).1.1 : ℚ) *
                (α₁ ^ ((pts (σ i)).1 * (((idx i).1.2 : ℤ) - (M : ℤ))) *
                  α₂ ^ ((pts (σ i)).2 * (((idx i).1.2 : ℤ) - (M : ℤ)))) := fun i ↦ by
            simp only [Matrix.transpose_apply, matQ, Matrix.of_apply,
              PadicHankelVal.eval_multichoose_intCast, mul_zpow, ← zpow_mul]
          simp_rw [hentry, Finset.prod_mul_distrib]
          rw [hzpow_sum hα₁, hzpow_sum hα₂, ← Int.cast_prod]
        rw [Units.smul_def, zsmul_eq_mul, hprod_eq,
          show (D : ℚ) = ((B₁ ^ K₁ : ℕ) : ℚ) * ((B₂ ^ K₂ : ℕ) : ℚ) by simp [D],
          show ((B₁ ^ K₁ : ℕ) : ℚ) * ((B₂ ^ K₂ : ℕ) : ℚ) *
              ((Equiv.Perm.sign σ : ℚ) * ((z_mc : ℚ) * (α₁ ^ e₁ * α₂ ^ e₂))) =
            (Equiv.Perm.sign σ : ℚ) * (z_mc : ℚ) * (((B₁ ^ K₁ : ℕ) : ℚ) * α₁ ^ e₁) *
              (((B₂ ^ K₂ : ℕ) : ℚ) * α₂ ^ e₂) by ring,
          hz₁, hz₂]
        push_cast
        ring
    choose zf hzf using hterm_int
    refine ⟨∑ σ : Equiv.Perm (Fin N), zf σ, ?_⟩
    dsimp only [Δ]
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hzf σ
  obtain ⟨Z, hZ_eq⟩ := hZ_exists
  have hDQ_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZQ_ne : (Z : ℚ) ≠ 0 := hZ_eq ▸ mul_ne_zero hDQ_ne hΔ_ne
  have hZ_abs_pos : 1 ≤ Z.natAbs := Int.natAbs_pos.mpr (Int.cast_ne_zero.mp hZQ_ne)
  have hvZ : padicValRat p (Z : ℚ) = padicValRat p (D : ℚ) + padicValRat p Δ := by
    rw [← hZ_eq, padicValRat.mul hDQ_ne hΔ_ne]
  have hvD_nn : 0 ≤ padicValRat p (D : ℚ) :=
    (PadicHankelVal.isPadicInt_natCast hp D).padicValRat_nonneg
  have hvΔ_le : (padicValRat p Δ : ℝ) ≤ |(padicValRat p (Z : ℚ) : ℝ)| :=
    (Int.cast_le.mpr (by omega : padicValRat p Δ ≤ padicValRat p (Z : ℚ))).trans (le_abs_self _)
  have hlogZ_ht : Height.logHeight₁ (Z : ℚ) = Real.log (Z.natAbs : ℝ) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, Rat.num_intCast,
      Rat.den_intCast, max_eq_left hZ_abs_pos]
  have hZ_real : (Z.natAbs : ℝ) = (D : ℝ) * |(Δ : ℝ)| := by
    have hZR : ((Z : ℚ) : ℝ) = (D : ℝ) * (Δ : ℝ) := by
      rw [← hZ_eq, Rat.cast_mul, Rat.cast_natCast]
    have habs := congrArg abs hZR
    rwa [Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, abs_mul,
      abs_of_pos (Nat.cast_pos.mpr hD_pos)] at habs
  have hΔ_abs_pos : 0 < |(Δ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hΔ_ne)
  have hvp_le_log : (padicValRat p Δ : ℝ) * Real.log p ≤ Real.log (D : ℝ) + Real.log |(Δ : ℝ)| :=
    ((mul_le_mul_of_nonneg_right hvΔ_le (Real.log_natCast_nonneg p)).trans
      (Rat.abs_padicValRat_mul_log_le_logHeight₁ p (Z : ℚ))).trans_eq
      (by rw [hlogZ_ht, hZ_real, Real.log_mul (Nat.cast_pos.mpr hD_pos).ne' hΔ_abs_pos.ne'])
  let C_arch : ℝ := sum_k * Real.log (B_cheb / 2) -
    sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) + (N : ℝ) * Real.log (2 * (N : ℝ))
  have hN_pos : 1 ≤ N := by
    have hc : N = q * M ^ 2 + (2 * M + 1) * (c₀ + 1) := LaurentZero.card_liftedTriSet M q c₀
    have hqM : 1 ≤ q * M ^ 2 := Nat.mul_pos hq (pow_pos hM 2)
    omega
  set φC : ℚ →+* ℂ := algebraMap ℚ ℂ
  set x_ev : Fin N → ℝ := fun j ↦ (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℝ)
  set P_cheb : ℝ := ∏ i : Fin N, (2 * (B_cheb / 2) ^ (idx i).1.1 / ((idx i).1.1.factorial : ℝ))
  have hP_pos : 0 < P_cheb := Finset.prod_pos fun i _ ↦ by
    have : (0 : ℝ) < ((idx i).1.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hα₁_abs_pos : 0 < |(α₁ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hα₁)
  have hα₂_abs_pos : 0 < |(α₂ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hα₂)
  have hnorm_φC : ∀ q : ℚ, ‖φC q‖ = |(q : ℝ)| := fun q ↦ by
    rw [show φC q = ((q : ℝ) : ℂ) by simp [φC], Complex.norm_real, Real.norm_eq_abs]
  have hdet_cheb : φC Δ = (Matrix.of fun i j : Fin N ↦
      ((LaurentAnalytic.chebyshevScaled B_cheb (idx i).1.1).map (algebraMap ℝ ℂ)).eval
        (x_ev j : ℂ) *
      (φC α₁ ^ (pts j).1 * φC α₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det := by
    dsimp only [Δ]
    rw [RingHom.map_det]
    refine (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)).trans
      (LaurentAnalytic.det_multichoose_eq_det_chebyshev hB.ne' idx x_ev
        (fun l j ↦ (φC α₁ ^ (pts j).1 * φC α₂ ^ (pts j).2) ^ ((l : ℤ) - (M : ℤ))))
    simp only [matQ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul,
      map_zpow₀, x_ev]
    congr 1
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map,
      map_intCast, Complex.ofReal_intCast]
  let E_arch : ℝ := Real.exp ((Real.sqrt L₂ * Real.sqrt S_x / a₁) * |(Real.log |(α₁ : ℝ)|)| +
    (Real.sqrt L₂ * Real.sqrt S_y / a₂) * |(Real.log |(α₂ : ℝ)|)|)
  have hnorm_le : |(Δ : ℝ)| ≤ ((N.factorial : ℝ) * P_cheb) * E_arch := by
    rw [← hnorm_φC Δ, hdet_cheb, ← Matrix.det_transpose, Matrix.det_apply]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ P_cheb * E_arch) fun σ _ ↦ ?_).trans_eq ?_)
    · have hsmul : ‖Equiv.Perm.sign σ • ∏ i : Fin N,
            (((LaurentAnalytic.chebyshevScaled B_cheb (idx i).1.1).map (algebraMap ℝ ℂ)).eval
              (x_ev (σ i) : ℂ) *
            (φC α₁ ^ (pts (σ i)).1 * φC α₂ ^ (pts (σ i)).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ)))‖ =
          (∏ i : Fin N,
            ‖((LaurentAnalytic.chebyshevScaled B_cheb (idx i).1.1).map (algebraMap ℝ ℂ)).eval
              (x_ev (σ i) : ℂ)‖) *
          (∏ i : Fin N,
            ‖(φC α₁ ^ (pts (σ i)).1 * φC α₂ ^ (pts (σ i)).2) ^
              (((idx i).1.2 : ℤ) - (M : ℤ))‖) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp [h, norm_prod, Finset.prod_mul_distrib]
        · simp [h, norm_prod, Finset.prod_mul_distrib]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [hsmul]
      have hcheb_le : ∏ i : Fin N,
          ‖((LaurentAnalytic.chebyshevScaled B_cheb (idx i).1.1).map (algebraMap ℝ ℂ)).eval
            (x_ev (σ i) : ℂ)‖ ≤ P_cheb :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          have heval_eq : ((LaurentAnalytic.chebyshevScaled B_cheb (idx i).1.1).map
              (algebraMap ℝ ℂ)).eval (x_ev (σ i) : ℂ) =
              (((LaurentAnalytic.chebyshevScaled B_cheb (idx i).1.1).eval (x_ev (σ i)) : ℝ) : ℂ) :=
            by
              symm
              rw [← Complex.coe_algebraMap, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
                RingHom.comp_id, ← Polynomial.eval_map]
          rw [heval_eq, Complex.norm_real, Real.norm_eq_abs]
          exact LaurentAnalytic.abs_eval_chebyshevScaled_le hB (hx_le (σ i)) (idx i).1.1
      have hexp_le : ∏ i : Fin N,
          ‖(φC α₁ ^ (pts (σ i)).1 * φC α₂ ^ (pts (σ i)).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))‖ ≤
          E_arch := by
        let g_exp : Fin N → ℝ := fun i ↦
          Real.exp ((|((idx i).1.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)|) *
              |(Real.log |(α₁ : ℝ)|)|) *
            Real.exp ((|((idx i).1.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)|) *
              |(Real.log |(α₂ : ℝ)|)|)
        refine (Finset.prod_le_prod₀ (g := g_exp) (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans ?_
        · dsimp only [g_exp]
          rw [norm_zpow, norm_mul, norm_zpow, norm_zpow, hnorm_φC α₁, hnorm_φC α₂, mul_zpow,
            ← zpow_mul, ← zpow_mul]
          refine mul_le_mul ?_ ?_ (zpow_nonneg hα₂_abs_pos.le _) (Real.exp_pos _).le
          · refine (pos_zpow_le_exp_abs_log_local hα₁_abs_pos _).trans_eq ?_
            congr 1
            push_cast
            rw [abs_mul]
            ring
          · refine (pos_zpow_le_exp_abs_log_local hα₂_abs_pos _).trans_eq ?_
            congr 1
            push_cast
            rw [abs_mul]
            ring
        · dsimp only [g_exp]
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
            ← Finset.sum_mul, ← Finset.sum_mul]
          exact Real.exp_le_exp.mpr (add_le_add
            (mul_le_mul_of_nonneg_right (hcs_r σ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hcs_s σ) (abs_nonneg _)))
      exact mul_le_mul hcheb_le hexp_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hP_pos.le
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hlog_Δ := Real.log_le_log hΔ_abs_pos hnorm_le
  rw [Real.log_mul (mul_pos hfac_pos hP_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul hfac_pos.ne' hP_pos.ne', Real.log_exp] at hlog_Δ
  have hNfac_le : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) :=
    (Real.log_le_log hfac_pos (by exact_mod_cast Nat.factorial_le_pow N)).trans_eq
      (Real.log_pow (N : ℝ) N)
  have hP_log : Real.log P_cheb = (N : ℝ) * Real.log 2 + sum_k * Real.log (B_cheb / 2) -
      ∑ u ∈ LaurentZero.liftedTriSet M q c₀, Real.log (u.1.factorial : ℝ) := by
    dsimp only [P_cheb]
    rw [Real.log_prod fun i _ ↦ by
      have : (0 : ℝ) < ((idx i).1.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity]
    have hlt_i : ∀ i : Fin N,
        Real.log (2 * (B_cheb / 2) ^ (idx i).1.1 / ((idx i).1.1.factorial : ℝ)) =
          Real.log 2 + ((idx i).1.1 : ℝ) * Real.log (B_cheb / 2) -
            Real.log ((idx i).1.1.factorial : ℝ) := fun i ↦ by
      have hfi : (0 : ℝ) < ((idx i).1.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Real.log_div (by positivity) hfi.ne', Real.log_mul two_pos.ne' (by positivity),
        Real.log_pow]
    simp_rw [hlt_i, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    rw [(Equiv.sum_comp idx (fun u : ↥(LaurentZero.liftedTriSet M q c₀) ↦ (u.1.1 : ℝ))).trans
        (Finset.sum_coe_sort (LaurentZero.liftedTriSet M q c₀) (fun u : ℕ × ℕ ↦ (u.1 : ℝ))),
      (Equiv.sum_comp idx (fun u : ↥(LaurentZero.liftedTriSet M q c₀) ↦
        Real.log (u.1.1.factorial : ℝ))).trans
        (Finset.sum_coe_sort (LaurentZero.liftedTriSet M q c₀)
          (fun u : ℕ × ℕ ↦ Real.log (u.1.factorial : ℝ)))]
  have h2N : (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 =
      (N : ℝ) * Real.log (2 * (N : ℝ)) := by
    rw [Real.log_mul two_pos.ne' (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (N : ℝ)).ne']
    ring
  have hjs := PadicSublatLift.jensen_stirling_liftedTriSet M q hc₀
  have hlogD_le : Real.log (D : ℝ) ≤
      (Real.sqrt L₂ * Real.sqrt S_x / a₁) * Real.log (B₁ : ℝ) +
        (Real.sqrt L₂ * Real.sqrt S_y / a₂) * Real.log (B₂ : ℝ) := by
    dsimp only [D]
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr (Nat.one_le_pow K₁ B₁ hB₁_pos)).ne'
      (Nat.cast_pos.mpr (Nat.one_le_pow K₂ B₂ hB₂_pos)).ne', Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.log_natCast_nonneg B₁))
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.log_natCast_nonneg B₂))
  have hht1_term : (Real.sqrt L₂ * Real.sqrt S_x / a₁) *
      (Real.log (B₁ : ℝ) + |(Real.log |(α₁ : ℝ)|)|) ≤ 2 * Real.sqrt L₂ * Real.sqrt S_x := by
    rw [rat_log_num_mul_den_add_abs_log_eq hα₁]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hht₁ zero_le_two)
      (by positivity)).trans_eq ?_
    field_simp [ha₁.ne']
  have hht2_term : (Real.sqrt L₂ * Real.sqrt S_y / a₂) *
      (Real.log (B₂ : ℝ) + |(Real.log |(α₂ : ℝ)|)|) ≤ 2 * Real.sqrt L₂ * Real.sqrt S_y := by
    rw [rat_log_num_mul_den_add_abs_log_eq hα₂]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hht₂ zero_le_two)
      (by positivity)).trans_eq ?_
    field_simp [ha₂.ne']
  have hvp_le : (padicValRat p Δ : ℝ) * Real.log p ≤
      C_arch + 2 * Real.sqrt L₂ * (Real.sqrt S_x + Real.sqrt S_y) := by
    rw [hP_log] at hlog_Δ
    dsimp only [C_arch]
    linarith
  have hsum_sxy_le : S_x + S_y ≤ sr2 := by
    rw [← Finset.sum_add_distrib]
    exact PadicSublatLift.sublattice_l2_moment_le_shift hd L hcard ha₁ ha₂ hT hpts_inj hpts_mem
      hpts_L
  have hsqrt_sum : Real.sqrt S_x + Real.sqrt S_y ≤ Real.sqrt (2 * sr2) :=
    Real.le_sqrt_of_sq_le (by
      nlinarith [Real.sq_sqrt hSx_nn, Real.sq_sqrt hSy_nn,
        sq_nonneg (Real.sqrt S_x - Real.sqrt S_y), hsum_sxy_le])
  have h2_sqrt : 2 * Real.sqrt L₂ * (Real.sqrt S_x + Real.sqrt S_y) ≤
      2 * Real.sqrt (2 * L₂ * sr2) :=
    (mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)).trans_eq (by
      rw [mul_assoc 2 (Real.sqrt L₂), ← Real.sqrt_mul hL₂_nn,
        show L₂ * (2 * sr2) = 2 * L₂ * sr2 by ring])
  exact hvp_le.trans (by linarith)

/-! ### 5. Closed Ground Producers and Hypothesis-Sharpness Counterexamples -/

/-- Closed ground evaluations of `sublatCosetShift` at $(1, 3, 5)$ and $(4, 3, 5)$. -/
theorem sublatCosetShift_ground_values :
    sublatCosetShift 1 3 5 = 0 ∧ sublatCosetShift 4 3 5 = 10 := by
  refine ⟨sublatCosetShift_one 3 5, ?_⟩
  have h4 : (4 : ℕ) ≠ 1 := by norm_num
  simp only [sublatCosetShift, h4, ↓reduceIte, max_eq_right (by norm_num : (3 : ℝ) ≤ 5)]
  norm_num

/-- Symmetry and strict positivity of `sublatCosetShift d a₁ a₂` for $d \ge 2$ and
$a_1 > 0$ or $a_2 > 0$. -/
theorem sublatCosetShift_symm_and_pos {d : ℕ} (hd : 2 ≤ d) {a₁ a₂ : ℝ} (ha : 0 < a₁ ∨ 0 < a₂) :
    sublatCosetShift d a₁ a₂ = sublatCosetShift d a₂ a₁ ∧ 0 < sublatCosetShift d a₁ a₂ := by
  have hd_ne : d ≠ 1 := by omega
  simp only [sublatCosetShift, hd_ne, ↓reduceIte, max_comm a₁ a₂]
  refine ⟨trivial, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases ha with ha₁ | ha₂
  · have hmax_pos : 0 < max a₂ a₁ := ha₁.trans_le (le_max_right a₂ a₁)
    positivity
  · have hmax_pos : 0 < max a₂ a₁ := ha₂.trans_le (le_max_left a₂ a₁)
    positivity

/-- **Exact Attainment and Sharpness of $c_{\mathrm{ord}} \nu_p N \le n$ in
`padicValRat_interp_det_ge_two_bucket`**: at $p = 3, N = 3, c = 1, n = 1$, a concrete $3 \times 3$
interpolation matrix attains equality $v_3(\det M) = 1$ at $c_{\mathrm{ord}} = 1 / 3$ while
violating the bound $2 \le v_3(\det M)$ at $c_{\mathrm{ord}} = 1$ ($n = 1 < 3$). -/
theorem padicValRat_two_bucket_sharpness_three :
    let k : Fin 3 → ℕ := ![0, 1, 0]
    let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval
          ((![0, 1, 0] : Fin 3 → ℤ) j : ℚ) *
        ((![1, 1, 4] : Fin 3 → ℚ) j) ^ ((![0, 0, 1] : Fin 3 → ℤ) i)
    M.det = 3 ∧
      (padicValRat 3 M.det : ℝ) =
        (((1 + 2 * (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2) / 4 * (3 : ℝ) ^ 2 - (3 : ℝ) / 2) -
          ∑ i : Fin 3, (k i : ℝ)) ∧
      (padicValRat 3 M.det : ℝ) <
        (((1 + 2 * (1 : ℝ) - (1 : ℝ) ^ 2) / 4 * (3 : ℝ) ^ 2 - (3 : ℝ) / 2) -
          ∑ i : Fin 3, (k i : ℝ)) := by
  intro k M
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdet : M.det = 3 := by
    simp [Matrix.det_fin_three, M, k]
    norm_num
  have hsum_k : ∑ i : Fin 3, (k i : ℝ) = 1 := by
    simp [Fin.sum_univ_three, k]
  have hval3 : padicValRat 3 M.det = 1 := by
    rw [hdet, show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl]
    exact padicValRat.self (by norm_num : 1 < 3)
  refine ⟨hdet, ?_, ?_⟩
  · rw [hval3, hsum_k]
    norm_num
  · rw [hval3, hsum_k]
    norm_num

end NumberTheory.DiophantineApproximation.PadicSublatDet
