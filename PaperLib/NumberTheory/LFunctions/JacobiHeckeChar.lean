module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas

import Mathlib.Tactic

/-!
# Weil's Jacobi-Sum Hecke Characters, Stickelberger Carries, and Bernoulli Class Functions

Concrete algebraic, Stickelberger, and Dirichlet $L$-value theory of Weil's normalized Jacobi
sums, Fermat CM-type Stickelberger carries, Colmez's odd abelian class-function submodule with
first-Bernoulli decomposition and linear-span reduction on Fermat CM class functions, and odd
Dirichlet character Fourier pairings (cf. Weil 1952, Trans. Amer. Math. Soc. **73**, 487--500;
Colmez 1993, Ann. of Math. (2) **138**, 625--683, Section II.2).
-/

@[expose] public section

namespace NumberTheory.LFunctions.JacobiHeckeChar
open Complex Finset Filter Set
open scoped Topology

/-! ### 1. Weil's Normalized Jacobi Sums, Gauss-Sum Factorization, and Weight-1 Norm Law -/

/-- Weil's minus-sign normalized Jacobi sum $-\sum_{x \in F} \chi_1(x)\,\chi_2(1 - x)$. -/
def weilJacobiSum {F R : Type*} [CommRing F] [Fintype F] [CommRing R] (χ₁ χ₂ : MulChar F R) : R :=
  -∑ x : F, χ₁ x * χ₂ (1 - x)
/-- Weil's normalized Jacobi sum equals the negative of Mathlib's `jacobiSum`. -/
@[scoped simp]
theorem weilJacobiSum_eq_neg_jacobiSum {F R : Type*} [CommRing F] [Fintype F] [CommRing R]
    (χ₁ χ₂ : MulChar F R) : weilJacobiSum χ₁ χ₂ = -jacobiSum χ₁ χ₂ := rfl
/-- Symmetry $J_{\mathrm{W}}(\chi_1, \chi_2) = J_{\mathrm{W}}(\chi_2, \chi_1)$. -/
theorem weilJacobiSum_comm {F R : Type*} [CommRing F] [Fintype F] [CommRing R]
    (χ₁ χ₂ : MulChar F R) : weilJacobiSum χ₁ χ₂ = weilJacobiSum χ₂ χ₁ := by
  rw [weilJacobiSum_eq_neg_jacobiSum, weilJacobiSum_eq_neg_jacobiSum, jacobiSum_comm]
/-- Compatibility of `weilJacobiSum` with ring homomorphisms on the target ring. -/
theorem weilJacobiSum_ringHomComp {F R R' : Type*} [CommRing F] [Fintype F] [CommRing R]
    [CommRing R'] (χ₁ χ₂ : MulChar F R) (f : R →+* R') :
    weilJacobiSum (χ₁.ringHomComp f) (χ₂.ringHomComp f) = f (weilJacobiSum χ₁ χ₂) := by
  rw [weilJacobiSum_eq_neg_jacobiSum, weilJacobiSum_eq_neg_jacobiSum, map_neg,
    jacobiSum_ringHomComp]
/-- Principal specialization $J_{\mathrm{W}}(1, 1) = 2 - |F|$ over a finite field $F$. -/
theorem weilJacobiSum_one_one {F R : Type*} [Field F] [Fintype F] [CommRing R] :
    weilJacobiSum (1 : MulChar F R) 1 = 2 - (Fintype.card F : R) := by
  rw [weilJacobiSum_eq_neg_jacobiSum, jacobiSum_one_one]
  ring
/-- Trivial-character boundary values $J_{\mathrm{W}}(1, \chi) = J_{\mathrm{W}}(\chi, 1) = 1$. -/
theorem weilJacobiSum_one_nontrivial {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {χ : MulChar F R} (hχ : χ ≠ 1) : weilJacobiSum 1 χ = 1 ∧ weilJacobiSum χ 1 = 1 := by
  have hleft : weilJacobiSum 1 χ = 1 := by
    rw [weilJacobiSum_eq_neg_jacobiSum, jacobiSum_one_nontrivial hχ, neg_neg]
  exact ⟨hleft, (weilJacobiSum_comm χ 1).trans hleft⟩
/-- Inverse-character value $J_{\mathrm{W}}(\chi, \chi^{-1}) = \chi(-1)$ for $\chi \neq 1$. -/
theorem weilJacobiSum_inv_right {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {χ : MulChar F R} (hχ : χ ≠ 1) : weilJacobiSum χ χ⁻¹ = χ (-1) := by
  rw [weilJacobiSum_eq_neg_jacobiSum, jacobiSum_nontrivial_inv hχ, neg_neg]
/-- **Weil's Gauss-sum factorization** for nontrivial product character $\chi_1 \chi_2 \neq 1$. -/
theorem weilJacobiSum_mul_gaussSum {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {χ₁ χ₂ : MulChar F R} (h₁₂ : χ₁ * χ₂ ≠ 1) (ψ : AddChar F R) :
    weilJacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ = -(gaussSum χ₁ ψ * gaussSum χ₂ ψ) := by
  rw [weilJacobiSum_eq_neg_jacobiSum]
  linear_combination -(jacobiSum_mul_nontrivial h₁₂ ψ)
/-- Complex Gauss-sum ratio formula for $\chi_1 \chi_2 \neq 1$ and primitive $\psi$. -/
theorem weilJacobiSum_eq_neg_gaussSum_div {F : Type*} [Field F] [Fintype F]
    {χ₁ χ₂ : MulChar F ℂ} (h₁₂ : χ₁ * χ₂ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    weilJacobiSum χ₁ χ₂ = -(gaussSum χ₁ ψ * gaussSum χ₂ ψ) / gaussSum (χ₁ * χ₂) ψ := by
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weilJacobiSum_eq_neg_jacobiSum, jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard h₁₂ hψ,
    neg_div]
private theorem mulChar_ringHomComp_conj {F : Type*} [CommRing F] [Finite F] (χ : MulChar F ℂ) :
    χ.ringHomComp (starRingEnd ℂ) = χ⁻¹ := by
  cases nonempty_fintype Fˣ
  ext u
  rw [MulChar.ringHomComp_apply, MulChar.inv_apply_eq_inv']
  have hpow : (χ (u : F)) ^ Fintype.card Fˣ = 1 := by
    rw [← MulChar.pow_apply_coe, χ.pow_card_eq_one, MulChar.one_apply_coe]
  have hn1 : ‖χ (u : F)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  have hprod : χ (u : F) * starRingEnd ℂ (χ (u : F)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1, one_pow, ofReal_one]
  have hne : χ (u : F) ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_mul] at hprod)
  exact mul_left_cancel₀ hne (hprod.trans (mul_inv_cancel₀ hne).symm)
/-- Complex conjugation on `weilJacobiSum` inverts both multiplicative characters. -/
@[scoped simp]
theorem conj_weilJacobiSum {F : Type*} [CommRing F] [Fintype F] (χ₁ χ₂ : MulChar F ℂ) :
    starRingEnd ℂ (weilJacobiSum χ₁ χ₂) = weilJacobiSum χ₁⁻¹ χ₂⁻¹ := by
  rw [← weilJacobiSum_ringHomComp, mulChar_ringHomComp_conj, mulChar_ringHomComp_conj]
/-- **Weil's archimedean weight-$1$ norm-square law** for $\chi_1, \chi_2, \chi_1\chi_2 \neq 1$. -/
theorem weilJacobiSum_mul_conj {F : Type*} [Field F] [Fintype F] {χ₁ χ₂ : MulChar F ℂ}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : χ₁ * χ₂ ≠ 1) :
    weilJacobiSum χ₁ χ₂ * starRingEnd ℂ (weilJacobiSum χ₁ χ₂) = (Fintype.card F : ℂ) := by
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  rw [conj_weilJacobiSum, weilJacobiSum_eq_neg_jacobiSum, weilJacobiSum_eq_neg_jacobiSum,
    neg_mul_neg]
  exact jacobiSum_mul_jacobiSum_inv hchar h₁ h₂ h₁₂
/-- Real `Complex.normSq` and nonvanishing form of Weil's weight-$1$ archimedean law. -/
theorem normSq_weilJacobiSum {F : Type*} [Field F] [Fintype F] {χ₁ χ₂ : MulChar F ℂ}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : χ₁ * χ₂ ≠ 1) :
    Complex.normSq (weilJacobiSum χ₁ χ₂) = (Fintype.card F : ℝ) ∧ weilJacobiSum χ₁ χ₂ ≠ 0 := by
  have hprod := weilJacobiSum_mul_conj h₁ h₂ h₁₂
  rw [Complex.mul_conj] at hprod
  have hsq : Complex.normSq (weilJacobiSum χ₁ χ₂) = (Fintype.card F : ℝ) := by exact_mod_cast hprod
  refine ⟨hsq, fun h0 => ?_⟩
  rw [h0, map_zero] at hsq
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith
/-- Pair of complex multiplicative characters on $\mathbb{Z}/p\mathbb{Z}$ for a Jacobi factor. -/
structure JacobiCharacterPair (p : ℕ) where
  /-- First multiplicative character on $\mathbb{Z}/p\mathbb{Z}$. -/
  leftChar : MulChar (ZMod p) ℂ
  /-- Second multiplicative character on $\mathbb{Z}/p\mathbb{Z}$. -/
  rightChar : MulChar (ZMod p) ℂ
/-- Product character $\chi_1 \chi_2$ associated with a `JacobiCharacterPair`. -/
noncomputable def pairProdChar {p : ℕ} (P : JacobiCharacterPair p) : MulChar (ZMod p) ℂ :=
  P.leftChar * P.rightChar
/-- Weil Jacobi eigenvalue $J_{\mathrm{W}}(\chi_1, \chi_2)$ of a `JacobiCharacterPair`. -/
noncomputable def pairWeilJacobiSum {p : ℕ} [NeZero p] (P : JacobiCharacterPair p) : ℂ :=
  weilJacobiSum P.leftChar P.rightChar
/-- Unfolding formula for `pairWeilJacobiSum`. -/
@[scoped simp]
theorem pairWeilJacobiSum_apply {p : ℕ} [NeZero p] (P : JacobiCharacterPair p) :
    pairWeilJacobiSum P = weilJacobiSum P.leftChar P.rightChar := rfl
/-- Weight-$1$ norm-square law $|J_{\mathrm{W}}(\chi_1, \chi_2)|^2 = p$ at prime $p$. -/
theorem normSq_pairWeilJacobiSum {p : ℕ} [Fact p.Prime] (P : JacobiCharacterPair p)
    (h₁ : P.leftChar ≠ 1) (h₂ : P.rightChar ≠ 1) (h₁₂ : pairProdChar P ≠ 1) :
    Complex.normSq (pairWeilJacobiSum P) = (p : ℝ) := by
  rw [pairWeilJacobiSum_apply, (normSq_weilJacobiSum h₁ h₂ h₁₂).1, ZMod.card p]

/-! ### 2. Stickelberger Carry Criterion, Fermat CM Types, and Split-Prime Valuations -/

/-- Modulus and exponent parameters $(m, r, s)$ for a Fermat curve quotient. -/
structure StickelbergerExponent where
  /-- Cyclotomic conductor / Fermat degree $m$. -/
  modulus : ℕ
  /-- First Fermat exponent $r$. -/
  firstExp : ℕ
  /-- Second Fermat exponent $s$. -/
  secondExp : ℕ
/-- Admissibility predicate $m \ge 3$, $0 < r$, $0 < s$, and $r + s < m$. -/
def IsFermatExponent (E : StickelbergerExponent) : Prop :=
  3 ≤ E.modulus ∧ 0 < E.firstExp ∧ 0 < E.secondExp ∧ E.firstExp + E.secondExp < E.modulus
/-- Canonical fractional part $\{x / m\} = (x.\mathrm{val} : \mathbb{Q}) / m$. -/
def zmodFrac {m : ℕ} (x : ZMod m) : ℚ := (x.val : ℚ) / (m : ℚ)
/-- Half-open unit-interval bounds $0 \le \{x / m\} < 1$ when $m > 0$. -/
theorem zmodFrac_bounds {m : ℕ} [NeZero m] (x : ZMod m) : 0 ≤ zmodFrac x ∧ zmodFrac x < 1 := by
  unfold zmodFrac
  have hm : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (NeZero.pos m)
  exact ⟨by positivity, (div_lt_one hm).mpr (by exact_mod_cast ZMod.val_lt x)⟩
/-- Scaled fractional part $\{k a / m\} \in [0, 1) \cap \mathbb{Q}$ for unit $k \bmod m$. -/
def unitScaledFrac {m : ℕ} (k : (ZMod m)ˣ) (a : ℕ) : ℚ := zmodFrac ((k : ZMod m) * (a : ZMod m))
/-- Half-open unit-interval bounds $0 \le \{k a / m\} < 1$ when $m > 0$. -/
theorem unitScaledFrac_bounds {m : ℕ} [NeZero m] (k : (ZMod m)ˣ) (a : ℕ) :
    0 ≤ unitScaledFrac k a ∧ unitScaledFrac k a < 1 := zmodFrac_bounds _
private theorem unit_mul_natCast_ne_zero {m : ℕ} (k : (ZMod m)ˣ) {a : ℕ}
    (ha0 : 0 < a) (ham : a < m) : (k : ZMod m) * (a : ZMod m) ≠ 0 := by
  intro hmul
  have ha_eq : (a : ZMod m) = 0 := by
    calc
      (a : ZMod m) = ((k⁻¹ : (ZMod m)ˣ) : ZMod m) * ((k : ZMod m) * (a : ZMod m)) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = 0 := by rw [hmul, mul_zero]
  have hval : (a : ZMod m).val = 0 := by rw [ha_eq, ZMod.val_zero]
  rw [ZMod.val_natCast_of_lt ham] at hval
  omega
/-- Reflection law $\{k a / m\} + \{(-k) a / m\} = 1$ whenever $0 < a < m$. -/
theorem unitScaledFrac_add_neg {m : ℕ} [NeZero m] (k : (ZMod m)ˣ) {a : ℕ}
    (ha0 : 0 < a) (ham : a < m) : unitScaledFrac k a + unitScaledFrac (-k) a = 1 := by
  have hne : (k : ZMod m) * (a : ZMod m) ≠ 0 := unit_mul_natCast_ne_zero k ha0 ham
  unfold unitScaledFrac zmodFrac
  rw [Units.val_neg, neg_mul, ZMod.neg_val, ite_eq_right hne, Nat.cast_sub (ZMod.val_lt _).le]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp [hm0]
  ring
/-- Free action of complex conjugation $-k \neq k$ on units modulo $m \ge 3$. -/
theorem neg_unit_ne_self {m : ℕ} (hm : 3 ≤ m) (k : (ZMod m)ˣ) : -k ≠ k := by
  have hm0 : NeZero m := ⟨by omega⟩
  intro heq
  have hval : ((-k : (ZMod m)ˣ) : ZMod m) = (k : ZMod m) := congrArg Units.val heq
  rw [Units.val_neg] at hval
  have htwo_mul : (2 : ZMod m) * (k : ZMod m) = 0 := by linear_combination -hval
  have htwo : (2 : ZMod m) = 0 := by
    calc
      (2 : ZMod m) = ((2 : ZMod m) * (k : ZMod m)) * ((k⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 0 := by rw [htwo_mul, zero_mul]
  have hv := congrArg ZMod.val htwo
  rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_zero] at hv
  omega
/-- Stickelberger carry indicator $w_k(r, s, m) = (((k r) \bmod m) + ((k s) \bmod m)) / m$. -/
def stickelbergerCarry {m : ℕ} (r s : ℕ) (k : (ZMod m)ˣ) : ℕ :=
  (((k : ZMod m) * (r : ZMod m)).val + ((k : ZMod m) * (s : ZMod m)).val) / m
/-- Binary range $w_k(r, s, m) \in \{0, 1\}$ for $m > 0$. -/
theorem stickelbergerCarry_eq_zero_or_one {m : ℕ} [NeZero m] (r s : ℕ) (k : (ZMod m)ˣ) :
    stickelbergerCarry r s k = 0 ∨ stickelbergerCarry r s k = 1 := by
  have hle : stickelbergerCarry r s k ≤ 1 := by
    unfold stickelbergerCarry
    have h1 : ((k : ZMod m) * (r : ZMod m)).val < m := ZMod.val_lt _
    have h2 : ((k : ZMod m) * (s : ZMod m)).val < m := ZMod.val_lt _
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  omega
/-- **Exact rational carry identity**: $\{kr/m\} + \{ks/m\} - \{k(r+s)/m\} = w_k(r, s, m)$. -/
theorem unitScaledFrac_add_sub_eq_stickelbergerCarry {m : ℕ} [NeZero m] (r s : ℕ) (k : (ZMod m)ˣ) :
    unitScaledFrac k r + unitScaledFrac k s - unitScaledFrac k (r + s) =
    (stickelbergerCarry r s k : ℚ) := by
  let xr : ZMod m := (k : ZMod m) * (r : ZMod m)
  let xs : ZMod m := (k : ZMod m) * (s : ZMod m)
  have hadd : (k : ZMod m) * ((r + s : ℕ) : ZMod m) = xr + xs := by
    dsimp [xr, xs]
    push_cast
    ring
  have hq : (m : ℚ) * (stickelbergerCarry r s k : ℚ) + ((xr + xs).val : ℚ) =
      (xr.val : ℚ) + (xs.val : ℚ) := by
    unfold stickelbergerCarry
    rw [ZMod.val_add xr xs]
    exact_mod_cast Nat.div_add_mod (xr.val + xs.val) m
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  unfold unitScaledFrac zmodFrac
  rw [hadd]
  field_simp [hm0]
  linarith
/-- **CM-type matching criterion**: $w_k(r, s, m) = 0 \iff \{k r / m\} + \{k s / m\} < 1$. -/
theorem stickelbergerCarry_eq_zero_iff {m : ℕ} [NeZero m] (r s : ℕ) (k : (ZMod m)ˣ) :
    stickelbergerCarry r s k = 0 ↔ unitScaledFrac k r + unitScaledFrac k s < 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  unfold stickelbergerCarry unitScaledFrac zmodFrac
  rw [Nat.div_eq_zero_iff_lt hm_pos, ← add_div, div_lt_one (Nat.cast_pos.mpr hm_pos)]
  norm_cast
/-- The Fermat CM type $\Phi_{r, s} = \{k \in (\mathbb{Z}/m\mathbb{Z})^\times : w_k = 0\}$. -/
def fermatCMType {m : ℕ} [NeZero m] (r s : ℕ) : Finset (ZMod m)ˣ :=
  Finset.univ.filter (fun k => stickelbergerCarry r s k = 0)
/-- Membership in `fermatCMType r s` is equivalent to `stickelbergerCarry r s k = 0`. -/
@[scoped simp]
theorem mem_fermatCMType_iff {m : ℕ} [NeZero m] {r s : ℕ} {k : (ZMod m)ˣ} :
    k ∈ fermatCMType r s ↔ stickelbergerCarry r s k = 0 := by simp [fermatCMType]
/-- **Complex-conjugate complementary carry law**: $w_k(r, s, m) + w_{-k}(r, s, m) = 1$. -/
theorem stickelbergerCarry_add_neg {m r s : ℕ} (hm : 3 ≤ m) (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < m) (k : (ZMod m)ˣ) :
    stickelbergerCarry r s k + stickelbergerCarry r s (-k) = 1 := by
  have hm0 : NeZero m := ⟨by omega⟩
  have h1 := unitScaledFrac_add_sub_eq_stickelbergerCarry r s k
  have h2 := unitScaledFrac_add_sub_eq_stickelbergerCarry r s (-k)
  have hfr := unitScaledFrac_add_neg k hr (by omega)
  have hfs := unitScaledFrac_add_neg k hs (by omega)
  have hfrs := unitScaledFrac_add_neg k (by omega) hrs
  exact_mod_cast (by linarith : (stickelbergerCarry r s k : ℚ) +
    (stickelbergerCarry r s (-k) : ℚ) = 1)
/-- CM-type partition and half-Galois cardinality $2\,|\Phi_{r, s}| = \varphi(m)$. -/
theorem fermatCMType_neg_and_card {m r s : ℕ} [NeZero m] (hm : 3 ≤ m) (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < m) : (∀ k : (ZMod m)ˣ, -k ∈ fermatCMType r s ↔ k ∉ fermatCMType r s) ∧
    2 * (fermatCMType (m := m) r s).card = Nat.totient m := by
  have hneg_iff : ∀ k : (ZMod m)ˣ, -k ∈ fermatCMType r s ↔ k ∉ fermatCMType r s := fun k => by
    rw [mem_fermatCMType_iff, mem_fermatCMType_iff]
    have hsum := stickelbergerCarry_add_neg hm hr hs hrs k
    omega
  refine ⟨hneg_iff, ?_⟩
  have hcompl : (fermatCMType (m := m) r s)ᶜ =
      (fermatCMType (m := m) r s).map ⟨Neg.neg, neg_injective⟩ := by
    ext k
    simp only [Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hk => ⟨-k, (hneg_iff k).mpr hk, neg_neg k⟩,
      fun ⟨j, hj, hjk⟩ hnk => ((hneg_iff j).mp (hjk ▸ hnk)) hj⟩
  have hcard_eq : ((fermatCMType (m := m) r s)ᶜ).card = (fermatCMType (m := m) r s).card := by
    rw [hcompl, Finset.card_map]
  have htot : (fermatCMType (m := m) r s).card + ((fermatCMType (m := m) r s)ᶜ).card =
      Nat.totient m := by rw [Finset.card_add_card_compl, ZMod.card_units_eq_totient]
  omega
/-- Split-prime Teichmüller exponent $E_p(a, m, k) = ((ka) \bmod m) \cdot ((p - 1) / m)$. -/
def splitTeichmullerExp (p m a : ℕ) (k : (ZMod m)ˣ) : ℕ :=
  ((k : ZMod m) * (a : ZMod m)).val * ((p - 1) / m)
private theorem split_quot_pos {p m q : ℕ} (hp : 1 < p) (hq : p - 1 = m * q) : 0 < q := by
  by_contra hq0
  have hqz : q = 0 := by omega
  rw [hqz, mul_zero] at hq
  omega
/-- Single base-$p$ digit bounds $0 < E_p(a, m, k) < p - 1$ and $E_p \bmod p = E_p$. -/
theorem splitTeichmullerExp_digit_bounds {p m a : ℕ} [NeZero m] (hp : 1 < p) (hdvd : m ∣ p - 1)
    (ha0 : 0 < a) (ham : a < m) (k : (ZMod m)ˣ) :
    0 < splitTeichmullerExp p m a k ∧ splitTeichmullerExp p m a k < p - 1 ∧
    splitTeichmullerExp p m a k % p = splitTeichmullerExp p m a k := by
  unfold splitTeichmullerExp
  have hv_pos : 0 < ((k : ZMod m) * (a : ZMod m)).val :=
    Nat.pos_of_ne_zero (fun hv => unit_mul_natCast_ne_zero k ha0 ham ((ZMod.val_eq_zero _).mp hv))
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := split_quot_pos hp hq
  rw [hq, Nat.mul_div_cancel_left q (NeZero.pos m)]
  have hlt := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt ((k : ZMod m) * (a : ZMod m))) hq_pos
  exact ⟨Nat.mul_pos hv_pos hq_pos, hlt, Nat.mod_eq_of_lt (by omega)⟩
/-- **Gross--Koblitz / Stickelberger split-prime valuation matching** at $p \equiv 1 \pmod m$. -/
theorem splitTeichmullerExp_valuation_eq_carry {p m r s : ℕ} [NeZero m] (hp : 1 < p)
    (hdvd : m ∣ p - 1) (k : (ZMod m)ˣ) :
    ((splitTeichmullerExp p m r k : ℚ) + (splitTeichmullerExp p m s k : ℚ) -
    (splitTeichmullerExp p m (r + s) k : ℚ)) / ((p - 1 : ℕ) : ℚ) =
    (stickelbergerCarry r s k : ℚ) := by
  rcases hdvd with ⟨q, hq⟩
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (split_quot_pos hp hq).ne'
  have hfrac := unitScaledFrac_add_sub_eq_stickelbergerCarry r s k
  unfold splitTeichmullerExp
  rw [hq, Nat.mul_div_cancel_left q hm_pos]
  unfold unitScaledFrac zmodFrac at hfrac
  set vr : ℕ := ((k : ZMod m) * (r : ZMod m)).val
  set vs : ℕ := ((k : ZMod m) * (s : ZMod m)).val
  set vrs : ℕ := ((k : ZMod m) * ((r + s : ℕ) : ZMod m)).val
  push_cast
  calc
    ((vr : ℚ) * (q : ℚ) + (vs : ℚ) * (q : ℚ) - (vrs : ℚ) * (q : ℚ)) / ((m : ℚ) * (q : ℚ))
      = ((vr : ℚ) / (m : ℚ) + (vs : ℚ) / (m : ℚ) - (vrs : ℚ) / (m : ℚ)) *
          ((q : ℚ) / (q : ℚ)) := by field_simp [hm_ne, hq_ne]
    _ = (stickelbergerCarry r s k : ℚ) := by rw [div_self hq_ne, mul_one, hfrac]

/-! ### 3. Odd Class-Function Submodule, First Bernoulli Generators, and Linear Reduction -/

/-- Oddness predicate $f(-k) = -f(k)$ on $(\mathbb{Z}/m\mathbb{Z})^\times \to \mathbb{Q}$. -/
def IsOddClassFun {m : ℕ} (f : (ZMod m)ˣ → ℚ) : Prop := ∀ k : (ZMod m)ˣ, f (-k) = -f k
/-- Parity-sum linear operator $f \mapsto (k \mapsto f(-k) + f(k))$. -/
def paritySumLinearMap (m : ℕ) : ((ZMod m)ˣ → ℚ) →ₗ[ℚ] ((ZMod m)ˣ → ℚ) where
  toFun f k := f (-k) + f k
  map_add' f g := by
    ext k
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Odd class functions lie in the kernel of `paritySumLinearMap`. -/
theorem paritySumLinearMap_eq_zero_of_odd {m : ℕ} {f : (ZMod m)ˣ → ℚ} (hf : IsOddClassFun f) :
    paritySumLinearMap m f = 0 := by
  ext k
  change f (-k) + f k = 0
  rw [hf k, neg_add_cancel]
/-- Colmez's abelian odd class-function $\mathbb{Q}$-submodule $\mathcal{A}^0_{\mathrm{ab}}(m)$. -/
def oddClassSubmodule (m : ℕ) : Submodule ℚ ((ZMod m)ˣ → ℚ) := LinearMap.ker (paritySumLinearMap m)
/-- Membership characterization for `oddClassSubmodule m`. -/
@[scoped simp]
theorem mem_oddClassSubmodule_iff {m : ℕ} {f : (ZMod m)ˣ → ℚ} :
    f ∈ oddClassSubmodule m ↔ IsOddClassFun f := by
  unfold oddClassSubmodule IsOddClassFun
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' (fun k => ?_)
  simp only [paritySumLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- First Bernoulli class function $b_a(k) = \{ka/m\} - 1/2$ modulo $m$. -/
def firstBernoulliFun (m a : ℕ) (k : (ZMod m)ˣ) : ℚ := unitScaledFrac k a - 1 / 2
/-- Oddness and $\mathcal{A}^0_{\mathrm{ab}}(m)$-membership of $b_a$ for $0 < a < m$. -/
theorem isOddClassFun_firstBernoulliFun {m a : ℕ} [NeZero m] (ha0 : 0 < a) (ham : a < m) :
    IsOddClassFun (firstBernoulliFun m a) ∧ firstBernoulliFun m a ∈ oddClassSubmodule m := by
  have hodd : IsOddClassFun (firstBernoulliFun m a) := fun k => by
    unfold firstBernoulliFun
    linarith [unitScaledFrac_add_neg k ha0 ham]
  exact ⟨hodd, mem_oddClassSubmodule_iff.mpr hodd⟩
/-- Colmez's centered Fermat CM-type class function $\alpha_{r, s}(k) = 1/2 - w_k(r, s, m)$. -/
def colmezCMClassFun (m r s : ℕ) (k : (ZMod m)ˣ) : ℚ :=
  1 / 2 - (stickelbergerCarry (m := m) r s k : ℚ)
/-- **Explicit first-Bernoulli decomposition**: $\alpha_{r, s} = b_{r + s} - b_r - b_s$. -/
theorem colmezCMClassFun_eq_bernoulli_comb {m : ℕ} [NeZero m] (r s : ℕ) : colmezCMClassFun m r s =
    firstBernoulliFun m (r + s) - firstBernoulliFun m r - firstBernoulliFun m s := by
  ext k
  unfold colmezCMClassFun firstBernoulliFun
  simp only [Pi.sub_apply]
  linarith [unitScaledFrac_add_sub_eq_stickelbergerCarry r s k]
/-- **Oddness and $\mathcal{A}^0_{\mathrm{ab}}(m)$-membership** of $\alpha_{r, s}$. -/
theorem isOddClassFun_colmezCMClassFun {m r s : ℕ} (hm : 3 ≤ m) (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < m) :
    IsOddClassFun (colmezCMClassFun m r s) ∧ colmezCMClassFun m r s ∈ oddClassSubmodule m := by
  have hodd : IsOddClassFun (colmezCMClassFun m r s) := fun k => by
    unfold colmezCMClassFun
    have hsum : (stickelbergerCarry r s k : ℚ) + (stickelbergerCarry r s (-k) : ℚ) = 1 := by
      exact_mod_cast stickelbergerCarry_add_neg hm hr hs hrs k
    linarith
  exact ⟨hodd, mem_oddClassSubmodule_iff.mpr hodd⟩
/-- The $\mathbb{Q}$-submodule spanned by odd first Bernoulli generators $\{b_a : 0 < a < m\}$. -/
def bernoulliSpanSubmodule (m : ℕ) : Submodule ℚ ((ZMod m)ˣ → ℚ) :=
  Submodule.span ℚ {f | ∃ a : ℕ, 0 < a ∧ a < m ∧ f = firstBernoulliFun m a}
/-- Inclusion `bernoulliSpanSubmodule m ≤ oddClassSubmodule m` and membership of $\alpha_{r, s}$. -/
theorem colmezCMClassFun_mem_bernoulliSpan {m r s : ℕ} [NeZero m] (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < m) : bernoulliSpanSubmodule m ≤ oddClassSubmodule m ∧
    colmezCMClassFun m r s ∈ bernoulliSpanSubmodule m := by
  refine ⟨?_, ?_⟩
  · unfold bernoulliSpanSubmodule
    rw [Submodule.span_le]
    rintro f ⟨a, ha0, ham, rfl⟩
    exact (isOddClassFun_firstBernoulliFun ha0 ham).2
  · rw [colmezCMClassFun_eq_bernoulli_comb]
    exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨r + s, by omega, hrs, rfl⟩)
      (Submodule.subset_span ⟨r, hr, by omega, rfl⟩))
      (Submodule.subset_span ⟨s, hs, by omega, rfl⟩)
/-- Linear-span reduction on $\alpha_{r, s}$: any two $\mathbb{Q}$-linear functionals agreeing on
all first-Bernoulli generators $b_a$ ($0 < a < m$) agree on $\alpha_{r, s} = b_{r + s} - b_r - b_s$
and decompose accordingly (elementary consequence of `colmezCMClassFun_eq_bernoulli_comb`). -/
theorem colmez_height_decomposition {m r s : ℕ} [NeZero m] {V : Type*}
    [AddCommGroup V] [Module ℚ V] (H₁ H₂ : ((ZMod m)ˣ → ℚ) →ₗ[ℚ] V)
    (hgen : ∀ a : ℕ, 0 < a → a < m → H₁ (firstBernoulliFun m a) = H₂ (firstBernoulliFun m a))
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s < m) :
    H₁ (colmezCMClassFun m r s) = H₂ (colmezCMClassFun m r s) ∧ H₁ (colmezCMClassFun m r s) =
    H₂ (firstBernoulliFun m (r + s)) - H₂ (firstBernoulliFun m r) - H₂ (firstBernoulliFun m s) := by
  have hker : bernoulliSpanSubmodule m ≤ LinearMap.ker (H₁ - H₂) := by
    unfold bernoulliSpanSubmodule
    rw [Submodule.span_le]
    rintro g ⟨a, ha0, ham, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, hgen a ha0 ham, sub_self]
  have hmem := hker (colmezCMClassFun_mem_bernoulliSpan hr hs hrs).2
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hmem
  refine ⟨hmem, ?_⟩
  rw [hmem, colmezCMClassFun_eq_bernoulli_comb, map_sub, map_sub]
/-- Concrete Chowla--Selberg--Colmez archimedean $\log\Gamma$ height-period linear functional. -/
noncomputable def colmezLogGammaHom (m : ℕ) [NeZero m] : ((ZMod m)ˣ → ℚ) →ₗ[ℚ] ℝ where
  toFun f :=
    -(1 / 2 : ℝ) * ∑ k : (ZMod m)ˣ,
      (f k : ℝ) * Real.log (Real.Gamma (((k : ZMod m).val : ℝ) / (m : ℝ)))
  map_add' f g := by
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def, RingHom.id_apply]
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
/-- Direct Bernoulli decomposition of `colmezLogGammaHom` on $\alpha_{r, s}$. -/
theorem colmezLogGammaHom_apply_cmClassFun {m : ℕ} [NeZero m] (r s : ℕ) :
    colmezLogGammaHom m (colmezCMClassFun m r s) =
    colmezLogGammaHom m (firstBernoulliFun m (r + s)) -
    colmezLogGammaHom m (firstBernoulliFun m r) - colmezLogGammaHom m (firstBernoulliFun m s) := by
  rw [colmezCMClassFun_eq_bernoulli_comb, map_sub, map_sub]
/-- Specialization of `colmez_height_decomposition` to `colmezLogGammaHom m`: any
$\mathbb{Q}$-linear functional agreeing with `colmezLogGammaHom m` on all first-Bernoulli
generators $b_a$ ($0 < a < m$) agrees with it on $\alpha_{r, s}$. -/
theorem colmezLogGammaHom_cmClassFun {m r s : ℕ} [NeZero m] (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < m) (H : ((ZMod m)ˣ → ℚ) →ₗ[ℚ] ℝ) (hgen : ∀ a : ℕ, 0 < a → a < m →
    H (firstBernoulliFun m a) = colmezLogGammaHom m (firstBernoulliFun m a)) :
    H (colmezCMClassFun m r s) = colmezLogGammaHom m (colmezCMClassFun m r s) ∧
    H (colmezCMClassFun m r s) = colmezLogGammaHom m (firstBernoulliFun m (r + s)) -
    colmezLogGammaHom m (firstBernoulliFun m r) - colmezLogGammaHom m (firstBernoulliFun m s) :=
  colmez_height_decomposition H (colmezLogGammaHom m) hgen hr hs hrs

/-! ### 4. Odd Dirichlet Character Projection and Nonvanishing of First Bernoulli Sums -/

/-- Fourier pairing $\widehat{f}(\varepsilon) = \sum_k f(k)\,\overline{\varepsilon}(k)$. -/
noncomputable def charFourierCoeff {m : ℕ} [NeZero m] (f : (ZMod m)ˣ → ℚ)
    (ε : DirichletCharacter ℂ m) : ℂ :=
  ∑ k : (ZMod m)ˣ, (f k : ℂ) * starRingEnd ℂ (ε (k : ZMod m))
/-- First generalized Bernoulli character sum
$\frac{1}{m}\sum_{k \in (\mathbb{Z}/m\mathbb{Z})^\times} (k \bmod m)\,\overline{\varepsilon}(k)$,
which equals $B_1(\overline{\varepsilon})$ for non-principal (in particular, odd) characters
$\varepsilon$ (omitting the $-\frac{1}{2}\sum_k \overline{\varepsilon}(k)$ term that appears for
the principal character). -/
noncomputable def firstBernoulliChar {m : ℕ} [NeZero m] (ε : DirichletCharacter ℂ m) : ℂ :=
  (1 / (m : ℂ)) * ∑ k : (ZMod m)ˣ, (((k : ZMod m).val : ℕ) : ℂ) * starRingEnd ℂ (ε (k : ZMod m))
/-- Algebraic odd-character projector $(1 - \varepsilon(-1)) / 2 \in \{0, 1\}$. -/
noncomputable def oddCharProjector {m : ℕ} (ε : DirichletCharacter ℂ m) : ℂ := (1 - ε (-1)) / 2
/-- `oddCharProjector ε` evaluates to $1$ on odd characters and $0$ on even characters. -/
theorem oddCharProjector_values {m : ℕ} (ε : DirichletCharacter ℂ m) :
    (ε.Odd → oddCharProjector ε = 1) ∧ (ε.Even → oddCharProjector ε = 0) := by
  refine ⟨fun ho => ?_, fun he => ?_⟩
  · unfold oddCharProjector
    rw [ho]
    norm_num
  · unfold oddCharProjector
    rw [he]
    norm_num
private theorem conj_dirichlet_apply {m : ℕ} [NeZero m] (ε : DirichletCharacter ℂ m)
    (x : ZMod m) : starRingEnd ℂ (ε x) = ε⁻¹ x :=
  congrArg (fun φ : MulChar (ZMod m) ℂ => φ x) (mulChar_ringHomComp_conj ε)
private theorem odd_inv_of_odd {m : ℕ} {ε : DirichletCharacter ℂ m} (hε : ε.Odd) : ε⁻¹.Odd := by
  change ε⁻¹ (-1) = -1
  rw [MulChar.inv_apply_eq_inv', hε]
  norm_num
private theorem sum_units_eq_zero_of_odd {m : ℕ} [NeZero m] {ε : DirichletCharacter ℂ m}
    (hε : ε.Odd) : ∑ k : (ZMod m)ˣ, ε (k : ZMod m) = 0 := by
  have hneg : ∑ k : (ZMod m)ˣ, ε (k : ZMod m) = -∑ k : (ZMod m)ˣ, ε (k : ZMod m) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod m)ˣ) _ _ (fun k => ?_)
    rw [Equiv.neg_apply, Units.val_neg, hε.eval_neg, neg_neg]
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hneg)
/-- Fourier pairing $\widehat{b_a}(\varepsilon) = \varepsilon(a)\,B_1(\overline{\varepsilon})$. -/
theorem charFourierCoeff_firstBernoulliFun_coprime {m a : ℕ} [NeZero m]
    {ε : DirichletCharacter ℂ m} (hε : ε.Odd) (hcop : a.Coprime m) :
    charFourierCoeff (firstBernoulliFun m a) ε = ε (a : ZMod m) * firstBernoulliChar ε := by
  have hb1 : charFourierCoeff (firstBernoulliFun m 1) ε = firstBernoulliChar ε := by
    unfold charFourierCoeff firstBernoulliChar firstBernoulliFun unitScaledFrac zmodFrac
    simp only [Nat.cast_one, mul_one, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_ofNat, sub_mul]
    rw [Finset.sum_sub_distrib]
    have hvan : ∑ x : (ZMod m)ˣ, (1 / 2 : ℂ) * (starRingEnd ℂ) (ε (x : ZMod m)) = 0 := by
      simp_rw [conj_dirichlet_apply, ← Finset.mul_sum]
      rw [sum_units_eq_zero_of_odd (odd_inv_of_odd hε), mul_zero]
    rw [hvan, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  let ua : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
  have hua : (ua : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a hcop
  rw [← hb1]
  unfold charFourierCoeff
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ua)
    (fun k : (ZMod m)ˣ => (firstBernoulliFun m a k : ℂ) * starRingEnd ℂ (ε (k : ZMod m)))
    (fun j : (ZMod m)ˣ =>
      ε (a : ZMod m) * ((firstBernoulliFun m 1 j : ℂ) * starRingEnd ℂ (ε (j : ZMod m))))
    (fun k => ?_)
  change (firstBernoulliFun m a k : ℂ) * starRingEnd ℂ (ε (k : ZMod m)) =
    ε (a : ZMod m) * ((firstBernoulliFun m 1 (k * ua) : ℂ) *
      starRingEnd ℂ (ε ((k * ua : (ZMod m)ˣ) : ZMod m)))
  have hb : firstBernoulliFun m a k = firstBernoulliFun m 1 (k * ua) := by
    simp [firstBernoulliFun, unitScaledFrac, zmodFrac, hua]
  have hunit_mul : ε (a : ZMod m) * starRingEnd ℂ (ε ((k * ua : (ZMod m)ˣ) : ZMod m)) =
      starRingEnd ℂ (ε (k : ZMod m)) := by
    rw [Units.val_mul, hua, conj_dirichlet_apply, conj_dirichlet_apply, map_mul]
    have hprod : ε (a : ZMod m) * ε⁻¹ (a : ZMod m) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (hua ▸ ua.isUnit)]
    linear_combination ε⁻¹ (k : ZMod m) * hprod
  rw [hb, ← hunit_mul]
  ring
/-- Fourier projection of $\alpha_{r, s}$ against an odd Dirichlet character $\varepsilon$. -/
theorem charFourierCoeff_cmClassFun_coprime {m r s : ℕ} [NeZero m]
    {ε : DirichletCharacter ℂ m} (hε : ε.Odd) (hr : r.Coprime m) (hs : s.Coprime m)
    (hrs : (r + s).Coprime m) : charFourierCoeff (colmezCMClassFun m r s) ε =
    (ε ((r + s : ℕ) : ZMod m) - ε (r : ZMod m) - ε (s : ZMod m)) * firstBernoulliChar ε := by
  have hlin : charFourierCoeff (colmezCMClassFun m r s) ε =
      charFourierCoeff (firstBernoulliFun m (r + s)) ε -
        charFourierCoeff (firstBernoulliFun m r) ε -
        charFourierCoeff (firstBernoulliFun m s) ε := by
    rw [colmezCMClassFun_eq_bernoulli_comb]
    unfold charFourierCoeff
    simp only [Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hlin, charFourierCoeff_firstBernoulliFun_coprime hε hrs,
    charFourierCoeff_firstBernoulliFun_coprime hε hr,
    charFourierCoeff_firstBernoulliFun_coprime hε hs]
  ring
/-- Parity orthogonality: odd class functions pair to $0$ against even Dirichlet characters. -/
theorem charFourierCoeff_eq_zero_of_even {m : ℕ} [NeZero m] {f : (ZMod m)ˣ → ℚ}
    (hf : IsOddClassFun f) {ε : DirichletCharacter ℂ m} (hε : ε.Even) :
    charFourierCoeff f ε = 0 := by
  unfold charFourierCoeff
  have hev_inv : ε⁻¹ (-1) = 1 := by rw [MulChar.inv_apply_eq_inv', hε, inv_one]
  have hneg : ∑ k : (ZMod m)ˣ, (f k : ℂ) * starRingEnd ℂ (ε (k : ZMod m)) =
      -∑ k : (ZMod m)ˣ, (f k : ℂ) * starRingEnd ℂ (ε (k : ZMod m)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod m)ˣ) _ _ (fun k => ?_)
    rw [Equiv.neg_apply, hf k, Rat.cast_neg, Units.val_neg, conj_dirichlet_apply,
      conj_dirichlet_apply, show (-(k : ZMod m)) = (-1 : ZMod m) * (k : ZMod m) by ring,
      map_mul, hev_inv, one_mul, neg_mul, neg_neg]
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hneg)
/-- **Odd Dirichlet character Fourier inversion on $\mathcal{A}^0_{\mathrm{ab}}(m)$**. -/
theorem odd_fourier_inversion {m : ℕ} [NeZero m] {f : (ZMod m)ˣ → ℚ} (hf : IsOddClassFun f)
    (k : (ZMod m)ˣ) : (f k : ℂ) = (1 / (Nat.totient m : ℂ)) * ∑ ε : DirichletCharacter ℂ m,
    oddCharProjector ε * charFourierCoeff f ε * ε (k : ZMod m) := by
  classical
  have hphi_ne : (Nat.totient m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hfull : ∑ ε : DirichletCharacter ℂ m, charFourierCoeff f ε * ε (k : ZMod m) =
      (Nat.totient m : ℂ) * (f k : ℂ) := by
    unfold charFourierCoeff
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ u : (ZMod m)ˣ,
        ∑ ε : DirichletCharacter ℂ m, (f u : ℂ) * starRingEnd ℂ (ε (u : ZMod m)) * ε (k : ZMod m) =
        if u = k then (Nat.totient m : ℂ) * (f k : ℂ) else 0 := fun u => by
      have hu_inv : ∀ ε : DirichletCharacter ℂ m,
          starRingEnd ℂ (ε (u : ZMod m)) = ε (u : ZMod m)⁻¹ := fun ε => by
        rw [conj_dirichlet_apply]
        have h1 : ε⁻¹ (u : ZMod m) * ε (u : ZMod m) = 1 := by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
        have h2 : ε (u : ZMod m) * ε (u : ZMod m)⁻¹ = 1 := by
          rw [← map_mul, mul_comm (u : ZMod m) _,
            (ZMod.inv_mul_eq_one_of_isUnit u.isUnit _).mpr rfl, map_one]
        linear_combination h1 * ε (u : ZMod m)⁻¹ - ε⁻¹ (u : ZMod m) * h2
      have hpull : ∑ ε : DirichletCharacter ℂ m,
            (f u : ℂ) * starRingEnd ℂ (ε (u : ZMod m)) * ε (k : ZMod m) =
          (f u : ℂ) * ∑ ε : DirichletCharacter ℂ m, ε (u : ZMod m)⁻¹ * ε (k : ZMod m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun ε _ => by rw [hu_inv ε, mul_assoc])
      rw [hpull, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (k : ZMod m)]
      by_cases huk : u = k
      · subst huk
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm]
      · rw [ite_eq_right (fun hv => huk (Units.ext hv)), ite_eq_right huk, mul_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hproj : ∀ ε : DirichletCharacter ℂ m,
      oddCharProjector ε * charFourierCoeff f ε * ε (k : ZMod m) =
        charFourierCoeff f ε * ε (k : ZMod m) := fun ε => by
    rcases DirichletCharacter.even_or_odd ε with hev | hodd
    · rw [(oddCharProjector_values ε).2 hev, charFourierCoeff_eq_zero_of_even hf hev,
        zero_mul, zero_mul]
    · rw [(oddCharProjector_values ε).1 hodd, one_mul]
  simp_rw [hproj]
  rw [hfull]
  field_simp [hphi_ne]
private theorem norm_cpow_neg_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {w : ℂ} (hw : 0 < w.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖((n : ℂ) + (a : ℂ)) ^ (-w) - ((n : ℂ) + 1 - (a : ℂ)) ^ (-w)‖ ≤
    ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
  let f : ℝ → ℂ := fun t => (((n : ℝ) + t : ℝ) : ℂ) ^ (-w)
  let f' : ℝ → ℂ := fun t => (-w) * (((n : ℝ) + t : ℝ) : ℂ) ^ (-w - 1)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : HasDerivAt (fun u : ℝ => (((n : ℝ) + u : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).const_add (n : ℝ)).ofReal_comp
    have hcp : HasDerivAt (fun z : ℂ => z ^ (-w))
        ((-w) * (((n : ℝ) + t : ℝ) : ℂ) ^ (-w - 1)) (((n : ℝ) + t : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id (((n : ℝ) + t : ℝ) : ℂ)).cpow_const (c := -w)
        (Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1]))
    simpa only [f, f', Function.comp_def, mul_one] using hcp.comp t h1
  have hf_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := fun t ht => by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnt_ge : (n : ℝ) ≤ (n : ℝ) + t := by linarith [ht.1]
    dsimp only [f']
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hn_pos hnt_ge)]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn_pos hnt_ge (by linarith)) (norm_nonneg w)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf_deriv t ht).hasDerivWithinAt) hf_bound
    (show 1 - a ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) ⟨ha0, ha1⟩
  have hdist : ‖a - (1 - a)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have heq1 : f a = ((n : ℂ) + (a : ℂ)) ^ (-w) := by
    dsimp [f]
    push_cast
    rfl
  have heq2 : f (1 - a) = ((n : ℂ) + 1 - (a : ℂ)) ^ (-w) := by
    dsimp [f]
    congr 1
    push_cast
    ring
  rw [← heq1, ← heq2]
  exact hmvt.trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg w) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hdist)
private theorem hurwitzZetaOdd_eq_series_of_re_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {w : ℂ} (hw : 0 < w.re) : HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) w =
    (((a : ℂ) ^ (-w) - ((1 - a : ℝ) : ℂ) ^ (-w)) / 2) +
    ∑' k : ℕ, ((((k + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (-w) -
    (((k + 1 : ℕ) : ℂ) + 1 - (a : ℂ)) ^ (-w)) / 2 := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let term : ℕ → ℂ → ℂ := fun k z =>
    ((((k + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (-z) - (((k + 1 : ℕ) : ℂ) + 1 - (a : ℂ)) ^ (-z)) / 2
  have hterm_diff : ∀ k : ℕ, Differentiable ℂ (term k) := fun k => by
    have hp1 : 0 < ((k + 1 : ℕ) : ℝ) + a := by positivity [ha.1]
    have hp2 : 0 < ((k + 1 : ℕ) : ℝ) + 1 - a := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) k]
    have hne1 : (((k + 1 : ℕ) : ℂ) + (a : ℂ)) ≠ 0 :=
      (show (((k + 1 : ℕ) : ℂ) + (a : ℂ)) = ((((k + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) by
        push_cast
        rfl) ▸ ofReal_ne_zero.mpr hp1.ne'
    have hne2 : (((k + 1 : ℕ) : ℂ) + 1 - (a : ℂ)) ≠ 0 :=
      (show (((k + 1 : ℕ) : ℂ) + 1 - (a : ℂ)) = ((((k + 1 : ℕ) : ℝ) + 1 - a : ℝ) : ℂ) by
        push_cast
        ring) ▸ ofReal_ne_zero.mpr hp2.ne'
    exact ((differentiable_id.neg.const_cpow (Or.inl hne1)).sub
      (differentiable_id.neg.const_cpow (Or.inl hne2))).div_const (2 : ℂ)
  have htsum_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, term k z) U := fun z₀ hz₀ => by
    rw [Set.mem_ofPred_eq] at hz₀
    let δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀
    let R : ℝ := ‖z₀‖ + δ
    have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg z₀) hδ.le
    have hu_sum : Summable (fun k : ℕ => R * ((k + 1 : ℕ) : ℝ) ^ (-δ - 1)) :=
      ((Real.summable_nat_rpow.mpr (by linarith)).mul_left R).comp_injective Nat.succ_injective
    have hball : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, term k z) (Metric.ball z₀ δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (fun k => (hterm_diff k).differentiableOn) Metric.isOpen_ball (fun k y hy => ?_)
      have hd_norm : ‖y - z₀‖ < δ := by simpa [dist_eq_norm] using hy
      have hy_norm : ‖y‖ ≤ R := by
        dsimp [R]
        linarith [norm_le_insert' y z₀]
      have hy_re : δ ≤ y.re := by
        have hd_re : |y.re - z₀.re| < δ := (Complex.abs_re_le_norm (y - z₀)).trans_lt hd_norm
        dsimp [δ] at hd_re ⊢
        linarith [(abs_lt.mp hd_re).1]
      have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hbnd := norm_cpow_neg_sub_le ha.1.le ha.2.le (lt_of_lt_of_le hδ hy_re) (k + 1) (by omega)
      have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-y.re - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hk1_ge (by linarith)
      have hprod := mul_le_mul hy_norm hpow_le (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) _) hR_nn
      dsimp [term]
      rw [norm_div, norm_ofNat, div_le_iff₀ two_pos]
      linarith [mul_nonneg hR_nn (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-δ - 1))]
    exact (hball.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ))).differentiableWithinAt
  have ha2_ne : ((1 - a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [ha.2])
  have hrhs_diff : DifferentiableOn ℂ
      (fun z : ℂ => (((a : ℂ) ^ (-z) - ((1 - a : ℝ) : ℂ) ^ (-z)) / 2) + ∑' k : ℕ, term k z) U :=
    ((((differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr ha.1.ne'))).sub
      (differentiable_id.neg.const_cpow (Or.inl ha2_ne))).div_const
      (2 : ℂ)).differentiableOn).add htsum_diff
  have hlhs_diff : DifferentiableOn ℂ (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle)) U :=
    (HurwitzZeta.differentiable_hurwitzZetaOdd (a : UnitAddCircle)).differentiableOn
  have hev : HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => (((a : ℂ) ^ (-z) - ((1 - a : ℝ) : ℂ) ^ (-z)) / 2) + ∑' k : ℕ, term k z) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num), fun z hz => ?_⟩
    have hsum2 := (HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc ⟨ha.1.le, ha.2.le⟩
      hz).congr_fun (fun n => by rw [one_div, one_div, ← cpow_neg, ← cpow_neg])
    rw [← hsum2.tsum_eq, hsum2.summable.tsum_eq_zero_add]
    congr 2
    simp only [Nat.cast_zero, zero_add]
    congr 2
    push_cast
    rfl
  exact (hlhs_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hrhs_diff.analyticOnNhd hU_open) (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (by simp [U]) hev hw
private theorem hurwitzZetaOdd_zero_of_le_half {a : ℝ} (ha0 : 0 < a) (ha_half : a ≤ 1 / 2) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) := by
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, by linarith⟩
  have ha1_pos : 0 < 1 - a := by linarith
  have hcast_eq : ∀ x : ℝ, 0 < x →
      HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (x : ℂ) =
        (((a ^ (-x) - (1 - a) ^ (-x)) / 2 +
          ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) + a) ^ (-x) -
            (((k + 1 : ℕ) : ℝ) + 1 - a) ^ (-x)) / 2 : ℝ) : ℂ) := fun x hx => by
    have hce := hurwitzZetaOdd_eq_series_of_re_pos ha (by simpa using hx : 0 < (x : ℂ).re)
    have hcongr_k : ∀ k : ℕ,
        (((((k + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (-(x : ℂ)) -
          (((k + 1 : ℕ) : ℂ) + 1 - (a : ℂ)) ^ (-(x : ℂ))) / 2) =
        (((((k + 1 : ℕ) : ℝ) + a) ^ (-x) -
          (((k + 1 : ℕ) : ℝ) + 1 - a) ^ (-x)) / 2 : ℝ) := fun k => by
      have hp1 : 0 ≤ ((k + 1 : ℕ) : ℝ) + a := by positivity [ha0]
      have hp2 : 0 ≤ ((k + 1 : ℕ) : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show (((k + 1 : ℕ) : ℂ) + (a : ℂ)) = ((((k + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) by
            push_cast
            rfl,
          show (((k + 1 : ℕ) : ℂ) + 1 - (a : ℂ)) = ((((k + 1 : ℕ) : ℝ) + 1 - a : ℝ) : ℂ) by
            push_cast
            ring,
          ← ofReal_neg, ← ofReal_cpow hp1 (-x), ← ofReal_cpow hp2 (-x)]
      push_cast
      rfl
    have hc0 : (((a : ℂ) ^ (-(x : ℂ)) - ((1 - a : ℝ) : ℂ) ^ (-(x : ℂ))) / 2) =
        (((a ^ (-x) - (1 - a) ^ (-x)) / 2 : ℝ) : ℂ) := by
      rw [← ofReal_neg, ← ofReal_cpow ha0.le (-x), ← ofReal_cpow ha1_pos.le (-x)]
      push_cast
      rfl
    simp_rw [hcongr_k] at hce
    rw [hc0, ← ofReal_tsum, ← ofReal_add] at hce
    exact hce
  have hterm_bounds : ∀ x : ℝ, 0 < x → ∀ k : ℕ,
      (1 / 2 - a) * x * ((k + 2 : ℕ) : ℝ) ^ (-x - 1) ≤
        ((((k + 1 : ℕ) : ℝ) + a) ^ (-x) - (((k + 1 : ℕ) : ℝ) + 1 - a) ^ (-x)) / 2 ∧
      ((((k + 1 : ℕ) : ℝ) + a) ^ (-x) - (((k + 1 : ℕ) : ℝ) + 1 - a) ^ (-x)) / 2 ≤
        (1 / 2 - a) * x * ((k + 1 : ℕ) : ℝ) ^ (-x - 1) := fun x hx k => by
    by_cases hhalf : a = 1 / 2
    · subst hhalf
      refine ⟨?_, ?_⟩
      · ring_nf
        linarith
      · ring_nf
        linarith
    · have ha_lt : a < 1 - a := by linarith [lt_of_le_of_ne ha_half hhalf]
      have hderiv_on : ∀ t ∈ Icc a (1 - a),
          HasDerivAt (fun u : ℝ => (((k + 1 : ℕ) : ℝ) + u) ^ (-x))
            ((-x) * (((k + 1 : ℕ) : ℝ) + t) ^ (-x - 1)) t := fun t ht => by
        have hpos : 0 < ((k + 1 : ℕ) : ℝ) + t := by linarith [ht.1, ha0, Nat.cast_nonneg (α := ℝ) k]
        refine (((hasDerivAt_id t).const_add ((k + 1 : ℕ) : ℝ)).rpow_const (p := -x)
          (Or.inl hpos.ne')).congr_deriv ?_
        dsimp only [id]
        ring
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun u : ℝ => (((k + 1 : ℕ) : ℝ) + u) ^ (-x))
        (fun t => (-x) * (((k + 1 : ℕ) : ℝ) + t) ^ (-x - 1)) ha_lt
        (fun t ht => (hderiv_on t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv_on t ⟨ht.1.le, ht.2.le⟩)
      have hdiff_eq : (((k + 1 : ℕ) : ℝ) + a) ^ (-x) - (((k + 1 : ℕ) : ℝ) + 1 - a) ^ (-x) =
          (1 - 2 * a) * x * (((k + 1 : ℕ) : ℝ) + c) ^ (-x - 1) := by
        rw [show ((k + 1 : ℕ) : ℝ) + (1 - a) = ((k + 1 : ℕ) : ℝ) + 1 - a by ring,
          eq_div_iff (by linarith : (1 - a) - a ≠ 0)] at hc_eq
        linarith
      have hc_lo : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + c := by linarith [hc_mem.1, ha0]
      have hc_hi : ((k + 1 : ℕ) : ℝ) + c ≤ ((k + 2 : ℕ) : ℝ) := by
        push_cast
        linarith [hc_mem.2, ha0]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hexp_np : -x - 1 ≤ 0 := by linarith
      have hpow_hi := Real.rpow_le_rpow_of_nonpos hk1_pos hc_lo hexp_np
      have hpow_lo := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hc_lo) hc_hi hexp_np
      have hcoef_nn : 0 ≤ (1 / 2 - a) * x := mul_nonneg (by linarith) hx.le
      rw [hdiff_eq]
      exact ⟨(mul_le_mul_of_nonneg_left hpow_lo hcoef_nn).trans_eq (by ring),
        (by ring : ((1 - 2 * a) * x * (((k + 1 : ℕ) : ℝ) + c) ^ (-x - 1)) / 2 =
          (1 / 2 - a) * x * (((k + 1 : ℕ) : ℝ) + c) ^ (-x - 1)).trans_le
          (mul_le_mul_of_nonneg_left hpow_hi hcoef_nn)⟩
  have hzeta_lim : Tendsto (fun x : ℝ => x * (riemannZeta ((x : ℂ) + 1)).re)
      (𝓝[>] 0) (𝓝 1) := by
    have hmap : Tendsto (fun x : ℝ => (x : ℂ) + 1) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left
          nhdsWithin_le_nhds).add_const 1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [Set.mem_compl_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
    have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp (riemannZeta_residue_one.comp hmap)
    rw [one_re] at hre
    refine hre.congr (fun x => ?_)
    dsimp [Function.comp_def]
    rw [show ((x : ℂ) + 1 - 1) = (x : ℂ) by ring, Complex.re_ofReal_mul]
  have h0_lim : Tendsto (fun x : ℝ => (a ^ (-x) - (1 - a) ^ (-x)) / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc1 : ContinuousAt (fun x : ℝ => a ^ (-x)) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl ha0.ne')
    have hc2 : ContinuousAt (fun x : ℝ => (1 - a) ^ (-x)) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl ha1_pos.ne')
    simpa using ((hc1.sub hc2).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
  have hup_lim : Tendsto (fun x : ℝ => (a ^ (-x) - (1 - a) ^ (-x)) / 2 +
      (1 / 2 - a) * (x * (riemannZeta ((x : ℂ) + 1)).re)) (𝓝[>] 0) (𝓝 (1 / 2 - a)) := by
    simpa using h0_lim.add (hzeta_lim.const_mul (1 / 2 - a))
  have hlo_lim : Tendsto (fun x : ℝ => (a ^ (-x) - (1 - a) ^ (-x)) / 2 +
      (1 / 2 - a) * (x * (riemannZeta ((x : ℂ) + 1)).re - x)) (𝓝[>] 0) (𝓝 (1 / 2 - a)) := by
    simpa using h0_lim.add
      ((hzeta_lim.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).const_mul (1 / 2 - a))
  have htsum_zeta : ∀ x : ℝ, 0 < x →
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-x - 1) = (riemannZeta ((x : ℂ) + 1)).re := fun x hx => by
    have hre1 : 1 < ((x : ℂ) + 1).re := by
      simp only [add_re, ofReal_re, one_re]
      linarith
    have hterm_re : ∀ n : ℕ, ((1 : ℂ) / (n : ℂ) ^ ((x : ℂ) + 1)) =
        (((n : ℝ) ^ (-x - 1) : ℝ) : ℂ) := fun n => by
      by_cases hn0 : n = 0
      · subst hn0
        have hexp_ne : (x : ℂ) + 1 ≠ 0 := fun h0 => by
          have hr := congrArg Complex.re h0
          simp at hr
          linarith
        rw [Nat.cast_zero, zero_cpow hexp_ne, div_zero, Nat.cast_zero,
          Real.zero_rpow (by linarith), ofReal_zero]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [one_div, ← cpow_neg, show -((x : ℂ) + 1) = ((-x - 1 : ℝ) : ℂ) by
          push_cast
          ring, ← ofReal_natCast, ← ofReal_cpow hn_pos.le (-x - 1)]
    have hsum_pos : Summable (fun n : ℕ => (n : ℝ) ^ (-x - 1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    rw [zeta_eq_tsum_one_div_nat_cpow hre1]
    simp_rw [hterm_re]
    rw [← ofReal_tsum, ofReal_re, hsum_pos.tsum_eq_zero_add, Nat.cast_zero,
      Real.zero_rpow (by linarith), zero_add]
  have hsqueeze : Tendsto
      (fun x : ℝ => (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (x : ℂ)).re)
      (𝓝[>] 0) (𝓝 (1 / 2 - a)) := by
    have hbounds_ev : ∀ x : ℝ, 0 < x →
        (a ^ (-x) - (1 - a) ^ (-x)) / 2 +
            (1 / 2 - a) * (x * (riemannZeta ((x : ℂ) + 1)).re - x) ≤
          (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (x : ℂ)).re ∧
        (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (x : ℂ)).re ≤
          (a ^ (-x) - (1 - a) ^ (-x)) / 2 +
            (1 / 2 - a) * (x * (riemannZeta ((x : ℂ) + 1)).re) := fun x hx => by
      rw [hcast_eq x hx, ofReal_re]
      have hsum_k1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-x - 1)) :=
        (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
      have hsum_lo := (hsum_k1.comp_injective Nat.succ_injective).mul_left ((1 / 2 - a) * x)
      have hsum_up := hsum_k1.mul_left ((1 / 2 - a) * x)
      have hha_nn : 0 ≤ 1 / 2 - a := by linarith
      have hsum_mid : Summable (fun k : ℕ =>
          ((((k + 1 : ℕ) : ℝ) + a) ^ (-x) - (((k + 1 : ℕ) : ℝ) + 1 - a) ^ (-x)) / 2) :=
        Summable.of_nonneg_of_le
          (fun k => le_trans (mul_nonneg (mul_nonneg hha_nn hx.le)
            (Real.rpow_nonneg (Nat.cast_nonneg (k + 2)) _)) (hterm_bounds x hx k).1)
          (fun k => (hterm_bounds x hx k).2) hsum_up
      have hle_lo := hsum_lo.tsum_le_tsum (fun k => (hterm_bounds x hx k).1) hsum_mid
      have hle_up := hsum_mid.tsum_le_tsum (fun k => (hterm_bounds x hx k).2) hsum_up
      have hshift : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-x - 1) =
          (1 : ℝ) + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-x - 1) := by
        rw [hsum_k1.tsum_eq_zero_add]
        simp only [zero_add, Nat.cast_one, Real.one_rpow]
      rw [tsum_mul_left] at hle_lo
      rw [tsum_mul_left, htsum_zeta x hx] at hle_up
      have hrel : (1 / 2 - a) * (x * (riemannZeta ((x : ℂ) + 1)).re - x) =
          (1 / 2 - a) * x * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-x - 1) := by
        rw [← htsum_zeta x hx, hshift]
        ring
      exact ⟨by linarith, by linarith⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hbounds_ev x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hbounds_ev x hx).2
  have hc_at0 := ((HurwitzZeta.differentiable_hurwitzZetaOdd
    (a : UnitAddCircle)).continuous.comp Complex.continuous_ofReal).continuousAt (x := (0 : ℝ))
  have him0_lim : Tendsto
      (fun x : ℝ => (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (x : ℂ)).im)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      (fun x hx => by rw [hcast_eq x hx, ofReal_im]))
  have hre_val := tendsto_nhds_unique
    ((Complex.continuous_re.continuousAt.comp hc_at0).tendsto.mono_left nhdsWithin_le_nhds) hsqueeze
  have him_val := tendsto_nhds_unique
    ((Complex.continuous_im.continuousAt.comp hc_at0).tendsto.mono_left nhdsWithin_le_nhds) him0_lim
  dsimp only [Function.comp_def, ofReal_zero] at hre_val him_val
  rw [Complex.ext_iff]
  exact ⟨by simp [hre_val], by simp [him_val]⟩
private theorem hurwitzZetaOdd_zero_of_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) := by
  by_cases hle : a ≤ 1 / 2
  · exact hurwitzZetaOdd_zero_of_le_half ha.1 hle
  · have ha_gt : 1 / 2 < a := lt_of_not_ge hle
    have hb_eq := hurwitzZetaOdd_zero_of_le_half (show 0 < 1 - a by linarith [ha.2])
      (show 1 - a ≤ 1 / 2 by linarith)
    have hcirc : ((1 - a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) := by
      rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
        show ((1 : ℝ) : UnitAddCircle) = 0 by simp, zero_add]
    rw [hcirc, HurwitzZeta.hurwitzZetaOdd_neg] at hb_eq
    push_cast at hb_eq
    linear_combination -hb_eq
private theorem odd_mod_ge_two {m : ℕ} [NeZero m] {ε : DirichletCharacter ℂ m} (hε : ε.Odd) :
    2 ≤ m := by
  have hm0 : 0 < m := NeZero.pos m
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  have hodd : ε (-1) = -1 := hε
  rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one] at hodd
  norm_num at hodd
/-- **Exact special-value bridge $L(0, \overline{\varepsilon}) = -B_1(\overline{\varepsilon})$**. -/
theorem LFunction_inv_zero_eq_neg_firstBernoulliChar {m : ℕ} [NeZero m]
    {ε : DirichletCharacter ℂ m} (hε : ε.Odd) : ε⁻¹.LFunction 0 = -firstBernoulliChar ε := by
  have hinv_odd : ε⁻¹.Odd := odd_inv_of_odd hε
  have hm2 : 2 ≤ m := odd_mod_ge_two hinv_odd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [DirichletCharacter.LFunction, ZMod.LFunction_def_odd hinv_odd.to_fun, neg_zero,
    Complex.cpow_zero, one_mul]
  have hsum_u : ∑ j : ZMod m, ε⁻¹ j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 0 =
      ∑ k : (ZMod m)ˣ, ε⁻¹ (k : ZMod m) *
        HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (k : ZMod m)) 0 := by
    classical
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨Units.val, Units.val_injective⟩))]
    · rw [Finset.sum_map]
      rfl
    · intro x _ hx
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx
      rw [MulChar.map_nonunit ε⁻¹ (fun hu => hx ⟨hu.unit, hu.unit_spec⟩), zero_mul]
  rw [hsum_u]
  have hterm : ∀ k : (ZMod m)ˣ,
      HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (k : ZMod m)) 0 =
        1 / 2 - (((k : ZMod m).val : ℕ) : ℂ) / (m : ℂ) := fun k => by
    have hk0 : (k : ZMod m) ≠ 0 := fun hz => by
      have h10 : (1 : ZMod m) = 0 := by
        calc
          (1 : ZMod m) = ((k⁻¹ : (ZMod m)ˣ) : ZMod m) * (k : ZMod m) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = 0 := by rw [hz, mul_zero]
      have hv := congrArg ZMod.val h10
      rw [show (1 : ZMod m) = ((1 : ℕ) : ZMod m) by norm_num,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hk_pos : 0 < (k : ZMod m).val :=
      Nat.pos_of_ne_zero (fun hv => hk0 ((ZMod.val_eq_zero (k : ZMod m)).mp hv))
    have hmem : (((k : ZMod m).val : ℝ) / (m : ℝ)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hk_pos) hm_pos,
        (div_lt_one hm_pos).mpr (by exact_mod_cast ZMod.val_lt (k : ZMod m))⟩
    rw [ZMod.toAddCircle_apply, hurwitzZetaOdd_zero_of_Ioo hmem]
    push_cast
    ring
  simp_rw [hterm, mul_sub]
  rw [Finset.sum_sub_distrib, show ∑ k : (ZMod m)ˣ, ε⁻¹ (k : ZMod m) * (1 / 2 : ℂ) = 0 by
    rw [← Finset.sum_mul, sum_units_eq_zero_of_odd hinv_odd, zero_mul], zero_sub]
  unfold firstBernoulliChar
  simp_rw [conj_dirichlet_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)
/-- **Nonvanishing of $B_1(\overline{\varepsilon})$ for primitive odd Dirichlet characters**. -/
theorem firstBernoulliChar_ne_zero_of_isPrimitive {m : ℕ} [NeZero m]
    {ε : DirichletCharacter ℂ m} (hprim : ε.IsPrimitive) (hε : ε.Odd) :
    firstBernoulliChar ε ≠ 0 := by
  have hinv_odd : ε⁻¹.Odd := odd_inv_of_odd hε
  have hL_ne : ε⁻¹.LFunction 0 ≠ 0 := fun h0 => by
    rw [DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hprim.inv (by simp)] at h0
    have hgf := h0.1
    rw [hinv_odd.gammaFactor_def, zero_add] at hgf
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num) hgf
  exact fun hb0 => hL_ne (by rw [LFunction_inv_zero_eq_neg_firstBernoulliChar hε, hb0, neg_zero])

/-! ### 5. Multi-Prime Ground Realizations over Finite Fields and Cyclotomic Moduli -/

private theorem pow_zmod_val_add {d : ℕ} [NeZero d] {ζ : ℂ} (hζ : ζ ^ d = 1) (a b : ZMod d) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  calc
    ζ ^ (a + b).val = (ζ ^ d) ^ ((a.val + b.val) / d) * ζ ^ ((a.val + b.val) % d) := by
      rw [hζ, one_pow, one_mul, ZMod.val_add a b]
    _ = ζ ^ (d * ((a.val + b.val) / d) + (a.val + b.val) % d) := by rw [← pow_mul, ← pow_add]
    _ = ζ ^ (a.val + b.val) := by rw [Nat.div_add_mod]
    _ = ζ ^ a.val * ζ ^ b.val := pow_add ζ a.val b.val
/-- Discrete-logarithm constructor producing `MulChar (ZMod p) ℂ` from $L$ and $\zeta^d = 1$. -/
noncomputable def dlogMulChar {p d : ℕ} [NeZero d] (L : ZMod p → ZMod d) (h1 : L 1 = 0)
    (hmul : ∀ u v : (ZMod p)ˣ, L ((u * v : (ZMod p)ˣ) : ZMod p) = L (u : ZMod p) + L (v : ZMod p))
    (ζ : ℂ) (hζ : ζ ^ d = 1) : MulChar (ZMod p) ℂ :=
  have hζ0 : ζ ≠ 0 := fun h0 => zero_ne_one ((zero_pow (NeZero.ne d) : (0 : ℂ) ^ d = 0) ▸ h0 ▸ hζ)
  MulChar.ofUnitHom
    { toFun := fun u => Units.mk0 (ζ ^ (L (u : ZMod p)).val) (pow_ne_zero _ hζ0)
      map_one' := Units.ext (by simp [h1])
      map_mul' := fun u v => Units.ext <| by
        simp only [Units.val_mul, Units.val_mk0]
        rw [← Units.val_mul, hmul u v, pow_zmod_val_add hζ] }
/-- Non-dependent evaluation formula for `dlogMulChar` via coprimality `x.val.Coprime p`. -/
theorem dlogMulChar_apply {p d : ℕ} [NeZero p] [NeZero d] (L : ZMod p → ZMod d) (h1 : L 1 = 0)
    (hmul : ∀ u v : (ZMod p)ˣ, L ((u * v : (ZMod p)ˣ) : ZMod p) = L (u : ZMod p) + L (v : ZMod p))
    (ζ : ℂ) (hζ : ζ ^ d = 1) (x : ZMod p) :
    dlogMulChar L h1 hmul ζ hζ x = if x.val.Coprime p then ζ ^ (L x).val else 0 := by
  by_cases hcop : x.val.Coprime p
  · rw [ite_eq_left hcop]
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime x.val hcop
    have hu : (u : ZMod p) = x := by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    rw [← hu]
    simp [dlogMulChar]
  · rw [ite_eq_right hcop]
    exact MulChar.map_nonunit _ (fun hx => hcop
      (by rwa [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx))
private theorem dlogMulChar_eval_gen {p d : ℕ} [NeZero p] [NeZero d]
    (L : ZMod p → ZMod d) (h1 : L 1 = 0)
    (hmul : ∀ u v : (ZMod p)ˣ, L ((u * v : (ZMod p)ˣ) : ZMod p) = L (u : ZMod p) + L (v : ZMod p))
    (ζ : ℂ) (hζ : ζ ^ d = 1) (x : ZMod p) (hc : x.val.Coprime p) (hl : (L x).val = 1) :
    dlogMulChar L h1 hmul ζ hζ x = ζ := by
  rw [dlogMulChar_apply, ite_eq_left hc, hl, pow_one]
private theorem pow_I_zmod4 (t : ZMod 4) :
    Complex.I ^ t.val = ((if t = 0 then 1 else if t = 2 then -1 else 0 : ℤ) : ℂ) +
    ((if t = 1 then 1 else if t = 3 then -1 else 0 : ℤ) : ℂ) * Complex.I := by
  fin_cases t
  · change Complex.I ^ 0 = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
    norm_num
  · change Complex.I ^ 1 = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I
    norm_num
  · change Complex.I ^ 2 = ((-1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
    norm_num
  · change Complex.I ^ 3 = ((0 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = ((0 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I := by norm_num
private theorem jacobiSum_quartic_gaussInt {p : ℕ} [NeZero p] (L : ZMod p → ZMod 4) (h1 : L 1 = 0)
    (hmul : ∀ u v : (ZMod p)ˣ, L ((u * v : (ZMod p)ˣ) : ZMod p) = L (u : ZMod p) + L (v : ZMod p))
    (hI : Complex.I ^ 4 = 1) {a b : ℤ}
    (hre : (∑ x : ZMod p, if x.val.Coprime p ∧ (1 - x).val.Coprime p then
    (if L x = 0 then 1 else if L x = 2 then -1 else 0) *
    (if L (1 - x) = 0 then 1 else if L (1 - x) = 2 then -1 else 0) -
    (if L x = 1 then 1 else if L x = 3 then -1 else 0) *
    (if L (1 - x) = 1 then 1 else if L (1 - x) = 3 then -1 else 0) else 0 : ℤ) = a)
    (him : (∑ x : ZMod p, if x.val.Coprime p ∧ (1 - x).val.Coprime p then
    (if L x = 0 then 1 else if L x = 2 then -1 else 0) *
    (if L (1 - x) = 1 then 1 else if L (1 - x) = 3 then -1 else 0) +
    (if L x = 1 then 1 else if L x = 3 then -1 else 0) *
    (if L (1 - x) = 0 then 1 else if L (1 - x) = 2 then -1 else 0) else 0 : ℤ) = b) :
    jacobiSum (dlogMulChar L h1 hmul Complex.I hI) (dlogMulChar L h1 hmul Complex.I hI) =
    (a : ℂ) + (b : ℂ) * Complex.I := by
  rw [← hre, ← him, jacobiSum, Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [dlogMulChar_apply, dlogMulChar_apply]
  by_cases h1p : x.val.Coprime p
  · by_cases h2p : (1 - x).val.Coprime p
    · have hboth : x.val.Coprime p ∧ (1 - x).val.Coprime p := ⟨h1p, h2p⟩
      rw [ite_eq_left h1p, ite_eq_left h2p, ite_eq_left hboth, ite_eq_left hboth,
        pow_I_zmod4, pow_I_zmod4]
      have him_mul : (((if L x = 1 then 1 else if L x = 3 then -1 else 0 : ℤ) : ℂ) * Complex.I) *
          (((if L (1 - x) = 1 then 1 else if L (1 - x) = 3 then -1 else 0 : ℤ) : ℂ) * Complex.I) =
          -(((if L x = 1 then 1 else if L x = 3 then -1 else 0 : ℤ) : ℂ) *
            ((if L (1 - x) = 1 then 1 else if L (1 - x) = 3 then -1 else 0 : ℤ) : ℂ)) := by
        linear_combination
          (((if L x = 1 then 1 else if L x = 3 then -1 else 0 : ℤ) : ℂ) *
            ((if L (1 - x) = 1 then 1 else if L (1 - x) = 3 then -1 else 0 : ℤ) : ℂ)) * Complex.I_sq
      rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul]
      linear_combination him_mul
    · have hnb : ¬ (x.val.Coprime p ∧ (1 - x).val.Coprime p) := fun h => h2p h.2
      rw [ite_eq_right h2p, ite_eq_right hnb, ite_eq_right hnb]
      simp
  · have hnb : ¬ (x.val.Coprime p ∧ (1 - x).val.Coprime p) := fun h => h1p h.1
    rw [ite_eq_right h1p, ite_eq_right hnb, ite_eq_right hnb]
    simp
private theorem mulChar_ne_one_of_im_ne_zero {p : ℕ} {χ : MulChar (ZMod p) ℂ}
    (x : ZMod p) (hx : IsUnit x) (him : (χ x).im ≠ 0) : χ ≠ 1 :=
  fun h1 => him (by rw [h1, MulChar.one_apply hx, one_im])
/-- Faithful quartic character $\chi_5$ on $\mathbb{F}_5$ sending $2 \mapsto i$. -/
noncomputable def quarticCharF5 : MulChar (ZMod 5) ℂ := dlogMulChar (p := 5) (d := 4)
    (fun x : ZMod 5 => if x = 1 then 0 else if x = 2 then 1 else if x = 4 then 2 else 3)
    (by decide) (by decide) Complex.I (by norm_num)
/-- Ground `JacobiCharacterPair 5` for $(\chi_5, \chi_5)$. -/
noncomputable def quarticPairF5 : JacobiCharacterPair 5 :=
  { leftChar := quarticCharF5, rightChar := quarticCharF5 }
/-- Product character of `quarticPairF5` equals $\chi_5^2$. -/
theorem pairProdChar_quarticPairF5 : pairProdChar quarticPairF5 = quarticCharF5 ^ 2 := by
  unfold pairProdChar quarticPairF5
  rw [sq]
/-- Exact Gaussian-integer evaluation of `jacobiSum` and `weilJacobiSum` over $\mathbb{F}_5$. -/
theorem jacobiSum_quarticCharF5_eval : jacobiSum quarticCharF5 quarticCharF5 = -1 - 2 * Complex.I ∧
    jacobiSum quarticCharF5⁻¹ quarticCharF5⁻¹ = -1 + 2 * Complex.I ∧
    weilJacobiSum quarticCharF5 quarticCharF5 = 1 + 2 * Complex.I := by
  have hj1 : jacobiSum quarticCharF5 quarticCharF5 = -1 - 2 * Complex.I := by
    unfold quarticCharF5
    rw [jacobiSum_quartic_gaussInt (p := 5) _ _ _ _ (a := -1) (b := -2) (by decide) (by decide)]
    push_cast
    ring
  have hw1 : weilJacobiSum quarticCharF5 quarticCharF5 = 1 + 2 * Complex.I := by
    rw [weilJacobiSum_eq_neg_jacobiSum, hj1]
    ring
  have hj2 : jacobiSum quarticCharF5⁻¹ quarticCharF5⁻¹ = -1 + 2 * Complex.I := by
    have hc := conj_weilJacobiSum quarticCharF5 quarticCharF5
    rw [hw1, weilJacobiSum_eq_neg_jacobiSum, map_add, map_one, map_mul,
      map_ofNat (starRingEnd ℂ) 2, Complex.conj_I] at hc
    linear_combination hc
  exact ⟨hj1, hj2, hw1⟩
/-- Field projections and norm-square $|J_{\mathrm{W}}(\chi_5, \chi_5)|^2 = 5$. -/
theorem quarticPairF5_fields_and_normSq :
    quarticPairF5.leftChar = quarticCharF5 ∧ quarticPairF5.rightChar = quarticCharF5 ∧
    Complex.normSq (pairWeilJacobiSum quarticPairF5) = 5 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [pairWeilJacobiSum_apply]
  change Complex.normSq (weilJacobiSum quarticCharF5 quarticCharF5) = 5
  rw [jacobiSum_quarticCharF5_eval.2.2, Complex.normSq_apply]
  norm_num
/-- Primitive cube root of unity $\omega = (-1 + i\sqrt{3}) / 2 \in \mathbb{C}$. -/
noncomputable def cubeRootOmega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
/-- Cyclotomic relations $\omega^3 = 1$ and $\omega^2 + \omega + 1 = 0$ for `cubeRootOmega`. -/
theorem cubeRootOmega_pow_three :
    cubeRootOmega ^ 3 = 1 ∧ cubeRootOmega ^ 2 + cubeRootOmega + 1 = 0 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hi3 : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, hsq3]
    ring
  have hquad : cubeRootOmega ^ 2 + cubeRootOmega + 1 = 0 := by
    unfold cubeRootOmega
    linear_combination (1 / 4 : ℂ) * hi3
  exact ⟨by linear_combination (cubeRootOmega - 1) * hquad, hquad⟩
/-- Primitive sixth root of unity $\zeta_6 = (1 + i\sqrt{3}) / 2 \in \mathbb{C}$. -/
noncomputable def sixthRootZeta : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
/-- Cyclotomic relations $\zeta_6^6 = 1$ and $\zeta_6^3 = -1$ for `sixthRootZeta`. -/
theorem sixthRootZeta_pow_six : sixthRootZeta ^ 6 = 1 ∧ sixthRootZeta ^ 3 = -1 := by
  have hrel : sixthRootZeta = -cubeRootOmega ^ 2 := by
    rw [show -cubeRootOmega ^ 2 = cubeRootOmega + 1 by
      linear_combination -cubeRootOmega_pow_three.2]
    unfold sixthRootZeta cubeRootOmega
    ring
  have h3 : sixthRootZeta ^ 3 = -1 := by
    rw [hrel, show (-cubeRootOmega ^ 2) ^ 3 = -(cubeRootOmega ^ 3) ^ 2 by ring,
      cubeRootOmega_pow_three.1]
    norm_num
  refine ⟨?_, h3⟩
  rw [show sixthRootZeta ^ 6 = (sixthRootZeta ^ 3) ^ 2 by ring, h3]
  norm_num
/-- Cubic multiplicative character on $\mathbb{F}_7$ sending primitive root $3 \mapsto \omega$. -/
noncomputable def cubicCharF7 : MulChar (ZMod 7) ℂ := dlogMulChar (p := 7) (d := 3)
    (fun x : ZMod 7 => if x = 1 ∨ x = 6 then 0 else if x = 2 ∨ x = 5 then 2 else 1)
    (by decide) (by decide) cubeRootOmega cubeRootOmega_pow_three.1
/-- Sextic multiplicative character on $\mathbb{F}_7$ sending primitive root $3 \mapsto \zeta_6$. -/
noncomputable def sexticCharF7 : MulChar (ZMod 7) ℂ := dlogMulChar (p := 7) (d := 6)
    (fun x : ZMod 7 => if x = 1 then 0 else if x = 3 then 1 else if x = 2 then 2
      else if x = 6 then 3 else if x = 4 then 4 else 5)
    (by decide) (by decide) sixthRootZeta sixthRootZeta_pow_six.1
/-- Ground `JacobiCharacterPair 7` for $(\chi_{7, 3}, \chi_{7, 3})$. -/
noncomputable def cubicPairF7 : JacobiCharacterPair 7 :=
  { leftChar := cubicCharF7, rightChar := cubicCharF7 }
/-- Ground `JacobiCharacterPair 7` for $(\chi_{7, 6}, \chi_{7, 6})$. -/
noncomputable def sexticPairF7 : JacobiCharacterPair 7 :=
  { leftChar := sexticCharF7, rightChar := sexticCharF7 }
/-- Field projections and norm-square $|J_{\mathrm{W}}(\chi_{7, 3}, \chi_{7, 3})|^2 = 7$. -/
theorem cubicPairF7_fields_and_normSq :
    cubicPairF7.leftChar = cubicCharF7 ∧ cubicPairF7.rightChar = cubicCharF7 ∧
    Complex.normSq (pairWeilJacobiSum cubicPairF7) = 7 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu3 : IsUnit (3 : ZMod 7) := by decide +revert
  have hev3 : cubicCharF7 3 = cubeRootOmega :=
    dlogMulChar_eval_gen _ _ _ _ _ 3 (by decide +revert) (by decide +revert)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him_om : cubeRootOmega.im ≠ 0 := by
    unfold cubeRootOmega
    simp only [div_ofNat_im, add_im, neg_im, one_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linarith
  have h1 : cubicCharF7 ≠ 1 := mulChar_ne_one_of_im_ne_zero 3 hu3 (hev3 ▸ him_om)
  have h12 : pairProdChar cubicPairF7 ≠ 1 := by
    refine mulChar_ne_one_of_im_ne_zero 3 hu3 ?_
    change ((cubicCharF7 * cubicCharF7) 3).im ≠ 0
    rw [MulChar.mul_apply, hev3, show cubeRootOmega * cubeRootOmega = -cubeRootOmega - 1 by
      linear_combination cubeRootOmega_pow_three.2]
    simp only [sub_im, neg_im, one_im, sub_zero, neg_ne_zero]
    exact him_om
  exact ⟨rfl, rfl, @normSq_pairWeilJacobiSum 7 hp7 cubicPairF7 h1 h1 h12⟩
/-- Field projections and norm-square $|J_{\mathrm{W}}(\chi_{7, 6}, \chi_{7, 6})|^2 = 7$. -/
theorem sexticPairF7_fields_and_normSq :
    sexticPairF7.leftChar = sexticCharF7 ∧ sexticPairF7.rightChar = sexticCharF7 ∧
    Complex.normSq (pairWeilJacobiSum sexticPairF7) = 7 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu3 : IsUnit (3 : ZMod 7) := by decide +revert
  have hev3 : sexticCharF7 3 = sixthRootZeta :=
    dlogMulChar_eval_gen _ _ _ _ _ 3 (by decide +revert) (by decide +revert)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : sexticCharF7 ≠ 1 := by
    refine mulChar_ne_one_of_im_ne_zero 3 hu3 ?_
    rw [hev3]
    unfold sixthRootZeta
    simp only [div_ofNat_im, add_im, one_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linarith
  have h12 : pairProdChar sexticPairF7 ≠ 1 := by
    refine mulChar_ne_one_of_im_ne_zero 3 hu3 ?_
    change ((sexticCharF7 * sexticCharF7) 3).im ≠ 0
    have hrel : sixthRootZeta = -cubeRootOmega ^ 2 := by
      rw [show -cubeRootOmega ^ 2 = cubeRootOmega + 1 by
        linear_combination -cubeRootOmega_pow_three.2]
      unfold sixthRootZeta cubeRootOmega
      ring
    have hsq : sixthRootZeta * sixthRootZeta = cubeRootOmega := by
      rw [hrel, show (-cubeRootOmega ^ 2) * (-cubeRootOmega ^ 2) =
        cubeRootOmega ^ 3 * cubeRootOmega by ring, cubeRootOmega_pow_three.1, one_mul]
    rw [MulChar.mul_apply, hev3, hsq]
    unfold cubeRootOmega
    simp only [div_ofNat_im, add_im, neg_im, one_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linarith
  exact ⟨rfl, rfl, @normSq_pairWeilJacobiSum 7 hp7 sexticPairF7 h1 h1 h12⟩
/-- Quartic multiplicative character on $\mathbb{F}_{13}$ sending primitive root $2 \mapsto i$. -/
noncomputable def quarticCharF13 : MulChar (ZMod 13) ℂ := dlogMulChar (p := 13) (d := 4)
    (fun x : ZMod 13 => if x = 1 ∨ x = 3 ∨ x = 9 then 0 else if x = 2 ∨ x = 6 ∨ x = 5 then 1
      else if x = 4 ∨ x = 12 ∨ x = 10 then 2 else 3)
    (by decide) (by decide) Complex.I (by norm_num)
/-- Ground `JacobiCharacterPair 13` for $(\chi_{13, 4}, \chi_{13, 4})$. -/
noncomputable def quarticPairF13 : JacobiCharacterPair 13 :=
  { leftChar := quarticCharF13, rightChar := quarticCharF13 }
/-- Exact evaluation $J_{\mathrm{W}}(\chi_{13, 4}, \chi_{13, 4}) = -3 + 2i$ and $|J|^2 = 13$. -/
theorem quarticPairF13_fields_and_eval :
    quarticPairF13.leftChar = quarticCharF13 ∧ quarticPairF13.rightChar = quarticCharF13 ∧
    pairWeilJacobiSum quarticPairF13 = -3 + 2 * Complex.I ∧
    Complex.normSq (pairWeilJacobiSum quarticPairF13) = 13 := by
  have hj : jacobiSum quarticCharF13 quarticCharF13 = 3 - 2 * Complex.I := by
    unfold quarticCharF13
    rw [jacobiSum_quartic_gaussInt (p := 13) _ _ _ _ (a := 3) (b := -2) (by decide) (by decide)]
    push_cast
    ring
  have hw : pairWeilJacobiSum quarticPairF13 = -3 + 2 * Complex.I := by
    rw [pairWeilJacobiSum_apply]
    change weilJacobiSum quarticCharF13 quarticCharF13 = -3 + 2 * Complex.I
    rw [weilJacobiSum_eq_neg_jacobiSum, hj]
    ring
  refine ⟨rfl, rfl, hw, ?_⟩
  rw [hw, Complex.normSq_apply]
  norm_num
/-- Ground `StickelbergerExponent` for $m = 3, r = 1, s = 1$. -/
def stickelbergerExpMod3 : StickelbergerExponent := { modulus := 3, firstExp := 1, secondExp := 1 }
/-- Ground `StickelbergerExponent` for $m = 4, r = 1, s = 2$. -/
def stickelbergerExpMod4 : StickelbergerExponent := { modulus := 4, firstExp := 1, secondExp := 2 }
/-- Ground `StickelbergerExponent` for $m = 5, r = 1, s = 2$. -/
def stickelbergerExpMod5 : StickelbergerExponent := { modulus := 5, firstExp := 1, secondExp := 2 }
/-- Ground `StickelbergerExponent` for $m = 7, r = 1, s = 2$. -/
def stickelbergerExpMod7 : StickelbergerExponent := { modulus := 7, firstExp := 1, secondExp := 2 }
/-- All four ground `StickelbergerExponent` instances ($m = 3, 4, 5, 7$) are admissible. -/
theorem isFermatExponent_ground_moduli :
    IsFermatExponent stickelbergerExpMod3 ∧ IsFermatExponent stickelbergerExpMod4 ∧
    IsFermatExponent stickelbergerExpMod5 ∧ IsFermatExponent stickelbergerExpMod7 := by
  unfold IsFermatExponent stickelbergerExpMod3 stickelbergerExpMod4 stickelbergerExpMod5
    stickelbergerExpMod7
  decide
/-- Field projections across the four ground `StickelbergerExponent` realizations. -/
theorem stickelbergerExp_ground_fields :
    stickelbergerExpMod3.modulus = 3 ∧ stickelbergerExpMod4.firstExp = 1 ∧
    stickelbergerExpMod5.secondExp = 2 ∧ stickelbergerExpMod7.modulus = 7 := by decide
/-- Ground evaluations of CM-type cardinalities and Colmez's odd CM-type class functions. -/
theorem colmezCMClassFun_ground_values :
    (fermatCMType (m := 5) 1 2).card = 2 ∧ (fermatCMType (m := 7) 1 2).card = 3 ∧
      colmezCMClassFun 4 1 2 1 = 1 / 2 ∧ colmezCMClassFun 5 1 2 (-1) = -1 / 2 := by
  have hw4 : stickelbergerCarry (m := 4) 1 2 1 = 0 := by decide
  have hw5 : stickelbergerCarry (m := 5) 1 2 (-1) = 1 := by decide
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold colmezCMClassFun
    rw [hw4]
    norm_num
  · unfold colmezCMClassFun
    rw [hw5]
    norm_num

/-! ### 6. Sharpness and Boundary Counterexamples -/

/-- **Sharpness 1 ($\chi_1 \chi_2 = 1$)**: $|J_{\mathrm{W}}(\chi, \chi^{-1})|^2 = 1 \neq |F|$. -/
theorem normSq_weilJacobiSum_inv_sharp {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) : Complex.normSq (weilJacobiSum χ χ⁻¹) = 1 ∧
    Complex.normSq (weilJacobiSum χ χ⁻¹) ≠ (Fintype.card F : ℝ) := by
  classical
  rw [weilJacobiSum_inv_right hχ]
  have hu : IsUnit (-1 : F) := isUnit_one.neg
  obtain ⟨u, hu_eq⟩ := hu
  have hpow : (χ (u : F)) ^ Fintype.card Fˣ = 1 := by
    rw [← MulChar.pow_apply_coe, χ.pow_card_eq_one, MulChar.one_apply_coe]
  have hn1 : ‖χ (-1)‖ = 1 := hu_eq ▸ Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  have hsq : Complex.normSq (χ (-1)) = 1 := by rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
  exact ⟨hsq, by linarith [show (1 : ℝ) < Fintype.card F by exact_mod_cast Fintype.one_lt_card]⟩
/-- **Sharpness 2 (Even character $\varepsilon(-1) = +1$)**: $\widehat{b_a}(\varepsilon) = 0$. -/
theorem even_char_bernoulli_pairing_eq_zero {m a : ℕ} [NeZero m] (ha0 : 0 < a) (ham : a < m)
    {ε : DirichletCharacter ℂ m} (hε : ε.Even) : charFourierCoeff (firstBernoulliFun m a) ε = 0 :=
  charFourierCoeff_eq_zero_of_even (isOddClassFun_firstBernoulliFun ha0 ham).1 hε
/-- **Sharpness 3 ($r + s = m$ collapse)**: $\Phi_{r, m - r} = \emptyset$ and non-oddness. -/
theorem complementary_sum_collapses_cmType {m r : ℕ} [NeZero m] (hr0 : 0 < r) (hrm : r < m) :
    fermatCMType (m := m) r (m - r) = ∅ ∧
      (∀ k : (ZMod m)ˣ, colmezCMClassFun m r (m - r) k = -1 / 2) ∧
      colmezCMClassFun m r (m - r) ∉ oddClassSubmodule m := by
  have hcarry : ∀ k : (ZMod m)ˣ, stickelbergerCarry (m := m) r (m - r) k = 1 := fun k => by
    have hfrac := unitScaledFrac_add_sub_eq_stickelbergerCarry (m := m) r (m - r) k
    have hzero : unitScaledFrac k (r + (m - r)) = 0 := by
      rw [Nat.add_sub_of_le hrm.le]
      unfold unitScaledFrac zmodFrac
      simp
    have hneg_k : unitScaledFrac k (m - r) = unitScaledFrac (-k) r := by
      unfold unitScaledFrac
      rw [show ((m - r : ℕ) : ZMod m) = -(r : ZMod m) by
        rw [Nat.cast_sub hrm.le, ZMod.natCast_self, zero_sub], Units.val_neg, mul_neg, neg_mul]
    rw [hzero, hneg_k, unitScaledFrac_add_neg k hr0 hrm, sub_zero] at hfrac
    exact_mod_cast hfrac.symm
  have hempty : fermatCMType (m := m) r (m - r) = ∅ := by
    ext k
    simp [mem_fermatCMType_iff, hcarry k]
  have hconst : ∀ k : (ZMod m)ˣ, colmezCMClassFun m r (m - r) k = -1 / 2 := fun k => by
    unfold colmezCMClassFun
    rw [hcarry k]
    norm_num
  refine ⟨hempty, hconst, ?_⟩
  rw [mem_oddClassSubmodule_iff]
  intro hodd
  have h1 := hodd 1
  rw [hconst (-1), hconst 1] at h1
  norm_num at h1
/-- **Sharpness 4 ($m \nmid p - 1$ obstruction)**: no order-$m$ character on $\mathbb{F}_p$. -/
theorem mulChar_orderOf_ne_of_not_dvd {p m : ℕ} [Fact p.Prime] (hndvd : ¬ (m ∣ p - 1))
    (χ : MulChar (ZMod p) ℂ) : orderOf χ ≠ m ∧ ∀ ψ : MulChar (ZMod 3) ℂ, orderOf ψ ≠ 4 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hgen : ∀ {q d : ℕ} [Fact q.Prime], ¬ (d ∣ q - 1) → ∀ φ : MulChar (ZMod q) ℂ,
      orderOf φ ≠ d := fun {q d} hqp hnd φ hord => hnd <| by
    rw [← hord]
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hqp.out]
    exact orderOf_dvd_of_pow_eq_one (hcard ▸ φ.pow_card_eq_one)
  exact ⟨hgen hndvd χ, @hgen 3 4 hp3 (by decide)⟩
/-- Imprimitive odd Dirichlet character modulo $21 = 3 \cdot 7$ induced from modulo $3$. -/
noncomputable def oddCharMod21 : DirichletCharacter ℂ 21 :=
  DirichletCharacter.changeLevel (by decide : 3 ∣ 21)
    (dlogMulChar (p := 3) (d := 2) (fun x : ZMod 3 => if x = 1 then 0 else 1)
      (by decide) (by decide) (-1) (by norm_num))
/-- **Sharpness 5 (Imprimitive odd character mod $21$)**: $B_1(\overline{\varepsilon_{21}}) = 0$. -/
theorem imprimitive_oddCharMod21_bernoulli_eq_zero :
    oddCharMod21.Odd ∧ ¬ oddCharMod21.IsPrimitive ∧ firstBernoulliChar oddCharMod21 = 0 := by
  have hodd : oddCharMod21.Odd := by
    change oddCharMod21 ((-1 : (ZMod 21)ˣ) : ZMod 21) = -1
    unfold oddCharMod21
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd,
      show ZMod.cast ((-1 : (ZMod 21)ˣ) : ZMod 21) = (2 : ZMod 3) by decide]
    exact dlogMulChar_eval_gen _ _ _ _ _ 2 (by decide) (by decide)
  have hnprim : ¬ oddCharMod21.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    unfold oddCharMod21
    rw [DirichletCharacter.conductor_changeLevel]
    have hdvd := DirichletCharacter.conductor_dvd_level
      (dlogMulChar (p := 3) (d := 2) (fun x : ZMod 3 => if x = 1 then 0 else 1)
        (by decide) (by decide) (-1) (by norm_num))
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hb0 : firstBernoulliChar oddCharMod21 = 0 := by
    let sgn : (ZMod 21)ˣ → ℤ := fun k => if ZMod.cast (k : ZMod 21) = (1 : ZMod 3) then 1 else -1
    have heval : ∀ k : (ZMod 21)ˣ,
        starRingEnd ℂ (oddCharMod21 (k : ZMod 21)) = (sgn k : ℂ) := fun k => by
      unfold oddCharMod21
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, dlogMulChar_apply]
      have hy_unit : IsUnit (ZMod.cast (k : ZMod 21) : ZMod 3) := by
        simpa [ZMod.unitsMap_def] using (ZMod.unitsMap (by decide : 3 ∣ 21) k).isUnit
      have hcop : (ZMod.cast (k : ZMod 21) : ZMod 3).val.Coprime 3 := by
        rwa [← ZMod.natCast_zmod_val (ZMod.cast (k : ZMod 21) : ZMod 3),
          ZMod.isUnit_iff_coprime] at hy_unit
      rw [ite_eq_left hcop]
      rcases (by decide +revert :
          ZMod.cast (k : ZMod 21) = (0 : ZMod 3) ∨ ZMod.cast (k : ZMod 21) = (1 : ZMod 3) ∨
          ZMod.cast (k : ZMod 21) = (2 : ZMod 3)) with hy | hy | hy
      · exfalso
        rw [hy] at hcop
        exact (by decide : ¬ (0 : ZMod 3).val.Coprime 3) hcop
      · simp [sgn, hy]
      · have h21 : (2 : ZMod 3) ≠ 1 := by decide
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        simp [sgn, hy, h21, hv1]
    unfold firstBernoulliChar
    simp_rw [heval]
    have hsum_int : (∑ k : (ZMod 21)ˣ, ((k : ZMod 21).val : ℤ) * sgn k) = 0 := by decide
    have hcast_sum : (∑ k : (ZMod 21)ˣ, (((k : ZMod 21).val : ℕ) : ℂ) * (sgn k : ℂ)) =
        ((∑ k : (ZMod 21)ˣ, ((k : ZMod 21).val : ℤ) * sgn k : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      push_cast
      rfl
    rw [hcast_sum, hsum_int, Int.cast_zero, mul_zero]
  exact ⟨hodd, hnprim, hb0⟩
/-- Positive parity and vanishing Bernoulli-sum evaluation for `oddCharMod21`. -/
theorem oddCharMod21_odd_and_bernoulli :
    oddCharMod21.Odd ∧ firstBernoulliChar oddCharMod21 = 0 :=
  ⟨imprimitive_oddCharMod21_bernoulli_eq_zero.1, imprimitive_oddCharMod21_bernoulli_eq_zero.2.2⟩

end NumberTheory.LFunctions.JacobiHeckeChar
