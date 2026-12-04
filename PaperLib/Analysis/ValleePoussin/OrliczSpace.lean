module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import PaperLib.Analysis.SequenceSpace.Solidity
public import PaperLib.Analysis.ValleePoussin.Mean

import Mathlib.Tactic.Positivity

/-!
# Generalized de la Vallée-Poussin Orlicz Sequence Spaces

This module defines the generalized de la Vallée-Poussin Orlicz means `ValleePoussin.vpOrliczMean`
and sequence spaces `[V, λ, M, p]₀`, `[V, λ, M, p]`, and `[V, λ, M, p]_∞`
(`ValleePoussin.MemVpOrliczZero`, `ValleePoussin.MemVpOrliczConv`,
`ValleePoussin.MemVpOrliczBounded`) over arbitrary seminormed spaces `E`, establishes their
`𝕜`-submodule structures `vpOrliczZeroSubmodule`, `vpOrliczConvSubmodule`, and
`vpOrliczBoundedSubmodule` for arbitrary positive exponents `p : ℕ → ℝ` without boundedness
assumptions, and proves solidity and monotonicity of `[V, λ, M, p]₀` and `[V, λ, M, p]_∞`.

## Main declarations

* `ValleePoussin.vpOrliczMean`, `ValleePoussin.vpOrliczMean_zero`,
  `ValleePoussin.vpOrliczMean_nonneg`, `ValleePoussin.vpOrliczMean_neg`,
  `ValleePoussin.vpOrliczMean_mono`, `ValleePoussin.vpOrliczMean_anti_radius`,
  `ValleePoussin.vpOrliczMean_smul_norm`, `ValleePoussin.vpOrliczMean_add_le_sum`,
  `ValleePoussin.vpOrliczMean_add_le_two_max`.
* `ValleePoussin.MemVpOrliczZero`, `ValleePoussin.MemVpOrliczConv`,
  `ValleePoussin.MemVpOrliczBounded`, closure laws, `of_norm_le`, `vpOrliczZeroSubmodule`,
  `vpOrliczConvSubmodule`, `vpOrliczBoundedSubmodule`, and lattice inclusions.
* `ValleePoussin.isSolidSeqSpace_memVpOrliczZero`,
  `ValleePoussin.isMonotoneSeqSpace_memVpOrliczZero`,
  `ValleePoussin.isSolidSeqSpace_memVpOrliczBounded`,
  `ValleePoussin.isMonotoneSeqSpace_memVpOrliczBounded`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace ValleePoussin

/-! ### Generalized de la Vallée-Poussin Orlicz means -/

section VpOrliczMean

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The `n`-th generalized de la Vallée-Poussin Orlicz mean
`(lam n)⁻¹ * ∑ k ∈ block n, (M (‖x k‖ / ρ)) ^ (p k)`. -/
noncomputable def vpOrliczMean (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (ρ : ℝ) (x : ℕ → E) (n : ℕ) : ℝ :=
  (lam n)⁻¹ * ∑ k ∈ block n, (M (‖x k‖ / ρ)) ^ (p k)

theorem vpOrliczMean_def (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (ρ : ℝ) (x : ℕ → E) (n : ℕ) :
    vpOrliczMean block lam M p ρ x n = (lam n)⁻¹ * ∑ k ∈ block n, (M (‖x k‖ / ρ)) ^ (p k) := rfl

@[simp, grind =] theorem vpOrliczMean_zero (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) (ρ : ℝ) (n : ℕ) :
    vpOrliczMean block lam M p ρ (0 : ℕ → E) n = 0 := by simp [vpOrliczMean, Real.zero_rpow (hp _)]

/-- Nonnegativity of `vpOrliczMean` whenever `0 ≤ lam n` and `0 ≤ ρ`. -/
theorem vpOrliczMean_nonneg {lam : ℕ → ℝ} {n : ℕ} (hlam : 0 ≤ lam n)
    (block : ℕ → Finset ℕ) (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (x : ℕ → E) : 0 ≤ vpOrliczMean block lam M p ρ x n :=
  mul_nonneg (inv_nonneg.2 hlam)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (M.nonneg (div_nonneg (norm_nonneg _) hρ)) _)

@[simp, grind =] theorem vpOrliczMean_neg (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (ρ : ℝ) (x : ℕ → E) (n : ℕ) :
    vpOrliczMean block lam M p ρ (-x) n = vpOrliczMean block lam M p ρ x n := by
  simp [vpOrliczMean]

/-- Blockwise coordinate domination for `vpOrliczMean`. -/
theorem vpOrliczMean_mono {F : Type*} [SeminormedAddCommGroup F] {lam : ℕ → ℝ} {n : ℕ}
    (hlam : 0 ≤ lam n) (block : ℕ → Finset ℕ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℕ → E} {y : ℕ → F}
    (hxy : ∀ k ∈ block n, ‖x k‖ ≤ ‖y k‖) :
    vpOrliczMean block lam M p ρ x n ≤ vpOrliczMean block lam M p ρ y n := by
  rw [vpOrliczMean_def, vpOrliczMean_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (inv_nonneg.2 hlam)
  have hM := M.monotoneOn (div_nonneg (norm_nonneg (x k)) hρ) (div_nonneg (norm_nonneg (y k)) hρ)
    (div_le_div_of_nonneg_right (hxy k hk) hρ)
  exact Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ)) hM (hp k)

/-- Antitonicity of `vpOrliczMean` in the radius parameter `ρ > 0`. -/
theorem vpOrliczMean_anti_radius {lam : ℕ → ℝ} {n : ℕ} (hlam : 0 ≤ lam n)
    (block : ℕ → Finset ℕ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (x : ℕ → E) :
    vpOrliczMean block lam M p ρ₂ x n ≤ vpOrliczMean block lam M p ρ₁ x n := by
  rw [vpOrliczMean_def, vpOrliczMean_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 hlam)
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  have hM := M.monotoneOn (div_nonneg (norm_nonneg (x k)) hρ₂.le)
    (div_nonneg (norm_nonneg (x k)) hρ₁.le)
    (div_le_div_of_nonneg_left (norm_nonneg (x k)) hρ₁ hρ)
  exact Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg (x k)) hρ₂.le)) hM (hp k)

/-- Exact scaling identity for `vpOrliczMean` under nonzero scalar multiplication. -/
theorem vpOrliczMean_smul_norm {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ)
    {c : 𝕜} (hc : c ≠ 0) (ρ : ℝ) (x : ℕ → E) (n : ℕ) :
    vpOrliczMean block lam M p (‖c‖ * ρ) (c • x) n = vpOrliczMean block lam M p ρ x n := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [vpOrliczMean_def, vpOrliczMean_def]
  refine congrArg ((lam n)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Pi.smul_apply, norm_smul, mul_div_mul_left _ _ hc_pos.ne']

/-- Convex-combination subadditivity of `vpOrliczMean` without any upper bound on `p`. -/
theorem vpOrliczMean_add_le_sum {lam : ℕ → ℝ} {n : ℕ} (hlam : 0 ≤ lam n)
    (block : ℕ → Finset ℕ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x y : ℕ → E) :
    vpOrliczMean block lam M p (r₁ + r₂) (x + y) n ≤
      vpOrliczMean block lam M p r₁ x n + vpOrliczMean block lam M p r₂ y n := by
  have hr : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hθ₁ : 0 ≤ r₁ / (r₁ + r₂) := div_nonneg hr₁.le hr.le
  have hθ₂ : 0 ≤ r₂ / (r₁ + r₂) := div_nonneg hr₂.le hr.le
  have hθ_sum : r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) = 1 := by rw [← add_div, div_self hr.ne']
  rw [vpOrliczMean_def, vpOrliczMean_def, vpOrliczMean_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 hlam)
  have hnorm : ‖(x + y) k‖ / (r₁ + r₂) ≤
      (r₁ / (r₁ + r₂)) * (‖x k‖ / r₁) + (r₂ / (r₁ + r₂)) * (‖y k‖ / r₂) :=
    (div_le_div_of_nonneg_right (norm_add_le (x k) (y k)) hr.le).trans_eq (by
      field_simp [hr₁.ne', hr₂.ne', hr.ne'])
  have hM1 := M.monotoneOn (div_nonneg (norm_nonneg ((x + y) k)) hr.le)
    (add_nonneg (mul_nonneg hθ₁ (div_nonneg (norm_nonneg (x k)) hr₁.le))
      (mul_nonneg hθ₂ (div_nonneg (norm_nonneg (y k)) hr₂.le))) hnorm
  have hM2 := M.convex_comb_le hθ₁ hθ₂ hθ_sum (div_nonneg (norm_nonneg (x k)) hr₁.le)
    (div_nonneg (norm_nonneg (y k)) hr₂.le)
  set a : ℝ := M (‖x k‖ / r₁); set b : ℝ := M (‖y k‖ / r₂)
  have ha0 : 0 ≤ a := M.nonneg (div_nonneg (norm_nonneg (x k)) hr₁.le)
  have hb0 : 0 ≤ b := M.nonneg (div_nonneg (norm_nonneg (y k)) hr₂.le)
  have hM3 : (r₁ / (r₁ + r₂)) * a + (r₂ / (r₁ + r₂)) * b ≤ max a b := by
    have hmul := add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) hθ₁)
      (mul_le_mul_of_nonneg_left (le_max_right a b) hθ₂)
    rwa [← add_mul, hθ_sum, one_mul] at hmul
  have hpow := Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg ((x + y) k)) hr.le))
    ((hM1.trans hM2).trans hM3) (hp k)
  rcases le_total a b with hab | hba
  · exact hpow.trans (by rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha0 (p k)])
  · exact hpow.trans (by rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb0 (p k)])

/-- Symmetric max-radius subadditivity of `vpOrliczMean` for `2 * max ρ₁ ρ₂`. -/
theorem vpOrliczMean_add_le_two_max {lam : ℕ → ℝ} {n : ℕ} (hlam : 0 ≤ lam n)
    (block : ℕ → Finset ℕ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (x y : ℕ → E) :
    vpOrliczMean block lam M p (2 * max ρ₁ ρ₂) (x + y) n ≤
      vpOrliczMean block lam M p ρ₁ x n + vpOrliczMean block lam M p ρ₂ y n := by
  have hle : max ρ₁ ρ₂ + max ρ₁ ρ₂ = 2 * max ρ₁ ρ₂ := by ring
  have hsum := vpOrliczMean_add_le_sum hlam block M hp (lt_of_lt_of_le hρ₁ (le_max_left ρ₁ ρ₂))
    (lt_of_lt_of_le hρ₂ (le_max_right ρ₁ ρ₂)) x y
  rw [hle] at hsum
  exact hsum.trans (add_le_add
    (vpOrliczMean_anti_radius hlam block M hp hρ₁ (le_max_left ρ₁ ρ₂) x)
    (vpOrliczMean_anti_radius hlam block M hp hρ₂ (le_max_right ρ₁ ρ₂) y))

end VpOrliczMean

/-! ### Generalized de la Vallée-Poussin Orlicz sequence spaces -/

section VpOrliczSpaces

variable {E : Type*} [SeminormedAddCommGroup E]

section VpOrliczPreds

variable (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
  (p : ℕ → ℝ) (x : ℕ → E)

/-- Null generalized de la Vallée-Poussin Orlicz sequence space `[V, λ, M, p]₀`. -/
def MemVpOrliczZero : Prop :=
  ∃ ρ > (0 : ℝ), Tendsto (vpOrliczMean block lam M p ρ x) atTop (𝓝 0)

theorem memVpOrliczZero_def : MemVpOrliczZero block lam M p x ↔
    ∃ ρ > (0 : ℝ), Tendsto (vpOrliczMean block lam M p ρ x) atTop (𝓝 0) := Iff.rfl

@[simp, grind =] theorem memVpOrliczZero_iff : MemVpOrliczZero block lam M p x ↔
    ∃ ρ > (0 : ℝ), Tendsto (vpOrliczMean block lam M p ρ x) atTop (𝓝 0) := Iff.rfl

/-- Convergent generalized de la Vallée-Poussin Orlicz sequence space `[V, λ, M, p]`. -/
def MemVpOrliczConv : Prop := ∃ l : E, MemVpOrliczZero block lam M p fun k ↦ x k - l

theorem memVpOrliczConv_def : MemVpOrliczConv block lam M p x ↔
    ∃ l : E, MemVpOrliczZero block lam M p fun k ↦ x k - l := Iff.rfl

@[simp, grind =] theorem memVpOrliczConv_iff : MemVpOrliczConv block lam M p x ↔
    ∃ l : E, ∃ ρ > (0 : ℝ),
      Tendsto (vpOrliczMean block lam M p ρ fun k ↦ x k - l) atTop (𝓝 0) := Iff.rfl

/-- Bounded generalized de la Vallée-Poussin Orlicz sequence space `[V, λ, M, p]_∞`. -/
def MemVpOrliczBounded : Prop :=
  ∃ ρ > (0 : ℝ), BddAbove (Set.range (vpOrliczMean block lam M p ρ x))

theorem memVpOrliczBounded_def : MemVpOrliczBounded block lam M p x ↔
    ∃ ρ > (0 : ℝ), BddAbove (Set.range (vpOrliczMean block lam M p ρ x)) := Iff.rfl

@[simp, grind =] theorem memVpOrliczBounded_iff : MemVpOrliczBounded block lam M p x ↔
    ∃ ρ > (0 : ℝ), BddAbove (Set.range (vpOrliczMean block lam M p ρ x)) := Iff.rfl

end VpOrliczPreds

section VpOrliczZeroOps

variable (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (M : PaperLib.MusielakOrliczSeq.OrliczFun)

/-- The zero sequence belongs to `[V, λ, M, p]₀` whenever `∀ k, p k ≠ 0`. -/
theorem MemVpOrliczZero.zero {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) :
    MemVpOrliczZero block lam M p (0 : ℕ → E) :=
  ⟨1, zero_lt_one, by
    rw [show vpOrliczMean block lam M p 1 (0 : ℕ → E) = fun _ ↦ 0 from
      funext (vpOrliczMean_zero block lam M hp 1)]
    exact tendsto_const_nhds⟩

/-- Every sequence in `[V, λ, M, p]₀` belongs to `[V, λ, M, p]`. -/
theorem MemVpOrliczZero.memVpOrliczConv {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} {x : ℕ → E}
    (hx : MemVpOrliczZero block lam M p x) : MemVpOrliczConv block lam M p x :=
  ⟨0, by simpa only [sub_zero] using hx⟩

/-- Every sequence in `[V, λ, M, p]₀` belongs to `[V, λ, M, p]_∞`. -/
theorem MemVpOrliczZero.memVpOrliczBounded {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} {x : ℕ → E}
    (hx : MemVpOrliczZero block lam M p x) : MemVpOrliczBounded block lam M p x := by
  obtain ⟨ρ, hρ, ht⟩ := hx; exact ⟨ρ, hρ, ht.isBoundedUnder_le.bddAbove_range⟩

/-- The zero sequence belongs to `[V, λ, M, p]` whenever `∀ k, p k ≠ 0`. -/
theorem MemVpOrliczConv.zero {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) :
    MemVpOrliczConv block lam M p (0 : ℕ → E) :=
  (MemVpOrliczZero.zero block lam M hp).memVpOrliczConv

/-- The zero sequence belongs to `[V, λ, M, p]_∞` whenever `∀ k, p k ≠ 0`. -/
theorem MemVpOrliczBounded.zero {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) :
    MemVpOrliczBounded block lam M p (0 : ℕ → E) :=
  (MemVpOrliczZero.zero block lam M hp).memVpOrliczBounded

/-- Every constant sequence belongs to `[V, λ, M, p]` whenever `∀ k, p k ≠ 0`. -/
theorem memVpOrliczConv_const {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) (c : E) :
    MemVpOrliczConv block lam M p fun _ ↦ c :=
  ⟨c, by
    rw [show (fun _ : ℕ ↦ c - c) = (0 : ℕ → E) by ext; simp]
    exact MemVpOrliczZero.zero block lam M hp⟩

end VpOrliczZeroOps

section VpOrliczClosure

variable {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
  {x y : ℕ → E}

/-- `[V, λ, M, p]₀` is closed under negation. -/
theorem MemVpOrliczZero.neg (hx : MemVpOrliczZero block lam M p x) :
    MemVpOrliczZero block lam M p (-x) := by
  obtain ⟨ρ, hρ, ht⟩ := hx; exact ⟨ρ, hρ, by rwa [funext (vpOrliczMean_neg block lam M p ρ x)]⟩

/-- `[V, λ, M, p]₀` is closed under addition for arbitrary positive `p` and nonnegative `lam`. -/
theorem MemVpOrliczZero.add (hlam : ∀ n, 0 ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczZero block lam M p x) (hy : MemVpOrliczZero block lam M p y) :
    MemVpOrliczZero block lam M p (x + y) := by
  obtain ⟨ρ₁, hρ₁, ht₁⟩ := hx; obtain ⟨ρ₂, hρ₂, ht₂⟩ := hy
  refine ⟨2 * max ρ₁ ρ₂, by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht₁.add ht₂)
    (fun n ↦ vpOrliczMean_nonneg (hlam n) block M p (by positivity) _)
    (fun n ↦ vpOrliczMean_add_le_two_max (hlam n) block M (fun k ↦ (hp k).le) hρ₁ hρ₂ x y)⟩

/-- `[V, λ, M, p]₀` is closed under subtraction. -/
theorem MemVpOrliczZero.sub (hlam : ∀ n, 0 ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczZero block lam M p x) (hy : MemVpOrliczZero block lam M p y) :
    MemVpOrliczZero block lam M p (x - y) := by rw [sub_eq_add_neg]; exact hx.add hlam hp hy.neg

/-- `[V, λ, M, p]₀` is closed under scalar multiplication over any normed field `𝕜`. -/
theorem MemVpOrliczZero.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : ∀ k, 0 < p k)
    (c : 𝕜) (hx : MemVpOrliczZero block lam M p x) : MemVpOrliczZero block lam M p (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemVpOrliczZero.zero block lam M (fun k ↦ (hp k).ne')
  · obtain ⟨ρ, hρ, ht⟩ := hx
    refine ⟨‖c‖ * ρ, mul_pos (norm_pos_iff.2 hc) hρ, ?_⟩
    simpa only [funext (vpOrliczMean_smul_norm block lam M p hc ρ x)] using ht

/-- Coordinatewise norm domination preserves `[V, λ, M, p]₀`. -/
theorem MemVpOrliczZero.of_norm_le {F : Type*} [SeminormedAddCommGroup F] (hlam : ∀ n, 0 ≤ lam n)
    (hp : ∀ k, 0 < p k) {y : ℕ → F} (hxy : ∀ k, ‖x k‖ ≤ ‖y k‖)
    (hy : MemVpOrliczZero block lam M p y) : MemVpOrliczZero block lam M p x := by
  obtain ⟨ρ, hρ, ht⟩ := hy
  refine ⟨ρ, hρ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n ↦ vpOrliczMean_nonneg (hlam n) block M p hρ.le x)
    (fun n ↦ vpOrliczMean_mono (hlam n) block M (fun k ↦ (hp k).le) hρ.le fun k _ ↦ hxy k)⟩

/-- `[V, λ, M, p]` is closed under negation. -/
theorem MemVpOrliczConv.neg (hx : MemVpOrliczConv block lam M p x) :
    MemVpOrliczConv block lam M p (-x) := by
  obtain ⟨l, hl⟩ := hx; refine ⟨-l, ?_⟩
  rw [show (fun k ↦ (-x) k - -l) = -(fun k ↦ x k - l) by ext k; simp only [Pi.neg_apply]; abel]
  exact hl.neg

/-- `[V, λ, M, p]` is closed under addition for arbitrary positive `p` and nonnegative `lam`. -/
theorem MemVpOrliczConv.add (hlam : ∀ n, 0 ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczConv block lam M p x) (hy : MemVpOrliczConv block lam M p y) :
    MemVpOrliczConv block lam M p (x + y) := by
  obtain ⟨lx, hlx⟩ := hx; obtain ⟨ly, hly⟩ := hy; refine ⟨lx + ly, ?_⟩
  rw [show (fun k ↦ (x + y) k - (lx + ly)) = (fun k ↦ x k - lx) + (fun k ↦ y k - ly) by
    ext k; simp only [Pi.add_apply]; abel]
  exact hlx.add hlam hp hly

/-- `[V, λ, M, p]` is closed under subtraction. -/
theorem MemVpOrliczConv.sub (hlam : ∀ n, 0 ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczConv block lam M p x) (hy : MemVpOrliczConv block lam M p y) :
    MemVpOrliczConv block lam M p (x - y) := by rw [sub_eq_add_neg]; exact hx.add hlam hp hy.neg

/-- `[V, λ, M, p]` is closed under scalar multiplication over any normed field `𝕜`. -/
theorem MemVpOrliczConv.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : ∀ k, 0 < p k)
    (c : 𝕜) (hx : MemVpOrliczConv block lam M p x) : MemVpOrliczConv block lam M p (c • x) := by
  obtain ⟨l, hl⟩ := hx; refine ⟨c • l, ?_⟩
  rw [show (fun k ↦ (c • x) k - c • l) = c • (fun k ↦ x k - l) by ext k; simp [smul_sub]]
  exact hl.smul hp c

/-- `[V, λ, M, p]_∞` is closed under negation. -/
theorem MemVpOrliczBounded.neg (hx : MemVpOrliczBounded block lam M p x) :
    MemVpOrliczBounded block lam M p (-x) := by
  obtain ⟨ρ, hρ, hB⟩ := hx; exact ⟨ρ, hρ, by rwa [funext (vpOrliczMean_neg block lam M p ρ x)]⟩

/-- `[V, λ, M, p]_∞` is closed under addition for arbitrary positive `p` and nonnegative `lam`. -/
theorem MemVpOrliczBounded.add (hlam : ∀ n, 0 ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczBounded block lam M p x) (hy : MemVpOrliczBounded block lam M p y) :
    MemVpOrliczBounded block lam M p (x + y) := by
  obtain ⟨ρ₁, hρ₁, Bx, hBx⟩ := hx; obtain ⟨ρ₂, hρ₂, By, hBy⟩ := hy
  refine ⟨2 * max ρ₁ ρ₂, by positivity, Bx + By, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (vpOrliczMean_add_le_two_max (hlam n) block M (fun k ↦ (hp k).le) hρ₁ hρ₂ x y).trans
    (add_le_add (hBx ⟨n, rfl⟩) (hBy ⟨n, rfl⟩))

/-- `[V, λ, M, p]_∞` is closed under subtraction. -/
theorem MemVpOrliczBounded.sub (hlam : ∀ n, 0 ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczBounded block lam M p x) (hy : MemVpOrliczBounded block lam M p y) :
    MemVpOrliczBounded block lam M p (x - y) := by rw [sub_eq_add_neg]; exact hx.add hlam hp hy.neg

/-- `[V, λ, M, p]_∞` is closed under scalar multiplication over any normed field `𝕜`. -/
theorem MemVpOrliczBounded.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : ∀ k, 0 < p k)
    (c : 𝕜) (hx : MemVpOrliczBounded block lam M p x) :
    MemVpOrliczBounded block lam M p (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemVpOrliczBounded.zero block lam M (fun k ↦ (hp k).ne')
  · obtain ⟨ρ, hρ, hB⟩ := hx
    refine ⟨‖c‖ * ρ, mul_pos (norm_pos_iff.2 hc) hρ, ?_⟩
    simpa only [funext (vpOrliczMean_smul_norm block lam M p hc ρ x)] using hB

/-- Coordinatewise norm domination preserves `[V, λ, M, p]_∞`. -/
theorem MemVpOrliczBounded.of_norm_le {F : Type*} [SeminormedAddCommGroup F] (hlam : ∀ n, 0 ≤ lam n)
    (hp : ∀ k, 0 < p k) {y : ℕ → F} (hxy : ∀ k, ‖x k‖ ≤ ‖y k‖)
    (hy : MemVpOrliczBounded block lam M p y) : MemVpOrliczBounded block lam M p x := by
  obtain ⟨ρ, hρ, B, hB⟩ := hy; refine ⟨ρ, hρ, B, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (vpOrliczMean_mono (hlam n) block M (fun k ↦ (hp k).le) hρ.le
    fun k _ ↦ hxy k).trans (hB ⟨n, rfl⟩)

/-- Every constant sequence belongs to `[V, λ, M, p]_∞` whenever `∀ n, 0 ≤ lam n`,
`∀ n, ((block n).card : ℝ) ≤ lam n`, and `∀ k, 0 < p k`. -/
theorem memVpOrliczBounded_const (hlam : ∀ n, 0 ≤ lam n)
    (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n) (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    (hp : ∀ k, 0 < p k) (c : E) : MemVpOrliczBounded block lam M p fun _ ↦ c := by
  have hinv_pos : 0 < M.inv 1 := M.inv_pos_of_pos zero_lt_one
  set ρ : ℝ := max 1 (‖c‖ / M.inv 1)
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiv_le : ‖c‖ / ρ ≤ M.inv 1 := by
    rw [div_le_iff₀ hρ]
    have h2 : ‖c‖ ≤ ρ * M.inv 1 := (div_le_iff₀ hinv_pos).1 (le_max_right _ _)
    linarith
  have hM_le : M (‖c‖ / ρ) ≤ 1 :=
    (M.le_inv_iff zero_le_one (div_nonneg (norm_nonneg c) hρ.le)).1 hdiv_le
  refine ⟨ρ, hρ, 1, ?_⟩; rintro _ ⟨n, rfl⟩; rw [vpOrliczMean_def]
  have hterm : ∀ k ∈ block n, (M (‖c‖ / ρ)) ^ (p k) ≤ 1 := fun k _ ↦
    Real.rpow_le_one (M.nonneg (div_nonneg (norm_nonneg c) hρ.le)) hM_le (hp k).le
  calc (lam n)⁻¹ * ∑ k ∈ block n, (M (‖c‖ / ρ)) ^ (p k)
      ≤ (lam n)⁻¹ * ∑ _k ∈ block n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.2 (hlam n))
    _ = (lam n)⁻¹ * ((block n).card : ℝ) := by simp
    _ ≤ 1 := inv_mul_le_one_of_le₀ (hcard n) (hlam n)

/-- Every sequence in `[V, λ, M, p]` belongs to `[V, λ, M, p]_∞`. -/
theorem MemVpOrliczConv.memVpOrliczBounded (hlam : ∀ n, 0 ≤ lam n)
    (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n) (hp : ∀ k, 0 < p k)
    (hx : MemVpOrliczConv block lam M p x) : MemVpOrliczBounded block lam M p x := by
  obtain ⟨l, hl⟩ := hx
  rw [show x = (fun k ↦ x k - l) + (fun _ ↦ l) by ext k; simp only [Pi.add_apply]; abel]
  exact hl.memVpOrliczBounded.add hlam hp (memVpOrliczBounded_const hlam hcard M hp l)

end VpOrliczClosure
end VpOrliczSpaces

/-! ### Submodules and solidity / monotonicity -/

section SubmodulesAndSolidity

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  (block : ℕ → Finset ℕ) (lam : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n)
  (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (hp : ∀ k, 0 < p k)

/-- The `𝕜`-submodule `[V, λ, M, p]₀` of `ℕ → E`. -/
def vpOrliczZeroSubmodule : Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpOrliczZero block lam M p x}, fun hx hy ↦ hx.add hlam hp hy⟩,
      MemVpOrliczZero.zero block lam M fun k ↦ (hp k).ne'⟩, fun c _ hx ↦ hx.smul hp c⟩

/-- The `𝕜`-submodule `[V, λ, M, p]` of `ℕ → E`. -/
def vpOrliczConvSubmodule : Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpOrliczConv block lam M p x}, fun hx hy ↦ hx.add hlam hp hy⟩,
      MemVpOrliczConv.zero block lam M fun k ↦ (hp k).ne'⟩, fun c _ hx ↦ hx.smul hp c⟩

/-- The `𝕜`-submodule `[V, λ, M, p]_∞` of `ℕ → E`. -/
def vpOrliczBoundedSubmodule : Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpOrliczBounded block lam M p x}, fun hx hy ↦ hx.add hlam hp hy⟩,
      MemVpOrliczBounded.zero block lam M fun k ↦ (hp k).ne'⟩, fun c _ hx ↦ hx.smul hp c⟩

variable {𝕜 E block lam hlam M p hp}

@[simp, grind =] theorem mem_vpOrliczZeroSubmodule_iff {x : ℕ → E} :
    x ∈ vpOrliczZeroSubmodule 𝕜 E block lam hlam M p hp ↔ MemVpOrliczZero block lam M p x :=
  Iff.rfl

@[simp, grind =] theorem mem_vpOrliczConvSubmodule_iff {x : ℕ → E} :
    x ∈ vpOrliczConvSubmodule 𝕜 E block lam hlam M p hp ↔ MemVpOrliczConv block lam M p x :=
  Iff.rfl

@[simp, grind =] theorem mem_vpOrliczBoundedSubmodule_iff {x : ℕ → E} :
    x ∈ vpOrliczBoundedSubmodule 𝕜 E block lam hlam M p hp ↔
      MemVpOrliczBounded block lam M p x := Iff.rfl

/-- Inclusion `[V, λ, M, p]₀ ≤ [V, λ, M, p]` in the submodule lattice of `ℕ → E`. -/
theorem vpOrliczZeroSubmodule_le_vpOrliczConvSubmodule :
    vpOrliczZeroSubmodule 𝕜 E block lam hlam M p hp ≤
      vpOrliczConvSubmodule 𝕜 E block lam hlam M p hp := fun _ hx ↦ hx.memVpOrliczConv

/-- Inclusion `[V, λ, M, p] ≤ [V, λ, M, p]_∞` in the submodule lattice of `ℕ → E`. -/
theorem vpOrliczConvSubmodule_le_vpOrliczBoundedSubmodule
    (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n) :
    vpOrliczConvSubmodule 𝕜 E block lam hlam M p hp ≤
      vpOrliczBoundedSubmodule 𝕜 E block lam hlam M p hp :=
  fun _ hx ↦ hx.memVpOrliczBounded hlam hcard hp

end SubmodulesAndSolidity

section Solidity

variable {𝕜 : Type*} [NormedField 𝕜] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
  {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}

/-- The null space `[V, λ, M, p]₀` over `𝕜` is a solid sequence space. -/
theorem isSolidSeqSpace_memVpOrliczZero (hlam : ∀ n, 0 ≤ lam n)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (hp : ∀ k, 0 < p k) :
    SequenceSpace.IsSolidSeqSpace {x : ℕ → 𝕜 | MemVpOrliczZero block lam M p x} :=
  fun _ hx _ ha ↦ MemVpOrliczZero.of_norm_le hlam hp
    (fun k ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha k)) hx

/-- The null space `[V, λ, M, p]₀` over `𝕜` is a monotone sequence space. -/
theorem isMonotoneSeqSpace_memVpOrliczZero (hlam : ∀ n, 0 ≤ lam n)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (hp : ∀ k, 0 < p k) :
    SequenceSpace.IsMonotoneSeqSpace {x : ℕ → 𝕜 | MemVpOrliczZero block lam M p x} :=
  (isSolidSeqSpace_memVpOrliczZero hlam M hp).isMonotone

/-- The bounded space `[V, λ, M, p]_∞` over `𝕜` is a solid sequence space. -/
theorem isSolidSeqSpace_memVpOrliczBounded (hlam : ∀ n, 0 ≤ lam n)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (hp : ∀ k, 0 < p k) :
    SequenceSpace.IsSolidSeqSpace {x : ℕ → 𝕜 | MemVpOrliczBounded block lam M p x} :=
  fun _ hx _ ha ↦ MemVpOrliczBounded.of_norm_le hlam hp
    (fun k ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha k)) hx

/-- The bounded space `[V, λ, M, p]_∞` over `𝕜` is a monotone sequence space. -/
theorem isMonotoneSeqSpace_memVpOrliczBounded (hlam : ∀ n, 0 ≤ lam n)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) (hp : ∀ k, 0 < p k) :
    SequenceSpace.IsMonotoneSeqSpace {x : ℕ → 𝕜 | MemVpOrliczBounded block lam M p x} :=
  (isSolidSeqSpace_memVpOrliczBounded hlam M hp).isMonotone

end Solidity

end ValleePoussin
