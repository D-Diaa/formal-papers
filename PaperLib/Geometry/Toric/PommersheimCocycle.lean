module

public import PaperLib.Geometry.Toric.ToddSeries

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pommersheim's Todd Cocycle Theorem and Dedekind-Cone Integrality

Unconditional proof under standard Lean axioms of Pommersheim's cone cocycle theorem for the
complex normalized Todd
function `normalizedToddComplex` and the rational Todd function `toddRatFunctionS`, together with
the Fulton unimodular Todd decompositions, `S_q`-integrality of the inner Todd sum, and
unconditional integrality of `d_{N, d + 1} * coneToddPoly (dedekindCone ...) N`.

## Main declarations

- `TauCeti.Toric.flippedDualCone`, `TauCeti.Toric.hasSum_normalizedToddComplex_flippedDualCone`:
  half-open flipped dual-cone lattice-point expansion of `normalizedToddComplex` off the facet
  hyperplanes.
- `TauCeti.Toric.normalizedToddComplex_cocycle`: Pommersheim's meromorphic Todd cocycle identity
  for salient `(n + 1)`-cones.
- `TauCeti.Toric.toddRatFunctionS_cocycle`,
  `TauCeti.Toric.isAlternatingConeCocycle_toddRatFunctionS`: Pommersheim's rational Todd cocycle
  theorem (`IsAlternatingConeCocycle (fun C ↦ toddRatFunctionS C N)` for all `n` and `N`).
- `TauCeti.Toric.toddRatFunctionS_eq_sum_of_unimodular_subdivision`,
  `TauCeti.Toric.toddRatFunctionS_eq_outer_add_inner_dedekindCone`: unconditional Fulton unimodular
  and inner/outer Todd decompositions.
- `TauCeti.Toric.exists_outer_inner_primitive_todd_dedekindCone`,
  `TauCeti.Toric.exists_int_mul_coneToddPoly_dedekindCone`: `S_q`-integrality of the inner Todd
  sum and unconditional integrality of `d_{N, d + 1} * coneToddPoly (dedekindCone ...) N`.
-/

@[expose] public section

namespace TauCeti.Toric

open Finset MvPolynomial

/-! ### 1. Flipped dual-cone lattice-point expansion of `normalizedToddComplex` -/

section FlippedDualCone

/-- Half-open sign condition associated with a nonzero real dual coordinate `t` and integer pairing
`l = ⟨m, v_j⟩`: `0 ≤ l` when `0 < t`, and `l < 0` when `t ≤ 0`. -/
private def coneSignCond (t : ℝ) (l : ℤ) : Prop :=
  if 0 < t then 0 ≤ l else l < 0

/-- The half-open flipped dual cone of an `n`-simplicial lattice cone `C` relative to a real
evaluation vector `y : Fin n → ℝ`: lattice covectors `m ∈ ℤ^n` whose ray pairings `⟨m, v_j⟩` are
nonnegative when `⟨v_j^*, y⟩ > 0` and strictly negative when `⟨v_j^*, y⟩ ≤ 0`. -/
def flippedDualCone {n : ℕ} (C : LatticeCone n n) (y : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {m | ∀ j : Fin n,
    if 0 < ∑ r : Fin n, (C.dualBasisRat j r : ℝ) * y r then
      0 ≤ ∑ r : Fin n, m r * C.vec j r
    else (∑ r : Fin n, m r * C.vec j r) < 0}

@[simp, grind =]
theorem mem_flippedDualCone_iff {n : ℕ} (C : LatticeCone n n) (y : Fin n → ℝ) (m : Fin n → ℤ) :
    m ∈ flippedDualCone C y ↔
      ∀ j : Fin n,
        if 0 < ∑ r : Fin n, (C.dualBasisRat j r : ℝ) * y r then
          0 ≤ ∑ r : Fin n, m r * C.vec j r
        else (∑ r : Fin n, m r * C.vec j r) < 0 := Iff.rfl

/-- Non-vacuity and non-tautology witness for `flippedDualCone` on `LatticeCone.standard 1`. -/
theorem exists_mem_flippedDualCone_and_not :
    (∃ m : Fin 1 → ℤ, m ∈ flippedDualCone (LatticeCone.standard 1) (fun _ ↦ 1)) ∧
      (∃ m : Fin 1 → ℤ, m ∉ flippedDualCone (LatticeCone.standard 1) (fun _ ↦ 1)) := by
  refine ⟨⟨fun _ ↦ 0, ?_⟩, ⟨fun _ ↦ -1, ?_⟩⟩
  · rw [mem_flippedDualCone_iff]; intro j; fin_cases j; simp
  · rw [mem_flippedDualCone_iff]; intro h; have h0 := h 0; simp at h0

private lemma sum_vec_mul_dualBasisRat {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (s r : Fin n) :
    (∑ j : Fin n, (C.vec j s : ℚ) * C.dualBasisRat j r) = if s = r then 1 else 0 := by
  have hdet : IsUnit C.ratMatrix.det := by
    rw [LatticeCone.det_ratMatrix, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.2 hC
  simpa [Matrix.mul_apply, Matrix.one_apply, LatticeCone.dualBasisRat_apply] using
    congrFun (congrFun (Matrix.mul_nonsing_inv C.ratMatrix hdet) s) r

private lemma norm_coneCharQuot {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (γ : C.QuotientGroup) (j : Fin n) : ‖C.coneCharQuot hC γ j‖ = 1 := by
  induction γ using QuotientAddGroup.induction_on with
  | H m =>
    rw [LatticeCone.coneCharQuot_mk, LatticeCone.coneCharVec_def,
      show (2 : ℂ) * Real.pi * Complex.I * (C.dualCoordRat m j : ℂ) =
        (((2 * Real.pi * (C.dualCoordRat m j : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

private lemma hasSum_coneSignCond_zpow_exp {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ≠ 0)
    [DecidablePred (coneSignCond t)] [Decidable (0 < t)] :
    (Summable fun l : ℤ ↦
        ‖if coneSignCond t l then u ^ l * Complex.exp (-(l : ℂ) * (t : ℂ)) else 0‖) ∧
      HasSum (fun l : ℤ ↦
          if coneSignCond t l then u ^ l * Complex.exp (-(l : ℂ) * (t : ℂ)) else 0)
        ((if 0 < t then (1 : ℂ) else -1) * (1 - u * Complex.exp (-(t : ℂ)))⁻¹) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let f : ℤ → ℂ := fun l ↦
    if coneSignCond t l then u ^ l * Complex.exp (-(l : ℂ) * (t : ℂ)) else 0
  by_cases hpos : 0 < t
  · have hnorm : ‖u * Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [norm_mul, hu, one_mul, Complex.norm_exp]
      simpa using Real.exp_lt_one_iff.2 (neg_lt_zero.2 hpos)
    have hcomp (k : ℕ) : f (k : ℤ) = (u * Complex.exp (-(t : ℂ))) ^ k := by
      simp only [f, coneSignCond, ite_eq_left hpos, Nat.cast_nonneg, ↓reduceIte, zpow_natCast,
        Int.cast_natCast, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    have hsupp : ∀ l : ℤ, l ∉ Set.range (Int.ofNat : ℕ → ℤ) → f l = 0 := fun l hl ↦ by
      have hlt : l < 0 := by
        by_contra hge; exact hl ⟨l.toNat, by simp [Int.toNat_of_nonneg (not_lt.1 hge)]⟩
      simp [f, coneSignCond, hpos, not_le.2 hlt]
    have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun _ _ h ↦ Int.ofNat.inj h
    exact ⟨(hinj.summable_iff (f := fun l ↦ ‖f l‖) (fun l hl ↦ by simp [hsupp l hl])).1 <|
        (summable_geometric_of_lt_one (norm_nonneg _) hnorm).congr fun k ↦ by
          change ‖u * Complex.exp (-(t : ℂ))‖ ^ k = ‖f (k : ℤ)‖; rw [hcomp, norm_pow],
      by rw [ite_eq_left hpos, one_mul, ← hinj.hasSum_iff hsupp]
         exact (hasSum_geometric_of_norm_lt_one hnorm).congr_fun hcomp⟩
  · have hneg : t < 0 := lt_of_le_of_ne (not_lt.1 hpos) ht
    have hnorm : ‖u⁻¹ * Complex.exp (t : ℂ)‖ < 1 := by
      rw [norm_mul, norm_inv, hu, inv_one, one_mul, Complex.norm_exp]
      simpa using Real.exp_lt_one_iff.2 hneg
    let g : ℕ → ℤ := fun k ↦ -((k + 1 : ℕ) : ℤ)
    have hinj : Function.Injective g := fun a b h ↦ by dsimp [g] at h; omega
    have hcomp (k : ℕ) :
        f (g k) = (u⁻¹ * Complex.exp (t : ℂ)) * (u⁻¹ * Complex.exp (t : ℂ)) ^ k := by
      have hc : coneSignCond t (g k) := by rw [coneSignCond, ite_eq_right hpos]; dsimp [g]; omega
      rw [show f (g k) = u ^ (g k) * Complex.exp (-(g k : ℂ) * (t : ℂ)) from ite_eq_left hc,
        show g k = -((k + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, Int.cast_neg,
        Int.cast_natCast, neg_neg, ← inv_pow, ← pow_succ', mul_pow, inv_pow,
        show Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ)) =
          Complex.exp (t : ℂ) * Complex.exp (t : ℂ) ^ k by
            rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring]; ring
    have hsupp : ∀ l : ℤ, l ∉ Set.range g → f l = 0 := fun l hl ↦ by
      have hge : 0 ≤ l := by
        by_contra hlt; exact hl ⟨(-l).toNat - 1, by dsimp [g]; omega⟩
      simp [f, coneSignCond, hpos, not_lt.2 hge]
    have hval : (u⁻¹ * Complex.exp (t : ℂ)) * (1 - u⁻¹ * Complex.exp (t : ℂ))⁻¹ =
        (-1 : ℂ) * (1 - u * Complex.exp (-(t : ℂ)))⁻¹ := by
      have hexp : Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hne1 : 1 - u⁻¹ * Complex.exp (t : ℂ) ≠ 0 := fun h0 ↦ by
        linarith [show ‖u⁻¹ * Complex.exp (t : ℂ)‖ = 1 by rw [(sub_eq_zero.1 h0).symm, norm_one]]
      have hne2 : 1 - u * Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 ↦ by
        have h1 : ‖u * Complex.exp (-(t : ℂ))‖ = 1 := by rw [(sub_eq_zero.1 h0).symm, norm_one]
        rw [norm_mul, hu, one_mul, Complex.norm_exp] at h1
        simp only [Complex.neg_re, Complex.ofReal_re] at h1
        linarith [Real.one_lt_exp_iff.2 (neg_pos.2 hneg)]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hne1 hne2]
      rw [mul_sub, mul_one, mul_mul_mul_comm, inv_mul_cancel₀ hu0, hexp]; ring
    exact ⟨(hinj.summable_iff (f := fun l ↦ ‖f l‖) (fun l hl ↦ by simp [hsupp l hl])).1 <|
        ((summable_geometric_of_lt_one (norm_nonneg _) hnorm).mul_left
          ‖u⁻¹ * Complex.exp (t : ℂ)‖).congr fun k ↦ by
            change ‖u⁻¹ * Complex.exp (t : ℂ)‖ * ‖u⁻¹ * Complex.exp (t : ℂ)‖ ^ k = ‖f (g k)‖
            rw [hcomp]; simp only [norm_mul, norm_pow],
      by rw [ite_eq_right hpos, ← hval, ← hinj.hasSum_iff hsupp]
         exact ((hasSum_geometric_of_norm_lt_one hnorm).mul_left
           (u⁻¹ * Complex.exp (t : ℂ))).congr_fun hcomp⟩

private lemma hasSum_pi_prod_of_summable_norm (n : ℕ) (f : Fin n → ℤ → ℂ) (s : Fin n → ℂ)
    (hf_norm : ∀ j : Fin n, Summable fun l : ℤ ↦ ‖f j l‖)
    (hf : ∀ j : Fin n, HasSum (f j) (s j)) :
    (Summable fun l : Fin n → ℤ ↦ ‖∏ j : Fin n, f j (l j)‖) ∧
      HasSum (fun l : Fin n → ℤ ↦ ∏ j : Fin n, f j (l j)) (∏ j : Fin n, s j) := by
  induction n with
  | zero =>
    have huniq : ∀ l : Fin 0 → ℤ, l = Fin.elim0 := fun l ↦ funext fun i ↦ Fin.elim0 i
    refine ⟨summable_of_ne_finset_zero (s := {Fin.elim0}) fun l hl ↦
        absurd (mem_singleton.2 (huniq l)) hl, ?_⟩
    simpa only [Fin.prod_univ_zero] using hasSum_single (Fin.elim0 : Fin 0 → ℤ)
      (f := fun _ : Fin 0 → ℤ ↦ (1 : ℂ)) fun l hl ↦ absurd (huniq l) hl
  | succ m ih =>
    obtain ⟨hnorm_m, hsum_m⟩ := ih (fun j ↦ f j.castSucc) (fun j ↦ s j.castSucc)
      (fun j ↦ hf_norm j.castSucc) (fun j ↦ hf j.castSucc)
    let e : (Fin (m + 1) → ℤ) ≃ (Fin m → ℤ) × ℤ :=
      { toFun := fun l ↦ (fun j ↦ l j.castSucc, l (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun l ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp) (by simp) }
    have hprod_eq (l : Fin (m + 1) → ℤ) :
        (∏ j : Fin (m + 1), f j (l j)) =
          (∏ j : Fin m, f j.castSucc ((e l).1 j)) * f (Fin.last m) (e l).2 :=
      Fin.prod_univ_castSucc (fun j ↦ f j (l j))
    have hpair_sum : HasSum (fun p : (Fin m → ℤ) × ℤ ↦
          (∏ j : Fin m, f j.castSucc (p.1 j)) * f (Fin.last m) p.2)
        ((∏ j : Fin m, s j.castSucc) * s (Fin.last m)) := by
      have htsum := tsum_mul_tsum_of_summable_norm hnorm_m (hf_norm (Fin.last m))
      rw [hsum_m.tsum_eq, (hf (Fin.last m)).tsum_eq] at htsum
      exact htsum ▸ (summable_mul_of_summable_norm hnorm_m (hf_norm (Fin.last m))).hasSum
    refine ⟨?_, ?_⟩
    · simp_rw [hprod_eq, norm_mul]
      exact e.summable_iff.2 (summable_mul_of_summable_norm
        (f := fun x : Fin m → ℤ ↦ ‖∏ j : Fin m, f j.castSucc (x j)‖)
        (g := fun y : ℤ ↦ ‖f (Fin.last m) y‖)
        (by simpa only [norm_norm] using hnorm_m)
        (by simpa only [norm_norm] using hf_norm (Fin.last m)))
    · simp_rw [hprod_eq, Fin.prod_univ_castSucc]; exact e.hasSum_iff.2 hpair_sum

private def pairVec {n : ℕ} (C : LatticeCone n n) (m : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ ∑ r : Fin n, m r * C.vec j r

private lemma pairVec_injective {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    Function.Injective (pairVec C) := fun m₁ m₂ h ↦ by
  have hq : (fun r : Fin n ↦ (m₁ r : ℚ)) = fun r : Fin n ↦ (m₂ r : ℚ) :=
    LatticeCone.eq_of_sum_mul_vec_eq hC fun j ↦ by
      simpa [pairVec] using congrArg (Int.cast : ℤ → ℚ) (congrFun h j)
  exact funext fun r ↦ Int.cast_injective (congrFun hq r)

private lemma mem_range_pairVec_iff {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (l : Fin n → ℤ) :
    l ∈ Set.range (pairVec C) ↔
      ∀ r : Fin n, ∃ z : ℤ, (∑ j : Fin n, (l j : ℚ) * C.dualBasisRat j r) = (z : ℚ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩ r; refine ⟨m r, ?_⟩
    calc (∑ j, ((pairVec C m j : ℤ) : ℚ) * C.dualBasisRat j r)
        = ∑ s, (m s : ℚ) * ∑ j, (C.vec j s : ℚ) * C.dualBasisRat j r := by
          simp only [pairVec, Int.cast_sum, Int.cast_mul, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun s _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = (m r : ℚ) := by simp_rw [sum_vec_mul_dualBasisRat hC]; simp
  · intro h; choose m hm using h
    refine ⟨m, funext fun k ↦ Int.cast_injective (α := ℚ) ?_⟩
    simp only [pairVec, Int.cast_sum, Int.cast_mul]
    calc (∑ r, (m r : ℚ) * (C.vec k r : ℚ))
        = ∑ r, (∑ j, (l j : ℚ) * C.dualBasisRat j r) * (C.vec k r : ℚ) :=
          sum_congr rfl fun r _ ↦ by rw [hm r]
      _ = ∑ j, (l j : ℚ) * ∑ r, C.dualBasisRat j r * (C.vec k r : ℚ) := by
          simp_rw [sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
      _ = (l k : ℚ) := by simp_rw [LatticeCone.sum_dualBasisRat_mul_vec hC]; simp

private lemma sum_pairVec_mul_dualCoord {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (m : Fin n → ℤ) (y : Fin n → ℝ) :
    (∑ j : Fin n, (pairVec C m j : ℂ) *
        ((∑ r : Fin n, (C.dualBasisRat j r : ℝ) * y r : ℝ) : ℂ)) =
      ∑ r : Fin n, (m r : ℂ) * (y r : ℂ) := by
  have hmul_inv (s r : Fin n) :
      (∑ j : Fin n, (C.vec j s : ℂ) * (C.dualBasisRat j r : ℂ)) = if s = r then 1 else 0 := by
    simpa [apply_ite] using congrArg (Rat.cast : ℚ → ℂ) (sum_vec_mul_dualBasisRat hC s r)
  calc (∑ j, (pairVec C m j : ℂ) * ((∑ r, (C.dualBasisRat j r : ℝ) * y r : ℝ) : ℂ))
      = ∑ j, ∑ s, ∑ r, (m s : ℂ) * (C.vec j s : ℂ) * ((C.dualBasisRat j r : ℂ) * (y r : ℂ)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [pairVec, Int.cast_sum, Int.cast_mul, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_ratCast, sum_mul, mul_sum]; rw [sum_comm]
    _ = ∑ s, ∑ r, (m s : ℂ) * (y r : ℂ) * ∑ j, (C.vec j s : ℂ) * (C.dualBasisRat j r : ℂ) := by
        rw [sum_comm]; refine sum_congr rfl fun s _ ↦ ?_
        rw [sum_comm]; exact sum_congr rfl fun r _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    _ = ∑ r, (m r : ℂ) * (y r : ℂ) := by simp_rw [hmul_inv]; simp

/-- Half-open flipped dual-cone lattice-point expansion of `normalizedToddComplex`: for any
nondegenerate `n`-cone `C` and real `y` off all facet hyperplanes `⟨v_j^*, y⟩ = 0`,
`normalizedToddComplex C y` is the sum over `m ∈ flippedDualCone C y` of
`orientationSign C * (∏ j, sign ⟨v_j^*, y⟩) * exp(-⟨m, y⟩)`. -/
theorem hasSum_normalizedToddComplex_flippedDualCone {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) {y : Fin n → ℝ}
    (hy : ∀ j : Fin n, ∑ r : Fin n, (C.dualBasisRat j r : ℝ) * y r ≠ 0)
    [DecidablePred (· ∈ flippedDualCone C y)] :
    HasSum
      (fun m : Fin n → ℤ ↦
        if m ∈ flippedDualCone C y then
          ((C.orientationSign : ℂ) *
            ∏ j : Fin n, if 0 < ∑ r : Fin n, (C.dualBasisRat j r : ℝ) * y r then (1 : ℂ) else -1) *
            Complex.exp (-(∑ r : Fin n, (m r : ℂ) * (y r : ℂ)))
        else 0)
      (normalizedToddComplex C (fun r ↦ (y r : ℂ))) := by
  classical
  have hfin : Finite C.QuotientGroup := C.finite_quotientGroup hC
  let _ : Fintype C.QuotientGroup := Fintype.ofFinite C.QuotientGroup
  set x : Fin n → ℝ := fun j ↦ ∑ r : Fin n, (C.dualBasisRat j r : ℝ) * y r
  set sgnX : ℂ := ∏ j : Fin n, if 0 < x j then (1 : ℂ) else -1
  have hsgnX_sq : sgnX * sgnX = 1 := by
    simp only [sgnX, ← prod_mul_distrib]; exact prod_eq_one fun j _ ↦ by split_ifs <;> norm_num
  have hγ_sum (γ : C.QuotientGroup) :
      HasSum (fun l : Fin n → ℤ ↦ ∏ j,
          if coneSignCond (x j) (l j) then
            (C.coneCharQuot hC γ j) ^ (l j) * Complex.exp (-(l j : ℂ) * (x j : ℂ))
          else 0)
        (sgnX * ∏ j, (1 - C.coneCharQuot hC γ j * Complex.exp (-(x j : ℂ)))⁻¹) := by
    have h1d (j : Fin n) := hasSum_coneSignCond_zpow_exp (norm_coneCharQuot hC γ j) (hy j)
    simpa only [sgnX, prod_mul_distrib] using (hasSum_pi_prod_of_summable_norm n
      (fun j l ↦ if coneSignCond (x j) l then
        (C.coneCharQuot hC γ j) ^ l * Complex.exp (-(l : ℂ) * (x j : ℂ)) else 0)
      (fun j ↦ (if 0 < x j then (1 : ℂ) else -1) *
        (1 - C.coneCharQuot hC γ j * Complex.exp (-(x j : ℂ)))⁻¹)
      (fun j ↦ (h1d j).1) (fun j ↦ (h1d j).2)).2
  have hsum_all :=
    ((hasSum_sum fun γ (_ : γ ∈ (univ : Finset C.QuotientGroup)) ↦ hγ_sum γ).mul_left
      ((C.det : ℂ)⁻¹ * sgnX))
  rw [show ((C.det : ℂ)⁻¹ * sgnX) * (∑ γ : C.QuotientGroup, sgnX *
        ∏ j, (1 - C.coneCharQuot hC γ j * Complex.exp (-(x j : ℂ)))⁻¹) =
      normalizedToddComplex C (fun r ↦ (y r : ℂ)) by
    rw [← mul_sum, ← mul_assoc, mul_assoc (C.det : ℂ)⁻¹, hsgnX_sq, mul_one]
    have hxC (j : Fin n) : ∑ r, (C.dualBasisRat j r : ℂ) * (y r : ℂ) = ((x j : ℝ) : ℂ) := by
      simp [x]
    rw [normalizedToddComplex_eq_inv_det_mul_sum hC
      (fun j ↦ by rw [hxC j]; exact Complex.ofReal_ne_zero.2 (hy j))]
    simp_rw [hxC]] at hsum_all
  let F : (Fin n → ℤ) → ℂ := fun l ↦
    ((C.det : ℂ)⁻¹ * sgnX) * ∑ γ : C.QuotientGroup, ∏ j,
      if coneSignCond (x j) (l j) then
        (C.coneCharQuot hC γ j) ^ (l j) * Complex.exp (-(l j : ℂ) * (x j : ℂ))
      else 0
  have hF_eval (l : Fin n → ℤ) :
      F l = if (∀ j : Fin n, coneSignCond (x j) (l j)) ∧ l ∈ Set.range (pairVec C) then
        ((C.orientationSign : ℂ) * sgnX) * Complex.exp (-(∑ j, (l j : ℂ) * (x j : ℂ)))
      else 0 := by
    dsimp only [F]
    by_cases hcond : ∀ j : Fin n, coneSignCond (x j) (l j)
    · have hprod (γ : C.QuotientGroup) :
          (∏ j, if coneSignCond (x j) (l j) then
              (C.coneCharQuot hC γ j) ^ (l j) * Complex.exp (-(l j : ℂ) * (x j : ℂ))
            else 0) = (∏ j, (C.coneCharQuot hC γ j) ^ (l j)) *
              Complex.exp (-(∑ j, (l j : ℂ) * (x j : ℂ))) := by
        rw [prod_congr rfl fun j _ ↦ ite_eq_left (hcond j), prod_mul_distrib,
          ← Complex.exp_sum, ← sum_neg_distrib]
        congr 2; exact sum_congr rfl fun j _ ↦ by ring
      simp_rw [hprod, ← sum_mul, C.sum_prod_coneCharQuot_pow hC l, ← mem_range_pairVec_iff hC l]
      by_cases hmem : l ∈ Set.range (pairVec C)
      · rw [ite_eq_left hmem, ite_eq_left ⟨hcond, hmem⟩,
          show (Fintype.card C.QuotientGroup : ℂ) = (C.det.natAbs : ℂ) by
            rw [← Nat.card_eq_fintype_card, C.card_quotientGroup hC]]
        have hsign_eq : (C.det : ℂ)⁻¹ * (C.det.natAbs : ℂ) = (C.orientationSign : ℂ) := by
          have hCeq : (C.orientationSign : ℂ) * (C.det.natAbs : ℂ) = (C.det : ℂ) := by
            simpa [LatticeCone.orientationSign_def, Int.cast_mul, Int.cast_natCast] using
              congrArg (Int.cast : ℤ → ℂ) (Int.sign_mul_natAbs C.det)
          have hsq : (C.orientationSign : ℂ) * (C.orientationSign : ℂ) = 1 := by
            rcases lt_or_gt_of_ne hC with hlt | hgt
            · simp [LatticeCone.orientationSign_def, Int.sign_eq_neg_one_of_neg hlt]
            · simp [LatticeCone.orientationSign_def, Int.sign_eq_one_of_pos hgt]
          rw [← hCeq, mul_inv, mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Int.natAbs_pos.2 hC).ne'), mul_one]
          exact inv_eq_of_mul_eq_one_right hsq
        rw [← mul_assoc, mul_right_comm (C.det : ℂ)⁻¹ sgnX (C.det.natAbs : ℂ), hsign_eq]
      · rw [ite_eq_right hmem, ite_eq_right (fun h ↦ hmem h.2)]; simp
    · push Not at hcond; obtain ⟨j₀, hj₀⟩ := hcond
      simp_rw [show ∀ γ : C.QuotientGroup, (∏ j, if coneSignCond (x j) (l j) then
          (C.coneCharQuot hC γ j) ^ (l j) * Complex.exp (-(l j : ℂ) * (x j : ℂ)) else 0) = 0 from
        fun _ ↦ prod_eq_zero (mem_univ j₀) (ite_eq_right hj₀)]
      rw [sum_const_zero, mul_zero, ite_eq_right (fun h ↦ hj₀ (h.1 j₀))]
  have hpull := ((pairVec_injective hC).hasSum_iff fun l hl ↦ by
    change F l = 0; rw [hF_eval l, ite_eq_right (fun h ↦ hl h.2)]).2 hsum_all
  refine hpull.congr_fun fun m ↦ ?_
  change _ = F (pairVec C m); rw [hF_eval (pairVec C m)]
  have hiff : ((∀ j, coneSignCond (x j) (pairVec C m j)) ∧ pairVec C m ∈ Set.range (pairVec C)) ↔
      m ∈ flippedDualCone C y := by simp [flippedDualCone, coneSignCond, pairVec, x]
  by_cases hm : m ∈ flippedDualCone C y
  · rw [ite_eq_left (hiff.2 hm), ite_eq_left hm, sum_pairVec_mul_dualCoord hC m y]
  · rw [ite_eq_right (fun h ↦ hm (hiff.1 h)), ite_eq_right hm]

end FlippedDualCone

/-! ### 2. Pommersheim's cocycle theorem for `normalizedToddComplex` -/

section MeromorphicCocycle

/-- Kernel identity for an `(n + 1)`-tuple of lattice vectors in `ℤ^n`:
`∑_i (-1)^i * det (D.deleteRay i) * D.vec i r = 0`. -/
private lemma sum_signed_det_deleteRay_mul_vec_eq_zero {n : ℕ} (D : LatticeCone n (n + 1))
    (r : Fin n) :
    (∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ) * (D.deleteRay i).det) * D.vec i r) = 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of (Fin.cons (fun i ↦ D.vec i r) (fun k i ↦ D.vec i k))
  have hdet0 : M.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm (funext fun i ↦ by simp [M])
  rw [Matrix.det_succ_row_zero M] at hdet0; rw [← hdet0]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show M.submatrix Fin.succ i.succAbove = (D.deleteRay i).generatorMatrix by ext k j; simp [M],
    ← LatticeCone.det_def]; simp only [M, Matrix.of_apply, Fin.cons_zero]; ring

private lemma sign_mul_neg_one_pow (k : ℕ) (z : ℤ) :
    Int.sign ((-1 : ℤ) ^ k * z) = (-1 : ℤ) ^ k * Int.sign z := by
  rw [Int.sign_mul]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> simp [pow_succ, pow_mul]

/-- Pommersheim's meromorphic Todd cocycle theorem (Proposition 2.5): for any salient
`(n + 1)`-simplicial lattice cone `D` in `ℤ^n` and any real vector `y : Fin n → ℝ` off the facet
hyperplanes of all nondegenerate facets `D.deleteRay i`,
`∑_i (-1)^i * normalizedToddComplex (D.deleteRay i) y = 0`. -/
theorem normalizedToddComplex_cocycle {n : ℕ} {D : LatticeCone n (n + 1)} (hD : D.IsSalientCone)
    {y : Fin n → ℝ}
    (hy : ∀ i : Fin (n + 1), (D.deleteRay i).IsNondegenerate →
      ∀ j : Fin n, ∑ r : Fin n, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r ≠ 0) :
    (∑ i : Fin (n + 1),
        (-1 : ℂ) ^ (i : ℕ) * normalizedToddComplex (D.deleteRay i) (fun r ↦ (y r : ℂ))) = 0 := by
  classical
  set c : Fin (n + 1) → ℤ := fun i ↦ (-1 : ℤ) ^ (i : ℕ) * (D.deleteRay i).det
  have hc_ne_iff (i : Fin (n + 1)) : c i ≠ 0 ↔ (D.deleteRay i).IsNondegenerate := by
    rw [LatticeCone.isNondegenerate_iff]
    exact ⟨fun h h0 ↦ h (by simp [c, h0]), fun h ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) h⟩
  by_cases hall0 : ∀ i : Fin (n + 1), c i = 0
  · exact sum_eq_zero fun i _ ↦ by
      rw [normalizedToddComplex_of_not_isNondegenerate (fun h ↦ (hc_ne_iff i).2 h (hall0 i)),
        mul_zero]
  push Not at hall0; obtain ⟨i₀, hi₀c⟩ := hall0
  have hi₀ : (D.deleteRay i₀).IsNondegenerate := (hc_ne_iff i₀).1 hi₀c
  have hkerQ (r : Fin n) : (∑ i, (c i : ℚ) * (D.vec i r : ℚ)) = 0 := by
    exact_mod_cast sum_signed_det_deleteRay_mul_vec_eq_zero D r
  have hnot_nonneg : ¬ ∀ i, 0 ≤ c i := fun hnn ↦ hi₀c <| Int.cast_injective (α := ℚ) <| by
    simpa using hD (fun i ↦ (c i : ℚ)) (fun i ↦ by exact_mod_cast hnn i)
      (funext fun r ↦ by simpa [sum_apply, Pi.smul_apply, smul_eq_mul] using hkerQ r) i₀
  have hnot_nonpos : ¬ ∀ i, c i ≤ 0 := fun hnp ↦ hi₀c <| Int.cast_injective (α := ℚ) <| by
    have hz := hD (fun i ↦ (-(c i) : ℚ)) (fun i ↦ by exact_mod_cast neg_nonneg.2 (hnp i))
      (funext fun r ↦ by
        simp [Pi.smul_apply, smul_eq_mul, sum_neg_distrib, hkerQ r]) i₀
    rw [Int.cast_zero]; linarith
  set xCone : (i : Fin (n + 1)) → Fin n → ℝ :=
    fun i j ↦ ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r
  set x₀ : Fin (n + 1) → ℝ := Fin.insertNth i₀ 0 (xCone i₀)
  have hx₀_sum (r : Fin n) : (∑ k, x₀ k * (D.vec k r : ℝ)) = y r := by
    rw [Fin.sum_univ_succAbove _ i₀]
    simp only [x₀, Fin.insertNth_apply_same, zero_mul, zero_add, Fin.insertNth_apply_succAbove]
    have hmul_inv (s : Fin n) :
        (∑ j, ((D.deleteRay i₀).dualBasisRat j s : ℝ) * ((D.deleteRay i₀).vec j r : ℝ)) =
          if r = s then 1 else 0 := by
      simpa [mul_comm, apply_ite] using congrArg (Rat.cast : ℚ → ℝ)
        (sum_vec_mul_dualBasisRat hi₀ r s)
    calc (∑ j, xCone i₀ j * (D.vec (i₀.succAbove j) r : ℝ))
        = ∑ s, y s * ∑ j, ((D.deleteRay i₀).dualBasisRat j s : ℝ) *
            ((D.deleteRay i₀).vec j r : ℝ) := by
          simp only [xCone, sum_mul, LatticeCone.deleteRay_vec]; rw [sum_comm]
          exact sum_congr rfl fun s _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = y r := by simp_rw [hmul_inv]; simp
  set xt : ℝ → Fin (n + 1) → ℝ := fun t k ↦ x₀ k + t * (c k : ℝ)
  have hxt_sum (t : ℝ) (r : Fin n) : (∑ k, xt t k * (D.vec k r : ℝ)) = y r := by
    have hkerR : (∑ k, (c k : ℝ) * (D.vec k r : ℝ)) = 0 := by
      exact_mod_cast sum_signed_det_deleteRay_mul_vec_eq_zero D r
    simp only [xt, add_mul, sum_add_distrib, hx₀_sum r]
    rw [show (∑ k, t * (c k : ℝ) * (D.vec k r : ℝ)) = t * ∑ k, (c k : ℝ) * (D.vec k r : ℝ) by
          rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring,
      hkerR, mul_zero, add_zero]
  set tVal : Fin (n + 1) → ℝ := fun i ↦ -x₀ i / (c i : ℝ)
  have hxt_self {i : Fin (n + 1)} (hi : c i ≠ 0) : xt (tVal i) i = 0 := by
    have hci : (c i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hi; simp only [xt, tVal]; field_simp [hci]; ring
  have hxt_eq_xCone {i : Fin (n + 1)} (hi : c i ≠ 0) (j : Fin n) :
      xt (tVal i) (i.succAbove j) = xCone i j := by
    have hsum_j (r : Fin n) :
        (∑ l, xt (tVal i) (i.succAbove l) * ((D.deleteRay i).vec l r : ℝ)) = y r := by
      have h := hxt_sum (tVal i) r
      rwa [Fin.sum_univ_succAbove _ i, hxt_self hi, zero_mul, zero_add] at h
    calc xt (tVal i) (i.succAbove j)
        = ∑ l, xt (tVal i) (i.succAbove l) *
            ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * ((D.deleteRay i).vec l r : ℝ) := by
          simp_rw [fun l ↦ show (∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) *
              ((D.deleteRay i).vec l r : ℝ)) = if j = l then 1 else 0 by
            simpa [apply_ite] using congrArg (Rat.cast : ℚ → ℝ)
              (LatticeCone.sum_dualBasisRat_mul_vec ((hc_ne_iff i).1 hi) j l)]; simp
      _ = xCone i j := by
          simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun r _ ↦ ?_
          rw [← hsum_j r, mul_sum]; exact sum_congr rfl fun l _ ↦ by ring
  have htVal_inj {i₁ i₂ : Fin (n + 1)} (h1 : c i₁ ≠ 0) (h2 : c i₂ ≠ 0) (hne : i₁ ≠ i₂) :
      tVal i₁ ≠ tVal i₂ := fun heq ↦ by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    exact hy i₁ ((hc_ne_iff i₁).1 h1) j
      (show xCone i₁ j = 0 by rw [← hxt_eq_xCone h1 j, hj, heq, hxt_self h2])
  have hxt_linear {k : Fin (n + 1)} (hk : c k ≠ 0) (t : ℝ) :
      xt t k = (t - tVal k) * (c k : ℝ) := by
    have hck : (c k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk; simp only [xt, tVal]; field_simp [hck]; ring
  let term : Fin (n + 1) → (Fin n → ℤ) → ℂ := fun i m ↦
    if (D.deleteRay i).IsNondegenerate then
      if m ∈ flippedDualCone (D.deleteRay i) y then
        ((-1 : ℂ) ^ (i : ℕ) * (((D.deleteRay i).orientationSign : ℂ) *
          ∏ j, if 0 < xCone i j then (1 : ℂ) else -1)) *
          Complex.exp (-(∑ r, (m r : ℂ) * (y r : ℂ)))
      else 0
    else 0
  have hterm_hasSum (i : Fin (n + 1)) :
      HasSum (term i)
        ((-1 : ℂ) ^ (i : ℕ) * normalizedToddComplex (D.deleteRay i) (fun r ↦ (y r : ℂ))) := by
    by_cases hi : (D.deleteRay i).IsNondegenerate
    · refine ((hasSum_normalizedToddComplex_flippedDualCone hi (hy i hi)).mul_left
        ((-1 : ℂ) ^ (i : ℕ))).congr_fun fun m ↦ ?_
      dsimp only [term]; rw [ite_eq_left hi]
      by_cases hm : m ∈ flippedDualCone (D.deleteRay i) y
      · simp [hm, mul_assoc, xCone]
      · simp [hm]
    · rw [normalizedToddComplex_of_not_isNondegenerate hi, mul_zero]
      exact hasSum_zero.congr_fun fun m ↦ by dsimp only [term]; rw [ite_eq_right hi]
  suffices hpt : ∀ m : Fin n → ℤ, (∑ i, term i m) = 0 from
    (hasSum_sum (s := univ) fun i _ ↦ hterm_hasSum i).unique (hasSum_zero.congr_fun hpt)
  intro m; set s : Fin (n + 1) → ℤ := fun k ↦ ∑ r, m r * D.vec k r
  have hcs_sum : (∑ k, c k * s k) = 0 := by
    simp only [s, mul_sum]; rw [sum_comm]; refine sum_eq_zero fun r _ ↦ ?_
    rw [show (∑ k, c k * (m r * D.vec k r)) = m r * ∑ k, c k * D.vec k r by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring,
      sum_signed_det_deleteRay_mul_vec_eq_zero D r, mul_zero]
  have hmem_iff {i : Fin (n + 1)} (hi : c i ≠ 0) :
      m ∈ flippedDualCone (D.deleteRay i) y ↔
        ∀ k, k ≠ i → coneSignCond (xt (tVal i) k) (s k) := by
    rw [mem_flippedDualCone_iff]
    refine ⟨fun h k hki ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; rw [hxt_eq_xCone hi j]; exact h j
    · have hk := h (i.succAbove j) (Fin.succAbove_ne i j); rwa [hxt_eq_xCone hi j] at hk
  by_cases hbad : ∃ k, c k = 0 ∧ ¬ coneSignCond (x₀ k) (s k)
  · obtain ⟨k, hck0, hbadk⟩ := hbad
    refine sum_eq_zero fun i _ ↦ ?_; dsimp only [term]
    by_cases hi : (D.deleteRay i).IsNondegenerate
    · have hci := (hc_ne_iff i).2 hi
      rw [ite_eq_left hi, ite_eq_right fun hm ↦ hbadk <| by
        simpa [xt, hck0] using (hmem_iff hci).1 hm k fun h ↦ hci (h ▸ hck0)]
    · rw [ite_eq_right hi]
  push Not at hbad
  set isLeft : Fin (n + 1) → Prop := fun k ↦ (0 ≤ s k ∧ 0 < c k) ∨ (s k < 0 ∧ c k < 0)
  have hsign_iff {i k : Fin (n + 1)} (hi : c i ≠ 0) (hk : c k ≠ 0) (hki : k ≠ i) :
      coneSignCond (xt (tVal i) k) (s k) ↔
        if isLeft k then tVal k < tVal i else tVal i < tVal k := by
    have hne : tVal i ≠ tVal k := htVal_inj hi hk hki.symm
    rw [coneSignCond, hxt_linear hk]
    rcases lt_or_gt_of_ne hk with hc | hc <;> rcases le_or_gt 0 (s k) with hs | hs
    · have : (c k : ℝ) < 0 := by exact_mod_cast hc
      rw [ite_eq_right (show ¬ isLeft k by simp [isLeft]; omega)]
      split_ifs with h
      · exact iff_of_true hs (by nlinarith)
      · exact iff_of_false (by omega) (by have := not_lt.1 h; nlinarith)
    · have : (c k : ℝ) < 0 := by exact_mod_cast hc
      rw [ite_eq_left (show isLeft k from Or.inr ⟨hs, hc⟩)]
      split_ifs with h
      · exact iff_of_false (by omega) (by nlinarith)
      · exact iff_of_true hs (by rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith [not_lt.1 h])
    · have : (0 : ℝ) < (c k : ℝ) := by exact_mod_cast hc
      rw [ite_eq_left (show isLeft k from Or.inl ⟨hs, hc⟩)]
      split_ifs with h
      · exact iff_of_true hs (by nlinarith)
      · exact iff_of_false (by omega) (by nlinarith [not_lt.1 h])
    · have : (0 : ℝ) < (c k : ℝ) := by exact_mod_cast hc
      rw [ite_eq_right (show ¬ isLeft k by simp [isLeft]; omega)]
      split_ifs with h
      · exact iff_of_false (by omega) (by nlinarith)
      · exact iff_of_true hs (by rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith [not_lt.1 h])
  let L := univ.filter fun k ↦ c k ≠ 0 ∧ isLeft k
  let R := univ.filter fun k ↦ c k ≠ 0 ∧ ¬ isLeft k
  have hL_ne : L.Nonempty := by
    by_contra hE; rw [not_nonempty_iff_eq_empty] at hE
    have hnotL {k} (hck : c k ≠ 0) : ¬ isLeft k := fun hL ↦ by
      have : k ∈ L := mem_filter.2 ⟨mem_univ _, hck, hL⟩; rw [hE] at this; exact notMem_empty k this
    have hnp (k) : c k * s k ≤ 0 := by
      by_cases hck : c k = 0
      · simp [hck]
      · rcases lt_or_gt_of_ne hck with hc | hc <;> rcases le_or_gt 0 (s k) with hs | hs
        · exact mul_nonpos_of_nonpos_of_nonneg hc.le hs
        · exact absurd (Or.inr ⟨hs, hc⟩) (hnotL hck)
        · exact absurd (Or.inl ⟨hs, hc⟩) (hnotL hck)
        · exact mul_nonpos_of_nonneg_of_nonpos hc.le hs.le
    refine hnot_nonpos fun k ↦ ?_; by_cases hck : c k = 0
    · omega
    · have hsk : s k = 0 := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonpos fun j _ ↦ hnp j).1
        hcs_sum k (mem_univ k))).resolve_left hck
      by_contra hpos; exact hnotL hck (Or.inl ⟨by omega, by omega⟩)
  have hR_ne : R.Nonempty := by
    by_contra hE; rw [not_nonempty_iff_eq_empty] at hE
    have hisL {k} (hck : c k ≠ 0) : isLeft k := by
      by_contra h; have : k ∈ R := mem_filter.2 ⟨mem_univ _, hck, h⟩
      rw [hE] at this; exact notMem_empty k this
    have hnn (k) : 0 ≤ c k * s k := by
      by_cases hck : c k = 0
      · simp [hck]
      · rcases hisL hck with ⟨hs, hc⟩ | ⟨hs, hc⟩
        · exact mul_nonneg hc.le hs
        · exact mul_nonneg_of_nonpos_of_nonpos hc.le hs.le
    refine hnot_nonneg fun k ↦ ?_; by_cases hck : c k = 0
    · omega
    · have hsk : s k = 0 := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).1
        hcs_sum k (mem_univ k))).resolve_left hck
      rcases hisL hck with ⟨_, hc⟩ | ⟨hs, _⟩ <;> omega
  have hmem_LR {i} (hi : c i ≠ 0) :
      m ∈ flippedDualCone (D.deleteRay i) y ↔
        (∀ k ∈ L, k ≠ i → tVal k < tVal i) ∧ (∀ k ∈ R, k ≠ i → tVal i < tVal k) := by
    rw [hmem_iff hi]
    refine ⟨fun h ↦ ⟨fun k hk hki ↦ ?_, fun k hk hki ↦ ?_⟩, fun ⟨hL, hR⟩ k hki ↦ ?_⟩
    · have hk' := mem_filter.1 hk; simpa [hk'.2.2] using (hsign_iff hi hk'.2.1 hki).1 (h k hki)
    · have hk' := mem_filter.1 hk; simpa [hk'.2.2] using (hsign_iff hi hk'.2.1 hki).1 (h k hki)
    · by_cases hck : c k = 0
      · simpa [xt, hck] using hbad k hck
      · rw [hsign_iff hi hck hki]; split_ifs with hkL
        · exact hL k (mem_filter.2 ⟨mem_univ _, hck, hkL⟩) hki
        · exact hR k (mem_filter.2 ⟨mem_univ _, hck, hkL⟩) hki
  obtain ⟨iL, hiL_mem, hiL_max⟩ := L.exists_max_image tVal hL_ne
  obtain ⟨iR, hiR_mem, hiR_min⟩ := R.exists_min_image tVal hR_ne
  have hiL_f := mem_filter.1 hiL_mem; have hiR_f := mem_filter.1 hiR_mem
  have hiLR_ne : iL ≠ iR := fun h ↦ hiR_f.2.2 (h ▸ hiL_f.2.2)
  rcases lt_or_gt_of_ne (htVal_inj hiL_f.2.1 hiR_f.2.1 hiLR_ne) with ht_lt | ht_gt
  · have hsurvive (i) (hi : c i ≠ 0) : m ∈ flippedDualCone (D.deleteRay i) y ↔ i = iL ∨ i = iR := by
      rw [hmem_LR hi]; refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hL_i : isLeft i
        · left; by_contra hne
          linarith [hL iL hiL_mem (Ne.symm hne), hiL_max i (mem_filter.2 ⟨mem_univ _, hi, hL_i⟩)]
        · right; by_contra hne
          linarith [hR iR hiR_mem (Ne.symm hne), hiR_min i (mem_filter.2 ⟨mem_univ _, hi, hL_i⟩)]
      · rcases h with rfl | rfl
        · exact ⟨fun k hk hki ↦ lt_of_le_of_ne (hiL_max k hk)
              (htVal_inj (mem_filter.1 hk).2.1 hiL_f.2.1 hki),
            fun k hk _ ↦ lt_of_lt_of_le ht_lt (hiR_min k hk)⟩
        · exact ⟨fun k hk _ ↦ lt_of_le_of_lt (hiL_max k hk) ht_lt,
            fun k hk hki ↦ lt_of_le_of_ne (hiR_min k hk)
              (htVal_inj hiR_f.2.1 (mem_filter.1 hk).2.1 hki.symm)⟩
    rw [sum_eq_add iL iR hiLR_ne
      (fun i _ hne ↦ by
        dsimp only [term]; by_cases hi : (D.deleteRay i).IsNondegenerate
        · rw [ite_eq_left hi, ite_eq_right (by rw [hsurvive i ((hc_ne_iff i).2 hi)]; tauto)]
        · rw [ite_eq_right hi])
      (fun h ↦ absurd (mem_univ iL) h) (fun h ↦ absurd (mem_univ iR) h)]
    set Ps : ℂ := ∏ k, if 0 ≤ s k then (1 : ℂ) else -1
    have hterm_val {i} (hi : c i ≠ 0) (hm : m ∈ flippedDualCone (D.deleteRay i) y) :
        term i m = (((Int.sign (c i) : ℂ) * (if 0 ≤ s i then (1 : ℂ) else -1)) * Ps) *
            Complex.exp (-(∑ r, (m r : ℂ) * (y r : ℂ))) := by
      dsimp only [term]; rw [ite_eq_left ((hc_ne_iff i).1 hi), ite_eq_left hm]; congr 1
      have hprod_x : (∏ j, if 0 < xCone i j then (1 : ℂ) else -1) =
          (if 0 ≤ s i then (1 : ℂ) else -1) * Ps := by
        have hstep (j : Fin n) : (if 0 < xCone i j then (1 : ℂ) else -1) =
            if 0 ≤ s (i.succAbove j) then (1 : ℂ) else -1 := by
          have hj := (mem_flippedDualCone_iff (D.deleteRay i) y m).1 hm j
          by_cases hpos : 0 < xCone i j
          · rw [ite_eq_left hpos] at hj ⊢; exact (ite_eq_left (by simpa [s] using hj)).symm
          · rw [ite_eq_right hpos] at hj ⊢
            exact (ite_eq_right (not_le.2 (by simpa [s] using hj))).symm
        simp_rw [hstep]
        rw [show Ps = (if 0 ≤ s i then (1 : ℂ) else -1) *
            ∏ j, if 0 ≤ s (i.succAbove j) then (1 : ℂ) else -1 from
          Fin.prod_univ_succAbove (fun k ↦ if 0 ≤ s k then (1 : ℂ) else -1) i, ← mul_assoc,
          show (if 0 ≤ s i then (1 : ℂ) else -1) * (if 0 ≤ s i then (1 : ℂ) else -1) = 1 by
            split_ifs <;> norm_num, one_mul]
      rw [hprod_x, ← mul_assoc, show (-1 : ℂ) ^ (i : ℕ) * ((D.deleteRay i).orientationSign : ℂ) =
          (Int.sign (c i) : ℂ) by exact_mod_cast (sign_mul_neg_one_pow i (D.deleteRay i).det).symm,
        mul_assoc]
    have hsign_L : (Int.sign (c iL) : ℂ) * (if 0 ≤ s iL then (1 : ℂ) else -1) = 1 := by
      rcases hiL_f.2.2 with ⟨hs, hc⟩ | ⟨hs, hc⟩
      · simp [Int.sign_eq_one_of_pos hc, hs]
      · simp [Int.sign_eq_neg_one_of_neg hc, not_le.2 hs]
    have hsign_R : (Int.sign (c iR) : ℂ) * (if 0 ≤ s iR then (1 : ℂ) else -1) = -1 := by
      rcases lt_or_gt_of_ne hiR_f.2.1 with hc | hc <;> rcases le_or_gt 0 (s iR) with hs | hs
      · simp [Int.sign_eq_neg_one_of_neg hc, hs]
      · exact absurd (Or.inr ⟨hs, hc⟩) hiR_f.2.2
      · exact absurd (Or.inl ⟨hs, hc⟩) hiR_f.2.2
      · simp [Int.sign_eq_one_of_pos hc, not_le.2 hs]
    rw [hterm_val hiL_f.2.1 ((hsurvive iL hiL_f.2.1).2 (Or.inl rfl)),
      hterm_val hiR_f.2.1 ((hsurvive iR hiR_f.2.1).2 (Or.inr rfl)), hsign_L, hsign_R]; ring
  · refine sum_eq_zero fun i _ ↦ ?_; dsimp only [term]
    by_cases hi : (D.deleteRay i).IsNondegenerate
    · have hci := (hc_ne_iff i).2 hi
      rw [ite_eq_left hi, ite_eq_right fun hm ↦ by
        obtain ⟨hL, hR⟩ := (hmem_LR hci).1 hm
        by_cases hL_i : isLeft i
        · by_cases heq : i = iL
          · subst heq; linarith [hR iR hiR_mem hiLR_ne.symm]
          · linarith [hL iL hiL_mem (Ne.symm heq),
              hiL_max i (mem_filter.2 ⟨mem_univ _, hci, hL_i⟩)]
        · by_cases heq : i = iR
          · subst heq; linarith [hL iL hiL_mem hiLR_ne]
          · linarith [hR iR hiR_mem (Ne.symm heq),
              hiR_min i (mem_filter.2 ⟨mem_univ _, hci, hL_i⟩)]]
    · rw [ite_eq_right hi]

end MeromorphicCocycle

/-! ### 3. Pommersheim's cocycle theorem for `toddRatFunctionS` -/

section RationalCocycle

private lemma eq_zero_of_hasSum_mul_pow_eq_zero {a : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → HasSum (fun N : ℕ ↦ a N * (t : ℂ) ^ N) 0) :
    ∀ N : ℕ, a N = 0 := by
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have hsum_r : Summable fun N : ℕ ↦ a N * (r : ℂ) ^ N := (h r hr_pos (half_lt_self hδ)).summable
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, ‖a N * (r : ℂ) ^ N‖ ≤ M := by
    have hev : ∀ᶠ N in Filter.cofinite, ‖a N * (r : ℂ) ^ N‖ < 1 := by
      simpa only [dist_zero_right] using
        Metric.tendsto_nhds.1 hsum_r.tendsto_cofinite_zero 1 one_pos
    rw [Filter.eventually_cofinite] at hev; let S : Finset ℕ := hev.toFinset
    refine ⟨1 + ∑ k ∈ S, ‖a k * (r : ℂ) ^ k‖, by positivity, fun N ↦ ?_⟩
    by_cases hN : N ∈ S
    · linarith [single_le_sum (f := fun k ↦ ‖a k * (r : ℂ) ^ k‖) (fun _ _ ↦ norm_nonneg _) hN]
    · have hlt : ‖a N * (r : ℂ) ^ N‖ < 1 := by simpa [S] using hN
      linarith [sum_nonneg (s := S) fun k _ ↦ norm_nonneg (a k * (r : ℂ) ^ k)]
  intro N; induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_contra haN
    have hnorm_pos : 0 < ‖a N‖ := norm_pos_iff.2 haN
    set C : ℝ := 2 * M / r ^ (N + 1)
    have hC_pos : 0 < C := by positivity
    set t : ℝ := min (r / 4) (‖a N‖ / (2 * C))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt_half : t < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hshift : HasSum (fun k : ℕ ↦ a (k + N) * (t : ℂ) ^ (k + N)) 0 := by
      have h1 := (hasSum_nat_add_iff' N (f := fun k ↦ a k * (t : ℂ) ^ k)).2
        (h t ht_pos (by dsimp only [r] at ht_lt_half; linarith))
      rwa [sum_eq_zero fun i hi ↦ by rw [ih i (mem_range.1 hi), zero_mul], sub_zero] at h1
    have hdiv : HasSum (fun k : ℕ ↦ a (k + N) * (t : ℂ) ^ k) 0 := by
      have hmul := hshift.mul_right (((t : ℂ) ^ N)⁻¹); rw [zero_mul] at hmul
      exact hmul.congr_fun fun k ↦ by
        rw [pow_add, mul_assoc,
          mul_inv_cancel_right₀ (pow_ne_zero N (Complex.ofReal_ne_zero.2 ht_pos.ne'))]
    have htail := (hasSum_nat_add_iff' 1 (f := fun k ↦ a (k + N) * (t : ℂ) ^ k)).2 hdiv
    simp only [sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at htail
    have hbd (k : ℕ) :
        ‖a (k + 1 + N) * (t : ℂ) ^ (k + 1)‖ ≤ (M / r ^ (N + 1) * t) * (1 / 2 : ℝ) ^ k := by
      have hMk := hM (k + 1 + N)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hMk
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have ha_le : ‖a (k + 1 + N)‖ ≤ M / r ^ (k + 1 + N) := (le_div_iff₀ (pow_pos hr_pos _)).2 hMk
      have hr_split : r ^ (k + 1 + N) = r ^ k * r ^ (N + 1) := by rw [← pow_add]; congr 1; omega
      calc ‖a (k + 1 + N)‖ * t ^ (k + 1)
          ≤ (M / r ^ (k + 1 + N)) * t ^ (k + 1) := mul_le_mul_of_nonneg_right ha_le (by positivity)
        _ = (M / r ^ (N + 1) * t) * (t / r) ^ k := by rw [hr_split, pow_succ, div_pow t r k]; ring
        _ ≤ (M / r ^ (N + 1) * t) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr_pos).2 (by linarith)) k)
              (by positivity)
    have hgeom : HasSum (fun k : ℕ ↦ (M / r ^ (N + 1) * t) * (1 / 2 : ℝ) ^ k) (C * t) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (M / r ^ (N + 1) * t)
      convert hg using 1; simp only [C]; ring
    have hns := hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    have hle : ‖a N‖ ≤ C * t := by
      rw [← norm_neg (a N), ← htail.tsum_eq]
      exact (norm_tsum_le_tsum_norm hns).trans
        ((hns.tsum_le_tsum hbd hgeom.summable).trans_eq hgeom.tsum_eq)
    have hCt : C * t ≤ ‖a N‖ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
    linarith

private lemma normalizedToddComplex_eq_coneToddComplex_div {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) {y : Fin n → ℂ}
    (hy : ∀ i : Fin n, ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r ≠ 0) :
    normalizedToddComplex C y =
      coneToddComplex C (fun i ↦ ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r) /
        ((C.det : ℂ) * ∏ i : Fin n, ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r) := by
  have hfin : Finite C.QuotientGroup := C.finite_quotientGroup hC
  let _ : Fintype C.QuotientGroup := Fintype.ofFinite C.QuotientGroup
  set x : Fin n → ℂ := fun i ↦ ∑ r : Fin n, (C.dualBasisRat i r : ℂ) * y r
  rw [normalizedToddComplex_eq_inv_det_mul_sum hC hy, coneToddComplex_eq_sum hC]
  have hnum : (∑ γ : C.QuotientGroup,
        ∏ i : Fin n, toddFactorComplex (C.coneCharQuot hC γ i) (x i)) =
      (∏ i : Fin n, x i) * ∑ γ : C.QuotientGroup,
        ∏ i : Fin n, (1 - C.coneCharQuot hC γ i * Complex.exp (-x i))⁻¹ := by
    rw [mul_sum]; refine sum_congr rfl fun γ _ ↦ ?_; rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by rw [toddFactorComplex_of_ne_zero _ (hy i), div_eq_mul_inv]
  have hpne : (∏ i : Fin n, x i) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hy i
  rw [hnum]; change (C.det : ℂ)⁻¹ * _ = ((∏ i, x i) * _) / ((C.det : ℂ) * ∏ i, x i)
  rw [mul_comm (C.det : ℂ), mul_div_mul_left _ _ hpne, div_eq_inv_mul]

private lemma aeval_smul_toddPolyFunctionT {n : ℕ} (C : LatticeCone n n) (N : ℕ)
    (t : ℂ) (y : Fin n → ℂ) :
    aeval (fun r ↦ t * y r) (toddPolyFunctionT C N) = t ^ N * aeval y (toddPolyFunctionT C N) := by
  have hlin (j : Fin n) :
      aeval (fun r ↦ t * y r) (dualLinearFormRat C j) = t * aeval y (dualLinearFormRat C j) := by
    simp only [dualLinearFormRat_def, map_sum, map_mul, aeval_C, aeval_X, mul_sum]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [toddPolyFunctionT_def, ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  simp only [coneToddPoly_def, map_sum, aeval_monomial, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, hlin, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, Nat.mem_antidiagonalTuple.1 hr]; ring

/-- Pommersheim's rational Todd cocycle theorem (Corollary 2.6): for any salient `(n + 1)`-cone
`D` in `ℤ^n` and any `N : ℕ`,
`∑ i, (-1)^i • toddRatFunctionS (D.deleteRay i) N = 0` in `FractionRing (MvPolynomial (Fin n) ℚ)`.
-/
theorem toddRatFunctionS_cocycle {n : ℕ} {D : LatticeCone n (n + 1)} (hD : D.IsSalientCone)
    (N : ℕ) :
    (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • toddRatFunctionS (D.deleteRay i) N) = 0 := by
  classical
  let den : Fin (n + 1) → MvPolynomial (Fin n) ℚ := fun i ↦
    if (D.deleteRay i).IsNondegenerate then
      C ((D.deleteRay i).det : ℚ) * ∏ j, dualLinearFormRat (D.deleteRay i) j
    else 1
  let num : Fin (n + 1) → MvPolynomial (Fin n) ℚ := fun i ↦
    if (D.deleteRay i).IsNondegenerate then toddPolyFunctionT (D.deleteRay i) N else 0
  have hden_ne (i : Fin (n + 1)) : den i ≠ 0 := by
    dsimp only [den]; split_ifs with hi
    · exact mul_ne_zero (by simpa using (Int.cast_ne_zero (α := ℚ)).2 hi)
        (prod_ne_zero_iff.2 fun j _ ↦ dualLinearFormRat_ne_zero hi j)
    · exact one_ne_zero
  let Q : MvPolynomial (Fin n) ℚ := ∏ i, den i
  have hQ_ne : Q ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hden_ne i
  let P : MvPolynomial (Fin n) ℚ :=
    ∑ i : Fin (n + 1), C ((-1 : ℚ) ^ (i : ℕ)) * num i * ∏ k ∈ univ.erase i, den k
  let ι := algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
  have hι_ne {p : MvPolynomial (Fin n) ℚ} (hp : p ≠ 0) : ι p ≠ 0 := fun h0 ↦
    hp (IsFractionRing.injective (MvPolynomial (Fin n) ℚ)
      (FractionRing (MvPolynomial (Fin n) ℚ)) (by simpa [ι] using h0))
  have hsum_eq :
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • toddRatFunctionS (D.deleteRay i) N) =
        ι P / ι Q := by
    have hterm (i : Fin (n + 1)) :
        (-1 : ℤ) ^ (i : ℕ) • toddRatFunctionS (D.deleteRay i) N =
          ι (C ((-1 : ℚ) ^ (i : ℕ)) * num i * ∏ k ∈ univ.erase i, den k) / ι Q := by
      have hQi : ι Q = ι (den i) * ι (∏ k ∈ univ.erase i, den k) := by
        rw [← map_mul]; exact congrArg ι (mul_prod_erase univ den (mem_univ i)).symm
      have hpe_ne : ι (∏ k ∈ univ.erase i, den k) ≠ 0 :=
        hι_ne (prod_ne_zero_iff.2 fun k _ ↦ hden_ne k)
      by_cases hi : (D.deleteRay i).IsNondegenerate
      · rw [toddRatFunctionS_of_isNondegenerate hi, hQi]
        dsimp only [num, den]; rw [ite_eq_left hi, ite_eq_left hi]
        simp only [map_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [show ι (C ((-1 : ℚ) ^ (i : ℕ))) = (-1 : _) ^ (i : ℕ) by
              rw [map_pow, map_neg, map_one, map_pow, map_neg, map_one],
          mul_div_assoc', mul_div_mul_right _ _ hpe_ne]
      · rw [toddRatFunctionS_of_not_isNondegenerate hi, zsmul_zero]
        dsimp only [num]; rw [ite_eq_right hi, mul_zero, zero_mul, map_zero, zero_div]
    simp_rw [hterm, ← sum_div, ← map_sum]; rfl
  rw [hsum_eq]; suffices hP0 : P = 0 by simp [hP0]
  have hPQ_eval (y : Fin n → ℝ) : eval y ((P * Q).map (Rat.castHom ℝ)) = 0 := by
    rw [map_mul, map_mul]
    by_cases hQy : eval y (Q.map (Rat.castHom ℝ)) = 0
    · rw [hQy, mul_zero]
    · have hy : ∀ i, (D.deleteRay i).IsNondegenerate →
          ∀ j, ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r ≠ 0 := fun i hi j hj ↦ hQy <| by
        rw [map_prod, map_prod]; refine prod_eq_zero (mem_univ i) ?_
        dsimp only [den]; rw [ite_eq_left hi, map_mul, map_mul, map_prod, map_prod]
        exact mul_eq_zero_of_right _
          (prod_eq_zero (mem_univ j) (by simpa [dualLinearFormRat_def] using hj))
      let My : ℝ := 1 + ∑ i, ∑ j, ((D.deleteRay i).det.natAbs : ℝ) *
        |∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r|
      have hMy_pos : 0 < My :=
        add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
      let cden (i : Fin (n + 1)) : ℂ := ((D.deleteRay i).det : ℂ) *
        ∏ j, ∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) * (y r : ℂ)
      have hcden_ne {i} (hi : (D.deleteRay i).IsNondegenerate) : cden i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.2 hi) (prod_ne_zero_iff.2 fun j _ ↦ by
          rw [show ∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) * (y r : ℂ) =
            ((∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r : ℝ) : ℂ) by simp]
          exact Complex.ofReal_ne_zero.2 (hy i hi j))
      let coeffN : ℕ → ℂ := fun k ↦ ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) *
        if (D.deleteRay i).IsNondegenerate then
          aeval (fun r ↦ (y r : ℂ)) (toddPolyFunctionT (D.deleteRay i) k) / cden i
        else 0
      have hcoeff_zero : ∀ k, coeffN k = 0 := by
        refine eq_zero_of_hasSum_mul_pow_eq_zero (inv_pos.2 hMy_pos) fun t ht_pos ht_lt ↦ ?_
        have hty : ∀ i, (D.deleteRay i).IsNondegenerate →
            ∀ j, ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * (t * y r) ≠ 0 := fun i hi j ↦ by
          rw [show ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * (t * y r) =
              t * ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r by
            rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring]
          exact mul_ne_zero ht_pos.ne' (hy i hi j)
        have hterm_sum (i : Fin (n + 1)) :
            HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ (i : ℕ) *
                if (D.deleteRay i).IsNondegenerate then
                  aeval (fun r ↦ (y r : ℂ)) (toddPolyFunctionT (D.deleteRay i) k) / cden i
                else 0) * (t : ℂ) ^ k)
              ((t : ℂ) ^ n * ((-1 : ℂ) ^ (i : ℕ) *
                normalizedToddComplex (D.deleteRay i) (fun r ↦ ((t * y r : ℝ) : ℂ)))) := by
          by_cases hi : (D.deleteRay i).IsNondegenerate
          · have hsmall (j : Fin n) :
                ‖(((D.deleteRay i).det.natAbs : ℂ) *
                  ∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) * ((t * y r : ℝ) : ℂ))‖ < 1 := by
              rw [show ∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) * ((t * y r : ℝ) : ℂ) =
                  ((t * ∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r : ℝ) : ℂ) by
                    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ratCast,
                      mul_sum]; exact sum_congr rfl fun r _ ↦ by ring,
                norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_pos ht_pos]
              have hle : ((D.deleteRay i).det.natAbs : ℝ) *
                  |∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r| ≤ My := by
                have h1 := single_le_sum (f := fun j' ↦ ((D.deleteRay i).det.natAbs : ℝ) *
                    |∑ r, ((D.deleteRay i).dualBasisRat j' r : ℝ) * y r|)
                  (fun _ _ ↦ by positivity) (mem_univ j)
                have h2 := single_le_sum (f := fun i' ↦ ∑ j', ((D.deleteRay i').det.natAbs : ℝ) *
                    |∑ r, ((D.deleteRay i').dualBasisRat j' r : ℝ) * y r|)
                  (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_univ i)
                dsimp only [My]; linarith
              calc ((D.deleteRay i).det.natAbs : ℝ) *
                    (t * |∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r|)
                  = t * (((D.deleteRay i).det.natAbs : ℝ) *
                      |∑ r, ((D.deleteRay i).dualBasisRat j r : ℝ) * y r|) := by ring
                _ ≤ t * My := mul_le_mul_of_nonneg_left hle ht_pos.le
                _ < My⁻¹ * My := mul_lt_mul_of_pos_right ht_lt hMy_pos
                _ = 1 := inv_mul_cancel₀ hMy_pos.ne'
            have hscaled := ((hasSum_toddPolyFunctionT_eq_coneToddComplex hi hsmall).div_const
              (cden i)).mul_left ((-1 : ℂ) ^ (i : ℕ))
            have hnorm_eq : (-1 : ℂ) ^ (i : ℕ) * (coneToddComplex (D.deleteRay i)
                  (fun j ↦ ∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) *
                    ((t * y r : ℝ) : ℂ)) / cden i) =
                (t : ℂ) ^ n * ((-1 : ℂ) ^ (i : ℕ) *
                  normalizedToddComplex (D.deleteRay i) (fun r ↦ ((t * y r : ℝ) : ℂ))) := by
              rw [normalizedToddComplex_eq_coneToddComplex_div hi fun j ↦ by
                simpa using Complex.ofReal_ne_zero.2 (hty i hi j)]
              have hfac (j : Fin n) : (∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) *
                  ((t * y r : ℝ) : ℂ)) = (t : ℂ) * ∑ r, ((D.deleteRay i).dualBasisRat j r : ℂ) *
                  (y r : ℂ) := by
                rw [mul_sum]
                exact sum_congr rfl fun r _ ↦ by simp only [Complex.ofReal_mul]; ring
              simp_rw [hfac, prod_mul_distrib, prod_const, card_fin]
              have htN_ne : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.2 ht_pos.ne')
              have hci := hcden_ne hi; dsimp only [cden] at hci ⊢; field_simp [htN_ne, hci]
            rw [hnorm_eq] at hscaled
            refine hscaled.congr_fun fun k ↦ ?_; rw [ite_eq_left hi]
            have hhom := aeval_smul_toddPolyFunctionT (D.deleteRay i) k (t : ℂ) (fun r ↦ (y r : ℂ))
            simp only [Complex.ofReal_mul] at hhom ⊢; rw [hhom]; ring
          · rw [normalizedToddComplex_of_not_isNondegenerate hi, mul_zero, mul_zero]
            exact hasSum_zero.congr_fun fun k ↦ by rw [ite_eq_right hi, mul_zero, zero_mul]
        have htot := hasSum_sum (s := univ) fun i _ ↦ hterm_sum i
        rw [show (∑ i : Fin (n + 1), (t : ℂ) ^ n * ((-1 : ℂ) ^ (i : ℕ) *
              normalizedToddComplex (D.deleteRay i) (fun r ↦ ((t * y r : ℝ) : ℂ)))) = 0 by
            rw [← mul_sum, normalizedToddComplex_cocycle hD hty, mul_zero]] at htot
        exact htot.congr_fun fun k ↦ by simp only [coeffN, sum_mul]
      have hPN_C : aeval (fun r ↦ (y r : ℂ)) P = 0 := by
        have hQ_C : aeval (fun r ↦ (y r : ℂ)) Q * coeffN N = aeval (fun r ↦ (y r : ℂ)) P := by
          simp only [coeffN, mul_sum, P, map_sum, map_mul, aeval_C]
          refine sum_congr rfl fun i _ ↦ ?_
          have hQi : aeval (fun r ↦ (y r : ℂ)) Q =
              aeval (fun r ↦ (y r : ℂ)) (den i) *
                aeval (fun r ↦ (y r : ℂ)) (∏ k ∈ univ.erase i, den k) := by
            rw [← map_mul]; exact congrArg _ (mul_prod_erase univ den (mem_univ i)).symm
          by_cases hi : (D.deleteRay i).IsNondegenerate
          · have hden_eq : aeval (fun r ↦ (y r : ℂ)) (den i) = cden i := by
              dsimp only [den, cden]; rw [ite_eq_left hi]; simp [dualLinearFormRat_def]
            rw [ite_eq_left hi, hQi, hden_eq]; dsimp only [num]; rw [ite_eq_left hi,
              show algebraMap ℚ ℂ ((-1 : ℚ) ^ (i : ℕ)) = (-1 : ℂ) ^ (i : ℕ) by simp]
            have hci := hcden_ne hi; field_simp [hci]
          · rw [ite_eq_right hi, mul_zero, mul_zero]
            dsimp only [num]; rw [ite_eq_right hi, map_zero, mul_zero, zero_mul]
        rw [← hQ_C, hcoeff_zero N, mul_zero]
      have hPN_R : eval y (P.map (Rat.castHom ℝ)) = 0 := Complex.ofReal_injective <| by
        rw [Complex.ofReal_zero, ← hPN_C, eval_map, aeval_def]
        have hhom := hom_eval₂ P (Rat.castHom ℝ) Complex.ofRealHom y
        rwa [show Complex.ofRealHom.comp (Rat.castHom ℝ) = algebraMap ℚ ℂ from
          RingHom.ext fun q ↦ by simp] at hhom
      rw [hPN_R, zero_mul]
  have hPQ : P * Q = 0 := map_injective (Rat.castHom ℝ) Rat.cast_injective <| by
    rw [map_zero]; exact MvPolynomial.funext fun y ↦ (hPQ_eval y).trans (map_zero _).symm
  exact (mul_eq_zero.1 hPQ).resolve_right hQ_ne

/-- Unconditional Pommersheim cocycle theorem: for every dimension `n` and degree `N`,
`C ↦ toddRatFunctionS C N` is an alternating cone cocycle. -/
theorem isAlternatingConeCocycle_toddRatFunctionS (n N : ℕ) :
    IsAlternatingConeCocycle (fun C : LatticeCone n n ↦ toddRatFunctionS C N) :=
  ⟨fun _ hC ↦ toddRatFunctionS_of_not_isNondegenerate hC N,
   fun C σ ↦ toddRatFunctionS_permuteRays C σ N,
   fun _ hD ↦ toddRatFunctionS_cocycle hD N⟩

end RationalCocycle

/-! ### 4. Fulton unimodular Todd decompositions and Dedekind-cone integrality (Theorem 4.5) -/

section FultonToddIntegrality

/-- Unconditional Fulton unimodular Todd decomposition: every nondegenerate `n`-cone `C`
decomposes into unimodular cones of the same orientation whose rational Todd functions sum to
`toddRatFunctionS C N`. -/
theorem toddRatFunctionS_eq_sum_of_unimodular_subdivision {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) (N : ℕ) :
    ∃ cones : List (LatticeCone n n),
      (∀ D ∈ cones, D.det = C.orientationSign) ∧
      (∀ D ∈ cones, ∀ r j : Fin n, 0 ≤ C.dualCoordRat (D.vec r) j) ∧
      toddRatFunctionS C N = (cones.map fun D ↦ toddRatFunctionS D N).sum := by
  obtain ⟨cones, hdet, hnn, hsub⟩ := exists_unimodular_subdivision hC
  exact ⟨cones, hdet, hnn,
    (isAlternatingConeCocycle_toddRatFunctionS n N).eq_sum_of_sub_mem hsub⟩

/-- Unconditional Fulton inner/outer Todd decomposition for `dedekindCone q p hq hp h0`
(`2 ≤ q`). -/
theorem toddRatFunctionS_eq_outer_add_inner_dedekindCone {d q : ℕ} (hq : 1 ≤ q)
    (p : Fin d → ℤ) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1)
    (hq2 : 2 ≤ q) (N : ℕ) :
    let C := dedekindCone q p hq hp h0
    ∃ (outer : Fin (d + 1) → LatticeCone (d + 1) (d + 1))
      (inner : List (LatticeCone (d + 1) (d + 1))),
      (∀ j : Fin (d + 1), (outer j).det = 1 ∧ (outer j).deleteRay j = C.deleteRay j ∧
        (∀ r : Fin (d + 1), 0 < C.dualCoordRat ((outer j).vec j) r)) ∧
      (∀ D ∈ inner, D.det = 1 ∧
        (∀ k r : Fin (d + 1), 0 ≤ C.dualCoordRat (D.vec k) r) ∧
        (∀ k r : Fin (d + 1), ¬ ∃ c : ℚ, D.dualBasisRat k = c • C.dualBasisRat r)) ∧
      toddRatFunctionS C N =
        (∑ j : Fin (d + 1), toddRatFunctionS (outer j) N) +
          (inner.map fun D ↦ toddRatFunctionS D N).sum := by
  obtain ⟨outer, inner, houter, hinner, hsub⟩ :=
    exists_unimodular_inner_outer_subdivision_dedekindCone hq p hp h0 hq2
  exact ⟨outer, inner, houter, fun D hD ↦ ⟨(hinner D hD).1, (hinner D hD).2.1, (hinner D hD).2.2.2⟩,
    (isAlternatingConeCocycle_toddRatFunctionS (d + 1) N).eq_outer_add_inner_of_sub_mem hsub⟩

private lemma prime_linearForm_rat {n : ℕ} {a : Fin n → ℚ} (ha : ∃ r, a r ≠ 0) :
    Prime (∑ r : Fin n, C (a r) * X r) := by
  obtain ⟨r₀, hr₀⟩ := ha
  let L : MvPolynomial (Fin n) ℚ := ∑ r : Fin n, C (a r) * X r
  let invX : MvPolynomial (Fin n) ℚ := C (a r₀)⁻¹ * (X r₀ - ∑ r ∈ univ.erase r₀, C (a r) * X r)
  let φ := aeval (R := ℚ) (Function.update (X (R := ℚ)) r₀ invX)
  let ψ := aeval (R := ℚ) (Function.update (X (R := ℚ)) r₀ L)
  have hφψ : φ.comp ψ = AlgHom.id ℚ _ := algHom_ext fun r ↦ by
    by_cases h : r = r₀
    · rw [h]; simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, aeval_X, Function.update_self,
        L, map_sum, map_mul, ← algebraMap_eq, AlgHom.commutes]
      simp only [algebraMap_eq]
      rw [← add_sum_erase _ _ (mem_univ r₀),
        show (∑ x ∈ univ.erase r₀, C (a x) * φ (X x)) = ∑ x ∈ univ.erase r₀, C (a x) * X x from
          sum_congr rfl fun x hx ↦ by simp [φ, Function.update_of_ne (mem_erase.1 hx).1]]
      simp only [φ, aeval_X, Function.update_self, invX, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hr₀, map_one, one_mul, sub_add_cancel]
    · simp [φ, ψ, Function.update_of_ne h]
  have hψφ : ψ.comp φ = AlgHom.id ℚ _ := algHom_ext fun r ↦ by
    by_cases h : r = r₀
    · rw [h]; simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, aeval_X, Function.update_self,
        invX, map_mul, map_sub, map_sum, ← algebraMap_eq, AlgHom.commutes]
      simp only [algebraMap_eq]
      rw [show (∑ x ∈ univ.erase r₀, C (a x) * ψ (X x)) = ∑ x ∈ univ.erase r₀, C (a x) * X x from
            sum_congr rfl fun x hx ↦ by simp [ψ, Function.update_of_ne (mem_erase.1 hx).1]]
      simp only [ψ, aeval_X, Function.update_self]
      rw [show L - ∑ x ∈ univ.erase r₀, C (a x) * X x = C (a r₀) * X r₀ by
            dsimp only [L]; rw [← add_sum_erase _ _ (mem_univ r₀)]; ring,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr₀, map_one, one_mul]
    · simp [φ, ψ, Function.update_of_ne h]
  let e := AlgEquiv.ofAlgHom ψ φ hψφ hφψ
  change Prime L
  rw [show L = e (X r₀) by simp [e, ψ]]
  exact (MulEquiv.prime_iff e.toMulEquiv).2 MvPolynomial.prime_X

private lemma coeff_single_linearForm {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (r : Fin n) :
    (∑ s : Fin n, C (a s) * X s).coeff (Finsupp.single r 1) = a r := by
  rw [coeff_sum]; simp_rw [coeff_C_mul, coeff_X]
  rw [sum_eq_single r (fun s _ hsr ↦ by simp [Finsupp.single_eq_single_iff, hsr])
    (fun h ↦ absurd (mem_univ r) h)]; simp

private lemma exists_smul_of_linearForm_dvd {n : ℕ} {a b : Fin n → ℚ}
    (hdvd : (∑ r : Fin n, C (a r) * X r) ∣ (∑ r : Fin n, C (b r) * X r)) :
    ∃ c : ℚ, b = c • a := by
  obtain ⟨g, hg⟩ := hdvd
  refine ⟨g.coeff 0, funext fun r ↦ ?_⟩
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℚ ↦ p.coeff (Finsupp.single r 1)) hg
  rw [coeff_single_linearForm, sum_mul, coeff_sum] at hc
  have hterm (s : Fin n) :
      (C (a s) * X s * g).coeff (Finsupp.single r 1) = if s = r then a s * g.coeff 0 else 0 := by
    rw [mul_assoc, coeff_C_mul, X, coeff_monomial_mul']
    by_cases hsr : s = r
    · subst hsr; simp
    · have hnot : ¬ Finsupp.single s 1 ≤ Finsupp.single r 1 := fun hle ↦ by
        have := hle s; simp [Finsupp.single_eq_of_ne hsr] at this
      rw [ite_eq_right hnot, ite_eq_right hsr, mul_zero]
  simp_rw [hterm] at hc; simpa [mul_comm] using hc

private lemma dvd_of_dvd_mul_left_of_prime_prod {ι R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → R) {K P : R}
    (hf : ∀ a ∈ s, Prime (f a) ∧ ¬ f a ∣ K) (hdvd : (∏ a ∈ s, f a) ∣ K * P) :
    (∏ a ∈ s, f a) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd ⊢
    obtain ⟨hpa, hnd⟩ := hf a (mem_insert_self a s)
    obtain ⟨P', rfl⟩ := (hpa.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) hdvd)).resolve_left hnd
    have hrest : (∏ b ∈ s, f b) ∣ K * P' := by
      obtain ⟨q, hq⟩ := hdvd; exact ⟨q, mul_left_cancel₀ hpa.ne_zero (by linear_combination hq)⟩
    exact mul_dvd_mul_left (f a) (ih (fun b hb ↦ hf b (mem_insert_of_mem hb)) hrest)

private lemma exists_int_of_prim_mul_eq_int {n : ℕ} {B G : MvPolynomial (Fin n) ℤ}
    {F : MvPolynomial (Fin n) ℚ}
    (hB : ∀ q : ℕ, B ∈ primitiveModSubmonoid n q)
    (hmul : B.map (Int.castRingHom ℚ) * F = G.map (Int.castRingHom ℚ)) :
    ∃ H : MvPolynomial (Fin n) ℤ, F = H.map (Int.castRingHom ℚ) := by
  let M : ℕ := ∏ d ∈ F.support, (F.coeff d).den
  have hM : 0 < M := prod_pos fun d _ ↦ (F.coeff d).pos
  let h : MvPolynomial (Fin n) ℤ :=
    ∑ d ∈ F.support, monomial d (((M / (F.coeff d).den : ℕ) : ℤ) * (F.coeff d).num)
  have hh : ((M : ℚ) ^ 1) • F = h.map (Int.castRingHom ℚ) := by
    ext d; rw [pow_one, coeff_smul, smul_eq_mul, coeff_map, coeff_sum]; simp_rw [coeff_monomial]
    by_cases hd : d ∈ F.support
    · rw [sum_eq_single d (fun b _ hbd ↦ by simp [hbd]) (fun h' ↦ absurd hd h')]
      simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
      have hM_eq : (M : ℚ) = ((M / (F.coeff d).den : ℕ) : ℚ) * ((F.coeff d).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel (dvd_prod_of_mem _ hd)).symm
      rw [hM_eq, mul_assoc, mul_comm ((F.coeff d).den : ℚ), Rat.mul_den_eq_num]
    · rw [sum_eq_zero fun b hb ↦ by have hne : b ≠ d := fun h' ↦ hd (h' ▸ hb); simp [hne],
        notMem_support_iff.1 hd]; simp
  exact int_of_mem_primitiveModSubmonoid_and_pow_dvd hM ⟨B, hB M, G, hmul⟩ ⟨1, h, hh⟩

private lemma exists_int_todd_of_det_eq_one {n : ℕ} {D : LatticeCone n n} (hD : D.det = 1)
    (N : ℕ) :
    ∃ (L : Fin n → MvPolynomial (Fin n) ℤ) (P : MvPolynomial (Fin n) ℤ),
      (∀ k, (L k).map (Int.castRingHom ℚ) = dualLinearFormRat D k) ∧
      (∀ k q, L k ∈ primitiveModSubmonoid n q) ∧
      C (Bernoulli.multiIndexToddDenom N n : ℚ) * toddPolyFunctionT D N =
        P.map (Int.castRingHom ℚ) ∧
      ∀ P₀ : MvPolynomial (Fin n) ℤ,
        C (Bernoulli.multiIndexToddDenom N n : ℚ) * nonsingularToddPoly n N =
          P₀.map (Int.castRingHom ℚ) →
        P = aeval L P₀ := by
  have hDns : D.IsNonsingular := by simp [hD]
  have hDnd := hDns.isNondegenerate
  choose u hu using ((LatticeCone.isNonsingular_tfae hDnd).out 1 6).1 hDns
  let L : Fin n → MvPolynomial (Fin n) ℤ := fun k ↦ ∑ r : Fin n, C (u k r) * X r
  have hL_map (k : Fin n) : (L k).map (Int.castRingHom ℚ) = dualLinearFormRat D k := by
    simp only [L, dualLinearFormRat_def, map_sum, map_mul, map_C, map_X, Int.coe_castRingHom]
    exact sum_congr rfl fun r _ ↦ by rw [hu k r]
  have hL_prim (k : Fin n) (q : ℕ) : L k ∈ primitiveModSubmonoid n q := by
    rw [mem_primitiveModSubmonoid_iff, isCoprimeContent_iff_exists_not_dvd_coeff]
    intro p hp _; by_contra hall; push Not at hall
    have h1 : (∑ r : Fin n, u k r * D.vec k r) = 1 := Int.cast_injective (α := ℚ) <| by
      have hsum := LatticeCone.sum_dualBasisRat_mul_vec hDnd k k
      simp_rw [hu k] at hsum; simpa using hsum
    have hdvd1 : (p : ℤ) ∣ 1 := h1 ▸ dvd_sum fun r _ ↦ by
      have hr := hall (Finsupp.single r 1)
      rw [coeff_single_linearForm] at hr; exact dvd_mul_of_dvd_left hr _
    exact hp.not_dvd_one (Int.ofNat_dvd.1 hdvd1)
  obtain ⟨P₀, hP₀⟩ := d_mul_nonsingularToddPoly_mem_int n N
  refine ⟨L, aeval L P₀, hL_map, hL_prim, ?_, fun P₁ hP₁ ↦ ?_⟩
  · rw [toddPolyFunctionT_def, coneToddPoly_of_isNonsingular hDns N,
      show C (Bernoulli.multiIndexToddDenom N n : ℚ) =
        aeval (dualLinearFormRat D) (C (Bernoulli.multiIndexToddDenom N n : ℚ)) by simp,
      ← map_mul, hP₀, aeval_def, aeval_def, eval₂_map, hom_eval₂]
    congr 1; · ext z; simp
    · funext k; exact (hL_map k).symm
  · rw [map_injective (Int.castRingHom ℚ) Int.cast_injective (hP₀.symm.trans hP₁)]

private lemma mul_toddRatFunctionS_of_det_eq_one {n : ℕ} {D : LatticeCone n n} (hD : D.det = 1)
    (N : ℕ) {K P : MvPolynomial (Fin n) ℤ}
    (hK : (∏ k, dualLinearFormRat D k) = K.map (Int.castRingHom ℚ))
    (hP : C (Bernoulli.multiIndexToddDenom N n : ℚ) * toddPolyFunctionT D N =
      P.map (Int.castRingHom ℚ)) :
    let ι := algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
    ι (K.map (Int.castRingHom ℚ)) *
        (ι (C (Bernoulli.multiIndexToddDenom N n : ℚ)) * toddRatFunctionS D N) =
      ι (P.map (Int.castRingHom ℚ)) := by
  intro ι
  have hnd : D.IsNondegenerate := by rw [LatticeCone.isNondegenerate_iff, hD]; norm_num
  have hKne : ι (K.map (Int.castRingHom ℚ)) ≠ 0 := fun h0 ↦
    prod_ne_zero_iff.2 (fun k _ ↦ dualLinearFormRat_ne_zero hnd k) <|
      hK.trans (IsFractionRing.injective (MvPolynomial (Fin n) ℚ)
        (FractionRing (MvPolynomial (Fin n) ℚ)) (by simpa [ι] using h0))
  rw [toddRatFunctionS_of_isNondegenerate hnd, hD, Int.cast_one, map_one, one_mul, ← mul_div_assoc]
  change ι (K.map (Int.castRingHom ℚ)) *
      (ι (C (Bernoulli.multiIndexToddDenom N n : ℚ)) * ι (toddPolyFunctionT D N) /
        ι (∏ k, dualLinearFormRat D k)) = _
  rw [← map_mul ι (C _), hP, hK, mul_div_cancel₀ _ hKne]

/-- Pure `E`-coordinate outer/inner integrality identity for any `(d + 1)`-cone `Cone` with
`Cone.det = q` (`0 < q`) admitting a unimodular outer/inner Todd decomposition whose inner facets
avoid all facet hyperplanes of `Cone`. -/
private lemma exists_int_outer_inner_E {d q : ℕ} (hq : 0 < q) (N : ℕ)
    {Cone : LatticeCone (d + 1) (d + 1)} (hCdet : Cone.det = (q : ℤ))
    {outer : Fin (d + 1) → LatticeCone (d + 1) (d + 1)}
    {inner : List (LatticeCone (d + 1) (d + 1))}
    (houter : ∀ j, (outer j).det = 1 ∧ (outer j).deleteRay j = Cone.deleteRay j)
    (hinner : ∀ D ∈ inner, D.det = 1 ∧
      ∀ k r : Fin (d + 1), ¬ ∃ c : ℚ, D.dualBasisRat k = c • Cone.dualBasisRat r)
    (hcoc : toddRatFunctionS Cone N =
      (∑ j : Fin (d + 1), toddRatFunctionS (outer j) N) +
        (inner.map fun D ↦ toddRatFunctionS D N).sum)
    {P₀ : MvPolynomial (Fin (d + 1)) ℤ}
    (hP₀ : C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) *
        nonsingularToddPoly (d + 1) N = P₀.map (Int.castRingHom ℚ)) :
    ∃ (L_out : Fin (d + 1) → Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ)
      (F_C G_E : MvPolynomial (Fin (d + 1)) ℤ),
      (∀ j k, (L_out j k).map (Int.castRingHom ℚ) = dualLinearFormRat (outer j) k) ∧
      (∀ j, (L_out j j).map (Int.castRingHom ℚ) = C (q : ℚ) * dualLinearFormRat Cone j) ∧
      C (q : ℚ) ^ d * (C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) *
          toddPolyFunctionT Cone N) = F_C.map (Int.castRingHom ℚ) ∧
      (∏ j : Fin (d + 1), L_out j j) * G_E =
        (∏ j : Fin (d + 1), ∏ k ∈ univ.erase j, L_out j k) * F_C -
          ∑ j : Fin (d + 1),
            (∏ j' ∈ univ.erase j, L_out j' j') *
              (∏ j' ∈ univ.erase j, ∏ k ∈ univ.erase j', L_out j' k) *
              aeval (L_out j) P₀ := by
  classical
  have hC : Cone.IsNondegenerate := by rw [LatticeCone.isNondegenerate_iff, hCdet]; omega
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  set dT : ℕ := Bernoulli.multiIndexToddDenom N (d + 1)
  choose L_out P_out hL_out_map hL_out_prim hP_out_map hP_out_eq using
    fun j : Fin (d + 1) ↦ exists_int_todd_of_det_eq_one (houter j).1 N
  choose L_in P_in hL_in_map hL_in_prim hP_in_map _ using
    fun idx : Fin inner.length ↦
      exists_int_todd_of_det_eq_one (hinner (inner.get idx) (List.get_mem _ _)).1 N
  have hL_diag (j : Fin (d + 1)) :
      (L_out j j).map (Int.castRingHom ℚ) = C (q : ℚ) * dualLinearFormRat Cone j := by
    rw [hL_out_map j j, dualLinearFormRat_def, dualLinearFormRat_def, mul_sum]
    have hdb := dualBasisRat_self_of_det_eq_one_of_deleteRay_eq hC (houter j).1 (houter j).2
    rw [hCdet] at hdb
    refine sum_congr rfl fun r _ ↦ ?_
    have hr := congrFun hdb r; simp only [Pi.smul_apply, smul_eq_mul] at hr
    rw [hr, map_mul, mul_assoc]; simp
  let D_diag : MvPolynomial (Fin (d + 1)) ℤ := ∏ j, L_out j j
  let H_j : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ := fun j ↦ ∏ k ∈ univ.erase j, L_out j k
  let H_off : MvPolynomial (Fin (d + 1)) ℤ := ∏ j, H_j j
  let K_i : Fin inner.length → MvPolynomial (Fin (d + 1)) ℤ := fun idx ↦ ∏ k, L_in idx k
  let K_in : MvPolynomial (Fin (d + 1)) ℤ := ∏ idx, K_i idx
  have hH_prim (m : ℕ) : H_off ∈ primitiveModSubmonoid (d + 1) m :=
    Submonoid.prod_mem _ fun j _ ↦ Submonoid.prod_mem _ fun k _ ↦ hL_out_prim j k m
  have hK_prim (m : ℕ) : K_in ∈ primitiveModSubmonoid (d + 1) m :=
    Submonoid.prod_mem _ fun idx _ ↦ Submonoid.prod_mem _ fun k _ ↦ hL_in_prim idx k m
  let ι := algebraMap (MvPolynomial (Fin (d + 1)) ℚ) (FractionRing (MvPolynomial (Fin (d + 1)) ℚ))
  let castQ : MvPolynomial (Fin (d + 1)) ℤ →+* MvPolynomial (Fin (d + 1)) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  have hout_eq (j : Fin (d + 1)) :
      ι (castQ D_diag) * ι (castQ H_off) * (ι (C (dT : ℚ)) * toddRatFunctionS (outer j) N) =
        ι (castQ ((∏ j' ∈ univ.erase j, L_out j' j') *
          (∏ j' ∈ univ.erase j, H_j j') * P_out j)) := by
    have hcore := mul_toddRatFunctionS_of_det_eq_one (houter j).1 N
      (K := L_out j j * H_j j)
      (by rw [← mul_prod_erase _ _ (mem_univ j), map_mul, hL_out_map j j]; congr 1
          simp only [H_j, map_prod]; exact prod_congr rfl fun k _ ↦ (hL_out_map j k).symm)
      (hP_out_map j)
    have hD : D_diag = L_out j j * ∏ j' ∈ univ.erase j, L_out j' j' :=
      (mul_prod_erase univ (fun j' ↦ L_out j' j') (mem_univ j)).symm
    have hH : H_off = H_j j * ∏ j' ∈ univ.erase j, H_j j' :=
      (mul_prod_erase univ H_j (mem_univ j)).symm
    rw [hD, hH]; simp only [map_mul] at hcore ⊢
    calc (ι (castQ (L_out j j)) * ι (castQ (∏ j' ∈ univ.erase j, L_out j' j'))) *
            (ι (castQ (H_j j)) * ι (castQ (∏ j' ∈ univ.erase j, H_j j'))) *
            (ι (C (dT : ℚ)) * toddRatFunctionS (outer j) N)
        = (ι (castQ (∏ j' ∈ univ.erase j, L_out j' j')) * ι (castQ (∏ j' ∈ univ.erase j, H_j j'))) *
            (ι (castQ (L_out j j)) * ι (castQ (H_j j)) *
              (ι (C (dT : ℚ)) * toddRatFunctionS (outer j) N)) := by ring
      _ = _ := by rw [hcore]
  have hin_eq (idx : Fin inner.length) :
      ι (castQ K_in) * (ι (C (dT : ℚ)) * toddRatFunctionS (inner.get idx) N) =
        ι (castQ ((∏ idx' ∈ univ.erase idx, K_i idx') * P_in idx)) := by
    have hcore := mul_toddRatFunctionS_of_det_eq_one (hinner _ (List.get_mem _ _)).1 N
      (K := K_i idx)
      (by simp only [K_i, map_prod]; exact prod_congr rfl fun k _ ↦ (hL_in_map idx k).symm)
      (hP_in_map idx)
    rw [show K_in = K_i idx * ∏ idx' ∈ univ.erase idx, K_i idx' from
      (mul_prod_erase univ K_i (mem_univ idx)).symm]
    simp only [map_mul]
    rw [mul_comm (ι (castQ (K_i idx))), mul_assoc, hcore]
  have hC_eq :
      ι (castQ D_diag) * (ι (C (dT : ℚ)) * toddRatFunctionS Cone N) =
        ι (C (q : ℚ) ^ d * (C (dT : ℚ) * toddPolyFunctionT Cone N)) := by
    rw [toddRatFunctionS_of_isNondegenerate hC, hCdet, Int.cast_natCast, ← mul_div_assoc]
    change ι (castQ D_diag) * (ι (C (dT : ℚ)) * ι (toddPolyFunctionT Cone N) /
        ι (C (q : ℚ) * ∏ j, dualLinearFormRat Cone j)) = _
    rw [← map_mul ι (C (dT : ℚ))]
    have hD_eq : castQ D_diag = C (q : ℚ) ^ d * (C (q : ℚ) * ∏ j, dualLinearFormRat Cone j) := by
      simp only [D_diag, map_prod]
      rw [prod_congr rfl fun j _ ↦ hL_diag j, prod_mul_distrib, prod_const, card_fin,
        pow_succ, mul_assoc]
    have hden_ne : ι (C (q : ℚ) * ∏ j, dualLinearFormRat Cone j) ≠ 0 := fun h0 ↦
      mul_ne_zero (C_ne_zero.2 hq0) (prod_ne_zero_iff.2 fun j _ ↦ dualLinearFormRat_ne_zero hC j)
        (hι_inj (by simpa [ι] using h0))
    rw [hD_eq, map_mul, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hden_ne, ← map_mul]
  let P_out_sum : MvPolynomial (Fin (d + 1)) ℤ :=
    ∑ j, (∏ j' ∈ univ.erase j, L_out j' j') * (∏ j' ∈ univ.erase j, H_j j') * P_out j
  let P_in_sum : MvPolynomial (Fin (d + 1)) ℤ :=
    ∑ idx : Fin inner.length, (∏ idx' ∈ univ.erase idx, K_i idx') * P_in idx
  have hmain_frac :
      ι (castQ (H_off * K_in) * (C (q : ℚ) ^ d * (C (dT : ℚ) * toddPolyFunctionT Cone N))) =
        ι (castQ (K_in * P_out_sum + D_diag * H_off * P_in_sum)) := by
    have hlist_eq : (inner.map fun D ↦ toddRatFunctionS D N).sum =
        ∑ idx : Fin inner.length, toddRatFunctionS (inner.get idx) N := by
      rw [← List.sum_ofFn]; congr 1; exact List.ext_get (by simp) (by simp)
    have h1 := congrArg (fun x ↦ ι (castQ D_diag) * ι (castQ H_off) * ι (castQ K_in) *
        (ι (C (dT : ℚ)) * x)) hcoc
    rw [hlist_eq, mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum] at h1
    rw [show ι (castQ D_diag) * ι (castQ H_off) * ι (castQ K_in) *
            (ι (C (dT : ℚ)) * toddRatFunctionS Cone N) =
          ι (castQ (H_off * K_in) * (C (q : ℚ) ^ d * (C (dT : ℚ) * toddPolyFunctionT Cone N))) by
          rw [map_mul, map_mul, map_mul, ← hC_eq]; ring,
      show (∑ j, ι (castQ D_diag) * ι (castQ H_off) * ι (castQ K_in) *
            (ι (C (dT : ℚ)) * toddRatFunctionS (outer j) N)) = ι (castQ (K_in * P_out_sum)) by
          rw [map_mul, map_mul, show P_out_sum = _ from rfl, map_sum, map_sum, mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [← hout_eq j]; ring,
      show (∑ idx : Fin inner.length, ι (castQ D_diag) * ι (castQ H_off) * ι (castQ K_in) *
            (ι (C (dT : ℚ)) * toddRatFunctionS (inner.get idx) N)) =
          ι (castQ (D_diag * H_off * P_in_sum)) by
          rw [map_mul, map_mul, map_mul, map_mul, show P_in_sum = _ from rfl, map_sum, map_sum,
            mul_sum]
          exact sum_congr rfl fun idx _ ↦ by rw [← hin_eq idx]; ring,
      ← map_add, ← map_add] at h1
    exact h1
  obtain ⟨F_C, hF_C⟩ := exists_int_of_prim_mul_eq_int (B := H_off * K_in)
    (fun m ↦ Submonoid.mul_mem _ (hH_prim m) (hK_prim m)) (hι_inj hmain_frac)
  have hrel_Q : castQ K_in * castQ (H_off * F_C - P_out_sum) =
      castQ D_diag * castQ (H_off * P_in_sum) := by
    have hq_eq := hι_inj hmain_frac; rw [hF_C] at hq_eq
    simp only [castQ, map_mul, map_add, map_sub] at hq_eq ⊢; linear_combination hq_eq
  have hD_dvd_Q : castQ D_diag ∣ castQ (H_off * F_C - P_out_sum) := by
    rw [show castQ D_diag = ∏ j, castQ (L_out j j) from map_prod _ _ _]
    refine dvd_of_dvd_mul_left_of_prime_prod univ (fun j ↦ castQ (L_out j j)) (fun j _ ↦ ?_)
      ⟨castQ (H_off * P_in_sum), by rw [← map_prod]; exact hrel_Q⟩
    have h1 : castQ (L_out j j) = ∑ r, C ((q : ℚ) * Cone.dualBasisRat j r) * X r := by
      change (L_out j j).map (Int.castRingHom ℚ) = _
      rw [hL_diag j, dualLinearFormRat_def, mul_sum]
      exact sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]
    have hprime_j : Prime (castQ (L_out j j)) := by
      rw [h1]; refine prime_linearForm_rat ?_; by_contra hall; push Not at hall
      exact dualLinearFormRat_ne_zero hC j <| by
        rw [dualLinearFormRat_def]
        exact sum_eq_zero fun r _ ↦ by
          rw [(mul_eq_zero.1 (hall r)).resolve_left hq0, map_zero, zero_mul]
    refine ⟨hprime_j, fun hdvdK ↦ ?_⟩
    rw [show castQ K_in = ∏ idx : Fin inner.length, ∏ k, castQ (L_in idx k) by
      simp [K_in, K_i, map_prod]] at hdvdK
    obtain ⟨idx, -, hdvd_i⟩ := hprime_j.exists_mem_finset_dvd hdvdK
    obtain ⟨k, -, hdvd_ik⟩ := hprime_j.exists_mem_finset_dvd hdvd_i
    rw [h1, show castQ (L_in idx k) = ∑ r, C ((inner.get idx).dualBasisRat k r) * X r by
      simpa [castQ, dualLinearFormRat_def] using hL_in_map idx k] at hdvd_ik
    obtain ⟨α, hα⟩ := exists_smul_of_linearForm_dvd hdvd_ik
    exact (hinner _ (List.get_mem _ _)).2 k j ⟨α * (q : ℚ), funext fun r ↦ by
      have hr := congrFun hα r; simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢; linarith⟩
  obtain ⟨G_Q, hG_Q⟩ := hD_dvd_Q
  have hK_mul_G : castQ K_in * G_Q = castQ (H_off * P_in_sum) :=
    mul_left_cancel₀ (show castQ D_diag ≠ 0 by
      rw [show castQ D_diag = ∏ j, castQ (L_out j j) from map_prod _ _ _]
      exact prod_ne_zero_iff.2 fun j _ ↦ by
        rw [show castQ (L_out j j) = C (q : ℚ) * dualLinearFormRat Cone j from hL_diag j]
        exact mul_ne_zero (by simpa using hq0) (dualLinearFormRat_ne_zero hC j)) <| by
      rw [← mul_assoc, mul_comm (castQ D_diag), mul_assoc, ← hG_Q, hrel_Q]
  obtain ⟨G_E, hG_E⟩ := exists_int_of_prim_mul_eq_int hK_prim hK_mul_G
  refine ⟨L_out, F_C, G_E, hL_out_map, hL_diag, hF_C, ?_⟩
  have hpoly_E : D_diag * G_E = H_off * F_C - P_out_sum :=
    map_injective (Int.castRingHom ℚ) Int.cast_injective <| by
      change castQ (D_diag * G_E) = castQ (H_off * F_C - P_out_sum); rw [map_mul, ← hG_E, ← hG_Q]
  simpa only [D_diag, H_off, H_j, show P_out_sum = ∑ j, (∏ j' ∈ univ.erase j, L_out j' j') *
      (∏ j' ∈ univ.erase j, H_j j') * aeval (L_out j) P₀ from
    sum_congr rfl fun j _ ↦ by rw [hP_out_eq j P₀ hP₀]] using hpoly_E

/-- Explicit `S_q`-primitive outer/inner polynomial identity (Proposition 4.2, Equations (23)–(25),
and Theorem 4.5) for `C = dedekindCone q p hq hp h0` (`2 ≤ q`):
for the integer Todd polynomial `P₀` (`d_{N, d+1} * nonsingularToddPoly (d+1) N`), there exist
outer unimodular cones `outer j` with off-diagonal dual slopes `c j k` satisfying
`q ∣ p_ext j * c j k + p_ext k`, an integral Todd polynomial `P_C` for `C`, and an integral inner
numerator `G_inner` such that in `ℤ[x₀, …, x_d]`:
`s * P_C = (q * ∏ r, X r) * G_inner + ∑ j, (∏ r ≠ j, X r) * (∏ j' ≠ j, sOuter j') * T_outer_B j`
with `s = ∏ j, sOuter j ∈ primitiveModSubmonoid (d + 1) q`. -/
theorem exists_outer_inner_primitive_todd_dedekindCone {d q : ℕ} (hq : 1 ≤ q)
    (p : Fin d → ℤ) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1)
    (hq2 : 2 ≤ q) (N : ℕ) {P₀ : MvPolynomial (Fin (d + 1)) ℤ}
    (hP₀ : C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) *
        nonsingularToddPoly (d + 1) N = P₀.map (Int.castRingHom ℚ)) :
    let Cone := dedekindCone q p hq hp h0
    ∃ (c : Fin (d + 1) → Fin (d + 1) → ℤ) (P_C G_inner : MvPolynomial (Fin (d + 1)) ℤ),
      (∀ j k : Fin (d + 1), k ≠ j →
        (q : ℤ) ∣ Fin.lastCases (-1 : ℤ) p j * c j k + Fin.lastCases (-1 : ℤ) p k) ∧
      C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) * coneToddPoly Cone N =
        P_C.map (Int.castRingHom ℚ) ∧
      let sOuter : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ := fun j ↦
        ∏ k ∈ univ.erase j, (X k + C (c j k) * X j)
      let T_outer : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ := fun j ↦
        aeval (fun k ↦
          if k = j then C (q : ℤ) * X j else X k + C (c j k) * X j) P₀
      (∏ j : Fin (d + 1), sOuter j) ∈ primitiveModSubmonoid (d + 1) q ∧
      (∏ j : Fin (d + 1), sOuter j) * P_C =
        (C (q : ℤ) * ∏ r : Fin (d + 1), X r) * G_inner +
          ∑ j : Fin (d + 1),
            (∏ r ∈ univ.erase j, X r) * (∏ j' ∈ univ.erase j, sOuter j') * T_outer j := by
  classical
  have hC := isNondegenerate_dedekindCone q p hq hp h0
  have hCdet := det_dedekindCone q p hq hp h0
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨outer, inner, houter, hinner, hcoc⟩ :=
    toddRatFunctionS_eq_outer_add_inner_dedekindCone hq p hp h0 hq2 N
  have hoff (j k : Fin (d + 1)) :
      ∃ cjk : ℤ, k ≠ j →
        (outer j).dualBasisRat k = (dedekindCone q p hq hp h0).dualBasisRat k +
          (cjk : ℚ) • (dedekindCone q p hq hp h0).dualBasisRat j ∧
        (q : ℤ) ∣ Fin.lastCases (-1 : ℤ) p j * cjk + Fin.lastCases (-1 : ℤ) p k := by
    by_cases hkj : k = j
    · exact ⟨0, fun h ↦ absurd hkj h⟩
    · have hns : (outer j).IsNonsingular := by simp [(houter j).1]
      obtain ⟨cjk, hdb, hdc⟩ :=
        dualBasisRat_ne_of_isNonsingular_of_deleteRay_eq hC hns hkj (houter j).2.1
      exact ⟨cjk, fun _ ↦
        ⟨hdb, dedekind_outer_dualCoordRat_dvd hq p hp h0 hns hkj (houter j).2.1 hdc⟩⟩
  choose c hc using hoff
  dsimp only
  generalize hCone : dedekindCone q p hq hp h0 = Cone at hC hCdet houter hinner hcoc hc ⊢
  obtain ⟨L_out, F_C, G_E, hL_out_map, hL_diag, hF_C, hpoly_E⟩ :=
    exists_int_outer_inner_E (show 0 < q by omega) N hCdet
      (fun j ↦ ⟨(houter j).1, (houter j).2.1⟩)
      (fun D hD ↦ ⟨(hinner D hD).1, (hinner D hD).2.2⟩) hcoc hP₀
  let castQ : MvPolynomial (Fin (d + 1)) ℤ →+* MvPolynomial (Fin (d + 1)) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  let φZ := aeval (R := ℤ) fun r : Fin (d + 1) ↦ ∑ l, C (Cone.vec l r) * X l
  let φQ := aeval (R := ℚ) fun r : Fin (d + 1) ↦ ∑ l, C (Cone.vec l r : ℚ) * X l
  have hφ_comm (f : MvPolynomial (Fin (d + 1)) ℤ) : castQ (φZ f) = φQ (castQ f) := by
    simp only [castQ, φZ, φQ, aeval_def, eval₂_map, hom_eval₂]
    congr 1; · ext z; simp
    · funext r; simp [map_sum, map_mul]
  have hφQ_dualC (j : Fin (d + 1)) : φQ (dualLinearFormRat Cone j) = X j := by
    simp only [φQ, dualLinearFormRat_def, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
    simp_rw [mul_sum]; rw [sum_comm]
    simp_rw [fun l ↦ show (∑ r, C (Cone.dualBasisRat j r) * (C (Cone.vec l r : ℚ) * X l)) =
        C (if j = l then (1 : ℚ) else 0) * X l by
      rw [← LatticeCone.sum_dualBasisRat_mul_vec hC j l, map_sum, sum_mul]
      exact sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]]; simp
  have hφZ_diag (j : Fin (d + 1)) : φZ (L_out j j) = C (q : ℤ) * X j :=
    map_injective (Int.castRingHom ℚ) Int.cast_injective <| by
      change castQ (φZ (L_out j j)) = castQ (C (q : ℤ) * X j)
      rw [hφ_comm, show castQ (L_out j j) = C (q : ℚ) * dualLinearFormRat Cone j from hL_diag j,
        map_mul, show φQ (C (q : ℚ)) = C (q : ℚ) by simp [φQ], hφQ_dualC]; simp [castQ]
  have hφZ_off {j k : Fin (d + 1)} (hkj : k ≠ j) :
      φZ (L_out j k) = X k + C (c j k) * X j :=
    map_injective (Int.castRingHom ℚ) Int.cast_injective <| by
      change castQ (φZ (L_out j k)) = _
      rw [hφ_comm, show castQ (L_out j k) = dualLinearFormRat (outer j) k from hL_out_map j k,
        show dualLinearFormRat (outer j) k =
            dualLinearFormRat Cone k + C (c j k : ℚ) * dualLinearFormRat Cone j by
          simp only [dualLinearFormRat_def, (hc j k hkj).1, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, map_add, map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc],
        map_add, map_mul, show φQ (C (c j k : ℚ)) = C (c j k : ℚ) by simp [φQ],
        hφQ_dualC, hφQ_dualC]; simp
  let sOuter : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ := fun j ↦
    ∏ k ∈ univ.erase j, (X k + C (c j k) * X j)
  let T_outer : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ := fun j ↦
    aeval (fun k ↦ if k = j then C (q : ℤ) * X j else X k + C (c j k) * X j) P₀
  have hφZ_Hj (j : Fin (d + 1)) : φZ (∏ k ∈ univ.erase j, L_out j k) = sOuter j := by
    rw [map_prod]; exact prod_congr rfl fun k hk ↦ hφZ_off (mem_erase.1 hk).1
  have hφZ_Pout (j : Fin (d + 1)) : φZ (aeval (L_out j) P₀) = T_outer j := by
    rw [← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f ↦ aeval f P₀) (funext fun k ↦ ?_)
    by_cases hkj : k = j <;> simp [hkj, hφZ_diag, hφZ_off]
  have hs_prim : (∏ j, sOuter j) ∈ primitiveModSubmonoid (d + 1) q := by
    refine Submonoid.prod_mem _ fun j _ ↦ Submonoid.prod_mem _ fun k hk ↦ ?_
    have hkj : k ≠ j := (mem_erase.1 hk).1
    rw [mem_primitiveModSubmonoid_iff, isCoprimeContent_iff_exists_not_dvd_coeff]
    intro pr hpr _; refine ⟨Finsupp.single k 1, ?_⟩
    have hcoeff : (X k + C (c j k) * X j).coeff (Finsupp.single k 1) = (1 : ℤ) := by
      change (X k : MvPolynomial (Fin (d + 1)) ℤ).coeff (Finsupp.single k 1) +
          (C (c j k) * X j).coeff (Finsupp.single k 1) = 1
      rw [coeff_X, coeff_C_mul, coeff_X]; simp [Finsupp.single_eq_single_iff, hkj.symm]
    rw [hcoeff]; exact fun hdvd ↦ hpr.not_dvd_one (Int.ofNat_dvd.1 hdvd)
  have hφZ_FC : castQ (φZ F_C) =
      C (q : ℚ) ^ d * (C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) * coneToddPoly Cone N) := by
    rw [hφ_comm, show castQ F_C = _ from hF_C.symm, map_mul, map_pow, map_mul,
      show φQ (C (q : ℚ)) = C (q : ℚ) by simp [φQ],
      show φQ (C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ)) =
        C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) by simp [φQ],
      toddPolyFunctionT_def, ← AlgHom.comp_apply, comp_aeval,
      show (fun j ↦ φQ (dualLinearFormRat Cone j)) = X from funext hφQ_dualC,
      aeval_X_left, AlgHom.id_apply]
  have hpoly_B_qd := congrArg φZ hpoly_E
  rw [map_mul, map_sub, map_mul,
    show φZ (∏ j, L_out j j) = C (q : ℤ) ^ d * (C (q : ℤ) * ∏ r : Fin (d + 1), X r) by
      simp only [map_prod, hφZ_diag, prod_mul_distrib, prod_const, card_fin, pow_succ, mul_assoc],
    show φZ (∏ j, ∏ k ∈ univ.erase j, L_out j k) = ∏ j, sOuter j by
      rw [map_prod]; exact prod_congr rfl fun j _ ↦ hφZ_Hj j,
    show φZ (∑ j, (∏ j' ∈ univ.erase j, L_out j' j') *
          (∏ j' ∈ univ.erase j, ∏ k ∈ univ.erase j', L_out j' k) * aeval (L_out j) P₀) =
        C (q : ℤ) ^ d * ∑ j, (∏ r ∈ univ.erase j, X r) * (∏ j' ∈ univ.erase j, sOuter j') *
          T_outer j by
      simp only [map_sum, map_mul, map_prod, hφZ_diag, hφZ_Pout, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show (∏ x ∈ univ.erase j, ∏ x_1 ∈ univ.erase x, φZ (L_out x x_1)) =
          ∏ j' ∈ univ.erase j, sOuter j' from
            prod_congr rfl fun j' _ ↦ by rw [← map_prod, hφZ_Hj],
        prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ j), card_fin,
        Nat.add_sub_cancel]; ring] at hpoly_B_qd
  let RHS_Z : MvPolynomial (Fin (d + 1)) ℤ :=
    (C (q : ℤ) * ∏ r : Fin (d + 1), X r) * φZ G_E +
      ∑ j, (∏ r ∈ univ.erase j, X r) * (∏ j' ∈ univ.erase j, sOuter j') * T_outer j
  have hs_mul_Q : (∏ j, sOuter j).map (Int.castRingHom ℚ) *
        (C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) * coneToddPoly Cone N) =
      RHS_Z.map (Int.castRingHom ℚ) := by
    refine mul_left_cancel₀ (pow_ne_zero d (by simpa using hq0) :
      (C (q : ℚ) ^ d : MvPolynomial (Fin (d + 1)) ℚ) ≠ 0) ?_
    have hcast := congrArg castQ hpoly_B_qd
    simp only [castQ, map_mul, map_sub, map_pow, map_prod, map_C, map_X, Int.coe_castRingHom,
      Int.cast_natCast] at hcast
    rw [show (φZ F_C).map (Int.castRingHom ℚ) = _ from hφZ_FC] at hcast
    simp only [RHS_Z, map_add, map_mul, map_prod, map_C, map_X, Int.coe_castRingHom,
      Int.cast_natCast]
    linear_combination -hcast
  obtain ⟨P_C, hP_C⟩ := int_of_mem_primitiveModSubmonoid_and_pow_dvd
    (show 0 < q by omega) ⟨∏ j, sOuter j, hs_prim, RHS_Z, hs_mul_Q⟩
    ⟨d, φZ F_C, by rw [← C_mul', map_pow]; exact hφZ_FC.symm⟩
  refine ⟨c, P_C, φZ G_E, fun j k hkj ↦ (hc j k hkj).2, hP_C, hs_prim,
    map_injective (Int.castRingHom ℚ) Int.cast_injective <| by rw [map_mul, ← hP_C, hs_mul_Q]⟩

/-- Unconditional integrality of the `N`-th Todd polynomial of a Dedekind cone (Theorem 4.5):
for every `N : ℕ` and every Dedekind cone `C = dedekindCone q p hq hp h0`,
`d_{N, d + 1} * coneToddPoly C N` has integer coefficients. -/
theorem exists_int_mul_coneToddPoly_dedekindCone {d q : ℕ} (hq : 1 ≤ q) (p : Fin d → ℤ)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1) (N : ℕ) :
    ∃ P : MvPolynomial (Fin (d + 1)) ℤ,
      C (Bernoulli.multiIndexToddDenom N (d + 1) : ℚ) *
          coneToddPoly (dedekindCone q p hq hp h0) N =
        P.map (Int.castRingHom ℚ) := by
  by_cases hq1 : q = 1
  · have hns : (dedekindCone q p hq hp h0).IsNonsingular := by
      rw [LatticeCone.isNonsingular_iff, det_dedekindCone, hq1]; norm_num
    rw [coneToddPoly_of_isNonsingular hns N]
    exact d_mul_nonsingularToddPoly_mem_int (d + 1) N
  · obtain ⟨P₀, hP₀⟩ := d_mul_nonsingularToddPoly_mem_int (d + 1) N
    obtain ⟨_, P_C, _, _, hP_C, _⟩ :=
      exists_outer_inner_primitive_todd_dedekindCone hq p hp h0 (by omega) N hP₀
    exact ⟨P_C, hP_C⟩

end FultonToddIntegrality

end TauCeti.Toric
