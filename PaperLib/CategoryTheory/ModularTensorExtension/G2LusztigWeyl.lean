module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2LusztigHom

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Quantum Weyl Reflections and Universal Sphericality for Lusztig Tensor Powers

This module proves the Laurent quantum Weyl sum identity, establishes $i$-highest-weight spanning
of $P_n$ over `RatFunc ℂ`, constructs the single-sum Lusztig quantum Weyl reflection operators
`lusWeylT`, `lusWeylTInv`, and longest Weyl element `lusWeylW` over every field and parameter unit,
and deduces universal sphericality `powLeftTrace_eq_powRightTrace_of_lusModHom`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section LusztigWeyl

open scoped LaurentPolynomial

variable {F : Type*} [Field F]

/-! ### 1. Laurent Quantum Weyl Sum Identity -/

private noncomputable def laurentWeylSum (k r M : ℕ) : LaurentPolynomial ℤ :=
  ∑ a ∈ Finset.range (k + 1),
    (-1 : LaurentPolynomial ℤ) ^ a *
      LaurentPolynomial.T ((a : ℤ) * ((k : ℤ) - (r : ℤ) - 1)) *
      TauCeti.laurentQuantumBinomial k a * TauCeti.laurentQuantumBinomial (M + a) r

private lemma laurentWeylSum_succ_succ (k r M : ℕ) :
    laurentWeylSum (k + 1) (r + 1) M =
      -LaurentPolynomial.T (-((M : ℤ) + 1)) * laurentWeylSum k r M := by
  unfold laurentWeylSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, zero_mul, LaurentPolynomial.T_zero, mul_one,
    TauCeti.laurentQuantumBinomial_zero_right, one_mul, add_zero]
  let h : ℕ → LaurentPolynomial ℤ := fun b ↦
    (-1 : LaurentPolynomial ℤ) ^ b *
      LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ))) *
      TauCeti.laurentQuantumBinomial k b * TauCeti.laurentQuantumBinomial (M + b) (r + 1)
  have hterm : ∀ b ∈ Finset.range (k + 1),
      (-1 : LaurentPolynomial ℤ) ^ (b + 1) *
        LaurentPolynomial.T (((b + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1)) *
        TauCeti.laurentQuantumBinomial (k + 1) (b + 1) *
        TauCeti.laurentQuantumBinomial (M + (b + 1)) (r + 1) =
      (h (b + 1) - h b) +
        (-LaurentPolynomial.T (-((M : ℤ) + 1))) *
          ((-1 : LaurentPolynomial ℤ) ^ b *
            LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ) - 1)) *
            TauCeti.laurentQuantumBinomial k b * TauCeti.laurentQuantumBinomial (M + b) r) := by
    intro b _
    rw [TauCeti.laurentQuantumBinomial_succ_succ' k b]
    have hsplit : (-1 : LaurentPolynomial ℤ) ^ (b + 1) *
        LaurentPolynomial.T (((b + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1)) *
        (LaurentPolynomial.T (-((k : ℤ) - b)) * TauCeti.laurentQuantumBinomial k b +
          LaurentPolynomial.T ((b : ℤ) + 1) * TauCeti.laurentQuantumBinomial k (b + 1)) *
        TauCeti.laurentQuantumBinomial (M + (b + 1)) (r + 1) =
      (-1 : LaurentPolynomial ℤ) ^ (b + 1) *
        LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ)) - ((r : ℤ) + 1)) *
        TauCeti.laurentQuantumBinomial k b *
        TauCeti.laurentQuantumBinomial (M + b + 1) (r + 1) +
      h (b + 1) := by
      have he1 : ((b + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1) +
          (-((k : ℤ) - b)) = (b : ℤ) * ((k : ℤ) - (r : ℤ)) - ((r : ℤ) + 1) := by
        push_cast; ring
      have he2 : ((b + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1) +
          ((b : ℤ) + 1) = ((b + 1 : ℕ) : ℤ) * ((k : ℤ) - (r : ℤ)) := by
        push_cast; ring
      have hT1 : (LaurentPolynomial.T
            (((b + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1)) :
            LaurentPolynomial ℤ) *
          LaurentPolynomial.T (-((k : ℤ) - b)) =
          LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ)) - ((r : ℤ) + 1)) := by
        rw [← LaurentPolynomial.T_add, he1]
      have hT2 : (LaurentPolynomial.T
            (((b + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1)) :
            LaurentPolynomial ℤ) *
          LaurentPolynomial.T ((b : ℤ) + 1) =
          LaurentPolynomial.T (((b + 1 : ℕ) : ℤ) * ((k : ℤ) - (r : ℤ))) := by
        rw [← LaurentPolynomial.T_add, he2]
      dsimp only [h]
      rw [show M + (b + 1) = M + b + 1 by omega]
      linear_combination
        (-1 : LaurentPolynomial ℤ) ^ (b + 1) * TauCeti.laurentQuantumBinomial k b *
          TauCeti.laurentQuantumBinomial (M + b + 1) (r + 1) * hT1 +
        (-1 : LaurentPolynomial ℤ) ^ (b + 1) * TauCeti.laurentQuantumBinomial k (b + 1) *
          TauCeti.laurentQuantumBinomial (M + b + 1) (r + 1) * hT2
    rw [hsplit, TauCeti.laurentQuantumBinomial_succ_succ' (M + b) r]
    have hT3 : (LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ)) - ((r : ℤ) + 1)) :
          LaurentPolynomial ℤ) *
        LaurentPolynomial.T (-(((M + b : ℕ) : ℤ) - r)) =
        LaurentPolynomial.T (-((M : ℤ) + 1)) *
          LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ) - 1)) := by
      rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
    have hT4 : (LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ)) - ((r : ℤ) + 1)) :
          LaurentPolynomial ℤ) *
        LaurentPolynomial.T ((r : ℤ) + 1) =
        LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ))) := by
      rw [← LaurentPolynomial.T_add]; congr 1; ring
    have hpow : (-1 : LaurentPolynomial ℤ) ^ (b + 1) = -((-1 : LaurentPolynomial ℤ) ^ b) := by
      rw [pow_succ]; ring
    dsimp only [h]
    linear_combination
      (-1 : LaurentPolynomial ℤ) ^ (b + 1) * TauCeti.laurentQuantumBinomial k b *
        TauCeti.laurentQuantumBinomial (M + b) r * hT3 +
      (-1 : LaurentPolynomial ℤ) ^ (b + 1) * TauCeti.laurentQuantumBinomial k b *
        TauCeti.laurentQuantumBinomial (M + b) (r + 1) * hT4 +
      (LaurentPolynomial.T (-((M : ℤ) + 1)) *
          LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ) - 1)) *
          TauCeti.laurentQuantumBinomial k b * TauCeti.laurentQuantumBinomial (M + b) r +
        LaurentPolynomial.T ((b : ℤ) * ((k : ℤ) - (r : ℤ))) *
          TauCeti.laurentQuantumBinomial k b * TauCeti.laurentQuantumBinomial (M + b) (r + 1)) *
        hpow
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_sub h (k + 1),
    ← Finset.mul_sum]
  have hk1 : h (k + 1) = 0 := by
    dsimp only [h]
    rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero, zero_mul]
  have h0 : h 0 = TauCeti.laurentQuantumBinomial M (r + 1) := by
    dsimp only [h]; simp
  rw [hk1, h0]
  ring

private lemma laurentWeylSum_diag (r M : ℕ) :
    laurentWeylSum r r M =
      (-1 : LaurentPolynomial ℤ) ^ r * LaurentPolynomial.T (-((M : ℤ) + 1) * (r : ℤ)) := by
  induction r with
  | zero => simp [laurentWeylSum]
  | succ r ih =>
    rw [laurentWeylSum_succ_succ, ih]
    have hT : (LaurentPolynomial.T (-((M : ℤ) + 1)) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T (-((M : ℤ) + 1) * (r : ℤ)) =
        LaurentPolynomial.T (-((M : ℤ) + 1) * ((r + 1 : ℕ) : ℤ)) := by
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    rw [pow_succ]
    linear_combination -((-1 : LaurentPolynomial ℤ) ^ r) * hT

/-! ### 2. Weight Bounds and `i`-Highest-Weight Spanning over `RatFunc ℂ` -/

private lemma g2WtCoord_fundWt_bounds (i : Fin 2) (a : Fin 7) :
    (-2 : ℤ) ≤ g2WtCoord i (g2FundWt a) ∧ g2WtCoord i (g2FundWt a) ≤ 2 := by
  fin_cases i <;> fin_cases a <;> decide

lemma g2WtCoord_powWt_bounds (n : ℕ) (i : Fin 2) (p : g2FundPowIdx n) :
    -(2 * (n : ℤ)) ≤ g2WtCoord i (g2PowWt p) ∧ g2WtCoord i (g2PowWt p) ≤ 2 * (n : ℤ) := by
  induction n with
  | zero =>
    rw [g2PowWt_zero]
    fin_cases i <;> simp [g2WtCoord_zero, g2WtCoord_one]
  | succ n ih =>
    rcases p with ⟨q, a⟩
    have h1 := ih q
    have h2 := g2WtCoord_fundWt_bounds i a
    rw [g2PowWt_succ, g2WtCoord_add]
    omega

private lemma pow_ihw_divPowE_eq_zero {n : ℕ} {i : Fin 2} {x : g2FundPowIdx n → RatFunc ℂ}
    (hxE : g2PowActE g2RatParam n i x = 0) {r : ℕ} (hr : 0 < r) :
    divPowE g2RatParam n i r x = 0 := by
  refine smul_right_injective _ (laurentEval_qUnit_factorial_ne_zero i r) ?_
  dsimp only
  rw [smul_zero, ← LinearMap.smul_apply, laurentFactorial_smul_divPowE g2RatParam i n r]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply, hxE, map_zero]

lemma pow_ihw_wt_nonneg {n : ℕ} {i : Fin 2} {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hx0 : x ≠ 0) (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ)
    (hxE : g2PowActE g2RatParam n i x = 0) :
    0 ≤ g2WtCoord i μ := by
  by_contra hlt
  push Not at hlt
  let r : ℕ := 2 * n + 1
  have hzero : divPowE g2RatParam n i r (divPowF g2RatParam n i r x) = 0 := by
    rw [divPowF_eq_zero_of_gt g2RatParam i n r (by omega), LinearMap.zero_apply, map_zero]
  rw [divPowE_comp_divPowF_of_hom g2RatParam i r r μ x hxw, min_self] at hzero
  rw [Finset.sum_eq_single r] at hzero
  · simp only [add_sub_cancel_right, Nat.sub_self, divPowE_zero_nat, divPowF_zero_nat,
      LinearMap.id_apply] at hzero
    have hne : TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
        (TauCeti.signedLaurentQuantumBinomial (g2WtCoord i μ) r) ≠ 0 := by
      intro h0
      have hprod := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
        (TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial (g2WtCoord i μ) r)
      rw [map_mul, h0, zero_mul, map_prod] at hprod
      have hnz : ∏ j ∈ Finset.range r, TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumInteger (g2WtCoord i μ - j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦
          laurentEval_qUnit_quantumInteger_ne_zero i (by omega)
      exact hnz hprod.symm
    exact hx0 ((smul_eq_zero.mp hzero).resolve_left hne)
  · intro t ht htr
    have hpos : 0 < r - t := by have := Finset.mem_range.mp ht; omega
    rw [pow_ihw_divPowE_eq_zero hxE hpos, map_zero, smul_zero]
  · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim

private lemma divPowF_hom_wt {n : ℕ} (i : Fin 2) (s : ℕ) {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ) :
    ∀ p, divPowF g2RatParam n i s x p ≠ 0 → g2PowWt p = μ - (s : ℤ) • g2SimpleRoot i := by
  intro p hp
  have hexp : x = ∑ b : g2FundPowIdx n, x b • Pi.single b 1 := by
    funext b; simp [Pi.single_apply]
  rw [hexp, map_sum, Finset.sum_apply] at hp
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
  rw [divPowF_wt g2RatParam i n s p b (right_ne_zero_of_mul hb), hxw b (left_ne_zero_of_mul hb)]

lemma pow_ihw_divPowF_eq_zero_of_gt {n : ℕ} {i : Fin 2} {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ)
    (hxE : g2PowActE g2RatParam n i x = 0) {r : ℕ} (hr : (g2WtCoord i μ).toNat < r) :
    divPowF g2RatParam n i r x = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hnonneg : 0 ≤ g2WtCoord i μ := pow_ihw_wt_nonneg hx0 hxw hxE
  set N : ℕ := (g2WtCoord i μ).toNat
  have hN : (N : ℤ) = g2WtCoord i μ := Int.toNat_of_nonneg hnonneg
  have hstep : divPowF g2RatParam n i (N + 1) x = 0 := by
    by_contra hnz
    have hE1 : g2PowActE g2RatParam n i (divPowF g2RatParam n i (N + 1) x) = 0 := by
      rw [← divPowE_one g2RatParam n i,
        divPowE_comp_divPowF_of_hom g2RatParam i 1 (N + 1) μ x hxw,
        min_eq_left (by omega : 1 ≤ N + 1), Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, divPowE_one, hxE, map_zero, smul_zero, zero_add, Nat.sub_self,
        divPowE_zero_nat, LinearMap.id_apply, Nat.cast_one, Nat.cast_add, ← hN]
      have harg : (N : ℤ) + 1 - ((N : ℤ) + 1) = 0 := by ring
      rw [harg, TauCeti.signedLaurentQuantumBinomial_one_right, TauCeti.laurentQuantumInteger_zero,
        map_zero, zero_smul]
    have hge := pow_ihw_wt_nonneg hnz (divPowF_hom_wt i (N + 1) hxw) hE1
    rw [g2WtCoord_sub, g2WtCoord_zsmul, g2WtCoord_simpleRoot, ← hN] at hge
    omega
  have hbin : TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
      (TauCeti.laurentQuantumBinomial r (r - (N + 1))) ≠ 0 := by
    intro h0
    have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
      (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
        (Nat.sub_le r (N + 1)))
    rw [map_mul, map_mul, h0, zero_mul, zero_mul] at hfac
    exact laurentEval_qUnit_factorial_ne_zero i r hfac.symm
  refine smul_right_injective _ hbin ?_
  dsimp only
  rw [smul_zero]
  have hcomp := congrArg (fun L ↦ L x)
    (divPowF_comp_divPowF g2RatParam n i (r - (N + 1)) (N + 1))
  rw [LinearMap.comp_apply, LinearMap.smul_apply, hstep, map_zero,
    Nat.sub_add_cancel (by omega : N + 1 ≤ r)] at hcomp
  exact hcomp.symm

private lemma pow_ihw_span_eq_top (n : ℕ) (i : Fin 2) :
    Submodule.span (RatFunc ℂ)
      { y : g2FundPowIdx n → RatFunc ℂ |
        ∃ (μ : ℤ × ℤ) (x : g2FundPowIdx n → RatFunc ℂ) (r : ℕ),
          (∀ p, x p ≠ 0 → g2PowWt p = μ) ∧
          g2PowActE g2RatParam n i x = 0 ∧
          y = divPowF g2RatParam n i r x } = ⊤ := by
  let gen : Set (g2FundPowIdx n → RatFunc ℂ) :=
    { y | ∃ (μ : ℤ × ℤ) (x : g2FundPowIdx n → RatFunc ℂ) (r : ℕ),
      (∀ p, x p ≠ 0 → g2PowWt p = μ) ∧ g2PowActE g2RatParam n i x = 0 ∧
      y = divPowF g2RatParam n i r x }
  let S : Submodule (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ) := Submodule.span (RatFunc ℂ) gen
  have hS_wt : ∀ (ν : ℤ × ℤ), ∀ z ∈ S, g2WtProj n ν z ∈ S := by
    intro ν z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro y ⟨μ, x, r, hxw, hxE, rfl⟩
      by_cases hμ : μ - (r : ℤ) • g2SimpleRoot i = ν
      · have heq : g2WtProj n ν (divPowF g2RatParam n i r x) = divPowF g2RatParam n i r x := by
          funext p; rw [g2WtProj_apply]
          by_cases hp : divPowF g2RatParam n i r x p = 0
          · simp [hp]
          · rw [divPowF_hom_wt i r hxw p hp, hμ]; simp
        rw [heq]; exact Submodule.subset_span ⟨μ, x, r, hxw, hxE, rfl⟩
      · have heq : g2WtProj n ν (divPowF g2RatParam n i r x) = 0 := by
          funext p; rw [g2WtProj_apply]
          by_cases hp : divPowF g2RatParam n i r x p = 0
          · simp [hp]
          · have hne : g2PowWt p ≠ ν := by rw [divPowF_hom_wt i r hxw p hp]; exact hμ
            simp [hne]
        rw [heq]; exact S.zero_mem
    · rw [map_zero]; exact S.zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu
  have hS_F : ∀ z ∈ S, g2PowActF g2RatParam n i z ∈ S := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro y ⟨μ, x, r, hxw, hxE, rfl⟩
      have h := congrArg (fun L ↦ L x) (divPowF_comp_divPowF g2RatParam n i 1 r)
      rw [LinearMap.comp_apply, LinearMap.smul_apply, divPowF_one, add_comm 1 r] at h
      rw [h]
      exact S.smul_mem _ (Submodule.subset_span ⟨μ, x, r + 1, hxw, hxE, rfl⟩)
    · rw [map_zero]; exact S.zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu
  have hS_E : ∀ z ∈ S, g2PowActE g2RatParam n i z ∈ S := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro y ⟨μ, x, r, hxw, hxE, rfl⟩
      cases r with
      | zero => rw [divPowF_zero_nat, LinearMap.id_apply, hxE]; exact S.zero_mem
      | succ r =>
        rw [← divPowE_one g2RatParam n i,
          divPowE_comp_divPowF_of_hom g2RatParam i 1 (r + 1) μ x hxw,
          min_eq_left (by omega : 1 ≤ r + 1), Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, divPowE_one, hxE, map_zero, smul_zero, zero_add, Nat.sub_self,
          divPowE_zero_nat, LinearMap.id_apply, Nat.add_sub_cancel]
        exact S.smul_mem _ (Submodule.subset_span ⟨μ, x, r, hxw, hxE, rfl⟩)
    · rw [map_zero]; exact S.zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu
  have hwt_sum : ∀ z : g2FundPowIdx n → RatFunc ℂ,
      z = ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν z := by
    intro z; funext p
    rw [Finset.sum_apply, Finset.sum_eq_single (g2PowWt p)]
    · simp
    · intro ν _ hν; simp [Ne.symm hν]
    · intro hm; exact (hm (Finset.mem_image_of_mem _ (Finset.mem_univ p))).elim
  have hS_diag : ∀ (c : ℤ × ℤ → RatFunc ℂ) (z : g2FundPowIdx n → RatFunc ℂ),
      z ∈ S → diagEnd (fun p ↦ c (g2PowWt p)) z ∈ S := by
    intro c z hz
    have hdecomp : diagEnd (fun p ↦ c (g2PowWt p)) z =
        ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), c ν • g2WtProj n ν z := by
      conv_lhs => rw [hwt_sum z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      funext p
      simp only [diagEnd_apply, g2WtProj_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hp : g2PowWt p = ν <;> simp [hp]
    rw [hdecomp]
    exact S.sum_mem fun ν _ ↦ S.smul_mem (c ν) (hS_wt ν z hz)
  let W := powFormKOrth S
  have hW_wt : ∀ (ν : ℤ × ℤ), ∀ w ∈ W, g2WtProj n ν w ∈ W := fun ν w hw z hz ↦ by
    rw [powFormK_wtProj_adj]; exact hw _ (hS_wt ν z hz)
  have hW_E : ∀ w ∈ W, g2PowActE g2RatParam n i w ∈ W := fun w hw z hz ↦ by
    rw [powFormK_actE_adj]
    exact hw _ (S.smul_mem _ (hS_F _
      (hS_diag (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 ν (g2SimpleRoot i)) z hz)))
  have hW_bot : W = ⊥ := by
    classical
    by_contra hne
    have hex : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne ((Submodule.eq_bot_iff W).mpr hall)
    obtain ⟨w, hwW, hw0⟩ := hex
    let wts : Finset (ℤ × ℤ) :=
      (Finset.univ.image (g2PowWt (n := n))).filter fun ν ↦ ∃ u ∈ W, u ≠ 0 ∧ g2WtProj n ν u = u
    have hwts_ne : wts.Nonempty := by
      have hne_sum : ∑ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν w ≠ 0 := by
        rwa [← hwt_sum w]
      have ⟨ν, hν, hν0⟩ : ∃ ν ∈ Finset.univ.image (g2PowWt (n := n)), g2WtProj n ν w ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne_sum (Finset.sum_eq_zero hall)
      refine ⟨ν, Finset.mem_filter.mpr ⟨hν, g2WtProj n ν w, hW_wt ν w hwW, hν0, ?_⟩⟩
      funext p; by_cases hp : g2PowWt p = ν <;> simp [hp]
    obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image wts (g2WtCoord i) hwts_ne
    obtain ⟨_, u, huW, hu0, hu_proj⟩ := Finset.mem_filter.mp hμ₀_mem
    have hu_wt : ∀ p, u p ≠ 0 → g2PowWt p = μ₀ := by
      intro p hp
      have h1 := congrFun hu_proj p
      rw [g2WtProj_apply] at h1
      by_contra hne_p
      simp only [hne_p, ↓reduceIte] at h1
      exact hp h1.symm
    have hEu : g2PowActE g2RatParam n i u = 0 := by
      by_contra hEu0
      have hEu_wt : ∀ p, g2PowActE g2RatParam n i u p ≠ 0 →
          g2PowWt p = μ₀ + g2SimpleRoot i := by
        intro p hp
        have hexp : u = ∑ b : g2FundPowIdx n, u b • Pi.single b 1 := by
          funext b; simp [Pi.single_apply]
        rw [hexp, map_sum, Finset.sum_apply] at hp
        obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        rw [map_smul, Pi.smul_apply, smul_eq_mul] at hb
        have h1 := divPowE_wt g2RatParam i n 1 p b
          (by simpa [divPowE_one] using right_ne_zero_of_mul hb)
        rw [Nat.cast_one, one_smul, hu_wt b (left_ne_zero_of_mul hb)] at h1
        exact h1
      have ⟨p₀, hp₀⟩ : ∃ p₀, g2PowActE g2RatParam n i u p₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hEu0 (funext hall)
      have hmem_img : μ₀ + g2SimpleRoot i ∈ Finset.univ.image (g2PowWt (n := n)) :=
        Finset.mem_image.mpr ⟨p₀, Finset.mem_univ p₀, hEu_wt p₀ hp₀⟩
      have hmem_wts : μ₀ + g2SimpleRoot i ∈ wts := by
        refine Finset.mem_filter.mpr ⟨hmem_img, g2PowActE g2RatParam n i u, hW_E u huW, hEu0, ?_⟩
        funext p; rw [g2WtProj_apply]
        by_cases hp : g2PowActE g2RatParam n i u p = 0
        · simp [hp]
        · rw [hEu_wt p hp]; simp
      have hle := hμ₀_max (μ₀ + g2SimpleRoot i) hmem_wts
      rw [g2WtCoord_add, g2WtCoord_simpleRoot] at hle
      omega
    have huS : u ∈ S := Submodule.subset_span ⟨μ₀, u, 0, hu_wt, hEu, by simp⟩
    have hdisj := (powFormK_isCompl_orth S).disjoint
    rw [Submodule.disjoint_def] at hdisj
    exact hu0 (hdisj u huS huW)
  have hcod := (powFormK_isCompl_orth S).codisjoint
  change powFormKOrth S = ⊥ at hW_bot
  rw [codisjoint_iff, hW_bot, sup_bot_eq] at hcod
  exact hcod

/-! ### 3. Single-Sum Lusztig Quantum Weyl Reflections and Universal Sphericality -/

/-- Simple reflection $s_i(\mu) = \mu - \langle \mu, \alpha_i^\vee \rangle \alpha_i$ on the
$\mathfrak{g}_2$ weight lattice. -/
def g2SimpleRefl (i : Fin 2) (μ : ℤ × ℤ) : ℤ × ℤ :=
  μ - g2WtCoord i μ • g2SimpleRoot i

@[simp] lemma g2SimpleRefl_zero (μ : ℤ × ℤ) : g2SimpleRefl 0 μ = (-μ.1, μ.2 + μ.1) := by
  refine Prod.ext ?_ ?_
  · simp [g2SimpleRefl, g2WtCoord_zero, g2SimpleRoot_zero]; ring
  · simp [g2SimpleRefl, g2WtCoord_zero, g2SimpleRoot_zero]

@[simp] lemma g2SimpleRefl_one (μ : ℤ × ℤ) : g2SimpleRefl 1 μ = (μ.1 + 3 * μ.2, -μ.2) := by
  refine Prod.ext ?_ ?_
  · simp [g2SimpleRefl, g2WtCoord_one, g2SimpleRoot_one]; ring
  · simp [g2SimpleRefl, g2WtCoord_one, g2SimpleRoot_one]; ring

lemma g2SimpleRefl_coxeter_cube (μ : ℤ × ℤ) :
    (g2SimpleRefl 0 ∘ g2SimpleRefl 1)^[3] μ = -μ := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    g2SimpleRefl_zero, g2SimpleRefl_one]
  refine Prod.ext ?_ ?_ <;> (simp; ring)

/-- Single-sum Lusztig simple Weyl reflection operator $T_i$ on $P_n$. -/
def lusWeylT (v : Fˣ) (n : ℕ) (i : Fin 2) : Module.End F (g2FundPowIdx n → F) :=
  ∑ μ ∈ Finset.univ.image (g2PowWt (n := n)),
    (∑ a ∈ Finset.range (2 * n + 1),
      if 0 ≤ (a : ℤ) + g2WtCoord i μ then
        ((-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ))) •
          (divPowE v n i a ∘ₗ divPowF v n i ((a : ℤ) + g2WtCoord i μ).toNat)
      else 0) ∘ₗ g2WtProj n μ

/-- Inverse single-sum Lusztig simple Weyl reflection operator $T_i^{-1}$ on $P_n$. -/
def lusWeylTInv (v : Fˣ) (n : ℕ) (i : Fin 2) : Module.End F (g2FundPowIdx n → F) :=
  ∑ μ ∈ Finset.univ.image (g2PowWt (n := n)),
    (∑ a ∈ Finset.range (2 * n + 1),
      if 0 ≤ (a : ℤ) + g2WtCoord i μ then
        let b : ℕ := ((a : ℤ) + g2WtCoord i μ).toNat
        ((-1 : F) ^ b * (qUnit v i : F) ^ (b : ℤ)) •
          (divPowE v n i a ∘ₗ divPowF v n i b)
      else 0) ∘ₗ g2WtProj n μ

lemma lusWeylT_apply_hom (v : Fˣ) (n : ℕ) (i : Fin 2) {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → F} (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) :
    lusWeylT v n i x =
      ∑ a ∈ Finset.range (2 * n + 1),
        if 0 ≤ (a : ℤ) + g2WtCoord i μ then
          ((-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ))) •
            divPowE v n i a (divPowF v n i ((a : ℤ) + g2WtCoord i μ).toNat x)
        else 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, x p₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  have hμ_mem : μ ∈ Finset.univ.image (g2PowWt (n := n)) :=
    Finset.mem_image.mpr ⟨p₀, Finset.mem_univ p₀, hx p₀ hp₀⟩
  have hproj_same : g2WtProj n μ x = x := by
    funext p; rw [g2WtProj_apply]
    by_cases hp : x p = 0
    · simp [hp]
    · rw [hx p hp]; simp
  have hproj_ne : ∀ ν ≠ μ, g2WtProj n ν x = 0 := by
    intro ν hν; funext p; rw [g2WtProj_apply]
    by_cases hp : x p = 0
    · simp [hp]
    · rw [hx p hp]; simp [Ne.symm hν]
  unfold lusWeylT
  rw [LinearMap.sum_apply, Finset.sum_eq_single μ]
  · rw [LinearMap.comp_apply, hproj_same, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  · intro ν _ hν; rw [LinearMap.comp_apply, hproj_ne ν hν, map_zero]
  · intro hm; exact (hm hμ_mem).elim

lemma lusWeylTInv_apply_hom (v : Fˣ) (n : ℕ) (i : Fin 2) {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → F} (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) :
    lusWeylTInv v n i x =
      ∑ a ∈ Finset.range (2 * n + 1),
        if 0 ≤ (a : ℤ) + g2WtCoord i μ then
          let b : ℕ := ((a : ℤ) + g2WtCoord i μ).toNat
          ((-1 : F) ^ b * (qUnit v i : F) ^ (b : ℤ)) •
            divPowE v n i a (divPowF v n i b x)
        else 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, x p₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  have hμ_mem : μ ∈ Finset.univ.image (g2PowWt (n := n)) :=
    Finset.mem_image.mpr ⟨p₀, Finset.mem_univ p₀, hx p₀ hp₀⟩
  have hproj_same : g2WtProj n μ x = x := by
    funext p; rw [g2WtProj_apply]
    by_cases hp : x p = 0
    · simp [hp]
    · rw [hx p hp]; simp
  have hproj_ne : ∀ ν ≠ μ, g2WtProj n ν x = 0 := by
    intro ν hν; funext p; rw [g2WtProj_apply]
    by_cases hp : x p = 0
    · simp [hp]
    · rw [hx p hp]; simp [Ne.symm hν]
  unfold lusWeylTInv
  rw [LinearMap.sum_apply, Finset.sum_eq_single μ]
  · rw [LinearMap.comp_apply, hproj_same, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  · intro ν _ hν; rw [LinearMap.comp_apply, hproj_ne ν hν, map_zero]
  · intro hm; exact (hm hμ_mem).elim

lemma lusWeylT_wt (v : Fˣ) (n : ℕ) (i : Fin 2) (p q : g2FundPowIdx n)
    (h : lusWeylT v n i (Pi.single p 1) q ≠ 0) :
    g2PowWt q = g2SimpleRefl i (g2PowWt p) := by
  have hp_hom : ∀ r, (Pi.single p (1 : F) : g2FundPowIdx n → F) r ≠ 0 →
      g2PowWt r = g2PowWt p := by
    intro r hr
    by_cases hre : r = p
    · subst hre; rfl
    · exact (hr (Pi.single_eq_of_ne hre 1)).elim
  rw [lusWeylT_apply_hom v n i hp_hom, Finset.sum_apply] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with hcond
  · rw [Pi.smul_apply, smul_eq_mul] at ha
    have hEF : divPowE v n i a (divPowF v n i ((a : ℤ) + g2WtCoord i (g2PowWt p)).toNat
        (Pi.single p 1)) q ≠ 0 := right_ne_zero_of_mul ha
    have hexp : divPowF v n i ((a : ℤ) + g2WtCoord i (g2PowWt p)).toNat (Pi.single p 1) =
        ∑ r : g2FundPowIdx n,
          divPowF v n i ((a : ℤ) + g2WtCoord i (g2PowWt p)).toNat (Pi.single p 1) r •
            Pi.single r 1 := by
      funext r; simp [Pi.single_apply]
    rw [hexp, map_sum, Finset.sum_apply] at hEF
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEF
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hr
    have hwr := divPowF_wt v i n _ r p (left_ne_zero_of_mul hr)
    have hwq := divPowE_wt v i n a q r (right_ne_zero_of_mul hr)
    rw [hwq, hwr, g2SimpleRefl]
    have hsub : ((a : ℤ) + g2WtCoord i (g2PowWt p)).toNat = (a : ℤ) + g2WtCoord i (g2PowWt p) :=
      Int.toNat_of_nonneg hcond
    rw [hsub, add_smul]
    abel
  · exact (ha rfl).elim

private lemma g2WtProj_laurent (v : Fˣ) (n : ℕ) (μ : ℤ × ℤ) :
    IsLaurentMap v (g2WtProj (F := F) n μ) := by
  intro a b
  rw [g2WtProj_apply]
  by_cases hba : b = a
  · subst hba
    by_cases hμ : g2PowWt b = μ <;> simp [hμ]
  · simp [Pi.single_eq_of_ne hba]

private lemma mapMat_g2WtProj {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    (n : ℕ) (μ : ℤ × ℤ) (h : HasMatEntries R (g2WtProj (F := F) n μ)) :
    mapMat φ (g2WtProj (F := F) n μ) h = g2WtProj (F := F') n μ := by
  have h0 : φ ⟨0, R.zero_mem⟩ = 0 := map_zero φ
  have h1 : φ ⟨1, R.one_mem⟩ = 1 := map_one φ
  refine mapMat_eq_of_entries φ _ h _ fun a b ↦ ?_
  by_cases hba : b = a
  · subst hba
    by_cases hμ : g2PowWt b = μ <;> simp [hμ, h0, h1]
  · simp [Pi.single_eq_of_ne hba, h0]

private lemma lusWeylT_laurent (v : Fˣ) (n : ℕ) (i : Fin 2) :
    IsLaurentMap v (lusWeylT v n i) := by
  refine hasMatEntries_finset_sum _ _ fun μ _ ↦ ?_
  refine (hasMatEntries_finset_sum _ _ fun a _ ↦ ?_).comp (g2WtProj_laurent v n μ)
  split_ifs
  · have hc : (-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ)) ∈ laurentSubring v := by
      refine (laurentSubring v).mul_mem
        ((laurentSubring v).pow_mem ((laurentSubring v).neg_mem (laurentSubring v).one_mem) a) ?_
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact mem_laurentSubring_zpow v _
    exact ((divPowE_laurent v i n a).comp (divPowF_laurent v i n _)).smul hc
  · exact hasMatEntries_zero _

private lemma lusWeylTInv_laurent (v : Fˣ) (n : ℕ) (i : Fin 2) :
    IsLaurentMap v (lusWeylTInv v n i) := by
  refine hasMatEntries_finset_sum _ _ fun μ _ ↦ ?_
  refine (hasMatEntries_finset_sum _ _ fun a _ ↦ ?_).comp (g2WtProj_laurent v n μ)
  split_ifs
  · dsimp only
    have hc : (-1 : F) ^ ((a : ℤ) + g2WtCoord i μ).toNat *
        (qUnit v i : F) ^ (((a : ℤ) + g2WtCoord i μ).toNat : ℤ) ∈ laurentSubring v := by
      refine (laurentSubring v).mul_mem
        ((laurentSubring v).pow_mem ((laurentSubring v).neg_mem (laurentSubring v).one_mem) _) ?_
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact mem_laurentSubring_zpow v _
    exact ((divPowE_laurent v i n a).comp (divPowF_laurent v i n _)).smul hc
  · exact hasMatEntries_zero _

private lemma mapMat_finset_sum {F' : Type*} [Field F'] {α β ι : Type*}
    [Fintype α] [DecidableEq α] {R : Subring F} (φ : R →+* F')
    (s : Finset ι) (f : ι → (α → F) →ₗ[F] (β → F)) (hf : ∀ j, HasMatEntries R (f j))
    (hsum : HasMatEntries R (∑ j ∈ s, f j)) :
    mapMat φ (∑ j ∈ s, f j) hsum = ∑ j ∈ s, mapMat φ (f j) (hf j) := by
  refine linMap_ext_single fun a b ↦ ?_
  rw [mapMat_single]
  conv_rhs => rw [LinearMap.sum_apply, Finset.sum_apply]
  have heq : (⟨(∑ j ∈ s, f j) (Pi.single a 1) b, hsum a b⟩ : R) =
      ∑ j ∈ s, ⟨f j (Pi.single a 1) b, hf j a b⟩ := by
    apply Subtype.ext
    change (∑ j ∈ s, f j) (Pi.single a 1) b =
      R.subtype (∑ j ∈ s, ⟨f j (Pi.single a 1) b, hf j a b⟩)
    rw [LinearMap.sum_apply, Finset.sum_apply, map_sum]; rfl
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mapMat_single]

private lemma mapMat_lusWeylT {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (n : ℕ) (i : Fin 2)
    (h : HasMatEntries R (lusWeylT v n i)) :
    mapMat φ (lusWeylT v n i) h = lusWeylT v' n i := by
  have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
  refine linMap_ext_single fun p q ↦ ?_
  have hterm (μ : ℤ × ℤ) : HasMatEntries R
      ((∑ a ∈ Finset.range (2 * n + 1),
        if 0 ≤ (a : ℤ) + g2WtCoord i μ then
          ((-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ))) •
            (divPowE v n i a ∘ₗ divPowF v n i ((a : ℤ) + g2WtCoord i μ).toNat)
        else 0) ∘ₗ g2WtProj n μ) := by
    refine (hasMatEntries_finset_sum _ _ fun a _ ↦ ?_).comp ((g2WtProj_laurent v n μ).of_le hle)
    split_ifs
    · have hc : (-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ)) ∈ R := by
        refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) a) ?_
        rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
        exact hle (mem_laurentSubring_zpow v _)
      exact (((divPowE_laurent v i n a).of_le hle).comp
        ((divPowF_laurent v i n _).of_le hle)).smul hc
    · exact hasMatEntries_zero R
  have houter := congrFun (congrArg (fun L ↦ L (Pi.single p 1))
    (mapMat_finset_sum φ (Finset.univ.image (g2PowWt (n := n))) _ hterm h)) q
  unfold lusWeylT
  rw [houter, LinearMap.sum_apply, Finset.sum_apply, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hinner (a : ℕ) : HasMatEntries R
      (if 0 ≤ (a : ℤ) + g2WtCoord i μ then
        ((-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ))) •
          (divPowE v n i a ∘ₗ divPowF v n i ((a : ℤ) + g2WtCoord i μ).toNat)
      else 0) := by
    split_ifs
    · have hc : (-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ)) ∈ R := by
        refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) a) ?_
        rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
        exact hle (mem_laurentSubring_zpow v _)
      exact (((divPowE_laurent v i n a).of_le hle).comp
        ((divPowF_laurent v i n _).of_le hle)).smul hc
    · exact hasMatEntries_zero R
  have hsum_in := hasMatEntries_finset_sum (Finset.range (2 * n + 1)) _ (fun a _ ↦ hinner a)
  have hproj := (g2WtProj_laurent v n μ).of_le hle
  rw [mapMat_congr φ (hterm μ) (hsum_in.comp hproj) rfl, mapMat_comp φ hsum_in hproj,
    mapMat_g2WtProj φ n μ hproj, mapMat_finset_sum φ (Finset.range (2 * n + 1)) _
      hinner hsum_in]
  refine congrFun (congrArg (fun L : Module.End F' (g2FundPowIdx n → F') ↦
    (L ∘ₗ g2WtProj n μ) (Pi.single p 1)) (Finset.sum_congr rfl fun a _ ↦ ?_)) q
  split_ifs with hcond
  · have hc : (-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ)) ∈ R := by
      refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) a) ?_
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact hle (mem_laurentSubring_zpow v _)
    have hE := (divPowE_laurent v i n a).of_le hle
    have hF := (divPowF_laurent v i n ((a : ℤ) + g2WtCoord i μ).toNat).of_le hle
    rw [mapMat_congr φ _ ((hE.comp hF).smul hc) rfl,
      mapMat_smul φ hc (hE.comp hF), mapMat_comp φ hE hF,
      mapMat_divPowE φ hv hvi hφv i n a hE,
      mapMat_divPowF φ hv hvi hφv i n _ hF]
    congr 1
    have hq_mem : (v : F) ^ ((g2Deg i : ℤ) * -(a : ℤ)) ∈ R := hle (mem_laurentSubring_zpow v _)
    have hq_eq : (qUnit v i : F) ^ (-(a : ℤ)) = (v : F) ^ ((g2Deg i : ℤ) * -(a : ℤ)) := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
    have hq_eq' : (qUnit v' i : F') ^ (-(a : ℤ)) = (v' : F') ^ ((g2Deg i : ℤ) * -(a : ℤ)) := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
    have hsub : (⟨(-1 : F) ^ a * (qUnit v i : F) ^ (-(a : ℤ)), hc⟩ : R) =
        (-1 : R) ^ a * ⟨(v : F) ^ ((g2Deg i : ℤ) * -(a : ℤ)), hq_mem⟩ := by
      apply Subtype.ext; dsimp only; rw [hq_eq]; simp
    rw [hsub, map_mul, map_pow, map_neg, map_one, map_zpow_of_map_v φ hv hvi hφv, hq_eq']
  · exact mapMat_zero φ

private lemma mapMat_lusWeylTInv {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (n : ℕ) (i : Fin 2)
    (h : HasMatEntries R (lusWeylTInv v n i)) :
    mapMat φ (lusWeylTInv v n i) h = lusWeylTInv v' n i := by
  have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
  refine linMap_ext_single fun p q ↦ ?_
  have hterm (μ : ℤ × ℤ) : HasMatEntries R
      ((∑ a ∈ Finset.range (2 * n + 1),
        if 0 ≤ (a : ℤ) + g2WtCoord i μ then
          let b : ℕ := ((a : ℤ) + g2WtCoord i μ).toNat
          ((-1 : F) ^ b * (qUnit v i : F) ^ (b : ℤ)) •
            (divPowE v n i a ∘ₗ divPowF v n i b)
        else 0) ∘ₗ g2WtProj n μ) := by
    refine (hasMatEntries_finset_sum _ _ fun a _ ↦ ?_).comp ((g2WtProj_laurent v n μ).of_le hle)
    split_ifs
    · dsimp only
      have hc : (-1 : F) ^ ((a : ℤ) + g2WtCoord i μ).toNat *
          (qUnit v i : F) ^ (((a : ℤ) + g2WtCoord i μ).toNat : ℤ) ∈ R := by
        refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) ?_
        rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
        exact hle (mem_laurentSubring_zpow v _)
      exact (((divPowE_laurent v i n a).of_le hle).comp
        ((divPowF_laurent v i n _).of_le hle)).smul hc
    · exact hasMatEntries_zero R
  have houter := congrFun (congrArg (fun L ↦ L (Pi.single p 1))
    (mapMat_finset_sum φ (Finset.univ.image (g2PowWt (n := n))) _ hterm h)) q
  unfold lusWeylTInv
  rw [houter, LinearMap.sum_apply, Finset.sum_apply, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hinner (a : ℕ) : HasMatEntries R
      (if 0 ≤ (a : ℤ) + g2WtCoord i μ then
        let b : ℕ := ((a : ℤ) + g2WtCoord i μ).toNat
        ((-1 : F) ^ b * (qUnit v i : F) ^ (b : ℤ)) •
          (divPowE v n i a ∘ₗ divPowF v n i b)
      else 0) := by
    split_ifs
    · dsimp only
      have hc : (-1 : F) ^ ((a : ℤ) + g2WtCoord i μ).toNat *
          (qUnit v i : F) ^ (((a : ℤ) + g2WtCoord i μ).toNat : ℤ) ∈ R := by
        refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) ?_
        rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
        exact hle (mem_laurentSubring_zpow v _)
      exact (((divPowE_laurent v i n a).of_le hle).comp
        ((divPowF_laurent v i n _).of_le hle)).smul hc
    · exact hasMatEntries_zero R
  have hsum_in := hasMatEntries_finset_sum (Finset.range (2 * n + 1)) _ (fun a _ ↦ hinner a)
  have hproj := (g2WtProj_laurent v n μ).of_le hle
  rw [mapMat_congr φ (hterm μ) (hsum_in.comp hproj) rfl, mapMat_comp φ hsum_in hproj,
    mapMat_g2WtProj φ n μ hproj, mapMat_finset_sum φ (Finset.range (2 * n + 1)) _
      hinner hsum_in]
  refine congrFun (congrArg (fun L : Module.End F' (g2FundPowIdx n → F') ↦
    (L ∘ₗ g2WtProj n μ) (Pi.single p 1)) (Finset.sum_congr rfl fun a _ ↦ ?_)) q
  split_ifs with hcond
  · dsimp only
    set b : ℕ := ((a : ℤ) + g2WtCoord i μ).toNat
    have hc : (-1 : F) ^ b * (qUnit v i : F) ^ (b : ℤ) ∈ R := by
      refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) b) ?_
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact hle (mem_laurentSubring_zpow v _)
    have hE := (divPowE_laurent v i n a).of_le hle
    have hF := (divPowF_laurent v i n b).of_le hle
    rw [mapMat_congr φ _ ((hE.comp hF).smul hc) rfl,
      mapMat_smul φ hc (hE.comp hF), mapMat_comp φ hE hF,
      mapMat_divPowE φ hv hvi hφv i n a hE,
      mapMat_divPowF φ hv hvi hφv i n b hF]
    congr 1
    have hq_mem : (v : F) ^ ((g2Deg i : ℤ) * (b : ℤ)) ∈ R := hle (mem_laurentSubring_zpow v _)
    have hq_eq : (qUnit v i : F) ^ (b : ℤ) = (v : F) ^ ((g2Deg i : ℤ) * (b : ℤ)) := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
    have hq_eq' : (qUnit v' i : F') ^ (b : ℤ) = (v' : F') ^ ((g2Deg i : ℤ) * (b : ℤ)) := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
    have hsub : (⟨(-1 : F) ^ b * (qUnit v i : F) ^ (b : ℤ), hc⟩ : R) =
        (-1 : R) ^ b * ⟨(v : F) ^ ((g2Deg i : ℤ) * (b : ℤ)), hq_mem⟩ := by
      apply Subtype.ext; dsimp only; rw [hq_eq]; simp
    rw [hsub, map_mul, map_pow, map_neg, map_one, map_zpow_of_map_v φ hv hvi hφv, hq_eq']
  · exact mapMat_zero φ

private lemma divPowE_divPowF_on_ihw {n : ℕ} {i : Fin 2} {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ)
    (hxE : g2PowActE g2RatParam n i x = 0) (r a b : ℕ) (hr : r ≤ (g2WtCoord i μ).toNat)
    (hab : b + r = (g2WtCoord i μ).toNat - r + a) :
    divPowE g2RatParam n i a (divPowF g2RatParam n i b (divPowF g2RatParam n i r x)) =
      if a ≤ r then
        (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumBinomial r a *
            TauCeti.laurentQuantumBinomial ((g2WtCoord i μ).toNat - r + a) r)) •
          divPowF g2RatParam n i ((g2WtCoord i μ).toNat - r) x
      else 0 := by
  by_cases hx0 : x = 0
  · subst hx0; split_ifs <;> simp
  set N : ℕ := (g2WtCoord i μ).toNat
  have hN : (N : ℤ) = g2WtCoord i μ := Int.toNat_of_nonneg (pow_ihw_wt_nonneg hx0 hxw hxE)
  have hFcomp := congrArg (fun L ↦ L x) (divPowF_comp_divPowF g2RatParam n i b r)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, hab] at hFcomp
  have hsymm : TauCeti.laurentQuantumBinomial (N - r + a) b =
      TauCeti.laurentQuantumBinomial (N - r + a) r := by
    have hsub : (N - r + a) - r = b := by omega
    rw [← hsub, TauCeti.laurentQuantumBinomial_symm (by omega : r ≤ N - r + a)]
  rw [hsymm] at hFcomp
  rw [hFcomp, map_smul]
  by_cases har : a ≤ r
  · simp only [har, ↓reduceIte]
    rw [divPowE_comp_divPowF_of_hom g2RatParam i a (N - r + a) μ x hxw,
      min_eq_left (by omega : a ≤ N - r + a), Finset.sum_eq_single a]
    · simp only [Nat.sub_self, divPowE_zero_nat, LinearMap.id_apply, Nat.add_sub_cancel,
        smul_smul, map_mul]
      rw [show g2WtCoord i μ + (a : ℤ) - ((N - r + a : ℕ) : ℤ) = (r : ℤ) by omega,
        TauCeti.signedLaurentQuantumBinomial_natCast, mul_comm]
    · intro t ht hta
      have hpos : 0 < a - t := by have := Finset.mem_range.mp ht; omega
      rw [pow_ihw_divPowE_eq_zero hxE hpos, map_zero, smul_zero]
    · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self a))).elim
  · simp only [har, ↓reduceIte]
    rw [pow_ihw_divPowF_eq_zero_of_gt hxw hxE (by omega : N < N - r + a),
      map_zero, smul_zero]

private lemma lusWeylT_on_ihw_rat {n : ℕ} {i : Fin 2} {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ)
    (hxE : g2PowActE g2RatParam n i x = 0) {r : ℕ} (hr : r ≤ (g2WtCoord i μ).toNat) :
    lusWeylT g2RatParam n i (divPowF g2RatParam n i r x) =
      ((-1 : RatFunc ℂ) ^ r *
        (qUnit g2RatParam i : RatFunc ℂ) ^
          (-((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1)))) •
        divPowF g2RatParam n i ((g2WtCoord i μ).toNat - r) x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  set N : ℕ := (g2WtCoord i μ).toNat
  have hN : (N : ℤ) = g2WtCoord i μ := Int.toNat_of_nonneg (pow_ihw_wt_nonneg hx0 hxw hxE)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, x p₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  have hN_le : N ≤ 2 * n := by
    have hb := (g2WtCoord_powWt_bounds n i p₀).2
    rw [hxw p₀ hp₀] at hb; omega
  have hr_le : r ≤ 2 * n := le_trans hr hN_le
  rw [lusWeylT_apply_hom g2RatParam n i (divPowF_hom_wt i r hxw)]
  have hcoord : g2WtCoord i (μ - (r : ℤ) • g2SimpleRoot i) = (N : ℤ) - 2 * (r : ℤ) := by
    rw [g2WtCoord_sub, g2WtCoord_zsmul, g2WtCoord_simpleRoot, hN]; ring
  have hsplit : (∑ a ∈ Finset.range (2 * n + 1),
      if 0 ≤ (a : ℤ) + g2WtCoord i (μ - (r : ℤ) • g2SimpleRoot i) then
        ((-1 : RatFunc ℂ) ^ a * (qUnit g2RatParam i : RatFunc ℂ) ^ (-(a : ℤ))) •
          divPowE g2RatParam n i a
            (divPowF g2RatParam n i
              ((a : ℤ) + g2WtCoord i (μ - (r : ℤ) • g2SimpleRoot i)).toNat
              (divPowF g2RatParam n i r x))
      else 0) =
      ∑ a ∈ Finset.range (r + 1),
        ((-1 : RatFunc ℂ) ^ a * (qUnit g2RatParam i : RatFunc ℂ) ^ (-(a : ℤ)) *
          TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
            (TauCeti.laurentQuantumBinomial r a *
              TauCeti.laurentQuantumBinomial (N - r + a) r)) •
          divPowF g2RatParam n i (N - r) x := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ 2 * n + 1))]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hcoord]
      by_cases hcond : 0 ≤ (a : ℤ) + ((N : ℤ) - 2 * (r : ℤ))
      · simp only [hcond, ↓reduceIte]
        rw [divPowE_divPowF_on_ihw hxw hxE r a _ hr (by omega)]
        simp only [har, ↓reduceIte, smul_smul]
        rfl
      · simp only [hcond, ↓reduceIte]
        rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt (by omega : N - r + a < r),
          mul_zero, map_zero, mul_zero, zero_smul]
    · intro a ha hnot
      have har : ¬ a ≤ r := by
        intro hle; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [hcoord]
      split_ifs with hcond
      · rw [divPowE_divPowF_on_ihw hxw hxE r a _ hr (by omega)]
        simp only [har, ↓reduceIte, smul_zero]
      · rfl
  rw [hsplit, ← Finset.sum_smul]
  congr 1
  have heval := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
    (laurentWeylSum_diag r (N - r))
  simp only [laurentWeylSum, map_sum, map_mul, map_pow, map_neg, map_one,
    TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val] at heval
  convert heval using 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, show (a : ℤ) * ((r : ℤ) - (r : ℤ) - 1) = -(a : ℤ) by ring]
    ring
  · congr 2; ring

private lemma lusWeylTInv_on_ihw_rat {n : ℕ} {i : Fin 2} {μ : ℤ × ℤ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ)
    (hxE : g2PowActE g2RatParam n i x = 0) {s : ℕ} (hs : s ≤ (g2WtCoord i μ).toNat) :
    lusWeylTInv g2RatParam n i (divPowF g2RatParam n i s x) =
      ((-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s) *
        (qUnit g2RatParam i : RatFunc ℂ) ^
          ((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1))) •
        divPowF g2RatParam n i ((g2WtCoord i μ).toNat - s) x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  set N : ℕ := (g2WtCoord i μ).toNat
  have hN : (N : ℤ) = g2WtCoord i μ := Int.toNat_of_nonneg (pow_ihw_wt_nonneg hx0 hxw hxE)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, x p₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (funext hall)
  have hN_le : N ≤ 2 * n := by
    have hb := (g2WtCoord_powWt_bounds n i p₀).2
    rw [hxw p₀ hp₀] at hb; omega
  rw [lusWeylTInv_apply_hom g2RatParam n i (divPowF_hom_wt i s hxw)]
  have hcoord : g2WtCoord i (μ - (s : ℤ) • g2SimpleRoot i) = (N : ℤ) - 2 * (s : ℤ) := by
    rw [g2WtCoord_sub, g2WtCoord_zsmul, g2WtCoord_simpleRoot, hN]; ring
  have hsplit : (∑ a ∈ Finset.range (2 * n + 1),
      if 0 ≤ (a : ℤ) + g2WtCoord i (μ - (s : ℤ) • g2SimpleRoot i) then
        let b : ℕ := ((a : ℤ) + g2WtCoord i (μ - (s : ℤ) • g2SimpleRoot i)).toNat
        ((-1 : RatFunc ℂ) ^ b * (qUnit g2RatParam i : RatFunc ℂ) ^ (b : ℤ)) •
          divPowE g2RatParam n i a (divPowF g2RatParam n i b (divPowF g2RatParam n i s x))
      else 0) =
      (((-1 : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) *
        (qUnit g2RatParam i : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ))) *
        ∑ a ∈ Finset.range (s + 1),
          (-1 : RatFunc ℂ) ^ a * (qUnit g2RatParam i : RatFunc ℂ) ^ (a : ℤ) *
            TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
              (TauCeti.laurentQuantumBinomial s a *
                TauCeti.laurentQuantumBinomial (N - s + a) s)) •
        divPowF g2RatParam n i (N - s) x := by
    rw [Finset.mul_sum, Finset.sum_smul,
      ← Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ 2 * n + 1))]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hcoord]
      by_cases hcond : 0 ≤ (a : ℤ) + ((N : ℤ) - 2 * (s : ℤ))
      · simp only [hcond, ↓reduceIte]
        rw [divPowE_divPowF_on_ihw hxw hxE s a _ hs (by omega)]
        simp only [has, ↓reduceIte, smul_smul]
        congr 1
        set b : ℕ := ((a : ℤ) + ((N : ℤ) - 2 * (s : ℤ))).toNat
        have hb : (b : ℤ) = (a : ℤ) + ((N : ℤ) - 2 * (s : ℤ)) := Int.toNat_of_nonneg hcond
        have hq : (qUnit g2RatParam i : RatFunc ℂ) ^ (b : ℤ) =
            (qUnit g2RatParam i : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) *
              (qUnit g2RatParam i : RatFunc ℂ) ^ (a : ℤ) := by
          rw [hb, zpow_add₀ (qUnit g2RatParam i).ne_zero, mul_comm]
        have hsgn : (-1 : RatFunc ℂ) ^ b =
            (-1 : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) * (-1 : RatFunc ℂ) ^ a := by
          rw [← zpow_natCast (-1 : RatFunc ℂ) b, hb,
            zpow_add₀ (by norm_num : (-1 : RatFunc ℂ) ≠ 0), zpow_natCast, mul_comm]
        rw [hq, hsgn]; ring
      · simp only [hcond, ↓reduceIte]
        rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt (by omega : N - s + a < s),
          mul_zero, map_zero, mul_zero, mul_zero, zero_smul]
    · intro a ha hnot
      have has : ¬ a ≤ s := by
        intro hle; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [hcoord]
      split_ifs with hcond
      · dsimp only
        rw [divPowE_divPowF_on_ihw hxw hxE s a _ hs (by omega)]
        simp only [has, ↓reduceIte, smul_zero]
      · rfl
  rw [hsplit]
  congr 1
  have heval := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
    (congrArg LaurentPolynomial.invert (laurentWeylSum_diag s (N - s)))
  simp only [laurentWeylSum, map_sum, map_mul, map_pow, map_neg, map_one,
    LaurentPolynomial.invert_T, TauCeti.invert_laurentQuantumBinomial,
    TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val] at heval
  have hsum_eq : (∑ a ∈ Finset.range (s + 1),
      (-1 : RatFunc ℂ) ^ a * (qUnit g2RatParam i : RatFunc ℂ) ^ (a : ℤ) *
        TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
          (TauCeti.laurentQuantumBinomial s a *
            TauCeti.laurentQuantumBinomial (N - s + a) s)) =
      (-1 : RatFunc ℂ) ^ s *
        (qUnit g2RatParam i : RatFunc ℂ) ^ ((((N - s : ℕ) : ℤ) + 1) * (s : ℤ)) := by
    convert heval using 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, show -((a : ℤ) * ((s : ℤ) - (s : ℤ) - 1)) = (a : ℤ) by ring]
      ring
    · congr 2; ring
  rw [hsum_eq]
  have hq : (qUnit g2RatParam i : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) *
      (qUnit g2RatParam i : RatFunc ℂ) ^ ((((N - s : ℕ) : ℤ) + 1) * (s : ℤ)) =
      (qUnit g2RatParam i : RatFunc ℂ) ^ ((((N - s : ℕ) : ℤ) * ((s : ℤ) + 1))) := by
    rw [← zpow_add₀ (qUnit g2RatParam i).ne_zero]
    congr 1
    have hNs : (N : ℤ) = ((N - s : ℕ) : ℤ) + (s : ℤ) := by omega
    rw [hNs]; ring
  have hsgn : (-1 : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) * (-1 : RatFunc ℂ) ^ s =
      (-1 : RatFunc ℂ) ^ (N - s) := by
    rw [← zpow_natCast (-1 : RatFunc ℂ) s, ← zpow_add₀ (by norm_num : (-1 : RatFunc ℂ) ≠ 0),
      show ((N : ℤ) - 2 * (s : ℤ)) + (s : ℤ) = ((N - s : ℕ) : ℤ) by omega, zpow_natCast]
  calc ((-1 : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) *
          (qUnit g2RatParam i : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ))) *
        ((-1 : RatFunc ℂ) ^ s *
          (qUnit g2RatParam i : RatFunc ℂ) ^ ((((N - s : ℕ) : ℤ) + 1) * (s : ℤ)))
      = ((-1 : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) * (-1 : RatFunc ℂ) ^ s) *
        ((qUnit g2RatParam i : RatFunc ℂ) ^ ((N : ℤ) - 2 * (s : ℤ)) *
          (qUnit g2RatParam i : RatFunc ℂ) ^ ((((N - s : ℕ) : ℤ) + 1) * (s : ℤ))) := by ring
    _ = _ := by rw [hsgn, hq]

/-- `lusWeylTInv v n i` is a left inverse of `lusWeylT v n i` over every field `F` and unit `v`. -/
theorem lusWeylTInv_comp_lusWeylT (v : Fˣ) (n : ℕ) (i : Fin 2) :
    lusWeylTInv v n i ∘ₗ lusWeylT v n i = LinearMap.id := by
  have hRat : lusWeylTInv g2RatParam n i ∘ₗ lusWeylT g2RatParam n i = LinearMap.id := by
    refine LinearMap.ext fun y ↦ ?_
    have hy : y ∈ Submodule.span (RatFunc ℂ)
        { z : g2FundPowIdx n → RatFunc ℂ |
          ∃ (μ : ℤ × ℤ) (x : g2FundPowIdx n → RatFunc ℂ) (r : ℕ),
            (∀ p, x p ≠ 0 → g2PowWt p = μ) ∧
            g2PowActE g2RatParam n i x = 0 ∧
            z = divPowF g2RatParam n i r x } := by
      rw [pow_ihw_span_eq_top n i]; trivial
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun c a _ ha ↦ by rw [map_smul, map_smul, ha]) hy
    rintro z ⟨μ, x, r, hxw, hxE, rfl⟩
    by_cases hr : r ≤ (g2WtCoord i μ).toNat
    · rw [LinearMap.comp_apply, LinearMap.id_apply, lusWeylT_on_ihw_rat hxw hxE hr, map_smul,
        lusWeylTInv_on_ihw_rat hxw hxE (Nat.sub_le _ _), smul_smul, Nat.sub_sub_self hr]
      have h1 : ((-1 : RatFunc ℂ) ^ r *
            (qUnit g2RatParam i : RatFunc ℂ) ^
              (-((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1)))) *
          ((-1 : RatFunc ℂ) ^ r *
            (qUnit g2RatParam i : RatFunc ℂ) ^
              ((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1))) = 1 := by
        have hq : (qUnit g2RatParam i : RatFunc ℂ) ^
              (-((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1))) *
            (qUnit g2RatParam i : RatFunc ℂ) ^
              ((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1)) = 1 := by
          rw [← zpow_add₀ (qUnit g2RatParam i).ne_zero, neg_add_cancel, zpow_zero]
        have hs : (-1 : RatFunc ℂ) ^ r * (-1 : RatFunc ℂ) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        calc _ = ((-1 : RatFunc ℂ) ^ r * (-1 : RatFunc ℂ) ^ r) *
              ((qUnit g2RatParam i : RatFunc ℂ) ^
                (-((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1))) *
              (qUnit g2RatParam i : RatFunc ℂ) ^
                ((r : ℤ) * ((((g2WtCoord i μ).toNat - r : ℕ) : ℤ) + 1))) := by ring
          _ = 1 := by rw [hs, hq, mul_one]
      rw [h1, one_smul]
    · rw [pow_ihw_divPowF_eq_zero_of_gt hxw hxE (by omega), map_zero, map_zero]
  have hTi := lusWeylTInv_laurent g2RatParam n i
  have hT := lusWeylT_laurent g2RatParam n i
  have hmap := mapMat_congr (laurentSpec v) (hTi.comp hT) (hasMatEntries_id _) hRat
  rw [mapMat_comp (laurentSpec v) hTi hT, mapMat_id,
    mapMat_lusWeylTInv (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) n i hTi,
    mapMat_lusWeylT (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) n i hT] at hmap
  exact hmap

/-- `lusWeylTInv v n i` is a right inverse of `lusWeylT v n i` over every field `F` and unit `v`. -/
theorem lusWeylT_comp_lusWeylTInv (v : Fˣ) (n : ℕ) (i : Fin 2) :
    lusWeylT v n i ∘ₗ lusWeylTInv v n i = LinearMap.id := by
  have hRat : lusWeylT g2RatParam n i ∘ₗ lusWeylTInv g2RatParam n i = LinearMap.id := by
    refine LinearMap.ext fun y ↦ ?_
    have hy : y ∈ Submodule.span (RatFunc ℂ)
        { z : g2FundPowIdx n → RatFunc ℂ |
          ∃ (μ : ℤ × ℤ) (x : g2FundPowIdx n → RatFunc ℂ) (r : ℕ),
            (∀ p, x p ≠ 0 → g2PowWt p = μ) ∧
            g2PowActE g2RatParam n i x = 0 ∧
            z = divPowF g2RatParam n i r x } := by
      rw [pow_ihw_span_eq_top n i]; trivial
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun c a _ ha ↦ by rw [map_smul, map_smul, ha]) hy
    rintro z ⟨μ, x, s, hxw, hxE, rfl⟩
    by_cases hs : s ≤ (g2WtCoord i μ).toNat
    · rw [LinearMap.comp_apply, LinearMap.id_apply, lusWeylTInv_on_ihw_rat hxw hxE hs, map_smul,
        lusWeylT_on_ihw_rat hxw hxE (Nat.sub_le _ _), smul_smul, Nat.sub_sub_self hs]
      have h1 : ((-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s) *
            (qUnit g2RatParam i : RatFunc ℂ) ^
              ((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1))) *
          ((-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s) *
            (qUnit g2RatParam i : RatFunc ℂ) ^
              (-((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1)))) = 1 := by
        have hq : (qUnit g2RatParam i : RatFunc ℂ) ^
              ((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1)) *
            (qUnit g2RatParam i : RatFunc ℂ) ^
              (-((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1))) = 1 := by
          rw [← zpow_add₀ (qUnit g2RatParam i).ne_zero, add_neg_cancel, zpow_zero]
        have hsgn : (-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s) *
            (-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s) = 1 := by
          rw [← mul_pow]; norm_num
        calc _ = ((-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s) *
              (-1 : RatFunc ℂ) ^ ((g2WtCoord i μ).toNat - s)) *
              ((qUnit g2RatParam i : RatFunc ℂ) ^
                ((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1)) *
              (qUnit g2RatParam i : RatFunc ℂ) ^
                (-((((g2WtCoord i μ).toNat - s : ℕ) : ℤ) * ((s : ℤ) + 1)))) := by ring
          _ = 1 := by rw [hsgn, hq, mul_one]
      rw [h1, one_smul]
    · rw [pow_ihw_divPowF_eq_zero_of_gt hxw hxE (by omega), map_zero, map_zero]
  have hTi := lusWeylTInv_laurent g2RatParam n i
  have hT := lusWeylT_laurent g2RatParam n i
  have hmap := mapMat_congr (laurentSpec v) (hT.comp hTi) (hasMatEntries_id _) hRat
  rw [mapMat_comp (laurentSpec v) hT hTi, mapMat_id,
    mapMat_lusWeylT (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) n i hT,
    mapMat_lusWeylTInv (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) n i hTi] at hmap
  exact hmap

/-- Longest Weyl element operator $w_0 = (T_0 T_1)^3$ on $P_n$. -/
def lusWeylW (v : Fˣ) (n : ℕ) : Module.End F (g2FundPowIdx n → F) :=
  (lusWeylT v n 0 ∘ₗ lusWeylT v n 1) ^ 3

/-- Inverse longest Weyl element operator $w_0^{-1} = (T_1^{-1} T_0^{-1})^3$ on $P_n$. -/
def lusWeylWInv (v : Fˣ) (n : ℕ) : Module.End F (g2FundPowIdx n → F) :=
  (lusWeylTInv v n 1 ∘ₗ lusWeylTInv v n 0) ^ 3

private lemma end_cube_inv {α : Type*} (A B : Module.End F (α → F)) (h : A ∘ₗ B = LinearMap.id) :
    (A ^ 3) ∘ₗ (B ^ 3) = LinearMap.id := by
  have happ : ∀ x, A (B x) = x := fun x ↦ by
    have := congrArg (fun L ↦ L x) h; simpa [LinearMap.comp_apply] using this
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, pow_succ, pow_succ, pow_one,
    pow_succ, pow_succ, pow_one]
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, happ]

theorem lusWeylWInv_comp_lusWeylW (v : Fˣ) (n : ℕ) :
    lusWeylWInv v n ∘ₗ lusWeylW v n = LinearMap.id := by
  have hstep : (lusWeylTInv v n 1 ∘ₗ lusWeylTInv v n 0) ∘ₗ (lusWeylT v n 0 ∘ₗ lusWeylT v n 1) =
      LinearMap.id := by
    have h0 : ∀ x, lusWeylTInv v n 0 (lusWeylT v n 0 x) = x := fun x ↦ by
      have := congrArg (fun L ↦ L x) (lusWeylTInv_comp_lusWeylT v n 0)
      simpa [LinearMap.comp_apply] using this
    have h1 : ∀ x, lusWeylTInv v n 1 (lusWeylT v n 1 x) = x := fun x ↦ by
      have := congrArg (fun L ↦ L x) (lusWeylTInv_comp_lusWeylT v n 1)
      simpa [LinearMap.comp_apply] using this
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, h0, h1]
  exact end_cube_inv _ _ hstep

theorem lusWeylW_comp_lusWeylWInv (v : Fˣ) (n : ℕ) :
    lusWeylW v n ∘ₗ lusWeylWInv v n = LinearMap.id := by
  have hstep : (lusWeylT v n 0 ∘ₗ lusWeylT v n 1) ∘ₗ (lusWeylTInv v n 1 ∘ₗ lusWeylTInv v n 0) =
      LinearMap.id := by
    have h0 : ∀ x, lusWeylT v n 0 (lusWeylTInv v n 0 x) = x := fun x ↦ by
      have := congrArg (fun L ↦ L x) (lusWeylT_comp_lusWeylTInv v n 0)
      simpa [LinearMap.comp_apply] using this
    have h1 : ∀ x, lusWeylT v n 1 (lusWeylTInv v n 1 x) = x := fun x ↦ by
      have := congrArg (fun L ↦ L x) (lusWeylT_comp_lusWeylTInv v n 1)
      simpa [LinearMap.comp_apply] using this
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, h0, h1]
  exact end_cube_inv _ _ hstep

private lemma comp_wt_shift {n : ℕ} (A B : Module.End F (g2FundPowIdx n → F))
    (σ τ : ℤ × ℤ → ℤ × ℤ)
    (hA : ∀ p q, A (Pi.single p 1) q ≠ 0 → g2PowWt q = σ (g2PowWt p))
    (hB : ∀ p q, B (Pi.single p 1) q ≠ 0 → g2PowWt q = τ (g2PowWt p))
    (p q : g2FundPowIdx n) (h : (A ∘ₗ B) (Pi.single p 1) q ≠ 0) :
    g2PowWt q = σ (τ (g2PowWt p)) := by
  have hexp : B (Pi.single p 1) =
      ∑ r : g2FundPowIdx n, B (Pi.single p 1) r • Pi.single r 1 := by
    funext r; simp [Pi.single_apply]
  rw [LinearMap.comp_apply, hexp, map_sum, Finset.sum_apply] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at hr
  rw [hA r q (right_ne_zero_of_mul hr), hB p r (left_ne_zero_of_mul hr)]

/-- The longest Weyl operator `lusWeylW v n` negates weights: `μ ↦ -μ`. -/
theorem lusWeylW_wt (v : Fˣ) (n : ℕ) (p q : g2FundPowIdx n)
    (h : lusWeylW v n (Pi.single p 1) q ≠ 0) :
    g2PowWt q = -g2PowWt p := by
  let ρ : ℤ × ℤ → ℤ × ℤ := g2SimpleRefl 0 ∘ g2SimpleRefl 1
  have h01 : ∀ a b, (lusWeylT v n 0 ∘ₗ lusWeylT v n 1) (Pi.single a 1) b ≠ 0 →
      g2PowWt b = ρ (g2PowWt a) :=
    fun a b hab ↦ comp_wt_shift _ _ _ _ (lusWeylT_wt v n 0) (lusWeylT_wt v n 1) a b hab
  have h01_sq : ∀ a b,
      ((lusWeylT v n 0 ∘ₗ lusWeylT v n 1) ∘ₗ (lusWeylT v n 0 ∘ₗ lusWeylT v n 1))
        (Pi.single a 1) b ≠ 0 →
      g2PowWt b = (ρ ∘ ρ) (g2PowWt a) :=
    fun a b hab ↦ comp_wt_shift _ _ ρ ρ h01 h01 a b hab
  unfold lusWeylW at h
  rw [pow_succ, pow_succ, pow_one, Module.End.mul_eq_comp, Module.End.mul_eq_comp] at h
  have h2 := comp_wt_shift _ _ (ρ ∘ ρ) ρ h01_sq h01 p q h
  have h3 := g2SimpleRefl_coxeter_cube (g2PowWt p)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h3
  exact h2.trans h3

theorem lusWeylT_comm_of_lusModHom {v : Fˣ} {n : ℕ} (f : G2LusModHom v n n) (i : Fin 2) :
    lusWeylT v n i ∘ₗ f.toFun = f.toFun ∘ₗ lusWeylT v n i := by
  refine LinearMap.ext fun x ↦ ?_
  unfold lusWeylT
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hP : g2WtProj n μ (f.toFun x) = f.toFun (g2WtProj n μ x) := by
    have := congrArg (fun L ↦ L x) (f.map_wtProj μ)
    simpa [LinearMap.comp_apply] using this.symm
  rw [hP]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    congr 1
    have hF : ∀ y, divPowF v n i ((a : ℤ) + g2WtCoord i μ).toNat (f.toFun y) =
        f.toFun (divPowF v n i ((a : ℤ) + g2WtCoord i μ).toNat y) := fun y ↦ by
      have := congrArg (fun L ↦ L y) (f.map_divPowF i ((a : ℤ) + g2WtCoord i μ).toNat)
      simpa [LinearMap.comp_apply] using this.symm
    have hE : ∀ y, divPowE v n i a (f.toFun y) = f.toFun (divPowE v n i a y) := fun y ↦ by
      have := congrArg (fun L ↦ L y) (f.map_divPowE i a)
      simpa [LinearMap.comp_apply] using this.symm
    rw [hF, hE]
  · simp

theorem lusWeylW_comm_of_lusModHom {v : Fˣ} {n : ℕ} (f : G2LusModHom v n n) :
    lusWeylW v n ∘ₗ f.toFun = f.toFun ∘ₗ lusWeylW v n := by
  have h01 : ∀ x, (lusWeylT v n 0 ∘ₗ lusWeylT v n 1) (f.toFun x) =
      f.toFun ((lusWeylT v n 0 ∘ₗ lusWeylT v n 1) x) := fun x ↦ by
    have h1 := congrArg (fun L ↦ L x) (lusWeylT_comm_of_lusModHom f 1)
    have h0 := congrArg (fun L ↦ L (lusWeylT v n 1 x)) (lusWeylT_comm_of_lusModHom f 0)
    simp only [LinearMap.comp_apply] at h1 h0 ⊢
    rw [h1, h0]
  refine LinearMap.ext fun x ↦ ?_
  unfold lusWeylW
  rw [pow_succ, pow_succ, pow_one]
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, h01]

private lemma diagTrace_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Module.End F (α → F)) :
    ∑ a : α, (A ∘ₗ B) (Pi.single a 1) a = ∑ a : α, (B ∘ₗ A) (Pi.single a 1) a := by
  have hexp : ∀ (L M : Module.End F (α → F)) (a : α),
      (L ∘ₗ M) (Pi.single a 1) a = ∑ b : α, M (Pi.single a 1) b * L (Pi.single b 1) a := by
    intro L M a
    have hM : M (Pi.single a 1) = ∑ b : α, M (Pi.single a 1) b • Pi.single b 1 := by
      funext b; simp [Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hM]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- **Universal Sphericality**: for every field `F`, unit `v : Fˣ`, and Lusztig endomorphism
`f : G2LusModHom v n n`, the left and right quantum traces coincide. -/
theorem powLeftTrace_eq_powRightTrace_of_lusModHom {v : Fˣ} {n : ℕ} (f : G2LusModHom v n n) :
    powLeftTrace v f.toFun = powRightTrace v f.toFun := by
  let D : Module.End F (g2FundPowIdx n → F) :=
    diagEnd fun a ↦ (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a))
  let DInv : Module.End F (g2FundPowIdx n → F) :=
    diagEnd fun a ↦ (v : F) ^ (-2 * g2WeightForm3 (1, 1) (g2PowWt a))
  have hL : powLeftTrace v f.toFun = ∑ a : g2FundPowIdx n, (D ∘ₗ f.toFun) (Pi.single a 1) a := by
    rfl
  have hR : powRightTrace v f.toFun =
      ∑ a : g2FundPowIdx n, (DInv ∘ₗ f.toFun) (Pi.single a 1) a := by
    rfl
  have hWD : lusWeylW v n ∘ₗ D = DInv ∘ₗ lusWeylW v n := by
    refine linMap_ext_single fun a b ↦ ?_
    have hD : D (Pi.single a 1) =
        ((v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a))) • Pi.single a 1 := by
      funext c; by_cases hca : c = a <;> simp [D, diagEnd_apply, hca, Pi.single_eq_of_ne]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hD, map_smul, Pi.smul_apply, smul_eq_mul]
    change (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) * lusWeylW v n (Pi.single a 1) b =
      (v : F) ^ (-2 * g2WeightForm3 (1, 1) (g2PowWt b)) * lusWeylW v n (Pi.single a 1) b
    by_cases hw : lusWeylW v n (Pi.single a 1) b = 0
    · simp [hw]
    · rw [lusWeylW_wt v n a b hw]
      congr 2
      simp only [g2WeightForm3_eq, Prod.fst_neg, Prod.snd_neg]; ring
  rw [hL, hR]
  have h1 : D ∘ₗ f.toFun = lusWeylWInv v n ∘ₗ (lusWeylW v n ∘ₗ (D ∘ₗ f.toFun)) := by
    refine LinearMap.ext fun x ↦ ?_
    have hinv := congrArg (fun L ↦ L (D (f.toFun x))) (lusWeylWInv_comp_lusWeylW v n)
    simpa [LinearMap.comp_apply] using hinv.symm
  have h2 : (lusWeylW v n ∘ₗ (D ∘ₗ f.toFun)) ∘ₗ lusWeylWInv v n = DInv ∘ₗ f.toFun := by
    refine LinearMap.ext fun x ↦ ?_
    have hWDx := congrArg (fun L ↦ L (f.toFun (lusWeylWInv v n x))) hWD
    have hfx := congrArg (fun L ↦ DInv (L (lusWeylWInv v n x))) (lusWeylW_comm_of_lusModHom f)
    have hinvx := congrArg (fun L ↦ DInv (f.toFun (L x))) (lusWeylW_comp_lusWeylWInv v n)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hWDx hfx hinvx ⊢
    rw [hWDx, hfx, hinvx]
  rw [h1, diagTrace_comm, h2]

end LusztigWeyl

end G2Quantum

end CategoryTheory
