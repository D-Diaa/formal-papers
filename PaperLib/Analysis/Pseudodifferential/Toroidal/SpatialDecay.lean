module

public import PaperLib.Analysis.Pseudodifferential.Toroidal.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Toroidal Pseudodifferential Operators: Binomial Expansion, Summation by Parts, and Spatial Decay

This module develops the discrete binomial expansion for multi-index lattice differences
`PaperLib.UnitAddTorus.fwdDiff`, discrete summation by parts on `Fin n → ℤ` pairing `fwdDiff` with
the backward difference `bwdDiff` (and the translated identity for `negFwdDiff`), exact difference
identities for periodic torus characters `mFourier` together with off-diagonal oscillatory
division, commutation of `fwdDiff` and `torusPartialDeriv`, Euclidean frequency-symbol restriction
and Bessel-potential toroidal symbols `japaneseBracket ^ m`, rapid Fourier coefficient decay of
smooth torus functions, and Ruzhansky–Turunen's spatial Fourier expansion and decay lemma for
toroidal Hörmander symbols $a \in S^m_{\rho,\delta}(\mathbb{T}^n \times \mathbb{Z}^n)$, under
standard Lean axioms.

## Main declarations

* `PaperLib.UnitAddTorus.multiIndexBox`, `PaperLib.UnitAddTorus.multiIndexChoose`,
  `PaperLib.UnitAddTorus.fwdDiff_eq_sum_multiIndexBox`,
  `PaperLib.UnitAddTorus.bwdDiff_eq_sum_multiIndexBox`:
  multi-index box $\{\gamma \le \alpha\}$, multi-index binomials $\binom{\alpha}{\gamma}$,
  and discrete multi-index binomial expansions for $\Delta_\xi^\alpha$ and
  $\widetilde{\Delta}_\xi^\alpha$.
* `PaperLib.UnitAddTorus.tsum_mul_fwdDiff_eq_neg_one_pow_mul_tsum_bwdDiff`,
  `PaperLib.UnitAddTorus.tsum_mul_fwdDiff_eq_tsum_negFwdDiff_sub`,
  `PaperLib.UnitAddTorus.tsum_negFwdDiff_mul_shift_eq_tsum_mul_fwdDiff`,
  `PaperLib.UnitAddTorus.summable_norm_mul_shift_of_japaneseBracket`:
  discrete summation by parts on $\mathbb{Z}^n$ (both under direct shift-summability and under
  Japanese-bracket weighted growth/decay hypotheses).
* `PaperLib.UnitAddTorus.fwdDiff_mFourier`, `PaperLib.UnitAddTorus.negFwdDiff_mFourier`,
  `PaperLib.UnitAddTorus.bwdDiff_mFourier`,
  `PaperLib.UnitAddTorus.prod_fourier_one_sub_one_ne_zero`,
  `PaperLib.UnitAddTorus.tsum_mFourier_mul_eq_inv_prod_mul_tsum_negFwdDiff`,
  `PaperLib.UnitAddTorus.tsum_mFourier_mul_eq_inv_prod_mul_tsum_fwdDiff`:
  lattice difference formulas on `mFourier` and off-diagonal oscillatory division.
* `PaperLib.UnitAddTorus.fwdDiff_torusPartialDeriv_comm`,
  `PaperLib.UnitAddTorus.IsToroidalSymbol.add`, `PaperLib.UnitAddTorus.IsToroidalSymbol.smul`,
  `PaperLib.UnitAddTorus.isToroidalSymbol_of_euclideanFrequency`,
  `PaperLib.UnitAddTorus.isToroidalSymbol_japaneseBracket_rpow`,
  `PaperLib.UnitAddTorus.exists_norm_mFourierCoeff_le_japaneseBracket_rpow`,
  `PaperLib.UnitAddTorus.IsToroidalSymbol.summable_periodicFIO_of_smooth`:
  commutation of $\Delta_\xi^\alpha$ and $\partial_x^\beta$, symbol algebra, Euclidean restriction
  and discrete Bessel-potential symbols, rapid decay of smooth Fourier coefficients, and absolute
  convergence of `periodicFIO` on $C^\infty(\mathbb{T}^n)$.
* `PaperLib.UnitAddTorus.IsToroidalSymbol.hasSum_spatial_mFourier`,
  `PaperLib.UnitAddTorus.IsToroidalSymbol.spatial_mFourier_expansion`,
  `PaperLib.UnitAddTorus.IsToroidalSymbol.exists_fwdDiff_mFourierCoeff_le`:
  spatial Fourier expansion $a(x, \xi) = \sum_\eta e_\eta(x)\,\widehat{a}(\eta, \xi)$ and rapid
  spatial-frequency decay $|\Delta_\xi^\alpha \widehat{a}(\eta, \xi)| \le C_{r,\alpha}
  \langle \eta \rangle^{-r} \langle \xi \rangle^{m - \rho|\alpha| + r\delta}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology UnitAddTorus
open scoped BigOperators ContDiff Real

namespace PaperLib.UnitAddTorus

/-! ### 1. Discrete Multi-Index Binomial Expansion -/

section DiscreteBinomial

variable {n : ℕ}

/-- The coordinatewise multi-index box `{γ : Fin n → ℕ | ∀ i, γ i ≤ α i}` as a `Finset`. -/
def multiIndexBox (α : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (α i + 1)

theorem multiIndexBox_def (α : Fin n → ℕ) :
    multiIndexBox α = Fintype.piFinset fun i ↦ Finset.range (α i + 1) := by rfl

@[simp, grind =]
theorem mem_multiIndexBox {α γ : Fin n → ℕ} :
    γ ∈ multiIndexBox α ↔ ∀ i : Fin n, γ i ≤ α i := by
  simp only [multiIndexBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

/-- Multi-index binomial coefficient `∏ i, (α i).choose (γ i)`. -/
def multiIndexChoose (α γ : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (α i).choose (γ i)

theorem multiIndexChoose_def (α γ : Fin n → ℕ) :
    multiIndexChoose α γ = ∏ i : Fin n, (α i).choose (γ i) := by rfl

@[simp, grind =]
theorem multiIndexChoose_self (α : Fin n → ℕ) :
    multiIndexChoose α α = 1 := by
  simp [multiIndexChoose]

theorem multiIndexChoose_eq_zero_of_not_le {α γ : Fin n → ℕ} (h : ¬∀ i : Fin n, γ i ≤ α i) :
    multiIndexChoose α γ = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

theorem multiIndexChoose_sub {α γ : Fin n → ℕ} (h : ∀ i : Fin n, γ i ≤ α i) :
    multiIndexChoose α (fun i ↦ α i - γ i) = multiIndexChoose α γ := by
  simp only [multiIndexChoose]
  refine Finset.prod_congr rfl fun i _ ↦ Nat.choose_symm (h i)

private theorem fwdDiff1_iterate_eq_sum {E : Type*} [AddCommGroup E]
    (j : Fin n) (k : ℕ) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    (fwdDiff1 j)^[k] u ξ =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - m) * k.choose m) • u (ξ + m • latticeBasisVec j) := by
  have heq : fwdDiff1 (E := E) j = _root_.fwdDiff (latticeBasisVec j) := by
    funext v ζ; exact fwdDiff1_apply j v ζ
  rw [heq]
  exact _root_.fwdDiff_iter_eq_sum_shift (latticeBasisVec j) u k ξ

/-- **Discrete multi-index binomial expansion** (Ruzhansky–Turunen, Proposition 3.3.4):
`(Δ_ξ^α u)(ξ) = ∑ γ ∈ multiIndexBox α, ((-1)^(|α - γ|) * multiIndexChoose α γ) • u(ξ + γ)`. -/
theorem fwdDiff_eq_sum_multiIndexBox {E : Type*} [AddCommGroup E]
    (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    fwdDiff α u ξ =
      ∑ γ ∈ multiIndexBox α,
        ((-1 : ℤ) ^ (∑ i : Fin n, (α i - γ i)) * (multiIndexChoose α γ : ℤ)) •
          u (ξ + fun i ↦ (γ i : ℤ)) := by
  suffices hlist : ∀ (l : List (Fin n)), l.Nodup →
      ∀ ζ : Fin n → ℤ,
        l.foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) u ζ =
          ∑ γ ∈ (Fintype.piFinset fun i : Fin n ↦
              if i ∈ l then Finset.range (α i + 1) else {0}),
            ((-1 : ℤ) ^ (∑ i ∈ l.toFinset, (α i - γ i)) *
              (∏ i ∈ l.toFinset, ((α i).choose (γ i) : ℤ))) •
                u (ζ + fun i ↦ (γ i : ℤ)) by
    have hfin := hlist (List.finRange n) (List.nodup_finRange n) ξ
    have hset : (List.finRange n).toFinset = Finset.univ := by
      ext i; simp
    have hbox : (Fintype.piFinset fun i : Fin n ↦
        if i ∈ List.finRange n then Finset.range (α i + 1) else {0}) = multiIndexBox α := by
      simp [multiIndexBox, List.mem_finRange]
    rw [fwdDiff_def, hfin, hbox, hset]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp [multiIndexChoose, Nat.cast_prod]
  intro l hnodup
  induction l with
  | nil =>
    intro ζ
    have hbox0 : (Fintype.piFinset fun _i : Fin n ↦ ({0} : Finset ℕ)) = {0} := by
      ext γ
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    have hz : (ζ + fun _i : Fin n ↦ (0 : ℤ)) = ζ := by ext i; simp
    simp [hbox0, hz]
  | cons j l ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hj_not_mem, hnodup_l⟩ := hnodup
    intro ζ
    simp only [List.foldr_cons]
    rw [fwdDiff1_iterate_eq_sum]
    set BoxL : Finset (Fin n → ℕ) :=
      Fintype.piFinset fun i : Fin n ↦ if i ∈ l then Finset.range (α i + 1) else {0}
    have hl_eq : ∀ m ∈ Finset.range (α j + 1),
        ((-1 : ℤ) ^ (α j - m) * ↑((α j).choose m)) •
          l.foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) u (ζ + m • latticeBasisVec j) =
        ∑ γ ∈ BoxL,
          ((-1 : ℤ) ^ ((α j - m) + ∑ i ∈ l.toFinset, (α i - γ i)) *
            (↑((α j).choose m) * ∏ i ∈ l.toFinset, ((α i).choose (γ i) : ℤ))) •
              u (ζ + fun i ↦ ((Function.update γ j m) i : ℤ)) := by
      intro m _
      rw [ih hnodup_l (ζ + m • latticeBasisVec j), Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγj : γ j = 0 := by
        have hmem := (Fintype.mem_piFinset.1 hγ) j
        simpa [hj_not_mem] using hmem
      have harg : ζ + m • latticeBasisVec j + (fun i ↦ (γ i : ℤ)) =
          ζ + fun i ↦ ((Function.update γ j m) i : ℤ) := by
        ext i
        by_cases hij : i = j
        · subst hij
          rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, latticeBasisVec_self, nsmul_eq_mul,
            mul_one, hγj, Nat.cast_zero, add_zero, Pi.add_apply, Function.update_self]
        · have hb0 : latticeBasisVec j i = 0 := latticeBasisVec_of_ne hij
          simp only [Pi.add_apply, Pi.smul_apply, hb0, smul_zero, add_zero,
            Function.update_of_ne hij]
      rw [harg, smul_smul, pow_add]
      congr 1; ring
    rw [Finset.sum_congr rfl hl_eq, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Function.update p.2 j p.1) ?_ ?_ ?_ ?_
    · rintro ⟨m, γ⟩ hp
      rcases Finset.mem_product.1 hp with ⟨hm, hγ⟩
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hij : i = j
      · subst hij; simp [hm]
      · simp only [Function.update_of_ne hij, List.mem_cons, hij, false_or]
        exact (Fintype.mem_piFinset.1 hγ) i
    · rintro ⟨m₁, γ₁⟩ hp₁ ⟨m₂, γ₂⟩ hp₂ heq
      rcases Finset.mem_product.1 hp₁ with ⟨_, hγ₁⟩
      rcases Finset.mem_product.1 hp₂ with ⟨_, hγ₂⟩
      dsimp only at heq
      have hm_eq : m₁ = m₂ := by
        simpa using congrFun heq j
      subst hm_eq
      refine Prod.ext rfl (funext fun i ↦ ?_)
      dsimp only
      by_cases hij : i = j
      · subst hij
        have h1 : γ₁ i = 0 := by simpa [hj_not_mem] using (Fintype.mem_piFinset.1 hγ₁) i
        have h2 : γ₂ i = 0 := by simpa [hj_not_mem] using (Fintype.mem_piFinset.1 hγ₂) i
        rw [h1, h2]
      · simpa [Function.update_of_ne hij] using congrFun heq i
    · intro δ hδ
      refine ⟨(δ j, Function.update δ j 0), ?_, ?_⟩
      · refine Finset.mem_product.2 ⟨?_, ?_⟩
        · simpa using (Fintype.mem_piFinset.1 hδ) j
        · rw [Fintype.mem_piFinset]
          intro i
          by_cases hij : i = j
          · subst hij; simp [hj_not_mem]
          · have hi := (Fintype.mem_piFinset.1 hδ) i
            simpa [Function.update_of_ne hij, hij] using hi
      · ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
    · rintro ⟨m, γ⟩ _
      have hj_fin : j ∉ l.toFinset := by simpa using hj_not_mem
      have hsum_upd : ∑ i ∈ (j :: l).toFinset, (α i - Function.update γ j m i) =
          (α j - m) + ∑ i ∈ l.toFinset, (α i - γ i) := by
        rw [List.toFinset_cons, Finset.sum_insert hj_fin]
        simp only [Function.update_self, add_right_inj]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := by rintro rfl; exact hj_fin hi
        simp [Function.update_of_ne hij]
      have hprod_upd : ∏ i ∈ (j :: l).toFinset, ((α i).choose (Function.update γ j m i) : ℤ) =
          ↑((α j).choose m) * ∏ i ∈ l.toFinset, ((α i).choose (γ i) : ℤ) := by
        rw [List.toFinset_cons, Finset.prod_insert hj_fin]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := by rintro rfl; exact hj_fin hi
        simp [Function.update_of_ne hij]
      rw [hsum_upd, hprod_upd]

/-- Binomial expansion for the backward difference `bwdDiff α u ξ`:
`(Δ̃_ξ^α u)(ξ) = ∑ γ ∈ multiIndexBox α, ((-1)^(|γ|) * multiIndexChoose α γ) • u(ξ - γ)`. -/
theorem bwdDiff_eq_sum_multiIndexBox {E : Type*} [AddCommGroup E]
    (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    bwdDiff α u ξ =
      ∑ γ ∈ multiIndexBox α,
        ((-1 : ℤ) ^ (∑ i : Fin n, γ i) * (multiIndexChoose α γ : ℤ)) •
          u (ξ - fun i ↦ (γ i : ℤ)) := by
  rw [bwdDiff_eq_fwdDiff_sub, fwdDiff_eq_sum_multiIndexBox]
  refine Finset.sum_bij (fun γ _ ↦ fun i ↦ α i - γ i) ?_ ?_ ?_ ?_
  · intro γ hγ
    rw [mem_multiIndexBox] at hγ ⊢
    exact fun i ↦ Nat.sub_le (α i) (γ i)
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    rw [mem_multiIndexBox] at hγ₁ hγ₂
    ext i
    have hi : α i - γ₁ i = α i - γ₂ i := congrFun heq i
    have h1 := hγ₁ i
    have h2 := hγ₂ i
    omega
  · intro δ hδ
    rw [mem_multiIndexBox] at hδ
    refine ⟨fun i ↦ α i - δ i, ?_, ?_⟩
    · rw [mem_multiIndexBox]; exact fun i ↦ Nat.sub_le (α i) (δ i)
    · ext i; exact Nat.sub_sub_self (hδ i)
  · intro γ hγ
    rw [mem_multiIndexBox] at hγ
    rw [multiIndexChoose_sub hγ]
    congr 2
    ext i
    have hi := hγ i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

end DiscreteBinomial

/-! ### 2. Discrete Summation by Parts on `Fin n → ℤ` -/

section SummationByParts

variable {n : ℕ}

/-- Sufficient condition for lattice shift-summability via Peetre's inequality: if
`∑ ξ, ‖φ ξ‖ * ⟨ξ⟩^M < ∞` and `‖ψ ξ‖ ≤ C * ⟨ξ⟩^M`, then
`∑ ξ, ‖φ ξ‖ * ‖ψ (ξ + c)‖ < ∞` for every shift `c : Fin n → ℤ`. -/
theorem summable_norm_mul_shift_of_japaneseBracket {φ ψ : (Fin n → ℤ) → ℂ} {M C : ℝ}
    (hφ : Summable fun ξ : Fin n → ℤ ↦ ‖φ ξ‖ * japaneseBracket ξ ^ M)
    (hψ : ∀ ξ : Fin n → ℤ, ‖ψ ξ‖ ≤ C * japaneseBracket ξ ^ M) (c : Fin n → ℤ) :
    Summable fun ξ : Fin n → ℤ ↦ ‖φ ξ‖ * ‖ψ (ξ + c)‖ := by
  have hC : 0 ≤ C := by
    have h0 := hψ 0
    rw [japaneseBracket_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_)
    (hφ.mul_right (C * 2 ^ (|M| / 2) * japaneseBracket c ^ |M|))
  have hp := japaneseBracket_peetre M ξ c
  calc ‖φ ξ‖ * ‖ψ (ξ + c)‖
      ≤ ‖φ ξ‖ * (C * japaneseBracket (ξ + c) ^ M) :=
        mul_le_mul_of_nonneg_left (hψ (ξ + c)) (norm_nonneg _)
    _ ≤ ‖φ ξ‖ * (C * (2 ^ (|M| / 2) * japaneseBracket ξ ^ M * japaneseBracket c ^ |M|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hC) (norm_nonneg _)
    _ = ‖φ ξ‖ * japaneseBracket ξ ^ M * (C * 2 ^ (|M| / 2) * japaneseBracket c ^ |M|) := by
        ring

/-- **Discrete summation by parts on `Fin n → ℤ`** (Ruzhansky–Turunen, Lemma 3.3.10):
if `∑ ξ, ‖φ ξ‖ * ‖ψ (ξ + γ)‖ < ∞` for every `γ ∈ multiIndexBox α`, then
`∑' ξ, φ ξ * fwdDiff α ψ ξ = (-1)^(|α|) * ∑' ξ, bwdDiff α φ ξ * ψ ξ`. -/
theorem tsum_mul_fwdDiff_eq_neg_one_pow_mul_tsum_bwdDiff {φ ψ : (Fin n → ℤ) → ℂ}
    (α : Fin n → ℕ)
    (hsum : ∀ γ ∈ multiIndexBox α,
      Summable fun ξ : Fin n → ℤ ↦ ‖φ ξ‖ * ‖ψ (ξ + fun i ↦ (γ i : ℤ))‖) :
    (∑' ξ : Fin n → ℤ, φ ξ * fwdDiff α ψ ξ) =
      (-1 : ℂ) ^ (∑ i : Fin n, α i) * ∑' ξ : Fin n → ℤ, bwdDiff α φ ξ * ψ ξ := by
  have hterm_lhs (γ : Fin n → ℕ) (hγ : γ ∈ multiIndexBox α) :
      Summable fun ξ : Fin n → ℤ ↦
        ((-1 : ℂ) ^ (∑ i : Fin n, (α i - γ i)) * (multiIndexChoose α γ : ℂ)) *
          (φ ξ * ψ (ξ + fun i ↦ (γ i : ℤ))) := by
    refine Summable.mul_left _ (Summable.of_norm ?_)
    simpa only [norm_mul] using hsum γ hγ
  have hterm_rhs (γ : Fin n → ℕ) (hγ : γ ∈ multiIndexBox α) :
      Summable fun ξ : Fin n → ℤ ↦
        ((-1 : ℂ) ^ (∑ i : Fin n, γ i) * (multiIndexChoose α γ : ℂ)) *
          (φ (ξ - fun i ↦ (γ i : ℤ)) * ψ ξ) := by
    refine Summable.mul_left _ (Summable.of_norm ?_)
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.addRight fun i ↦ (γ i : ℤ)
    rw [← e.summable_iff]
    refine (hsum γ hγ).congr fun ξ ↦ ?_
    simp [e]
  have hlhs_expand : (fun ξ : Fin n → ℤ ↦ φ ξ * fwdDiff α ψ ξ) =
      fun ξ ↦ ∑ γ ∈ multiIndexBox α,
        ((-1 : ℂ) ^ (∑ i : Fin n, (α i - γ i)) * (multiIndexChoose α γ : ℂ)) *
          (φ ξ * ψ (ξ + fun i ↦ (γ i : ℤ))) := by
    funext ξ
    rw [fwdDiff_eq_sum_multiIndexBox, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    ring
  have hrhs_expand : (fun ξ : Fin n → ℤ ↦ bwdDiff α φ ξ * ψ ξ) =
      fun ξ ↦ ∑ γ ∈ multiIndexBox α,
        ((-1 : ℂ) ^ (∑ i : Fin n, γ i) * (multiIndexChoose α γ : ℂ)) *
          (φ (ξ - fun i ↦ (γ i : ℤ)) * ψ ξ) := by
    funext ξ
    rw [bwdDiff_eq_sum_multiIndexBox, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    ring
  rw [hlhs_expand, Summable.tsum_finsetSum hterm_lhs, hrhs_expand,
    Summable.tsum_finsetSum hterm_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [tsum_mul_left, tsum_mul_left]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.addRight fun i ↦ (γ i : ℤ)
  have hshift_tsum :
      (∑' ξ : Fin n → ℤ, φ (ξ - fun i ↦ (γ i : ℤ)) * ψ ξ) =
        ∑' ξ : Fin n → ℤ, φ ξ * ψ (ξ + fun i ↦ (γ i : ℤ)) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun ξ ↦ ?_
    simp [e]
  rw [hshift_tsum]
  have hγ_le := mem_multiIndexBox.1 hγ
  have hexp : ∑ i : Fin n, (α i - γ i) + ∑ i : Fin n, γ i = ∑ i : Fin n, α i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hγ_le i)
  have hsign : (-1 : ℂ) ^ (∑ i : Fin n, α i) * (-1 : ℂ) ^ (∑ i : Fin n, γ i) =
      (-1 : ℂ) ^ (∑ i : Fin n, (α i - γ i)) := by
    rw [← hexp, pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  calc ((-1 : ℂ) ^ (∑ i : Fin n, (α i - γ i)) * (multiIndexChoose α γ : ℂ)) *
        (∑' ξ : Fin n → ℤ, φ ξ * ψ (ξ + fun i ↦ (γ i : ℤ)))
      = (-1 : ℂ) ^ (∑ i : Fin n, α i) *
          (((-1 : ℂ) ^ (∑ i : Fin n, γ i) * (multiIndexChoose α γ : ℂ)) *
            ∑' ξ : Fin n → ℤ, φ ξ * ψ (ξ + fun i ↦ (γ i : ℤ))) := by
        rw [← hsign]; ring

/-- Discrete summation by parts expressed via the shifted opposite-sign forward difference
`negFwdDiff α φ (ξ - α)`. -/
theorem tsum_mul_fwdDiff_eq_tsum_negFwdDiff_sub {φ ψ : (Fin n → ℤ) → ℂ}
    (α : Fin n → ℕ)
    (hsum : ∀ γ ∈ multiIndexBox α,
      Summable fun ξ : Fin n → ℤ ↦ ‖φ ξ‖ * ‖ψ (ξ + fun i ↦ (γ i : ℤ))‖) :
    (∑' ξ : Fin n → ℤ, φ ξ * fwdDiff α ψ ξ) =
      ∑' ξ : Fin n → ℤ, negFwdDiff α φ (ξ - fun i ↦ (α i : ℤ)) * ψ ξ := by
  rw [tsum_mul_fwdDiff_eq_neg_one_pow_mul_tsum_bwdDiff α hsum, ← tsum_mul_left]
  refine tsum_congr fun ξ ↦ ?_
  rw [negFwdDiff_eq_neg_one_pow_smul_fwdDiff, bwdDiff_eq_fwdDiff_sub, zsmul_eq_mul]
  push_cast; ring

/-- Unshifted pairing identity for the opposite-sign forward difference `negFwdDiff`: without the
`-α` argument shift, `negFwdDiff` pairs against the shifted sequence `ψ (ξ + α)`. -/
theorem tsum_negFwdDiff_mul_shift_eq_tsum_mul_fwdDiff {φ ψ : (Fin n → ℤ) → ℂ}
    (α : Fin n → ℕ)
    (hsum : ∀ γ ∈ multiIndexBox α,
      Summable fun ξ : Fin n → ℤ ↦ ‖φ ξ‖ * ‖ψ (ξ + fun i ↦ (γ i : ℤ))‖) :
    (∑' ξ : Fin n → ℤ, negFwdDiff α φ ξ * ψ (ξ + fun i ↦ (α i : ℤ))) =
      ∑' ξ : Fin n → ℤ, φ ξ * fwdDiff α ψ ξ := by
  rw [tsum_mul_fwdDiff_eq_tsum_negFwdDiff_sub α hsum]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.addRight fun i ↦ (α i : ℤ)
  rw [← e.tsum_eq (f := fun ξ ↦ negFwdDiff α φ (ξ - fun i ↦ (α i : ℤ)) * ψ ξ)]
  refine tsum_congr fun ξ ↦ ?_
  simp [e]

end SummationByParts

/-! ### 3. Difference Identities on Torus Characters and Oscillatory Division -/

section CharacterDifferences

variable {n : ℕ}

private theorem mFourier_latticeBasisVec (j : Fin n) (z : UnitAddTorus (Fin n)) :
    mFourier (latticeBasisVec j) z = fourier 1 (z j) := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j
    (fun i _ hij ↦ by rw [latticeBasisVec_of_ne hij, fourier_zero]) (by simp)]
  rw [latticeBasisVec_self]

private theorem mFourier_neg_latticeBasisVec (j : Fin n) (z : UnitAddTorus (Fin n)) :
    mFourier (-latticeBasisVec j) z = fourier (-1) (z j) := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j
    (fun i _ hij ↦ by rw [Pi.neg_apply, latticeBasisVec_of_ne hij, neg_zero, fourier_zero])
    (by simp)]
  rw [Pi.neg_apply, latticeBasisVec_self]

/-- Single forward difference of `ζ ↦ mFourier ζ z` along coordinate `j`. -/
theorem fwdDiff1_mFourier (j : Fin n) (z : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    fwdDiff1 j (fun ζ ↦ mFourier ζ z) ξ = (fourier 1 (z j) - 1) * mFourier ξ z := by
  rw [fwdDiff1_apply, mFourier_add, mFourier_latticeBasisVec]
  ring

/-- Single backward difference of `ζ ↦ mFourier ζ z` along coordinate `j`. -/
theorem bwdDiff1_mFourier (j : Fin n) (z : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    bwdDiff1 j (fun ζ ↦ mFourier ζ z) ξ = (1 - fourier (-1) (z j)) * mFourier ξ z := by
  rw [bwdDiff1_apply, sub_eq_add_neg (a := ξ), mFourier_add, mFourier_neg_latticeBasisVec]
  ring

/-- **Multi-index forward difference of a torus character**:
`Δ_ξ^α (ζ ↦ mFourier ζ z) ξ = (∏ j, (fourier 1 (z j) - 1)^(α j)) * mFourier ξ z`. -/
theorem fwdDiff_mFourier (α : Fin n → ℕ) (z : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    fwdDiff α (fun ζ ↦ mFourier ζ z) ξ =
      (∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j)) * mFourier ξ z := by
  have hiter : ∀ (j : Fin n) (k : ℕ) (c : ℂ),
      (fwdDiff1 j)^[k] (fun ζ ↦ c * mFourier ζ z) =
        fun ζ ↦ (c * (fourier 1 (z j) - 1) ^ k) * mFourier ζ z := by
    intro j k c
    induction k generalizing c with
    | zero => funext ζ; simp
    | succ k ih =>
      funext ζ
      have h1 : fwdDiff1 j (fun η ↦ c * mFourier η z) =
          fun η ↦ (c * (fourier 1 (z j) - 1)) * mFourier η z := by
        funext η
        have h := fwdDiff1_mFourier j z η
        rw [fwdDiff1_apply] at h ⊢
        calc c * mFourier (η + latticeBasisVec j) z - c * mFourier η z
            = c * (mFourier (η + latticeBasisVec j) z - mFourier η z) := by ring
          _ = c * ((fourier 1 (z j) - 1) * mFourier η z) := by rw [h]
          _ = (c * (fourier 1 (z j) - 1)) * mFourier η z := by ring
      rw [Function.iterate_succ_apply, h1, ih]
      ring
  have hlist : ∀ (l : List (Fin n)) (ζ : Fin n → ℤ),
      l.foldr (fun j acc ↦ (fwdDiff1 j)^[α j] acc) (fun η ↦ mFourier η z) ζ =
        (l.map fun j ↦ (fourier 1 (z j) - 1) ^ (α j)).prod * mFourier ζ z := by
    intro l
    induction l with
    | nil => intro ζ; simp
    | cons j l ih =>
      intro ζ
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, funext ih]
      have h := congrFun (hiter j (α j) (l.map fun i ↦ (fourier 1 (z i) - 1) ^ (α i)).prod) ζ
      rw [h]
      ring
  have hprod : ((List.finRange n).map fun j ↦ (fourier 1 (z j) - 1) ^ (α j)).prod =
      ∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j) := by
    rw [Fin.prod_univ_def]
  rw [fwdDiff_def, hlist (List.finRange n) ξ, hprod]

/-- **Multi-index opposite-sign forward difference of a torus character**:
`negFwdDiff α (ζ ↦ mFourier ζ z) ξ = (-1)^(|α|) * (∏ j, (fourier 1 (z j) - 1)^(α j)) *
mFourier ξ z`. -/
theorem negFwdDiff_mFourier (α : Fin n → ℕ) (z : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    negFwdDiff α (fun ζ ↦ mFourier ζ z) ξ =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) *
        (∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j)) * mFourier ξ z := by
  rw [negFwdDiff_eq_neg_one_pow_smul_fwdDiff, fwdDiff_mFourier, zsmul_eq_mul]
  push_cast; ring

/-- **Multi-index backward difference of a torus character**:
`bwdDiff α (ζ ↦ mFourier ζ z) ξ = (∏ j, (1 - fourier (-1) (z j))^(α j)) * mFourier ξ z`. -/
theorem bwdDiff_mFourier (α : Fin n → ℕ) (z : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    bwdDiff α (fun ζ ↦ mFourier ζ z) ξ =
      (∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j)) * mFourier ξ z := by
  have hiter : ∀ (j : Fin n) (k : ℕ) (c : ℂ),
      (bwdDiff1 j)^[k] (fun ζ ↦ c * mFourier ζ z) =
        fun ζ ↦ (c * (1 - fourier (-1) (z j)) ^ k) * mFourier ζ z := by
    intro j k c
    induction k generalizing c with
    | zero => funext ζ; simp
    | succ k ih =>
      funext ζ
      have h1 : bwdDiff1 j (fun η ↦ c * mFourier η z) =
          fun η ↦ (c * (1 - fourier (-1) (z j))) * mFourier η z := by
        funext η
        have h := bwdDiff1_mFourier j z η
        rw [bwdDiff1_apply] at h ⊢
        calc c * mFourier η z - c * mFourier (η - latticeBasisVec j) z
            = c * (mFourier η z - mFourier (η - latticeBasisVec j) z) := by ring
          _ = c * ((1 - fourier (-1) (z j)) * mFourier η z) := by rw [h]
          _ = (c * (1 - fourier (-1) (z j))) * mFourier η z := by ring
      rw [Function.iterate_succ_apply, h1, ih]
      ring
  have hlist : ∀ (l : List (Fin n)) (ζ : Fin n → ℤ),
      l.foldr (fun j acc ↦ (bwdDiff1 j)^[α j] acc) (fun η ↦ mFourier η z) ζ =
        (l.map fun j ↦ (1 - fourier (-1) (z j)) ^ (α j)).prod * mFourier ζ z := by
    intro l
    induction l with
    | nil => intro ζ; simp
    | cons j l ih =>
      intro ζ
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, funext ih]
      have h := congrFun (hiter j (α j) (l.map fun i ↦ (1 - fourier (-1) (z i)) ^ (α i)).prod) ζ
      rw [h]
      ring
  have hprod : ((List.finRange n).map fun j ↦ (1 - fourier (-1) (z j)) ^ (α j)).prod =
      ∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j) := by
    rw [Fin.prod_univ_def]
  rw [bwdDiff_def, hlist (List.finRange n) ξ, hprod]

/-- On `UnitAddCircle = ℝ / ℤ`, `fourier 1 t = 1` if and only if `t = 0`. -/
theorem fourier_one_eq_one_iff {t : UnitAddCircle} :
    fourier 1 t = 1 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  induction t using QuotientAddGroup.induction_on with | H x => ?_
  rw [fourier_coe_apply] at h
  have hexp : (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (x : ℂ) / (1 : ℝ)) =
      (x : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hkx : x = k := by
    have hmul : ((x : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi * Complex.I) =
        ((k : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi * Complex.I) := by rw [hk]
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [mul_div_cancel_right₀ _ hne, mul_div_cancel_right₀ _ hne] at hmul
    exact Complex.ofReal_injective (by simpa using hmul)
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp [hkx]⟩

theorem fourier_one_sub_one_ne_zero {t : UnitAddCircle} (ht : t ≠ 0) :
    fourier 1 t - 1 ≠ 0 :=
  sub_ne_zero.2 (mt fourier_one_eq_one_iff.1 ht)

theorem one_sub_fourier_neg_one_ne_zero {t : UnitAddCircle} (ht : t ≠ 0) :
    1 - fourier (-1) t ≠ 0 := by
  intro h
  have h1 : fourier (-1) t = 1 := (sub_eq_zero.1 h).symm
  have hmul : fourier 1 t * fourier (-1) t = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  rw [h1, mul_one] at hmul
  exact ht (fourier_one_eq_one_iff.1 hmul)

/-- Nonvanishing of the chordal product `∏ j, (fourier 1 (z j) - 1)^(α j)` away from coordinate
hyperplanes where `α j > 0`. -/
theorem prod_fourier_one_sub_one_ne_zero {α : Fin n → ℕ} {z : UnitAddTorus (Fin n)}
    (hz : ∀ j : Fin n, 0 < α j → z j ≠ 0) :
    (∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (α j) with h0 | hpos
  · simp [h0]
  · exact pow_ne_zero _ (fourier_one_sub_one_ne_zero (hz j hpos))

theorem prod_one_sub_fourier_neg_one_ne_zero {α : Fin n → ℕ} {z : UnitAddTorus (Fin n)}
    (hz : ∀ j : Fin n, 0 < α j → z j ≠ 0) :
    (∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (α j) with h0 | hpos
  · simp [h0]
  · exact pow_ne_zero _ (one_sub_fourier_neg_one_ne_zero (hz j hpos))

/-- Oscillatory character identity via `negFwdDiff`: when `z j ≠ 0` for all `j` with `0 < α j`,
`∑' ξ, mFourier ξ z * b ξ = (-1)^(|α|) * (∏ j, (fourier 1 (z j) - 1)^(α j))⁻¹ *
∑' ξ, negFwdDiff α (ζ ↦ mFourier ζ z) ξ * b ξ`. -/
theorem tsum_mFourier_mul_eq_inv_prod_mul_tsum_negFwdDiff {b : (Fin n → ℤ) → ℂ}
    (α : Fin n → ℕ) {z : UnitAddTorus (Fin n)} (hz : ∀ j : Fin n, 0 < α j → z j ≠ 0) :
    (∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ) =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) *
        (∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j))⁻¹ *
        ∑' ξ : Fin n → ℤ, negFwdDiff α (fun ζ ↦ mFourier ζ z) ξ * b ξ := by
  have hne := prod_fourier_one_sub_one_ne_zero hz
  have hterm : (fun ξ : Fin n → ℤ ↦ negFwdDiff α (fun ζ ↦ mFourier ζ z) ξ * b ξ) =
      fun ξ ↦ ((-1 : ℂ) ^ (∑ j : Fin n, α j) * ∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j)) *
        (mFourier ξ z * b ξ) := by
    funext ξ
    rw [negFwdDiff_mFourier]
    ring
  rw [hterm, tsum_mul_left]
  have hsign : (-1 : ℂ) ^ (∑ j : Fin n, α j) * (-1 : ℂ) ^ (∑ j : Fin n, α j) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ)
      = ((-1 : ℂ) ^ (∑ j : Fin n, α j) * (-1 : ℂ) ^ (∑ j : Fin n, α j)) *
          ((∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j))⁻¹ *
            ∏ j : Fin n, (fourier 1 (z j) - 1) ^ (α j)) *
          ∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ := by
        rw [hsign, inv_mul_cancel₀ hne, one_mul, one_mul]
    _ = _ := by ring

/-- **Oscillatory summation-by-parts division identity**: if `∑ ξ, ‖b ξ‖ < ∞` and `z j ≠ 0` for
every coordinate `j` with `0 < α j`, then
`∑' ξ, mFourier ξ z * b ξ = (-1)^(|α|) * (∏ j, (1 - fourier (-1) (z j))^(α j))⁻¹ *
∑' ξ, mFourier ξ z * fwdDiff α b ξ`. -/
theorem tsum_mFourier_mul_eq_inv_prod_mul_tsum_fwdDiff {b : (Fin n → ℤ) → ℂ}
    (hb : Summable fun ξ : Fin n → ℤ ↦ ‖b ξ‖) (α : Fin n → ℕ)
    {z : UnitAddTorus (Fin n)} (hz : ∀ j : Fin n, 0 < α j → z j ≠ 0) :
    (∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ) =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) *
        (∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j))⁻¹ *
        ∑' ξ : Fin n → ℤ, mFourier ξ z * fwdDiff α b ξ := by
  have hne := prod_one_sub_fourier_neg_one_ne_zero hz
  have hsum_box : ∀ γ ∈ multiIndexBox α,
      Summable fun ξ : Fin n → ℤ ↦
        ‖mFourier ξ z‖ * ‖b (ξ + fun i ↦ (γ i : ℤ))‖ := by
    intro γ _
    simp only [norm_mFourier_apply, one_mul]
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.addRight fun i ↦ (γ i : ℤ)
    exact e.summable_iff.2 hb
  have hsbp := tsum_mul_fwdDiff_eq_neg_one_pow_mul_tsum_bwdDiff
    (φ := fun ζ ↦ mFourier ζ z) (ψ := b) α hsum_box
  have hbwd : (∑' ξ : Fin n → ℤ, bwdDiff α (fun ζ ↦ mFourier ζ z) ξ * b ξ) =
      (∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j)) *
        ∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ := by
    have hfun : (fun ξ : Fin n → ℤ ↦ bwdDiff α (fun ζ ↦ mFourier ζ z) ξ * b ξ) =
        fun ξ ↦ (∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j)) * (mFourier ξ z * b ξ) := by
      funext ξ; rw [bwdDiff_mFourier]; ring
    rw [hfun, tsum_mul_left]
  rw [hsbp, hbwd]
  have hsign : (-1 : ℂ) ^ (∑ j : Fin n, α j) * (-1 : ℂ) ^ (∑ j : Fin n, α j) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ)
      = ((-1 : ℂ) ^ (∑ j : Fin n, α j) * (-1 : ℂ) ^ (∑ j : Fin n, α j)) *
          ((∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j))⁻¹ *
            ∏ j : Fin n, (1 - fourier (-1) (z j)) ^ (α j)) *
          ∑' ξ : Fin n → ℤ, mFourier ξ z * b ξ := by
        rw [hsign, inv_mul_cancel₀ hne, one_mul, one_mul]
    _ = _ := by ring

end CharacterDifferences

/-! ### 4. Commutation, Symbol Algebra, Bessel-Potential Symbols, and Smooth Convergence -/

section SymbolCalculus

variable {n : ℕ}

private theorem fun_fwdDiff_eq_sum {n : ℕ} (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (α : Fin n → ℕ) (ξ : Fin n → ℤ) :
    (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) =
      ∑ γ ∈ multiIndexBox α,
        (((-1 : ℤ) ^ (∑ i : Fin n, (α i - γ i)) * (multiIndexChoose α γ : ℤ) : ℤ) : ℂ) •
          fun y ↦ a y (ξ + fun i ↦ (γ i : ℤ)) := by
  funext y
  rw [fwdDiff_eq_sum_multiIndexBox, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp [zsmul_eq_mul]

/-- Smoothness of `y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ` when each slice `y ↦ a y ζ` is smooth. -/
theorem fwdDiff_mem_smoothFunctions {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : ∀ ζ : Fin n → ℤ, (fun y ↦ a y ζ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (α : Fin n → ℕ) (ξ : Fin n → ℤ) :
    (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  rw [fun_fwdDiff_eq_sum]
  exact Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ (ha _)

/-- **Commutation of lattice differences and torus spatial partial derivatives**:
`Δ_ξ^α (∂_x^β a)(x, ξ) = ∂_x^β (Δ_ξ^α a)(x, ξ)` whenever every frequency slice `a(·, ζ)` is
smooth on `UnitAddTorus (Fin n)`. -/
theorem fwdDiff_torusPartialDeriv_comm {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : ∀ ζ : Fin n → ℤ, (fun y ↦ a y ζ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (α β : Fin n → ℕ) (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    fwdDiff α (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x) ξ =
      torusPartialDeriv β (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) x := by
  have hfun := fun_fwdDiff_eq_sum a α ξ
  have hsum_deriv : ∀ (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → UnitAddTorus (Fin n) → ℂ),
      (∀ γ ∈ s, f γ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) →
      torusPartialDeriv β (∑ γ ∈ s, f γ) = ∑ γ ∈ s, torusPartialDeriv β (f γ) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : torusPartialDeriv β (0 : UnitAddTorus (Fin n) → ℂ) = 0 := by
        have hz : (0 : UnitAddTorus (Fin n) → ℂ) = (0 : ℂ) • (0 : UnitAddTorus (Fin n) → ℂ) := by
          ext; simp
        conv_lhs => rw [hz]
        rw [torusPartialDeriv_smul (Submodule.zero_mem _) 0 β, zero_smul]
      simp [h0]
    | insert γ₀ s hnot ih =>
      rw [Finset.sum_insert hnot, Finset.sum_insert hnot,
        torusPartialDeriv_add (hf γ₀ (Finset.mem_insert_self ..))
          (Submodule.sum_mem _ fun γ hγ ↦ hf γ (Finset.mem_insert_of_mem hγ)) β,
        ih (fun γ hγ ↦ hf γ (Finset.mem_insert_of_mem hγ))]
  rw [hfun, hsum_deriv (multiIndexBox α) _
    (fun γ _ ↦ Submodule.smul_mem _ _ (ha _)), Finset.sum_apply, fwdDiff_eq_sum_multiIndexBox]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [torusPartialDeriv_smul (ha _) _ β]
  simp [zsmul_eq_mul]

/-- Toroidal symbols of fixed `(m, ρ, δ)` are closed under addition. -/
theorem IsToroidalSymbol.add {m ρ δ : ℝ}
    {a b : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : IsToroidalSymbol m ρ δ a) (hb : IsToroidalSymbol m ρ δ b) :
    IsToroidalSymbol m ρ δ (fun x ξ ↦ a x ξ + b x ξ) := by
  refine ⟨fun ξ ↦ (ha.1 ξ).add (hb.1 ξ), fun α β ↦ ?_⟩
  obtain ⟨Ca, hCa_pos, hCa⟩ := ha.2 α β
  obtain ⟨Cb, hCb_pos, hCb⟩ := hb.2 α β
  refine ⟨Ca + Cb, add_pos hCa_pos hCb_pos, fun x ξ ↦ ?_⟩
  have hderiv : (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ + b y ζ) x) =
      (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x) +
        fun ζ ↦ torusPartialDeriv β (fun y ↦ b y ζ) x := by
    funext ζ
    exact congrFun (torusPartialDeriv_add (ha.mem_smoothFunctions ζ)
      (hb.mem_smoothFunctions ζ) β) x
  rw [hderiv, fwdDiff_add, Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (hCa x ξ) (hCb x ξ)).trans_eq (by ring))

/-- Toroidal symbols of fixed `(m, ρ, δ)` are closed under complex scalar multiplication. -/
theorem IsToroidalSymbol.smul {m ρ δ : ℝ} (c : ℂ)
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a) :
    IsToroidalSymbol m ρ δ (fun x ξ ↦ c * a x ξ) := by
  refine ⟨fun ξ ↦ (ha.1 ξ).const_smul c, fun α β ↦ ?_⟩
  obtain ⟨Ca, hCa_pos, hCa⟩ := ha.2 α β
  refine ⟨(‖c‖ + 1) * Ca, mul_pos (by positivity) hCa_pos, fun x ξ ↦ ?_⟩
  have hderiv : (fun ζ ↦ torusPartialDeriv β (fun y ↦ c * a y ζ) x) =
      c • fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x := by
    funext ζ
    exact congrFun (torusPartialDeriv_smul (ha.mem_smoothFunctions ζ) c β) x
  rw [hderiv, fwdDiff_smul, Pi.smul_apply, norm_smul]
  calc ‖c‖ * ‖fwdDiff α (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x) ξ‖
      ≤ ‖c‖ * (Ca * japaneseBracket ξ ^
          (m - ρ * ∑ i : Fin n, (α i : ℝ) + δ * ∑ i : Fin n, (β i : ℝ))) :=
        mul_le_mul_of_nonneg_left (hCa x ξ) (norm_nonneg c)
    _ ≤ (‖c‖ + 1) * Ca * japaneseBracket ξ ^
          (m - ρ * ∑ i : Fin n, (α i : ℝ) + δ * ∑ i : Fin n, (β i : ℝ)) := by
        have hpos := japaneseBracket_rpow_pos ξ
          (m - ρ * ∑ i : Fin n, (α i : ℝ) + δ * ∑ i : Fin n, (β i : ℝ))
        nlinarith [norm_nonneg c]

/-- Canonical embedding of the integer frequency lattice `Fin n → ℤ` into
`EuclideanSpace ℝ (Fin n)`. -/
def latticeToEuclidean (ξ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (ξ i : ℝ)

theorem latticeToEuclidean_def (ξ : Fin n → ℤ) :
    latticeToEuclidean ξ = WithLp.toLp 2 fun i : Fin n ↦ (ξ i : ℝ) := by rfl

private theorem norm_sq_latticeToEuclidean (ξ : Fin n → ℤ) :
    ‖latticeToEuclidean ξ‖ ^ 2 = ∑ i : Fin n, ((ξ i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [latticeToEuclidean, Real.norm_eq_abs, sq_abs]

theorem japaneseBracket_rpow_eq_latticeToEuclidean (ξ : Fin n → ℤ) (s : ℝ) :
    japaneseBracket ξ ^ s = (1 + ‖latticeToEuclidean ξ‖ ^ 2) ^ (s / 2) := by
  rw [japaneseBracket_def, ← norm_sq_latticeToEuclidean, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- Iterated mean-value bound for multi-index lattice differences of a smooth Euclidean profile
satisfying Kohn–Nirenberg derivative estimates. -/
private theorem exists_fwdDiff_restrict_le {b : EuclideanSpace ℝ (Fin n) → ℂ}
    (hb : ContDiff ℝ ∞ b) {m : ℝ}
    (hderiv : ∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k b η‖ ≤ B * (1 + ‖η‖ ^ 2) ^ ((m - k) / 2))
    (α : Fin n → ℕ) :
    ∃ C > 0, ∀ ξ : Fin n → ℤ,
      ‖fwdDiff α (fun ζ ↦ b (latticeToEuclidean ζ)) ξ‖ ≤
        C * japaneseBracket ξ ^ (m - ∑ i : Fin n, (α i : ℝ)) := by
  let stepE (j : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun η ↦ g (η + EuclideanSpace.single j 1) - g η
  have hstep_preserve : ∀ (j : Fin n) {g : EuclideanSpace ℝ (Fin n) → ℂ} {s : ℝ},
      ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ k g η‖ ≤ B * (1 + ‖η‖ ^ 2) ^ ((s - k) / 2)) →
      ContDiff ℝ ∞ (stepE j g) ∧
        ∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ k (stepE j g) η‖ ≤ B * (1 + ‖η‖ ^ 2) ^ ((s - 1 - k) / 2) := by
    intro j g s hg hgb
    have hg_step : ContDiff ℝ ∞ (stepE j g) :=
      (hg.comp (contDiff_id.add contDiff_const)).sub hg
    refine ⟨hg_step, fun k ↦ ?_⟩
    obtain ⟨B₁, hB₁⟩ := hgb (k + 1)
    set B := max B₁ 0
    have hB0 : 0 ≤ B := le_max_right B₁ 0
    refine ⟨B * 2 ^ |s - k - 1|, fun η ↦ ?_⟩
    have hiter_sub : ∀ x : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ k (stepE j g) x =
          iteratedFDeriv ℝ k g (x + EuclideanSpace.single j 1) - iteratedFDeriv ℝ k g x := by
      intro x
      have hsh : iteratedFDeriv ℝ k (fun y ↦ g (y + EuclideanSpace.single j 1)) x =
          iteratedFDeriv ℝ k g (x + EuclideanSpace.single j 1) :=
        congrFun (iteratedFDeriv_comp_add_right' k (EuclideanSpace.single j 1)) x
      have hfun_eq : stepE j g = (fun y ↦ g (y + EuclideanSpace.single j 1)) - g := rfl
      have hcd1 : ContDiffAt ℝ k (fun y ↦ g (y + EuclideanSpace.single j 1)) x :=
        ((hg.comp (contDiff_id.add contDiff_const)).of_le (mod_cast le_top)).contDiffAt
      have hcd2 : ContDiffAt ℝ k g x := (hg.of_le (mod_cast le_top)).contDiffAt
      rw [hfun_eq, iteratedFDeriv_sub_apply hcd1 hcd2, hsh]
    rw [hiter_sub]
    set ψ : ℝ → (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℂ) :=
      fun t ↦ iteratedFDeriv ℝ k g (η + t • EuclideanSpace.single j 1)
    have hdiff_k : Differentiable ℝ (iteratedFDeriv ℝ k g) :=
      hg.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top k)
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ
          (fderiv ℝ (iteratedFDeriv ℝ k g) (η + t • EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1)) (Set.Icc 0 1) t := by
      intro t _
      have haff : HasDerivAt (fun r : ℝ ↦ η + r • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add η
      have hg_at := (hdiff_k (η + t • EuclideanSpace.single j 1)).hasFDerivAt
      exact (hg_at.comp_hasDerivAt t haff).hasDerivWithinAt
    have hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (iteratedFDeriv ℝ k g) (η + t • EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1)‖ ≤
          (B * 2 ^ |s - k - 1|) * (1 + ‖η‖ ^ 2) ^ ((s - 1 - k) / 2) := by
      intro t ht
      have ht_norm : ‖(η + t • EuclideanSpace.single j 1) - η‖ ≤ 1 := by
        rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg ht.1]
        exact ht.2
      have hpeetre := TauCeti.one_add_norm_sq_rpow_le_of_norm_sub_le_one ht_norm (s - k - 1)
      have hfderiv_le :
          ‖fderiv ℝ (iteratedFDeriv ℝ k g) (η + t • EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1)‖ ≤
            ‖iteratedFDeriv ℝ (k + 1) g (η + t • EuclideanSpace.single j 1)‖ := by
        calc ‖fderiv ℝ (iteratedFDeriv ℝ k g) (η + t • EuclideanSpace.single j 1)
                (EuclideanSpace.single j 1)‖
            ≤ ‖fderiv ℝ (iteratedFDeriv ℝ k g) (η + t • EuclideanSpace.single j 1)‖ *
                ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ (k + 1) g (η + t • EuclideanSpace.single j 1)‖ := by
              rw [PiLp.norm_single, norm_one, mul_one, norm_fderiv_iteratedFDeriv]
      have hexp1 : (s - ↑(k + 1)) / 2 = (s - k - 1) / 2 := by push_cast; ring
      have hexp2 : (s - k - 1) / 2 = (s - 1 - k) / 2 := by ring
      calc ‖fderiv ℝ (iteratedFDeriv ℝ k g) (η + t • EuclideanSpace.single j 1)
              (EuclideanSpace.single j 1)‖
          ≤ ‖iteratedFDeriv ℝ (k + 1) g (η + t • EuclideanSpace.single j 1)‖ := hfderiv_le
        _ ≤ B₁ * (1 + ‖η + t • EuclideanSpace.single j 1‖ ^ 2) ^ ((s - ↑(k + 1)) / 2) :=
            hB₁ _
        _ ≤ B * (1 + ‖η + t • EuclideanSpace.single j 1‖ ^ 2) ^ ((s - k - 1) / 2) := by
            rw [hexp1]
            exact mul_le_mul_of_nonneg_right (le_max_left B₁ 0) (by positivity)
        _ ≤ B * (2 ^ |s - k - 1| * (1 + ‖η‖ ^ 2) ^ ((s - k - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hpeetre hB0
        _ = (B * 2 ^ |s - k - 1|) * (1 + ‖η‖ ^ 2) ^ ((s - 1 - k) / 2) := by
            rw [hexp2]; ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff hbnd (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    simpa [ψ] using hmvt
  have hiter_step : ∀ (j : Fin n) (r : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℂ} {s : ℝ},
      ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ k g η‖ ≤ B * (1 + ‖η‖ ^ 2) ^ ((s - k) / 2)) →
      ContDiff ℝ ∞ ((stepE j)^[r] g) ∧
        (∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ k ((stepE j)^[r] g) η‖ ≤ B * (1 + ‖η‖ ^ 2) ^ ((s - r - k) / 2)) ∧
        ∀ ξ : Fin n → ℤ,
          (fwdDiff1 j)^[r] (fun ζ ↦ g (latticeToEuclidean ζ)) ξ =
            ((stepE j)^[r] g) (latticeToEuclidean ξ) := by
    intro j r
    induction r with
    | zero =>
      intro g s hg hgb
      exact ⟨hg, fun k ↦ by simpa using hgb k, fun _ ↦ rfl⟩
    | succ r ih =>
      intro g s hg hgb
      obtain ⟨hg1, hgb1⟩ := hstep_preserve j hg hgb
      obtain ⟨hgr, hgbr, heqr⟩ := ih hg1 hgb1
      refine ⟨hgr, fun k ↦ ?_, fun ξ ↦ ?_⟩
      · obtain ⟨B, hB⟩ := hgbr k
        refine ⟨B, fun η ↦ (hB η).trans_eq ?_⟩
        congr 2; push_cast; ring
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have h1 : fwdDiff1 j (fun ζ ↦ g (latticeToEuclidean ζ)) =
            fun ζ ↦ stepE j g (latticeToEuclidean ζ) := by
          funext ζ
          have hvec : latticeToEuclidean (ζ + latticeBasisVec j) =
              latticeToEuclidean ζ + EuclideanSpace.single j 1 := by
            ext i
            by_cases hij : i = j
            · subst hij
              rw [latticeToEuclidean_def, latticeToEuclidean_def]
              simp
            · rw [latticeToEuclidean_def, latticeToEuclidean_def]
              simp [EuclideanSpace.single, hij]
          simp [fwdDiff1_apply, stepE, hvec]
        rw [h1, heqr ξ]
  have hlist : ∀ (l : List (Fin n)),
      let g_l := l.foldr (fun i acc ↦ (stepE i)^[α i] acc) b
      ContDiff ℝ ∞ g_l ∧
        (∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ k g_l η‖ ≤
            B * (1 + ‖η‖ ^ 2) ^ ((m - ((l.map α).sum : ℝ) - k) / 2)) ∧
        ∀ ξ : Fin n → ℤ,
          l.foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) (fun ζ ↦ b (latticeToEuclidean ζ)) ξ =
            g_l (latticeToEuclidean ξ) := by
    intro l
    induction l with
    | nil =>
      exact ⟨hb, fun k ↦ by simpa using hderiv k, fun _ ↦ rfl⟩
    | cons i l ih =>
      obtain ⟨hgl, hgbl, heql⟩ := ih
      obtain ⟨hgi, hgbi, heqi⟩ := hiter_step i (α i) hgl hgbl
      refine ⟨hgi, fun k ↦ ?_, fun ξ ↦ ?_⟩
      · obtain ⟨B, hB⟩ := hgbi k
        refine ⟨B, fun η ↦ (hB η).trans_eq ?_⟩
        congr 2; simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring
      · simp only [List.foldr_cons, funext heql]
        exact heqi ξ
  obtain ⟨_, hgb_all, heq_all⟩ := hlist (List.finRange n)
  obtain ⟨B₀, hB₀⟩ := hgb_all 0
  have hsum_eq : (((List.finRange n).map α).sum : ℝ) = ∑ i : Fin n, (α i : ℝ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_def]
  refine ⟨max B₀ 0 + 1, by positivity, fun ξ ↦ ?_⟩
  rw [fwdDiff_def, heq_all ξ, japaneseBracket_rpow_eq_latticeToEuclidean]
  have h0 := hB₀ (latticeToEuclidean ξ)
  rw [norm_iteratedFDeriv_zero, hsum_eq, Nat.cast_zero, sub_zero] at h0
  calc ‖(List.finRange n).foldr (fun i acc ↦ (stepE i)^[α i] acc) b (latticeToEuclidean ξ)‖
      ≤ B₀ * (1 + ‖latticeToEuclidean ξ‖ ^ 2) ^ ((m - ∑ i : Fin n, (α i : ℝ)) / 2) := h0
    _ ≤ (max B₀ 0 + 1) * (1 + ‖latticeToEuclidean ξ‖ ^ 2) ^ ((m - ∑ i : Fin n, (α i : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left B₀ 0]) (by positivity)

/-- **Restriction of a Euclidean Kohn–Nirenberg frequency symbol to the torus**: if
`b : EuclideanSpace ℝ (Fin n) → ℂ` is smooth and satisfies
`‖iteratedFDeriv ℝ k b η‖ ≤ B_k (1 + ‖η‖^2)^((m - k)/2)` for every `k : ℕ`, then the spatially
constant amplitude `(x, ξ) ↦ b(ξ)` belongs to `IsToroidalSymbol m 1 0`. -/
theorem isToroidalSymbol_of_euclideanFrequency {b : EuclideanSpace ℝ (Fin n) → ℂ}
    (hb : ContDiff ℝ ∞ b) {m : ℝ}
    (hderiv : ∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k b η‖ ≤ B * (1 + ‖η‖ ^ 2) ^ ((m - k) / 2)) :
    IsToroidalSymbol m 1 0 (fun _x : UnitAddTorus (Fin n) ↦ fun ξ ↦ b (latticeToEuclidean ξ)) := by
  refine ⟨fun _ξ ↦ contDiff_const, fun α β ↦ ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    obtain ⟨C, hCpos, hC⟩ := exists_fwdDiff_restrict_le hb hderiv α
    refine ⟨C, hCpos, fun x ξ ↦ ?_⟩
    simpa using hC ξ
  · refine ⟨1, zero_lt_one, fun x ξ ↦ ?_⟩
    have hne : ∃ j : Fin n, β j ≠ 0 := by
      by_contra h
      push Not at h
      exact hβ (funext h)
    obtain ⟨j, hj⟩ := hne
    have hconst_zero : ∀ c : ℂ, torusPartialDeriv β (fun _ : UnitAddTorus (Fin n) ↦ c) = 0 := by
      intro c
      refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
        (torusPartialDeriv_mem_smoothFunctions
          (TauCeti.UnitAddTorus.mem_smoothFunctions.2 contDiff_const) β)
        (Submodule.zero_mem _) fun η ↦ ?_
      have hzero_mc : mFourierCoeff (0 : UnitAddTorus (Fin n) → ℂ) η = 0 := by
        simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      rw [hzero_mc, mFourierCoeff_torusPartialDeriv
        (TauCeti.UnitAddTorus.mem_smoothFunctions.2 contDiff_const) β η]
      by_cases hη : η = 0
      · subst hη
        have hp0 : (∏ i : Fin n, (2 * (Real.pi : ℂ) * Complex.I * ((0 : Fin n → ℤ) i)) ^ β i) =
            0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
        rw [hp0, zero_mul]
      · have hmc0 : mFourierCoeff (fun _ : UnitAddTorus (Fin n) ↦ c) η = 0 := by
          have hc_eq : (fun _ : UnitAddTorus (Fin n) ↦ c) = c • ⇑(mFourier (0 : Fin n → ℤ)) := by
            ext y; simp [mFourier_zero]
          rw [hc_eq, mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
          simp [Ne.symm hη]
        rw [hmc0, mul_zero]
    have hfn0 : (fun ζ : Fin n → ℤ ↦ torusPartialDeriv β
        (fun _y : UnitAddTorus (Fin n) ↦ b (latticeToEuclidean ζ)) x) = 0 := by
      funext ζ; rw [hconst_zero]; rfl
    rw [hfn0, fwdDiff_zero_fun, Pi.zero_apply, norm_zero, one_mul]
    exact (japaneseBracket_rpow_pos ξ _).le

/-- **Discrete Bessel-potential toroidal symbol**: for every `m : ℝ`, the frequency weight
`(x, ξ) ↦ (japaneseBracket ξ ^ m : ℂ)` belongs to `IsToroidalSymbol m 1 0`. -/
theorem isToroidalSymbol_japaneseBracket_rpow (n : ℕ) (m : ℝ) :
    IsToroidalSymbol m 1 0
      (fun (_x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) ↦ ((japaneseBracket ξ ^ m : ℝ) : ℂ)) := by
  set bR : EuclideanSpace ℝ (Fin n) → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (m / 2)
  have hbR : ContDiff ℝ ∞ bR :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun η ↦ by positivity
  have hbC : ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin n) ↦ (bR η : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hbR
  have hderiv : ∀ k : ℕ, ∃ B : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun η : EuclideanSpace ℝ (Fin n) ↦ (bR η : ℂ)) η‖ ≤
        B * (1 + ‖η‖ ^ 2) ^ ((m - k) / 2) := fun k ↦
    TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le
      (E := EuclideanSpace ℝ (Fin n)) m k
  have hsym := isToroidalSymbol_of_euclideanFrequency hbC hderiv
  have heq : (fun (_x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) ↦ ((japaneseBracket ξ ^ m : ℝ) : ℂ)) =
      fun _x ξ ↦ (bR (latticeToEuclidean ξ) : ℂ) := by
    ext _x ξ
    simp [bR, japaneseBracket_rpow_eq_latticeToEuclidean]
  rwa [heq]

/-- **Rapid Fourier coefficient decay against `japaneseBracket`**: for every smooth function
`f ∈ smoothFunctions (Fin n)` and every `N : ℕ`, there exists `C > 0` such that
`‖mFourierCoeff f ξ‖ ≤ C * japaneseBracket ξ ^ (-(N : ℝ))` for all `ξ : Fin n → ℤ`. -/
theorem exists_norm_mFourierCoeff_le_japaneseBracket_rpow {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (N : ℕ) :
    ∃ C > 0, ∀ ξ : Fin n → ℤ,
      ‖mFourierCoeff f ξ‖ ≤ C * japaneseBracket ξ ^ (-(N : ℝ)) := by
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound hf N
  have hcd : ContDiff ℝ N fun x : Fin n → ℝ ↦ f fun i ↦ (x i : UnitAddCircle) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).of_le (mod_cast le_top)
  set C : ℝ := (n + 1 : ℝ) ^ N * 2 ^ (N + 1) * M + 1
  have hCpos : 0 < C := by
    have hM0 := hM.nonneg
    positivity
  refine ⟨C, hCpos, fun ξ ↦ ?_⟩
  rw [Real.rpow_neg (japaneseBracket_pos ξ).le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) N)]
  have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le hcd hM ξ
  have hjb : japaneseBracket ξ ^ N ≤ (n + 1 : ℝ) ^ N * (1 + ‖ξ‖) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos ξ).le (japaneseBracket_le_mul_one_add_norm ξ) N
  calc ‖mFourierCoeff f ξ‖ * japaneseBracket ξ ^ N
      ≤ ‖mFourierCoeff f ξ‖ * ((n + 1 : ℝ) ^ N * (1 + ‖ξ‖) ^ N) :=
        mul_le_mul_of_nonneg_left hjb (norm_nonneg _)
    _ = (n + 1 : ℝ) ^ N * ((1 + ‖ξ‖) ^ N * ‖mFourierCoeff f ξ‖) := by ring
    _ ≤ (n + 1 : ℝ) ^ N * (2 ^ (N + 1) * M) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ ≤ C := by dsimp [C]; linarith

/-- **Absolute convergence of `periodicFIO` on smooth inputs**: if `a ∈ IsToroidalSymbol m ρ δ`
and `f ∈ smoothFunctions (Fin n)`, then for every phase `φ` and point `x`, the series defining
`periodicFIO φ a f x` is absolutely summable. -/
theorem IsToroidalSymbol.summable_periodicFIO_of_smooth {m ρ δ : ℝ}
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a)
    (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (x : UnitAddTorus (Fin n)) :
    Summable fun ξ : Fin n → ℤ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ * mFourierCoeff f ξ‖ := by
  obtain ⟨Ca, hCa_pos, hCa⟩ := ha.exists_norm_le
  set N : ℕ := Nat.ceil (max m 0) + n + 2
  obtain ⟨Cf, _, hCf⟩ := exists_norm_mFourierCoeff_le_japaneseBracket_rpow hf N
  have hexp_lt : m - (N : ℝ) < -(n : ℝ) := by
    have hle : m ≤ Nat.ceil (max m 0) := (le_max_left m 0).trans (Nat.le_ceil _)
    dsimp [N]
    push_cast
    linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_)
    ((summable_japaneseBracket_rpow hexp_lt).mul_left (Ca * Cf))
  rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul_real, one_mul]
  calc ‖a x ξ‖ * ‖mFourierCoeff f ξ‖
      ≤ (Ca * japaneseBracket ξ ^ m) * (Cf * japaneseBracket ξ ^ (-(N : ℝ))) :=
        mul_le_mul (hCa x ξ) (hCf ξ) (norm_nonneg _)
          (mul_nonneg hCa_pos.le (japaneseBracket_rpow_pos ξ m).le)
    _ = Ca * Cf * (japaneseBracket ξ ^ m * japaneseBracket ξ ^ (-(N : ℝ))) := by ring
    _ = Ca * Cf * japaneseBracket ξ ^ (m - (N : ℝ)) := by
        rw [← Real.rpow_add (japaneseBracket_pos ξ), sub_eq_add_neg]

end SymbolCalculus

/-! ### 5. Spatial Fourier Expansion and Decay of Toroidal Symbols (Lemma 4.2.1) -/

section SpatialFourierDecay

variable {n : ℕ}

/-- Spatial Fourier expansion of a toroidal symbol `a ∈ S^m_{ρ,δ}`: for every `x ∈ 𝕋^n` and
`ξ ∈ ℤ^n`, `HasSum (fun η ↦ mFourierCoeff (a · ξ) η * mFourier η x) (a x ξ)`. -/
theorem IsToroidalSymbol.hasSum_spatial_mFourier {m ρ δ : ℝ}
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a)
    (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    HasSum (fun η : Fin n → ℤ ↦ mFourierCoeff (fun y ↦ a y ξ) η * mFourier η x) (a x ξ) := by
  have hsmooth := ha.mem_smoothFunctions ξ
  have hcont : Continuous (fun y ↦ a y ξ) :=
    TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hsmooth
  have hcd : ContDiff ℝ (n + 1 : ℕ)
      fun z : Fin n → ℝ ↦ a (fun i ↦ (z i : UnitAddCircle)) ξ :=
    (ha.1 ξ).of_le (mod_cast le_top)
  have hsum : Summable fun η : Fin n → ℤ ↦ mFourierCoeff (fun y ↦ a y ξ) η :=
    (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff (d := Fin n) (k := n + 1)
      (by simp) hcd).of_norm
  have hpt := hasSum_mFourier_series_apply_of_summable (f := ⟨fun y ↦ a y ξ, hcont⟩) hsum x
  exact hpt.congr_fun fun η ↦ rfl

/-- Spatial Fourier series identity `a x ξ = ∑' η, mFourier η x * mFourierCoeff (a · ξ) η`. -/
theorem IsToroidalSymbol.spatial_mFourier_expansion {m ρ δ : ℝ}
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a)
    (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ) :
    a x ξ = ∑' η : Fin n → ℤ, mFourier η x * mFourierCoeff (fun y ↦ a y ξ) η := by
  have h := (ha.hasSum_spatial_mFourier x ξ).tsum_eq
  rw [← h]
  exact tsum_congr fun η ↦ mul_comm _ _

/-- Lattice forward differences commute with spatial `mFourierCoeff` on integrable slices. -/
theorem fwdDiff_mFourierCoeff_eq {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : ∀ ζ : Fin n → ℤ, Integrable (fun y ↦ a y ζ) volume)
    (α : Fin n → ℕ) (η ξ : Fin n → ℤ) :
    fwdDiff α (fun ζ ↦ mFourierCoeff (fun y ↦ a y ζ) η) ξ =
      mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η := by
  have hfun := fun_fwdDiff_eq_sum a α ξ
  have hmc_sum : ∀ (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → UnitAddTorus (Fin n) → ℂ),
      (∀ γ ∈ s, Integrable (f γ) volume) →
      (Integrable (∑ γ ∈ s, f γ) volume ∧
        mFourierCoeff (∑ γ ∈ s, f γ) η = ∑ γ ∈ s, mFourierCoeff (f γ) η) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    | insert γ₀ s hnot ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih (fun γ hγ ↦ hf γ (Finset.mem_insert_of_mem hγ))
      have h0_int := hf γ₀ (Finset.mem_insert_self ..)
      rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
      exact ⟨h0_int.add hs_int, by rw [mFourierCoeff_add h0_int hs_int η, hs_eq]⟩
  rw [hfun, (hmc_sum (multiIndexBox α) _
    (fun γ _ ↦ (ha _).smul _)).2, fwdDiff_eq_sum_multiIndexBox]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [mFourierCoeff_smul]
  simp [zsmul_eq_mul]

/-- **Spatial Fourier Decay of Toroidal Symbols** (Ruzhansky–Turunen, Lemma 4.2.1):
if `0 ≤ δ` and `a ∈ S^m_{ρ,δ}(𝕋^n × ℤ^n)`, then for every `r : ℕ` and `α : Fin n → ℕ`, there
exists `C > 0` such that for all `η, ξ : Fin n → ℤ`,
`‖fwdDiff α (fun ζ ↦ mFourierCoeff (a · ζ) η) ξ‖ ≤ C * ⟨η⟩^(-r) * ⟨ξ⟩^(m - ρ |α| + r δ)`. -/
theorem IsToroidalSymbol.exists_fwdDiff_mFourierCoeff_le {m ρ δ : ℝ} (hδ : 0 ≤ δ)
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a)
    (r : ℕ) (α : Fin n → ℕ) :
    ∃ C > 0, ∀ η ξ : Fin n → ℤ,
      ‖fwdDiff α (fun ζ ↦ mFourierCoeff (fun y ↦ a y ζ) η) ξ‖ ≤
        C * japaneseBracket η ^ (-(r : ℝ)) *
          japaneseBracket ξ ^ (m - ρ * (∑ i : Fin n, (α i : ℝ)) + (r : ℝ) * δ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := ha.2 α 0
  choose Ck hCk_pos hCk using fun k : Fin n ↦ ha.2 α (Pi.single k r)
  set C : ℝ := C₀ + (2 * (n + 1 : ℝ)) ^ r * ∑ k : Fin n, Ck k
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg hC₀_pos
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le))
  refine ⟨C, hC_pos, fun η ξ ↦ ?_⟩
  have hint : ∀ ζ : Fin n → ℤ, Integrable (fun y ↦ a y ζ) volume := fun ζ ↦
    TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (ha.mem_smoothFunctions ζ)
  rw [fwdDiff_mFourierCoeff_eq hint α η ξ]
  by_cases hη : η = 0
  · subst hη
    rw [japaneseBracket_zero, Real.one_rpow, mul_one]
    have hpt : ∀ y : UnitAddTorus (Fin n),
        ‖fwdDiff α (fun ζ ↦ a y ζ) ξ‖ ≤
          C₀ * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ)) := fun y ↦ by
      simpa using hC₀ y ξ
    have hmc_le : ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) 0‖ ≤
        C₀ * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ)) :=
      TauCeti.UnitAddTorus.norm_mFourierCoeff_le hpt 0
    have hrδ_nonneg : 0 ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ
    have hC₀_le_C : C₀ ≤ C := by
      have hterm_nn : 0 ≤ (2 * (n + 1 : ℝ)) ^ r * ∑ k : Fin n, Ck k :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le)
      dsimp [C]
      linarith
    calc ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) 0‖
        ≤ C₀ * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ)) := hmc_le
      _ ≤ C₀ * japaneseBracket ξ ^
            (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left
            (japaneseBracket_rpow_mono ξ (by linarith)) hC₀_pos.le
      _ ≤ C * japaneseBracket ξ ^
            (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hC₀_le_C (japaneseBracket_rpow_pos ξ _).le
  · have hne_fin : Nonempty (Fin n) := by
      by_contra hempty
      have _ := not_nonempty_iff.1 hempty
      exact hη (Subsingleton.elim η 0)
    obtain ⟨k, -, hk_sup⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i : Fin n ↦ ‖η i‖₊
    have hηk_norm : ‖η‖ = |(η k : ℝ)| := by
      rw [← coe_nnNorm, Pi.nnNorm_def, hk_sup, coe_nnNorm, Int.norm_eq_abs]
    have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 hη
    have hηk_ge_one : 1 ≤ |(η k : ℝ)| := by
      have hk_nz : η k ≠ 0 := by
        intro h0
        rw [hηk_norm, h0, Int.cast_zero, abs_zero] at hη_pos
        exact lt_irrefl 0 hη_pos
      exact_mod_cast Int.one_le_abs hk_nz
    have hjb_η : japaneseBracket η ≤ 2 * (n + 1 : ℝ) * |(η k : ℝ)| := by
      calc japaneseBracket η
          ≤ (n + 1 : ℝ) * (1 + ‖η‖) := japaneseBracket_le_mul_one_add_norm η
        _ = (n + 1 : ℝ) * (1 + |(η k : ℝ)|) := by rw [hηk_norm]
        _ ≤ 2 * (n + 1 : ℝ) * |(η k : ℝ)| := by nlinarith
    have hg_smooth : (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
      fwdDiff_mem_smoothFunctions ha.mem_smoothFunctions α ξ
    have hcoeff_deriv := mFourierCoeff_torusPartialDeriv hg_smooth (Pi.single k r) η
    have hprod_single :
        (∏ i : Fin n, (2 * (Real.pi : ℂ) * Complex.I * η i) ^ ((Pi.single k r : Fin n → ℕ) i)) =
          (2 * Real.pi * Complex.I * η k) ^ r := by
      rw [Finset.prod_eq_single k
        (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik]) (by simp)]
      simp
    rw [hprod_single] at hcoeff_deriv
    have hsum_single : ∑ i : Fin n, ((Pi.single k r : Fin n → ℕ) i : ℝ) = r := by
      rw [Finset.sum_eq_single k
        (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik]) (by simp)]
      simp
    have hderiv_bound : ∀ y : UnitAddTorus (Fin n),
        ‖torusPartialDeriv (Pi.single k r) (fun y' ↦ fwdDiff α (fun ζ ↦ a y' ζ) ξ) y‖ ≤
          Ck k * japaneseBracket ξ ^
            (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) := fun y ↦ by
      rw [← fwdDiff_torusPartialDeriv_comm ha.mem_smoothFunctions α (Pi.single k r) y ξ]
      have h := hCk k y ξ
      rwa [hsum_single, mul_comm δ (r : ℝ)] at h
    have hmc_deriv_le := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hderiv_bound η
    rw [hcoeff_deriv, norm_mul, norm_pow] at hmc_deriv_le
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I * η k)‖ = 2 * Real.pi * |(η k : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_I,
        Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [h2pi_norm] at hmc_deriv_le
    have hpow_ge : |(η k : ℝ)| ^ r ≤ (2 * Real.pi * |(η k : ℝ)|) ^ r :=
      pow_le_pow_left₀ (abs_nonneg _)
        (by nlinarith [Real.two_le_pi, hηk_ge_one]) r
    have hprod_eta : |(η k : ℝ)| ^ r *
        ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖ ≤
        Ck k * japaneseBracket ξ ^
          (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) :=
      (mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)).trans hmc_deriv_le
    rw [Real.rpow_neg (japaneseBracket_pos η).le, Real.rpow_natCast]
    have hjb_pow : japaneseBracket η ^ r ≤ (2 * (n + 1 : ℝ)) ^ r * |(η k : ℝ)| ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos η).le hjb_η r
    have hjb_pos : 0 < japaneseBracket η ^ r := pow_pos (japaneseBracket_pos η) r
    suffices hgoal :
        ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖ * japaneseBracket η ^ r ≤
          C * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) by
      calc ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖
          = (‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖ * japaneseBracket η ^ r) *
              (japaneseBracket η ^ r)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hjb_pos.ne', mul_one]
        _ ≤ (C * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ)) *
              (japaneseBracket η ^ r)⁻¹ :=
              mul_le_mul_of_nonneg_right hgoal (inv_nonneg.2 hjb_pos.le)
        _ = C * (japaneseBracket η ^ r)⁻¹ *
              japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) := by ring
    have hCk_le_sum : Ck k ≤ ∑ j : Fin n, Ck j :=
      Finset.single_le_sum (fun j _ ↦ (hCk_pos j).le) (Finset.mem_univ k)
    calc ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖ * japaneseBracket η ^ r
        ≤ ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖ *
            ((2 * (n + 1 : ℝ)) ^ r * |(η k : ℝ)| ^ r) :=
          mul_le_mul_of_nonneg_left hjb_pow (norm_nonneg _)
      _ = (2 * (n + 1 : ℝ)) ^ r *
            (|(η k : ℝ)| ^ r * ‖mFourierCoeff (fun y ↦ fwdDiff α (fun ζ ↦ a y ζ) ξ) η‖) := by
          ring
      _ ≤ (2 * (n + 1 : ℝ)) ^ r *
            (Ck k * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hprod_eta (by positivity)
      _ ≤ (2 * (n + 1 : ℝ)) ^ r *
            ((∑ j : Fin n, Ck j) *
              japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCk_le_sum (japaneseBracket_rpow_pos ξ _).le)
            (by positivity)
      _ ≤ C * japaneseBracket ξ ^ (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ) := by
          have hpos_xi := (japaneseBracket_rpow_pos ξ
            (m - ρ * ∑ i : Fin n, (α i : ℝ) + (r : ℝ) * δ)).le
          dsimp [C]
          nlinarith [hC₀_pos]

end SpatialFourierDecay

end PaperLib.UnitAddTorus

end
