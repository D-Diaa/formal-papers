/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-CM Sah Inflation Torsion Descent and Simultaneous Frobenius Product Algebra over DVRs

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems), this
module establishes the pure discrete-valuation-ring linear-algebraic and group-homomorphic core
underlying Kato's non-CM Sah annihilation, inflation-restriction torsion control, and simultaneous
Chebotarev–Kolyvagin Frobenius prime selection (K. Kato, *Astérisque* **295**, 2004, §§13.4–14.2,
K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press, 2000,
Ch. II, §2.2 & Appendix B), establishing Artin–Rees torsion stabilization and simultaneous
fiber-sum nonvanishing:

1. **Universal DVR $2 \times 2$ matrix-family Artin–Rees torsion congruence descent**:
   Proves quantitative Cramer–adjugate congruence descent when two rows of a $2 \times 2$ matrix
   family $\Delta : I \to M_2(\mathcal{O})$ have determinant $u \varpi^{e_{\mathrm{ar}}}$
   (`artin_rees_congruence_of_two_rows`), establishes the universal rank-$0/1/2$
   divisibility exponent (`exists_mulVec_divisibility_exp`) and uniform Artin–Rees
   congruence exponent (`exists_artin_rees_congruence_exp`), and proves sharpness of
   strict positivity $e_{\mathrm{ar}} \ge 1$ on $\mathrm{diag}(\varpi, 1)$
   (`not_artin_rees_zero_of_diag`).
2. **Simultaneous DVR quotient valuation bounds and three-point Frobenius product nonvanishing**:
   Establishes uniformizer-power product non-divisibility (`dvr_pow_mul_not_mem_span`),
   proves that for any two homomorphisms $\psi_1, \psi_2 : \mathrm{Additive}\,H \to+
   \mathcal{O} / (\varpi^M)$ with witness elements $h_1, h_2 \in H$ not killed by
   $\varpi^{M - 1 - a_1}, \varpi^{M - 1 - a_2}$ and $a_1 + a_2 + e_{\mathrm{fs}} < M$, one of the
   three elements $\{h_1, h_2, h_1 h_2\}$ achieves $\overline{\varpi}^{e_{\mathrm{fs}}}
   \psi_1(h) \psi_2(h) \ne 0$ (`exists_triple_frobenius_nonvanish`), and proves exact
   sharpness at $a_1 + a_2 + e_{\mathrm{fs}} = M$ (`frobenius_vanishes_at_threshold`).
3. **Combined DVR inflation theorem and closed $3$-adic and $5$-adic ground witnesses**:
   Proves `artinRees_shift_and_simultaneous_product_ne_zero` and provides a `0`-binder ground
   non-vacuity witness over
   $\mathbb{Z}_3$ and $\mathbb{Z}_5$ (`padicThree_five_sah_witness`).

## Main declarations

* `artin_rees_congruence_of_two_rows`
* `exists_mulVec_divisibility_exp`
* `exists_artin_rees_congruence_exp`
* `not_artin_rees_zero_of_diag`
* `dvr_pow_mul_not_mem_span`
* `exists_triple_frobenius_nonvanish`
* `frobenius_vanishes_at_threshold`
* `artinRees_shift_and_simultaneous_product_ne_zero`
* `padicThree_five_sah_witness`
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.EulerSystems.Kato.SahInflationAlgebra

/-! ### 1. Universal DVR $2 \times 2$ Matrix-Family Divisibility and Artin–Rees Torsion Descent -/

section MatrixArtinReesDescent

/-- **Quantitative Two-Row Cramer–Adjugate Artin–Rees Congruence Descent**: over an integral domain
$O$ with irreducible element $\varpi$, if two rows $(\mathrm{idx}_0, i_0)$ and
$(\mathrm{idx}_1, i_1)$ of $\Delta : I \to M_2(O)$ form a $2 \times 2$ matrix of determinant
$u \varpi^{e_{\mathrm{ar}}}$ ($u \in O^\times$), then every mod-$\varpi^M$ solution of
$\varpi^{M - 1 - d} z \equiv \Delta v_M$ ($d < M$) descends to a mod-$\varpi^{d + 1}$ solution of
$\varpi^{e_{\mathrm{ar}}} z \equiv \Delta v'$. -/
theorem artin_rees_congruence_of_two_rows {O I : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) (Δ : I → Matrix (Fin 2) (Fin 2) O)
    (idx₀ idx₁ : I) (i₀ i₁ : Fin 2) {e_ar : ℕ} {u : Oˣ}
    (hdet : (Matrix.of ![![Δ idx₀ i₀ 0, Δ idx₀ i₀ 1],
      ![Δ idx₁ i₁ 0, Δ idx₁ i₁ 1]]).det = (u : O) * ϖ ^ e_ar)
    {d M : ℕ} (hdM : d < M) (z : I → Fin 2 → O)
    (hsol : ∃ v_M : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
      ϖ ^ (M - 1 - d) * z idx i - Matrix.mulVec (Δ idx) v_M i ∈ Ideal.span {ϖ ^ M}) :
    ∃ v' : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
      ϖ ^ e_ar * z idx i - Matrix.mulVec (Δ idx) v' i ∈ Ideal.span {ϖ ^ (d + 1)} := by
  obtain ⟨v_M, hv_M⟩ := hsol
  let r := M - 1 - d
  have hpow : ϖ ^ M = ϖ ^ r * ϖ ^ (d + 1) := by
    rw [← pow_add, show r + (d + 1) = M by omega]
  obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp (hv_M idx₀ i₀)
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp (hv_M idx₁ i₁)
  let c₀ : O := z idx₀ i₀ - ϖ ^ (d + 1) * q₀
  let c₁ : O := z idx₁ i₁ - ϖ ^ (d + 1) * q₁
  have hc₀ : Matrix.mulVec (Δ idx₀) v_M i₀ = ϖ ^ r * c₀ := by
    dsimp only [c₀]
    change ϖ ^ r * z idx₀ i₀ - Matrix.mulVec (Δ idx₀) v_M i₀ = ϖ ^ M * q₀ at hq₀
    rw [hpow] at hq₀
    linear_combination -hq₀
  have hc₁ : Matrix.mulVec (Δ idx₁) v_M i₁ = ϖ ^ r * c₁ := by
    dsimp only [c₁]
    change ϖ ^ r * z idx₁ i₁ - Matrix.mulVec (Δ idx₁) v_M i₁ = ϖ ^ M * q₁ at hq₁
    rw [hpow] at hq₁
    linear_combination -hq₁
  let A : Matrix (Fin 2) (Fin 2) O :=
    Matrix.of ![![Δ idx₀ i₀ 0, Δ idx₀ i₀ 1], ![Δ idx₁ i₁ 0, Δ idx₁ i₁ 1]]
  let cVec : Fin 2 → O := ![c₀, c₁]
  have hAv : Matrix.mulVec A v_M = (ϖ ^ r) • cVec := funext fun k ↦ by
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · simpa [A, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc₀
    · simpa [A, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc₁
  let v' : Fin 2 → O := (↑u⁻¹ : O) • Matrix.mulVec A.adjugate cVec
  have hv'_eq : (ϖ ^ r) • v' = (ϖ ^ e_ar) • v_M := by
    calc (ϖ ^ r) • v'
        = (↑u⁻¹ : O) • Matrix.mulVec A.adjugate ((ϖ ^ r) • cVec) := by
            rw [Matrix.mulVec_smul, smul_comm]
      _ = (↑u⁻¹ : O) • Matrix.mulVec (A.adjugate * A) v_M := by
            rw [← hAv, Matrix.mulVec_mulVec]
      _ = ((↑u⁻¹ : O) * A.det) • v_M := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul]
      _ = (ϖ ^ e_ar) • v_M := by
            rw [hdet, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨v', fun idx i ↦ ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hv_M idx i)
  change ϖ ^ r * z idx i - Matrix.mulVec (Δ idx) v_M i = ϖ ^ M * q at hq
  have hmul_eq : ϖ ^ r * Matrix.mulVec (Δ idx) v' i = ϖ ^ e_ar * Matrix.mulVec (Δ idx) v_M i :=
    (congrFun (Matrix.mulVec_smul (Δ idx) (ϖ ^ r) v') i).symm.trans
      ((congrFun (congrArg (Matrix.mulVec (Δ idx)) hv'_eq) i).trans
        (congrFun (Matrix.mulVec_smul (Δ idx) (ϖ ^ e_ar) v_M) i))
  refine Ideal.mem_span_singleton.mpr ⟨ϖ ^ e_ar * q, mul_left_cancel₀
    (pow_ne_zero r hϖ.ne_zero) ?_⟩
  rw [hpow] at hq
  linear_combination (ϖ ^ e_ar) * hq - hmul_eq

/-- **Universal DVR $2 \times 2$ Matrix-Family Image Divisibility Exponent**: for any family
$\Delta : I \to M_2(O)$ over a discrete valuation ring $O$ with irreducible uniformizer $\varpi$,
there exists $e_{\mathrm{ar}} \in \mathbb{N}$ such that whenever $\varpi^r$ divides every entry of
$\Delta(\mathrm{idx}) v_M$, some $v' \in O^2$ satisfies
$\varpi^r \Delta(\mathrm{idx}) v' = \varpi^{e_{\mathrm{ar}}} \Delta(\mathrm{idx}) v_M$ for all
$\mathrm{idx} \in I$. -/
theorem exists_mulVec_divisibility_exp {O I : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (Δ : I → Matrix (Fin 2) (Fin 2) O) :
    ∃ e_ar : ℕ, ∀ (r : ℕ) (v_M : Fin 2 → O),
      (∀ (idx : I) (i : Fin 2), ∃ c : O, Matrix.mulVec (Δ idx) v_M i = ϖ ^ r * c) →
      ∃ v' : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
        ϖ ^ r * Matrix.mulVec (Δ idx) v' i = ϖ ^ e_ar * Matrix.mulVec (Δ idx) v_M i := by
  by_cases h0 : ∃ (idx₀ : I) (i₀ j₀ : Fin 2), Δ idx₀ i₀ j₀ ≠ 0
  · obtain ⟨idx₀, i₀, j₀, hr_ne⟩ := h0
    by_cases h1 : ∃ (idx₁ : I) (i₁ : Fin 2),
        (Matrix.of ![![Δ idx₀ i₀ 0, Δ idx₀ i₀ 1], ![Δ idx₁ i₁ 0, Δ idx₁ i₁ 1]]).det ≠ 0
    · obtain ⟨idx₁, i₁, hA_det⟩ := h1
      let A : Matrix (Fin 2) (Fin 2) O :=
        Matrix.of ![![Δ idx₀ i₀ 0, Δ idx₀ i₀ 1], ![Δ idx₁ i₁ 0, Δ idx₁ i₁ 1]]
      obtain ⟨e_ar, u, hu_det⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hA_det hϖ
      refine ⟨e_ar, fun r v_M hdiv ↦ ?_⟩
      obtain ⟨c₀, hc₀⟩ := hdiv idx₀ i₀
      obtain ⟨c₁, hc₁⟩ := hdiv idx₁ i₁
      let cVec : Fin 2 → O := ![c₀, c₁]
      have hAv : Matrix.mulVec A v_M = (ϖ ^ r) • cVec := funext fun k ↦ by
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · simpa [A, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc₀
        · simpa [A, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc₁
      let v' : Fin 2 → O := (↑u⁻¹ : O) • Matrix.mulVec A.adjugate cVec
      have hv'_eq : (ϖ ^ r) • v' = (ϖ ^ e_ar) • v_M := by
        calc (ϖ ^ r) • v'
            = (↑u⁻¹ : O) • Matrix.mulVec A.adjugate ((ϖ ^ r) • cVec) := by
                rw [Matrix.mulVec_smul, smul_comm]
          _ = (↑u⁻¹ : O) • Matrix.mulVec (A.adjugate * A) v_M := by
                rw [← hAv, Matrix.mulVec_mulVec]
          _ = ((↑u⁻¹ : O) * A.det) • v_M := by
                rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul]
          _ = (ϖ ^ e_ar) • v_M := by
                rw [hu_det, ← mul_assoc, Units.inv_mul, one_mul]
      exact ⟨v', fun idx i ↦
        (congrFun (Matrix.mulVec_smul (Δ idx) (ϖ ^ r) v') i).symm.trans
          ((congrFun (congrArg (Matrix.mulVec (Δ idx)) hv'_eq) i).trans
            (congrFun (Matrix.mulVec_smul (Δ idx) (ϖ ^ e_ar) v_M) i))⟩
    · push Not at h1
      obtain ⟨e_ar, u, hu_ent⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr_ne hϖ
      refine ⟨e_ar, fun r v_M hdiv ↦ ?_⟩
      obtain ⟨c₀, hc₀⟩ := hdiv idx₀ i₀
      let v' : Fin 2 → O := Pi.single j₀ ((↑u⁻¹ : O) * c₀)
      refine ⟨v', fun idx i ↦ mul_left_cancel₀ hr_ne ?_⟩
      have hdet_gi : Δ idx₀ i₀ 0 * Δ idx i 1 - Δ idx₀ i₀ 1 * Δ idx i 0 = 0 := by
        simpa [Matrix.det_fin_two] using h1 idx i
      have hprop : Δ idx i j₀ * Matrix.mulVec (Δ idx₀) v_M i₀ =
          Δ idx₀ i₀ j₀ * Matrix.mulVec (Δ idx) v_M i := by
        rcases Fin.exists_fin_two.mp ⟨j₀, rfl⟩ with rfl | rfl
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination -(v_M 1) * hdet_gi
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination (v_M 0) * hdet_gi
      have hv'_eval : Matrix.mulVec (Δ idx) v' i = Δ idx i j₀ * ((↑u⁻¹ : O) * c₀) := by
        rcases Fin.exists_fin_two.mp ⟨j₀, rfl⟩ with rfl | rfl
        · simp [v', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [v', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc Δ idx₀ i₀ j₀ * (ϖ ^ r * Matrix.mulVec (Δ idx) v' i)
          = ((u : O) * (↑u⁻¹ : O)) * ϖ ^ e_ar * Δ idx i j₀ * (ϖ ^ r * c₀) := by
              rw [hv'_eval, hu_ent]
              ring
        _ = ϖ ^ e_ar * (Δ idx i j₀ * Matrix.mulVec (Δ idx₀) v_M i₀) := by
              rw [Units.mul_inv u, one_mul, ← hc₀]
              ring
        _ = Δ idx₀ i₀ j₀ * (ϖ ^ e_ar * Matrix.mulVec (Δ idx) v_M i) := by
              rw [hprop]
              ring
  · push Not at h0
    refine ⟨0, fun r v_M _ ↦ ⟨0, fun idx i ↦ ?_⟩⟩
    simp [Matrix.mulVec, dotProduct, h0]

/-- **Universal DVR Artin–Rees Matrix Congruence Descent**: for any family
$\Delta : I \to M_2(O)$ over a discrete valuation ring $O$ with irreducible uniformizer $\varpi$,
there exists $e_{\mathrm{ar}} \in \mathbb{N}$ independent of $d, M, z$ such that solvability of
$\varpi^{M - 1 - d} z \equiv \Delta v_M \pmod{\varpi^M}$ ($d < M$) implies solvability of
$\varpi^{e_{\mathrm{ar}}} z \equiv \Delta v' \pmod{\varpi^{d + 1}}$. -/
theorem exists_artin_rees_congruence_exp {O I : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (Δ : I → Matrix (Fin 2) (Fin 2) O) :
    ∃ e_ar : ℕ, ∀ (d M : ℕ), d < M → ∀ z : I → Fin 2 → O,
      (∃ v_M : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
        ϖ ^ (M - 1 - d) * z idx i - Matrix.mulVec (Δ idx) v_M i ∈ Ideal.span {ϖ ^ M}) →
      ∃ v' : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
        ϖ ^ e_ar * z idx i - Matrix.mulVec (Δ idx) v' i ∈ Ideal.span {ϖ ^ (d + 1)} := by
  obtain ⟨e_ar, he_ar⟩ := exists_mulVec_divisibility_exp hϖ Δ
  refine ⟨e_ar, fun d M hdM z ⟨v_M, hv_M⟩ ↦ ?_⟩
  let r := M - 1 - d
  have hpow : ϖ ^ M = ϖ ^ r * ϖ ^ (d + 1) := by
    rw [← pow_add, show r + (d + 1) = M by omega]
  obtain ⟨v', hv'⟩ := he_ar r v_M fun idx i ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hv_M idx i)
    change ϖ ^ r * z idx i - Matrix.mulVec (Δ idx) v_M i = ϖ ^ M * q at hq
    refine ⟨z idx i - ϖ ^ (d + 1) * q, ?_⟩
    rw [hpow] at hq
    linear_combination -hq
  refine ⟨v', fun idx i ↦ ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hv_M idx i)
  change ϖ ^ r * z idx i - Matrix.mulVec (Δ idx) v_M i = ϖ ^ M * q at hq
  refine Ideal.mem_span_singleton.mpr ⟨ϖ ^ e_ar * q, mul_left_cancel₀
    (pow_ne_zero r hϖ.ne_zero) ?_⟩
  have hv'_gi := hv' idx i
  rw [hpow] at hq
  linear_combination (ϖ ^ e_ar) * hq - hv'_gi

/-- **Strict Positivity Obstruction for Artin–Rees Loss ($e_{\mathrm{ar}} = 0$ Fails)**: for the
constant diagonal family $\Delta(\mathrm{idx}) = \mathrm{diag}(\varpi, 1)$ over a commutative ring
$O$ with irreducible $\varpi$ and nonempty index type $I$, $z(\mathrm{idx}) = (1, 0)$ satisfies
$\varpi^{2 - 1 - 0} z \equiv \Delta v_2 \pmod{\varpi^2}$, yet no $v' \in O^2$ satisfies
$\varpi^0 z \equiv \Delta v' \pmod{\varpi^1}$. -/
theorem not_artin_rees_zero_of_diag {O I : Type*} [CommRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (idx₀ : I) :
    let Δ : I → Matrix (Fin 2) (Fin 2) O := fun _ ↦ Matrix.diagonal ![ϖ, 1]
    let z : I → Fin 2 → O := fun _ ↦ ![1, 0]
    (∃ v_M : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
      ϖ ^ (2 - 1 - 0) * z idx i - Matrix.mulVec (Δ idx) v_M i ∈ Ideal.span {ϖ ^ 2}) ∧
    ¬ ∃ v' : Fin 2 → O, ∀ (idx : I) (i : Fin 2),
      ϖ ^ 0 * z idx i - Matrix.mulVec (Δ idx) v' i ∈ Ideal.span {ϖ ^ (0 + 1)} := by
  refine ⟨⟨![1, 0], fun idx i ↦ ?_⟩, fun ⟨v', hv'⟩ ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
    · simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hv' idx₀ 0)
    have hmul : (1 : O) = ϖ * (v' 0 + q) := by
      have h0 : (1 : O) - ϖ * v' 0 = ϖ * q := by
        simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using hq
      linear_combination h0
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨v' 0 + q, hmul⟩)

end MatrixArtinReesDescent

/-! ### 2. DVR Quotient Valuation Arithmetic and Simultaneous Frobenius Product Nonvanishing -/

section SimultaneousFrobeniusValuation

/-- **DVR Uniformizer-Power Product Non-Divisibility**: over a discrete valuation ring $O$ with
irreducible uniformizer $\varpi$, if $x \notin (\varpi^{a_1 + 1})$, $y \notin (\varpi^{a_2 + 1})$,
and $a_1 + a_2 + e_{\mathrm{fs}} < M$, then $\varpi^{e_{\mathrm{fs}}} x y \notin (\varpi^M)$. -/
theorem dvr_pow_mul_not_mem_span {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {a₁ a₂ e_fs M : ℕ}
    (hM : a₁ + a₂ + e_fs < M) {x y : O}
    (hx : x ∉ Ideal.span {ϖ ^ (a₁ + 1)}) (hy : y ∉ Ideal.span {ϖ ^ (a₂ + 1)}) :
    ϖ ^ e_fs * x * y ∉ Ideal.span {ϖ ^ M} := by
  have hval_bound : ∀ {c : ℕ} {t : O}, t ∉ Ideal.span {ϖ ^ (c + 1)} →
      ∃ (r : ℕ) (u : Oˣ), t = (u : O) * ϖ ^ r ∧ r ≤ c := fun {c t} ht ↦ by
    have ht_ne : t ≠ 0 := fun h0 ↦ ht (h0 ▸ Ideal.zero_mem _)
    obtain ⟨r, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht_ne hϖ
    refine ⟨r, u, rfl, ?_⟩
    by_contra! hgt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    refine ht (Ideal.mem_span_singleton.mpr ⟨(u : O) * ϖ ^ d, ?_⟩)
    rw [hd, Nat.succ_eq_add_one]
    ring
  obtain ⟨rx, ux, rfl, hrx_le⟩ := hval_bound hx
  obtain ⟨ry, uy, rfl, hry_le⟩ := hval_bound hy
  intro hmem
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hz
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero e_fs hϖ.ne_zero)
      (mul_ne_zero ux.ne_zero (pow_ne_zero rx hϖ.ne_zero)))
      (mul_ne_zero uy.ne_zero (pow_ne_zero ry hϖ.ne_zero)) hz
  obtain ⟨rz, uz, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz_ne hϖ
  have heq : ((ux * uy : Oˣ) : O) * ϖ ^ (e_fs + rx + ry) = (uz : O) * ϖ ^ (M + rz) := by
    push_cast
    linear_combination hz
  have hpow_eq := IsDiscreteValuationRing.unit_mul_pow_congr_pow hϖ hϖ (ux * uy) uz
    (e_fs + rx + ry) (M + rz) heq
  omega

/-- **Explicit Three-Candidate Simultaneous Frobenius Product Nonvanishing**: over a DVR $O$ with
irreducible uniformizer $\varpi$ and any group $H$, if $a_1 + a_2 + e_{\mathrm{fs}} < M$ and
$\psi_1, \psi_2 : \mathrm{Additive}\,H \to+ O / (\varpi^M)$ admit $h_1, h_2 \in H$ with
$\varpi^{M - 1 - a_1} \cdot \psi_1(h_1) \ne 0$ and $\varpi^{M - 1 - a_2} \cdot \psi_2(h_2) \ne 0$,
then at least one element $h \in \{h_1, h_2, h_1 h_2\}$ satisfies both individual nonvanishing
conditions and $\overline{\varpi}^{e_{\mathrm{fs}}} \psi_1(h) \psi_2(h) \ne 0$. -/
theorem exists_triple_frobenius_nonvanish {O H : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Group H] {ϖ : O} (hϖ : Irreducible ϖ)
    {a₁ a₂ e_fs M : ℕ} (hM : a₁ + a₂ + e_fs < M)
    (ψ₁ ψ₂ : Additive H →+ (O ⧸ Ideal.span {ϖ ^ M})) {h₁ h₂ : H}
    (hh₁ : (ϖ ^ (M - 1 - a₁)) • ψ₁ (Additive.ofMul h₁) ≠ 0)
    (hh₂ : (ϖ ^ (M - 1 - a₂)) • ψ₂ (Additive.ofMul h₂) ≠ 0) :
    ∃ h : H, (h = h₁ ∨ h = h₂ ∨ h = h₁ * h₂) ∧
      (ϖ ^ (M - 1 - a₁)) • ψ₁ (Additive.ofMul h) ≠ 0 ∧
      (ϖ ^ (M - 1 - a₂)) • ψ₂ (Additive.ofMul h) ≠ 0 ∧
      Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ e_fs) *
        ψ₁ (Additive.ofMul h) * ψ₂ (Additive.ofMul h) ≠ 0 := by
  have hex_cand : ∃ h : H, (h = h₁ ∨ h = h₂ ∨ h = h₁ * h₂) ∧
      (ϖ ^ (M - 1 - a₁)) • ψ₁ (Additive.ofMul h) ≠ 0 ∧
      (ϖ ^ (M - 1 - a₂)) • ψ₂ (Additive.ofMul h) ≠ 0 := by
    by_cases h12 : (ϖ ^ (M - 1 - a₂)) • ψ₂ (Additive.ofMul h₁) = 0
    · by_cases h21 : (ϖ ^ (M - 1 - a₁)) • ψ₁ (Additive.ofMul h₂) = 0
      · refine ⟨h₁ * h₂, Or.inr (Or.inr rfl), ?_, ?_⟩
        · rw [ofMul_mul, map_add, smul_add, h21, add_zero]
          exact hh₁
        · rw [ofMul_mul, map_add, smul_add, h12, zero_add]
          exact hh₂
      · exact ⟨h₂, Or.inr (Or.inl rfl), h21, hh₂⟩
    · exact ⟨h₁, Or.inl rfl, hh₁, h12⟩
  obtain ⟨h, hmem, hne₁, hne₂⟩ := hex_cand
  have hlift : ∀ {a : ℕ} {ψ : Additive H →+ (O ⧸ Ideal.span {ϖ ^ M})},
      a < M → (ϖ ^ (M - 1 - a)) • ψ (Additive.ofMul h) ≠ 0 →
      ∃ x : O, Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) x = ψ (Additive.ofMul h) ∧
        x ∉ Ideal.span {ϖ ^ (a + 1)} := fun {a ψ} haM hne ↦ by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ψ (Additive.ofMul h))
    refine ⟨x, hx, fun hspan ↦ hne ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hspan
    rw [← hx]
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ (M - 1 - a) * (ϖ ^ (a + 1) * c)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [← mul_assoc, ← pow_add, show M - 1 - a + (a + 1) = M by omega]
  obtain ⟨x, hx, hx_not⟩ := hlift (by omega) hne₁
  obtain ⟨y, hy, hy_not⟩ := hlift (by omega) hne₂
  refine ⟨h, hmem, hne₁, hne₂, ?_⟩
  rw [← hx, ← hy, ← map_mul, ← map_mul, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact dvr_pow_mul_not_mem_span hϖ hM hx_not hy_not

/-- **Exact Threshold Sharpness of Valuation Budget ($a_1 + a_2 + e_{\mathrm{fs}} = M$ Fails)**:
whenever $a_1 < M$, $a_2 < M$, and $a_1 + a_2 + e_{\mathrm{fs}} = M$, the additive group
$H = \mathrm{Multiplicative}\,O$ carries homomorphisms $\psi_1, \psi_2$ not annihilated by
$\varpi^{M - 1 - a_1}, \varpi^{M - 1 - a_2}$ at $\mathrm{ofAdd}(1)$ whose product
$\overline{\varpi}^{e_{\mathrm{fs}}} \psi_1(h) \psi_2(h)$ vanishes identically on $H$. -/
theorem frobenius_vanishes_at_threshold {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    {a₁ a₂ e_fs M : ℕ} (ha₁ : a₁ < M) (ha₂ : a₂ < M) (hM_eq : a₁ + a₂ + e_fs = M) :
    ∃ ψ₁ ψ₂ : Additive (Multiplicative O) →+ (O ⧸ Ideal.span {ϖ ^ M}),
      (ϖ ^ (M - 1 - a₁)) • ψ₁ (Additive.ofMul (Multiplicative.ofAdd 1)) ≠ 0 ∧
      (ϖ ^ (M - 1 - a₂)) • ψ₂ (Additive.ofMul (Multiplicative.ofAdd 1)) ≠ 0 ∧
      ∀ h : Multiplicative O,
        Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ e_fs) *
          ψ₁ (Additive.ofMul h) * ψ₂ (Additive.ofMul h) = 0 := by
  let qHom := Ideal.Quotient.mk (Ideal.span {ϖ ^ M})
  let mkHom (a : ℕ) : Additive (Multiplicative O) →+ (O ⧸ Ideal.span {ϖ ^ M}) :=
    { toFun := fun x ↦ qHom (ϖ ^ a * Multiplicative.toAdd (Additive.toMul x))
      map_zero' := by simp [qHom]
      map_add' := fun x y ↦ by
        change qHom (ϖ ^ a * (Multiplicative.toAdd (Additive.toMul x) +
          Multiplicative.toAdd (Additive.toMul y))) = _
        rw [mul_add, map_add] }
  have h1_not_mem : (1 : O) ∉ Ideal.span {ϖ ^ (0 + 1)} := by
    rw [zero_add, pow_one, Ideal.mem_span_singleton]
    exact fun hdvd ↦ hϖ.not_isUnit (isUnit_of_dvd_one hdvd)
  have hpow_ne : qHom (ϖ ^ (M - 1)) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hnot := dvr_pow_mul_not_mem_span hϖ (a₁ := 0) (a₂ := 0) (e_fs := M - 1)
      (M := M) (by omega) h1_not_mem h1_not_mem
    simpa using hnot
  refine ⟨mkHom a₁, mkHom a₂, ?_, ?_, fun h ↦ ?_⟩
  · change qHom (ϖ ^ (M - 1 - a₁) * (ϖ ^ a₁ * 1)) ≠ 0
    rwa [mul_one, ← pow_add, show M - 1 - a₁ + a₁ = M - 1 by omega]
  · change qHom (ϖ ^ (M - 1 - a₂) * (ϖ ^ a₂ * 1)) ≠ 0
    rwa [mul_one, ← pow_add, show M - 1 - a₂ + a₂ = M - 1 by omega]
  · let t : O := Multiplicative.toAdd h
    change qHom (ϖ ^ e_fs) * qHom (ϖ ^ a₁ * t) * qHom (ϖ ^ a₂ * t) = 0
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton.mpr ⟨t * t, ?_⟩
    have hexp : ϖ ^ e_fs * (ϖ ^ a₁ * t) * (ϖ ^ a₂ * t) = ϖ ^ (a₁ + a₂ + e_fs) * (t * t) := by
      ring
    rw [hexp, hM_eq]

end SimultaneousFrobeniusValuation

/-! ### 3. Combined DVR Inflation Theorem (`artinRees_shift_and_simultaneous_product_ne_zero`) and
$3$-Adic / $5$-Adic Ground Witnesses -/

/-- **SahInflationAlgebra Main Theorem**: over any DVR $O$ with
irreducible uniformizer $\varpi$, (1) every $2 \times 2$ matrix family $\Delta : G \to M_2(O)$
admits a uniform Artin–Rees coboundary exponent $e_{\mathrm{ar}}$, and (2) any pair of group
homomorphisms $\psi_1, \psi_2 : \mathrm{Additive}\,H \to+ O / (\varpi^M)$ with bounded annihilator
defects $a_1 + a_2 + e_{\mathrm{fs}} < M$ admits $h \in H$ with
$\overline{\varpi}^{e_{\mathrm{fs}}} \psi_1(h) \psi_2(h) \ne 0$. -/
theorem artinRees_shift_and_simultaneous_product_ne_zero {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    (∀ (G : Type) [Group G] (Δ : G → Matrix (Fin 2) (Fin 2) O), ∃ e_ar : ℕ, ∀ (d M : ℕ), d < M → ∀
      z : G → Fin 2 → O, (∃ v_M : Fin 2 → O, ∀ (g : G) (i : Fin 2), ϖ ^ (M - 1 - d) * z g i -
      Matrix.mulVec (Δ g) v_M i ∈ Ideal.span {ϖ ^ M}) → ∃ v' : Fin 2 → O, ∀ (g : G) (i : Fin 2), ϖ
      ^ e_ar * z g i - Matrix.mulVec (Δ g) v' i ∈ Ideal.span {ϖ ^ (d + 1)}) ∧
    (∀ (H : Type) [Group H] {a₁ a₂ e_fs M : ℕ}, a₁ + a₂ + e_fs < M → ∀ (ψ₁ ψ₂ : Additive H →+ (O ⧸
      Ideal.span {ϖ ^ M})), (∃ h₁ : H, (ϖ ^ (M - 1 - a₁)) • ψ₁ (Additive.ofMul h₁) ≠ 0) → (∃ h₂ :
      H, (ϖ ^ (M - 1 - a₂)) • ψ₂ (Additive.ofMul h₂) ≠ 0) → ∃ h : H, Ideal.Quotient.mk (Ideal.span
      {ϖ ^ M}) (ϖ ^ e_fs) * ψ₁ (Additive.ofMul h) * ψ₂ (Additive.ofMul h) ≠ 0) :=
  ⟨fun _ _ Δ ↦ exists_artin_rees_congruence_exp hϖ Δ,
    fun _ _ {_ _ _ _} hM ψ₁ ψ₂ ⟨_, hh₁⟩ ⟨_, hh₂⟩ ↦
      let ⟨h, _, _, _, hprod⟩ := exists_triple_frobenius_nonvanish hϖ hM ψ₁ ψ₂ hh₁ hh₂
      ⟨h, hprod⟩⟩

section ConcreteGroundWitnesses

private theorem dvr_diag_and_cross_witness {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    let Δ : Multiplicative O → Matrix (Fin 2) (Fin 2) O :=
      fun _ ↦ Matrix.diagonal ![ϖ, 1]
    (∀ (d M : ℕ), d < M → ∀ z : Multiplicative O → Fin 2 → O,
      (∃ v_M : Fin 2 → O, ∀ (g : Multiplicative O) (i : Fin 2),
        ϖ ^ (M - 1 - d) * z g i - Matrix.mulVec (Δ g) v_M i ∈ Ideal.span {ϖ ^ M}) →
      ∃ v' : Fin 2 → O, ∀ (g : Multiplicative O) (i : Fin 2),
        ϖ ^ 1 * z g i - Matrix.mulVec (Δ g) v' i ∈ Ideal.span {ϖ ^ (d + 1)}) ∧
    (¬ ∃ v' : Fin 2 → O, ∀ (g : Multiplicative O) (i : Fin 2),
      ϖ ^ 0 * (![1, 0] : Fin 2 → O) i - Matrix.mulVec (Δ g) v' i ∈ Ideal.span {ϖ ^ 1}) ∧
    (∃ (ψ₁ ψ₂ : Additive (Multiplicative (O × O)) →+ (O ⧸ Ideal.span {ϖ ^ 4}))
      (h₁ h₂ : Multiplicative (O × O)),
      ψ₂ (Additive.ofMul h₁) = 0 ∧ ψ₁ (Additive.ofMul h₂) = 0 ∧
      Ideal.Quotient.mk (Ideal.span {ϖ ^ 4}) (ϖ ^ 1) *
        ψ₁ (Additive.ofMul (h₁ * h₂)) * ψ₂ (Additive.ofMul (h₁ * h₂)) ≠ 0) := by
  let Δ : Multiplicative O → Matrix (Fin 2) (Fin 2) O :=
    fun _ ↦ Matrix.diagonal ![ϖ, 1]
  let idx₀ : Multiplicative O := Multiplicative.ofAdd 0
  have _ := (artinRees_shift_and_simultaneous_product_ne_zero hϖ).1 (Multiplicative O) Δ
  have hdet : (Matrix.of ![![Δ idx₀ 0 0, Δ idx₀ 0 1],
      ![Δ idx₀ 1 0, Δ idx₀ 1 1]]).det =
      ((1 : Oˣ) : O) * ϖ ^ 1 := by
    simp [Δ, Matrix.det_fin_two, Matrix.diagonal]
  let qHom := Ideal.Quotient.mk (Ideal.span {ϖ ^ 4})
  let ψ₁ : Additive (Multiplicative (O × O)) →+ (O ⧸ Ideal.span {ϖ ^ 4}) :=
    { toFun := fun a ↦ qHom (ϖ * (Multiplicative.toAdd (Additive.toMul a)).1)
      map_zero' := by simp [qHom]
      map_add' := fun a b ↦ by
        change qHom (ϖ * ((Multiplicative.toAdd (Additive.toMul a)).1 +
          (Multiplicative.toAdd (Additive.toMul b)).1)) = _
        rw [mul_add, map_add] }
  let ψ₂ : Additive (Multiplicative (O × O)) →+ (O ⧸ Ideal.span {ϖ ^ 4}) :=
    { toFun := fun a ↦ qHom (ϖ * (Multiplicative.toAdd (Additive.toMul a)).2)
      map_zero' := by simp [qHom]
      map_add' := fun a b ↦ by
        change qHom (ϖ * ((Multiplicative.toAdd (Additive.toMul a)).2 +
          (Multiplicative.toAdd (Additive.toMul b)).2)) = _
        rw [mul_add, map_add] }
  let h₁ : Multiplicative (O × O) := Multiplicative.ofAdd ((1 : O), (0 : O))
  let h₂ : Multiplicative (O × O) := Multiplicative.ofAdd ((0 : O), (1 : O))
  have hϖ_not : ϖ ∉ Ideal.span {ϖ ^ 2} := by
    have h1_not : (1 : O) ∉ Ideal.span {ϖ ^ 1} := by
      rw [pow_one, Ideal.mem_span_singleton]
      exact fun hdvd ↦ hϖ.not_isUnit (isUnit_of_dvd_one hdvd)
    have hnot := dvr_pow_mul_not_mem_span hϖ (a₁ := 0) (a₂ := 0) (e_fs := 1)
      (M := 2) (by omega) h1_not h1_not
    simpa using hnot
  refine ⟨fun d M hdM z hsol ↦ artin_rees_congruence_of_two_rows hϖ Δ idx₀ idx₀ 0 1 hdet hdM z hsol,
    (not_artin_rees_zero_of_diag hϖ idx₀).2,
    ψ₁, ψ₂, h₁, h₂, by simp [ψ₂, qHom, h₁], by simp [ψ₁, qHom, h₂], ?_⟩
  have heval₁ : ψ₁ (Additive.ofMul (h₁ * h₂)) = qHom ϖ := by
    simp [ψ₁, qHom, h₁, h₂]
  have heval₂ : ψ₂ (Additive.ofMul (h₁ * h₂)) = qHom ϖ := by
    simp [ψ₂, qHom, h₁, h₂]
  rw [heval₁, heval₂, ← map_mul, ← map_mul, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact dvr_pow_mul_not_mem_span hϖ (a₁ := 1) (a₂ := 1) (e_fs := 1) (M := 4)
    (by omega) hϖ_not hϖ_not

/-- **Closed $3$-Adic and $5$-Adic Ground Non-Vacuity Witnesses**: concrete `0`-binder verification
of `artinRees_shift_and_simultaneous_product_ne_zero`, quantitative $e_{\mathrm{ar}} = 1$
Artin–Rees descent and $e_{\mathrm{ar}}
= 0$ obstruction on $\mathrm{diag}(p, 1)$, and non-trivial $h_1 h_2$ simultaneous Frobenius product
nonvanishing over $\mathbb{Z}_3$ and $\mathbb{Z}_5$. -/
private theorem padicThree_five_sah_witness :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let Δ₃ : Multiplicative ℤ_[3] → Matrix (Fin 2) (Fin 2) ℤ_[3] :=
      fun _ ↦ Matrix.diagonal ![(3 : ℤ_[3]), 1]
    let Δ₅ : Multiplicative ℤ_[5] → Matrix (Fin 2) (Fin 2) ℤ_[5] :=
      fun _ ↦ Matrix.diagonal ![(5 : ℤ_[5]), 1]
    (∀ (d M : ℕ), d < M → ∀ z : Multiplicative ℤ_[3] → Fin 2 → ℤ_[3],
      (∃ v_M : Fin 2 → ℤ_[3], ∀ (g : Multiplicative ℤ_[3]) (i : Fin 2),
        (3 : ℤ_[3]) ^ (M - 1 - d) * z g i - Matrix.mulVec (Δ₃ g) v_M i ∈
          Ideal.span {(3 : ℤ_[3]) ^ M}) →
      ∃ v' : Fin 2 → ℤ_[3], ∀ (g : Multiplicative ℤ_[3]) (i : Fin 2),
        (3 : ℤ_[3]) ^ 1 * z g i - Matrix.mulVec (Δ₃ g) v' i ∈
          Ideal.span {(3 : ℤ_[3]) ^ (d + 1)}) ∧
    (¬ ∃ v' : Fin 2 → ℤ_[3], ∀ (g : Multiplicative ℤ_[3]) (i : Fin 2),
      (3 : ℤ_[3]) ^ 0 * (![1, 0] : Fin 2 → ℤ_[3]) i - Matrix.mulVec (Δ₃ g) v' i ∈
        Ideal.span {(3 : ℤ_[3]) ^ 1}) ∧
    (∀ (d M : ℕ), d < M → ∀ z : Multiplicative ℤ_[5] → Fin 2 → ℤ_[5],
      (∃ v_M : Fin 2 → ℤ_[5], ∀ (g : Multiplicative ℤ_[5]) (i : Fin 2),
        (5 : ℤ_[5]) ^ (M - 1 - d) * z g i - Matrix.mulVec (Δ₅ g) v_M i ∈
          Ideal.span {(5 : ℤ_[5]) ^ M}) →
      ∃ v' : Fin 2 → ℤ_[5], ∀ (g : Multiplicative ℤ_[5]) (i : Fin 2),
        (5 : ℤ_[5]) ^ 1 * z g i - Matrix.mulVec (Δ₅ g) v' i ∈
          Ideal.span {(5 : ℤ_[5]) ^ (d + 1)}) ∧
    (∃ (ψ₁ ψ₂ : Additive (Multiplicative (ℤ_[3] × ℤ_[3])) →+
        (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ 4}))
      (h₁ h₂ : Multiplicative (ℤ_[3] × ℤ_[3])),
      ψ₂ (Additive.ofMul h₁) = 0 ∧ ψ₁ (Additive.ofMul h₂) = 0 ∧
      Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3]) ^ 4}) ((3 : ℤ_[3]) ^ 1) *
        ψ₁ (Additive.ofMul (h₁ * h₂)) * ψ₂ (Additive.ofMul (h₁ * h₂)) ≠ 0) ∧
    (∃ (ψ₁ ψ₂ : Additive (Multiplicative (ℤ_[5] × ℤ_[5])) →+
        (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 4}))
      (h₁ h₂ : Multiplicative (ℤ_[5] × ℤ_[5])),
      ψ₂ (Additive.ofMul h₁) = 0 ∧ ψ₁ (Additive.ofMul h₂) = 0 ∧
      Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ 4}) ((5 : ℤ_[5]) ^ 1) *
        ψ₁ (Additive.ofMul (h₁ * h₂)) * ψ₂ (Additive.ofMul (h₁ * h₂)) ≠ 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h3_ar, h3_no, h3_fr⟩ := dvr_diag_and_cross_witness (PadicInt.irreducible_p (p := 3))
  obtain ⟨h5_ar, _, h5_fr⟩ := dvr_diag_and_cross_witness (PadicInt.irreducible_p (p := 5))
  exact ⟨h3_ar, h3_no, h5_ar, h3_fr, h5_fr⟩

end ConcreteGroundWitnesses

end PaperLib.NumberTheory.EulerSystems.Kato.SahInflationAlgebra

end
