module

public import PaperLib.Optimization.SONC.PNPoly
public import PaperLib.Optimization.SONC.MediatedSet
public import PaperLib.Optimization.SONC.RatSOBS

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Barycentric Weights and Markov-Chain SOBS Construction

This module proves the existence of rational circuit weights, odd-denominator rational mediated
sets with even parity away from `β`, Markov-chain hitting-time weights on mediated sets, and
the forward SOBS / `2 × 2` PSD quadratic form decomposition for nonnegative circuit polynomials:

- `Optimization.SONC.IsCircuitSupport.exists_rat_circuitWeights`: rationality of barycentric
  circuit weights for integer-exponent circuit supports.
- `Optimization.SONC.IsProperCircuitSupport.exists_oddMedSet_evenExp`: existence of an
  odd-denominator rational mediated set `(M, v, w, r)` with `(r • u) c` even on `M \ {β}`.
- `Optimization.SONC.circuitPoly_sobs_equiv_forward`: forward SOBS and `2 × 2` PSD quadratic
  form decomposition via the Markov-chain balance weights.

## Main declarations

- `Optimization.SONC.IsCircuitSupport.exists_rat_circuitWeights`,
  `Optimization.SONC.IsProperCircuitSupport.exists_oddMedSet_evenExp`,
  `Optimization.SONC.binomSq_mem_soncCone`,
  `Optimization.SONC.scaleRatPoly_ratQuadraticForm`,
  `Optimization.SONC.circuitPoly_sobs_equiv_forward`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Optimization.SONC

open MvPolynomial

/-! ### Rational barycentric weights and Markov-chain SOBS decomposition -/

section CircuitSOBS

variable {σ : Type*}

private lemma natVecToRat_eq_sum (γ : σ →₀ ℕ) :
    natVecToRat γ = ∑ i ∈ γ.support, (γ i : ℚ) • Finsupp.single i (1 : ℚ) := by
  classical
  ext j
  rw [natVecToRat_apply]
  have hval : ∀ s : Finset σ,
      (∑ i ∈ s, (γ i : ℚ) • Finsupp.single i (1 : ℚ)) j = if j ∈ s then (γ j : ℚ) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.smul_apply, ih]
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  rw [hval γ.support]
  by_cases hj : j ∈ γ.support
  · simp [hj]
  · simp [hj, Finsupp.notMem_support_iff.mp hj]

/-- Every circuit support `(T, β)` admits strictly positive rational barycentric weights
agreeing with `circuitWeights T β`. -/
theorem IsCircuitSupport.exists_rat_circuitWeights {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (hT : IsCircuitSupport T β) :
    ∃ q : (σ →₀ ℕ) → ℚ,
      (∀ α ∈ T, 0 < q α) ∧
      (∑ α ∈ T, q α = 1) ∧
      (∑ α ∈ T, q α • natVecToRat α = natVecToRat β) ∧
      (∀ α ∈ T, circuitWeights T β α = (q α : ℝ)) := by
  classical
  let V := ℚ × (σ →₀ ℚ)
  let phiVec : (σ →₀ ℕ) → V := fun α ↦ (1, natVecToRat α)
  let S : Set V := phiVec '' (T : Set (σ →₀ ℕ))
  have hmem : phiVec β ∈ Submodule.span ℚ S := by
    by_contra hnot
    obtain ⟨L, hLne, hL0⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hL_T : ∀ α ∈ T, L (phiVec α) = 0 := fun α hα ↦
      LinearMap.mem_ker.mp (hL0 (Submodule.subset_span (Set.mem_image_of_mem phiVec hα)))
    let supp : Finset σ := T.biUnion Finsupp.support ∪ β.support
    have hL_eval : ∀ γ : σ →₀ ℕ, γ.support ⊆ supp →
        (L (phiVec γ) : ℝ) = (L (1, 0) : ℝ) +
          ∑ i ∈ supp, expToReal γ i * (L (0, Finsupp.single i (1 : ℚ)) : ℝ) := by
      intro γ hγ
      have hvec : phiVec γ =
          (1, 0) + ∑ i ∈ γ.support, (γ i : ℚ) • (0, Finsupp.single i (1 : ℚ)) := by
        apply Prod.ext
        · change (1 : ℚ) = LinearMap.fst ℚ ℚ (σ →₀ ℚ)
            ((1, 0) + ∑ i ∈ γ.support, (γ i : ℚ) • (0, Finsupp.single i (1 : ℚ)))
          rw [map_add, map_sum]; simp
        · change natVecToRat γ = LinearMap.snd ℚ ℚ (σ →₀ ℚ)
            ((1, 0) + ∑ i ∈ γ.support, (γ i : ℚ) • (0, Finsupp.single i (1 : ℚ)))
          rw [map_add, map_sum]; simp [natVecToRat_eq_sum]
      rw [hvec, map_add, map_sum, Rat.cast_add, Rat.cast_sum]
      congr 1
      rw [← Finset.sum_subset hγ fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, expToReal_apply]).symm
    have hT_real : ∀ α ∈ T, (L (1, 0) : ℝ) +
        ∑ i ∈ supp, expToReal α i * (L (0, Finsupp.single i (1 : ℚ)) : ℝ) = 0 := fun α hα ↦ by
      rw [← hL_eval α
        ((Finset.subset_biUnion_of_mem Finsupp.support hα).trans Finset.subset_union_left),
        hL_T α hα, Rat.cast_zero]
    have hcomb : (L (1, 0) : ℝ) +
        ∑ i ∈ supp, expToReal β i * (L (0, Finsupp.single i (1 : ℚ)) : ℝ) = 0 := by
      calc (L (1, 0) : ℝ) + ∑ i ∈ supp, expToReal β i * (L (0, Finsupp.single i (1 : ℚ)) : ℝ)
        _ = (∑ α ∈ T, circuitWeights T β α) * (L (1, 0) : ℝ) +
            ∑ i ∈ supp, (∑ α ∈ T, circuitWeights T β α * expToReal α i) *
              (L (0, Finsupp.single i (1 : ℚ)) : ℝ) := by
            rw [hT.sum_circuitWeights, one_mul, ← hT.sum_circuitWeights_smul]
            simp [Finset.sum_apply]
        _ = ∑ α ∈ T, circuitWeights T β α * ((L (1, 0) : ℝ) +
            ∑ i ∈ supp, expToReal α i * (L (0, Finsupp.single i (1 : ℚ)) : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            congr 1; rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun α hα ↦ by rw [hT_real α hα, mul_zero]
    rw [← hL_eval β Finset.subset_union_right] at hcomb
    exact hLne (by exact_mod_cast hcomb)
  rw [show S = ↑(T.image phiVec) by ext x; simp [S], Submodule.mem_span_finset] at hmem
  obtain ⟨f, _, hf_eq⟩ := hmem
  let q : (σ →₀ ℕ) → ℚ := fun α ↦ f (phiVec α)
  have hphi_inj : Function.Injective phiVec := fun _ _ h ↦
    natVecToRat_injective (congrArg Prod.snd h)
  have hsum_q : ∑ α ∈ T, q α • phiVec α = phiVec β :=
    (Finset.sum_image (fun _ _ _ _ h ↦ hphi_inj h)).symm.trans hf_eq
  have hq1 : ∑ α ∈ T, q α = 1 := by
    have h := congrArg (LinearMap.fst ℚ ℚ (σ →₀ ℚ)) hsum_q
    simpa [phiVec] using h
  have hqβ : ∑ α ∈ T, q α • natVecToRat α = natVecToRat β := by
    have h := congrArg (LinearMap.snd ℚ ℚ (σ →₀ ℚ)) hsum_q
    simpa [phiVec] using h
  have hq_eq : ∀ α ∈ T, circuitWeights T β α = (q α : ℝ) := fun α hα ↦ by
    have h1r : ∑ a ∈ T, (q a : ℝ) = 1 := by exact_mod_cast hq1
    have hβr : ∑ a ∈ T, (q a : ℝ) • expToReal a = expToReal β := by
      ext i
      have hi := DFunLike.congr_fun hqβ i
      have hval : (∑ a ∈ T, (q a : ℝ) • expToReal a) i =
          ((∑ a ∈ T, q a • natVecToRat a) i : ℝ) := by
        simp [natVecToRat_apply]
      rw [hval, hi, expToReal_apply, natVecToRat_apply, Rat.cast_natCast]
    exact (hT.eq_circuitWeights_of_affineCombination h1r hβr hα).symm
  exact ⟨q, fun α hα ↦ by exact_mod_cast (hq_eq α hα ▸ hT.circuitWeights_pos hα), hq1, hqβ, hq_eq⟩

/-- Existence of an odd-denominator rational mediated set `(M, v, w, r)` with `0 < r`, `Odd r`,
and `(r • u) c` even for all `u ∈ M \ {natVecToRat β}` on any proper circuit support. -/
theorem IsProperCircuitSupport.exists_oddMedSet_evenExp [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} (hT : IsProperCircuitSupport T β) :
    ∃ (M : Finset (σ →₀ ℚ)) (v w : (σ →₀ ℚ) → (σ →₀ ℚ)) (r : ℕ),
      0 < r ∧ Odd r ∧
      T.image natVecToRat ⊆ M ∧
      natVecToRat β ∈ M ∧
      (∀ u ∈ M \ T.image natVecToRat,
        v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u) ∧
      (∀ u ∈ M, u ≠ natVecToRat β → ∀ c, ∃ k : ℕ, (r : ℚ) * u c = 2 * k) := by
  classical
  obtain ⟨q_rat, hq_pos, hq_sum, hq_comb, _⟩ := hT.1.exists_rat_circuitWeights
  let D₀ : ℕ := ∏ α ∈ T, (q_rat α).den
  have hD₀ : 0 < D₀ := Finset.prod_pos fun α _ ↦ (q_rat α).den_pos
  let p₀ : (σ →₀ ℕ) → ℕ := fun α ↦ (q_rat α).num.natAbs * (D₀ / (q_rat α).den)
  have hp₀_eq : ∀ α ∈ T, ((p₀ α : ℚ) / (D₀ : ℚ)) = q_rat α := fun α hα ↦ by
    have hnum_z : ((q_rat α).num.natAbs : ℤ) = (q_rat α).num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq_pos α hα).le)
    have hnum_eq : ((q_rat α).num.natAbs : ℚ) = (q_rat α).num := by
      rw [← Int.cast_natCast ((q_rat α).num.natAbs), hnum_z]
    have hdvd : (q_rat α).den ∣ D₀ := Finset.dvd_prod_of_mem _ hα
    have hden0 : ((q_rat α).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_rat α).den_ne_zero
    have hD0' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
    calc ((p₀ α : ℚ) / (D₀ : ℚ))
      _ = ((q_rat α).num.natAbs : ℚ) * ((D₀ / (q_rat α).den : ℕ) : ℚ) / (D₀ : ℚ) := by
          simp [p₀]
      _ = (q_rat α).num * ((D₀ : ℚ) / ((q_rat α).den : ℚ)) / (D₀ : ℚ) := by
          rw [hnum_eq, Nat.cast_div hdvd hden0]
      _ = (q_rat α).num / (q_rat α).den := by field_simp [hden0, hD0']
      _ = q_rat α := Rat.num_div_den _
  have hp₀_pos : ∀ α ∈ T, 0 < p₀ α := fun α hα ↦ by
    by_contra! hle
    have h0 : p₀ α = 0 := Nat.eq_zero_of_le_zero hle
    have hq0 := hp₀_eq α hα
    rw [h0, Nat.cast_zero, zero_div] at hq0
    linarith [hq_pos α hα]
  let g : ℕ := T.gcd p₀
  have hg_pos : 0 < g := by
    obtain ⟨α₀, hα₀⟩ := hT.1.nonempty
    exact Nat.pos_of_ne_zero fun h0 ↦
      (hp₀_pos α₀ hα₀).ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ Finset.gcd_dvd hα₀))
  let p : (σ →₀ ℕ) → ℕ := fun α ↦ p₀ α / g
  have hp_pos : ∀ α ∈ T, 0 < p α := fun α hα ↦
    Nat.div_pos (Nat.le_of_dvd (hp₀_pos α hα) (Finset.gcd_dvd hα)) hg_pos
  have hp_gcd : T.gcd p = 1 := by
    apply Nat.dvd_one.mp
    have hmul : T.gcd p * g ∣ g := Finset.dvd_gcd fun α hα ↦
      calc T.gcd p * g ∣ p α * g := Nat.mul_dvd_mul_right (Finset.gcd_dvd hα) g
        _ = p₀ α := Nat.div_mul_cancel (Finset.gcd_dvd hα)
    exact (Nat.mul_dvd_mul_iff_right hg_pos).mp (by simpa using hmul)
  let m := T.card
  let e : Fin m ≃ T := T.equivFin.symm
  let γ : Fin m → (σ →₀ ℕ) := fun i ↦ (e i).1.mapRange (· / 2) (Nat.zero_div 2)
  have h2γ : ∀ i : Fin m, 2 • γ i = (e i).1 := fun i ↦ by
    ext c
    simp only [Finsupp.smul_apply, smul_eq_mul, γ, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (hT.1.1.1 (e i).1 (e i).2 c))
  let q : Fin m → ℕ := fun i ↦ p (e i).1
  have hq_gcd : Finset.univ.gcd q = 1 := by
    apply Nat.dvd_one.mp
    rw [← hp_gcd]
    refine Finset.dvd_gcd fun α hα ↦ ?_
    have hi : q (e.symm ⟨α, hα⟩) = p α := by simp [q]
    rw [← hi]
    exact Finset.gcd_dvd (Finset.mem_univ _)
  have hcop : Nat.Coprime (∑ i, q i) (Finset.univ.gcd q) := by
    rw [hq_gcd]; exact Nat.coprime_one_right _
  have haff : AffineIndependent ℚ (fun i : Fin m ↦ natVecToRat (2 • γ i)) := by
    rw [affineIndependent_iff]
    intro s w hw0 hwv i hi
    have hcomb_r : ∑ j ∈ s, (w j : ℝ) • expToReal (e j).1 = 0 := by
      ext c
      have hc := DFunLike.congr_fun hwv c
      simpa [h2γ, natVecToRat_apply] using congrArg (Rat.cast (K := ℝ)) hc
    let s' := s.map e.toEmbedding
    let w' : T → ℝ := fun α ↦ (w (e.symm α) : ℝ)
    have hw0' : ∑ α ∈ s', w' α = 0 := by
      rw [Finset.sum_map]; simpa [w'] using congrArg (Rat.cast (K := ℝ)) hw0
    have hwv' : ∑ α ∈ s', w' α • expToReal α.1 = 0 := by
      rw [Finset.sum_map]; simpa [w'] using hcomb_r
    have h0 := affineIndependent_iff.mp hT.1.1.2 s' w' hw0' hwv' (e i)
      (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simp only [w', Equiv.symm_apply_apply] at h0
    exact Rat.cast_eq_zero.mp h0
  have hβ_comb : natVecToRat β = ∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • natVecToRat (2 • γ i) := by
    have hsum_q : (∑ j : Fin m, q j : ℕ) * g = D₀ := by
      have hsum_p₀ : ∑ α ∈ T, p₀ α = D₀ := by
        have hq : ((∑ α ∈ T, p₀ α : ℕ) : ℚ) = (D₀ : ℚ) := by
          calc ((∑ α ∈ T, p₀ α : ℕ) : ℚ)
            _ = ∑ α ∈ T, (D₀ : ℚ) * ((p₀ α : ℚ) / (D₀ : ℚ)) := by
                simp only [Nat.cast_sum]
                exact Finset.sum_congr rfl fun α _ ↦ by
                  field_simp [Nat.cast_ne_zero.mpr hD₀.ne']
            _ = (D₀ : ℚ) * ∑ α ∈ T, q_rat α := by
                rw [← Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl hp₀_eq)
            _ = (D₀ : ℚ) := by rw [hq_sum, mul_one]
        exact_mod_cast hq
      rw [← hsum_p₀, Finset.sum_mul]
      calc (∑ j : Fin m, q j * g)
        _ = ∑ α ∈ T, p α * g := (e.sum_comp (fun α : T ↦ p α.1 * g)).trans
            (Finset.sum_attach T (fun α ↦ p α * g))
        _ = ∑ α ∈ T, p₀ α := Finset.sum_congr rfl fun α hα ↦ Nat.div_mul_cancel (Finset.gcd_dvd hα)
    have hq_eq' : ∀ i : Fin m, ((q i : ℚ) / (∑ j, q j : ℕ)) = q_rat (e i).1 := fun i ↦ by
      have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hdiv : (p (e i).1 : ℚ) * (g : ℚ) = (p₀ (e i).1 : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.gcd_dvd (e i).2)
      calc ((q i : ℚ) / (∑ j, q j : ℕ))
        _ = ((p (e i).1 : ℚ) * (g : ℚ)) / (((∑ j, q j : ℕ) : ℚ) * (g : ℚ)) := by
            field_simp [hg0]; rfl
        _ = (p₀ (e i).1 : ℚ) / (D₀ : ℚ) := by
            rw [hdiv]; congr 1; exact_mod_cast hsum_q
        _ = q_rat (e i).1 := hp₀_eq (e i).1 (e i).2
    rw [← hq_comb]
    refine ((e.sum_comp (fun α : T ↦ q_rat α.1 • natVecToRat α.1)).trans
      (Finset.sum_attach T (fun α ↦ q_rat α • natVecToRat α))).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [hq_eq' i, h2γ i]).symm
  obtain ⟨M, _, _, _, hM_medSet, hβ_M, _, _, r, hr_pos, hr_odd, hM_even, _⟩ :=
    exists_oddMedSet_evenExp_of_coprime hT.two_le_card γ β q haff
      (fun i ↦ hp_pos (e i).1 (e i).2) hcop hβ_comb
  have himg_eq : Finset.univ.image (fun i : Fin m ↦ natVecToRat (2 • γ i)) =
      T.image natVecToRat := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, h2γ i ▸ hi⟩,
      fun ⟨α, hα, hαu⟩ ↦ ⟨e.symm ⟨α, hα⟩, by simp [h2γ, hαu]⟩⟩
  rw [himg_eq] at hM_medSet
  have hM_ex : ∀ u ∈ M \ T.image natVecToRat,
      ∃ p : (σ →₀ ℚ) × (σ →₀ ℚ), p.1 ∈ M ∧ p.2 ∈ M ∧ p.1 ≠ p.2 ∧ 2 • u = p.1 + p.2 :=
    fun u hu ↦
      let ⟨v, hv, w, hw, hne, heq⟩ :=
        (hM_medSet.2 u (Finset.mem_sdiff.mp hu).1).resolve_left (Finset.mem_sdiff.mp hu).2
      ⟨(v, w), hv, hw, hne, heq⟩
  let v : (σ →₀ ℚ) → (σ →₀ ℚ) := fun u ↦
    if h : u ∈ M \ T.image natVecToRat then (hM_ex u h).choose.1 else 0
  let w : (σ →₀ ℚ) → (σ →₀ ℚ) := fun u ↦
    if h : u ∈ M \ T.image natVecToRat then (hM_ex u h).choose.2 else 0
  refine ⟨M, v, w, r, hr_pos, hr_odd, hM_medSet.1, hβ_M, fun u hu ↦ ?_, hM_even⟩
  have hv_eq : v u = (hM_ex u hu).choose.1 := by dsimp only [v]; split_ifs; rfl
  have hw_eq : w u = (hM_ex u hu).choose.2 := by dsimp only [w]; split_ifs; rfl
  have hspec := (hM_ex u hu).choose_spec
  rw [hv_eq, hw_eq]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, by simpa [two_smul] using hspec.2.2.2⟩

private lemma exists_pos_scaling_of_circuit {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (hT : IsCircuitSupport T β) {c : (σ →₀ ℕ) → ℝ} (hc : ∀ α ∈ T, 0 < c α) :
    ∃ (y : σ → ℝ) (μ : ℝ),
      (∀ i, 0 < y i) ∧ 0 < μ ∧
      (∀ α ∈ T, c α * eval y (monomial α 1) = μ * circuitWeights T β α) ∧
      circuitNumber c T β * eval y (monomial β 1) = μ := by
  classical
  let w := circuitWeights T β
  obtain ⟨α₀, hα₀⟩ := hT.nonempty
  let L : (σ →₀ ℕ) → ℝ := fun α ↦ Real.log (w α / c α)
  let v : {α : T // α.1 ≠ α₀} → (σ → ℝ) := fun α ↦ expToReal α.1.1 - expToReal α₀
  let e : {α : T // α.1 ≠ α₀} ≃ {x : T // x ≠ ⟨α₀, hα₀⟩} :=
    ⟨fun α ↦ ⟨α.1, fun h ↦ α.2 (congrArg Subtype.val h)⟩,
     fun x ↦ ⟨x.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlin : LinearIndependent ℝ v := ((affineIndependent_iff_linearIndependent_vsub ℝ
    (fun α : T ↦ expToReal α.1) ⟨α₀, hα₀⟩).mp hT.1.2).comp e e.injective
  let s := Set.range v; let hs := hlin.linearIndepOn_id; let b := Module.Basis.extend hs
  let f' : hs.extend (Set.subset_univ s) → ℝ := fun x ↦
    if hx : ∃ α : {α : T // α.1 ≠ α₀}, v α = x.1 then L hx.choose.1.1 - L α₀ else 0
  let φ : (σ → ℝ) →ₗ[ℝ] ℝ := b.constr ℝ f'
  have hφ_v : ∀ α : {α : T // α.1 ≠ α₀}, φ (v α) = L α.1.1 - L α₀ := fun α ↦ by
    have hmem := hs.subset_extend (Set.subset_univ s) (Set.mem_range_self α)
    have hbx : b ⟨v α, hmem⟩ = v α := Module.Basis.extend_apply_self hs ⟨v α, hmem⟩
    rw [← hbx, b.constr_basis]; dsimp only [f']
    have hex : ∃ β : {α : T // α.1 ≠ α₀}, v β = v α := ⟨α, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), hlin.injective hex.choose_spec]
  have hφ_all : ∀ α ∈ T, φ (expToReal α) = φ (expToReal α₀) - L α₀ + L α := fun α hαT ↦ by
    by_cases hα : α = α₀; · subst hα; ring
    · have h := hφ_v ⟨⟨α, hαT⟩, hα⟩; simp only [v, map_sub] at h; linarith
  let y : σ → ℝ := fun i ↦ Real.exp (φ (Pi.single i (1 : ℝ)))
  have hy_eval : ∀ γ : σ →₀ ℕ, eval y (monomial γ 1) = Real.exp (φ (expToReal γ)) := fun γ ↦ by
    have hexp : expToReal γ = ∑ i ∈ γ.support, (γ i : ℝ) • Pi.single i (1 : ℝ) := by
      ext j
      simp only [expToReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj : j ∈ γ.support
      · rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hj h)]
        simp
      · rw [Finsupp.notMem_support_iff.mp hj, Nat.cast_zero, Finset.sum_eq_zero]
        intro i hi
        have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [hne]
    have hφγ : φ (expToReal γ) = ∑ i ∈ γ.support, (γ i : ℝ) * φ (Pi.single i 1) := by
      rw [hexp, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    rw [eval_monomial, one_mul, Finsupp.prod, hφγ, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_nat_mul _ _).symm
  let μ : ℝ := Real.exp (φ (expToReal α₀) - L α₀)
  refine ⟨y, μ, fun i ↦ Real.exp_pos _, Real.exp_pos _, fun α hαT ↦ ?_, ?_⟩
  · rw [hy_eval, hφ_all α hαT, Real.exp_add,
      Real.exp_log (div_pos (hT.circuitWeights_pos hαT) (hc α hαT))]
    have hca : c α ≠ 0 := (hc α hαT).ne'
    change c α * (μ * (w α / c α)) = μ * w α; field_simp
  · have hφβ : φ (expToReal β) = φ (expToReal α₀) - L α₀ + ∑ α ∈ T, w α * L α := by
      rw [← hT.sum_circuitWeights_smul, map_sum]
      have hsum : ∑ α ∈ T, φ (w α • expToReal α) =
          ∑ α ∈ T, (w α * (φ (expToReal α₀) - L α₀) + w α * L α) :=
        Finset.sum_congr rfl fun α hα ↦ by rw [map_smul, smul_eq_mul, hφ_all α hα]; ring
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, hT.sum_circuitWeights, one_mul]
    have hprod_L : Real.exp (∑ α ∈ T, w α * L α) = (circuitNumber c T β)⁻¹ := by
      rw [Real.exp_sum, circuitNumber_def, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun α hα ↦ by
        have hwα := hT.circuitWeights_pos hα; have hcα := hc α hα
        rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hwα hcα),
          ← Real.inv_rpow (div_pos hcα hwα).le, inv_div]
    rw [hy_eval, hφβ, Real.exp_add, hprod_L]
    have hpos : 0 < circuitNumber c T β := hT.circuitNumber_pos hc
    change circuitNumber c T β * (μ * (circuitNumber c T β)⁻¹) = μ; field_simp

private lemma pos_subharmonic_empty [DecidableEq σ] {M : Finset (σ →₀ ℚ)} {T : Finset (σ →₀ ℕ)}
    {v w : (σ →₀ ℚ) → (σ →₀ ℚ)}
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u)
    {f : (σ →₀ ℚ) → ℝ} (hf0 : ∀ u ∈ M \ T.image natVecToRat, 0 ≤ f u)
    (hsub : ∀ z ∈ M \ T.image natVecToRat,
      f z ≤ (1 / 2 : ℝ) * (∑ u ∈ M \ T.image natVecToRat, if v u = z then f u else 0) +
        (1 / 2 : ℝ) * (∑ u ∈ M \ T.image natVecToRat, if w u = z then f u else 0)) :
    ∀ u ∈ M \ T.image natVecToRat, f u = 0 := by
  let S := M \ T.image natVecToRat
  let B := S.filter (fun u ↦ 0 < f u)
  suffices hB : B = ∅ by
    intro u hu
    have hnot : u ∉ B := hB ▸ Finset.notMem_empty u
    rw [Finset.mem_filter] at hnot
    exact le_antisymm (not_lt.mp fun hgt ↦ hnot ⟨hu, hgt⟩) (hf0 u hu)
  by_contra hne
  have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hstep : ∀ u ∈ B, v u ∈ B ∧ w u ∈ B := by
    have hswap : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ),
        ∑ z ∈ B, ∑ u ∈ B, (if p u = z then f u else 0) =
          ∑ u ∈ B, if p u ∈ B then f u else 0 := fun p ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by
        by_cases hp : p u ∈ B
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, Finset.sum_eq_single (p u)]
          · simp
          · intro z _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hp h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          exact Finset.sum_eq_zero fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hz) hp
    have hrestrict : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ), ∀ z,
        ∑ u ∈ S, (if p u = z then f u else 0) = ∑ u ∈ B, (if p u = z then f u else 0) :=
      fun p z ↦ (Finset.sum_subset (Finset.filter_subset _ S) fun u hu hnu ↦ by
        have hu0 : f u = 0 := le_antisymm (not_lt.mp fun hgt ↦
          hnu (Finset.mem_filter.mpr ⟨hu, hgt⟩)) (hf0 u hu)
        simp [hu0]).symm
    have hsum_le : ∑ z ∈ B, f z ≤ ∑ u ∈ B,
        ((if v u ∈ B then (1 / 2 : ℝ) else 0) + (if w u ∈ B then (1 / 2 : ℝ) else 0)) * f u := by
      calc ∑ z ∈ B, f z
        _ ≤ ∑ z ∈ B, ((1 / 2 : ℝ) * (∑ u ∈ B, if v u = z then f u else 0) +
              (1 / 2 : ℝ) * (∑ u ∈ B, if w u = z then f u else 0)) :=
            Finset.sum_le_sum fun z hz ↦ by
              rw [← hrestrict v z, ← hrestrict w z]
              exact hsub z (Finset.mem_filter.mp hz).1
        _ = (1 / 2 : ℝ) * (∑ z ∈ B, ∑ u ∈ B, if v u = z then f u else 0) +
              (1 / 2 : ℝ) * (∑ z ∈ B, ∑ u ∈ B, if w u = z then f u else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * (∑ u ∈ B, if v u ∈ B then f u else 0) +
              (1 / 2 : ℝ) * (∑ u ∈ B, if w u ∈ B then f u else 0) := by rw [hswap v, hswap w]
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    by_contra! hnot
    rcases hnot with ⟨u₀, hu₀, hnu⟩
    have hlt : ∑ u ∈ B,
        ((if v u ∈ B then (1 / 2 : ℝ) else 0) + (if w u ∈ B then (1 / 2 : ℝ) else 0)) * f u <
        ∑ u ∈ B, f u := by
      refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨u₀, hu₀, ?_⟩
      · have : 0 ≤ f u := hf0 u (Finset.mem_filter.mp hu).1
        have : (if v u ∈ B then (1 / 2 : ℝ) else 0) + (if w u ∈ B then (1 / 2 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        nlinarith
      · have : 0 < f u₀ := (Finset.mem_filter.mp hu₀).2
        have : (if v u₀ ∈ B then (1 / 2 : ℝ) else 0) +
            (if w u₀ ∈ B then (1 / 2 : ℝ) else 0) < 1 := by
          by_cases hv : v u₀ ∈ B <;> by_cases hw : w u₀ ∈ B
          · exact absurd hw (hnu hv)
          · simp [hv, hw]; norm_num
          · simp [hv, hw]; norm_num
          · simp [hv, hw]
        nlinarith
    linarith
  let supp : Finset σ := B.biUnion fun u ↦ u.support ∪ (v u).support ∪ (w u).support
  let Φ : (σ →₀ ℚ) → ℝ := fun u ↦ ∑ i ∈ supp, (u i : ℝ) ^ 2
  obtain ⟨u₀, hu₀, hmax⟩ := B.exists_max_image Φ hB_ne
  obtain ⟨hvu₀, hwu₀⟩ := hstep u₀ hu₀
  have hmed_u₀ := hmed u₀ (Finset.mem_filter.mp hu₀).1
  have hsub_eq : ∀ i, ((v u₀ i : ℝ) ^ 2 + (w u₀ i : ℝ) ^ 2 - 2 * (u₀ i : ℝ) ^ 2) =
      (1 / 2 : ℝ) * ((v u₀ i : ℝ) - (w u₀ i : ℝ)) ^ 2 := fun i ↦ by
    have hi : (2 : ℝ) * (u₀ i : ℝ) = (v u₀ i : ℝ) + (w u₀ i : ℝ) := by
      exact_mod_cast DFunLike.congr_fun hmed_u₀.2.2.2 i
    linarith [show ((v u₀ i : ℝ) + (w u₀ i : ℝ)) ^ 2 = (2 * (u₀ i : ℝ)) ^ 2 by rw [hi]]
  have hex_i : ∃ i ∈ supp, (v u₀ i : ℝ) ≠ (w u₀ i : ℝ) := by
    have hne_fun : ∃ i, v u₀ i ≠ w u₀ i := by
      by_contra! hall; exact hmed_u₀.2.2.1 (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hne_fun
    refine ⟨i, Finset.mem_biUnion.mpr ⟨u₀, hu₀, ?_⟩, (Rat.cast_injective (α := ℝ)).ne hi⟩
    by_contra hnot
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
    exact hi (hnot.1.2.trans hnot.2.symm)
  obtain ⟨i₀, hi₀, hne₀⟩ := hex_i
  have hsum_pos : 0 < ∑ i ∈ supp, ((v u₀ i : ℝ) ^ 2 + (w u₀ i : ℝ) ^ 2 - 2 * (u₀ i : ℝ) ^ 2) :=
    Finset.sum_pos' (fun i _ ↦ by rw [hsub_eq i]; positivity)
      ⟨i₀, hi₀, by
        rw [hsub_eq i₀]
        exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₀))⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pos
  linarith [hmax (v u₀) hvu₀, hmax (w u₀) hwu₀]

private lemma exists_markov_chain_weights [DecidableEq σ] {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (hT : IsProperCircuitSupport T β) {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)}
    (hsub : T.image natVecToRat ⊆ M) (hβM : natVecToRat β ∈ M)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u) :
    ∃ γ : (σ →₀ ℚ) → ℝ,
      (∀ u, 0 ≤ γ u) ∧
      (∀ u ∉ M \ T.image natVecToRat, γ u = 0) ∧
      (∀ u ∈ M \ T.image natVecToRat,
        γ u = (if u = natVecToRat β then (1 : ℝ) else 0) +
          (1 / 2 : ℝ) * (∑ x ∈ M \ T.image natVecToRat, if v x = u then γ x else 0) +
          (1 / 2 : ℝ) * (∑ x ∈ M \ T.image natVecToRat, if w x = u then γ x else 0)) ∧
      (∀ α ∈ T,
        (1 / 2 : ℝ) * (∑ x ∈ M \ T.image natVecToRat, if v x = natVecToRat α then γ x else 0) +
          (1 / 2 : ℝ) * (∑ x ∈ M \ T.image natVecToRat, if w x = natVecToRat α then γ x else 0) =
          circuitWeights T β α) := by
  let S := M \ T.image natVecToRat
  let V := S → ℝ
  let T_lin : V →ₗ[ℝ] V :=
    { toFun := fun f z ↦ f z -
        (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z.1 then f u else 0) -
        (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z.1 then f u else 0)
      map_add' := fun f g ↦ by
        ext z
        have hsum : ∀ (p : (σ →₀ ℚ) → (σ →₀ ℚ)),
            (∑ u : S, if p u.1 = z.1 then f u + g u else 0) =
              (∑ u : S, if p u.1 = z.1 then f u else 0) +
                (∑ u : S, if p u.1 = z.1 then g u else 0) := fun p ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        change (f z + g z - (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z.1 then f u + g u else 0) -
          (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z.1 then f u + g u else 0)) =
          (f z - (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z.1 then f u else 0) -
            (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z.1 then f u else 0)) +
          (g z - (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z.1 then g u else 0) -
            (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z.1 then g u else 0))
        rw [hsum v, hsum w]; ring
      map_smul' := fun r f ↦ by
        ext z
        have hsum : ∀ (p : (σ →₀ ℚ) → (σ →₀ ℚ)),
            (∑ u : S, if p u.1 = z.1 then r * f u else 0) =
              r * (∑ u : S, if p u.1 = z.1 then f u else 0) := fun p ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        change (r * f z - (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z.1 then r * f u else 0) -
          (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z.1 then r * f u else 0)) =
          r * (f z - (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z.1 then f u else 0) -
            (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z.1 then f u else 0))
        rw [hsum v, hsum w]; ring }
  have hinj : Function.Injective T_lin := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let abs_f : (σ →₀ ℚ) → ℝ := fun u ↦ if h : u ∈ S then |f ⟨u, h⟩| else 0
    have habs_val : ∀ u (hu : u ∈ S), abs_f u = |f ⟨u, hu⟩| := fun u hu ↦ by
      dsimp only [abs_f]; split_ifs; rfl
    have h0 := pos_subharmonic_empty hmed (f := abs_f)
        (fun u hu ↦ by rw [habs_val u hu]; positivity) (fun z hz ↦ by
      have hfz := congrFun hf ⟨z, hz⟩
      change (f ⟨z, hz⟩ - (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z then f u else 0) -
        (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z then f u else 0)) = 0 at hfz
      have hsum_le : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ),
          |∑ u : S, if p u.1 = z then f u else 0| ≤
            ∑ u ∈ S, if p u = z then abs_f u else 0 := fun p ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
          (Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : p u.1 = z <;> simp [habs_val u.1 u.2, h]).trans
            (Finset.sum_attach S (fun u ↦ if p u = z then abs_f u else 0))
      have htri : |f ⟨z, hz⟩| ≤
          (1 / 2 : ℝ) * |∑ u : S, if v u.1 = z then f u else 0| +
            (1 / 2 : ℝ) * |∑ u : S, if w u.1 = z then f u else 0| := by
        rw [show f ⟨z, hz⟩ = (1 / 2 : ℝ) * (∑ u : S, if v u.1 = z then f u else 0) +
          (1 / 2 : ℝ) * (∑ u : S, if w u.1 = z then f u else 0) by linarith]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [habs_val z hz]
      linarith [hsum_le v, hsum_le w])
    ext ⟨u, hu⟩
    have hu0 := h0 u hu
    rw [habs_val u hu] at hu0
    exact abs_eq_zero.mp hu0
  let s₀ : V := fun z ↦ if z.1 = natVecToRat β then 1 else 0
  obtain ⟨γ_S, hγ_S⟩ := T_lin.surjective_of_injective hinj s₀
  let γ : (σ →₀ ℚ) → ℝ := fun u ↦ if h : u ∈ S then γ_S ⟨u, h⟩ else 0
  have hγ_val : ∀ u (hu : u ∈ S), γ u = γ_S ⟨u, hu⟩ := fun u hu ↦ by
    dsimp only [γ]; split_ifs; rfl
  have hγ_out : ∀ u, u ∉ S → γ u = 0 := fun u hu ↦ by
    dsimp only [γ]; split_ifs; rfl
  have hγ_eq : ∀ u ∈ S,
      γ u = (if u = natVecToRat β then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * (∑ x ∈ S, if v x = u then γ x else 0) +
        (1 / 2 : ℝ) * (∑ x ∈ S, if w x = u then γ x else 0) := fun u hu ↦ by
    have hz := congrFun hγ_S ⟨u, hu⟩
    change (γ_S ⟨u, hu⟩ - (1 / 2 : ℝ) * (∑ x : S, if v x.1 = u then γ_S x else 0) -
      (1 / 2 : ℝ) * (∑ x : S, if w x.1 = u then γ_S x else 0)) =
      (if u = natVecToRat β then (1 : ℝ) else 0) at hz
    have hsum : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ),
        (∑ x : S, if p x.1 = u then γ_S x else 0) = ∑ x ∈ S, if p x = u then γ x else 0 :=
      fun p ↦ (Finset.sum_congr rfl fun x _ ↦ by
        by_cases h : p x.1 = u <;> simp [hγ_val x.1 x.2, h]).trans
        (Finset.sum_attach S (fun x ↦ if p x = u then γ x else 0))
    rw [hsum v, hsum w] at hz
    rw [hγ_val u hu]
    linarith
  have hγ_nn : ∀ u, 0 ≤ γ u := by
    let neg_γ : (σ →₀ ℚ) → ℝ := fun u ↦ if u ∈ S then max (-γ u) 0 else 0
    have hneg_val : ∀ u (hu : u ∈ S), neg_γ u = max (-γ u) 0 := fun u hu ↦ by
      dsimp only [neg_γ]; split_ifs; rfl
    have hneg0 := pos_subharmonic_empty hmed (f := neg_γ)
        (fun u hu ↦ by rw [hneg_val u hu]; exact le_max_right _ _)
        (fun z hz ↦ by
      have hgz := hγ_eq z hz
      have h0_s : 0 ≤ (if z = natVecToRat β then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hle : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ),
          -(∑ u ∈ S, if p u = z then γ u else 0) ≤
            ∑ u ∈ S, if p u = z then neg_γ u else 0 := fun p ↦ by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun u hu ↦ by
          by_cases h : p u = z
          · simp [hneg_val u hu, h]
          · simp [h]
      have hnn_rhs : 0 ≤ (1 / 2 : ℝ) * (∑ u ∈ S, if v u = z then neg_γ u else 0) +
          (1 / 2 : ℝ) * (∑ u ∈ S, if w u = z then neg_γ u else 0) :=
        add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u hu ↦ by
            by_cases h : v u = z <;> simp [hneg_val u hu, h]))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u hu ↦ by
            by_cases h : w u = z <;> simp [hneg_val u hu, h]))
      have hbound : -γ z ≤ (1 / 2 : ℝ) * (∑ u ∈ S, if v u = z then neg_γ u else 0) +
          (1 / 2 : ℝ) * (∑ u ∈ S, if w u = z then neg_γ u else 0) := by
        linarith [hle v, hle w]
      rw [hneg_val z hz]
      exact max_le hbound hnn_rhs)
    intro u
    by_cases hu : u ∈ S
    · have h0 := hneg0 u hu
      rw [hneg_val u hu] at h0
      linarith [le_max_left (-γ u) 0]
    · rw [hγ_out u hu]
  let π : (σ →₀ ℚ) → ℝ := fun z ↦
    (1 / 2 : ℝ) * (∑ x ∈ S, if v x = z then γ x else 0) +
      (1 / 2 : ℝ) * (∑ x ∈ S, if w x = z then γ x else 0)
  have hβS : natVecToRat β ∈ S := Finset.mem_sdiff.mpr ⟨hβM, fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨α, hα, heq⟩
    exact hT.2 ((natVecToRat_injective heq) ▸ hα)⟩
  have hdisj : Disjoint (T.image natVecToRat) S :=
    Finset.disjoint_right.mpr fun z hzS hzT ↦ (Finset.mem_sdiff.mp hzS).2 hzT
  have hunion : T.image natVecToRat ∪ S = M := Finset.union_sdiff_of_subset hsub
  have hbal : ∀ z ∈ M, (if z = natVecToRat β then (1 : ℝ) else 0) + π z =
      (if z ∈ S then γ z else 0) + (if z ∈ T.image natVecToRat then π z else 0) := by
    intro z hz
    by_cases hzS : z ∈ S
    · have hzT : z ∉ T.image natVecToRat := Finset.disjoint_right.mp hdisj hzS
      simp only [hzS, hzT, ite_true, ite_false, add_zero, hγ_eq z hzS, π]; ring
    · have hzT : z ∈ T.image natVecToRat := by
        rw [← hunion, Finset.mem_union] at hz; exact hz.resolve_right hzS
      have hneβ : z ≠ natVecToRat β := fun h ↦ hzS (h ▸ hβS)
      simp [hzS, hzT, hneβ]
  have hπ1 : ∑ α ∈ T, π (natVecToRat α) = 1 := by
    have hM_sum := Finset.sum_congr rfl hbal
    have hleft : ∑ z ∈ M, (if z = natVecToRat β then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hβM h]
    have hright1 : ∑ z ∈ M, (if z ∈ S then γ z else 0) = ∑ x ∈ S, γ x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.sdiff_subset]
    have hright2 : ∑ z ∈ M, (if z ∈ T.image natVecToRat then π z else 0) =
        ∑ z ∈ T.image natVecToRat, π z := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have hπ_M : ∑ z ∈ M, π z = ∑ x ∈ S, γ x := by
      simp only [π, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ), (∀ x ∈ S, p x ∈ M) →
          ∑ z ∈ M, ∑ x ∈ S, (if p x = z then γ x else 0) = ∑ x ∈ S, γ x := fun p hp ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [hp x hx]
      rw [hswap v (fun x hx ↦ (hmed x hx).1), hswap w (fun x hx ↦ (hmed x hx).2.1)]
      ring
    rw [Finset.sum_add_distrib, hleft, hπ_M, Finset.sum_add_distrib, hright1, hright2] at hM_sum
    have hT_eq : ∑ z ∈ T.image natVecToRat, π z = ∑ α ∈ T, π (natVecToRat α) :=
      Finset.sum_image fun _ _ _ _ h ↦ natVecToRat_injective h
    linarith
  have hπ_comb : ∑ α ∈ T, π (natVecToRat α) • expToReal α = expToReal β := by
    ext c
    have hM_sum : ∑ z ∈ M, (((if z = natVecToRat β then (1 : ℝ) else 0) + π z) * (z c : ℝ)) =
        ∑ z ∈ M, (((if z ∈ S then γ z else 0) + (if z ∈ T.image natVecToRat then π z else 0)) *
          (z c : ℝ)) := Finset.sum_congr rfl fun z hz ↦ by rw [hbal z hz]
    have hleft : ∑ z ∈ M, (if z = natVecToRat β then (1 : ℝ) else 0) * (z c : ℝ) =
        expToReal β c := by
      have hite : ∀ z ∈ M, (if z = natVecToRat β then (1 : ℝ) else 0) * (z c : ℝ) =
          if z = natVecToRat β then expToReal β c else 0 := fun z _ ↦ by
        split_ifs with h
        · subst h; simp [natVecToRat_apply]
        · simp
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hβM h]
    have hright1 : ∑ z ∈ M, (if z ∈ S then γ z else 0) * (z c : ℝ) =
        ∑ x ∈ S, γ x * (x c : ℝ) := by
      have hite : ∀ z ∈ M, (if z ∈ S then γ z else 0) * (z c : ℝ) =
          if z ∈ S then γ z * (z c : ℝ) else 0 := fun z _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.sdiff_subset]
    have hright2 : ∑ z ∈ M, (if z ∈ T.image natVecToRat then π z else 0) * (z c : ℝ) =
        ∑ α ∈ T, π (natVecToRat α) * expToReal α c := by
      have hite : ∀ z ∈ M, (if z ∈ T.image natVecToRat then π z else 0) * (z c : ℝ) =
          if z ∈ T.image natVecToRat then π z * (z c : ℝ) else 0 := fun z _ ↦ by
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hsub,
        Finset.sum_image (fun _ _ _ _ h ↦ natVecToRat_injective h)]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [natVecToRat_apply]
    have hπ_M : ∑ z ∈ M, π z * (z c : ℝ) = ∑ x ∈ S, γ x * (x c : ℝ) := by
      have hsplit : ∑ z ∈ M, π z * (z c : ℝ) =
          (1 / 2 : ℝ) * (∑ z ∈ M, ∑ x ∈ S, (if v x = z then γ x * (v x c : ℝ) else 0)) +
            (1 / 2 : ℝ) * (∑ z ∈ M, ∑ x ∈ S, (if w x = z then γ x * (w x c : ℝ) else 0)) := by
        simp only [π, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        congr 2 <;> refine Finset.sum_congr rfl fun z _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by
            split_ifs with h <;> simp [h]
      have hswap : ∀ p : (σ →₀ ℚ) → (σ →₀ ℚ), (∀ x ∈ S, p x ∈ M) →
          ∑ z ∈ M, ∑ x ∈ S, (if p x = z then γ x * (p x c : ℝ) else 0) =
            ∑ x ∈ S, γ x * (p x c : ℝ) := fun p hp ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [hp x hx]
      rw [hsplit, hswap v (fun x hx ↦ (hmed x hx).1), hswap w (fun x hx ↦ (hmed x hx).2.1),
        ← mul_add, ← Finset.sum_add_distrib]
      have hpair : ∑ x ∈ S, (γ x * (v x c : ℝ) + γ x * (w x c : ℝ)) =
          2 * ∑ x ∈ S, γ x * (x c : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_eq : (v x c : ℝ) + (w x c : ℝ) = 2 * (x c : ℝ) := by
          exact_mod_cast (DFunLike.congr_fun (hmed x hx).2.2.2 c).symm
        calc γ x * (v x c : ℝ) + γ x * (w x c : ℝ) = γ x * ((v x c : ℝ) + (w x c : ℝ)) := by ring
          _ = γ x * (2 * (x c : ℝ)) := by rw [hx_eq]
          _ = 2 * (γ x * (x c : ℝ)) := by ring
      rw [hpair]; ring
    simp only [add_mul, Finset.sum_add_distrib] at hM_sum
    rw [hleft, hπ_M, hright1, hright2] at hM_sum
    have hsum_apply : (∑ α ∈ T, π (natVecToRat α) • expToReal α) c =
        ∑ α ∈ T, π (natVecToRat α) * expToReal α c := by
      simp [Finset.sum_apply]
    rw [hsum_apply]
    linarith
  refine ⟨γ, hγ_nn, hγ_out, hγ_eq, fun α hα ↦ ?_⟩
  change π (natVecToRat α) = circuitWeights T β α
  exact hT.1.eq_circuitWeights_of_affineCombination hπ1 hπ_comb hα

/-- Every two-term binomial square `(a x^γ - b x^δ)^2` lies in `soncCone σ`. -/
theorem binomSq_mem_soncCone (a b : ℝ) (γ δ : σ →₀ ℕ) :
    (C a * monomial γ 1 - C b * monomial δ 1) ^ 2 ∈ soncCone σ := by
  classical
  have hexp : (C a * monomial γ 1 - C b * monomial δ 1) ^ 2 =
      C (a ^ 2) * monomial (2 • γ) 1 + C (b ^ 2) * monomial (2 • δ) 1 -
        C (2 * a * b) * monomial (γ + δ) 1 := by
    rw [sub_sq, mul_pow, mul_pow, ← C_pow, ← C_pow, monomial_pow, monomial_pow, one_pow]
    have hmul : 2 * (C a * monomial γ 1) * (C b * monomial δ 1) =
        C (2 * a * b) * monomial (γ + δ) 1 := by
      have hc : (2 : MvPolynomial σ ℝ) = C 2 := (map_ofNat C 2).symm
      rw [hc]
      calc C 2 * (C a * monomial γ 1) * (C b * monomial δ 1)
        _ = (C 2 * C a * C b) * (monomial γ 1 * monomial δ 1) := by ring
        _ = C (2 * a * b) * monomial (γ + δ) 1 := by
            rw [← C_mul, ← C_mul, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul]; ring
  rw [hexp]
  by_cases hgd : γ = δ
  · subst hgd
    have h2 : γ + γ = 2 • γ := (two_smul ℕ γ).symm
    rw [h2]
    have hcomb : C (a ^ 2) * monomial (2 • γ) 1 + C (b ^ 2) * monomial (2 • γ) 1 -
        C (2 * a * b) * monomial (2 • γ) 1 = C ((a - b) ^ 2) * monomial (2 • γ) 1 := by
      rw [show (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b by ring, C_sub, C_add]; ring
    rw [hcomb]
    exact subset_soncCone (isNonnegCircuit_monomial (sq_nonneg _)
      (fun i ↦ by simp [Finsupp.smul_apply]))
  · by_cases hab : a = 0 ∨ b = 0
    · rcases hab with rfl | rfl
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, C_0, zero_mul,
          zero_add, mul_zero, sub_zero]
        exact subset_soncCone (isNonnegCircuit_monomial (sq_nonneg _)
          (fun i ↦ by simp [Finsupp.smul_apply]))
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, C_0, zero_mul,
          add_zero, mul_zero, sub_zero]
        exact subset_soncCone (isNonnegCircuit_monomial (sq_nonneg _)
          (fun i ↦ by simp [Finsupp.smul_apply]))
    · push Not at hab
      let T : Finset (σ →₀ ℕ) := {2 • γ, 2 • δ}
      have h2ne : 2 • γ ≠ 2 • δ := fun h ↦ hgd (by
        ext i; have := DFunLike.congr_fun h i; simp [Finsupp.smul_apply] at this; omega)
      let β := γ + δ
      have hT : IsCircuitSupport T β := by
        have hev : ∀ α ∈ T, EvenExponent α := fun α hα ↦ by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hα
          rcases hα with rfl | rfl <;> intro i <;> simp [Finsupp.smul_apply]
        have haff : AffineIndependent ℝ (fun α : T ↦ expToReal α.1) := by
          rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨2 • γ, Finset.mem_insert_self _ _⟩]
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          simp only [vsub_eq_sub] at hg
          have hsub_ne : (i : {x : T // x ≠ ⟨2 • γ, Finset.mem_insert_self _ _⟩}).1.1 = 2 • δ := by
            have := i.1.2
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (fun h ↦ i.2 (Subtype.ext h))
          have hi_uniq : ∀ j : {x : T // x ≠ ⟨2 • γ, Finset.mem_insert_self _ _⟩}, j = i := by
            intro j
            apply Subtype.ext; apply Subtype.ext
            have hj := j.1.2
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
            rw [hsub_ne]; exact hj.resolve_left (fun h ↦ j.2 (Subtype.ext h))
          have hsum_s : (∑ j, g j • (expToReal j.1.1 - expToReal (2 • γ))) =
              g i • (expToReal (2 • δ) - expToReal (2 • γ)) := by
            rw [Finset.sum_eq_single i (fun j _ hj ↦ absurd (hi_uniq j) hj)
              (fun h ↦ absurd (Finset.mem_univ i) h), hsub_ne]
          rw [hsum_s] at hg
          have hne_r : expToReal (2 • δ) - expToReal (2 • γ) ≠ 0 := by
            intro h0; exact h2ne.symm (expToReal_injective (sub_eq_zero.mp h0))
          exact (smul_eq_zero.mp hg).resolve_right hne_r
        let w : (σ →₀ ℕ) → ℝ := fun _ ↦ 1 / 2
        have hw1 : ∑ α ∈ T, w α = 1 := by simp [T, Finset.sum_pair h2ne, w]; ring
        have hwβ : ∑ α ∈ T, w α • expToReal α = expToReal β := by
          rw [Finset.sum_pair h2ne]
          ext i; simp [w, β, two_smul]; ring
        refine ⟨⟨hev, haff⟩, w, fun α hα ↦ by simp [w], hw1, hwβ⟩
      let c : (σ →₀ ℕ) → ℝ := fun α ↦ if α = 2 • γ then a ^ 2 else b ^ 2
      have hc : ∀ α ∈ T, 0 < c α := fun α hα ↦ by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hα
        rcases hα with rfl | rfl
        · simp [c, sq_pos_of_ne_zero hab.1]
        · simp [c, h2ne.symm, sq_pos_of_ne_zero hab.2]
      have hpoly : C (a ^ 2) * monomial (2 • γ) 1 + C (b ^ 2) * monomial (2 • δ) 1 -
          C (2 * a * b) * monomial β 1 = circuitPoly c T (2 * a * b) β := by
        rw [circuitPoly_def, Finset.sum_pair h2ne]
        simp [c, h2ne.symm]
      have hw2γ : circuitWeights T β (2 • γ) = 1 / 2 :=
        (hT.eq_circuitWeights_of_affineCombination (w := fun _ ↦ 1 / 2)
          (by simp [T, Finset.sum_pair h2ne]; ring)
          (by rw [Finset.sum_pair h2ne]; ext i; simp [β, two_smul]; ring)
          (Finset.mem_insert_self _ _)).symm
      have hw2δ : circuitWeights T β (2 • δ) = 1 / 2 :=
        (hT.eq_circuitWeights_of_affineCombination (w := fun _ ↦ 1 / 2)
          (by simp [T, Finset.sum_pair h2ne]; ring)
          (by rw [Finset.sum_pair h2ne]; ext i; simp [β, two_smul]; ring)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm
      have hnum : circuitNumber c T β = 2 * |a| * |b| := by
        rw [circuitNumber_def, Finset.prod_pair h2ne, hw2γ, hw2δ]
        simp only [c, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h2ne.symm]
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        simp only [div_eq_mul_inv, one_mul, inv_inv]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
        have hsqrt2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc |a| * √2 * (|b| * √2) = (√2 * √2) * |a| * |b| := by ring
          _ = 2 * |a| * |b| := by rw [hsqrt2]
      have hbound : |2 * a * b| ≤ circuitNumber c T β := by
        rw [hnum, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hpoly]
      refine subset_soncCone (isNonnegCircuit_circuitPoly hT hc ?_)
      split_ifs
      · exact (le_abs_self _).trans hbound
      · exact hbound

/-- Scaling a `2 × 2` PSD quadratic form onto natural exponents lifts to `soncCone σ`. -/
theorem scaleRatPoly_ratQuadraticForm (r : ℕ)
    (Q : Matrix.SymmFrobenius (Fin 2)) (hQ : Q ∈ ProperCone.psdCone (Fin 2))
    (γ δ : σ →₀ ℚ) (γ' δ' : σ →₀ ℕ)
    (hγ : (r : ℚ) • γ = natVecToRat γ') (hδ : (r : ℚ) • δ = natVecToRat δ') :
    ∃ g ∈ soncCone σ,
      scaleRatPoly (r : ℚ) (ratQuadraticForm Q γ δ) = mvToRatPoly g := by
  classical
  obtain ⟨a₁, b₁, a₂, b₂, hQ_eq⟩ := ratQuadraticForm_eq_add_ratBinomSq_of_mem_psdCone hQ γ δ
  let f₁ : MvPolynomial σ ℝ := (C a₁ * monomial γ' 1 - C b₁ * monomial δ' 1) ^ 2
  let f₂ : MvPolynomial σ ℝ := (C a₂ * monomial γ' 1 - C b₂ * monomial δ' 1) ^ 2
  have hscale : ∀ a b : ℝ, scaleRatPoly (r : ℚ) (ratBinomSq a b γ δ) =
      mvToRatPoly ((C a * monomial γ' 1 - C b * monomial δ' 1) ^ 2) := fun a b ↦ by
    rw [ratBinomSq_def, map_pow, map_sub, scaleRatPoly_single, scaleRatPoly_single, hγ, hδ,
      map_pow, map_sub, map_mul, map_mul, mvToRatPoly_C, mvToRatPoly_C,
      mvToRatPoly_monomial, mvToRatPoly_monomial]
    simp [AddMonoidAlgebra.single_mul_single]
  refine ⟨f₁ + f₂, (soncCone σ).add_mem (binomSq_mem_soncCone a₁ b₁ γ' δ')
    (binomSq_mem_soncCone a₂ b₂ γ' δ'), ?_⟩
  rw [hQ_eq, map_add, map_add, hscale a₁ b₁, hscale a₂ b₂]

private lemma coeff_sum_single {ι : Type*} [DecidableEq σ] (s : Finset ι) (k : ι → σ →₀ ℚ)
    (val : ι → ℝ) (z : σ →₀ ℚ) :
    (∑ i ∈ s, AddMonoidAlgebra.single (k i) (val i)).coeff z =
      ∑ i ∈ s, if k i = z then val i else 0 := by
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Forward Markov-chain SOBS construction for nonnegative proper circuit polynomials. -/
theorem circuitPoly_sobs_equiv_forward [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} {c : (σ →₀ ℕ) → ℝ} {d : ℝ}
    (hT : IsProperCircuitSupport T β) (hc : ∀ α ∈ T, 0 < c α)
    (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β))
    (hcond : ¬EvenExponent β ∨ 0 ≤ d)
    {M : Finset (σ →₀ ℚ)} {v w : (σ →₀ ℚ) → (σ →₀ ℚ)}
    (hsub : T.image natVecToRat ⊆ M) (hβM : natVecToRat β ∈ M)
    (hmed : ∀ u ∈ M \ T.image natVecToRat,
      v u ∈ M ∧ w u ∈ M ∧ v u ≠ w u ∧ (2 : ℚ) • u = v u + w u)
    (havoid : d < 0 → ∀ u ∈ M \ T.image natVecToRat,
      v u ≠ natVecToRat β ∧ w u ≠ natVecToRat β) :
    (∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
      (∀ α ∈ T, 0 ≤ e α) ∧
      mvToRatPoly (circuitPoly c T d β) =
        (∑ u ∈ M \ T.image natVecToRat,
          ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
        ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α)) ∧
    (∃ Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2),
      (∀ u ∈ M \ T.image natVecToRat, Q u ∈ ProperCone.psdCone (Fin 2)) ∧
      mvToRatPoly (circuitPoly c T d β) =
        ∑ u ∈ M \ T.image natVecToRat,
          ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) := by
  let S := M \ T.image natVecToRat
  obtain ⟨γ, hγ_nn, hγ_out, hγ_eq, hγ_T⟩ := exists_markov_chain_weights hT hsub hβM hmed
  have hS_step : ∃ (a b : (σ →₀ ℚ) → ℝ) (e : (σ →₀ ℕ) → ℝ),
      (∀ α ∈ T, 0 ≤ e α) ∧
      mvToRatPoly (circuitPoly c T d β) =
        (∑ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) +
        ∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α) := by
    by_cases hd0 : d = 0
    · refine ⟨0, 0, c, fun α hα ↦ (hc α hα).le, ?_⟩
      simp only [Pi.zero_apply, ratBinomSq_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, AddMonoidAlgebra.single_zero, add_zero, sub_zero,
        Finset.sum_const_zero, zero_add]
      rw [circuitPoly_def, hd0, C_0, zero_mul, sub_zero, map_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [map_mul, mvToRatPoly_C, mvToRatPoly_monomial]; simp
    · have hd_le : |d| ≤ circuitNumber c T β := by
        have hcrit := (circuitPoly_nonneg_iff hT.1 hc d).mp hnonneg
        split_ifs at hcrit with hβev
        · have hdnn : 0 ≤ d := hcond.resolve_left (fun h ↦ h hβev)
          rwa [abs_of_nonneg hdnn]
        · exact hcrit
      let Θ := circuitNumber c T β
      have hΘ : 0 < Θ := hT.1.circuitNumber_pos hc
      let t : ℝ := |d| / Θ
      have ht_nn : 0 ≤ t := div_nonneg (abs_nonneg d) hΘ.le
      have ht_le : t ≤ 1 := (div_le_one hΘ).mpr hd_le
      obtain ⟨y, μ, hy_pos, hμ_pos, hy_T, hy_β⟩ := exists_pos_scaling_of_circuit hT.1 hc
      let p_rat : (σ →₀ ℚ) → ℝ := fun z ↦ ∏ i ∈ z.support, y i ^ (z i : ℝ)
      have hp_pos : ∀ z, 0 < p_rat z := fun z ↦ rpowProd_pos hy_pos z
      have hp_half : ∀ z : σ →₀ ℚ, p_rat ((1 / 2 : ℚ) • z) ^ 2 = p_rat z := fun z ↦ by
        rw [sq, ← rpowProd_add hy_pos, show (1 / 2 : ℚ) • z + (1 / 2 : ℚ) • z = z by
          ext i; simp; ring]
      have hp_mid : ∀ u ∈ S,
          p_rat ((1 / 2 : ℚ) • v u) * p_rat ((1 / 2 : ℚ) • w u) = p_rat u := fun u hu ↦ by
        have hmid_eq : (1 / 2 : ℚ) • v u + (1 / 2 : ℚ) • w u = u := by
          ext i
          have h2u := DFunLike.congr_fun (hmed u hu).2.2.2 i
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2u ⊢
          calc (1 / 2 : ℚ) * v u i + (1 / 2 : ℚ) * w u i =
                (1 / 2 : ℚ) * (v u i + w u i) := by ring
            _ = (1 / 2 : ℚ) * (2 * u i) := by rw [← h2u]
            _ = u i := by ring
        rw [← rpowProd_add hy_pos, hmid_eq]
      let sign_d : ℝ := if 0 ≤ d then 1 else -1
      have hsign_sq : sign_d ^ 2 = 1 := by dsimp only [sign_d]; split_ifs <;> norm_num
      have hsign_abs : sign_d * |d| = d := by
        dsimp only [sign_d]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      let a : (σ →₀ ℚ) → ℝ := fun u ↦ √(t * μ * γ u / (2 * p_rat (v u)))
      let b : (σ →₀ ℚ) → ℝ := fun u ↦
        (if u = natVecToRat β then sign_d else 1) * √(t * μ * γ u / (2 * p_rat (w u)))
      let e : (σ →₀ ℕ) → ℝ := fun α ↦ (1 - t) * c α
      refine ⟨a, b, e, fun α hα ↦ mul_nonneg (sub_nonneg.mpr ht_le) (hc α hα).le, ?_⟩
      have ha_sq : ∀ u, a u ^ 2 = t * μ * γ u / (2 * p_rat (v u)) := fun u ↦
        Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg ht_nn hμ_pos.le) (hγ_nn u))
          (mul_pos (by norm_num) (hp_pos (v u))).le)
      have hb_sq : ∀ u, b u ^ 2 = t * μ * γ u / (2 * p_rat (w u)) := fun u ↦ by
        have hsq : (if u = natVecToRat β then sign_d else 1) ^ 2 = 1 := by
          split_ifs
          · exact hsign_sq
          · norm_num
        rw [mul_pow, hsq, one_mul]
        exact Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg ht_nn hμ_pos.le) (hγ_nn u))
          (mul_pos (by norm_num) (hp_pos (w u))).le)
      have hab_cross : ∀ u ∈ S,
          2 * a u * b u = (if u = natVecToRat β then sign_d else 1) * (t * μ * γ u / p_rat u) :=
        fun u hu ↦ by
        have hv_pos := hp_pos (v u)
        have hw_pos := hp_pos (w u)
        have hnum_nn : 0 ≤ t * μ * γ u := mul_nonneg (mul_nonneg ht_nn hμ_pos.le) (hγ_nn u)
        have hmul_eq : √(t * μ * γ u / (2 * p_rat (v u))) *
            √(t * μ * γ u / (2 * p_rat (w u))) = t * μ * γ u / (2 * p_rat u) := by
          rw [← Real.sqrt_mul (div_nonneg hnum_nn (mul_pos (by norm_num) hv_pos).le)]
          have hsq : (t * μ * γ u / (2 * p_rat (v u))) * (t * μ * γ u / (2 * p_rat (w u))) =
              (t * μ * γ u / (2 * p_rat u)) ^ 2 := by
            have hmid : p_rat (v u) * p_rat (w u) = p_rat u ^ 2 := by
              rw [← hp_half (v u), ← hp_half (w u), ← mul_pow, hp_mid u hu]
            calc (t * μ * γ u / (2 * p_rat (v u))) * (t * μ * γ u / (2 * p_rat (w u)))
              _ = (t * μ * γ u) ^ 2 / (4 * (p_rat (v u) * p_rat (w u))) := by ring
              _ = (t * μ * γ u) ^ 2 / (4 * p_rat u ^ 2) := by rw [hmid]
              _ = (t * μ * γ u / (2 * p_rat u)) ^ 2 := by ring
          rw [hsq, Real.sqrt_sq (div_nonneg hnum_nn (mul_pos (by norm_num) (hp_pos u)).le)]
        calc 2 * a u * b u
          _ = 2 * (if u = natVecToRat β then sign_d else 1) *
              (√(t * μ * γ u / (2 * p_rat (v u))) * √(t * μ * γ u / (2 * p_rat (w u)))) := by
              dsimp only [a, b]; ring
          _ = 2 * (if u = natVecToRat β then sign_d else 1) *
              (t * μ * γ u / (2 * p_rat u)) := by rw [hmul_eq]
          _ = (if u = natVecToRat β then sign_d else 1) * (t * μ * γ u / p_rat u) := by ring
      have hexp_lhs : mvToRatPoly (circuitPoly c T d β) =
          (∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (c α)) -
            AddMonoidAlgebra.single (natVecToRat β) d := by
        rw [circuitPoly_def, map_sub, map_sum, map_mul, mvToRatPoly_C, mvToRatPoly_monomial]
        simp [AddMonoidAlgebra.single_mul_single]
      have hsum_single : (∑ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u)) =
          ∑ z ∈ M, AddMonoidAlgebra.single z
            ((1 / 2 : ℝ) * (∑ u ∈ S, if v u = z then t * μ * γ u / p_rat z else 0) +
              (1 / 2 : ℝ) * (∑ u ∈ S, if w u = z then t * μ * γ u / p_rat z else 0) -
              (if z ∈ S then (if z = natVecToRat β then sign_d else 1) * (t * μ * γ z / p_rat z)
                else 0)) := by
        have hstep : ∀ u ∈ S, ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) =
            AddMonoidAlgebra.single (v u) ((1 / 2 : ℝ) * (t * μ * γ u / p_rat (v u))) +
            AddMonoidAlgebra.single (w u) ((1 / 2 : ℝ) * (t * μ * γ u / p_rat (w u))) -
            AddMonoidAlgebra.single u
              ((if u = natVecToRat β then sign_d else 1) * (t * μ * γ u / p_rat u)) :=
          fun u hu ↦ by
            rw [ratBinomSq_eq, ha_sq u, hb_sq u, hab_cross u hu,
              show 2 • ((1 / 2 : ℚ) • v u) = v u by ext i; simp [two_smul]; ring,
              show 2 • ((1 / 2 : ℚ) • w u) = w u by ext i; simp [two_smul]; ring,
              show (1 / 2 : ℚ) • v u + (1 / 2 : ℚ) • w u = u by
                ext i; have h := DFunLike.congr_fun (hmed u hu).2.2.2 i
                simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h ⊢; linarith,
              show t * μ * γ u / (2 * p_rat (v u)) = (1 / 2 : ℝ) * (t * μ * γ u / p_rat (v u)) by
                ring,
              show t * μ * γ u / (2 * p_rat (w u)) = (1 / 2 : ℝ) * (t * μ * γ u / p_rat (w u)) by
                ring]
        rw [Finset.sum_congr rfl hstep]
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← AddMonoidAlgebra.single_neg]
        have hM_part : ∀ (p : (σ →₀ ℚ) → (σ →₀ ℚ)) (f : (σ →₀ ℚ) → ℝ),
            (∀ u ∈ S, p u ∈ M) →
            (∑ u ∈ S, AddMonoidAlgebra.single (p u) (f u)) =
              ∑ z ∈ M, AddMonoidAlgebra.single z (∑ u ∈ S, if p u = z then f u else 0) :=
          fun p f hp ↦ by
            have heach : ∀ u ∈ S, AddMonoidAlgebra.single (p u) (f u) =
                ∑ z ∈ M, AddMonoidAlgebra.single z (if p u = z then f u else 0) := fun u hu ↦ by
              rw [Finset.sum_eq_single (p u)]
              · simp
              · intro z _ hz; simp [hz.symm]
              · intro h; exact absurd (hp u hu) h
            rw [Finset.sum_congr rfl heach, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            clear heach
            induction S using Finset.induction_on with
            | empty => simp
            | @insert u s hu ih =>
              rw [Finset.sum_insert hu, Finset.sum_insert hu, ih, AddMonoidAlgebra.single_add]
        have hS_part : (∑ u ∈ S, AddMonoidAlgebra.single u
            (-((if u = natVecToRat β then sign_d else 1) * (t * μ * γ u / p_rat u)))) =
            ∑ z ∈ M, AddMonoidAlgebra.single z
              (-(if z ∈ S then (if z = natVecToRat β then sign_d else 1) *
                (t * μ * γ z / p_rat z) else 0)) := by
          have hsub_S : S ⊆ M := Finset.sdiff_subset
          rw [← Finset.sum_subset hsub_S fun z _ hz ↦ by simp [hz]]
          exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
        rw [hM_part v (fun u ↦ (1 / 2 : ℝ) * (t * μ * γ u / p_rat (v u)))
              (fun u hu ↦ (hmed u hu).1),
          hM_part w (fun u ↦ (1 / 2 : ℝ) * (t * μ * γ u / p_rat (w u)))
              (fun u hu ↦ (hmed u hu).2.1),
          hS_part, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
        congr 1
        have hvz : (∑ u ∈ S, if v u = z then (1 / 2 : ℝ) * (t * μ * γ u / p_rat (v u)) else 0) =
            (1 / 2 : ℝ) * (∑ u ∈ S, if v u = z then t * μ * γ u / p_rat z else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs with h <;> simp [h]
        have hwz : (∑ u ∈ S, if w u = z then (1 / 2 : ℝ) * (t * μ * γ u / p_rat (w u)) else 0) =
            (1 / 2 : ℝ) * (∑ u ∈ S, if w u = z then t * μ * γ u / p_rat z else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs with h <;> simp [h]
        rw [hvz, hwz]
      rw [hexp_lhs, hsum_single]
      ext z
      classical
      have hM_coeff : (∑ u ∈ M, AddMonoidAlgebra.single u
          ((1 / 2 : ℝ) * (∑ x ∈ S, if v x = u then t * μ * γ x / p_rat u else 0) +
            (1 / 2 : ℝ) * (∑ x ∈ S, if w x = u then t * μ * γ x / p_rat u else 0) -
            (if u ∈ S then (if u = natVecToRat β then sign_d else 1) *
              (t * μ * γ u / p_rat u) else 0))).coeff z =
          if z ∈ M then
            (1 / 2 : ℝ) * (∑ x ∈ S, if v x = z then t * μ * γ x / p_rat z else 0) +
              (1 / 2 : ℝ) * (∑ x ∈ S, if w x = z then t * μ * γ x / p_rat z else 0) -
              (if z ∈ S then (if z = natVecToRat β then sign_d else 1) *
                (t * μ * γ z / p_rat z) else 0)
          else 0 := by
        rw [coeff_sum_single]
        by_cases hzM : z ∈ M
        · rw [Finset.sum_eq_single z (fun u _ hne ↦ by simp [hne]) (fun h ↦ absurd hzM h)]
          simp [hzM]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzM]
          exact Finset.sum_eq_zero fun u hu ↦ by
            have hne : u ≠ z := fun h ↦ hzM (h ▸ hu)
            simp [hne]
      have hT_coeff : ∀ f : (σ →₀ ℕ) → ℝ,
          (∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (f α)).coeff z =
            if h : ∃ α ∈ T, natVecToRat α = z then f h.choose else 0 := fun f ↦ by
        rw [coeff_sum_single]
        by_cases hzT : ∃ α ∈ T, natVecToRat α = z
        · obtain ⟨α₀, hα₀, hα₀z⟩ := hzT
          rw [Finset.sum_eq_single α₀
            (fun α _ hne ↦ by
              have hnz : natVecToRat α ≠ z := fun h ↦
                hne (natVecToRat_injective (h.trans hα₀z.symm))
              simp [hnz])
            (fun h ↦ absurd hα₀ h)]
          have hex : ∃ α ∈ T, natVecToRat α = z := ⟨α₀, hα₀, hα₀z⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hα₀z h,
            dite_eq_left_of_eq_true (eq_true hex)]
          congr 1
          exact natVecToRat_injective (hex.choose_spec.2.trans hα₀z.symm).symm
        · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hzT]
          exact Finset.sum_eq_zero fun α hα ↦ by
            have hnz : natVecToRat α ≠ z := fun h ↦ hzT ⟨α, hα, h⟩
            simp [hnz]
      change (∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (c α)).coeff z -
          (AddMonoidAlgebra.single (natVecToRat β) d).coeff z =
          (∑ z ∈ M, AddMonoidAlgebra.single z _).coeff z +
            (∑ α ∈ T, AddMonoidAlgebra.single (natVecToRat α) (e α)).coeff z
      rw [hM_coeff, hT_coeff c, hT_coeff e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [eq_comm (a := natVecToRat β)]
      have hfactor : ∀ (p : (σ →₀ ℚ) → (σ →₀ ℚ)),
          (∑ x ∈ S, if p x = z then t * μ * γ x / p_rat z else 0) =
            (t * μ / p_rat z) * (∑ x ∈ S, if p x = z then γ x else 0) := fun p ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
      rw [hfactor v, hfactor w]
      by_cases hzM : z ∈ M
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzM h]
        by_cases hzS : z ∈ S
        · have hzT_not : ¬∃ α ∈ T, natVecToRat α = z := fun ⟨α, hα, hαz⟩ ↦
            (Finset.mem_sdiff.mp hzS).2 (Finset.mem_image.mpr ⟨α, hα, hαz⟩)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hzS h,
            dite_eq_right_iff.mpr fun h ↦ absurd h hzT_not,
            dite_eq_right_iff.mpr fun h ↦ absurd h hzT_not, add_zero]
          by_cases hzβ : z = natVecToRat β
          · subst hzβ
            simp only [ite_true]
            have hγβ := hγ_eq (natVecToRat β) hzS
            simp only [ite_true] at hγβ
            have hpβ_eq : p_rat (natVecToRat β) = eval y (monomial β 1) := rpowProd_natVecToRat β
            have htμ_val : t * μ / p_rat (natVecToRat β) = |d| := by
              rw [hpβ_eq, ← hy_β]
              have hΘ_ne : Θ ≠ 0 := hΘ.ne'
              have hyβ_ne : eval y (monomial β 1) ≠ 0 := by
                rw [← hpβ_eq]; exact (hp_pos (natVecToRat β)).ne'
              dsimp only [t]
              change (|d| / Θ) * (Θ * eval y (monomial β 1)) / eval y (monomial β 1) = |d|
              field_simp [hΘ_ne, hyβ_ne]
            by_cases hd_nn : 0 ≤ d
            · have hsign1 : sign_d = 1 := by simp [sign_d, hd_nn]
              rw [hsign1, one_mul]
              have hdiff : (1 / 2 : ℝ) * (∑ x ∈ S, if v x = natVecToRat β then γ x else 0) +
                  (1 / 2 : ℝ) * (∑ x ∈ S, if w x = natVecToRat β then γ x else 0) -
                  γ (natVecToRat β) = -1 := by linarith
              calc 0 - d = -|d| := by rw [zero_sub, abs_of_nonneg hd_nn]
                _ = -(t * μ / p_rat (natVecToRat β)) := by rw [htμ_val]
                _ = (t * μ / p_rat (natVecToRat β)) * (-1) := by ring
                _ = _ := by rw [← hdiff]; ring
            · have hlt : d < 0 := lt_of_not_ge hd_nn
              have hav := havoid hlt
              have hv0 : ∑ x ∈ S, (if v x = natVecToRat β then γ x else 0) = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by simp [(hav x hx).1]
              have hw0 : ∑ x ∈ S, (if w x = natVecToRat β then γ x else 0) = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by simp [(hav x hx).2]
              rw [hv0, hw0] at hγβ ⊢
              have hγ1 : γ (natVecToRat β) = 1 := by linarith
              have hsign_neg : sign_d = -1 := by simp [sign_d, hd_nn]
              rw [hγ1, hsign_neg]
              simp only [mul_zero, add_zero, zero_sub, neg_mul, one_mul, neg_neg]
              rw [mul_one, htμ_val, abs_of_neg hlt]
          · simp only [hzβ, ite_false, one_mul, sub_zero]
            have hγz := hγ_eq z hzS
            simp only [hzβ, ite_false] at hγz
            have h0 : (1 / 2 : ℝ) * (∑ x ∈ S, if v x = z then γ x else 0) +
                (1 / 2 : ℝ) * (∑ x ∈ S, if w x = z then γ x else 0) - γ z = 0 := by linarith
            calc (0 : ℝ) = (t * μ / p_rat z) *
                  ((1 / 2 : ℝ) * (∑ x ∈ S, if v x = z then γ x else 0) +
                    (1 / 2 : ℝ) * (∑ x ∈ S, if w x = z then γ x else 0) - γ z) := by
                  rw [h0]; ring
              _ = _ := by ring
        · have hzT_ex : ∃ α ∈ T, natVecToRat α = z := by
            by_contra hnot
            exact hzS (Finset.mem_sdiff.mpr ⟨hzM, fun h ↦ by
              rcases Finset.mem_image.mp h with ⟨α, hα, hαz⟩; exact hnot ⟨α, hα, hαz⟩⟩)
          obtain ⟨α₀, hα₀, hα₀z⟩ := hzT_ex
          have hz_ne_β : z ≠ natVecToRat β := by
            rintro rfl; exact hT.2 ((natVecToRat_injective hα₀z) ▸ hα₀)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzS,
            ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne_β, sub_zero,
            dite_eq_left_of_eq_true (eq_true ⟨α₀, hα₀, hα₀z⟩),
            dite_eq_left_of_eq_true (eq_true ⟨α₀, hα₀, hα₀z⟩), sub_zero]
          have h_ex : ∃ α ∈ T, natVecToRat α = z := ⟨α₀, hα₀, hα₀z⟩
          have hα_eq : h_ex.choose = α₀ :=
            natVecToRat_injective (h_ex.choose_spec.2.trans hα₀z.symm)
          rw [hα_eq, ← hα₀z]
          have hgw : circuitWeights T β α₀ =
              (1 / 2 : ℝ) * (∑ x ∈ S, if v x = natVecToRat α₀ then γ x else 0) +
                (1 / 2 : ℝ) * (∑ x ∈ S, if w x = natVecToRat α₀ then γ x else 0) :=
            (hγ_T α₀ hα₀).symm
          have hpα : p_rat (natVecToRat α₀) = eval y (monomial α₀ 1) := rpowProd_natVecToRat α₀
          have hμw : t * μ * circuitWeights T β α₀ / p_rat (natVecToRat α₀) = t * c α₀ := by
            rw [hpα, mul_assoc t μ _, ← hy_T α₀ hα₀]
            have hyα_ne : eval y (monomial α₀ 1) ≠ 0 := by
              rw [← hpα]; exact (hp_pos (natVecToRat α₀)).ne'
            field_simp [hyα_ne]
          calc c α₀ = t * c α₀ + (1 - t) * c α₀ := by ring
            _ = (t * μ / p_rat (natVecToRat α₀)) * circuitWeights T β α₀ + e α₀ := by
                rw [← hμw]; simp [e]; ring
            _ = _ := by rw [hgw]; ring
      · have hzT_not : ¬∃ α ∈ T, natVecToRat α = z := fun ⟨α, hα, hαz⟩ ↦
          hzM (hsub (Finset.mem_image.mpr ⟨α, hα, hαz⟩))
        have hz_ne_β : z ≠ natVecToRat β := fun h ↦ hzM (h ▸ hβM)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzM,
          dite_eq_right_iff.mpr fun h ↦ absurd h hzT_not,
          dite_eq_right_iff.mpr fun h ↦ absurd h hzT_not,
          ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne_β, sub_zero, add_zero]
  refine ⟨hS_step, ?_⟩
  obtain ⟨a, b, e, he_nn, hf_eq⟩ := hS_step
  have hex_inc : ∀ α ∈ T, ∃ u ∈ S, v u = natVecToRat α ∨ w u = natVecToRat α := by
    intro α hα
    by_contra! hnone
    have h0 : (1 / 2 : ℝ) * (∑ x ∈ S, if v x = natVecToRat α then γ x else 0) +
        (1 / 2 : ℝ) * (∑ x ∈ S, if w x = natVecToRat α then γ x else 0) = 0 := by
      have hv0 : ∑ x ∈ S, (if v x = natVecToRat α then γ x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [(hnone x hx).1]
      have hw0 : ∑ x ∈ S, (if w x = natVecToRat α then γ x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [(hnone x hx).2]
      rw [hv0, hw0]; ring
    rw [hγ_T α hα] at h0
    exact (hT.1.circuitWeights_pos hα).ne' h0
  let pickU : (σ →₀ ℕ) → (σ →₀ ℚ) := fun α ↦
    if h : α ∈ T then (hex_inc α h).choose else 0
  let E : (σ →₀ ℕ) → Matrix.SymmFrobenius (Fin 2) := fun α ↦
    if h : α ∈ T then
      if v (pickU α) = natVecToRat α then
        Matrix.SymmFrobenius.outerSelf !₂[√(e α), 0]
      else Matrix.SymmFrobenius.outerSelf !₂[0, √(e α)]
    else 0
  have hE_psd : ∀ α ∈ T, E α ∈ ProperCone.psdCone (Fin 2) := fun α hα ↦ by
    dsimp only [E]
    rw [dite_eq_left_of_eq_true (eq_true hα)]
    split_ifs <;> exact ProperCone.outerSelf_mem_psdCone _
  have hE_form : ∀ α ∈ T,
      ratQuadraticForm (E α) ((1 / 2 : ℚ) • v (pickU α)) ((1 / 2 : ℚ) • w (pickU α)) =
        AddMonoidAlgebra.single (natVecToRat α) (e α) := fun α hα ↦ by
    have hpU_or : v (pickU α) = natVecToRat α ∨ w (pickU α) = natVecToRat α := by
      dsimp only [pickU]; rw [dite_eq_left_of_eq_true (eq_true hα)]
      exact (hex_inc α hα).choose_spec.2
    dsimp only [E]
    rw [dite_eq_left_of_eq_true (eq_true hα)]
    split_ifs with hv_eq
    · rw [show !₂[√(e α), (0 : ℝ)] = !₂[√(e α), -(0 : ℝ)] by simp,
        ← ratBinomSq_eq_ratQuadraticForm, ratBinomSq_eq, Real.sq_sqrt (he_nn α hα),
        show 2 • ((1 / 2 : ℚ) • v (pickU α)) = v (pickU α) by ext i; simp [two_smul]; ring,
        hv_eq]
      simp
    · have hw_eq := hpU_or.resolve_left hv_eq
      rw [show !₂[(0 : ℝ), √(e α)] = !₂[(0 : ℝ), -(-√(e α))] by ext i; fin_cases i <;> simp,
        ← ratBinomSq_eq_ratQuadraticForm, ratBinomSq_eq, neg_sq, Real.sq_sqrt (he_nn α hα),
        show 2 • ((1 / 2 : ℚ) • w (pickU α)) = w (pickU α) by ext i; simp [two_smul]; ring,
        hw_eq]
      simp
  let Q : (σ →₀ ℚ) → Matrix.SymmFrobenius (Fin 2) := fun u ↦
    Matrix.SymmFrobenius.outerSelf !₂[a u, -b u] + ∑ α ∈ T, if pickU α = u then E α else 0
  refine ⟨Q, fun u _ ↦ ?_, ?_⟩
  · refine (ProperCone.psdCone (Fin 2)).add_mem (ProperCone.outerSelf_mem_psdCone _) ?_
    exact Finset.sum_induction (fun α ↦ if pickU α = u then E α else 0)
      (· ∈ ProperCone.psdCone (Fin 2)) (fun _ _ ha hb ↦ (ProperCone.psdCone (Fin 2)).add_mem ha hb)
      ((ProperCone.psdCone (Fin 2)).zero_mem) fun α hα ↦ by
        split_ifs
        · exact hE_psd α hα
        · exact (ProperCone.psdCone (Fin 2)).zero_mem
  · have hQ_sum : ∀ u ∈ S,
        ratQuadraticForm (Q u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) =
          ratBinomSq (a u) (b u) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) +
            ∑ α ∈ T, if pickU α = u then
              ratQuadraticForm (E α) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) else 0 :=
      fun u _ ↦ by
        dsimp only [Q]
        rw [ratQuadraticForm_add, ← ratBinomSq_eq_ratQuadraticForm]
        congr 1
        have h_ind : ∀ s : Finset (σ →₀ ℕ),
            ratQuadraticForm (∑ α ∈ s, if pickU α = u then E α else 0)
              ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) =
              ∑ α ∈ s, if pickU α = u then
                ratQuadraticForm (E α) ((1 / 2 : ℚ) • v u) ((1 / 2 : ℚ) • w u) else 0 :=
          fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert α t hα ih =>
              rw [Finset.sum_insert hα, Finset.sum_insert hα, ratQuadraticForm_add, ih]
              congr 1; split_ifs <;> simp
        exact h_ind T
    rw [Finset.sum_congr rfl hQ_sum, Finset.sum_add_distrib, hf_eq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hpU_mem : pickU α ∈ S := by
      dsimp only [pickU]; rw [dite_eq_left_of_eq_true (eq_true hα)]
      exact (hex_inc α hα).choose_spec.1
    rw [Finset.sum_eq_single (pickU α) (fun u _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd hpU_mem h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hE_form α hα]

end CircuitSOBS

end Optimization.SONC
