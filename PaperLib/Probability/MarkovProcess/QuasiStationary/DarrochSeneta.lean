module

public import PaperLib.Probability.MarkovProcess.QuasiStationary.ConditionalKolmogorov

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Darroch–Seneta Theorem for Finite-State Absorbing Markov Chains

Spectral characterization, uniqueness, equilibrium equivalences, and global convergence of
quasi-stationary distributions (QSDs) for finite-state continuous-time Markov chains
`dP/dt = Q *ᵥ P` (`Q = Gᵀ` with `G.IsMarkovGenerator` and absorbing state `s₀ : S`), following
Darroch and Seneta (1967):

1. **Existence, uniqueness, positivity, and hazard-rate formula**: under `IsAbsorbingState s₀ Q`
   and `IsMetzlerIrreducible (transientSubmatrix s₀ Q)`, existence and uniqueness of `ρ*`
   (`existsUnique_isQuasiStationaryDist`), strict transient positivity `0 < ρ* s`
   (`isQuasiStationaryDist_pos_of_ne`), and hazard-rate identity
   `absorptionHazardRate s₀ Q ρ* = -spectralAbscissa (transientSubmatrix s₀ Q)`
   (`absorptionHazardRate_eq_neg_spectralAbscissa`).
2. **Sub-distribution equilibrium characterizations and global convergence**: equivalence of the
   four characterizations of a sub-distribution equilibrium `P` with `P s₀ < 1`
   (`isQuasiStationaryDist_condDist_iff`, `condDist_eq_of_equilibrium`,
   `condDist_eq_of_transient_eigenvector`, `condDist_eq_of_semigroup_invariance`), and global
   convergence `condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P₀) → ρ*` as `t → ∞`
   (`tendsto_condDist_exp_mulVec_atTop`).
3. **Concrete `Fin 2` and `Fin 3` witnesses**: explicit QSD and global convergence on `Fin 2`
   (`isQuasiStationaryDist_twoStateAbsorbingGenerator`,
   `tendsto_condDist_twoStateAbsorbingGenerator`), coupled irreducible `Fin 3` witness
   (`threeStateAbsorbingGenerator`, `isQuasiStationaryDist_threeStateAbsorbingGenerator`), and
   reducible transient-submatrix sharpness witness with multiple QSDs and distinct hazard rates
   (`threeStateReducibleAbsorbingGenerator`,
   `exists_two_isQuasiStationaryDist_threeStateReducible`).

## Main declarations

`ProbabilityTheory.existsUnique_isQuasiStationaryDist`,
`ProbabilityTheory.isQuasiStationaryDist_pos_of_ne`,
`ProbabilityTheory.absorptionHazardRate_eq_neg_spectralAbscissa`,
`ProbabilityTheory.condDist_eq_of_equilibrium`,
`ProbabilityTheory.condDist_eq_of_transient_eigenvector`,
`ProbabilityTheory.condDist_eq_of_semigroup_invariance`,
`ProbabilityTheory.isQuasiStationaryDist_condDist_tfae`,
`ProbabilityTheory.isQuasiStationaryDist_condDist_iff`,
`ProbabilityTheory.tendsto_condDist_exp_mulVec_atTop`,
`ProbabilityTheory.isQuasiStationaryDist_twoStateAbsorbingGenerator`,
`ProbabilityTheory.tendsto_condDist_twoStateAbsorbingGenerator`,
`ProbabilityTheory.threeStateAbsorbingGenerator`,
`ProbabilityTheory.isQuasiStationaryDist_threeStateAbsorbingGenerator`,
`ProbabilityTheory.threeStateReducibleAbsorbingGenerator`,
`ProbabilityTheory.exists_two_isQuasiStationaryDist_threeStateReducible`.
-/

public section

open Filter Finset Matrix
open PaperLib.Matrix (IsMetzlerIrreducible spectralAbscissa metzlerShiftBound
  lt_add_metzlerShiftBound isMetzlerIrreducible_iff exp_smul_add_smul_one
  exp_smul_mulVec_of_mulVec_eq_smul)
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Darroch–Seneta existence, uniqueness, positivity, and hazard-rate formula -/

section ExistenceAndUniqueness

private lemma sum_subtype_ne_eq_erase {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (f : S → ℝ) :
    (∑ i : {s : S // s ≠ s₀}, f i.1) = ∑ s ∈ Finset.univ.erase s₀, f s :=
  Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma sum_subtype_eq_one_of_isQuasiStationaryDist {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    (∑ i : {s : S // s ≠ s₀}, ρ i.1) = 1 := by
  have hsplit : ρ s₀ + ∑ s ∈ Finset.univ.erase s₀, ρ s = 1 := by
    rw [Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ s₀)]
    exact hρ.sum_eq_one
  rw [sum_subtype_ne_eq_erase s₀ ρ]
  linarith [hρ.apply_absorbing]

private lemma isMetzlerIrreducible_exists_pos_eq_smul {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsMetzlerIrreducible A) {r μ : ℝ} {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    (hw : 0 ≤ w) (hw0 : w ≠ 0) (hAw : A *ᵥ w = μ • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • v := by
  classical
  let δ : ℝ := metzlerShiftBound A
  have hB : (A + δ • (1 : Matrix n n ℝ)).IsIrreducible :=
    hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)
  have hBv : (A + δ • (1 : Matrix n n ℝ)) *ᵥ v = (r + δ) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, add_smul]
  have hBw : (A + δ • (1 : Matrix n n ℝ)) *ᵥ w = (μ + δ) • w := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAw, add_smul]
  exact hB.exists_pos_eq_smul_of_mulVec_eq_smul hv hBv hw hw0 hBw

private lemma exists_canonicalQSD {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q)) :
    ∃ (v w : {s : S // s ≠ s₀} → ℝ) (ρStar : S → ℝ),
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
        hIrr.perronProjection = Matrix.vecMulVec v w ∧
        (∀ s : S, ρStar s = if h : s = s₀ then 0 else v ⟨s, h⟩ / ∑ i, v i) ∧
        IsQuasiStationaryDist s₀ Q ρStar ∧
        (∀ s ≠ s₀, 0 < ρStar s) ∧
        absorptionHazardRate s₀ Q ρStar = -spectralAbscissa (transientSubmatrix s₀ Q) ∧
        ∀ ρ : S → ℝ, IsQuasiStationaryDist s₀ Q ρ → ρ = ρStar := by
  have := hIrr.nonempty
  obtain ⟨v, w, hv_pos, hw_pos, hQv, _, _, hP_proj⟩ := hIrr.exists_normalized_eigenvectors
  let Z : ℝ := ∑ i : {s : S // s ≠ s₀}, v i
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ ↦ hv_pos i) Finset.univ_nonempty
  let ρStar : S → ℝ := fun s ↦ if h : s = s₀ then 0 else v ⟨s, h⟩ / Z
  have hρ₀ : ρStar s₀ = 0 := by simp [ρStar]
  have hρ_pos_ne : ∀ s ≠ s₀, 0 < ρStar s := fun s hs ↦ by
    simp only [ρStar, hs, ↓reduceDIte]; exact div_pos (hv_pos ⟨s, hs⟩) hZ_pos
  have hρ_nn : ∀ s, 0 ≤ ρStar s := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp [hρ₀]
    · exact (hρ_pos_ne s hs).le
  have hρ_sub : (ρStar ∘ Subtype.val) = Z⁻¹ • v := by
    ext i
    simp only [Function.comp_apply, ρStar, i.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  have hρ_sum : ∑ s, ρStar s = 1 := by
    rw [← Finset.add_sum_erase Finset.univ ρStar (Finset.mem_univ s₀), hρ₀, zero_add,
      ← sum_subtype_ne_eq_erase s₀ ρStar]
    have hsum_v : (∑ i : {s : S // s ≠ s₀}, ρStar i.1) = Z⁻¹ * Z := by
      calc ∑ i : {s : S // s ≠ s₀}, ρStar i.1
          = ∑ i : {s : S // s ≠ s₀}, Z⁻¹ * v i := Finset.sum_congr rfl fun i _ ↦ by
              simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hρ_sub i
        _ = Z⁻¹ * Z := (Finset.mul_sum _ _ _).symm
    rw [hsum_v, inv_mul_cancel₀ hZ_pos.ne']
  have heig : transientSubmatrix s₀ Q *ᵥ (ρStar ∘ Subtype.val) =
      spectralAbscissa (transientSubmatrix s₀ Q) • (ρStar ∘ Subtype.val) := by
    rw [hρ_sub, Matrix.mulVec_smul, hQv, smul_comm]
  obtain ⟨hQSD, hhaz⟩ :=
    isQuasiStationaryDist_of_transient_mulVec_eq_smul hG hQ hρ₀ hρ_nn hρ_sum heig
  refine ⟨v, w, ρStar, hv_pos, hw_pos, hP_proj, fun _ ↦ rfl, hQSD, hρ_pos_ne, hhaz, fun ρ hρ ↦ ?_⟩
  let r : {s : S // s ≠ s₀} → ℝ := ρ ∘ Subtype.val
  have hr_eig : transientSubmatrix s₀ Q *ᵥ r = (-absorptionHazardRate s₀ Q ρ) • r := by
    ext i
    rw [transientSubmatrix_mulVec_of_isAbsorbingState habs ρ i, Pi.smul_apply, smul_eq_mul,
      absorptionHazardRate_eq]
    change (Q *ᵥ ρ) i.1 = -((Q *ᵥ ρ) s₀) * ρ i.1
    linarith [hρ.mulVec_add_eq_zero i.2]
  have hr_nn : 0 ≤ r := fun i ↦ hρ.nonneg i.1
  have hr_sum : ∑ i, r i = 1 := sum_subtype_eq_one_of_isQuasiStationaryDist hρ
  have hr_ne : r ≠ 0 := fun hz ↦ by simp [hz] at hr_sum
  obtain ⟨c, _, hc⟩ := isMetzlerIrreducible_exists_pos_eq_smul hIrr hv_pos hQv hr_nn hr_ne hr_eig
  have hc_eq : c = Z⁻¹ := by
    have h1 : (1 : ℝ) = c * Z := by
      calc (1 : ℝ) = ∑ i, r i := hr_sum.symm
        _ = ∑ i, c * v i := Finset.sum_congr rfl fun i _ ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hc i
        _ = c * Z := (Finset.mul_sum _ _ _).symm
    exact eq_inv_of_mul_eq_one_left (by linarith)
  ext s
  by_cases hs : s = s₀
  · subst hs; rw [hρ.apply_absorbing, hρ₀]
  · let i : {x : S // x ≠ s₀} := ⟨s, hs⟩
    change r i = (ρStar ∘ Subtype.val) i
    rw [hc, hc_eq, hρ_sub]

/-- **Darroch–Seneta (1967) Existence and Uniqueness Theorem**: for a finite-state Markov generator
`G` with column-master matrix `Q = Gᵀ`, absorbing state `s₀`, and Metzler-irreducible transient
submatrix `transientSubmatrix s₀ Q`, there exists a unique quasi-stationary distribution `ρ*`. -/
theorem existsUnique_isQuasiStationaryDist {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q)) :
    ∃! ρ : S → ℝ, IsQuasiStationaryDist s₀ Q ρ := by
  obtain ⟨_, _, ρStar, _, _, _, _, hQSD, _, _, huniq⟩ := exists_canonicalQSD hG hQ habs hIrr
  exact ⟨ρStar, hQSD, huniq⟩

/-- Every transient state `s ≠ s₀` has strictly positive probability under the unique
quasi-stationary distribution of an irreducible absorbing chain. -/
theorem isQuasiStationaryDist_pos_of_ne {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q))
    {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) {s : S} (hs : s ≠ s₀) :
    0 < ρ s := by
  obtain ⟨_, _, _, _, _, _, _, _, hpos, _, huniq⟩ := exists_canonicalQSD hG hQ habs hIrr
  rw [huniq ρ hρ]; exact hpos s hs

/-- The absorption hazard rate of the unique quasi-stationary distribution equals
`-spectralAbscissa (transientSubmatrix s₀ Q)`. -/
theorem absorptionHazardRate_eq_neg_spectralAbscissa {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q))
    {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    absorptionHazardRate s₀ Q ρ = -spectralAbscissa (transientSubmatrix s₀ Q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hhaz, huniq⟩ := exists_canonicalQSD hG hQ habs hIrr
  rw [huniq ρ hρ]; exact hhaz

end ExistenceAndUniqueness

/-! ### 2. Sub-distribution equilibrium characterizations and global convergence -/

section EquilibriaAndConvergence

private lemma condDist_mulVec_add_eq_zero_iff {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (habs : IsAbsorbingState s₀ Q)
    {P : S → ℝ} (hP : P s₀ ≠ 1) {s : S} :
    (Q *ᵥ condDist s₀ P) s + condDist s₀ P s * (Q *ᵥ condDist s₀ P) s₀ = 0 ↔
      (Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0 := by
  have hne : 1 - P s₀ ≠ 0 := sub_ne_zero.mpr hP.symm
  have hsmul := smul_mulVec_condDist_eq habs hP
  have hs_eq : (Q *ᵥ P) s = (1 - P s₀) * (Q *ᵥ condDist s₀ P) s := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hsmul s).symm
  have hs₀_eq : (Q *ᵥ P) s₀ = (1 - P s₀) * (Q *ᵥ condDist s₀ P) s₀ := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hsmul s₀).symm
  rw [hs_eq, hs₀_eq]
  have hfac : (1 - P s₀) * (Q *ᵥ condDist s₀ P) s +
      condDist s₀ P s * ((1 - P s₀) * (Q *ᵥ condDist s₀ P) s₀) =
      (1 - P s₀) * ((Q *ᵥ condDist s₀ P) s +
        condDist s₀ P s * (Q *ᵥ condDist s₀ P) s₀) := by ring
  rw [hfac, mul_eq_zero]; simp [hne]

private lemma transient_eig_iff_condDist_eq {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    {P : S → ℝ} (hP_sum : ∑ s, P s = 1) (hP_lt : P s₀ < 1) :
    (∀ s ≠ s₀, (Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0) ↔
      (∃ μ : ℝ, ∀ s ≠ s₀, (Q *ᵥ P) s = μ * P s) := by
  have hne : 1 - P s₀ ≠ 0 := sub_ne_zero.mpr hP_lt.ne.symm
  refine ⟨fun heq ↦ ⟨-(Q *ᵥ P) s₀ / (1 - P s₀), fun s hs ↦ ?_⟩, fun ⟨μ, heig⟩ s hs ↦ ?_⟩
  · have h := heq s hs
    rw [condDist_apply_of_ne s₀ P hs] at h
    rw [eq_neg_of_add_eq_zero_left h]; ring
  · have hsum_Q : (Q *ᵥ P) s₀ + ∑ s' ∈ Finset.univ.erase s₀, (Q *ᵥ P) s' = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun s' ↦ (Q *ᵥ P) s') (Finset.mem_univ s₀)]
      exact sum_transpose_mulVec_eq_zero hG hQ P
    have herase_P : ∑ s' ∈ Finset.univ.erase s₀, P s' = 1 - P s₀ := by
      have hsplit : P s₀ + ∑ s' ∈ Finset.univ.erase s₀, P s' = 1 := by
        rw [Finset.add_sum_erase Finset.univ P (Finset.mem_univ s₀)]
        exact hP_sum
      linarith
    have hQs₀ : (Q *ᵥ P) s₀ = -μ * (1 - P s₀) := by
      have hsum_er : ∑ s' ∈ Finset.univ.erase s₀, (Q *ᵥ P) s' = μ * (1 - P s₀) := by
        calc ∑ s' ∈ Finset.univ.erase s₀, (Q *ᵥ P) s'
            = ∑ s' ∈ Finset.univ.erase s₀, μ * P s' :=
                Finset.sum_congr rfl fun s' hs' ↦ heig s' (Finset.ne_of_mem_erase hs')
          _ = μ * ∑ s' ∈ Finset.univ.erase s₀, P s' := (Finset.mul_sum _ _ _).symm
          _ = μ * (1 - P s₀) := by rw [herase_P]
      linarith
    rw [heig s hs, hQs₀, condDist_apply_of_ne s₀ P hs]; field_simp [hne]; ring

private lemma condDist_eq_zero_of_semigroup_invariance {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    {P : S → ℝ} (hP_nn : ∀ s, 0 ≤ P s) (hP_sum : ∑ s, P s = 1) (hP_lt : P s₀ < 1)
    (hinv : ∀ t : ℝ, 0 ≤ t → condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P) = condDist s₀ P) :
    ∀ s ≠ s₀, (Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0 := by
  intro s hs
  let flow : ℝ → S → ℝ := fun u ↦ NormedSpace.exp (u • Q) *ᵥ P
  have hflow_1 : (flow 1) s₀ < 1 :=
    exp_smul_transpose_mulVec_absorbing_lt_one hG hQ hP_nn hP_sum hP_lt zero_le_one
  have hderiv : HasDerivAt (fun u ↦ condDist s₀ (flow u) s)
      ((Q *ᵥ condDist s₀ (flow 1)) s +
        condDist s₀ (flow 1) s * (Q *ᵥ condDist s₀ (flow 1)) s₀) 1 :=
    hasDerivAt_condDist_of_isAbsorbingState habs (hasDerivAt_exp_smul_mulVec Q P 1)
      hflow_1.ne hs
  have hev : (fun u ↦ condDist s₀ (flow u) s) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ condDist s₀ P s := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with u hu
    exact congr_fun (hinv u (le_of_lt hu)) s
  have hzero : (Q *ᵥ condDist s₀ (flow 1)) s +
      condDist s₀ (flow 1) s * (Q *ᵥ condDist s₀ (flow 1)) s₀ = 0 :=
    hderiv.unique ((hasDerivAt_const (1 : ℝ) (condDist s₀ P s)).congr_of_eventuallyEq hev)
  rw [hinv 1 zero_le_one] at hzero
  exact (condDist_mulVec_add_eq_zero_iff habs hP_lt.ne).mp hzero

/-- **Sub-distribution equilibrium uniqueness**: any distribution `P*` with `P* s₀ < 1` that is an
equilibrium of the conditional forward Kolmogorov equation
(`(Q *ᵥ P*) s + condDist s₀ P* s * (Q *ᵥ P*) s₀ = 0` for all `s ≠ s₀`) satisfies
`condDist s₀ P* = ρ*`. -/
theorem condDist_eq_of_equilibrium {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q))
    {PStar ρStar : S → ℝ} (hP_nn : ∀ s, 0 ≤ PStar s) (hP_sum : ∑ s, PStar s = 1)
    (hP_lt : PStar s₀ < 1)
    (heq : ∀ s ≠ s₀, (Q *ᵥ PStar) s + condDist s₀ PStar s * (Q *ᵥ PStar) s₀ = 0)
    (hρ : IsQuasiStationaryDist s₀ Q ρStar) :
    condDist s₀ PStar = ρStar := by
  have hQSD : IsQuasiStationaryDist s₀ Q (condDist s₀ PStar) :=
    isQuasiStationaryDist_iff.mpr ⟨condDist_self s₀ PStar, condDist_nonneg hP_nn hP_lt.le,
      sum_condDist_eq_one hP_sum hP_lt.ne, fun s hs ↦
        (condDist_mulVec_add_eq_zero_iff habs hP_lt.ne).mpr (heq s hs)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, huniq⟩ := exists_canonicalQSD hG hQ habs hIrr
  exact (huniq (condDist s₀ PStar) hQSD).trans (huniq ρStar hρ).symm

/-- Companion equilibrium uniqueness for transient eigenvectors
`∃ μ, ∀ s ≠ s₀, (Q *ᵥ P*) s = μ * P* s`. -/
theorem condDist_eq_of_transient_eigenvector {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q))
    {PStar ρStar : S → ℝ} (hP_nn : ∀ s, 0 ≤ PStar s) (hP_sum : ∑ s, PStar s = 1)
    (hP_lt : PStar s₀ < 1) (heig : ∃ μ : ℝ, ∀ s ≠ s₀, (Q *ᵥ PStar) s = μ * PStar s)
    (hρ : IsQuasiStationaryDist s₀ Q ρStar) :
    condDist s₀ PStar = ρStar :=
  condDist_eq_of_equilibrium hG hQ habs hIrr hP_nn hP_sum hP_lt
    ((transient_eig_iff_condDist_eq hG hQ hP_sum hP_lt).mpr heig) hρ

/-- Companion equilibrium uniqueness for semigroup-invariant conditional laws
`∀ t ≥ 0, condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P*) = condDist s₀ P*`. -/
theorem condDist_eq_of_semigroup_invariance {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q))
    {PStar ρStar : S → ℝ} (hP_nn : ∀ s, 0 ≤ PStar s) (hP_sum : ∑ s, PStar s = 1)
    (hP_lt : PStar s₀ < 1)
    (hinv : ∀ t : ℝ, 0 ≤ t → condDist s₀ (NormedSpace.exp (t • Q) *ᵥ PStar) = condDist s₀ PStar)
    (hρ : IsQuasiStationaryDist s₀ Q ρStar) :
    condDist s₀ PStar = ρStar :=
  condDist_eq_of_equilibrium hG hQ habs hIrr hP_nn hP_sum hP_lt
    (condDist_eq_zero_of_semigroup_invariance hG hQ habs hP_nn hP_sum hP_lt hinv) hρ

/-- Four-way `List.TFAE` equivalence of characterizations of a sub-distribution equilibrium `P`
(`P s₀ < 1`):
1. `IsQuasiStationaryDist s₀ Q (condDist s₀ P)`;
2. Differential conditional equilibrium `(Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0` (`s ≠ s₀`);
3. Transient eigenvector property `∃ μ : ℝ, ∀ s ≠ s₀, (Q *ᵥ P) s = μ * P s`;
4. Semigroup conditional invariance
   `∀ t ≥ 0, condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P) = condDist s₀ P`. -/
theorem isQuasiStationaryDist_condDist_tfae {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    {P : S → ℝ} (hP_nn : ∀ s, 0 ≤ P s) (hP_sum : ∑ s, P s = 1) (hP_lt : P s₀ < 1) :
    [ IsQuasiStationaryDist s₀ Q (condDist s₀ P),
      ∀ s ≠ s₀, (Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0,
      ∃ μ : ℝ, ∀ s ≠ s₀, (Q *ᵥ P) s = μ * P s,
      ∀ t : ℝ, 0 ≤ t → condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P) = condDist s₀ P ].TFAE := by
  have hne : 1 - P s₀ ≠ 0 := sub_ne_zero.mpr hP_lt.ne.symm
  have h12 : IsQuasiStationaryDist s₀ Q (condDist s₀ P) ↔
      ∀ s ≠ s₀, (Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0 := by
    refine ⟨fun hQSD s hs ↦ (condDist_mulVec_add_eq_zero_iff habs hP_lt.ne).mp
      (hQSD.mulVec_add_eq_zero hs), fun heq ↦ isQuasiStationaryDist_iff.mpr
        ⟨condDist_self s₀ P, condDist_nonneg hP_nn hP_lt.le,
          sum_condDist_eq_one hP_sum hP_lt.ne, fun s hs ↦
            (condDist_mulVec_add_eq_zero_iff habs hP_lt.ne).mpr (heq s hs)⟩⟩
  have h23 := transient_eig_iff_condDist_eq hG hQ hP_sum hP_lt
  have h14 : IsQuasiStationaryDist s₀ Q (condDist s₀ P) ↔
      (∀ t : ℝ, 0 ≤ t → condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P) = condDist s₀ P) := by
    refine ⟨fun hQSD t _ ↦ ?_,
      fun hinv ↦ h12.mpr
        (condDist_eq_zero_of_semigroup_invariance hG hQ habs hP_nn hP_sum hP_lt hinv)⟩
    let ρ := condDist s₀ P
    let lam := absorptionHazardRate s₀ Q ρ
    have hexp_T : NormedSpace.exp (t • transientSubmatrix s₀ Q) *ᵥ (ρ ∘ Subtype.val) =
        Real.exp (t * (-lam)) • (ρ ∘ Subtype.val) :=
      exp_smul_mulVec_of_mulVec_eq_smul
        (transientSubmatrix_mulVec_of_isQuasiStationaryDist hQSD) t
    have hP_decomp : P = (1 - P s₀) • ρ + Pi.single s₀ (P s₀) :=
      (smul_condDist_add_single hP_lt.ne).symm
    have hPt_sub (i : {x : S // x ≠ s₀}) :
        (NormedSpace.exp (t • Q) *ᵥ P) i.1 =
          ((1 - P s₀) * Real.exp (t * (-lam))) * ρ i.1 := by
      rw [← transientSubmatrix_exp_smul_mulVec habs P t i]
      have hsub_eq : (fun j : {x : S // x ≠ s₀} ↦ P j.1) = (1 - P s₀) • (ρ ∘ Subtype.val) := by
        ext j
        have hj := congr_fun hP_decomp j.1
        simpa [ρ, Pi.single_eq_of_ne j.2] using hj
      change (NormedSpace.exp (t • transientSubmatrix s₀ Q) *ᵥ
        (fun j : {x : S // x ≠ s₀} ↦ P j.1)) i = _
      rw [hsub_eq, Matrix.mulVec_smul, hexp_T, Pi.smul_apply, Pi.smul_apply, Function.comp_apply,
        smul_eq_mul, smul_eq_mul, mul_assoc]
    have hsum_T := sum_subtype_eq_one_of_isQuasiStationaryDist hQSD
    have hmass : 1 - (NormedSpace.exp (t • Q) *ᵥ P) s₀ =
        (1 - P s₀) * Real.exp (t * (-lam)) := by
      have hsum_Pt : ∑ x : S, (NormedSpace.exp (t • Q) *ᵥ P) x = 1 := by
        rw [sum_exp_smul_transpose_mulVec_eq hG hQ P t, hP_sum]
      have hsplit : (NormedSpace.exp (t • Q) *ᵥ P) s₀ +
          ∑ x ∈ Finset.univ.erase s₀, (NormedSpace.exp (t • Q) *ᵥ P) x = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun x ↦ (NormedSpace.exp (t • Q) *ᵥ P) x)
          (Finset.mem_univ s₀)]
        exact hsum_Pt
      have hsum_val : ∑ i : {x : S // x ≠ s₀}, (NormedSpace.exp (t • Q) *ᵥ P) i.1 =
          (1 - P s₀) * Real.exp (t * (-lam)) := by
        calc ∑ i : {x : S // x ≠ s₀}, (NormedSpace.exp (t • Q) *ᵥ P) i.1
            = ∑ i : {x : S // x ≠ s₀}, ((1 - P s₀) * Real.exp (t * (-lam))) * ρ i.1 :=
                Finset.sum_congr rfl fun i _ ↦ hPt_sub i
          _ = ((1 - P s₀) * Real.exp (t * (-lam))) * ∑ i : {x : S // x ≠ s₀}, ρ i.1 :=
              (Finset.mul_sum _ _ _).symm
          _ = (1 - P s₀) * Real.exp (t * (-lam)) := by rw [hsum_T, mul_one]
      rw [← sum_subtype_ne_eq_erase s₀ (fun x ↦ (NormedSpace.exp (t • Q) *ᵥ P) x)] at hsplit
      linarith
    ext x
    by_cases hx : x = s₀
    · subst hx; simp
    · rw [condDist_apply_of_ne s₀ _ hx, hPt_sub ⟨x, hx⟩, hmass]
      exact mul_div_cancel_left₀ _ (mul_ne_zero hne (Real.exp_pos _).ne')
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 1 ↔ 4 := h14
  tfae_finish

/-- Equivalence of four characterizations of a sub-distribution equilibrium `P` (`P s₀ < 1`):
1. `IsQuasiStationaryDist s₀ Q (condDist s₀ P)`;
2. Differential conditional equilibrium `(Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0` (`s ≠ s₀`);
3. Transient eigenvector property `∃ μ : ℝ, ∀ s ≠ s₀, (Q *ᵥ P) s = μ * P s`;
4. Semigroup conditional invariance
   `∀ t ≥ 0, condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P) = condDist s₀ P`. -/
theorem isQuasiStationaryDist_condDist_iff {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    {P : S → ℝ} (hP_nn : ∀ s, 0 ≤ P s) (hP_sum : ∑ s, P s = 1) (hP_lt : P s₀ < 1) :
    IsQuasiStationaryDist s₀ Q (condDist s₀ P) ↔
      (∀ s ≠ s₀, (Q *ᵥ P) s + condDist s₀ P s * (Q *ᵥ P) s₀ = 0) ∧
      (∃ μ : ℝ, ∀ s ≠ s₀, (Q *ᵥ P) s = μ * P s) ∧
      (∀ t : ℝ, 0 ≤ t → condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P) = condDist s₀ P) := by
  have htfae := isQuasiStationaryDist_condDist_tfae hG hQ habs hP_nn hP_sum hP_lt
  exact ⟨fun h ↦ ⟨(htfae.out 1 2).mp h, (htfae.out 1 3).mp h, (htfae.out 1 4).mp h⟩,
    fun ⟨h, _, _⟩ ↦ (htfae.out 1 2).mpr h⟩

private lemma tendsto_finset_sum_aux {ι α M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {l : Filter α}
    (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Darroch–Seneta Limiting Conditional Distribution Theorem**: for any initial probability
distribution `P₀` with `P₀ s₀ < 1` (non-degenerate survival probability at time `0`), the
conditioned distribution `condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P₀)` converges as `t → ∞` to the
unique quasi-stationary distribution `ρ*`. -/
theorem tendsto_condDist_exp_mulVec_atTop {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    (habs : IsAbsorbingState s₀ Q)
    (hIrr : IsMetzlerIrreducible (transientSubmatrix s₀ Q))
    {P₀ ρStar : S → ℝ} (hP₀_nn : ∀ s, 0 ≤ P₀ s) (hP₀_sum : ∑ s, P₀ s = 1)
    (hP₀_lt : P₀ s₀ < 1) (hρ : IsQuasiStationaryDist s₀ Q ρStar) :
    Tendsto (fun t : ℝ ↦ condDist s₀ (NormedSpace.exp (t • Q) *ᵥ P₀)) atTop (𝓝 ρStar) := by
  have := hIrr.nonempty
  obtain ⟨v, w, ρ₀, hv_pos, hw_pos, hP_proj, hρ₀_def, _, _, _, huniq⟩ :=
    exists_canonicalQSD hG hQ habs hIrr
  rw [huniq ρStar hρ]
  let Q_T := transientSubmatrix s₀ Q
  let α : ℝ := spectralAbscissa Q_T
  let Z : ℝ := ∑ i : {s : S // s ≠ s₀}, v i
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ ↦ hv_pos i) Finset.univ_nonempty
  let p₀ : {s : S // s ≠ s₀} → ℝ := P₀ ∘ Subtype.val
  have hp₀_nn : ∀ i, 0 ≤ p₀ i := fun i ↦ hP₀_nn i.1
  have hp₀_sum : ∑ i, p₀ i = 1 - P₀ s₀ := by
    have hsplit : P₀ s₀ + ∑ s ∈ Finset.univ.erase s₀, P₀ s = 1 := by
      rw [Finset.add_sum_erase Finset.univ P₀ (Finset.mem_univ s₀)]; exact hP₀_sum
    change ∑ i : {s : S // s ≠ s₀}, P₀ i.1 = 1 - P₀ s₀
    rw [sum_subtype_ne_eq_erase s₀ P₀]; linarith
  have hp₀_ne : p₀ ≠ 0 := fun hz ↦ by simp [hz] at hp₀_sum; linarith
  let c : ℝ := w ⬝ᵥ p₀
  have hc_pos : 0 < c := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp₀_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw_pos i).le (hp₀_nn i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw_pos i₀) ((hp₀_nn i₀).lt_of_ne' hi₀)⟩
  have hM_lim := tendsto_exp_smul_sub_spectralAbscissa hIrr
  have hvec_lim : Tendsto
      (fun t : ℝ ↦ Real.exp (-(t * α)) • (NormedSpace.exp (t • Q_T) *ᵥ p₀))
      atTop (𝓝 (hIrr.perronProjection *ᵥ p₀)) := by
    have heq : (fun t : ℝ ↦ Real.exp (-(t * α)) • (NormedSpace.exp (t • Q_T) *ᵥ p₀)) =
        fun t : ℝ ↦ NormedSpace.exp (t • (Q_T + (-α) • 1)) *ᵥ p₀ := funext fun t ↦ by
      rw [exp_smul_add_smul_one Q_T t (-α), Matrix.smul_mulVec, mul_neg]
    rw [heq, tendsto_pi_nhds]; intro i; simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finset_sum_aux Finset.univ fun j _ ↦
      (((continuous_apply_apply i j).tendsto hIrr.perronProjection).comp hM_lim).mul
        tendsto_const_nhds
  have hproj_val (i : {s : S // s ≠ s₀}) : (hIrr.perronProjection *ᵥ p₀) i = c * v i := by
    simp [hP_proj, Matrix.vecMulVec_mulVec, c, mul_comm]
  rw [tendsto_pi_nhds]; intro s
  by_cases hs : s = s₀
  · subst hs; simp [hρ₀_def s]
  · let i : {x : S // x ≠ s₀} := ⟨s, hs⟩
    have hnum : Tendsto
        (fun t : ℝ ↦ (Real.exp (-(t * α)) • (NormedSpace.exp (t • Q_T) *ᵥ p₀)) i)
        atTop (𝓝 (c * v i)) := by simpa [hproj_val i] using (tendsto_pi_nhds.mp hvec_lim) i
    have hden : Tendsto
        (fun t : ℝ ↦ ∑ j : {x : S // x ≠ s₀},
          (Real.exp (-(t * α)) • (NormedSpace.exp (t • Q_T) *ᵥ p₀)) j)
        atTop (𝓝 (c * Z)) := by
      have hsum := tendsto_finset_sum_aux (Finset.univ : Finset {x : S // x ≠ s₀}) fun j _ ↦
        (tendsto_pi_nhds.mp hvec_lim) j
      have hlim_eq : ∑ j : {x : S // x ≠ s₀}, (hIrr.perronProjection *ᵥ p₀) j = c * Z := by
        calc ∑ j : {x : S // x ≠ s₀}, (hIrr.perronProjection *ᵥ p₀) j
            = ∑ j : {x : S // x ≠ s₀}, c * v j := Finset.sum_congr rfl fun j _ ↦ hproj_val j
          _ = c * Z := (Finset.mul_sum _ _ _).symm
      rwa [hlim_eq] at hsum
    have hdiv := hnum.div hden (mul_pos hc_pos hZ_pos).ne'
    have hlim_val : (c * v i) / (c * Z) = ρ₀ s := by
      rw [hρ₀_def s]; simp only [hs, ↓reduceDIte]; exact mul_div_mul_left (v i) Z hc_pos.ne'
    rw [hlim_val] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _
    have hPt_sum : ∑ x : S, (NormedSpace.exp (t • Q) *ᵥ P₀) x = 1 := by
      rw [sum_exp_smul_transpose_mulVec_eq hG hQ P₀ t, hP₀_sum]
    have hmass : 1 - (NormedSpace.exp (t • Q) *ᵥ P₀) s₀ =
        ∑ j : {x : S // x ≠ s₀}, (NormedSpace.exp (t • Q_T) *ᵥ p₀) j := by
      have hsplit : (NormedSpace.exp (t • Q) *ᵥ P₀) s₀ +
          ∑ x ∈ Finset.univ.erase s₀, (NormedSpace.exp (t • Q) *ᵥ P₀) x = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun x ↦ (NormedSpace.exp (t • Q) *ᵥ P₀) x)
          (Finset.mem_univ s₀)]
        exact hPt_sum
      have hsub : ∑ j : {x : S // x ≠ s₀}, (NormedSpace.exp (t • Q) *ᵥ P₀) j.1 =
          ∑ j : {x : S // x ≠ s₀}, (NormedSpace.exp (t • Q_T) *ᵥ p₀) j :=
        Finset.sum_congr rfl fun j _ ↦ (transientSubmatrix_exp_smul_mulVec habs P₀ t j).symm
      rw [← sum_subtype_ne_eq_erase s₀ (fun x ↦ (NormedSpace.exp (t • Q) *ᵥ P₀) x)] at hsplit
      linarith
    rw [condDist_apply_of_ne s₀ _ hs, ← transientSubmatrix_exp_smul_mulVec habs P₀ t i, hmass]
    simp only [p₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end EquilibriaAndConvergence

/-! ### 3. Concrete two-state and three-state absorbing and reducible witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: for `0 ≤ α`, `Pi.single 1 1` (`![0, 1]`) is the unique
quasi-stationary distribution of `twoStateAbsorbingGenerator α` with absorption hazard rate `α`. -/
theorem isQuasiStationaryDist_twoStateAbsorbingGenerator {α : ℝ} (hα : 0 ≤ α) :
    IsQuasiStationaryDist (0 : Fin 2) (twoStateAbsorbingGenerator α)ᵀ
      (Pi.single (1 : Fin 2) (1 : ℝ)) ∧
      absorptionHazardRate (0 : Fin 2) (twoStateAbsorbingGenerator α)ᵀ
        (Pi.single (1 : Fin 2) (1 : ℝ)) = α := by
  let Q := (twoStateAbsorbingGenerator α)ᵀ
  let ρ : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  have hρ₀ : ρ 0 = 0 := by simp [ρ]
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun s ↦ by fin_cases s <;> simp [ρ]
  have hρ_sum : ∑ s, ρ s = 1 := by simp [ρ]
  have heig : transientSubmatrix (0 : Fin 2) Q *ᵥ (ρ ∘ Subtype.val) = (-α) • (ρ ∘ Subtype.val) := by
    ext i; rw [transientSubmatrix_mulVec_of_apply_eq_zero Q hρ₀ i]
    rcases i with ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · simp [Q, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hres := isQuasiStationaryDist_of_transient_mulVec_eq_smul
    (isMarkovGenerator_twoStateAbsorbingGenerator hα) rfl hρ₀ hρ_nn hρ_sum heig
  rwa [neg_neg] at hres

/-- Global convergence witness on `Fin 2`: for `0 ≤ α` and any initial distribution `P₀` with
`P₀ 0 < 1`, `condDist 0 (NormedSpace.exp (t • (twoStateAbsorbingGenerator α)ᵀ) *ᵥ P₀)` converges
to `Pi.single 1 1` as `t → ∞`. -/
theorem tendsto_condDist_twoStateAbsorbingGenerator {α : ℝ} (hα : 0 ≤ α)
    {P₀ : Fin 2 → ℝ} (hP₀_nn : ∀ s, 0 ≤ P₀ s) (hP₀_sum : ∑ s, P₀ s = 1) (hP₀_lt : P₀ 0 < 1) :
    Tendsto
      (fun t : ℝ ↦ condDist (0 : Fin 2)
        (NormedSpace.exp (t • (twoStateAbsorbingGenerator α)ᵀ) *ᵥ P₀))
      atTop (𝓝 (Pi.single (1 : Fin 2) (1 : ℝ))) :=
  tendsto_condDist_exp_mulVec_atTop (isMarkovGenerator_twoStateAbsorbingGenerator hα) rfl
    (isAbsorbingState_twoStateAbsorbingGenerator α)
    (isMetzlerIrreducible_transientSubmatrix_twoStateAbsorbingGenerator α)
    hP₀_nn hP₀_sum hP₀_lt (isQuasiStationaryDist_twoStateAbsorbingGenerator hα).1

private lemma finThreeNeZero_cases (x : {s : Fin 3 // s ≠ 0}) :
    x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨x, hx⟩; fin_cases x
  · exact False.elim (hx rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Coupled three-state absorbing CTMC generator on `Fin 3` with absorbing state `0` and two
communicating transient states `1, 2`. -/
def threeStateAbsorbingGenerator : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![1, -2, 1], ![1, 1, -2]]

/-- Definitional expansion of `ProbabilityTheory.threeStateAbsorbingGenerator`. -/
theorem threeStateAbsorbingGenerator_def :
    threeStateAbsorbingGenerator = Matrix.of ![![0, 0, 0], ![1, -2, 1], ![1, 1, -2]] := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.threeStateAbsorbingGenerator`. -/
@[simp, grind =]
theorem threeStateAbsorbingGenerator_apply (i j : Fin 3) :
    threeStateAbsorbingGenerator i j =
      (Matrix.of ![![0, 0, 0], ![1, -2, 1], ![1, 1, -2]]) i j := by rfl

/-- Positive witness on `Fin 3`: `threeStateAbsorbingGenerator` is an absorbing Markov generator
whose transient submatrix at `0` is Metzler-irreducible with spectral abscissa `-1` and unique
quasi-stationary distribution `![0, 1 / 2, 1 / 2]` (absorption hazard rate `1`). -/
theorem isQuasiStationaryDist_threeStateAbsorbingGenerator :
    let G := threeStateAbsorbingGenerator
    let ρStar : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    G.IsMarkovGenerator ∧ IsAbsorbingState (0 : Fin 3) Gᵀ ∧
      IsMetzlerIrreducible (transientSubmatrix (0 : Fin 3) Gᵀ) ∧
      IsQuasiStationaryDist (0 : Fin 3) Gᵀ ρStar ∧
      absorptionHazardRate (0 : Fin 3) Gᵀ ρStar = 1 ∧
      spectralAbscissa (transientSubmatrix (0 : Fin 3) Gᵀ) = -1 := by
  intro G ρStar
  have hG : G.IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [G, Fin.sum_univ_three]⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [G]
  have habs : IsAbsorbingState (0 : Fin 3) Gᵀ := by
    rw [isAbsorbingState_iff]; intro τ; fin_cases τ <;> simp [G]
  have hIrr : IsMetzlerIrreducible (transientSubmatrix (0 : Fin 3) Gᵀ) := by
    rw [isMetzlerIrreducible_iff]
    refine ⟨isMetzler_transientSubmatrix 0 hG rfl, ⟨⟨1, by decide⟩⟩, fun s hs hsu ↦ ?_⟩
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    by_cases h1 : i₁ ∈ s <;> by_cases h2 : i₂ ∈ s
    · exfalso; apply hsu; ext x; rcases finThreeNeZero_cases x with rfl | rfl <;> simp [i₁, i₂, *]
    · exact ⟨i₂, h2, i₁, h1, by norm_num [G, i₁, i₂]⟩
    · exact ⟨i₁, h1, i₂, h2, by norm_num [G, i₁, i₂]⟩
    · exfalso; obtain ⟨x, hx⟩ := hs; rcases finThreeNeZero_cases x with rfl | rfl <;> contradiction
  have hρ₀ : ρStar 0 = 0 := rfl
  have hρ_nn : ∀ s, 0 ≤ ρStar s := fun s ↦ by fin_cases s <;> norm_num [ρStar]
  have hρ_sum : ∑ s, ρStar s = 1 := by norm_num [ρStar, Fin.sum_univ_three]
  have heig : transientSubmatrix (0 : Fin 3) Gᵀ *ᵥ (ρStar ∘ Subtype.val) =
      (-1 : ℝ) • (ρStar ∘ Subtype.val) := by
    ext i; rw [transientSubmatrix_mulVec_of_apply_eq_zero Gᵀ hρ₀ i]
    rcases i with ⟨i, hi⟩; fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [G, ρStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · norm_num [G, ρStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨hQSD, hhaz⟩ := isQuasiStationaryDist_of_transient_mulVec_eq_smul hG rfl
    hρ₀ hρ_nn hρ_sum heig
  have hspec : spectralAbscissa (transientSubmatrix (0 : Fin 3) Gᵀ) = -1 := by
    linarith [absorptionHazardRate_eq_neg_spectralAbscissa hG rfl habs hIrr hQSD]
  exact ⟨hG, habs, hIrr, hQSD, by linarith, hspec⟩

/-- Reducible transient-submatrix sharpness witness on `Fin 3` with absorbing state `0` and two
uncoupled transient states `1, 2` absorbing at rates `1` and `2`. -/
def threeStateReducibleAbsorbingGenerator : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![1, -1, 0], ![2, 0, -2]]

/-- Definitional expansion of `ProbabilityTheory.threeStateReducibleAbsorbingGenerator`. -/
theorem threeStateReducibleAbsorbingGenerator_def :
    threeStateReducibleAbsorbingGenerator =
      Matrix.of ![![0, 0, 0], ![1, -1, 0], ![2, 0, -2]] := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.threeStateReducibleAbsorbingGenerator`. -/
@[simp, grind =]
theorem threeStateReducibleAbsorbingGenerator_apply (i j : Fin 3) :
    threeStateReducibleAbsorbingGenerator i j =
      (Matrix.of ![![0, 0, 0], ![1, -1, 0], ![2, 0, -2]]) i j := by rfl

/-- Sharpness witness for irreducibility in the Darroch–Seneta theorem:
`threeStateReducibleAbsorbingGenerator` is an absorbing Markov generator whose transient submatrix
fails Metzler irreducibility and which admits two distinct quasi-stationary distributions
`![0, 1, 0]` and `![0, 0, 1]` with distinct absorption hazard rates `1 ≠ 2`. -/
theorem exists_two_isQuasiStationaryDist_threeStateReducible :
    let G := threeStateReducibleAbsorbingGenerator
    let ρ₁ : Fin 3 → ℝ := ![0, 1, 0]
    let ρ₂ : Fin 3 → ℝ := ![0, 0, 1]
    G.IsMarkovGenerator ∧ IsAbsorbingState (0 : Fin 3) Gᵀ ∧
      ¬ IsMetzlerIrreducible (transientSubmatrix (0 : Fin 3) Gᵀ) ∧
      IsQuasiStationaryDist (0 : Fin 3) Gᵀ ρ₁ ∧
      IsQuasiStationaryDist (0 : Fin 3) Gᵀ ρ₂ ∧
      ρ₁ ≠ ρ₂ ∧
      absorptionHazardRate (0 : Fin 3) Gᵀ ρ₁ ≠ absorptionHazardRate (0 : Fin 3) Gᵀ ρ₂ := by
  intro G ρ₁ ρ₂
  have hG : G.IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [G, Fin.sum_univ_three]⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [G]
  have habs : IsAbsorbingState (0 : Fin 3) Gᵀ := by
    rw [isAbsorbingState_iff]; intro τ; fin_cases τ <;> simp [G]
  have hnotIrr : ¬ IsMetzlerIrreducible (transientSubmatrix (0 : Fin 3) Gᵀ) := by
    intro hIrr
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have hne : ({i₁} : Finset {x : Fin 3 // x ≠ 0}) ≠ Finset.univ := fun hu ↦ by
      have hmem : i₂ ∈ ({i₁} : Finset {x : Fin 3 // x ≠ 0}) := hu ▸ Finset.mem_univ i₂
      simp [i₁, i₂] at hmem
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (isMetzlerIrreducible_iff.mp hIrr).2.2 {i₁} ⟨i₁, Finset.mem_singleton_self i₁⟩ hne
    rcases finThreeNeZero_cases a with rfl | rfl <;> rcases finThreeNeZero_cases b with rfl | rfl
    · exact ha (Finset.mem_singleton_self i₁)
    · exact absurd (congrArg Subtype.val (Finset.mem_singleton.mp hb)) (by decide)
    · simp [G] at hab
    · exact absurd (congrArg Subtype.val (Finset.mem_singleton.mp hb)) (by decide)
  have hρ₁ : IsQuasiStationaryDist (0 : Fin 3) Gᵀ ρ₁ := by
    rw [isQuasiStationaryDist_iff]
    refine ⟨rfl, fun s ↦ by fin_cases s <;> norm_num [ρ₁],
      by norm_num [ρ₁, Fin.sum_univ_three], fun s hs ↦ ?_⟩
    fin_cases s <;> first | exact False.elim (hs rfl) |
      norm_num [G, ρ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hρ₂ : IsQuasiStationaryDist (0 : Fin 3) Gᵀ ρ₂ := by
    rw [isQuasiStationaryDist_iff]
    refine ⟨rfl, fun s ↦ by fin_cases s <;> norm_num [ρ₂],
      by norm_num [ρ₂, Fin.sum_univ_three], fun s hs ↦ ?_⟩
    fin_cases s <;> first | exact False.elim (hs rfl) |
      norm_num [G, ρ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hne_ρ : ρ₁ ≠ ρ₂ := fun h ↦ by have h1 := congr_fun h 1; norm_num [ρ₁, ρ₂] at h1
  have hne_haz :
      absorptionHazardRate (0 : Fin 3) Gᵀ ρ₁ ≠ absorptionHazardRate (0 : Fin 3) Gᵀ ρ₂ := by
    norm_num [G, ρ₁, ρ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨hG, habs, hnotIrr, hρ₁, hρ₂, hne_ρ, hne_haz⟩

end Witnesses

end ProbabilityTheory
