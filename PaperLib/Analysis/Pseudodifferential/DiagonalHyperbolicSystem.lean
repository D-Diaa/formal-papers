module

public import PaperLib.Analysis.Pseudodifferential.DiagonalHyperbolicEnergy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Existence and Well-Posedness for Diagonal-Real Pseudodifferential Hyperbolic Systems

This module completes the `H⁰` existence and well-posedness theory for diagonal-real
first-order pseudodifferential hyperbolic systems on `[0, T] × ℝⁿ` of the form
`(-i) ∂_t U_j = Op(a_j(t)) U_j + ∑_k Op(b_{jk}(t)) U_k + G_j(t)`, `U(0) = U₀`,
building on the energy estimates, uniqueness theorem, and double-mollified `H²` ODE bounds
in `PaperLib.Analysis.Pseudodifferential.DiagonalHyperbolicEnergy`:

1. `PaperLib.PseudodifferentialHyperbolic.exists_diagonalHyperbolicSol_of_H2_data`: for regular
   data `U₀ ∈ H²(ℝⁿ, ℂ)^m`, `G ∈ C([0, T], H²(ℝⁿ, ℂ)^m)`, constructs an `H⁰`-solution with an
   `L²`-energy constant `C₀ > 0` independent of `U₀` and `G`, as a uniform `H⁰` limit of
   double-mollified `H²` ODE solutions.
2. `PaperLib.PseudodifferentialHyperbolic.diagonalHyperbolic_exists`: extends existence to
   arbitrary `H⁰` initial data and continuous `H⁰` forcing via Friedrichs mollifier density
   approximation, uniqueness, and the uniform `H⁰` energy bound.
3. `PaperLib.PseudodifferentialHyperbolic.diagonalHyperbolic_wellPosed`: combines existence and
   uniqueness into full `H⁰` well-posedness on `[0, T]`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Topology MeasureTheory
open scoped BesselPotentialSpace

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

/-! ### Private Auxiliary Lemmas -/

section Helpers

private lemma toDistr_copy_bessel {n : ℕ} {s₁ s₂ : ℝ} {h : s₁ = s₂}
    (u : H^{s₁}(CoordinateSpace n, ℂ)) : (u.copy s₂ h).toDistr = u.toDistr :=
  BesselPotentialSpace.toDistr_copy u h

private lemma norm_copy_bessel {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u : H^{s₁}(CoordinateSpace n, ℂ)) : ‖u.copy s₂ h‖ = ‖u‖ := by
  subst h; rw [BesselPotentialSpace.ext (BesselPotentialSpace.toDistr_copy u rfl)]

private lemma copy_eq_inclusion_bessel {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u : H^{s₁}(CoordinateSpace n, ℂ)) :
    u.copy s₂ h = BesselPotentialSpace.inclusion (le_of_eq h.symm) u :=
  BesselPotentialSpace.ext (by rw [toDistr_copy_bessel, BesselPotentialSpace.toDistr_inclusion])

private lemma norm_inclusion_apply_le {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (u : H^{s₂}(CoordinateSpace n, ℂ)) : ‖BesselPotentialSpace.inclusion h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (BesselPotentialSpace.inclusion h).le_of_opNorm_le (BesselPotentialSpace.norm_inclusion_le h) u

private lemma norm_mollifier_apply_le {n : ℕ} (s ε : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    ‖TauCeti.mollifierCLM s ε u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (TauCeti.mollifierCLM s ε).le_of_opNorm_le (TauCeti.norm_mollifierCLM_le_one s ε) u

private lemma toDistr_sum_bessel {n : ℕ} {s : ℝ} {ι : Type*} (I : Finset ι)
    (f : ι → H^{s}(CoordinateSpace n, ℂ)) :
    (∑ j ∈ I, f j).toDistr = ∑ j ∈ I, (f j).toDistr := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih, Finset.sum_insert ha]

private lemma sobolevMap_congr_symbol {n : ℕ} {s m : ℝ} {a₁ a₂ : Symbol n ℂ ℂ m}
    (h : a₁ = a₂) (h₁ : a₁.IsUniform) (h₂ : a₂.IsUniform) :
    sobolevMap s a₁ h₁ = sobolevMap s a₂ h₂ := by
  subst h; exact sobolevMap_congr_proof s a₁ h₁ h₂

private lemma tendsto_sum_add {ι α X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] {l : Filter α} (I : Finset ι)
    {f : ι → α → X} {c : ι → X} (hf : ∀ i ∈ I, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (𝓝 (∑ i ∈ I, c i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_add {ι X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] {S : Set ℝ} (I : Finset ι) {f : ι → ℝ → X}
    (hf : ∀ i ∈ I, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ I, f i t) S :=
  fun t ht ↦ tendsto_sum_add I fun i hi ↦ hf i hi t ht

private lemma inv_nat_add_one_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, (1 : ℝ) / ((k : ℝ) + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have h1 : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
  have hmul := (div_lt_iff₀ hδ).mp (hN.trans_le h1)
  linarith

private lemma continuousOnUniform_extendZero {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ if t ∈ S then a t else 0) := by
  rw [continuousOnUniform_iff] at ha ⊢
  refine ⟨fun t ht ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact ha.1 t ht,
    fun α β t₀ ht₀ ↦ (ha.2 α β t₀ ht₀).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd ht₀ h]

private lemma isUniform_extendZero {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ∀ t : ℝ, (if t ∈ S then a t else (0 : Symbol n V W m)).IsUniform := fun t ↦ by
  by_cases ht : t ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact ha.isUniform ht
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact Symbol.isUniform_zero

private lemma exists_norm_sobolevMap_family_bound_on_Icc {n : ℕ} {ι : Type*} [Finite ι]
    {s m T : ℝ} {b : ι → ℝ → Symbol n ℂ ℂ m}
    (hb : ∀ i : ι, ContinuousOnUniform (Set.Icc 0 T) (b i)) (hbU : ∀ i t, (b i t).IsUniform) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap s (b i t) (hbU i t)‖ ≤ M := by
  have _ : Fintype ι := Fintype.ofFinite ι
  choose Mi hMi0 hMi using fun i : ι ↦
    ContinuousOnUniform.exists_norm_sobolevMap_bound_on_Icc s (hb i) (hbU i)
  exact ⟨∑ i : ι, Mi i, Finset.sum_nonneg fun i _ ↦ hMi0 i, fun i t ht ↦
    (hMi i t ht).trans (Finset.single_le_sum (f := Mi) (fun k _ ↦ hMi0 k) (Finset.mem_univ i))⟩

private lemma regLowerCLM_L2_bound {n m : ℕ} {b : Fin m → Fin m → Symbol n ℂ ℂ 0}
    (hb : ∀ i j, (b i j).IsUniform) {Mb : ℝ}
    (hMb : ∀ i j, ‖sobolevMap 0 (b i j) (hb i j)‖ ≤ Mb)
    (u : Fin m → H^{0}(CoordinateSpace n, ℂ)) :
    ∑ i : Fin m, ‖regLowerCLM 0 b hb u i‖ ^ 2 ≤
      ((m : ℝ) * Mb) ^ 2 * ∑ i : Fin m, ‖u i‖ ^ 2 := by
  have hi : ∀ i : Fin m, ‖regLowerCLM 0 b hb u i‖ ≤ Mb * ∑ j : Fin m, ‖u j‖ := fun i ↦ by
    rw [regLowerCLM_apply, norm_smul, Complex.norm_I, one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_copy_bessel]
    exact (sobolevMap 0 (b i j) (hb i j)).le_of_opNorm_le (hMb i j) (u j)
  have hsq : ∀ i : Fin m, ‖regLowerCLM 0 b hb u i‖ ^ 2 ≤
      Mb ^ 2 * ((m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2) := fun i ↦ by
    have h1 : ‖regLowerCLM 0 b hb u i‖ ^ 2 ≤ (Mb * ∑ j : Fin m, ‖u j‖) ^ 2 := by
      nlinarith [hi i, norm_nonneg (regLowerCLM 0 b hb u i)]
    have h2 : (∑ j : Fin m, ‖u j‖) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun j ↦ ‖u j‖) (fun _ ↦ (1 : ℝ))
      simpa [Fintype.card_fin, mul_comm] using h
    nlinarith [sq_nonneg Mb]
  calc ∑ i : Fin m, ‖regLowerCLM 0 b hb u i‖ ^ 2
      ≤ ∑ _i : Fin m, Mb ^ 2 * ((m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hsq i
    _ = ((m : ℝ) * Mb) ^ 2 * ∑ j : Fin m, ‖u j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Fundamental theorem of calculus on `[0, T]` for `C¹([0, T], X)` functions with values in a
Banach space `X`. -/
private lemma eq_add_intervalIntegral_of_hasDerivWithinAt_Icc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ} {u du : ℝ → X}
    (hu_cont : ContinuousOn u (Set.Icc 0 T)) (hdu_cont : ContinuousOn du (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (du t) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, u t = u 0 + ∫ τ in (0 : ℝ)..t, du τ := fun t ht ↦ by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hint : ∫ τ in (0 : ℝ)..t, du τ = u t - u 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hu_cont.mono hsub)
      (fun τ hτ ↦ ?_) ((hdu_cont.mono (by rw [Set.uIcc_of_le ht.1]; exact hsub)).intervalIntegrable)
    exact (hderiv τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
  rw [hint, add_sub_cancel]

/-- Passage to the limit in an integral equation from `C¹` approximations with uniformly
convergent derivatives on `[0, T]`. -/
private lemma integral_eq_of_approx_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ} (hT : 0 ≤ T)
    {uk : ℕ → ℝ → X} {U : ℝ → X} {u₀ : X} {rhsk : ℕ → ℝ → X} {rhs : ℝ → X}
    (huk_cont : ∀ k, ContinuousOn (uk k) (Set.Icc 0 T))
    (hrhsk_cont : ∀ k, ContinuousOn (rhsk k) (Set.Icc 0 T))
    (hrhs_cont : ContinuousOn rhs (Set.Icc 0 T))
    (hderiv : ∀ k, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (uk k) (rhsk k t) (Set.Icc 0 T) t)
    (hlim0 : Tendsto (fun k ↦ uk k 0) atTop (𝓝 u₀))
    (hlim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun k ↦ uk k t) atTop (𝓝 (U t)))
    (hunif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc 0 T, ‖rhsk k t - rhs t‖ ≤ η) :
    ∀ t ∈ Set.Icc 0 T, U t = u₀ + ∫ τ in (0 : ℝ)..t, rhs τ := fun t ht ↦ by
  have hint_eq : ∀ k, uk k t = uk k 0 + ∫ τ in (0 : ℝ)..t, rhsk k τ := fun k ↦
    eq_add_intervalIntegral_of_hasDerivWithinAt_Icc (huk_cont k) (hrhsk_cont k) (hderiv k) t ht
  have hint_tend :
      Tendsto (fun k ↦ ∫ τ in (0 : ℝ)..t, rhsk k τ) atTop (𝓝 (∫ τ in (0 : ℝ)..t, rhs τ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / (T + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
    rw [← intervalIntegral.integral_sub ((hrhsk_cont k).mono hsub).intervalIntegrable
      (hrhs_cont.mono hsub).intervalIntegrable]
    have hbd : ‖∫ τ in (0 : ℝ)..t, (rhsk k τ - rhs τ)‖ ≤ (ε / (T + 1)) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [Set.uIoc_of_le ht.1] at hτ
        exact hN k hk τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
    rw [sub_zero, abs_of_nonneg ht.1] at hbd
    have hlt : (ε / (T + 1)) * t < ε := by
      calc (ε / (T + 1)) * t ≤ (ε / (T + 1)) * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < (ε / (T + 1)) * (T + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    exact hbd.trans_lt hlt
  have hL : Tendsto (fun k ↦ uk k 0 + ∫ τ in (0 : ℝ)..t, rhsk k τ) atTop (𝓝 (U t)) := by
    simpa only [← hint_eq] using hlim t ht
  exact tendsto_nhds_unique hL (hlim0.add hint_tend)

/-- Uniform Cauchy sequences of continuous functions on `S` into a complete normed space converge
uniformly on `S` to a continuous limit function. -/
private lemma exists_uniform_limit_of_uniform_cauchy {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {S : Set ℝ} {u : ℕ → ℝ → X}
    (hu_cont : ∀ k, ContinuousOn (u k) S)
    (hcauchy : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ S, ‖u k t - u l t‖ ≤ η) :
    ∃ U : ℝ → X, ContinuousOn U S ∧
      (∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ S, ‖u k t - U t‖ ≤ η) ∧
      (∀ t ∈ S, Tendsto (fun k ↦ u k t) atTop (𝓝 (U t))) := by
  classical
  have hconv : ∀ t ∈ S, ∃ x : X, Tendsto (fun k ↦ u k t) atTop (𝓝 x) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    exact ⟨N, fun k hk l hl ↦ by
      rw [dist_eq_norm]; exact (hN k hk l hl t ht).trans_lt (half_lt_self hε)⟩
  let U : ℝ → X := fun t ↦ if ht : t ∈ S then Classical.choose (hconv t ht) else 0
  have htend : ∀ t ∈ S, Tendsto (fun k ↦ u k t) atTop (𝓝 (U t)) := fun t ht ↦ by
    simpa only [U, ht, ↓reduceDIte] using Classical.choose_spec (hconv t ht)
  have hunif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ S, ‖u k t - U t‖ ≤ η := fun η hη ↦ by
    obtain ⟨N, hN⟩ := hcauchy η hη
    refine ⟨N, fun k hk t ht ↦ ?_⟩
    exact le_of_tendsto ((tendsto_const_nhds.sub (htend t ht)).norm) (by
      filter_upwards [eventually_ge_atTop N] with l hl; exact hN k hk l hl t ht)
  have htu : TendstoUniformlyOn u U atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk t ht
    rw [dist_eq_norm, norm_sub_rev]
    exact (hN k hk t ht).trans_lt (half_lt_self hε)
  exact ⟨U, htu.continuousOn (Eventually.of_forall hu_cont).frequently, hunif, htend⟩

/-- The `H⁻¹`-valued right-hand side `i (Op(a'_i(t)) U_i(t) + ∑_j Op(b'_{ij}(t)) U_j(t) + G_i(t))`.
-/
private noncomputable def hyperbolicRhs {n m : ℕ}
    (a' : Fin m → ℝ → Symbol n ℂ ℂ 1) (ha'U : ∀ i t, (a' i t).IsUniform)
    (b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0) (hb'U : ∀ i j t, (b' i j t).IsUniform)
    (U G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)) (i : Fin m) (t : ℝ) :
    H^{-1}(CoordinateSpace n, ℂ) :=
  (Complex.I : ℂ) • (sobolevMap 0 (a' i t) (ha'U i t) (U i t)).copy (-1) (by ring) +
    (Complex.I : ℂ) • ∑ j : Fin m,
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
        (sobolevMap 0 (b' i j t) (hb'U i j t) (U j t)) +
    (Complex.I : ℂ) • BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (G i t)

private lemma continuousOn_hyperbolicRhs {n m : ℕ} {T : ℝ}
    {a' : Fin m → ℝ → Symbol n ℂ ℂ 1} (ha'_cont : ∀ i, ContinuousOnUniform (Set.Icc 0 T) (a' i))
    (ha'U : ∀ i t, (a' i t).IsUniform)
    {b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hb'_cont : ∀ i j, ContinuousOnUniform (Set.Icc 0 T) (b' i j))
    (hb'U : ∀ i j t, (b' i j t).IsUniform)
    {U G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)}
    (hU_cont : ∀ i, ContinuousOn (U i) (Set.Icc 0 T))
    (hG_cont : ∀ i, ContinuousOn (G i) (Set.Icc 0 T)) (i : Fin m) :
    ContinuousOn (hyperbolicRhs a' ha'U b' hb'U U G i) (Set.Icc 0 T) := by
  have ha_c : ContinuousOn
      (fun t ↦ (Complex.I : ℂ) •
        (sobolevMap 0 (a' i t) (ha'U i t) (U i t)).copy (-1) (by ring)) (Set.Icc 0 T) := by
    have heq :
        (fun t ↦ (Complex.I : ℂ) •
            (sobolevMap 0 (a' i t) (ha'U i t) (U i t)).copy (-1) (by ring)) =
          fun t ↦ (Complex.I : ℂ) • BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 1)
            (sobolevMap 0 (a' i t) (ha'U i t) (U i t)) :=
      funext fun t ↦ congrArg ((Complex.I : ℂ) • ·) (copy_eq_inclusion_bessel (by ring) _)
    rw [heq]
    exact (continuous_const_smul (Complex.I : ℂ)).comp_continuousOn
      ((BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤
        0 - 1)).continuous.comp_continuousOn
        ((ContinuousOnUniform.continuousOn_sobolevMap_general 0 (ha'_cont i) (ha'U i)).clm_apply
          (hU_cont i)))
  have hb_c : ContinuousOn
      (fun t ↦ (Complex.I : ℂ) • ∑ j : Fin m,
        BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
          (sobolevMap 0 (b' i j t) (hb'U i j t) (U j t))) (Set.Icc 0 T) :=
    (continuous_const_smul (Complex.I : ℂ)).comp_continuousOn
      (continuousOn_sum_add Finset.univ fun j _ ↦
        (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤
          0 - 0)).continuous.comp_continuousOn
          ((ContinuousOnUniform.continuousOn_sobolevMap_general 0
            (hb'_cont i j) (hb'U i j)).clm_apply (hU_cont j)))
  have hG_c : ContinuousOn
      (fun t ↦ (Complex.I : ℂ) •
        BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (G i t)) (Set.Icc 0 T) :=
    (continuous_const_smul (Complex.I : ℂ)).comp_continuousOn
      ((BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)).continuous.comp_continuousOn
        (hG_cont i))
  exact (ha_c.add hb_c).add hG_c

private lemma isDiagonalHyperbolicSol_of_integral_eq {n m : ℕ} {T : ℝ}
    {a a' : Fin m → ℝ → Symbol n ℂ ℂ 1}
    (ha_eq : ∀ i, ∀ t ∈ Set.Icc 0 T, a' i t = a i t)
    (ha'_cont : ∀ i, ContinuousOnUniform (Set.Icc 0 T) (a' i))
    (ha'U : ∀ i t, (a' i t).IsUniform)
    {b b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hb_eq : ∀ i j, ∀ t ∈ Set.Icc 0 T, b' i j t = b i j t)
    (hb'_cont : ∀ i j, ContinuousOnUniform (Set.Icc 0 T) (b' i j))
    (hb'U : ∀ i j t, (b' i j t).IsUniform)
    {U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ)}
    {G U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)}
    (hU_cont : ∀ i, ContinuousOn (U i) (Set.Icc 0 T))
    (hG_cont : ∀ i, ContinuousOn (G i) (Set.Icc 0 T))
    (hU_0 : ∀ i, U i 0 = U₀ i)
    (hU_int : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T,
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U i t) =
        BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U₀ i) +
          ∫ τ in (0 : ℝ)..t, hyperbolicRhs a' ha'U b' hb'U U G i τ) :
    IsDiagonalHyperbolicSol T a b U₀ G U := by
  rw [isDiagonalHyperbolicSol_iff]
  have hrhs_cont : ∀ i, ContinuousOn (hyperbolicRhs a' ha'U b' hb'U U G i) (Set.Icc 0 T) :=
    continuousOn_hyperbolicRhs ha'_cont ha'U hb'_cont hb'U hU_cont hG_cont
  refine ⟨hU_cont, hU_0, hyperbolicRhs a' ha'U b' hb'U U G, hrhs_cont, fun i t ht ↦ ?_,
    fun t ht ha hb i ↦ ?_⟩
  · have hder :=
      (hasDerivWithinAt_const t (Set.Icc 0 T)
        (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U₀ i))).add
        (TauCeti.hasDerivWithinAt_integral_Icc (hrhs_cont i) ht)
    rw [zero_add] at hder
    exact hder.congr (fun τ hτ ↦ hU_int i τ hτ) (hU_int i t ht)
  · dsimp only [hyperbolicRhs]
    have hI : (-Complex.I : ℂ) * Complex.I = 1 := by simp
    simp only [BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_smul,
      toDistr_copy_bessel, BesselPotentialSpace.toDistr_inclusion, toDistr_sum_bessel,
      smul_add, smul_smul, hI, one_smul]
    rw [sobolevMap_congr_symbol (s := 0) (ha_eq i t ht) (ha'U i t) (ha i)]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sobolevMap_congr_symbol (s := 0) (hb_eq i j t ht) (hb'U i j t) (hb i j)]

private lemma inclusion_doubleMollDiagCLM_H2 {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a : Fin m → Symbol n ℂ ℂ 1) (ha : ∀ i, (a i).IsUniform)
    (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m) :
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
        (doubleMollDiagCLM 2 hε a ha u i) =
      doubleMollDiagCLM 0 hε a ha
        (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u j)) i := by
  have hlift :
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) + 1 ≤ 2 + 1)
          (TauCeti.mollifierLift1CLM 2 hε (u i)) =
        TauCeti.mollifierLift1CLM 0 hε
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u i)) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_inclusion,
      ← BesselPotentialSpace.toDistr_inclusion (show (2 : ℝ) ≤ 2 + 1 by linarith),
      TauCeti.inclusion_mollifierLift1CLM,
      ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 2 by linarith),
      TauCeti.inclusion_mollifierCLM,
      ← TauCeti.inclusion_mollifierLift1CLM 0 hε, BesselPotentialSpace.toDistr_inclusion]
  rw [doubleMollDiagCLM_apply, doubleMollDiagCLM_apply, map_smul, TauCeti.inclusion_mollifierCLM]
  congr 2
  apply BesselPotentialSpace.ext
  have hinc := congrArg (fun L ↦ (L (TauCeti.mollifierLift1CLM 2 hε (u i))).toDistr)
    (inclusion_comp_sobolevMap (by linarith : (0 : ℝ) + 1 ≤ 2 + 1) (a i) (ha i))
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hinc
  rw [BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel, toDistr_copy_bessel,
    ← hlift, hinc]

private lemma inclusion_regLowerCLM_H2 {n m : ℕ}
    (b : Fin m → Fin m → Symbol n ℂ ℂ 0) (hb : ∀ i j, (b i j).IsUniform)
    (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m) :
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
        (regLowerCLM 2 b hb u i) =
      regLowerCLM 0 b hb
        (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u j)) i := by
  rw [regLowerCLM_apply, regLowerCLM_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply BesselPotentialSpace.ext
  have hinc := congrArg (fun L ↦ (L (u j)).toDistr)
    (inclusion_comp_sobolevMap (by linarith : (0 : ℝ) ≤ 2) (b i j) (hb i j))
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hinc
  rw [BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel, toDistr_copy_bessel, hinc]

/-- Difference bound in `H⁰` between two double-mollified diagonal operators applied to an `H²`
vector `u`. -/
private lemma norm_doubleMollDiag_sub_H0_of_H2 {n m : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (a : Fin m → Symbol n ℂ ℂ 1) (ha : ∀ i, (a i).IsUniform)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ i, ‖sobolevMap 1 (a i) (ha i)‖ ≤ M₁)
    (hM₂ : ∀ i, ‖sobolevMap 2 (a i) (ha i)‖ ≤ M₂)
    (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m) :
    ‖doubleMollDiagCLM 0 hε₁ a ha
          (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u j)) i -
        doubleMollDiagCLM 0 hε₂ a ha
          (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u j)) i‖ ≤
      ((M₂ + M₁) / 2) * (ε₁ + ε₂) * ‖u i‖ := by
  let v : H^{2}(CoordinateSpace n, ℂ) := u i
  let w₁ : H^{0 + 1}(CoordinateSpace n, ℂ) :=
    (sobolevMap 2 (a i) (ha i) (TauCeti.mollifierCLM 2 ε₁ v)).copy (0 + 1) (by ring)
  let w₂ : H^{0 + 1}(CoordinateSpace n, ℂ) :=
    (sobolevMap 2 (a i) (ha i) (TauCeti.mollifierCLM 2 ε₂ v)).copy (0 + 1) (by ring)
  have hterm_eq : ∀ {ε : ℝ} (hε : 0 < ε),
      doubleMollDiagCLM 0 hε a ha
          (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u j)) i =
        (Complex.I : ℂ) • TauCeti.mollifierCLM 0 ε
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 + 1)
            ((sobolevMap 2 (a i) (ha i) (TauCeti.mollifierCLM 2 ε v)).copy (0 + 1) (by ring))) := by
    intro ε hε
    rw [doubleMollDiagCLM_apply]
    congr 2
    apply BesselPotentialSpace.ext
    rw [toDistr_copy_bessel, BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel]
    have hlift :
        TauCeti.mollifierLift1CLM 0 hε
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) v) =
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) + 1 ≤ 2)
            (TauCeti.mollifierCLM 2 ε v) := by
      apply BesselPotentialSpace.ext
      rw [← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
        TauCeti.inclusion_mollifierLift1CLM, ← TauCeti.inclusion_mollifierCLM,
        BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion]
    have hinc := congrArg (fun L ↦ (L (TauCeti.mollifierCLM 2 ε v)).toDistr)
      (inclusion_comp_sobolevMap (by linarith : (0 : ℝ) + 1 ≤ 2) (a i) (ha i))
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hinc
    rw [hlift, ← hinc]
  rw [hterm_eq hε₁, hterm_eq hε₂, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  let inc01 : H^{0 + 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 + 1)
  have hsplit :
      TauCeti.mollifierCLM 0 ε₁ (inc01 w₁) - TauCeti.mollifierCLM 0 ε₂ (inc01 w₂) =
        (TauCeti.mollifierCLM 0 ε₁ (inc01 w₁) - inc01 w₁) +
          (inc01 w₁ - TauCeti.mollifierCLM 0 ε₂ (inc01 w₁)) +
          TauCeti.mollifierCLM 0 ε₂ (inc01 (w₁ - w₂)) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have hw₁_norm : ‖w₁‖ ≤ M₂ * ‖v‖ := by
    dsimp only [w₁]; rw [norm_copy_bessel]
    exact ((sobolevMap 2 (a i) (ha i)).le_of_opNorm_le (hM₂ i) _).trans
      (mul_le_mul_of_nonneg_left (norm_mollifier_apply_le 2 ε₁ v) hM₂0)
  have h1 : ‖TauCeti.mollifierCLM 0 ε₁ (inc01 w₁) - inc01 w₁‖ ≤ (ε₁ / 2) * (M₂ * ‖v‖) := by
    rw [norm_sub_rev]
    have h := TauCeti.norm_sub_mollifierCLM_le_of_inclusion 0 ε₁ w₁
    rw [abs_of_pos hε₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw₁_norm (by positivity))
  have h2 : ‖inc01 w₁ - TauCeti.mollifierCLM 0 ε₂ (inc01 w₁)‖ ≤ (ε₂ / 2) * (M₂ * ‖v‖) := by
    have h := TauCeti.norm_sub_mollifierCLM_le_of_inclusion 0 ε₂ w₁
    rw [abs_of_pos hε₂] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw₁_norm (by positivity))
  have h3 : ‖TauCeti.mollifierCLM 0 ε₂ (inc01 (w₁ - w₂))‖ ≤
      M₁ * ((ε₁ + ε₂) / 2 * ‖v‖) := by
    refine (norm_mollifier_apply_le 0 ε₂ _).trans ?_
    let v' : H^{1 + 1}(CoordinateSpace n, ℂ) := v.copy (1 + 1) (by ring)
    let inc12 : H^{1 + 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{1}(CoordinateSpace n, ℂ) :=
      BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ 1 + 1)
    have hdiff_eq :
        inc01 (w₁ - w₂) =
          (sobolevMap 1 (a i) (ha i)
            (TauCeti.mollifierCLM 1 ε₁ (inc12 v') - TauCeti.mollifierCLM 1 ε₂ (inc12 v'))).copy 0
            (by ring) := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_sub,
        toDistr_copy_bessel, toDistr_copy_bessel, toDistr_copy_bessel,
        ← BesselPotentialSpace.toDistr_sub, ← map_sub]
      have harg :
          TauCeti.mollifierCLM 1 ε₁ (inc12 v') - TauCeti.mollifierCLM 1 ε₂ (inc12 v') =
            BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ 2)
              (TauCeti.mollifierCLM 2 ε₁ v - TauCeti.mollifierCLM 2 ε₂ v) := by
        apply BesselPotentialSpace.ext
        rw [map_sub, TauCeti.inclusion_mollifierCLM, TauCeti.inclusion_mollifierCLM,
          BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_sub]
        have hinc : inc12 v' = BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ 2) v := by
          apply BesselPotentialSpace.ext
          rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
            toDistr_copy_bessel]
        rw [hinc]
      have hinc := congrArg
        (fun L ↦ (L (TauCeti.mollifierCLM 2 ε₁ v - TauCeti.mollifierCLM 2 ε₂ v)).toDistr)
        (inclusion_comp_sobolevMap (by linarith : (1 : ℝ) ≤ 2) (a i) (ha i))
      simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hinc
      rw [harg, hinc]
    rw [hdiff_eq, norm_copy_bessel]
    refine ((sobolevMap 1 (a i) (ha i)).le_of_opNorm_le (hM₁ i) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM₁0
    have htri :
        ‖TauCeti.mollifierCLM 1 ε₁ (inc12 v') - TauCeti.mollifierCLM 1 ε₂ (inc12 v')‖ ≤
          ‖inc12 v' - TauCeti.mollifierCLM 1 ε₁ (inc12 v')‖ +
            ‖inc12 v' - TauCeti.mollifierCLM 1 ε₂ (inc12 v')‖ := by
      have heq :
          TauCeti.mollifierCLM 1 ε₁ (inc12 v') - TauCeti.mollifierCLM 1 ε₂ (inc12 v') =
            (TauCeti.mollifierCLM 1 ε₁ (inc12 v') - inc12 v') +
              (inc12 v' - TauCeti.mollifierCLM 1 ε₂ (inc12 v')) := by abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev]
    have ha1 := TauCeti.norm_sub_mollifierCLM_le_of_inclusion 1 ε₁ v'
    have ha2 := TauCeti.norm_sub_mollifierCLM_le_of_inclusion 1 ε₂ v'
    rw [abs_of_pos hε₁, norm_copy_bessel] at ha1
    rw [abs_of_pos hε₂, norm_copy_bessel] at ha2
    exact htri.trans (by linarith)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- `H⁻¹` approximation error for the double-mollified principal term at regular `H²` vectors. -/
private lemma norm_inclusion_doubleMollDiag_sub_Hneg1 {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a : Fin m → Symbol n ℂ ℂ 1) (ha : ∀ i, (a i).IsUniform)
    {M₀ M₁ : ℝ} (hM₀0 : 0 ≤ M₀) (hM₁0 : 0 ≤ M₁)
    (hM₀ : ∀ i, ‖sobolevMap 0 (a i) (ha i)‖ ≤ M₀)
    (hM₁ : ∀ i, ‖sobolevMap (0 + 1) (a i) (ha i)‖ ≤ M₁)
    (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (v : H^{0}(CoordinateSpace n, ℂ)) (i : Fin m) :
    ‖BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          (doubleMollDiagCLM 0 hε a ha
            (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u j)) i) -
        (Complex.I : ℂ) • (sobolevMap 0 (a i) (ha i) v).copy (-1) (by ring)‖ ≤
      (ε / 2) * (M₁ * ‖u i‖) +
        M₀ * (‖BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (u i) - v‖ +
          ‖TauCeti.mollifierCLM 0 ε v - v‖) := by
  let inc02 : H^{2}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
  let z : H^{-1 + 1}(CoordinateSpace n, ℂ) :=
    (sobolevMap (0 + 1) (a i) (ha i) (TauCeti.mollifierLift1CLM 0 hε (inc02 (u i)))).copy (-1 + 1)
      (by ring)
  let incN10 : H^{-1 + 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{-1}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ -1 + 1)
  have h1 :
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          (doubleMollDiagCLM 0 hε a ha (fun j ↦ inc02 (u j)) i) =
        (Complex.I : ℂ) • TauCeti.mollifierCLM (-1) ε (incN10 z) := by
    rw [doubleMollDiagCLM_apply, map_smul, TauCeti.inclusion_mollifierCLM]
    congr 2
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel,
      BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel]
  have h2 :
      incN10 z =
        (sobolevMap 0 (a i) (ha i) (TauCeti.mollifierCLM 0 ε (inc02 (u i)))).copy (-1) (by ring)
          := by
    apply BesselPotentialSpace.ext
    have hinc := congrArg
      (fun L ↦ (L (TauCeti.mollifierLift1CLM 0 hε (inc02 (u i)))).toDistr)
      (inclusion_comp_sobolevMap (by linarith : (0 : ℝ) ≤ 0 + 1) (a i) (ha i))
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hinc
    rw [BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel, toDistr_copy_bessel,
      ← TauCeti.inclusion_mollifierLift1CLM 0 hε (inc02 (u i)), hinc]
  rw [h1, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  have hsplit :
      TauCeti.mollifierCLM (-1) ε (incN10 z) - (sobolevMap 0 (a i) (ha i) v).copy (-1) (by ring) =
        (TauCeti.mollifierCLM (-1) ε (incN10 z) - incN10 z) +
          (sobolevMap 0 (a i) (ha i) (TauCeti.mollifierCLM 0 ε (inc02 (u i)) - v)).copy (-1)
            (by ring) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_sub, h2, map_sub, toDistr_copy_bessel, toDistr_copy_bessel,
      toDistr_copy_bessel, BesselPotentialSpace.toDistr_sub]
    abel
  rw [hsplit]
  have hz_norm : ‖z‖ ≤ M₁ * ‖u i‖ := by
    dsimp only [z]; rw [norm_copy_bessel]
    have hlift_eq :
        TauCeti.mollifierLift1CLM 0 hε (inc02 (u i)) =
          TauCeti.mollifierCLM (0 + 1) ε
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) + 1 ≤ 2) (u i)) := by
      apply BesselPotentialSpace.ext
      rw [← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
        TauCeti.inclusion_mollifierLift1CLM,
        ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
        TauCeti.inclusion_mollifierCLM]
      congr 2
      apply BesselPotentialSpace.ext
      dsimp only [inc02]
      rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_inclusion]
    rw [hlift_eq]
    exact ((sobolevMap (0 + 1) (a i) (ha i)).le_of_opNorm_le (hM₁ i) _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_mollifier_apply_le (0 + 1) ε _).trans (norm_inclusion_apply_le _ (u i))) hM₁0)
  have hA : ‖TauCeti.mollifierCLM (-1) ε (incN10 z) - incN10 z‖ ≤ (ε / 2) * (M₁ * ‖u i‖) := by
    rw [norm_sub_rev]
    have h := TauCeti.norm_sub_mollifierCLM_le_of_inclusion (-1) ε z
    rw [abs_of_pos hε] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
  have hB :
      ‖(sobolevMap 0 (a i) (ha i) (TauCeti.mollifierCLM 0 ε (inc02 (u i)) - v)).copy (-1)
          (by ring)‖ ≤
        M₀ * (‖inc02 (u i) - v‖ + ‖TauCeti.mollifierCLM 0 ε v - v‖) := by
    rw [norm_copy_bessel]
    refine ((sobolevMap 0 (a i) (ha i)).le_of_opNorm_le (hM₀ i) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM₀0
    have htri :
        TauCeti.mollifierCLM 0 ε (inc02 (u i)) - v =
          TauCeti.mollifierCLM 0 ε (inc02 (u i) - v) + (TauCeti.mollifierCLM 0 ε v - v) := by
      rw [map_sub]; abel
    rw [htri]
    exact (norm_add_le _ _).trans (add_le_add (norm_mollifier_apply_le 0 ε _) le_rfl)
  exact (norm_add_le _ _).trans (add_le_add hA hB)

/-- Uniform convergence in `H⁻¹` of the double-mollified ODE derivatives to `hyperbolicRhs`. -/
private lemma h2_ode_rhs_unif {n m : ℕ} {T : ℝ}
    {a' : Fin m → ℝ → Symbol n ℂ ℂ 1} (ha'U : ∀ i t, (a' i t).IsUniform)
    {b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0} (hb'U : ∀ i j t, (b' i j t).IsUniform)
    {Ma0 Ma01 Mb M₂ : ℝ} (hMa0_nn : 0 ≤ Ma0) (hMa01_nn : 0 ≤ Ma01) (hMb0 : 0 ≤ Mb) (hM₂0 : 0 ≤ M₂)
    (hMa0 : ∀ i, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 0 (a' i t) (ha'U i t)‖ ≤ Ma0)
    (hMa01 : ∀ i, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap (0 + 1) (a' i t) (ha'U i t)‖ ≤ Ma01)
    (hMb : ∀ i j, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 0 (b' i j t) (hb'U i j t)‖ ≤ Mb)
    {Uk : ℕ → ℝ → Fin m → H^{2}(CoordinateSpace n, ℂ)}
    (hUk_unif : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖Uk k t i‖ ≤ M₂)
    {Uvec : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ)}
    (hU_cont : ∀ i, ContinuousOn (fun t ↦ Uvec t i) (Set.Icc 0 T))
    (hUvec_unif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖(fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t i)) -
        Uvec t‖ ≤ η)
    (G : Fin m → ℝ → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m) :
    ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          ((doubleMollDiagCLM 0 (show (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) by positivity)
              (fun r ↦ a' r t) (fun r ↦ ha'U r t)
              (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t j)) +
            regLowerCLM 0 (fun r s ↦ b' r s t) (fun r s ↦ hb'U r s t)
              (fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t j)) +
            (Complex.I : ℂ) • fun j ↦
              BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (G j t)) i) -
        hyperbolicRhs a' ha'U b' hb'U (fun j τ ↦ Uvec τ j)
          (fun j τ ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (G j τ)) i t‖ ≤
        η := fun η hη ↦ by
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  let r₁ : ℝ := η / (3 * (Ma01 * M₂ + 1))
  let r₂ : ℝ := η / (3 * (Ma0 + (m : ℝ) * Mb + 1))
  let r₃ : ℝ := η / (3 * (Ma0 + 1))
  obtain ⟨N₁, hN₁⟩ := inv_nat_add_one_lt (show 0 < 2 * r₁ by positivity)
  obtain ⟨N₂, hN₂⟩ := hUvec_unif r₂ (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := TauCeti.uniform_tendsto_mollifierCLM_on_Icc (hU_cont i)
    (show 0 < r₃ by positivity)
  obtain ⟨N₃, hN₃⟩ := inv_nat_add_one_lt hδ_pos
  refine ⟨max N₁ (max N₂ N₃), fun k hk t ht ↦ ?_⟩
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : N₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk3 : N₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  let uk_t : Fin m → H^{0}(CoordinateSpace n, ℂ) :=
    fun j ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t j)
  have hsplit :
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          ((doubleMollDiagCLM 0 (hε k) (fun r ↦ a' r t) (fun r ↦ ha'U r t) uk_t +
            regLowerCLM 0 (fun r s ↦ b' r s t) (fun r s ↦ hb'U r s t) uk_t +
            (Complex.I : ℂ) • fun j ↦
              BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (G j t)) i) -
        hyperbolicRhs a' ha'U b' hb'U (fun j τ ↦ Uvec τ j)
          (fun j τ ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (G j τ)) i t =
        (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
            (doubleMollDiagCLM 0 (hε k) (fun r ↦ a' r t) (fun r ↦ ha'U r t) uk_t i) -
          (Complex.I : ℂ) • (sobolevMap 0 (a' i t) (ha'U i t) (Uvec t i)).copy (-1) (by ring)) +
        (Complex.I : ℂ) • ∑ j : Fin m,
          BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
            (sobolevMap 0 (b' i j t) (hb'U i j t) (uk_t j - Uvec t j)) := by
    apply BesselPotentialSpace.ext
    dsimp only [hyperbolicRhs]
    simp only [Pi.add_apply, Pi.smul_apply, regLowerCLM_apply, map_add, map_smul, map_sum,
      BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_inclusion,
      toDistr_copy_bessel, toDistr_sum_bessel, map_sub, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hsplit]
  have hA :
      ‖BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          (doubleMollDiagCLM 0 (hε k) (fun r ↦ a' r t) (fun r ↦ ha'U r t) uk_t i) -
        (Complex.I : ℂ) • (sobolevMap 0 (a' i t) (ha'U i t) (Uvec t i)).copy (-1) (by ring)‖ ≤
      (ε k / 2) * (Ma01 * M₂) +
        Ma0 * (‖uk_t - Uvec t‖ + ‖TauCeti.mollifierCLM 0 (ε k) (Uvec t i) - Uvec t i‖) := by
    have hbd := norm_inclusion_doubleMollDiag_sub_Hneg1 (hε k) (fun r ↦ a' r t) (fun r ↦ ha'U r t)
      hMa0_nn hMa01_nn (fun r ↦ hMa0 r t ht) (fun r ↦ hMa01 r t ht) (Uk k t) (Uvec t i) i
    exact hbd.trans (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hUk_unif k t ht i) hMa01_nn)
        (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (norm_le_pi_norm (uk_t - Uvec t) i) le_rfl) hMa0_nn))
  have hB : ‖(Complex.I : ℂ) • ∑ j : Fin m,
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
        (sobolevMap 0 (b' i j t) (hb'U i j t) (uk_t j - Uvec t j))‖ ≤
      (m : ℝ) * Mb * ‖uk_t - Uvec t‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (norm_inclusion_apply_le _ _).trans
        (((sobolevMap 0 (b' i j t) (hb'U i j t)).le_of_opNorm_le (hMb i j t ht) _).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (uk_t - Uvec t) j) hMb0))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hεk1 : ε k / 2 ≤ r₁ := by have hlt := hN₁ k hk1; dsimp only [ε]; linarith
  have hmoll_lt : ‖TauCeti.mollifierCLM 0 (ε k) (Uvec t i) - Uvec t i‖ ≤ r₃ :=
    (hδ (ε k) (by rw [abs_of_pos (hε k)]; exact hN₃ k hk3) t ht).le
  have hdiff_lt : ‖uk_t - Uvec t‖ ≤ r₂ := hN₂ k hk2 t ht
  have hpart1 : (ε k / 2) * (Ma01 * M₂) ≤ η / 3 :=
    (mul_le_mul hεk1 (show Ma01 * M₂ ≤ Ma01 * M₂ + 1 by linarith) (by positivity)
      (by positivity)).trans_eq
      (by dsimp only [r₁]; field_simp [show Ma01 * M₂ + 1 ≠ 0 by positivity])
  have hpart2 : (Ma0 + (m : ℝ) * Mb) * ‖uk_t - Uvec t‖ ≤ η / 3 :=
    (mul_le_mul (show Ma0 + (m : ℝ) * Mb ≤ Ma0 + (m : ℝ) * Mb + 1 by linarith) hdiff_lt
      (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [r₂]; field_simp [show Ma0 + (m : ℝ) * Mb + 1 ≠ 0 by positivity])
  have hpart3 : Ma0 * ‖TauCeti.mollifierCLM 0 (ε k) (Uvec t i) - Uvec t i‖ ≤ η / 3 :=
    (mul_le_mul (show Ma0 ≤ Ma0 + 1 by linarith) hmoll_lt (norm_nonneg _)
      (by positivity)).trans_eq
      (by dsimp only [r₃]; field_simp [show Ma0 + 1 ≠ 0 by positivity])
  exact (norm_add_le _ _).trans (by linarith)

/-- Uniform Cauchy property of the embedded `H²` double-mollified ODE solutions in `H⁰`. -/
private lemma h2_ode_seq_cauchy {n m : ℕ} {T C₀ : ℝ} (hT : 0 < T) (hC₀_pos : 0 < C₀)
    {a' : Fin m → ℝ → Symbol n ℂ ℂ 1} (ha'_cont : ∀ i, ContinuousOnUniform (Set.Icc 0 T) (a' i))
    (ha'U : ∀ i t, (a' i t).IsUniform)
    {B0 : ℝ → (Fin m → H^{0}(CoordinateSpace n, ℂ)) →L[ℂ] (Fin m → H^{0}(CoordinateSpace n, ℂ))}
    (hH0_energy : ∀ {ε : ℝ} (hε : 0 < ε) {U F : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ)},
      ContinuousOn U (Set.Icc 0 T) → ContinuousOn F (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt U
          (doubleMollDiagCLM 0 hε (fun i ↦ a' i t) (fun i ↦ ha'U i t) (U t) + B0 t (U t) + F t)
          (Set.Icc 0 T) t) →
      ∀ t ∈ Set.Icc 0 T,
        ∑ i : Fin m, ‖U t i‖ ^ 2 ≤
          C₀ * (∑ i : Fin m, ‖U 0 i‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖F τ i‖ ^ 2))
    {Ma1 Ma2 M₂ : ℝ} (hMa1_nn : 0 ≤ Ma1) (hMa2_nn : 0 ≤ Ma2)
    (hMa1 : ∀ i, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 1 (a' i t) (ha'U i t)‖ ≤ Ma1)
    (hMa2 : ∀ i, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 2 (a' i t) (ha'U i t)‖ ≤ Ma2)
    {Uk : ℕ → ℝ → Fin m → H^{2}(CoordinateSpace n, ℂ)}
    {U₀ : Fin m → H^{2}(CoordinateSpace n, ℂ)}
    {F0 : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ)}
    (hUk_unif : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖Uk k t i‖ ≤ M₂)
    (huk_cont : ∀ k, ContinuousOn
      (fun t i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t i))
      (Set.Icc 0 T))
    (huk_0 : ∀ k, (fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k 0 i)) =
      fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (U₀ i))
    (huk_deriv : ∀ k, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt
        (fun τ i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k τ i))
        (doubleMollDiagCLM 0 (show (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) by positivity)
            (fun i ↦ a' i t) (fun i ↦ ha'U i t)
            (fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t i)) +
          B0 t (fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t i)) +
          F0 t) (Set.Icc 0 T) t) :
    ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖(fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t i)) -
        (fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk l t i))‖ ≤ η := by
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  let uk : ℕ → ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) :=
    fun k t i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Uk k t i)
  let K_diff : ℝ := (m : ℝ) * (((Ma2 + Ma1) / 2) * M₂) ^ 2
  have hKdiff0 : 0 ≤ K_diff := by positivity
  have hdiff_bd : ∀ k l, ∀ t ∈ Set.Icc 0 T,
      ‖uk k t - uk l t‖ ≤ Real.sqrt (C₀ * T * K_diff) * (ε k + ε l) := fun k l t ht ↦ by
    let D : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) := fun τ ↦ uk k τ - uk l τ
    let Ekl : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) := fun τ ↦
      doubleMollDiagCLM 0 (hε k) (fun i ↦ a' i τ) (fun i ↦ ha'U i τ) (uk l τ) -
        doubleMollDiagCLM 0 (hε l) (fun i ↦ a' i τ) (fun i ↦ ha'U i τ) (uk l τ)
    have hD_cont : ContinuousOn D (Set.Icc 0 T) := (huk_cont k).sub (huk_cont l)
    have hEkl_cont : ContinuousOn Ekl (Set.Icc 0 T) :=
      ((continuousOn_doubleMollDiagCLM 0 (hε k) ha'_cont ha'U).clm_apply (huk_cont l)).sub
        ((continuousOn_doubleMollDiagCLM 0 (hε l) ha'_cont ha'U).clm_apply (huk_cont l))
    have hD_deriv : ∀ τ ∈ Set.Icc 0 T,
        HasDerivWithinAt D
          (doubleMollDiagCLM 0 (hε k) (fun i ↦ a' i τ) (fun i ↦ ha'U i τ) (D τ) +
            B0 τ (D τ) + Ekl τ) (Set.Icc 0 T) τ := fun τ hτ ↦ by
      have hd := (huk_deriv k τ hτ).sub (huk_deriv l τ hτ)
      have hrhs :
          (doubleMollDiagCLM 0 (hε k) (fun i ↦ a' i τ) (fun i ↦ ha'U i τ) (uk k τ) +
              B0 τ (uk k τ) + F0 τ) -
            (doubleMollDiagCLM 0 (hε l) (fun i ↦ a' i τ) (fun i ↦ ha'U i τ) (uk l τ) +
              B0 τ (uk l τ) + F0 τ) =
            doubleMollDiagCLM 0 (hε k) (fun i ↦ a' i τ) (fun i ↦ ha'U i τ) (D τ) +
              B0 τ (D τ) + Ekl τ := by
        dsimp only [D, Ekl]; rw [map_sub, map_sub]; abel
      rwa [hrhs] at hd
    have hEkl_sum : ∀ τ ∈ Set.Icc 0 T,
        ∑ i : Fin m, ‖Ekl τ i‖ ^ 2 ≤ K_diff * (ε k + ε l) ^ 2 := fun τ hτ ↦ by
      have hi : ∀ i : Fin m,
          ‖Ekl τ i‖ ^ 2 ≤ ((((Ma2 + Ma1) / 2) * M₂) * (ε k + ε l)) ^ 2 := fun i ↦ by
        have h1 := norm_doubleMollDiag_sub_H0_of_H2 (hε k) (hε l)
          (fun r ↦ a' r τ) (fun r ↦ ha'U r τ) hMa1_nn hMa2_nn
          (fun r ↦ hMa1 r τ hτ) (fun r ↦ hMa2 r τ hτ) (Uk l τ) i
        have h2 : ‖Ekl τ i‖ ≤ (((Ma2 + Ma1) / 2) * M₂) * (ε k + ε l) :=
          h1.trans ((mul_le_mul_of_nonneg_left (hUk_unif l τ hτ i) (by positivity)).trans_eq
            (by ring))
        nlinarith [norm_nonneg (Ekl τ i), h2]
      calc ∑ i : Fin m, ‖Ekl τ i‖ ^ 2
          ≤ ∑ _i : Fin m, ((((Ma2 + Ma1) / 2) * M₂) * (ε k + ε l)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hi i
        _ = K_diff * (ε k + ε l) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [K_diff]; ring
    have he := hH0_energy (hε k) hD_cont hEkl_cont hD_deriv t ht
    have hD0 : ∑ i : Fin m, ‖D 0 i‖ ^ 2 = 0 := by
      simp [D, uk, congrFun (huk_0 k), congrFun (huk_0 l)]
    have hEkl_cont_sq : ContinuousOn (fun τ ↦ ∑ i : Fin m, ‖Ekl τ i‖ ^ 2) (Set.Icc 0 T) :=
      continuousOn_sum_add Finset.univ fun i _ ↦
        (((continuous_apply i).comp_continuousOn hEkl_cont).norm).pow 2
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht
    have hint_le :
        (∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖Ekl τ i‖ ^ 2) ≤ T * (K_diff * (ε k + ε l) ^ 2) := by
      have h1 :
          (∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖Ekl τ i‖ ^ 2) ≤
            ∫ _τ in (0 : ℝ)..t, K_diff * (ε k + ε l) ^ 2 :=
        intervalIntegral.integral_mono_on ht.1 (hEkl_cont_sq.mono hsub).intervalIntegrable
          intervalIntegrable_const fun τ hτ ↦ hEkl_sum τ ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    have hsum_le : ∑ i : Fin m, ‖D t i‖ ^ 2 ≤
        (Real.sqrt (C₀ * T * K_diff) * (ε k + ε l)) ^ 2 := by
      rw [hD0, zero_add] at he
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact he.trans ((mul_le_mul_of_nonneg_left hint_le hC₀_pos.le).trans_eq (by ring))
    have hnn : 0 ≤ Real.sqrt (C₀ * T * K_diff) * (ε k + ε l) := by positivity
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro i
    have hi_sq : ‖D t i‖ ^ 2 ≤ (Real.sqrt (C₀ * T * K_diff) * (ε k + ε l)) ^ 2 :=
      (Finset.single_le_sum (f := fun j ↦ ‖D t j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans hsum_le
    nlinarith [norm_nonneg (D t i), hnn]
  intro η hη
  let C_c : ℝ := Real.sqrt (C₀ * T * K_diff) + 1
  have hCc_pos : 0 < C_c := by positivity
  obtain ⟨N, hN⟩ := inv_nat_add_one_lt (show 0 < η / (2 * C_c) by positivity)
  refine ⟨N, fun k hk l hl t ht ↦ ?_⟩
  calc ‖uk k t - uk l t‖ ≤ Real.sqrt (C₀ * T * K_diff) * (ε k + ε l) := hdiff_bd k l t ht
    _ ≤ C_c * (η / (2 * C_c) + η / (2 * C_c)) :=
        mul_le_mul (by linarith) (add_le_add (hN k hk).le (hN l hl).le) (by positivity) hCc_pos.le
    _ = η := by field_simp [hCc_pos.ne']; ring

/-- Uniform Cauchy property of the mollified-data `H⁰` solutions on `[0, T]`. -/
private lemma h0_approx_cauchy {n m : ℕ} {T C₀ : ℝ} (hT : 0 < T) (hC₀_pos : 0 < C₀)
    (U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ))
    (G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ))
    (hG : ∀ i : Fin m, ContinuousOn (G i) (Set.Icc 0 T))
    (Uk : ℕ → Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ))
    (hdiff_energy : ∀ k l, ∀ t ∈ Set.Icc 0 T,
      ∑ i : Fin m, ‖Uk k i t - Uk l i t‖ ^ 2 ≤
        C₀ * (∑ i : Fin m,
            ‖TauCeti.mollifierCLM 0 ((1 : ℝ) / ((k : ℝ) + 1)) (U₀ i) -
              TauCeti.mollifierCLM 0 ((1 : ℝ) / ((l : ℝ) + 1)) (U₀ i)‖ ^ 2 +
          ∫ τ in (0 : ℝ)..t, ∑ i : Fin m,
            ‖TauCeti.mollifierCLM 0 ((1 : ℝ) / ((k : ℝ) + 1)) (G i τ) -
              TauCeti.mollifierCLM 0 ((1 : ℝ) / ((l : ℝ) + 1)) (G i τ)‖ ^ 2)) :
    ∀ r > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖(fun i ↦ Uk k i t) - (fun i ↦ Uk l i t)‖ ≤ r := fun r hr ↦ by
  let η : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hη : ∀ k : ℕ, 0 < η k := fun k ↦ by positivity
  let D_c : ℝ := 4 * C₀ * ((m : ℝ) + 1) * (T + 1)
  have hDc_pos : 0 < D_c := by positivity
  let s : ℝ := r / Real.sqrt D_c
  have hs_pos : 0 < s := div_pos hr (Real.sqrt_pos.mpr hDc_pos)
  have hU0_tend : ∀ i : Fin m, ∃ N₀ : ℕ, ∀ k ≥ N₀,
      ‖TauCeti.mollifierCLM 0 (η k) (U₀ i) - U₀ i‖ ≤ s := fun i ↦ by
    have htend : Tendsto (fun k ↦ TauCeti.mollifierCLM 0 (η k) (U₀ i)) atTop (𝓝 (U₀ i)) :=
      (TauCeti.tendsto_mollifierCLM_zero 0 (U₀ i)).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend s hs_pos
    exact ⟨N₀, fun k hk ↦ by rw [← dist_eq_norm]; exact (hN₀ k hk).le⟩
  have hG_tend : ∀ i : Fin m, ∃ N₁ : ℕ, ∀ k ≥ N₁, ∀ τ ∈ Set.Icc 0 T,
      ‖TauCeti.mollifierCLM 0 (η k) (G i τ) - G i τ‖ ≤ s := fun i ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := TauCeti.uniform_tendsto_mollifierCLM_on_Icc (hG i) hs_pos
    obtain ⟨N₁, hN₁⟩ := inv_nat_add_one_lt hδ_pos
    exact ⟨N₁, fun k hk τ hτ ↦
      (hδ (η k) (by rw [abs_of_pos (hη k)]; exact hN₁ k hk) τ hτ).le⟩
  choose N₀ hN₀ using hU0_tend
  choose N₁ hN₁ using hG_tend
  let N : ℕ := Finset.univ.sup (fun i : Fin m ↦ max (N₀ i) (N₁ i))
  refine ⟨N, fun k hk l hl t ht ↦ ?_⟩
  have hle_sup : ∀ i, max (N₀ i) (N₁ i) ≤ N := fun i ↦
    Finset.le_sup (f := fun j ↦ max (N₀ j) (N₁ j)) (Finset.mem_univ i)
  have hpair_sq : ∀ (f : Fin m → H^{0}(CoordinateSpace n, ℂ)),
      (∀ i, ‖TauCeti.mollifierCLM 0 (η k) (f i) - f i‖ ≤ s) →
      (∀ i, ‖TauCeti.mollifierCLM 0 (η l) (f i) - f i‖ ≤ s) →
      ∑ i : Fin m, ‖TauCeti.mollifierCLM 0 (η k) (f i) - TauCeti.mollifierCLM 0 (η l) (f i)‖ ^ 2 ≤
        (m : ℝ) * (2 * s) ^ 2 := fun f hfk hfl ↦ by
    calc ∑ i : Fin m,
          ‖TauCeti.mollifierCLM 0 (η k) (f i) - TauCeti.mollifierCLM 0 (η l) (f i)‖ ^ 2
        ≤ ∑ _i : Fin m, (2 * s) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have heq : TauCeti.mollifierCLM 0 (η k) (f i) - TauCeti.mollifierCLM 0 (η l) (f i) =
              (TauCeti.mollifierCLM 0 (η k) (f i) - f i) -
                (TauCeti.mollifierCLM 0 (η l) (f i) - f i) := by abel
          have h1 : ‖TauCeti.mollifierCLM 0 (η k) (f i) - TauCeti.mollifierCLM 0 (η l) (f i)‖ ≤
              2 * s := by
            rw [heq]
            exact (norm_sub_le _ _).trans ((add_le_add (hfk i) (hfl i)).trans_eq (by ring))
          nlinarith [norm_nonneg (TauCeti.mollifierCLM 0 (η k) (f i) -
            TauCeti.mollifierCLM 0 (η l) (f i))]
      _ = (m : ℝ) * (2 * s) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hU0_diff := hpair_sq U₀
    (fun i ↦ hN₀ i k (((le_max_left _ _).trans (hle_sup i)).trans hk))
    (fun i ↦ hN₀ i l (((le_max_left _ _).trans (hle_sup i)).trans hl))
  have hG_diff :
      (∫ τ in (0 : ℝ)..t, ∑ i : Fin m,
        ‖TauCeti.mollifierCLM 0 (η k) (G i τ) - TauCeti.mollifierCLM 0 (η l) (G i τ)‖ ^ 2) ≤
      T * ((m : ℝ) * (2 * s) ^ 2) := by
    have hcont : ContinuousOn (fun τ ↦ ∑ i : Fin m,
        ‖TauCeti.mollifierCLM 0 (η k) (G i τ) - TauCeti.mollifierCLM 0 (η l) (G i τ)‖ ^ 2)
        (Set.Icc 0 T) :=
      continuousOn_sum_add Finset.univ fun i _ ↦
        ((((TauCeti.mollifierCLM 0 (η k)).continuous.comp_continuousOn (hG i)).sub
          ((TauCeti.mollifierCLM 0 (η l)).continuous.comp_continuousOn (hG i))).norm).pow 2
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht
    have h1 :
        (∫ τ in (0 : ℝ)..t, ∑ i : Fin m,
          ‖TauCeti.mollifierCLM 0 (η k) (G i τ) - TauCeti.mollifierCLM 0 (η l) (G i τ)‖ ^ 2) ≤
        ∫ _τ in (0 : ℝ)..t, (m : ℝ) * (2 * s) ^ 2 :=
      intervalIntegral.integral_mono_on ht.1 (hcont.mono hsub).intervalIntegrable
        intervalIntegrable_const fun τ hτ ↦ hpair_sq (fun i ↦ G i τ)
          (fun i ↦ hN₁ i k (((le_max_right _ _).trans (hle_sup i)).trans hk) τ
            ⟨hτ.1, hτ.2.trans ht.2⟩)
          (fun i ↦ hN₁ i l (((le_max_right _ _).trans (hle_sup i)).trans hl) τ
            ⟨hτ.1, hτ.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
  have hsum_le : ∑ i : Fin m, ‖Uk k i t - Uk l i t‖ ^ 2 ≤ r ^ 2 := by
    have he := hdiff_energy k l t ht
    have hbound : C₀ * ((m : ℝ) * (2 * s) ^ 2 + T * ((m : ℝ) * (2 * s) ^ 2)) ≤ r ^ 2 := by
      have hs2 : s ^ 2 = r ^ 2 / D_c := by rw [div_pow, Real.sq_sqrt hDc_pos.le]
      have hstep : C₀ * ((m : ℝ) * (2 * s) ^ 2 + T * ((m : ℝ) * (2 * s) ^ 2)) =
          (4 * C₀ * (m : ℝ) * (T + 1)) * s ^ 2 := by ring
      rw [hstep, hs2]
      calc 4 * C₀ * (m : ℝ) * (T + 1) * (r ^ 2 / D_c)
          ≤ D_c * (r ^ 2 / D_c) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [D_c]
            have h1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
            nlinarith [mul_nonneg hC₀_pos.le (show 0 ≤ T + 1 by linarith)]
        _ = r ^ 2 := mul_div_cancel₀ _ hDc_pos.ne'
    exact he.trans
      ((mul_le_mul_of_nonneg_left (add_le_add hU0_diff hG_diff) hC₀_pos.le).trans hbound)
  rw [pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Pi.sub_apply]
  have hi_sq : ‖Uk k i t - Uk l i t‖ ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ ‖Uk k j t - Uk l j t‖ ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans hsum_le
  nlinarith [norm_nonneg (Uk k i t - Uk l i t), hr.le]

/-- Uniform convergence in `H⁻¹` of the mollified-data time derivatives `dtUk` to `hyperbolicRhs`.
-/
private lemma h0_approx_dt_unif {n m : ℕ} {T : ℝ}
    {a' : Fin m → ℝ → Symbol n ℂ ℂ 1} (ha'U : ∀ i t, (a' i t).IsUniform)
    {b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0} (hb'U : ∀ i j t, (b' i j t).IsUniform)
    {Ma0 Mb : ℝ} (hMa0_nn : 0 ≤ Ma0) (hMb0 : 0 ≤ Mb)
    (hMa0 : ∀ i, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 0 (a' i t) (ha'U i t)‖ ≤ Ma0)
    (hMb : ∀ i j, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 0 (b' i j t) (hb'U i j t)‖ ≤ Mb)
    {G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)}
    (hG : ∀ i : Fin m, ContinuousOn (G i) (Set.Icc 0 T))
    {Uk : ℕ → Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)}
    {Uvec : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ)}
    (hUvec_unif : ∀ r > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖(fun i ↦ Uk k i t) - Uvec t‖ ≤ r)
    {dtUk : ℕ → Fin m → ℝ → H^{-1}(CoordinateSpace n, ℂ)}
    (hdtUk_eq : ∀ k i, ∀ t ∈ Set.Icc 0 T,
      dtUk k i t =
        (Complex.I : ℂ) • (sobolevMap 0 (a' i t) (ha'U i t) (Uk k i t)).copy (-1) (by ring) +
          (Complex.I : ℂ) • ∑ j : Fin m,
            BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
              (sobolevMap 0 (b' i j t) (hb'U i j t) (Uk k j t)) +
          (Complex.I : ℂ) • BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
            (TauCeti.mollifierCLM 0 ((1 : ℝ) / ((k : ℝ) + 1)) (G i t)))
    (i : Fin m) :
    ∀ r > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖dtUk k i t - hyperbolicRhs a' ha'U b' hb'U (fun j τ ↦ Uvec τ j) G i t‖ ≤ r := fun r hr ↦ by
  let η : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hη : ∀ k : ℕ, 0 < η k := fun k ↦ by positivity
  let r₁ : ℝ := r / (2 * (Ma0 + (m : ℝ) * Mb + 1))
  obtain ⟨N₁, hN₁⟩ := hUvec_unif r₁ (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := TauCeti.uniform_tendsto_mollifierCLM_on_Icc (hG i) (half_pos hr)
  obtain ⟨N₂, hN₂⟩ := inv_nat_add_one_lt hδ_pos
  refine ⟨max N₁ N₂, fun k hk t ht ↦ ?_⟩
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
  have hsplit :
      dtUk k i t - hyperbolicRhs a' ha'U b' hb'U (fun j τ ↦ Uvec τ j) G i t =
        (Complex.I : ℂ) • (sobolevMap 0 (a' i t) (ha'U i t) (Uk k i t - Uvec t i)).copy (-1)
          (by ring) +
        (Complex.I : ℂ) • ∑ j : Fin m,
          BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
            (sobolevMap 0 (b' i j t) (hb'U i j t) (Uk k j t - Uvec t j)) +
        (Complex.I : ℂ) • BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          (TauCeti.mollifierCLM 0 (η k) (G i t) - G i t) := by
    apply BesselPotentialSpace.ext
    rw [hdtUk_eq k i t ht]
    dsimp only [hyperbolicRhs, η]
    simp only [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_smul, toDistr_copy_bessel,
      BesselPotentialSpace.toDistr_inclusion, toDistr_sum_bessel, map_sub,
      Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hsplit]
  let diff_t : Fin m → H^{0}(CoordinateSpace n, ℂ) := (fun j ↦ Uk k j t) - Uvec t
  have h1 : ‖(Complex.I : ℂ) •
      (sobolevMap 0 (a' i t) (ha'U i t) (Uk k i t - Uvec t i)).copy (-1) (by ring)‖ ≤
      Ma0 * ‖diff_t‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, norm_copy_bessel]
    exact ((sobolevMap 0 (a' i t) (ha'U i t)).le_of_opNorm_le (hMa0 i t ht) _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm diff_t i) hMa0_nn)
  have h2 : ‖(Complex.I : ℂ) • ∑ j : Fin m,
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
        (sobolevMap 0 (b' i j t) (hb'U i j t) (Uk k j t - Uvec t j))‖ ≤
      (m : ℝ) * Mb * ‖diff_t‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (norm_inclusion_apply_le _ _).trans
        (((sobolevMap 0 (b' i j t) (hb'U i j t)).le_of_opNorm_le (hMb i j t ht) _).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm diff_t j) hMb0))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h3 : ‖(Complex.I : ℂ) • BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
      (TauCeti.mollifierCLM 0 (η k) (G i t) - G i t)‖ ≤ r / 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_inclusion_apply_le _ _).trans
      (hδ (η k) (by rw [abs_of_pos (hη k)]; exact hN₂ k hk2) t ht).le
  have h12 : (Ma0 + (m : ℝ) * Mb) * ‖diff_t‖ ≤ r / 2 :=
    (mul_le_mul (show Ma0 + (m : ℝ) * Mb ≤ Ma0 + (m : ℝ) * Mb + 1 by linarith) (hN₁ k hk1 t ht)
      (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [r₁]; field_simp [show Ma0 + (m : ℝ) * Mb + 1 ≠ 0 by positivity])
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

end Helpers

/-! ### 1. Existence and `H⁰` Energy Bound for `H²` Data -/

section H2Existence

/-- **Existence and uniform `H⁰` energy bound for `H²` data**: given a diagonal-real
first-order hyperbolic system on `[0, T] × ℝⁿ`, there exists `C₀ > 0` (independent of the
data) such that for every `U₀ ∈ H²(ℝⁿ, ℂ)^m` and continuous `G : [0, T] → H²(ℝⁿ, ℂ)^m`,
there exists an `H⁰`-solution `U` for the embedded data `(U₀, G)` satisfying the `L²` energy
estimate with constant `C₀`. -/
theorem exists_diagonalHyperbolicSol_of_H2_data {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsDiagonalHyperbolicSys T a b) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (U₀ : Fin m → H^{2}(CoordinateSpace n, ℂ))
        (G : Fin m → ℝ → H^{2}(CoordinateSpace n, ℂ)),
        (∀ i : Fin m, ContinuousOn (G i) (Set.Icc 0 T)) →
        ∃ U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ),
          IsDiagonalHyperbolicSol T a b
            (fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (U₀ i))
            (fun i t ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (G i t)) U ∧
          ∀ t ∈ Set.Icc 0 T,
            ∑ i : Fin m, ‖U i t‖ ^ 2 ≤
              C₀ * (∑ i : Fin m,
                ‖BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (U₀ i)‖ ^ 2 +
                ∫ τ in (0 : ℝ)..t, ∑ i : Fin m,
                  ‖BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (G i τ)‖ ^ 2) := by
  classical
  rcases (isDiagonalHyperbolicSys_iff T a b).mp hSys with ⟨hT, hreal, ha_cont, hb_cont⟩
  let a' : Fin m → ℝ → Symbol n ℂ ℂ 1 := fun i t ↦ if t ∈ Set.Icc 0 T then a i t else 0
  let b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 := fun i j t ↦ if t ∈ Set.Icc 0 T then b i j t else 0
  have ha'_eq : ∀ i, ∀ t ∈ Set.Icc 0 T, a' i t = a i t := fun i t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hb'_eq : ∀ i j, ∀ t ∈ Set.Icc 0 T, b' i j t = b i j t := fun i j t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have ha'_cont : ∀ i, ContinuousOnUniform (Set.Icc 0 T) (a' i) :=
    fun i ↦ continuousOnUniform_extendZero (ha_cont i)
  have ha'U : ∀ i t, (a' i t).IsUniform := fun i ↦ isUniform_extendZero (ha_cont i)
  have hb'_cont : ∀ i j, ContinuousOnUniform (Set.Icc 0 T) (b' i j) :=
    fun i j ↦ continuousOnUniform_extendZero (hb_cont i j)
  have hb'U : ∀ i j t, (b' i j t).IsUniform := fun i j ↦ isUniform_extendZero (hb_cont i j)
  have ha'_real : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ x ξ : CoordinateSpace n,
      (((a' i t).coefficient (x, ξ)) 1).im = 0 := fun i t ht x ξ ↦ by
    rw [ha'_eq i t ht]; exact hreal i t ht x ξ
  have hSys' : IsDiagonalHyperbolicSys T a' b' :=
    (isDiagonalHyperbolicSys_iff T a' b').mpr ⟨hT, ha'_real, ha'_cont, hb'_cont⟩
  obtain ⟨Mb, hMb0, hMb'⟩ := exists_norm_sobolevMap_family_bound_on_Icc (s := 0)
    (b := fun p : Fin m × Fin m ↦ b' p.1 p.2) (fun p ↦ hb'_cont p.1 p.2) (fun p ↦ hb'U p.1 p.2)
  have hMb : ∀ i j, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 0 (b' i j t) (hb'U i j t)‖ ≤ Mb :=
    fun i j t ht ↦ hMb' (i, j) t ht
  obtain ⟨Ma0, hMa0_nn, hMa0⟩ :=
    exists_norm_sobolevMap_family_bound_on_Icc (s := 0) ha'_cont ha'U
  obtain ⟨Ma1, hMa1_nn, hMa1⟩ :=
    exists_norm_sobolevMap_family_bound_on_Icc (s := 1) ha'_cont ha'U
  obtain ⟨Ma01, hMa01_nn, hMa01⟩ :=
    exists_norm_sobolevMap_family_bound_on_Icc (s := (0 : ℝ) + 1) ha'_cont ha'U
  obtain ⟨Ma2, hMa2_nn, hMa2⟩ :=
    exists_norm_sobolevMap_family_bound_on_Icc (s := 2) ha'_cont ha'U
  obtain ⟨C₀, hC₀_pos, hH0_energy⟩ := exists_uniform_H0_energy_const hT a' ha'_real ha'_cont ha'U
    (by positivity : 0 ≤ (m : ℝ) * Mb)
  obtain ⟨C₂, hC₂_pos, hH2_ode⟩ :=
    exists_doubleMoll_H2_ode_sol_and_uniform_bound hSys' ha'U hb'U
  refine ⟨C₀, hC₀_pos, fun U₀ G hG ↦ ?_⟩
  let inc02 : H^{2}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
  let inc02Vec : (Fin m → H^{2}(CoordinateSpace n, ℂ)) →L[ℂ]
      (Fin m → H^{0}(CoordinateSpace n, ℂ)) :=
    ContinuousLinearMap.pi fun i ↦
      inc02.comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin m ↦ H^{2}(CoordinateSpace n, ℂ)) i)
  let Gvec : ℝ → Fin m → H^{2}(CoordinateSpace n, ℂ) := fun t i ↦ G i t
  have hGvec_cont : ContinuousOn Gvec (Set.Icc 0 T) := continuousOn_pi.mpr hG
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  choose Uk hUk_cont hUk_0 hUk_deriv hUk_bd using fun k : ℕ ↦ hH2_ode (hε k) U₀ hGvec_cont
  let uk : ℕ → ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) := fun k t i ↦ inc02 (Uk k t i)
  have huk_cont : ∀ k, ContinuousOn (uk k) (Set.Icc 0 T) := fun k ↦
    inc02Vec.continuous.comp_continuousOn (hUk_cont k)
  have huk_0 : ∀ k, uk k 0 = fun i ↦ inc02 (U₀ i) := fun k ↦ funext fun i ↦ by
    dsimp only [uk]; rw [hUk_0 k]
  let B0 : ℝ → (Fin m → H^{0}(CoordinateSpace n, ℂ)) →L[ℂ]
      (Fin m → H^{0}(CoordinateSpace n, ℂ)) :=
    fun t ↦ regLowerCLM 0 (fun i j ↦ b' i j t) (fun i j ↦ hb'U i j t)
  have hB0_bd : ∀ t ∈ Set.Icc 0 T, ∀ u : Fin m → H^{0}(CoordinateSpace n, ℂ),
      ∑ i : Fin m, ‖B0 t u i‖ ^ 2 ≤ ((m : ℝ) * Mb) ^ 2 * ∑ i : Fin m, ‖u i‖ ^ 2 := fun t ht u ↦
    regLowerCLM_L2_bound (fun i j ↦ hb'U i j t) (fun i j ↦ hMb i j t ht) u
  let F0 : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) :=
    fun t ↦ (Complex.I : ℂ) • fun i ↦ inc02 (G i t)
  have hF0_cont : ContinuousOn F0 (Set.Icc 0 T) :=
    (continuous_const_smul (Complex.I : ℂ)).comp_continuousOn
      (inc02Vec.continuous.comp_continuousOn hGvec_cont)
  have huk_deriv : ∀ k, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (uk k)
        (doubleMollDiagCLM 0 (hε k) (fun i ↦ a' i t) (fun i ↦ ha'U i t) (uk k t) +
          B0 t (uk k t) + F0 t) (Set.Icc 0 T) t := fun k t ht ↦ by
    have hd : HasDerivWithinAt (uk k)
        (inc02Vec (doubleMollDiagCLM 2 (hε k) (fun i ↦ a' i t) (fun i ↦ ha'U i t) (Uk k t) +
          regLowerCLM 2 (fun i j ↦ b' i j t) (fun i j ↦ hb'U i j t) (Uk k t) +
          (Complex.I : ℂ) • Gvec t)) (Set.Icc 0 T) t :=
      (inc02Vec.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hUk_deriv k t ht)
    have hrhs :
        inc02Vec (doubleMollDiagCLM 2 (hε k) (fun i ↦ a' i t) (fun i ↦ ha'U i t) (Uk k t) +
            regLowerCLM 2 (fun i j ↦ b' i j t) (fun i j ↦ hb'U i j t) (Uk k t) +
            (Complex.I : ℂ) • Gvec t) =
          doubleMollDiagCLM 0 (hε k) (fun i ↦ a' i t) (fun i ↦ ha'U i t) (uk k t) +
            B0 t (uk k t) + F0 t := by
      funext i
      rw [map_add, map_add, map_smul]
      change inc02 (doubleMollDiagCLM 2 (hε k) (fun r ↦ a' r t) (fun r ↦ ha'U r t) (Uk k t) i) +
          inc02 (regLowerCLM 2 (fun r s ↦ b' r s t) (fun r s ↦ hb'U r s t) (Uk k t) i) +
          ((Complex.I : ℂ) • inc02Vec (Gvec t)) i = _
      rw [inclusion_doubleMollDiagCLM_H2, inclusion_regLowerCLM_H2]
      rfl
    rwa [hrhs] at hd
  have huk_H0_bd : ∀ k, ∀ t ∈ Set.Icc 0 T,
      ∑ i : Fin m, ‖uk k t i‖ ^ 2 ≤
        C₀ * (∑ i : Fin m, ‖inc02 (U₀ i)‖ ^ 2 +
          ∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖inc02 (G i τ)‖ ^ 2) := fun k t ht ↦ by
    have he := hH0_energy (hε k) B0 hB0_bd (huk_cont k) hF0_cont (huk_deriv k) t ht
    have h0 : ∑ i : Fin m, ‖uk k 0 i‖ ^ 2 = ∑ i : Fin m, ‖inc02 (U₀ i)‖ ^ 2 := by simp [huk_0 k]
    have hF : ∀ τ, ∑ i : Fin m, ‖F0 τ i‖ ^ 2 = ∑ i : Fin m, ‖inc02 (G i τ)‖ ^ 2 := fun τ ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [F0, Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
    simpa only [h0, hF] using he
  let E2_tot : ℝ :=
    C₂ * (∑ i : Fin m, ‖U₀ i‖ ^ 2 + ∫ τ in (0 : ℝ)..T, ∑ i : Fin m, ‖G i τ‖ ^ 2)
  have hGsq_cont : ContinuousOn (fun τ ↦ ∑ i : Fin m, ‖G i τ‖ ^ 2) (Set.Icc 0 T) :=
    continuousOn_sum_add Finset.univ fun i _ ↦ ((hG i).norm).pow 2
  have hE2_nn : 0 ≤ E2_tot :=
    mul_nonneg hC₂_pos.le (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let M₂ : ℝ := Real.sqrt E2_tot
  have hM₂0 : 0 ≤ M₂ := Real.sqrt_nonneg _
  have hUk_unif : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖Uk k t i‖ ≤ M₂ := fun k t ht i ↦ by
    have hbd := hUk_bd k t ht
    have hint_le :
        (∫ τ in (0 : ℝ)..t, ∑ j : Fin m, ‖G j τ‖ ^ 2) ≤
          ∫ τ in (0 : ℝ)..T, ∑ j : Fin m, ‖G j τ‖ ^ 2 := by
      have hsub1 : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht
      have hsub2 : Set.uIcc t T ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ht ⟨hT.le, le_rfl⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hGsq_cont.mono hsub1).intervalIntegrable (μ := volume))
        ((hGsq_cont.mono hsub2).intervalIntegrable (μ := volume))
      have hnn : 0 ≤ ∫ τ in t..T, ∑ j : Fin m, ‖G j τ‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hsq : ‖Uk k t i‖ ^ 2 ≤ M₂ ^ 2 := by
      rw [Real.sq_sqrt hE2_nn]
      exact (Finset.single_le_sum (f := fun j ↦ ‖Uk k t j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans (hbd.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂_pos.le))
    nlinarith [norm_nonneg (Uk k t i), hM₂0]
  have huk_cauchy := h2_ode_seq_cauchy hT hC₀_pos ha'_cont ha'U
    (fun {_ε'} hε' {_U _F} hU hF hD ↦ hH0_energy hε' B0 hB0_bd hU hF hD)
    hMa1_nn hMa2_nn hMa1 hMa2 hUk_unif huk_cont huk_0 huk_deriv
  obtain ⟨Uvec, hUvec_cont, hUvec_unif, hUvec_tend⟩ :=
    exists_uniform_limit_of_uniform_cauchy huk_cont huk_cauchy
  let U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ) := fun i t ↦ Uvec t i
  have hU_cont : ∀ i : Fin m, ContinuousOn (U i) (Set.Icc 0 T) := fun i ↦
    (continuous_apply i).comp_continuousOn hUvec_cont
  have hU_0 : ∀ i : Fin m, U i 0 = inc02 (U₀ i) := fun i ↦ by
    have hlim : Tendsto (fun k ↦ uk k 0 i) atTop (𝓝 (U i 0)) :=
      ((continuous_apply i).tendsto (Uvec 0)).comp (hUvec_tend 0 ⟨le_rfl, hT.le⟩)
    have hconst : (fun k ↦ uk k 0 i) = fun _ ↦ inc02 (U₀ i) := funext fun k ↦ by simp [huk_0 k]
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hU_energy : ∀ t ∈ Set.Icc 0 T,
      ∑ i : Fin m, ‖U i t‖ ^ 2 ≤
        C₀ * (∑ i : Fin m, ‖inc02 (U₀ i)‖ ^ 2 +
          ∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖inc02 (G i τ)‖ ^ 2) := fun t ht ↦
    le_of_tendsto (tendsto_sum_add Finset.univ fun i _ ↦
        ((((continuous_apply i).tendsto (Uvec t)).comp (hUvec_tend t ht)).norm).pow 2)
      (Eventually.of_forall fun k ↦ huk_H0_bd k t ht)
  let G0 : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ) := fun i t ↦ inc02 (G i t)
  have hG0_cont : ∀ i, ContinuousOn (G0 i) (Set.Icc 0 T) := fun i ↦
    inc02.continuous.comp_continuousOn (hG i)
  have hU_int : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T,
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U i t) =
        BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (inc02 (U₀ i)) +
          ∫ τ in (0 : ℝ)..t, hyperbolicRhs a' ha'U b' hb'U U G0 i τ := fun i ↦ by
    let L : (Fin m → H^{0}(CoordinateSpace n, ℂ)) →L[ℝ] H^{-1}(CoordinateSpace n, ℂ) :=
      (((BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)).comp
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin m ↦ H^{0}(CoordinateSpace n, ℂ)) i)).restrictScalars ℝ)
    refine integral_eq_of_approx_hasDerivWithinAt hT.le
      (uk := fun k τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (uk k τ i))
      (rhsk := fun k τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
        ((doubleMollDiagCLM 0 (hε k) (fun r ↦ a' r τ) (fun r ↦ ha'U r τ) (uk k τ) +
          B0 τ (uk k τ) + F0 τ) i))
      (fun k ↦ L.continuous.comp_continuousOn (huk_cont k))
      (fun k ↦ L.continuous.comp_continuousOn
        ((((continuousOn_doubleMollDiagCLM 0 (hε k) ha'_cont ha'U).clm_apply (huk_cont k)).add
          ((continuousOn_regLowerCLM 0 hb'_cont hb'U).clm_apply (huk_cont k))).add hF0_cont))
      (continuousOn_hyperbolicRhs ha'_cont ha'U hb'_cont hb'U hU_cont hG0_cont i)
      (fun k τ hτ ↦ L.hasFDerivAt.comp_hasDerivWithinAt τ (huk_deriv k τ hτ))
      (by simp only [huk_0]; exact tendsto_const_nhds)
      (fun τ hτ ↦ (L.continuous.tendsto (Uvec τ)).comp (hUvec_tend τ hτ))
      (h2_ode_rhs_unif ha'U hb'U hMa0_nn hMa01_nn hMb0 hM₂0 hMa0 hMa01 hMb hUk_unif hU_cont
        hUvec_unif G i)
  exact ⟨U, isDiagonalHyperbolicSol_of_integral_eq ha'_eq ha'_cont ha'U hb'_eq hb'_cont hb'U
    hU_cont hG0_cont hU_0 hU_int, hU_energy⟩

end H2Existence

/-! ### 2. `H⁰` Existence and Well-Posedness -/

section WellPosedness

/-- **Existence of `H⁰` solutions** for diagonal-real first-order pseudodifferential hyperbolic
systems on `[0, T] × ℝⁿ` with arbitrary initial data `U₀ ∈ H⁰(ℝⁿ, ℂ)^m` and continuous forcing
`G ∈ C([0, T], H⁰(ℝⁿ, ℂ)^m)`. -/
theorem diagonalHyperbolic_exists {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsDiagonalHyperbolicSys T a b)
    (U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ))
    (G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ))
    (hG : ∀ i : Fin m, ContinuousOn (G i) (Set.Icc 0 T)) :
    ∃ U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ),
      IsDiagonalHyperbolicSol T a b U₀ G U := by
  classical
  obtain ⟨C₀, hC₀_pos, hH2⟩ := exists_diagonalHyperbolicSol_of_H2_data hSys
  rcases (isDiagonalHyperbolicSys_iff T a b).mp hSys with ⟨hT, _hreal, ha_cont, hb_cont⟩
  let a' : Fin m → ℝ → Symbol n ℂ ℂ 1 := fun i t ↦ if t ∈ Set.Icc 0 T then a i t else 0
  let b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 := fun i j t ↦ if t ∈ Set.Icc 0 T then b i j t else 0
  have ha'_eq : ∀ i, ∀ t ∈ Set.Icc 0 T, a' i t = a i t := fun i t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hb'_eq : ∀ i j, ∀ t ∈ Set.Icc 0 T, b' i j t = b i j t := fun i j t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have ha'_cont : ∀ i, ContinuousOnUniform (Set.Icc 0 T) (a' i) :=
    fun i ↦ continuousOnUniform_extendZero (ha_cont i)
  have ha'U : ∀ i t, (a' i t).IsUniform := fun i ↦ isUniform_extendZero (ha_cont i)
  have hb'_cont : ∀ i j, ContinuousOnUniform (Set.Icc 0 T) (b' i j) :=
    fun i j ↦ continuousOnUniform_extendZero (hb_cont i j)
  have hb'U : ∀ i j t, (b' i j t).IsUniform := fun i j ↦ isUniform_extendZero (hb_cont i j)
  obtain ⟨Ma0, hMa0_nn, hMa0⟩ :=
    exists_norm_sobolevMap_family_bound_on_Icc (s := 0) ha'_cont ha'U
  obtain ⟨Mb, hMb0, hMb'⟩ := exists_norm_sobolevMap_family_bound_on_Icc (s := 0)
    (b := fun p : Fin m × Fin m ↦ b' p.1 p.2) (fun p ↦ hb'_cont p.1 p.2) (fun p ↦ hb'U p.1 p.2)
  have hMb : ∀ i j, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap 0 (b' i j t) (hb'U i j t)‖ ≤ Mb :=
    fun i j t ht ↦ hMb' (i, j) t ht
  let η : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hη : ∀ k : ℕ, 0 < η k := fun k ↦ by positivity
  let U₀k : ℕ → Fin m → H^{2}(CoordinateSpace n, ℂ) := fun k i ↦
    (TauCeti.mollifierLiftCLM 0 (hη k) (U₀ i)).copy 2 (by ring)
  let Gk : ℕ → Fin m → ℝ → H^{2}(CoordinateSpace n, ℂ) := fun k i t ↦
    (TauCeti.mollifierLiftCLM 0 (hη k) (G i t)).copy 2 (by ring)
  have hinc_lift : ∀ k (u : H^{0}(CoordinateSpace n, ℂ)),
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
          ((TauCeti.mollifierLiftCLM 0 (hη k) u).copy 2 (by ring)) =
        TauCeti.mollifierCLM 0 (η k) u := fun k u ↦ by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_inclusion, toDistr_copy_bessel,
      ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 2 by linarith),
      TauCeti.inclusion_mollifierLiftCLM]
  have hinc_U₀k : ∀ k i,
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (U₀k k i) =
        TauCeti.mollifierCLM 0 (η k) (U₀ i) := fun k i ↦ hinc_lift k (U₀ i)
  have hinc_Gk : ∀ k i t,
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2) (Gk k i t) =
        TauCeti.mollifierCLM 0 (η k) (G i t) := fun k i t ↦ hinc_lift k (G i t)
  have hGk_cont : ∀ k i, ContinuousOn (Gk k i) (Set.Icc 0 T) := fun k i ↦ by
    have heq : Gk k i = fun t ↦
        BesselPotentialSpace.inclusion (by linarith : (2 : ℝ) ≤ 0 + 2)
          (TauCeti.mollifierLiftCLM 0 (hη k) (G i t)) :=
      funext fun t ↦ copy_eq_inclusion_bessel (by ring) _
    rw [heq]
    exact (BesselPotentialSpace.inclusion (by linarith : (2 : ℝ) ≤
      0 + 2)).continuous.comp_continuousOn
      ((TauCeti.mollifierLiftCLM 0 (hη k)).continuous.comp_continuousOn (hG i))
  choose Uk hUk_sol _hUk_bd using fun k : ℕ ↦ hH2 (U₀k k) (Gk k) (hGk_cont k)
  have hUk_sol' := fun k ↦ (isDiagonalHyperbolicSol_iff T a b _ _ _).mp (hUk_sol k)
  have hdiff_energy : ∀ k l, ∀ t ∈ Set.Icc 0 T,
      ∑ i : Fin m, ‖Uk k i t - Uk l i t‖ ^ 2 ≤
        C₀ * (∑ i : Fin m,
            ‖TauCeti.mollifierCLM 0 (η k) (U₀ i) - TauCeti.mollifierCLM 0 (η l) (U₀ i)‖ ^ 2 +
          ∫ τ in (0 : ℝ)..t, ∑ i : Fin m,
            ‖TauCeti.mollifierCLM 0 (η k) (G i τ) - TauCeti.mollifierCLM 0 (η l) (G i τ)‖ ^ 2) := by
    intro k l t ht
    obtain ⟨V, hV_sol, hV_bd⟩ := hH2 (fun i ↦ U₀k k i - U₀k l i)
      (fun i τ ↦ Gk k i τ - Gk l i τ) (fun i ↦ (hGk_cont k i).sub (hGk_cont l i))
    have hsub_sol :
        IsDiagonalHyperbolicSol T a b
          (fun i ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
            (U₀k k i - U₀k l i))
          (fun i τ ↦ BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2)
            (Gk k i τ - Gk l i τ))
          (fun i τ ↦ Uk k i τ - Uk l i τ) := by
      simpa only [map_sub] using isDiagonalHyperbolicSol_sub (hUk_sol k) (hUk_sol l)
    have huniq := diagonalHyperbolic_unique hSys hsub_sol hV_sol
    have hV_t : ∑ i : Fin m, ‖Uk k i t - Uk l i t‖ ^ 2 = ∑ i : Fin m, ‖V i t‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [huniq i t ht]
    rw [hV_t]
    simpa only [map_sub, hinc_U₀k, hinc_Gk] using hV_bd t ht
  obtain ⟨Uvec, hUvec_cont, hUvec_unif, hUvec_tend⟩ :=
    exists_uniform_limit_of_uniform_cauchy
      (fun k ↦ continuousOn_pi.mpr fun i ↦ (hUk_sol' k).1 i)
      (h0_approx_cauchy hT hC₀_pos U₀ G hG Uk hdiff_energy)
  let U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ) := fun i t ↦ Uvec t i
  have hU_cont : ∀ i : Fin m, ContinuousOn (U i) (Set.Icc 0 T) := fun i ↦
    (continuous_apply i).comp_continuousOn hUvec_cont
  have hU_0 : ∀ i : Fin m, U i 0 = U₀ i := fun i ↦ by
    have hlim1 : Tendsto (fun k ↦ Uk k i 0) atTop (𝓝 (U i 0)) :=
      ((continuous_apply i).tendsto (Uvec 0)).comp (hUvec_tend 0 ⟨le_rfl, hT.le⟩)
    have hlim2 : Tendsto (fun k ↦ Uk k i 0) atTop (𝓝 (U₀ i)) := by
      have heq : (fun k ↦ Uk k i 0) = fun k ↦ TauCeti.mollifierCLM 0 (η k) (U₀ i) :=
        funext fun k ↦ by rw [(hUk_sol' k).2.1 i, hinc_U₀k]
      rw [heq]
      exact (TauCeti.tendsto_mollifierCLM_zero 0 (U₀ i)).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_nhds_unique hlim1 hlim2
  choose dtUk hdtUk_cont hdtUk_deriv hdtUk_pde using fun k : ℕ ↦ (hUk_sol' k).2.2
  have hdtUk_eq : ∀ k i, ∀ t ∈ Set.Icc 0 T,
      dtUk k i t =
        (Complex.I : ℂ) • (sobolevMap 0 (a' i t) (ha'U i t) (Uk k i t)).copy (-1) (by ring) +
          (Complex.I : ℂ) • ∑ j : Fin m,
            BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0 - 0)
              (sobolevMap 0 (b' i j t) (hb'U i j t) (Uk k j t)) +
          (Complex.I : ℂ) • BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
            (TauCeti.mollifierCLM 0 (η k) (G i t)) := fun k i t ht ↦ by
    apply BesselPotentialSpace.ext
    have ha_mem : ∀ r, (a r t).IsUniform := fun r ↦ (ha_cont r).isUniform ht
    have hb_mem : ∀ r s, (b r s t).IsUniform := fun r s ↦ (hb_cont r s).isUniform ht
    have hp := congrArg (fun d ↦ (Complex.I : ℂ) • d) (hdtUk_pde k t ht ha_mem hb_mem i)
    have hI : (Complex.I : ℂ) * (-Complex.I) = 1 := by simp
    rw [smul_smul, hI, one_smul, smul_add, smul_add] at hp
    rw [hp]
    simp only [BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_smul,
      toDistr_copy_bessel, BesselPotentialSpace.toDistr_inclusion, toDistr_sum_bessel, hinc_Gk]
    rw [sobolevMap_congr_symbol (s := 0) (ha'_eq i t ht) (ha'U i t) (ha_mem i)]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sobolevMap_congr_symbol (s := 0) (hb'_eq i j t ht) (hb'U i j t) (hb_mem i j)]
  have hU_int : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T,
      BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U i t) =
        BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U₀ i) +
          ∫ τ in (0 : ℝ)..t, hyperbolicRhs a' ha'U b' hb'U U G i τ := fun i ↦
    integral_eq_of_approx_hasDerivWithinAt hT.le
      (uk := fun k τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (Uk k i τ))
      (rhsk := fun k τ ↦ dtUk k i τ)
      (fun k ↦ (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤
        0)).continuous.comp_continuousOn ((hUk_sol' k).1 i))
      (fun k ↦ hdtUk_cont k i)
      (continuousOn_hyperbolicRhs ha'_cont ha'U hb'_cont hb'U hU_cont hG i)
      (fun k ↦ hdtUk_deriv k i)
      (by
        have heq : (fun k ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
            (Uk k i 0)) = fun k ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
            (TauCeti.mollifierCLM 0 (η k) (U₀ i)) :=
          funext fun k ↦ by rw [(hUk_sol' k).2.1 i, hinc_U₀k]
        rw [heq]
        exact ((BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)).continuous.tendsto
          _).comp ((TauCeti.tendsto_mollifierCLM_zero 0 (U₀ i)).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
      (fun τ hτ ↦ ((BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)).continuous.tendsto
        _).comp (((continuous_apply i).tendsto (Uvec τ)).comp (hUvec_tend τ hτ)))
      (h0_approx_dt_unif ha'U hb'U hMa0_nn hMb0 hMa0 hMb hG hUvec_unif hdtUk_eq i)
  exact ⟨U, isDiagonalHyperbolicSol_of_integral_eq ha'_eq ha'_cont ha'U hb'_eq hb'_cont hb'U
    hU_cont hG hU_0 hU_int⟩

/-- **Well-posedness in `H⁰`** for diagonal-real first-order pseudodifferential hyperbolic
systems on `[0, T] × ℝⁿ`: for every initial datum `U₀ ∈ H⁰(ℝⁿ, ℂ)^m` and continuous forcing
`G ∈ C([0, T], H⁰(ℝⁿ, ℂ)^m)`, there exists a unique `H⁰`-solution on `[0, T]`. -/
theorem diagonalHyperbolic_wellPosed {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsDiagonalHyperbolicSys T a b)
    (U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ))
    (G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ))
    (hG : ∀ i : Fin m, ContinuousOn (G i) (Set.Icc 0 T)) :
    (∃ U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ),
      IsDiagonalHyperbolicSol T a b U₀ G U) ∧
    (∀ U₁ U₂ : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ),
      IsDiagonalHyperbolicSol T a b U₀ G U₁ →
      IsDiagonalHyperbolicSol T a b U₀ G U₂ →
      ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, U₁ i t = U₂ i t) :=
  ⟨diagonalHyperbolic_exists hSys U₀ G hG,
    fun _ _ h₁ h₂ ↦ diagonalHyperbolic_unique hSys h₁ h₂⟩

end WellPosedness

end PaperLib.PseudodifferentialHyperbolic
