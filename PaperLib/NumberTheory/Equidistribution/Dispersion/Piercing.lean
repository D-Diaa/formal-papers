module

public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.NumberTheory.Equidistribution.Dispersion.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Union-Bound and Two-Phase Piercing Lemmas

Probabilistic piercing mechanisms on the $d$-dimensional unit cube $[0, 1]^d$ equipped with the
independent product uniform measure `BracketingCover.sampleCubeMeasure M d`, yielding inverse
minimal dispersion upper bounds on both the cube (`invMinDispersion`) and the periodic torus
(`torusInvMinDispersion`) from finite $\delta$-approximations (`IsDeltaApprox` and
`IsTorusDeltaApprox`).

## Main results

* `sampleCubeMeasure_real_disjoint_range_eq`,
  `sampleCubeMeasure_real_disjoint_range_le_one_sub_pow`,
  `sampleCubeMeasure_real_disjoint_range_le_exp`: exact formula $(1 - \lambda^d(A))^M$ and
  monotone / exponential upper bounds $(1 - \delta)^M \le e^{-\delta M}$ for the single-set miss
  probability of $M$ independent uniform points in $[0, 1]^d$.
* `one_le_floor_three_mul_log_div`, `one_sub_inv_card_le_sampleCubeMeasure_pierce`,
  `one_sub_inv_card_le_sampleCubeMeasure_forall_pierce`: positivity of the sample size
  $M = \lfloor (3 \ln |\mathcal{N}|) / \delta \rfloor$ and high-probability
  ($1 - 1 / |\mathcal{N}|$) simultaneous piercing of measurable subsets of $[0, 1]^d$ of volume at
  least $\delta$.
* `one_sub_inv_card_le_sampleCubeMeasure_dispersion_le`, `invMinDispersion_le_three_mul_log_div`,
  `one_sub_inv_card_le_sampleCubeMeasure_torusDispersion_le`,
  `torusInvMinDispersion_le_three_mul_log_div`: pure union-bound high-probability dispersion
  estimates and inverse minimal dispersion bounds $3 \ln |\mathcal{N}| / \delta$ on the cube and
  the torus.
* `exists_finset_piercing_closedUnitCube_card_le`: two-phase random-plus-deterministic piercing set
  $P \subseteq [0, 1]^d$ of cardinality at most $M + \lfloor |\mathcal{F}| (1 - \delta)^M \rfloor
  \le M + |\mathcal{F}| e^{-\delta M}$.
* `invMinDispersion_le_log_four_mul_of_le`, `invMinDispersion_le_log_four_mul_card`,
  `torusInvMinDispersion_le_log_four_mul_of_le`, `torusInvMinDispersion_le_log_four_mul_card`:
  two-phase inverse minimal dispersion bounds $\ln(4 \delta B) / \delta$ and
  $\ln(4 \delta |\mathcal{N}|) / \delta$ on the cube and the torus.

## References

* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional
  Conference Series in Applied Mathematics 63, SIAM, Philadelphia, PA, 1992.
* J. Matoušek, *Geometric Discrepancy*, Algorithms and Combinatorics 18, Springer, Berlin, 1999.
* D. Rudolf, *An Upper Bound of the Minimal Dispersion via Delta Covers*, in Contemporary
  Computational Mathematics, Springer, Cham, 2018, pp. 1099–1108.
* M. Ullrich and J. Vybíral, *An upper bound on the minimal dispersion*, J. Complexity 45 (2018),
  120–126.
* A. E. Litvak and G. V. Livshyts, *New bounds on the minimal dispersion*, J. Complexity 72
  (2022), 101648.
-/

public section

open MeasureTheory NumberTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.NumberTheory.Dispersion

/-! ### 1. Single-Set Miss Probability under Product Uniform Sampling -/

section MissProbability

private lemma disjoint_range_eq_univ_pi {d M : ℕ} (A : Set (Fin d → ℝ)) :
    {X : Fin M → Fin d → ℝ | Disjoint (Set.range X) A} = Set.pi Set.univ fun _ : Fin M ↦ Aᶜ := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.disjoint_left, forall_mem_range, Set.mem_pi, Set.mem_univ,
    Set.mem_compl_iff, forall_true_left]

private lemma measurableSet_disjoint_range {d M : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet {X : Fin M → Fin d → ℝ | Disjoint (Set.range X) A} := by
  rw [disjoint_range_eq_univ_pi]
  exact MeasurableSet.univ_pi fun _ ↦ hA.compl

private lemma one_sub_pow_le_exp_neg_mul {δ : ℝ} (hδ₁ : δ ≤ 1) (M : ℕ) :
    (1 - δ) ^ M ≤ Real.exp (-δ * (M : ℝ)) := by
  calc (1 - δ) ^ M
      ≤ (Real.exp (-δ)) ^ M :=
        pow_le_pow_left₀ (sub_nonneg.mpr hδ₁) (by linarith [Real.add_one_le_exp (-δ)]) M
    _ = Real.exp (-δ * (M : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm]

/-- For any Borel measurable subset $A \subseteq [0, 1]^d$, the probability under
`BracketingCover.sampleCubeMeasure M d` that $M$ independent uniform points miss $A$ equals
$(1 - \lambda^d(A))^M$. -/
theorem sampleCubeMeasure_real_disjoint_range_eq {d M : ℕ} {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) (hsub : A ⊆ BracketingCover.closedUnitCube d) :
    (BracketingCover.sampleCubeMeasure M d).real
      {X : Fin M → Fin d → ℝ | Disjoint (Set.range X) A} = (1 - volume.real A) ^ M := by
  rw [disjoint_range_eq_univ_pi, measureReal_def, BracketingCover.sampleCubeMeasure_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : (BracketingCover.unitCubeMeasure d Aᶜ).toReal = 1 - volume.real A := by
    rw [← measureReal_def, probReal_compl_eq_one_sub hA,
      BracketingCover.unitCubeMeasure_real_apply_of_subset hA hsub]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hterm]

/-- If a Borel measurable subset $A \subseteq [0, 1]^d$ satisfies $\lambda^d(A) \ge \delta$, then
the probability under `BracketingCover.sampleCubeMeasure M d` that $M$ independent uniform points
miss $A$ is at most $(1 - \delta)^M$. -/
theorem sampleCubeMeasure_real_disjoint_range_le_one_sub_pow {d M : ℕ} {δ : ℝ}
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hsub : A ⊆ BracketingCover.closedUnitCube d)
    (hδ : δ ≤ volume.real A) :
    (BracketingCover.sampleCubeMeasure M d).real
      {X : Fin M → Fin d → ℝ | Disjoint (Set.range X) A} ≤ (1 - δ) ^ M := by
  rw [sampleCubeMeasure_real_disjoint_range_eq hA hsub]
  have hle_one : volume.real A ≤ 1 :=
    BracketingCover.volume_real_le_one_of_subset_closedUnitCube hsub
  exact pow_le_pow_left₀ (sub_nonneg.mpr hle_one) (sub_le_sub_left hδ 1) M

/-- If a Borel measurable subset $A \subseteq [0, 1]^d$ satisfies $\lambda^d(A) \ge \delta$ with
$\delta \le 1$, then the probability under `BracketingCover.sampleCubeMeasure M d` that $M$
independent uniform points miss $A$ is at most $e^{-\delta M}$. -/
theorem sampleCubeMeasure_real_disjoint_range_le_exp {d M : ℕ} {δ : ℝ}
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hsub : A ⊆ BracketingCover.closedUnitCube d)
    (hδ₁ : δ ≤ 1) (hδA : δ ≤ volume.real A) :
    (BracketingCover.sampleCubeMeasure M d).real
      {X : Fin M → Fin d → ℝ | Disjoint (Set.range X) A} ≤ Real.exp (-δ * (M : ℝ)) :=
  (sampleCubeMeasure_real_disjoint_range_le_one_sub_pow hA hsub hδA).trans
    (one_sub_pow_le_exp_neg_mul hδ₁ M)

end MissProbability

/-! ### 2. Union-Bound Piercing and Pure Random Dispersion Bounds -/

section UnionBound

private lemma one_lt_log_natCast_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hexp_lt : Real.exp 1 < (k : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- For $\delta \in (0, 1)$ and any natural number $k \ge 3$, the sample size
$\lfloor (3 \ln k) / \delta \rfloor$ is at least $1$. -/
theorem one_le_floor_three_mul_log_div {δ : ℝ} {k : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hk : 3 ≤ k) :
    1 ≤ ⌊3 * Real.log (k : ℝ) / δ⌋₊ := by
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_natCast_of_three_le hk
  have hge_one : 1 ≤ 3 * Real.log (k : ℝ) / δ := (le_div_iff₀ hδ₀).mpr (by linarith)
  have hpos : (0 : ℝ) < (⌊3 * Real.log (k : ℝ) / δ⌋₊ : ℝ) := by
    linarith [Nat.sub_one_lt_floor (3 * Real.log (k : ℝ) / δ)]
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

private lemma exp_neg_mul_floor_le_inv_sq {δ : ℝ} {k : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hk : 3 ≤ k) :
    Real.exp (-δ * (⌊3 * Real.log (k : ℝ) / δ⌋₊ : ℝ)) ≤ ((k : ℝ) ^ 2)⁻¹ := by
  set M : ℕ := ⌊3 * Real.log (k : ℝ) / δ⌋₊
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_natCast_of_three_le hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hfloor : 3 * Real.log (k : ℝ) / δ - 1 < (M : ℝ) :=
    Nat.sub_one_lt_floor (3 * Real.log (k : ℝ) / δ)
  have hδM : 2 * Real.log (k : ℝ) < δ * (M : ℝ) := by
    have hmul : δ * (3 * Real.log (k : ℝ) / δ - 1) < δ * (M : ℝ) :=
      mul_lt_mul_of_pos_left hfloor hδ₀
    have hsimp : δ * (3 * Real.log (k : ℝ) / δ - 1) = 3 * Real.log (k : ℝ) - δ := by
      field_simp [hδ₀.ne']
    linarith
  calc Real.exp (-δ * (M : ℝ))
      ≤ Real.exp (-(2 * Real.log (k : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (2 * Real.log (k : ℝ)))⁻¹ := Real.exp_neg _
    _ = ((k : ℝ) ^ 2)⁻¹ := by
        rw [show 2 * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hk_pos)]

private lemma ae_forall_mem_closedUnitCube (n d : ℕ) :
    ∀ᵐ X ∂BracketingCover.sampleCubeMeasure n d,
      ∀ k, X k ∈ BracketingCover.closedUnitCube d := by
  let S : Set (Fin n → Fin d → ℝ) := {X | ∀ k, X k ∈ BracketingCover.closedUnitCube d}
  have hS_meas : MeasurableSet S := by
    rw [show S = Set.pi Set.univ fun _ : Fin n ↦ BracketingCover.closedUnitCube d by
      ext X; simp only [S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]]
    exact MeasurableSet.univ_pi fun _ ↦ BracketingCover.measurableSet_closedUnitCube d
  refine mem_ae_iff.mpr ?_
  change BracketingCover.sampleCubeMeasure n d Sᶜ = 0
  rw [prob_compl_eq_one_sub hS_meas, BracketingCover.sampleCubeMeasure_closedUnitCube n d,
    tsub_self]

private lemma exists_mem_closedUnitCube_of_sampleCubeMeasure_real_pos {M d : ℕ}
    {G : Set (Fin M → Fin d → ℝ)}
    (hpos : 0 < (BracketingCover.sampleCubeMeasure M d).real G) :
    ∃ X : Fin M → Fin d → ℝ, (∀ k, X k ∈ BracketingCover.closedUnitCube d) ∧ X ∈ G := by
  by_contra! hall
  let S : Set (Fin M → Fin d → ℝ) := {X | ∀ k, X k ∈ BracketingCover.closedUnitCube d}
  have hS_zero : BracketingCover.sampleCubeMeasure M d Sᶜ = 0 :=
    mem_ae_iff.mp (ae_forall_mem_closedUnitCube M d)
  have hG_sub : G ⊆ Sᶜ := fun X hXG hXS ↦ hall X hXS hXG
  have hG_zero : BracketingCover.sampleCubeMeasure M d G = 0 :=
    le_antisymm ((measure_mono hG_sub).trans_eq hS_zero) zero_le
  simp [measureReal_def, hG_zero] at hpos

/-- For $\delta \in (0, 1)$ and any finite family $\mathcal{N}$ of Borel measurable subsets of
$[0, 1]^d$ with $|\mathcal{N}| \ge 3$, $M = \lfloor (3 \ln |\mathcal{N}|) / \delta \rfloor$
independent uniform points in $[0, 1]^d$ simultaneously pierce every member $A \in \mathcal{N}$ of
Lebesgue measure at least $\delta$ with probability at least $1 - 1 / |\mathcal{N}|$. -/
theorem one_sub_inv_card_le_sampleCubeMeasure_pierce {d : ℕ} {δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hcard : 3 ≤ 𝒩.card)
    (hmeas : ∀ A ∈ 𝒩, MeasurableSet A)
    (hsub : ∀ A ∈ 𝒩, A ⊆ BracketingCover.closedUnitCube d) :
    1 - 1 / (𝒩.card : ℝ) ≤
      (BracketingCover.sampleCubeMeasure ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊ d).real
        {X | ∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ Set.range X).Nonempty} := by
  classical
  set M : ℕ := ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊
  let μ : Measure (Fin M → Fin d → ℝ) := BracketingCover.sampleCubeMeasure M d
  let 𝒩' : Finset (Set (Fin d → ℝ)) := 𝒩.filter fun A ↦ δ ≤ volume.real A
  let E : Set (Fin d → ℝ) → Set (Fin M → Fin d → ℝ) := fun A ↦ {X | Disjoint (Set.range X) A}
  let Bbad : Set (Fin M → Fin d → ℝ) := ⋃ A ∈ 𝒩', E A
  have hBbad_meas : MeasurableSet Bbad :=
    𝒩'.measurableSet_biUnion fun A hA ↦
      measurableSet_disjoint_range (hmeas A (Finset.mem_filter.mp hA).1)
  have hcompl : {X : Fin M → Fin d → ℝ | ∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ Set.range X).Nonempty} =
      Bbadᶜ := by
    ext X
    simp only [Bbad, 𝒩', E, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
      Finset.mem_filter, not_exists, and_imp, Set.not_disjoint_iff_nonempty_inter,
      Set.inter_comm]
  rw [hcompl, probReal_compl_eq_one_sub hBbad_meas]
  refine sub_le_sub_left ?_ 1
  have hfin : ∀ A ∈ 𝒩', μ (E A) ≠ ⊤ := fun A _ ↦ measure_ne_top μ (E A)
  have hsubadd : μ.real Bbad ≤ ∑ A ∈ 𝒩', μ.real (E A) := by
    have h1 : μ Bbad ≤ ∑ A ∈ 𝒩', μ (E A) := measure_biUnion_finset_le 𝒩' E
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1
    rw [ENNReal.toReal_sum hfin] at h2
    exact h2
  have hcard_pos : (0 : ℝ) < (𝒩.card : ℝ) := by
    have : (3 : ℝ) ≤ (𝒩.card : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hcard_le : (𝒩'.card : ℝ) ≤ (𝒩.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ 𝒩))
  calc μ.real Bbad
      ≤ ∑ A ∈ 𝒩', μ.real (E A) := hsubadd
    _ ≤ ∑ _ ∈ 𝒩', ((𝒩.card : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun A hA ↦ by
          rcases Finset.mem_filter.mp hA with ⟨hA_mem, hA_vol⟩
          exact (sampleCubeMeasure_real_disjoint_range_le_exp (hmeas A hA_mem) (hsub A hA_mem)
            hδ₁.le hA_vol).trans (exp_neg_mul_floor_le_inv_sq hδ₀ hδ₁ hcard)
    _ = (𝒩'.card : ℝ) * ((𝒩.card : ℝ) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (𝒩.card : ℝ) * ((𝒩.card : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 1 / (𝒩.card : ℝ) := by field_simp [hcard_pos.ne']

/-- For $\delta \in (0, 1)$ and any finite family $\mathcal{N}$ of Borel measurable subsets of
$[0, 1]^d$ with $|\mathcal{N}| \ge 3$ and $\lambda^d(A) \ge \delta$ for all $A \in \mathcal{N}$,
$M = \lfloor (3 \ln |\mathcal{N}|) / \delta \rfloor$ independent uniform points in $[0, 1]^d$
simultaneously pierce every $A \in \mathcal{N}$ with probability at least
$1 - 1 / |\mathcal{N}|$. -/
theorem one_sub_inv_card_le_sampleCubeMeasure_forall_pierce {d : ℕ} {δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hcard : 3 ≤ 𝒩.card)
    (hmeas : ∀ A ∈ 𝒩, MeasurableSet A)
    (hsub : ∀ A ∈ 𝒩, A ⊆ BracketingCover.closedUnitCube d)
    (hvol : ∀ A ∈ 𝒩, δ ≤ volume.real A) :
    1 - 1 / (𝒩.card : ℝ) ≤
      (BracketingCover.sampleCubeMeasure ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊ d).real
        {X | ∀ A ∈ 𝒩, (A ∩ Set.range X).Nonempty} := by
  have heq :
      {X : Fin ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊ → Fin d → ℝ |
          ∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ Set.range X).Nonempty} =
        {X | ∀ A ∈ 𝒩, (A ∩ Set.range X).Nonempty} := by
    ext X
    exact forall₂_congr fun A hA ↦ ⟨fun h ↦ h (hvol A hA), fun h _ ↦ h⟩
  rw [← heq]
  exact one_sub_inv_card_le_sampleCubeMeasure_pierce hδ₀ hδ₁ hcard hmeas hsub

/-- Given a $\delta$-approximation $\mathcal{N}$ for $\mathcal{B}_d(\varepsilon)$ with
$\varepsilon \ge 0$, $\delta \in (0, 1)$, and $|\mathcal{N}| \ge 3$,
$M = \lfloor (3 \ln |\mathcal{N}|) / \delta \rfloor$ independent uniform points in $[0, 1]^d$
achieve cube dispersion at most $\varepsilon$ with probability at least $1 - 1 / |\mathcal{N}|$. -/
theorem one_sub_inv_card_le_sampleCubeMeasure_dispersion_le {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h𝒩 : IsDeltaApprox d ε δ 𝒩) (hcard : 3 ≤ 𝒩.card) :
    1 - 1 / (𝒩.card : ℝ) ≤
      (BracketingCover.sampleCubeMeasure ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊ d).real
        {X | dispersion (Set.range X) ≤ ε} := by
  have h𝒩₁ := (isDeltaApprox_iff.mp h𝒩).1
  have hpierce := one_sub_inv_card_le_sampleCubeMeasure_pierce hδ₀ hδ₁ hcard
    (fun A hA ↦ BracketingCover.measurableSet_of_mem_unanchoredBoxes (h𝒩₁ A hA))
    (fun A hA ↦ BracketingCover.subset_closedUnitCube_of_mem_unanchoredBoxes (h𝒩₁ A hA))
  refine hpierce.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX ↦ ?_))
  exact dispersion_le_of_isDeltaApprox hε₀ h𝒩 hX

/-- Pure union-bound upper bound on the inverse minimal cube dispersion: for $d \ge 1$,
$\varepsilon > 0$, $\delta \in (0, 1)$, and any $\delta$-approximation $\mathcal{N}$ for
$\mathcal{B}_d(\varepsilon)$ with $|\mathcal{N}| \ge 3$,
$N(\varepsilon, d) \le (3 \ln |\mathcal{N}|) / \delta$. -/
theorem invMinDispersion_le_three_mul_log_div {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hd : 1 ≤ d) (hε₀ : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h𝒩 : IsDeltaApprox d ε δ 𝒩) (hcard : 3 ≤ 𝒩.card) :
    (invMinDispersion ε d : ℝ) ≤ 3 * Real.log (𝒩.card : ℝ) / δ := by
  set M : ℕ := ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊
  have hM : 1 ≤ M := one_le_floor_three_mul_log_div hδ₀ hδ₁ hcard
  have hcard_real : (3 : ℝ) ≤ (𝒩.card : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hpos_lhs : 0 < 1 - 1 / (𝒩.card : ℝ) := by
    have hdiv : 1 / (𝒩.card : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hcard_real
    linarith
  have hprob := one_sub_inv_card_le_sampleCubeMeasure_dispersion_le hε₀.le hδ₀ hδ₁ h𝒩 hcard
  obtain ⟨X, hX_cube, hX_disp⟩ :=
    exists_mem_closedUnitCube_of_sampleCubeMeasure_real_pos (hpos_lhs.trans_le hprob)
  have hle_M : invMinDispersion ε d ≤ M :=
    invMinDispersion_le_of_range hd hε₀ hM hX_cube hX_disp
  have hlog_pos : 0 ≤ 3 * Real.log (𝒩.card : ℝ) / δ := by
    have hlog := one_lt_log_natCast_of_three_le hcard
    exact div_nonneg (by linarith) hδ₀.le
  exact (Nat.cast_le.mpr hle_M).trans (Nat.floor_le hlog_pos)

/-- Given a $\delta$-approximation $\widetilde{\mathcal{N}}$ for
$\widetilde{\mathcal{B}}_d(\varepsilon)$ with $\varepsilon \ge 0$, $\delta \in (0, 1)$, and
$|\widetilde{\mathcal{N}}| \ge 3$,
$\widetilde{M} = \lfloor (3 \ln |\widetilde{\mathcal{N}}|) / \delta \rfloor$ independent uniform
points in $[0, 1]^d$ achieve torus dispersion at most $\varepsilon$ with probability at least
$1 - 1 / |\widetilde{\mathcal{N}}|$. -/
theorem one_sub_inv_card_le_sampleCubeMeasure_torusDispersion_le {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h𝒩 : IsTorusDeltaApprox d ε δ 𝒩) (hcard : 3 ≤ 𝒩.card) :
    1 - 1 / (𝒩.card : ℝ) ≤
      (BracketingCover.sampleCubeMeasure ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊ d).real
        {X | torusDispersion (Set.range X) ≤ ε} := by
  have h𝒩₁ := (isTorusDeltaApprox_iff.mp h𝒩).1
  have hpierce := one_sub_inv_card_le_sampleCubeMeasure_pierce hδ₀ hδ₁ hcard
    (fun A hA ↦ measurableSet_of_mem_torusBoxes (h𝒩₁ A hA))
    (fun A hA ↦ subset_closedUnitCube_of_mem_torusBoxes (h𝒩₁ A hA))
  refine hpierce.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX ↦ ?_))
  exact torusDispersion_le_of_isTorusDeltaApprox hε₀ h𝒩 hX

/-- Pure union-bound upper bound on the inverse minimal torus dispersion: for $d \ge 1$,
$\varepsilon > 0$, $\delta \in (0, 1)$, and any $\delta$-approximation $\widetilde{\mathcal{N}}$
for $\widetilde{\mathcal{B}}_d(\varepsilon)$ with $|\widetilde{\mathcal{N}}| \ge 3$,
$\widetilde{N}(\varepsilon, d) \le (3 \ln |\widetilde{\mathcal{N}}|) / \delta$. -/
theorem torusInvMinDispersion_le_three_mul_log_div {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hd : 1 ≤ d) (hε₀ : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h𝒩 : IsTorusDeltaApprox d ε δ 𝒩) (hcard : 3 ≤ 𝒩.card) :
    (torusInvMinDispersion ε d : ℝ) ≤ 3 * Real.log (𝒩.card : ℝ) / δ := by
  set M : ℕ := ⌊3 * Real.log (𝒩.card : ℝ) / δ⌋₊
  have hM : 1 ≤ M := one_le_floor_three_mul_log_div hδ₀ hδ₁ hcard
  have hcard_real : (3 : ℝ) ≤ (𝒩.card : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hpos_lhs : 0 < 1 - 1 / (𝒩.card : ℝ) := by
    have hdiv : 1 / (𝒩.card : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hcard_real
    linarith
  have hprob := one_sub_inv_card_le_sampleCubeMeasure_torusDispersion_le hε₀.le hδ₀ hδ₁ h𝒩 hcard
  obtain ⟨X, hX_cube, hX_disp⟩ :=
    exists_mem_closedUnitCube_of_sampleCubeMeasure_real_pos (hpos_lhs.trans_le hprob)
  have hle_M : torusInvMinDispersion ε d ≤ M :=
    torusInvMinDispersion_le_of_range hd hε₀ hM hX_cube hX_disp
  have hlog_pos : 0 ≤ 3 * Real.log (𝒩.card : ℝ) / δ := by
    have hlog := one_lt_log_natCast_of_three_le hcard
    exact div_nonneg (by linarith) hδ₀.le
  exact (Nat.cast_le.mpr hle_M).trans (Nat.floor_le hlog_pos)

end UnionBound

/-! ### 3. Two-Phase Random and Deterministic Piercing -/

section TwoPhasePiercing

private lemma nonempty_of_volume_real_pos {d : ℕ} {A : Set (Fin d → ℝ)}
    (hpos : 0 < volume.real A) : A.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Two-phase random-plus-deterministic piercing: for $\delta \in (0, 1]$, $M \ge 1$, and any
finite family $\mathcal{F}$ of Borel measurable subsets of $[0, 1]^d$ each of Lebesgue measure at
least $\delta$, there exists a finite subset $P \subseteq [0, 1]^d$ piercing every $A \in
\mathcal{F}$ with $|P| \le M + \lfloor |\mathcal{F}| (1 - \delta)^M \rfloor$ and
$|P| \le M + |\mathcal{F}| e^{-\delta M}$. -/
theorem exists_finset_piercing_closedUnitCube_card_le {d M : ℕ} {δ : ℝ}
    {ℱ : Finset (Set (Fin d → ℝ))} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hM : 1 ≤ M)
    (hmeas : ∀ A ∈ ℱ, MeasurableSet A)
    (hsub : ∀ A ∈ ℱ, A ⊆ BracketingCover.closedUnitCube d)
    (hvol : ∀ A ∈ ℱ, δ ≤ volume.real A) :
    ∃ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧
      (∀ A ∈ ℱ, (A ∩ (P : Set (Fin d → ℝ))).Nonempty) ∧
      P.card ≤ M + ⌊(ℱ.card : ℝ) * (1 - δ) ^ M⌋₊ ∧
      (P.card : ℝ) ≤ (M : ℝ) + (ℱ.card : ℝ) * Real.exp (-δ * (M : ℝ)) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM) with ⟨m, rfl⟩
  let μ : Measure (Fin (m + 1) → Fin d → ℝ) := BracketingCover.sampleCubeMeasure (m + 1) d
  let E : Set (Fin d → ℝ) → Set (Fin (m + 1) → Fin d → ℝ) := fun A ↦ {X | Disjoint (Set.range X) A}
  let bNat : (Fin (m + 1) → Fin d → ℝ) → ℕ :=
    fun X ↦ (ℱ.filter fun A ↦ Disjoint (Set.range X) A).card
  let b : (Fin (m + 1) → Fin d → ℝ) → ℝ :=
    fun X ↦ ∑ A ∈ ℱ, (E A).indicator (1 : (Fin (m + 1) → Fin d → ℝ) → ℝ) X
  have hb_eq : ∀ X, b X = (bNat X : ℝ) := fun X ↦ by
    simp only [b, bNat, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  have hE_int : ∀ A ∈ ℱ,
      Integrable ((E A).indicator (1 : (Fin (m + 1) → Fin d → ℝ) → ℝ)) μ := fun A hA ↦
    (integrable_indicator_iff (measurableSet_disjoint_range (hmeas A hA))).mpr integrableOn_const
  have hb_int : Integrable b μ := integrable_finsetSum ℱ hE_int
  set R : ℝ := (ℱ.card : ℝ) * (1 - δ) ^ (m + 1)
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hδ₁) _)
  have hint_le : ∫ X, b X ∂μ ≤ R := by
    rw [integral_finsetSum ℱ hE_int]
    calc ∑ A ∈ ℱ, ∫ X, (E A).indicator (1 : (Fin (m + 1) → Fin d → ℝ) → ℝ) X ∂μ
        = ∑ A ∈ ℱ, μ.real (E A) :=
          Finset.sum_congr rfl fun A hA ↦
            integral_indicator_one (measurableSet_disjoint_range (hmeas A hA))
      _ ≤ ∑ _ ∈ ℱ, (1 - δ) ^ (m + 1) :=
          Finset.sum_le_sum fun A hA ↦
            sampleCubeMeasure_real_disjoint_range_le_one_sub_pow
              (hmeas A hA) (hsub A hA) (hvol A hA)
      _ = R := by rw [Finset.sum_const, nsmul_eq_mul]
  have hex_X₀ : ∃ X₀ : Fin (m + 1) → Fin d → ℝ,
      (∀ k, X₀ k ∈ BracketingCover.closedUnitCube d) ∧ bNat X₀ ≤ ⌊R⌋₊ := by
    by_contra! hall
    have hae : ∀ᵐ X ∂μ, (⌊R⌋₊ : ℝ) + 1 ≤ b X :=
      (ae_forall_mem_closedUnitCube (m + 1) d).mono fun X hX ↦ by
        rw [hb_eq X]
        exact_mod_cast Nat.succ_le_of_lt (hall X hX)
    have hconst : ∫ _, ((⌊R⌋₊ : ℝ) + 1) ∂μ = (⌊R⌋₊ : ℝ) + 1 := by
      rw [integral_const, probReal_univ, one_smul]
    have hle_int : (⌊R⌋₊ : ℝ) + 1 ≤ ∫ X, b X ∂μ :=
      hconst ▸ integral_mono_ae (integrable_const _) hb_int hae
    linarith [hint_le, Nat.lt_floor_add_one R]
  obtain ⟨X₀, hX₀_cube, hb₀⟩ := hex_X₀
  let ℱ₀ : Finset (Set (Fin d → ℝ)) := ℱ.filter fun A ↦ Disjoint (Set.range X₀) A
  let pick : Set (Fin d → ℝ) → (Fin d → ℝ) := fun A ↦ if h : A.Nonempty then h.some else 0
  let Q : Finset (Fin d → ℝ) := Finset.univ.image X₀
  let Q₀ : Finset (Fin d → ℝ) := ℱ₀.image pick
  let P : Finset (Fin d → ℝ) := Q ∪ Q₀
  have hpick_mem : ∀ A ∈ ℱ, pick A ∈ A := fun A hA ↦ by
    have hne : A.Nonempty := nonempty_of_volume_real_pos (hδ₀.trans_le (hvol A hA))
    dsimp only [pick]
    split_ifs
    exact hne.some_mem
  have hP_sub : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d := by
    intro z hz
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzQ | hzQ₀
    · rcases Finset.mem_image.mp hzQ with ⟨k, _, rfl⟩
      exact hX₀_cube k
    · rcases Finset.mem_image.mp hzQ₀ with ⟨A, hA₀, rfl⟩
      have hA : A ∈ ℱ := (Finset.mem_filter.mp hA₀).1
      exact hsub A hA (hpick_mem A hA)
  have hP_pierce : ∀ A ∈ ℱ, (A ∩ (P : Set (Fin d → ℝ))).Nonempty := by
    intro A hA
    by_cases hdisj : Disjoint (Set.range X₀) A
    · refine ⟨pick A, hpick_mem A hA, Finset.mem_coe.mpr (Finset.mem_union_right Q ?_)⟩
      exact Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hA, hdisj⟩)
    · rcases Set.not_disjoint_iff.mp hdisj with ⟨z, ⟨k, rfl⟩, hzA⟩
      exact ⟨X₀ k, hzA, Finset.mem_coe.mpr
        (Finset.mem_union_left Q₀ (Finset.mem_image_of_mem X₀ (Finset.mem_univ k)))⟩
  have hP_card : P.card ≤ (m + 1) + ⌊R⌋₊ := by
    have hQ_card : Q.card ≤ m + 1 :=
      Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have hQ₀_card : Q₀.card ≤ ⌊R⌋₊ := Finset.card_image_le.trans hb₀
    exact (Finset.card_union_le Q Q₀).trans (Nat.add_le_add hQ_card hQ₀_card)
  have hP_real :
      (P.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + (ℱ.card : ℝ) * Real.exp (-δ * ((m + 1 : ℕ) : ℝ)) := by
    have hcast : (P.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + (⌊R⌋₊ : ℝ) := by exact_mod_cast hP_card
    have hfloor_le : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR_nonneg
    have hexp_le : R ≤ (ℱ.card : ℝ) * Real.exp (-δ * ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (one_sub_pow_le_exp_neg_mul hδ₁ (m + 1)) (Nat.cast_nonneg _)
    linarith
  exact ⟨P, hP_sub, hP_pierce, hP_card, hP_real⟩

private lemma exp_one_add_le_four_of_le_third {δ : ℝ} (hδ₁ : δ ≤ 1 / 3) :
    Real.exp (1 + δ) ≤ 4 := by
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp4 : Real.exp 4 < (4 : ℝ) ^ 3 := by
    calc Real.exp 4
        = (Real.exp 1) ^ 4 := by
          rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      _ < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
      _ < (4 : ℝ) ^ 3 := by norm_num
  have hexp_four_thirds : Real.exp (4 / 3) ≤ 4 := by
    by_contra! hgt
    have hcube : (4 : ℝ) ^ 3 < (Real.exp (4 / 3)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = 4 by norm_num] at hcube
    linarith
  exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_four_thirds

private lemma exists_finset_piercing_card_le_log_four_mul {d : ℕ} {δ B : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3)
    (hmeas : ∀ A ∈ 𝒩, MeasurableSet A)
    (hsub : ∀ A ∈ 𝒩, A ⊆ BracketingCover.closedUnitCube d)
    (hB : (𝒩.card : ℝ) ≤ B) (he : Real.exp 1 ≤ δ * B) :
    1 ≤ Real.log (4 * δ * B) / δ ∧
      ∃ P : Finset (Fin d → ℝ),
        (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧
        (∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ (P : Set (Fin d → ℝ))).Nonempty) ∧
        (P.card : ℝ) ≤ Real.log (4 * δ * B) / δ := by
  classical
  have hδB_pos : 0 < δ * B := (Real.exp_pos 1).trans_le he
  have hB_pos : 0 < B := pos_of_mul_pos_right hδB_pos hδ₀.le
  have hlog_ge_one : 1 ≤ Real.log (δ * B) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have h1_le_rhs : 1 ≤ Real.log (4 * δ * B) / δ := by
    have hlog4 : 1 ≤ Real.log (4 * δ * B) :=
      hlog_ge_one.trans (Real.log_le_log hδB_pos (by linarith))
    exact (le_div_iff₀ hδ₀).mpr (by linarith)
  refine ⟨h1_le_rhs, ?_⟩
  let ℱ : Finset (Set (Fin d → ℝ)) := 𝒩.filter fun A ↦ δ ≤ volume.real A
  set M : ℕ := ⌈Real.log (δ * B) / δ⌉₊
  have hdiv_pos : 0 < Real.log (δ * B) / δ := div_pos (by linarith) hδ₀
  have hM : 1 ≤ M := Nat.ceil_pos.mpr hdiv_pos
  obtain ⟨P, hP_sub, hP_pierce_ℱ, -, hP_real⟩ :=
    exists_finset_piercing_closedUnitCube_card_le hδ₀ (by linarith) hM
      (fun A hA ↦ hmeas A (Finset.mem_filter.mp hA).1)
      (fun A hA ↦ hsub A (Finset.mem_filter.mp hA).1)
      (fun A hA ↦ (Finset.mem_filter.mp hA).2)
  have hP_pierce : ∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ (P : Set (Fin d → ℝ))).Nonempty :=
    fun A hA hvol ↦ hP_pierce_ℱ A (Finset.mem_filter.mpr ⟨hA, hvol⟩)
  have hM_le : (M : ℝ) ≤ Real.log (δ * B) / δ + 1 :=
    (Nat.ceil_lt_add_one hdiv_pos.le).le
  have hδM_ge : Real.log (δ * B) ≤ δ * (M : ℝ) := by
    have hceil : Real.log (δ * B) ≤ (M : ℝ) * δ :=
      (div_le_iff₀ hδ₀).mp (Nat.le_ceil (Real.log (δ * B) / δ))
    linarith
  have hexp_le : Real.exp (-δ * (M : ℝ)) ≤ (δ * B)⁻¹ := by
    calc Real.exp (-δ * (M : ℝ))
        ≤ Real.exp (-Real.log (δ * B)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (δ * B)))⁻¹ := Real.exp_neg _
      _ = (δ * B)⁻¹ := by rw [Real.exp_log hδB_pos]
  have hℱ_le_B : (ℱ.card : ℝ) ≤ B :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ 𝒩))).trans hB
  have hlog_step : Real.log (δ * B) + 1 + δ ≤ Real.log (4 * δ * B) := by
    calc Real.log (δ * B) + 1 + δ
        = Real.log (Real.exp (1 + δ)) + Real.log (δ * B) := by rw [Real.log_exp]; ring
      _ = Real.log (Real.exp (1 + δ) * (δ * B)) :=
          (Real.log_mul (Real.exp_pos _).ne' hδB_pos.ne').symm
      _ ≤ Real.log (4 * (δ * B)) :=
          Real.log_le_log (mul_pos (Real.exp_pos _) hδB_pos)
            (mul_le_mul_of_nonneg_right (exp_one_add_le_four_of_le_third hδ₁) hδB_pos.le)
      _ = Real.log (4 * δ * B) := by rw [← mul_assoc]
  have hP_bound : (P.card : ℝ) ≤ Real.log (4 * δ * B) / δ := by
    have hterm : (ℱ.card : ℝ) * Real.exp (-δ * (M : ℝ)) ≤ B * (δ * B)⁻¹ :=
      mul_le_mul hℱ_le_B hexp_le (Real.exp_pos _).le hB_pos.le
    calc (P.card : ℝ)
        ≤ (M : ℝ) + (ℱ.card : ℝ) * Real.exp (-δ * (M : ℝ)) := hP_real
      _ ≤ (Real.log (δ * B) / δ + 1) + B * (δ * B)⁻¹ := add_le_add hM_le hterm
      _ = (Real.log (δ * B) + 1 + δ) / δ := by field_simp [hδ₀.ne', hB_pos.ne']; ring
      _ ≤ Real.log (4 * δ * B) / δ := div_le_div_of_nonneg_right hlog_step hδ₀.le
  exact ⟨P, hP_sub, hP_pierce, hP_bound⟩

/-- Two-phase upper bound on the inverse minimal cube dispersion with an upper-bound parameter
$B$: for $d \ge 1$, $0 < \delta \le 1 / 3$, $\varepsilon > 0$, any $\delta$-approximation
$\mathcal{N}$ for $\mathcal{B}_d(\varepsilon)$, and any real $B \ge |\mathcal{N}|$ with
$\delta B \ge e$, we have $N(\varepsilon, d) \le \ln(4 \delta B) / \delta$. -/
theorem invMinDispersion_le_log_four_mul_of_le {d : ℕ} {ε δ B : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hd : 1 ≤ d) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3)
    (hε₀ : 0 < ε) (h𝒩 : IsDeltaApprox d ε δ 𝒩) (hB : (𝒩.card : ℝ) ≤ B)
    (he : Real.exp 1 ≤ δ * B) :
    (invMinDispersion ε d : ℝ) ≤ Real.log (4 * δ * B) / δ := by
  have h𝒩₁ := (isDeltaApprox_iff.mp h𝒩).1
  obtain ⟨h1_le, P, hP_sub, hP_pierce, hP_card⟩ :=
    exists_finset_piercing_card_le_log_four_mul hδ₀ hδ₁
      (fun A hA ↦ BracketingCover.measurableSet_of_mem_unanchoredBoxes (h𝒩₁ A hA))
      (fun A hA ↦ BracketingCover.subset_closedUnitCube_of_mem_unanchoredBoxes (h𝒩₁ A hA))
      hB he
  exact cast_invMinDispersion_le_of_dispersion_le hd hε₀ h1_le hP_sub hP_card
    (dispersion_le_of_isDeltaApprox hε₀.le h𝒩 hP_pierce)

/-- Two-phase upper bound on the inverse minimal cube dispersion in terms of $|\mathcal{N}|$: for
$d \ge 1$, $0 < \delta \le 1 / 3$, $\varepsilon > 0$, and any $\delta$-approximation
$\mathcal{N}$ for $\mathcal{B}_d(\varepsilon)$ satisfying $\delta |\mathcal{N}| \ge e$, we have
$N(\varepsilon, d) \le \ln(4 \delta |\mathcal{N}|) / \delta$. -/
theorem invMinDispersion_le_log_four_mul_card {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hd : 1 ≤ d) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3)
    (hε₀ : 0 < ε) (h𝒩 : IsDeltaApprox d ε δ 𝒩)
    (he : Real.exp 1 ≤ δ * (𝒩.card : ℝ)) :
    (invMinDispersion ε d : ℝ) ≤ Real.log (4 * δ * (𝒩.card : ℝ)) / δ :=
  invMinDispersion_le_log_four_mul_of_le hd hδ₀ hδ₁ hε₀ h𝒩 le_rfl he

/-- Two-phase upper bound on the inverse minimal torus dispersion with an upper-bound parameter
$B$: for $d \ge 1$, $0 < \delta \le 1 / 3$, $\varepsilon > 0$, any $\delta$-approximation
$\widetilde{\mathcal{N}}$ for $\widetilde{\mathcal{B}}_d(\varepsilon)$, and any real
$B \ge |\widetilde{\mathcal{N}}|$ with $\delta B \ge e$, we have
$\widetilde{N}(\varepsilon, d) \le \ln(4 \delta B) / \delta$. -/
theorem torusInvMinDispersion_le_log_four_mul_of_le {d : ℕ} {ε δ B : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hd : 1 ≤ d) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3)
    (hε₀ : 0 < ε) (h𝒩 : IsTorusDeltaApprox d ε δ 𝒩) (hB : (𝒩.card : ℝ) ≤ B)
    (he : Real.exp 1 ≤ δ * B) :
    (torusInvMinDispersion ε d : ℝ) ≤ Real.log (4 * δ * B) / δ := by
  have h𝒩₁ := (isTorusDeltaApprox_iff.mp h𝒩).1
  obtain ⟨h1_le, P, hP_sub, hP_pierce, hP_card⟩ :=
    exists_finset_piercing_card_le_log_four_mul hδ₀ hδ₁
      (fun A hA ↦ measurableSet_of_mem_torusBoxes (h𝒩₁ A hA))
      (fun A hA ↦ subset_closedUnitCube_of_mem_torusBoxes (h𝒩₁ A hA))
      hB he
  exact cast_torusInvMinDispersion_le_of_torusDispersion_le hd hε₀ h1_le hP_sub hP_card
    (torusDispersion_le_of_isTorusDeltaApprox hε₀.le h𝒩 hP_pierce)

/-- Two-phase upper bound on the inverse minimal torus dispersion in terms of
$|\widetilde{\mathcal{N}}|$: for $d \ge 1$, $0 < \delta \le 1 / 3$, $\varepsilon > 0$, and any
$\delta$-approximation $\widetilde{\mathcal{N}}$ for $\widetilde{\mathcal{B}}_d(\varepsilon)$
satisfying $\delta |\widetilde{\mathcal{N}}| \ge e$, we have
$\widetilde{N}(\varepsilon, d) \le \ln(4 \delta |\widetilde{\mathcal{N}}|) / \delta$. -/
theorem torusInvMinDispersion_le_log_four_mul_card {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} (hd : 1 ≤ d) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3)
    (hε₀ : 0 < ε) (h𝒩 : IsTorusDeltaApprox d ε δ 𝒩)
    (he : Real.exp 1 ≤ δ * (𝒩.card : ℝ)) :
    (torusInvMinDispersion ε d : ℝ) ≤ Real.log (4 * δ * (𝒩.card : ℝ)) / δ :=
  torusInvMinDispersion_le_log_four_mul_of_le hd hδ₀ hδ₁ hε₀ h𝒩 le_rfl he

end TwoPhasePiercing

end PaperLib.NumberTheory.Dispersion
