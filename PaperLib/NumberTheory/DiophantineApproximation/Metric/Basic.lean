module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.SimultaneousExponent

import Mathlib.Analysis.PSeries

/-!
# Simultaneous $\psi$-Approximable Sets and the Convergent Khintchine–Groshev Theorem

This module introduces level-$q$ resonant thickened lattices and simultaneous $\psi$-approximable
sets on finite-dimensional coordinate spaces $\mathbb{R}^\iota$, proves the convergent
Khintchine–Groshev theorem via unit-cube covering and Borel–Cantelli, establishes the full-space
versus Lebesgue-null dichotomy for power-law rates $q \mapsto q^{-\tau}$ at the Dirichlet threshold
$|\iota|^{-1}$, and deduces the almost-everywhere simultaneous Diophantine exponent law
$\omega(\theta) = |\iota|^{-1}$:

- Level-$q$ resonant thickened lattices (`TauCeti.resonantThickenedSet`) and simultaneous
  $\psi$-approximable sets (`TauCeti.psiApproximableSet`), together with their membership
  characterizations, $\mathbb{Z}^\iota$-periodicity, negation symmetry, monotonicity, and bridge to
  `TauCeti.simultaneousApproximationDenominators` for power-law rates $q \mapsto q^{-\tau}$.
- The **convergent Khintchine–Groshev theorem**
  (`TauCeti.volume_psiApproximableSet_eq_zero_of_summable`,
  `TauCeti.volume_psiApproximableSet_eq_zero`), the **metric dichotomy for power-law rates**
  (`TauCeti.psiApproximableSet_rpow_neg_eq_univ`,
  `TauCeti.volume_psiApproximableSet_rpow_neg_eq_zero`), and the **almost-everywhere simultaneous
  exponent law** $\omega(\theta) = |\iota|^{-1}$
  (`TauCeti.volume_gt_inv_card_simultaneousExponent_eq_zero`,
  `TauCeti.ae_simultaneousExponent_eq_inv_card`).

## Main declarations

- `TauCeti.resonantThickenedSet`, `TauCeti.psiApproximableSet`: level-$q$ resonant thickened lattice
  $\mathcal{A}_\iota(\psi, q)$ and simultaneous $\psi$-approximable $\limsup$ set
  $\mathcal{W}_\iota(\psi) \subseteq \mathbb{R}^\iota$.
- `TauCeti.volume_psiApproximableSet_eq_zero_of_summable`,
  `TauCeti.volume_psiApproximableSet_eq_zero`: convergent Khintchine–Groshev theorem.
- `TauCeti.psiApproximableSet_rpow_neg_eq_univ`,
  `TauCeti.volume_psiApproximableSet_rpow_neg_eq_zero`: full-space vs Lebesgue-null dichotomy for
  $q \mapsto q^{-\tau}$ at the Dirichlet threshold $|\iota|^{-1}$.
- `TauCeti.volume_gt_inv_card_simultaneousExponent_eq_zero`,
  `TauCeti.ae_simultaneousExponent_eq_inv_card`: almost-everywhere value of the simultaneous
  Diophantine exponent.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### Simultaneous $\psi$-Approximable Sets -/

section Definitions

variable {ι : Type*}

/-- The level-`q` resonant thickened lattice $\mathcal{A}_\iota(\psi, q) \subseteq \mathbb{R}^\iota$
consisting of tuples $\theta$ admitting an integer numerator tuple $p \in \mathbb{Z}^\iota$ with
$|q \theta_i - p_i| \le \psi(q)$ for every $i \in \iota$ (empty at $q = 0$). -/
def resonantThickenedSet (ι : Type*) (ψ : ℕ → ℝ) (q : ℕ) : Set (ι → ℝ) :=
  {θ | 0 < q ∧ ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - p i| ≤ ψ q}

/-- Explicit set-builder formula for `TauCeti.resonantThickenedSet`. -/
theorem resonantThickenedSet_def (ι : Type*) (ψ : ℕ → ℝ) (q : ℕ) :
    resonantThickenedSet ι ψ q =
      {θ | 0 < q ∧ ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - p i| ≤ ψ q} :=
  rfl

/-- Membership characterization for the resonant thickened lattice
`TauCeti.resonantThickenedSet ι ψ q`. -/
@[grind =]
theorem mem_resonantThickenedSet {ψ : ℕ → ℝ} {q : ℕ} {θ : ι → ℝ} :
    θ ∈ resonantThickenedSet ι ψ q ↔
      0 < q ∧ ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - p i| ≤ ψ q :=
  Iff.rfl

/-- At denominator `0`, the resonant thickened lattice `TauCeti.resonantThickenedSet ι ψ 0`
is empty. -/
@[simp]
theorem resonantThickenedSet_zero (ι : Type*) (ψ : ℕ → ℝ) :
    resonantThickenedSet ι ψ 0 = ∅ := by
  ext θ
  simp [mem_resonantThickenedSet]

/-- When $\psi(q) < 0$ on a nonempty index type $\iota$, the resonant thickened lattice at level
$q$ is empty. -/
theorem resonantThickenedSet_eq_empty_of_neg [Nonempty ι] {ψ : ℕ → ℝ} {q : ℕ} (hψ : ψ q < 0) :
    resonantThickenedSet ι ψ q = ∅ := by
  ext θ
  simp only [mem_resonantThickenedSet, mem_empty_iff_false, iff_false, not_and, not_exists]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact fun _ p hp ↦ (abs_nonneg _).not_gt ((hp i₀).trans_lt hψ)

/-- Membership in `resonantThickenedSet` is equivalent to nearest-integer approximation at every
coordinate. -/
theorem mem_resonantThickenedSet_iff_abs_round {ψ : ℕ → ℝ} {q : ℕ} {θ : ι → ℝ} :
    θ ∈ resonantThickenedSet ι ψ q ↔
      0 < q ∧ ∀ i, |(q : ℝ) * θ i - round ((q : ℝ) * θ i)| ≤ ψ q := by
  rw [mem_resonantThickenedSet]
  exact and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ i ↦ (round_le _ (p i)).trans (hp i),
    fun h ↦ ⟨fun i ↦ round ((q : ℝ) * θ i), h⟩⟩

/-- Integer-translation invariance of `resonantThickenedSet`. -/
theorem add_intCast_mem_resonantThickenedSet_iff {ψ : ℕ → ℝ} {q : ℕ} {θ : ι → ℝ} (z : ι → ℤ) :
    (fun i ↦ θ i + (z i : ℝ)) ∈ resonantThickenedSet ι ψ q ↔ θ ∈ resonantThickenedSet ι ψ q := by
  simp only [mem_resonantThickenedSet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ p i - (q : ℤ) * z i, fun i ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨fun i ↦ p i + (q : ℤ) * z i, fun i ↦ ?_⟩⟩ <;>
  · convert hp i using 2; push_cast; ring

/-- Coordinatewise negation symmetry of `resonantThickenedSet`. -/
theorem neg_mem_resonantThickenedSet_iff {ψ : ℕ → ℝ} {q : ℕ} {θ : ι → ℝ} :
    (-θ) ∈ resonantThickenedSet ι ψ q ↔ θ ∈ resonantThickenedSet ι ψ q := by
  simp only [mem_resonantThickenedSet, Pi.neg_apply]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨-p, fun i ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨-p, fun i ↦ ?_⟩⟩ <;>
  · rw [← abs_neg]; convert hp i using 2; simp [Pi.neg_apply]; ring

/-- The simultaneous $\psi$-approximable set $\mathcal{W}_\iota(\psi) \subseteq \mathbb{R}^\iota$,
defined as the limit superior $\limsup_{q \to \infty} \mathcal{A}_\iota(\psi, q)$. -/
def psiApproximableSet (ι : Type*) (ψ : ℕ → ℝ) : Set (ι → ℝ) :=
  limsup (resonantThickenedSet ι ψ) atTop

/-- Explicit `Filter.limsup` formula for `TauCeti.psiApproximableSet`. -/
theorem psiApproximableSet_def (ι : Type*) (ψ : ℕ → ℝ) :
    psiApproximableSet ι ψ = limsup (resonantThickenedSet ι ψ) atTop :=
  rfl

/-- Filter-frequent membership characterization of `TauCeti.psiApproximableSet ι ψ` along
`Filter.atTop`. -/
@[grind =]
theorem mem_psiApproximableSet_iff_frequently {ψ : ℕ → ℝ} {θ : ι → ℝ} :
    θ ∈ psiApproximableSet ι ψ ↔
      ∃ᶠ q : ℕ in atTop, 0 < q ∧ ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - p i| ≤ ψ q := by
  simp [psiApproximableSet, mem_limsup_iff_frequently_mem, mem_resonantThickenedSet]

/-- Membership in `psiApproximableSet` holds if and only if infinitely many positive denominators
$q \in \mathbb{N}$ admit simultaneous approximations within $\psi(q)$. -/
theorem mem_psiApproximableSet_iff_infinite {ψ : ℕ → ℝ} {θ : ι → ℝ} :
    θ ∈ psiApproximableSet ι ψ ↔
      {q : ℕ | 0 < q ∧ ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - p i| ≤ ψ q}.Infinite := by
  rw [mem_psiApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]

/-- Integer-translation invariance of `psiApproximableSet`. -/
theorem add_intCast_mem_psiApproximableSet_iff {ψ : ℕ → ℝ} {θ : ι → ℝ} (z : ι → ℤ) :
    (fun i ↦ θ i + (z i : ℝ)) ∈ psiApproximableSet ι ψ ↔ θ ∈ psiApproximableSet ι ψ := by
  simp only [psiApproximableSet_def, mem_limsup_iff_frequently_mem,
    add_intCast_mem_resonantThickenedSet_iff]

/-- Coordinatewise negation symmetry of `psiApproximableSet`. -/
theorem neg_mem_psiApproximableSet_iff {ψ : ℕ → ℝ} {θ : ι → ℝ} :
    (-θ) ∈ psiApproximableSet ι ψ ↔ θ ∈ psiApproximableSet ι ψ := by
  simp only [psiApproximableSet_def, mem_limsup_iff_frequently_mem,
    neg_mem_resonantThickenedSet_iff]

/-- Eventual pointwise monotonicity of `psiApproximableSet` in the approximation function $\psi$. -/
theorem psiApproximableSet_mono_eventually {ψ₁ ψ₂ : ℕ → ℝ}
    (hψ : ∀ᶠ q in atTop, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    psiApproximableSet ι ψ₁ ⊆ psiApproximableSet ι ψ₂ := fun _ hθ ↦ by
  rw [mem_psiApproximableSet_iff_frequently] at hθ ⊢
  exact (hθ.and_eventually hψ).mono fun _ ⟨⟨hq, p, hp⟩, hle⟩ ↦
    ⟨hq, p, fun i ↦ (hp i).trans (hle hq)⟩

/-- Pointwise monotonicity of `psiApproximableSet` on positive denominators $q \ge 1$. -/
theorem psiApproximableSet_mono {ψ₁ ψ₂ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → ψ₁ q ≤ ψ₂ q) :
    psiApproximableSet ι ψ₁ ⊆ psiApproximableSet ι ψ₂ :=
  psiApproximableSet_mono_eventually (Eventually.of_forall hψ)

/-- Bridge between power-law $\psi$-approximability $q \mapsto q^{-\tau}$ and infinitude of
`TauCeti.simultaneousApproximationDenominators`. -/
theorem mem_psiApproximableSet_rpow_neg_iff {θ : ι → ℝ} {τ : ℝ} :
    θ ∈ psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) ↔
      (simultaneousApproximationDenominators θ τ).Infinite := by
  rw [mem_psiApproximableSet_iff_infinite]
  have heq : {q : ℕ | 0 < q ∧ ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - p i| ≤ (q : ℝ) ^ (-τ)} =
      simultaneousApproximationDenominators θ τ := by
    ext q
    simp only [mem_ofPred_eq, mem_simultaneousApproximationDenominators]
  rw [heq]

end Definitions

/-! ### Covering by Integer Translates of the Unit Cube -/

section UnitCubeReduction

private lemma univ_eq_iUnion_unitCube_translates (ι : Type*) :
    (univ : Set (ι → ℝ)) = ⋃ z : ι → ℤ, (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹' Icc 0 1 := by
  ext θ
  simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
  exact ⟨fun i ↦ -⌊θ i⌋,
    fun i ↦ by simp only [Pi.zero_apply, Int.cast_neg]; linarith [Int.floor_le (θ i)],
    fun i ↦ by simp only [Pi.one_apply, Int.cast_neg]; linarith [Int.lt_floor_add_one (θ i)]⟩

private lemma subset_iUnion_preimage_inter_unitCube {ι : Type*} {S : Set (ι → ℝ)}
    (hper : ∀ (θ : ι → ℝ) (z : ι → ℤ), (fun i ↦ θ i + (z i : ℝ)) ∈ S ↔ θ ∈ S) :
    S ⊆ ⋃ z : ι → ℤ, (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹' (S ∩ Icc 0 1) := fun θ hθ ↦ by
  obtain ⟨z, hz⟩ := mem_iUnion.1 (univ_eq_iUnion_unitCube_translates ι ▸ mem_univ θ)
  exact mem_iUnion.2 ⟨z, (hper θ z).2 hθ, hz⟩

private lemma volume_eq_zero_of_inter_unitCube {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (hper : ∀ (θ : ι → ℝ) (z : ι → ℤ), (fun i ↦ θ i + (z i : ℝ)) ∈ S ↔ θ ∈ S)
    (hcube : volume (S ∩ Icc 0 1) = 0) : volume S = 0 := by
  refine measure_mono_null (subset_iUnion_preimage_inter_unitCube hper)
    (measure_iUnion_null_iff.2 fun z ↦ ?_)
  change volume ((· + fun i ↦ (z i : ℝ)) ⁻¹' (S ∩ Icc 0 1)) = 0
  rwa [measure_preimage_add_right]

private lemma resonant_unitCube_round_bounds {ι : Type*} (q : ℕ)
    {θ : ι → ℝ} (hθ : θ ∈ Icc (0 : ι → ℝ) 1) (i : ι) :
    0 ≤ round ((q : ℝ) * θ i) ∧ (round ((q : ℝ) * θ i)).toNat < q + 1 := by
  have hhalf : |(q : ℝ) * θ i - round ((q : ℝ) * θ i)| ≤ 1 / 2 := abs_sub_round _
  have h0 : 0 ≤ (q : ℝ) * θ i := mul_nonneg (Nat.cast_nonneg q) (hθ.1 i)
  have hlow : (-1 / 2 : ℝ) ≤ (round ((q : ℝ) * θ i) : ℝ) := by linarith [(abs_le.1 hhalf).2]
  have hnonneg : 0 ≤ round ((q : ℝ) * θ i) := by
    by_contra! hneg
    have hle : (round ((q : ℝ) * θ i) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    linarith
  have hqθ : (q : ℝ) * θ i ≤ q := mul_le_of_le_one_right (Nat.cast_nonneg q) (hθ.2 i)
  have hhigh : (round ((q : ℝ) * θ i) : ℝ) ≤ (q : ℝ) + 1 / 2 := by linarith [(abs_le.1 hhalf).1]
  have hltZ : round ((q : ℝ) * θ i) < (q : ℤ) + 1 := by
    by_contra! hge
    have hgeR : (q : ℝ) + 1 ≤ (round ((q : ℝ) * θ i) : ℝ) := by exact_mod_cast hge
    linarith
  have hto := Int.toNat_of_nonneg hnonneg
  exact ⟨hnonneg, by omega⟩

private lemma resonantThickenedSet_inter_unitCube_subset_closedBalls
    {ι : Type*} [Fintype ι] {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (hψ : 0 ≤ ψ q) :
    resonantThickenedSet ι ψ q ∩ Icc 0 1 ⊆
      ⋃ p : ι → Fin (q + 1),
        closedBall (fun i ↦ ((p i : ℕ) : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) := by
  rintro θ ⟨hθ_res, hθ_cube⟩
  rw [mem_resonantThickenedSet_iff_abs_round] at hθ_res
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  let p : ι → Fin (q + 1) := fun i ↦
    ⟨(round ((q : ℝ) * θ i)).toNat, (resonant_unitCube_round_bounds q hθ_cube i).2⟩
  refine mem_iUnion.2 ⟨p, ?_⟩
  rw [mem_closedBall, dist_pi_le_iff (div_nonneg hψ hqR.le)]
  intro i
  rw [Real.dist_eq]
  have hcast : (((p i : ℕ) : ℝ)) = (round ((q : ℝ) * θ i) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (resonant_unitCube_round_bounds q hθ_cube i).1
  have hdiv : θ i - ((p i : ℕ) : ℝ) / (q : ℝ) =
      ((q : ℝ) * θ i - round ((q : ℝ) * θ i)) / (q : ℝ) := by
    rw [hcast]; field_simp [hqR.ne']
  rw [hdiv, abs_div, abs_of_pos hqR]
  exact div_le_div_of_nonneg_right (hθ_res.2 i) hqR.le

end UnitCubeReduction

/-! ### Convergent Khintchine–Groshev Theorem and Almost-Everywhere Simultaneous Exponent -/

section KhintchineGroshev

variable {ι : Type*} [Fintype ι]

private lemma volume_resonantThickenedSet_inter_unitCube_le
    {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hψ : 0 ≤ ψ q) :
    volume (resonantThickenedSet ι ψ q ∩ Icc 0 1) ≤
      ENNReal.ofReal ((4 : ℝ) ^ Fintype.card ι * ψ q ^ Fintype.card ι) := by
  classical
  let n := Fintype.card ι
  have hq_pos : 0 < q := hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  calc
    volume (resonantThickenedSet ι ψ q ∩ Icc 0 1)
      ≤ volume (⋃ p : ι → Fin (q + 1),
          closedBall (fun i ↦ ((p i : ℕ) : ℝ) / (q : ℝ)) (ψ q / (q : ℝ))) :=
        measure_mono (resonantThickenedSet_inter_unitCube_subset_closedBalls hq_pos hψ)
    _ ≤ ∑ p : ι → Fin (q + 1),
          volume (closedBall (fun i ↦ ((p i : ℕ) : ℝ) / (q : ℝ)) (ψ q / (q : ℝ))) :=
        measure_iUnion_fintype_le volume _
    _ = (((q + 1) ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * (ψ q / (q : ℝ))) ^ n) := by
        simp only [Real.volume_pi_closedBall _ (div_nonneg hψ hqR.le), Finset.sum_const,
          Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        rfl
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n * ψ q ^ n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard : (((q + 1) ^ n : ℕ) : ℝ) ≤ (2 * (q : ℝ)) ^ n := by
          push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) n
        calc (((q + 1) ^ n : ℕ) : ℝ) * (2 * (ψ q / (q : ℝ))) ^ n
            ≤ (2 * (q : ℝ)) ^ n * (2 * (ψ q / (q : ℝ))) ^ n :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (2 * (q : ℝ) * (2 * (ψ q / (q : ℝ)))) ^ n := (mul_pow _ _ n).symm
          _ = (4 * ψ q) ^ n := by congr 1; field_simp [hqR.ne']; ring
          _ = (4 : ℝ) ^ n * ψ q ^ n := mul_pow 4 (ψ q) n

/-- **Convergent Khintchine–Groshev theorem** (shifted series index $q + 1$): for a finite
index set $\iota$ of cardinality $n = |\iota|$ and $\psi : \mathbb{N} \to \mathbb{R}$ satisfying
$\psi(q) \ge 0$ for all $q \ge 1$ and $\sum_{q=1}^\infty \psi(q)^n < \infty$ (note that when
$\iota$ is empty, $n = 0$ and $\sum_{q=1}^\infty 1 = \infty$ never converges), the simultaneous
$\psi$-approximable set $\mathcal{W}_\iota(\psi)$ has $n$-dimensional Lebesgue measure zero. -/
theorem volume_psiApproximableSet_eq_zero_of_summable {ψ : ℕ → ℝ}
    (hψ_nonneg : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hψ_sum : Summable (fun q : ℕ ↦ ψ (q + 1) ^ Fintype.card ι)) :
    volume (psiApproximableSet ι ψ) = 0 := by
  let n := Fintype.card ι
  refine volume_eq_zero_of_inter_unitCube (fun _ z ↦ add_intCast_mem_psiApproximableSet_iff z) ?_
  have hinter : psiApproximableSet ι ψ ∩ Icc 0 1 ⊆
      limsup (fun q : ℕ ↦ resonantThickenedSet ι ψ q ∩ Icc 0 1) atTop := by
    rintro θ ⟨hθ, hcube⟩
    rw [psiApproximableSet_def, mem_limsup_iff_frequently_mem] at hθ
    exact mem_limsup_iff_frequently_mem.2 (hθ.mono fun _ hq ↦ ⟨hq, hcube⟩)
  refine measure_mono_null hinter (measure_limsup_atTop_eq_zero ?_)
  have hsum0 : Summable (fun q : ℕ ↦ if q = 0 then (0 : ℝ) else (4 : ℝ) ^ n * ψ q ^ n) := by
    rw [← summable_nat_add_iff 1]
    simpa using hψ_sum.mul_left ((4 : ℝ) ^ n)
  have hnn0 : ∀ q : ℕ, 0 ≤ (if q = 0 then (0 : ℝ) else (4 : ℝ) ^ n * ψ q ^ n) := fun q ↦ by
    split_ifs with hq
    · exact le_rfl
    · exact mul_nonneg (by positivity) (pow_nonneg (hψ_nonneg q (Nat.pos_of_ne_zero hq)) n)
  have hbound : ∀ q : ℕ, volume (resonantThickenedSet ι ψ q ∩ Icc 0 1) ≤
      ENNReal.ofReal (if q = 0 then (0 : ℝ) else (4 : ℝ) ^ n * ψ q ^ n) := by
    rintro (_ | q)
    · simp
    · simpa using volume_resonantThickenedSet_inter_unitCube_le (Nat.succ_pos q)
        (hψ_nonneg (q + 1) (Nat.succ_pos q))
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn0 hsum0]
  exact ENNReal.ofReal_ne_top

/-- **Convergent Khintchine–Groshev theorem** (unshifted `Summable` form): for a finite index
set $\iota$, if $\psi(q) \ge 0$ for $q \ge 1$ and $\sum_{q=0}^\infty \psi(q)^{|\iota|} < \infty$,
then $\mathrm{vol}(\mathcal{W}_\iota(\psi)) = 0$. -/
theorem volume_psiApproximableSet_eq_zero {ψ : ℕ → ℝ}
    (hψ_nonneg : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hψ_sum : Summable (fun q : ℕ ↦ ψ q ^ Fintype.card ι)) :
    volume (psiApproximableSet ι ψ) = 0 :=
  volume_psiApproximableSet_eq_zero_of_summable hψ_nonneg ((summable_nat_add_iff 1).2 hψ_sum)

/-- **Metric dichotomy for power-law rates (subcritical / critical regime)**: when
$\tau \le |\iota|^{-1}$, Dirichlet's simultaneous theorem implies that every vector in
$\mathbb{R}^\iota$ is $q \mapsto q^{-\tau}$-approximable. -/
theorem psiApproximableSet_rpow_neg_eq_univ {τ : ℝ} (hτ : τ ≤ (Fintype.card ι : ℝ)⁻¹) :
    psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) = univ := by
  ext θ
  simp only [mem_psiApproximableSet_rpow_neg_iff, mem_univ, iff_true]
  exact (infinite_simultaneousApproximationDenominators_inv_card θ).mono
    (simultaneousApproximationDenominators_antitone θ hτ)

/-- **Metric dichotomy for power-law rates (supercritical regime)**: when $|\iota|^{-1} < \tau$ on
a nonempty finite index set $\iota$, the power-law approximable set
$\mathcal{W}_\iota(q \mapsto q^{-\tau})$ has Lebesgue measure zero. -/
theorem volume_psiApproximableSet_rpow_neg_eq_zero [Nonempty ι] {τ : ℝ}
    (hτ : (Fintype.card ι : ℝ)⁻¹ < τ) :
    volume (psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ))) = 0 := by
  let n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  have hexp : (-τ) * (n : ℝ) < -1 := by
    have h1 : 1 < (n : ℝ) * τ := (inv_lt_iff_one_lt_mul₀' hn_pos).1 hτ
    linarith
  refine volume_psiApproximableSet_eq_zero (fun q _ ↦ Real.rpow_nonneg (Nat.cast_nonneg q) _) ?_
  have hcongr : (fun q : ℕ ↦ (q : ℝ) ^ (-τ * (n : ℝ))) =
      (fun q : ℕ ↦ ((q : ℝ) ^ (-τ)) ^ n) := by
    ext q
    rw [← Real.rpow_natCast ((q : ℝ) ^ (-τ)) n, ← Real.rpow_mul (Nat.cast_nonneg q)]
  rw [← hcongr, Real.summable_nat_rpow]
  exact hexp

/-- The super-Dirichlet simultaneous set $\{\theta \in \mathbb{R}^\iota : \omega(\theta) > 1/n\}$
has Lebesgue measure zero. -/
theorem volume_gt_inv_card_simultaneousExponent_eq_zero [Nonempty ι] :
    volume {θ : ι → ℝ | (Fintype.card ι : ℝ≥0∞)⁻¹ < simultaneousExponent θ} = 0 := by
  let n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn_pos
  have hsub : {θ : ι → ℝ | (n : ℝ≥0∞)⁻¹ < simultaneousExponent θ} ⊆
      ⋃ k : ℕ, psiApproximableSet ι
        (fun q : ℕ ↦ (q : ℝ) ^ (-((n : ℝ)⁻¹ + 1 / ((k : ℝ) + 1)))) := by
    intro θ hθ
    rw [mem_ofPred_eq] at hθ
    have hinv_eq : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    rw [hinv_eq] at hθ
    obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hθ
    have hc_gt : (n : ℝ)⁻¹ < (c : ℝ) := (ENNReal.ofReal_lt_coe_iff hinv_pos.le).1 hc1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc_gt)
    have hτ_lt_c : (n : ℝ)⁻¹ + 1 / ((k : ℝ) + 1) < (c : ℝ) := by linarith
    have hc_pos : 0 < (c : ℝ) := hinv_pos.trans hc_gt
    have hτ_lt_exp : ENNReal.ofReal ((n : ℝ)⁻¹ + 1 / ((k : ℝ) + 1)) < simultaneousExponent θ :=
      calc ENNReal.ofReal ((n : ℝ)⁻¹ + 1 / ((k : ℝ) + 1))
          < ENNReal.ofReal (c : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hc_pos).2 hτ_lt_c
        _ = (c : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ < simultaneousExponent θ := hc2
    exact mem_iUnion.2 ⟨k, mem_psiApproximableSet_rpow_neg_iff.2
      (infinite_simultaneousApproximationDenominators_of_lt_simultaneousExponent hτ_lt_exp)⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro k
  refine volume_psiApproximableSet_rpow_neg_eq_zero ?_
  have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- For Lebesgue almost every $\theta \in \mathbb{R}^\iota$ ($|\iota| \ge 1$), the simultaneous
Diophantine exponent equals $|\iota|^{-1}$. -/
theorem ae_simultaneousExponent_eq_inv_card [Nonempty ι] :
    ∀ᵐ θ : ι → ℝ, simultaneousExponent θ = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  have hle : ∀ᵐ θ : ι → ℝ, simultaneousExponent θ ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [ae_iff]
    convert volume_gt_inv_card_simultaneousExponent_eq_zero (ι := ι) using 2
    ext θ; simp only [mem_ofPred_eq, not_le]
  filter_upwards [hle] with θ hθ
  exact le_antisymm hθ (inv_card_le_simultaneousExponent θ)

end KhintchineGroshev

end TauCeti
