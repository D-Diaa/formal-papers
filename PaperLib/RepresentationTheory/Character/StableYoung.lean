module

public import PaperLib.RepresentationTheory.Character.MatrixCoefficient

import Mathlib.Algebra.Order.Chebyshev

/-!
# Young's Inequality and Stability on Finite Groups

Uniform finset and coset probability measures, the finite-group counting $\ell^2$ norm, Young's
$\ell^2$ convolution inequality, quantitative stability of Young's inequality (general symmetric
coset stability and subgroup stability for symmetrized self-convolutions $\sigma^\circ \star \sigma$
and power-of-two symmetrized convolution powers), and sharpness counterexamples to unrepaired
formulations.

## Main declarations

- `TauCeti.uniformFinsetProb`, `TauCeti.uniformCosetProb`, `TauCeti.groupL2Norm`: uniform subset
  and coset probability measures and the finite-group $\ell^2$ norm.
- `TauCeti.groupL2Norm_groupConv_le_right`, `TauCeti.groupL2Norm_groupConv_le_left`: Young's
  $\ell^2$ convolution inequalities.
- `TauCeti.young_stability_coset`, `TauCeti.groupConv_groupOpp_self_coset_le_half`,
  `TauCeti.young_stability_subgroup`, `TauCeti.young_stability_subgroup_symGroupConvPow`:
  quantitative stability of Young's inequality (coset and repaired self-convolution subgroup forms).
- `TauCeti.groupL2Norm_sq_le_groupL2Norm_groupConv_self`,
  `TauCeti.counterexample_young_stability_sq_norm`,
  `TauCeti.counterexample_young_stability_nonselfconv`: sharpness counterexamples to unrepaired
  stability statements.
-/

public section

open scoped BigOperators Pointwise

namespace TauCeti

/-! ### 1. Uniform Finset/Coset Measures and the Counting $\ell^2$ Norm -/

section UniformMeasuresAndL2Norm

/-- Uniform probability measure $\mu_S(x) = |S|^{-1} \mathbf{1}_{x \in S}$ on a finset $S$. -/
noncomputable def uniformFinsetProb {G : Type*} (S : Finset G) : G → ℝ :=
  Set.indicator (S : Set G) fun _ ↦ (S.card : ℝ)⁻¹

/-- Unfolding formula for `TauCeti.uniformFinsetProb`. -/
theorem uniformFinsetProb_def {G : Type*} (S : Finset G) :
    uniformFinsetProb S = Set.indicator (S : Set G) fun _ ↦ (S.card : ℝ)⁻¹ := (rfl)

@[simp, grind =] theorem uniformFinsetProb_apply {G : Type*} (S : Finset G) (x : G) :
    uniformFinsetProb S x = Set.indicator (S : Set G) (fun _ ↦ (S.card : ℝ)⁻¹) x := (rfl)

/-- Uniform probability measure $\mu_{w H}(x) = |H|^{-1} \mathbf{1}_{x \in w H}$ on a left coset. -/
noncomputable def uniformCosetProb {G : Type*} [Group G] (H : Subgroup G) (w : G) : G → ℝ :=
  Set.indicator (w • (H : Set G)) fun _ ↦ (Nat.card H : ℝ)⁻¹

/-- Unfolding formula for `TauCeti.uniformCosetProb`. -/
theorem uniformCosetProb_def {G : Type*} [Group G] (H : Subgroup G) (w : G) :
    uniformCosetProb H w = Set.indicator (w • (H : Set G)) fun _ ↦ (Nat.card H : ℝ)⁻¹ := (rfl)

@[simp, grind =] theorem uniformCosetProb_apply {G : Type*} [Group G] (H : Subgroup G) (w x : G) :
    uniformCosetProb H w x =
      Set.indicator (w • (H : Set G)) (fun _ ↦ (Nat.card H : ℝ)⁻¹) x := (rfl)

private lemma mem_smul_subgroup_iff {G : Type*} [Group G] (H : Subgroup G) (w x : G) :
    x ∈ w • (H : Set G) ↔ w⁻¹ * x ∈ (H : Set G) := by
  simp only [Set.mem_smul_set, SetLike.mem_coe]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun hx ↦ ⟨w⁻¹ * x, hx, mul_inv_cancel_left w x⟩⟩

private lemma smul_subgroup_eq_self {G : Type*} [Group G] {H : Subgroup G} {w : G} (hw : w ∈ H) :
    w • (H : Set G) = (H : Set G) := by
  ext x; rw [mem_smul_subgroup_iff]
  exact ⟨fun hx ↦ by simpa using H.mul_mem hw hx, fun hx ↦ H.mul_mem (H.inv_mem hw) hx⟩

@[simp, grind =] theorem uniformCosetProb_one {G : Type*} [Group G] (H : Subgroup G) :
    uniformCosetProb H 1 = uniformSubgroupProb H := by
  funext x; simp [uniformCosetProb_apply, uniformSubgroupProb_apply]

/-- For $w \in H$, the left-coset uniform measure $\mu_{w H}$ equals $\mu_H$. -/
theorem uniformCosetProb_of_mem {G : Type*} [Group G] {H : Subgroup G} {w : G} (hw : w ∈ H) :
    uniformCosetProb H w = uniformSubgroupProb H := by
  funext x; rw [uniformCosetProb_apply, uniformSubgroupProb_apply, smul_subgroup_eq_self hw]

/-- `TauCeti.uniformFinsetProb S` is a probability distribution whenever $S$ is nonempty. -/
theorem isProbDist_uniformFinsetProb {G : Type*} [Fintype G] {S : Finset G} (hS : S.Nonempty) :
    ProbabilityTheory.IsProbDist (uniformFinsetProb S) := by
  classical
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  refine ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hpos.le) x, ?_⟩
  simp [uniformFinsetProb_apply, Set.indicator_apply, hpos.ne']

/-- `TauCeti.uniformCosetProb H w` is a probability distribution on a finite group. -/
theorem isProbDist_uniformCosetProb {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (w : G) :
    ProbabilityTheory.IsProbDist (uniformCosetProb H w) := by
  classical
  have heq : uniformCosetProb H w = uniformSubgroupProb H ∘ Equiv.mulLeft w⁻¹ := by
    funext x; simp [uniformCosetProb_apply, uniformSubgroupProb_apply, Set.indicator_apply,
      mem_smul_subgroup_iff]
  rw [heq]; exact (isProbDist_uniformSubgroupProb H).comp_equiv (Equiv.mulLeft w⁻¹)

/-- The counting $\ell^2$ norm $\|f\| = (\sum_{x \in G} f(x)^2)^{1/2}$ on a finite type $G$. -/
noncomputable def groupL2Norm {G : Type*} [Fintype G] (f : G → ℝ) : ℝ :=
  Real.sqrt (∑ x : G, f x ^ 2)

/-- Unfolding formula for `TauCeti.groupL2Norm`. -/
theorem groupL2Norm_def {G : Type*} [Fintype G] (f : G → ℝ) :
    groupL2Norm f = Real.sqrt (∑ x : G, f x ^ 2) := (rfl)

/-- Nonnegativity of `TauCeti.groupL2Norm`. -/
theorem groupL2Norm_nonneg {G : Type*} [Fintype G] (f : G → ℝ) : 0 ≤ groupL2Norm f :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem groupL2Norm_sq {G : Type*} [Fintype G] (f : G → ℝ) :
    groupL2Norm f ^ 2 = ∑ x : G, f x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem groupL2Norm_zero {G : Type*} [Fintype G] :
    groupL2Norm (0 : G → ℝ) = 0 := by simp [groupL2Norm_def]

@[simp, grind =] theorem groupL2Norm_neg {G : Type*} [Fintype G] (f : G → ℝ) :
    groupL2Norm (-f) = groupL2Norm f := by simp [groupL2Norm_def]

/-- Positive homogeneity: $\|c \cdot f\| = |c|\,\|f\|$. -/
theorem groupL2Norm_smul {G : Type*} [Fintype G] (c : ℝ) (f : G → ℝ) :
    groupL2Norm (c • f) = |c| * groupL2Norm f := by
  rw [groupL2Norm_def, groupL2Norm_def, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c),
    Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_pow]

@[simp, grind =] theorem groupL2Norm_groupOpp {G : Type*} [Group G] [Fintype G] (f : G → ℝ) :
    groupL2Norm (groupOpp f) = groupL2Norm f := by
  rw [groupL2Norm_def, groupL2Norm_def]; congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ by simp [groupOpp_apply]

/-- Triangle inequality for `TauCeti.groupL2Norm`: $\|f + g\| \le \|f\| + \|g\|$. -/
theorem groupL2Norm_add_le {G : Type*} [Fintype G] (f g : G → ℝ) :
    groupL2Norm (f + g) ≤ groupL2Norm f + groupL2Norm g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hprod : ∑ x : G, f x * g x ≤ groupL2Norm f * groupL2Norm g := by
    nlinarith [groupL2Norm_sq f, groupL2Norm_sq g,
      mul_nonneg (groupL2Norm_nonneg f) (groupL2Norm_nonneg g), sq_nonneg (∑ x : G, f x * g x)]
  have hexp : groupL2Norm (f + g) ^ 2 =
      groupL2Norm f ^ 2 + groupL2Norm g ^ 2 + 2 * ∑ x : G, f x * g x := by
    rw [groupL2Norm_sq, groupL2Norm_sq, groupL2Norm_sq]
    simp_rw [Pi.add_apply, add_sq', Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  nlinarith [groupL2Norm_nonneg (f + g), groupL2Norm_nonneg f, groupL2Norm_nonneg g]

/-- Reverse triangle inequality: $|\|f\| - \|g\|| \le \|f - g\|$. -/
theorem abs_groupL2Norm_sub_le {G : Type*} [Fintype G] (f g : G → ℝ) :
    |groupL2Norm f - groupL2Norm g| ≤ groupL2Norm (f - g) := by
  have h1 : groupL2Norm f ≤ groupL2Norm (f - g) + groupL2Norm g := by
    simpa [sub_add_cancel] using groupL2Norm_add_le (f - g) g
  have h2 : groupL2Norm g ≤ groupL2Norm (g - f) + groupL2Norm f := by
    simpa [sub_add_cancel] using groupL2Norm_add_le (g - f) f
  have hsym : groupL2Norm (g - f) = groupL2Norm (f - g) := by
    rw [← groupL2Norm_neg (f - g), neg_sub]
  rw [abs_le]; constructor <;> linarith

/-- Polarization identity for squared $\ell^2$ distance. -/
theorem groupL2Norm_sub_sq {G : Type*} [Fintype G] (f g : G → ℝ) :
    groupL2Norm (f - g) ^ 2 =
      groupL2Norm f ^ 2 + groupL2Norm g ^ 2 - 2 * ∑ x : G, f x * g x := by
  rw [groupL2Norm_sq, groupL2Norm_sq, groupL2Norm_sq]
  simp_rw [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Every probability distribution on a finite type has strictly positive $\ell^2$ norm. -/
theorem groupL2Norm_pos_of_isProbDist {G : Type*} [Fintype G] {μ : G → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) : 0 < groupL2Norm μ := by
  obtain ⟨x, hx⟩ := hμ.exists_pos
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hx)
    (Finset.single_le_sum (fun y _ ↦ sq_nonneg (μ y)) (Finset.mem_univ x)))

/-- Squared $\ell^2$ norm of `TauCeti.uniformFinsetProb S` equals $|S|^{-1}$ for nonempty $S$. -/
theorem groupL2Norm_uniformFinsetProb_sq {G : Type*} [Fintype G] {S : Finset G} (hS : S.Nonempty) :
    groupL2Norm (uniformFinsetProb S) ^ 2 = (S.card : ℝ)⁻¹ := by
  classical
  have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [groupL2Norm_sq]
  simp only [uniformFinsetProb_apply, Set.indicator_apply, Finset.mem_coe, apply_ite (· ^ 2),
    zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rw [show (Finset.univ.filter fun x : G ↦ x ∈ S) = S by ext x; simp]; field_simp [hne]

/-- Squared $\ell^2$ norm of `TauCeti.uniformSubgroupProb H` equals $|H|^{-1}$. -/
theorem groupL2Norm_uniformSubgroupProb_sq {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    groupL2Norm (uniformSubgroupProb H) ^ 2 = (Nat.card H : ℝ)⁻¹ := by
  classical
  have hne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcard : (Finset.univ.filter fun x : G ↦ x ∈ H).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  rw [groupL2Norm_sq]
  simp only [uniformSubgroupProb_apply, Set.indicator_apply, SetLike.mem_coe, apply_ite (· ^ 2),
    zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp [hne]

/-- Squared $\ell^2$ norm of `TauCeti.uniformCosetProb H w` equals $|H|^{-1}$. -/
theorem groupL2Norm_uniformCosetProb_sq {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (w : G) : groupL2Norm (uniformCosetProb H w) ^ 2 = (Nat.card H : ℝ)⁻¹ := by
  classical
  rw [← groupL2Norm_uniformSubgroupProb_sq H, groupL2Norm_sq, groupL2Norm_sq]
  refine Fintype.sum_equiv (Equiv.mulLeft w⁻¹) _ _ fun x ↦ ?_
  simp [uniformCosetProb_apply, uniformSubgroupProb_apply, Set.indicator_apply,
    mem_smul_subgroup_iff]

end UniformMeasuresAndL2Norm

/-! ### 2. Young's Inequality on Finite Groups -/

section YoungInequality
variable {G : Type*} [Group G] [Fintype G]

/-- **Young's inequality (right factor)**: $\|\mu \star g\| \le \|g\|$ for any probability
distribution $\mu$ and real-valued function $g$ on $G$. -/
theorem groupL2Norm_groupConv_le_right {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    (g : G → ℝ) : groupL2Norm (groupConv μ g) ≤ groupL2Norm g := by
  have hpt : ∀ x : G, groupConv μ g x ^ 2 ≤ ∑ y : G, μ y * g (y⁻¹ * x) ^ 2 := fun x ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : G ↦ Real.sqrt (μ y)) (fun y : G ↦ Real.sqrt (μ y) * g (y⁻¹ * x))
    have h1 : ∑ y : G, Real.sqrt (μ y) * (Real.sqrt (μ y) * g (y⁻¹ * x)) = groupConv μ g x := by
      rw [groupConv_apply]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hμ.nonneg y)]
    have h2 : ∑ y : G, Real.sqrt (μ y) ^ 2 = 1 := by
      simpa [Real.sq_sqrt (hμ.nonneg _)] using hμ.sum_eq_one
    have h3 : ∑ y : G, (Real.sqrt (μ y) * g (y⁻¹ * x)) ^ 2 = ∑ y : G, μ y * g (y⁻¹ * x) ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hμ.nonneg y)]
    rwa [h1, h2, h3, one_mul] at hcs
  have hsq : groupL2Norm (groupConv μ g) ^ 2 ≤ groupL2Norm g ^ 2 := by
    rw [groupL2Norm_sq, groupL2Norm_sq]
    calc
      ∑ x : G, groupConv μ g x ^ 2 ≤ ∑ x : G, ∑ y : G, μ y * g (y⁻¹ * x) ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ hpt x
      _ = ∑ y : G, μ y * ∑ x : G, g (y⁻¹ * x) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y : G, μ y * ∑ z : G, g z ^ 2 := Finset.sum_congr rfl fun y _ ↦ by
        congr 1; exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun _ ↦ rfl
      _ = ∑ z : G, g z ^ 2 := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  nlinarith [groupL2Norm_nonneg (groupConv μ g), groupL2Norm_nonneg g]

/-- **Young's inequality (left factor)**: $\|f \star \nu\| \le \|f\|$ for any real-valued function
$f$ and probability distribution $\nu$ on $G$. -/
theorem groupL2Norm_groupConv_le_left (f : G → ℝ) {ν : G → ℝ}
    (hν : ProbabilityTheory.IsProbDist ν) : groupL2Norm (groupConv f ν) ≤ groupL2Norm f := by
  have h := groupL2Norm_groupConv_le_right (isProbDist_groupOpp hν) (groupOpp f)
  rwa [← groupOpp_groupConv f ν, groupL2Norm_groupOpp, groupL2Norm_groupOpp] at h

end YoungInequality

/-! ### 3. Quantitative Stability of Young's Inequality -/

section YoungStability
variable {G : Type*} [Group G] [Fintype G]

private lemma groupConv_self_le_groupL2Norm_sq (μ : G → ℝ) (x : G) :
    groupConv μ μ x ≤ groupL2Norm μ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ μ (fun y : G ↦ μ (y⁻¹ * x))
  have heq : ∑ y : G, μ (y⁻¹ * x) ^ 2 = ∑ y : G, μ y ^ 2 :=
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun _ ↦ rfl
  rw [heq, ← groupL2Norm_sq, ← sq] at hcs; rw [groupConv_apply]
  nlinarith [sq_nonneg (groupL2Norm μ ^ 2)]

private lemma exists_symmetric_finset_approx {μ : G → ℝ} (hμ : IsSymmetricProb μ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 128)
    (hnear : (1 - ε) * groupL2Norm μ ≤ groupL2Norm (groupConv μ μ)) :
    ∃ S : Finset G, S.Nonempty ∧ (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
      groupL2Norm (μ - uniformFinsetProb S) ≤
        Real.sqrt (5 * Real.sqrt (2 * ε)) * groupL2Norm μ := by
  classical
  set M := groupL2Norm μ
  have hMpos : 0 < M := groupL2Norm_pos_of_isProbDist hμ.isProbDist
  have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
  set η := Real.sqrt (2 * ε)
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hηsq : η ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have hηle : η ≤ 1 / 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hconv_prob := isProbDist_groupConv hμ.isProbDist hμ.isProbDist
  let A : Finset G := Finset.univ.filter fun x : G ↦ (1 - η) * M ^ 2 ≤ groupConv μ μ x
  have hA_mass : 1 - η ≤ ∑ x ∈ A, groupConv μ μ x := by
    set δ := ∑ x ∈ Aᶜ, groupConv μ μ x
    have hsum_split : ∑ x ∈ A, groupConv μ μ x + δ = 1 := by
      simpa [δ, Finset.sum_add_sum_compl] using hconv_prob.sum_eq_one
    have hsq_lb : (1 - 2 * ε) * M ^ 2 ≤ ∑ x : G, groupConv μ μ x ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith) hMpos.le) hnear 2
      rw [groupL2Norm_sq] at h1; nlinarith [sq_nonneg (ε * M)]
    have hsq_ub : ∑ x : G, groupConv μ μ x ^ 2 ≤ M ^ 2 * (1 - δ) + (1 - η) * M ^ 2 * δ := by
      rw [← Finset.sum_add_sum_compl A]
      have h1 : ∑ x ∈ A, groupConv μ μ x ^ 2 ≤ M ^ 2 * (1 - δ) := by
        rw [show 1 - δ = ∑ x ∈ A, groupConv μ μ x by linarith, Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ ↦ by
          nlinarith [groupConv_self_le_groupL2Norm_sq μ x, hconv_prob.nonneg x]
      have h2 : ∑ x ∈ Aᶜ, groupConv μ μ x ^ 2 ≤ (1 - η) * M ^ 2 * δ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x hx ↦ by
          have hlt : groupConv μ μ x < (1 - η) * M ^ 2 := by simpa [A] using hx
          nlinarith [hconv_prob.nonneg x]
      linarith
    have hηδ : η * δ ≤ η ^ 2 := by
      have h' := le_of_mul_le_mul_right
        (show (1 - 2 * ε) * M ^ 2 ≤ (1 - η * δ) * M ^ 2 by linarith) hM2pos
      linarith
    have hδle : δ ≤ η := by
      by_cases hηz : η = 0
      · have hεz : ε = 0 := by nlinarith
        have hzero : ∀ x ∈ Aᶜ, groupConv μ μ x = 0 := fun x hx ↦ by
          have hlt : groupConv μ μ x < M ^ 2 := by simpa [A, hηz] using hx
          have hsum0 : ∑ y : G, groupConv μ μ y * (M ^ 2 - groupConv μ μ y) ≤ 0 := by
            have heq : ∑ y : G, groupConv μ μ y * (M ^ 2 - groupConv μ μ y) =
                M ^ 2 * (∑ y : G, groupConv μ μ y) - ∑ y : G, groupConv μ μ y ^ 2 := by
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]; rw [mul_comm]
            rw [heq, hconv_prob.sum_eq_one, mul_one]; subst hεz; linarith
          have hterm := (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hconv_prob.nonneg y)
            (sub_nonneg.mpr (groupConv_self_le_groupL2Norm_sq μ y)))
            (Finset.mem_univ x)).trans hsum0
          nlinarith [hconv_prob.nonneg x]
        rw [show δ = 0 from Finset.sum_eq_zero hzero]; exact hη0
      · exact le_of_mul_le_mul_left (by simpa [sq] using hηδ) (lt_of_le_of_ne hη0 (Ne.symm hηz))
    linarith
  have hex_y : ∃ y₀ : G, 1 - η ≤ ∑ x ∈ A, μ (y₀⁻¹ * x) := by
    by_contra! hall
    obtain ⟨y₁, hy₁⟩ := hμ.isProbDist.exists_pos
    have hlt : ∑ y : G, μ y * ∑ x ∈ A, μ (y⁻¹ * x) < 1 - η :=
      (Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (hall y).le (hμ.isProbDist.nonneg y))
        ⟨y₁, Finset.mem_univ y₁, mul_lt_mul_of_pos_left (hall y₁) hy₁⟩).trans_eq
        (by rw [← Finset.sum_mul, hμ.isProbDist.sum_eq_one, one_mul])
    have heq : ∑ x ∈ A, groupConv μ μ x = ∑ y : G, μ y * ∑ x ∈ A, μ (y⁻¹ * x) := by
      simp_rw [groupConv_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_y
  let B : Finset G := A.image (y₀⁻¹ * ·)
  let Binv : Finset G := B.image Inv.inv
  let S : Finset G := B ∩ Binv
  have hBmass : 1 - η ≤ ∑ z ∈ B, μ z := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel h)]; exact hy₀
  have hBinvmass : 1 - η ≤ ∑ z ∈ Binv, μ z := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ inv_injective h)]; simpa [hμ.inv_eq] using hBmass
  have hSsym : ∀ x : G, x ∈ S ↔ x⁻¹ ∈ S := fun x ↦ by
    simp only [S, Binv, Finset.mem_inter, Finset.mem_image]
    exact ⟨fun ⟨hxB, u, huB, hux⟩ ↦ ⟨by simpa [← hux] using huB, x, hxB, rfl⟩,
      fun ⟨hxinvB, u, huB, hux⟩ ↦
        ⟨by simpa [← inv_injective hux] using huB, x⁻¹, hxinvB, inv_inv x⟩⟩
  have hSmass : 1 - 2 * η ≤ ∑ z ∈ S, μ z := by
    have hunion : ∑ z ∈ B ∪ Binv, μ z ≤ 1 := by
      rw [← hμ.isProbDist.sum_eq_one]; exact Finset.sum_le_univ_sum_of_nonneg hμ.isProbDist.nonneg
    linarith [Finset.sum_union_inter (s₁ := B) (s₂ := Binv) (f := μ)]
  have hSne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hSmass
    linarith
  have hSinv : (1 - η) * M ^ 2 ≤ (S.card : ℝ)⁻¹ := by
    have hAcard : (A.card : ℝ) * ((1 - η) * M ^ 2) ≤ 1 := by
      have h1 : (A.card : ℝ) * ((1 - η) * M ^ 2) ≤ ∑ x ∈ A, groupConv μ μ x := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      exact h1.trans (by
        rw [← hconv_prob.sum_eq_one]; exact Finset.sum_le_univ_sum_of_nonneg hconv_prob.nonneg)
    have hSleA : (S.card : ℝ) ≤ A.card := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (Finset.card_image_of_injective A (mul_right_injective y₀⁻¹))
    rw [← one_div, le_div_iff₀' (Nat.cast_pos.mpr hSne.card_pos)]
    exact (mul_le_mul_of_nonneg_right hSleA (by nlinarith)).trans hAcard
  have hdist_sq : groupL2Norm (μ - uniformFinsetProb S) ^ 2 ≤ 5 * η * M ^ 2 := by
    rw [groupL2Norm_sub_sq, groupL2Norm_uniformFinsetProb_sq hSne]
    have hdot : ∑ x : G, μ x * uniformFinsetProb S x = (S.card : ℝ)⁻¹ * ∑ x ∈ S, μ x := by
      simp only [uniformFinsetProb_apply, Set.indicator_apply, Finset.mem_coe, mul_ite, mul_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, mul_comm]
      rw [show (Finset.univ.filter fun x : G ↦ x ∈ S) = S by ext x; simp]
    rw [hdot]
    have hprod := mul_le_mul hSinv (show 1 - 4 * η ≤ 2 * (∑ x ∈ S, μ x) - 1 by linarith)
      (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))
    nlinarith [sq_nonneg η, hM2pos]
  refine ⟨S, hSne, hSsym, ?_⟩
  rw [← Real.sqrt_sq (groupL2Norm_nonneg _), ← Real.sqrt_sq hMpos.le,
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by simpa [mul_assoc] using hdist_sq)

omit [Fintype G] in
private lemma card_inter_shift_diff_le [DecidableEq G] (S : Finset G) (g h : G) :
    ((S ∩ S.image (g * ·)).card : ℝ) - ((S ∩ S.image ((g * h) * ·)).card : ℝ) ≤
        (S.card : ℝ) - ((S ∩ S.image (h * ·)).card : ℝ) ∧
      ((S ∩ S.image ((g * h) * ·)).card : ℝ) - ((S ∩ S.image (g * ·)).card : ℝ) ≤
        (S.card : ℝ) - ((S ∩ S.image (h * ·)).card : ℝ) := by
  have himg_comp : S.image ((g * h) * ·) = (S.image (h * ·)).image (g * ·) := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨h * a, ⟨a, ha, rfl⟩, by simpa [mul_assoc] using hx⟩,
      fun ⟨b, ⟨a, ha, hba⟩, hx⟩ ↦ ⟨a, ha, by simpa [← hba, mul_assoc] using hx⟩⟩
  have hsdiff_eq : ∀ A B : Finset G,
      (A.image (g * ·) \ B.image (g * ·)).card = (A \ B).card := fun A B ↦ by
    have heq : A.image (g * ·) \ B.image (g * ·) = (A \ B).image (g * ·) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_image]
      exact ⟨fun ⟨⟨a, ha, hax⟩, hnb⟩ ↦ ⟨a, ⟨ha, fun hb ↦ hnb ⟨a, hb, hax⟩⟩, hax⟩,
        fun ⟨a, ⟨ha, hnb⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, fun ⟨b, hb, hbx⟩ ↦ by
          have : b = a := mul_left_cancel (hbx.trans hax.symm); exact hnb (this ▸ hb)⟩⟩
    rw [heq, Finset.card_image_of_injective _ (mul_right_injective g)]
  have h1 := (Finset.card_le_card (show S ∩ S.image (g * ·) ⊆
      (S ∩ S.image ((g * h) * ·)) ∪ (S.image (g * ·) \ S.image ((g * h) * ·)) from fun x hx ↦ by
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
    by_cases h2 : x ∈ S.image ((g * h) * ·)
    · exact Or.inl ⟨hx.1, h2⟩
    · exact Or.inr ⟨hx.2, h2⟩)).trans
    (Finset.card_union_le _ _)
  have h2 := (Finset.card_le_card (show S ∩ S.image ((g * h) * ·) ⊆
      (S ∩ S.image (g * ·)) ∪ (S.image ((g * h) * ·) \ S.image (g * ·)) from fun x hx ↦ by
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
    by_cases h2 : x ∈ S.image (g * ·) <;> [exact Or.inl ⟨hx.1, h2⟩; exact Or.inr ⟨hx.2, h2⟩])).trans
    (Finset.card_union_le _ _)
  rw [himg_comp, hsdiff_eq] at h1 h2
  have hd1 := Finset.card_sdiff_add_card_inter S (S.image (h * ·))
  have hd2 := Finset.card_sdiff_add_card_inter (S.image (h * ·)) S
  rw [Finset.card_image_of_injective S (mul_right_injective h), Finset.inter_comm] at hd2
  have h1' : ((S ∩ S.image (g * ·)).card : ℝ) ≤
      ((S ∩ (S.image (h * ·)).image (g * ·)).card : ℝ) + ((S \ S.image (h * ·)).card : ℝ) := by
    exact_mod_cast h1
  have h2' : ((S ∩ (S.image (h * ·)).image (g * ·)).card : ℝ) ≤
      ((S ∩ S.image (g * ·)).card : ℝ) + ((S.image (h * ·) \ S).card : ℝ) := by exact_mod_cast h2
  have hd1' : ((S \ S.image (h * ·)).card : ℝ) + ((S ∩ S.image (h * ·)).card : ℝ) = S.card := by
    exact_mod_cast hd1
  have hd2' : ((S.image (h * ·) \ S).card : ℝ) + ((S ∩ S.image (h * ·)).card : ℝ) = S.card := by
    exact_mod_cast hd2
  rw [himg_comp]; exact ⟨by linarith, by linarith⟩

private lemma exists_normalized_coset_of_sym_inter [DecidableEq G] {S C : Finset G}
    (hSne : S.Nonempty) (hSsym : ∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) (H : Subgroup G) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 1 / 7) (y₀ : G) (hC : ∀ x : G, x ∈ C ↔ ∃ h ∈ H, h * y₀ = x)
    (hHub : (Nat.card H : ℝ) ≤ (S.card : ℝ) / (1 - 2 * α))
    (hSC : (1 - α) * (S.card : ℝ) ≤ ((S ∩ C).card : ℝ)) :
    ∃ w : G, w ^ 2 ∈ H ∧ (∀ h ∈ H, w * h * w⁻¹ ∈ H) ∧
      groupL2Norm (uniformFinsetProb S - uniformCosetProb H w) ≤
        Real.sqrt (5 * α) * groupL2Norm (uniformCosetProb H w) := by
  classical
  set s : ℝ := (S.card : ℝ)
  have hs_pos : 0 < s := Nat.cast_pos.mpr hSne.card_pos
  have hHpos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hHfin : (Finset.univ.filter fun g : G ↦ g ∈ H).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  let Cinv : Finset G := C.image Inv.inv
  have hSCinv : (1 - α) * s ≤ ((S ∩ Cinv).card : ℝ) := by
    have heq : (S ∩ Cinv).card = (S ∩ C).card :=
      Finset.card_bij (fun x _ ↦ x⁻¹)
        (fun x hx ↦ by
          simp only [Finset.mem_inter, Finset.mem_image, Cinv] at hx ⊢
          obtain ⟨hxS, u, huC, hux⟩ := hx; exact ⟨(hSsym x).mp hxS, by simpa [← hux] using huC⟩)
        (fun _ _ _ _ eq ↦ inv_injective eq)
        (fun y hy ↦ by
          simp only [Finset.mem_inter, Finset.mem_image, Cinv] at hy ⊢
          exact ⟨y⁻¹, ⟨(hSsym y).mp hy.1, y, hy.2, rfl⟩, inv_inv y⟩)
    rw [heq]; exact hSC
  have hCCinv : (Nat.card H : ℝ) / 2 < ((C ∩ Cinv).card : ℝ) := by
    have h1 : (S ∩ C).card + (S ∩ Cinv).card ≤ S.card + (C ∩ Cinv).card := by
      have hc1 := Finset.card_le_card
        (show (S ∩ C) ∪ (S ∩ Cinv) ⊆ S from
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hc2 := Finset.card_le_card (show (S ∩ C) ∩ (S ∩ Cinv) ⊆ C ∩ Cinv from fun x hx ↦ by
        simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2.2⟩)
      have := Finset.card_union_add_card_inter (S ∩ C) (S ∩ Cinv); omega
    have h1' : ((S ∩ C).card : ℝ) + ((S ∩ Cinv).card : ℝ) ≤ s + ((C ∩ Cinv).card : ℝ) := by
      simpa [s] using (Nat.cast_le (α := ℝ)).mpr h1
    have hsge : (1 - 2 * α) * (Nat.card H : ℝ) ≤ s := by
      rwa [le_div_iff₀ (by linarith : 0 < 1 - 2 * α), mul_comm] at hHub
    nlinarith
  obtain ⟨w, hw⟩ : (C ∩ Cinv).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; rw [he, Finset.card_empty, Nat.cast_zero] at hCCinv
    linarith
  simp only [Finset.mem_inter, Finset.mem_image, Cinv] at hw
  obtain ⟨hwC, u, huC, hwu⟩ := hw
  obtain ⟨h₁, hh₁, hw1⟩ := (hC w).mp hwC
  obtain ⟨h₂, hh₂, hu2⟩ := (hC u).mp huC
  have hC_eq_Hw : ∀ x : G, x ∈ C ↔ x * w⁻¹ ∈ H := fun x ↦ by
    rw [hC]; refine ⟨fun ⟨h, hh, hx⟩ ↦ ?_, fun hx ↦ ⟨x * w⁻¹ * h₁, H.mul_mem hx hh₁, by
      rw [← hw1]; group⟩⟩
    rw [← hx, ← hw1]; simpa [mul_assoc] using H.mul_mem hh (H.inv_mem hh₁)
  have hCinv_eq_wH : ∀ x : G, x ∈ Cinv ↔ w⁻¹ * x ∈ H := fun x ↦ by
    simp only [Finset.mem_image, Cinv, hC]
    have hw_y0 : y₀⁻¹ * h₂⁻¹ = w := by rw [← hwu, ← hu2, mul_inv_rev]
    refine ⟨fun ⟨v, ⟨h, hh, hv⟩, hxv⟩ ↦ ?_, fun hx ↦ ⟨x⁻¹, ⟨(w⁻¹ * x)⁻¹ * h₂,
      H.mul_mem (H.inv_mem hx) hh₂, ?_⟩, inv_inv x⟩⟩
    · rw [← hxv, ← hv, mul_inv_rev, ← hw_y0]; simpa [mul_assoc] using H.mul_mem hh₂ (H.inv_mem hh)
    · rw [show (w⁻¹ * x)⁻¹ * h₂ * y₀ = x⁻¹ * (w * (h₂ * y₀)) by group, hu2, ← hwu,
        inv_mul_cancel, mul_one]
  have hw_sq : w ^ 2 ∈ H := by
    have hmem : w⁻¹ ∈ Cinv := Finset.mem_image.mpr ⟨w, hwC, rfl⟩
    rw [show w ^ 2 = (w⁻¹ * w⁻¹)⁻¹ by rw [sq, mul_inv_rev, inv_inv]]
    exact H.inv_mem ((hCinv_eq_wH w⁻¹).mp hmem)
  have hnorm : ∀ h ∈ H, w * h * w⁻¹ ∈ H := by
    let Hconj : Subgroup G :=
      { carrier := {x : G | w⁻¹ * x * w ∈ H}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          simpa [show w⁻¹ * (a * b) * w = (w⁻¹ * a * w) * (w⁻¹ * b * w) by group] using
            H.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          simpa [show w⁻¹ * a⁻¹ * w = (w⁻¹ * a * w)⁻¹ by group] using H.inv_mem ha }
    let K : Subgroup G := H ⊓ Hconj
    have hKcard : (C ∩ Cinv).card ≤ Nat.card K := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card_of_injOn (· * w⁻¹) (fun x hx ↦ ?_)
        (fun _ _ _ _ eq ↦ mul_right_cancel eq)
      have hx' : x ∈ C ∧ x ∈ Cinv := Finset.mem_inter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hC_eq_Hw x).mp hx'.1, ?_⟩
      change w⁻¹ * (x * w⁻¹) * w ∈ H
      simpa [mul_assoc] using (hCinv_eq_wH x).mp hx'.2
    have hKgt : Nat.card H < 2 * Nat.card K := by
      have : ((C ∩ Cinv).card : ℝ) ≤ Nat.card K := Nat.cast_le.mpr hKcard
      exact_mod_cast (show (Nat.card H : ℝ) < 2 * (Nat.card K : ℝ) by linarith)
    obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le (inf_le_left : K ≤ H)
    have hq1 : q = 1 := by
      have : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
      have : 0 < Nat.card K := Nat.card_pos; nlinarith
    have hHeqK : H ≤ K := by
      have hsub : Finset.univ.filter (· ∈ K) ⊆ Finset.univ.filter (· ∈ H) := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1
      have hc : (Finset.univ.filter (· ∈ K)).card = (Finset.univ.filter (· ∈ H)).card := by
        rw [hHfin, hq, hq1, mul_one, Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
      have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
      intro x hx
      exact (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).2
    intro h hh
    rw [show w * h * w⁻¹ = w ^ 2 * (w⁻¹ * h * w) * (w ^ 2)⁻¹ by rw [sq]; group]
    exact H.mul_mem (H.mul_mem hw_sq (hHeqK hh).2) (H.inv_mem hw_sq)
  have hC_eq_wH : ∀ x : G, x ∈ C ↔ x ∈ w • (H : Set G) := fun x ↦ by
    rw [hC_eq_Hw x, mem_smul_subgroup_iff]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [show w⁻¹ * x = (w ^ 2)⁻¹ * (w * (x * w⁻¹) * w⁻¹) * w ^ 2 by rw [sq]; group]
      exact H.mul_mem (H.mul_mem (H.inv_mem hw_sq) (hnorm _ hx)) hw_sq
    · simpa [mul_assoc] using hnorm _ hx
  have hdist : groupL2Norm (uniformFinsetProb S - uniformCosetProb H w) ^ 2 ≤
      5 * α * groupL2Norm (uniformCosetProb H w) ^ 2 := by
    rw [groupL2Norm_sub_sq, groupL2Norm_uniformFinsetProb_sq hSne,
      groupL2Norm_uniformCosetProb_sq H w]
    have hdot : ∑ x : G, uniformFinsetProb S x * uniformCosetProb H w x =
        ((S ∩ C).card : ℝ) * (s⁻¹ * (Nat.card H : ℝ)⁻¹) := by
      have hfilt : (Finset.univ.filter fun x : G ↦ x ∈ S ∧ x ∈ w • (H : Set G)) = S ∩ C := by
        ext x; simp [hC_eq_wH]
      rw [← hfilt, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [uniformFinsetProb_apply, uniformCosetProb_apply, Set.indicator_apply,
        Finset.mem_coe]
      by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ w • (H : Set G) <;> simp [h1, h2, s]
    rw [hdot]
    have hnum : s + (Nat.card H : ℝ) - 2 * ((S ∩ C).card : ℝ) ≤ 5 * α * s := by
      have h2 : s / (1 - 2 * α) - s ≤ 3 * α * s := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1 - 2 * α)]
        have hsq' : (3 : ℝ) * α * (1 - 2 * α) * s ≥ 2 * α * s := by
          nlinarith [mul_nonneg (mul_nonneg hα0 (show 0 ≤ 1 - 6 * α by linarith)) hs_pos.le]
        linarith
      linarith
    have hrew : s⁻¹ + (Nat.card H : ℝ)⁻¹ - 2 * (((S ∩ C).card : ℝ) * (s⁻¹ * (Nat.card H : ℝ)⁻¹)) =
        (s + (Nat.card H : ℝ) - 2 * ((S ∩ C).card : ℝ)) * (s⁻¹ * (Nat.card H : ℝ)⁻¹) := by
      field_simp [hs_pos.ne', hHpos.ne']; ring
    rw [hrew]
    calc
      (s + (Nat.card H : ℝ) - 2 * ((S ∩ C).card : ℝ)) * (s⁻¹ * (Nat.card H : ℝ)⁻¹)
          ≤ (5 * α * s) * (s⁻¹ * (Nat.card H : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 5 * α * (Nat.card H : ℝ)⁻¹ := by field_simp [hs_pos.ne']
  refine ⟨w, hw_sq, hnorm, ?_⟩
  have h1 := Real.sqrt_le_sqrt hdist
  rwa [Real.sqrt_sq (groupL2Norm_nonneg _), Real.sqrt_mul (by nlinarith : 0 ≤ 5 * α),
    Real.sqrt_sq (groupL2Norm_nonneg _)] at h1

private lemma exists_large_inter_subgroup [DecidableEq G] {S : Finset G} (hSne : S.Nonempty)
    (hSsym : ∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < 1 / 49)
    (henergy : (1 - δ) * (S.card : ℝ)⁻¹ ≤
      groupL2Norm (groupConv (uniformFinsetProb S) (uniformFinsetProb S)) ^ 2) :
    ∃ (H : Subgroup G) (y₀ : G) (C : Finset G),
      (∀ x : G, x ∈ C ↔ ∃ h ∈ H, h * y₀ = x) ∧
      (Nat.card H : ℝ) ≤ (S.card : ℝ) / (1 - 2 * Real.sqrt δ) ∧
      (1 - Real.sqrt δ) * (S.card : ℝ) ≤ ((S ∩ C).card : ℝ) := by
  classical
  set s : ℝ := (S.card : ℝ)
  have hs_pos : 0 < s := Nat.cast_pos.mpr hSne.card_pos
  set α := Real.sqrt δ
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hαsq : α ^ 2 = δ := Real.sq_sqrt hδ0
  have hαlt : α < 1 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  let N : G → ℝ := fun g ↦ ((S ∩ S.image (g * ·)).card : ℝ)
  have hN_nonneg : ∀ g : G, 0 ≤ N g := fun g ↦ Nat.cast_nonneg _
  have hN_le : ∀ g : G, N g ≤ s := fun g ↦
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hN_inv : ∀ g : G, N g⁻¹ = N g := fun g ↦ by
    have hcard : (S ∩ S.image (g⁻¹ * ·)).card = (S ∩ S.image (g * ·)).card :=
      Finset.card_bij (fun x _ ↦ g * x)
        (fun x hx ↦ by
          simp only [Finset.mem_inter, Finset.mem_image] at hx ⊢
          obtain ⟨hxS, u, huS, hux⟩ := hx
          exact ⟨by simpa [← hux, mul_inv_cancel_left] using huS, x, hxS, rfl⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun y hy ↦ by
          simp only [Finset.mem_inter, Finset.mem_image] at hy ⊢
          obtain ⟨hyS, u, huS, huy⟩ := hy; exact ⟨u, ⟨huS, y, hyS, by simp [← huy]⟩, huy⟩)
    simp only [N]; rw [hcard]
  have hconv_eq : ∀ g : G, groupConv (uniformFinsetProb S) (uniformFinsetProb S) g =
      s⁻¹ ^ 2 * N g := fun g ↦ by
    have hfilt : (Finset.univ.filter fun y : G ↦ y ∈ S ∧ y⁻¹ * g ∈ S).card =
        (S ∩ S.image (g * ·)).card :=
      Finset.card_bij (fun y _ ↦ y)
        (fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
            Finset.mem_image] at hy ⊢
          exact ⟨hy.1, g⁻¹ * y, by simpa using (hSsym (y⁻¹ * g)).mp hy.2, mul_inv_cancel_left g y⟩)
        (fun _ _ _ _ h ↦ h)
        (fun z hz ↦ by
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hz ⊢
          obtain ⟨hzS, u, huS, rfl⟩ := hz
          exact ⟨g * u, ⟨hzS, by simpa using (hSsym u).mp huS⟩, rfl⟩)
    rw [groupConv_apply, mul_comm, show N g * s⁻¹ ^ 2 =
        ∑ _y ∈ Finset.univ.filter (fun y : G ↦ y ∈ S ∧ y⁻¹ * g ∈ S), s⁻¹ ^ 2 by
      rw [Finset.sum_const, nsmul_eq_mul, hfilt], Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [uniformFinsetProb_apply, Set.indicator_apply, Finset.mem_coe]
    by_cases h1 : y ∈ S <;> by_cases h2 : y⁻¹ * g ∈ S <;> simp [h1, h2, s, sq]
  have hsumN : ∑ g : G, N g = s ^ 2 := by
    have h1 := (isProbDist_groupConv (isProbDist_uniformFinsetProb hSne)
      (isProbDist_uniformFinsetProb hSne)).sum_eq_one
    simp_rw [hconv_eq, ← Finset.mul_sum, inv_pow] at h1
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hs_pos.ne'))
      (by rw [h1, inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne')])
  have hsumN2 : (1 - δ) * s ^ 3 ≤ ∑ g : G, N g ^ 2 := by
    rw [groupL2Norm_sq] at henergy; simp_rw [hconv_eq, mul_pow, ← Finset.mul_sum] at henergy
    have hmul := mul_le_mul_of_nonneg_left henergy (pow_pos hs_pos 4).le
    have h1 : s ^ 4 * ((1 - δ) * s⁻¹) = (1 - δ) * s ^ 3 := by field_simp [hs_pos.ne']
    have h2 : s ^ 4 * ((s⁻¹ ^ 2) ^ 2 * ∑ g : G, N g ^ 2) = ∑ g : G, N g ^ 2 := by
      field_simp [hs_pos.ne']
    linarith
  let U : Finset G := Finset.univ.filter fun h : G ↦ (1 - α) * s ≤ N h
  have hUc_sum : ∑ h ∈ Uᶜ, N h ≤ α * s ^ 2 := by
    have htot : ∑ h : G, N h * (s - N h) ≤ α ^ 2 * s ^ 3 := by
      have heq : ∑ h : G, N h * (s - N h) = s * ∑ h : G, N h - ∑ h : G, N h ^ 2 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]; ring
      rw [heq, hsumN, hαsq]; ring_nf at hsumN2 ⊢; linarith
    by_cases hαz : α = 0
    · have hzero : ∀ h ∈ Uᶜ, N h = 0 := fun h hh ↦ by
        have hlt : N h < s := by simpa [U, hαz] using hh
        have hterm := (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hN_nonneg y)
          (sub_nonneg.mpr (hN_le y))) (Finset.mem_univ h)).trans (by simpa [hαz] using htot)
        nlinarith [hN_nonneg h]
      rw [Finset.sum_eq_zero hzero, hαz]; simp
    · have h1 : α * s * ∑ h ∈ Uᶜ, N h ≤ ∑ h ∈ Uᶜ, N h * (s - N h) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun h hh ↦ by
          have hlt : N h < (1 - α) * s := by simpa [U] using hh
          nlinarith [hN_nonneg h]
      have h2 := Finset.sum_le_univ_sum_of_nonneg (s := Uᶜ) fun y ↦
        mul_nonneg (hN_nonneg y) (sub_nonneg.mpr (hN_le y))
      exact le_of_mul_le_mul_left (by linarith) (mul_pos (lt_of_le_of_ne hα0 (Ne.symm hαz)) hs_pos)
  have hU_sum : (1 - α) * s ^ 2 ≤ ∑ h ∈ U, N h := by linarith [Finset.sum_add_sum_compl U N]
  have hU_card : (1 - α) * s ≤ (U.card : ℝ) := by
    have h1 : ∑ h ∈ U, N h ≤ (U.card : ℝ) * s := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun h _ ↦ hN_le h
    nlinarith
  have hgap : ∀ g : G, (1 - 2 * α) * s ≤ N g ∨ N g ≤ 3 * α * s := fun g ↦ by
    by_cases hbig : (1 - 2 * α) * s ≤ N g
    · exact Or.inl hbig
    · right; push Not at hbig
      by_cases hsm : N g ≤ α * s
      · nlinarith
      · push Not at hsm
        have hsub : U.image (g * ·) ⊆ Uᶜ := fun x hx ↦ by
          obtain ⟨h, hhU, rfl⟩ := Finset.mem_image.mp hx
          have hNh : (1 - α) * s ≤ N h := (Finset.mem_filter.mp hhU).2
          have hd := (card_inter_shift_diff_le S g h).2
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, U]
          change N (g * h) < (1 - α) * s; linarith
        have hsum_img : (U.card : ℝ) * (N g - α * s) ≤ ∑ x ∈ U.image (g * ·), N x := by
          rw [Finset.sum_image (fun _ _ _ _ eq ↦ mul_left_cancel eq), ← nsmul_eq_mul,
            ← Finset.sum_const]
          exact Finset.sum_le_sum fun h hhU ↦ by
            have hNh : (1 - α) * s ≤ N h := (Finset.mem_filter.mp hhU).2
            have hd := (card_inter_shift_diff_le S g h).1
            change N g - α * s ≤ N (g * h); linarith
        have hsum_le :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hN_nonneg x).trans hUc_sum
        have hcancel := le_of_mul_le_mul_left (show s * ((1 - α) * (N g - α * s)) ≤ s * (α * s) by
          nlinarith [mul_le_mul_of_nonneg_right hU_card (by linarith : 0 ≤ N g - α * s)]) hs_pos
        nlinarith
  let H : Subgroup G :=
    { carrier := {g : G | (1 - 2 * α) * s ≤ N g}
      one_mem' := by simp only [Set.mem_ofPred_eq, N, one_mul, Finset.image_id', Finset.inter_self]
                     change (1 - 2 * α) * s ≤ s; nlinarith
      inv_mem' := fun {g} hg ↦ by simpa [Set.mem_ofPred_eq, hN_inv] using hg
      mul_mem' := fun {g₁ g₂} h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
        have hd := (card_inter_shift_diff_le S g₁ g₂).1
        rcases hgap (g₁ * g₂) with hgood | hbad
        · exact hgood
        · exfalso; change N g₁ - N (g₁ * g₂) ≤ s - N g₂ at hd; nlinarith }
  have hHfin : (Finset.univ.filter fun g : G ↦ g ∈ H).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  have hUsubH : U ⊆ Finset.univ.filter (· ∈ H) := fun h hhU ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hhU ⊢
    change (1 - 2 * α) * s ≤ N h; nlinarith
  have hHub : (Nat.card H : ℝ) ≤ s / (1 - 2 * α) := by
    have h1 : (Nat.card H : ℝ) * ((1 - 2 * α) * s) ≤ ∑ h ∈ Finset.univ.filter (· ∈ H), N h := by
      rw [← hHfin, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun h hh ↦ (Finset.mem_filter.mp hh).2
    have h2 : ∑ h ∈ Finset.univ.filter (· ∈ H), N h ≤ s ^ 2 := by
      rw [← hsumN]; exact Finset.sum_le_univ_sum_of_nonneg hN_nonneg
    rw [le_div_iff₀ (by linarith : 0 < 1 - 2 * α)]; nlinarith
  have hdouble : ∑ y ∈ S, (((Finset.univ.filter (· ∈ H)).filter fun h : G ↦ h * y ∈ S).card : ℝ) =
      ∑ h ∈ Finset.univ.filter (· ∈ H), N h := by
    have hnat : ∑ y ∈ S, ((Finset.univ.filter (· ∈ H)).filter fun h : G ↦ h * y ∈ S).card =
        ∑ h ∈ Finset.univ.filter (· ∈ H), (S ∩ S.image (h * ·)).card := by
      simp_rw [Finset.card_filter, Finset.sum_comm (s := S)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [← Finset.card_filter]
      exact Finset.card_bij (fun y _ ↦ h * y)
        (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image] at hy ⊢
                       exact ⟨hy.2, y, hy.1, rfl⟩)
        (fun _ _ _ _ eq ↦ mul_left_cancel eq)
        (fun z hz ↦ by simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter] at hz ⊢
                       obtain ⟨hzS, y, hyS, rfl⟩ := hz; exact ⟨y, ⟨hyS, hzS⟩, rfl⟩)
    simp only [N]; exact_mod_cast hnat
  have hex_y0 : ∃ y₀ ∈ S, (1 - α) * s ≤
      (((Finset.univ.filter (· ∈ H)).filter fun h : G ↦ h * y₀ ∈ S).card : ℝ) := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty hSne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have hge := hU_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hUsubH fun _ _ _ ↦ hN_nonneg _)
    nlinarith
  obtain ⟨y₀, _, hy₀⟩ := hex_y0
  let C : Finset G := (Finset.univ.filter (· ∈ H)).image (· * y₀)
  have hC : ∀ x : G, x ∈ C ↔ ∃ h ∈ H, h * y₀ = x := fun x ↦ by
    simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSC : (1 - α) * s ≤ ((S ∩ C).card : ℝ) :=
    hy₀.trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (· * y₀)
      (fun h hh ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact Finset.mem_inter.mpr ⟨hh.2, (hC _).mpr ⟨h, hh.1, rfl⟩⟩)
      (fun _ _ _ _ eq ↦ mul_right_cancel eq)))
  exact ⟨H, y₀, C, hC, hHub, hSC⟩

private lemma exists_symmetric_coset_of_energy {S : Finset G} (hSne : S.Nonempty)
    (hSsym : ∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < 1 / 49)
    (henergy : (1 - δ) * (S.card : ℝ)⁻¹ ≤
      groupL2Norm (groupConv (uniformFinsetProb S) (uniformFinsetProb S)) ^ 2) :
    ∃ (H : Subgroup G) (w : G), w ^ 2 ∈ H ∧ (∀ h ∈ H, w * h * w⁻¹ ∈ H) ∧
      groupL2Norm (uniformFinsetProb S - uniformCosetProb H w) ≤
        Real.sqrt (5 * Real.sqrt δ) * groupL2Norm (uniformCosetProb H w) ∧
      (Nat.card H : ℝ) ≤ (S.card : ℝ) / (1 - 2 * Real.sqrt δ) := by
  classical
  obtain ⟨H, y₀, C, hC, hHub, hSC⟩ :=
    exists_large_inter_subgroup hSne hSsym hδ0 hδlt henergy
  obtain ⟨w, hw_sq, hnorm, hdist⟩ := exists_normalized_coset_of_sym_inter hSne hSsym H
    (Real.sqrt_nonneg _) ((Real.sqrt_lt' (by norm_num)).mpr (by linarith)) y₀ hC hHub hSC
  exact ⟨H, w, hw_sq, hnorm, hdist, hHub⟩

private lemma rpow_threshold_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ (1 / 2 : ℝ) ^ 100) :
    ε ≤ 1 / 128 ∧
    Real.sqrt (5 * Real.sqrt (2 * ε)) ≤ 3 * ε ^ (1 / 4 : ℝ) ∧
    8 * (4 * Real.sqrt (5 * Real.sqrt (2 * ε))) < 1 / 49 ∧
    Real.sqrt (5 * Real.sqrt (8 * (4 * Real.sqrt (5 * Real.sqrt (2 * ε))))) ≤
      10 * ε ^ (1 / 16 : ℝ) ∧
    ε ^ (1 / 16 : ℝ) ≤ 1 / 64 := by
  have h16 : ε ^ (1 / 16 : ℝ) ≤ 1 / 64 := (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (by
    rw [show (1 / 64 : ℝ) = (1 / 2 : ℝ) ^ (6 : ℝ) by norm_num,
      ← Real.rpow_natCast (1 / 2 : ℝ) 100, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
  have hpow_eq : ∀ a b : ℝ, ∀ k : ℕ, b * k = a → ε ^ a = (ε ^ b) ^ k := fun a b k h ↦ by
    rw [← Real.rpow_natCast (ε ^ b) k, ← Real.rpow_mul hε0, h]
  have h4 := hpow_eq (1 / 4) (1 / 16) 4 (by norm_num)
  have h2 := hpow_eq (1 / 2) (1 / 4) 2 (by norm_num)
  have h8 := hpow_eq (1 / 4) (1 / 8) 2 (by norm_num)
  have h8' := hpow_eq (1 / 8) (1 / 16) 2 (by norm_num)
  have hsqrt_c : ∀ {x y c : ℝ}, 0 ≤ c → x ≤ c ^ 2 * y ^ 2 → 0 ≤ y → Real.sqrt x ≤ c * y :=
    fun {x y c} hc hxy hy ↦ (Real.sqrt_le_sqrt hxy).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, Real.sqrt_sq hy])
  have hθ : Real.sqrt (5 * Real.sqrt (2 * ε)) ≤ 3 * ε ^ (1 / 4 : ℝ) := by
    have hsqrt2 : Real.sqrt (2 * ε) ≤ (3 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow ε]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.rpow_nonneg hε0 _)
    exact hsqrt_c (by norm_num) (by rw [← h2]; nlinarith [Real.rpow_nonneg hε0 (1 / 2 : ℝ)])
      (Real.rpow_nonneg hε0 _)
  have h4le : ε ^ (1 / 4 : ℝ) ≤ (1 / 64 : ℝ) ^ 4 := by
    rw [h4]; exact pow_le_pow_left₀ (Real.rpow_nonneg hε0 _) h16 4
  have hδlt : 8 * (4 * Real.sqrt (5 * Real.sqrt (2 * ε))) < 1 / 49 := by
    have : (96 : ℝ) * (1 / 64 : ℝ) ^ 4 < 1 / 49 := by norm_num
    linarith
  have hα : Real.sqrt (8 * (4 * Real.sqrt (5 * Real.sqrt (2 * ε)))) ≤ 10 * ε ^ (1 / 8 : ℝ) :=
    hsqrt_c (by norm_num) (by rw [← h8]; nlinarith [Real.rpow_nonneg hε0 (1 / 4 : ℝ)])
      (Real.rpow_nonneg hε0 _)
  have hfinal : Real.sqrt (5 * Real.sqrt (8 * (4 * Real.sqrt (5 * Real.sqrt (2 * ε))))) ≤
      10 * ε ^ (1 / 16 : ℝ) :=
    hsqrt_c (by norm_num) (by rw [← h8']; nlinarith [Real.rpow_nonneg hε0 (1 / 8 : ℝ)])
      (Real.rpow_nonneg hε0 _)
  exact ⟨hε.trans (by norm_num), hθ, hδlt, hfinal, h16⟩

/-- **Stability of Young's inequality (general symmetric coset form)**: if $\mu$ is a symmetric
probability distribution on $G$ with $\|\mu \star \mu\| \ge (1 - \varepsilon)\|\mu\|$ and
$0 \le \varepsilon \le 2^{-100}$, then there exist a subgroup $H \le G$ and $w \in G$ normalizing
$H$ with $w^2 \in H$ such that $\|\mu - \mu_{w H}\| \le 19\,\varepsilon^{1/16}\|\mu_{w H}\|$. -/
theorem young_stability_coset {μ : G → ℝ} (hμ : IsSymmetricProb μ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ (1 / 2 : ℝ) ^ 100)
    (hnear : (1 - ε) * groupL2Norm μ ≤ groupL2Norm (groupConv μ μ)) :
    ∃ (H : Subgroup G) (w : G), w ^ 2 ∈ H ∧ (∀ h ∈ H, w * h * w⁻¹ ∈ H) ∧
      groupL2Norm (μ - uniformCosetProb H w) ≤
        19 * ε ^ (1 / 16 : ℝ) * groupL2Norm (uniformCosetProb H w) := by
  obtain ⟨h128, hθbd, hδlt, hfinbd, h16⟩ := rpow_threshold_bounds hε0 hε
  obtain ⟨S, hSne, hSsym, hμS⟩ := exists_symmetric_finset_approx hμ hε0 h128 hnear
  set M := groupL2Norm μ
  set θ := Real.sqrt (5 * Real.sqrt (2 * ε))
  have hMpos : 0 < M := groupL2Norm_pos_of_isProbDist hμ.isProbDist
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hε4_le16 : ε ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 16 : ℝ) := by
    by_cases hz : ε = 0
    · subst hz; simp
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hε0 (Ne.symm hz))
        (hε.trans (by norm_num)) (by norm_num)
  have hθ_small : θ ≤ 1 / 16 := by linarith
  have hε_le_θ : ε ≤ θ := by
    have h1 : ε ≤ Real.sqrt (2 * ε) := Real.le_sqrt_of_sq_le (by nlinarith)
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hμS_prob := isProbDist_uniformFinsetProb hSne
  have hrevS := abs_le.mp (abs_groupL2Norm_sub_le μ (uniformFinsetProb S))
  have hdiff_conv : groupL2Norm (groupConv (uniformFinsetProb S) (uniformFinsetProb S) -
      groupConv μ μ) ≤ 2 * groupL2Norm (μ - uniformFinsetProb S) := by
    rw [show groupConv (uniformFinsetProb S) (uniformFinsetProb S) - groupConv μ μ =
      groupConv (uniformFinsetProb S) (uniformFinsetProb S - μ) +
        groupConv (uniformFinsetProb S - μ) μ by
      funext x; simp [groupConv_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]]
    have hsym : groupL2Norm (uniformFinsetProb S - μ) = groupL2Norm (μ - uniformFinsetProb S) := by
      rw [← groupL2Norm_neg (μ - uniformFinsetProb S), neg_sub]
    linarith [groupL2Norm_add_le (groupConv (uniformFinsetProb S) (uniformFinsetProb S - μ))
      (groupConv (uniformFinsetProb S - μ) μ),
      groupL2Norm_groupConv_le_right hμS_prob (uniformFinsetProb S - μ),
      groupL2Norm_groupConv_le_left (uniformFinsetProb S - μ) hμ.isProbDist]
  have hconv_lb : (1 - 4 * θ) * groupL2Norm (uniformFinsetProb S) ≤
      groupL2Norm (groupConv (uniformFinsetProb S) (uniformFinsetProb S)) := by
    have hrev := abs_le.mp (abs_groupL2Norm_sub_le
      (groupConv (uniformFinsetProb S) (uniformFinsetProb S)) (groupConv μ μ))
    have h3 := mul_le_mul_of_nonneg_left (show groupL2Norm (uniformFinsetProb S) ≤ (1 + θ) * M by
      linarith) (show 0 ≤ 1 - 4 * θ by linarith)
    nlinarith
  set δ := 8 * (4 * θ)
  have henergy : (1 - δ) * (S.card : ℝ)⁻¹ ≤
      groupL2Norm (groupConv (uniformFinsetProb S) (uniformFinsetProb S)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (groupL2Norm_nonneg _)) hconv_lb 2
    rw [mul_pow, groupL2Norm_uniformFinsetProb_sq hSne] at hsq
    exact (mul_le_mul_of_nonneg_right (show 1 - δ ≤ (1 - 4 * θ) ^ 2 by dsimp [δ]; nlinarith)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hsq
  obtain ⟨H, w, hw_sq, hnorm, hSC, hHub⟩ :=
    exists_symmetric_coset_of_energy hSne hSsym (by positivity) hδlt henergy
  have hM_le_C : M ≤ 3 * groupL2Norm (uniformCosetProb H w) := by
    have hCpos := groupL2Norm_pos_of_isProbDist (isProbDist_uniformCosetProb H w)
    have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
    have hHpos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
    have hS_le_C_sq : groupL2Norm (uniformFinsetProb S) ^ 2 ≤
        2 * groupL2Norm (uniformCosetProb H w) ^ 2 := by
      rw [groupL2Norm_uniformFinsetProb_sq hSne, groupL2Norm_uniformCosetProb_sq H w]
      have hαlt : Real.sqrt δ < 1 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      have hHle2S : (Nat.card H : ℝ) ≤ 2 * (S.card : ℝ) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 - 2 * Real.sqrt δ)] at hHub; nlinarith
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hScard_pos hHpos]; linarith
    have : groupL2Norm (uniformFinsetProb S) ≤ 2 * groupL2Norm (uniformCosetProb H w) := by
      nlinarith [groupL2Norm_nonneg (uniformFinsetProb S), hCpos]
    nlinarith
  have htri : groupL2Norm (μ - uniformCosetProb H w) ≤
      groupL2Norm (μ - uniformFinsetProb S) +
        groupL2Norm (uniformFinsetProb S - uniformCosetProb H w) := by
    rw [show μ - uniformCosetProb H w =
      (μ - uniformFinsetProb S) + (uniformFinsetProb S - uniformCosetProb H w) by funext x; simp]
    exact groupL2Norm_add_le _ _
  refine ⟨H, w, hw_sq, hnorm, ?_⟩
  have hθ16 : θ ≤ 3 * ε ^ (1 / 16 : ℝ) := hθbd.trans (by linarith)
  have h1 : groupL2Norm (μ - uniformFinsetProb S) ≤
      9 * ε ^ (1 / 16 : ℝ) * groupL2Norm (uniformCosetProb H w) :=
    hμS.trans ((mul_le_mul hθ16 hM_le_C hMpos.le (by positivity)).trans_eq (by ring))
  have h2 := hSC.trans (mul_le_mul_of_nonneg_right hfinbd (groupL2Norm_nonneg _))
  linarith

/-- **Coset mass bound for symmetrized self-convolutions**: if $\sigma$ is a probability
distribution on $G$, $H \le G$ is a subgroup, and $w \notin H$ normalizes $H$, then
$\sum_{x \in w H} (\sigma^\circ \star \sigma)(x) \le 1/2$. -/
theorem groupConv_groupOpp_self_coset_le_half {σ : G → ℝ} (hσ : ProbabilityTheory.IsProbDist σ)
    (H : Subgroup G) {w : G} (hw_not : w ∉ H) (hnorm : ∀ h ∈ H, w * h * w⁻¹ ∈ H) :
    ∑ x : G, Set.indicator (w • (H : Set G)) (groupConv (groupOpp σ) σ) x ≤ 1 / 2 := by
  classical
  have hnorm_inv : ∀ h ∈ H, w⁻¹ * h * w ∈ H := by
    have hbij : Function.Bijective (fun h : H ↦ (⟨w * h * w⁻¹, hnorm h h.2⟩ : H)) :=
      Finite.injective_iff_bijective.mp fun _ _ hab ↦
        Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hab)))
    intro h hh; obtain ⟨⟨u, hu⟩, hwu⟩ := hbij.surjective ⟨h, hh⟩
    have hwu' : w * u * w⁻¹ = h := congrArg Subtype.val hwu
    rw [← hwu']; group; exact hu
  let p : G → ℝ := fun a ↦ ∑ h : H, σ (a * (h : G))
  have hp_mul : ∀ (a : G) (h : H), p (a * (h : G)) = p a := fun a h ↦
    Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ by simp [Equiv.coe_mulLeft, mul_assoc]
  have hp_mul_w : ∀ (a : G) (h : H), p (a * (h : G) * w) = p (a * w) := fun a h ↦ by
    let h' : H := ⟨w⁻¹ * (h : G) * w, hnorm_inv h h.2⟩
    rw [show a * (h : G) * w = (a * w) * (h' : G) by simp only [h']; group, hp_mul]
  let FH : Finset G := Finset.univ.filter (· ∈ H)
  let FwH : Finset G := Finset.univ.filter fun x : G ↦ x ∈ w • (H : Set G)
  have hindwH : ∑ x : G, Set.indicator (w • (H : Set G)) (groupConv (groupOpp σ) σ) x =
      ∑ x ∈ FwH, groupConv (groupOpp σ) σ x := by simp [Set.indicator_apply, Finset.sum_ite, FwH]
  have hH_mass : (Fintype.card H : ℝ) * ∑ x ∈ FH, groupConv (groupOpp σ) σ x =
      ∑ a : G, p a ^ 2 := by
    have h1 : ∑ x ∈ FH, groupConv (groupOpp σ) σ x = ∑ a : G, σ a * p a := by
      simp_rw [groupConv_apply]; rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun y ↦ ?_
      simp only [Equiv.inv_apply, groupOpp_apply, ← Finset.mul_sum]; congr 1
      exact (Finset.sum_bij (fun (h : H) _ ↦ (h : G))
        (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
        (fun _ _ _ _ eq ↦ Subtype.ext eq)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [h1, show ∑ a : G, p a ^ 2 = ∑ h : H, ∑ a : G, σ (a * (h : G)) * p a by
      simp_rw [sq, p, Finset.sum_mul]; exact Finset.sum_comm]
    have h3 : ∀ h : H, ∑ a : G, σ (a * (h : G)) * p a = ∑ b : G, σ b * p b := fun h ↦
      Fintype.sum_equiv (Equiv.mulRight (h : G)) _ _ fun _ ↦ by simp [Equiv.coe_mulRight, hp_mul]
    simp_rw [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hwH_mass : (Fintype.card H : ℝ) * ∑ x ∈ FwH, groupConv (groupOpp σ) σ x =
      ∑ a : G, p a * p (a * w) := by
    have h1 : ∑ x ∈ FwH, groupConv (groupOpp σ) σ x = ∑ a : G, σ a * p (a * w) := by
      simp_rw [groupConv_apply]; rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun y ↦ ?_
      simp only [Equiv.inv_apply, groupOpp_apply, ← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun (x : G) hx ↦ (⟨w⁻¹ * x, ?_⟩ : H)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ eq ↦ mul_left_cancel (congrArg Subtype.val eq)) (fun h _ ↦ ?_)
        (fun _ _ ↦ by simp [mul_assoc])
      · simp only [FwH, Finset.mem_filter, Finset.mem_univ, true_and, mem_smul_subgroup_iff,
          SetLike.mem_coe] at hx; exact hx
      · exact ⟨w * (h : G), by simp [FwH, mem_smul_subgroup_iff], Subtype.ext (by simp)⟩
    rw [h1, show ∑ a : G, p a * p (a * w) = ∑ h : H, ∑ a : G, σ (a * (h : G)) * p (a * w) by
      simp_rw [p, Finset.sum_mul]; exact Finset.sum_comm]
    have h3 : ∀ h : H, ∑ a : G, σ (a * (h : G)) * p (a * w) = ∑ b : G, σ b * p (b * w) := fun h ↦
      Fintype.sum_equiv (Equiv.mulRight (h : G)) _ _ fun _ ↦ by simp [Equiv.coe_mulRight, hp_mul_w]
    simp_rw [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcs : ∑ a : G, p a * p (a * w) ≤ ∑ a : G, p a ^ 2 := by
    have h1 : 2 * ∑ a : G, p a * p (a * w) ≤ ∑ a : G, p a ^ 2 + ∑ a : G, p (a * w) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ ↦ by nlinarith [sq_nonneg (p a - p (a * w))]
    have hshift : ∑ a : G, p (a * w) ^ 2 = ∑ a : G, p a ^ 2 :=
      Fintype.sum_equiv (Equiv.mulRight w) _ _ fun _ ↦ rfl
    linarith
  have hle : ∑ x ∈ FwH, groupConv (groupOpp σ) σ x ≤ ∑ x ∈ FH, groupConv (groupOpp σ) σ x :=
    le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)
  have hdisj : Disjoint FwH FH := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [FwH, FH, Finset.mem_filter, Finset.mem_univ, true_and, mem_smul_subgroup_iff,
      SetLike.mem_coe] at hx1 hx2
    exact hw_not (by simpa using H.mul_mem hx2 (H.inv_mem hx1))
  have hprob := isProbDist_groupConv (isProbDist_groupOpp hσ) hσ
  have hsum_le1 : ∑ x ∈ FwH, groupConv (groupOpp σ) σ x +
      ∑ x ∈ FH, groupConv (groupOpp σ) σ x ≤ 1 := by
    rw [← Finset.sum_union hdisj, ← hprob.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hprob.nonneg
  rw [hindwH]; linarith

/-- **Repaired Stability of Young's Inequality (subgroup form for symmetrized self-convolutions)**:
if $\mu = \sigma^\circ \star \sigma$ for a probability distribution $\sigma$ on $G$ and
$\|\mu \star \mu\| \ge (1 - \varepsilon)\|\mu\|$ with $0 \le \varepsilon \le 2^{-100}$, then there
exists a subgroup $H \le G$ satisfying the $\ell^2$ approximation, subgroup mass, and support-size
bounds with explicit exponent $1/16$. -/
theorem young_stability_subgroup {σ μ : G → ℝ} (hσ : ProbabilityTheory.IsProbDist σ)
    (hμ_eq : μ = groupConv (groupOpp σ) σ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ (1 / 2 : ℝ) ^ 100)
    (hnear : (1 - ε) * groupL2Norm μ ≤ groupL2Norm (groupConv μ μ)) :
    ∃ H : Subgroup G,
      groupL2Norm (μ - uniformSubgroupProb H) ≤
        19 * ε ^ (1 / 16 : ℝ) * groupL2Norm (uniformSubgroupProb H) ∧
      groupL2Norm (μ - uniformSubgroupProb H) ≤
        38 * ε ^ (1 / 16 : ℝ) * groupL2Norm μ ∧
      1 - 19 * ε ^ (1 / 16 : ℝ) ≤ ∑ x : G, Set.indicator (H : Set G) μ x ∧
      (1 - 76 * ε ^ (1 / 16 : ℝ)) * (Nat.card H : ℝ) ≤ (Nat.card (Function.support μ) : ℝ) := by
  classical
  have hμ : IsSymmetricProb μ := hμ_eq ▸ isSymmetricProb_groupConv_groupOpp_self hσ
  obtain ⟨H, w, _, hnorm, hcoset⟩ := young_stability_coset hμ hε0 hε hnear
  set r := 19 * ε ^ (1 / 16 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr_lt : r < 1 / 2 := by linarith [(rpow_threshold_bounds hε0 hε).2.2.2.2]
  have hCpos := groupL2Norm_pos_of_isProbDist (isProbDist_uniformCosetProb H w)
  have hrev := abs_le.mp (abs_groupL2Norm_sub_le μ (uniformCosetProb H w))
  have hμ_lb : (1 - r) * groupL2Norm (uniformCosetProb H w) ≤ groupL2Norm μ := by linarith
  have hμ_ub : groupL2Norm μ ≤ (1 + r) * groupL2Norm (uniformCosetProb H w) := by linarith
  have hcoset_mass : 1 - r ≤ ∑ x : G, Set.indicator (w • (H : Set G)) μ x := by
    have hpol := groupL2Norm_sub_sq μ (uniformCosetProb H w)
    have hdot : ∑ x : G, μ x * uniformCosetProb H w x =
        (Nat.card H : ℝ)⁻¹ * ∑ x : G, Set.indicator (w • (H : Set G)) μ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [uniformCosetProb_apply, Set.indicator_apply]; split_ifs <;> ring
    have h1 := pow_le_pow_left₀ (by nlinarith) hμ_lb 2
    have h2 := pow_le_pow_left₀ (groupL2Norm_nonneg _) hcoset 2
    have h3 : (2 - 2 * r) * groupL2Norm (uniformCosetProb H w) ^ 2 ≤
        2 * ∑ x : G, μ x * uniformCosetProb H w x := by nlinarith
    rw [hdot, groupL2Norm_uniformCosetProb_sq H w] at h3
    have hinv_pos : (0 : ℝ) < (Nat.card H : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
    nlinarith
  have hw_mem : w ∈ H := by
    by_contra hnot
    have hhalf := groupConv_groupOpp_self_coset_le_half hσ H hnot hnorm
    rw [← hμ_eq] at hhalf; linarith
  rw [uniformCosetProb_of_mem hw_mem] at hcoset hμ_lb hμ_ub hCpos
  rw [smul_subgroup_eq_self hw_mem] at hcoset_mass
  have hnorm_rel : groupL2Norm (μ - uniformSubgroupProb H) ≤
      38 * ε ^ (1 / 16 : ℝ) * groupL2Norm μ := by
    have h1 : groupL2Norm (uniformSubgroupProb H) ≤ 2 * groupL2Norm μ := by nlinarith
    have h2 := hcoset.trans (mul_le_mul_of_nonneg_left h1 hr0)
    have : r * (2 * groupL2Norm μ) = 38 * ε ^ (1 / 16 : ℝ) * groupL2Norm μ := by dsimp [r]; ring
    linarith
  have hsupp : (1 - 76 * ε ^ (1 / 16 : ℝ)) * (Nat.card H : ℝ) ≤
      (Nat.card (Function.support μ) : ℝ) := by
    let Fsupp : Finset G := Finset.univ.filter fun x : G ↦ μ x ≠ 0
    let FH : Finset G := Finset.univ.filter (· ∈ H)
    let A : Finset G := Fsupp ∩ FH
    have hsumA : ∑ x ∈ A, μ x = ∑ x : G, Set.indicator (H : Set G) μ x := by
      have hFH : ∑ x : G, Set.indicator (H : Set G) μ x = ∑ x ∈ FH, μ x := by
        simp [Set.indicator_apply, Finset.sum_ite, FH]
      rw [hFH]; refine Finset.sum_subset Finset.inter_subset_right fun x hx hnot ↦ ?_
      by_contra hne
      exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩, hx⟩)
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := μ)
    have hsum_sq_le : ∑ x ∈ A, μ x ^ 2 ≤ groupL2Norm μ ^ 2 := by
      rw [groupL2Norm_sq]; exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg (μ x)
    have hlb2 : (1 - r) ^ 2 ≤ (A.card : ℝ) * ((1 + r) ^ 2 * (Nat.card H : ℝ)⁻¹) := by
      have h1 := pow_le_pow_left₀ (by linarith) (show 1 - r ≤ ∑ x ∈ A, μ x by linarith) 2
      have h2 := pow_le_pow_left₀ (groupL2Norm_nonneg _) hμ_ub 2
      rw [mul_pow, groupL2Norm_uniformSubgroupProb_sq H] at h2
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (hsum_sq_le.trans h2)
        (Nat.cast_nonneg _)))
    have hHpos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
    have hmulH : (1 - r) ^ 2 * (Nat.card H : ℝ) ≤ (A.card : ℝ) * (1 + r) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hlb2 hHpos.le
      have hrhs : (A.card : ℝ) * ((1 + r) ^ 2 * (Nat.card H : ℝ)⁻¹) * (Nat.card H : ℝ) =
          (A.card : ℝ) * (1 + r) ^ 2 := by field_simp [hHpos.ne']
      linarith
    have h14 : (1 - 4 * r) * (1 + r) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith [sq_nonneg r]
    have hA_ge : (1 - 4 * r) * (Nat.card H : ℝ) ≤ (A.card : ℝ) :=
      le_of_mul_le_mul_right (by nlinarith) (by positivity : (0 : ℝ) < (1 + r) ^ 2)
    have hcard_supp : Fsupp.card = Nat.card (Function.support μ) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_congr
        (Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl) : {x : G // μ x ≠ 0} ≃ Function.support μ)]
      exact (Fintype.card_subtype _).symm
    have hAle : (A.card : ℝ) ≤ (Nat.card (Function.support μ) : ℝ) := by
      rw [← hcard_supp]; exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    have : (1 - 76 * ε ^ (1 / 16 : ℝ)) * (Nat.card H : ℝ) = (1 - 4 * r) * (Nat.card H : ℝ) := by
      dsimp [r]; ring
    linarith
  exact ⟨H, hcoset, hnorm_rel, hcoset_mass, hsupp⟩

/-- **Subgroup stability of Young's inequality for power-of-two symmetrized convolution powers**:
for any probability distribution $\mu_0$ on $G$ and $k \ge 1$, $\mu = \mu_0^{(2^k)}$ satisfies all
four subgroup stability bounds whenever $\|\mu \star \mu\| \ge (1 - \varepsilon)\|\mu\|$ and
$0 \le \varepsilon \le 2^{-100}$. -/
theorem young_stability_subgroup_symGroupConvPow [DecidableEq G] {μ₀ : G → ℝ}
    (hμ₀ : ProbabilityTheory.IsProbDist μ₀) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ (1 / 2 : ℝ) ^ 100)
    (hnear : (1 - ε) * groupL2Norm (symGroupConvPow μ₀ (2 ^ k)) ≤
      groupL2Norm (groupConv (symGroupConvPow μ₀ (2 ^ k)) (symGroupConvPow μ₀ (2 ^ k)))) :
    ∃ H : Subgroup G,
      groupL2Norm (symGroupConvPow μ₀ (2 ^ k) - uniformSubgroupProb H) ≤
        19 * ε ^ (1 / 16 : ℝ) * groupL2Norm (uniformSubgroupProb H) ∧
      groupL2Norm (symGroupConvPow μ₀ (2 ^ k) - uniformSubgroupProb H) ≤
        38 * ε ^ (1 / 16 : ℝ) * groupL2Norm (symGroupConvPow μ₀ (2 ^ k)) ∧
      1 - 19 * ε ^ (1 / 16 : ℝ) ≤
        ∑ x : G, Set.indicator (H : Set G) (symGroupConvPow μ₀ (2 ^ k)) x ∧
      (1 - 76 * ε ^ (1 / 16 : ℝ)) * (Nat.card H : ℝ) ≤
        (Nat.card (Function.support (symGroupConvPow μ₀ (2 ^ k))) : ℝ) := by
  obtain ⟨σ, hσ, heq⟩ := exists_groupConv_groupOpp_self_symGroupConvPow_two_pow hμ₀ hk
  exact young_stability_subgroup hσ heq hε0 hε hnear

end YoungStability

/-! ### 4. Sharpness Counterexamples to Unrepaired Stability Statements -/

section StabilityCounterexamples

/-- For every symmetric probability distribution $\mu$ on a finite group $G$,
$\|\mu\|^2 \le \|\mu \star \mu\|$ holds automatically (even with $\varepsilon = 0$), because
$(\mu \star \mu)(1) = \|\mu\|^2$. -/
theorem groupL2Norm_sq_le_groupL2Norm_groupConv_self {G : Type*} [Group G] [Fintype G]
    {μ : G → ℝ} (hμ : IsSymmetricProb μ) :
    groupL2Norm μ ^ 2 ≤ groupL2Norm (groupConv μ μ) := by
  have h1 : groupConv μ μ 1 = groupL2Norm μ ^ 2 := by
    rw [groupConv_apply, groupL2Norm_sq]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_one, hμ.inv_eq, sq]
  have hle : groupConv μ μ 1 ^ 2 ≤ groupL2Norm (groupConv μ μ) ^ 2 := by
    rw [groupL2Norm_sq]
    exact Finset.single_le_sum (fun x _ ↦ sq_nonneg (groupConv μ μ x)) (Finset.mem_univ 1)
  nlinarith [sq_nonneg (groupL2Norm μ), groupL2Norm_nonneg (groupConv μ μ)]

private lemma subgroup_zmod_prime_cases {p : ℕ} [hp : Fact p.Prime]
    (H : Subgroup (Multiplicative (ZMod p))) : H = ⊥ ∨ H = ⊤ := by
  have hcardG : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hdvd : Nat.card H ∣ p := by simpa [hcardG] using Subgroup.card_subgroup_dvd_card H
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · left; obtain ⟨y, hy⟩ := Nat.card_eq_one_iff_exists.mp h1
    exact (Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦
      congrArg Subtype.val ((hy ⟨x, hx⟩).trans (hy 1).symm)
  · right; exact Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_left hp.out.pos
      (by have h := Subgroup.card_mul_index H; rw [hp', hcardG] at h; simpa using h))

/-- **Counterexample to $\|\mu \star \mu\| \ge (1 - \varepsilon)\|\mu\|^2$**: for every prime
$p \ge 5$, the uniform measure $\mu$ on $\{0, 1, -1\} \subset \mathrm{Multiplicative}(\mathbb{Z}/p)$
is symmetric and satisfies $\|\mu \star \mu\| \ge \|\mu\|^2$, yet $\|\mu - \mu_H\| \ge
\frac{1}{2}\|\mu\|$ for every subgroup $H$. -/
theorem counterexample_young_stability_sq_norm (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ μ : Multiplicative (ZMod p) → ℝ,
      IsSymmetricProb μ ∧ groupL2Norm μ ^ 2 ≤ groupL2Norm (groupConv μ μ) ∧
      ∀ H : Subgroup (Multiplicative (ZMod p)),
        (1 / 2 : ℝ) * groupL2Norm μ ≤ groupL2Norm (μ - uniformSubgroupProb H) := by
  let a0 : Multiplicative (ZMod p) := Multiplicative.ofAdd (0 : ZMod p)
  let a1 : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
  let am1 : Multiplicative (ZMod p) := Multiplicative.ofAdd (-1 : ZMod p)
  let S : Finset (Multiplicative (ZMod p)) := {a0, a1, am1}
  have hne01 : a0 ≠ a1 := fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)
  have hne0m1 : a0 ≠ am1 := fun h ↦
    one_ne_zero (neg_eq_zero.mp (Multiplicative.ofAdd.injective h).symm)
  have hne1m1 : a1 ≠ am1 := fun h ↦ by
    have h2 : (2 : ZMod p) = 0 := by linear_combination Multiplicative.ofAdd.injective h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2))
    omega
  have hScard : S.card = 3 := by simp [S, Finset.card_insert_of_notMem, hne01, hne0m1, hne1m1]
  have hSne : S.Nonempty := ⟨a0, by simp [S]⟩
  have hSsym : ∀ x : Multiplicative (ZMod p), x ∈ S ↔ x⁻¹ ∈ S := fun x ↦ by
    have ha0 : a0⁻¹ = a0 := by simp [a0]
    have ha1 : a1⁻¹ = am1 := rfl
    have ham1 : am1⁻¹ = a1 := by simp [a1, am1, ← ofAdd_neg]
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl) <;> [exact Or.inl ha0; exact Or.inr (Or.inr ha1);
        exact Or.inr (Or.inl ham1)]
    · rintro (h | h | h) <;> [exact Or.inl (inv_injective (h.trans ha0.symm));
        exact Or.inr (Or.inr (inv_injective (h.trans ham1.symm)));
        exact Or.inr (Or.inl (inv_injective (h.trans ha1.symm)))]
  let μ := uniformFinsetProb S
  have hμsym : IsSymmetricProb μ := isSymmetricProb_iff.mpr ⟨isProbDist_uniformFinsetProb hSne,
    fun x ↦ by
      simp only [μ, uniformFinsetProb_apply, Set.indicator_apply, Finset.mem_coe, ← hSsym x]⟩
  refine ⟨μ, hμsym, groupL2Norm_sq_le_groupL2Norm_groupConv_self hμsym, fun H ↦ ?_⟩
  have hμ_sq : groupL2Norm μ ^ 2 = 1 / 3 := by
    rw [groupL2Norm_uniformFinsetProb_sq hSne, hScard]; norm_num
  have hcardF : Fintype.card (Multiplicative (ZMod p)) = p :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
  have hsq_ge : (1 / 4 : ℝ) * groupL2Norm μ ^ 2 ≤ groupL2Norm (μ - uniformSubgroupProb H) ^ 2 := by
    rw [groupL2Norm_sub_sq, hμ_sq, groupL2Norm_uniformSubgroupProb_sq H]
    rcases subgroup_zmod_prime_cases H with rfl | rfl
    · have hdot : ∑ x : Multiplicative (ZMod p), μ x * uniformSubgroupProb ⊥ x = 1 / 3 := by
        rw [Finset.sum_eq_single (1 : Multiplicative (ZMod p))]
        · have h1S : (1 : Multiplicative (ZMod p)) ∈ S := by simp [S, a0]
          simp [μ, uniformFinsetProb_apply, uniformSubgroupProb_apply, h1S, hScard]
        · intro x _ hx1; simp [uniformSubgroupProb_apply, hx1]
        · intro h1; exact absurd (Finset.mem_univ 1) h1
      rw [hdot, show Nat.card (⊥ : Subgroup (Multiplicative (ZMod p))) = 1 from Nat.card_unique]
      norm_num
    · have hdot : ∑ x : Multiplicative (ZMod p), μ x * uniformSubgroupProb ⊤ x = (p : ℝ)⁻¹ := by
        simp only [uniformSubgroupProb_top, uniformProb_apply, ← Finset.sum_mul,
          hμsym.isProbDist.sum_eq_one, one_mul, hcardF]
      have hcardH : Nat.card (⊤ : Subgroup (Multiplicative (ZMod p))) = p := by
        rw [Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_eq_fintype_card, hcardF]
      rw [hcardH, hdot]
      have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hpinv : (p : ℝ)⁻¹ ≤ 1 / 5 := by
        rw [← one_div, div_le_iff₀ (by positivity : (0 : ℝ) < p)]; linarith
      linarith
  nlinarith [groupL2Norm_nonneg μ, groupL2Norm_nonneg (μ - uniformSubgroupProb H)]

/-- **Counterexample to subgroup stability for general symmetric measures**: on
$G = \mathrm{Multiplicative}(\mathbb{Z}/2)$, the point mass $\mu = \delta_1$ at the non-identity
element is symmetric and satisfies $\|\mu \star \mu\| = \|\mu\|$, yet
$\|\mu - \mu_H\| \ge \|\mu_H\|$ for every subgroup $H \le G$. -/
theorem counterexample_young_stability_nonselfconv :
    ∃ μ : Multiplicative (ZMod 2) → ℝ,
      IsSymmetricProb μ ∧ groupL2Norm (groupConv μ μ) = groupL2Norm μ ∧
      ∀ H : Subgroup (Multiplicative (ZMod 2)),
        groupL2Norm (uniformSubgroupProb H) ≤ groupL2Norm (μ - uniformSubgroupProb H) := by
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let μ : Multiplicative (ZMod 2) → ℝ := Pi.single g1 1
  have hg1_inv : g1⁻¹ = g1 := by decide
  have hg1_ne1 : g1 ≠ 1 := by decide
  have hμsym : IsSymmetricProb μ := isSymmetricProb_iff.mpr
    ⟨ProbabilityTheory.isProbDist_pi_single g1, fun x ↦ by
      by_cases hx : x = g1
      · subst hx; simp [μ, hg1_inv]
      · have hxinv : x⁻¹ ≠ g1 := fun h ↦ hx (by rw [← inv_inv x, h, hg1_inv])
        simp [μ, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hxinv]⟩
  have hconv : groupConv μ μ = Pi.single (1 : Multiplicative (ZMod 2)) 1 := by
    funext x; rw [groupConv_apply, Finset.sum_eq_single g1]
    · by_cases hx : x = 1
      · subst hx; simp [μ, hg1_inv]
      · have hne : g1⁻¹ * x ≠ g1 := fun h ↦ hx (by simpa [hg1_inv] using congrArg (g1 * ·) h)
        simp [μ, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hne]
    · intro y _ hy; simp [μ, Pi.single_eq_of_ne hy]
    · intro h; exact absurd (Finset.mem_univ g1) h
  have hnorm_single : ∀ a : Multiplicative (ZMod 2), groupL2Norm (Pi.single a (1 : ℝ)) = 1 :=
    fun a ↦ by
      rw [groupL2Norm_def, Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [Pi.single_eq_of_ne hy]
      · intro h; exact absurd (Finset.mem_univ a) h
  refine ⟨μ, hμsym, by rw [hconv, hnorm_single, hnorm_single], fun H ↦ ?_⟩
  have hsq : groupL2Norm (uniformSubgroupProb H) ^ 2 ≤
      groupL2Norm (μ - uniformSubgroupProb H) ^ 2 := by
    rw [groupL2Norm_sub_sq, hnorm_single g1, groupL2Norm_uniformSubgroupProb_sq H]
    rcases subgroup_zmod_prime_cases H with rfl | rfl
    · have hdot : ∑ x : Multiplicative (ZMod 2), μ x * uniformSubgroupProb ⊥ x = 0 := by
        rw [Finset.sum_eq_single g1]
        · simp [uniformSubgroupProb_apply, hg1_ne1]
        · intro y _ hy; simp [μ, Pi.single_eq_of_ne hy]
        · intro h; exact absurd (Finset.mem_univ g1) h
      rw [hdot, show Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 from Nat.card_unique]
      norm_num
    · have hdot : ∑ x : Multiplicative (ZMod 2), μ x * uniformSubgroupProb ⊤ x = 1 / 2 := by
        simp only [uniformSubgroupProb_top, uniformProb_apply, ← Finset.sum_mul,
          hμsym.isProbDist.sum_eq_one, one_mul]; norm_num
      have hcardH : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
        rw [Nat.card_congr (Subgroup.topEquiv.toEquiv), Nat.card_eq_fintype_card]
        decide
      rw [hcardH, hdot]; norm_num
  nlinarith [groupL2Norm_nonneg (uniformSubgroupProb H),
    groupL2Norm_nonneg (μ - uniformSubgroupProb H)]

end StabilityCounterexamples

end TauCeti
