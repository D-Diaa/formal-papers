module

public import PaperLib.Analysis.TranslationalTiling.UniformDensity
public import Mathlib.Analysis.AperiodicOrder.Delone.Basic

/-!
# Bounded-Distance Equivalence and One-Dimensional Scaled Integer Lattices

Bounded-distance equivalence between subsets of a metric space, invariance of one-dimensional
uniform density `MeasureTheory.HasUniformDensityReal` under bounded-distance equivalence, and the
scaled integer lattice `Delone.scaledIntLattice` with its canonical `Delone.DeloneSet ℝ` structure
and interval discrepancy bound, proved under standard Lean axioms.

## Main declarations

- `Delone.BoundedDistanceEquiv`, `Delone.boundedDistanceEquiv_def`,
  `Delone.boundedDistanceEquiv_iff`, `Delone.BoundedDistanceEquiv.refl`,
  `Delone.BoundedDistanceEquiv.symm`, `Delone.BoundedDistanceEquiv.trans`,
  `Delone.equivalence_boundedDistanceEquiv`, `Delone.boundedDistanceEquiv_vadd`: bounded-distance
  equivalence in metric spaces and translation invariance on normed additive commutative groups.
- `Delone.BoundedDistanceEquiv.image_mem_Icc_subset`,
  `Delone.BoundedDistanceEquiv.mem_Icc_subset_image`,
  `Delone.BoundedDistanceEquiv.ncard_inter_Icc_le`,
  `Delone.BoundedDistanceEquiv.finite_inter_Icc_iff`,
  `Delone.BoundedDistanceEquiv.hasUniformDensityReal`,
  `Delone.BoundedDistanceEquiv.hasUniformDensityReal_iff`,
  `Delone.BoundedDistanceEquiv.isUniformlyDistributedReal_iff`,
  `Delone.BoundedDistanceEquiv.uniformDensityReal_eq`: interval finiteness, cardinality transfer,
  and invariance of one-dimensional uniform density under bounded-distance equivalence on `ℝ`.
- `Delone.scaledIntLattice`, `Delone.scaledIntLattice_def`, `Delone.mem_scaledIntLattice_iff`,
  `Delone.isSeparated_scaledIntLattice`, `Delone.isCover_scaledIntLattice`,
  `Delone.scaledIntDeloneSet`, `Delone.coe_scaledIntDeloneSet`,
  `Delone.hasUniformDensityReal_scaledIntLattice`, `Delone.uniformDensityReal_scaledIntLattice`,
  `Delone.finite_scaledIntLattice_inter_Icc`,
  `Delone.abs_ncard_scaledIntLattice_inter_Icc_sub_le`: the scaled integer lattice
  $\alpha\mathbb{Z}$ as a `Delone.DeloneSet ℝ`, its uniform density $\alpha^{-1}$, and its exact
  interval discrepancy bound `≤ 1`.
- `Delone.boundedDistanceEquiv_scaledIntLattice_one_half_vadd`,
  `Delone.not_boundedDistanceEquiv_scaledIntLattice_one_two`: concrete positive and negative
  witnesses.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise

namespace Delone

/-! ### 1. Bounded-Distance Equivalence in Metric Spaces -/

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- Two subsets $\Lambda_1, \Lambda_2 \subseteq X$ of a metric space are
**bounded-distance equivalent** if there exists a bijection $e : \Lambda_1 \simeq \Lambda_2$ and a
constant $C > 0$ such that $\mathrm{dist}(e(x), x) < C$ for all $x \in \Lambda_1$. -/
def BoundedDistanceEquiv (Λ₁ Λ₂ : Set X) : Prop :=
  ∃ (e : ↥Λ₁ ≃ ↥Λ₂) (C : ℝ), 0 < C ∧ ∀ x : ↥Λ₁, dist (e x : X) (x : X) < C

/-- Definitional unfolding of `Delone.BoundedDistanceEquiv`. -/
theorem boundedDistanceEquiv_def (Λ₁ Λ₂ : Set X) :
    BoundedDistanceEquiv Λ₁ Λ₂ =
      (∃ (e : ↥Λ₁ ≃ ↥Λ₂) (C : ℝ), 0 < C ∧ ∀ x : ↥Λ₁, dist (e x : X) (x : X) < C) := by rfl

/-- Characterization of `Delone.BoundedDistanceEquiv`. -/
@[grind =]
theorem boundedDistanceEquiv_iff {Λ₁ Λ₂ : Set X} :
    BoundedDistanceEquiv Λ₁ Λ₂ ↔
      ∃ (e : ↥Λ₁ ≃ ↥Λ₂) (C : ℝ), 0 < C ∧ ∀ x : ↥Λ₁, dist (e x : X) (x : X) < C := by rfl

/-- Reflexivity of bounded-distance equivalence. -/
@[refl]
theorem BoundedDistanceEquiv.refl (Λ : Set X) : BoundedDistanceEquiv Λ Λ :=
  ⟨Equiv.refl ↥Λ, 1, zero_lt_one, fun _ ↦ by simp⟩

/-- Reflexivity of bounded-distance equivalence as a `simp` lemma. -/
@[simp]
theorem boundedDistanceEquiv_self (Λ : Set X) : BoundedDistanceEquiv Λ Λ :=
  BoundedDistanceEquiv.refl Λ

/-- Symmetry of bounded-distance equivalence. -/
@[symm]
theorem BoundedDistanceEquiv.symm {Λ₁ Λ₂ : Set X} (h : BoundedDistanceEquiv Λ₁ Λ₂) :
    BoundedDistanceEquiv Λ₂ Λ₁ := by
  obtain ⟨e, C, hC, he⟩ := h
  refine ⟨e.symm, C, hC, fun y ↦ ?_⟩
  simpa [dist_comm] using he (e.symm y)

/-- Symmetry equivalence for bounded-distance equivalence. -/
theorem boundedDistanceEquiv_comm {Λ₁ Λ₂ : Set X} :
    BoundedDistanceEquiv Λ₁ Λ₂ ↔ BoundedDistanceEquiv Λ₂ Λ₁ :=
  ⟨BoundedDistanceEquiv.symm, BoundedDistanceEquiv.symm⟩

/-- Transitivity of bounded-distance equivalence. -/
theorem BoundedDistanceEquiv.trans {Λ₁ Λ₂ Λ₃ : Set X} (h₁₂ : BoundedDistanceEquiv Λ₁ Λ₂)
    (h₂₃ : BoundedDistanceEquiv Λ₂ Λ₃) : BoundedDistanceEquiv Λ₁ Λ₃ := by
  obtain ⟨e₁, C₁, hC₁, h₁⟩ := h₁₂
  obtain ⟨e₂, C₂, hC₂, h₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, C₁ + C₂, add_pos hC₁ hC₂, fun x ↦ ?_⟩
  have htri : dist (e₂ (e₁ x) : X) (x : X) ≤
      dist (e₂ (e₁ x) : X) (e₁ x : X) + dist (e₁ x : X) (x : X) :=
    dist_triangle _ _ _
  change dist (e₂ (e₁ x) : X) (x : X) < C₁ + C₂
  linarith [h₁ x, h₂ (e₁ x)]

/-- Bounded-distance equivalence is an equivalence relation on `Set X`. -/
theorem equivalence_boundedDistanceEquiv : Equivalence (BoundedDistanceEquiv (X := X)) :=
  ⟨BoundedDistanceEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end MetricSpace

section Translation

/-- Translation by any vector $v$ in a normed additive commutative group preserves
bounded-distance equivalence: $\Lambda$ is bounded-distance equivalent to $v + \Lambda$. -/
theorem boundedDistanceEquiv_vadd {E : Type*} [NormedAddCommGroup E] (v : E) (Λ : Set E) :
    BoundedDistanceEquiv Λ (v +ᵥ Λ) := by
  refine ⟨⟨fun x ↦ ⟨v +ᵥ x.1, Set.vadd_mem_vadd_set x.2⟩,
    fun y ↦ ⟨(-v) +ᵥ y.1, Set.mem_vadd_set_iff_neg_vadd_mem.mp y.2⟩,
    fun x ↦ Subtype.ext (neg_vadd_vadd v x.1),
    fun y ↦ Subtype.ext (vadd_neg_vadd v y.1)⟩, ‖v‖ + 1, by positivity, fun x ↦ ?_⟩
  change dist (v + x.1) x.1 < ‖v‖ + 1
  rw [dist_eq_norm, add_sub_cancel_right]
  linarith

/-- Left translation invariance of bounded-distance equivalence. -/
@[simp]
theorem boundedDistanceEquiv_vadd_left {E : Type*} [NormedAddCommGroup E] (v : E)
    (Λ₁ Λ₂ : Set E) : BoundedDistanceEquiv (v +ᵥ Λ₁) Λ₂ ↔ BoundedDistanceEquiv Λ₁ Λ₂ :=
  ⟨fun h ↦ (boundedDistanceEquiv_vadd v Λ₁).trans h,
    fun h ↦ (boundedDistanceEquiv_vadd v Λ₁).symm.trans h⟩

/-- Right translation invariance of bounded-distance equivalence. -/
@[simp]
theorem boundedDistanceEquiv_vadd_right {E : Type*} [NormedAddCommGroup E] (v : E)
    (Λ₁ Λ₂ : Set E) : BoundedDistanceEquiv Λ₁ (v +ᵥ Λ₂) ↔ BoundedDistanceEquiv Λ₁ Λ₂ :=
  ⟨fun h ↦ h.trans (boundedDistanceEquiv_vadd v Λ₂).symm,
    fun h ↦ h.trans (boundedDistanceEquiv_vadd v Λ₂)⟩

end Translation

/-! ### 2. Invariance of 1D Uniform Density under Bounded-Distance Equivalence -/

section UniformDensityInvariance

private lemma subtype_val_image_mem_Icc (Λ : Set ℝ) (a b : ℝ) :
    Subtype.val '' {x : ↥Λ | (x : ℝ) ∈ Set.Icc a b} = Λ ∩ Set.Icc a b := by
  ext y
  constructor
  · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
    exact ⟨hx, hmem⟩
  · rintro ⟨hy, hmem⟩
    exact ⟨⟨y, hy⟩, hmem, rfl⟩

/-- A bounded-distance bijection `e : ↥Λ₁ ≃ ↥Λ₂` with bound `C` maps points of `Λ₁` in `[a, b]`
into points of `Λ₂` in `[a - C, b + C]`. -/
theorem BoundedDistanceEquiv.image_mem_Icc_subset {Λ₁ Λ₂ : Set ℝ} {e : ↥Λ₁ ≃ ↥Λ₂} {C : ℝ}
    (he : ∀ x : ↥Λ₁, dist (e x : ℝ) (x : ℝ) < C) (a b : ℝ) :
    e '' {x : ↥Λ₁ | (x : ℝ) ∈ Set.Icc a b} ⊆ {y : ↥Λ₂ | (y : ℝ) ∈ Set.Icc (a - C) (b + C)} := by
  rintro _ ⟨x, hx, rfl⟩
  have hdist : |(e x : ℝ) - (x : ℝ)| < C := by simpa [Real.dist_eq] using he x
  have h1 : a - C < (e x : ℝ) := by linarith [(abs_lt.mp hdist).1, hx.1]
  have h2 : (e x : ℝ) < b + C := by linarith [(abs_lt.mp hdist).2, hx.2]
  exact ⟨h1.le, h2.le⟩

/-- Under a bounded-distance bijection `e : ↥Λ₁ ≃ ↥Λ₂` with bound `C`, points of `Λ₂` in
`[a + C, b - C]` lie in the `e`-image of `Λ₁ ∩ [a, b]`. -/
theorem BoundedDistanceEquiv.mem_Icc_subset_image {Λ₁ Λ₂ : Set ℝ} {e : ↥Λ₁ ≃ ↥Λ₂} {C : ℝ}
    (he : ∀ x : ↥Λ₁, dist (e x : ℝ) (x : ℝ) < C) (a b : ℝ) :
    {y : ↥Λ₂ | (y : ℝ) ∈ Set.Icc (a + C) (b - C)} ⊆ e '' {x : ↥Λ₁ | (x : ℝ) ∈ Set.Icc a b} := by
  intro y hy
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  have hdist : |(y : ℝ) - (e.symm y : ℝ)| < C := by
    simpa [Real.dist_eq] using he (e.symm y)
  exact ⟨by linarith [(abs_lt.mp hdist).2, hy.1], by linarith [(abs_lt.mp hdist).1, hy.2]⟩

private lemma finite_inter_Icc_of_bdd_dist {Λ₁ Λ₂ : Set ℝ} (e : ↥Λ₁ ≃ ↥Λ₂) (C : ℝ)
    (he : ∀ x : ↥Λ₁, dist (e x : ℝ) (x : ℝ) < C)
    (hfin : ∀ a b : ℝ, (Λ₂ ∩ Set.Icc a b).Finite) (a b : ℝ) :
    (Λ₁ ∩ Set.Icc a b).Finite := by
  rw [← subtype_val_image_mem_Icc]
  refine Set.Finite.image _ ?_
  have hsub2 : ({y : ↥Λ₂ | (y : ℝ) ∈ Set.Icc (a - C) (b + C)}).Finite := by
    rw [← Set.finite_image_iff Subtype.val_injective.injOn, subtype_val_image_mem_Icc]
    exact hfin (a - C) (b + C)
  exact (hsub2.subset (BoundedDistanceEquiv.image_mem_Icc_subset he a b)).of_finite_image
    e.injective.injOn

/-- Interval cardinality bound under a bounded-distance bijection `e : ↥Λ₁ ≃ ↥Λ₂` with bound `C`:
`#(Λ₁ ∩ [a, b]) ≤ #(Λ₂ ∩ [a - C, b + C])`. -/
theorem BoundedDistanceEquiv.ncard_inter_Icc_le {Λ₁ Λ₂ : Set ℝ} {e : ↥Λ₁ ≃ ↥Λ₂} {C : ℝ}
    (he : ∀ x : ↥Λ₁, dist (e x : ℝ) (x : ℝ) < C) {a b : ℝ}
    (hfin : (Λ₂ ∩ Set.Icc (a - C) (b + C)).Finite) :
    (Λ₁ ∩ Set.Icc a b).ncard ≤ (Λ₂ ∩ Set.Icc (a - C) (b + C)).ncard := by
  have hfin2 : ({y : ↥Λ₂ | (y : ℝ) ∈ Set.Icc (a - C) (b + C)}).Finite := by
    rwa [← Set.finite_image_iff Subtype.val_injective.injOn, subtype_val_image_mem_Icc]
  rw [← subtype_val_image_mem_Icc Λ₁ a b, ← subtype_val_image_mem_Icc Λ₂ (a - C) (b + C),
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective {x : ↥Λ₁ | (x : ℝ) ∈ Set.Icc a b} e.injective]
  exact Set.ncard_le_ncard (BoundedDistanceEquiv.image_mem_Icc_subset he a b) hfin2

/-- Bounded-distance equivalent subsets of $\mathbb{R}$ have finite intersections with every
bounded closed interval simultaneously. -/
theorem BoundedDistanceEquiv.finite_inter_Icc_iff {Λ₁ Λ₂ : Set ℝ}
    (h : BoundedDistanceEquiv Λ₁ Λ₂) :
    (∀ a b : ℝ, (Λ₁ ∩ Set.Icc a b).Finite) ↔ (∀ a b : ℝ, (Λ₂ ∩ Set.Icc a b).Finite) := by
  rw [boundedDistanceEquiv_iff] at h
  obtain ⟨e, C, _, he⟩ := h
  refine ⟨fun h1 ↦ finite_inter_Icc_of_bdd_dist e.symm C (fun y ↦ ?_) h1,
    fun h2 ↦ finite_inter_Icc_of_bdd_dist e C he h2⟩
  simpa [dist_comm] using he (e.symm y)

/-- Bounded-distance equivalence preserves one-dimensional uniform density on $\mathbb{R}$. -/
theorem BoundedDistanceEquiv.hasUniformDensityReal {Λ₁ Λ₂ : Set ℝ} {D : ℝ}
    (h : BoundedDistanceEquiv Λ₁ Λ₂) (h₁ : MeasureTheory.HasUniformDensityReal Λ₁ D) :
    MeasureTheory.HasUniformDensityReal Λ₂ D := by
  rw [MeasureTheory.hasUniformDensityReal_iff]
  have hD_nonneg : 0 ≤ D := h₁.nonneg
  rw [MeasureTheory.hasUniformDensityReal_iff] at h₁
  have hfin1 : ∀ a b : ℝ, (Λ₁ ∩ Set.Icc a b).Finite := fun a b ↦ by
    obtain ⟨R, _, hR'⟩ := h₁ 1 zero_lt_one
    have hab : Set.Icc a b ⊆ Set.Icc a (a + max R (b - a)) :=
      Set.Icc_subset_Icc_right (by linarith [le_max_right R (b - a)])
    exact (hR' (max R (b - a)) (le_max_left R (b - a)) a).1.subset
      (Set.inter_subset_inter_right Λ₁ hab)
  have hfin2 : ∀ a b : ℝ, (Λ₂ ∩ Set.Icc a b).Finite := h.finite_inter_Icc_iff.mp hfin1
  rw [boundedDistanceEquiv_iff] at h
  obtain ⟨e, C, hC, he⟩ := h
  intro ε hε
  obtain ⟨R₁, _, hR₁'⟩ := h₁ (ε / 2) (half_pos hε)
  let M : ℝ := 4 * C * (D + ε / 2) / ε
  refine ⟨max (max R₁ 1 + 2 * C) M, by positivity, fun r hr x ↦ ?_⟩
  have hR₁r : R₁ ≤ r - 2 * C := by linarith [(le_max_left _ M).trans hr, le_max_left R₁ 1]
  have hr2C : 2 * C + 1 ≤ r := by linarith [(le_max_left _ M).trans hr, le_max_right R₁ 1]
  have hr_pos : 0 < r := by linarith
  have hMr : M ≤ r := (le_max_right _ M).trans hr
  have h2C_bound : (D + ε / 2) * (2 * C / r) ≤ ε / 2 := by
    have hmul : 4 * C * (D + ε / 2) ≤ r * ε := (div_le_iff₀ hε).mp hMr
    rw [← mul_div_assoc, div_le_iff₀ hr_pos]
    linarith
  refine ⟨hfin2 x (x + r), ?_⟩
  have hupp_card :
      ((Λ₂ ∩ Set.Icc x (x + r)).ncard : ℝ) ≤
        ((Λ₁ ∩ Set.Icc (x - C) ((x - C) + (r + 2 * C))).ncard : ℝ) := by
    have hcard := BoundedDistanceEquiv.ncard_inter_Icc_le (e := e.symm) (C := C)
      (fun y ↦ by simpa [dist_comm] using he (e.symm y))
      (a := x) (b := x + r) (hfin1 (x - C) (x + r + C))
    rw [show x - C + (r + 2 * C) = x + r + C by ring]
    exact_mod_cast hcard
  have hlow_card :
      ((Λ₁ ∩ Set.Icc (x + C) ((x + C) + (r - 2 * C))).ncard : ℝ) ≤
        ((Λ₂ ∩ Set.Icc x (x + r)).ncard : ℝ) := by
    have hcard := BoundedDistanceEquiv.ncard_inter_Icc_le he (a := x + C) (b := x + r - C)
      (by
        rw [show x + C - C = x by ring, show x + r - C + C = x + r by ring]
        exact hfin2 x (x + r))
    rw [show x + C - C = x by ring, show x + r - C + C = x + r by ring] at hcard
    rw [show x + C + (r - 2 * C) = x + r - C by ring]
    exact_mod_cast hcard
  have h1_upp :
      ((Λ₁ ∩ Set.Icc (x - C) ((x - C) + (r + 2 * C))).ncard : ℝ) / (r + 2 * C) < D + ε / 2 := by
    linarith [(abs_lt.mp (hR₁' (r + 2 * C) (by linarith) (x - C)).2).2]
  have h1_low :
      D - ε / 2 < ((Λ₁ ∩ Set.Icc (x + C) ((x + C) + (r - 2 * C))).ncard : ℝ) / (r - 2 * C) := by
    linarith [(abs_lt.mp (hR₁' (r - 2 * C) hR₁r (x + C)).2).1]
  have hrp2C : 0 < r + 2 * C := by linarith
  have hrm2C : 0 < r - 2 * C := by linarith
  have hupp_div : ((Λ₂ ∩ Set.Icc x (x + r)).ncard : ℝ) / r < D + ε := by
    have h1 : ((Λ₂ ∩ Set.Icc x (x + r)).ncard : ℝ) / r ≤
        (((Λ₁ ∩ Set.Icc (x - C) ((x - C) + (r + 2 * C))).ncard : ℝ) / (r + 2 * C)) *
          ((r + 2 * C) / r) := by
      rw [div_mul_div_cancel₀ hrp2C.ne']
      exact div_le_div_of_nonneg_right hupp_card hr_pos.le
    have h2 : (((Λ₁ ∩ Set.Icc (x - C) ((x - C) + (r + 2 * C))).ncard : ℝ) / (r + 2 * C)) *
        ((r + 2 * C) / r) < (D + ε / 2) * ((r + 2 * C) / r) :=
      mul_lt_mul_of_pos_right h1_upp (div_pos hrp2C hr_pos)
    have h3 : (D + ε / 2) * ((r + 2 * C) / r) = D + ε / 2 + (D + ε / 2) * (2 * C / r) := by
      field_simp [hr_pos.ne']
    linarith
  have hlow_div : D - ε < ((Λ₂ ∩ Set.Icc x (x + r)).ncard : ℝ) / r := by
    have h1 : (((Λ₁ ∩ Set.Icc (x + C) ((x + C) + (r - 2 * C))).ncard : ℝ) / (r - 2 * C)) *
        ((r - 2 * C) / r) ≤ ((Λ₂ ∩ Set.Icc x (x + r)).ncard : ℝ) / r := by
      rw [div_mul_div_cancel₀ hrm2C.ne']
      exact div_le_div_of_nonneg_right hlow_card hr_pos.le
    have h2 : (D - ε / 2) * ((r - 2 * C) / r) <
        (((Λ₁ ∩ Set.Icc (x + C) ((x + C) + (r - 2 * C))).ncard : ℝ) / (r - 2 * C)) *
          ((r - 2 * C) / r) :=
      mul_lt_mul_of_pos_right h1_low (div_pos hrm2C hr_pos)
    have h3 : (D - ε / 2) * ((r - 2 * C) / r) = D - ε / 2 - (D - ε / 2) * (2 * C / r) := by
      field_simp [hr_pos.ne']
    have h4 : (D - ε / 2) * (2 * C / r) ≤ (D + ε / 2) * (2 * C / r) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_pos (by linarith) hr_pos).le
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Invariance equivalence of `MeasureTheory.HasUniformDensityReal` under bounded-distance
equivalence. -/
theorem BoundedDistanceEquiv.hasUniformDensityReal_iff {Λ₁ Λ₂ : Set ℝ}
    (h : BoundedDistanceEquiv Λ₁ Λ₂) (D : ℝ) :
    MeasureTheory.HasUniformDensityReal Λ₁ D ↔ MeasureTheory.HasUniformDensityReal Λ₂ D :=
  ⟨h.hasUniformDensityReal, h.symm.hasUniformDensityReal⟩

/-- Invariance of `MeasureTheory.IsUniformlyDistributedReal` under bounded-distance equivalence. -/
theorem BoundedDistanceEquiv.isUniformlyDistributedReal_iff {Λ₁ Λ₂ : Set ℝ}
    (h : BoundedDistanceEquiv Λ₁ Λ₂) :
    MeasureTheory.IsUniformlyDistributedReal Λ₁ ↔ MeasureTheory.IsUniformlyDistributedReal Λ₂ := by
  simp only [MeasureTheory.isUniformlyDistributedReal_iff]
  exact exists_congr fun D ↦ h.hasUniformDensityReal_iff D

/-- Bounded-distance equivalent subsets of $\mathbb{R}$ have equal `uniformDensityReal`. -/
theorem BoundedDistanceEquiv.uniformDensityReal_eq {Λ₁ Λ₂ : Set ℝ}
    (h : BoundedDistanceEquiv Λ₁ Λ₂) :
    MeasureTheory.uniformDensityReal Λ₁ = MeasureTheory.uniformDensityReal Λ₂ := by
  by_cases hud : MeasureTheory.IsUniformlyDistributedReal Λ₁
  · have h1 := hud.hasUniformDensityReal_uniformDensityReal
    have h2 := h.hasUniformDensityReal h1
    exact h2.uniformDensityReal_eq.symm
  · have hud2 : ¬ MeasureTheory.IsUniformlyDistributedReal Λ₂ := by
      rwa [← h.isUniformlyDistributedReal_iff]
    rw [MeasureTheory.uniformDensityReal_def, MeasureTheory.uniformDensityReal_def]
    split_ifs
    rfl

end UniformDensityInvariance

/-! ### 3. Scaled 1D Integer Lattice and Canonical Delone Structure -/

section ScaledIntLattice

/-- The scaled one-dimensional integer lattice $\alpha\mathbb{Z} = \{\alpha k \mid k \in
\mathbb{Z}\}$ in $\mathbb{R}$. -/
def scaledIntLattice (α : ℝ) : Set ℝ :=
  Set.range (fun k : ℤ ↦ α * (k : ℝ))

/-- Definitional unfolding of `Delone.scaledIntLattice`. -/
theorem scaledIntLattice_def (α : ℝ) :
    scaledIntLattice α = Set.range (fun k : ℤ ↦ α * (k : ℝ)) := by
  rw [scaledIntLattice]

/-- Membership criterion for `Delone.scaledIntLattice`. -/
@[simp, grind =]
theorem mem_scaledIntLattice_iff {α x : ℝ} :
    x ∈ scaledIntLattice α ↔ ∃ k : ℤ, α * (k : ℝ) = x := by
  rw [scaledIntLattice, Set.mem_range]

/-- For $\alpha > 0$, `scaledIntLattice α` is $(\alpha / 2)$-separated in $\mathbb{R}$. -/
theorem isSeparated_scaledIntLattice {α : ℝ} (hα : 0 < α) :
    IsSeparated (NNReal.mk (α / 2) (by positivity) : ℝ≥0∞) (scaledIntLattice α) := by
  intro x hx y hy hne
  obtain ⟨k₁, rfl⟩ := mem_scaledIntLattice_iff.mp hx
  obtain ⟨k₂, rfl⟩ := mem_scaledIntLattice_iff.mp hy
  have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (fun k : ℤ ↦ α * (k : ℝ)) h)
  have h1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  have hdist : α ≤ dist (α * (k₁ : ℝ)) (α * (k₂ : ℝ)) := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hα]
    nlinarith
  have hlt : α / 2 < dist (α * (k₁ : ℝ)) (α * (k₂ : ℝ)) := by linarith
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
  exact hlt

/-- For $\alpha > 0$, `scaledIntLattice α` is an $\alpha$-cover of $\mathbb{R}$. -/
theorem isCover_scaledIntLattice {α : ℝ} (hα : 0 < α) :
    IsCover (NNReal.mk α hα.le) .univ (scaledIntLattice α) := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  intro x _
  refine Set.mem_iUnion₂.mpr ⟨α * (⌊x / α⌋ : ℝ), mem_scaledIntLattice_iff.mpr ⟨⌊x / α⌋, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hlo : α * (⌊x / α⌋ : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_left (Int.floor_le (x / α)) hα.le
    rwa [mul_div_cancel₀ x hα.ne'] at this
  have hhi : x < α * ((⌊x / α⌋ : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / α)) hα
    rwa [mul_div_cancel₀ x hα.ne'] at this
  change |x - α * (⌊x / α⌋ : ℝ)| ≤ α
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Canonical `Delone.DeloneSet ℝ` structure on `scaledIntLattice α` for `α > 0`, with packing
radius $\alpha / 2$ and covering radius $\alpha$. -/
noncomputable def scaledIntDeloneSet (α : ℝ) (hα : 0 < α) : DeloneSet ℝ where
  carrier := scaledIntLattice α
  packingRadius := NNReal.mk (α / 2) (by positivity)
  packingRadius_pos := by exact_mod_cast half_pos hα
  isSeparated_packingRadius := isSeparated_scaledIntLattice hα
  coveringRadius := NNReal.mk α hα.le
  coveringRadius_pos := by exact_mod_cast hα
  isCover_coveringRadius := isCover_scaledIntLattice hα

/-- Underlying set of `Delone.scaledIntDeloneSet`. -/
@[simp]
theorem coe_scaledIntDeloneSet (α : ℝ) (hα : 0 < α) :
    (scaledIntDeloneSet α hα : Set ℝ) = scaledIntLattice α := by
  rw [scaledIntDeloneSet]
  rfl

/-- For $\alpha > 0$, `scaledIntLattice α` has uniform density $\alpha^{-1}$ on $\mathbb{R}$. -/
theorem hasUniformDensityReal_scaledIntLattice {α : ℝ} (hα : 0 < α) :
    MeasureTheory.HasUniformDensityReal (scaledIntLattice α) α⁻¹ := by
  have heq : scaledIntLattice α = {x : ℝ | ∃ k : ℤ, x = α * k} := by
    ext x; simp [eq_comm]
  rw [heq]
  exact MeasureTheory.hasUniformDensityReal_mul_int hα

private lemma scaledIntLattice_inter_Icc_eq (α : ℝ) (hα : 0 < α) (a b : ℝ) :
    scaledIntLattice α ∩ Set.Icc a b =
      (fun k : ℤ ↦ α * (k : ℝ)) '' (Finset.Icc ⌈a / α⌉ ⌊b / α⌋ : Set ℤ) := by
  ext y
  simp only [Set.mem_inter_iff, mem_scaledIntLattice_iff, Set.mem_Icc, Set.mem_image,
    Finset.mem_coe, Finset.mem_Icc]
  refine ⟨fun ⟨⟨k, hy⟩, ha, hb⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ?_⟩ <;> subst hy
  · exact ⟨k, ⟨Int.ceil_le.mpr ((div_le_iff₀' hα).mpr ha),
      Int.le_floor.mpr ((le_div_iff₀' hα).mpr hb)⟩, rfl⟩
  · exact ⟨⟨k, rfl⟩, (div_le_iff₀' hα).mp (Int.ceil_le.mp hk.1),
      (le_div_iff₀' hα).mp (Int.le_floor.mp hk.2)⟩

/-- For $\alpha > 0$, every bounded closed interval meets `scaledIntLattice α` finitely. -/
theorem finite_scaledIntLattice_inter_Icc {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    (scaledIntLattice α ∩ Set.Icc a b).Finite := by
  rw [scaledIntLattice_inter_Icc_eq α hα a b]
  exact (Finset.finite_toSet _).image _

/-- Exact discrepancy bound for `scaledIntLattice α` ($\alpha > 0$) on any closed interval
$[a, b]$ with $a \le b$: $|\#(\alpha\mathbb{Z} \cap [a, b]) - (b - a)/\alpha| \le 1$. -/
theorem abs_ncard_scaledIntLattice_inter_Icc_sub_le {α : ℝ} (hα : 0 < α) {a b : ℝ} (hab : a ≤ b) :
    |((scaledIntLattice α ∩ Set.Icc a b).ncard : ℝ) - (b - a) / α| ≤ 1 := by
  rw [scaledIntLattice_inter_Icc_eq α hα a b,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ Int.cast_injective (mul_left_cancel₀ hα.ne' h)),
    Set.ncard_coe_finset]
  have hlt : (⌈a / α⌉ : ℝ) < ((⌊b / α⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    have hdiv : a / α ≤ b / α := div_le_div_of_nonneg_right hab hα.le
    linarith [Int.ceil_lt_add_one (a / α), Int.sub_one_lt_floor (b / α)]
  have hle : ⌈a / α⌉ ≤ ⌊b / α⌋ + 1 := by
    have := Int.cast_lt (R := ℝ).mp hlt
    omega
  have hc : (((Finset.Icc ⌈a / α⌉ ⌊b / α⌋).card : ℕ) : ℝ) =
      (⌊b / α⌋ : ℝ) + 1 - (⌈a / α⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a / α⌉ ⌊b / α⌋ hle
  rw [hc]
  have hsub : (b - a) / α = b / α - a / α := by ring
  rw [hsub]
  exact abs_le.mpr
    ⟨by linarith [Int.sub_one_lt_floor (b / α), Int.ceil_lt_add_one (a / α)],
      by linarith [Int.floor_le (b / α), Int.le_ceil (a / α)]⟩

/-- For $\alpha > 0$, `MeasureTheory.uniformDensityReal (scaledIntLattice α) = α⁻¹`. -/
@[simp]
theorem uniformDensityReal_scaledIntLattice {α : ℝ} (hα : 0 < α) :
    MeasureTheory.uniformDensityReal (scaledIntLattice α) = α⁻¹ :=
  (hasUniformDensityReal_scaledIntLattice hα).uniformDensityReal_eq

end ScaledIntLattice

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: $\mathbb{Z}$ and $\frac{1}{2} + \mathbb{Z}$ are bounded-distance equivalent
in $\mathbb{R}$. -/
theorem boundedDistanceEquiv_scaledIntLattice_one_half_vadd :
    BoundedDistanceEquiv (scaledIntLattice 1) ((1 / 2 : ℝ) +ᵥ scaledIntLattice 1) :=
  boundedDistanceEquiv_vadd (1 / 2 : ℝ) (scaledIntLattice 1)

/-- Negative witness: $\mathbb{Z}$ and $2\mathbb{Z}$ are not bounded-distance equivalent in
$\mathbb{R}$, as they have distinct uniform densities $1$ and $1/2$. -/
theorem not_boundedDistanceEquiv_scaledIntLattice_one_two :
    ¬ BoundedDistanceEquiv (scaledIntLattice 1) (scaledIntLattice 2) := by
  intro h
  have h1 := hasUniformDensityReal_scaledIntLattice zero_lt_one
  have h2 := h.symm.hasUniformDensityReal (hasUniformDensityReal_scaledIntLattice two_pos)
  have heq := h1.unique h2
  norm_num at heq

end Witnesses

end Delone
