/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import PaperLib.NumberTheory.FaltingsMordell.MumfordGap

/-!
# Vojta–Bombieri Cone Bounds, Uniform Large-Point Finiteness, and Abel–Jacobi Descent

This module formalizes the Euclidean Diophantine-approximation cone bound introduced by Vojta
(1991) and simplified by Bombieri (1990) (`PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded`),
proves Bombieri–Vojta uniform quantitative finiteness of large points without Northcott
(`PaperLib.NumberTheory.EllipticCurve.exists_uniform_natCard_norm_ge_le`) and full finiteness under
Northcott (`PaperLib.NumberTheory.EllipticCurve.IsMumfordSet.finite_of_isVojtaConeBounded`),
exhibits the bounded-annulus sharpness witness showing that the Vojta cone bound alone cannot bound
large points without Mumford's gap
(`PaperLib.NumberTheory.EllipticCurve.vojta_large_point_infinite_without_mumford`), and deduces the
Abel–Jacobi Mordell–Weil–Mumford–Vojta finiteness principle
(`PaperLib.NumberTheory.EllipticCurve.finite_of_abel_jacobi`) by combining
`PaperLib.NumberTheory.FaltingsMordell.CallSilverman` and
`PaperLib.NumberTheory.FaltingsMordell.MumfordGap`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded`: `(γ, R₁, Λ)`-Vojta large-ratio cone
  bound on a subset `S` of a real inner product space `E`.

## Main results

* `PaperLib.NumberTheory.EllipticCurve.isVojtaConeBounded_def`,
  `PaperLib.NumberTheory.EllipticCurve.isVojtaConeBounded_iff`,
  `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded.inner_lt`,
  `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded.norm_lt_mul`,
  `PaperLib.NumberTheory.EllipticCurve.isVojtaConeBounded_empty`,
  `PaperLib.NumberTheory.EllipticCurve.isVojtaConeBounded_of_subsingleton`,
  `PaperLib.NumberTheory.EllipticCurve.isVojtaConeBounded_singleton`,
  `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded.mono`,
  `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded.mono_params`,
  `PaperLib.NumberTheory.EllipticCurve.LinearIsometry.isVojtaConeBounded_image_iff`,
  `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded.image_linearIsometry`,
  `PaperLib.NumberTheory.EllipticCurve.IsVojtaConeBounded.preimage_linearIsometry`:
  characterizations, monotonicity, and linear-isometry invariance of `IsVojtaConeBounded`.
* `PaperLib.NumberTheory.EllipticCurve.exists_uniform_card_toFinset_norm_ge_max_le`,
  `PaperLib.NumberTheory.EllipticCurve.exists_uniform_threshold_card_toFinset_norm_ge_le`,
  `PaperLib.NumberTheory.EllipticCurve.exists_uniform_card_toFinset_norm_ge_le`,
  `PaperLib.NumberTheory.EllipticCurve.exists_uniform_natCard_norm_ge_max_le`,
  `PaperLib.NumberTheory.EllipticCurve.exists_uniform_threshold_natCard_norm_ge_le`,
  `PaperLib.NumberTheory.EllipticCurve.exists_uniform_natCard_norm_ge_le`,
  `PaperLib.NumberTheory.EllipticCurve.exists_natCard_norm_ge_le`: Bombieri–Vojta uniform
  quantitative finiteness of large points without Northcott, with uniform bound `K` depending solely
  on `(E, θ, γ, Λ)` and `S`-independent threshold `R_star > 0` (explicitly realized by
  `max (mumfordGapThreshold θ c γ) R₁`).
* `PaperLib.NumberTheory.EllipticCurve.IsMumfordSet.finite_of_isVojtaConeBounded`: full finiteness
  of `S` when `S` also has finite norm sublevel sets.
* `PaperLib.NumberTheory.EllipticCurve.isVojtaConeBounded_range_two_add_inv_two_pow_smul`,
  `PaperLib.NumberTheory.EllipticCurve.norm_ge_two_eq_self_range_two_add_inv_two_pow_smul`,
  `PaperLib.NumberTheory.EllipticCurve.infinite_range_two_add_inv_two_pow_smul`,
  `PaperLib.NumberTheory.EllipticCurve.not_isMumfordSet_zero_range_two_add_inv_two_pow_smul`,
  `PaperLib.NumberTheory.EllipticCurve.vojta_large_point_infinite_without_mumford`: necessity of
  Mumford's gap for large-point finiteness (`S₃ = {(2 + 2⁻ⁿ) e₀ | n ∈ ℕ}` in
  `EuclideanSpace ℝ (Fin 2)`).
* `PaperLib.NumberTheory.EllipticCurve.injective_of_inner_eq_abelianNeronTatePairing`,
  `PaperLib.NumberTheory.EllipticCurve.finite_norm_le_range_of_inner_eq_abelianNeronTatePairing`
  (and its subset-of-range variant),
  `PaperLib.NumberTheory.EllipticCurve.finite_set_of_abel_jacobi`,
  `PaperLib.NumberTheory.EllipticCurve.finite_of_abel_jacobi`,
  `PaperLib.NumberTheory.EllipticCurve.finite_of_abel_jacobi_finite_le`: Abel–Jacobi
  Mordell–Weil–Mumford–Vojta finiteness principle.
* `PaperLib.NumberTheory.EllipticCurve.exists_isVojtaConeBounded_euclideanSpace_fin_two`,
  `PaperLib.NumberTheory.EllipticCurve.not_isVojtaConeBounded_range_four_pow_smul`,
  `PaperLib.NumberTheory.EllipticCurve.exists_not_isVojtaConeBounded_euclideanSpace_fin_two`:
  `[Nontrivial]` positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* E. Bombieri, *The Mordell conjecture revisited*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 17
  (1990), 615–640.
* P. Vojta, *Siegel's theorem in the compact case*, Ann. of Math. (2) 133 (1991), 509–548,
  doi:10.2307/2944318.
* D. Mumford, *A remark on Mordell's conjecture*, Amer. J. Math. 87 (1965), 1007–1016,
  doi:10.2307/2373257.
* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*, Compositio Math.
  89 (1993), 163–205.
* [M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*][hindrysilverman00]
  (2000), Graduate Texts in Mathematics 201, Springer-Verlag, New York, Part E, ISBN 0-387-98981-1.

## Tags

Vojta cone bound, Bombieri–Vojta finiteness, Mumford gap principle, Abel–Jacobi descent,
Diophantine geometry
-/

public section

namespace PaperLib.NumberTheory.EllipticCurve

open Height

/-! ### Vojta large-ratio cone bounds -/

section VojtaConeBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `S` of a real inner product space `E` satisfies the `(γ, R₁, Λ)`-Vojta cone bound if
every pair `x, y ∈ S` with `R₁ ≤ ‖x‖` and `Λ * ‖x‖ ≤ ‖y‖` satisfies
`inner ℝ x y < γ * (‖x‖ * ‖y‖)`. -/
def IsVojtaConeBounded (γ R₁ Λ : ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, R₁ ≤ ‖x‖ → Λ * ‖x‖ ≤ ‖y‖ → inner ℝ x y < γ * (‖x‖ * ‖y‖)

/-- Unfolding equation for `IsVojtaConeBounded`. -/
theorem isVojtaConeBounded_def (γ R₁ Λ : ℝ) (S : Set E) :
    IsVojtaConeBounded γ R₁ Λ S =
      (∀ x ∈ S, ∀ y ∈ S, R₁ ≤ ‖x‖ → Λ * ‖x‖ ≤ ‖y‖ → inner ℝ x y < γ * (‖x‖ * ‖y‖)) := by rfl

/-- Characterization of `IsVojtaConeBounded γ R₁ Λ S`. -/
@[grind =]
theorem isVojtaConeBounded_iff {γ R₁ Λ : ℝ} {S : Set E} :
    IsVojtaConeBounded γ R₁ Λ S ↔
      ∀ x ∈ S, ∀ y ∈ S, R₁ ≤ ‖x‖ → Λ * ‖x‖ ≤ ‖y‖ → inner ℝ x y < γ * (‖x‖ * ‖y‖) := Iff.rfl

/-- Extract the strict cosine bound from `IsVojtaConeBounded γ R₁ Λ S`. -/
theorem IsVojtaConeBounded.inner_lt {γ R₁ Λ : ℝ} {S : Set E}
    (hV : IsVojtaConeBounded γ R₁ Λ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hxR : R₁ ≤ ‖x‖) (hyΛ : Λ * ‖x‖ ≤ ‖y‖) :
    inner ℝ x y < γ * (‖x‖ * ‖y‖) :=
  hV x hx y hy hxR hyΛ

/-- Contrapositive norm-ratio bound: if `x, y ∈ S` satisfy `R₁ ≤ ‖x‖` and
`γ * (‖x‖ * ‖y‖) ≤ inner ℝ x y`, then `‖y‖ < Λ * ‖x‖`. -/
theorem IsVojtaConeBounded.norm_lt_mul {γ R₁ Λ : ℝ} {S : Set E}
    (hV : IsVojtaConeBounded γ R₁ Λ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hxR : R₁ ≤ ‖x‖) (hinner : γ * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    ‖y‖ < Λ * ‖x‖ := by
  by_contra hle
  push Not at hle
  exact (hV.inner_lt hx hy hxR hle).not_ge hinner

/-- The empty subset of `E` vacuously satisfies `IsVojtaConeBounded γ R₁ Λ`. -/
@[simp, grind .]
theorem isVojtaConeBounded_empty (γ R₁ Λ : ℝ) : IsVojtaConeBounded γ R₁ Λ (∅ : Set E) :=
  fun _ hx ↦ False.elim hx

/-- Any subsingleton subset of `E` satisfies `IsVojtaConeBounded γ R₁ Λ` whenever `0 < R₁` and
`1 < Λ` (since `‖a‖ < Λ * ‖a‖` rules out `x = y`). -/
theorem isVojtaConeBounded_of_subsingleton {S : Set E} (hS : S.Subsingleton)
    (γ : ℝ) {R₁ Λ : ℝ} (hR₁ : 0 < R₁) (hΛ : 1 < Λ) :
    IsVojtaConeBounded γ R₁ Λ S := by
  intro x hx y hy hxR hyΛ
  rw [← hS hx hy] at hyΛ
  exact False.elim (by nlinarith [hR₁.trans_le hxR])

/-- Every singleton subset `{a}` of `E` satisfies `IsVojtaConeBounded γ R₁ Λ` whenever `0 < R₁` and
`1 < Λ`. -/
@[simp, grind .]
theorem isVojtaConeBounded_singleton (γ : ℝ) {R₁ Λ : ℝ} (hR₁ : 0 < R₁) (hΛ : 1 < Λ) (a : E) :
    IsVojtaConeBounded γ R₁ Λ ({a} : Set E) :=
  isVojtaConeBounded_of_subsingleton Set.subsingleton_singleton γ hR₁ hΛ

/-- `IsVojtaConeBounded γ R₁ Λ` is closed under taking subsets. -/
theorem IsVojtaConeBounded.mono {γ R₁ Λ : ℝ} {S T : Set E}
    (hT : IsVojtaConeBounded γ R₁ Λ T) (hST : S ⊆ T) :
    IsVojtaConeBounded γ R₁ Λ S :=
  fun _ hx _ hy hxR hyΛ ↦ hT.inner_lt (hST hx) (hST hy) hxR hyΛ

/-- Parameter monotonicity of `IsVojtaConeBounded`: increasing the cosine bound `γ`, the norm
threshold `R₁`, or the ratio threshold `Λ` preserves `IsVojtaConeBounded`. -/
theorem IsVojtaConeBounded.mono_params {γ₁ γ₂ R₁ R₂ Λ₁ Λ₂ : ℝ} {S : Set E}
    (hS : IsVojtaConeBounded γ₁ R₁ Λ₁ S) (hγ : γ₁ ≤ γ₂) (hR : R₁ ≤ R₂) (hΛ : Λ₁ ≤ Λ₂) :
    IsVojtaConeBounded γ₂ R₂ Λ₂ S := by
  intro x hx y hy hxR hyΛ
  have hxR₁ : R₁ ≤ ‖x‖ := hR.trans hxR
  have hyΛ₁ : Λ₁ * ‖x‖ ≤ ‖y‖ := (mul_le_mul_of_nonneg_right hΛ (norm_nonneg x)).trans hyΛ
  exact (hS.inner_lt hx hy hxR₁ hyΛ₁).trans_le
    (mul_le_mul_of_nonneg_right hγ (mul_nonneg (norm_nonneg x) (norm_nonneg y)))

end VojtaConeBound

namespace LinearIsometry

section VojtaConeBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear isometry `f : E →ₗᵢ[ℝ] F` preserves `(γ, R₁, Λ)`-Vojta cone bounds in both
directions. -/
@[simp, grind =]
theorem isVojtaConeBounded_image_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) {γ R₁ Λ : ℝ} {S : Set E} :
    IsVojtaConeBounded γ R₁ Λ (f '' S) ↔ IsVojtaConeBounded γ R₁ Λ S := by
  constructor
  · intro hf x hx y hy hxR hyΛ
    have hfxR : R₁ ≤ ‖f x‖ := by rwa [f.norm_map]
    have hfyΛ : Λ * ‖f x‖ ≤ ‖f y‖ := by rwa [f.norm_map, f.norm_map]
    have hlt := hf.inner_lt (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy) hfxR hfyΛ
    rwa [f.inner_map_map, f.norm_map, f.norm_map] at hlt
  · rintro hS _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hfxR hfyΛ
    rw [f.norm_map] at hfxR
    rw [f.norm_map, f.norm_map] at hfyΛ
    rw [f.inner_map_map, f.norm_map, f.norm_map]
    exact hS.inner_lt hx hy hfxR hfyΛ

end VojtaConeBound

end LinearIsometry

section VojtaConeBoundLinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward transport of `IsVojtaConeBounded` along a linear isometry `f : E →ₗᵢ[ℝ] F`. -/
theorem IsVojtaConeBounded.image_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ R₁ Λ : ℝ} {S : Set E} (hS : IsVojtaConeBounded γ R₁ Λ S) (f : E →ₗᵢ[ℝ] F) :
    IsVojtaConeBounded γ R₁ Λ (f '' S) :=
  (LinearIsometry.isVojtaConeBounded_image_iff f).mpr hS

/-- Pullback of `IsVojtaConeBounded` along a linear isometry `f : E →ₗᵢ[ℝ] F`. -/
theorem IsVojtaConeBounded.preimage_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ R₁ Λ : ℝ} {T : Set F} (hT : IsVojtaConeBounded γ R₁ Λ T) (f : E →ₗᵢ[ℝ] F) :
    IsVojtaConeBounded γ R₁ Λ (f ⁻¹' T) := by
  rw [← LinearIsometry.isVojtaConeBounded_image_iff f]
  exact hT.mono (Set.image_preimage_subset f T)

end VojtaConeBoundLinearIsometry

/-! ### Bombieri–Vojta large-point finiteness -/

section BombieriVojtaFiniteness

private lemma finite_and_toFinset_card_le_of_forall_finset {α : Type*} {A : Set α} {M : ℕ}
    (hA : ∀ F : Finset α, (F : Set α) ⊆ A → F.card ≤ M) :
    ∃ hfin : A.Finite, hfin.toFinset.card ≤ M := by
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨F, hFA, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have hle := hA F hFA
    omega
  exact ⟨hfin, hA hfin.toFinset (by simp)⟩

private lemma single_cone_finite_card_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ c γ R₁ Λ : ℝ} {S C : Set E} {M : ℕ}
    (hS : IsMumfordSet θ c S) (hV : IsVojtaConeBounded γ R₁ Λ S)
    (hθ : 0 ≤ θ) (hγ : 2 * θ < γ) (hR₁ : 0 < R₁)
    (hM_pos : 0 < M) (hM : Λ < mumfordGapFactor θ γ ^ M)
    (hcone : ∀ x ∈ C, ∀ y ∈ C, γ * (‖x‖ * ‖y‖) ≤ inner ℝ x y) :
    let R_star : ℝ := max (mumfordGapThreshold θ c γ) R₁
    ∃ hfin : ({x ∈ S | R_star ≤ ‖x‖} ∩ C).Finite, hfin.toFinset.card ≤ M := by
  let R₀ : ℝ := mumfordGapThreshold θ c γ
  let R_star : ℝ := max R₀ R₁
  let ρ : ℝ := mumfordGapFactor θ γ
  have hρ_gt : 1 < ρ := one_lt_mumfordGapFactor hθ hγ
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le hR₁ (le_max_right R₀ R₁)
  let A : Set E := {x ∈ S | R_star ≤ ‖x‖} ∩ C
  by_cases hAne : A.Nonempty
  · -- Step 1: Extract an almost-minimal-norm witness `x_star ∈ A` using `L < ρ * L`.
    have himg_ne : ((fun x : E ↦ ‖x‖) '' A).Nonempty := hAne.image _
    have himg_bdd : BddBelow ((fun x : E ↦ ‖x‖) '' A) := by
      refine ⟨R_star, ?_⟩
      rintro _ ⟨x, ⟨⟨-, hxR⟩, -⟩, rfl⟩
      exact hxR
    let L : ℝ := sInf ((fun x : E ↦ ‖x‖) '' A)
    have hR_le_L : R_star ≤ L := by
      refine le_csInf himg_ne ?_
      rintro _ ⟨x, ⟨⟨-, hxR⟩, -⟩, rfl⟩
      exact hxR
    have hL_pos : 0 < L := hR_star_pos.trans_le hR_le_L
    have hL_lt : L < ρ * L := by nlinarith [hρ_gt, hL_pos]
    obtain ⟨_, ⟨x_star, hx_star_A, rfl⟩, hx_star_lt⟩ := exists_lt_of_csInf_lt himg_ne hL_lt
    have hx_star_S : x_star ∈ S := hx_star_A.1.1
    have hx_star_R : R_star ≤ ‖x_star‖ := hx_star_A.1.2
    have hx_star_C : x_star ∈ C := hx_star_A.2
    have hx_star_pos : 0 < ‖x_star‖ := hR_star_pos.trans_le hx_star_R
    have hx_star_R₀ : R₀ ≤ ‖x_star‖ := (le_max_left R₀ R₁).trans hx_star_R
    have hx_star_R₁ : R₁ ≤ ‖x_star‖ := (le_max_right R₀ R₁).trans hx_star_R
    -- Step 2: Bound every `y ∈ A` between `‖x_star‖` (by Mumford gap) and `Λ * ‖x_star‖`
    -- (by Vojta).
    have hmin_norm : ∀ y ∈ A, ‖x_star‖ ≤ ‖y‖ := by
      intro y hyA
      by_contra hlt
      push Not at hlt
      have hyx_ne : y ≠ x_star := fun heq ↦ hlt.ne (congrArg norm heq)
      have hy_L : L ≤ ‖y‖ := csInf_le himg_bdd ⟨y, hyA, rfl⟩
      have hy_R₀ : R₀ ≤ ‖y‖ := (le_max_left R₀ R₁).trans hyA.1.2
      have hgap : ρ * ‖y‖ ≤ ‖x_star‖ :=
        hS.mumfordGapFactor_mul_norm_le hθ hγ hyA.1.1 hx_star_S hyx_ne hy_R₀ hlt.le
          (hcone y hyA.2 x_star hx_star_C)
      nlinarith
    have hmax_norm : ∀ y ∈ A, ‖y‖ ≤ Λ * ‖x_star‖ := fun y hyA ↦
      (hV.norm_lt_mul hx_star_S hyA.1.1 hx_star_R₁ (hcone x_star hx_star_C y hyA.2)).le
    -- Step 3: Bound every finite subset `F ⊆ A` by exponential norm growth in the narrow cone.
    refine finite_and_toFinset_card_le_of_forall_finset fun F hFA ↦ ?_
    by_cases hFne : F.Nonempty
    · by_cases hF1 : F.card = 1
      · exact hF1 ▸ hM_pos
      · have hFS : (F : Set E) ⊆ S := fun y hy ↦ (hFA hy).1.1
        have hFB : ∀ y ∈ F, ‖x_star‖ ≤ ‖y‖ ∧ ‖y‖ ≤ Λ * ‖x_star‖ :=
          fun y hy ↦ ⟨hmin_norm y (hFA hy), hmax_norm y (hFA hy)⟩
        have hFcone : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → γ * (‖x‖ * ‖y‖) ≤ inner ℝ x y :=
          fun x hx y hy _ ↦ hcone x (hFA hx).2 y (hFA hy).2
        have hpow : ρ ^ (F.card - 1) * ‖x_star‖ ≤ Λ * ‖x_star‖ :=
          hS.mumfordGapFactor_pow_card_sub_one_mul_le hθ hγ hFne hFS hx_star_R₀ hFB hFcone
        have hpow_le : ρ ^ (F.card - 1) ≤ Λ := le_of_mul_le_mul_right hpow hx_star_pos
        have hpow_lt : ρ ^ (F.card - 1) < ρ ^ M := hpow_le.trans_lt hM
        have hexp_lt : F.card - 1 < M := (pow_lt_pow_iff_right₀ hρ_gt).mp hpow_lt
        have hcard_pos : 1 ≤ F.card := Finset.card_pos.mpr hFne
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]
      exact Nat.zero_le M
  · change ∃ hfin : A.Finite, hfin.toFinset.card ≤ M
    rw [Set.not_nonempty_iff_eq_empty.mp hAne]
    exact ⟨Set.finite_empty, by simp⟩

/-- **Explicit-Threshold Bombieri–Vojta Quantitative Finiteness of Large Points (`Finset.card`
form)**. Let `E` be a finite-dimensional real inner product space, and let `0 ≤ θ`, `2 * θ < γ`,
`γ < 1`, and `1 < Λ`. There exists a uniform nonnegative integer `K` depending only on
`(E, θ, γ, Λ)` — and completely independent of `c`, `R₁`, and `S` — such that for every `c : ℝ`,
every `R₁ > 0`, and every `(θ, c)`-Mumford and `(γ, R₁, Λ)`-Vojta cone-bounded subset `S ⊆ E`,
at the explicit `S`-independent threshold `max (mumfordGapThreshold θ c γ) R₁` there exists a
finiteness proof `hfin : {x ∈ S | max (mumfordGapThreshold θ c γ) R₁ ≤ ‖x‖}.Finite` satisfying
`hfin.toFinset.card ≤ K`. -/
theorem exists_uniform_card_toFinset_norm_ge_max_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c R₁ : ℝ), 0 < R₁ → ∀ (S : Set E),
      IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
        ∃ hfin : {x ∈ S | max (mumfordGapThreshold θ c γ) R₁ ≤ ‖x‖}.Finite,
          hfin.toFinset.card ≤ K := by
  classical
  have hρ : 1 < mumfordGapFactor θ γ := one_lt_mumfordGapFactor hθ hγ₁
  obtain ⟨N, C, hcover, hcone⟩ := exists_finite_cone_cover E hγ₂
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt Λ hρ
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hM
    linarith [hΛ, hM]
  refine ⟨N * M, fun c R₁ hR₁ S hS hV ↦ ?_⟩
  let R_star : ℝ := max (mumfordGapThreshold θ c γ) R₁
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le hR₁ (le_max_right _ _)
  have hpart : ∀ i : Fin N,
      ∃ hfin : ({x ∈ S | R_star ≤ ‖x‖} ∩ C i).Finite, hfin.toFinset.card ≤ M :=
    fun i ↦ single_cone_finite_card_le hS hV hθ hγ₁ hR₁ hM_pos hM (hcone i)
  choose hfin_i hcard_i using hpart
  have hsub_union : {x ∈ S | R_star ≤ ‖x‖} ⊆ ⋃ i : Fin N, ({x ∈ S | R_star ≤ ‖x‖} ∩ C i) := by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hR_star_pos.trans_le hx.2).ne'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx0)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  have hfin_all : {x ∈ S | R_star ≤ ‖x‖}.Finite :=
    (Set.finite_iUnion hfin_i).subset hsub_union
  refine ⟨hfin_all, ?_⟩
  have hfinset_sub :
      hfin_all.toFinset ⊆ Finset.univ.biUnion fun i : Fin N ↦ (hfin_i i).toFinset := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub_union (hfin_all.mem_toFinset.mp hx))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hfin_i i).mem_toFinset.mpr hi⟩
  calc
    hfin_all.toFinset.card
      ≤ (Finset.univ.biUnion fun i : Fin N ↦ (hfin_i i).toFinset).card :=
        Finset.card_le_card hfinset_sub
    _ ≤ ∑ i : Fin N, (hfin_i i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ ↦ hcard_i i
    _ = N * M := by simp

/-- **Bombieri–Vojta Uniform Quantitative Finiteness of Large Points (`Finset.card` form with
`S`-independent threshold)**. Let `E` be a finite-dimensional real inner product space, and let
`0 ≤ θ`, `2 * θ < γ`, `γ < 1`, and `1 < Λ`. There exists a uniform nonnegative integer `K` depending
only on `(E, θ, γ, Λ)` — and completely independent of `c`, `R₁`, and `S` — such that for every
`c : ℝ` and every `R₁ > 0`, there exists a norm threshold `R_star > 0` depending only on
`(θ, c, γ, R₁)` (and independent of `S`) such that every `(θ, c)`-Mumford and
`(γ, R₁, Λ)`-Vojta cone-bounded subset `S ⊆ E` admits a finiteness proof
`hfin : {x ∈ S | R_star ≤ ‖x‖}.Finite` satisfying `hfin.toFinset.card ≤ K`. -/
theorem exists_uniform_threshold_card_toFinset_norm_ge_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c R₁ : ℝ), 0 < R₁ →
      ∃ R_star : ℝ, 0 < R_star ∧
        ∀ (S : Set E), IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
          ∃ hfin : {x ∈ S | R_star ≤ ‖x‖}.Finite, hfin.toFinset.card ≤ K := by
  obtain ⟨K, hK⟩ := exists_uniform_card_toFinset_norm_ge_max_le E hθ hγ₁ hγ₂ hΛ
  exact ⟨K, fun c R₁ hR₁ ↦ ⟨max (mumfordGapThreshold θ c γ) R₁,
    lt_of_lt_of_le hR₁ (le_max_right _ _), hK c R₁ hR₁⟩⟩

/-- **Bombieri–Vojta Uniform Quantitative Finiteness of Large Points (`Finset.card` form)**.
Let `E` be a finite-dimensional real inner product space, and let `0 ≤ θ`, `2 * θ < γ`, `γ < 1`,
and `1 < Λ`. There exists a uniform nonnegative integer `K` depending only on `(E, θ, γ, Λ)` — and
completely independent of `c`, `R₁`, and `S` — such that for every `c : ℝ`, every `R₁ > 0`, and
every `(θ, c)`-Mumford and `(γ, R₁, Λ)`-Vojta cone-bounded subset `S ⊆ E`, there exists `R_star > 0`
together with a finiteness proof `hfin : {x ∈ S | R_star ≤ ‖x‖}.Finite` satisfying
`hfin.toFinset.card ≤ K`. -/
theorem exists_uniform_card_toFinset_norm_ge_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c R₁ : ℝ), 0 < R₁ → ∀ (S : Set E),
      IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
        ∃ R_star : ℝ, 0 < R_star ∧
          ∃ hfin : {x ∈ S | R_star ≤ ‖x‖}.Finite, hfin.toFinset.card ≤ K := by
  obtain ⟨K, hK⟩ := exists_uniform_threshold_card_toFinset_norm_ge_le E hθ hγ₁ hγ₂ hΛ
  refine ⟨K, fun c R₁ hR₁ S hS hV ↦ ?_⟩
  obtain ⟨R_star, hR_pos, hAll⟩ := hK c R₁ hR₁
  exact ⟨R_star, hR_pos, hAll S hS hV⟩

/-- **Explicit-Threshold Bombieri–Vojta Quantitative Finiteness of Large Points (`Nat.card`
form)**. Let `E` be a finite-dimensional real inner product space, and let `0 ≤ θ`, `2 * θ < γ`,
`γ < 1`, and `1 < Λ`. There exists a uniform nonnegative integer `K` depending only on
`(E, θ, γ, Λ)` — and completely independent of `c`, `R₁`, and `S` — such that for every `c : ℝ`,
every `R₁ > 0`, and every `(θ, c)`-Mumford and `(γ, R₁, Λ)`-Vojta cone-bounded subset `S ⊆ E`,
at the explicit `S`-independent threshold `max (mumfordGapThreshold θ c γ) R₁` the large-norm
locus is finite and satisfies
`Nat.card {x : E // x ∈ S ∧ max (mumfordGapThreshold θ c γ) R₁ ≤ ‖x‖} ≤ K`. -/
theorem exists_uniform_natCard_norm_ge_max_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c R₁ : ℝ), 0 < R₁ → ∀ (S : Set E),
      IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
        {x ∈ S | max (mumfordGapThreshold θ c γ) R₁ ≤ ‖x‖}.Finite ∧
          Nat.card {x : E // x ∈ S ∧ max (mumfordGapThreshold θ c γ) R₁ ≤ ‖x‖} ≤ K := by
  obtain ⟨K, hK⟩ := exists_uniform_card_toFinset_norm_ge_max_le E hθ hγ₁ hγ₂ hΛ
  refine ⟨K, fun c R₁ hR₁ S hS hV ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hK c R₁ hR₁ S hS hV
  exact ⟨hfin, (Nat.card_eq_card_finite_toFinset hfin).trans_le hcard⟩

/-- **Bombieri–Vojta Uniform Quantitative Finiteness of Large Points (`Nat.card` form with
`S`-independent threshold)**. Let `E` be a finite-dimensional real inner product space, and let
`0 ≤ θ`, `2 * θ < γ`, `γ < 1`, and `1 < Λ`. There exists a uniform nonnegative integer `K` depending
only on `(E, θ, γ, Λ)` — and completely independent of `c`, `R₁`, and `S` — such that for every
`c : ℝ` and every `R₁ > 0`, there exists a norm threshold `R_star > 0` depending only on
`(θ, c, γ, R₁)` (and independent of `S`) such that for every `(θ, c)`-Mumford and
`(γ, R₁, Λ)`-Vojta cone-bounded subset `S ⊆ E`, `{x ∈ S | R_star ≤ ‖x‖}` is finite and satisfies
`Nat.card {x : E // x ∈ S ∧ R_star ≤ ‖x‖} ≤ K`. -/
theorem exists_uniform_threshold_natCard_norm_ge_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c R₁ : ℝ), 0 < R₁ →
      ∃ R_star : ℝ, 0 < R_star ∧
        ∀ (S : Set E), IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
          {x ∈ S | R_star ≤ ‖x‖}.Finite ∧
            Nat.card {x : E // x ∈ S ∧ R_star ≤ ‖x‖} ≤ K := by
  obtain ⟨K, hK⟩ := exists_uniform_threshold_card_toFinset_norm_ge_le E hθ hγ₁ hγ₂ hΛ
  refine ⟨K, fun c R₁ hR₁ ↦ ?_⟩
  obtain ⟨R_star, hR_pos, hAll⟩ := hK c R₁ hR₁
  refine ⟨R_star, hR_pos, fun S hS hV ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hAll S hS hV
  exact ⟨hfin, (Nat.card_eq_card_finite_toFinset hfin).trans_le hcard⟩

/-- **Bombieri–Vojta Uniform Quantitative Finiteness of Large Points (`Nat.card` form)**.
Let `E` be a finite-dimensional real inner product space, and let `0 ≤ θ`, `2 * θ < γ`, `γ < 1`,
and `1 < Λ`. There exists a uniform nonnegative integer `K` depending only on `(E, θ, γ, Λ)` — and
completely independent of `c`, `R₁`, and `S` — such that for every `c : ℝ`, every `R₁ > 0`, and
every `(θ, c)`-Mumford and `(γ, R₁, Λ)`-Vojta cone-bounded subset `S ⊆ E`, there exists `R_star > 0`
for which `{x ∈ S | R_star ≤ ‖x‖}` is finite and
`Nat.card {x : E // x ∈ S ∧ R_star ≤ ‖x‖} ≤ K`. -/
theorem exists_uniform_natCard_norm_ge_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c R₁ : ℝ), 0 < R₁ → ∀ (S : Set E),
      IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
        ∃ R_star : ℝ, 0 < R_star ∧ {x ∈ S | R_star ≤ ‖x‖}.Finite ∧
          Nat.card {x : E // x ∈ S ∧ R_star ≤ ‖x‖} ≤ K := by
  obtain ⟨K, hK⟩ := exists_uniform_threshold_natCard_norm_ge_le E hθ hγ₁ hγ₂ hΛ
  refine ⟨K, fun c R₁ hR₁ S hS hV ↦ ?_⟩
  obtain ⟨R_star, hR_pos, hAll⟩ := hK c R₁ hR₁
  exact ⟨R_star, hR_pos, hAll S hS hV⟩

/-- Specialization of `exists_uniform_natCard_norm_ge_le` fixing `R₁ > 0` outside `∃ K : ℕ`
while retaining independence of `c` and `S`. -/
theorem exists_natCard_norm_ge_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ γ R₁ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hR₁ : 0 < R₁) (hΛ : 1 < Λ) :
    ∃ K : ℕ, ∀ (c : ℝ) (S : Set E),
      IsMumfordSet θ c S → IsVojtaConeBounded γ R₁ Λ S →
        ∃ R_star : ℝ, 0 < R_star ∧ {x ∈ S | R_star ≤ ‖x‖}.Finite ∧
          Nat.card {x : E // x ∈ S ∧ R_star ≤ ‖x‖} ≤ K := by
  obtain ⟨K, hK⟩ := exists_uniform_natCard_norm_ge_le E hθ hγ₁ hγ₂ hΛ
  exact ⟨K, fun c S hS hV ↦ hK c R₁ hR₁ S hS hV⟩

/-- **Full Finiteness under Northcott**. In a finite-dimensional real inner product space `E`, if
`S ⊆ E` satisfies `IsMumfordSet θ c S` and `IsVojtaConeBounded γ R₁ Λ S` with `0 ≤ θ`, `2 * θ < γ`,
`γ < 1`, `0 < R₁`, and `1 < Λ`, and every norm sublevel set `{x ∈ S | ‖x‖ ≤ R}` is finite, then `S`
itself is finite. -/
theorem IsMumfordSet.finite_of_isVojtaConeBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ c γ R₁ Λ : ℝ} {S : Set E} (hS : IsMumfordSet θ c S) (hV : IsVojtaConeBounded γ R₁ Λ S)
    (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hR₁ : 0 < R₁) (hΛ : 1 < Λ)
    (hfin_le : ∀ R : ℝ, {x ∈ S | ‖x‖ ≤ R}.Finite) :
    S.Finite := by
  obtain ⟨_, hK⟩ := exists_uniform_natCard_norm_ge_le E hθ hγ₁ hγ₂ hΛ
  obtain ⟨R_star, -, hfin_ge, -⟩ := hK c R₁ hR₁ S hS hV
  refine ((hfin_le R_star).union hfin_ge).subset fun x hx ↦ ?_
  rcases le_total ‖x‖ R_star with hle | hge
  · exact Or.inl ⟨hx, hle⟩
  · exact Or.inr ⟨hx, hge⟩

end BombieriVojtaFiniteness

/-! ### Necessity of Mumford's gap and Euclidean witnesses -/

section EuclideanVojtaSharpness

private lemma two_add_inv_two_pow_bounds (n : ℕ) :
    2 < 2 + ((2 : ℝ)⁻¹) ^ n ∧ 2 + ((2 : ℝ)⁻¹) ^ n ≤ 3 := by
  have hpos : 0 < ((2 : ℝ)⁻¹) ^ n := by positivity
  have hle : ((2 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma norm_two_add_inv_two_pow_smul (n : ℕ) :
    ‖(2 + ((2 : ℝ)⁻¹) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ =
      2 + ((2 : ℝ)⁻¹) ^ n := by
  have hpos : 0 < 2 + ((2 : ℝ)⁻¹) ^ n := by linarith [(two_add_inv_two_pow_bounds n).1]
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_of_pos hpos]

/-- In `EuclideanSpace ℝ (Fin 2)`, the bounded dyadic sequence
`S₃ = Set.range (fun n : ℕ ↦ (2 + (2 : ℝ)⁻¹ ^ n) • EuclideanSpace.single 0 1)` satisfies the
`(3 / 4, 1, 2)`-Vojta cone bound. -/
theorem isVojtaConeBounded_range_two_add_inv_two_pow_smul :
    IsVojtaConeBounded (3 / 4) 1 2
      (Set.range fun n : ℕ ↦
        (2 + ((2 : ℝ)⁻¹) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ hyΛ
  dsimp only at hyΛ
  rw [norm_two_add_inv_two_pow_smul m, norm_two_add_inv_two_pow_smul n] at hyΛ
  obtain ⟨hm_gt, -⟩ := two_add_inv_two_pow_bounds m
  obtain ⟨-, hn_le⟩ := two_add_inv_two_pow_bounds n
  linarith

/-- Every point of `S₃ = Set.range (fun n : ℕ ↦ (2 + (2 : ℝ)⁻¹ ^ n) • EuclideanSpace.single 0 1)`
has norm at least `2`. -/
theorem norm_ge_two_eq_self_range_two_add_inv_two_pow_smul :
    {x ∈ Set.range (fun n : ℕ ↦
        (2 + ((2 : ℝ)⁻¹) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) | 2 ≤ ‖x‖} =
      Set.range (fun n : ℕ ↦
        (2 + ((2 : ℝ)⁻¹) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  rcases hx with ⟨n, rfl⟩
  dsimp only
  rw [norm_two_add_inv_two_pow_smul n]
  exact (two_add_inv_two_pow_bounds n).1.le

/-- The dyadic accumulation set
`S₃ = Set.range (fun n : ℕ ↦ (2 + (2 : ℝ)⁻¹ ^ n) • EuclideanSpace.single 0 1)` in
`EuclideanSpace ℝ (Fin 2)` is infinite. -/
theorem infinite_range_two_add_inv_two_pow_smul :
    (Set.range fun n : ℕ ↦
      (2 + ((2 : ℝ)⁻¹) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).Infinite := by
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  have hval : 2 + ((2 : ℝ)⁻¹) ^ m = 2 + ((2 : ℝ)⁻¹) ^ n :=
    smul_left_injective ℝ (by simp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0) hmn
  have hpow : ((2 : ℝ)⁻¹) ^ m = ((2 : ℝ)⁻¹) ^ n := by linarith
  have hanti := pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact hanti.injective hpow

/-- For every `θ < 1 / 2`, the dyadic accumulation set `S₃` fails `IsMumfordSet θ 0` because
distinct cluster points near `2 • e₀` violate `a * b ≤ θ * (a ^ 2 + b ^ 2)`. -/
theorem not_isMumfordSet_zero_range_two_add_inv_two_pow_smul {θ : ℝ} (hθ : θ < 1 / 2) :
    ¬ IsMumfordSet θ 0
      (Set.range fun n : ℕ ↦
        (2 + ((2 : ℝ)⁻¹) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  intro hS
  -- Step 1: Choose `ε = 2⁻ⁿ` small enough that `(1 - 2θ) / 2` absorbs the `O(ε)` excess.
  let δ : ℝ := 1 - 2 * θ
  have hδ : 0 < δ := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (18 / δ) (by norm_num : (1 : ℝ) < 2)
  let ε : ℝ := ((2 : ℝ)⁻¹) ^ n
  have hε_pos : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε_lt : ε < δ / 18 := by
    have hinv : ε = ((2 : ℝ) ^ n)⁻¹ := inv_pow 2 n
    rw [hinv, inv_lt_iff_one_lt_mul₀ (by positivity : 0 < (2 : ℝ) ^ n)]
    have hmul := mul_lt_mul_of_pos_left hn (by positivity : 0 < δ / 18)
    have hcancel : δ / 18 * (18 / δ) = 1 := by field_simp [hδ.ne']
    rwa [hcancel] at hmul
  -- Step 2: Evaluate the Mumford inequality at distinct points `x = (2 + ε)e₀`, `y = (2 + ε/2)e₀`.
  let a : ℝ := 2 + ε
  let b : ℝ := 2 + ε / 2
  have ha_def : a = 2 + ε := rfl
  have hb_def : b = 2 + ε / 2 := rfl
  have hb_eq : 2 + ((2 : ℝ)⁻¹) ^ (n + 1) = b := by
    rw [hb_def, pow_succ]
    change 2 + ε * 2⁻¹ = 2 + ε / 2
    ring
  let x := a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let y := b • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx : x ∈ Set.range (fun k : ℕ ↦
      (2 + ((2 : ℝ)⁻¹) ^ k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := ⟨n, rfl⟩
  have hy : y ∈ Set.range (fun k : ℕ ↦
      (2 + ((2 : ℝ)⁻¹) ^ k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    ⟨n + 1, congrArg (fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) hb_eq⟩
  have hxy : x ≠ y := fun heq ↦ by
    have hab : a = b :=
      smul_left_injective ℝ (by simp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0) heq
    linarith [ha_def, hb_def]
  have hle := hS.inner_le hx hy hxy
  simp only [x, y, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, one_pow, mul_one, sq_abs] at hle
  -- Step 3: Derive the contradiction `θ * (a ^ 2 + b ^ 2) < 4 < a * b ≤ θ * (a ^ 2 + b ^ 2)`.
  have hab_gt : 4 < a * b := by rw [ha_def, hb_def]; nlinarith
  have hθ_case : θ * (a ^ 2 + b ^ 2) < 4 := by
    have h1 : θ = (1 - δ) / 2 := by linarith
    rw [h1]
    by_cases hθ0 : 0 ≤ 1 - δ
    · have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hsum_ub : a ^ 2 + b ^ 2 ≤ 8 + 9 * ε := by rw [ha_def, hb_def]; nlinarith [hε2]
      have hsum_lb : 8 ≤ a ^ 2 + b ^ 2 := by rw [ha_def, hb_def]; nlinarith
      have h2 : (1 - δ) / 2 * (a ^ 2 + b ^ 2) =
          (a ^ 2 + b ^ 2) / 2 - δ * (a ^ 2 + b ^ 2) / 2 := by ring
      linarith [h2, mul_le_mul_of_nonneg_left hsum_lb hδ.le]
    · push Not at hθ0
      have hpos_sq : 0 < a ^ 2 + b ^ 2 := by rw [ha_def, hb_def]; positivity
      have hneg : (1 - δ) / 2 * (a ^ 2 + b ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hpos_sq
      linarith
  linarith

/-- **Necessity of Mumford's Gap for Large-Point Finiteness**. In `EuclideanSpace ℝ (Fin 2)`, the
subset `S₃ = Set.range (fun n : ℕ ↦ (2 + (2 : ℝ)⁻¹ ^ n) • EuclideanSpace.single 0 1)` satisfies
`IsVojtaConeBounded (3 / 4) 1 2 S₃`, yet `{x ∈ S₃ | 2 ≤ ‖x‖} = S₃` is infinite. -/
theorem vojta_large_point_infinite_without_mumford :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let S₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Set.range fun n : ℕ ↦ (2 + ((2 : ℝ)⁻¹) ^ n) • e₀
    IsVojtaConeBounded (3 / 4) 1 2 S₃ ∧
      {x ∈ S₃ | 2 ≤ ‖x‖} = S₃ ∧
      {x ∈ S₃ | 2 ≤ ‖x‖}.Infinite := by
  refine ⟨isVojtaConeBounded_range_two_add_inv_two_pow_smul,
    norm_ge_two_eq_self_range_two_add_inv_two_pow_smul, ?_⟩
  rw [norm_ge_two_eq_self_range_two_add_inv_two_pow_smul]
  exact infinite_range_two_add_inv_two_pow_smul

/-- Positive `[Nontrivial]` non-vacuity witness for `IsVojtaConeBounded (3 / 4) 1 2` on
`EuclideanSpace ℝ (Fin 2)` (realized by an infinite subset). -/
theorem exists_isVojtaConeBounded_euclideanSpace_fin_two :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsVojtaConeBounded (3 / 4) 1 2 S :=
  ⟨_, isVojtaConeBounded_range_two_add_inv_two_pow_smul⟩

/-- For every `γ < 1`, the geometric progression
`S₁ = Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single 0 1)` on `EuclideanSpace ℝ (Fin 2)`
violates `IsVojtaConeBounded γ 1 2` (taking `x = e₀` and `y = 4 • e₀`). -/
theorem not_isVojtaConeBounded_range_four_pow_smul {γ : ℝ} (hγ : γ < 1) :
    ¬ IsVojtaConeBounded γ 1 2
      (Set.range fun n : ℕ ↦ (4 : ℝ) ^ n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  intro hV
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx : (4 : ℝ) ^ (0 : ℕ) • e₀ ∈
      Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • e₀) := ⟨0, rfl⟩
  have hy : (4 : ℝ) ^ (1 : ℕ) • e₀ ∈
      Set.range (fun n : ℕ ↦ (4 : ℝ) ^ n • e₀) := ⟨1, rfl⟩
  have hxR : (1 : ℝ) ≤ ‖(4 : ℝ) ^ (0 : ℕ) • e₀‖ := by
    simp [e₀, PiLp.norm_single]
  have hyΛ : 2 * ‖(4 : ℝ) ^ (0 : ℕ) • e₀‖ ≤ ‖(4 : ℝ) ^ (1 : ℕ) • e₀‖ := by
    norm_num [e₀, norm_smul, PiLp.norm_single]
  have hlt := hV.inner_lt hx hy hxR hyΛ
  simp only [e₀, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, one_pow, mul_one] at hlt
  norm_num at hlt
  linarith

/-- Negative `[Nontrivial]` non-tautology witness for `IsVojtaConeBounded (3 / 4) 1 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isVojtaConeBounded_euclideanSpace_fin_two :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsVojtaConeBounded (3 / 4) 1 2 S :=
  ⟨_, not_isVojtaConeBounded_range_four_pow_smul (by norm_num)⟩

end EuclideanVojtaSharpness

/-! ### Abel–Jacobi finiteness principle -/

section AbelJacobiFiniteness

variable {J E : Type*} [AddCommGroup J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any additive homomorphism `ι : (J ⧸ Submodule.torsion ℤ J) →+ E` into a real inner product
space whose inner product realizes `abelianNeronTatePairing h` for an approximate-parallelogram
Northcott height `h : J → ℝ` is injective. -/
theorem injective_of_inner_eq_abelianNeronTatePairing {h : J → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h]
    (ι : (J ⧸ Submodule.torsion ℤ J) →+ E)
    (hι : ∀ x y : J,
      inner ℝ (ι (Submodule.Quotient.mk x)) (ι (Submodule.Quotient.mk y)) =
        abelianNeronTatePairing h x y) :
    Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    have h0 : abelianCanonicalHeight h x = 0 := by
      rw [← abelianNeronTatePairing_self hh x, ← hι x x, hu, inner_zero_left]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((abelianCanonicalHeight_eq_zero_iff_mem_torsion hh x).mp h0)

/-- If `ι : (J ⧸ Submodule.torsion ℤ J) →+ E` realizes `abelianNeronTatePairing h` for an
approximate-parallelogram Northcott height `h : J → ℝ`, every subset `S ⊆ Set.range (ι ∘ mk)` has
finite norm sublevel sets `{u ∈ S | ‖u‖ ≤ R}`. -/
theorem finite_norm_le_of_subset_range_of_inner_eq_abelianNeronTatePairing {h : J → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h]
    (ι : (J ⧸ Submodule.torsion ℤ J) →+ E)
    (hι : ∀ x y : J,
      inner ℝ (ι (Submodule.Quotient.mk x)) (ι (Submodule.Quotient.mk y)) =
        abelianNeronTatePairing h x y)
    {S : Set E} (hS_sub : S ⊆ Set.range fun z : J ↦ ι (Submodule.Quotient.mk z)) (R : ℝ) :
    {u ∈ S | ‖u‖ ≤ R}.Finite := by
  have hN : Northcott (abelianCanonicalHeight h) :=
    (northcott_abelianCanonicalHeight_iff hh).mpr inferInstance
  refine ((hN.finite_le (max 0 R ^ 2)).image
    (fun z : J ↦ ι (Submodule.Quotient.mk z))).subset fun u ⟨huS, huR⟩ ↦ ?_
  obtain ⟨z, rfl⟩ := hS_sub huS
  refine ⟨z, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hnorm_sq : abelianCanonicalHeight h z = ‖ι (Submodule.Quotient.mk z)‖ ^ 2 := by
    rw [← abelianNeronTatePairing_self hh z, ← hι z z, real_inner_self_eq_norm_sq]
  rw [hnorm_sq]
  have hle_max : ‖ι (Submodule.Quotient.mk z)‖ ≤ max 0 R := huR.trans (le_max_right 0 R)
  exact pow_le_pow_left₀ (norm_nonneg _) hle_max 2

/-- Specialization of `finite_norm_le_of_subset_range_of_inner_eq_abelianNeronTatePairing` to the
full image `(fun p ↦ ι (Submodule.Quotient.mk (j p))) '' U`. -/
theorem finite_norm_le_range_of_inner_eq_abelianNeronTatePairing {h : J → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h]
    (ι : (J ⧸ Submodule.torsion ℤ J) →+ E)
    (hι : ∀ x y : J,
      inner ℝ (ι (Submodule.Quotient.mk x)) (ι (Submodule.Quotient.mk y)) =
        abelianNeronTatePairing h x y)
    {C : Type*} (j : C → J) (R : ℝ) :
    {u ∈ Set.range (fun p : C ↦ ι (Submodule.Quotient.mk (j p))) | ‖u‖ ≤ R}.Finite :=
  finite_norm_le_of_subset_range_of_inner_eq_abelianNeronTatePairing hh ι hι
    (by rintro _ ⟨p, rfl⟩; exact ⟨j p, rfl⟩) R

/-- **Abel–Jacobi Mordell–Weil–Mumford–Vojta Finiteness Principle (subset form)**.
Let `J` be an abelian group equipped with an approximate-parallelogram Northcott height `h : J → ℝ`
(no finite-generation assumption on `J` is needed beyond `Northcott h`), and let
`ι : (J ⧸ Submodule.torsion ℤ J) →+ E` embed the torsion-free quotient into a finite-dimensional
real inner product space `E` with `⟨ι(x̄), ι(ȳ)⟩ = abelianNeronTatePairing h x y`. If `U : Set C`
and `j : C → J` has finite fibers `(U ∩ j ⁻¹' {z}).Finite` for all `z : J`, and the Euclidean image
`S = (fun p ↦ ι (Submodule.Quotient.mk (j p))) '' U` satisfies `IsMumfordSet θ c S` and
`IsVojtaConeBounded γ R₁ Λ S` with `0 ≤ θ`, `2 * θ < γ`, `γ < 1`, `0 < R₁`, `1 < Λ`, then `U` is
finite. -/
theorem finite_set_of_abel_jacobi [FiniteDimensional ℝ E] {h : J → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h]
    (ι : (J ⧸ Submodule.torsion ℤ J) →+ E)
    (hι : ∀ x y : J,
      inner ℝ (ι (Submodule.Quotient.mk x)) (ι (Submodule.Quotient.mk y)) =
        abelianNeronTatePairing h x y)
    {C : Type*} {U : Set C} (j : C → J)
    (hfib : ∀ z : J, (U ∩ j ⁻¹' {z}).Finite)
    {θ c γ R₁ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hR₁ : 0 < R₁) (hΛ : 1 < Λ)
    (hS : IsMumfordSet θ c ((fun p : C ↦ ι (Submodule.Quotient.mk (j p))) '' U))
    (hV : IsVojtaConeBounded γ R₁ Λ ((fun p : C ↦ ι (Submodule.Quotient.mk (j p))) '' U)) :
    U.Finite := by
  let π : J → J ⧸ Submodule.torsion ℤ J := Submodule.Quotient.mk
  let Φ : C → E := fun p ↦ ι (π (j p))
  have hS_sub : Φ '' U ⊆ Set.range fun z : J ↦ ι (π z) := by
    rintro _ ⟨p, -, rfl⟩; exact ⟨j p, rfl⟩
  have hS_fin : (Φ '' U).Finite :=
    IsMumfordSet.finite_of_isVojtaConeBounded hS hV hθ hγ₁ hγ₂ hR₁ hΛ
      (finite_norm_le_of_subset_range_of_inner_eq_abelianNeronTatePairing hh ι hι hS_sub)
  have hι_inj : Function.Injective ι := injective_of_inner_eq_abelianNeronTatePairing hh ι hι
  have htors_fin : (Submodule.torsion ℤ J : Set J).Finite :=
    Set.finite_coe_iff.mp (finite_torsion_of_northcott hh)
  refine Set.Finite.of_finite_fibers Φ hS_fin ?_
  rintro _ ⟨p₀, -, rfl⟩
  let coset : Set J := (fun t : J ↦ j p₀ + t) '' (Submodule.torsion ℤ J : Set J)
  have hcoset_fin : coset.Finite := htors_fin.image _
  refine (hcoset_fin.biUnion fun z _ ↦ hfib z).subset fun p ⟨hpU, hpΦ⟩ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ] at hpΦ
  have hmk_eq : π (j p) = π (j p₀) := hι_inj hpΦ
  have hsub_mem : j p - j p₀ ∈ Submodule.torsion ℤ J :=
    (Submodule.Quotient.eq (Submodule.torsion ℤ J)).mp hmk_eq
  have hz_mem : j p ∈ coset := ⟨j p - j p₀, hsub_mem, add_sub_cancel (j p₀) (j p)⟩
  exact Set.mem_biUnion hz_mem ⟨hpU, rfl⟩

/-- **Abel–Jacobi Mordell–Weil–Mumford–Vojta Finiteness Principle (`Finite C` form)**.
Let `J` be an abelian group equipped with an approximate-parallelogram Northcott height `h : J → ℝ`,
and let `ι : (J ⧸ Submodule.torsion ℤ J) →+ E` embed `J ⧸ Submodule.torsion ℤ J` into a
finite-dimensional real inner product space `E` with
`⟨ι(x̄), ι(ȳ)⟩ = abelianNeronTatePairing h x y`.
If `j : C → J` has finite fibers `j ⁻¹' {z}` for every `z : J` and its Euclidean image
`S = Set.range (fun p : C ↦ ι (Submodule.Quotient.mk (j p)))` satisfies `IsMumfordSet θ c S` and
`IsVojtaConeBounded γ R₁ Λ S` with `0 ≤ θ`, `2 * θ < γ`, `γ < 1`, `0 < R₁`, `1 < Λ`, then `C` is
finite. -/
theorem finite_of_abel_jacobi [FiniteDimensional ℝ E] {h : J → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h]
    (ι : (J ⧸ Submodule.torsion ℤ J) →+ E)
    (hι : ∀ x y : J,
      inner ℝ (ι (Submodule.Quotient.mk x)) (ι (Submodule.Quotient.mk y)) =
        abelianNeronTatePairing h x y)
    {C : Type*} (j : C → J) (hfib : ∀ z : J, (j ⁻¹' {z}).Finite)
    {θ c γ R₁ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hR₁ : 0 < R₁) (hΛ : 1 < Λ)
    (hS : IsMumfordSet θ c (Set.range fun p : C ↦ ι (Submodule.Quotient.mk (j p))))
    (hV : IsVojtaConeBounded γ R₁ Λ (Set.range fun p : C ↦ ι (Submodule.Quotient.mk (j p)))) :
    Finite C := by
  have hS' : IsMumfordSet θ c ((fun p : C ↦ ι (Submodule.Quotient.mk (j p))) '' Set.univ) := by
    rwa [Set.image_univ]
  have hV' :
      IsVojtaConeBounded γ R₁ Λ ((fun p : C ↦ ι (Submodule.Quotient.mk (j p))) '' Set.univ) := by
    rwa [Set.image_univ]
  have huniv : (Set.univ : Set C).Finite :=
    finite_set_of_abel_jacobi hh ι hι j
      (fun z ↦ (hfib z).subset Set.inter_subset_right) hθ hγ₁ hγ₂ hR₁ hΛ hS' hV'
  exact Set.finite_univ_iff.mp huniv

/-- Explicit sublevel-set variant of `finite_of_abel_jacobi` taking
`∀ B : ℝ, {z : J | h z ≤ B}.Finite` directly as a hypothesis without `[Northcott h]`. -/
theorem finite_of_abel_jacobi_finite_le [FiniteDimensional ℝ E] {h : J → ℝ}
    (hh : IsApproxParallelogramHeight h) (hfin_le : ∀ B : ℝ, {z : J | h z ≤ B}.Finite)
    (ι : (J ⧸ Submodule.torsion ℤ J) →+ E)
    (hι : ∀ x y : J,
      inner ℝ (ι (Submodule.Quotient.mk x)) (ι (Submodule.Quotient.mk y)) =
        abelianNeronTatePairing h x y)
    {C : Type*} (j : C → J) (hfib : ∀ z : J, (j ⁻¹' {z}).Finite)
    {θ c γ R₁ Λ : ℝ} (hθ : 0 ≤ θ) (hγ₁ : 2 * θ < γ) (hγ₂ : γ < 1) (hR₁ : 0 < R₁) (hΛ : 1 < Λ)
    (hS : IsMumfordSet θ c (Set.range fun p : C ↦ ι (Submodule.Quotient.mk (j p))))
    (hV : IsVojtaConeBounded γ R₁ Λ (Set.range fun p : C ↦ ι (Submodule.Quotient.mk (j p)))) :
    Finite C := by
  have : Northcott h := ⟨hfin_le⟩
  exact finite_of_abel_jacobi hh ι hι j hfib hθ hγ₁ hγ₂ hR₁ hΛ hS hV

end AbelJacobiFiniteness

end PaperLib.NumberTheory.EllipticCurve
