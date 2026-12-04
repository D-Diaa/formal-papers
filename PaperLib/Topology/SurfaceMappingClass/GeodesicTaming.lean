module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusBrickWall
public import PaperLib.Topology.SurfaceMappingClass.GeodesicLift

import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Geodesic Taming and Disjoint-Annulus Isotopy

Establishes the brick-wall transverse taming theorem and the zero-intersection base case on
`HyperbolicSurface g hg` (`g ≥ 2`):

1. **Brick-wall transverse taming** (`exists_ambientlyIsotopic_transverse_to_closedGeodesic`):
   every essential simple closed curve `f : C(Circle, HyperbolicSurface g hg)` with
   `γ`-equivariant lift `c : C(ℝ, ℍ)` (`γ ≠ 1`) is ambiently isotopic to a curve whose
   `γ`-equivariant lift `c'` crosses every deck translate of `hyperbolicAxis g hg γ` transversely
   and meets `closedGeodesicSet hg γ` in finitely many points.
2. **Zero-intersection base case** (`isAmbientlyIsotopicSet_closedGeodesicSet_of_disjoint`):
   any essential simple closed curve with `γ`-equivariant lift disjoint from
   `closedGeodesicSet hg γ` is ambiently isotopic to `closedGeodesicSet hg γ`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Real Set
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Brick-Wall Transverse Taming -/

section GeodesicTaming

private lemma exists_brickWall_in_thickening {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (h0 : (0 : ℂ) ∈ jordanInside Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r₁ r₂ : ℝ) (N : ℕ) (Lℤ : List (ℤ × ℤ)) (Γ₁ : Set ℂ),
      0 < r₁ ∧ r₁ < r₂ ∧ 2 ≤ N ∧ 2 ≤ Lℤ.length ∧ Lℤ.Nodup ∧ Lℤ.IsChain IntGridAdj ∧
      (∀ k (hk : k < Lℤ.length), 0 < (Lℤ[k]'hk).2 ∧ (Lℤ[k]'hk).2 < 2 * (N : ℤ)) ∧
      IsJordanCurve Γ₁ ∧ Γ₁ ⊆ openAnnulus r₁ r₂ ∧ Γ₁ ⊆ Metric.thickening δ Γ ∧
      (0 : ℂ) ∈ jordanInside Γ₁ ∧
      (let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
        annulusMap r₁ r₂ ''
          ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
            segment ℝ (intGridPt (Lℤ[i.val]'(by omega)))
              (intGridPt (Lℤ[i.val + 1]'(by omega))))
       Γ₁ = (⋃ i : Fin (Lℤ.length - 1), edge i) ∧
       ∀ i j : Fin (Lℤ.length - 1), i ≠ j →
         edge i ∩ edge j ⊆
           {annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val]'(by omega))),
            annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val + 1]'(by omega)))}) := by
  have h0_notΓ : (0 : ℂ) ∉ Γ := (mem_jordanInside_iff.mp h0).2
  obtain ⟨r0, hr0, hr0_in⟩ := Metric.isOpen_iff.mp hΓ.isOpen_jordanInside (0 : ℂ) h0
  obtain ⟨d0, hd0, hd0_Γ⟩ := Metric.isOpen_iff.mp hΓ.isClosed.isOpen_compl (0 : ℂ) h0_notΓ
  set r₁ : ℝ := min (r0 / 2) (min (d0 / 2) (δ / 2))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hB1_in : closedBall (0 : ℂ) r₁ ⊆ jordanInside Γ := fun z hz ↦
    hr0_in (Metric.mem_ball.mpr (by
      have h1 : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz
      have h2 : r₁ ≤ r0 / 2 := min_le_left _ _
      rw [dist_zero_right]; linarith))
  have hS1_notTh : Disjoint (sphere (0 : ℂ) r₁) (Metric.thickening (min (d0 / 4) (δ / 2)) Γ) := by
    rw [Set.disjoint_left]
    intro z hzS hzT
    obtain ⟨w, hwΓ, hzw⟩ := Metric.mem_thickening_iff.mp hzT
    have hw_ge : d0 ≤ ‖w‖ := by
      by_contra hlt; push Not at hlt
      exact hd0_Γ (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt)) hwΓ
    have h1 : ‖z‖ = r₁ := mem_sphere_zero_iff_norm.mp hzS
    have h2 : r₁ ≤ d0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : min (d0 / 4) (δ / 2) ≤ d0 / 4 := min_le_left _ _
    have htri := dist_triangle (0 : ℂ) z w
    rw [dist_zero_left, dist_zero_left] at htri
    linarith
  set δ' : ℝ := min (d0 / 4) (δ / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'_le : δ' ≤ δ := (min_le_right _ _).trans (by linarith)
  obtain ⟨R, hR⟩ := hΓ.isCompact_filledHull.isBounded.subset_closedBall (0 : ℂ)
  set r₂ : ℝ := max (R + δ + 1) (r₁ + 1)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let B : Set ℂ := filledHull Γ \ Metric.thickening δ' Γ
  let T : Set ℂ := (closedBall (0 : ℂ) r₂ \ jordanInside Γ) \ Metric.thickening δ' Γ
  have hB_comp : IsCompact B := hΓ.isCompact_filledHull.diff Metric.isOpen_thickening
  have hT_comp : IsCompact T :=
    ((isCompact_closedBall (0 : ℂ) r₂).diff hΓ.isOpen_jordanInside).diff Metric.isOpen_thickening
  have hinner : sphere (0 : ℂ) r₁ ⊆ B := fun z hz ↦
    ⟨jordanInside_subset_filledHull Γ (hB1_in (sphere_subset_closedBall hz)),
      Set.disjoint_left.mp hS1_notTh hz⟩
  have houter : sphere (0 : ℂ) r₂ ⊆ T := fun z hz ↦ by
    have hzn : ‖z‖ = r₂ := mem_sphere_zero_iff_norm.mp hz
    have hnotH : z ∉ filledHull Γ := fun hH ↦ by
      have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hH)
      linarith [le_max_left (R + δ + 1) (r₁ + 1)]
    refine ⟨⟨sphere_subset_closedBall hz, fun hI ↦ hnotH (jordanInside_subset_filledHull Γ hI)⟩,
      fun hzT ↦ ?_⟩
    obtain ⟨w, hwΓ, hzw⟩ := Metric.mem_thickening_iff.mp hzT
    have hw_le : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_filledHull hwΓ))
    have htri := dist_triangle (0 : ℂ) w z
    rw [dist_zero_left, dist_zero_left, dist_comm w z] at htri
    linarith [le_max_left (R + δ + 1) (r₁ + 1)]
  have hdisj : Disjoint B (T ∪ ∅) := by
    rw [Set.union_empty, Set.disjoint_left]
    intro z ⟨hzH, hznT⟩ ⟨⟨_, hznI⟩, _⟩
    have hzΓ : z ∈ Γ := by
      by_contra hnot; exact hznI (mem_jordanInside_iff.mpr ⟨hzH, hnot⟩)
    exact hznT (Metric.self_subset_thickening hδ' Γ hzΓ)
  obtain ⟨N, Lℤ, Γ₁, hN, hlen, hnd, hch, him, hJ₁, hopen, hball, hdisj₁, hedges⟩ :=
    exists_jordanCurve_annulus_grid_disjoint hr₁ hr₁₂ hB_comp hT_comp isCompact_empty
      hinner houter hdisj
  refine ⟨r₁, r₂, N, Lℤ, Γ₁, hr₁, hr₁₂, hN, hlen, hnd, hch, him, hJ₁, hopen, ?_,
    hball (mem_closedBall_self hr₁.le), hedges⟩
  intro z hz
  have hz_le : z ∈ closedBall (0 : ℂ) r₂ :=
    mem_closedBall_zero_iff.mpr (mem_openAnnulus_iff.mp (hopen hz)).2.le
  have hz_notB : z ∉ B := fun hB ↦ Set.disjoint_left.mp hdisj₁ hz (Or.inl (Or.inl hB))
  have hz_notT : z ∉ T := fun hT ↦ Set.disjoint_left.mp hdisj₁ hz (Or.inl (Or.inr hT))
  have hz_th : z ∈ Metric.thickening δ' Γ := by
    by_cases hzH : z ∈ filledHull Γ
    · by_contra hnot; exact hz_notB ⟨hzH, hnot⟩
    · by_contra hnot
      exact hz_notT ⟨⟨hz_le, fun hI ↦ hzH (jordanInside_subset_filledHull Γ hI)⟩, hnot⟩
  exact Metric.thickening_mono hδ'_le Γ hz_th

private lemma exists_generic_shift_params {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    {F : Finset (hyperbolicSurfaceGroup g hg)}
    (S_vals X_vals : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ ∈ Set.Ioo (-η) η, ∃ ε₂ ∈ Set.Ioo (-η) η,
      ∀ δ₀ ∈ F,
        let A : SL(2, ℝ) :=
          (QuotientGroup.mk_surjective
            ((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ * (δ₀ : PSL(2, ℝ)) *
              hyperbolicAxisFrame g hg γ hγ hne)).choose
        (∀ s₀ ∈ S_vals,
          (s₀ + ε₂) ^ 2 - 4 * (A 0 0 * A 0 1 * A 1 0 * A 1 1) ≠ 0) ∧
        (∀ x₀ ∈ X_vals, ∀ m ∈ Finset.Icc (-2 : ℤ) 2,
          let Y : ℝ := Real.exp ((x₀ + (m : ℝ) + ε₁) * hyperbolicTranslationLength g hg γ hγ hne)
          1 - 4 * (A 1 0 * A 1 1) ^ 2 * Y ^ 2 ≠ 0 ∧
          ∀ s₀ ∈ S_vals,
            -(A 1 0 * A 1 1) * ((s₀ + ε₂) ^ 2 + 1) * Y ^ 2 +
              (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (s₀ + ε₂) * Y - A 0 0 * A 0 1 ≠ 0) := by
  classical
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  let Af : hyperbolicSurfaceGroup g hg → SL(2, ℝ) := fun δ₀ ↦
    (QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)).choose
  let bad2 : Set ℝ :=
    ⋃ δ₀ ∈ (F : Set _), ⋃ s₀ ∈ (S_vals : Set ℝ),
      {ε₂ : ℝ | (s₀ + ε₂) ^ 2 - 4 * (Af δ₀ 0 0 * Af δ₀ 0 1 * Af δ₀ 1 0 * Af δ₀ 1 1) = 0}
  have hbad2_fin : bad2.Finite := by
    refine F.finite_toSet.biUnion fun δ₀ _ ↦ S_vals.finite_toSet.biUnion fun s₀ _ ↦ ?_
    set c₀ := 4 * (Af δ₀ 0 0 * Af δ₀ 0 1 * Af δ₀ 1 0 * Af δ₀ 1 1)
    have hsub : {ε₂ : ℝ | (s₀ + ε₂) ^ 2 - c₀ = 0} ⊆ {√c₀ - s₀, -√c₀ - s₀} := by
      intro ε₂ hε₂
      simp only [Set.mem_ofPred_eq] at hε₂
      have hsq : (s₀ + ε₂) ^ 2 = c₀ := sub_eq_zero.mp hε₂
      have hnn : 0 ≤ c₀ := hsq ▸ sq_nonneg _
      have hsq' : (s₀ + ε₂) ^ 2 = (√c₀) ^ 2 := by rw [hsq, Real.sq_sqrt hnn]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
      · left; linarith
      · right; linarith
    exact ((Set.finite_singleton _).union (Set.finite_singleton _)).subset hsub
  obtain ⟨ε₂, hε₂_Ioo, hε₂_not⟩ :=
    ((Set.Ioo_infinite (show -η < η by linarith)).sdiff hbad2_fin).nonempty
  have hε₂_ok : ∀ δ₀ ∈ F, ∀ s₀ ∈ S_vals,
      (s₀ + ε₂) ^ 2 - 4 * (Af δ₀ 0 0 * Af δ₀ 0 1 * Af δ₀ 1 0 * Af δ₀ 1 1) ≠ 0 :=
    fun δ₀ hδ₀ s₀ hs₀ heq ↦ hε₂_not (Set.mem_biUnion hδ₀ (Set.mem_biUnion hs₀ heq))
  let Yfn : ℝ → ℤ → ℝ → ℝ := fun x₀ m ε₁ ↦ Real.exp ((x₀ + (m : ℝ) + ε₁) * ℓ)
  have hYfn_inj : ∀ x₀ m, Function.Injective (Yfn x₀ m) := fun x₀ m a b hab ↦ by
    have h1 := Real.exp_injective hab
    have h2 := mul_right_cancel₀ hℓ.ne' h1
    linarith
  let bad1A : Set ℝ :=
    ⋃ δ₀ ∈ (F : Set _), ⋃ x₀ ∈ (X_vals : Set ℝ), ⋃ m ∈ (Finset.Icc (-2 : ℤ) 2 : Set ℤ),
      {ε₁ : ℝ | 1 - 4 * (Af δ₀ 1 0 * Af δ₀ 1 1) ^ 2 * (Yfn x₀ m ε₁) ^ 2 = 0}
  have hbad1A_fin : bad1A.Finite := by
    refine F.finite_toSet.biUnion fun δ₀ _ ↦ X_vals.finite_toSet.biUnion fun x₀ _ ↦
      (Finset.Icc (-2 : ℤ) 2).finite_toSet.biUnion fun m _ ↦ ?_
    set k := Af δ₀ 1 0 * Af δ₀ 1 1
    by_cases hk : k = 0
    · refine Set.finite_empty.subset fun ε₁ hε₁ ↦ ?_
      simp only [Set.mem_ofPred_eq, hk, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] at hε₁
      norm_num at hε₁
    · have hfinY : ({Y : ℝ | 1 - 4 * k ^ 2 * Y ^ 2 = 0}).Finite := by
        refine ((Set.finite_singleton (1 / (2 * k))).union
          (Set.finite_singleton (-1 / (2 * k)))).subset fun Y hY ↦ ?_
        simp only [Set.mem_ofPred_eq] at hY
        have hsq : (2 * k * Y) ^ 2 = 1 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · left; simp only [Set.mem_singleton_iff]; field_simp [hk]; linarith
        · right; simp only [Set.mem_singleton_iff]; field_simp [hk]; linarith
      exact hfinY.preimage (hYfn_inj x₀ m).injOn
  let bad1B : Set ℝ :=
    ⋃ δ₀ ∈ (F : Set _), ⋃ x₀ ∈ (X_vals : Set ℝ), ⋃ m ∈ (Finset.Icc (-2 : ℤ) 2 : Set ℤ),
      ⋃ s₀ ∈ (S_vals : Set ℝ),
        {ε₁ : ℝ | -(Af δ₀ 1 0 * Af δ₀ 1 1) * ((s₀ + ε₂) ^ 2 + 1) * (Yfn x₀ m ε₁) ^ 2 +
            (Af δ₀ 0 0 * Af δ₀ 1 1 + Af δ₀ 0 1 * Af δ₀ 1 0) * (s₀ + ε₂) * (Yfn x₀ m ε₁) -
            Af δ₀ 0 0 * Af δ₀ 0 1 = 0}
  have hbad1B_fin : bad1B.Finite := by
    refine F.finite_toSet.biUnion fun δ₀ hδ₀ ↦ X_vals.finite_toSet.biUnion fun x₀ _ ↦
      (Finset.Icc (-2 : ℤ) 2).finite_toSet.biUnion fun m _ ↦
        S_vals.finite_toSet.biUnion fun s₀ hs₀ ↦ ?_
    have hdisc : ((Af δ₀ 0 0 * Af δ₀ 1 1 + Af δ₀ 0 1 * Af δ₀ 1 0) * (s₀ + ε₂)) ^ 2 -
        4 * (-(Af δ₀ 1 0 * Af δ₀ 1 1) * ((s₀ + ε₂) ^ 2 + 1)) * (-(Af δ₀ 0 0 * Af δ₀ 0 1)) ≠ 0 := by
      rw [disc_sideForm_fixed_slope]; exact hε₂_ok δ₀ hδ₀ s₀ hs₀
    have hfinY := finite_roots_of_quad_disc_ne_zero hdisc
    refine (hfinY.preimage (hYfn_inj x₀ m).injOn).subset fun ε₁ hε₁ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hε₁ ⊢
    linarith
  obtain ⟨ε₁, hε₁_Ioo, hε₁_not⟩ :=
    ((Set.Ioo_infinite (show -η < η by linarith)).sdiff (hbad1A_fin.union hbad1B_fin)).nonempty
  refine ⟨ε₁, hε₁_Ioo, ε₂, hε₂_Ioo, fun δ₀ hδ₀ ↦ ⟨hε₂_ok δ₀ hδ₀, fun x₀ hx₀ m hm ↦ ⟨?_, ?_⟩⟩⟩
  · intro heq
    exact hε₁_not (Or.inl (Set.mem_biUnion hδ₀ (Set.mem_biUnion hx₀ (Set.mem_biUnion hm heq))))
  · intro s₀ hs₀ heq
    exact hε₁_not (Or.inr (Set.mem_biUnion hδ₀ (Set.mem_biUnion hx₀
      (Set.mem_biUnion hm (Set.mem_biUnion hs₀ heq)))))

private lemma dir_mul_annulusMap {r₁ r₂ ε₁ ε₂ x : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {z : ℂ} (hz_im : 0 ≤ z.im) (hz_re : z.re = x) :
    let wε : ℂ := ((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ)
    (wε * annulusMap r₁ r₂ z) / (‖wε * annulusMap r₁ r₂ z‖ : ℂ) =
      (Circle.exp (2 * Real.pi * ((x - (⌊x⌋ : ℝ)) + ε₁)) : ℂ) := by
  intro wε
  have hwε_norm : ‖wε‖ = Real.exp ε₂ := by
    dsimp only [wε]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one]
  have hwε_div : wε / (Real.exp ε₂ : ℂ) = (Circle.exp (2 * Real.pi * ε₁) : ℂ) := by
    dsimp only [wε]; exact mul_div_cancel_left₀ _ (by exact_mod_cast Real.exp_ne_zero ε₂)
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm, annulusMap_div_norm hr₁ hr₁₂ hz_im,
    hwε_norm, hwε_div, hz_re]
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      (Circle.exp (2 * Real.pi * (x - (⌊x⌋ : ℝ))) : ℂ) := by
    rw [show (2 * Real.pi * Complex.I * (x : ℂ)) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    change (Circle.exp (2 * Real.pi * x) : ℂ) = _
    exact congrArg (fun u : Circle ↦ (u : ℂ)) (circleExp2Pi_eq_iff.mpr ⟨⌊x⌋, by ring⟩)
  rw [hexp_eq, ← Circle.coe_mul, ← Circle.exp_add]
  congr 2; ring

/-- **Main geodesic taming theorem**: every essential simple closed curve parametrized by an
injective loop `f : C(Circle, HyperbolicSurface g hg)` with `γ`-equivariant lift `c : C(ℝ, ℍ)`
(`γ ≠ 1`) is ambiently isotopic to a curve `Φ.finalHomeomorph '' Set.range f` whose `γ`-equivariant
lift `c'` crosses every deck translate of `hyperbolicAxis g hg γ` transversely and meets
`closedGeodesicSet hg γ` in finitely many points. -/
theorem exists_ambientlyIsotopic_transverse_to_closedGeodesic {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    ∃ (Φ : AmbientIsotopy (HyperbolicSurface g hg)) (c' : C(ℝ, ℍ)),
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
        Φ.finalHomeomorph (f (Circle.exp (2 * Real.pi * t)))) ∧
      (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
      IsTransverseToGeodesicLifts hg γ.2 hne c' ∧
      (Φ.finalHomeomorph '' Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  -- Step 1: compact curve lift in `AnnularCover` and open injectivity neighborhood `W_A`
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_per : ∀ t : ℝ, q (c (t + 1)) = q (c t) := fun t ↦ by
    rw [hper t]; exact Quotient.sound ⟨⟨γ, Subgroup.mem_zpowers γ⟩, rfl⟩
  let ft : C(Circle, AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) :=
    descendPeriodicCircle (fun t ↦ q (c t)) (hq_cont.comp c.continuous) hq_per
  have hft_proj : ∀ u : Circle, pA (ft u) = f u := fun u ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
    dsimp [ft]; rw [descendPeriodicCircle_apply_exp]; exact hproj _
  let C_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) := Set.range ft
  have hCA_comp : IsCompact C_A := isCompact_range ft.continuous
  have hCA_inj : Set.InjOn pA C_A := by
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hp
    rw [hft_proj u₁, hft_proj u₂] at hp; rw [hf_inj hp]
  obtain ⟨W_A, hW_open, hCA_sub, hW_inj⟩ :=
    exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
      (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph hCA_comp hCA_inj
  -- Step 2: transfer to `ℂ \ {0}` and get thickening collar + brick-wall grid `Γ₁`
  let Γ : Set ℂ := (fun z : ℍ ↦ (e (q z) : ℂ)) '' Set.range c
  have hΓ_eq : Γ = Subtype.val '' (e '' C_A) := by
    ext w; simp only [Set.mem_image, Set.mem_range, Γ, C_A]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨e (q (c t)), ⟨ft (Circle.exp (2 * Real.pi * t)), ⟨_, rfl⟩, ?_⟩, rfl⟩
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set t := θ / (2 * Real.pi)
      refine ⟨c t, ⟨t, rfl⟩, ?_⟩
      rw [show θ = 2 * Real.pi * t by dsimp [t]; field_simp [h2pi]]
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
  have ⟨hΓ_J, h0_in⟩ := isJordanCurve_and_zero_mem_jordanInside_of_equivariant_lift hg hf_inj hne
    hproj hper
  let U_ℂ : Set ℂ := Subtype.val '' (e '' W_A)
  have hU_open : IsOpen U_ℂ :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ hW_open)
  have hΓ_U : Γ ⊆ U_ℂ := hΓ_eq ▸ Set.image_mono (Set.image_mono hCA_sub)
  obtain ⟨δ, hδ, hthick⟩ :=
    exists_thickening_ambientIsotopy_complex_of_jordan hU_open hΓ_J hΓ_U h0_in
  obtain ⟨r₁, r₂, N, Lℤ, Γ₁, hr₁, hr₁₂, hN, hlen, hnd, hch, him, hJ₁, hopen₁, hΓ₁_th, h0_in₁,
    hΓ₁_union, hedge_inter⟩ := exists_brickWall_in_thickening hΓ_J h0_in (by positivity : 0 < δ / 2)
  -- Step 3: finite deck translates meeting the compact lifted box `K_ℍ`
  let box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (Real.log r₁ - 1) (Real.log r₂ + 1)
  let liftPt : ℝ × ℝ → ℍ := fun p ↦
    h • UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)
  have hliftPt_cont : Continuous liftPt := by
    have h1 : Continuous (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ ↦
        UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)) := by
      have heq : (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ ↦
            UpperHalfPlane.mk ⟨p.2 * Real.exp (p.1 * ℓ), Real.exp (p.1 * ℓ)⟩ (Real.exp_pos _)) =
          fun p : ℝ × ℝ ↦ ((p.2 * Real.exp (p.1 * ℓ) : ℝ) : ℂ) +
            ((Real.exp (p.1 * ℓ) : ℝ) : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;>
          simp only [Function.comp_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      rw [heq]; fun_prop
    exact (continuous_const_smul h).comp (continuous_induced_rng.mpr h1)
  let K_ℍ : Set ℍ := liftPt '' box
  have hKℍ_comp : IsCompact K_ℍ := (isCompact_Icc.prod isCompact_Icc).image hliftPt_cont
  obtain ⟨F, hF_cov⟩ := exists_finite_axis_translates_inter_compact hg γ.2 hne hKℍ_comp
  -- Step 4: finite grid slopes `S_vals` and angles `X_vals`, and generic small shift `(ε₁, ε₂)`
  let sOfInt : ℤ → ℝ := fun k ↦ Real.log (r₁ + (r₂ - r₁) * ((k : ℝ) / (2 * N : ℝ)))
  let xOfInt : ℤ → ℝ := fun k ↦ (k : ℝ) / (2 * N : ℝ) - (⌊(k : ℝ) / (2 * N : ℝ)⌋ : ℝ)
  let S_vals : Finset ℝ := (Lℤ.map fun p ↦ sOfInt p.2).toFinset
  let X_vals : Finset ℝ := (Lℤ.map fun p ↦ xOfInt p.1).toFinset
  have hη_exists : ∃ η > 0, η < 1 / 4 ∧
      ∀ ε₁ ∈ Set.Ioo (-η) η, ∀ ε₂ ∈ Set.Ioo (-η) η,
        ‖((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ) - 1‖ * r₂ < δ / 2 := by
    let φw : ℝ × ℝ → ℂ := fun p ↦ ((Real.exp p.2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * p.1) : ℂ)
    have hφw_cont : Continuous φw :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp
          (continuous_const.mul continuous_fst)))
    have hφw0 : φw (0, 0) = 1 := by simp [φw]
    have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
    obtain ⟨η₀, hη₀, hball⟩ := Metric.continuous_iff.mp hφw_cont (0, 0) (δ / (2 * r₂))
      (by positivity)
    refine ⟨min (η₀ / 2) (1 / 8), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun ε₁ hε₁ ε₂ hε₂ ↦ ?_⟩
    have hdist_lt : dist (ε₁, ε₂) (0, 0) < η₀ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hmin : min (η₀ / 2) (1 / 8) ≤ η₀ / 2 := min_le_left _ _
      exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hε₁.1, hε₁.2],
        by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hε₂.1, hε₂.2]⟩
    have hlt := hball (ε₁, ε₂) hdist_lt
    rw [hφw0, Complex.dist_eq] at hlt
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r₂)).mp hlt
    dsimp only [φw] at hmul; linarith
  obtain ⟨η, hη_pos, hη_lt, hη_shift⟩ := hη_exists
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hgen⟩ := exists_generic_shift_params hg γ.2 hne S_vals X_vals hη_pos
  -- Step 5: shifted brick-wall curve `Γ' = w_ε • Γ₁` lies in `thickening δ Γ` and encloses `0`
  set wε : ℂ := ((Real.exp ε₂ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * ε₁) : ℂ)
  have hwε_norm : ‖wε‖ = Real.exp ε₂ := by
    dsimp only [wε]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one]
  have hwε_ne : wε ≠ 0 := mul_ne_zero (by exact_mod_cast Real.exp_ne_zero ε₂) (Circle.coe_ne_zero _)
  let mulW : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ wε hwε_ne
  let Γ' : Set ℂ := mulW '' Γ₁
  have hΓ'_J : IsJordanCurve Γ' :=
    hJ₁.image mulW.continuous.continuousOn mulW.injective.injOn
  have hΓ'_0 : (0 : ℂ) ∈ jordanInside Γ' := by
    dsimp only [Γ']; rw [← image_jordanInside_homeomorph]; exact ⟨0, h0_in₁, mul_zero wε⟩
  have hΓ'_th : Γ' ⊆ Metric.thickening δ Γ := by
    rintro _ ⟨z, hz₁, rfl⟩
    obtain ⟨w, hwΓ, hzw⟩ := Metric.mem_thickening_iff.mp (hΓ₁_th hz₁)
    rw [Metric.mem_thickening_iff]
    refine ⟨w, hwΓ, ?_⟩
    have hzn : ‖z‖ < r₂ := (mem_openAnnulus_iff.mp (hopen₁ hz₁)).2
    have hshift : dist (mulW z) z < δ / 2 := by
      change dist (wε * z) z < δ / 2
      rw [Complex.dist_eq, show wε * z - z = (wε - 1) * z by ring, norm_mul]
      calc ‖wε - 1‖ * ‖z‖ ≤ ‖wε - 1‖ * r₂ := mul_le_mul_of_nonneg_left hzn.le (norm_nonneg _)
        _ < δ / 2 := hη_shift ε₁ hε₁ ε₂ hε₂
    linarith [dist_triangle (mulW z) z w]
  -- Step 6: obtain compactly supported isotopy in `U_ℂ`, push to `HyperbolicSurface g hg`
  obtain ⟨K_ℂ, Φ_ℂ, hK_comp, hK_sub, hΦℂ_out, hΦℂ_img⟩ := hthick Γ' hΓ'_J hΓ'_th hΓ'_0
  obtain ⟨Φ_S, _, htrack⟩ := exists_surface_ambientIsotopy_of_annularCover_complex hg hne hW_open
    hW_inj hK_comp hK_sub Φ_ℂ hΦℂ_out
  obtain ⟨c', hc'_proj, hc'_per, hc'_img⟩ :=
    htrack hproj hper fun t ↦ hCA_sub ⟨Circle.exp (2 * Real.pi * t), by
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]⟩
  -- Step 7: verify `IsTransverseToGeodesicLifts hg γ.2 hne c'`
  let f' : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ Φ_S.finalHomeomorph (f u), Φ_S.finalHomeomorph.continuous.comp f.continuous⟩
  have hf'_inj : Function.Injective f' := Φ_S.finalHomeomorph.injective.comp hf_inj
  have hc'_inj : Function.Injective c' :=
    injective_equivariant_lift_of_injective_circleMap hg hf'_inj hne hc'_proj hc'_per
  have hc'_mem_Γ' : ∀ t : ℝ, (e (q (c' t)) : ℂ) ∈ Γ' := fun t ↦ by
    rw [hc'_img t, ← hΦℂ_img]
    exact ⟨(e (q (c t)) : ℂ), ⟨c t, ⟨t, rfl⟩, rfl⟩, rfl⟩
  let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
    annulusMap r₁ r₂ ''
      ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
        segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega))))
  let edge' (i : Fin (Lℤ.length - 1)) : Set ℂ := mulW '' edge i
  let V' : Set ℂ :=
    ⋃ (k : Fin Lℤ.length),
      {mulW (annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt (Lℤ[k.val]'k.isLt)))}
  have hΓ'_union : Γ' = ⋃ i : Fin (Lℤ.length - 1), edge' i := by
    dsimp only [Γ', edge']; rw [hΓ₁_union, Set.image_iUnion]
  have hedge'_inter : ∀ i j : Fin (Lℤ.length - 1), i ≠ j → edge' i ∩ edge' j ⊆ V' := by
    intro i j hij z ⟨hi, hj⟩
    obtain ⟨w, hw1, rfl⟩ := hi
    obtain ⟨w', hw2, hw'eq⟩ := hj
    have hww' : w = w' := mulW.injective hw'eq.symm
    rcases hedge_inter i j hij ⟨hw1, hww' ▸ hw2⟩ with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, by simp [h1]⟩
    · rw [Set.mem_singleton_iff] at h2
      exact Set.mem_iUnion.mpr ⟨⟨i.val + 1, by omega⟩, by simp [h2]⟩
  have htrans : IsTransverseToGeodesicLifts hg γ.2 hne c' := by
    intro t₀ δ hmem
    set w₀ := h⁻¹ • c' t₀
    set α₀ := Real.log w₀.im / ℓ
    set k : ℤ := -⌊α₀⌋
    set t₁ : ℝ := t₀ + (k : ℝ)
    let δ₁ : hyperbolicSurfaceGroup g hg := γ ^ k * δ
    have hδ₁_coe : (δ₁ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) ^ k * (δ : PSL(2, ℝ)) := by simp [δ₁]
    have hc't₁ : c' t₁ = ((γ : PSL(2, ℝ)) ^ k) • c' t₀ := eq_zpow_smul_of_add_one hc'_per k t₀
    have hw₁_eq : ((h⁻¹ • c' t₁ : ℍ) : ℂ) = Real.exp ((k : ℝ) * ℓ) * (w₀ : ℂ) := by
      have hact : h⁻¹ • c' t₁ = (h⁻¹ * (γ : PSL(2, ℝ)) ^ k * h) • w₀ := by
        rw [hc't₁]; dsimp [w₀]; simp [mul_smul, smul_inv_smul]
      rw [hact]
      exact coe_conj_zpow_smul_hyperbolicAxisFrame hg γ.2 hne k w₀
    have hw₁_im : (h⁻¹ • c' t₁).im = Real.exp ((k : ℝ) * ℓ) * w₀.im := by
      rw [UpperHalfPlane.im, hw₁_eq, Complex.im_ofReal_mul]; rfl
    have hα₁ : Real.log (h⁻¹ • c' t₁).im / ℓ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hw₁_im, Real.log_mul (Real.exp_ne_zero _) w₀.im_pos.ne', Real.log_exp,
        add_div, mul_div_cancel_right₀ _ hℓ.ne']
      dsimp only [k, α₀]; rw [Int.cast_neg]
      exact ⟨by linarith [Int.floor_le α₀], by linarith [Int.lt_floor_add_one α₀]⟩
    have hs₁ :
        (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im ∈ Set.Icc (Real.log r₁ - 1) (Real.log r₂ + 1) := by
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc'_mem_Γ' t₁
      have hnorm : ‖(e (q (c' t₁)) : ℂ)‖ = Real.exp ε₂ * ‖z₁‖ := by
        rw [← hz₁_eq]; change ‖wε * z₁‖ = _; rw [norm_mul, hwε_norm]
      rw [norm_annularCoverToComplZero_quot] at hnorm
      have hz₁_ann := mem_openAnnulus_iff.mp (hopen₁ hz₁)
      have hlog : (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im = ε₂ + Real.log ‖z₁‖ := by
        have := congrArg Real.log hnorm
        rw [Real.log_exp, Real.log_mul (Real.exp_ne_zero _) (by linarith [hz₁_ann.1]),
          Real.log_exp] at this
        exact this
      rw [hlog]
      have hl1 : Real.log r₁ < Real.log ‖z₁‖ := Real.log_lt_log hr₁ hz₁_ann.1
      have hl2 : Real.log ‖z₁‖ < Real.log r₂ :=
        Real.log_lt_log (hr₁.trans hz₁_ann.1) hz₁_ann.2
      exact ⟨by linarith [hε₂.1, hη_lt], by linarith [hε₂.2, hη_lt]⟩
    have hc't₁_K : c' t₁ ∈ K_ℍ := by
      refine ⟨(Real.log (h⁻¹ • c' t₁).im / ℓ, (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im),
        ⟨hα₁, hs₁⟩, ?_⟩
      dsimp only [liftPt]
      have hmk : UpperHalfPlane.mk
          ⟨(h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im *
              Real.exp (Real.log (h⁻¹ • c' t₁).im / ℓ * ℓ),
           Real.exp (Real.log (h⁻¹ • c' t₁).im / ℓ * ℓ)⟩ (Real.exp_pos _) = h⁻¹ • c' t₁ := by
        apply UpperHalfPlane.ext_re_im
        · simp [div_mul_cancel₀ _ hℓ.ne', Real.exp_log (h⁻¹ • c' t₁).im_pos,
            div_mul_cancel₀ _ (h⁻¹ • c' t₁).im_pos.ne']
        · simp [div_mul_cancel₀ _ hℓ.ne', Real.exp_log (h⁻¹ • c' t₁).im_pos]
      rw [hmk, smul_inv_smul]
    have hmem₁ : c' t₁ ∈ (δ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
      rw [hc't₁, hδ₁_coe, mul_smul]; exact Set.smul_mem_smul_set hmem
    obtain ⟨δ₀, hδ₀_F, hax_eq⟩ := hF_cov δ₁ ⟨c' t₁, hmem₁, hc't₁_K⟩
    set A : SL(2, ℝ) := (QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)).choose
    have hA_eq : (A : PSL(2, ℝ)) = h⁻¹ * (δ₀ : PSL(2, ℝ)) * h :=
      (QuotientGroup.mk_surjective (h⁻¹ * (δ₀ : PSL(2, ℝ)) * h)).choose_spec
    have hgen_δ₀ := hgen δ₀ hδ₀_F
    have hside_iff : ∀ z : ℍ,
        (sideForm (A : PSL(2, ℝ)) (h⁻¹ • z : ℍ) < 0 ↔
          z ∈ leftHalfPlane ((δ₀ : PSL(2, ℝ)) * h)) ∧
        (0 < sideForm (A : PSL(2, ℝ)) (h⁻¹ • z : ℍ) ↔
          z ∈ rightHalfPlane ((δ₀ : PSL(2, ℝ)) * h)) ∧
        (sideForm (A : PSL(2, ℝ)) (h⁻¹ • z : ℍ) = 0 ↔
          z ∈ (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne) := fun z ↦ by
      have hinv : (A : PSL(2, ℝ))⁻¹ • (h⁻¹ • z) = ((δ₀ : PSL(2, ℝ)) * h)⁻¹ • z := by
        rw [hA_eq, ← mul_smul]; congr 1; group
      refine ⟨?_, ?_, ?_⟩
      · rw [← mem_leftHalfPlane_iff_sideForm_neg, mem_leftHalfPlane_iff, mem_leftHalfPlane_iff,
          hinv]
      · rw [← mem_rightHalfPlane_iff_sideForm_pos, mem_rightHalfPlane_iff, mem_rightHalfPlane_iff,
          hinv]
      · rw [← mem_range_geodesicLine_iff_sideForm_eq_zero,
          smul_hyperbolicAxis_eq_range_geodesicLine,
          mem_range_geodesicLine_iff, mem_range_geodesicLine_iff, hinv]
    have hdir_c' : ∀ t : ℝ, (e (q (c' t)) : ℂ) / (‖(e (q (c' t)) : ℂ)‖ : ℂ) =
        (Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • c' t).im / ℓ)) : ℂ) := fun t ↦ by
      rw [norm_annularCoverToComplZero_quot, coe_annularCoverToComplZero_quot]
      change (((Real.exp _ : ℝ) : ℂ) * (Circle.exp _ : ℂ)) / ((Real.exp _ : ℝ) : ℂ) = _
      exact mul_div_cancel_left₀ _ (by exact_mod_cast Real.exp_ne_zero _)
    -- Show `(e (q (c' t₁)) : ℂ) ∉ V'`
    have hnotV' : (e (q (c' t₁)) : ℂ) ∉ V' := by
      intro hv
      obtain ⟨kV, hv_eq⟩ := Set.mem_iUnion.mp hv
      simp only [Set.mem_singleton_iff] at hv_eq
      set pV := Lℤ[kV.val]'kV.isLt
      have hpV_mem : pV ∈ Lℤ := List.getElem_mem kV.isLt
      have hpV_im := him kV.val kV.isLt
      have hNpos : (0 : ℝ) < 2 * N := by positivity
      have hyV_pos : 0 < (pV.2 : ℝ) / (2 * N : ℝ) := div_pos (by exact_mod_cast hpV_im.1) hNpos
      have hrV_pos : 0 < r₁ + (r₂ - r₁) * ((pV.2 : ℝ) / (2 * N : ℝ)) := by nlinarith
      have hre_z : (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt pV).re = (pV.1 : ℝ) / (2 * N : ℝ) := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, intGridPt_re]
        ring
      have him_z : (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt pV).im = (pV.2 : ℝ) / (2 * N : ℝ) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, intGridPt_im]
        ring
      have hnorm_v : ‖mulW (annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) * intGridPt pV))‖ =
          Real.exp (sOfInt pV.2 + ε₂) := by
        change ‖wε * annulusMap r₁ r₂ _‖ = _
        rw [norm_mul, hwε_norm, norm_annulusMap hr₁ hr₁₂ (him_z ▸ hyV_pos.le), him_z,
          Real.exp_add, Real.exp_log hrV_pos, mul_comm]
      have hs_eq : (h⁻¹ • c' t₁).re / (h⁻¹ • c' t₁).im = sOfInt pV.2 + ε₂ := by
        have h1 := congrArg norm hv_eq
        rw [norm_annularCoverToComplZero_quot, hnorm_v] at h1
        exact Real.exp_injective h1
      have hdir_v := dir_mul_annulusMap hr₁ hr₁₂ (ε₁ := ε₁) (ε₂ := ε₂)
        (him_z ▸ hyV_pos.le) hre_z
      have hcirc_eq : Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • c' t₁).im / ℓ)) =
          Circle.exp (2 * Real.pi * (xOfInt pV.1 + ε₁)) :=
        Circle.coe_injective (by rw [← hdir_c' t₁, hv_eq]; exact hdir_v)
      obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp hcirc_eq
      have hm_mem : m ∈ Finset.Icc (-2 : ℤ) 2 := by
        have hx0 : 0 ≤ xOfInt pV.1 := sub_nonneg.mpr (Int.floor_le _)
        have hx1 : xOfInt pV.1 < 1 := by linarith [Int.lt_floor_add_one ((pV.1 : ℝ) / (2 * N : ℝ))]
        have hm_lo : (-2 : ℝ) < (m : ℝ) := by linarith [hα₁.1, hε₁.2, hη_lt]
        have hm_hi : (m : ℝ) < 2 := by linarith [hα₁.2, hε₁.1, hη_lt]
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hm_lo.le, by exact_mod_cast hm_hi.le⟩
      have hY_eq : (h⁻¹ • c' t₁).im = Real.exp ((xOfInt pV.1 + (m : ℝ) + ε₁) * ℓ) := by
        have h1 : Real.log (h⁻¹ • c' t₁).im = (xOfInt pV.1 + (m : ℝ) + ε₁) * ℓ := by
          have := congrArg (· * ℓ) hm; rw [div_mul_cancel₀ _ hℓ.ne'] at this; linarith
        rw [← h1, Real.exp_log (h⁻¹ • c' t₁).im_pos]
      have hzero : sideForm (A : PSL(2, ℝ)) (h⁻¹ • c' t₁ : ℍ) = 0 :=
        (hside_iff (c' t₁)).2.2.mpr (hax_eq ▸ hmem₁)
      have hcoe_w : ((h⁻¹ • c' t₁ : ℍ) : ℂ) =
          (((h⁻¹ • c' t₁).im * (sOfInt pV.2 + ε₂) : ℝ) : ℂ) +
            (((h⁻¹ • c' t₁).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [← hs_eq, mul_div_cancel₀ _ (h⁻¹ • c' t₁).im_pos.ne']
        · simp
      rw [hcoe_w, sideForm_mul_add_I_eq, hY_eq] at hzero
      have hS_mem : sOfInt pV.2 ∈ S_vals :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨pV, hpV_mem, rfl⟩)
      have hX_mem : xOfInt pV.1 ∈ X_vals :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨pV, hpV_mem, rfl⟩)
      exact (hgen_δ₀.2 (xOfInt pV.1) hX_mem m hm_mem).2 (sOfInt pV.2) hS_mem hzero
    -- Pick the unique edge `edge' i₀` containing `(e (q (c' t₁)) : ℂ)`
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hΓ'_union ▸ hc'_mem_Γ' t₁)
    let Fother : Set ℂ := (⋃ (j : Fin (Lℤ.length - 1)) (_ : j ≠ i₀), edge' j) ∪ V'
    have hFother_cl : IsClosed Fother := by
      have hedge_cl : ∀ j : Fin (Lℤ.length - 1), IsClosed (edge' j) := fun j ↦ by
        have hseg : IsCompact (segment ℝ (intGridPt (Lℤ[j.val]'(by omega)))
            (intGridPt (Lℤ[j.val + 1]'(by omega)))) := by
          rw [segment_eq_image]
          exact isCompact_Icc.image (by fun_prop)
        exact (((hseg.image (continuous_const.mul continuous_id)).image
          (continuous_annulusMap r₁ r₂)).image mulW.continuous).isClosed
      have hV'_cl : IsClosed V' := isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton
      exact (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
        hedge_cl j).union hV'_cl
    have hnot_Fother : (e (q (c' t₁)) : ℂ) ∉ Fother := by
      rintro (hother | hv)
      · obtain ⟨j, hjne, hjmem⟩ := Set.mem_iUnion₂.mp hother
        exact hnotV' (hedge'_inter i₀ j hjne.symm ⟨hi₀, hjmem⟩)
      · exact hnotV' hv
    have hcont_c' : Continuous (fun t : ℝ ↦ (e (q (c' t)) : ℂ)) :=
      continuous_subtype_val.comp (e.continuous.comp (continuous_quot_mk.comp c'.continuous))
    obtain ⟨ε_nb, hε_nb, hnb_sub⟩ := Metric.isOpen_iff.mp
      (hFother_cl.isOpen_compl.preimage hcont_c') t₁ hnot_Fother
    have hnb_edge : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb), (e (q (c' t)) : ℂ) ∈ edge' i₀ := by
      intro t ht
      have hnotF : (e (q (c' t)) : ℂ) ∉ Fother := hnb_sub (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hΓ'_union ▸ hc'_mem_Γ' t)
      by_cases hjeq : j = i₀
      · exact hjeq ▸ hj
      · exact absurd (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hjeq, hj⟩)) hnotF
    -- Compose a strictly monotone coordinate with `((δ * h)⁻¹ • c' t).re`
    set B : SL(2, ℝ) := (QuotientGroup.mk_surjective (h⁻¹ * (δ₁ : PSL(2, ℝ)) * h)).choose
    have hB_eq : (B : PSL(2, ℝ)) = h⁻¹ * (δ₁ : PSL(2, ℝ)) * h :=
      (QuotientGroup.mk_surjective (h⁻¹ * (δ₁ : PSL(2, ℝ)) * h)).choose_spec
    have hrg_B : Set.range (geodesicLine (B : PSL(2, ℝ))) =
        Set.range (geodesicLine (A : PSL(2, ℝ))) := by
      have hrg_δ : Set.range (geodesicLine ((δ₁ : PSL(2, ℝ)) * h)) =
          Set.range (geodesicLine ((δ₀ : PSL(2, ℝ)) * h)) := by
        rw [← smul_hyperbolicAxis_eq_range_geodesicLine,
          ← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hax_eq
      have hrg_smul : ∀ g : PSL(2, ℝ),
          Set.range (geodesicLine (h⁻¹ * g)) = h⁻¹ • Set.range (geodesicLine g) := fun g ↦ by
        ext z; simp only [Set.mem_range, Set.mem_smul_set]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨geodesicLine g t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩,
          fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩⟩
      rw [hB_eq, hA_eq, mul_assoc, mul_assoc, hrg_smul, hrg_smul, hrg_δ]
    have hcomp_quad : ∀ (u : ℝ → ℝ) (a b c d e_d f_d : ℝ),
        Continuous u →
        Set.InjOn u (Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) →
        (∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
          sideForm (A : PSL(2, ℝ)) (h⁻¹ • c' t : ℍ) = a * (u t) ^ 2 + b * (u t) + c) →
        (∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
          Complex.normSq (-(B 1 0 : ℂ) * ((h⁻¹ • c' t : ℍ) : ℂ) + (B 0 0 : ℂ)) =
            d * (u t) ^ 2 + e_d * (u t) + f_d) →
        b ^ 2 - 4 * a * c ≠ 0 →
        ∃ ε' > 0,
          StrictMonoOn (fun t ↦ (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re)
            (Set.Ioo (t₀ - ε') (t₀ + ε')) ∨
          StrictAntiOn (fun t ↦ (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re)
            (Set.Ioo (t₀ - ε') (t₀ + ε')) := by
      intro u a b c d e_d f_d hu_cont hu_inj hside_u hden_u hdisc_u
      have ht₁_mem : t₁ ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) := ⟨by linarith, by linarith⟩
      have hroot_u : a * (u t₁) ^ 2 + b * (u t₁) + c = 0 := by
        rw [← hside_u t₁ ht₁_mem]; exact (hside_iff (c' t₁)).2.2.mpr (hax_eq ▸ hmem₁)
      have hden0 : 0 < d * (u t₁) ^ 2 + e_d * (u t₁) + f_d := by
        rw [← hden_u t₁ ht₁_mem]
        exact (re_inv_smul_eq_sideForm_div_normSq B (h⁻¹ • c' t₁)).2
      obtain ⟨δu, hδu, hrat⟩ :=
        exists_strictMono_or_strictAnti_of_quad_div_pos hroot_u hdisc_u hden0
      obtain ⟨ε₂', hε₂', hu_ball⟩ := Metric.continuous_iff.mp hu_cont t₁ δu hδu
      set ε_fin : ℝ := min ε_nb ε₂'
      have hε_fin : 0 < ε_fin := lt_min hε_nb hε₂'
      have hmono := hu_cont.continuousOn.strictMonoOn_of_injOn_Ioo
        (by linarith : t₁ - ε_nb < t₁ + ε_nb) hu_inj
      have hsub_nb : ∀ t ∈ Set.Ioo (t₀ - ε_fin) (t₀ + ε_fin),
          t + (k : ℝ) ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) ∧
          u (t + (k : ℝ)) ∈ Set.Ioo (u t₁ - δu) (u t₁ + δu) := fun t ht ↦ by
        have h1 : t + (k : ℝ) ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) :=
          ⟨by linarith [ht.1, min_le_left ε_nb ε₂'], by linarith [ht.2, min_le_left ε_nb ε₂']⟩
        have h2 : |u (t + (k : ℝ)) - u t₁| < δu := by
          simpa [Real.dist_eq] using hu_ball (t + (k : ℝ)) (by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [ht.1, min_le_right ε_nb ε₂'],
              by linarith [ht.2, min_le_right ε_nb ε₂']⟩)
        exact ⟨h1, ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
      have hshift_re : ∀ t : ℝ, (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re =
          ((B : PSL(2, ℝ))⁻¹ • (h⁻¹ • c' (t + (k : ℝ)))).re := fun t ↦ by
        congr 1
        rw [hB_eq, eq_zpow_smul_of_add_one hc'_per k t, hδ₁_coe]
        change _ = (h⁻¹ * ((γ : PSL(2, ℝ)) ^ k * (δ : PSL(2, ℝ))) * h)⁻¹ •
          (h⁻¹ • ((γ : PSL(2, ℝ)) ^ k • c' t))
        rw [← mul_smul, ← mul_smul]
        congr 1; group
      have hre_rat :
          (∀ t ∈ Set.Ioo (t₀ - ε_fin) (t₀ + ε_fin),
            (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re =
              (a * (u (t + (k : ℝ))) ^ 2 + b * (u (t + (k : ℝ))) + c) /
              (d * (u (t + (k : ℝ))) ^ 2 + e_d * (u (t + (k : ℝ))) + f_d)) ∨
          (∀ t ∈ Set.Ioo (t₀ - ε_fin) (t₀ + ε_fin),
            (((δ : PSL(2, ℝ)) * h)⁻¹ • c' t).re =
              -((a * (u (t + (k : ℝ))) ^ 2 + b * (u (t + (k : ℝ))) + c) /
                (d * (u (t + (k : ℝ))) ^ 2 + e_d * (u (t + (k : ℝ))) + f_d))) := by
        rcases sideForm_eq_or_neg_of_range_geodesicLine_eq hrg_B with hpos | hneg
        · left; intro t ht
          rw [hshift_re t, (re_inv_smul_eq_sideForm_div_normSq B _).1, hpos,
            hside_u _ (hsub_nb t ht).1, hden_u _ (hsub_nb t ht).1]
        · right; intro t ht
          rw [hshift_re t, (re_inv_smul_eq_sideForm_div_normSq B _).1, hneg,
            hside_u _ (hsub_nb t ht).1, hden_u _ (hsub_nb t ht).1, neg_div]
      refine ⟨ε_fin, hε_fin, ?_⟩
      rcases hre_rat with hpos | hneg <;> rcases hmono with hinc | hdec <;>
        rcases hrat with hrinc | hrdec
      · left; intro x hx y hy hxy
        dsimp only; rw [hpos x hx, hpos y hy]
        exact hrinc (hsub_nb x hx).2 (hsub_nb y hy).2
          (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · right; intro x hx y hy hxy
        dsimp only; rw [hpos x hx, hpos y hy]
        exact hrdec (hsub_nb x hx).2 (hsub_nb y hy).2
          (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · right; intro x hx y hy hxy
        dsimp only; rw [hpos x hx, hpos y hy]
        exact hrinc (hsub_nb y hy).2 (hsub_nb x hx).2
          (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · left; intro x hx y hy hxy
        dsimp only; rw [hpos x hx, hpos y hy]
        exact hrdec (hsub_nb y hy).2 (hsub_nb x hx).2
          (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · right; intro x hx y hy hxy
        dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
        exact hrinc (hsub_nb x hx).2 (hsub_nb y hy).2
          (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · left; intro x hx y hy hxy
        dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
        exact hrdec (hsub_nb x hx).2 (hsub_nb y hy).2
          (hinc (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · left; intro x hx y hy hxy
        dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
        exact hrinc (hsub_nb y hy).2 (hsub_nb x hx).2
          (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
      · right; intro x hx y hy hxy
        dsimp only; rw [hneg x hx, hneg y hy, neg_lt_neg_iff]
        exact hrdec (hsub_nb y hy).2 (hsub_nb x hx).2
          (hdec (hsub_nb x hx).1 (hsub_nb y hy).1 (by linarith))
    -- Case split on vertical (`p.1 = q.1`) vs horizontal (`p.2 = q.2`) grid edge `edge' i₀`
    set pA₀ := Lℤ[i₀.val]'(by omega)
    set pB₀ := Lℤ[i₀.val + 1]'(by omega)
    have hadj₀ : IntGridAdj pA₀ pB₀ := List.isChain_iff_getElem.mp hch i₀.val (by omega)
    have hpA_mem : pA₀ ∈ Lℤ := List.getElem_mem (by omega)
    have hpA_im := him i₀.val (by omega)
    have hpB_im := him (i₀.val + 1) (by omega)
    have hNpos : (0 : ℝ) < 2 * N := by positivity
    rcases hadj₀ with ⟨hx_eq, _⟩ | ⟨hy_eq, _⟩
    · -- Vertical edge: `(h⁻¹ • c' t).im` is constant on `(t₁ - ε_nb, t₁ + ε_nb)`
      have hdir_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
          Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • c' t).im / ℓ)) =
            Circle.exp (2 * Real.pi * (xOfInt pA₀.1 + ε₁)) := by
        intro t ht
        obtain ⟨_, ⟨_, ⟨z, hz_seg, rfl⟩, rfl⟩, hzeq⟩ := hnb_edge t ht
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
        have hre_seg : (a • intGridPt pA₀ + b • intGridPt pB₀).re = (pA₀.1 : ℝ) := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, intGridPt_re, hx_eq]
          linear_combination (pB₀.1 : ℝ) * hab
        have him_seg_pos : 0 < (a • intGridPt pA₀ + b • intGridPt pB₀).im := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, intGridPt_im]
          have h1 : (0 : ℝ) < (pA₀.2 : ℝ) := by exact_mod_cast hpA_im.1
          have h2 : (0 : ℝ) < (pB₀.2 : ℝ) := by exact_mod_cast hpB_im.1
          rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
        have him_sc_pos : 0 < (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
            (a • intGridPt pA₀ + b • intGridPt pB₀)).im := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos (by positivity) him_seg_pos
        have hre_sc : (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
            (a • intGridPt pA₀ + b • intGridPt pB₀)).re = (pA₀.1 : ℝ) / (2 * N : ℝ) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_seg]
          ring
        apply Circle.coe_injective
        rw [← hdir_c' t, ← hzeq]
        exact dir_mul_annulusMap hr₁ hr₁₂ (ε₁ := ε₁) (ε₂ := ε₂) him_sc_pos.le hre_sc
      let αfn : ℝ → ℝ := fun t ↦ Real.log (h⁻¹ • c' t).im / ℓ
      have hαfn_cont : Continuous αfn := by
        have him' : Continuous (fun t : ℝ ↦ (h⁻¹ • c' t).im) :=
          Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
            ((continuous_const_smul h⁻¹).comp c'.continuous))
        exact (continuous_iff_continuousAt.mpr fun t ↦
          (Real.continuousAt_log (h⁻¹ • c' t).im_pos.ne').comp (f := fun s : ℝ ↦
            (h⁻¹ • c' s).im) him'.continuousAt).div_const ℓ
      obtain ⟨m₀, hm₀⟩ := circleExp2Pi_eq_iff.mp (hdir_const t₁ ⟨by linarith, by linarith⟩)
      have hα_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb), αfn t = αfn t₁ := by
        intro t ht
        let d : ℝ → ℝ := fun s ↦ αfn s - (xOfInt pA₀.1 + ε₁)
        have hd_cont : Continuous d := hαfn_cont.sub continuous_const
        have hd_t₁ : d t₁ = (m₀ : ℝ) := by dsimp [d, αfn]; linarith
        let U₁ : Set ℝ := Metric.ball (m₀ : ℝ) (1 / 2)
        let U₂ : Set ℝ := (Metric.closedBall (m₀ : ℝ) (1 / 2))ᶜ
        have hcov : d '' Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb) ⊆ U₁ ∪ U₂ := by
          rintro _ ⟨s, hs, rfl⟩
          obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hdir_const s hs)
          have hdm : d s = (m : ℝ) := by dsimp [d, αfn]; linarith
          rw [hdm]
          by_cases hmeq : m = m₀
          · exact Or.inl (hmeq ▸ Metric.mem_ball_self (by norm_num))
          · right
            change ¬ dist (m : ℝ) (m₀ : ℝ) ≤ 1 / 2
            rw [Real.dist_eq]
            have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by
              have : (1 : ℤ) ≤ |m - m₀| := Int.one_le_abs (sub_ne_zero.mpr hmeq)
              exact_mod_cast this
            linarith
        have hdisjU : Disjoint U₁ U₂ :=
          disjoint_compl_right.mono_left Metric.ball_subset_closedBall
        have hconn : IsPreconnected (d '' Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) :=
          isPreconnected_Ioo.image d hd_cont.continuousOn
        have hdt_U₁ : d t ∈ U₁ := by
          by_contra hnot
          have hdt_U₂ : d t ∈ U₂ := (hcov ⟨t, ht, rfl⟩).resolve_left hnot
          obtain ⟨w, _, hw1, hw2⟩ := hconn U₁ U₂ isOpen_ball isClosed_closedBall.isOpen_compl hcov
            ⟨d t₁, ⟨t₁, ⟨by linarith, by linarith⟩, rfl⟩,
              hd_t₁ ▸ Metric.mem_ball_self (by norm_num)⟩
            ⟨d t, ⟨t, ht, rfl⟩, hdt_U₂⟩
          exact Set.disjoint_left.mp hdisjU hw1 hw2
        obtain ⟨mt, hmt⟩ := circleExp2Pi_eq_iff.mp (hdir_const t ht)
        have hdt_eq : d t = (mt : ℝ) := by dsimp [d, αfn]; linarith
        have hmeq : mt = m₀ := by
          by_contra hne_m
          have h1 : |(mt : ℝ) - (m₀ : ℝ)| < 1 / 2 := by
            simpa [U₁, Metric.mem_ball, Real.dist_eq, hdt_eq] using hdt_U₁
          have h2 : (1 : ℝ) ≤ |(mt : ℝ) - (m₀ : ℝ)| := by
            have : (1 : ℤ) ≤ |mt - m₀| := Int.one_le_abs (sub_ne_zero.mpr hne_m)
            exact_mod_cast this
          linarith
        dsimp [d] at hdt_eq hd_t₁; rw [hmeq] at hdt_eq; linarith
      set Y₀ : ℝ := Real.exp ((xOfInt pA₀.1 + (m₀ : ℝ) + ε₁) * ℓ)
      have hY_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb), (h⁻¹ • c' t).im = Y₀ := by
        intro t ht
        have h1 : Real.log (h⁻¹ • c' t).im / ℓ = xOfInt pA₀.1 + ε₁ + m₀ :=
          (hα_const t ht).trans hm₀
        have h2 : Real.log (h⁻¹ • c' t).im = (xOfInt pA₀.1 + (m₀ : ℝ) + ε₁) * ℓ := by
          have := congrArg (· * ℓ) h1; rw [div_mul_cancel₀ _ hℓ.ne'] at this; linarith
        dsimp only [Y₀]; rw [← h2, Real.exp_log (h⁻¹ • c' t).im_pos]
      have hm₀_mem : m₀ ∈ Finset.Icc (-2 : ℤ) 2 := by
        have hx0 : 0 ≤ xOfInt pA₀.1 := sub_nonneg.mpr (Int.floor_le _)
        have hx1 : xOfInt pA₀.1 < 1 := by
          linarith [Int.lt_floor_add_one ((pA₀.1 : ℝ) / (2 * N : ℝ))]
        have hm_lo : (-2 : ℝ) < (m₀ : ℝ) := by linarith [hα₁.1, hε₁.2, hη_lt, hm₀]
        have hm_hi : (m₀ : ℝ) < 2 := by linarith [hα₁.2, hε₁.1, hη_lt, hm₀]
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hm_lo.le, by exact_mod_cast hm_hi.le⟩
      have hX_mem : xOfInt pA₀.1 ∈ X_vals :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨pA₀, hpA_mem, rfl⟩)
      have hdisc_s : ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * Y₀) ^ 2 -
          4 * (-(A 1 0 * A 1 1) * Y₀ ^ 2) * (-(A 1 0 * A 1 1) * Y₀ ^ 2 - A 0 0 * A 0 1) ≠ 0 := by
        rw [disc_sideForm_fixed_height]
        exact mul_ne_zero (pow_ne_zero 2 (Real.exp_ne_zero _))
          (hgen_δ₀.2 (xOfInt pA₀.1) hX_mem m₀ hm₀_mem).1
      let sfn : ℝ → ℝ := fun t ↦ (h⁻¹ • c' t).re / (h⁻¹ • c' t).im
      have hsfn_cont : Continuous sfn :=
        (Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp
          ((continuous_const_smul h⁻¹).comp c'.continuous))).div
          (Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
            ((continuous_const_smul h⁻¹).comp c'.continuous)))
          fun t ↦ (h⁻¹ • c' t).im_pos.ne'
      have hsfn_inj : Set.InjOn sfn (Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) := by
        intro a ha b hb hab
        apply hc'_inj; apply MulAction.injective h⁻¹
        apply UpperHalfPlane.ext_re_im
        · have hY_ne : Y₀ ≠ 0 := Real.exp_ne_zero _
          have ha' : (h⁻¹ • c' a).re = sfn a * Y₀ := by
            dsimp [sfn]; rw [hY_const a ha, div_mul_cancel₀ _ hY_ne]
          have hb' : (h⁻¹ • c' b).re = sfn b * Y₀ := by
            dsimp [sfn]; rw [hY_const b hb, div_mul_cancel₀ _ hY_ne]
          rw [ha', hb', hab]
        · rw [hY_const a ha, hY_const b hb]
      have hcoe_v : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
          ((h⁻¹ • c' t : ℍ) : ℂ) = ((Y₀ * sfn t : ℝ) : ℂ) + ((Y₀ : ℝ) : ℂ) * Complex.I := by
        intro t ht
        have himt := hY_const t ht
        have hY_ne : Y₀ ≠ 0 := Real.exp_ne_zero _
        apply Complex.ext
        · simp [sfn, himt, mul_div_cancel₀ _ hY_ne]
        · simp [himt]
      refine hcomp_quad sfn (-(A 1 0 * A 1 1) * Y₀ ^ 2) ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * Y₀)
        (-(A 1 0 * A 1 1) * Y₀ ^ 2 - A 0 0 * A 0 1)
        ((B 1 0 * Y₀) ^ 2) (-2 * B 1 0 * B 0 0 * Y₀) (B 0 0 ^ 2 + (B 1 0 * Y₀) ^ 2)
        hsfn_cont hsfn_inj (fun t ht ↦ by rw [hcoe_v t ht, sideForm_mul_add_I_eq]; ring)
        (fun t ht ↦ by rw [hcoe_v t ht]; simp [Complex.normSq_apply]; ring) hdisc_s
    · -- Horizontal edge: `(h⁻¹ • c' t).re / (h⁻¹ • c' t).im` is constant near `t₁`
      set s' : ℝ := sOfInt pA₀.2 + ε₂
      have hs_const : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
          (h⁻¹ • c' t).re / (h⁻¹ • c' t).im = s' := by
        intro t ht
        obtain ⟨_, ⟨_, ⟨z, hz_seg, rfl⟩, rfl⟩, hzeq⟩ := hnb_edge t ht
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
        have him_seg : (a • intGridPt pA₀ + b • intGridPt pB₀).im = (pA₀.2 : ℝ) := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, intGridPt_im, hy_eq]
          linear_combination (pB₀.2 : ℝ) * hab
        have him_sc : (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
            (a • intGridPt pA₀ + b • intGridPt pB₀)).im = (pA₀.2 : ℝ) / (2 * N : ℝ) := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_seg]
          ring
        have hy_pos : 0 < (pA₀.2 : ℝ) / (2 * N : ℝ) := div_pos (by exact_mod_cast hpA_im.1) hNpos
        have hr_pos : 0 < r₁ + (r₂ - r₁) * ((pA₀.2 : ℝ) / (2 * N : ℝ)) := by nlinarith
        have hnorm_eq := congrArg norm hzeq
        rw [norm_annularCoverToComplZero_quot] at hnorm_eq
        change ‖wε * annulusMap r₁ r₂ _‖ = _ at hnorm_eq
        rw [norm_mul, hwε_norm, norm_annulusMap hr₁ hr₁₂ (him_sc ▸ hy_pos.le), him_sc] at hnorm_eq
        have hexp_eq : Real.exp ((h⁻¹ • c' t).re / (h⁻¹ • c' t).im) = Real.exp s' := by
          rw [← hnorm_eq]; dsimp only [s', sOfInt]
          rw [Real.exp_add, Real.exp_log hr_pos, mul_comm]
        exact Real.exp_injective hexp_eq
      have hS_mem : sOfInt pA₀.2 ∈ S_vals :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨pA₀, hpA_mem, rfl⟩)
      have hdisc_Y : ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * s') ^ 2 -
          4 * (-(A 1 0 * A 1 1) * (s' ^ 2 + 1)) * (-(A 0 0 * A 0 1)) ≠ 0 := by
        rw [disc_sideForm_fixed_slope]; exact hgen_δ₀.1 (sOfInt pA₀.2) hS_mem
      let Yfn : ℝ → ℝ := fun t ↦ (h⁻¹ • c' t).im
      have hYfn_cont : Continuous Yfn :=
        Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
          ((continuous_const_smul h⁻¹).comp c'.continuous))
      have hYfn_inj : Set.InjOn Yfn (Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb)) := by
        intro a ha b hb hab
        apply hc'_inj; apply MulAction.injective h⁻¹
        apply UpperHalfPlane.ext_re_im
        · have ha' : (h⁻¹ • c' a).re = s' * Yfn a := by
            rw [← hs_const a ha]; dsimp [Yfn]
            exact (div_mul_cancel₀ _ (h⁻¹ • c' a).im_pos.ne').symm
          have hb' : (h⁻¹ • c' b).re = s' * Yfn b := by
            rw [← hs_const b hb]; dsimp [Yfn]
            exact (div_mul_cancel₀ _ (h⁻¹ • c' b).im_pos.ne').symm
          rw [ha', hb', hab]
        · exact hab
      have hcoe_h : ∀ t ∈ Set.Ioo (t₁ - ε_nb) (t₁ + ε_nb),
          ((h⁻¹ • c' t : ℍ) : ℂ) = ((Yfn t * s' : ℝ) : ℂ) + ((Yfn t : ℝ) : ℂ) * Complex.I := by
        intro t ht
        apply Complex.ext
        · simp [← hs_const t ht, Yfn, mul_div_cancel₀ _ (h⁻¹ • c' t).im_pos.ne']
        · simp [Yfn]
      refine hcomp_quad Yfn (-(A 1 0 * A 1 1) * (s' ^ 2 + 1)) ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * s')
        (-(A 0 0 * A 0 1))
        (B 1 0 ^ 2 * (s' ^ 2 + 1)) (-2 * B 1 0 * B 0 0 * s') (B 0 0 ^ 2)
        hYfn_cont hYfn_inj (fun t ht ↦ by rw [hcoe_h t ht, sideForm_mul_add_I_eq]; ring)
        (fun t ht ↦ by rw [hcoe_h t ht]; simp [Complex.normSq_apply]; ring) hdisc_Y
  -- Step 8: deduce finiteness of intersection from transversality
  have hf'_rg : Set.range f' = Φ_S.finalHomeomorph '' Set.range f := by
    ext x; simp [f']
  have hfin := finite_inter_closedGeodesicSet_of_isTransverseToGeodesicLifts hg
    hf'_inj hne hc'_proj hc'_per htrans
  exact ⟨Φ_S, c', hc'_proj, hc'_per, htrans, hf'_rg ▸ hfin⟩

end GeodesicTaming

/-! ### Section 2: Zero-Intersection Base Case via Annular Injectivity -/

section DisjointBaseCase

private lemma dist_to_hyperbolicAxis_le_of_ratio_le {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {z : ℍ} {M : ℝ}
    (hM : |((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • z).re /
      ((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • z).im| ≤ M) :
    ∃ t : ℝ, dist z (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) t) ≤
      2 * Real.arsinh (M / 2) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set w := h⁻¹ • z
  refine ⟨Real.log w.im, ?_⟩
  have hact : geodesicLine h (Real.log w.im) = h • geodesicLine 1 (Real.log w.im) := by
    rw [smul_geodesicLine, mul_one]
  rw [hact, show z = h • w from (smul_inv_smul h z).symm, dist_smul]
  rw [UpperHalfPlane.dist_eq]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply Real.arsinh_le_arsinh.mpr
  have hcdist : dist (w : ℂ) (geodesicLine 1 (Real.log w.im) : ℂ) = |w.re| := by
    rw [Complex.dist_eq, geodesicLine_one_apply, UpperHalfPlane.coe_mk]
    have hsub : (w : ℂ) - ⟨0, Real.exp (Real.log w.im)⟩ = (w.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [Real.exp_log w.im_pos]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have him : (geodesicLine 1 (Real.log w.im)).im = w.im := by
    rw [geodesicLine_one_apply, UpperHalfPlane.im, UpperHalfPlane.coe_mk]
    simp [Real.exp_log w.im_pos]
  rw [hcdist, him, Real.sqrt_mul_self w.im_pos.le]
  have hdiv : |w.re| / (2 * w.im) = |w.re / w.im| / 2 := by
    rw [abs_div, abs_of_pos w.im_pos]; ring
  rw [hdiv]; exact div_le_div_of_nonneg_right hM two_pos.le

private lemma isPreconnected_univ_upperHalfPlane : IsPreconnected (Set.univ : Set ℍ) := by
  have himg : UpperHalfPlane.coe '' (Set.univ : Set ℍ) = {z : ℂ | 0 < z.im} := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.im_pos, fun hz ↦ ⟨UpperHalfPlane.mk z hz, rfl⟩⟩
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hpre : IsPreconnected (UpperHalfPlane.coe '' (Set.univ : Set ℍ)) :=
    himg ▸ hconv.isPreconnected
  intro U V hU hV hcov hneU hneV
  have hUo : IsOpen (UpperHalfPlane.coe '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hVo : IsOpen (UpperHalfPlane.coe '' V) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV
  obtain ⟨z, ⟨w, _, rfl⟩, ⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩ := hpre _ _ hUo hVo
    (by rintro _ ⟨p, _, rfl⟩; rcases hcov (Set.mem_univ p) with h1 | h2
        · exact Or.inl ⟨p, h1, rfl⟩
        · exact Or.inr ⟨p, h2, rfl⟩)
    (let ⟨p, _, hp⟩ := hneU; ⟨(p : ℂ), ⟨p, Set.mem_univ p, rfl⟩, ⟨p, hp, rfl⟩⟩)
    (let ⟨p, _, hp⟩ := hneV; ⟨(p : ℂ), ⟨p, Set.mem_univ p, rfl⟩, ⟨p, hp, rfl⟩⟩)
  exact ⟨w, Set.mem_univ w, UpperHalfPlane.coe_injective hu_eq ▸ hu,
    UpperHalfPlane.coe_injective hv_eq ▸ hv⟩

/-- **Zero-intersection base case**: if an essential simple closed curve `Set.range f` with
`γ`-equivariant lift `c` (`γ ≠ 1`) is disjoint from `closedGeodesicSet hg γ`, then it is ambiently
isotopic to `closedGeodesicSet hg γ`. -/
theorem isAmbientlyIsotopicSet_closedGeodesicSet_of_disjoint {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (hdisj : Disjoint (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne)) :
    IsAmbientlyIsotopicSet (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) := by
  classical
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  let ψ : ℍ → ℂ := fun z ↦ (e (q z) : ℂ)
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (e.continuous.comp continuous_quot_mk)
  let ΓC : Set ℂ := ψ '' Set.range c
  let ΓG : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hΓG_eq : ψ '' L = ΓG := annularCoverToComplZero_image_axis hg γ.2 hne
  have ⟨hΓC_J, h0_C⟩ := isJordanCurve_and_zero_mem_jordanInside_of_equivariant_lift hg hf_inj hne
    hproj hper
  have hΓG_J : IsJordanCurve ΓG := isJordanCurve_sphere 0 zero_lt_one
  have h0_G : (0 : ℂ) ∈ jordanInside ΓG := zero_mem_jordanInside_unitSphere
  have hΓ_disj : Disjoint ΓC ΓG := by
    rw [← hΓG_eq, Set.disjoint_left]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨w, hwL, hweq⟩
    have hq_eq : q w = q (c t) := e.injective (Subtype.ext hweq)
    have hp_eq : hyperbolicSurfaceProj g hg w = hyperbolicSurfaceProj g hg (c t) :=
      congrArg pA hq_eq
    have hmemC : hyperbolicSurfaceProj g hg (c t) ∈ Set.range f := ⟨_, (hproj t).symm⟩
    have hmemG : hyperbolicSurfaceProj g hg (c t) ∈ G := by
      rw [← hp_eq]; dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨w, hwL, rfl⟩
    exact Set.disjoint_left.mp hdisj hmemC hmemG
  have hnest : JordanStrictlyEncloses ΓC ΓG ∨ JordanStrictlyEncloses ΓG ΓC := by
    rcases hΓC_J.disjoint_trichotomy hΓG_J hΓ_disj with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (jordanInside_subset_filledHull ΓG h0_G)
        (Set.disjoint_left.mp h3 (jordanInside_subset_filledHull ΓC h0_C))
  have hcore : ∀ {J₁ J₂ : Set ℂ},
      (J₁ = ΓC ∧ J₂ = ΓG) ∨ (J₁ = ΓG ∧ J₂ = ΓC) →
      IsJordanCurve J₁ → IsJordanCurve J₂ →
      (0 : ℂ) ∈ jordanInside J₁ → JordanStrictlyEncloses J₁ J₂ →
      IsAmbientlyIsotopicSet (Set.range f) G := by
    intro J₁ J₂ hpair hJ₁ hJ₂ h0_1 hEnc
    have hJ_union : J₁ ∪ J₂ = ΓC ∪ ΓG := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.union_comm _ _
    let K_ℂ : Set ℂ := closure (jordanAnnulus J₁ J₂)
    have hKℂ_eq : K_ℂ = filledHull J₂ \ jordanInside J₁ := hEnc.closure_jordanAnnulus hJ₁ hJ₂
    have hKℂ_comp : IsCompact K_ℂ := hKℂ_eq ▸ hJ₂.isCompact_filledHull.diff hJ₁.isOpen_jordanInside
    have h0_notK : (0 : ℂ) ∉ K_ℂ := fun h0K ↦ (hKℂ_eq ▸ h0K).2 h0_1
    have hJ₁_K : J₁ ⊆ K_ℂ := by
      rw [hKℂ_eq]; intro z hz
      exact ⟨jordanInside_subset_filledHull J₂ ((jordanStrictlyEncloses_def J₁ J₂).mp hEnc hz),
        fun hI ↦ (mem_jordanInside_iff.mp hI).2 hz⟩
    obtain ⟨z_min, hz_minK, hmin_le⟩ :=
      hKℂ_comp.exists_isMinOn (hJ₁.nonempty.mono hJ₁_K) continuous_norm.continuousOn
    set r_min : ℝ := ‖z_min‖
    have hr_min : 0 < r_min := norm_pos_iff.mpr fun h0 ↦ h0_notK (h0 ▸ hz_minK)
    obtain ⟨r_max, hr_max⟩ := hKℂ_comp.isBounded.subset_closedBall (0 : ℂ)
    set M₀ : ℝ := max (|Real.log r_min|) (|Real.log (max r_max 1)|)
    have hratio_le : ∀ z : ℍ, ψ z ∈ K_ℂ → |(h⁻¹ • z).re / (h⁻¹ • z).im| ≤ M₀ := by
      intro z hzK
      have hlo : r_min ≤ ‖ψ z‖ := hmin_le hzK
      have hhi : ‖ψ z‖ ≤ max r_max 1 :=
        (mem_closedBall_zero_iff.mp (hr_max hzK)).trans (le_max_left _ _)
      have hnorm : ‖ψ z‖ = Real.exp ((h⁻¹ • z).re / (h⁻¹ • z).im) :=
        norm_annularCoverToComplZero_quot hg γ.2 hne z
      rw [hnorm] at hlo hhi
      have h1 : Real.log r_min ≤ (h⁻¹ • z).re / (h⁻¹ • z).im := by
        rw [← Real.log_exp ((h⁻¹ • z).re / (h⁻¹ • z).im)]
        exact Real.log_le_log hr_min hlo
      have h2 : (h⁻¹ • z).re / (h⁻¹ • z).im ≤ Real.log (max r_max 1) := by
        rw [← Real.log_exp ((h⁻¹ • z).re / (h⁻¹ • z).im)]
        exact Real.log_le_log (Real.exp_pos _) hhi
      have hm1 : |Real.log r_min| ≤ M₀ := le_max_left _ _
      have hm2 : |Real.log (max r_max 1)| ≤ M₀ := le_max_right _ _
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log r_min)],
        by linarith [le_abs_self (Real.log (max r_max 1))]⟩
    let S_ℍ : Set ℍ := ψ ⁻¹' K_ℂ
    let O_ℍ : Set ℍ := ψ ⁻¹' jordanAnnulus J₁ J₂
    have hO_open : IsOpen O_ℍ := (hJ₁.isOpen_jordanAnnulus hJ₂).preimage hψ_cont
    have hS_cl : IsClosed S_ℍ := isClosed_closure.preimage hψ_cont
    have hψ_pre_ΓC : ψ ⁻¹' ΓC = Set.range c := by
      ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_range, ΓC]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, hzeq⟩
        have hq : q (c t) = q z := e.injective (Subtype.ext hzeq)
        obtain ⟨⟨η, hη⟩, hηeq⟩ := Quotient.exact hq
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hη
        have hzc : z = (γ ^ (-m)) • c t := by
          have h2 : (γ ^ m) • z = c t := hm ▸ hηeq
          rw [← h2, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
        exact ⟨t + (-m : ℤ), by rw [eq_zpow_smul_of_add_one hper (-m) t, ← hzc]⟩
      · rintro ⟨t, rfl⟩; exact ⟨c t, ⟨t, rfl⟩, rfl⟩
    have hψ_pre_ΓG : ψ ⁻¹' ΓG = L := by
      rw [← hΓG_eq]; ext z; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨w, hwL, hweq⟩
        have hq : q w = q z := e.injective (Subtype.ext hweq)
        obtain ⟨⟨η, hη⟩, hηeq⟩ := Quotient.exact hq
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hη
        have hzw : z = ((γ : PSL(2, ℝ)) ^ (-m)) • w := by
          have h1 : ((γ : PSL(2, ℝ)) ^ m) • z = w := by
            have hm' : (η : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) ^ m := by
              rw [← hm]; simp
            rw [← hm']; exact hηeq
          rw [← h1, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
        dsimp only [L] at hwL ⊢
        rw [hzw, ← zpow_smul_hyperbolicAxis hg γ.2 hne (-m)]
        exact Set.smul_mem_smul_set hwL
      · intro hzL; exact ⟨z, hzL, rfl⟩
    have hS_eq : S_ℍ = O_ℍ ∪ (Set.range c ∪ L) := by
      have hK_un : K_ℂ = jordanAnnulus J₁ J₂ ∪ (ΓC ∪ ΓG) := by
        rw [← hJ_union, ← hEnc.frontier_jordanAnnulus hJ₁ hJ₂,
          (hJ₁.isOpen_jordanAnnulus hJ₂).frontier_eq]
        exact (Set.union_sdiff_cancel subset_closure).symm
      rw [show S_ℍ = ψ ⁻¹' K_ℂ from rfl, hK_un, Set.preimage_union, Set.preimage_union,
        hψ_pre_ΓC, hψ_pre_ΓG]
    have hO_disj_bdry : Disjoint O_ℍ (Set.range c ∪ L) := by
      rw [← hψ_pre_ΓC, ← hψ_pre_ΓG, ← Set.preimage_union, ← hJ_union,
        ← hEnc.frontier_jordanAnnulus hJ₁ hJ₂, (hJ₁.isOpen_jordanAnnulus hJ₂).frontier_eq]
      exact Set.disjoint_left.mpr fun z hzO hzF ↦ hzF.2 hzO
    -- Key lemma: for any `δ` with `δ • L ≠ L`, `δ • (Set.range c ∪ L)` is disjoint from `S_ℍ`
    have hbdry_disj : ∀ δ : hyperbolicSurfaceGroup g hg,
        (δ : PSL(2, ℝ)) • L ≠ L →
        Disjoint ((δ : PSL(2, ℝ)) • (Set.range c ∪ L)) S_ℍ := by
      intro δ hδne
      have hδ_not_zpow : (δ : PSL(2, ℝ)) ∉ Subgroup.zpowers (γ : PSL(2, ℝ)) := by
        intro hzpow
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hzpow
        exact hδne (hm ▸ zpow_smul_hyperbolicAxis hg γ.2 hne m)
      have hδL_disj_L : Disjoint ((δ : PSL(2, ℝ)) • L) L :=
        (hax_disj δ δ.2).resolve_left hδne
      have hδc_disj_c : Disjoint ((δ : PSL(2, ℝ)) • Set.range c) (Set.range c) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_i
        exact hδ_not_zpow (mem_zpowers_of_smul_range_inter_nonempty hg hf_inj hproj hper
          (Set.nonempty_iff_ne_empty.mpr hne_i))
      have hδL_disj_c : Disjoint ((δ : PSL(2, ℝ)) • L) (Set.range c) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, hwL, rfl⟩ ⟨t, htc⟩
        have hp : hyperbolicSurfaceProj g hg w = f (Circle.exp (2 * Real.pi * t)) := by
          rw [← hproj t, htc]; exact (hyperbolicSurfaceProj_smul g hg δ w).symm
        exact Set.disjoint_left.mp hdisj ⟨_, hp.symm⟩
          (by change hyperbolicSurfaceProj g hg w ∈ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
              rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨w, hwL, rfl⟩)
      have hδc_disj_L : Disjoint ((δ : PSL(2, ℝ)) • Set.range c) L := by
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hwL
        have hp : hyperbolicSurfaceProj g hg ((δ : PSL(2, ℝ)) • c t) =
            f (Circle.exp (2 * Real.pi * t)) := by
          rw [← hproj t]; exact hyperbolicSurfaceProj_smul g hg δ (c t)
        exact Set.disjoint_left.mp hdisj ⟨_, hp.symm⟩
          (by change hyperbolicSurfaceProj g hg _ ∈ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
              rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨_, hwL, rfl⟩)
      have hsub_of_inter : ∀ {X : Set ℍ}, IsConnected X →
          Disjoint X (Set.range c ∪ L) → (X ∩ S_ℍ).Nonempty → X ⊆ S_ℍ := by
        intro X hX_conn hX_bdry ⟨z₀, hz₀X, hz₀S⟩
        have hz₀O : z₀ ∈ O_ℍ := by
          rw [hS_eq] at hz₀S
          exact hz₀S.resolve_right (Set.disjoint_left.mp hX_bdry hz₀X)
        have hcov : X ⊆ O_ℍ ∪ S_ℍᶜ := fun z hz ↦ by
          by_cases hzS : z ∈ S_ℍ
          · rw [hS_eq] at hzS
            exact Or.inl (hzS.resolve_right (Set.disjoint_left.mp hX_bdry hz))
          · exact Or.inr hzS
        have hdisjO : Disjoint O_ℍ S_ℍᶜ :=
          disjoint_compl_right.mono_left (hS_eq ▸ Set.subset_union_left)
        intro z hz
        by_contra hnotS
        obtain ⟨w, _, hwO, hwC⟩ := hX_conn.isPreconnected O_ℍ S_ℍᶜ hO_open hS_cl.isOpen_compl hcov
          ⟨z₀, hz₀X, hz₀O⟩ ⟨z, hz, hnotS⟩
        exact Set.disjoint_left.mp hdisjO hwO hwC
      rw [Set.smul_set_union, Set.disjoint_union_left]
      constructor
      · rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_i
        have hsub : (δ : PSL(2, ℝ)) • Set.range c ⊆ S_ℍ :=
          hsub_of_inter
            ((isConnected_range c.continuous).image _ (continuous_const_smul _).continuousOn)
            (Set.disjoint_union_right.mpr ⟨hδc_disj_c, hδc_disj_L⟩)
            (Set.nonempty_iff_ne_empty.mpr hne_i)
        obtain ⟨Mc, hMc0, hMc⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne hper
        have hℓ : 0 < hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne :=
          hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
        have hbdd : ∀ s : ℝ, ∃ t : ℝ,
            dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) (geodesicLine h t) ≤
              Mc + 2 * Real.arsinh (M₀ / 2) := by
          intro s
          set u := s / hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
          have h1 : dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) ((δ : PSL(2, ℝ)) • c u) ≤ Mc := by
            rw [← smul_geodesicLine, dist_smul, dist_comm]
            simpa [u, div_mul_cancel₀ s hℓ.ne'] using hMc u
          have h2S : (δ : PSL(2, ℝ)) • c u ∈ S_ℍ := hsub ⟨c u, ⟨u, rfl⟩, rfl⟩
          obtain ⟨t, ht⟩ := dist_to_hyperbolicAxis_le_of_ratio_le hg γ.2 hne (hratio_le _ h2S)
          exact ⟨t, (dist_triangle _ _ _).trans (add_le_add h1 ht)⟩
        have hM_nn : 0 ≤ Mc + 2 * Real.arsinh (M₀ / 2) :=
          add_nonneg hMc0 (mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (by positivity)))
        exact hδne (eq_axis_of_bounded_dist_axis hg γ.2 hne hax_disj hM_nn hbdd)
      · rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_i
        have hL_conn : IsConnected L := by
          dsimp only [L]; rw [hyperbolicAxis_def]
          exact isConnected_range (isometry_geodesicLine h).continuous
        have hsub : (δ : PSL(2, ℝ)) • L ⊆ S_ℍ :=
          hsub_of_inter (hL_conn.image _ (continuous_const_smul _).continuousOn)
            (Set.disjoint_union_right.mpr ⟨hδL_disj_c, hδL_disj_L⟩)
            (Set.nonempty_iff_ne_empty.mpr hne_i)
        have hbdd : ∀ s : ℝ, ∃ t : ℝ,
            dist (geodesicLine ((δ : PSL(2, ℝ)) * h) s) (geodesicLine h t) ≤
              2 * Real.arsinh (M₀ / 2) := fun s ↦ by
          have hzS : geodesicLine ((δ : PSL(2, ℝ)) * h) s ∈ S_ℍ := by
            apply hsub; dsimp only [L]
            rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s, rfl⟩
          exact dist_to_hyperbolicAxis_le_of_ratio_le hg γ.2 hne (hratio_le _ hzS)
        have hM_nn : 0 ≤ 2 * Real.arsinh (M₀ / 2) :=
          mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (by positivity))
        exact hδne (eq_axis_of_bounded_dist_axis hg γ.2 hne hax_disj hM_nn hbdd)
    -- Show `pA` is injective on `K_A := e.symm '' (Subtype.val ⁻¹' K_ℂ)`
    let K_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) :=
      e.symm '' (Subtype.val ⁻¹' K_ℂ)
    have hKA_comp : IsCompact K_A := by
      have hpre : IsCompact (Subtype.val ⁻¹' K_ℂ : Set {z : ℂ | z ≠ 0}) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have himg : (Subtype.val : {z : ℂ | z ≠ 0} → ℂ) '' (Subtype.val ⁻¹' K_ℂ) = K_ℂ := by
          ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fun h0 ↦ h0_notK (h0 ▸ hz), hz⟩⟩
        rw [himg]; exact hKℂ_comp
      exact hpre.image e.symm.continuous
    have hKA_inj : Set.InjOn pA K_A := by
      intro a₁ ha₁ a₂ ha₂ hp
      obtain ⟨z₁, rfl⟩ := Quotient.exists_rep a₁
      obtain ⟨z₂, rfl⟩ := Quotient.exists_rep a₂
      have hz₁S : z₁ ∈ S_ℍ := by
        obtain ⟨w, hwK, hweq⟩ := ha₁
        change e.symm w = q z₁ at hweq
        have he1 : e (q z₁) = w := by rw [← hweq, e.apply_symm_apply]
        change (e (q z₁) : ℂ) ∈ K_ℂ; rw [he1]; exact hwK
      have hz₂S : z₂ ∈ S_ℍ := by
        obtain ⟨w, hwK, hweq⟩ := ha₂
        change e.symm w = q z₂ at hweq
        have he2 : e (q z₂) = w := by rw [← hweq, e.apply_symm_apply]
        change (e (q z₂) : ℂ) ∈ K_ℂ; rw [he2]; exact hwK
      obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z₁ z₂).mp hp
      by_cases hδL : (δ : PSL(2, ℝ)) • L = L
      · obtain ⟨γ₀, hγ₀prim, hγ₀gen, _⟩ := exists_primitive_generator_axisStabilizer hg γ.2 hne
        have hprim := isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
        have hγ₀_mem : γ₀ ∈ axisStabilizer g hg (γ : PSL(2, ℝ)) γ.2 hne := by
          rw [hγ₀gen]; exact Subgroup.mem_zpowers γ₀
        have hγ₀_ax := (hyperbolicAxis_eq_of_smul_eq hg hγ₀prim.1 hγ₀prim.2.1 hγ₀_mem.2).symm
        have hγ_eq := eq_or_eq_inv_of_isPrimitiveHyp_of_axis_eq hg hγ₀prim hprim hγ₀_ax
        have hδ_pow : (δ : PSL(2, ℝ)) ∈ Subgroup.zpowers (γ : PSL(2, ℝ)) := by
          have hstab : (δ : PSL(2, ℝ)) ∈ axisStabilizer g hg (γ : PSL(2, ℝ)) γ.2 hne := ⟨δ.2, hδL⟩
          rw [hγ₀gen] at hstab
          rcases hγ_eq with h1 | h1
          · exact h1 ▸ hstab
          · rw [h1, Subgroup.zpowers_inv]; exact hstab
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hδ_pow
        have hδ_sub : δ ∈ Subgroup.zpowers γ :=
          Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa using hm)⟩
        change q z₁ = q z₂
        exact Quotient.sound (show (MulAction.orbitRel (Subgroup.zpowers γ) ℍ).r z₁ z₂ from
          ⟨⟨δ, hδ_sub⟩, hδ⟩)
      · exfalso
        have hδinvL : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L ≠ L := by
          intro h1; apply hδL
          have := congrArg ((δ : PSL(2, ℝ)) • ·) h1
          simpa only [Subgroup.coe_inv, smul_inv_smul] using this.symm
        have hz₁_notB : z₁ ∉ Set.range c ∪ L := fun hzB ↦
          Set.disjoint_left.mp (hbdry_disj δ⁻¹ hδinvL) ⟨z₁, hzB, rfl⟩ (by
            have h1 : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₁ = z₂ := by
              rw [← hδ]; change (δ : PSL(2, ℝ))⁻¹ • ((δ : PSL(2, ℝ)) • z₂) = z₂
              exact inv_smul_smul _ _
            change ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₁ ∈ S_ℍ
            rw [h1]; exact hz₂S)
        have hz₂_notB : z₂ ∉ Set.range c ∪ L := fun hzB ↦
          Set.disjoint_left.mp (hbdry_disj δ hδL) ⟨z₂, hzB, rfl⟩ (by
            change δ • z₂ ∈ S_ℍ; rw [hδ]; exact hz₁S)
        have hz₁O : z₁ ∈ O_ℍ := (hS_eq ▸ hz₁S).resolve_right hz₁_notB
        have hz₂O : z₂ ∈ O_ℍ := (hS_eq ▸ hz₂S).resolve_right hz₂_notB
        let U : Set ℍ := connectedComponentIn O_ℍ z₁
        have hU_open : IsOpen U := hO_open.connectedComponentIn
        have hU_conn : IsConnected U := ⟨⟨z₁, mem_connectedComponentIn hz₁O⟩,
          isPreconnected_connectedComponentIn⟩
        have hU_subO : U ⊆ O_ℍ := connectedComponentIn_subset O_ℍ z₁
        have hU_subS : U ⊆ S_ℍ := hU_subO.trans (hS_eq ▸ Set.subset_union_left)
        have hδO_open : IsOpen ((δ : PSL(2, ℝ)) • O_ℍ) := hO_open.smul (δ : PSL(2, ℝ))
        have hδS_cl : IsClosed ((δ : PSL(2, ℝ)) • S_ℍ) := hS_cl.smul (δ : PSL(2, ℝ))
        have hU_cov : U ⊆ (δ : PSL(2, ℝ)) • O_ℍ ∪ ((δ : PSL(2, ℝ)) • S_ℍ)ᶜ := by
          intro z hzU
          by_cases hz : z ∈ (δ : PSL(2, ℝ)) • S_ℍ
          · left
            rw [hS_eq, Set.smul_set_union] at hz
            exact hz.resolve_right fun hzB ↦
              Set.disjoint_left.mp (hbdry_disj δ hδL) hzB (hU_subS hzU)
          · exact Or.inr hz
        have hU_sub_δS : U ⊆ (δ : PSL(2, ℝ)) • S_ℍ := by
          intro z hzU
          by_contra hnot
          have hz₁_δO : z₁ ∈ (δ : PSL(2, ℝ)) • O_ℍ := ⟨z₂, hz₂O, hδ⟩
          obtain ⟨w, _, hwO, hwC⟩ := hU_conn.isPreconnected _ _ hδO_open hδS_cl.isOpen_compl
            hU_cov ⟨z₁, mem_connectedComponentIn hz₁O, hz₁_δO⟩ ⟨z, hzU, hnot⟩
          exact hwC (Set.smul_set_mono (hS_eq ▸ Set.subset_union_left) hwO)
        have hclU_sub : closure U ⊆ (δ : PSL(2, ℝ)) • S_ℍ :=
          closure_minimal hU_sub_δS hδS_cl
        have hfr_ne : (frontier U).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hU_cl : IsClosed U :=
            closure_subset_iff_isClosed.mp fun x hx ↦ by
              by_contra hnot
              exact (Set.eq_empty_iff_forall_notMem.mp hemp x)
                ⟨hx, hU_open.interior_eq.symm ▸ hnot⟩
          have hg0_notU : geodesicLine h 0 ∉ U := fun hmem ↦
            Set.disjoint_left.mp hO_disj_bdry (hU_subO hmem)
              (Or.inr (by dsimp only [L]; rw [hyperbolicAxis_def]; exact ⟨0, rfl⟩))
          obtain ⟨w, _, hwU, hwUc⟩ := isPreconnected_univ_upperHalfPlane U Uᶜ hU_open
            hU_cl.isOpen_compl
            (fun z _ ↦ by by_cases hz : z ∈ U <;> [exact Or.inl hz; exact Or.inr hz])
            ⟨z₁, Set.mem_univ _, mem_connectedComponentIn hz₁O⟩
            ⟨geodesicLine h 0, Set.mem_univ _, hg0_notU⟩
          exact hwUc hwU
        obtain ⟨w, hw_cl, hw_notI⟩ := hfr_ne
        have hw_notO : w ∉ O_ℍ := fun hwO ↦ by
          have hcomp_open : IsOpen (connectedComponentIn O_ℍ w) := hO_open.connectedComponentIn
          obtain ⟨v, hvC, hvU⟩ := _root_.mem_closure_iff.mp hw_cl _ hcomp_open
            (mem_connectedComponentIn hwO)
          have hvU' : v ∈ connectedComponentIn O_ℍ z₁ := hvU
          have heqC : connectedComponentIn O_ℍ w = U :=
            (connectedComponentIn_eq hvC).trans (connectedComponentIn_eq hvU').symm
          exact hw_notI (hU_open.interior_eq.symm ▸ (heqC ▸ mem_connectedComponentIn hwO))
        have hw_S : w ∈ S_ℍ := closure_minimal hU_subS hS_cl hw_cl
        have hw_bdry : w ∈ Set.range c ∪ L := (hS_eq ▸ hw_S).resolve_left hw_notO
        have hw_δS : w ∈ (δ : PSL(2, ℝ)) • S_ℍ := hclU_sub hw_cl
        obtain ⟨u, huS, hu_eq⟩ := hw_δS
        have hinv_mem : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • w = u := by
          rw [← hu_eq]; exact inv_smul_smul (δ : PSL(2, ℝ)) u
        exact Set.disjoint_left.mp (hbdry_disj δ⁻¹ hδinvL) ⟨w, hw_bdry, rfl⟩ (by
          change ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • w ∈ S_ℍ
          rw [hinv_mem]; exact huS)
    -- Open injectivity neighborhood `W_A ⊇ K_A`, nested-Jordan isotopy in `ℂ`, push to surface
    obtain ⟨W_A, hW_open, hKA_sub, hW_inj⟩ :=
      exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
        (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph hKA_comp hKA_inj
    let U_ℂ : Set ℂ := Subtype.val '' (e '' W_A)
    have hU_open : IsOpen U_ℂ :=
      (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ hW_open)
    have hK_U : K_ℂ ⊆ U_ℂ := fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ h0_notK (h0 ▸ hz)
      refine ⟨⟨z, hz0⟩, ⟨e.symm ⟨z, hz0⟩, hKA_sub ⟨⟨z, hz0⟩, hz, rfl⟩, e.apply_symm_apply _⟩, rfl⟩
    obtain ⟨K', Φ_ℂ, hK'_comp, hK'_sub, hΦℂ_out, hΦℂ_img⟩ :=
      exists_ambientIsotopy_complex_nested_jordan hU_open hJ₁ hJ₂ hEnc hK_U
    obtain ⟨Φ_S, hact, _⟩ := exists_surface_ambientIsotopy_of_annularCover_complex hg hne hW_open
      hW_inj hK'_comp hK'_sub Φ_ℂ hΦℂ_out
    have himg_eq : ∀ {A_ℂ : Set ℂ} {A_S : Set (HyperbolicSurface g hg)},
        A_ℂ ⊆ K_ℂ →
        (A_S = pA '' (e.symm '' (Subtype.val ⁻¹' A_ℂ))) →
        Φ_S.finalHomeomorph '' A_S =
          pA '' (e.symm '' (Subtype.val ⁻¹' (Φ_ℂ.finalHomeomorph '' A_ℂ))) := by
      intro A_ℂ A_S hAK hAS
      rw [hAS]; ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨a, ⟨w, hwA, rfl⟩, rfl⟩, rfl⟩
        have haW : e.symm w ∈ W_A := hKA_sub ⟨w, hAK hwA, rfl⟩
        obtain ⟨ha0, heq⟩ := hact 1 (e.symm w) haW
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, heq]
        refine ⟨e.symm ⟨Φ_ℂ.toContinuousMap (1, (e (e.symm w) : ℂ)), ha0⟩,
          ⟨⟨Φ_ℂ.toContinuousMap (1, (e (e.symm w) : ℂ)), ha0⟩, ?_, rfl⟩, rfl⟩
        refine ⟨w.1, hwA, ?_⟩
        change Φ_ℂ.finalHomeomorph w.1 = Φ_ℂ.toContinuousMap (1, (e (e.symm w) : ℂ))
        rw [e.apply_symm_apply, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      · rintro ⟨_, ⟨w, ⟨z, hzA, hzeq⟩, rfl⟩, rfl⟩
        have hz0 : z ≠ 0 := fun h0 ↦ h0_notK (h0 ▸ hAK hzA)
        have haW : e.symm ⟨z, hz0⟩ ∈ W_A := hKA_sub ⟨⟨z, hz0⟩, hAK hzA, rfl⟩
        obtain ⟨ha0, heq⟩ := hact 1 (e.symm ⟨z, hz0⟩) haW
        refine ⟨pA (e.symm ⟨z, hz0⟩), ⟨e.symm ⟨z, hz0⟩, ⟨⟨z, hz0⟩, hzA, rfl⟩, rfl⟩, ?_⟩
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, heq]
        congr 2; apply Subtype.ext
        change Φ_ℂ.toContinuousMap (1, (e (e.symm ⟨z, hz0⟩) : ℂ)) = w.1
        rw [e.apply_symm_apply, ← AmbientIsotopy.final_apply,
          ← AmbientIsotopy.finalHomeomorph_apply]
        exact hzeq
    have hC_as_img : Set.range f = pA '' (e.symm '' (Subtype.val ⁻¹' ΓC)) := by
      ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_preimage, ΓC]
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        set t := θ / (2 * Real.pi)
        refine ⟨q (c t), ⟨e (q (c t)), ⟨c t, ⟨t, rfl⟩, rfl⟩, e.symm_apply_apply _⟩, ?_⟩
        change hyperbolicSurfaceProj g hg (c t) = f (Circle.exp θ)
        rw [hproj t, show 2 * Real.pi * t = θ by dsimp [t]; field_simp [h2pi]]
      · rintro ⟨_, ⟨w, ⟨_, ⟨t, rfl⟩, hweq⟩, rfl⟩, rfl⟩
        have hw : w = e (q (c t)) := Subtype.ext hweq.symm
        rw [hw, e.symm_apply_apply]
        exact ⟨Circle.exp (2 * Real.pi * t), (hproj t).symm⟩
    have hG_as_img : G = pA '' (e.symm '' (Subtype.val ⁻¹' ΓG)) := by
      rw [← hΓG_eq]; dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hzL, rfl⟩
        exact ⟨q z, ⟨e (q z), ⟨z, hzL, rfl⟩, e.symm_apply_apply _⟩, rfl⟩
      · rintro ⟨_, ⟨w, ⟨z, hzL, hweq⟩, rfl⟩, rfl⟩
        have hw : w = e (q z) := Subtype.ext hweq.symm
        rw [hw, e.symm_apply_apply]; exact ⟨z, hzL, rfl⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Φ_S, ?_⟩
      rw [himg_eq hJ₁_K hC_as_img, hΦℂ_img, ← hG_as_img]
    · refine (IsAmbientlyIsotopicSet.symm ⟨Φ_S, ?_⟩)
      rw [himg_eq hJ₁_K hG_as_img, hΦℂ_img, ← hC_as_img]
  rcases hnest with h1 | h2
  · exact hcore (Or.inl ⟨rfl, rfl⟩) hΓC_J hΓG_J h0_C h1
  · exact hcore (Or.inr ⟨rfl, rfl⟩) hΓG_J hΓC_J h0_G h2

end DisjointBaseCase

end TopologicalSpace
