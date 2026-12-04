/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CuspDecomposition

/-!
# Hyperbolic Balls, Finite-Covolume Packing, and Short Loxodromic Tubes

This helper module establishes:
1. Compactness of closed hyperbolic balls (`TauCeti.isCompact_closedHypBall`) and the
   finite-covolume packing bound (`TauCeti.card_le_of_disjoint_gamma_openHypBalls`,
   `TauCeti.finite_of_disjoint_gamma_openHypBalls`).
2. Cyclic structure of discrete torsion-free loxodromic axis stabilizers, explicit embedded
   Margulis balls inside short loxodromic tubes, and a single compact cover of the entire short
   loxodromic thin region (`TauCeti.exists_compact_cover_loxodromicThin`).
-/

@[expose] public section

open Bundle MeasureTheory Set Filter Function
open scoped ContDiff Manifold ENNReal InnerProductSpace Topology Pointwise

noncomputable section

namespace TauCeti


section BallsAndPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Open hyperbolic ball of radius `r` centered at `x` in `UpperHalfSpace E`. -/
def openHypBall (x : UpperHalfSpace E) (r : ℝ) : Set (UpperHalfSpace E) :=
  {y : UpperHalfSpace E |
    Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r}

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_openHypBall_iff {x y : UpperHalfSpace E} {r : ℝ} :
    y ∈ openHypBall x r ↔
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r := Iff.rfl

/-- Closed hyperbolic ball of radius `r` centered at `x` in `UpperHalfSpace E`. -/
def closedHypBall (x : UpperHalfSpace E) (r : ℝ) : Set (UpperHalfSpace E) :=
  {y : UpperHalfSpace E |
    Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) ≤ r}

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_closedHypBall_iff {x y : UpperHalfSpace E} {r : ℝ} :
    y ∈ closedHypBall x r ↔
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) ≤ r := Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem lorentzToUpperHalfSpaceIsom_image_openHypBall
    (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) (x : UpperHalfSpace E) (r : ℝ) :
    lorentzToUpperHalfSpaceIsom g '' openHypBall x r =
      openHypBall (lorentzToUpperHalfSpaceIsom g x) r := by
  ext z
  simp only [Set.mem_image, mem_openHypBall_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, OrthochronousLorentz.hyperboloidDist_smul]
    exact hy
  · intro hz
    refine ⟨lorentzToUpperHalfSpaceIsom g⁻¹ z, ?_, by
      simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      ← OrthochronousLorentz.hyperboloidDist_smul g, ← mul_smul, mul_inv_cancel, one_smul]
    simpa only [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] using hz

omit [FiniteDimensional ℝ E] in
theorem isOpen_openHypBall (x : UpperHalfSpace E) (r : ℝ) : IsOpen (openHypBall x r) := by
  have hcont : Continuous fun y : UpperHalfSpace E ↦
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) :=
    (continuous_hyperboloidDist_left (cayleyToHyperboloid x)).comp continuous_cayleyToHyperboloid
  exact isOpen_lt hcont continuous_const

omit [FiniteDimensional ℝ E] in
theorem isClosed_closedHypBall (x : UpperHalfSpace E) (r : ℝ) : IsClosed (closedHypBall x r) := by
  have hcont : Continuous fun y : UpperHalfSpace E ↦
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) :=
    (continuous_hyperboloidDist_left (cayleyToHyperboloid x)).comp continuous_cayleyToHyperboloid
  exact isClosed_le hcont continuous_const

omit [FiniteDimensional ℝ E] in
theorem lorentzToUpperHalfSpaceIsom_image_closedHypBall
    (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) (x : UpperHalfSpace E) (r : ℝ) :
    lorentzToUpperHalfSpaceIsom g '' closedHypBall x r =
      closedHypBall (lorentzToUpperHalfSpaceIsom g x) r := by
  ext z
  simp only [Set.mem_image, closedHypBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, OrthochronousLorentz.hyperboloidDist_smul]
    exact hy
  · intro hz
    refine ⟨lorentzToUpperHalfSpaceIsom g⁻¹ z, ?_, by
      simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      ← OrthochronousLorentz.hyperboloidDist_smul g, ← mul_smul, mul_inv_cancel, one_smul]
    simpa only [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] using hz

/-- Closed hyperbolic balls in `UpperHalfSpace E` are compact. -/
theorem isCompact_closedHypBall (x : UpperHalfSpace E) (r : ℝ) : IsCompact (closedHypBall x r) := by
  let g : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    lorentzSimilarity (UpperHalfSpace.height x) (UpperHalfSpace.height_pos x)
      (LinearIsometryEquiv.refl ℝ E) (x : WithLp 2 (E × ℝ)).fst
  have hg_base : lorentzToUpperHalfSpaceIsom g upperHalfSpaceBasePoint = x := by
    rw [lorentzToUpperHalfSpaceIsom_apply, ← cayleyToHyperboloid_similarity,
      hyperboloidToUpperHalfSpace_cayley]
    exact UpperHalfSpace.ext_fst_height (by simp) (by simp)
  rw [← hg_base, ← lorentzToUpperHalfSpaceIsom_image_closedHypBall]
  refine IsCompact.image ?_ (lorentzToUpperHalfSpaceIsom g).contMDiff_toFun.continuous
  let C : ℝ := Real.cosh (max r 0) - 1
  have hC_nn : 0 ≤ C := sub_nonneg.mpr (Real.one_le_cosh _)
  let M : ℝ := 2 + 2 * C
  have hM_pos : 0 < M := by positivity
  let Rv : ℝ := Real.sqrt (2 * C * M)
  let Bbox : Set (WithLp 2 (E × ℝ)) :=
    (WithLp.toLp 2 : E × ℝ → _) '' (Metric.closedBall (0 : E) Rv ×ˢ Set.Icc M⁻¹ M)
  have hBbox_comp : IsCompact Bbox :=
    ((isCompact_closedBall (0 : E) Rv).prod isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.continuous
  have hBbox_sub : Bbox ⊆ {p : WithLp 2 (E × ℝ) | 0 < p.snd} := by
    rintro _ ⟨⟨v, t⟩, ⟨_, ht⟩, rfl⟩
    exact lt_of_lt_of_le (inv_pos.mpr hM_pos) ht.1
  let Kbox : Set (UpperHalfSpace E) :=
    upperHalfSpaceHomeomorphHalfSpace.symm ''
      (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd})
  have hKbox_comp : IsCompact Kbox := by
    have hpre_comp : IsCompact (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd}) := by
      have hopen : IsOpen {p : WithLp 2 (E × ℝ) | 0 < p.snd} :=
        isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous
      have him : Subtype.val '' (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd}) =
          Bbox := Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hBbox_sub)
      exact Topology.IsInducing.isCompact_iff (Topology.IsInducing.subtypeVal) |>.mpr
        (him.symm ▸ hBbox_comp)
    exact hpre_comp.image upperHalfSpaceHomeomorphHalfSpace.symm.continuous
  refine hKbox_comp.of_isClosed_subset (isClosed_closedHypBall _ r) fun y hy ↦ ?_
  have hle_max : Hyperboloid.hyperboloidDist
      (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) (cayleyToHyperboloid y) ≤
      max r 0 := hy.trans (le_max_left r 0)
  have hcosh : Real.cosh (Hyperboloid.hyperboloidDist
      (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
      (cayleyToHyperboloid y)) - 1 ≤ C := by
    have h1 : Real.cosh (Hyperboloid.hyperboloidDist
        (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) (cayleyToHyperboloid y)) ≤
        Real.cosh (max r 0) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
          abs_of_nonneg (le_max_right r 0)]; exact hle_max)
    linarith
  rw [cosh_hyperboloidDist_cayley_sub_one] at hcosh
  have hbase_fst : (upperHalfSpaceBasePoint (E := E) : WithLp 2 (E × ℝ)).fst = 0 := by
    simp [coe_upperHalfSpaceBasePoint]
  have hbase_ht : UpperHalfSpace.height (upperHalfSpaceBasePoint (E := E)) = 1 := by
    rw [← UpperHalfSpace.snd_coe, coe_upperHalfSpaceBasePoint]; rfl
  rw [hbase_fst, hbase_ht, zero_sub, norm_neg, mul_one] at hcosh
  set v : E := (y : WithLp 2 (E × ℝ)).fst
  set t : ℝ := UpperHalfSpace.height y
  have ht_pos : 0 < t := UpperHalfSpace.height_pos y
  have hquad : ‖v‖ ^ 2 + (1 - t) ^ 2 ≤ 2 * C * t := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mp hcosh
    linarith
  have ht_sum : t + t⁻¹ ≤ M := by
    have h1 : (1 - t) ^ 2 ≤ 2 * C * t := by linarith [sq_nonneg ‖v‖]
    have h2 : t + t⁻¹ = 2 + (1 - t) ^ 2 / t := by field_simp [ht_pos.ne']; ring
    rw [h2]
    have h3 : (1 - t) ^ 2 / t ≤ 2 * C := (div_le_iff₀ ht_pos).mpr h1
    linarith
  have ht_le : t ≤ M := by linarith [inv_pos.mpr ht_pos]
  have ht_ge : M⁻¹ ≤ t := by
    have h1 : t⁻¹ ≤ M := by linarith
    exact (inv_le_comm₀ hM_pos ht_pos).mpr h1
  have hv_le : ‖v‖ ≤ Rv := by
    have h1 : ‖v‖ ^ 2 ≤ 2 * C * M := by nlinarith [sq_nonneg (1 - t)]
    exact Real.le_sqrt_of_sq_le h1
  refine ⟨upperHalfSpaceHomeomorphHalfSpace y, ?_,
    upperHalfSpaceHomeomorphHalfSpace.symm_apply_apply y⟩
  change (y : WithLp 2 (E × ℝ)) ∈ Bbox
  refine ⟨(v, t), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le, ht_ge, ht_le⟩, ?_⟩
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext rfl (UpperHalfSpace.snd_coe y).symm

/-- **Finite-Covolume Packing Bound**: if a family of open hyperbolic balls of radius `r > 0`
has pairwise disjoint `Γ`-translates, then any finite subfamily has cardinality bounded by a
constant depending only on `V₀` and `r`, and in particular the index type `ι` is finite. -/
theorem card_le_of_disjoint_gamma_openHypBalls
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    {V₀ : ℝ≥0∞} (_hV₀_ne : V₀ ≠ ⊤)
    (hV₀ : ∀ S : Set (UpperHalfSpace E), MeasurableSet S →
      (∀ γ ∈ Γ, γ ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom γ '' S) S) →
      upperHalfSpaceVolume S ≤ V₀)
    {r : ℝ} (_hr : 0 < r) {ι : Type*} (x : ι → UpperHalfSpace E)
    (hself : ∀ i : ι, ∀ γ ∈ Γ, γ ≠ 1 →
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (x i) r) (openHypBall (x i) r))
    (hother : ∀ i j : ι, i ≠ j → ∀ γ ∈ Γ,
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (x i) r) (openHypBall (x j) r))
    (s : Finset ι) :
    (s.card : ℝ≥0∞) * upperHalfSpaceVolume (openHypBall (upperHalfSpaceBasePoint (E := E)) r) ≤
      V₀ := by
  let U : Set (UpperHalfSpace E) := ⋃ i ∈ s, openHypBall (x i) r
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion s fun i _ ↦ (isOpen_openHypBall (x i) r).measurableSet
  have hU_disj : ∀ γ ∈ Γ, γ ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom γ '' U) U := by
    intro γ hγ hγ_ne
    rw [Set.disjoint_left]
    rintro _ ⟨y, hyU, rfl⟩ hγyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨i, _, hyi⟩
    rcases Set.mem_iUnion₂.mp hγyU with ⟨j, _, hγyj⟩
    by_cases hij : i = j
    · subst hij
      exact Set.disjoint_left.mp (hself i γ hγ hγ_ne) ⟨y, hyi, rfl⟩ hγyj
    · exact Set.disjoint_left.mp (hother i j hij γ hγ) ⟨y, hyi, rfl⟩ hγyj
  have hpair : (s : Set ι).PairwiseDisjoint (fun i ↦ openHypBall (x i) r) := by
    intro i _ j _ hij
    have h1 := hother i j hij 1 Γ.one_mem
    have him1 : lorentzToUpperHalfSpaceIsom (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) ''
        openHypBall (x i) r = openHypBall (x i) r := by
      ext z; simp [lorentzToUpperHalfSpaceIsom_apply]
    rwa [him1] at h1
  have hvol_U : upperHalfSpaceVolume U =
      (s.card : ℝ≥0∞) *
        upperHalfSpaceVolume (openHypBall (upperHalfSpaceBasePoint (E := E)) r) := by
    rw [measure_biUnion_finset hpair (fun i _ ↦ (isOpen_openHypBall (x i) r).measurableSet)]
    have heq : ∀ i ∈ s, upperHalfSpaceVolume (openHypBall (x i) r) =
        upperHalfSpaceVolume (openHypBall (upperHalfSpaceBasePoint (E := E)) r) :=
      fun i _ ↦ upperHalfSpaceVolume_ball_eq (x i) r
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [← hvol_U]
  exact hV₀ U hU_meas hU_disj

/-- Any family of open hyperbolic balls of radius `r > 0` with pairwise disjoint `Γ`-translates
is indexed by a finite type when `Γ` has finite covolume. -/
theorem finite_of_disjoint_gamma_openHypBalls
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} (hΓ_vol : HasFiniteCovolume Γ)
    {r : ℝ} (hr : 0 < r) {ι : Type*} (x : ι → UpperHalfSpace E)
    (hself : ∀ i : ι, ∀ γ ∈ Γ, γ ≠ 1 →
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (x i) r) (openHypBall (x i) r))
    (hother : ∀ i j : ι, i ≠ j → ∀ γ ∈ Γ,
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (x i) r) (openHypBall (x j) r)) :
    Finite ι := by
  obtain ⟨V₀, hV₀_ne, hV₀⟩ := hΓ_vol
  let v : ℝ≥0∞ := upperHalfSpaceVolume (openHypBall (upperHalfSpaceBasePoint (E := E)) r)
  have hv_pos : 0 < v := upperHalfSpaceVolume_ball_pos (upperHalfSpaceBasePoint (E := E)) hr
  by_contra hinf
  let _ : Infinite ι := not_finite_iff_infinite.mp hinf
  by_cases hv_top : v = ⊤
  · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι 1
    have hle := card_le_of_disjoint_gamma_openHypBalls hV₀_ne hV₀ hr x hself hother s
    rw [hs, Nat.cast_one, one_mul] at hle
    exact hV₀_ne (top_unique (hv_top ▸ hle))
  · have hv_tr : 0 < v.toReal := ENNReal.toReal_pos hv_pos.ne' hv_top
    let N : ℕ := Nat.floor (V₀.toReal / v.toReal) + 1
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι N
    have hle := card_le_of_disjoint_gamma_openHypBalls hV₀_ne hV₀ hr x hself hother s
    rw [hs] at hle
    have htr := ENNReal.toReal_mono hV₀_ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
    have hlt : V₀.toReal / v.toReal < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    have hlt2 : V₀.toReal < (N : ℝ) * v.toReal := (div_lt_iff₀ hv_tr).mp hlt
    linarith

end BallsAndPacking

section LoxodromicTubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Axis stabilizer of an ordered pair `(ξ₁, ξ₂)` on `S(WithLp 2 (E × ℝ))` in `Γ`. -/
private def loxAxisStab (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))) where
  carrier := {γ ∈ Γ | γ • ξ₁ = ξ₁ ∧ γ • ξ₂ = ξ₂}
  one_mem' := ⟨Γ.one_mem, one_smul _ _, one_smul _ _⟩
  mul_mem' := fun ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩ ↦
    ⟨Γ.mul_mem ha hb, by rw [mul_smul, hb1, ha1], by rw [mul_smul, hb2, ha2]⟩
  inv_mem' := fun ⟨ha, ha1, ha2⟩ ↦
    ⟨Γ.inv_mem ha, by rw [← ha1, inv_smul_smul, ha1], by rw [← ha2, inv_smul_smul, ha2]⟩

/-- The `δ`-thin tube around a loxodromic axis `(ξ₁, ξ₂)` for `Γ`. -/
private def loxTube (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))) (δ : ℝ)
    (ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    Set (hyperboloid (WithLp 2 (E × ℝ))) :=
  {x | ∃ γ ∈ loxAxisStab Γ ξ₁ ξ₂, γ ≠ 1 ∧ Hyperboloid.hyperboloidDist x (γ • x) < δ}

/-- At `{sphereZero, sphereInfinity}`, every element of `loxAxisStab Γ 0 ∞` is a centered
similarity `lorentzSimilarity c hc A 0`, and if `loxAxisStab` is nontrivial in a discrete
torsion-free `Γ`, then it is infinite cyclic generated by a minimal dilation `η₀` with
`c₀ > 1`. -/
private theorem loxAxisStab_zero_infinity_cyclic
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ)
    {γ_ex : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ_ex : γ_ex ∈ loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E)))
    (hγ_ne : γ_ex ≠ 1) :
    ∃ (η₀ : OrthochronousLorentz (WithLp 2 (E × ℝ))) (c₀ : ℝ) (hc₀ : 1 < c₀)
      (A₀ : E ≃ₗᵢ[ℝ] E),
      η₀ ∈ loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E)) ∧
      η₀ = lorentzSimilarity c₀ (zero_lt_one.trans hc₀) A₀ 0 ∧
      ∀ η ∈ loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E)),
        ∃ k : ℤ, η = η₀ ^ k := by
  let L := loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E))
  have hsim_all : ∀ η ∈ L, ∃ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E),
      η = lorentzSimilarity c hc A 0 := fun η hη ↦ by
    obtain ⟨c, hc, A, b, hη_eq⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hη.2.2
    have hb0 : b = 0 := by
      have h1 := hη.2.1
      rw [hη_eq, lorentzSimilarity_smul_sphereZero] at h1
      exact stereoToSphere_injective (h1.trans stereoToSphere_zero.symm)
    exact ⟨c, hc, A, hb0 ▸ hη_eq⟩
  have hlog_def : ∀ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E),
      |Real.log c| = translationLength (lorentzSimilarity c hc A 0) := fun c hc A ↦
    (translationLength_lorentzSimilarity c hc A 0).symm
  have hlog_pos : ∀ η ∈ L, η ≠ 1 → 0 < translationLength η := fun η hη hne ↦ by
    obtain ⟨c, hc, A, rfl⟩ := hsim_all η hη
    rw [translationLength_lorentzSimilarity]
    refine abs_pos.mpr fun h0 ↦ ?_
    have hc1 : c = 1 := by rw [← Real.exp_log hc, h0, Real.exp_zero]
    subst hc1
    refine hΓ_tf.smul_hyperboloid_ne hη.1 hne
      (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) ?_
    rw [← cayleyToHyperboloid_similarity]
    congr 1; exact UpperHalfSpace.ext_fst_height (by simp) (by simp)
  have hcompact_bd : ∀ M : ℝ, {η ∈ L | translationLength η ≤ M}.Finite := fun M ↦ by
    let K_M : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
      (lorentzBoost (E := E) '' Set.Icc (-M) M) *
        (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
    have hK_comp : IsCompact K_M :=
      (isCompact_Icc.image continuous_lorentzBoost).mul isCompact_lorentzBaseStabilizer
    refine (finite_inter_of_isCompact_discrete Γ hK_comp).subset fun η ⟨hηL, hle⟩ ↦ ⟨?_, hηL.1⟩
    obtain ⟨c, hc, A, rfl⟩ := hsim_all η hηL
    rw [translationLength_lorentzSimilarity] at hle
    have heq : lorentzSimilarity c hc A 0 =
        lorentzBoost (Real.log c) *
          lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A) := by
      rw [lorentzBoost_eq_similarity, ← lorentzSimilarity_one_zero, lorentzSimilarity_mul]
      simp [Real.exp_log hc]
    rw [heq]
    exact Set.mul_mem_mul ⟨Real.log c, abs_le.mp hle, rfl⟩
      (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)
  let M₀ : ℝ := translationLength γ_ex
  let F : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    {η ∈ L | translationLength η ≤ M₀} \ {1}
  have hF_fin : F.Finite := (hcompact_bd M₀).sdiff
  have hF_ne : hF_fin.toFinset.Nonempty :=
    ⟨γ_ex, hF_fin.mem_toFinset.mpr ⟨⟨hγ_ex, le_rfl⟩, hγ_ne⟩⟩
  obtain ⟨η₁, hη₁_fin, hη₁_min⟩ := Finset.exists_min_image hF_fin.toFinset translationLength hF_ne
  have hη₁F : η₁ ∈ F := hF_fin.mem_toFinset.mp hη₁_fin
  have hη₁L : η₁ ∈ L := hη₁F.1.1
  have hη₁_ne : η₁ ≠ 1 := hη₁F.2
  have hℓ₀_pos : 0 < translationLength η₁ := hlog_pos η₁ hη₁L hη₁_ne
  have hℓ₀_le : ∀ η ∈ L, η ≠ 1 → translationLength η₁ ≤ translationLength η := fun η hη hne ↦ by
    by_cases hle : translationLength η ≤ M₀
    · exact hη₁_min η (hF_fin.mem_toFinset.mpr ⟨⟨hη, hle⟩, hne⟩)
    · push Not at hle
      have h1 : translationLength η₁ ≤ M₀ := hη₁F.1.2
      exact h1.trans hle.le
  obtain ⟨c₁, hc₁, A₁, hη₁_eq⟩ := hsim_all η₁ hη₁L
  -- Choose `η₀ ∈ {η₁, η₁⁻¹}` with dilation factor `c₀ > 1`
  have hη₀_ex : ∃ (η₀ : OrthochronousLorentz (WithLp 2 (E × ℝ))) (c₀ : ℝ) (hc₀ : 1 < c₀)
      (A₀ : E ≃ₗᵢ[ℝ] E), η₀ ∈ L ∧ η₀ = lorentzSimilarity c₀ (zero_lt_one.trans hc₀) A₀ 0 ∧
      translationLength η₀ = translationLength η₁ := by
    rcases lt_trichotomy c₁ 1 with hlt | rfl | hgt
    · refine ⟨η₁⁻¹, c₁⁻¹, one_lt_inv₀ hc₁ |>.mpr hlt, A₁.symm, L.inv_mem hη₁L, ?_, by
        rw [translationLength_inv]⟩
      rw [hη₁_eq, lorentzSimilarity_inv]; simp
    · exfalso; rw [hη₁_eq, translationLength_lorentzSimilarity, Real.log_one, abs_zero] at hℓ₀_pos
      exact lt_irrefl 0 hℓ₀_pos
    · exact ⟨η₁, c₁, hgt, A₁, hη₁L, hη₁_eq, rfl⟩
  obtain ⟨η₀, c₀, hc₀, A₀, hη₀L, hη₀_eq, hη₀_len⟩ := hη₀_ex
  have hlog_c₀ : Real.log c₀ = translationLength η₁ := by
    rw [← hη₀_len, hη₀_eq, translationLength_lorentzSimilarity, abs_of_pos (Real.log_pos hc₀)]
  have hη₀_zpow : ∀ k : ℤ,
      η₀ ^ k = lorentzSimilarity (c₀ ^ k) (zpow_pos (zero_lt_one.trans hc₀) k) (A₀ ^ k) 0 := by
    intro k
    refine Int.induction_on k ?_ (fun r ihr ↦ ?_) (fun r ihr ↦ ?_)
    · simp only [zpow_zero, lorentzSimilarity_one_zero]
      apply OrthochronousLorentz.ext; intro v; rfl
    · rw [zpow_add, zpow_one, ihr, hη₀_eq, lorentzSimilarity_mul]
      simp only [zpow_add₀ (zero_lt_one.trans hc₀).ne', zpow_one, map_zero, smul_zero, add_zero]
      congr 1
    · have hinv : η₀⁻¹ =
          lorentzSimilarity c₀⁻¹ (inv_pos.mpr (zero_lt_one.trans hc₀)) A₀⁻¹ 0 := by
        rw [hη₀_eq, lorentzSimilarity_inv]; simp; rfl
      rw [zpow_sub, zpow_one, ihr, hinv, lorentzSimilarity_mul]
      simp only [zpow_sub₀ (zero_lt_one.trans hc₀).ne', zpow_one, div_eq_mul_inv, map_zero,
        smul_zero, add_zero]
      congr 1; rw [zpow_sub, zpow_one]; rfl
  refine ⟨η₀, c₀, hc₀, A₀, hη₀L, hη₀_eq, fun η hηL ↦ ?_⟩
  obtain ⟨c, hc, A, hη_eq⟩ := hsim_all η hηL
  let k : ℤ := Int.floor (Real.log c / Real.log c₀)
  refine ⟨k, ?_⟩
  by_contra hne
  have hrem_mem : η * (η₀ ^ k)⁻¹ ∈ L := L.mul_mem hηL (L.inv_mem (L.zpow_mem hη₀L k))
  have hrem_ne : η * (η₀ ^ k)⁻¹ ≠ 1 := fun h1 ↦ hne (mul_inv_eq_one.mp h1)
  have hrem_eq : η * (η₀ ^ k)⁻¹ =
      lorentzSimilarity (c * (c₀ ^ k)⁻¹)
        (mul_pos hc (inv_pos.mpr (zpow_pos (zero_lt_one.trans hc₀) k))) (A * (A₀ ^ k)⁻¹) 0 := by
    have hinv_k : (η₀ ^ k)⁻¹ =
        lorentzSimilarity (c₀ ^ k)⁻¹ (inv_pos.mpr (zpow_pos (zero_lt_one.trans hc₀) k))
          (A₀ ^ k)⁻¹ 0 := by
      rw [hη₀_zpow k, lorentzSimilarity_inv]; simp; rfl
    rw [hη_eq, hinv_k, lorentzSimilarity_mul]; simp; rfl
  have hrem_len : translationLength (η * (η₀ ^ k)⁻¹) < translationLength η₁ := by
    rw [hrem_eq, translationLength_lorentzSimilarity,
      Real.log_mul hc.ne' (inv_pos.mpr (zpow_pos (zero_lt_one.trans hc₀) k)).ne',
      Real.log_inv, Real.log_zpow, ← sub_eq_add_neg]
    have hlog_pos₀ : 0 < Real.log c₀ := Real.log_pos hc₀
    have hfl1 : (k : ℝ) ≤ Real.log c / Real.log c₀ := Int.floor_le _
    have hfl2 : Real.log c / Real.log c₀ < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hge0 : 0 ≤ Real.log c - (k : ℝ) * Real.log c₀ := by
      have := (le_div_iff₀ hlog_pos₀).mp hfl1; linarith
    have hlt1 : Real.log c - (k : ℝ) * Real.log c₀ < Real.log c₀ := by
      have := (div_lt_iff₀ hlog_pos₀).mp hfl2; linarith
    rw [abs_of_nonneg hge0, ← hlog_c₀]; exact hlt1
  linarith [hℓ₀_le _ hrem_mem hrem_ne]

/-- **Embedded Ball & Compact Cover for a Short Loxodromic Tube at `{0, ∞}`**:
if `1 ≤ finrank ℝ E` and `loxTube Γ (ε / 2) 0 ∞` is nonempty, then:
(1) `loxTube Γ ε 0 ∞` contains an open ball of radius `ε / 8` with pairwise disjoint
    `Γ`-translates, and
(2) `cayleyToHyperboloid ⁻¹' loxTube Γ (ε / 2) 0 ∞` is covered under `loxAxisStab Γ 0 ∞`
    by a compact subset of `UpperHalfSpace E`. -/
private theorem loxTube_zero_infinity_embedded_ball_and_compact_cover
    (hdim : 1 ≤ Module.finrank ℝ E)
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ)
    (hne_tube : (loxTube Γ (margulisConstant E / 2)
      (sphereZero (E := E)) (sphereInfinity (E := E))).Nonempty) :
    (∃ x : UpperHalfSpace E,
      cayleyToHyperboloid '' openHypBall x (margulisConstant E / 8) ⊆
        loxTube Γ (margulisConstant E) (sphereZero (E := E)) (sphereInfinity (E := E)) ∧
      ∀ γ ∈ Γ, γ ≠ 1 →
        Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall x (margulisConstant E / 8))
          (openHypBall x (margulisConstant E / 8))) ∧
    (∃ K : Set (UpperHalfSpace E), IsCompact K ∧
      ∀ p : UpperHalfSpace E,
        cayleyToHyperboloid p ∈
          loxTube Γ (margulisConstant E / 2) (sphereZero (E := E)) (sphereInfinity (E := E)) →
        ∃ η ∈ loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E)),
          p ∈ lorentzToUpperHalfSpaceIsom η '' K) := by
  let ε := margulisConstant E
  have hε_pos : 0 < ε := margulisConstant_pos (E := E)
  let L := loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E))
  obtain ⟨x_wit, γ_wit, hγ_witL, hγ_wit_ne, hd_wit⟩ := hne_tube
  obtain ⟨η₀, c₀, hc₀, A₀, hη₀L, hη₀_eq, hL_cyc⟩ :=
    loxAxisStab_zero_infinity_cyclic hΓ_tf hγ_witL hγ_wit_ne
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans hc₀
  have hℓ₀_pos : 0 < Real.log c₀ := Real.log_pos hc₀
  have hη₀_zpow : ∀ k : ℤ,
      η₀ ^ k = lorentzSimilarity (c₀ ^ k) (zpow_pos hc₀_pos k) (A₀ ^ k) 0 := by
    intro k
    refine Int.induction_on k ?_ (fun r ihr ↦ ?_) (fun r ihr ↦ ?_)
    · simp only [zpow_zero, lorentzSimilarity_one_zero]
      apply OrthochronousLorentz.ext; intro v; rfl
    · rw [zpow_add, zpow_one, ihr, hη₀_eq, lorentzSimilarity_mul]
      simp only [zpow_add₀ hc₀_pos.ne', zpow_one, map_zero, smul_zero, add_zero]
      congr 1
    · have hinv : η₀⁻¹ = lorentzSimilarity c₀⁻¹ (inv_pos.mpr hc₀_pos) A₀⁻¹ 0 := by
        rw [hη₀_eq, lorentzSimilarity_inv]; simp; rfl
      rw [zpow_sub, zpow_one, ihr, hinv, lorentzSimilarity_mul]
      simp only [zpow_sub₀ hc₀_pos.ne', zpow_one, div_eq_mul_inv, map_zero, smul_zero, add_zero]
      congr 1; rw [zpow_sub, zpow_one]; rfl
  -- From `hd_wit`, `Real.log c₀ < ε / 2`
  have hℓ₀_lt : Real.log c₀ < ε / 2 := by
    obtain ⟨k_wit, rfl⟩ := hL_cyc γ_wit hγ_witL
    have hk_ne : k_wit ≠ 0 := fun h0 ↦ hγ_wit_ne (by rw [h0, zpow_zero])
    have h1 : |Real.log (c₀ ^ k_wit)| ≤
        Hyperboloid.hyperboloidDist x_wit ((η₀ ^ k_wit) • x_wit) := by
      have h2 := translationLength_le (η₀ ^ k_wit) x_wit
      rw [hη₀_zpow k_wit, translationLength_lorentzSimilarity] at h2
      simpa only [← hη₀_zpow k_wit] using h2
    rw [Real.log_zpow, abs_mul, abs_of_pos hℓ₀_pos] at h1
    have hk_ge : (1 : ℝ) ≤ |(k_wit : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    nlinarith
  -- Precise invariance of `loxTube Γ ε 0 ∞` under `L`
  have htube_prec : ∀ γ ∈ Γ,
      ((γ • ·) '' loxTube Γ ε (sphereZero (E := E)) (sphereInfinity (E := E)) ∩
        loxTube Γ ε (sphereZero (E := E)) (sphereInfinity (E := E))).Nonempty →
      γ ∈ L := by
    rintro γ hγ ⟨y, ⟨x, ⟨α, hαL, hα_ne, hdα⟩, rfl⟩, ⟨β, hβL, hβ_ne, hdβ⟩⟩
    let β' := γ⁻¹ * β * γ
    have hβ'_mem : β' ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hβL.1) hγ
    have hβ'_ne : β' ≠ 1 := fun h1 ↦ hβ_ne (by
      have h2 := congrArg (fun u ↦ γ * u * γ⁻¹) h1; simpa [β', mul_assoc] using h2)
    have hdβ' : Hyperboloid.hyperboloidDist x (β' • x) < ε := by
      rw [← OrthochronousLorentz.hyperboloidDist_smul γ x (β' • x)]
      simpa only [β', mul_smul, smul_inv_smul] using hdβ
    have hα_lox : IsLoxodromic α := by
      obtain ⟨k, rfl⟩ := hL_cyc α hαL
      have hk : k ≠ 0 := fun h0 ↦ hα_ne (by rw [h0, zpow_zero])
      refine ⟨hΓ_tf.smul_hyperboloid_ne hαL.1 hα_ne, ?_⟩
      rw [hη₀_zpow k, translationLength_lorentzSimilarity, Real.log_zpow, abs_mul,
        abs_of_pos hℓ₀_pos]
      have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      positivity
    have hβ_lox : IsLoxodromic β := by
      obtain ⟨k, rfl⟩ := hL_cyc β hβL
      have hk : k ≠ 0 := fun h0 ↦ hβ_ne (by rw [h0, zpow_zero])
      refine ⟨hΓ_tf.smul_hyperboloid_ne hβL.1 hβ_ne, ?_⟩
      rw [hη₀_zpow k, translationLength_lorentzSimilarity, Real.log_zpow, abs_mul,
        abs_of_pos hℓ₀_pos]
      have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      positivity
    rcases margulis_lemma hΓ_tf x hαL.1 hα_ne hβ'_mem hβ'_ne hdα hdβ' with
      ⟨hα_para, _, _⟩ | ⟨_, hβ'_lox, ζ₁, ζ₂, hne12, hα1, hα2, hβ'1, hβ'2⟩
    · exact (hα_para.not_isLoxodromic hα_lox).elim
    · obtain ⟨_, _, _, _, _, hα_only⟩ := hα_lox.exists_two_fixed_sphere
      obtain ⟨_, _, _, _, _, hβ_only⟩ := hβ_lox.exists_two_fixed_sphere
      have hα_pair : ∀ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
          α • ξ = ξ → ξ = sphereZero (E := E) ∨ ξ = sphereInfinity (E := E) := by
        obtain ⟨k, rfl⟩ := hL_cyc α hαL
        have hk : k ≠ 0 := fun h0 ↦ hα_ne (by rw [h0, zpow_zero])
        intro ξ hξ
        by_cases hinf : ξ = sphereInfinity (E := E)
        · exact Or.inr hinf
        · left
          obtain ⟨z, rfl⟩ := exists_stereoToSphere_eq hinf
          rw [hη₀_zpow k, lorentzSimilarity_smul_stereoToSphere, add_zero] at hξ
          have hz := stereoToSphere_injective hξ
          have hn := congrArg norm hz
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hc₀_pos k),
            LinearIsometryEquiv.norm_map] at hn
          have hc_ne : c₀ ^ k ≠ 1 := fun h1 ↦ hk (by
            have h2 := congrArg Real.log h1
            rw [Real.log_zpow, Real.log_one] at h2
            exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hℓ₀_pos.ne'))
          have hz0 : z = 0 := norm_eq_zero.mp
            ((mul_eq_zero.mp (by linarith : (c₀ ^ k - 1) * ‖z‖ = 0)).resolve_left
              (sub_ne_zero.mpr hc_ne))
          rw [hz0, stereoToSphere_zero]
      have hβ_pair : ∀ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
          β • ξ = ξ → ξ = sphereZero (E := E) ∨ ξ = sphereInfinity (E := E) := by
        obtain ⟨k, rfl⟩ := hL_cyc β hβL
        have hk : k ≠ 0 := fun h0 ↦ hβ_ne (by rw [h0, zpow_zero])
        intro ξ hξ
        by_cases hinf : ξ = sphereInfinity (E := E)
        · exact Or.inr hinf
        · left
          obtain ⟨z, rfl⟩ := exists_stereoToSphere_eq hinf
          rw [hη₀_zpow k, lorentzSimilarity_smul_stereoToSphere, add_zero] at hξ
          have hz := stereoToSphere_injective hξ
          have hn := congrArg norm hz
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hc₀_pos k),
            LinearIsometryEquiv.norm_map] at hn
          have hc_ne : c₀ ^ k ≠ 1 := fun h1 ↦ hk (by
            have h2 := congrArg Real.log h1
            rw [Real.log_zpow, Real.log_one] at h2
            exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hℓ₀_pos.ne'))
          have hz0 : z = 0 := norm_eq_zero.mp
            ((mul_eq_zero.mp (by linarith : (c₀ ^ k - 1) * ‖z‖ = 0)).resolve_left
              (sub_ne_zero.mpr hc_ne))
          rw [hz0, stereoToSphere_zero]
      have hpres : (γ • (sphereZero (E := E)) = sphereZero (E := E) ∨
            γ • (sphereZero (E := E)) = sphereInfinity (E := E)) ∧
          (γ • (sphereInfinity (E := E)) = sphereZero (E := E) ∨
            γ • (sphereInfinity (E := E)) = sphereInfinity (E := E)) := by
        have h1 : β • (γ • ζ₁) = γ • ζ₁ := by
          have := congrArg (γ • ·) hβ'1; simpa [β', mul_smul] using this
        have h2 : β • (γ • ζ₂) = γ • ζ₂ := by
          have := congrArg (γ • ·) hβ'2; simpa [β', mul_smul] using this
        rcases hα_pair ζ₁ hα1 with rfl | rfl <;> rcases hα_pair ζ₂ hα2 with rfl | rfl
        · exact absurd rfl hne12
        · exact ⟨hβ_pair _ h1, hβ_pair _ h2⟩
        · exact ⟨hβ_pair _ h2, hβ_pair _ h1⟩
        · exact absurd rfl hne12
      have h0ne : (sphereZero (E := E)) ≠ sphereInfinity := by
        rw [← stereoToSphere_zero]; exact stereoToSphere_ne_sphereInfinity 0
      have hfix := hΓ_tf.fix_both_of_preserve_pair hγ h0ne hpres.1 hpres.2
      exact ⟨hγ, hfix.1, hfix.2⟩
  -- Part 1: Explicit embedded ball at `(r₀ • e₁, 1)`
  obtain ⟨v₁, hv₁⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  let e₁ : E := ‖v₁‖⁻¹ • v₁
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁)]
  let K_int : ℕ := Nat.floor (ε / (2 * Real.log c₀)) + 1
  let F_k : Finset ℤ :=
    (Finset.Icc (-(K_int : ℤ)) (K_int : ℤ)).filter
      (fun k ↦ k ≠ 0 ∧ |(k : ℝ)| * Real.log c₀ < ε / 2)
  have h1_mem : (1 : ℤ) ∈ F_k := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hK_ge1 : (1 : ℤ) ≤ (K_int : ℤ) := by omega
    refine ⟨⟨by omega, hK_ge1⟩, one_ne_zero, by simpa using hℓ₀_lt⟩
  let aOf : ℤ → ℝ := fun k ↦ ‖e₁ - (c₀ ^ k) • (A₀ ^ k) e₁‖ ^ 2 / (2 * c₀ ^ k)
  have haOf_pos : ∀ k : ℤ, k ≠ 0 → 0 < aOf k := fun k hk ↦ by
    have hck_ne : c₀ ^ k ≠ 1 := fun h1 ↦ hk (by
      have h2 := congrArg Real.log h1
      rw [Real.log_zpow, Real.log_one] at h2
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hℓ₀_pos.ne'))
    have hnorm_pos : 0 < ‖e₁ - (c₀ ^ k) • (A₀ ^ k) e₁‖ := by
      have h1 : |1 - c₀ ^ k| ≤ ‖e₁ - (c₀ ^ k) • (A₀ ^ k) e₁‖ := by
        have htri := abs_norm_sub_norm_le e₁ ((c₀ ^ k) • (A₀ ^ k) e₁)
        rw [he₁, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hc₀_pos k),
          LinearIsometryEquiv.norm_map, he₁, mul_one] at htri
        exact htri
      exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hck_ne.symm)) h1
    exact div_pos (sq_pos_of_pos hnorm_pos) (mul_pos two_pos (zpow_pos hc₀_pos k))
  let rOf : ℤ → ℝ := fun k ↦
    Real.sqrt ((Real.cosh (ε / 2) - Real.cosh (Real.log (c₀ ^ k))) / aOf k)
  obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ := Finset.exists_max_image F_k rOf ⟨1, h1_mem⟩
  let r₀ : ℝ := rOf k_max
  have hk_max_spec := (Finset.mem_filter.mp hk_max_mem).2
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hx₀_snd : 0 < (WithLp.toLp 2 (r₀ • e₁, (1 : ℝ))).snd := zero_lt_one
  let x₀ : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (r₀ • e₁, (1 : ℝ))) hx₀_snd
  have hx₀_fst : (x₀ : WithLp 2 (E × ℝ)).fst = r₀ • e₁ := by
    dsimp only [x₀]; rw [UpperHalfSpace.coe_mk]; rfl
  have hx₀_ht : UpperHalfSpace.height x₀ = 1 := by simp [x₀]
  have hcosh_x₀ : ∀ k : ℤ,
      Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
        ((η₀ ^ k) • cayleyToHyperboloid x₀)) =
        Real.cosh (Real.log (c₀ ^ k)) + r₀ ^ 2 * aOf k := fun k ↦ by
    rw [hη₀_zpow k, cosh_hyperboloidDist_lorentzSimilarity_eq, hx₀_fst, hx₀_ht, one_pow,
      mul_one, add_zero, map_smul, smul_comm (c₀ ^ k) r₀, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr₀_nn, mul_pow]
    dsimp only [aOf]; ring
  have hk_max_dist : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
      ((η₀ ^ k_max) • cayleyToHyperboloid x₀) = ε / 2 := by
    have hnum_nn : 0 ≤ Real.cosh (ε / 2) - Real.cosh (Real.log (c₀ ^ k_max)) := by
      have h1 : Real.cosh (Real.log (c₀ ^ k_max)) ≤ Real.cosh (ε / 2) := by
        rw [Real.cosh_le_cosh, Real.log_zpow, abs_mul, abs_of_pos hℓ₀_pos,
          abs_of_pos (by positivity : 0 < ε / 2)]
        exact hk_max_spec.2.le
      linarith
    have h1 : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
        ((η₀ ^ k_max) • cayleyToHyperboloid x₀)) = Real.cosh (ε / 2) := by
      rw [hcosh_x₀ k_max]
      dsimp only [r₀, rOf]
      rw [Real.sq_sqrt (div_nonneg hnum_nn (haOf_pos k_max hk_max_spec.1).le),
        div_mul_cancel₀ _ (haOf_pos k_max hk_max_spec.1).ne']
      ring
    have hle := Real.cosh_le_cosh.mp h1.le
    have hge := Real.cosh_le_cosh.mp h1.ge
    rw [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
      abs_of_pos (by positivity : 0 < ε / 2)] at hle hge
    exact le_antisymm hle hge
  have hge_half_L : ∀ η ∈ L, η ≠ 1 →
      ε / 2 ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
        (η • cayleyToHyperboloid x₀) := by
    intro η hηL hη_ne
    obtain ⟨k, rfl⟩ := hL_cyc η hηL
    have hk_ne : k ≠ 0 := fun h0 ↦ hη_ne (by rw [h0, zpow_zero])
    by_cases hsmall : |(k : ℝ)| * Real.log c₀ < ε / 2
    · have hk_mem : k ∈ F_k := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        have habs_lt : |(k : ℝ)| < ε / (2 * Real.log c₀) := by
          rw [lt_div_iff₀ (mul_pos two_pos hℓ₀_pos)]; linarith
        have hlt_K : |(k : ℝ)| < (K_int : ℝ) :=
          habs_lt.trans (by dsimp only [K_int]; push_cast; exact Nat.lt_floor_add_one _)
        have habs_le : |k| ≤ (K_int : ℤ) := by
          have : (|k| : ℝ) < (K_int : ℝ) := by exact_mod_cast hlt_K
          exact_mod_cast this.le
        exact ⟨abs_le.mp habs_le, hk_ne, hsmall⟩
      have hr_le : rOf k ≤ r₀ := hk_max_ge k hk_mem
      have hnum_nn : 0 ≤ Real.cosh (ε / 2) - Real.cosh (Real.log (c₀ ^ k)) := by
        have h1 : Real.cosh (Real.log (c₀ ^ k)) ≤ Real.cosh (ε / 2) := by
          rw [Real.cosh_le_cosh, Real.log_zpow, abs_mul, abs_of_pos hℓ₀_pos,
            abs_of_pos (by positivity : 0 < ε / 2)]
          exact hsmall.le
        linarith
      have hsq_ge : (Real.cosh (ε / 2) - Real.cosh (Real.log (c₀ ^ k))) / aOf k ≤ r₀ ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg hnum_nn (haOf_pos k hk_ne).le)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le 2
      have hcosh_ge : Real.cosh (ε / 2) ≤
          Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
            ((η₀ ^ k) • cayleyToHyperboloid x₀)) := by
        rw [hcosh_x₀ k]
        have hmul := mul_le_mul_of_nonneg_right hsq_ge (haOf_pos k hk_ne).le
        rw [div_mul_cancel₀ _ (haOf_pos k hk_ne).ne'] at hmul
        linarith
      have h1 := Real.cosh_le_cosh.mp hcosh_ge
      rwa [abs_of_pos (by positivity : 0 < ε / 2),
        abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)] at h1
    · push Not at hsmall
      have h1 : |Real.log (c₀ ^ k)| ≤
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
            ((η₀ ^ k) • cayleyToHyperboloid x₀) := by
        have h2 := translationLength_le (η₀ ^ k) (cayleyToHyperboloid x₀)
        rw [hη₀_zpow k, translationLength_lorentzSimilarity] at h2
        simpa only [← hη₀_zpow k] using h2
      rw [Real.log_zpow, abs_mul, abs_of_pos hℓ₀_pos] at h1
      exact hsmall.trans h1
  have hsub_tube : cayleyToHyperboloid '' openHypBall x₀ (ε / 8) ⊆
      loxTube Γ ε (sphereZero (E := E)) (sphereInfinity (E := E)) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨η₀ ^ k_max, L.zpow_mem hη₀L k_max, fun h1 ↦ hk_max_spec.1 (by
      have h2 := congrArg translationLength h1
      rw [hη₀_zpow k_max, translationLength_lorentzSimilarity, Real.log_zpow, abs_mul,
        abs_of_pos hℓ₀_pos, translationLength_one] at h2
      exact Int.cast_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hℓ₀_pos.ne'))),
      ?_⟩
    have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (cayleyToHyperboloid x₀) <
        ε / 8 := by rwa [Hyperboloid.hyperboloidDist_comm]
    have hd2 : Hyperboloid.hyperboloidDist ((η₀ ^ k_max) • cayleyToHyperboloid x₀)
        ((η₀ ^ k_max) • cayleyToHyperboloid y) < ε / 8 := by
      rwa [OrthochronousLorentz.hyperboloidDist_smul]
    calc Hyperboloid.hyperboloidDist (cayleyToHyperboloid y)
          ((η₀ ^ k_max) • cayleyToHyperboloid y)
        ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (cayleyToHyperboloid x₀) +
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
            ((η₀ ^ k_max) • cayleyToHyperboloid y) :=
            Hyperboloid.hyperboloidDist_triangle _ _ _
      _ ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (cayleyToHyperboloid x₀) +
          (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
              ((η₀ ^ k_max) • cayleyToHyperboloid x₀) +
            Hyperboloid.hyperboloidDist ((η₀ ^ k_max) • cayleyToHyperboloid x₀)
              ((η₀ ^ k_max) • cayleyToHyperboloid y)) := by
            gcongr; exact Hyperboloid.hyperboloidDist_triangle _ _ _
      _ < ε / 8 + (ε / 2 + ε / 8) := by linarith [hk_max_dist]
      _ < ε := by linarith
  have hx₀_disj : ∀ γ ∈ Γ, γ ≠ 1 →
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall x₀ (ε / 8))
        (openHypBall x₀ (ε / 8)) := by
    intro γ hγ hγ_ne
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hγy
    have hγL : γ ∈ L := by
      refine htube_prec γ hγ ⟨cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ y), ?_,
        hsub_tube ⟨_, hγy, rfl⟩⟩
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
      exact ⟨cayleyToHyperboloid y, hsub_tube ⟨y, hy, rfl⟩, rfl⟩
    have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀)
        (γ • cayleyToHyperboloid y) < ε / 8 := by
      rw [mem_openHypBall_iff, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hγy
      exact hγy
    have hd2 : Hyperboloid.hyperboloidDist (γ • cayleyToHyperboloid y)
        (γ • cayleyToHyperboloid x₀) < ε / 8 := by
      rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]; exact hy
    have hlt : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x₀) (γ • cayleyToHyperboloid x₀) <
        ε / 2 :=
      (Hyperboloid.hyperboloidDist_triangle _ (γ • cayleyToHyperboloid y) _).trans_lt (by linarith)
    linarith [hge_half_L γ hγL hγ_ne]
  -- Part 2: Compact cylinder covering `loxTube Γ (ε / 2) 0 ∞` mod `L`
  have hcosh_l0_gt : 1 < Real.cosh (Real.log c₀) := Real.one_lt_cosh.mpr hℓ₀_pos.ne'
  let R_L : ℝ := Real.sqrt ((Real.cosh (ε / 2) - 1) / (Real.cosh (Real.log c₀) - 1))
  let Bbox : Set (WithLp 2 (E × ℝ)) :=
    (WithLp.toLp 2 : E × ℝ → _) '' (Metric.closedBall (0 : E) (c₀ * R_L) ×ˢ Set.Icc 1 c₀)
  have hBbox_comp : IsCompact Bbox :=
    ((isCompact_closedBall (0 : E) (c₀ * R_L)).prod isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.continuous
  have hBbox_sub : Bbox ⊆ {p : WithLp 2 (E × ℝ) | 0 < p.snd} := by
    rintro _ ⟨⟨v, t⟩, ⟨_, ht⟩, rfl⟩; exact lt_of_lt_of_le zero_lt_one ht.1
  let K_cyl : Set (UpperHalfSpace E) :=
    upperHalfSpaceHomeomorphHalfSpace.symm ''
      (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd})
  have hK_comp : IsCompact K_cyl := by
    have him : Subtype.val '' (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd}) =
        Bbox := Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hBbox_sub)
    have hpre : IsCompact (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd}) :=
      (Topology.IsInducing.isCompact_iff Topology.IsInducing.subtypeVal).mpr (him.symm ▸ hBbox_comp)
    exact hpre.image upperHalfSpaceHomeomorphHalfSpace.symm.continuous
  refine ⟨⟨x₀, hsub_tube, hx₀_disj⟩, ⟨K_cyl, hK_comp, fun p hp ↦ ?_⟩⟩
  rcases hp with ⟨η, hηL, hη_ne, hdη⟩
  obtain ⟨k, rfl⟩ := hL_cyc η hηL
  have hk_ne : k ≠ 0 := fun h0 ↦ hη_ne (by rw [h0, zpow_zero])
  -- Bound `‖v‖ / t ≤ R_L` from `hdη`
  set v : E := (p : WithLp 2 (E × ℝ)).fst
  set t : ℝ := UpperHalfSpace.height p
  have ht_pos : 0 < t := UpperHalfSpace.height_pos p
  have hratio : ‖v‖ / t ≤ R_L := by
    have hcosh_lt : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        ((η₀ ^ k) • cayleyToHyperboloid p)) < Real.cosh (ε / 2) :=
      Real.cosh_lt_cosh.mpr (by
        rw [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
          abs_of_pos (by positivity : 0 < ε / 2)]; exact hdη)
    rw [hη₀_zpow k, cosh_hyperboloidDist_lorentzSimilarity_eq, add_zero] at hcosh_lt
    have hnorm_ge : |1 - c₀ ^ k| * ‖v‖ ≤ ‖v - (c₀ ^ k) • (A₀ ^ k) v‖ := by
      have htri := abs_norm_sub_norm_le v ((c₀ ^ k) • (A₀ ^ k) v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hc₀_pos k),
        LinearIsometryEquiv.norm_map, show ‖v‖ - c₀ ^ k * ‖v‖ = (1 - c₀ ^ k) * ‖v‖ by ring,
        abs_mul, abs_of_nonneg (norm_nonneg v)] at htri
      exact htri
    have hck_id : |1 - c₀ ^ k| ^ 2 / (2 * c₀ ^ k) = Real.cosh (Real.log (c₀ ^ k)) - 1 := by
      rw [sq_abs, Real.cosh_eq, Real.exp_log (zpow_pos hc₀_pos k), Real.exp_neg,
        Real.exp_log (zpow_pos hc₀_pos k)]
      field_simp [(zpow_pos hc₀_pos k).ne']; ring
    have hck_ge : Real.cosh (Real.log c₀) - 1 ≤ Real.cosh (Real.log (c₀ ^ k)) - 1 := by
      have h1 : Real.cosh (Real.log c₀) ≤ Real.cosh (Real.log (c₀ ^ k)) := by
        rw [Real.cosh_le_cosh, Real.log_zpow, abs_mul, abs_of_pos hℓ₀_pos]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
        nlinarith
      linarith
    have hsq : (‖v‖ / t) ^ 2 ≤ (Real.cosh (ε / 2) - 1) / (Real.cosh (Real.log c₀) - 1) := by
      rw [le_div_iff₀ (by linarith : 0 < Real.cosh (Real.log c₀) - 1)]
      have h1 : (|1 - c₀ ^ k| * ‖v‖) ^ 2 / (2 * c₀ ^ k * t ^ 2) ≤
          ‖v - (c₀ ^ k) • (A₀ ^ k) v‖ ^ 2 / (2 * c₀ ^ k * t ^ 2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm_ge 2) (by positivity)
      have h2 : (|1 - c₀ ^ k| * ‖v‖) ^ 2 / (2 * c₀ ^ k * t ^ 2) =
          (‖v‖ / t) ^ 2 * (Real.cosh (Real.log (c₀ ^ k)) - 1) := by
        rw [← hck_id, mul_pow, div_pow]; ring
      have h3 : 1 ≤ Real.cosh (Real.log (c₀ ^ k)) := Real.one_le_cosh _
      calc (‖v‖ / t) ^ 2 * (Real.cosh (Real.log c₀) - 1)
          ≤ (‖v‖ / t) ^ 2 * (Real.cosh (Real.log (c₀ ^ k)) - 1) :=
            mul_le_mul_of_nonneg_left hck_ge (sq_nonneg _)
        _ = (|1 - c₀ ^ k| * ‖v‖) ^ 2 / (2 * c₀ ^ k * t ^ 2) := h2.symm
        _ ≤ ‖v - (c₀ ^ k) • (A₀ ^ k) v‖ ^ 2 / (2 * c₀ ^ k * t ^ 2) := h1
        _ ≤ Real.cosh (ε / 2) - 1 := by linarith
    exact Real.le_sqrt_of_sq_le hsq
  -- Shift `p` into `K_cyl` by `η₀ ^ (-m)` where `m = ⌊log t / log c₀⌋`
  let m : ℤ := Int.floor (Real.log t / Real.log c₀)
  refine ⟨η₀ ^ m, L.zpow_mem hη₀L m, lorentzToUpperHalfSpaceIsom (η₀ ^ (-m)) p, ?_, ?_⟩
  · have hmove : lorentzToUpperHalfSpaceIsom (η₀ ^ (-m)) p =
        UpperHalfSpace.similarity (c₀ ^ (-m)) (zpow_pos hc₀_pos (-m)) (A₀ ^ (-m)) 0 p := by
      rw [lorentzToUpperHalfSpaceIsom_apply, hη₀_zpow (-m), ← cayleyToHyperboloid_similarity,
        hyperboloidToUpperHalfSpace_cayley]
    refine ⟨upperHalfSpaceHomeomorphHalfSpace (lorentzToUpperHalfSpaceIsom (η₀ ^ (-m)) p), ?_,
      upperHalfSpaceHomeomorphHalfSpace.symm_apply_apply _⟩
    change (lorentzToUpperHalfSpaceIsom (η₀ ^ (-m)) p : WithLp 2 (E × ℝ)) ∈ Bbox
    rw [hmove]
    let t' : ℝ := c₀ ^ (-m) * t
    have ht'_ge : 1 ≤ t' := by
      have h1 : (m : ℝ) * Real.log c₀ ≤ Real.log t := (le_div_iff₀ hℓ₀_pos).mp (Int.floor_le _)
      have h2 : 0 ≤ Real.log t' := by
        dsimp only [t']
        rw [Real.log_mul (zpow_pos hc₀_pos (-m)).ne' ht_pos.ne', Real.log_zpow, Int.cast_neg]
        linarith
      exact (Real.log_nonneg_iff (mul_pos (zpow_pos hc₀_pos (-m)) ht_pos)).mp h2
    have ht'_le : t' ≤ c₀ := by
      have h1 : Real.log t < ((m : ℝ) + 1) * Real.log c₀ :=
        (div_lt_iff₀ hℓ₀_pos).mp (Int.lt_floor_add_one _)
      have h2 : Real.log t' < Real.log c₀ := by
        dsimp only [t']
        rw [Real.log_mul (zpow_pos hc₀_pos (-m)).ne' ht_pos.ne', Real.log_zpow, Int.cast_neg]
        linarith
      exact (Real.log_lt_log_iff (mul_pos (zpow_pos hc₀_pos (-m)) ht_pos) hc₀_pos).mp h2 |>.le
    refine ⟨(c₀ ^ (-m) • (A₀ ^ (-m)) v, t'), ⟨?_, ht'_ge, ht'_le⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (zpow_pos hc₀_pos (-m)), LinearIsometryEquiv.norm_map]
      have hv_le : ‖v‖ ≤ t * R_L := by
        have := (div_le_iff₀ ht_pos).mp hratio; linarith
      calc c₀ ^ (-m) * ‖v‖ ≤ c₀ ^ (-m) * (t * R_L) :=
            mul_le_mul_of_nonneg_left hv_le (zpow_pos hc₀_pos (-m)).le
        _ = t' * R_L := by dsimp only [t']; ring
        _ ≤ c₀ * R_L := mul_le_mul_of_nonneg_right ht'_le (Real.sqrt_nonneg _)
    · apply (WithLp.ext_iff 2).mpr
      simp [UpperHalfSpace.coe_similarity_apply, t', v, t]
  · simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]

/-- Every short loxodromic thin point lies in the `Γ`-orbit of a single compact subset `K_lox`. -/
theorem exists_compact_cover_loxodromicThin
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ) :
    ∃ K_lox : Set (UpperHalfSpace E), IsCompact K_lox ∧
      ∀ x : UpperHalfSpace E,
        (∃ γ ∈ Γ, IsLoxodromic γ ∧
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (γ • cayleyToHyperboloid x) <
            margulisConstant E / 2) →
        ∃ γ ∈ Γ, x ∈ lorentzToUpperHalfSpaceIsom γ '' K_lox := by
  let ε := margulisConstant E
  let S := {p : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 ×
      Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 //
    p.1 ≠ p.2 ∧ (loxTube Γ (ε / 2) p.1 p.2).Nonempty}
  let rRel : S → S → Prop := fun a b ↦
    ∃ γ ∈ Γ, ({γ • a.1.1, γ • a.1.2} : Set _) = {b.1.1, b.1.2}
  let setoidS : Setoid S :=
    { r := rRel
      iseqv :=
        { refl := fun a ↦ ⟨1, Γ.one_mem, by simp⟩
          symm := fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, by
            ext z
            have hz := Set.ext_iff.mp h (γ • z)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            have hsw : ∀ u : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
                z = γ⁻¹ • u ↔ γ • z = u := fun u ↦
              ⟨fun h1 ↦ by rw [h1, smul_inv_smul], fun h1 ↦ by rw [← h1, inv_smul_smul]⟩
            have hsw2 : ∀ u : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
                γ • z = γ • u ↔ z = u := fun u ↦
              ⟨fun h1 ↦ MulAction.injective γ h1, fun h1 ↦ congrArg (γ • ·) h1⟩
            rw [hsw, hsw, ← hz, hsw2, hsw2]⟩
          trans := fun ⟨γ₁, h1, ha⟩ ⟨γ₂, h2, hb⟩ ↦ ⟨γ₂ * γ₁, Γ.mul_mem h2 h1, by
            ext z
            have hz1 := Set.ext_iff.mp ha (γ₂⁻¹ • z)
            have hz2 := Set.ext_iff.mp hb z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_smul] at hz1 hz2 ⊢
            have hsw : ∀ u : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
                z = γ₂ • u ↔ γ₂⁻¹ • z = u := fun u ↦
              ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by rw [← h, smul_inv_smul]⟩
            rw [hsw, hsw, hz1, ← hsw, ← hsw, hz2]⟩ } }
  let Q := Quotient setoidS
  let rep : Q → S := fun q ↦ Quotient.out q
  have hrep_mk : ∀ q : Q, Quotient.mk setoidS (rep q) = q := fun q ↦ Quotient.out_eq q
  -- For each orbit representative `q`, conjugate `{rep q.1, rep q.2}` to `{0, ∞}`
  have hdata : ∀ q : Q,
      ∃ (x : UpperHalfSpace E) (K_q : Set (UpperHalfSpace E)),
        IsCompact K_q ∧
        cayleyToHyperboloid '' openHypBall x (ε / 8) ⊆ loxTube Γ ε (rep q).1.1 (rep q).1.2 ∧
        (∀ γ ∈ Γ, γ ≠ 1 →
          Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall x (ε / 8))
            (openHypBall x (ε / 8))) ∧
        (∀ y : UpperHalfSpace E,
          cayleyToHyperboloid y ∈ loxTube Γ (ε / 2) (rep q).1.1 (rep q).1.2 →
          ∃ γ ∈ Γ, y ∈ lorentzToUpperHalfSpaceIsom γ '' K_q) := fun q ↦ by
    obtain ⟨x_wit, γ_wit, hγ_witL, hγ_wit_ne, hd_wit⟩ := (rep q).2.2
    have hγ_wit_lox : IsLoxodromic γ_wit := by
      rcases hΓ_tf.isParabolic_or_isLoxodromic hγ_witL.1 hγ_wit_ne with hpara | hlox
      · obtain ⟨_, _, huniq⟩ := hpara.existsUnique_fixed_sphere
        exact absurd ((huniq _ hγ_witL.2.1).trans (huniq _ hγ_witL.2.2).symm) (rep q).2.1
      · exact hlox
    obtain ⟨h, Aγ, hγ_conj⟩ := hγ_wit_lox.exists_conj_similarity
    have hcγ_gt : 1 < Real.exp (translationLength γ_wit) := Real.one_lt_exp_iff.mpr hγ_wit_lox.2
    have hh_pair : ∀ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
        γ_wit • ξ = ξ → h • ξ = sphereZero ∨ h • ξ = sphereInfinity := by
      intro ξ hξ
      have hfix : (h * γ_wit * h⁻¹) • (h • ξ) = h • ξ := by simp [mul_smul, hξ]
      by_cases hinf : h • ξ = sphereInfinity
      · exact Or.inr hinf
      · left
        obtain ⟨z, hz⟩ := exists_stereoToSphere_eq hinf
        rw [hγ_conj, ← hz, lorentzSimilarity_smul_stereoToSphere, add_zero] at hfix
        have hz_eq := stereoToSphere_injective hfix
        have hn := congrArg norm hz_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          LinearIsometryEquiv.norm_map] at hn
        have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith)
        rw [← hz, hz0, stereoToSphere_zero]
    have hh_set : ({h • (rep q).1.1, h • (rep q).1.2} : Set _) =
        {sphereZero (E := E), sphereInfinity (E := E)} := by
      have hne_h : h • (rep q).1.1 ≠ h • (rep q).1.2 :=
        fun heq ↦ (rep q).2.1 (MulAction.injective h heq)
      rcases hh_pair _ hγ_witL.2.1 with h1 | h1 <;> rcases hh_pair _ hγ_witL.2.2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_h
      · rw [h1, h2]
      · rw [h1, h2, Set.pair_comm]
      · exact absurd (h1.trans h2.symm) hne_h
    let Γ' := conjSubgroup h Γ
    let _ : DiscreteTopology Γ' := discreteTopology_conj h Γ
    have hΓ'_tf : IsTorsionFree Γ' := isTorsionFree_conj h hΓ_tf
    have hstab_eq : ∀ η, η ∈ loxAxisStab Γ' (sphereZero (E := E)) (sphereInfinity (E := E)) ↔
        h⁻¹ * η * h ∈ loxAxisStab Γ (rep q).1.1 (rep q).1.2 := fun η ↦ by
      have hiff : ∀ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
          η • (h • ξ) = h • ξ ↔ (h⁻¹ * η * h) • ξ = ξ := fun ξ ↦ by
        simp only [mul_smul]
        exact ⟨fun h1 ↦ by rw [h1, inv_smul_smul], fun h1 ↦ by
          have := congrArg (h • ·) h1; simpa only [smul_inv_smul] using this⟩
      have hpair_iff : (η • (sphereZero (E := E)) = sphereZero (E := E) ∧
            η • (sphereInfinity (E := E)) = sphereInfinity (E := E)) ↔
          (η • (h • (rep q).1.1) = h • (rep q).1.1 ∧ η • (h • (rep q).1.2) = h • (rep q).1.2) := by
        have h0_mem : sphereZero (E := E) ∈ ({h • (rep q).1.1, h • (rep q).1.2} : Set _) := by
          rw [hh_set]; simp
        have hinf_mem : sphereInfinity (E := E) ∈ ({h • (rep q).1.1, h • (rep q).1.2} : Set _) := by
          rw [hh_set]; simp
        have h1_mem :
            h • (rep q).1.1 ∈ ({sphereZero (E := E), sphereInfinity (E := E)} : Set _) := by
          rw [← hh_set]; simp
        have h2_mem :
            h • (rep q).1.2 ∈ ({sphereZero (E := E), sphereInfinity (E := E)} : Set _) := by
          rw [← hh_set]; simp
        constructor <;> rintro ⟨ha, hb⟩
        · exact ⟨by rcases h1_mem with h1 | h1 <;> rw [h1] <;> assumption,
            by rcases h2_mem with h2 | h2 <;> rw [h2] <;> assumption⟩
        · exact ⟨by rcases h0_mem with h0 | h0 <;> rw [h0] <;> assumption,
            by rcases hinf_mem with hi | hi <;> rw [hi] <;> assumption⟩
      exact ⟨fun ⟨hη, h0, hinf⟩ ↦ ⟨mem_conjSubgroup_iff.mp hη,
        (hiff _).mp (hpair_iff.mp ⟨h0, hinf⟩).1, (hiff _).mp (hpair_iff.mp ⟨h0, hinf⟩).2⟩,
        fun ⟨hη, h1, h2⟩ ↦ ⟨mem_conjSubgroup_iff.mpr hη,
        (hpair_iff.mpr ⟨(hiff _).mpr h1, (hiff _).mpr h2⟩).1,
        (hpair_iff.mpr ⟨(hiff _).mpr h1, (hiff _).mpr h2⟩).2⟩⟩
    have htube_iff : ∀ δ y, y ∈ loxTube Γ' δ (sphereZero (E := E)) (sphereInfinity (E := E)) ↔
        h⁻¹ • y ∈ loxTube Γ δ (rep q).1.1 (rep q).1.2 := fun δ y ↦ by
      constructor
      · rintro ⟨η, hη, hη_ne, hdη⟩
        refine ⟨h⁻¹ * η * h, (hstab_eq η).mp hη, fun h1 ↦ hη_ne (by
          have := congrArg (fun u ↦ h * u * h⁻¹) h1; simpa [mul_assoc] using this), ?_⟩
        rw [← OrthochronousLorentz.hyperboloidDist_smul h]
        simpa only [mul_smul, smul_inv_smul] using hdη
      · rintro ⟨α, hα, hα_ne, hdα⟩
        refine ⟨h * α * h⁻¹, (hstab_eq _).mpr (by simpa [mul_assoc] using hα), fun h1 ↦ hα_ne (by
          have := congrArg (fun u ↦ h⁻¹ * u * h) h1; simpa [mul_assoc] using this), ?_⟩
        rw [← OrthochronousLorentz.hyperboloidDist_smul h⁻¹]
        simpa only [mul_smul, inv_smul_smul] using hdα
    have hne' : (loxTube Γ' (ε / 2) (sphereZero (E := E)) (sphereInfinity (E := E))).Nonempty :=
      ⟨h • x_wit, (htube_iff (ε / 2) (h • x_wit)).mpr (by
        rw [inv_smul_smul]; exact ⟨γ_wit, hγ_witL, hγ_wit_ne, hd_wit⟩)⟩
    obtain ⟨⟨x', hx'_tube, hx'_disj⟩, ⟨K', hK'_comp, hK'_cov⟩⟩ :=
      loxTube_zero_infinity_embedded_ball_and_compact_cover hdim hΓ'_tf hne'
    let x := lorentzToUpperHalfSpaceIsom h⁻¹ x'
    let K_q := lorentzToUpperHalfSpaceIsom h⁻¹ '' K'
    have hball_eq : openHypBall x (ε / 8) =
        lorentzToUpperHalfSpaceIsom h⁻¹ '' openHypBall x' (ε / 8) :=
      (lorentzToUpperHalfSpaceIsom_image_openHypBall h⁻¹ x' (ε / 8)).symm
    refine ⟨x, K_q, hK'_comp.image (lorentzToUpperHalfSpaceIsom h⁻¹).contMDiff_toFun.continuous,
      ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hball_eq] at hy; rcases hy with ⟨y', hy', rfl⟩
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
      exact (htube_iff ε (cayleyToHyperboloid y')).mp (hx'_tube ⟨y', hy', rfl⟩)
    · intro γ hγ hγ_ne
      have hd := hx'_disj (h * γ * h⁻¹)
        (mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hγ))
        (fun h1 ↦ hγ_ne (by
          have := congrArg (fun u ↦ h⁻¹ * u * h) h1; simpa [mul_assoc] using this))
      rw [Set.disjoint_left] at hd ⊢
      rintro _ ⟨y, hy, rfl⟩ hγy
      rw [hball_eq] at hy hγy
      rcases hy with ⟨y₁, hy₁, rfl⟩; rcases hγy with ⟨y₂, hy₂, heq⟩
      have heq' : lorentzToUpperHalfSpaceIsom (h * γ * h⁻¹) y₁ = y₂ := by
        have h1 := congrArg (lorentzToUpperHalfSpaceIsom h) heq
        simpa only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
          hyperboloidToUpperHalfSpace_cayley, mul_smul, smul_inv_smul] using h1.symm
      exact hd ⟨y₁, hy₁, heq'⟩ hy₂
    · intro y hy
      have hy' : cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom h y) ∈
          loxTube Γ' (ε / 2) (sphereZero (E := E)) (sphereInfinity (E := E)) := by
        rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, htube_iff, inv_smul_smul]; exact hy
      obtain ⟨η, hηL, z', hz'K', hzeq⟩ := hK'_cov (lorentzToUpperHalfSpaceIsom h y) hy'
      refine ⟨h⁻¹ * η * h, ((hstab_eq η).mp hηL).1, lorentzToUpperHalfSpaceIsom h⁻¹ z',
        ⟨z', hz'K', rfl⟩, ?_⟩
      have h1 := congrArg (lorentzToUpperHalfSpaceIsom h⁻¹) hzeq
      simpa only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
        hyperboloidToUpperHalfSpace_cayley, mul_smul, inv_smul_smul, smul_inv_smul] using h1
  let xQ : Q → UpperHalfSpace E := fun q ↦ (hdata q).choose
  let KQ : Q → Set (UpperHalfSpace E) := fun q ↦ (hdata q).choose_spec.choose
  have hKQ_comp : ∀ q, IsCompact (KQ q) := fun q ↦ (hdata q).choose_spec.choose_spec.1
  have hxQ_tube : ∀ q, cayleyToHyperboloid '' openHypBall (xQ q) (ε / 8) ⊆
      loxTube Γ ε (rep q).1.1 (rep q).1.2 := fun q ↦ (hdata q).choose_spec.choose_spec.2.1
  have hxQ_self : ∀ q, ∀ γ ∈ Γ, γ ≠ 1 →
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (xQ q) (ε / 8))
        (openHypBall (xQ q) (ε / 8)) := fun q ↦ (hdata q).choose_spec.choose_spec.2.2.1
  have hKQ_cov : ∀ q y, cayleyToHyperboloid y ∈ loxTube Γ (ε / 2) (rep q).1.1 (rep q).1.2 →
      ∃ γ ∈ Γ, y ∈ lorentzToUpperHalfSpaceIsom γ '' KQ q :=
    fun q ↦ (hdata q).choose_spec.choose_spec.2.2.2
  have hxQ_other : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → ∀ γ ∈ Γ,
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (xQ q₁) (ε / 8))
        (openHypBall (xQ q₂) (ε / 8)) := by
    intro q₁ q₂ hne γ hγ
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hγy
    obtain ⟨α, hαL, hα_ne, hdα⟩ := hxQ_tube q₁ ⟨y, hy, rfl⟩
    obtain ⟨β, hβL, hβ_ne, hdβ⟩ := hxQ_tube q₂ ⟨_, hγy, rfl⟩
    let α' := γ * α * γ⁻¹
    have hα'_mem : α' ∈ Γ := Γ.mul_mem (Γ.mul_mem hγ hαL.1) (Γ.inv_mem hγ)
    have hα'_ne : α' ≠ 1 := fun h1 ↦ hα_ne (by
      have := congrArg (fun u ↦ γ⁻¹ * u * γ) h1; simpa [α', mul_assoc] using this)
    have hdα' : Hyperboloid.hyperboloidDist
        (cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ y))
        (α' • cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ y)) < ε := by
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
      have h1 : α' • (γ • cayleyToHyperboloid y) = γ • (α • cayleyToHyperboloid y) := by
        simp [α', mul_smul]
      rw [h1, OrthochronousLorentz.hyperboloidDist_smul]; exact hdα
    have hα_lox : IsLoxodromic α' := by
      rcases hΓ_tf.isParabolic_or_isLoxodromic hα'_mem hα'_ne with hp | hl
      · exfalso
        obtain ⟨_, _, huniq⟩ := hp.existsUnique_fixed_sphere
        have h1 : α' • (γ • (rep q₁).1.1) = γ • (rep q₁).1.1 := by simp [α', mul_smul, hαL.2.1]
        have h2 : α' • (γ • (rep q₁).1.2) = γ • (rep q₁).1.2 := by simp [α', mul_smul, hαL.2.2]
        exact (rep q₁).2.1 (MulAction.injective γ ((huniq _ h1).trans (huniq _ h2).symm))
      · exact hl
    rcases margulis_lemma hΓ_tf (cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ y))
        hα'_mem hα'_ne hβL.1 hβ_ne hdα' hdβ with
      ⟨hα_para, _, _⟩ | ⟨_, hβ_lox, ζ₁, ζ₂, hne12, hα'1, hα'2, hβ1, hβ2⟩
    · exact hα_para.not_isLoxodromic hα_lox
    · obtain ⟨u₁, u₂, hne_u, _, _, hu_only⟩ := hα_lox.exists_two_fixed_sphere
      obtain ⟨v₁, v₂, hne_v, _, _, hv_only⟩ := hβ_lox.exists_two_fixed_sphere
      have hα'_fix1 : α' • (γ • (rep q₁).1.1) = γ • (rep q₁).1.1 := by simp [α', mul_smul, hαL.2.1]
      have hα'_fix2 : α' • (γ • (rep q₁).1.2) = γ • (rep q₁).1.2 := by simp [α', mul_smul, hαL.2.2]
      have hne_a : γ • (rep q₁).1.1 ≠ γ • (rep q₁).1.2 :=
        fun h ↦ (rep q₁).2.1 (MulAction.injective γ h)
      have hset_eq : ({γ • (rep q₁).1.1, γ • (rep q₁).1.2} : Set _) =
          {(rep q₂).1.1, (rep q₂).1.2} := by
        have hpair_eq : ∀ {a b c d : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1},
            a ≠ b → c ≠ d → (a = c ∨ a = d) → (b = c ∨ b = d) →
            ({a, b} : Set _) = {c, d} := by
          intro a b c d hab hcd ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Set.pair_comm _ _
          · exact absurd rfl hab
        have h_au : ({γ • (rep q₁).1.1, γ • (rep q₁).1.2} : Set _) = {u₁, u₂} :=
          hpair_eq hne_a hne_u (hu_only _ hα'_fix1) (hu_only _ hα'_fix2)
        have h_zu : ({ζ₁, ζ₂} : Set _) = {u₁, u₂} :=
          hpair_eq hne12 hne_u (hu_only _ hα'1) (hu_only _ hα'2)
        have h_zv : ({ζ₁, ζ₂} : Set _) = {v₁, v₂} :=
          hpair_eq hne12 hne_v (hv_only _ hβ1) (hv_only _ hβ2)
        have h_bv : ({(rep q₂).1.1, (rep q₂).1.2} : Set _) = {v₁, v₂} :=
          hpair_eq (rep q₂).2.1 hne_v (hv_only _ hβL.2.1) (hv_only _ hβL.2.2)
        exact h_au.trans (h_zu.symm.trans (h_zv.trans h_bv.symm))
      exact hne (by rw [← hrep_mk q₁, ← hrep_mk q₂]; exact Quotient.sound ⟨γ, hγ, hset_eq⟩)
  have hε8_pos : 0 < ε / 8 := div_pos (margulisConstant_pos (E := E)) (by norm_num)
  have hQ_fin : Finite Q :=
    finite_of_disjoint_gamma_openHypBalls hΓ_vol hε8_pos xQ hxQ_self hxQ_other
  have _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨⋃ q : Q, KQ q, isCompact_iUnion hKQ_comp, fun x ⟨γ, hγΓ, hγ_lox, hdγ⟩ ↦ ?_⟩
  obtain ⟨ξ₁, ξ₂, hne12, hfix1, hfix2, _⟩ := hγ_lox.exists_two_fixed_sphere
  let s : S := ⟨(ξ₁, ξ₂), hne12, ⟨cayleyToHyperboloid x, γ, ⟨hγΓ, hfix1, hfix2⟩,
    hγ_lox.ne_one, hdγ⟩⟩
  let q : Q := Quotient.mk setoidS s
  obtain ⟨γ₀, hγ₀Γ, hγ₀_eq⟩ := Quotient.exact (hrep_mk q)
  have hx_tube : cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ₀⁻¹ x) ∈
      loxTube Γ (ε / 2) (rep q).1.1 (rep q).1.2 := by
    refine ⟨γ₀⁻¹ * γ * γ₀, ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀Γ) hγΓ) hγ₀Γ, ?_, ?_⟩,
      fun h1 ↦ hγ_lox.ne_one (by
        have := congrArg (fun u ↦ γ₀ * u * γ₀⁻¹) h1; simpa [mul_assoc] using this), ?_⟩
    · have hmem : γ₀ • (rep q).1.1 = ξ₁ ∨ γ₀ • (rep q).1.1 = ξ₂ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (show γ₀ • (rep q).1.1 ∈ ({ξ₁, ξ₂} : Set _) by rw [← hγ₀_eq]; simp)
      rcases hmem with h1 | h1
      · rw [mul_smul, mul_smul, h1, hfix1, ← h1, inv_smul_smul]
      · rw [mul_smul, mul_smul, h1, hfix2, ← h1, inv_smul_smul]
    · have hmem : γ₀ • (rep q).1.2 = ξ₁ ∨ γ₀ • (rep q).1.2 = ξ₂ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (show γ₀ • (rep q).1.2 ∈ ({ξ₁, ξ₂} : Set _) by rw [← hγ₀_eq]; simp)
      rcases hmem with h1 | h1
      · rw [mul_smul, mul_smul, h1, hfix1, ← h1, inv_smul_smul]
      · rw [mul_smul, mul_smul, h1, hfix2, ← h1, inv_smul_smul]
    · rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        ← OrthochronousLorentz.hyperboloidDist_smul γ₀]
      simpa only [mul_smul, smul_inv_smul] using hdγ
  obtain ⟨γ₁, hγ₁Γ, z, hzK, hzeq⟩ := hKQ_cov q _ hx_tube
  refine ⟨γ₀ * γ₁, Γ.mul_mem hγ₀Γ hγ₁Γ, z, Set.mem_iUnion.mpr ⟨q, hzK⟩, ?_⟩
  have h1 := congrArg (lorentzToUpperHalfSpaceIsom γ₀) hzeq
  simpa only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
    hyperboloidToUpperHalfSpace_cayley, mul_smul, smul_inv_smul] using h1

end LoxodromicTubes

end TauCeti
end
