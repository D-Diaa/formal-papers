/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LoxodromicTubes

/-!
# Thick-Thin Decomposition and Finite Cusp Orbits for Finite-Covolume Hyperbolic Lattices

This module establishes the thick-thin decomposition and compact-core + cusp exhaustion theorem
for discrete, torsion-free, finite-covolume subgroups `Γ ≤ O⁺(n, 1)`:

1. **Finiteness of Cusp Orbits** (`TauCeti.finite_cusp_orbits`):
   every cusp embeds an open ball of radius `margulisConstant E / 8` inside its Margulis parabolic
   thin region with pairwise disjoint `Γ`-translates, yielding finitely many `Γ`-orbits of
   parabolic fixed points.
2. **Compact Cusp Collars & Compact-Core + Horoballs Exhaustion**
   (`TauCeti.isCompact_cusp_collar`, `TauCeti.exists_compact_core_and_horoballs`):
   combines a maximal finite `(ε / 4)`-net in the thick part, the compact cover of short
   loxodromic tubes (`TauCeti.exists_compact_cover_loxodromicThin`), and finitely many precisely
   invariant horoballs `H_i` with compact collars `Q_i × [T_i, S]`.
-/

@[expose] public section

open Bundle MeasureTheory Set Filter Function
open scoped ContDiff Manifold ENNReal InnerProductSpace Topology Pointwise

noncomputable section

namespace TauCeti

/-! ### 1. Embedded Cusp Balls and Finiteness of Cusp Orbits -/

section CuspOrbits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every cusp at `sphereInfinity` of a discrete torsion-free finite-covolume subgroup `Γ`
contains an embedded open hyperbolic ball of radius `margulisConstant E / 8` inside its Margulis
parabolic thin region with pairwise disjoint `Γ`-translates. -/
private theorem exists_embedded_cusp_ball_at_infinity
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ)
    (hξ : IsParabolicFixedPoint Γ (sphereInfinity (E := E))) :
    ∃ x : UpperHalfSpace E,
      cayleyToHyperboloid '' openHypBall x (margulisConstant E / 8) ⊆
        parabolicThin Γ (margulisConstant E) (sphereInfinity (E := E)) ∧
      ∀ γ ∈ Γ, γ ≠ 1 →
        Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall x (margulisConstant E / 8))
          (openHypBall x (margulisConstant E / 8)) := by
  let P := parabolicSubgroup Γ (sphereInfinity (E := E))
  have hP : P ≤ lorentzEuclideanSubgroup := parabolicSubgroup_sphereInfinity_le_euclidean hΓ_tf hξ
  obtain ⟨_, _, δ, _, _, hδ_pos, _, _, _, hdisp⟩ :=
    cusp_cocompact_and_bounded_height hΓ_tf hΓ_vol hξ
  have hξ_ex := hξ
  obtain ⟨p₁, hp₁Γ, hp₁_para, hp₁_fix⟩ := hξ_ex
  have hp₁P : p₁ ∈ P := ⟨hp₁Γ, hp₁_fix⟩
  have hp₁_ne : p₁ ≠ 1 := hp₁_para.ne_one
  let R₁ : ℝ := ‖eucTrans ⟨p₁, hP hp₁P⟩‖
  let K₁ : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    (lorentzUpperHorocycle '' Metric.closedBall (0 : E) R₁) *
      (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
  have hK₁_comp : IsCompact K₁ :=
    ((isCompact_closedBall (0 : E) R₁).image continuous_lorentzUpperHorocycle).mul
      isCompact_lorentzBaseStabilizer
  let _ : DiscreteTopology P :=
    Topology.IsEmbedding.discreteTopology (f := fun p : P ↦ (⟨p.1, p.2.1⟩ : Γ))
      ((Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
        Topology.IsEmbedding.subtypeVal)
  let F : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) := (K₁ ∩ (P : Set _)) \ {1}
  have hF_fin : F.Finite := (finite_inter_of_isCompact_discrete P hK₁_comp).sdiff
  have hmem_K₁ : ∀ q (hq : q ∈ P), ‖eucTrans ⟨q, hP hq⟩‖ ≤ R₁ → q ∈ K₁ := by
    intro q hq hle
    have hq_sim := coe_eq_lorentzSimilarity_euc ⟨q, hP hq⟩
    have hq_eq : q = lorentzUpperHorocycle (eucTrans ⟨q, hP hq⟩) *
        lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId (eucRot ⟨q, hP hq⟩)) := by
      change (⟨q, hP hq⟩ : lorentzEuclideanSubgroup (E := E)).1 = _
      rw [hq_sim, lorentzUpperHorocycle_eq_similarity, ← lorentzSimilarity_one_zero,
        lorentzSimilarity_mul]
      simp
    rw [hq_eq]
    refine Set.mul_mem_mul ⟨eucTrans ⟨q, hP hq⟩, ?_, rfl⟩
      (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)
    simpa [Metric.mem_closedBall, dist_zero_right] using hle
  have hp₁F : p₁ ∈ F := ⟨⟨hmem_K₁ p₁ hp₁P le_rfl, hp₁P⟩, hp₁_ne⟩
  have hF_ne : hF_fin.toFinset.Nonempty := ⟨p₁, hF_fin.mem_toFinset.mpr hp₁F⟩
  let normOf : OrthochronousLorentz (WithLp 2 (E × ℝ)) → ℝ := fun q ↦
    @dite ℝ (q ∈ P) (Classical.propDecidable _) (fun hq ↦ ‖eucTrans ⟨q, hP hq⟩‖) (fun _ ↦ 0)
  obtain ⟨p₀, hp₀_fin, hp₀_min⟩ := Finset.exists_min_image hF_fin.toFinset normOf hF_ne
  have hp₀F : p₀ ∈ F := hF_fin.mem_toFinset.mp hp₀_fin
  have hp₀P : p₀ ∈ P := hp₀F.1.2
  have hp₀_ne : p₀ ≠ 1 := hp₀F.2
  let mP : ℝ := ‖eucTrans ⟨p₀, hP hp₀P⟩‖
  have hmP_pos : 0 < mP := by
    have h1 := hdisp ⟨p₀, hp₀P⟩ hp₀_ne 0
    simp only [map_zero, zero_add, sub_zero] at h1
    exact lt_of_lt_of_le hδ_pos h1
  have hmP_le : ∀ q (hq : q ∈ P), q ≠ 1 → mP ≤ ‖eucTrans ⟨q, hP hq⟩‖ := by
    intro q hq hq_ne
    by_cases hle : ‖eucTrans ⟨q, hP hq⟩‖ ≤ R₁
    · have hq_fin : q ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr ⟨⟨hmem_K₁ q hq hle, hq⟩, hq_ne⟩
      have h1 := hp₀_min q hq_fin
      simpa only [normOf, hp₀P, hq, ↓reduceDIte] using h1
    · push Not at hle
      have h1 := hp₀_min p₁ (hF_fin.mem_toFinset.mpr hp₁F)
      have h2 : mP ≤ R₁ := by simpa only [normOf, hp₀P, hp₁P, ↓reduceDIte] using h1
      exact h2.trans hle.le
  let ε := margulisConstant E
  have hε_pos : 0 < ε := margulisConstant_pos (E := E)
  have hcosh_gt : 1 < Real.cosh (ε / 2) := Real.one_lt_cosh.mpr (by positivity)
  let t₀ : ℝ := mP / Real.sqrt (2 * (Real.cosh (ε / 2) - 1))
  have ht₀_pos : 0 < t₀ := div_pos hmP_pos (Real.sqrt_pos.mpr (by linarith))
  have hx_snd : 0 < (WithLp.toLp 2 ((0 : E), t₀)).snd := ht₀_pos
  let x : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), t₀)) hx_snd
  have hx_fst : (x : WithLp 2 (E × ℝ)).fst = 0 := by
    dsimp only [x]; rw [UpperHalfSpace.coe_mk]; rfl
  have hx_ht : UpperHalfSpace.height x = t₀ := by simp [x]
  have hdist_eq : ∀ q (hq : q ∈ P),
      Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
        (q • cayleyToHyperboloid x)) = 1 + ‖eucTrans ⟨q, hP hq⟩‖ ^ 2 / (2 * t₀ ^ 2) := fun q hq ↦ by
    have hsim := coe_eq_lorentzSimilarity_euc ⟨q, hP hq⟩
    change Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
      ((⟨q, hP hq⟩ : lorentzEuclideanSubgroup (E := E)).1 • cayleyToHyperboloid x)) = _
    rw [hsim, cosh_hyperboloidDist_lorentzSimilarity_eq, Real.log_one, Real.cosh_zero,
      hx_fst, hx_ht, map_zero, smul_zero, zero_add, zero_sub, norm_neg, mul_one]
  have hp₀_dist : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
      (p₀ • cayleyToHyperboloid x) = ε / 2 := by
    have h1 : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
        (p₀ • cayleyToHyperboloid x)) = Real.cosh (ε / 2) := by
      rw [hdist_eq p₀ hp₀P]
      dsimp only [t₀, mP]
      rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (Real.cosh (ε / 2) - 1))]
      have hm_ne : ‖eucTrans ⟨p₀, hP hp₀P⟩‖ ≠ 0 := hmP_pos.ne'
      have hc_ne : Real.cosh (ε / 2) - 1 ≠ 0 := by linarith
      field_simp [hm_ne, hc_ne]; ring
    have hle := Real.cosh_le_cosh.mp h1.le
    have hge := Real.cosh_le_cosh.mp h1.ge
    rw [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
      abs_of_pos (by positivity : 0 < ε / 2)] at hle hge
    exact le_antisymm hle hge
  have hge_half : ∀ q ∈ P, q ≠ 1 →
      ε / 2 ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
        (q • cayleyToHyperboloid x) := by
    intro q hq hq_ne
    have hcosh_ge : Real.cosh (ε / 2) ≤ Real.cosh (Hyperboloid.hyperboloidDist
        (cayleyToHyperboloid x) (q • cayleyToHyperboloid x)) := by
      rw [hdist_eq q hq, ← hp₀_dist, hdist_eq p₀ hp₀P]
      gcongr; exact hmP_le q hq hq_ne
    have h1 := Real.cosh_le_cosh.mp hcosh_ge
    rwa [abs_of_pos (by positivity : 0 < ε / 2),
      abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)] at h1
  have hsub_thin : cayleyToHyperboloid '' openHypBall x (ε / 8) ⊆
      parabolicThin Γ ε (sphereInfinity (E := E)) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨p₀, hp₀P, hp₀_ne, ?_⟩
    have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (cayleyToHyperboloid x) <
        ε / 8 := by rwa [Hyperboloid.hyperboloidDist_comm]
    have hd2 : Hyperboloid.hyperboloidDist (p₀ • cayleyToHyperboloid x)
        (p₀ • cayleyToHyperboloid y) < ε / 8 := by
      rwa [OrthochronousLorentz.hyperboloidDist_smul]
    calc Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (p₀ • cayleyToHyperboloid y)
        ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (cayleyToHyperboloid x) +
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (p₀ • cayleyToHyperboloid y) :=
            Hyperboloid.hyperboloidDist_triangle _ _ _
      _ ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid y) (cayleyToHyperboloid x) +
          (Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (p₀ • cayleyToHyperboloid x) +
            Hyperboloid.hyperboloidDist (p₀ • cayleyToHyperboloid x)
              (p₀ • cayleyToHyperboloid y)) := by
            gcongr; exact Hyperboloid.hyperboloidDist_triangle _ _ _
      _ < ε / 8 + (ε / 2 + ε / 8) := by linarith [hp₀_dist]
      _ < ε := by linarith
  refine ⟨x, hsub_thin, fun γ hγ hγ_ne ↦ ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hγy
  have hγP : γ ∈ P := by
    refine parabolicThin_precisely_invariant hΓ_tf hξ hγ ⟨cayleyToHyperboloid
      (lorentzToUpperHalfSpaceIsom γ y), ?_, hsub_thin ⟨_, hγy, rfl⟩⟩
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
    exact ⟨cayleyToHyperboloid y, hsub_thin ⟨y, hy, rfl⟩, rfl⟩
  have hge := hge_half γ hγP hγ_ne
  have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
      (γ • cayleyToHyperboloid y) < ε / 8 := by
    rw [mem_openHypBall_iff, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hγy
    exact hγy
  have hd2 : Hyperboloid.hyperboloidDist (γ • cayleyToHyperboloid y)
      (γ • cayleyToHyperboloid x) < ε / 8 := by
    rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]; exact hy
  have hlt : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (γ • cayleyToHyperboloid x) <
      ε / 2 :=
    (Hyperboloid.hyperboloidDist_triangle _ (γ • cayleyToHyperboloid y) _).trans_lt (by linarith)
  linarith

/-- **Finiteness of Cusp Orbits**: a discrete torsion-free finite-covolume subgroup
`Γ ≤ O⁺(WithLp 2 (E × ℝ))` has only finitely many `Γ`-orbits of parabolic fixed points. -/
theorem finite_cusp_orbits
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ) :
    ∃ (c : ℕ) (ξ : Fin c → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1),
      (∀ i, IsParabolicFixedPoint Γ (ξ i)) ∧
      (∀ i j : Fin c, (∃ γ ∈ Γ, γ • ξ i = ξ j) → i = j) ∧
      (∀ ζ, IsParabolicFixedPoint Γ ζ → ∃ i : Fin c, ∃ γ ∈ Γ, γ • ξ i = ζ) := by
  let S := {ζ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 // IsParabolicFixedPoint Γ ζ}
  let rRel : S → S → Prop := fun a b ↦ ∃ γ ∈ Γ, γ • a.1 = b.1
  let setoidS : Setoid S :=
    { r := rRel
      iseqv :=
        { refl := fun a ↦ ⟨1, Γ.one_mem, one_smul _ _⟩
          symm := fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, by rw [← h, inv_smul_smul]⟩
          trans := fun ⟨γ₁, h1, ha⟩ ⟨γ₂, h2, hb⟩ ↦
            ⟨γ₂ * γ₁, Γ.mul_mem h2 h1, by rw [mul_smul, ha, hb]⟩ } }
  let Q := Quotient setoidS
  let rep : Q → S := fun q ↦ Quotient.out q
  have hrep_mk : ∀ q : Q, Quotient.mk setoidS (rep q) = q := fun q ↦ Quotient.out_eq q
  -- For each orbit representative, conjugate to `sphereInfinity` and pull back the embedded ball
  have hball : ∀ q : Q, ∃ x : UpperHalfSpace E,
      cayleyToHyperboloid '' openHypBall x (margulisConstant E / 8) ⊆
        parabolicThin Γ (margulisConstant E) (rep q).1 ∧
      ∀ γ ∈ Γ, γ ≠ 1 →
        Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall x (margulisConstant E / 8))
          (openHypBall x (margulisConstant E / 8)) := fun q ↦ by
    obtain ⟨g, hg⟩ := OrthochronousLorentz.exists_smul_sphere_eq (rep q).1 (sphereInfinity (E := E))
    let Γ' := conjSubgroup g Γ
    let _ : DiscreteTopology Γ' := discreteTopology_conj g Γ
    have hΓ'_tf : IsTorsionFree Γ' := isTorsionFree_conj g hΓ_tf
    have hΓ'_vol : HasFiniteCovolume Γ' := hasFiniteCovolume_conj g hΓ_vol
    have hξ' : IsParabolicFixedPoint Γ' (sphereInfinity (E := E)) := by
      obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := (rep q).2
      refine ⟨g * p * g⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpΓ),
        (isParabolic_conj g p).mpr hp_para, ?_⟩
      rw [← hg, mul_smul, mul_smul, inv_smul_smul, hp_fix]
    obtain ⟨x', hx'_thin, hx'_disj⟩ :=
      exists_embedded_cusp_ball_at_infinity hΓ'_tf hΓ'_vol hξ'
    let x := lorentzToUpperHalfSpaceIsom g⁻¹ x'
    have hball_eq : openHypBall x (margulisConstant E / 8) =
        lorentzToUpperHalfSpaceIsom g⁻¹ '' openHypBall x' (margulisConstant E / 8) :=
      (lorentzToUpperHalfSpaceIsom_image_openHypBall g⁻¹ x' (margulisConstant E / 8)).symm
    refine ⟨x, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hball_eq] at hy
      rcases hy with ⟨y', hy', rfl⟩
      obtain ⟨α', hα'P, hα'_ne, hdα'⟩ := hx'_thin ⟨y', hy', rfl⟩
      refine ⟨g⁻¹ * α' * g, ⟨mem_conjSubgroup_iff.mp hα'P.1, ?_⟩, ?_, ?_⟩
      · calc (g⁻¹ * α' * g) • (rep q).1 = g⁻¹ • (α' • (g • (rep q).1)) := by simp [mul_smul]
          _ = g⁻¹ • (g • (rep q).1) := by rw [hg, hα'P.2]
          _ = (rep q).1 := inv_smul_smul _ _
      · intro h1; apply hα'_ne
        have h2 := congrArg (fun u ↦ g * u * g⁻¹) h1; simpa [mul_assoc] using h2
      · rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
          ← OrthochronousLorentz.hyperboloidDist_smul g]
        simpa only [mul_smul, smul_inv_smul] using hdα'
    · intro γ hγ hγ_ne
      have hconj_mem : g * γ * g⁻¹ ∈ Γ' :=
        mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hγ)
      have hconj_ne : g * γ * g⁻¹ ≠ 1 := fun h1 ↦ hγ_ne (by
        have h2 := congrArg (fun u ↦ g⁻¹ * u * g) h1; simpa [mul_assoc] using h2)
      have hd := hx'_disj (g * γ * g⁻¹) hconj_mem hconj_ne
      rw [Set.disjoint_left] at hd ⊢
      rintro _ ⟨y, hy, rfl⟩ hγy
      rw [hball_eq] at hy hγy
      rcases hy with ⟨y₁, hy₁, rfl⟩
      rcases hγy with ⟨y₂, hy₂, heq⟩
      have heq' : lorentzToUpperHalfSpaceIsom (g * γ * g⁻¹) y₁ = y₂ := by
        have h1 := congrArg (lorentzToUpperHalfSpaceIsom g) heq
        simpa only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
          hyperboloidToUpperHalfSpace_cayley, mul_smul, smul_inv_smul] using h1.symm
      exact hd ⟨y₁, hy₁, heq'⟩ hy₂
  let xQ : Q → UpperHalfSpace E := fun q ↦ (hball q).choose
  have hxQ_thin : ∀ q : Q, cayleyToHyperboloid '' openHypBall (xQ q) (margulisConstant E / 8) ⊆
      parabolicThin Γ (margulisConstant E) (rep q).1 := fun q ↦ (hball q).choose_spec.1
  have hxQ_self : ∀ q : Q, ∀ γ ∈ Γ, γ ≠ 1 →
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (xQ q) (margulisConstant E / 8))
        (openHypBall (xQ q) (margulisConstant E / 8)) := fun q ↦ (hball q).choose_spec.2
  have hxQ_other : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → ∀ γ ∈ Γ,
      Disjoint (lorentzToUpperHalfSpaceIsom γ '' openHypBall (xQ q₁) (margulisConstant E / 8))
        (openHypBall (xQ q₂) (margulisConstant E / 8)) := by
    intro q₁ q₂ hne γ hγ
    have hξ_ne : γ • (rep q₁).1 ≠ (rep q₂).1 := fun heq ↦ hne <| by
      rw [← hrep_mk q₁, ← hrep_mk q₂]; exact Quotient.sound ⟨γ, hγ, heq⟩
    have hγξ_para : IsParabolicFixedPoint Γ (γ • (rep q₁).1) := by
      obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := (rep q₁).2
      refine ⟨γ * p * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ hpΓ) (Γ.inv_mem hγ),
        (isParabolic_conj γ p).mpr hp_para, ?_⟩
      simp [mul_smul, hp_fix]
    have hdisj := disjoint_parabolicThin hΓ_tf hγξ_para (rep q₂).2 hξ_ne
    rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨y, hy, rfl⟩ hγy
    have h1 : cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ y) ∈
        parabolicThin Γ (margulisConstant E) (γ • (rep q₁).1) := by
      obtain ⟨α, hαP, hα_ne, hdα⟩ := hxQ_thin q₁ ⟨y, hy, rfl⟩
      refine ⟨γ * α * γ⁻¹, ⟨Γ.mul_mem (Γ.mul_mem hγ hαP.1) (Γ.inv_mem hγ), by
        simp [mul_smul, hαP.2]⟩, ?_, ?_⟩
      · intro h0; apply hα_ne
        have h2 := congrArg (fun u ↦ γ⁻¹ * u * γ) h0; simpa [mul_assoc] using h2
      · rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
        have h2 : (γ * α * γ⁻¹) • (γ • cayleyToHyperboloid y) = γ • (α • cayleyToHyperboloid y) :=
          by simp [mul_smul]
        rw [h2, OrthochronousLorentz.hyperboloidDist_smul]; exact hdα
    exact hdisj h1 (hxQ_thin q₂ ⟨_, hγy, rfl⟩)
  have hε8_pos : 0 < margulisConstant E / 8 :=
    div_pos (margulisConstant_pos (E := E)) (by norm_num)
  have hQ_fin : Finite Q :=
    finite_of_disjoint_gamma_openHypBalls hΓ_vol hε8_pos xQ hxQ_self hxQ_other
  have _ : Fintype Q := Fintype.ofFinite Q
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  refine ⟨Fintype.card Q, fun i ↦ (rep (e i)).1, fun i ↦ (rep (e i)).2, fun i j ⟨γ, hγ, h⟩ ↦ ?_,
    fun ζ hζ ↦ ?_⟩
  · apply e.injective
    rw [← hrep_mk (e i), ← hrep_mk (e j)]
    exact Quotient.sound ⟨γ, hγ, h⟩
  · let q : Q := Quotient.mk setoidS ⟨ζ, hζ⟩
    obtain ⟨γ, hγ, hγ_eq⟩ := Quotient.exact (hrep_mk q)
    exact ⟨e.symm q, γ, hγ, by simpa only [Equiv.apply_symm_apply] using hγ_eq⟩

/-- **Compact Cusp Collar**: for any `0 < T₁ ≤ T₂`, the horizontal slab
`{p | T₁ ≤ height p ≤ T₂}` is covered under `parabolicSubgroup Γ sphereInfinity` by a compact
subset of `UpperHalfSpace E`. -/
theorem isCompact_cusp_collar
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ)
    (hξ : IsParabolicFixedPoint Γ (sphereInfinity (E := E)))
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) :
    ∃ K_collar : Set (UpperHalfSpace E), IsCompact K_collar ∧
      {p : UpperHalfSpace E | T₁ ≤ UpperHalfSpace.height p ∧ UpperHalfSpace.height p ≤ T₂} ⊆
        ⋃ p ∈ parabolicSubgroup Γ (sphereInfinity (E := E)),
          lorentzToUpperHalfSpaceIsom p '' K_collar := by
  let P := parabolicSubgroup Γ (sphereInfinity (E := E))
  have hP : P ≤ lorentzEuclideanSubgroup := parabolicSubgroup_sphereInfinity_le_euclidean hΓ_tf hξ
  obtain ⟨Q, _, _, hQ_comp, _, _, hQ_cov, _, _, _⟩ :=
    cusp_cocompact_and_bounded_height hΓ_tf hΓ_vol hξ
  let Bbox : Set (WithLp 2 (E × ℝ)) :=
    (WithLp.toLp 2 : E × ℝ → _) '' (Q ×ˢ Set.Icc T₁ T₂)
  have hBbox_comp : IsCompact Bbox :=
    (hQ_comp.prod isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.continuous
  have hBbox_sub : Bbox ⊆ {p : WithLp 2 (E × ℝ) | 0 < p.snd} := by
    rintro _ ⟨⟨v, t⟩, ⟨_, ht⟩, rfl⟩; exact lt_of_lt_of_le hT₁ ht.1
  let K_collar : Set (UpperHalfSpace E) :=
    upperHalfSpaceHomeomorphHalfSpace.symm ''
      (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd})
  have hK_comp : IsCompact K_collar := by
    have him : Subtype.val '' (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd}) =
        Bbox := Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hBbox_sub)
    have hpre : IsCompact (Subtype.val ⁻¹' Bbox : Set {p : WithLp 2 (E × ℝ) | 0 < p.snd}) :=
      (Topology.IsInducing.isCompact_iff Topology.IsInducing.subtypeVal).mpr (him.symm ▸ hBbox_comp)
    exact hpre.image upperHalfSpaceHomeomorphHalfSpace.symm.continuous
  refine ⟨K_collar, hK_comp, fun p hp ↦ ?_⟩
  obtain ⟨γ, hγQ⟩ := hQ_cov (p : WithLp 2 (E × ℝ)).fst
  have hγP : γ.1 ∈ P := bieberbachAbelianSubgroup_le P hP γ.2
  refine Set.mem_iUnion₂.mpr ⟨γ.1⁻¹, P.inv_mem hγP, lorentzToUpperHalfSpaceIsom γ.1 p, ?_, ?_⟩
  · have hmove : lorentzToUpperHalfSpaceIsom γ.1 p =
        UpperHalfSpace.similarity 1 one_pos (eucRot ⟨γ.1, hP hγP⟩) (eucTrans ⟨γ.1, hP hγP⟩) p := by
      have hsim := coe_eq_lorentzSimilarity_euc ⟨γ.1, hP hγP⟩
      rw [lorentzToUpperHalfSpaceIsom_apply]
      change hyperboloidToUpperHalfSpace ((⟨γ.1, hP hγP⟩ :
        lorentzEuclideanSubgroup (E := E)).1 • cayleyToHyperboloid p) = _
      conv_lhs => rw [hsim]
      rw [← cayleyToHyperboloid_similarity, hyperboloidToUpperHalfSpace_cayley]
    refine ⟨upperHalfSpaceHomeomorphHalfSpace (lorentzToUpperHalfSpaceIsom γ.1 p), ?_,
      upperHalfSpaceHomeomorphHalfSpace.symm_apply_apply _⟩
    change (lorentzToUpperHalfSpaceIsom γ.1 p : WithLp 2 (E × ℝ)) ∈ Bbox
    rw [hmove]
    refine ⟨(eucRot ⟨γ.1, hP hγP⟩ (p : WithLp 2 (E × ℝ)).fst + eucTrans ⟨γ.1, hP hγP⟩,
      UpperHalfSpace.height p), ⟨hγQ, hp⟩, ?_⟩
    apply (WithLp.ext_iff 2).mpr
    simp [UpperHalfSpace.coe_similarity_apply]
  · simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]

end CuspOrbits

/-! ### 2. Main Theorem: Compact Core + Precisely Invariant Cusps Decomposition -/

section ThickThinDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Thick-Thin Compact-Core + Horoballs Exhaustion**: for any discrete torsion-free
finite-covolume subgroup `Γ ≤ O⁺(WithLp 2 (E × ℝ))` with `1 ≤ Module.finrank ℝ E`, there exist
finitely many cusp orbit representatives `ξ : Fin c → S(V)`, conjugating isometries `g i` sending
`ξ i ↦ sphereInfinity`, horoball heights `T i > 0`, and a compact subset `K ⊆ UpperHalfSpace E`
such that the horoballs `H i := (g i)⁻¹ '' horoballAtInfinity (T i)` are pairwise disjoint and
precisely invariant, `UpperHalfSpace E` is exhausted by `Γ • K` together with `⋃ i, Γ • H i`,
and every cusp collar `T i ≤ height ≤ S` is covered mod `P_∞` by a compact set. -/
theorem exists_compact_core_and_horoballs
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ) (hΓ_vol : HasFiniteCovolume Γ) :
    ∃ (c : ℕ) (ξ : Fin c → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)
      (g : Fin c → OrthochronousLorentz (WithLp 2 (E × ℝ)))
      (T : Fin c → ℝ) (K : Set (UpperHalfSpace E)),
      (∀ i, IsParabolicFixedPoint Γ (ξ i)) ∧
      (∀ i, g i • ξ i = sphereInfinity (E := E)) ∧
      (∀ i, 0 < T i) ∧
      IsCompact K ∧
      (∀ ζ, IsParabolicFixedPoint Γ ζ → ∃! i : Fin c, ∃ γ ∈ Γ, γ • ξ i = ζ) ∧
      (∀ (i j : Fin c) (γ : OrthochronousLorentz (WithLp 2 (E × ℝ))), γ ∈ Γ →
        (lorentzToUpperHalfSpaceIsom γ ''
            (lorentzToUpperHalfSpaceIsom (g i)⁻¹ '' horoballAtInfinity (T i)) ∩
          (lorentzToUpperHalfSpaceIsom (g j)⁻¹ '' horoballAtInfinity (T j))).Nonempty →
        i = j ∧ γ ∈ parabolicSubgroup Γ (ξ i)) ∧
      Set.univ =
        (⋃ γ : Γ, lorentzToUpperHalfSpaceIsom γ.1 '' K) ∪
        (⋃ i : Fin c, ⋃ γ : Γ, lorentzToUpperHalfSpaceIsom γ.1 ''
          (lorentzToUpperHalfSpaceIsom (g i)⁻¹ '' horoballAtInfinity (T i))) ∧
      (∀ (i : Fin c) (S : ℝ), T i ≤ S →
        ∃ K_collar : Set (UpperHalfSpace E), IsCompact K_collar ∧
          {p : UpperHalfSpace E | T i ≤ UpperHalfSpace.height p ∧ UpperHalfSpace.height p ≤ S} ⊆
            ⋃ p ∈ parabolicSubgroup (conjSubgroup (g i) Γ) (sphereInfinity (E := E)),
              lorentzToUpperHalfSpaceIsom p '' K_collar) := by
  let ε := margulisConstant E
  have hε_pos : 0 < ε := margulisConstant_pos (E := E)
  -- Step 1: Finite cusp orbit representatives `ξ : Fin c → S(V)` and conjugating elements `g i`
  obtain ⟨c, ξ, hξ_para, hξ_uniq, hξ_surj⟩ := finite_cusp_orbits hΓ_tf hΓ_vol
  have hg_ex : ∀ i : Fin c, ∃ g : OrthochronousLorentz (WithLp 2 (E × ℝ)),
      g • ξ i = sphereInfinity (E := E) :=
    fun i ↦ OrthochronousLorentz.exists_smul_sphere_eq (ξ i) (sphereInfinity (E := E))
  let g : Fin c → OrthochronousLorentz (WithLp 2 (E × ℝ)) := fun i ↦ (hg_ex i).choose
  have hg_spec : ∀ i : Fin c, g i • ξ i = sphereInfinity (E := E) := fun i ↦ (hg_ex i).choose_spec
  -- Step 2: For each cusp `i`, get horoball height `T i > 0` and compact collar covering
  -- `parabolicThin \ horoballAtInfinity (T i)`
  have hcusp_data : ∀ i : Fin c,
      let Γi := conjSubgroup (g i) Γ
      ∃ (Ti : ℝ) (K_i : Set (UpperHalfSpace E)),
        0 < Ti ∧ IsCompact K_i ∧
        cayleyToHyperboloid '' horoballAtInfinity Ti ⊆
          parabolicThin Γi ε (sphereInfinity (E := E)) ∧
        ∀ y : UpperHalfSpace E,
          cayleyToHyperboloid y ∈ parabolicThin Γi ε (sphereInfinity (E := E)) →
          UpperHalfSpace.height y ≤ Ti →
          ∃ p ∈ parabolicSubgroup Γi (sphereInfinity (E := E)),
            y ∈ lorentzToUpperHalfSpaceIsom p '' K_i := fun i ↦ by
    let Γi := conjSubgroup (g i) Γ
    let _ : DiscreteTopology Γi := discreteTopology_conj (g i) Γ
    have hΓi_tf : IsTorsionFree Γi := isTorsionFree_conj (g i) hΓ_tf
    have hΓi_vol : HasFiniteCovolume Γi := hasFiniteCovolume_conj (g i) hΓ_vol
    have hξi : IsParabolicFixedPoint Γi (sphereInfinity (E := E)) := by
      obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := hξ_para i
      refine ⟨g i * p * (g i)⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpΓ),
        (isParabolic_conj (g i) p).mpr hp_para, ?_⟩
      rw [← hg_spec i, mul_smul, mul_smul, inv_smul_smul, hp_fix]
    obtain ⟨_, Ti, δi, _, hTi_pos, hδi_pos, _, hhor_thin, _, hdisp⟩ :=
      cusp_cocompact_and_bounded_height hΓi_tf hΓi_vol hξi
    have hcosh_gt : 1 < Real.cosh ε := Real.one_lt_cosh.mpr hε_pos.ne'
    let c_min : ℝ := δi / Real.sqrt (2 * (Real.cosh ε - 1))
    have hc_min_pos : 0 < c_min := div_pos hδi_pos (Real.sqrt_pos.mpr (by linarith))
    obtain ⟨K_i, hKi_comp, hKi_cov⟩ :=
      isCompact_cusp_collar hΓi_tf hΓi_vol hξi hc_min_pos (T₂ := Ti)
    refine ⟨Ti, K_i, hTi_pos, hKi_comp, hhor_thin, fun y hy_thin hy_le ↦ ?_⟩
    have hy_ge : c_min ≤ UpperHalfSpace.height y := by
      obtain ⟨p, hpP, hp_ne, hdp⟩ := hy_thin
      have hP := parabolicSubgroup_sphereInfinity_le_euclidean hΓi_tf hξi
      have hcosh_lt : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid y)
          (p • cayleyToHyperboloid y)) < Real.cosh ε :=
        Real.cosh_lt_cosh.mpr (by
          rw [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _), abs_of_pos hε_pos]; exact hdp)
      have hsim := coe_eq_lorentzSimilarity_euc ⟨p, hP hpP⟩
      change Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid y)
        ((⟨p, hP hpP⟩ : lorentzEuclideanSubgroup (E := E)).1 •
          cayleyToHyperboloid y)) < _ at hcosh_lt
      rw [hsim, cosh_hyperboloidDist_lorentzSimilarity_eq, Real.log_one, Real.cosh_zero,
        one_smul, mul_one] at hcosh_lt
      have hdv : δi ≤ ‖(y : WithLp 2 (E × ℝ)).fst -
          (eucRot ⟨p, hP hpP⟩ (y : WithLp 2 (E × ℝ)).fst + eucTrans ⟨p, hP hpP⟩)‖ := by
        rw [norm_sub_rev]; exact hdisp ⟨p, hpP⟩ hp_ne (y : WithLp 2 (E × ℝ)).fst
      have hsq : δi ^ 2 < 2 * (Real.cosh ε - 1) * UpperHalfSpace.height y ^ 2 := by
        have h1 : δi ^ 2 ≤ ‖(y : WithLp 2 (E × ℝ)).fst -
            (eucRot ⟨p, hP hpP⟩ (y : WithLp 2 (E × ℝ)).fst + eucTrans ⟨p, hP hpP⟩)‖ ^ 2 :=
          pow_le_pow_left₀ hδi_pos.le hdv 2
        have h2 : ‖(y : WithLp 2 (E × ℝ)).fst -
            (eucRot ⟨p, hP hpP⟩ (y : WithLp 2 (E × ℝ)).fst + eucTrans ⟨p, hP hpP⟩)‖ ^ 2 /
            (2 * UpperHalfSpace.height y ^ 2) < Real.cosh ε - 1 := by linarith
        have hden : (0 : ℝ) < 2 * UpperHalfSpace.height y ^ 2 :=
          mul_pos two_pos (sq_pos_of_pos (UpperHalfSpace.height_pos y))
        have h3 := (div_lt_iff₀ hden).mp h2
        linarith
      have hlt : δi < Real.sqrt (2 * (Real.cosh ε - 1)) * UpperHalfSpace.height y := by
        have hsq' : δi ^ 2 < (Real.sqrt (2 * (Real.cosh ε - 1)) * UpperHalfSpace.height y) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (Real.cosh ε - 1))]; exact hsq
        exact lt_of_pow_lt_pow_left₀ 2
          (mul_nonneg (Real.sqrt_nonneg _) (UpperHalfSpace.height_pos y).le) hsq'
      exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr (by linarith)).le
    have hmem := hKi_cov ⟨hy_ge, hy_le⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hpP, hpy⟩
    exact ⟨p, hpP, hpy⟩
  let T : Fin c → ℝ := fun i ↦ (hcusp_data i).choose
  let K_cusp_i : Fin c → Set (UpperHalfSpace E) := fun i ↦ (hcusp_data i).choose_spec.choose
  have hT_pos : ∀ i, 0 < T i := fun i ↦ (hcusp_data i).choose_spec.choose_spec.1
  have hKci_comp : ∀ i, IsCompact (K_cusp_i i) := fun i ↦ (hcusp_data i).choose_spec.choose_spec.2.1
  have hhor_thin : ∀ i, cayleyToHyperboloid '' horoballAtInfinity (T i) ⊆
      parabolicThin (conjSubgroup (g i) Γ) ε (sphereInfinity (E := E)) :=
    fun i ↦ (hcusp_data i).choose_spec.choose_spec.2.2.1
  have hKci_cov : ∀ i y,
      cayleyToHyperboloid y ∈ parabolicThin (conjSubgroup (g i) Γ) ε (sphereInfinity (E := E)) →
      UpperHalfSpace.height y ≤ T i →
      ∃ p ∈ parabolicSubgroup (conjSubgroup (g i) Γ) (sphereInfinity (E := E)),
        y ∈ lorentzToUpperHalfSpaceIsom p '' K_cusp_i i :=
    fun i ↦ (hcusp_data i).choose_spec.choose_spec.2.2.2
  let K_cusp : Set (UpperHalfSpace E) :=
    ⋃ i : Fin c, lorentzToUpperHalfSpaceIsom (g i)⁻¹ '' K_cusp_i i
  have hK_cusp_comp : IsCompact K_cusp :=
    isCompact_iUnion fun i ↦
      (hKci_comp i).image (lorentzToUpperHalfSpaceIsom (g i)⁻¹).contMDiff_toFun.continuous
  -- Step 3: Compact cover of the thick part via maximal finite `(ε / 4)`-net
  let Thick : Set (UpperHalfSpace E) :=
    {x | ∀ γ ∈ Γ, γ ≠ 1 →
      ε / 2 ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (γ • cayleyToHyperboloid x)}
  have hK_thick_ex : ∃ K_thick : Set (UpperHalfSpace E), IsCompact K_thick ∧
      Thick ⊆ ⋃ γ : Γ, lorentzToUpperHalfSpaceIsom γ.1 '' K_thick := by
    let IsNet : Finset (UpperHalfSpace E) → Prop := fun A ↦
      (∀ a ∈ A, a ∈ Thick) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ γ ∈ Γ, (a ≠ b ∨ γ ≠ 1) →
        ε / 4 ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid a) (γ • cayleyToHyperboloid b)
    obtain ⟨V₀, hV₀_ne, hV₀⟩ := hΓ_vol
    let v8 : ℝ≥0∞ := upperHalfSpaceVolume (openHypBall (upperHalfSpaceBasePoint (E := E)) (ε / 8))
    have hv8_pos : 0 < v8 := upperHalfSpaceVolume_ball_pos _ (by positivity)
    have hnet_bd : ∃ N : ℕ, ∀ A : Finset (UpperHalfSpace E), IsNet A → A.card ≤ N := by
      by_cases hv_top : v8 = ⊤
      · refine ⟨0, fun A hA ↦ ?_⟩
        by_contra hpos
        have h1 : 1 ≤ A.card := by omega
        have hle := card_le_of_disjoint_gamma_openHypBalls hV₀_ne hV₀ (by positivity : 0 < ε / 8)
          (fun a : A ↦ a.1)
          (fun a γ hγ hγ_ne ↦ by
            rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hγy
            have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid a.1)
                (γ • cayleyToHyperboloid y) < ε / 8 := by
              rw [mem_openHypBall_iff, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hγy
              exact hγy
            have hd2 : Hyperboloid.hyperboloidDist (γ • cayleyToHyperboloid y)
                (γ • cayleyToHyperboloid a.1) < ε / 8 := by
              rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]
              exact hy
            linarith [Hyperboloid.hyperboloidDist_triangle (cayleyToHyperboloid a.1)
              (γ • cayleyToHyperboloid y) (γ • cayleyToHyperboloid a.1),
              hA.2 a.1 a.2 a.1 a.2 γ hγ (Or.inr hγ_ne)])
          (fun a b hab γ hγ ↦ by
            rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hγy
            have hne' : b.1 ≠ a.1 := fun h ↦ hab (Subtype.ext h.symm)
            have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid b.1)
                (γ • cayleyToHyperboloid y) < ε / 8 := by
              rw [mem_openHypBall_iff, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hγy
              exact hγy
            have hd2 : Hyperboloid.hyperboloidDist (γ • cayleyToHyperboloid y)
                (γ • cayleyToHyperboloid a.1) < ε / 8 := by
              rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]
              exact hy
            linarith [Hyperboloid.hyperboloidDist_triangle (cayleyToHyperboloid b.1)
              (γ • cayleyToHyperboloid y) (γ • cayleyToHyperboloid a.1),
              hA.2 b.1 b.2 a.1 a.2 γ hγ (Or.inl hne')])
          Finset.univ
        simp only [Finset.card_univ, Fintype.card_coe] at hle
        have htop : (⊤ : ℝ≥0∞) ≤ (A.card : ℝ≥0∞) * v8 := by
          rw [hv_top, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))]
        exact hV₀_ne (top_unique (htop.trans hle))
      · have hv_tr : 0 < v8.toReal := ENNReal.toReal_pos hv8_pos.ne' hv_top
        refine ⟨Nat.floor (V₀.toReal / v8.toReal), fun A hA ↦ ?_⟩
        have hle := card_le_of_disjoint_gamma_openHypBalls hV₀_ne hV₀ (by positivity : 0 < ε / 8)
          (fun a : A ↦ a.1)
          (fun a γ hγ hγ_ne ↦ by
            rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hγy
            have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid a.1)
                (γ • cayleyToHyperboloid y) < ε / 8 := by
              rw [mem_openHypBall_iff, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hγy
              exact hγy
            have hd2 : Hyperboloid.hyperboloidDist (γ • cayleyToHyperboloid y)
                (γ • cayleyToHyperboloid a.1) < ε / 8 := by
              rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]
              exact hy
            linarith [Hyperboloid.hyperboloidDist_triangle (cayleyToHyperboloid a.1)
              (γ • cayleyToHyperboloid y) (γ • cayleyToHyperboloid a.1),
              hA.2 a.1 a.2 a.1 a.2 γ hγ (Or.inr hγ_ne)])
          (fun a b hab γ hγ ↦ by
            rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hγy
            have hne' : b.1 ≠ a.1 := fun h ↦ hab (Subtype.ext h.symm)
            have hd1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid b.1)
                (γ • cayleyToHyperboloid y) < ε / 8 := by
              rw [mem_openHypBall_iff, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hγy
              exact hγy
            have hd2 : Hyperboloid.hyperboloidDist (γ • cayleyToHyperboloid y)
                (γ • cayleyToHyperboloid a.1) < ε / 8 := by
              rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]
              exact hy
            linarith [Hyperboloid.hyperboloidDist_triangle (cayleyToHyperboloid b.1)
              (γ • cayleyToHyperboloid y) (γ • cayleyToHyperboloid a.1),
              hA.2 b.1 b.2 a.1 a.2 γ hγ (Or.inl hne')])
          Finset.univ
        simp only [Finset.card_univ, Fintype.card_coe] at hle
        have htr := ENNReal.toReal_mono hV₀_ne hle
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
        exact Nat.le_floor ((le_div_iff₀ hv_tr).mpr htr)
    obtain ⟨N, hN⟩ := hnet_bd
    let P_card : ℕ → Prop := fun n ↦ ∃ A : Finset (UpperHalfSpace E), IsNet A ∧ A.card = n
    have hP0 : P_card 0 := ⟨∅, ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩, rfl⟩
    let _ : DecidablePred P_card := Classical.decPred P_card
    let n_max : ℕ := Nat.findGreatest P_card N
    have hn_max : P_card n_max := Nat.findGreatest_spec (Nat.zero_le N) hP0
    obtain ⟨A, hA_net, hA_card⟩ := hn_max
    refine ⟨⋃ a ∈ A, closedHypBall a (ε / 4),
      A.isCompact_biUnion fun a _ ↦ isCompact_closedHypBall a (ε / 4), fun x hx ↦ ?_⟩
    by_contra hnot
    have hfar : ∀ a ∈ A, ∀ γ ∈ Γ,
        ε / 4 ≤
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (γ • cayleyToHyperboloid a) := by
      intro a ha γ hγ
      by_contra hlt; push Not at hlt
      refine hnot (Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, lorentzToUpperHalfSpaceIsom γ⁻¹ x,
        Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩, by simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩)
      change Hyperboloid.hyperboloidDist (cayleyToHyperboloid a)
        (cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ⁻¹ x)) ≤ ε / 4
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        ← OrthochronousLorentz.hyperboloidDist_smul γ, smul_inv_smul,
        Hyperboloid.hyperboloidDist_comm]
      exact hlt.le
    let _ := Classical.decEq (UpperHalfSpace E)
    have hx_not : x ∉ A := fun hxA ↦ by
      have h1 := hfar x hxA 1 Γ.one_mem
      rw [one_smul, Hyperboloid.hyperboloidDist_self] at h1; linarith
    have hA'_net : IsNet (insert x A) := by
      refine ⟨fun a ha ↦ ?_, fun a ha b hb γ hγ hne ↦ ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | haA
        · exact hx
        · exact hA_net.1 a haA
      · rcases Finset.mem_insert.mp ha with rfl | haA <;>
          rcases Finset.mem_insert.mp hb with rfl | hbA
        · have hγ_ne : γ ≠ 1 := hne.resolve_left (not_not.mpr rfl)
          linarith [hx γ hγ hγ_ne]
        · exact hfar b hbA γ hγ
        · have h1 := hfar a haA γ⁻¹ (Γ.inv_mem hγ)
          rw [← OrthochronousLorentz.hyperboloidDist_smul γ, smul_inv_smul,
            Hyperboloid.hyperboloidDist_comm] at h1
          exact h1
        · exact hA_net.2 a haA b hbA γ hγ hne
    have hcard' : (insert x A).card = n_max + 1 := by
      rw [Finset.card_insert_of_notMem hx_not, hA_card]
    have hle_N : n_max + 1 ≤ N := hcard' ▸ hN (insert x A) hA'_net
    have hgt : n_max + 1 ≤ n_max :=
      Nat.le_findGreatest hle_N ⟨insert x A, hA'_net, hcard'⟩
    omega
  obtain ⟨K_thick, hK_thick_comp, hK_thick_cov⟩ := hK_thick_ex
  -- Step 4: Compact cover of short loxodromic thin part
  obtain ⟨K_lox, hK_lox_comp, hK_lox_cov⟩ :=
    exists_compact_cover_loxodromicThin hdim hΓ_tf hΓ_vol
  -- Step 5: Combine `K := K_thick ∪ K_cusp ∪ K_lox`
  let K : Set (UpperHalfSpace E) := K_thick ∪ K_cusp ∪ K_lox
  have hK_comp : IsCompact K := (hK_thick_comp.union hK_cusp_comp).union hK_lox_comp
  -- Helper: `cayley '' ((g i)⁻¹ '' horoballAtInfinity (T i)) ⊆ parabolicThin Γ ε (ξ i)`
  have hH_thin : ∀ i : Fin c,
      cayleyToHyperboloid '' (lorentzToUpperHalfSpaceIsom (g i)⁻¹ '' horoballAtInfinity (T i)) ⊆
        parabolicThin Γ ε (ξ i) := by
    rintro i _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨α', hα'P, hα'_ne, hdα'⟩ := hhor_thin i ⟨y, hy, rfl⟩
    refine ⟨(g i)⁻¹ * α' * g i, ⟨mem_conjSubgroup_iff.mp hα'P.1, ?_⟩, fun h1 ↦ hα'_ne (by
      have := congrArg (fun u ↦ g i * u * (g i)⁻¹) h1; simpa [mul_assoc] using this), ?_⟩
    · calc ((g i)⁻¹ * α' * g i) • ξ i = (g i)⁻¹ • (α' • (g i • ξ i)) := by simp [mul_smul]
        _ = (g i)⁻¹ • (g i • ξ i) := by rw [hg_spec i, hα'P.2]
        _ = ξ i := inv_smul_smul _ _
    · rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        ← OrthochronousLorentz.hyperboloidDist_smul (g i)]
      simpa only [mul_smul, smul_inv_smul] using hdα'
  refine ⟨c, ξ, g, T, K, hξ_para, hg_spec, hT_pos, hK_comp, ?_, ?_, ?_, ?_⟩
  · -- Unique cusp orbit representative
    intro ζ hζ
    obtain ⟨i, γ, hγ, hγ_eq⟩ := hξ_surj ζ hζ
    refine ⟨i, ⟨γ, hγ, hγ_eq⟩, fun j ⟨γ', hγ', hγ'_eq⟩ ↦ ?_⟩
    exact hξ_uniq j i ⟨γ⁻¹ * γ', Γ.mul_mem (Γ.inv_mem hγ) hγ', by
      rw [mul_smul, hγ'_eq, ← hγ_eq, inv_smul_smul]⟩
  · -- Disjointness & precise invariance of horoballs
    rintro i j γ hγ ⟨z, ⟨w, hw, rfl⟩, hz⟩
    have h1 : cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ w) ∈
        parabolicThin Γ ε (γ • ξ i) := by
      obtain ⟨α, hαP, hα_ne, hdα⟩ := hH_thin i ⟨w, hw, rfl⟩
      refine ⟨γ * α * γ⁻¹, ⟨Γ.mul_mem (Γ.mul_mem hγ hαP.1) (Γ.inv_mem hγ), by
        simp [mul_smul, hαP.2]⟩, fun h0 ↦ hα_ne (by
        have := congrArg (fun u ↦ γ⁻¹ * u * γ) h0; simpa [mul_assoc] using this), ?_⟩
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
      have h2 : (γ * α * γ⁻¹) • (γ • cayleyToHyperboloid w) = γ • (α • cayleyToHyperboloid w) :=
        by simp [mul_smul]
      rw [h2, OrthochronousLorentz.hyperboloidDist_smul]; exact hdα
    have h2 : cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ w) ∈
        parabolicThin Γ ε (ξ j) := hH_thin j ⟨_, hz, rfl⟩
    have hγξ_para : IsParabolicFixedPoint Γ (γ • ξ i) := by
      obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := hξ_para i
      exact ⟨γ * p * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ hpΓ) (Γ.inv_mem hγ),
        (isParabolic_conj γ p).mpr hp_para, by simp [mul_smul, hp_fix]⟩
    have hξ_eq : γ • ξ i = ξ j := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_parabolicThin hΓ_tf hγξ_para (hξ_para j) hne) h1 h2
    have hij : i = j := hξ_uniq i j ⟨γ, hγ, hξ_eq⟩
    exact ⟨hij, hγ, hij ▸ hξ_eq⟩
  · -- Exhaustion of `Set.univ`
    ext x; simp only [Set.mem_univ, true_iff, Set.mem_union]
    by_cases hx_thick : x ∈ Thick
    · left
      rcases Set.mem_iUnion.mp (hK_thick_cov hx_thick) with ⟨γ, y, hy, rfl⟩
      exact Set.mem_iUnion.mpr ⟨γ, y, Or.inl (Or.inl hy), rfl⟩
    · simp only [Thick, Set.mem_ofPred_eq, not_forall, not_le] at hx_thick
      obtain ⟨γ, hγΓ, hγ_ne, hdγ⟩ := hx_thick
      rcases hΓ_tf.isParabolic_or_isLoxodromic hγΓ hγ_ne with hγ_para | hγ_lox
      · -- Parabolic thin case
        obtain ⟨ζ, hζ_fix, _⟩ := hγ_para.existsUnique_fixed_sphere
        obtain ⟨i, γ₀, hγ₀Γ, hγ₀_eq⟩ := hξ_surj ζ ⟨γ, hγΓ, hγ_para, hζ_fix⟩
        let y := lorentzToUpperHalfSpaceIsom (g i * γ₀⁻¹) x
        have hy_thin : cayleyToHyperboloid y ∈
            parabolicThin (conjSubgroup (g i) Γ) ε (sphereInfinity (E := E)) := by
          let α := g i * (γ₀⁻¹ * γ * γ₀) * (g i)⁻¹
          refine ⟨α, ⟨mem_conjSubgroup_iff.mpr (by
            simpa [α, mul_assoc] using Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀Γ) hγΓ) hγ₀Γ), ?_⟩,
            fun h1 ↦ hγ_ne (by
              have := congrArg (fun u ↦ γ₀ * (g i)⁻¹ * u * g i * γ₀⁻¹) h1
              simpa [α, mul_assoc] using this), ?_⟩
          · rw [← hg_spec i]
            calc α • (g i • ξ i) = g i • (γ₀⁻¹ • (γ • (γ₀ • ξ i))) := by simp [α, mul_smul]
              _ = g i • ξ i := by rw [hγ₀_eq, hζ_fix, ← hγ₀_eq, inv_smul_smul]
          · rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
            have h1 : α • ((g i * γ₀⁻¹) • cayleyToHyperboloid x) =
                (g i * γ₀⁻¹) • (γ • cayleyToHyperboloid x) := by simp [α, mul_smul]
            rw [h1, OrthochronousLorentz.hyperboloidDist_smul]; linarith
        by_cases hy_hi : T i < UpperHalfSpace.height y
        · right
          refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨γ₀, hγ₀Γ⟩,
            lorentzToUpperHalfSpaceIsom (g i)⁻¹ y, ⟨y, hy_hi, rfl⟩, ?_⟩⟩
          simp [y, lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
        · left
          push Not at hy_hi
          obtain ⟨p, hpP, z, hzK, hzeq⟩ := hKci_cov i y hy_thin hy_hi
          have hpΓ : (g i)⁻¹ * p * g i ∈ Γ := mem_conjSubgroup_iff.mp hpP.1
          refine Set.mem_iUnion.mpr ⟨⟨γ₀ * ((g i)⁻¹ * p * g i), Γ.mul_mem hγ₀Γ hpΓ⟩,
            lorentzToUpperHalfSpaceIsom (g i)⁻¹ z,
            Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, z, hzK, rfl⟩)), ?_⟩
          have h1 := congrArg (lorentzToUpperHalfSpaceIsom (γ₀ * (g i)⁻¹)) hzeq
          simpa only [y, lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
            hyperboloidToUpperHalfSpace_cayley, mul_smul, smul_inv_smul, inv_smul_smul] using h1
      · -- Loxodromic thin case
        left
        obtain ⟨γ₁, hγ₁Γ, z, hzK, hzeq⟩ := hK_lox_cov x ⟨γ, hγΓ, hγ_lox, hdγ⟩
        exact Set.mem_iUnion.mpr ⟨⟨γ₁, hγ₁Γ⟩, z, Or.inr hzK, hzeq⟩
  · -- Compact cusp collars
    intro i S _
    let Γi := conjSubgroup (g i) Γ
    let _ : DiscreteTopology Γi := discreteTopology_conj (g i) Γ
    have hΓi_tf : IsTorsionFree Γi := isTorsionFree_conj (g i) hΓ_tf
    have hΓi_vol : HasFiniteCovolume Γi := hasFiniteCovolume_conj (g i) hΓ_vol
    have hξi : IsParabolicFixedPoint Γi (sphereInfinity (E := E)) := by
      obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := hξ_para i
      refine ⟨g i * p * (g i)⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpΓ),
        (isParabolic_conj (g i) p).mpr hp_para, ?_⟩
      rw [← hg_spec i, mul_smul, mul_smul, inv_smul_smul, hp_fix]
    exact isCompact_cusp_collar hΓi_tf hΓi_vol hξi (hT_pos i)

end ThickThinDecomposition

end TauCeti
end
