module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration

import PaperLib.MeasureTheory.Constructions.OpenSection
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Canonical Affine Invariant Measures on Orbit Closures

Deduces `Dynamics.eskinMirzakhaniMohammadi_uniqueCanonicalMeasure` from Eskin–Mirzakhani
measure classification (`Dynamics.eskinMirzakhani_measureClassification`), EMM orbit-closure
rigidity (`Dynamics.eskinMirzakhaniMohammadi_orbitClosure`), and countability of
$\mathrm{SL}_2(\mathbb{R})$-orbit closures
(`Dynamics.eskinMirzakhaniMohammadi_countable_orbitClosures`), together with measure-theoretic
and linear-algebraic lemmas on integral period manifolds:

1. **Measure-theoretic & linear-algebraic tools** (under standard Lean axioms):
   - `Dynamics.eq_of_smulInvariant_of_ergodic_of_ac`: if $\mu_1$ is a $G$-invariant probability
     measure absolutely continuous with respect to a $G$-ergodic probability measure $\mu_2$, then
     $\mu_1 = \mu_2$.
   - `Dynamics.exists_closure_orbit_eq_support_of_ergodic`: every continuous ergodic
     probability-preserving action on a second-countable Borel space has a generic point whose
     orbit closure equals the support of the measure.
   - `Dynamics.measure_eq_zero_of_isAffineInvariantSubmanifold_ssubset_orbitClosure`: any proper
     affine invariant submanifold $N \subsetneq \overline{\mathrm{SL}_2(\mathbb{R}) \cdot x}$
     has measure zero under every affine invariant probability measure $\nu$ supported on
     $\overline{\mathrm{SL}_2(\mathbb{R}) \cdot x}$.
   - `Dynamics.absolutelyContinuous_of_isAffineInvariantMeasure_support_eq`: any two affine
     invariant probability measures on a second-countable integral period manifold with the same
     topological support are mutually absolutely continuous.
2. **Canonical measure uniqueness & ergodicity**:
   - `Dynamics.eskinMirzakhaniMohammadi_uniqueCanonicalMeasure_proof`: combines parabolic ergodic
     disintegration (`Dynamics.parabolicErgodicKernel`), Eskin–Mirzakhani measure classification,
     and countability of proper orbit closures to show every affine invariant probability measure
     supported on $\overline{\mathrm{SL}_2(\mathbb{R}) \cdot x}$ is
     $\mathrm{SL}_2(\mathbb{R})$-ergodic and therefore unique.

## Main declarations

- `Dynamics.eq_of_smulInvariant_of_ergodic_of_ac`
- `Dynamics.exists_closure_orbit_eq_support_of_ergodic`
- `Dynamics.measure_eq_zero_of_isAffineInvariantSubmanifold_ssubset_orbitClosure`
- `Dynamics.absolutelyContinuous_of_isAffineInvariantMeasure_support_eq`
- `Dynamics.eskinMirzakhaniMohammadi_uniqueCanonicalMeasure_proof`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal Matrix MatrixGroups

namespace Dynamics

/-! ### 1. Ergodic absolute continuity and affine subspace helpers (under standard Lean axioms) -/

section ErgodicAC

/-- If $\mu_1$ is a $G$-invariant Borel probability measure absolutely continuous with respect to
a $G$-ergodic Borel probability measure $\mu_2$, then $\mu_1 = \mu_2$. -/
theorem eq_of_smulInvariant_of_ergodic_of_ac {G Y : Type*} [Group G] [MulAction G Y]
    [MeasurableSpace Y] [MeasurableConstSMul G Y]
    {μ₁ μ₂ : Measure Y} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [SMulInvariantMeasure G Y μ₁] (h₂ : ErgodicSMul G Y μ₂)
    (hac : μ₁ ≪ μ₂) : μ₁ = μ₂ := by
  let _ : SMulInvariantMeasure G Y μ₂ := h₂.toSMulInvariantMeasure
  set f : Y → ℝ≥0∞ := μ₁.rnDeriv μ₂
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ₁ μ₂
  have hwd : μ₂.withDensity f = μ₁ := Measure.withDensity_rnDeriv_eq μ₁ μ₂ hac
  have hf_int : ∫⁻ y, f y ∂μ₂ = 1 := by
    have h1 := congrArg (fun m : Measure Y ↦ m Set.univ) hwd
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
    exact h1
  have hf_inv : ∀ g : G, (fun y ↦ f (g • y)) =ᵐ[μ₂] f := by
    intro g
    have hcomp_meas : Measurable (fun y : Y ↦ f (g • y)) := hf_meas.comp (measurable_const_smul g)
    have hwd_eq : μ₂.withDensity (fun y ↦ f (g • y)) = μ₂.withDensity f := by
      ext s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      have hmp := measurePreserving_smul g μ₂
      have hpre_eq : ∫⁻ y in s, f (g • y) ∂μ₂ = ∫⁻ z in (g⁻¹ • ·) ⁻¹' s, f z ∂μ₂ := by
        have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.smul g).measurableEmbedding
          f ((g⁻¹ • ·) ⁻¹' s)
        have hset : (g • ·) ⁻¹' ((g⁻¹ • ·) ⁻¹' s) = s := by ext y; simp
        rwa [hset] at h1
      rw [hpre_eq, ← withDensity_apply _ ((measurable_const_smul g⁻¹) hs),
        ← withDensity_apply _ hs, hwd]
      exact SMulInvariantMeasure.measure_preimage_smul g⁻¹ hs
    refine (withDensity_eq_iff hcomp_meas.aemeasurable hf_meas.aemeasurable ?_).mp hwd_eq
    have h1 := congrArg (fun m : Measure Y ↦ m Set.univ) hwd_eq
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hf_int] at h1
    rw [h1]; exact ENNReal.one_ne_top
  have hlt1 : ∀ᵐ y ∂μ₂, ¬ (f y < 1) := by
    have hmeas : MeasurableSet {y | f y < 1} := measurableSet_lt hf_meas measurable_const
    have hinv : ∀ g : G, (g • ·) ⁻¹' {y | f y < 1} =ᵐ[μ₂] {y | f y < 1} := fun g ↦
      (hf_inv g).mono fun y hy ↦ by
        simp only [mem_preimage, mem_ofPred_eq]; exact hy ▸ Iff.rfl
    rcases eventuallyEmptyOrUniv_iff.mp (h₂.aeconst_of_forall_preimage_smul_ae_eq hmeas hinv) with
      huniv | hempty
    · exfalso
      let d : Y → ℝ≥0∞ := fun y ↦ 1 - f y
      have hd_meas : Measurable d := measurable_const.sub hf_meas
      have hpos : 0 < ∫⁻ y, d y ∂μ₂ := by
        rw [lintegral_pos_iff_support hd_meas]
        have hsub : {y | f y < 1} ⊆ Function.support d := fun y hy ↦ by
          simp only [Function.mem_support, d, ne_eq, tsub_eq_zero_iff_le]; exact not_le_of_gt hy
        have hfull : μ₂ {y | f y < 1} = 1 := by
          have hadd := measure_add_measure_compl (μ := μ₂) hmeas
          rw [show μ₂ {y | f y < 1}ᶜ = 0 from ae_iff.mp huniv, add_zero, measure_univ] at hadd
          exact hadd
        exact lt_of_lt_of_le (by rw [hfull]; exact zero_lt_one) (measure_mono hsub)
      have hsum : ∫⁻ y, f y ∂μ₂ + ∫⁻ y, d y ∂μ₂ = 1 := by
        rw [← lintegral_add_left hf_meas]
        have h1 : ∀ᵐ y ∂μ₂, f y + d y = 1 :=
          huniv.mono fun y hy ↦ add_tsub_cancel_of_le hy.le
        rw [lintegral_congr_ae h1, lintegral_one, measure_univ]
      rw [hf_int] at hsum
      have h0 : ∫⁻ y, d y ∂μ₂ = 0 := by
        have := congrArg (fun x : ℝ≥0∞ ↦ x - 1) hsum
        simpa [ENNReal.add_sub_cancel_left ENNReal.one_ne_top] using this
      exact hpos.ne' h0
    · exact hempty
  have hgt1 : ∀ᵐ y ∂μ₂, ¬ (1 < f y) := by
    have hmeas : MeasurableSet {y | 1 < f y} := measurableSet_lt measurable_const hf_meas
    have hinv : ∀ g : G, (g • ·) ⁻¹' {y | 1 < f y} =ᵐ[μ₂] {y | 1 < f y} := fun g ↦
      (hf_inv g).mono fun y hy ↦ by
        simp only [mem_preimage, mem_ofPred_eq]; exact hy ▸ Iff.rfl
    rcases eventuallyEmptyOrUniv_iff.mp (h₂.aeconst_of_forall_preimage_smul_ae_eq hmeas hinv) with
      huniv | hempty
    · exfalso
      let d : Y → ℝ≥0∞ := fun y ↦ f y - 1
      have hd_meas : Measurable d := hf_meas.sub measurable_const
      have hpos : 0 < ∫⁻ y, d y ∂μ₂ := by
        rw [lintegral_pos_iff_support hd_meas]
        have hsub : {y | 1 < f y} ⊆ Function.support d := fun y hy ↦ by
          simp only [Function.mem_support, d, ne_eq, tsub_eq_zero_iff_le]; exact not_le_of_gt hy
        have hfull : μ₂ {y | 1 < f y} = 1 := by
          have hadd := measure_add_measure_compl (μ := μ₂) hmeas
          rw [show μ₂ {y | 1 < f y}ᶜ = 0 from ae_iff.mp huniv, add_zero, measure_univ] at hadd
          exact hadd
        exact lt_of_lt_of_le (by rw [hfull]; exact zero_lt_one) (measure_mono hsub)
      have hsum : ∫⁻ _y, (1 : ℝ≥0∞) ∂μ₂ + ∫⁻ y, d y ∂μ₂ = ∫⁻ y, f y ∂μ₂ := by
        rw [← lintegral_add_left measurable_const]
        exact lintegral_congr_ae (huniv.mono fun y hy ↦ add_tsub_cancel_of_le hy.le)
      rw [lintegral_one, measure_univ, hf_int] at hsum
      have h0 : ∫⁻ y, d y ∂μ₂ = 0 := by
        have := congrArg (fun x : ℝ≥0∞ ↦ x - 1) hsum
        simpa [ENNReal.add_sub_cancel_left ENNReal.one_ne_top] using this
      exact hpos.ne' h0
    · exact hempty
  have hfeq1 : f =ᵐ[μ₂] 1 := by
    filter_upwards [hlt1, hgt1] with y h1 h2; exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  rw [← hwd, withDensity_congr_ae hfeq1, withDensity_one]

private lemma smul_mem_support_of_smulInvariant {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {μ : Measure Y} [SMulInvariantMeasure G Y μ] {g : G} {x : Y} (hx : x ∈ μ.support) :
    g • x ∈ μ.support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  obtain ⟨V, hVU, hVopen, hgxV⟩ := mem_nhds_iff.mp hU
  have hpre : (g • ·) ⁻¹' V ∈ 𝓝 x := (hVopen.preimage (continuous_const_smul g)).mem_nhds hgxV
  have hpos : 0 < μ ((g • ·) ⁻¹' V) := hx _ hpre
  rw [SMulInvariantMeasure.measure_preimage_smul g hVopen.measurableSet] at hpos
  exact lt_of_lt_of_le hpos (measure_mono hVU)

/-- For a continuous ergodic probability-preserving action of a topological group $G$ on a
second-countable Borel space $Y$, there exists a generic point $x \in Y$ whose orbit closure
coincides with the topological support of $\mu$. -/
theorem exists_closure_orbit_eq_support_of_ergodic {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    (herg : ErgodicSMul G Y μ) :
    ∃ x : Y, closure (MulAction.orbit G x) = μ.support := by
  let _ : SMulInvariantMeasure G Y μ := herg.toSMulInvariantMeasure
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  let Bpos : Set (Set Y) := {U ∈ B | (U ∩ μ.support).Nonempty}
  have hBpos_cnt : Bpos.Countable := hB_cnt.mono fun _ h ↦ h.1
  have hfull_supp : ∀ᵐ x ∂μ, x ∈ μ.support := by rw [ae_iff]; exact Measure.measure_compl_support
  have hfull_orbit : ∀ U ∈ Bpos, ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ U := by
    intro U ⟨hUB, ⟨y, hyU, hysupp⟩⟩
    have hUopen : IsOpen U := hB_basis.isOpen hUB
    let S : Set Y := {x : Y | ∃ g : G, g • x ∈ U}
    have hSopen : IsOpen S := by
      have heq : S = ⋃ g : G, (g • ·) ⁻¹' U := by ext x; simp [S]
      rw [heq]; exact isOpen_iUnion fun g ↦ hUopen.preimage (continuous_const_smul g)
    have hSinv : ∀ h : G, (h • ·) ⁻¹' S =ᵐ[μ] S := fun h ↦
      Eventually.of_forall fun x ↦ by
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨g * h, by rwa [mul_smul]⟩,
          fun ⟨g, hg⟩ ↦ ⟨g * h⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
    have hSpos : μ S ≠ 0 := by
      have hUS : U ⊆ S := fun z hz ↦ ⟨1, by simpa using hz⟩
      have hUpos : 0 < μ U := (Measure.mem_support_iff_forall y).mp hysupp U (hUopen.mem_nhds hyU)
      exact fun h0 ↦ hUpos.ne' (measure_mono_null hUS h0)
    have h01 := herg.aeconst_of_forall_preimage_smul_ae_eq hSopen.measurableSet hSinv
    rcases eventuallyEmptyOrUniv_iff.mp h01 with huniv | hempty
    · exact huniv
    · exfalso; exact hSpos (by simpa [ae_iff] using hempty)
  have hcomb : ∀ᵐ x ∂μ, x ∈ μ.support ∧ ∀ U ∈ Bpos, ∃ g : G, g • x ∈ U :=
    hfull_supp.and ((ae_ball_iff hBpos_cnt).mpr hfull_orbit)
  obtain ⟨x, hxsupp, hxhit⟩ := hcomb.exists
  refine ⟨x, subset_antisymm ?_ ?_⟩
  · refine closure_minimal ?_ Measure.isClosed_support
    rintro _ ⟨g, rfl⟩; exact smul_mem_support_of_smulInvariant hxsupp
  · intro y hysupp
    rw [mem_closure_iff]
    intro V hV hyV
    obtain ⟨U, hUB, hyU, hUV⟩ := hB_basis.mem_nhds_iff.mp (hV.mem_nhds hyV)
    obtain ⟨g, hg⟩ := hxhit U ⟨hUB, ⟨y, hyU, hysupp⟩⟩
    exact ⟨g • x, hUV hg, g, rfl⟩

end ErgodicAC

section AffineSubspaceHelpers

private def glIntVecEquiv {d : ℕ} (γ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun v := (γ.map (Int.castRingHom ℝ)).1.mulVec v
  invFun v := (γ⁻¹.map (Int.castRingHom ℝ)).1.mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have hmul : (γ⁻¹.map (Int.castRingHom ℝ)).1 * (γ.map (Int.castRingHom ℝ)).1 = 1 := by
      have h := congrArg Units.val
        (map_mul (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)) γ⁻¹ γ)
      rw [inv_mul_cancel, map_one] at h
      exact h.symm
    rw [hmul, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have hmul : (γ.map (Int.castRingHom ℝ)).1 * (γ⁻¹.map (Int.castRingHom ℝ)).1 = 1 := by
      have h := congrArg Units.val
        (map_mul (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)) γ γ⁻¹)
      rw [mul_inv_cancel, map_one] at h
      exact h.symm
    rw [hmul, Matrix.one_mulVec]
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' c v := Matrix.mulVec_smul _ c v

private lemma glIntVecEquiv_apply {d : ℕ} (γ : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (v : Fin d → ℝ) :
    glIntVecEquiv γ v = (γ.map (Int.castRingHom ℝ)).1.mulVec v := rfl

private lemma glIntVecEquiv_complexified {d : ℕ} (γ : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (V : Submodule ℝ (Fin d → ℝ)) (p : PeriodSpace d) :
    ((glIntVecEquiv γ p.1, glIntVecEquiv γ p.2) : PeriodSpace d) ∈
      (complexifiedSubspace (V.map (glIntVecEquiv γ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) :
        Set (PeriodSpace d)) ↔
      p ∈ (complexifiedSubspace V : Set (PeriodSpace d)) := by
  simp only [SetLike.mem_coe, mem_complexifiedSubspace_iff, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩
    exact ⟨(glIntVecEquiv γ).injective hu_eq ▸ hu, (glIntVecEquiv γ).injective hv_eq ▸ hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, h1, rfl⟩, ⟨p.2, h2, rfl⟩⟩

private lemma exists_subspace_le_of_open_inter_iUnion_subset {d k₂ : ℕ}
    {V₁ : Submodule ℝ (Fin d → ℝ)} {V₂ : Fin k₂ → Submodule ℝ (Fin d → ℝ)}
    {O : Set (PeriodSpace d)} (hO : IsOpen O)
    (hsub : O ∩ (complexifiedSubspace V₁ : Set (PeriodSpace d)) ⊆
      O ∩ ⋃ j, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)))
    (hne : (O ∩ (complexifiedSubspace V₁ : Set (PeriodSpace d))).Nonempty) :
    ∃ j₂ : Fin k₂, V₁ ≤ V₂ j₂ := by
  classical
  let E := complexifiedSubspace V₁
  let μ : Measure E := Measure.addHaar
  obtain ⟨z₀, hz₀O, hz₀V⟩ := hne
  let O₁ : Set E := Subtype.val ⁻¹' O
  have hO₁_open : IsOpen O₁ := hO.preimage continuous_subtype_val
  have hO₁_pos : 0 < μ O₁ := hO₁_open.measure_pos μ ⟨⟨z₀, hz₀V⟩, hz₀O⟩
  have hO₁_sub : O₁ ⊆ ⋃ j₂ : Fin k₂,
      ((complexifiedSubspace (V₂ j₂)).comap E.subtype : Set E) := by
    intro z hz
    have hmem : (z : PeriodSpace d) ∈
        O ∩ ⋃ j, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) :=
      hsub ⟨hz, z.2⟩
    rcases mem_iUnion.mp hmem.2 with ⟨j₂, hj₂⟩
    exact mem_iUnion.mpr ⟨j₂, hj₂⟩
  by_contra hnone
  push Not at hnone
  have hnull : μ (⋃ j₂ : Fin k₂,
      ((complexifiedSubspace (V₂ j₂)).comap E.subtype : Set E)) = 0 := by
    refine measure_iUnion_null fun j₂ ↦ Measure.addHaar_submodule μ _ ?_
    intro htop
    apply hnone j₂
    intro v hv
    have hmem : (⟨(v, 0), hv, V₁.zero_mem⟩ : E) ∈
        (complexifiedSubspace (V₂ j₂)).comap E.subtype := by
      rw [htop]; trivial
    exact hmem.1
  exact hO₁_pos.ne' (measure_mono_null hO₁_sub hnull)

private lemma exists_mem_diff_iUnion_of_ne_subspace {d k₂ : ℕ}
    {V₀ : Submodule ℝ (Fin d → ℝ)} {V₂ : Fin k₂ → Submodule ℝ (Fin d → ℝ)}
    {O : Set (PeriodSpace d)} (hO : IsOpen O)
    (hne : (O ∩ (complexifiedSubspace V₀ : Set (PeriodSpace d))).Nonempty) :
    ∃ z ∈ O ∩ (complexifiedSubspace V₀ : Set (PeriodSpace d)),
      ∀ j : Fin k₂, ¬ (V₀ ≤ V₂ j) → z ∉ (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) := by
  classical
  let E := complexifiedSubspace V₀
  let μ : Measure E := Measure.addHaar
  obtain ⟨z₀, hz₀O, hz₀V⟩ := hne
  let O₁ : Set E := Subtype.val ⁻¹' O
  have hO₁_open : IsOpen O₁ := hO.preimage continuous_subtype_val
  have hO₁_pos : 0 < μ O₁ := hO₁_open.measure_pos μ ⟨⟨z₀, hz₀V⟩, hz₀O⟩
  let bad : Set E := ⋃ (j : Fin k₂) (_ : ¬ (V₀ ≤ V₂ j)),
      ((complexifiedSubspace (V₂ j)).comap E.subtype : Set E)
  have hbad_null : μ bad = 0 := by
    refine measure_iUnion_null fun j ↦ measure_iUnion_null fun hnotle ↦ ?_
    refine Measure.addHaar_submodule μ _ fun htop ↦ hnotle fun v hv ↦ ?_
    have hmem : (⟨(v, 0), hv, V₀.zero_mem⟩ : E) ∈
        (complexifiedSubspace (V₂ j)).comap E.subtype := by
      rw [htop]; trivial
    exact hmem.1
  have hdiff_ne : (O₁ \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hO₁_pos.ne' (measure_mono_null hemp hbad_null)
  obtain ⟨z, hzO, hznotbad⟩ := hdiff_ne
  refine ⟨z.1, ⟨hzO, z.2⟩, fun j hnotle hmem ↦ hznotbad ?_⟩
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hnotle, hmem⟩⟩

private lemma chart_image_inter_subset_eq {d : ℕ} {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph X (PeriodSpace d)} {U W C : Set X} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)}
    (hWsubU : W ⊆ U) (hUsub : U ⊆ e.source)
    (hEq : e '' (U ∩ C) =
      e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d))) :
    e '' (W ∩ C) =
      e '' W ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) := by
  ext z
  constructor
  · rintro ⟨y, ⟨hyW, hyC⟩, rfl⟩
    have hmem : e y ∈ e '' (U ∩ C) := ⟨y, ⟨hWsubU hyW, hyC⟩, rfl⟩
    rw [hEq] at hmem
    exact ⟨⟨y, hyW, rfl⟩, hmem.2⟩
  · rintro ⟨⟨y, hyW, rfl⟩, hU'⟩
    have hmem : e y ∈ e '' (U ∩ C) := by
      rw [hEq]
      exact ⟨⟨y, hWsubU hyW, rfl⟩, hU'⟩
    rcases hmem with ⟨y', ⟨hy'U, hy'C⟩, heq⟩
    have hy_eq : y' = y := e.injOn (hUsub hy'U) (hUsub (hWsubU hyW)) heq
    exact ⟨y, ⟨hyW, hy_eq ▸ hy'C⟩, rfl⟩

private lemma chart_transport_inter_eq {d : ℕ} {X : Type*} [TopologicalSpace X]
    {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)} {W C : Set X} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)} {γ : Matrix.GeneralLinearGroup (Fin d) ℤ}
    (hγ : ∀ y ∈ W, e₂ y = (glIntVecEquiv γ (e₁ y).1, glIntVecEquiv γ (e₁ y).2))
    (hEq₁ : e₁ '' (W ∩ C) =
      e₁ '' W ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d))) :
    e₂ '' (W ∩ C) =
      e₂ '' W ∩ ⋃ j : Fin k,
        (complexifiedSubspace ((V j).map (glIntVecEquiv γ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) :
          Set (PeriodSpace d)) := by
  ext z
  constructor
  · rintro ⟨y, ⟨hyW, hyC⟩, rfl⟩
    have hmem : e₁ y ∈ e₁ '' (W ∩ C) := ⟨y, ⟨hyW, hyC⟩, rfl⟩
    rw [hEq₁] at hmem
    rcases mem_iUnion.mp hmem.2 with ⟨j, hj⟩
    refine ⟨⟨y, hyW, rfl⟩, mem_iUnion.mpr ⟨j, ?_⟩⟩
    rw [hγ y hyW, glIntVecEquiv_complexified]
    exact hj
  · rintro ⟨⟨y, hyW, rfl⟩, hU'⟩
    rcases mem_iUnion.mp hU' with ⟨j, hj⟩
    rw [hγ y hyW, glIntVecEquiv_complexified] at hj
    have hmem : e₁ y ∈ e₁ '' (W ∩ C) := by
      rw [hEq₁]
      exact ⟨⟨y, hyW, rfl⟩, mem_iUnion.mpr ⟨j, hj⟩⟩
    rcases hmem with ⟨y', ⟨hy'W, hy'C⟩, heq⟩
    have he₂eq : e₂ y' = e₂ y := by rw [hγ y' hy'W, hγ y hyW, heq]
    exact ⟨y', ⟨hy'W, hy'C⟩, he₂eq⟩

private lemma measurableSet_chart_image_inter {d : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {e : OpenPartialHomeomorph X (PeriodSpace d)} {W E : Set X}
    (hW_open : IsOpen W) (hW_sub : W ⊆ e.source) (hE_meas : MeasurableSet E) :
    MeasurableSet (e '' (E ∩ W)) := by
  have himg_open : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW_open hW_sub
  have himg_sub : e '' W ⊆ e.target := (Set.image_mono hW_sub).trans e.mapsTo.image_subset
  let f : (e '' W) → X := fun z ↦ e.symm z.1
  have hf_meas : Measurable f := (e.continuousOn_symm.mono himg_sub).domRestrict.measurable
  have heq : e '' (E ∩ W) = Subtype.val '' (f ⁻¹' (E ∩ W)) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists, f]
    constructor
    · rintro ⟨y, ⟨hyE, hyW⟩, rfl⟩
      refine ⟨e y, ⟨y, hyW, rfl⟩, ?_, rfl⟩
      rw [e.left_inv (hW_sub hyW)]
      exact ⟨hyE, hyW⟩
    · rintro ⟨w, ⟨y, hyW, rfl⟩, ⟨h1, h2⟩, rfl⟩
      rw [e.left_inv (hW_sub hyW)] at h1 h2
      exact ⟨y, ⟨h1, hyW⟩, rfl⟩
  rw [heq]
  exact himg_open.measurableSet.subtype_image (hf_meas (hE_meas.inter hW_open.measurableSet))

private lemma exists_transition_chart_transport {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} (hpm : IsIntegralPeriodManifold d X A)
    {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)}
    (he₁ : e₁ ∈ atlas (PeriodSpace d) X) (he₂ : e₂ ∈ atlas (PeriodSpace d) X)
    {q : X} (hqe₁ : q ∈ e₁.source) (hqe₂ : q ∈ e₂.source)
    {U₁ U₂ C₁ C₂ : Set X} (hU₁open : IsOpen U₁) (hU₂open : IsOpen U₂)
    (hqU₁ : q ∈ U₁) (hqU₂ : q ∈ U₂) (hU₁sub : U₁ ⊆ e₁.source) (hU₂sub : U₂ ⊆ e₂.source)
    {k₁ k₂ : ℕ} {V₁ : Fin k₁ → Submodule ℝ (Fin d → ℝ)} {V₂ : Fin k₂ → Submodule ℝ (Fin d → ℝ)}
    {m₁ : ℕ} (hV₁dim : ∀ j, Module.finrank ℝ (V₁ j) = m₁)
    (hEq₁ : e₁ '' (U₁ ∩ C₁) =
      e₁ '' U₁ ∩ ⋃ j : Fin k₁, (complexifiedSubspace (V₁ j) : Set (PeriodSpace d)))
    (hEq₂ : e₂ '' (U₂ ∩ C₂) =
      e₂ '' U₂ ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d))) :
    ∃ (W₀ W : Set X) (γ : Matrix.GeneralLinearGroup (Fin d) ℤ)
      (V₁' : Fin k₁ → Submodule ℝ (Fin d → ℝ)),
      IsOpen W₀ ∧ IsOpen W ∧ q ∈ W ∧ W ⊆ U₁ ∧ W ⊆ U₂ ∧ W ⊆ W₀ ∧
      W ⊆ e₁.source ∧ W ⊆ e₂.source ∧ IsOpen (e₂ '' W) ∧
      (∀ y ∈ W₀, e₂ y = (glIntVecEquiv γ (e₁ y).1, glIntVecEquiv γ (e₁ y).2)) ∧
      (∀ j, V₁' j = (V₁ j).map (glIntVecEquiv γ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) ∧
      (∀ j, Module.finrank ℝ (V₁' j) = m₁) ∧
      e₂ '' (W ∩ C₁) =
        e₂ '' W ∩ ⋃ j : Fin k₁, (complexifiedSubspace (V₁' j) : Set (PeriodSpace d)) ∧
      e₂ '' (W ∩ C₂) =
        e₂ '' W ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) := by
  obtain ⟨W₀, γ, hW₀open, hqW₀, _, hW₀eq⟩ :=
    hpm.integral_transitions e₁ e₂ he₁ he₂ q ⟨hqe₁, hqe₂⟩
  let W : Set X := U₁ ∩ U₂ ∩ W₀
  have hWopen : IsOpen W := (hU₁open.inter hU₂open).inter hW₀open
  have hWsubU₁ : W ⊆ U₁ := fun _ h ↦ h.1.1
  have hWsubU₂ : W ⊆ U₂ := fun _ h ↦ h.1.2
  let V₁' : Fin k₁ → Submodule ℝ (Fin d → ℝ) :=
    fun j ↦ (V₁ j).map (glIntVecEquiv γ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  refine ⟨W₀, W, γ, V₁', hW₀open, hWopen, ⟨⟨hqU₁, hqU₂⟩, hqW₀⟩, hWsubU₁, hWsubU₂,
    fun _ h ↦ h.2, hWsubU₁.trans hU₁sub, hWsubU₂.trans hU₂sub,
    e₂.isOpen_image_of_subset_source hWopen (hWsubU₂.trans hU₂sub), hW₀eq, fun _ ↦ rfl,
    fun j ↦ by rw [LinearEquiv.finrank_map_eq, hV₁dim j],
    chart_transport_inter_eq (fun y hy ↦ hW₀eq y hy.2)
      (chart_image_inter_subset_eq hWsubU₁ hU₁sub hEq₁),
    chart_image_inter_subset_eq hWsubU₂ hU₂sub hEq₂⟩

end AffineSubspaceHelpers

/-! ### 2. Proper affine submanifolds are null and same-support affine measures are equivalent -/

section AffineMeasureSubspaces

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
  {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]

private lemma finrank_lt_of_isAffineInvariantSubmanifold_ssubset {x : unitAreaLocus A}
    {N : Set (unitAreaLocus A)} {ν : Measure (unitAreaLocus A)}
    (hN_ne : N.Nonempty) (hN_closed : IsClosed N)
    (hN_inv : ∀ (g : SL(2, ℝ)) (y : unitAreaLocus A), y ∈ N →
      ∀ hy : g • (y : X) ∈ unitAreaLocus A, (⟨g • (y : X), hy⟩ : unitAreaLocus A) ∈ N)
    {mN : ℕ} (hN_charts : ∀ y ∈ radialConeMap A '' (Set.univ ×ˢ N),
      ∃ e ∈ atlas (PeriodSpace d) X, y ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = mN) ∧ IsOpen U ∧ y ∈ U ∧ U ⊆ e.source ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ N)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)))
    {mν : ℕ} (hν_charts : ∀ y ∈ radialConeMap A '' (Set.univ ×ˢ ν.support),
      ∃ e ∈ atlas (PeriodSpace d) X, y ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = mν) ∧ IsOpen U ∧ y ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A mν ν).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (hsupp : let _ := unitAreaSpecialLinearAct A hpm.area_sl2_invariant
      ν.support = closure (MulAction.orbit SL(2, ℝ) x))
    (hssub : N ⊂ ν.support) :
    mN < mν := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) := unitAreaSpecialLinearAct A hpm.area_sl2_invariant
  let CN : Set X := radialConeMap A '' (Set.univ ×ˢ N)
  let CM : Set X := radialConeMap A '' (Set.univ ×ˢ ν.support)
  have hCN_sub_CM : CN ⊆ CM := Set.image_mono (Set.prod_mono_right hssub.subset)
  obtain ⟨y₀, hy₀N⟩ := hN_ne
  have hy₀CN : (y₀ : X) ∈ CN :=
    ⟨(1, y₀), ⟨trivial, hy₀N⟩, by rw [radialConeMap_apply, one_smul]⟩
  have hy₀CM : (y₀ : X) ∈ CM := hCN_sub_CM hy₀CN
  obtain ⟨e₁, he₁, hy₀e₁, k₁, V₁, U₁, hk₁, hV₁dim, hU₁open, hy₀U₁, hU₁sub, hEq₁⟩ :=
    hN_charts (y₀ : X) hy₀CN
  obtain ⟨e₂, he₂, hy₀e₂, k₂, V₂, U₂, c₂, μV₂, hk₂, hV₂dim, hU₂open, hy₀U₂, hU₂sub, _, hEq₂, _⟩ :=
    hν_charts (y₀ : X) hy₀CM
  obtain ⟨_, W, _, V₁', _, hWopen, hy₀W, _, _, _, _, hWsube₂, hOopen, _, _, hV₁'dim, hEqW₁,
    hEqW₂⟩ := exists_transition_chart_transport hpm he₁ he₂ hy₀e₁ hy₀e₂ hU₁open hU₂open hy₀U₁
      hy₀U₂ hU₁sub hU₂sub hV₁dim hEq₁ hEq₂
  have hy₀_img : e₂ (y₀ : X) ∈ e₂ '' (W ∩ CN) := ⟨(y₀ : X), ⟨hy₀W, hy₀CN⟩, rfl⟩
  rw [hEqW₁] at hy₀_img
  rcases mem_iUnion.mp hy₀_img.2 with ⟨j₁, hj₁⟩
  have hsub_O : e₂ '' W ∩ (complexifiedSubspace (V₁' j₁) : Set (PeriodSpace d)) ⊆
      e₂ '' W ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) := by
    intro z hz
    have h1 : z ∈ e₂ '' (W ∩ CN) := by
      rw [hEqW₁]; exact ⟨hz.1, mem_iUnion.mpr ⟨j₁, hz.2⟩⟩
    have h2 : z ∈ e₂ '' (W ∩ CM) := Set.image_mono (Set.inter_subset_inter_right W hCN_sub_CM) h1
    rwa [hEqW₂] at h2
  obtain ⟨j₂, hle⟩ := exists_subspace_le_of_open_inter_iUnion_subset hOopen hsub_O
    ⟨e₂ (y₀ : X), hy₀_img.1, hj₁⟩
  have hmN_le : mN ≤ mν := by
    rw [← hV₁'dim j₁, ← hV₂dim j₂]; exact Submodule.finrank_mono hle
  refine lt_of_le_of_ne hmN_le fun hmeq ↦ ?_
  have hVeq : V₁' j₁ = V₂ j₂ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hV₁'dim j₁, hV₂dim j₂, hmeq])
  obtain ⟨z, ⟨hzO, hzV⟩, hz_not⟩ :=
    exists_mem_diff_iUnion_of_ne_subspace hOopen (V₀ := V₂ j₂) (V₂ := V₂)
      ⟨e₂ (y₀ : X), hy₀_img.1, hVeq ▸ hj₁⟩
  let badUnion : Set (PeriodSpace d) :=
    ⋃ (j : Fin k₂) (_ : ¬ (V₂ j₂ ≤ V₂ j)), (complexifiedSubspace (V₂ j) : Set (PeriodSpace d))
  have hbad_closed : IsClosed badUnion :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      Submodule.isClosed_of_finiteDimensional (complexifiedSubspace (V₂ j))
  let O' : Set (PeriodSpace d) := e₂ '' W \ badUnion
  have hO'_open : IsOpen O' := hOopen.sdiff hbad_closed
  have hzO' : z ∈ O' := ⟨hzO, fun hmem ↦ by
    rcases mem_iUnion.mp hmem with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hnotle, hzj⟩
    exact hz_not j hnotle hzj⟩
  let U_open : Set X := W ∩ e₂ ⁻¹' O'
  have hUopen_open : IsOpen U_open := by
    have h1 : U_open = W ∩ (e₂.source ∩ e₂ ⁻¹' O') := by
      ext p; exact ⟨fun ⟨hpW, hpO⟩ ↦ ⟨hpW, hWsube₂ hpW, hpO⟩, fun ⟨hpW, _, hpO⟩ ↦ ⟨hpW, hpO⟩⟩
    rw [h1]
    exact hWopen.inter (e₂.continuousOn.isOpen_inter_preimage e₂.open_source hO'_open)
  have hUopen_sub : U_open ∩ CM ⊆ CN := by
    intro p ⟨⟨hpW, hpO'⟩, hpCM⟩
    have hep : e₂ p ∈ e₂ '' (W ∩ CM) := ⟨p, ⟨hpW, hpCM⟩, rfl⟩
    rw [hEqW₂] at hep
    rcases mem_iUnion.mp hep.2 with ⟨j, hj⟩
    have hjle : V₂ j₂ ≤ V₂ j := by
      by_contra hnotle
      exact hpO'.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hnotle, hj⟩⟩)
    have hjeq : V₂ j = V₂ j₂ :=
      (Submodule.eq_of_le_of_finrank_eq hjle (by rw [hV₂dim j₂, hV₂dim j])).symm
    have hepN : e₂ p ∈ e₂ '' (W ∩ CN) := by
      rw [hEqW₁]; exact ⟨⟨p, hpW, rfl⟩, mem_iUnion.mpr ⟨j₁, by rwa [hVeq, ← hjeq]⟩⟩
    rcases hepN with ⟨p', ⟨hp'W, hp'CN⟩, hpeq⟩
    have hp_eq : p' = p := e₂.injOn (hWsube₂ hp'W) (hWsube₂ hpW) hpeq
    exact hp_eq ▸ hp'CN
  have hzCM : z ∈ e₂ '' (W ∩ CM) := by rw [hEqW₂]; exact ⟨hzO, mem_iUnion.mpr ⟨j₂, hzV⟩⟩
  rcases hzCM with ⟨p₀, ⟨hp₀W, hp₀CM⟩, hp₀eq⟩
  have hp₀U : p₀ ∈ U_open := ⟨hp₀W, by change e₂ p₀ ∈ O'; rwa [hp₀eq]⟩
  rcases hp₀CM with ⟨⟨r₀, y₁⟩, ⟨_, hy₁M⟩, hr₀y₁⟩
  let V_unit : Set (unitAreaLocus A) := (fun y : unitAreaLocus A ↦ r₀ • (y : X)) ⁻¹' U_open
  have _ : ContinuousSMul {r : ℝ // 0 < r} X := hpm.isQuadraticConeScaling.continuousSMul
  have hVunit_open : IsOpen V_unit :=
    hUopen_open.preimage (continuous_const.smul continuous_subtype_val)
  have hy₁V : y₁ ∈ V_unit := by
    change r₀ • (y₁ : X) ∈ U_open
    have hr : r₀ • (y₁ : X) = p₀ := hr₀y₁
    rwa [hr]
  rw [hsupp] at hy₁M
  obtain ⟨y₂, hy₂V, ⟨g, rfl⟩⟩ := mem_closure_iff.mp hy₁M V_unit hVunit_open hy₁V
  have hgxM : g • x ∈ ν.support := by rw [hsupp]; exact subset_closure ⟨g, rfl⟩
  have hgxCN : r₀ • ((g • x : unitAreaLocus A) : X) ∈ CN :=
    hUopen_sub ⟨hy₂V, ⟨(r₀, g • x), ⟨trivial, hgxM⟩, rfl⟩⟩
  rcases hgxCN with ⟨⟨r', y'⟩, ⟨_, hy'N⟩, hr'eq⟩
  have hgx_eq_y' : g • x = y' := by
    have hinj := (radialConeHomeomorph A).injective
      (show radialConeHomeomorph A (r', y') = radialConeHomeomorph A (r₀, g • x) from hr'eq)
    exact (congrArg Prod.snd hinj).symm
  have hgxN : g • x ∈ N := hgx_eq_y' ▸ hy'N
  have hxN : x ∈ N := by
    have h1 := hN_inv g⁻¹ (g • x) hgxN (by
      change g⁻¹ • (g • (x : X)) ∈ unitAreaLocus A; rw [inv_smul_smul]; exact x.2)
    have h2 : (⟨g⁻¹ • ((g • x : unitAreaLocus A) : X),
        by change g⁻¹ • (g • (x : X)) ∈ unitAreaLocus A; rw [inv_smul_smul]; exact x.2⟩ :
          unitAreaLocus A) = x := Subtype.ext (inv_smul_smul g (x : X))
    rwa [h2] at h1
  have hMsubN : ν.support ⊆ N := by
    rw [hsupp]
    refine closure_minimal ?_ hN_closed
    rintro _ ⟨h, rfl⟩
    exact hN_inv h x hxN (by change A (h • (x : X)) = 1; rw [hpm.area_sl2_invariant, x.2])
  exact hssub.ne (subset_antisymm hssub.subset hMsubN)

private lemma finrank_eq_of_isAffineInvariantMeasure_support_eq {ν₁ ν₂ : Measure (unitAreaLocus A)}
    (hν₁ : IsAffineInvariantMeasure d A ν₁)
    (hsupp : ν₁.support = ν₂.support)
    {m₁ m₂ : ℕ}
    (hcharts₁ : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν₁.support),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m₁) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν₁.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A m₁ ν₁).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (hcharts₂ : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν₂.support),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m₂) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν₂.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A m₂ ν₂).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) :
    m₁ = m₂ := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  let C : Set X := radialConeMap A '' (Set.univ ×ˢ ν₁.support)
  have hC_eq : radialConeMap A '' (Set.univ ×ˢ ν₂.support) = C := by rw [← hsupp]
  obtain ⟨y₀, hy₀⟩ := hν₁.isAffineInvariantSubmanifold_support.1
  have hy₀C : (y₀ : X) ∈ C := ⟨(1, y₀), ⟨trivial, hy₀⟩, by rw [radialConeMap_apply, one_smul]⟩
  obtain ⟨e₁, he₁, hy₀e₁, k₁, V₁, U₁, _, _, _, hV₁dim, hU₁open, hy₀U₁, hU₁sub, _, hEq₁, _⟩ :=
    hcharts₁ (y₀ : X) hy₀C
  obtain ⟨e₂, he₂, hy₀e₂, k₂, V₂, U₂, _, _, _, hV₂dim, hU₂open, hy₀U₂, hU₂sub, _, hEq₂, _⟩ :=
    hcharts₂ (y₀ : X) (hC_eq.symm ▸ hy₀C)
  obtain ⟨_, W, _, V₁', _, _, hy₀W, _, _, _, _, _, hOopen, _, _, hV₁'dim, hEqW₁, hEqW₂⟩ :=
    exists_transition_chart_transport hpm he₁ he₂ hy₀e₁ hy₀e₂ hU₁open hU₂open hy₀U₁ hy₀U₂
      hU₁sub hU₂sub hV₁dim hEq₁ (by rwa [hC_eq] at hEq₂)
  have hEqO : e₂ '' W ∩ ⋃ j : Fin k₁, (complexifiedSubspace (V₁' j) : Set (PeriodSpace d)) =
      e₂ '' W ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) :=
    hEqW₁.symm.trans hEqW₂
  have hy₀img : e₂ (y₀ : X) ∈ e₂ '' (W ∩ C) := ⟨(y₀ : X), ⟨hy₀W, hy₀C⟩, rfl⟩
  have hy₀1 := hEqW₁ ▸ hy₀img
  have hy₀2 := hEqW₂ ▸ hy₀img
  rcases mem_iUnion.mp hy₀1.2 with ⟨j₁, hj₁⟩
  rcases mem_iUnion.mp hy₀2.2 with ⟨j₂, hj₂⟩
  obtain ⟨j₂', hle₁₂⟩ := exists_subspace_le_of_open_inter_iUnion_subset hOopen
    (fun z hz ↦ by
      have h1 : z ∈ e₂ '' W ∩ ⋃ j : Fin k₁, (complexifiedSubspace (V₁' j) : Set (PeriodSpace d)) :=
        ⟨hz.1, mem_iUnion.mpr ⟨j₁, hz.2⟩⟩
      rwa [hEqO] at h1) ⟨e₂ (y₀ : X), hy₀1.1, hj₁⟩
  obtain ⟨j₁', hle₂₁⟩ := exists_subspace_le_of_open_inter_iUnion_subset hOopen
    (fun z hz ↦ by
      have h1 : z ∈ e₂ '' W ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) :=
        ⟨hz.1, mem_iUnion.mpr ⟨j₂, hz.2⟩⟩
      rwa [← hEqO] at h1) ⟨e₂ (y₀ : X), hy₀2.1, hj₂⟩
  have h12 : m₁ ≤ m₂ := by rw [← hV₁'dim j₁, ← hV₂dim j₂']; exact Submodule.finrank_mono hle₁₂
  have h21 : m₂ ≤ m₁ := by rw [← hV₂dim j₂, ← hV₁'dim j₁']; exact Submodule.finrank_mono hle₂₁
  exact le_antisymm h12 h21

section

variable [BorelSpace X]

private lemma homogeneousConeMeasure_inter_open_eq_zero_at {ν₁ ν₂ : Measure (unitAreaLocus A)}
    {m₁ : ℕ} (hsupp : ν₁.support = ν₂.support)
    (hcharts₁ : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν₁.support),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m₁) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν₁.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A m₁ ν₁).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (hcharts₂ : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν₂.support),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m₁) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν₂.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A m₁ ν₂).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    {E : Set X} (hE_meas : MeasurableSet E)
    (hE2 : homogeneousConeMeasure A m₁ ν₂ E = 0)
    {q : X} (hqC : q ∈ radialConeMap A '' (Set.univ ×ˢ ν₁.support)) :
    ∃ W : Set X, IsOpen W ∧ q ∈ W ∧ homogeneousConeMeasure A m₁ ν₁ (E ∩ W) = 0 := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  let C : Set X := radialConeMap A '' (Set.univ ×ˢ ν₁.support)
  have hC_eq : radialConeMap A '' (Set.univ ×ˢ ν₂.support) = C := by rw [← hsupp]
  obtain ⟨e₁, he₁, hqe₁, k₁, V₁, U₁, c₁, μV₁, _, hV₁dim, hU₁open, hqU₁, hU₁sub, hc₁, hEq₁,
    hmeas₁⟩ := hcharts₁ q hqC
  obtain ⟨e₂, he₂, hqe₂, k₂, V₂, U₂, c₂, μV₂, _, hV₂dim, hU₂open, hqU₂, hU₂sub, hc₂, hEq₂,
    hmeas₂⟩ := hcharts₂ q (hC_eq.symm ▸ hqC)
  obtain ⟨W₀, W, γ, V₁', _, hWopen, hqW, hWsubU₁, hWsubU₂, hWsubW₀, hWsube₁, hWsube₂, hOopen,
    hW₀eq, hV₁'eq, hV₁'dim, hEqW₁, hEqW₂⟩ := exists_transition_chart_transport hpm he₁ he₂ hqe₁
      hqe₂ hU₁open hU₂open hqU₁ hqU₂ hU₁sub hU₂sub hV₁dim hEq₁ (by rwa [hC_eq] at hEq₂)
  have hEqO : e₂ '' W ∩ ⋃ j : Fin k₁, (complexifiedSubspace (V₁' j) : Set (PeriodSpace d)) =
      e₂ '' W ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) :=
    hEqW₁.symm.trans hEqW₂
  let S₁ : Set (PeriodSpace d) := e₁ '' (E ∩ W)
  let S₂ : Set (PeriodSpace d) := e₂ '' (E ∩ W)
  have hS₁_meas : MeasurableSet S₁ := measurableSet_chart_image_inter hWopen hWsube₁ hE_meas
  have hS₂_meas : MeasurableSet S₂ := measurableSet_chart_image_inter hWopen hWsube₂ hE_meas
  have he₁_aem : AEMeasurable e₁ ((homogeneousConeMeasure A m₁ ν₁).restrict U₁) :=
    (e₁.continuousOn.mono hU₁sub).aemeasurable hU₁open.measurableSet
  have he₂_aem : AEMeasurable e₂ ((homogeneousConeMeasure A m₁ ν₂).restrict U₂) :=
    (e₂.continuousOn.mono hU₂sub).aemeasurable hU₂open.measurableSet
  have hpre_eq : ∀ {e : OpenPartialHomeomorph X (PeriodSpace d)} {U : Set X},
      W ⊆ U → U ⊆ e.source → e ⁻¹' (e '' (E ∩ W)) ∩ U = E ∩ W := fun {e U} hWU hUe ↦ by
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨⟨p', ⟨hp'E, hp'W⟩, hpeq⟩, hpU⟩ ↦ ?_,
      fun ⟨hpE, hpW⟩ ↦ ⟨⟨p, ⟨hpE, hpW⟩, rfl⟩, hWU hpW⟩⟩
    exact e.injOn ((hWU.trans hUe) hp'W) (hUe hpU) hpeq ▸ ⟨hp'E, hp'W⟩
  have hS₂_sub : S₂ ⊆ e₂ '' U₂ := Set.image_mono (Set.inter_subset_right.trans hWsubU₂)
  have hS₁_sub : S₁ ⊆ e₁ '' U₁ := Set.image_mono (Set.inter_subset_right.trans hWsubU₁)
  have hS₂_zero : ∀ j₂ : Fin k₂, (Measure.map Subtype.val (μV₂ j₂)) S₂ = 0 := by
    have hsum0 : Measure.map e₂ ((homogeneousConeMeasure A m₁ ν₂).restrict U₂) S₂ = 0 := by
      rw [Measure.map_apply_of_aemeasurable he₂_aem hS₂_meas,
        Measure.restrict_apply' hU₂open.measurableSet, hpre_eq hWsubU₂ hU₂sub]
      exact measure_mono_null Set.inter_subset_left hE2
    rw [hmeas₂, sum_apply] at hsum0
    intro j₂
    have hterm0 : c₂ j₂ * (Measure.map Subtype.val (μV₂ j₂)).restrict (e₂ '' U₂) S₂ = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) j₂ (Finset.mem_univ j₂)
    rw [Measure.restrict_apply hS₂_meas, Set.inter_eq_left.mpr hS₂_sub] at hterm0
    exact (mul_eq_zero.mp hterm0).resolve_left (hc₂ j₂).1
  refine ⟨W, hWopen, hqW, ?_⟩
  have hmap₁_eq : homogeneousConeMeasure A m₁ ν₁ (E ∩ W) =
      Measure.map e₁ ((homogeneousConeMeasure A m₁ ν₁).restrict U₁) S₁ := by
    rw [Measure.map_apply_of_aemeasurable he₁_aem hS₁_meas,
      Measure.restrict_apply' hU₁open.measurableSet, hpre_eq hWsubU₁ hU₁sub]
  rw [hmap₁_eq, hmeas₁, sum_apply]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS₁_meas, Set.inter_eq_left.mpr hS₁_sub]
  suffices hterm : (Measure.map Subtype.val (μV₁ j₁)) S₁ = 0 by rw [hterm, mul_zero]
  by_cases hne : (e₂ '' W ∩ (complexifiedSubspace (V₁' j₁) : Set (PeriodSpace d))).Nonempty
  · obtain ⟨j₂, hle⟩ := exists_subspace_le_of_open_inter_iUnion_subset hOopen
      (fun z hz ↦ by
        have h1 : z ∈ e₂ '' W ∩ ⋃ j : Fin k₁,
            (complexifiedSubspace (V₁' j) : Set (PeriodSpace d)) :=
          ⟨hz.1, mem_iUnion.mpr ⟨j₁, hz.2⟩⟩
        rwa [hEqO] at h1) hne
    have hVeq : (V₁ j₁).map (glIntVecEquiv γ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = V₂ j₂ :=
      (hV₁'eq j₁).symm.trans
        (Submodule.eq_of_le_of_finrank_eq hle (by rw [hV₁'dim j₁, hV₂dim j₂]))
    let Llin : complexifiedSubspace (V₁ j₁) ≃ₗ[ℝ] complexifiedSubspace (V₂ j₂) :=
      (complexifiedTransitionEquiv (V₁ j₁) (glIntVecEquiv γ)).trans
        (LinearEquiv.ofEq _ _ (congrArg complexifiedSubspace hVeq))
    let L : complexifiedSubspace (V₁ j₁) ≃L[ℝ] complexifiedSubspace (V₂ j₂) :=
      Llin.toContinuousLinearEquiv
    have _ : (μV₁ j₁).IsAddHaarMeasure := (hc₁ j₁).2.2
    have _ : (μV₂ j₂).IsAddHaarMeasure := (hc₂ j₂).2.2
    have _ : (Measure.map L (μV₁ j₁)).IsAddHaarMeasure := L.isAddHaarMeasure_map (μV₁ j₁)
    have hhaar_eq : Measure.map L (μV₁ j₁) =
        (Measure.map L (μV₁ j₁)).addHaarScalarFactor (μV₂ j₂) • μV₂ j₂ :=
      Measure.isAddLeftInvariant_eq_smul _ _
    have hpre_sub : (Subtype.val ⁻¹' S₁ : Set (complexifiedSubspace (V₁ j₁))) ⊆
        L ⁻¹' (Subtype.val ⁻¹' S₂) := by
      rintro z ⟨p, ⟨hpE, hpW⟩, hpz⟩
      change (L z : PeriodSpace d) ∈ S₂
      have hLz : (L z : PeriodSpace d) =
          (glIntVecEquiv γ (z : PeriodSpace d).1, glIntVecEquiv γ (z : PeriodSpace d).2) := rfl
      rw [hLz, ← hpz, (hW₀eq p (hWsubW₀ hpW)).symm]
      exact ⟨p, ⟨hpE, hpW⟩, rfl⟩
    rw [Measure.map_apply continuous_subtype_val.measurable hS₁_meas]
    have hpreS₂_meas :
        MeasurableSet (Subtype.val ⁻¹' S₂ : Set (complexifiedSubspace (V₂ j₂))) :=
      continuous_subtype_val.measurable hS₂_meas
    have hzero_L : μV₁ j₁ (L ⁻¹' (Subtype.val ⁻¹' S₂)) = 0 := by
      rw [← Measure.map_apply L.continuous.measurable hpreS₂_meas, hhaar_eq, smul_apply,
        ENNReal.smul_def, smul_eq_mul,
        ← Measure.map_apply continuous_subtype_val.measurable hS₂_meas, hS₂_zero j₂, mul_zero]
    exact measure_mono_null hpre_sub hzero_L
  · rw [Measure.map_apply continuous_subtype_val.measurable hS₁_meas]
    have hemp : (Subtype.val ⁻¹' S₁ : Set (complexifiedSubspace (V₁ j₁))) = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, ⟨_, hpW⟩, hpz⟩
      apply hne
      refine ⟨e₂ p, ⟨p, hpW, rfl⟩, ?_⟩
      rw [hW₀eq p (hWsubW₀ hpW), hV₁'eq j₁]
      exact (glIntVecEquiv_complexified γ (V₁ j₁) (e₁ p)).mpr (hpz ▸ z.2)
    rw [hemp, measure_empty]

end
end AffineMeasureSubspaces

section AffineMeasureEquivalence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
  {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]

/-- Any proper affine invariant submanifold
$N \subsetneq \overline{\mathrm{SL}_2(\mathbb{R}) \cdot x}$ has measure zero for every affine
invariant probability measure $\nu$ supported on $\overline{\mathrm{SL}_2(\mathbb{R}) \cdot x}$. -/
theorem measure_eq_zero_of_isAffineInvariantSubmanifold_ssubset_orbitClosure
    {x : unitAreaLocus A} {N : Set (unitAreaLocus A)} {ν : Measure (unitAreaLocus A)}
    (hN : IsAffineInvariantSubmanifold d A N)
    (hν : IsAffineInvariantMeasure d A ν)
    (hsupp : let _ := unitAreaSpecialLinearAct A hpm.area_sl2_invariant
      ν.support = closure (MulAction.orbit SL(2, ℝ) x))
    (hssub : N ⊂ ν.support) :
    ν N = 0 := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rcases hN with ⟨hN_ne, hN_closed, hN_inv, mN, _, _, hN_charts⟩
  obtain ⟨_, _, _, _, mν, hmν1, _, hν_charts⟩ := (isAffineInvariantMeasure_iff (d := d)).mp hν
  let CN : Set X := radialConeMap A '' (Set.univ ×ˢ N)
  let CM : Set X := radialConeMap A '' (Set.univ ×ˢ ν.support)
  have hCN_sub_CM : CN ⊆ CM := Set.image_mono (Set.prod_mono_right hssub.subset)
  have hmN_lt : mN < mν :=
    finrank_lt_of_isAffineInvariantSubmanifold_ssubset hN_ne hN_closed hN_inv hN_charts hν_charts
      hsupp hssub
  have hloc_null : ∀ q ∈ CN, ∃ W : Set X, IsOpen W ∧ q ∈ W ∧
      homogeneousConeMeasure A mν ν (W ∩ CN) = 0 := by
    intro q hqCN
    have hqCM : q ∈ CM := hCN_sub_CM hqCN
    obtain ⟨e₁, he₁, hqe₁, k₁, V₁, U₁, _, hV₁dim, hU₁open, hqU₁, hU₁sub, hEq₁⟩ := hN_charts q hqCN
    obtain ⟨e₂, he₂, hqe₂, k₂, V₂, U₂, c₂, μV₂, _, hV₂dim, hU₂open, hqU₂, hU₂sub, hc₂, hEq₂,
      hmeas₂⟩ := hν_charts q hqCM
    obtain ⟨_, W, _, V₁', _, hWopen, hqW, _, hWsubU₂, _, _, _, _, _, _, hV₁'dim, hEqW₁, _⟩ :=
      exists_transition_chart_transport hpm he₁ he₂ hqe₁ hqe₂ hU₁open hU₂open hqU₁ hqU₂
        hU₁sub hU₂sub hV₁dim hEq₁ hEq₂
    let F : Set (PeriodSpace d) :=
      ⋃ j : Fin k₁, (complexifiedSubspace (V₁' j) : Set (PeriodSpace d))
    have hF_meas : MeasurableSet F :=
      MeasurableSet.iUnion fun j ↦
        (Submodule.isClosed_of_finiteDimensional (complexifiedSubspace (V₁' j))).measurableSet
    have hsub_pre : W ∩ CN ⊆ e₂ ⁻¹' F ∩ U₂ := by
      intro p ⟨hpW, hpCN⟩
      have hep : e₂ p ∈ e₂ '' (W ∩ CN) := ⟨p, ⟨hpW, hpCN⟩, rfl⟩
      rw [hEqW₁] at hep
      exact ⟨hep.2, hWsubU₂ hpW⟩
    have he₂_aem : AEMeasurable e₂ ((homogeneousConeMeasure A mν ν).restrict U₂) :=
      (e₂.continuousOn.mono hU₂sub).aemeasurable hU₂open.measurableSet
    have hzero_F : Measure.map e₂ ((homogeneousConeMeasure A mν ν).restrict U₂) F = 0 := by
      rw [hmeas₂, sum_apply]
      refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hF_meas]
      have hterm0 : (Measure.map Subtype.val (μV₂ j₂)) F = 0 := by
        rw [Measure.map_apply continuous_subtype_val.measurable hF_meas]
        have hpreF : (Subtype.val ⁻¹' F : Set (complexifiedSubspace (V₂ j₂))) =
            ⋃ j₁ : Fin k₁,
              ((complexifiedSubspace (V₁' j₁)).comap (complexifiedSubspace (V₂ j₂)).subtype :
                Set (complexifiedSubspace (V₂ j₂))) := by
          ext z; simp [F]
        rw [hpreF]
        have _ : (μV₂ j₂).IsAddHaarMeasure := (hc₂ j₂).2.2
        refine measure_iUnion_null fun j₁ ↦ Measure.addHaar_submodule (μV₂ j₂) _ ?_
        intro htop
        have hle : V₂ j₂ ≤ V₁' j₁ := fun v hv ↦ by
          have hmem : (⟨(v, 0), hv, (V₂ j₂).zero_mem⟩ : complexifiedSubspace (V₂ j₂)) ∈
              (complexifiedSubspace (V₁' j₁)).comap (complexifiedSubspace (V₂ j₂)).subtype := by
            rw [htop]; trivial
          exact hmem.1
        have hfin : mν ≤ mN := by
          rw [← hV₂dim j₂, ← hV₁'dim j₁]; exact Submodule.finrank_mono hle
        omega
      rw [measure_mono_null Set.inter_subset_left hterm0, mul_zero]
    refine ⟨W, hWopen, hqW, ?_⟩
    rw [Measure.map_apply_of_aemeasurable he₂_aem hF_meas,
      Measure.restrict_apply' hU₂open.measurableSet] at hzero_F
    exact measure_mono_null hsub_pre hzero_F
  choose W hWopen hqW hWnull using hloc_null
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : CN ↦ W q.1 q.2) (fun q ↦ hWopen q.1 q.2)
  have hCN_sub_cov : CN ⊆ ⋃ q ∈ T, W q.1 q.2 ∩ CN := by
    intro p hp
    have hmem : p ∈ ⋃ q : CN, W q.1 q.2 := mem_iUnion.mpr ⟨⟨p, hp⟩, hqW p hp⟩
    rw [← hT_eq] at hmem
    rcases mem_iUnion₂.mp hmem with ⟨q, hqT, hpWq⟩
    exact mem_iUnion₂.mpr ⟨q, hqT, hpWq, hp⟩
  have hCN_null : homogeneousConeMeasure A mν ν CN = 0 :=
    measure_mono_null hCN_sub_cov ((measure_biUnion_null_iff hT_cnt).mpr fun q _ ↦ hWnull q.1 q.2)
  have htrunc_sub : truncatedCone A 1 N ⊆ CN := by
    rintro p ⟨r, _, y, hyN, rfl⟩; exact ⟨(r, y), ⟨trivial, hyN⟩, rfl⟩
  rw [← homogeneousConeMeasure_truncatedCone_one A hmν1 ν N]
  exact measure_mono_null htrunc_sub hCN_null

private lemma homogeneousConeMeasure_ac_of_support_eq {ν₁ ν₂ : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure ν₁] {m₁ : ℕ} (hm₁1 : 1 ≤ m₁) (hsupp : ν₁.support = ν₂.support)
    (hcharts₁ : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν₁.support),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m₁) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν₁.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A m₁ ν₁).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (hcharts₂ : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ ν₂.support),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = m₁) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν₂.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A m₁ ν₂).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) :
    homogeneousConeMeasure A m₁ ν₁ ≪ homogeneousConeMeasure A m₁ ν₂ := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  let C : Set X := radialConeMap A '' (Set.univ ×ˢ ν₁.support)
  refine Measure.AbsolutelyContinuous.mk fun E hE_meas hE2 ↦ ?_
  have hcompl_null : homogeneousConeMeasure A m₁ ν₁ Cᶜ = 0 := by
    change homogeneousConeMeasure A m₁ ν₁ (radialConeMap A '' (Set.univ ×ˢ ν₁.support))ᶜ = 0
    rw [← support_homogeneousConeMeasure A hm₁1 ν₁]
    exact Measure.measure_compl_support
  have hloc : ∀ q ∈ C, ∃ W : Set X, IsOpen W ∧ q ∈ W ∧
      homogeneousConeMeasure A m₁ ν₁ (E ∩ W) = 0 :=
    fun q hqC ↦ homogeneousConeMeasure_inter_open_eq_zero_at hsupp hcharts₁ hcharts₂ hE_meas hE2 hqC
  choose W hWopen hqW hWnull using hloc
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : C ↦ W q.1 q.2) (fun q ↦ hWopen q.1 q.2)
  have hE_sub : E ⊆ Cᶜ ∪ ⋃ q ∈ T, E ∩ W q.1 q.2 := by
    intro p hpE
    by_cases hpC : p ∈ C
    · right
      have hmem : p ∈ ⋃ q : C, W q.1 q.2 := mem_iUnion.mpr ⟨⟨p, hpC⟩, hqW p hpC⟩
      rw [← hT_eq] at hmem
      rcases mem_iUnion₂.mp hmem with ⟨q, hqT, hpWq⟩
      exact mem_iUnion₂.mpr ⟨q, hqT, hpE, hpWq⟩
    · exact Or.inl hpC
  refine measure_mono_null hE_sub (measure_union_null hcompl_null ?_)
  exact (measure_biUnion_null_iff hT_cnt).mpr fun q _ ↦ hWnull q.1 q.2

/-- Any two affine invariant probability measures on a second-countable integral period manifold
with the same topological support are mutually absolutely continuous. -/
theorem absolutelyContinuous_of_isAffineInvariantMeasure_support_eq
    {ν₁ ν₂ : Measure (unitAreaLocus A)}
    (hν₁ : IsAffineInvariantMeasure d A ν₁)
    (hν₂ : IsAffineInvariantMeasure d A ν₂)
    (hsupp : ν₁.support = ν₂.support) :
    ν₁ ≪ ν₂ := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  have _ : IsProbabilityMeasure ν₁ := hν₁.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν₂ := hν₂.isProbabilityMeasure
  obtain ⟨_, _, _, _, m₁, hm₁1, _, hcharts₁⟩ := (isAffineInvariantMeasure_iff (d := d)).mp hν₁
  obtain ⟨_, _, _, _, m₂, _, _, hcharts₂⟩ := (isAffineInvariantMeasure_iff (d := d)).mp hν₂
  have hm_eq : m₁ = m₂ :=
    finrank_eq_of_isAffineInvariantMeasure_support_eq hν₁ hsupp hcharts₁ hcharts₂
  subst hm_eq
  have hcone_ac : homogeneousConeMeasure A m₁ ν₁ ≪ homogeneousConeMeasure A m₁ ν₂ :=
    homogeneousConeMeasure_ac_of_support_eq hm₁1 hsupp hcharts₁ hcharts₂
  refine Measure.AbsolutelyContinuous.mk fun B hB_meas hB2 ↦ ?_
  rw [← homogeneousConeMeasure_truncatedCone_one A hm₁1 ν₁ B]
  refine hcone_ac ?_
  rwa [homogeneousConeMeasure_truncatedCone_one A hm₁1 ν₂ B]

end AffineMeasureEquivalence

/-! ### 3. Deduction of `eskinMirzakhaniMohammadi_uniqueCanonicalMeasure` -/

section UniqueCanonicalMeasureProof

/-- **Proof of the EMM Unique Canonical Affine Measure Theorem** from Eskin–Mirzakhani measure
classification, EMM orbit-closure rigidity, and countability of orbit closures: on any canonical
Abelian differential stratum `IsAbelianStratum g κ A`, for every `x : unitAreaLocus A`, any affine
invariant probability measure supported on `closure (MulAction.orbit SL(2, ℝ) x)` is
$\mathrm{SL}_2(\mathbb{R})$-ergodic and unique. -/
@[megatheorem_corollary]
theorem eskinMirzakhaniMohammadi_uniqueCanonicalMeasure_proof (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A]
    (hcnt : let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
        unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
      ({M : Set (unitAreaLocus A) | ∃ y : unitAreaLocus A,
        M = closure (MulAction.orbit SL(2, ℝ) y)}).Countable)
    (x : unitAreaLocus A) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    (∃! ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
        ν.support = closure (MulAction.orbit SL(2, ℝ) x)) ∧
    ∀ ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν →
      ν.support = closure (MulAction.orbit SL(2, ℝ) x) →
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have _ : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : PolishSpace (unitAreaLocus A) :=
    TopologicalSpace.polishSpace_of_locallyCompact_secondCountable (unitAreaLocus A)
  let M : Set (unitAreaLocus A) := closure (MulAction.orbit SL(2, ℝ) x)
  have herg_of : ∀ ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν →
      ν.support = M → ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν := by
    intro ν hν hνsupp
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have _ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.smulInvariantMeasure_sl2
    have _ : SMulInvariantMeasure upperParabolicSubgroup (unitAreaLocus A) ν :=
      ⟨fun p s hs ↦ SMulInvariantMeasure.measure_preimage_smul (p : SL(2, ℝ)) hs⟩
    let Proper : Set (Set (unitAreaLocus A)) :=
      {N | (∃ y : unitAreaLocus A, N = closure (MulAction.orbit SL(2, ℝ) y)) ∧ N ⊂ M}
    have hProper_cnt : Proper.Countable := hcnt.mono fun _ h ↦ h.1
    let S : Set (unitAreaLocus A) := ⋃ N ∈ Proper, N
    have hS_meas : MeasurableSet S := MeasurableSet.biUnion hProper_cnt fun N hN ↦ by
      rcases hN.1 with ⟨_, rfl⟩; exact isClosed_closure.measurableSet
    have hS_null : ν S = 0 := by
      refine (measure_biUnion_null_iff hProper_cnt).mpr fun N ⟨hNorb, hNssub⟩ ↦ ?_
      rcases hNorb with ⟨y, rfl⟩
      exact measure_eq_zero_of_isAffineInvariantSubmanifold_ssubset_orbitClosure
        (eskinMirzakhaniMohammadi_orbitClosure g κ A y).2.1 hν hνsupp (hνsupp.symm ▸ hNssub)
    have hMc_null : ν Mᶜ = 0 := by rw [← hνsupp]; exact Measure.measure_compl_support
    have hae_Mc : ∀ᵐ y ∂ν, (parabolicErgodicKernel ν y) Mᶜ = 0 := by
      have hbind := congrArg (fun μ : Measure (unitAreaLocus A) ↦ μ Mᶜ)
        (bind_parabolicErgodicKernel_eq ν)
      rw [Measure.bind_apply isClosed_closure.measurableSet.compl
        (parabolicErgodicKernel ν).aemeasurable, hMc_null] at hbind
      exact (lintegral_eq_zero_iff
        (ProbabilityTheory.Kernel.measurable_coe _ isClosed_closure.measurableSet.compl)).mp hbind
    have hae_S : ∀ᵐ y ∂ν, (parabolicErgodicKernel ν y) S = 0 := by
      have hbind := congrArg (fun μ : Measure (unitAreaLocus A) ↦ μ S)
        (bind_parabolicErgodicKernel_eq ν)
      rw [Measure.bind_apply hS_meas (parabolicErgodicKernel ν).aemeasurable, hS_null] at hbind
      exact (lintegral_eq_zero_iff (ProbabilityTheory.Kernel.measurable_coe _ hS_meas)).mp hbind
    have hae_good : ∀ᵐ y ∂ν, IsProbabilityMeasure (parabolicErgodicKernel ν y) ∧
        ErgodicSMul upperParabolicSubgroup (unitAreaLocus A) (parabolicErgodicKernel ν y) ∧
        (parabolicErgodicKernel ν y) Mᶜ = 0 ∧ (parabolicErgodicKernel ν y) S = 0 :=
      (ae_isProbabilityMeasure_parabolicErgodicKernel ν).and
        ((ae_ergodicSMul_parabolicErgodicKernel ν).and (hae_Mc.and hae_S))
    obtain ⟨y₀, hprob₀, hPerg₀, hMc₀, hS₀⟩ := hae_good.exists
    let μ₀ : Measure (unitAreaLocus A) := parabolicErgodicKernel ν y₀
    have _ : IsProbabilityMeasure μ₀ := hprob₀
    have haff₀ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ₀ :=
      eskinMirzakhani_measureClassification g κ A μ₀ hPerg₀
    have hsub₀ : μ₀.support ⊆ M := Measure.support_subset_of_isClosed isClosed_closure hMc₀
    obtain ⟨z₀, hz₀⟩ := exists_closure_orbit_eq_support_of_ergodic hPerg₀
    have hsupp_orb : μ₀.support = closure (MulAction.orbit SL(2, ℝ) z₀) :=
      hz₀.symm.trans (eskinMirzakhaniMohammadi_orbitClosure g κ A z₀).1
    have hsupp₀ : μ₀.support = M := by
      by_contra hne
      have hmemP : μ₀.support ∈ Proper := ⟨⟨z₀, hsupp_orb⟩, ssubset_iff_subset_ne.mpr ⟨hsub₀, hne⟩⟩
      have hsubS : μ₀.support ⊆ S := Set.subset_biUnion_of_mem (u := id) hmemP
      have h0 : μ₀ μ₀.support = 0 := measure_mono_null hsubS hS₀
      have h1 : μ₀ μ₀.support = 1 := by
        have hadd := measure_add_measure_compl (μ := μ₀) (s := μ₀.support)
          Measure.isClosed_support.measurableSet
        rw [Measure.measure_compl_support, add_zero, measure_univ] at hadd; exact hadd
      exact zero_ne_one (h0.symm.trans h1)
    have hSLerg₀ : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀ :=
      let _ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ₀ := haff₀.smulInvariantMeasure_sl2
      ⟨fun hs hinv ↦ hPerg₀.aeconst_of_forall_preimage_smul_ae_eq hs fun p ↦ hinv p.1⟩
    have hac : ν ≪ μ₀ :=
      absolutelyContinuous_of_isAffineInvariantMeasure_support_eq hν haff₀
        (hνsupp.trans hsupp₀.symm)
    have hνeq : ν = μ₀ := eq_of_smulInvariant_of_ergodic_of_ac hSLerg₀ hac
    rwa [hνeq]
  refine ⟨?_, herg_of⟩
  obtain ⟨ν₀, hν₀aff, hν₀supp⟩ := (eskinMirzakhaniMohammadi_orbitClosure g κ A x).2.2
  refine ⟨ν₀, ⟨hν₀aff, hν₀supp⟩, fun ν ⟨hνaff, hνsupp⟩ ↦ ?_⟩
  have _ : IsProbabilityMeasure ν₀ := hν₀aff.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν := hνaff.isProbabilityMeasure
  have _ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hνaff.smulInvariantMeasure_sl2
  have hSLerg₀ : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν₀ := herg_of ν₀ hν₀aff hν₀supp
  have hac : ν ≪ ν₀ :=
    absolutelyContinuous_of_isAffineInvariantMeasure_support_eq hνaff hν₀aff
      (hνsupp.trans hν₀supp.symm)
  exact eq_of_smulInvariant_of_ergodic_of_ac hSLerg₀ hac

end UniqueCanonicalMeasureProof

end Dynamics
end
