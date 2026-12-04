module

public import PaperLib.RepresentationTheory.BanachPropertyT.SLRealRigidity

import PaperLib.RepresentationTheory.BanachPropertyT.SLWordLength
import PaperLib.RepresentationTheory.BanachPropertyT.SiegelLogMoments
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.MeasureTheory.Function.Lp.RightTranslation
import TauCeti.NumberTheory.Modular.Relations
/-!
# 2-Integrability of `SL(n, ℤ)` in `SL(n, ℝ)` (`3 ≤ n`) and Failure for `SL(2, ℤ)`

This module establishes unconditional 2-integrability of the arithmetic lattice
`Dynamics.specialLinearIntSubgroup n ≤ Matrix.SpecialLinearGroup (Fin n) ℝ` for all `n ≥ 3`,
together with the sharp `n = 2` counterexample on `EuclideanSpace ℝ (Fin 3)`:

1. **Siegel Borel fundamental domain**: every `SL(n, ℝ)` (`n ≥ 1`) admits a measurable strict
   `Dynamics.specialLinearIntSubgroup n`-fundamental domain `Ω ⊆ Dynamics.siegelLeftSet n`.
2. **All log-moments on Siegel sets**: iterated Fubini / Gram--Schmidt box estimates show that
   `(1 + Real.log (2 + ∑ i j, |g i j|)) ^ p` is integrable over `Dynamics.siegelLeftSet n` for
   every `p : ℕ` and every left Haar measure on `SL(n, ℝ)`.
3. **Unconditional 2-integrability & `(F_E)` descent (`3 ≤ n`)**: combining log-moment
   integrability with `BanachPropertyT.norm_cocycle_slInt_le` yields
   `IsTwoIntegrableLattice.{u, 0}` for `Dynamics.specialLinearIntSubgroup n` (and the range of
   `Int.castRingHom ℝ`) with respect to any left Haar measure and any Siegel-contained Borel
   fundamental domain `Ω`, hence descent of Banach property `(F)` from `SL(n, ℝ)` to `SL(n, ℤ)`.
4. **Sharp `n = 2` witness**: via the free-product ping-pong `PSL(2, ℤ) ≅ ℤ/2ℤ * ℤ/3ℤ`, `SL(2, ℤ)`
   admits an unbounded affine isometric action on `EuclideanSpace ℝ (Fin 3)`, violating
   `HasBanachPropertyF (Matrix.SpecialLinearGroup (Fin 2) ℤ) (EuclideanSpace ℝ (Fin 3))`.

## Main declarations

- `BanachPropertyT.exists_borel_fundamentalDomain_subset_siegelLeftSet`
- `BanachPropertyT.isTwoIntegrableLattice_specialLinearIntSubgroup`
- `BanachPropertyT.exists_isTwoIntegrableLattice_specialLinearIntSubgroup`
- `BanachPropertyT.exists_isTwoIntegrableLattice_range_intCast`
- `BanachPropertyT.hasBanachPropertyF_slInt_of_slReal`
- `BanachPropertyT.exists_isTwoIntegrableLattice_sl3Int`
- `BanachPropertyT.not_hasBanachPropertyF_sl2Int_euclidean3`
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups Pointwise RealInnerProductSpace

namespace BanachPropertyT

universe u

section SiegelFundamentalDomain

private lemma locallyCompactSpace_slReal (n : ℕ) :
    LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := Pi.locallyCompactSpace_of_finite
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma secondCountableTopology_slReal (n : ℕ) :
    SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology

/-- For every `n ≥ 1`, `SL(n, ℝ)` admits a Borel strict
`Dynamics.specialLinearIntSubgroup n`-fundamental domain contained in `Dynamics.siegelLeftSet n`. -/
theorem exists_borel_fundamentalDomain_subset_siegelLeftSet {n : ℕ} (hn : 1 ≤ n) :
    ∃ Ω ⊆ Dynamics.siegelLeftSet n, MeasurableSet Ω ∧
      ∀ x : Matrix.SpecialLinearGroup (Fin n) ℝ,
        ∃! γ : Dynamics.specialLinearIntSubgroup n, γ • x ∈ Ω := by
  have : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    secondCountableTopology_slReal n
  have : DiscreteTopology (Dynamics.specialLinearIntSubgroup n) :=
    Dynamics.discreteTopology_specialLinearIntSubgroup n
  have : Countable (Dynamics.specialLinearIntSubgroup n) :=
    (Dynamics.specialLinearIntSubgroup n).countable_of_discreteTopology
  obtain ⟨F, hF_meas, hF_uniq, -, -, -⟩ :=
    (Dynamics.specialLinearIntSubgroup n).exists_borel_fundamentalDomain_of_discreteTopology
  obtain ⟨e, he⟩ := (Set.countable_univ :
    (Set.univ : Set (Dynamics.specialLinearIntSubgroup n)).Countable).exists_eq_range ⟨1, trivial⟩
  have he_surj : Surjective e := fun γ ↦ by
    have : γ ∈ Set.range e := by rw [← he]; exact Set.mem_univ γ
    exact this
  let S : ℕ → Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := fun k ↦
    F ∩ (fun ω : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ (e k : SL(n, ℝ)) * ω) ⁻¹'
      Dynamics.siegelLeftSet n
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    hF_meas.inter ((continuous_const_mul (e k : SL(n, ℝ))).measurable
      (Dynamics.isOpen_siegelLeftSet n).measurableSet)
  let D : ℕ → Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := disjointed S
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hS_meas
  let Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := ⋃ k : ℕ, (e k : SL(n, ℝ)) • D k
  have hΩ_sub : Ω ⊆ Dynamics.siegelLeftSet n := by
    rintro _ ⟨_, ⟨k, rfl⟩, ω, hω, rfl⟩
    exact (disjointed_subset S k hω).2
  have hΩ_meas : MeasurableSet Ω := MeasurableSet.iUnion fun k ↦ by
    have heq : (e k : SL(n, ℝ)) • D k =
        (fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ ((e k : SL(n, ℝ))⁻¹ * x)) ⁻¹' D k := by
      ext x; simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    rw [heq]
    exact (continuous_const_mul _).measurable (hD_meas k)
  refine ⟨Ω, hΩ_sub, hΩ_meas, fun x ↦ ?_⟩
  obtain ⟨γ₀, hγ₀F, -⟩ := hF_uniq x
  obtain ⟨δ, hδ_mem, hδ_siegel⟩ := Dynamics.exists_slInt_mul_mem_siegelLeftSet hn (γ₀ • x)
  obtain ⟨k₀, hk₀⟩ := he_surj ⟨δ, hδ_mem⟩
  have hmem_S : γ₀ • x ∈ S k₀ := ⟨hγ₀F, by simpa [hk₀] using hδ_siegel⟩
  have hmem_iUnion : γ₀ • x ∈ ⋃ k, D k := by
    rw [iUnion_disjointed]; exact Set.mem_iUnion.mpr ⟨k₀, hmem_S⟩
  obtain ⟨k, hk_mem⟩ := Set.mem_iUnion.mp hmem_iUnion
  refine ⟨e k * γ₀, Set.mem_iUnion.mpr ⟨k, γ₀ • x, hk_mem, by
    rw [Subgroup.smul_def, Subgroup.smul_def, smul_eq_mul, smul_eq_mul, Subgroup.coe_mul,
      mul_assoc]; rfl⟩, fun γ₁ hγ₁ ↦ ?_⟩
  obtain ⟨k₁, hγ₁D⟩ := Set.mem_iUnion.mp hγ₁
  rcases hγ₁D with ⟨ω₁, hω₁D, hω₁_eq⟩
  have hω₁F : ω₁ ∈ F := (disjointed_subset S k₁ hω₁D).1
  have hω₁_smul : ((e k₁)⁻¹ * γ₁) • x = ω₁ := by
    rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    change (e k₁ : SL(n, ℝ))⁻¹ * (γ₁ • x) = ω₁
    rw [← hω₁_eq]; simp
  have huniq : (e k₁)⁻¹ * γ₁ = γ₀ := (hF_uniq x).unique (hω₁_smul ▸ hω₁F) hγ₀F
  have hsame : γ₀ • x ∈ D k₁ := huniq ▸ (hω₁_smul ▸ hω₁D)
  have hk_eq : k₁ = k :=
    (disjoint_disjointed S).eq (Set.not_disjoint_iff.mpr ⟨γ₀ • x, hsame, hk_mem⟩)
  subst hk_eq
  calc γ₁ = e k₁ * ((e k₁)⁻¹ * γ₁) := by group
    _ = e k₁ * γ₀ := by rw [huniq]

end SiegelFundamentalDomain

section TwoIntegrability

private lemma measurableSet_fundDomainCocycle_preimage_sl {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} {Ω : Set G}
    (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g : G) (γ : Γ) :
    MeasurableSet {x : G | fundDomainCocycle hΩ g x = γ} := by
  rw [show {x : G | fundDomainCocycle hΩ g x = γ} = (fun x : G ↦ (γ⁻¹ : G) * (x * g)) ⁻¹' Ω by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, fundDomainCocycle_def]
    exact ⟨fun h ↦ by
      have hch : (hΩ (x * g)).choose = γ⁻¹ := by rw [← h, inv_inv]
      have hmem := fundDomainProj_mem hΩ (x * g)
      rwa [fundDomainProj_def, hch, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv] at hmem,
      fun hx ↦ by rw [((hΩ (x * g)).choose_spec.2 γ⁻¹
        (by simpa [Subgroup.smul_def, smul_eq_mul] using hx)).symm, inv_inv]⟩]
  exact ((continuous_mul_const g).const_mul (γ⁻¹ : G)).measurable hΩ_meas

private lemma measurable_fundDomainProj_sl {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [Countable Γ]
    {Ω : Set G} (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω) (g : G) :
    Measurable (fun x : G ↦ fundDomainProj hΩ (x * g)) := by
  intro U hU
  rw [show (fun x : G ↦ fundDomainProj hΩ (x * g)) ⁻¹' U = ⋃ γ : Γ,
      {x : G | fundDomainCocycle hΩ g x = γ} ∩ ((fun x : G ↦ (γ⁻¹ : G) * (x * g)) ⁻¹' U) by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨fundDomainCocycle hΩ g x, rfl, by
      simpa [fundDomainProj_def, fundDomainCocycle_def, Subgroup.smul_def, smul_eq_mul] using hx⟩,
      fun ⟨γ, hγ, hx⟩ ↦ by
      have hch : (hΩ (x * g)).choose = γ⁻¹ := by rw [← hγ, fundDomainCocycle_def, inv_inv]
      rwa [fundDomainProj_def, hch, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_inv]⟩]
  exact MeasurableSet.iUnion fun γ ↦
    (measurableSet_fundDomainCocycle_preimage_sl hΩ_meas hΩ g γ).inter
    (((continuous_mul_const g).const_mul (γ⁻¹ : G)).measurable hU)

private lemma measurePreserving_fundDomainProj_mul_sl {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {Ω : Set G}
    (hΩ_meas : MeasurableSet Ω) (hΩ : ∀ x : G, ∃! γ : Γ, γ • x ∈ Ω)
    (hF_dom : IsFundamentalDomain Γ Ω μ) (g : G) :
    MeasurePreserving (fun x : G ↦ fundDomainProj hΩ (x * g)) (μ.restrict Ω) (μ.restrict Ω) := by
  have : MeasurableConstSMul Γ G := ⟨fun γ ↦ (continuous_const_mul (γ : G)).measurable⟩
  have : SMulInvariantMeasure Γ G μ := ⟨fun γ s _ ↦ measure_preimage_mul μ (γ : G) s⟩
  refine ⟨measurable_fundDomainProj_sl hΩ_meas hΩ g, ?_⟩; ext A hA
  rw [Measure.map_apply (measurable_fundDomainProj_sl hΩ_meas hΩ g) hA,
    Measure.restrict_apply ((measurable_fundDomainProj_sl hΩ_meas hΩ g) hA),
    Measure.restrict_apply hA]
  let B : Set G := A ∩ Ω
  have hpre_eq : (fun x : G ↦ fundDomainProj hΩ (x * g)) ⁻¹' A ∩ Ω =
      ⋃ γ : Γ, (γ • ((fun x : G ↦ x * g) ⁻¹' B)) ∩ Ω := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
      Set.mem_smul_set_iff_inv_smul_mem]
    refine ⟨fun ⟨hωA, hωΩ⟩ ↦ ?_, fun ⟨γ, hγB, hωΩ⟩ ↦ ?_⟩
    · have hproj_eq : fundDomainProj hΩ (ω * g) = (fundDomainCocycle hΩ g ω)⁻¹ • ω * g := by
        simp [fundDomainProj_def, fundDomainCocycle_def, Subgroup.smul_def, smul_eq_mul, mul_assoc]
      exact ⟨fundDomainCocycle hΩ g ω,
        ⟨by rw [← hproj_eq]; exact hωA,
         by rw [← hproj_eq]; exact fundDomainProj_mem hΩ (ω * g)⟩, hωΩ⟩
    · have hγB' : γ⁻¹ • (ω * g) ∈ A ∩ Ω := by
        simpa [B, Subgroup.smul_def, smul_eq_mul, mul_assoc] using hγB
      have huniq : (hΩ (ω * g)).choose = γ⁻¹ :=
        ((hΩ (ω * g)).choose_spec.2 γ⁻¹ hγB'.2).symm
      have hproj_eq : fundDomainProj hΩ (ω * g) = γ⁻¹ • (ω * g) := by
        rw [fundDomainProj_def, huniq]
      exact ⟨hproj_eq ▸ hγB'.1, hωΩ⟩
  have hBg_meas : MeasurableSet ((fun x : G ↦ x * g) ⁻¹' B) :=
    (continuous_mul_const g).measurable (hA.inter hΩ_meas)
  have hdisj : Pairwise (Disjoint on fun γ : Γ ↦ (γ • ((fun x : G ↦ x * g) ⁻¹' B)) ∩ Ω) := by
    intro γ₁ γ₂ hne; rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨h₁, _⟩ ⟨h₂, _⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage] at h₁ h₂
    exact hne (inv_injective ((hΩ (ω * g)).unique
      (by simpa [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h₁.2)
      (by simpa [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h₂.2)))
  rw [hpre_eq, measure_iUnion hdisj fun γ ↦ (hBg_meas.const_smul γ).inter hΩ_meas,
    ← hF_dom.measure_eq_tsum ((fun x : G ↦ x * g) ⁻¹' B), measure_preimage_mul_right μ g B]

private lemma tendsto_measure_sdiff_mul_inv_sl {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {Ω : Set G}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : μ Ω < ⊤) :
    Tendsto (fun g : G ↦ μ (Ω \ ((fun x : G ↦ x * g) ⁻¹' Ω))) (𝓝 1) (𝓝 0) := by
  let ind : G → ℝ := Ω.indicator (fun _ ↦ (1 : ℝ))
  have hmem := memLp_indicator_const (p := 1) hΩ_meas.nullMeasurableSet (1 : ℝ) (Or.inr hΩ_fin.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hmem.tendsto_eLpNorm_comp_mul_right_sub_of_regular le_rfl ENNReal.one_ne_top)
    (fun _ ↦ bot_le) fun g ↦ ?_
  have hmeas_diff : MeasurableSet (Ω \ ((fun x : G ↦ x * g) ⁻¹' Ω)) :=
    hΩ_meas.diff ((continuous_mul_const g).measurable hΩ_meas)
  calc μ (Ω \ ((fun x : G ↦ x * g) ⁻¹' Ω))
      = ∫⁻ _ in Ω \ ((fun x : G ↦ x * g) ⁻¹' Ω), (1 : ℝ≥0∞) ∂μ :=
        ((setLIntegral_const (Ω \ ((fun x : G ↦ x * g) ⁻¹' Ω)) 1).trans (one_mul _)).symm
    _ ≤ ∫⁻ x in Ω \ ((fun x : G ↦ x * g) ⁻¹' Ω), ‖ind (x * g) - ind x‖ₑ ∂μ :=
        setLIntegral_mono' hmeas_diff fun x hx ↦ by
          have hxgΩ : x * g ∉ Ω := hx.2
          simp [ind, Set.indicator_of_mem hx.1, Set.indicator_of_notMem hxgΩ]
    _ ≤ ∫⁻ x, ‖ind (x * g) - ind x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ eLpNorm (fun x ↦ ind (x * g) - ind x) 1 μ := lintegral_eNorm_le_eLpNorm_one

private lemma stronglyMeasurable_discrete_fun {G E Γ : Type*} [MeasurableSpace G]
    [Countable Γ] [Nonempty Γ] [NormedAddCommGroup E]
    (φ : Γ → E) (α : G → Γ) (hα : ∀ γ : Γ, MeasurableSet {ω : G | α ω = γ}) :
    StronglyMeasurable fun ω : G ↦ φ (α ω) := by
  classical
  have hfin : ∀ s : Finset Γ, StronglyMeasurable fun ω : G ↦ if α ω ∈ s then φ (α ω) else 0 :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using stronglyMeasurable_const
      | @insert γ t hγ ih =>
        have hpart : (fun ω : G ↦ if α ω ∈ insert γ t then φ (α ω) else 0) =
            fun ω : G ↦ {ω | α ω = γ}.indicator (fun _ ↦ φ γ) ω +
              if α ω ∈ t then φ (α ω) else 0 := funext fun ω ↦ by
          by_cases h1 : α ω = γ <;> simp [Finset.mem_insert, hγ, h1]
        rw [hpart]; exact (stronglyMeasurable_const.indicator (hα γ)).add ih
  obtain ⟨u, hu⟩ := (Set.countable_univ : (Set.univ : Set Γ).Countable).exists_eq_range
    ⟨Classical.arbitrary Γ, trivial⟩
  refine stronglyMeasurable_of_tendsto atTop
    (fun n : ℕ ↦ hfin ((Finset.range (n + 1)).image u)) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨n₀, hn₀⟩ := hu ▸ Set.mem_univ (α ω)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
  dsimp only
  exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image.mpr
    ⟨n₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hn₀⟩) h).symm

private def matL1Real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

private lemma matL1Real_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matL1Real M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma matL1Real_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matL1Real (A * B) ≤ matL1Real A * matL1Real B := by
  dsimp only [matL1Real]
  calc ∑ i : Fin n, ∑ j : Fin n, |(A * B) i j|
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |A i k| * |B k j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.mul_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ (abs_mul _ _).le)
    _ = ∑ i : Fin n, ∑ k : Fin n, |A i k| * ∑ j : Fin n, |B k j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin n, ∑ k : Fin n, |A i k| * ∑ r : Fin n, ∑ j : Fin n, |B r j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, |B r j|)
            (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ k)) (abs_nonneg _)
    _ = (∑ i : Fin n, ∑ k : Fin n, |A i k|) * ∑ r : Fin n, ∑ j : Fin n, |B r j| := by
        simp_rw [← Finset.sum_mul]

private lemma matL1Real_inv_le {n : ℕ} (ω : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    matL1Real (ω⁻¹).1 ≤ (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω.1) ^ n := by
  have hdet_le : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      |M.det| ≤ (Nat.factorial n : ℝ) * (1 + matL1Real M) ^ n := fun M ↦ by
    rw [Matrix.det_apply']
    calc |∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin n),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 + matL1Real M) ^ n := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
          calc ∏ i : Fin n, |M (σ i) i|
              ≤ ∏ _i : Fin n, (1 + matL1Real M) := by
                gcongr with i _
                exact le_add_of_nonneg_of_le zero_le_one
                  ((Finset.single_le_sum (f := fun j ↦ |M (σ i) j|)
                    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
                    (Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, |M r j|)
                      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                      (Finset.mem_univ (σ i))))
            _ = (1 + matL1Real M) ^ n := by simp
      _ = (Nat.factorial n : ℝ) * (1 + matL1Real M) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hinv_coe : (ω⁻¹).1 = Matrix.adjugate ω.1 := Matrix.SpecialLinearGroup.coe_inv ω
  have hentry : ∀ i j : Fin n, |(ω⁻¹).1 i j| ≤ (Nat.factorial n : ℝ) * (2 + matL1Real ω.1) ^ n :=
    fun i j ↦ by
      rw [hinv_coe, Matrix.adjugate_apply]
      have hL1 : matL1Real (ω.1.updateRow j (Pi.single i 1)) ≤ 1 + matL1Real ω.1 := by
        dsimp only [matL1Real]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
            (fun r ↦ ∑ c : Fin n, |ω.1 r c|) (Finset.mem_univ j)]
        have hother : ∑ r ∈ Finset.univ.erase j,
            ∑ c : Fin n, |(ω.1.updateRow j (Pi.single i 1)) r c| =
            ∑ r ∈ Finset.univ.erase j, ∑ c : Fin n, |ω.1 r c| :=
          Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun c _ ↦ by
            rw [Matrix.updateRow_ne (Finset.mem_erase.mp hr).1]
        have hjrow : ∑ c : Fin n, |(ω.1.updateRow j (Pi.single i 1)) j c| = 1 := by
          simp_rw [Matrix.updateRow_self]
          rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc])
            (fun h ↦ False.elim (h (Finset.mem_univ i)))]
          simp
        rw [hother, hjrow]
        linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) ↦ abs_nonneg (ω.1 j c)]
      exact (hdet_le _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [matL1Real_nonneg (ω.1.updateRow j (Pi.single i 1))])
          (by linarith) n) (Nat.cast_nonneg _))
  dsimp only [matL1Real]
  calc ∑ i : Fin n, ∑ j : Fin n, |(ω⁻¹).1 i j|
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((Nat.factorial n : ℝ) * (2 + matL1Real ω.1) ^ n) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω.1) ^ n := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma real_add_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h1 : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + 3 * b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have h2 : (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + 3 * b ^ 2) =
      3 * (a ^ 4 + b ^ 4) - 4 * a * b * (a ^ 2 + b ^ 2) + 2 * a ^ 2 * b ^ 2 := by ring
  have h3 : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      7 * (a ^ 4 + b ^ 4) - 4 * a * b * (a ^ 2 + b ^ 2) - 6 * a ^ 2 * b ^ 2 := by ring
  have h4 : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _
  have h5 : (a ^ 2 - b ^ 2) ^ 2 = (a ^ 4 + b ^ 4) - 2 * a ^ 2 * b ^ 2 := by ring
  linarith

private noncomputable def slLogWeight (n : ℕ) (x : Matrix.SpecialLinearGroup (Fin n) ℝ) : ℝ :=
  1 + Real.log (2 + matL1Real x.1)

private lemma one_le_slLogWeight (n : ℕ) (x : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    1 ≤ slLogWeight n x := by
  have h2 : 1 ≤ 2 + matL1Real x.1 := by linarith [matL1Real_nonneg x.1]
  dsimp only [slLogWeight]; linarith [Real.log_nonneg h2]

private noncomputable def slCocycleConst (n : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) ℝ) : ℝ :=
  1 + |Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1))| + (n : ℝ)

private lemma one_le_slCocycleConst (n : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    1 ≤ slCocycleConst n g := by
  have h1 : 0 ≤ |Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1))| :=
    abs_nonneg _
  dsimp only [slCocycleConst]; linarith

private lemma measurable_ofReal_slLogWeight_pow (n p : ℕ) :
    Measurable fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦
      ENNReal.ofReal (slLogWeight n x ^ p) := by
  have h_entry : ∀ i j : Fin n,
      Continuous fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ |x.1 i j| := fun i j ↦
    ((continuous_apply_apply i j).comp
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).abs
  have hsum : Measurable fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ matL1Real x.1 :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (h_entry i j).measurable
  change Measurable fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦
    ENNReal.ofReal ((1 + Real.log (2 + matL1Real x.1)) ^ p)
  exact ((measurable_const.add ((measurable_const.add hsum).log)).pow_const p).ennreal_ofReal

private lemma slLogWeight_fundDomainCocycle_le {n : ℕ}
    {Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)}
    (hΩ_uniq : ∀ x : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃! γ : Dynamics.specialLinearIntSubgroup n, γ • x ∈ Ω)
    (g ω : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    slLogWeight n (fundDomainCocycle hΩ_uniq g ω).1 ≤
      slCocycleConst n g * (slLogWeight n ω + slLogWeight n (fundDomainProj hΩ_uniq (ω * g))) := by
  let γ := fundDomainCocycle hΩ_uniq g ω
  let ω' := fundDomainProj hΩ_uniq (ω * g)
  have hγ_eq : (γ : Matrix.SpecialLinearGroup (Fin n) ℝ) = ω * g * ω'⁻¹ :=
    eq_mul_inv_of_mul_eq (mul_eq_fundDomainCocycle_mul_proj hΩ_uniq g ω).symm
  have hm1 := matL1Real_mul_le (ω * g).1 (ω'⁻¹).1
  have hm2 := matL1Real_mul_le ω.1 g.1
  have hinv := matL1Real_inv_le ω'
  have hmul : matL1Real γ.1.1 ≤ matL1Real ω.1 * matL1Real g.1 *
      ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω'.1) ^ n) := by
    rw [hγ_eq]
    exact hm1.trans (mul_le_mul hm2 hinv (matL1Real_nonneg _)
      (mul_nonneg (matL1Real_nonneg _) (matL1Real_nonneg _)))
  have h2ω : 1 ≤ 2 + matL1Real ω.1 := by linarith [matL1Real_nonneg ω.1]
  have h2ω' : 1 ≤ (2 + matL1Real ω'.1) ^ n := one_le_pow₀ (by linarith [matL1Real_nonneg ω'.1])
  have hω_le : matL1Real ω.1 ≤ 2 + matL1Real ω.1 := by linarith
  have hg_le : matL1Real g.1 ≤ 2 + matL1Real g.1 := by linarith
  have hterm1 : 2 ≤ 2 * (2 + matL1Real ω.1) * (2 + matL1Real ω'.1) ^ n := by nlinarith
  have hterm2 : matL1Real ω.1 * matL1Real g.1 *
        ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω'.1) ^ n) ≤
      ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1)) *
        (2 + matL1Real ω.1) * (2 + matL1Real ω'.1) ^ n := by
    have hnn : 0 ≤ (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω'.1) ^ n := by positivity
    calc matL1Real ω.1 * matL1Real g.1 *
            ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω'.1) ^ n)
        = (matL1Real ω.1 * matL1Real g.1) *
            ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω'.1) ^ n) := by ring
      _ ≤ ((2 + matL1Real ω.1) * (2 + matL1Real g.1)) *
            ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real ω'.1) ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hω_le hg_le (matL1Real_nonneg _) (by linarith)) hnn
      _ = _ := by ring
  have hL1_γ : 2 + matL1Real γ.1.1 ≤
      (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1)) *
        (2 + matL1Real ω.1) * (2 + matL1Real ω'.1) ^ n := by linarith
  have ha_pos : 0 < 2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1) := by
    have := matL1Real_nonneg g.1; positivity
  have hb_pos : 0 < 2 + matL1Real ω.1 := by linarith [matL1Real_nonneg ω.1]
  have hc_pos : 0 < 2 + matL1Real ω'.1 := by linarith [matL1Real_nonneg ω'.1]
  have hlog1 : Real.log (2 + matL1Real γ.1.1) ≤
      Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1)) +
        Real.log (2 + matL1Real ω.1) + (n : ℝ) * Real.log (2 + matL1Real ω'.1) := by
    calc Real.log (2 + matL1Real γ.1.1)
        ≤ Real.log ((2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1)) *
            (2 + matL1Real ω.1) * (2 + matL1Real ω'.1) ^ n) :=
          Real.log_le_log (by linarith [matL1Real_nonneg γ.1.1]) hL1_γ
      _ = Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1)) +
            Real.log (2 + matL1Real ω.1) + (n : ℝ) * Real.log (2 + matL1Real ω'.1) := by
          rw [Real.log_mul (mul_pos ha_pos hb_pos).ne' (pow_pos hc_pos n).ne',
            Real.log_mul ha_pos.ne' hb_pos.ne', Real.log_pow]
  have hlogω_nn : 0 ≤ Real.log (2 + matL1Real ω.1) :=
    Real.log_nonneg (by linarith [matL1Real_nonneg ω.1])
  have hlogω'_nn : 0 ≤ Real.log (2 + matL1Real ω'.1) :=
    Real.log_nonneg (by linarith [matL1Real_nonneg ω'.1])
  have hKg_prod : 1 + |Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real g.1))| +
        Real.log (2 + matL1Real ω.1) + (n : ℝ) * Real.log (2 + matL1Real ω'.1) ≤
      slCocycleConst n g * (slLogWeight n ω + slLogWeight n ω') := by
    have hK1 := one_le_slCocycleConst n g
    have hL1 := one_le_slLogWeight n ω
    have hL2 := one_le_slLogWeight n ω'
    dsimp only [slCocycleConst, slLogWeight] at hK1 ⊢
    nlinarith [abs_nonneg (Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) *
      (2 + matL1Real g.1)))]
  have hle_abs := le_abs_self (Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) *
    (2 + matL1Real g.1)))
  change 1 + Real.log (2 + matL1Real γ.1.1) ≤
    slCocycleConst n g * (slLogWeight n ω + slLogWeight n ω')
  linarith

private lemma norm_cocycle_sl_le {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Dynamics.specialLinearIntSubgroup n →* (E ≃ᵃⁱ[ℝ] E))
    {A : ℝ} (hA_nn : 0 ≤ A)
    (hA_bd : ∀ γ : Dynamics.specialLinearIntSubgroup n,
      ‖AffineIsometryEquiv.cocycle ρ γ‖ ≤ A * (1 + Real.log (2 + matL1Real γ.1.1)) ^ 5)
    {Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)}
    (hΩ_uniq : ∀ x : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃! γ : Dynamics.specialLinearIntSubgroup n, γ • x ∈ Ω)
    (g ω : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)‖ ≤
      A * slCocycleConst n g ^ 5 * 2 ^ 5 *
        (slLogWeight n ω ^ 5 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5) := by
  let γ := fundDomainCocycle hΩ_uniq g ω
  let ω' := fundDomainProj hΩ_uniq (ω * g)
  have hL1 := one_le_slLogWeight n ω
  have hL2 := one_le_slLogWeight n ω'
  have h5 : (slLogWeight n ω + slLogWeight n ω') ^ 5 ≤
      2 ^ 5 * (slLogWeight n ω ^ 5 + slLogWeight n ω' ^ 5) := by
    have hmax : slLogWeight n ω + slLogWeight n ω' ≤
        2 * max (slLogWeight n ω) (slLogWeight n ω') := by
      linarith [le_max_left (slLogWeight n ω) (slLogWeight n ω'),
        le_max_right (slLogWeight n ω) (slLogWeight n ω')]
    have hmax5 : (max (slLogWeight n ω) (slLogWeight n ω')) ^ 5 ≤
        slLogWeight n ω ^ 5 + slLogWeight n ω' ^ 5 := by
      rcases le_total (slLogWeight n ω) (slLogWeight n ω') with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (zero_le_one.trans hL1) 5]
      · rw [max_eq_left h]; linarith [pow_nonneg (zero_le_one.trans hL2) 5]
    calc (slLogWeight n ω + slLogWeight n ω') ^ 5
        ≤ (2 * max (slLogWeight n ω) (slLogWeight n ω')) ^ 5 :=
          pow_le_pow_left₀ (by linarith) hmax 5
      _ = 2 ^ 5 * (max (slLogWeight n ω) (slLogWeight n ω')) ^ 5 := mul_pow _ _ _
      _ ≤ 2 ^ 5 * (slLogWeight n ω ^ 5 + slLogWeight n ω' ^ 5) :=
          mul_le_mul_of_nonneg_left hmax5 (by positivity)
  have hlogγ_nn : 0 ≤ slLogWeight n γ.1 := zero_le_one.trans (one_le_slLogWeight n γ.1)
  have hK_nn : 0 ≤ slCocycleConst n g := zero_le_one.trans (one_le_slCocycleConst n g)
  calc ‖AffineIsometryEquiv.cocycle ρ γ‖
      ≤ A * (slLogWeight n γ.1) ^ 5 := hA_bd γ
    _ ≤ A * (slCocycleConst n g * (slLogWeight n ω + slLogWeight n ω')) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogγ_nn
          (slLogWeight_fundDomainCocycle_le hΩ_uniq g ω) 5) hA_nn
    _ = A * slCocycleConst n g ^ 5 * (slLogWeight n ω + slLogWeight n ω') ^ 5 := by
        rw [mul_pow]; ring
    _ ≤ A * slCocycleConst n g ^ 5 * (2 ^ 5 * (slLogWeight n ω ^ 5 + slLogWeight n ω' ^ 5)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = A * slCocycleConst n g ^ 5 * 2 ^ 5 * (slLogWeight n ω ^ 5 + slLogWeight n ω' ^ 5) := by
        ring

private lemma lintegral_cocycle_enorm_pow_four_le {n : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ))
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)}
    (hΩ_meas : MeasurableSet Ω)
    (hΩ_uniq : ∀ x : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃! γ : Dynamics.specialLinearIntSubgroup n, γ • x ∈ Ω)
    (hF_dom : IsFundamentalDomain (Dynamics.specialLinearIntSubgroup n) Ω μ)
    (ρ : Dynamics.specialLinearIntSubgroup n →* (E ≃ᵃⁱ[ℝ] E))
    {A : ℝ} (hA_nn : 0 ≤ A)
    (hA_bd : ∀ γ : Dynamics.specialLinearIntSubgroup n,
      ‖AffineIsometryEquiv.cocycle ρ γ‖ ≤ A * (1 + Real.log (2 + matL1Real γ.1.1)) ^ 5)
    (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∫⁻ ω in Ω, ‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)‖ₑ ^ (4 : ℕ) ∂μ ≤
      ENNReal.ofReal (16 * (A * slCocycleConst n g ^ 5 * 2 ^ 5) ^ 4) *
        ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ := by
  classical
  have : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    secondCountableTopology_slReal n
  have : DiscreteTopology (Dynamics.specialLinearIntSubgroup n) :=
    Dynamics.discreteTopology_specialLinearIntSubgroup n
  have : Countable (Dynamics.specialLinearIntSubgroup n) :=
    (Dynamics.specialLinearIntSubgroup n).countable_of_discreteTopology
  let Cg := A * slCocycleConst n g ^ 5 * 2 ^ 5
  have hCg_nn : 0 ≤ Cg := mul_nonneg (mul_nonneg hA_nn
    (pow_nonneg (zero_le_one.trans (one_le_slCocycleConst n g)) 5)) (by norm_num)
  have hpt4 : ∀ ω,
      ‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)‖ₑ ^ (4 : ℕ) ≤
        ENNReal.ofReal (8 * Cg ^ 4) *
          (ENNReal.ofReal (slLogWeight n ω ^ 20) +
            ENNReal.ofReal (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20)) := fun ω ↦ by
    have h1 : ‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)‖ ^ 4 ≤
        (Cg * (slLogWeight n ω ^ 5 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5)) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_cocycle_sl_le ρ hA_nn hA_bd hΩ_uniq g ω) 4
    have h_nn1 : 0 ≤ slLogWeight n ω ^ 5 :=
      pow_nonneg (zero_le_one.trans (one_le_slLogWeight n ω)) 5
    have h_nn2 : 0 ≤ slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5 :=
      pow_nonneg (zero_le_one.trans (one_le_slLogWeight n (fundDomainProj hΩ_uniq (ω * g)))) 5
    have hpow4 :
        (slLogWeight n ω ^ 5 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5) ^ 4 ≤
          8 * (slLogWeight n ω ^ 20 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20) := by
      calc (slLogWeight n ω ^ 5 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5) ^ 4
          ≤ 8 * ((slLogWeight n ω ^ 5) ^ 4 +
              (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5) ^ 4) :=
            real_add_pow_four_le h_nn1 h_nn2
        _ = 8 * (slLogWeight n ω ^ 20 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20) := by
            rw [← pow_mul, ← pow_mul]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hCg4_nn : 0 ≤ Cg ^ 4 := pow_nonneg hCg_nn 4
    have h8Cg4_nn : 0 ≤ 8 * Cg ^ 4 := mul_nonneg (by norm_num) hCg4_nn
    have h20_1 : 0 ≤ slLogWeight n ω ^ 20 :=
      pow_nonneg (zero_le_one.trans (one_le_slLogWeight n ω)) 20
    have h20_2 : 0 ≤ slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20 :=
      pow_nonneg (zero_le_one.trans (one_le_slLogWeight n (fundDomainProj hΩ_uniq (ω * g)))) 20
    calc ENNReal.ofReal (‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)‖ ^ 4)
        ≤ ENNReal.ofReal (8 * Cg ^ 4 *
            (slLogWeight n ω ^ 20 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20)) := by
          refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
          rw [mul_pow]
          calc Cg ^ 4 *
                (slLogWeight n ω ^ 5 + slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 5) ^ 4
              ≤ Cg ^ 4 * (8 * (slLogWeight n ω ^ 20 +
                  slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20)) :=
                mul_le_mul_of_nonneg_left hpow4 hCg4_nn
            _ = 8 * Cg ^ 4 * (slLogWeight n ω ^ 20 +
                  slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20) := by ring
      _ = ENNReal.ofReal (8 * Cg ^ 4) *
            (ENNReal.ofReal (slLogWeight n ω ^ 20) +
              ENNReal.ofReal (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20)) := by
          rw [ENNReal.ofReal_mul h8Cg4_nn, ENNReal.ofReal_add h20_1 h20_2]
  have hmp := measurePreserving_fundDomainProj_mul_sl μ hΩ_meas hΩ_uniq hF_dom g
  have hL_meas := measurable_ofReal_slLogWeight_pow n 20
  have hL_meas_proj := hL_meas.comp (measurable_fundDomainProj_sl hΩ_meas hΩ_uniq g)
  have hL_comp :
      ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20) ∂μ =
        ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ := by
    rw [← lintegral_map hL_meas (measurable_fundDomainProj_sl hΩ_meas hΩ_uniq g), hmp.map_eq]
  calc ∫⁻ ω in Ω, ‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)‖ₑ ^ (4 : ℕ) ∂μ
      ≤ ∫⁻ ω in Ω, ENNReal.ofReal (8 * Cg ^ 4) * (ENNReal.ofReal (slLogWeight n ω ^ 20) +
          ENNReal.ofReal (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20)) ∂μ :=
        lintegral_mono hpt4
    _ = ENNReal.ofReal (8 * Cg ^ 4) *
          (∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ +
            ∫⁻ ω in Ω,
              ENNReal.ofReal (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20) ∂μ) := by
        rw [show (fun ω ↦ ENNReal.ofReal (8 * Cg ^ 4) * (ENNReal.ofReal (slLogWeight n ω ^ 20) +
              ENNReal.ofReal (slLogWeight n (fundDomainProj hΩ_uniq (ω * g)) ^ 20))) =
            fun ω ↦ ENNReal.ofReal (8 * Cg ^ 4) *
              (((fun x ↦ ENNReal.ofReal (slLogWeight n x ^ 20)) +
                ((fun x ↦ ENNReal.ofReal (slLogWeight n x ^ 20)) ∘
                  fun x ↦ fundDomainProj hΩ_uniq (x * g))) ω) from rfl,
          lintegral_const_mul _ (hL_meas.add hL_meas_proj)]
        congr 1
        simpa only [Pi.add_apply, Function.comp_apply] using lintegral_add_left hL_meas
          ((fun x ↦ ENNReal.ofReal (slLogWeight n x ^ 20)) ∘ fun x ↦ fundDomainProj hΩ_uniq (x * g))
    _ = ENNReal.ofReal (16 * Cg ^ 4) * ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ := by
        rw [hL_comp, ← two_mul, ← mul_assoc,
          show ENNReal.ofReal (8 * Cg ^ 4) * 2 = ENNReal.ofReal (16 * Cg ^ 4) from by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]; ring_nf]

private lemma memLp_two_cocycle_sl {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ))
    {Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)}
    (hΩ_fin : μ Ω < ⊤)
    (f : Matrix.SpecialLinearGroup (Fin n) ℝ → E) (hf_sm : StronglyMeasurable f)
    (hf_L4 : ∫⁻ ω in Ω, ‖f ω‖ₑ ^ (4 : ℕ) ∂μ < ⊤) :
    MemLp f 2 (μ.restrict Ω) := by
  refine (memLp_two_iff_integrable_sq_norm hf_sm.aestronglyMeasurable).mpr ?_
  refine ⟨(hf_sm.norm.pow 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω in Ω, ‖‖f ω‖ ^ 2‖ₑ ∂μ < ⊤
  have heq : (fun ω ↦ ‖‖f ω‖ ^ 2‖ₑ) = fun ω ↦ ‖f ω‖ₑ ^ (2 : ℕ) := funext fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  have hle : ∀ ω, ‖f ω‖ₑ ^ (2 : ℕ) ≤ 1 + ‖f ω‖ₑ ^ (4 : ℕ) := fun ω ↦ by
    rcases le_or_gt ‖f ω‖ₑ 1 with h | h
    · exact (pow_le_pow_left' h 2).trans (by simp)
    · calc ‖f ω‖ₑ ^ (2 : ℕ) ≤ ‖f ω‖ₑ ^ (4 : ℕ) := by
            rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
            exact le_mul_of_one_le_right' (one_le_pow₀ h.le)
        _ ≤ 1 + ‖f ω‖ₑ ^ (4 : ℕ) := le_add_self
  rw [heq]
  calc ∫⁻ ω in Ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂μ
      ≤ ∫⁻ ω in Ω, (1 + ‖f ω‖ₑ ^ (4 : ℕ)) ∂μ :=
        lintegral_mono hle
    _ = μ Ω + ∫⁻ ω in Ω, ‖f ω‖ₑ ^ (4 : ℕ) ∂μ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hΩ_fin, hf_L4⟩

private lemma slCocycleConst_bound_on_nhd (n : ℕ) :
    ∃ (U : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)) (K_U : ℝ),
      U ∈ 𝓝 (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) ∧ 0 ≤ K_U ∧
      ∀ h ∈ U, slCocycleConst n h ≤ K_U := by
  let U : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := {h | ∀ i j : Fin n, |h.1 i j| ≤ 2}
  let V : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    {h | ∀ i j : Fin n, |h.1 i j - (1 : Matrix.SpecialLinearGroup (Fin n) ℝ).1 i j| < 1}
  have hV_open : IsOpen V := by
    change IsOpen {h : Matrix.SpecialLinearGroup (Fin n) ℝ |
      ∀ i j : Fin n, |h.1 i j - (1 : Matrix.SpecialLinearGroup (Fin n) ℝ).1 i j| < 1}
    simp_rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_lt ?_
      continuous_const
    exact (((continuous_apply_apply i j).comp
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).sub continuous_const).abs
  have h1V : (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) ∈ V := fun i j ↦ by simp
  have hU_nhds : U ∈ 𝓝 (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) := by
    refine Filter.mem_of_superset (hV_open.mem_nhds h1V) fun h hh i j ↦ ?_
    have h1_le : |(1 : Matrix.SpecialLinearGroup (Fin n) ℝ).1 i j| ≤ 1 := by
      change |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1
      rw [Matrix.one_apply]; split_ifs <;> norm_num
    have hsub := hh i j
    linarith [abs_sub_abs_le_abs_sub (h.1 i j) ((1 : Matrix.SpecialLinearGroup (Fin n) ℝ).1 i j)]
  let K_U : ℝ := 1 + |Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + 2 * (n : ℝ) ^ 2))| +
    (n : ℝ)
  have hKU_nn : 0 ≤ K_U := by
    have hlog :=
      abs_nonneg (Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + 2 * (n : ℝ) ^ 2)))
    dsimp only [K_U]; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨U, K_U, hU_nhds, hKU_nn, fun h hh ↦ ?_⟩
  have hL1_le : matL1Real h.1 ≤ 2 * (n : ℝ) ^ 2 := by
    dsimp only [matL1Real]
    calc ∑ i : Fin n, ∑ j : Fin n, |h.1 i j|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hh i j
      _ = 2 * (n : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have harg1 : 1 ≤ 2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real h.1) := by
    have hnn := matL1Real_nonneg h.1
    have hmul : 0 ≤ (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real h.1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith)
    linarith
  have harg_le : 2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real h.1) ≤
      2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + 2 * (n : ℝ) ^ 2) := by gcongr
  have hlog_nn : 0 ≤ Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real h.1)) :=
    Real.log_nonneg harg1
  have hlog_le : |Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + matL1Real h.1))| ≤
      |Real.log (2 + (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (2 + 2 * (n : ℝ) ^ 2))| := by
    rw [abs_of_nonneg hlog_nn]
    exact (Real.log_le_log (by linarith) harg_le).trans (le_abs_self _)
  dsimp only [slCocycleConst, K_U]; linarith

private lemma sq_norm_Lp_cocycle_lt_of_bound {n : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ))
    {Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : μ Ω < ⊤)
    (hΩ_uniq : ∀ x : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃! γ : Dynamics.specialLinearIntSubgroup n, γ • x ∈ Ω)
    (ρ : Dynamics.specialLinearIntSubgroup n →* (E ≃ᵃⁱ[ℝ] E))
    (h : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (cLph : Lp E 2 (μ.restrict Ω))
    (hcLph_ae : (cLph : Matrix.SpecialLinearGroup (Fin n) ℝ → E) =ᵐ[μ.restrict Ω]
      fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq h ω))
    (hf_sm : StronglyMeasurable
      fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq h ω))
    (hf_memLp : MemLp
      (fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq h ω)) 2 (μ.restrict Ω))
    {M₀ δ ε : ℝ} (hM₀_nn : 0 ≤ M₀) (hδ_pos : 0 < δ)
    (hL4 : ∫⁻ ω in Ω,
      ‖AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq h ω)‖ₑ ^ (4 : ℕ) ∂μ ≤
        ENNReal.ofReal M₀)
    (hδ_sq : δ ^ 2 * M₀ < ε ^ 2 / 2)
    (hh_diff : (2 * δ ^ 2)⁻¹ * (μ (Ω \ ((fun x ↦ x * h) ⁻¹' Ω))).toReal < ε ^ 2 / 2) :
    ‖cLph‖ ^ 2 < ε ^ 2 := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  let f : Matrix.SpecialLinearGroup (Fin n) ℝ → E :=
    fun ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq h ω)
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hnorm_eq : ‖cLph‖ ^ 2 = ∫ ω in Ω, ‖f ω‖ ^ 2 ∂μ := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) cLph
    simp only [h2eq, Real.rpow_two] at h1
    rw [← h1]
    exact integral_congr_ae (hcLph_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hm2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) (μ.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hf_sm.aestronglyMeasurable).mp hf_memLp
  have hm4 : Integrable (fun ω ↦ ‖f ω‖ ^ 4) (μ.restrict Ω) := by
    refine ⟨(hf_sm.norm.pow 4).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω in Ω, ‖‖f ω‖ ^ 4‖ₑ ∂μ < ⊤
    have heq : (fun ω ↦ ‖‖f ω‖ ^ 4‖ₑ) = fun ω ↦ ‖f ω‖ₑ ^ (4 : ℕ) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
        ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq]; exact lt_of_le_of_lt hL4 ENNReal.ofReal_lt_top
  have h4_eq : ∫⁻ ω in Ω, ‖f ω‖ₑ ^ (4 : ℕ) ∂μ = ENNReal.ofReal (∫ ω in Ω, ‖f ω‖ ^ 4 ∂μ) := by
    have h4_lint : (∫⁻ ω in Ω, ‖f ω‖ₑ ^ (4 : ℕ) ∂μ) =
        ∫⁻ ω in Ω, ENNReal.ofReal (‖f ω‖ ^ 4) ∂μ := by
      congr 1; funext ω; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have h4_toReal :
        (∫⁻ ω in Ω, ENNReal.ofReal (‖f ω‖ ^ 4) ∂μ).toReal = ∫ ω in Ω, ‖f ω‖ ^ 4 ∂μ :=
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ pow_nonneg
        (norm_nonneg _) 4) (hf_sm.norm.pow 4).aestronglyMeasurable).symm
    rw [h4_lint, ← h4_toReal, ENNReal.ofReal_toReal]
    exact (lt_of_le_of_lt (h4_lint ▸ hL4) ENNReal.ofReal_lt_top).ne
  have h4_real : ∫ ω in Ω, ‖f ω‖ ^ 4 ∂μ ≤ M₀ :=
    (ENNReal.ofReal_le_ofReal_iff hM₀_nn).mp (h4_eq ▸ hL4)
  let diffH := Ω \ ((fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ x * h) ⁻¹' Ω)
  have hmeas_diff : MeasurableSet diffH :=
    hΩ_meas.diff ((continuous_mul_const h).measurable hΩ_meas)
  let g_ind : Matrix.SpecialLinearGroup (Fin n) ℝ → ℝ := diffH.indicator (fun _ ↦ (2 * δ ^ 2)⁻¹)
  have hm_rhs : Integrable (fun ω ↦ (δ ^ 2 / 2) * ‖f ω‖ ^ 4 + g_ind ω) (μ.restrict Ω) :=
    (hm4.const_mul _).add ((integrable_const _).indicator hmeas_diff)
  have hpt2 : ∀ᵐ ω ∂(μ.restrict Ω), ‖f ω‖ ^ 2 ≤ (δ ^ 2 / 2) * ‖f ω‖ ^ 4 + g_ind ω := by
    filter_upwards [ae_restrict_mem hΩ_meas] with ω hωΩ
    by_cases hmem : ω ∈ (fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ x * h) ⁻¹' Ω
    · rw [Set.mem_preimage] at hmem
      have hch : (hΩ_uniq (ω * h)).choose = 1 :=
        ((hΩ_uniq (ω * h)).choose_spec.2 1 (by simpa using hmem)).symm
      have h1 : fundDomainCocycle hΩ_uniq h ω = 1 := by rw [fundDomainCocycle_def, hch, inv_one]
      have hf0 : f ω = 0 := by dsimp only [f]; rw [h1, AffineIsometryEquiv.cocycle_one]
      rw [hf0, norm_zero, zero_pow (by decide), zero_pow (by decide), mul_zero, zero_add]
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (mul_nonneg zero_le_two (sq_nonneg δ))) ω
    · dsimp only [g_ind]
      rw [Set.indicator_of_mem (⟨hωΩ, hmem⟩ : ω ∈ diffH)]
      have hsq : 0 ≤ (δ * ‖f ω‖ ^ 2 - δ⁻¹) ^ 2 := sq_nonneg _
      have hmul_eq : 2 * δ * (δ⁻¹ * ‖f ω‖ ^ 2) = 2 * ‖f ω‖ ^ 2 := by field_simp [hδ_pos.ne']
      have hsq_exp : (δ * ‖f ω‖ ^ 2 - δ⁻¹) ^ 2 =
          δ ^ 2 * ‖f ω‖ ^ 4 - 2 * ‖f ω‖ ^ 2 + (δ⁻¹) ^ 2 := by
        calc (δ * ‖f ω‖ ^ 2 - δ⁻¹) ^ 2
            = δ ^ 2 * ‖f ω‖ ^ 4 - 2 * δ * (δ⁻¹ * ‖f ω‖ ^ 2) + (δ⁻¹) ^ 2 := by ring
          _ = δ ^ 2 * ‖f ω‖ ^ 4 - 2 * ‖f ω‖ ^ 2 + (δ⁻¹) ^ 2 := by rw [hmul_eq]
      have hinv : (2 * δ ^ 2)⁻¹ = (δ⁻¹) ^ 2 / 2 := by rw [inv_pow, mul_inv]; ring
      linarith
  have hint_le : ∫ ω in Ω, ‖f ω‖ ^ 2 ∂μ ≤
      (δ ^ 2 / 2) * ∫ ω in Ω, ‖f ω‖ ^ 4 ∂μ + (2 * δ ^ 2)⁻¹ * (μ diffH).toReal := by
    have hdiff_fin : μ diffH ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt hΩ_fin).ne
    have hinv_nn : 0 ≤ (2 * δ ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg zero_le_two (sq_nonneg δ))
    calc ∫ ω in Ω, ‖f ω‖ ^ 2 ∂μ
        ≤ ∫ ω in Ω, ((δ ^ 2 / 2) * ‖f ω‖ ^ 4 + g_ind ω) ∂μ :=
          integral_mono_ae hm2 hm_rhs hpt2
      _ = (∫ ω in Ω, (δ ^ 2 / 2) * ‖f ω‖ ^ 4 ∂μ) + ∫ ω in Ω, g_ind ω ∂μ :=
          integral_add (hm4.const_mul _) ((integrable_const _).indicator hmeas_diff)
      _ = (δ ^ 2 / 2) * ∫ ω in Ω, ‖f ω‖ ^ 4 ∂μ +
            (2 * δ ^ 2)⁻¹ * ((μ.restrict Ω) diffH).toReal := by
          rw [integral_const_mul, integral_indicator hmeas_diff, setIntegral_const, smul_eq_mul,
            mul_comm _ ((2 * δ ^ 2)⁻¹), Measure.real]
      _ ≤ (δ ^ 2 / 2) * ∫ ω in Ω, ‖f ω‖ ^ 4 ∂μ + (2 * δ ^ 2)⁻¹ * (μ diffH).toReal := by
          have hmono : ((μ.restrict Ω) diffH).toReal ≤ (μ diffH).toReal :=
            ENNReal.toReal_mono hdiff_fin (Measure.restrict_apply_le Ω diffH)
          exact add_le_add_right (mul_le_mul_of_nonneg_left hmono hinv_nn) _
  have hδ2_nn : 0 ≤ δ ^ 2 / 2 := by positivity
  calc ‖cLph‖ ^ 2 = ∫ ω in Ω, ‖f ω‖ ^ 2 ∂μ := hnorm_eq
    _ ≤ (δ ^ 2 / 2) * M₀ + (2 * δ ^ 2)⁻¹ * (μ diffH).toReal := by
        linarith [hint_le, mul_le_mul_of_nonneg_left h4_real hδ2_nn]
    _ = δ ^ 2 * M₀ / 2 + (2 * δ ^ 2)⁻¹ * (μ diffH).toReal := by ring
    _ ≤ δ ^ 2 * M₀ + (2 * δ ^ 2)⁻¹ * (μ diffH).toReal := by
        linarith [mul_nonneg (sq_nonneg δ) hM₀_nn]
    _ < ε ^ 2 / 2 + ε ^ 2 / 2 := by linarith [hδ_sq, hh_diff]
    _ = ε ^ 2 := by ring

/-- **Unconditional 2-integrability of `SL(n, ℤ)` in `SL(n, ℝ)` (`3 ≤ n`)**: for any left Haar
measure `μ` on `SL(n, ℝ)` and any Borel strict `Dynamics.specialLinearIntSubgroup n`-fundamental
domain `Ω ⊆ Dynamics.siegelLeftSet n`, `Dynamics.specialLinearIntSubgroup n` is a 2-integrable
lattice (`IsTwoIntegrableLattice.{u, 0}`). -/
theorem isTwoIntegrableLattice_specialLinearIntSubgroup {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    (Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)) (hΩ_sub : Ω ⊆ Dynamics.siegelLeftSet n)
    (hΩ_meas : MeasurableSet Ω)
    (hΩ_uniq : ∀ x : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃! γ : Dynamics.specialLinearIntSubgroup n, γ • x ∈ Ω) :
    IsTwoIntegrableLattice.{u, 0} (Dynamics.specialLinearIntSubgroup n) μ Ω := by
  let G := Matrix.SpecialLinearGroup (Fin n) ℝ
  let Γ := Dynamics.specialLinearIntSubgroup n
  have : LocallyCompactSpace G := locallyCompactSpace_slReal n
  have : SecondCountableTopology G := secondCountableTopology_slReal n
  have : DiscreteTopology Γ := Dynamics.discreteTopology_specialLinearIntSubgroup n
  have : Countable Γ := Γ.countable_of_discreteTopology
  have hLat : Γ.IsLattice μ := by
    obtain ⟨μ₀, hHaar₀, -, hLat₀⟩ := exists_isLattice_specialLinearIntSubgroup n (by omega)
    exact (Γ.isLattice_iff_of_isHaarMeasure μ μ₀).mpr hLat₀
  have : μ.IsMulRightInvariant := Subgroup.IsLattice.isMulRightInvariant Γ μ
  have hF_dom : IsFundamentalDomain Γ Ω μ :=
    IsFundamentalDomain.mk' hΩ_meas.nullMeasurableSet hΩ_uniq
  have hΩ_fin : μ Ω < ⊤ := (hF_dom.covolume_eq_volume μ).symm ▸ hLat.covolume_lt_top
  rw [isTwoIntegrableLattice_iff]
  refine ⟨hLat, hΩ_meas, hΩ_uniq, fun E _ _ _ _ ρ ↦ ?_⟩
  obtain ⟨A, hA_nn, hA_bd⟩ := norm_cocycle_slInt_le hn ρ
  have hL_int20 : ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ < ⊤ :=
    (lintegral_mono_set hΩ_sub).trans_lt
      (lintegral_log_norm_pow_siegelLeftSet_lt_top (by omega) μ 20)
  let f : G → G → E := fun g ω ↦ AffineIsometryEquiv.cocycle ρ (fundDomainCocycle hΩ_uniq g ω)
  have hf_sm : ∀ g, StronglyMeasurable (f g) := fun g ↦
    stronglyMeasurable_discrete_fun (fun γ ↦ AffineIsometryEquiv.cocycle ρ γ)
      (fundDomainCocycle hΩ_uniq g) (measurableSet_fundDomainCocycle_preimage_sl hΩ_meas hΩ_uniq g)
  have hf_L4 : ∀ g, ∫⁻ ω in Ω, ‖f g ω‖ₑ ^ (4 : ℕ) ∂μ ≤
      ENNReal.ofReal (16 * (A * slCocycleConst n g ^ 5 * 2 ^ 5) ^ 4) *
        ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ := fun g ↦
    lintegral_cocycle_enorm_pow_four_le μ hΩ_meas hΩ_uniq hF_dom ρ hA_nn hA_bd g
  have hf_memLp : ∀ g, MemLp (f g) 2 (μ.restrict Ω) := fun g ↦
    memLp_two_cocycle_sl μ hΩ_fin (f g) (hf_sm g)
      (lt_of_le_of_lt (hf_L4 g) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL_int20))
  let cLp : G → Lp E 2 (μ.restrict Ω) := fun g ↦ (hf_memLp g).toLp (f g)
  have hcLp_ae : ∀ g : G, (cLp g : G → E) =ᵐ[μ.restrict Ω] f g := fun g ↦ (hf_memLp g).coeFn_toLp
  obtain ⟨U, K_U, hU_nhds, hKU_nn, hK_U_bd⟩ := slCocycleConst_bound_on_nhd n
  let M_L20 : ℝ := (∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ).toReal
  have hM_L20_nn : 0 ≤ M_L20 := ENNReal.toReal_nonneg
  let M₀ : ℝ := 16 * (A * K_U ^ 5 * 2 ^ 5) ^ 4 * M_L20
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hL4_U : ∀ h ∈ U, ∫⁻ ω in Ω, ‖f h ω‖ₑ ^ (4 : ℕ) ∂μ ≤ ENNReal.ofReal M₀ := fun h hh ↦ by
    have hK := hK_U_bd h hh
    have hK_nn : 0 ≤ slCocycleConst n h := zero_le_one.trans (one_le_slCocycleConst n h)
    calc ∫⁻ ω in Ω, ‖f h ω‖ₑ ^ (4 : ℕ) ∂μ
        ≤ ENNReal.ofReal (16 * (A * slCocycleConst n h ^ 5 * 2 ^ 5) ^ 4) *
            ∫⁻ ω in Ω, ENNReal.ofReal (slLogWeight n ω ^ 20) ∂μ := hf_L4 h
      _ ≤ ENNReal.ofReal (16 * (A * K_U ^ 5 * 2 ^ 5) ^ 4) * ENNReal.ofReal M_L20 := by
          rw [ENNReal.ofReal_toReal hL_int20.ne]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by gcongr)) bot_le
      _ = ENNReal.ofReal M₀ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hcLp_tend1 : Tendsto cLp (𝓝 1) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [sub_zero]; rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min 1 (ε / Real.sqrt (2 * (M₀ + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (Real.sqrt_pos.mpr (by positivity)))
    have hδ_sq : δ ^ 2 * M₀ < ε ^ 2 / 2 := by
      have hsq : δ ^ 2 ≤ ε ^ 2 / (2 * (M₀ + 1)) := by
        calc δ ^ 2 ≤ (ε / Real.sqrt (2 * (M₀ + 1))) ^ 2 :=
              pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
          _ = ε ^ 2 / (2 * (M₀ + 1)) := by rw [div_pow, Real.sq_sqrt (by positivity)]
      calc δ ^ 2 * M₀ ≤ (ε ^ 2 / (2 * (M₀ + 1))) * M₀ := mul_le_mul_of_nonneg_right hsq hM₀_nn
        _ < (ε ^ 2 / (2 * (M₀ + 1))) * (M₀ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos (sq_pos_of_pos hε) (by positivity))
        _ = ε ^ 2 / 2 := by field_simp
    have htend_diff :
        Tendsto (fun h : G ↦ (μ (Ω \ ((fun x : G ↦ x * h) ⁻¹' Ω))).toReal) (𝓝 1) (𝓝 0) := by
      change Tendsto (fun h : Matrix.SpecialLinearGroup (Fin n) ℝ ↦
        (μ (Ω \ ((fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ x * h) ⁻¹' Ω))).toReal) (𝓝 1) (𝓝 0)
      exact (ENNReal.tendsto_toReal (by norm_num)).comp
        (tendsto_measure_sdiff_mul_inv_sl μ hΩ_meas hΩ_fin)
    have hsmall : ∀ᶠ h in 𝓝 (1 : G),
        (2 * δ ^ 2)⁻¹ * (μ (Ω \ ((fun x : G ↦ x * h) ⁻¹' Ω))).toReal < ε ^ 2 / 2 :=
      ((htend_diff.const_mul ((2 * δ ^ 2)⁻¹)).eventually (gt_mem_nhds (by
        simpa only [mul_zero] using half_pos (sq_pos_of_pos hε))))
    filter_upwards [hU_nhds, hsmall] with h hhU hh_diff
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hnorm_sq := sq_norm_Lp_cocycle_lt_of_bound μ hΩ_meas hΩ_fin hΩ_uniq ρ h (cLp h)
      (hcLp_ae h) (hf_sm h) (hf_memLp h) hM₀_nn hδ_pos (hL4_U h hhU) hδ_sq hh_diff
    exact Real.lt_sqrt_of_sq_lt hnorm_sq |>.trans_eq (Real.sqrt_sq hε.le)
  have hcLp_cont : Continuous cLp := continuous_iff_continuousAt.mpr fun g₀ ↦ by
    have hnorm_shift : ∀ h : G, ‖cLp (g₀ * h) - cLp g₀‖ = ‖cLp h‖ := fun h ↦ by
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hmp := measurePreserving_fundDomainProj_mul_sl μ hΩ_meas hΩ_uniq hF_dom g₀
      have heq_sub : (fun ω ↦ ‖(cLp (g₀ * h) - cLp g₀) ω‖ ^ 2) =ᵐ[μ.restrict Ω]
          fun ω ↦ ‖f h (fundDomainProj hΩ_uniq (ω * g₀))‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (cLp (g₀ * h)) (cLp g₀), hcLp_ae (g₀ * h), hcLp_ae g₀] with
          ω h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        dsimp only [f]
        rw [fundDomainCocycle_mul, AffineIsometryEquiv.cocycle_mul, add_sub_cancel_right,
          (AffineIsometryEquiv.linearPart ρ _).norm_map]
      have heq_h : (fun ω ↦ ‖(cLp h) ω‖ ^ 2) =ᵐ[μ.restrict Ω] fun ω ↦ ‖f h ω‖ ^ 2 :=
        (hcLp_ae h).mono fun ω hω ↦ by dsimp only; rw [hω]
      have hsq_eq : ‖cLp (g₀ * h) - cLp g₀‖ ^ 2 = ‖cLp h‖ ^ 2 := by
        have h1 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num)
          (cLp (g₀ * h) - cLp g₀)
        have h2 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) (cLp h)
        simp only [h2eq, Real.rpow_two] at h1 h2
        rw [← h1, ← h2, integral_congr_ae heq_sub, integral_congr_ae heq_h]
        have hfh_ae : AEStronglyMeasurable (fun x : G ↦ ‖f h x‖ ^ 2)
            (Measure.map (fun x : G ↦ fundDomainProj hΩ_uniq (x * g₀)) (μ.restrict Ω)) := by
          rw [hmp.map_eq]
          exact ((hf_sm h).norm.pow 2).aestronglyMeasurable
        rw [← integral_map hmp.measurable.aemeasurable hfh_ae, hmp.map_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
    have htend1 : Tendsto (fun h : G ↦ ‖cLp (g₀ * h) - cLp g₀‖) (𝓝 1) (𝓝 0) := by
      simp_rw [hnorm_shift]; simpa using hcLp_tend1.norm
    have htend_g₀ : Tendsto (fun g : G ↦ ‖cLp g - cLp g₀‖) (𝓝 g₀) (𝓝 0) := by
      have hmul : Tendsto (fun g : G ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
        have ht : Tendsto (fun g ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 (g₀⁻¹ * g₀)) :=
          (continuous_const_mul (g₀⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ)).continuousAt.tendsto
        simpa only [inv_mul_cancel] using ht
      exact (htend1.comp hmul).congr fun g ↦ by simp [mul_inv_cancel_left]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr htend_g₀
  exact ⟨cLp, hcLp_cont, hcLp_ae⟩

/-- For every `n ≥ 3`, `SL(n, ℝ)` admits a regular left Haar measure `μ` and a Borel fundamental
domain `Ω ⊆ Dynamics.siegelLeftSet n` such that `Dynamics.specialLinearIntSubgroup n` is
2-integrable (`IsTwoIntegrableLattice.{u, 0}`). -/
theorem exists_isTwoIntegrableLattice_specialLinearIntSubgroup {n : ℕ} (hn : 3 ≤ n) :
    ∃ (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ))
      (Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧
        IsTwoIntegrableLattice.{u, 0} (Dynamics.specialLinearIntSubgroup n) μ Ω := by
  obtain ⟨μ, hHaar, hReg, _⟩ := exists_isLattice_specialLinearIntSubgroup n (by omega)
  obtain ⟨Ω, hΩ_sub, hΩ_meas, hΩ_uniq⟩ :=
    exists_borel_fundamentalDomain_subset_siegelLeftSet (n := n) (by omega)
  exact ⟨μ, Ω, hHaar, hReg,
    isTwoIntegrableLattice_specialLinearIntSubgroup hn μ Ω hΩ_sub hΩ_meas hΩ_uniq⟩

/-- For every `n ≥ 3`, `SL(n, ℝ)` admits a regular left Haar measure `μ` and a Borel fundamental
domain `Ω` such that `(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range` is a
2-integrable lattice (`IsTwoIntegrableLattice.{u, 0}`). -/
theorem exists_isTwoIntegrableLattice_range_intCast {n : ℕ} (hn : 3 ≤ n) :
    ∃ (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ))
      (Ω : Set (Matrix.SpecialLinearGroup (Fin n) ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧
        IsTwoIntegrableLattice.{u, 0}
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) :
            Matrix.SpecialLinearGroup (Fin n) ℤ →*
              Matrix.SpecialLinearGroup (Fin n) ℝ).range μ Ω := by
  obtain ⟨μ, Ω, hHaar, hReg, hInt⟩ := exists_isTwoIntegrableLattice_specialLinearIntSubgroup.{u} hn
  exact ⟨μ, Ω, hHaar, hReg, range_map_intCast_eq_specialLinearIntSubgroup n ▸ hInt⟩

/-- **Descent of Banach property `(F)` from `SL(n, ℝ)` to `SL(n, ℤ)` (`3 ≤ n`)**: if `SL(n, ℝ)`
has Banach property `(F_F)` for all complete uniformly convex spaces `F : Type u`, then `SL(n, ℤ)`
has Banach property `(F_E)` for all complete uniformly convex spaces `E : Type u` (and hence for all
complete super-reflexive spaces). -/
theorem hasBanachPropertyF_slInt_of_slReal {n : ℕ} (hn : 3 ≤ n)
    (hSL : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [UniformConvexSpace F],
      HasBanachPropertyF (Matrix.SpecialLinearGroup (Fin n) ℝ) F) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E],
      HasBanachPropertyF (Matrix.SpecialLinearGroup (Fin n) ℤ) E := by
  have : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_slReal n
  have : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    secondCountableTopology_slReal n
  have : DiscreteTopology (Dynamics.specialLinearIntSubgroup n) :=
    Dynamics.discreteTopology_specialLinearIntSubgroup n
  obtain ⟨μ, Ω, _, _, hInt⟩ := exists_isTwoIntegrableLattice_specialLinearIntSubgroup.{u} hn
  have hSub := hasBanachPropertyF_lattice_forall_uniformConvex_of_isTwoIntegrable.{u, 0}
    μ (Dynamics.specialLinearIntSubgroup n) Ω hInt hSL
  let toSub : Matrix.SpecialLinearGroup (Fin n) ℤ →* Dynamics.specialLinearIntSubgroup n :=
    { toFun := fun g ↦ ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g,
        (Dynamics.mem_specialLinearIntSubgroup_iff _).mpr ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hBij : Bijective toSub := by
    refine ⟨fun a b hab ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_), fun ⟨g, hg⟩ ↦ ?_⟩
    · exact Int.cast_injective (α := ℝ) (congrArg (fun x ↦ x.1.1 i j) hab)
    · obtain ⟨g₀, hg₀⟩ := (Dynamics.mem_specialLinearIntSubgroup_iff g).mp hg
      exact ⟨g₀, Subtype.ext hg₀⟩
  let e := MulEquiv.ofBijective toSub hBij
  intro E _ _ _ _
  exact (hSub E).of_surjective_continuousHom e.symm.toMonoidHom
    continuous_of_discreteTopology e.symm.surjective

end TwoIntegrability

section Witnesses

/-- Positive `[Nontrivial]` witness: `SL(3, ℤ)` is an unconditional 2-integrable lattice in
`SL(3, ℝ)`. -/
theorem exists_isTwoIntegrableLattice_sl3Int :
    ∃ (μ : Measure (Matrix.SpecialLinearGroup (Fin 3) ℝ))
      (Ω : Set (Matrix.SpecialLinearGroup (Fin 3) ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧
        IsTwoIntegrableLattice.{u, 0} (Dynamics.specialLinearIntSubgroup 3) μ Ω :=
  exists_isTwoIntegrableLattice_specialLinearIntSubgroup (by norm_num)

private def sl2PingPongCons : Option Bool → List (Option Bool) → List (Option Bool)
  | none, none :: r => r
  | some false, some false :: r => some true :: r
  | some false, some true :: r => r
  | some true, some false :: r => r
  | some true, some true :: r => some false :: r
  | x, r => x :: r

private def sl2PingPongAlt : List (Option Bool) → Prop
  | [] => True
  | [_] => True
  | none :: some b :: r => sl2PingPongAlt (some b :: r)
  | some _ :: none :: r => sl2PingPongAlt (none :: r)
  | _ :: _ :: _ => False

private lemma sl2PingPongAlt_tail {x : Option Bool} {r : List (Option Bool)}
    (h : sl2PingPongAlt (x :: r)) : sl2PingPongAlt r := by
  rcases r with _ | ⟨y, r⟩
  · trivial
  · cases x <;> cases y <;> first | exact False.elim h | exact h

private lemma sl2PingPongAlt_cons {x : Option Bool} {r : List (Option Bool)}
    (h : sl2PingPongAlt r) : sl2PingPongAlt (sl2PingPongCons x r) := by
  rcases r with _ | ⟨y, r⟩
  · rcases x with _ | ⟨_ | _⟩ <;> trivial
  · cases x with
    | none =>
      cases y with
      | none => exact sl2PingPongAlt_tail h
      | some _ => exact h
    | some bx =>
      cases y with
      | none => cases bx <;> exact h
      | some by' =>
        cases bx <;> cases by'
        · rcases r with _ | ⟨z, r⟩
          · trivial
          · cases z with
            | none => change sl2PingPongAlt (none :: r); exact sl2PingPongAlt_tail h
            | some _ => exact False.elim h
        · exact sl2PingPongAlt_tail h
        · exact sl2PingPongAlt_tail h
        · rcases r with _ | ⟨z, r⟩
          · trivial
          · cases z with
            | none => change sl2PingPongAlt (none :: r); exact sl2PingPongAlt_tail h
            | some _ => exact False.elim h

private lemma sl2PingPongAlt_append_left :
    ∀ m₁ m₂ : List (Option Bool), sl2PingPongAlt (m₁ ++ m₂) → sl2PingPongAlt m₁ := by
  intro m₁
  induction m₁ with
  | nil => intro _ _; trivial
  | cons a tl ih =>
    intro m₂ h
    rcases tl with _ | ⟨b, tl'⟩
    · trivial
    · cases a with
      | none =>
        cases b with
        | none => exact False.elim h
        | some _ => exact ih m₂ (sl2PingPongAlt_tail h)
      | some _ =>
        cases b with
        | none => exact ih m₂ (sl2PingPongAlt_tail h)
        | some _ => exact False.elim h

private lemma not_sl2PingPongAlt_append_none_none :
    ∀ m : List (Option Bool), ¬ sl2PingPongAlt (m ++ [none, none]) := by
  intro m h
  induction m with
  | nil => exact False.elim h
  | cons a tl ih =>
    rcases tl with _ | ⟨b, tl'⟩
    · cases a <;> exact False.elim h
    · cases a with
      | none =>
        cases b with
        | none => exact False.elim h
        | some _ => exact ih (sl2PingPongAlt_tail h)
      | some _ =>
        cases b with
        | none => exact ih (sl2PingPongAlt_tail h)
        | some _ => exact False.elim h

private def sl2PingPongFold : List (Fin 2 × Bool) → List (Option Bool)
  | [] => []
  | (0, _) :: r => sl2PingPongCons none (sl2PingPongFold r)
  | (1, true) :: r => sl2PingPongCons (some false) (sl2PingPongFold r)
  | (1, false) :: r => sl2PingPongCons (some true) (sl2PingPongFold r)

private lemma sl2PingPongAlt_fold (L : List (Fin 2 × Bool)) :
    sl2PingPongAlt (sl2PingPongFold L) := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    rcases p with ⟨i, b⟩; fin_cases i
    · exact sl2PingPongAlt_cons ih
    · cases b <;> exact sl2PingPongAlt_cons ih

private def sl2EvalSL : List (Option Bool) → SL(2, ℤ)
  | [] => 1
  | none :: r => ModularGroup.S * sl2EvalSL r
  | some false :: r => (ModularGroup.T * ModularGroup.S) * sl2EvalSL r
  | some true :: r => (ModularGroup.T * ModularGroup.S) ^ 2 * sl2EvalSL r

private def sl2EvalPSL : List (Option Bool) → PSL(2, ℤ)
  | [] => 1
  | none :: r => (ModularGroup.S : PSL(2, ℤ)) * sl2EvalPSL r
  | some false :: r => ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * sl2EvalPSL r
  | some true :: r => ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) ^ 2 * sl2EvalPSL r

private lemma coe_sl2EvalSL (l : List (Option Bool)) :
    (sl2EvalSL l : PSL(2, ℤ)) = sl2EvalPSL l := by
  induction l with
  | nil => simp [sl2EvalSL, sl2EvalPSL]
  | cons x l ih =>
    rcases x with _ | ⟨_ | _⟩
    · simp [sl2EvalSL, sl2EvalPSL, ih]
    · simp [sl2EvalSL, sl2EvalPSL, ih]
    · simp [sl2EvalSL, sl2EvalPSL, ih]

private lemma sl2EvalPSL_cons (x : Option Bool) (r : List (Option Bool)) :
    sl2EvalPSL (sl2PingPongCons x r) = sl2EvalPSL [x] * sl2EvalPSL r := by
  let S := (ModularGroup.S : PSL(2, ℤ))
  let U := (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S
  have hSS : S * S = 1 := by rw [← sq]; exact TauCeti.ModularGroup.coe_S_sq
  have hUU : U * U = U ^ 2 := (sq U).symm
  have hUU2 : U * U ^ 2 = 1 := by
    rw [← pow_succ']; exact TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three
  have hU2U : U ^ 2 * U = 1 := by
    rw [← pow_succ]; exact TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three
  have hU2U2 : U ^ 2 * U ^ 2 = U := by
    calc U ^ 2 * U ^ 2 = U ^ 3 * U := by group
      _ = U := by rw [TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three, one_mul]
  rcases r with _ | ⟨y, r⟩
  · cases x with
    | none => simp [sl2PingPongCons, sl2EvalPSL]
    | some b => cases b <;> simp [sl2PingPongCons, sl2EvalPSL]
  · cases x with
    | none =>
      cases y with
      | none => simp [sl2PingPongCons, sl2EvalPSL, ← mul_assoc, S, hSS]
      | some b => cases b <;> simp [sl2PingPongCons, sl2EvalPSL]
    | some bx =>
      cases y with
      | none => cases bx <;> simp [sl2PingPongCons, sl2EvalPSL]
      | some by' =>
        cases bx <;> cases by'
        · simp [sl2PingPongCons, sl2EvalPSL, ← mul_assoc, U, hUU]
        · simp [sl2PingPongCons, sl2EvalPSL, ← mul_assoc, U, hUU2]
        · simp [sl2PingPongCons, sl2EvalPSL, ← mul_assoc, U, hU2U]
        · simp [sl2PingPongCons, sl2EvalPSL, ← mul_assoc, U, hU2U2]

private def sl2PingPongAct (M : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (M.1 0 0 * p.1 + M.1 0 1 * p.2, M.1 1 0 * p.1 + M.1 1 1 * p.2)

private lemma sl2PingPongAct_mul (A B : SL(2, ℤ)) (p : ℤ × ℤ) :
    sl2PingPongAct (A * B) p = sl2PingPongAct A (sl2PingPongAct B p) := by
  simp only [sl2PingPongAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

private lemma sl2EvalSL_append (l₁ l₂ : List (Option Bool)) :
    sl2EvalSL (l₁ ++ l₂) = sl2EvalSL l₁ * sl2EvalSL l₂ := by
  induction l₁ with
  | nil => simp [sl2EvalSL]
  | cons x l₁ ih =>
    rcases x with _ | ⟨_ | _⟩ <;> simp [sl2EvalSL, ih, mul_assoc]

private lemma sl2PingPong_word_ne_center (l : List (Option Bool)) (halt : sl2PingPongAlt l)
    (hne : l ≠ []) : sl2EvalPSL l ≠ 1 := by
  let l1 : ℤ × ℤ → ℕ := fun p ↦ p.1.natAbs + p.2.natAbs
  have hS_act : ∀ p : ℤ × ℤ, sl2PingPongAct ModularGroup.S p = (-p.2, p.1) := fun p ↦ by
    simp [sl2PingPongAct, ModularGroup.coe_S]
  have hU_act : ∀ p : ℤ × ℤ,
      sl2PingPongAct (ModularGroup.T * ModularGroup.S) p = (p.1 - p.2, p.1) := fun p ↦ by
    simp [sl2PingPongAct, ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring_nf
  have hU2_act : ∀ p : ℤ × ℤ,
      sl2PingPongAct ((ModularGroup.T * ModularGroup.S) ^ 2) p = (-p.2, p.1 - p.2) := fun p ↦ by
    rw [pow_two, sl2PingPongAct_mul, hU_act, hU_act]; ext <;> ring
  have hstep_S : ∀ p : ℤ × ℤ, 0 < p.1 * p.2 →
      (sl2PingPongAct ModularGroup.S p).1 * (sl2PingPongAct ModularGroup.S p).2 < 0 ∧
        l1 (sl2PingPongAct ModularGroup.S p) = l1 p := fun p hp ↦ by
    rw [hS_act]; dsimp only [l1]; rw [Int.natAbs_neg]; exact ⟨by nlinarith, add_comm _ _⟩
  have hstep_U : ∀ p : ℤ × ℤ, p.1 * p.2 < 0 →
      0 < (sl2PingPongAct (ModularGroup.T * ModularGroup.S) p).1 *
          (sl2PingPongAct (ModularGroup.T * ModularGroup.S) p).2 ∧
        l1 p < l1 (sl2PingPongAct (ModularGroup.T * ModularGroup.S) p) := fun ⟨x, y⟩ hp ↦ by
    rw [hU_act]; dsimp only [l1]
    have hx : x ≠ 0 := fun h ↦ by simp [h] at hp
    have hy : y ≠ 0 := fun h ↦ by simp [h] at hp
    have hxy : 0 < x * x := mul_self_pos.mpr hx
    have h1 : 0 < (x - y) * x := by nlinarith
    have h2 : x.natAbs + y.natAbs < (x - y).natAbs + x.natAbs := by
      rcases lt_or_gt_of_ne hx with hx0 | hx0
      · have hy0 : 0 < y := by nlinarith
        omega
      · have hy0 : y < 0 := by nlinarith
        omega
    exact ⟨h1, h2⟩
  have hstep_U2 : ∀ p : ℤ × ℤ, p.1 * p.2 < 0 →
      0 < (sl2PingPongAct ((ModularGroup.T * ModularGroup.S) ^ 2) p).1 *
          (sl2PingPongAct ((ModularGroup.T * ModularGroup.S) ^ 2) p).2 ∧
        l1 p < l1 (sl2PingPongAct ((ModularGroup.T * ModularGroup.S) ^ 2) p) := fun ⟨x, y⟩ hp ↦ by
    rw [hU2_act]; dsimp only [l1]
    have hx : x ≠ 0 := fun h ↦ by simp [h] at hp
    have hy : y ≠ 0 := fun h ↦ by simp [h] at hp
    have h1 : 0 < (-y) * (x - y) := by nlinarith [mul_self_pos.mpr hy]
    have h2 : x.natAbs + y.natAbs < (-y).natAbs + (x - y).natAbs := by
      rcases lt_or_gt_of_ne hx with hx0 | hx0
      · have hy0 : 0 < y := by nlinarith
        omega
      · have hy0 : y < 0 := by nlinarith
        omega
    exact ⟨h1, h2⟩
  have hmain : ∀ m : List (Option Bool), sl2PingPongAlt m → m ≠ [] →
      (∀ m', m ≠ m' ++ [none]) → ∀ p : ℤ × ℤ, p.1 * p.2 < 0 →
        l1 p < l1 (sl2PingPongAct (sl2EvalSL m) p) ∧
        (match m.head? with
          | some none => (sl2PingPongAct (sl2EvalSL m) p).1 * (sl2PingPongAct (sl2EvalSL m) p).2 < 0
          | _ => 0 < (sl2PingPongAct (sl2EvalSL m) p).1 * (sl2PingPongAct (sl2EvalSL m) p).2) := by
    intro m
    induction m with
    | nil => intro _ h; exact absurd rfl h
    | cons x r ih =>
      intro hm _ hnot_end p hp
      rcases r with _ | ⟨y, r'⟩
      · cases x with
        | none => exact absurd rfl (hnot_end [])
        | some b =>
          cases b
          · simpa [sl2EvalSL] using (hstep_U p hp).symm
          · simpa [sl2EvalSL] using (hstep_U2 p hp).symm
      · have hnot_end_r : ∀ m', y :: r' ≠ m' ++ [none] := fun m' hm' ↦
          hnot_end (x :: m') (by simp [hm'])
        obtain ⟨hl1_r, hsign_r⟩ := ih (sl2PingPongAlt_tail hm) (by simp) hnot_end_r p hp
        cases x with
        | none =>
          cases y with
          | none => exact False.elim hm
          | some b =>
            have hsign' : 0 < (sl2PingPongAct (sl2EvalSL (some b :: r')) p).1 *
                (sl2PingPongAct (sl2EvalSL (some b :: r')) p).2 := by
              cases b <;> exact hsign_r
            obtain ⟨hs1, hl1_eq⟩ := hstep_S _ hsign'
            rw [sl2EvalSL, sl2PingPongAct_mul]
            exact ⟨hl1_eq ▸ hl1_r, hs1⟩
        | some bx =>
          cases y with
          | none =>
            have hsign' : (sl2PingPongAct (sl2EvalSL (none :: r')) p).1 *
                (sl2PingPongAct (sl2EvalSL (none :: r')) p).2 < 0 := hsign_r
            cases bx
            · obtain ⟨hs1, hl1_gt⟩ := hstep_U _ hsign'
              rw [sl2EvalSL, sl2PingPongAct_mul]
              exact ⟨hl1_r.trans hl1_gt, hs1⟩
            · obtain ⟨hs1, hl1_gt⟩ := hstep_U2 _ hsign'
              rw [sl2EvalSL, sl2PingPongAct_mul]
              exact ⟨hl1_r.trans hl1_gt, hs1⟩
          | some _ => exact False.elim hm
  have hsl_ne_pm1 : ∀ p : ℤ × ℤ, l1 (sl2PingPongAct (sl2EvalSL l) p) ≠ l1 p →
      sl2EvalPSL l ≠ 1 := fun p hlen h1 ↦ by
    rw [← coe_sl2EvalSL, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
    rcases h1 with h | h
    · apply hlen; rw [h]; simp [sl2PingPongAct]
    · apply hlen; rw [h]; dsimp only [sl2PingPongAct, l1]; simp [Int.natAbs_neg]
  by_cases hend : ∃ l', l = l' ++ [none]
  · obtain ⟨l', rfl⟩ := hend
    rcases l' with _ | ⟨x, r⟩
    · intro h1
      rw [← coe_sl2EvalSL, QuotientGroup.eq_one_iff,
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
      have hact : sl2PingPongAct (sl2EvalSL ([] ++ [none])) (1, 1) = (-1, 1) := by
        simp [sl2EvalSL, hS_act]
      rcases h1 with h | h <;> (rw [h] at hact; simp [sl2PingPongAct] at hact)
    · have halt_pre : sl2PingPongAlt (x :: r) := sl2PingPongAlt_append_left (x :: r) [none] halt
      have hlast_ne : ∀ m', x :: r ≠ m' ++ [none] := fun m' hm' ↦
        not_sl2PingPongAlt_append_none_none m'
          (by simpa [hm', List.append_assoc] using halt)
      obtain ⟨hlt, _⟩ := hmain (x :: r) halt_pre (by simp) hlast_ne (-1, 1) (by norm_num)
      refine hsl_ne_pm1 (1, 1) ?_
      rw [sl2EvalSL_append, sl2PingPongAct_mul, show sl2PingPongAct (sl2EvalSL [none]) (1, 1) =
        (-1, 1) by simp [sl2EvalSL, hS_act]]
      have hl1_eq : l1 (-1, 1) = l1 (1, 1) := by simp [l1]
      omega
  · push Not at hend
    exact hsl_ne_pm1 (1, -1) (Nat.ne_of_gt (hmain l halt hne hend (1, -1) (by norm_num)).1)

private noncomputable def sl2EvalE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ τ : E ≃ᵃⁱ[ℝ] E) : List (Option Bool) → (E ≃ᵃⁱ[ℝ] E)
  | [] => 1
  | none :: r => σ * sl2EvalE σ τ r
  | some false :: r => τ * sl2EvalE σ τ r
  | some true :: r => τ ^ 2 * sl2EvalE σ τ r

/-- Negative / sharpness `[Nontrivial]` witness: `SL(2, ℤ)` does NOT satisfy Banach property
`(F_E)` on `EuclideanSpace ℝ (Fin 3)` (constructed via the free-product ping-pong
`PSL(2, ℤ) ≅ ℤ/2ℤ * ℤ/3ℤ`). -/
theorem not_hasBanachPropertyF_sl2Int_euclidean3 :
    ¬ HasBanachPropertyF (Matrix.SpecialLinearGroup (Fin 2) ℤ) (EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let rotL : E ≃ₗᵢ[ℝ] E :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 2, v.ofLp 0, v.ofLp 1]
      invFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 1, v.ofLp 2, v.ofLp 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        congr 1; simp; ring }
  let τ : E ≃ᵃⁱ[ℝ] E := rotL.toAffineIsometryEquiv
  let swapL : E ≃ₗᵢ[ℝ] E :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0, v.ofLp 2]
      invFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0, v.ofLp 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        congr 1; simp; ring }
  let σ : E ≃ᵃⁱ[ℝ] E :=
    swapL.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ E (WithLp.toLp 2 ![1, -1, 0]))
  have hσ_apply : ∀ v : E, σ v =
      WithLp.toLp 2 ![1 + v.ofLp 1, -1 + v.ofLp 0, v.ofLp 2] := fun v ↦ by
    ext i
    change (!₂[1, -1, 0] + !₂[v.ofLp 1, v.ofLp 0, v.ofLp 2]).ofLp i =
      !₂[1 + v.ofLp 1, -1 + v.ofLp 0, v.ofLp 2].ofLp i
    rw [WithLp.ofLp_add, Pi.add_apply]
    fin_cases i <;> simp
  have hτ_apply : ∀ v : E, τ v =
      WithLp.toLp 2 ![v.ofLp 2, v.ofLp 0, v.ofLp 1] := fun v ↦ by
    ext i; fin_cases i <;> simp [τ, rotL]
  have hσ_sq : σ ^ 2 = 1 := by
    ext v i
    rw [pow_two, AffineIsometryEquiv.coe_mul, Function.comp_apply, hσ_apply, hσ_apply]
    fin_cases i <;> simp
  have hτ_cube : τ ^ 3 = 1 := by
    ext v i
    rw [pow_three, AffineIsometryEquiv.coe_mul, AffineIsometryEquiv.coe_mul,
      Function.comp_apply, Function.comp_apply, hτ_apply, hτ_apply, hτ_apply]
    fin_cases i <;> simp
  let fPSL : Fin 2 → PSL(2, ℤ) := ![ModularGroup.S, (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S]
  let fE : Fin 2 → (E ≃ᵃⁱ[ℝ] E) := ![σ, τ]
  let φ₁ : FreeGroup (Fin 2) →* PSL(2, ℤ) := FreeGroup.lift fPSL
  let φ₂ : FreeGroup (Fin 2) →* (E ≃ᵃⁱ[ℝ] E) := FreeGroup.lift fE
  have hφ₁_surj : Surjective φ₁ := by
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top]
    have hrange : Set.range fPSL = {(ModularGroup.S : PSL(2, ℤ)),
        (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S} := by
      ext x; simp [fPSL]; tauto
    rw [hrange]; exact TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, hσ_sq])
  have hτ_inv : τ⁻¹ = τ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hτ_cube])
  have hτ2_τ : τ ^ 2 * τ = 1 := by rw [← pow_succ, hτ_cube]
  have hτ2_τ2 : τ ^ 2 * τ ^ 2 = τ := by
    calc τ ^ 2 * τ ^ 2 = τ ^ 3 * τ := by group
      _ = τ := by rw [hτ_cube, one_mul]
  have hevalE_cons :
      ∀ x r, sl2EvalE σ τ (sl2PingPongCons x r) = sl2EvalE σ τ [x] * sl2EvalE σ τ r :=
    fun x r ↦ by
    rcases r with _ | ⟨y, r⟩
    · cases x with
      | none => simp [sl2PingPongCons, sl2EvalE]
      | some b => cases b <;> simp [sl2PingPongCons, sl2EvalE]
    · cases x with
      | none =>
        cases y with
        | none =>
          rw [sl2PingPongCons]; dsimp only [sl2EvalE]
          simp only [mul_one, ← mul_assoc, ← sq, hσ_sq, one_mul]
        | some b => cases b <;> simp [sl2PingPongCons, sl2EvalE]
      | some bx =>
        cases y with
        | none => cases bx <;> simp [sl2PingPongCons, sl2EvalE]
        | some by' =>
          cases bx <;> cases by'
          · rw [sl2PingPongCons]; dsimp only [sl2EvalE]; simp only [mul_one, ← mul_assoc, sq]
          · rw [sl2PingPongCons]; dsimp only [sl2EvalE]
            simp only [mul_one, ← mul_assoc, ← pow_succ', hτ_cube, one_mul]
          · rw [sl2PingPongCons]; dsimp only [sl2EvalE]
            simp only [mul_one, ← mul_assoc, hτ2_τ, one_mul]
          · rw [sl2PingPongCons]; dsimp only [sl2EvalE]
            simp only [mul_one, ← mul_assoc, hτ2_τ2]
  have hker : ∀ w : FreeGroup (Fin 2), φ₁ w = 1 → φ₂ w = 1 := by
    have h1 : ∀ L : List (Fin 2 × Bool),
        φ₁ (FreeGroup.mk L) = sl2EvalPSL (sl2PingPongFold L) := fun L ↦ by
      induction L with
      | nil => simp [φ₁, sl2PingPongFold, sl2EvalPSL]
      | cons p L ih =>
        rcases p with ⟨i, b⟩
        have hcons : FreeGroup.mk ((i, b) :: L) =
            FreeGroup.of i ^ (if b then (1 : ℤ) else -1) * FreeGroup.mk L := by
          cases b <;> rfl
        rw [hcons, map_mul, map_zpow, ih]
        fin_cases i
        · cases b
          · simp [sl2PingPongFold, sl2EvalPSL_cons, φ₁, fPSL, TauCeti.ModularGroup.coe_S_inv,
              sl2EvalPSL]
          · simp [sl2PingPongFold, sl2EvalPSL_cons, φ₁, fPSL, sl2EvalPSL]
        · cases b
          · have hUinv : ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S)⁻¹ =
                ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) ^ 2 :=
              inv_eq_of_mul_eq_one_right (by
                rw [← pow_succ']; exact TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three)
            simp [sl2PingPongFold, sl2EvalPSL_cons, φ₁, fPSL, hUinv, sl2EvalPSL]
          · simp [sl2PingPongFold, sl2EvalPSL_cons, φ₁, fPSL, sl2EvalPSL]
    have h2 : ∀ L : List (Fin 2 × Bool),
        φ₂ (FreeGroup.mk L) = sl2EvalE σ τ (sl2PingPongFold L) := fun L ↦ by
      induction L with
      | nil => simp [φ₂, sl2PingPongFold, sl2EvalE]
      | cons p L ih =>
        rcases p with ⟨i, b⟩
        have hcons : FreeGroup.mk ((i, b) :: L) =
            FreeGroup.of i ^ (if b then (1 : ℤ) else -1) * FreeGroup.mk L := by
          cases b <;> rfl
        rw [hcons, map_mul, map_zpow, ih]
        fin_cases i
        · cases b
          · simp [sl2PingPongFold, hevalE_cons, φ₂, fE, hσ_inv, sl2EvalE]
          · simp [sl2PingPongFold, hevalE_cons, φ₂, fE, sl2EvalE]
        · cases b
          · simp [sl2PingPongFold, hevalE_cons, φ₂, fE, hτ_inv, sl2EvalE]
          · simp [sl2PingPongFold, hevalE_cons, φ₂, fE, sl2EvalE]
    intro w hw
    refine Quot.inductionOn w (fun L hL ↦ ?_) hw
    change φ₁ (FreeGroup.mk L) = 1 at hL
    rw [h1 L] at hL
    have hempty : sl2PingPongFold L = [] := by
      by_contra hne
      exact sl2PingPong_word_ne_center _ (sl2PingPongAlt_fold L) hne hL
    change φ₂ (FreeGroup.mk L) = 1
    rw [h2 L, hempty]; rfl
  let ψ : PSL(2, ℤ) →* (E ≃ᵃⁱ[ℝ] E) :=
    { toFun := fun g ↦ φ₂ (Function.surjInv hφ₁_surj g)
      map_one' := by
        apply hker
        rw [Function.surjInv_eq hφ₁_surj]
      map_mul' := fun a b ↦ by
        rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← map_mul]
        refine hker _ ?_
        rw [map_mul, map_inv, map_mul, Function.surjInv_eq hφ₁_surj,
          Function.surjInv_eq hφ₁_surj, Function.surjInv_eq hφ₁_surj,
          inv_mul_cancel] }
  have hψ_comp : ∀ w, ψ (φ₁ w) = φ₂ w := fun w ↦ by
    change φ₂ (Function.surjInv hφ₁_surj (φ₁ w)) = φ₂ w
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    refine hker _ ?_
    rw [map_mul, map_inv, Function.surjInv_eq hφ₁_surj, inv_mul_cancel]
  have hψ_S : ψ (ModularGroup.S : PSL(2, ℤ)) = σ := by
    simpa [φ₁, φ₂, fPSL, fE] using hψ_comp (FreeGroup.of 0)
  have hψ_U : ψ ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) = τ := by
    simpa [φ₁, φ₂, fPSL, fE] using hψ_comp (FreeGroup.of 1)
  have hψ_T : ψ (ModularGroup.T : PSL(2, ℤ)) = τ * σ := by
    have hT_eq : (ModularGroup.T : PSL(2, ℤ)) =
        ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * ModularGroup.S := by
      rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
    rw [hT_eq, map_mul, hψ_U, hψ_S]
  have hτ_σ : ∀ v : E, ((τ * σ) v).ofLp 1 = v.ofLp 1 + 1 := fun v ↦ by
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, hσ_apply, hτ_apply]
    simp; ring
  have hpow : ∀ m : ℕ, (((τ * σ) ^ m) 0).ofLp 1 = (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AffineIsometryEquiv.coe_mul, Function.comp_apply, hτ_σ, ih, Nat.cast_succ]
  let ρ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* (E ≃ᵃⁱ[ℝ] E) :=
    ψ.comp (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)))
  intro hF
  have : DiscreteTopology (Matrix.SpecialLinearGroup (Fin 2) ℤ) := inferInstance
  rw [hasBanachPropertyF_iff] at hF
  obtain ⟨x, hx⟩ := hF ρ (IsStronglyContinuousAffine.of_discreteTopology ρ)
  let m : ℕ := Nat.floor (2 * ‖x‖) + 1
  have hm_gt : 2 * ‖x‖ < (m : ℝ) := by
    dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (2 * ‖x‖)
  have hfix : ρ (ModularGroup.T ^ m) x = x := hx (ModularGroup.T ^ m)
  have hρT : ρ (ModularGroup.T ^ m) = (τ * σ) ^ m := by
    rw [map_pow]; congr 1
  have hdist : ‖((τ * σ) ^ m) 0‖ ≤ 2 * ‖x‖ := by
    calc ‖((τ * σ) ^ m) 0‖ = ‖((τ * σ) ^ m) 0 - ((τ * σ) ^ m) x + x‖ := by
          rw [← hρT, hfix, sub_add_cancel]
      _ ≤ ‖((τ * σ) ^ m) 0 - ((τ * σ) ^ m) x‖ + ‖x‖ := norm_add_le _ _
      _ = ‖(0 : E) - x‖ + ‖x‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, ((τ * σ) ^ m).isometry.dist_eq 0 x]
      _ = 2 * ‖x‖ := by rw [zero_sub, norm_neg, two_mul]
  have hcoord : (m : ℝ) ≤ ‖((τ * σ) ^ m) 0‖ := by
    rw [← hpow m]
    exact (le_abs_self _).trans (PiLp.norm_apply_le (((τ * σ) ^ m) 0) 1)
  linarith

end Witnesses

end BanachPropertyT
