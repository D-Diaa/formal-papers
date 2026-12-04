/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fundamental-Domain Extensions, Compact Fiber Multiplicity, and Right-Translation Continuity

This module develops basic analysis on a strict fundamental domain `F : Set G` for the left
multiplication action of a subgroup `Γ : Subgroup G` on a topological group `G`, meaning
`∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomReturn`: the unique element
  `γ : Γ` translating `x : G` into `F`.
* `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomExt`: the left `Γ`-invariant
  extension of `f : G → α` from `F` to `G`.

## Main results

* `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomReturn_mul_mem`,
  `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomReturn_eq_iff`,
  `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomReturn_mul_left`,
  `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomReturn_eq_one_of_mem`,
  `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomExt_mul_left`,
  `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.fundDomExt_eq_of_mem`,
  `PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity.measurable_fundDomExt`: algebraic
  identities and Borel measurability of the return map and left-invariant extension.
* `exists_tsum_indicator_le_of_isCompact`: uniform compact fiber-multiplicity bound for a discrete
  subgroup `Γ`, without compactness of `F` or local compactness or Hausdorff separation of `G`.
* `lintegral_compact_le_card_fundamentalDomain`: noncompact-safe local `L¹` integral domination on
  compact sets by the fundamental-domain integral.
* `integrableOn_fundDomExt_compact`: local integrability on compact sets of right-shifted extensions
  of `L²(F, μ|_F)` functions when `μ F < ⊤`.
* `eq_of_continuous_leftInv_ae_eq`: uniqueness of continuous left `Γ`-invariant representatives
  modulo `(μ.restrict F)`-a.e. equality.
* `tendsto_symmDiff_rightAct_fundamentalDomain`: strong continuity in measure of the induced
  right-translation fundamental-domain action at `1`.

## References

* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Band 68, Springer-Verlag, Berlin–New York (1972), Chapter I,
  doi:10.1007/978-3-642-86426-1.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, Vol. 140,
  Birkhäuser, Boston (2002), Chapter VIII, doi:10.1007/978-1-4757-2453-0.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, Boca Raton (2016),
  Chapter 2, doi:10.1201/b19172.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Pointwise Topology symmDiff

namespace PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity

section ReturnAndExtension

variable {G : Type*} {α : Type*} [Group G] {Γ : Subgroup G} {F : Set G}

/-- The unique element `γ : Γ` such that `(γ : G) * x ∈ F`, associated to a strict
fundamental domain `F` for left multiplication by `Γ`. -/
@[expose]
def fundDomReturn (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (x : G) : Γ :=
  (hF x).choose

/-- By definition of `fundDomReturn`, `(fundDomReturn hF x : G) * x` lies in `F`. -/
theorem fundDomReturn_mul_mem (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (x : G) :
    ((fundDomReturn hF x : Γ) : G) * x ∈ F :=
  (hF x).choose_spec.1

/-- Characterization of `fundDomReturn hF x = γ` by `(γ : G) * x ∈ F`. -/
theorem fundDomReturn_eq_iff (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) {x : G} {γ : Γ} :
    fundDomReturn hF x = γ ↔ (γ : G) * x ∈ F := by
  constructor
  · rintro rfl
    exact fundDomReturn_mul_mem hF x
  · intro hx
    exact (hF x).choose_spec.2 γ hx |>.symm

/-- Equivariance of `fundDomReturn` under left multiplication by elements of `Γ`. -/
theorem fundDomReturn_mul_left (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (γ : Γ) (x : G) :
    fundDomReturn hF ((γ : G) * x) = fundDomReturn hF x * γ⁻¹ := by
  rw [fundDomReturn_eq_iff]
  simpa [Subgroup.coe_mul, mul_assoc] using fundDomReturn_mul_mem hF x

/-- Elements of `F` have trivial fundamental-domain return coordinate `1`. -/
theorem fundDomReturn_eq_one_of_mem (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) {x : G}
    (hx : x ∈ F) : fundDomReturn hF x = 1 :=
  (fundDomReturn_eq_iff hF).mpr (by simpa using hx)

/-- The canonical left `Γ`-invariant extension of `f : G → α` from a strict fundamental domain
`F` to `G`, defined by `f ((fundDomReturn hF x : G) * x)`. -/
@[expose]
def fundDomExt (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (f : G → α) (x : G) : α :=
  f ((fundDomReturn hF x : G) * x)

/-- Left `Γ`-invariance of `fundDomExt hF f`. -/
@[simp]
theorem fundDomExt_mul_left (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (f : G → α) (γ : Γ)
    (x : G) : fundDomExt hF f ((γ : G) * x) = fundDomExt hF f x := by
  simp [fundDomExt, fundDomReturn_mul_left, Subgroup.coe_mul, mul_assoc]

/-- On `F`, `fundDomExt hF f` agrees with `f`. -/
theorem fundDomExt_eq_of_mem (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (f : G → α) {x : G}
    (hx : x ∈ F) : fundDomExt hF f x = f x := by
  simp [fundDomExt, fundDomReturn_eq_one_of_mem hF hx]

/-- Borel measurability of the left `Γ`-invariant extension `fundDomExt hF f` when `Γ` is
countable and `F` is Borel measurable. -/
theorem measurable_fundDomExt [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace α] [Countable Γ]
    {hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F} (hFm : MeasurableSet F) {f : G → α}
    (hf : Measurable f) : Measurable (fundDomExt hF f) := by
  intro B hB
  have hpre : fundDomExt hF f ⁻¹' B =
      ⋃ γ : Γ, ((fun x : G ↦ (γ : G) * x) ⁻¹' (F ∩ f ⁻¹' B)) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      exact ⟨fundDomReturn hF x, fundDomReturn_mul_mem hF x, hx⟩
    · rintro ⟨γ, hγF, hγB⟩
      have hret : fundDomReturn hF x = γ := (fundDomReturn_eq_iff hF).mpr hγF
      simpa [fundDomExt, hret] using hγB
  rw [hpre]
  exact MeasurableSet.iUnion fun γ : Γ ↦
    (hFm.inter (hf hB)).preimage (continuous_const_mul (γ : G)).measurable

end ReturnAndExtension

section CompactMultiplicity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Uniform compact fiber-multiplicity bound**: if `Γ ≤ G` is a discrete subgroup and `K ⊆ G` is
compact, then the number of `γ : Γ` with `(γ⁻¹ : G) * q ∈ K` is uniformly bounded over all
`q : G`. Does not require compactness of a fundamental domain or local compactness or Hausdorff
separation of `G`. -/
theorem exists_tsum_indicator_le_of_isCompact {Γ : Subgroup G} [DiscreteTopology Γ]
    (K : Set G) (hK : IsCompact K) :
    ∃ M : ℕ, ∀ q : G,
      (∑' γ : Γ, K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q)) ≤ (M : ℝ≥0∞) := by
  classical
  obtain ⟨U, hUo, hUpre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1U : (1 : G) ∈ U := by
    change (1 : Γ) ∈ Subtype.val ⁻¹' U
    simp [hUpre]
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hsub⟩ := isOpen_prod_iff.mp
    (hUo.preimage (continuous_fst.inv.mul continuous_snd)) 1 1 (by simp [h1U])
  let V : Set G := V₁ ∩ V₂
  have hVo : IsOpen V := hV₁.inter hV₂
  have h1V : (1 : G) ∈ V := ⟨h1V₁, h1V₂⟩
  have hVV : ∀ ⦃v₁ v₂ : G⦄, v₁ ∈ V → v₂ ∈ V → v₁⁻¹ * v₂ ∈ U := fun v₁ v₂ hv₁ hv₂ ↦
    @hsub (v₁, v₂) ⟨hv₁.1, hv₂.2⟩
  let W : G → Set G := fun x ↦ (fun y ↦ x⁻¹ * y) ⁻¹' V
  have hWo : ∀ x : G, IsOpen (W x) := fun x ↦ hVo.preimage (continuous_const_mul x⁻¹)
  obtain ⟨s, hs⟩ := (hK.mul hK.inv).elim_finite_subcover W hWo fun x _ ↦
    mem_iUnion.mpr ⟨x, by simpa [W] using h1V⟩
  have hW_uniq : ∀ (x : G) {δ₁ δ₂ : Γ}, (δ₁ : G) ∈ W x → (δ₂ : G) ∈ W x → δ₁ = δ₂ := by
    intro x δ₁ δ₂ hδ₁ hδ₂
    have hmemU : ((δ₁⁻¹ * δ₂ : Γ) : G) ∈ U := by
      have hmul : (x⁻¹ * (δ₁ : G))⁻¹ * (x⁻¹ * (δ₂ : G)) ∈ U := hVV hδ₁ hδ₂
      simpa [mul_assoc, Subgroup.coe_mul] using hmul
    have hmemPre : δ₁⁻¹ * δ₂ ∈ Subtype.val ⁻¹' U := hmemU
    rw [hUpre, mem_singleton_iff] at hmemPre
    exact eq_of_inv_mul_eq_one hmemPre
  refine ⟨s.card, fun q ↦ ?_⟩
  let S : Set Γ := {γ : Γ | (γ⁻¹ : G) * q ∈ K}
  by_cases hS : S.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hS
    have hmap_mem : ∀ γ ∈ S, ∃ x ∈ s, ((γ⁻¹ * γ₀ : Γ) : G) ∈ W x := fun γ hγ ↦ by
      have hprod : ((γ⁻¹ : G) * q) * ((γ₀⁻¹ : G) * q)⁻¹ ∈ K * K⁻¹ :=
        Set.mul_mem_mul hγ (Set.inv_mem_inv.mpr hγ₀)
      have heq : ((γ⁻¹ * γ₀ : Γ) : G) = ((γ⁻¹ : G) * q) * ((γ₀⁻¹ : G) * q)⁻¹ := by
        simp [Subgroup.coe_mul, mul_assoc]
      rw [heq]
      have hx := hs hprod
      simpa only [mem_iUnion, exists_prop] using hx
    let φ : S → s := fun γ ↦
      ⟨(hmap_mem γ.1 γ.2).choose, (hmap_mem γ.1 γ.2).choose_spec.1⟩
    have hφ_inj : Function.Injective φ := fun γ₁ γ₂ hφeq ↦ by
      have hx₁ := (hmap_mem γ₁.1 γ₁.2).choose_spec.2
      have hx₂ := (hmap_mem γ₂.1 γ₂.2).choose_spec.2
      have hx_eq : (hmap_mem γ₁.1 γ₁.2).choose = (hmap_mem γ₂.1 γ₂.2).choose :=
        congrArg Subtype.val hφeq
      rw [← hx_eq] at hx₂
      have hprod_eq : γ₁.1⁻¹ * γ₀ = γ₂.1⁻¹ * γ₀ :=
        hW_uniq (hmap_mem γ₁.1 γ₁.2).choose hx₁ hx₂
      exact Subtype.ext (inv_injective (mul_right_cancel hprod_eq))
    have hS_fin : S.Finite := Finite.of_injective φ hφ_inj
    let _ : Fintype S := hS_fin.fintype
    have hcard : Fintype.card S ≤ s.card := by
      simpa using Fintype.card_le_of_injective φ hφ_inj
    let t : Finset Γ := hS_fin.toFinset
    have ht_card : t.card ≤ s.card := by
      simpa [t, Set.toFinset_card] using hcard
    rw [tsum_eq_sum (s := t) (fun γ hγ ↦ by
      have hγS : (γ⁻¹ : G) * q ∉ K := by simpa [t, S] using hγ
      exact Set.indicator_of_notMem hγS _)]
    calc
      ∑ γ ∈ t, K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q)
          ≤ ∑ _γ ∈ t, (1 : ℝ≥0∞) := Finset.sum_le_sum fun γ _ ↦ indicator_le (fun _ _ ↦ le_rfl) _
      _ = (t.card : ℝ≥0∞) := by simp
      _ ≤ (s.card : ℝ≥0∞) := by exact_mod_cast ht_card
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hzero : ∀ γ : Γ, K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q) = 0 := fun γ ↦ by
      have hγ : (γ⁻¹ : G) * q ∉ K := by
        change γ ∉ S
        simp [hS]
      exact Set.indicator_of_notMem hγ _
    simp [hzero]

/-- **Noncompact-safe local `L¹` bound**: for a countable discrete subgroup `Γ ≤ G` and a Borel
strict fundamental domain `F` (not assumed compact or finite-measure), the `lintegral` over any
compact set `K` of any measurable left `Γ`-invariant function `g : G → ℝ≥0∞` is bounded by a
universal constant `M : ℕ` (depending only on `K` and `Γ`) times `∫⁻ q in F, g q ∂μ`. -/
theorem lintegral_compact_le_card_fundamentalDomain [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] {Γ : Subgroup G} [DiscreteTopology Γ]
    [Countable Γ] {F : Set G} (hFm : MeasurableSet F)
    (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F) (K : Set G) (hK : IsCompact K) :
    ∃ M : ℕ, ∀ (g : G → ℝ≥0∞), Measurable g → (∀ (γ : Γ) (x : G), g ((γ : G) * x) = g x) →
      ∫⁻ x in K, g x ∂μ ≤ (M : ℝ≥0∞) * ∫⁻ q in F, g q ∂μ := by
  obtain ⟨M, hM⟩ := exists_tsum_indicator_le_of_isCompact (Γ := Γ) K hK
  refine ⟨M, fun g hg hginv ↦ ?_⟩
  let E : Γ → Set G := fun γ ↦ (fun x : G ↦ (γ : G) * x) ⁻¹' F
  have hEm : ∀ γ : Γ, MeasurableSet (E γ) := fun γ ↦
    hFm.preimage (continuous_const_mul (γ : G)).measurable
  have hEdisj : Pairwise (Disjoint on E) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ((hF x).unique hx₁ hx₂)
  have hEcov : (⋃ γ : Γ, E γ) = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, E]
    exact (hF x).exists
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKE_disj : Pairwise (Disjoint on fun γ : Γ ↦ K ∩ E γ) := fun γ₁ γ₂ hne ↦
    (hEdisj hne).mono inter_subset_right inter_subset_right
  have hK_eq : K = ⋃ γ : Γ, K ∩ E γ := by
    rw [← inter_iUnion, hEcov, inter_univ]
  have hlhs : ∫⁻ x in K, g x ∂μ =
      ∑' γ : Γ, ∫⁻ x in E γ, K.indicator g x ∂μ := by
    conv_lhs => rw [hK_eq]
    rw [lintegral_iUnion (fun γ ↦ hKm.inter (hEm γ)) hKE_disj]
    refine tsum_congr fun γ ↦ ?_
    rw [← lintegral_indicator (hKm.inter (hEm γ)), ← lintegral_indicator (hEm γ)]
    congr 1
    ext x
    by_cases hxK : x ∈ K <;> by_cases hxE : x ∈ E γ <;> simp [hxK, hxE]
  have hterm : ∀ γ : Γ, ∫⁻ x in E γ, K.indicator g x ∂μ =
      ∫⁻ q in F, (K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q)) * g q ∂μ := fun γ ↦ by
    rw [← lintegral_indicator (hEm γ), ← lintegral_mul_left_eq_self _ (γ⁻¹ : G),
      ← lintegral_indicator hFm]
    congr 1
    ext q
    have hmem : (γ⁻¹ : G) * q ∈ E γ ↔ q ∈ F := by
      simp [E]
    by_cases hqF : q ∈ F
    · have hqE : (γ⁻¹ : G) * q ∈ E γ := hmem.mpr hqF
      simp only [Set.indicator_of_mem hqE, Set.indicator_of_mem hqF]
      by_cases hqK : (γ⁻¹ : G) * q ∈ K
      · simp [Set.indicator_of_mem hqK, ← hginv γ⁻¹ q]
      · simp [Set.indicator_of_notMem hqK]
    · have hqE : (γ⁻¹ : G) * q ∉ E γ := fun h ↦ hqF (hmem.mp h)
      simp [Set.indicator_of_notMem hqE, Set.indicator_of_notMem hqF]
  rw [hlhs]
  simp_rw [hterm]
  have hmeas_term : ∀ γ : Γ, Measurable
      (fun q : G ↦ K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q) * g q) := fun γ ↦
    ((measurable_const.indicator hKm).comp (continuous_const_mul (γ⁻¹ : G)).measurable).mul hg
  rw [← lintegral_tsum fun γ ↦ (hmeas_term γ).aemeasurable]
  calc
    ∫⁻ q in F, (∑' γ : Γ, K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q) * g q) ∂μ
        = ∫⁻ q in F, (∑' γ : Γ, K.indicator (1 : G → ℝ≥0∞) ((γ⁻¹ : G) * q)) * g q ∂μ := by
          refine setLIntegral_congr_fun hFm fun q _ ↦ ?_
          rw [ENNReal.tsum_mul_right]
    _ ≤ ∫⁻ q in F, (M : ℝ≥0∞) * g q ∂μ :=
          lintegral_mono fun q ↦ mul_le_mul_left (hM q) (g q)
    _ = (M : ℝ≥0∞) * ∫⁻ q in F, g q ∂μ := lintegral_const_mul _ hg

/-- **Local integrability of right-shifted `L²` fundamental-domain extensions**: when `μ F < ⊤`,
for every `z : Lp ℝ 2 (μ.restrict F)`, `g : G`, and compact `K ⊆ G`, the function
`h ↦ fundDomExt hF z (g * h)` is `IntegrableOn` `K` with respect to `μ`. -/
theorem integrableOn_fundDomExt_compact [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] [Countable Γ]
    {F : Set G} (hFm : MeasurableSet F) (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F)
    (hfin : μ F < ⊤) (z : Lp ℝ 2 (μ.restrict F)) (g : G) (K : Set G) (hK : IsCompact K) :
    IntegrableOn (fun h : G ↦ fundDomExt hF z (g * h)) K μ := by
  have hz_aesm : AEStronglyMeasurable z (μ.restrict F) := Lp.aestronglyMeasurable z
  let z₀ : G → ℝ := hz_aesm.mk z
  have hz₀_meas : Measurable z₀ := hz_aesm.stronglyMeasurable_mk.measurable
  have hz_eq : (z : G → ℝ) =ᵐ[μ.restrict F] z₀ := hz_aesm.ae_eq_mk
  have hnullF : μ ({q : G | (z : G → ℝ) q ≠ z₀ q} ∩ F) = 0 := by
    rw [← Measure.restrict_apply' hFm, ← ae_iff]
    exact hz_eq
  obtain ⟨N, hN_sub, hNm, hN_zero⟩ :
      ∃ N : Set G, {q : G | (z : G → ℝ) q ≠ z₀ q} ∩ F ⊆ N ∧ MeasurableSet N ∧ μ N = 0 :=
    ⟨toMeasurable μ ({q : G | (z : G → ℝ) q ≠ z₀ q} ∩ F),
      subset_toMeasurable _ _, measurableSet_toMeasurable _ _, by simp [hnullF]⟩
  have hnull_shift :
      ∀ᵐ h : G ∂μ, fundDomExt hF z (g * h) = fundDomExt hF z₀ (g * h) := by
    let Bad : Set G := ⋃ γ : Γ, (fun x : G ↦ (γ : G) * x) ⁻¹' N
    have hBad_null : μ Bad = 0 := by
      refine measure_iUnion_null fun γ : Γ ↦ ?_
      have hmp := measurePreserving_mul_left μ (γ : G)
      rw [hmp.measure_preimage hNm.nullMeasurableSet, hN_zero]
    have hBad_meas : MeasurableSet Bad :=
      MeasurableSet.iUnion fun γ : Γ ↦ hNm.preimage (continuous_const_mul (γ : G)).measurable
    have hBad_pre_null : μ ((fun h : G ↦ g * h) ⁻¹' Bad) = 0 := by
      have hmp := measurePreserving_mul_left μ g
      rw [hmp.measure_preimage hBad_meas.nullMeasurableSet, hBad_null]
    rw [ae_iff]
    refine measure_mono_null (fun h hh ↦ ?_) hBad_pre_null
    simp only [mem_preimage, mem_iUnion, Bad]
    refine ⟨fundDomReturn hF (g * h), hN_sub ⟨?_, fundDomReturn_mul_mem hF (g * h)⟩⟩
    intro hzeq
    exact hh hzeq
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hint_z₀ : IntegrableOn (fun h : G ↦ fundDomExt hF z₀ (g * h)) K μ := by
    have hext_meas : Measurable (fundDomExt hF z₀) :=
      measurable_fundDomExt (hF := hF) hFm hz₀_meas
    have hcomp_meas : Measurable (fun h : G ↦ fundDomExt hF z₀ (g * h)) :=
      hext_meas.comp (continuous_const_mul g).measurable
    refine ⟨hcomp_meas.aestronglyMeasurable, ?_⟩
    have hK'_cpt : IsCompact ((fun h : G ↦ g * h) '' K) :=
      hK.image (continuous_const_mul g)
    obtain ⟨M, hM⟩ := lintegral_compact_le_card_fundamentalDomain (Γ := Γ) μ hFm hF
      ((fun h : G ↦ g * h) '' K) hK'_cpt
    have hnorm_meas : Measurable (fun x : G ↦ ‖fundDomExt hF z₀ x‖ₑ) :=
      hext_meas.eNorm
    have hnorm_inv : ∀ (γ : Γ) (x : G),
        ‖fundDomExt hF z₀ ((γ : G) * x)‖ₑ = ‖fundDomExt hF z₀ x‖ₑ := fun γ x ↦ by
      rw [fundDomExt_mul_left]
    have hbound := hM (fun x : G ↦ ‖fundDomExt hF z₀ x‖ₑ) hnorm_meas hnorm_inv
    have hlhs : ∫⁻ h in K, ‖fundDomExt hF z₀ (g * h)‖ₑ ∂μ =
        ∫⁻ x in (fun h : G ↦ g * h) '' K, ‖fundDomExt hF z₀ x‖ₑ ∂μ := by
      rw [← lintegral_indicator hKm, ← lintegral_indicator (hK'_cpt.isClosed.measurableSet)]
      conv_rhs => rw [← lintegral_mul_left_eq_self _ g]
      congr 1
      ext x
      by_cases hx : x ∈ K <;> simp [hx]
    have hrhs : ∫⁻ q in F, ‖fundDomExt hF z₀ q‖ₑ ∂μ = ∫⁻ q in F, ‖(z : G → ℝ) q‖ₑ ∂μ := by
      calc
        ∫⁻ q in F, ‖fundDomExt hF z₀ q‖ₑ ∂μ
            = ∫⁻ q in F, ‖z₀ q‖ₑ ∂μ := setLIntegral_congr_fun hFm fun q hq ↦ by
              rw [fundDomExt_eq_of_mem hF z₀ hq]
        _ = ∫⁻ q in F, ‖(z : G → ℝ) q‖ₑ ∂μ := by
              refine lintegral_congr_ae ?_
              filter_upwards [hz_eq.symm] with q hq
              rw [hq]
    have : IsFiniteMeasure (μ.restrict F) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    have hz_int : Integrable (z : G → ℝ) (μ.restrict F) :=
      (Lp.memLp z).integrable (by norm_num)
    have hfin_F : ∫⁻ q in F, ‖(z : G → ℝ) q‖ₑ ∂μ < ⊤ := hz_int.hasFiniteIntegral
    calc
      ∫⁻ h in K, ‖fundDomExt hF z₀ (g * h)‖ₑ ∂μ
          = ∫⁻ x in (fun h : G ↦ g * h) '' K, ‖fundDomExt hF z₀ x‖ₑ ∂μ := hlhs
      _ ≤ (M : ℝ≥0∞) * ∫⁻ q in F, ‖fundDomExt hF z₀ q‖ₑ ∂μ := hbound
      _ = (M : ℝ≥0∞) * ∫⁻ q in F, ‖(z : G → ℝ) q‖ₑ ∂μ := by rw [hrhs]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) hfin_F
  exact hint_z₀.integrable.congr (EventuallyEq.symm (hnull_shift.filter_mono ae_restrict_le))

end CompactMultiplicity

section UniquenessAndContinuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Uniqueness of continuous left-invariant representatives**: two continuous left `Γ`-invariant
functions `f₁, f₂ : G → ℝ` that agree `(μ.restrict F)`-a.e. on a Borel strict fundamental domain `F`
must be equal everywhere on `G`, provided `μ` is left-invariant, strictly positive on nonempty open
sets, and `Γ` is countable. -/
theorem eq_of_continuous_leftInv_ae_eq [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {Γ : Subgroup G} [Countable Γ]
    {F : Set G} (hFm : MeasurableSet F) (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F)
    {f₁ f₂ : G → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hinv₁ : ∀ (γ : Γ) (x : G), f₁ ((γ : G) * x) = f₁ x)
    (hinv₂ : ∀ (γ : Γ) (x : G), f₂ ((γ : G) * x) = f₂ x)
    (hae : f₁ =ᵐ[μ.restrict F] f₂) : f₁ = f₂ := by
  let S : Set G := {x : G | f₁ x ≠ f₂ x}
  have hS_open : IsOpen S := (isClosed_eq h₁ h₂).isOpen_compl
  have hF_null : μ (S ∩ F) = 0 := by
    rw [← Measure.restrict_apply' hFm, ← ae_iff]
    exact hae
  have hS_eq : S = ⋃ γ : Γ, (fun x : G ↦ (γ : G) * x) ⁻¹' (S ∩ F) := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_inter_iff, mem_ofPred_eq, S]
    constructor
    · intro hx
      obtain ⟨γ, hγF⟩ := (hF x).exists
      refine ⟨γ, ?_, hγF⟩
      simpa [hinv₁ γ x, hinv₂ γ x] using hx
    · rintro ⟨γ, hγS, -⟩
      simpa [hinv₁ γ x, hinv₂ γ x] using hγS
  have hS_null : μ S = 0 := by
    rw [hS_eq]
    refine measure_iUnion_null fun γ : Γ ↦ ?_
    have hmp := measurePreserving_mul_left μ (γ : G)
    rw [hmp.measure_preimage (hS_open.measurableSet.inter hFm).nullMeasurableSet, hF_null]
  have hS_empty : S = ∅ := (hS_open.measure_eq_zero_iff μ).mp hS_null
  ext x
  by_contra hx
  have hxS : x ∈ S := hx
  rw [hS_empty] at hxS
  exact hxS

/-- **Strong continuity of the right-translation fundamental-domain action**: if `μ` is a
right-invariant Haar measure that is inner regular on finite-measure Borel sets, `Γ` is countable,
and `F` is a finite-volume Borel strict fundamental domain, then for every measurable `A ⊆ F`, the
symmetric-difference measure
`(μ.restrict F) (((fun q ↦ (fundDomReturn hF (q * g) : G) * (q * g)) ⁻¹' A) ∆ A)`
tends to `0` as `g → 1`. -/
theorem tendsto_symmDiff_rightAct_fundamentalDomain [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [μ.InnerRegularCompactLTTop] {Γ : Subgroup G} [Countable Γ]
    {F : Set G} (hFm : MeasurableSet F) (hF : ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ F)
    (hfin : μ F < ⊤) {A : Set G} (hA : MeasurableSet A) (hAF : A ⊆ F) :
    Tendsto
      (fun g : G ↦
        (μ.restrict F) (((fun q ↦ (fundDomReturn hF (q * g) : G) * (q * g)) ⁻¹' A) ∆ A))
      (𝓝 1) (𝓝 0) := by
  let Atilde : Set G := ⋃ γ : Γ, (fun x : G ↦ (γ : G) * x) ⁻¹' A
  have hAtilde_meas : MeasurableSet Atilde :=
    MeasurableSet.iUnion fun γ : Γ ↦ hA.preimage (continuous_const_mul (γ : G)).measurable
  have hF_inter_Atilde : F ∩ Atilde = A := by
    ext q
    simp only [mem_inter_iff, mem_iUnion, mem_preimage, Atilde]
    constructor
    · rintro ⟨hqF, γ, hγqA⟩
      have hret1 : fundDomReturn hF q = 1 := fundDomReturn_eq_one_of_mem hF hqF
      have hretγ : fundDomReturn hF q = γ := (fundDomReturn_eq_iff hF).mpr (hAF hγqA)
      have h1γ : γ = 1 := hretγ.symm.trans hret1
      simpa [h1γ] using hγqA
    · intro hqA
      exact ⟨hAF hqA, 1, by simpa using hqA⟩
  have hpre_eq : ∀ g : G,
      (fun q ↦ (fundDomReturn hF (q * g) : G) * (q * g)) ⁻¹' A =
        (fun q ↦ q * g) ⁻¹' Atilde := fun g ↦ by
    ext q
    simp only [mem_preimage, mem_iUnion, Atilde]
    constructor
    · intro hq
      exact ⟨fundDomReturn hF (q * g), hq⟩
    · rintro ⟨γ, hγ⟩
      have hret : fundDomReturn hF (q * g) = γ := (fundDomReturn_eq_iff hF).mpr (hAF hγ)
      simpa [hret] using hγ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by simp)) one_pos
  have hδ_ne_top : δ ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne
  obtain ⟨K₀, hK₀F, hK₀_cpt, -, hFK₀⟩ :=
    hFm.exists_isCompact_isClosed_sdiff_lt hfin.ne hδ_pos.ne'
  obtain ⟨K₁, hK₁_cpt, hK₁_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have h1K₁ : (1 : G) ∈ K₁ := mem_of_mem_nhds hK₁_nhds
  have hK₀₁_cpt : IsCompact (K₀ * K₁) := hK₀_cpt.mul hK₁_cpt
  have hK₀₁_meas : MeasurableSet (K₀ * K₁) := hK₀₁_cpt.isClosed.measurableSet
  have hK₀₁_fin : μ (K₀ * K₁) < ⊤ := hK₀₁_cpt.measure_lt_top
  let B : Set G := Atilde ∩ (K₀ * K₁)
  have hB_meas : MeasurableSet B := hAtilde_meas.inter hK₀₁_meas
  have hB_ne_top : μ B ≠ ⊤ := (measure_mono inter_subset_right |>.trans_lt hK₀₁_fin).ne
  let φ : G → C(G, G) := fun g ↦ ⟨fun q ↦ q * g, continuous_mul_const g⟩
  have hφ_cont : Continuous φ :=
    ContinuousMap.continuous_of_continuous_uncurry φ (continuous_snd.mul continuous_fst)
  have hsymm : Tendsto (fun g : G ↦ μ (((· * g) ⁻¹' B) ∆ B)) (𝓝 1) (𝓝 0) := by
    have h1 := tendsto_measure_symmDiff_preimage_nhds_zero (μ := μ) (ν := μ)
      (f := φ) (g := φ 1) (hφ_cont.tendsto 1)
      (Eventually.of_forall fun g ↦ measurePreserving_mul_right μ g)
      (measurePreserving_mul_right μ 1) hB_meas.nullMeasurableSet hB_ne_top
    refine h1.congr fun g ↦ ?_
    have h1pre : (φ 1 : G → G) ⁻¹' B = B := by ext q; simp [φ]
    rw [h1pre]
    rfl
  have hsymm_ev := (ENNReal.tendsto_nhds_zero.mp hsymm) δ hδ_pos
  filter_upwards [hK₁_nhds, hsymm_ev] with g hgK₁ hgsymm
  rw [Measure.restrict_apply' hFm, hpre_eq g]
  have hsub : (((fun q ↦ q * g) ⁻¹' Atilde) ∆ A) ∩ F ⊆
      (((· * g) ⁻¹' B) ∆ B) ∪ (F \ K₀) := by
    intro q ⟨hq_symm, hqF⟩
    by_cases hqK₀ : q ∈ K₀
    · left
      have hqg_prod : q * g ∈ K₀ * K₁ := Set.mul_mem_mul hqK₀ hgK₁
      have hq_prod : q ∈ K₀ * K₁ := by simpa using Set.mul_mem_mul hqK₀ h1K₁
      have hA_iff : q ∈ A ↔ q ∈ B := by
        have h1 : q ∈ A ↔ q ∈ Atilde := by
          have := Set.ext_iff.mp hF_inter_Atilde q
          simpa [hqF] using this.symm
        simpa [B, hq_prod] using h1
      have hpre_iff : q ∈ (fun x ↦ x * g) ⁻¹' Atilde ↔ q ∈ (· * g) ⁻¹' B := by
        simp [B, hqg_prod]
      rcases hq_symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hpre_iff.mp h1, fun h ↦ h2 (hA_iff.mpr h)⟩
      · exact Or.inr ⟨hA_iff.mp h1, fun h ↦ h2 (hpre_iff.mpr h)⟩
    · right
      exact ⟨hqF, hqK₀⟩
  calc
    μ ((((fun q ↦ q * g) ⁻¹' Atilde) ∆ A) ∩ F)
        ≤ μ ((((· * g) ⁻¹' B) ∆ B) ∪ (F \ K₀)) := measure_mono hsub
    _ ≤ μ (((· * g) ⁻¹' B) ∆ B) + μ (F \ K₀) := measure_union_le _ _
    _ ≤ δ + μ (F \ K₀) := add_le_add hgsymm le_rfl
    _ ≤ δ + δ := add_le_add le_rfl hFK₀.le
    _ ≤ ε := by
      have h2δ : δ + δ ≤ ε := by
        have hle : δ ≤ ε / 2 := min_le_left _ _
        calc
          δ + δ ≤ ε / 2 + ε / 2 := add_le_add hle hle
          _ = ε := ENNReal.add_halves ε
      exact h2δ

end UniquenessAndContinuity

section Witness

private example :
    ∃ (Γ : Subgroup (Multiplicative ℝ)) (F : Set (Multiplicative ℝ)),
      DiscreteTopology Γ ∧ Countable Γ ∧ MeasurableSet F ∧
        ∀ x : Multiplicative ℝ, ∃! γ : Γ, (γ : Multiplicative ℝ) * x ∈ F := by
  let Γ : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  let F : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1
  have hdisc : DiscreteTopology Γ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro γ
    rw [isOpen_induced_iff]
    refine ⟨Multiplicative.toAdd ⁻¹' Ioo (Multiplicative.toAdd (γ : Multiplicative ℝ) - 1)
      (Multiplicative.toAdd (γ : Multiplicative ℝ) + 1),
      isOpen_Ioo.preimage Homeomorph.ofAdd.symm.continuous, ?_⟩
    ext δ
    simp only [mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.ext_iff]
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp γ.2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp δ.2
    have hγ : Multiplicative.toAdd (γ : Multiplicative ℝ) = (n : ℝ) := by
      simp [← hn]
    have hδ : Multiplicative.toAdd (δ : Multiplicative ℝ) = (m : ℝ) := by
      simp [← hm]
    rw [hγ, hδ]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hmn : m = n := by
        have hlt1 : n - 1 < m := by exact_mod_cast hlo
        have hlt2 : m < n + 1 := by exact_mod_cast hhi
        omega
      rw [← hn, ← hm, hmn]
    · intro hdeq
      have hmeq : (m : ℝ) = (n : ℝ) := by
        rw [← hγ, ← hδ, hdeq]
      rw [hmeq]
      exact ⟨by linarith, by linarith⟩
  have hcount : Countable Γ := inferInstance
  have hFm : MeasurableSet F :=
    measurableSet_Ico.preimage Homeomorph.ofAdd.symm.continuous.measurable
  have hF : ∀ x : Multiplicative ℝ, ∃! γ : Γ, (γ : Multiplicative ℝ) * x ∈ F := fun x ↦ by
    let k : ℤ := -⌊Multiplicative.toAdd x⌋
    refine ⟨⟨Multiplicative.ofAdd (k : ℝ),
      Subgroup.mem_zpowers_iff.mpr ⟨k, by simp [← ofAdd_zsmul]⟩⟩, ?_, ?_⟩
    · change (k : ℝ) + Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1
      have h1 : (⌊Multiplicative.toAdd x⌋ : ℝ) ≤ Multiplicative.toAdd x := Int.floor_le _
      have h2 : Multiplicative.toAdd x < (⌊Multiplicative.toAdd x⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      simp only [k, Int.cast_neg, mem_Ico]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨y, hy⟩ hyF
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hym : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℝ)) ^ m) = (m : ℝ) := by
        simp
      have hyF' : (m : ℝ) + Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1 := by
        simpa [F, hym] using hyF
      have h1 : (-m : ℝ) ≤ Multiplicative.toAdd x := by linarith [hyF'.1]
      have h2 : Multiplicative.toAdd x < (-m : ℝ) + 1 := by linarith [hyF'.2]
      have hm_eq : m = k := by
        have hfloor : ⌊Multiplicative.toAdd x⌋ = -m :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        omega
      ext
      simp [k, ← hm_eq, ← ofAdd_zsmul]
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  have hK_cpt : IsCompact (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1) :=
    Homeomorph.ofAdd.symm.isCompact_preimage.mpr isCompact_Icc
  have hfin : μ F < ⊤ :=
    (measure_mono (Set.preimage_mono Ico_subset_Icc_self)).trans_lt hK_cpt.measure_lt_top
  have _ := exists_tsum_indicator_le_of_isCompact (Γ := Γ)
    (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1) hK_cpt
  have _ := lintegral_compact_le_card_fundamentalDomain (Γ := Γ) μ hFm hF
    (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1) hK_cpt
  have _ := integrableOn_fundDomExt_compact (Γ := Γ) μ hFm hF hfin
    (0 : Lp ℝ 2 (μ.restrict F)) 1 (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1) hK_cpt
  have _ := eq_of_continuous_leftInv_ae_eq (Γ := Γ) μ hFm hF
    (f₁ := fun _ ↦ (0 : ℝ)) (f₂ := fun _ ↦ (0 : ℝ)) continuous_const continuous_const
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) EventuallyEq.rfl
  have _ := tendsto_symmDiff_rightAct_fundamentalDomain (Γ := Γ) μ hFm hF hfin
    hFm (Subset.refl F)
  exact ⟨Γ, F, hdisc, hcount, hFm, hF⟩

end Witness

end PaperLib.MeasureTheory.Group.FundamentalDomainMultiplicity
