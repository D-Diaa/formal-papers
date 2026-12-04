/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual

import PaperLib.Analysis.Fourier.PontryaginTopology
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Pontryagin.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

/-!
# Character Separation and Pontryagin Bidual Embedding

For any Hausdorff locally compact abelian group $G$ (with no second-countability, metrizability,
or measurability assumptions in the signatures), this module establishes:

1. **Closedness of locally compact subgroups**: any subgroup $H \le G$ of a Hausdorff topological
   group that is locally compact in the subspace topology is closed in $G$
   (`Subgroup.isClosed_of_locallyCompactSpace`).
2. **Character separation**: for every $g \ne 1$ in a Hausdorff locally compact abelian group $G$,
   there exists a continuous character $\chi \in \widehat{G}$ with $\chi(g) \ne 1$
   (`PontryaginDual.exists_character_ne_one`).
3. **Pontryagin bidual evaluation map**: the canonical continuous group homomorphism
   `PontryaginDual.bidualHom G : G →ₜ* PontryaginDual (PontryaginDual G)` is an injective
   topological embedding with closed range (`PontryaginDual.bidualHom_injective`,
   `PontryaginDual.isInducing_bidualHom`, `PontryaginDual.isEmbedding_bidualHom`,
   `PontryaginDual.isClosed_range_bidualHom`).

The proofs of character separation and the topological embedding proceed via the strongly
continuous unitary left regular representation on $L^2(G, \mu_{\mathrm{Haar}})$ (equipped locally
with the Borel $\sigma$-algebra) and the cyclic Stone–Naimark–Ambrose–Godement spectral measure on
$\widehat{G}$ provided by `ContRepresentation.exists_pontryaginMeasureTransform_eq_inner`.

## Main declarations

* `Subgroup.isClosed_of_locallyCompactSpace`: a locally compact subgroup of a Hausdorff
  topological group is closed.
* `PontryaginDual.exists_character_ne_one`: continuous characters separate points from `1` in any
  Hausdorff locally compact abelian group.
* `PontryaginDual.bidualHom`, `PontryaginDual.bidualHom_def`, `PontryaginDual.bidualHom_apply`:
  canonical continuous homomorphism from a weakly locally compact topological monoid into its
  Pontryagin bidual.
* `PontryaginDual.isInducing_bidualHom`: `bidualHom` is topologically inducing on any locally
  compact abelian group.
* `PontryaginDual.bidualHom_injective`: injectivity of `PontryaginDual.bidualHom` on any Hausdorff
  locally compact abelian group.
* `PontryaginDual.isEmbedding_bidualHom`: `bidualHom` is a topological embedding on any Hausdorff
  locally compact abelian group.
* `PontryaginDual.isClosed_range_bidualHom`: the image of `bidualHom` is closed in the bidual on any
  Hausdorff locally compact abelian group.
* `PontryaginDual.exists_character_ne_one_circle`,
  `PontryaginDual.isEmbedding_bidualHom_multiplicativeReal`: concrete nontrivial witnesses on
  `Circle` and `Multiplicative ℝ`.

## Source correspondence

* Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., §§2.1, 4.2, 4.3;
  Rudin, *Fourier Analysis on Groups*, §§1.5, 1.7.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise

namespace Subgroup

/-- A locally compact subgroup of a Hausdorff topological group is closed. -/
theorem isClosed_of_locallyCompactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [LocallyCompactSpace H] :
    IsClosed (H : Set G) := by
  rw [← closure_subset_iff_isClosed]
  obtain ⟨C₀, hC₀_comp, hC₀_nhds⟩ := exists_compact_mem_nhds (1 : H)
  let C : Set G := Subtype.val '' C₀
  have hC_comp : IsCompact C := hC₀_comp.image continuous_subtype_val
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_sub : C ⊆ (H : Set G) := by
    rintro _ ⟨h, -, rfl⟩
    exact h.2
  rw [nhds_induced] at hC₀_nhds
  obtain ⟨U₀, hU₀_nhds, hU₀_sub⟩ := Filter.mem_comap.mp hC₀_nhds
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hU₀_nhds
  have hHU : (H : Set G) ∩ U ⊆ C := by
    intro y ⟨hyH, hyU⟩
    exact ⟨⟨y, hyH⟩, hU₀_sub (hU_sub hyU), rfl⟩
  intro x hx
  have hcont : ContinuousAt (fun p : G × G ↦ p.1⁻¹ * p.2) (x, x) :=
    continuousAt_fst.inv.mul continuousAt_snd
  have hmem_prod : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 (x, x) :=
    hcont (hU_open.mem_nhds (by simpa using h1U))
  rw [nhds_prod_eq, mem_prod_self_iff] at hmem_prod
  obtain ⟨W₀, hW₀_nhds, hW₀_sub⟩ := hmem_prod
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.mp hW₀_nhds
  obtain ⟨h₀, hh₀W, hh₀H⟩ := mem_closure_iff.mp hx W hW_open hxW
  have hmul_sub : (h₀⁻¹ * ·) '' ((H : Set G) ∩ W) ⊆ C := by
    rintro _ ⟨y, ⟨hyH, hyW⟩, rfl⟩
    refine hHU ⟨H.mul_mem (H.inv_mem hh₀H) hyH, ?_⟩
    exact hW₀_sub (Set.mk_mem_prod (hW_sub hh₀W) (hW_sub hyW))
  have hx_cl : x ∈ _root_.closure ((H : Set G) ∩ W) := by
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, hyO, hyH⟩ := mem_closure_iff.mp hx (O ∩ W) (hO.inter hW_open) ⟨hxO, hxW⟩
    exact ⟨y, hyO.1, hyH, hyO.2⟩
  have hmem_clC : h₀⁻¹ * x ∈ _root_.closure C :=
    _root_.closure_mono hmul_sub
      (image_closure_subset_closure_image (continuous_const_mul h₀⁻¹) ⟨x, hx_cl, rfl⟩)
  rw [hC_closed.closure_eq] at hmem_clC
  have hprod : h₀ * (h₀⁻¹ * x) ∈ (H : Set G) := H.mul_mem hh₀H (hC_sub hmem_clC)
  simpa using hprod

end Subgroup

namespace PontryaginDual

/-- Auxiliary continuous homomorphism `Multiplicative (Additive G) →ₜ* G`. -/
private def mulAddToHom (G : Type*) [CommGroup G] [TopologicalSpace G] :
    Multiplicative (Additive G) →ₜ* G where
  toFun x := x.toAdd.toMul
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id

/-- Auxiliary continuous homomorphism `G →ₜ* Multiplicative (Additive G)`. -/
private def mulAddOfHom (G : Type*) [CommGroup G] [TopologicalSpace G] :
    G →ₜ* Multiplicative (Additive G) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul x)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id

section SpectralHelper

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Auxiliary lemma: for any Haar measure `m` and open neighborhood `V` of `1`, there exists
`f ∈ L²(m)` with positive squared norm whose left regular matrix coefficient
`g ↦ ⟪f, m.leftRegular ℂ ℂ 2 g f⟫_ℂ` vanishes outside `V * V⁻¹`. -/
private theorem exists_bump_L2_matrix_coeff [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] {V : Set G} (hV_open : IsOpen V) (h1V : (1 : G) ∈ V) :
    ∃ f : Lp ℂ 2 m,
      (∃ r : ℝ, 0 < r ∧ ⟪f, f⟫_ℂ = (r : ℂ)) ∧
      ∀ g : G, g ∉ V * V⁻¹ → ⟪f, m.leftRegular ℂ ℂ 2 g f⟫_ℂ = 0 := by
  obtain ⟨φ, hφ_one, hφ_zero, hφ_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G)))
      hV_open.isClosed_compl (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr h1V))
  let ψ : G → ℂ := fun x ↦ (φ x : ℂ)
  have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp φ.continuous
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp ?_
    intro x hx
    exact subset_tsupport φ (by simpa [ψ] using hx)
  have hψ_memLp : MemLp ψ 2 m := hψ_cont.memLp_of_hasCompactSupport hψ_supp
  let f : Lp ℂ 2 m := hψ_memLp.toLp ψ
  have hf_ae : (f : G → ℂ) =ᵐ[m] ψ := hψ_memLp.coeFn_toLp
  have hφ2_cont : Continuous (fun x ↦ (φ x) ^ 2) := φ.continuous.pow 2
  have hφ2_supp : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx ↦
      subset_tsupport φ (by simpa [sq_eq_zero_iff] using hx)
  have hφ2_int : Integrable (fun x ↦ (φ x) ^ 2) m :=
    hφ2_cont.integrable_of_hasCompactSupport hφ2_supp
  have hpos_int : 0 < ∫ x, (φ x) ^ 2 ∂m := by
    have hφ2_nonneg : ∀ x, 0 ≤ (φ x) ^ 2 := fun x ↦ sq_nonneg (φ x)
    have hopen : IsOpen {x : G | (0 : ℝ) < (φ x) ^ 2} :=
      isOpen_lt continuous_const hφ2_cont
    have hne : ({x : G | (0 : ℝ) < (φ x) ^ 2}).Nonempty :=
      ⟨1, by simp [hφ_one (mem_singleton 1)]⟩
    have hsupp_eq : Function.support (fun x ↦ (φ x) ^ 2) = {x : G | (0 : ℝ) < (φ x) ^ 2} := by
      ext x
      simp only [Function.mem_support, mem_ofPred_eq]
      exact ⟨fun hx ↦ lt_of_le_of_ne (hφ2_nonneg x) (Ne.symm hx), ne_of_gt⟩
    exact (integral_pos_iff_support_of_nonneg hφ2_nonneg hφ2_int).mpr
      (by rw [hsupp_eq]; exact hopen.measure_pos m hne)
  refine ⟨f, ⟨∫ x, (φ x) ^ 2 ∂m, hpos_int, ?_⟩, fun g hg ↦ ?_⟩
  · rw [L2.inner_def]
    have hinter : ∫ x, ⟪(f : G → ℂ) x, (f : G → ℂ) x⟫_ℂ ∂m =
        ∫ x, (Complex.ofRealCLM ((φ x) ^ 2)) ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with x hfx
      rw [hfx, RCLike.inner_apply]
      simp only [ψ, Complex.ofRealCLM_apply, Complex.conj_ofReal, sq, Complex.ofReal_mul]
    rw [hinter, Complex.ofRealCLM.integral_comp_comm hφ2_int, Complex.ofRealCLM_apply]
  · rw [L2.inner_def]
    have hlr := Measure.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) m 2 g f
    have hshift_ae : (fun x ↦ (f : G → ℂ) (g⁻¹ * x)) =ᵐ[m] fun x ↦ ψ (g⁻¹ * x) :=
      (measurePreserving_mul_left m g⁻¹).quasiMeasurePreserving.ae_eq_comp hf_ae
    have hzero_ae :
        (fun x ↦ ⟪(f : G → ℂ) x, (m.leftRegular ℂ ℂ 2 g f : G → ℂ) x⟫_ℂ) =ᵐ[m] fun _ ↦ 0 := by
      filter_upwards [hf_ae, hlr, hshift_ae] with x hfx hgx hfx'
      have hπx : (m.leftRegular ℂ ℂ 2 g f : G → ℂ) x = ψ (g⁻¹ * x) := hgx.trans hfx'
      rw [hfx, hπx]
      by_cases hxV : x ∈ V
      · have hgxV : g⁻¹ * x ∉ V := by
          intro hmem
          apply hg
          refine ⟨x, hxV, (g⁻¹ * x)⁻¹, Set.mem_inv.mpr (by simpa using hmem), ?_⟩
          dsimp only
          rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
        have hφ0 : φ (g⁻¹ * x) = 0 := hφ_zero hgxV
        simp [ψ, hφ0]
      · have hφ0 : φ x = 0 := hφ_zero hxV
        simp [ψ, hφ0]
    rw [integral_congr_ae hzero_ae, integral_zero]

/-- The spectral measure on `PontryaginDual G` attached to a continuous compactly supported
nonnegative bump function supported inside an open neighborhood `V` of `1`.

Locally equips `G` and `PontryaginDual G` with their Borel `σ`-algebras and pulls back the cyclic
spectral measure of the left regular representation on `L²(G, Measure.haar)`. -/
private theorem exists_innerRegular_measure_of_open_nhds_one
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    {V : Set G} (hV_open : IsOpen V) (h1V : (1 : G) ∈ V) :
    ∃ μ : FiniteMeasure (PontryaginDual G),
      μ.toMeasure.InnerRegular ∧
      0 < μ.toMeasure.real Set.univ ∧
      ∀ g : G, g ∉ V * V⁻¹ → (∫ χ, (χ g : ℂ) ∂μ.toMeasure) = 0 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) :=
    borel (PontryaginDual (Multiplicative (Additive G)))
  have _ : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let m : Measure G := Measure.haar
  obtain ⟨f, ⟨r, hr_pos, hf1⟩, hf_vanish⟩ := exists_bump_L2_matrix_coeff m hV_open h1V
  let πG : ContRepresentation ℂ G (Lp ℂ 2 m) := m.leftRegular ℂ ℂ 2
  have hπG_unit : πG.IsUnitary := Measure.isUnitary_leftRegular m
  let π : ContRepresentation ℂ (Multiplicative (Additive G)) (Lp ℂ 2 m) :=
    πG.restrict (mulAddToHom G).toMonoidHom
  have hπ_unit : π.IsUnitary := hπG_unit.restrict (mulAddToHom G).toMonoidHom
  have hπ_cont : ∀ v : Lp ℂ 2 m,
      Continuous fun g : Additive G ↦ π (Multiplicative.ofAdd g) v := fun v ↦
    (Measure.continuous_leftRegular_apply m 2 (by norm_num) v).comp continuous_toMul
  obtain ⟨ν, hν_reg, hν_eq⟩ :=
    ContRepresentation.exists_pontryaginMeasureTransform_eq_inner π hπ_cont hπ_unit f
  let mapDual : PontryaginDual (Multiplicative (Additive G)) →ₜ* PontryaginDual G :=
    PontryaginDual.map (mulAddOfHom G)
  have hmapDual_cont : Continuous mapDual := map_continuous mapDual
  let μ : FiniteMeasure (PontryaginDual G) := ν.map mapDual
  have hμ_reg : μ.toMeasure.InnerRegular := by
    rw [FiniteMeasure.toMeasure_map]
    exact Measure.InnerRegular.map_of_continuous hmapDual_cont
  have hμ_int : ∀ g : G, (∫ χ, (χ g : ℂ) ∂μ.toMeasure) = ⟪f, πG g f⟫_ℂ := by
    intro g
    rw [FiniteMeasure.toMeasure_map,
      integral_map hmapDual_cont.measurable.aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const g).aestronglyMeasurable]
    have hpt : (fun χ : PontryaginDual (Multiplicative (Additive G)) ↦ (mapDual χ g : ℂ)) =
        fun χ ↦ (χ (Multiplicative.ofAdd (Additive.ofMul g)) : ℂ) := rfl
    rw [hpt, ← FiniteMeasure.pontryaginMeasureTransform_apply, hν_eq (Additive.ofMul g)]
    rfl
  have hmass_eq : (μ.toMeasure.real Set.univ : ℂ) = (r : ℂ) := by
    have h1 := hμ_int 1
    simp only [_root_.map_one, Circle.coe_one, integral_const, Complex.real_smul, mul_one,
      one_apply_eq_self] at h1
    exact h1.trans hf1
  have hmass_pos : 0 < μ.toMeasure.real Set.univ := by
    rwa [Complex.ofReal_injective hmass_eq]
  exact ⟨μ, hμ_reg, hmass_pos, fun g hg ↦ (hμ_int g).trans (hf_vanish g hg)⟩

end SpectralHelper

section CharacterSeparation

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- **Character separation for locally compact abelian groups**: for every nontrivial element
`g ≠ 1` in a Hausdorff locally compact abelian group `G`, there exists a continuous character
`χ : PontryaginDual G` such that `χ g ≠ 1`. -/
theorem exists_character_ne_one {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  have hopen : IsOpen ({g}ᶜ : Set G) := isClosed_singleton.isOpen_compl
  have h1mem : (1 : G) ∈ ({g}ᶜ : Set G) := fun h ↦ hg (mem_singleton_iff.mp h).symm
  obtain ⟨V₀, hV₀_nhds, hV₀_div⟩ := exists_nhds_split_inv (hopen.mem_nhds h1mem)
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hV₀_nhds
  have hg_not_mem : g ∉ V * V⁻¹ := by
    rintro ⟨a, haV, b, hbV, hab⟩
    have hb' : b⁻¹ ∈ V := by simpa using hbV
    have hdiv : a / b⁻¹ ∈ ({g}ᶜ : Set G) := hV₀_div a (hV_sub haV) b⁻¹ (hV_sub hb')
    rw [div_inv_eq_mul] at hdiv
    have hab' : a * b = g := hab
    rw [hab'] at hdiv
    exact hdiv (mem_singleton g)
  let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨μ, -, hmass_pos, hvanish⟩ := exists_innerRegular_measure_of_open_nhds_one hV_open h1V
  have hzero : (∫ χ, (χ g : ℂ) ∂μ.toMeasure) = 0 := hvanish g hg_not_mem
  by_contra hall
  push Not at hall
  have hconst : (∫ χ, (χ g : ℂ) ∂μ.toMeasure) = (μ.toMeasure.real Set.univ : ℂ) := by
    simp only [hall, Circle.coe_one, integral_const, Complex.real_smul, mul_one]
  rw [hconst] at hzero
  exact hmass_pos.ne' (Complex.ofReal_eq_zero.mp hzero)

end CharacterSeparation

section BidualHom

/-- The canonical Pontryagin bidual evaluation homomorphism
`G →ₜ* PontryaginDual (PontryaginDual G)` sending `g : G` to the character `χ ↦ χ g`. -/
def bidualHom (G : Type*) [Monoid G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] :
    G →ₜ* PontryaginDual (PontryaginDual G) where
  toFun g :=
    { toFun χ := χ g
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_eval_const (F := G →ₜ* Circle) g }
  map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one χ
  map_mul' g₁ g₂ := PontryaginDual.ext fun χ ↦ _root_.map_mul χ g₁ g₂
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    (continuous_eval (F := G →ₜ* Circle)).comp continuous_swap

/-- Definitional unfolding of `PontryaginDual.bidualHom`. -/
theorem bidualHom_def {G : Type*} [Monoid G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
    (g : G) (χ : PontryaginDual G) :
    bidualHom G g χ = χ g :=
  rfl

/-- Evaluation formula for `PontryaginDual.bidualHom`. -/
@[simp, grind =]
theorem bidualHom_apply {G : Type*} [Monoid G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
    (g : G) (χ : PontryaginDual G) :
    bidualHom G g χ = χ g :=
  rfl

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- The canonical Pontryagin bidual evaluation homomorphism `bidualHom G` is topologically inducing
on every locally compact abelian group. -/
theorem isInducing_bidualHom : Topology.IsInducing (bidualHom G) := by
  rw [IsTopologicalGroup.isInducing_iff_nhds_one]
  refine le_antisymm ?_ ?_
  · exact Filter.tendsto_iff_comap.mp
      ((map_continuous (bidualHom G)).continuousAt.tendsto.mono_right (by rw [_root_.map_one]))
  · intro U hU
    obtain ⟨V₀, hV₀_nhds, hV₀_div⟩ := exists_nhds_split_inv hU
    obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hV₀_nhds
    have hVV_sub : V * V⁻¹ ⊆ U := by
      rintro _ ⟨a, haV, b, hbV, rfl⟩
      have hb' : b⁻¹ ∈ V := by simpa using hbV
      simpa [div_inv_eq_mul] using hV₀_div a (hV_sub haV) b⁻¹ (hV_sub hb')
    let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
    have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
    obtain ⟨μ, hμ_reg, hmass_pos, hvanish⟩ :=
      exists_innerRegular_measure_of_open_nhds_one hV_open h1V
    set M : ℝ := μ.toMeasure.real Set.univ
    have hM_pos : 0 < M := hmass_pos
    -- By inner regularity of `μ`, choose compact `C ⊆ PontryaginDual G` carrying `> (3/4) M`.
    have hlt_univ : ENNReal.ofReal (3 * M / 4) < μ.toMeasure Set.univ := by
      have hfin : μ.toMeasure Set.univ ≠ ∞ := measure_ne_top μ.toMeasure Set.univ
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
    obtain ⟨C, -, hC_comp, hC_gt⟩ :=
      hμ_reg.innerRegular MeasurableSet.univ (ENNReal.ofReal (3 * M / 4)) hlt_univ
    have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
    have hCc_lt : μ.toMeasure.real Cᶜ < M / 4 := by
      have hadd : μ.toMeasure.real C + μ.toMeasure.real Cᶜ = M :=
        measureReal_add_measureReal_compl (μ := μ.toMeasure) hC_meas
      have hC_gt_real : 3 * M / 4 < μ.toMeasure.real C := by
        have hfinC : μ.toMeasure C ≠ ∞ := measure_ne_top μ.toMeasure C
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfinC).mpr hC_gt
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      linarith
    -- Take the open neighborhood `W = compactBall 1 C (1 / 4)` of `1` in the bidual.
    let W : Set (PontryaginDual (PontryaginDual G)) :=
      compactBall (1 : PontryaginDual (PontryaginDual G)) C (1 / 4)
    have hW_nhds : W ∈ 𝓝 (1 : PontryaginDual (PontryaginDual G)) :=
      (isOpen_compactBall 1 hC_comp (1 / 4)).mem_nhds
        (self_mem_compactBall 1 C (by norm_num))
    refine Filter.mem_comap.mpr ⟨W, hW_nhds, fun g hg ↦ hVV_sub ?_⟩
    by_contra hg_not
    have hzero : (∫ χ, (χ g : ℂ) ∂μ.toMeasure) = 0 := hvanish g hg_not
    have hint_g : Integrable (fun χ : PontryaginDual G ↦ (χ g : ℂ)) μ.toMeasure :=
      TauCeti.PontryaginDual.integrable_coe_eval g
    have hint_one : Integrable (fun _ : PontryaginDual G ↦ (1 : ℂ)) μ.toMeasure :=
      integrable_const (1 : ℂ)
    have hdiff : (∫ χ, ((χ g : ℂ) - 1) ∂μ.toMeasure) = -(M : ℂ) := by
      rw [integral_sub hint_g hint_one, hzero, zero_sub, integral_const, Complex.real_smul,
        mul_one]
    have hsplit : (∫ χ, ((χ g : ℂ) - 1) ∂μ.toMeasure) =
        (∫ χ in C, ((χ g : ℂ) - 1) ∂μ.toMeasure) +
          (∫ χ in Cᶜ, ((χ g : ℂ) - 1) ∂μ.toMeasure) :=
      (integral_add_compl hC_meas (hint_g.sub hint_one)).symm
    have hC_bound : ‖∫ χ in C, ((χ g : ℂ) - 1) ∂μ.toMeasure‖ ≤ (1 / 4) * μ.toMeasure.real C := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ.toMeasure C) fun χ hχC ↦ ?_
      have hχ := hg χ hχC
      simpa using hχ.le
    have hCc_bound : ‖∫ χ in Cᶜ, ((χ g : ℂ) - 1) ∂μ.toMeasure‖ ≤ 2 * μ.toMeasure.real Cᶜ := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ.toMeasure Cᶜ) fun χ _ ↦ ?_
      have htri := norm_sub_le (χ g : ℂ) (1 : ℂ)
      rw [Circle.norm_coe, norm_one] at htri
      linarith
    have hC_le_M : μ.toMeasure.real C ≤ M :=
      measureReal_mono (Set.subset_univ C)
    have hnorm_eq : ‖∫ χ, ((χ g : ℂ) - 1) ∂μ.toMeasure‖ = M := by
      rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    have hnorm_lt : ‖∫ χ, ((χ g : ℂ) - 1) ∂μ.toMeasure‖ < M := by
      rw [hsplit]
      have htri := norm_add_le
        (∫ χ in C, ((χ g : ℂ) - 1) ∂μ.toMeasure)
        (∫ χ in Cᶜ, ((χ g : ℂ) - 1) ∂μ.toMeasure)
      linarith
    linarith

variable [T2Space G]

/-- The canonical Pontryagin bidual evaluation homomorphism `bidualHom G` is injective on every
Hausdorff locally compact abelian group. -/
theorem bidualHom_injective : Function.Injective (bidualHom G) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_character_ne_one hne
  have hval : bidualHom G g χ = (1 : PontryaginDual (PontryaginDual G)) χ :=
    DFunLike.congr_fun hg χ
  exact hχ (by simpa using hval)

/-- The canonical Pontryagin bidual evaluation homomorphism `bidualHom G` is a topological embedding
on every Hausdorff locally compact abelian group. -/
theorem isEmbedding_bidualHom : Topology.IsEmbedding (bidualHom G) :=
  ⟨isInducing_bidualHom, bidualHom_injective⟩

/-- The range of the canonical Pontryagin bidual evaluation homomorphism `bidualHom G` is closed in
`PontryaginDual (PontryaginDual G)` for every Hausdorff locally compact abelian group. -/
theorem isClosed_range_bidualHom : IsClosed (Set.range (bidualHom G)) := by
  let H : Subgroup (PontryaginDual (PontryaginDual G)) := (bidualHom G).toMonoidHom.range
  have hH_carrier : (H : Set (PontryaginDual (PontryaginDual G))) = Set.range (bidualHom G) := rfl
  have hhomeo : G ≃ₜ H :=
    (isEmbedding_bidualHom (G := G)).toHomeomorph.trans (Homeomorph.setCongr hH_carrier.symm)
  have _ : LocallyCompactSpace H := hhomeo.locallyCompactSpace_iff.mp inferInstance
  rw [← hH_carrier]
  exact Subgroup.isClosed_of_locallyCompactSpace H

end BidualHom

section Witnesses

/-- Concrete character separation witness on `Circle`: `-1 ≠ 1` is separated from `1` by a
continuous character on `Circle`. -/
theorem exists_character_ne_one_circle :
    ∃ χ : PontryaginDual Circle, χ (-1 : Circle) ≠ 1 :=
  exists_character_ne_one (by
    intro h
    have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val h
    norm_num at hcoe)

/-- Concrete Pontryagin bidual embedding witness on `Multiplicative ℝ`: the canonical bidual map
`bidualHom (Multiplicative ℝ)` is a topological embedding with closed range. -/
theorem isEmbedding_bidualHom_multiplicativeReal :
    Topology.IsEmbedding (bidualHom (Multiplicative ℝ)) ∧
      IsClosed (Set.range (bidualHom (Multiplicative ℝ))) :=
  ⟨isEmbedding_bidualHom, isClosed_range_bidualHom⟩

end Witnesses

end PontryaginDual
