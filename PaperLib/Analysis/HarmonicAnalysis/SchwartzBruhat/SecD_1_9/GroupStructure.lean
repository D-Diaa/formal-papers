module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Fourier.Pontryagin.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Separation.TypeTags

/-!
# Pontryagin Character Separation and Local Tangent Lifts

This module establishes the foundational group-theoretic pillars used in the structure theory of
locally compact abelian groups:

1. **Gelfand–Raikov Pontryagin character separation**: every nontrivial element of a Hausdorff
   locally compact abelian group is separated from the identity by a continuous character into the
   circle (`SchwartzBruhat.exists_pontryaginDual_apply_ne_one_of_ne_one` and its additive form
   `SchwartzBruhat.exists_continuousAddMonoidHom_unitAddCircle_ne_zero`).
2. **Arbitrarily small compact subgroups with locally injective torus quotients**: every
   neighborhood of the identity in a Hausdorff locally compact abelian group contains a compact
   subgroup whose quotient admits a continuous homomorphism into a finite-dimensional torus with
   locally trivial kernel (`SchwartzBruhat.exists_compact_addSubgroup_torus_quotient`).
3. **Local tangent lifts and algebraic structure helpers**: an open subgroup admitting a locally
   injective continuous homomorphism into a finite-dimensional torus receives a continuous open
   homomorphism from a finite-dimensional real vector space with open range and discrete kernel
   (`SchwartzBruhat.exists_open_local_tangent_lift`), alongside divisibility of
   `ℝ^m × (ℝ/ℤ)^n` and finitely generated discrete factor decompositions.

## Main declarations

- `SchwartzBruhat.exists_pontryaginDual_apply_ne_one_of_ne_one`: Gelfand–Raikov separation by
  continuous characters on Hausdorff locally compact abelian groups.
- `SchwartzBruhat.exists_continuousAddMonoidHom_unitAddCircle_ne_zero`: additive character
  separation into `UnitAddCircle`.
- `SchwartzBruhat.exists_compact_addSubgroup_torus_quotient`: existence of an arbitrarily small
  compact subgroup whose quotient has a locally injective continuous map to `UnitAddTorus`.
- `SchwartzBruhat.divisible_euclidean_prod_torus`: divisibility of
  `EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n)`.
- `SchwartzBruhat.exists_addEquiv_discreteFactor`: decomposition of a finitely generated abelian
  group into a free abelian part and a finite product of cyclic `ZMod` factors.
- `SchwartzBruhat.exists_open_local_tangent_lift`: local one-parameter tangent lift
  `(Fin k → ℝ) →ₜ+ O` with open image and discrete kernel from a locally injective torus map.

## Source correspondence

- Section D.1.9 (Pontryagin character separation and local tangent lifts supporting the
  Pontryagin–van Kampen elementary abelian Lie structure theorem in Lemma D.1.9.1 and
  Proposition D.1.9.2).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise

/-! ### Part 1: Gelfand–Raikov Pontryagin Character Separation -/

namespace SchwartzBruhat

/-- **Gelfand–Raikov character separation** on Hausdorff locally compact abelian groups: for any
element `g ≠ 1` in a Hausdorff locally compact abelian group `G`, there exists a continuous
character `χ : PontryaginDual G` with `χ g ≠ 1`. -/
theorem exists_pontryaginDual_apply_ne_one_of_ne_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  borelize G
  let μ : Measure G := Measure.haar
  -- Separate `1` and `g` by an open neighborhood `V` of `1` with compact closure and `V ∩ g•V = ∅`.
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, hgU₂, hdisj⟩ := t2_separation hg.symm
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hpre : (fun x : G ↦ g * x) ⁻¹' U₂ ∈ 𝓝 (1 : G) := by
    refine (continuous_const_mul g).continuousAt.preimage_mem_nhds ?_
    simpa using hU₂.mem_nhds hgU₂
  have hmem : U₁ ∩ ((fun x : G ↦ g * x) ⁻¹' U₂) ∩ K ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (Filter.inter_mem (hU₁.mem_nhds h1U₁) hpre) hK_nhds
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hmem
  have hV_fin : μ V ≠ ∞ :=
    ((measure_mono fun x hx ↦ (hV_sub hx).2).trans_lt hK_comp.measure_lt_top).ne
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨1, h1V⟩
  have hV_disj : Disjoint V ((fun x : G ↦ g⁻¹ * x) ⁻¹' V) := by
    rw [Set.disjoint_left]
    intro x hxV hgxV
    have hxU₁ : x ∈ U₁ := (hV_sub hxV).1.1
    have hxU₂ : x ∈ U₂ := by
      have h' : g * (g⁻¹ * x) ∈ U₂ := (hV_sub hgxV).1.2
      simpa using h'
    exact Set.disjoint_left.mp hdisj hxU₁ hxU₂
  -- Left regular representation on `L²(G, μ)` transported to `Multiplicative (Additive G)`.
  let ξ : Lp ℂ 2 μ := indicatorConstLp 2 hV_open.measurableSet hV_fin (1 : ℂ)
  let π₀ : ContRepresentation ℂ G (Lp ℂ 2 μ) := μ.leftRegular ℂ ℂ 2
  have hπ₀_cont : ∀ v : Lp ℂ 2 μ, Continuous fun x : G ↦ π₀ x v :=
    Measure.continuous_leftRegular_apply μ 2 (by simp)
  let e : Multiplicative (Additive G) →* G :=
    { toFun x := x.toAdd.toMul
      map_one' := rfl
      map_mul' _ _ := rfl }
  let π : ContRepresentation ℂ (Multiplicative (Additive G)) (Lp ℂ 2 μ) :=
    .ofMonoidHom (π₀.toMonoidHom.comp e)
  have hπ_apply (a : Additive G) (v : Lp ℂ 2 μ) : π (.ofAdd a) v = π₀ a.toMul v := rfl
  have hπ_unit : π.IsUnitary := by
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro x v
    exact Measure.norm_leftRegular_apply μ 2 (e x) v
  have hπ_cont : ∀ v : Lp ℂ 2 μ, Continuous fun a : Additive G ↦ π (.ofAdd a) v := fun v ↦
    (hπ₀_cont v).comp continuous_toMul
  -- Evaluate the diagonal matrix coefficient at `1` and `g`.
  have hinner_one : ⟪ξ, π₀ 1 ξ⟫_ℂ = (μ.real V : ℂ) := by
    have h1 : π₀ 1 ξ = ξ := by
      change (π₀.toMonoidHom 1) ξ = ξ
      simp
    rw [h1, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    simp [Measure.real]
  have hinner_one_ne : ⟪ξ, π₀ 1 ξ⟫_ℂ ≠ 0 := by
    rw [hinner_one]
    have hreal_pos : 0 < μ.real V := ENNReal.toReal_pos hV_pos.ne' hV_fin
    exact_mod_cast hreal_pos.ne'
  have hinner_g : ⟪ξ, π₀ g ξ⟫_ℂ = 0 := by
    rw [L2.inner_indicatorConstLp_one hV_open.measurableSet hV_fin (π₀ g ξ)]
    have h1 : (π₀ g ξ : G → ℂ) =ᵐ[μ] fun x ↦ ξ (g⁻¹ * x) := Measure.coeFn_leftRegular μ 2 g ξ
    have h2 : ∀ᵐ x ∂μ, x ∉ V → ξ x = 0 := indicatorConstLp_coeFn_notMem
    have h3 : ∀ᵐ x ∂μ, g⁻¹ * x ∉ V → ξ (g⁻¹ * x) = 0 :=
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae h2
    have h4 : ∀ᵐ x ∂μ, x ∈ V → (π₀ g ξ) x = 0 := by
      filter_upwards [h1, h3] with x hx1 hx3 hxV
      rw [hx1]
      exact hx3 (fun hmem' ↦ Set.disjoint_left.mp hV_disj hxV hmem')
    have hae : ∀ᵐ x ∂(μ.restrict V), (π₀ g ξ) x = 0 :=
      (ae_restrict_iff' hV_open.measurableSet).mpr h4
    rw [integral_congr_ae hae, integral_zero]
  -- Apply the spectral theorem on `Additive G`.
  borelize (PontryaginDual (Multiplicative (Additive G)))
  obtain ⟨ν, -, hν⟩ := ContRepresentation.exists_pontryaginMeasureTransform_eq_inner π hπ_cont
    hπ_unit ξ
  by_contra hAll
  push Not at hAll
  have hconst : ∀ ψ : PontryaginDual (Multiplicative (Additive G)),
      ψ (.ofAdd (.ofMul g)) = 1 := fun ψ ↦ by
    let χ : PontryaginDual G :=
      { toFun x := ψ (.ofAdd (.ofMul x))
        map_one' := by simp
        map_mul' x y := by simp [ofMul_mul, ofAdd_add]
        continuous_toFun := ψ.continuous.comp (continuous_ofAdd.comp continuous_ofMul) }
    exact hAll χ
  have h0 := hν 0
  have hg' := hν (.ofMul g)
  rw [FiniteMeasure.pontryaginMeasureTransform_apply] at h0 hg'
  simp only [hπ_apply, toMul_ofMul, toMul_zero] at h0 hg'
  have heq : ⟪ξ, π₀ g ξ⟫_ℂ = ⟪ξ, π₀ 1 ξ⟫_ℂ := by
    rw [← hg', ← h0]
    refine integral_congr_ae (.of_forall fun ψ ↦ ?_)
    simp [hconst ψ]
  exact hinner_one_ne (heq.symm.trans hinner_g)

/-- **Additive Gelfand–Raikov character separation**: for any nonzero element `a` of a Hausdorff
locally compact abelian additive group `A`, there exists a continuous additive homomorphism
`ψ : A →ₜ+ UnitAddCircle` with `ψ a ≠ 0`. -/
theorem exists_continuousAddMonoidHom_unitAddCircle_ne_zero {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]
    {a : A} (ha : a ≠ 0) :
    ∃ ψ : A →ₜ+ UnitAddCircle, ψ a ≠ 0 := by
  have ha' : (Multiplicative.ofAdd a : Multiplicative A) ≠ 1 := fun h ↦ ha (by simpa using h)
  obtain ⟨χ, hχ⟩ := exists_pontryaginDual_apply_ne_one_of_ne_one ha'
  let e := (TauCeti.unitAddTorusEquivPiCircle (ι := Unit)).symm
  let ψ : A →ₜ+ UnitAddCircle :=
    { toFun x := e (Additive.ofMul fun _ : Unit ↦ χ (.ofAdd x)) ()
      map_zero' := by
        simp only [ofAdd_zero, map_one]
        rw [TauCeti.unitAddTorusEquivPiCircle_symm_apply]
        exact AddCircle.homeomorphCircle_symm_one one_ne_zero
      map_add' x y := by
        have hmul : (fun _ : Unit ↦ χ (.ofAdd (x + y))) =
            (fun _ : Unit ↦ χ (.ofAdd x)) * (fun _ : Unit ↦ χ (.ofAdd y)) := by
          ext _; simp [ofAdd_add]
        rw [hmul, ofMul_mul, map_add, Pi.add_apply]
      continuous_toFun := (continuous_apply ()).comp
        (e.continuous.comp (continuous_ofMul.comp
          (continuous_pi fun _ ↦ χ.continuous.comp continuous_ofAdd))) }
  refine ⟨ψ, fun h0 ↦ hχ ?_⟩
  have h1 : (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (χ (.ofAdd a)) = 0 := by
    change e (Additive.ofMul fun _ : Unit ↦ χ (.ofAdd a)) () = 0 at h0
    rwa [TauCeti.unitAddTorusEquivPiCircle_symm_apply] at h0
  have h2 := congrArg (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) h1
  simpa [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero] using h2

/-! ### Part 2: Arbitrarily Small Compact Subgroups with Locally Injective Torus Quotients -/

/-- For any neighborhood `U` of `0` in a Hausdorff locally compact abelian group `A`, there exist a
compact subgroup `K ≤ A` contained in `U`, an integer `N`, a continuous homomorphism
`Φ : (A ⧸ K) →ₜ+ UnitAddTorus (Fin N)`, and an open neighborhood `W` of `0` in the Hausdorff
quotient `A ⧸ K` on which `Φ` has trivial kernel. -/
theorem exists_compact_addSubgroup_torus_quotient {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]
    {U : Set A} (hU : U ∈ 𝓝 (0 : A)) :
    ∃ (K : AddSubgroup A) (N : ℕ) (Φ : (A ⧸ K) →ₜ+ UnitAddTorus (Fin N)) (W : Set (A ⧸ K)),
      IsCompact (K : Set A) ∧ (K : Set A) ⊆ U ∧ T2Space (A ⧸ K) ∧
        IsOpen W ∧ (0 : A ⧸ K) ∈ W ∧ ∀ q ∈ W, Φ q = 0 → q = 0 := by
  classical
  -- Choose a compact symmetric neighborhood `V ⊆ U` of `0`.
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀, hV₀_comp, hV₀_int, hV₀_sub⟩ := exists_compact_subset hU₀_open h0U₀
  have hV₀_nhds : V₀ ∈ 𝓝 (0 : A) := mem_interior_iff_mem_nhds.mp hV₀_int
  let V : Set A := V₀ ∩ (-V₀)
  have hV_comp : IsCompact V := hV₀_comp.inter_right hV₀_comp.neg.isClosed
  have hV_nhds : V ∈ 𝓝 (0 : A) := by
    refine Filter.inter_mem hV₀_nhds ?_
    have : (-V₀) = Neg.neg ⁻¹' V₀ := by ext x; simp
    rw [this]
    refine continuous_neg.continuousAt.preimage_mem_nhds ?_
    simpa using hV₀_nhds
  have hV_sub : V ⊆ U := fun x hx ↦ hU₀_sub (hV₀_sub hx.1)
  have hV_neg : ∀ x ∈ V, -x ∈ V := fun x hx ↦ ⟨by simpa using hx.2, by simpa using hx.1⟩
  have h0V : (0 : A) ∈ interior V := mem_interior_iff_mem_nhds.mpr hV_nhds
  -- `C = (V + V) \ interior V` is compact and does not contain `0`.
  let C : Set A := (V + V) \ interior V
  have hC_comp : IsCompact C := (hV_comp.add hV_comp).diff isOpen_interior
  -- Cover `C` by finitely many nonvanishing loci `{x | ψ x ≠ 0}` of continuous circle characters.
  have hcover : ∀ x ∈ C, ∃ ψ : A →ₜ+ UnitAddCircle, ψ x ≠ 0 := fun x hx ↦
    exists_continuousAddMonoidHom_unitAddCircle_ne_zero fun h0 ↦ hx.2 (h0 ▸ h0V)
  choose ψ hψ using fun x : C ↦ hcover x.1 x.2
  have hopen_cov : ∀ i : C, IsOpen {a : A | ψ i a ≠ 0} := fun i ↦
    isClosed_singleton.isOpen_compl.preimage (ψ i).continuous
  have hC_sub_iUnion : C ⊆ ⋃ i : C, {a : A | ψ i a ≠ 0} := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hψ ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hC_comp.elim_finite_subcover (fun i : C ↦ {a : A | ψ i a ≠ 0}) hopen_cov
    hC_sub_iUnion
  let N : ℕ := Fintype.card F
  let eF : Fin N ≃ F := (Fintype.equivFin F).symm
  let Φ₀ : A →ₜ+ UnitAddTorus (Fin N) :=
    { toFun a j := ψ (eF j).1 a
      map_zero' := by ext j; exact map_zero (ψ (eF j).1)
      map_add' a b := by ext j; exact map_add (ψ (eF j).1) a b
      continuous_toFun := continuous_pi fun j ↦ (ψ (eF j).1).continuous }
  have hker_VV : ∀ x ∈ V + V, Φ₀ x = 0 → x ∈ interior V := by
    intro x hxVV hx0
    by_contra hxni
    have hxC : x ∈ C := ⟨hxVV, hxni⟩
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF hxC)
    let j : Fin N := eF.symm ⟨i, hiF⟩
    have hval : Φ₀ x j = ψ i x := by
      change ψ (eF (eF.symm ⟨i, hiF⟩)).1 x = ψ i x
      simp
    exact hxi (hval ▸ congr_fun hx0 j)
  -- `K = ker Φ₀ ∩ V` is a compact additive subgroup of `A` contained in `U`.
  let K : AddSubgroup A :=
    { carrier := {x : A | Φ₀ x = 0 ∧ x ∈ V}
      zero_mem' := ⟨map_zero Φ₀, interior_subset h0V⟩
      add_mem' := fun {x y} hx hy ↦ by
        have hadd0 : Φ₀ (x + y) = 0 := by rw [map_add, hx.1, hy.1, add_zero]
        have haddVV : x + y ∈ V + V := Set.add_mem_add hx.2 hy.2
        exact ⟨hadd0, interior_subset (hker_VV (x + y) haddVV hadd0)⟩
      neg_mem' := fun {x} hx ↦ ⟨by rw [map_neg, hx.1, neg_zero], hV_neg x hx.2⟩ }
  have hK_closed_ker : IsClosed {x : A | Φ₀ x = 0} :=
    isClosed_singleton.preimage Φ₀.continuous
  have hK_comp : IsCompact (K : Set A) := by
    change IsCompact ({x : A | Φ₀ x = 0} ∩ V)
    exact hV_comp.inter_left hK_closed_ker
  have hK_sub : (K : Set A) ⊆ U := fun x hx ↦ hV_sub hx.2
  have hK_closed : IsClosed (K : Set A) := hK_comp.isClosed
  have hT2 : T2Space (A ⧸ K) := by
    have : IsClosed (K : Set A) := hK_closed
    infer_instance
  -- Descend `Φ₀` to `A ⧸ K`.
  have hK_le : K ≤ (Φ₀ : A →+ UnitAddTorus (Fin N)).ker := fun x hx ↦ hx.1
  let Φ_hom : (A ⧸ K) →+ UnitAddTorus (Fin N) := QuotientAddGroup.lift K Φ₀ hK_le
  have hΦ_cont : Continuous Φ_hom :=
    (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr Φ₀.continuous
  let Φ : (A ⧸ K) →ₜ+ UnitAddTorus (Fin N) := ⟨Φ_hom, hΦ_cont⟩
  let W : Set (A ⧸ K) := QuotientAddGroup.mk '' interior V
  refine ⟨K, N, Φ, W, hK_comp, hK_sub, hT2, QuotientAddGroup.isOpenMap_coe _ isOpen_interior,
    ⟨0, h0V, rfl⟩, ?_⟩
  rintro q ⟨x, hxV, rfl⟩ hΦ0
  have hx0 : Φ₀ x = 0 := hΦ0
  have hxK : x ∈ K := ⟨hx0, interior_subset hxV⟩
  exact (QuotientAddGroup.eq_zero_iff x).mpr hxK

/-! ### Part 3: Elementary Abelian Lie Structure -/

/-- A subgroup with discrete topology in a Hausdorff topological group is closed; here we extract a
symmetric compact neighborhood `C` of `0` whose `4`-fold sum lies inside a given neighborhood `U`.
-/
private lemma exists_compact_symm_nhds_quad {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ C : Set G, IsCompact C ∧ C ∈ 𝓝 (0 : G) ∧ (∀ x ∈ C, -x ∈ C) ∧
      C + C + C + C ⊆ U := by
  have hcont4 : Continuous fun p : (G × G) × (G × G) ↦ (p.1.1 + p.1.2) + (p.2.1 + p.2.2) :=
    ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).add
      ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))
  have hpre₀ : (fun p : (G × G) × (G × G) ↦ (p.1.1 + p.1.2) + (p.2.1 + p.2.2)) ⁻¹' U ∈
      𝓝 (((0 : G), (0 : G)), ((0 : G), (0 : G))) := by
    refine hcont4.continuousAt.preimage_mem_nhds ?_
    simpa using hU
  have hpre : (fun p : (G × G) × (G × G) ↦ (p.1.1 + p.1.2) + (p.2.1 + p.2.2)) ⁻¹' U ∈
      (𝓝 (0 : G) ×ˢ 𝓝 (0 : G)) ×ˢ (𝓝 (0 : G) ×ˢ 𝓝 (0 : G)) := by
    simpa only [nhds_prod_eq] using hpre₀
  obtain ⟨S₁, hS₁, S₂, hS₂, hS12⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨A₁, hA₁, A₂, hA₂, hA12⟩ := Filter.mem_prod_iff.mp hS₁
  obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := Filter.mem_prod_iff.mp hS₂
  let W : Set G := A₁ ∩ A₂ ∩ B₁ ∩ B₂
  have hW_nhds : W ∈ 𝓝 (0 : G) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hA₁ hA₂) hB₁) hB₂
  obtain ⟨W₀, hW₀_sub, hW₀_open, h0W₀⟩ := mem_nhds_iff.mp hW_nhds
  obtain ⟨C₀, hC₀_comp, hC₀_int, hC₀_sub⟩ := exists_compact_subset hW₀_open h0W₀
  have hC₀_nhds : C₀ ∈ 𝓝 (0 : G) := mem_interior_iff_mem_nhds.mp hC₀_int
  let C : Set G := C₀ ∩ (-C₀)
  refine ⟨C, hC₀_comp.inter_right hC₀_comp.neg.isClosed, ?_,
    fun x hx ↦ ⟨by simpa using hx.2, by simpa using hx.1⟩, ?_⟩
  · refine Filter.inter_mem hC₀_nhds ?_
    have : (-C₀) = Neg.neg ⁻¹' C₀ := by ext x; simp
    rw [this]
    exact continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hC₀_nhds)
  · rintro _ ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩, d, hd, rfl⟩
    have ha' : a ∈ W := hW₀_sub (hC₀_sub ha.1)
    have hb' : b ∈ W := hW₀_sub (hC₀_sub hb.1)
    have hc' : c ∈ W := hW₀_sub (hC₀_sub hc.1)
    have hd' : d ∈ W := hW₀_sub (hC₀_sub hd.1)
    have hmem : ((a, b), (c, d)) ∈ S₁ ×ˢ S₂ :=
      ⟨hA12 ⟨ha'.1.1.1, hb'.1.1.2⟩, hB12 ⟨hc'.1.2, hd'.2⟩⟩
    have hval := hS12 hmem
    simpa [add_assoc] using hval

/-- Local continuous homomorphism `E →ₜ+ UnitAddTorus (Fin N)` given coordinatewise by reduction
modulo `1`. -/
private def piRealToUnitAddTorus (N : ℕ) : (Fin N → ℝ) →ₜ+ UnitAddTorus (Fin N) where
  toFun v i := (v i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp
  continuous_toFun :=
    continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

/-- On an open neighborhood `O` of `0` in `UnitAddTorus (Fin N)`, `piRealToUnitAddTorus N` has a
continuous right inverse landing in `Metric.ball 0 (1 / 3)` and sending `0` to `0`. -/
private lemma exists_local_section_piRealToUnitAddTorus (N : ℕ) :
    ∃ (O : Set (UnitAddTorus (Fin N))) (logN : UnitAddTorus (Fin N) → (Fin N → ℝ)),
      IsOpen O ∧ (0 : UnitAddTorus (Fin N)) ∈ O ∧
        ContinuousOn logN O ∧ logN 0 = 0 ∧
        (∀ t ∈ O, piRealToUnitAddTorus N (logN t) = t) ∧
        (∀ v : Fin N → ℝ, ‖v‖ < 1 / 3 → piRealToUnitAddTorus N v = 0 → v = 0) := by
  let h : OpenPartialHomeomorph ℝ UnitAddCircle :=
    AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2 : ℝ))
  let O₁ : Set UnitAddCircle := {((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle)}ᶜ
  have hO₁_open : IsOpen O₁ := isOpen_compl_singleton
  have h0O₁ : (0 : UnitAddCircle) ∈ O₁ := by
    change (0 : UnitAddCircle) ≠ ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle)
    intro hEq
    have hneg : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      have := congrArg Neg.neg hEq
      simpa using this.symm
    exact AddCircle.coe_half_period_ne_zero one_ne_zero (by simpa using hneg)
  let O : Set (UnitAddTorus (Fin N)) := Set.univ.pi fun _ ↦ O₁
  let logN : UnitAddTorus (Fin N) → (Fin N → ℝ) := fun t i ↦ h.symm (t i)
  have hlogN_cont : ContinuousOn logN O := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hcomp : ContinuousOn (fun t : UnitAddTorus (Fin N) ↦ h.symm (t i)) O :=
      h.continuousOn_symm.comp (continuous_apply i).continuousOn fun t ht ↦ ht i (Set.mem_univ i)
    exact hcomp
  have hlogN_zero : logN 0 = 0 := by
    ext i
    have h0src : (0 : ℝ) ∈ h.source := by
      change (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
      norm_num
    have hcoe0 : h 0 = (0 : UnitAddCircle) :=
      QuotientAddGroup.mk_zero (N := AddSubgroup.zmultiples (1 : ℝ))
    simpa [logN, hcoe0] using h.left_inv h0src
  have hright_inv : ∀ t ∈ O, piRealToUnitAddTorus N (logN t) = t := by
    intro t ht
    ext i
    exact h.right_inv (ht i (Set.mem_univ i))
  have hinj : ∀ v : Fin N → ℝ, ‖v‖ < 1 / 3 → piRealToUnitAddTorus N v = 0 → v = 0 := by
    intro v hv h0
    ext i
    have hvi : |v i| < 1 / 3 := by
      have hle : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
      simpa [Real.norm_eq_abs] using hle.trans_lt hv
    have hzero : (v i : UnitAddCircle) = 0 := congr_fun h0 i
    obtain ⟨k, hk⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero)
    rw [zsmul_one] at hk
    have hk_abs : |(k : ℝ)| < 1 := by
      rw [hk]
      exact hvi.trans (by norm_num)
    have hk0 : k = 0 := by exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
    simp [← hk, hk0]
  exact ⟨O, logN, isOpen_set_pi Set.finite_univ fun _ _ ↦ hO₁_open, fun _ _ ↦ h0O₁,
    hlogN_cont, hlogN_zero, hright_inv, hinj⟩

/-- Extension of a local continuous curve `[-ε, ε] → M` satisfying `Φ (γ₀ t) = ψ t` along a
locally injective homomorphism `Φ : M →+ T` to a global continuous additive homomorphism
`γ : ℝ →ₜ+ M` with `Φ (γ t) = ψ t` everywhere. -/
private lemma extend_local_one_param {M T : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [AddCommGroup T]
    (Φ : M →+ T) (ψ : ℝ →+ T) {C : Set M} (h0C : (0 : M) ∈ C)
    (hΦinj : ∀ x ∈ C + C, ∀ y ∈ C + C, Φ x = Φ y → x = y)
    {ε : ℝ} (hε : 0 < ε)
    {γ₀ : ℝ → M} (hγ₀_cont : ContinuousOn γ₀ (Set.Icc (-ε) ε))
    (hγ₀_mem : ∀ t ∈ Set.Icc (-ε) ε, γ₀ t ∈ C)
    (hγ₀_proj : ∀ t ∈ Set.Icc (-ε) ε, Φ (γ₀ t) = ψ t) :
    ∃ γ : ℝ →ₜ+ M, ∀ t : ℝ, Φ (γ t) = ψ t := by
  have h0_CC : (0 : M) ∈ C + C := by simpa using Set.add_mem_add h0C h0C
  have hC_CC : ∀ x ∈ C, x ∈ C + C := fun x hx ↦ by simpa using Set.add_mem_add hx h0C
  have hadd_local : ∀ s t : ℝ, s ∈ Set.Icc (-ε) ε → t ∈ Set.Icc (-ε) ε →
      s + t ∈ Set.Icc (-ε) ε → γ₀ (s + t) = γ₀ s + γ₀ t := by
    intro s t hs ht hst
    refine hΦinj _ (hC_CC _ (hγ₀_mem _ hst)) _
      (Set.add_mem_add (hγ₀_mem _ hs) (hγ₀_mem _ ht)) ?_
    rw [map_add, hγ₀_proj _ hst, hγ₀_proj _ hs, hγ₀_proj _ ht, map_add]
  have h0mem : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hγ₀_zero : γ₀ 0 = 0 := by
    refine hΦinj _ (hC_CC _ (hγ₀_mem 0 h0mem)) 0 h0_CC ?_
    rw [hγ₀_proj 0 h0mem, map_zero, map_zero]
  -- Extend `γ₀` globally by `n • γ₀ (t / n)` for `n : ℕ` chosen so `|t| / n ≤ ε`.
  have hscale : ∀ (n m : ℕ) (t : ℝ), 0 < n → 0 < m →
      t / n ∈ Set.Icc (-ε) ε → t / m ∈ Set.Icc (-ε) ε →
      n • γ₀ (t / n) = m • γ₀ (t / m) := by
    intro n m t hn hm htn htm
    have hstep : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Icc (-ε) ε → (k : ℝ) * s ∈ Set.Icc (-ε) ε →
        γ₀ ((k : ℝ) * s) = k • γ₀ s := by
      intro k
      induction k with
      | zero => intro s _ _; simp [hγ₀_zero]
      | succ k ih =>
        intro s hs hks
        have hks' : (k : ℝ) * s ∈ Set.Icc (-ε) ε := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hk1 : (0 : ℝ) ≤ (k + 1 : ℕ) := by positivity
          have h1 : |((k : ℝ) * s)| ≤ |(((k + 1 : ℕ) : ℝ) * s)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg hk1]
            exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (abs_nonneg s)
          exact abs_le.mp (h1.trans (abs_le.mpr hks))
        have hsucc : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
        rw [hsucc, hadd_local ((k : ℝ) * s) s hks' hs (by rwa [← hsucc]),
          ih hs hks', succ_nsmul]
    have hmn_mem : t / (m * n : ℕ) ∈ Set.Icc (-ε) ε := by
      have hm_ge : 1 ≤ m := hm
      have h1 : |t / (m * n : ℕ)| ≤ |t / n| := by
        rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m * n : ℕ)),
          abs_of_pos (by positivity : (0 : ℝ) < n)]
        gcongr
        calc n = 1 * n := (one_mul _).symm
          _ ≤ m * n := Nat.mul_le_mul_right n hm_ge
      exact abs_le.mp (h1.trans (abs_le.mpr htn))
    have h1 : γ₀ (t / n) = m • γ₀ (t / (m * n : ℕ)) := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hmul : (m : ℝ) * (t / (m * n : ℕ)) = t / n := by
        push_cast; field_simp [hnR, hmR]
      rw [← hstep m hmn_mem (hmul.symm ▸ htn), hmul]
    have h2 : γ₀ (t / m) = n • γ₀ (t / (m * n : ℕ)) := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hmul : (n : ℝ) * (t / (m * n : ℕ)) = t / m := by
        push_cast; field_simp [hnR, hmR]
      rw [← hstep n hmn_mem (hmul.symm ▸ htm), hmul]
    rw [h1, h2, ← mul_nsmul', ← mul_nsmul', mul_comm n m]
  let idx (t : ℝ) : ℕ := Nat.floor (|t| / ε) + 1
  have hidx_pos (t : ℝ) : 0 < idx t := Nat.succ_pos _
  have hidx_mem (t : ℝ) : t / idx t ∈ Set.Icc (-ε) ε := by
    have hpos : (0 : ℝ) < idx t := by positivity
    have hle : |t| / ε < idx t := by
      simpa [idx, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (|t| / ε)
    have hdiv : |t / idx t| ≤ ε := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |t| = ε * (|t| / ε) := by field_simp [hε.ne']
        _ ≤ ε * idx t := mul_le_mul_of_nonneg_left hle.le hε.le
    exact abs_le.mp hdiv
  let f (t : ℝ) : M := (idx t) • γ₀ (t / idx t)
  have hf_eq : ∀ (t : ℝ) (n : ℕ), 0 < n → t / n ∈ Set.Icc (-ε) ε → f t = n • γ₀ (t / n) :=
    fun t n hn htn ↦ hscale (idx t) n t (hidx_pos t) hn (hidx_mem t) htn
  have hf_add : ∀ s t : ℝ, f (s + t) = f s + f t := by
    intro s t
    let N : ℕ := idx s + idx t + idx (s + t)
    have hN_pos : 0 < N := by
      dsimp only [N]
      have h1 := hidx_pos s
      omega
    have hmem_of_le : ∀ {r : ℝ} {k : ℕ}, 0 < k → r / k ∈ Set.Icc (-ε) ε → k ≤ N →
        r / N ∈ Set.Icc (-ε) ε := by
      intro r k hk hr hkN
      have hk_pos : (0 : ℝ) < k := by positivity
      have hN_posR : (0 : ℝ) < N := by positivity
      have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have hle : |r / N| ≤ |r / k| := by
        rw [abs_div, abs_div, abs_of_pos hk_pos, abs_of_pos hN_posR]
        gcongr
      exact abs_le.mp (hle.trans (abs_le.mpr hr))
    have hsN : s / N ∈ Set.Icc (-ε) ε := hmem_of_le (hidx_pos s) (hidx_mem s) (by dsimp [N]; omega)
    have htN : t / N ∈ Set.Icc (-ε) ε := hmem_of_le (hidx_pos t) (hidx_mem t) (by dsimp [N]; omega)
    have hstN : (s + t) / N ∈ Set.Icc (-ε) ε :=
      hmem_of_le (hidx_pos (s + t)) (hidx_mem (s + t)) (by dsimp [N]; omega)
    let M₂ : ℕ := 2 * N
    have hM_pos : 0 < M₂ := by dsimp [M₂]; omega
    have hM_of : ∀ {r : ℝ}, r / N ∈ Set.Icc (-ε) ε → r / M₂ ∈ Set.Icc (-ε) ε := by
      intro r hr
      have hr' : |r| / (N : ℝ) ≤ ε := by
        simpa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N)] using abs_le.mpr hr
      have hM_eq : (M₂ : ℝ) = 2 * N := by push_cast [M₂]; ring
      have hle : |r / M₂| ≤ ε := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < M₂), hM_eq]
        linarith [show |r| / (2 * (N : ℝ)) = (|r| / N) / 2 by ring]
      exact abs_le.mp hle
    have hsM : s / M₂ ∈ Set.Icc (-ε) ε := hM_of hsN
    have htM : t / M₂ ∈ Set.Icc (-ε) ε := hM_of htN
    have hstM : (s + t) / M₂ ∈ Set.Icc (-ε) ε := by
      have hsabs : |s / M₂| ≤ ε / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < M₂)]
        have hs1 : |s| / (N : ℝ) ≤ ε := by
          simpa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N)] using abs_le.mpr hsN
        have hM_eq : (M₂ : ℝ) = 2 * N := by push_cast [M₂]; ring
        rw [hM_eq]
        linarith [show |s| / (2 * (N : ℝ)) = (|s| / N) / 2 by ring]
      have htabs : |t / M₂| ≤ ε / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < M₂)]
        have ht1 : |t| / (N : ℝ) ≤ ε := by
          simpa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N)] using abs_le.mpr htN
        have hM_eq : (M₂ : ℝ) = 2 * N := by push_cast [M₂]; ring
        rw [hM_eq]
        linarith [show |t| / (2 * (N : ℝ)) = (|t| / N) / 2 by ring]
      have hsum : |(s + t) / M₂| ≤ ε := by
        rw [add_div]
        exact (abs_add_le _ _).trans (by linarith)
      exact abs_le.mp hsum
    rw [hf_eq (s + t) M₂ hM_pos hstM, hf_eq s M₂ hM_pos hsM, hf_eq t M₂ hM_pos htM,
      add_div, hadd_local (s / M₂) (t / M₂) hsM htM (by rwa [← add_div]), nsmul_add]
  have hf_local : ∀ t ∈ Set.Ioo (-ε) ε, f t = γ₀ t := by
    intro t ht
    rw [hf_eq t 1 one_pos (by simpa using Set.Ioo_subset_Icc_self ht), one_nsmul]
    simp
  let φ : ℝ →+ M :=
    { toFun := f
      map_zero' := by simp [f, hγ₀_zero]
      map_add' := hf_add }
  have hcont_zero : ContinuousAt φ 0 := by
    have hcont0 : ContinuousAt γ₀ 0 :=
      hγ₀_cont.continuousAt (Icc_mem_nhds (by linarith) hε)
    refine hcont0.congr ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with t ht
    exact (hf_local t ht).symm
  have hcont : Continuous φ := continuous_of_continuousAt_zero φ hcont_zero
  refine ⟨⟨φ, hcont⟩, fun t ↦ ?_⟩
  change Φ (f t) = ψ t
  have hidxR : (idx t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hidx_pos t).ne'
  calc Φ (f t) = Φ ((idx t) • γ₀ (t / idx t)) := rfl
    _ = idx t • Φ (γ₀ (t / idx t)) := map_nsmul Φ _ _
    _ = idx t • ψ (t / idx t) := by rw [hγ₀_proj (t / idx t) (hidx_mem t)]
    _ = ψ (idx t • (t / idx t)) := (map_nsmul ψ _ _).symm
    _ = ψ t := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hidxR]

/-- Divisibility of `EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n)`: every element admits a
`k`-th root for every nonzero `k : ℕ`. -/
lemma divisible_euclidean_prod_torus (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n)) {k : ℕ} (hk : k ≠ 0) :
    ∃ y : EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n), k • y = x := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  choose r hr using fun j : Fin n ↦ QuotientAddGroup.mk_surjective (x.2 j)
  refine ⟨((k : ℝ)⁻¹ • x.1, fun j ↦ (((k : ℝ)⁻¹ * r j : ℝ) : UnitAddCircle)), ?_⟩
  ext i
  · change (k • ((k : ℝ)⁻¹ • x.1)) i = x.1 i
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hkR, one_smul]
  · change k • (((k : ℝ)⁻¹ * r i : ℝ) : UnitAddCircle) = x.2 i
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hkR, one_mul, hr i]

/-- Every finitely generated abelian group `D` is additively isomorphic to a finite product of `ℤ`
and cyclic `ZMod (d i + 2)` factors. -/
lemma exists_addEquiv_discreteFactor {D : Type*} [AddCommGroup D] [AddGroup.FG D] :
    ∃ (r l : ℕ) (d : Fin l → ℕ),
      Nonempty (D ≃+ (Fin r → ℤ) × (∀ i : Fin l, ZMod (d i + 2))) := by
  classical
  obtain ⟨r, ι, hι, p, hp, e, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod D
  let ι' := {i : ι // e i ≠ 0}
  have : Fintype ι' := Subtype.fintype (fun i : ι ↦ e i ≠ 0)
  let e_free : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) := Finsupp.addEquivFunOnFinite
  let e_tor₁ : (DirectSum ι fun i ↦ ZMod (p i ^ e i)) ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
    DirectSum.addEquivProd (fun i : ι ↦ ZMod (p i ^ e i))
  have hsub (i : ι) (hi : e i = 0) : Subsingleton (ZMod (p i ^ e i)) := by
    rw [hi, pow_zero]
    infer_instance
  let e_drop : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι', ZMod (p i.1 ^ e i.1)) :=
    { toFun f i := f i.1
      invFun g i := if h : e i ≠ 0 then g ⟨i, h⟩ else 0
      left_inv f := by
        ext i
        by_cases h : e i ≠ 0
        · simp [h]
        · push Not at h
          have := hsub i h
          exact Subsingleton.elim _ _
      right_inv g := by
        ext ⟨i, hi⟩
        simp [hi]
      map_add' _ _ := rfl }
  let l : ℕ := Fintype.card ι'
  let eFin : Fin l ≃ ι' := (Fintype.equivFin ι').symm
  let d : Fin l → ℕ := fun j ↦ p (eFin j).1 ^ e (eFin j).1 - 2
  have hmod (j : Fin l) : p (eFin j).1 ^ e (eFin j).1 = d j + 2 := by
    have hgt : 1 < p (eFin j).1 ^ e (eFin j).1 :=
      one_lt_pow₀ (hp (eFin j).1).one_lt (eFin j).2
    dsimp only [d]
    omega
  let e_reindex₁ : (∀ i : ι', ZMod (p i.1 ^ e i.1)) ≃+
      (∀ j : Fin l, ZMod (p (eFin j).1 ^ e (eFin j).1)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i : ι' ↦ ZMod (p i.1 ^ e i.1)) eFin.symm
      map_add' _ _ := by
        ext j
        change (Equiv.piCongrLeft' (fun i : ι' ↦ ZMod (p i.1 ^ e i.1)) eFin.symm (_ + _)) j = _
        simp [Equiv.piCongrLeft'] }
  let e_reindex₂ : (∀ j : Fin l, ZMod (p (eFin j).1 ^ e (eFin j).1)) ≃+
      (∀ j : Fin l, ZMod (d j + 2)) :=
    AddEquiv.piCongrRight fun j ↦ (ZMod.ringEquivCongr (hmod j)).toAddEquiv
  exact ⟨r, l, d, ⟨e₀.trans (e_free.prodCongr
    (e_tor₁.trans (e_drop.trans (e_reindex₁.trans e_reindex₂))))⟩⟩

/-- On a sufficiently small compact symmetric neighborhood `C` of `0` in `O`, composing `Φ` with
the canonical local logarithm of `UnitAddTorus (Fin N)` yields a local continuous injective map
`logO : O → (Fin N → ℝ)` satisfying `logO (x + y) = logO x + logO y` and `logO (-x) = -logO x`
near `0`. -/
private lemma exists_local_chart_data {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    (O : OpenAddSubgroup G) (N : ℕ) (Φ : O →ₜ+ UnitAddTorus (Fin N))
    (W : Set O) (hW_open : IsOpen W) (h0W : (0 : O) ∈ W) (hW_ker : ∀ q ∈ W, Φ q = 0 → q = 0) :
    ∃ (C : Set O) (logO : O → (Fin N → ℝ)),
      IsCompact C ∧ C ∈ 𝓝 (0 : O) ∧ (∀ x ∈ C, -x ∈ C) ∧
        ContinuousOn logO (C + C + C + C) ∧
        logO 0 = 0 ∧
        (∀ x ∈ C + C + C + C, logO (-x) = -logO x) ∧
        (∀ x ∈ C + C + C, ∀ y ∈ C + C + C, logO (x + y) = logO x + logO y) ∧
        (∀ x ∈ C + C + C + C, ∀ y ∈ C + C + C + C, logO x = logO y → x = y) ∧
        (∀ x ∈ C, Φ x = piRealToUnitAddTorus N (logO x)) ∧
        (∀ x ∈ C + C, ∀ y ∈ C + C, Φ x = Φ y → x = y) := by
  obtain ⟨U_T, logN, hU_open, h0U, hlogN_cont, hlogN_zero, hright_inv, hlogN_inj⟩ :=
    exists_local_section_piRealToUnitAddTorus N
  have hlogN_at0 : Tendsto logN (𝓝 (0 : UnitAddTorus (Fin N))) (𝓝 0) := by
    have hc : ContinuousWithinAt logN U_T 0 := hlogN_cont.continuousWithinAt h0U
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds h0U), hlogN_zero] at hc
    exact hc
  have hT_nhds : (U_T ∩ logN ⁻¹' Metric.ball 0 (1 / 10)) ∈ 𝓝 (0 : UnitAddTorus (Fin N)) :=
    Filter.inter_mem (hU_open.mem_nhds h0U) (hlogN_at0 (Metric.ball_mem_nhds 0 (by norm_num)))
  have hW_sub : W ∩ Φ ⁻¹' (U_T ∩ logN ⁻¹' Metric.ball 0 (1 / 10)) ∈ 𝓝 (0 : O) :=
    Filter.inter_mem (hW_open.mem_nhds h0W)
      (Φ.continuous.continuousAt.preimage_mem_nhds (by simpa using hT_nhds))
  obtain ⟨C₀, hC₀_comp, hC₀_nhds, hC₀_symm, hC₀_quad⟩ := exists_compact_symm_nhds_quad hW_sub
  obtain ⟨C, hC_comp, hC_nhds, hC_symm, hC_quad⟩ := exists_compact_symm_nhds_quad hC₀_nhds
  let logO : O → (Fin N → ℝ) := fun x ↦ logN (Φ x)
  have h0C : (0 : O) ∈ C := mem_of_mem_nhds hC_nhds
  have h0C₀ : (0 : O) ∈ C₀ := mem_of_mem_nhds hC₀_nhds
  have hC₀_mem : ∀ x ∈ C₀, x ∈ W ∧ Φ x ∈ U_T ∧ ‖logO x‖ < 1 / 10 := by
    intro x hx
    have hx' := hC₀_quad (by
      simpa using Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hx h0C₀) h0C₀) h0C₀)
    exact ⟨hx'.1, hx'.2.1, by simpa [logO, Metric.mem_ball, dist_zero_right] using hx'.2.2⟩
  have hC₀_add2_mem : ∀ x ∈ C₀, ∀ y ∈ C₀,
      x + y ∈ W ∧ Φ (x + y) ∈ U_T ∧ ‖logO (x + y)‖ < 1 / 10 := by
    intro x hx y hy
    have hxy := hC₀_quad (by
      simpa using Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hx hy) h0C₀) h0C₀)
    exact ⟨hxy.1, hxy.2.1, by simpa [logO, Metric.mem_ball, dist_zero_right] using hxy.2.2⟩
  have hC4_C₀ : C + C + C + C ⊆ C₀ := hC_quad
  have hC3_C₀ : C + C + C ⊆ C₀ := fun x hx ↦
    hC4_C₀ (by simpa using Set.add_mem_add hx h0C)
  have hC1_4 : ∀ x ∈ C, x ∈ C + C + C + C := fun x hx ↦ by
    simpa using Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hx h0C) h0C) h0C
  have hC2_4 : ∀ x ∈ C + C, x ∈ C + C + C + C := fun x hx ↦ by
    simpa using Set.add_mem_add (Set.add_mem_add hx h0C) h0C
  have hcont : ContinuousOn logO (C + C + C + C) := by
    refine ContinuousOn.comp hlogN_cont Φ.continuous.continuousOn fun x hx ↦ ?_
    exact (hC₀_mem x (hC4_C₀ hx)).2.1
  have hzero : logO 0 = 0 := by simp [logO, hlogN_zero]
  have hneg : ∀ x ∈ C + C + C + C, logO (-x) = -logO x := by
    intro x hx
    have hxC₀ : x ∈ C₀ := hC4_C₀ hx
    have hnxC₀ : -x ∈ C₀ := hC₀_symm x hxC₀
    have hx_info := hC₀_mem x hxC₀
    have hnx_info := hC₀_mem (-x) hnxC₀
    have hnorm : ‖logO (-x) + logO x‖ < 1 / 3 := by
      calc ‖logO (-x) + logO x‖ ≤ ‖logO (-x)‖ + ‖logO x‖ := norm_add_le _ _
        _ < 1 / 10 + 1 / 10 := add_lt_add hnx_info.2.2 hx_info.2.2
        _ < 1 / 3 := by norm_num
    have hpi : piRealToUnitAddTorus N (logO (-x) + logO x) = 0 := by
      rw [map_add, hright_inv (Φ (-x)) hnx_info.2.1, hright_inv (Φ x) hx_info.2.1,
        map_neg, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left (hlogN_inj _ hnorm hpi)
  have hadd : ∀ x ∈ C + C + C, ∀ y ∈ C + C + C, logO (x + y) = logO x + logO y := by
    intro x hx y hy
    have hxC₀ : x ∈ C₀ := hC3_C₀ hx
    have hyC₀ : y ∈ C₀ := hC3_C₀ hy
    have hx_info := hC₀_mem x hxC₀
    have hy_info := hC₀_mem y hyC₀
    have hxy_info := hC₀_add2_mem x hxC₀ y hyC₀
    have hnorm : ‖logO (x + y) - (logO x + logO y)‖ < 1 / 3 := by
      calc ‖logO (x + y) - (logO x + logO y)‖
          ≤ ‖logO (x + y)‖ + (‖logO x‖ + ‖logO y‖) :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ < 1 / 10 + (1 / 10 + 1 / 10) := by linarith [hxy_info.2.2, hx_info.2.2, hy_info.2.2]
        _ < 1 / 3 := by norm_num
    have hpi : piRealToUnitAddTorus N (logO (x + y) - (logO x + logO y)) = 0 := by
      rw [map_sub, map_add, hright_inv (Φ (x + y)) hxy_info.2.1,
        hright_inv (Φ x) hx_info.2.1, hright_inv (Φ y) hy_info.2.1, map_add, sub_self]
    exact sub_eq_zero.mp (hlogN_inj _ hnorm hpi)
  have hinj : ∀ x ∈ C + C + C + C, ∀ y ∈ C + C + C + C, logO x = logO y → x = y := by
    intro x hx y hy hxy
    have hxC₀ : x ∈ C₀ := hC4_C₀ hx
    have hyC₀ : y ∈ C₀ := hC4_C₀ hy
    have hnyC₀ : -y ∈ C₀ := hC₀_symm y hyC₀
    have hsubW : x - y ∈ W := by
      simpa [sub_eq_add_neg] using (hC₀_add2_mem x hxC₀ (-y) hnyC₀).1
    have hΦsub : Φ (x - y) = 0 := by
      have h1 : Φ x = piRealToUnitAddTorus N (logO x) :=
        (hright_inv (Φ x) (hC₀_mem x hxC₀).2.1).symm
      have h2 : Φ y = piRealToUnitAddTorus N (logO y) :=
        (hright_inv (Φ y) (hC₀_mem y hyC₀).2.1).symm
      rw [map_sub, h1, h2, hxy, sub_self]
    exact sub_eq_zero.mp (hW_ker (x - y) hsubW hΦsub)
  have hΦ_inj : ∀ x ∈ C + C, ∀ y ∈ C + C, Φ x = Φ y → x = y := by
    intro x hx y hy hxy
    have hxC₀ : x ∈ C₀ := hC4_C₀ (hC2_4 x hx)
    have hyC₀ : y ∈ C₀ := hC4_C₀ (hC2_4 y hy)
    have hnyC₀ : -y ∈ C₀ := hC₀_symm y hyC₀
    have hsubW : x - y ∈ W := by
      simpa [sub_eq_add_neg] using (hC₀_add2_mem x hxC₀ (-y) hnyC₀).1
    exact sub_eq_zero.mp (hW_ker (x - y) hsubW (by rw [map_sub, hxy, sub_self]))
  exact ⟨C, logO, hC_comp, hC_nhds, hC_symm, hcont, hzero, hneg, hadd, hinj,
    fun x hx ↦ (hright_inv (Φ x) (hC₀_mem x (hC4_C₀ (hC1_4 x hx))).2.1).symm, hΦ_inj⟩

/-- Given a local logarithm `logO : O → (Fin N → ℝ)` on a compact symmetric neighborhood `C` of `0`,
extract the linear tangent subspace `V ≤ EuclideanSpace ℝ (Fin N)` (with basis `b : Fin k → V`)
such that a small ball in `V` embeds into `logO '' C` and every sufficiently small `logO x` for
`x ∈ C` lies in `V`. -/
private lemma exists_tangent_subspace {O : Type*} [AddCommGroup O] [TopologicalSpace O]
    [IsTopologicalAddGroup O]
    {N : ℕ} (logO : O → (Fin N → ℝ)) {C : Set O}
    (hC_comp : IsCompact C) (hC_nhds : C ∈ 𝓝 (0 : O)) (hC_symm : ∀ x ∈ C, -x ∈ C)
    (hlogO_cont : ContinuousOn logO (C + C + C + C))
    (hlogO_zero : logO 0 = 0)
    (hlogO_neg : ∀ x ∈ C + C + C + C, logO (-x) = -logO x)
    (hlogO_add : ∀ x ∈ C + C + C, ∀ y ∈ C + C + C, logO (x + y) = logO x + logO y)
    (hlogO_inj : ∀ x ∈ C + C + C + C, ∀ y ∈ C + C + C + C, logO x = logO y → x = y) :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (δV δO : ℝ),
      0 < δV ∧ 0 < δO ∧
        (∀ v : V, ‖v‖ ≤ δV →
          (EuclideanSpace.equiv (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) ∈ logO '' C) ∧
        (∀ x ∈ C, ‖logO x‖ < δO → (EuclideanSpace.equiv (Fin N) ℝ).symm (logO x) ∈ V) := by
  classical
  have h0C : (0 : O) ∈ C := mem_of_mem_nhds hC_nhds
  have hC1_4 : ∀ x ∈ C, x ∈ C + C + C + C := fun x hx ↦ by
    simpa using Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hx h0C) h0C) h0C
  have hC2_4 : ∀ x ∈ C + C, x ∈ C + C + C + C := fun x hx ↦ by
    simpa using Set.add_mem_add (Set.add_mem_add hx h0C) h0C
  have hC1_3 : ∀ x ∈ C, x ∈ C + C + C := fun x hx ↦ by
    simpa using Set.add_mem_add (Set.add_mem_add hx h0C) h0C
  let K : Set (Fin N → ℝ) := logO '' C
  have hK_comp : IsCompact K :=
    hC_comp.image_of_continuousOn (hlogO_cont.mono hC1_4)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have h0_K : (0 : Fin N → ℝ) ∈ K := ⟨0, h0C, hlogO_zero⟩
  have hK_symm : ∀ v ∈ K, -v ∈ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hC_symm x hx, hlogO_neg x (hC1_4 x hx)⟩
  let barrier : Set O := (C + C) \ interior C
  have hbarrier_comp : IsCompact barrier := (hC_comp.add hC_comp).diff isOpen_interior
  have hbarrier_img_closed : IsClosed (logO '' barrier) :=
    (hbarrier_comp.image_of_continuousOn (hlogO_cont.mono fun x hx ↦ hC2_4 x hx.1)).isClosed
  have h0_not_barrier_img : (0 : Fin N → ℝ) ∉ logO '' barrier := by
    rintro ⟨x, hx, hx0⟩
    have hx0' : x = 0 := hlogO_inj x (hC2_4 x hx.1) 0 (hC1_4 0 h0C) (hx0.trans hlogO_zero.symm)
    subst hx0'
    exact hx.2 (mem_interior_iff_mem_nhds.mpr hC_nhds)
  obtain ⟨r₀, hr₀_pos, hr₀_disj⟩ :=
    Metric.isOpen_iff.mp hbarrier_img_closed.isOpen_compl 0 h0_not_barrier_img
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hr_lt : r < r₀ := half_lt_self hr₀_pos
  have hbarrier_ball : ∀ x ∈ C + C, ‖logO x‖ ≤ r → x ∈ interior C := by
    intro x hx hnorm
    by_contra hni
    have hmem : logO x ∈ logO '' barrier := ⟨x, ⟨hx, hni⟩, rfl⟩
    have hball : logO x ∈ Metric.ball 0 r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hnorm.trans_lt hr_lt
    exact hr₀_disj hball hmem
  have hK_add_of_le : ∀ v ∈ K, ∀ w ∈ K, ‖v + w‖ ≤ r → v + w ∈ K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hnorm
    have hxy_CC : x + y ∈ C + C := Set.add_mem_add hx hy
    have hlog_eq : logO (x + y) = logO x + logO y := hlogO_add x (hC1_3 x hx) y (hC1_3 y hy)
    exact ⟨x + y, interior_subset (hbarrier_ball (x + y) hxy_CC (hlog_eq ▸ hnorm)), hlog_eq⟩
  let eE : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearEquiv
  have heE_norm_le : ∀ v : EuclideanSpace ℝ (Fin N), ‖eE v‖ ≤ ‖v‖ := fun v ↦
    pi_norm_le_iff_of_nonneg (norm_nonneg v) |>.mpr fun i ↦ PiLp.norm_apply_le v i
  let cN : ℝ := ‖eE.symm.toContinuousLinearMap‖ + 1
  have hcN_pos : 0 < cN := by positivity
  have heE_symm_norm_le : ∀ w : Fin N → ℝ, ‖eE.symm w‖ ≤ cN * ‖w‖ := fun w ↦
    (eE.symm.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))
  have hray_of_tendsto : ∀ (x_seq : ℕ → O) (u : Fin N → ℝ),
      (∀ n, x_seq n ∈ C) →
      (∀ n, logO (x_seq n) ≠ 0) →
      Tendsto (fun n ↦ logO (x_seq n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ‖logO (x_seq n)‖⁻¹ • logO (x_seq n)) atTop (𝓝 u) →
      ∀ t : ℝ, |t| ≤ r / 2 → t • u ∈ K := by
    intro x_seq u hxC hv_ne hv_lim hu_lim t ht
    have hpos_ray : ∀ s : ℝ, 0 ≤ s → s ≤ r / 2 → s • u ∈ K := by
      intro s hs0 hs_le
      have hkm : ∀ᶠ n in atTop,
          ‖logO (x_seq n)‖ ≤ r / 2 ∧
            ((Nat.floor (s / ‖logO (x_seq n)‖) : ℕ) • logO (x_seq n)) ∈ K := by
        filter_upwards [hv_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hr_pos))] with n hn
        rw [dist_zero_right] at hn
        refine ⟨hn.le, ?_⟩
        let v := logO (x_seq n)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hv_ne n)
        let jmax : ℕ := Nat.floor (s / ‖v‖)
        have hstep : ∀ j ≤ jmax, j • x_seq n ∈ C ∧ logO (j • x_seq n) = (j : ℝ) • v := by
          intro j hj
          induction j with
          | zero => simp [h0C, hlogO_zero]
          | succ j ih =>
            obtain ⟨hjC, hjlog⟩ := ih (Nat.le_of_succ_le hj)
            have hj1_le : (j + 1 : ℝ) * ‖v‖ ≤ r := by
              have hjk : (j + 1 : ℝ) ≤ jmax := by exact_mod_cast hj
              have hk_le : (jmax : ℝ) * ‖v‖ ≤ s :=
                (le_div_iff₀ hv_pos).mp (Nat.floor_le (by positivity))
              calc (j + 1 : ℝ) * ‖v‖ ≤ (jmax : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hjk hv_pos.le
                _ ≤ s := hk_le
                _ ≤ r / 2 := hs_le
                _ ≤ r := half_le_self hr_pos.le
            have hadd_CC : (j + 1) • x_seq n ∈ C + C := by
              rw [succ_nsmul]
              exact Set.add_mem_add hjC (hxC n)
            have hadd_log : logO ((j + 1) • x_seq n) = ((j + 1 : ℕ) : ℝ) • v := by
              rw [succ_nsmul, hlogO_add _ (hC1_3 _ hjC) _ (hC1_3 _ (hxC n)), hjlog]
              push_cast
              rw [add_smul, one_smul]
            have hnorm_le : ‖logO ((j + 1) • x_seq n)‖ ≤ r := by
              rw [hadd_log, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
              simpa [Nat.cast_add, Nat.cast_one] using hj1_le
            exact ⟨interior_subset (hbarrier_ball _ hadd_CC hnorm_le), hadd_log⟩
        obtain ⟨hkC, hklog⟩ := hstep jmax le_rfl
        exact ⟨jmax • x_seq n, hkC, by simpa [← Nat.cast_smul_eq_nsmul ℝ] using hklog⟩
      have hseq_lim :
          Tendsto (fun n ↦ (Nat.floor (s / ‖logO (x_seq n)‖) : ℕ) • logO (x_seq n))
            atTop (𝓝 (s • u)) := by
        have hcoef :
            Tendsto (fun n ↦ (Nat.floor (s / ‖logO (x_seq n)‖) : ℝ) * ‖logO (x_seq n)‖)
              atTop (𝓝 s) := by
          have hnorm_lim : Tendsto (fun n ↦ ‖logO (x_seq n)‖) atTop (𝓝 0) := by
            simpa using hv_lim.norm
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_lim
          have hv_pos : 0 < ‖logO (x_seq n)‖ := norm_pos_iff.mpr (hv_ne n)
          have h1 : (Nat.floor (s / ‖logO (x_seq n)‖) : ℝ) * ‖logO (x_seq n)‖ ≤ s :=
            (le_div_iff₀ hv_pos).mp (Nat.floor_le (by positivity))
          have h2 : s < ((Nat.floor (s / ‖logO (x_seq n)‖) : ℝ) + 1) * ‖logO (x_seq n)‖ :=
            (div_lt_iff₀ hv_pos).mp (Nat.lt_floor_add_one (s / ‖logO (x_seq n)‖))
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have hsmul_lim := hcoef.smul hu_lim
        refine hsmul_lim.congr (fun n ↦ ?_)
        have hv_pos : 0 < ‖logO (x_seq n)‖ := norm_pos_iff.mpr (hv_ne n)
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_assoc,
          mul_inv_cancel₀ hv_pos.ne', mul_one]
      exact hK_closed.mem_of_tendsto hseq_lim (hkm.mono fun _ h ↦ h.2)
    rcases le_total 0 t with ht0 | ht0
    · exact hpos_ray t ht0 (by simpa [abs_of_nonneg ht0] using ht)
    · have hnt : 0 ≤ -t := neg_nonneg.mpr ht0
      have hmem := hpos_ray (-t) hnt (by simpa [abs_of_nonpos ht0] using ht)
      simpa [neg_smul] using hK_symm ((-t) • u) hmem
  let tanDir : Set (EuclideanSpace ℝ (Fin N)) :=
    {u | ‖eE u‖ ≤ 1 ∧ ∀ t : ℝ, |t| ≤ r / 2 → t • eE u ∈ K}
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ tanDir
  have hsp : Submodule.span ℝ ((V.subtype) ⁻¹' tanDir) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (show (⟨y, Submodule.subset_span hy⟩ : V) ∈ _ from hy)
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
    | smul a y _ ihy => exact Submodule.smul_mem _ a ihy
  obtain ⟨bSet, hbSet_sub, hbSet_span, hbSet_li⟩ :=
    exists_linearIndependent ℝ ((V.subtype) ⁻¹' tanDir)
  let k : ℕ := Module.finrank ℝ V
  have hspan_top : Submodule.span ℝ (bSet : Set V) = ⊤ := hbSet_span.trans hsp
  let bV : Module.Basis bSet ℝ V := Module.Basis.mk hbSet_li (by simp [hspan_top])
  have : Finite bSet := Module.Finite.finite_basis bV
  let : Fintype bSet := Fintype.ofFinite bSet
  have hcard : Fintype.card bSet = k := by
    rw [← Module.finrank_eq_card_basis bV]
  let eFin : Fin k ≃ bSet := (finCongr hcard.symm).trans (Fintype.equivFin bSet).symm
  let b : Module.Basis (Fin k) ℝ V := bV.reindex eFin.symm
  have hb_mem : ∀ i : Fin k, (b i : EuclideanSpace ℝ (Fin N)) ∈ tanDir := fun i ↦ by
    have h1 : b i = (eFin i : V) := by simp [b, bV]
    rw [h1]
    exact hbSet_sub (eFin i).2
  let M_tot : ℝ := (∑ i : Fin k, ‖(b.coord i).toContinuousLinearMap‖) + 1
  have hM_tot_pos : 0 < M_tot := by positivity
  let δV : ℝ := r / (2 * M_tot)
  have hδV_pos : 0 < δV := div_pos hr_pos (by positivity)
  have hV_ball_K : ∀ v : V, ‖v‖ ≤ δV → eE (v : EuclideanSpace ℝ (Fin N)) ∈ K := by
    intro v hv
    have hcoord_sum : ∑ i : Fin k, |b.repr v i| ≤ r / 2 := by
      calc ∑ i : Fin k, |b.repr v i|
          ≤ ∑ i : Fin k, ‖(b.coord i).toContinuousLinearMap‖ * ‖v‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [Real.norm_eq_abs] using (b.coord i).toContinuousLinearMap.le_opNorm v
        _ = (∑ i : Fin k, ‖(b.coord i).toContinuousLinearMap‖) * ‖v‖ := by
              rw [Finset.sum_mul]
        _ ≤ M_tot * δV := mul_le_mul (by linarith) hv (norm_nonneg _) hM_tot_pos.le
        _ = r / 2 := by dsimp [δV]; field_simp [hM_tot_pos.ne']
    have hv_eq : (v : EuclideanSpace ℝ (Fin N)) =
        ∑ i : Fin k, (b.repr v i) • (b i : EuclideanSpace ℝ (Fin N)) := by
      have h1 : V.subtype v = V.subtype (∑ i : Fin k, (b.repr v i) • b i) :=
        congrArg V.subtype (b.sum_repr v).symm
      rw [map_sum] at h1
      exact h1
    have hsum_step : ∀ s : Finset (Fin k),
        eE (∑ i ∈ s, (b.repr v i) • (b i : EuclideanSpace ℝ (Fin N))) ∈ K ∧
          ‖eE (∑ i ∈ s, (b.repr v i) • (b i : EuclideanSpace ℝ (Fin N)))‖ ≤
            ∑ i ∈ s, |b.repr v i| := by
      intro s
      induction s using Finset.induction with
      | empty => simp [h0_K]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, map_add, Finset.sum_insert hi]
        have hi_norm : |b.repr v i| ≤ r / 2 :=
          (Finset.single_le_sum (f := fun j ↦ |b.repr v j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i)).trans hcoord_sum
        have hterm_K : eE ((b.repr v i) • (b i : EuclideanSpace ℝ (Fin N))) ∈ K := by
          rw [map_smul]
          exact (hb_mem i).2 (b.repr v i) hi_norm
        have hterm_norm :
            ‖eE ((b.repr v i) • (b i : EuclideanSpace ℝ (Fin N)))‖ ≤ |b.repr v i| := by
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hb_mem i).1
        have hsum_norm :
            ‖eE ((b.repr v i) • (b i : EuclideanSpace ℝ (Fin N))) +
                eE (∑ j ∈ s, (b.repr v j) • (b j : EuclideanSpace ℝ (Fin N)))‖ ≤
              |b.repr v i| + ∑ j ∈ s, |b.repr v j| :=
          (norm_add_le _ _).trans (add_le_add hterm_norm ih.2)
        have hle_r : |b.repr v i| + ∑ j ∈ s, |b.repr v j| ≤ r := by
          have hsub : |b.repr v i| + ∑ j ∈ s, |b.repr v j| ≤ ∑ j : Fin k, |b.repr v j| := by
            calc |b.repr v i| + ∑ j ∈ s, |b.repr v j|
                = ∑ j ∈ insert i s, |b.repr v j| :=
                  (Finset.sum_insert (f := fun j ↦ |b.repr v j|) hi).symm
              _ ≤ ∑ j : Fin k, |b.repr v j| :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
          exact hsub.trans (hcoord_sum.trans (half_le_self hr_pos.le))
        exact ⟨hK_add_of_le _ hterm_K _ ih.1 (hsum_norm.trans hle_r), hsum_norm⟩
    simpa [hv_eq] using (hsum_step Finset.univ).1
  have hlogO_mem_V : ∃ δO : ℝ, 0 < δO ∧
      ∀ x ∈ C, ‖logO x‖ < δO → eE.symm (logO x) ∈ V := by
    by_contra hnot
    push Not at hnot
    let r_n (n : ℕ) : ℝ := (min r (δV / (cN + 1))) / (n + 1 : ℝ)
    have hr_n_pos (n : ℕ) : 0 < r_n n := div_pos (lt_min hr_pos (by positivity)) (by positivity)
    choose x_seq hx_mem hx_norm hx_notV using fun n : ℕ ↦ hnot (r_n n) (hr_n_pos n)
    let w_seq : ℕ → EuclideanSpace ℝ (Fin N) := fun n ↦ eE.symm (logO (x_seq n))
    let p_seq : ℕ → V := fun n ↦ V.orthogonalProjectionOnto (w_seq n)
    have hp_norm_le : ∀ n : ℕ, ‖p_seq n‖ ≤ δV := fun n ↦ by
      have h1 : ‖p_seq n‖ ≤ ‖w_seq n‖ :=
        (V.orthogonalProjectionOnto.le_opNorm (w_seq n)).trans
          (mul_le_of_le_one_left (norm_nonneg _) V.orthogonalProjectionOnto_norm_le)
      have h2 : ‖w_seq n‖ ≤ cN * ‖logO (x_seq n)‖ := heE_symm_norm_le _
      have h3 : ‖logO (x_seq n)‖ < δV / (cN + 1) :=
        (hx_norm n).trans_le ((div_le_self (by positivity) (by linarith)).trans (min_le_right _ _))
      calc ‖p_seq n‖ ≤ cN * ‖logO (x_seq n)‖ := h1.trans h2
        _ ≤ cN * (δV / (cN + 1)) := mul_le_mul_of_nonneg_left h3.le hcN_pos.le
        _ ≤ (cN + 1) * (δV / (cN + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δV := mul_div_cancel₀ _ (by positivity)
    have hp_K : ∀ n : ℕ, eE (p_seq n : EuclideanSpace ℝ (Fin N)) ∈ K :=
      fun n ↦ hV_ball_K (p_seq n) (hp_norm_le n)
    choose y_seq hy_mem hy_log using hp_K
    let z_seq : ℕ → O := fun n ↦ x_seq n - y_seq n
    have hz_CC (n : ℕ) : z_seq n ∈ C + C := by
      change x_seq n - y_seq n ∈ C + C
      rw [sub_eq_add_neg]
      exact Set.add_mem_add (hx_mem n) (hC_symm (y_seq n) (hy_mem n))
    have hz_log (n : ℕ) :
        logO (z_seq n) = eE (w_seq n - (p_seq n : EuclideanSpace ℝ (Fin N))) := by
      have hny : -y_seq n ∈ C := hC_symm (y_seq n) (hy_mem n)
      rw [show z_seq n = x_seq n + (-y_seq n) from sub_eq_add_neg _ _,
        hlogO_add _ (hC1_3 _ (hx_mem n)) _ (hC1_3 _ hny),
        hlogO_neg _ (hC1_4 _ (hy_mem n)), hy_log n, map_sub]
      rfl
    have hz_norm_le (n : ℕ) : ‖logO (z_seq n)‖ ≤ cN * ‖logO (x_seq n)‖ := by
      rw [hz_log n]
      calc ‖eE (w_seq n - (p_seq n : EuclideanSpace ℝ (Fin N)))‖
          ≤ ‖w_seq n - (p_seq n : EuclideanSpace ℝ (Fin N))‖ := heE_norm_le _
        _ ≤ ‖w_seq n‖ := by
            have hstar : w_seq n - (p_seq n : EuclideanSpace ℝ (Fin N)) =
                (Vᗮ.orthogonalProjectionOnto (w_seq n) : EuclideanSpace ℝ (Fin N)) :=
              (Submodule.starProjection_orthogonal_val (K := V) (w_seq n)).symm
            rw [hstar]
            change ‖Vᗮ.orthogonalProjectionOnto (w_seq n)‖ ≤ ‖w_seq n‖
            exact (Vᗮ.orthogonalProjectionOnto.le_opNorm (w_seq n)).trans
              (mul_le_of_le_one_left (norm_nonneg _) Vᗮ.orthogonalProjectionOnto_norm_le)
        _ ≤ cN * ‖logO (x_seq n)‖ := heE_symm_norm_le _
    have hz_ne (n : ℕ) : logO (z_seq n) ≠ 0 := by
      intro h0
      rw [hz_log n, map_eq_zero_iff eE (eE.injective)] at h0
      have hmem : w_seq n ∈ V := by
        rw [sub_eq_zero.mp h0]
        exact (p_seq n).2
      exact hx_notV n hmem
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (cN * (min r (δV / (cN + 1))) / r)
    let z' : ℕ → O := fun n ↦ z_seq (n + N₀)
    have hrn_tend : Tendsto r_n atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [r_n] using tendsto_const_nhds.div_atTop hden
    have hz'_C : ∀ n, z' n ∈ C := fun n ↦ by
      refine interior_subset (hbarrier_ball (z' n) (hz_CC (n + N₀)) ?_)
      have hbound : ‖logO (z' n)‖ ≤ cN * r_n (n + N₀) :=
        (hz_norm_le (n + N₀)).trans (mul_le_mul_of_nonneg_left (hx_norm (n + N₀)).le hcN_pos.le)
      have hle_r : cN * r_n (n + N₀) ≤ r := by
        have hposN : (0 : ℝ) < (n + N₀ : ℕ) + 1 := by positivity
        have hN₀_le : (N₀ : ℝ) ≤ (n + N₀ : ℕ) + 1 := by
          exact_mod_cast (by omega : N₀ ≤ n + N₀ + 1)
        have hdiv : cN * (min r (δV / (cN + 1))) / ((n + N₀ : ℕ) + 1 : ℝ) ≤ r := by
          rw [div_le_iff₀ hposN]
          have h1 := (div_lt_iff₀ hr_pos).mp hN₀
          calc cN * min r (δV / (cN + 1)) ≤ (N₀ : ℝ) * r := h1.le
            _ = r * (N₀ : ℝ) := mul_comm _ _
            _ ≤ r * ((n + N₀ : ℕ) + 1 : ℝ) := mul_le_mul_of_nonneg_left hN₀_le hr_pos.le
        simpa [r_n, mul_div_assoc] using hdiv
      exact hbound.trans hle_r
    have hz'_lim : Tendsto (fun n ↦ logO (z' n)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hrn_tend.comp (tendsto_add_atTop_nat N₀)).const_mul cN)
      simpa using (hz_norm_le (n + N₀)).trans
        (mul_le_mul_of_nonneg_left (hx_norm (n + N₀)).le hcN_pos.le)
    let u_seq : ℕ → Fin N → ℝ := fun n ↦ ‖logO (z' n)‖⁻¹ • logO (z' n)
    have hu_sphere : ∀ n, u_seq n ∈ Metric.sphere (0 : Fin N → ℝ) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      have hpos : 0 < ‖logO (z' n)‖ := norm_pos_iff.mpr (hz_ne (n + N₀))
      simp [u_seq, norm_smul, inv_mul_cancel₀ hpos.ne']
    obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : Fin N → ℝ) 1).tendsto_subseq hu_sphere
    have hu_ray : ∀ t : ℝ, |t| ≤ r / 2 → t • u ∈ K :=
      hray_of_tendsto (z' ∘ φ) u (fun n ↦ hz'_C (φ n)) (fun n ↦ hz_ne (φ n + N₀))
        (hz'_lim.comp hφ_mono.tendsto_atTop) hu_tend
    have hu_tan : eE.symm u ∈ tanDir := by
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_sphere, dist_zero_right] using hu_mem.le
      · intro t ht; simpa using hu_ray t ht
    have hu_V : eE.symm u ∈ V := Submodule.subset_span hu_tan
    have hu_perp : eE.symm u ∈ Vᗮ := by
      have hperp_seq : ∀ n, eE.symm (u_seq (φ n)) ∈ Vᗮ := fun n ↦ by
        have hdiff : w_seq (φ n + N₀) - (p_seq (φ n + N₀) : EuclideanSpace ℝ (Fin N)) ∈ Vᗮ :=
          V.sub_starProjection_mem_orthogonal (w_seq (φ n + N₀))
        have heq : eE.symm (u_seq (φ n)) =
            ‖logO (z' (φ n))‖⁻¹ •
              (w_seq (φ n + N₀) - (p_seq (φ n + N₀) : EuclideanSpace ℝ (Fin N))) := by
          dsimp [u_seq, z']
          rw [hz_log (φ n + N₀), map_smul, eE.symm_apply_apply]
        rw [heq]
        exact Vᗮ.smul_mem _ hdiff
      have hclosed_perp : IsClosed (Vᗮ : Set (EuclideanSpace ℝ (Fin N))) :=
        V.isClosed_orthogonal
      exact hclosed_perp.mem_of_tendsto (eE.symm.continuous.continuousAt.tendsto.comp hu_tend)
        (Eventually.of_forall hperp_seq)
    have hu0 : eE.symm u = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal V (eE.symm u)).mp hu_perp (eE.symm u) hu_V)
    have hu_eq0 : u = 0 := by simpa using congrArg eE hu0
    have hu_norm1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
    rw [hu_eq0, norm_zero] at hu_norm1
    linarith
  obtain ⟨δO, hδO_pos, hδO_mem⟩ := hlogO_mem_V
  exact ⟨V, δV, δO, hδV_pos, hδO_pos, hV_ball_K, hδO_mem⟩

/-- Given a local logarithm `logO : O → (Fin N → ℝ)` of a locally injective torus homomorphism
`Φ : O →ₜ+ UnitAddTorus (Fin N)` on a compact symmetric neighborhood `C` of `0`, there exist
`k : ℕ` and a continuous open homomorphism `f : (Fin k → ℝ) →ₜ+ O` with open range and discrete
kernel. -/
private lemma exists_local_tangent_lift {O : Type*} [AddCommGroup O] [TopologicalSpace O]
    [IsTopologicalAddGroup O]
    {N : ℕ} (Φ : O →ₜ+ UnitAddTorus (Fin N)) (logO : O → (Fin N → ℝ)) {C : Set O}
    (hC_comp : IsCompact C) (hC_nhds : C ∈ 𝓝 (0 : O)) (hC_symm : ∀ x ∈ C, -x ∈ C)
    (hlogO_cont : ContinuousOn logO (C + C + C + C))
    (hlogO_zero : logO 0 = 0)
    (hlogO_neg : ∀ x ∈ C + C + C + C, logO (-x) = -logO x)
    (hlogO_add : ∀ x ∈ C + C + C, ∀ y ∈ C + C + C, logO (x + y) = logO x + logO y)
    (hlogO_inj : ∀ x ∈ C + C + C + C, ∀ y ∈ C + C + C + C, logO x = logO y → x = y)
    (hΦ_proj : ∀ x ∈ C, Φ x = piRealToUnitAddTorus N (logO x))
    (hΦ_inj : ∀ x ∈ C + C, ∀ y ∈ C + C, Φ x = Φ y → x = y) :
    ∃ (k : ℕ) (f : (Fin k → ℝ) →ₜ+ O),
      IsOpenMap f ∧ IsOpen (Set.range f) ∧
        DiscreteTopology (AddMonoidHom.ker (f : (Fin k → ℝ) →+ O)) := by
  classical
  have h0C : (0 : O) ∈ C := mem_of_mem_nhds hC_nhds
  have hC1_4 : ∀ x ∈ C, x ∈ C + C + C + C := fun x hx ↦ by
    simpa using Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hx h0C) h0C) h0C
  let eE : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearEquiv
  obtain ⟨V, δV, δO, hδV_pos, hδO_pos, hV_ball_K, hδO_mem⟩ :=
    exists_tangent_subspace logO hC_comp hC_nhds hC_symm hlogO_cont hlogO_zero hlogO_neg
      hlogO_add hlogO_inj
  let k : ℕ := Module.finrank ℝ V
  let b : Module.Basis (Fin k) ℝ V := Module.finBasis ℝ V
  let L₀ : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    V.subtype.comp (b.equivFun.symm : (Fin k → ℝ) →ₗ[ℝ] V)
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ) := eE.toLinearMap.comp L₀
  have hL_inj : Function.Injective L :=
    eE.injective.comp (V.injective_subtype.comp b.equivFun.symm.injective)
  let L_cont : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) := L₀.toContinuousLinearMap
  let ML : ℝ := ‖L_cont‖ + 1
  have hML_pos : 0 < ML := by positivity
  let δ : ℝ := δV / ML
  have hδ_pos : 0 < δ := div_pos hδV_pos hML_pos
  have hL_ball_K : ∀ v : Fin k → ℝ, ‖v‖ ≤ δ → L v ∈ logO '' C := by
    intro v hv
    have hv_norm : ‖(b.equivFun.symm v : V)‖ ≤ δV := by
      have h1 : ‖L₀ v‖ = ‖b.equivFun.symm v‖ := rfl
      rw [← h1]
      calc ‖L_cont v‖ ≤ ‖L_cont‖ * ‖v‖ := L_cont.le_opNorm v
        _ ≤ ML * (δV / ML) := mul_le_mul (by linarith) hv (norm_nonneg _) hML_pos.le
        _ = δV := mul_div_cancel₀ _ hML_pos.ne'
    exact hV_ball_K (b.equivFun.symm v) hv_norm
  -- Construct coordinatewise 1-parameter subgroups `γ i : ℝ →ₜ+ O` lifting `t ↦ L (Pi.single i t)`.
  have hcoord_lift : ∀ i : Fin k, ∃ γ : ℝ →ₜ+ O, ∀ t : ℝ,
      Φ (γ t) = piRealToUnitAddTorus N (L (Pi.single i t)) := by
    intro i
    let ei : Fin k → ℝ := Pi.single i (1 : ℝ)
    let vi : Fin N → ℝ := L ei
    let εi : ℝ := δ / (‖ei‖ + 1)
    have hεi_pos : 0 < εi := by positivity
    have hcov_ball : ∀ t ∈ Set.Icc (-εi) εi, ∃ x ∈ C, logO x = t • vi := by
      intro t ht
      have hnorm : ‖t • ei‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖ei‖ ≤ εi * (‖ei‖ + 1) :=
              mul_le_mul (abs_le.mpr ht) (by linarith) (norm_nonneg _) (by positivity)
          _ = δ := div_mul_cancel₀ _ (by positivity)
      obtain ⟨x, hx, hxlog⟩ := hL_ball_K (t • ei) hnorm
      exact ⟨x, hx, by simpa [vi, map_smul] using hxlog⟩
    choose γ₀ hγ₀_mem hγ₀_proj using fun t : Set.Icc (-εi) εi ↦ hcov_ball t.1 t.2
    let γ₀' : ℝ → O := fun t ↦ if ht : t ∈ Set.Icc (-εi) εi then γ₀ ⟨t, ht⟩ else 0
    have hγ₀'_mem : ∀ t ∈ Set.Icc (-εi) εi, γ₀' t ∈ C := fun t ht ↦ by
      dsimp only [γ₀']
      rw [dite_eq_left ht]
      exact hγ₀_mem ⟨t, ht⟩
    have hγ₀'_proj : ∀ t ∈ Set.Icc (-εi) εi, logO (γ₀' t) = t • vi := fun t ht ↦ by
      dsimp only [γ₀']
      rw [dite_eq_left ht]
      exact hγ₀_proj ⟨t, ht⟩
    have hpinjC : Function.Injective fun x : C ↦ logO x.1 := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦
      Subtype.ext (hlogO_inj x (hC1_4 x hx) y (hC1_4 y hy) hxy)
    have hcont_pC : Continuous fun x : C ↦ logO x.1 :=
      (hlogO_cont.mono hC1_4).comp_continuous continuous_subtype_val fun x ↦ x.2
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
    have hembC : Topology.IsEmbedding fun x : C ↦ logO x.1 :=
      (hcont_pC.isClosedEmbedding hpinjC).isEmbedding
    have hγ₀'_cont : ContinuousOn γ₀' (Set.Icc (-εi) εi) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let liftMap : Set.Icc (-εi) εi → C := fun t ↦ ⟨γ₀' t.1, hγ₀'_mem t.1 t.2⟩
      have hlift_cont : Continuous liftMap := by
        rw [hembC.continuous_iff]
        have hcomp : (fun x : C ↦ logO x.1) ∘ liftMap = fun t : Set.Icc (-εi) εi ↦ t.1 • vi := by
          ext t
          exact congrFun (hγ₀'_proj t.1 t.2) _
        rw [hcomp]
        exact continuous_subtype_val.smul continuous_const
      exact continuous_subtype_val.comp hlift_cont
    let ψ : ℝ →+ UnitAddTorus (Fin N) :=
      { toFun t := piRealToUnitAddTorus N (t • vi)
        map_zero' := by simp
        map_add' s t := by simp [add_smul, map_add] }
    have hγ₀'_Φ : ∀ t ∈ Set.Icc (-εi) εi, Φ (γ₀' t) = ψ t := fun t ht ↦ by
      rw [hΦ_proj (γ₀' t) (hγ₀'_mem t ht), hγ₀'_proj t ht]
      rfl
    obtain ⟨γ, hγ⟩ := extend_local_one_param (Φ : O →+ UnitAddTorus (Fin N)) ψ h0C hΦ_inj hεi_pos
      hγ₀'_cont hγ₀'_mem hγ₀'_Φ
    refine ⟨γ, fun t ↦ ?_⟩
    have hpi : t • ei = Pi.single i t := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [ei]
      · simp [ei, Pi.single_eq_of_ne hij]
    change (Φ : O →+ UnitAddTorus (Fin N)) (γ t) = _
    rw [hγ t]
    change piRealToUnitAddTorus N (t • L ei) = piRealToUnitAddTorus N (L (Pi.single i t))
    rw [← map_smul, hpi]
  choose γ hγ using hcoord_lift
  let f : (Fin k → ℝ) →ₜ+ O :=
    { toFun v := ∑ i : Fin k, γ i (v i)
      map_zero' := by simp
      map_add' u v := by simp [map_add, Finset.sum_add_distrib]
      continuous_toFun := by fun_prop }
  have hf_Φ : ∀ v : Fin k → ℝ, Φ (f v) = piRealToUnitAddTorus N (L v) := fun v ↦ by
    change Φ (∑ i : Fin k, γ i (v i)) = _
    rw [map_sum]
    have hsum_L : ∑ i : Fin k, L (Pi.single i (v i)) = L v := by
      rw [← map_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ i : Fin k, Φ (γ i (v i))
        = ∑ i : Fin k, piRealToUnitAddTorus N (L (Pi.single i (v i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ hγ i (v i)
      _ = piRealToUnitAddTorus N (∑ i : Fin k, L (Pi.single i (v i))) := (map_sum _ _ _).symm
      _ = piRealToUnitAddTorus N (L v) := by rw [hsum_L]
  -- On a small ball `‖v‖ ≤ δ₂`, `f v ∈ C` and `logO (f v) = L v`.
  have hf_preC : f ⁻¹' C ∈ 𝓝 (0 : Fin k → ℝ) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simpa using hC_nhds)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_C⟩ := Metric.mem_nhds_iff.mp hf_preC
  let δ₂ : ℝ := min δ (δ₁ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min hδ_pos (half_pos hδ₁_pos)
  have hf_ball_C : ∀ v : Fin k → ℝ, ‖v‖ ≤ δ₂ → f v ∈ C ∧ logO (f v) = L v := by
    intro v hv
    have hvC : f v ∈ C := hδ₁_C (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)))
    have hvδ : ‖v‖ ≤ δ := hv.trans (min_le_left _ _)
    obtain ⟨x, hxC, hxlog⟩ := hL_ball_K v hvδ
    have hΦ_eq : Φ (f v) = Φ x := by
      rw [hf_Φ v, hΦ_proj x hxC, hxlog]
    have hfx : f v = x :=
      hΦ_inj (f v) (by simpa using Set.add_mem_add hvC h0C) x
        (by simpa using Set.add_mem_add hxC h0C) hΦ_eq
    exact ⟨hvC, hfx ▸ hxlog⟩
  -- Left inverse `invL` to `L` on `eE '' V` via orthogonal projection onto `V`.
  let invL : (Fin N → ℝ) →L[ℝ] (Fin k → ℝ) :=
    (b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap.comp
      V.orthogonalProjectionOnto).comp eE.symm.toContinuousLinearMap
  have hL_invL : ∀ w : Fin N → ℝ, eE.symm w ∈ V → L (invL w) = w := fun w hw ↦ by
    let v₀ : V := ⟨eE.symm w, hw⟩
    have hproj : V.orthogonalProjectionOnto (eE.symm w) = v₀ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v₀
    change eE ((b.equivFun.symm (b.equivFun (V.orthogonalProjectionOnto (eE.symm w))) : V) :
      EuclideanSpace ℝ (Fin N)) = w
    rw [hproj, b.equivFun.symm_apply_apply]
    exact eE.apply_symm_apply w
  have hf_ball_nhds : ∀ ε > 0, f '' Metric.ball 0 ε ∈ 𝓝 (0 : O) := by
    intro ε hε
    let ε' : ℝ := min ε δ₂
    have hε'_pos : 0 < ε' := lt_min hε hδ₂_pos
    let η : ℝ := min δO (ε' / (‖invL‖ + 1))
    have hη_pos : 0 < η := lt_min hδO_pos (by positivity)
    let U : Set O := interior C ∩ logO ⁻¹' Metric.ball 0 η
    have hU_nhds : U ∈ 𝓝 (0 : O) := by
      refine Filter.inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hC_nhds)) ?_
      have hlogO_at0 : ContinuousAt logO 0 :=
        hlogO_cont.continuousAt (Filter.mem_of_superset hC_nhds hC1_4)
      exact hlogO_at0.preimage_mem_nhds (by simpa [hlogO_zero] using Metric.ball_mem_nhds 0 hη_pos)
    refine Filter.mem_of_superset hU_nhds fun x hx ↦ ?_
    have hxC : x ∈ C := interior_subset hx.1
    have hx_norm : ‖logO x‖ < η := by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
    have hxV : eE.symm (logO x) ∈ V := hδO_mem x hxC (hx_norm.trans_le (min_le_left _ _))
    let v : Fin k → ℝ := invL (logO x)
    have hLv : L v = logO x := hL_invL (logO x) hxV
    have hv_norm : ‖v‖ < ε' := by
      have hpos : 0 < ‖invL‖ + 1 := by positivity
      calc ‖v‖ ≤ ‖invL‖ * ‖logO x‖ := invL.le_opNorm (logO x)
        _ ≤ (‖invL‖ + 1) * ‖logO x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖invL‖ + 1) * η := mul_lt_mul_of_pos_left hx_norm hpos
        _ ≤ (‖invL‖ + 1) * (ε' / (‖invL‖ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
        _ = ε' := mul_div_cancel₀ _ hpos.ne'
    have hfv_info := hf_ball_C v (hv_norm.le.trans (min_le_right _ _))
    have hfx : f v = x :=
      hlogO_inj (f v) (hC1_4 _ hfv_info.1) x (hC1_4 _ hxC) (hfv_info.2.trans hLv)
    exact ⟨v, by simpa [Metric.mem_ball, dist_zero_right] using hv_norm.trans_le (min_le_left _ _),
      hfx⟩
  have hf_open : IsOpenMap f := by
    intro S hS
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨v₀, hv₀, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS v₀ hv₀
    have hnhds : (fun z : O ↦ z - f v₀) ⁻¹' (f '' Metric.ball 0 ε) ∈ 𝓝 (f v₀) := by
      have hcont : Continuous fun z : O ↦ z - f v₀ := continuous_id.sub continuous_const
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hf_ball_nhds ε hε
    refine Filter.mem_of_superset hnhds ?_
    rintro z ⟨w, hw, hzw⟩
    refine ⟨v₀ + w, hball ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hw
    · rw [map_add, hzw, add_comm, sub_add_cancel]
  have hf_range : IsOpen (Set.range f) := by
    rw [← Set.image_univ]
    exact hf_open Set.univ isOpen_univ
  have hf_ker_disc : DiscreteTopology (AddMonoidHom.ker (f : (Fin k → ℝ) →+ O)) := by
    have h0_open : IsOpen ({(0 : AddMonoidHom.ker (f : (Fin k → ℝ) →+ O))} :
        Set (AddMonoidHom.ker (f : (Fin k → ℝ) →+ O))) := by
      have heq : ({(0 : AddMonoidHom.ker (f : (Fin k → ℝ) →+ O))} :
          Set (AddMonoidHom.ker (f : (Fin k → ℝ) →+ O))) =
          Subtype.val ⁻¹' Metric.ball (0 : Fin k → ℝ) δ₂ := by
        ext ⟨v, hv⟩
        simp only [Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero, Set.mem_preimage,
          Metric.mem_ball, dist_zero_right]
        constructor
        · rintro rfl
          simpa using hδ₂_pos
        · intro hv_lt
          have hfv := (hf_ball_C v hv_lt.le).2
          have hfv0 : f v = 0 := hv
          rw [hfv0, hlogO_zero] at hfv
          have hLv0 : L v = 0 := hfv.symm
          exact hL_inj (by rw [hLv0, map_zero])
      rw [heq]
      exact Metric.isOpen_ball.preimage continuous_subtype_val
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have htr : ({x} : Set (AddMonoidHom.ker (f : (Fin k → ℝ) →+ O))) =
        (fun y ↦ y - x) ⁻¹' {0} := by
      ext y
      simp [sub_eq_zero]
    rw [htr]
    exact h0_open.preimage (continuous_id.sub continuous_const)
  exact ⟨k, f, hf_open, hf_range, hf_ker_disc⟩

/-- Given an open subgroup `O` of a Hausdorff locally compact abelian group `G` and a continuous
homomorphism `Φ : O →ₜ+ UnitAddTorus (Fin N)` whose kernel is trivial on an open neighborhood `W`
of `0`, there exist `k : ℕ` and a continuous open homomorphism `f : (Fin k → ℝ) →ₜ+ O` with open
range and discrete kernel. -/
theorem exists_open_local_tangent_lift {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    (O : OpenAddSubgroup G) (N : ℕ) (Φ : O →ₜ+ UnitAddTorus (Fin N))
    (W : Set O) (hW_open : IsOpen W) (h0W : (0 : O) ∈ W)
    (hW_ker : ∀ q ∈ W, Φ q = 0 → q = 0) :
    ∃ (k : ℕ) (f : (Fin k → ℝ) →ₜ+ O),
      IsOpenMap f ∧ IsOpen (Set.range f) ∧
        DiscreteTopology (AddMonoidHom.ker (f : (Fin k → ℝ) →+ O)) := by
  obtain ⟨C, logO, hC_comp, hC_nhds, hC_symm, hlogO_cont, hlogO_zero, hlogO_neg, hlogO_add,
    hlogO_inj, hΦ_proj, hΦ_inj⟩ :=
    exists_local_chart_data O N Φ W hW_open h0W hW_ker
  exact exists_local_tangent_lift Φ logO hC_comp hC_nhds hC_symm hlogO_cont hlogO_zero
    hlogO_neg hlogO_add hlogO_inj hΦ_proj hΦ_inj

end SchwartzBruhat

end
