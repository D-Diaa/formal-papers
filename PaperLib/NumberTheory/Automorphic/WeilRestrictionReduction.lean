module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.NumberTheory.Automorphic.StrongApproximation
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticLattices
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import TauCeti.NumberTheory.NumberField.Global.Adeles.InfiniteBaseChange
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.PointTopology.WeilRestriction

/-!
# Adelic-to-Archimedean Reduction and Weil-Restriction Point Identifications

This module provides the topological, measure-theoretic, and adelic-point reduction infrastructure
under standard Lean axioms:

1. **Adelic-to-archimedean lattice and uniform-lattice reduction**: for locally compact
   second-countable groups $G_\infty, G_f$, a discrete diagonal image $\Gamma \le G_\infty \times
   G_f$, and a compact open level subgroup $K_f \le G_f$ with finite double-coset space
   $\iota_f(G_{\mathrm{rat}}) \backslash G_f / K_f$, $\Gamma$ is a uniform lattice (resp. a Haar
   lattice) in $G_\infty \times G_f$ if and only if every archimedean congruence subgroup
   $\Gamma_{K_f}(c)$ is a uniform lattice (resp. a Haar lattice) in $G_\infty$.
2. **Adelic point identifications and integral level subgroups under Weil restriction**:
   topological group isomorphisms identifying
   $(\mathrm{Res}_{F/\mathbb{Q}} G)(\mathbb{R}) \simeq G(F_\infty)$ and
   $(\mathrm{Res}_{F/\mathbb{Q}} G)(\mathbb{A}_{\mathbb{Q}, f}) \simeq G(\mathbb{A}_{F, f})$
   compatibly with diagonal rational points, together with an integral compact open subgroup
   $K_f^0 \le G(\mathbb{A}_{F, f})$ whose congruence subgroups correspond to arithmetic subgroups
   of $\mathrm{Res}_{F/\mathbb{Q}} G \le \mathrm{GL}_{n, \mathbb{Q}}$.

## Source correspondence

* `WeilRestrictionReduction.tex`:
  - `\label{sec:wrr-reduction}`, `\label{prop:wrr-congruence-discrete-commensurable}`,
    `\label{thm:wrr-uniform-lattice-reduction}`, `\label{thm:wrr-haar-lattice-reduction}`:
    `PaperLib.AdelicAutomorphic.discreteTopology_archimedeanCongruenceSubgroup`,
    `PaperLib.AdelicAutomorphic.commensurable_archimedeanCongruenceSubgroup`,
    `PaperLib.AdelicAutomorphic.isUniformLattice_diagRange_iff_forall_congruence`,
    `PaperLib.AdelicAutomorphic.isLattice_diagRange_iff_forall_congruence`.
  - `\label{prop:wrr-point-identifications}`, `\label{prop:wrr-integral-level}`,
    `\label{thm:wrr-adelic-to-rat-criteria}`:
    `PaperLib.AdelicAutomorphic.infiniteAdeleRingRatContinuousAlgEquiv`,
    `PaperLib.AdelicAutomorphic.infiniteAdeleRingRatContinuousAlgEquiv_algebraMap`,
    `PaperLib.AdelicAutomorphic.weilRestrictionBaseChangeContinuousMulEquiv`,
    `PaperLib.AdelicAutomorphic.weilRestrictionRatPointsMulEquiv`,
    `PaperLib.AdelicAutomorphic.weilRestrictionBaseChangeContinuousMulEquiv_diag`,
    `PaperLib.AdelicAutomorphic.realPointsToArchimedeanContinuousMulEquiv`,
    `PaperLib.AdelicAutomorphic.finiteAdelicRatToFieldContinuousMulEquiv`,
    `PaperLib.AdelicAutomorphic.ratPointsToFieldMulEquiv`,
    `PaperLib.AdelicAutomorphic.exists_compact_open_arithmetic_levelSubgroup`,
    `PaperLib.AdelicAutomorphic.isUniformLattice_diagRange_iff_of_weilRestriction`,
    `PaperLib.AdelicAutomorphic.isLattice_diagRange_iff_of_weilRestriction`,
    `PaperLib.AdelicAutomorphic.subsingleton_groupLike_congr`,
    `PaperLib.AdelicAutomorphic.isUniformLattice_iff_of_prodContinuousMulEquiv_weilRestriction`,
    `PaperLib.AdelicAutomorphic.isLattice_iff_of_prodContinuousMulEquiv_weilRestriction`.
-/

public section

open CategoryTheory IsDedekindDomain Matrix MeasureTheory NumberField Topology WithConv
open scoped ENNReal NNReal NumberField Pointwise TensorProduct

namespace PaperLib.AdelicAutomorphic

/-! ### 1. General adelic-to-archimedean lattice and uniform-lattice reduction -/

section AdelicToArchimedeanReduction

variable {G_rat G_inf G_f : Type*}
  [Group G_rat]
  [Group G_inf] [TopologicalSpace G_inf] [IsTopologicalGroup G_inf]
  [Group G_f] [TopologicalSpace G_f] [IsTopologicalGroup G_f]

/-- Discreteness of an archimedean congruence subgroup $\Gamma_{K_f}(x_f) \le G_\infty$ whenever
the diagonal subgroup in $G_\infty \times G_f$ is discrete and $K_f \le G_f$ is compact. -/
theorem discreteTopology_archimedeanCongruenceSubgroup
    [LocallyCompactSpace G_inf] [T2Space G_inf] [T2Space G_f]
    (ι_inf : G_rat →* G_inf) (ι_f : G_rat →* G_f)
    (hDisc : DiscreteTopology ((ι_inf.prod ι_f).range))
    (K_f : Subgroup G_f) (hKf : IsCompact (K_f : Set G_f)) (x_f : G_f) :
    DiscreteTopology (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f) := by
  obtain ⟨W, hW_compact, hW_nhds⟩ := exists_compact_mem_nhds (1 : G_inf)
  let C_f : Set G_f := (fun k : G_f ↦ x_f * k * x_f⁻¹) '' (K_f : Set G_f)
  have hCf_compact : IsCompact C_f :=
    hKf.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hK_compact : IsCompact (W ×ˢ C_f) := hW_compact.prod hCf_compact
  have hfin_prod : (((ι_inf.prod ι_f).range : Set (G_inf × G_f)) ∩ (W ×ˢ C_f)).Finite := by
    have hraw := Subgroup.finite_coe_inter_mul_inv (ι_inf.prod ι_f).range
      hK_compact.inv (isCompact_singleton (x := (1 : G_inf × G_f)))
    have hmul1 : ({(1 : G_inf × G_f)} : Set _) * ((W ×ˢ C_f)⁻¹)⁻¹ = W ×ˢ C_f := by ext z; simp
    rwa [hmul1] at hraw
  have hsub : (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f : Set G_inf) ∩ W ⊆
      Prod.fst '' (((ι_inf.prod ι_f).range : Set (G_inf × G_f)) ∩ (W ×ˢ C_f)) := by
    rintro g ⟨hgΓ, hgW⟩
    rw [SetLike.mem_coe, Subgroup.mem_archimedeanCongruenceSubgroup_iff] at hgΓ
    obtain ⟨γ, hγK, rfl⟩ := hgΓ
    refine ⟨(ι_inf γ, ι_f γ), ⟨⟨γ, rfl⟩, hgW, ?_⟩, rfl⟩
    exact ⟨x_f⁻¹ * ι_f γ * x_f, hγK, by group⟩
  have hfin_arch :
      ((Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f : Set G_inf) ∩ W).Finite :=
    (hfin_prod.image Prod.fst).subset hsub
  have hclosed_rest : IsClosed
      (((Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f : Set G_inf) ∩ W) \ {1}) :=
    (hfin_arch.subset Set.sdiff_subset).isClosed
  have hU_nhds : W ∩ (((Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f : Set G_inf) ∩
      W) \ {1})ᶜ ∈ 𝓝 (1 : G_inf) :=
    Filter.inter_mem hW_nhds (hclosed_rest.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hU_nhds
  have hOpen1 :
      IsOpen ({(1 : Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f)} : Set _) := by
    have hsing :
        ({(1 : Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f)} : Set _) =
          Subtype.val ⁻¹' V := by
      ext ⟨x, hx⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage]
      refine ⟨fun h ↦ by cases h; exact h1V, fun hxV ↦ Subtype.ext ?_⟩
      by_contra hx1; exact (hV_sub hxV).2 ⟨⟨hx, (hV_sub hxV).1⟩, hx1⟩
    rw [hsing]; exact hV_open.preimage continuous_subtype_val
  exact discreteTopology_iff_isOpen_singleton_one.mpr hOpen1

private lemma finite_quotient_of_compact_open {A B : Subgroup G_f}
    (hA : IsCompact (A : Set G_f)) (hB : IsOpen (B : Set G_f)) :
    Finite (A ⧸ B.subgroupOf A) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace (A ⧸ B.subgroupOf A) :=
    QuotientGroup.mk_surjective.compactSpace continuous_quotient_mk'
  have hOpenCoset : ∀ q : A ⧸ B.subgroupOf A, IsOpen ({q} : Set (A ⧸ B.subgroupOf A)) := by
    intro q; induction q using QuotientGroup.induction_on with | H a =>
    change IsOpen ((QuotientGroup.mk : A → A ⧸ B.subgroupOf A) ⁻¹' {QuotientGroup.mk a})
    have hpre : (QuotientGroup.mk : A → A ⧸ B.subgroupOf A) ⁻¹' {QuotientGroup.mk a} =
        (fun x : A ↦ x⁻¹ * a) ⁻¹' (B.subgroupOf A : Set A) := by ext x; simp [QuotientGroup.eq]
    rw [hpre]
    exact (hB.preimage continuous_subtype_val).preimage (continuous_inv.mul continuous_const)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q : A ⧸ B.subgroupOf A ↦ ({q} : Set _))
    hOpenCoset fun q _ ↦ Set.mem_iUnion.mpr ⟨q, rfl⟩
  exact Set.finite_univ_iff.mp
    ((t.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset ht)

private lemma commensurable_of_compact_open {K₁ K₂ : Subgroup G_f}
    (h₁o : IsOpen (K₁ : Set G_f)) (h₁c : IsCompact (K₁ : Set G_f))
    (h₂o : IsOpen (K₂ : Set G_f)) (h₂c : IsCompact (K₂ : Set G_f)) :
    K₁.Commensurable K₂ := by
  have : Finite (K₁ ⧸ K₂.subgroupOf K₁) := finite_quotient_of_compact_open h₁c h₂o
  have : Finite (K₂ ⧸ K₁.subgroupOf K₂) := finite_quotient_of_compact_open h₂c h₁o
  exact ⟨⟨Subgroup.finiteIndex_of_finite_quotient.index_ne_zero⟩,
    ⟨Subgroup.finiteIndex_of_finite_quotient.index_ne_zero⟩⟩

omit [TopologicalSpace G_inf] [IsTopologicalGroup G_inf] in
/-- Any two archimedean congruence subgroups attached to compact open level subgroups and arbitrary
finite-adelic basepoints are commensurable in $G_\infty$. -/
theorem commensurable_archimedeanCongruenceSubgroup
    (ι_inf : G_rat →* G_inf) (ι_f : G_rat →* G_f)
    {K₁ K₂ : Subgroup G_f}
    (h₁o : IsOpen (K₁ : Set G_f)) (h₁c : IsCompact (K₁ : Set G_f))
    (h₂o : IsOpen (K₂ : Set G_f)) (h₂c : IsCompact (K₂ : Set G_f))
    (x₁ x₂ : G_f) :
    (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K₁ x₁).Commensurable
      (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K₂ x₂) := by
  let U₁ : Subgroup G_f := K₁.map (MulAut.conj x₁).toMonoidHom
  let U₂ : Subgroup G_f := K₂.map (MulAut.conj x₂).toMonoidHom
  have hU₁o : IsOpen (U₁ : Set G_f) := by
    have hEq : (U₁ : Set G_f) = (fun y ↦ x₁⁻¹ * y * x₁) ⁻¹' (K₁ : Set G_f) := by
      ext y; simp only [U₁, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, hky⟩ ↦ by rw [← hky]; simpa [mul_assoc] using hk,
        fun hy ↦ ⟨x₁⁻¹ * y * x₁, hy, by group⟩⟩
    rw [hEq]; exact h₁o.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hU₁c : IsCompact (U₁ : Set G_f) :=
    h₁c.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hU₂o : IsOpen (U₂ : Set G_f) := by
    have hEq : (U₂ : Set G_f) = (fun y ↦ x₂⁻¹ * y * x₂) ⁻¹' (K₂ : Set G_f) := by
      ext y; simp only [U₂, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, hky⟩ ↦ by rw [← hky]; simpa [mul_assoc] using hk,
        fun hy ↦ ⟨x₂⁻¹ * y * x₂, hy, by group⟩⟩
    rw [hEq]; exact h₂o.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hU₂c : IsCompact (U₂ : Set G_f) :=
    h₂c.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hUcomm : U₁.Commensurable U₂ := commensurable_of_compact_open hU₁o hU₁c hU₂o hU₂c
  have hcomap : (U₁.comap ι_f).Commensurable (U₂.comap ι_f) := hUcomm.comap ι_f
  have hmap : ((U₁.comap ι_f).map ι_inf).Commensurable ((U₂.comap ι_f).map ι_inf) :=
    hcomap.map ι_inf
  have hEq₁ : (U₁.comap ι_f).map ι_inf =
      Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K₁ x₁ := by
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_comap,
      Subgroup.mem_archimedeanCongruenceSubgroup_iff, U₁, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    refine exists_congr fun γ ↦ and_congr_left fun _ ↦ ?_
    exact ⟨fun ⟨k, hk, hkeq⟩ ↦ by rw [← hkeq]; simpa [mul_assoc] using hk,
      fun h ↦ ⟨x₁⁻¹ * ι_f γ * x₁, h, by group⟩⟩
  have hEq₂ : (U₂.comap ι_f).map ι_inf =
      Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K₂ x₂ := by
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_comap,
      Subgroup.mem_archimedeanCongruenceSubgroup_iff, U₂, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    refine exists_congr fun γ ↦ and_congr_left fun _ ↦ ?_
    exact ⟨fun ⟨k, hk, hkeq⟩ ↦ by rw [← hkeq]; simpa [mul_assoc] using hk,
      fun h ↦ ⟨x₂⁻¹ * ι_f γ * x₂, h, by group⟩⟩
  rwa [hEq₁, hEq₂] at hmap

/-- **Adelic-to-archimedean uniform-lattice reduction.** Under finiteness of the double-coset space
$\iota_f(G_{\mathrm{rat}}) \backslash G_f / K_f$ for a compact open subgroup $K_f \le G_f$, the
discrete diagonal subgroup $\Gamma \le G_\infty \times G_f$ is a uniform lattice iff every
archimedean congruence subgroup $\Gamma_{K_f}(c)$ is a uniform lattice in $G_\infty$. -/
theorem isUniformLattice_diagRange_iff_forall_congruence
    [LocallyCompactSpace G_inf] [T2Space G_inf] [LocallyCompactSpace G_f] [T2Space G_f]
    (ι_inf : G_rat →* G_inf) (ι_f : G_rat →* G_f)
    (hDisc : DiscreteTopology ((ι_inf.prod ι_f).range))
    (K_f : Subgroup G_f)
    (hKf_open : IsOpen (K_f : Set G_f)) (hKf_compact : IsCompact (K_f : Set G_f))
    [Finite (DoubleCoset.Quotient (ι_f.range : Set G_f) K_f)] :
    (ι_inf.prod ι_f).range.IsUniformLattice ↔
      ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
        (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out).IsUniformLattice := by
  classical
  constructor
  · intro hUnif c
    have hDisc_c : DiscreteTopology (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out) :=
      discreteTopology_archimedeanCongruenceSubgroup ι_inf ι_f hDisc K_f hKf_compact c.out
    rw [Subgroup.isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ] at hUnif ⊢
    obtain ⟨_, S, hS_compact, hS_cover⟩ := hUnif
    let x_f : G_f := c.out
    let U : Subgroup G_f := K_f.map (MulAut.conj x_f).toMonoidHom
    have hU_open : IsOpen (U : Set G_f) := by
      have hEq : (U : Set G_f) = (fun y ↦ x_f⁻¹ * y * x_f) ⁻¹' (K_f : Set G_f) := by
        ext y; simp only [U, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply, Set.mem_preimage]
        exact ⟨fun ⟨k, hk, hky⟩ ↦ by rw [← hky]; simpa [mul_assoc] using hk,
          fun hy ↦ ⟨x_f⁻¹ * y * x_f, hy, by group⟩⟩
      rw [hEq]; exact hKf_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    let T : Set G_f := (fun p : G_inf × G_f ↦ x_f * p.2⁻¹) '' S
    have hT_compact : IsCompact T :=
      hS_compact.image (continuous_const.mul continuous_snd.inv)
    have hOpenCov : ∀ t : G_f, IsOpen ((· * t) '' (U : Set G_f)) := fun t ↦
      (Homeomorph.mulRight t).isOpenMap _ hU_open
    have hCov : T ⊆ ⋃ t : G_f, (· * t) '' (U : Set G_f) := fun t _ ↦
      Set.mem_iUnion.mpr ⟨t, 1, U.one_mem, one_mul t⟩
    obtain ⟨F_fin, hF_cov⟩ := hT_compact.elim_finite_subcover _ hOpenCov hCov
    let A : Finset G_f := F_fin.filter fun t ↦ ∃ γ : G_rat, ι_f γ ∈ (· * t) '' (U : Set G_f)
    have hA_ex : ∀ a : A, ∃ γ : G_rat, ι_f γ ∈ (· * a.1) '' (U : Set G_f) :=
      fun a ↦ (Finset.mem_filter.mp a.2).2
    let γOf : A → G_rat := fun a ↦ (hA_ex a).choose
    let S_inf : Set G_inf :=
      ⋃ a : A, (fun x : G_inf ↦ ι_inf (γOf a) * x) '' (Prod.fst '' S)
    have hS_inf_compact : IsCompact S_inf :=
      isCompact_iUnion fun a ↦
        (hS_compact.image continuous_fst).image (continuous_const.mul continuous_id)
    refine ⟨hDisc_c, S_inf, hS_inf_compact, Set.eq_univ_of_forall fun g_inf ↦ ?_⟩
    have hmem : (g_inf, x_f) ∈ ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) * S := by
      rw [hS_cover]; trivial
    rcases Set.mem_mul.mp hmem with ⟨_, ⟨γ, rfl⟩, p, hpS, hp_eq⟩
    have h1 : ι_inf γ * p.1 = g_inf := congrArg Prod.fst hp_eq
    have h2 : ι_f γ * p.2 = x_f := congrArg Prod.snd hp_eq
    have hγT : ι_f γ ∈ T := ⟨p, hpS, by rw [← h2]; group⟩
    obtain ⟨t, htF, u₁, hu₁, hu₁_eq⟩ := Set.mem_iUnion₂.mp (hF_cov hγT)
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨htF, γ, u₁, hu₁, hu₁_eq⟩
    let a : A := ⟨t, htA⟩
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := (hA_ex a).choose_spec
    let γ₀ : G_rat := γOf a
    have hγ_memU : ι_f (γ * γ₀⁻¹) ∈ U := by
      have hu₁' : u₁ * t = ι_f γ := hu₁_eq
      have hu₂' : u₂ * t = ι_f γ₀ := hu₂_eq
      have hmul : ι_f (γ * γ₀⁻¹) = u₁ * u₂⁻¹ := by
        rw [map_mul, map_inv, ← hu₁', ← hu₂']; group
      rw [hmul]; exact U.mul_mem hu₁ (U.inv_mem hu₂)
    have hγ_cong : ι_inf (γ * γ₀⁻¹) ∈ Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f x_f := by
      rw [Subgroup.mem_archimedeanCongruenceSubgroup_iff]
      rcases hγ_memU with ⟨k, hk, hkeq⟩
      exact ⟨γ * γ₀⁻¹, by
        have hkeq' : x_f * k * x_f⁻¹ = ι_f (γ * γ₀⁻¹) := hkeq
        rw [← hkeq']; simpa [mul_assoc] using hk, rfl⟩
    refine Set.mem_mul.mpr ⟨ι_inf (γ * γ₀⁻¹), hγ_cong, ι_inf γ₀ * p.1, ?_, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨a, p.1, ⟨p, hpS, rfl⟩, rfl⟩
    · rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, h1]
  · intro hAll
    rw [Subgroup.isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ]
    have hEx : ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
        ∃ S_c : Set G_inf, IsCompact S_c ∧
          (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out : Set G_inf) * S_c =
            Set.univ := fun c ↦ by
      have hc := (Subgroup.isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ _).mp (hAll c)
      exact hc.2
    choose S_c hSc_compact hSc_cover using hEx
    let S : Set (G_inf × G_f) :=
      ⋃ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
        S_c c ×ˢ ((fun k : G_f ↦ c.out * k) '' (K_f : Set G_f))
    have hS_compact : IsCompact S :=
      isCompact_iUnion fun c ↦
        (hSc_compact c).prod (hKf_compact.image (continuous_const.mul continuous_id))
    refine ⟨hDisc, S, hS_compact, Set.eq_univ_of_forall fun ⟨g_inf, g_f⟩ ↦ ?_⟩
    let c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f := Quotient.mk'' g_f
    have hrel : DoubleCoset.setoid (ι_f.range : Set G_f) K_f c.out g_f :=
      Quotient.exact' (Quotient.out_eq' c)
    rw [DoubleCoset.rel_iff] at hrel
    obtain ⟨_, ⟨γ₁, rfl⟩, k₁, hk₁, hgf_eq⟩ := hrel
    have hmem_inf : (ι_inf γ₁)⁻¹ * g_inf ∈
        (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out : Set G_inf) * S_c c := by
      rw [hSc_cover c]; trivial
    rcases Set.mem_mul.mp hmem_inf with ⟨h_inf, hh_inf, s_inf, hs_inf, hinf_eq⟩
    rw [SetLike.mem_coe, Subgroup.mem_archimedeanCongruenceSubgroup_iff] at hh_inf
    obtain ⟨γ₂, hγ₂K, rfl⟩ := hh_inf
    let k₂ : G_f := c.out⁻¹ * ι_f γ₂ * c.out
    have hk₂_inv : k₂⁻¹ * k₁ ∈ K_f := K_f.mul_mem (K_f.inv_mem hγ₂K) hk₁
    refine Set.mem_mul.mpr ⟨(ι_inf (γ₁ * γ₂), ι_f (γ₁ * γ₂)), ⟨γ₁ * γ₂, rfl⟩,
      (s_inf, c.out * (k₂⁻¹ * k₁)), ?_, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨c, hs_inf, k₂⁻¹ * k₁, hk₂_inv, rfl⟩
    · refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, map_mul, mul_assoc, hinf_eq, mul_inv_cancel_left]
      · simp only [Prod.snd_mul, map_mul, hgf_eq, k₂]
        group

/-- **Adelic-to-archimedean Haar-lattice reduction.** Under finiteness of the double-coset space
$\iota_f(G_{\mathrm{rat}}) \backslash G_f / K_f$ for a compact open subgroup $K_f \le G_f$ and
injectivity of $\iota_\infty$, the discrete diagonal subgroup $\Gamma \le G_\infty \times G_f$ is a
lattice for the product Haar measure $\mu_\infty \times \mu_f$ iff every archimedean congruence
subgroup $\Gamma_{K_f}(c)$ is a lattice for $\mu_\infty$. -/
theorem isLattice_diagRange_iff_forall_congruence
    [LocallyCompactSpace G_inf] [T2Space G_inf] [SecondCountableTopology G_inf]
    [MeasurableSpace G_inf] [BorelSpace G_inf]
    [LocallyCompactSpace G_f] [T2Space G_f] [SecondCountableTopology G_f]
    [MeasurableSpace G_f] [BorelSpace G_f]
    (ι_inf : G_rat →* G_inf) (ι_f : G_rat →* G_f)
    (hinf_inj : Function.Injective ι_inf)
    (hDisc : DiscreteTopology ((ι_inf.prod ι_f).range))
    (K_f : Subgroup G_f)
    (hKf_open : IsOpen (K_f : Set G_f)) (hKf_compact : IsCompact (K_f : Set G_f))
    [Finite (DoubleCoset.Quotient (ι_f.range : Set G_f) K_f)]
    (μ_inf : Measure G_inf) [μ_inf.IsHaarMeasure]
    (μ_f : Measure G_f) [μ_f.IsHaarMeasure] :
    (ι_inf.prod ι_f).range.IsLattice (μ_inf.prod μ_f) ↔
      ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
        (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out).IsLattice μ_inf := by
  classical
  let C := DoubleCoset.Quotient (ι_f.range : Set G_f) K_f
  have : Fintype C := Fintype.ofFinite C
  let Γ : Subgroup (G_inf × G_f) := (ι_inf.prod ι_f).range
  have hDisc_c : ∀ c : C,
      DiscreteTopology (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out) :=
    fun c ↦ discreteTopology_archimedeanCongruenceSubgroup ι_inf ι_f hDisc K_f hKf_compact c.out
  have hFD_ex : ∀ c : C, ∃ F : Set G_inf, MeasurableSet F ∧
      (∀ x : G_inf, ∃! γ : Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out,
        γ • x ∈ F) ∧
      IsFundamentalDomain (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out) F μ_inf :=
    fun c ↦ by
      have := hDisc_c c
      obtain ⟨F, hFm, hFu, _, _, hFfd⟩ :=
        (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f
          c.out).exists_borel_fundamentalDomain_of_discreteTopology
      exact ⟨F, hFm, hFu, hFfd μ_inf⟩
  choose D_c hDc_meas hDc_uniq hDc_fd using hFD_ex
  let K_c : C → Set G_f := fun c ↦ (fun k : G_f ↦ c.out * k) '' (K_f : Set G_f)
  have hKc_open : ∀ c : C, IsOpen (K_c c) := fun c ↦
    (Homeomorph.mulLeft c.out).isOpenMap _ hKf_open
  let E_c : C → Set (G_inf × G_f) := fun c ↦ D_c c ×ˢ K_c c
  let D : Set (G_inf × G_f) := ⋃ c : C, E_c c
  have hEc_meas : ∀ c : C, MeasurableSet (E_c c) := fun c ↦
    (hDc_meas c).prod (hKc_open c).measurableSet
  have hD_meas : MeasurableSet D := MeasurableSet.iUnion hEc_meas
  have hEc_disj : Pairwise (fun c₁ c₂ : C ↦ Disjoint (E_c c₁) (E_c c₂)) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rcases hp₁.2 with ⟨k₁, hk₁, hk₁_eq⟩
    rcases hp₂.2 with ⟨k₂, hk₂, hk₂_eq⟩
    dsimp only at hk₁_eq hk₂_eq
    have hrel : DoubleCoset.setoid (ι_f.range : Set G_f) K_f c₁.out c₂.out := by
      rw [DoubleCoset.rel_iff]
      refine ⟨1, ⟨1, map_one _⟩, k₁ * k₂⁻¹, K_f.mul_mem hk₁ (K_f.inv_mem hk₂), ?_⟩
      have h12 : c₁.out * k₁ = c₂.out * k₂ := hk₁_eq.trans hk₂_eq.symm
      rw [one_mul, ← mul_assoc, h12]; group
    rw [← Quotient.out_eq' c₁, ← Quotient.out_eq' c₂]
    exact Quotient.sound' hrel
  have hD_uniq : ∀ p : G_inf × G_f, ∃! γ : Γ, γ • p ∈ D := fun ⟨g_inf, g_f⟩ ↦ by
    let c : C := Quotient.mk'' g_f
    have hrel : DoubleCoset.setoid (ι_f.range : Set G_f) K_f c.out g_f :=
      Quotient.exact' (Quotient.out_eq' c)
    rw [DoubleCoset.rel_iff] at hrel
    obtain ⟨_, ⟨r₁, rfl⟩, k₁, hk₁, hgf_eq⟩ := hrel
    obtain ⟨h_c, hh_c, hh_uniq⟩ := hDc_uniq c ((ι_inf r₁)⁻¹ * g_inf)
    have hh_mem := h_c.2
    rw [Subgroup.mem_archimedeanCongruenceSubgroup_iff] at hh_mem
    obtain ⟨r₂, hr₂K, hr₂_eq⟩ := hh_mem
    refine ⟨⟨(ι_inf (r₂ * r₁⁻¹), ι_f (r₂ * r₁⁻¹)), ⟨r₂ * r₁⁻¹, rfl⟩⟩, ?_, ?_⟩
    · refine Set.mem_iUnion.mpr ⟨c, ?_, ?_⟩
      · change ι_inf (r₂ * r₁⁻¹) * g_inf ∈ D_c c
        rw [map_mul, map_inv, mul_assoc, hr₂_eq]; exact hh_c
      · change ι_f (r₂ * r₁⁻¹) * g_f ∈ K_c c
        refine ⟨(c.out⁻¹ * ι_f r₂ * c.out) * k₁, K_f.mul_mem hr₂K hk₁, ?_⟩
        dsimp only
        rw [map_mul, map_inv, hgf_eq]; group
    · rintro ⟨_, ⟨r', rfl⟩⟩ hr'D
      obtain ⟨c', hr'inf, k', hk', hr'f⟩ := Set.mem_iUnion.mp hr'D
      change ι_inf r' * g_inf ∈ D_c c' at hr'inf
      change c'.out * k' = ι_f r' * g_f at hr'f
      have hcc' : c' = c := by
        rw [← Quotient.out_eq' c', show c = Quotient.mk'' g_f from rfl]
        refine Quotient.sound' (DoubleCoset.rel_iff.mpr ?_)
        refine ⟨ι_f r'⁻¹, ⟨r'⁻¹, rfl⟩, k', hk', ?_⟩
        rw [map_inv, mul_assoc, hr'f]; group
      subst hcc'
      have hcong' : c.out⁻¹ * ι_f (r' * r₁) * c.out ∈ K_f := by
        have hEq : ι_f (r' * r₁) * c.out = c.out * (k' * k₁⁻¹) := by
          rw [map_mul, mul_assoc]
          have : ι_f r₁ * c.out = g_f * k₁⁻¹ := by rw [hgf_eq]; group
          rw [this, ← mul_assoc, ← hr'f]; group
        have : c.out⁻¹ * ι_f (r' * r₁) * c.out = k' * k₁⁻¹ := by
          rw [mul_assoc, hEq]; group
        rw [this]; exact K_f.mul_mem hk' (K_f.inv_mem hk₁)
      let h' : Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out :=
        ⟨ι_inf (r' * r₁), Subgroup.mem_archimedeanCongruenceSubgroup_iff.mpr
          ⟨r' * r₁, hcong', rfl⟩⟩
      have hh'_in : h' • ((ι_inf r₁)⁻¹ * g_inf) ∈ D_c c := by
        change ι_inf (r' * r₁) * ((ι_inf r₁)⁻¹ * g_inf) ∈ D_c c
        rw [map_mul, mul_assoc, mul_inv_cancel_left]; exact hr'inf
      have hh'_eq : h' = h_c := hh_uniq h' hh'_in
      have hinf_eq : ι_inf (r' * r₁) = ι_inf r₂ := by
        have := congrArg Subtype.val hh'_eq; exact this.trans hr₂_eq.symm
      have hr_eq : r' = r₂ * r₁⁻¹ := by
        have h1 : r' * r₁ = r₂ := hinf_inj hinf_eq
        rw [← h1]; group
      exact Subtype.ext (by simp [hr_eq])
  have hD_fd : IsFundamentalDomain Γ D (μ_inf.prod μ_f) :=
    IsFundamentalDomain.mk' hD_meas.nullMeasurableSet hD_uniq
  have hCountΓ : Countable Γ := Γ.countable_of_discreteTopology
  have hcov_eq : covolume Γ (G_inf × G_f) (μ_inf.prod μ_f) =
      ∑ c : C, covolume (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out) G_inf μ_inf *
        μ_f (K_f : Set G_f) := by
    rw [hD_fd.covolume_eq_volume (μ_inf.prod μ_f),
      measure_iUnion hEc_disj hEc_meas, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have := hDisc_c c
    have : Countable (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out) :=
      Subgroup.countable_of_discreteTopology _
    rw [Measure.prod_prod, ← (hDc_fd c).covolume_eq_volume μ_inf]
    have hKc_vol : μ_f (K_c c) = μ_f (K_f : Set G_f) := by
      have hpre : K_c c = (c.out⁻¹ * ·) ⁻¹' (K_f : Set G_f) := by
        ext y; simp only [K_c, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨k, hk, hky⟩ ↦ by rw [← hky]; simpa [mul_assoc] using hk,
          fun hy ↦ ⟨c.out⁻¹ * y, hy, by group⟩⟩
      rw [hpre, MeasureTheory.measure_preimage_mul]
    rw [hKc_vol]
  have hKf_pos : μ_f (K_f : Set G_f) ≠ 0 :=
    (hKf_open.measure_pos μ_f ⟨1, K_f.one_mem⟩).ne'
  have hKf_lt_top : μ_f (K_f : Set G_f) < ⊤ := hKf_compact.measure_lt_top
  rw [Subgroup.isLattice_iff]
  simp only [Subgroup.isLattice_iff, hDisc, true_and, hDisc_c,
    Subgroup.instHasFundamentalDomainOfDiscreteTopology]
  rw [hcov_eq, ENNReal.sum_lt_top]
  refine ⟨fun h c ↦ ?_, fun h c _ ↦ ENNReal.mul_lt_top (h c) hKf_lt_top⟩
  have hc := h c (Finset.mem_univ c)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_mul hKf_pos] at hc
  exact lt_irrefl ⊤ hc

end AdelicToArchimedeanReduction

/-! ### 2. Adelic point identifications and integral level subgroups under Weil restriction -/

section AdelicPointIdentifications

open scoped TauCeti.PointTopology InfiniteAdeleExtension FiniteAdeleExtension

universe u

/-- Canonical continuous `ℚ`-algebra equivalence `InfiniteAdeleRing ℚ ≃A[ℚ] ℝ` via the unique
infinite place of `ℚ`. -/
noncomputable def infiniteAdeleRingRatContinuousAlgEquiv :
    InfiniteAdeleRing ℚ ≃A[ℚ] ℝ where
  toFun a :=
    InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
      (a Rat.infinitePlace)
  invFun r w :=
    (Subsingleton.elim Rat.infinitePlace w) ▸
      (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm r
  left_inv a := by
    funext w
    have hw : Rat.infinitePlace = w := Subsingleton.elim _ _
    subst hw
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).symm_apply_apply (a Rat.infinitePlace)
  right_inv r :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).apply_symm_apply r
  map_mul' a b := map_mul
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace) _ _
  map_add' a b := map_add
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace) _ _
  commutes' q := by
    have hq : algebraMap ℚ (InfiniteAdeleRing ℚ) q Rat.infinitePlace =
        algebraMap ℚ Rat.infinitePlace.Completion q := rfl
    rw [hq, RingHom.map_rat_algebraMap]
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).continuous.comp (continuous_apply Rat.infinitePlace)
  continuous_invFun := continuous_pi fun w ↦ by
    have hw : Rat.infinitePlace = w := Subsingleton.elim _ _
    subst hw
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).symm.continuous

/-- Evaluation of `infiniteAdeleRingRatContinuousAlgEquiv` on rational scalars. -/
@[simp]
theorem infiniteAdeleRingRatContinuousAlgEquiv_algebraMap (q : ℚ) :
    infiniteAdeleRingRatContinuousAlgEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) q) =
      algebraMap ℚ ℝ q :=
  infiniteAdeleRingRatContinuousAlgEquiv.commutes q

section BaseChangePoints

universe v w₁ w₂

variable (F : Type u) [Field F] [NumberField F]
  (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- General continuous group isomorphism identifying $T$-points of $\mathrm{Res}_{F/\mathbb{Q}} G$
with $S$-points of $G$ along a continuous $T$-algebra equivalence $T \otimes_{\mathbb{Q}} F
\simeq_T S$ compatible with $F \to S$. -/
noncomputable def weilRestrictionBaseChangeContinuousMulEquiv
    (T : Type w₁) [CommRing T] [Algebra ℚ T] [TopologicalSpace T] [IsTopologicalRing T]
    (S : Type w₂) [CommRing S] [Algebra F S] [Algebra T S] [TopologicalSpace S]
    [TopologicalSpace (T ⊗[ℚ] F)] [IsModuleTopology T (T ⊗[ℚ] F)]
    (eT : T ⊗[ℚ] F ≃A[T] S) (heT : ∀ b : F, eT (1 ⊗ₜ[ℚ] b) = algebraMap F S b) :
    WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] T) ≃ₜ* WithConv (H →ₐ[F] S) := by
  let _ : Algebra T (F ⊗[ℚ] T) := Algebra.TensorProduct.rightAlgebra
  let _ : TopologicalSpace (F ⊗[ℚ] T) := moduleTopology T (F ⊗[ℚ] T)
  let _ : IsModuleTopology T (F ⊗[ℚ] T) := ⟨rfl⟩
  let _ : ContinuousAdd (F ⊗[ℚ] T) := IsModuleTopology.toContinuousAdd T (F ⊗[ℚ] T)
  let _ : ContinuousAdd (T ⊗[ℚ] F) := IsModuleTopology.toContinuousAdd T (T ⊗[ℚ] F)
  let eComm : F ⊗[ℚ] T ≃ₐ[T] T ⊗[ℚ] F := (Algebra.TensorProduct.commRight ℚ T F).symm
  let eFS : F ⊗[ℚ] T ≃A[F] S :=
    { toRingEquiv := eComm.toRingEquiv.trans eT.toRingEquiv
      commutes' := fun b ↦ by
        change eT (eComm (b ⊗ₜ[ℚ] 1)) = algebraMap F S b
        simpa [eComm] using heT b
      continuous_toFun :=
        eT.continuous.comp (IsModuleTopology.continuous_of_linearMap eComm.toLinearMap)
      continuous_invFun :=
        (IsModuleTopology.continuous_of_linearMap eComm.symm.toLinearMap).comp
          eT.symm.continuous }
  let eAdj : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] T) ≃ₜ*
      WithConv (H →ₐ[F] F ⊗[ℚ] T) :=
    { toMulEquiv := TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F H T
      continuous_toFun :=
        (TauCeti.PointTopology.continuous_withConv_iff.mpr fun h ↦ by
          have hc := ((TauCeti.PointTopology.continuous_eval (k := F) (A := H) h).comp
            (TauCeti.Algebra.WeilRestriction.homHomeomorph ℚ F H T).continuous).comp
            (TauCeti.PointTopology.continuous_iff.mpr fun w ↦
              TauCeti.PointTopology.continuous_eval_ofConv w)
          refine hc.congr fun y ↦ ?_
          change (TauCeti.Algebra.WeilRestriction.homHomeomorph ℚ F H T y.ofConv) h =
            (TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F H T y).ofConv h
          rw [TauCeti.Algebra.WeilRestriction.homHomeomorph_apply,
            TauCeti.Algebra.WeilRestriction.pointsMulEquiv_apply, WithConv.ofConv_toConv])
      continuous_invFun :=
        (TauCeti.PointTopology.continuous_withConv_iff.mpr fun w ↦ by
          have hc := ((TauCeti.PointTopology.continuous_eval (k := ℚ)
            (A := TauCeti.Algebra.WeilRestriction ℚ F H) w).comp
            (TauCeti.Algebra.WeilRestriction.homHomeomorph ℚ F H T).symm.continuous).comp
            (TauCeti.PointTopology.continuous_iff.mpr fun h ↦
              TauCeti.PointTopology.continuous_eval_ofConv h)
          refine hc.congr fun y ↦ ?_
          change ((TauCeti.Algebra.WeilRestriction.homHomeomorph ℚ F H T).symm y.ofConv) w =
            ((TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F H T).symm y).ofConv w
          rw [TauCeti.Algebra.WeilRestriction.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv]
          have hsym : (TauCeti.Algebra.WeilRestriction.homHomeomorph ℚ F H T).symm y.ofConv =
              (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H T).symm y.ofConv := by
            apply (TauCeti.Algebra.WeilRestriction.homHomeomorph ℚ F H T).injective
            rw [Homeomorph.apply_symm_apply, TauCeti.Algebra.WeilRestriction.homHomeomorph_apply,
              Equiv.apply_symm_apply]
          exact congrArg (fun f : _ →ₐ[ℚ] T ↦ f w) hsym) }
  let ePost : WithConv (H →ₐ[F] F ⊗[ℚ] T) ≃ₜ* WithConv (H →ₐ[F] S) :=
    { toFun := AlgHom.mapValue (R := F) (H := H) eFS.toAlgHom
      invFun := AlgHom.mapValue (R := F) (H := H) eFS.symm.toAlgHom
      left_inv := fun g ↦ by
        apply WithConv.ext; ext h
        rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.comp_apply]
        exact eFS.symm_apply_apply _
      right_inv := fun g ↦ by
        apply WithConv.ext; ext h
        rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.comp_apply]
        exact eFS.apply_symm_apply _
      map_mul' := fun g₁ g₂ ↦ map_mul _ g₁ g₂
      continuous_toFun := AlgHom.continuous_mapValue (H₁ := H) eFS.continuous
      continuous_invFun := AlgHom.continuous_mapValue (H₁ := H) eFS.symm.continuous }
  exact eAdj.trans ePost

/-- Rational-point group isomorphism between $\mathbb{Q}$-points of $\mathrm{Res}_{F/\mathbb{Q}} G$
and $F$-points of $G$. -/
noncomputable def weilRestrictionRatPointsMulEquiv :
    WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℚ) ≃* WithConv (H →ₐ[F] F) :=
  (TauCeti.Algebra.WeilRestriction.pointsMulEquiv ℚ F H ℚ).trans
    { toFun := AlgHom.mapValue (R := F) (H := H) (Algebra.TensorProduct.rid ℚ F F).toAlgHom
      invFun := AlgHom.mapValue (R := F) (H := H) (Algebra.TensorProduct.rid ℚ F F).symm.toAlgHom
      left_inv := fun g ↦ by apply WithConv.ext; ext h; simp [AlgHom.mapValue_apply]
      right_inv := fun g ↦ by apply WithConv.ext; ext h; simp [AlgHom.mapValue_apply]
      map_mul' := fun g₁ g₂ ↦ map_mul _ g₁ g₂ }

/-- Compatibility of `weilRestrictionBaseChangeContinuousMulEquiv` with diagonal rational points. -/
theorem weilRestrictionBaseChangeContinuousMulEquiv_diag
    (T : Type w₁) [CommRing T] [Algebra ℚ T] [TopologicalSpace T] [IsTopologicalRing T]
    (S : Type w₂) [CommRing S] [Algebra F S] [Algebra T S] [TopologicalSpace S]
    [TopologicalSpace (T ⊗[ℚ] F)] [IsModuleTopology T (T ⊗[ℚ] F)]
    (eT : T ⊗[ℚ] F ≃A[T] S) (heT : ∀ b : F, eT (1 ⊗ₜ[ℚ] b) = algebraMap F S b)
    (γ : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℚ)) :
    weilRestrictionBaseChangeContinuousMulEquiv F H T S eT heT
        (AlgHom.mapValue (R := ℚ) (H := TauCeti.Algebra.WeilRestriction ℚ F H)
          (Algebra.ofId ℚ T) γ) =
      AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F S)
        (weilRestrictionRatPointsMulEquiv F H γ) := by
  let _ : Algebra T (F ⊗[ℚ] T) := Algebra.TensorProduct.rightAlgebra
  apply WithConv.ext; ext h
  simp only [weilRestrictionBaseChangeContinuousMulEquiv, weilRestrictionRatPointsMulEquiv,
    ContinuousMulEquiv.trans_apply, MulEquiv.trans_apply, ContinuousMulEquiv.coe_mk,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, AlgHom.mapValue_apply, AlgHom.comp_apply,
    TauCeti.Algebra.WeilRestriction.pointsMulEquiv_apply, WithConv.ofConv_toConv,
    Algebra.ofId_apply]
  change eT ((Algebra.TensorProduct.commRight ℚ T F).symm
      (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H T
        ((Algebra.ofId ℚ T).comp γ.ofConv) h)) =
    algebraMap F S (Algebra.TensorProduct.rid ℚ F F
      (TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H ℚ γ.ofConv h))
  rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp, AlgHom.comp_apply]
  generalize TauCeti.Algebra.WeilRestriction.homEquiv ℚ F H ℚ γ.ofConv h = z
  induction z using TensorProduct.inductionOn with
  | tmul b q =>
    have hmap : Algebra.TensorProduct.lTensor (S := F) F (Algebra.ofId ℚ T) (b ⊗ₜ[ℚ] q) =
        b ⊗ₜ[ℚ] algebraMap ℚ T q := rfl
    rw [hmap]
    have hcomm : (Algebra.TensorProduct.commRight ℚ T F).symm (b ⊗ₜ[ℚ] algebraMap ℚ T q) =
        algebraMap ℚ T q ⊗ₜ[ℚ] b := by simp
    rw [hcomm]
    have hmul : (algebraMap ℚ T q ⊗ₜ[ℚ] b : T ⊗[ℚ] F) =
        (algebraMap ℚ T q ⊗ₜ[ℚ] (1 : F)) * ((1 : T) ⊗ₜ[ℚ] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul, map_mul, heT b]
    have hrat : eT (algebraMap ℚ T q ⊗ₜ[ℚ] (1 : F)) = algebraMap F S (algebraMap ℚ F q) := by
      have h1 : (algebraMap ℚ T q ⊗ₜ[ℚ] (1 : F) : T ⊗[ℚ] F) =
          (1 : T) ⊗ₜ[ℚ] algebraMap ℚ F q := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      rw [h1, heT]
    rw [hrat, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, map_mul, mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

end BaseChangePoints

section ConcreteWeilIdentifications

variable (F : Type u) [Field F] [NumberField F]
  (H : Type u) [CommRing H] [HopfAlgebra F H]

private noncomputable def bialgEquivPointsContinuousMulEquiv
    {k : Type*} [CommRing k] {H₁ H₂ : Type*} [CommRing H₁] [HopfAlgebra k H₁]
    [CommRing H₂] [HopfAlgebra k H₂] (e : H₁ ≃ₐc[k] H₂)
    (R : Type*) [CommRing R] [Algebra k R] [TopologicalSpace R] :
    WithConv (H₁ →ₐ[k] R) ≃ₜ* WithConv (H₂ →ₐ[k] R) where
  toFun := BialgHom.mapDomain (A := R) e.symm.toBialgHom
  invFun := BialgHom.mapDomain (A := R) e.toBialgHom
  left_inv g := by apply WithConv.ext; apply AlgHom.ext; intro x; simp [BialgHom.mapDomain_apply]
  right_inv g := by apply WithConv.ext; apply AlgHom.ext; intro x; simp [BialgHom.mapDomain_apply]
  map_mul' g₁ g₂ := map_mul _ g₁ g₂
  continuous_toFun := BialgHom.continuous_mapDomain e.symm.toBialgHom
  continuous_invFun := BialgHom.continuous_mapDomain e.toBialgHom

private noncomputable def continuousAlgEquivPointsContinuousMulEquiv
    {k : Type*} [CommRing k] {H₁ : Type*} [CommRing H₁] [HopfAlgebra k H₁]
    {R₁ R₂ : Type*} [CommRing R₁] [Algebra k R₁] [TopologicalSpace R₁]
    [CommRing R₂] [Algebra k R₂] [TopologicalSpace R₂]
    (e : R₁ ≃A[k] R₂) :
    WithConv (H₁ →ₐ[k] R₁) ≃ₜ* WithConv (H₁ →ₐ[k] R₂) where
  toFun := AlgHom.mapValue (R := k) (H := H₁) e.toAlgHom
  invFun := AlgHom.mapValue (R := k) (H := H₁) e.symm.toAlgHom
  left_inv g := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.comp_apply]
    exact e.symm_apply_apply _
  right_inv g := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.comp_apply]
    exact e.apply_symm_apply _
  map_mul' g₁ g₂ := map_mul _ g₁ g₂
  continuous_toFun := AlgHom.continuous_mapValue (H₁ := H₁) e.continuous
  continuous_invFun := AlgHom.continuous_mapValue (H₁ := H₁) e.symm.continuous

/-- Topological group isomorphism identifying real points `↥(HopfAlgebra.realPointsSubgroup I)` of
a `ℚ`-embedding of `Res_{F/ℚ} G` with archimedean points `G(F_∞)`. -/
noncomputable def realPointsToArchimedeanContinuousMulEquiv {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H) :
    ↥(HopfAlgebra.realPointsSubgroup I) ≃ₜ* WithConv (H →ₐ[F] InfiniteAdeleRing F) := by
  let _ : TopologicalSpace (InfiniteAdeleRing ℚ ⊗[ℚ] F) :=
    moduleTopology (InfiniteAdeleRing ℚ) (InfiniteAdeleRing ℚ ⊗[ℚ] F)
  let _ : IsModuleTopology (InfiniteAdeleRing ℚ) (InfiniteAdeleRing ℚ ⊗[ℚ] F) := ⟨rfl⟩
  let e1 : ↥(HopfAlgebra.realPointsSubgroup I) ≃ₜ*
      WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℝ) :=
    (HopfAlgebra.realPointsContinuousMulEquiv I).symm
  let e2 : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℝ) ≃ₜ*
      WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℝ) :=
    bialgEquivPointsContinuousMulEquiv eW ℝ
  let e3 : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℝ) ≃ₜ*
      WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] InfiniteAdeleRing ℚ) :=
    continuousAlgEquivPointsContinuousMulEquiv infiniteAdeleRingRatContinuousAlgEquiv.symm
  let e4 : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] InfiniteAdeleRing ℚ) ≃ₜ*
      WithConv (H →ₐ[F] InfiniteAdeleRing F) :=
    weilRestrictionBaseChangeContinuousMulEquiv F H (InfiniteAdeleRing ℚ) (InfiniteAdeleRing F)
      (TauCeti.GlobalNumberFields.infiniteAdeleBaseChangeEquiv ℚ F) fun b ↦ by
        simp [TauCeti.GlobalNumberFields.infiniteAdeleBaseChangeEquiv_tmul]
  exact ((e1.trans e2).trans e3).trans e4

/-- Topological group isomorphism identifying finite-adelic `ℚ`-points of `Res_{F/ℚ} G` with
finite-adelic `F`-points `G(𝔸_{F, f})`. -/
noncomputable def finiteAdelicRatToFieldContinuousMulEquiv {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H) :
    WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) ≃ₜ*
      WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) := by
  let _ : TopologicalSpace (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) :=
    moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F)
  let _ : IsModuleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) := ⟨rfl⟩
  let e1 : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ]
        FiniteAdeleRing (𝓞 ℚ) ℚ) ≃ₜ*
      WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) :=
    bialgEquivPointsContinuousMulEquiv eW (FiniteAdeleRing (𝓞 ℚ) ℚ)
  let e2 : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) ≃ₜ*
      WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) :=
    weilRestrictionBaseChangeContinuousMulEquiv F H (FiniteAdeleRing (𝓞 ℚ) ℚ)
      (FiniteAdeleRing (𝓞 F) F)
      (TauCeti.GlobalNumberFields.finiteAdeleBaseChangeEquiv ℚ F) fun b ↦ by
        simp [TauCeti.GlobalNumberFields.finiteAdeleBaseChangeEquiv_tmul]
  exact e1.trans e2

/-- Rational-point group isomorphism `(Res_{F/ℚ} G)(ℚ) ≃* G(F)`. -/
noncomputable def ratPointsToFieldMulEquiv {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H) :
    WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℚ) ≃*
      WithConv (H →ₐ[F] F) :=
  let e1 : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℚ) ≃*
      WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℚ) :=
    { toFun := BialgHom.mapDomain (A := ℚ) eW.symm.toBialgHom
      invFun := BialgHom.mapDomain (A := ℚ) eW.toBialgHom
      left_inv := fun g ↦ by
        apply WithConv.ext; apply AlgHom.ext; intro x; simp [BialgHom.mapDomain_apply]
      right_inv := fun g ↦ by
        apply WithConv.ext; apply AlgHom.ext; intro x; simp [BialgHom.mapDomain_apply]
      map_mul' := fun g₁ g₂ ↦ map_mul _ g₁ g₂ }
  e1.trans (weilRestrictionRatPointsMulEquiv F H)

private theorem realPointsToArchimedeanContinuousMulEquiv_diag {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H)
    (γ : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℚ)) :
    realPointsToArchimedeanContinuousMulEquiv F H eW
        (HopfAlgebra.realPointsContinuousMulEquiv I
          (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
            (Algebra.ofId ℚ ℝ) γ)) =
      AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))
        (ratPointsToFieldMulEquiv F H eW γ) := by
  let _ : TopologicalSpace (InfiniteAdeleRing ℚ ⊗[ℚ] F) :=
    moduleTopology (InfiniteAdeleRing ℚ) (InfiniteAdeleRing ℚ ⊗[ℚ] F)
  let _ : IsModuleTopology (InfiniteAdeleRing ℚ) (InfiniteAdeleRing ℚ ⊗[ℚ] F) := ⟨rfl⟩
  let γW : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℚ) :=
    BialgHom.mapDomain (A := ℚ) eW.symm.toBialgHom γ
  have h1 :
      continuousAlgEquivPointsContinuousMulEquiv (H₁ := TauCeti.Algebra.WeilRestriction ℚ F H)
          infiniteAdeleRingRatContinuousAlgEquiv.symm
        (bialgEquivPointsContinuousMulEquiv eW ℝ
          ((HopfAlgebra.realPointsContinuousMulEquiv I).symm
            (HopfAlgebra.realPointsContinuousMulEquiv I
              (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
                (Algebra.ofId ℚ ℝ) γ)))) =
      AlgHom.mapValue (R := ℚ) (H := TauCeti.Algebra.WeilRestriction ℚ F H)
        (Algebra.ofId ℚ (InfiniteAdeleRing ℚ)) γW := by
    rw [(HopfAlgebra.realPointsContinuousMulEquiv I).symm_apply_apply]
    apply WithConv.ext; apply AlgHom.ext; intro w
    dsimp only [continuousAlgEquivPointsContinuousMulEquiv, bialgEquivPointsContinuousMulEquiv,
      ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, γW]
    simp only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, AlgHom.comp_apply,
      Algebra.ofId_apply]
    exact infiniteAdeleRingRatContinuousAlgEquiv.symm.commutes _
  dsimp only [realPointsToArchimedeanContinuousMulEquiv, ratPointsToFieldMulEquiv,
    ContinuousMulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [h1]
  exact weilRestrictionBaseChangeContinuousMulEquiv_diag F H (InfiniteAdeleRing ℚ)
    (InfiniteAdeleRing F) (TauCeti.GlobalNumberFields.infiniteAdeleBaseChangeEquiv ℚ F) _ γW

private theorem finiteAdelicRatToFieldContinuousMulEquiv_diag {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H)
    (γ : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℚ)) :
    finiteAdelicRatToFieldContinuousMulEquiv F H eW
        (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
          (Algebra.ofId ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)) γ) =
      AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))
        (ratPointsToFieldMulEquiv F H eW γ) := by
  let _ : TopologicalSpace (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) :=
    moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F)
  let _ : IsModuleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) := ⟨rfl⟩
  let γW : WithConv (TauCeti.Algebra.WeilRestriction ℚ F H →ₐ[ℚ] ℚ) :=
    BialgHom.mapDomain (A := ℚ) eW.symm.toBialgHom γ
  have h1 : bialgEquivPointsContinuousMulEquiv eW (FiniteAdeleRing (𝓞 ℚ) ℚ)
      (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
        (Algebra.ofId ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)) γ) =
      AlgHom.mapValue (R := ℚ) (H := TauCeti.Algebra.WeilRestriction ℚ F H)
        (Algebra.ofId ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)) γW := by
    apply WithConv.ext; apply AlgHom.ext; intro w
    dsimp only [bialgEquivPointsContinuousMulEquiv, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, γW]
    simp only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, AlgHom.comp_apply]
  dsimp only [finiteAdelicRatToFieldContinuousMulEquiv, ratPointsToFieldMulEquiv,
    ContinuousMulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [h1]
  exact weilRestrictionBaseChangeContinuousMulEquiv_diag F H (FiniteAdeleRing (𝓞 ℚ) ℚ)
    (FiniteAdeleRing (𝓞 F) F) (TauCeti.GlobalNumberFields.finiteAdeleBaseChangeEquiv ℚ F) _ γW

end ConcreteWeilIdentifications

section IntegralLevelSubgroups

private def integralMatrixSubmonoid (n : ℕ) :
    Submonoid (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ)) where
  carrier := {M | ∀ i j, M i j ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ}
  one_mem' i j := by
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  mul_mem' {M N} hM hN i j := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hM i k) (hN k j)

private theorem isOpen_integralMatrixSubmonoid (n : ℕ) :
    IsOpen (integralMatrixSubmonoid n :
      Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ))) := by
  have heq : (integralMatrixSubmonoid n :
      Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ))) =
      ⋂ i : Fin n, ⋂ j : Fin n,
        (fun M : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ) ↦ M i j) ⁻¹'
          (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
    ext M; simp [integralMatrixSubmonoid]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 ℚ) ℚ).preimage (continuous_id.matrix_elem i j)

private theorem isCompact_integralMatrixSubmonoid (n : ℕ) :
    IsCompact (integralMatrixSubmonoid n :
      Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ))) := by
  let e : (Fin n → Fin n → FiniteAdeleRing (𝓞 ℚ) ℚ) ≃ₜ
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
    { toEquiv := Matrix.of
      continuous_toFun := continuous_id.matrixOf
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_id.matrix_elem i j }
  have hS : IsCompact (Set.pi Set.univ fun _ : Fin n ↦
      Set.pi Set.univ fun _ : Fin n ↦
        (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ : Set (FiniteAdeleRing (𝓞 ℚ) ℚ))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      FiniteAdeleRing.isCompact_integralAdeles
  have himg : e '' (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
      (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ : Set (FiniteAdeleRing (𝓞 ℚ) ℚ))) =
      (integralMatrixSubmonoid n : Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ))) := by
    ext M; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, SetLike.mem_coe,
      integralMatrixSubmonoid]
    exact ⟨fun ⟨f, hf, hfe⟩ i j ↦ hfe ▸ hf i j, fun hM ↦ ⟨fun i j ↦ M i j, hM, rfl⟩⟩
  rw [← himg]; exact hS.image e.continuous

private noncomputable def finiteAdelicGLHom {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) →*
      Matrix.GeneralLinearGroup (Fin n) (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
  (TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ)
    (R := FiniteAdeleRing (𝓞 ℚ) ℚ) n).toMonoidHom.comp
    (TauCeti.CommHopfAlgCat.quotientPointsHom
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I
      (CommAlgCat.of ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ))).hom

private theorem isClosedEmbedding_finiteAdelicGLHom {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Topology.IsClosedEmbedding (finiteAdelicGLHom I) := by
  let eGL := TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ)
    (R := FiniteAdeleRing (𝓞 ℚ) ℚ) n
  let A_f := FiniteAdeleRing (𝓞 ℚ) ℚ
  let hq := TauCeti.PointTopology.isClosedEmbedding_comap_of_surjective (R := A_f)
    (Ideal.Quotient.mkₐ ℚ I.toIdeal) (Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal)
  let eW1 : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] A_f) ≃ₜ
      ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] A_f) :=
    { toEquiv := WithConv.equiv _
      continuous_toFun := TauCeti.PointTopology.continuous_iff.mpr fun y ↦
        TauCeti.PointTopology.continuous_eval_ofConv y
      continuous_invFun := TauCeti.PointTopology.continuous_withConv_iff.mpr fun y ↦
        TauCeti.PointTopology.continuous_eval y }
  let eW2 : (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] A_f) ≃ₜ
      WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] A_f) :=
    { toEquiv := (WithConv.equiv _).symm
      continuous_toFun := TauCeti.PointTopology.continuous_withConv_iff.mpr fun x ↦
        TauCeti.PointTopology.continuous_eval x
      continuous_invFun := TauCeti.PointTopology.continuous_iff.mpr fun x ↦
        TauCeti.PointTopology.continuous_eval_ofConv x }
  have hcomp : (finiteAdelicGLHom I : _ → _) =
      (eGL.toHomeomorph ∘ eW2 ∘
        (fun x : (HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] A_f ↦
          x.comp (Ideal.Quotient.mkₐ ℚ I.toIdeal)) ∘ eW1) := by
    funext f
    change eGL (TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ A_f) f) =
      eGL (eW2 ((eW1 f).comp (Ideal.Quotient.mkₐ ℚ I.toIdeal)))
    congr 1; apply WithConv.ext; apply AlgHom.ext; intro x
    exact TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply _ I (CommAlgCat.of ℚ A_f) f x
  rw [hcomp]
  exact eGL.toHomeomorph.isClosedEmbedding.comp
    (eW2.isClosedEmbedding.comp (hq.comp eW1.isClosedEmbedding))

private noncomputable def integralFiniteAdelicLevelSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup (WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ]
      FiniteAdeleRing (𝓞 ℚ) ℚ)) :=
  (integralMatrixSubmonoid n).units.comap (finiteAdelicGLHom I)

private theorem isOpen_integralFiniteAdelicLevelSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    IsOpen (integralFiniteAdelicLevelSubgroup I :
      Set (WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ]
        FiniteAdeleRing (𝓞 ℚ) ℚ))) :=
  (Submonoid.isOpen_units (isOpen_integralMatrixSubmonoid n)).preimage
    (isClosedEmbedding_finiteAdelicGLHom I).continuous

private theorem isCompact_integralFiniteAdelicLevelSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    IsCompact (integralFiniteAdelicLevelSubgroup I :
      Set (WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ]
        FiniteAdeleRing (𝓞 ℚ) ℚ))) :=
  (isClosedEmbedding_finiteAdelicGLHom I).isCompact_preimage
    (Submonoid.units_isCompact (isCompact_integralMatrixSubmonoid n))

private theorem archimedeanCongruenceSubgroup_integralFiniteAdelicLevelSubgroup_one {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup.archimedeanCongruenceSubgroup
        ((HopfAlgebra.realPointsContinuousMulEquiv I).toMonoidHom.comp
          (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
            (Algebra.ofId ℚ ℝ)))
        (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
          (Algebra.ofId ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)))
        (integralFiniteAdelicLevelSubgroup I) 1 =
      HopfAlgebra.integralSubgroup I := by
  let H_Q := (HopfAlgebra.generalLinearQuotient ℚ n I).obj
  let A_f := FiniteAdeleRing (𝓞 ℚ) ℚ
  have hgl_nat : ∀ {R : Type} [CommRing R] [Algebra ℚ R]
      (γ : WithConv (H_Q →ₐ[ℚ] ℚ)),
      TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := R) n
          (TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ R)
            (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ R) γ)) =
        Matrix.GeneralLinearGroup.map (algebraMap ℚ R)
          (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n
            (TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ ℚ) γ)) := by
    intro R _ _ γ
    rw [← TauCeti.CommHopfAlgCat.mapValue_quotientPointsHom,
      TauCeti.GeneralLinear.pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]
  have hfin_eq : ∀ γ : WithConv (H_Q →ₐ[ℚ] ℚ),
      finiteAdelicGLHom I (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ A_f) γ) =
        Matrix.GeneralLinearGroup.map (algebraMap ℚ A_f)
          (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n
            (TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ ℚ) γ)) := fun γ ↦ by
    change TauCeti.GeneralLinear.pointsContinuousMulEquiv (k := ℚ) (R := A_f) n
        (TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ A_f)
          (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ A_f) γ)) = _
    rw [TauCeti.GeneralLinear.pointsContinuousMulEquiv_apply, hgl_nat]
  ext g
  rw [Subgroup.mem_archimedeanCongruenceSubgroup_iff, HopfAlgebra.mem_integralSubgroup_iff]
  constructor
  · rintro ⟨γ, hγK, rfl⟩
    let γGL : Matrix.GeneralLinearGroup (Fin n) ℚ :=
      TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n
        (TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ ℚ) γ)
    have hγK' : Matrix.GeneralLinearGroup.map (algebraMap ℚ A_f) γGL ∈
        (integralMatrixSubmonoid n).units := by
      rw [← hfin_eq γ]
      simpa [inv_one, one_mul, mul_one, integralFiniteAdelicLevelSubgroup] using hγK
    have hmem_int : ∀ q : ℚ, algebraMap ℚ A_f q ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ →
        ∃ m : ℤ, (m : ℚ) = q := fun q hq ↦ by
      obtain ⟨a, ha⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 ℚ) q).mp hq
      exact ⟨Rat.ringOfIntegersEquiv a, by rw [← ha]; exact Rat.ringOfIntegersEquiv_apply_coe a⟩
    have hval_int : ∀ i j : Fin n, ∃ m : ℤ, (m : ℚ) = (γGL : Matrix (Fin n) (Fin n) ℚ) i j :=
      fun i j ↦ hmem_int _ (by
        have h1 : (Matrix.GeneralLinearGroup.map (algebraMap ℚ A_f) γGL :
            Matrix (Fin n) (Fin n) A_f) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ := hγK'.1 i j
        rwa [Matrix.GeneralLinearGroup.val_map_apply] at h1)
    have hinv_int : ∀ i j : Fin n, ∃ m : ℤ,
        (m : ℚ) = ((γGL⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) i j :=
      fun i j ↦ hmem_int _ (by
        have h2 : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ A_f) γGL)⁻¹ :
            Matrix.GeneralLinearGroup (Fin n) A_f) : Matrix (Fin n) (Fin n) A_f) i j ∈
            FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ := hγK'.2 i j
        rw [← map_inv, Matrix.GeneralLinearGroup.val_map_apply] at h2
        exact h2)
    choose A0 hA using hval_int
    choose B0 hB using hinv_int
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of A0
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of B0
    have hA_map : A.map (Int.castRingHom ℚ) = (γGL : Matrix (Fin n) (Fin n) ℚ) := by
      ext i j; exact hA i j
    have hB_map : B.map (Int.castRingHom ℚ) =
        ((γGL⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) := by
      ext i j; exact hB i j
    have hAB : A * B = 1 := by
      apply Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
      dsimp only
      rw [Matrix.map_mul, hA_map, hB_map, Units.mul_inv,
        Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
    have hBA : B * A = 1 := by
      apply Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
      dsimp only
      rw [Matrix.map_mul, hA_map, hB_map, Units.inv_mul,
        Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
    refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
    apply Units.ext; ext i j
    have hreal_val : ((HopfAlgebra.realPointsContinuousMulEquiv I
        (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) :
          ↥(HopfAlgebra.realPointsSubgroup I)) : Matrix.GeneralLinearGroup (Fin n) ℝ) =
        Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γGL := by
      have hcoe : HopfAlgebra.realPointsContinuousMulEquiv I
          (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) =
          HopfAlgebra.realPointsMulEquiv I
            (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) :=
        congrFun (congrArg DFunLike.coe (HopfAlgebra.coe_realPointsContinuousMulEquiv I)) _
      rw [hcoe, HopfAlgebra.coe_realPointsMulEquiv_apply, hgl_nat]
    change (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) ⟨A, B, hAB, hBA⟩ :
        Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) =
      (((HopfAlgebra.realPointsContinuousMulEquiv I
        (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) :
          ↥(HopfAlgebra.realPointsSubgroup I)) : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i j
    rw [hreal_val, Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_map_apply]
    change ((A0 i j : ℤ) : ℝ) = (algebraMap ℚ ℝ) ((γGL : Matrix (Fin n) (Fin n) ℚ) i j)
    rw [← hA i j]; simp
  · rintro ⟨u, hu⟩
    let γGL : Matrix.GeneralLinearGroup (Fin n) ℚ :=
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) u
    have hγGL_ker : ∀ x : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n,
        x ∈ I → ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n).symm γGL).ofConv x =
          0 := by
      intro x hxI
      apply (algebraMap ℚ ℝ).injective
      rw [map_zero]
      have hreal : AlgHom.mapValue (R := ℚ) (H := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
          (Algebra.ofId ℚ ℝ)
          ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n).symm γGL) =
          (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g.1 := by
        apply (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).injective
        rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
          MulEquiv.apply_symm_apply, Algebra.toRingHom_ofId, ← hu]
        apply Units.ext; ext i j
        simp [γGL]
      have hx0 := (HopfAlgebra.mem_realPointsSubgroup_iff I g.1).mp g.2 x hxI
      have hval := congrArg (fun p : WithConv (_ →ₐ[ℚ] ℝ) ↦ p.ofConv x) hreal
      rw [AlgHom.mapValue_apply, AlgHom.comp_apply, Algebra.ofId_apply] at hval
      exact hval.trans hx0
    let γ : WithConv (H_Q →ₐ[ℚ] ℚ) :=
      TauCeti.CommHopfAlgCat.liftQuotientPoint _ I (CommAlgCat.of ℚ ℚ)
        ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n).symm γGL) hγGL_ker
    have hqγ : TauCeti.CommHopfAlgCat.quotientPointsHom _ I (CommAlgCat.of ℚ ℚ) γ =
        (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) n).symm γGL :=
      TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint _ I (CommAlgCat.of ℚ ℚ) _ hγGL_ker
    refine ⟨γ, ?_, ?_⟩
    · simp only [inv_one, one_mul, mul_one, integralFiniteAdelicLevelSubgroup, Subgroup.mem_comap]
      change finiteAdelicGLHom I
          (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ A_f) γ) ∈
        (integralMatrixSubmonoid n).units
      rw [hfin_eq, hqγ, MulEquiv.apply_symm_apply]
      constructor
      · intro i j
        change (Matrix.GeneralLinearGroup.map (algebraMap ℚ A_f) γGL :
          Matrix (Fin n) (Fin n) A_f) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ
        rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          FiniteAdeleRing.algebraMap_mem_integralAdeles_iff]
        exact ⟨Rat.ringOfIntegersEquiv.symm ((u : Matrix (Fin n) (Fin n) ℤ) i j),
          Rat.ringOfIntegersEquiv_symm_apply_coe _⟩
      · intro i j
        change (((Matrix.GeneralLinearGroup.map (algebraMap ℚ A_f) γGL)⁻¹ :
          Matrix.GeneralLinearGroup (Fin n) A_f) : Matrix (Fin n) (Fin n) A_f) i j ∈
            FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ
        rw [← map_inv, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, ← map_inv,
          Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          FiniteAdeleRing.algebraMap_mem_integralAdeles_iff]
        exact ⟨Rat.ringOfIntegersEquiv.symm (((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
            Matrix (Fin n) (Fin n) ℤ) i j),
          Rat.ringOfIntegersEquiv_symm_apply_coe _⟩
    · apply Subtype.ext; apply Units.ext; ext i j
      have hreal_val : ((HopfAlgebra.realPointsContinuousMulEquiv I
          (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) :
            ↥(HopfAlgebra.realPointsSubgroup I)) : Matrix.GeneralLinearGroup (Fin n) ℝ) =
          Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γGL := by
        have hcoe : HopfAlgebra.realPointsContinuousMulEquiv I
            (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) =
            HopfAlgebra.realPointsMulEquiv I
              (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) :=
          congrFun (congrArg DFunLike.coe (HopfAlgebra.coe_realPointsContinuousMulEquiv I)) _
        rw [hcoe, HopfAlgebra.coe_realPointsMulEquiv_apply, hgl_nat, hqγ, MulEquiv.apply_symm_apply]
      change (((HopfAlgebra.realPointsContinuousMulEquiv I
          (AlgHom.mapValue (R := ℚ) (H := H_Q) (Algebra.ofId ℚ ℝ) γ) :
            ↥(HopfAlgebra.realPointsSubgroup I)) : Matrix.GeneralLinearGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) i j = (g.1 : Matrix (Fin n) (Fin n) ℝ) i j
      rw [hreal_val, ← hu]
      simp [γGL]

/-- **Existence of an arithmetic compact open level subgroup under Weil restriction.**
Given a `ℚ`-embedding `eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ] Res_{F/ℚ} H`,
there exists a compact open subgroup `K_f ≤ G(𝔸_{F, f})` such that for every `x_f ∈ G(𝔸_{F, f})`,
the pullback along `eInf : G_ℚ(ℝ) ≃ₜ* G(F_∞)` of the archimedean congruence subgroup
`Γ_{K_f}(x_f)` is an arithmetic subgroup of `(n, I)`. -/
theorem exists_compact_open_arithmetic_levelSubgroup {F : Type u} [Field F] [NumberField F]
    (H : Type u) [CommRing H] [HopfAlgebra F H] {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H) :
    ∃ (K_f : Subgroup (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))),
      IsOpen (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) ∧
      IsCompact (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) ∧
      ∀ x_f : WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F),
        HopfAlgebra.IsArithmeticSubgroupOf I
          ((Subgroup.archimedeanCongruenceSubgroup
              (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F)))
              (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))
              K_f x_f).map
            (realPointsToArchimedeanContinuousMulEquiv F H eW).symm.toMonoidHom) := by
  let eInf := realPointsToArchimedeanContinuousMulEquiv F H eW
  let eFin := finiteAdelicRatToFieldContinuousMulEquiv F H eW
  let eRat := ratPointsToFieldMulEquiv F H eW
  let K_Q := integralFiniteAdelicLevelSubgroup I
  let K_f := K_Q.map eFin.toMonoidHom
  have hKf_open : IsOpen (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) := by
    have hEq : (K_f : Set _) = eFin.symm ⁻¹' (K_Q : Set _) := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
          rw [← hxy]; change eFin.symm (eFin x) ∈ K_Q; rw [eFin.symm_apply_apply]; exact hx,
        fun hy ↦ ⟨eFin.symm y, hy, eFin.apply_symm_apply y⟩⟩
    rw [hEq]; exact (isOpen_integralFiniteAdelicLevelSubgroup I).preimage eFin.symm.continuous
  have hKf_compact : IsCompact (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) :=
    (isCompact_integralFiniteAdelicLevelSubgroup I).image eFin.continuous
  refine ⟨K_f, hKf_open, hKf_compact, fun x_f ↦ ?_⟩
  let ι_real : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℚ) →*
      ↥(HopfAlgebra.realPointsSubgroup I) :=
    (HopfAlgebra.realPointsContinuousMulEquiv I).toMonoidHom.comp
      (AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
        (Algebra.ofId ℚ ℝ))
  let ι_finQ : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℚ) →*
      WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) :=
    AlgHom.mapValue (R := ℚ) (H := (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
      (Algebra.ofId ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ))
  have hEq_cong :
      (Subgroup.archimedeanCongruenceSubgroup
          (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F)))
          (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))
          K_f x_f).map eInf.symm.toMonoidHom =
        Subgroup.archimedeanCongruenceSubgroup ι_real ι_finQ K_Q (eFin.symm x_f) := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_archimedeanCongruenceSubgroup_iff]
    constructor
    · rintro ⟨y, ⟨γF, hγK, rfl⟩, hy⟩
      refine ⟨eRat.symm γF, ?_, ?_⟩
      · have hfin : eFin (ι_finQ (eRat.symm γF)) =
            AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)) γF := by
          have h := finiteAdelicRatToFieldContinuousMulEquiv_diag F H eW (eRat.symm γF)
          rwa [eRat.apply_symm_apply] at h
        have hmem : eFin ((eFin.symm x_f)⁻¹ * ι_finQ (eRat.symm γF) * eFin.symm x_f) ∈ K_f := by
          rw [map_mul, map_mul, map_inv, eFin.apply_symm_apply, hfin]; exact hγK
        rcases hmem with ⟨k, hk, hkeq⟩
        exact eFin.injective hkeq ▸ hk
      · have hinf := realPointsToArchimedeanContinuousMulEquiv_diag F H eW (eRat.symm γF)
        rw [eRat.apply_symm_apply] at hinf
        rw [← hy, ← hinf]
        exact (eInf.symm_apply_apply _).symm
    · rintro ⟨γQ, hγK, rfl⟩
      refine ⟨AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F)) (eRat γQ),
        ⟨eRat γQ, ?_, rfl⟩, ?_⟩
      · have hfin := finiteAdelicRatToFieldContinuousMulEquiv_diag F H eW γQ
        refine ⟨(eFin.symm x_f)⁻¹ * ι_finQ γQ * eFin.symm x_f, hγK, ?_⟩
        change eFin ((eFin.symm x_f)⁻¹ * ι_finQ γQ * eFin.symm x_f) = _
        rw [map_mul, map_mul, map_inv, eFin.apply_symm_apply, hfin]
      · rw [← realPointsToArchimedeanContinuousMulEquiv_diag F H eW γQ]
        exact eInf.symm_apply_apply _
  rw [hEq_cong, HopfAlgebra.isArithmeticSubgroupOf_iff,
    ← archimedeanCongruenceSubgroup_integralFiniteAdelicLevelSubgroup_one I]
  exact commensurable_archimedeanCongruenceSubgroup ι_real ι_finQ
    (isOpen_integralFiniteAdelicLevelSubgroup I) (isCompact_integralFiniteAdelicLevelSubgroup I)
    (isOpen_integralFiniteAdelicLevelSubgroup I) (isCompact_integralFiniteAdelicLevelSubgroup I)
    (eFin.symm x_f) 1

/-- **Weil-restriction gluing theorem for uniform-lattice criteria.**
Reduces whether the diagonal rational subgroup of `G(F_∞) × G(𝔸_{F, f})` is a uniform lattice
to any criterion on arithmetic subgroups of `Res_{F/ℚ} G ≤ GL_{n, ℚ}`, assuming double-coset
finiteness for open level subgroups. -/
theorem isUniformLattice_diagRange_iff_of_weilRestriction {F : Type u} [Field F] [NumberField F]
    (H : Type u) [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H] {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H)
    (hDisc : DiscreteTopology
      (((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
        (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range))
    (hFin : ∀ K_f : Subgroup (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)),
      IsOpen (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) →
      Finite (DoubleCoset.Quotient
        ((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))).range :
          Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
        (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))))
    {P : Prop}
    (hCrit : ∀ Γ : Subgroup ↥(HopfAlgebra.realPointsSubgroup I),
      HopfAlgebra.IsArithmeticSubgroupOf I Γ → (Γ.IsUniformLattice ↔ P)) :
    (((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
      (AlgHom.mapValue (R := F) (H := H)
        (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range).IsUniformLattice ↔
      P := by
  let ι_inf := AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))
  let ι_f := AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))
  obtain ⟨K_f, hKf_open, hKf_compact, hArith⟩ :=
    exists_compact_open_arithmetic_levelSubgroup H eW
  have : Finite (DoubleCoset.Quotient
      (ι_f.range : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
      (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))) := hFin K_f hKf_open
  rw [isUniformLattice_diagRange_iff_forall_congruence ι_inf ι_f hDisc K_f hKf_open hKf_compact]
  let eInf := realPointsToArchimedeanContinuousMulEquiv F H eW
  have hiff : ∀ c : DoubleCoset.Quotient
      (ι_f.range : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
      (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))),
      (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out).IsUniformLattice ↔ P :=
    fun c ↦ by
    rw [← Subgroup.isUniformLattice_map_continuousMulEquiv_iff eInf.symm]
    exact hCrit _ (hArith c.out)
  exact ⟨fun h ↦ (hiff (Quotient.mk'' 1)).mp (h (Quotient.mk'' 1)),
    fun hP c ↦ (hiff c).mpr hP⟩

/-- **Weil-restriction gluing theorem for Haar-lattice criteria.**
Reduces whether the diagonal rational subgroup of `G(F_∞) × G(𝔸_{F, f})` is a Haar lattice to
any criterion on arithmetic subgroups of `Res_{F/ℚ} G ≤ GL_{n, ℚ}`, assuming double-coset
finiteness for open level subgroups. -/
theorem isLattice_diagRange_iff_of_weilRestriction {F : Type u} [Field F] [NumberField F]
    (H : Type u) [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H] {n : ℕ}
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H)
    [SecondCountableTopology (WithConv (H →ₐ[F] InfiniteAdeleRing F))]
    [SecondCountableTopology (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))]
    [MeasurableSpace (WithConv (H →ₐ[F] InfiniteAdeleRing F))]
    [BorelSpace (WithConv (H →ₐ[F] InfiniteAdeleRing F))]
    [MeasurableSpace (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))]
    [BorelSpace (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))]
    (μ : Measure (WithConv (H →ₐ[F] InfiniteAdeleRing F) ×
      WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
    [μ.IsHaarMeasure]
    (hinf_inj : Function.Injective
      (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))))
    (hDisc : DiscreteTopology
      (((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
        (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range))
    (hFin : ∀ K_f : Subgroup (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)),
      IsOpen (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) →
      Finite (DoubleCoset.Quotient
        ((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))).range :
          Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
        (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))))
    {P : Prop}
    (hCrit : ∀ (Γ : Subgroup ↥(HopfAlgebra.realPointsSubgroup I)),
      HopfAlgebra.IsArithmeticSubgroupOf I Γ →
      ∀ (μ_Q : Measure ↥(HopfAlgebra.realPointsSubgroup I)), [μ_Q.IsHaarMeasure] →
        (Γ.IsLattice μ_Q ↔ P)) :
    (((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
      (AlgHom.mapValue (R := F) (H := H)
        (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range).IsLattice μ ↔
      P := by
  let ι_inf := AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))
  let ι_f := AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))
  obtain ⟨K_f, hKf_open, hKf_compact, hArith⟩ :=
    exists_compact_open_arithmetic_levelSubgroup H eW
  have : Finite (DoubleCoset.Quotient
      (ι_f.range : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
      (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))) := hFin K_f hKf_open
  let μ_inf : Measure (WithConv (H →ₐ[F] InfiniteAdeleRing F)) := Measure.haar
  let μ_f : Measure (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) := Measure.haar
  rw [Subgroup.isLattice_iff_of_isHaarMeasure _ μ (μ_inf.prod μ_f),
    isLattice_diagRange_iff_forall_congruence ι_inf ι_f hinf_inj hDisc K_f
      hKf_open hKf_compact μ_inf μ_f]
  let eInf := realPointsToArchimedeanContinuousMulEquiv F H eW
  let μ_Q : Measure ↥(HopfAlgebra.realPointsSubgroup I) := μ_inf.map eInf.symm
  have : μ_Q.IsHaarMeasure := eInf.symm.isHaarMeasure_map μ_inf
  have hiff : ∀ c : DoubleCoset.Quotient
      (ι_f.range : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
      (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))),
      (Subgroup.archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out).IsLattice μ_inf ↔ P :=
    fun c ↦ by
    rw [← ContinuousMulEquiv.isLattice_map_iff eInf.symm]
    exact hCrit _ (hArith c.out) μ_Q
  exact ⟨fun h ↦ (hiff (Quotient.mk'' 1)).mp (h (Quotient.mk'' 1)),
    fun hP c ↦ (hiff c).mpr hP⟩

/-- A bialgebra equivalence preserves triviality of the group of group-like elements. -/
theorem subsingleton_groupLike_congr {k : Type*} [CommSemiring k] {H₁ H₂ : Type*}
    [Semiring H₁] [Bialgebra k H₁] [Semiring H₂] [Bialgebra k H₂] (e : H₁ ≃ₐc[k] H₂) :
    Subsingleton (GroupLike k H₁) ↔ Subsingleton (GroupLike k H₂) :=
  Equiv.subsingleton_congr e.mapGroupLike.toEquiv

/-- Adapter transferring `isUniformLattice_diagRange_iff_of_weilRestriction` across an adelic
product splitting `eProd : G_A ≃ₜ* G(F_∞) × G(𝔸_{F, f})`. -/
theorem isUniformLattice_iff_of_prodContinuousMulEquiv_weilRestriction
    {F : Type u} [Field F] [NumberField F] (H : Type u) [CommRing H] [HopfAlgebra F H]
    [Algebra.FiniteType F H] {G_A : Type*} [Group G_A] [TopologicalSpace G_A]
    (eProd : G_A ≃ₜ*
      WithConv (H →ₐ[F] InfiniteAdeleRing F) × WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))
    {Γ : Subgroup G_A}
    (hMap : Γ.map eProd.toMonoidHom =
      ((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
        (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range)
    {n : ℕ} {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H)
    (hDisc : DiscreteTopology Γ)
    (hFin : ∀ K_f : Subgroup (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)),
      IsOpen (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) →
      Finite (DoubleCoset.Quotient
        ((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))).range :
          Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
        (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))))
    {P : Prop}
    (hCrit : ∀ Γ' : Subgroup ↥(HopfAlgebra.realPointsSubgroup I),
      HopfAlgebra.IsArithmeticSubgroupOf I Γ' → (Γ'.IsUniformLattice ↔ P)) :
    Γ.IsUniformLattice ↔ P := by
  have hDiscMap : DiscreteTopology
      (((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
        (AlgHom.mapValue (R := F) (H := H)
          (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range) := by
    rw [← hMap]
    have hinv : ∀ y : ↥(Γ.map eProd.toMonoidHom), eProd.symm y.1 ∈ Γ := fun y ↦ by
      rcases y.2 with ⟨x, hx, hxy⟩
      rw [← hxy]; change eProd.symm (eProd x) ∈ Γ; rw [eProd.symm_apply_apply]; exact hx
    let eSub : ↥Γ ≃ₜ ↥(Γ.map eProd.toMonoidHom) :=
      { toFun := fun x ↦ ⟨eProd x.1, Subgroup.mem_map_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨eProd.symm y.1, hinv y⟩
        left_inv := fun x ↦ Subtype.ext (eProd.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eProd.apply_symm_apply y.1)
        continuous_toFun :=
          (eProd.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦
            Subgroup.mem_map_of_mem _ x.2)
        continuous_invFun :=
          (eProd.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }
    exact eSub.symm.isEmbedding.discreteTopology
  rw [← Subgroup.isUniformLattice_map_continuousMulEquiv_iff eProd, hMap]
  exact isUniformLattice_diagRange_iff_of_weilRestriction H eW hDiscMap hFin hCrit

/-- Adapter transferring `isLattice_diagRange_iff_of_weilRestriction` across an adelic product
splitting `eProd : G_A ≃ₜ* G(F_∞) × G(𝔸_{F, f})`. -/
theorem isLattice_iff_of_prodContinuousMulEquiv_weilRestriction
    {F : Type u} [Field F] [NumberField F] (H : Type u) [CommRing H] [HopfAlgebra F H]
    [Algebra.FiniteType F H] {G_A : Type*} [Group G_A] [TopologicalSpace G_A]
    [IsTopologicalGroup G_A]
    [SecondCountableTopology G_A] [MeasurableSpace G_A] [BorelSpace G_A]
    (eProd : G_A ≃ₜ*
      WithConv (H →ₐ[F] InfiniteAdeleRing F) × WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))
    {Γ : Subgroup G_A}
    (hMap : Γ.map eProd.toMonoidHom =
      ((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
        (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range)
    {n : ℕ} {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    (eW : (HopfAlgebra.generalLinearQuotient ℚ n I).obj ≃ₐc[ℚ]
      TauCeti.Algebra.WeilRestriction ℚ F H)
    (μ : Measure G_A) [μ.IsHaarMeasure]
    (hinf_inj : Function.Injective
      (AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))))
    (hDisc : DiscreteTopology Γ)
    (hFin : ∀ K_f : Subgroup (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)),
      IsOpen (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))) →
      Finite (DoubleCoset.Quotient
        ((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))).range :
          Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))
        (K_f : Set (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)))))
    {P : Prop}
    (hCrit : ∀ (Γ' : Subgroup ↥(HopfAlgebra.realPointsSubgroup I)),
      HopfAlgebra.IsArithmeticSubgroupOf I Γ' →
      ∀ (μ_Q : Measure ↥(HopfAlgebra.realPointsSubgroup I)), [μ_Q.IsHaarMeasure] →
        (Γ'.IsLattice μ_Q ↔ P)) :
    Γ.IsLattice μ ↔ P := by
  have hSC_prod : SecondCountableTopology
      (WithConv (H →ₐ[F] InfiniteAdeleRing F) × WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) :=
    eProd.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (WithConv (H →ₐ[F] InfiniteAdeleRing F)) :=
    (Topology.IsEmbedding.mk (Topology.IsInducing.of_comp
      (f := fun x : WithConv (H →ₐ[F] InfiniteAdeleRing F) ↦
        (x, (1 : WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))))
      (g := Prod.fst) (continuous_id.prodMk continuous_const) continuous_fst
      Topology.IsInducing.id) fun _ _ h ↦ (Prod.mk.inj h).1).secondCountableTopology
  have : SecondCountableTopology (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) :=
    (Topology.IsEmbedding.mk (Topology.IsInducing.of_comp
      (f := fun x : WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) ↦
        ((1 : WithConv (H →ₐ[F] InfiniteAdeleRing F)), x))
      (g := Prod.snd) (continuous_const.prodMk continuous_id) continuous_snd
      Topology.IsInducing.id) fun _ _ h ↦ (Prod.mk.inj h).2).secondCountableTopology
  let _ : MeasurableSpace (WithConv (H →ₐ[F] InfiniteAdeleRing F)) :=
    borel (WithConv (H →ₐ[F] InfiniteAdeleRing F))
  have : BorelSpace (WithConv (H →ₐ[F] InfiniteAdeleRing F)) := ⟨rfl⟩
  let _ : MeasurableSpace (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) :=
    borel (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))
  have : BorelSpace (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have hDiscMap : DiscreteTopology
      (((AlgHom.mapValue (R := F) (H := H) (Algebra.ofId F (InfiniteAdeleRing F))).prod
        (AlgHom.mapValue (R := F) (H := H)
          (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).range) := by
    rw [← hMap]
    have hinv : ∀ y : ↥(Γ.map eProd.toMonoidHom), eProd.symm y.1 ∈ Γ := fun y ↦ by
      rcases y.2 with ⟨x, hx, hxy⟩
      rw [← hxy]; change eProd.symm (eProd x) ∈ Γ; rw [eProd.symm_apply_apply]; exact hx
    let eSub : ↥Γ ≃ₜ ↥(Γ.map eProd.toMonoidHom) :=
      { toFun := fun x ↦ ⟨eProd x.1, Subgroup.mem_map_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨eProd.symm y.1, hinv y⟩
        left_inv := fun x ↦ Subtype.ext (eProd.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eProd.apply_symm_apply y.1)
        continuous_toFun :=
          (eProd.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦
            Subgroup.mem_map_of_mem _ x.2)
        continuous_invFun :=
          (eProd.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }
    exact eSub.symm.isEmbedding.discreteTopology
  have : (μ.map eProd).IsHaarMeasure := eProd.isHaarMeasure_map μ
  rw [← ContinuousMulEquiv.isLattice_map_iff eProd, hMap]
  exact isLattice_diagRange_iff_of_weilRestriction H eW (μ.map eProd) hinf_inj hDiscMap hFin hCrit

end IntegralLevelSubgroups

end AdelicPointIdentifications

end PaperLib.AdelicAutomorphic
