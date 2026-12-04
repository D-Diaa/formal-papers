/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import PaperLib.Topology.TopologicalGroup.MooreGroup
public import TauCeti.RepresentationTheory.Continuous.Transport

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary Hilbert Schur Lemma, Petersson Orthogonality, and Rank-Cast Intertwining

Building on `PaperLib.NumberTheory.Automorphic.AdelicSatake`,
`PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker`, and
`PaperLib.Topology.TopologicalGroup.MooreGroup`, this leaf module develops the
operator-algebraic, measure-theoretic, and representation-theoretic foundations for global
strong multiplicity one on adelic general linear groups:

1. **Infinite-dimensional unitary Hilbert Schur lemma and isometric rescaling**:
   using the continuous functional calculus on the $C^*$-algebra $H \to_L[\mathbb{C}] H$, every
   continuous self-intertwiner of a unitary topologically irreducible Hilbert-space representation
   is a complex scalar multiple of the identity, every nonzero continuous intertwiner between two
   such representations rescales to a $G$-equivariant `LinearIsometryEquiv` (yielding
   `ContRepresentation.Equiv`), and all continuous intertwiners vanish when `Equiv` is empty.
2. **Adelic Petersson $L^2$-intertwining operator and cuspidal orthogonality**:
   for unitary representations embedded $L^2$-proportionally on dense $G$-invariant subspaces into
   $(\mathrm{GL}_n(F), \omega)$-equivariant functions on
   $Z_{\mathrm{GL}_n}(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$, the
   sesquilinear Petersson integral extends via Riesz duality to a bounded `ContIntertwiningMap`
   whose vanishing characterizes inequivalence (`IsEmpty (π₁.Equiv π₂)`), including across
   positively rescaled quotient measures `μQ₂ = (c : ℝ≥0) • μQ₁`.
3. **Rank-cast group isomorphisms, central Hecke character rigidity, and Satake transport**:
   functorial transport of `ContRepresentation`, central `HeckeCharacter` action, and
   `HasUnramifiedSatakeParameter` along rank-cast group isomorphisms $\mathrm{GL}_m(R) \simeq_*
   \mathrm{GL}_{m'}(R)$, together with unconditional Hilbert-space classification of rank-one
   unitary topologically irreducible $\mathrm{GL}_1(\mathbb{A}_F)$-representations.

## Main declarations and source correspondence

- `\label{thm:ars-spc-hilbert-schur}`: `exists_eq_smul_one_of_isSelfAdjoint_intertwiner`,
  `exists_eq_smul_one_of_isTopologicallyIrreducible`,
  `exists_linearIsometryEquiv_of_intertwiner_ne_zero`, `nonempty_equiv_of_intertwiner_ne_zero`,
  `intertwiner_eq_zero_of_isEmpty_equiv`.
- `\label{thm:ars-spc-petersson-orthogonality}`,
  `\label{prop:ars-spc-smul-measure-orthogonality}`:
  `exists_peterssonContIntertwiner`, `peterssonPairing_eq_zero_of_isEmpty_equiv`,
  `peterssonPairing_eq_zero_of_smul_measure_of_isEmpty_equiv`,
  `nonempty_equiv_of_exists_peterssonPairing_ne_zero`.
- `\label{def:ars-spc-rank-cast}`, `\label{thm:ars-spc-cast-transport}`: `rankCastMulEquiv`,
  `castContRep`, `CastIntertwined`, `equivalence_castIntertwined`,
  `heckeCharacter_eq_of_castEquiv`, `hasUnramifiedSatakeParameter_of_castEquiv`.
- `\label{def:ars-spc-hecke-gl1-rep}`, `\label{thm:ars-spc-rank-one-classification}`:
  `heckeCharContRep`, `nonempty_heckeCharContRep_equiv_of_rank_one`.
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm

open Complex Filter IsDedekindDomain Matrix NumberField
open MeasureTheory hiding RightCosetQuotient
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace MatrixGroups NNReal
open scoped NumberField Topology

namespace PaperLib

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

/-! ### 1. Infinite-Dimensional Unitary Hilbert Schur Lemma via $C^*$ Functional Calculus -/

section HilbertSchur

private lemma nontrivial_clm_of_nontrivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hH : Nontrivial H) : Nontrivial (H →L[ℂ] H) := by
  obtain ⟨v, hv⟩ := @exists_ne H hH 0
  refine ⟨⟨1, 0, fun h10 ↦ hv ?_⟩⟩
  have happ := congrArg (fun T : H →L[ℂ] H ↦ T v) h10
  simpa using happ

private lemma ker_invariant_of_commute {G H : Type*} [Monoid G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) {B : H →L[ℂ] H}
    (hcomm : ∀ g : G, Commute B (π g)) :
    ∀ g : G, ∀ v ∈ LinearMap.ker (B : H →ₗ[ℂ] H), π g v ∈ LinearMap.ker (B : H →ₗ[ℂ] H) := by
  intro g v hv
  change B (π g v) = 0
  have hmul : (B * π g) v = (π g * B) v := congrArg (fun T : H →L[ℂ] H ↦ T v) (hcomm g)
  change B (π g v) = π g (B v) at hmul
  have hv0 : B v = 0 := hv
  rw [hmul, hv0, map_zero]

private lemma not_mem_spectrum_of_lt_intertwiner {G H : Type*} [Monoid G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {A : H →L[ℂ] H} (hsa : IsSelfAdjoint A) (hcomm : ∀ g : G, Commute A (π g))
    {a b : ℝ} (ha : a ∈ spectrum ℝ A) (hb : b ∈ spectrum ℝ A) (hlt : a < b) :
    False := by
  have hnt : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial hirr.nontrivial
  let m : ℝ := (a + b) / 2
  let f₁ : ℝ → ℝ := fun x ↦ max 0 (m - x)
  let f₂ : ℝ → ℝ := fun x ↦ max 0 (x - m)
  have hf₁_cont : Continuous f₁ := continuous_const.max (continuous_const.sub continuous_id)
  have hf₂_cont : Continuous f₂ := continuous_const.max (continuous_id.sub continuous_const)
  have hmul_zero : ∀ x : ℝ, f₁ x * f₂ x = 0 := by
    intro x
    rcases le_total x m with hxm | hmx
    · have h2 : f₂ x = 0 := max_eq_left (sub_nonpos.mpr hxm)
      rw [h2, mul_zero]
    · have h1 : f₁ x = 0 := max_eq_left (sub_nonpos.mpr hmx)
      rw [h1, zero_mul]
  let B₁ : H →L[ℂ] H := cfc f₁ A
  let B₂ : H →L[ℂ] H := cfc f₂ A
  have hB_prod : B₁ * B₂ = 0 := by
    dsimp only [B₁, B₂]
    rw [← cfc_mul f₁ f₂ A (hf := hf₁_cont.continuousOn) (hg := hf₂_cont.continuousOn)]
    have hfun : (fun x : ℝ ↦ f₁ x * f₂ x) = (0 : ℝ → ℝ) := funext hmul_zero
    rw [hfun, cfc_zero ℝ A]
  have hspec0 : spectrum ℝ (0 : H →L[ℂ] H) = {0} :=
    @spectrum.zero_eq ℝ (H →L[ℂ] H) _ _ _ hnt
  have hB₁_ne : B₁ ≠ 0 := by
    intro h0
    have hmem : f₁ a ∈ spectrum ℝ B₁ := by
      dsimp only [B₁]
      rw [cfc_map_spectrum f₁ A (hf := hf₁_cont.continuousOn) (ha := hsa)]
      exact ⟨a, ha, rfl⟩
    rw [h0, hspec0] at hmem
    have hpos : 0 < f₁ a := lt_max_of_lt_right (by
      dsimp only [m]
      linarith)
    exact hpos.ne' hmem
  have hB₂_ne : B₂ ≠ 0 := by
    intro h0
    have hmem : f₂ b ∈ spectrum ℝ B₂ := by
      dsimp only [B₂]
      rw [cfc_map_spectrum f₂ A (hf := hf₂_cont.continuousOn) (ha := hsa)]
      exact ⟨b, hb, rfl⟩
    rw [h0, hspec0] at hmem
    have hpos : 0 < f₂ b := lt_max_of_lt_right (by
      dsimp only [m]
      linarith)
    exact hpos.ne' hmem
  have hB₁_comm : ∀ g : G, Commute B₁ (π g) := fun g ↦ (hcomm g).cfc_real f₁
  let K : Submodule ℂ H := LinearMap.ker (B₁ : H →ₗ[ℂ] H)
  have hK_closed : IsClosed (K : Set H) := ContinuousLinearMap.isClosed_ker B₁
  have hK_inv : ∀ g : G, ∀ v ∈ K, π g v ∈ K := ker_invariant_of_commute π hB₁_comm
  rcases hirr.eq_bot_or_eq_top K hK_closed hK_inv with hbot | htop
  · obtain ⟨w, hw⟩ : ∃ w : H, B₂ w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hB₂_ne (ContinuousLinearMap.ext hall)
    have hw_ker : B₂ w ∈ K := by
      change B₁ (B₂ w) = 0
      have happ := congrArg (fun T : H →L[ℂ] H ↦ T w) hB_prod
      simpa using happ
    rw [hbot, Submodule.mem_bot] at hw_ker
    exact hw hw_ker
  · apply hB₁_ne
    ext v
    have hv : v ∈ K := htop ▸ Submodule.mem_top
    exact hv

private lemma spectrum_real_subsingleton_of_selfAdjoint_intertwiner {G H : Type*} [Monoid G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {A : H →L[ℂ] H} (hsa : IsSelfAdjoint A) (hcomm : ∀ g : G, Commute A (π g)) :
    (spectrum ℝ A).Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_mem_spectrum_of_lt_intertwiner hirr hsa hcomm ha hb hlt
  · exact not_mem_spectrum_of_lt_intertwiner hirr hsa hcomm hb ha hgt

/-- **Self-Adjoint Unitary Hilbert Schur Lemma**: every self-adjoint continuous self-intertwiner of
a topologically irreducible representation on a complete complex Hilbert space is a real scalar
multiple of the identity operator. -/
theorem exists_eq_smul_one_of_isSelfAdjoint_intertwiner {G H : Type*} [Monoid G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    (S : ContIntertwiningMap π π) (hsa : IsSelfAdjoint S.toContinuousLinearMap) :
    ∃ r : ℝ, S.toContinuousLinearMap = r • (1 : H →L[ℂ] H) := by
  have hnt : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial hirr.nontrivial
  let A : H →L[ℂ] H := S.toContinuousLinearMap
  have hcomm : ∀ g : G, Commute A (π g) := fun g ↦ S.isIntertwining' g
  have hsub := spectrum_real_subsingleton_of_selfAdjoint_intertwiner hirr hsa hcomm
  obtain ⟨z₀, hz₀⟩ := @spectrum.nonempty (H →L[ℂ] H) _ _ _ hnt A
  have hz₀_eq : z₀ = (z₀.re : ℂ) := hsa.mem_spectrum_eq_re hz₀
  let r : ℝ := z₀.re
  have hr_mem : r ∈ spectrum ℝ A := by
    rw [← IsSelfAdjoint.coe_mem_spectrum_complex (ha := hsa)]
    rwa [← hz₀_eq]
  refine ⟨r, ?_⟩
  calc
    A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A (ha := hsa)).symm
    _ = cfc (fun _ : ℝ ↦ r) A := cfc_congr fun x hx ↦ hsub hx hr_mem
    _ = algebraMap ℝ (H →L[ℂ] H) r := cfc_const r A (ha := hsa)
    _ = r • (1 : H →L[ℂ] H) := Algebra.algebraMap_eq_smul_one r

/-- **Unitary Hilbert Schur Lemma**: every continuous self-intertwiner of a unitary topologically
irreducible representation on a complete complex Hilbert space is a complex scalar multiple of `1`.
-/
theorem exists_eq_smul_one_of_isTopologicallyIrreducible {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    (S : ContIntertwiningMap π π) :
    ∃ c : ℂ, S = c • 1 := by
  let S_adj : ContIntertwiningMap π π := S.adjoint hπ hπ
  have hS_adj_clm : S_adj.toContinuousLinearMap =
      ContinuousLinearMap.adjoint S.toContinuousLinearMap :=
    S.toContinuousLinearMap_adjoint hπ hπ
  let S_re : ContIntertwiningMap π π := ((2 : ℝ)⁻¹ : ℂ) • (S + S_adj)
  let S_im : ContIntertwiningMap π π := (-(Complex.I * ((2 : ℝ)⁻¹ : ℂ))) • (S - S_adj)
  have hsa_re : IsSelfAdjoint S_re.toContinuousLinearMap := by
    rw [IsSelfAdjoint]
    dsimp only [S_re]
    rw [ContIntertwiningMap.toContinuousLinearMap_smul,
      ContIntertwiningMap.toContinuousLinearMap_add, hS_adj_clm,
      star_smul, star_add, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, add_comm]
    have hstar_half : star (((2 : ℝ)⁻¹ : ℂ)) = ((2 : ℝ)⁻¹ : ℂ) := by simp
    rw [hstar_half]
  have hsa_im : IsSelfAdjoint S_im.toContinuousLinearMap := by
    rw [IsSelfAdjoint]
    dsimp only [S_im]
    rw [ContIntertwiningMap.toContinuousLinearMap_smul,
      ContIntertwiningMap.toContinuousLinearMap_sub, hS_adj_clm,
      star_smul, star_sub, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    have hstar_i : star (-(Complex.I * ((2 : ℝ)⁻¹ : ℂ))) = Complex.I * ((2 : ℝ)⁻¹ : ℂ) := by
      simp
    rw [hstar_i]
    ext v
    simp only [smul_apply, sub_apply]
    module
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_isSelfAdjoint_intertwiner hirr S_re hsa_re
  obtain ⟨b, hb⟩ := exists_eq_smul_one_of_isSelfAdjoint_intertwiner hirr S_im hsa_im
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ContIntertwiningMap.ext ?_⟩
  ext v
  have hre_v := congrArg (fun T : H →L[ℂ] H ↦ T v) ha
  have him_v := congrArg (fun T : H →L[ℂ] H ↦ T v) hb
  simp only [S_re, S_im, ContIntertwiningMap.toContinuousLinearMap_smul,
    ContIntertwiningMap.toContinuousLinearMap_add, ContIntertwiningMap.toContinuousLinearMap_sub,
    smul_apply, add_apply, sub_apply, one_apply_eq_self] at hre_v him_v
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hdecomp : S.toContinuousLinearMap v =
      (((2 : ℝ)⁻¹ : ℂ) • (S.toContinuousLinearMap v + S_adj.toContinuousLinearMap v)) +
        Complex.I • ((-(Complex.I * ((2 : ℝ)⁻¹ : ℂ))) •
          (S.toContinuousLinearMap v - S_adj.toContinuousLinearMap v)) := by
    rw [smul_smul]
    have hcoeff : Complex.I * -(Complex.I * ((2 : ℝ)⁻¹ : ℂ)) = ((2 : ℝ)⁻¹ : ℂ) := by
      calc Complex.I * -(Complex.I * ((2 : ℝ)⁻¹ : ℂ))
          = -(Complex.I * Complex.I) * ((2 : ℝ)⁻¹ : ℂ) := by ring
        _ = ((2 : ℝ)⁻¹ : ℂ) := by
            rw [hI2]
            ring
    rw [hcoeff, smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
    norm_num
  change S.toContinuousLinearMap v = ((a : ℂ) + Complex.I * (b : ℂ)) • v
  rw [hdecomp, hre_v, him_v, ← Complex.coe_smul a v, ← Complex.coe_smul b v, smul_smul, add_smul]

/-- **Isometric Rescaling of Nonzero Unitary Hilbert Intertwiners**: every nonzero continuous
intertwiner `T : ContIntertwiningMap π₁ π₂` between unitary topologically irreducible Hilbert-space
representations rescales to a `G`-equivariant `LinearIsometryEquiv` `H₁ ≃ₗᵢ[ℂ] H₂`. -/
theorem exists_linearIsometryEquiv_of_intertwiner_ne_zero {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    {T : ContIntertwiningMap π₁ π₂} (hT : T ≠ 0) :
    ∃ (r : ℝ) (e : H₁ ≃ₗᵢ[ℂ] H₂),
      0 < r ∧
      (∀ v : H₁, T v = (r : ℂ) • e v) ∧
      ∀ (g : G) (v : H₁), e (π₁ g v) = π₂ g (e v) := by
  let T_adj : ContIntertwiningMap π₂ π₁ := T.adjoint hπ₁ hπ₂
  have hT_adj_clm : T_adj.toContinuousLinearMap =
      ContinuousLinearMap.adjoint T.toContinuousLinearMap :=
    T.toContinuousLinearMap_adjoint hπ₁ hπ₂
  obtain ⟨c₁, hc₁⟩ :=
    exists_eq_smul_one_of_isTopologicallyIrreducible hπ₁ hirr₁ (T_adj.comp T)
  obtain ⟨c₂, hc₂⟩ :=
    exists_eq_smul_one_of_isTopologicallyIrreducible hπ₂ hirr₂ (T.comp T_adj)
  have hc₁_apply : ∀ v : H₁,
      ContinuousLinearMap.adjoint T.toContinuousLinearMap (T.toContinuousLinearMap v) =
        c₁ • v := fun v ↦ by
    have h := congrArg (fun f : ContIntertwiningMap π₁ π₁ ↦ f.toContinuousLinearMap v) hc₁
    simpa [T_adj, hT_adj_clm] using h
  have hc₂_apply : ∀ w : H₂,
      T.toContinuousLinearMap (ContinuousLinearMap.adjoint T.toContinuousLinearMap w) =
        c₂ • w := fun w ↦ by
    have h := congrArg (fun f : ContIntertwiningMap π₂ π₂ ↦ f.toContinuousLinearMap w) hc₂
    simpa [T_adj, hT_adj_clm] using h
  obtain ⟨v₀, hv₀_ne⟩ : ∃ v₀ : H₁, T v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT
    ext v
    exact hall v
  have hv₀_zero : v₀ ≠ 0 := fun h0 ↦ hv₀_ne (by simp [h0])
  have hinner : ∀ v : H₁,
      (RCLike.ofReal ‖T.toContinuousLinearMap v‖ : ℂ) ^ 2 =
        (starRingEnd ℂ) c₁ * (RCLike.ofReal ‖v‖ : ℂ) ^ 2 := by
    intro v
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      ← ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap v
          (T.toContinuousLinearMap v),
      hc₁_apply v, inner_smul_left]
  have hnorm_sq : ∀ v : H₁, ‖T v‖ ^ 2 = ‖c₁‖ * ‖v‖ ^ 2 := by
    intro v
    rw [← T.toContinuousLinearMap_apply]
    simpa [norm_mul, norm_pow, RCLike.norm_ofReal] using congrArg norm (hinner v)
  have hc₁_pos : 0 < ‖c₁‖ := by
    have hpos_lhs : 0 < ‖T v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    have hpos_v₀ : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_zero)
    rw [hnorm_sq v₀] at hpos_lhs
    exact (mul_pos_iff_of_pos_right hpos_v₀).mp hpos_lhs
  let r : ℝ := Real.sqrt ‖c₁‖
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc₁_pos
  have hnorm_T : ∀ v : H₁, ‖T v‖ = r * ‖v‖ := by
    intro v
    rw [← Real.sqrt_sq (norm_nonneg (T v)), hnorm_sq v, Real.sqrt_mul (norm_nonneg c₁),
      Real.sqrt_sq (norm_nonneg v)]
  have hc₂_ne : c₂ ≠ 0 := by
    intro hc₂0
    have hw := hc₂_apply (T v₀)
    rw [hc₂0, zero_smul] at hw
    have h1 : T.toContinuousLinearMap ((c₁ : ℂ) • v₀) = 0 := by
      rw [← hc₁_apply v₀]
      exact hw
    rw [map_smul] at h1
    have hc₁_ne : c₁ ≠ 0 := norm_pos_iff.mp hc₁_pos
    exact hv₀_ne ((smul_eq_zero.mp h1).resolve_left hc₁_ne)
  let b : ℂ := ((r : ℝ) : ℂ)⁻¹
  have hb_norm : ‖b‖ = r⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  let L_iso : H₁ →ₗᵢ[ℂ] H₂ :=
    { toLinearMap := b • (T.toContinuousLinearMap : H₁ →ₗ[ℂ] H₂)
      norm_map' := fun v ↦ by
        change ‖b • T v‖ = ‖v‖
        rw [norm_smul, hb_norm, hnorm_T v, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] }
  have hsurj : Function.Surjective L_iso := by
    intro w
    refine ⟨(b⁻¹ * c₂⁻¹) • ContinuousLinearMap.adjoint T.toContinuousLinearMap w, ?_⟩
    change b • T.toContinuousLinearMap
      ((b⁻¹ * c₂⁻¹) • ContinuousLinearMap.adjoint T.toContinuousLinearMap w) = w
    rw [map_smul, hc₂_apply w, smul_smul, smul_smul]
    have hb_ne : b ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hscalar : b * (b⁻¹ * c₂⁻¹) * c₂ = 1 := by
      field_simp [hb_ne, hc₂_ne]
    rw [hscalar, one_smul]
  let e : H₁ ≃ₗᵢ[ℂ] H₂ := LinearIsometryEquiv.ofSurjective L_iso hsurj
  refine ⟨r, e, hr_pos, fun v ↦ ?_, fun g v ↦ ?_⟩
  · change T v = (r : ℂ) • (b • T v)
    rw [smul_smul]
    have hrb : (r : ℂ) * b = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    rw [hrb, one_smul]
  · change b • T (π₁ g v) = π₂ g (b • T v)
    rw [T.isIntertwining g v, map_smul]

/-- Every nonzero continuous intertwiner between unitary topologically irreducible Hilbert-space
representations witnesses `Nonempty (π₁.Equiv π₂)`. -/
theorem nonempty_equiv_of_intertwiner_ne_zero {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    {T : ContIntertwiningMap π₁ π₂} (hT : T ≠ 0) :
    Nonempty (π₁.Equiv π₂) := by
  obtain ⟨_, e, _, _, hinter⟩ :=
    exists_linearIsometryEquiv_of_intertwiner_ne_zero hπ₁ hπ₂ hirr₁ hirr₂ hT
  refine ⟨ContRepresentation.Equiv.mk e.toContinuousLinearEquiv fun g ↦ ?_⟩
  ext v
  exact hinter g v

/-- **Vanishing Half of Unitary Hilbert Schur's Lemma**: if `IsEmpty (π₁.Equiv π₂)`, then every
continuous intertwiner `T : ContIntertwiningMap π₁ π₂` between unitary topologically irreducible
Hilbert-space representations is `0`. -/
theorem intertwiner_eq_zero_of_isEmpty_equiv {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    (hemp : IsEmpty (π₁.Equiv π₂)) (T : ContIntertwiningMap π₁ π₂) :
    T = 0 := by
  by_contra hT
  obtain ⟨φ⟩ := nonempty_equiv_of_intertwiner_ne_zero hπ₁ hπ₂ hirr₁ hirr₂ hT
  exact hemp.false φ

end HilbertSchur

/-! ### 2. Adelic Petersson $L^2$-Intertwining and Cuspidal Orthogonality -/

section PeterssonOrthogonality

open QuotientHaar (projectiveQuotientSubgroup projectiveQuotientSubgroup_def)

variable {F : Type*} [Field F] [NumberField F]

/-- Pointwise Hermitian products $\overline{f_2(g)}\,f_1(g)$ of $(\mathrm{GL}_n(F), \omega)$-
equivariant functions with a unitary Hecke character $\omega$ ($\omega.\mathrm{shift} = 0$) are
left-invariant under `projectiveQuotientSubgroup F n`. -/
theorem isLeftSubgroupInvariant_conj_mul_of_equivariant {n : ℕ}
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {f₁ f₂ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hγ₁ : ∀ γ : GL (Fin n) F, ∀ g, f₁ (rationalGLHom (𝓞 F) F n γ * g) = f₁ g)
    (hz₁ : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f₁ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f₁ g)
    (hγ₂ : ∀ γ : GL (Fin n) F, ∀ g, f₂ (rationalGLHom (𝓞 F) F n γ * g) = f₂ g)
    (hz₂ : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f₂ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f₂ g) :
    IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n)
      (fun g ↦ star (f₂ g) * f₁ g) := by
  refine IsLeftSubgroupInvariant.sup ?_ ?_
  · rintro _ ⟨z, rfl⟩ g
    dsimp only
    rw [hz₁ z g, hz₂ z g, star_mul]
    have hnorm : ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
      rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero]
    have hunit : star (ω (QuotientGroup.mk z) : ℂ) * (ω (QuotientGroup.mk z) : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hnorm, one_pow,
        Complex.ofReal_one]
    calc
      (star (f₂ g) * star (ω (QuotientGroup.mk z) : ℂ)) *
          ((ω (QuotientGroup.mk z) : ℂ) * f₁ g) =
        (star (ω (QuotientGroup.mk z) : ℂ) * (ω (QuotientGroup.mk z) : ℂ)) *
          (star (f₂ g) * f₁ g) := by ring
      _ = star (f₂ g) * f₁ g := by rw [hunit, one_mul]
  · rintro _ ⟨γ, rfl⟩ g
    dsimp only
    rw [hγ₁ γ g, hγ₂ γ g]

private lemma quotient_continuous_leftCosetEval {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) {f : G → ℂ} (hf : Continuous f) (hinv : IsLeftSubgroupInvariant Γ f) :
    Continuous (leftCosetEval Γ f) := by
  have hquot : Topology.IsQuotientMap (Quotient.mk (QuotientGroup.rightRel Γ)) :=
    isQuotientMap_quotient_mk'
  rw [hquot.continuous_iff]
  have heq : leftCosetEval Γ f ∘ Quotient.mk (QuotientGroup.rightRel Γ) = f :=
    funext fun g ↦ leftCosetEval_mk hinv g
  rwa [heq]

/-- Cauchy–Schwarz integrability and norm bound for the quotient Hermitian pairing of two
continuous $(\mathrm{GL}_n(F), \omega)$-equivariant functions with square-integrable norms. -/
theorem integrable_leftCosetEval_conj_mul {n : ℕ} {ω : HeckeCharacter F} (hω : ω.shift = 0)
    [MeasurableSpace (RightCosetQuotient (projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (projectiveQuotientSubgroup F n))]
    {μQ : Measure (RightCosetQuotient (projectiveQuotientSubgroup F n))}
    {f₁ f₂ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (hγ₁ : ∀ γ : GL (Fin n) F, ∀ g, f₁ (rationalGLHom (𝓞 F) F n γ * g) = f₁ g)
    (hz₁ : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f₁ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f₁ g)
    (hinv_sq₁ : IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n)
      (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)))
    (hint₁ : Integrable
      (leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ))) μQ)
    (hγ₂ : ∀ γ : GL (Fin n) F, ∀ g, f₂ (rationalGLHom (𝓞 F) F n γ * g) = f₂ g)
    (hz₂ : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f₂ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f₂ g)
    (hinv_sq₂ : IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n)
      (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)))
    (hint₂ : Integrable
      (leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ))) μQ) :
    Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ star (f₂ g) * f₁ g)) μQ ∧
      ‖∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (f₂ g) * f₁ g) q ∂μQ‖ ≤
        Real.sqrt (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) q ∂μQ) *
        Real.sqrt (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)) q ∂μQ) := by
  have hinv_prod := isLeftSubgroupInvariant_conj_mul_of_equivariant hω hγ₁ hz₁ hγ₂ hz₂
  have hcont_prod : Continuous (leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ star (f₂ g) * f₁ g)) :=
    quotient_continuous_leftCosetEval _ ((continuous_star.comp hc₂).mul hc₁) hinv_prod
  have hbound_dom : ∀ q,
      ‖leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ star (f₂ g) * f₁ g) q‖ ≤
        ((2 : ℝ)⁻¹) * (leftCosetEval (projectiveQuotientSubgroup F n)
            (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) q +
          leftCosetEval (projectiveQuotientSubgroup F n)
            (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)) q) := by
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [leftCosetEval_mk hinv_prod g, leftCosetEval_mk hinv_sq₁ g, leftCosetEval_mk hinv_sq₂ g,
      norm_mul, norm_star]
    have hsq : 0 ≤ (‖f₁ g‖ - ‖f₂ g‖) ^ 2 := sq_nonneg _
    linarith
  have hint_prod : Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ star (f₂ g) * f₁ g)) μQ :=
    Integrable.mono' ((hint₁.add hint₂).const_mul ((2 : ℝ)⁻¹))
      hcont_prod.aestronglyMeasurable (Eventually.of_forall hbound_dom)
  refine ⟨hint_prod, ?_⟩
  let A : ℝ := ∫ q, leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) q ∂μQ
  let B : ℝ := ∫ q,
    ‖leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ star (f₂ g) * f₁ g) q‖ ∂μQ
  let C : ℝ := ∫ q, leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)) q ∂μQ
  have hA_nn : 0 ≤ A := integral_nonneg fun q ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [leftCosetEval_mk hinv_sq₁ g]
    exact sq_nonneg _
  have : 0 ≤ C := integral_nonneg fun q ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [leftCosetEval_mk hinv_sq₂ g]
    exact sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have heq_int :
        t ^ 2 * A - 2 * t * B + C =
          ∫ q,
            (t ^ 2 * leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) q -
              2 * t *
                ‖leftCosetEval (projectiveQuotientSubgroup F n)
                  (fun g ↦ star (f₂ g) * f₁ g) q‖ +
              leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)) q) ∂μQ := by
      dsimp only [A, B, C]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hint₁.const_mul (t ^ 2)) (hint_prod.norm.const_mul (2 * t))]
      have hsub_int : Integrable (fun q ↦
          t ^ 2 * leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) q -
            2 * t *
              ‖leftCosetEval (projectiveQuotientSubgroup F n)
                (fun g ↦ star (f₂ g) * f₁ g) q‖) μQ :=
        (hint₁.const_mul (t ^ 2)).sub (hint_prod.norm.const_mul (2 * t))
      rw [← integral_add hsub_int hint₂]
    rw [heq_int]
    refine integral_nonneg fun q ↦ ?_
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [leftCosetEval_mk hinv_prod g, leftCosetEval_mk hinv_sq₁ g, leftCosetEval_mk hinv_sq₂ g,
      norm_mul, norm_star]
    have hsq_eq :
        t ^ 2 * ‖f₁ g‖ ^ 2 - 2 * t * (‖f₂ g‖ * ‖f₁ g‖) + ‖f₂ g‖ ^ 2 =
          (t * ‖f₁ g‖ - ‖f₂ g‖) ^ 2 := by
      ring
    rw [hsq_eq]
    exact sq_nonneg _
  have hB_sq : B ^ 2 ≤ A * C := by
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, zero_mul]
      have hB0 : B = 0 := by
        by_contra hB_ne
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
        have hq := hquad ((C + 1) / (2 * B))
        have hsimpl : ((C + 1) / (2 * B)) ^ 2 * A - 2 * ((C + 1) / (2 * B)) * B + C = -1 := by
          rw [← hA0]
          field_simp [hB_pos.ne']
          ring
        linarith
      rw [hB0]
      norm_num
    · have hq := hquad (B / A)
      have hmul := mul_nonneg hA_pos.le hq
      have hsimpl : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
        field_simp [hA_pos.ne']
        ring
      linarith
  have hB_le : B ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA_nn, ← Real.sqrt_sq hB_nn]
    exact Real.sqrt_le_sqrt hB_sq
  exact (norm_integral_le_integral_norm _).trans hB_le

private lemma leftCosetEval_conj_mul_mk {n : ℕ} {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {f₁ f₂ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hγ₁ : ∀ γ : GL (Fin n) F, ∀ g, f₁ (rationalGLHom (𝓞 F) F n γ * g) = f₁ g)
    (hz₁ : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f₁ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f₁ g)
    (hγ₂ : ∀ γ : GL (Fin n) F, ∀ g, f₂ (rationalGLHom (𝓞 F) F n γ * g) = f₂ g)
    (hz₂ : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f₂ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f₂ g)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    leftCosetEval (projectiveQuotientSubgroup F n) (fun x ↦ star (f₂ x) * f₁ x)
        (Quotient.mk (QuotientGroup.rightRel (projectiveQuotientSubgroup F n)) g) =
      star (f₂ g) * f₁ g :=
  leftCosetEval_mk (isLeftSubgroupInvariant_conj_mul_of_equivariant hω hγ₁ hz₁ hγ₂ hz₂) g

section PeterssonModel

variable {n : ℕ} {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [MeasurableSpace (RightCosetQuotient (projectiveQuotientSubgroup F n))]
  [BorelSpace (RightCosetQuotient (projectiveQuotientSubgroup F n))]

section CommonMeasure

variable {ω : HeckeCharacter F} (hω : ω.shift = 0)
  {π₁ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₁}
  {π₂ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₂}
  (hπ₁_unit : π₁.IsUnitary) (hπ₂_unit : π₂.IsUnitary)
  (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
  (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
  (μQ : Measure (RightCosetQuotient (projectiveQuotientSubgroup F n)))
  (hrinv : IsRightInvariantCosetMeasure (projectiveQuotientSubgroup F n) μQ)
  (W₁ : Submodule ℂ H₁) (ι₁ : W₁ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (C₁ : ℝ)
  (hC₁ : 0 < C₁) (hdense₁ : Dense (W₁ : Set H₁))
  (hinv₁ : ∀ g (w : W₁), π₁ g w.1 ∈ W₁)
  (heq₁ : ∀ (w : W₁) h g (hw' : π₁ h w.1 ∈ W₁), ι₁ ⟨π₁ h w.1, hw'⟩ g = ι₁ w (g * h))
  (hmod₁ : ∀ w : W₁, Continuous (ι₁ w) ∧
    (∀ γ : GL (Fin n) F, ∀ g, ι₁ w (rationalGLHom (𝓞 F) F n γ * g) = ι₁ w g) ∧
    (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      ι₁ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        (ω (QuotientGroup.mk z) : ℂ) * ι₁ w g) ∧
    IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n) (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ)) ∧
    Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ))) μQ ∧
    (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ)) q ∂μQ) = C₁ * ‖w.1‖ ^ 2)
  (W₂ : Submodule ℂ H₂) (ι₂ : W₂ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (C₂ : ℝ)
  (hC₂ : 0 < C₂) (hdense₂ : Dense (W₂ : Set H₂))
  (hinv₂ : ∀ g (w : W₂), π₂ g w.1 ∈ W₂)
  (heq₂ : ∀ (w : W₂) h g (hw' : π₂ h w.1 ∈ W₂), ι₂ ⟨π₂ h w.1, hw'⟩ g = ι₂ w (g * h))
  (hmod₂ : ∀ w : W₂, Continuous (ι₂ w) ∧
    (∀ γ : GL (Fin n) F, ∀ g, ι₂ w (rationalGLHom (𝓞 F) F n γ * g) = ι₂ w g) ∧
    (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      ι₂ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        (ω (QuotientGroup.mk z) : ℂ) * ι₂ w g) ∧
    IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n) (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) ∧
    Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ))) μQ ∧
    (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) q ∂μQ) = C₂ * ‖w.1‖ ^ 2)

include hω hπ₂_unit hrinv hC₁ hdense₁ hinv₁ heq₁ hmod₁ hC₂ hdense₂ hinv₂ heq₂ hmod₂ in
/-- **Riesz-Represented Adelic Petersson Intertwining Operator**: given two unitary Hilbert-space
representations `π₁, π₂` of $\mathrm{GL}_n(\mathbb{A}_F)$ realized $L^2$-proportionally on dense
invariant subspaces `W₁, W₂` with respect to a right-invariant Borel measure `μQ` on
`RightCosetQuotient (projectiveQuotientSubgroup F n)` and common unitary central character `ω`,
there exists a bounded `ContIntertwiningMap π₁ π₂` representing the quotient Petersson inner
product on `W₁ × W₂`. -/
theorem exists_peterssonContIntertwiner :
    ∃ T : ContIntertwiningMap π₁ π₂,
      ∀ (w₁ : W₁) (w₂ : W₂),
        ⟪w₂.1, T w₁.1⟫_ℂ =
          ∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
            (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g) q ∂μQ := by
  let K : ℝ := Real.sqrt C₁ * Real.sqrt C₂
  have hpair : ∀ (w₁ : W₁) (w₂ : W₂),
      Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g)) μQ ∧
      ‖∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g) q ∂μQ‖ ≤ K * ‖w₁.1‖ * ‖w₂.1‖ := by
    intro w₁ w₂
    obtain ⟨hc₁, hγ₁, hz₁, hli₁, hint₁, hnorm₁⟩ := hmod₁ w₁
    obtain ⟨hc₂, hγ₂, hz₂, hli₂, hint₂, hnorm₂⟩ := hmod₂ w₂
    obtain ⟨hint, hbnd⟩ := integrable_leftCosetEval_conj_mul hω hc₁ hc₂ hγ₁ hz₁ hli₁ hint₁
      hγ₂ hz₂ hli₂ hint₂
    refine ⟨hint, hbnd.trans_eq ?_⟩
    rw [hnorm₁, hnorm₂, Real.sqrt_mul hC₁.le, Real.sqrt_mul hC₂.le,
      Real.sqrt_sq (norm_nonneg w₁.1), Real.sqrt_sq (norm_nonneg w₂.1)]
    dsimp only [K]
    ring
  have hiso₂ : Isometry (W₂.subtypeL : W₂ →L[ℂ] H₂) := Submodule.subtypeₗᵢ W₂ |>.isometry
  have hd₂ : DenseRange (W₂.subtypeL : W₂ →L[ℂ] H₂) := by
    simpa [Submodule.range_subtype] using hdense₂
  have hiso₁ : Isometry (W₁.subtypeL : W₁ →L[ℂ] H₁) := Submodule.subtypeₗᵢ W₁ |>.isometry
  have hd₁ : DenseRange (W₁.subtypeL : W₁ →L[ℂ] H₁) := by
    simpa [Submodule.range_subtype] using hdense₁
  let φ_W₂ : W₁ → (W₂ →L[ℂ] ℂ) := fun w₁ ↦
    LinearMap.mkContinuous
      { toFun := fun w₂ ↦ star (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g) q ∂μQ)
        map_add' := fun u v ↦ by
          have hfun : ∀ q,
              leftCosetEval (projectiveQuotientSubgroup F n)
                (fun g ↦ star (ι₂ (u + v) g) * ι₁ w₁ g) q =
              leftCosetEval (projectiveQuotientSubgroup F n)
                (fun g ↦ star (ι₂ u g) * ι₁ w₁ g) q +
              leftCosetEval (projectiveQuotientSubgroup F n)
                (fun g ↦ star (ι₂ v g) * ι₁ w₁ g) q := by
            intro q
            obtain ⟨g, rfl⟩ := Quotient.exists_rep q
            rw [leftCosetEval_conj_mul_mk hω (hmod₁ w₁).2.1 (hmod₁ w₁).2.2.1
                (hmod₂ (u + v)).2.1 (hmod₂ (u + v)).2.2.1 g,
              leftCosetEval_conj_mul_mk hω (hmod₁ w₁).2.1 (hmod₁ w₁).2.2.1
                (hmod₂ u).2.1 (hmod₂ u).2.2.1 g,
              leftCosetEval_conj_mul_mk hω (hmod₁ w₁).2.1 (hmod₁ w₁).2.2.1
                (hmod₂ v).2.1 (hmod₂ v).2.2.1 g,
              map_add, Pi.add_apply, star_add, add_mul]
          simp_rw [hfun]
          rw [integral_add (hpair w₁ u).1 (hpair w₁ v).1, star_add]
        map_smul' := fun c u ↦ by
          have hfun : ∀ q,
              leftCosetEval (projectiveQuotientSubgroup F n)
                (fun g ↦ star (ι₂ (c • u) g) * ι₁ w₁ g) q =
              star c * leftCosetEval (projectiveQuotientSubgroup F n)
                (fun g ↦ star (ι₂ u g) * ι₁ w₁ g) q := by
            intro q
            obtain ⟨g, rfl⟩ := Quotient.exists_rep q
            rw [leftCosetEval_conj_mul_mk hω (hmod₁ w₁).2.1 (hmod₁ w₁).2.2.1
                (hmod₂ (c • u)).2.1 (hmod₂ (c • u)).2.2.1 g,
              leftCosetEval_conj_mul_mk hω (hmod₁ w₁).2.1 (hmod₁ w₁).2.2.1
                (hmod₂ u).2.1 (hmod₂ u).2.2.1 g,
              map_smul, Pi.smul_apply, star_smul, smul_eq_mul, mul_assoc]
          simp_rw [hfun]
          rw [integral_const_mul, star_mul', star_star]
          rfl }
      (K * ‖w₁.1‖)
      (fun w₂ ↦ by
        change ‖star _‖ ≤ K * ‖w₁.1‖ * ‖w₂.1‖
        rw [norm_star]
        exact (hpair w₁ w₂).2)
  let φ_H₂ : W₁ → StrongDual ℂ H₂ := fun w₁ ↦ (φ_W₂ w₁).extend W₂.subtypeL
  let T₀_fun : W₁ → H₂ := fun w₁ ↦ (InnerProductSpace.toDual ℂ H₂).symm (φ_H₂ w₁)
  have hT₀_inner : ∀ (w₁ : W₁) (w₂ : W₂),
      ⟪w₂.1, T₀_fun w₁⟫_ℂ =
        ∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g) q ∂μQ := by
    intro w₁ w₂
    have happ : φ_H₂ w₁ w₂.1 = φ_W₂ w₁ w₂ :=
      ContinuousLinearMap.extend_eq (φ_W₂ w₁) hd₂ hiso₂.isUniformInducing w₂
    have hdual : ⟪T₀_fun w₁, w₂.1⟫_ℂ = φ_H₂ w₁ w₂.1 :=
      InnerProductSpace.toDual_symm_apply
    have hconj : ⟪w₂.1, T₀_fun w₁⟫_ℂ = star ⟪T₀_fun w₁, w₂.1⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj, hdual, happ]
    change star (star _) = _
    exact star_star _
  have hT₀_add : ∀ u v : W₁, T₀_fun (u + v) = T₀_fun u + T₀_fun v := by
    intro u v
    apply ext_inner_left ℂ
    intro x
    refine DenseRange.induction_on hd₂ x
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) fun w₂ ↦ ?_
    change ⟪w₂.1, T₀_fun (u + v)⟫_ℂ = ⟪w₂.1, T₀_fun u + T₀_fun v⟫_ℂ
    rw [inner_add_right, hT₀_inner, hT₀_inner, hT₀_inner]
    have hfun : ∀ q,
        leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ (u + v) g) q =
        leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ u g) q +
        leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ v g) q := by
      intro q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [leftCosetEval_conj_mul_mk hω (hmod₁ (u + v)).2.1 (hmod₁ (u + v)).2.2.1
          (hmod₂ w₂).2.1 (hmod₂ w₂).2.2.1 g,
        leftCosetEval_conj_mul_mk hω (hmod₁ u).2.1 (hmod₁ u).2.2.1
          (hmod₂ w₂).2.1 (hmod₂ w₂).2.2.1 g,
        leftCosetEval_conj_mul_mk hω (hmod₁ v).2.1 (hmod₁ v).2.2.1
          (hmod₂ w₂).2.1 (hmod₂ w₂).2.2.1 g,
        map_add, Pi.add_apply, mul_add]
    simp_rw [hfun]
    rw [integral_add (hpair u w₂).1 (hpair v w₂).1]
  have hT₀_smul : ∀ (c : ℂ) (u : W₁), T₀_fun (c • u) = c • T₀_fun u := by
    intro c u
    apply ext_inner_left ℂ
    intro x
    refine DenseRange.induction_on hd₂ x
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) fun w₂ ↦ ?_
    change ⟪w₂.1, T₀_fun (c • u)⟫_ℂ = ⟪w₂.1, c • T₀_fun u⟫_ℂ
    rw [inner_smul_right, hT₀_inner, hT₀_inner]
    have hfun : ∀ q,
        leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ (c • u) g) q =
        c * leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ u g) q := by
      intro q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [leftCosetEval_conj_mul_mk hω (hmod₁ (c • u)).2.1 (hmod₁ (c • u)).2.2.1
          (hmod₂ w₂).2.1 (hmod₂ w₂).2.2.1 g,
        leftCosetEval_conj_mul_mk hω (hmod₁ u).2.1 (hmod₁ u).2.2.1
          (hmod₂ w₂).2.1 (hmod₂ w₂).2.2.1 g,
        map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hfun]
    rw [integral_const_mul]
  have hT₀_norm : ∀ w₁ : W₁, ‖T₀_fun w₁‖ ≤ K * ‖w₁.1‖ := by
    intro w₁
    dsimp only [T₀_fun]
    rw [LinearIsometryEquiv.norm_map]
    have hnorm_ext : ‖φ_H₂ w₁‖ ≤ (1 : ℝ≥0) * ‖φ_W₂ w₁‖ :=
      ContinuousLinearMap.opNorm_extend_le (φ_W₂ w₁) hd₂ fun u ↦ by simp
    have hnorm_ext' : ‖φ_H₂ w₁‖ ≤ ‖φ_W₂ w₁‖ := by simpa using hnorm_ext
    exact hnorm_ext'.trans
      (LinearMap.mkContinuous_norm_le _ (mul_nonneg (by positivity) (norm_nonneg w₁.1)) _)
  let T_W₁ : W₁ →L[ℂ] H₂ :=
    LinearMap.mkContinuous { toFun := T₀_fun, map_add' := hT₀_add, map_smul' := hT₀_smul } K
      hT₀_norm
  let T_clm : H₁ →L[ℂ] H₂ := T_W₁.extend W₁.subtypeL
  have hT_on_W₁ : ∀ w₁ : W₁, T_clm w₁.1 = T₀_fun w₁ := fun w₁ ↦
    ContinuousLinearMap.extend_eq T_W₁ hd₁ hiso₁.isUniformInducing w₁
  have hinter : ∀ h : GL (Fin n) (AdeleRing (𝓞 F) F), T_clm ∘L π₁ h = π₂ h ∘L T_clm := by
    intro h
    apply ContinuousLinearMap.ext
    intro x
    refine DenseRange.induction_on hd₁ x
      (isClosed_eq (T_clm.comp (π₁ h)).continuous ((π₂ h).comp T_clm).continuous) fun w₁ ↦ ?_
    apply ext_inner_left ℂ
    intro y
    refine DenseRange.induction_on hd₂ y
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) fun w₂ ↦ ?_
    let w₁' : W₁ := ⟨π₁ h w₁.1, hinv₁ h w₁⟩
    let w₂' : W₂ := ⟨π₂ h⁻¹ w₂.1, hinv₂ h⁻¹ w₂⟩
    change ⟪w₂.1, T_clm (π₁ h w₁.1)⟫_ℂ = ⟪w₂.1, π₂ h (T_clm w₁.1)⟫_ℂ
    rw [hπ₂_unit.inner_map_right h w₂.1 (T_clm w₁.1),
      show π₁ h w₁.1 = w₁'.1 from rfl, show π₂ h⁻¹ w₂.1 = w₂'.1 from rfl,
      hT_on_W₁ w₁', hT_on_W₁ w₁, hT₀_inner w₁' w₂, hT₀_inner w₁ w₂']
    have hi_rhs := isLeftSubgroupInvariant_conj_mul_of_equivariant hω
      (hmod₁ w₁).2.1 (hmod₁ w₁).2.2.1 (hmod₂ w₂').2.1 (hmod₂ w₂').2.2.1
    have hcomp : leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁' g) =
        leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂' g) * ι₁ w₁ g) ∘
          rightMulCoset (projectiveQuotientSubgroup F n) h := by
      ext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      dsimp only [Function.comp_apply]
      rw [rightMulCoset_mk,
        leftCosetEval_conj_mul_mk hω (hmod₁ w₁').2.1 (hmod₁ w₁').2.2.1
          (hmod₂ w₂).2.1 (hmod₂ w₂).2.2.1 g,
        leftCosetEval_mk hi_rhs (g * h),
        heq₁ w₁ h g (hinv₁ h w₁), heq₂ w₂ h⁻¹ (g * h) (hinv₂ h⁻¹ w₂), mul_inv_cancel_right]
    have hmeas_rm : Measurable (rightMulCoset (projectiveQuotientSubgroup F n) h) := by
      refine Continuous.measurable ?_
      have hquot : Topology.IsQuotientMap
          (Quotient.mk (QuotientGroup.rightRel (projectiveQuotientSubgroup F n))) :=
        isQuotientMap_quotient_mk'
      rw [hquot.continuous_iff]
      have heq_rm : rightMulCoset (projectiveQuotientSubgroup F n) h ∘
            Quotient.mk (QuotientGroup.rightRel (projectiveQuotientSubgroup F n)) =
          Quotient.mk (QuotientGroup.rightRel (projectiveQuotientSubgroup F n)) ∘ (· * h) :=
        funext fun g ↦ rightMulCoset_mk (projectiveQuotientSubgroup F n) h g
      rw [heq_rm]
      exact hquot.continuous.comp (continuous_id.mul continuous_const)
    have hcont_rhs : Continuous (leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ star (ι₂ w₂' g) * ι₁ w₁ g)) :=
      quotient_continuous_leftCosetEval _
        ((continuous_star.comp (hmod₂ w₂').1).mul (hmod₁ w₁).1) hi_rhs
    rw [hcomp]
    dsimp only [Function.comp_apply]
    have hmap_eq : Measure.map (rightMulCoset (projectiveQuotientSubgroup F n) h) μQ = μQ :=
      hrinv h
    have hint_map := integral_map hmeas_rm.aemeasurable
      (hcont_rhs.aestronglyMeasurable
        (μ := Measure.map (rightMulCoset (projectiveQuotientSubgroup F n) h) μQ))
    rw [hmap_eq] at hint_map
    exact hint_map.symm
  refine ⟨⟨T_clm, hinter⟩, fun w₁ w₂ ↦ ?_⟩
  change ⟪w₂.1, T_clm w₁.1⟫_ℂ = _
  rw [hT_on_W₁ w₁, hT₀_inner w₁ w₂]

variable [CompleteSpace H₁]

include hω hπ₁_unit hπ₂_unit hirr₁ hirr₂ hrinv hC₁ hdense₁ hinv₁ heq₁ hmod₁
  hC₂ hdense₂ hinv₂ heq₂ hmod₂ in
/-- **Adelic Petersson Orthogonality of Inequivalent Irreducible Representations**: if `π₁` and
`π₂` are unitary topologically irreducible Hilbert-space representations realized on a common
quotient measure `μQ` (with common unitary central character `ω`), and `IsEmpty (π₁.Equiv π₂)`,
then the quotient Petersson pairing of `ι₁ w₁` and `ι₂ w₂` vanishes identically on `W₁ × W₂`. -/
theorem peterssonPairing_eq_zero_of_isEmpty_equiv
    (hemp : IsEmpty (π₁.Equiv π₂)) :
    ∀ (w₁ : W₁) (w₂ : W₂),
      ∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g) q ∂μQ = 0 := by
  obtain ⟨T, hT_pair⟩ := exists_peterssonContIntertwiner hω hπ₂_unit μQ hrinv
    W₁ ι₁ C₁ hC₁ hdense₁ hinv₁ heq₁ hmod₁ W₂ ι₂ C₂ hC₂ hdense₂ hinv₂ heq₂ hmod₂
  have hT0 : T = 0 := intertwiner_eq_zero_of_isEmpty_equiv hπ₁_unit hπ₂_unit hirr₁ hirr₂ hemp T
  intro w₁ w₂
  rw [← hT_pair w₁ w₂, hT0, ContIntertwiningMap.zero_apply, inner_zero_right]

include hω hπ₁_unit hπ₂_unit hirr₁ hirr₂ hrinv hC₁ hdense₁ hinv₁ heq₁ hmod₁
  hC₂ hdense₂ hinv₂ heq₂ hmod₂ in
/-- **Continuous Intertwining Equivalence from Nonvanishing Petersson Pairing**: if a single pair
of vectors `(w₁, w₂) ∈ W₁ × W₂` has nonzero quotient Petersson inner product, then `π₁` and `π₂`
are continuously intertwined (`Nonempty (π₁.Equiv π₂)`). -/
theorem nonempty_equiv_of_exists_peterssonPairing_ne_zero
    (hne : ∃ (w₁ : W₁) (w₂ : W₂),
        ∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g) q ∂μQ ≠ 0) :
    Nonempty (π₁.Equiv π₂) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  obtain ⟨w₁, w₂, hw⟩ := hne
  exact hw (peterssonPairing_eq_zero_of_isEmpty_equiv hω hπ₁_unit hπ₂_unit hirr₁ hirr₂
    μQ hrinv W₁ ι₁ C₁ hC₁ hdense₁ hinv₁ heq₁ hmod₁ W₂ ι₂ C₂ hC₂ hdense₂ hinv₂ heq₂ hmod₂
    hemp w₁ w₂)

end CommonMeasure

variable [CompleteSpace H₁]

/-- **Two-Measure Rescaled Petersson Orthogonality**: if `π₁` is realized $L^2(\mu_{Q,1})$-
proportionally (`C₁ > 0`), `π₂` is realized $L^2(\mu_{Q,2})$-proportionally (`C₂ > 0`) on a
positively rescaled measure `μQ₂ = (c : ℝ≥0) • μQ₁` (`0 < (c : ℝ)`), and `IsEmpty (π₁.Equiv π₂)`,
then `∫ z, leftCosetEval (projectiveQuotientSubgroup F n) (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z
∂μQ₁ = 0` for all `w₁ ∈ W₁`, `w₂ ∈ W₂`. -/
theorem peterssonPairing_eq_zero_of_smul_measure_of_isEmpty_equiv
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π₁ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₂}
    (hπ₁_unit : π₁.IsUnitary) (hπ₂_unit : π₂.IsUnitary)
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    (μQ₁ μQ₂ : Measure (RightCosetQuotient (projectiveQuotientSubgroup F n)))
    (c : ℝ≥0) (hc : 0 < (c : ℝ)) (hμ : μQ₂ = c • μQ₁)
    (hrinv₁ : IsRightInvariantCosetMeasure (projectiveQuotientSubgroup F n) μQ₁)
    (W₁ : Submodule ℂ H₁) (ι₁ : W₁ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (C₁ : ℝ)
    (hC₁ : 0 < C₁) (hdense₁ : Dense (W₁ : Set H₁))
    (hinv₁ : ∀ g (w : W₁), π₁ g w.1 ∈ W₁)
    (heq₁ : ∀ (w : W₁) h g (hw' : π₁ h w.1 ∈ W₁), ι₁ ⟨π₁ h w.1, hw'⟩ g = ι₁ w (g * h))
    (hmod₁ : ∀ w : W₁, Continuous (ι₁ w) ∧
      (∀ γ : GL (Fin n) F, ∀ g, ι₁ w (rationalGLHom (𝓞 F) F n γ * g) = ι₁ w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        ι₁ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * ι₁ w g) ∧
      IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n) (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ)) ∧
      Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ))) μQ₁ ∧
      (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ)) q ∂μQ₁) = C₁ * ‖w.1‖ ^ 2)
    (W₂ : Submodule ℂ H₂) (ι₂ : W₂ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (C₂ : ℝ)
    (hC₂ : 0 < C₂) (hdense₂ : Dense (W₂ : Set H₂))
    (hinv₂ : ∀ g (w : W₂), π₂ g w.1 ∈ W₂)
    (heq₂ : ∀ (w : W₂) h g (hw' : π₂ h w.1 ∈ W₂), ι₂ ⟨π₂ h w.1, hw'⟩ g = ι₂ w (g * h))
    (hmod₂ : ∀ w : W₂, Continuous (ι₂ w) ∧
      (∀ γ : GL (Fin n) F, ∀ g, ι₂ w (rationalGLHom (𝓞 F) F n γ * g) = ι₂ w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        ι₂ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * ι₂ w g) ∧
      IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n) (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) ∧
      Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ))) μQ₂ ∧
      (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) q ∂μQ₂) = C₂ * ‖w.1‖ ^ 2)
    (hemp : IsEmpty (π₁.Equiv π₂)) :
    ∀ (w₁ : W₁) (w₂ : W₂),
      ∫ z, leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ₁ = 0 := by
  have hc_ne : c ≠ 0 := NNReal.coe_ne_zero.mp hc.ne'
  have hμ₁_eq : μQ₁ = c⁻¹ • μQ₂ := by
    rw [hμ, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hμ₁_le : μQ₁ ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • μQ₂ := hμ₁_eq.le
  have hmod₂' : ∀ w : W₂, Continuous (ι₂ w) ∧
      (∀ γ : GL (Fin n) F, ∀ g, ι₂ w (rationalGLHom (𝓞 F) F n γ * g) = ι₂ w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        ι₂ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * ι₂ w g) ∧
      IsLeftSubgroupInvariant (projectiveQuotientSubgroup F n) (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) ∧
      Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ))) μQ₁ ∧
      (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) q ∂μQ₁) = (C₂ / (c : ℝ)) * ‖w.1‖ ^ 2 := by
    intro w
    obtain ⟨hc₂, hγ₂, hz₂, hli₂, hint₂, hnorm₂⟩ := hmod₂ w
    have hint₂_μ₁ : Integrable (leftCosetEval (projectiveQuotientSubgroup F n)
        (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ))) μQ₁ :=
      hint₂.of_measure_le_smul ENNReal.coe_ne_top hμ₁_le
    rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hnorm₂
    have hnorm₂_μ₁ :
        (∫ q, leftCosetEval (projectiveQuotientSubgroup F n)
          (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) q ∂μQ₁) = (C₂ / (c : ℝ)) * ‖w.1‖ ^ 2 := by
      apply mul_left_cancel₀ hc.ne'
      rw [hnorm₂]
      field_simp [hc.ne']
    exact ⟨hc₂, hγ₂, hz₂, hli₂, hint₂_μ₁, hnorm₂_μ₁⟩
  intro w₁ w₂
  have hcomm_fn : (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) = fun g ↦ star (ι₂ w₂ g) * ι₁ w₁ g :=
    funext fun g ↦ mul_comm _ _
  rw [hcomm_fn]
  exact peterssonPairing_eq_zero_of_isEmpty_equiv hω hπ₁_unit hπ₂_unit hirr₁ hirr₂ μQ₁ hrinv₁
    W₁ ι₁ C₁ hC₁ hdense₁ hinv₁ heq₁ hmod₁
    W₂ ι₂ (C₂ / (c : ℝ)) (div_pos hC₂ hc) hdense₂ hinv₂ heq₂ hmod₂' hemp w₁ w₂

end PeterssonModel

end PeterssonOrthogonality

/-! ### 3. Rank-Cast Group Isomorphisms, Central Character Rigidity, and Satake Transport -/

section RankCastTransport

private lemma ofMonoidHom_comp_refl {G H : Type*} [Monoid G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (π : ContRepresentation ℂ G H) :
    ContRepresentation.ofMonoidHom (π.toMonoidHom.comp (MulEquiv.refl G).toMonoidHom) = π := by
  cases π
  rfl

/-- Canonical multiplicative group isomorphism $\mathrm{GL}_m(R) \simeq_* \mathrm{GL}_{m'}(R)$
along an equality of ranks $m = m'$. -/
abbrev rankCastMulEquiv {R : Type*} [CommRing R] {m m' : ℕ} (h : m = m') :
    GL (Fin m) R ≃* GL (Fin m') R :=
  h ▸ MulEquiv.refl (GL (Fin m) R)

/-- Reflexivity identity for `rankCastMulEquiv`. -/
theorem rankCastMulEquiv_rfl {R : Type*} [CommRing R] (m : ℕ) :
    rankCastMulEquiv (rfl : m = m) = MulEquiv.refl (GL (Fin m) R) :=
  rfl

section CastFamily

variable {R : Type*} [CommRing R]
  (castEquiv : ∀ {a b : ℕ}, a = b → GL (Fin a) R ≃* GL (Fin b) R)

/-- Pullback of a continuous representation of $\mathrm{GL}_{m'}(R)$ to $\mathrm{GL}_m(R)$ along a
group isomorphism `castEquiv hn`. -/
abbrev castContRep {m m' : ℕ} {H : Type*}
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (hn : m = m') (π : ContRepresentation ℂ (GL (Fin m') R) H) :
    ContRepresentation ℂ (GL (Fin m) R) H :=
  ContRepresentation.ofMonoidHom (π.toMonoidHom.comp (castEquiv hn).toMonoidHom)

section BinaryCast

variable {n₁ n₂ : ℕ} {H₁ H₂ : Type*}
  [AddCommGroup H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁] [Module ℂ H₁]
  [AddCommGroup H₂] [TopologicalSpace H₂] [IsTopologicalAddGroup H₂] [Module ℂ H₂]

/-- Heterogeneous intertwining relation between continuous representations of $\mathrm{GL}_{n_1}(R)$
and $\mathrm{GL}_{n_2}(R)$ via a rank-cast group isomorphism family `castEquiv`. -/
@[expose]
def CastIntertwined
    (π₁ : ContRepresentation ℂ (GL (Fin n₁) R) H₁)
    (π₂ : ContRepresentation ℂ (GL (Fin n₂) R) H₂) : Prop :=
  ∃ hn : n₁ = n₂,
    Nonempty (π₁.Equiv (ContRepresentation.ofMonoidHom
      (π₂.toMonoidHom.comp (castEquiv hn).toMonoidHom)))

/-- Logical unfolding of `CastIntertwined`. -/
@[grind =]
theorem castIntertwined_iff
    {π₁ : ContRepresentation ℂ (GL (Fin n₁) R) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n₂) R) H₂} :
    CastIntertwined castEquiv π₁ π₂ ↔
      ∃ hn : n₁ = n₂,
        Nonempty (π₁.Equiv (ContRepresentation.ofMonoidHom
          (π₂.toMonoidHom.comp (castEquiv hn).toMonoidHom))) :=
  Iff.rfl

end BinaryCast

variable (hcast_rfl : ∀ m : ℕ, castEquiv (rfl : m = m) = MulEquiv.refl (GL (Fin m) R))

include hcast_rfl in
/-- Reflexivity of `CastIntertwined` whenever `castEquiv rfl = MulEquiv.refl`. -/
theorem castIntertwined_refl {n : ℕ} {H : Type*}
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) R) H) :
    CastIntertwined castEquiv π π := by
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [hcast_rfl n, ofMonoidHom_comp_refl]
  exact ⟨ContRepresentation.Equiv.refl π⟩

include hcast_rfl in
/-- Symmetry of `CastIntertwined` whenever `castEquiv rfl = MulEquiv.refl`. -/
theorem castIntertwined_symm {n₁ n₂ : ℕ} {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [TopologicalSpace H₂] [IsTopologicalAddGroup H₂] [Module ℂ H₂]
    {π₁ : ContRepresentation ℂ (GL (Fin n₁) R) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n₂) R) H₂}
    (h : CastIntertwined castEquiv π₁ π₂) :
    CastIntertwined castEquiv π₂ π₁ := by
  rcases h with ⟨hn, ⟨φ⟩⟩
  subst hn
  dsimp only at φ
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl] at φ
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl]
  exact ⟨φ.symm⟩

include hcast_rfl in
/-- Transitivity of `CastIntertwined` whenever `castEquiv rfl = MulEquiv.refl`. -/
theorem castIntertwined_trans {n₁ n₂ n₃ : ℕ} {H₁ H₂ H₃ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [TopologicalSpace H₂] [IsTopologicalAddGroup H₂] [Module ℂ H₂]
    [AddCommGroup H₃] [TopologicalSpace H₃] [IsTopologicalAddGroup H₃] [Module ℂ H₃]
    {π₁ : ContRepresentation ℂ (GL (Fin n₁) R) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n₂) R) H₂}
    {π₃ : ContRepresentation ℂ (GL (Fin n₃) R) H₃}
    (h₁₂ : CastIntertwined castEquiv π₁ π₂)
    (h₂₃ : CastIntertwined castEquiv π₂ π₃) :
    CastIntertwined castEquiv π₁ π₃ := by
  rcases h₁₂ with ⟨hn₁₂, ⟨φ₁₂⟩⟩
  rcases h₂₃ with ⟨hn₂₃, ⟨φ₂₃⟩⟩
  subst hn₁₂
  subst hn₂₃
  dsimp only at φ₁₂ φ₂₃
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl] at φ₁₂ φ₂₃
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl]
  exact ⟨φ₁₂.trans φ₂₃⟩

include hcast_rfl in
/-- Indexed family `Equivalence` for `CastIntertwined` across a heterogeneous representation family
`(idx : ι) ↦ (n idx, H idx, π idx)`. -/
theorem equivalence_castIntertwined {ι : Type*}
    (n : ι → ℕ) (H : ι → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalAddGroup (H i)] [∀ i, Module ℂ (H i)]
    (π : ∀ i, ContRepresentation ℂ (GL (Fin (n i)) R) (H i)) :
    Equivalence (fun i j : ι ↦ CastIntertwined castEquiv (π i) (π j)) :=
  ⟨fun i ↦ castIntertwined_refl castEquiv hcast_rfl (π i),
    fun h ↦ castIntertwined_symm castEquiv hcast_rfl h,
    fun h₁ h₂ ↦ castIntertwined_trans castEquiv hcast_rfl h₁ h₂⟩

end CastFamily

/-- **Central Hecke Character Rigidity under Rank-Cast Intertwining**: if `π₁` (on a nontrivial
normed `ℂ`-space `H₁`) acts centrally via `ω₁` and `π₂` acts centrally via `ω₂`, then any
intertwining equivalence `CastIntertwined castEquiv π₁ π₂` forces `ω₁ = ω₂`. -/
theorem heckeCharacter_eq_of_castEquiv {F : Type*} [Field F] [NumberField F]
    (castEquiv : ∀ {a b : ℕ}, a = b →
      GL (Fin a) (AdeleRing (𝓞 F) F) ≃* GL (Fin b) (AdeleRing (𝓞 F) F))
    (hcast_rfl : ∀ m : ℕ,
      castEquiv (rfl : m = m) = MulEquiv.refl (GL (Fin m) (AdeleRing (𝓞 F) F)))
    {n₁ n₂ : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {ω₁ ω₂ : HeckeCharacter F}
    {π₁ : ContRepresentation ℂ (GL (Fin n₁) (AdeleRing (𝓞 F) F)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n₂) (AdeleRing (𝓞 F) F)) H₂}
    (hz₁ : ∀ (z : IdeleGroup (𝓞 F) F) (x : H₁),
      π₁ (Matrix.GeneralLinearGroup.scalar (Fin n₁) z) x = (ω₁ (QuotientGroup.mk z) : ℂ) • x)
    (hz₂ : ∀ (z : IdeleGroup (𝓞 F) F) (y : H₂),
      π₂ (Matrix.GeneralLinearGroup.scalar (Fin n₂) z) y = (ω₂ (QuotientGroup.mk z) : ℂ) • y)
    (heqv : CastIntertwined castEquiv π₁ π₂) :
    ω₁ = ω₂ := by
  rcases heqv with ⟨hn, ⟨φ⟩⟩
  subst hn
  dsimp only at φ
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl] at φ
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₁)
  have hφx₀ : φ x₀ ≠ 0 := fun h0 ↦ hx₀ (EquivLike.injective φ (h0.trans (map_zero φ).symm))
  ext q
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 : φ (π₁ (Matrix.GeneralLinearGroup.scalar (Fin n₁) z) x₀) =
      (ω₁ (QuotientGroup.mk z) : ℂ) • φ x₀ := by
    rw [hz₁ z x₀, map_smul]
  have h2 : φ (π₁ (Matrix.GeneralLinearGroup.scalar (Fin n₁) z) x₀) =
      (ω₂ (QuotientGroup.mk z) : ℂ) • φ x₀ := by
    have hint := φ.toContIntertwiningMap.isIntertwining
      (Matrix.GeneralLinearGroup.scalar (Fin n₁) z) x₀
    change φ (π₁ (Matrix.GeneralLinearGroup.scalar (Fin n₁) z) x₀) =
      π₂ (Matrix.GeneralLinearGroup.scalar (Fin n₁) z) (φ x₀) at hint
    rw [hint, hz₂ z (φ x₀)]
  have hsub : ((ω₁ (QuotientGroup.mk z) : ℂ) - (ω₂ (QuotientGroup.mk z) : ℂ)) • φ x₀ = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφx₀)

/-- **Transport of `HasUnramifiedSatakeParameter` along Rank-Cast Intertwining**: if `π₁` has
unramified Satake parameter `α` at `v` and `CastIntertwined castEquiv π₁ π₂`, then `π₂` has
unramified Satake parameter `α ∘ Fin.cast hn.symm` at `v`. -/
theorem hasUnramifiedSatakeParameter_of_castEquiv {F : Type*} [Field F] [NumberField F]
    (castEquiv : ∀ {a b : ℕ}, a = b →
      GL (Fin a) (AdeleRing (𝓞 F) F) ≃* GL (Fin b) (AdeleRing (𝓞 F) F))
    (hcast_rfl : ∀ m : ℕ,
      castEquiv (rfl : m = m) = MulEquiv.refl (GL (Fin m) (AdeleRing (𝓞 F) F)))
    {n₁ n₂ : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ (GL (Fin n₁) (AdeleRing (𝓞 F) F)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n₂) (AdeleRing (𝓞 F) F)) H₂}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n₁ → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π₁ v α)
    (hn : n₁ = n₂)
    (heqv : Nonempty (π₁.Equiv (ContRepresentation.ofMonoidHom
      (π₂.toMonoidHom.comp (castEquiv hn).toMonoidHom)))) :
    HasUnramifiedSatakeParameter π₂ v (fun k : Fin n₂ ↦ α (Fin.cast hn.symm k)) := by
  subst hn
  rcases heqv with ⟨φ⟩
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl] at φ
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π₁ v α).mp hα
  have hinv₂ : ∀ k ∈ localHyperspecialSubgroup F n₁ v,
      π₂ (glOfAdicCompletion F n₁ v k) (φ x₀) = φ x₀ := by
    intro k hk
    have hint := φ.toContIntertwiningMap.isIntertwining (glOfAdicCompletion F n₁ v k) x₀
    change φ (π₁ (glOfAdicCompletion F n₁ v k) x₀) =
      π₂ (glOfAdicCompletion F n₁ v k) (φ x₀) at hint
    rw [← hint, hinv k hk]
  have hφx₀ : φ x₀ ≠ 0 := fun h0 ↦ hx₀ (EquivLike.injective φ (h0.trans (map_zero φ).symm))
  rw [hasUnramifiedSatakeParameter_iff]
  refine ⟨φ x₀, hinv₂, hφx₀, fun ϖ hϖ k ↦ ?_⟩
  obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
  refine ⟨hfin, ?_⟩
  have hterm : ∀ q : localHyperspecialSubgroup F n₁ v ⧸
      sphericalDoubleCosetStab F n₁ v ϖ (k.1 + 1),
      sphericalCosetTerm π₂ (glOfAdicCompletion F n₁ v) (φ x₀) hinv₂ ϖ (k.1 + 1) q =
        φ (sphericalCosetTerm π₁ (glOfAdicCompletion F n₁ v) x₀ hinv ϖ (k.1 + 1) q) := by
    intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk]
    have hint := φ.toContIntertwiningMap.isIntertwining
      (glOfAdicCompletion F n₁ v (u.1 * fundamentalCoweightDiag (n := n₁) ϖ (k.1 + 1))) x₀
    exact hint.symm
  have hmap_sum :
      (@Finset.univ (localHyperspecialSubgroup F n₁ v ⧸
          sphericalDoubleCosetStab F n₁ v ϖ (k.1 + 1))
        (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π₂ (glOfAdicCompletion F n₁ v) (φ x₀) hinv₂ ϖ (k.1 + 1)) =
      φ ((@Finset.univ (localHyperspecialSubgroup F n₁ v ⧸
          sphericalDoubleCosetStab F n₁ v ϖ (k.1 + 1))
        (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π₁ (glOfAdicCompletion F n₁ v) x₀ hinv ϖ (k.1 + 1))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hterm q
  rw [hmap_sum, hsum, map_smul]
  rfl

end RankCastTransport

/-! ### 4. Unconditional Rank-One Hilbert-Space Classification -/

section RankOneClassification

variable {F : Type*} [Field F] [NumberField F]

/-- Canonical $1$-dimensional continuous representation of $\mathrm{GL}_1(\mathbb{A}_F)$ on
$\mathbb{C}$ attached to a Hecke character $\chi : \mathrm{HeckeCharacter}\,F$. -/
@[expose]
def heckeCharContRep (χ : HeckeCharacter F) :
    ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 F) F)) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        ContinuousLinearMap.lsmul ℂ ℂ
          (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ)
      map_one' := ContinuousLinearMap.ext fun z ↦ by
        simp
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun z ↦ by
        change (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det (g * h))) : ℂ) * z =
          (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) *
            ((χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det h)) : ℂ) * z)
        rw [map_mul, QuotientGroup.mk_mul, map_mul, Units.val_mul, mul_assoc] }

/-- Definitional unfolding of `heckeCharContRep`. -/
theorem heckeCharContRep_def (χ : HeckeCharacter F) :
    heckeCharContRep χ =
      ContRepresentation.ofMonoidHom
        { toFun := fun g ↦
            ContinuousLinearMap.lsmul ℂ ℂ
              (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ)
          map_one' := ContinuousLinearMap.ext fun z ↦ by simp
          map_mul' := fun g h ↦ ContinuousLinearMap.ext fun z ↦ by
            change (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det (g * h))) : ℂ) * z =
              (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) *
                ((χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det h)) : ℂ) * z)
            rw [map_mul, QuotientGroup.mk_mul, map_mul, Units.val_mul, mul_assoc] } :=
  rfl

@[simp, grind =]
theorem heckeCharContRep_apply (χ : HeckeCharacter F)
    (g : GL (Fin 1) (AdeleRing (𝓞 F) F)) (z : ℂ) :
    heckeCharContRep χ g z =
      (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * z :=
  rfl

private lemma gl1_eq_scalar_det {R : Type*} [CommRing R] (g : GL (Fin 1) R) :
    g = Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  change g.val 0 0 = (Matrix.diagonal fun _ : Fin 1 ↦ (Matrix.GeneralLinearGroup.det g : R)) 0 0
  rw [Matrix.diagonal_apply_eq]
  exact (Matrix.det_fin_one g.val).symm

/-- **Unconditional Hilbert Classification of Rank-One Automorphic Representations**: every
topologically irreducible representation `π` of $\mathrm{GL}_1(\mathbb{A}_F)$ on an arbitrary
complex Hilbert space `H` whose scalar center acts via `ω : HeckeCharacter F` is continuously
intertwined with `heckeCharContRep ω`. -/
theorem nonempty_heckeCharContRep_equiv_of_rank_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ω : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 F) F)) H}
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    (hz : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin 1) z) x = (ω (QuotientGroup.mk z) : ℂ) • x) :
    Nonempty ((heckeCharContRep ω).Equiv π) := by
  obtain ⟨v₀, hv₀⟩ := @exists_ne H hirr.nontrivial 0
  have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e₀ : H := ((‖v₀‖ : ℂ)⁻¹) • v₀
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  have hπ_all : ∀ (g : GL (Fin 1) (AdeleRing (𝓞 F) F)) (x : H),
      π g x = (ω (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) • x := by
    intro g x
    conv_lhs => rw [gl1_eq_scalar_det g]
    exact hz (Matrix.GeneralLinearGroup.det g) x
  let L_iso : ℂ →ₗᵢ[ℂ] H :=
    { toLinearMap := LinearMap.toSpanSingleton ℂ H e₀
      norm_map' := fun c ↦ by
        change ‖c • e₀‖ = ‖c‖
        rw [norm_smul, he₀_norm, mul_one] }
  let W : Submodule ℂ H := LinearMap.range L_iso.toLinearMap
  have hW_set : (W : Set H) = Set.range L_iso := rfl
  have hW_closed : IsClosed (W : Set H) := by
    rw [hW_set]
    exact L_iso.isometry.isUniformInducing.isComplete_range.isClosed
  have hW_inv : ∀ g : GL (Fin 1) (AdeleRing (𝓞 F) F), ∀ x ∈ W, π g x ∈ W := by
    intro g x hx
    rw [hπ_all g x]
    exact W.smul_mem _ hx
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hmem : e₀ ∈ W := ⟨1, one_smul ℂ e₀⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact he₀_ne hmem
  have hW_top : W = ⊤ := (hirr.eq_bot_or_eq_top W hW_closed hW_inv).resolve_left hW_ne_bot
  have hsurj : Function.Surjective L_iso := by
    intro y
    have hy : y ∈ W := hW_top ▸ Submodule.mem_top
    exact hy
  let e : ℂ ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective L_iso hsurj
  refine ⟨ContRepresentation.Equiv.mk e.toContinuousLinearEquiv fun g ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro c
  change (heckeCharContRep ω g c) • e₀ = π g (c • e₀)
  rw [heckeCharContRep_apply, hπ_all g (c • e₀), smul_smul]
  dsimp only [e₀]
  rw [smul_smul, smul_smul, mul_assoc]

end RankOneClassification

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg

end PaperLib
