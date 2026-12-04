module

public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Left Regular Representation, Type I Permanence, and Mautner–Segal Corollaries

This module develops two cleanly separated layers building on
`PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral`:

1. **Direct-integral transfer, left regular representation, and Type I permanence**:
   unitary-equivalence invariance of `ContRepresentation.AdmitsIrreducibleDirectIntegral`,
   topological-isomorphism permanence and concrete commutative witnesses for
   `TopologicalGroup.IsTypeIGroup`, strong continuity, nontriviality, and faithfulness of the
   Haar-measure left regular representation `MeasureTheory.Measure.leftRegular` on $L^2(G, \mu)$,
   and separation and matrix-coefficient disintegration transfers from
   `ContRepresentation.AdmitsIrreducibleDirectIntegral`.
2. **Standard Mautner–Segal corollaries**:
   unitary-equivalence, continuous-homomorphism pullback, and closed-subgroup restriction
   decompositions, separation by irreducible unitary representations, direct-integral decomposition
   of the left regular representation on second-countable locally compact Hausdorff groups,
   the **Gelfand–Raikov theorem**, and the matrix-coefficient integral disintegration formula.

All results in this module are proved under standard Lean axioms.

## Main results

- `ContRepresentation.IsUnitarilyEquiv.admitsIrreducibleDirectIntegral`,
  `ContRepresentation.IsUnitarilyEquiv.admitsIrreducibleDirectIntegral_iff`: unitary-equivalence
  invariance of `AdmitsIrreducibleDirectIntegral`.
- `TopologicalGroup.IsTypeIGroup.of_continuousMulEquiv`, `TopologicalGroup.isTypeIGroup_congr`,
  `TopologicalGroup.isTypeIGroup_circle`,
  `TopologicalGroup.isTypeIGroup_multiplicative_zmod_two`,
  `TopologicalGroup.isTypeIGroup_multiplicative_euclideanSpace`: permanence of Type I groups under
  `ContinuousMulEquiv` and concrete commutative witnesses.
- `MeasureTheory.Measure.isStronglyContinuous_leftRegular`,
  `MeasureTheory.Measure.nontrivial_Lp_haar`, `MeasureTheory.Measure.leftRegular_injective`:
  strong continuity, nontriviality of $L^2(G, \mu)$, and faithfulness of the Haar left regular
  representation.
- `ContRepresentation.AdmitsIrreducibleDirectIntegral.exists_isIrreducibleUnitary_ne_of_ne`,
  `ContRepresentation.AdmitsIrreducibleDirectIntegral.exists_matrixCoeff_integral`: separation and
  matrix-coefficient disintegration from an irreducible direct integral.
- `ContRepresentation.admitsIrreducibleDirectIntegral_of_isUnitarilyEquiv`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_comp_continuousMonoidHom`,
  `ContRepresentation.admitsIrreducibleDirectIntegral_restrict_isClosed`,
  `ContRepresentation.exists_isIrreducibleUnitary_ne_of_ne`,
  `ContRepresentation.exists_isIrreducibleUnitary_ne_id_of_ne_id`,
  `TopologicalGroup.admitsIrreducibleDirectIntegral_leftRegular`,
  `TopologicalGroup.exists_isIrreducibleUnitary_ne_of_ne`,
  `TopologicalGroup.exists_isIrreducibleUnitary_ne_id_of_ne_one`,
  `ContRepresentation.exists_irreducible_directIntegral_matrixCoeff`: standard consequences of
  Mautner–Segal, including the Gelfand–Raikov theorem.

## References

- F. I. Mautner, *Unitary Representations of Locally Compact Groups I*, Ann. of Math. 51 (1950),
  1–25, DOI:10.2307/1969494.
- I. E. Segal, *An Extension of Plancherel's Formula to Separable Unimodular Groups*, Ann. of Math.
  52 (1950), 272–292, DOI:10.2307/1969470.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  DOI:10.1201/b19172.
- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, DOI:10.1007/978-1-4612-6188-9.

## Tags

direct integral, Mautner-Segal theorem, Gelfand-Raikov theorem, left regular representation,
Type I topological group
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

universe u v

/-!
## Section 1: Direct-Integral Transfer, Left Regular Representation, and Type I Permanence
-/

namespace ContRepresentation

namespace IsUnitarilyEquiv

/-- Unitary equivalence transfers irreducible direct-integral decompositions (under standard Lean
axioms). -/
theorem admitsIrreducibleDirectIntegral
    {G : Type u} [Group G] [TopologicalSpace G]
    {V₁ V₂ : Type v} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (heq : π₁.IsUnitarilyEquiv π₂) (h₁ : π₁.AdmitsIrreducibleDirectIntegral) :
    π₂.AdmitsIrreducibleDirectIntegral := by
  obtain ⟨W, hW⟩ := heq
  obtain ⟨X, _, _, ν, _, H, _, _, _, e, he, ρ, hbd, hscu, hirr, U, hU⟩ := h₁
  refine ⟨X, inferInstance, inferInstance, ν, inferInstance, H, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, e, he, ρ, hbd, hscu, hirr, W.symm.trans U,
    fun g v ↦ ?_⟩
  have hinter : W.symm (π₂ g v) = π₁ g (W.symm v) :=
    W.injective (by rw [W.apply_symm_apply, hW, W.apply_symm_apply])
  simp only [LinearIsometryEquiv.trans_apply, hinter, hU]

/-- Unitary equivalence preserves the existence of an irreducible direct-integral decomposition
(under standard Lean axioms). -/
theorem admitsIrreducibleDirectIntegral_iff
    {G : Type u} [Group G] [TopologicalSpace G]
    {V₁ V₂ : Type v} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (heq : π₁.IsUnitarilyEquiv π₂) :
    π₁.AdmitsIrreducibleDirectIntegral ↔ π₂.AdmitsIrreducibleDirectIntegral :=
  ⟨heq.admitsIrreducibleDirectIntegral, heq.symm.admitsIrreducibleDirectIntegral⟩

end IsUnitarilyEquiv

namespace AdmitsIrreducibleDirectIntegral

/-- **Separation transfer**: if a continuous representation $\pi$ admits an irreducible
direct-integral decomposition and $\pi(g_1) \neq \pi(g_2)$, then some strongly continuous
irreducible unitary fiber representation $\rho$ separates $g_1$ and $g_2$. -/
theorem exists_isIrreducibleUnitary_ne_of_ne
    {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hadm : π.AdmitsIrreducibleDirectIntegral)
    {g₁ g₂ : G} (hne : π g₁ ≠ π g₂) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : ContRepresentation ℂ G H),
      ρ.IsIrreducibleUnitary ∧ ρ.IsStronglyContinuous ∧ ρ g₁ ≠ ρ g₂ := by
  obtain ⟨X, _, _, ν, _, H, _, _, _, e, he, ρ, hbd, hscu, hirr, U, hU⟩ := hadm
  have hv : ∃ v : V, π g₁ v ≠ π g₂ v := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hv
  have hdec_ne :
      decomposableOp he ν (fun x ↦ ρ x g₁) (hbd g₁) (U v) ≠
        decomposableOp he ν (fun x ↦ ρ x g₂) (hbd g₂) (U v) := by
    rw [← hU g₁ v, ← hU g₂ v]
    exact U.injective.ne hv
  obtain ⟨s, hs⟩ := Quotient.exists_rep (U v)
  have hnot_ae : ¬ (∀ᵐ x ∂ν, ρ x g₁ (s.1 x) = ρ x g₂ (s.1 x)) := by
    intro hae
    apply hdec_ne
    rw [← hs]
    change decomposableOp he ν (fun x ↦ ρ x g₁) (hbd g₁) (DirectIntegralL2.mk he ν s.1 s.2) =
      decomposableOp he ν (fun x ↦ ρ x g₂) (hbd g₂) (DirectIntegralL2.mk he ν s.1 s.2)
    rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    exact hae
  have hex : ∃ x : X, (ρ x).IsIrreducibleUnitary ∧ ρ x g₁ ≠ ρ x g₂ := by
    by_contra hall
    push Not at hall
    exact hnot_ae (hirr.mono fun x hx ↦ by rw [hall x hx])
  obtain ⟨x, hx_irr, hx_ne⟩ := hex
  exact ⟨H x, inferInstance, inferInstance, inferInstance, ρ x, hx_irr, (hscu x).1, hx_ne⟩

/-- **Matrix-coefficient disintegration**: if $\pi$ admits an irreducible direct-integral
decomposition, then there exists a family of strongly continuous unitary representations
$(\rho_x)_{x \in X}$ over a standard Borel $s$-finite space $(X, \nu)$ that are $\nu$-a.e.
irreducible, together with section representatives $v \mapsto s_v$, such that every matrix
coefficient satisfies
$\langle \pi(g)v, w \rangle = \int_X \langle \rho_x(g) s_v(x), s_w(x) \rangle\,d\nu(x)$
with integrable integrand. -/
theorem exists_matrixCoeff_integral
    {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hadm : π.AdmitsIrreducibleDirectIntegral) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X)
      (_ : SFinite ν) (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
      (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
      (ρ : ∀ x : X, ContRepresentation ℂ G (H x)) (s : V → ∀ x : X, H x),
      (∀ x, (ρ x).IsStronglyContinuous ∧ (ρ x).IsUnitary) ∧
        (∀ᵐ x ∂ν, (ρ x).IsIrreducibleUnitary) ∧
        ∀ (v w : V) (g : G),
          Integrable (fun x ↦ ⟪ρ x g (s v x), s w x⟫_ℂ) ν ∧
            ⟪π g v, w⟫_ℂ = ∫ x, ⟪ρ x g (s v x), s w x⟫_ℂ ∂ν := by
  obtain ⟨X, _, _, ν, _, H, _, _, _, e, he, ρ, hbd, hscu, hirr, U, hU⟩ := hadm
  refine ⟨X, inferInstance, inferInstance, ν, inferInstance, H, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, ρ, fun v ↦ (Quotient.out (U v)).1,
    hscu, hirr, fun v w g ↦ ?_⟩
  let sv := Quotient.out (U v)
  let sw := Quotient.out (U w)
  have hsv : DirectIntegralL2.mk he ν sv.1 sv.2 = U v := Quotient.out_eq (U v)
  have hsw : DirectIntegralL2.mk he ν sw.1 sw.2 = U w := Quotient.out_eq (U w)
  refine ⟨he.integrable_inner ((hbd g).isSquareIntegrableSection_apply he sv.2) sw.2, ?_⟩
  calc
    ⟪π g v, w⟫_ℂ = ⟪U (π g v), U w⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v), U w⟫_ℂ := by rw [hU]
    _ = ⟪decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (DirectIntegralL2.mk he ν sv.1 sv.2),
          DirectIntegralL2.mk he ν sw.1 sw.2⟫_ℂ := by rw [hsv, hsw]
    _ = ∫ x, ⟪ρ x g (sv.1 x), sw.1 x⟫_ℂ ∂ν := by rw [decomposableOp_mk, inner_mk_mk]

end AdmitsIrreducibleDirectIntegral

end ContRepresentation

namespace TopologicalGroup

namespace IsTypeIGroup

/-- Permanence of `TopologicalGroup.IsTypeIGroup` under continuous group isomorphisms (under
standard Lean axioms). -/
theorem of_continuousMulEquiv
    {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsTypeIGroup G) (e : H ≃ₜ* G) : IsTypeIGroup H := by
  intro V _ _ _ π hπ hcont
  let π' : ContRepresentation ℂ G V := π.restrict e.symm.toMonoidHom
  have hπ' : π'.IsUnitary := hπ.restrict e.symm.toMonoidHom
  have hcont' : π'.IsStronglyContinuous := fun v ↦ (hcont v).comp e.symm.continuous
  have hrange :
      Set.range (fun g : G ↦ (π' g : V →L[ℂ] V)) =
        Set.range (fun h : H ↦ (π h : V →L[ℂ] V)) :=
    e.symm.surjective.range_comp (fun h : H ↦ (π h : V →L[ℂ] V))
  simpa only [hrange] using hG V π' hπ' hcont'

end IsTypeIGroup

/-- Continuous group isomorphisms preserve `TopologicalGroup.IsTypeIGroup` (under standard Lean
axioms). -/
theorem isTypeIGroup_congr
    {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G) : IsTypeIGroup H ↔ IsTypeIGroup G :=
  ⟨fun hH ↦ hH.of_continuousMulEquiv e.symm, fun hG ↦ hG.of_continuousMulEquiv e⟩

/-- The circle group `Circle` is a Type I topological group (under standard Lean axioms). -/
theorem isTypeIGroup_circle : IsTypeIGroup Circle :=
  isTypeIGroup_of_commGroup Circle

/-- The two-element discrete group `Multiplicative (ZMod 2)` is a Type I topological group
(under standard Lean axioms). -/
theorem isTypeIGroup_multiplicative_zmod_two : IsTypeIGroup (Multiplicative (ZMod 2)) :=
  isTypeIGroup_of_commGroup (Multiplicative (ZMod 2))

/-- For every dimension $d \in \mathbb{N}$, the Euclidean translation group
`Multiplicative (EuclideanSpace ℝ (Fin d))` is a Type I topological group (under standard Lean
axioms). -/
theorem isTypeIGroup_multiplicative_euclideanSpace (d : ℕ) :
    IsTypeIGroup (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  isTypeIGroup_of_commGroup (Multiplicative (EuclideanSpace ℝ (Fin d)))

end TopologicalGroup

namespace MeasureTheory.Measure

/-- For any inner-regular locally finite left-invariant Borel measure $\mu$ on a topological group
$G$ (in particular any inner-regular left Haar measure on a locally compact Hausdorff group, or
any left Haar measure on a second-countable locally compact Hausdorff group), the left regular
representation on $L^2(G, \mu)$ is strongly continuous. -/
theorem isStronglyContinuous_leftRegular
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ] :
    (μ.leftRegular ℂ ℂ 2).IsStronglyContinuous :=
  fun f ↦ μ.continuous_leftRegular_apply (𝕜 := ℂ) (E := ℂ) (p := 2) ENNReal.ofNat_ne_top f

/-- For any left Haar measure $\mu$ on a locally compact Hausdorff Borel group $G$,
the Hilbert space $L^2(G, \mu)$ is nontrivial. -/
theorem nontrivial_Lp_haar
    {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    Nontrivial (Lp ℂ 2 μ) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_lt_top : μ K < ∞ := hK_comp.measure_lt_top
  have hK_pos : 0 < μ K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩)
      (measure_mono interior_subset)
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hK_meas hK_lt_top.ne (1 : ℂ)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hnorm : ‖f‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top] at hnorm
    have hreal_pos : 0 < μ.real K := ENNReal.toReal_pos hK_pos.ne' hK_lt_top.ne
    have hpow_pos : 0 < μ.real K ^ (1 / (2 : ℝ≥0∞).toReal) := Real.rpow_pos_of_pos hreal_pos _
    simp only [norm_one, one_mul] at hnorm
    exact hpow_pos.ne' hnorm
  exact ⟨⟨f, 0, hf_ne⟩⟩

/-- **Faithfulness of the left regular representation on $L^2(G, \mu)$**: for any locally compact
Hausdorff Borel topological group $G$ with left Haar measure $\mu$, the left regular representation
$\lambda : G \to \mathcal{U}(L^2(G, \mu))$ is injective. -/
theorem leftRegular_injective
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    Function.Injective (μ.leftRegular ℂ ℂ 2) := by
  intro g₁ g₂ hEq
  by_contra hne
  let h : G := g₁⁻¹ * g₂
  have hh_ne : h ≠ 1 := by
    intro h1
    exact hne (eq_of_inv_mul_eq_one h1)
  have hinv_ne : h⁻¹ ≠ 1 := inv_ne_one.mpr hh_ne
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h1U₁, hhU₂, hdisj⟩ := t2_separation hinv_ne.symm
  let W : Set G := U₁ ∩ (fun x : G ↦ h⁻¹ * x) ⁻¹' U₂
  have hW_open : IsOpen W :=
    hU₁_open.inter (hU₂_open.preimage (continuous_const.mul continuous_id))
  have h1W : (1 : G) ∈ W := ⟨h1U₁, by simpa using hhU₂⟩
  obtain ⟨K, hK_comp, hK_int, hKW⟩ := exists_compact_subset hW_open h1W
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_lt_top : μ K < ∞ := hK_comp.measure_lt_top
  have hK_pos : 0 < μ K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨1, hK_int⟩) (measure_mono interior_subset)
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hK_meas hK_lt_top.ne (1 : ℂ)
  have hf_eq : μ.leftRegular ℂ ℂ 2 h f = f := by
    have hact : μ.leftRegular ℂ ℂ 2 g₁ (μ.leftRegular ℂ ℂ 2 h f) = μ.leftRegular ℂ ℂ 2 g₁ f := by
      change (μ.leftRegular ℂ ℂ 2 g₁ * μ.leftRegular ℂ ℂ 2 h) f = _
      rw [← map_mul, mul_inv_cancel_left, hEq]
    exact μ.isUnitary_leftRegular.injective g₁ hact
  have hae_trans : (fun x : G ↦ f (h⁻¹ * x)) =ᵐ[μ] f := by
    have h1 := (μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) 2 h f).symm
    rwa [hf_eq] at h1
  have hae_ind : (f : G → ℂ) =ᵐ[μ] K.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  have hae_ind_trans :
      (fun x : G ↦ f (h⁻¹ * x)) =ᵐ[μ] fun x : G ↦ K.indicator (fun _ ↦ (1 : ℂ)) (h⁻¹ * x) :=
    (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.ae_eq_comp hae_ind
  have hae_K :
      (fun x : G ↦ K.indicator (fun _ ↦ (1 : ℂ)) (h⁻¹ * x)) =ᵐ[μ]
        K.indicator (fun _ ↦ (1 : ℂ)) :=
    hae_ind_trans.symm.trans (hae_trans.trans hae_ind)
  have hsub : K ⊆ {x : G | K.indicator (fun _ ↦ (1 : ℂ)) (h⁻¹ * x) ≠
      K.indicator (fun _ ↦ (1 : ℂ)) x} := by
    intro x hx
    have hxW : x ∈ W := hKW hx
    have hnotK : h⁻¹ * x ∉ K := fun hmem ↦
      Set.disjoint_left.mp hdisj (hKW hmem).1 hxW.2
    simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hnotK]
  have hμK0 : μ K = 0 := measure_mono_null hsub (ae_iff.mp hae_K)
  exact hK_pos.ne' hμK0

end MeasureTheory.Measure

/-!
## Section 2: Standard Corollaries of Mautner–Segal
-/

namespace ContRepresentation

/-- Unitary-equivalence transfer of the Mautner–Segal direct-integral decomposition theorem. -/
theorem admitsIrreducibleDirectIntegral_of_isUnitarilyEquiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V₁ V₂ : Type v} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [SeparableSpace V₁] [Nontrivial V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (hπ₁ : π₁.IsUnitary) (hcont₁ : π₁.IsStronglyContinuous)
    (heq : π₁.IsUnitarilyEquiv π₂) :
    π₂.AdmitsIrreducibleDirectIntegral :=
  heq.admitsIrreducibleDirectIntegral (mautner_segal_admitsIrreducibleDirectIntegral hπ₁ hcont₁)

/-- Pullback of a strongly continuous unitary representation along a continuous group homomorphism
from a second-countable locally compact Hausdorff topological group admits an irreducible
direct-integral decomposition. -/
theorem admitsIrreducibleDirectIntegral_comp_continuousMonoidHom
    {G : Type*} [Group G] [TopologicalSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (φ : H →* G) (hφ : Continuous φ) :
    (π.restrict φ).AdmitsIrreducibleDirectIntegral :=
  mautner_segal_admitsIrreducibleDirectIntegral (hπ.restrict φ) (fun v ↦ (hcont v).comp hφ)

/-- Restriction of a strongly continuous unitary representation of a second-countable locally
compact Hausdorff topological group $G$ to any closed subgroup $K \le G$ admits an irreducible
direct-integral decomposition. -/
theorem admitsIrreducibleDirectIntegral_restrict_isClosed
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    (π.restrict K.subtype).AdmitsIrreducibleDirectIntegral := by
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact admitsIrreducibleDirectIntegral_comp_continuousMonoidHom hπ hcont K.subtype
    continuous_subtype_val

/-- **Representation-level irreducible separation**: if a strongly continuous unitary representation
$\pi$ of a second-countable locally compact Hausdorff group $G$ on a separable complete Hilbert
space $V$ satisfies $\pi(g_1) \neq \pi(g_2)$, then some strongly continuous irreducible unitary
representation $\rho$ on a complete Hilbert space separates $g_1$ and $g_2$. -/
theorem exists_isIrreducibleUnitary_ne_of_ne
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {g₁ g₂ : G} (hne : π g₁ ≠ π g₂) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : ContRepresentation ℂ G H),
      ρ.IsIrreducibleUnitary ∧ ρ.IsStronglyContinuous ∧ ρ g₁ ≠ ρ g₂ := by
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hne (Subsingleton.elim _ _)
  exact (mautner_segal_admitsIrreducibleDirectIntegral hπ
    hcont).exists_isIrreducibleUnitary_ne_of_ne hne

/-- Specialization of irreducible separation to $\pi(g) \neq \mathrm{id}_V$. -/
theorem exists_isIrreducibleUnitary_ne_id_of_ne_id
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {g : G} (hne : π g ≠ ContinuousLinearMap.id ℂ V) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : ContRepresentation ℂ G H),
      ρ.IsIrreducibleUnitary ∧ ρ.IsStronglyContinuous ∧ ρ g ≠ ContinuousLinearMap.id ℂ H := by
  have hne1 : π g ≠ π 1 := by
    rwa [map_one]
  obtain ⟨H, _, _, _, ρ, hirr, hsc, hρne⟩ :=
    exists_isIrreducibleUnitary_ne_of_ne hπ hcont hne1
  exact ⟨H, inferInstance, inferInstance, inferInstance, ρ, hirr, hsc, by
    rwa [map_one] at hρne⟩

/-- **Matrix-coefficient integral disintegration corollary of Mautner–Segal**: every strongly
continuous unitary representation $\pi$ of a second-countable locally compact Hausdorff group $G$
on a separable nontrivial complete Hilbert space $V$ admits an integral representation of all
matrix coefficients over $\nu$-a.e. irreducible strongly continuous unitary representations. -/
theorem exists_irreducible_directIntegral_matrixCoeff
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X)
      (_ : SFinite ν) (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
      (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
      (ρ : ∀ x : X, ContRepresentation ℂ G (H x)) (s : V → ∀ x : X, H x),
      (∀ x, (ρ x).IsStronglyContinuous ∧ (ρ x).IsUnitary) ∧
        (∀ᵐ x ∂ν, (ρ x).IsIrreducibleUnitary) ∧
        ∀ (v w : V) (g : G),
          Integrable (fun x ↦ ⟪ρ x g (s v x), s w x⟫_ℂ) ν ∧
            ⟪π g v, w⟫_ℂ = ∫ x, ⟪ρ x g (s v x), s w x⟫_ℂ ∂ν :=
  (mautner_segal_admitsIrreducibleDirectIntegral hπ hcont).exists_matrixCoeff_integral

end ContRepresentation

namespace TopologicalGroup

/-- **Direct-integral decomposition of the left regular representation**: for any second-countable
locally compact Hausdorff Borel topological group $G$ with left Haar measure $\mu$, the left
regular representation on $L^2(G, \mu)$ admits an irreducible direct-integral decomposition. -/
theorem admitsIrreducibleDirectIntegral_leftRegular
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    (μ.leftRegular ℂ ℂ 2).AdmitsIrreducibleDirectIntegral := by
  have : Nontrivial (Lp ℂ 2 μ) := μ.nontrivial_Lp_haar
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 μ) := inferInstance
  exact ContRepresentation.mautner_segal_admitsIrreducibleDirectIntegral
    μ.isUnitary_leftRegular μ.isStronglyContinuous_leftRegular

/-- **The Gelfand–Raikov Theorem for Second-Countable Locally Compact Hausdorff Groups**:
for every second-countable locally compact Hausdorff topological group $G$ and every pair of
distinct elements $g_1 \neq g_2$ in $G$, there exists a strongly continuous irreducible unitary
representation $\rho$ of $G$ on a complete complex Hilbert space $H$ with
$\rho(g_1) \neq \rho(g_2)$. -/
theorem exists_isIrreducibleUnitary_ne_of_ne
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {g₁ g₂ : G} (hne : g₁ ≠ g₂) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : ContRepresentation ℂ G H),
      ρ.IsIrreducibleUnitary ∧ ρ.IsStronglyContinuous ∧ ρ g₁ ≠ ρ g₂ := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hadm : (μ.leftRegular ℂ ℂ 2).AdmitsIrreducibleDirectIntegral :=
    admitsIrreducibleDirectIntegral_leftRegular μ
  exact hadm.exists_isIrreducibleUnitary_ne_of_ne (μ.leftRegular_injective.ne hne)

/-- **Gelfand–Raikov identity separation**: for every non-identity element $g \neq 1$ of a
second-countable locally compact Hausdorff topological group $G$, there exists a strongly
continuous irreducible unitary representation $\rho$ of $G$ on a complete complex Hilbert space $H$
with $\rho(g) \neq \mathrm{id}_H$. -/
theorem exists_isIrreducibleUnitary_ne_id_of_ne_one
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {g : G} (hne : g ≠ 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : ContRepresentation ℂ G H),
      ρ.IsIrreducibleUnitary ∧ ρ.IsStronglyContinuous ∧ ρ g ≠ ContinuousLinearMap.id ℂ H := by
  obtain ⟨H, _, _, _, ρ, hirr, hsc, hρne⟩ := exists_isIrreducibleUnitary_ne_of_ne hne
  exact ⟨H, inferInstance, inferInstance, inferInstance, ρ, hirr, hsc, by
    rwa [map_one] at hρne⟩

end TopologicalGroup
