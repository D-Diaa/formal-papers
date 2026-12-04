module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Unimodular Left–Right Hilbert Algebra Commutation Theorem on $L^2(G, \mu)$

For a second-countable unimodular locally compact Hausdorff Borel group $G$ with left Haar measure
$\mu$, this module establishes the foundational Hilbert-algebra structure on $L^2(G, \mu)$:

- Regularity, inner regularity, right-invariance, and inversion-invariance of $\mu$, together with
  second countability of $L^1(G, \mu)$ and $L^2(G, \mu)$;
- The left regular representation $\lambda$, the right regular representation $\rho$, and the
  antiunitary involution $(J \xi)(x) = \overline{\xi(x^{-1})}$ with $J \lambda(g) J = \rho(g)$;
- The $L^2$-embedding $C_c(G, \mathbb{C}) \hookrightarrow L^2(G, \mu)$ with dense range, the
  left and right convolution operators $L_f = \lambda(f) \in \lambda(G)''$ and
  $R_f = J L_{f^*} J \in \rho(G)''$, and countable $C_c(G, \mathbb{C})$ approximate identities;
- The **Hilbert algebra commutation theorem** $\lambda(G)' = \rho(G)''$ and
  $\rho(G)' = \lambda(G)''$, together with the center involution identity $J z J = z^*$ for all
  $z \in Z(\lambda(G)'')$.

## Main declarations

- `TopologicalGroup.Plancherel.regular_haar`,
  `TopologicalGroup.Plancherel.isMulRightInvariant_of_unimodular`,
  `TopologicalGroup.Plancherel.isInvInvariant_of_unimodular`: regularity and unimodular invariances
  of Haar measure on second-countable locally compact Hausdorff groups.
- `TopologicalGroup.Plancherel.leftRegularRep`, `TopologicalGroup.Plancherel.rightRegularRep`,
  `TopologicalGroup.Plancherel.invConj`, `TopologicalGroup.Plancherel.conjJ`: left/right regular
  representations, antiunitary involution $J$, and operator conjugation $T \mapsto J T J$.
- `TopologicalGroup.Plancherel.ccToL2`, `TopologicalGroup.Plancherel.leftConvOp`,
  `TopologicalGroup.Plancherel.rightConvOp`, `TopologicalGroup.Plancherel.exists_approxIdentity`:
  dense $L^2$ embedding of $C_c(G, \mathbb{C})$, convolution operators, and approximate identities.
- `TopologicalGroup.Plancherel.leftRegularVNA`, `TopologicalGroup.Plancherel.rightRegularVNA`,
  `TopologicalGroup.Plancherel.commutant_leftRegularVNA`,
  `TopologicalGroup.Plancherel.commutant_rightRegularVNA`,
  `TopologicalGroup.Plancherel.conjJ_eq_star_of_mem_center`: the unimodular commutation theorem
  $\mathcal{L}(G)' = \mathcal{R}(G)$ and center star identity $J z J = z^*$.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace TopologicalGroup.Plancherel

universe u

section RegularityAndInvariance

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- On a second-countable locally compact Hausdorff Borel group, every left Haar measure is
regular. -/
theorem regular_haar : μ.Regular := by
  have _ : MetrizableSpace G := TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ

omit [T2Space G] [BorelSpace G] in
/-- On a second-countable locally compact Hausdorff Borel group, every left Haar measure is
$\sigma$-finite. -/
theorem sigmaFinite_haar : SigmaFinite μ := inferInstance

/-- On a second-countable locally compact Hausdorff Borel group, every left Haar measure is
inner regular. -/
theorem innerRegular_haar : μ.InnerRegular := by
  have _ : μ.Regular := regular_haar μ
  infer_instance

/-- On a second-countable locally compact Hausdorff Borel group, every left Haar measure is
inner regular by compacts on finite-measure sets. -/
theorem innerRegularCompactLTTop_haar : μ.InnerRegularCompactLTTop := by
  have _ : μ.Regular := regular_haar μ
  infer_instance

/-- Every left Haar measure on a unimodular second-countable locally compact Hausdorff Borel group
is right-invariant. -/
theorem isMulRightInvariant_of_unimodular (huni : MeasureTheory.IsUnimodularGroup G) :
    μ.IsMulRightInvariant := by
  have _ : μ.InnerRegular := innerRegular_haar μ
  have h := Measure.isMulRightInvariant_withDensity_modularCharacter μ
  have hd : (μ.withDensity fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = μ := by
    have hfun : (fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 :=
      funext fun x ↦ by rw [huni x, ENNReal.coe_one]; rfl
    rw [hfun, withDensity_one]
  rwa [hd] at h

/-- Every left Haar measure on a unimodular second-countable locally compact Hausdorff Borel group
is inversion-invariant. -/
theorem isInvInvariant_of_unimodular (huni : MeasureTheory.IsUnimodularGroup G) :
    μ.IsInvInvariant := by
  have _ : μ.InnerRegular := innerRegular_haar μ
  have h := Measure.inv_eq_withDensity_modularCharacter μ
  have hd : (μ.withDensity fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = μ := by
    have hfun : (fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 :=
      funext fun x ↦ by rw [huni x, ENNReal.coe_one]; rfl
    rw [hfun, withDensity_one]
  exact ⟨by rwa [hd] at h⟩

omit [T2Space G] in
/-- On a second-countable locally compact Hausdorff Borel group with Haar measure $\mu$,
$L^p(G, \mathbb{C}; \mu)$ is second-countable for $1 \le p < \infty$. -/
theorem secondCountableTopology_Lp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    SecondCountableTopology (Lp ℂ p μ) := inferInstance

omit [T2Space G] in
/-- On a second-countable locally compact Hausdorff Borel group with Haar measure $\mu$,
$L^2(G, \mathbb{C}; \mu)$ is separable. -/
theorem separableSpace_L2 : SeparableSpace (Lp ℂ 2 μ) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology (Lp ℂ 2 μ) := secondCountableTopology_Lp μ 2
  infer_instance

end RegularityAndInvariance

section RegularRepsAndInvolution

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- The complex left regular representation $\lambda$ of $G$ on $L^2(G, \mu)$. -/
noncomputable def leftRegularRep : ContRepresentation ℂ G (Lp ℂ 2 μ) :=
  μ.leftRegular ℂ ℂ 2

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The left regular representation on $L^2(G, \mu)$ is unitary. -/
theorem isUnitary_leftRegularRep : (leftRegularRep μ).IsUnitary :=
  μ.isUnitary_leftRegular

/-- The left regular representation on $L^2(G, \mu)$ is strongly continuous. -/
theorem isStronglyContinuous_leftRegularRep : (leftRegularRep μ).IsStronglyContinuous := by
  have _ : μ.InnerRegularCompactLTTop := innerRegularCompactLTTop_haar μ
  intro ξ
  exact μ.continuous_leftRegular_apply (p := 2) ENNReal.ofNat_ne_top ξ

/-- The complex right regular representation $\rho(g) f(x) = f(x g)$ on $L^2(G, \mu)$ for a
right-invariant Haar measure $\mu$. -/
noncomputable def rightRegularRep [μ.IsMulRightInvariant] : ContRepresentation ℂ G (Lp ℂ 2 μ) :=
  .ofMonoidHom
    { toFun := fun g ↦
        (Lp.compMeasurePreservingₗᵢ ℂ (· * g)
          (measurePreserving_mul_right μ g)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun ξ ↦ by
        simp only [one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply, mul_one, ← Function.id_def]
        exact Lp.compMeasurePreserving_id_apply ξ
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun ξ ↦ by
        have hfun : (fun x : G ↦ x * (g * h)) = (fun x : G ↦ x * h) ∘ (fun x : G ↦ x * g) := by
          funext x; simp only [Function.comp_apply, mul_assoc]
        simp only [mul_apply_eq_comp, hfun]
        exact Lp.compMeasurePreserving_comp_apply ξ
          (measurePreserving_mul_right μ h) (measurePreserving_mul_right μ g) }

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- Almost-everywhere formula for the right regular representation on $L^2(G, \mu)$. -/
theorem coeFn_rightRegularRep [μ.IsMulRightInvariant] (g : G) (ξ : Lp ℂ 2 μ) :
    rightRegularRep μ g ξ =ᵐ[μ] fun x ↦ ξ (x * g) :=
  Lp.coeFn_compMeasurePreserving ξ _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- The right regular representation preserves the $L^2$ norm. -/
@[simp]
theorem norm_rightRegularRep [μ.IsMulRightInvariant] (g : G) (ξ : Lp ℂ 2 μ) :
    ‖rightRegularRep μ g ξ‖ = ‖ξ‖ :=
  Lp.norm_compMeasurePreserving ξ _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- The right regular representation on $L^2(G, \mu)$ is unitary. -/
theorem isUnitary_rightRegularRep [μ.IsMulRightInvariant] : (rightRegularRep μ).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  exact norm_rightRegularRep μ

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Left and right regular representations commute: $\lambda(g)\rho(h) = \rho(h)\lambda(g)$. -/
theorem leftRegularRep_comm_rightRegularRep [μ.IsMulRightInvariant] (g h : G) :
    leftRegularRep μ g * rightRegularRep μ h = rightRegularRep μ h * leftRegularRep μ g := by
  ext1 ξ
  refine Lp.ext ?_
  have h1 : leftRegularRep μ g (rightRegularRep μ h ξ) =ᵐ[μ]
      fun x ↦ (rightRegularRep μ h ξ) (g⁻¹ * x) := μ.coeFn_leftRegular 2 g _
  have h2 : (fun x ↦ (rightRegularRep μ h ξ) (g⁻¹ * x)) =ᵐ[μ]
      fun x ↦ ξ ((g⁻¹ * x) * h) :=
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_rightRegularRep μ h ξ)
  have h3 : rightRegularRep μ h (leftRegularRep μ g ξ) =ᵐ[μ]
      fun x ↦ (leftRegularRep μ g ξ) (x * h) := coeFn_rightRegularRep μ h _
  have h4 : (fun x ↦ (leftRegularRep μ g ξ) (x * h)) =ᵐ[μ]
      fun x ↦ ξ (g⁻¹ * (x * h)) :=
    (measurePreserving_mul_right μ h).quasiMeasurePreserving.ae_eq_comp
      (μ.coeFn_leftRegular 2 g ξ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change ((leftRegularRep μ g (rightRegularRep μ h ξ) : Lp ℂ 2 μ) : G → ℂ) x =
    ((rightRegularRep μ h (leftRegularRep μ g ξ) : Lp ℂ 2 μ) : G → ℂ) x
  rw [hx1, hx2, hx3, hx4, mul_assoc]

/-- Complex conjugation on $\mathbb{C}$ as a conjugate-linear continuous map
$\mathbb{C} \to_{SL[\text{conj}]} \mathbb{C}$. -/
noncomputable def conjCLM : ℂ →SL[starRingEnd ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add (starRingEnd ℂ)
  map_smul' c x := by simp only [smul_eq_mul, map_mul]
  cont := Complex.conjCLE.continuous

@[simp]
theorem conjCLM_apply (z : ℂ) : conjCLM z = conj z := rfl

/-- The canonical antiunitary involution $(J \xi)(x) = \overline{\xi(x^{-1})}$ on $L^2(G, \mu)$
for an inversion-invariant Haar measure $\mu$. -/
noncomputable def invConj [μ.IsInvInvariant] :
    Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ :=
  (conjCLM.compLpL (p := 2) (μ := μ)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ Inv.inv (Measure.measurePreserving_inv μ)).toContinuousLinearMap

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- Almost-everywhere formula $(J \xi)(x) = \overline{\xi(x^{-1})}$. -/
theorem coeFn_invConj [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) :
    invConj μ ξ =ᵐ[μ] fun x ↦ conj (ξ x⁻¹) := by
  let ξ' : Lp ℂ 2 μ := Lp.compMeasurePreserving Inv.inv (Measure.measurePreserving_inv μ) ξ
  have h1 : invConj μ ξ =ᵐ[μ] fun x ↦ conj (ξ' x) :=
    ContinuousLinearMap.coeFn_compLpL conjCLM ξ'
  have h2 : ξ' =ᵐ[μ] fun x ↦ ξ x⁻¹ :=
    Lp.coeFn_compMeasurePreserving ξ (Measure.measurePreserving_inv μ)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- $J$ is an involution: $J(J \xi) = \xi$. -/
@[simp]
theorem invConj_invConj [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) :
    invConj μ (invConj μ ξ) = ξ := by
  refine Lp.ext ?_
  have h1 := coeFn_invConj μ (invConj μ ξ)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_invConj μ ξ)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, inv_inv, Complex.conj_conj]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- $J$ is antiunitary: $\langle J \xi, J \eta \rangle = \langle \eta, \xi \rangle$. -/
theorem inner_invConj_invConj [μ.IsInvInvariant] (ξ η : Lp ℂ 2 μ) :
    ⟪invConj μ ξ, invConj μ η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (fun x ↦ ⟪invConj μ ξ x, invConj μ η x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ⟪η x⁻¹, ξ x⁻¹⟫_ℂ := by
    filter_upwards [coeFn_invConj μ ξ, coeFn_invConj μ η] with x hx hy
    rw [hx, hy, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  rw [integral_congr_ae hcongr]
  exact (Measure.measurePreserving_inv μ).integral_comp (Homeomorph.inv G).measurableEmbedding
    (fun x ↦ ⟪η x, ξ x⟫_ℂ)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- $J$ is isometric: $\|J \xi\| = \|\xi\|$. -/
@[simp]
theorem norm_invConj [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) : ‖invConj μ ξ‖ = ‖ξ‖ := by
  have hsq : ‖invConj μ ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (inner_invConj_invConj μ ξ ξ)
    simpa only [inner_self_eq_norm_sq] using h
  nlinarith [norm_nonneg (invConj μ ξ), norm_nonneg ξ]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Intertwining identity $J(\lambda(g)\xi) = \rho(g)(J\xi)$. -/
theorem invConj_leftRegularRep [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (g : G) (ξ : Lp ℂ 2 μ) :
    invConj μ (leftRegularRep μ g ξ) = rightRegularRep μ g (invConj μ ξ) := by
  refine Lp.ext ?_
  have h1 := coeFn_invConj μ (leftRegularRep μ g ξ)
  have hlam : leftRegularRep μ g ξ =ᵐ[μ] fun x ↦ ξ (g⁻¹ * x) :=
    μ.coeFn_leftRegular 2 g ξ
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp hlam
  have h3 := coeFn_rightRegularRep μ g (invConj μ ξ)
  have h4 := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (coeFn_invConj μ ξ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx2 hx4
  rw [hx1, hx2, hx3, hx4, mul_inv_rev]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Intertwining identity $J(\rho(g)\xi) = \lambda(g)(J\xi)$. -/
theorem invConj_rightRegularRep [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (g : G) (ξ : Lp ℂ 2 μ) :
    invConj μ (rightRegularRep μ g ξ) = leftRegularRep μ g (invConj μ ξ) := by
  have h := congrArg (invConj μ) (invConj_leftRegularRep μ g (invConj μ ξ))
  simpa only [invConj_invConj] using h.symm

/-- Conjugation $T \mapsto J T J$ of bounded $\mathbb{C}$-linear operators on $L^2(G, \mu)$. -/
noncomputable def conjJ [μ.IsInvInvariant] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ invConj μ (T (invConj μ ξ))
      map_add' := fun ξ η ↦ by simp only [map_add]
      map_smul' := fun c ξ ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply, RingHomCompTriple.comp_apply] }
    ‖T‖
    (fun ξ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_invConj]
      simpa only [norm_invConj] using T.le_opNorm (invConj μ ξ))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_apply [μ.IsInvInvariant] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (ξ : Lp ℂ 2 μ) :
    conjJ μ T ξ = invConj μ (T (invConj μ ξ)) := rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_conjJ [μ.IsInvInvariant] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    conjJ μ (conjJ μ T) = T := by
  ext1 ξ; simp only [conjJ_apply, invConj_invConj]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_one [μ.IsInvInvariant] :
    conjJ μ (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 := by
  ext1 ξ; simp only [conjJ_apply, one_apply_eq_self, invConj_invConj]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_add [μ.IsInvInvariant] (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    conjJ μ (S + T) = conjJ μ S + conjJ μ T := by
  ext1 ξ; simp only [conjJ_apply, add_apply, map_add]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_smul [μ.IsInvInvariant] (c : ℂ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    conjJ μ (c • T) = conj c • conjJ μ T := by
  ext1 ξ; simp only [conjJ_apply, smul_apply, map_smulₛₗ]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_comp [μ.IsInvInvariant] (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    conjJ μ (S ∘L T) = conjJ μ S ∘L conjJ μ T := by
  ext1 ξ; simp only [conjJ_apply, ContinuousLinearMap.comp_apply, invConj_invConj]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_mul [μ.IsInvInvariant] (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    conjJ μ (S * T) = conjJ μ S * conjJ μ T :=
  conjJ_comp μ S T

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
@[simp]
theorem conjJ_star [μ.IsInvInvariant] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    conjJ μ (star T) = star (conjJ μ T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  have h1 : ⟪conjJ μ (ContinuousLinearMap.adjoint T) ξ, η⟫_ℂ =
      ⟪invConj μ η, (ContinuousLinearMap.adjoint T) (invConj μ ξ)⟫_ℂ := by
    have h := inner_invConj_invConj μ ((ContinuousLinearMap.adjoint T) (invConj μ ξ)) (invConj μ η)
    simpa only [conjJ_apply, invConj_invConj] using h
  have h2 : ⟪T (invConj μ η), invConj μ ξ⟫_ℂ = ⟪ξ, conjJ μ T η⟫_ℂ := by
    have h := inner_invConj_invConj μ (invConj μ ξ) (T (invConj μ η))
    simpa only [conjJ_apply, invConj_invConj] using h.symm
  exact h1.trans ((ContinuousLinearMap.adjoint_inner_right T (invConj μ η) (invConj μ ξ)).trans h2)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem conjJ_leftRegularRep [μ.IsMulRightInvariant] [μ.IsInvInvariant] (g : G) :
    conjJ μ (leftRegularRep μ g) = rightRegularRep μ g := by
  ext1 ξ
  simp only [conjJ_apply, invConj_leftRegularRep, invConj_invConj]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem conjJ_rightRegularRep [μ.IsMulRightInvariant] [μ.IsInvInvariant] (g : G) :
    conjJ μ (rightRegularRep μ g) = leftRegularRep μ g := by
  ext1 ξ
  simp only [conjJ_apply, invConj_rightRegularRep, invConj_invConj]

end RegularRepsAndInvolution

section ConvolutionAndApproximateIdentity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Canonical $\mathbb{C}$-linear embedding $C_c(G, \mathbb{C}) \to L^2(G, \mu)$. -/
noncomputable def ccToL2 : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f :=
    ((f.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) f.hasCompactSupport :
      MemLp (f : G → ℂ) 2 μ)).toLp (f : G → ℂ)
  map_add' f g := by
    refine Lp.ext ?_
    have hmem : ∀ u : C_c(G, ℂ), MemLp (u : G → ℂ) 2 μ := fun u ↦
      u.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) u.hasCompactSupport
    have hf := (hmem f).coeFn_toLp
    have hg := (hmem g).coeFn_toLp
    have hfg := (hmem (f + g)).coeFn_toLp
    have hadd := Lp.coeFn_add ((hmem f).toLp (f : G → ℂ)) ((hmem g).toLp (g : G → ℂ))
    filter_upwards [hfg, hf, hg, hadd] with x hx1 hx2 hx3 hx4
    rw [hx1, hx4, Pi.add_apply, hx2, hx3]; rfl
  map_smul' c f := by
    refine Lp.ext ?_
    have hmem : ∀ u : C_c(G, ℂ), MemLp (u : G → ℂ) 2 μ := fun u ↦
      u.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) u.hasCompactSupport
    have hf := (hmem f).coeFn_toLp
    have hcf := (hmem (c • f)).coeFn_toLp
    have hsmul := Lp.coeFn_smul c ((hmem f).toLp (f : G → ℂ))
    filter_upwards [hcf, hf, hsmul] with x hx1 hx2 hx3
    rw [hx1, RingHom.id_apply, hx3, Pi.smul_apply, hx2]; rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem coeFn_ccToL2 (f : C_c(G, ℂ)) : ccToL2 μ f =ᵐ[μ] f :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) f.hasCompactSupport)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Squared $L^2$ norm of `ccToL2 μ f` equals $\int_G \|f(g)\|^2\,d\mu(g)$. -/
theorem norm_ccToL2_sq (f : C_c(G, ℂ)) :
    ‖ccToL2 μ f‖ ^ 2 = ∫ g : G, ‖f g‖ ^ 2 ∂μ := by
  have hre := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (ccToL2 μ f) (ccToL2 μ f))
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hre
  have hcongr : (fun g ↦ RCLike.re ⟪ccToL2 μ f g, ccToL2 μ f g⟫_ℂ) =ᵐ[μ] fun g ↦ ‖f g‖ ^ 2 := by
    filter_upwards [coeFn_ccToL2 μ f] with g hg
    rw [hg]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (f g)
  rw [hre]
  exact integral_congr_ae hcongr

/-- Density of `ccToL2 μ '' Set.univ` in $L^2(G, \mu)$. -/
theorem denseRange_ccToL2 : DenseRange (ccToL2 μ) := by
  have _ : μ.Regular := regular_haar μ
  rw [Metric.denseRange_iff]
  intro ξ ε hε
  obtain ⟨g, hg_cs, hg_dist, hg_cont, -⟩ :=
    (Lp.memLp ξ).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (show (ENNReal.ofReal (ε / 2)) ≠ 0 by positivity)
  let f : C_c(G, ℂ) := ⟨⟨g, hg_cont⟩, hg_cs⟩
  refine ⟨f, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hsub_ae : ((ξ - ccToL2 μ f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun x ↦ ξ x - g x := by
    filter_upwards [Lp.coeFn_sub ξ (ccToL2 μ f), coeFn_ccToL2 μ f] with x hsub hf
    rw [hsub, Pi.sub_apply, hf]; rfl
  have heq' : eLpNorm ((ξ - ccToL2 μ f : Lp ℂ 2 μ) : G → ℂ) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_congr_ae hsub_ae]
    exact hg_dist
  calc ENNReal.toReal (eLpNorm ((ξ - ccToL2 μ f : Lp ℂ 2 μ) : G → ℂ) 2 μ)
      ≤ ENNReal.toReal (ENNReal.ofReal (ε / 2)) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top heq'
    _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
    _ < ε := half_lt_self hε

omit [T2Space G] [SecondCountableTopology G] in
/-- On a unimodular group, $J$ maps `ccToL2 μ f` to `ccToL2 μ (haarStar f)`. -/
theorem invConj_ccToL2 (huni : MeasureTheory.IsUnimodularGroup G) [μ.IsInvInvariant]
    (f : C_c(G, ℂ)) : invConj μ (ccToL2 μ f) = ccToL2 μ (MeasureTheory.haarStar f) := by
  refine Lp.ext ?_
  have h1 := coeFn_invConj μ (ccToL2 μ f)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp (coeFn_ccToL2 μ f)
  have h3 := coeFn_ccToL2 μ (MeasureTheory.haarStar f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, huni.haarStar_apply]
  rfl

/-- Left convolution operator $L_f = \lambda(f)$ on $L^2(G, \mu)$. -/
noncomputable def leftConvOp (f : C_c(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContRepresentation.integratedOp (isUnitary_leftRegularRep μ)
    (isStronglyContinuous_leftRegularRep μ) μ f

/-- Right convolution operator $R_f = J L_{f^*} J$ on $L^2(G, \mu)$. -/
noncomputable def rightConvOp [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  conjJ μ (leftConvOp μ (MeasureTheory.haarStar f))

theorem leftConvOp_apply (f : C_c(G, ℂ)) (ξ : Lp ℂ 2 μ) :
    leftConvOp μ f ξ = ∫ g, f g • leftRegularRep μ g ξ ∂μ :=
  ContRepresentation.integratedOp_apply _ _ μ f ξ

theorem norm_leftConvOp_le (f : C_c(G, ℂ)) :
    ‖leftConvOp μ f‖ ≤ ∫ g, ‖f g‖ ∂μ :=
  ContRepresentation.norm_integratedOp_le _ _ μ f

theorem leftConvOp_haarConv (f₁ f₂ : C_c(G, ℂ)) :
    leftConvOp μ (MeasureTheory.haarConv μ f₁ f₂) = leftConvOp μ f₁ * leftConvOp μ f₂ :=
  ContRepresentation.integratedOp_convolution _ _ μ f₁ f₂

theorem leftConvOp_haarStar (f : C_c(G, ℂ)) :
    leftConvOp μ (MeasureTheory.haarStar f) = star (leftConvOp μ f) :=
  ContRepresentation.integratedOp_twistedInvolution _ _ μ f

theorem rightConvOp_haarStar [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    rightConvOp μ (MeasureTheory.haarStar f) = star (rightConvOp μ f) := by
  rw [rightConvOp, rightConvOp, MeasureTheory.haarStar_haarStar, ← conjJ_star,
    leftConvOp_haarStar, star_star]

/-- Left convolution operator $L_f$ acts on $C_c(G, \mathbb{C}) \subset L^2(G, \mu)$ by Haar
convolution: $L_f(\iota(h)) = \iota(f \star_\mu h)$. -/
theorem leftConvOp_ccToL2 (f h : C_c(G, ℂ)) :
    leftConvOp μ f (ccToL2 μ h) = ccToL2 μ (MeasureTheory.haarConv μ f h) := by
  have _ : SigmaFinite μ := sigmaFinite_haar μ
  refine ext_inner_left ℂ fun ξ ↦ ?_
  have hint_vec : Integrable (fun g : G ↦ f g • leftRegularRep μ g (ccToL2 μ h)) μ := by
    have hcont : Continuous fun g : G ↦ f g • leftRegularRep μ g (ccToL2 μ h) :=
      f.continuous.smul (isStronglyContinuous_leftRegularRep μ (ccToL2 μ h))
    exact hcont.integrable_of_hasCompactSupport (f.hasCompactSupport.smul_right)
  have hinner_comm : ⟪ξ, ∫ g, f g • leftRegularRep μ g (ccToL2 μ h) ∂μ⟫_ℂ =
      ∫ g, ⟪ξ, f g • leftRegularRep μ g (ccToL2 μ h)⟫_ℂ ∂μ :=
    (ContinuousLinearMap.integral_comp_comm (innerSL ℂ ξ) hint_vec).symm
  rw [leftConvOp_apply, hinner_comm]
  simp only [inner_smul_right]
  have hinner_g (g : G) :
      ⟪ξ, leftRegularRep μ g (ccToL2 μ h)⟫_ℂ = ∫ x, conj (ξ x) * h (g⁻¹ * x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have h1 : leftRegularRep μ g (ccToL2 μ h) =ᵐ[μ] fun x ↦ (ccToL2 μ h) (g⁻¹ * x) :=
      μ.coeFn_leftRegular 2 g (ccToL2 μ h)
    have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_ccToL2 μ h)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  simp_rw [hinner_g, ← integral_const_mul]
  have hξ_conj_aesm : AEStronglyMeasurable (fun x ↦ conj (ξ x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ξ)
  have hprod_int : Integrable (Function.uncurry fun g x : G ↦ f g * (conj (ξ x) * h (g⁻¹ * x)))
      (μ.prod μ) := by
    rw [integrable_prod_iff]
    · constructor
      · refine ae_of_all _ fun g ↦ ?_
        have hξ_mem : MemLp (fun x ↦ conj (ξ x)) 2 μ :=
          (Lp.memLp ξ).mono hξ_conj_aesm (.of_forall fun x ↦ by simp)
        have hh_mem : MemLp (fun x ↦ h (g⁻¹ * x)) 2 μ :=
          (h.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ)
            h.hasCompactSupport).comp_measurePreserving (measurePreserving_mul_left μ g⁻¹)
        exact (hξ_mem.integrable_mul hh_mem).const_mul (f g)
      · have hbound : ∀ g : G,
            ∫ x, ‖f g * (conj (ξ x) * h (g⁻¹ * x))‖ ∂μ ≤
              ‖f g‖ * (‖ξ‖ * ‖ccToL2 μ h‖) := fun g ↦ by
          have h1 : (fun x ↦ ‖f g * (conj (ξ x) * h (g⁻¹ * x))‖) =
              fun x ↦ ‖f g‖ * (‖ξ x‖ * ‖h (g⁻¹ * x)‖) := by
            funext x; simp only [norm_mul, RCLike.norm_conj]
          rw [h1, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hξ_l2 : MemLp (fun x ↦ ‖ξ x‖) 2 μ := (Lp.memLp ξ).norm
          have hh_l2 : MemLp (fun x ↦ ‖h (g⁻¹ * x)‖) 2 μ :=
            ((h.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ)
              h.hasCompactSupport).comp_measurePreserving
                (measurePreserving_mul_left μ g⁻¹)).norm
          have hcs_real := real_inner_le_norm (hξ_l2.toLp (fun x ↦ ‖ξ x‖))
            (hh_l2.toLp (fun x ↦ ‖h (g⁻¹ * x)‖))
          have hlhs : ⟪hξ_l2.toLp (fun x ↦ ‖ξ x‖), hh_l2.toLp (fun x ↦ ‖h (g⁻¹ * x)‖)⟫_ℝ =
              ∫ x, ‖ξ x‖ * ‖h (g⁻¹ * x)‖ ∂μ := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hξ_l2.coeFn_toLp, hh_l2.coeFn_toLp] with x hx1 hx2
            simp only [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
          have hnorm1 : ‖hξ_l2.toLp (fun x ↦ ‖ξ x‖)‖ = ‖ξ‖ := by
            rw [Lp.norm_toLp _ hξ_l2, Lp.norm_def, eLpNorm_norm]
            exact Lp.aestronglyMeasurable ξ
          have hnorm2 : ‖hh_l2.toLp (fun x ↦ ‖h (g⁻¹ * x)‖)‖ = ‖ccToL2 μ h‖ := by
            have hshift : (fun x ↦ ‖h (g⁻¹ * x)‖) =ᵐ[μ]
                fun x ↦ ‖(leftRegularRep μ g (ccToL2 μ h) : G → ℂ) x‖ := by
              have h1' : leftRegularRep μ g (ccToL2 μ h) =ᵐ[μ] fun x ↦ (ccToL2 μ h) (g⁻¹ * x) :=
                μ.coeFn_leftRegular 2 g (ccToL2 μ h)
              have h2' := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
                (coeFn_ccToL2 μ h)
              filter_upwards [h1', h2'] with x hx1 hx2
              simp only [Function.comp_apply] at hx2
              rw [hx1, hx2]
            rw [Lp.norm_toLp _ hh_l2, eLpNorm_congr_ae hshift, eLpNorm_norm, ← Lp.norm_def,
              (isUnitary_leftRegularRep μ).norm_map]
            exact Lp.aestronglyMeasurable _
          rwa [hlhs, hnorm1, hnorm2] at hcs_real
        have hf_int : Integrable (fun g ↦ ‖f g‖ * (‖ξ‖ * ‖ccToL2 μ h‖)) μ :=
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const _
        refine hf_int.mono' ?_ (ae_of_all _ fun g ↦ ?_)
        · exact ((f.continuous.aestronglyMeasurable.comp_fst).mul
            (hξ_conj_aesm.comp_snd.mul
              (h.continuous.comp
                (continuous_fst.inv.mul continuous_snd)).aestronglyMeasurable))
            |>.norm.integral_prod_right'
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact hbound g
    · exact (f.continuous.aestronglyMeasurable.comp_fst).mul
        (hξ_conj_aesm.comp_snd.mul
          (h.continuous.comp (continuous_fst.inv.mul continuous_snd)).aestronglyMeasurable)
  rw [MeasureTheory.integral_integral_swap hprod_int, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ccToL2 μ (MeasureTheory.haarConv μ f h)] with x hx
  rw [hx, RCLike.inner_apply, MeasureTheory.haarConv_apply, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  ring

/-- Right convolution operator $R_f$ acts on $C_c(G, \mathbb{C}) \subset L^2(G, \mu)$ by right
Haar convolution: $R_f(\iota(h)) = \iota(h \star_\mu f)$. -/
theorem rightConvOp_ccToL2 (huni : MeasureTheory.IsUnimodularGroup G) [μ.IsInvInvariant]
    (f h : C_c(G, ℂ)) :
    rightConvOp μ f (ccToL2 μ h) = ccToL2 μ (MeasureTheory.haarConv μ h f) := by
  rw [rightConvOp, conjJ_apply, invConj_ccToL2 μ huni h, leftConvOp_ccToL2,
    invConj_ccToL2 μ huni, MeasureTheory.haarStar_haarConv, MeasureTheory.haarStar_haarStar,
    MeasureTheory.haarStar_haarStar]

omit [T2Space G] in
/-- Existence of a countable $C_c(G, \mathbb{C})$ approximate identity $(u_n)_{n \in \mathbb{N}}$
whose real values are nonnegative with integral $1$ and supports shrinking to $\{1\}$. -/
theorem exists_approxIdentity :
    ∃ u : ℕ → C_c(G, ℂ),
      (∀ n g, 0 ≤ (u n g).re ∧ (u n g).im = 0) ∧
      (∀ n, ∫ g, u n g ∂μ = 1) ∧
      (∀ n, ∫ g, ‖u n g‖ ∂μ = 1) ∧
      (∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (u n : G → ℂ) ⊆ U) := by
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 (1 : G))
  have hstep (n : ℕ) : ∃ f : C_c(G, ℝ), (∀ g, 0 ≤ f g) ∧ tsupport (f : G → ℝ) ⊆ U n ∧
      ∫ g, f g ∂μ = 1 := by
    obtain ⟨f, hf_nn, hf_supp, hf_int⟩ :=
      TauCeti.exists_nonneg_tsupport_subset_integral_eq_one (μ := μ) (hU.mem n)
    exact ⟨f, fun g ↦ hf_nn g, hf_supp, hf_int⟩
  choose r hr_nn hr_supp hr_int using hstep
  let u : ℕ → C_c(G, ℂ) := fun n ↦
    ⟨⟨fun g ↦ (r n g : ℂ), Complex.continuous_ofReal.comp (r n).continuous⟩,
      (r n).hasCompactSupport.comp_left Complex.ofReal_zero⟩
  refine ⟨u, fun n g ↦ ⟨by simpa [u] using hr_nn n g, by simp [u]⟩,
    fun n ↦ by simp [u, integral_complex_ofReal, hr_int n],
    fun n ↦ ?_,
    fun V hV ↦ ?_⟩
  · have hnorm : (fun g ↦ ‖u n g‖) = fun g ↦ r n g := by
      funext g
      simp only [u, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
        Complex.norm_real, Real.norm_of_nonneg (hr_nn n g)]
    rw [hnorm, hr_int n]
  · obtain ⟨N, hN⟩ := hU.mem_iff.mp hV
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hsupp_eq : tsupport (u n : G → ℂ) = tsupport (r n : G → ℝ) := by
      rw [tsupport, tsupport]; congr 1; ext g
      simp [u, Function.mem_support, Complex.ofReal_eq_zero]
    rw [hsupp_eq]
    exact (hr_supp n).trans ((hU.antitone hn).trans hN)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Any approximate identity $(u_n)$ converges strongly to $I$ under any strongly continuous
unitary representation $\pi$: $\pi(u_n) v \to v$. -/
theorem tendsto_integratedOp_approxIdentity
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : ContRepresentation ℂ G K} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {u : ℕ → C_c(G, ℂ)}
    (hu_nn : ∀ n g, 0 ≤ (u n g).re ∧ (u n g).im = 0)
    (hu_int : ∀ n, ∫ g, u n g ∂μ = 1)
    (hu_supp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (u n : G → ℂ) ⊆ U)
    (v : K) :
    Tendsto (fun n ↦ ContRepresentation.integratedOp hπ hcont μ (u n) v) atTop (𝓝 v) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hv_cont : Continuous fun g : G ↦ π g v := hcont v
  have hU : {g : G | ‖π g v - v‖ < ε} ∈ 𝓝 (1 : G) := by
    have hopen : IsOpen {g : G | ‖π g v - v‖ < ε} :=
      isOpen_lt (hv_cont.sub continuous_const).norm continuous_const
    refine hopen.mem_nhds ?_
    simp [hε]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_supp _ hU)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ContRepresentation.integratedOp_apply]
  have hu_eq (g : G) : u n g = ((u n g).re : ℂ) := by
    apply Complex.ext <;> simp [(hu_nn n g).2]
  have hr_int : ∫ g, (u n g).re ∂μ = 1 := by
    have hint_u : Integrable (fun g : G ↦ u n g) μ :=
      (u n).continuous.integrable_of_hasCompactSupport (u n).hasCompactSupport
    have h := congrArg (RCLike.re (K := ℂ)) (hu_int n)
    rw [← integral_re hint_u] at h
    simpa only [RCLike.re_to_complex, Complex.one_re] using h
  have hv_eq : v = ∫ g, u n g • v ∂μ := by
    rw [integral_smul_const, hu_int n, one_smul]
  have hint1 : Integrable (fun g ↦ u n g • π g v) μ :=
    ((u n).continuous.smul hv_cont).integrable_of_hasCompactSupport
      (u n).hasCompactSupport.smul_right
  have hint2 : Integrable (fun g ↦ u n g • v) μ :=
    ((u n).continuous.smul continuous_const).integrable_of_hasCompactSupport
      (u n).hasCompactSupport.smul_right
  have hdiff : (∫ g, u n g • π g v ∂μ) - v = ∫ g, u n g • (π g v - v) ∂μ := by
    calc (∫ g, u n g • π g v ∂μ) - v
        = (∫ g, u n g • π g v ∂μ) - (∫ g, u n g • v ∂μ) := congrArg (_ - ·) hv_eq
      _ = ∫ g, (u n g • π g v - u n g • v) ∂μ := (integral_sub hint1 hint2).symm
      _ = ∫ g, u n g • (π g v - v) ∂μ :=
          integral_congr_ae (.of_forall fun g ↦ (smul_sub _ _ _).symm)
  rw [hdiff]
  have hnorm_le : ‖∫ g, u n g • (π g v - v) ∂μ‖ ≤ ∫ g, ‖u n g • (π g v - v)‖ ∂μ :=
    norm_integral_le_integral_norm _
  have hpt : ∀ g : G, ‖u n g • (π g v - v)‖ ≤ (u n g).re * ‖π g v - v‖ := fun g ↦ by
    rw [norm_smul]
    have hnorm_u : ‖u n g‖ = (u n g).re := by
      conv_lhs => rw [hu_eq g]
      rw [Complex.norm_real, Real.norm_of_nonneg (hu_nn n g).1]
    rw [hnorm_u]
  have hbound : ∫ g, ‖u n g • (π g v - v)‖ ∂μ < ε := by
    have hcomp : IsCompact (tsupport (u n : G → ℂ)) := (u n).hasCompactSupport
    by_cases hne : (tsupport (u n : G → ℂ)).Nonempty
    · obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
        hcomp.exists_isMaxOn hne (hv_cont.sub continuous_const).norm.continuousOn
      have hM_lt : ‖π g₀ v - v‖ < ε := hN n hn hg₀_mem
      have hint_re : Integrable (fun g ↦ (u n g).re) μ :=
        (Complex.continuous_re.comp (u n).continuous).integrable_of_hasCompactSupport
          ((u n).hasCompactSupport.comp_left Complex.zero_re)
      have hle_M : ∫ g, ‖u n g • (π g v - v)‖ ∂μ ≤ ∫ g, (u n g).re * ‖π g₀ v - v‖ ∂μ := by
        refine integral_mono
          ((hint1.sub hint2).norm.congr (.of_forall fun g ↦ by simp [smul_sub]))
          (hint_re.mul_const _) fun g ↦ ?_
        by_cases hg : g ∈ tsupport (u n : G → ℂ)
        · exact (hpt g).trans (mul_le_mul_of_nonneg_left (hg₀_max hg) (hu_nn n g).1)
        · have h0 : u n g = 0 := image_eq_zero_of_notMem_tsupport hg
          simp [h0]
      calc ∫ g, ‖u n g • (π g v - v)‖ ∂μ
          ≤ ∫ g, (u n g).re * ‖π g₀ v - v‖ ∂μ := hle_M
        _ = (∫ g, (u n g).re ∂μ) * ‖π g₀ v - v‖ := integral_mul_const _ _
        _ = ‖π g₀ v - v‖ := by rw [hr_int, one_mul]
        _ < ε := hM_lt
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : ∀ g, u n g = 0 := fun g ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])
      simp [h0, hε]
  exact hnorm_le.trans_lt hbound

/-- Strong convergence $L_{u_n} \xi \to \xi$ for an approximate identity $(u_n)$. -/
theorem tendsto_leftConvOp_approxIdentity
    {u : ℕ → C_c(G, ℂ)}
    (hu_nn : ∀ n g, 0 ≤ (u n g).re ∧ (u n g).im = 0)
    (hu_int : ∀ n, ∫ g, u n g ∂μ = 1)
    (hu_supp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (u n : G → ℂ) ⊆ U)
    (ξ : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ leftConvOp μ (u n) ξ) atTop (𝓝 ξ) :=
  tendsto_integratedOp_approxIdentity μ (isUnitary_leftRegularRep μ)
    (isStronglyContinuous_leftRegularRep μ) hu_nn hu_int hu_supp ξ

/-- Strong convergence $R_{u_n} \xi \to \xi$ for an approximate identity $(u_n)$ on a unimodular
group. -/
theorem tendsto_rightConvOp_approxIdentity
    (huni : MeasureTheory.IsUnimodularGroup G) [μ.IsInvInvariant]
    {u : ℕ → C_c(G, ℂ)}
    (hu_nn : ∀ n g, 0 ≤ (u n g).re ∧ (u n g).im = 0)
    (hu_int : ∀ n, ∫ g, u n g ∂μ = 1)
    (hu_supp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (u n : G → ℂ) ⊆ U)
    (ξ : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ rightConvOp μ (u n) ξ) atTop (𝓝 ξ) := by
  let v : ℕ → C_c(G, ℂ) := fun n ↦ MeasureTheory.haarStar (u n)
  have hv_nn : ∀ n g, 0 ≤ (v n g).re ∧ (v n g).im = 0 := fun n g ↦ by
    simp only [v, huni.haarStar_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      neg_eq_zero]
    exact hu_nn n g⁻¹
  have hv_int : ∀ n, ∫ g, v n g ∂μ = 1 := fun n ↦ by
    have hfun : (fun g ↦ v n g) = fun g ↦ u n g⁻¹ := by
      funext g
      rw [huni.haarStar_apply, Complex.star_def]
      apply Complex.ext <;> simp [(hu_nn n g⁻¹).2]
    rw [hfun,
      (Measure.measurePreserving_inv μ).integral_comp (Homeomorph.inv G).measurableEmbedding
        (fun g ↦ u n g), hu_int n]
  have hv_supp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (v n : G → ℂ) ⊆ U := fun U hU ↦ by
    have hUinv : U⁻¹ ∈ 𝓝 (1 : G) := by
      have h1 : U ∈ 𝓝 (1 : G)⁻¹ := by simpa only [inv_one] using hU
      exact (continuous_inv.tendsto (1 : G)) h1
    filter_upwards [hu_supp U⁻¹ hUinv] with n hn g hg
    have hsupp : tsupport (v n : G → ℂ) = (tsupport (u n : G → ℂ))⁻¹ := by
      have hsupp_eq : Function.support (v n : G → ℂ) =
          Inv.inv ⁻¹' Function.support (u n : G → ℂ) := by
        ext x; simp [v, huni.haarStar_apply, Function.mem_support]
      rw [tsupport, tsupport, hsupp_eq]
      exact ((Homeomorph.inv G).preimage_closure (Function.support (u n : G → ℂ))).symm
    rw [hsupp] at hg
    have : g⁻¹ ∈ U⁻¹ := hn hg
    simpa only [Set.mem_inv, inv_inv] using this
  have hlim := tendsto_leftConvOp_approxIdentity μ hv_nn hv_int hv_supp (invConj μ ξ)
  have hcont : Continuous (invConj μ) := (invConj μ).continuous
  have hcomp := (hcont.tendsto (invConj μ ξ)).comp hlim
  rw [invConj_invConj] at hcomp
  exact hcomp

end ConvolutionAndApproximateIdentity

section CommutationTheorem

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- The left group von Neumann algebra $\mathcal{L}(G) = \lambda(G)''$ on $L^2(G, \mu)$. -/
noncomputable def leftRegularVNA : VonNeumannAlgebra (Lp ℂ 2 μ) :=
  VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))

/-- The right group von Neumann algebra $\mathcal{R}(G) = \rho(G)''$ on $L^2(G, \mu)$. -/
noncomputable def rightRegularVNA [μ.IsMulRightInvariant] : VonNeumannAlgebra (Lp ℂ 2 μ) :=
  VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (rightRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Integrated operators of any strongly continuous unitary representation lie in its generated
von Neumann algebra. -/
theorem integratedOp_mem_adjoin
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : ContRepresentation ℂ G K} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (f : C_c(G, ℂ)) :
    ContRepresentation.integratedOp hπ hcont μ f ∈
      VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : K →L[ℂ] K)) := by
  let S : Set (K →L[ℂ] K) := Set.range fun g : G ↦ (π g : K →L[ℂ] K)
  let M : VonNeumannAlgebra K := VonNeumannAlgebra.adjoin S
  change ContRepresentation.integratedOp hπ hcont μ f ∈ M
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro T hT
  have hT_comm : ∀ g : G, T * π g = π g * T := fun g ↦
    (VonNeumannAlgebra.mem_commutant_iff.mp hT (π g)
      (VonNeumannAlgebra.subset_adjoin (s := S) ⟨g, rfl⟩)).symm
  ext1 v
  simp only [mul_apply_eq_comp, ContRepresentation.integratedOp_apply]
  have hint : Integrable (fun g : G ↦ f g • π g v) μ :=
    (f.continuous.smul (hcont v)).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  rw [← T.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [map_smul]
  have hgv := congrArg (· v) (hT_comm g)
  simp only [mul_apply_eq_comp] at hgv
  rw [hgv]

/-- Every left convolution operator $L_f$ belongs to $\mathcal{L}(G)$. -/
theorem leftConvOp_mem_leftRegularVNA (f : C_c(G, ℂ)) :
    leftConvOp μ f ∈ leftRegularVNA μ :=
  integratedOp_mem_adjoin μ (isUnitary_leftRegularRep μ) (isStronglyContinuous_leftRegularRep μ) f

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Conjugation by $J$ sends $\mathcal{L}(G)$ into $\mathcal{R}(G)$. -/
theorem conjJ_mem_rightRegularVNA [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ leftRegularVNA μ) :
    conjJ μ T ∈ rightRegularVNA μ := by
  rw [← (rightRegularVNA μ).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  have hJS : conjJ μ S ∈ (leftRegularVNA μ).commutant := by
    rw [leftRegularVNA, ← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
      Set.union_eq_left.mpr (isUnitary_leftRegularRep μ).star_range_subset,
      Set.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    have hSrho : rightRegularRep μ g * S = S * rightRegularRep μ g :=
      VonNeumannAlgebra.mem_commutant_iff.mp hS (rightRegularRep μ g)
        (VonNeumannAlgebra.subset_adjoin (s := Set.range fun g : G ↦
          (rightRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⟨g, rfl⟩)
    have h := congrArg (conjJ μ) hSrho
    simpa only [conjJ_mul, conjJ_rightRegularRep] using h
  have h := congrArg (conjJ μ) (VonNeumannAlgebra.mem_commutant_iff.mp hJS T hT)
  simpa only [conjJ_mul, conjJ_conjJ] using h.symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Conjugation by $J$ sends $\mathcal{R}(G)$ into $\mathcal{L}(G)$. -/
theorem conjJ_mem_leftRegularVNA [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ rightRegularVNA μ) :
    conjJ μ T ∈ leftRegularVNA μ := by
  rw [← (leftRegularVNA μ).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  have hJS : conjJ μ S ∈ (rightRegularVNA μ).commutant := by
    rw [rightRegularVNA, ← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
      Set.union_eq_left.mpr (isUnitary_rightRegularRep μ).star_range_subset,
      Set.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    have hSlam : leftRegularRep μ g * S = S * leftRegularRep μ g :=
      VonNeumannAlgebra.mem_commutant_iff.mp hS (leftRegularRep μ g)
        (VonNeumannAlgebra.subset_adjoin (s := Set.range fun g : G ↦
          (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⟨g, rfl⟩)
    have h := congrArg (conjJ μ) hSlam
    simpa only [conjJ_mul, conjJ_leftRegularRep] using h
  have h := congrArg (conjJ μ) (VonNeumannAlgebra.mem_commutant_iff.mp hJS T hT)
  simpa only [conjJ_mul, conjJ_conjJ] using h.symm

/-- Every right convolution operator $R_f$ belongs to $\mathcal{R}(G)$. -/
theorem rightConvOp_mem_rightRegularVNA [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (f : C_c(G, ℂ)) : rightConvOp μ f ∈ rightRegularVNA μ :=
  conjJ_mem_rightRegularVNA μ (leftConvOp_mem_leftRegularVNA μ (MeasureTheory.haarStar f))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- $\mathcal{L}(G) \le \mathcal{R}(G)'$. -/
theorem leftRegularVNA_le_commutant_rightRegularVNA [μ.IsMulRightInvariant] :
    leftRegularVNA μ ≤ (rightRegularVNA μ).commutant := by
  refine VonNeumannAlgebra.adjoin_le_iff.mpr ?_
  rintro _ ⟨g, rfl⟩
  rw [rightRegularVNA, VonNeumannAlgebra.coe_commutant_adjoin,
    Set.union_eq_left.mpr (isUnitary_rightRegularRep μ).star_range_subset,
    Set.mem_centralizer_iff]
  rintro _ ⟨h, rfl⟩
  exact (leftRegularRep_comm_rightRegularRep μ g h).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- $\mathcal{R}(G) \le \mathcal{L}(G)'$. -/
theorem rightRegularVNA_le_commutant_leftRegularVNA [μ.IsMulRightInvariant] :
    rightRegularVNA μ ≤ (leftRegularVNA μ).commutant :=
  VonNeumannAlgebra.le_commutant_comm.mp (leftRegularVNA_le_commutant_rightRegularVNA μ)

/-- Every left convolution operator commutes with every right convolution operator. -/
theorem leftConvOp_comm_rightConvOp [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (f h : C_c(G, ℂ)) :
    leftConvOp μ f * rightConvOp μ h = rightConvOp μ h * leftConvOp μ f :=
  VonNeumannAlgebra.mem_commutant_iff.mp
    (rightRegularVNA_le_commutant_leftRegularVNA μ (rightConvOp_mem_rightRegularVNA μ h))
    (leftConvOp μ f) (leftConvOp_mem_leftRegularVNA μ f)

/-- A vector $\xi \in L^2(G, \mu)$ is left-bounded with operator $T$ if
$T(\iota(h)) = R_h \xi$ for all $h \in C_c(G, \mathbb{C})$. -/
private def IsLeftBounded [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ h : C_c(G, ℂ), T (ccToL2 μ h) = rightConvOp μ h ξ

/-- A vector $\eta \in L^2(G, \mu)$ is right-bounded with operator $S$ if
$S(\iota(h)) = L_h \eta$ for all $h \in C_c(G, \mathbb{C})$. -/
private def IsRightBounded (η : Lp ℂ 2 μ) (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ h : C_c(G, ℂ), S (ccToL2 μ h) = leftConvOp μ h η

private lemma isLeftBounded_star (huni : MeasureTheory.IsUnimodularGroup G) [μ.IsInvInvariant]
    {ξ : Lp ℂ 2 μ} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsLeftBounded μ ξ T) :
    IsLeftBounded μ (invConj μ ξ) (star T) := by
  intro h
  refine ext_inner_left ℂ fun ζ ↦ ?_
  have hdense : ∀ k : C_c(G, ℂ),
      ⟪ccToL2 μ k, (star T) (ccToL2 μ h)⟫_ℂ = ⟪ccToL2 μ k, rightConvOp μ h (invConj μ ξ)⟫_ℂ := by
    intro k
    calc ⟪ccToL2 μ k, (star T) (ccToL2 μ h)⟫_ℂ
        = ⟪T (ccToL2 μ k), ccToL2 μ h⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪rightConvOp μ k ξ, ccToL2 μ h⟫_ℂ := by rw [hT k]
      _ = ⟪ξ, (star (rightConvOp μ k)) (ccToL2 μ h)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪ξ, rightConvOp μ (MeasureTheory.haarStar k) (ccToL2 μ h)⟫_ℂ := by
          rw [← rightConvOp_haarStar]
      _ = ⟪ξ, ccToL2 μ (MeasureTheory.haarConv μ h (MeasureTheory.haarStar k))⟫_ℂ := by
          rw [rightConvOp_ccToL2 μ huni]
      _ = ⟪invConj μ (ccToL2 μ (MeasureTheory.haarConv μ h (MeasureTheory.haarStar k))),
            invConj μ ξ⟫_ℂ :=
          (inner_invConj_invConj μ _ _).symm
      _ = ⟪ccToL2 μ (MeasureTheory.haarConv μ k (MeasureTheory.haarStar h)), invConj μ ξ⟫_ℂ := by
          rw [invConj_ccToL2 μ huni, MeasureTheory.haarStar_haarConv,
            MeasureTheory.haarStar_haarStar]
      _ = ⟪rightConvOp μ (MeasureTheory.haarStar h) (ccToL2 μ k), invConj μ ξ⟫_ℂ := by
          rw [rightConvOp_ccToL2 μ huni]
      _ = ⟪(star (rightConvOp μ h)) (ccToL2 μ k), invConj μ ξ⟫_ℂ := by
          rw [rightConvOp_haarStar]
      _ = ⟪ccToL2 μ k, rightConvOp μ h (invConj μ ξ)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hcont₁ : Continuous fun ζ : Lp ℂ 2 μ ↦ ⟪ζ, (star T) (ccToL2 μ h)⟫_ℂ :=
    continuous_id.inner continuous_const
  have hcont₂ : Continuous fun ζ : Lp ℂ 2 μ ↦ ⟪ζ, rightConvOp μ h (invConj μ ξ)⟫_ℂ :=
    continuous_id.inner continuous_const
  exact congrFun ((denseRange_ccToL2 μ).equalizer hcont₁ hcont₂ (funext hdense)) ζ

private lemma isLeftBounded_toRightBounded (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsInvInvariant] {ξ : Lp ℂ 2 μ} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : IsLeftBounded μ ξ T) :
    IsRightBounded μ (invConj μ ξ) (conjJ μ T) := by
  intro h
  rw [conjJ_apply, invConj_ccToL2 μ huni h, hT (MeasureTheory.haarStar h),
    rightConvOp, conjJ_apply, MeasureTheory.haarStar_haarStar, invConj_invConj]

private lemma isRightBounded_toLeftBounded (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsInvInvariant] {η : Lp ℂ 2 μ} {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hS : IsRightBounded μ η S) :
    IsLeftBounded μ (invConj μ η) (conjJ μ S) := by
  intro h
  rw [conjJ_apply, invConj_ccToL2 μ huni h, hS (MeasureTheory.haarStar h),
    rightConvOp, conjJ_apply, invConj_invConj]

private lemma isRightBounded_star (huni : MeasureTheory.IsUnimodularGroup G) [μ.IsInvInvariant]
    {η : Lp ℂ 2 μ} {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hS : IsRightBounded μ η S) :
    IsRightBounded μ (invConj μ η) (star S) := by
  have h1 := isRightBounded_toLeftBounded μ huni hS
  have h2 := isLeftBounded_star μ huni h1
  have h3 := isLeftBounded_toRightBounded μ huni h2
  simpa only [invConj_invConj, conjJ_star, conjJ_conjJ] using h3

private lemma isLeftBounded_comm_isRightBounded (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {ξ η : Lp ℂ 2 μ} {T S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : IsLeftBounded μ ξ T) (hS : IsRightBounded μ η S) :
    T * S = S * T := by
  have hEqCc : ∀ a b : C_c(G, ℂ),
      ⟪ccToL2 μ b, T (S (ccToL2 μ a))⟫_ℂ = ⟪ccToL2 μ b, S (T (ccToL2 μ a))⟫_ℂ := by
    intro a b
    have h1 : ⟪ccToL2 μ b, T (S (ccToL2 μ a))⟫_ℂ =
        ⟪rightConvOp μ b (invConj μ ξ), leftConvOp μ a η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        isLeftBounded_star μ huni hT b, hS a]
    have h2 : ⟪rightConvOp μ b (invConj μ ξ), leftConvOp μ a η⟫_ℂ =
        ⟪rightConvOp μ (MeasureTheory.haarStar a) (invConj μ η),
          leftConvOp μ (MeasureTheory.haarStar b) ξ⟫_ℂ := by
      rw [← inner_invConj_invConj μ (leftConvOp μ a η) (rightConvOp μ b (invConj μ ξ))]
      congr 1
      · rw [rightConvOp, MeasureTheory.haarStar_haarStar, conjJ_apply, invConj_invConj]
      · rw [rightConvOp, conjJ_apply, invConj_invConj, invConj_invConj]
    have h3 : ⟪rightConvOp μ (MeasureTheory.haarStar a) (invConj μ η),
          leftConvOp μ (MeasureTheory.haarStar b) ξ⟫_ℂ =
        ⟪leftConvOp μ b (invConj μ η), rightConvOp μ a ξ⟫_ℂ := by
      rw [rightConvOp_haarStar, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      have hcomm := congrArg (· ξ) (leftConvOp_comm_rightConvOp μ (MeasureTheory.haarStar b) a)
      simp only [mul_apply_eq_comp] at hcomm
      rw [← hcomm, leftConvOp_haarStar, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h4 : ⟪leftConvOp μ b (invConj μ η), rightConvOp μ a ξ⟫_ℂ =
        ⟪ccToL2 μ b, S (T (ccToL2 μ a))⟫_ℂ := by
      rw [← isRightBounded_star μ huni hS b, ← hT a, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    exact h1.trans (h2.trans (h3.trans h4))
  have hOpCc : ∀ a : C_c(G, ℂ), T (S (ccToL2 μ a)) = S (T (ccToL2 μ a)) := fun a ↦ by
    refine ext_inner_left ℂ fun ζ ↦ ?_
    exact congrFun ((denseRange_ccToL2 μ).equalizer
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext fun b ↦ hEqCc a b)) ζ
  ext1 ζ
  exact congrFun ((denseRange_ccToL2 μ).equalizer
    (T.continuous.comp S.continuous) (S.continuous.comp T.continuous) (funext hOpCc)) ζ

/-- **Unimodular Hilbert Algebra Commutation Theorem**: $\mathcal{R}(G)' = \mathcal{L}(G)$. -/
theorem commutant_rightRegularVNA (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] :
    (rightRegularVNA μ).commutant = leftRegularVNA μ := by
  refine le_antisymm ?_ (leftRegularVNA_le_commutant_rightRegularVNA μ)
  rw [← (leftRegularVNA μ).commutant_commutant]
  intro T hT
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  obtain ⟨u, hu_nn, hu_int, hu_norm, hu_supp⟩ := exists_approxIdentity μ
  have hcomm_n (n : ℕ) :
      T * S * leftConvOp μ (u n) * rightConvOp μ (u n) =
        S * T * leftConvOp μ (u n) * rightConvOp μ (u n) := by
    have hTL : IsLeftBounded μ (T (ccToL2 μ (u n))) (T * leftConvOp μ (u n)) := fun h ↦ by
      simp only [mul_apply_eq_comp, leftConvOp_ccToL2, ← rightConvOp_ccToL2 μ huni]
      exact congrArg (· (ccToL2 μ (u n)))
        (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (rightConvOp_mem_rightRegularVNA μ h)).symm
    have hSR : IsRightBounded μ (S (ccToL2 μ (u n))) (S * rightConvOp μ (u n)) := fun h ↦ by
      simp only [mul_apply_eq_comp, rightConvOp_ccToL2 μ huni, ← leftConvOp_ccToL2]
      exact congrArg (· (ccToL2 μ (u n)))
        (VonNeumannAlgebra.mem_commutant_iff.mp hS _ (leftConvOp_mem_leftRegularVNA μ h)).symm
    have hcomm := isLeftBounded_comm_isRightBounded μ huni hTL hSR
    have hSL : leftConvOp μ (u n) * S = S * leftConvOp μ (u n) :=
      VonNeumannAlgebra.mem_commutant_iff.mp hS _ (leftConvOp_mem_leftRegularVNA μ (u n))
    have hRT : rightConvOp μ (u n) * T = T * rightConvOp μ (u n) :=
      VonNeumannAlgebra.mem_commutant_iff.mp hT _ (rightConvOp_mem_rightRegularVNA μ (u n))
    have hLR := leftConvOp_comm_rightConvOp μ (u n) (u n)
    calc T * S * leftConvOp μ (u n) * rightConvOp μ (u n)
        = T * (S * leftConvOp μ (u n)) * rightConvOp μ (u n) := by simp only [mul_assoc]
      _ = (T * leftConvOp μ (u n)) * (S * rightConvOp μ (u n)) := by
          rw [← hSL]; simp only [mul_assoc]
      _ = (S * rightConvOp μ (u n)) * (T * leftConvOp μ (u n)) := hcomm
      _ = S * (rightConvOp μ (u n) * T) * leftConvOp μ (u n) := by simp only [mul_assoc]
      _ = S * T * (rightConvOp μ (u n) * leftConvOp μ (u n)) := by
          rw [hRT]; simp only [mul_assoc]
      _ = S * T * leftConvOp μ (u n) * rightConvOp μ (u n) := by
          rw [← hLR]; simp only [mul_assoc]
  ext1 ξ
  have hLR_lim : Tendsto (fun n ↦ leftConvOp μ (u n) (rightConvOp μ (u n) ξ)) atTop (𝓝 ξ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hR := Metric.tendsto_atTop.mp
      (tendsto_rightConvOp_approxIdentity μ huni hu_nn hu_int hu_supp ξ) (ε / 2) (half_pos hε)
    have hL := Metric.tendsto_atTop.mp
      (tendsto_leftConvOp_approxIdentity μ hu_nn hu_int hu_supp ξ) (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := hR; obtain ⟨N₂, hN₂⟩ := hL
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hnormL : ‖leftConvOp μ (u n)‖ ≤ 1 :=
      (norm_leftConvOp_le μ (u n)).trans_eq (hu_norm n)
    have hsplit : leftConvOp μ (u n) (rightConvOp μ (u n) ξ) - ξ =
        leftConvOp μ (u n) (rightConvOp μ (u n) ξ - ξ) + (leftConvOp μ (u n) ξ - ξ) := by
      rw [map_sub, sub_add_sub_cancel]
    have htri := norm_add_le (leftConvOp μ (u n) (rightConvOp μ (u n) ξ - ξ))
      (leftConvOp μ (u n) ξ - ξ)
    have hop := (leftConvOp μ (u n)).le_opNorm (rightConvOp μ (u n) ξ - ξ)
    have hmul := mul_le_mul_of_nonneg_right hnormL (norm_nonneg (rightConvOp μ (u n) ξ - ξ))
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 := hN₂ n (le_of_max_le_right hn)
    rw [dist_eq_norm] at h1 h2
    rw [hsplit]
    linarith
  have h1 : Tendsto (fun n ↦ (S * T) (leftConvOp μ (u n) (rightConvOp μ (u n) ξ))) atTop
      (𝓝 ((S * T) ξ)) := ((S * T).continuous.tendsto ξ).comp hLR_lim
  have h2 : Tendsto (fun n ↦ (T * S) (leftConvOp μ (u n) (rightConvOp μ (u n) ξ))) atTop
      (𝓝 ((T * S) ξ)) := ((T * S).continuous.tendsto ξ).comp hLR_lim
  have heq : (fun n ↦ (S * T) (leftConvOp μ (u n) (rightConvOp μ (u n) ξ))) =
      fun n ↦ (T * S) (leftConvOp μ (u n) (rightConvOp μ (u n) ξ)) :=
    funext fun n ↦ by
      have h := congrArg (· ξ) (hcomm_n n)
      simpa only [mul_apply_eq_comp] using h.symm
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Unimodular Hilbert Algebra Commutation Theorem**: $\mathcal{L}(G)' = \mathcal{R}(G)$. -/
theorem commutant_leftRegularVNA (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] :
    (leftRegularVNA μ).commutant = rightRegularVNA μ := by
  rw [← commutant_rightRegularVNA μ huni, VonNeumannAlgebra.commutant_commutant]

/-- On the center $Z(\mathcal{L}(G))$, conjugation by $J$ coincides with the adjoint:
$J z J = z^*$. -/
theorem conjJ_eq_star_of_mem_center (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hz : z ∈ (leftRegularVNA μ).center) :
    conjJ μ z = star z := by
  have hzM : z ∈ leftRegularVNA μ := (VonNeumannAlgebra.mem_center_iff.mp hz).1
  have hzM' : z ∈ (leftRegularVNA μ).commutant := (VonNeumannAlgebra.mem_center_iff.mp hz).2
  have hzR : z ∈ rightRegularVNA μ := by rwa [← commutant_leftRegularVNA μ huni]
  have hJzM : conjJ μ z ∈ leftRegularVNA μ := conjJ_mem_leftRegularVNA μ hzR
  have hJzR' : conjJ μ z ∈ (rightRegularVNA μ).commutant :=
    leftRegularVNA_le_commutant_rightRegularVNA μ hJzM
  have hzR' : z ∈ (rightRegularVNA μ).commutant :=
    leftRegularVNA_le_commutant_rightRegularVNA μ hzM
  have heq_f (f : C_c(G, ℂ)) :
      conjJ μ z * leftConvOp μ f = star z * leftConvOp μ f := by
    let g := MeasureTheory.haarStar f
    have hL1 : IsLeftBounded μ (z (ccToL2 μ g)) (z * leftConvOp μ g) := fun h ↦ by
      simp only [mul_apply_eq_comp, leftConvOp_ccToL2, ← rightConvOp_ccToL2 μ huni]
      exact congrArg (· (ccToL2 μ g))
        (VonNeumannAlgebra.mem_commutant_iff.mp hzR' _ (rightConvOp_mem_rightRegularVNA μ h)).symm
    have hL1_star := isLeftBounded_star μ huni hL1
    have hstar_eq : star (z * leftConvOp μ g) = star z * leftConvOp μ f := by
      rw [star_mul, ← leftConvOp_haarStar, MeasureTheory.haarStar_haarStar]
      exact VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hzM') _
        (leftConvOp_mem_leftRegularVNA μ f)
    have hJzg : invConj μ (z (ccToL2 μ g)) = conjJ μ z (ccToL2 μ f) := by
      rw [conjJ_apply, invConj_ccToL2 μ huni f]
    have hL2 : IsLeftBounded μ (conjJ μ z (ccToL2 μ f)) (conjJ μ z * leftConvOp μ f) := fun h ↦ by
      simp only [mul_apply_eq_comp, leftConvOp_ccToL2, ← rightConvOp_ccToL2 μ huni]
      exact congrArg (· (ccToL2 μ f))
        (VonNeumannAlgebra.mem_commutant_iff.mp hJzR' _ (rightConvOp_mem_rightRegularVNA μ h)).symm
    ext1 ξ
    refine congrFun ((denseRange_ccToL2 μ).equalizer
      (conjJ μ z * leftConvOp μ f).continuous (star z * leftConvOp μ f).continuous
      (funext fun h ↦ ?_)) ξ
    change (conjJ μ z * leftConvOp μ f) (ccToL2 μ h) = (star z * leftConvOp μ f) (ccToL2 μ h)
    rw [hL2 h, ← hJzg, ← hL1_star h, hstar_eq]
  obtain ⟨u, hu_nn, hu_int, -, hu_supp⟩ := exists_approxIdentity μ
  ext1 ξ
  have hlim := tendsto_leftConvOp_approxIdentity μ hu_nn hu_int hu_supp ξ
  have h1 : Tendsto (fun n ↦ conjJ μ z (leftConvOp μ (u n) ξ)) atTop (𝓝 (conjJ μ z ξ)) :=
    ((conjJ μ z).continuous.tendsto ξ).comp hlim
  have h2 : Tendsto (fun n ↦ (star z) (leftConvOp μ (u n) ξ)) atTop (𝓝 ((star z) ξ)) :=
    ((star z).continuous.tendsto ξ).comp hlim
  have hfun : (fun n ↦ conjJ μ z (leftConvOp μ (u n) ξ)) =
      fun n ↦ (star z) (leftConvOp μ (u n) ξ) :=
    funext fun n ↦ by
      have h := congrArg (· ξ) (heq_f (u n))
      simpa only [mul_apply_eq_comp] using h
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

end CommutationTheorem

end TopologicalGroup.Plancherel
