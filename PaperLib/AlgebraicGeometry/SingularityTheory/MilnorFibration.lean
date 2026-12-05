/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Regular Milnor Radii, Milnor Tubes, and Spherical Milnor Fiber Bundles

This module develops the topological foundation of complex hypersurface singularities on canonical
Hermitian Euclidean space $\mathbb{C}^{n+1}$ (`EuclideanSpace ℂ (Fin (n + 1))`):
Hermitian sphere transversality, properness of the restricted Milnor tube projection, and the
locally trivial spherical Milnor `FiberBundle` over $S^1$ with its finite-order geometric monodromy
under weighted circle-action homogeneity.

## Main declarations
- `MilnorFibration.complexGradient`, `MilnorFibration.criticalLocus`, `MilnorFibration.conjVec`,
  `MilnorFibration.IsRegularMilnorRadius`, `MilnorFibration.singularityLink`,
  `MilnorFibration.puncturedDisc`, `MilnorFibration.milnorTube`, `MilnorFibration.milnorTubeMap`,
  `MilnorFibration.milnorFiber`.
- `MilnorFibration.isRegularMilnorRadius_of_weighted_euler`,
  `MilnorFibration.isRegularMilnorRadius_weightedHomogeneous_mvPolynomial`,
  `MilnorFibration.isProperMap_milnorTubeMap`.
- `MilnorFibration.weightedCircleFlow`, `MilnorFibration.weightedCircleFlowComplement`,
  `MilnorFibration.sphericalComplement`, `MilnorFibration.sphericalMilnorMap`,
  `MilnorFibration.sphericalMilnorFiber`, `MilnorFibration.SphericalFiberFamily`,
  `MilnorFibration.sphericalTotalSpaceHomeomorph`, `MilnorFibration.sphericalMilnorTrivSlit`,
  `MilnorFibration.sphericalMilnorTrivComplOne`, `MilnorFibration.sphericalMilnorFiberBundle`,
  `MilnorFibration.geometricMonodromyHomeomorph`,
  `MilnorFibration.geometricMonodromyHomeomorph_iterate_eq_id`,
  `MilnorFibration.geometricMonodromyHomeomorph_iterate_eq_refl`.
-/

public section

open scoped ComplexConjugate

namespace MilnorFibration

/-! ### Complex gradient, regular Milnor radius, link, tube, and Milnor fiber -/

section Defs
variable {n : ℕ}
/-- The complex gradient $\nabla_{\mathbb{C}} f(z)$ on
$\mathbb{C}^{n+1} = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,(n+1))$. -/
noncomputable def complexGradient (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ fderiv ℂ f z (EuclideanSpace.single j 1)

/-- Definitional unfolding of `complexGradient`. -/
theorem complexGradient_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    complexGradient f z = WithLp.toLp 2 fun j ↦ fderiv ℂ f z (EuclideanSpace.single j 1) := by rfl

/-- Coordinate evaluation of `complexGradient`. -/
@[simp, grind =] theorem complexGradient_apply (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) :
    complexGradient f z j = fderiv ℂ f z (EuclideanSpace.single j 1) := by rfl

/-- Coordinate formula for `complexGradient` of a polynomial function on $\mathbb{C}^{n+1}$. -/
theorem complexGradient_eval_mvPolynomial (P : MvPolynomial (Fin (n + 1)) ℂ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) :
    complexGradient (fun w : EuclideanSpace ℂ (Fin (n + 1)) ↦ MvPolynomial.eval w P) z j =
      MvPolynomial.eval z (MvPolynomial.pderiv j P) :=
  MvPolynomial.fderiv_eval_euclidean_single P z j

/-- Critical locus $\mathrm{Crit}_\Omega(f) = \{z \in \Omega : \nabla_{\mathbb{C}} f(z) = 0\}$. -/
def criticalLocus (Ω : Set (EuclideanSpace ℂ (Fin (n + 1))))
    (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  {z ∈ Ω | complexGradient f z = 0}

/-- Definitional unfolding of `criticalLocus`. -/
theorem criticalLocus_def (Ω : Set (EuclideanSpace ℂ (Fin (n + 1))))
    (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) :
    criticalLocus Ω f = {z ∈ Ω | complexGradient f z = 0} := by rfl

/-- Membership characterization of `criticalLocus`. -/
@[simp, grind =] theorem mem_criticalLocus_iff {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ criticalLocus Ω f ↔ z ∈ Ω ∧ complexGradient f z = 0 := by rfl

/-- Coordinatewise complex conjugation $\bar{z} = (\bar{z}_0, \dots, \bar{z}_n)$ on
$\mathbb{C}^{n+1}$. -/
noncomputable def conjVec (z : EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ conj (z j)

/-- Definitional unfolding of `conjVec`. -/
theorem conjVec_def (z : EuclideanSpace ℂ (Fin (n + 1))) :
    conjVec z = WithLp.toLp 2 fun j ↦ conj (z j) := by rfl

/-- Coordinate evaluation of `conjVec`. -/
@[simp, grind =] theorem conjVec_apply (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) :
    conjVec z j = conj (z j) := by rfl

/-- Coordinatewise complex conjugation preserves the Hermitian Euclidean norm. -/
@[simp] theorem norm_conjVec (z : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖conjVec z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp

/-- Predicate asserting that $\varepsilon > 0$ is a regular Milnor radius for $f$ on $\Omega$:
$\varepsilon > 0$, $S_\varepsilon \subseteq \Omega$, and at every
$z \in f^{-1}(0) \cap S_\varepsilon$ the complex gradient $\nabla_{\mathbb{C}} f(z)$ is not a
complex scalar multiple of $\bar{z}$. -/
def IsRegularMilnorRadius (Ω : Set (EuclideanSpace ℂ (Fin (n + 1))))
    (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ⊆ Ω ∧
    ∀ z ∈ f ⁻¹' {0} ∩ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε,
      ∀ c : ℂ, complexGradient f z ≠ c • conjVec z

/-- Definitional unfolding of `IsRegularMilnorRadius`. -/
theorem isRegularMilnorRadius_def (Ω : Set (EuclideanSpace ℂ (Fin (n + 1))))
    (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) :
    IsRegularMilnorRadius Ω f ε ↔
      0 < ε ∧ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ⊆ Ω ∧
        ∀ z ∈ f ⁻¹' {0} ∩ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε,
          ∀ c : ℂ, complexGradient f z ≠ c • conjVec z := by rfl

/-- Norm-based characterization of `IsRegularMilnorRadius`. -/
@[grind =] theorem isRegularMilnorRadius_iff {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {ε : ℝ} :
    IsRegularMilnorRadius Ω f ε ↔
      0 < ε ∧ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ⊆ Ω ∧
        ∀ z, f z = 0 → ‖z‖ = ε → ∀ c : ℂ, complexGradient f z ≠ c • conjVec z := by
  simp [IsRegularMilnorRadius]

/-- Singularity link
$K_{f,\varepsilon} = f^{-1}(0) \cap S_\varepsilon \subseteq \mathbb{C}^{n+1}$. -/
noncomputable def singularityLink (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  f ⁻¹' {0} ∩ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε

/-- Definitional unfolding of `singularityLink`. -/
theorem singularityLink_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) :
    singularityLink f ε = f ⁻¹' {0} ∩ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε := by
  rfl

/-- Membership characterization of `singularityLink`. -/
@[simp, grind =] theorem mem_singularityLink_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {ε : ℝ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ singularityLink f ε ↔ f z = 0 ∧ ‖z‖ = ε := by
  simp [singularityLink]

/-- The punctured open disc $D_\delta^* = \{t \in \mathbb{C} : 0 < \|t\| < \delta\}$. -/
def puncturedDisc (δ : ℝ) : Set ℂ := {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < δ}

/-- Definitional unfolding of `puncturedDisc`. -/
theorem puncturedDisc_def (δ : ℝ) : puncturedDisc δ = {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < δ} := by rfl

/-- Membership characterization of `puncturedDisc`. -/
@[simp, grind =] theorem mem_puncturedDisc_iff {δ : ℝ} {t : ℂ} :
    t ∈ puncturedDisc δ ↔ 0 < ‖t‖ ∧ ‖t‖ < δ := by rfl

/-- Milnor tube $T_{f,\varepsilon,\delta} = \overline{B}_\varepsilon \cap f^{-1}(D_\delta^*)$. -/
noncomputable def milnorTube (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε δ : ℝ) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ∩ f ⁻¹' puncturedDisc δ

/-- Definitional unfolding of `milnorTube`. -/
theorem milnorTube_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε δ : ℝ) :
    milnorTube f ε δ =
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ∩ f ⁻¹' puncturedDisc δ := by rfl

/-- Membership characterization of `milnorTube`. -/
@[simp, grind =] theorem mem_milnorTube_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {ε δ : ℝ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ milnorTube f ε δ ↔ ‖z‖ ≤ ε ∧ 0 < ‖f z‖ ∧ ‖f z‖ < δ := by
  simp [milnorTube]

/-- The restricted Milnor tube projection
$f|_{T_{f,\varepsilon,\delta}} : T_{f,\varepsilon,\delta} \to D_\delta^*$. -/
def milnorTubeMap (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε δ : ℝ)
    (z : milnorTube f ε δ) : puncturedDisc δ :=
  ⟨f z.1, z.2.2⟩

/-- Underlying complex value of `milnorTubeMap`. -/
@[simp, grind =] theorem coe_milnorTubeMap (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε δ : ℝ)
    (z : milnorTube f ε δ) : (milnorTubeMap f ε δ z : ℂ) = f z.1 := by rfl

/-- Open Milnor fiber $F_{f,\varepsilon,t} = B_\varepsilon \cap f^{-1}(t)$. -/
noncomputable def milnorFiber (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) (t : ℂ) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  Metric.ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ∩ f ⁻¹' {t}

/-- Definitional unfolding of `milnorFiber`. -/
theorem milnorFiber_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) (t : ℂ) :
    milnorFiber f ε t = Metric.ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ∩ f ⁻¹' {t} := by rfl

/-- Membership characterization of `milnorFiber`. -/
@[simp, grind =] theorem mem_milnorFiber_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {ε : ℝ} {t : ℂ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ milnorFiber f ε t ↔ ‖z‖ < ε ∧ f z = t := by
  simp [milnorFiber]
end Defs

/-! ### Weighted-homogeneous regular Milnor radius and Milnor tube properness -/

section WeightedRegularAndProper
variable {n : ℕ}
/-- **Weighted-homogeneous regular Milnor radius**: if $f$ satisfies a positive-weight Euler
identity $\sum_{j=0}^n w_j z_j \partial_{z_j} f(z) = d \cdot f(z)$ ($w_j > 0$) and has no critical
points on $f^{-1}(0) \cap S_\varepsilon$, then $\varepsilon > 0$ is a regular Milnor radius. -/
theorem isRegularMilnorRadius_of_weighted_euler {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {w : Fin (n + 1) → ℝ} {d ε : ℝ} (hw : ∀ j, 0 < w j)
    (heuler : ∀ z, ∑ j, (w j : ℂ) * z j * complexGradient f z j = (d : ℂ) * f z)
    (hε : 0 < ε)
    (hcrit : criticalLocus Set.univ f ∩ f ⁻¹' {0} ∩
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε = ∅) :
    IsRegularMilnorRadius Set.univ f ε := by
  rw [isRegularMilnorRadius_iff]
  refine ⟨hε, Set.subset_univ _, fun z hfz hz c hgrad ↦ ?_⟩
  have hsum_zero : c * ∑ j, (w j : ℂ) * (‖z j‖ ^ 2 : ℝ) = 0 := by
    calc c * ∑ j, (w j : ℂ) * (‖z j‖ ^ 2 : ℝ)
        = ∑ j, (w j : ℂ) * z j * (c • conjVec z) j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hzz : z j * conj (z j) = (‖z j‖ ^ 2 : ℝ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc c * ((w j : ℂ) * (‖z j‖ ^ 2 : ℝ))
              = (w j : ℂ) * c * (z j * conj (z j)) := by rw [hzz]; ring
            _ = (w j : ℂ) * z j * (c * conj (z j)) := by ring
      _ = ∑ j, (w j : ℂ) * z j * complexGradient f z j := by rw [← hgrad]
      _ = (d : ℂ) * f z := heuler z
      _ = 0 := by rw [hfz, mul_zero]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hz
    exact hε.ne hz
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, z j₀ ≠ 0 := by
    by_contra! hall; exact hz_ne (PiLp.ext hall)
  have hpos_real : 0 < ∑ j, w j * ‖z j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hw j₀) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))⟩
  have hsum_ne : (∑ j, (w j : ℂ) * (‖z j‖ ^ 2 : ℝ)) ≠ 0 := by
    norm_cast; exact hpos_real.ne'
  have hc0 : c = 0 := (mul_eq_zero.mp hsum_zero).resolve_right hsum_ne
  rw [hc0, zero_smul] at hgrad
  have hmem : z ∈ criticalLocus Set.univ f ∩ f ⁻¹' {0} ∩
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε :=
    ⟨⟨⟨trivial, hgrad⟩, hfz⟩, by simpa using hz⟩
  rw [hcrit] at hmem
  exact hmem

/-- Specialization of `isRegularMilnorRadius_of_weighted_euler` to weighted-homogeneous polynomials
$P \in \mathbb{C}[z_0, \dots, z_n]$ with positive integer weights $w_j \ge 1$. -/
theorem isRegularMilnorRadius_weightedHomogeneous_mvPolynomial
    {P : MvPolynomial (Fin (n + 1)) ℂ} {w : Fin (n + 1) → ℕ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (hw : ∀ j, 1 ≤ w j) {ε : ℝ} (hε : 0 < ε)
    (hcrit : criticalLocus Set.univ (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ MvPolynomial.eval z P)
      ∩ (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ MvPolynomial.eval z P) ⁻¹' {0} ∩
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε = ∅) :
    IsRegularMilnorRadius Set.univ
      (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ MvPolynomial.eval z P) ε := by
  refine isRegularMilnorRadius_of_weighted_euler (w := fun j ↦ (w j : ℝ)) (d := (d : ℝ))
    (fun j ↦ Nat.cast_pos.mpr (hw j)) (fun z ↦ ?_) hε hcrit
  have hev := congrArg (MvPolynomial.eval z) hP.sum_weight_X_mul_pderiv
  simp only [map_sum, nsmul_eq_mul, map_mul, map_natCast, MvPolynomial.eval_X,
    Complex.ofReal_natCast, complexGradient_eval_mvPolynomial, mul_assoc] at hev ⊢
  exact hev

/-- **Milnor tube properness**: for any continuous map $f : \mathbb{C}^{n+1} \to \mathbb{C}$ and any
radii $\varepsilon, \delta \in \mathbb{R}$, the restricted Milnor tube map
$f|_{T_{f,\varepsilon,\delta}} : T_{f,\varepsilon,\delta} \to D_\delta^*$ is proper. -/
theorem isProperMap_milnorTubeMap {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hf : Continuous f)
    (ε δ : ℝ) : IsProperMap (milnorTubeMap f ε δ) := by
  have hcont : Continuous (milnorTubeMap f ε δ) :=
    (hf.comp continuous_subtype_val).subtype_mk _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK ↦ ?_⟩
  let Kℂ : Set ℂ := Subtype.val '' K
  have hKℂ : IsCompact Kℂ := hK.image continuous_subtype_val
  have hsub : Subtype.val '' (milnorTubeMap f ε δ ⁻¹' K) =
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ε ∩ f ⁻¹' Kℂ := by
    ext z
    constructor
    · rintro ⟨⟨z', hz'⟩, hmem, rfl⟩
      exact ⟨hz'.1, ⟨milnorTubeMap f ε δ ⟨z', hz'⟩, hmem, rfl⟩⟩
    · rintro ⟨hz_ball, ⟨t, htK, htz⟩⟩
      have hzf : f z ∈ puncturedDisc δ := htz ▸ t.2
      refine ⟨⟨z, hz_ball, hzf⟩, ?_, rfl⟩
      change milnorTubeMap f ε δ ⟨z, hz_ball, hzf⟩ ∈ K
      have hteq : milnorTubeMap f ε δ ⟨z, hz_ball, hzf⟩ = t := Subtype.ext htz.symm
      rwa [hteq]
  have hcomp_val : IsCompact (Subtype.val '' (milnorTubeMap f ε δ ⁻¹' K)) := by
    rw [hsub]
    exact (isCompact_closedBall _ _).inter_right (hKℂ.isClosed.preimage hf)
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_val
end WeightedRegularAndProper

/-! ### Weighted circle action, spherical Milnor bundle, and geometric monodromy -/

section SphericalBundle
variable {n : ℕ}
/-- The weighted circle flow $\Psi_\psi(z)_j = e^{\sqrt{-1}\,\psi w_j / d} z_j$ on
$\mathbb{C}^{n+1}$. -/
noncomputable def weightedCircleFlow (w : Fin (n + 1) → ℝ) (d : ℝ) (ψ : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ Complex.exp (((ψ * w j / d : ℝ) : ℂ) * Complex.I) * z j

/-- Definitional unfolding of `weightedCircleFlow`. -/
theorem weightedCircleFlow_def (w : Fin (n + 1) → ℝ) (d : ℝ) (ψ : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    weightedCircleFlow w d ψ z =
      WithLp.toLp 2 fun j ↦ Complex.exp (((ψ * w j / d : ℝ) : ℂ) * Complex.I) * z j := by rfl

/-- Coordinate evaluation of `weightedCircleFlow`. -/
@[simp, grind =] theorem weightedCircleFlow_apply (w : Fin (n + 1) → ℝ) (d : ℝ) (ψ : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)) :
    weightedCircleFlow w d ψ z j =
      Complex.exp (((ψ * w j / d : ℝ) : ℂ) * Complex.I) * z j := by rfl

/-- At time $\psi = 0$, the weighted circle flow is the identity. -/
@[simp] theorem weightedCircleFlow_zero (w : Fin (n + 1) → ℝ) (d : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    weightedCircleFlow w d 0 z = z := by
  ext j; simp

/-- Additivity $\Psi_{\psi_1 + \psi_2} = \Psi_{\psi_1} \circ \Psi_{\psi_2}$ of the weighted
circle flow. -/
theorem weightedCircleFlow_add (w : Fin (n + 1) → ℝ) (d : ℝ) (ψ₁ ψ₂ : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    weightedCircleFlow w d (ψ₁ + ψ₂) z =
      weightedCircleFlow w d ψ₁ (weightedCircleFlow w d ψ₂ z) := by
  ext j
  simp only [weightedCircleFlow_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The weighted circle flow preserves the Hermitian Euclidean norm. -/
@[simp] theorem norm_weightedCircleFlow (w : Fin (n + 1) → ℝ) (d : ℝ) (ψ : ℝ)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖weightedCircleFlow w d ψ z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedCircleFlow_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Joint continuity of the weighted circle flow on $\mathbb{R} \times \mathbb{C}^{n+1}$. -/
theorem continuous_weightedCircleFlow (w : Fin (n + 1) → ℝ) (d : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦
      weightedCircleFlow w d p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦
      Complex.exp (((p.1 * w j / d : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have h2 : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (n + 1)) ↦ p.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_snd
  exact h1.mul h2

/-- Every weighted-homogeneous polynomial $P \in \mathbb{C}[z_0, \dots, z_n]$ of integer weights
$w_j \in \mathbb{N}$ and positive integer degree $d \ge 1$ satisfies
$P(\Psi_\psi(z)) = e^{\sqrt{-1}\,\psi} P(z)$. -/
theorem eval_weightedCircleFlow_mvPolynomial {P : MvPolynomial (Fin (n + 1)) ℂ}
    {w : Fin (n + 1) → ℕ} {d : ℕ} (hP : P.IsWeightedHomogeneous w d) (hd : 1 ≤ d)
    (ψ : ℝ) (z : EuclideanSpace ℂ (Fin (n + 1))) :
    MvPolynomial.eval (weightedCircleFlow (fun j ↦ (w j : ℝ)) (d : ℝ) ψ z) P =
      Complex.exp ((ψ : ℂ) * Complex.I) * MvPolynomial.eval z P := by
  let c : ℂ := Complex.exp (((ψ / (d : ℝ) : ℝ) : ℂ) * Complex.I)
  have hcw (j : Fin (n + 1)) :
      weightedCircleFlow (fun j ↦ (w j : ℝ)) (d : ℝ) ψ z j = c ^ w j * z j := by
    rw [weightedCircleFlow_apply, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hcd : c ^ d = Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hd_ne]
  have hscale := hP.aeval_pow_mul c (fun j ↦ z j)
  simpa only [MvPolynomial.aeval_eq_eval, funext hcw, hcd] using hscale

/-- The spherical link complement $S_\varepsilon \setminus K_{f,\varepsilon}$. -/
noncomputable def sphericalComplement (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε \ singularityLink f ε

/-- Definitional unfolding of `sphericalComplement`. -/
theorem sphericalComplement_def (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) :
    sphericalComplement f ε =
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) ε \ singularityLink f ε := by rfl

/-- Membership characterization of `sphericalComplement`. -/
@[simp, grind =] theorem mem_sphericalComplement_iff {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {ε : ℝ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ sphericalComplement f ε ↔ ‖z‖ = ε ∧ f z ≠ 0 := by
  simp only [sphericalComplement, Set.mem_sdiff, mem_sphere_zero_iff_norm, mem_singularityLink_iff]
  tauto

/-- The spherical Milnor projection $\phi : S_\varepsilon \setminus K_{f,\varepsilon} \to S^1$,
$\phi(z) = f(z) / \|f(z)\|$. -/
noncomputable def sphericalMilnorMap (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ)
    (z : sphericalComplement f ε) : Circle :=
  Circle.exp (Complex.arg (f z.1))

/-- Underlying complex value $f(z) / \|f(z)\|$ of `sphericalMilnorMap`. -/
@[simp, grind =] theorem coe_sphericalMilnorMap (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ)
    (z : sphericalComplement f ε) :
    (sphericalMilnorMap f ε z : ℂ) = f z.1 / ‖f z.1‖ := by
  have hfz : f z.1 ≠ 0 := (mem_sphericalComplement_iff.mp z.2).2
  have hn : (‖f z.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz)
  rw [sphericalMilnorMap, Circle.coe_exp, eq_div_iff hn, mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- Continuity of `sphericalMilnorMap` when $f$ is continuous. -/
theorem continuous_sphericalMilnorMap {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hf : Continuous f)
    (ε : ℝ) : Continuous (sphericalMilnorMap f ε) := by
  have hf_sub : Continuous (fun z : sphericalComplement f ε ↦ f z.1) :=
    hf.comp continuous_subtype_val
  have hne : ∀ z : sphericalComplement f ε, (‖f z.1‖ : ℂ) ≠ 0 := fun z ↦
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mem_sphericalComplement_iff.mp z.2).2)
  have hdiv : Continuous (fun z : sphericalComplement f ε ↦ f z.1 / (‖f z.1‖ : ℂ)) :=
    hf_sub.div (Complex.continuous_ofReal.comp hf_sub.norm) hne
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (hdiv.congr fun z ↦ (coe_sphericalMilnorMap f ε z).symm)

/-- The model spherical Milnor fiber $F_\varepsilon^{\mathrm{sph}} = \phi^{-1}(1)$. -/
abbrev sphericalMilnorFiber (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) : Type :=
  {z : sphericalComplement f ε // sphericalMilnorMap f ε z = 1}

/-- Fiber family $E(u) = \phi^{-1}(u)$ of the spherical Milnor map over $u \in S^1$. -/
abbrev SphericalFiberFamily (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ) (ε : ℝ) (u : Circle) :
    Type :=
  {z : sphericalComplement f ε // sphericalMilnorMap f ε z = u}

/-- Induced subspace topology on `Bundle.TotalSpace` from `sphericalComplement f ε`. -/
noncomputable scoped instance instTopologicalSpaceSphericalTotalSpace
    (f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ)
    (ε : ℝ) : TopologicalSpace
      (Bundle.TotalSpace (sphericalMilnorFiber f ε) (SphericalFiberFamily f ε)) :=
  TopologicalSpace.induced (fun p ↦ p.snd.1) inferInstance

/-- Canonical homeomorphism identifying `Bundle.TotalSpace` of `SphericalFiberFamily` with
`sphericalComplement f ε` over `Circle`. -/
noncomputable def sphericalTotalSpaceHomeomorph {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (ε : ℝ) :
    Bundle.TotalSpace (sphericalMilnorFiber f ε) (SphericalFiberFamily f ε) ≃ₜ
      sphericalComplement f ε :=
  (Equiv.mk
    (fun p ↦ p.snd.1)
    (fun z ↦ ⟨sphericalMilnorMap f ε z, ⟨z, rfl⟩⟩)
    (fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl)
    (fun _ ↦ rfl)).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Forward evaluation of `sphericalTotalSpaceHomeomorph`. -/
@[simp] theorem sphericalTotalSpaceHomeomorph_apply {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (ε : ℝ) (p : Bundle.TotalSpace (sphericalMilnorFiber f ε) (SphericalFiberFamily f ε)) :
    sphericalTotalSpaceHomeomorph ε p = p.snd.1 := by rfl

/-- Inverse evaluation of `sphericalTotalSpaceHomeomorph`. -/
@[simp] theorem sphericalTotalSpaceHomeomorph_symm_apply {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    (ε : ℝ) (z : sphericalComplement f ε) :
    (sphericalTotalSpaceHomeomorph ε).symm z = ⟨sphericalMilnorMap f ε z, ⟨z, rfl⟩⟩ := by rfl

/-- Projection compatibility of `sphericalTotalSpaceHomeomorph` with `sphericalMilnorMap`. -/
theorem proj_comp_sphericalTotalSpaceHomeomorph_symm
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (ε : ℝ) (z : sphericalComplement f ε) :
    ((sphericalTotalSpaceHomeomorph ε).symm z).proj = sphericalMilnorMap f ε z := by
  simp [sphericalTotalSpaceHomeomorph_symm_apply]

section FlowTrivializations
variable {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {w : Fin (n + 1) → ℝ} {d : ℝ}
private lemma flow_mem_sphericalComplement
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε ψ : ℝ) {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ sphericalComplement f ε) :
    weightedCircleFlow w d ψ z ∈ sphericalComplement f ε := by
  rw [mem_sphericalComplement_iff] at hz ⊢
  refine ⟨by rw [norm_weightedCircleFlow, hz.1], ?_⟩
  rw [hflow]; exact mul_ne_zero (Complex.exp_ne_zero _) hz.2

/-- Restriction of the weighted circle flow $\Psi_\psi$ to the spherical link complement
$S_\varepsilon \setminus K_{f,\varepsilon}$. -/
noncomputable def weightedCircleFlowComplement (hflow : ∀ ψ z,
    f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε ψ : ℝ) (z : sphericalComplement f ε) : sphericalComplement f ε :=
  ⟨weightedCircleFlow w d ψ z.1, flow_mem_sphericalComplement hflow ε ψ z.2⟩

private lemma sphericalMilnorMap_weightedCircleFlowComplement
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε ψ : ℝ) (z : sphericalComplement f ε) :
    sphericalMilnorMap f ε (weightedCircleFlowComplement hflow ε ψ z) =
      Circle.exp ψ * sphericalMilnorMap f ε z := by
  apply Circle.ext
  simp only [coe_sphericalMilnorMap, weightedCircleFlowComplement, hflow, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Circle.coe_mul, Circle.coe_exp, mul_div_assoc]

private lemma weightedCircleFlowComplement_zero
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalComplement f ε) :
    weightedCircleFlowComplement hflow ε 0 z = z := by
  ext j; simp [weightedCircleFlowComplement]

private lemma weightedCircleFlowComplement_add
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε ψ₁ ψ₂ : ℝ) (z : sphericalComplement f ε) :
    weightedCircleFlowComplement hflow ε (ψ₁ + ψ₂) z =
      weightedCircleFlowComplement hflow ε ψ₁ (weightedCircleFlowComplement hflow ε ψ₂ z) := by
  ext j; exact congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v j)
    (weightedCircleFlow_add w d ψ₁ ψ₂ z.1)

private lemma continuous_weightedCircleFlowComplement
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) : Continuous
      (fun p : ℝ × sphericalComplement f ε ↦ weightedCircleFlowComplement hflow ε p.1 p.2) :=
  (continuous_weightedCircleFlow w d |>.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private lemma continuous_proj_totalSpace (hf : Continuous f) (ε : ℝ) :
    Continuous (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ε)
      (E := SphericalFiberFamily f ε)) := by
  have heq : (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ε)
      (E := SphericalFiberFamily f ε)) =
      fun p ↦ sphericalMilnorMap f ε (sphericalTotalSpaceHomeomorph ε p) := by
    funext p; exact p.snd.2.symm
  rw [heq]
  exact (continuous_sphericalMilnorMap hf ε).comp (sphericalTotalSpaceHomeomorph ε).continuous

private noncomputable def trivFromAngleSection (hf : Continuous f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (U : Set Circle) (hU : IsOpen U) (θ : Circle → ℝ)
    (hθ_cont : ContinuousOn θ U) (hθ_exp : ∀ u : Circle, Circle.exp (θ u) = u) :
    Bundle.Trivialization (sphericalMilnorFiber f ε)
      (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ε)
        (E := SphericalFiberFamily f ε)) where
  toFun p :=
    (p.proj, ⟨weightedCircleFlowComplement hflow ε (-θ p.proj) p.snd.1, by
      rw [sphericalMilnorMap_weightedCircleFlowComplement, p.snd.2, Circle.exp_neg, hθ_exp p.proj,
        inv_mul_cancel]⟩)
  invFun q :=
    ⟨q.1, ⟨weightedCircleFlowComplement hflow ε (θ q.1) q.2.1, by
      rw [sphericalMilnorMap_weightedCircleFlowComplement, q.2.2, mul_one, hθ_exp q.1]⟩⟩
  source := Bundle.TotalSpace.proj ⁻¹' U
  target := U ×ˢ Set.univ
  map_source' _ hp := ⟨hp, Set.mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' := fun ⟨u, ⟨z, hz⟩⟩ _ ↦ by
    refine Bundle.TotalSpace.ext rfl ?_
    simp only [heq_eq_eq]
    apply Subtype.ext
    change weightedCircleFlowComplement hflow ε (θ u)
      (weightedCircleFlowComplement hflow ε (-θ u) z) = z
    rw [← weightedCircleFlowComplement_add, add_neg_cancel, weightedCircleFlowComplement_zero]
  right_inv' := fun ⟨u, ⟨z, hz⟩⟩ _ ↦ by
    refine Prod.ext rfl (Subtype.ext ?_)
    change weightedCircleFlowComplement hflow ε (-θ u)
      (weightedCircleFlowComplement hflow ε (θ u) z) = z
    rw [← weightedCircleFlowComplement_add, neg_add_cancel, weightedCircleFlowComplement_zero]
  open_source := hU.preimage (continuous_proj_totalSpace hf ε)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    have hproj : ContinuousOn
        (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ε)
          (E := SphericalFiberFamily f ε))
        (Bundle.TotalSpace.proj ⁻¹' U) :=
      (continuous_proj_totalSpace hf ε).continuousOn
    refine hproj.prodMk (continuousOn_iff_continuous_domRestrict.mpr ?_)
    have hnegθ : ContinuousOn (fun p : Bundle.TotalSpace (sphericalMilnorFiber f ε)
        (SphericalFiberFamily f ε) ↦ -θ p.proj) (Bundle.TotalSpace.proj ⁻¹' U) :=
      (hθ_cont.comp hproj (Set.mapsTo_preimage _ U)).neg
    have hval : ContinuousOn (fun p : Bundle.TotalSpace (sphericalMilnorFiber f ε)
        (SphericalFiberFamily f ε) ↦ p.snd.1) (Bundle.TotalSpace.proj ⁻¹' U) :=
      (sphericalTotalSpaceHomeomorph ε).continuous.continuousOn
    have hflow_on : ContinuousOn (fun p : Bundle.TotalSpace (sphericalMilnorFiber f ε)
        (SphericalFiberFamily f ε) ↦ weightedCircleFlowComplement hflow ε (-θ p.proj) p.snd.1)
        (Bundle.TotalSpace.proj ⁻¹' U) :=
      (continuous_weightedCircleFlowComplement hflow ε).comp_continuousOn (hnegθ.prodMk hval)
    exact (continuousOn_iff_continuous_domRestrict.mp hflow_on).subtype_mk _
  continuousOn_invFun := by
    rw [(sphericalTotalSpaceHomeomorph ε).isInducing.continuousOn_iff]
    have hθ1 : ContinuousOn (fun q : Circle × sphericalMilnorFiber f ε ↦ θ q.1)
        (U ×ˢ Set.univ) :=
      hθ_cont.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
    have h2 : ContinuousOn (fun q : Circle × sphericalMilnorFiber f ε ↦ q.2.1)
        (U ×ˢ Set.univ) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn
    exact ((continuous_weightedCircleFlowComplement hflow ε).comp_continuousOn
      (hθ1.prodMk h2)).congr
      fun _ _ ↦ rfl
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private lemma circle_coe_mem_slitPlane {u : Circle} (hu : u ≠ -1) :
    (u : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun harg ↦ hu ?_, u.coe_ne_zero⟩
  apply Circle.ext
  have hexp := Circle.exp_arg u
  rw [harg] at hexp
  have hpi : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [← hexp, hpi, Circle.coe_neg, Circle.coe_one]

/-- First local trivialization chart of the spherical Milnor bundle over $S^1 \setminus \{-1\}$
using the principal argument $\theta_1(u) = \mathrm{arg}(u)$. -/
noncomputable def sphericalMilnorTrivSlit (hf : Continuous f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) : Bundle.Trivialization (sphericalMilnorFiber f ε)
      (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ε)
        (E := SphericalFiberFamily f ε)) :=
  trivFromAngleSection hf hflow ε ({-1} : Set Circle)ᶜ isOpen_compl_singleton
    (fun u ↦ Complex.arg (u : ℂ))
    (Complex.continuousOn_arg.comp
      (continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).continuousOn
      fun _ hu ↦ circle_coe_mem_slitPlane hu)
    Circle.exp_arg

/-- Base set of the slit-plane trivialization chart `sphericalMilnorTrivSlit`. -/
@[simp] theorem sphericalMilnorTrivSlit_baseSet (hf : Continuous f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) : (sphericalMilnorTrivSlit hf hflow ε).baseSet = ({-1} : Set Circle)ᶜ := by rfl

private lemma continuousOn_arg_neg_add_pi :
    ContinuousOn (fun u : Circle ↦ Complex.arg (-(u : ℂ)) + Real.pi) ({1} : Set Circle)ᶜ := by
  have hneg : Continuous (fun u : Circle ↦ (-u : Circle)) := continuous_neg
  have harg : ContinuousOn (fun u : Circle ↦ Complex.arg ((-u : Circle) : ℂ))
      ({1} : Set Circle)ᶜ :=
    Complex.continuousOn_arg.comp
      ((continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).comp hneg).continuousOn
      fun u (hu : u ≠ 1) ↦ circle_coe_mem_slitPlane fun h ↦ hu (neg_inj.mp h)
  exact (harg.congr fun u _ ↦ by rw [Circle.coe_neg]).add continuousOn_const

/-- Second local trivialization chart of the spherical Milnor bundle over $S^1 \setminus \{1\}$
using the shifted argument $\theta_2(u) = \mathrm{arg}(-u) + \pi$. -/
noncomputable def sphericalMilnorTrivComplOne (hf : Continuous f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) : Bundle.Trivialization (sphericalMilnorFiber f ε)
      (Bundle.TotalSpace.proj (F := sphericalMilnorFiber f ε)
        (E := SphericalFiberFamily f ε)) :=
  trivFromAngleSection hf hflow ε ({1} : Set Circle)ᶜ isOpen_compl_singleton
    (fun u ↦ Complex.arg (-(u : ℂ)) + Real.pi)
    continuousOn_arg_neg_add_pi
    fun u ↦ by
      apply Circle.ext
      rw [← Circle.coe_neg, Circle.exp_add, Circle.exp_arg, Circle.coe_mul, Circle.coe_neg,
        Circle.coe_exp, Complex.exp_pi_mul_I, neg_mul_neg, mul_one]

/-- Base set of the complement-of-$1$ trivialization chart `sphericalMilnorTrivComplOne`. -/
@[simp] theorem sphericalMilnorTrivComplOne_baseSet (hf : Continuous f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) : (sphericalMilnorTrivComplOne hf hflow ε).baseSet = ({1} : Set Circle)ᶜ := by rfl

/-- **Weighted-homogeneous spherical Milnor fiber bundle**: under weighted circle-action
homogeneity $f(\Psi_\psi(z)) = e^{\sqrt{-1}\,\psi} f(z)$, the spherical Milnor projection
$\phi : S_\varepsilon \setminus K_{f,\varepsilon} \to S^1$ forms a locally trivial `FiberBundle`
with model fiber $F_\varepsilon^{\mathrm{sph}} = \phi^{-1}(1)$ and explicit two-chart atlas over
$S^1 \setminus \{-1\}$ and $S^1 \setminus \{1\}$. -/
@[instance_reducible]
noncomputable def sphericalMilnorFiberBundle (hf : Continuous f)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) :
    FiberBundle (sphericalMilnorFiber f ε) (SphericalFiberFamily f ε) where
  totalSpaceMk_isInducing' u := by
    refine ⟨?_⟩
    rw [instTopologicalSpaceSphericalTotalSpace, induced_compose]
    rfl
  trivializationAtlas' :=
    {sphericalMilnorTrivSlit hf hflow ε, sphericalMilnorTrivComplOne hf hflow ε}
  trivializationAt' u :=
    let := Classical.propDecidable (u = -1)
    if u = -1 then sphericalMilnorTrivComplOne hf hflow ε
    else sphericalMilnorTrivSlit hf hflow ε
  mem_baseSet_trivializationAt' u := by
    classical
    change u ∈ (if u = -1 then sphericalMilnorTrivComplOne hf hflow ε
      else sphericalMilnorTrivSlit hf hflow ε).baseSet
    split_ifs with hu
    · subst hu
      rw [sphericalMilnorTrivComplOne_baseSet]
      intro h
      have hc : ((-1 : Circle) : ℂ) = (1 : ℂ) := congrArg Subtype.val h
      norm_num at hc
    · rw [sphericalMilnorTrivSlit_baseSet]
      exact hu
  trivialization_mem_atlas' u := by
    classical
    change (if u = -1 then sphericalMilnorTrivComplOne hf hflow ε
      else sphericalMilnorTrivSlit hf hflow ε) ∈ _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
end FlowTrivializations
private lemma geometricMonodromy_toFun_mem {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {w : Fin (n + 1) → ℝ} {d : ℝ}
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) :
    sphericalMilnorMap f ε (weightedCircleFlowComplement hflow ε (2 * Real.pi) z.1) = 1 := by
  rw [sphericalMilnorMap_weightedCircleFlowComplement, z.2, Circle.exp_two_pi, mul_one]

private lemma geometricMonodromy_invFun_mem {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {w : Fin (n + 1) → ℝ} {d : ℝ}
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) :
    sphericalMilnorMap f ε (weightedCircleFlowComplement hflow ε (-(2 * Real.pi)) z.1) = 1 := by
  rw [sphericalMilnorMap_weightedCircleFlowComplement, z.2, Circle.exp_neg, Circle.exp_two_pi,
    inv_one, mul_one]

private lemma geometricMonodromy_left_inv {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {w : Fin (n + 1) → ℝ} {d : ℝ}
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) :
    weightedCircleFlowComplement hflow ε (-(2 * Real.pi))
      (weightedCircleFlowComplement hflow ε (2 * Real.pi) z.1) = z.1 := by
  rw [← weightedCircleFlowComplement_add, neg_add_cancel, weightedCircleFlowComplement_zero]

private lemma geometricMonodromy_right_inv {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ}
    {w : Fin (n + 1) → ℝ} {d : ℝ}
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) :
    weightedCircleFlowComplement hflow ε (2 * Real.pi)
      (weightedCircleFlowComplement hflow ε (-(2 * Real.pi)) z.1) = z.1 := by
  rw [← weightedCircleFlowComplement_add, add_neg_cancel, weightedCircleFlowComplement_zero]

/-- **Geometric monodromy homeomorphism** $h : F_\varepsilon^{\mathrm{sph}} \xrightarrow{\sim}
F_\varepsilon^{\mathrm{sph}}$ given by time-$2\pi$ weighted circle flow
$h(z)_j = e^{2\pi\sqrt{-1}\, w_j / d} z_j$. -/
noncomputable def geometricMonodromyHomeomorph
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (w : Fin (n + 1) → ℝ) (d : ℝ)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) : sphericalMilnorFiber f ε ≃ₜ sphericalMilnorFiber f ε :=
  Homeomorph.mk
    (Equiv.mk
      (fun z ↦ ⟨weightedCircleFlowComplement hflow ε (2 * Real.pi) z.1,
        geometricMonodromy_toFun_mem hflow ε z⟩)
      (fun z ↦ ⟨weightedCircleFlowComplement hflow ε (-(2 * Real.pi)) z.1,
        geometricMonodromy_invFun_mem hflow ε z⟩)
      (fun z ↦ Subtype.ext (geometricMonodromy_left_inv hflow ε z))
      (fun z ↦ Subtype.ext (geometricMonodromy_right_inv hflow ε z)))
    (((continuous_weightedCircleFlowComplement hflow ε).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)
    (((continuous_weightedCircleFlowComplement hflow ε).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)

/-- Coordinate formula for `geometricMonodromyHomeomorph`. -/
@[simp] theorem geometricMonodromyHomeomorph_apply_coord
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (w : Fin (n + 1) → ℝ) (d : ℝ)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) (j : Fin (n + 1)) :
    (geometricMonodromyHomeomorph w d hflow ε z).1.1 j =
      Complex.exp (((2 * Real.pi * w j / d : ℝ) : ℂ) * Complex.I) * z.1.1 j := by rfl

/-- Coordinate formula for the inverse of `geometricMonodromyHomeomorph`. -/
@[simp] theorem geometricMonodromyHomeomorph_symm_apply_coord
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (w : Fin (n + 1) → ℝ) (d : ℝ)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) (j : Fin (n + 1)) :
    ((geometricMonodromyHomeomorph w d hflow ε).symm z).1.1 j =
      Complex.exp (((-(2 * Real.pi) * w j / d : ℝ) : ℂ) * Complex.I) * z.1.1 j := by rfl

private lemma geometricMonodromyHomeomorph_iterate_val
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (w : Fin (n + 1) → ℝ) (d : ℝ)
    (hflow : ∀ ψ z, f (weightedCircleFlow w d ψ z) = Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (k : ℕ) (z : sphericalMilnorFiber f ε) :
    ((geometricMonodromyHomeomorph w d hflow ε)^[k] z).1 =
      weightedCircleFlowComplement hflow ε ((k : ℝ) * (2 * Real.pi)) z.1 := by
  induction k generalizing z with
  | zero => simp [weightedCircleFlowComplement_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change weightedCircleFlowComplement hflow ε (2 * Real.pi)
      ((geometricMonodromyHomeomorph w d hflow ε)^[k] z).1 = _
    rw [ih, ← weightedCircleFlowComplement_add]
    congr 1; push_cast; ring

/-- **Finite-order geometric monodromy**: for integer weights
$w : \mathrm{Fin}\,(n+1) \to \mathbb{Z}$ and degree $d \ge 1$, the geometric monodromy homeomorphism
satisfies $h^{[d]} = \mathrm{id}$. -/
theorem geometricMonodromyHomeomorph_iterate_eq_id
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {w : Fin (n + 1) → ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hflow : ∀ ψ z, f (weightedCircleFlow (fun j ↦ (w j : ℝ)) (d : ℝ) ψ z) =
      Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) :
    ((geometricMonodromyHomeomorph (fun j ↦ (w j : ℝ)) (d : ℝ) hflow ε :
      sphericalMilnorFiber f ε → sphericalMilnorFiber f ε)^[d]) = id := by
  funext z
  apply Subtype.ext
  rw [geometricMonodromyHomeomorph_iterate_val (fun j ↦ (w j : ℝ)) (d : ℝ) hflow]
  ext j
  simp only [weightedCircleFlowComplement, weightedCircleFlow_apply, id_eq]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (((d : ℝ) * (2 * Real.pi) * (w j : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I =
      (w j : ℂ) * (2 * Real.pi * Complex.I) := by
    have hreal : (d : ℝ) * (2 * Real.pi) * (w j : ℝ) / (d : ℝ) = (w j : ℝ) * (2 * Real.pi) := by
      field_simp [hd_ne]
    rw [hreal]; push_cast; ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Pointwise form of `geometricMonodromyHomeomorph_iterate_eq_id` for integer weights. -/
theorem geometricMonodromyHomeomorph_iterate_eq_refl
    {f : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} {w : Fin (n + 1) → ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hflow : ∀ ψ z, f (weightedCircleFlow (fun j ↦ (w j : ℝ)) (d : ℝ) ψ z) =
      Complex.exp ((ψ : ℂ) * Complex.I) * f z)
    (ε : ℝ) (z : sphericalMilnorFiber f ε) :
    ((geometricMonodromyHomeomorph (fun j ↦ (w j : ℝ)) (d : ℝ) hflow ε)^[d] z) = z :=
  congrFun (geometricMonodromyHomeomorph_iterate_eq_id hd hflow ε) z
end SphericalBundle

/-! ### Non-vacuity and nontrivial witnesses on $\mathbb{C}^{n+1}$ -/

section Witnesses
/-- Concrete positive and negative witnesses on nontrivial $\mathbb{C}^2$:
1. For $f(z_0, z_1) = z_0^2 + z_1^2$ on $\mathbb{C}^2$, $\varepsilon = 1$ is a regular Milnor
   radius (`IsRegularMilnorRadius`) and the spherical Milnor fiber
   $F_1^{\mathrm{sph}} = \phi^{-1}(1)$ is `Nontrivial` (containing $(1, 0)$ and $(-1, 0)$).
2. Conversely, the non-isolated singularity $g(z_0, z_1) = z_0^2$ fails `IsRegularMilnorRadius` at
   $\varepsilon = 1$ because $(0, 1) \in g^{-1}(0) \cap S_1$ is a critical point. -/
theorem exists_regularMilnorRadius_and_sphericalFiber_witnesses :
    (∃ f : EuclideanSpace ℂ (Fin 2) → ℂ,
      IsRegularMilnorRadius Set.univ f 1 ∧
      Nontrivial (sphericalMilnorFiber f 1)) ∧
    (∃ g : EuclideanSpace ℂ (Fin 2) → ℂ, ¬ IsRegularMilnorRadius Set.univ g 1) := by
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ MvPolynomial.eval z P
  refine ⟨⟨f, ?_, ?_⟩, ⟨fun z ↦ z 0 ^ 2, ?_⟩⟩
  · have hwh : P.IsWeightedHomogeneous (fun _ ↦ 1) 2 := by
      refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
      · exact (MvPolynomial.isWeightedHomogeneous_X ℂ (fun _ : Fin 2 ↦ 1) 0).pow 2
      · exact (MvPolynomial.isWeightedHomogeneous_X ℂ (fun _ : Fin 2 ↦ 1) 1).pow 2
    refine isRegularMilnorRadius_weightedHomogeneous_mvPolynomial
      hwh (fun _ ↦ le_rfl) zero_lt_one ?_
    ext z
    simp only [Set.mem_inter_iff, mem_criticalLocus_iff, Set.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff, mem_sphere_zero_iff_norm,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hgrad, -⟩ hnorm
    have hz0 : z = 0 := by
      ext j
      have hj : MvPolynomial.eval z (MvPolynomial.pderiv j P) = 0 := by
        rw [← complexGradient_eval_mvPolynomial P z j, hgrad]; rfl
      fin_cases j
      · have hj' : (2 : ℂ) * z 0 = 0 := by simpa [P] using hj
        exact (mul_eq_zero.mp hj').resolve_left (by norm_num)
      · have hj' : (2 : ℂ) * z 1 = 0 := by simpa [P] using hj
        exact (mul_eq_zero.mp hj').resolve_left (by norm_num)
    rw [hz0, norm_zero] at hnorm
    norm_num at hnorm
  · let zPos : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let zNeg : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (-1)
    have hfPos : f zPos = 1 := by simp [f, P, zPos]
    have hfNeg : f zNeg = 1 := by simp [f, P, zNeg]
    have hmPos : zPos ∈ sphericalComplement f 1 := by
      rw [mem_sphericalComplement_iff, hfPos]; simp [zPos]
    have hmNeg : zNeg ∈ sphericalComplement f 1 := by
      rw [mem_sphericalComplement_iff, hfNeg]; simp [zNeg]
    have hsPos : sphericalMilnorMap f 1 ⟨zPos, hmPos⟩ = 1 := by
      apply Circle.ext; simp [hfPos]
    have hsNeg : sphericalMilnorMap f 1 ⟨zNeg, hmNeg⟩ = 1 := by
      apply Circle.ext; simp [hfNeg]
    refine ⟨⟨⟨⟨zPos, hmPos⟩, hsPos⟩, ⟨⟨zNeg, hmNeg⟩, hsNeg⟩, fun h ↦ ?_⟩⟩
    have hc := congrArg (fun w : sphericalMilnorFiber f 1 ↦ (w.1.1 0).re) h
    simp only [zPos, zNeg, PiLp.single_apply, ↓reduceIte, Complex.one_re, Complex.neg_re] at hc
    norm_num at hc
  · rw [isRegularMilnorRadius_iff]
    rintro ⟨_, _, hreg⟩
    let P₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2
    have hg_eq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ 2) =
        fun z : EuclideanSpace ℂ (Fin 2) ↦ MvPolynomial.eval z P₀ := by
      funext z; simp [P₀]
    let z₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hz₀_val : z₀ 0 ^ 2 = 0 := by simp [z₀]
    have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀]
    refine hreg z₀ hz₀_val hz₀_norm 0 ?_
    rw [zero_smul, hg_eq]
    ext j
    rw [complexGradient_eval_mvPolynomial, PiLp.zero_apply]
    fin_cases j <;> simp [P₀, z₀]
end Witnesses
end MilnorFibration
