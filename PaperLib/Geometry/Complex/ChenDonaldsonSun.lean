/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.FanoKStability.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import Mathlib.Algebra.Lie.Classical

import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy
import PaperLib.Geometry.Complex.MatsushimaProof
import PaperLib.Meta.Megatheorem
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic

/-!
# Chen–Donaldson–Sun Theorem and Matsushima Reductivity

Canonical pillar module for the Matsushima–Lichnerowicz reductivity theorem (proved unconditionally
under standard Lean axioms in `PaperLib.Geometry.Complex.MatsushimaProof`) and the
Fano Yau–Tian–Donaldson correspondence (Chen–Donaldson–Sun 2015, Tian 2015, Berman 2016), together
with `@[megatheorem_corollary]` consequences and unconditional base cases and hypothesis-sharpness
counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on
`OnePoint ℂ` ($\mathbb{CP}^1$), `GaussianComplexTorus`, $\mathbb{CP}^2$,
$\mathrm{Bl}_p \mathbb{CP}^2$, and $\mathfrak{sl}_2(\mathbb{C})$.

## Main definitions

- `PaperLib.Geometry.Complex.blP2AutLieAlgebra`: parabolic stabilizer of $[1:0:0] \in \mathbb{CP}^2$
  inside $\mathfrak{sl}_3(\mathbb{C})$, modeling the holomorphic vector field Lie algebra of
  $\mathrm{Bl}_p \mathbb{CP}^2$.
- `PaperLib.Geometry.Complex.blP2UnipotentRadical`: $2$-dimensional non-central abelian ideal of
  `PaperLib.Geometry.Complex.blP2AutLieAlgebra`.
- `PaperLib.Geometry.Complex.sl2CartanSubalgebra`: $1$-dimensional diagonal Cartan subalgebra
  $\mathfrak{h} \subset \mathfrak{sl}_2(\mathbb{C})$.
- `PaperLib.Geometry.Complex.p2AnticanonicalWeights`: equivariant anticanonical weight distribution
  on $(\mathbb{CP}^2, \mathcal{O}(3m))$ for the diagonal $\mathbb{C}^*$-action of weight `k`.
- `PaperLib.Geometry.Complex.blP2AnticanonicalWeights`: equivariant anticanonical weight
  distribution on $\mathrm{Bl}_p \mathbb{CP}^2$ (`-K = 3H - E`).
- `PaperLib.Geometry.Complex.blP2AnticanonicalTriples`: pair of opposite $\mathbb{C}^*$-action
  asymptotic weight triples on $\mathrm{Bl}_p \mathbb{CP}^2$.

## Main results

- `PaperLib.Geometry.Complex.matsushima_isReductive_realHolomorphicFields`:
  Matsushima–Lichnerowicz reductivity theorem (proved unconditionally under standard Lean axioms).
- `PaperLib.Geometry.Complex.chenDonaldsonSun_exists_kahlerEinstein_iff_isKPolystableFano`: Fano
  Yau–Tian–Donaldson correspondence (`megatheorem`; Chen–Donaldson–Sun 2015, Tian 2015, Berman
  2016).
- `@[megatheorem_corollary]` consequences:
  `PaperLib.Geometry.Complex.chenDonaldsonSun_exists_pos_kahlerEinstein_iff_isKPolystableFano`,
  `PaperLib.Geometry.Complex.isKPolystableFano_of_isKahlerEinstein_pos`,
  `PaperLib.Geometry.Complex.isKSemistableFano_of_isKahlerEinstein_pos`,
  `PaperLib.Geometry.Complex.isReductive_realHolomorphicFields_of_isKPolystableFano`,
  `PaperLib.Geometry.Complex.not_isKPolystableFano_of_not_isReductive`,
  `PaperLib.Geometry.Complex.not_exists_kahlerEinstein_of_neg_donaldsonFutaki`,
  `PaperLib.Geometry.Complex.isKPolystableFano_onePoint`.
- Unconditional base cases and sharpness witnesses (under standard Lean axioms):
  `PaperLib.Geometry.Complex.isFanoManifold_onePoint`,
  `PaperLib.Geometry.Complex.futakiFunctional_canonicalFano_eq_zero`,
  `PaperLib.Geometry.Complex.not_isFanoManifold_gaussianComplexTorus`,
  `PaperLib.Geometry.Complex.blP2AutLieAlgebra_def`,
  `PaperLib.Geometry.Complex.blP2UnipotentRadical_def`,
  `PaperLib.Geometry.Complex.not_isReductive_blP2AutLieAlgebra`,
  `PaperLib.Geometry.Complex.sl2CartanSubalgebra_def`,
  `PaperLib.Geometry.Complex.isReductive_sl2CartanSubalgebra`,
  `PaperLib.Geometry.Complex.isReductive_sl2_complex`,
  `PaperLib.Geometry.Complex.p2AnticanonicalWeights_def`,
  `PaperLib.Geometry.Complex.two_mul_weightSectionDim_p2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.weightTotal_p2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.hasEquivariantWeightAsymptotics_p2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.donaldsonFutakiInvariant_p2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.blP2AnticanonicalWeights_def`,
  `PaperLib.Geometry.Complex.weightSectionDim_blP2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.three_mul_weightTotal_blP2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.hasEquivariantWeightAsymptotics_blP2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.donaldsonFutakiInvariant_blP2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.hasEquivariantWeightAsymptotics_invert_blP2AnticanonicalWeights`,
  `PaperLib.Geometry.Complex.blP2AnticanonicalTriples_def`,
  `PaperLib.Geometry.Complex.not_isKSemistableOn_blP2AnticanonicalTriples`.

## References

- X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. I:
  Approximation of metrics with cone singularities", *J. Amer. Math. Soc.* **28**, no. 1,
  183–197 (DOI: `10.1090/S0894-0347-2014-00799-2`).
- X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. II:
  Limits with cone angle less than $2\pi$", *J. Amer. Math. Soc.* **28**, no. 1, 199–234
  (DOI: `10.1090/S0894-0347-2014-00800-6`).
- X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. III:
  Limits as cone angle approaches $2\pi$ and completion of the main proof",
  *J. Amer. Math. Soc.* **28**, no. 1, 235–278 (DOI: `10.1090/S0894-0347-2014-00801-8`).
- G. Tian (2015), "K-stability and Kähler–Einstein metrics", *Comm. Pure Appl. Math.* **68**,
  no. 7, 1085–1156 (DOI: `10.1002/cpa.21578`).
- R. J. Berman (2016), "K-polystability of $\mathbb{Q}$-Fano varieties admitting
  Kähler–Einstein metrics", *Invent. Math.* **203**, no. 3, 973–1025
  (DOI: `10.1007/s00222-015-0607-7`).
- Y. Matsushima (1957), "Sur la structure du groupe d'homéomorphismes analytiques d'une certaine
  variété kählérienne", *Nagoya Math. J.* **11**, 145–150 (DOI: `10.1017/S0027763000002026`).
- A. Lichnerowicz (1958), *Géométrie des groupes de transformations*, Dunod, Paris (see also
  *C. R. Acad. Sci. Paris* **244** (1957), 3011–3013).
- G. Székelyhidi (2014), *An Introduction to Extremal Kähler Metrics*, Graduate Studies in
  Mathematics **152**, American Mathematical Society, Providence, RI (DOI: `10.1090/gsm/152`).
- G. Tian (2000), *Canonical Metrics in Kähler Geometry*, Lectures in Mathematics ETH Zürich,
  Birkhäuser, Basel (DOI: `10.1007/978-3-0348-8389-4`).
- A. L. Besse (1987), *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete
  (3) **10**, Springer-Verlag, Berlin (DOI: `10.1007/978-3-540-74311-8`).
-/

public section
noncomputable section

open Bundle MeasureTheory Set TauCeti PaperLib.AlgebraicGeometry PaperLib.LieAlgebra
  PaperLib.SmoothAlmostComplexStructure
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex

/-! ### Part 5: Canonical `megatheorem`s and `@[megatheorem_corollary]` consequences -/

section Megatheorems

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- **Matsushima–Lichnerowicz Reductivity Theorem**:
on a compact connected Hausdorff Kähler–Einstein manifold `(M, σ)` with Einstein constant
`lam : ℝ`, the complex Lie algebra of global holomorphic vector fields
`realHolomorphicFields (ofComplexManifold E M)` is finite-dimensional and reductive.

Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
in `PaperLib.Geometry.Complex.MatsushimaProof`.

Literature references:
- Y. Matsushima (1957), "Sur la structure du groupe d'homéomorphismes analytiques d'une certaine
  variété kählérienne", *Nagoya Math. J.* **11**, 145–150 (DOI: `10.1017/S0027763000002026`) —
  positive-curvature (Fano) Kähler–Einstein case;
- A. Lichnerowicz (1958), *Géométrie des groupes de transformations*, Dunod, Paris (and
  *C. R. Acad. Sci. Paris* **244** (1957), 3011–3013) — extension to constant scalar curvature
  Kähler metrics, covering arbitrary `lam : ℝ`. -/
theorem matsushima_isReductive_realHolomorphicFields
    [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {lam : ℝ}
    (hKE : IsKahlerEinstein hσ lam) :
    FiniteDimensional ℂ
      (realHolomorphicFields (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)) ∧
    PaperLib.LieAlgebra.IsReductive ℂ
      (realHolomorphicFields (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)) :=
  matsushima_isReductive_realHolomorphicFields_proof E M hσ hKE

/-- **Chen–Donaldson–Sun Theorem** (Fano Yau–Tian–Donaldson correspondence):
a compact connected Hausdorff Fano manifold `M` admits a smooth Kähler–Einstein metric with
Einstein constant `1` if and only if `M` is K-polystable for its anticanonical polarization.

Literature references:
- Sufficiency (`IsKPolystableFano E M → ∃ Kähler–Einstein`):
  - X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. I:
    Approximation of metrics with cone singularities", *J. Amer. Math. Soc.* **28**, no. 1,
    183–197 (DOI: `10.1090/S0894-0347-2014-00799-2`), Theorem 1;
  - X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. II:
    Limits with cone angle less than $2\pi$", *J. Amer. Math. Soc.* **28**, no. 1, 199–234
    (DOI: `10.1090/S0894-0347-2014-00800-6`);
  - X. Chen, S. Donaldson, and S. Sun (2015), "Kähler–Einstein metrics on Fano manifolds. III:
    Limits as cone angle approaches $2\pi$ and completion of the main proof",
    *J. Amer. Math. Soc.* **28**, no. 1, 235–278 (DOI: `10.1090/S0894-0347-2014-00801-8`);
  - G. Tian (2015), "K-stability and Kähler–Einstein metrics", *Comm. Pure Appl. Math.* **68**,
    no. 7, 1085–1156 (DOI: `10.1002/cpa.21578`).
- Necessity (`∃ Kähler–Einstein → IsKPolystableFano E M` for all normal pluri-anticanonical test
  configurations):
  - R. J. Berman (2016), "K-polystability of $\mathbb{Q}$-Fano varieties admitting
    Kähler–Einstein metrics", *Invent. Math.* **203**, no. 3, 973–1025
    (DOI: `10.1007/s00222-015-0607-7`), Theorem 1.1. -/
megatheorem chenDonaldsonSun_exists_kahlerEinstein_iff_isKPolystableFano
    (hFano : IsFanoManifold E M) :
    (∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E), IsKahlerEinstein hσ 1) ↔
      IsKPolystableFano E M

/-- CDS equivalence with arbitrary positive Einstein constant `lam > 0`. -/
@[megatheorem_corollary]
theorem chenDonaldsonSun_exists_pos_kahlerEinstein_iff_isKPolystableFano
    (hFano : IsFanoManifold E M) :
    (∃ (lam : ℝ), 0 < lam ∧
        ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E), IsKahlerEinstein hσ lam) ↔
      IsKPolystableFano E M := by
  rw [← chenDonaldsonSun_exists_kahlerEinstein_iff_isKPolystableFano E M hFano]
  refine ⟨fun ⟨lam, hlam, σ, hσ, hKE⟩ ↦ ⟨lam • σ, hσ.smul_of_pos hlam, ?_⟩,
    fun ⟨σ, hσ, hKE⟩ ↦ ⟨1, zero_lt_one, σ, hσ, hKE⟩⟩
  have h := (isKahlerEinstein_smul_of_pos hσ hlam lam).mpr hKE
  rwa [inv_mul_cancel₀ hlam.ne'] at h

/-- Positive-curvature Kähler–Einstein implies Fano K-polystability. -/
@[megatheorem_corollary]
theorem isKPolystableFano_of_isKahlerEinstein_pos [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {lam : ℝ} (hlam : 0 < lam)
    (hKE : IsKahlerEinstein hσ lam) : IsKPolystableFano E M :=
  (chenDonaldsonSun_exists_pos_kahlerEinstein_iff_isKPolystableFano E M
    (isFanoManifold_of_isKahlerEinstein_pos hσ hlam hKE)).mp ⟨lam, hlam, σ, hσ, hKE⟩

/-- Positive-curvature Kähler–Einstein implies Fano K-semistability. -/
@[megatheorem_corollary]
theorem isKSemistableFano_of_isKahlerEinstein_pos [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {lam : ℝ} (hlam : 0 < lam)
    (hKE : IsKahlerEinstein hσ lam) : IsKSemistableFano E M :=
  (isKPolystableFano_of_isKahlerEinstein_pos E M hσ hlam hKE).isKSemistableFano

/-- **CDS + Matsushima**: every K-polystable Fano manifold has finite-dimensional reductive
holomorphic vector field Lie algebra. -/
@[megatheorem_corollary]
theorem isReductive_realHolomorphicFields_of_isKPolystableFano
    (hFano : IsFanoManifold E M) (hK : IsKPolystableFano E M) :
    FiniteDimensional ℂ
      (realHolomorphicFields (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)) ∧
    PaperLib.LieAlgebra.IsReductive ℂ
      (realHolomorphicFields (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)) := by
  have : CompactSpace M := (isFanoManifold_iff E M).mp hFano |>.1
  have : ConnectedSpace M := (isFanoManifold_iff E M).mp hFano |>.2.1
  obtain ⟨σ, hσ, hKE⟩ :=
    (chenDonaldsonSun_exists_kahlerEinstein_iff_isKPolystableFano E M hFano).mpr hK
  exact matsushima_isReductive_realHolomorphicFields E M hσ hKE

/-- **Matsushima obstruction**: non-reductive holomorphic vector fields rule out K-polystability
and all Kähler–Einstein metrics on a Fano manifold. -/
@[megatheorem_corollary]
theorem not_isKPolystableFano_of_not_isReductive (hFano : IsFanoManifold E M)
    (hNR : ¬ PaperLib.LieAlgebra.IsReductive ℂ
      (realHolomorphicFields (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))) :
    ¬ IsKPolystableFano E M ∧
      ∀ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E) (lam : ℝ),
        ¬ IsKahlerEinstein hσ lam := by
  have : CompactSpace M := (isFanoManifold_iff E M).mp hFano |>.1
  have : ConnectedSpace M := (isFanoManifold_iff E M).mp hFano |>.2.1
  exact ⟨fun hK ↦ hNR (isReductive_realHolomorphicFields_of_isKPolystableFano E M hFano hK).2,
    fun σ hσ lam hKE ↦ hNR (matsushima_isReductive_realHolomorphicFields E M hσ hKE).2⟩

/-- **Destabilizing test configuration obstruction**: a normal pluri-anticanonical test
configuration with `DF < 0` rules out K-semistability, K-polystability, and Fano KE metrics. -/
@[megatheorem_corollary]
theorem not_exists_kahlerEinstein_of_neg_donaldsonFutaki (hFano : IsFanoManifold E M)
    {r N : ℕ} {ι : M → TauCeti.ComplexProjectiveSpace N} {w : Fin (N + 1) → ℤ}
    {a₀ a₁ b₀ b₁ ν₁ : ℝ}
    (hTC : IsNormalAnticanonicalTestConfig E M r N ι w)
    (hAsymp : HasEquivariantWeightAsymptotics (Module.finrank ℂ E) a₀ a₁
      (testConfigWeightMap ι w) b₀ b₁ ν₁)
    (hneg : donaldsonFutakiInvariant a₀ a₁ b₀ b₁ < 0) :
    ¬ IsKSemistableFano E M ∧ ¬ IsKPolystableFano E M ∧
      ¬ ∃ (lam : ℝ), 0 < lam ∧
        ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (hσ : σ.IsKahler E), IsKahlerEinstein hσ lam := by
  have hnotKSS : ¬ IsKSemistableFano E M :=
    fun hKSS ↦ not_le_of_gt hneg
      ((isKSemistableFano_iff E M).mp hKSS r N ι w a₀ a₁ b₀ b₁ ν₁ hTC hAsymp)
  have hnotKP : ¬ IsKPolystableFano E M := fun hKP ↦ hnotKSS hKP.isKSemistableFano
  exact ⟨hnotKSS, hnotKP, fun hKE ↦ hnotKP
    ((chenDonaldsonSun_exists_pos_kahlerEinstein_iff_isKPolystableFano E M hFano).mp hKE)⟩

/-- **The Riemann sphere `OnePoint ℂ` is K-polystable** (CDS + `4π • ω_FS`). -/
@[megatheorem_corollary]
theorem isKPolystableFano_onePoint : IsKPolystableFano ℂ (_root_.OnePoint ℂ) :=
  isKPolystableFano_of_isKahlerEinstein_pos ℂ (_root_.OnePoint ℂ)
    (_root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi))
    zero_lt_one PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano

end Megatheorems

/-! ### Part 6: Base cases and sharpness counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- **Base case 1a**: `OnePoint ℂ` ($\mathbb{CP}^1$) is a Fano manifold. -/
theorem isFanoManifold_onePoint : IsFanoManifold ℂ (_root_.OnePoint ℂ) :=
  isFanoManifold_of_isKahlerEinstein_pos
    (_root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi))
    zero_lt_one PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano

/-- **Base case 1b**: on `OnePoint ℂ` with `4π • ω_FS`, `f = 0` is a Ricci potential and the
Futaki functional vanishes identically. -/
theorem futakiFunctional_canonicalFano_eq_zero :
    let hσ := _root_.OnePoint.isKahler_fubiniStudyForm.smul_of_pos
      (by positivity : (0 : ℝ) < 4 * Real.pi)
    IsRicciPotential hσ 0 ∧ ∀ V, futakiFunctional hσ 0 V = 0 :=
  isRicciPotential_zero_and_futakiFunctional_eq_zero _
    PaperLib.Geometry.Complex.OnePoint.isKahlerEinstein_canonicalFano

private theorem gaussianComplexTorus_ricciForm_eq_neg_mextDeriv_interior
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) GaussianComplexTorus} (hσ : σ.IsKahler ℂ)
    {f : GaussianComplexTorus → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y)
    (hrescale : hσ.toContMDiffRiemannianMetric =
      isKahler_gaussianTorusKahlerForm.toContMDiffRiemannianMetric.rescale f hf hf_pos) :
    let o := (complexManifoldOrientation ℂ GaussianComplexTorus).reindex
      (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ)))
    let g₁ := isKahler_gaussianTorusKahlerForm.toContMDiffRiemannianMetric
    let _ : RiemannianBundle (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g₁.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
        (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      Bundle.instIsContMDiffRiemannianBundle g₁
    let φ : GaussianComplexTorus → ℝ := fun y ↦ Real.log (f y) / 2
    hσ.ricciForm.1 = (-1 : ℝ) •
      mextDeriv ((riemannianVolumeForm o).interior (Manifold.mgradient 𝓘(ℝ, ℂ) φ)) := by
  let o := (complexManifoldOrientation ℂ GaussianComplexTorus).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ)))
  let g₁ := isKahler_gaussianTorusKahlerForm.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g₁.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
      (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle g₁
  let φ : GaussianComplexTorus → ℝ := fun y ↦ Real.log (f y) / 2
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ := (hf.log fun y ↦ (hf_pos y).ne').div_const 2
  have hfφ (y : GaussianComplexTorus) : f y = Real.exp (2 * φ y) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (hf_pos y)]
  dsimp only
  rw [mextDeriv_interior_riemannianVolumeForm o
    ((Manifold.contMDiff_mgradient (n := 1) (hφ.of_le (by simp))).mdifferentiable (by simp))]
  funext x
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold ℂ GaussianComplexTorus
  have hscal_eq : f x * hσ.toContMDiffRiemannianMetric.scalarCurvature x =
      -2 * Manifold.laplaceBeltrami 𝓘(ℝ, ℂ) φ x := by
    have hscal0 : g₁.scalarCurvature x = 0 := by
      rw [isKahlerEinstein_gaussianTorusKahlerForm_zero.scalarCurvature_eq, mul_zero]
    rw [hrescale, g₁.scalarCurvature_rescale_of_finrank_eq_two Complex.finrank_real_complex
      hf hf_pos hfφ x, hscal0, zero_sub, mul_inv_cancel_left₀ (hf_pos x).ne']; ring
  let e₁ : TangentSpace 𝓘(ℝ, ℂ) x := (1 : ℂ)
  have he₁_pos : 0 < g₁.inner x e₁ e₁ := g₁.pos x e₁ (one_ne_zero : (1 : ℂ) ≠ 0)
  let c : ℝ := (Real.sqrt (g₁.inner x e₁ e₁))⁻¹
  let vℂ : ℂ := c • (1 : ℂ)
  let v : TangentSpace 𝓘(ℝ, ℂ) x := c • e₁
  have hv_ne : vℂ ≠ 0 := by
    simp [vℂ, Complex.real_smul, c, (Real.sqrt_pos.mpr he₁_pos).ne']
  let cb : Module.Basis (Fin 1) ℂ ℂ :=
    (Module.Basis.singleton (Fin 1) ℂ).unitsSMul fun _ ↦ Units.mk0 vℂ hv_ne
  let rb : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
    cb.complexToReal.reindex (complexRealIndexEquiv 1)
  have hrb0 : rb 0 = v := by
    have h0 : (complexRealIndexEquiv 1).symm 0 = (0, 0) :=
      (complexRealIndexEquiv 1).symm_apply_eq.mpr
        (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))
    change (cb.complexToReal.reindex (complexRealIndexEquiv 1)) 0 = vℂ
    rw [Module.Basis.reindex_apply, h0]
    simp [cb, Module.Basis.unitsSMul_apply]
  have hrb1 : rb 1 = J x v := by
    have h1 : (complexRealIndexEquiv 1).symm 1 = (0, 1) :=
      (complexRealIndexEquiv 1).symm_apply_eq.mpr
        (Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl))
    have hJv : J x v = (Complex.I • vℂ : ℂ) :=
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x vℂ
    change (cb.complexToReal.reindex (complexRealIndexEquiv 1)) 1 = J x v
    rw [Module.Basis.reindex_apply, h1, hJv]
    simp [cb, Module.Basis.unitsSMul_apply]
  have hvv : g₁.inner x v v = 1 := by
    have hsm : g₁.inner x v v = c * (c * g₁.inner x e₁ e₁) := by
      simp only [v, map_smul, smul_apply, smul_eq_mul]
    rw [hsm]; dsimp only [c]
    field_simp [(Real.sqrt_pos.mpr he₁_pos).ne']; exact (Real.sq_sqrt he₁_pos.le).symm
  have hJJ : g₁.inner x (J x v) (J x v) = 1 := by
    dsimp only [g₁] at hvv ⊢
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner] at hvv ⊢
    exact (SmoothTwoForm.invariant_iff.mp isKahler_gaussianTorusKahlerForm.invariant x v
      (J x v)).trans hvv
  have hvJ : g₁.inner x v (J x v) = 0 := by
    dsimp only [g₁]; rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner, J.apply_apply,
      SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_self, neg_zero]
  have horth : Orthonormal ℝ rb := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> change g₁.inner x (rb _) (rb _) = _ <;>
      simp [hrb0, hrb1, hvv, hvJ, hJJ, (g₁.symm x _ _).trans hvJ]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := rb.toOrthonormalBasis horth
  have hori : ob.toBasis.orientation = o.orientationAt x := by
    rw [Module.Basis.toBasis_toOrthonormalBasis, Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    change (cb.complexToReal.reindex (complexRealIndexEquiv 1)).orientation =
      (Orientation.reindex ℝ ℂ (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ))))
        (complexOrientation ℂ)
    rw [← cb.complexOrientation_eq_reindex (Module.finrank_self ℂ).symm,
      Module.Basis.orientation_reindex]
  have hob_eq (i : Fin 2) : ob i = rb i :=
    congrFun (Module.Basis.coe_toOrthonormalBasis rb horth) i
  have hsum_ric : f x * hσ.toContMDiffRiemannianMetric.scalarCurvature x =
      2 * hσ.ricciForm.1 x ob := by
    have h1 := g₁.scalarCurvature_rescale_eq_sum hf hf_pos ob
    rw [← hrescale] at h1
    have h2 : f x * hσ.toContMDiffRiemannianMetric.scalarCurvature x =
        ∑ j : Fin 2, hσ.ricciTensor x (ob j) (ob j) := by
      rw [h1, mul_inv_cancel_left₀ (hf_pos x).ne']
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hσ.ricciTensor_eq_leviCivitaConnection]
    rw [h2, Fin.sum_univ_two, hob_eq 0, hob_eq 1, hrb0, hrb1, hσ.ricciTensor_apply_apply]
    have hpair : (fun i : Fin 2 ↦ ob i) = ![v, J x v] := by
      ext i; fin_cases i <;> simp [hob_eq, hrb0, hrb1]
    have hform : hσ.ricciForm.1 x ob = hσ.ricciTensor x v v := by
      change hσ.ricciForm.1 x (fun i ↦ ob i) = _
      rw [hpair, ← SmoothBundleForm.eval₂_apply, hσ.ricciForm_eval₂, hσ.ricciTensor_apply_apply]
    rw [hform]; ring
  have heval_ob : hσ.ricciForm.1 x ob =
      ((-1 : ℝ) • (Manifold.divergence 𝓘(ℝ, ℂ) (Manifold.mgradient 𝓘(ℝ, ℂ) φ) x •
        riemannianVolumeForm o x)) ob := by
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      riemannianVolumeForm_apply_orthonormal o x ob hori, mul_one, ← Manifold.laplaceBeltrami_def]
    linarith [hscal_eq, hsum_ric]
  ext w
  let L₁ : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→ₗ[ℝ] ℝ := (hσ.ricciForm.1 x).toAlternatingMap
  let L₂ : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    ((-1 : ℝ) • (Manifold.divergence 𝓘(ℝ, ℂ) (Manifold.mgradient 𝓘(ℝ, ℂ) φ) x •
      riemannianVolumeForm o x)).toAlternatingMap
  have hL : L₁ = L₂ := ob.toBasis.ext_alternating fun p hp ↦ by
    have h01 : p 0 ≠ p 1 := fun h ↦ absurd (hp h) (by decide)
    match h0 : p 0, h1 : p 1 with
    | 0, 0 | 1, 1 => exact absurd (h0.trans h1.symm) h01
    | 0, 1 =>
      have hp_id : p = id := by ext i; fin_cases i <;> simp [h0, h1]
      subst hp_id; exact heval_ob
    | 1, 0 =>
      have hsw : (fun i : Fin 2 ↦ ob.toBasis (p i)) = ob ∘ Equiv.swap 0 1 := by
        ext i; fin_cases i <;> simp [h0, h1]
      change L₁ (fun i ↦ ob.toBasis (p i)) = L₂ (fun i ↦ ob.toBasis (p i))
      rw [hsw, L₁.map_perm, L₂.map_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp only [Units.neg_smul, one_smul]; exact congrArg (- ·) heval_ob
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ L w) hL

/-- **Base case 2 (Fano sharpness)**: the flat elliptic curve `GaussianComplexTorus` is NOT Fano
(`∫ ρ_σ = 0` for every Kähler form `σ`, whereas `∫ σ > 0`). -/
theorem not_isFanoManifold_gaussianComplexTorus : ¬ IsFanoManifold ℂ GaussianComplexTorus := by
  intro hFano
  obtain ⟨_, _, σ, hσ, hF⟩ := (isFanoManifold_iff ℂ GaussianComplexTorus).mp hFano
  let o := (complexManifoldOrientation ℂ GaussianComplexTorus).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ)))
  let ρc : closedForms 𝓘(ℝ, ℂ) GaussianComplexTorus 2 :=
    ⟨hσ.ricciForm, (mem_closedForms 𝓘(ℝ, ℂ) _).mpr
      ((SmoothForm.isClosed_def _).mp hσ.isClosed_ricciForm)⟩
  let σc : closedForms 𝓘(ℝ, ℂ) GaussianComplexTorus 2 :=
    ⟨σ, (mem_closedForms 𝓘(ℝ, ℂ) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩
  let hsub : closedForms 𝓘(ℝ, ℂ) GaussianComplexTorus 2 :=
    ⟨hσ.ricciForm - σ, Submodule.sub_mem _ ρc.2 σc.2⟩
  have hdiff : deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 hsub = 0 := by
    have h1 : deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 ρc = deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 σc := by
      rwa [← hσ.ricciClass_def]
    have hadd : ρc = hsub + σc := by ext1; exact (sub_add_cancel _ _).symm
    have hmk := congrArg (deRhamCohomology.mk 𝓘(ℝ, ℂ) 2) hadd
    rw [(deRhamCohomology.mk 𝓘(ℝ, ℂ) 2).map_add hsub σc, h1] at hmk
    exact add_eq_right.mp hmk.symm
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range] at hdiff
  obtain ⟨α, hα⟩ := hdiff
  have hstokes_diff : integralTopForm o (hσ.ricciForm - σ).1 = 0 := by
    have hα' : (hσ.ricciForm - σ).1 = mextDeriv α.1 := by
      rw [← mextDerivₗ_apply 𝓘(ℝ, ℂ) 1 α]
      exact congrArg (fun f : SmoothForm 𝓘(ℝ, ℂ) GaussianComplexTorus ℝ 2 ↦ f.1) hα.symm
    rw [hα']
    exact integralTopForm_mextDeriv_eq_zero o (α.isSmoothForm.of_le (by simp))
      (IsClosed.isCompact (isClosed_tsupport _))
  have hint_eq : integralTopForm o hσ.ricciForm.1 = integralTopForm o σ.1 := by
    have hsub : (hσ.ricciForm - σ).1 = hσ.ricciForm.1 + ((-1 : ℝ) • σ).1 := by
      ext x v; simp [sub_eq_add_neg]
    rw [hsub, integralTopForm_add_of_compactSpace o (hσ.ricciForm.isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • σ).isSmoothForm.of_le (by simp))] at hstokes_diff
    change integralTopForm o hσ.ricciForm.1 + integralTopForm o ((-1 : ℝ) • σ.1) = 0 at hstokes_diff
    rw [integralTopForm_smul] at hstokes_diff; linarith
  have hσ_pos : 0 < integralTopForm o σ.1 := by
    have hvol := hσ.mongeAmpereVolume_pos (Module.finrank_self ℂ) le_rfl
    rwa [SmoothForm.wedgePow_one_twoForm] at hvol
  let g₁ := isKahler_gaussianTorusKahlerForm.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g₁.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
      (fun x : GaussianComplexTorus ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle g₁
  obtain ⟨f, hf, hf_pos, hrescale⟩ := exists_rescale_eq_of_finrank_eq_one
    (Module.finrank_self ℂ) isKahler_gaussianTorusKahlerForm hσ
  let φ : GaussianComplexTorus → ℝ := fun y ↦ Real.log (f y) / 2
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ := (hf.log fun y ↦ (hf_pos y).ne').div_const 2
  have hricci_eq := gaussianComplexTorus_ricciForm_eq_neg_mextDeriv_interior hσ hf hf_pos hrescale
  have hricci_zero : integralTopForm o hσ.ricciForm.1 = 0 := by
    rw [hricci_eq, integralTopForm_smul, integralTopForm_mextDeriv_eq_zero o
      ((isSmoothForm_riemannianVolumeForm (n := 1) o).interior
        (Manifold.contMDiff_mgradient (n := 1) (hφ.of_le (by simp))))
      (IsClosed.isCompact (isClosed_tsupport _)), mul_zero]
  linarith

/-- Lie algebra of holomorphic vector fields of $\mathrm{Bl}_p \mathbb{CP}^2$, realized as the
stabilizer of $[1:0:0] \in \mathbb{CP}^2$ inside $\mathfrak{sl}_3(\mathbb{C})$. -/
def blP2AutLieAlgebra : LieSubalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) where
  carrier := { A | A.1 1 0 = 0 ∧ A.1 2 0 = 0 }
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
  lie_mem' {A B} hA hB := ⟨by
      rw [LieAlgebra.SpecialLinear.sl_bracket (Fin 3) ℂ]
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA.1, hA.2, hB.1, hB.2],
    by
      rw [LieAlgebra.SpecialLinear.sl_bracket (Fin 3) ℂ]
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA.1, hA.2, hB.1, hB.2]⟩

/-- Membership characterization for `PaperLib.Geometry.Complex.blP2AutLieAlgebra`. -/
theorem blP2AutLieAlgebra_def (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) :
    A ∈ blP2AutLieAlgebra ↔ A.1 1 0 = 0 ∧ A.1 2 0 = 0 :=
  Iff.rfl

/-- The 2-dimensional abelian unipotent radical of `blP2AutLieAlgebra`. -/
def blP2UnipotentRadical : LieIdeal ℂ blP2AutLieAlgebra where
  carrier := { A | A.1.1 0 0 = 0 ∧ A.1.1 1 1 = 0 ∧ A.1.1 1 2 = 0 ∧
      A.1.1 2 1 = 0 ∧ A.1.1 2 2 = 0 }
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1],
    by simp [hA.2.2.1, hB.2.2.1], by simp [hA.2.2.2.1, hB.2.2.2.1],
    by simp [hA.2.2.2.2, hB.2.2.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2.1],
    by simp [hA.2.2.2.1], by simp [hA.2.2.2.2]⟩
  lie_mem {X Y} hY := by
    have hX := X.2; have hY0 := Y.2
    have hbr : (⁅X, Y⁆ : blP2AutLieAlgebra).1.1 = X.1.1 * Y.1.1 - Y.1.1 * X.1.1 :=
      LieAlgebra.SpecialLinear.sl_bracket (Fin 3) ℂ X.1 Y.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hbr]
        simp [Matrix.mul_apply, Fin.sum_univ_three,
          hX.1, hX.2, hY0.1, hY0.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2]

/-- Membership characterization for `PaperLib.Geometry.Complex.blP2UnipotentRadical`. -/
theorem blP2UnipotentRadical_def (A : blP2AutLieAlgebra) :
    A ∈ blP2UnipotentRadical ↔
      A.1.1 0 0 = 0 ∧ A.1.1 1 1 = 0 ∧ A.1.1 1 2 = 0 ∧ A.1.1 2 1 = 0 ∧ A.1.1 2 2 = 0 :=
  Iff.rfl

/-- **Sharpness counterexample (Matsushima non-reductivity)**: the automorphism Lie algebra of
$\mathrm{Bl}_p \mathbb{CP}^2$ is NOT reductive. -/
theorem not_isReductive_blP2AutLieAlgebra :
    ¬ PaperLib.LieAlgebra.IsReductive ℂ blP2AutLieAlgebra := by
  have hAb : IsLieAbelian blP2UnipotentRadical := ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ Subtype.ext <|
    Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
      have hA0 := A.2; have hB0 := B.2
      have hbr : (⁅A, B⁆ : blP2AutLieAlgebra).1.1 = A.1.1 * B.1.1 - B.1.1 * A.1.1 :=
        LieAlgebra.SpecialLinear.sl_bracket (Fin 3) ℂ A.1 B.1
      change (⁅A, B⁆ : blP2AutLieAlgebra).1.1 i j = 0
      rw [hbr]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA0.1,
          hA0.2, hB0.1, hB0.2, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hB.1, hB.2.1,
          hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2]⟩
  let H : blP2AutLieAlgebra :=
    ⟨LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 3) 1 1 +
        LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 3) 2 1,
      ⟨by simp, by simp⟩⟩
  let N : blP2AutLieAlgebra :=
    ⟨LieAlgebra.SpecialLinear.single (0 : Fin 3) 1 (by decide) 1, ⟨by simp, by simp⟩⟩
  have hN : N ∈ blP2UnipotentRadical := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [N]
  have hHN : ⁅H, N⁆ ≠ 0 := fun h0 ↦ by
    have h01 := congrArg (fun M : blP2AutLieAlgebra ↦ M.1.1 0 1) h0
    have hbr : (⁅H, N⁆ : blP2AutLieAlgebra).1.1 = H.1.1 * N.1.1 - N.1.1 * H.1.1 :=
      LieAlgebra.SpecialLinear.sl_bracket (Fin 3) ℂ H.1 N.1
    rw [hbr] at h01
    simp [H, N, Matrix.mul_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  exact PaperLib.LieAlgebra.not_isReductive_of_exists_abelian_ideal_noncentral
    blP2UnipotentRadical hN hHN

/-- The 1-dimensional diagonal Cartan subalgebra `𝔥 ⊂ sl(2, ℂ)` (isomorphic to `ℂ`, the Lie
algebra of holomorphic vector fields on a complex elliptic curve). -/
def sl2CartanSubalgebra : LieSubalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  carrier := { A | A.1 0 1 = 0 ∧ A.1 1 0 = 0 }
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
  lie_mem' {A B} hA hB := ⟨by
      rw [LieAlgebra.SpecialLinear.sl_bracket (Fin 2) ℂ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB.1],
    by
      rw [LieAlgebra.SpecialLinear.sl_bracket (Fin 2) ℂ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2, hB.2]⟩

/-- Membership characterization for `PaperLib.Geometry.Complex.sl2CartanSubalgebra`. -/
theorem sl2CartanSubalgebra_def (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    A ∈ sl2CartanSubalgebra ↔ A.1 0 1 = 0 ∧ A.1 1 0 = 0 :=
  Iff.rfl

/-- **Reductive witness 1 (complex torus)**: the 1-dimensional Cartan subalgebra `𝔥 ≅ ℂ` is a
reductive abelian complex Lie algebra. -/
theorem isReductive_sl2CartanSubalgebra :
    PaperLib.LieAlgebra.IsReductive ℂ sl2CartanSubalgebra := by
  have : IsLieAbelian sl2CartanSubalgebra := ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ Subtype.ext <| Subtype.ext <|
    Matrix.ext fun i j ↦ by
      have hbr : (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).1 = A.1 * B.1 - B.1 * A.1 :=
        LieAlgebra.SpecialLinear.sl_bracket (Fin 2) ℂ A B
      change (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).1 i j = 0
      rw [hbr]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2, mul_comm]⟩
  exact PaperLib.LieAlgebra.isReductive_of_isLieAbelian ℂ sl2CartanSubalgebra

/-- **Reductive witness 2 (`ℙ¹` automorphism Lie algebra)**: `sl(2, ℂ)` is reductive. -/
theorem isReductive_sl2_complex :
    PaperLib.LieAlgebra.IsReductive ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  have htriv : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]; intro I hAb
    let E := LieAlgebra.SpecialLinear.single (R := ℂ) (0 : Fin 2) 1 (by decide) 1
    let F := LieAlgebra.SpecialLinear.single (R := ℂ) (1 : Fin 2) 0 (by decide) 1
    rw [eq_bot_iff]; intro X hX; rw [LieSubmodule.mem_bot]
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have h : X.1.trace = 0 := X.2
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    have hbr (A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
        (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).1 = A.1 * B.1 - B.1 * A.1 :=
      LieAlgebra.SpecialLinear.sl_bracket (Fin 2) ℂ A B
    have hEX : ⁅E, X⁆ ∈ I := I.lie_mem hX
    have hEEX : ⁅E, ⁅E, X⁆⁆ ∈ I := I.lie_mem hEX
    have hFEEX : ⁅F, ⁅E, ⁅E, X⁆⁆⁆ ∈ I := I.lie_mem hEEX
    have hc : X.1 1 0 = 0 := by
      have h01 := congrArg (fun M : I ↦ M.1.1 0 1) (hAb.trivial ⟨⁅E, ⁅E, X⁆⁆, hEEX⟩
        ⟨⁅F, ⁅E, ⁅E, X⁆⁆⁆, hFEEX⟩)
      change (⁅⁅E, ⁅E, X⁆⁆, ⁅F, ⁅E, ⁅E, X⁆⁆⁆⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).1 0 1 = 0
        at h01
      simp only [hbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, F,
        LieAlgebra.SpecialLinear.val_single, Matrix.single] at h01
      norm_num at h01
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (show 8 * (X.1 1 0) ^ 2 = 0 by
        linear_combination h01)).resolve_left (by norm_num))
    have hFFX : ⁅F, ⁅F, X⁆⁆ ∈ I := I.lie_mem (I.lie_mem hX)
    have hEFFX : ⁅E, ⁅F, ⁅F, X⁆⁆⁆ ∈ I := I.lie_mem hFFX
    have hb : X.1 0 1 = 0 := by
      have h10 := congrArg (fun M : I ↦ M.1.1 1 0) (hAb.trivial ⟨⁅F, ⁅F, X⁆⁆, hFFX⟩
        ⟨⁅E, ⁅F, ⁅F, X⁆⁆⁆, hEFFX⟩)
      change (⁅⁅F, ⁅F, X⁆⁆, ⁅E, ⁅F, ⁅F, X⁆⁆⁆⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).1 1 0 = 0
        at h10
      simp only [hbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, F,
        LieAlgebra.SpecialLinear.val_single, Matrix.single] at h10
      norm_num at h10
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (show 8 * (X.1 0 1) ^ 2 = 0 by
        linear_combination h10)).resolve_left (by norm_num))
    have ha : X.1 0 0 = 0 := by
      have h01 := congrArg (fun M : I ↦ M.1.1 0 1) (hAb.trivial ⟨X, hX⟩ ⟨⁅E, X⁆, hEX⟩)
      change (⁅X, ⁅E, X⁆⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).1 0 1 = 0 at h01
      simp only [hbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E,
        LieAlgebra.SpecialLinear.val_single, Matrix.single, hb, hc] at h01
      norm_num at h01
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (show -4 * (X.1 0 0) ^ 2 = 0 by
        linear_combination h01 + (X.1 1 1 - 3 * X.1 0 0) * htr)).resolve_left (by norm_num))
    exact Subtype.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]; linear_combination htr - ha
  exact PaperLib.LieAlgebra.isReductive_of_hasTrivialRadical ℂ _

end BaseCasesAndSharpness

section P2AndBlP2Weights

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ s ∈ Finset.range n, (s + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma two_mul_sum_range_succ_int (n : ℕ) :
    2 * ∑ s ∈ Finset.range n, ((s : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by
  exact_mod_cast two_mul_sum_range_succ n

private lemma three_mul_sum_range_mul_succ_int (n : ℕ) :
    3 * ∑ s ∈ Finset.range n, (s : ℤ) * ((s : ℤ) + 1) =
      ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma icc_eq_range_sdiff {a b : ℕ} :
    Finset.Icc a b = Finset.range (b + 1) \ Finset.range a := by
  ext s; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega

/-- Equivariant anticanonical weight distribution on $(\mathbb{CP}^2, \mathcal{O}(3m))$ for the
diagonal $\mathbb{C}^*$-action of weight `k`. -/
def p2AnticanonicalWeights (k : ℤ) (m : ℕ) : ℤ →₀ ℕ :=
  ∑ s ∈ Finset.range (3 * m + 1), Finsupp.single (k * ((s : ℤ) - 2 * (m : ℤ))) (s + 1)

/-- Definitional unfolding of `PaperLib.Geometry.Complex.p2AnticanonicalWeights`. -/
theorem p2AnticanonicalWeights_def (k : ℤ) (m : ℕ) :
    p2AnticanonicalWeights k m =
      ∑ s ∈ Finset.range (3 * m + 1), Finsupp.single (k * ((s : ℤ) - 2 * (m : ℤ))) (s + 1) := by
  unfold p2AnticanonicalWeights
  rfl

/-- Section dimension of `p2AnticanonicalWeights k m`: `2 N(m) = (3m + 1)(3m + 2)`. -/
theorem two_mul_weightSectionDim_p2AnticanonicalWeights (k : ℤ) (m : ℕ) :
    2 * weightSectionDim (p2AnticanonicalWeights k m) = (3 * m + 1) * (3 * m + 2) := by
  rw [p2AnticanonicalWeights_def, weightSectionDim_def, ← Finsupp.sum_finsetSum_index
    (by intro _; rfl) (by intro _ _ _; rfl)]
  simp only [Finsupp.sum_single_index]; exact two_mul_sum_range_succ (3 * m + 1)

/-- Total weight of `p2AnticanonicalWeights k m` vanishes identically (`Ω(m) = 0`). -/
theorem weightTotal_p2AnticanonicalWeights (k : ℤ) (m : ℕ) :
    weightTotal (p2AnticanonicalWeights k m) = 0 := by
  rw [p2AnticanonicalWeights_def, weightTotal_def, ← Finsupp.sum_finsetSum_index
    (by intro _; simp) (by intro _ _ _; push_cast; ring)]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (by simp)]
  have h0 : ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)) * ((s : ℤ) + 1) = 0 := by
    have hs : ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)) * ((s : ℤ) + 1) =
        (∑ s ∈ Finset.range (3 * m + 1), (s : ℤ) * ((s : ℤ) + 1)) -
          2 * (m : ℤ) * ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have h1 := three_mul_sum_range_mul_succ_int (3 * m + 1)
    have h2 := two_mul_sum_range_succ_int (3 * m + 1); push_cast at h1 h2
    have h6 : 6 * ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)) * ((s : ℤ) + 1) = 0 := by
      rw [hs]; linear_combination 2 * h1 - 6 * (m : ℤ) * h2
    linarith
  calc ∑ s ∈ Finset.range (3 * m + 1), k * ((s : ℤ) - 2 * (m : ℤ)) * ((s + 1 : ℕ) : ℤ)
      = k * ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)) * ((s : ℤ) + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    _ = 0 := by rw [h0, mul_zero]

/-- **Base case 3 ($\mathbb{CP}^2$ anticanonical asymptotics)**: `p2AnticanonicalWeights k` has
asymptotics `(n, a₀, a₁, b₀, b₁, ν₁) = (2, 9/2, 9/2, 0, 0, 16/27 · |k|)` with `DF = 0`. -/
theorem hasEquivariantWeightAsymptotics_p2AnticanonicalWeights (k : ℤ) :
    HasEquivariantWeightAsymptotics 2 (9 / 2) (9 / 2) (p2AnticanonicalWeights k)
      0 0 (16 / 27 * |(k : ℝ)|) := by
  have hL1 (m : ℕ) : 6 * weightCenteredL1 (p2AnticanonicalWeights k m) =
      k.natAbs * (3 * m + 1) * (3 * m + 2) * (4 * m * (m + 1) * (2 * m + 1)) := by
    have hsumL1 : weightCenteredL1 (p2AnticanonicalWeights k m) =
        ∑ s ∈ Finset.range (3 * m + 1),
          (k * ((s : ℤ) - 2 * (m : ℤ)) *
            (weightSectionDim (p2AnticanonicalWeights k m) : ℤ)).natAbs * (s + 1) := by
      rw [weightCenteredL1_def, weightTotal_p2AnticanonicalWeights]; simp only [sub_zero]
      let N := weightSectionDim (p2AnticanonicalWeights k m)
      change (p2AnticanonicalWeights k m).sum (fun w d ↦ (w * (N : ℤ)).natAbs * d) = _
      rw [p2AnticanonicalWeights_def, ← Finsupp.sum_finsetSum_index
        (by intro _; simp) (by intro _ _ _; ring)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (by simp)
    rw [hsumL1]
    have hfactor : ∑ s ∈ Finset.range (3 * m + 1),
        (k * ((s : ℤ) - 2 * (m : ℤ)) * (weightSectionDim (p2AnticanonicalWeights k m) : ℤ)).natAbs *
          (s + 1) = k.natAbs * weightSectionDim (p2AnticanonicalWeights k m) *
          ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)).natAbs * (s + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; ring
    have hsplit : 3 * (∑ s ∈ Finset.range (3 * m + 1),
          ((s : ℤ) - 2 * (m : ℤ)).natAbs * (s + 1) : ℤ) =
        4 * (m : ℤ) * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by
      rw [show 3 * m + 1 = 2 * m + (m + 1) by omega, Finset.sum_range_add]; push_cast
      have hL : ∑ s ∈ Finset.range (2 * m), |(s : ℤ) - 2 * (m : ℤ)| * ((s : ℤ) + 1) =
          2 * (m : ℤ) * (∑ s ∈ Finset.range (2 * m), ((s : ℤ) + 1)) -
            ∑ s ∈ Finset.range (2 * m), (s : ℤ) * ((s : ℤ) + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s hs ↦ by
          have := Finset.mem_range.mp hs; rw [abs_of_nonpos (by omega)]; ring
      have hR : ∑ t ∈ Finset.range (m + 1),
            |2 * (m : ℤ) + (t : ℤ) - 2 * (m : ℤ)| * (2 * (m : ℤ) + (t : ℤ) + 1) =
          (∑ t ∈ Finset.range (m + 1), (t : ℤ) * ((t : ℤ) + 1)) +
            2 * (m : ℤ) * ((∑ t ∈ Finset.range (m + 1), ((t : ℤ) + 1)) - ((m : ℤ) + 1)) := by
        have h1 : ∑ t ∈ Finset.range (m + 1), ((t : ℤ) + 1) - ((m : ℤ) + 1) =
            ∑ t ∈ Finset.range (m + 1), (t : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]; ring
        rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [show 2 * (m : ℤ) + (t : ℤ) - 2 * (m : ℤ) = (t : ℤ) by ring,
            abs_of_nonneg (Nat.cast_nonneg t)]; ring
      have hL1' := two_mul_sum_range_succ_int (2 * m)
      have hL2' := three_mul_sum_range_mul_succ_int (2 * m)
      have hR1' := two_mul_sum_range_succ_int (m + 1)
      have hR2' := three_mul_sum_range_mul_succ_int (m + 1)
      push_cast at hL1' hL2' hR1' hR2'; rw [hL, hR]
      have h6 : 6 * (2 * (m : ℤ) * ∑ s ∈ Finset.range (2 * m), ((s : ℤ) + 1) -
          ∑ s ∈ Finset.range (2 * m), (s : ℤ) * ((s : ℤ) + 1) +
          (∑ t ∈ Finset.range (m + 1), (t : ℤ) * ((t : ℤ) + 1) +
            2 * (m : ℤ) * (∑ t ∈ Finset.range (m + 1), ((t : ℤ) + 1) - ((m : ℤ) + 1)))) =
          8 * (m : ℤ) * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by
        linear_combination 6 * (m : ℤ) * hL1' - 2 * hL2' + 2 * hR2' + 6 * (m : ℤ) * hR1'
      linarith
    have hsplitN : 3 * ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)).natAbs * (s + 1) =
        4 * m * (m + 1) * (2 * m + 1) := by exact_mod_cast hsplit
    rw [hfactor]
    calc 6 * (k.natAbs * weightSectionDim (p2AnticanonicalWeights k m) *
            ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)).natAbs * (s + 1))
        = k.natAbs * (2 * weightSectionDim (p2AnticanonicalWeights k m)) *
            (3 * ∑ s ∈ Finset.range (3 * m + 1), ((s : ℤ) - 2 * (m : ℤ)).natAbs * (s + 1)) := by
          ring
      _ = _ := by rw [two_mul_weightSectionDim_p2AnticanonicalWeights, hsplitN]; ring
  rw [hasEquivariantWeightAsymptotics_iff]
  refine ⟨by norm_num, by norm_num, 1, by norm_num, 0, le_rfl, 70 * |(k : ℝ)|,
    mul_nonneg (by norm_num) (abs_nonneg _), 1, le_rfl, fun m hm ↦ ⟨?_, ?_, ?_⟩⟩
  · have h : (2 * weightSectionDim (p2AnticanonicalWeights k m) : ℝ) =
        ((3 * m + 1) * (3 * m + 2) : ℕ) := by
      exact_mod_cast two_mul_weightSectionDim_p2AnticanonicalWeights k m
    have hN : (weightSectionDim (p2AnticanonicalWeights k m) : ℝ) =
        ((3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2)) / 2 := by push_cast at h; linarith
    rw [hN, show ((3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2)) / 2 -
        (9 / 2 * (m : ℝ) ^ 2 + 9 / 2 * (m : ℝ) ^ 1) = 1 by ring]; norm_num
  · rw [weightTotal_p2AnticanonicalWeights]; simp
  · have h : (6 * weightCenteredL1 (p2AnticanonicalWeights k m) : ℝ) =
        (k.natAbs * (3 * m + 1) * (3 * m + 2) * (4 * m * (m + 1) * (2 * m + 1)) : ℕ) := by
      exact_mod_cast hL1 m
    have habs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    have hL : (weightCenteredL1 (p2AnticanonicalWeights k m) : ℝ) =
        |(k : ℝ)| * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) *
          (4 * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) / 6 := by
      push_cast at h; rw [habs] at h; linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    rw [hL, show |(k : ℝ)| * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) *
        (4 * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) / 6 -
        16 / 27 * |(k : ℝ)| * (9 / 2) ^ 2 * (m : ℝ) ^ (2 * 2 + 1) =
        |(k : ℝ)| * (30 * (m : ℝ) ^ 4 + 80 / 3 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 +
          4 / 3 * (m : ℝ)) by ring, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
    have h12 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h23 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
    have h34 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by nlinarith
    have hpoly : 30 * (m : ℝ) ^ 4 + 80 / 3 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 + 4 / 3 * (m : ℝ) ≤
        70 * (m : ℝ) ^ 4 := by linarith
    linarith [mul_le_mul_of_nonneg_left hpoly (abs_nonneg (k : ℝ))]

/-- The Donaldson–Futaki invariant vanishes on $\mathbb{CP}^2$'s diagonal torus action. -/
theorem donaldsonFutakiInvariant_p2AnticanonicalWeights :
    donaldsonFutakiInvariant (9 / 2) (9 / 2) 0 0 = 0 := by simp [donaldsonFutakiInvariant_def]

/-- Anticanonical weight distribution on $\mathrm{Bl}_p \mathbb{CP}^2$ (`-K = 3H - E`). -/
def blP2AnticanonicalWeights (m : ℕ) : ℤ →₀ ℕ :=
  ∑ s ∈ Finset.Icc m (3 * m), Finsupp.single ((s : ℤ) - 2 * (m : ℤ)) (s + 1)

/-- Definitional unfolding of `PaperLib.Geometry.Complex.blP2AnticanonicalWeights`. -/
theorem blP2AnticanonicalWeights_def (m : ℕ) :
    blP2AnticanonicalWeights m =
      ∑ s ∈ Finset.Icc m (3 * m), Finsupp.single ((s : ℤ) - 2 * (m : ℤ)) (s + 1) := by
  unfold blP2AnticanonicalWeights
  rfl

/-- Section dimension of `blP2AnticanonicalWeights m`: `N(m) = 4m² + 4m + 1`. -/
theorem weightSectionDim_blP2AnticanonicalWeights (m : ℕ) :
    weightSectionDim (blP2AnticanonicalWeights m) = 4 * m ^ 2 + 4 * m + 1 := by
  rw [blP2AnticanonicalWeights_def, weightSectionDim_def, ← Finsupp.sum_finsetSum_index
    (by intro _; rfl) (by intro _ _ _; rfl)]
  simp only [Finsupp.sum_single_index]
  have hs := Finset.sum_sdiff (f := fun s ↦ s + 1) (Finset.range_mono (show m ≤ 3 * m + 1 by omega))
  rw [← icc_eq_range_sdiff] at hs
  have h1 := two_mul_sum_range_succ (3 * m + 1)
  have h2 := two_mul_sum_range_succ m
  nlinarith

/-- Total weight of `blP2AnticanonicalWeights m`: `3 Ω(m) = 2m³ + 3m² + m`. -/
theorem three_mul_weightTotal_blP2AnticanonicalWeights (m : ℕ) :
    3 * weightTotal (blP2AnticanonicalWeights m) =
      2 * (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + (m : ℤ) := by
  rw [blP2AnticanonicalWeights_def, weightTotal_def, ← Finsupp.sum_finsetSum_index
    (by intro _; simp) (by intro _ _ _; push_cast; ring)]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (by simp)]
  rw [icc_eq_range_sdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))]
  have hsum (n : ℕ) : 6 * ∑ s ∈ Finset.range n, ((s : ℤ) - 2 * (m : ℤ)) * ((s + 1 : ℕ) : ℤ) =
      2 * ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) -
        6 * (m : ℤ) * ((n : ℤ) * ((n : ℤ) + 1)) := by
    have hsplit : ∑ s ∈ Finset.range n, ((s : ℤ) - 2 * (m : ℤ)) * ((s + 1 : ℕ) : ℤ) =
        (∑ s ∈ Finset.range n, (s : ℤ) * ((s : ℤ) + 1)) -
          2 * (m : ℤ) * ∑ s ∈ Finset.range n, ((s : ℤ) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    rw [hsplit, mul_sub]
    linear_combination 2 * three_mul_sum_range_mul_succ_int n -
      6 * (m : ℤ) * two_mul_sum_range_succ_int n
  have h1 := hsum (3 * m + 1); have h2 := hsum m; push_cast at h1 h2 ⊢; linarith

private theorem weightCenteredL1_blP2AnticanonicalWeights_eq (m : ℕ) :
    let N : ℤ := (weightSectionDim (blP2AnticanonicalWeights m) : ℤ)
    let Ω : ℤ := weightTotal (blP2AnticanonicalWeights m)
    let s₀ : ℕ := (13 * m) / 6
    (weightCenteredL1 (blP2AnticanonicalWeights m) : ℤ) =
      2 * ((Ω + 2 * (m : ℤ) * N) * (∑ s ∈ Finset.Icc m s₀, ((s : ℤ) + 1)) -
        N * ∑ s ∈ Finset.Icc m s₀, (s : ℤ) * ((s : ℤ) + 1)) := by
  let N : ℤ := (weightSectionDim (blP2AnticanonicalWeights m) : ℤ)
  let Ω : ℤ := weightTotal (blP2AnticanonicalWeights m)
  let s₀ : ℕ := (13 * m) / 6; let r : ℕ := (13 * m) % 6
  have hr6 : 6 * s₀ + r = 13 * m := Nat.div_add_mod (13 * m) 6
  have hN_eq : N = 4 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1 := by
    dsimp only [N]; rw [weightSectionDim_blP2AnticanonicalWeights]; push_cast; ring
  have h3Ω : 3 * Ω = 2 * (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + (m : ℤ) :=
    three_mul_weightTotal_blP2AnticanonicalWeights m
  have hterm_id (s : ℕ) : 6 * (((s : ℤ) - 2 * (m : ℤ)) * N - Ω) =
      (4 * (6 * (s : ℤ) - 13 * (m : ℤ)) - 2) * (m : ℤ) ^ 2 +
      (4 * (6 * (s : ℤ) - 13 * (m : ℤ)) - 1) * (m : ℤ) + (6 * (s : ℤ) - 13 * (m : ℤ)) := by
    rw [hN_eq]; linear_combination -2 * h3Ω
  have hsign_le {s : ℕ} (hs : s ≤ s₀) : ((s : ℤ) - 2 * (m : ℤ)) * N - Ω ≤ 0 := by
    have : 6 * (s : ℤ) - 13 * (m : ℤ) ≤ 0 := by omega
    have := hterm_id s; nlinarith [sq_nonneg (m : ℤ)]
  have hsign_gt {s : ℕ} (hs : s₀ + 1 ≤ s) : 0 ≤ ((s : ℤ) - 2 * (m : ℤ)) * N - Ω := by
    have : 1 ≤ 6 * (s : ℤ) - 13 * (m : ℤ) := by omega
    have := hterm_id s; nlinarith [sq_nonneg (m : ℤ)]
  have hL1_int : (weightCenteredL1 (blP2AnticanonicalWeights m) : ℤ) =
      2 * ∑ s ∈ Finset.Icc m s₀, (Ω - ((s : ℤ) - 2 * (m : ℤ)) * N) * ((s : ℤ) + 1) := by
    rw [weightCenteredL1_def]
    have hsum_L1 : (blP2AnticanonicalWeights m).sum (fun w d ↦ (w * N - Ω).natAbs * d) =
        ∑ s ∈ Finset.Icc m (3 * m), (((s : ℤ) - 2 * (m : ℤ)) * N - Ω).natAbs * (s + 1) := by
      rw [blP2AnticanonicalWeights_def, ← Finsupp.sum_finsetSum_index
        (by intro _; simp) (by intro _ _ _; ring)]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (by simp)]
    dsimp only [N, Ω] at hsum_L1 ⊢; rw [hsum_L1]; push_cast
    have hdisj : Disjoint (Finset.Icc m s₀) (Finset.Icc (s₀ + 1) (3 * m)) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc m (3 * m) = Finset.Icc m s₀ ∪ Finset.Icc (s₀ + 1) (3 * m) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hzero_total : ∑ s ∈ Finset.Icc m (3 * m),
        (((s : ℤ) - 2 * (m : ℤ)) * N - Ω) * ((s : ℤ) + 1) = 0 := by
      have hN_sum : ∑ s ∈ Finset.Icc m (3 * m), ((s : ℤ) + 1) = N := by
        have := weightSectionDim_blP2AnticanonicalWeights m
        rw [blP2AnticanonicalWeights_def, weightSectionDim_def, ← Finsupp.sum_finsetSum_index
          (by intro _; rfl) (by intro _ _ _; rfl)] at this
        simp only [Finsupp.sum_single_index] at this
        have h1 : ((∑ s ∈ Finset.Icc m (3 * m), (s + 1) : ℕ) : ℤ) =
            4 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1 := by exact_mod_cast this
        rw [hN_eq]; push_cast at h1; exact h1
      have hΩ_sum : ∑ s ∈ Finset.Icc m (3 * m), ((s : ℤ) - 2 * (m : ℤ)) * ((s : ℤ) + 1) = Ω := by
        change _ = weightTotal (blP2AnticanonicalWeights m)
        rw [blP2AnticanonicalWeights_def, weightTotal_def, ← Finsupp.sum_finsetSum_index
          (by intro _; simp) (by intro _ _ _; push_cast; ring)]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (by simp)]
        simp only [Nat.cast_add, Nat.cast_one]
      calc ∑ s ∈ Finset.Icc m (3 * m), (((s : ℤ) - 2 * (m : ℤ)) * N - Ω) * ((s : ℤ) + 1)
          = N * (∑ s ∈ Finset.Icc m (3 * m), ((s : ℤ) - 2 * (m : ℤ)) * ((s : ℤ) + 1)) -
              Ω * ∑ s ∈ Finset.Icc m (3 * m), ((s : ℤ) + 1) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = 0 := by rw [hΩ_sum, hN_sum]; ring
    rw [hunion, Finset.sum_union hdisj] at hzero_total ⊢
    have hA : ∑ s ∈ Finset.Icc m s₀, |((s : ℤ) - 2 * (m : ℤ)) * N - Ω| * ((s : ℤ) + 1) =
        ∑ s ∈ Finset.Icc m s₀, (Ω - ((s : ℤ) - 2 * (m : ℤ)) * N) * ((s : ℤ) + 1) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [abs_of_nonpos (hsign_le (Finset.mem_Icc.mp hs).2)]; ring
    have hB : ∑ s ∈ Finset.Icc (s₀ + 1) (3 * m),
          |((s : ℤ) - 2 * (m : ℤ)) * N - Ω| * ((s : ℤ) + 1) =
        ∑ s ∈ Finset.Icc (s₀ + 1) (3 * m),
          (((s : ℤ) - 2 * (m : ℤ)) * N - Ω) * ((s : ℤ) + 1) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [abs_of_nonneg (hsign_gt (Finset.mem_Icc.mp hs).1)]
    have hnegA : ∑ s ∈ Finset.Icc m s₀,
          (((s : ℤ) - 2 * (m : ℤ)) * N - Ω) * ((s : ℤ) + 1) =
        -(∑ s ∈ Finset.Icc m s₀, (Ω - ((s : ℤ) - 2 * (m : ℤ)) * N) * ((s : ℤ) + 1)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hA, hB]; linarith
  have hsum_split : ∑ s ∈ Finset.Icc m s₀, (Ω - ((s : ℤ) - 2 * (m : ℤ)) * N) * ((s : ℤ) + 1) =
      (Ω + 2 * (m : ℤ) * N) * (∑ s ∈ Finset.Icc m s₀, ((s : ℤ) + 1)) -
        N * ∑ s ∈ Finset.Icc m s₀, (s : ℤ) * ((s : ℤ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  exact hL1_int.trans (congrArg (2 * ·) hsum_split)

private theorem weightCenteredL1_blP2AnticanonicalWeights_bound {m : ℕ} (hm : 2 ≤ m) :
    |(weightCenteredL1 (blP2AnticanonicalWeights m) : ℝ) -
      1225 / 2592 * (4 : ℝ) ^ 2 * (m : ℝ) ^ (2 * 2 + 1)| ≤ 1100 * (m : ℝ) ^ (2 * 2) := by
  let N : ℤ := (weightSectionDim (blP2AnticanonicalWeights m) : ℤ)
  let Ω : ℤ := weightTotal (blP2AnticanonicalWeights m)
  let s₀ : ℕ := (13 * m) / 6; let r : ℕ := (13 * m) % 6
  have hr6 : 6 * s₀ + r = 13 * m := Nat.div_add_mod (13 * m) 6
  have hN_eq : N = 4 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1 := by
    dsimp only [N]; rw [weightSectionDim_blP2AnticanonicalWeights]; push_cast; ring
  have h3Ω : 3 * Ω = 2 * (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + (m : ℤ) :=
    three_mul_weightTotal_blP2AnticanonicalWeights m
  let S₁ : ℝ := ∑ s ∈ Finset.Icc m s₀, ((s : ℝ) + 1)
  let S₂ : ℝ := ∑ s ∈ Finset.Icc m s₀, (s : ℝ) * ((s : ℝ) + 1)
  have hL1_eq : (weightCenteredL1 (blP2AnticanonicalWeights m) : ℝ) =
      2 * (((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) * S₁ - (N : ℝ) * S₂) := by
    simpa [S₁, S₂, N, Ω, s₀] using
      congrArg (Int.cast (R := ℝ)) (weightCenteredL1_blP2AnticanonicalWeights_eq m)
  have hS1 : S₁ = ((s₀ : ℝ) ^ 2 + 3 * (s₀ : ℝ) + 2 - (m : ℝ) ^ 2 - (m : ℝ)) / 2 := by
    have hZ : 2 * ∑ s ∈ Finset.Icc m s₀, ((s : ℤ) + 1) =
        ((s₀ : ℤ) + 1) * ((s₀ : ℤ) + 2) - (m : ℤ) * ((m : ℤ) + 1) := by
      rw [icc_eq_range_sdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega)), mul_sub]
      have h1 := two_mul_sum_range_succ_int (s₀ + 1); have h2 := two_mul_sum_range_succ_int m
      push_cast at h1 h2; linarith
    have hR : 2 * S₁ = ((s₀ : ℝ) + 1) * ((s₀ : ℝ) + 2) - (m : ℝ) * ((m : ℝ) + 1) := by
      simpa [S₁] using congrArg (Int.cast (R := ℝ)) hZ
    linarith
  have hS2 :
      S₂ = ((s₀ : ℝ) ^ 3 + 3 * (s₀ : ℝ) ^ 2 + 2 * (s₀ : ℝ) - (m : ℝ) ^ 3 + (m : ℝ)) / 3 := by
    have hZ : 3 * ∑ s ∈ Finset.Icc m s₀, (s : ℤ) * ((s : ℤ) + 1) =
        (s₀ : ℤ) * ((s₀ : ℤ) + 1) * ((s₀ : ℤ) + 2) - ((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1) := by
      rw [icc_eq_range_sdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega)), mul_sub]
      have h1 := three_mul_sum_range_mul_succ_int (s₀ + 1)
      have h2 := three_mul_sum_range_mul_succ_int m; push_cast at h1 h2; linarith
    have hR : 3 * S₂ = (s₀ : ℝ) * ((s₀ : ℝ) + 1) * ((s₀ : ℝ) + 2) -
        ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) := by
      simpa [S₂] using congrArg (Int.cast (R := ℝ)) hZ
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hsq_le_cu : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hNR : (N : ℝ) = 4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1 := by exact_mod_cast hN_eq
  have hΩR : (Ω : ℝ) = (2 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + (m : ℝ)) / 3 := by
    have : 3 * (Ω : ℝ) = 2 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast h3Ω
    linarith
  have h6r : (6 * s₀ + r : ℝ) = 13 * (m : ℝ) := by exact_mod_cast hr6
  have hs₀_lo : 13 / 6 * (m : ℝ) - 1 ≤ (s₀ : ℝ) := by
    have : (r : ℝ) ≤ 6 := by exact_mod_cast (Nat.mod_lt (13 * m) (by omega)).le
    linarith
  have hs₀_hi : (s₀ : ℝ) ≤ 13 / 6 * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hsq_lo : (13 / 6 * (m : ℝ) - 1) ^ 2 ≤ (s₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hs₀_lo 2
  have hsq_hi : (s₀ : ℝ) ^ 2 ≤ (13 / 6 * (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hs₀_hi 2
  have hcu_lo : (13 / 6 * (m : ℝ) - 1) ^ 3 ≤ (s₀ : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hs₀_lo 3
  have hcu_hi : (s₀ : ℝ) ^ 3 ≤ (13 / 6 * (m : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hs₀_hi 3
  have hS1_bd : |S₁ - 133 / 72 * (m : ℝ) ^ 2| ≤ 10 * (m : ℝ) := by
    rw [hS1, abs_le]; constructor <;> linarith
  have hS2_bd : |S₂ - 1981 / 648 * (m : ℝ) ^ 3| ≤ 30 * (m : ℝ) ^ 2 := by
    rw [hS2, abs_le]; constructor <;> linarith [show (13 / 6 * (m : ℝ) - 1) ^ 3 =
        2197 / 216 * (m : ℝ) ^ 3 - 169 / 12 * (m : ℝ) ^ 2 + 13 / 2 * (m : ℝ) - 1 by ring,
      show (13 / 6 * (m : ℝ)) ^ 3 = 2197 / 216 * (m : ℝ) ^ 3 by ring,
      show (13 / 6 * (m : ℝ) - 1) ^ 2 = 169 / 36 * (m : ℝ) ^ 2 - 13 / 3 * (m : ℝ) + 1 by ring,
      show (13 / 6 * (m : ℝ)) ^ 2 = 169 / 36 * (m : ℝ) ^ 2 by ring]
  have hA_bd : |((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) - 26 / 3 * (m : ℝ) ^ 3| ≤ 12 * (m : ℝ) ^ 2 := by
    rw [hNR, hΩR, show ((2 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + (m : ℝ)) / 3 +
        2 * (m : ℝ) * (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1)) - 26 / 3 * (m : ℝ) ^ 3 =
        9 * (m : ℝ) ^ 2 + 7 / 3 * (m : ℝ) by ring, abs_of_nonneg (by positivity)]; linarith
  have hN_bd : |(N : ℝ) - 4 * (m : ℝ) ^ 2| ≤ 5 * (m : ℝ) := by
    rw [hNR, show (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) - 4 * (m : ℝ) ^ 2 =
        4 * (m : ℝ) + 1 by ring, abs_of_nonneg (by positivity)]; linarith
  have hS1_abs : |S₁| ≤ 12 * (m : ℝ) ^ 2 := by
    have := abs_le.mp hS1_bd; rw [abs_le]; constructor <;> linarith
  have hS2_abs : |S₂| ≤ 34 * (m : ℝ) ^ 3 := by
    have := abs_le.mp hS2_bd; rw [abs_le]; constructor <;> linarith
  have h1 : |((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) * S₁ -
      (26 / 3 * (m : ℝ) ^ 3) * (133 / 72 * (m : ℝ) ^ 2)| ≤ 240 * (m : ℝ) ^ 4 := by
    calc _ = |(((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) - 26 / 3 * (m : ℝ) ^ 3) * S₁ +
            (26 / 3 * (m : ℝ) ^ 3) * (S₁ - 133 / 72 * (m : ℝ) ^ 2)| := by congr 1; ring
      _ ≤ |((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) - 26 / 3 * (m : ℝ) ^ 3| * |S₁| +
            |26 / 3 * (m : ℝ) ^ 3| * |S₁ - 133 / 72 * (m : ℝ) ^ 2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (12 * (m : ℝ) ^ 2) * (12 * (m : ℝ) ^ 2) + (26 / 3 * (m : ℝ) ^ 3) * (10 * (m : ℝ)) := by
          rw [show |26 / 3 * (m : ℝ) ^ 3| = 26 / 3 * (m : ℝ) ^ 3 from
            abs_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul hA_bd hS1_abs (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hS1_bd (by positivity))
      _ ≤ 240 * (m : ℝ) ^ 4 := by linarith [show (12 * (m : ℝ) ^ 2) * (12 * (m : ℝ) ^ 2) +
          (26 / 3 * (m : ℝ) ^ 3) * (10 * (m : ℝ)) = 692 / 3 * (m : ℝ) ^ 4 by ring,
          show (0 : ℝ) ≤ (m : ℝ) ^ 4 by positivity]
  have h2 : |(N : ℝ) * S₂ - (4 * (m : ℝ) ^ 2) * (1981 / 648 * (m : ℝ) ^ 3)| ≤
      300 * (m : ℝ) ^ 4 := by
    calc _ = |((N : ℝ) - 4 * (m : ℝ) ^ 2) * S₂ +
            (4 * (m : ℝ) ^ 2) * (S₂ - 1981 / 648 * (m : ℝ) ^ 3)| := by congr 1; ring
      _ ≤ |(N : ℝ) - 4 * (m : ℝ) ^ 2| * |S₂| +
            |4 * (m : ℝ) ^ 2| * |S₂ - 1981 / 648 * (m : ℝ) ^ 3| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (5 * (m : ℝ)) * (34 * (m : ℝ) ^ 3) + (4 * (m : ℝ) ^ 2) * (30 * (m : ℝ) ^ 2) := by
          rw [show |4 * (m : ℝ) ^ 2| = 4 * (m : ℝ) ^ 2 from abs_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul hN_bd hS2_abs (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hS2_bd (by positivity))
      _ ≤ 300 * (m : ℝ) ^ 4 := by linarith [show (5 * (m : ℝ)) * (34 * (m : ℝ) ^ 3) +
          (4 * (m : ℝ) ^ 2) * (30 * (m : ℝ) ^ 2) = 290 * (m : ℝ) ^ 4 by ring,
          show (0 : ℝ) ≤ (m : ℝ) ^ 4 by positivity]
  rw [hL1_eq, show 2 * (((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) * S₁ - (N : ℝ) * S₂) -
      1225 / 2592 * (4 : ℝ) ^ 2 * (m : ℝ) ^ (2 * 2 + 1) =
      2 * ((((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) * S₁ -
        (26 / 3 * (m : ℝ) ^ 3) * (133 / 72 * (m : ℝ) ^ 2)) -
      ((N : ℝ) * S₂ - (4 * (m : ℝ) ^ 2) * (1981 / 648 * (m : ℝ) ^ 3))) by ring,
    abs_mul, abs_of_pos zero_lt_two]
  have htri := abs_sub (((Ω : ℝ) + 2 * (m : ℝ) * (N : ℝ)) * S₁ -
      (26 / 3 * (m : ℝ) ^ 3) * (133 / 72 * (m : ℝ) ^ 2))
    ((N : ℝ) * S₂ - (4 * (m : ℝ) ^ 2) * (1981 / 648 * (m : ℝ) ^ 3))
  linarith [show (0 : ℝ) ≤ (m : ℝ) ^ 4 by positivity]

/-- **Sharpness counterexample ($\mathrm{Bl}_p \mathbb{CP}^2$ weight asymptotics)**:
`blP2AnticanonicalWeights` has `(n, a₀, a₁, b₀, b₁, ν₁) = (2, 4, 4, 2/3, 1, 1225/2592)`. -/
theorem hasEquivariantWeightAsymptotics_blP2AnticanonicalWeights :
    HasEquivariantWeightAsymptotics 2 4 4 blP2AnticanonicalWeights (2 / 3) 1 (1225 / 2592) := by
  rw [hasEquivariantWeightAsymptotics_iff]
  refine ⟨by norm_num, by norm_num, 1, by norm_num, 1, by norm_num, 1100, by norm_num, 2,
    by norm_num, fun m hm ↦ ⟨?_, ?_, weightCenteredL1_blP2AnticanonicalWeights_bound hm⟩⟩
  · rw [weightSectionDim_blP2AnticanonicalWeights]; push_cast
    rw [show (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) - (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) ^ 1) = 1 by ring]
    norm_num
  · have h : (3 * weightTotal (blP2AnticanonicalWeights m) : ℝ) =
        2 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + (m : ℝ) := by
      exact_mod_cast three_mul_weightTotal_blP2AnticanonicalWeights m
    rw [show (weightTotal (blP2AnticanonicalWeights m) : ℝ) =
        (2 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + (m : ℝ)) / 3 by linarith,
      show (2 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + (m : ℝ)) / 3 -
        (2 / 3 * (m : ℝ) ^ 3 + 1 * (m : ℝ) ^ 2) = (m : ℝ) / 3 by ring,
      abs_of_nonneg (by positivity)]
    simp only [Nat.reduceSub, pow_one, one_mul]; linarith

/-- The Donaldson–Futaki invariant of `blP2AnticanonicalWeights` is `1 / 6`. -/
@[simp] theorem donaldsonFutakiInvariant_blP2AnticanonicalWeights :
    donaldsonFutakiInvariant 4 4 (2 / 3) 1 = 1 / 6 := by
  simp [donaldsonFutakiInvariant_def]; norm_num

/-- The inverted $\mathbb{C}^*$-action on $\mathrm{Bl}_p \mathbb{CP}^2$ has strictly negative
Donaldson–Futaki invariant `-(1 / 6) < 0`. -/
theorem hasEquivariantWeightAsymptotics_invert_blP2AnticanonicalWeights :
    HasEquivariantWeightAsymptotics 2 4 4 (fun m ↦ invertWeightMap (blP2AnticanonicalWeights m))
        (-(2 / 3)) (-1) (1225 / 2592) ∧
      donaldsonFutakiInvariant 4 4 (-(2 / 3)) (-1) = -(1 / 6) :=
  ⟨hasEquivariantWeightAsymptotics_blP2AnticanonicalWeights.invertWeightMap,
    by simp [donaldsonFutakiInvariant_def]; norm_num⟩

/-- Pair of opposite $\mathbb{C}^*$-action asymptotic triples on $\mathrm{Bl}_p \mathbb{CP}^2$. -/
def blP2AnticanonicalTriples : Set (ℝ × ℝ × ℝ) :=
  { (2 / 3, 1, 1225 / 2592), (-(2 / 3), -1, 1225 / 2592) }

/-- Membership characterization for `PaperLib.Geometry.Complex.blP2AnticanonicalTriples`. -/
theorem blP2AnticanonicalTriples_def (x : ℝ × ℝ × ℝ) :
    x ∈ blP2AnticanonicalTriples ↔
      x = (2 / 3, 1, 1225 / 2592) ∨ x = (-(2 / 3), -1, 1225 / 2592) := by
  unfold blP2AnticanonicalTriples
  rfl

/-- **Sharpness counterexample ($\mathrm{Bl}_p \mathbb{CP}^2$ Futaki K-unstability)**:
$\mathrm{Bl}_p \mathbb{CP}^2$ is NOT K-semistable on `blP2AnticanonicalTriples`. -/
theorem not_isKSemistableOn_blP2AnticanonicalTriples :
    ¬ IsKSemistableOn 4 4 blP2AnticanonicalTriples := by
  intro hss
  have h := (isKSemistableOn_iff.mp hss).2 (-(2 / 3), -1, 1225 / 2592)
    ((blP2AnticanonicalTriples_def _).mpr (Or.inr rfl))
  rw [hasEquivariantWeightAsymptotics_invert_blP2AnticanonicalWeights.2] at h; norm_num at h

end P2AndBlP2Weights

end PaperLib.Geometry.Complex

end
