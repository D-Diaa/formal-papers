module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Symplectic.StandardCompatible

import PaperLib.Geometry.SymplecticContact.LagrangianCoisotropic
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic

/-!
# Moment Maps and Marsden–Weinstein–Meyer Symplectic Reduction

Symplectic reduction, dimension counts, and Hamiltonian/Poisson descent for infinitesimal Lie
algebra moment maps and equivariant Lie group moment maps, together with a concrete non-degenerate
cotangent momentum-shift reduction witness $\mathbb{R}^4 \to \mathbb{R}^2$, proved unconditionally
under standard Lean axioms.

1. **Marsden–Weinstein–Meyer symplectic reduction and Poisson descent**: for a smooth moment map
   $\mu \colon M \to \mathfrak{g}^*$, a smooth immersion $\iota \colon Z \to M$ satisfying
   $\mathrm{im}(d\iota_z) = \ker(d\mu_{\iota(z)})$, and a surjective smooth submersion
   $p \colon Z \to M_{\mathrm{red}}$ mapping $\ker(dp_z)$ onto the orbit tangent space
   $a(\mathfrak{g})_{\iota(z)}$, the map $\iota$ is coisotropic, $\ker((\iota^* \sigma)_z) =
   \ker(dp_z)$, the pullback $\iota^* \sigma$ descends uniquely to a symplectic two-form
   $\sigma_{\mathrm{red}}$ on $M_{\mathrm{red}}$ (automatically basic when fibers of $p$ are
   preconnected), satisfies $\dim M_{\mathrm{red}} + 2 \dim \mathfrak{g} = \dim M$ under local
   freeness, and projects invariant Hamiltonian vector fields, integral curves, and Poisson
   brackets.
2. **Equivariant Lie-group moment maps at coadjoint-fixed levels**: for a smooth Lie group action
   with equivariant moment map $\mu \colon M \to \mathfrak{g}^*$, coadjoint-fixed level sets
   $\mu^{-1}(\nu)$ are $G$-invariant, fundamental orbit tangent spaces at coadjoint-fixed points
   lie in $\ker(d\mu_x)$, and level submersions with preconnected fibers inherit unique reduced
   symplectic structures.
3. **Cotangent momentum-shift reduction witness ($\mathbb{R}^4 \to \mathbb{R}^2$)**: explicit
   verification of Marsden–Weinstein–Meyer reduction, uniqueness of the reduced symplectic form,
   the dimension law $2 + 2 \cdot 1 = 4$, and descent of a canonical Hamiltonian pair with unit
   Poisson bracket on $(\mathbb{R}^2 \times \mathbb{R}^2, \sigma_2 \oplus \sigma_2)$.

## Main declarations

- `TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_le_ker_differential_of_comp_eq_const`,
  `TauCeti.SmoothTwoForm.IsMomentMap.isCoisotropicMap_of_range_mfderiv_eq_ker_differential`,
  `TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback_eq_ker_mfderiv`.
- `TauCeti.SmoothTwoForm.IsMomentMap`:
  `existsUnique_marsdenWeinstein_reduction`, `existsUnique_marsdenWeinstein_reduction_of_level`,
  `existsUnique_marsdenWeinstein_reduction_of_isPreconnected_fiber`,
  `finrank_marsdenWeinstein_reduction`, `marsdenWeinstein_hamiltonian_descent`,
  `marsdenWeinstein_poissonBracket_descent`.
- `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`:
  `mem_preimage_smul_of_coadjointFixed`,
  `orbitTangent_le_ker_differential_of_coadjointFixed`,
  `existsUnique_marsdenWeinstein_reduction_of_isPreconnected_fiber`.
- `Symplectic.cotangentShiftGenerator`, `Symplectic.cotangentShiftLevelIncl`,
  `Symplectic.marsdenWeinstein_cotangentShift_witness`.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### 1. Marsden–Weinstein–Meyer Symplectic Reduction and Poisson Descent -/

namespace TauCeti.SmoothTwoForm

section MarsdenWeinsteinPointwise

variable {E H M E_Z H_Z Z 𝔤 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
  {I_Z : ModelWithCorners ℝ E_Z H_Z} [TopologicalSpace Z] [ChartedSpace H_Z Z]
  [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Along any smooth map $\iota \colon Z \to M$ into a single level $\mu(\iota(z)) = \nu$ of a
smooth moment map $\mu$, the tangent image $d\iota_z(T_z Z)$ lies in $\ker(d\mu_{\iota(z)})$. -/
theorem IsMomentMap.range_mfderiv_le_ker_differential_of_comp_eq_const
    {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}
    (hμ : σ.IsMomentMap a μ) {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι)
    {ν : Module.Dual ℝ 𝔤} (hlevel : ∀ z : Z, μ (ι z) = ν) (z : Z) :
    LinearMap.range (mfderiv I_Z I ι z).toLinearMap ≤ LinearMap.ker (hμ.differential (ι z)) := by
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker]
  ext ξ
  rw [LinearMap.zero_apply, ContinuousLinearMap.coe_coe, hμ.differential_apply]
  have hcomp : ((fun y ↦ μ y ξ) ∘ ι) = fun _ : Z ↦ ν ξ :=
    funext fun w ↦ congrArg (· ξ) (hlevel w)
  have hd := mvfderiv_comp_apply z (hμ.mdifferentiableAt ξ (ι z))
    ((hι z).mdifferentiableAt (by simp)) u
  rw [← hd, hcomp, mvfderiv_const, zero_apply]

/-- When $M$ is finite-dimensional, $\sigma$ is fiberwise nondegenerate, and
$\mathrm{im}(d\iota_z) = \ker(d\mu_{\iota(z)})$ contains the orbit tangent space
$a(\mathfrak{g})_{\iota(z)}$, the map $\iota \colon Z \to M$ is coisotropic. -/
theorem IsMomentMap.isCoisotropicMap_of_range_mfderiv_eq_ker_differential
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M}
    (hrange : ∀ z : Z,
      LinearMap.range (mfderiv I_Z I ι z).toLinearMap = LinearMap.ker (hμ.differential (ι z)))
    (horb : ∀ z : Z, a.orbitTangent (ι z) ≤ LinearMap.range (mfderiv I_Z I ι z).toLinearMap) :
    hσ.IsCoisotropicMap I_Z ι := by
  rw [IsNondegenerate.isCoisotropicMap_iff]
  intro z
  rw [SymplecticForm.isCoisotropic_iff_le]
  have hker : LinearMap.ker (hμ.differential (ι z)) =
      (hσ.symplecticFormAt (ι z)).orthogonal (a.orbitTangent (ι z)) := by
    rw [hμ.ker_differential, ← hσ.toBilinForm_symplecticFormAt, ← SymplecticForm.orthogonal_def]
  calc (hσ.symplecticFormAt (ι z)).orthogonal (LinearMap.range (mfderiv I_Z I ι z).toLinearMap)
      = (hσ.symplecticFormAt (ι z)).orthogonal (LinearMap.ker (hμ.differential (ι z))) := by
          rw [hrange z]
    _ = (hσ.symplecticFormAt (ι z)).orthogonal
          ((hσ.symplecticFormAt (ι z)).orthogonal (a.orbitTangent (ι z))) := by
          rw [hker]
    _ = a.orbitTangent (ι z) :=
          (hσ.symplecticFormAt (ι z)).orthogonal_orthogonal (a.orbitTangent (ι z))
    _ ≤ LinearMap.range (mfderiv I_Z I ι z).toLinearMap := horb z

end MarsdenWeinsteinPointwise

section MarsdenWeinstein

variable {E H M E_Z H_Z Z E_red H_red M_red 𝔤 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
  {I_Z : ModelWithCorners ℝ E_Z H_Z} [TopologicalSpace Z] [ChartedSpace H_Z Z]
  [IsManifold I_Z ∞ Z]
  [NormedAddCommGroup E_red] [NormedSpace ℝ E_red] [TopologicalSpace H_red]
  {I_red : ModelWithCorners ℝ E_red H_red}
  [TopologicalSpace M_red] [ChartedSpace H_red M_red]
  [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Pointwise identification $\ker((\iota^* \sigma)_z) = \ker(dp_z)$ along an immersion
$\iota \colon Z \to M$ with $\mathrm{im}(d\iota_z) = \ker(d\mu_{\iota(z)})$ and a map
$p \colon Z \to M_{\mathrm{red}}$ satisfying
$d\iota_z(\ker dp_z) = a(\mathfrak{g})_{\iota(z)}$. -/
theorem IsMomentMap.ker_bilinFormAt_mpullback_eq_ker_mfderiv
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) (hι_inj : ∀ z : Z, Injective (mfderiv I_Z I ι z))
    (hrange : ∀ z : Z,
      LinearMap.range (mfderiv I_Z I ι z).toLinearMap = LinearMap.ker (hμ.differential (ι z)))
    {p : Z → M_red}
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (z : Z) :
    LinearMap.ker ((SmoothForm.mpullback ι hι σ).bilinFormAt z) =
      (mfderiv I_Z I_red p z).ker := by
  rw [hσ.ker_bilinFormAt_mpullback_eq_comap_orthogonal hι z, hrange z]
  have hker : LinearMap.ker (hμ.differential (ι z)) =
      (hσ.symplecticFormAt (ι z)).orthogonal (a.orbitTangent (ι z)) := by
    rw [hμ.ker_differential, ← hσ.toBilinForm_symplecticFormAt, ← SymplecticForm.orthogonal_def]
  rw [hker, (hσ.symplecticFormAt (ι z)).orthogonal_orthogonal (a.orbitTangent (ι z)), ← hvert z]
  exact Submodule.comap_map_eq_of_injective (hι_inj z) _

variable [IsManifold I_red ∞ M_red]

/-- **Marsden–Weinstein–Meyer symplectic reduction.** Given a symplectic manifold $(M, \sigma)$, a
moment map $\mu \colon M \to \mathfrak{g}^*$ for an infinitesimal action $a$, a smooth immersion
$\iota \colon Z \to M$ from a boundaryless manifold $Z$ with $\mathrm{im}(d\iota_z) =
\ker(d\mu_{\iota(z)})$, and a surjective smooth submersion $p \colon Z \to M_{\mathrm{red}}$
mapping $\ker(dp_z)$ onto $a(\mathfrak{g})_{\iota(z)}$ such that $\iota^* \sigma$ is basic for
$p$, there exists a unique symplectic two-form $\sigma_{\mathrm{red}}$ on $M_{\mathrm{red}}$
satisfying $p^* \sigma_{\mathrm{red}} = \iota^* \sigma$. -/
theorem IsMomentMap.existsUnique_marsdenWeinstein_reduction
    [FiniteDimensional ℝ E] [I_Z.Boundaryless]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) (hι_inj : ∀ z : Z, Injective (mfderiv I_Z I ι z))
    (hrange : ∀ z : Z,
      LinearMap.range (mfderiv I_Z I ι z).toLinearMap = LinearMap.ker (hμ.differential (ι z)))
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p) (hsurj : Surjective p)
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (hbasic : RoughForm.IsBasic I_red p (SmoothForm.mpullback ι hι σ).1) :
    ∃! σ_red : SmoothTwoForm I_red M_red,
      σ_red.IsSymplectic ∧
        SmoothForm.mpullback p hp.contMDiff σ_red = SmoothForm.mpullback ι hι σ :=
  existsUnique_isSymplectic_mpullback_eq hp hsurj (hσ.isClosed.mpullback ι hι) hbasic
    (hμ.ker_bilinFormAt_mpullback_eq_ker_mfderiv hσ.isNondegenerate hι hι_inj hrange hvert)

/-- **Marsden–Weinstein–Meyer reduction along a constant moment level.** When
$\mu(\iota(z)) = \nu$ for all $z \in Z$, the inclusion $\mathrm{im}(d\iota_z) \subseteq
\ker(d\mu_{\iota(z)})$ holds automatically, so only $\ker(d\mu_{\iota(z)}) \subseteq
\mathrm{im}(d\iota_z)$ is needed. -/
theorem IsMomentMap.existsUnique_marsdenWeinstein_reduction_of_level
    [FiniteDimensional ℝ E] [I_Z.Boundaryless]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) {ν : Module.Dual ℝ 𝔤} (hlevel : ∀ z : Z, μ (ι z) = ν)
    (hι_inj : ∀ z : Z, Injective (mfderiv I_Z I ι z))
    (hker_le : ∀ z : Z,
      LinearMap.ker (hμ.differential (ι z)) ≤ LinearMap.range (mfderiv I_Z I ι z).toLinearMap)
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p) (hsurj : Surjective p)
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (hbasic : RoughForm.IsBasic I_red p (SmoothForm.mpullback ι hι σ).1) :
    ∃! σ_red : SmoothTwoForm I_red M_red,
      σ_red.IsSymplectic ∧
        SmoothForm.mpullback p hp.contMDiff σ_red = SmoothForm.mpullback ι hι σ :=
  hμ.existsUnique_marsdenWeinstein_reduction hσ hι hι_inj
    (fun z ↦ le_antisymm (hμ.range_mfderiv_le_ker_differential_of_comp_eq_const hι hlevel z)
      (hker_le z))
    hp hsurj hvert hbasic

/-- **Marsden–Weinstein–Meyer symplectic reduction with preconnected fibers.** When all fibers
$p^{-1}(q)$ are preconnected, $\iota^* \sigma$ is automatically basic for $p$ and descends to a
unique symplectic two-form $\sigma_{\mathrm{red}}$ on $M_{\mathrm{red}}$. -/
theorem IsMomentMap.existsUnique_marsdenWeinstein_reduction_of_isPreconnected_fiber
    [FiniteDimensional ℝ E] [I_Z.Boundaryless]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) (hι_inj : ∀ z : Z, Injective (mfderiv I_Z I ι z))
    (hrange : ∀ z : Z,
      LinearMap.range (mfderiv I_Z I ι z).toLinearMap = LinearMap.ker (hμ.differential (ι z)))
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p) (hsurj : Surjective p)
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (hconn : ∀ q : M_red, IsPreconnected (p ⁻¹' {q})) :
    ∃! σ_red : SmoothTwoForm I_red M_red,
      σ_red.IsSymplectic ∧
        SmoothForm.mpullback p hp.contMDiff σ_red = SmoothForm.mpullback ι hι σ := by
  have hker := hμ.ker_bilinFormAt_mpullback_eq_ker_mfderiv hσ.isNondegenerate hι hι_inj hrange
    hvert
  exact hμ.existsUnique_marsdenWeinstein_reduction hσ hι hι_inj hrange hp hsurj hvert
    (Symplectic.isBasic_of_isClosed_of_isPreconnected_fiber hp hconn (hσ.isClosed.mpullback ι hι)
      fun z ↦ (hker z).symm.le)

end MarsdenWeinstein

section MarsdenWeinsteinDimension

variable {E H M E_Z H_Z Z E_red H_red M_red 𝔤 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
  {I_Z : ModelWithCorners ℝ E_Z H_Z} [TopologicalSpace Z] [ChartedSpace H_Z Z]
  [NormedAddCommGroup E_red] [NormedSpace ℝ E_red] [TopologicalSpace H_red]
  {I_red : ModelWithCorners ℝ E_red H_red}
  [TopologicalSpace M_red] [ChartedSpace H_red M_red]
  [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Dimension formula for Marsden–Weinstein–Meyer reduction.** At a point $z \in Z$ where the
infinitesimal action map $\xi \mapsto a(\xi)(\iota(z))$ is injective, one has
$\dim Z + \dim \mathfrak{g} = \dim M$ and $\dim M_{\mathrm{red}} + 2 \dim \mathfrak{g} = \dim M$
(finite-dimensionality of $E$ and $E_Z$, surjectivity of $dp_z$, and injectivity of
$\xi \mapsto a(\xi)(\iota(z))$ automatically force $\mathfrak{g}$ and $E_{\mathrm{red}}$ to be
finite-dimensional). -/
theorem IsMomentMap.finrank_marsdenWeinstein_reduction
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E_Z]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} {z : Z} (hι_inj : Injective (mfderiv I_Z I ι z))
    (hrange : LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
      LinearMap.ker (hμ.differential (ι z)))
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p)
    (hvert : ((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap =
      a.orbitTangent (ι z))
    (hfree : Injective (fun ξ : 𝔤 ↦ a ξ (ι z))) :
    finrank ℝ E_Z + finrank ℝ 𝔤 = finrank ℝ E ∧
      finrank ℝ E_red + 2 * finrank ℝ 𝔤 = finrank ℝ E := by
  have horb_dim : finrank ℝ (a.orbitTangent (ι z)) = finrank ℝ 𝔤 := by
    rw [InfinitesimalAction.orbitTangent_eq_range]
    have hfree' : Injective (a.eval (ι z)) := fun ξ η h ↦ hfree (by simpa using h)
    exact LinearMap.finrank_range_of_inj hfree'
  have hZ_dim : finrank ℝ (LinearMap.ker (hμ.differential (ι z))) = finrank ℝ E_Z := by
    rw [← hrange, LinearMap.finrank_range_of_inj hι_inj, finrank_tangentSpace]
  have hsumM := hμ.finrank_ker_differential_add_finrank_orbitTangent
    (hσ.nondegenerate_bilinFormAt (ι z))
  rw [hZ_dim, horb_dim, finrank_tangentSpace] at hsumM
  have hker_dim : finrank ℝ ((mfderiv I_Z I_red p z).ker) = finrank ℝ 𝔤 := by
    have hmap_dim :
        finrank ℝ (((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap) =
          finrank ℝ ((mfderiv I_Z I_red p z).ker) :=
      (Submodule.equivMapOfInjective (mfderiv I_Z I ι z).toLinearMap hι_inj _).symm.finrank_eq
    rw [← hmap_dim, hvert, horb_dim]
  have hp_surj : Surjective (mfderiv I_Z I_red p z) := hp.surjective_mfderiv (by simp) z
  have hsumZ := LinearMap.finrank_range_add_finrank_ker (mfderiv I_Z I_red p z).toLinearMap
  rw [LinearMap.range_eq_top.mpr hp_surj, finrank_top, finrank_tangentSpace,
    finrank_tangentSpace] at hsumZ
  have hker_eq : finrank ℝ (LinearMap.ker (mfderiv I_Z I_red p z).toLinearMap) =
      finrank ℝ ((mfderiv I_Z I_red p z).ker) := rfl
  rw [hker_eq, hker_dim] at hsumZ
  exact ⟨hsumM, by omega⟩

end MarsdenWeinsteinDimension

section MarsdenWeinsteinDescent

variable {E H M E_Z H_Z Z E_red H_red M_red 𝔤 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
  {I_Z : ModelWithCorners ℝ E_Z H_Z} [TopologicalSpace Z] [ChartedSpace H_Z Z]
  [IsManifold I_Z ∞ Z]
  [NormedAddCommGroup E_red] [NormedSpace ℝ E_red] [TopologicalSpace H_red]
  {I_red : ModelWithCorners ℝ E_red H_red}
  [TopologicalSpace M_red] [ChartedSpace H_red M_red] [IsManifold I_red ∞ M_red]
  [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Descent of invariant Hamiltonian vector fields and integral curves.** If $f \in C^\infty(M)$
is infinitesimally $\mathfrak{g}$-invariant along $\iota(Z)$ and factors as $f \circ \iota =
F \circ p$ for $F \in C^\infty(M_{\mathrm{red}})$, then at each $z \in Z$ there is a unique
tangent vector $Y \in T_z Z$ lifting $X_f(\iota(z))$, its projection $dp_z(Y)$ equals
$X_F^{\sigma_{\mathrm{red}}}(p(z))$, and differentiable curves in $Z$ lifting integral curves of
$X_f$ project to integral curves of $X_F^{\sigma_{\mathrm{red}}}$. -/
theorem IsMomentMap.marsdenWeinstein_hamiltonian_descent
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E_red]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {σ_red : SmoothTwoForm I_red M_red} (hσ_red : σ_red.IsNondegenerate)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) (hι_inj : ∀ z : Z, Injective (mfderiv I_Z I ι z))
    (hrange : ∀ z : Z,
      LinearMap.range (mfderiv I_Z I ι z).toLinearMap = LinearMap.ker (hμ.differential (ι z)))
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p)
    (hpull : SmoothForm.mpullback p hp.contMDiff σ_red = SmoothForm.mpullback ι hι σ)
    {f : M → ℝ} {F : M_red → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hF : ContMDiff I_red 𝓘(ℝ) ∞ F)
    (hfF : f ∘ ι = F ∘ p) (hinv : ∀ (z : Z) (ξ : 𝔤), mvfderiv I f (ι z) (a ξ (ι z)) = 0) :
    (∀ z : Z, ∃! Y : TangentSpace I_Z z,
      mfderiv I_Z I ι z Y = σ.hamiltonianVectorField f (ι z) ∧
        mfderiv I_Z I_red p z Y = σ_red.hamiltonianVectorField F (p z)) ∧
      (∀ γ : ℝ → Z, (∀ t, MDifferentiableAt 𝓘(ℝ) I_Z γ t) →
        IsMIntegralCurve (ι ∘ γ) (σ.hamiltonianVectorField f) →
          IsMIntegralCurve (p ∘ γ) (σ_red.hamiltonianVectorField F)) := by
  have hX : σ.IsHamiltonianVectorField f (σ.hamiltonianVectorField f) :=
    hσ.isHamiltonianVectorField_hamiltonianVectorField f
  refine ⟨fun z ↦ ?_, fun γ hγ hiγ ↦ ?_⟩
  · obtain ⟨Y, hY₁, hY₂⟩ := hμ.exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField
      hι hp.contMDiff hpull (hrange z) hσ_red hX hfF
      ((hf (ι z)).mdifferentiableAt (by simp)) ((hF (p z)).mdifferentiableAt (by simp))
      (hp.surjective_mfderiv (by simp) z) (hinv z)
    exact ⟨Y, ⟨hY₁, hY₂⟩, fun Y' hY' ↦ hι_inj z (hY'.1.trans hY₁.symm)⟩
  · exact hσ_red.isMIntegralCurve_comp_of_mpullback_eq hι hp.contMDiff hpull hX hfF hγ hiγ
      (fun t ↦ hp.surjective_mfderiv (by simp) (γ t))
      (fun t ↦ (hf (ι (γ t))).mdifferentiableAt (by simp))
      (fun t ↦ (hF (p (γ t))).mdifferentiableAt (by simp))

/-- **Poisson bracket descent under Marsden–Weinstein–Meyer reduction.** For smooth functions
$f_1, f_2 \in C^\infty(M)$ and $F_1, F_2 \in C^\infty(M_{\mathrm{red}})$ satisfying
$f_1 \circ \iota = F_1 \circ p$ and $f_2 \circ \iota = F_2 \circ p$, with $f_2$ infinitesimally
$\mathfrak{g}$-invariant at $\iota(z)$, one has $\{F_1, F_2\}_{\sigma_{\mathrm{red}}}(p(z)) =
\{f_1, f_2\}_\sigma(\iota(z))$. -/
theorem IsMomentMap.marsdenWeinstein_poissonBracket_descent
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E_red]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {σ_red : SmoothTwoForm I_red M_red} (hσ_red : σ_red.IsNondegenerate)
    {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) {z : Z}
    (hrange : LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
      LinearMap.ker (hμ.differential (ι z)))
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p)
    (hpull : SmoothForm.mpullback p hp.contMDiff σ_red = SmoothForm.mpullback ι hι σ)
    {f₁ f₂ : M → ℝ} {F₁ F₂ : M_red → ℝ}
    (hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁) (hF₁ : ContMDiff I_red 𝓘(ℝ) ∞ F₁)
    (hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂) (hF₂ : ContMDiff I_red 𝓘(ℝ) ∞ F₂)
    (hf₁F₁ : f₁ ∘ ι = F₁ ∘ p) (hf₂F₂ : f₂ ∘ ι = F₂ ∘ p)
    (hinv₂ : ∀ ξ : 𝔤, mvfderiv I f₂ (ι z) (a ξ (ι z)) = 0) :
    σ_red.poissonBracket F₁ F₂ (p z) = σ.poissonBracket f₁ f₂ (ι z) :=
  hμ.poissonBracket_eq_of_mpullback_eq hι hp.contMDiff hpull hrange hσ hσ_red hf₁F₁ hf₂F₂
    ((hf₁ (ι z)).mdifferentiableAt (by simp)) ((hF₁ (p z)).mdifferentiableAt (by simp))
    ((hf₂ (ι z)).mdifferentiableAt (by simp)) ((hF₂ (p z)).mdifferentiableAt (by simp))
    (hp.surjective_mfderiv (by simp) z) hinv₂

end MarsdenWeinsteinDescent

section EquivariantMarsdenWeinstein

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E_G H_G G E H M E_Z H_Z Z E_red H_red M_red : Type*}
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [TopologicalSpace H_G]
  {I_G : ModelWithCorners ℝ E_G H_G}
  [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M]
  [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
  {I_Z : ModelWithCorners ℝ E_Z H_Z} [TopologicalSpace Z] [ChartedSpace H_Z Z]
  [IsManifold I_Z ∞ Z]
  [NormedAddCommGroup E_red] [NormedSpace ℝ E_red] [TopologicalSpace H_red]
  {I_red : ModelWithCorners ℝ E_red H_red}
  [TopologicalSpace M_red] [ChartedSpace H_red M_red] [IsManifold I_red ∞ M_red]

/-- For an equivariant moment map $\mu \colon M \to \mathfrak{g}^*$, any coadjoint-fixed level set
$\mu^{-1}(\nu)$ ($\mathrm{Ad}^*_g \nu = \nu$) is preserved by $g$. -/
theorem IsEquivariantMomentMap.mem_preimage_smul_of_coadjointFixed
    [CompleteSpace E_G] [CompleteSpace E]
    {σ : SmoothTwoForm I M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I_G G)}
    (hμ : σ.IsEquivariantMomentMap (I := I_G) μ) {g : G}
    {ν : Module.Dual ℝ (GroupLieAlgebra I_G G)}
    (hν : Lie.coadjointRepresentation ℝ I_G G g ν = ν) {x : M} (hx : x ∈ μ ⁻¹' {ν}) :
    g • x ∈ μ ⁻¹' {ν} := by
  change μ (g • x) = ν
  rw [hμ.apply_smul, show μ x = ν from hx, hν]

/-- At any point $x \in M$ whose moment value $\mu(x)$ is fixed by the coadjoint action of a
finite-dimensional Lie group $G$, the fundamental orbit tangent space lies in
$\ker(d\mu_x)$, so $G$-orbits in coadjoint-fixed level sets are automatically isotropic. -/
theorem IsEquivariantMomentMap.orbitTangent_le_ker_differential_of_coadjointFixed
    [FiniteDimensional ℝ E_G] [CompleteSpace E]
    {σ : SmoothTwoForm I M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I_G G)}
    (hμ : σ.IsEquivariantMomentMap (I := I_G) μ) {x : M}
    (hfix : ∀ g : G, Lie.coadjointRepresentation ℝ I_G G g (μ x) = μ x) :
    (InfinitesimalAction.fundamental I_G G I M).orbitTangent x ≤
      LinearMap.ker (hμ.toIsMomentMap.differential x) := by
  intro v hv
  rw [InfinitesimalAction.mem_orbitTangent_iff] at hv
  obtain ⟨ξ, rfl⟩ := hv
  rw [LinearMap.mem_ker]
  have hd := hμ.toIsMomentMap.differential_apply_of_momentCocycle_eq_zero
    (hμ.momentCocycle_eq_zero x) ξ
  change hμ.toIsMomentMap.differential x (InfinitesimalAction.fundamental I_G G I M ξ x) = 0
  rw [hd]
  ext η
  rw [LinearMap.zero_apply, Module.Dual.lie_apply]
  have hconst : (fun g : G ↦ Lie.coadjointRepresentation ℝ I_G G g (μ x) η) =
      fun _ : G ↦ μ x η := funext fun g ↦ congrArg (· η) (hfix g)
  have hmv := Lie.mvfderiv_coadjointRepresentation_apply_one (I := I_G) (G := G) (μ x) η ξ
  rw [hconst, mvfderiv_const, zero_apply] at hmv
  rw [← lie_skew, map_neg, ← hmv, neg_neg]

/-- **Equivariant Lie-group Marsden–Weinstein–Meyer reduction with preconnected fibers.** For a
smooth Lie group action with equivariant moment map $\mu \colon M \to \mathfrak{g}^*$, any level
immersion $\iota \colon Z \to M$ and surjective smooth submersion
$p \colon Z \to M_{\mathrm{red}}$ with preconnected fibers and $d\iota_z(\ker dp_z) =
\mathfrak{g}_M(\iota(z))$ carries a unique reduced symplectic form $\sigma_{\mathrm{red}}$ with
$p^* \sigma_{\mathrm{red}} = \iota^* \sigma$. -/
theorem IsEquivariantMomentMap.existsUnique_marsdenWeinstein_reduction_of_isPreconnected_fiber
    [CompleteSpace E_G] [FiniteDimensional ℝ E] [I_Z.Boundaryless]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I_G G)}
    (hμ : σ.IsEquivariantMomentMap (I := I_G) μ)
    {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) (hι_inj : ∀ z : Z, Injective (mfderiv I_Z I ι z))
    (hrange : ∀ z : Z,
      LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
        LinearMap.ker (hμ.toIsMomentMap.differential (ι z)))
    {p : Z → M_red} (hp : IsSubmersion I_Z I_red ∞ p) (hsurj : Surjective p)
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_red p z).ker).map (mfderiv I_Z I ι z).toLinearMap =
        (InfinitesimalAction.fundamental I_G G I M).orbitTangent (ι z))
    (hconn : ∀ q : M_red, IsPreconnected (p ⁻¹' {q})) :
    ∃! σ_red : SmoothTwoForm I_red M_red,
      σ_red.IsSymplectic ∧
        SmoothForm.mpullback p hp.contMDiff σ_red = SmoothForm.mpullback ι hι σ :=
  hμ.toIsMomentMap.existsUnique_marsdenWeinstein_reduction_of_isPreconnected_fiber
    hσ hι hι_inj hrange hp hsurj hvert hconn

end EquivariantMarsdenWeinstein

end TauCeti.SmoothTwoForm

/-! ### 2. Concrete Marsden–Weinstein–Meyer Cotangent Momentum-Shift Reduction Witness -/

namespace Symplectic

section CotangentShiftWitness

attribute [local instance] LieRing.ofAssociativeRing

/-- Linear generator $t \mapsto ((0, 0), (t, 0))$ of $q_2$-translations on
$\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$. -/
def cotangentShiftGenerator : ℝ →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun t := ((0, 0), (t, 0))
  map_add' s t := by ext <;> simp
  map_smul' r t := by ext <;> simp

/-- Pointwise evaluation of `Symplectic.cotangentShiftGenerator`. -/
@[simp, grind =]
theorem cotangentShiftGenerator_apply (t : ℝ) :
    cotangentShiftGenerator t = ((0, 0), (t, 0)) := by rfl

/-- Level-set embedding $((q_1, p_1), q_2) \mapsto ((q_1, p_1), (q_2, c))$ of the momentum level
$p_2 = c$ into
$\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$. -/
@[expose]
def cotangentShiftLevelIncl (c : ℝ) (z : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (z.1, (z.2, c))

/-- Definitional formula for `Symplectic.cotangentShiftLevelIncl`. -/
theorem cotangentShiftLevelIncl_def (c : ℝ) :
    cotangentShiftLevelIncl c = fun z : (ℝ × ℝ) × ℝ ↦ (z.1, (z.2, c)) := by rfl

/-- Pointwise evaluation of `Symplectic.cotangentShiftLevelIncl`. -/
@[simp, grind =]
theorem cotangentShiftLevelIncl_apply (c : ℝ) (z : (ℝ × ℝ) × ℝ) :
    cotangentShiftLevelIncl c z = (z.1, (z.2, c)) := by rfl

/-- **Non-degenerate Marsden–Weinstein–Meyer cotangent shift reduction witness
($\mathbb{R}^4 \to \mathbb{R}^2$).** On $\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R} \times \mathbb{R})$ with product symplectic form $\sigma_4 = \sigma_2 \oplus \sigma_2$
and $q_2$-translation moment map $\mu((q_1, p_1), (q_2, p_2))(t) = t p_2$, at every momentum level
$c \in \mathbb{R}$ the level embedding $\iota_c \colon \mathbb{R}^2 \times \mathbb{R}
\hookrightarrow \mathbb{R}^4$ and quotient projection $\mathrm{pr}_1 \colon \mathbb{R}^2 \times
\mathbb{R} \to \mathbb{R}^2$ satisfy all Marsden–Weinstein–Meyer hypotheses, uniquely induce the
standard symplectic form $\sigma_2$ on $\mathbb{R}^2$ ($\dim \mathbb{R}^2 + 2\dim \mathbb{R} = 4$),
and descend the invariant canonical pair $(q_1, p_1 + \frac{1}{2} p_2^2)$ with non-vanishing
Poisson bracket $\{F_1, F_2\}_{\sigma_2} = \{f_1, f_2\}_{\sigma_4} \circ \iota_c = 1$. -/
theorem marsdenWeinstein_cotangentShift_witness (c : ℝ) :
    let ω₂ := stdSymplecticForm (V := ℝ)
    let ω₄ := ω₂.prod ω₂
    let σ₂ := ω₂.constSmooth
    let σ₄ := ω₄.constSmooth
    let μ := ω₄.translationMomentMap cotangentShiftGenerator
    let hι : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
        (cotangentShiftLevelIncl c) :=
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contMDiff
    let hp : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (@Prod.fst (ℝ × ℝ) ℝ) :=
      contDiff_fst.contMDiff
    (∀ z, μ (cotangentShiftLevelIncl c z) = c • LinearMap.id) ∧
      SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp σ₂ =
        SmoothForm.mpullback (cotangentShiftLevelIncl c) hι σ₄ ∧
      (∀ τ : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
        τ.IsSymplectic →
          SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp τ =
            SmoothForm.mpullback (cotangentShiftLevelIncl c) hι σ₄ →
          τ = σ₂) ∧
      finrank ℝ (ℝ × ℝ) + 2 * finrank ℝ ℝ = finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ∧
      (∀ z : (ℝ × ℝ) × ℝ,
        σ₂.poissonBracket Prod.fst (fun q : ℝ × ℝ ↦ q.2 + c ^ 2 / 2) z.1 =
          σ₄.poissonBracket (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1)
            (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.2 + x.2.2 ^ 2 / 2)
            (cotangentShiftLevelIncl c z) ∧
          σ₂.poissonBracket Prod.fst (fun q : ℝ × ℝ ↦ q.2 + c ^ 2 / 2) z.1 = 1) := by
  intro ω₂ ω₄ σ₂ σ₄ μ hι hp
  have _ : IsLieAbelian ℝ := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let a := InfinitesimalAction.translation cotangentShiftGenerator
  have hσ₂ : σ₂.IsSymplectic := ω₂.isSymplectic_constSmooth
  have hσ₄ : σ₄.IsSymplectic := ω₄.isSymplectic_constSmooth
  have hμ : σ₄.IsMomentMap a μ := ω₄.isMomentMap_translationMomentMap cotangentShiftGenerator
  have hμ_val : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), ∀ t : ℝ, μ x t = t * x.2.2 := fun x t ↦ by
    rw [SymplecticForm.translationMomentMap_apply]
    simp [ω₄, ω₂, mul_comm]
  have hlevel : ∀ z : (ℝ × ℝ) × ℝ, μ (cotangentShiftLevelIncl c z) = c • LinearMap.id := by
    intro z
    apply LinearMap.ext
    intro t
    simp [hμ_val, mul_comm]
  have hL_contDiff : ContDiff ℝ ∞
      (fun u : (ℝ × ℝ) × ℝ ↦ ((u.1, (u.2, (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  let L : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun u ↦ (u.1, (u.2, 0))
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun r u ↦ by ext <;> simp
      cont := hL_contDiff.continuous }
  have hι_fderiv : ∀ z, HasFDerivAt (cotangentShiftLevelIncl c) L z := fun z ↦ by
    have hsum : cotangentShiftLevelIncl c = fun w ↦ L w + ((0, 0), (0, c)) := by
      funext w; ext <;> simp [L, cotangentShiftLevelIncl]
    rw [hsum]
    exact L.hasFDerivAt.add_const _
  have hp_fderiv : ∀ z, HasFDerivAt (@Prod.fst (ℝ × ℝ) ℝ)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) z :=
    fun _ ↦ (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have hι_inj : ∀ z, Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (cotangentShiftLevelIncl c) z) := fun z ↦
    TauCeti.injective_mvfderiv_iff.mp fun u v huv ↦ by
      rw [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
        (hι_fderiv z).fderiv] at huv
      refine (NormedSpace.fromTangentSpace z).injective ?_
      rw [NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z u,
        NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z v]
      ext
      · exact congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1) huv
      · exact congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.2) huv
      · exact congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.1) huv
  have hrange : ∀ z,
      LinearMap.range
        (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
          (cotangentShiftLevelIncl c) z).toLinearMap =
        LinearMap.ker (hμ.differential (cotangentShiftLevelIncl c z)) := by
    intro z
    refine le_antisymm (hμ.range_mfderiv_le_ker_differential_of_comp_eq_const hι hlevel z) ?_
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv1 : hμ.differential (cotangentShiftLevelIncl c z) v 1 = 0 :=
      LinearMap.congr_fun hv 1
    have hμ1 : (fun y : (ℝ × ℝ) × (ℝ × ℝ) ↦ μ y 1) = fun y ↦ y.2.2 := by
      funext y; rw [hμ_val, one_mul]
    have hd1 : HasFDerivAt (fun y : (ℝ × ℝ) × (ℝ × ℝ) ↦ y.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
        (cotangentShiftLevelIncl c z) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt
    rw [hμ.differential_apply, hμ1, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hd1.fderiv] at hv1
    let w : (ℝ × ℝ) × ℝ :=
      ((NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c z) v).1,
        (NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c z) v).2.1)
    refine ⟨(NormedSpace.fromTangentSpace z).symm w, ?_⟩
    apply (NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c z)).injective
    simp only [ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, (hι_fderiv z).fderiv]
    change L w = NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c z) v
    ext
    · rfl
    · rfl
    · rfl
    · exact hv1.symm
  have hp_sub : IsSubmersion 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (@Prod.fst (ℝ × ℝ) ℝ) :=
    ((Manifold.isSubmersionOfComplement_iff (F := ℝ)).mpr fun q ↦
      .mk_of_continuousAt continuous_fst.continuousAt
        (ContinuousLinearEquiv.refl ℝ ((ℝ × ℝ) × ℝ))
        (chartAt ((ℝ × ℝ) × ℝ) q) (chartAt (ℝ × ℝ) q.1)
        (mem_chart_source _ q) (mem_chart_source _ q.1)
        (IsManifold.chart_mem_maximalAtlas q) (IsManifold.chart_mem_maximalAtlas q.1)
        fun _ _ ↦ rfl).isSubmersion
  have hsurj : Surjective (@Prod.fst (ℝ × ℝ) ℝ) := fun q ↦ ⟨(q, 0), rfl⟩
  have hvert : ∀ z : (ℝ × ℝ) × ℝ,
      ((mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) (@Prod.fst (ℝ × ℝ) ℝ) z).ker).map
        (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
          (cotangentShiftLevelIncl c) z).toLinearMap =
        a.orbitTangent (cotangentShiftLevelIncl c z) := by
    intro z
    ext v
    rw [Submodule.mem_map, InfinitesimalAction.mem_orbitTangent_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu0 : (NormedSpace.fromTangentSpace z u).1 = 0 := by
        rw [LinearMap.mem_ker] at hu
        have hm := congrArg (NormedSpace.fromTangentSpace z.1) hu
        simpa only [map_zero, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, (hp_fderiv z).fderiv,
          ContinuousLinearMap.coe_fst'] using hm
      refine ⟨(NormedSpace.fromTangentSpace z u).2, ?_⟩
      apply (NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c z)).injective
      simp only [a, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, (hι_fderiv z).fderiv,
        InfinitesimalAction.translation_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)]
      change cotangentShiftGenerator (NormedSpace.fromTangentSpace z u).2 =
        L (NormedSpace.fromTangentSpace z u)
      ext <;> simp [L, hu0]
    · rintro ⟨t, rfl⟩
      refine ⟨(NormedSpace.fromTangentSpace z).symm ((0, 0), t), ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        apply (NormedSpace.fromTangentSpace z.1).injective
        simp only [map_zero, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, (hp_fderiv z).fderiv,
          ContinuousLinearMap.coe_fst']
        rfl
      · apply (NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c z)).injective
        simp only [a, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, (hι_fderiv z).fderiv,
          InfinitesimalAction.translation_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)]
        rfl
  have hconn : ∀ q : ℝ × ℝ, IsPreconnected ((@Prod.fst (ℝ × ℝ) ℝ) ⁻¹' {q}) := by
    intro q
    have hfib : (@Prod.fst (ℝ × ℝ) ℝ) ⁻¹' {q} = (fun s : ℝ ↦ (q, s)) '' univ := by
      ext ⟨y, s⟩; simp [eq_comm]
    rw [hfib]
    exact isPreconnected_univ.image _ (Continuous.prodMk_right q).continuousOn
  have hpull : SmoothForm.mpullback (@Prod.fst (ℝ × ℝ) ℝ) hp σ₂ =
      SmoothForm.mpullback (cotangentShiftLevelIncl c) hι σ₄ := by
    rw [SmoothBundleForm.ext_eval₂_iff]
    intro z u w
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      ω₂.eval₂_constSmooth_mfderiv_eq, ω₄.eval₂_constSmooth_mfderiv_eq,
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      (hp_fderiv z).fderiv, (hι_fderiv z).fderiv]
    simp [ω₄, ω₂, L]
  obtain ⟨σ_red, ⟨hσ_red, hσ_red_pull⟩, huniq⟩ :=
    hμ.existsUnique_marsdenWeinstein_reduction_of_isPreconnected_fiber hσ₄ hι hι_inj hrange
      hp_sub hsurj hvert hconn
  have hσ₂_eq : σ₂ = σ_red := huniq σ₂ ⟨hσ₂, hpull⟩
  have hfree : Injective (fun ξ : ℝ ↦ a ξ (cotangentShiftLevelIncl c ((0, 0), 0))) := by
    intro s t hst
    have hm := congrArg (NormedSpace.fromTangentSpace (cotangentShiftLevelIncl c ((0, 0), 0))) hst
    simp only [a, InfinitesimalAction.translation_apply] at hm
    exact congrArg (fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.2.1) hm
  have hdim := (hμ.finrank_marsdenWeinstein_reduction hσ₄.isNondegenerate
    (hι_inj ((0, 0), 0)) (hrange ((0, 0), 0)) hp_sub (hvert ((0, 0), 0)) hfree).2
  refine ⟨hlevel, hpull, fun τ hτ hτ_pull ↦ (huniq τ ⟨hτ, hτ_pull⟩).trans hσ₂_eq.symm, hdim,
    fun z ↦ ?_⟩
  let f₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦ x.1.1
  let f₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦ x.1.2 + x.2.2 ^ 2 / 2
  let F₁ : ℝ × ℝ → ℝ := Prod.fst
  let F₂ : ℝ × ℝ → ℝ := fun q ↦ q.2 + c ^ 2 / 2
  have hf₁ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ) ∞ f₁ :=
    (contDiff_fst.comp contDiff_fst).contMDiff
  have hf₂ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ) ∞ f₂ :=
    ((contDiff_snd.comp contDiff_fst).add
      (((contDiff_snd.comp contDiff_snd).pow 2).div_const 2)).contMDiff
  have hF₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F₁ := contDiff_fst.contMDiff
  have hF₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ F₂ :=
    (contDiff_snd.add contDiff_const).contMDiff
  have hf₁F₁ : f₁ ∘ cotangentShiftLevelIncl c = F₁ ∘ (@Prod.fst (ℝ × ℝ) ℝ) := rfl
  have hf₂F₂ : f₂ ∘ cotangentShiftLevelIncl c = F₂ ∘ (@Prod.fst (ℝ × ℝ) ℝ) := rfl
  have hinv₂ : ∀ ξ : ℝ, mvfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) f₂
      (cotangentShiftLevelIncl c z) (a ξ (cotangentShiftLevelIncl c z)) = 0 := by
    intro ξ
    have hdf₂ : HasFDerivAt f₂
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
          c • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))
        (cotangentShiftLevelIncl c z) := by
      have hp1 : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))
          (cotangentShiftLevelIncl c z) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt
      have hp2 : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
          (cotangentShiftLevelIncl c z) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt
      have hsq : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.2 ^ 2 / 2)
          (c • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))
          (cotangentShiftLevelIncl c z) := by
        have hmul := (hp2.pow 2).mul_const (2⁻¹ : ℝ)
        have hfn : (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.2 ^ 2 / 2) =
            fun x ↦ x.2.2 ^ 2 * 2⁻¹ := by
          funext x; exact div_eq_mul_inv _ _
        rw [hfn]
        refine hmul.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        simp [cotangentShiftLevelIncl]
        ring
      exact hp1.add hsq
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hdf₂.fderiv, InfinitesimalAction.translation_apply]
    simp
  have hpb := hμ.marsdenWeinstein_poissonBracket_descent hσ₄.isNondegenerate
    hσ₂.isNondegenerate hι (hrange z) hp_sub hpull hf₁ hF₁ hf₂ hF₂ hf₁F₁ hf₂F₂ hinv₂
  refine ⟨hpb, ?_⟩
  rw [hσ₂.isNondegenerate.poissonBracket_eq_mvfderiv]
  have hdF₁ : mvfderiv 𝓘(ℝ, ℝ × ℝ) F₁ z.1
      ((NormedSpace.fromTangentSpace z.1).symm (1, 0)) = 1 := by
    have hd1 : HasFDerivAt F₁ (ContinuousLinearMap.fst ℝ ℝ ℝ) z.1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hd1.fderiv]
    rfl
  have hXF₂ : σ₂.IsHamiltonianVectorField F₂
      (fun q : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace q).symm (1, 0)) := by
    rw [SmoothTwoForm.isHamiltonianVectorField_iff]
    intro q v
    have hdF₂ : HasFDerivAt F₂ (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add_const _
    rw [ω₂.fromTangentSpace_constSmooth_apply, ContinuousLinearEquiv.apply_symm_apply,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hdF₂.fderiv]
    simp [ω₂]
  have hXF₂_eq : σ₂.hamiltonianVectorField F₂ z.1 =
      (NormedSpace.fromTangentSpace z.1).symm (1, 0) :=
    (congrFun (hσ₂.isNondegenerate.isHamiltonianVectorField_iff_eq.mp hXF₂) z.1).symm
  rw [hXF₂_eq, hdF₁]

end CotangentShiftWitness

end Symplectic
