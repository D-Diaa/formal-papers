/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Polar Isometric Actions, Orbit Equivalence, and the Killing-Field Koszul Criterion

Riemannian foundations for polar isometric actions, orbit equivalence of isometric actions, and
the Killing-field Koszul and Díaz-Ramos--Kollross criteria:

1. **Killing-field Koszul identity & left-invariant Lie group polarity**: three Killing fields
   satisfy $2\langle \nabla_U Y, Z \rangle = \langle [U, Y], Z \rangle + \langle [Y, Z], U \rangle
   + \langle [U, Z], Y \rangle$, reducing left-invariant Lie group polarity on $\mathfrak{s}$ to
   $\langle [X, V], W \rangle + \langle [W, X], V \rangle = 0$ with 2D basis reduction.
2. **Orbit equivalence & Ha--Lee criterion**: `AreOrbitEquivalent` on `Subgroup (Isom I M)`,
   unique semidirect factorization $\Phi = L_{\Phi(1)} \circ \varphi$ when
   $L(G) \trianglelefteq \mathrm{Isom}(G)$, and exact orbit-equivalence characterization.
3. **Totally geodesic immersions, polar actions, and Díaz-Ramos--Kollross**: geodesic preservation,
   Gauss--Codazzi curvature invariance, forward derivative vanishing, and converse propagation
   along geodesics (via Jacobi Wronskian conservation) and globally (via Hopf--Rinow).
4. **Euclidean witnesses**: polar vertical translations and $\mathrm{SO}(2)$ rotations on
   $\mathbb{R}^3$, and non-polarity of the screw motion for every section of dimension $\ge 2$.

## Main definitions

* `PaperLib.Geometry.Riemannian.AreOrbitEquivalent`,
  `PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion`,
  `PaperLib.Geometry.Riemannian.orbitTangentVectors`,
  `PaperLib.Geometry.Riemannian.IsPolarActionWithSection`: orbit equivalence, totally geodesic
  immersions, orbit tangent vectors, and polar actions with sections.
* `PaperLib.Geometry.Riemannian.zTranslationIsom`,
  `PaperLib.Geometry.Riemannian.zTranslationSubgroup`, `PaperLib.Geometry.Riemannian.xzPlaneIncl`,
  `PaperLib.Geometry.Riemannian.zRotationIsom`, `PaperLib.Geometry.Riemannian.zRotationSubgroup`,
  `PaperLib.Geometry.Riemannian.screwIsom`, `PaperLib.Geometry.Riemannian.screwSubgroup`,
  `PaperLib.Geometry.Riemannian.screwKillingField`: Euclidean witnesses.

## Main results

* `PaperLib.Geometry.Riemannian.two_mul_inner_leviCivita_of_isKillingField`,
  `PaperLib.Geometry.Riemannian.two_mul_inner_leviCivita_mulRightInvariantVectorField`,
  `PaperLib.Geometry.Riemannian.inner_leviCivita_mulRightInvariantVectorField_eq_zero_iff`,
  `PaperLib.Geometry.Riemannian.forall_bilin_bracket_pairing_eq_zero_iff_of_span_pair`,
  `PaperLib.Geometry.Riemannian.forall_bracket_pairing_eq_zero_iff_of_span_pair`:
  Killing-field Koszul identity, left-invariant specialization, and 2D basis reduction.
* `PaperLib.Geometry.Riemannian.areOrbitEquivalent_of_conj`,
  `PaperLib.Geometry.Riemannian.isGroupAut_of_stabilizer_of_normal_mulLeftIsom`,
  `PaperLib.Geometry.Riemannian.isom_eq_mulLeftIsom_mul_aut`,
  `PaperLib.Geometry.Riemannian.areOrbitEquivalent_mulLeftIsom_iff`:
  conjugacy orbit equivalence and the Ha--Lee normal-left-translation criterion.
* `PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion.isGeodesicCurve_comp`,
  `PaperLib.Geometry.Riemannian.curvatureTensor_mfderiv_eq_of_isTotallyGeodesicImmersion`,
  `PaperLib.Geometry.Riemannian.IsPolarActionWithSection`
  (`.inner_leviCivitaConnection_mfderiv_eq_zero`),
  `PaperLib.Geometry.Riemannian.isJacobiFieldOn_mfderiv_of_isTotallyGeodesicImmersion`,
  `PaperLib.Geometry.Riemannian.jacobi_orthogonal_along_geodesic`,
  `PaperLib.Geometry.Riemannian.forall_inner_killingField_mfderiv_eq_zero_of_completeSpace`:
  geodesic preservation, Gauss--Codazzi invariance, and Díaz-Ramos--Kollross criteria.
* `PaperLib.Geometry.Riemannian.isTotallyGeodesicImmersion_linearIsometry`,
  `PaperLib.Geometry.Riemannian.isPolarActionWithSection_zTranslationSubgroup`,
  `PaperLib.Geometry.Riemannian.isPolarActionWithSection_zRotationSubgroup`,
  `PaperLib.Geometry.Riemannian.isKillingField_screwKillingField`,
  `PaperLib.Geometry.Riemannian.not_isPolarActionWithSection_screwSubgroup`:
  polarity of vertical translations and $\mathrm{SO}(2)$ rotations, and non-polarity of screw
  motion.

## References

* Richard S. Palais and Chuu-Lian Terng, *Critical Point Theory and Submanifold Geometry*,
  Springer, 1988, `doi:10.1007/bfb0087442`.
* Jiri Dadok, *Polar Coordinates Induced by Actions of Compact Lie Groups*,
  Trans. Amer. Math. Soc. (1985), `doi:10.1090/s0002-9947-1985-0773051-1`.
* Jürgen Berndt, Sergio Console, and Carlos E. Olmos, *Submanifolds and Holonomy*,
  CRC Press, 2003, `doi:10.1201/9780203499153`.
* Marcos M. Alexandrino and Renato G. Bettiol, *Lie Groups and Geometric Aspects of Isometric
  Actions*, Springer, 2015, `doi:10.1007/978-3-319-16613-1`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Set VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

open TauCeti TauCeti.Manifold

/-! ### 1. Killing-field Koszul identity and left-invariant Lie group polarity -/

section KillingKoszul

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Killing-field Koszul identity.** On any smooth Riemannian manifold, three Killing vector
fields $U, Y, Z$ satisfy
$2 \langle \nabla_U Y, Z \rangle = \langle [U, Y], Z \rangle + \langle [Y, Z], U \rangle
+ \langle [U, Z], Y \rangle$ at every point. -/
theorem two_mul_inner_leviCivita_of_isKillingField
    {U Y Z : Π x : M, TangentSpace I x}
    (hU : IsKillingField I U) (hY : IsKillingField I Y) (hZ : IsKillingField I Z) (x : M) :
    2 * inner ℝ (leviCivitaConnection I M Y x (U x)) (Z x) =
      inner ℝ (mlieBracket I U Y x) (Z x) +
        inner ℝ (mlieBracket I Y Z x) (U x) +
        inner ℝ (mlieBracket I U Z x) (Y x) := by
  have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (hU.contMDiff.mdifferentiable (by simp) x)
    (hY.contMDiff.mdifferentiable (by simp) x)
    (hZ.contMDiff.mdifferentiable (by simp) x)
  rw [koszul_apply, hU.mvfderiv_inner hY.contMDiff hZ.contMDiff x,
    hY.mvfderiv_inner hZ.contMDiff hU.contMDiff x,
    hZ.mvfderiv_inner hU.contMDiff hY.contMDiff x,
    mlieBracket_swap_apply (V := Y) (W := U), mlieBracket_swap_apply (V := Z) (W := U),
    mlieBracket_swap_apply (V := Z) (W := Y), inner_neg_right, inner_neg_left, inner_neg_right,
    real_inner_comm (mlieBracket I U Z x) (Y x), real_inner_comm (mlieBracket I U Y x) (Z x),
    real_inner_comm (mlieBracket I Y Z x) (U x)] at hk
  linarith

end KillingKoszul

section BilinearLiePairing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Two-dimensional basis reduction for the Lie-algebra polarity pairing.** For any bilinear
form $g \colon L \to_R L \to_R R$ on a Lie algebra $L$, the pairing
$(V', W') \mapsto g([X, V'], W') + g([W', X], V')$ is alternating, so it vanishes on
$\mathrm{span}_R\{V, W\} \times \mathrm{span}_R\{V, W\}$ iff it vanishes on $(V, W)$. -/
theorem forall_bilin_bracket_pairing_eq_zero_iff_of_span_pair
    (g : L →ₗ[R] L →ₗ[R] R) (X V W : L) :
    (∀ V' ∈ Submodule.span R ({V, W} : Set L), ∀ W' ∈ Submodule.span R ({V, W} : Set L),
        g ⁅X, V'⁆ W' + g ⁅W', X⁆ V' = 0) ↔
      g ⁅X, V⁆ W + g ⁅W, X⁆ V = 0 := by
  have hdiag (u : L) : g ⁅X, u⁆ u + g ⁅u, X⁆ u = 0 := by
    rw [← lie_skew X u, map_neg, LinearMap.neg_apply, neg_add_cancel]
  have hswap : g ⁅X, W⁆ V + g ⁅V, X⁆ W = -(g ⁅X, V⁆ W + g ⁅W, X⁆ V) := by
    rw [← lie_skew W X, ← lie_skew X V, map_neg, map_neg, LinearMap.neg_apply,
      LinearMap.neg_apply]
    ring
  refine ⟨fun h ↦ h V (Submodule.subset_span (by simp)) W (Submodule.subset_span (by simp)),
    fun h V' hV' W' hW' ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hV'
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hW'
  simp only [lie_add, add_lie, lie_smul, smul_lie, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  linear_combination (a * c) * hdiag V + (b * d) * hdiag W + (b * c) * hswap + (a * d - b * c) * h

end BilinearLiePairing

section LeftInvariantKillingKoszul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]

/-- **Left-invariant Lie group Killing-field Koszul identity.** For any left-invariant Riemannian
metric on a smooth Lie group $G$ and any $V, X, W \in T_1 G$,
$2\langle \nabla_V X^R, W \rangle = \langle [X, V], W \rangle + \langle [W, X], V \rangle
+ \langle [W, V], X \rangle$. -/
theorem two_mul_inner_leviCivita_mulRightInvariantVectorField
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (V X W : TangentSpace I (1 : G)) :
    2 * inner ℝ (leviCivitaConnection I G (mulRightInvariantVectorField X) 1 V) W =
      inner ℝ ⁅X, V⁆ W + inner ℝ ⁅W, X⁆ V + inner ℝ ⁅W, V⁆ X := by
  have hK := two_mul_inner_leviCivita_of_isKillingField
    (isKillingField_mulRightInvariantVectorField hL V)
    (isKillingField_mulRightInvariantVectorField hL X)
    (isKillingField_mulRightInvariantVectorField hL W) (1 : G)
  have hbr (a b : TangentSpace I (1 : G)) :
      mlieBracket I (mulRightInvariantVectorField a) (mulRightInvariantVectorField b) 1 =
        ⁅b, a⁆ := by
    rw [GroupLieAlgebra.mlieBracket_mulRightInvariantVectorField, Pi.neg_apply,
      mulRightInvariantVectorField_one, ← lie_skew b a]
  simpa only [mulRightInvariantVectorField_one, hbr] using hK

/-- For a Lie subalgebra $\mathfrak{s} \le \mathfrak{g}$ and $X \in \mathfrak{s}^\perp$,
$2\langle \nabla_V X^R, W \rangle = \langle [X, V], W \rangle + \langle [W, X], V \rangle$. -/
theorem two_mul_inner_leviCivita_mulRightInvariantVectorField_of_mem_orthogonal
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (𝔰 : LieSubalgebra ℝ (TangentSpace I (1 : G)))
    {V W X : TangentSpace I (1 : G)}
    (hV : V ∈ 𝔰) (hW : W ∈ 𝔰) (hX : X ∈ 𝔰.toSubmoduleᗮ) :
    2 * inner ℝ (leviCivitaConnection I G (mulRightInvariantVectorField X) 1 V) W =
      inner ℝ ⁅X, V⁆ W + inner ℝ ⁅W, X⁆ V := by
  rw [two_mul_inner_leviCivita_mulRightInvariantVectorField hL V X W,
    Submodule.inner_right_of_mem_orthogonal (𝔰.lie_mem hW hV) hX, add_zero]

/-- **Exact polarity equivalence at the identity.** For $V, W \in \mathfrak{s}$ and
$X \in \mathfrak{s}^\perp$, $\langle \nabla_V X^R, W \rangle = 0$ iff
$\langle [X, V], W \rangle + \langle [W, X], V \rangle = 0$. -/
theorem inner_leviCivita_mulRightInvariantVectorField_eq_zero_iff
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (𝔰 : LieSubalgebra ℝ (TangentSpace I (1 : G)))
    {V W X : TangentSpace I (1 : G)}
    (hV : V ∈ 𝔰) (hW : W ∈ 𝔰) (hX : X ∈ 𝔰.toSubmoduleᗮ) :
    inner ℝ (leviCivitaConnection I G (mulRightInvariantVectorField X) 1 V) W = 0 ↔
      inner ℝ ⁅X, V⁆ W + inner ℝ ⁅W, X⁆ V = 0 := by
  have h := two_mul_inner_leviCivita_mulRightInvariantVectorField_of_mem_orthogonal hL 𝔰 hV hW hX
  constructor <;> intro h0 <;> linarith

end LeftInvariantKillingKoszul

section LieGroupPairing

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]

/-- **Two-dimensional basis reduction in the tangent Lie algebra.** On $\mathrm{span}_{\mathbb{R}}
\{V, W\} \subseteq T_1 G$, the inner-product polarity pairing vanishes iff it vanishes on
$(V, W)$. -/
theorem forall_bracket_pairing_eq_zero_iff_of_span_pair
    (X V W : TangentSpace I (1 : G)) :
    (∀ V' ∈ Submodule.span ℝ ({V, W} : Set (TangentSpace I (1 : G))),
      ∀ W' ∈ Submodule.span ℝ ({V, W} : Set (TangentSpace I (1 : G))),
        inner ℝ ⁅X, V'⁆ W' + inner ℝ ⁅W', X⁆ V' = 0) ↔
      inner ℝ ⁅X, V⁆ W + inner ℝ ⁅W, X⁆ V = 0 := by
  simpa only [innerₗ_apply_apply] using
    forall_bilin_bracket_pairing_eq_zero_iff_of_span_pair (innerₗ (TangentSpace I (1 : G))) X V W

end LieGroupPairing

/-! ### 2. Orbit equivalence and the Ha--Lee normal left-translation criterion -/

section OrbitEquivalence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Two subgroups $H_1, H_2 \le \mathrm{Isom}(M)$ are *orbit equivalent* if an ambient isometry
$\Phi \in \mathrm{Isom}(M)$ carries every $H_1$-orbit onto an $H_2$-orbit. -/
@[expose]
def AreOrbitEquivalent (H₁ H₂ : Subgroup (Isom I M)) : Prop :=
  ∃ Φ : Isom I M, ∀ p : M, Φ '' MulAction.orbit H₁ p = MulAction.orbit H₂ (Φ p)

@[grind =]
theorem areOrbitEquivalent_iff (H₁ H₂ : Subgroup (Isom I M)) :
    AreOrbitEquivalent H₁ H₂ ↔
      ∃ Φ : Isom I M, ∀ p : M, Φ '' MulAction.orbit H₁ p = MulAction.orbit H₂ (Φ p) :=
  Iff.rfl

/-- Orbit equivalence is reflexive. -/
theorem AreOrbitEquivalent.refl (H₁ : Subgroup (Isom I M)) : AreOrbitEquivalent H₁ H₁ :=
  ⟨1, fun p ↦ by simp⟩

/-- Orbit equivalence is symmetric. -/
theorem AreOrbitEquivalent.symm {H₁ H₂ : Subgroup (Isom I M)}
    (h : AreOrbitEquivalent H₁ H₂) : AreOrbitEquivalent H₂ H₁ := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ⁻¹, fun q ↦ ?_⟩
  have hq := hΦ (Φ⁻¹ q)
  rw [RiemannianIsometry.inv_apply, Φ.apply_symm_apply] at hq
  ext y
  simp only [Set.mem_image, RiemannianIsometry.inv_apply, ← hq]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [Φ.symm_apply_apply] using hz
  · intro hy
    exact ⟨Φ y, ⟨y, hy, rfl⟩, Φ.symm_apply_apply y⟩

/-- Orbit equivalence is transitive. -/
theorem AreOrbitEquivalent.trans {H₁ H₂ H₃ : Subgroup (Isom I M)}
    (h₁₂ : AreOrbitEquivalent H₁ H₂) (h₂₃ : AreOrbitEquivalent H₂ H₃) :
    AreOrbitEquivalent H₁ H₃ := by
  obtain ⟨Φ, hΦ⟩ := h₁₂; obtain ⟨Ψ, hΨ⟩ := h₂₃
  refine ⟨Ψ * Φ, fun p ↦ ?_⟩
  rw [RiemannianIsometry.coe_mul, Set.image_comp, hΦ p, hΨ (Φ p)]; rfl

/-- Conjugate subgroups of $\mathrm{Isom}(M)$ are orbit equivalent. -/
theorem areOrbitEquivalent_of_conj {H₁ H₂ : Subgroup (Isom I M)} {Φ : Isom I M}
    (hconj : H₂ = H₁.map (MulAut.conj Φ).toMonoidHom) :
    AreOrbitEquivalent H₁ H₂ := by
  subst hconj
  refine ⟨Φ, fun p ↦ ?_⟩
  ext y
  simp only [Set.mem_image, MulAction.mem_orbit_iff, Subtype.exists, Subgroup.mk_smul,
    RiemannianIsometry.smul_def, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, rfl⟩
    exact ⟨Φ * h₁ * Φ⁻¹, ⟨h₁, hh₁, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, rfl⟩
    exact ⟨h₁ p, ⟨h₁, hh₁, rfl⟩, by simp⟩

end OrbitEquivalence

section HaLee

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)] [LieGroup I ∞ G]

/-- **Ha--Lee normal-left-translations theorem.** When left translations form a normal subgroup of
$\mathrm{Isom}(G)$, every isometry fixing $1$ is a group automorphism of $G$. -/
theorem isGroupAut_of_stabilizer_of_normal_mulLeftIsom
    {hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c}
    (hN : (TauCeti.mulLeftIsom hL).range.Normal)
    {φ : Isom I G} (hφ1 : φ 1 = 1) (g h : G) :
    φ (g * h) = φ g * φ h := by
  obtain ⟨k, hk⟩ := hN.conj_mem _ ⟨g, rfl⟩ φ
  have hφinv1 : φ⁻¹ 1 = 1 := by
    rw [RiemannianIsometry.inv_apply]
    calc φ.symm 1 = φ.symm (φ 1) := by rw [hφ1]
      _ = 1 := φ.symm_apply_apply 1
  have hk_eq : k = φ g := by
    simpa only [TauCeti.mulLeftIsom_apply, mul_one, RiemannianIsometry.mul_apply, hφinv1] using
      congrArg (fun Ψ : Isom I G ↦ Ψ 1) hk
  have h2 := congrArg (fun Ψ : Isom I G ↦ Ψ (φ h)) hk
  simp only [TauCeti.mulLeftIsom_apply, hk_eq, RiemannianIsometry.mul_apply,
    RiemannianIsometry.inv_apply, φ.symm_apply_apply] at h2
  exact h2.symm

/-- **Unique semidirect-product factorization of isometries.** When left translations form a normal
subgroup of $\mathrm{Isom}(G)$, every isometry factors uniquely as $L_{\Phi(1)} \circ \varphi$
where $\varphi \in \mathrm{Isom}(G)$ fixes $1$ and is a group automorphism of $G$. -/
theorem isom_eq_mulLeftIsom_mul_aut
    {hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c}
    (hN : (TauCeti.mulLeftIsom hL).range.Normal) (Φ : Isom I G) :
    ∃! φ : Isom I G,
      Φ = TauCeti.mulLeftIsom hL (Φ 1) * φ ∧ φ 1 = 1 ∧ ∀ x y : G, φ (x * y) = φ x * φ y := by
  let φ : Isom I G := (TauCeti.mulLeftIsom hL (Φ 1))⁻¹ * Φ
  have hφ_fac : Φ = TauCeti.mulLeftIsom hL (Φ 1) * φ := by simp [φ]
  have hφ1 : φ 1 = 1 := by
    have h1 := congrArg (fun Ψ : Isom I G ↦ Ψ 1) hφ_fac
    simp only [RiemannianIsometry.mul_apply, TauCeti.mulLeftIsom_apply] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one (Φ 1)).symm)
  refine ⟨φ, ⟨hφ_fac, hφ1, isGroupAut_of_stabilizer_of_normal_mulLeftIsom hN hφ1⟩, ?_⟩
  rintro φ' ⟨hfac', -, -⟩
  exact mul_left_cancel (hfac'.symm.trans hφ_fac)

/-- **Orbit-equivalence criterion for left-translation actions.** When $L(G) \trianglelefteq
\mathrm{Isom}(G)$, $L(H_1)$ and $L(H_2)$ are orbit equivalent iff $H_2 = g \varphi(H_1) g^{-1}$
for some $g \in G$ and isometric group automorphism $\varphi \in \mathrm{Isom}(G)$ fixing $1$. -/
theorem areOrbitEquivalent_mulLeftIsom_iff
    {hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c}
    (hN : (TauCeti.mulLeftIsom hL).range.Normal) (H₁ H₂ : Subgroup G) :
    AreOrbitEquivalent (H₁.map (TauCeti.mulLeftIsom hL)) (H₂.map (TauCeti.mulLeftIsom hL)) ↔
      ∃ g : G, ∃ φ : Isom I G,
        φ 1 = 1 ∧ (∀ x y : G, φ (x * y) = φ x * φ y) ∧
        ∀ h : G, h ∈ H₂ ↔ ∃ x ∈ H₁, h = g * φ x * g⁻¹ := by
  have horb (K : Subgroup G) (p y : G) :
      y ∈ MulAction.orbit (K.map (TauCeti.mulLeftIsom hL)) p ↔ ∃ k ∈ K, k * p = y := by
    simp only [MulAction.mem_orbit_iff, Subtype.exists, Subgroup.mk_smul,
      RiemannianIsometry.smul_def, Subgroup.mem_map]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hy⟩ ↦ ⟨k, hk, by simpa [TauCeti.mulLeftIsom_apply] using hy⟩,
      fun ⟨k, hk, hy⟩ ↦ ⟨TauCeti.mulLeftIsom hL k, ⟨k, hk, rfl⟩,
        by simpa [TauCeti.mulLeftIsom_apply] using hy⟩⟩
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨φ, ⟨hfac, hφ1, hφmul⟩, -⟩ := isom_eq_mulLeftIsom_mul_aut hN Φ
    have hΦ_apply (z : G) : Φ z = Φ 1 * φ z := by
      conv_lhs => rw [hfac]
      simp [TauCeti.mulLeftIsom_apply]
    refine ⟨Φ 1, φ, hφ1, hφmul, fun h ↦ ?_⟩
    have h1 := Set.ext_iff.mp (hΦ 1) (h * Φ 1)
    simp only [Set.mem_image, horb] at h1
    constructor
    · intro hh
      obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := h1.mpr ⟨h, hh, rfl⟩
      rw [mul_one, hΦ_apply] at hy
      exact ⟨x, hx, eq_mul_inv_iff_mul_eq.mpr hy.symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, hk_eq⟩ := h1.mp ⟨x, ⟨x, hx, mul_one x⟩, by rw [hΦ_apply]; group⟩
      exact (mul_right_cancel hk_eq) ▸ hk
  · rintro ⟨g, φ, -, hφmul, hH₂⟩
    refine ⟨TauCeti.mulLeftIsom hL g * φ, fun p ↦ ?_⟩
    ext y
    simp only [Set.mem_image, horb, RiemannianIsometry.mul_apply, TauCeti.mulLeftIsom_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g * φ x * g⁻¹, (hH₂ _).mpr ⟨x, hx, rfl⟩, by rw [hφmul]; group⟩
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hH₂ h).mp hh
      exact ⟨x * p, ⟨x, hx, rfl⟩, by rw [hφmul]; group⟩

end HaLee

/-! ### 3. Totally geodesic immersions, polar actions, and the Díaz-Ramos--Kollross criterion -/

section TotallyGeodesic

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]

variable (I_S I) in
/-- A $C^2$ isometric immersion $\varphi \colon S \to M$ is *totally geodesic* if its bilinear
second fundamental form vanishes identically: $\mathrm{II}_\varphi(x)(u, v) = 0$. -/
@[expose]
def IsTotallyGeodesicImmersion (φ : S → M) : Prop :=
  IsIsometricImmersion I_S I 2 φ ∧
    ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0

@[grind =]
theorem isTotallyGeodesicImmersion_iff {φ : S → M} :
    IsTotallyGeodesicImmersion I_S I φ ↔
      IsIsometricImmersion I_S I 2 φ ∧
        ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0 :=
  Iff.rfl

/-- Every totally geodesic isometric immersion is a $C^2$ isometric immersion. -/
theorem IsTotallyGeodesicImmersion.isIsometricImmersion {φ : S → M}
    (hφ : IsTotallyGeodesicImmersion I_S I φ) : IsIsometricImmersion I_S I 2 φ := hφ.1

theorem IsTotallyGeodesicImmersion.secondFundamentalForm_eq_zero {φ : S → M}
    (hφ : IsTotallyGeodesicImmersion I_S I φ) (x : S) (u v : TangentSpace I_S x) :
    manifoldSecondFundamentalForm I_S I φ x u v = 0 := hφ.2 x u v

/-- A totally geodesic isometric immersion maps geodesics on any open parameter set to geodesics in
the ambient manifold. -/
theorem IsTotallyGeodesicImmersion.isGeodesicCurveOn_comp [I_S.Boundaryless] [T2Space S]
    {φ : S → M} (hφ : IsTotallyGeodesicImmersion I_S I φ) {γ : ℝ → S} {s : Set ℝ}
    (hs : IsOpen s) (hγ : IsGeodesicCurveOn I_S γ s) :
    IsGeodesicCurveOn I (φ ∘ γ) s := by
  rw [isGeodesicCurveOn_iff_of_isOpen hs] at hγ ⊢
  refine ⟨hφ.1.contMDiff.comp_contMDiffOn hγ.1, fun t ht ↦ ?_⟩
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ t :=
    ((hγ.1.mdifferentiableOn (by norm_num)) t ht).mdifferentiableAt (hs.mem_nhds ht)
  have hvel_ev : curveVelocity I (φ ∘ γ) =ᶠ[𝓝 t]
      fun r ↦ mfderiv I_S I φ (γ r) (curveVelocity I_S γ r) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply r (hφ.1.mdifferentiableAt (by norm_num) (γ r))
      (((hγ.1.mdifferentiableOn (by norm_num)) r hr).mdifferentiableAt (hs.mem_nhds hr)) (1 : ℝ)
  rw [acceleration_def,
    alongCurve_congr (leviCivitaConnection I M) (φ ∘ γ) (curveVelocity I (φ ∘ γ)) hvel_ev,
    alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ.1 hγd
      (differentiableAt_sectionCoord_curveVelocity γ hγ.1 hs ht),
    ← acceleration_def, hγ.2 t ht, map_zero, hφ.2, add_zero]

/-- A totally geodesic isometric immersion maps every all-time geodesic in $S$ to an all-time
geodesic in $M$. -/
theorem IsTotallyGeodesicImmersion.isGeodesicCurve_comp [I_S.Boundaryless] [T2Space S]
    {φ : S → M} (hφ : IsTotallyGeodesicImmersion I_S I φ) {γ : ℝ → S}
    (hγ : IsGeodesicCurve I_S γ) :
    IsGeodesicCurve I (φ ∘ γ) :=
  isGeodesicCurveOn_univ.mp (hφ.isGeodesicCurveOn_comp isOpen_univ (isGeodesicCurveOn_univ.mpr hγ))

end TotallyGeodesic

section CurvatureAndPolar

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

private theorem alongCurve_alongCurve_mfderiv_eq_of_isTotallyGeodesicImmersion
    [I_S.Boundaryless] [T2Space S]
    {φ : S → M} (hφ : IsIsometricImmersion I_S I 3 φ)
    (hII : ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0)
    {W : Π y : S, TangentSpace I_S y} (hW_cmd : CMDiff ∞ (T% W))
    {G : ℝ → ℝ → S}
    (hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_S 2 (fun p : ℝ × ℝ ↦ G p.1 p.2) (0, 0)) :
    let γ₁ : ℝ → S := fun q ↦ G q 0
    alongCurve (leviCivitaConnection I M) (φ ∘ γ₁)
        (fun q ↦ alongCurve (leviCivitaConnection I M) (φ ∘ G q)
          (fun r ↦ mfderiv I_S I φ (G q r) (W (G q r))) 0) 0 =
      mfderiv I_S I φ (G 0 0)
        (alongCurve (leviCivitaConnection I_S S) γ₁
          (fun q ↦ alongCurve (leviCivitaConnection I_S S) (G q) (fun r ↦ W (G q r)) 0) 0) := by
  intro γ₁
  have hφ2 := hφ.of_le (r' := 2) (by norm_num)
  have hW_md (y : S) : MDiffAt (T% W) y := (hW_cmd y).mdifferentiableAt (by simp)
  have hγ₁_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ₁ 0 :=
    (ContMDiffAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ) hG
      (contMDiff_iff_contDiff.mpr
        (contDiff_id.prodMk contDiff_const : ContDiff ℝ 2 fun q : ℝ ↦ (q, (0 : ℝ)))).contMDiffAt
      ).mdifferentiableAt (by norm_num)
  have hG_q_nhds : ∀ᶠ q in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) I_S (G q) 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hG)] with q hq
    exact (hq.comp (0 : ℝ) (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 2) q)).contMDiffAt).mdifferentiableAt (by norm_num)
  let T_S : ∀ q, TangentSpace I_S (γ₁ q) := fun q ↦
    alongCurve (leviCivitaConnection I_S S) (G q) (fun r ↦ W (G q r)) 0
  have hT_S_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_S) γ₁ T_S (γ₁ 0)) 0 := by
    have hT_eq : T_S =ᶠ[𝓝 (0 : ℝ)]
        fun q ↦ leviCivitaConnection I_S S W (G q 0) (curveVelocity I_S (G q) 0) := by
      filter_upwards [hG_q_nhds] with q hq
      exact alongCurve_pullback (leviCivitaConnection I_S S) (G q) W
        (hasMFDerivAt_curveVelocity hq) (hW_md (G q 0))
    let e_S := trivializationAt E_S (TangentSpace I_S) (G 0 0)
    have hbase_S := FiberBundle.mem_baseSet_trivializationAt E_S (TangentSpace I_S) (G 0 0)
    let B_S : S → E_S →L[ℝ] E_S := fun y ↦
      (e_S.continuousLinearMap (RingHom.id ℝ) e_S
        (TotalSpace.mk' (E_S →L[ℝ] E_S) y (leviCivitaConnection I_S S W y))).2
    have hB_md : MDifferentiableAt I_S 𝓘(ℝ, E_S →L[ℝ] E_S) B_S (G 0 0) := by
      have eh_cmd : ContMDiffOn I_S 𝓘(ℝ, E_S →L[ℝ] E_S) 1 B_S e_S.baseSet := by
        rw [← (e_S.continuousLinearMap (RingHom.id ℝ) e_S).contMDiffOn_section_iff
          e_S.open_baseSet (by simp)]
        exact (CovariantDerivative.contMDiffOn_leviCivitaConnection (I := I_S) (M := S)
          (n := 1) (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp)
          (hW_cmd.of_le (by simp)).contMDiffOn).mono (Set.subset_univ _)
      exact (eh_cmd.contMDiffAt (e_S.open_baseSet.mem_nhds hbase_S)).mdifferentiableAt one_ne_zero
    refine ((MDifferentiableAt.comp (f := γ₁) (0 : ℝ) hB_md hγ₁_md).differentiableAt.clm_apply
      (hG.differentiableAt_sectionCoord_curveVelocity_snd hbase_S)).congr_of_eventuallyEq ?_
    filter_upwards [hT_eq,
      hγ₁_md.continuousAt.preimage_mem_nhds (e_S.open_baseSet.mem_nhds hbase_S)] with q hTq hqb
    rw [sectionCoord_apply, hTq, sectionCoord_apply]
    simp only [B_S, Bundle.Trivialization.continuousLinearMap_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply]
    rw [show γ₁ q = G q 0 from rfl, e_S.symmL_continuousLinearMapAt hqb]
  have hA_ev :
      (fun q ↦ alongCurve (leviCivitaConnection I M) (φ ∘ G q)
        (fun r ↦ mfderiv I_S I φ (G q r) (W (G q r))) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun q ↦ mfderiv I_S I φ (γ₁ q) (T_S q) := by
    filter_upwards [hG_q_nhds] with q hq
    rw [alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2 hq
      (differentiableAt_sectionCoord (G q) _ ((hW_md (G q 0)).comp 0 hq)
        (FiberBundle.mem_baseSet_trivializationAt E_S (TangentSpace I_S) (G q 0))), hII, add_zero]
  rw [alongCurve_congr (leviCivitaConnection I M) (φ ∘ γ₁) _ hA_ev,
    alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2 hγ₁_md hT_S_coord,
    hII, add_zero]

/-- **Gauss--Codazzi curvature identity for totally geodesic immersions.** For any $C^3$ totally
geodesic isometric immersion $\varphi \colon S \to M$,
$R^M_{\varphi(x)}(d\varphi u, d\varphi v) d\varphi w = d\varphi_x(R^S_x(u, v) w)$. -/
theorem curvatureTensor_mfderiv_eq_of_isTotallyGeodesicImmersion
    [I_S.Boundaryless] [T2Space S] [T2Space M]
    {φ : S → M} (hφ : IsIsometricImmersion I_S I 3 φ)
    (hII : ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0)
    (x : S) (u v w : TangentSpace I_S x) :
    (leviCivitaConnection I M).curvatureTensor (φ x)
        (mfderiv I_S I φ x u) (mfderiv I_S I φ x v) (mfderiv I_S I φ x w) =
      mfderiv I_S I φ x ((leviCivitaConnection I_S S).curvatureTensor x u v w) := by
  have hφ2 := hφ.of_le (r' := 2) (by norm_num)
  obtain ⟨W, hW_cmd, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I_S E_S ∞ w
  let F : ℝ → ℝ → S := fun q r ↦ riemannianExp I_S S x (q • u + r • v)
  have hF_cmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_S 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (0, 0) :=
    ((contMDiffAt_riemannianExp (by simp)).of_le (by simp)).comp (0, 0)
      (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ p.1 • u + p.2 • v).contMDiff.contMDiffAt
  have hF_q0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_S (fun q ↦ F q 0) 0 :=
    (ContMDiffAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ) hF_cmd
      (contMDiff_iff_contDiff.mpr
        (contDiff_id.prodMk contDiff_const : ContDiff ℝ 2 fun q : ℝ ↦ (q, (0 : ℝ)))).contMDiffAt
      ).mdifferentiableAt (by norm_num)
  have hF_0r : MDifferentiableAt 𝓘(ℝ, ℝ) I_S (fun r ↦ F 0 r) 0 :=
    (ContMDiffAt.comp (f := fun r : ℝ ↦ ((0 : ℝ), r)) (0 : ℝ) hF_cmd
      (contMDiff_iff_contDiff.mpr
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun r : ℝ ↦ ((0 : ℝ), r))).contMDiffAt
      ).mdifferentiableAt (by norm_num)
  have hvel_eq (a : TangentSpace I_S x) (γ : ℝ → S)
      (hEq : γ = fun t ↦ riemannianExp I_S S x (t • a)) : HEq (curveVelocity I_S γ 0) a := by
    subst hEq; rw [curveVelocity_riemannianExp_smul_zero]; rfl
  have hm1 := alongCurve_alongCurve_mfderiv_eq_of_isTotallyGeodesicImmersion hφ hII hW_cmd hF_cmd
  have hm2 := alongCurve_alongCurve_mfderiv_eq_of_isTotallyGeodesicImmersion hφ hII hW_cmd
    (G := fun r q ↦ F q r)
    (ContMDiffAt.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) (0, 0) hF_cmd
      (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ (p.2, p.1)).contMDiff.contMDiffAt)
  have hW_F : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_S.tangent 2
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E_S (F p.1 p.2) (W (F p.1 p.2))) (0, 0) :=
    ContMDiffAt.comp (f := fun p : ℝ × ℝ ↦ F p.1 p.2) (0, 0) ((hW_cmd (F 0 0)).of_le (by simp))
      hF_cmd
  have hφW_F : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E ((fun q r ↦ φ (F q r)) p.1 p.2)
        (mfderiv I_S I φ (F p.1 p.2) (W (F p.1 p.2)))) (0, 0) :=
    (ContMDiffAt.comp (f := fun p : ℝ × ℝ ↦ TotalSpace.mk' E_S (F p.1 p.2) (W (F p.1 p.2)))
      (0, 0) ((hφ.contMDiff.contMDiff_tangentMap (m := 2) (by norm_num)).contMDiffAt
        (x := TotalSpace.mk' E_S (F 0 0) (W (F 0 0)))) hW_F).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomm_S := alongCurve_alongCurve_sub_alongCurve_alongCurve (leviCivitaConnection I_S S)
    (f := F) (W := fun q r ↦ W (F q r)) hW_F
  have hcomm_M := alongCurve_alongCurve_sub_alongCurve_alongCurve (leviCivitaConnection I M)
    (f := fun q r ↦ φ (F q r)) (W := fun q r ↦ mfderiv I_S I φ (F q r) (W (F q r))) hφW_F
  have hvel_φ {γ : ℝ → S} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ 0) :
      curveVelocity I (fun t ↦ φ (γ t)) 0 = mfderiv I_S I φ (γ 0) (curveVelocity I_S γ 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 (hφ2.mdifferentiableAt (by norm_num) (γ 0)) hγ (1 : ℝ)
  rw [hvel_φ hF_q0, hvel_φ hF_0r] at hcomm_M
  have hcast : ∀ (y : S) (_ : y = x) (u' v' : TangentSpace I_S y), HEq u' u → HEq v' v →
      (leviCivitaConnection I M).curvatureTensor (φ y)
          (mfderiv I_S I φ y u') (mfderiv I_S I φ y v') (mfderiv I_S I φ y (W y)) =
        mfderiv I_S I φ y ((leviCivitaConnection I_S S).curvatureTensor y u' v' (W y)) →
      (leviCivitaConnection I M).curvatureTensor (φ x)
          (mfderiv I_S I φ x u) (mfderiv I_S I φ x v) (mfderiv I_S I φ x w) =
        mfderiv I_S I φ x ((leviCivitaConnection I_S S).curvatureTensor x u v w) := by
    rintro y rfl u' v' hu' hv' h
    rcases heq_iff_eq.mp hu' with rfl; rcases heq_iff_eq.mp hv' with rfl; rwa [hWx] at h
  refine hcast (F 0 0) (by simp [F]) _ _
    (hvel_eq u (fun q ↦ F q 0) (funext fun q ↦ by simp [F]))
    (hvel_eq v (fun r ↦ F 0 r) (funext fun r ↦ by simp [F])) ?_
  rw [← hcomm_M, ← hcomm_S, map_sub]; dsimp only at hm1 hm2
  exact congrArg₂ (· - ·) hm1 hm2

end CurvatureAndPolar

section PolarActionDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Tangent vectors at $x \in M$ to the $K$-orbit $K \cdot x$, realized as velocities at $t = 0$
of curves differentiable at $0$ remaining inside $K \cdot x$. -/
@[expose]
def orbitTangentVectors (K : Subgroup (Isom I M)) (x : M) : Set (TangentSpace I x) :=
  {v | ∃ γ : ℝ → M, γ 0 = x ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 ∧
    (∀ t : ℝ, γ t ∈ MulAction.orbit K x) ∧ curveVelocity I γ 0 = v}

@[grind =]
theorem mem_orbitTangentVectors_iff {K : Subgroup (Isom I M)} {x : M} {v : TangentSpace I x} :
    v ∈ orbitTangentVectors I K x ↔
      ∃ γ : ℝ → M, γ 0 = x ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 ∧
        (∀ t : ℝ, γ t ∈ MulAction.orbit K x) ∧ curveVelocity I γ 0 = v :=
  Iff.rfl

/-- The zero tangent vector is always tangent to the orbit. -/
theorem zero_mem_orbitTangentVectors (K : Subgroup (Isom I M)) (x : M) :
    (0 : TangentSpace I x) ∈ orbitTangentVectors I K x :=
  ⟨fun _ ↦ x, rfl, mdifferentiableAt_const, fun _ ↦ MulAction.mem_orbit_self x, by
    rw [curveVelocity_apply, mfderiv_const]; rfl⟩

/-- The set of orbit tangent vectors is closed under real scalar multiplication. -/
theorem smul_mem_orbitTangentVectors {K : Subgroup (Isom I M)} {x : M} {v : TangentSpace I x}
    (hv : v ∈ orbitTangentVectors I K x) (c : ℝ) :
    c • v ∈ orbitTangentVectors I K x := by
  obtain ⟨γ, hγ0, hγd, hγorb, rfl⟩ := hv
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hγ' : HasMFDerivAt 𝓘(ℝ, ℝ) I γ (c * 0)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0)) := by
    rw [mul_zero]; exact hasMFDerivAt_curveVelocity hγd
  have hcomp := hγ'.comp (0 : ℝ) hlin.hasFDerivAt.hasMFDerivAt
  refine ⟨fun t ↦ γ (c * t), by simp [hγ0], hcomp.mdifferentiableAt, fun t ↦ hγorb (c * t), ?_⟩
  rw [curveVelocity_apply, show (fun t ↦ γ (c * t)) = γ ∘ (fun t : ℝ ↦ c * t) from rfl,
    hcomp.mfderiv]
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0))
    ((ContinuousLinearMap.toSpanSingleton ℝ c) (1 : ℝ)) = c • curveVelocity I γ 0
  simp

end PolarActionDefs

section PolarActionCriteria

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]

variable (I I_S) in
/-- An isometric action of $K \le \mathrm{Isom}(M)$ is *polar with section* $\varphi \colon S \to M$
if $\varphi$ is a totally geodesic isometric immersion meeting every $K$-orbit orthogonally. -/
@[expose]
def IsPolarActionWithSection (K : Subgroup (Isom I M)) (φ : S → M) : Prop :=
  IsTotallyGeodesicImmersion I_S I φ ∧
    (∀ x : M, ∃ k ∈ K, ∃ s : S, k • x = φ s) ∧
    (∀ (s : S) (v : TangentSpace I (φ s)), v ∈ orbitTangentVectors I K (φ s) →
      ∀ w : TangentSpace I_S s, inner ℝ v (mfderiv I_S I φ s w) = 0)

@[grind =]
theorem isPolarActionWithSection_iff {K : Subgroup (Isom I M)} {φ : S → M} :
    IsPolarActionWithSection I I_S K φ ↔
      IsTotallyGeodesicImmersion I_S I φ ∧
        (∀ x : M, ∃ k ∈ K, ∃ s : S, k • x = φ s) ∧
        (∀ (s : S) (v : TangentSpace I (φ s)), v ∈ orbitTangentVectors I K (φ s) →
          ∀ w : TangentSpace I_S s, inner ℝ v (mfderiv I_S I φ s w) = 0) :=
  Iff.rfl

/-- For a polar action with section $\varphi \colon S \to M$, $d\varphi_s(T_s S)$ lies in the
orthogonal complement of the orbit tangent vectors at $\varphi(s)$. -/
theorem IsPolarActionWithSection.range_mfderiv_le_orthogonal {K : Subgroup (Isom I M)} {φ : S → M}
    (hP : IsPolarActionWithSection I I_S K φ) (s : S) :
    LinearMap.range (mfderiv I_S I φ s).toLinearMap ≤
      (Submodule.span ℝ (orbitTangentVectors I K (φ s)))ᗮ := by
  rintro _ ⟨w, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu => exact hP.2.2 s u hu w
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **Forward Díaz-Ramos--Kollross identity.** Along any totally geodesic isometric immersion
$\varphi \colon S \to M$, every ambient vector field $X$ differentiable at $\varphi(s)$ and
orthogonal to $d\varphi(TS)$ everywhere along $S$ satisfies
$\langle \nabla_{d\varphi_s u} X, d\varphi_s w \rangle = 0$ for all $u, w \in T_s S$. -/
theorem inner_leviCivitaConnection_mfderiv_eq_zero_of_isTotallyGeodesicImmersion
    [I_S.Boundaryless] [T2Space S]
    {φ : S → M} (hφ : IsTotallyGeodesicImmersion I_S I φ)
    {X : Π y : M, TangentSpace I y}
    (hX_orth : ∀ (s : S) (w : TangentSpace I_S s), inner ℝ (X (φ s)) (mfderiv I_S I φ s w) = 0)
    (s : S) (hX : MDiffAt (T% X) (φ s)) (u w : TangentSpace I_S s) :
    inner ℝ (leviCivitaConnection I M X (φ s) (mfderiv I_S I φ s u)) (mfderiv I_S I φ s w) = 0 := by
  set γ := maximalGeodesic I_S S s u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic s u
  have hs_nhds :=
    isOpen_geodesicInterval.mem_nhds (zero_mem_geodesicInterval (I := I_S) (p := s) (v := u))
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = s := maximalGeodesic_zero s u
  have hu_heq : HEq (curveVelocity I_S γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq
  let W : Π y : S, TangentSpace I_S y := FiberBundle.extend E_S w
  have hW0 : MDiffAt (T% W) (γ 0) := by
    rw [hγ0]; exact FiberBundle.mdifferentiableAt_extend I_S E_S w
  have hX0 : MDiffAt (T% X) ((φ ∘ γ) 0) := by change MDiffAt (T% X) (φ (γ 0)); rwa [hγ0]
  have hφγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (φ ∘ γ) 0 :=
    (hφ.1.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_diff
  have hX_coord := differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ X ((φ ∘ γ) r))
    (hX0.comp 0 hφγ_diff) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) ((φ ∘ γ) 0))
  have hW_S_coord := differentiableAt_sectionCoord γ (fun r ↦ W (γ r)) (hW0.comp 0 hγ_diff)
    (FiberBundle.mem_baseSet_trivializationAt E_S (TangentSpace I_S) (γ 0))
  have hd_metric := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    hφγ_diff hX_coord
    (hφ.1.contMDiff.contMDiffAt.differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hW_S_coord)
  have hd_zero : HasDerivAt
      (fun r ↦ inner ℝ (X ((φ ∘ γ) r)) (mfderiv I_S I φ (γ r) (W (γ r)))) 0 0 := by
    have hfun : (fun r ↦ inner ℝ (X ((φ ∘ γ) r)) (mfderiv I_S I φ (γ r) (W (γ r)))) =
        fun _ ↦ (0 : ℝ) := funext fun r ↦ hX_orth (γ r) (W (γ r))
    rw [hfun]; exact hasDerivAt_const 0 (0 : ℝ)
  have heq := hd_metric.unique hd_zero
  rw [alongCurve_pullback (leviCivitaConnection I M) (φ ∘ γ) X
      (hasMFDerivAt_curveVelocity hφγ_diff) hX0,
    alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ.1 hγ_diff hW_S_coord,
    hφ.2, add_zero] at heq
  have hvel_φ : curveVelocity I (φ ∘ γ) 0 = mfderiv I_S I φ (γ 0) (curveVelocity I_S γ 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 (hφ.1.mdifferentiableAt (by norm_num) (γ 0)) hγ_diff (1 : ℝ)
  simp only [Function.comp_apply, hvel_φ, hX_orth (γ 0), add_zero] at heq
  have hcast : ∀ (y : S) (_ : y = s) (v : TangentSpace I_S y), HEq v u →
      inner ℝ (leviCivitaConnection I M X (φ y) (mfderiv I_S I φ y v))
        (mfderiv I_S I φ y (W y)) = 0 →
      inner ℝ (leviCivitaConnection I M X (φ s) (mfderiv I_S I φ s u))
        (mfderiv I_S I φ s w) = 0 := by
    rintro y rfl v hv h0
    rcases heq_iff_eq.mp hv with rfl; simpa only [W, FiberBundle.extend_apply_self] using h0
  exact hcast (γ 0) hγ0 (curveVelocity I_S γ 0) hu_heq heq

/-- **Forward Díaz-Ramos--Kollross criterion for polar actions.** If $K$ acts polarly with section
$\varphi \colon S \to M$ and $X$ is a differentiable vector field tangent to $K$-orbits along
$\varphi(S)$, then $\langle \nabla_{d\varphi_s u} X, d\varphi_s w \rangle = 0$ for all $s \in S$
and $u, w \in T_s S$. -/
theorem IsPolarActionWithSection.inner_leviCivitaConnection_mfderiv_eq_zero
    [I_S.Boundaryless] [T2Space S]
    {K : Subgroup (Isom I M)} {φ : S → M} (hP : IsPolarActionWithSection I I_S K φ)
    {X : Π y : M, TangentSpace I y}
    (hX_orb : ∀ s : S, X (φ s) ∈ orbitTangentVectors I K (φ s))
    (s : S) (hX : MDiffAt (T% X) (φ s)) (u w : TangentSpace I_S s) :
    inner ℝ (leviCivitaConnection I M X (φ s) (mfderiv I_S I φ s u)) (mfderiv I_S I φ s w) = 0 :=
  inner_leviCivitaConnection_mfderiv_eq_zero_of_isTotallyGeodesicImmersion hP.1
    (fun s' w' ↦ hP.2.2 s' (X (φ s')) (hX_orb s') w') s hX u w

end PolarActionCriteria

section ConverseDiazRamosKollross

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

/-- Pushing a Jacobi field along a geodesic in $S$ forward through a $C^3$ totally geodesic
isometric immersion $\varphi \colon S \to M$ produces a Jacobi field along $\varphi \circ \gamma$
in $M$, with first covariant derivative $D^M (d\varphi(V)) = d\varphi(D^S V)$. -/
theorem isJacobiFieldOn_mfderiv_of_isTotallyGeodesicImmersion
    [I_S.Boundaryless] [T2Space S] [T2Space M]
    {φ : S → M} (hφ : IsIsometricImmersion I_S I 3 φ)
    (hII : ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0)
    {γ : ℝ → S} {V : ∀ r, TangentSpace I_S (γ r)} {s : Set ℝ} (hs : IsOpen s)
    (hV : IsJacobiFieldOn I_S γ V s) :
    IsJacobiFieldOn I (φ ∘ γ) (fun r ↦ mfderiv I_S I φ (γ r) (V r)) s ∧
      ∀ r ∈ s, alongCurveWithin (leviCivitaConnection I M) (φ ∘ γ)
          (fun t ↦ mfderiv I_S I φ (γ t) (V t)) s r =
        mfderiv I_S I φ (γ r) (alongCurveWithin (leviCivitaConnection I_S S) γ V s r) := by
  have hφ2 : IsTotallyGeodesicImmersion I_S I φ := ⟨hφ.of_le (by norm_num), hII⟩
  have hfirst (r : ℝ) (hr : r ∈ s) :
      alongCurveWithin (leviCivitaConnection I M) (φ ∘ γ)
          (fun t ↦ mfderiv I_S I φ (γ t) (V t)) s r =
        mfderiv I_S I φ (γ r) (alongCurveWithin (leviCivitaConnection I_S S) γ V s r) := by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds hr),
      alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds hr),
      alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2.1
        ((hV.isGeodesicCurveOn.mdifferentiableOn r hr).mdifferentiableAt (hs.mem_nhds hr))
        ((hV.differentiableWithinAt_sectionCoord hr).differentiableAt (hs.mem_nhds hr)),
      hII, add_zero]
  refine ⟨⟨hφ2.isGeodesicCurveOn_comp hs hV.isGeodesicCurveOn,
    ((hφ.contMDiff.contMDiff_tangentMap (m := 2) (by norm_num)).comp_contMDiffOn
      hV.contMDiffOn).congr fun _ _ ↦ rfl, fun r hr ↦ ?_⟩, hfirst⟩
  have hγd := (hV.isGeodesicCurveOn.mdifferentiableOn r hr).mdifferentiableAt (hs.mem_nhds hr)
  have hvel : curveVelocityWithin I (φ ∘ γ) s r =
      mfderiv I_S I φ (γ r) (curveVelocityWithin I_S γ s r) := by
    rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr),
      curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr), curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply r (hφ2.1.mdifferentiableAt (by norm_num) (γ r)) hγd (1 : ℝ)
  rw [alongCurveWithin_congr _ (φ ∘ γ) _
      (Filter.mem_of_superset (nhdsWithin_le_nhds (hs.mem_nhds hr)) fun t ht ↦ hfirst t ht)
      (hfirst r hr),
    alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds hr),
    alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2.1 hγd
      ((hV.differentiableWithinAt_sectionCoord_alongCurveWithin hr).differentiableAt
        (hs.mem_nhds hr)),
    hII, add_zero, ← alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds hr), hvel]
  simp only [Function.comp_apply]
  rw [curvatureTensor_mfderiv_eq_of_isTotallyGeodesicImmersion hφ hII,
    ← map_add, hV.equation r hr, map_zero]

/-- **Converse Díaz-Ramos--Kollross propagation along a geodesic.** Along a maximal geodesic
$\gamma$ in $S$ starting at $s_0$ with velocity $u$, a Killing field $X$ on $M$ with
$X(\varphi(s_0)) \perp d\varphi_{s_0}(T_{s_0} S)$ and
$\nabla^M_{d\varphi_{s_0} u} X \perp d\varphi_{s_0}(T_{s_0} S)$ remains orthogonal to
$d\varphi(TS)$ along the entire maximal interval of $\gamma$. -/
theorem jacobi_orthogonal_along_geodesic
    [I_S.Boundaryless] [T2Space S] [T2Space M]
    {φ : S → M} (hφ : IsIsometricImmersion I_S I 3 φ)
    (hII : ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0)
    {X : Π y : M, TangentSpace I y} (hX : IsKillingField I X)
    (s₀ : S) (u : TangentSpace I_S s₀)
    (hX₀ : ∀ w : TangentSpace I_S s₀, inner ℝ (X (φ s₀)) (mfderiv I_S I φ s₀ w) = 0)
    (hDX₀ : ∀ w : TangentSpace I_S s₀,
      inner ℝ (leviCivitaConnection I M X (φ s₀) (mfderiv I_S I φ s₀ u))
        (mfderiv I_S I φ s₀ w) = 0)
    {t : ℝ} (ht : t ∈ geodesicInterval I_S S s₀ u)
    (w : TangentSpace I_S (maximalGeodesic I_S S s₀ u t)) :
    inner ℝ (X (φ (maximalGeodesic I_S S s₀ u t)))
      (mfderiv I_S I φ (maximalGeodesic I_S S s₀ u t) w) = 0 := by
  let γ := maximalGeodesic I_S S s₀ u
  let J₀ := geodesicInterval I_S S s₀ u
  have hopen : IsOpen J₀ := isOpen_geodesicInterval
  have hconn : IsPreconnected J₀ := isPreconnected_geodesicInterval
  have h0mem : (0 : ℝ) ∈ J₀ := zero_mem_geodesicInterval
  have hgeo_from := isGeodesicCurveOnFrom_maximalGeodesic s₀ u
  have hφ2 : IsTotallyGeodesicImmersion I_S I φ := ⟨hφ.of_le (by norm_num), hII⟩
  let e := maximalGeodesicJacobiInitialDataEquiv s₀ u hopen.uniqueDiffOn hconn Subset.rfl ht
  let V := (e.symm (0, w)).val
  have hV_jac : IsJacobiFieldOn I_S γ V J₀ :=
    isJacobiFieldOn_of_mem_jacobiFieldSpace (e.symm (0, w))
  have hVt : V t = 0 := maximalGeodesicJacobiInitialDataEquiv_symm_apply_value
    s₀ u hopen.uniqueDiffOn hconn Subset.rfl ht 0 w
  have hDVt : alongCurveWithin (leviCivitaConnection I_S S) γ V J₀ t = w :=
    alongCurveWithin_maximalGeodesicJacobiInitialDataEquiv_symm
      s₀ u hopen.uniqueDiffOn hconn Subset.rfl ht 0 w
  obtain ⟨hφV_jac, hφV_deriv⟩ :=
    isJacobiFieldOn_mfderiv_of_isTotallyGeodesicImmersion hφ hII hopen hV_jac
  have hX_jac : IsJacobiFieldOn I (φ ∘ γ) (fun r ↦ X ((φ ∘ γ) r)) J₀ :=
    hX.isJacobiFieldOn (hφ2.isGeodesicCurveOn_comp hopen hgeo_from.isGeodesicCurveOn)
  have hW := hX_jac.wronskian_eq hφV_jac hconn h0mem ht
  rw [hφV_deriv t ht, hVt, map_zero, inner_zero_right, zero_sub, hDVt] at hW
  have hγ0 : γ 0 = s₀ := maximalGeodesic_zero s₀ u
  have hγ0_diff := (hgeo_from.hasMFDerivAt_zero (hopen.mem_nhds h0mem)).mdifferentiableAt
  have hφγ0_diff := (hφ2.1.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ0_diff
  have hDX_at0 : alongCurveWithin (leviCivitaConnection I M) (φ ∘ γ) (fun r ↦ X ((φ ∘ γ) r)) J₀ 0 =
      leviCivitaConnection I M X (φ (γ 0)) (mfderiv I_S I φ (γ 0) (curveVelocity I_S γ 0)) := by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hopen.mem_nhds h0mem),
      alongCurve_pullback (leviCivitaConnection I M) (φ ∘ γ) X
        (hasMFDerivAt_curveVelocity hφγ0_diff) (hX.contMDiff.mdifferentiable (by simp) _),
      curveVelocity_apply,
      mfderiv_comp_apply 0 (hφ2.1.mdifferentiableAt (by norm_num) (γ 0)) hγ0_diff (1 : ℝ),
      ← curveVelocity_apply]; rfl
  have hu_heq : HEq (curveVelocity I_S γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds (hopen.mem_nhds h0mem)]; exact hgeo_from.velocity_heq
  have hzero0 : ∀ (y : S) (_ : y = s₀) (v : TangentSpace I_S y), HEq v u →
      ∀ (a b : TangentSpace I_S y),
        inner ℝ (leviCivitaConnection I M X (φ y) (mfderiv I_S I φ y v))
          (mfderiv I_S I φ y a) -
        inner ℝ (X (φ y)) (mfderiv I_S I φ y b) = 0 := by
    rintro y rfl v hv a b; rcases heq_iff_eq.mp hv with rfl; rw [hDX₀ a, hX₀ b, sub_self]
  rw [hφV_deriv 0 h0mem, hDX_at0] at hW; simp only [Function.comp_apply] at hW
  rw [hzero0 (γ 0) hγ0 (curveVelocity I_S γ 0) hu_heq (V 0)
    (alongCurveWithin (leviCivitaConnection I_S S) γ V J₀ 0)] at hW
  change inner ℝ (X (φ (γ t))) (mfderiv I_S I φ (γ t) w) = 0
  linarith

end ConverseDiazRamosKollross

section GlobalConverse

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
  [I_S.Boundaryless] [IsRiemannianManifold I_S S] [CompleteSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

/-- **Global converse Díaz-Ramos--Kollross theorem via Hopf--Rinow.** If $S$ is complete and
$\varphi \colon S \to M$ is a $C^3$ totally geodesic isometric immersion, then a Killing field $X$
orthogonal to $d\varphi_{s_0}(T_{s_0} S)$ at $s_0$ with
$\langle \nabla^M_{d\varphi_{s_0} u} X, d\varphi_{s_0} w \rangle = 0$ for all $u, w$ is
orthogonal to $d\varphi_s(T_s S)$ at every $s \in S$. -/
theorem forall_inner_killingField_mfderiv_eq_zero_of_completeSpace
    {φ : S → M} (hφ : IsIsometricImmersion I_S I 3 φ)
    (hII : ∀ (x : S) (u v : TangentSpace I_S x), manifoldSecondFundamentalForm I_S I φ x u v = 0)
    {X : Π y : M, TangentSpace I y} (hX : IsKillingField I X) (s₀ : S)
    (hX₀ : ∀ w : TangentSpace I_S s₀, inner ℝ (X (φ s₀)) (mfderiv I_S I φ s₀ w) = 0)
    (hDX₀ : ∀ u w : TangentSpace I_S s₀,
      inner ℝ (leviCivitaConnection I M X (φ s₀) (mfderiv I_S I φ s₀ u))
        (mfderiv I_S I φ s₀ w) = 0)
    (s : S) (w : TangentSpace I_S s) :
    inner ℝ (X (φ s)) (mfderiv I_S I φ s w) = 0 := by
  have hexp : expDomain I_S S s₀ = univ := expDomain_eq_univ_of_completeSpace s₀
  obtain ⟨u, hu, -⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp s
  have h1 : (1 : ℝ) ∈ geodesicInterval I_S S s₀ u := by
    rw [← mem_expDomain_iff, hexp]; exact mem_univ u
  have hcast : ∀ (y : S) (_ : y = s),
      (∀ z : TangentSpace I_S y, inner ℝ (X (φ y)) (mfderiv I_S I φ y z) = 0) →
      inner ℝ (X (φ s)) (mfderiv I_S I φ s w) = 0 := by rintro y rfl hz; exact hz w
  exact hcast (maximalGeodesic I_S S s₀ u 1) (by rwa [← riemannianExp_def]) fun z ↦
    jacobi_orthogonal_along_geodesic hφ hII hX s₀ u hX₀ (hDX₀ u) h1 z

end GlobalConverse

/-! ### 4. Concrete `[Nontrivial]` positive and negative Euclidean witnesses -/

section EuclideanWitnesses

/-- Every linear isometry between finite-dimensional real inner product spaces is a totally
geodesic isometric immersion. -/
theorem isTotallyGeodesicImmersion_linearIsometry
    {E_S : Type*} [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E_S →ₗᵢ[ℝ] E) :
    IsTotallyGeodesicImmersion 𝓘(ℝ, E_S) 𝓘(ℝ, E) L := by
  have hmf (x : E_S) : mfderiv 𝓘(ℝ, E_S) 𝓘(ℝ, E) L x = L.toContinuousLinearMap :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
  have hisom : IsIsometricImmersion 𝓘(ℝ, E_S) 𝓘(ℝ, E) 2 L := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)]
    exact ⟨L.toContinuousLinearMap.contDiff.contMDiff,
      fun x v w ↦ by rw [hmf]; exact L.inner_map_map v w⟩
  refine ⟨hisom, fun x u v ↦ ?_⟩
  let V : Π y : E_S, TangentSpace 𝓘(ℝ, E_S) y := fun _ ↦ v
  have hV : MDiffAt (T% V) x :=
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (E := E_S)).2 (differentiableAt_const v)
  rw [show v = V x from rfl, manifoldSecondFundamentalForm_eq_of_section
    hisom.contMDiff.contMDiffAt hV u, ambientCovDerivAlong_def]
  set γ := maximalGeodesic 𝓘(ℝ, E_S) E_S x u
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hLγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (L ∘ γ) 0 :=
    (hisom.mdifferentiableAt (by norm_num) (γ 0)).comp 0
      ((isGeodesicCurveOnFrom_maximalGeodesic x u).hasMFDerivAt_zero
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).mdifferentiableAt
  let C : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ L v
  have hC : MDiffAt (T% C) ((L ∘ γ) 0) :=
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (E := E)).2 (differentiableAt_const (L v))
  have halong : alongCurve (leviCivitaConnection 𝓘(ℝ, E) E) (L ∘ γ)
      (fun t ↦ mfderiv 𝓘(ℝ, E_S) 𝓘(ℝ, E) L (γ t) (V (γ t))) 0 = 0 := by
    rw [show (fun t ↦ mfderiv 𝓘(ℝ, E_S) 𝓘(ℝ, E) L (γ t) (V (γ t))) = fun t ↦ C ((L ∘ γ) t) from
        funext fun t ↦ by rw [hmf]; rfl,
      alongCurve_pullback (leviCivitaConnection 𝓘(ℝ, E) E) (L ∘ γ) C
        (hasMFDerivAt_curveVelocity hLγ_diff) hC]
    apply (tangentSpaceCastModel 𝓘(ℝ, E) ((L ∘ γ) 0)).injective
    have hflat := leviCivitaConnection_eq_fderiv_model_space (F := E) (V := C) (x := (L ∘ γ) 0)
      (differentiableAt_const (L v))
      (tangentSpaceCastModel 𝓘(ℝ, E) ((L ∘ γ) 0) (curveVelocity 𝓘(ℝ, E) (L ∘ γ) 0))
    simp only [C, fderiv_const_apply, ContinuousLinearEquiv.symm_apply_apply] at hflat
    exact hflat
  have hcast : ∀ (y : E_S) (hy : y = x) (a : TangentSpace 𝓘(ℝ, E) (L y)), a = 0 →
      (LinearMap.range (mfderiv 𝓘(ℝ, E_S) 𝓘(ℝ, E) L x).toLinearMap)ᗮ.starProjection
        (by rw [← hy]; exact a) = 0 := by rintro y rfl a rfl; exact map_zero _
  exact hcast (γ 0) hγ0 _ halong

private lemma hasDerivAt_coord_curveVelocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0) (i : Fin 3) :
    HasDerivAt (fun r : ℝ ↦ γ r i)
      ((curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 : EuclideanSpace ℝ (Fin 3)).ofLp i) 0 := by
  have h1 : HasDerivAt γ (fderiv ℝ γ 0 1) 0 := hγ.differentiableAt.hasFDerivAt.hasDerivAt
  have hv : (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 : EuclideanSpace ℝ (Fin 3)) =
      fderiv ℝ γ 0 1 := by
    rw [curveVelocity_apply, mfderiv_eq_fderiv]; rfl
  rw [hv]
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 h1

private lemma mfderiv_linearIsometry_apply
    (L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) s) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) L s w :
      EuclideanSpace ℝ (Fin 3)) = L w := by
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    L.toContinuousLinearMap s w = L.toContinuousLinearMap w
  rw [L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl

private def xyPlaneLinearIsometry :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x‖ = ‖x‖
    have hsq : ‖PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3 x), norm_nonneg x]

/-- Vertical translation $(x, y, z) \mapsto (x, y, z + t)$ as a Riemannian isometry of
$\mathbb{R}^3$. -/
def zTranslationIsom (t : ℝ) :
    Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3))
    (WithLp.toLp 2 ![0, 0, t])).toRiemannianIsometry

@[simp, grind =]
theorem zTranslationIsom_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    zTranslationIsom t p = WithLp.toLp 2 ![0, 0, t] + p := by simp [zTranslationIsom]

/-- The subgroup of vertical translations acting on $\mathbb{R}^3$. -/
def zTranslationSubgroup :
    Subgroup (Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  MonoidHom.range
    { toFun := fun t : Multiplicative ℝ ↦ zTranslationIsom t.toAdd
      map_one' := by ext p i; fin_cases i <;> simp
      map_mul' := fun a b ↦ by ext p i; fin_cases i <;> simp [add_assoc] }

@[grind =]
theorem mem_zTranslationSubgroup_iff
    {k : Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    k ∈ zTranslationSubgroup ↔ ∃ t : ℝ, zTranslationIsom t = k :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

/-- **Positive witness 1.** Vertical translations $\mathbb{R} \curvearrowright \mathbb{R}^3$ form
a polar isometric action with totally geodesic section $z = 0$ (`euclideanSpaceIncl 2 3`). -/
theorem isPolarActionWithSection_zTranslationSubgroup :
    IsPolarActionWithSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      zTranslationSubgroup (PaperLib.Geometry.Riemannian.euclideanSpaceIncl 2 3) := by
  refine ⟨isTotallyGeodesicImmersion_linearIsometry xyPlaneLinearIsometry, ?_, ?_⟩
  · intro p
    refine ⟨zTranslationIsom (-p 2), mem_zTranslationSubgroup_iff.mpr ⟨-p 2, rfl⟩,
      WithLp.toLp 2 ![p 0, p 1], ?_⟩
    ext i; fin_cases i <;> simp [RiemannianIsometry.smul_def]
  · intro s v hv w
    obtain ⟨γ, _, hγd, hγorb, rfl⟩ := hv
    let v' : EuclideanSpace ℝ (Fin 3) := curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0
    have hvel_zero (j : Fin 2) : v' j.castSucc = 0 := by
      have hcoord : (fun r : ℝ ↦ γ r j.castSucc) = fun _ ↦ s j := by
        funext r
        obtain ⟨⟨k, hk⟩, ht⟩ := hγorb r
        obtain ⟨t, rfl⟩ := mem_zTranslationSubgroup_iff.mp hk
        have hpr := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q j.castSucc) ht.symm
        fin_cases j <;> simpa [Subgroup.mk_smul, RiemannianIsometry.smul_def] using hpr
      exact (hasDerivAt_coord_curveVelocity hγd j.castSucc).unique
        (by rw [hcoord]; exact hasDerivAt_const 0 (s j))
    have h0 : v' 0 = 0 := by simpa using hvel_zero 0
    have h1 : v' 1 = 0 := by simpa using hvel_zero 1
    let w' : EuclideanSpace ℝ (Fin 2) := w
    have hmf := mfderiv_linearIsometry_apply xyPlaneLinearIsometry s w'
    change inner ℝ v'
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        xyPlaneLinearIsometry s w' : EuclideanSpace ℝ (Fin 3)) = 0
    rw [hmf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [xyPlaneLinearIsometry, h0, h1]

/-- The $xz$-plane linear isometry $(x, z) \mapsto (x, 0, z)$ from $\mathbb{R}^2$ into
$\mathbb{R}^3$. -/
def xzPlaneIncl : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun s := WithLp.toLp 2 ![s 0, 0, s 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![x 0, 0, x 1] : EuclideanSpace ℝ (Fin 3))‖ = ‖x‖
    have hsq : ‖(WithLp.toLp 2 ![x 0, 0, x 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, 0, x 1] : EuclideanSpace ℝ (Fin 3)), norm_nonneg x]

@[grind =]
theorem xzPlaneIncl_apply (s : EuclideanSpace ℝ (Fin 2)) :
    xzPlaneIncl s = WithLp.toLp 2 ![s 0, 0, s 1] := by rfl

/-- Rotation by angle $\theta$ around the $z$-axis as a Riemannian isometry of $\mathbb{R}^3$. -/
def zRotationIsom (θ : ℝ) :
    Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  (LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2
        ![p 0 * Real.cos θ - p 1 * Real.sin θ, p 0 * Real.sin θ + p 1 * Real.cos θ, p 2]
      invFun := fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2
        ![p 0 * Real.cos (-θ) - p 1 * Real.sin (-θ), p 0 * Real.sin (-θ) + p 1 * Real.cos (-θ), p 2]
      left_inv := fun p ↦ by
        have hcs := Real.cos_sq_add_sin_sq θ
        ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
        · linear_combination p 0 * hcs
        · linear_combination p 1 * hcs
      right_inv := fun p ↦ by
        have hcs := Real.cos_sq_add_sin_sq θ
        ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
        · linear_combination p 0 * hcs
        · linear_combination p 1 * hcs
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun p ↦ by
        change ‖(WithLp.toLp 2 ![p 0 * Real.cos θ - p 1 * Real.sin θ,
          p 0 * Real.sin θ + p 1 * Real.cos θ, p 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖p‖
        have hsq : ‖(WithLp.toLp 2 ![p 0 * Real.cos θ - p 1 * Real.sin θ,
            p 0 * Real.sin θ + p 1 * Real.cos θ, p 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
            ‖p‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq θ
        nlinarith [norm_nonneg p, norm_nonneg (WithLp.toLp 2 ![p 0 * Real.cos θ - p 1 * Real.sin θ,
          p 0 * Real.sin θ + p 1 * Real.cos θ, p 2] : EuclideanSpace ℝ (Fin 3))]
    }).toRiemannianIsometry

@[simp, grind =]
theorem zRotationIsom_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    zRotationIsom θ p = WithLp.toLp 2
      ![p 0 * Real.cos θ - p 1 * Real.sin θ, p 0 * Real.sin θ + p 1 * Real.cos θ, p 2] := by
  simp [zRotationIsom]

/-- The $\mathrm{SO}(2)$ rotation subgroup acting on $\mathbb{R}^3$ around the $z$-axis. -/
def zRotationSubgroup :
    Subgroup (Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  MonoidHom.range
    { toFun := fun θ : Multiplicative ℝ ↦ zRotationIsom θ.toAdd
      map_one' := by ext p i; fin_cases i <;> simp
      map_mul' := fun a b ↦ by ext p i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring }

@[grind =]
theorem mem_zRotationSubgroup_iff
    {k : Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    k ∈ zRotationSubgroup ↔ ∃ θ : ℝ, zRotationIsom θ = k :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ.toAdd, hθ⟩, fun ⟨θ, hθ⟩ ↦ ⟨Multiplicative.ofAdd θ, hθ⟩⟩

/-- **Positive witness 2.** Rotations $\mathrm{SO}(2) \curvearrowright \mathbb{R}^3$ around the
$z$-axis form a polar isometric action with totally geodesic section $y = 0$ (`xzPlaneIncl`). -/
theorem isPolarActionWithSection_zRotationSubgroup :
    IsPolarActionWithSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      zRotationSubgroup xzPlaneIncl := by
  refine ⟨isTotallyGeodesicImmersion_linearIsometry xzPlaneIncl, ?_, ?_⟩
  · intro p
    let z : ℂ := ⟨p 0, p 1⟩
    let θ : ℝ := -z.arg
    refine ⟨zRotationIsom θ, mem_zRotationSubgroup_iff.mpr ⟨θ, rfl⟩,
      WithLp.toLp 2 ![p 0 * Real.cos θ - p 1 * Real.sin θ, p 2], ?_⟩
    ext i
    fin_cases i
    · simp [RiemannianIsometry.smul_def, xzPlaneIncl_apply]
    · simp only [RiemannianIsometry.smul_def, zRotationIsom_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        xzPlaneIncl_apply, Matrix.cons_val_fin_one, θ, Real.sin_neg, Real.cos_neg]
      by_cases hz : z = 0
      · have h0 : p 0 = 0 := congrArg Complex.re hz
        have h1 : p 1 = 0 := congrArg Complex.im hz
        rw [h0, h1]; ring
      · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        have hre : p 0 = Real.cos z.arg * ‖z‖ := ((eq_div_iff hnorm).mp (Complex.cos_arg hz)).symm
        have him : p 1 = Real.sin z.arg * ‖z‖ := ((eq_div_iff hnorm).mp (Complex.sin_arg z)).symm
        rw [hre, him]; ring
    · simp [RiemannianIsometry.smul_def, xzPlaneIncl_apply]
  · intro s v hv w
    obtain ⟨γ, hγ0, hγd, hγorb, rfl⟩ := hv
    by_cases hs0 : s 0 = 0
    · have hconst : γ = fun _ ↦ xzPlaneIncl s := by
        funext r
        obtain ⟨⟨k, hk⟩, hθ⟩ := hγorb r
        obtain ⟨θ, rfl⟩ := mem_zRotationSubgroup_iff.mp hk
        rw [← hθ]; ext i
        fin_cases i <;> simp [Subgroup.mk_smul, RiemannianIsometry.smul_def, xzPlaneIncl_apply, hs0]
      have hv0 : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 = 0 := by
        rw [hconst, curveVelocity_apply, mfderiv_const]; rfl
      rw [hv0]; exact inner_zero_left _
    · let v' : EuclideanSpace ℝ (Fin 3) := curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0
      have hz_const : (fun r : ℝ ↦ γ r 2) = fun _ ↦ s 1 := by
        funext r
        obtain ⟨⟨k, hk⟩, hθ⟩ := hγorb r
        obtain ⟨θ, rfl⟩ := mem_zRotationSubgroup_iff.mp hk
        simpa [Subgroup.mk_smul, RiemannianIsometry.smul_def, xzPlaneIncl_apply] using
          congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) hθ.symm
      have hv2 : v' 2 = 0 :=
        (hasDerivAt_coord_curveVelocity hγd 2).unique
          (by rw [hz_const]; exact hasDerivAt_const 0 (s 1))
      have hrad_const : (fun r : ℝ ↦ (γ r 0) ^ 2 + (γ r 1) ^ 2) = fun _ ↦ (s 0) ^ 2 := by
        funext r
        obtain ⟨⟨k, hk⟩, hθ⟩ := hγorb r
        obtain ⟨θ, rfl⟩ := mem_zRotationSubgroup_iff.mp hk
        have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) hθ.symm
        have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hθ.symm
        simp only [Subgroup.mk_smul, RiemannianIsometry.smul_def, zRotationIsom_apply,
          xzPlaneIncl_apply, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, sub_zero, add_zero] at h0 h1
        rw [h0, h1]; linear_combination (s 0) ^ 2 * Real.cos_sq_add_sin_sq θ
      have hrad_deriv : HasDerivAt (fun r : ℝ ↦ (γ r 0) ^ 2 + (γ r 1) ^ 2)
          (2 * γ 0 0 * v' 0 + 2 * γ 0 1 * v' 1) 0 := by
        convert ((hasDerivAt_coord_curveVelocity hγd 0).pow 2).add
          ((hasDerivAt_coord_curveVelocity hγd 1).pow 2) using 1
        simp only [Nat.cast_ofNat]; ring
      have hrad0 : 2 * s 0 * v' 0 = 0 := by
        have hu := hrad_deriv.unique (by rw [hrad_const]; exact hasDerivAt_const 0 ((s 0) ^ 2))
        rw [hγ0] at hu; simpa [xzPlaneIncl_apply] using hu
      have hv0 : v' 0 = 0 := (mul_eq_zero.mp hrad0).resolve_left (mul_ne_zero two_ne_zero hs0)
      let w' : EuclideanSpace ℝ (Fin 2) := w
      have hmf := mfderiv_linearIsometry_apply xzPlaneIncl s w'
      change inner ℝ v'
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          xzPlaneIncl s w' : EuclideanSpace ℝ (Fin 3)) = 0
      rw [hmf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [xzPlaneIncl_apply, hv0, hv2]

/-- The screw motion $t \mapsto (R_t(x, y), z + t)$ as a Riemannian isometry of $\mathbb{R}^3$. -/
def screwIsom (t : ℝ) :
    Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  zTranslationIsom t * zRotationIsom t

@[simp, grind =]
theorem screwIsom_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    screwIsom t p = WithLp.toLp 2
      ![p 0 * Real.cos t - p 1 * Real.sin t, p 0 * Real.sin t + p 1 * Real.cos t, p 2 + t] := by
  ext i; fin_cases i <;> simp [screwIsom, add_comm]

/-- The one-parameter screw-motion subgroup of $\mathrm{Isom}(\mathbb{R}^3)$. -/
def screwSubgroup :
    Subgroup (Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  MonoidHom.range
    { toFun := fun t : Multiplicative ℝ ↦ screwIsom t.toAdd
      map_one' := by ext p i; fin_cases i <;> simp
      map_mul' := fun a b ↦ by ext p i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring }

@[grind =]
theorem mem_screwSubgroup_iff
    {k : Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    k ∈ screwSubgroup ↔ ∃ t : ℝ, screwIsom t = k :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

/-- The infinitesimal generator $X(x, y, z) = (-y, x, 1)$ of the screw motion on $\mathbb{R}^3$. -/
def screwKillingField :
    Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 1]

@[grind =]
theorem screwKillingField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    screwKillingField x = WithLp.toLp 2 ![-x 1, x 0, 1] := by rfl

private def screwLinearPart :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![-u 1, u 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }

private lemma screwKillingField_eq_add :
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (WithLp.toLp 2 ![-y 1, y 0, 1] : EuclideanSpace ℝ (Fin 3))) =
      (screwLinearPart : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) +
        fun _ ↦ WithLp.toLp 2 ![0, 0, 1] := by
  funext y; ext i; fin_cases i <;> simp [screwLinearPart]

private theorem hasFDerivAt_screwKillingField (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (WithLp.toLp 2 ![-y 1, y 0, 1] : EuclideanSpace ℝ (Fin 3)))
      screwLinearPart x := by
  rw [screwKillingField_eq_add]
  simpa only [add_zero] using screwLinearPart.hasFDerivAt.add
    (hasFDerivAt_const (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) x)

/-- The screw-motion generator $X(x, y, z) = (-y, x, 1)$ is a Killing vector field on
$\mathbb{R}^3$. -/
theorem isKillingField_screwKillingField :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) screwKillingField := by
  rw [(isMetricCompatible_leviCivitaConnection
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))]
  refine ⟨?_, fun x u ↦ ?_⟩
  · refine contMDiff_vectorSpace_iff_contDiff.mpr ?_
    change ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (WithLp.toLp 2 ![-y 1, y 0, 1] : EuclideanSpace ℝ (Fin 3)))
    rw [screwKillingField_eq_add]
    exact screwLinearPart.contDiff.add contDiff_const
  · let u' : EuclideanSpace ℝ (Fin 3) := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x u
    have hflat := leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin 3)) (V := screwKillingField) (x := x)
      (hasFDerivAt_screwKillingField x).differentiableAt u'
    have hfderiv : fderiv ℝ (screwKillingField : EuclideanSpace ℝ (Fin 3) → _) x =
        screwLinearPart := (hasFDerivAt_screwKillingField x).fderiv
    rw [hfderiv] at hflat
    change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        screwKillingField x
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm u'))) u' = 0
    rw [hflat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [screwLinearPart]; ring

/-- At every point $p \in \mathbb{R}^3$, `screwKillingField p` is tangent to the screw-motion
orbit of $p$. -/
theorem screwKillingField_mem_orbitTangentVectors (p : EuclideanSpace ℝ (Fin 3)) :
    screwKillingField p ∈
      orbitTangentVectors 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) screwSubgroup p := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ screwIsom t p
  have hpi : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.equiv (Fin 3) ℝ (γ t))
      (EuclideanSpace.equiv (Fin 3) ℝ (WithLp.toLp 2 ![-p 1, p 0, 1])) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · convert ((Real.hasDerivAt_cos 0).const_mul (p 0)).sub
          ((Real.hasDerivAt_sin 0).const_mul (p 1)) using 1
      · funext t; simp [γ]
      · simp
    · convert ((Real.hasDerivAt_sin 0).const_mul (p 0)).add
          ((Real.hasDerivAt_cos 0).const_mul (p 1)) using 1
      · funext t; simp [γ]
      · simp
    · convert (hasDerivAt_const (0 : ℝ) (p 2)).add (hasDerivAt_id (0 : ℝ)) using 1
      · funext t; simp [γ]
      · simp
  have hγ_deriv : HasDerivAt γ (WithLp.toLp 2 ![-p 1, p 0, 1]) 0 := by
    have hcomp :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
        0 hpi
    convert hcomp using 1
    · funext t; rfl
    · rfl
  refine ⟨γ, by ext i; fin_cases i <;> simp [γ], hγ_deriv.differentiableAt.mdifferentiableAt,
    fun t ↦ ⟨⟨screwIsom t, mem_screwSubgroup_iff.mpr ⟨t, rfl⟩⟩, rfl⟩, ?_⟩
  rw [curveVelocity_apply, hγ_deriv.hasFDerivAt.hasMFDerivAt.mfderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ
    (WithLp.toLp 2 ![-p 1, p 0, 1] : EuclideanSpace ℝ (Fin 3))) (1 : ℝ) = _
  simp [screwKillingField_apply]

/-- The screw-motion Killing field violates the Díaz-Ramos--Kollross derivative condition at every
point $p \in \mathbb{R}^3$: $\langle \nabla_{e_0} X, e_1 \rangle = 1 \ne 0$. -/
theorem inner_leviCivitaConnection_screwKillingField_e0_e1 (p : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        screwKillingField p (WithLp.toLp 2 ![1, 0, 0]))
      (WithLp.toLp 2 ![0, 1, 0]) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hflat := leviCivitaConnection_eq_fderiv_model_space
    (F := EuclideanSpace ℝ (Fin 3)) (V := screwKillingField) (x := p)
    (hasFDerivAt_screwKillingField p).differentiableAt e₀
  have hfderiv : fderiv ℝ (screwKillingField : EuclideanSpace ℝ (Fin 3) → _) p =
      screwLinearPart := (hasFDerivAt_screwKillingField p).fderiv
  rw [hfderiv] at hflat
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      screwKillingField p
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p).symm e₀))) e₁ = 1
  rw [hflat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [screwLinearPart, e₀, e₁]

/-- **Negative witness.** The screw-motion action on $\mathbb{R}^3$ admits no polar section
$\varphi \colon S \to \mathbb{R}^3$ from any boundaryless Hausdorff smooth Riemannian manifold $S$
of dimension at least $2$. -/
theorem not_isPolarActionWithSection_screwSubgroup
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [T2Space S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
    (hdim : 2 ≤ Module.finrank ℝ E_S) (φ : S → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsPolarActionWithSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I_S screwSubgroup φ := by
  intro hP
  obtain ⟨k, hk, s₀, hs₀⟩ := hP.2.1 (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨t, rfl⟩ := mem_screwSubgroup_iff.mp hk
  have hφs₀ : φ s₀ = WithLp.toLp 2 ![0, 0, t] := by
    rw [← hs₀]; ext i; fin_cases i <;> simp [RiemannianIsometry.smul_def]
  let castT := (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀)).symm
  let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀) := castT (WithLp.toLp 2 ![1, 0, 0])
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀) := castT (WithLp.toLp 2 ![0, 1, 0])
  let e₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀) := castT (WithLp.toLp 2 ![0, 0, 1])
  have hXs₀ : screwKillingField (φ s₀) = e₂ := by
    change (WithLp.toLp 2 ![-(φ s₀) 1, (φ s₀) 0, 1] : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![0, 0, 1]
    ext i; rw [hφs₀]; fin_cases i <;> simp
  have hle : LinearMap.range (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ s₀).toLinearMap ≤
      (Submodule.span ℝ ({e₂} : Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀))))ᗮ := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hXs₀]
    exact hP.2.2 s₀ (screwKillingField (φ s₀)) (screwKillingField_mem_orbitTangentVectors _) w
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by
    have h' := congrArg (fun v ↦ tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀) v 2) h
    simp [e₂, castT] at h'
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have hfin_orth : Module.finrank ℝ
      (Submodule.span ℝ
        ({e₂} : Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀))))ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({e₂} : Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ s₀))))
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin,
      finrank_span_singleton he₂_ne] at hsum; omega
  have hfin_range : 2 ≤ Module.finrank ℝ
      (LinearMap.range (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ s₀).toLinearMap) := by
    rw [LinearMap.finrank_range_of_inj (hP.1.1.mfderiv_injective s₀), TauCeti.finrank_tangentSpace]
    exact hdim
  have heq_sub := Submodule.eq_of_le_of_finrank_le hle (hfin_orth ▸ hfin_range)
  have he₀_mem : e₀ ∈
      LinearMap.range (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ s₀).toLinearMap := by
    rw [heq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
  have he₁_mem : e₁ ∈
      LinearMap.range (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ s₀).toLinearMap := by
    rw [heq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
  obtain ⟨u, hu⟩ := he₀_mem; obtain ⟨w, hw⟩ := he₁_mem
  have h0 := hP.inner_leviCivitaConnection_mfderiv_eq_zero
    (fun s ↦ screwKillingField_mem_orbitTangentVectors (φ s)) s₀
    (isKillingField_screwKillingField.contMDiff.mdifferentiable (by simp) (φ s₀)) u w
  rw [show mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ s₀ u = e₀ from hu,
    show mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ s₀ w = e₁ from hw] at h0
  exact one_ne_zero (h0.symm.trans (inner_leviCivitaConnection_screwKillingField_e0_e1 (φ s₀))).symm

end EuclideanWitnesses

end PaperLib.Geometry.Riemannian

end
