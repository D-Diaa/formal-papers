module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle

import TauCeti.Geometry.Manifold.DifferentialForm.Plane.XDy
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion

/-!
# Boothby–Wang Submersions and Circle Contactizations

This module develops the linear algebra and smooth manifold geometry of Boothby–Wang submersions
and periodic circle contactizations:

1. **Linear quotient reduction along a complementary line (`Module.Dual`)**:
   given a surjective linear map $\pi \colon V \to W$ over a field $K$, a covector $a \in V^*$,
   and a vector $r \in V$ with $a(r) = 1$ and $\ker(\pi) = K r$, the horizontal projection
   $P_{a, r}(v) = v - a(v) r$ splits $V = \ker(a) \oplus \ker(\pi)$ and induces an explicit linear
   isomorphism $\ker(a) \simeq_K W$ (`Module.Dual.kerEquivOfSpanKer`). Pulling back any bilinear
   form $\omega$ on $W$ along $\pi$ makes $a$ a contact covector for $\pi^* \omega$ if and only if
   $\omega$ is nondegenerate (`Module.Dual.isContact_compl₁₂_iff_nondegenerate`), identifies the
   radical $\ker(\pi^* \omega) = \ker(\pi)$, and in finite dimension identifies the Reeb vector of
   $(a, \pi^* \omega)$ with $r$ (`Module.Dual.reebVector_compl₁₂_eq`).
2. **Boothby–Wang submersions on smooth manifolds (`TauCeti.SmoothForm`)**:
   a smooth surjective submersion $\pi \colon P \to B$ equipped with $\alpha \in \Omega^1(P)$,
   $\omega \in \Omega^2(B)$, and a vertical vector field $R$ satisfying $d\alpha = \pi^* \omega$,
   $\ker(d\pi_p) = \mathbb{R} R_p$, and $\alpha_p(R_p) = 1$ (`IsBoothbyWangSubmersion`) induces a
   fiberwise splitting $T_p P = \ker(\alpha_p) \oplus \mathbb{R} R_p$ and horizontal lift
   isomorphism $\ker(\alpha_p) \simeq_{\mathbb{R}} T_{\pi(p)} B$ intertwining $d\alpha_p$ with
   $\omega_{\pi(p)}$. Moreover, $\omega$ is automatically closed, the conditions `α.IsContactForm`,
   `ω.IsNondegenerate`, and `ω.IsSymplectic` are equivalent
   (`IsBoothbyWangSubmersion.isContactForm_tfae`),
   and when $P$ is finite-dimensional and $\alpha$ is contact, the Reeb vector field equals $R$,
   projects to $0$, and has fiber-preserving integral curves.
3. **Circle contactizations (`TauCeti.SmoothForm.circleContactization`)**:
   for a smooth manifold $W$, a smooth one-form $\theta \in \Omega^1(W)$, and a positive period
   $T > 0$, the circle contactization $\alpha_{\theta, T} = \mathrm{pr}_2^*(dt_T) -
   \mathrm{pr}_1^*(\theta)$ on $W \times (\mathbb{R}/T\mathbb{Z})$ forms a Boothby–Wang submersion
   over $(W, -d\theta)$ with unit vertical generator, is contact if and only if $-d\theta$ is
   nondegenerate (equivalently $\theta$'s $\mathbb{R}$-contactization is contact), and admits
   $T$-periodic fiber Reeb orbits $t \mapsto (w, [t])$ of Reeb action $T$.

## Main declarations

- `Module.Dual.horizontalProj`: horizontal projection $v \mapsto v - a(v) r$ onto $\ker(a)$.
- `Module.Dual.kerEquivOfSpanKer`: explicit linear equivalence $\ker(a) \simeq_K W$ restricting
  $\pi$ with horizontal-projection inverse.
- `Module.Dual.isCompl_ker_of_span_ker`, `Module.Dual.compl₁₂_restrict_ker_eq`,
  `Module.Dual.isContact_compl₁₂_iff_nondegenerate`, `Module.Dual.ker_compl₁₂_eq_ker`,
  `Module.Dual.reebVector_compl₁₂_eq`: linear Boothby–Wang equivalence and Reeb identification.
- `TauCeti.SmoothForm.IsBoothbyWangSubmersion`: Boothby–Wang submersion predicate on smooth
  manifolds.
- `TauCeti.SmoothForm.IsBoothbyWangSubmersion.kerDistributionEquiv`,
  `TauCeti.SmoothForm.IsBoothbyWangSubmersion.isClosed_base`,
  `TauCeti.SmoothForm.IsBoothbyWangSubmersion.isContactForm_iff_isNondegenerate`,
  `TauCeti.SmoothForm.IsBoothbyWangSubmersion.isContactForm_iff_isSymplectic`,
  `TauCeti.SmoothForm.IsBoothbyWangSubmersion.isContactForm_tfae`,
  `TauCeti.SmoothForm.IsBoothbyWangSubmersion.reebVectorField_eq`,
  `TauCeti.SmoothForm.IsBoothbyWangSubmersion.apply_isMIntegralCurve_reebVectorField_eq`:
  manifold Boothby–Wang contact–symplectic equivalence and vertical Reeb dynamics.
- `AddCircle.tangentSpaceEquiv`: canonical continuous linear identification
  $T_x(\mathbb{R}/T\mathbb{Z}) \simeq_{\mathbb{R}} \mathbb{R}$.
- `TauCeti.SmoothForm.circleContactization`, `TauCeti.SmoothForm.circleVerticalField`:
  circle contactization one-form $\mathrm{pr}_2^*(dt_T) - \mathrm{pr}_1^*(\theta)$ and its unit
  vertical vector field on $W \times (\mathbb{R}/T\mathbb{Z})$.
- `TauCeti.SmoothForm.isBoothbyWangSubmersion_circleContactization`,
  `TauCeti.SmoothForm.isContactForm_circleContactization_iff`,
  `TauCeti.SmoothForm.isContactForm_circleContactization_iff_contactization`,
  `TauCeti.SmoothForm.reebVectorField_circleContactization`,
  `TauCeti.SmoothForm.isMIntegralCurve_fiberCurve_reebVectorField`,
  `TauCeti.SmoothForm.pathIntegral_circleContactization_fiberCurve_zero_period`:
  circle contactization contact criterion, periodic Reeb orbits, and Reeb action formula.
-/

public section

noncomputable section

open Function Manifold Module
open scoped Manifold Pointwise

/-! ### 1. Linear Quotient Reduction of a Covector Along a Complementary Line -/

namespace Module.Dual

section LinearReduction

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The **horizontal projection operator** $P_{a, r}(v) = v - a(v) r$ associated to a linear
functional $a \in V^*$ and a vector $r \in V$. When $a(r) = 1$, it is an idempotent linear
projection onto the hyperplane $\ker(a)$ along $K r$. -/
def horizontalProj (a : Module.Dual K V) (r : V) : V →ₗ[K] V :=
  LinearMap.id - a.smulRight r

/-- Explicit linear-map definition of `Module.Dual.horizontalProj`. -/
theorem horizontalProj_def (a : Module.Dual K V) (r : V) :
    horizontalProj a r = LinearMap.id - a.smulRight r :=
  (rfl)

/-- Evaluation formula for the horizontal projection: $P_{a, r}(v) = v - a(v) r$. -/
@[simp, grind =]
theorem horizontalProj_apply (a : Module.Dual K V) (r v : V) :
    horizontalProj a r v = v - a v • r :=
  (rfl)

/-- When $a(r) = 1$, the horizontal projection $P_{a, r}$ annihilates $a$, mapping every vector
into $\ker(a)$. -/
theorem apply_horizontalProj_eq_zero {a : Module.Dual K V} {r : V} (har : a r = 1) (v : V) :
    a (horizontalProj a r v) = 0 := by
  simp [har]

/-- When $a(r) = 1$, every image $P_{a, r}(v)$ lies in $\ker(a)$. -/
theorem mem_ker_horizontalProj {a : Module.Dual K V} {r : V} (har : a r = 1) (v : V) :
    horizontalProj a r v ∈ LinearMap.ker a :=
  LinearMap.mem_ker.2 (apply_horizontalProj_eq_zero har v)

/-- The horizontal projection $P_{a, r}$ fixes every vector in $\ker(a)$. -/
theorem horizontalProj_eq_self_of_mem_ker {a : Module.Dual K V} {r v : V}
    (hv : v ∈ LinearMap.ker a) :
    horizontalProj a r v = v := by
  rw [horizontalProj_apply, LinearMap.mem_ker.1 hv, zero_smul, sub_zero]

/-- When $a(r) = 1$, the horizontal projection $P_{a, r}$ annihilates $r$. -/
theorem horizontalProj_self {a : Module.Dual K V} {r : V} (har : a r = 1) :
    horizontalProj a r r = 0 := by
  simp [har]

/-- When $a(r) = 1$, the horizontal projection $P_{a, r}$ is idempotent:
$P_{a, r}(P_{a, r}(v)) = P_{a, r}(v)$. -/
theorem horizontalProj_idem {a : Module.Dual K V} {r : V} (har : a r = 1) (v : V) :
    horizontalProj a r (horizontalProj a r v) = horizontalProj a r v :=
  horizontalProj_eq_self_of_mem_ker (mem_ker_horizontalProj har v)

/-- When $a(r) = 1$, the horizontal projection $P_{a, r}$ is idempotent as a linear map. -/
@[simp]
theorem horizontalProj_comp_self {a : Module.Dual K V} {r : V} (har : a r = 1) :
    (horizontalProj a r).comp (horizontalProj a r) = horizontalProj a r :=
  LinearMap.ext (horizontalProj_idem har)

/-- Any linear map $\pi \colon V \to W$ killing $r$ is invariant under horizontal projection:
$\pi(P_{a, r}(v)) = \pi(v)$. -/
theorem map_horizontalProj_eq {π : V →ₗ[K] W} {r : V} (hπr : π r = 0) (a : Module.Dual K V)
    (v : V) :
    π (horizontalProj a r v) = π v := by
  simp [hπr]

/-- When $a(r) = 1$ and $\ker(\pi) = K r$, the horizontal projection $P_{a, r}(v)$ depends only on
the image $\pi(v)$. -/
theorem horizontalProj_eq_of_map_eq {π : V →ₗ[K] W} {a : Module.Dual K V} {r : V}
    (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) {u v : V} (huv : π u = π v) :
    horizontalProj a r u = horizontalProj a r v := by
  have hsub : u - v ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, huv, sub_self]
  rw [hker, Submodule.mem_span_singleton] at hsub
  obtain ⟨c, hc⟩ := hsub
  have hu : u = v + c • r := eq_add_of_sub_eq' hc.symm
  subst hu
  rw [horizontalProj_apply, horizontalProj_apply, map_add, map_smul, har, smul_eq_mul, mul_one,
    add_smul, sub_eq_sub_iff_add_eq_add]
  abel

/-- If $a(r) = 1$ and $\ker(\pi) = K r$, then $\ker(a)$ and $\ker(\pi)$ are complementary subspaces
of $V$: $V = \ker(a) \oplus \ker(\pi)$. -/
theorem isCompl_ker_of_span_ker {π : V →ₗ[K] W} {a : Module.Dual K V} {r : V}
    (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) :
    IsCompl (LinearMap.ker a) (LinearMap.ker π) := by
  let P : V →ₗ[K] LinearMap.ker a :=
    (horizontalProj a r).codRestrict (LinearMap.ker a) (mem_ker_horizontalProj har)
  have hP : IsCompl (LinearMap.ker a) (LinearMap.ker P) :=
    LinearMap.isCompl_of_proj fun u ↦ Subtype.ext (horizontalProj_eq_self_of_mem_ker u.2)
  rwa [LinearMap.ker_codRestrict, horizontalProj_def, ker_id_sub_smulRight a har, ← hker] at hP

/-- The **kernel-to-base linear isomorphism** $\pi|_{\ker(a)} \colon \ker(a) \xrightarrow{\sim} W$
associated to a surjective linear map $\pi \colon V \to W$, a functional $a \in V^*$, and a vector
$r \in V$ satisfying $a(r) = 1$ and $\ker(\pi) = K r$. Its inverse sends $\pi(v) \in W$ to the
horizontal projection $P_{a, r}(v) = v - a(v) r \in \ker(a)$ independently of the choice of
preimage $v$. -/
def kerEquivOfSpanKer {π : V →ₗ[K] W} (hsurj : Surjective π) {a : Module.Dual K V} {r : V}
    (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) :
    LinearMap.ker a ≃ₗ[K] W where
  toFun u := π u
  map_add' u v := map_add π u.1 v.1
  map_smul' c u := map_smul π c u.1
  invFun w := ⟨horizontalProj a r (surjInv hsurj w), mem_ker_horizontalProj har (surjInv hsurj w)⟩
  left_inv u := Subtype.ext <|
    (horizontalProj_eq_of_map_eq har hker (surjInv_eq hsurj (π u.1))).trans
      (horizontalProj_eq_self_of_mem_ker u.2)
  right_inv w := by
    have hr_ker : π r = 0 := LinearMap.mem_ker.1 (hker.symm ▸ Submodule.mem_span_singleton_self r)
    exact (map_horizontalProj_eq hr_ker a _).trans (surjInv_eq hsurj w)

/-- Evaluating `kerEquivOfSpanKer` on $u \in \ker(a)$ returns $\pi(u)$. -/
@[simp, grind =]
theorem kerEquivOfSpanKer_apply {π : V →ₗ[K] W} (hsurj : Surjective π) {a : Module.Dual K V}
    {r : V} (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) (u : LinearMap.ker a) :
    kerEquivOfSpanKer hsurj har hker u = π u :=
  (rfl)

/-- The underlying vector of `(kerEquivOfSpanKer hsurj har hker).symm (π v)` is $P_{a, r}(v)$. -/
theorem coe_kerEquivOfSpanKer_symm_apply {π : V →ₗ[K] W} (hsurj : Surjective π)
    {a : Module.Dual K V} {r : V} (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) (v : V) :
    ((kerEquivOfSpanKer hsurj har hker).symm (π v) : V) = horizontalProj a r v :=
  horizontalProj_eq_of_map_eq har hker (surjInv_eq hsurj (π v))

/-- The inverse of `kerEquivOfSpanKer` sends $\pi(v)$ to the horizontal projection $P_{a, r}(v)$
in $\ker(a)$. -/
@[simp]
theorem kerEquivOfSpanKer_symm_apply {π : V →ₗ[K] W} (hsurj : Surjective π) {a : Module.Dual K V}
    {r : V} (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) (v : V) :
    (kerEquivOfSpanKer hsurj har hker).symm (π v) =
      ⟨horizontalProj a r v, mem_ker_horizontalProj har v⟩ :=
  Subtype.ext (coe_kerEquivOfSpanKer_symm_apply hsurj har hker v)

/-- The restriction of a pulled-back bilinear form $\pi^* B$ to $\ker(a)$ is transported to $B$ on
$W$ by `kerEquivOfSpanKer`. -/
theorem compl₁₂_restrict_ker_eq {π : V →ₗ[K] W} (hsurj : Surjective π) {a : Module.Dual K V}
    {r : V} (har : a r = 1) (hker : LinearMap.ker π = K ∙ r) (ω : LinearMap.BilinForm K W) :
    LinearMap.BilinForm.restrict (ω.compl₁₂ π π) (LinearMap.ker a) =
      ω.congr (kerEquivOfSpanKer hsurj har hker).symm := by
  ext u v
  simp [LinearMap.BilinForm.congr_apply]

/-- **Linear Boothby–Wang contact–symplectic equivalence.** Under a surjective linear map
$\pi \colon V \to W$ with $a(r) = 1$ and $\ker(\pi) = K r$, the covector $a$ is contact for the
pullback $\pi^* \omega$ if and only if $\omega$ is nondegenerate on $W$. -/
theorem isContact_compl₁₂_iff_nondegenerate {π : V →ₗ[K] W} (hsurj : Surjective π)
    {a : Module.Dual K V} {r : V} (har : a r = 1) (hker : LinearMap.ker π = K ∙ r)
    (ω : LinearMap.BilinForm K W) :
    a.IsContact (ω.compl₁₂ π π) ↔ ω.Nondegenerate := by
  have ha : a ≠ 0 := fun h0 ↦ (one_ne_zero (α := K)) (by simpa [h0] using har.symm)
  rw [isContact_def, compl₁₂_restrict_ker_eq hsurj har hker ω,
    LinearMap.BilinForm.nondegenerate_congr_iff, and_iff_right ha]

/-- When $\omega$ is nondegenerate on $W$ and $\pi \colon V \to W$ is surjective, the radical of
the pulled-back bilinear form $\pi^* \omega$ on $V$ coincides with $\ker(\pi)$. -/
theorem ker_compl₁₂_eq_ker {π : V →ₗ[K] W} (hsurj : Surjective π)
    {ω : LinearMap.BilinForm K W} (hω : ω.Nondegenerate) :
    LinearMap.ker (ω.compl₁₂ π π) = LinearMap.ker π := by
  ext v
  simp only [LinearMap.mem_ker]
  refine ⟨fun hv ↦ hω.1 (π v) fun w ↦ ?_, fun hv ↦ LinearMap.ext fun u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj w
    simpa [LinearMap.compl₁₂_apply] using LinearMap.congr_fun hv u
  · simp [LinearMap.compl₁₂_apply, hv]

/-- **Linear Boothby–Wang Reeb identification.** On a finite-dimensional space $V$, if
$\pi \colon V \to W$ is surjective, $a(r) = 1$, $\ker(\pi) = K r$, and $\omega$ is
nondegenerate on $W$, then the Reeb vector of $(a, \pi^* \omega)$ is $r$. -/
theorem reebVector_compl₁₂_eq [FiniteDimensional K V] {π : V →ₗ[K] W} (hsurj : Surjective π)
    {a : Module.Dual K V} {r : V} (har : a r = 1) (hker : LinearMap.ker π = K ∙ r)
    {ω : LinearMap.BilinForm K W} (hω : ω.Nondegenerate) :
    a.reebVector (ω.compl₁₂ π π) = r := by
  have hcont : a.IsContact (ω.compl₁₂ π π) :=
    (isContact_compl₁₂_iff_nondegenerate hsurj har hker ω).2 hω
  have hr_ker : π r = 0 := LinearMap.mem_ker.1 (hker.symm ▸ Submodule.mem_span_singleton_self r)
  refine (hcont.eq_reebVector_iff.2 ⟨har, fun w _ ↦ ?_⟩).symm
  simp [LinearMap.compl₁₂_apply, hr_ker]

end LinearReduction

end Module.Dual

/-! ### 2. Circle Tangent-Space Identification -/

namespace AddCircle

/-- Canonical continuous linear identification of the tangent space of $\mathbb{R}/T\mathbb{Z}$ at
$x$ with $\mathbb{R}$ in the local real lift charts of `AddCircle T`. -/
def tangentSpaceEquiv (T : ℝ) [Fact (0 < T)] (x : AddCircle T) :
    TangentSpace 𝓘(ℝ) x ≃L[ℝ] ℝ where
  toFun v := v
  invFun c := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Evaluation of the canonical tangent-space identification `AddCircle.tangentSpaceEquiv`. -/
@[simp]
theorem tangentSpaceEquiv_apply (T : ℝ) [Fact (0 < T)] (x : AddCircle T)
    (v : TangentSpace 𝓘(ℝ) x) :
    tangentSpaceEquiv T x v = v :=
  (rfl)

/-- Evaluation of the inverse of `AddCircle.tangentSpaceEquiv`. -/
@[simp]
theorem tangentSpaceEquiv_symm_apply (T : ℝ) [Fact (0 < T)] (x : AddCircle T) (c : ℝ) :
    (tangentSpaceEquiv T x).symm c = c :=
  (rfl)

end AddCircle

/-! ### 3. Boothby–Wang Submersions on Smooth Manifolds -/

namespace TauCeti.SmoothForm

section BoothbyWang

open scoped ContDiff

variable {EP HP P EB HB B : Type*}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

private instance instIsManifoldTwoP : IsManifold IP 2 P := .of_le (n := ∞) (by norm_num)

private instance instIsManifoldTwoB : IsManifold IB 2 B := .of_le (n := ∞) (by norm_num)

variable (IB) in
/-- A smooth map $\pi \colon P \to B$ together with $\alpha \in \Omega^1(P)$,
$\eta \in \Omega^2(B)$, and a vector field $R$ on $P$ forms a **Boothby–Wang submersion** if $\pi$
is a smooth surjective submersion satisfying $d\alpha = \pi^* \eta$,
$\ker(d\pi_p) = \mathbb{R} R_p$,
and $\alpha_p(R_p) = 1$ at every point $p \in P$. -/
def IsBoothbyWangSubmersion (π : P → B) (α : SmoothForm IP P ℝ 1) (η : SmoothTwoForm IB B)
    (R : (p : P) → TangentSpace IP p) : Prop :=
  ∃ hπ : IsSubmersion IP IB ∞ π, Surjective π ∧
    mextDerivₗ IP 1 α = mpullback π hπ.contMDiff η ∧
    (∀ p, LinearMap.ker (mfderiv IP IB π p).toLinearMap = ℝ ∙ R p) ∧
    ∀ p, α.1 p ![R p] = 1

/-- Definitional characterization of `IsBoothbyWangSubmersion`. -/
@[simp, grind =]
theorem isBoothbyWangSubmersion_iff {π : P → B} {α : SmoothForm IP P ℝ 1}
    {η : SmoothTwoForm IB B} {R : (p : P) → TangentSpace IP p} :
    IsBoothbyWangSubmersion IB π α η R ↔
      ∃ hπ : IsSubmersion IP IB ∞ π, Surjective π ∧
        mextDerivₗ IP 1 α = mpullback π hπ.contMDiff η ∧
        (∀ p, LinearMap.ker (mfderiv IP IB π p).toLinearMap = ℝ ∙ R p) ∧
        ∀ p, α.1 p ![R p] = 1 :=
  Iff.rfl

namespace IsBoothbyWangSubmersion

variable {π : P → B} {α : SmoothForm IP P ℝ 1} {η : SmoothTwoForm IB B}
  {R : (p : P) → TangentSpace IP p} (h : IsBoothbyWangSubmersion IB π α η R)
include h

/-- The projection of a Boothby–Wang submersion is a smooth submersion. -/
theorem isSubmersion : IsSubmersion IP IB ∞ π :=
  h.choose

/-- The projection of a Boothby–Wang submersion is surjective. -/
theorem surjective : Surjective π :=
  h.choose_spec.1

/-- In a Boothby–Wang submersion, the exterior derivative $d\alpha$ is the pullback $\pi^* \eta$. -/
theorem mextDerivₗ_eq : mextDerivₗ IP 1 α = mpullback π h.isSubmersion.contMDiff η :=
  h.choose_spec.2.1

/-- At every point $p \in P$, the vertical tangent kernel $\ker(d\pi_p)$ is spanned by $R_p$. -/
theorem ker_mfderiv_eq (p : P) : LinearMap.ker (mfderiv IP IB π p).toLinearMap = ℝ ∙ R p :=
  h.choose_spec.2.2.1 p

/-- At every point $p \in P$, the one-form $\alpha$ normalizes $R_p$ to $1$. -/
theorem apply_vertical (p : P) : α.1 p ![R p] = 1 :=
  h.choose_spec.2.2.2 p

/-- The differential $d\pi_p$ of a Boothby–Wang submersion is surjective at every $p \in P$. -/
theorem surjective_mfderiv (p : P) : Surjective (mfderiv IP IB π p) :=
  h.isSubmersion.surjective_mfderiv (by simp) p

/-- The vertical generator $R_p$ lies in $\ker(d\pi_p)$. -/
theorem mfderiv_vertical_eq_zero (p : P) : mfderiv IP IB π p (R p) = 0 := by
  have hmem : R p ∈ LinearMap.ker (mfderiv IP IB π p).toLinearMap := by
    rw [h.ker_mfderiv_eq p]
    exact Submodule.mem_span_singleton_self (R p)
  exact LinearMap.mem_ker.1 hmem

/-- Pointwise bilinear-form expression of $d\alpha_p = (d\pi_p)^* \eta_{\pi(p)}$. -/
theorem bilinFormAt_mextDerivₗ (p : P) :
    (mextDerivₗ IP 1 α).bilinFormAt p =
      (η.bilinFormAt (π p)).compl₁₂ (mfderiv IP IB π p).toLinearMap
        (mfderiv IP IB π p).toLinearMap := by
  ext u v
  rw [h.mextDerivₗ_eq, bilinFormAt_apply, eval₂_mpullback, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.coe_coe, bilinFormAt_apply]

/-- At every point $p \in P$, the tangent space decomposes as the direct sum
$T_p P = \ker(\alpha_p) \oplus \mathbb{R} R_p$. -/
theorem isCompl_kerDistribution_span (p : P) :
    IsCompl (α.kerDistribution p) (ℝ ∙ R p) := by
  rw [kerDistribution_def, ← h.ker_mfderiv_eq p]
  refine Module.Dual.isCompl_ker_of_span_ker (r := R p) ?_ (h.ker_mfderiv_eq p)
  rw [degreeOneEquiv_coe_apply, h.apply_vertical p]

/-- Fiberwise linear isomorphism $d\pi_p|_{\ker(\alpha_p)} \colon \ker(\alpha_p) \xrightarrow{\sim}
T_{\pi(p)} B$ induced by a Boothby–Wang submersion. -/
def kerDistributionEquiv (p : P) :
    α.kerDistribution p ≃ₗ[ℝ] TangentSpace IB (π p) :=
  (LinearEquiv.ofEq _ _ (kerDistribution_def α p)).trans <|
    Module.Dual.kerEquivOfSpanKer (h.surjective_mfderiv p)
      (by rw [degreeOneEquiv_coe_apply, h.apply_vertical p]) (h.ker_mfderiv_eq p)

/-- Evaluating `kerDistributionEquiv` on $u \in \ker(\alpha_p)$ returns $d\pi_p(u)$. -/
@[simp]
theorem kerDistributionEquiv_apply (p : P) (u : α.kerDistribution p) :
    h.kerDistributionEquiv p u = mfderiv IP IB π p u.1 :=
  (rfl)

/-- The inverse of `kerDistributionEquiv` sends $d\pi_p(v)$ to the horizontal projection
$v - \alpha_p(v) R_p$. -/
@[simp]
theorem coe_kerDistributionEquiv_symm_apply (p : P) (v : TangentSpace IP p) :
    ((h.kerDistributionEquiv p).symm (mfderiv IP IB π p v) : TangentSpace IP p) =
      v - α.1 p ![v] • R p := by
  change ((Module.Dual.kerEquivOfSpanKer (h.surjective_mfderiv p)
    (by rw [degreeOneEquiv_coe_apply, h.apply_vertical p])
    (h.ker_mfderiv_eq p)).symm ((mfderiv IP IB π p).toLinearMap v) : TangentSpace IP p) =
    v - α.1 p ![v] • R p
  rw [Module.Dual.coe_kerEquivOfSpanKer_symm_apply, Module.Dual.horizontalProj_apply,
    degreeOneEquiv_coe_apply]

/-- On the horizontal hyperplane $\ker(\alpha_p)$, the exterior derivative $d\alpha_p$ intertwines
with $\eta_{\pi(p)}$ under `kerDistributionEquiv`. -/
theorem mextDeriv_kerDistribution_eq (p : P) (u v : α.kerDistribution p) :
    mextDeriv α.1 p ![u.1, v.1] =
      η.eval₂ (π p) (h.kerDistributionEquiv p u) (h.kerDistributionEquiv p v) := by
  rw [mextDeriv_eq_bilinFormAt, h.bilinFormAt_mextDerivₗ p, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.coe_coe, bilinFormAt_apply, kerDistributionEquiv_apply,
    kerDistributionEquiv_apply]

/-- The base two-form $\eta$ of a Boothby–Wang submersion is automatically closed ($d\eta = 0$),
since $\pi^* d\eta = d(\pi^* \eta) = d(d\alpha) = 0$ and pullback along a surjective submersion is
injective. -/
theorem isClosed_base : η.IsClosed := by
  rw [← h.isSubmersion.isClosed_mpullback_iff h.surjective, ← h.mextDerivₗ_eq]
  exact isClosed_mextDerivₗ α

/-- **Boothby–Wang contact–nondegeneracy equivalence.** In a Boothby–Wang submersion, $\alpha$ is a
contact form on $P$ if and only if $\eta$ is fiberwise nondegenerate on $B$. -/
theorem isContactForm_iff_isNondegenerate :
    α.IsContactForm ↔ η.IsNondegenerate := by
  rw [isContactForm_def, SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot]
  constructor
  · intro hα b
    obtain ⟨p, rfl⟩ := h.surjective b
    have hηp : (η.bilinFormAt (π p)).Nondegenerate := by
      have hp := hα p
      rw [h.bilinFormAt_mextDerivₗ p] at hp
      exact (Module.Dual.isContact_compl₁₂_iff_nondegenerate (h.surjective_mfderiv p)
        (by rw [degreeOneEquiv_coe_apply, h.apply_vertical p]) (h.ker_mfderiv_eq p) _).1 hp
    rw [LinearMap.ker_eq_bot']
    exact fun v hv ↦ hηp.1 v fun w ↦ LinearMap.congr_fun hv w
  · intro hη p
    rw [h.bilinFormAt_mextDerivₗ p]
    refine (Module.Dual.isContact_compl₁₂_iff_nondegenerate (h.surjective_mfderiv p)
      (by rw [degreeOneEquiv_coe_apply, h.apply_vertical p]) (h.ker_mfderiv_eq p) _).2 ?_
    have hker := hη (π p)
    rw [LinearMap.ker_eq_bot'] at hker
    have hrefl := (isAlt_bilinFormAt η (π p)).isRefl
    exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).2 fun v hv ↦
      hker v (LinearMap.ext hv)

/-- **Boothby–Wang contact–symplectic equivalence.** In a Boothby–Wang submersion, $\alpha$ is a
contact form on $P$ if and only if $\eta$ is a symplectic form on $B$. -/
theorem isContactForm_iff_isSymplectic :
    α.IsContactForm ↔ η.IsSymplectic := by
  rw [h.isContactForm_iff_isNondegenerate]
  exact ⟨fun hnd ↦ ⟨h.isClosed_base, hnd⟩, fun hs ↦ hs.isNondegenerate⟩

/-- **Three-way Boothby–Wang equivalence.** For a Boothby–Wang submersion $(\pi, \alpha, \eta, R)$,
the conditions (1) $\alpha$ is a contact form on $P$, (2) $\eta$ is fiberwise nondegenerate on $B$,
and (3) $\eta$ is a symplectic form on $B$ are mutually equivalent. -/
theorem isContactForm_tfae :
    List.TFAE [α.IsContactForm, η.IsNondegenerate, η.IsSymplectic] := by
  tfae_have 1 ↔ 2 := h.isContactForm_iff_isNondegenerate
  tfae_have 1 ↔ 3 := h.isContactForm_iff_isSymplectic
  tfae_finish

section FiniteDimensional

variable [FiniteDimensional ℝ EP]

/-- On a finite-dimensional total space $P$, when $\alpha$ is a contact form in a Boothby–Wang
submersion $(\pi, \alpha, \eta, R)$, the Reeb vector field $R_\alpha$ is identically $R$. -/
theorem reebVectorField_eq (hα : α.IsContactForm) :
    α.reebVectorField = R := by
  funext p
  refine (hα.eq_reebVectorField_iff.2 ⟨h.apply_vertical p, fun w ↦ ?_⟩).symm
  rw [mextDeriv_eq_bilinFormAt, h.bilinFormAt_mextDerivₗ p, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.coe_coe, h.mfderiv_vertical_eq_zero p, map_zero, LinearMap.zero_apply]

/-- The Reeb vector field of a contact Boothby–Wang submersion is vertical:
$d\pi_p(R_\alpha(p)) = 0$ at every $p \in P$. -/
theorem mfderiv_reebVectorField_eq_zero (hα : α.IsContactForm) (p : P) :
    mfderiv IP IB π p (α.reebVectorField p) = 0 := by
  rw [h.reebVectorField_eq hα, h.mfderiv_vertical_eq_zero p]

/-- For every integral curve $\gamma \colon \mathbb{R} \to P$ of the Reeb vector field $R_\alpha$
of a contact Boothby–Wang submersion, the projected curve $\pi \circ \gamma \colon \mathbb{R} \to B$
has vanishing derivative everywhere. -/
theorem mfderiv_comp_isMIntegralCurve_reebVectorField_eq_zero (hα : α.IsContactForm)
    {γ : ℝ → P} (hγ : IsMIntegralCurve γ α.reebVectorField) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) IB (π ∘ γ) t = 0 := by
  have hzero : (mfderiv IP IB π (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (α.reebVectorField (γ t))) = 0 := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, h.mfderiv_reebVectorField_eq_zero hα (γ t),
      ContinuousLinearMap.toSpanSingleton_zero]
  exact (((h.isSubmersion.contMDiff (γ t)).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp t
    (hγ t)).congr_mfderiv hzero).mfderiv

/-- Every integral curve $\gamma \colon \mathbb{R} \to P$ of the Reeb vector field $R_\alpha$ of a
contact Boothby–Wang submersion stays in a single fiber of $\pi$: $\pi(\gamma(t)) = \pi(\gamma(s))$
for all $t, s \in \mathbb{R}$. -/
theorem apply_isMIntegralCurve_reebVectorField_eq (hα : α.IsContactForm)
    {γ : ℝ → P} (hγ : IsMIntegralCurve γ α.reebVectorField) (t s : ℝ) :
    π (γ t) = π (γ s) := by
  have : IsManifold IB 1 B := .of_le (n := ∞) (by norm_num)
  have hdiff : MDifferentiable 𝓘(ℝ, ℝ) IB (π ∘ γ) := fun u ↦
    ((h.isSubmersion.contMDiff (γ u)).mdifferentiableAt (by simp)).comp u
      (hγ u).mdifferentiableAt
  exact hdiff.apply_eq_of_mfderiv_eq_zero
    (h.mfderiv_comp_isMIntegralCurve_reebVectorField_eq_zero hα hγ) t s

end FiniteDimensional

end IsBoothbyWangSubmersion

end BoothbyWang

/-! ### 4. Circle Contactization, Periodic Reeb Orbits, and Reeb Action -/

section CircleContactization

open scoped ContDiff

/-- The **unit vertical vector field** $(0, 1)$ on $W \times (\mathbb{R}/T\mathbb{Z})$. -/
def circleVerticalField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
    (T : ℝ) [Fact (0 < T)] (p : W × AddCircle T) :
    TangentSpace (I.prod 𝓘(ℝ)) p :=
  (Manifold.tangentSpaceProdEquiv p).symm (0, (AddCircle.tangentSpaceEquiv T p.2).symm 1)

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]

/-- Definitional unfolding of `circleVerticalField`. -/
theorem circleVerticalField_def (T : ℝ) [Fact (0 < T)] (p : W × AddCircle T) :
    circleVerticalField I W T p =
      (Manifold.tangentSpaceProdEquiv p).symm (0, (AddCircle.tangentSpaceEquiv T p.2).symm 1) :=
  (rfl)

/-- Under the product tangent-space equivalence, `circleVerticalField` corresponds to $(0, 1)$. -/
theorem tangentSpaceProdEquiv_circleVerticalField (T : ℝ) [Fact (0 < T)] (p : W × AddCircle T) :
    Manifold.tangentSpaceProdEquiv p (circleVerticalField I W T p) =
      (0, (AddCircle.tangentSpaceEquiv T p.2).symm 1) :=
  (Manifold.tangentSpaceProdEquiv p).apply_symm_apply _

/-- At every point of $W \times (\mathbb{R}/T\mathbb{Z})$, the vertical kernel of the first
projection $\mathrm{pr}_1 \colon W \times (\mathbb{R}/T\mathbb{Z}) \to W$ is spanned by the unit
vertical vector $(0, 1)$. -/
theorem ker_mfderiv_fst_addCircle (T : ℝ) [Fact (0 < T)] (p : W × AddCircle T) :
    LinearMap.ker (mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p).toLinearMap =
      ℝ ∙ circleVerticalField I W T p := by
  ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  have hmf (u : TangentSpace (I.prod 𝓘(ℝ)) p) :
      mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p u = (Manifold.tangentSpaceProdEquiv p u).1 := by
    rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]
    rfl
  refine ⟨fun hv ↦ ⟨AddCircle.tangentSpaceEquiv T p.2 (Manifold.tangentSpaceProdEquiv p v).2,
      ?_⟩, ?_⟩
  · apply (Manifold.tangentSpaceProdEquiv p).injective
    rw [map_smul, tangentSpaceProdEquiv_circleVerticalField, Prod.smul_mk, smul_zero,
      ← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext (hmf v ▸ hv).symm rfl
  · rintro ⟨c, rfl⟩
    rw [map_smul, hmf, tangentSpaceProdEquiv_circleVerticalField, smul_zero]

/-- The fiber curve $t \mapsto (w, [t])$ in $W \times (\mathbb{R}/T\mathbb{Z})$ has manifold
derivative equal to the unit vertical vector $(0, 1)$ at every $t \in \mathbb{R}$. -/
theorem hasMFDerivAt_fiberCurve (T : ℝ) [Fact (0 < T)] (w : W) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, (s : AddCircle T))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (circleVerticalField I W T (w, (t : AddCircle T)))) := by
  have hw_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ w) t 0 := hasMFDerivAt_const w t
  have ht_deriv := AddCircle.hasMFDerivAt_coe T t
  have hprod := hw_deriv.prodMk ht_deriv
  have hvel : Manifold.curveVelocity (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, (s : AddCircle T))) t =
      circleVerticalField I W T (w, (t : AddCircle T)) := by
    apply (Manifold.tangentSpaceProdEquiv (w, (t : AddCircle T))).injective
    rw [Manifold.curveVelocity_apply, hprod.mfderiv, tangentSpaceProdEquiv_circleVerticalField,
      Manifold.tangentSpaceProdEquiv_apply]
    rfl
  simpa only [hvel] using Manifold.hasMFDerivAt_curveVelocity hprod.mdifferentiableAt

/-- For every $w \in W$, the fiber curve $t \mapsto (w, [t])$ is a global integral curve of the
unit vertical field `circleVerticalField`. -/
theorem isMIntegralCurve_fiberCurve_circleVerticalField (T : ℝ) [Fact (0 < T)] (w : W) :
    IsMIntegralCurve (fun t : ℝ ↦ (w, (t : AddCircle T))) (circleVerticalField I W T) :=
  hasMFDerivAt_fiberCurve T w

omit [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W] in
/-- For every $w \in W$ and period $T \in \mathbb{R}$, the fiber curve $t \mapsto (w, [t])$ in
$W \times (\mathbb{R}/T\mathbb{Z})$ is periodic of period $T$. -/
theorem periodic_fiberCurve (T : ℝ) (w : W) :
    Periodic (fun t : ℝ ↦ (w, (t : AddCircle T))) T := fun t ↦ by
  simp

variable [IsManifold I ∞ W]

/-- The **circle contactization form** $\alpha_{\theta, T} = \mathrm{pr}_2^*(dt_T) -
\mathrm{pr}_1^*(\theta)$ on $W \times (\mathbb{R}/T\mathbb{Z})$ associated to a smooth one-form
$\theta \in \Omega^1(W)$ and a positive period $T > 0$. -/
def circleContactization (T : ℝ) [Fact (0 < T)] (θ : SmoothForm I W ℝ 1) :
    SmoothForm (I.prod 𝓘(ℝ)) (W × AddCircle T) ℝ 1 :=
  mpullback Prod.snd contMDiff_snd (AddCircle.timeForm T) - mpullback Prod.fst contMDiff_fst θ

/-- Definitional unfolding of `circleContactization`. -/
theorem circleContactization_def (T : ℝ) [Fact (0 < T)] (θ : SmoothForm I W ℝ 1) :
    θ.circleContactization T =
      mpullback Prod.snd contMDiff_snd (AddCircle.timeForm T) -
        mpullback Prod.fst contMDiff_fst θ :=
  (rfl)

/-- The circle contactization form $\alpha_{\theta, T}$ sends a tangent vector $(v, c)$ at
$(w, [t])$ to $c - \theta_w(v)$. -/
@[simp, grind =]
theorem circleContactization_apply (T : ℝ) [Fact (0 < T)] (θ : SmoothForm I W ℝ 1)
    (p : W × AddCircle T) (v : TangentSpace (I.prod 𝓘(ℝ)) p) :
    (θ.circleContactization T).1 p ![v] =
      AddCircle.tangentSpaceEquiv T p.2 (Manifold.tangentSpaceProdEquiv p v).2 -
        θ.1 p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] := by
  simp only [circleContactization, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, mpullback_fst_apply, mpullback_snd_apply,
    AddCircle.timeForm_apply, AddCircle.tangentSpaceEquiv_apply, Matrix.cons_val_zero]
  congr 2
  ext i
  fin_cases i
  rfl

variable (I) in
/-- The exterior derivative of the circle contactization form $\alpha_{\theta, T}$ is
$\mathrm{pr}_1^*(-d\theta)$. -/
theorem mextDerivₗ_circleContactization (T : ℝ) [Fact (0 < T)] (θ : SmoothForm I W ℝ 1) :
    mextDerivₗ (I.prod 𝓘(ℝ)) 1 (θ.circleContactization T) =
      mpullback Prod.fst contMDiff_fst (-mextDerivₗ I 1 θ) := by
  have hdt : mextDerivₗ 𝓘(ℝ) 1 (AddCircle.timeForm T) = 0 :=
    (isClosed_iff_mextDerivₗ_eq_zero _).1 (AddCircle.isClosed_timeForm T)
  rw [circleContactization, map_sub, mextDerivₗ_mpullback, mextDerivₗ_mpullback, hdt, map_zero,
    zero_sub, map_neg]

/-- The circle contactization form $\alpha_{\theta, T}$ evaluates to $1$ on
`circleVerticalField`. -/
theorem circleContactization_apply_circleVerticalField (T : ℝ) [Fact (0 < T)]
    (θ : SmoothForm I W ℝ 1) (p : W × AddCircle T) :
    (θ.circleContactization T).1 p ![circleVerticalField I W T p] = 1 := by
  rw [circleContactization_apply, tangentSpaceProdEquiv_circleVerticalField,
    ContinuousLinearEquiv.apply_symm_apply, (θ.1 p.1).map_coord_zero 0 rfl, sub_zero]

/-- For every smooth one-form $\theta \in \Omega^1(W)$ and period $T > 0$, the first projection
$\mathrm{pr}_1 \colon W \times (\mathbb{R}/T\mathbb{Z}) \to W$ together with
$\alpha_{\theta, T}$, $-d\theta$, and the unit vertical field $(0, 1)$ forms a Boothby–Wang
submersion. -/
theorem isBoothbyWangSubmersion_circleContactization (T : ℝ) [Fact (0 < T)]
    (θ : SmoothForm I W ℝ 1) :
    IsBoothbyWangSubmersion I (Prod.fst : W × AddCircle T → W)
      (θ.circleContactization T) (-mextDerivₗ I 1 θ) (circleVerticalField I W T) :=
  ⟨Manifold.isSubmersion_fst, Prod.fst_surjective, mextDerivₗ_circleContactization I T θ,
    ker_mfderiv_fst_addCircle T, circleContactization_apply_circleVerticalField T θ⟩

/-- **Circle contactization contact criterion.** The circle contactization form $\alpha_{\theta, T}$
on $W \times (\mathbb{R}/T\mathbb{Z})$ is a contact form if and only if $-d\theta$ is fiberwise
nondegenerate on $W$. -/
theorem isContactForm_circleContactization_iff (T : ℝ) [Fact (0 < T)] {θ : SmoothForm I W ℝ 1} :
    (θ.circleContactization T).IsContactForm ↔
      SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ) :=
  (isBoothbyWangSubmersion_circleContactization T θ).isContactForm_iff_isNondegenerate

/-- The circle contactization form $\alpha_{\theta, T}$ on $W \times (\mathbb{R}/T\mathbb{Z})$ is a
contact form if and only if the linear contactization $dz - \theta$ on $W \times \mathbb{R}$ is a
contact form. -/
theorem isContactForm_circleContactization_iff_contactization (T : ℝ) [Fact (0 < T)]
    {θ : SmoothForm I W ℝ 1} :
    (θ.circleContactization T).IsContactForm ↔ θ.contactization.IsContactForm := by
  rw [isContactForm_circleContactization_iff, isContactForm_contactization_iff]

/-- When $W$ is finite-dimensional and $-d\theta$ is nondegenerate, the Reeb vector field of the
circle contactization $\alpha_{\theta, T}$ is identically the unit vertical field $(0, 1)$. -/
theorem reebVectorField_circleContactization [FiniteDimensional ℝ E] (T : ℝ) [Fact (0 < T)]
    {θ : SmoothForm I W ℝ 1} (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) :
    (θ.circleContactization T).reebVectorField = circleVerticalField I W T := by
  have : FiniteDimensional ℝ (E × ℝ) := inferInstance
  exact (isBoothbyWangSubmersion_circleContactization T θ).reebVectorField_eq
    ((isContactForm_circleContactization_iff T).2 hθ)

/-- When $W$ is finite-dimensional and $-d\theta$ is nondegenerate, every fiber curve
$\gamma_w(t) = (w, [t])$ is an integral curve of the Reeb vector field of $\alpha_{\theta, T}$. -/
theorem isMIntegralCurve_fiberCurve_reebVectorField [FiniteDimensional ℝ E] (T : ℝ) [Fact (0 < T)]
    {θ : SmoothForm I W ℝ 1} (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (w : W) :
    IsMIntegralCurve (fun t : ℝ ↦ (w, (t : AddCircle T)))
      (θ.circleContactization T).reebVectorField := by
  rw [reebVectorField_circleContactization T hθ]
  exact isMIntegralCurve_fiberCurve_circleVerticalField T w

/-- Along any interval $[a, b]$, the line integral of the circle contactization form
$\alpha_{\theta, T}$ along the fiber curve $\gamma_w(t) = (w, [t])$ equals $b - a$. -/
theorem pathIntegral_circleContactization_fiberCurve (T : ℝ) [Fact (0 < T)]
    (θ : SmoothForm I W ℝ 1) (w : W) (a b : ℝ) :
    pathIntegral (θ.circleContactization T).1 (fun t : ℝ ↦ (w, (t : AddCircle T))) a b = b - a := by
  rw [pathIntegral_def]
  have hvel (t : ℝ) :
      Manifold.curveVelocity (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, (s : AddCircle T))) t =
        circleVerticalField I W T (w, (t : AddCircle T)) := by
    simpa only [Manifold.curveVelocityWithin_univ] using
      Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hasMFDerivAt_fiberCurve T w t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
  have hint (t : ℝ) :
      (θ.circleContactization T).1 (w, (t : AddCircle T))
        (fun _ ↦ Manifold.curveVelocity (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, (s : AddCircle T))) t) =
        (1 : ℝ) := by
    rw [hvel t]
    have hvec : (fun _ : Fin 1 ↦ circleVerticalField I W T (w, (t : AddCircle T))) =
        ![circleVerticalField I W T (w, (t : AddCircle T))] := by
      ext i; fin_cases i; rfl
    rw [hvec, circleContactization_apply_circleVerticalField]
  simp_rw [hint]
  exact (intervalIntegral.integral_const (1 : ℝ)).trans (by simp)

/-- **Reeb action of one periodic fiber circuit.** Over one full period $[0, T]$, the action
integral $\int_0^T \gamma_w^*(\alpha_{\theta, T})$ along the periodic fiber orbit
$\gamma_w(t) = (w, [t])$ equals $T$. -/
@[simp]
theorem pathIntegral_circleContactization_fiberCurve_zero_period (T : ℝ) [Fact (0 < T)]
    (θ : SmoothForm I W ℝ 1) (w : W) :
    pathIntegral (θ.circleContactization T).1 (fun t : ℝ ↦ (w, (t : AddCircle T))) 0 T = T := by
  rw [pathIntegral_circleContactization_fiberCurve, sub_zero]

end CircleContactization

/-! ### 5. Domain-Authentic Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

open scoped ContDiff

private instance instFactOnePosReal : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private def planeXDy : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  ⟨_root_.Prod.realPlaneXDy,
    (isSmoothForm_modelSpace_iff.2 _root_.Prod.contDiff_realPlaneXDy).mem_smoothBundleForms⟩

private theorem isNondegenerate_neg_mextDerivₗ_planeXDy :
    SmoothTwoForm.IsNondegenerate (-mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeXDy) := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro p v hv
  let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (1, 0)
  let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, 1)
  have h₁ := hv e₁
  have h₂ := hv e₂
  have hd : mextDeriv planeXDy.1 =
      fun q ↦ (_root_.Prod.realPlaneDx q).wedge (_root_.Prod.realPlaneDy q) :=
    TauCeti.Prod.mextDeriv_realPlaneXDy
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, mextDerivₗ_apply, hd] at h₁ h₂
  let v' : ℝ × ℝ := v
  change -(p.realPlaneDx.wedge p.realPlaneDy) ![v', (1, 0)] = 0 at h₁
  change -(p.realPlaneDx.wedge p.realPlaneDy) ![v', (0, 1)] = 0 at h₂
  simp only [ContinuousAlternatingMap.wedge_apply_one_one, _root_.Prod.realPlaneDx_apply,
    _root_.Prod.realPlaneDy_apply, Matrix.cons_val_zero] at h₁ h₂
  exact Prod.ext (show v'.1 = 0 by linarith) (show v'.2 = 0 by linarith)

/-- **Positive contact Boothby–Wang witness**: on $(\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R}/\mathbb{Z})$, the circle contactization $dt_1 - x\,dy$ is a contact Boothby–Wang
submersion over $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_isBoothbyWangSubmersion_and_isContactForm :
    ∃ (α : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (1 : ℝ)) ℝ 1)
      (η : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      (R : (p : (ℝ × ℝ) × AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) p),
      IsBoothbyWangSubmersion 𝓘(ℝ, ℝ × ℝ) Prod.fst α η R ∧ α.IsContactForm :=
  ⟨planeXDy.circleContactization 1, -mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeXDy,
    circleVerticalField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1,
    isBoothbyWangSubmersion_circleContactization 1 planeXDy,
    (isContactForm_circleContactization_iff 1).2 isNondegenerate_neg_mextDerivₗ_planeXDy⟩

/-- **Non-contact Boothby–Wang witness**: on $(\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R}/\mathbb{Z})$, the circle contactization of the zero one-form ($dt_1$) satisfies
`IsBoothbyWangSubmersion` over $\mathbb{R} \times \mathbb{R}$ with zero curvature, so it is not a
contact form. -/
theorem exists_isBoothbyWangSubmersion_and_not_isContactForm :
    ∃ (α : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (1 : ℝ)) ℝ 1)
      (η : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      (R : (p : (ℝ × ℝ) × AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) p),
      IsBoothbyWangSubmersion 𝓘(ℝ, ℝ × ℝ) Prod.fst α η R ∧ ¬ α.IsContactForm := by
  refine ⟨(0 : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1).circleContactization 1,
    -mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 0, circleVerticalField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1,
    isBoothbyWangSubmersion_circleContactization 1 0, ?_⟩
  rw [isContactForm_circleContactization_iff, map_zero, neg_zero,
    SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  push Not
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)), v = ((1, 0) : ℝ × ℝ) :=
    ⟨_, rfl⟩
  refine ⟨((0 : ℝ), (0 : ℝ)), v, ?_, fun h0 ↦ ?_⟩
  · intro w
    simp [SmoothBundleForm.eval₂_apply]
  · have hfst : (1 : ℝ) = 0 := congrArg Prod.fst (hv.symm.trans h0)
    exact one_ne_zero hfst

/-- **Negative Boothby–Wang witness**: on $(\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R}/\mathbb{Z})$, the zero one-form cannot participate in any Boothby–Wang submersion
because $\alpha_p(R_p) = 0 \neq 1$. -/
theorem not_isBoothbyWangSubmersion_zero
    (π : (ℝ × ℝ) × AddCircle (1 : ℝ) → ℝ × ℝ)
    (η : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (R : (p : (ℝ × ℝ) × AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) p) :
    ¬ IsBoothbyWangSubmersion 𝓘(ℝ, ℝ × ℝ) π 0 η R := by
  intro h
  have h1 := h.apply_vertical ((0, 0), (0 : AddCircle (1 : ℝ)))
  simp at h1

end Witnesses

end TauCeti.SmoothForm

end
