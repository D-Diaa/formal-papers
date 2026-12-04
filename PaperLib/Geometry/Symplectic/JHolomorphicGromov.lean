module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.VirtualDimension
public import PaperLib.Geometry.Symplectic.LinearCauchyRiemann
public import PaperLib.Geometry.SymplecticContact.SymplecticDarbouxHam
public import PaperLib.Geometry.SymplecticFloer.GromovCompactness
public import PaperLib.Geometry.SymplecticFloer.GromovRigidity
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# Pseudoholomorphic Curves, Energy Identity, Riemann–Roch Index, and Gromov Compactness

This module develops the unified manifold-level theory of $\sigma$-compatible and $\sigma$-tame
smooth almost complex structures, the nonlinear Cauchy–Riemann $(0,1)$-operator
$\bar\partial_{j,J}$, Gromov's pointwise symplectic energy identity, the linearized real
Cauchy–Riemann Riemann–Roch Fredholm index (closed, bordered, and nodal clutching), and Gromov
bubbling compactness under standard Lean axioms:

1. **Compatible and tame almost complex spaces and symmetrized Riemannian forms**:
   `PaperLib.Symplectic.CompatibleAlmostComplex`, `PaperLib.Symplectic.TameAlmostComplex`, polar
   retraction existence on Hausdorff $\sigma$-compact nondegenerate manifolds, Cayley path
   interpolation between compatible structures, and the symmetrized bilinear metric
   `PaperLib.Symplectic.tameMetricAt`.
2. **Nonlinear Cauchy–Riemann $(0,1)$-operator and Gromov energy decomposition**:
   `PaperLib.Symplectic.nonlinearHolomorphicAt` and `PaperLib.Symplectic.nonlinearDbarAt`,
   complex-linearity and antilinearity, exact characterization of `TauCeti.IsPseudoholomorphic` by
   vanishing of $\bar\partial_{j,J} u$, chain rules under pseudoholomorphic composition, and the
   identity
   $\|du(e)\|_{g_{\sigma,J}}^2 + \|du(j e)\|_{g_{\sigma,J}}^2
     = 2\,\sigma(du(e), du(j e)) + 4\,\|\bar\partial_{j,J} u(e)\|_{g_{\sigma,J}}^2$.
3. **Real Cauchy–Riemann Riemann–Roch Fredholm index and nodal gluing**:
   `PaperLib.Symplectic.realCRIndexClosed` and `PaperLib.Symplectic.realCRIndexBordered`,
   comparison with `PaperLib.AlgebraicGeometry.expectedVirtualDim`, genus-$0$ and disk
   specializations, and clutching additivity over `TauCeti.DualGraph`.
4. **Bubbling energy quantization and Gromov compactness**:
   `PaperLib.Symplectic.GromovBubbleLimit`, existence from
   `TauCeti.gromov_pseudoholomorphic_compactness`, bubble-free convergence below the energy quantum
   or on symplectically aspherical manifolds, and explicit non-degenerate witnesses on
   $(S^2, \omega_{S^2})$ and $(\mathbb{T}^2, \omega_{\mathbb{T}^2})$.

## Main declarations

- `PaperLib.Symplectic.CompatibleAlmostComplex`, `PaperLib.Symplectic.TameAlmostComplex`,
  `PaperLib.Symplectic.CompatibleAlmostComplex.toTameAlmostComplex`,
  `PaperLib.Symplectic.nonempty_compatibleAlmostComplex`,
  `PaperLib.Symplectic.nonempty_tameAlmostComplex`,
  `PaperLib.Symplectic.tameMetricAt`, `PaperLib.Symplectic.tameMetricAt_eq_eval₂_of_compatible`,
  `PaperLib.Symplectic.compatibleCayleyPathAt`.
- `PaperLib.Symplectic.nonlinearHolomorphicAt`, `PaperLib.Symplectic.nonlinearDbarAt`,
  `PaperLib.Symplectic.nonlinearHolomorphicAt_add_nonlinearDbarAt`,
  `PaperLib.Symplectic.isPseudoholomorphicAt_iff_nonlinearDbarAt_eq_zero`,
  `PaperLib.Symplectic.isPseudoholomorphic_iff_forall_nonlinearDbarAt_eq_zero`,
  `PaperLib.Symplectic.dirichletFrameEnergy_eq_two_mul_eval₂_add_four_mul_dbar`.
- `PaperLib.Symplectic.realCRIndexClosed`, `PaperLib.Symplectic.realCRIndexBordered`,
  `PaperLib.Symplectic.realCRIndexClosed_add_autDim_eq_two_mul_expectedVirtualDim`,
  `PaperLib.Symplectic.graphRealCRIndex_clutch`, `PaperLib.Symplectic.graphRealCRIndex_selfClutch`.
- `PaperLib.Symplectic.GromovBubbleLimit`,
  `PaperLib.Symplectic.exists_quantum_and_gromovBubbleLimit`,
  `PaperLib.Symplectic.GromovBubbleLimit.bubbles_eq_empty_of_lt_quantum`,
  `PaperLib.Symplectic.sphereCompatibleAlmostComplex`,
  `PaperLib.Symplectic.sphere_holomorphic_posArea_and_torus_aspherical`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications, vol. 52, 2012.
-/

public section

noncomputable section

open Filter Function Metric Module Set TauCeti Topology
open scoped ContDiff Manifold EuclideanSpace

namespace PaperLib.Symplectic

/-! ### 1. Compatible and Tame Almost Complex Structures and Symmetrized Metrics -/

section CompatibleTame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The space of smooth almost complex structures compatible with a smooth two-form $\sigma$ on
$M$. -/
structure CompatibleAlmostComplex (σ : SmoothTwoForm I M) where
  /-- Underlying smooth almost complex structure on $M$. -/
  struct : SmoothAlmostComplexStructure I M
  /-- Proof that $\sigma$ is compatible with `struct` ($J$-invariant and tamed). -/
  compatible : σ.Compatible struct

/-- Extensionality for `PaperLib.Symplectic.CompatibleAlmostComplex`. -/
@[ext]
theorem CompatibleAlmostComplex.ext {σ : SmoothTwoForm I M}
    {J₁ J₂ : CompatibleAlmostComplex σ} (h : J₁.struct = J₂.struct) : J₁ = J₂ := by
  cases J₁; cases J₂; cases h; rfl

/-- The space of smooth almost complex structures tamed by a smooth two-form $\sigma$ on $M$. -/
structure TameAlmostComplex (σ : SmoothTwoForm I M) where
  /-- Underlying smooth almost complex structure on $M$. -/
  struct : SmoothAlmostComplexStructure I M
  /-- Proof that $\sigma$ tames `struct` ($\sigma_x(v, J_x v) > 0$ for all $v \ne 0$). -/
  tames : σ.Tames struct

/-- Extensionality for `PaperLib.Symplectic.TameAlmostComplex`. -/
@[ext]
theorem TameAlmostComplex.ext {σ : SmoothTwoForm I M}
    {J₁ J₂ : TameAlmostComplex σ} (h : J₁.struct = J₂.struct) : J₁ = J₂ := by
  cases J₁; cases J₂; cases h; rfl

/-- Canonical inclusion of $\sigma$-compatible almost complex structures into $\sigma$-tame almost
complex structures. -/
def CompatibleAlmostComplex.toTameAlmostComplex {σ : SmoothTwoForm I M}
    (J : CompatibleAlmostComplex σ) : TameAlmostComplex σ where
  struct := J.struct
  tames := J.compatible.tames

@[simp]
theorem CompatibleAlmostComplex.toTameAlmostComplex_struct {σ : SmoothTwoForm I M}
    (J : CompatibleAlmostComplex σ) : J.toTameAlmostComplex.struct = J.struct := by rfl

/-- The inclusion of compatible into tame almost complex structures is injective. -/
theorem CompatibleAlmostComplex.toTameAlmostComplex_injective (σ : SmoothTwoForm I M) :
    Function.Injective (CompatibleAlmostComplex.toTameAlmostComplex (σ := σ)) := by
  intro J₁ J₂ h
  apply CompatibleAlmostComplex.ext
  exact congrArg TameAlmostComplex.struct h

/-- Every Hausdorff $\sigma$-compact finite-dimensional manifold equipped with a fiberwise
nondegenerate two-form admits a $\sigma$-compatible smooth almost complex structure via polar
decomposition. -/
theorem nonempty_compatibleAlmostComplex [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    Nonempty (CompatibleAlmostComplex σ) := by
  obtain ⟨J, hJ⟩ := SmoothTwoForm.IsNondegenerate.exists_compatible hσ
  exact ⟨⟨J, hJ⟩⟩

/-- Every Hausdorff $\sigma$-compact finite-dimensional manifold equipped with a fiberwise
nondegenerate two-form admits a $\sigma$-tame smooth almost complex structure. -/
theorem nonempty_tameAlmostComplex [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    Nonempty (TameAlmostComplex σ) := by
  obtain ⟨J⟩ := nonempty_compatibleAlmostComplex hσ
  exact ⟨J.toTameAlmostComplex⟩

/-- The symmetrized bilinear form
$g_{\sigma, J, x}(v, w) = \frac{1}{2}\bigl(\sigma_x(v, J_x w) + \sigma_x(w, J_x v)\bigr)$
associated to a smooth two-form $\sigma$ and smooth almost complex structure $J$ at $x \in M$. -/
def tameMetricAt (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ (2⁻¹ : ℝ) * (SmoothBundleForm.eval₂ σ x v (J x w) +
      SmoothBundleForm.eval₂ σ x w (J x v)))
    (fun v₁ v₂ w ↦ by
      have hb : ∀ a b, SmoothBundleForm.eval₂ σ x a b = (σ.bilinFormAt x) a b :=
        fun a b ↦ (SmoothForm.bilinFormAt_apply σ x a b).symm
      simp only [hb, map_add, LinearMap.add_apply]
      ring)
    (fun c v w ↦ by
      have hb : ∀ a b, SmoothBundleForm.eval₂ σ x a b = (σ.bilinFormAt x) a b :=
        fun a b ↦ (SmoothForm.bilinFormAt_apply σ x a b).symm
      simp only [hb, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun v w₁ w₂ ↦ by
      have hb : ∀ a b, SmoothBundleForm.eval₂ σ x a b = (σ.bilinFormAt x) a b :=
        fun a b ↦ (SmoothForm.bilinFormAt_apply σ x a b).symm
      change (2⁻¹ : ℝ) * (SmoothBundleForm.eval₂ σ x v ((J.toEndomorphism x) (w₁ + w₂)) +
        SmoothBundleForm.eval₂ σ x (w₁ + w₂) ((J.toEndomorphism x) v)) = _
      simp only [hb, map_add, LinearMap.add_apply]
      ring)
    (fun c v w ↦ by
      have hb : ∀ a b, SmoothBundleForm.eval₂ σ x a b = (σ.bilinFormAt x) a b :=
        fun a b ↦ (SmoothForm.bilinFormAt_apply σ x a b).symm
      change (2⁻¹ : ℝ) * (SmoothBundleForm.eval₂ σ x v ((J.toEndomorphism x) (c • w)) +
        SmoothBundleForm.eval₂ σ x (c • w) ((J.toEndomorphism x) v)) = _
      simp only [hb, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)

/-- Pointwise evaluation of the symmetrized bilinear form `PaperLib.Symplectic.tameMetricAt`. -/
theorem tameMetricAt_apply (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (x : M) (v w : TangentSpace I x) :
    tameMetricAt σ J x v w =
      (2⁻¹ : ℝ) * (SmoothBundleForm.eval₂ σ x v (J x w) +
        SmoothBundleForm.eval₂ σ x w (J x v)) := by rfl

/-- Definitional expansion of `PaperLib.Symplectic.tameMetricAt`. -/
theorem tameMetricAt_def (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (x : M) (v w : TangentSpace I x) :
    tameMetricAt σ J x v w =
      (2⁻¹ : ℝ) * (SmoothBundleForm.eval₂ σ x v (J x w) +
        SmoothBundleForm.eval₂ σ x w (J x v)) := by rfl

/-- The bilinear form `PaperLib.Symplectic.tameMetricAt` is symmetric on every tangent space. -/
theorem tameMetricAt_comm (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (x : M) (v w : TangentSpace I x) :
    tameMetricAt σ J x v w = tameMetricAt σ J x w v := by
  simp only [tameMetricAt_apply]
  ring

/-- Symmetry predicate `LinearMap.BilinForm.IsSymm` for `PaperLib.Symplectic.tameMetricAt`. -/
theorem isSymm_tameMetricAt (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (x : M) : (tameMetricAt σ J x).IsSymm :=
  ⟨tameMetricAt_comm σ J x⟩

@[simp]
theorem tameMetricAt_self (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (x : M) (v : TangentSpace I x) :
    tameMetricAt σ J x v v = SmoothBundleForm.eval₂ σ x v (J x v) := by
  simp only [tameMetricAt_apply]
  ring

/-- When $\sigma$ tames $J$, `tameMetricAt` is nonnegative on every tangent vector. -/
theorem tameMetricAt_self_nonneg_of_tames {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (ht : σ.Tames J) (x : M) (v : TangentSpace I x) :
    0 ≤ tameMetricAt σ J x v v := by
  rw [tameMetricAt_self]
  by_cases hv : v = 0
  · subst hv
    rw [← SmoothForm.bilinFormAt_apply]
    simp
  · exact (SmoothTwoForm.tames_iff.mp ht x v hv).le

/-- When $\sigma$ tames $J$, `tameMetricAt` is strictly positive on every nonzero tangent
vector. -/
theorem tameMetricAt_self_pos_of_tames {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (ht : σ.Tames J) (x : M) {v : TangentSpace I x}
    (hv : v ≠ 0) : 0 < tameMetricAt σ J x v v := by
  rw [tameMetricAt_self]
  exact SmoothTwoForm.tames_iff.mp ht x v hv

/-- When $\sigma$ tames $J$, `tameMetricAt σ J x v v = 0` holds if and only if $v = 0$. -/
theorem tameMetricAt_self_eq_zero_iff_of_tames {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (ht : σ.Tames J) (x : M) (v : TangentSpace I x) :
    tameMetricAt σ J x v v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hv
    exact (tameMetricAt_self_pos_of_tames ht x hv).ne' h0
  · subst hv
    rw [tameMetricAt_self, ← SmoothForm.bilinFormAt_apply]
    simp

private lemma eval₂_swap_neg (σ : SmoothTwoForm I M) (x : M) (a b : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x a b = -SmoothBundleForm.eval₂ σ x b a := by
  simp only [← SmoothForm.bilinFormAt_apply]
  have h0 : (σ.bilinFormAt x) (a + b) (a + b) = 0 := SmoothForm.isAlt_bilinFormAt σ x (a + b)
  have ha : (σ.bilinFormAt x) a a = 0 := SmoothForm.isAlt_bilinFormAt σ x a
  have hb : (σ.bilinFormAt x) b b = 0 := SmoothForm.isAlt_bilinFormAt σ x b
  simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero] at h0
  linarith

/-- When $\sigma$ is $J$-invariant (in particular when $\sigma$ is compatible with $J$),
`tameMetricAt σ J x v w = σ_x(v, J_x w)`. -/
theorem tameMetricAt_eq_eval₂_of_invariant {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hinv : σ.Invariant J) (x : M)
    (v w : TangentSpace I x) :
    tameMetricAt σ J x v w = SmoothBundleForm.eval₂ σ x v (J x w) := by
  have halt : SmoothBundleForm.eval₂ σ x w (J x v) = -SmoothBundleForm.eval₂ σ x (J x v) w :=
    eval₂_swap_neg σ x w (J x v)
  have hJ : SmoothBundleForm.eval₂ σ x (J x v) w = -SmoothBundleForm.eval₂ σ x v (J x w) := by
    have h1 := SmoothTwoForm.invariant_iff.mp hinv x v (J x w)
    have h2 : SmoothBundleForm.eval₂ σ x (J x v) (J x (J x w)) =
        -SmoothBundleForm.eval₂ σ x (J x v) w := by
      rw [J.apply_apply, ← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply, map_neg]
    linarith
  rw [tameMetricAt_apply, halt, hJ]
  ring

/-- For a compatible pair $(\sigma, J)$, $g_{\sigma, J, x}(v, w) = \sigma_x(v, J_x w)$. -/
theorem tameMetricAt_eq_eval₂_of_compatible {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hc : σ.Compatible J) (x : M)
    (v w : TangentSpace I x) :
    tameMetricAt σ J x v w = SmoothBundleForm.eval₂ σ x v (J x w) :=
  tameMetricAt_eq_eval₂_of_invariant hc.invariant x v w

/-- For a compatible pair $(\sigma, J)$, the metric `tameMetricAt` is $J$-invariant:
$g_{\sigma, J, x}(J_x v, J_x w) = g_{\sigma, J, x}(v, w)$. -/
theorem tameMetricAt_apply_apply_of_compatible {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hc : σ.Compatible J) (x : M)
    (v w : TangentSpace I x) :
    tameMetricAt σ J x (J x v) (J x w) = tameMetricAt σ J x v w := by
  rw [tameMetricAt_eq_eval₂_of_compatible hc, tameMetricAt_eq_eval₂_of_compatible hc]
  exact SmoothTwoForm.invariant_iff.mp hc.invariant x v (J x w)

/-- For a compatible pair $(\sigma, J)$, $\sigma_x(v, w) = g_{\sigma, J, x}(J_x v, w)$. -/
theorem eval₂_eq_tameMetricAt_left_of_compatible {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hc : σ.Compatible J) (x : M)
    (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x v w = tameMetricAt σ J x (J x v) w := by
  rw [tameMetricAt_eq_eval₂_of_compatible hc]
  exact (SmoothTwoForm.invariant_iff.mp hc.invariant x v w).symm

/-- Linear Cayley path interpolating smoothly between any two $\sigma_0$-compatible linear almost
complex structures $J_0, J_1$ on a finite-dimensional normed symplectic space $(E, \sigma_0)$. -/
def compatibleCayleyPathAt [FiniteDimensional ℝ E] {σ₀ : SymplecticForm E}
    {J₀ J₁ : AlmostComplexStructure E} (h₀ : σ₀.Compatible J₀) (h₁ : σ₀.Compatible J₁) (t : ℝ) :
    AlmostComplexStructure E :=
  h₀.cayleyPath h₁ t

/-- Every point along `compatibleCayleyPathAt` is compatible with $\sigma_0$, connecting
$J_0$ at $t = 0$ to $J_1$ at $t = 1$. -/
theorem compatibleAt_compatibleCayleyPathAt [FiniteDimensional ℝ E] {σ₀ : SymplecticForm E}
    {J₀ J₁ : AlmostComplexStructure E} (h₀ : σ₀.Compatible J₀) (h₁ : σ₀.Compatible J₁) :
    (∀ t : ℝ, σ₀.Compatible (compatibleCayleyPathAt h₀ h₁ t)) ∧
    compatibleCayleyPathAt h₀ h₁ 0 = J₀ ∧
    compatibleCayleyPathAt h₀ h₁ 1 = J₁ :=
  ⟨fun t ↦ h₀.compatible_cayleyPath h₁ t,
   h₀.cayleyPath_of_nonpos h₁ le_rfl,
   h₀.cayleyPath_of_one_le h₁ le_rfl⟩

end CompatibleTame

/-! ### 2. Nonlinear Cauchy–Riemann $(0,1)$-Operator and Symplectic Energy Identity -/

section NonlinearCauchyRiemann

variable {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The complex-linear $(1,0)$-part
$\partial_{j, J} u(c) = \frac{1}{2}\bigl(du_c - J_{u(c)} \circ du_c \circ j_c\bigr)$
of the manifold differential of $u \colon C \to M$ at $c \in C$. -/
def nonlinearHolomorphicAt (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) :
    TangentSpace IC c →L[ℝ] TangentSpace IM (u c) :=
  (2⁻¹ : ℝ) • (mfderiv IC IM u c -
    (J.toEndomorphism (u c)).comp ((mfderiv IC IM u c).comp (j.toEndomorphism c)))

/-- The nonlinear Cauchy–Riemann $(0,1)$-operator
$\bar\partial_{j, J} u(c) = \frac{1}{2}\bigl(du_c + J_{u(c)} \circ du_c \circ j_c\bigr)$
of a map $u \colon C \to M$ between almost complex manifolds at $c \in C$. -/
def nonlinearDbarAt (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) :
    TangentSpace IC c →L[ℝ] TangentSpace IM (u c) :=
  (2⁻¹ : ℝ) • (mfderiv IC IM u c +
    (J.toEndomorphism (u c)).comp ((mfderiv IC IM u c).comp (j.toEndomorphism c)))

/-- Definitional expansion of `PaperLib.Symplectic.nonlinearHolomorphicAt`. -/
theorem nonlinearHolomorphicAt_def (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) :
    nonlinearHolomorphicAt j J u c =
      (2⁻¹ : ℝ) • (mfderiv IC IM u c -
        (J.toEndomorphism (u c)).comp ((mfderiv IC IM u c).comp (j.toEndomorphism c))) := by rfl

/-- Definitional expansion of `PaperLib.Symplectic.nonlinearDbarAt`. -/
theorem nonlinearDbarAt_def (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) :
    nonlinearDbarAt j J u c =
      (2⁻¹ : ℝ) • (mfderiv IC IM u c +
        (J.toEndomorphism (u c)).comp ((mfderiv IC IM u c).comp (j.toEndomorphism c))) := by rfl

@[simp]
theorem nonlinearHolomorphicAt_apply (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) (v : TangentSpace IC c) :
    nonlinearHolomorphicAt j J u c v =
      (2⁻¹ : ℝ) • (mfderiv IC IM u c v - J (u c) (mfderiv IC IM u c (j c v))) := by rfl

@[simp]
theorem nonlinearDbarAt_apply (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) (v : TangentSpace IC c) :
    nonlinearDbarAt j J u c v =
      (2⁻¹ : ℝ) • (mfderiv IC IM u c v + J (u c) (mfderiv IC IM u c (j c v))) := by rfl

/-- Decomposition of the tangent differential into $(1,0)$ and $(0,1)$ parts:
$\partial_{j, J} u(c) + \bar\partial_{j, J} u(c) = du_c$. -/
@[simp]
theorem nonlinearHolomorphicAt_add_nonlinearDbarAt (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) :
    nonlinearHolomorphicAt j J u c + nonlinearDbarAt j J u c = mfderiv IC IM u c := by
  ext v
  simp only [add_apply, nonlinearHolomorphicAt_apply, nonlinearDbarAt_apply,
    ← smul_add, sub_add_add_cancel, ← two_smul ℝ (mfderiv IC IM u c v), smul_smul]
  norm_num

/-- Complex-linearity of $\partial_{j, J} u(c)$:
$\partial_{j, J} u(c)(j_c v) = J_{u(c)}(\partial_{j, J} u(c)(v))$. -/
theorem nonlinearHolomorphicAt_apply_j (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) (v : TangentSpace IC c) :
    nonlinearHolomorphicAt j J u c (j c v) = J (u c) (nonlinearHolomorphicAt j J u c v) := by
  have hJsub : ∀ a b : TangentSpace IM (u c), J (u c) (a - b) = J (u c) a - J (u c) b :=
    fun a b ↦ (J.toEndomorphism (u c)).map_sub a b
  have hJsmul : ∀ (r : ℝ) (a : TangentSpace IM (u c)), J (u c) (r • a) = r • J (u c) a :=
    fun r a ↦ (J.toEndomorphism (u c)).map_smul r a
  have hJneg : ∀ a : TangentSpace IM (u c), J (u c) (-a) = -J (u c) a :=
    fun a ↦ (J.toEndomorphism (u c)).map_neg a
  rw [nonlinearHolomorphicAt_apply, nonlinearHolomorphicAt_apply, j.apply_apply,
    ContinuousLinearMap.map_neg, hJneg, hJsmul, hJsub, J.apply_apply, sub_neg_eq_add,
    sub_neg_eq_add, add_comm]

/-- Complex-antilinearity of $\bar\partial_{j, J} u(c)$:
$\bar\partial_{j, J} u(c)(j_c v) = -J_{u(c)}(\bar\partial_{j, J} u(c)(v))$. -/
theorem nonlinearDbarAt_apply_j (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) (v : TangentSpace IC c) :
    nonlinearDbarAt j J u c (j c v) = -J (u c) (nonlinearDbarAt j J u c v) := by
  have hJadd : ∀ a b : TangentSpace IM (u c), J (u c) (a + b) = J (u c) a + J (u c) b :=
    fun a b ↦ (J.toEndomorphism (u c)).map_add a b
  have hJsmul : ∀ (r : ℝ) (a : TangentSpace IM (u c)), J (u c) (r • a) = r • J (u c) a :=
    fun r a ↦ (J.toEndomorphism (u c)).map_smul r a
  have hJneg : ∀ a : TangentSpace IM (u c), J (u c) (-a) = -J (u c) a :=
    fun a ↦ (J.toEndomorphism (u c)).map_neg a
  rw [nonlinearDbarAt_apply, nonlinearDbarAt_apply, j.apply_apply,
    ContinuousLinearMap.map_neg, hJneg, hJsmul, hJadd, J.apply_apply, ← smul_neg]
  congr 1
  abel

/-- Every constant map has vanishing nonlinear Cauchy–Riemann operator everywhere. -/
@[simp]
theorem nonlinearDbarAt_const (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (x₀ : M) (c : C) :
    nonlinearDbarAt j J (fun _ : C ↦ x₀) c = 0 := by
  ext v
  have hJ0 : J x₀ 0 = 0 := (J.toEndomorphism x₀).map_zero
  simp [nonlinearDbarAt_apply, mfderiv_const, hJ0]

/-- On the identity map of $(C, j)$, $\bar\partial_{j, j}(\mathrm{id}_C) = 0$. -/
@[simp]
theorem nonlinearDbarAt_id (j : SmoothAlmostComplexStructure IC C) (c : C) :
    nonlinearDbarAt j j (id : C → C) c = 0 := by
  ext v
  simp [nonlinearDbarAt_apply, mfderiv_id, j.apply_apply]

/-- Vanishing of $\bar\partial_{j, J} u(c)$ is equivalent to $(j_c, J_{u(c)})$-linearity of
`mfderiv IC IM u c`. -/
theorem nonlinearDbarAt_eq_zero_iff (j : SmoothAlmostComplexStructure IC C)
    (J : SmoothAlmostComplexStructure IM M) (u : C → M) (c : C) :
    nonlinearDbarAt j J u c = 0 ↔
      ∀ v : TangentSpace IC c, mfderiv IC IM u c (j c v) = J (u c) (mfderiv IC IM u c v) := by
  constructor
  · intro h0 v
    have hv : nonlinearDbarAt j J u c v = 0 := by rw [h0]; rfl
    rw [nonlinearDbarAt_apply, smul_eq_zero] at hv
    have hsum : mfderiv IC IM u c v + J (u c) (mfderiv IC IM u c (j c v)) = 0 :=
      hv.resolve_left (by norm_num)
    have hJeq : J (u c) (mfderiv IC IM u c (j c v)) = -mfderiv IC IM u c v :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
    have hJ2 := congrArg (J (u c)) hJeq
    have hJneg : J (u c) (-mfderiv IC IM u c v) = -J (u c) (mfderiv IC IM u c v) :=
      (J.toEndomorphism (u c)).map_neg _
    rw [J.apply_apply, hJneg] at hJ2
    exact neg_inj.mp hJ2
  · intro hcomm
    ext v
    rw [nonlinearDbarAt_apply, hcomm v, J.apply_apply, add_neg_cancel, smul_zero]
    rfl

/-- Pointwise characterization of pseudoholomorphicity: `IsPseudoholomorphicAt j J u c` holds if
and only if $u$ is differentiable at $c$ and $\bar\partial_{j, J} u(c) = 0$. -/
theorem isPseudoholomorphicAt_iff_nonlinearDbarAt_eq_zero
    (j : SmoothAlmostComplexStructure IC C) (J : SmoothAlmostComplexStructure IM M)
    (u : C → M) (c : C) :
    IsPseudoholomorphicAt j J u c ↔
      MDifferentiableAt IC IM u c ∧ nonlinearDbarAt j J u c = 0 := by
  rw [isPseudoholomorphicAt_iff_mfderiv, nonlinearDbarAt_eq_zero_iff]

/-- Global characterization of pseudoholomorphicity for differentiable maps:
$\bar\partial_{j, J} u = 0$ everywhere on $C$ if and only if $u$ is $(j, J)$-holomorphic. -/
theorem isPseudoholomorphic_iff_forall_nonlinearDbarAt_eq_zero
    {j : SmoothAlmostComplexStructure IC C} {J : SmoothAlmostComplexStructure IM M}
    {u : C → M} (hu : MDifferentiable IC IM u) :
    IsPseudoholomorphic j J u ↔ ∀ c : C, nonlinearDbarAt j J u c = 0 := by
  rw [isPseudoholomorphic_iff]
  refine ⟨fun h c ↦ ((isPseudoholomorphicAt_iff_nonlinearDbarAt_eq_zero j J u c).mp (h c)).2,
    fun h c ↦ (isPseudoholomorphicAt_iff_nonlinearDbarAt_eq_zero j J u c).mpr ⟨hu c, h c⟩⟩

/-- Precomposition chain rule for $\bar\partial$: precomposing a differentiable map $u$ with a
pseudoholomorphic map $\varphi \colon C' \to C$ pulls back $\bar\partial_{j, J} u$ along
$d\varphi$. -/
theorem nonlinearDbarAt_comp_of_isPseudoholomorphicAt_right
    {EC' HC' C' : Type*} [NormedAddCommGroup EC'] [NormedSpace ℝ EC']
    [TopologicalSpace HC'] {IC' : ModelWithCorners ℝ EC' HC'}
    [TopologicalSpace C'] [ChartedSpace HC' C'] [IsManifold IC' ∞ C']
    {j' : SmoothAlmostComplexStructure IC' C'} {j : SmoothAlmostComplexStructure IC C}
    (J : SmoothAlmostComplexStructure IM M) {u : C → M} {φ : C' → C} {c' : C'}
    (hu : MDifferentiableAt IC IM u (φ c')) (hφ : IsPseudoholomorphicAt j' j φ c') :
    nonlinearDbarAt j' J (u ∘ φ) c' =
      (nonlinearDbarAt j J u (φ c')).comp (mfderiv IC' IC φ c') := by
  ext v
  simp only [nonlinearDbarAt_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    mfderiv_comp c' hu hφ.mdifferentiableAt, hφ.mfderiv_apply_commute]

/-- Postcomposition chain rule for $\bar\partial$: postcomposing a differentiable map $u$ with a
pseudoholomorphic map $\psi \colon M \to M'$ pushes $\bar\partial_{j, J} u$ forward along
$d\psi$. -/
theorem nonlinearDbarAt_comp_of_isPseudoholomorphicAt_left
    {EM' HM' M' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM']
    [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'}
    [TopologicalSpace M'] [ChartedSpace HM' M'] [IsManifold IM' ∞ M']
    (j : SmoothAlmostComplexStructure IC C) {J : SmoothAlmostComplexStructure IM M}
    {J' : SmoothAlmostComplexStructure IM' M'} {ψ : M → M'} {u : C → M} {c : C}
    (hψ : IsPseudoholomorphicAt J J' ψ (u c)) (hu : MDifferentiableAt IC IM u c) :
    nonlinearDbarAt j J' (ψ ∘ u) c =
      (mfderiv IM IM' ψ (u c)).comp (nonlinearDbarAt j J u c) := by
  ext v
  simp only [nonlinearDbarAt_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    mfderiv_comp c hψ.mdifferentiableAt hu, map_smul, map_add, hψ.mfderiv_apply_commute]

/-- **Gromov's pointwise symplectic energy identity**: for any compatible pair $(\sigma, J)$ on
$M$, any smooth almost complex structure $j$ on $C$, any map $u \colon C \to M$, and any tangent
vector $e \in T_c C$,
\[
  \|du_c(e)\|_{g_{\sigma, J}}^2 + \|du_c(j_c e)\|_{g_{\sigma, J}}^2
  = 2\,\sigma_{u(c)}\bigl(du_c(e), du_c(j_c e)\bigr)
    + 4\,\|\bar\partial_{j, J} u(c)(e)\|_{g_{\sigma, J}}^2.
\] -/
theorem dirichletFrameEnergy_eq_two_mul_eval₂_add_four_mul_dbar
    {σ : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M} (hc : σ.Compatible J)
    (j : SmoothAlmostComplexStructure IC C) (u : C → M) (c : C) (e : TangentSpace IC c) :
    tameMetricAt σ J (u c) (mfderiv IC IM u c e) (mfderiv IC IM u c e) +
      tameMetricAt σ J (u c) (mfderiv IC IM u c (j c e)) (mfderiv IC IM u c (j c e)) =
      2 * SmoothBundleForm.eval₂ σ (u c) (mfderiv IC IM u c e) (mfderiv IC IM u c (j c e)) +
        4 * tameMetricAt σ J (u c) (nonlinearDbarAt j J u c e) (nonlinearDbarAt j J u c e) := by
  set g := tameMetricAt σ J (u c)
  set v₁ := mfderiv IC IM u c e
  set v₂ := mfderiv IC IM u c (j c e)
  have h2dbar : (2 : ℝ) • nonlinearDbarAt j J u c e = v₁ + J (u c) v₂ := by
    rw [nonlinearDbarAt_apply, smul_smul]
    norm_num
    rfl
  have h4 : 4 * g (nonlinearDbarAt j J u c e) (nonlinearDbarAt j J u c e) =
      g (v₁ + J (u c) v₂) (v₁ + J (u c) v₂) := by
    rw [← h2dbar]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hexp : g (v₁ + J (u c) v₂) (v₁ + J (u c) v₂) =
      g v₁ v₁ + g v₁ (J (u c) v₂) + g (J (u c) v₂) v₁ + g (J (u c) v₂) (J (u c) v₂) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  have hsymm : g (J (u c) v₂) v₁ = g v₁ (J (u c) v₂) :=
    tameMetricAt_comm σ J (u c) (J (u c) v₂) v₁
  have hJinv : g (J (u c) v₂) (J (u c) v₂) = g v₂ v₂ :=
    tameMetricAt_apply_apply_of_compatible hc (u c) v₂ v₂
  have hcross : g v₁ (J (u c) v₂) = -SmoothBundleForm.eval₂ σ (u c) v₁ v₂ := by
    rw [tameMetricAt_eq_eval₂_of_compatible hc, J.apply_apply,
      ← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply, map_neg]
  rw [h4, hexp, hsymm, hJinv, hcross]
  ring

/-- For a compatible pair $(\sigma, J)$, the symplectic pullback pairing on $(e, j_c e)$ is bounded
above by half the Dirichlet frame energy:
$2\,\sigma(du(e), du(j e)) \le \|du(e)\|_{g_{\sigma,J}}^2 + \|du(j e)\|_{g_{\sigma,J}}^2$. -/
theorem two_mul_eval₂_le_dirichletFrameEnergy_of_compatible
    {σ : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M} (hc : σ.Compatible J)
    (j : SmoothAlmostComplexStructure IC C) (u : C → M) (c : C) (e : TangentSpace IC c) :
    2 * SmoothBundleForm.eval₂ σ (u c) (mfderiv IC IM u c e) (mfderiv IC IM u c (j c e)) ≤
      tameMetricAt σ J (u c) (mfderiv IC IM u c e) (mfderiv IC IM u c e) +
        tameMetricAt σ J (u c) (mfderiv IC IM u c (j c e)) (mfderiv IC IM u c (j c e)) := by
  rw [dirichletFrameEnergy_eq_two_mul_eval₂_add_four_mul_dbar hc j u c e]
  have hnn := tameMetricAt_self_nonneg_of_tames hc.tames (u c) (nonlinearDbarAt j J u c e)
  linarith

/-- Equality in Gromov's frame energy bound holds at $e \in T_c C$ if and only if
$\bar\partial_{j, J} u(c)(e) = 0$. -/
theorem dirichletFrameEnergy_eq_two_mul_eval₂_iff_nonlinearDbarAt_apply_eq_zero
    {σ : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M} (hc : σ.Compatible J)
    (j : SmoothAlmostComplexStructure IC C) (u : C → M) (c : C) (e : TangentSpace IC c) :
    tameMetricAt σ J (u c) (mfderiv IC IM u c e) (mfderiv IC IM u c e) +
        tameMetricAt σ J (u c) (mfderiv IC IM u c (j c e)) (mfderiv IC IM u c (j c e)) =
      2 * SmoothBundleForm.eval₂ σ (u c) (mfderiv IC IM u c e) (mfderiv IC IM u c (j c e)) ↔
      nonlinearDbarAt j J u c e = 0 := by
  rw [dirichletFrameEnergy_eq_two_mul_eval₂_add_four_mul_dbar hc j u c e]
  constructor
  · intro h
    have h0 : tameMetricAt σ J (u c) (nonlinearDbarAt j J u c e) (nonlinearDbarAt j J u c e) = 0 :=
      by linarith
    exact (tameMetricAt_self_eq_zero_iff_of_tames hc.tames (u c) _).mp h0
  · intro h0
    rw [h0]
    simp

end NonlinearCauchyRiemann

/-! ### 3. Linearized Real Cauchy–Riemann Riemann–Roch Index and Nodal Gluing -/

section RiemannRochIndex

/-- The real Riemann–Roch Fredholm index
$\mathrm{ind}_{\mathbb{R}}(D) = n(2 - 2g) + 2 c_1$
of a real Cauchy–Riemann operator on a complex rank-$n$ vector bundle of first Chern number $c_1$
over a closed Riemann surface of genus $g$. -/
def realCRIndexClosed (n g : ℕ) (chern : ℤ) : ℤ :=
  (n : ℤ) * (2 - 2 * (g : ℤ)) + 2 * chern

/-- Definitional expansion of `PaperLib.Symplectic.realCRIndexClosed`. -/
theorem realCRIndexClosed_def (n g : ℕ) (chern : ℤ) :
    realCRIndexClosed n g chern = (n : ℤ) * (2 - 2 * (g : ℤ)) + 2 * chern := by rfl

/-- The bordered real Riemann–Roch Fredholm index
$\mathrm{ind}_{\mathbb{R}}(D) = n(2 - 2g - h) + \mu$
of a real Cauchy–Riemann operator on a complex rank-$n$ bundle with totally real boundary subbundle
of Maslov index $\mu$ over a compact Riemann surface of genus $g$ with $h$ boundary circles. -/
def realCRIndexBordered (n g h : ℕ) (maslov : ℤ) : ℤ :=
  (n : ℤ) * (2 - 2 * (g : ℤ) - (h : ℤ)) + maslov

/-- Definitional expansion of `PaperLib.Symplectic.realCRIndexBordered`. -/
theorem realCRIndexBordered_def (n g h : ℕ) (maslov : ℤ) :
    realCRIndexBordered n g h maslov = (n : ℤ) * (2 - 2 * (g : ℤ) - (h : ℤ)) + maslov := by rfl

/-- When $h = 0$ and the Maslov index equals $2 c_1$, the bordered Riemann–Roch formula specializes
to the closed Riemann–Roch formula. -/
@[simp]
theorem realCRIndexBordered_zero_boundary (n g : ℕ) (chern : ℤ) :
    realCRIndexBordered n g 0 (2 * chern) = realCRIndexClosed n g chern := by
  simp [realCRIndexBordered_def, realCRIndexClosed_def]

/-- On the Riemann sphere ($g = 0$), $\mathrm{ind}_{\mathbb{R}}(D) = 2n + 2 c_1$. -/
@[simp]
theorem realCRIndexClosed_sphere (n : ℕ) (chern : ℤ) :
    realCRIndexClosed n 0 chern = 2 * (n : ℤ) + 2 * chern := by
  simp only [realCRIndexClosed_def]
  ring

/-- On an elliptic curve ($g = 1$), $\mathrm{ind}_{\mathbb{R}}(D) = 2 c_1$ is independent of the
complex rank $n$. -/
@[simp]
theorem realCRIndexClosed_torus (n : ℕ) (chern : ℤ) :
    realCRIndexClosed n 1 chern = 2 * chern := by
  simp only [realCRIndexClosed_def]
  ring

/-- On the closed unit disk ($g = 0$, $h = 1$), $\mathrm{ind}_{\mathbb{R}}(D) = n + \mu$. -/
@[simp]
theorem realCRIndexBordered_disk (n : ℕ) (maslov : ℤ) :
    realCRIndexBordered n 0 1 maslov = (n : ℤ) + maslov := by
  simp only [realCRIndexBordered_def]
  ring

/-- On an annulus / Floer cylinder ($g = 0$, $h = 2$), $\mathrm{ind}_{\mathbb{R}}(D) = \mu$. -/
@[simp]
theorem realCRIndexBordered_annulus (n : ℕ) (maslov : ℤ) :
    realCRIndexBordered n 0 2 maslov = maslov := by
  simp only [realCRIndexBordered_def]
  ring

/-- Every closed-surface real Cauchy–Riemann index is an even integer. -/
theorem even_realCRIndexClosed (n g : ℕ) (chern : ℤ) :
    Even (realCRIndexClosed n g chern) :=
  ⟨(n : ℤ) * (1 - (g : ℤ)) + chern, by simp only [realCRIndexClosed_def]; ring⟩

/-- Compatibility with `PaperLib.AlgebraicGeometry.expectedVirtualDim`: adding the real
Teichmüller/marked dimension $6g - 6 + 2m$ to `realCRIndexClosed` gives twice the complex expected
virtual dimension of genus-$g$, $m$-pointed stable maps. -/
theorem realCRIndexClosed_add_autDim_eq_two_mul_expectedVirtualDim
    (n g : ℕ) (m chern : ℤ) :
    realCRIndexClosed n g chern + (6 * (g : ℤ) - 6 + 2 * m) =
      2 * PaperLib.AlgebraicGeometry.expectedVirtualDim (n : ℤ) (g : ℤ) m chern := by
  rw [realCRIndexClosed_def, PaperLib.AlgebraicGeometry.expectedVirtualDim_def]
  ring

/-- Real Cauchy–Riemann index attached to a degree-decorated dual graph `D : G.DegreeDecoration` in
a target of complex dimension $n$ and Chern slope $r$. -/
def graphRealCRIndex {ι : Type*} {G : DualGraph ι}
    (D : G.DegreeDecoration) (n : ℕ) (r : ℤ) : ℤ :=
  realCRIndexClosed n G.arithmeticGenus (r * D.totalDegree)

/-- Definitional expansion of `PaperLib.Symplectic.graphRealCRIndex`. -/
theorem graphRealCRIndex_def {ι : Type*} {G : DualGraph ι}
    (D : G.DegreeDecoration) (n : ℕ) (r : ℤ) :
    graphRealCRIndex D n r = realCRIndexClosed n G.arithmeticGenus (r * D.totalDegree) := by rfl

/-- Comparison between `graphRealCRIndex` and `PaperLib.DualGraph.DegreeDecoration.virtualDim`. -/
theorem graphRealCRIndex_add_autDim_eq_two_mul_virtualDim
    {ι : Type*} [Fintype ι] {G : DualGraph ι} (D : G.DegreeDecoration) (n : ℕ) (r : ℤ) :
    graphRealCRIndex D n r + (6 * (G.arithmeticGenus : ℤ) - 6 + 2 * (Fintype.card ι : ℤ)) =
      2 * PaperLib.DualGraph.DegreeDecoration.virtualDim D (n : ℤ) r := by
  rw [graphRealCRIndex_def, PaperLib.DualGraph.DegreeDecoration.virtualDim_eq_expectedVirtualDim]
  exact realCRIndexClosed_add_autDim_eq_two_mul_expectedVirtualDim n G.arithmeticGenus
    (Fintype.card ι : ℤ) (r * D.totalDegree)

/-- Nodal clutching additivity of the real Cauchy–Riemann index across a separating node:
gluing two marked components subtracts the real evaluation diagonal codimension $2n$. -/
theorem graphRealCRIndex_clutch {ι κ : Type*} [Finite ι] [Finite κ]
    {G₁ : DualGraph (Option ι)} {G₂ : DualGraph (Option κ)}
    (D₁ : G₁.DegreeDecoration) (D₂ : G₂.DegreeDecoration) (n : ℕ) (r : ℤ) :
    graphRealCRIndex (D₁.clutch D₂) n r + 2 * (n : ℤ) =
      graphRealCRIndex D₁ n r + graphRealCRIndex D₂ n r := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hv := PaperLib.DualGraph.DegreeDecoration.virtualDim_clutch_add D₁ D₂ (n : ℤ) r
  have h1 := graphRealCRIndex_add_autDim_eq_two_mul_virtualDim D₁ n r
  have h2 := graphRealCRIndex_add_autDim_eq_two_mul_virtualDim D₂ n r
  have hc := graphRealCRIndex_add_autDim_eq_two_mul_virtualDim (D₁.clutch D₂) n r
  have hcard1 : (Fintype.card (Option ι) : ℤ) = (Fintype.card ι : ℤ) + 1 := by simp
  have hcard2 : (Fintype.card (Option κ) : ℤ) = (Fintype.card κ : ℤ) + 1 := by simp
  have hcardc : (Fintype.card (ι ⊕ κ) : ℤ) = (Fintype.card ι : ℤ) + (Fintype.card κ : ℤ) := by
    simp [Fintype.card_sum]
  have hgen : ((G₁.clutch G₂).arithmeticGenus : ℤ) =
      (G₁.arithmeticGenus : ℤ) + (G₂.arithmeticGenus : ℤ) := by
    have hv' := PaperLib.DualGraph.DegreeDecoration.virtualDim_clutch_add D₁ D₂ 0 0
    simp only [PaperLib.DualGraph.DegreeDecoration.virtualDim_zero_target, hcard1, hcard2,
      hcardc] at hv'
    linarith
  linarith

/-- Non-separating nodal self-clutching law for the real Cauchy–Riemann index: gluing a pair of
markings on a single dual graph increases arithmetic genus by $1$ and decreases the real CR index
by $2n$. -/
theorem graphRealCRIndex_selfClutch {ι : Type*} [Finite ι]
    {G : DualGraph (ι ⊕ Fin 2)} (D : G.DegreeDecoration) (n : ℕ) (r : ℤ) :
    graphRealCRIndex D.selfClutch n r + 2 * (n : ℤ) = graphRealCRIndex D n r := by
  cases nonempty_fintype ι
  have hv := PaperLib.DualGraph.DegreeDecoration.virtualDim_selfClutch_add D (n : ℤ) r
  have h1 := graphRealCRIndex_add_autDim_eq_two_mul_virtualDim D n r
  have hc := graphRealCRIndex_add_autDim_eq_two_mul_virtualDim D.selfClutch n r
  have hcard : (Fintype.card (ι ⊕ Fin 2) : ℤ) = (Fintype.card ι : ℤ) + 2 := by
    simp [Fintype.card_sum]
  have hgen : (G.selfClutch.arithmeticGenus : ℤ) = (G.arithmeticGenus : ℤ) + 1 := by
    have hv' := PaperLib.DualGraph.DegreeDecoration.virtualDim_selfClutch_add D 0 0
    simp only [PaperLib.DualGraph.DegreeDecoration.virtualDim_zero_target, hcard] at hv'
    linarith
  linarith

end RiemannRochIndex

/-! ### 4. Bubbling Energy Quantization, Gromov Compactness, and Concrete Witnesses -/

section GromovBubbling

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Packaged Gromov bubbling limit for a sequence $u_k \colon C \to M$ of smooth
$(j, J)$-holomorphic curves of symplectic area at most $E_{\mathrm{bound}}$ with respect to an
energy quantum $\hbar > 0$. -/
structure GromovBubbleLimit
    {EC HC C EM HM M : Type*}
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (j : SmoothAlmostComplexStructure IC C) (o : Manifold.Orientation IC C (Fin 2))
    (σ : SmoothTwoForm IM M) (J : SmoothAlmostComplexStructure IM M)
    (ħ E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff IC IM ∞ (u k)) where
  /-- Strictly increasing subsequence index map. -/
  subseq : ℕ → ℕ
  /-- Finite bubbling locus $Z \subseteq C$. -/
  bubbles : Finset C
  /-- Smooth limiting map $u_\infty \colon C \to M$. -/
  limit : C → M
  /-- Smoothness of `limit`. -/
  contMDiff_limit : ContMDiff IC IM ∞ limit
  /-- Strict monotonicity of `subseq`. -/
  strictMono_subseq : StrictMono subseq
  /-- Pseudoholomorphicity of `limit`. -/
  isPseudoholomorphic_limit : IsPseudoholomorphic j J limit
  /-- Existence of a nonconstant pseudoholomorphic bubble two-sphere of area $\ge \hbar$ passing
  through `limit z` at every bubble point $z \in Z$. -/
  bubble_spheres : ∀ z ∈ bubbles, ∃ (v_z : S² → M) (hv_z : ContMDiff (𝓡 2) IM ∞ v_z),
    IsPseudoholomorphic sphereAlmostComplexStructure J v_z ∧
    (¬ ∀ x y, v_z x = v_z y) ∧
    ħ ≤ σ.symplecticArea sphereTwoOrientation v_z hv_z ∧
    limit z ∈ Set.range v_z
  /-- Quantized cardinality bound $|Z| \cdot \hbar \le E_{\mathrm{bound}}$. -/
  card_bubbles_mul_quantum_le : (bubbles.card : ℝ) * ħ ≤ E_bound
  /-- Total energy conservation
  $\int_C u_\infty^* \sigma + |Z| \cdot \hbar \le E_{\mathrm{bound}}$. -/
  area_add_bubbles_le :
    σ.symplecticArea o limit contMDiff_limit + (bubbles.card : ℝ) * ħ ≤ E_bound
  /-- Compact-open convergence of $u_{\varphi(k)}$ to $u_\infty$ on $C \setminus Z$. -/
  tendsto_away_from_bubbles :
    Filter.Tendsto
      (fun k ↦ (⟨fun p : ↑(Set.univ \ (bubbles : Set C)) ↦ u (subseq k) p.1,
        (hu (subseq k)).continuous.comp continuous_subtype_val⟩ :
          C(↑(Set.univ \ (bubbles : Set C)), M)))
      Filter.atTop
      (nhds ⟨fun p : ↑(Set.univ \ (bubbles : Set C)) ↦ limit p.1,
        contMDiff_limit.continuous.comp continuous_subtype_val⟩)

/-- **Gromov's bubbling compactness theorem in `GromovBubbleLimit` form**: every closed symplectic
manifold $(M, \sigma)$ with a tamed almost complex structure $J$ possesses an energy quantum
$\hbar > 0$ bounding the symplectic area of every nonconstant $J$-holomorphic two-sphere from
below and extracting a `GromovBubbleLimit` from every uniformly energy-bounded sequence of smooth
$(j, J)$-holomorphic curves. -/
theorem exists_quantum_and_gromovBubbleLimit.{uEM, uHM, uM, uEC, uHC, uC}
    {EM : Type uEM} {HM : Type uHM} {M : Type uM}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm IM M) (hσ : σ.IsSymplectic) (J : TameAlmostComplex σ) :
    ∃ ħ : ℝ, 0 < ħ ∧
      (∀ (v : S² → M) (hv : ContMDiff (𝓡 2) IM ∞ v),
        IsPseudoholomorphic sphereAlmostComplexStructure J.struct v →
        (¬ ∀ x y, v x = v y) →
        ħ ≤ σ.symplecticArea sphereTwoOrientation v hv) ∧
      (∀ {EC : Type uEC} {HC : Type uHC} {C : Type uC}
        [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
        [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
        [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
        [BoundarylessManifold IC C] [CompactSpace C] [T2Space C]
        (j : SmoothAlmostComplexStructure IC C) (o : Manifold.Orientation IC C (Fin 2)),
        (∀ c (b : Basis (Fin 2) ℝ (TangentSpace IC c)),
          b 1 = j c (b 0) → b.orientation = o.orientationAt c) →
        ∀ (E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff IC IM ∞ (u k)),
        (∀ k, IsPseudoholomorphic j J.struct (u k)) →
        (∀ k, σ.symplecticArea o (u k) (hu k) ≤ E_bound) →
        Nonempty (GromovBubbleLimit j o σ J.struct ħ E_bound u hu)) := by
  obtain ⟨ħ, hħ, hquant, hcomp⟩ :=
    gromov_pseudoholomorphic_compactness.{uEM, uHM, uM, uEC, uHC, uC} σ hσ J.struct J.tames
  refine ⟨ħ, hħ, hquant, fun j o ho E_bound u hu hhol hE ↦ ?_⟩
  obtain ⟨φ, Z, u_inf, hu_inf, hmono, hhol_inf, hbub, hcard, harea, htend⟩ :=
    hcomp j o ho E_bound u hu hhol hE
  exact ⟨⟨φ, Z, u_inf, hu_inf, hmono, hhol_inf, hbub, hcard, harea, htend⟩⟩

/-- When the energy bound lies strictly below the bubbling quantum $\hbar > 0$, the bubbling locus
of any `GromovBubbleLimit` is empty. -/
theorem GromovBubbleLimit.bubbles_eq_empty_of_lt_quantum
    {EC HC C EM HM M : Type*}
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {j : SmoothAlmostComplexStructure IC C} {o : Manifold.Orientation IC C (Fin 2)}
    {σ : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M}
    {ħ E_bound : ℝ} {u : ℕ → C → M} {hu : ∀ k, ContMDiff IC IM ∞ (u k)}
    (L : GromovBubbleLimit j o σ J ħ E_bound u hu) (hħ : 0 < ħ) (hlt : E_bound < ħ) :
    L.bubbles = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : (1 : ℝ) ≤ (L.bubbles.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨z, hz⟩
  have hle : ħ ≤ (L.bubbles.card : ℝ) * ħ := by nlinarith
  linarith [L.card_bubbles_mul_quantum_le]

/-- On a symplectically aspherical target $(M, \sigma)$ with $\sigma$ taming $J$, the bubbling
locus of every `GromovBubbleLimit` is empty regardless of the energy bound. -/
theorem GromovBubbleLimit.bubbles_eq_empty_of_isSymplecticallyAspherical
    {EC HC C EM HM M : Type*}
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {j : SmoothAlmostComplexStructure IC C} {o : Manifold.Orientation IC C (Fin 2)}
    {σ : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M}
    {ħ E_bound : ℝ} {u : ℕ → C → M} {hu : ∀ k, ContMDiff IC IM ∞ (u k)}
    (L : GromovBubbleLimit j o σ J ħ E_bound u hu)
    (htame : σ.Tames J) (hasph : σ.IsSymplecticallyAspherical) :
    L.bubbles = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨v_z, hv_z, hhol_z, hnonconst, -, -⟩ := L.bubble_spheres z hz
  exact hnonconst (hasph.apply_eq_of_isPseudoholomorphic htame hv_z hhol_z)

/-- The symplectic area of the limiting curve $u_\infty$ is at most $E_{\mathrm{bound}}$ whenever
$\hbar \ge 0$. -/
theorem GromovBubbleLimit.symplecticArea_limit_le
    {EC HC C EM HM M : Type*}
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {j : SmoothAlmostComplexStructure IC C} {o : Manifold.Orientation IC C (Fin 2)}
    {σ : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M}
    {ħ E_bound : ℝ} {u : ℕ → C → M} {hu : ∀ k, ContMDiff IC IM ∞ (u k)}
    (L : GromovBubbleLimit j o σ J ħ E_bound u hu) (hħ : 0 ≤ ħ) :
    σ.symplecticArea o L.limit L.contMDiff_limit ≤ E_bound := by
  have hnn : 0 ≤ (L.bubbles.card : ℝ) * ħ := mul_nonneg (Nat.cast_nonneg _) hħ
  linarith [L.area_add_bubbles_le]

/-- Canonical $\omega_{S^2}$-compatible smooth almost complex structure on the unit two-sphere
$S^2 \subset \mathbb{R}^3$. -/
def sphereCompatibleAlmostComplex : CompatibleAlmostComplex sphereAreaForm where
  struct := sphereAlmostComplexStructure
  compatible := compatible_sphereAreaForm_sphereAlmostComplexStructure

/-- Non-degenerate geometric witness contrasting positive-area holomorphic two-spheres on
$(S^2, \omega_{S^2})$ with symplectic asphericity of $(\mathbb{T}^2, \omega_{\mathbb{T}^2})$. -/
theorem sphere_holomorphic_posArea_and_torus_aspherical :
    (∀ c : S², nonlinearDbarAt sphereCompatibleAlmostComplex.struct
      sphereCompatibleAlmostComplex.struct (id : S² → S²) c = 0) ∧
    0 < sphereAreaForm.symplecticArea sphereTwoOrientation (id : S² → S²) contMDiff_id ∧
    realCRIndexClosed 1 0 2 = 6 ∧
    torusSymplecticForm.IsSymplecticallyAspherical :=
  ⟨nonlinearDbarAt_id sphereAlmostComplexStructure,
   symplecticArea_sphereAreaForm_id_pos,
   by simp [realCRIndexClosed_def],
   isSymplecticallyAspherical_torusSymplecticForm⟩

end GromovBubbling

end PaperLib.Symplectic

end
