module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleStar
public import PaperLib.AlgebraicGeometry.Cohomology.KollarElliptic

import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Pre-Hilbert Space, Twisted Hodge Laplacians, Conjugation, and Section Multiplication

Packages the global `L²` inner product from `KollarBundleInner` into the pre-Hilbert space
`KahlerBundleForm h hσ p q`, wraps `∂̄_L`, `∂̄_L^*`, `D'_L`, `(D'_L)^*` as linear operators with
`InnerProductSpace` formal adjointness, constructs the twisted Dolbeault Laplacian
`dolbeaultLaplacian` and Chern `(1, 0)` Laplacian `delLaplacian` via
`KollarElliptic.laplacianOfAdjointPair` with symmetry, nonnegativity, and harmonicity
characterizations, proves trivial-bundle conjugation symmetry `Δ_{∂̄} (conj α) = conj (Δ_∂ α)`,
and establishes compatibility of `∂̄`, `(D')^*`, `Δ_{D'}`, and pointwise inner products with
`HolomorphicLineBundleHom.mulNpowSectionHom` and `mulSectionHom`.

## Main declarations

* `AlgebraicGeometry.Kollar.KahlerBundleForm`: pre-Hilbert `InnerProductSpace ℂ` wrapper around
  `BundleDolbeaultForm L ⊤ p q`.
* `AlgebraicGeometry.Kollar.delBarKahler`, `AlgebraicGeometry.Kollar.delBarAdjKahler`,
  `AlgebraicGeometry.Kollar.delKahler`, `AlgebraicGeometry.Kollar.delAdjKahler`: pre-Hilbert
  operator wrappers with `delBarKahler_adjoint` and `delKahler_adjoint`.
* `AlgebraicGeometry.Kollar.dolbeaultLaplacianBundle`,
  `AlgebraicGeometry.Kollar.dolbeaultLaplacian`, `AlgebraicGeometry.Kollar.delLaplacianBundle`,
  `AlgebraicGeometry.Kollar.delLaplacian`: twisted Dolbeault and `D'` Hodge Laplacians with
  symmetry, nonnegativity, and harmonicity iff closed and coclosed.
* `AlgebraicGeometry.Kollar.conjTrivialBundleForm`,
  `AlgebraicGeometry.Kollar.dolbeaultLaplacianBundle_conjTrivial`: conjugation symmetry on the
  trivial line bundle.
* `AlgebraicGeometry.Kollar.delBarBundle_mulNpowSectionHom`,
  `AlgebraicGeometry.Kollar.delBundleAdj_mulNpowSectionHom`,
  `AlgebraicGeometry.Kollar.delBundleAdj_mulSectionHom`,
  `AlgebraicGeometry.Kollar.delLaplacianBundle_mulNpowSectionHom_top_eq_zero`,
  `AlgebraicGeometry.Kollar.bundlePointwiseInner_mulNpowSectionHom_of_mem`,
  `AlgebraicGeometry.Kollar.mulNpowSectionHomKahler`: compatibility with holomorphic section
  multiplication.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexLap (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

local instance (priority := high) instIsManifoldRealInfOfComplexLap {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›

local instance (priority := high) instIsManifoldRealTwoOfComplexLap {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)

local instance (priority := high) instIsManifoldRealOneOfComplexLap {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Pre-Hilbert space `KahlerBundleForm` -/

section PreHilbert

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] {L : HolomorphicLineBundle (Fin d → ℂ) M}

/-- Pre-Hilbert wrapper around `BundleDolbeaultForm L ⊤ p q` carrying the global `L²` Hermitian
inner product induced by a Hermitian line metric `h` and Kähler form `σ`. -/
@[ext]
structure KahlerBundleForm (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) where
  /-- The underlying smooth `L`-valued `(p, q)`-form. -/
  toForm : BundleDolbeaultForm L ⊤ p q

variable (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
  (hσ : σ.IsKahler (Fin d → ℂ))

namespace KahlerBundleForm

variable {h hσ} {p q : ℕ}

/-- Embeds a smooth `L`-valued `(p, q)`-form into `KahlerBundleForm h hσ p q`. -/
def ofForm (α : BundleDolbeaultForm L ⊤ p q) : KahlerBundleForm h hσ p q := ⟨α⟩

/-- Unwrapping `ofForm α` recovers `α`. -/
@[simp] theorem toForm_ofForm (α : BundleDolbeaultForm L ⊤ p q) :
    (ofForm (h := h) (hσ := hσ) α).toForm = α := rfl

/-- Wrapping `u.toForm` recovers `u`. -/
@[simp] theorem ofForm_toForm (u : KahlerBundleForm h hσ p q) : ofForm u.toForm = u := rfl

/-- Zero element of `KahlerBundleForm h hσ p q`. -/
instance instZero : Zero (KahlerBundleForm h hσ p q) := ⟨⟨0⟩⟩

/-- Addition on `KahlerBundleForm h hσ p q`. -/
instance instAdd : Add (KahlerBundleForm h hσ p q) := ⟨fun u v ↦ ⟨u.toForm + v.toForm⟩⟩

/-- Negation on `KahlerBundleForm h hσ p q`. -/
instance instNeg : Neg (KahlerBundleForm h hσ p q) := ⟨fun u ↦ ⟨-u.toForm⟩⟩

/-- Subtraction on `KahlerBundleForm h hσ p q`. -/
instance instSub : Sub (KahlerBundleForm h hσ p q) := ⟨fun u v ↦ ⟨u.toForm - v.toForm⟩⟩

/-- Scalar multiplication on `KahlerBundleForm h hσ p q`. -/
instance instSMul {R : Type*} [SMul R (BundleDolbeaultForm L ⊤ p q)] :
    SMul R (KahlerBundleForm h hσ p q) := ⟨fun c u ↦ ⟨c • u.toForm⟩⟩

/-- Additive commutative group structure on `KahlerBundleForm h hσ p q`. -/
instance instAddCommGroup : AddCommGroup (KahlerBundleForm h hσ p q) where
  add_assoc u v w := KahlerBundleForm.ext (add_assoc u.toForm v.toForm w.toForm)
  zero_add u := KahlerBundleForm.ext (zero_add u.toForm)
  add_zero u := KahlerBundleForm.ext (add_zero u.toForm)
  nsmul n u := ⟨n • u.toForm⟩
  nsmul_zero u := KahlerBundleForm.ext (AddMonoid.nsmul_zero u.toForm)
  nsmul_succ n u := KahlerBundleForm.ext (AddMonoid.nsmul_succ n u.toForm)
  zsmul n u := ⟨n • u.toForm⟩
  zsmul_zero' u := KahlerBundleForm.ext (SubNegMonoid.zsmul_zero' u.toForm)
  zsmul_succ' n u := KahlerBundleForm.ext (SubNegMonoid.zsmul_succ' n u.toForm)
  zsmul_neg' n u := KahlerBundleForm.ext (SubNegMonoid.zsmul_neg' n u.toForm)
  neg_add_cancel u := KahlerBundleForm.ext (neg_add_cancel u.toForm)
  add_comm u v := KahlerBundleForm.ext (add_comm u.toForm v.toForm)
  sub_eq_add_neg u v := KahlerBundleForm.ext (sub_eq_add_neg u.toForm v.toForm)

/-- `ℂ`-module structure on `KahlerBundleForm h hσ p q`. -/
instance instModule : Module ℂ (KahlerBundleForm h hσ p q) where
  one_smul u := KahlerBundleForm.ext ((bundleDolbeaultForms L ⊤ p q).module.one_smul u.toForm)
  mul_smul c₁ c₂ u :=
    KahlerBundleForm.ext ((bundleDolbeaultForms L ⊤ p q).module.mul_smul c₁ c₂ u.toForm)
  smul_zero c := KahlerBundleForm.ext ((bundleDolbeaultForms L ⊤ p q).module.smul_zero c)
  smul_add c u v :=
    KahlerBundleForm.ext ((bundleDolbeaultForms L ⊤ p q).module.smul_add c u.toForm v.toForm)
  add_smul c₁ c₂ u :=
    KahlerBundleForm.ext ((bundleDolbeaultForms L ⊤ p q).module.add_smul c₁ c₂ u.toForm)
  zero_smul u := KahlerBundleForm.ext ((bundleDolbeaultForms L ⊤ p q).module.zero_smul u.toForm)

/-- `toForm` maps `0` to `0`. -/
@[simp] theorem toForm_zero : (0 : KahlerBundleForm h hσ p q).toForm = 0 := rfl

/-- `toForm` preserves addition. -/
@[simp] theorem toForm_add (u v : KahlerBundleForm h hσ p q) :
    (u + v).toForm = u.toForm + v.toForm := rfl

/-- `toForm` preserves negation. -/
@[simp] theorem toForm_neg (u : KahlerBundleForm h hσ p q) : (-u).toForm = -u.toForm := rfl

/-- `toForm` preserves subtraction. -/
@[simp] theorem toForm_sub (u v : KahlerBundleForm h hσ p q) :
    (u - v).toForm = u.toForm - v.toForm := rfl

/-- `toForm` preserves complex scalar multiplication. -/
@[simp] theorem toForm_smul (c : ℂ) (u : KahlerBundleForm h hσ p q) :
    (c • u).toForm = c • u.toForm := rfl

/-- `ℂ`-linear equivalence between `KahlerBundleForm h hσ p q` and `BundleDolbeaultForm L ⊤ p q`. -/
def toFormLinearEquiv : KahlerBundleForm h hσ p q ≃ₗ[ℂ] BundleDolbeaultForm L ⊤ p q where
  toFun := toForm
  invFun := ofForm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `toFormLinearEquiv` unwraps `toForm`. -/
@[simp] theorem toFormLinearEquiv_apply (u : KahlerBundleForm h hσ p q) :
    toFormLinearEquiv u = u.toForm := rfl

/-- Evaluating `toFormLinearEquiv.symm` wraps `ofForm`. -/
@[simp] theorem toFormLinearEquiv_symm_apply (α : BundleDolbeaultForm L ⊤ p q) :
    (toFormLinearEquiv (h := h) (hσ := hσ) (p := p) (q := q)).symm α = ofForm α := rfl

/-- `InnerProductSpace.Core ℂ` structure for the global `L²` inner product. -/
@[instance_reducible]
def innerCore [CompactSpace M] [NeZero d] :
    InnerProductSpace.Core ℂ (KahlerBundleForm h hσ p q) where
  inner u v := bundleL2Inner h hσ u.toForm v.toForm
  conj_inner_symm u v := bundleL2Inner_conj_symm h hσ u.toForm v.toForm
  re_inner_nonneg u := bundleL2Inner_self_re_nonneg h hσ u.toForm
  add_left u v w := bundleL2Inner_add_left h hσ u.toForm v.toForm w.toForm
  smul_left u v c := bundleL2Inner_smul_left h hσ c u.toForm v.toForm
  definite u hu := KahlerBundleForm.ext ((bundleL2Inner_self_eq_zero_iff h hσ u.toForm).mp hu)

/-- Normed additive commutative group structure induced by the `L²` inner product. -/
instance instNormedAddCommGroup [CompactSpace M] [NeZero d] :
    NormedAddCommGroup (KahlerBundleForm h hσ p q) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (KahlerBundleForm h hσ p q) _ _ _ innerCore

/-- Pre-Hilbert `InnerProductSpace ℂ` structure on `KahlerBundleForm h hσ p q`. -/
instance instInnerProductSpace [CompactSpace M] [NeZero d] :
    InnerProductSpace ℂ (KahlerBundleForm h hσ p q) :=
  @InnerProductSpace.ofCore ℂ (KahlerBundleForm h hσ p q) _ _ _ innerCore.toCore

/-- Explicit formula for the `L²` inner product on `KahlerBundleForm h hσ p q`. -/
@[simp] theorem inner_def [CompactSpace M] [NeZero d] (u v : KahlerBundleForm h hσ p q) :
    inner ℂ u v = bundleL2Inner h hσ u.toForm v.toForm := rfl

/-- Explicit formula for the `L²` inner product on embedded bundle forms. -/
@[simp] theorem inner_ofForm [CompactSpace M] [NeZero d] (α β : BundleDolbeaultForm L ⊤ p q) :
    inner ℂ (ofForm (h := h) (hσ := hσ) α) (ofForm β) = bundleL2Inner h hσ α β := rfl

end KahlerBundleForm

/-! ### 2. Pre-Hilbert operator wrappers -/

/-- `∂̄_L` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def delBarKahler (p q : ℕ) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm h hσ p (q + 1) :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (BundleDolbeaultForm.delBarBundle L ⊤ p q)).comp
      KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `delBarKahler` recovers `BundleDolbeaultForm.delBarBundle`. -/
@[simp] theorem toForm_delBarKahler (p q : ℕ) (u : KahlerBundleForm h hσ p q) :
    (delBarKahler h hσ p q u).toForm = BundleDolbeaultForm.delBarBundle L ⊤ p q u.toForm := rfl

/-- `∂̄_L^*` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def delBarAdjKahler (p q : ℕ) :
    KahlerBundleForm h hσ p (q + 1) →ₗ[ℂ] KahlerBundleForm h hσ p q :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (delBarBundleAdj h hσ p q)).comp KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `delBarAdjKahler` recovers `delBarBundleAdj`. -/
@[simp] theorem toForm_delBarAdjKahler (p q : ℕ) (u : KahlerBundleForm h hσ p (q + 1)) :
    (delBarAdjKahler h hσ p q u).toForm = delBarBundleAdj h hσ p q u.toForm := rfl

/-- `D'_L` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def delKahler (p q : ℕ) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm h hσ (p + 1) q :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (BundleDolbeaultForm.delBundle h ⊤ p q)).comp KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `delKahler` recovers `BundleDolbeaultForm.delBundle`. -/
@[simp] theorem toForm_delKahler (p q : ℕ) (u : KahlerBundleForm h hσ p q) :
    (delKahler h hσ p q u).toForm = BundleDolbeaultForm.delBundle h ⊤ p q u.toForm := rfl

/-- `(D'_L)^*` as a `ℂ`-linear map on `KahlerBundleForm`. -/
def delAdjKahler (p q : ℕ) :
    KahlerBundleForm h hσ (p + 1) q →ₗ[ℂ] KahlerBundleForm h hσ p q :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (delBundleAdj L hσ p q)).comp KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `delAdjKahler` recovers `delBundleAdj`. -/
@[simp] theorem toForm_delAdjKahler (p q : ℕ) (u : KahlerBundleForm h hσ (p + 1) q) :
    (delAdjKahler h hσ p q u).toForm = delBundleAdj L hσ p q u.toForm := rfl

/-- `delBarAdjKahler` is the `InnerProductSpace` formal adjoint of `delBarKahler`. -/
theorem delBarKahler_adjoint [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) (v : KahlerBundleForm h hσ p (q + 1)) :
    inner ℂ (delBarKahler h hσ p q u) v = inner ℂ u (delBarAdjKahler h hσ p q v) :=
  delBarBundle_adjoint h hσ p q u.toForm v.toForm

/-- `delAdjKahler` is the `InnerProductSpace` formal adjoint of `delKahler`. -/
theorem delKahler_adjoint [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) (v : KahlerBundleForm h hσ (p + 1) q) :
    inner ℂ (delKahler h hσ p q u) v = inner ℂ u (delAdjKahler h hσ p q v) :=
  delBundle_adjoint h hσ p q u.toForm v.toForm

/-! ### 3. Twisted Dolbeault and `D'` Hodge Laplacians -/

/-- The twisted Dolbeault Laplacian `Δ_{∂̄_L} = ∂̄_L ∂̄_L^* + ∂̄_L^* ∂̄_L` on
`BundleDolbeaultForm L ⊤ p q` (reducing to `∂̄_L^* ∂̄_L` when `q = 0`). -/
def dolbeaultLaplacianBundle (p : ℕ) :
    ∀ q : ℕ, BundleDolbeaultForm L ⊤ p q →ₗ[ℂ] BundleDolbeaultForm L ⊤ p q
  | 0 => (delBarBundleAdj h hσ p 0).comp (BundleDolbeaultForm.delBarBundle L ⊤ p 0)
  | q + 1 =>
      (BundleDolbeaultForm.delBarBundle L ⊤ p q).comp (delBarBundleAdj h hσ p q) +
        (delBarBundleAdj h hσ p (q + 1)).comp (BundleDolbeaultForm.delBarBundle L ⊤ p (q + 1))

/-- Action of `dolbeaultLaplacianBundle` in antiholomorphic degree `0`. -/
@[simp] theorem dolbeaultLaplacianBundle_zero_apply (p : ℕ) (α : BundleDolbeaultForm L ⊤ p 0) :
    dolbeaultLaplacianBundle h hσ p 0 α =
      delBarBundleAdj h hσ p 0 (BundleDolbeaultForm.delBarBundle L ⊤ p 0 α) := rfl

/-- Action of `dolbeaultLaplacianBundle` in antiholomorphic degree `q + 1`. -/
@[simp] theorem dolbeaultLaplacianBundle_succ_apply (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ p (q + 1)) :
    dolbeaultLaplacianBundle h hσ p (q + 1) α =
      BundleDolbeaultForm.delBarBundle L ⊤ p q (delBarBundleAdj h hσ p q α) +
        delBarBundleAdj h hσ p (q + 1) (BundleDolbeaultForm.delBarBundle L ⊤ p (q + 1) α) := rfl

/-- The twisted Dolbeault Laplacian on `KahlerBundleForm h hσ p q`, wired to
`KollarElliptic.laplacianOfAdjointPair`. -/
def dolbeaultLaplacian [CompactSpace M] [NeZero d] (p : ℕ) :
    ∀ q : ℕ, KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm h hσ p q
  | 0 => laplacianOfAdjointPair
      (0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] KahlerBundleForm h hσ p 0) 0
      (delBarKahler h hσ p 0) (delBarAdjKahler h hσ p 0)
  | q + 1 => laplacianOfAdjointPair
      (delBarKahler h hσ p q) (delBarAdjKahler h hσ p q)
      (delBarKahler h hσ p (q + 1)) (delBarAdjKahler h hσ p (q + 1))

/-- Action of `dolbeaultLaplacian` in antiholomorphic degree `0`. -/
@[simp] theorem dolbeaultLaplacian_zero_apply [CompactSpace M] [NeZero d] (p : ℕ)
    (u : KahlerBundleForm h hσ p 0) :
    dolbeaultLaplacian h hσ p 0 u = delBarAdjKahler h hσ p 0 (delBarKahler h hσ p 0 u) := by
  simp only [dolbeaultLaplacian, laplacianOfAdjointPair_apply, LinearMap.zero_apply, zero_add]

/-- Action of `dolbeaultLaplacian` in antiholomorphic degree `q + 1`. -/
@[simp] theorem dolbeaultLaplacian_succ_apply [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p (q + 1)) :
    dolbeaultLaplacian h hσ p (q + 1) u =
      delBarKahler h hσ p q (delBarAdjKahler h hσ p q u) +
        delBarAdjKahler h hσ p (q + 1) (delBarKahler h hσ p (q + 1) u) := rfl

/-- Unwrapping `dolbeaultLaplacian` recovers `dolbeaultLaplacianBundle`. -/
@[simp] theorem toForm_dolbeaultLaplacian [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) :
    (dolbeaultLaplacian h hσ p q u).toForm = dolbeaultLaplacianBundle h hσ p q u.toForm := by
  cases q with
  | zero => rw [dolbeaultLaplacian_zero_apply]; rfl
  | succ q' => rfl

/-- Formal `L²` symmetry of the twisted Dolbeault Laplacian. -/
theorem dolbeaultLaplacian_symm [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u v : KahlerBundleForm h hσ p q) :
    inner ℂ (dolbeaultLaplacian h hσ p q u) v = inner ℂ u (dolbeaultLaplacian h hσ p q v) := by
  cases q with
  | zero =>
    exact laplacianOfAdjointPair_symm (fun _ _ ↦ by simp) (delBarKahler_adjoint h hσ p 0) u v
  | succ q' =>
    exact laplacianOfAdjointPair_symm
      (delBarKahler_adjoint h hσ p q') (delBarKahler_adjoint h hσ p (q' + 1)) u v

/-- Nonnegativity of the twisted Dolbeault Laplacian: `0 ≤ Re ⟪Δ_{∂̄_L} u, u⟫`. -/
theorem dolbeaultLaplacian_nonneg [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) : 0 ≤ (inner ℂ (dolbeaultLaplacian h hσ p q u) u).re := by
  cases q with
  | zero =>
    exact laplacianOfAdjointPair_nonneg (fun _ _ ↦ by simp) (delBarKahler_adjoint h hσ p 0) u
  | succ q' =>
    exact laplacianOfAdjointPair_nonneg
      (delBarKahler_adjoint h hσ p q') (delBarKahler_adjoint h hσ p (q' + 1)) u

/-- Harmonic `(p, 0)`-forms are precisely the `∂̄_L`-closed `(p, 0)`-forms. -/
theorem dolbeaultLaplacian_zero_eq_zero_iff [CompactSpace M] [T2Space M] [NeZero d] (p : ℕ)
    (u : KahlerBundleForm h hσ p 0) :
    dolbeaultLaplacian h hσ p 0 u = 0 ↔ delBarKahler h hσ p 0 u = 0 := by
  simpa only [dolbeaultLaplacian, LinearMap.zero_apply, true_and] using
    laplacianOfAdjointPair_eq_zero_iff
      (d₁ := (0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] KahlerBundleForm h hσ p 0)) (d₁Adj := 0)
      (fun _ _ ↦ by simp) (delBarKahler_adjoint h hσ p 0) u

/-- Harmonic `(p, q + 1)`-forms are precisely the `∂̄_L`-closed and `∂̄_L^*`-coclosed forms. -/
theorem dolbeaultLaplacian_eq_zero_iff [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p (q + 1)) :
    dolbeaultLaplacian h hσ p (q + 1) u = 0 ↔
      delBarAdjKahler h hσ p q u = 0 ∧ delBarKahler h hσ p (q + 1) u = 0 :=
  laplacianOfAdjointPair_eq_zero_iff
    (delBarKahler_adjoint h hσ p q) (delBarKahler_adjoint h hσ p (q + 1)) u

/-- The twisted `D'` Laplacian `Δ_{D'_L} = D'_L (D'_L)^* + (D'_L)^* D'_L` on
`BundleDolbeaultForm L ⊤ p q` (reducing to `(D'_L)^* D'_L` when `p = 0`). -/
def delLaplacianBundle :
    ∀ p q : ℕ, BundleDolbeaultForm L ⊤ p q →ₗ[ℂ] BundleDolbeaultForm L ⊤ p q
  | 0, q => (delBundleAdj L hσ 0 q).comp (BundleDolbeaultForm.delBundle h ⊤ 0 q)
  | p + 1, q =>
      (BundleDolbeaultForm.delBundle h ⊤ p q).comp (delBundleAdj L hσ p q) +
        (delBundleAdj L hσ (p + 1) q).comp (BundleDolbeaultForm.delBundle h ⊤ (p + 1) q)

/-- Action of `delLaplacianBundle` in holomorphic degree `0`. -/
@[simp] theorem delLaplacianBundle_zero_apply (q : ℕ) (α : BundleDolbeaultForm L ⊤ 0 q) :
    delLaplacianBundle h hσ 0 q α =
      delBundleAdj L hσ 0 q (BundleDolbeaultForm.delBundle h ⊤ 0 q α) := rfl

/-- Action of `delLaplacianBundle` in holomorphic degree `p + 1`. -/
@[simp] theorem delLaplacianBundle_succ_apply (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ (p + 1) q) :
    delLaplacianBundle h hσ (p + 1) q α =
      BundleDolbeaultForm.delBundle h ⊤ p q (delBundleAdj L hσ p q α) +
        delBundleAdj L hσ (p + 1) q (BundleDolbeaultForm.delBundle h ⊤ (p + 1) q α) := rfl

/-- The twisted `D'` Laplacian on `KahlerBundleForm h hσ p q`, wired to
`KollarElliptic.laplacianOfAdjointPair`. -/
def delLaplacian [CompactSpace M] [NeZero d] :
    ∀ p q : ℕ, KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm h hσ p q
  | 0, q => laplacianOfAdjointPair
      (0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] KahlerBundleForm h hσ 0 q) 0
      (delKahler h hσ 0 q) (delAdjKahler h hσ 0 q)
  | p + 1, q => laplacianOfAdjointPair
      (delKahler h hσ p q) (delAdjKahler h hσ p q)
      (delKahler h hσ (p + 1) q) (delAdjKahler h hσ (p + 1) q)

/-- Action of `delLaplacian` in holomorphic degree `0`. -/
@[simp] theorem delLaplacian_zero_apply [CompactSpace M] [NeZero d] (q : ℕ)
    (u : KahlerBundleForm h hσ 0 q) :
    delLaplacian h hσ 0 q u = delAdjKahler h hσ 0 q (delKahler h hσ 0 q u) := by
  simp only [delLaplacian, laplacianOfAdjointPair_apply, LinearMap.zero_apply, zero_add]

/-- Action of `delLaplacian` in holomorphic degree `p + 1`. -/
@[simp] theorem delLaplacian_succ_apply [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ (p + 1) q) :
    delLaplacian h hσ (p + 1) q u =
      delKahler h hσ p q (delAdjKahler h hσ p q u) +
        delAdjKahler h hσ (p + 1) q (delKahler h hσ (p + 1) q u) := rfl

/-- Unwrapping `delLaplacian` recovers `delLaplacianBundle`. -/
@[simp] theorem toForm_delLaplacian [CompactSpace M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) :
    (delLaplacian h hσ p q u).toForm = delLaplacianBundle h hσ p q u.toForm := by
  cases p with
  | zero => rw [delLaplacian_zero_apply]; rfl
  | succ p' => rfl

/-- Formal `L²` symmetry of the twisted `D'` Laplacian. -/
theorem delLaplacian_symm [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u v : KahlerBundleForm h hσ p q) :
    inner ℂ (delLaplacian h hσ p q u) v = inner ℂ u (delLaplacian h hσ p q v) := by
  cases p with
  | zero =>
    exact laplacianOfAdjointPair_symm (fun _ _ ↦ by simp) (delKahler_adjoint h hσ 0 q) u v
  | succ p' =>
    exact laplacianOfAdjointPair_symm
      (delKahler_adjoint h hσ p' q) (delKahler_adjoint h hσ (p' + 1) q) u v

/-- Nonnegativity of the twisted `D'` Laplacian: `0 ≤ Re ⟪Δ_{D'_L} u, u⟫`. -/
theorem delLaplacian_nonneg [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) : 0 ≤ (inner ℂ (delLaplacian h hσ p q u) u).re := by
  cases p with
  | zero =>
    exact laplacianOfAdjointPair_nonneg (fun _ _ ↦ by simp) (delKahler_adjoint h hσ 0 q) u
  | succ p' =>
    exact laplacianOfAdjointPair_nonneg
      (delKahler_adjoint h hσ p' q) (delKahler_adjoint h hσ (p' + 1) q) u

/-- `D'`-harmonic `(0, q)`-forms are precisely the `D'_L`-closed `(0, q)`-forms. -/
theorem delLaplacian_zero_eq_zero_iff [CompactSpace M] [T2Space M] [NeZero d] (q : ℕ)
    (u : KahlerBundleForm h hσ 0 q) :
    delLaplacian h hσ 0 q u = 0 ↔ delKahler h hσ 0 q u = 0 := by
  simpa only [delLaplacian, LinearMap.zero_apply, true_and] using
    laplacianOfAdjointPair_eq_zero_iff
      (d₁ := (0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] KahlerBundleForm h hσ 0 q)) (d₁Adj := 0)
      (fun _ _ ↦ by simp) (delKahler_adjoint h hσ 0 q) u

/-- `D'`-harmonic `(p + 1, q)`-forms are precisely the `D'_L`-closed and `(D'_L)^*`-coclosed
forms. -/
theorem delLaplacian_eq_zero_iff [CompactSpace M] [T2Space M] [NeZero d] (p q : ℕ)
    (u : KahlerBundleForm h hσ (p + 1) q) :
    delLaplacian h hσ (p + 1) q u = 0 ↔
      delAdjKahler h hσ p q u = 0 ∧ delKahler h hσ (p + 1) q u = 0 :=
  laplacianOfAdjointPair_eq_zero_iff
    (delKahler_adjoint h hσ p q) (delKahler_adjoint h hσ (p + 1) q) u

end PreHilbert

/-! ### 4. Trivial-bundle complex conjugation symmetry -/

section TrivialConjugation

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma complexHodgeStar_cast_left' {U : Opens M} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k₁ k₂ l : ℕ} (hk : k₁ = k₂) (h₁ : k₁ + l = 2 * d)
    (h₂ : k₂ + l = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) :
    complexHodgeStar hσ h₂
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk φ) =
      complexHodgeStar hσ h₁ φ := by subst hk; rfl

private lemma complexHodgeStar_cast_right' {U : Opens M} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l₁ l₂ : ℕ} (hl : l₁ = l₂) (h₁ : k + l₁ = 2 * d)
    (h₂ : k + l₂ = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) :
    complexHodgeStar hσ h₂ φ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hl
        (complexHodgeStar hσ h₁ φ) := by subst hl; rfl

/-- Complex conjugation of smooth `(p, q)`-forms with values in the trivial line bundle, reversing
bidegree `(p, q) ↦ (q, p)`. -/
def conjTrivialBundleForm {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ q p :=
  ⟨fun i ↦
    ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (Nat.add_comm p q)
        (conjForm (α.localForm i).1),
      ((ofComplexManifold (Fin d → ℂ) _).mem_typeForms q p _).mpr <|
        (conjForm_isOfType
          (((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mp (α.localForm i).2)).cast
            (Nat.add_comm p q)⟩,
   fun i j x hxW hi hj v ↦ by
    let xi : (⊤ ⊓ (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cover i : Opens M) := ⟨x, hxW, hi⟩
    let xj : (⊤ ⊓ (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cover j : Opens M) := ⟨x, hxW, hj⟩
    let vi : Fin (q + p) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xi := v
    let vj : Fin (q + p) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xj := v
    have htriv : (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cocycle i j x = 1 := rfl
    change (LinearEquiv.cast _ (conjForm (α.localForm i).1)).1 xi vi =
      (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cocycle i j x *
        (LinearEquiv.cast _ (conjForm (α.localForm j).1)).1 xj vj
    rw [SmoothForm.cast_apply, SmoothForm.cast_apply, conjForm_apply, conjForm_apply, htriv,
      one_mul]
    have h1 := α.compat i j x hxW hi hj (v ∘ Fin.cast (Nat.add_comm p q))
    rw [htriv, one_mul] at h1
    exact congrArg conj h1⟩

/-- Pointwise evaluation of `conjTrivialBundleForm`. -/
@[simp] theorem conjTrivialBundleForm_apply {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q)
    (i : (HolomorphicLineBundle.trivial (Fin d → ℂ) M).ι)
    (x : (⊤ ⊓ (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cover i : Opens M))
    (v : Fin (q + p) → Fin d → ℂ) :
    ((conjTrivialBundleForm α).localForm i).1.1 x v =
      conj ((α.localForm i).1.1 x (v ∘ Fin.cast (Nat.add_comm p q))) := by
  let vx : Fin (q + p) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
  change (LinearEquiv.cast _ (conjForm (α.localForm i).1)).1 x vx = _
  rw [SmoothForm.cast_apply, conjForm_apply]

/-- `conjTrivialBundleForm` is an involution. -/
@[simp] theorem conjTrivialBundleForm_conjTrivialBundleForm {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    conjTrivialBundleForm (conjTrivialBundleForm α) = α := by
  ext i x v
  have h1 := conjTrivialBundleForm_apply (conjTrivialBundleForm α) i x v
  have h2 := conjTrivialBundleForm_apply α i x (v ∘ Fin.cast (Nat.add_comm q p))
  have harg : (v ∘ Fin.cast (Nat.add_comm q p)) ∘ Fin.cast (Nat.add_comm p q) = v :=
    funext fun _ ↦ congrArg v (Fin.ext rfl)
  exact h1.trans ((congrArg conj (h2.trans (congrArg (fun w ↦ conj ((α.localForm i).1.1 x w))
    harg))).trans (Complex.conj_conj _))

/-- `conjTrivialBundleForm` preserves zero. -/
@[simp] theorem conjTrivialBundleForm_zero {p q : ℕ} :
    conjTrivialBundleForm (0 : BundleDolbeaultForm
      (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) = 0 := by
  ext i x v; rw [conjTrivialBundleForm_apply]; change conj (0 : ℂ) = 0; exact map_zero _

/-- `conjTrivialBundleForm` is additive. -/
@[simp] theorem conjTrivialBundleForm_add {p q : ℕ}
    (α β : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    conjTrivialBundleForm (α + β) = conjTrivialBundleForm α + conjTrivialBundleForm β := by
  ext i x v; rw [conjTrivialBundleForm_apply]
  change conj ((α.localForm i).1.1 x _ + (β.localForm i).1.1 x _) =
    ((conjTrivialBundleForm α).localForm i).1.1 x v +
      ((conjTrivialBundleForm β).localForm i).1.1 x v
  rw [conjTrivialBundleForm_apply, conjTrivialBundleForm_apply, map_add]

/-- `conjTrivialBundleForm` commutes with negation. -/
@[simp] theorem conjTrivialBundleForm_neg {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    conjTrivialBundleForm (-α) = -conjTrivialBundleForm α := by
  ext i x v; rw [conjTrivialBundleForm_apply]
  change conj (-((α.localForm i).1.1 x _)) = -(((conjTrivialBundleForm α).localForm i).1.1 x v)
  rw [conjTrivialBundleForm_apply, map_neg]

/-- `conjTrivialBundleForm` is conjugate-linear. -/
theorem conjTrivialBundleForm_smul {p q : ℕ} (c : ℂ)
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    conjTrivialBundleForm (c • α) = conj c • conjTrivialBundleForm α := by
  ext i x v; rw [conjTrivialBundleForm_apply]
  change conj (c * (α.localForm i).1.1 x _) =
    conj c * ((conjTrivialBundleForm α).localForm i).1.1 x v
  rw [conjTrivialBundleForm_apply, map_mul]

private lemma connectionForm_trivial_eq_zero
    (i : (HolomorphicLineBundle.trivial (Fin d → ℂ) M).ι) :
    connectionForm (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ i = 0 := by
  rw [connectionForm_def]
  have hlog0 : logWeightForm (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ i = 0 :=
    Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      let v' : Fin (0 + 0) → Fin d → ℂ := v
      change (logWeightForm (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ i).1.1 x v' = 0
      rw [logWeightForm_apply, HermitianLineMetric.trivial_weight, Real.log_one,
        Complex.ofReal_zero]
  rw [hlog0, LinearMap.map_zero]

/-- On the trivial line bundle with constant metric `1`, conjugation intertwines `∂̄` with `∂`. -/
theorem conjTrivialBundleForm_delBar {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    conjTrivialBundleForm
        (BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q α) =
      BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ q p
        (conjTrivialBundleForm α) := by
  ext i x v
  have hw0 : wedgeOneZeroLeft (connectionForm (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ i)
      ((conjTrivialBundleForm α).localForm i) = 0 := by
    rw [connectionForm_trivial_eq_zero]
    exact Subtype.ext <| Subtype.ext <| funext fun y ↦ DFunLike.ext _ _ fun u ↦ by
      let u' : Fin ((q + 1) + p) → Fin d → ℂ := u
      change (wedgeOneZeroLeft 0 ((conjTrivialBundleForm α).localForm i)).1.1 y u' = 0
      rw [wedgeOneZeroLeft_apply, wedgeC_def]
      change (SmoothForm.wedgeWith mulℂ (0 : SmoothForm _ _ _ _) _).1 y _ = 0
      rw [LinearMap.map_zero, LinearMap.zero_apply]; rfl
  have hdb : ((BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial (Fin d → ℂ) M)
      ⊤ p q α).localForm i).1 = (ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1 :=
    (congrArg Subtype.val (BundleDolbeaultForm.delBarBundle_localForm _ ⊤ p q α i)).trans
      (coe_delBarType _ p q _)
  have hL : ((conjTrivialBundleForm (BundleDolbeaultForm.delBarBundle
      (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q α)).localForm i).1.1 x v =
      conj (((ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1).1 x
        (v ∘ Fin.cast (Nat.add_comm p (q + 1)))) :=
    (conjTrivialBundleForm_apply _ i x v).trans
      (congrArg conj (congrArg (fun θ : SmoothForm _ _ ℂ (p + (q + 1)) ↦
        θ.1 x (v ∘ Fin.cast (Nat.add_comm p (q + 1)))) hdb))
  have hdel_eq : (BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M)
      ⊤ q p (conjTrivialBundleForm α)).localForm i =
      delType q p ((conjTrivialBundleForm α).localForm i) :=
    (BundleDolbeaultForm.delBundle_localForm _ ⊤ q p _ i).trans
      ((congrArg (delType q p _ + ·) hw0).trans (add_zero _))
  let vx : Fin (q + p + 1) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    v ∘ Fin.cast (show q + p + 1 = (q + 1) + p by omega)
  have hR1 : ((BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M)
      ⊤ q p (conjTrivialBundleForm α)).localForm i).1.1 x v =
      ((ofComplexManifold (Fin d → ℂ) _).del ((conjTrivialBundleForm α).localForm i).1).1 x vx :=
    (congrArg (fun η : (ofComplexManifold (Fin d → ℂ) _).typeForms (F := ℂ) (q + 1) p ↦
      η.1.1 x v) hdel_eq).trans (delType_apply q p ((conjTrivialBundleForm α).localForm i) x v)
  have hR2 : ((ofComplexManifold (Fin d → ℂ) _).del ((conjTrivialBundleForm α).localForm i).1).1
        x vx =
      (conjForm ((ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1)).1 x
        (vx ∘ Fin.cast (show p + q + 1 = q + p + 1 by omega)) := by
    have hdc : (ofComplexManifold (Fin d → ℂ) _).del ((conjTrivialBundleForm α).localForm i).1 =
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
          (congrArg (· + 1) (Nat.add_comm p q))
          ((ofComplexManifold (Fin d → ℂ) _).del (conjForm (α.localForm i).1)) :=
      del_cast (Nat.add_comm p q) (conjForm (α.localForm i).1)
    have hpt := (congrArg (fun θ : SmoothForm _ _ ℂ (q + p + 1) ↦ θ.1 x vx) hdc).trans
      (SmoothForm.cast_apply _ _ x vx)
    exact hpt.trans (congrArg (fun θ : SmoothForm _ _ ℂ (p + q + 1) ↦
      θ.1 x (vx ∘ Fin.cast (congrArg (· + 1) (Nat.add_comm p q))))
      (conjForm_delBar (α.localForm i).1).symm)
  have hR3 : (conjForm ((ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1)).1 x
        (vx ∘ Fin.cast (show p + q + 1 = q + p + 1 by omega)) =
      conj (((ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1).1 x
        (v ∘ Fin.cast (Nat.add_comm p (q + 1)))) :=
    (conjForm_apply _ x _).trans (congrArg (fun w ↦
      conj (((ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1).1 x w))
      (funext fun _ ↦ congrArg v (Fin.ext rfl)))
  exact hL.trans (hR1.trans (hR2.trans hR3)).symm

/-- On the trivial line bundle with constant metric `1`, conjugation intertwines `∂` with `∂̄`. -/
theorem conjTrivialBundleForm_del {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    conjTrivialBundleForm
        (BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ p q α) =
      BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ q p
        (conjTrivialBundleForm α) := by
  have h1 := congrArg conjTrivialBundleForm
    (conjTrivialBundleForm_delBar (conjTrivialBundleForm α))
  rw [conjTrivialBundleForm_conjTrivialBundleForm,
    conjTrivialBundleForm_conjTrivialBundleForm] at h1
  exact h1.symm

/-- On the trivial line bundle with constant metric `1`, conjugation intertwines `∂̄^*` with
`∂^*`. -/
theorem conjTrivialBundleForm_delBarAdj {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (β : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p (q + 1)) :
    conjTrivialBundleForm
        (delBarBundleAdj (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q β) =
      delBundleAdj (HolomorphicLineBundle.trivial (Fin d → ℂ) M) hσ q p
        (conjTrivialBundleForm β) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  swap
  · rw [delBarBundleAdj_eq_zero_of_lt _ hσ (by omega), conjTrivialBundleForm_zero,
      delBundleAdj_eq_zero_of_lt _ hσ (by omega)]
  obtain ⟨hp, hq1⟩ := hbd
  ext i x v
  let hσi := isKahler_restrict (⊤ ⊓ (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cover i) hσ
  let l : ℕ := (d - (q + 1)) + (d - p)
  have hw : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : (⊤ ⊓ (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cover i : Opens M) ↦
        ((HermitianLineMetric.trivial (Fin d → ℂ) M).weight i ⟨y.1, y.2.2⟩ : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp
      (((HermitianLineMetric.trivial (Fin d → ℂ) M).smooth_weight i).comp
        (contMDiff_inclusion inf_le_right))
  have hwinv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : (⊤ ⊓ (HolomorphicLineBundle.trivial (Fin d → ℂ) M).cover i : Opens M) ↦
        ((((HermitianLineMetric.trivial (Fin d → ℂ) M).weight i ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp
      ((((HermitianLineMetric.trivial (Fin d → ℂ) M).smooth_weight i).comp
        (contMDiff_inclusion inf_le_right)).inv₀
          fun _ ↦ ((HermitianLineMetric.trivial (Fin d → ℂ) M).weight_pos i _).ne')
  have hsm1 : ∀ {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) _ ℂ k),
      smulSmoothForm _ hw φ = φ := fun φ ↦
    Subtype.ext <| funext fun y ↦ DFunLike.ext _ _ fun u ↦ by
      rw [smulSmoothForm_apply, HermitianLineMetric.trivial_weight, Complex.ofReal_one, one_mul]
  have hsminv1 : ∀ {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) _ ℂ k),
      smulSmoothForm _ hwinv φ = φ := fun φ ↦
    Subtype.ext <| funext fun y ↦ DFunLike.ext _ _ fun u ↦ by
      rw [smulSmoothForm_apply, HermitianLineMetric.trivial_weight, inv_one, Complex.ofReal_one,
        one_mul]
  have hL : ((delBarBundleAdj (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q β).localForm i).1 =
      -complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).del
          (complexHodgeStar hσi (show p + (q + 1) + l = 2 * d by omega) (β.localForm i).1)) :=
    (delBarBundleAdj_localForm_coe (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ hp hq1
      (rfl : l = _) β i hw hwinv).trans <|
      congrArg Neg.neg <|
        congrArg (complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega)) <|
          (hsminv1 _).trans <| congrArg ((ofComplexManifold (Fin d → ℂ) _).del) (hsm1 _)
  have hR := delBundleAdj_localForm_coe hσ hq1 hp (show l = (d - p) + (d - (q + 1)) by omega)
    (conjTrivialBundleForm β) i
  have hstar_eq : complexHodgeStar hσi (show p + (q + 1) + l = 2 * d by omega)
        (conjForm (β.localForm i).1) =
      complexHodgeStar hσi (show (q + 1) + p + l = 2 * d by omega)
        ((conjTrivialBundleForm β).localForm i).1 :=
    (complexHodgeStar_cast_left' hσi (Nat.add_comm p (q + 1))
      (show p + (q + 1) + l = 2 * d by omega) (show (q + 1) + p + l = 2 * d by omega)
      (conjForm (β.localForm i).1)).symm
  have hform_eq : conjForm
        (complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega)
          ((ofComplexManifold (Fin d → ℂ) _).del
            (complexHodgeStar hσi (show p + (q + 1) + l = 2 * d by omega) (β.localForm i).1))) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (Nat.add_comm q p)
        (complexHodgeStar hσi (show (l + 1) + (q + p) = 2 * d by omega)
          ((ofComplexManifold (Fin d → ℂ) _).delBar
            (complexHodgeStar hσi (show (q + 1) + p + l = 2 * d by omega)
              ((conjTrivialBundleForm β).localForm i).1))) :=
    (complexHodgeStar_conj hσi (show (l + 1) + (p + q) = 2 * d by omega) _).symm.trans <|
      (congrArg (complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega))
        ((conjForm_del _).trans (congrArg ((ofComplexManifold (Fin d → ℂ) _).delBar)
          ((complexHodgeStar_conj hσi (show p + (q + 1) + l = 2 * d by omega) _).symm.trans
            hstar_eq)))).trans <|
      complexHodgeStar_cast_right' hσi (Nat.add_comm q p)
        (show (l + 1) + (q + p) = 2 * d by omega) (show (l + 1) + (p + q) = 2 * d by omega) _
  let vx : Fin (q + p) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
  have hLpt := (conjTrivialBundleForm_apply _ i x v).trans
    (congrArg conj (congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦
      θ.1 x (vx ∘ Fin.cast (Nat.add_comm p q))) hL))
  have hneg : conj ((-complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).del
          (complexHodgeStar hσi (show p + (q + 1) + l = 2 * d by omega)
            (β.localForm i).1))).1 x (vx ∘ Fin.cast (Nat.add_comm p q))) =
      -((conjForm (complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).del
          (complexHodgeStar hσi (show p + (q + 1) + l = 2 * d by omega)
            (β.localForm i).1)))).1 x (vx ∘ Fin.cast (Nat.add_comm p q))) :=
    (map_neg conj _).trans (congrArg Neg.neg (conjForm_apply _ x _).symm)
  have hmid : (conjForm (complexHodgeStar hσi (show (l + 1) + (p + q) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).del
          (complexHodgeStar hσi (show p + (q + 1) + l = 2 * d by omega)
            (β.localForm i).1)))).1 x (vx ∘ Fin.cast (Nat.add_comm p q)) =
      (complexHodgeStar hσi (show (l + 1) + (q + p) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).delBar
          (complexHodgeStar hσi (show (q + 1) + p + l = 2 * d by omega)
            ((conjTrivialBundleForm β).localForm i).1))).1 x vx :=
    (congrArg (fun θ : SmoothForm _ _ ℂ (p + q) ↦
      θ.1 x (vx ∘ Fin.cast (Nat.add_comm p q))) hform_eq).trans <|
      (SmoothForm.cast_apply (Nat.add_comm q p) _ x _).trans <|
      congrArg _ (funext fun _ ↦ congrArg vx (Fin.ext rfl))
  have hRpt : ((delBundleAdj (HolomorphicLineBundle.trivial (Fin d → ℂ) M) hσ q p
      (conjTrivialBundleForm β)).localForm i).1.1 x v =
      -((complexHodgeStar hσi (show (l + 1) + (q + p) = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) _).delBar
          (complexHodgeStar hσi (show (q + 1) + p + l = 2 * d by omega)
            ((conjTrivialBundleForm β).localForm i).1))).1 x vx) :=
    congrArg (fun θ : SmoothForm _ _ ℂ (q + p) ↦ θ.1 x vx) hR
  exact hLpt.trans (hneg.trans ((congrArg Neg.neg hmid).trans hRpt.symm))

/-- On the trivial line bundle with constant metric `1`, conjugation intertwines `∂^*` with
`∂̄^*`. -/
theorem conjTrivialBundleForm_delAdj {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (β : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ (p + 1) q) :
    conjTrivialBundleForm
        (delBundleAdj (HolomorphicLineBundle.trivial (Fin d → ℂ) M) hσ p q β) =
      delBarBundleAdj (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q p
        (conjTrivialBundleForm β) := by
  have h1 := congrArg conjTrivialBundleForm
    (conjTrivialBundleForm_delBarAdj hσ (conjTrivialBundleForm β))
  rw [conjTrivialBundleForm_conjTrivialBundleForm,
    conjTrivialBundleForm_conjTrivialBundleForm] at h1
  exact h1.symm

/-- **Conjugation symmetry of Laplacians on the trivial line bundle**:
`Δ_{∂̄} (conj α) = conj (Δ_∂ α)` for every smooth `(p, q)`-form `α`. -/
theorem dolbeaultLaplacianBundle_conjTrivial {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial (Fin d → ℂ) M) ⊤ p q) :
    dolbeaultLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q p
        (conjTrivialBundleForm α) =
      conjTrivialBundleForm
        (delLaplacianBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ p q α) := by
  cases p with
  | zero =>
    exact (congrArg (delBarBundleAdj (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q 0)
      (conjTrivialBundleForm_del α).symm).trans (conjTrivialBundleForm_delAdj hσ _).symm
  | succ p' =>
    have h1 : BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial (Fin d → ℂ) M)
          ⊤ q p' (delBarBundleAdj (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q p'
            (conjTrivialBundleForm α)) =
        conjTrivialBundleForm
          (BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M) ⊤ p' q
            (delBundleAdj (HolomorphicLineBundle.trivial (Fin d → ℂ) M) hσ p' q α)) :=
      (congrArg (BundleDolbeaultForm.delBarBundle _ ⊤ q p')
        (conjTrivialBundleForm_delAdj hσ α).symm).trans (conjTrivialBundleForm_del _).symm
    have h2 : delBarBundleAdj (HermitianLineMetric.trivial (Fin d → ℂ) M) hσ q (p' + 1)
          (BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial (Fin d → ℂ) M)
            ⊤ q (p' + 1) (conjTrivialBundleForm α)) =
        conjTrivialBundleForm
          (delBundleAdj (HolomorphicLineBundle.trivial (Fin d → ℂ) M) hσ (p' + 1) q
            (BundleDolbeaultForm.delBundle (HermitianLineMetric.trivial (Fin d → ℂ) M)
              ⊤ (p' + 1) q α)) :=
      (congrArg (delBarBundleAdj _ hσ q (p' + 1)) (conjTrivialBundleForm_del α).symm).trans
        (conjTrivialBundleForm_delAdj hσ _).symm
    exact (congrArg₂ (· + ·) h1 h2).trans (conjTrivialBundleForm_add _ _).symm

end TrivialConjugation

/-! ### 5. Compatibility with holomorphic section multiplication -/

section SectionMultiplication

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

/-- Multiplication by a global holomorphic section `s ∈ H⁰(M, L^{⊗ m})` commutes with `∂̄`. -/
theorem delBarBundle_mulNpowSectionHom {L : HolomorphicLineBundle (Fin d → ℂ) M} (m : ℕ)
    (s : HolomorphicSection (L.npow m)) (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q) :
    BundleDolbeaultForm.delBarBundle (L.npow (m + 1)) ⊤ p q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q α) =
      BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p (q + 1)
        (BundleDolbeaultForm.delBarBundle L ⊤ p q α) :=
  BundleDolbeaultForm.delBarBundle_mapHom
    (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q α

/-- Multiplication by a global holomorphic section `s ∈ H⁰(M, L^{⊗ m})` commutes with `(D')^*`. -/
theorem delBundleAdj_mulNpowSectionHom {L : HolomorphicLineBundle (Fin d → ℂ) M} (m : ℕ)
    (s : HolomorphicSection (L.npow m)) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (β : BundleDolbeaultForm L ⊤ (p + 1) q) :
    delBundleAdj (L.npow (m + 1)) hσ p q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
          ⊤ (p + 1) q β) =
      BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q
        (delBundleAdj L hσ p q β) :=
  delBundleAdj_mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) hσ p q β

/-- Multiplication by a global holomorphic section `s ∈ H⁰(M, L₂)` commutes with `(D')^*`. -/
theorem delBundleAdj_mulSectionHom {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (s : HolomorphicSection L₂) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (β : BundleDolbeaultForm L₁ ⊤ (p + 1) q) :
    delBundleAdj (L₁.tensor L₂) hσ p q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s)
          ⊤ (p + 1) q β) =
      BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) ⊤ p q
        (delBundleAdj L₁ hσ p q β) :=
  delBundleAdj_mapHom (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) hσ p q β

/-- On top-holomorphic-degree `(d, q)`-forms (the canonical bundle twist `ω_M ⊗ L`), multiplying a
`D'`-harmonic form by a global holomorphic section `s ∈ H⁰(M, L^{⊗ m})` preserves
`D'`-harmonicity. -/
theorem delLaplacianBundle_mulNpowSectionHom_top_eq_zero [CompactSpace M] [T2Space M] [NeZero d]
    {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L) (m : ℕ)
    (s : HolomorphicSection (L.npow m)) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (q : ℕ) (α : BundleDolbeaultForm L ⊤ d q)
    (hα : delLaplacianBundle h hσ d q α = 0) :
    delLaplacianBundle (h.npow (m + 1)) hσ d q
      (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ d q α) =
      0 := by
  rcases d with _ | d'
  · exact (NeZero.ne 0 rfl).elim
  have hu : delLaplacian h hσ (d' + 1) q (KahlerBundleForm.ofForm α) = 0 :=
    KahlerBundleForm.ext (by rw [toForm_delLaplacian, KahlerBundleForm.toForm_ofForm, hα]; rfl)
  have hadj : delBundleAdj L hσ d' q α = 0 :=
    congrArg KahlerBundleForm.toForm
      ((delLaplacian_eq_zero_iff h hσ d' q (KahlerBundleForm.ofForm α)).mp hu).1
  have h1 : BundleDolbeaultForm.delBundle (h.npow (m + 1)) ⊤ d' q
      (delBundleAdj (L.npow (m + 1)) hσ d' q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
          ⊤ (d' + 1) q α)) = 0 :=
    (congrArg (BundleDolbeaultForm.delBundle (h.npow (m + 1)) ⊤ d' q)
      ((delBundleAdj_mulNpowSectionHom m s hσ d' q α).trans
        ((congrArg (BundleDolbeaultForm.mapHom
          (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ d' q) hadj).trans
          (LinearMap.map_zero _)))).trans (LinearMap.map_zero _)
  have h2 : delBundleAdj (L.npow (m + 1)) hσ (d' + 1) q
      (BundleDolbeaultForm.delBundle (h.npow (m + 1)) ⊤ (d' + 1) q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
          ⊤ (d' + 1) q α)) = 0 :=
    delBundleAdj_eq_zero_of_lt _ hσ (Or.inl (by omega)) _
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

/-- Pointwise Hermitian pairing of `s · α` and `s · β` scales by the local metric norm squared
`h_i(x)^m · ‖s_i(x)‖^2`. -/
theorem bundlePointwiseInner_mulNpowSectionHom_of_mem {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (m : ℕ) (s : HolomorphicSection (L.npow m))
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (α β : BundleDolbeaultForm L ⊤ p q) {i : L.ι} {x : M} (hi : x ∈ L.cover i) :
    bundlePointwiseInner (h.npow (m + 1)) hσ
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q α)
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q β) x =
      ((h.weight i ⟨x, hi⟩ ^ m * ‖s.sec i ⟨x, hi⟩‖ ^ 2 : ℝ) : ℂ) *
        bundlePointwiseInner h hσ α β x := by
  let μ := HolomorphicLineBundleHom.mulNpowSectionHom L m s
  let c : ℂ := s.sec i ⟨x, hi⟩
  let y : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  have hmap_pt : ∀ (γ : BundleDolbeaultForm L ⊤ p q),
      ((BundleDolbeaultForm.mapHom μ ⊤ p q γ).localForm i).1.1 y = (c • (γ.localForm i).1).1 y :=
    fun γ ↦ DFunLike.ext _ _ fun v ↦ by
      have hm := BundleDolbeaultForm.mapHom_apply_of_mem μ ⊤ p q γ i i y hi v
      rw [HolomorphicLineBundleHom.mulNpowSectionHom_map, L.cocycle_self i x hi, one_mul,
        s.eval_of_mem i hi] at hm
      exact hm
  have hL := bundlePointwiseInner_eq_of_mem (h.npow (m + 1)) hσ
    (BundleDolbeaultForm.mapHom μ ⊤ p q α) (BundleDolbeaultForm.mapHom μ ⊤ p q β) hi
  have hR := bundlePointwiseInner_eq_of_mem h hσ α β hi
  have hk : kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        ((BundleDolbeaultForm.mapHom μ ⊤ p q α).localForm i).1
        ((BundleDolbeaultForm.mapHom μ ⊤ p q β).localForm i).1 y =
      conj c * (c * kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        (α.localForm i).1 (β.localForm i).1 y) :=
    (kahlerPointwiseInner_congr_left (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (hmap_pt α)).trans <|
      (kahlerPointwiseInner_congr_right (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (hmap_pt β)).trans <|
      (kahlerPointwiseInner_smul_left (isKahler_restrict (⊤ ⊓ L.cover i) hσ) c _ _ y).trans <|
      congrArg (conj c * ·)
        (kahlerPointwiseInner_smul_right (isKahler_restrict (⊤ ⊓ L.cover i) hσ) c _ _ y)
  have hnorm : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hw : (((h.npow (m + 1)).weight i ⟨x, hi⟩ : ℝ) : ℂ) =
      ((h.weight i ⟨x, hi⟩ ^ m : ℝ) : ℂ) * ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) := by
    change ((h.weight i ⟨x, hi⟩ ^ (m + 1) : ℝ) : ℂ) = _
    rw [pow_succ, Complex.ofReal_mul]
  calc bundlePointwiseInner (h.npow (m + 1)) hσ
          (BundleDolbeaultForm.mapHom μ ⊤ p q α) (BundleDolbeaultForm.mapHom μ ⊤ p q β) x
      = (((h.npow (m + 1)).weight i ⟨x, hi⟩ : ℝ) : ℂ) *
          kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
            ((BundleDolbeaultForm.mapHom μ ⊤ p q α).localForm i).1
            ((BundleDolbeaultForm.mapHom μ ⊤ p q β).localForm i).1 y := hL
    _ = (((h.weight i ⟨x, hi⟩ ^ m : ℝ) : ℂ) * ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ)) *
          (conj c * (c * kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
            (α.localForm i).1 (β.localForm i).1 y)) := congrArg₂ (· * ·) hw hk
    _ = (((h.weight i ⟨x, hi⟩ ^ m : ℝ) : ℂ) * (conj c * c)) *
          (((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) *
            kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
              (α.localForm i).1 (β.localForm i).1 y) := by ring
    _ = ((h.weight i ⟨x, hi⟩ ^ m * ‖c‖ ^ 2 : ℝ) : ℂ) * bundlePointwiseInner h hσ α β x := by
          rw [hnorm, Complex.ofReal_mul, ← hR]

/-- Multiplication by a global holomorphic section `s ∈ H⁰(M, L^{⊗ m})` as a `ℂ`-linear map on
`KahlerBundleForm`. -/
def mulNpowSectionHomKahler {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
    (m : ℕ) (s : HolomorphicSection (L.npow m)) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] KahlerBundleForm (h.npow (m + 1)) hσ p q :=
  (KahlerBundleForm.toFormLinearEquiv.symm.toLinearMap.comp
    (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q)).comp
      KahlerBundleForm.toFormLinearEquiv.toLinearMap

/-- Unwrapping `mulNpowSectionHomKahler` recovers `BundleDolbeaultForm.mapHom`. -/
@[simp] theorem toForm_mulNpowSectionHomKahler {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (h : HermitianLineMetric L) (m : ℕ) (s : HolomorphicSection (L.npow m))
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (u : KahlerBundleForm h hσ p q) :
    (mulNpowSectionHomKahler h m s hσ p q u).toForm =
      BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
        ⊤ p q u.toForm := rfl

end SectionMultiplication

end AlgebraicGeometry.Kollar
