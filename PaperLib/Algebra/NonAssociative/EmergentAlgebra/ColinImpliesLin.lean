module

public import PaperLib.Algebra.NonAssociative.EmergentAlgebra.ConicalGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Co-Linear Implies Linear for Emergent Algebras

This file develops the infinitesimal emergent algebra of a co-linear (`IsCoLinear`) emergent
algebra and proves the rigidity theorems showing when right distributivity (`IsCoLinear`) implies
left distributivity (`IsLinear`) and mediality (`IsShuffle`).

## Main declarations

- `PaperLib.EmergentAlgebra.infDilOps`, `PaperLib.EmergentAlgebra.infDilOps_dil`,
  `PaperLib.EmergentAlgebra.infDilOps_invDil`: infinitesimal dilation operations
  `y ∘^e_a z := limSum abs e (e ∘_a z) (y ∘_a e)`.
- `PaperLib.EmergentAlgebra.tendstoLocallyUniformly_relDil_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.infDil_self`,
  `PaperLib.EmergentAlgebra.isCoLinear_infDil`: locally uniform convergence of `relDil a c e` to
  `infDilOps abs e` as `c → abs`, idempotence, and inherited co-linearity.
- `PaperLib.EmergentAlgebra.dil_right_base_eq_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.TangentGroup.of_dil_right_base_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.tangentGroup_mul_comm_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.limSum_comm_of_isCoLinear`: commutativity of the tangent conical group
  of any
  co-linear emergent algebra.
- `PaperLib.EmergentAlgebra.infDil_eq_conical_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.TangentGroup.of_infDil_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.isPreEmergentAlgebra_infDil`,
  `PaperLib.EmergentAlgebra.isLinear_infDil`,
  `PaperLib.EmergentAlgebra.isShuffle_infDil`, `PaperLib.EmergentAlgebra.isEmergentAlgebra_infDil`:
  identification
  of `infDilOps abs e` with the conical emergent algebra of the commutative tangent group.
- `PaperLib.EmergentAlgebra.IsScalarAdditive`, `PaperLib.EmergentAlgebra.isScalarAdditive_def`,
  `PaperLib.EmergentAlgebra.isScalarAdditive_iff`, `PaperLib.EmergentAlgebra.IsPowerScaling`,
  `PaperLib.EmergentAlgebra.isPowerScaling_def`, `PaperLib.EmergentAlgebra.isPowerScaling_iff`:
  scalar-additive
  and single-exponent power-scaling conditions over `({a : ℝ // 0 < a}, posRealAbs)`.
- `PaperLib.EmergentAlgebra.dil_right_base_eq_of_isCoLinear_of_isScalarAdditive`,
  `PaperLib.EmergentAlgebra.dil_eq_infDil_of_isCoLinear_of_isScalarAdditive`,
  `PaperLib.EmergentAlgebra.isLinear_of_isCoLinear_of_isScalarAdditive`,
  `PaperLib.EmergentAlgebra.isShuffle_of_isCoLinear_of_isScalarAdditive`: co-linearity implies
  linearity and
  mediality under scalar additivity.
- `PaperLib.EmergentAlgebra.rpowMulEquiv`, `PaperLib.EmergentAlgebra.rpowDilationOps`,
  `PaperLib.EmergentAlgebra.isPreEmergentAlgebra_rpowDilationOps`,
  `PaperLib.EmergentAlgebra.isEmergentAlgebra_rpowDilationOps`,
  `PaperLib.EmergentAlgebra.limSum_rpowDilationOps`,
  `PaperLib.EmergentAlgebra.isLinear_of_isCoLinear_of_isPowerScaling`,
  `PaperLib.EmergentAlgebra.isShuffle_of_isCoLinear_of_isPowerScaling`: power-law reparametrization
  of
  positive-real dilations and extension to single-exponent power scaling.
- `PaperLib.EmergentAlgebra.real_action_eq_rpow`,
  `PaperLib.EmergentAlgebra.isLinear_of_isCoLinear_of_tangent_real`,
  `PaperLib.EmergentAlgebra.isLinear_of_isCoLinear_real`: elementary Cauchy-exponent rigidity for
  pointwise conical actions on `Multiplicative ℝ` and unconditional `IsCoLinear → IsLinear ∧
  IsShuffle` when the tangent group is isomorphic to `(ℝ, +)`.
-/

public section

open Filter
open scoped Topology Uniformity

namespace PaperLib.EmergentAlgebra

open scoped IsAbsoluteFilter

/-! ### Infinitesimal Emergent Algebras and Commutativity of the Tangent Group -/

section Infinitesimal

private theorem tendstoLocallyUniformly_const
    {ι α β : Type*} [TopologicalSpace α] [UniformSpace β] (f : α → β) (p : Filter ι) :
    TendstoLocallyUniformly (fun (_ : ι) ↦ f) f p :=
  fun _ hu _ ↦ ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ _ _ ↦
    refl_mem_uniformity hu⟩

private theorem tendstoLocallyUniformly_comp_filter
    {ι ι' α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {q : Filter ι'} {φ : ι' → ι}
    (hF : TendstoLocallyUniformly F f p) (hφ : Filter.Tendsto φ q p) :
    TendstoLocallyUniformly (fun i x ↦ F (φ i) x) f q := by
  intro u hu x
  obtain ⟨t, ht, hev⟩ := hF u hu x
  exact ⟨t, ht, hφ.eventually hev⟩

/-- The **infinitesimal dilation operations** `infDilOps abs e` associated with an emergent
algebra at a base point `e : X`, given by `y ∘^e_a z := limSum abs e (e ∘_a z) (y ∘_a e)`.
Defined explicitly (not as a global `instance`) to avoid overlapping `DilationOps Γ X`
synthesis. -/
@[expose, instance_reducible]
noncomputable def infDilOps {Γ : Type*} [CommGroup Γ] (abs : Filter Γ)
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (e : X) : DilationOps Γ X where
  dil a y z := limSum abs e (DilationOps.dil a e z) (DilationOps.dil a y e)
  invDil a y z := limSum abs e (DilationOps.dil a⁻¹ e z) (DilationOps.dil a⁻¹ y e)

/-- Forward dilation in `PaperLib.EmergentAlgebra.infDilOps` evaluates to
`limSum abs e (DilationOps.dil a e z) (DilationOps.dil a y e)`. -/
@[simp]
theorem infDilOps_dil {Γ : Type*} [CommGroup Γ] (abs : Filter Γ)
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (e : X) (a : Γ) (y z : X) :
    @DilationOps.dil Γ X (infDilOps abs e) a y z =
      limSum abs e (DilationOps.dil a e z) (DilationOps.dil a y e) := by
  rfl

/-- Inverse dilation in `PaperLib.EmergentAlgebra.infDilOps` evaluates to
`limSum abs e (DilationOps.dil a⁻¹ e z) (DilationOps.dil a⁻¹ y e)`. -/
@[simp]
theorem infDilOps_invDil {Γ : Type*} [CommGroup Γ] (abs : Filter Γ)
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (e : X) (a : Γ) (y z : X) :
    @DilationOps.invDil Γ X (infDilOps abs e) a y z =
      limSum abs e (DilationOps.dil a⁻¹ e z) (DilationOps.dil a⁻¹ y e) := by
  rfl

private theorem continuous_infDil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (a : Γ) (e : X) :
    Continuous (fun p : X × X ↦ @DilationOps.dil Γ X (infDilOps abs e) a p.1 p.2) := by
  have hsum : Continuous (fun q : X × X ↦ limSum abs e q.1 q.2) :=
    (continuous_limSum (abs := abs)).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hdil : Continuous (fun p : X × X ↦ DilationOps.dil a p.1 p.2) :=
    IsEmergentAlgebra.continuous_dil (abs := abs) a
  have h1 : Continuous (fun p : X × X ↦ DilationOps.dil a e p.2) :=
    hdil.comp (continuous_const.prodMk continuous_snd)
  have h2 : Continuous (fun p : X × X ↦ DilationOps.dil a p.1 e) :=
    hdil.comp (continuous_fst.prodMk continuous_const)
  exact hsum.comp (h1.prodMk h2)

/-- In a co-linear emergent algebra (`IsCoLinear`), the relative dilation
`p ↦ relDil a c e p.1 p.2` converges locally uniformly on `X × X` to the infinitesimal dilation
`infDilOps abs e` as `c → abs`. -/
theorem tendstoLocallyUniformly_relDil_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (a : Γ) (e : X) :
    TendstoLocallyUniformly (fun c (p : X × X) ↦ relDil a c e p.1 p.2)
      (fun p : X × X ↦ @DilationOps.dil Γ X (infDilOps abs e) a p.1 p.2) abs := by
  have heq : (fun c (p : X × X) ↦ relDil a c e p.1 p.2) =
      fun c (p : X × X) ↦
        approxSum c e (DilationOps.dil a e p.2) (DilationOps.dil a p.1 (DilationOps.dil c e p.2)) :=
    funext fun c ↦ funext fun p ↦ relDil_eq_approxSum_of_isCoLinear hcolin c a e p.1 p.2
  rw [heq]
  have hdil_c :
      TendstoLocallyUniformly (fun c (p : X × X) ↦ DilationOps.dil c e p.2)
        (fun _ : X × X ↦ e) abs :=
    (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := abs)).comp
      (fun p : X × X ↦ (e, p.2)) (continuous_const.prodMk continuous_snd)
  have hpair :
      TendstoLocallyUniformly (fun c (p : X × X) ↦ (p.1, DilationOps.dil c e p.2))
        (fun p : X × X ↦ (p.1, e)) abs :=
    (tendstoLocallyUniformly_const Prod.fst abs).prodMk hdil_c
  have harg3 :
      TendstoLocallyUniformly
        (fun c (p : X × X) ↦ DilationOps.dil a p.1 (DilationOps.dil c e p.2))
        (fun p : X × X ↦ DilationOps.dil a p.1 e) abs :=
    continuous_comp_tendstoLocallyUniformly
      (IsEmergentAlgebra.continuous_dil (abs := abs) a) hpair
      (continuous_fst.prodMk continuous_const)
  have harg2 :
      TendstoLocallyUniformly (fun (_ : Γ) (p : X × X) ↦ DilationOps.dil a e p.2)
        (fun p : X × X ↦ DilationOps.dil a e p.2) abs :=
    tendstoLocallyUniformly_const _ abs
  have hG :
      TendstoLocallyUniformly
        (fun c (p : X × X) ↦
          (e, DilationOps.dil a e p.2, DilationOps.dil a p.1 (DilationOps.dil c e p.2)))
        (fun p : X × X ↦ (e, DilationOps.dil a e p.2, DilationOps.dil a p.1 e)) abs :=
    (tendstoLocallyUniformly_const (fun _ : X × X ↦ e) abs).prodMk (harg2.prodMk harg3)
  have hg : Continuous (fun p : X × X ↦ (e, DilationOps.dil a e p.2, DilationOps.dil a p.1 e)) :=
    continuous_const.prodMk
      (((IsEmergentAlgebra.continuous_dil (abs := abs) a).comp
        (continuous_const.prodMk continuous_snd)).prodMk
        ((IsEmergentAlgebra.continuous_dil (abs := abs) a).comp
          (continuous_fst.prodMk continuous_const)))
  exact tendstoLocallyUniformly_comp_tendstoLocallyUniformly
    (tendstoLocallyUniformly_approxSum (abs := abs)) (continuous_limSum (abs := abs)) hG hg

/-- Idempotence of the infinitesimal dilation `infDilOps abs e` in a co-linear emergent
algebra. -/
theorem infDil_self
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (y : X) :
    @DilationOps.dil Γ X (infDilOps abs e) a y y = y := by
  have hlim :
      Filter.Tendsto (fun c ↦ relDil a c e y y) abs
        (𝓝 (@DilationOps.dil Γ X (infDilOps abs e) a y y)) :=
    (tendstoLocallyUniformly_relDil_of_isCoLinear hcolin a e).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ (y, y))
  have hid : (fun c : Γ ↦ relDil a c e y y) = fun _ ↦ y := by
    funext c
    exact @dil_self Γ X _ (relDilOps c e) (isPreEmergentAlgebra_relDil c e) a y
  rw [hid] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The infinitesimal dilation `infDilOps abs e` inherits co-linearity (`IsCoLinear`) from
`hcolin : IsCoLinear Γ X`. -/
theorem isCoLinear_infDil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) :
    @IsCoLinear Γ X (infDilOps abs e) := by
  intro a b x y z
  have ht_ab :
      Filter.Tendsto (fun c ↦ relDil a c e x y) abs
        (𝓝 (@DilationOps.dil Γ X (infDilOps abs e) a x y)) :=
    (tendstoLocallyUniformly_relDil_of_isCoLinear hcolin a e).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ (x, y))
  have ht_xz :
      Filter.Tendsto (fun c ↦ relDil b c e x z) abs
        (𝓝 (@DilationOps.dil Γ X (infDilOps abs e) b x z)) :=
    (tendstoLocallyUniformly_relDil_of_isCoLinear hcolin b e).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ (x, z))
  have ht_yz :
      Filter.Tendsto (fun c ↦ relDil b c e y z) abs
        (𝓝 (@DilationOps.dil Γ X (infDilOps abs e) b y z)) :=
    (tendstoLocallyUniformly_relDil_of_isCoLinear hcolin b e).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ (y, z))
  have hlhs :
      Filter.Tendsto (fun c ↦ relDil b c e (relDil a c e x y) z) abs
        (𝓝 (@DilationOps.dil Γ X (infDilOps abs e) b
          (@DilationOps.dil Γ X (infDilOps abs e) a x y) z)) := by
    have hpair :
        Filter.Tendsto (fun c ↦ (c, (relDil a c e x y, z))) abs
          (abs ×ˢ 𝓝 (@DilationOps.dil Γ X (infDilOps abs e) a x y, z)) :=
      Filter.tendsto_id.prodMk (ht_ab.prodMk_nhds tendsto_const_nhds)
    exact (tendstoLocallyUniformly_tendsto_prod_nhds
      (tendstoLocallyUniformly_relDil_of_isCoLinear hcolin b e)
      (continuous_infDil b e).continuousAt).comp hpair
  have hrhs :
      Filter.Tendsto (fun c ↦ relDil a c e (relDil b c e x z) (relDil b c e y z)) abs
        (𝓝 (@DilationOps.dil Γ X (infDilOps abs e) a
          (@DilationOps.dil Γ X (infDilOps abs e) b x z)
          (@DilationOps.dil Γ X (infDilOps abs e) b y z))) := by
    have hpair :
        Filter.Tendsto (fun c ↦ (c, (relDil b c e x z, relDil b c e y z))) abs
          (abs ×ˢ 𝓝 (@DilationOps.dil Γ X (infDilOps abs e) b x z,
            @DilationOps.dil Γ X (infDilOps abs e) b y z)) :=
      Filter.tendsto_id.prodMk (ht_xz.prodMk_nhds ht_yz)
    exact (tendstoLocallyUniformly_tendsto_prod_nhds
      (tendstoLocallyUniformly_relDil_of_isCoLinear hcolin a e)
      (continuous_infDil a e).continuousAt).comp hpair
  have heq :
      (fun c ↦ relDil b c e (relDil a c e x y) z) =
        fun c ↦ relDil a c e (relDil b c e x z) (relDil b c e y z) := by
    funext c
    exact isCoLinear_relDil hcolin c e a b x y z
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- In a co-linear emergent algebra, `TangentGroup.of (DilationOps.dil a y e)` equals
`(a • TangentGroup.of y)⁻¹ * TangentGroup.of y`. -/
theorem TangentGroup.of_dil_right_base_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (y : X) :
    (TangentGroup.of (DilationOps.dil a y e) : TangentGroup Γ abs X e) =
      (a • TangentGroup.of y)⁻¹ * TangentGroup.of y := by
  have hid :
      (TangentGroup.of y : TangentGroup Γ abs X e) =
        (a • TangentGroup.of y) * TangentGroup.of (DilationOps.dil a y e) := by
    ext
    change y = limSum abs e (DilationOps.dil a e y) (DilationOps.dil a y e)
    exact (infDil_self (abs := abs) hcolin e a y).symm
  exact eq_inv_mul_of_mul_eq hid.symm

/-- In a co-linear emergent algebra, `DilationOps.dil a y e` is expressed in the tangent group at
`e` by `limSum abs e (limDiff abs e (DilationOps.dil a e y) e) y`. -/
theorem dil_right_base_eq_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (y : X) :
    DilationOps.dil a y e = limSum abs e (limDiff abs e (DilationOps.dil a e y) e) y :=
  congrArg TangentGroup.val
    (TangentGroup.of_dil_right_base_of_isCoLinear (abs := abs) hcolin e a y)

private theorem TangentGroup.of_infDil_eq
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (u v : TangentGroup Γ abs X e) :
    (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a u.val v.val) :
        TangentGroup Γ abs X e) =
      (a • v) * ((a • u)⁻¹ * u) := by
  have h1 :
      (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a u.val v.val) :
          TangentGroup Γ abs X e) =
        TangentGroup.of (DilationOps.dil a e v.val) *
          TangentGroup.of (DilationOps.dil a u.val e) := by
    ext
    rfl
  rw [h1, TangentGroup.of_dil_right_base_of_isCoLinear (abs := abs) hcolin e a u.val]
  rfl

/-- Co-linearity (`IsCoLinear`) of an emergent algebra forces its tangent conical group
`TangentGroup Γ abs X e` to be commutative. -/
theorem tangentGroup_mul_comm_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) :
    ∀ u v : TangentGroup Γ abs X e, u * v = v * u := by
  have hcolin_inf := isCoLinear_infDil (abs := abs) hcolin e
  have hinv_comm : ∀ g y : TangentGroup Γ abs X e, g * y⁻¹ = y⁻¹ * g := by
    intro g y
    have hstep : ∀ a : Γ,
        g * (y⁻¹ * (a • y)) = ((a • g) * y⁻¹ * (a • y)) * ((a • g)⁻¹ * g) := by
      intro a
      have hc := hcolin_inf a a⁻¹ e y.val (a • g).val
      have hof := congrArg (TangentGroup.of (Γ := Γ) (abs := abs) (e := e)) hc
      have hlhs :
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹
            (@DilationOps.dil Γ X (infDilOps abs e) a e y.val) (a • g).val) :
              TangentGroup Γ abs X e) = g * (y⁻¹ * (a • y)) := by
        have hy0 :
            (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a e y.val) :
                TangentGroup Γ abs X e) = a • y := by
          have h0 := TangentGroup.of_infDil_eq (abs := abs) hcolin e a
            (1 : TangentGroup Γ abs X e) y
          simpa only [TangentGroup.val_one, smul_one, inv_one, mul_one] using h0
        have h1 := TangentGroup.of_infDil_eq (abs := abs) hcolin e a⁻¹
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a e y.val)) (a • g)
        rw [TangentGroup.val_of] at h1
        rw [h1, hy0, inv_smul_smul, inv_smul_smul]
      have hrhs :
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a
            (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹ e (a • g).val)
            (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹ y.val (a • g).val)) :
              TangentGroup Γ abs X e) =
            ((a • g) * y⁻¹ * (a • y)) * ((a • g)⁻¹ * g) := by
        have hg0 :
            (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹ e (a • g).val) :
                TangentGroup Γ abs X e) = g := by
          have h0 := TangentGroup.of_infDil_eq (abs := abs) hcolin e a⁻¹
            (1 : TangentGroup Γ abs X e) (a • g)
          simpa only [TangentGroup.val_one, smul_one, inv_one, mul_one, inv_smul_smul] using h0
        have hyg :
            (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹ y.val (a • g).val) :
                TangentGroup Γ abs X e) = g * ((a⁻¹ • y)⁻¹ * y) := by
          have h0 := TangentGroup.of_infDil_eq (abs := abs) hcolin e a⁻¹ y (a • g)
          simpa only [TangentGroup.val_of, inv_smul_smul] using h0
        have h1 := TangentGroup.of_infDil_eq (abs := abs) hcolin e a
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹ e (a • g).val))
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a⁻¹ y.val (a • g).val))
        rw [TangentGroup.val_of, TangentGroup.val_of] at h1
        rw [h1, hg0, hyg]
        simp only [smul_mul', ← smul_inv', smul_inv_smul, mul_assoc]
      exact hlhs.symm.trans (hof.trans hrhs)
    have hsmul_y : Filter.Tendsto (fun a : Γ ↦ a • y) abs (𝓝 (1 : TangentGroup Γ abs X e)) :=
      IsConicalGroup.tendsto_smul_one (abs := abs) y
    have hsmul_g : Filter.Tendsto (fun a : Γ ↦ a • g) abs (𝓝 (1 : TangentGroup Γ abs X e)) :=
      IsConicalGroup.tendsto_smul_one (abs := abs) g
    have hlhs_lim :
        Filter.Tendsto (fun a : Γ ↦ g * (y⁻¹ * (a • y))) abs (𝓝 (g * y⁻¹)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hsmul_y)
    have hrhs_lim :
        Filter.Tendsto (fun a : Γ ↦ ((a • g) * y⁻¹ * (a • y)) * ((a • g)⁻¹ * g)) abs
          (𝓝 (y⁻¹ * g)) := by
      simpa only [one_mul, mul_one, inv_one] using
        ((hsmul_g.mul tendsto_const_nhds).mul hsmul_y).mul (hsmul_g.inv.mul tendsto_const_nhds)
    have heq :
        (fun a : Γ ↦ g * (y⁻¹ * (a • y))) =
          fun a : Γ ↦ ((a • g) * y⁻¹ * (a • y)) * ((a • g)⁻¹ * g) :=
      funext hstep
    rw [heq] at hlhs_lim
    exact tendsto_nhds_unique hlhs_lim hrhs_lim
  intro u v
  simpa only [inv_inv] using hinv_comm u v⁻¹

/-- Co-linearity (`IsCoLinear`) forces the limiting sum `limSum abs e` to be commutative. -/
theorem limSum_comm_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e x y : X) :
    limSum abs e x y = limSum abs e y x :=
  congrArg TangentGroup.val
    (tangentGroup_mul_comm_of_isCoLinear hcolin e (TangentGroup.of x) (TangentGroup.of y))

/-- In `TangentGroup Γ abs X e`, the infinitesimal dilation of a co-linear emergent algebra
agrees with the conical dilation `of y * a • ((of y)⁻¹ * of z)`. -/
theorem TangentGroup.of_infDil_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (y z : X) :
    (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a y z) :
        TangentGroup Γ abs X e) =
      TangentGroup.of y * a • ((TangentGroup.of y)⁻¹ * TangentGroup.of z) := by
  have h0 :=
    TangentGroup.of_infDil_eq (abs := abs) hcolin e a (TangentGroup.of y) (TangentGroup.of z)
  rw [TangentGroup.val_of, TangentGroup.val_of] at h0
  have hcomm := tangentGroup_mul_comm_of_isCoLinear (abs := abs) hcolin e
  calc
    (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a y z) :
        TangentGroup Γ abs X e)
        = (a • TangentGroup.of z) * ((a • TangentGroup.of y)⁻¹ * TangentGroup.of y) := h0
    _ = ((a • TangentGroup.of y)⁻¹ * TangentGroup.of y) * (a • TangentGroup.of z) :=
      hcomm _ _
    _ = TangentGroup.of y * (a • TangentGroup.of y)⁻¹ * (a • TangentGroup.of z) := by
      rw [hcomm (a • TangentGroup.of y)⁻¹ (TangentGroup.of y)]
    _ = TangentGroup.of y * (a • (TangentGroup.of y)⁻¹ * a • TangentGroup.of z) := by
      rw [smul_inv', mul_assoc]
    _ = TangentGroup.of y * a • ((TangentGroup.of y)⁻¹ * TangentGroup.of z) := by
      rw [← smul_mul']

/-- Under co-linearity, the infinitesimal dilation `infDilOps abs e` coincides with the canonical
conical dilation on the tangent group at `e`:
`infDil a y z = limSum abs e y (DilationOps.dil a e (limDiff abs e y z))`. -/
theorem infDil_eq_conical_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (y z : X) :
    @DilationOps.dil Γ X (infDilOps abs e) a y z =
      limSum abs e y (DilationOps.dil a e (limDiff abs e y z)) := by
  have h := congrArg TangentGroup.val
    (TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e a y z)
  simpa only [TangentGroup.val_of, TangentGroup.val_mul, TangentGroup.val_smul,
    TangentGroup.val_limDiff_eq] using h

private theorem TangentGroup.of_infInvDil_of_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (y z : X) :
    (TangentGroup.of (@DilationOps.invDil Γ X (infDilOps abs e) a y z) :
        TangentGroup Γ abs X e) =
      TangentGroup.of y * a⁻¹ • ((TangentGroup.of y)⁻¹ * TangentGroup.of z) :=
  TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e a⁻¹ y z

/-- The infinitesimal dilation operations `infDilOps abs e` form a pre-emergent algebra. -/
theorem isPreEmergentAlgebra_infDil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) :
    @IsPreEmergentAlgebra Γ X _ (infDilOps abs e) :=
  @IsPreEmergentAlgebra.of_act Γ X _ (infDilOps abs e)
    (fun a x ↦ infDil_self (abs := abs) hcolin e a x)
    (fun a b x y ↦ by
      have h :
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a x
              (@DilationOps.dil Γ X (infDilOps abs e) b x y)) : TangentGroup Γ abs X e) =
            TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) (a * b) x y) := by
        rw [TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e a,
          TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e b,
          TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e (a * b)]
        simp only [inv_mul_cancel_left, mul_smul]
      exact congrArg TangentGroup.val h)
    (fun x y ↦ by
      have h :
          (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) 1 x y) :
              TangentGroup Γ abs X e) =
            TangentGroup.of y := by
        rw [TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e 1]
        simp only [one_smul, mul_inv_cancel_left]
      exact congrArg TangentGroup.val h)
    (fun _ _ _ ↦ rfl)

/-- The infinitesimal dilation algebra `infDilOps abs e` satisfies left distributivity
(`IsLinear`). -/
theorem isLinear_infDil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) :
    @IsLinear Γ X (infDilOps abs e) := by
  intro a b x y z
  have hlin := @isLinear_conical Γ (TangentGroup Γ abs X e) _ _ _ a b
    (TangentGroup.of x) (TangentGroup.of y) (TangentGroup.of z)
  have hdil : ∀ (c : Γ) (u v : X),
      (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) c u v) :
          TangentGroup Γ abs X e) =
        @DilationOps.dil Γ (TangentGroup Γ abs X e)
          (conicalDilationOps Γ (TangentGroup Γ abs X e)) c
          (TangentGroup.of u) (TangentGroup.of v) :=
    fun c u v ↦ TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e c u v
  have h :
      (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a x
          (@DilationOps.dil Γ X (infDilOps abs e) b y z)) : TangentGroup Γ abs X e) =
        TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) b
          (@DilationOps.dil Γ X (infDilOps abs e) a x y)
          (@DilationOps.dil Γ X (infDilOps abs e) a x z)) := by
    simpa only [hdil, TangentGroup.of_val] using hlin
  exact congrArg TangentGroup.val h

/-- The infinitesimal dilation algebra `infDilOps abs e` satisfies mediality (`IsShuffle`). -/
theorem isShuffle_infDil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) :
    @IsShuffle Γ X (infDilOps abs e) := by
  have hshuf :
      @IsShuffle Γ (TangentGroup Γ abs X e)
        (conicalDilationOps Γ (TangentGroup Γ abs X e)) :=
    (conical_comm_iff_isShuffle
      (IsConicalGroup.isPointwiseConical (Γ := Γ) (abs := abs)
        (X := TangentGroup Γ abs X e))).mp (tangentGroup_mul_comm_of_isCoLinear hcolin e)
  intro a b x y u v
  have hdil : ∀ (c : Γ) (s t : X),
      (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) c s t) :
          TangentGroup Γ abs X e) =
        @DilationOps.dil Γ (TangentGroup Γ abs X e)
          (conicalDilationOps Γ (TangentGroup Γ abs X e)) c
          (TangentGroup.of s) (TangentGroup.of t) :=
    fun c s t ↦ TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e c s t
  have h :
      (TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) b
          (@DilationOps.dil Γ X (infDilOps abs e) a x y)
          (@DilationOps.dil Γ X (infDilOps abs e) a u v)) : TangentGroup Γ abs X e) =
        TangentGroup.of (@DilationOps.dil Γ X (infDilOps abs e) a
          (@DilationOps.dil Γ X (infDilOps abs e) b x u)
          (@DilationOps.dil Γ X (infDilOps abs e) b y v)) := by
    simpa only [hdil, TangentGroup.of_val] using
      hshuf a b (TangentGroup.of x) (TangentGroup.of y) (TangentGroup.of u) (TangentGroup.of v)
  exact congrArg TangentGroup.val h

private theorem approxDiff_infDil_eq
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (x y z : X) :
    @approxDiff Γ X (infDilOps abs e) a x y z =
      limSum abs e (limSum abs e x (limDiff abs e y z))
        (DilationOps.dil a e (limDiff abs e x y)) := by
  have hcomm := tangentGroup_mul_comm_of_isCoLinear (abs := abs) hcolin e
  have h :
      (TangentGroup.of (@approxDiff Γ X (infDilOps abs e) a x y z) :
          TangentGroup Γ abs X e) =
        TangentGroup.of
          (limSum abs e (limSum abs e x (limDiff abs e y z))
            (DilationOps.dil a e (limDiff abs e x y))) := by
    rw [@approxDiff_def Γ X (infDilOps abs e),
      TangentGroup.of_infInvDil_of_isCoLinear (abs := abs) hcolin e,
      TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e,
      TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e]
    let ofX (u : X) : TangentGroup Γ abs X e := TangentGroup.of u
    have h1 :
        (ofX x * a • ((ofX x)⁻¹ * ofX y))⁻¹ * (ofX x * a • ((ofX x)⁻¹ * ofX z)) =
          a • ((ofX y)⁻¹ * ofX z) := by
      rw [mul_inv_rev, ← smul_inv', mul_inv_rev, inv_inv]
      calc
        a • ((ofX y)⁻¹ * ofX x) * (ofX x)⁻¹ * (ofX x * a • ((ofX x)⁻¹ * ofX z))
            = a • ((ofX y)⁻¹ * ofX x) *
                ((ofX x)⁻¹ * ofX x * a • ((ofX x)⁻¹ * ofX z)) := by
            simp only [mul_assoc]
        _ = a • ((ofX y)⁻¹ * ofX x) * a • ((ofX x)⁻¹ * ofX z) := by
            rw [inv_mul_cancel, one_mul]
        _ = a • ((ofX y)⁻¹ * ofX x * ((ofX x)⁻¹ * ofX z)) := (smul_mul' a _ _).symm
        _ = a • ((ofX y)⁻¹ * ofX z) := by rw [mul_assoc, mul_inv_cancel_left]
    rw [h1, inv_smul_smul, mul_assoc]
    rw [hcomm (a • ((ofX x)⁻¹ * ofX y)) ((ofX y)⁻¹ * ofX z), ← mul_assoc]
    have hdiff (u v : X) : ((ofX u)⁻¹ * ofX v) = ofX (limDiff abs e u v) := by
      ext
      exact (TangentGroup.val_limDiff_eq e u v).symm
    rw [hdiff y z, hdiff x y]
    rfl
  exact congrArg TangentGroup.val h

private theorem approxSum_infDil_eq
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) (a : Γ) (x y z : X) :
    @approxSum Γ X (infDilOps abs e) a x y z =
      limSum abs e (limSum abs e y (limDiff abs e x z))
        (DilationOps.dil a e (limDiff abs e y x)) := by
  have hcomm := tangentGroup_mul_comm_of_isCoLinear (abs := abs) hcolin e
  have h :
      (TangentGroup.of (@approxSum Γ X (infDilOps abs e) a x y z) :
          TangentGroup Γ abs X e) =
        TangentGroup.of
          (limSum abs e (limSum abs e y (limDiff abs e x z))
            (DilationOps.dil a e (limDiff abs e y x))) := by
    rw [@approxSum_def Γ X (infDilOps abs e),
      TangentGroup.of_infInvDil_of_isCoLinear (abs := abs) hcolin e,
      TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e,
      TangentGroup.of_infDil_of_isCoLinear (abs := abs) hcolin e]
    let ofX (u : X) : TangentGroup Γ abs X e := TangentGroup.of u
    have hinner :
        (ofX x)⁻¹ *
            (ofX x * a • ((ofX x)⁻¹ * ofX y) *
              a • ((ofX x * a • ((ofX x)⁻¹ * ofX y))⁻¹ * ofX z)) =
          a • ((ofX x)⁻¹ * ofX y *
            (a • ((ofX y)⁻¹ * ofX x) * ((ofX x)⁻¹ * ofX z))) := by
      have hinv :
          (ofX x * a • ((ofX x)⁻¹ * ofX y))⁻¹ * ofX z =
            a • ((ofX y)⁻¹ * ofX x) * ((ofX x)⁻¹ * ofX z) := by
        rw [mul_inv_rev, ← smul_inv', mul_inv_rev, inv_inv, mul_assoc]
      rw [hinv, ← mul_assoc, inv_mul_cancel_left, ← smul_mul']
    rw [hinner, inv_smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left, mul_assoc]
    rw [hcomm (a • ((ofX y)⁻¹ * ofX x)) ((ofX x)⁻¹ * ofX z), ← mul_assoc]
    have hdiff (u v : X) : ((ofX u)⁻¹ * ofX v) = ofX (limDiff abs e u v) := by
      ext
      exact (TangentGroup.val_limDiff_eq e u v).symm
    rw [hdiff x z, hdiff y x]
    rfl
  exact congrArg TangentGroup.val h

/-- In a co-linear emergent algebra, the infinitesimal dilation operations `infDilOps abs e`
form an emergent algebra over `(Γ, abs)` with respect to the existing uniformity on `X`. -/
theorem isEmergentAlgebra_infDil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (hcolin : IsCoLinear Γ X) (e : X) :
    @IsEmergentAlgebra Γ _ abs X _ (infDilOps abs e) := by
  have hsum_cont : Continuous (fun q : X × X ↦ limSum abs e q.1 q.2) :=
    (continuous_limSum (abs := abs)).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hdiff_cont : Continuous (fun q : X × X ↦ limDiff abs e q.1 q.2) :=
    (continuous_limDiff (abs := abs)).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  refine @IsEmergentAlgebra.mk Γ _ abs X _ (infDilOps abs e)
    (isPreEmergentAlgebra_infDil hcolin e) (fun a ↦ continuous_infDil (abs := abs) a e) ?_ ?_ ?_
  · have hdil1 :
        TendstoLocallyUniformly (fun a (p : X × X) ↦ DilationOps.dil a e p.2)
          (fun _ : X × X ↦ e) abs :=
      (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := abs)).comp
        (fun p : X × X ↦ (e, p.2)) (continuous_const.prodMk continuous_snd)
    have hdil2 :
        TendstoLocallyUniformly (fun a (p : X × X) ↦ DilationOps.dil a p.1 e)
          (Prod.fst : X × X → X) abs :=
      (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := abs)).comp
        (fun p : X × X ↦ (p.1, e)) (continuous_fst.prodMk continuous_const)
    have hcomp := continuous_comp_tendstoLocallyUniformly hsum_cont (hdil1.prodMk hdil2)
      (continuous_const.prodMk continuous_fst)
    exact hcomp.congr_right fun p ↦ limSum_left_id e p.1
  · refine ⟨fun p : X × X × X ↦ limSum abs e p.1 (limDiff abs e p.2.1 p.2.2), ?_⟩
    have hbase : Continuous (fun p : X × X × X ↦ limSum abs e p.1 (limDiff abs e p.2.1 p.2.2)) :=
      hsum_cont.comp (continuous_fst.prodMk (hdiff_cont.comp continuous_snd))
    have herr :
        TendstoLocallyUniformly
          (fun a (p : X × X × X) ↦ DilationOps.dil a e (limDiff abs e p.1 p.2.1))
          (fun _ : X × X × X ↦ e) abs :=
      (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := abs)).comp
        (fun p : X × X × X ↦ (e, limDiff abs e p.1 p.2.1))
        (continuous_const.prodMk
          (hdiff_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
    have hcomp := continuous_comp_tendstoLocallyUniformly hsum_cont
      ((tendstoLocallyUniformly_const _ abs).prodMk herr) (hbase.prodMk continuous_const)
    have heq_f :
        (fun a (p : X × X × X) ↦
            limSum abs e (limSum abs e p.1 (limDiff abs e p.2.1 p.2.2))
              (DilationOps.dil a e (limDiff abs e p.1 p.2.1))) =
          fun a (p : X × X × X) ↦ @approxDiff Γ X (infDilOps abs e) a p.1 p.2.1 p.2.2 :=
      funext fun a ↦ funext fun p ↦ (approxDiff_infDil_eq hcolin e a p.1 p.2.1 p.2.2).symm
    rw [heq_f] at hcomp
    exact hcomp.congr_right fun p ↦ limSum_right_id e _
  · refine ⟨fun p : X × X × X ↦ limSum abs e p.2.1 (limDiff abs e p.1 p.2.2), ?_⟩
    have hbase :
        Continuous (fun p : X × X × X ↦ limSum abs e p.2.1 (limDiff abs e p.1 p.2.2)) :=
      hsum_cont.comp ((continuous_fst.comp continuous_snd).prodMk
        (hdiff_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have herr :
        TendstoLocallyUniformly
          (fun a (p : X × X × X) ↦ DilationOps.dil a e (limDiff abs e p.2.1 p.1))
          (fun _ : X × X × X ↦ e) abs :=
      (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := abs)).comp
        (fun p : X × X × X ↦ (e, limDiff abs e p.2.1 p.1))
        (continuous_const.prodMk
          (hdiff_cont.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)))
    have hcomp := continuous_comp_tendstoLocallyUniformly hsum_cont
      ((tendstoLocallyUniformly_const _ abs).prodMk herr) (hbase.prodMk continuous_const)
    have heq_f :
        (fun a (p : X × X × X) ↦
            limSum abs e (limSum abs e p.2.1 (limDiff abs e p.1 p.2.2))
              (DilationOps.dil a e (limDiff abs e p.2.1 p.1))) =
          fun a (p : X × X × X) ↦ @approxSum Γ X (infDilOps abs e) a p.1 p.2.1 p.2.2 :=
      funext fun a ↦ funext fun p ↦ (approxSum_infDil_eq hcolin e a p.1 p.2.1 p.2.2).symm
    rw [heq_f] at hcomp
    exact hcomp.congr_right fun p ↦ limSum_right_id e _

end Infinitesimal

/-! ### Scalar Additivity and Power Scaling over Positive Reals -/

section ScalarAdditivity

/-- An emergent algebra over `({a : ℝ // 0 < a}, posRealAbs)` is **scalar-additive** at `e`
if scalar dilation at `e` turns tangent multiplication `limSum posRealAbs e` into addition of
positive real scalars. -/
def IsScalarAdditive {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (e : X) : Prop :=
  ∀ (a b : {r : ℝ // 0 < r}) (y : X),
    limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
      DilationOps.dil (⟨(a : ℝ) + (b : ℝ), add_pos a.2 b.2⟩ : {r : ℝ // 0 < r}) e y

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsScalarAdditive`. -/
theorem isScalarAdditive_def {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (e : X) :
    IsScalarAdditive e =
      (∀ (a b : {r : ℝ // 0 < r}) (y : X),
        limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
          DilationOps.dil (⟨(a : ℝ) + (b : ℝ), add_pos a.2 b.2⟩ : {r : ℝ // 0 < r}) e y) := by
  rfl

/-- Characterization of `PaperLib.EmergentAlgebra.IsScalarAdditive`. -/
theorem isScalarAdditive_iff {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (e : X) :
    IsScalarAdditive e ↔
      ∀ (a b : {r : ℝ // 0 < r}) (y : X),
        limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
          DilationOps.dil (⟨(a : ℝ) + (b : ℝ), add_pos a.2 b.2⟩ : {r : ℝ // 0 < r}) e y :=
  Iff.rfl

/-- An emergent algebra over `({a : ℝ // 0 < a}, posRealAbs)` satisfies **single-exponent power
scaling** at `e` if there exists `p > 0` such that
`(a •_e y) * (b •_e y) = (a^p + b^p)^(1/p) •_e y` in the tangent group at `e`. -/
def IsPowerScaling {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (e : X) : Prop :=
  ∃ p : ℝ, 0 < p ∧
    ∀ (a b : {r : ℝ // 0 < r}) (y : X),
      limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
        DilationOps.dil
          (⟨((a : ℝ) ^ p + (b : ℝ) ^ p) ^ (1 / p),
            Real.rpow_pos_of_pos
              (add_pos (Real.rpow_pos_of_pos a.2 p) (Real.rpow_pos_of_pos b.2 p)) _⟩ :
            {r : ℝ // 0 < r}) e y

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsPowerScaling`. -/
theorem isPowerScaling_def {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (e : X) :
    IsPowerScaling e =
      (∃ p : ℝ, 0 < p ∧
        ∀ (a b : {r : ℝ // 0 < r}) (y : X),
          limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
            DilationOps.dil
              (⟨((a : ℝ) ^ p + (b : ℝ) ^ p) ^ (1 / p),
                Real.rpow_pos_of_pos
                  (add_pos (Real.rpow_pos_of_pos a.2 p) (Real.rpow_pos_of_pos b.2 p)) _⟩ :
                {r : ℝ // 0 < r}) e y) := by
  rfl

/-- Characterization of `PaperLib.EmergentAlgebra.IsPowerScaling`. -/
theorem isPowerScaling_iff {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (e : X) :
    IsPowerScaling e ↔
      ∃ p : ℝ, 0 < p ∧
        ∀ (a b : {r : ℝ // 0 < r}) (y : X),
          limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
            DilationOps.dil
              (⟨((a : ℝ) ^ p + (b : ℝ) ^ p) ^ (1 / p),
                Real.rpow_pos_of_pos
                  (add_pos (Real.rpow_pos_of_pos a.2 p) (Real.rpow_pos_of_pos b.2 p)) _⟩ :
                {r : ℝ // 0 < r}) e y :=
  Iff.rfl

/-- Scalar additivity is the `p = 1` case of single-exponent power scaling. -/
theorem IsScalarAdditive.isPowerScaling {X : Type*} [UniformSpace X]
    [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] {e : X} (hadd : IsScalarAdditive e) :
    IsPowerScaling e :=
  ⟨1, zero_lt_one, fun a b y ↦ by
    simpa only [Real.rpow_one, div_one] using (isScalarAdditive_iff e).mp hadd a b y⟩

/-- Under co-linearity and scalar additivity at `e`, `DilationOps.dil a y e` equals
`DilationOps.dil ⟨1 - a, _⟩ e y` whenever `0 < a < 1`. -/
theorem dil_right_base_eq_of_isCoLinear_of_isScalarAdditive
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X} (hadd : IsScalarAdditive e)
    (a : {r : ℝ // 0 < r}) (ha : (a : ℝ) < 1) (y : X) :
    DilationOps.dil a y e =
      DilationOps.dil (⟨1 - (a : ℝ), sub_pos.mpr ha⟩ : {r : ℝ // 0 < r}) e y := by
  let c : {r : ℝ // 0 < r} := ⟨1 - (a : ℝ), sub_pos.mpr ha⟩
  have hsum_one :
      (a • (TangentGroup.of y : TangentGroup {r : ℝ // 0 < r} posRealAbs X e)) *
          (c • TangentGroup.of y) =
        TangentGroup.of y := by
    ext
    change limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil c e y) = y
    rw [(isScalarAdditive_iff e).mp hadd a c y]
    have h1 : (⟨(a : ℝ) + (c : ℝ), add_pos a.2 c.2⟩ : {r : ℝ // 0 < r}) = 1 :=
      Subtype.ext (by dsimp [c]; ring)
    rw [h1, dil_one]
  have htg := TangentGroup.of_dil_right_base_of_isCoLinear (abs := posRealAbs) hcolin e a y
  have heq :
      (TangentGroup.of (DilationOps.dil a y e) :
          TangentGroup {r : ℝ // 0 < r} posRealAbs X e) =
        c • TangentGroup.of y :=
    htg.trans (eq_inv_mul_of_mul_eq hsum_one).symm
  exact congrArg TangentGroup.val heq

/-- Under co-linearity and scalar additivity at `e`, the original dilation coincides everywhere
with the infinitesimal dilation `infDilOps posRealAbs e`. -/
theorem dil_eq_infDil_of_isCoLinear_of_isScalarAdditive
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X} (hadd : IsScalarAdditive e)
    (b : {r : ℝ // 0 < r}) (x y : X) :
    DilationOps.dil b x y =
      @DilationOps.dil {r : ℝ // 0 < r} X (infDilOps posRealAbs e) b x y := by
  have hev : ∀ᶠ c : {r : ℝ // 0 < r} in posRealAbs,
      relDil b c e x y = DilationOps.dil b x y := by
    refine (eventually_lt_posRealAbs zero_lt_one).mono fun c hc ↦ ?_
    let a : {r : ℝ // 0 < r} := ⟨1 - (c : ℝ), sub_pos.mpr hc⟩
    have ha : (a : ℝ) < 1 := sub_lt_self 1 c.2
    have hca : (⟨1 - (a : ℝ), sub_pos.mpr ha⟩ : {r : ℝ // 0 < r}) = c :=
      Subtype.ext (by dsimp [a]; ring)
    have hco := hcolin b a x y e
    rw [dil_right_base_eq_of_isCoLinear_of_isScalarAdditive hcolin hadd a ha,
      dil_right_base_eq_of_isCoLinear_of_isScalarAdditive hcolin hadd a ha,
      dil_right_base_eq_of_isCoLinear_of_isScalarAdditive hcolin hadd a ha, hca] at hco
    rw [relDil_def, ← hco, invDil_dil]
  have hlim :
      Filter.Tendsto (fun c ↦ relDil b c e x y) posRealAbs
        (𝓝 (@DilationOps.dil {r : ℝ // 0 < r} X (infDilOps posRealAbs e) b x y)) :=
    (tendstoLocallyUniformly_relDil_of_isCoLinear (abs := posRealAbs)
      hcolin b e).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ (x, y))
  have hconst : Filter.Tendsto (fun c ↦ relDil b c e x y) posRealAbs (𝓝 (DilationOps.dil b x y)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hconst hlim

/-- A co-linear emergent algebra over `({r : ℝ // 0 < r}, posRealAbs)` satisfying scalar
additivity at some base point `e` is linear (`IsLinear`). -/
theorem isLinear_of_isCoLinear_of_isScalarAdditive
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X} (hadd : IsScalarAdditive e) :
    IsLinear {r : ℝ // 0 < r} X := by
  intro a b x y z
  simp only [dil_eq_infDil_of_isCoLinear_of_isScalarAdditive hcolin hadd]
  exact isLinear_infDil (abs := posRealAbs) hcolin e a b x y z

/-- A co-linear emergent algebra over `({r : ℝ // 0 < r}, posRealAbs)` satisfying scalar
additivity at some base point `e` satisfies mediality (`IsShuffle`). -/
theorem isShuffle_of_isCoLinear_of_isScalarAdditive
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X} (hadd : IsScalarAdditive e) :
    IsShuffle {r : ℝ // 0 < r} X := by
  intro a b x y u v
  simp only [dil_eq_infDil_of_isCoLinear_of_isScalarAdditive hcolin hadd]
  exact isShuffle_infDil (abs := posRealAbs) hcolin e a b x y u v

end ScalarAdditivity

/-! ### Power-Law Reparametrization and Power-Scaling Rigidity -/

section PowerScaling

/-- The continuous multiplicative group automorphism `a ↦ a ^ q` on `{a : ℝ // 0 < a}` for
`0 < q`. -/
noncomputable def rpowMulEquiv (q : ℝ) (hq : 0 < q) :
    {a : ℝ // 0 < a} ≃* {a : ℝ // 0 < a} where
  toFun a := ⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩
  invFun a := ⟨(a : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos a.2 q⁻¹⟩
  left_inv a := by
    ext
    dsimp
    rw [← Real.rpow_mul a.2.le, mul_inv_cancel₀ hq.ne', Real.rpow_one]
  right_inv a := by
    ext
    dsimp
    rw [← Real.rpow_mul a.2.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  map_mul' a b := by
    ext
    exact Real.mul_rpow a.2.le b.2.le

/-- Evaluation of `PaperLib.EmergentAlgebra.rpowMulEquiv`. -/
@[simp]
theorem rpowMulEquiv_apply (q : ℝ) (hq : 0 < q) (a : {r : ℝ // 0 < r}) :
    (rpowMulEquiv q hq a : ℝ) = (a : ℝ) ^ q := by
  rfl

/-- Evaluation of the inverse of `PaperLib.EmergentAlgebra.rpowMulEquiv`. -/
@[simp]
theorem rpowMulEquiv_symm_apply (q : ℝ) (hq : 0 < q) (a : {r : ℝ // 0 < r}) :
    ((rpowMulEquiv q hq).symm a : ℝ) = (a : ℝ) ^ q⁻¹ := by
  rfl

/-- Continuity of `PaperLib.EmergentAlgebra.rpowMulEquiv q hq`. -/
@[continuity, fun_prop]
theorem continuous_rpowMulEquiv (q : ℝ) (hq : 0 < q) : Continuous (rpowMulEquiv q hq) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun a ↦ ?_) _
  exact (Real.continuousAt_rpow_const (a : ℝ) q (Or.inl a.2.ne')).comp
    continuous_subtype_val.continuousAt

/-- Continuity of the inverse of `PaperLib.EmergentAlgebra.rpowMulEquiv q hq`. -/
@[continuity, fun_prop]
theorem continuous_rpowMulEquiv_symm (q : ℝ) (hq : 0 < q) :
    Continuous (rpowMulEquiv q hq).symm := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun a ↦ ?_) _
  exact (Real.continuousAt_rpow_const (a : ℝ) q⁻¹ (Or.inl a.2.ne')).comp
    continuous_subtype_val.continuousAt

/-- For `0 < q`, `PaperLib.EmergentAlgebra.rpowMulEquiv q hq` maps `posRealAbs` into
`posRealAbs`. -/
theorem tendsto_rpowMulEquiv_posRealAbs (q : ℝ) (hq : 0 < q) :
    Filter.Tendsto (rpowMulEquiv q hq) posRealAbs posRealAbs := by
  rw [tendsto_posRealAbs_iff]
  intro δ hδ
  refine (eventually_lt_posRealAbs (Real.rpow_pos_of_pos hδ q⁻¹)).mono fun a ha ↦ ?_
  rw [rpowMulEquiv_apply]
  have hlt : (a : ℝ) ^ q < (δ ^ q⁻¹) ^ q :=
    (Real.rpow_lt_rpow_iff a.2.le (Real.rpow_pos_of_pos hδ q⁻¹).le hq).mpr ha
  rwa [← Real.rpow_mul hδ.le, inv_mul_cancel₀ hq.ne', Real.rpow_one] at hlt

/-- For `0 < q`, `PaperLib.EmergentAlgebra.rpowMulEquiv q hq` preserves `posRealAbs` strictly. -/
theorem map_rpowMulEquiv_posRealAbs (q : ℝ) (hq : 0 < q) :
    Filter.map (rpowMulEquiv q hq) posRealAbs = posRealAbs := by
  refine le_antisymm (tendsto_rpowMulEquiv_posRealAbs q hq) ?_
  have hsymm : Filter.Tendsto (rpowMulEquiv q hq).symm posRealAbs posRealAbs :=
    tendsto_rpowMulEquiv_posRealAbs q⁻¹ (inv_pos.mpr hq)
  have hid : Filter.map (rpowMulEquiv q hq) (Filter.map (rpowMulEquiv q hq).symm posRealAbs) =
      posRealAbs := by
    rw [Filter.map_map]
    simp
  calc
    posRealAbs = Filter.map (rpowMulEquiv q hq) (Filter.map (rpowMulEquiv q hq).symm posRealAbs) :=
      hid.symm
    _ ≤ Filter.map (rpowMulEquiv q hq) posRealAbs := Filter.map_mono hsymm

/-- Reparametrized dilation operations `a ↦ dil ⟨(a : ℝ) ^ q, _⟩` over `{a : ℝ // 0 < a}`.
Defined explicitly (not as a global `instance`) to avoid overlapping `DilationOps` synthesis. -/
@[expose, instance_reducible]
noncomputable def rpowDilationOps {X : Type*} [DilationOps {a : ℝ // 0 < a} X] (q : ℝ) :
    DilationOps {a : ℝ // 0 < a} X where
  dil a x y := DilationOps.dil (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r}) x y
  invDil a x y :=
    DilationOps.invDil (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r}) x y

/-- Forward dilation in `PaperLib.EmergentAlgebra.rpowDilationOps q`. -/
@[simp]
theorem rpowDilationOps_dil {X : Type*} [DilationOps {a : ℝ // 0 < a} X] (q : ℝ)
    (a : {r : ℝ // 0 < r}) (x y : X) :
    @DilationOps.dil {r : ℝ // 0 < r} X (rpowDilationOps q) a x y =
      DilationOps.dil (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r}) x y := by
  rfl

/-- Inverse dilation in `PaperLib.EmergentAlgebra.rpowDilationOps q`. -/
@[simp]
theorem rpowDilationOps_invDil {X : Type*} [DilationOps {a : ℝ // 0 < a} X] (q : ℝ)
    (a : {r : ℝ // 0 < r}) (x y : X) :
    @DilationOps.invDil {r : ℝ // 0 < r} X (rpowDilationOps q) a x y =
      DilationOps.invDil (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r}) x y := by
  rfl

/-- Power-law reparametrization `rpowDilationOps q` preserves `IsPreEmergentAlgebra`. -/
theorem isPreEmergentAlgebra_rpowDilationOps
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X]
    [IsPreEmergentAlgebra {a : ℝ // 0 < a} X] (q : ℝ) :
    @IsPreEmergentAlgebra {a : ℝ // 0 < a} X _ (rpowDilationOps q) :=
  @IsPreEmergentAlgebra.of_act {a : ℝ // 0 < a} X _ (rpowDilationOps q)
    (fun a x ↦ by
      simp only [rpowDilationOps_dil, dil_self])
    (fun a b x y ↦ by
      simp only [rpowDilationOps_dil, dil_dil]
      congr 1
      ext
      exact (Real.mul_rpow a.2.le b.2.le).symm)
    (fun x y ↦ by
      simp only [rpowDilationOps_dil]
      have h1 : (⟨((1 : {r : ℝ // 0 < r}) : ℝ) ^ q,
          Real.rpow_pos_of_pos (1 : {r : ℝ // 0 < r}).2 q⟩ : {r : ℝ // 0 < r}) = 1 :=
        Subtype.ext (by simp [Real.one_rpow])
      rw [h1, dil_one])
    (fun a x y ↦ by
      simp only [rpowDilationOps_dil, rpowDilationOps_invDil]
      have hinv : (⟨((a⁻¹ : {r : ℝ // 0 < r}) : ℝ) ^ q,
          Real.rpow_pos_of_pos a⁻¹.2 q⟩ : {r : ℝ // 0 < r}) =
          (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r})⁻¹ :=
        Subtype.ext (Real.inv_rpow a.2.le q)
      rw [hinv, dil_inv])

/-- Power-law reparametrization `rpowDilationOps q` preserves `IsCoLinear`. -/
theorem isCoLinear_rpowDilationOps
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X]
    (hcolin : IsCoLinear {a : ℝ // 0 < a} X) (q : ℝ) :
    @IsCoLinear {a : ℝ // 0 < a} X (rpowDilationOps q) := by
  intro a b x y z
  simpa only [rpowDilationOps_dil] using hcolin
    (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r})
    (⟨(b : ℝ) ^ q, Real.rpow_pos_of_pos b.2 q⟩ : {r : ℝ // 0 < r}) x y z

private theorem rpow_inv_rpow_eq {q : ℝ} (hq : q ≠ 0) (a : {r : ℝ // 0 < r}) :
    (⟨((⟨(a : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos a.2 q⁻¹⟩ : {r : ℝ // 0 < r}) : ℝ) ^ q,
        Real.rpow_pos_of_pos (Real.rpow_pos_of_pos a.2 q⁻¹) q⟩ : {r : ℝ // 0 < r}) = a := by
  ext
  dsimp
  rw [← Real.rpow_mul a.2.le, inv_mul_cancel₀ hq, Real.rpow_one]

/-- Equivalence of `IsCoLinear` under nonzero power-law reparametrization `rpowDilationOps q`. -/
theorem isCoLinear_rpowDilationOps_iff
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X] {q : ℝ} (hq : q ≠ 0) :
    @IsCoLinear {a : ℝ // 0 < a} X (rpowDilationOps q) ↔ IsCoLinear {a : ℝ // 0 < a} X := by
  refine ⟨fun h a b x y z ↦ ?_, fun h ↦ isCoLinear_rpowDilationOps h q⟩
  have h' := h ⟨(a : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos a.2 q⁻¹⟩
    ⟨(b : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos b.2 q⁻¹⟩ x y z
  simpa only [rpowDilationOps_dil, rpow_inv_rpow_eq hq] using h'

/-- Power-law reparametrization `rpowDilationOps q` preserves `IsLinear`. -/
theorem isLinear_rpowDilationOps
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X]
    (hlin : IsLinear {a : ℝ // 0 < a} X) (q : ℝ) :
    @IsLinear {a : ℝ // 0 < a} X (rpowDilationOps q) := by
  intro a b x y z
  simpa only [rpowDilationOps_dil] using hlin
    (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r})
    (⟨(b : ℝ) ^ q, Real.rpow_pos_of_pos b.2 q⟩ : {r : ℝ // 0 < r}) x y z

/-- Equivalence of `IsLinear` under nonzero power-law reparametrization `rpowDilationOps q`. -/
theorem isLinear_rpowDilationOps_iff
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X] {q : ℝ} (hq : q ≠ 0) :
    @IsLinear {a : ℝ // 0 < a} X (rpowDilationOps q) ↔ IsLinear {a : ℝ // 0 < a} X := by
  refine ⟨fun h a b x y z ↦ ?_, fun h ↦ isLinear_rpowDilationOps h q⟩
  have h' := h ⟨(a : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos a.2 q⁻¹⟩
    ⟨(b : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos b.2 q⁻¹⟩ x y z
  simpa only [rpowDilationOps_dil, rpow_inv_rpow_eq hq] using h'

/-- Power-law reparametrization `rpowDilationOps q` preserves `IsShuffle`. -/
theorem isShuffle_rpowDilationOps
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X]
    (hshuf : IsShuffle {a : ℝ // 0 < a} X) (q : ℝ) :
    @IsShuffle {a : ℝ // 0 < a} X (rpowDilationOps q) := by
  intro a b x y u v
  simpa only [rpowDilationOps_dil] using hshuf
    (⟨(a : ℝ) ^ q, Real.rpow_pos_of_pos a.2 q⟩ : {r : ℝ // 0 < r})
    (⟨(b : ℝ) ^ q, Real.rpow_pos_of_pos b.2 q⟩ : {r : ℝ // 0 < r}) x y u v

/-- Equivalence of `IsShuffle` under nonzero power-law reparametrization `rpowDilationOps q`. -/
theorem isShuffle_rpowDilationOps_iff
    {X : Type*} [DilationOps {a : ℝ // 0 < a} X] {q : ℝ} (hq : q ≠ 0) :
    @IsShuffle {a : ℝ // 0 < a} X (rpowDilationOps q) ↔ IsShuffle {a : ℝ // 0 < a} X := by
  refine ⟨fun h a b x y u v ↦ ?_, fun h ↦ isShuffle_rpowDilationOps h q⟩
  have h' := h ⟨(a : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos a.2 q⁻¹⟩
    ⟨(b : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos b.2 q⁻¹⟩ x y u v
  simpa only [rpowDilationOps_dil, rpow_inv_rpow_eq hq] using h'

/-- Positive power-law reparametrization `rpowDilationOps q` (`0 < q`) preserves
`IsEmergentAlgebra` over `posRealAbs`. -/
theorem isEmergentAlgebra_rpowDilationOps
    {X : Type*} [UniformSpace X] [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (q : ℝ) (hq : 0 < q) :
    @IsEmergentAlgebra {a : ℝ // 0 < a} _ posRealAbs X _ (rpowDilationOps q) := by
  have ht := tendsto_rpowMulEquiv_posRealAbs q hq
  refine @IsEmergentAlgebra.mk {a : ℝ // 0 < a} _ posRealAbs X _ (rpowDilationOps q)
    (isPreEmergentAlgebra_rpowDilationOps q) ?_ ?_ ?_ ?_
  · intro a
    exact IsEmergentAlgebra.continuous_dil (abs := posRealAbs) (rpowMulEquiv q hq a)
  · change TendstoLocallyUniformly
      (fun a (p : X × X) ↦ DilationOps.dil (rpowMulEquiv q hq a) p.1 p.2) Prod.fst posRealAbs
    exact tendstoLocallyUniformly_comp_filter (φ := rpowMulEquiv q hq)
      (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := posRealAbs)) ht
  · refine ⟨fun p ↦ limDiff posRealAbs p.1 p.2.1 p.2.2, ?_⟩
    change TendstoLocallyUniformly
      (fun a (p : X × X × X) ↦ approxDiff (rpowMulEquiv q hq a) p.1 p.2.1 p.2.2)
      (fun p ↦ limDiff posRealAbs p.1 p.2.1 p.2.2) posRealAbs
    exact tendstoLocallyUniformly_comp_filter (φ := rpowMulEquiv q hq)
      (tendstoLocallyUniformly_approxDiff (abs := posRealAbs)) ht
  · refine ⟨fun p ↦ limSum posRealAbs p.1 p.2.1 p.2.2, ?_⟩
    change TendstoLocallyUniformly
      (fun a (p : X × X × X) ↦ approxSum (rpowMulEquiv q hq a) p.1 p.2.1 p.2.2)
      (fun p ↦ limSum posRealAbs p.1 p.2.1 p.2.2) posRealAbs
    exact tendstoLocallyUniformly_comp_filter (φ := rpowMulEquiv q hq)
      (tendstoLocallyUniformly_approxSum (abs := posRealAbs)) ht

/-- Positive power-law reparametrization preserves `limDiff`. -/
theorem limDiff_rpowDilationOps
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (q : ℝ) (hq : 0 < q) (x y z : X) :
    @limDiff {a : ℝ // 0 < a} _ posRealAbs X _ (rpowDilationOps q)
        (isEmergentAlgebra_rpowDilationOps q hq) x y z =
      limDiff posRealAbs x y z := by
  have ht :
      TendstoLocallyUniformly
        (fun a (p : X × X × X) ↦
          @approxDiff {a : ℝ // 0 < a} X (rpowDilationOps q) a p.1 p.2.1 p.2.2)
        (fun p : X × X × X ↦ limDiff posRealAbs p.1 p.2.1 p.2.2) posRealAbs :=
    tendstoLocallyUniformly_comp_filter
      (tendstoLocallyUniformly_approxDiff (abs := posRealAbs))
      (tendsto_rpowMulEquiv_posRealAbs q hq)
  exact @limDiff_eq_of_tendstoLocallyUniformly {a : ℝ // 0 < a} _ posRealAbs X _
    (rpowDilationOps q) (isEmergentAlgebra_rpowDilationOps q hq) _ _ _ ht x y z

/-- Positive power-law reparametrization preserves `limSum`. -/
theorem limSum_rpowDilationOps
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] (q : ℝ) (hq : 0 < q) (x y z : X) :
    @limSum {a : ℝ // 0 < a} _ posRealAbs X _ (rpowDilationOps q)
        (isEmergentAlgebra_rpowDilationOps q hq) x y z =
      limSum posRealAbs x y z := by
  have ht :
      TendstoLocallyUniformly
        (fun a (p : X × X × X) ↦
          @approxSum {a : ℝ // 0 < a} X (rpowDilationOps q) a p.1 p.2.1 p.2.2)
        (fun p : X × X × X ↦ limSum posRealAbs p.1 p.2.1 p.2.2) posRealAbs :=
    tendstoLocallyUniformly_comp_filter
      (tendstoLocallyUniformly_approxSum (abs := posRealAbs))
      (tendsto_rpowMulEquiv_posRealAbs q hq)
  exact @limSum_eq_of_tendstoLocallyUniformly {a : ℝ // 0 < a} _ posRealAbs X _
    (rpowDilationOps q) (isEmergentAlgebra_rpowDilationOps q hq) _ _ _ ht x y z

private theorem isScalarAdditive_rpowDilationOps_of_isPowerScaling
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps {a : ℝ // 0 < a} X]
    [IsEmergentAlgebra {a : ℝ // 0 < a} posRealAbs X] {e : X}
    {p : ℝ} (hp : 0 < p)
    (hlaw : ∀ (a b : {r : ℝ // 0 < r}) (y : X),
      limSum posRealAbs e (DilationOps.dil a e y) (DilationOps.dil b e y) =
        DilationOps.dil
          (⟨((a : ℝ) ^ p + (b : ℝ) ^ p) ^ (1 / p),
            Real.rpow_pos_of_pos
              (add_pos (Real.rpow_pos_of_pos a.2 p) (Real.rpow_pos_of_pos b.2 p)) _⟩ :
            {r : ℝ // 0 < r}) e y) :
    @IsScalarAdditive X _ (rpowDilationOps (1 / p))
      (isEmergentAlgebra_rpowDilationOps (1 / p) (one_div_pos.mpr hp)) e := by
  have hq : 0 < 1 / p := one_div_pos.mpr hp
  rw [@isScalarAdditive_iff X _ (rpowDilationOps (1 / p))
    (isEmergentAlgebra_rpowDilationOps (1 / p) hq) e]
  intro a b y
  rw [limSum_rpowDilationOps (1 / p) hq]
  simp only [rpowDilationOps_dil]
  let a' : {r : ℝ // 0 < r} := ⟨(a : ℝ) ^ (1 / p), Real.rpow_pos_of_pos a.2 (1 / p)⟩
  let b' : {r : ℝ // 0 < r} := ⟨(b : ℝ) ^ (1 / p), Real.rpow_pos_of_pos b.2 (1 / p)⟩
  have heq := hlaw a' b' y
  have ha' : (a' : ℝ) ^ p = (a : ℝ) := by
    dsimp [a']
    rw [← Real.rpow_mul a.2.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hb' : (b' : ℝ) ^ p = (b : ℝ) := by
    dsimp [b']
    rw [← Real.rpow_mul b.2.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have harg :
      (⟨((a' : ℝ) ^ p + (b' : ℝ) ^ p) ^ (1 / p),
          Real.rpow_pos_of_pos
            (add_pos (Real.rpow_pos_of_pos a'.2 p) (Real.rpow_pos_of_pos b'.2 p)) _⟩ :
          {r : ℝ // 0 < r}) =
        ⟨((a : ℝ) + (b : ℝ)) ^ (1 / p), Real.rpow_pos_of_pos (add_pos a.2 b.2) (1 / p)⟩ := by
    ext
    dsimp
    rw [ha', hb']
  rwa [harg] at heq

/-- A co-linear emergent algebra over `({r : ℝ // 0 < r}, posRealAbs)` satisfying single-exponent
power scaling at some base point `e` is linear (`IsLinear`). -/
theorem isLinear_of_isCoLinear_of_isPowerScaling
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X} (hpow : IsPowerScaling e) :
    IsLinear {r : ℝ // 0 < r} X := by
  obtain ⟨p, hp, hlaw⟩ := hpow
  have hq : 0 < 1 / p := one_div_pos.mpr hp
  have hadd := isScalarAdditive_rpowDilationOps_of_isPowerScaling hp hlaw
  have hlin' : @IsLinear {r : ℝ // 0 < r} X (rpowDilationOps (1 / p)) :=
    @isLinear_of_isCoLinear_of_isScalarAdditive X _ _ (rpowDilationOps (1 / p))
      (isEmergentAlgebra_rpowDilationOps (1 / p) hq)
      (isCoLinear_rpowDilationOps hcolin (1 / p)) e hadd
  exact (isLinear_rpowDilationOps_iff hq.ne').mp hlin'

/-- A co-linear emergent algebra over `({r : ℝ // 0 < r}, posRealAbs)` satisfying single-exponent
power scaling at some base point `e` satisfies mediality (`IsShuffle`). -/
theorem isShuffle_of_isCoLinear_of_isPowerScaling
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X} (hpow : IsPowerScaling e) :
    IsShuffle {r : ℝ // 0 < r} X := by
  obtain ⟨p, hp, hlaw⟩ := hpow
  have hq : 0 < 1 / p := one_div_pos.mpr hp
  have hadd := isScalarAdditive_rpowDilationOps_of_isPowerScaling hp hlaw
  have hshuf' : @IsShuffle {r : ℝ // 0 < r} X (rpowDilationOps (1 / p)) :=
    @isShuffle_of_isCoLinear_of_isScalarAdditive X _ _ (rpowDilationOps (1 / p))
      (isEmergentAlgebra_rpowDilationOps (1 / p) hq)
      (isCoLinear_rpowDilationOps hcolin (1 / p)) e hadd
  exact (isShuffle_rpowDilationOps_iff hq.ne').mp hshuf'

end PowerScaling

/-! ### Unconditional One-Dimensional Real Rigidity -/

section RealRigidity

/-- Elementary Cauchy-exponent rigidity: any continuous-for-fixed-scalar group-automorphism
action of `{r : ℝ // 0 < r}` on `Multiplicative ℝ` that is pointwise conical over `posRealAbs`
acts additively as `x ↦ (a : ℝ) ^ p * x` for some `p > 0`. -/
theorem real_action_eq_rpow
    (instAct : MulDistribMulAction {r : ℝ // 0 < r} (Multiplicative ℝ))
    [ContinuousConstSMul {r : ℝ // 0 < r} (Multiplicative ℝ)]
    (hpt : IsPointwiseConical {r : ℝ // 0 < r} posRealAbs (Multiplicative ℝ)) :
    ∃ p : ℝ, 0 < p ∧ ∀ (a : {r : ℝ // 0 < r}) (x : ℝ),
      Multiplicative.toAdd (a • Multiplicative.ofAdd x) = (a : ℝ) ^ p * x := by
  let _ := instAct
  let f : {r : ℝ // 0 < r} → (ℝ →+ ℝ) := fun a ↦
    { toFun := fun x ↦ Multiplicative.toAdd (a • Multiplicative.ofAdd x)
      map_zero' := by
        change Multiplicative.toAdd (a • (1 : Multiplicative ℝ)) = 0
        rw [smul_one]
        rfl
      map_add' := fun x y ↦ by
        rw [ofAdd_add, smul_mul', toAdd_mul] }
  have hcont_toAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
  have hcont_ofAdd : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := continuous_id
  have hf_cont : ∀ a : {r : ℝ // 0 < r}, Continuous (f a) := fun a ↦
    hcont_toAdd.comp ((continuous_const_smul a).comp hcont_ofAdd)
  let c : {r : ℝ // 0 < r} → ℝ := fun a ↦ f a 1
  have hf_eq : ∀ (a : {r : ℝ // 0 < r}) (x : ℝ), f a x = c a * x := by
    intro a x
    let L := (f a).toRealLinearMap (hf_cont a)
    have hL : f a x = L x := rfl
    calc
      f a x = L (x • (1 : ℝ)) := by rw [hL, smul_eq_mul, mul_one]
      _ = x • L 1 := L.map_smul x 1
      _ = c a * x := by rw [smul_eq_mul, mul_comm]; rfl
  have hc_mul : ∀ a b : {r : ℝ // 0 < r}, c (a * b) = c a * c b := by
    intro a b
    calc
      c (a * b) = Multiplicative.toAdd ((a * b) • Multiplicative.ofAdd (1 : ℝ)) := rfl
      _ = Multiplicative.toAdd (a • (b • Multiplicative.ofAdd (1 : ℝ))) := by rw [mul_smul]
      _ = f a (f b 1) := rfl
      _ = c a * (c b * 1) := by rw [hf_eq b 1, hf_eq a (c b * 1)]
      _ = c a * c b := by rw [mul_one]
  have hc_one : c 1 = 1 := by
    change Multiplicative.toAdd ((1 : {r : ℝ // 0 < r}) • Multiplicative.ofAdd (1 : ℝ)) = 1
    rw [one_smul]
    rfl
  have hc_pos : ∀ a : {r : ℝ // 0 < r}, 0 < c a := by
    intro a
    let s : {r : ℝ // 0 < r} := ⟨Real.sqrt (a : ℝ), Real.sqrt_pos.mpr a.2⟩
    have hs : s * s = a := Subtype.ext (Real.mul_self_sqrt a.2.le)
    have hnonneg : 0 ≤ c a := by
      rw [← hs, hc_mul]
      exact mul_self_nonneg (c s)
    have hne : c a ≠ 0 := by
      intro hz
      have h1 : c a * c a⁻¹ = 1 := by rw [← hc_mul, mul_inv_cancel, hc_one]
      rw [hz, zero_mul] at h1
      exact zero_ne_one h1
    exact lt_of_le_of_ne hnonneg hne.symm
  have hc_lim : Filter.Tendsto c posRealAbs (𝓝 (0 : ℝ)) := by
    have h1 := hpt (Multiplicative.ofAdd (1 : ℝ))
    exact (hcont_toAdd.tendsto (1 : Multiplicative ℝ)).comp h1
  let G : ℝ →+ ℝ :=
    { toFun := fun t ↦ Real.log (c ⟨Real.exp t, Real.exp_pos t⟩)
      map_zero' := by
        have h0 : (⟨Real.exp 0, Real.exp_pos 0⟩ : {r : ℝ // 0 < r}) = 1 :=
          Subtype.ext Real.exp_zero
        rw [h0, hc_one, Real.log_one]
      map_add' := fun s t ↦ by
        have hadd : (⟨Real.exp (s + t), Real.exp_pos (s + t)⟩ : {r : ℝ // 0 < r}) =
            ⟨Real.exp s, Real.exp_pos s⟩ * ⟨Real.exp t, Real.exp_pos t⟩ :=
          Subtype.ext (Real.exp_add s t)
        rw [hadd, hc_mul, Real.log_mul (hc_pos _).ne' (hc_pos _).ne'] }
  have hneg_tail : ∃ M : ℝ, ∀ t : ℝ, t < M → G t < 0 := by
    obtain ⟨δ, hδ, hlt⟩ := mem_posRealAbs_iff.mp (hc_lim (Iio_mem_nhds zero_lt_one))
    refine ⟨Real.log δ, fun t ht ↦ ?_⟩
    have hexp : Real.exp t < δ := by
      calc
        Real.exp t < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr ht
        _ = δ := Real.exp_log hδ
    have hc_lt : c ⟨Real.exp t, Real.exp_pos t⟩ < 1 := hlt ⟨Real.exp t, Real.exp_pos t⟩ hexp
    exact Real.log_neg (hc_pos _) hc_lt
  have hneg : ∀ t : ℝ, t < 0 → G t < 0 := by
    obtain ⟨M, hM⟩ := hneg_tail
    intro t ht
    let B : ℝ := max (1 - M) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB_ge : 1 - M ≤ B := le_max_left _ _
    obtain ⟨n, hn⟩ := Archimedean.arch B (neg_pos.mpr ht)
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exfalso
        simp only [zero_smul] at hn
        exact (not_le_of_gt hB_pos) hn
      · exact hpos
    have hnt_lt : (n : ℝ) * t < M := by
      rw [nsmul_eq_mul] at hn
      linarith
    have hG_nt : G ((n : ℕ) • t) < 0 := by
      rw [nsmul_eq_mul]
      exact hM ((n : ℝ) * t) hnt_lt
    rw [map_nsmul, nsmul_eq_mul] at hG_nt
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (n : ℝ) * G t := mul_nonneg (Nat.cast_nonneg n) hle
    exact (not_le_of_gt hG_nt) hnonneg
  have hstrict : StrictMono G := by
    intro s t hst
    have hdiff : G (s - t) < 0 := hneg (s - t) (sub_neg.mpr hst)
    rw [map_sub, sub_neg] at hdiff
    exact hdiff
  let p : ℝ := G 1
  have hp : 0 < p := by
    have h01 := hstrict zero_lt_one
    rwa [G.map_zero] at h01
  have hG_rat : ∀ q : ℚ, G (q : ℝ) = p * (q : ℝ) := by
    intro q
    have h := map_ratCast_smul G ℝ ℝ q (1 : ℝ)
    simpa only [smul_eq_mul, mul_one, mul_comm (q : ℝ) (G 1)] using h
  have hG_real : ∀ t : ℝ, G t = p * t := by
    intro t
    rcases lt_trichotomy (G t) (p * t) with hlt | heq | hgt
    · exfalso
      have hdiv : G t / p < t := (div_lt_iff₀ hp).mpr (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
      have h1 : G t < G (q : ℝ) := by
        rw [hG_rat q]
        have hmul := mul_lt_mul_of_pos_left hq1 hp
        rwa [mul_div_cancel₀ _ hp.ne'] at hmul
      have h2 : G (q : ℝ) < G t := hstrict hq2
      exact lt_asymm h1 h2
    · exact heq
    · exfalso
      have hdiv : t < G t / p := (lt_div_iff₀ hp).mpr (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
      have h1 : G t < G (q : ℝ) := hstrict hq1
      have h2 : G (q : ℝ) < G t := by
        rw [hG_rat q]
        have hmul := mul_lt_mul_of_pos_left hq2 hp
        rwa [mul_div_cancel₀ _ hp.ne'] at hmul
      exact lt_asymm h1 h2
  refine ⟨p, hp, fun a x ↦ ?_⟩
  have hca : c a = (a : ℝ) ^ p := by
    have ha_exp : (⟨Real.exp (Real.log (a : ℝ)), Real.exp_pos (Real.log (a : ℝ))⟩ :
        {r : ℝ // 0 < r}) = a :=
      Subtype.ext (Real.exp_log a.2)
    have hlog : Real.log (c a) = Real.log (a : ℝ) * p := by
      calc
        Real.log (c a) = G (Real.log (a : ℝ)) := by
          dsimp [G]
          rw [ha_exp]
        _ = p * Real.log (a : ℝ) := hG_real (Real.log (a : ℝ))
        _ = Real.log (a : ℝ) * p := mul_comm _ _
    calc
      c a = Real.exp (Real.log (c a)) := (Real.exp_log (hc_pos a)).symm
      _ = Real.exp (Real.log (a : ℝ) * p) := by rw [hlog]
      _ = (a : ℝ) ^ p := (Real.rpow_def_of_pos a.2 p).symm
  rw [← hca]
  exact hf_eq a x

/-- If `X` is a co-linear emergent algebra over `({r : ℝ // 0 < r}, posRealAbs)` whose tangent
group at some base point `e : X` is topologically isomorphic to `Multiplicative ℝ` (i.e.,
`(ℝ, +)`), then `X` satisfies both `IsLinear` and `IsShuffle`. -/
theorem isLinear_of_isCoLinear_of_tangent_real
    {X : Type*} [UniformSpace X] [T2Space X]
    [DilationOps {r : ℝ // 0 < r} X] [IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs X]
    (hcolin : IsCoLinear {r : ℝ // 0 < r} X) {e : X}
    (φ : TangentGroup {r : ℝ // 0 < r} posRealAbs X e ≃* Multiplicative ℝ)
    (hφ : Continuous φ ∧ Continuous φ.symm) :
    IsLinear {r : ℝ // 0 < r} X ∧ IsShuffle {r : ℝ // 0 < r} X := by
  let instAct : MulDistribMulAction {r : ℝ // 0 < r} (Multiplicative ℝ) :=
    { smul := fun a z ↦ φ (a • φ.symm z)
      one_smul := fun z ↦ by
        change φ ((1 : {r : ℝ // 0 < r}) • φ.symm z) = z
        rw [TangentGroup.instMulAction.one_smul, φ.apply_symm_apply]
      mul_smul := fun a b z ↦ by
        change φ ((a * b) • φ.symm z) = φ (a • φ.symm (φ (b • φ.symm z)))
        rw [φ.symm_apply_apply, TangentGroup.instMulAction.mul_smul]
      smul_one := fun a ↦ by
        have h1 : a • (1 : TangentGroup {r : ℝ // 0 < r} posRealAbs X e) = 1 := by
          ext
          exact dil_self a e
        change φ (a • φ.symm 1) = 1
        rw [map_one, h1, map_one]
      smul_mul := fun a z w ↦ by
        have hm : a • (φ.symm z * φ.symm w) = a • φ.symm z * a • φ.symm w := by
          ext
          exact dil_limSum (abs := posRealAbs) a e (φ.symm z).val (φ.symm w).val
        change φ (a • φ.symm (z * w)) = φ (a • φ.symm z) * φ (a • φ.symm w)
        rw [map_mul, hm, map_mul] }
  let instCont : @ContinuousConstSMul {r : ℝ // 0 < r} (Multiplicative ℝ) _ instAct.toSMul :=
    { continuous_const_smul := fun a ↦
        hφ.1.comp ((continuous_const_smul a).comp hφ.2) }
  have hpt :
      @IsPointwiseConical {r : ℝ // 0 < r} posRealAbs (Multiplicative ℝ) _ _ instAct.toSMul := by
    intro z
    have hsmul : Filter.Tendsto (fun a : {r : ℝ // 0 < r} ↦ a • φ.symm z) posRealAbs
        (𝓝 (1 : TangentGroup {r : ℝ // 0 < r} posRealAbs X e)) :=
      IsConicalGroup.tendsto_smul_one (abs := posRealAbs) (φ.symm z)
    have hlim := (hφ.1.tendsto 1).comp hsmul
    rwa [map_one] at hlim
  obtain ⟨p, hp, hact⟩ := @real_action_eq_rpow instAct instCont hpt
  have hpow : IsPowerScaling e := by
    refine ⟨p, hp, fun a b y ↦ ?_⟩
    let g : TangentGroup {r : ℝ // 0 < r} posRealAbs X e := TangentGroup.of y
    let x : ℝ := Multiplicative.toAdd (φ g)
    have hg : g = φ.symm (Multiplicative.ofAdd x) := by
      dsimp [x]
      exact (φ.symm_apply_apply g).symm
    have ha_add : Multiplicative.toAdd (φ (a • g)) = (a : ℝ) ^ p * x := by
      have h := hact a x
      change Multiplicative.toAdd (φ (a • φ.symm (Multiplicative.ofAdd x))) = (a : ℝ) ^ p * x
        at h
      rwa [← hg] at h
    have hb_add : Multiplicative.toAdd (φ (b • g)) = (b : ℝ) ^ p * x := by
      have h := hact b x
      change Multiplicative.toAdd (φ (b • φ.symm (Multiplicative.ofAdd x))) = (b : ℝ) ^ p * x
        at h
      rwa [← hg] at h
    let r : {r : ℝ // 0 < r} :=
      ⟨((a : ℝ) ^ p + (b : ℝ) ^ p) ^ (1 / p),
        Real.rpow_pos_of_pos
          (add_pos (Real.rpow_pos_of_pos a.2 p) (Real.rpow_pos_of_pos b.2 p)) _⟩
    have hr_add : Multiplicative.toAdd (φ (r • g)) = (r : ℝ) ^ p * x := by
      have h := hact r x
      change Multiplicative.toAdd (φ (r • φ.symm (Multiplicative.ofAdd x))) = (r : ℝ) ^ p * x
        at h
      rwa [← hg] at h
    have hr_pow : (r : ℝ) ^ p = (a : ℝ) ^ p + (b : ℝ) ^ p := by
      dsimp [r]
      rw [← Real.rpow_mul (add_pos (Real.rpow_pos_of_pos a.2 p) (Real.rpow_pos_of_pos b.2 p)).le,
        one_div_mul_cancel hp.ne', Real.rpow_one]
    have hmul_eq : (a • g) * (b • g) = r • g := by
      apply φ.injective
      apply Multiplicative.toAdd.injective
      rw [map_mul, toAdd_mul, ha_add, hb_add, hr_add, hr_pow]
      ring
    have hval := congrArg TangentGroup.val hmul_eq
    simpa only [TangentGroup.val_mul, TangentGroup.val_smul, g, TangentGroup.val_of] using hval
  exact ⟨isLinear_of_isCoLinear_of_isPowerScaling hcolin hpow,
    isShuffle_of_isCoLinear_of_isPowerScaling hcolin hpow⟩

/-- Unconditional 1-dimensional real rigidity: any co-linear emergent algebra on `ℝ` over
`({r : ℝ // 0 < r}, posRealAbs)` whose tangent sum at `0` is ordinary addition (`limSum posRealAbs
0 x y = x + y`) automatically satisfies both `IsLinear` and `IsShuffle`. -/
theorem isLinear_of_isCoLinear_real
    {ops : DilationOps {r : ℝ // 0 < r} ℝ}
    {instEm : IsEmergentAlgebra {r : ℝ // 0 < r} posRealAbs ℝ}
    (hsum : ∀ x y : ℝ, limSum posRealAbs (0 : ℝ) x y = x + y)
    (hcolin : IsCoLinear {r : ℝ // 0 < r} ℝ) :
    IsLinear {r : ℝ // 0 < r} ℝ ∧ IsShuffle {r : ℝ // 0 < r} ℝ := by
  let _ := ops
  let _ := instEm
  let φ : TangentGroup {r : ℝ // 0 < r} posRealAbs ℝ (0 : ℝ) ≃* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.val
      invFun := fun z ↦ TangentGroup.of (Multiplicative.toAdd z)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun g₁ g₂ ↦ by
        change Multiplicative.ofAdd (limSum posRealAbs (0 : ℝ) g₁.val g₂.val) =
          Multiplicative.ofAdd g₁.val * Multiplicative.ofAdd g₂.val
        rw [hsum, ofAdd_add] }
  have hcont_ofAdd : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := continuous_id
  have hcont_toAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
  let hm :=
    TangentGroup.homeomorph (Γ := {r : ℝ // 0 < r}) (abs := posRealAbs) (X := ℝ) (e := (0 : ℝ))
  have hφ_cont : Continuous φ := by
    have heq : (φ : _ → _) = fun g ↦ Multiplicative.ofAdd (hm g) := by
      funext g
      simp only [hm, TangentGroup.homeomorph_apply]
      rfl
    rw [heq]
    exact hcont_ofAdd.comp hm.continuous
  have hφ_symm : Continuous φ.symm := by
    have heq : (φ.symm : _ → _) = fun z ↦ hm.symm (Multiplicative.toAdd z) := by
      funext z
      simp only [hm, TangentGroup.homeomorph_symm_apply]
      rfl
    rw [heq]
    exact hm.symm.continuous.comp hcont_toAdd
  exact isLinear_of_isCoLinear_of_tangent_real hcolin φ ⟨hφ_cont, hφ_symm⟩

end RealRigidity

end PaperLib.EmergentAlgebra
