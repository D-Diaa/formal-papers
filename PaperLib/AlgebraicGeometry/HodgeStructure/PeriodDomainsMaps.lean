module

public import PaperLib.AlgebraicGeometry.HodgeStructure.CompactDual
public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalVariation
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.PeriodDomain
public import PaperLib.LinearAlgebra.HodgeStructure.DeligneTorus
public import TauCeti.Geometry.Hodge.Dual
public import TauCeti.Geometry.Hodge.RationalSubstructure
public import TauCeti.Geometry.Hodge.TensorProduct.Basic

/-!
# Pure Polarized Hodge Structures, Mumford–Tate Groups, Period Domains, and Torelli Maps

This module develops pure polarized $\mathbb{Q}$- and $\mathbb{Z}$-Hodge structures with Tate
twists and Weil operator symmetries, Tannakian mixed tensor powers $T^{a,b}(H)$, the Mumford–Tate
group $\mathrm{MT}(H)$ and special Mumford–Tate (Hodge) group $\mathrm{Hg}(H)$, the real
homogeneous space structure $\mathcal{D} = G_{\mathbb{R}} / V$ of Griffiths period domains inside
their compact duals $\check{\mathcal{D}}$ with $G_{\mathbb{R}}$-equivariant horizontal tangent
distributions, arithmetic period quotients $\Gamma \backslash \mathcal{D}$, and the infinitesimal,
global, and generic Torelli interfaces together with unconditional Siegel upper half-space
realizations, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.rationalEquivToComplex`,
  `PaperLib.AlgebraicGeometry.rationalEquivToComplexHom`,
  `PaperLib.AlgebraicGeometry.ratBilinForm`,
  `PaperLib.AlgebraicGeometry.IsRationalPolarization`,
  `PaperLib.AlgebraicGeometry.RationalPolarization`,
  `PaperLib.AlgebraicGeometry.RationalPolarization.Q`,
  `PaperLib.AlgebraicGeometry.RationalPolarization.ofIntegral`,
  `PaperLib.AlgebraicGeometry.RationalPolarization.tateTwist`: rational polarizations of pure
  Hodge structures, complexification of $\mathrm{GL}(V_{\mathbb{Q}})$, and Tate twists.
- `PaperLib.AlgebraicGeometry.BundledPureHodge`,
  `PaperLib.AlgebraicGeometry.hodgeTensorPow`, `PaperLib.AlgebraicGeometry.hodgeDualPow`,
  `PaperLib.AlgebraicGeometry.hodgeMixedTensor`,
  `PaperLib.AlgebraicGeometry.mixedTensorComplexHom`,
  `PaperLib.AlgebraicGeometry.mumfordTateComplexGroup`,
  `PaperLib.AlgebraicGeometry.mumfordTateGroup`,
  `PaperLib.AlgebraicGeometry.specialMumfordTateComplexGroup`,
  `PaperLib.AlgebraicGeometry.specialMumfordTateGroup`: mixed tensor powers
  $H^{\otimes a} \otimes (H^\vee)^{\otimes b}$, Mumford–Tate groups, and Hodge groups.
- `PaperLib.AlgebraicGeometry.realActPeriodPoint`,
  `PaperLib.AlgebraicGeometry.realPeriodStabilizer`,
  `PaperLib.AlgebraicGeometry.realPeriodOrbit`,
  `PaperLib.AlgebraicGeometry.realPeriodOrbitEquivQuotient`,
  `PaperLib.AlgebraicGeometry.periodPointPolarization`,
  `PaperLib.AlgebraicGeometry.periodHorizontalTangent`: $G_{\mathbb{R}}$-action on Griffiths
  period domains, compact unitary isotropy $V_D$, homogeneous identification, and horizontal
  distribution.
- `PaperLib.AlgebraicGeometry.PeriodQuotient`, `PaperLib.AlgebraicGeometry.periodQuotientMk`,
  `PaperLib.AlgebraicGeometry.coarsePeriodMap`,
  `PaperLib.AlgebraicGeometry.IsInfinitesimalTorelli`,
  `PaperLib.AlgebraicGeometry.IsGlobalTorelli`,
  `PaperLib.AlgebraicGeometry.IsGenericTorelli`: arithmetic period quotients and infinitesimal,
  global, and generic Torelli properties.

## Main results

- `PaperLib.AlgebraicGeometry.RationalPolarization.Q_weilOperator`: Weil operator orthogonality
  for rational polarizations.
- `PaperLib.AlgebraicGeometry.mixedTensorComplexHom_deligneTorusRep`,
  `PaperLib.AlgebraicGeometry.deligneTorusRep_mem_mumfordTateComplexGroup`,
  `PaperLib.AlgebraicGeometry.deligneTorusRep_mem_specialMumfordTateComplexGroup_of_norm_eq_one`,
  `PaperLib.AlgebraicGeometry.weilOperatorEquiv_mem_specialMumfordTateComplexGroup`,
  `PaperLib.AlgebraicGeometry.subsingleton_mumfordTateComplexGroup_tate_zero`,
  `PaperLib.AlgebraicGeometry.subsingleton_specialMumfordTateComplexGroup_tate_one`,
  `PaperLib.AlgebraicGeometry.specialMumfordTateGroup_lt_mumfordTateGroup_tate_one`:
  compatibility with Deligne's torus and non-degenerate Tate separation witnesses.
- `PaperLib.AlgebraicGeometry.toCompactDual_realActPeriodPoint`,
  `PaperLib.AlgebraicGeometry.mem_realPeriodStabilizer_iff_isMorphism`,
  `PaperLib.AlgebraicGeometry.mem_realPeriodStabilizer_iff_mem_compactDualStabilizer`,
  `PaperLib.AlgebraicGeometry.hodgeForm_realPeriodStabilizer`,
  `PaperLib.AlgebraicGeometry.periodHorizontalTangent_realAct`: compact-dual equivariance,
  unitary parabolic isotropy $V_D = G_{\mathbb{R}} \cap P_D$, and adjoint horizontal transport.
- `PaperLib.AlgebraicGeometry.isInfinitesimalTorelli_tfae`,
  `PaperLib.AlgebraicGeometry.isInfinitesimalTorelli_iff_ker_flagStabilizer`,
  `PaperLib.AlgebraicGeometry.IsGlobalTorelli.isGenericTorelli`,
  `PaperLib.AlgebraicGeometry.isGlobalTorelli_bot_siegelToPeriodPoint`,
  `PaperLib.AlgebraicGeometry.surjective_coarsePeriodMap_siegelToPeriodPoint`: Torelli
  characterizations and unconditional Siegel upper half-space realizations.

## References

- James Carlson, Stefan Müller-Stach, and Chris Peters, *Period Mappings and Period Domains*,
  2nd ed., Cambridge University Press, 2017 (`doi:10.1017/9781316995846`).
- Claire Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press,
  2002 (`doi:10.1017/cbo9780511615344`).
- Phillip A. Griffiths, *Periods of integrals on algebraic manifolds: Summary of main results and
  discussion of open problems*, Bull. Amer. Math. Soc. **76** (1970), 228–296
  (`doi:10.1090/s0002-9904-1970-12444-2`).
-/

public section

namespace PaperLib.AlgebraicGeometry

open IsBaseChange TauCeti TauCeti.Hodge
open scoped ComplexOrder TensorProduct

universe u v w uT

/-! ### 1. Rational Polarizations, Tate Twists, and Weil Operator Orthogonality -/

section RationalPolarizations

variable {V : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup V] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ}

/-- Scalar extension of a $\mathbb{Q}$-linear automorphism $e \in \mathrm{GL}(V_{\mathbb{Q}})$ to a
$\mathbb{C}$-linear automorphism of $V_{\mathbb{C}}$. -/
noncomputable def rationalEquivToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (e : Vℚ ≃ₗ[ℚ] Vℚ) : Vℂ ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofLinearMap (rationalMapToComplex hℚ hℂ hℚ hℂ e.toLinearMap)
    (rationalMapToComplex hℚ hℂ hℚ hℂ e.symm.toLinearMap)
    (by rw [← rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ,
          show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from
            LinearMap.ext e.apply_symm_apply, rationalMapToComplex_id hℚ hℂ])
    (by rw [← rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ,
          show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from
            LinearMap.ext e.symm_apply_apply, rationalMapToComplex_id hℚ hℂ])

@[simp, grind =]
theorem rationalEquivToComplex_apply (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (e : Vℚ ≃ₗ[ℚ] Vℚ) (x : Vℂ) :
    rationalEquivToComplex hℚ hℂ e x = rationalMapToComplex hℚ hℂ hℚ hℂ e.toLinearMap x := by
  rw [rationalEquivToComplex]; rfl

/-- Complexified rational automorphisms commute with lattice conjugation. -/
theorem rationalEquivToComplex_commutes_conj (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (e : Vℚ ≃ₗ[ℚ] Vℚ) (x : Vℂ) :
    rationalEquivToComplex hℚ hℂ e (latticeConj hℂ x) =
      latticeConj hℂ (rationalEquivToComplex hℚ hℂ e x) := by
  simp [rationalMapToComplex_commutes_conj]

/-- Canonical group homomorphism $\mathrm{GL}_{\mathbb{Q}}(V_{\mathbb{Q}}) \to
\mathrm{GL}_{\mathbb{C}}(V_{\mathbb{C}})$. -/
noncomputable def rationalEquivToComplexHom (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) :
    (Vℚ ≃ₗ[ℚ] Vℚ) →* (Vℂ ≃ₗ[ℂ] Vℂ) where
  toFun := rationalEquivToComplex hℚ hℂ
  map_one' := by ext x; simp [rationalEquivToComplex_apply]
  map_mul' e₁ e₂ := by
    ext x
    change rationalMapToComplex hℚ hℂ hℚ hℂ (e₁.toLinearMap ∘ₗ e₂.toLinearMap) x =
      rationalEquivToComplex hℚ hℂ e₁ (rationalEquivToComplex hℚ hℂ e₂ x)
    rw [rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ]; rfl

/-- Complexification of a $\mathbb{Q}$-bilinear form $Q_{\mathbb{Q}}$ on $V_{\mathbb{Q}}$ to
$V_{\mathbb{C}}$ via `rationalToComplexLinearEquiv`. -/
noncomputable def ratBilinForm (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (Qrat : LinearMap.BilinForm ℚ Vℚ) : LinearMap.BilinForm ℂ Vℂ :=
  LinearMap.BilinForm.congr (rationalToComplexLinearEquiv hℚ hℂ) (Qrat.baseChange ℂ)

@[simp]
theorem ratBilinForm_baseChange_int (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (Qint : LinearMap.BilinForm ℤ V) :
    ratBilinForm hℚ hℂ (hℚ.bilinForm Qint) = bilinForm hℂ Qint := by
  refine bilinForm_unique hℂ Qint _ fun x y ↦ ?_
  rw [ratBilinForm, LinearMap.BilinForm.congr_apply,
    ← rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ x,
    ← rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ y,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp [IsBaseChange.bilinForm_apply]

/-- Predicate that a $\mathbb{Q}$-bilinear form $Q_{\mathbb{Q}}$ on $V_{\mathbb{Q}}$ is a
**rational polarization** of a weight-$n$ pure Hodge structure `hs`. -/
structure IsRationalPolarization (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (Qrat : LinearMap.BilinForm ℚ Vℚ) : Prop where
  /-- $(-1)^n$-symmetry on $V_{\mathbb{Q}}$. -/
  symm_weight : ∀ x y : Vℚ, Qrat y x = (n.negOnePow : ℚ) * Qrat x y
  /-- Nondegeneracy on $V_{\mathbb{Q}}$. -/
  nondegenerate : Qrat.Nondegenerate
  /-- First Hodge–Riemann bilinear relation on $V_{\mathbb{C}}$. -/
  orthogonal : ∀ p : ℤ, ∀ x ∈ hs.F p, ∀ y ∈ hs.F (n + 1 - p), ratBilinForm hℚ hℂ Qrat x y = 0
  /-- Second Hodge–Riemann positivity relation on graded pieces $H^{p, n-p}$. -/
  positive : ∀ p : ℤ, ∀ x ∈ hs.piece p, x ≠ 0 →
    0 < Complex.I ^ (2 * p - n) * ratBilinForm hℚ hℂ Qrat x (latticeConj hℂ x)

/-- Bundled **rational polarization** of a pure Hodge structure `hs` of weight $n$. -/
structure RationalPolarization (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) where
  /-- Underlying $\mathbb{Q}$-bilinear form on $V_{\mathbb{Q}}$. -/
  Qrat : LinearMap.BilinForm ℚ Vℚ
  /-- Proof of the Hodge–Riemann bilinear relations. -/
  isRationalPolarization : IsRationalPolarization hℚ hℂ hs Qrat

/-- Complexified bilinear form associated to a `RationalPolarization`. -/
noncomputable def RationalPolarization.Q {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} (P : RationalPolarization hℚ hℂ hs) :
    LinearMap.BilinForm ℂ Vℂ :=
  ratBilinForm hℚ hℂ P.Qrat

/-- Every integral `Polarization hℂ hs` induces a canonical `RationalPolarization hℚ hℂ hs`. -/
noncomputable def RationalPolarization.ofIntegral (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n} (P : Polarization hℂ hs) :
    RationalPolarization hℚ hℂ hs where
  Qrat := hℚ.bilinForm P.Qint
  isRationalPolarization :=
    { symm_weight := fun x y ↦ by
        induction x using hℚ.inductionOn with
        | tmul u =>
          induction y using hℚ.inductionOn with
          | tmul v =>
            simp only [IsBaseChange.bilinForm_apply, P.isPolarization.symm_weight u v, map_mul]
            rfl
          | smul q v hv => simp [hv]; ring
          | add v₁ v₂ hv₁ hv₂ => simp [hv₁, hv₂, mul_add]
        | smul q u hu => simp [hu]; ring
        | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂, mul_add]
      nondegenerate := by
        rw [bilinForm_def]
        exact LinearMap.BilinForm.Nondegenerate.congr hℚ.equiv
          (P.isPolarization.nondegenerate.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ))
      orthogonal := fun p x hx y hy ↦ by
        rw [ratBilinForm_baseChange_int hℚ hℂ P.Qint]
        exact P.isPolarization.orthogonal p x hx y hy
      positive := fun p x hx hx0 ↦ by
        rw [ratBilinForm_baseChange_int hℚ hℂ P.Qint]
        exact P.isPolarization.positive p x hx hx0 }

/-- $m$-th Tate twist of a `RationalPolarization`. -/
noncomputable def RationalPolarization.tateTwist {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} (P : RationalPolarization hℚ hℂ hs) (m : ℤ) :
    RationalPolarization hℚ hℂ (hs.tateTwist m) where
  Qrat := P.Qrat
  isRationalPolarization :=
    { symm_weight := fun x y ↦ by
        have hpar : (n - 2 * m).negOnePow = n.negOnePow := by
          rcases Int.even_or_odd n with hn | hn
          · rw [Int.negOnePow_even _ (hn.sub (even_two_mul m)), Int.negOnePow_even _ hn]
          · rw [Int.negOnePow_odd _ (hn.sub_even (even_two_mul m)), Int.negOnePow_odd _ hn]
        rw [hpar]; exact P.isRationalPolarization.symm_weight x y
      nondegenerate := P.isRationalPolarization.nondegenerate
      orthogonal := fun p x hx y hy ↦ by
        rw [HodgeStructureOn.tateTwist_F] at hx hy
        have hidx : n - 2 * m + 1 - p + m = n + 1 - (p + m) := by omega
        rw [hidx] at hy; exact P.isRationalPolarization.orthogonal (p + m) x hx y hy
      positive := fun p x hx hx0 ↦ by
        rw [HodgeStructureOn.tateTwist_piece] at hx
        have hexp : 2 * p - (n - 2 * m) = 2 * (p + m) - n := by omega
        rw [hexp]; exact P.isRationalPolarization.positive (p + m) x hx hx0 }

/-- Weil operator orthogonality for a `RationalPolarization`. -/
theorem RationalPolarization.Q_weilOperator {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} (P : RationalPolarization hℚ hℂ hs) (x y : Vℂ) :
    P.Q (hs.weilOperator x) (hs.weilOperator y) = P.Q x y := by
  rw [RationalPolarization.Q]
  refine hs.piece_induction_on
    (motive := fun u ↦ ratBilinForm hℚ hℂ P.Qrat (hs.weilOperator u) (hs.weilOperator y) =
      ratBilinForm hℚ hℂ P.Qrat u y) x
    (fun p u hu ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ by simp [map_add, hu₁, hu₂])
  refine hs.piece_induction_on
    (motive := fun w ↦ ratBilinForm hℚ hℂ P.Qrat (hs.weilOperator u) (hs.weilOperator w) =
      ratBilinForm hℚ hℂ P.Qrat u w) y
    (fun q w hw ↦ ?_) (fun w₁ w₂ hw₁ hw₂ ↦ by simp [map_add, hw₁, hw₂])
  simp only [hs.weilOperator_apply_of_mem hu, hs.weilOperator_apply_of_mem hw, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  by_cases hpq : p + q = n
  · have hsum : 2 * q - n + (2 * p - n) = 0 := by omega
    rw [← zpow_add₀ Complex.I_ne_zero, hsum, zpow_zero, one_mul]
  · have horth : ratBilinForm hℚ hℂ P.Qrat u w = 0 := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have hconj_symm : ∀ z₁ z₂ : Vℂ,
            ratBilinForm hℚ hℂ P.Qrat (latticeConj hℂ z₁) (latticeConj hℂ z₂) =
              starRingEnd ℂ (ratBilinForm hℚ hℂ P.Qrat z₁ z₂) := fun z₁ z₂ ↦ by
          obtain ⟨t₁, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective z₁
          obtain ⟨t₂, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective z₂
          refine TensorProduct.inductionOn t₁ (fun c₁ r₁ ↦ ?_)
            (fun a b ha hb ↦ by simp [ha, hb])
          refine TensorProduct.inductionOn t₂ (fun c₂ r₂ ↦ ?_)
            (fun a b ha hb ↦ by simp [ha, hb])
          rw [latticeConj_rationalToComplexLinearEquiv_tmul,
            latticeConj_rationalToComplexLinearEquiv_tmul]
          simp [ratBilinForm, LinearMap.BilinForm.congr_apply, Algebra.smul_def, eq_ratCast]
        have hu' : latticeConj hℂ u ∈ hs.piece (n - p) := by
          simpa only [latticeConjugation_toEquiv_apply] using hs.conj_mem_piece hu
        have hw' : latticeConj hℂ w ∈ hs.piece (n - q) := by
          simpa only [latticeConjugation_toEquiv_apply] using hs.conj_mem_piece hw
        have hgt' : n + 1 - (n - p) ≤ n - q := by omega
        have h0 : ratBilinForm hℚ hℂ P.Qrat (latticeConj hℂ u) (latticeConj hℂ w) = 0 :=
          P.isRationalPolarization.orthogonal (n - p) _ (hs.piece_le_F _ hu') _
            (hs.F_antitone hgt' (hs.piece_le_F _ hw'))
        rw [hconj_symm] at h0
        exact (map_eq_zero (starRingEnd ℂ)).mp h0
      · have hle : n + 1 - p ≤ q := by omega
        exact P.isRationalPolarization.orthogonal p u (hs.piece_le_F p hu) w
          (hs.F_antitone hle (hs.piece_le_F q hw))
    rw [horth, mul_zero]

end RationalPolarizations

/-! ### 2. Mixed Tensor Powers, Mumford–Tate Groups, and Hodge Groups -/

section MumfordTate

/-- Bundled pure $\mathbb{Z}$-Hodge structure of weight $m$, packaging its integral lattice `VZ`,
complexification `WC`, base-change witness `hBC : IsBaseChange ℂ ι`, and
`hs : HodgeStructure hBC m`. -/
structure BundledPureHodge (m : ℤ) : Type (max (u + 1) (w + 1)) where
  /-- Integral lattice. -/
  VZ : Type u
  /-- Complexified space. -/
  WC : Type w
  /-- Additive group structure on `VZ`. -/
  [instAddCommGroupVZ : AddCommGroup VZ]
  /-- Additive group structure on `WC`. -/
  [instAddCommGroupWC : AddCommGroup WC]
  /-- Complex vector space structure on `WC`. -/
  [instModuleWC : Module ℂ WC]
  /-- Lattice embedding `VZ →ₗ[ℤ] WC`. -/
  ι : VZ →ₗ[ℤ] WC
  /-- Complex base-change witness. -/
  hBC : IsBaseChange ℂ ι
  /-- Pure Hodge structure of weight `m`. -/
  hs : HodgeStructure hBC m

attribute [instance] BundledPureHodge.instAddCommGroupVZ
  BundledPureHodge.instAddCommGroupWC BundledPureHodge.instModuleWC

private noncomputable def unitLatticeMap : ULift.{u} ℤ →ₗ[ℤ] ULift.{w} ℂ :=
  (ULift.moduleEquiv : ULift.{w} ℂ ≃ₗ[ℂ] ℂ).symm.toLinearMap.restrictScalars ℤ ∘ₗ
    tateLatticeMap ∘ₗ (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap

private theorem isBaseChange_unitLatticeMap : IsBaseChange ℂ unitLatticeMap.{u, w} := by
  let e : ℂ ⊗[ℤ] ULift.{u} ℤ ≃ₗ[ℂ] ULift.{w} ℂ :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)).trans
      (isBaseChange_tateLatticeMap.equiv.trans (ULift.moduleEquiv : ULift.{w} ℂ ≃ₗ[ℂ] ℂ).symm)
  refine IsBaseChange.of_equiv e fun ⟨z⟩ ↦ ?_
  ext; simp only [e, unitLatticeMap, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, IsBaseChange.equiv_tmul,
    one_smul, LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    Function.comp_apply]

private noncomputable def unitHodgeStructure :
    HodgeStructure isBaseChange_unitLatticeMap.{u, w} 0 :=
  (tate 0).comap (ULift.moduleEquiv : ULift.{w} ℂ ≃ₗ[ℂ] ℂ) fun ⟨z⟩ ↦ by
    have hι1 : unitLatticeMap.{u, w} (ULift.up (1 : ℤ)) = ULift.up (1 : ℂ) :=
      ULift.ext (map_one (algebraMap ℤ ℂ))
    have hz : (ULift.up z : ULift.{w} ℂ) = z • unitLatticeMap.{u, w} (ULift.up (1 : ℤ)) := by
      rw [hι1]; exact ULift.ext (mul_one z).symm
    have hc : latticeConj isBaseChange_unitLatticeMap.{u, w} (ULift.up z) =
        ULift.up (starRingEnd ℂ z) := by
      rw [hz, map_smulₛₗ, latticeConj_ι, hι1]; exact ULift.ext (mul_one (starRingEnd ℂ z))
    have ht : z = z • tateLatticeMap 1 := by simp [tateLatticeMap]
    rw [latticeConjugation_toEquiv_apply, latticeConjugation_toEquiv_apply, hc]
    change starRingEnd ℂ z = latticeConj isBaseChange_tateLatticeMap z
    conv_rhs => rw [ht, map_smulₛₗ, latticeConj_ι]
    simp [tateLatticeMap]

private theorem mem_cast_unitHodgeStructure_piece {m : ℤ} (h : (0 : ℤ) = m) (p : ℤ)
    (x : ULift.{w} ℂ) :
    x ∈ (h ▸ unitHodgeStructure.{u, w}).piece p ↔ (p = 0 ∨ x = 0) := by
  subst h
  rw [unitHodgeStructure, HodgeStructureOn.comap_piece, Submodule.mem_comap]
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp, ULift.ext_iff]

/-- Iterated covariant tensor power $H^{\otimes a}$ of a pure $\mathbb{Z}$-Hodge structure `hs`
of weight $n$, carrying weight $a \cdot n$ (with $H^{\otimes 0} = \mathbb{Z}(0)$). -/
noncomputable def hodgeTensorPow {V : Type u} {Vℂ : Type w} [AddCommGroup V] [AddCommGroup Vℂ]
    [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) : ∀ a : ℕ, BundledPureHodge.{u, w} ((a : ℤ) * n)
  | 0 =>
    { VZ := ULift.{u} ℤ
      WC := ULift.{w} ℂ
      ι := unitLatticeMap
      hBC := isBaseChange_unitLatticeMap
      hs := (by simp : (0 : ℤ) = (0 : ℕ) * n) ▸ unitHodgeStructure }
  | a + 1 =>
    let prev := hodgeTensorPow hs a
    { VZ := V ⊗[ℤ] prev.VZ
      WC := Vℂ ⊗[ℂ] prev.WC
      ι := tensorLatticeMap ιℂ prev.ι
      hBC := isBaseChange_tensorLatticeMap hℂ prev.hBC
      hs := (by push_cast; ring : n + (a : ℤ) * n = ((a + 1 : ℕ) : ℤ) * n) ▸
        hs.tensorProduct prev.hs }

private theorem hodgeTensorPow_zero_piece {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) :
    (hodgeTensorPow hs 0).hs.piece p = if p = 0 then ⊤ else ⊥ := by
  split_ifs with hp
  · rw [eq_top_iff]; intro x _
    exact (mem_cast_unitHodgeStructure_piece _ p x).mpr (Or.inl hp)
  · rw [eq_bot_iff]; intro x hx
    rcases (mem_cast_unitHodgeStructure_piece _ p x).mp hx with rfl | hx0
    · exact absurd rfl hp
    · rw [hx0]; exact zero_mem _

/-- Iterated contravariant dual tensor power $(H^\vee)^{\otimes b}$ of weight $-b \cdot n$. -/
noncomputable def hodgeDualPow {V : Type u} {Vℂ : Type w} [AddCommGroup V] [Module.Free ℤ V]
    [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} (hs : HodgeStructure hℂ n) (b : ℕ) : BundledPureHodge.{u, w} ((b : ℤ) * (-n)) :=
  hodgeTensorPow hs.dual b

/-- Mixed tensor power $T^{a,b}(H) = H^{\otimes a} \otimes (H^\vee)^{\otimes b}$ of pure weight
$(a - b) n$. -/
noncomputable def hodgeMixedTensor {V : Type u} {Vℂ : Type w} [AddCommGroup V] [Module.Free ℤ V]
    [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} (hs : HodgeStructure hℂ n) (a b : ℕ) :
    BundledPureHodge.{u, w} (((a : ℤ) - (b : ℤ)) * n) :=
  let PA := hodgeTensorPow hs a
  let PB := hodgeDualPow hs b
  { VZ := PA.VZ ⊗[ℤ] PB.VZ
    WC := PA.WC ⊗[ℂ] PB.WC
    ι := tensorLatticeMap PA.ι PB.ι
    hBC := isBaseChange_tensorLatticeMap PA.hBC PB.hBC
    hs := (by ring : (a : ℤ) * n + (b : ℤ) * (-n) = ((a : ℤ) - (b : ℤ)) * n) ▸
      PA.hs.tensorProduct PB.hs }

private noncomputable def tensorPowComplexHom {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) :
    ∀ a : ℕ, (Vℂ ≃ₗ[ℂ] Vℂ) →* ((hodgeTensorPow hs a).WC ≃ₗ[ℂ] (hodgeTensorPow hs a).WC)
  | 0 => { toFun := fun _ ↦ LinearEquiv.refl ℂ (ULift.{w} ℂ), map_one' := rfl,
           map_mul' := fun _ _ ↦ rfl }
  | a + 1 =>
    let prev := tensorPowComplexHom hs a
    { toFun := fun g ↦ TensorProduct.congr g (prev g)
      map_one' := by
        apply LinearEquiv.toLinearMap_injective
        refine TensorProduct.ext' fun u v ↦ ?_
        change (1 : Vℂ ≃ₗ[ℂ] Vℂ) u ⊗ₜ[ℂ] prev 1 v = u ⊗ₜ[ℂ] v
        rw [map_one]; rfl
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearEquiv.toLinearMap_injective
        refine TensorProduct.ext' fun u v ↦ ?_
        change (g₁ * g₂) u ⊗ₜ[ℂ] prev (g₁ * g₂) v = g₁ (g₂ u) ⊗ₜ[ℂ] prev g₁ (prev g₂ v)
        rw [map_mul]; rfl }

private noncomputable def dualComplexEquivHom (Vℂ : Type w) [AddCommGroup Vℂ] [Module ℂ Vℂ] :
    (Vℂ ≃ₗ[ℂ] Vℂ) →* (Module.Dual ℂ Vℂ ≃ₗ[ℂ] Module.Dual ℂ Vℂ) where
  toFun g := LinearEquiv.ofLinearMap g.symm.toLinearMap.dualMap g.toLinearMap.dualMap
    (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp)
    (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp)
  map_one' := by ext φ x; rfl
  map_mul' _ _ := by ext φ x; rfl

/-- Covariant group homomorphism $\mathrm{GL}_{\mathbb{C}}(V_{\mathbb{C}}) \to
\mathrm{GL}_{\mathbb{C}}(T^{a,b}(V_{\mathbb{C}}))$ on mixed tensor powers. -/
noncomputable def mixedTensorComplexHom {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (a b : ℕ) :
    (Vℂ ≃ₗ[ℂ] Vℂ) →* ((hodgeMixedTensor hs a b).WC ≃ₗ[ℂ] (hodgeMixedTensor hs a b).WC) :=
  let hA := tensorPowComplexHom hs a
  let hB := (tensorPowComplexHom hs.dual b).comp (dualComplexEquivHom Vℂ)
  { toFun := fun g ↦ TensorProduct.congr (hA g) (hB g)
    map_one' := by
      apply LinearEquiv.toLinearMap_injective
      refine TensorProduct.ext' fun u v ↦ ?_
      change hA 1 u ⊗ₜ[ℂ] hB 1 v = u ⊗ₜ[ℂ] v
      rw [map_one, map_one]; rfl
    map_mul' := fun g₁ g₂ ↦ by
      apply LinearEquiv.toLinearMap_injective
      refine TensorProduct.ext' fun u v ↦ ?_
      change hA (g₁ * g₂) u ⊗ₜ[ℂ] hB (g₁ * g₂) v = hA g₁ (hA g₂ u) ⊗ₜ[ℂ] hB g₁ (hB g₂ v)
      rw [map_mul, map_mul]; rfl }

private theorem tensorPowComplexHom_deligneTorusRep {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : HodgeStructure hℂ n) (a : ℕ) (z : ℂˣ) :
    tensorPowComplexHom hs a (hs.deligneTorusRep z) =
      (hodgeTensorPow hs a).hs.deligneTorusRep z := by
  induction a with
  | zero =>
    let P := hodgeTensorPow hs 0
    have hend : (LinearMap.id : P.WC →ₗ[ℂ] P.WC) = P.hs.deligneTorusEnd z := by
      refine P.hs.deligneTorusEnd_unique z LinearMap.id fun p x hx ↦ ?_
      by_cases hp : p = 0
      · subst hp; simp
      · have hbot : P.hs.piece p = ⊥ := by rw [hodgeTensorPow_zero_piece]; simp [hp]
        rw [hbot] at hx; rw [(Submodule.mem_bot ℂ).mp hx, smul_zero, map_zero]
    ext x; exact (DFunLike.congr_fun hend x).trans (P.hs.deligneTorusRep_apply z x).symm
  | succ a ih =>
    let PA := hodgeTensorPow hs a
    let P := hodgeTensorPow hs (a + 1)
    let f : (Vℂ ⊗[ℂ] PA.WC) →ₗ[ℂ] (Vℂ ⊗[ℂ] PA.WC) := (TensorProduct.congr (hs.deligneTorusRep z)
      (tensorPowComplexHom hs a (hs.deligneTorusRep z))).toLinearMap
    have hend : f = P.hs.deligneTorusEnd z := by
      refine P.hs.deligneTorusEnd_unique z f fun p x hx ↦ ?_
      have hcast : ∀ (n₁ n₂ : ℤ) (h : n₁ = n₂)
          (H : HodgeStructure (isBaseChange_tensorLatticeMap hℂ PA.hBC) n₁),
          (h ▸ H).piece p = H.piece p := by intro _ _ h _; subst h; rfl
      rw [show P.hs.piece p = (hs.tensorProduct PA.hs).piece p from hcast _ _ _ _,
        HodgeStructure.tensorProduct_piece, HodgeStructureOn.tensorProduct_piece_eq_iSup] at hx
      let x' : Vℂ ⊗[ℂ] PA.WC := x
      let c : ℂ := (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (((a + 1 : ℕ) : ℤ) * n - p)
      have hmem : x' ∈ LinearMap.eqLocus f (c • LinearMap.id) :=
        (iSup_le fun r ↦ Submodule.map₂_le.mpr fun u hu v hv ↦ by
          change (hs.deligneTorusRep z u) ⊗ₜ[ℂ]
              (tensorPowComplexHom hs a (hs.deligneTorusRep z) v) = c • (u ⊗ₜ[ℂ] v)
          rw [ih, hs.deligneTorusRep_apply_of_mem z hu, PA.hs.deligneTorusRep_apply_of_mem z hv,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
          congr 1; congr 1
          have hcz : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero
          have hz1 : (z : ℂ) ^ (p - r) * (z : ℂ) ^ r = (z : ℂ) ^ p := by
            rw [← zpow_add₀ z.ne_zero]; congr 1; omega
          have hz2 : (starRingEnd ℂ (z : ℂ)) ^ ((a : ℤ) * n - (p - r)) *
              (starRingEnd ℂ (z : ℂ)) ^ (n - r) =
              (starRingEnd ℂ (z : ℂ)) ^ (((a + 1 : ℕ) : ℤ) * n - p) := by
            rw [← zpow_add₀ hcz]; congr 1; push_cast; ring
          dsimp only [c]; rw [← hz1, ← hz2]; ring) hx
      exact hmem
    ext x; exact (DFunLike.congr_fun hend x).trans (P.hs.deligneTorusRep_apply z x).symm

private theorem dualComplexEquivHom_deligneTorusRep {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (z : ℂˣ) :
    dualComplexEquivHom Vℂ (hs.deligneTorusRep z) = hs.dual.deligneTorusRep z := by
  have hend : (dualComplexEquivHom Vℂ (hs.deligneTorusRep z)).toLinearMap =
      hs.dual.deligneTorusEnd z := by
    refine hs.dual.deligneTorusEnd_unique z
      (dualComplexEquivHom Vℂ (hs.deligneTorusRep z)).toLinearMap fun p φ hφ ↦ ?_
    ext u
    change φ ((hs.deligneTorusRep z).symm u) =
      (((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (-n - p)) • φ) u
    refine hs.piece_induction_on
      (motive := fun u ↦ φ ((hs.deligneTorusRep z).symm u) =
        ((z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (-n - p)) * φ u) u
      (fun q v hv ↦ ?_) (fun v₁ v₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂, mul_add])
    rw [hs.deligneTorusRep_symm_apply, hs.deligneTorusEnd_apply_of_mem z⁻¹ hv, map_smul,
      smul_eq_mul]
    by_cases hqp : q = -p
    · subst hqp; congr 1
      simp only [Units.val_inv_eq_inv_val, map_inv₀, inv_zpow, ← zpow_neg]; congr 2 <;> omega
    · rw [HodgeStructure.dual_piece] at hφ
      rw [hs.apply_eq_zero_of_mem_piece_of_ne hv hφ hqp, mul_zero, mul_zero]
  apply LinearEquiv.ext; intro φ
  exact (DFunLike.congr_fun hend φ).trans (hs.dual.deligneTorusRep_apply z φ).symm

/-- Tensoriality of Deligne's torus representation on $T^{a,b}(H)$. -/
theorem mixedTensorComplexHom_deligneTorusRep {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (a b : ℕ) (z : ℂˣ) :
    mixedTensorComplexHom hs a b (hs.deligneTorusRep z) =
      (hodgeMixedTensor hs a b).hs.deligneTorusRep z := by
  let PA := hodgeTensorPow hs a
  let PB := hodgeTensorPow hs.dual b
  let P := hodgeMixedTensor hs a b
  have hA := tensorPowComplexHom_deligneTorusRep hs a z
  have hB : (tensorPowComplexHom hs.dual b) (dualComplexEquivHom Vℂ (hs.deligneTorusRep z)) =
      PB.hs.deligneTorusRep z := by
    rw [dualComplexEquivHom_deligneTorusRep]; exact tensorPowComplexHom_deligneTorusRep hs.dual b z
  let gL : (PA.WC ⊗[ℂ] PB.WC) →ₗ[ℂ] (PA.WC ⊗[ℂ] PB.WC) :=
    (mixedTensorComplexHom hs a b (hs.deligneTorusRep z)).toLinearMap
  have hend : gL = P.hs.deligneTorusEnd z := by
    refine P.hs.deligneTorusEnd_unique z gL fun p x hx ↦ ?_
    have hcast : ∀ (n₁ n₂ : ℤ) (h : n₁ = n₂)
        (H : HodgeStructure (isBaseChange_tensorLatticeMap PA.hBC PB.hBC) n₁),
        (h ▸ H).piece p = H.piece p := by intro _ _ h _; subst h; rfl
    rw [show P.hs.piece p = (PA.hs.tensorProduct PB.hs).piece p from hcast _ _ _ _,
      HodgeStructure.tensorProduct_piece, HodgeStructureOn.tensorProduct_piece_eq_iSup] at hx
    let x' : PA.WC ⊗[ℂ] PB.WC := x
    let c : ℂ := (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (((a : ℤ) - (b : ℤ)) * n - p)
    have hmem : x' ∈ LinearMap.eqLocus gL (c • LinearMap.id) :=
      (iSup_le fun r ↦ Submodule.map₂_le.mpr fun u hu v hv ↦ by
        change (tensorPowComplexHom hs a (hs.deligneTorusRep z) u) ⊗ₜ[ℂ]
            ((tensorPowComplexHom hs.dual b
              (dualComplexEquivHom Vℂ (hs.deligneTorusRep z))) v) = c • (u ⊗ₜ[ℂ] v)
        rw [hA, hB, PA.hs.deligneTorusRep_apply_of_mem z hu,
          PB.hs.deligneTorusRep_apply_of_mem z hv,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
        congr 1; congr 1
        have hcz : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero
        have hz1 : (z : ℂ) ^ (p - r) * (z : ℂ) ^ r = (z : ℂ) ^ p := by
          rw [← zpow_add₀ z.ne_zero]; congr 1; omega
        have hz2 : (starRingEnd ℂ (z : ℂ)) ^ ((b : ℤ) * (-n) - (p - r)) *
            (starRingEnd ℂ (z : ℂ)) ^ ((a : ℤ) * n - r) =
            (starRingEnd ℂ (z : ℂ)) ^ (((a : ℤ) - (b : ℤ)) * n - p) := by
          rw [← zpow_add₀ hcz]; congr 1; ring
        dsimp only [c]; rw [← hz1, ← hz2]; ring) hx
    exact hmem
  ext x; exact (DFunLike.congr_fun hend x).trans (P.hs.deligneTorusRep_apply z x).symm

private def FixesWeightZeroHodgeTensors {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (g : Vℂ ≃ₗ[ℂ] Vℂ) : Prop :=
  ∀ a b : ℕ, ((a : ℤ) - (b : ℤ)) * n = 0 →
    ∀ v : ℚ ⊗[ℤ] (hodgeMixedTensor hs a b).VZ,
      rationalToComplexLinearEquiv (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ)
        (hodgeMixedTensor hs a b).hBC (1 ⊗ₜ[ℚ] v) ∈ (hodgeMixedTensor hs a b).hs.piece 0 →
      mixedTensorComplexHom hs a b g
        (rationalToComplexLinearEquiv (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ)
          (hodgeMixedTensor hs a b).hBC (1 ⊗ₜ[ℚ] v)) =
        rationalToComplexLinearEquiv (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ)
          (hodgeMixedTensor hs a b).hBC (1 ⊗ₜ[ℚ] v)

private def StabilizesAllTensorSubstructures {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (g : Vℂ ≃ₗ[ℂ] Vℂ) : Prop :=
  ∀ (a b : ℕ) (W : RationalHodgeSubstructure
      (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ) (hodgeMixedTensor hs a b).hs),
    W.WC.map (mixedTensorComplexHom hs a b g).toLinearMap = W.WC

private theorem submodule_map_comp_eq {R M₁ M₂ M₃ : Type*} [CommSemiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂) (S : Submodule R M₁) :
    S.map (f ∘ₗ g) = (S.map g).map f := by ext; simp

/-- Complex **Mumford–Tate group** $\mathrm{MT}(H)(\mathbb{C}) \le
\mathrm{GL}_{\mathbb{C}}(V_{\mathbb{C}})$. -/
noncomputable def mumfordTateComplexGroup {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) : Subgroup (Vℂ ≃ₗ[ℂ] Vℂ) where
  carrier := { g | StabilizesAllTensorSubstructures hs g ∧ FixesWeightZeroHodgeTensors hs g }
  one_mem' := ⟨fun a b W ↦ by rw [map_one]; exact Submodule.map_id W.WC,
    fun a b _ v _ ↦ by rw [map_one]; rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨fun a b W ↦ by
      have hcomp : (mixedTensorComplexHom hs a b (g₁ * g₂)).toLinearMap =
          (mixedTensorComplexHom hs a b g₁).toLinearMap.comp
            (mixedTensorComplexHom hs a b g₂).toLinearMap := by rw [map_mul]; rfl
      rw [hcomp, submodule_map_comp_eq, hg₂.1 a b W, hg₁.1 a b W],
    fun a b hw v hv ↦ by
      rw [map_mul]
      change mixedTensorComplexHom hs a b g₁ (mixedTensorComplexHom hs a b g₂ _) = _
      rw [hg₂.2 a b hw v hv, hg₁.2 a b hw v hv]⟩
  inv_mem' {g} hg := ⟨fun a b W ↦ by
      have hmap := hg.1 a b W
      have hinv : (mixedTensorComplexHom hs a b g⁻¹).toLinearMap.comp
          (mixedTensorComplexHom hs a b g).toLinearMap = LinearMap.id := by
        ext x
        change ((mixedTensorComplexHom hs a b g⁻¹) * (mixedTensorComplexHom hs a b g)) x = x
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      calc W.WC.map (mixedTensorComplexHom hs a b g⁻¹).toLinearMap
          = (W.WC.map (mixedTensorComplexHom hs a b g).toLinearMap).map
              (mixedTensorComplexHom hs a b g⁻¹).toLinearMap := by rw [hmap]
        _ = W.WC.map ((mixedTensorComplexHom hs a b g⁻¹).toLinearMap.comp
              (mixedTensorComplexHom hs a b g).toLinearMap) := (submodule_map_comp_eq _ _ _).symm
        _ = W.WC := by rw [hinv, Submodule.map_id],
    fun a b hw v hv ↦ by
      rw [map_inv]
      exact (mixedTensorComplexHom hs a b g).injective (by simp [hg.2 a b hw v hv])⟩

/-- Rational **Mumford–Tate group** $\mathrm{MT}(H)(\mathbb{Q}) \le
\mathrm{GL}_{\mathbb{Q}}(V_{\mathbb{Q}})$. -/
noncomputable def mumfordTateGroup {V : Type u} {Vℚ : Type v} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ]
    [Module ℂ Vℂ] {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ} (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) : Subgroup (Vℚ ≃ₗ[ℚ] Vℚ) :=
  (mumfordTateComplexGroup hs).comap (rationalEquivToComplexHom hℚ hℂ)

private def FixesAllEvenHodgeTensors {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (g : Vℂ ≃ₗ[ℂ] Vℂ) : Prop :=
  ∀ (a b : ℕ) (p : ℤ), ((a : ℤ) - (b : ℤ)) * n = 2 * p →
    ∀ v : ℚ ⊗[ℤ] (hodgeMixedTensor hs a b).VZ,
      rationalToComplexLinearEquiv (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ)
        (hodgeMixedTensor hs a b).hBC (1 ⊗ₜ[ℚ] v) ∈ (hodgeMixedTensor hs a b).hs.piece p →
      mixedTensorComplexHom hs a b g
        (rationalToComplexLinearEquiv (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ)
          (hodgeMixedTensor hs a b).hBC (1 ⊗ₜ[ℚ] v)) =
        rationalToComplexLinearEquiv (TensorProduct.isBaseChange ℤ (hodgeMixedTensor hs a b).VZ ℚ)
          (hodgeMixedTensor hs a b).hBC (1 ⊗ₜ[ℚ] v)

/-- Complex **special Mumford–Tate (Hodge) group** $\mathrm{Hg}(H)(\mathbb{C}) \le
\mathrm{MT}(H)(\mathbb{C})$. -/
noncomputable def specialMumfordTateComplexGroup {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) : Subgroup (Vℂ ≃ₗ[ℂ] Vℂ) where
  carrier := { g | g ∈ mumfordTateComplexGroup hs ∧ FixesAllEvenHodgeTensors hs g }
  one_mem' := ⟨one_mem _, fun a b p _ v _ ↦ by rw [map_one]; rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨mul_mem hg₁.1 hg₂.1, fun a b p hw v hv ↦ by
    rw [map_mul]
    change mixedTensorComplexHom hs a b g₁ (mixedTensorComplexHom hs a b g₂ _) = _
    rw [hg₂.2 a b p hw v hv, hg₁.2 a b p hw v hv]⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, fun a b p hw v hv ↦ by
    rw [map_inv]
    exact (mixedTensorComplexHom hs a b g).injective (by simp [hg.2 a b p hw v hv])⟩

/-- Rational **special Mumford–Tate (Hodge) group** $\mathrm{Hg}(H)(\mathbb{Q}) \le
\mathrm{MT}(H)(\mathbb{Q})$. -/
noncomputable def specialMumfordTateGroup {V : Type u} {Vℚ : Type v} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ]
    [Module ℂ Vℂ] {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ} (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) : Subgroup (Vℚ ≃ₗ[ℚ] Vℚ) :=
  (specialMumfordTateComplexGroup hs).comap (rationalEquivToComplexHom hℚ hℂ)

/-- Inclusion $\mathrm{Hg}(H)(\mathbb{Q}) \le \mathrm{MT}(H)(\mathbb{Q})$. -/
theorem specialMumfordTateGroup_le_mumfordTateGroup {V : Type u} {Vℚ : Type v} {Vℂ : Type w}
    [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) :
    specialMumfordTateGroup hℚ hℂ hs ≤ mumfordTateGroup hℚ hℂ hs :=
  fun _ hg ↦ hg.1

/-- Deligne's torus representation factors through $\mathrm{MT}(H)(\mathbb{C})$. -/
theorem deligneTorusRep_mem_mumfordTateComplexGroup {V : Type u} {Vℂ : Type w} [AddCommGroup V]
    [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) (z : ℂˣ) :
    hs.deligneTorusRep z ∈ mumfordTateComplexGroup hs := by
  refine ⟨fun a b W ↦ ?_, fun a b hw v hv ↦ ?_⟩
  · let P := hodgeMixedTensor hs a b
    rw [mixedTensorComplexHom_deligneTorusRep hs a b z]
    have hsub : ∀ z' : ℂˣ, W.WC.map (P.hs.deligneTorusRep z').toLinearMap ≤ W.WC := fun z' ↦ by
      conv_lhs => rw [W.WC_eq_iSup_inf_piece]
      rw [Submodule.map_iSup]; refine iSup_le fun p ↦ ?_
      rintro _ ⟨x, ⟨hxW, hxp⟩, rfl⟩
      rw [LinearEquiv.coe_toLinearMap, P.hs.deligneTorusRep_apply_of_mem z' hxp]
      exact W.WC.smul_mem _ hxW
    apply le_antisymm (hsub z)
    intro x hx
    refine ⟨(P.hs.deligneTorusRep z⁻¹) x, hsub z⁻¹ ⟨x, hx, rfl⟩, ?_⟩
    change ((P.hs.deligneTorusRep z) * (P.hs.deligneTorusRep z⁻¹)) x = x
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  · have hscalar :
        (z : ℂ) ^ (0 : ℤ) * (starRingEnd ℂ (z : ℂ)) ^ (((a : ℤ) - (b : ℤ)) * n - 0) = 1 := by
      rw [hw, sub_zero, zpow_zero, zpow_zero, mul_one]
    rw [mixedTensorComplexHom_deligneTorusRep hs a b z,
      (hodgeMixedTensor hs a b).hs.deligneTorusRep_apply_of_mem z hv, hscalar, one_smul]

/-- The unit circle $U(1)$ under `deligneTorusRep` lands in $\mathrm{Hg}(H)(\mathbb{C})$. -/
theorem deligneTorusRep_mem_specialMumfordTateComplexGroup_of_norm_eq_one {V : Type u}
    {Vℂ : Type w} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ]
    [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n)
    {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    hs.deligneTorusRep z ∈ specialMumfordTateComplexGroup hs := by
  refine ⟨deligneTorusRep_mem_mumfordTateComplexGroup hs z, fun a b p hw v hv ↦ ?_⟩
  have hscalar : (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ (((a : ℤ) - (b : ℤ)) * n - p) = 1 := by
    rw [hw, show 2 * p - p = p by omega, ← mul_zpow, Complex.mul_conj', hz]
    norm_num
  rw [mixedTensorComplexHom_deligneTorusRep hs a b z,
    (hodgeMixedTensor hs a b).hs.deligneTorusRep_apply_of_mem z hv, hscalar, one_smul]

/-- The Weil operator $C_H = h_H(i)$ belongs to $\mathrm{Hg}(H)(\mathbb{C})$. -/
theorem weilOperatorEquiv_mem_specialMumfordTateComplexGroup {V : Type u} {Vℂ : Type w}
    [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (hs : HodgeStructure hℂ n) :
    hs.weilOperatorEquiv ∈ specialMumfordTateComplexGroup hs := by
  rw [← hs.deligneTorusRep_deligneUnitI]
  exact deligneTorusRep_mem_specialMumfordTateComplexGroup_of_norm_eq_one hs (by simp)

private theorem eq_one_of_fixes_tate_generator_aux (m : ℤ) (g : ℂ ≃ₗ[ℂ] ℂ)
    {VQ : Type*} [AddCommGroup VQ] [Module ℚ VQ]
    {ιQ : (hodgeMixedTensor (tate m) 1 0).VZ →ₗ[ℤ] VQ} (hQ : IsBaseChange ℚ ιQ)
    (hfix :
      let P := hodgeMixedTensor (tate m) 1 0
      let u₀ : P.VZ := ((1 : ℤ) ⊗ₜ[ℤ] ULift.up (1 : ℤ)) ⊗ₜ[ℤ] ULift.up (1 : ℤ)
      rationalToComplexLinearEquiv hQ P.hBC (1 ⊗ₜ[ℚ] ιQ u₀) ∈ P.hs.piece (-m) →
      mixedTensorComplexHom (tate m) 1 0 g
        (rationalToComplexLinearEquiv hQ P.hBC (1 ⊗ₜ[ℚ] ιQ u₀)) =
        rationalToComplexLinearEquiv hQ P.hBC (1 ⊗ₜ[ℚ] ιQ u₀)) :
    g = 1 := by
  let PA0 := hodgeTensorPow (tate m) 0
  let PA1 := hodgeTensorPow (tate m) 1
  let PB0 := hodgeDualPow (tate m) 0
  let P := hodgeMixedTensor (tate m) 1 0
  let uA0 : PA0.VZ := ULift.up (1 : ℤ)
  let uA1 : PA1.VZ := (1 : ℤ) ⊗ₜ[ℤ] uA0
  let uB0 : PB0.VZ := ULift.up (1 : ℤ)
  let u₀ : P.VZ := uA1 ⊗ₜ[ℤ] uB0
  let wA0 : PA0.WC := ULift.up (1 : ℂ)
  let wA1 : PA1.WC := (1 : ℂ) ⊗ₜ[ℂ] wA0
  let wB0 : PB0.WC := ULift.up (1 : ℂ)
  let w₀ : P.WC := wA1 ⊗ₜ[ℂ] wB0
  let x₀ : P.WC := rationalToComplexLinearEquiv hQ P.hBC (1 ⊗ₜ[ℚ] ιQ u₀)
  have hA0_ι : PA0.ι uA0 = wA0 := ULift.ext (map_one (algebraMap ℤ ℂ))
  have hA1_ι : PA1.ι uA1 = wA1 := by
    change tensorLatticeMap tateLatticeMap PA0.ι ((1 : ℤ) ⊗ₜ[ℤ] uA0) = (1 : ℂ) ⊗ₜ[ℂ] wA0
    rw [tensorLatticeMap_tmul, hA0_ι]; congr 1; exact map_one (algebraMap ℤ ℂ)
  have hB0_ι : PB0.ι uB0 = wB0 := ULift.ext (map_one (algebraMap ℤ ℂ))
  have hx₀_val : x₀ = w₀ := by
    change rationalToComplexLinearEquiv hQ P.hBC (1 ⊗ₜ[ℚ] ιQ u₀) = wA1 ⊗ₜ[ℂ] wB0
    rw [rationalToComplexLinearEquiv_one_tmul_ι hQ P.hBC u₀]
    change tensorLatticeMap PA1.ι PB0.ι (uA1 ⊗ₜ[ℤ] uB0) = wA1 ⊗ₜ[ℂ] wB0
    rw [tensorLatticeMap_tmul, hA1_ι, hB0_ι]
  have h1 : (1 : ℂ) ∈ (tate m).piece (-m) := by simp
  have hu1 : wA0 ∈ PA0.hs.piece 0 := by rw [hodgeTensorPow_zero_piece]; trivial
  have hA : wA1 ∈ PA1.hs.piece (-m) := by
    have hcast1 : ∀ (n₁ n₂ : ℤ) (h : n₁ = n₂)
        (H : HodgeStructure (isBaseChange_tensorLatticeMap isBaseChange_tateLatticeMap PA0.hBC) n₁),
        (h ▸ H).piece (-m) = H.piece (-m) := by intro _ _ h _; subst h; rfl
    have hmem : ((1 : ℂ) ⊗ₜ[ℂ] wA0 : ℂ ⊗[ℂ] PA0.WC) ∈
        ((tate m).tensorProduct PA0.hs).piece (-m) := by
      rw [HodgeStructure.tensorProduct_piece, show (-m : ℤ) = -m + 0 by omega]
      exact HodgeStructureOn.tmul_mem_tensorProduct (tate m) PA0.hs h1 hu1
    exact (hcast1 _ _ _ _).symm ▸ hmem
  have hB : wB0 ∈ PB0.hs.piece 0 := by
    change wB0 ∈ (hodgeTensorPow (tate m).dual 0).hs.piece 0
    rw [hodgeTensorPow_zero_piece]; trivial
  have hx₀_piece : x₀ ∈ P.hs.piece (-m) := by
    rw [hx₀_val]
    have hcastM : ∀ (n₁ n₂ : ℤ) (h : n₁ = n₂)
        (H : HodgeStructure (isBaseChange_tensorLatticeMap PA1.hBC PB0.hBC) n₁),
        (h ▸ H).piece (-m) = H.piece (-m) := by intro _ _ h _; subst h; rfl
    have hmem : (wA1 ⊗ₜ[ℂ] wB0 : PA1.WC ⊗[ℂ] PB0.WC) ∈
        (PA1.hs.tensorProduct PB0.hs).piece (-m) := by
      rw [HodgeStructure.tensorProduct_piece, show (-m : ℤ) = -m + 0 by omega]
      exact HodgeStructureOn.tmul_mem_tensorProduct PA1.hs PB0.hs hA hB
    exact (hcastM _ _ _ _).symm ▸ hmem
  have hfix' : mixedTensorComplexHom (tate m) 1 0 g x₀ = x₀ := hfix hx₀_piece
  rw [hx₀_val] at hfix'
  have hg1 : g 1 = 1 := by
    let e0A : PA0.WC ≃ₗ[ℂ] ℂ := ULift.moduleEquiv
    let e0B : PB0.WC ≃ₗ[ℂ] ℂ := ULift.moduleEquiv
    let e1 : PA1.WC ≃ₗ[ℂ] ℂ :=
      (TensorProduct.congr (LinearEquiv.refl ℂ ℂ) e0A).trans (TensorProduct.rid ℂ ℂ)
    let e2 : P.WC ≃ₗ[ℂ] ℂ := (TensorProduct.congr e1 e0B).trans (TensorProduct.rid ℂ ℂ)
    have he2 : ∀ c : ℂ, e2 (((c ⊗ₜ[ℂ] wA0 : PA1.WC) ⊗ₜ[ℂ] wB0) : P.WC) = c := fun c ↦ by
      change (TensorProduct.rid ℂ ℂ)
        ((TensorProduct.rid ℂ ℂ) (c ⊗ₜ[ℂ] e0A wA0) ⊗ₜ[ℂ] e0B wB0) = c
      have heA : e0A wA0 = 1 := rfl
      have heB : e0B wB0 = 1 := rfl
      rw [heA, heB, TensorProduct.rid_tmul, one_smul, TensorProduct.rid_tmul, one_smul]
    have hfix'' : (((g 1 ⊗ₜ[ℂ] wA0 : PA1.WC) ⊗ₜ[ℂ] wB0) : P.WC) =
        (((1 ⊗ₜ[ℂ] wA0 : PA1.WC) ⊗ₜ[ℂ] wB0) : P.WC) := hfix'
    simpa only [he2] using congrArg e2 hfix''
  ext z
  change g z = z; rw [show z = z • (1 : ℂ) by simp, map_smul, hg1, smul_eq_mul, mul_one]

/-- On $\mathbb{Z}(0)$, $\mathrm{MT}(\mathbb{Z}(0))(\mathbb{C})$ is trivial. -/
theorem subsingleton_mumfordTateComplexGroup_tate_zero :
    Subsingleton (mumfordTateComplexGroup (tate 0)) :=
  ⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ Subtype.ext <|
    (eq_one_of_fixes_tate_generator_aux 0 g₁ (TensorProduct.isBaseChange ℤ _ ℚ)
        (by simpa using hg₁.2 1 0 (by simp) _)).trans
      (eq_one_of_fixes_tate_generator_aux 0 g₂ (TensorProduct.isBaseChange ℤ _ ℚ)
        (by simpa using hg₂.2 1 0 (by simp) _)).symm⟩

/-- On $\mathbb{Z}(1)$, $\mathrm{Hg}(\mathbb{Z}(1))(\mathbb{C})$ is trivial. -/
theorem subsingleton_specialMumfordTateComplexGroup_tate_one :
    Subsingleton (specialMumfordTateComplexGroup (tate 1)) :=
  ⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ Subtype.ext <|
    (eq_one_of_fixes_tate_generator_aux 1 g₁ (TensorProduct.isBaseChange ℤ _ ℚ)
        (hg₁.2 1 0 (-1) (by ring) _)).trans
      (eq_one_of_fixes_tate_generator_aux 1 g₂ (TensorProduct.isBaseChange ℤ _ ℚ)
        (hg₂.2 1 0 (-1) (by ring) _)).symm⟩

private theorem special_lt_mt_tate_one_aux {VQ : Type*} [AddCommGroup VQ] [Module ℚ VQ]
    {ιQ : ℤ →ₗ[ℤ] VQ} (hℚ : IsBaseChange ℚ ιQ) :
    specialMumfordTateGroup hℚ isBaseChange_tateLatticeMap (tate 1) <
      mumfordTateGroup hℚ isBaseChange_tateLatticeMap (tate 1) := by
  refine lt_of_le_of_ne
    (specialMumfordTateGroup_le_mumfordTateGroup hℚ isBaseChange_tateLatticeMap (tate 1)) ?_
  intro heq
  let gℚ : VQ ≃ₗ[ℚ] VQ :=
    LinearEquiv.ofLinearMap ((4 : ℚ) • LinearMap.id) (((4 : ℚ)⁻¹) • LinearMap.id)
      (LinearMap.ext fun x ↦ by simp [smul_smul])
      (LinearMap.ext fun x ↦ by simp [smul_smul])
  let r : ℝˣ := Units.mk0 (1 / 2 : ℝ) (by norm_num)
  let z : ℂˣ := Units.map Complex.ofRealHom.toMonoidHom r
  have hC : rationalEquivToComplexHom hℚ isBaseChange_tateLatticeMap gℚ =
      (tate 1).deligneTorusRep z := by
    ext w
    change rationalMapToComplex hℚ isBaseChange_tateLatticeMap hℚ isBaseChange_tateLatticeMap
        ((4 : ℚ) • LinearMap.id) w = (tate 1).deligneTorusRep z w
    rw [rationalMapToComplex_smul, rationalMapToComplex_id,
      (tate 1).deligneTorusRep_ofReal_apply r w, LinearMap.smul_apply, LinearMap.id_apply]
    congr 1; simp [r]; norm_num
  have hmem_MT : gℚ ∈ mumfordTateGroup hℚ isBaseChange_tateLatticeMap (tate 1) := by
    change rationalEquivToComplexHom hℚ isBaseChange_tateLatticeMap gℚ ∈
      mumfordTateComplexGroup (tate 1)
    rw [hC]; exact deligneTorusRep_mem_mumfordTateComplexGroup (tate 1) z
  have hmem_Hg : gℚ ∈ specialMumfordTateGroup hℚ isBaseChange_tateLatticeMap (tate 1) :=
    heq ▸ hmem_MT
  have hone : (⟨rationalEquivToComplexHom hℚ isBaseChange_tateLatticeMap gℚ, hmem_Hg⟩ :
      specialMumfordTateComplexGroup (tate 1)) = 1 :=
    @Subsingleton.elim _ subsingleton_specialMumfordTateComplexGroup_tate_one _ _
  have hval := congrArg (fun u : specialMumfordTateComplexGroup (tate 1) ↦ (u.1 : ℂ ≃ₗ[ℂ] ℂ) 1)
    hone
  change (rationalEquivToComplexHom hℚ isBaseChange_tateLatticeMap gℚ) 1 = 1 at hval
  rw [hC, (tate 1).deligneTorusRep_ofReal_apply r 1] at hval
  simp [r] at hval; norm_num at hval

/-- Strict separation witness $\mathrm{Hg}(\mathbb{Z}(1))(\mathbb{Q}) <
\mathrm{MT}(\mathbb{Z}(1))(\mathbb{Q})$. -/
theorem specialMumfordTateGroup_lt_mumfordTateGroup_tate_one :
    specialMumfordTateGroup (TensorProduct.isBaseChange ℤ ℤ ℚ)
        isBaseChange_tateLatticeMap (tate 1) <
      mumfordTateGroup (TensorProduct.isBaseChange ℤ ℤ ℚ)
        isBaseChange_tateLatticeMap (tate 1) :=
  special_lt_mt_tate_one_aux (TensorProduct.isBaseChange ℤ ℤ ℚ)

end MumfordTate

/-! ### 3. Griffiths Period Domains as Real Homogeneous Spaces and Horizontal Distributions -/

private theorem hodgeStructureOn_ext {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ω : Conjugation W} {m : ℤ} {hs₁ hs₂ : HodgeStructureOn W ω m}
    (h : ∀ p : ℤ, hs₁.F p = hs₂.F p) : hs₁ = hs₂ := by
  cases hs₁; cases hs₂; congr; exact funext h

section HomogeneousPeriodDomain

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
  {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}

/-- Left action of $g \in G_{\mathbb{R}} = \mathrm{Aut}(V_{\mathbb{R}}, Q_{\mathbb{R}})$ on a
Griffiths period-domain point $D \in \mathcal{D}$. -/
noncomputable def realActPeriodPoint (g : realIsometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) : PeriodDomain.Point hℂ n Qint htype where
  hs := D.hs.comap (realIsometryToComplex hℂ Qint g⁻¹ : Vℂ ≃ₗ[ℂ] Vℂ)
    (fun x ↦ by
      simpa only [latticeConjugation_toEquiv_apply] using
        realIsometryToComplex_commutes_conj hℂ Qint g⁻¹ x)
  htype_weight := D.htype_weight
  pol :=
    { symm_weight := D.pol.symm_weight
      nondegenerate := D.pol.nondegenerate
      orthogonal := fun p x hx y hy ↦ by
        rw [HodgeStructureOn.comap_F, Submodule.mem_comap] at hx hy
        have hiso := LinearMap.BilinForm.mem_isometryGroup_iff.mp
          (realIsometryToComplex hℂ Qint g⁻¹).2 x y
        rw [← hiso]; exact D.pol.orthogonal p _ hx _ hy
      positive := fun p x hx hx0 ↦ by
        rw [HodgeStructureOn.comap_piece, Submodule.mem_comap] at hx
        let gC : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g⁻¹
        have hx'0 : gC x ≠ 0 := gC.map_ne_zero_iff.mpr hx0
        have hpos := D.pol.positive p (gC x) hx hx'0
        have hconj := (realIsometryToComplex_commutes_conj hℂ Qint g⁻¹ x).symm
        rw [hconj] at hpos
        have hiso := LinearMap.BilinForm.mem_isometryGroup_iff.mp
          (realIsometryToComplex hℂ Qint g⁻¹).2 x (latticeConj hℂ x)
        exact (congrArg (Complex.I ^ (2 * p - n) * ·) hiso) ▸ hpos }
  hodge_numbers := fun p ↦ by
    let gC : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g
    let gInv : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g⁻¹
    have hmul : realIsometryToComplex hℂ Qint g⁻¹ * realIsometryToComplex hℂ Qint g = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have hinv : gInv.symm = gC := by
      ext x; refine gInv.injective ?_; rw [gInv.apply_symm_apply]
      exact (congrArg (fun u : LinearMap.BilinForm.isometryGroup (bilinForm hℂ Qint) ↦
        (u.1 : Vℂ ≃ₗ[ℂ] Vℂ) x) hmul).symm
    rw [HodgeStructureOn.hodgeNumber_def, HodgeStructureOn.comap_piece,
      Submodule.comap_equiv_eq_map_symm, hinv, LinearEquiv.finrank_map_eq,
      ← HodgeStructureOn.hodgeNumber_def, D.hodge_numbers p]

@[simp, grind =]
theorem realActPeriodPoint_hs_F (g : realIsometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) (p : ℤ) :
    (realActPeriodPoint g D).hs.F p =
      (D.hs.F p).map (realIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ).toLinearMap := by
  dsimp only [realActPeriodPoint]
  rw [HodgeStructureOn.comap_F, Submodule.comap_equiv_eq_map_symm]
  let gInv : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g⁻¹
  have hmul : realIsometryToComplex hℂ Qint g⁻¹ * realIsometryToComplex hℂ Qint g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  congr 1; apply LinearMap.ext; intro x
  change gInv.symm x = (realIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ) x
  refine gInv.injective ?_; rw [gInv.apply_symm_apply]
  exact (congrArg (fun u : LinearMap.BilinForm.isometryGroup (bilinForm hℂ Qint) ↦
    (u.1 : Vℂ ≃ₗ[ℂ] Vℂ) x) hmul).symm

@[simp]
theorem realActPeriodPoint_one (D : PeriodDomain.Point hℂ n Qint htype) :
    realActPeriodPoint (1 : realIsometryGroup Qint) D = D := by
  refine PeriodDomain.Point.ext (hodgeStructureOn_ext fun p ↦ ?_)
  rw [realActPeriodPoint_hs_F, map_one]; exact Submodule.map_id (D.hs.F p)

theorem realActPeriodPoint_mul (g₁ g₂ : realIsometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) :
    realActPeriodPoint (g₁ * g₂) D = realActPeriodPoint g₁ (realActPeriodPoint g₂ D) := by
  refine PeriodDomain.Point.ext (hodgeStructureOn_ext fun p ↦ ?_)
  rw [realActPeriodPoint_hs_F, realActPeriodPoint_hs_F, realActPeriodPoint_hs_F, map_mul]
  exact submodule_map_comp_eq _ _ (D.hs.F p)

@[simp]
theorem toCompactDual_realActPeriodPoint (g : realIsometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) :
    (realActPeriodPoint g D).toCompactDual =
      (realIsometryToComplex hℂ Qint g) • D.toCompactDual := by
  refine CompactDual.Point.ext fun p ↦ ?_
  rw [PeriodDomain.Point.toCompactDual_F, realActPeriodPoint_hs_F, CompactDual.Point.smul_F,
    PeriodDomain.Point.toCompactDual_F]

/-- Compact real isotropy subgroup $V_D = \mathrm{Stab}_{G_{\mathbb{R}}}(D) \le G_{\mathbb{R}}$. -/
noncomputable def realPeriodStabilizer (D : PeriodDomain.Point hℂ n Qint htype) :
    Subgroup (realIsometryGroup Qint) where
  carrier := { g | realActPeriodPoint g D = D }
  one_mem' := realActPeriodPoint_one D
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change realActPeriodPoint (g₁ * g₂) D = D; rw [realActPeriodPoint_mul, h₂, h₁]
  inv_mem' {g} hg := by
    change realActPeriodPoint g⁻¹ D = D
    calc realActPeriodPoint g⁻¹ D
        = realActPeriodPoint g⁻¹ (realActPeriodPoint g D) := by rw [hg]
      _ = realActPeriodPoint (g⁻¹ * g) D := (realActPeriodPoint_mul g⁻¹ g D).symm
      _ = D := by rw [inv_mul_cancel, realActPeriodPoint_one]

/-- $G_{\mathbb{R}}$-orbit $G_{\mathbb{R}} \cdot D \subseteq \mathcal{D}$. -/
noncomputable def realPeriodOrbit (D : PeriodDomain.Point hℂ n Qint htype) :
    Set (PeriodDomain.Point hℂ n Qint htype) :=
  Set.range fun g : realIsometryGroup Qint ↦ realActPeriodPoint g D

/-- Canonical homogeneous-space bijection $G_{\mathbb{R}} / V_D \xrightarrow{\sim} G_{\mathbb{R}}
\cdot D \subseteq \mathcal{D}$. -/
noncomputable def realPeriodOrbitEquivQuotient (D : PeriodDomain.Point hℂ n Qint htype) :
    (realIsometryGroup Qint ⧸ realPeriodStabilizer D) ≃ realPeriodOrbit D := by
  let instAct : MulAction (realIsometryGroup Qint) (PeriodDomain.Point hℂ n Qint htype) :=
    { smul := realActPeriodPoint
      one_smul := realActPeriodPoint_one
      mul_smul := realActPeriodPoint_mul }
  exact (@MulAction.orbitEquivQuotientStabilizer (realIsometryGroup Qint)
    (PeriodDomain.Point hℂ n Qint htype) _ instAct D).symm

/-- An element $g \in G_{\mathbb{R}}$ lies in $V_D$ iff $g_{\mathbb{C}}$ is a Hodge endomorphism. -/
theorem mem_realPeriodStabilizer_iff_isMorphism (D : PeriodDomain.Point hℂ n Qint htype)
    (g : realIsometryGroup Qint) :
    g ∈ realPeriodStabilizer D ↔
      HodgeStructureOn.IsMorphism D.hs D.hs
        (realIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ).toLinearMap := by
  let gC : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g
  constructor
  · intro hg
    have hF : ∀ p : ℤ, (D.hs.F p).map gC.toLinearMap = D.hs.F p := fun p ↦ by
      rw [← realActPeriodPoint_hs_F]; exact congrArg (fun P ↦ P.hs.F p) hg
    exact ⟨fun x ↦ by
        simpa only [latticeConjugation_toEquiv_apply, LinearEquiv.coe_coe] using
          realIsometryToComplex_commutes_conj hℂ Qint g x,
      fun p ↦ (hF p).le⟩
  · intro hmor
    refine PeriodDomain.Point.ext (hodgeStructureOn_ext fun p ↦ ?_)
    rw [realActPeriodPoint_hs_F]
    apply le_antisymm (hmor.2 p)
    intro y hy
    obtain ⟨x, rfl⟩ := gC.surjective y
    have htop : x ∈ D.hs.F p ⊔ D.hs.conjF (n + 1 - p) := by
      rw [(D.hs.isCompl_F_conjF p).sup_eq_top]; trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp htop
    have hg1 : gC x₁ ∈ D.hs.F p := hmor.2 p ⟨x₁, hx₁, rfl⟩
    have hg2_F : gC x₂ ∈ D.hs.F p := by
      have hsum : gC x₁ + gC x₂ ∈ D.hs.F p := by simpa only [map_add] using hy
      simpa using sub_mem hsum hg1
    have hg2_conj : gC x₂ ∈ D.hs.conjF (n + 1 - p) := by
      rw [HodgeStructureOn.mem_conjF_iff, latticeConjugation_toEquiv_apply] at hx₂ ⊢
      rw [← realIsometryToComplex_commutes_conj hℂ Qint g x₂]
      exact hmor.2 (n + 1 - p) ⟨_, hx₂, rfl⟩
    have hg2_zero : gC x₂ = 0 :=
      (Submodule.mem_bot ℂ).mp
        ((D.hs.isCompl_F_conjF p).inf_eq_bot ▸ ⟨hg2_F, hg2_conj⟩)
    have hx2_zero : x₂ = 0 := gC.injective (hg2_zero.trans (map_zero gC).symm)
    rw [hx2_zero, add_zero]
    exact ⟨x₁, hx₁, rfl⟩

/-- Parabolic intersection characterization $V_D = G_{\mathbb{R}} \cap P_D$. -/
theorem mem_realPeriodStabilizer_iff_mem_compactDualStabilizer
    (D : PeriodDomain.Point hℂ n Qint htype) (g : realIsometryGroup Qint) :
    g ∈ realPeriodStabilizer D ↔
      realIsometryToComplex hℂ Qint g ∈
        MulAction.stabilizer (LinearMap.BilinForm.isometryGroup (bilinForm hℂ Qint))
          D.toCompactDual := by
  rw [realPeriodStabilizer]
  change realActPeriodPoint g D = D ↔
    (realIsometryToComplex hℂ Qint g) • D.toCompactDual = D.toCompactDual
  rw [← toCompactDual_realActPeriodPoint]
  exact (PeriodDomain.Point.toCompactDual_injective hℂ n Qint htype).eq_iff.symm

/-- Canonical bundled `Polarization` attached to a period-domain point $D \in \mathcal{D}$. -/
def periodPointPolarization (D : PeriodDomain.Point hℂ n Qint htype) :
    Polarization hℂ D.hs :=
  ⟨Qint, D.pol⟩

/-- Unitarity of $V_D$ with respect to the Hermitian Hodge form $h_D$. -/
theorem hodgeForm_realPeriodStabilizer (D : PeriodDomain.Point hℂ n Qint htype)
    {g : realIsometryGroup Qint} (hg : g ∈ realPeriodStabilizer D) (u v : Vℂ) :
    (periodPointPolarization D).hodgeForm
        ((realIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ) u)
        ((realIsometryToComplex hℂ Qint g : Vℂ ≃ₗ[ℂ] Vℂ) v) =
      (periodPointPolarization D).hodgeForm u v := by
  have hmor := (mem_realPeriodStabilizer_iff_isMorphism D g).mp hg
  let gC : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g
  have hcomm_conj := realIsometryToComplex_commutes_conj hℂ Qint g u
  have hcomm_weil : gC (D.hs.weilOperator (latticeConj hℂ u)) =
      D.hs.weilOperator (gC (latticeConj hℂ u)) := by
    have hdel := hmor.commutes_deligneTorusEnd deligneUnitI (latticeConj hℂ u)
    simpa only [HodgeStructureOn.deligneTorusEnd_deligneUnitI, LinearEquiv.coe_coe] using hdel
  rw [Polarization.hodgeForm_apply, Polarization.hodgeForm_apply, periodPointPolarization,
    Polarization.Q_def, ← hcomm_conj, ← hcomm_weil]
  exact LinearMap.BilinForm.mem_isometryGroup_iff.mp
    (realIsometryToComplex hℂ Qint g).2 (D.hs.weilOperator (latticeConj hℂ u)) v

/-- Griffiths's horizontal tangent space $\mathfrak{g}_D^{-1, 1}$ at $D \in \mathcal{D}$. -/
noncomputable def periodHorizontalTangent (D : PeriodDomain.Point hℂ n Qint htype) :
    Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) :=
  (periodPointPolarization D).horizontalSubspace

/-- $G_{\mathbb{R}}$-equivariance of the horizontal tangent distribution. -/
theorem periodHorizontalTangent_realAct (g : realIsometryGroup Qint)
    (D : PeriodDomain.Point hℂ n Qint htype) :
    let gC : Vℂ ≃ₗ[ℂ] Vℂ := realIsometryToComplex hℂ Qint g
    periodHorizontalTangent (realActPeriodPoint g D) =
      (periodHorizontalTangent D).map
        (LinearEquiv.arrowCongr gC gC : (Vℂ →ₗ[ℂ] Vℂ) ≃ₗ[ℂ] (Vℂ →ₗ[ℂ] Vℂ)).toLinearMap := by
  intro gC
  have hmul_left : realIsometryToComplex hℂ Qint g⁻¹ * realIsometryToComplex hℂ Qint g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hmul_right : realIsometryToComplex hℂ Qint g * realIsometryToComplex hℂ Qint g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hinv_left : ∀ z : Vℂ,
      (realIsometryToComplex hℂ Qint g⁻¹ : Vℂ ≃ₗ[ℂ] Vℂ) (gC z) = z := fun z ↦
    congrArg (fun u : LinearMap.BilinForm.isometryGroup (bilinForm hℂ Qint) ↦
      (u.1 : Vℂ ≃ₗ[ℂ] Vℂ) z) hmul_left
  have hsymm_eq : ∀ z : Vℂ,
      (realIsometryToComplex hℂ Qint g⁻¹ : Vℂ ≃ₗ[ℂ] Vℂ) z = gC.symm z := fun z ↦
    gC.injective <| by
      rw [gC.apply_symm_apply]
      exact congrArg (fun u : LinearMap.BilinForm.isometryGroup (bilinForm hℂ Qint) ↦
        (u.1 : Vℂ ≃ₗ[ℂ] Vℂ) z) hmul_right
  ext Y
  rw [periodHorizontalTangent, periodHorizontalTangent]
  simp only [Polarization.mem_horizontalSubspace_iff, Polarization.mem_infinitesimalIsometries_iff,
    periodPointPolarization, Polarization.Q_def, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  have hiso_g := LinearMap.BilinForm.mem_isometryGroup_iff.mp (realIsometryToComplex hℂ Qint g).2
  constructor
  · rintro ⟨hisoY, hpieceY⟩
    refine ⟨gC.symm.toLinearMap ∘ₗ Y ∘ₗ gC.toLinearMap, ⟨fun u v ↦ ?_, ?_⟩, ?_⟩
    · change bilinForm hℂ Qint (gC.symm (Y (gC u))) v +
        bilinForm hℂ Qint u (gC.symm (Y (gC v))) = 0
      rw [← hiso_g (gC.symm (Y (gC u))) v, ← hiso_g u (gC.symm (Y (gC v))),
        gC.apply_symm_apply, gC.apply_symm_apply]
      exact hisoY (gC u) (gC v)
    · rw [HodgeStructureOn.mem_internalHom_piece_iff] at hpieceY ⊢
      intro p x hx
      have hxg : gC x ∈ (realActPeriodPoint g D).hs.piece p := by
        dsimp only [realActPeriodPoint]
        rw [HodgeStructureOn.comap_piece, Submodule.mem_comap, LinearEquiv.coe_coe, hinv_left]
        exact hx
      have hy := hpieceY p (gC x) hxg
      dsimp only [realActPeriodPoint] at hy
      simp only [HodgeStructureOn.comap_piece, Submodule.mem_comap, LinearEquiv.coe_coe,
        hsymm_eq] at hy
      exact hy
    · ext x; change gC (gC.symm (Y (gC (gC.symm x)))) = Y x; simp
  · rintro ⟨X, ⟨hisoX, hpieceX⟩, rfl⟩
    refine ⟨fun u v ↦ ?_, ?_⟩
    · change bilinForm hℂ Qint (gC (X (gC.symm u))) v +
        bilinForm hℂ Qint u (gC (X (gC.symm v))) = 0
      have h1 := hiso_g (X (gC.symm u)) (gC.symm v)
      have h2 := hiso_g (gC.symm u) (X (gC.symm v))
      rw [gC.apply_symm_apply] at h1 h2
      rw [h1, h2]; exact hisoX (gC.symm u) (gC.symm v)
    · rw [HodgeStructureOn.mem_internalHom_piece_iff] at hpieceX ⊢
      intro p y hy
      dsimp only [realActPeriodPoint] at hy ⊢
      simp only [HodgeStructureOn.comap_piece, Submodule.mem_comap, LinearEquiv.coe_coe,
        hsymm_eq] at hy ⊢
      change gC.symm (gC (X (gC.symm y))) ∈ D.hs.piece (p + -1)
      rw [gC.symm_apply_apply]
      exact hpieceX p (gC.symm y) hy

end HomogeneousPeriodDomain

/-! ### 4. Arithmetic Period Quotients and Infinitesimal, Global, and Generic Torelli -/

section PeriodQuotients

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}

/-- Arithmetic period quotient $\Gamma \backslash \mathcal{D}$ modulo a subgroup
$\Gamma \le \mathrm{Aut}(V, Q_{\mathrm{int}})$. -/
def PeriodQuotient (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ) (Qint : LinearMap.BilinForm ℤ V)
    (htype : HodgeType) (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint)) : Type v :=
  MulAction.orbitRel.Quotient Γ (PeriodDomain.Point hℂ n Qint htype)

/-- Canonical quotient map $\mathcal{D} \to \Gamma \backslash \mathcal{D}$. -/
noncomputable def periodQuotientMk {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {Qint : LinearMap.BilinForm ℤ V}
    {htype : HodgeType} (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (D : PeriodDomain.Point hℂ n Qint htype) : PeriodQuotient hℂ n Qint htype Γ :=
  Quotient.mk'' D

private theorem periodQuotientMk_eq_iff {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    {D₁ D₂ : PeriodDomain.Point hℂ n Qint htype} :
    periodQuotientMk Γ D₁ = periodQuotientMk Γ D₂ ↔
      ∃ γ : Γ, (γ : LinearMap.BilinForm.isometryGroup Qint) • D₂ = D₁ := by
  dsimp only [PeriodQuotient, periodQuotientMk]
  rw [Quotient.eq'']
  rfl

private theorem periodQuotientMk_surjective {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint)) :
    Function.Surjective (periodQuotientMk (hℂ := hℂ) (n := n) (Qint := Qint) (htype := htype) Γ) :=
  fun q ↦ by
    dsimp only [PeriodQuotient] at q
    obtain ⟨D, rfl⟩ := Quotient.exists_rep q
    exact ⟨D, rfl⟩

/-- Coarse (moduli) period map $\bar{\Phi} : S \to \Gamma \backslash \mathcal{D}$. -/
noncomputable def coarsePeriodMap {S : Type*} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) : S → PeriodQuotient hℂ n Qint htype Γ :=
  fun s ↦ periodQuotientMk Γ (Φ s)

theorem coarsePeriodMap_def {S : Type*} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) (s : S) :
    coarsePeriodMap Γ Φ s = periodQuotientMk Γ (Φ s) := by
  rw [coarsePeriodMap]

end PeriodQuotients

section InfinitesimalTorelli

/-- **Infinitesimal Torelli property** for `hnabla : hs.IsInfinitesimalVariation nabla`. -/
def IsInfinitesimalTorelli {W : Type w} {T : Type uT} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T] {ω : Conjugation W} {n : ℤ} {hs : HodgeStructureOn W ω n}
    {nabla : T →ₗ[ℂ] Module.End ℂ W} (hnabla : hs.IsInfinitesimalVariation nabla) : Prop :=
  Function.Injective hnabla.higgsEnd

theorem isInfinitesimalTorelli_def {W : Type w} {T : Type uT} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T] {ω : Conjugation W} {n : ℤ} {hs : HodgeStructureOn W ω n}
    {nabla : T →ₗ[ℂ] Module.End ℂ W} (hnabla : hs.IsInfinitesimalVariation nabla) :
    IsInfinitesimalTorelli hnabla = Function.Injective hnabla.higgsEnd := by
  rw [IsInfinitesimalTorelli]

@[simp, grind =]
theorem isInfinitesimalTorelli_iff {W : Type w} {T : Type uT} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T] {ω : Conjugation W} {n : ℤ} {hs : HodgeStructureOn W ω n}
    {nabla : T →ₗ[ℂ] Module.End ℂ W} (hnabla : hs.IsInfinitesimalVariation nabla) :
    IsInfinitesimalTorelli hnabla ↔ Function.Injective hnabla.higgsEnd := Iff.rfl

/-- **Four-way equivalence for Infinitesimal Torelli**. -/
theorem isInfinitesimalTorelli_tfae {W : Type w} {T : Type uT} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T] {ω : Conjugation W} {n : ℤ} {hs : HodgeStructureOn W ω n}
    {nabla : T →ₗ[ℂ] Module.End ℂ W} (hnabla : hs.IsInfinitesimalVariation nabla) :
    List.TFAE
      [ IsInfinitesimalTorelli hnabla,
        LinearMap.ker hnabla.higgsEnd = ⊥,
        ∀ t : T, (∀ p : ℤ, hnabla.higgsPiece p t = 0) → t = 0,
        ∀ t : T, (∀ p : ℤ, hnabla.gradedFiltrationAction p t = 0) → t = 0 ] := by
  tfae_have 1 ↔ 2 := by rw [isInfinitesimalTorelli_iff, LinearMap.ker_eq_bot]
  tfae_have 2 → 3 := fun hker t ht ↦ by
    have hzero : hnabla.higgsEnd t = 0 := by
      refine hs.addHom_ext_of_piece fun p x hx ↦ ?_
      have h0 := congrArg (fun f : hs.piece p →ₗ[ℂ] hs.piece (p - 1) ↦ (f ⟨x, hx⟩ : W)) (ht p)
      simp only [HodgeStructureOn.IsInfinitesimalVariation.coe_higgsPiece_apply,
        LinearMap.zero_apply, ZeroMemClass.coe_zero] at h0
      rw [hnabla.higgsEnd_apply_of_mem_piece t hx, h0, LinearMap.zero_apply]
    exact LinearMap.ker_eq_bot.mp hker (hzero.trans (map_zero _).symm)
  tfae_have 3 → 4 := fun hpiece t hgrad ↦
    hpiece t fun p ↦ LinearMap.ext fun x ↦
      (hs.pieceGradedEquiv (p - 1)).injective <| by
        rw [hnabla.pieceGradedEquiv_higgsPiece p t x, hgrad p, LinearMap.zero_apply,
          LinearMap.zero_apply, map_zero]
  tfae_have 4 → 2 := fun hgrad ↦ by
    rw [eq_bot_iff]; intro t ht; rw [LinearMap.mem_ker] at ht
    refine hgrad t fun p ↦ LinearMap.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := (hs.pieceGradedEquiv p).surjective z
    rw [← hnabla.pieceGradedEquiv_higgsPiece p t x, LinearMap.zero_apply]
    have hx0 : hnabla.higgsPiece p t x = 0 := Subtype.ext <| by
      rw [HodgeStructureOn.IsInfinitesimalVariation.coe_higgsPiece_apply,
        ← hnabla.higgsEnd_apply_of_mem_piece t x.2, ht, LinearMap.zero_apply,
        ZeroMemClass.coe_zero]
    rw [hx0, map_zero]
  tfae_finish

/-- **Compact-dual tangent characterization of Infinitesimal Torelli** via `P.flagStabilizer`. -/
theorem isInfinitesimalTorelli_iff_ker_flagStabilizer {V : Type u} {Vℂ : Type w} {T : Type uT}
    [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ] [AddCommGroup T] [Module ℂ T]
    {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}
    (P : Polarization hℂ hs) {nabla : T →ₗ[ℂ] Module.End ℂ Vℂ}
    (hnabla : hs.IsInfinitesimalVariation nabla)
    (hiso : ∀ t : T, nabla t ∈ P.infinitesimalIsometries) :
    IsInfinitesimalTorelli hnabla ↔ ∀ t : T, nabla t ∈ P.flagStabilizer → t = 0 := by
  have hproj_eq : ∀ (t : T) (htrans : nabla t ∈ P.transversalSubspace),
      (P.horizontalQuotientEquiv.symm (Submodule.Quotient.mk ⟨nabla t, htrans⟩) :
        Vℂ →ₗ[ℂ] Vℂ) = hnabla.higgsEnd t := fun t htrans ↦
    hs.addHom_ext_of_piece fun p x hx ↦ by
      rw [P.coe_horizontalQuotientEquiv_symm_mk, hs.internalHom_proj_apply_apply hs (nabla t) hx,
        hnabla.higgsEnd_apply_of_mem_piece t hx, show p + -1 = p - 1 by ring]
  rw [isInfinitesimalTorelli_iff, ← LinearMap.ker_eq_bot, eq_bot_iff]
  refine ⟨fun h t hflag ↦ h ?_, fun h t ht ↦ h t ?_⟩
  · rw [LinearMap.mem_ker]
    have htrans : nabla t ∈ P.transversalSubspace :=
      P.flagStabilizer_le_transversalSubspace hflag
    have hmk0 : (Submodule.Quotient.mk ⟨nabla t, htrans⟩ :
        P.transversalSubspace ⧸ P.flagStabilizer.submoduleOf P.transversalSubspace) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]; exact hflag
    have hsymm := hproj_eq t htrans
    rw [hmk0, map_zero, ZeroMemClass.coe_zero] at hsymm
    exact hsymm.symm
  · rw [LinearMap.mem_ker] at ht
    have htrans : nabla t ∈ P.transversalSubspace :=
      (P.mem_transversalSubspace_iff).mpr ⟨hiso t, hnabla.mem_internalHom_F t⟩
    have hsymm := hproj_eq t htrans
    rw [ht] at hsymm
    have hzero : P.horizontalQuotientEquiv.symm (Submodule.Quotient.mk ⟨nabla t, htrans⟩) = 0 :=
      Subtype.ext hsymm
    have hq0 : (Submodule.Quotient.mk ⟨nabla t, htrans⟩ :
        P.transversalSubspace ⧸ P.flagStabilizer.submoduleOf P.transversalSubspace) = 0 :=
      P.horizontalQuotientEquiv.symm.injective (hzero.trans (map_zero _).symm)
    rwa [Submodule.Quotient.mk_eq_zero] at hq0

end InfinitesimalTorelli

section GlobalAndGenericTorelli

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}

/-- **Global Torelli property** for a period map $\Phi : S \to \mathcal{D}$ modulo $\Gamma$. -/
def IsGlobalTorelli {S : Type*} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) : Prop :=
  Function.Injective (coarsePeriodMap Γ Φ)

theorem isGlobalTorelli_def {S : Type*} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) :
    IsGlobalTorelli Γ Φ = Function.Injective (coarsePeriodMap Γ Φ) := by
  rw [IsGlobalTorelli]

@[simp, grind =]
theorem isGlobalTorelli_iff {S : Type*} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) :
    IsGlobalTorelli Γ Φ ↔ Function.Injective (coarsePeriodMap Γ Φ) := Iff.rfl

/-- Orbit characterization of `IsGlobalTorelli`. -/
theorem isGlobalTorelli_iff_exists_gamma_smul {S : Type*} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) :
    IsGlobalTorelli Γ Φ ↔
      ∀ s₁ s₂ : S, (∃ γ : Γ, (γ : LinearMap.BilinForm.isometryGroup Qint) • Φ s₂ = Φ s₁) →
        s₁ = s₂ := by
  rw [isGlobalTorelli_iff]
  refine ⟨fun hinj s₁ s₂ hγ ↦ hinj ?_, fun h s₁ s₂ heq ↦ h s₁ s₂ ?_⟩
  · rw [coarsePeriodMap_def, coarsePeriodMap_def, periodQuotientMk_eq_iff]; exact hγ
  · rw [coarsePeriodMap_def, coarsePeriodMap_def, periodQuotientMk_eq_iff] at heq; exact heq

/-- **Generic Torelli property** on a topological parameter space $S$. -/
def IsGenericTorelli {S : Type*} [TopologicalSpace S] {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) : Prop :=
  ∃ U : Set S, IsOpen U ∧ Dense U ∧ Set.InjOn (coarsePeriodMap Γ Φ) U

theorem isGenericTorelli_def {S : Type*} [TopologicalSpace S] {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) :
    IsGenericTorelli Γ Φ =
      ∃ U : Set S, IsOpen U ∧ Dense U ∧ Set.InjOn (coarsePeriodMap Γ Φ) U := by
  rw [IsGenericTorelli]

@[grind =]
theorem isGenericTorelli_iff {S : Type*} [TopologicalSpace S] {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint))
    (Φ : S → PeriodDomain.Point hℂ n Qint htype) :
    IsGenericTorelli Γ Φ ↔
      ∃ U : Set S, IsOpen U ∧ Dense U ∧ Set.InjOn (coarsePeriodMap Γ Φ) U := Iff.rfl

/-- Every period map satisfying `IsGlobalTorelli` satisfies `IsGenericTorelli`. -/
theorem IsGlobalTorelli.isGenericTorelli {S : Type*} [TopologicalSpace S]
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    {Γ : Subgroup (LinearMap.BilinForm.isometryGroup Qint)}
    {Φ : S → PeriodDomain.Point hℂ n Qint htype} (h : IsGlobalTorelli Γ Φ) :
    IsGenericTorelli Γ Φ :=
  ⟨Set.univ, isOpen_univ, dense_univ, h.injOn⟩

end GlobalAndGenericTorelli

section SiegelTorelli

/-- **Unconditional Framed Global Torelli for Arbitrary-Genus Siegel Upper Half-Space**. -/
theorem isGlobalTorelli_bot_siegelToPeriodPoint (I : Type*) [Fintype I] [DecidableEq I] :
    IsGlobalTorelli ⊥ (StandardWeightOne.siegelToPeriodPoint I) := by
  rw [isGlobalTorelli_iff_exists_gamma_smul]
  rintro τ₁ τ₂ ⟨⟨γ, hγ⟩, heq⟩
  change γ • StandardWeightOne.siegelToPeriodPoint I τ₂ =
    StandardWeightOne.siegelToPeriodPoint I τ₁ at heq
  rw [Subgroup.mem_bot.mp hγ, one_smul] at heq
  have hτ := congrArg (StandardWeightOne.periodPointToSiegel I) heq.symm
  rwa [StandardWeightOne.periodPointToSiegel_siegelToPeriodPoint,
    StandardWeightOne.periodPointToSiegel_siegelToPeriodPoint] at hτ

/-- **Surjectivity of the Coarse Siegel Period Map** $\mathfrak{H}_I \twoheadrightarrow
\Gamma \backslash \mathcal{D}_1$. -/
theorem surjective_coarsePeriodMap_siegelToPeriodPoint (I : Type*) [Fintype I] [DecidableEq I]
    (Γ : Subgroup (LinearMap.BilinForm.isometryGroup (StandardWeightOne.riemannForm I))) :
    Function.Surjective (coarsePeriodMap Γ (StandardWeightOne.siegelToPeriodPoint I)) := by
  intro q
  obtain ⟨D, rfl⟩ := periodQuotientMk_surjective Γ q
  exact ⟨StandardWeightOne.periodPointToSiegel I D,
    congrArg (periodQuotientMk Γ) (StandardWeightOne.siegelToPeriodPoint_periodPointToSiegel D)⟩

end SiegelTorelli

end PaperLib.AlgebraicGeometry
