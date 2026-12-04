/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.Algebra.OreExtension.RightCoeff
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Field.Rat
import PaperLib.Algebra.OreExtension.Division
import TauCeti.RingTheory.Morita.GlobalDimension

/-!
# Kaplansky–McConnell–Robson Global Dimension Bound for Ore Extensions

This module establishes the characteristic exact sequence and the Kaplansky–McConnell–Robson left
global dimension bound for `OreExtension σ δ` (`R[X; σ, δ]`) when `σ : R →ₐ[k] R` is bijective,
all proved unconditionally under standard Lean axioms:

1. **Monomial identifications and exactness**: untwisted (`CRingHom`) and `σ`-twisted
   (`CRingHom.comp σ.toRingHom`) balanced extensions identify naturally as additive groups with
   `ℕ →₀ P`, preserving injectivity, exactness, and `HasProjectiveDimensionLE _ n`.
2. **Characteristic exact sequence**: for every left `OreExtension σ δ`-module `M`,
   `0 → S_σ ⊗_R M → S ⊗_R M → M → 0` (`charSeqD1`, `charSeqD0`) is short exact for bijective `σ`.
3. **Global dimension bound and division-ring evaluation**: `globalDimension (OreExtension σ δ) ≤
   globalDimension R + 1` for bijective `σ`, and `= 1` over division rings.

## Main definitions

* `PaperLib.OreExtension.instSmall`: scoped `Small.{v}` instance on `OreExtension σ δ`.
* `PaperLib.OreExtension.balancedExtensionAddEquiv`,
  `PaperLib.OreExtension.balancedExtensionCompAddEquiv`: additive monomial identifications of
  untwisted and `σ`-twisted balanced extensions with `ℕ →₀ P`.
* `PaperLib.OreExtension.charSeqD0`, `PaperLib.OreExtension.charSeqD1`: the canonical differentials
  of the characteristic sequence of a left `OreExtension σ δ`-module.

## Main results

* `PaperLib.OreExtension.balancedExtension_map_injective`,
  `PaperLib.OreExtension.balancedExtension_exact`,
  `PaperLib.OreExtension.hasProjectiveDimensionLE_balancedExtension`,
  `PaperLib.OreExtension.balancedExtension_comp_map_injective`,
  `PaperLib.OreExtension.balancedExtension_comp_exact`,
  `PaperLib.OreExtension.hasProjectiveDimensionLE_balancedExtension_comp`: exactness and projective
  dimension preservation for untwisted and `σ`-twisted balanced scalar extensions.
* `PaperLib.OreExtension.charSeqD0_surjective`, `PaperLib.OreExtension.charSeqD1_injective`,
  `PaperLib.OreExtension.exact_charSeqD1_charSeqD0`: short exactness of the characteristic sequence
  for bijective `σ`.
* `PaperLib.OreExtension.hasProjectiveDimensionLE_succ_of_bijective`,
  `PaperLib.OreExtension.globalDimension_le_add_one`: module-level and ring-level
  Kaplansky–McConnell–Robson global dimension bounds.
* `PaperLib.OreExtension.one_le_globalDimension_of_divisionRing`,
  `PaperLib.OreExtension.globalDimension_eq_one_of_divisionRing`: division-ring lower bound and
  exact evaluation.

## References

* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, Providence, RI, 2001, Ch. 7 (§7.5),
  doi:10.1090/gsm/030.
* K. L. Fields, *On the global dimension of skew polynomial rings*, J. Algebra **13** (1969),
  1–4, doi:10.1016/0021-8693(69)90002-7.
* G. S. Rinehart and A. Rosenberg, *The Global Dimensions of Ore Extensions and Weyl Algebras*,
  in *Algebra, Topology, and Category Theory*, Academic Press, New York, 1976, pp. 169–180,
  doi:10.1016/b978-0-12-339050-9.50018-3.
* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511841699.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.

## Tags

Ore extension, skew polynomial ring, global dimension, projective dimension, characteristic exact
sequence
-/

public section
noncomputable section

namespace PaperLib.OreExtension

open CategoryTheory MulOpposite
open TauCeti (OreExtension SigmaDerivation BalancedExtension BalancedTensorProduct)
open TauCeti.OreExtension

universe u v w

local notation "ι₀[" σ ", " δ "]" => CRingHom (σ := σ) (δ := δ)
local notation "ισ[" σ ", " δ "]" =>
  RingHom.comp (CRingHom (σ := σ) (δ := δ)) (RingHomClass.toRingHom σ)

/-! ### 1. Smallness and additive monomial identifications of balanced extensions -/

section Small

variable {k : Type*} {R : Type u} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- `OreExtension σ δ` inherits universe smallness `Small.{v}` from `R` via `toFinsupp`. -/
scoped instance instSmall [Small.{v} R] : Small.{v} (OreExtension σ δ) :=
  small_of_injective toFinsupp_injective

end Small

section TwistedBalancedHelper

variable {k : Type*} {R : Type u} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

private structure TwistSpec (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) where
  (hom : R →+* OreExtension σ δ) (inv : R →+* R) (fwd : R → R)
  (hom_eq : ∀ r, hom r = C (fwd r)) (inv_fwd : ∀ r, inv (fwd r) = r)
  (fwd_inv : ∀ r, fwd (inv r) = r)

private def untwistedSpec (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) : TwistSpec σ δ :=
  ⟨ι₀[σ, δ], RingHom.id R, id, CRingHom_eq_C, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def compSpec (hσ : Function.Bijective σ) (δ : SigmaDerivation σ) : TwistSpec σ δ :=
  ⟨ισ[σ, δ], (AlgEquiv.ofBijective σ hσ).symm.toRingHom, σ, fun _ ↦ by simp,
    (AlgEquiv.ofBijective σ hσ).symm_apply_apply, (AlgEquiv.ofBijective σ hσ).apply_symm_apply⟩

private lemma sum_single_inv_smul_add {δ : SigmaDerivation σ} (t : TwistSpec σ δ)
    {P : Type v} [AddCommGroup P] [Module R P] (b₁ b₂ : ℕ →₀ R) (p : P) :
    ((b₁ + b₂).sum fun n r ↦ Finsupp.single n (t.inv r • p)) =
      (b₁.sum fun n r ↦ Finsupp.single n (t.inv r • p)) +
        (b₂.sum fun n r ↦ Finsupp.single n (t.inv r • p)) :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
    rw [map_add, add_smul, Finsupp.single_add]

private def twistedBilinear (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) (P : Type v) [AddCommGroup P] [Module R P] :
    BalancedExtension.Scalars t.hom →ₗ[ℤ] P →ₗ[ℤ] (ℕ →₀ P) :=
  LinearMap.mk₂ ℤ
    (fun s p ↦ (rightCoeffLinearEquiv (δ := δ) hσ
      ((BalancedExtension.Scalars.of t.hom).symm s)).sum fun n r ↦ Finsupp.single n (t.inv r • p))
    (fun _ _ _ ↦ by
      rw [map_add, map_add, sum_single_inv_smul_add])
    (fun _ _ _ ↦ by
      rw [map_zsmul, map_zsmul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only
      rw [map_zsmul, smul_assoc, Finsupp.smul_single])
    (fun _ _ _ ↦ by simp only [smul_add, Finsupp.single_add, Finsupp.sum_add])
    (fun z _ p ↦ by
      rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only
      rw [smul_comm _ z p, Finsupp.smul_single])

private theorem twistedBilinear_balanced (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) (P : Type v) [AddCommGroup P] [Module R P]
    (a : R) (s : BalancedExtension.Scalars t.hom) (p : P) :
    twistedBilinear hσ t P (op a • s) p = twistedBilinear hσ t P s (a • p) := by
  obtain ⟨q, rfl⟩ := (BalancedExtension.Scalars.of t.hom).surjective s
  simp only [BalancedExtension.Scalars.op_smul_of, twistedBilinear, LinearMap.mk₂_apply,
    AddEquiv.symm_apply_apply, t.hom_eq a, rightCoeffLinearEquiv_mul_C hσ q (t.fwd a)]
  generalize rightCoeffLinearEquiv (δ := δ) hσ q = b
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    rw [smul_add, sum_single_inv_smul_add, sum_single_inv_smul_add, ih₁, ih₂]
  | single _ _ => simp [Finsupp.smul_single, t.inv_fwd, mul_smul]

private def twistedBalancedAddEquiv (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) (P : Type v) [AddCommGroup P] [Module R P] :
    BalancedExtension t.hom P ≃+ (ℕ →₀ P) where
  toFun := BalancedTensorProduct.lift (twistedBilinear hσ t P) (twistedBilinear_balanced hσ t P)
  invFun := Finsupp.liftAddHom fun n ↦
    ⟨⟨BalancedExtension.tmul t.hom (X ^ n), BalancedExtension.tmul_zero _⟩,
      BalancedExtension.tmul_add _⟩
  map_add' := map_add _
  left_inv z := by
    refine BalancedExtension.induction_on z (fun q p ↦ ?_) fun _ _ hx hy ↦ by
      simp [map_add, hx, hy]
    simp only [BalancedExtension.tmul_def, BalancedTensorProduct.lift_tmul, twistedBilinear,
      LinearMap.mk₂_apply, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← BalancedExtension.tmul_def, ← ofRightCoeff_rightCoeffLinearEquiv hσ q]
    generalize rightCoeffLinearEquiv (δ := δ) hσ q = b
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ =>
      rw [sum_single_inv_smul_add, map_add, map_add, BalancedExtension.add_tmul, ih₁, ih₂]
    | single _ _ => simp [ofRightCoeff_single, BalancedExtension.tmul_smul, t.hom_eq, t.fwd_inv]
  right_inv b := by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single _ _ => simp [BalancedExtension.tmul_def, twistedBilinear]

private theorem twistedBalancedAddEquiv_tmul (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) (P : Type v) [AddCommGroup P] [Module R P]
    (s : OreExtension σ δ) (p : P) :
    twistedBalancedAddEquiv hσ t P (BalancedExtension.tmul t.hom s p) =
      (rightCoeffLinearEquiv (δ := δ) hσ s).sum fun n r ↦ Finsupp.single n (t.inv r • p) := by
  simp [twistedBalancedAddEquiv, BalancedExtension.tmul_def, twistedBilinear]

private theorem twistedBalancedAddEquiv_symm_single (hσ : Function.Bijective σ)
    {δ : SigmaDerivation σ} (t : TwistSpec σ δ) (P : Type v) [AddCommGroup P] [Module R P]
    (n : ℕ) (p : P) :
    (twistedBalancedAddEquiv hσ t P).symm (Finsupp.single n p) =
      BalancedExtension.tmul t.hom (X ^ n) p := by simp [twistedBalancedAddEquiv]

section HelperMapExact

variable {P : Type v} {Q : Type w} {W : Type*} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup W] [Module R W]

private theorem twistedBalancedAddEquiv_map (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) (f : P →ₗ[R] Q) (z : BalancedExtension t.hom P) :
    twistedBalancedAddEquiv hσ t Q (BalancedExtension.map t.hom f z) =
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (twistedBalancedAddEquiv hσ t P z) := by
  obtain ⟨b, rfl⟩ := (twistedBalancedAddEquiv hσ t P).symm.surjective z
  rw [AddEquiv.apply_symm_apply]
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single n p =>
    rw [twistedBalancedAddEquiv_symm_single, BalancedExtension.map_tmul,
      ← twistedBalancedAddEquiv_symm_single hσ t Q, AddEquiv.apply_symm_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, LinearMap.toAddMonoidHom_coe]

private lemma twistedBalancedAddEquiv_map_apply (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) (f : P →ₗ[R] Q) (z : BalancedExtension t.hom P) (n : ℕ) :
    twistedBalancedAddEquiv hσ t Q (BalancedExtension.map t.hom f z) n =
      f (twistedBalancedAddEquiv hσ t P z n) := by
  rw [twistedBalancedAddEquiv_map, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
    LinearMap.toAddMonoidHom_coe]

private theorem twistedBalanced_map_injective (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) {f : P →ₗ[R] Q} (hf : Function.Injective f) :
    Function.Injective (BalancedExtension.map t.hom f) := fun _ _ hxy ↦ by
  apply (twistedBalancedAddEquiv hσ t P).injective
  ext n
  apply hf
  simpa only [twistedBalancedAddEquiv_map_apply] using
    congrArg (fun u ↦ twistedBalancedAddEquiv hσ t Q u n) hxy

private theorem twistedBalanced_exact (hσ : Function.Bijective σ) {δ : SigmaDerivation σ}
    (t : TwistSpec σ δ) {f : P →ₗ[R] Q} {g : Q →ₗ[R] W} (hfg : Function.Exact f g) :
    Function.Exact (BalancedExtension.map t.hom f) (BalancedExtension.map t.hom g) := fun y ↦ by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · let b : ℕ →₀ Q := twistedBalancedAddEquiv hσ t Q y
    have hb : ∀ n : ℕ, ∃ p : P, f p = b n := fun n ↦ (hfg (b n)).mp <| by
      simpa only [twistedBalancedAddEquiv_map_apply, map_zero, Finsupp.coe_zero,
        Pi.zero_apply, b] using congrArg (fun u ↦ twistedBalancedAddEquiv hσ t W u n) hy
    classical choose c hc using hb
    refine ⟨(twistedBalancedAddEquiv hσ t P).symm (∑ m ∈ b.support, Finsupp.single m (c m)), ?_⟩
    apply (twistedBalancedAddEquiv hσ t Q).injective
    rw [twistedBalancedAddEquiv_map, AddEquiv.apply_symm_apply, map_sum]
    change ∑ x ∈ b.support, (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom)
      (Finsupp.single x (c x)) = b
    conv_rhs => rw [← Finsupp.sum_single b, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      LinearMap.toAddMonoidHom_coe, hc m]
  · subst hx
    have hzero : BalancedExtension.map t.hom (0 : P →ₗ[R] W) = 0 :=
      BalancedExtension.hom_ext fun _ ↦ by simp
    rw [← LinearMap.comp_apply, ← BalancedExtension.map_comp, hfg.linearMap_comp_eq_zero, hzero,
      LinearMap.zero_apply]

end HelperMapExact

private theorem twistedBalanced_hasProjectiveDimensionLE (hσ : Function.Bijective σ)
    {δ : SigmaDerivation σ} (t : TwistSpec σ δ) [Small.{v} R] (n : ℕ)
    {P : Type v} [AddCommGroup P] [Module R P]
    (hP : HasProjectiveDimensionLE (ModuleCat.of R P) n) :
    HasProjectiveDimensionLE (ModuleCat.of (OreExtension σ δ) (BalancedExtension t.hom P)) n := by
  induction n generalizing P with
  | zero =>
    have : Module.Projective R P := (IsProjective.iff_projective P).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hP)
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
      (ModuleCat.projective_of_categoryTheory_projective _)
  | succ n ih =>
    let G : ModuleCat.{v} R := Projective.over (ModuleCat.of R P)
    let π : G ⟶ ModuleCat.of R P := Projective.π (ModuleCat.of R P)
    have : Module.Projective R G := G.projective_of_module_projective
    have hπ : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).mp inferInstance
    have := ih ((π.hom.hasProjectiveDimensionLE_succ_iff_ker hπ n).mp hP)
    let ιS := BalancedExtension.map t.hom (LinearMap.ker π.hom).subtype
    let πS := BalancedExtension.map t.hom π.hom
    let eKer : BalancedExtension t.hom (LinearMap.ker π.hom) ≃ₗ[OreExtension σ δ]
        LinearMap.ker πS :=
      (LinearEquiv.ofInjective ιS
        (twistedBalanced_map_injective hσ t (Submodule.injective_subtype _))).trans
        (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp
          (twistedBalanced_exact hσ t (LinearMap.exact_subtype_ker_map π.hom))).symm)
    exact (πS.hasProjectiveDimensionLE_succ_iff_ker (BalancedExtension.map_surjective hπ) n).mpr
      (hasProjectiveDimensionLT_of_iso eKer.toModuleIso (n + 1))
end TwistedBalancedHelper

section BalancedExtensionEquiv
variable {k : Type*} {R : Type u} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  (hσ : Function.Bijective σ) (δ : SigmaDerivation σ) (P : Type v) [AddCommGroup P] [Module R P]

/-- For bijective `σ`, additive equivalence identifying `BalancedExtension ι₀ P` with `ℕ →₀ P`. -/
def balancedExtensionAddEquiv : BalancedExtension ι₀[σ, δ] P ≃+ (ℕ →₀ P) :=
  twistedBalancedAddEquiv hσ (untwistedSpec σ δ) P

/-- Action of `balancedExtensionAddEquiv` on a pure tensor `s ⊗ p`. -/
@[simp] theorem balancedExtensionAddEquiv_tmul (s : OreExtension σ δ) (p : P) :
    balancedExtensionAddEquiv hσ δ P (BalancedExtension.tmul ι₀[σ, δ] s p) =
      (rightCoeffLinearEquiv (δ := δ) hσ s).sum fun n r ↦ Finsupp.single n (r • p) :=
  twistedBalancedAddEquiv_tmul hσ (untwistedSpec σ δ) P s p

/-- Inverse of `balancedExtensionAddEquiv` on a monomial `Finsupp.single n p`. -/
@[simp] theorem balancedExtensionAddEquiv_symm_single (n : ℕ) (p : P) :
    (balancedExtensionAddEquiv hσ δ P).symm (Finsupp.single n p) =
      BalancedExtension.tmul ι₀[σ, δ] (X ^ n) p :=
  twistedBalancedAddEquiv_symm_single hσ (untwistedSpec σ δ) P n p

/-- For bijective `σ`, additive equivalence identifying `BalancedExtension ισ P` with `ℕ →₀ P`. -/
def balancedExtensionCompAddEquiv : BalancedExtension ισ[σ, δ] P ≃+ (ℕ →₀ P) :=
  twistedBalancedAddEquiv hσ (compSpec hσ δ) P

/-- Action of `balancedExtensionCompAddEquiv` on a pure tensor `s ⊗ p`. -/
@[simp] theorem balancedExtensionCompAddEquiv_tmul (s : OreExtension σ δ) (p : P) :
    balancedExtensionCompAddEquiv hσ δ P (BalancedExtension.tmul ισ[σ, δ] s p) =
      (rightCoeffLinearEquiv (δ := δ) hσ s).sum fun n r ↦
        Finsupp.single n ((AlgEquiv.ofBijective σ hσ).symm r • p) :=
  twistedBalancedAddEquiv_tmul hσ (compSpec hσ δ) P s p

/-- Inverse of `balancedExtensionCompAddEquiv` on a monomial `Finsupp.single n p`. -/
@[simp] theorem balancedExtensionCompAddEquiv_symm_single (n : ℕ) (p : P) :
    (balancedExtensionCompAddEquiv hσ δ P).symm (Finsupp.single n p) =
      BalancedExtension.tmul ισ[σ, δ] (X ^ n) p :=
  twistedBalancedAddEquiv_symm_single hσ (compSpec hσ δ) P n p
end BalancedExtensionEquiv

section BalancedExtensionExact
variable {k : Type*} {R : Type u} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  (hσ : Function.Bijective σ) (δ : SigmaDerivation σ)
  {P : Type v} {Q : Type w} {W : Type*} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup W] [Module R W]

/-- Naturality of `balancedExtensionAddEquiv` under an `R`-linear map `f : P →ₗ[R] Q`. -/
theorem balancedExtensionAddEquiv_map (f : P →ₗ[R] Q) (z : BalancedExtension ι₀[σ, δ] P) :
    balancedExtensionAddEquiv hσ δ Q (BalancedExtension.map ι₀[σ, δ] f z) =
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (balancedExtensionAddEquiv hσ δ P z) :=
  twistedBalancedAddEquiv_map hσ (untwistedSpec σ δ) f z

/-- Naturality of `balancedExtensionCompAddEquiv` under an `R`-linear map `f : P →ₗ[R] Q`. -/
theorem balancedExtensionCompAddEquiv_map (f : P →ₗ[R] Q) (z : BalancedExtension ισ[σ, δ] P) :
    balancedExtensionCompAddEquiv hσ δ Q (BalancedExtension.map ισ[σ, δ] f z) =
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (balancedExtensionCompAddEquiv hσ δ P z) :=
  twistedBalancedAddEquiv_map hσ (compSpec hσ δ) f z

include hσ in
/-- For bijective `σ`, extending scalars along `CRingHom` preserves injective `R`-linear maps. -/
theorem balancedExtension_map_injective {f : P →ₗ[R] Q} (hf : Function.Injective f) :
    Function.Injective (BalancedExtension.map ι₀[σ, δ] f) :=
  twistedBalanced_map_injective hσ (untwistedSpec σ δ) hf

include hσ in
/-- For bijective `σ`, extending scalars along `CRingHom` preserves exactness of `R`-linear maps. -/
theorem balancedExtension_exact {f : P →ₗ[R] Q} {g : Q →ₗ[R] W} (hfg : Function.Exact f g) :
    Function.Exact (BalancedExtension.map ι₀[σ, δ] f) (BalancedExtension.map ι₀[σ, δ] g) :=
  twistedBalanced_exact hσ (untwistedSpec σ δ) hfg

include hσ in
/-- For bijective `σ`, extending scalars along `CRingHom` preserves projective dimension bounds. -/
theorem hasProjectiveDimensionLE_balancedExtension [Small.{v} R] (n : ℕ)
    (hP : HasProjectiveDimensionLE (ModuleCat.of R P) n) :
    HasProjectiveDimensionLE (ModuleCat.of (OreExtension σ δ) (BalancedExtension ι₀[σ, δ] P)) n :=
  twistedBalanced_hasProjectiveDimensionLE hσ (untwistedSpec σ δ) n hP

include hσ in
/-- For bijective `σ`, extending scalars along `CRingHom.comp σ.toRingHom` preserves injectivity. -/
theorem balancedExtension_comp_map_injective {f : P →ₗ[R] Q} (hf : Function.Injective f) :
    Function.Injective (BalancedExtension.map ισ[σ, δ] f) :=
  twistedBalanced_map_injective hσ (compSpec hσ δ) hf

include hσ in
/-- For bijective `σ`, extending scalars along `CRingHom.comp σ.toRingHom` preserves exactness. -/
theorem balancedExtension_comp_exact {f : P →ₗ[R] Q} {g : Q →ₗ[R] W} (hfg : Function.Exact f g) :
    Function.Exact (BalancedExtension.map ισ[σ, δ] f) (BalancedExtension.map ισ[σ, δ] g) :=
  twistedBalanced_exact hσ (compSpec hσ δ) hfg

include hσ in
/-- For bijective `σ`, extending scalars along `CRingHom.comp σ.toRingHom` preserves projective
dimension bounds `HasProjectiveDimensionLE _ n`. -/
theorem hasProjectiveDimensionLE_balancedExtension_comp [Small.{v} R] (n : ℕ)
    (hP : HasProjectiveDimensionLE (ModuleCat.of R P) n) :
    HasProjectiveDimensionLE (ModuleCat.of (OreExtension σ δ) (BalancedExtension ισ[σ, δ] P)) n :=
  twistedBalanced_hasProjectiveDimensionLE hσ (compSpec hσ δ) n hP
end BalancedExtensionExact

/-! ### 2. Characteristic exact sequence of a left Ore-extension module -/

section CharacteristicMaps
variable {k : Type*} {R : Type u} [CommSemiring k] [Ring R] [Algebra k R]
  (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (M : Type v)
  [AddCommGroup M] [Module R M] [Module (OreExtension σ δ) M]
  [IsScalarTower R (OreExtension σ δ) M]

private theorem coeff_smul_eq_C_smul {M' : Type v} [AddCommGroup M'] [Module R M']
    [Module (OreExtension σ δ) M'] [IsScalarTower R (OreExtension σ δ) M'] (r : R) (m : M') :
    r • m = (C (σ := σ) (δ := δ) r) • m := by
  rw [← one_smul (OreExtension σ δ) m, ← smul_assoc, smul_eq_C_mul, mul_one, one_smul]

/-- The surjective action map `S ⊗_R M →ₗ[S] M` (`s ⊗ m ↦ s • m`). -/
def charSeqD0 : BalancedExtension ι₀[σ, δ] M →ₗ[OreExtension σ δ] M :=
  BalancedExtension.lift
    ⟨⟨fun m ↦ m, fun _ _ ↦ rfl⟩,
      fun r m ↦ (coeff_smul_eq_C_smul σ δ r m).trans (by rw [CRingHom_eq_C])⟩

/-- Action of `charSeqD0` on a pure tensor `s ⊗ m`. -/
@[simp] theorem charSeqD0_tmul (s : OreExtension σ δ) (m : M) :
    charSeqD0 σ δ M (BalancedExtension.tmul ι₀[σ, δ] s m) = s • m :=
  BalancedExtension.lift_tmul _ s m

/-- The action map `charSeqD0` is surjective (`m = charSeqD0 (1 ⊗ m)`). -/
theorem charSeqD0_surjective : Function.Surjective (charSeqD0 σ δ M) := fun m ↦
  ⟨BalancedExtension.tmul ι₀[σ, δ] 1 m, by simp⟩

/-- The `σ`-twisted differential `S_σ ⊗_R M →ₗ[S] S ⊗_R M` sending `s ⊗ m` to
`(s * X) ⊗ m - s ⊗ (X • m)`. -/
def charSeqD1 : BalancedExtension ισ[σ, δ] M →ₗ[OreExtension σ δ] BalancedExtension ι₀[σ, δ] M :=
  BalancedExtension.lift
    { toFun := fun m ↦ BalancedExtension.tmul ι₀[σ, δ] X m -
        BalancedExtension.tmul ι₀[σ, δ] 1 ((X : OreExtension σ δ) • m)
      map_add' := fun _ _ ↦ by
        rw [smul_add, BalancedExtension.tmul_add, BalancedExtension.tmul_add]; abel
      map_smul' := fun r m ↦ by
        have h1 : BalancedExtension.tmul ι₀[σ, δ] X (r • m) =
            C (σ := σ) (δ := δ) (σ r) • BalancedExtension.tmul ι₀[σ, δ] X m +
              BalancedExtension.tmul ι₀[σ, δ] 1 (δ r • m) := by
          rw [BalancedExtension.tmul_smul, CRingHom_eq_C, X_mul_C, BalancedExtension.add_tmul,
            BalancedExtension.smul_tmul, BalancedExtension.tmul_smul, CRingHom_eq_C, one_mul]
        have hXr : (X : OreExtension σ δ) • (r • m) =
            σ r • ((X : OreExtension σ δ) • m) + δ r • m := by
          rw [coeff_smul_eq_C_smul σ δ r m, ← mul_smul, X_mul_C, add_smul, mul_smul,
            ← coeff_smul_eq_C_smul σ δ (σ r), ← coeff_smul_eq_C_smul σ δ (δ r)]
        have h2 : BalancedExtension.tmul ι₀[σ, δ] 1 ((X : OreExtension σ δ) • (r • m)) =
            C (σ := σ) (δ := δ) (σ r) •
              BalancedExtension.tmul ι₀[σ, δ] 1 ((X : OreExtension σ δ) • m) +
              BalancedExtension.tmul ι₀[σ, δ] 1 (δ r • m) := by
          rw [hXr, BalancedExtension.tmul_add, BalancedExtension.tmul_smul, CRingHom_eq_C, one_mul,
            BalancedExtension.smul_tmul, mul_one]
        simp only [RingHom.comp_apply, RingHom.coe_coe, CRingHom_eq_C]
        rw [h1, h2, add_sub_add_right_eq_sub, smul_sub] }

/-- Action of `charSeqD1` on a pure tensor `s ⊗ m`. -/
@[simp] theorem charSeqD1_tmul (s : OreExtension σ δ) (m : M) :
    charSeqD1 σ δ M (BalancedExtension.tmul ισ[σ, δ] s m) =
      BalancedExtension.tmul ι₀[σ, δ] (s * X) m -
        BalancedExtension.tmul ι₀[σ, δ] s ((X : OreExtension σ δ) • m) := by
  rw [charSeqD1, BalancedExtension.lift_tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_sub, BalancedExtension.smul_tmul, mul_one]

/-- The composite `(charSeqD0 σ δ M).comp (charSeqD1 σ δ M)` vanishes identically. -/
@[simp] theorem charSeqD0_comp_charSeqD1 : (charSeqD0 σ δ M).comp (charSeqD1 σ δ M) = 0 :=
  BalancedExtension.hom_ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, charSeqD1_tmul, one_mul, map_sub,
      charSeqD0_tmul, charSeqD0_tmul, one_smul, sub_self]
end CharacteristicMaps

section CharacteristicExactness
variable {k : Type*} {R : Type u} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

private def charHomotopyTerm (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (M : Type v)
    [AddCommGroup M] [Module (OreExtension σ δ) M] : ℕ → M →+ (ℕ →₀ M)
  | 0 => 0
  | n + 1 =>
    (charHomotopyTerm σ δ M n).comp
        ⟨⟨fun m ↦ (X : OreExtension σ δ) • m, smul_zero _⟩, smul_add _⟩ +
      Finsupp.singleAddHom n

private def charHomotopy (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (M : Type v)
    [AddCommGroup M] [Module (OreExtension σ δ) M] : (ℕ →₀ M) →+ (ℕ →₀ M) :=
  Finsupp.liftAddHom (charHomotopyTerm σ δ M)

private theorem charHomotopy_single_succ (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (M : Type v)
    [AddCommGroup M] [Module (OreExtension σ δ) M] (n : ℕ) (m : M) :
    charHomotopy σ δ M (Finsupp.single (n + 1) m) =
      charHomotopy σ δ M (Finsupp.single n ((X : OreExtension σ δ) • m)) + Finsupp.single n m := by
  rw [charHomotopy, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
    charHomotopyTerm, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply]
  rfl

section ExactnessOnModule
variable (hσ : Function.Bijective σ) (δ : SigmaDerivation σ) (M : Type v)
  [AddCommGroup M] [Module R M] [Module (OreExtension σ δ) M]
  [IsScalarTower R (OreExtension σ δ) M]

/-- Under `balancedExtensionCompAddEquiv` and `balancedExtensionAddEquiv`, `charSeqD1` acts on
monomials by `Finsupp.single n m ↦ Finsupp.single (n + 1) m - Finsupp.single n (X • m)`. -/
theorem balancedExtensionAddEquiv_charSeqD1_symm_single (n : ℕ) (m : M) :
    balancedExtensionAddEquiv hσ δ M
        (charSeqD1 σ δ M ((balancedExtensionCompAddEquiv hσ δ M).symm (Finsupp.single n m))) =
      Finsupp.single (n + 1) m - Finsupp.single n ((X : OreExtension σ δ) • m) := by
  rw [balancedExtensionCompAddEquiv_symm_single, charSeqD1_tmul, ← pow_succ, map_sub,
    ← balancedExtensionAddEquiv_symm_single hσ δ M (n + 1),
    ← balancedExtensionAddEquiv_symm_single hσ δ M n,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Under `balancedExtensionAddEquiv`, `charSeqD0` sends `b` to `b.sum (fun n m ↦ (X ^ n) • m)`. -/
theorem charSeqD0_balancedExtensionAddEquiv_symm (b : ℕ →₀ M) :
    charSeqD0 σ δ M ((balancedExtensionAddEquiv hσ δ M).symm b) =
      b.sum fun n m ↦ ((X : OreExtension σ δ) ^ n) • m := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add, Finsupp.sum_add_index' (fun _ ↦ smul_zero _)
      (fun _ _ _ ↦ smul_add _ _ _), ih₁, ih₂]
  | single _ _ => simp

private def charTransportD1 : (ℕ →₀ M) →+ (ℕ →₀ M) :=
  ((balancedExtensionAddEquiv hσ δ M).toAddMonoidHom.comp (charSeqD1 σ δ M).toAddMonoidHom).comp
    (balancedExtensionCompAddEquiv hσ δ M).symm.toAddMonoidHom

private theorem charHomotopy_charTransportD1 (b : ℕ →₀ M) :
    charHomotopy σ δ M (charTransportD1 hσ δ M b) = b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single n m =>
    change charHomotopy σ δ M (balancedExtensionAddEquiv hσ δ M
      (charSeqD1 σ δ M ((balancedExtensionCompAddEquiv hσ δ M).symm (Finsupp.single n m)))) = _
    rw [balancedExtensionAddEquiv_charSeqD1_symm_single, map_sub, charHomotopy_single_succ,
      add_sub_cancel_left]

private theorem charTransportD1_charHomotopy_add (b : ℕ →₀ M) :
    charTransportD1 hσ δ M (charHomotopy σ δ M b) +
        Finsupp.single 0 (charSeqD0 σ δ M ((balancedExtensionAddEquiv hσ δ M).symm b)) = b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, Finsupp.single_add]
    conv_rhs => rw [← ih₁, ← ih₂]
    abel
  | single n m =>
    rw [balancedExtensionAddEquiv_symm_single, charSeqD0_tmul]
    induction n generalizing m with
    | zero =>
      rw [charHomotopy, Finsupp.liftAddHom_apply_single, charHomotopyTerm,
        AddMonoidHom.zero_apply, map_zero, zero_add, pow_zero, one_smul]
    | succ n ih =>
      have h1 : charTransportD1 hσ δ M (Finsupp.single n m) =
          Finsupp.single (n + 1) m - Finsupp.single n ((X : OreExtension σ δ) • m) :=
        balancedExtensionAddEquiv_charSeqD1_symm_single hσ δ M n m
      rw [charHomotopy_single_succ, map_add, h1, pow_succ, mul_smul]
      nth_rw 2 [← ih ((X : OreExtension σ δ) • m)]
      abel

include hσ in
/-- For bijective `σ`, the characteristic differential `charSeqD1 σ δ M` is injective. -/
theorem charSeqD1_injective : Function.Injective (charSeqD1 σ δ M) := fun x y hxy ↦ by
  apply (balancedExtensionCompAddEquiv hσ δ M).injective
  have htr : charTransportD1 hσ δ M (balancedExtensionCompAddEquiv hσ δ M x) =
      charTransportD1 hσ δ M (balancedExtensionCompAddEquiv hσ δ M y) := by
    change balancedExtensionAddEquiv hσ δ M
        (charSeqD1 σ δ M ((balancedExtensionCompAddEquiv hσ δ M).symm
          (balancedExtensionCompAddEquiv hσ δ M x))) = _
    rw [AddEquiv.symm_apply_apply, hxy]
    exact congrArg (balancedExtensionAddEquiv hσ δ M) (congrArg (charSeqD1 σ δ M)
      ((balancedExtensionCompAddEquiv hσ δ M).symm_apply_apply y).symm)
  simpa only [charHomotopy_charTransportD1] using congrArg (charHomotopy σ δ M) htr

include hσ in
/-- For bijective `σ`, `charSeqD1 σ δ M` followed by `charSeqD0 σ δ M` is exact. -/
theorem exact_charSeqD1_charSeqD0 :
    Function.Exact (charSeqD1 σ δ M) (charSeqD0 σ δ M) := fun z ↦ by
  refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (charSeqD0_comp_charSeqD1 σ δ M) w⟩
  let b : ℕ →₀ M := balancedExtensionAddEquiv hσ δ M z
  refine ⟨(balancedExtensionCompAddEquiv hσ δ M).symm (charHomotopy σ δ M b), ?_⟩
  apply (balancedExtensionAddEquiv hσ δ M).injective
  change charTransportD1 hσ δ M (charHomotopy σ δ M b) = b
  have hsum := charTransportD1_charHomotopy_add hσ δ M b
  have hd0 : charSeqD0 σ δ M ((balancedExtensionAddEquiv hσ δ M).symm b) = 0 := by
    simpa [b] using hz
  rwa [hd0, Finsupp.single_zero, add_zero] at hsum
end ExactnessOnModule

end CharacteristicExactness

/-! ### 3. Kaplansky–McConnell–Robson global dimension bound -/

section GlobalDimension

variable {k : Type*} {R : Type u} [CommSemiring k] [Ring R] [Algebra k R]

/-- **Module-level Kaplansky–McConnell–Robson bound**: if `σ` is bijective and the restriction of
scalars of `M` to `R` has projective dimension `≤ n`, then `M` has projective dimension
`≤ n + 1`. -/
theorem hasProjectiveDimensionLE_succ_of_bijective {σ : R →ₐ[k] R}
    (hσ : Function.Bijective σ) (δ : SigmaDerivation σ) [Small.{v} R]
    (M : ModuleCat.{v} (OreExtension σ δ)) (n : ℕ)
    (hM : HasProjectiveDimensionLE
      (ModuleCat.of R ((ModuleCat.restrictScalars ι₀[σ, δ]).obj M)) n) :
    HasProjectiveDimensionLE M (n + 1) := by
  -- Step 1: lift `M` to `max u v` so `R` and `OreExtension σ δ` are small in the module universe.
  have : Small.{max u v} R := Small.mk' Equiv.ulift.{v, u}.symm
  have : Small.{max u v} (OreExtension σ δ) := Small.mk' Equiv.ulift.{v, u}.symm
  let M' : ModuleCat.{max u v} (OreExtension σ δ) :=
    ModuleCat.of (OreExtension σ δ) (ULift.{u, v} M)
  let M₀ : ModuleCat.{max u v} R := (ModuleCat.restrictScalars ι₀[σ, δ]).obj M'
  let eR : ((ModuleCat.restrictScalars ι₀[σ, δ]).obj M) ≃ₗ[R] M₀ :=
    { toFun := fun m ↦ ULift.up.{u, v} (show M from m), map_add' := fun _ _ ↦ rfl
      invFun := fun m ↦ (show (ModuleCat.restrictScalars _).obj M from ULift.down m)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hM'R : HasProjectiveDimensionLE M₀ n :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, max u v} eR n
  have : IsScalarTower R (OreExtension σ δ) M₀ :=
    ⟨fun r s m ↦ by
      change (r • s) • (show M' from m) = ι₀[σ, δ] r • (s • (show M' from m))
      rw [CRingHom_eq_C, smul_eq_C_mul, mul_smul]⟩
  -- Step 2: form the short exact characteristic sequence for `M'` and transfer `pd ≤ n`.
  have h₁ :=
    hasProjectiveDimensionLE_balancedExtension_comp (k := k) (σ := σ) hσ δ (P := M₀) n hM'R
  have h₂ := hasProjectiveDimensionLE_balancedExtension (k := k) (σ := σ) hσ δ (P := M₀) n hM'R
  let T : ShortComplex (ModuleCat.{max u v} (OreExtension σ δ)) :=
    .mk (ModuleCat.ofHom (charSeqD1 σ δ M₀)) (ModuleCat.ofHom (charSeqD0 σ δ M₀))
      (ModuleCat.hom_ext (charSeqD0_comp_charSeqD1 σ δ M₀))
  have hT : T.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mpr
        (exact_charSeqD1_charSeqD0 hσ δ M₀)
      mono_f := (ModuleCat.mono_iff_injective _).mpr (charSeqD1_injective hσ δ M₀)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (charSeqD0_surjective σ δ M₀) }
  -- Step 3: deduce `pd_S(M') ≤ n + 1` from the short exact sequence and descend back to `M`.
  have hM'S : HasProjectiveDimensionLE M' (n + 1) :=
    hT.hasProjectiveDimensionLT_X₃ (n + 1) h₁
      (hasProjectiveDimensionLT_of_ge T.X₂ (n + 1) (n + 2) (Nat.le_succ _))
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{max u v, v}
    (M := M') (N := M) (ULift.moduleEquiv (R := OreExtension σ δ) (M := M)) (n + 1)

/-- **Kaplansky–McConnell–Robson global dimension inequality**: for bijective `σ : R →ₐ[k] R`,
`globalDimension (OreExtension σ δ) ≤ globalDimension R + 1`. -/
theorem globalDimension_le_add_one {σ : R →ₐ[k] R} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) [Small.{v} R] :
    TauCeti.globalDimension.{v} (OreExtension σ δ) ≤ TauCeti.globalDimension.{v} R + 1 := by
  rw [TauCeti.globalDimension_eq_globalDimension.{v, u} (OreExtension σ δ),
    TauCeti.globalDimension_eq_globalDimension.{v, u} R]
  induction h : TauCeti.globalDimension.{u} R using WithBot.recBotCoe with
  | bot =>
    have : Subsingleton R := (TauCeti.globalDimension_eq_bot_iff.{u} R).mp h
    have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact ((TauCeti.globalDimension_eq_bot_iff.{u} (OreExtension σ δ)).mpr this).le
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      change TauCeti.globalDimension.{u} (OreExtension σ δ) ≤ ((n + 1 : ℕ) : WithBot ℕ∞)
      refine (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u}
        (OreExtension σ δ) (n + 1)).mpr fun M ↦ ?_
      exact hasProjectiveDimensionLE_succ_of_bijective hσ δ M n
        ((TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u} R n).mp h.le _)

end GlobalDimension

section DivisionRing

/-- Over any division ring `D` and arbitrary `(σ, δ)`, `1 ≤ globalDimension (OreExtension σ δ)`. -/
theorem one_le_globalDimension_of_divisionRing {k : Type*} {D : Type u} [CommSemiring k]
    [DivisionRing D] [Algebra k D] (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) [Small.{v} D] :
    1 ≤ TauCeti.globalDimension.{v} (OreExtension σ δ) := by
  rw [TauCeti.globalDimension_eq_globalDimension.{v, u} (OreExtension σ δ)]
  let S := OreExtension σ δ
  let I : Ideal S := Ideal.span {X}
  let Q : ModuleCat.{u} S := ModuleCat.of S (S ⧸ I)
  refine ((projectiveDimension_ge_iff Q 1).mpr fun h0 ↦ ?_).trans
    (ModuleCat.projectiveDimension_le_globalDimension Q)
  -- Step 1: a projective section `s : S ⧸ S X →ₗ[S] S` must vanish on `1 + S X`.
  have : Projective Q := projective_iff_hasProjectiveDimensionLT_one.mpr h0
  have : Module.Projective S (S ⧸ I) := Q.projective_of_module_projective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective
  have hIX : I.mkQ (X : S) = 0 :=
    (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.mem_span_singleton_self X)
  have hXe : (X : S) * s (I.mkQ 1) = 0 := by
    change (X : S) • s (I.mkQ 1) = 0
    rw [← s.map_smul, ← map_smul, smul_eq_mul, mul_one, hIX, map_zero]
  have he0 : s (I.mkQ 1) = 0 :=
    (mul_eq_zero.mp hXe).resolve_left (monic_X (σ := σ) (δ := δ)).ne_zero
  -- Step 2: deduce `1 ∈ S X` and contradict `natDegree (q * X) = q.natDegree + 1`.
  have hmk1 : I.mkQ (1 : S) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, he0, map_zero] using
      (LinearMap.congr_fun hs (I.mkQ 1)).symm
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero I).mp hmk1)
  have hdeg := (monic_X (σ := σ) (δ := δ)).natDegree_mul
    (p := q) (fun h ↦ one_ne_zero (by rw [← hq, h, zero_mul]))
  rw [hq, natDegree_one, natDegree_X] at hdeg
  omega

/-- Over any division ring `D` with bijective `σ : D →ₐ[k] D`, `OreExtension σ δ` has left global
dimension `1`. -/
theorem globalDimension_eq_one_of_divisionRing {k : Type*} {D : Type u} [CommSemiring k]
    [DivisionRing D] [Algebra k D] {σ : D →ₐ[k] D} (hσ : Function.Bijective σ)
    (δ : SigmaDerivation σ) [Small.{v} D] :
    TauCeti.globalDimension.{v} (OreExtension σ δ) = 1 :=
  le_antisymm ((globalDimension_le_add_one hσ δ).trans_eq <| by
    rw [TauCeti.globalDimension_eq_zero_of_isSemisimpleRing.{v} D, zero_add])
    (one_le_globalDimension_of_divisionRing σ δ)

-- Non-vacuity witness: `OreExtension (AlgHom.id ℚ ℚ) 0` has left global dimension `1`.
example : TauCeti.globalDimension.{0} (OreExtension (AlgHom.id ℚ ℚ) 0) = 1 :=
  globalDimension_eq_one_of_divisionRing Function.bijective_id 0

end DivisionRing

end PaperLib.OreExtension
