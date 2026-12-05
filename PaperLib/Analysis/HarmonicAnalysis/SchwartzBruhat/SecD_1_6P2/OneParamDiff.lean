module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.CharacterSeparation
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.RealPontryaginDual
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# One-Parameter Subgroups, Invariant Differential Operators, and Symbols

For a topological abelian group $G$ (and, for separation and injectivity results, a Hausdorff
locally compact abelian group $G$), this module develops continuous one-parameter subgroups $L(G)$,
smooth functions along one-parameter subgroups, translation-invariant first-order differential
operators $\mathrm{Diff}_{\mathbb{R}}^1(G)$ and the commutative differential operator algebra
$\mathrm{Diff}(G)$, and their symbol homomorphisms on the Pontryagin dual $\widehat{G}$:

1. **Compact-to-real rigidity**: every continuous homomorphism from a compact topological monoid
   into `Multiplicative ℝ` is trivial (`PontryaginDual.hom_real_eq_one_of_compact`).
2. **One-parameter subgroups `OneParamSubgroup G`**: wrapped around `Multiplicative ℝ →ₜ* G` with
   the compact-open topology and topological $\mathbb{R}$-vector space structure.
3. **Dual composition and real homomorphisms**: `PontryaginDual.dualComposition`,
   `PontryaginDual.toRealHom`, joint continuity of $(a, \chi) \mapsto \lambda_{a,\chi}$, the
   exponential identity $\chi(a(t)) = \exp(2\pi i\,\lambda_{a,\chi}\,t)$, injectivity via character
   separation, and continuous $\mathbb{R}$-linear equivalences under Pontryagin reflexivity.
4. **Smooth functions and invariant differential operators**: `PontryaginDual.IsOneParamSmooth`,
   `PontryaginDual.SmoothFun`, commuting directional derivatives `PontryaginDual.partialDerivOp`,
   first-order operators `PontryaginDual.DiffOp1` isomorphic to `OneParamSubgroup G` via
   `PontryaginDual.partialDerivEquiv`, and the commutative algebra `PontryaginDual.DiffAlg`.
5. **Symbol homomorphism and `sigmaMap`**: `PontryaginDual.symbol`, `PontryaginDual.sigmaMap`,
   commutativity of the canonical square with `PontryaginDual.homRealEquiv`, uniqueness of the
   exponential characterization, $p(\partial_a) = 2\pi i\,\sigma(\partial_a)$ taking values in
   $2\pi i\,\mathbb{R}$, compact-subgroup invariance of symbols, and $\mathbb{R}$-linear
   isomorphism under Pontryagin reflexivity.

## Main declarations

* `PontryaginDual.hom_real_eq_one_of_compact`,
  `PontryaginDual.hom_real_apply_eq_one_of_isCompact_subgroup`,
  `PontryaginDual.hom_real_apply_mul_eq_of_isCompact_subgroup`.
* `PontryaginDual.OneParamSubgroup`, `PontryaginDual.homRealCLE`.
* `PontryaginDual.dualComposition`, `PontryaginDual.toRealHom`,
  `PontryaginDual.coe_apply_oneParamSubgroup_eq_exp`,
  `PontryaginDual.continuous_toAdd_toRealHom_uncurry`, `PontryaginDual.toRealHom_injective`,
 * `PontryaginDual.dualCompositionCLEOfSurjectiveBidualHom`,
  `PontryaginDual.toRealHomCLEOfSurjectiveBidualHom`.
* `PontryaginDual.partialDeriv`, `PontryaginDual.IsOneParamSmooth`, `PontryaginDual.SmoothFun`,
  `PontryaginDual.partialDerivOp`, `PontryaginDual.partialDerivOp_comm`,
  `PontryaginDual.DiffOp1`, `PontryaginDual.partialDerivEquiv`, `PontryaginDual.DiffAlg`.
* `PontryaginDual.symbol`, `PontryaginDual.diffAlg_apply_charSmoothFun`,
  `PontryaginDual.symbol_mul_eq_of_isCompact_subgroup`,
  `PontryaginDual.symbol_bidualHom_mul_eq_of_isCompact_subgroup`.
* `PontryaginDual.sigmaMap`, `PontryaginDual.sigmaLinearMap`,
  `PontryaginDual.homRealEquiv_sigmaMap_partialDerivEquiv`, `PontryaginDual.diagram_comm_linear`,
  `PontryaginDual.coe_apply_eq_exp_sigmaMap`, `PontryaginDual.eq_of_coe_apply_eq_exp_sigmaMap`,
  `PontryaginDual.symbol_partialDerivAlg_eq_two_pi_I_mul_sigmaMap`,
  `PontryaginDual.symbol_diffOp1ToAlg_eq_two_pi_I_mul_sigmaMap`,
  `PontryaginDual.exists_real_symbol_partialDerivAlg`,
  `PontryaginDual.sigmaLinearEquivOfSurjectiveBidualHom`.
* `PontryaginDual.realIdOneParam`, `PontryaginDual.circleExpOneParam`,
  `PontryaginDual.symbol_realIdOneParam_realFourierChar_one_ne_zero`,
  `PontryaginDual.circleExpOneParam_ne_zero`, `PontryaginDual.hom_real_circle_eq_one`.

## Source correspondence

* F. Bruhat, *Distributions sur un groupe localement compact*, Bull. Soc. Math. France 89 (1961),
  43–75; M. S. Osborne, *On the Schwartz–Bruhat space*, J. Funct. Anal. 19 (1975), 40–49;
  G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., Ch. 4.
* Self-contained formalization of one-parameter subgroups, invariant differential operators, the
  canonical commuting square, exponential uniqueness, first-order symbols, and compact invariance.
-/

@[expose] public section
noncomputable section

open Complex Filter Real Set Topology
open scoped ContDiff

namespace PontryaginDual

section CompactRealHom

/-- Every continuous monoid homomorphism from a compact topological monoid into `Multiplicative ℝ`
is trivial. -/
theorem hom_real_eq_one_of_compact {K : Type*} [Monoid K] [TopologicalSpace K] [CompactSpace K]
    (φ : K →ₜ* Multiplicative ℝ) : φ = 1 := by
  ext x
  change φ x = 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  set f : K → ℝ := fun y ↦ Multiplicative.toAdd (φ y)
  have hf_cont : Continuous f := continuous_toAdd.comp (map_continuous φ)
  obtain ⟨M, hM⟩ := (isCompact_range hf_cont).isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ y : K, |f y| ≤ M := fun y ↦ by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨y, rfl⟩
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (M / |f x|)
  have hpow : f (x ^ n) = (n : ℝ) * f x := by
    simp only [f, map_pow, toAdd_pow, nsmul_eq_mul]
  have hle : (n : ℝ) * |f x| ≤ M := by
    have h1 := hbound (x ^ n)
    rwa [hpow, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at h1
  have hgt : M < (n : ℝ) * |f x| := (div_lt_iff₀ hpos).mp hn
  linarith

/-- Any continuous homomorphism into `Multiplicative ℝ` vanishes on every compact subgroup. -/
theorem hom_real_apply_eq_one_of_isCompact_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →ₜ* Multiplicative ℝ) (K : Subgroup G) (hK : IsCompact (K : Set G))
    {k : G} (hk : k ∈ K) : φ k = 1 := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ψ : K →ₜ* Multiplicative ℝ :=
    { toFun := fun x ↦ φ x.1
      map_one' := _root_.map_one φ
      map_mul' := fun x y ↦ _root_.map_mul φ x.1 y.1
      continuous_toFun := (map_continuous φ).comp continuous_subtype_val }
  exact DFunLike.congr_fun (hom_real_eq_one_of_compact ψ) ⟨k, hk⟩

/-- Any continuous homomorphism into `Multiplicative ℝ` is invariant under multiplication by
elements of a compact subgroup. -/
theorem hom_real_apply_mul_eq_of_isCompact_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →ₜ* Multiplicative ℝ) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (g : G) {k : G} (hk : k ∈ K) : φ (g * k) = φ g := by
  rw [_root_.map_mul, hom_real_apply_eq_one_of_isCompact_subgroup φ K hK hk, mul_one]

end CompactRealHom

section OneParamSubgroup

/-- Multiplication by `r : ℝ` as a continuous monoid endomorphism of `Multiplicative ℝ`. -/
def realScaleHom (r : ℝ) : Multiplicative ℝ →ₜ* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (r * Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := Multiplicative.toAdd.injective (by simp [mul_add])
  continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)

@[simp, grind =]
theorem realScaleHom_apply (r : ℝ) (x : Multiplicative ℝ) :
    realScaleHom r x = Multiplicative.ofAdd (r * Multiplicative.toAdd x) :=
  rfl

/-- A continuous one-parameter subgroup of a topological monoid `G`, represented by a continuous
monoid homomorphism `Multiplicative ℝ →ₜ* G`. -/
structure OneParamSubgroup (G : Type*) [Monoid G] [TopologicalSpace G] where
  /-- The underlying continuous monoid homomorphism `Multiplicative ℝ →ₜ* G`. -/
  toHom : Multiplicative ℝ →ₜ* G

namespace OneParamSubgroup

section Monoid

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Coercion of a one-parameter subgroup to a function `ℝ → G` via `Multiplicative.ofAdd`. -/
instance instFunLike : FunLike (OneParamSubgroup G) ℝ G where
  coe a t := a.toHom (Multiplicative.ofAdd t)
  coe_injective a b h := by
    cases a; cases b; congr 1
    exact ContinuousMonoidHom.ext fun x ↦ by simpa using congrFun h (Multiplicative.toAdd x)

/-- Every one-parameter subgroup is continuous as a function `ℝ → G`. -/
instance instContinuousMapClass : ContinuousMapClass (OneParamSubgroup G) ℝ G where
  map_continuous a := (map_continuous a.toHom).comp continuous_ofAdd

@[ext] theorem ext {a b : OneParamSubgroup G} (h : ∀ t : ℝ, a t = b t) : a = b := DFunLike.ext a b h

/-- Evaluation formula for a one-parameter subgroup. -/
theorem coe_apply (a : OneParamSubgroup G) (t : ℝ) : a t = a.toHom (Multiplicative.ofAdd t) := rfl

@[simp] theorem toHom_apply (a : OneParamSubgroup G) (x : Multiplicative ℝ) :
    a.toHom x = a (Multiplicative.toAdd x) := by rw [coe_apply, ofAdd_toAdd]

@[simp] theorem map_zero (a : OneParamSubgroup G) : a 0 = 1 := by
  rw [coe_apply, ofAdd_zero, _root_.map_one]

@[simp] theorem map_add (a : OneParamSubgroup G) (s t : ℝ) : a (s + t) = a s * a t := by
  rw [coe_apply, ofAdd_add, _root_.map_mul, coe_apply, coe_apply]

/-- Compact-open topology on `OneParamSubgroup G`, induced from `Multiplicative ℝ →ₜ* G`. -/
instance instTopologicalSpace : TopologicalSpace (OneParamSubgroup G) :=
  TopologicalSpace.induced OneParamSubgroup.toHom inferInstance

/-- `OneParamSubgroup.toHom` is topologically inducing. -/
theorem isInducing_toHom :
    Topology.IsInducing (OneParamSubgroup.toHom : OneParamSubgroup G → (Multiplicative ℝ →ₜ* G)) :=
  ⟨rfl⟩

/-- `OneParamSubgroup.toHom` is a topological embedding. -/
theorem isEmbedding_toHom :
    Topology.IsEmbedding
      (OneParamSubgroup.toHom : OneParamSubgroup G → (Multiplicative ℝ →ₜ* G)) :=
  ⟨isInducing_toHom, fun a b h ↦ by cases a; cases b; congr 1⟩

variable (G) in
/-- The canonical homeomorphism `OneParamSubgroup G ≃ₜ (Multiplicative ℝ →ₜ* G)`. -/
def toHomHomeomorph : OneParamSubgroup G ≃ₜ (Multiplicative ℝ →ₜ* G) where
  toFun := OneParamSubgroup.toHom
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_toHom.continuous
  continuous_invFun := isInducing_toHom.continuous_iff.mpr continuous_id

/-- Hausdorffness of `OneParamSubgroup G` when `G` is Hausdorff. -/
instance instT2Space [T2Space G] : T2Space (OneParamSubgroup G) :=
  isEmbedding_toHom.t2Space

/-- Joint evaluation `(a, t) ↦ a t` is continuous on `OneParamSubgroup G × ℝ`. -/
theorem continuous_eval :
    Continuous (fun p : OneParamSubgroup G × ℝ ↦ p.1 p.2) :=
  (ContinuousEval.continuous_eval (F := Multiplicative ℝ →ₜ* G)).comp
    (isInducing_toHom.continuous.prodMap continuous_ofAdd)

/-- Scalar action of `ℝ` on `OneParamSubgroup G` by reparametrization `(r • a) t = a (r * t)`. -/
instance instSMulReal : SMul ℝ (OneParamSubgroup G) where
  smul r a := ⟨a.toHom.comp (realScaleHom r)⟩

@[simp, grind =]
theorem smul_apply (r : ℝ) (a : OneParamSubgroup G) (t : ℝ) : (r • a) t = a (r * t) := by
  change a.toHom (realScaleHom r (Multiplicative.ofAdd t)) = a (r * t)
  simp [realScaleHom_apply]

@[simp]
theorem toHom_smul (r : ℝ) (a : OneParamSubgroup G) :
    (r • a).toHom = a.toHom.comp (realScaleHom r) :=
  rfl

/-- Scalar multiplication `ℝ × OneParamSubgroup G → OneParamSubgroup G` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (OneParamSubgroup G) where
  continuous_smul := by
    rw [isInducing_toHom.continuous_iff]
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun q : (ℝ × OneParamSubgroup G) × Multiplicative ℝ ↦
      q.1.2 (q.1.1 * Multiplicative.toAdd q.2))
    exact continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).mul (continuous_toAdd.comp continuous_snd)))

end Monoid

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

@[simp]
theorem map_neg (a : OneParamSubgroup G) (t : ℝ) : a (-t) = (a t)⁻¹ := by
  rw [coe_apply, ofAdd_neg, map_inv, coe_apply]

@[simp]
theorem map_sub (a : OneParamSubgroup G) (s t : ℝ) : a (s - t) = a s / a t := by
  rw [sub_eq_add_neg, map_add, map_neg, div_eq_mul_inv]

end Group

section CommGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Additive abelian group structure on `OneParamSubgroup G` given by pointwise multiplication. -/
instance instAddCommGroup : AddCommGroup (OneParamSubgroup G) where
  zero := ⟨1⟩
  add a b := ⟨a.toHom * b.toHom⟩
  neg a := ⟨a.toHom⁻¹⟩
  sub a b := ⟨a.toHom / b.toHom⟩
  nsmul n a := ⟨a.toHom ^ n⟩
  zsmul n a := ⟨a.toHom ^ n⟩
  zero_add a := ext fun t ↦ one_mul (a t)
  add_zero a := ext fun t ↦ mul_one (a t)
  add_assoc a b c := ext fun t ↦ mul_assoc (a t) (b t) (c t)
  add_comm a b := ext fun t ↦ mul_comm (a t) (b t)
  neg_add_cancel a := ext fun t ↦ inv_mul_cancel (a t)
  sub_eq_add_neg a b := ext fun t ↦ div_eq_mul_inv (a t) (b t)
  nsmul_zero a := isEmbedding_toHom.injective (pow_zero a.toHom)
  nsmul_succ n a := isEmbedding_toHom.injective (pow_succ a.toHom n)
  zsmul_zero' a := isEmbedding_toHom.injective (zpow_zero a.toHom)
  zsmul_succ' n a := isEmbedding_toHom.injective (zpow_add_one a.toHom (n : ℤ))
  zsmul_neg' n a := isEmbedding_toHom.injective <| by
    change a.toHom ^ (Int.negSucc n) = (a.toHom ^ (n.succ : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast]

@[simp, grind =] theorem zero_apply (t : ℝ) : (0 : OneParamSubgroup G) t = 1 := rfl

@[simp, grind =] theorem add_apply (a b : OneParamSubgroup G) (t : ℝ) : (a + b) t = a t * b t := rfl

@[simp, grind =] theorem neg_apply (a : OneParamSubgroup G) (t : ℝ) : (-a) t = (a t)⁻¹ := rfl

@[simp, grind =] theorem sub_apply (a b : OneParamSubgroup G) (t : ℝ) : (a - b) t = a t / b t := rfl

@[simp] theorem toHom_zero : (0 : OneParamSubgroup G).toHom = 1 := rfl

@[simp] theorem toHom_add (a b : OneParamSubgroup G) : (a + b).toHom = a.toHom * b.toHom := rfl

@[simp] theorem toHom_neg (a : OneParamSubgroup G) : (-a).toHom = a.toHom⁻¹ := rfl

/-- Real vector space structure on `OneParamSubgroup G` for a commutative topological group `G`. -/
instance instModuleReal : Module ℝ (OneParamSubgroup G) where
  one_smul a := ext fun t ↦ by simp [smul_apply]
  mul_smul r s a := ext fun t ↦ by simp only [smul_apply]; exact congrArg a (by ring)
  smul_zero r := ext fun t ↦ by simp [smul_apply]
  smul_add r a b := ext fun t ↦ by simp [smul_apply]
  add_smul r s a := ext fun t ↦ by simp only [smul_apply, add_apply, add_mul, map_add]
  zero_smul a := ext fun t ↦ by simp [smul_apply]

/-- Continuity of the additive group operations on `OneParamSubgroup G`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (OneParamSubgroup G) where
  continuous_add := by
    rw [isInducing_toHom.continuous_iff]
    exact continuous_mul.comp
      ((isInducing_toHom (G := G)).continuous.prodMap (isInducing_toHom (G := G)).continuous)
  continuous_neg := by
    rw [isInducing_toHom.continuous_iff]
    exact ContinuousInv.continuous_inv.comp (isInducing_toHom (G := G)).continuous

end CommGroup

end OneParamSubgroup

end OneParamSubgroup

section RealHomModule

variable (H : Type*) [Monoid H] [TopologicalSpace H]

/-- Pointwise real scalar multiplication on `Additive (H →ₜ* Multiplicative ℝ)`. -/
scoped instance instSMulRealAdditiveHomReal : SMul ℝ (Additive (H →ₜ* Multiplicative ℝ)) where
  smul r φ := Additive.ofMul ((realScaleHom r).comp (Additive.toMul φ))

variable {H} in
@[simp, grind =]
theorem toAdd_toMul_smul_realHom (r : ℝ) (φ : Additive (H →ₜ* Multiplicative ℝ)) (h : H) :
    Multiplicative.toAdd (Additive.toMul (r • φ) h) =
      r * Multiplicative.toAdd (Additive.toMul φ h) :=
  rfl

/-- Pointwise real vector space structure on `Additive (H →ₜ* Multiplicative ℝ)`. -/
scoped instance instModuleRealAdditiveHomReal : Module ℝ (Additive (H →ₜ* Multiplicative ℝ)) where
  one_smul _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (one_mul _)
  mul_smul r s _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (mul_assoc r s _)
  smul_zero r := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (mul_zero r)
  smul_add r _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (mul_add r _ _)
  add_smul r s _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (add_mul r s _)
  zero_smul _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (zero_mul _)

/-- Auxiliary inducing map `Additive (H →ₜ* Multiplicative ℝ) → C(H, ℝ)`. -/
private def additiveHomRealToContinuousMap :
    Additive (H →ₜ* Multiplicative ℝ) → C(H, ℝ) := fun φ ↦
  ⟨fun h ↦ Multiplicative.toAdd (Additive.toMul φ h),
    continuous_toAdd.comp (map_continuous (Additive.toMul φ))⟩

/-- `additiveHomRealToContinuousMap` is topologically inducing for compact-open topologies. -/
private theorem isInducing_additiveHomRealToContinuousMap :
    Topology.IsInducing (additiveHomRealToContinuousMap H) := by
  let e : C(H, Multiplicative ℝ) ≃ₜ C(H, ℝ) :=
    { toFun := fun f ↦ ⟨fun h ↦ Multiplicative.toAdd (f h), continuous_toAdd.comp f.continuous⟩
      invFun := fun f ↦ ⟨fun h ↦ Multiplicative.ofAdd (f h), continuous_ofAdd.comp f.continuous⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ContinuousMap.continuous_postcomp ⟨Multiplicative.toAdd, continuous_toAdd⟩
      continuous_invFun :=
        ContinuousMap.continuous_postcomp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩ }
  exact e.isInducing.comp (ContinuousMonoidHom.isInducing_toContinuousMap H (Multiplicative ℝ))

/-- Real scalar multiplication on `Additive (H →ₜ* Multiplicative ℝ)` is jointly continuous in the
compact-open topology. -/
scoped instance instContinuousSMulRealAdditiveHomReal :
    ContinuousSMul ℝ (Additive (H →ₜ* Multiplicative ℝ)) where
  continuous_smul := by
    have hind := isInducing_additiveHomRealToContinuousMap H
    rw [hind.continuous_iff]
    exact continuous_smul.comp (continuous_id.prodMap hind.continuous)

/-- Pointwise real scalar multiplication on
`Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))`, given by precomposing each character of
`Multiplicative ℝ` with `realScaleHom r`. -/
scoped instance instSMulRealAdditiveHomDualReal :
    SMul ℝ (Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))) where
  smul r ψ := Additive.ofMul ((PontryaginDual.map (realScaleHom r)).comp (Additive.toMul ψ))

variable {H} in
@[simp, grind =]
theorem toMul_smul_dualRealHom_apply (r : ℝ)
    (ψ : Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))) (h : H) (x : Multiplicative ℝ) :
    Additive.toMul (r • ψ) h x = Additive.toMul ψ h (realScaleHom r x) :=
  rfl

/-- Pointwise real vector space structure on
`Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))`. -/
scoped instance instModuleRealAdditiveHomDualReal :
    Module ℝ (Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))) where
  one_smul _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ by simp [realScaleHom_apply]
  mul_smul r s ψ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦
    PontryaginDual.ext fun x ↦ by
      simp only [toMul_smul_dualRealHom_apply, realScaleHom_apply, toAdd_ofAdd]
      exact congrArg (Additive.toMul ψ h) (congrArg Multiplicative.ofAdd (by ring))
  smul_zero _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ rfl
  smul_add _ _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ rfl
  add_smul _ _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ by
      simp only [toMul_smul_dualRealHom_apply, realScaleHom_apply, add_mul, ofAdd_add,
        _root_.map_mul]
      rfl
  zero_smul _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ by simp [realScaleHom_apply]

/-- Continuous `ℝ`-linear equivalence
`Additive (H →ₜ* Multiplicative ℝ) ≃L[ℝ] Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))`
induced by `PontryaginDual.homRealHomeomorph`. -/
def homRealCLE :
    Additive (H →ₜ* Multiplicative ℝ) ≃L[ℝ]
      Additive (H →ₜ* PontryaginDual (Multiplicative ℝ)) where
  toFun φ := Additive.ofMul (homRealHomeomorph H (Additive.toMul φ))
  invFun ψ := Additive.ofMul ((homRealHomeomorph H).symm (Additive.toMul ψ))
  left_inv _ := Additive.toMul.injective (by simp)
  right_inv _ := Additive.toMul.injective (by simp)
  map_add' φ₁ φ₂ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦ by
    change homRealHomeomorph H (Additive.toMul φ₁ * Additive.toMul φ₂) h =
      homRealHomeomorph H (Additive.toMul φ₁) h * homRealHomeomorph H (Additive.toMul φ₂) h
    simp
  map_smul' _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ by
      simp only [RingHom.id_apply, toMul_ofMul, homRealHomeomorph_apply, homRealEquiv_apply,
        realFourierMulEquiv_apply, realFourierChar_apply, toAdd_toMul_smul_realHom,
        toMul_smul_dualRealHom_apply, realScaleHom_apply, toAdd_ofAdd]
      exact congrArg Circle.exp (by ring)
  continuous_toFun :=
    continuous_ofMul.comp ((homRealHomeomorph H).continuous.comp continuous_toMul)
  continuous_invFun :=
    continuous_ofMul.comp ((homRealHomeomorph H).symm.continuous.comp continuous_toMul)

/-- Real scalar multiplication on `Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))` is jointly
continuous in the compact-open topology. -/
scoped instance instContinuousSMulRealAdditiveHomDualReal :
    ContinuousSMul ℝ (Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))) where
  continuous_smul := by
    have heq : (fun p : ℝ × Additive (H →ₜ* PontryaginDual (Multiplicative ℝ)) ↦ p.1 • p.2) =
        fun p ↦ homRealCLE H (p.1 • (homRealCLE H).symm p.2) := funext fun p ↦ by simp
    rw [heq]
    exact (homRealCLE H).continuous.comp
      (continuous_smul.comp (continuous_id.prodMap (homRealCLE H).symm.continuous))

@[simp, grind =]
theorem homRealCLE_apply (φ : Additive (H →ₜ* Multiplicative ℝ)) :
    homRealCLE H φ = Additive.ofMul (homRealEquiv H (Additive.toMul φ)) := by
  change Additive.ofMul (homRealHomeomorph H (Additive.toMul φ)) = _
  rw [homRealHomeomorph_apply]

@[simp, grind =]
theorem homRealCLE_symm_apply (ψ : Additive (H →ₜ* PontryaginDual (Multiplicative ℝ))) :
    (homRealCLE H).symm ψ = Additive.ofMul ((homRealEquiv H).symm (Additive.toMul ψ)) := by
  change Additive.ofMul ((homRealHomeomorph H).symm (Additive.toMul ψ)) = _
  rw [homRealHomeomorph_symm_apply]

end RealHomModule

section DualComposition

section Monoid

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- The dual-composition map sending a one-parameter subgroup `a : OneParamSubgroup G` to the
continuous homomorphism `PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)` given by
`χ ↦ χ.comp a.toHom`. -/
def dualComposition (a : OneParamSubgroup G) :
    PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ) :=
  PontryaginDual.map a.toHom

/-- Definitional unfolding of `dualComposition`. -/
theorem dualComposition_def (a : OneParamSubgroup G) :
    dualComposition a = PontryaginDual.map a.toHom :=
  rfl

@[simp, grind =]
theorem dualComposition_apply (a : OneParamSubgroup G) (χ : PontryaginDual G)
    (x : Multiplicative ℝ) : dualComposition a χ x = χ (a.toHom x) :=
  rfl

/-- Continuity of `dualComposition` in the compact-open topologies when `G` is locally compact. -/
theorem continuous_dualComposition [LocallyCompactSpace G] :
    Continuous (dualComposition (G := G)) :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    ContinuousMonoidHom.continuous_comp.comp
      (OneParamSubgroup.isInducing_toHom.continuous.prodMap continuous_id)

/-- The canonical real-valued dual homomorphism associated to a one-parameter subgroup
`a : OneParamSubgroup G`, obtained by transporting `dualComposition a` along `homRealEquiv`. -/
def toRealHom (a : OneParamSubgroup G) : PontryaginDual G →ₜ* Multiplicative ℝ :=
  (homRealHomeomorph (PontryaginDual G)).symm (dualComposition a)

/-- Characterization of `toRealHom` in terms of `homRealEquiv`. -/
theorem toRealHom_def (a : OneParamSubgroup G) :
    toRealHom a = (homRealEquiv (PontryaginDual G)).symm (dualComposition a) :=
  homRealHomeomorph_symm_apply (PontryaginDual G) (dualComposition a)

@[simp]
theorem homRealEquiv_toRealHom (a : OneParamSubgroup G) :
    homRealEquiv (PontryaginDual G) (toRealHom a) = dualComposition a := by
  rw [toRealHom_def, (homRealEquiv (PontryaginDual G)).apply_symm_apply]

@[simp]
theorem realFourierChar_toRealHom (a : OneParamSubgroup G) (χ : PontryaginDual G) :
    realFourierChar (Multiplicative.toAdd (toRealHom a χ)) = dualComposition a χ := by
  have h := DFunLike.congr_fun (homRealEquiv_toRealHom a) χ
  rw [homRealEquiv_apply, realFourierMulEquiv_apply] at h
  exact h

/-- Circle-valued exponential characterization of `toRealHom`:
`χ (a t) = Circle.exp (2 * π * toAdd (toRealHom a χ) * t)`. -/
theorem apply_oneParamSubgroup_eq_circleExp (a : OneParamSubgroup G) (χ : PontryaginDual G)
    (t : ℝ) :
    χ (a t) = Circle.exp (2 * π * Multiplicative.toAdd (toRealHom a χ) * t) := by
  have h := DFunLike.congr_fun (realFourierChar_toRealHom a χ) (Multiplicative.ofAdd t)
  rw [realFourierChar_apply, toAdd_ofAdd, dualComposition_apply] at h
  exact h.symm

/-- Complex-valued exponential characterization of `toRealHom`:
`(χ (a t) : ℂ) = Complex.exp (2 * π * I * toAdd (toRealHom a χ) * t)`. -/
theorem coe_apply_oneParamSubgroup_eq_exp (a : OneParamSubgroup G) (χ : PontryaginDual G)
    (t : ℝ) :
    (χ (a t) : ℂ) =
      Complex.exp (2 * π * I * ((Multiplicative.toAdd (toRealHom a χ) : ℝ) : ℂ) * t) := by
  rw [apply_oneParamSubgroup_eq_circleExp, Circle.coe_exp]
  congr 1; push_cast; ring

/-- Continuity of `toRealHom` in the compact-open topologies when `G` is locally compact. -/
theorem continuous_toRealHom [LocallyCompactSpace G] :
    Continuous (toRealHom (G := G)) :=
  (homRealHomeomorph (PontryaginDual G)).symm.continuous.comp continuous_dualComposition

/-- Joint continuity of `(a, χ) ↦ toAdd (toRealHom a χ)` on
`OneParamSubgroup G × PontryaginDual G` when `G` is locally compact. -/
theorem continuous_toAdd_toRealHom_uncurry [LocallyCompactSpace G] :
    Continuous (fun p : OneParamSubgroup G × PontryaginDual G ↦
      Multiplicative.toAdd (toRealHom p.1 p.2)) := by
  have hjoint : Continuous (fun q : (OneParamSubgroup G × PontryaginDual G) × Multiplicative ℝ ↦
      dualComposition q.1.1 q.1.2 q.2) := by
    change Continuous (fun q : (OneParamSubgroup G × PontryaginDual G) × Multiplicative ℝ ↦
      q.1.2 (q.1.1 (Multiplicative.toAdd q.2)))
    exact (continuous_eval (F := G →ₜ* Circle)).comp
      ((continuous_snd.comp continuous_fst).prodMk
        (OneParamSubgroup.continuous_eval.comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_toAdd.comp continuous_snd))))
  have hfreq := continuous_realAddEquiv_symm_of_continuous_uncurry
    (fun p : OneParamSubgroup G × PontryaginDual G ↦ dualComposition p.1 p.2) hjoint
  have heq : (fun p : OneParamSubgroup G × PontryaginDual G ↦
      Multiplicative.toAdd (toRealHom p.1 p.2)) =
      fun p ↦ realAddEquiv.symm (Additive.ofMul (dualComposition p.1 p.2)) := funext fun p ↦
    realFourierChar_injective (by rw [realFourierChar_toRealHom, realFourierChar_realAddEquiv_symm])
  rwa [heq]

end Monoid

section CommGroup

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `dualComposition` as an `ℝ`-linear map into
`Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))`. -/
def dualCompositionLinearMap :
    OneParamSubgroup G →ₗ[ℝ]
      Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) where
  toFun a := Additive.ofMul (dualComposition a)
  map_add' a b := Additive.toMul.injective <| ContinuousMonoidHom.ext fun χ ↦
    PontryaginDual.ext fun x ↦ by
      change χ ((a + b).toHom x) = χ (a.toHom x) * χ (b.toHom x)
      rw [OneParamSubgroup.toHom_add, ContinuousMonoidHom.mul_apply, _root_.map_mul]
  map_smul' _ _ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    PontryaginDual.ext fun _ ↦ rfl

@[simp, grind =] theorem dualCompositionLinearMap_apply (a : OneParamSubgroup G) :
    dualCompositionLinearMap G a = Additive.ofMul (dualComposition a) := rfl

/-- `toRealHom` as an `ℝ`-linear map into `Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`. -/
def toRealHomLinearMap :
    OneParamSubgroup G →ₗ[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  (homRealCLE (PontryaginDual G)).symm.toLinearMap.comp (dualCompositionLinearMap G)

@[simp, grind =] theorem toRealHomLinearMap_apply (a : OneParamSubgroup G) :
    toRealHomLinearMap G a = Additive.ofMul (toRealHom a) := rfl

/-- `dualComposition` as a continuous `ℝ`-linear map when `G` is locally compact. -/
def dualCompositionCLM [LocallyCompactSpace G] :
    OneParamSubgroup G →L[ℝ]
      Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) where
  toLinearMap := dualCompositionLinearMap G
  cont := continuous_ofMul.comp continuous_dualComposition

/-- `toRealHom` as a continuous `ℝ`-linear map when `G` is locally compact. -/
def toRealHomCLM [LocallyCompactSpace G] :
    OneParamSubgroup G →L[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  (homRealCLE (PontryaginDual G)).symm.toContinuousLinearMap.comp (dualCompositionCLM G)

@[simp, grind =] theorem dualCompositionCLM_apply [LocallyCompactSpace G] (a : OneParamSubgroup G) :
    dualCompositionCLM G a = Additive.ofMul (dualComposition a) := rfl

@[simp, grind =] theorem toRealHomCLM_apply [LocallyCompactSpace G] (a : OneParamSubgroup G) :
    toRealHomCLM G a = Additive.ofMul (toRealHom a) := rfl

end CommGroup

section SeparationAndReflexivity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Two one-parameter subgroups of a Hausdorff locally compact abelian group are equal if every
continuous character agrees on them. -/
theorem eq_of_forall_char_apply_eq {a₁ a₂ : OneParamSubgroup G}
    (h : ∀ (χ : PontryaginDual G) (t : ℝ), χ (a₁ t) = χ (a₂ t)) : a₁ = a₂ := by
  ext t
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_character_ne_one (fun h1 ↦ hne (eq_of_mul_inv_eq_one h1))
  exact hχ (by rw [_root_.map_mul, map_inv, h χ t, mul_inv_cancel])

/-- Injectivity of `dualComposition` on a Hausdorff locally compact abelian group. -/
theorem dualComposition_injective :
    Function.Injective (dualComposition (G := G)) := fun a₁ a₂ h ↦
  eq_of_forall_char_apply_eq fun χ t ↦ by
    have ht := DFunLike.congr_fun (DFunLike.congr_fun h χ) (Multiplicative.ofAdd t)
    simpa only [dualComposition_apply, OneParamSubgroup.toHom_apply, toAdd_ofAdd] using ht

/-- Injectivity of `toRealHom` on a Hausdorff locally compact abelian group. -/
theorem toRealHom_injective :
    Function.Injective (toRealHom (G := G)) := fun a₁ a₂ h ↦
  dualComposition_injective <| by
    rw [← homRealEquiv_toRealHom a₁, ← homRealEquiv_toRealHom a₂, h]

/-- Uniqueness of the one-parameter subgroup determined by a continuous real-valued homomorphism on
the Pontryagin dual via the exponential identity. -/
theorem eq_of_coe_apply_eq_exp {a₁ a₂ : OneParamSubgroup G}
    {φ : PontryaginDual G →ₜ* Multiplicative ℝ}
    (h₁ : ∀ (χ : PontryaginDual G) (t : ℝ),
      (χ (a₁ t) : ℂ) = Complex.exp (2 * π * I * ((Multiplicative.toAdd (φ χ) : ℝ) : ℂ) * t))
    (h₂ : ∀ (χ : PontryaginDual G) (t : ℝ),
      (χ (a₂ t) : ℂ) = Complex.exp (2 * π * I * ((Multiplicative.toAdd (φ χ) : ℝ) : ℂ) * t)) :
    a₁ = a₂ :=
  eq_of_forall_char_apply_eq fun χ t ↦ Subtype.ext ((h₁ χ t).trans (h₂ χ t).symm)

/-- When `PontryaginDual.bidualHom G` is surjective, it upgrades to a topological group isomorphism
`G ≃ₜ* PontryaginDual (PontryaginDual G)`. -/
def evalMulEquivOfSurjective (hsurj : Function.Surjective (bidualHom G)) :
    G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  ContinuousMulEquiv.mk'
    ((isEmbedding_bidualHom (G := G)).toHomeomorphOfSurjective hsurj)
    (_root_.map_mul (bidualHom G))

@[simp, grind =]
theorem evalMulEquivOfSurjective_apply (hsurj : Function.Surjective (bidualHom G)) (g : G) :
    evalMulEquivOfSurjective hsurj g = bidualHom G g :=
  rfl

/-- Under Pontryagin reflexivity (`Function.Surjective (bidualHom G)`), `dualComposition` is a
continuous `ℝ`-linear equivalence onto
`Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))`. -/
def dualCompositionCLEOfSurjectiveBidualHom (hsurj : Function.Surjective (bidualHom G)) :
    OneParamSubgroup G ≃L[ℝ]
      Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) :=
  let e : G ≃ₜ* PontryaginDual (PontryaginDual G) := evalMulEquivOfSurjective hsurj
  let eInvHom : PontryaginDual (PontryaginDual G) →ₜ* G :=
    ContinuousMonoidHom.toContinuousMonoidHom e.symm
  let flip : (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) →
      (Multiplicative ℝ →ₜ* PontryaginDual (PontryaginDual G)) := fun ψ ↦
    { toFun := fun x ↦
        { toFun := fun χ ↦ ψ χ x
          map_one' := by simp
          map_mul' := fun _ _ ↦ by simp
          continuous_toFun :=
            (continuous_eval_const (F := Multiplicative ℝ →ₜ* Circle) x).comp (map_continuous ψ) }
      map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one (ψ χ)
      map_mul' := fun x y ↦ PontryaginDual.ext fun χ ↦ _root_.map_mul (ψ χ) x y
      continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
        (continuous_eval (F := Multiplicative ℝ →ₜ* Circle)).comp
          (((map_continuous ψ).comp continuous_snd).prodMk continuous_fst) }
  { toLinearMap := dualCompositionLinearMap G
    invFun := fun ψ ↦ ⟨eInvHom.comp (flip (Additive.toMul ψ))⟩
    left_inv := fun a ↦ by
      ext t; apply e.injective; rw [OneParamSubgroup.coe_apply]
      change e (e.symm (flip (dualComposition a) (Multiplicative.ofAdd t))) =
        e (a.toHom (Multiplicative.ofAdd t))
      rw [e.apply_symm_apply]; exact PontryaginDual.ext fun _ ↦ rfl
    right_inv := fun ψ ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun χ ↦
      PontryaginDual.ext fun x ↦ by
        change χ (e.symm (flip (Additive.toMul ψ) x)) = Additive.toMul ψ χ x
        have hev : χ (e.symm (flip (Additive.toMul ψ) x)) =
            e (e.symm (flip (Additive.toMul ψ) x)) χ := rfl
        rw [hev, e.apply_symm_apply]; rfl
    continuous_toFun := (dualCompositionCLM G).continuous
    continuous_invFun := by
      have hflip : Continuous flip := by
        refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
        refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
        change Continuous (fun q : ((PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) ×
            Multiplicative ℝ) × PontryaginDual G ↦ q.1.1 q.2 q.1.2)
        have h1 : Continuous (fun q : ((PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) ×
            Multiplicative ℝ) × PontryaginDual G ↦ q.1.1 q.2) :=
          (continuous_eval (F := PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))).comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
        exact (continuous_eval (F := Multiplicative ℝ →ₜ* Circle)).comp
          (h1.prodMk (continuous_snd.comp continuous_fst))
      rw [OneParamSubgroup.isInducing_toHom.continuous_iff]
      exact eInvHom.continuous_comp_right.comp (hflip.comp continuous_toMul) }

/-- Under Pontryagin reflexivity, `toRealHom` is a continuous `ℝ`-linear equivalence onto
`Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`. -/
def toRealHomCLEOfSurjectiveBidualHom (hsurj : Function.Surjective (bidualHom G)) :
    OneParamSubgroup G ≃L[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  (dualCompositionCLEOfSurjectiveBidualHom hsurj).trans (homRealCLE (PontryaginDual G)).symm

/-- Under Pontryagin reflexivity, `dualComposition` is bijective. -/
theorem dualComposition_bijective_of_surjective_bidualHom
    (hsurj : Function.Surjective (bidualHom G)) :
    Function.Bijective (dualComposition (G := G)) :=
  (Additive.ofMul.bijective.of_comp_iff' _).mp
    (dualCompositionCLEOfSurjectiveBidualHom hsurj).bijective

/-- Under Pontryagin reflexivity, `toRealHom` is bijective. -/
theorem toRealHom_bijective_of_surjective_bidualHom
    (hsurj : Function.Surjective (bidualHom G)) :
    Function.Bijective (toRealHom (G := G)) := by
  have heq : (⇑(toRealHomCLEOfSurjectiveBidualHom hsurj)) =
      (⇑Additive.ofMul) ∘ (toRealHom (G := G)) := funext fun _ ↦ rfl
  exact (Additive.ofMul.bijective.of_comp_iff' _).mp
    (heq ▸ (toRealHomCLEOfSurjectiveBidualHom hsurj).bijective)

end SeparationAndReflexivity

end DualComposition

section SmoothAndDiffOp

section PartialDerivBasic

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- The directional derivative of `f : G → ℂ` along a one-parameter subgroup `a` at `g : G`,
defined as the derivative at `t = 0` of `t ↦ f (g * a t)`. -/
def partialDeriv (a : OneParamSubgroup G) (f : G → ℂ) (g : G) : ℂ :=
  deriv (fun t : ℝ ↦ f (g * a t)) 0

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (a : OneParamSubgroup G) (f : G → ℂ) (g : G) :
    partialDeriv a f g = deriv (fun t : ℝ ↦ f (g * a t)) 0 :=
  rfl

/-- `partialDeriv` commutes with left translation on `G`. -/
theorem partialDeriv_translate_left (a : OneParamSubgroup G) (f : G → ℂ) (h g : G) :
    partialDeriv a (fun x ↦ f (h * x)) g = partialDeriv a f (h * g) := by
  simp only [partialDeriv_def, mul_assoc]

/-- Derivative at `t = 0` of `t ↦ (χ (g * a t) : ℂ)` for a continuous character `χ`. -/
theorem hasDerivAt_char_mul_oneParamSubgroup (a : OneParamSubgroup G) (χ : PontryaginDual G)
    (g : G) :
    HasDerivAt (fun t : ℝ ↦ (χ (g * a t) : ℂ))
      (2 * π * I * ((Multiplicative.toAdd (toRealHom a χ) : ℝ) : ℂ) * (χ g : ℂ)) 0 := by
  set s : ℝ := Multiplicative.toAdd (toRealHom a χ)
  have hfun : (fun t : ℝ ↦ (χ (g * a t) : ℂ)) =
      fun t : ℝ ↦ (χ g : ℂ) * (realFourierChar s (Multiplicative.ofAdd t) : ℂ) := by
    ext t
    rw [_root_.map_mul, Circle.coe_mul, apply_oneParamSubgroup_eq_circleExp,
      realFourierChar_apply, toAdd_ofAdd]
  rw [hfun]
  have hd := (hasDerivAt_realFourierChar_zero s).const_mul (χ g : ℂ)
  have hcoef : (χ g : ℂ) * (2 * (π : ℂ) * (s : ℂ) * I) =
      2 * (π : ℂ) * I * (s : ℂ) * (χ g : ℂ) := by ring
  rwa [hcoef] at hd

@[simp]
theorem partialDeriv_char (a : OneParamSubgroup G) (χ : PontryaginDual G) (g : G) :
    partialDeriv a (fun x ↦ (χ x : ℂ)) g =
      2 * π * I * ((Multiplicative.toAdd (toRealHom a χ) : ℝ) : ℂ) * (χ g : ℂ) :=
  (hasDerivAt_char_mul_oneParamSubgroup a χ g).deriv

theorem partialDeriv_char_one (a : OneParamSubgroup G) (χ : PontryaginDual G) :
    partialDeriv a (fun x ↦ (χ x : ℂ)) 1 =
      2 * π * I * ((Multiplicative.toAdd (toRealHom a χ) : ℝ) : ℂ) := by
  simp [partialDeriv_char]

end PartialDerivBasic

section OneParamSmooth

variable {G : Type*} [CommMonoid G] [TopologicalSpace G]

/-- A function `f : G → ℂ` is smooth along one-parameter subgroups if for every finite tuple
`a : Fin n → OneParamSubgroup G` and basepoint `g : G`, the pullback
`t ↦ f (g * ∏ i, a i (t i))` is `C^∞` on `Fin n → ℝ`. -/
def IsOneParamSmooth (f : G → ℂ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → OneParamSubgroup G) (g : G),
    ContDiff ℝ ∞ (fun t : Fin n → ℝ ↦ f (g * ∏ i, a i (t i)))

/-- Constant functions are smooth along one-parameter subgroups. -/
theorem isOneParamSmooth_const (c : ℂ) : IsOneParamSmooth (fun _ : G ↦ c) :=
  fun _ _ _ ↦ contDiff_const

/-- Smoothness along one-parameter subgroups is closed under addition. -/
theorem IsOneParamSmooth.add {f₁ f₂ : G → ℂ} (h₁ : IsOneParamSmooth f₁)
    (h₂ : IsOneParamSmooth f₂) : IsOneParamSmooth (f₁ + f₂) :=
  fun n a g ↦ (h₁ n a g).add (h₂ n a g)

/-- Smoothness along one-parameter subgroups is closed under negation. -/
theorem IsOneParamSmooth.neg {f : G → ℂ} (hf : IsOneParamSmooth f) : IsOneParamSmooth (-f) :=
  fun n a g ↦ (hf n a g).neg

/-- Smoothness along one-parameter subgroups is closed under complex scalar multiplication. -/
theorem IsOneParamSmooth.smul {f : G → ℂ} (c : ℂ) (hf : IsOneParamSmooth f) :
    IsOneParamSmooth (c • f) :=
  fun n a g ↦ (hf n a g).const_smul c

/-- Smoothness along one-parameter subgroups is closed under pointwise multiplication. -/
theorem IsOneParamSmooth.mul {f₁ f₂ : G → ℂ} (h₁ : IsOneParamSmooth f₁)
    (h₂ : IsOneParamSmooth f₂) : IsOneParamSmooth (f₁ * f₂) :=
  fun n a g ↦ (h₁ n a g).mul (h₂ n a g)

/-- Smoothness along one-parameter subgroups is preserved by left translation. -/
theorem IsOneParamSmooth.translate_left {f : G → ℂ} (hf : IsOneParamSmooth f) (h : G) :
    IsOneParamSmooth (fun x ↦ f (h * x)) := fun n a g ↦ by
  simpa only [mul_assoc] using hf n a (h * g)

/-- Helper: coercion of a finite product in `Circle` to `ℂ` is the product of coercions. -/
private theorem circle_coe_finset_prod {ι : Type*} (s : Finset ι) (u : ι → Circle) :
    ((∏ i ∈ s, u i : Circle) : ℂ) = ∏ i ∈ s, (u i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Circle.coe_mul, ih, Finset.prod_insert ha]

/-- Every continuous character `χ : PontryaginDual G` is smooth along one-parameter subgroups. -/
theorem isOneParamSmooth_char (χ : PontryaginDual G) :
    IsOneParamSmooth (fun x : G ↦ (χ x : ℂ)) := by
  intro n a g
  have hfun : (fun t : Fin n → ℝ ↦ (χ (g * ∏ i, a i (t i)) : ℂ)) =
      fun t : Fin n → ℝ ↦ (χ g : ℂ) *
        ∏ i : Fin n,
          Complex.exp
            (2 * π * I * ((Multiplicative.toAdd (toRealHom (a i) χ) : ℝ) : ℂ) * (t i : ℂ)) := by
    ext t
    rw [_root_.map_mul, map_prod, Circle.coe_mul, circle_coe_finset_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ coe_apply_oneParamSubgroup_eq_exp (a i) χ (t i)
  rw [hfun]
  refine contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)))

/-- Restriction of a one-parameter smooth function to a single one-parameter subgroup is `C^∞`. -/
theorem IsOneParamSmooth.contDiff_one {f : G → ℂ} (hf : IsOneParamSmooth f)
    (a : OneParamSubgroup G) (g : G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ f (g * a t)) := by
  have heq : (fun t : ℝ ↦ f (g * a t)) =
      (fun u : Fin 1 → ℝ ↦ f (g * ∏ i : Fin 1, a (u i))) ∘ (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) :=
    funext fun t ↦ by simp
  rw [heq]
  exact (hf 1 (fun _ ↦ a) g).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)

/-- Restriction of a one-parameter smooth function to two one-parameter subgroups is `C^∞` on
`ℝ × ℝ`. -/
theorem IsOneParamSmooth.contDiff_two {f : G → ℂ} (hf : IsOneParamSmooth f)
    (a b : OneParamSubgroup G) (g : G) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ f (g * a p.1 * b p.2)) := by
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
  have heq : (fun p : ℝ × ℝ ↦ f (g * a p.1 * b p.2)) =
      (fun t : Fin 2 → ℝ ↦ f (g * ∏ i : Fin 2, ![a, b] i (t i))) ∘
        (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    funext fun p ↦ by simp [Fin.prod_univ_two, mul_assoc]
  rw [heq]
  exact (hf 2 ![a, b] g).comp hmap

/-- Smoothness along one-parameter subgroups is closed under `partialDeriv b`. -/
theorem IsOneParamSmooth.partialDeriv_smooth {f : G → ℂ} (hf : IsOneParamSmooth f)
    (b : OneParamSubgroup G) :
    IsOneParamSmooth (partialDeriv b f) := by
  intro n a g
  have hcons : ContDiff ℝ ∞
      (fun p : (Fin n → ℝ) × ℝ ↦ (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      refine Fin.cases (by simpa using contDiff_snd) (fun j ↦ ?_) i
      change ContDiff ℝ ∞ ((fun t : Fin n → ℝ ↦ t j) ∘ Prod.fst)
      exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_fst
  let ba : Fin (n + 1) → OneParamSubgroup G := Fin.cons b a
  let Φ : (Fin n → ℝ) × ℝ → ℂ := fun p ↦ f (g * (∏ i : Fin n, a i (p.1 i)) * b p.2)
  have hΦ : ContDiff ℝ ∞ Φ := by
    have hcomp := (hf (n + 1) ba g).comp hcons
    have heq : Φ = (fun u : Fin (n + 1) → ℝ ↦ f (g * ∏ i : Fin (n + 1), ba i (u i))) ∘
        (fun p : (Fin n → ℝ) × ℝ ↦ Fin.cons p.2 p.1) := by
      ext p
      simp only [Φ, ba, Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      congr 1; rw [mul_assoc, mul_comm (b p.2)]
    rwa [heq]
  exact ContDiff.fderiv_apply (f := fun t s ↦ Φ (t, s)) hΦ contDiff_const contDiff_const (by simp)

/-- `partialDeriv a` is additive on `IsOneParamSmooth` functions. -/
theorem IsOneParamSmooth.partialDeriv_add_fun {f₁ f₂ : G → ℂ} (h₁ : IsOneParamSmooth f₁)
    (h₂ : IsOneParamSmooth f₂) (a : OneParamSubgroup G) (g : G) :
    partialDeriv a (f₁ + f₂) g = partialDeriv a f₁ g + partialDeriv a f₂ g :=
  deriv_add ((h₁.contDiff_one a g).differentiable (by simp) 0)
    ((h₂.contDiff_one a g).differentiable (by simp) 0)

/-- `partialDeriv a` commutes with complex scalar multiplication. -/
theorem partialDeriv_smul_fun (f : G → ℂ) (c : ℂ) (a : OneParamSubgroup G) (g : G) :
    partialDeriv a (c • f) g = c * partialDeriv a f g :=
  deriv_const_mul_field c

/-- Real scaling law for `partialDeriv` along `r • a` on `IsOneParamSmooth` functions. -/
theorem IsOneParamSmooth.partialDeriv_smul {f : G → ℂ} (hf : IsOneParamSmooth f)
    (r : ℝ) (a : OneParamSubgroup G) (g : G) :
    partialDeriv (r • a) f g = (r : ℂ) * partialDeriv a f g := by
  have hd : HasDerivAt (fun t : ℝ ↦ f (g * a t)) (partialDeriv a f g) (r * 0) := by
    rw [mul_zero]; exact ((hf.contDiff_one a g).differentiable (by simp) 0).hasDerivAt
  have hmul : HasDerivAt (fun t : ℝ ↦ r * t) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (g * a (r * t))) (r • partialDeriv a f g) 0 :=
    hd.scomp (0 : ℝ) hmul
  have hfun : (fun t : ℝ ↦ f (g * (r • a) t)) = fun t : ℝ ↦ f (g * a (r * t)) :=
    funext fun t ↦ by simp [OneParamSubgroup.smul_apply]
  rw [partialDeriv_def, hfun, hcomp.deriv, Complex.real_smul]

/-- Commutativity of directional derivatives along any two one-parameter subgroups on
`IsOneParamSmooth` functions, proved via symmetry of the second Fréchet derivative. -/
theorem IsOneParamSmooth.partialDeriv_comm {f : G → ℂ} (hf : IsOneParamSmooth f)
    (a b : OneParamSubgroup G) (g : G) :
    partialDeriv a (partialDeriv b f) g = partialDeriv b (partialDeriv a f) g := by
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ f (g * a p.1 * b p.2)
  have hΨ : ContDiff ℝ ∞ Ψ := hf.contDiff_two a b g
  have hdiffΨ : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hdiffF : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : ∀ s : ℝ, partialDeriv b f (g * a s) = fderiv ℝ Ψ (s, 0) (0, 1) := fun s ↦ by
    have hcurve : HasDerivAt (fun t : ℝ ↦ (s, t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    exact ((hdiffΨ (s, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve).deriv
  have h2 : ∀ t : ℝ, partialDeriv a f (g * b t) = fderiv ℝ Ψ (0, t) (1, 0) := fun t ↦ by
    have hfun : (fun s : ℝ ↦ f (g * b t * a s)) = fun s : ℝ ↦ Ψ (s, t) :=
      funext fun s ↦ by simp only [Ψ, mul_assoc, mul_comm (b t)]
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
    rw [partialDeriv_def, hfun]
    exact ((hdiffΨ (0, t)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve).deriv
  have hlhs : partialDeriv a (partialDeriv b f) g =
      fderiv ℝ (fderiv ℝ Ψ) (0, 0) (1, 0) (0, 1) := by
    rw [partialDeriv_def]; simp_rw [h1]
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hcomp := (hdiffF (0, 0)).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ (s, (0 : ℝ))) (0 : ℝ) hcurve
    exact ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp).deriv
  have hrhs : partialDeriv b (partialDeriv a f) g =
      fderiv ℝ (fderiv ℝ Ψ) (0, 0) (0, 1) (1, 0) := by
    rw [partialDeriv_def]; simp_rw [h2]
    have hcurve : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hcomp := (hdiffF (0, 0)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ ↦ ((0 : ℝ), t)) (0 : ℝ) hcurve
    exact ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp).deriv
  rw [hlhs, hrhs]
  exact hΨ.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

variable (G) in
/-- The `ℂ`-subalgebra of functions `G → ℂ` smooth along all one-parameter subgroups. -/
def SmoothFun : Subalgebra ℂ (G → ℂ) where
  carrier := {f : G → ℂ | IsOneParamSmooth f}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := isOneParamSmooth_const 1
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isOneParamSmooth_const 0
  algebraMap_mem' c := isOneParamSmooth_const c

@[simp, grind =]
theorem mem_smoothFun_iff {f : G → ℂ} : f ∈ SmoothFun G ↔ IsOneParamSmooth f := Iff.rfl

/-- A continuous character `χ : PontryaginDual G` viewed as an element of `SmoothFun G`. -/
def charSmoothFun (χ : PontryaginDual G) : SmoothFun G :=
  ⟨fun x ↦ (χ x : ℂ), isOneParamSmooth_char χ⟩

@[simp, grind =]
theorem charSmoothFun_apply (χ : PontryaginDual G) (g : G) :
    (charSmoothFun χ).1 g = (χ g : ℂ) :=
  rfl

/-- Left translation by `h : G` as a `ℂ`-linear endomorphism of `SmoothFun G`. -/
def translateLeftOp (h : G) : SmoothFun G →ₗ[ℂ] SmoothFun G where
  toFun f := ⟨fun x ↦ f.1 (h * x), f.2.translate_left h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem translateLeftOp_apply (h : G) (f : SmoothFun G) (g : G) :
    (translateLeftOp h f).1 g = f.1 (h * g) :=
  rfl

/-- The directional derivative `∂_a` along a one-parameter subgroup `a` as a `ℂ`-linear
endomorphism of `SmoothFun G`. -/
def partialDerivOp (a : OneParamSubgroup G) : SmoothFun G →ₗ[ℂ] SmoothFun G where
  toFun f := ⟨partialDeriv a f.1, f.2.partialDeriv_smooth a⟩
  map_add' f₁ f₂ := Subtype.ext <| funext fun g ↦
    IsOneParamSmooth.partialDeriv_add_fun f₁.2 f₂.2 a g
  map_smul' c f := Subtype.ext <| funext fun g ↦ partialDeriv_smul_fun f.1 c a g

@[simp, grind =]
theorem partialDerivOp_apply (a : OneParamSubgroup G) (f : SmoothFun G) (g : G) :
    (partialDerivOp a f).1 g = partialDeriv a f.1 g :=
  rfl

/-- `partialDerivOp a` commutes with left translation `translateLeftOp h`. -/
theorem partialDerivOp_comm_translateLeftOp (a : OneParamSubgroup G) (h : G) :
    Commute (partialDerivOp a) (translateLeftOp h) :=
  LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦
    partialDeriv_translate_left a f.1 h g

/-- Any two directional derivative operators `partialDerivOp a` and `partialDerivOp b` commute in
`Module.End ℂ (SmoothFun G)`. -/
theorem partialDerivOp_comm (a b : OneParamSubgroup G) :
    Commute (partialDerivOp a) (partialDerivOp b) :=
  LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦
    IsOneParamSmooth.partialDeriv_comm f.2 a b g

variable (G) in
/-- The commutative `ℂ`-algebra `DiffAlg G` of translation-invariant differential operators on
`SmoothFun G`, generated inside `Module.End ℂ (SmoothFun G)` by `{partialDerivOp a | a}`. -/
def DiffAlg : Subalgebra ℂ (Module.End ℂ (SmoothFun G)) :=
  Algebra.adjoin ℂ (Set.range (partialDerivOp (G := G)))

/-- Commutativity of multiplication in `DiffAlg G`. -/
theorem diffAlg_comm (D₁ D₂ : DiffAlg G) : D₁ * D₂ = D₂ * D₁ := by
  have hcomm : (Set.range (partialDerivOp (G := G))).Pairwise Commute := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact partialDerivOp_comm a b
  exact (Algebra.isMulCommutative_adjoin ℂ hcomm).is_comm.comm D₁ D₂

/-- `DiffAlg G` is a commutative ring. -/
instance instCommRingDiffAlg : CommRing (DiffAlg G) :=
  { (inferInstance : Ring (DiffAlg G)) with mul_comm := diffAlg_comm }

/-- The generator `partialDerivOp a` viewed as an element of `DiffAlg G`. -/
def partialDerivAlg (a : OneParamSubgroup G) : DiffAlg G :=
  ⟨partialDerivOp a, Algebra.subset_adjoin ⟨a, rfl⟩⟩

@[simp, grind =]
theorem coe_partialDerivAlg (a : OneParamSubgroup G) :
    (partialDerivAlg a : Module.End ℂ (SmoothFun G)) = partialDerivOp a :=
  rfl

/-- Every operator `D ∈ DiffAlg G` commutes with left translation on `SmoothFun G`. -/
theorem diffAlg_translate_left (D : DiffAlg G) (h : G) (f : SmoothFun G) (g : G) :
    (D.1 (translateLeftOp h f)).1 g = (D.1 f).1 (h * g) := by
  have hcomm : Commute D.1 (translateLeftOp h) := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ D.2
    · rintro _ ⟨a, rfl⟩; exact partialDerivOp_comm_translateLeftOp a h
    · intro c; exact Algebra.commute_algebraMap_left c (translateLeftOp h)
    · intro _ _ _ _ hx hy; exact hx.add_left hy
    · intro _ _ _ _ hx hy; exact hx.mul_left hy
  exact congrFun (congrArg Subtype.val (LinearMap.congr_fun hcomm f)) g

end OneParamSmooth

section DiffOp1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Additivity of `partialDeriv` in the one-parameter subgroup argument on `IsOneParamSmooth`
functions. -/
theorem IsOneParamSmooth.partialDeriv_add {f : G → ℂ} (hf : IsOneParamSmooth f)
    (a b : OneParamSubgroup G) (g : G) :
    partialDeriv (a + b) f g = partialDeriv a f g + partialDeriv b f g := by
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ f (g * a p.1 * b p.2)
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) (0, 0) :=
    ((hf.contDiff_two a b g).differentiable (by simp) (0, 0)).hasFDerivAt
  have hd_ab : partialDeriv (a + b) f g = fderiv ℝ Ψ (0, 0) (1, 1) := by
    have hfun : (fun t : ℝ ↦ f (g * (a + b) t)) = fun t ↦ Ψ (t, t) :=
      funext fun t ↦ by simp [Ψ, mul_assoc]
    have hcurve : HasDerivAt (fun t : ℝ ↦ (t, t)) (1, 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    rw [partialDeriv_def, hfun]
    exact (hΨ.comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) (0 : ℝ) hcurve).deriv
  have hd_a : partialDeriv a f g = fderiv ℝ Ψ (0, 0) (1, 0) := by
    have hfun : (fun t : ℝ ↦ f (g * a t)) = fun t ↦ Ψ (t, 0) := funext fun t ↦ by simp [Ψ]
    have hcurve : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [partialDeriv_def, hfun]
    exact (hΨ.comp_hasDerivAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) (0 : ℝ) hcurve).deriv
  have hd_b : partialDeriv b f g = fderiv ℝ Ψ (0, 0) (0, 1) := by
    have hfun : (fun t : ℝ ↦ f (g * b t)) = fun t ↦ Ψ (0, t) := funext fun t ↦ by simp [Ψ]
    have hcurve : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    rw [partialDeriv_def, hfun]
    exact (hΨ.comp_hasDerivAt (f := fun t : ℝ ↦ ((0 : ℝ), t)) (0 : ℝ) hcurve).deriv
  rw [hd_ab, hd_a, hd_b, ← map_add]
  congr 1; ext <;> simp

variable (G) in
/-- The `ℝ`-linear map `a ↦ partialDerivOp a` from `OneParamSubgroup G` into
`SmoothFun G →ₗ[ℂ] SmoothFun G`. -/
def partialDerivLinearMap : OneParamSubgroup G →ₗ[ℝ] (SmoothFun G →ₗ[ℂ] SmoothFun G) where
  toFun := partialDerivOp
  map_add' a b := LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦
    IsOneParamSmooth.partialDeriv_add f.2 a b g
  map_smul' r a := LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦ by
    change partialDeriv (r • a) f.1 g = (r : ℂ) * partialDeriv a f.1 g
    exact IsOneParamSmooth.partialDeriv_smul f.2 r a g

@[simp, grind =]
theorem partialDerivLinearMap_apply (a : OneParamSubgroup G) :
    partialDerivLinearMap G a = partialDerivOp a :=
  rfl

variable (G) in
/-- The real vector space `DiffOp1 G` of translation-invariant first-order differential operators
acting on `SmoothFun G`. -/
def DiffOp1 : Submodule ℝ (SmoothFun G →ₗ[ℂ] SmoothFun G) :=
  LinearMap.range (partialDerivLinearMap G)

/-- Every `partialDerivOp a` belongs to `DiffOp1 G`. -/
theorem partialDerivOp_mem_diffOp1 (a : OneParamSubgroup G) : partialDerivOp a ∈ DiffOp1 G :=
  ⟨a, rfl⟩

/-- Canonical embedding of `DiffOp1 G` into the differential operator algebra `DiffAlg G`. -/
def diffOp1ToAlg (D : DiffOp1 G) : DiffAlg G :=
  ⟨D.1, by rcases D.2 with ⟨a, ha⟩; rw [← ha]; exact Algebra.subset_adjoin ⟨a, rfl⟩⟩

@[simp, grind =]
theorem coe_diffOp1ToAlg (D : DiffOp1 G) :
    (diffOp1ToAlg D : Module.End ℂ (SmoothFun G)) = D.1 :=
  rfl

/-- Injectivity of `partialDerivOp` on a Hausdorff locally compact abelian group. -/
theorem partialDerivOp_injective [LocallyCompactSpace G] [T2Space G] :
    Function.Injective (partialDerivOp (G := G)) := by
  intro a₁ a₂ h
  apply toRealHom_injective
  refine ContinuousMonoidHom.ext fun χ ↦ Multiplicative.toAdd.injective ?_
  have hev : partialDeriv a₁ (fun x ↦ (χ x : ℂ)) 1 = partialDeriv a₂ (fun x ↦ (χ x : ℂ)) 1 :=
    congrFun (congrArg Subtype.val (LinearMap.congr_fun h (charSmoothFun χ))) 1
  rw [partialDeriv_char_one, partialDeriv_char_one] at hev
  have hne : (2 * (π : ℂ) * I : ℂ) ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  exact Complex.ofReal_injective (mul_left_cancel₀ hne hev)

/-- Injectivity of `partialDerivLinearMap G` on a Hausdorff locally compact abelian group. -/
theorem partialDerivLinearMap_injective [LocallyCompactSpace G] [T2Space G] :
    Function.Injective (partialDerivLinearMap G) :=
  partialDerivOp_injective

variable (G) in
/-- The canonical `ℝ`-linear isomorphism `OneParamSubgroup G ≃ₗ[ℝ] DiffOp1 G` sending `a` to
`∂_a`, on any Hausdorff locally compact abelian group. -/
def partialDerivEquiv [LocallyCompactSpace G] [T2Space G] :
    OneParamSubgroup G ≃ₗ[ℝ] DiffOp1 G :=
  LinearEquiv.ofInjective (partialDerivLinearMap G) partialDerivLinearMap_injective

@[simp, grind =]
theorem coe_partialDerivEquiv [LocallyCompactSpace G] [T2Space G] (a : OneParamSubgroup G) :
    (partialDerivEquiv G a : SmoothFun G →ₗ[ℂ] SmoothFun G) = partialDerivOp a :=
  rfl

@[simp]
theorem diffOp1ToAlg_partialDerivEquiv [LocallyCompactSpace G] [T2Space G]
    (a : OneParamSubgroup G) :
    diffOp1ToAlg (partialDerivEquiv G a) = partialDerivAlg a :=
  rfl

end DiffOp1

end SmoothAndDiffOp

section SymbolAndSigma

section Symbol

variable {G : Type*} [CommMonoid G] [TopologicalSpace G]

/-- Every invariant differential operator `D ∈ DiffAlg G` acts on every continuous character `χ` as
multiplication by the scalar `(D (charSmoothFun χ)) 1`. -/
theorem diffAlg_apply_charSmoothFun (D : DiffAlg G) (χ : PontryaginDual G) (g : G) :
    (D.1 (charSmoothFun χ)).1 g = (D.1 (charSmoothFun χ)).1 1 * (χ g : ℂ) := by
  have htrans : translateLeftOp g (charSmoothFun χ) = (χ g : ℂ) • charSmoothFun χ :=
    Subtype.ext <| funext fun w ↦ by
      change (χ (g * w) : ℂ) = (χ g : ℂ) * (χ w : ℂ)
      rw [_root_.map_mul, Circle.coe_mul]
  have h1 := diffAlg_translate_left D g (charSmoothFun χ) 1
  rw [mul_one, htrans, map_smul] at h1
  change (χ g : ℂ) * (D.1 (charSmoothFun χ)).1 1 = (D.1 (charSmoothFun χ)).1 g at h1
  rw [← h1, mul_comm]

/-- The symbol `ℂ`-algebra homomorphism `symbol : DiffAlg G →ₐ[ℂ] (PontryaginDual G → ℂ)`
defined by `symbol D χ = (D (charSmoothFun χ)) 1`. -/
def symbol : DiffAlg G →ₐ[ℂ] (PontryaginDual G → ℂ) where
  toFun D χ := (D.1 (charSmoothFun χ)).1 1
  map_one' := funext fun χ ↦ by simp
  map_mul' D₁ D₂ := funext fun χ ↦ by
    set c : ℂ := (D₂.1 (charSmoothFun χ)).1 1
    have hD₂ : D₂.1 (charSmoothFun χ) = c • charSmoothFun χ :=
      Subtype.ext <| funext fun g ↦ diffAlg_apply_charSmoothFun D₂ χ g
    change (D₁.1 (D₂.1 (charSmoothFun χ))).1 1 = (D₁.1 (charSmoothFun χ)).1 1 * c
    rw [hD₂, map_smul]
    exact mul_comm c ((D₁.1 (charSmoothFun χ)).1 1)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := funext fun χ ↦ by change (c • charSmoothFun χ).1 1 = c; simp

@[simp, grind =]
theorem symbol_apply (D : DiffAlg G) (χ : PontryaginDual G) :
    symbol D χ = (D.1 (charSmoothFun χ)).1 1 :=
  rfl

/-- Every `D ∈ DiffAlg G` acts on `charSmoothFun χ` as scalar multiplication by `symbol D χ`. -/
theorem diffAlg_apply_charSmoothFun_eq_smul (D : DiffAlg G) (χ : PontryaginDual G) :
    D.1 (charSmoothFun χ) = symbol D χ • charSmoothFun χ :=
  Subtype.ext <| funext fun g ↦ diffAlg_apply_charSmoothFun D χ g

theorem symbol_partialDerivAlg (a : OneParamSubgroup G) (χ : PontryaginDual G) :
    symbol (partialDerivAlg a) χ =
      2 * π * I * ((Multiplicative.toAdd (toRealHom a χ) : ℝ) : ℂ) :=
  partialDeriv_char_one a χ

/-- For every `D ∈ DiffAlg G`, the symbol function `symbol D : PontryaginDual G → ℂ` is
continuous. -/
theorem continuous_symbol (D : DiffAlg G) : Continuous (symbol D) := by
  rcases D with ⟨T, hT⟩
  change Continuous (fun χ : PontryaginDual G ↦ (T (charSmoothFun χ)).1 1)
  have hmem : T ∈ Algebra.adjoin ℂ (Set.range (partialDerivOp (G := G))) := hT
  clear hT
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    have heq : (fun χ : PontryaginDual G ↦ (partialDerivOp a (charSmoothFun χ)).1 1) =
        fun χ ↦ 2 * π * I * ((Multiplicative.toAdd (toRealHom a χ) : ℝ) : ℂ) :=
      funext fun χ ↦ partialDeriv_char_one a χ
    rw [heq]
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_toAdd.comp (map_continuous (toRealHom a))))
  | algebraMap c =>
    have heq : (fun χ : PontryaginDual G ↦
        ((algebraMap ℂ (Module.End ℂ (SmoothFun G)) c) (charSmoothFun χ)).1 1) =
        fun _ ↦ c := funext fun χ ↦ by change (c • charSmoothFun χ).1 1 = c; simp
    rw [heq]; exact continuous_const
  | add x y _ _ ihx ihy => exact ihx.add ihy
  | mul x y hx hy ihx ihy =>
    have heq : (fun χ : PontryaginDual G ↦ ((x * y) (charSmoothFun χ)).1 1) =
        fun χ ↦ (x (charSmoothFun χ)).1 1 * (y (charSmoothFun χ)).1 1 := funext fun χ ↦
      congrFun (symbol.map_mul ⟨x, hx⟩ ⟨y, hy⟩) χ
    rw [heq]; exact ihx.mul ihy

/-- The symbol `symbol D` of every invariant differential operator `D ∈ DiffAlg G` is invariant
under multiplication by elements of any compact subgroup of `PontryaginDual G`. -/
theorem symbol_mul_eq_of_isCompact_subgroup (D : DiffAlg G) (K : Subgroup (PontryaginDual G))
    (hK : IsCompact (K : Set (PontryaginDual G))) (χ : PontryaginDual G)
    {κ : PontryaginDual G} (hκ : κ ∈ K) :
    symbol D (χ * κ) = symbol D χ := by
  rcases D with ⟨T, hT⟩
  change (T (charSmoothFun (χ * κ))).1 1 = (T (charSmoothFun χ)).1 1
  have hmem : T ∈ Algebra.adjoin ℂ (Set.range (partialDerivOp (G := G))) := hT
  clear hT
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    change partialDeriv a (fun x ↦ ((χ * κ) x : ℂ)) 1 = partialDeriv a (fun x ↦ (χ x : ℂ)) 1
    rw [partialDeriv_char_one, partialDeriv_char_one,
      hom_real_apply_mul_eq_of_isCompact_subgroup (toRealHom a) K hK χ hκ]
  | algebraMap c =>
    change (c • charSmoothFun (χ * κ)).1 1 = (c • charSmoothFun χ).1 1; simp
  | add x y _ _ ihx ihy => exact congrArg₂ (· + ·) ihx ihy
  | mul x y hx hy ihx ihy =>
    have h1 : ((x * y) (charSmoothFun (χ * κ))).1 1 =
        (x (charSmoothFun (χ * κ))).1 1 * (y (charSmoothFun (χ * κ))).1 1 :=
      congrFun (symbol.map_mul ⟨x, hx⟩ ⟨y, hy⟩) (χ * κ)
    have h2 : ((x * y) (charSmoothFun χ)).1 1 =
        (x (charSmoothFun χ)).1 1 * (y (charSmoothFun χ)).1 1 :=
      congrFun (symbol.map_mul ⟨x, hx⟩ ⟨y, hy⟩) χ
    rw [h1, h2, ihx, ihy]

end Symbol

/-- When viewed as a function on `G` via `PontryaginDual.bidualHom G`, the symbol of any
`D₂ ∈ DiffAlg (PontryaginDual G)` is invariant under every compact subgroup of `G`. -/
theorem symbol_bidualHom_mul_eq_of_isCompact_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] (D₂ : DiffAlg (PontryaginDual G))
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (g : G) {k : G} (hk : k ∈ K) :
    symbol D₂ (bidualHom G (g * k)) = symbol D₂ (bidualHom G g) := by
  let K' : Subgroup (PontryaginDual (PontryaginDual G)) := K.map (bidualHom G).toMonoidHom
  have hK' : IsCompact (K' : Set (PontryaginDual (PontryaginDual G))) :=
    hK.image (map_continuous (bidualHom G))
  rw [_root_.map_mul]
  exact symbol_mul_eq_of_isCompact_subgroup D₂ K' hK' (bidualHom G g) ⟨k, hk, rfl⟩

section SigmaMap

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The canonical homomorphism `σ : DiffOp1 G → (PontryaginDual G →ₜ* Multiplicative ℝ)`
assigning to a first-order invariant differential operator `∂_a` the continuous real homomorphism
`toRealHom a`. -/
def sigmaMap (D : DiffOp1 G) : PontryaginDual G →ₜ* Multiplicative ℝ :=
  toRealHom ((partialDerivEquiv G).symm D)

/-- Definitional unfolding of `sigmaMap`. -/
theorem sigmaMap_def (D : DiffOp1 G) : sigmaMap D = toRealHom ((partialDerivEquiv G).symm D) := rfl

/-- `sigmaMap` bundled as an `ℝ`-linear map into
`Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`. -/
def sigmaLinearMap : DiffOp1 G →ₗ[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  (toRealHomLinearMap G).comp (partialDerivEquiv G).symm.toLinearMap

@[simp, grind =] theorem sigmaLinearMap_apply (D : DiffOp1 G) :
    sigmaLinearMap D = Additive.ofMul (sigmaMap D) := rfl

@[simp] theorem sigmaMap_partialDerivEquiv (a : OneParamSubgroup G) :
    sigmaMap (partialDerivEquiv G a) = toRealHom a := by
  rw [sigmaMap_def, LinearEquiv.symm_apply_apply]

/-- Pointwise commutativity of the canonical square relating `OneParamSubgroup G`, `DiffOp1 G`,
`PontryaginDual G →ₜ* Multiplicative ℝ`, and
`PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)`. -/
theorem homRealEquiv_sigmaMap_partialDerivEquiv (a : OneParamSubgroup G) :
    homRealEquiv (PontryaginDual G) (sigmaMap (partialDerivEquiv G a)) = dualComposition a := by
  rw [sigmaMap_partialDerivEquiv, homRealEquiv_toRealHom]

/-- `ℝ`-linear commutativity of the canonical square relating `OneParamSubgroup G`, `DiffOp1 G`,
`Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`, and
`Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))`. -/
theorem diagram_comm_linear :
    (homRealCLE (PontryaginDual G)).toLinearMap.comp
        ((sigmaLinearMap (G := G)).comp (partialDerivEquiv G).toLinearMap) =
      dualCompositionLinearMap G := by
  apply LinearMap.ext; intro a
  change homRealCLE (PontryaginDual G) (sigmaLinearMap (partialDerivEquiv G a)) =
    dualCompositionLinearMap G a
  rw [sigmaLinearMap_apply, homRealCLE_apply, toMul_ofMul, dualCompositionLinearMap_apply,
    homRealEquiv_sigmaMap_partialDerivEquiv]

/-- Exponential characterization of `sigmaMap`: for every `a : OneParamSubgroup G`,
`χ : PontryaginDual G`, and `t : ℝ`,
`(χ (a t) : ℂ) = Complex.exp (2 * π * I * toAdd (sigmaMap (partialDerivEquiv G a) χ) * t)`. -/
theorem coe_apply_eq_exp_sigmaMap (a : OneParamSubgroup G) (χ : PontryaginDual G) (t : ℝ) :
    (χ (a t) : ℂ) =
      Complex.exp
        (2 * π * I *
          ((Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a) χ) : ℝ) : ℂ) * t) := by
  rw [sigmaMap_partialDerivEquiv]; exact coe_apply_oneParamSubgroup_eq_exp a χ t

/-- Uniqueness of the one-parameter subgroup satisfying the `sigmaMap` exponential identity. -/
theorem eq_of_coe_apply_eq_exp_sigmaMap {a₁ a₂ : OneParamSubgroup G}
    (h : ∀ (χ : PontryaginDual G) (t : ℝ),
      (χ (a₁ t) : ℂ) =
        Complex.exp
          (2 * π * I *
            ((Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a₂) χ) : ℝ) : ℂ) * t)) :
    a₁ = a₂ :=
  eq_of_coe_apply_eq_exp h (coe_apply_eq_exp_sigmaMap a₂)

/-- Injectivity of `sigmaMap` on any Hausdorff locally compact abelian group. -/
theorem sigmaMap_injective : Function.Injective (sigmaMap (G := G)) :=
  toRealHom_injective.comp (partialDerivEquiv G).symm.injective

/-- First-order symbol formula: `symbol (partialDerivAlg a) χ` equals
`2 * π * I * toAdd (sigmaMap (partialDerivEquiv G a) χ)`. -/
theorem symbol_partialDerivAlg_eq_two_pi_I_mul_sigmaMap
    (a : OneParamSubgroup G) (χ : PontryaginDual G) :
    symbol (partialDerivAlg a) χ =
      2 * π * I * ((Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a) χ) : ℝ) : ℂ) := by
  rw [symbol_partialDerivAlg, sigmaMap_partialDerivEquiv]

/-- First-order symbol formula for any `D : DiffOp1 G`: `symbol (diffOp1ToAlg D) χ` equals
`2 * π * I * toAdd (sigmaMap D χ)`. -/
theorem symbol_diffOp1ToAlg_eq_two_pi_I_mul_sigmaMap (D : DiffOp1 G) (χ : PontryaginDual G) :
    symbol (diffOp1ToAlg D) χ =
      2 * π * I * ((Multiplicative.toAdd (sigmaMap D χ) : ℝ) : ℂ) := by
  obtain ⟨a, rfl⟩ := (partialDerivEquiv G).surjective D
  rw [diffOp1ToAlg_partialDerivEquiv]
  exact symbol_partialDerivAlg_eq_two_pi_I_mul_sigmaMap a χ

/-- The symbol of any first-order generator `partialDerivAlg a` takes values in `2πi ℝ`. -/
theorem exists_real_symbol_partialDerivAlg (a : OneParamSubgroup G) (χ : PontryaginDual G) :
    ∃ r : ℝ, symbol (partialDerivAlg a) χ = 2 * π * I * (r : ℂ) :=
  ⟨Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a) χ),
    symbol_partialDerivAlg_eq_two_pi_I_mul_sigmaMap a χ⟩

/-- The symbol of any `D : DiffOp1 G` takes values in `2πi ℝ`. -/
theorem exists_real_symbol_diffOp1ToAlg (D : DiffOp1 G) (χ : PontryaginDual G) :
    ∃ r : ℝ, symbol (diffOp1ToAlg D) χ = 2 * π * I * (r : ℂ) :=
  ⟨Multiplicative.toAdd (sigmaMap D χ),
    symbol_diffOp1ToAlg_eq_two_pi_I_mul_sigmaMap D χ⟩

/-- Under Pontryagin reflexivity (`Function.Surjective (bidualHom G)`), `sigmaLinearMap` upgrades to
an `ℝ`-linear isomorphism `DiffOp1 G ≃ₗ[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`. -/
def sigmaLinearEquivOfSurjectiveBidualHom (hsurj : Function.Surjective (bidualHom G)) :
    DiffOp1 G ≃ₗ[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  (partialDerivEquiv G).symm.trans (toRealHomCLEOfSurjectiveBidualHom hsurj).toLinearEquiv

@[simp, grind =] theorem sigmaLinearEquivOfSurjectiveBidualHom_apply
    (hsurj : Function.Surjective (bidualHom G)) (D : DiffOp1 G) :
    sigmaLinearEquivOfSurjectiveBidualHom hsurj D = Additive.ofMul (sigmaMap D) := rfl

/-- Under Pontryagin reflexivity, `sigmaMap` is bijective. -/
theorem sigmaMap_bijective_of_surjective_bidualHom (hsurj : Function.Surjective (bidualHom G)) :
    Function.Bijective (sigmaMap (G := G)) := by
  have heq : (⇑(sigmaLinearEquivOfSurjectiveBidualHom hsurj)) =
      (⇑Additive.ofMul) ∘ (sigmaMap (G := G)) := funext fun _ ↦ rfl
  exact (Additive.ofMul.bijective.of_comp_iff' _).mp
    (heq ▸ (sigmaLinearEquivOfSurjectiveBidualHom hsurj).bijective)

end SigmaMap

end SymbolAndSigma

section Witnesses

/-- The canonical identity one-parameter subgroup `t ↦ Multiplicative.ofAdd t` on
`Multiplicative ℝ`. -/
def realIdOneParam : OneParamSubgroup (Multiplicative ℝ) :=
  ⟨ContinuousMonoidHom.id (Multiplicative ℝ)⟩

@[simp, grind =] theorem realIdOneParam_apply (t : ℝ) : realIdOneParam t = Multiplicative.ofAdd t :=
  rfl

/-- Along `realIdOneParam`, `partialDeriv` agrees with the ordinary real derivative `deriv`. -/
theorem partialDeriv_realIdOneParam (g : ℝ → ℂ) (x : ℝ) :
    partialDeriv realIdOneParam (fun y ↦ g (Multiplicative.toAdd y)) (Multiplicative.ofAdd x) =
      deriv g x := by
  rw [partialDeriv_def]
  have hfun : (fun t : ℝ ↦ g (Multiplicative.toAdd (Multiplicative.ofAdd x * realIdOneParam t))) =
      fun t : ℝ ↦ g (x + t) := funext fun t ↦ by
    rw [realIdOneParam_apply, ← ofAdd_add, toAdd_ofAdd]
  rw [hfun, deriv_comp_const_add, add_zero]

@[simp] theorem toRealHom_realIdOneParam_realFourierChar (s : ℝ) :
    toRealHom realIdOneParam (realFourierChar s) = Multiplicative.ofAdd s := by
  apply Multiplicative.toAdd.injective; apply realFourierChar_injective
  rw [realFourierChar_toRealHom, toAdd_ofAdd]; exact PontryaginDual.ext fun _ ↦ rfl

theorem sigmaMap_realIdOneParam_realFourierChar (s : ℝ) :
    sigmaMap (partialDerivEquiv (Multiplicative ℝ) realIdOneParam) (realFourierChar s) =
      Multiplicative.ofAdd s := by
  rw [sigmaMap_partialDerivEquiv, toRealHom_realIdOneParam_realFourierChar]

theorem symbol_realIdOneParam_realFourierChar (s : ℝ) :
    symbol (partialDerivAlg realIdOneParam) (realFourierChar s) = 2 * π * I * (s : ℂ) := by
  rw [symbol_partialDerivAlg, toRealHom_realIdOneParam_realFourierChar, toAdd_ofAdd]

/-- Nontriviality witness: `symbol (partialDerivAlg realIdOneParam) (realFourierChar 1) ≠ 0`. -/
theorem symbol_realIdOneParam_realFourierChar_one_ne_zero :
    symbol (partialDerivAlg realIdOneParam) (realFourierChar 1) ≠ 0 := by
  rw [symbol_realIdOneParam_realFourierChar, Complex.ofReal_one, mul_one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
    Complex.I_ne_zero

/-- The exponential one-parameter subgroup `t ↦ Circle.exp (2 * π * t)` on `Circle`. -/
def circleExpOneParam : OneParamSubgroup Circle := ⟨realFourierChar 1⟩

@[simp, grind =] theorem circleExpOneParam_apply (t : ℝ) :
    circleExpOneParam t = Circle.exp (2 * π * t) := by
  change realFourierChar 1 (Multiplicative.ofAdd t) = Circle.exp (2 * π * t)
  simp [realFourierChar_apply]

/-- Nontriviality witness on `Circle`: `circleExpOneParam ≠ 0`. -/
theorem circleExpOneParam_ne_zero : circleExpOneParam ≠ 0 := by
  intro h
  have hcoe : (realFourierChar 1 (Multiplicative.ofAdd (1 / 2 : ℝ)) : ℂ) = 1 :=
    congrArg Subtype.val (DFunLike.congr_fun h (1 / 2 : ℝ))
  rw [realFourierChar_one_apply_half] at hcoe; norm_num at hcoe

/-- Rigidity witness on `Circle`: every continuous homomorphism `Circle →ₜ* Multiplicative ℝ` is
trivial. -/
theorem hom_real_circle_eq_one (φ : Circle →ₜ* Multiplicative ℝ) : φ = 1 :=
  hom_real_eq_one_of_compact φ

end Witnesses

end PontryaginDual
