/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.ArchimedeanZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.RelativeOneLine
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.SPlaceRegularization
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.UnramifiedLocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.VerticalStripRegularization

import Mathlib.Analysis.Complex.RemovableSingularity
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.UniformNewman
import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.EulerProductBoundary
import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.EulerProductLog
import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.LocalZetaRational
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Global Adelic Zeta Convergence on the Relative One-Line and Uniform Regularization

For an arbitrary number field `K`, this module assembles the archimedean and nonarchimedean
components of global adelic Tate zeta integrals on pure tensors and on the canonical `ℂ`-vector
space `AdelicSchwartzBruhat K` on `AdeleRing (𝓞 K) K`, proving under standard Lean axioms:

1. **Global convergence and continuity on the relative one-line:**
   For every `φ : AdelicSchwartzBruhat K`, `adelicLinearZetaPartialProd φ χ N s` converges on
   `Re s > 1` to `adelicLinearZetaCleared φ χ s * L(χ, s)`, and converges uniformly on compacts
   along every connected component of `relativeOneLine K A` (`A > 0`), matching the analytic
   continuation of the global Tate zeta function.
2. **Uniform S-place vertical-strip regularization and Mellin residue asymptotics:**
   On the principal component `‖·‖^s`, clearing bad finite places against `(1 - N(v)^{-s})` and
   multiplying `p(s) s (s - 1) ζ_K(s)` yields uniform vertical-strip Schwartz decay across any
   Schwartz-bounded archimedean family, and shifting the Mellin vertical line (`0 < a < 1 < b`)
   gives a uniform `O(x ^ (-a))` remainder around the explicit principal residue.

## Main declarations (`namespace PaperLib.NumberTheory.IdelicZeta`)

* `AdelicSchwartzBruhatPureTensor`, `AdelicSchwartzBruhat`: pure tensors and their `ℂ`-span.
* `adelicZetaPartialProd`, `adelicZetaClearedProduct`, `adelicLinearZetaPartialProd`,
  `adelicLinearZetaCleared`, `adelicLinearZetaLimit`: global adelic zeta functionals.
* `tendsto_adelicZetaPartialProd_of_one_lt_re`,
  `tendsto_adelicLinearZetaPartialProd_of_one_lt_re`,
  `tendsto_adelicLinearZetaPartialProd_normPow_I_of_one_lt_re`,
  `tendstoUniformlyOn_adelicZetaPartialProd_of_not_restrictsTrivially`,
  `tendstoUniformlyOn_adelicLinearZetaPartialProd_of_not_restrictsTrivially`,
  `exists_analyticOnNhd_tendstoUniformlyOn_adelicLinearZetaPartialProd`,
  `tendstoUniformlyOn_adelicZetaPartialProd_normPow_I`,
  `tendstoUniformlyOn_adelicLinearZetaPartialProd_normPow_I_compl_Ioo`,
  `exists_tendsto_adelicLinearZetaPartialProd_of_mem_relativeOneLine`:
  global Euler product and relative one-line convergence.
* `globalAdelicRegularized_principal_eq`, `globalAdelicRegularized_principal_eq_of_subset`,
  `isUniformVerticalStripSchwartzOn_adelicRegularized_principal`,
  `isVerticalStripSchwartzOn_adelicRegularized_principal`,
  `isVerticalStripSchwartzOn_adelicLinearRegularized_principal`,
  `uniform_mellin_residue_asymptotic_decay_adelic_principal`,
  `mellin_residue_asymptotic_decay_adelicLinear_principal`:
  uniform S-place regularization and Mellin residue asymptotics.
-/

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Metric
  NumberField NumberField.InfinitePlace Set Topology _root_.IdelicZeta
open TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField Real SchwartzMap

attribute [local instance 10] Classical.propDecidable

namespace PaperLib.NumberTheory.IdelicZeta

/-! ### Part 1: Global Adelic Schwartz--Bruhat Space and Zeta Functionals -/

section AdelicSchwartzBruhatSpace

/-- A **global adelic Schwartz--Bruhat pure tensor** `f_∞ ⊗ f_f` on `𝔸_K`. -/
public structure AdelicSchwartzBruhatPureTensor (K : Type*) [Field K] [NumberField K] where
  /-- Infinite-place (archimedean) Schwartz pure tensor component. -/
  arch : ArchimedeanSchwartzPureTensor K
  /-- Finite-place (nonarchimedean) Schwartz--Bruhat pure tensor component. -/
  finite : FiniteSchwartzBruhat K

namespace AdelicSchwartzBruhatPureTensor

variable {K : Type*} [Field K] [NumberField K]

@[ext] public theorem ext {f g : AdelicSchwartzBruhatPureTensor K}
    (ha : f.arch = g.arch) (hf : f.finite = g.finite) : f = g := by
  cases f; cases g; congr

variable (K) in
/-- Standard Gaussian--spherical global adelic pure tensor. -/
@[expose] public def gaussianSpherical : AdelicSchwartzBruhatPureTensor K where
  arch := ArchimedeanSchwartzPureTensor.gaussian K
  finite := FiniteSchwartzBruhat.spherical K

/-- Default inhabitant given by `gaussianSpherical K`. -/
public instance instInhabited : Inhabited (AdelicSchwartzBruhatPureTensor K) :=
  ⟨gaussianSpherical K⟩

@[simp] public theorem gaussianSpherical_arch :
    (gaussianSpherical K).arch = ArchimedeanSchwartzPureTensor.gaussian K := rfl

@[simp] public theorem gaussianSpherical_finite :
    (gaussianSpherical K).finite = FiniteSchwartzBruhat.spherical K := rfl

/-- Finite set of bad finite places `S₀ ∪ S_χ` for a global pure tensor `f` and character `χ`. -/
@[expose] public def badPlaces (f : AdelicSchwartzBruhatPureTensor K) (χ : HeckeCharacter K) :
    Finset (HeightOneSpectrum (𝓞 K)) := f.finite.badPlaces χ

@[simp] public theorem badPlaces_normPow (f : AdelicSchwartzBruhatPureTensor K) (s : ℂ) :
    f.badPlaces (HeckeCharacter.normPow K s) = f.finite.support := by
  rw [badPlaces, FiniteSchwartzBruhat.badPlaces_normPow]

@[simp] public theorem badPlaces_one (f : AdelicSchwartzBruhatPureTensor K) :
    f.badPlaces 1 = f.finite.support := by
  rw [badPlaces, FiniteSchwartzBruhat.badPlaces_one]

/-- Evaluation of a pure tensor `f : AdelicSchwartzBruhatPureTensor K` on `AdeleRing (𝓞 K) K`. -/
@[expose] public def toFun (f : AdelicSchwartzBruhatPureTensor K)
    (x : AdeleRing (𝓞 K) K) : ℂ :=
  let xm := InfiniteAdeleRing.ringEquiv_mixedSpace K x.1
  (∏ w : {w : InfinitePlace K // w.IsReal}, f.arch.realComp w (xm.1 w)) *
    (∏ w : {w : InfinitePlace K // w.IsComplex}, f.arch.complexComp w (xm.2 w)) *
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), f.finite.component v (x.2 v))

/-- Coercion from `AdelicSchwartzBruhatPureTensor K` to functions `AdeleRing (𝓞 K) K → ℂ`. -/
public instance instCoeFun :
    CoeFun (AdelicSchwartzBruhatPureTensor K) (fun _ ↦ AdeleRing (𝓞 K) K → ℂ) :=
  ⟨toFun⟩

end AdelicSchwartzBruhatPureTensor

/-- A **global adelic Schwartz--Bruhat function** on `𝔸_K = AdeleRing (𝓞 K) K`, represented as an
element of the `ℂ`-linear span of pure tensors in `AdeleRing (𝓞 K) K → ℂ`. -/
public structure AdelicSchwartzBruhat (K : Type*) [Field K] [NumberField K] where
  /-- Underlying complex-valued function on `AdeleRing (𝓞 K) K`. -/
  toFun : AdeleRing (𝓞 K) K → ℂ
  /-- Membership in the `ℂ`-linear span of pure tensors. -/
  mem_span : toFun ∈ Submodule.span ℂ (Set.range (AdelicSchwartzBruhatPureTensor.toFun (K := K)))

namespace AdelicSchwartzBruhat

variable {K : Type*} [Field K] [NumberField K]

/-- Coercion from `AdelicSchwartzBruhat K` to functions `AdeleRing (𝓞 K) K → ℂ`. -/
public instance instCoeFun :
    CoeFun (AdelicSchwartzBruhat K) (fun _ ↦ AdeleRing (𝓞 K) K → ℂ) :=
  ⟨AdelicSchwartzBruhat.toFun⟩

@[ext]
public theorem ext {φ ψ : AdelicSchwartzBruhat K} (h : ∀ x, φ x = ψ x) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

/-- Zero global adelic Schwartz--Bruhat function. -/
public instance instZero : Zero (AdelicSchwartzBruhat K) := ⟨⟨0, Submodule.zero_mem _⟩⟩
@[simp] public theorem zero_apply (x : AdeleRing (𝓞 K) K) :
    (0 : AdelicSchwartzBruhat K) x = 0 := rfl

/-- Pointwise negation of global adelic Schwartz--Bruhat functions. -/
public instance instNeg : Neg (AdelicSchwartzBruhat K) :=
  ⟨fun φ ↦ ⟨-φ.toFun, Submodule.neg_mem _ φ.mem_span⟩⟩
@[simp] public theorem neg_apply (φ : AdelicSchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (-φ) x = -φ x := rfl

/-- Pointwise addition of global adelic Schwartz--Bruhat functions. -/
public instance instAdd : Add (AdelicSchwartzBruhat K) :=
  ⟨fun φ ψ ↦ ⟨φ.toFun + ψ.toFun, Submodule.add_mem _ φ.mem_span ψ.mem_span⟩⟩
@[simp] public theorem add_apply (φ ψ : AdelicSchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise subtraction of global adelic Schwartz--Bruhat functions. -/
public instance instSub : Sub (AdelicSchwartzBruhat K) :=
  ⟨fun φ ψ ↦ ⟨φ.toFun - ψ.toFun, Submodule.sub_mem _ φ.mem_span ψ.mem_span⟩⟩
@[simp] public theorem sub_apply (φ ψ : AdelicSchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (φ - ψ) x = φ x - ψ x := rfl

/-- Scalar multiplication by `ℂ` on global adelic Schwartz--Bruhat functions. -/
public instance instSMulComplex : SMul ℂ (AdelicSchwartzBruhat K) :=
  ⟨fun c φ ↦ ⟨c • φ.toFun, Submodule.smul_mem _ c φ.mem_span⟩⟩
@[simp] public theorem smul_apply (c : ℂ) (φ : AdelicSchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (c • φ) x = c * φ x := rfl

/-- Additive commutative group structure on `AdelicSchwartzBruhat K`. -/
public instance instAddCommGroup : AddCommGroup (AdelicSchwartzBruhat K) where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext x; simp
  add_comm _ _ := by ext x; simp [add_comm]
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]

@[simp] public theorem sum_apply {ι : Type*} (s : Finset ι) (g : ι → AdelicSchwartzBruhat K)
    (x : AdeleRing (𝓞 K) K) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Complex vector space structure on `AdelicSchwartzBruhat K`. -/
public instance instModuleComplex : Module ℂ (AdelicSchwartzBruhat K) where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp [mul_assoc]
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp [mul_add]
  add_smul _ _ _ := by ext x; simp [add_mul]
  zero_smul _ := by ext x; simp

/-- Embed a single global pure tensor as a global adelic Schwartz--Bruhat function. -/
@[expose] public def ofPure (f : AdelicSchwartzBruhatPureTensor K) : AdelicSchwartzBruhat K where
  toFun := f.toFun; mem_span := Submodule.subset_span ⟨f, rfl⟩

@[simp] public theorem ofPure_apply (f : AdelicSchwartzBruhatPureTensor K)
    (x : AdeleRing (𝓞 K) K) : ofPure f x = f x := rfl

/-- Default inhabitant given by the standard Gaussian--spherical pure tensor. -/
public instance instInhabited : Inhabited (AdelicSchwartzBruhat K) :=
  ⟨ofPure (AdelicSchwartzBruhatPureTensor.gaussianSpherical K)⟩

private lemma sum_list_map_smul (a : ℂ) (l : List (ℂ × AdelicSchwartzBruhatPureTensor K)) :
    ((l.map fun p ↦ (a * p.1, p.2)).map fun p ↦ p.1 • ofPure p.2).sum =
      a • (l.map fun p ↦ p.1 • ofPure p.2).sum := by
  induction l with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.sum_cons, smul_add, mul_smul]; rw [ih]

/-- Every global adelic Schwartz--Bruhat function is a finite `ℂ`-linear combination of pure
tensors `AdelicSchwartzBruhat.ofPure`. -/
public theorem exists_list_smul_ofPure (φ : AdelicSchwartzBruhat K) :
    ∃ l : List (ℂ × AdelicSchwartzBruhatPureTensor K),
      φ = (l.map fun p ↦ p.1 • ofPure p.2).sum := by
  rcases φ with ⟨g, hg⟩
  induction hg using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨f, rfl⟩; exact ⟨[(1, f)], by ext y; simp⟩
  | zero => exact ⟨[], by ext y; simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨l₁, hl₁⟩ := ihx; obtain ⟨l₂, hl₂⟩ := ihy
    refine ⟨l₁ ++ l₂, ?_⟩; ext z
    have h1 := congrArg (fun ψ : AdelicSchwartzBruhat K ↦ ψ z) hl₁
    have h2 := congrArg (fun ψ : AdelicSchwartzBruhat K ↦ ψ z) hl₂
    change x z + y z = ((l₁ ++ l₂).map fun p ↦ p.1 • ofPure p.2).sum z
    rw [List.map_append, List.sum_append, add_apply, ← h1, ← h2]
  | smul a x hx ihx =>
    obtain ⟨l, hl⟩ := ihx; refine ⟨l.map (fun p ↦ (a * p.1, p.2)), ?_⟩
    change a • (⟨x, hx⟩ : AdelicSchwartzBruhat K) = _; rw [hl, sum_list_map_smul]

end AdelicSchwartzBruhat

end AdelicSchwartzBruhatSpace

section GlobalZetaFunctionals

variable {K : Type*} [Field K] [NumberField K]
variable [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
variable [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]

/-- Global norm-ordered partial adelic zeta product
`Z_∞(f_∞, χ · ‖·‖^s) * ∏_{N(v) ≤ N} Z_v(f_v, χ · ‖·‖^s)` for a pure tensor `f`. -/
@[expose] public def adelicZetaPartialProd (f : AdelicSchwartzBruhatPureTensor K)
    (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) : ℂ :=
  archZetaIntegral f.arch (componentParam χ s) * finiteZetaPartialProd f.finite χ N s

/-- Global Euler-cleared adelic zeta factor `Z_∞(f_∞, χ · ‖·‖^s) * ∏_{v ∈ S} Z_v^{cl}(f_v, χ, s)`
for a pure tensor `f` and finite set `S` of finite places. -/
@[expose] public def adelicZetaClearedProduct (f : AdelicSchwartzBruhatPureTensor K)
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  archZetaIntegral f.arch (componentParam χ s) * finiteZetaClearedProduct f.finite χ S s

/-- Enlarging `S` beyond `f.badPlaces χ` does not change `adelicZetaClearedProduct f χ S s`. -/
public theorem adelicZetaClearedProduct_eq_of_subset (f : AdelicSchwartzBruhatPureTensor K)
    (χ : HeckeCharacter K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : f.badPlaces χ ⊆ S) (s : ℂ) :
    adelicZetaClearedProduct f χ S s = adelicZetaClearedProduct f χ (f.badPlaces χ) s := by
  rw [adelicZetaClearedProduct, adelicZetaClearedProduct, AdelicSchwartzBruhatPureTensor.badPlaces,
    finiteZetaClearedProduct_eq_of_subset f.finite χ hS s]

private lemma sum_prod_map_eq_zero_of_forall_prod_eval_eq_zero
    {ι : Type*} (I : Finset ι) (c : ι → ℂ) {J : Type*} (T : Finset J)
    {X : J → Type*} [∀ j, Nonempty (X j)] {V : J → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ j, Module ℂ (V j)]
    (ev : ∀ j, V j →ₗ[ℂ] (X j → ℂ)) (hev : ∀ j, Function.Injective (ev j))
    (L : ∀ j, V j →ₗ[ℂ] ℂ) (g : ι → ∀ j, V j)
    (h : ∀ x : (∀ j, X j), ∑ i ∈ I, c i * ∏ j ∈ T, ev j (g i j) (x j) = 0) :
    ∑ i ∈ I, c i * ∏ j ∈ T, L j (g i j) = 0 := by
  classical
  induction T using Finset.induction generalizing c with
  | empty => simpa using h (fun j ↦ Classical.arbitrary (X j))
  | @insert a T ha ih =>
    have h' : ∀ x : (∀ j, X j),
        ∑ i ∈ I, (c i * L a (g i a)) * ∏ j ∈ T, ev j (g i j) (x j) = 0 := by
      intro x
      let d : ι → ℂ := fun i ↦ c i * ∏ j ∈ T, ev j (g i j) (x j)
      have hev0 : ev a (∑ i ∈ I, d i • g i a) = 0 := by
        ext y
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Eq.trans ?_ (h (Function.update x a y))
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_insert ha, Function.update_self]
        have hT : (∏ j ∈ T, ev j (g i j) (Function.update x a y j)) =
            ∏ j ∈ T, ev j (g i j) (x j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hja : j ≠ a := fun hja ↦ ha (hja ▸ hj)
            rw [Function.update_of_ne hja]
        rw [hT]; dsimp only [d]; ring
      have hL := congrArg (L a) (hev a (hev0.trans (map_zero (ev a)).symm))
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hL
      exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; ring) hL
    exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ by rw [Finset.prod_insert ha]; ring)
      (ih (fun i ↦ c i * L a (g i a)) h')

private lemma complexLocalZeta_add (f g : 𝓢(ℂ, ℂ)) {w : ℂ} (hw : 0 < w.re) (k : ℤ) :
    complexLocalZeta (f + g) w k = complexLocalZeta f w k + complexLocalZeta g w k := by
  have hw2 : 0 < (w / 2).re := by simp [hw]
  have hf := TauCeti.IdelicZeta.integrable_complexLocalZeta (f := f) k hw2
  have hg := TauCeti.IdelicZeta.integrable_complexLocalZeta (f := g) k hw2
  simp only [complexLocalZeta, TauCeti.IdelicZeta.complexLocalZeta_def, add_apply, add_mul]
  rw [integral_add hf hg, mul_add]

private lemma complexLocalZeta_smul (c : ℂ) (f : 𝓢(ℂ, ℂ)) (w : ℂ) (k : ℤ) :
    complexLocalZeta (c • f) w k = c * complexLocalZeta f w k := by
  simp only [complexLocalZeta, TauCeti.IdelicZeta.complexLocalZeta_def,
    _root_.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]; ring

private noncomputable def mkFiniteAdele
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) : FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mk (fun v ↦ if v ∈ S then y v else (1 : v.adicCompletion K))
    (by
      refine Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun v hv ↦ ?_)
      simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hv ⊢
      by_contra hvS
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hvS] at hv
      exact hv (SetLike.mem_coe.mpr (one_mem _)))

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma pureTensor_toFun_at_mkFiniteAdele
    (f : AdelicSchwartzBruhatPureTensor K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : f.finite.support ⊆ S) (xr : {w : InfinitePlace K // w.IsReal} → ℝ)
    (xc : {w : InfinitePlace K // w.IsComplex} → ℂ)
    (xf : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) :
    f.toFun ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (xr, xc), mkFiniteAdele S xf) =
      (∏ w : {w : InfinitePlace K // w.IsReal}, f.arch.realComp w (xr w)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, f.arch.complexComp w (xc w)) *
        (∏ v ∈ S, f.finite.component v (xf v)) := by
  have hxm : InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (xr, xc)) = (xr, xc) :=
    RingEquiv.apply_symm_apply _ _
  have hsupp : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ f.finite.component v (mkFiniteAdele S xf v)) ⊆
      (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv; by_contra hvS
    have hcomp : f.finite.component v = LocalSchwartzBruhat.spherical v :=
      f.finite.eq_spherical_of_notMem v fun hmem ↦ hvS (hS hmem)
    have hval : mkFiniteAdele S xf v = 1 := ite_eq_right_iff.mpr fun hm ↦ absurd hm hvS
    exact hv (by simp [hcomp, hval, LocalSchwartzBruhat.spherical_apply])
  rw [AdelicSchwartzBruhatPureTensor.toFun, hxm, finprod_eq_prod_of_mulSupport_subset _ hsupp]
  congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
  change f.finite.component v (if v ∈ S then xf v else 1) = f.finite.component v (xf v); simp [hv]

private def schwartzEvalLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓢(E, ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun g x := g x; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def localSBValLM (v : HeightOneSpectrum (𝓞 K)) :
    LocalSchwartzBruhat K v →ₗ[ℂ] (v.adicCompletion K → ℂ) where
  toFun g x := g x; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def realLocalZetaLM {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (w : {w : InfinitePlace K // w.IsReal}) : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun g := realLocalZeta g (χ.infinityType.realExponent w + s) (χ.infinityType.realParity w)
  map_add' g₁ g₂ := realLocalZeta_add g₁ g₂ (by simp [hχ, hs]) _
  map_smul' a g := realLocalZeta_smul a g _ _

private def complexLocalZetaLM {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (w : {w : InfinitePlace K // w.IsComplex}) : 𝓢(ℂ, ℂ) →ₗ[ℂ] ℂ where
  toFun g := complexLocalZeta g (χ.infinityType.complexExponent w + 2 * s)
    (χ.infinityType.complexAngularFrequency w)
  map_add' g₁ g₂ := complexLocalZeta_add g₁ g₂ (by simp [hχ, hs]) _
  map_smul' a g := complexLocalZeta_smul a g _ _

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma adelic_list_linear_eq_zero_of_sum_eq_zero
    (l : List (ℂ × AdelicSchwartzBruhatPureTensor K))
    (hsum : (l.map fun p ↦ p.1 • AdelicSchwartzBruhat.ofPure p.2).sum = 0)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ p ∈ l, p.2.finite.support ⊆ S)
    (Lfin : ∀ v : HeightOneSpectrum (𝓞 K), LocalSchwartzBruhat K v →ₗ[ℂ] ℂ)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re) :
    (l.map fun p ↦ p.1 * (archZetaIntegral p.2.arch (componentParam χ s) *
      ∏ v ∈ S, Lfin v (p.2.finite.component v))).sum = 0 := by
  let I := Finset.range l.length
  let c : ℕ → ℂ := fun i ↦ if h : i < l.length then (l.get ⟨i, h⟩).1 else 0
  let f : ℕ → AdelicSchwartzBruhatPureTensor K := fun i ↦
    if h : i < l.length then (l.get ⟨i, h⟩).2 else default
  have hS_i : ∀ i ∈ I, (f i).finite.support ⊆ S := fun i hi ↦ by
    have hi' : i < l.length := Finset.mem_range.mp hi
    simpa [f, hi'] using hS (l.get ⟨i, hi'⟩) (List.get_mem _ _)
  have hsum_i : ∑ i ∈ I, c i • AdelicSchwartzBruhat.ofPure (f i) = 0 := by
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    have h1 : (∑ i : Fin l.length, c i • AdelicSchwartzBruhat.ofPure (f i)) =
        (List.ofFn fun i : Fin l.length ↦
          (l.get i).1 • AdelicSchwartzBruhat.ofPure (l.get i).2).sum := by
      rw [List.sum_ofFn]; exact Finset.sum_congr rfl fun i _ ↦ by simp [c, f, i.isLt]
    rw [h1]; congr 1; exact List.ext_get (by simp) fun i _ _ ↦ by simp
  have hstep1 : ∀ (xr : {w : InfinitePlace K // w.IsReal} → ℝ)
      (xc : {w : InfinitePlace K // w.IsComplex} → ℂ),
      ∑ i ∈ I, (c i * (∏ w, (f i).arch.realComp w (xr w)) *
        (∏ w, (f i).arch.complexComp w (xc w))) *
        (∏ v ∈ S, Lfin v ((f i).finite.component v)) = 0 := by
    intro xr xc
    refine sum_prod_map_eq_zero_of_forall_prod_eval_eq_zero I _ S
      (localSBValLM (K := K)) (fun _ _ _ h ↦ LocalSchwartzBruhat.ext (congrFun h))
      Lfin (fun i v ↦ (f i).finite.component v) fun xf ↦ ?_
    have hpt := congrFun (congrArg AdelicSchwartzBruhat.toFun hsum_i)
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (xr, xc), mkFiniteAdele S xf)
    change (∑ i ∈ I, c i • AdelicSchwartzBruhat.ofPure (f i)) _ = 0 at hpt
    rw [AdelicSchwartzBruhat.sum_apply] at hpt
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hpt
    rw [AdelicSchwartzBruhat.smul_apply, AdelicSchwartzBruhat.ofPure_apply,
      pureTensor_toFun_at_mkFiniteAdele (f i) (hS_i i hi)]
    simp only [localSBValLM, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  have hstep2 : ∀ xc : {w : InfinitePlace K // w.IsComplex} → ℂ,
      ∑ i ∈ I, (c i * (∏ v ∈ S, Lfin v ((f i).finite.component v)) *
        (∏ w, (f i).arch.complexComp w (xc w))) *
        (∏ w, realLocalZetaLM hχ hs w ((f i).arch.realComp w)) = 0 := by
    intro xc
    refine sum_prod_map_eq_zero_of_forall_prod_eval_eq_zero I _ Finset.univ
      (fun _ ↦ schwartzEvalLM ℝ) (fun _ _ _ h ↦ DFunLike.coe_injective h)
      (realLocalZetaLM hχ hs) (fun i w ↦ (f i).arch.realComp w) fun xr ↦ ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (hstep1 xr xc)
    simp only [schwartzEvalLM, LinearMap.coe_mk, AddHom.coe_mk]; ac_rfl
  have hstep3 : ∑ i ∈ I, (c i * (∏ v ∈ S, Lfin v ((f i).finite.component v)) *
      (∏ w, realLocalZetaLM hχ hs w ((f i).arch.realComp w))) *
      (∏ w, complexLocalZetaLM hχ hs w ((f i).arch.complexComp w)) = 0 := by
    refine sum_prod_map_eq_zero_of_forall_prod_eval_eq_zero I _ Finset.univ
      (fun _ ↦ schwartzEvalLM ℂ) (fun _ _ _ h ↦ DFunLike.coe_injective h)
      (complexLocalZetaLM hχ hs) (fun i w ↦ (f i).arch.complexComp w) fun xc ↦ ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (hstep2 xc)
    simp only [schwartzEvalLM, LinearMap.coe_mk, AddHom.coe_mk]; ac_rfl
  refine Eq.trans ?_ hstep3
  rw [← Fin.sum_univ_eq_sum_range]
  have h1 : (l.map fun p ↦ p.1 * (archZetaIntegral p.2.arch (componentParam χ s) *
        ∏ v ∈ S, Lfin v (p.2.finite.component v))) =
      List.ofFn fun i : Fin l.length ↦
        (l.get i).1 * (archZetaIntegral (l.get i).2.arch (componentParam χ s) *
          ∏ v ∈ S, Lfin v ((l.get i).2.finite.component v)) :=
    List.ext_get (by simp) fun i _ _ ↦ by simp
  rw [h1, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [c, f, i.isLt, ↓reduceDIte, archZetaIntegral_componentParam, realLocalZetaLM,
    complexLocalZetaLM, LinearMap.coe_mk, AddHom.coe_mk]
  ac_rfl

private def localZetaIntegralLM (v : HeightOneSpectrum (𝓞 K))
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re) :
    LocalSchwartzBruhat K v →ₗ[ℂ] ℂ where
  toFun g := localZetaIntegral g (componentParam χ s)
  map_add' g₁ g₂ := localZetaIntegral_add
    (integrable_localSchwartzBruhat_mul_finiteComponent g₁ (by simp [hχ, hs]))
    (integrable_localSchwartzBruhat_mul_finiteComponent g₂ (by simp [hχ, hs]))
  map_smul' a g := localZetaIntegral_smul a g (componentParam χ s)

private def localZetaClearedLM (v : HeightOneSpectrum (𝓞 K))
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re) :
    LocalSchwartzBruhat K v →ₗ[ℂ] ℂ :=
  (heckeLocalEulerFactor (componentParam χ s) v)⁻¹ • localZetaIntegralLM v hχ hs

private lemma localZetaClearedLM_apply (v : HeightOneSpectrum (𝓞 K))
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (g : LocalSchwartzBruhat K v) :
    localZetaClearedLM v hχ hs g = localZetaCleared g χ s := by
  change (heckeLocalEulerFactor (componentParam χ s) v)⁻¹ *
      localZetaIntegral g (componentParam χ s) = localZetaCleared g χ s
  rw [mul_comm, localZetaIntegral_componentParam_mul_inv_eulerFactor g hχ hs]

private lemma sum_list_map_neg {α β : Type*} [AddCommGroup α] (f : β → α) (l : List β) :
    (l.map fun x ↦ -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons p rest ih => simp [ih]; abel

private lemma sum_list_map_mul_const {α : Type*} (c : ℂ) (f : α → ℂ) (l : List (ℂ × α)) :
    ((l.map fun p ↦ (c * p.1, p.2)).map fun p ↦ p.1 * f p.2).sum =
      c * (l.map fun p ↦ p.1 * f p.2).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc]; rw [ih]

private structure LinearEvalSpec (χ : HeckeCharacter K) (s : ℂ) where
  val : AdelicSchwartzBruhatPureTensor K → ℂ
  S_of : χ.shift = 0 → 0 < s.re →
    AdelicSchwartzBruhatPureTensor K → Finset (HeightOneSpectrum (𝓞 K))
  hsupp : ∀ hχ hs f, f.finite.support ⊆ S_of hχ hs f
  Lfin : χ.shift = 0 → 0 < s.re →
    ∀ v : HeightOneSpectrum (𝓞 K), LocalSchwartzBruhat K v →ₗ[ℂ] ℂ
  hval : ∀ hχ hs f S, S_of hχ hs f ⊆ S →
    val f = archZetaIntegral f.arch (componentParam χ s) *
      ∏ v ∈ S, Lfin hχ hs v (f.finite.component v)

private noncomputable def adelicLinearEvalAux
    (val : AdelicSchwartzBruhatPureTensor K → ℂ) (φ : AdelicSchwartzBruhat K) : ℂ :=
  (φ.exists_list_smul_ofPure.choose.map fun p ↦ p.1 * val p.2).sum

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma adelicLinearEvalAux_eq_of_rep {χ : HeckeCharacter K} {s : ℂ}
    (sp : LinearEvalSpec (K := K) χ s) (hχ : χ.shift = 0) (hs : 0 < s.re)
    (l : List (ℂ × AdelicSchwartzBruhatPureTensor K)) (φ : AdelicSchwartzBruhat K)
    (hφ : φ = (l.map fun p ↦ p.1 • AdelicSchwartzBruhat.ofPure p.2).sum) :
    adelicLinearEvalAux sp.val φ = (l.map fun p ↦ p.1 * sp.val p.2).sum := by
  let l₀ := φ.exists_list_smul_ofPure.choose
  have hφ₀ : φ = (l₀.map fun p ↦ p.1 • AdelicSchwartzBruhat.ofPure p.2).sum :=
    φ.exists_list_smul_ofPure.choose_spec
  let l' := l₀ ++ l.map fun p ↦ (-p.1, p.2)
  have hsum : (l'.map fun p ↦ p.1 • AdelicSchwartzBruhat.ofPure p.2).sum = 0 := by
    simp only [l', List.map_append, List.sum_append, List.map_map, Function.comp_def, neg_smul,
      ← hφ₀]
    rw [sum_list_map_neg (fun x ↦ x.1 • AdelicSchwartzBruhat.ofPure x.2) l, ← hφ, add_neg_cancel]
  let S : Finset (HeightOneSpectrum (𝓞 K)) := l'.toFinset.biUnion fun p ↦ sp.S_of hχ hs p.2
  have hS_of : ∀ p ∈ l', sp.S_of hχ hs p.2 ⊆ S := fun p hp ↦
    Finset.subset_biUnion_of_mem (fun q : ℂ × AdelicSchwartzBruhatPureTensor K ↦ sp.S_of hχ hs q.2)
      (List.mem_toFinset.mpr hp)
  have hzero := adelic_list_linear_eq_zero_of_sum_eq_zero l' hsum S
    (fun p hp ↦ (sp.hsupp hχ hs p.2).trans (hS_of p hp)) (sp.Lfin hχ hs) hχ hs
  have hzero' : (l'.map fun p ↦ p.1 * sp.val p.2).sum = 0 := by
    rw [← hzero]; congr 1
    exact List.map_congr_left fun p hp ↦ by rw [sp.hval hχ hs p.2 S (hS_of p hp)]
  simp only [l', List.map_append, List.sum_append, List.map_map, Function.comp_def,
    neg_mul] at hzero'
  rw [sum_list_map_neg (fun x ↦ x.1 * sp.val x.2) l, add_neg_eq_zero] at hzero'
  exact hzero'

private noncomputable def adelicLinearEvalIf (χ : HeckeCharacter K) (s : ℂ)
    (val : AdelicSchwartzBruhatPureTensor K → ℂ) (φ : AdelicSchwartzBruhat K) : ℂ :=
  if _h : χ.shift = 0 ∧ 0 < s.re then adelicLinearEvalAux val φ else 0

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma adelicLinearEvalIf_zero {χ : HeckeCharacter K} {s : ℂ}
    (sp : LinearEvalSpec (K := K) χ s) :
    adelicLinearEvalIf χ s sp.val 0 = 0 := by
  by_cases h : χ.shift = 0 ∧ 0 < s.re
  · rw [adelicLinearEvalIf, dite_eq_left h,
      adelicLinearEvalAux_eq_of_rep sp h.1 h.2 [] 0 (by simp)]; simp
  · simp [adelicLinearEvalIf, h]

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma adelicLinearEvalIf_smul {χ : HeckeCharacter K} {s : ℂ}
    (sp : LinearEvalSpec (K := K) χ s) (c : ℂ) (φ : AdelicSchwartzBruhat K) :
    adelicLinearEvalIf χ s sp.val (c • φ) = c * adelicLinearEvalIf χ s sp.val φ := by
  by_cases h : χ.shift = 0 ∧ 0 < s.re
  · obtain ⟨l, hφ⟩ := φ.exists_list_smul_ofPure
    have hcφ : c • φ = ((l.map fun p ↦ (c * p.1, p.2)).map
        fun p ↦ p.1 • AdelicSchwartzBruhat.ofPure p.2).sum := by
      rw [AdelicSchwartzBruhat.sum_list_map_smul, ← hφ]
    simp only [adelicLinearEvalIf, dite_eq_left h]
    rw [adelicLinearEvalAux_eq_of_rep sp h.1 h.2 _ (c • φ) hcφ,
      adelicLinearEvalAux_eq_of_rep sp h.1 h.2 l φ hφ, sum_list_map_mul_const]
  · simp [adelicLinearEvalIf, h]

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma adelicLinearEvalIf_add {χ : HeckeCharacter K} {s : ℂ}
    (sp : LinearEvalSpec (K := K) χ s) (φ ψ : AdelicSchwartzBruhat K) :
    adelicLinearEvalIf χ s sp.val (φ + ψ) =
      adelicLinearEvalIf χ s sp.val φ + adelicLinearEvalIf χ s sp.val ψ := by
  by_cases h : χ.shift = 0 ∧ 0 < s.re
  · obtain ⟨l₁, hφ⟩ := φ.exists_list_smul_ofPure; obtain ⟨l₂, hψ⟩ := ψ.exists_list_smul_ofPure
    have hsum : φ + ψ = ((l₁ ++ l₂).map fun p ↦ p.1 • AdelicSchwartzBruhat.ofPure p.2).sum := by
      rw [List.map_append, List.sum_append, ← hφ, ← hψ]
    simp only [adelicLinearEvalIf, dite_eq_left h]
    rw [adelicLinearEvalAux_eq_of_rep sp h.1 h.2 (l₁ ++ l₂) (φ + ψ) hsum,
      adelicLinearEvalAux_eq_of_rep sp h.1 h.2 l₁ φ hφ,
      adelicLinearEvalAux_eq_of_rep sp h.1 h.2 l₂ ψ hψ, List.map_append, List.sum_append]
  · simp [adelicLinearEvalIf, h]

private def evalOneLM (v : HeightOneSpectrum (𝓞 K)) : LocalSchwartzBruhat K v →ₗ[ℂ] ℂ where
  toFun g := g 1; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def partialProdFinLM {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (N : ℕ) (v : HeightOneSpectrum (𝓞 K)) : LocalSchwartzBruhat K v →ₗ[ℂ] ℂ :=
  if v ∈ TauCeti.primesLE K N then localZetaIntegralLM v hχ hs else evalOneLM v

private lemma partialProd_val_eq
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re) (N : ℕ)
    (f : AdelicSchwartzBruhatPureTensor K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : TauCeti.primesLE K N ∪ f.finite.support ⊆ S) :
    adelicZetaPartialProd f χ N s *
        (∏ v ∈ f.finite.support \ TauCeti.primesLE K N, f.finite.component v 1) =
      archZetaIntegral f.arch (componentParam χ s) *
        ∏ v ∈ S, partialProdFinLM hχ hs N v (f.finite.component v) := by
  have hpr : TauCeti.primesLE K N ⊆ S := Finset.subset_union_left.trans hS
  have hsupp : f.finite.support ⊆ S := Finset.subset_union_right.trans hS
  have hsplit : S = (S \ TauCeti.primesLE K N) ∪ TauCeti.primesLE K N := by
    rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr hpr]
  have h1 : (∏ v ∈ TauCeti.primesLE K N, partialProdFinLM hχ hs N v (f.finite.component v)) =
      ∏ v ∈ TauCeti.primesLE K N,
        localZetaIntegral (f.finite.component v) (componentParam χ s) :=
    Finset.prod_congr rfl fun v hv ↦ by simp [partialProdFinLM, hv, localZetaIntegralLM]
  have h2 : (∏ v ∈ S \ TauCeti.primesLE K N, partialProdFinLM hχ hs N v (f.finite.component v)) =
      ∏ v ∈ f.finite.support \ TauCeti.primesLE K N, f.finite.component v 1 := by
    rw [← Finset.prod_subset (Finset.sdiff_subset_sdiff hsupp Subset.rfl)]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      simp [partialProdFinLM, (Finset.mem_sdiff.mp hv).2, evalOneLM]
    · intro v hv hv'
      have hvp : v ∉ TauCeti.primesLE K N := (Finset.mem_sdiff.mp hv).2
      have hsph : f.finite.component v = LocalSchwartzBruhat.spherical v :=
        f.finite.eq_spherical_of_notMem v fun hm ↦ hv' (Finset.mem_sdiff.mpr ⟨hm, hvp⟩)
      simp only [partialProdFinLM, hvp, ↓reduceIte, evalOneLM, LinearMap.coe_mk, AddHom.coe_mk,
        hsph, LocalSchwartzBruhat.spherical_apply, Set.indicator_of_mem (one_mem _)]
  conv_rhs => rw [hsplit, Finset.prod_union disjoint_sdiff_self_left, h1, h2]
  rw [adelicZetaPartialProd, finiteZetaPartialProd_def]; ring

private lemma cleared_val_eq
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (f : AdelicSchwartzBruhatPureTensor K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : f.badPlaces χ ⊆ S) :
    adelicZetaClearedProduct f χ (f.badPlaces χ) s =
      archZetaIntegral f.arch (componentParam χ s) *
        ∏ v ∈ S, localZetaClearedLM v hχ hs (f.finite.component v) := by
  have hprod : (∏ v ∈ S, localZetaClearedLM v hχ hs (f.finite.component v)) =
      finiteZetaClearedProduct f.finite χ S s := by
    rw [finiteZetaClearedProduct_def]
    exact Finset.prod_congr rfl fun v _ ↦ localZetaClearedLM_apply v hχ hs _
  rw [hprod, ← adelicZetaClearedProduct, adelicZetaClearedProduct_eq_of_subset f χ hS s]

private noncomputable def partialProdSpec (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) :
    LinearEvalSpec (K := K) χ s where
  val f := adelicZetaPartialProd f χ N s *
    ∏ v ∈ f.finite.support \ TauCeti.primesLE K N, f.finite.component v 1
  S_of _ _ f := TauCeti.primesLE K N ∪ f.finite.support
  hsupp _ _ _ := Finset.subset_union_right
  Lfin hχ hs := partialProdFinLM hχ hs N
  hval hχ hs f _ hS := partialProd_val_eq hχ hs N f hS

private noncomputable def clearedSpec (χ : HeckeCharacter K) (s : ℂ) :
    LinearEvalSpec (K := K) χ s where
  val f := adelicZetaClearedProduct f χ (f.badPlaces χ) s
  S_of _ _ f := f.badPlaces χ
  hsupp _ _ f := FiniteSchwartzBruhat.support_subset_badPlaces f.finite χ
  Lfin hχ hs v := localZetaClearedLM v hχ hs
  hval hχ hs f _ hS := cleared_val_eq hχ hs f hS

/-- Global norm-ordered partial adelic zeta product extended `ℂ`-linearly to
`AdelicSchwartzBruhat K`. On `Re s > 0` for unitary `χ`, it agrees with the canonical linear
extension of `adelicZetaPartialProd f χ N s` for `N` above the finite support of `f`. -/
public def adelicLinearZetaPartialProd (φ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) : ℂ :=
  adelicLinearEvalIf χ s (partialProdSpec χ N s).val φ

@[simp] public theorem adelicLinearZetaPartialProd_zero (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) :
    adelicLinearZetaPartialProd (0 : AdelicSchwartzBruhat K) χ N s = 0 :=
  adelicLinearEvalIf_zero (partialProdSpec χ N s)

@[simp] public theorem adelicLinearZetaPartialProd_smul (c : ℂ) (φ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) :
    adelicLinearZetaPartialProd (c • φ) χ N s = c * adelicLinearZetaPartialProd φ χ N s :=
  adelicLinearEvalIf_smul (partialProdSpec χ N s) c φ

@[simp] public theorem adelicLinearZetaPartialProd_add (φ ψ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) :
    adelicLinearZetaPartialProd (φ + ψ) χ N s =
      adelicLinearZetaPartialProd φ χ N s + adelicLinearZetaPartialProd ψ χ N s :=
  adelicLinearEvalIf_add (partialProdSpec χ N s) φ ψ

/-- Evaluation of `adelicLinearZetaPartialProd` on a pure tensor for `N` dominating the support
of `f.finite`, when `χ.shift = 0` and `0 < s.re`. -/
public theorem adelicLinearZetaPartialProd_ofPure_eq_of_subset
    (f : AdelicSchwartzBruhatPureTensor K) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : f.finite.support ⊆ TauCeti.primesLE K N) :
    adelicLinearZetaPartialProd (AdelicSchwartzBruhat.ofPure f) χ N s =
      adelicZetaPartialProd f χ N s := by
  rw [adelicLinearZetaPartialProd, adelicLinearEvalIf, dite_eq_left ⟨hχ, hs⟩,
    adelicLinearEvalAux_eq_of_rep (partialProdSpec χ N s) hχ hs [(1, f)] _ (by simp)]
  simp [partialProdSpec, Finset.sdiff_eq_empty_iff_subset.mpr hN]

/-- Eventually in `N`, `adelicLinearZetaPartialProd (ofPure f) χ N s` agrees with
`adelicZetaPartialProd f χ N s` uniformly in `s` with `0 < s.re`. -/
public theorem eventually_adelicLinearZetaPartialProd_ofPure
    (f : AdelicSchwartzBruhatPureTensor K) {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∀ᶠ N in atTop, ∀ s : ℂ, 0 < s.re →
      adelicLinearZetaPartialProd (AdelicSchwartzBruhat.ofPure f) χ N s =
        adelicZetaPartialProd f χ N s := by
  refine Filter.eventually_atTop.mpr
    ⟨f.finite.support.sup (fun v ↦ Ideal.absNorm v.asIdeal), fun N hN s hs ↦ ?_⟩
  refine adelicLinearZetaPartialProd_ofPure_eq_of_subset f hχ hs fun v hv ↦ ?_
  rw [TauCeti.mem_normLE]
  exact_mod_cast (Finset.le_sup
    (f := fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) hv).trans hN

/-- Global Euler-cleared adelic factor extended `ℂ`-linearly to `AdelicSchwartzBruhat K`. -/
public def adelicLinearZetaCleared (φ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  adelicLinearEvalIf χ s (clearedSpec χ s).val φ

@[simp] public theorem adelicLinearZetaCleared_zero (χ : HeckeCharacter K) (s : ℂ) :
    adelicLinearZetaCleared (0 : AdelicSchwartzBruhat K) χ s = 0 :=
  adelicLinearEvalIf_zero (clearedSpec χ s)

@[simp] public theorem adelicLinearZetaCleared_ofPure (f : AdelicSchwartzBruhatPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re) :
    adelicLinearZetaCleared (AdelicSchwartzBruhat.ofPure f) χ s =
      adelicZetaClearedProduct f χ (f.badPlaces χ) s := by
  rw [adelicLinearZetaCleared, adelicLinearEvalIf, dite_eq_left ⟨hχ, hs⟩,
    adelicLinearEvalAux_eq_of_rep (clearedSpec χ s) hχ hs [(1, f)] _ (by simp)]
  simp [clearedSpec]

@[simp] public theorem adelicLinearZetaCleared_smul (c : ℂ) (φ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (s : ℂ) :
    adelicLinearZetaCleared (c • φ) χ s = c * adelicLinearZetaCleared φ χ s :=
  adelicLinearEvalIf_smul (clearedSpec χ s) c φ

@[simp] public theorem adelicLinearZetaCleared_add (φ ψ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (s : ℂ) :
    adelicLinearZetaCleared (φ + ψ) χ s =
      adelicLinearZetaCleared φ χ s + adelicLinearZetaCleared ψ χ s :=
  adelicLinearEvalIf_add (clearedSpec χ s) φ ψ

/-- Global adelic zeta function `adelicLinearZetaCleared φ χ s * L s` formed by multiplying the
cleared global factor of `φ` against an `L`-function `L` on the component of `χ`. -/
@[expose] public def adelicLinearZetaLimit (φ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  adelicLinearZetaCleared φ χ s * L s

@[simp] public theorem adelicLinearZetaLimit_zero (χ : HeckeCharacter K) (L : ℂ → ℂ) (s : ℂ) :
    adelicLinearZetaLimit (0 : AdelicSchwartzBruhat K) χ L s = 0 := by
  simp [adelicLinearZetaLimit]

@[simp] public theorem adelicLinearZetaLimit_ofPure (f : AdelicSchwartzBruhatPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (L : ℂ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    adelicLinearZetaLimit (AdelicSchwartzBruhat.ofPure f) χ L s =
      adelicZetaClearedProduct f χ (f.badPlaces χ) s * L s := by
  simp [adelicLinearZetaLimit, hχ, hs]

@[simp] public theorem adelicLinearZetaLimit_smul (c : ℂ) (φ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (L : ℂ → ℂ) (s : ℂ) :
    adelicLinearZetaLimit (c • φ) χ L s = c * adelicLinearZetaLimit φ χ L s := by
  simp only [adelicLinearZetaLimit, adelicLinearZetaCleared_smul, mul_assoc]

@[simp] public theorem adelicLinearZetaLimit_add (φ ψ : AdelicSchwartzBruhat K)
    (χ : HeckeCharacter K) (L : ℂ → ℂ) (s : ℂ) :
    adelicLinearZetaLimit (φ + ψ) χ L s =
      adelicLinearZetaLimit φ χ L s + adelicLinearZetaLimit ψ χ L s := by
  simp only [adelicLinearZetaLimit, adelicLinearZetaCleared_add, add_mul]

/-- For a unitary base character `χ` (`χ.shift = 0`), the global cleared pure-tensor factor
`s ↦ adelicZetaClearedProduct f χ S s` is holomorphic on `{s : ℂ | 0 < s.re}`. -/
public theorem differentiableOn_adelicZetaClearedProduct (f : AdelicSchwartzBruhatPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    DifferentiableOn ℂ (adelicZetaClearedProduct f χ S) {s : ℂ | 0 < s.re} :=
  (differentiableOn_archZetaIntegral_componentParam f.arch hχ).mul
    (differentiable_finiteZetaClearedProduct f.finite χ S).differentiableOn

/-- For a unitary base character `χ` (`χ.shift = 0`), the global cleared factor
`s ↦ adelicLinearZetaCleared φ χ s` of any `φ : AdelicSchwartzBruhat K` is holomorphic on
`{s : ℂ | 0 < s.re}`. -/
public theorem differentiableOn_adelicLinearZetaCleared (φ : AdelicSchwartzBruhat K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    DifferentiableOn ℂ (adelicLinearZetaCleared φ χ) {s : ℂ | 0 < s.re} := by
  obtain ⟨l, rfl⟩ := φ.exists_list_smul_ofPure
  induction l with
  | nil => exact (differentiableOn_const (0 : ℂ)).congr fun s _ ↦ by simp
  | cons p rest ih =>
    rw [show adelicLinearZetaCleared (((p :: rest).map fun q ↦
        q.1 • AdelicSchwartzBruhat.ofPure q.2).sum) χ =
      fun s ↦ p.1 * adelicLinearZetaCleared (AdelicSchwartzBruhat.ofPure p.2) χ s +
        adelicLinearZetaCleared ((rest.map fun q ↦
          q.1 • AdelicSchwartzBruhat.ofPure q.2).sum) χ s from funext fun _ ↦ by simp]
    exact (((differentiableOn_adelicZetaClearedProduct p.2 hχ (p.2.badPlaces χ)).const_mul
      p.1).congr fun s hs ↦ by rw [adelicLinearZetaCleared_ofPure p.2 hχ hs]).add ih

/-- For a unitary base character `χ`, `t ↦ adelicLinearZetaCleared φ χ (1 + I * t)` is continuous
on `ℝ`. -/
public theorem continuous_adelicLinearZetaCleared_one_line (φ : AdelicSchwartzBruhat K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    Continuous (fun t : ℝ ↦ adelicLinearZetaCleared φ χ (1 + I * (t : ℂ))) :=
  (differentiableOn_adelicLinearZetaCleared φ hχ).continuousOn.comp_continuous (by fun_prop)
    fun _ ↦ by simp

end GlobalZetaFunctionals

/-! ### Part 2: Convergence on `Re s > 1` and on the Relative One-Line -/

section RelativeOneLineConvergence

variable {K : Type*} [Field K] [NumberField K]
variable [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
variable [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]

private lemma tendstoUniformlyOn_continuous_mul {K₀ : Set ℝ} (hK : IsCompact K₀)
    {g : ℝ → ℂ} (hg : Continuous g) {F : ℕ → ℝ → ℂ} {L : ℝ → ℂ}
    (hF : TendstoUniformlyOn F L atTop K₀) :
    TendstoUniformlyOn (fun N t ↦ g t * F N t) (fun t ↦ g t * L t) atTop K₀ := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF (ε / M) (div_pos hε hM)] with N hN t ht
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  calc ‖g t‖ * dist (L t) (F N t)
      ≤ M * dist (L t) (F N t) :=
        mul_le_mul_of_nonneg_right ((hM₀ t ht).trans (le_max_left _ _)) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hN t ht) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendstoUniformlyOn_const_mul {K₀ : Set ℝ} (c : ℂ) {F : ℕ → ℝ → ℂ} {L : ℝ → ℂ}
    (hF : TendstoUniformlyOn F L atTop K₀) :
    TendstoUniformlyOn (fun N t ↦ c * F N t) (fun t ↦ c * L t) atTop K₀ := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε; let M : ℝ := max ‖c‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hF (ε / M) (div_pos hε hM)] with N hN t ht
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  calc ‖c‖ * dist (L t) (F N t)
      ≤ M * dist (L t) (F N t) := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hN t ht) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendstoUniformlyOn_adelicLinear_of_pure
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (L : ℂ → ℂ) {K₀ : Set ℝ}
    (hpure : ∀ f : AdelicSchwartzBruhatPureTensor K,
      TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicZetaPartialProd f χ N (1 + I * t))
        (fun t : ℝ ↦ adelicZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L (1 + I * t))
        atTop K₀)
    (φ : AdelicSchwartzBruhat K) :
    TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicLinearZetaPartialProd φ χ N (1 + I * t))
      (fun t : ℝ ↦ adelicLinearZetaLimit φ χ L (1 + I * t)) atTop K₀ := by
  obtain ⟨l, hφ⟩ := φ.exists_list_smul_ofPure
  rw [hφ]; clear hφ
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, adelicLinearZetaPartialProd_zero,
      adelicLinearZetaLimit_zero]
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  | cons p rest ih =>
    have hpure_lin : TendstoUniformlyOn
        (fun (N : ℕ) (t : ℝ) ↦
          adelicLinearZetaPartialProd (AdelicSchwartzBruhat.ofPure p.2) χ N (1 + I * t))
        (fun t : ℝ ↦ adelicLinearZetaLimit (AdelicSchwartzBruhat.ofPure p.2) χ L (1 + I * t))
        atTop K₀ := by
      refine ((hpure p.2).congr_right fun t _ ↦ ?_).congr ?_
      · rw [adelicLinearZetaLimit_ofPure p.2 hχ L (by simp)]
      · filter_upwards [eventually_adelicLinearZetaPartialProd_ofPure p.2 hχ] with N hN t _
        exact (hN (1 + I * t) (by simp)).symm
    refine ((tendstoUniformlyOn_const_mul p.1 hpure_lin).add ih).congr_right (fun t _ ↦ ?_) |>.congr
      (Eventually.of_forall fun N t _ ↦ ?_)
    · simp only [Pi.add_apply, List.map_cons, List.sum_cons, adelicLinearZetaLimit_add,
        adelicLinearZetaLimit_smul]
    · simp only [Pi.add_apply, List.map_cons, List.sum_cons, adelicLinearZetaPartialProd_add,
        adelicLinearZetaPartialProd_smul]

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma LSeries_unitaryHeckeWeight_normPow_I_eq_dedekindZetaC
    (x₀ : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (TauCeti.normCoeff K
      (unitaryHeckeWeight (HeckeCharacter.normPow K (I * x₀)) (by simp)).toIdealArithmeticFunction)
      s = dedekindZetaC K (s + I * x₀) := by
  have hwt_aux : ∀ (ψ : HeckeCharacter K) (hψ : ψ.shift = 0),
      ψ = 1 * HeckeCharacter.normPow K (I * x₀) →
      unitaryHeckeWeight ψ hψ = TauCeti.UnitaryIdealWeight.normTwist (I * x₀) (by simp)
        (1 : TauCeti.UnitaryIdealWeight K) := by
    rintro _ _ rfl
    rw [unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K) HeckeCharacter.shift_one x₀,
      unitaryHeckeWeight_one]
  rw [hwt_aux _ (by simp) (one_mul _).symm]
  have hcoeff : TauCeti.normCoeff K (TauCeti.UnitaryIdealWeight.normTwist (I * x₀) (by simp)
        (1 : TauCeti.UnitaryIdealWeight K)).toIdealArithmeticFunction =
      fun n ↦ TauCeti.normCoeff K
        (1 : TauCeti.UnitaryIdealWeight K).toIdealArithmeticFunction n * (n : ℂ) ^ (-(I * x₀)) :=
    funext (TauCeti.UnitaryIdealWeight.normCoeff_normTwist (I * x₀) (by simp) _)
  rw [hcoeff, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
    ← dedekindZetaC_eq_dedekindZeta (by simpa using hs)]

/-- **Global norm-ordered product convergence on `Re s > 1` (pure tensors).** -/
public theorem tendsto_adelicZetaPartialProd_of_one_lt_re (f : AdelicSchwartzBruhatPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ adelicZetaPartialProd f χ N s) atTop
      (𝓝 (adelicZetaClearedProduct f χ (f.badPlaces χ) s *
        LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s)) := by
  have hprod := hasProd_finiteLocalZeta_of_one_lt_re f.finite hχ hs
  rw [HasProd, SummationFilter.unconditional_filter] at hprod
  have hprimes : Tendsto (fun N : ℕ ↦ TauCeti.primesLE K N) atTop atTop :=
    (TauCeti.tendsto_normLE_atTop (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)).comp
      tendsto_natCast_atTop_atTop
  have hfin : Tendsto (fun N : ℕ ↦ finiteZetaPartialProd f.finite χ N s) atTop
      (𝓝 (finiteZetaClearedProduct f.finite χ (f.finite.badPlaces χ) s *
        LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s)) := by
    simpa only [Function.comp_def, finiteZetaPartialProd_def] using hprod.comp hprimes
  simpa only [adelicZetaPartialProd, adelicZetaClearedProduct,
    AdelicSchwartzBruhatPureTensor.badPlaces, mul_assoc] using
    hfin.const_mul (archZetaIntegral f.arch (componentParam χ s))

/-- **Global norm-ordered product convergence on `Re s > 1` (linear combinations).** -/
public theorem tendsto_adelicLinearZetaPartialProd_of_one_lt_re (φ : AdelicSchwartzBruhat K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ adelicLinearZetaPartialProd φ χ N s) atTop
      (𝓝 (adelicLinearZetaLimit φ χ
        (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        s)) := by
  obtain ⟨l, hφ⟩ := φ.exists_list_smul_ofPure
  rw [hφ]; clear hφ
  induction l with
  | nil => simp
  | cons p rest ih =>
    have hs0 : 0 < s.re := lt_trans zero_lt_one hs
    have hpure : Tendsto
        (fun N : ℕ ↦ adelicLinearZetaPartialProd (AdelicSchwartzBruhat.ofPure p.2) χ N s) atTop
        (𝓝 (adelicLinearZetaLimit (AdelicSchwartzBruhat.ofPure p.2) χ
          (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
          s)) := by
      rw [adelicLinearZetaLimit_ofPure p.2 hχ _ hs0]
      refine (tendsto_adelicZetaPartialProd_of_one_lt_re p.2 hχ hs).congr' ?_
      filter_upwards [eventually_adelicLinearZetaPartialProd_ofPure p.2 hχ] with N hN
      exact (hN s hs0).symm
    simpa only [List.map_cons, List.sum_cons, adelicLinearZetaPartialProd_add,
      adelicLinearZetaPartialProd_smul, adelicLinearZetaLimit_add,
      adelicLinearZetaLimit_smul] using (hpure.const_mul p.1).add ih

/-- **Principal-component convergence on `Re s > 1`.** -/
public theorem tendsto_adelicLinearZetaPartialProd_normPow_I_of_one_lt_re
    (φ : AdelicSchwartzBruhat K) (x₀ : ℝ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ adelicLinearZetaPartialProd φ (HeckeCharacter.normPow K (I * x₀)) N s)
      atTop
      (𝓝 (adelicLinearZetaLimit φ (HeckeCharacter.normPow K (I * x₀))
        (fun z ↦ dedekindZetaC K (z + I * x₀)) s)) := by
  have h := tendsto_adelicLinearZetaPartialProd_of_one_lt_re φ
    (χ := HeckeCharacter.normPow K (I * x₀)) (by simp) hs
  rwa [adelicLinearZetaLimit, LSeries_unitaryHeckeWeight_normPow_I_eq_dedekindZetaC x₀ hs] at h

/-- **Uniform-on-compacts boundary convergence on non-principal components (pure tensors).** -/
public theorem tendstoUniformlyOn_adelicZetaPartialProd_of_not_restrictsTrivially
    (f : AdelicSchwartzBruhatPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ)
    {L_f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn L_f
      (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re}) {K₀ : Set ℝ} (hK : IsCompact K₀) :
    TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicZetaPartialProd f χ N (1 + I * t))
      (fun t : ℝ ↦ adelicZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L_f (1 + I * t))
      atTop K₀ := by
  have hmul := tendstoUniformlyOn_continuous_mul hK
    (continuous_archZetaIntegral_componentParam_one_line f.arch hχ)
    (tendstoUniformlyOn_finiteZetaPartialProd_of_not_restrictsTrivially f.finite hχ hnt hf_an hf_eq
      hK)
  refine (hmul.congr_right fun t _ ↦ ?_).congr (Eventually.of_forall fun N t _ ↦ ?_)
  · simp only [adelicZetaClearedProduct, AdelicSchwartzBruhatPureTensor.badPlaces, mul_assoc]
  · simp only [adelicZetaPartialProd]

/-- Continuity on `ℝ` of the pure-tensor boundary limit on any non-principal unitary component. -/
public theorem continuous_adelicZetaLimit_of_not_restrictsTrivially
    (f : AdelicSchwartzBruhatPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ)
    {L_f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn L_f
      (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re}) :
    Continuous (fun t : ℝ ↦
      adelicZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L_f (1 + I * t)) := by
  simpa only [adelicZetaClearedProduct, AdelicSchwartzBruhatPureTensor.badPlaces, mul_assoc] using
    (continuous_archZetaIntegral_componentParam_one_line f.arch hχ).fun_mul
      (continuous_finiteZetaLimit_of_not_restrictsTrivially f.finite hχ hnt hf_an hf_eq)

/-- **Uniform-on-compacts boundary convergence on non-principal components (linear combinations).**
-/
public theorem tendstoUniformlyOn_adelicLinearZetaPartialProd_of_not_restrictsTrivially
    (φ : AdelicSchwartzBruhat K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ)
    {L_f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn L_f
      (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re}) {K₀ : Set ℝ} (hK : IsCompact K₀) :
    TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicLinearZetaPartialProd φ χ N (1 + I * t))
      (fun t : ℝ ↦ adelicLinearZetaLimit φ χ L_f (1 + I * t)) atTop K₀ :=
  tendstoUniformlyOn_adelicLinear_of_pure hχ L_f
    (fun f ↦ tendstoUniformlyOn_adelicZetaPartialProd_of_not_restrictsTrivially f hχ hnt hf_an hf_eq
      hK) φ

/-- Continuity on `ℝ` of the linear-combination boundary limit on non-principal components. -/
public theorem continuous_adelicLinearZetaLimit_of_not_restrictsTrivially
    (φ : AdelicSchwartzBruhat K) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {L_f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re}) :
    Continuous (fun t : ℝ ↦ adelicLinearZetaLimit φ χ L_f (1 + I * t)) :=
  (continuous_adelicLinearZetaCleared_one_line φ hχ).fun_mul
    (hf_an.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by simp)

/-- **Existence form of global convergence on non-principal components.** -/
public theorem exists_analyticOnNhd_tendstoUniformlyOn_adelicLinearZetaPartialProd
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ) :
    ∃ L_f : ℂ → ℂ, AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_f
        (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} ∧
      ∀ φ : AdelicSchwartzBruhat K,
        (∀ s : ℂ, 1 < s.re →
          Tendsto (fun N : ℕ ↦ adelicLinearZetaPartialProd φ χ N s) atTop
            (𝓝 (adelicLinearZetaLimit φ χ L_f s))) ∧
        Continuous (fun t : ℝ ↦ adelicLinearZetaLimit φ χ L_f (1 + I * t)) ∧
        ∀ {K₀ : Set ℝ}, IsCompact K₀ →
          TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicLinearZetaPartialProd φ χ N (1 + I * t))
            (fun t : ℝ ↦ adelicLinearZetaLimit φ χ L_f (1 + I * t)) atTop K₀ := by
  obtain ⟨L_f, hf_an, hf_eq, -⟩ := tendstoUniformlyOn_orderedEulerProduct_unitaryHecke_exists hχ hnt
  refine ⟨L_f, hf_an, hf_eq, fun φ ↦ ⟨fun s hs ↦ ?_,
    continuous_adelicLinearZetaLimit_of_not_restrictsTrivially φ hχ hf_an,
    fun hK ↦ tendstoUniformlyOn_adelicLinearZetaPartialProd_of_not_restrictsTrivially
      φ hχ hnt hf_an hf_eq hK⟩⟩
  have h := tendsto_adelicLinearZetaPartialProd_of_one_lt_re φ hχ hs
  rwa [adelicLinearZetaLimit, ← hf_eq hs, ← adelicLinearZetaLimit] at h

/-- **Uniform-on-compacts boundary convergence on the principal component (pure tensors).** -/
public theorem tendstoUniformlyOn_adelicZetaPartialProd_normPow_I
    (f : AdelicSchwartzBruhatPureTensor K) (x₀ : ℝ) {K₀ : Set ℝ} (hK : IsCompact K₀)
    (hx₀ : -x₀ ∉ K₀) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        adelicZetaPartialProd f (HeckeCharacter.normPow K (I * x₀)) N (1 + I * t))
      (fun t : ℝ ↦ adelicZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.finite.support
        (1 + I * t) * dedekindZetaC K (1 + I * (t + x₀))) atTop K₀ :=
  ((tendstoUniformlyOn_continuous_mul hK
    (continuous_archZetaIntegral_componentParam_one_line f.arch
      (χ := HeckeCharacter.normPow K (I * x₀)) (by simp))
    (tendstoUniformlyOn_finiteZetaPartialProd_normPow_I f.finite x₀ hK hx₀)).congr_right
    fun _ _ ↦ by simp only [adelicZetaClearedProduct, mul_assoc]).congr
    (Eventually.of_forall fun _ _ _ ↦ by simp only [adelicZetaPartialProd])

/-- Uniform-on-compacts principal-component boundary convergence (pure tensors) on any compact
subset of `(Set.Ioo (-A - x₀) (A - x₀))ᶜ` when `0 < A`. -/
public theorem tendstoUniformlyOn_adelicZetaPartialProd_normPow_I_compl_Ioo
    (f : AdelicSchwartzBruhatPureTensor K) (x₀ : ℝ) {A : ℝ} (hA : 0 < A)
    {K₀ : Set ℝ} (hK : IsCompact K₀) (hsub : K₀ ⊆ (Set.Ioo (-A - x₀) (A - x₀))ᶜ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        adelicZetaPartialProd f (HeckeCharacter.normPow K (I * x₀)) N (1 + I * t))
      (fun t : ℝ ↦ adelicZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.finite.support
        (1 + I * t) * dedekindZetaC K (1 + I * (t + x₀))) atTop K₀ :=
  tendstoUniformlyOn_adelicZetaPartialProd_normPow_I f x₀ hK
    fun hmem ↦ hsub hmem ⟨by linarith, by linarith⟩

/-- Continuity of the principal-component pure-tensor boundary limit on `{t : ℝ | t ≠ -x₀}`. -/
public theorem continuousOn_adelicZetaLimit_normPow_I (f : AdelicSchwartzBruhatPureTensor K)
    (x₀ : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ adelicZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.finite.support
        (1 + I * t) * dedekindZetaC K (1 + I * (t + x₀))) {t : ℝ | t ≠ -x₀} := by
  have harch := (continuous_archZetaIntegral_componentParam_one_line f.arch
    (χ := HeckeCharacter.normPow K (I * x₀)) (by simp)).continuousOn (s := {t : ℝ | t ≠ -x₀})
  simpa only [adelicZetaClearedProduct, mul_assoc] using
    harch.fun_mul (continuousOn_finiteZetaLimit_normPow_I f.finite x₀)

/-- Continuity of the principal-component global pure-tensor boundary zeta limit on
`(Set.Ioo (-A - x₀) (A - x₀))ᶜ` for `0 < A`. -/
public theorem continuousOn_adelicZetaLimit_normPow_I_compl_Ioo
    (f : AdelicSchwartzBruhatPureTensor K) (x₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    ContinuousOn
      (fun t : ℝ ↦ adelicZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.finite.support
        (1 + I * t) * dedekindZetaC K (1 + I * (t + x₀))) (Set.Ioo (-A - x₀) (A - x₀))ᶜ :=
  (continuousOn_adelicZetaLimit_normPow_I f x₀).mono fun _ ht hmem ↦
    ht (hmem ▸ ⟨by linarith, by linarith⟩)

/-- **Uniform-on-compacts boundary convergence on the principal component (linear combinations):**
for any `φ : AdelicSchwartzBruhat K`, `x₀ : ℝ`, and compact `K₀ ⊆ ℝ` with `-x₀ ∉ K₀`,
`adelicLinearZetaPartialProd` converges uniformly on `K₀` to the global Dedekind-zeta limit. -/
public theorem tendstoUniformlyOn_adelicLinearZetaPartialProd_normPow_I
    (φ : AdelicSchwartzBruhat K) (x₀ : ℝ) {K₀ : Set ℝ} (hK : IsCompact K₀) (hx₀ : -x₀ ∉ K₀) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        adelicLinearZetaPartialProd φ (HeckeCharacter.normPow K (I * x₀)) N (1 + I * t))
      (fun t : ℝ ↦ adelicLinearZetaLimit φ (HeckeCharacter.normPow K (I * x₀))
        (fun z ↦ dedekindZetaC K (z + I * x₀)) (1 + I * t)) atTop K₀ := by
  refine tendstoUniformlyOn_adelicLinear_of_pure (by simp)
    (fun z ↦ dedekindZetaC K (z + I * x₀)) (fun f ↦ ?_) φ
  refine (tendstoUniformlyOn_adelicZetaPartialProd_normPow_I f x₀ hK hx₀).congr_right fun t _ ↦ ?_
  dsimp only
  rw [AdelicSchwartzBruhatPureTensor.badPlaces_normPow,
    show (1 : ℂ) + I * ((t : ℂ) + (x₀ : ℂ)) = 1 + I * (t : ℂ) + I * (x₀ : ℂ) by ring]

/-- Uniform-on-compacts principal-component boundary convergence (linear combinations) on any
compact subset of `(Set.Ioo (-A - x₀) (A - x₀))ᶜ` when `0 < A`. -/
public theorem tendstoUniformlyOn_adelicLinearZetaPartialProd_normPow_I_compl_Ioo
    (φ : AdelicSchwartzBruhat K) (x₀ : ℝ) {A : ℝ} (hA : 0 < A)
    {K₀ : Set ℝ} (hK : IsCompact K₀) (hsub : K₀ ⊆ (Set.Ioo (-A - x₀) (A - x₀))ᶜ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        adelicLinearZetaPartialProd φ (HeckeCharacter.normPow K (I * x₀)) N (1 + I * t))
      (fun t : ℝ ↦ adelicLinearZetaLimit φ (HeckeCharacter.normPow K (I * x₀))
        (fun z ↦ dedekindZetaC K (z + I * x₀)) (1 + I * t)) atTop K₀ :=
  tendstoUniformlyOn_adelicLinearZetaPartialProd_normPow_I φ x₀ hK
    fun hmem ↦ hsub hmem ⟨by linarith, by linarith⟩

/-- Continuity of the principal-component global linear-combination boundary zeta limit on
`{t : ℝ | t ≠ -x₀}`. -/
public theorem continuousOn_adelicLinearZetaLimit_normPow_I (φ : AdelicSchwartzBruhat K)
    (x₀ : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ adelicLinearZetaLimit φ (HeckeCharacter.normPow K (I * x₀))
        (fun z ↦ dedekindZetaC K (z + I * x₀)) (1 + I * t)) {t : ℝ | t ≠ -x₀} := by
  have hcl := (continuous_adelicLinearZetaCleared_one_line φ
    (χ := HeckeCharacter.normPow K (I * x₀)) (by simp)).continuousOn (s := {t : ℝ | t ≠ -x₀})
  have hζ : ContinuousOn (fun t : ℝ ↦ dedekindZetaC K (1 + I * (t : ℂ) + I * x₀))
      {t : ℝ | t ≠ -x₀} := by
    refine (analyticOnNhd_dedekindZetaC_compl_one (K := K)).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) + I * (t : ℂ) + I * x₀).continuousOn
      fun t ht h1 ↦ ?_
    have him := congrArg Complex.im h1
    simp only [add_im, one_im, mul_im, I_re, I_im, ofReal_re, one_mul, zero_add,
      ofReal_im, mul_zero] at him
    exact ht (by linarith)
  simpa only [adelicLinearZetaLimit] using hcl.fun_mul hζ

/-- Continuity of the principal-component global linear-combination boundary zeta limit on
`(Set.Ioo (-A - x₀) (A - x₀))ᶜ` for `0 < A`. -/
public theorem continuousOn_adelicLinearZetaLimit_normPow_I_compl_Ioo (φ : AdelicSchwartzBruhat K)
    (x₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    ContinuousOn
      (fun t : ℝ ↦ adelicLinearZetaLimit φ (HeckeCharacter.normPow K (I * x₀))
        (fun z ↦ dedekindZetaC K (z + I * x₀)) (1 + I * t)) (Set.Ioo (-A - x₀) (A - x₀))ᶜ :=
  (continuousOn_adelicLinearZetaLimit_normPow_I φ x₀).mono fun _ ht hmem ↦
    ht (hmem ▸ ⟨by linarith, by linarith⟩)

/-- **Component-free convergence on the relative one-line:** for any `A > 0` and
`c ∈ relativeOneLine K A`, there exist `δ > 0` and a component `L`-function `L_f` matching the
Hecke `L`-series of `c.unitaryPart` on `Re s > 1` such that for every `φ : AdelicSchwartzBruhat K`,
`adelicLinearZetaPartialProd` converges on `Re s > 1` and uniformly on `1 + I * [-δ, δ]` to
`adelicLinearZetaLimit`, with continuous boundary limit on `Set.Icc (-δ) δ`. -/
public theorem exists_tendsto_adelicLinearZetaPartialProd_of_mem_relativeOneLine
    {A : ℝ} (hA : 0 < A) {c : HeckeCharacter K} (hc : c ∈ relativeOneLine K A) :
    c = componentParam c.unitaryPart 1 ∧
      ∃ (δ : ℝ) (L_f : ℂ → ℂ), 0 < δ ∧
        Set.EqOn L_f
          (LSeries (TauCeti.normCoeff K
            (unitaryHeckeWeight c.unitaryPart
              (HeckeCharacter.shift_unitaryPart c)).toIdealArithmeticFunction))
          {s : ℂ | 1 < s.re} ∧
        ∀ φ : AdelicSchwartzBruhat K,
          (∀ s : ℂ, 1 < s.re →
            Tendsto (fun N : ℕ ↦ adelicLinearZetaPartialProd φ c.unitaryPart N s) atTop
              (𝓝 (adelicLinearZetaLimit φ c.unitaryPart L_f s))) ∧
          TendstoUniformlyOn
            (fun (N : ℕ) (t : ℝ) ↦ adelicLinearZetaPartialProd φ c.unitaryPart N (1 + I * t))
            (fun t : ℝ ↦ adelicLinearZetaLimit φ c.unitaryPart L_f (1 + I * t))
            atTop (Set.Icc (-δ) δ) ∧
          Tendsto (fun N : ℕ ↦ adelicLinearZetaPartialProd φ c.unitaryPart N 1) atTop
            (𝓝 (adelicLinearZetaLimit φ c.unitaryPart L_f 1)) ∧
          ContinuousOn (fun t : ℝ ↦ adelicLinearZetaLimit φ c.unitaryPart L_f (1 + I * t))
            (Set.Icc (-δ) δ) := by
  have hc_shift : c.shift = 1 := shift_eq_one_of_mem_relativeOneLine hc
  refine ⟨eq_componentParam_unitaryPart_one c hc_shift, ?_⟩
  rcases (mem_relativeOneLine_iff A c).mp hc with ⟨-, hnt⟩ | ⟨x, hx, rfl⟩
  · have hnt_u : ¬ restrictsTriviallyOnNormOne c.unitaryPart := fun htriv ↦
      hnt (by rwa [eq_componentParam_unitaryPart_one c hc_shift,
        restrictsTriviallyOnNormOne_componentParam_iff])
    obtain ⟨L_f, -, hf_eq, hconv⟩ :=
      exists_analyticOnNhd_tendstoUniformlyOn_adelicLinearZetaPartialProd
        (HeckeCharacter.shift_unitaryPart c) hnt_u
    refine ⟨1, L_f, zero_lt_one, hf_eq, fun φ ↦ ?_⟩
    obtain ⟨hgt1, hcont, hunif⟩ := hconv φ
    have hIcc := hunif (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    exact ⟨hgt1, hIcc,
      by simpa using hIcc.tendsto_at (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num),
      hcont.continuousOn⟩
  · have hunit : (HeckeCharacter.normPow K (1 + I * x)).unitaryPart =
        HeckeCharacter.normPow K (I * x) := by
      have hcomp : HeckeCharacter.normPow K (1 + I * x) =
          componentParam (HeckeCharacter.normPow K (I * x)) 1 := by
        rw [componentParam_def, ← HeckeCharacter.normPow_add, add_comm]
      rw [hcomp, unitaryPart_componentParam (by simp)]; simp
    have hnotmem : -x ∉ Set.Icc (-(A / 2)) (A / 2) := fun hmem ↦
      hx ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    refine ⟨A / 2, fun z ↦ dedekindZetaC K (z + I * x), half_pos hA, fun s hs ↦ ?_, fun φ ↦ ?_⟩
    · have haux : ∀ (ψ : HeckeCharacter K) (hψ : ψ.shift = 0),
          ψ = HeckeCharacter.normPow K (I * x) → dedekindZetaC K (s + I * x) =
            LSeries (TauCeti.normCoeff K
              (unitaryHeckeWeight ψ hψ).toIdealArithmeticFunction) s := by
        rintro _ _ rfl; exact (LSeries_unitaryHeckeWeight_normPow_I_eq_dedekindZetaC x hs).symm
      exact haux _ (HeckeCharacter.shift_unitaryPart _) hunit
    · rw [hunit]
      have hIcc := tendstoUniformlyOn_adelicLinearZetaPartialProd_normPow_I φ x isCompact_Icc
        hnotmem
      exact ⟨fun s hs ↦ tendsto_adelicLinearZetaPartialProd_normPow_I_of_one_lt_re φ x hs, hIcc,
        by simpa using hIcc.tendsto_at (show (0 : ℝ) ∈ Set.Icc (-(A / 2)) (A / 2) by
          constructor <;> linarith),
        (continuousOn_adelicLinearZetaLimit_normPow_I φ x).mono fun t ht htx ↦
          hnotmem (htx ▸ ht)⟩

end RelativeOneLineConvergence

/-! ### Part 3: Global S-Place Regularization and Uniform Mellin Residue Asymptotics -/

section GlobalRegularizationAndMellinAsymptotics

variable {K : Type*} [Field K] [NumberField K]
variable [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
variable [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]

/-- **Global adelic S-place clearing and pole-cancellation identity on the principal component**
on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
public theorem globalAdelicRegularized_principal_eq (f : AdelicSchwartzBruhatPureTensor K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ)
    {s : ℂ} (hs_re : 0 < s.re) (hs_ne : s ≠ 1) :
    archZetaIntegral f.arch (HeckeCharacter.normPow K s) *
        (∏ v ∈ S, localZetaIntegral (f.finite.component v) (HeckeCharacter.normPow K s)) *
        (∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) * p.eval s * s *
        ((s - 1) * dedekindZetaC K s) =
      adelicZetaClearedProduct f 1 S s * p.eval s * s * dedekindZetaRegularized K s := by
  rw [adelicZetaClearedProduct, show componentParam (1 : HeckeCharacter K) s =
    HeckeCharacter.normPow K s by simp [componentParam_def]]
  exact globalRegularized_principal_eq f.finite S p
    (fun z ↦ archZetaIntegral f.arch (HeckeCharacter.normPow K z)) hs_re hs_ne

/-- **Subset form of the global adelic S-place regularization identity** when
`f.finite.support ⊆ S` and `0 < s.re ∧ s ≠ 1`. -/
public theorem globalAdelicRegularized_principal_eq_of_subset
    (f : AdelicSchwartzBruhatPureTensor K)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : f.finite.support ⊆ S) (p : Polynomial ℂ)
    {s : ℂ} (hs_re : 0 < s.re) (hs_ne : s ≠ 1) :
    archZetaIntegral f.arch (HeckeCharacter.normPow K s) *
        (∏ v ∈ S, localZetaIntegral (f.finite.component v) (HeckeCharacter.normPow K s)) *
        (∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) * p.eval s * s *
        ((s - 1) * dedekindZetaC K s) =
      adelicZetaClearedProduct f 1 f.finite.support s * p.eval s * s *
        dedekindZetaRegularized K s := by
  rw [globalAdelicRegularized_principal_eq f S p hs_re hs_ne,
    adelicZetaClearedProduct_eq_of_subset f 1 (by simpa using hS) s,
    AdelicSchwartzBruhatPureTensor.badPlaces_one]

/-- **Uniform global vertical-strip Schwartz regularization on the principal component** across
every Schwartz-bounded archimedean family `F` on `B` and closed strip `0 < a ≤ Re s ≤ b`. -/
public theorem isUniformVerticalStripSchwartzOn_adelicRegularized_principal {ι : Type*}
    {F : ι → ArchimedeanSchwartzPureTensor K} {B : Set ι} (hB : IsArchimedeanSchwartzBounded F B)
    (f_f : FiniteSchwartzBruhat K) (S : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ)
    {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn
      (fun i s ↦ archZetaIntegral (F i) (HeckeCharacter.normPow K s) *
        finiteZetaClearedProduct f_f 1 S s * p.eval s * s * dedekindZetaRegularized K s) B a b := by
  have harch : IsUniformVerticalStripSchwartzOn
      (fun i s ↦ archZetaIntegral (F i) (HeckeCharacter.normPow K s)) B a b := by
    simpa only [componentParam_def, one_mul] using
      isUniformVerticalStripSchwartzOn_archZetaIntegral_componentParam hB
        HeckeCharacter.shift_one (a := a) (b := b) ha
  exact isUniformVerticalStripSchwartzOn_globalRegularized_principal f_f S p harch

/-- **Vertical-strip Schwartz regularization for a single global pure tensor** on every closed
strip `0 < a ≤ Re s ≤ b`. -/
public theorem isVerticalStripSchwartzOn_adelicRegularized_principal
    (f : AdelicSchwartzBruhatPureTensor K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p : Polynomial ℂ) {a b : ℝ} (ha : 0 < a) :
    IsVerticalStripSchwartzOn
      (fun s ↦ adelicZetaClearedProduct f 1 S s * p.eval s * s * dedekindZetaRegularized K s)
      a b := by
  have h := (isUniformVerticalStripSchwartzOn_adelicRegularized_principal
    (isArchimedeanSchwartzBounded_const f.arch (Set.univ : Set Unit)) f.finite S p
    (b := b) ha).apply (Set.mem_univ ())
  simpa only [adelicZetaClearedProduct, componentParam_def, one_mul] using h

private lemma isVerticalStripSchwartzOn_add {f g : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripSchwartzOn f a b) (hg : IsVerticalStripSchwartzOn g a b) :
    IsVerticalStripSchwartzOn (fun s ↦ f s + g s) a b :=
  ((IsUniformVerticalStripSchwartzOn.add (F := fun _ : Unit ↦ f) (G := fun _ : Unit ↦ g)
    (B := Set.univ) (fun m ↦ let ⟨C, hC, h⟩ := hf m; ⟨C, hC, fun _ _ ↦ h⟩)
    (fun m ↦ let ⟨C, hC, h⟩ := hg m; ⟨C, hC, fun _ _ ↦ h⟩))).apply (Set.mem_univ ())

private lemma isVerticalStripSchwartzOn_const_mul (c : ℂ) {f : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripSchwartzOn f a b) :
    IsVerticalStripSchwartzOn (fun s ↦ c * f s) a b :=
  (IsUniformVerticalStripSchwartzOn.const_mul (F := fun _ : Unit ↦ f) (B := Set.univ) c
    (fun m ↦ let ⟨C, hC, h⟩ := hf m; ⟨C, hC, fun _ _ ↦ h⟩)).apply (Set.mem_univ ())

/-- For any `φ : AdelicSchwartzBruhat K` and unitary `χ`, the global cleared factor
`adelicLinearZetaCleared φ χ` has rapid vertical decay on every closed vertical strip
`0 < a ≤ Re s ≤ b`. -/
public theorem isVerticalStripSchwartzOn_adelicLinearZetaCleared (φ : AdelicSchwartzBruhat K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {a b : ℝ} (ha : 0 < a) :
    IsVerticalStripSchwartzOn (adelicLinearZetaCleared φ χ) a b := by
  obtain ⟨l, rfl⟩ := φ.exists_list_smul_ofPure
  induction l with
  | nil => convert isVerticalStripSchwartzOn_zero a b using 1; ext _; simp
  | cons p rest ih =>
    have hpure0 := (isVerticalStripSchwartzOn_archZetaIntegral_componentParam p.2.arch hχ (b := b)
      ha).mul_polyGrowth (isVerticalStripPolyGrowthOn_finiteZetaClearedProduct p.2.finite χ
        (p.2.badPlaces χ) a b)
    have hpure : IsVerticalStripSchwartzOn
        (adelicLinearZetaCleared (AdelicSchwartzBruhat.ofPure p.2) χ) a b := fun m ↦
      let ⟨C, hC, hbd⟩ := hpure0 m
      ⟨C, hC, fun s hsa hsb ↦ by
        rw [adelicLinearZetaCleared_ofPure p.2 hχ (lt_of_lt_of_le ha hsa)]
        exact hbd s hsa hsb⟩
    convert isVerticalStripSchwartzOn_add (isVerticalStripSchwartzOn_const_mul p.1 hpure) ih using 1
    ext _; simp

/-- **Vertical-strip Schwartz regularization for a general global Schwartz--Bruhat function** on
every closed strip `0 < a ≤ Re s ≤ b`. -/
public theorem isVerticalStripSchwartzOn_adelicLinearRegularized_principal
    (φ : AdelicSchwartzBruhat K) (p : Polynomial ℂ) {a b : ℝ} (ha : 0 < a) :
    IsVerticalStripSchwartzOn
      (fun s ↦ adelicLinearZetaCleared φ 1 s * p.eval s * s * dedekindZetaRegularized K s) a b :=
  ((((isVerticalStripSchwartzOn_adelicLinearZetaCleared φ HeckeCharacter.shift_one (b := b)
    ha).mul_polyGrowth (isVerticalStripPolyGrowthOn_polynomial_eval p a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_id a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_dedekindZetaRegularized K a b))

private lemma norm_le_mul_inv_one_add_sq_of_sq_bound {f : ℂ → ℂ} {a b σ C : ℝ}
    (hbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → (1 + |s.im|) ^ 2 * ‖f s‖ ≤ C)
    (hσ : σ ∈ Set.Icc a b) (t : ℝ) :
    ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  have hst := hbd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ.1) (by simpa using hσ.2)
  rw [show ((σ : ℂ) + (t : ℂ) * Complex.I).im = t by simp] at hst
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2), mul_comm]
  exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans hst

omit [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ] in
private lemma uniform_mellin_residue_asymptotic_decay_of_holo_schwartz {ι : Type*}
    {H : ι → ℂ → ℂ} {B : Set ι} {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (h1b : 1 < b)
    (hH_sch : IsUniformVerticalStripSchwartzOn H B a b)
    (hH_diff : ∀ i ∈ B, DifferentiableOn ℂ (H i) {z : ℂ | 0 < z.re}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ B, ∀ x : ℝ, 0 < x →
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ, (H i ((b : ℂ) + (t : ℂ) * Complex.I) *
            dedekindZetaC K ((b : ℂ) + (t : ℂ) * Complex.I)) *
            (x : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))) -
        (H i 1 * (NumberField.dedekindZeta_residue K : ℂ)) * (x : ℂ) ^ (-(1 : ℂ))‖ ≤
        C * x ^ (-a) := by
  let Z : ι → ℂ → ℂ := fun i s ↦ H i s * dedekindZetaC K s
  let N : ι → ℂ → ℂ := fun i s ↦ H i s * dedekindZetaRegularized K s
  let R₁ : ι → ℂ := fun i ↦ H i 1 * (NumberField.dedekindZeta_residue K : ℂ)
  have hN_sch := hH_sch.mul_polyGrowth (isVerticalStripPolyGrowthOn_dedekindZetaRegularized K a b)
  have hZeq (i : ι) (s : ℂ) (hs1 : s ≠ 1) : Z i s = N i s / (s - 1) := by
    simp only [Z, N, dedekindZetaRegularized_of_ne_one K hs1]; field_simp [sub_ne_zero.mpr hs1]
  have hδ : 0 < 1 - a := sub_pos.mpr ha1
  obtain ⟨C, hC, hbound⟩ := uniform_mellin_residue_asymptotic_decay
    (Z := Z) (B := B) (a := a) (b := b) (P := {(1 : ℂ)}) (R := fun i _ ↦ R₁ i)
    (lt_trans ha1 h1b)
    (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; exact ⟨by simpa using ha1, by simpa using h1b⟩)
    (fun m ↦ by
      obtain ⟨C₀, hC₀, hbd⟩ := hN_sch m
      refine ⟨C₀ / (1 - a), div_nonneg hC₀ hδ.le, fun i hi s hsa hsb ↦ ?_⟩
      have hsre : s.re = a := le_antisymm hsb hsa
      have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hsre; linarith
      have hnorm1 : 1 - a ≤ ‖s - 1‖ := by
        have h := Complex.abs_re_le_norm (s - 1)
        simp only [sub_re, one_re, hsre] at h; rw [abs_of_neg (by linarith)] at h; linarith
      rw [hZeq i s hs1, norm_div, ← mul_div_assoc]
      exact div_le_div₀ hC₀ (hbd i hi s hsa (hsb.trans (lt_trans ha1 h1b).le)) hδ hnorm1)
    (fun i hi ↦ by
      obtain ⟨C₀, hC₀, hbd⟩ := hN_sch 2
      refine ⟨C₀ + 1, 1, by positivity, le_rfl,
        fun p hp ↦ by simp [Finset.mem_singleton.mp hp], fun σ t hσ ht ↦ ?_⟩
      set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hnorm1 : 1 ≤ ‖s - 1‖ := ht.trans (by simpa [s] using Complex.abs_im_le_norm (s - 1))
      have hs1 : s ≠ 1 := fun h ↦ by
        have him : t = 0 := by simpa [s] using congrArg Complex.im h
        rw [him, abs_zero] at ht; linarith
      rw [hZeq i s hs1, norm_div]
      exact (div_le_self (norm_nonneg _) hnorm1).trans <|
        ((norm_le_mul_inv_one_add_sq_of_sq_bound (hbd i hi) hσ t).trans_eq
          (div_eq_mul_inv _ _).symm).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (fun i hi ↦ by
      refine ⟨fun s ↦ dslope (N i) 1 s + R₁ i * (s - ((a - 1 : ℝ) : ℂ))⁻¹, ?_,
        fun s _ _ hs1 ↦ ?_⟩
      · have hd1 := ((Complex.differentiableOn_dslope (c := (1 : ℂ))
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr
          ((hH_diff i hi).mul (differentiable_dedekindZetaRegularized K).differentiableOn)).mono
          (fun z (hz : z ∈ Complex.re ⁻¹' Icc a b) ↦ show 0 < z.re by linarith [hz.1])
        have hd2 : DifferentiableOn ℂ (fun s : ℂ ↦ R₁ i * (s - ((a - 1 : ℝ) : ℂ))⁻¹)
            (Complex.re ⁻¹' Icc a b) :=
          ((differentiableOn_id.sub_const _).inv fun z hz h0 ↦ by
            have hre := congrArg Complex.re h0; simp at hre; linarith [hz.1]).const_mul (R₁ i)
        exact hd1.add hd2
      · have hsne : s ≠ 1 := by simpa using hs1
        simp only [Finset.sum_singleton, dslope_of_ne _ hsne, slope_def_field,
          show N i 1 = R₁ i by simp [N, R₁], N, Z, dedekindZetaRegularized_of_ne_one K hsne]
        field_simp [sub_ne_zero.mpr hsne]; ring)
  exact ⟨C, hC, fun i hi x hx ↦ by simpa only [Finset.sum_singleton] using hbound i hi x hx⟩

/-- **Uniform Mellin residue asymptotic remainder bound for Schwartz-bounded adelic families**
across `0 < a < 1 < b` and `x > 0`. -/
public theorem uniform_mellin_residue_asymptotic_decay_adelic_principal {ι : Type*}
    {F : ι → ArchimedeanSchwartzPureTensor K} {B : Set ι} (hB : IsArchimedeanSchwartzBounded F B)
    (f_f : FiniteSchwartzBruhat K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (h1b : 1 < b) :
    let Z : ι → ℂ → ℂ := fun i s ↦
      archZetaIntegral (F i) (HeckeCharacter.normPow K s) *
        finiteZetaClearedProduct f_f 1 S s * dedekindZetaC K s
    let R₁ : ι → ℂ := fun i ↦
      archZetaIntegral (F i) (HeckeCharacter.normPow K 1) *
        finiteZetaClearedProduct f_f 1 S 1 * (NumberField.dedekindZeta_residue K : ℂ)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ B, ∀ x : ℝ, 0 < x →
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ, Z i ((b : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))) -
        R₁ i * (x : ℂ) ^ (-(1 : ℂ))‖ ≤ C * x ^ (-a) := by
  have harch : IsUniformVerticalStripSchwartzOn
      (fun i s ↦ archZetaIntegral (F i) (HeckeCharacter.normPow K s)) B a b := by
    simpa only [componentParam_def, one_mul] using
      isUniformVerticalStripSchwartzOn_archZetaIntegral_componentParam hB
        HeckeCharacter.shift_one (a := a) (b := b) ha
  have hdiff : ∀ i ∈ B, DifferentiableOn ℂ
      (fun s ↦ archZetaIntegral (F i) (HeckeCharacter.normPow K s) *
        finiteZetaClearedProduct f_f 1 S s) {z : ℂ | 0 < z.re} := fun i _ ↦ by
    have hd : DifferentiableOn ℂ
        (fun s ↦ archZetaIntegral (F i) (HeckeCharacter.normPow K s)) {z : ℂ | 0 < z.re} := by
      simpa only [componentParam_def, one_mul] using
        differentiableOn_archZetaIntegral_componentParam (F i) HeckeCharacter.shift_one
    exact hd.mul (differentiable_finiteZetaClearedProduct f_f 1 S).differentiableOn
  exact uniform_mellin_residue_asymptotic_decay_of_holo_schwartz ha ha1 h1b
    (harch.mul_polyGrowth (isVerticalStripPolyGrowthOn_finiteZetaClearedProduct f_f 1 S a b)) hdiff

/-- **Mellin residue asymptotic remainder bound for a general global Schwartz--Bruhat function**
across `0 < a < 1 < b` and `x > 0`. -/
public theorem mellin_residue_asymptotic_decay_adelicLinear_principal (φ : AdelicSchwartzBruhat K)
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (h1b : 1 < b) :
    let R₁ : ℂ := adelicLinearZetaCleared φ 1 1 * (NumberField.dedekindZeta_residue K : ℂ)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ, adelicLinearZetaLimit φ 1 (dedekindZetaC K) ((b : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))) -
        R₁ * (x : ℂ) ^ (-(1 : ℂ))‖ ≤ C * x ^ (-a) := by
  have hsch := isVerticalStripSchwartzOn_adelicLinearZetaCleared φ HeckeCharacter.shift_one
    (a := a) (b := b) ha
  obtain ⟨C, hC, hbd⟩ := uniform_mellin_residue_asymptotic_decay_of_holo_schwartz (K := K)
    (H := fun _ : Unit ↦ adelicLinearZetaCleared φ 1) (B := Set.univ) ha ha1 h1b
    (fun m ↦ let ⟨M, hM, hm⟩ := hsch m; ⟨M, hM, fun _ _ ↦ hm⟩)
    (fun _ _ ↦ differentiableOn_adelicLinearZetaCleared φ HeckeCharacter.shift_one)
  exact ⟨C, hC, fun x hx ↦ by
    simpa only [adelicLinearZetaLimit] using hbd () (Set.mem_univ ()) x hx⟩

end GlobalRegularizationAndMellinAsymptotics

/-! ### Part 4: Non-Vacuity Checks on `ℚ` -/

section NonVacuityExamples

example (instM : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 ℚ), @BorelSpace (v.adicCompletion ℚ)ˣ _ (instM v)] :
    let f := AdelicSchwartzBruhatPureTensor.gaussianSpherical ℚ
    (∀ t ∈ Set.Icc (1 : ℝ) 2, componentParam 1 (1 + I * t) ∈ relativeOneLine ℚ 1) ∧
    TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicZetaPartialProd f 1 N (1 + I * t))
      (fun t : ℝ ↦ archZetaIntegral f.arch (HeckeCharacter.normPow ℚ (1 + I * t)) *
        dedekindZetaC ℚ (1 + I * t)) atTop (Set.Icc (1 : ℝ) 2) ∧
    adelicLinearZetaCleared (AdelicSchwartzBruhat.ofPure f) 1 1 *
      (NumberField.dedekindZeta_residue ℚ : ℂ) ≠ 0 := by
  let _ := instM
  let f := AdelicSchwartzBruhatPureTensor.gaussianSpherical ℚ
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ (Set.Ioo (-1 - 0 : ℝ) (1 - 0))ᶜ :=
    fun t ht hmem ↦ by linarith [ht.1, hmem.2]
  have hnorm0 : HeckeCharacter.normPow ℚ (I * (0 : ℝ)) = 1 := by simp
  have hmem : ∀ t ∈ Set.Icc (1 : ℝ) 2, componentParam 1 (1 + I * t) ∈ relativeOneLine ℚ 1 :=
    fun t ht ↦ by
      rw [← hnorm0, componentParam_normPow_I_mem_relativeOneLine_iff]
      exact ⟨by simp, by simpa using hsub ht⟩
  have hconv : TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ adelicZetaPartialProd f 1 N (1 + I * t))
      (fun t : ℝ ↦ archZetaIntegral f.arch (HeckeCharacter.normPow ℚ (1 + I * t)) *
        dedekindZetaC ℚ (1 + I * t)) atTop (Set.Icc (1 : ℝ) 2) :=
    ((tendstoUniformlyOn_adelicZetaPartialProd_normPow_I_compl_Ioo f (x₀ := 0) (A := 1)
      zero_lt_one isCompact_Icc hsub).congr_right fun t _ ↦ by
        rw [hnorm0]
        simp [adelicZetaClearedProduct, componentParam_def, f, finiteZetaClearedProduct_def]).congr
      (Eventually.of_forall fun N t _ ↦ by rw [hnorm0])
  have hR₁_ne : adelicLinearZetaCleared (AdelicSchwartzBruhat.ofPure f) 1 1 *
      (NumberField.dedekindZeta_residue ℚ : ℂ) ≠ 0 := by
    rw [adelicLinearZetaCleared_ofPure f HeckeCharacter.shift_one (by norm_num)]
    simp only [adelicZetaClearedProduct, componentParam_def, one_mul,
      AdelicSchwartzBruhatPureTensor.badPlaces_one, f,
      AdelicSchwartzBruhatPureTensor.gaussianSpherical_finite,
      FiniteSchwartzBruhat.spherical_support, finiteZetaClearedProduct_def,
      Finset.prod_empty, mul_one]
    exact mul_ne_zero archZetaIntegral_gaussian_rat_one.2
      (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero ℚ))
  exact ⟨hmem, hconv, hR₁_ne⟩

example (instM : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 ℚ), @BorelSpace (v.adicCompletion ℚ)ˣ _ (instM v)]
    (f : AdelicSchwartzBruhatPureTensor ℚ) :
    AdelicSchwartzBruhat.ofPure f + (-1 : ℂ) • AdelicSchwartzBruhat.ofPure f = 0 ∧
      adelicLinearZetaCleared
        (AdelicSchwartzBruhat.ofPure f + (-1 : ℂ) • AdelicSchwartzBruhat.ofPure f) 1 1 = 0 := by
  let _ := instM; simp

end NonVacuityExamples

end PaperLib.NumberTheory.IdelicZeta
