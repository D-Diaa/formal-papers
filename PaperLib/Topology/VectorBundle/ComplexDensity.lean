/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Density.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Complex $s$-Densities and Half-Densities on Real Vector Spaces

This module develops the linear-algebraic theory of complex $s$-densities $\Omega^s(V)$ ($s \in
\mathbb{C}$, including half-densities at $s = 1/2$ and complex $1$-densities at $s = 1$) on
$m$-tuples of a real vector space $V$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Carrier and algebraic operations**: functions
   $\varphi : (\mathrm{Fin}\, m \to V) \to \mathbb{C}$ vanishing on $\mathbb{R}$-linearly dependent
   $m$-tuples and transforming under every real-linear automorphism $e : V \simeq_{\mathbb{R}} V$ by
   $\varphi(e \circ v) = |\det e|^s \, \varphi(v)$, equipped with pointwise addition, scalar
   multiplication, multiplication, conjugation, modulus, positivity, and embedding from
   `TauCeti.Density V m`.
2. **Basis trivialization and dimension**: evaluation at any basis $b$ of $V$ identifies
   `Bundle.ComplexDensity V m s` $\mathbb{C}$-linearly with $\mathbb{C}$, so
   $\dim_{\mathbb{C}} \Omega^s_m(V) = 1$.
3. **Basis-independent canonical isomorphisms**: canonical trivialization at $s = 0$, tensor
   product multiplication isomorphism $\Omega^s(V) \otimes_{\mathbb{C}} \Omega^t(V) \simeq
   \Omega^{s+t}(V)$, dual-order pairing $\Omega^{-s}(V) \simeq \Omega^s(V)^*$, dual-space
   identification $\Omega^s(V^*) \simeq \Omega^{-s}(V)$, and direct-sum multiplicativity.

## Main definitions

* `Bundle.ComplexDensity`, `Bundle.ComplexDensity.HalfDensity`: complex $s$-densities and
  half-densities on `m`-tuples of a real vector space `V`.
* `Bundle.ComplexDensity.mul`, `Bundle.ComplexDensity.mulBilin`, `Bundle.ComplexDensity.conj`,
  `Bundle.ComplexDensity.normDensity`, `Bundle.ComplexDensity.IsPositive`,
  `Bundle.ComplexDensity.ofRealDensity`: algebraic, involutive, positivity, and real-density
  embedding operations.
* `Module.Basis.complexDensity`, `Module.Basis.complexDensityEquiv`: basis construction and
  $\mathbb{C}$-linear trivialization of `Bundle.ComplexDensity V m s`.
* `Bundle.ComplexDensity.zeroOrderEquiv`, `Bundle.ComplexDensity.mulTensorHom`,
  `Bundle.ComplexDensity.mulTensorEquiv`, `Bundle.ComplexDensity.negOrderDualEquiv`,
  `Bundle.ComplexDensity.dualSpaceEquiv`, `Bundle.ComplexDensity.prodEquiv`: canonical
  basis-independent and direct-sum linear isomorphisms.

## Main results

* `Bundle.ComplexDensity.apply_eq_zero_of_not_linearIndependent`,
  `Bundle.ComplexDensity.comp_equiv_apply`, `Bundle.ComplexDensity.isPositive_normDensity`:
  vanishing on dependent tuples, $\mathrm{GL}(V)$-equivariance, and positivity of the modulus.
* `Module.Basis.complexDensity_ext`, `Module.Basis.finrank_complexDensity`: determination by a
  single basis and $\mathbb{C}$-dimension $1$.
* `Bundle.ComplexDensity.zero_order_apply_basis_eq`,
  `Bundle.ComplexDensity.zeroOrderEquiv_apply_basis`: basis independence of the order-$0$
  evaluation isomorphism.

## References

* V. Guillemin and S. Sternberg, *Geometric Asymptotics*, Mathematical Surveys, vol. 14,
  American Mathematical Society, 1977, `doi:10.1090/surv/014`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer, 2012, `doi:10.1007/978-1-4419-9982-5`.

## Tags

complex density, half-density, vector bundle, linear algebra, duality
-/

public section

noncomputable section

open scoped TensorProduct

namespace Bundle

/-! ### 1. Carrier and basic vector-space operations -/

/-- A complex `s`-density (`s : ℂ`) on `m`-tuples in a real module `V`: a map
`(Fin m → V) → ℂ` that vanishes on linearly dependent `m`-tuples over `ℝ` and transforms under
every real-linear equivalence `e : V ≃ₗ[ℝ] V` by multiplication by `(|det e| : ℂ) ^ s`. -/
structure ComplexDensity (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) (s : ℂ) where
  /-- Underlying evaluation map on `m`-tuples of vectors. -/
  toFun : (Fin m → V) → ℂ
  /-- Vanishing on `ℝ`-linearly dependent `m`-tuples. -/
  map_not_linearIndependent : ∀ v : Fin m → V, ¬LinearIndependent ℝ v → toFun v = 0
  /-- Transformation law under real-linear automorphisms of `V`. -/
  map_comp_equiv : ∀ (e : V ≃ₗ[ℝ] V) (v : Fin m → V),
    toFun (e ∘ v) = Complex.ofReal |LinearMap.det e.toLinearMap| ^ s * toFun v

namespace ComplexDensity

/-- Half-densities $\Omega^{1/2}(V)$ on `m`-tuples of a real vector space `V`. -/
abbrev HalfDensity (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) : Type _ :=
  ComplexDensity V m (1 / 2 : ℂ)

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} {s t : ℂ}

/-- Function-like coercion from `ComplexDensity V m s` to `(Fin m → V) → ℂ`. -/
instance instFunLike : FunLike (ComplexDensity V m s) (Fin m → V) ℂ where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem ext {φ ψ : ComplexDensity V m s} (h : ∀ v, φ v = ψ v) : φ = ψ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : (Fin m → V) → ℂ) (hdep : ∀ v, ¬LinearIndependent ℝ v → f v = 0)
    (heq : ∀ (e : V ≃ₗ[ℝ] V) (v : Fin m → V),
      f (e ∘ v) = Complex.ofReal |LinearMap.det e.toLinearMap| ^ s * f v) :
    (mk f hdep heq : (Fin m → V) → ℂ) = f := rfl

/-- Vanishing of a complex `s`-density on a linearly dependent tuple. -/
theorem apply_eq_zero_of_not_linearIndependent (φ : ComplexDensity V m s)
    {v : Fin m → V} (hv : ¬LinearIndependent ℝ v) : φ v = 0 :=
  φ.map_not_linearIndependent v hv

/-- Transformation of a complex `s`-density under `e : V ≃ₗ[ℝ] V`. -/
theorem comp_equiv_apply (φ : ComplexDensity V m s) (e : V ≃ₗ[ℝ] V) (v : Fin m → V) :
    φ (e ∘ v) = Complex.ofReal |LinearMap.det e.toLinearMap| ^ s * φ v :=
  φ.map_comp_equiv e v

/-- Zero complex `s`-density. -/
instance instZero : Zero (ComplexDensity V m s) :=
  ⟨⟨0, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩⟩

/-- Addition of complex `s`-densities. -/
instance instAdd : Add (ComplexDensity V m s) :=
  ⟨fun φ ψ ↦ ⟨φ + ψ,
    fun v hv ↦ by simp [φ.apply_eq_zero_of_not_linearIndependent hv,
      ψ.apply_eq_zero_of_not_linearIndependent hv],
    fun e v ↦ by simp only [Pi.add_apply, comp_equiv_apply]; ring⟩⟩

/-- Negation of complex `s`-densities. -/
instance instNeg : Neg (ComplexDensity V m s) :=
  ⟨fun φ ↦ ⟨-φ,
    fun v hv ↦ by simp [φ.apply_eq_zero_of_not_linearIndependent hv],
    fun e v ↦ by simp [comp_equiv_apply]⟩⟩

/-- Subtraction of complex `s`-densities. -/
instance instSub : Sub (ComplexDensity V m s) :=
  ⟨fun φ ψ ↦ ⟨φ - ψ,
    fun v hv ↦ by simp [φ.apply_eq_zero_of_not_linearIndependent hv,
      ψ.apply_eq_zero_of_not_linearIndependent hv],
    fun e v ↦ by simp only [Pi.sub_apply, comp_equiv_apply]; ring⟩⟩

/-- Scalar multiplication on complex `s`-densities. -/
instance instSMul {R : Type*} [DistribSMul R ℂ] [SMulCommClass R ℂ ℂ] :
    SMul R (ComplexDensity V m s) :=
  ⟨fun c φ ↦ ⟨c • φ,
    fun v hv ↦ by simp [φ.apply_eq_zero_of_not_linearIndependent hv],
    fun e v ↦ by simp [comp_equiv_apply, mul_smul_comm]⟩⟩

@[simp] theorem zero_apply (v : Fin m → V) : (0 : ComplexDensity V m s) v = 0 := rfl

@[simp] theorem add_apply (φ ψ : ComplexDensity V m s) (v : Fin m → V) :
    (φ + ψ) v = φ v + ψ v := rfl

@[simp] theorem neg_apply (φ : ComplexDensity V m s) (v : Fin m → V) : (-φ) v = -φ v := rfl

@[simp] theorem sub_apply (φ ψ : ComplexDensity V m s) (v : Fin m → V) :
    (φ - ψ) v = φ v - ψ v := rfl

@[simp] theorem smul_apply {R : Type*} [DistribSMul R ℂ] [SMulCommClass R ℂ ℂ]
    (c : R) (φ : ComplexDensity V m s) (v : Fin m → V) : (c • φ) v = c • φ v := rfl

/-- Additive group structure on `ComplexDensity V m s`. -/
instance instAddCommGroup : AddCommGroup (ComplexDensity V m s) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `ComplexDensity V m s`. -/
instance instModuleComplex : Module ℂ (ComplexDensity V m s) where
  smul_zero c := by ext _; exact smul_zero c
  zero_smul φ := by ext v; exact zero_smul ℂ (φ v)
  one_smul φ := by ext v; exact one_smul ℂ (φ v)
  mul_smul a b φ := by ext v; exact mul_smul a b (φ v)
  add_smul a b φ := by ext v; exact add_smul a b (φ v)
  smul_add a φ ψ := by ext v; exact smul_add a (φ v) (ψ v)

/-- Real vector space structure on `ComplexDensity V m s`. -/
instance instModuleReal : Module ℝ (ComplexDensity V m s) where
  smul_zero r := by ext _; exact smul_zero r
  zero_smul φ := by ext v; exact zero_smul ℝ (φ v)
  one_smul φ := by ext v; exact one_smul ℝ (φ v)
  mul_smul a b φ := by ext v; exact mul_smul a b (φ v)
  add_smul a b φ := by ext v; exact add_smul a b (φ v)
  smul_add a φ ψ := by ext v; exact smul_add a (φ v) (ψ v)

private lemma det_equiv_mul_symm (e : V ≃ₗ[ℝ] V) :
    LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
  rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]

private lemma det_equiv_ne_zero (e : V ≃ₗ[ℝ] V) : LinearMap.det e.toLinearMap ≠ 0 :=
  left_ne_zero_of_mul_eq_one (det_equiv_mul_symm e)

private lemma abs_det_pos_always (e : V ≃ₗ[ℝ] V) : 0 < |LinearMap.det e.toLinearMap| :=
  abs_pos.mpr (det_equiv_ne_zero e)

private lemma arg_ofReal_abs_det_ne_pi (e : V ≃ₗ[ℝ] V) :
    (Complex.ofReal |LinearMap.det e.toLinearMap|).arg ≠ Real.pi := by
  rw [Complex.arg_ofReal_of_nonneg (abs_det_pos_always e).le]
  exact Real.pi_ne_zero.symm

private lemma linearIndependent_comp_equiv (e : V ≃ₗ[ℝ] V) (v : Fin m → V) :
    LinearIndependent ℝ (e ∘ v) ↔ LinearIndependent ℝ v :=
  LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)

private lemma norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖Complex.ofReal x ^ z‖ = x ^ z.re := by
  have hne : Complex.ofReal x ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, ← Complex.ofReal_log hx.le,
    Complex.re_ofReal_mul, Real.rpow_def_of_pos hx]

/-- Pointwise product of an `s`-density and a `t`-density, yielding an `(s + t)`-density. -/
def mul (φ : ComplexDensity V m s) (ψ : ComplexDensity V m t) :
    ComplexDensity V m (s + t) where
  toFun v := φ v * ψ v
  map_not_linearIndependent v hv := by simp [φ.apply_eq_zero_of_not_linearIndependent hv]
  map_comp_equiv e v := by
    have hne : Complex.ofReal |LinearMap.det e.toLinearMap| ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_det_pos_always e).ne'
    rw [φ.comp_equiv_apply, ψ.comp_equiv_apply, Complex.cpow_add _ _ hne]
    ring

theorem mul_def (φ : ComplexDensity V m s) (ψ : ComplexDensity V m t) :
    (φ.mul ψ : (Fin m → V) → ℂ) = fun v ↦ φ v * ψ v := by rfl

@[simp, grind =]
theorem mul_apply (φ : ComplexDensity V m s) (ψ : ComplexDensity V m t) (v : Fin m → V) :
    φ.mul ψ v = φ v * ψ v := by rfl

/-- Bilinear map packaging pointwise multiplication of complex densities. -/
def mulBilin (s t : ℂ) :
    ComplexDensity V m s →ₗ[ℂ] ComplexDensity V m t →ₗ[ℂ] ComplexDensity V m (s + t) where
  toFun φ :=
    { toFun := fun ψ ↦ φ.mul ψ
      map_add' := fun ψ₁ ψ₂ ↦ by ext v; simp [mul_add]
      map_smul' := fun c ψ ↦ by ext v; simp [mul_left_comm] }
  map_add' φ₁ φ₂ := by ext ψ v; simp [add_mul]
  map_smul' c φ := by ext ψ v; simp [mul_assoc]

@[simp]
theorem mulBilin_apply (φ : ComplexDensity V m s) (ψ : ComplexDensity V m t) :
    mulBilin s t φ ψ = φ.mul ψ := by rfl

/-- Complex conjugation of an `s`-density, yielding a `(star s)`-density. -/
def conj (φ : ComplexDensity V m s) : ComplexDensity V m (star s) where
  toFun v := star (φ v)
  map_not_linearIndependent v hv := by simp [φ.apply_eq_zero_of_not_linearIndependent hv]
  map_comp_equiv e v := by
    rw [φ.comp_equiv_apply, star_mul']
    congr 1
    simpa [Complex.conj_ofReal] using
      (Complex.cpow_conj (Complex.ofReal |LinearMap.det e.toLinearMap|) s
        (arg_ofReal_abs_det_ne_pi e)).symm

@[simp, grind =]
theorem conj_apply (φ : ComplexDensity V m s) (v : Fin m → V) :
    φ.conj v = star (φ v) := by rfl

/-- Modulus $|\varphi|$ of a complex `s`-density, yielding a `s.re`-density. -/
def normDensity (φ : ComplexDensity V m s) : ComplexDensity V m (s.re : ℂ) where
  toFun v := Complex.ofReal ‖φ v‖
  map_not_linearIndependent v hv := by simp [φ.apply_eq_zero_of_not_linearIndependent hv]
  map_comp_equiv e v := by
    have hpos := abs_det_pos_always e
    rw [φ.comp_equiv_apply, norm_mul, Complex.ofReal_mul,
      norm_ofReal_cpow_of_pos hpos s, Complex.ofReal_cpow hpos.le]

@[simp, grind =]
theorem normDensity_apply (φ : ComplexDensity V m s) (v : Fin m → V) :
    φ.normDensity v = Complex.ofReal ‖φ v‖ := by rfl

/-- Positivity predicate on complex densities: values lie in the non-negative real ray `[0, ∞)`. -/
def IsPositive (φ : ComplexDensity V m s) : Prop :=
  ∀ v : Fin m → V, 0 ≤ (φ v).re ∧ (φ v).im = 0

@[simp, grind =]
theorem isPositive_iff {φ : ComplexDensity V m s} :
    φ.IsPositive ↔ ∀ v : Fin m → V, 0 ≤ (φ v).re ∧ (φ v).im = 0 := by rfl

/-- Modulus of any `s`-density is a positive `s.re`-density. -/
theorem isPositive_normDensity (φ : ComplexDensity V m s) : φ.normDensity.IsPositive :=
  fun v ↦ ⟨by simp [norm_nonneg], by simp⟩

/-- Canonical embedding of a real `TauCeti.Density V m` as a complex `1`-density. -/
def ofRealDensity (μ : TauCeti.Density V m) : ComplexDensity V m 1 where
  toFun v := by classical exact if LinearIndependent ℝ v then Complex.ofReal (μ v) else 0
  map_not_linearIndependent v hv := by classical simp [hv]
  map_comp_equiv e v := by
    classical
    have hli := linearIndependent_comp_equiv e v
    by_cases hv : LinearIndependent ℝ v
    · simp only [hli.mpr hv, hv, ↓reduceIte, Complex.cpow_one]
      have hcoe : (e : V → V) = (e.toLinearMap : V → V) := rfl
      rw [hcoe, μ.comp_apply e.toLinearMap v, Complex.ofReal_mul]
    · simp [mt hli.mp hv, hv]

@[simp]
theorem ofRealDensity_apply_of_linearIndependent (μ : TauCeti.Density V m)
    {v : Fin m → V} (hv : LinearIndependent ℝ v) :
    ofRealDensity μ v = Complex.ofReal (μ v) := by
  classical
  simp [ofRealDensity, hv]

end Basic

end ComplexDensity

end Bundle

/-! ### 2. Basis evaluation and dimension 1 -/

namespace Module.Basis

open Bundle

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

private def basisEquivOfLinearIndependent (b : Basis (Fin m) ℝ V) {v : Fin m → V}
    (hv : LinearIndependent ℝ v) : V ≃ₗ[ℝ] V := by
  let _ : Module.Finite ℝ V := Module.Finite.of_basis b
  let _ : Module.Free ℝ V := Module.Free.of_basis b
  let f : V →ₗ[ℝ] V := b.constr ℝ v
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hsum : f (∑ i, b.repr x i • b i) = 0 := by rwa [b.sum_repr x]
    rw [map_sum] at hsum
    have hsum' : ∑ i : Fin m, b.repr x i • v i = 0 := by
      simpa [f, map_smul, b.constr_basis] using hsum
    have hcoef := linearIndependent_iff'.mp hv Finset.univ (b.repr x) hsum'
    exact b.ext_elem fun i ↦ by simp [hcoef i (Finset.mem_univ i)]
  exact LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma basisEquivOfLinearIndependent_comp (b : Basis (Fin m) ℝ V) {v : Fin m → V}
    (hv : LinearIndependent ℝ v) :
    (b.basisEquivOfLinearIndependent hv) ∘ b = v := by
  ext i
  simp only [basisEquivOfLinearIndependent, Function.comp_apply]
  exact b.constr_basis ℝ v i

private lemma det_basisEquivOfLinearIndependent (b : Basis (Fin m) ℝ V) {v : Fin m → V}
    (hv : LinearIndependent ℝ v) :
    LinearMap.det (b.basisEquivOfLinearIndependent hv).toLinearMap = b.det v := by
  have hc := b.det_comp (b.basisEquivOfLinearIndependent hv).toLinearMap b
  have hcoe : ((b.basisEquivOfLinearIndependent hv).toLinearMap : V → V) =
      (b.basisEquivOfLinearIndependent hv : V → V) := rfl
  rw [hcoe, b.basisEquivOfLinearIndependent_comp hv, b.det_self, mul_one] at hc
  exact hc.symm

private lemma complexDensity_basis_eq (b : Basis (Fin m) ℝ V) {s : ℂ}
    (φ : ComplexDensity V m s) (v : Fin m → V) :
    φ v = (by classical exact if LinearIndependent ℝ v then
      (Complex.ofReal (|b.det v|) ^ s * φ b) else 0) := by
  classical
  by_cases hv : LinearIndependent ℝ v
  · simp only [hv, ↓reduceIte]
    let e := b.basisEquivOfLinearIndependent hv
    calc
      φ v = φ (e ∘ b) := congrArg φ (b.basisEquivOfLinearIndependent_comp hv).symm
      _ = Complex.ofReal (|b.det v|) ^ s * φ b := by
        rw [φ.comp_equiv_apply, b.det_basisEquivOfLinearIndependent hv]
  · simp only [hv, ↓reduceIte]
    exact φ.apply_eq_zero_of_not_linearIndependent hv

/-- Agreement of two complex `s`-densities on a single real basis implies equality. -/
theorem complexDensity_ext (b : Basis (Fin m) ℝ V) {s : ℂ}
    {φ ψ : ComplexDensity V m s} (h : φ b = ψ b) : φ = ψ := by
  ext v
  rw [b.complexDensity_basis_eq φ v, b.complexDensity_basis_eq ψ v, h]

/-- Construct the unique complex `s`-density taking value `c` on basis `b`. -/
def complexDensity (b : Basis (Fin m) ℝ V) (s : ℂ) (c : ℂ) : ComplexDensity V m s where
  toFun v := by
    classical
    exact if LinearIndependent ℝ v then (Complex.ofReal (|b.det v|) ^ s * c) else 0
  map_not_linearIndependent v hv := by classical simp [hv]
  map_comp_equiv e v := by
    classical
    have hli := ComplexDensity.linearIndependent_comp_equiv e v
    by_cases hv : LinearIndependent ℝ v
    · simp only [hli.mpr hv, hv, ↓reduceIte]
      have hbdet_ne : b.det v ≠ 0 := by
        rw [← b.det_basisEquivOfLinearIndependent hv]
        exact ComplexDensity.det_equiv_ne_zero _
      have hedet_pos : 0 < |LinearMap.det e.toLinearMap| :=
        ComplexDensity.abs_det_pos_always e
      have hvdet_pos : 0 < |b.det v| := abs_pos.mpr hbdet_ne
      have hcomp_det : |b.det (e ∘ v)| = |LinearMap.det e.toLinearMap| * |b.det v| := by
        have hcoe : (e : V → V) = (e.toLinearMap : V → V) := rfl
        rw [hcoe, b.det_comp e.toLinearMap v, abs_mul]
      rw [hcomp_det, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hedet_pos.le hvdet_pos.le, mul_assoc]
    · simp [mt hli.mp hv, hv]

@[simp]
theorem complexDensity_apply_self (b : Basis (Fin m) ℝ V) (s : ℂ) (c : ℂ) :
    b.complexDensity s c b = c := by
  classical
  simp [complexDensity, b.linearIndependent, b.det_self]

/-- Evaluation at a basis `b` identifies `Bundle.ComplexDensity V m s` `ℂ`-linearly with `ℂ`. -/
def complexDensityEquiv (b : Basis (Fin m) ℝ V) (s : ℂ) :
    ComplexDensity V m s ≃ₗ[ℂ] ℂ where
  toFun φ := φ b
  invFun := b.complexDensity s
  left_inv φ := b.complexDensity_ext (b.complexDensity_apply_self s (φ b))
  right_inv := b.complexDensity_apply_self s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem complexDensityEquiv_apply (b : Basis (Fin m) ℝ V) (s : ℂ) (φ : ComplexDensity V m s) :
    b.complexDensityEquiv s φ = φ b := by rfl

@[simp]
theorem complexDensityEquiv_symm_apply (b : Basis (Fin m) ℝ V) (s : ℂ) (c : ℂ) :
    (b.complexDensityEquiv s).symm c = b.complexDensity s c := by rfl

/-- Over `ℂ`, the space of complex `s`-densities on an `m`-dimensional real vector space is
one-dimensional. -/
theorem finrank_complexDensity (b : Basis (Fin m) ℝ V) (s : ℂ) :
    Module.finrank ℂ (ComplexDensity V m s) = 1 := by
  rw [(b.complexDensityEquiv s).finrank_eq, Module.finrank_self]

end Module.Basis

/-! ### 3. Basis-independent natural isomorphisms -/

namespace Bundle.ComplexDensity

section NaturalIsomorphisms

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Any `0`-density takes the same value on any two bases of `V`. -/
theorem zero_order_apply_basis_eq (φ : ComplexDensity V m 0)
    (b₁ b₂ : Module.Basis (Fin m) ℝ V) : φ b₁ = φ b₂ := by
  let e : V ≃ₗ[ℝ] V := b₁.equiv b₂ (Equiv.refl (Fin m))
  have he : e ∘ b₁ = b₂ := by ext i; simp [e]
  calc
    φ b₁ = 1 * φ b₁ := (one_mul _).symm
    _ = Complex.ofReal |LinearMap.det e.toLinearMap| ^ (0 : ℂ) * φ b₁ := by simp
    _ = φ (e ∘ b₁) := (φ.comp_equiv_apply e b₁).symm
    _ = φ b₂ := congrArg φ he

/-- Canonical basis-independent trivialization `Ω^0(V) ≃ₗ[ℂ] ℂ` when `V` admits a basis of
cardinality `m`. -/
def zeroOrderEquiv (hV : Nonempty (Module.Basis (Fin m) ℝ V)) :
    ComplexDensity V m 0 ≃ₗ[ℂ] ℂ :=
  (Classical.choice hV).complexDensityEquiv 0

/-- `zeroOrderEquiv` evaluates at *any* basis `b : Basis (Fin m) ℝ V`, proving basis
independence. -/
theorem zeroOrderEquiv_apply_basis (hV : Nonempty (Module.Basis (Fin m) ℝ V))
    (φ : ComplexDensity V m 0) (b : Module.Basis (Fin m) ℝ V) :
    zeroOrderEquiv hV φ = φ b :=
  zero_order_apply_basis_eq φ (Classical.choice hV) b

/-- Canonical `ℂ`-linear map `Ω^s(V) ⊗[ℂ] Ω^t(V) →ₗ[ℂ] Ω^{s+t}(V)` induced by pointwise
multiplication. -/
def mulTensorHom (s t : ℂ) :
    ComplexDensity V m s ⊗[ℂ] ComplexDensity V m t →ₗ[ℂ] ComplexDensity V m (s + t) :=
  TensorProduct.lift (mulBilin (V := V) (m := m) s t)

@[simp]
theorem mulTensorHom_tmul (s t : ℂ) (φ : ComplexDensity V m s) (ψ : ComplexDensity V m t) :
    mulTensorHom s t (φ ⊗ₜ[ℂ] ψ) = φ.mul ψ := by rfl

/-- Canonical basis-independent isomorphism `Ω^s(V) ⊗[ℂ] Ω^t(V) ≃ₗ[ℂ] Ω^{s+t}(V)` when `V`
admits a basis of size `m`. -/
def mulTensorEquiv (hV : Nonempty (Module.Basis (Fin m) ℝ V)) (s t : ℂ) :
    ComplexDensity V m s ⊗[ℂ] ComplexDensity V m t ≃ₗ[ℂ] ComplexDensity V m (s + t) := by
  let b := Classical.choice hV
  refine LinearEquiv.ofBijective (mulTensorHom s t) ⟨?_, ?_⟩
  · let eDom : ComplexDensity V m s ⊗[ℂ] ComplexDensity V m t ≃ₗ[ℂ] ℂ :=
      (TensorProduct.congr (b.complexDensityEquiv s) (b.complexDensityEquiv t)).trans
        (TensorProduct.lid ℂ ℂ)
    intro x y hxy
    apply eDom.injective
    have key : ∀ z : ComplexDensity V m s ⊗[ℂ] ComplexDensity V m t,
        (mulTensorHom s t z) b = eDom z := by
      intro z
      refine TensorProduct.inductionOn z (fun φ ψ ↦ by simp [eDom])
        (fun z₁ z₂ ih₁ ih₂ ↦ by simp [ih₁, ih₂])
    rw [← key x, ← key y, hxy]
  · intro ω
    refine ⟨b.complexDensity s (ω b) ⊗ₜ[ℂ] b.complexDensity t 1, ?_⟩
    apply b.complexDensity_ext
    simp

@[simp]
theorem mulTensorEquiv_tmul (hV : Nonempty (Module.Basis (Fin m) ℝ V)) (s t : ℂ)
    (φ : ComplexDensity V m s) (ψ : ComplexDensity V m t) :
    mulTensorEquiv hV s t (φ ⊗ₜ[ℂ] ψ) = φ.mul ψ := by rfl

private def zeroCast (s : ℂ) (ω : ComplexDensity V m (-s + s)) : ComplexDensity V m 0 where
  toFun := ω
  map_not_linearIndependent := ω.map_not_linearIndependent
  map_comp_equiv e v := by simpa [neg_add_cancel s] using ω.comp_equiv_apply e v

private lemma zeroCast_apply (s : ℂ) (ω : ComplexDensity V m (-s + s)) (v : Fin m → V) :
    zeroCast s ω v = ω v := by rfl

private def negOrderPairMap (hV : Nonempty (Module.Basis (Fin m) ℝ V)) (s : ℂ) :
    ComplexDensity V m (-s) →ₗ[ℂ] Module.Dual ℂ (ComplexDensity V m s) where
  toFun φ :=
    { toFun := fun ψ ↦ zeroOrderEquiv hV (zeroCast s (φ.mul ψ))
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [zeroOrderEquiv_apply_basis hV _ (Classical.choice hV), zeroCast_apply,
          mul_apply, add_apply, mul_add]
      map_smul' := fun c ψ ↦ by
        simp only [zeroOrderEquiv_apply_basis hV _ (Classical.choice hV), zeroCast_apply,
          mul_apply, smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  map_add' φ₁ φ₂ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      zeroOrderEquiv_apply_basis hV _ (Classical.choice hV), zeroCast_apply, mul_apply, add_apply,
      add_mul]
  map_smul' c φ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      zeroOrderEquiv_apply_basis hV _ (Classical.choice hV), zeroCast_apply, mul_apply, smul_apply,
      smul_eq_mul, mul_assoc]

/-- Canonical basis-independent duality isomorphism `Ω^{-s}(V) ≃ₗ[ℂ] (Ω^s(V) →ₗ[ℂ] ℂ)`. -/
def negOrderDualEquiv (hV : Nonempty (Module.Basis (Fin m) ℝ V)) (s : ℂ) :
    ComplexDensity V m (-s) ≃ₗ[ℂ] Module.Dual ℂ (ComplexDensity V m s) := by
  let b := Classical.choice hV
  refine LinearEquiv.ofBijective (negOrderPairMap hV s) ⟨?_, ?_⟩
  · intro φ₁ φ₂ h
    apply b.complexDensity_ext
    have heval := LinearMap.congr_fun h (b.complexDensity s 1)
    simpa [negOrderPairMap, zeroOrderEquiv_apply_basis hV _ b, zeroCast_apply] using heval
  · intro L
    refine ⟨b.complexDensity (-s) (L (b.complexDensity s 1)), ?_⟩
    ext ψ
    have hψ : ψ = ψ b • b.complexDensity s 1 := by
      apply b.complexDensity_ext
      simp
    rw [hψ, map_smul, map_smul]
    congr 1
    simp [negOrderPairMap, zeroOrderEquiv_apply_basis hV _ b, zeroCast_apply]

private def dualSpaceFwdFun (b : Module.Basis (Fin m) ℝ V) {s : ℂ}
    (α : ComplexDensity (Module.Dual ℝ V) m s) (v : Fin m → V) : ℂ := by
  classical
  exact if hv : LinearIndependent ℝ v then
    α (b.map (b.basisEquivOfLinearIndependent hv)).dualBasis
  else 0

private lemma dualSpaceFwdFun_comp_equiv (b : Module.Basis (Fin m) ℝ V) {s : ℂ}
    (α : ComplexDensity (Module.Dual ℝ V) m s) (e : V ≃ₗ[ℝ] V) (v : Fin m → V) :
    dualSpaceFwdFun b α (e ∘ v) =
      Complex.ofReal |LinearMap.det e.toLinearMap| ^ (-s) * dualSpaceFwdFun b α v := by
  classical
  let _ : Module.Finite ℝ V := Module.Finite.of_basis b
  let _ : Module.Free ℝ V := Module.Free.of_basis b
  have hli := linearIndependent_comp_equiv e v
  by_cases hv : LinearIndependent ℝ v
  · simp only [dualSpaceFwdFun, hli.mpr hv, hv, ↓reduceDIte]
    let bv : Module.Basis (Fin m) ℝ V := b.map (b.basisEquivOfLinearIndependent hv)
    let bev : Module.Basis (Fin m) ℝ V := b.map (b.basisEquivOfLinearIndependent (hli.mpr hv))
    have hbev_eq : ∀ j, bev j = e (bv j) := fun j ↦ by
      have h1 := congrFun (b.basisEquivOfLinearIndependent_comp (hli.mpr hv)) j
      have h2 := congrFun (b.basisEquivOfLinearIndependent_comp hv) j
      simp only [Function.comp_apply] at h1 h2
      simp only [bev, bv, Module.Basis.map_apply]
      rw [h1, ← h2]
    have hdual_eq : ⇑bev.dualBasis = e.symm.dualMap ∘ ⇑bv.dualBasis := by
      ext i x
      obtain ⟨y, rfl⟩ := e.surjective x
      change bev.dualBasis i (e y) = bv.dualBasis i (e.symm (e y))
      rw [e.symm_apply_apply]
      have hy : y = ∑ j, bv.repr y j • bv j := (bv.sum_repr y).symm
      conv_lhs => rw [hy, map_sum]
      conv_rhs => rw [hy]
      simp only [map_smul, ← hbev_eq, map_sum, Module.Basis.dualBasis_apply,
        bv.repr_self, bev.repr_self]
    rw [hdual_eq, α.comp_equiv_apply e.symm.dualMap]
    congr 1
    have hdet_dual : LinearMap.det e.symm.dualMap.toLinearMap =
        (LinearMap.det e.toLinearMap)⁻¹ := by
      change LinearMap.det e.symm.toLinearMap.dualMap = _
      rw [LinearMap.det_dualMap]
      exact eq_inv_of_mul_eq_one_right (det_equiv_mul_symm e)
    rw [hdet_dual, abs_inv, Complex.ofReal_inv,
      Complex.inv_cpow _ _ (arg_ofReal_abs_det_ne_pi e), ← Complex.cpow_neg]
  · simp [dualSpaceFwdFun, mt hli.mp hv, hv]

private def dualSpaceFwd (b : Module.Basis (Fin m) ℝ V) (s : ℂ) :
    ComplexDensity (Module.Dual ℝ V) m s →ₗ[ℂ] ComplexDensity V m (-s) where
  toFun α :=
    ⟨dualSpaceFwdFun b α, fun v hv ↦ by classical simp [dualSpaceFwdFun, hv],
      dualSpaceFwdFun_comp_equiv b α⟩
  map_add' α₁ α₂ := by
    classical ext v; by_cases hv : LinearIndependent ℝ v <;> simp [dualSpaceFwdFun, hv]
  map_smul' c α := by
    classical ext v; by_cases hv : LinearIndependent ℝ v <;> simp [dualSpaceFwdFun, hv]

/-- Canonical dual-space isomorphism `Ω^s(V^*) ≃ₗ[ℂ] Ω^{-s}(V)` when `V` admits a basis of
cardinality `m`. -/
def dualSpaceEquiv (hV : Nonempty (Module.Basis (Fin m) ℝ V)) (s : ℂ) :
    ComplexDensity (Module.Dual ℝ V) m s ≃ₗ[ℂ] ComplexDensity V m (-s) := by
  let b := Classical.choice hV
  let _ : Module.Finite ℝ V := Module.Finite.of_basis b
  let _ : Module.Free ℝ V := Module.Free.of_basis b
  have hb_map : b.map (b.basisEquivOfLinearIndependent b.linearIndependent) = b := by
    ext i
    simpa using congrFun (b.basisEquivOfLinearIndependent_comp b.linearIndependent) i
  refine LinearEquiv.ofBijective (dualSpaceFwd b s) ⟨?_, ?_⟩
  · intro α₁ α₂ h
    apply b.dualBasis.complexDensity_ext
    have hev := congrArg (fun ω : ComplexDensity V m (-s) ↦ ω b) h
    classical
    simpa [dualSpaceFwd, dualSpaceFwdFun, b.linearIndependent, hb_map] using hev
  · intro ω
    refine ⟨b.dualBasis.complexDensity s (ω b), ?_⟩
    apply b.complexDensity_ext
    classical
    simp only [dualSpaceFwd, LinearMap.coe_mk, AddHom.coe_mk, coe_mk, dualSpaceFwdFun,
      b.linearIndependent, ↓reduceDIte, hb_map]
    exact b.dualBasis.complexDensity_apply_self s (ω b)

/-- Direct-sum / short-exact-sequence isomorphism
`Ω^s(E) ⊗[ℂ] Ω^s(G) ≃ₗ[ℂ] Ω^s(E × G)` for real vector spaces admitting bases of sizes `m₁` and
`m₂`. -/
def prodEquiv {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    {m₁ m₂ : ℕ} (bE : Module.Basis (Fin m₁) ℝ E) (bG : Module.Basis (Fin m₂) ℝ G) (s : ℂ) :
    ComplexDensity E m₁ s ⊗[ℂ] ComplexDensity G m₂ s ≃ₗ[ℂ]
      ComplexDensity (E × G) (m₁ + m₂) s :=
  let bProd : Module.Basis (Fin (m₁ + m₂)) ℝ (E × G) :=
    (bE.prod bG).reindex finSumFinEquiv
  (TensorProduct.congr (bE.complexDensityEquiv s) (bG.complexDensityEquiv s)).trans
    ((TensorProduct.lid ℂ ℂ).trans (bProd.complexDensityEquiv s).symm)

end NaturalIsomorphisms

end Bundle.ComplexDensity
