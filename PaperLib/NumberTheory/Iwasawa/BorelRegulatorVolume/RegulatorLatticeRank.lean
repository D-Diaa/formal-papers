/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Conjugation Parity Eigenspaces and Full-Rank Regulator Lattice Covolumes

In *Stable real cohomology of arithmetic groups* (Ann. Sci. École Norm. Sup. (4) **7** (1974),
235–272) and *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zeta aux points entiers*
(Ann. Sci. École Norm. Sup. (4) **10** (1977), 215–240, Theorems 9.5 and 11.1), Armand Borel
established the archimedean parity structure and Euclidean covolume theory underlying higher
regulators over a number field $F$ with $r_1$ real places and $r_2$ conjugate pairs of complex
places:
1. **Archimedean signature arithmetic**:
   the infinite places of $F$ satisfy $|V_\infty(F)| = r_1(F) + r_2(F) \ge 1$, the degree formula
   $r_1(F) + 2 r_2(F) = [F : \mathbb{Q}]$, and Dirichlet's unit rank identity
   $\mathrm{rk}\, \mathcal{O}_F^\times = r_1(F) + r_2(F) - 1$.
2. **Involution eigenspace dimensions and complex-conjugation parity**:
   for any linear involution $\tau^2 = \mathrm{id}$ on a finite-dimensional real vector space $V$,
   $V = V^+ \oplus V^-$ with $\dim_{\mathbb{R}} V^+ + \dim_{\mathbb{R}} V^- = \dim_{\mathbb{R}} V$.
   Applied to complex conjugation $\tau_\infty$ on the archimedean place space
   $F_\infty = \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$, the $+1$ and $-1$ eigenspaces have exact
   real dimensions $r_1(F) + r_2(F)$ and $r_2(F)$, so the $(-1)^m$-twisted parity eigenspaces
   alternate $2$-periodically between $r_1(F) + r_2(F)$ ($m$ even, corresponding to odd weights
   $2m + 1$) and $r_2(F)$ ($m$ odd, corresponding to even weights $2m + 2$, vanishing identically
   when $F$ is totally real).
3. **Full-rank Euclidean lattices and finite-index sublattice determinant scaling**:
   for $B = (v_0, \dots, v_{r-1})$ in $\mathbb{R}^r$ with $\det(M_B) \ne 0$, the integral
   combination map $\mathbb{Z}^r \to \mathbb{R}^r$ is injective, uniformly discretely isolated away
   from $0$ by an explicit adjugate radius $\varepsilon(B) > 0$, invariant in span and covolume
   under unimodular transformations $U \in \mathrm{GL}_r(\mathbb{Z})$, and scales under any
   nonsingular integer sublattice transition $M \in \mathrm{M}_r(\mathbb{Z})$ ($\det M \ne 0$) by
   $|\det(B \cdot M)| = |\det B| \cdot |\det M|$, forcing commensurable full-rank lattices to have
   strictly positive rational covolume ratios.
4. **Closed number-field realizations and Dirichlet hyperplane obstruction**:
   explicit signature, parity-eigenspace, and sublattice covolume verifications over $\mathbb{Q}$,
   $\mathbb{Q}(i) = \mathbb{Q}(\zeta_4)$, and $\mathbb{Q}(\sqrt{2}) = \mathbb{Q}(\zeta_8)^+$,
   contrasted with the product-formula trace-zero hyperplane $\sum_v x_v = 0$.

## References

* A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. École Norm. Sup. (4) **7**
  (1974), 235–272.
* A. Borel, *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zeta aux points entiers*, Ann.
  Sci. École Norm. Sup. (4) **10** (1977), 215–240, Theorems 9.5 and 11.1.
* D. Quillen, *Finite generation of the groups $K_i$ of rings of algebraic integers*, Lecture Notes
  in Math., vol. 341, Springer, 1973, 179–198.
-/

public section
noncomputable section
open scoped BigOperators
open NumberField

namespace PaperLib.NumberTheory.Iwasawa.BorelRegulatorVolume.RegulatorLatticeRank

/-! ### 1. Archimedean Infinite Places and Signature Arithmetic of Number Fields -/

/-- Number $r_1(F)$ of real infinite places of a number field $F$
(`\label{def:brv-rlr-places}`). -/
@[expose] def realPlaceCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrRealPlaces F

/-- Number $r_2(F)$ of conjugate pairs of complex infinite places of a number field $F$
(`\label{def:brv-rlr-places}`). -/
@[expose] def complexPlaceCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrComplexPlaces F

/-- Total number $r_1(F) + r_2(F)$ of archimedean places of a number field $F$
(`\label{def:brv-rlr-places}`). -/
@[expose] def infinitePlaceCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  realPlaceCount F + complexPlaceCount F

/-- Cardinality $|V_\infty(F)| = r_1(F) + r_2(F)$ of Mathlib's `InfinitePlace F`
(`\label{thm:brv-rlr-places}`). -/
theorem card_infinitePlace_eq_infinitePlaceCount (F : Type*) [Field F] [NumberField F] :
    Fintype.card (NumberField.InfinitePlace F) = infinitePlaceCount F := by
  unfold infinitePlaceCount realPlaceCount complexPlaceCount
  exact NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F

/-- Degree identity $r_1(F) + 2 r_2(F) = [F : \mathbb{Q}]$ (`\label{thm:brv-rlr-places}`). -/
theorem realPlaceCount_add_two_mul_complexPlaceCount (F : Type*) [Field F] [NumberField F] :
    realPlaceCount F + 2 * complexPlaceCount F = Module.finrank ℚ F :=
  NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F

/-- Every number field $F$ has at least one infinite place: $1 \le r_1(F) + r_2(F)$
(`\label{thm:brv-rlr-places}`). -/
theorem one_le_infinitePlaceCount (F : Type*) [Field F] [NumberField F] :
    1 ≤ infinitePlaceCount F := by
  have hdeg := realPlaceCount_add_two_mul_complexPlaceCount F
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  dsimp only [infinitePlaceCount]
  omega

/-- Agreement of `infinitePlaceCount F - 1` with Mathlib's Dirichlet unit rank
`NumberField.Units.rank F` (`\label{thm:brv-rlr-places}`). -/
theorem unitsRank_eq_infinitePlaceCount_sub_one (F : Type*) [Field F] [NumberField F] :
    NumberField.Units.rank F = infinitePlaceCount F - 1 := by
  change Fintype.card (NumberField.InfinitePlace F) - 1 = infinitePlaceCount F - 1
  rw [card_infinitePlace_eq_infinitePlaceCount]

/-- Rational real-place count $r_1(\mathbb{Q}) = 1$ (`\label{thm:brv-rlr-places}`). -/
@[simp] theorem realPlaceCount_rat : realPlaceCount ℚ = 1 :=
  NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

/-- Rational complex-place count $r_2(\mathbb{Q}) = 0$ (`\label{thm:brv-rlr-places}`). -/
@[simp] theorem complexPlaceCount_rat : complexPlaceCount ℚ = 0 :=
  NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- Rational total infinite-place count $r_1(\mathbb{Q}) + r_2(\mathbb{Q}) = 1$
(`\label{thm:brv-rlr-places}`). -/
@[simp] theorem infinitePlaceCount_rat : infinitePlaceCount ℚ = 1 := by
  rw [infinitePlaceCount, realPlaceCount_rat, complexPlaceCount_rat]

/-- Totally real number fields satisfy $r_2(F) = 0$ and $r_1(F) = [F : \mathbb{Q}]$
(`\label{thm:brv-rlr-places}`). -/
theorem placeCounts_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    complexPlaceCount F = 0 ∧ realPlaceCount F = Module.finrank ℚ F :=
  ⟨NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F,
    (NumberField.IsTotallyReal.finrank F).symm⟩

/-- Totally imaginary number fields ($r_1(F) = 0$) have even degree $[F : \mathbb{Q}] = 2 r_2(F)$
and $r_\infty(F) = r_2(F)$ (`\label{thm:brv-rlr-places}`). -/
theorem placeCounts_of_realPlaceCount_zero {F : Type*} [Field F] [NumberField F]
    (hr1 : realPlaceCount F = 0) :
    2 * complexPlaceCount F = Module.finrank ℚ F ∧ infinitePlaceCount F = complexPlaceCount F := by
  have hdeg := realPlaceCount_add_two_mul_complexPlaceCount F
  rw [hr1, zero_add] at hdeg
  exact ⟨hdeg, by simp [infinitePlaceCount, hr1]⟩

/-! ### 2. Linear Involutions $\tau^2 = \mathrm{id}$ and Archimedean Conjugation Parity -/

/-- Predicate asserting that an endomorphism $\tau : V \to_K V$ is a linear involution
$\tau(\tau(v)) = v$ (`\label{def:brv-rlr-involution}`). -/
@[expose] def IsLinearInvolution {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) : Prop :=
  ∀ v : V, τ (τ v) = v

/-- Plus eigenspace $V^+ = \ker(\tau - \mathrm{id}) = \{v \in V \mid \tau(v) = v\}$ of a linear map
(`\label{def:brv-rlr-involution}`). -/
@[expose] def involutionPlusSubspace {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) : Submodule K V :=
  LinearMap.ker (τ - LinearMap.id)

/-- Minus eigenspace $V^- = \ker(\tau + \mathrm{id}) = \{v \in V \mid \tau(v) = -v\}$ of a linear
map (`\label{def:brv-rlr-involution}`). -/
@[expose] def involutionMinusSubspace {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) : Submodule K V :=
  LinearMap.ker (τ + LinearMap.id)

/-- Alternating $(-1)^m$-twisted eigenspace $V^{(-1)^m} = \ker(\tau - (-1)^m \mathrm{id})$
(`\label{def:brv-rlr-involution}`). -/
@[expose] def involutionParitySubspace {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) (m : ℕ) : Submodule K V :=
  LinearMap.ker (τ - ((-1 : K) ^ m) • LinearMap.id)

/-- Membership in `involutionPlusSubspace τ` is equivalent to $\tau(v) = v$
(`\label{thm:brv-rlr-involution}`). -/
@[simp] theorem mem_involutionPlusSubspace_iff {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (τ : V →ₗ[K] V) (v : V) :
    v ∈ involutionPlusSubspace τ ↔ τ v = v := by
  rw [involutionPlusSubspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

/-- Membership in `involutionMinusSubspace τ` is equivalent to $\tau(v) = -v$
(`\label{thm:brv-rlr-involution}`). -/
@[simp] theorem mem_involutionMinusSubspace_iff {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (τ : V →ₗ[K] V) (v : V) :
    v ∈ involutionMinusSubspace τ ↔ τ v = -v := by
  rw [involutionMinusSubspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Even parity exponent $m$ identifies `involutionParitySubspace τ m = involutionPlusSubspace τ`
(`\label{thm:brv-rlr-involution}`). -/
theorem involutionParitySubspace_of_even {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) {m : ℕ} (hm : Even m) :
    involutionParitySubspace τ m = involutionPlusSubspace τ := by
  rw [involutionParitySubspace, hm.neg_one_pow, one_smul]
  rfl

/-- Odd parity exponent $m$ identifies `involutionParitySubspace τ m = involutionMinusSubspace τ`
(`\label{thm:brv-rlr-involution}`). -/
theorem involutionParitySubspace_of_odd {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (τ : V →ₗ[K] V) {m : ℕ} (hm : Odd m) :
    involutionParitySubspace τ m = involutionMinusSubspace τ := by
  rw [involutionParitySubspace, hm.neg_one_pow, neg_one_smul, sub_neg_eq_add]
  rfl

/-- Exact $2$-periodicity $V^{(-1)^{m+2}} = V^{(-1)^m}$ of twisted involution eigenspaces
(`\label{thm:brv-rlr-involution}`). -/
@[simp] theorem involutionParitySubspace_periodic_two {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (τ : V →ₗ[K] V) (m : ℕ) :
    involutionParitySubspace τ (m + 2) = involutionParitySubspace τ m := by
  rw [involutionParitySubspace, involutionParitySubspace, pow_add, neg_one_sq, mul_one]

/-- Direct-sum eigenspace decomposition $V = V^+ \oplus V^-$ for any real linear involution
$\tau^2 = \mathrm{id}$ (`\label{thm:brv-rlr-involution}`). -/
theorem isCompl_involutionPlus_minus {V : Type*} [AddCommGroup V] [Module ℝ V]
    {τ : V →ₗ[ℝ] V} (hτ : IsLinearInvolution τ) :
    IsCompl (involutionPlusSubspace τ) (involutionMinusSubspace τ) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_involutionPlusSubspace_iff, mem_involutionMinusSubspace_iff] at hv
    rcases hv with ⟨hP, hM⟩
    rw [Submodule.mem_bot]
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      calc v + v = τ v + v := by rw [hP]
        _ = -v + v := by rw [hM]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [eq_top_iff]
    intro v _
    let vp : V := (2⁻¹ : ℝ) • (v + τ v)
    let vm : V := (2⁻¹ : ℝ) • (v - τ v)
    have hvp : vp ∈ involutionPlusSubspace τ := by
      rw [mem_involutionPlusSubspace_iff]
      dsimp only [vp]
      rw [map_smul, map_add, hτ v, add_comm]
    have hvm : vm ∈ involutionMinusSubspace τ := by
      rw [mem_involutionMinusSubspace_iff]
      dsimp only [vm]
      rw [map_smul, map_sub, hτ v, ← smul_neg, neg_sub]
    have hsum : vp + vm = v := by
      dsimp only [vp, vm]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]
      norm_num
    rw [← hsum]
    exact Submodule.add_mem_sup hvp hvm

/-- **Involution Eigenspace Dimension Sum Identity**: for any linear involution $\tau^2 =
\mathrm{id}$ on a finite-dimensional real vector space $V$,
$\dim_{\mathbb{R}} V^+ + \dim_{\mathbb{R}} V^- = \dim_{\mathbb{R}} V$, and consecutive parity
eigenspaces sum to $\dim_{\mathbb{R}} V$ (`\label{thm:brv-rlr-involution}`). -/
theorem finrank_involutionPlus_add_minus {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {τ : V →ₗ[ℝ] V} (hτ : IsLinearInvolution τ) (m : ℕ) :
    Module.finrank ℝ ↥(involutionPlusSubspace τ) +
        Module.finrank ℝ ↥(involutionMinusSubspace τ) = Module.finrank ℝ V ∧
      Module.finrank ℝ ↥(involutionParitySubspace τ m) +
        Module.finrank ℝ ↥(involutionParitySubspace τ (m + 1)) = Module.finrank ℝ V := by
  have hsum := (Submodule.finrank_sup_add_finrank_inf_eq
    (involutionPlusSubspace τ) (involutionMinusSubspace τ)).symm
  have hcompl := isCompl_involutionPlus_minus hτ
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  refine ⟨hsum, ?_⟩
  rcases Nat.even_or_odd m with hm | hm
  · have hm1 : Odd (m + 1) := hm.add_one
    rw [involutionParitySubspace_of_even τ hm, involutionParitySubspace_of_odd τ hm1]
    exact hsum
  · have hm1 : Even (m + 1) := hm.add_one
    rw [involutionParitySubspace_of_odd τ hm, involutionParitySubspace_of_even τ hm1, add_comm]
    exact hsum

/-- Genuine archimedean place vector space $F_\infty = \mathbb{R}^{r_1(F)} \times
\mathbb{C}^{r_2(F)}$ indexed by Mathlib's real and complex `InfinitePlace F` subtypes
(`\label{def:brv-rlr-involution}`). -/
abbrev ArchimedeanPlaceSpace (F : Type*) [Field F] : Type _ :=
  ({w : NumberField.InfinitePlace F // w.IsReal} → ℝ) ×
    ({w : NumberField.InfinitePlace F // w.IsComplex} → ℂ)

/-- Archimedean complex-conjugation involution $\tau_\infty : F_\infty \to_{\mathbb{R}} F_\infty$
acting trivially at real places and by `star` at complex places
(`\label{def:brv-rlr-involution}`). -/
@[expose] def archimedeanConjInvolution (F : Type*) [Field F] :
    ArchimedeanPlaceSpace F →ₗ[ℝ] ArchimedeanPlaceSpace F where
  toFun x := (x.1, fun w ↦ star (x.2 w))
  map_add' x y := Prod.ext rfl (funext fun w ↦ star_add (x.2 w) (y.2 w))
  map_smul' c x := Prod.ext rfl (funext fun w ↦ by
    change star (c • x.2 w) = c • star (x.2 w)
    rw [Complex.real_smul, Complex.real_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal])

/-- `archimedeanConjInvolution F` is an $\mathbb{R}$-linear involution
(`\label{thm:brv-rlr-involution}`). -/
theorem isLinearInvolution_archimedeanConjInvolution (F : Type*) [Field F] :
    IsLinearInvolution (archimedeanConjInvolution F) := fun x ↦
  Prod.ext rfl (funext fun w ↦ star_star (x.2 w))

/-- Canonical $\mathbb{R}$-linear isomorphism identifying the $+1$ conjugation eigenspace
$F_\infty^+$ with $\mathbb{R}^{r_1(F)} \times \mathbb{R}^{r_2(F)}$
(`\label{def:brv-rlr-involution}`). -/
@[expose] def archimedeanPlusEquiv (F : Type*) [Field F] :
    ↥(involutionPlusSubspace (archimedeanConjInvolution F)) ≃ₗ[ℝ]
      (({w : NumberField.InfinitePlace F // w.IsReal} → ℝ) ×
        ({w : NumberField.InfinitePlace F // w.IsComplex} → ℝ)) where
  toFun x := (x.1.1, fun w ↦ (x.1.2 w).re)
  invFun y := ⟨(y.1, fun w ↦ (y.2 w : ℂ)), by
    rw [mem_involutionPlusSubspace_iff]
    exact Prod.ext rfl (funext fun w ↦ Complex.conj_ofReal (y.2 w))⟩
  left_inv x := by
    have hx := (mem_involutionPlusSubspace_iff _ x.1).mp x.2
    ext1
    refine Prod.ext rfl (funext fun w ↦ ?_)
    have hw : star (x.1.2 w) = x.1.2 w := congrFun (congrArg Prod.snd hx) w
    have him : (x.1.2 w).im = 0 := by
      have h := congrArg Complex.im hw
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext
    · simp
    · simp [him]
  right_inv y := Prod.ext rfl (funext fun w ↦ Complex.ofReal_re (y.2 w))
  map_add' _ _ := rfl
  map_smul' c x := Prod.ext rfl (funext fun w ↦ by
    change ((c : ℂ) * x.1.2 w).re = c * (x.1.2 w).re
    simp [Complex.mul_re])

/-- Canonical $\mathbb{R}$-linear isomorphism identifying the $-1$ conjugation eigenspace
$F_\infty^-$ with $(i\mathbb{R})^{r_2(F)} \simeq \mathbb{R}^{r_2(F)}$
(`\label{def:brv-rlr-involution}`). -/
@[expose] def archimedeanMinusEquiv (F : Type*) [Field F] :
    ↥(involutionMinusSubspace (archimedeanConjInvolution F)) ≃ₗ[ℝ]
      ({w : NumberField.InfinitePlace F // w.IsComplex} → ℝ) where
  toFun x w := (x.1.2 w).im
  invFun g := ⟨(0, fun w ↦ ⟨0, g w⟩), by
    rw [mem_involutionMinusSubspace_iff]
    refine Prod.ext ?_ (funext fun w ↦ ?_)
    · change (0 : {w : NumberField.InfinitePlace F // w.IsReal} → ℝ) = -0
      exact neg_zero.symm
    · change star (⟨0, g w⟩ : ℂ) = -(⟨0, g w⟩ : ℂ)
      apply Complex.ext <;> simp⟩
  left_inv x := by
    have hx := (mem_involutionMinusSubspace_iff _ x.1).mp x.2
    ext1
    refine Prod.ext ?_ (funext fun w ↦ ?_)
    · have h1 : x.1.1 = -x.1.1 := congrArg Prod.fst hx
      ext w
      have hw := congrFun h1 w
      simp only [Pi.neg_apply] at hw
      change (0 : ℝ) = x.1.1 w
      linarith
    · have hw : star (x.1.2 w) = -(x.1.2 w) := congrFun (congrArg Prod.snd hx) w
      have hre : (x.1.2 w).re = 0 := by
        have h := congrArg Complex.re hw
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
        linarith
      apply Complex.ext
      · exact hre.symm
      · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := funext fun w ↦ by
    change ((c : ℂ) * x.1.2 w).im = c * (x.1.2 w).im
    simp [Complex.mul_im]

/-- **Archimedean Conjugation Eigenspace Rank Theorem**:
on $F_\infty = \mathbb{R}^{r_1(F)} \times \mathbb{C}^{r_2(F)}$,
$\dim_{\mathbb{R}} F_\infty^+ = r_1(F) + r_2(F)$, $\dim_{\mathbb{R}} F_\infty^- = r_2(F)$, and
$\dim_{\mathbb{R}} F_\infty = [F : \mathbb{Q}]$, so the $(-1)^m$-twisted parity eigenspace has
dimension $r_1(F) + r_2(F)$ in odd alternating weights ($m$ even, exceeding Dirichlet's unit rank
by $1$) and $r_2(F)$ in even alternating weights ($m$ odd, vanishing when $F$ is totally real)
(`\label{thm:brv-rlr-involution}`). -/
theorem finrank_archimedeanParitySubspaces (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution F)) =
        realPlaceCount F + complexPlaceCount F ∧
      Module.finrank ℝ ↥(involutionMinusSubspace (archimedeanConjInvolution F)) =
        complexPlaceCount F ∧
      Module.finrank ℝ (ArchimedeanPlaceSpace F) = Module.finrank ℚ F ∧
      Module.finrank ℝ ↥(involutionParitySubspace (archimedeanConjInvolution F) (2 * m)) =
        realPlaceCount F + complexPlaceCount F ∧
      Module.finrank ℝ ↥(involutionParitySubspace (archimedeanConjInvolution F) (2 * m + 1)) =
        complexPlaceCount F ∧
      NumberField.Units.rank F + 1 =
        Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution F)) := by
  have hplus : Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution F)) =
      realPlaceCount F + complexPlaceCount F := by
    classical
    rw [LinearEquiv.finrank_eq (archimedeanPlusEquiv F), Module.finrank_prod,
      Module.finrank_pi (R := ℝ), Module.finrank_pi (R := ℝ)]
    unfold realPlaceCount complexPlaceCount NumberField.InfinitePlace.nrRealPlaces
      NumberField.InfinitePlace.nrComplexPlaces
    exact congrArg₂ (· + ·) (Fintype.card_congr (Equiv.refl _))
      (Fintype.card_congr (Equiv.refl _))
  have hminus : Module.finrank ℝ ↥(involutionMinusSubspace (archimedeanConjInvolution F)) =
      complexPlaceCount F := by
    classical
    rw [LinearEquiv.finrank_eq (archimedeanMinusEquiv F), Module.finrank_pi (R := ℝ)]
    unfold complexPlaceCount NumberField.InfinitePlace.nrComplexPlaces
    exact Fintype.card_congr (Equiv.refl _)
  have htot : Module.finrank ℝ (ArchimedeanPlaceSpace F) = Module.finrank ℚ F := by
    have hsum := (finrank_involutionPlus_add_minus
      (isLinearInvolution_archimedeanConjInvolution F) 0).1
    rw [hplus, hminus] at hsum
    have hdeg := realPlaceCount_add_two_mul_complexPlaceCount F
    omega
  have hev : Module.finrank ℝ ↥(involutionParitySubspace (archimedeanConjInvolution F) (2 * m)) =
      realPlaceCount F + complexPlaceCount F := by
    rw [involutionParitySubspace_of_even _ ⟨m, by ring⟩, hplus]
  have hodd : Module.finrank ℝ
      ↥(involutionParitySubspace (archimedeanConjInvolution F) (2 * m + 1)) =
      complexPlaceCount F := by
    rw [involutionParitySubspace_of_odd _ ⟨m, rfl⟩, hminus]
  have hunit : NumberField.Units.rank F + 1 =
      Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution F)) := by
    have hpos := one_le_infinitePlaceCount F
    rw [unitsRank_eq_infinitePlaceCount_sub_one, hplus]
    dsimp only [infinitePlaceCount] at hpos ⊢
    omega
  exact ⟨hplus, hminus, htot, hev, hodd, hunit⟩

/-- For any totally real number field $F$, the $-1$ conjugation eigenspace $F_\infty^-$ vanishes
identically (`= ⊥`) (`\label{thm:brv-rlr-involution}`). -/
theorem archimedeanMinusSubspace_eq_bot_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    involutionMinusSubspace (archimedeanConjInvolution F) = ⊥ := by
  have h0 : Module.finrank ℝ ↥(involutionMinusSubspace (archimedeanConjInvolution F)) = 0 := by
    rw [(finrank_archimedeanParitySubspaces F 0).2.1, (placeCounts_of_isTotallyReal F).1]
  exact Submodule.finrank_eq_zero.mp h0

/-! ### 3. Full-Rank Euclidean Lattices and Finite-Index Sublattice Determinant Scaling -/

/-- Ordered $r$-frame $B = (v_0, \dots, v_{r-1})$ of candidate lattice basis vectors in
$\mathbb{R}^r$ (`\label{def:brv-rlr-lattice}`). -/
@[ext] structure FullRankLatticeBasis (r : ℕ) where
  /-- Generator $v_j \in \mathbb{R}^r$ indexed by $j \in \mathrm{Fin}\, r$. -/
  gen : Fin r → (Fin r → ℝ)

/-- Row-generator $r \times r$ real matrix $M_B = (v_i(c))_{i, c}$ attached to a lattice frame $B$
(`\label{def:brv-rlr-lattice}`). -/
@[expose] def latticeBasisMatrix {r : ℕ} (B : FullRankLatticeBasis r) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i c ↦ B.gen i c

/-- Signed determinant $\det(M_B)$ of a lattice frame $B$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def latticeSignedDet {r : ℕ} (B : FullRankLatticeBasis r) : ℝ :=
  Matrix.det (latticeBasisMatrix B)

/-- Euclidean covolume $\mathrm{covol}(B) = |\det(M_B)| \ge 0$ of a lattice frame $B$
(`\label{def:brv-rlr-lattice}`). -/
@[expose] def latticeCovolume {r : ℕ} (B : FullRankLatticeBasis r) : ℝ :=
  |latticeSignedDet B|

/-- Integral linear combination homomorphism $\mathbb{Z}^r \to_+ \mathbb{R}^r$ sending
$c \mapsto \sum_{i : \mathrm{Fin}\, r} c_i v_i$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def latticeZComb {r : ℕ} (B : FullRankLatticeBasis r) :
    (Fin r → ℤ) →+ (Fin r → ℝ) where
  toFun c k := ∑ i : Fin r, (c i : ℝ) * B.gen i k
  map_zero' := funext fun _ ↦ by
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  map_add' a b := funext fun _ ↦ by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Discrete additive subgroup $\Lambda_B = \mathrm{im}(\mathrm{latticeZComb}\, B) \le \mathbb{R}^r$
generated over $\mathbb{Z}$ by $B$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def latticeZSubgroup {r : ℕ} (B : FullRankLatticeBasis r) :
    AddSubgroup (Fin r → ℝ) :=
  (latticeZComb B).range

/-- Full-rank nondegeneracy predicate $\det(M_B) \ne 0$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def IsFullRankDiscreteLattice {r : ℕ} (B : FullRankLatticeBasis r) : Prop :=
  latticeSignedDet B ≠ 0

/-- Adjugate-normalized $\ell^\infty$ discrete isolation radius $\varepsilon(B) > 0$ separating
nonzero lattice points of $\Lambda_B$ from $0 \in \mathbb{R}^r$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def latticeIsolationRadius {r : ℕ} (B : FullRankLatticeBasis r) : ℝ :=
  latticeCovolume B /
    (1 + ∑ k : Fin r, ∑ i : Fin r, |(latticeBasisMatrix B).adjugate k i|)

/-- Canonical empty $0$-dimensional lattice frame in $\mathbb{R}^0$
(`\label{def:brv-rlr-lattice}`). -/
@[expose] def emptyLatticeBasis : FullRankLatticeBasis 0 where
  gen := Fin.elim0

/-- Rank-$1$ lattice frame in $\mathbb{R}^1$ generated by scalar $s \in \mathbb{R}$
(`\label{def:brv-rlr-lattice}`). -/
@[expose] def scalarLatticeBasis (s : ℝ) : FullRankLatticeBasis 1 where
  gen _ _ := s

/-- Diagonal $r$-dimensional lattice frame with diagonal entries
$w : \mathrm{Fin}\, r \to \mathbb{R}$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def diagonalLatticeBasis {r : ℕ} (w : Fin r → ℝ) : FullRankLatticeBasis r where
  gen i c := if i = c then w i else 0

/-- Explicit $2 \times 2$ lattice frame $\begin{pmatrix} a & b \\ c & e \end{pmatrix}$ in
$\mathbb{R}^2$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def twoByTwoLatticeBasis (a b c e : ℝ) : FullRankLatticeBasis 2 where
  gen i k :=
    if i = 0 then (if k = 0 then a else b)
    else (if k = 0 then c else e)

/-- Integral matrix transformation $M \cdot B$ of a lattice frame $B$ by
$M \in \mathrm{M}_r(\mathbb{Z})$ (`\label{def:brv-rlr-lattice}`). -/
@[expose] def reindexedLatticeBasis {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (B : FullRankLatticeBasis r) : FullRankLatticeBasis r where
  gen i k := ∑ j : Fin r, (M i j : ℝ) * B.gen j k

/-- In dimension $r = 0$, every frame has $\mathrm{covol}(B) = 1$ and satisfies
`IsFullRankDiscreteLattice` (`\label{thm:brv-rlr-lattice}`). -/
theorem latticeCovolume_zero_dim (B : FullRankLatticeBasis 0) :
    latticeCovolume B = 1 ∧ IsFullRankDiscreteLattice B := by
  have hdet : latticeSignedDet B = 1 := Matrix.det_isEmpty
  exact ⟨by rw [latticeCovolume, hdet, abs_one], fun h0 ↦ one_ne_zero (hdet.symm.trans h0)⟩

/-- Strict positivity criterion $0 < \mathrm{covol}(B) \iff \det(M_B) \ne 0$
(`\label{thm:brv-rlr-lattice}`). -/
theorem latticeCovolume_pos_iff {r : ℕ} (B : FullRankLatticeBasis r) :
    0 < latticeCovolume B ↔ IsFullRankDiscreteLattice B :=
  abs_pos

/-- Rank-$1$ covolume $\mathrm{covol}(\mathrm{scalarLatticeBasis}\, s) = |s|$
(`\label{thm:brv-rlr-lattice}`). -/
@[simp] theorem latticeCovolume_scalar (s : ℝ) :
    latticeCovolume (scalarLatticeBasis s) = |s| :=
  congrArg abs (Matrix.det_unique (latticeBasisMatrix (scalarLatticeBasis s)))

/-- Diagonal covolume $\mathrm{covol}(\mathrm{diagonalLatticeBasis}\, w) = \prod_i |w_i|$
(`\label{thm:brv-rlr-lattice}`). -/
theorem latticeCovolume_diagonal {r : ℕ} (w : Fin r → ℝ) :
    latticeCovolume (diagonalLatticeBasis w) = ∏ i : Fin r, |w i| := by
  have hmat : latticeBasisMatrix (diagonalLatticeBasis w) = Matrix.diagonal w :=
    Matrix.ext fun _ _ ↦ rfl
  rw [latticeCovolume, latticeSignedDet, hmat, Matrix.det_diagonal, Finset.abs_prod]

/-- Explicit $2 \times 2$ covolume $\mathrm{covol}\begin{pmatrix} a & b \\ c & e \end{pmatrix} =
|a e - b c|$ (`\label{thm:brv-rlr-lattice}`). -/
theorem latticeCovolume_twoByTwo (a b c e : ℝ) :
    latticeCovolume (twoByTwoLatticeBasis a b c e) = |a * e - b * c| :=
  congrArg abs (Matrix.det_fin_two (latticeBasisMatrix (twoByTwoLatticeBasis a b c e)))

private theorem adjugate_inversion_coord {r : ℕ} (B : FullRankLatticeBasis r)
    (c : Fin r → ℤ) (j : Fin r) :
    (∑ k : Fin r, latticeZComb B c k * (latticeBasisMatrix B).adjugate k j) =
      latticeSignedDet B * (c j : ℝ) := by
  let M := latticeBasisMatrix B
  let v : Fin r → ℝ := fun i ↦ (c i : ℝ)
  calc (∑ k : Fin r, latticeZComb B c k * M.adjugate k j)
      = Matrix.vecMul (Matrix.vecMul v M) M.adjugate j := rfl
    _ = Matrix.vecMul v (M * M.adjugate) j := by rw [Matrix.vecMul_vecMul]
    _ = Matrix.vecMul v (M.det • (1 : Matrix (Fin r) (Fin r) ℝ)) j := by rw [Matrix.mul_adjugate]
    _ = M.det * v j := by
        change (∑ i : Fin r, v i * (M.det * if i = j then (1 : ℝ) else 0)) = M.det * v j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    _ = latticeSignedDet B * (c j : ℝ) := rfl

/-- **$\mathbb{Z}$-Linear Independence of a Full-Rank Lattice Frame**: when $\det(M_B) \ne 0$,
`latticeZComb B` is injective (`\label{thm:brv-rlr-lattice}`). -/
theorem latticeZComb_injective {r : ℕ} {B : FullRankLatticeBasis r}
    (hB : IsFullRankDiscreteLattice B) :
    Function.Injective (latticeZComb B) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext j
  have hadj := adjugate_inversion_coord B c j
  simp only [hc, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hadj
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hadj.symm).resolve_left hB)

/-- **Constructive Discrete Isolation of $\Lambda_B \subset \mathbb{R}^r$**: when $\det(M_B) \ne 0$,
`0 < latticeIsolationRadius B` and every nonzero $c \in \mathbb{Z}^r$ has a coordinate $k$ with
$\varepsilon(B) \le |(\mathrm{latticeZComb}\, B\, c)_k|$ (`\label{thm:brv-rlr-lattice}`). -/
theorem lattice_discrete_isolation {r : ℕ} {B : FullRankLatticeBasis r}
    (hB : IsFullRankDiscreteLattice B) :
    0 < latticeIsolationRadius B ∧
      ∀ c : Fin r → ℤ, c ≠ 0 → ∃ k : Fin r, latticeIsolationRadius B ≤ |latticeZComb B c k| := by
  have hcov_pos : 0 < latticeCovolume B := (latticeCovolume_pos_iff B).mpr hB
  set A := (latticeBasisMatrix B).adjugate
  set S : ℝ := 1 + ∑ k : Fin r, ∑ i : Fin r, |A k i|
  have hsum_nonneg : 0 ≤ ∑ k : Fin r, ∑ i : Fin r, |A k i| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_pos : 0 < S := by linarith
  have hrad_pos : 0 < latticeIsolationRadius B := div_pos hcov_pos hS_pos
  refine ⟨hrad_pos, fun c hc_ne ↦ ?_⟩
  obtain ⟨j, hcj⟩ : ∃ j : Fin r, c j ≠ 0 := Function.ne_iff.mp hc_ne
  by_contra hsmall
  push Not at hsmall
  have hcj_ge1 : (1 : ℝ) ≤ |(c j : ℝ)| := by exact_mod_cast Int.one_le_abs hcj
  have hcov_le : latticeCovolume B ≤ |latticeSignedDet B * (c j : ℝ)| := by
    rw [abs_mul, ← latticeCovolume]
    nlinarith
  have htri : |latticeSignedDet B * (c j : ℝ)| ≤
      ∑ k : Fin r, |latticeZComb B c k| * |A k j| := by
    rw [← adjugate_inversion_coord B c j]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ le_of_eq (abs_mul _ _))
  have hcol_le : ∀ k : Fin r, |A k j| ≤ ∑ i : Fin r, |A k i| := fun k ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (A k i)) (Finset.mem_univ j)
  have hterm_le : ∀ k : Fin r,
      |latticeZComb B c k| * |A k j| ≤ latticeIsolationRadius B * ∑ i : Fin r, |A k i| := fun k ↦
    le_trans (mul_le_mul_of_nonneg_right (le_of_lt (hsmall k)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hcol_le k) (le_of_lt hrad_pos))
  have hsum_le : (∑ k : Fin r, |latticeZComb B c k| * |A k j|) ≤
      latticeIsolationRadius B * ∑ k : Fin r, ∑ i : Fin r, |A k i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hterm_le k
  have hsum_lt_S : (∑ k : Fin r, ∑ i : Fin r, |A k i|) < S := by
    dsimp only [S]
    linarith
  have _hstrict := mul_lt_mul_of_pos_left hsum_lt_S hrad_pos
  have hcancel : latticeIsolationRadius B * S = latticeCovolume B :=
    div_mul_cancel₀ (latticeCovolume B) (ne_of_gt hS_pos)
  linarith

/-- Distinct lattice vectors $y_1 \ne y_2$ in $\Lambda_B$ are uniformly separated in $\ell^\infty$
by at least `latticeIsolationRadius B > 0` (`\label{thm:brv-rlr-lattice}`). -/
theorem lattice_pairwise_discrete_separation {r : ℕ} {B : FullRankLatticeBasis r}
    (hB : IsFullRankDiscreteLattice B) {y₁ y₂ : Fin r → ℝ}
    (hy₁ : y₁ ∈ latticeZSubgroup B) (hy₂ : y₂ ∈ latticeZSubgroup B) (hne : y₁ ≠ y₂) :
    ∃ k : Fin r, latticeIsolationRadius B ≤ |y₁ k - y₂ k| := by
  rcases hy₁ with ⟨c₁, rfl⟩
  rcases hy₂ with ⟨c₂, rfl⟩
  have hc_ne : c₁ - c₂ ≠ 0 := fun h0 ↦ hne (congrArg (latticeZComb B) (sub_eq_zero.mp h0))
  obtain ⟨k, hk⟩ := (lattice_discrete_isolation hB).2 (c₁ - c₂) hc_ne
  refine ⟨k, ?_⟩
  rwa [map_sub, Pi.sub_apply] at hk

/-- **Column Matrix Determinant Index Scaling**: for any real frame matrix
$B \in \mathrm{M}_r(\mathbb{R})$ and integer transition matrix $M \in \mathrm{M}_r(\mathbb{Z})$,
$|\det(B \cdot M)| = |\det B| \cdot |\det M| = |\det B| \cdot |\det M|_{\mathbb{N}}$
(`\label{thm:brv-rlr-sublattice}`). -/
theorem abs_det_mul_intMatrix {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin r) ℤ) :
    |Matrix.det (B * M.map (algebraMap ℤ ℝ))| = |Matrix.det B| * |(M.det : ℝ)| ∧
      |Matrix.det (B * M.map (algebraMap ℤ ℝ))| = |Matrix.det B| * (M.det.natAbs : ℝ) := by
  have hmap : M.map (algebraMap ℤ ℝ) = (algebraMap ℤ ℝ).mapMatrix M := rfl
  have hdet : Matrix.det (B * M.map (algebraMap ℤ ℝ)) = Matrix.det B * (M.det : ℝ) := by
    rw [Matrix.det_mul, hmap, ← RingHom.map_det (algebraMap ℤ ℝ) M, eq_intCast]
  have habs : |(M.det : ℝ)| = (M.det.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hdet, abs_mul]
  exact ⟨rfl, by rw [habs]⟩

/-- Determinant scaling $\mathrm{covol}(M \cdot B) = |\det M| \cdot \mathrm{covol}(B)$ under an
integral matrix $M \in \mathrm{M}_r(\mathbb{Z})$ (`\label{thm:brv-rlr-sublattice}`). -/
theorem latticeCovolume_reindexed {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (B : FullRankLatticeBasis r) :
    latticeCovolume (reindexedLatticeBasis M B) = |(M.det : ℝ)| * latticeCovolume B := by
  have hmat : latticeBasisMatrix (reindexedLatticeBasis M B) =
      (Int.castRingHom ℝ).mapMatrix M * latticeBasisMatrix B := by
    ext i k
    simp only [latticeBasisMatrix, reindexedLatticeBasis, Matrix.mul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  have hdet : latticeSignedDet (reindexedLatticeBasis M B) = (M.det : ℝ) * latticeSignedDet B := by
    rw [latticeSignedDet, hmat, Matrix.det_mul, ← RingHom.map_det (Int.castRingHom ℝ) M,
      Int.coe_castRingHom, latticeSignedDet]
  rw [latticeCovolume, hdet, abs_mul, latticeCovolume]

private theorem latticeZComb_reindexed {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (B : FullRankLatticeBasis r) (c : Fin r → ℤ) :
    latticeZComb (reindexedLatticeBasis M B) c = latticeZComb B (Matrix.vecMul c M) := by
  ext k
  change (∑ i : Fin r, (c i : ℝ) * ∑ j : Fin r, (M i j : ℝ) * B.gen j k) =
    ∑ j : Fin r, ((∑ i : Fin r, c i * M i j : ℤ) : ℝ) * B.gen j k
  simp only [Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Finite-Index Sublattice Inclusion, Covolume Index Scaling, and Adjugate Annihilation**:
for any full-rank lattice frame $B$ and nonsingular integer matrix $M \in \mathrm{M}_r(\mathbb{Z})$
with $\det M \ne 0$:
1. $\Lambda_{M \cdot B} \le \Lambda_B$ and $M \cdot B$ is again a full-rank discrete lattice;
2. $\mathrm{covol}(M \cdot B) = |\det M|_{\mathbb{N}} \cdot \mathrm{covol}(B)$ and
   $\mathrm{covol}(M \cdot B) / \mathrm{covol}(B) = |\det M|_{\mathbb{N}} \ge 1$;
3. $|\det M|_{\mathbb{N}}$ annihilates the quotient $\Lambda_B / \Lambda_{M \cdot B}$, i.e.
   $|\det M|_{\mathbb{N}} \cdot y \in \Lambda_{M \cdot B}$ for all $y \in \Lambda_B$
   (`\label{thm:brv-rlr-sublattice}`). -/
theorem sublattice_inclusion_and_covolume_scaling {r : ℕ} {B : FullRankLatticeBasis r}
    (hB : IsFullRankDiscreteLattice B) {M : Matrix (Fin r) (Fin r) ℤ} (hM : M.det ≠ 0) :
    latticeZSubgroup (reindexedLatticeBasis M B) ≤ latticeZSubgroup B ∧
      IsFullRankDiscreteLattice (reindexedLatticeBasis M B) ∧
      1 ≤ M.det.natAbs ∧
      latticeCovolume (reindexedLatticeBasis M B) = (M.det.natAbs : ℝ) * latticeCovolume B ∧
      latticeCovolume (reindexedLatticeBasis M B) / latticeCovolume B = (M.det.natAbs : ℝ) ∧
      ∀ y ∈ latticeZSubgroup B,
        M.det.natAbs • y ∈ latticeZSubgroup (reindexedLatticeBasis M B) := by
  have hsub : latticeZSubgroup (reindexedLatticeBasis M B) ≤ latticeZSubgroup B := by
    rintro _ ⟨c, rfl⟩
    exact ⟨Matrix.vecMul c M, (latticeZComb_reindexed M B c).symm⟩
  have hnat_pos : 1 ≤ M.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hM)
  have habs_nat : |(M.det : ℝ)| = (M.det.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcov : latticeCovolume (reindexedLatticeBasis M B) =
      (M.det.natAbs : ℝ) * latticeCovolume B := by
    rw [latticeCovolume_reindexed, habs_nat]
  have hB_pos : 0 < latticeCovolume B := (latticeCovolume_pos_iff B).mpr hB
  have hM_pos : (0 : ℝ) < (M.det.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfull : IsFullRankDiscreteLattice (reindexedLatticeBasis M B) := by
    rw [← latticeCovolume_pos_iff, hcov]
    exact mul_pos hM_pos hB_pos
  have hdiv : latticeCovolume (reindexedLatticeBasis M B) / latticeCovolume B =
      (M.det.natAbs : ℝ) := by
    rw [hcov, mul_div_cancel_right₀ _ (ne_of_gt hB_pos)]
  refine ⟨hsub, hfull, hnat_pos, hcov, hdiv, ?_⟩
  rintro _ ⟨c, rfl⟩
  have hdet_comb : M.det • latticeZComb B c ∈ latticeZSubgroup (reindexedLatticeBasis M B) := by
    refine ⟨Matrix.vecMul c M.adjugate, ?_⟩
    rw [latticeZComb_reindexed, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul,
      Matrix.vecMul_one, map_zsmul]
  rcases Int.natAbs_eq M.det with hd | hd
  · have hcast : (M.det.natAbs : ℤ) = M.det := hd.symm
    rw [← natCast_zsmul, hcast]
    exact hdet_comb
  · have hcast : (M.det.natAbs : ℤ) = -M.det := by linarith
    rw [← natCast_zsmul, hcast, neg_smul]
    exact AddSubgroup.neg_mem _ hdet_comb

/-- **Commensurable Full-Rank Lattice Rational Covolume Ratio**: whenever two full-rank frames
$B_1, B_2$ share a common finite-index sublattice $M_1 \cdot B_1 = M_2 \cdot B_2$
($\det M_1 \ne 0$, $\det M_2 \ne 0$), their covolume ratio $\mathrm{covol}(B_1) /
\mathrm{covol}(B_2)$ equals the positive rational $|\det M_2|_{\mathbb{N}} /
|\det M_1|_{\mathbb{N}} \in \mathbb{Q}_{>0}$ (`\label{thm:brv-rlr-sublattice}`). -/
theorem commensurable_lattice_covolume_rat_ratio {r : ℕ} {B₁ B₂ : FullRankLatticeBasis r}
    (hB₁ : IsFullRankDiscreteLattice B₁) (hB₂ : IsFullRankDiscreteLattice B₂)
    {M₁ M₂ : Matrix (Fin r) (Fin r) ℤ} (hM₁ : M₁.det ≠ 0) (hM₂ : M₂.det ≠ 0)
    (hcomm : reindexedLatticeBasis M₁ B₁ = reindexedLatticeBasis M₂ B₂) :
    latticeCovolume B₁ / latticeCovolume B₂ =
        (((M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) : ℚ) : ℝ) ∧
      0 < (M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) := by
  have hs₁ := sublattice_inclusion_and_covolume_scaling hB₁ hM₁
  have hs₂ := sublattice_inclusion_and_covolume_scaling hB₂ hM₂
  have heq : (M₁.det.natAbs : ℝ) * latticeCovolume B₁ =
      (M₂.det.natAbs : ℝ) * latticeCovolume B₂ := by
    rw [← hs₁.2.2.2.1, ← hs₂.2.2.2.1, hcomm]
  have hB₂_ne : latticeCovolume B₂ ≠ 0 := ne_of_gt ((latticeCovolume_pos_iff B₂).mpr hB₂)
  have hM₁_ne : (M₁.det.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat_pos : 0 < (M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) :=
    div_pos (Nat.cast_pos.mpr hs₂.2.2.1) (Nat.cast_pos.mpr hs₁.2.2.1)
  refine ⟨?_, hrat_pos⟩
  push_cast
  rw [div_eq_div_iff hB₂_ne hM₁_ne]
  linarith

/-- **Unimodular Basis-Independence of Covolume**: whenever $\det U = \pm 1$,
$\mathrm{covol}(U \cdot B) = \mathrm{covol}(B)$ (`\label{thm:brv-rlr-sublattice}`). -/
theorem latticeCovolume_unimodular_invariant {r : ℕ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hU : U.det = 1 ∨ U.det = -1) (B : FullRankLatticeBasis r) :
    latticeCovolume (reindexedLatticeBasis U B) = latticeCovolume B := by
  rw [latticeCovolume_reindexed]
  rcases hU with h1 | hm1
  · rw [h1, Int.cast_one, abs_one, one_mul]
  · rw [hm1, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul]

/-- **Unimodular $\mathbb{Z}$-Span Invariance**: whenever $\det U = \pm 1$, $U \cdot B$ and $B$
generate the exact same discrete lattice subgroup $\Lambda_{U \cdot B} = \Lambda_B$
(`\label{thm:brv-rlr-sublattice}`). -/
theorem latticeZSubgroup_unimodular_invariant {r : ℕ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hU : U.det = 1 ∨ U.det = -1) (B : FullRankLatticeBasis r) :
    latticeZSubgroup (reindexedLatticeBasis U B) = latticeZSubgroup B := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact ⟨Matrix.vecMul c U, (latticeZComb_reindexed U B c).symm⟩
  · rintro _ ⟨c, rfl⟩
    let Uinv : Matrix (Fin r) (Fin r) ℤ := U.det • U.adjugate
    have hmul : Uinv * U = 1 := by
      dsimp only [Uinv]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
      rcases hU with h1 | hm1
      · rw [h1, one_mul, one_smul]
      · rw [hm1, show (-1 : ℤ) * -1 = 1 by norm_num, one_smul]
    refine ⟨Matrix.vecMul c Uinv, ?_⟩
    rw [latticeZComb_reindexed U B (Matrix.vecMul c Uinv), Matrix.vecMul_vecMul, hmul,
      Matrix.vecMul_one]

/-! ### 4. Ground Number Fields ($\mathbb{Q}$, $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{2})$) -/

/-- Gaussian rational number field $\mathbb{Q}(i) = \mathrm{CyclotomicField}\ 4\ \mathbb{Q}$ with
signature $(r_1, r_2) = (0, 1)$ (`\label{def:brv-rlr-ground}`). -/
@[expose] def GaussianField : Type :=
  CyclotomicField 4 ℚ

instance instFieldGaussianField : Field GaussianField :=
  CyclotomicField.instField 4 ℚ

instance instNumberFieldGaussianField : NumberField GaussianField :=
  CyclotomicField.instNumberField 4 ℚ

/-- Degree $[\mathbb{Q}(i) : \mathbb{Q}] = 2$, signature $(r_1, r_2) = (0, 1)$, and constant
archimedean conjugation parity eigenspace dimension $1$ across all parity exponents $m$
(`\label{prop:brv-rlr-ground}`). -/
theorem finrank_gaussianField :
    Module.finrank ℚ GaussianField = 2 ∧
      realPlaceCount GaussianField = 0 ∧
      complexPlaceCount GaussianField = 1 ∧
      ∀ m : ℕ, Module.finrank ℝ
        ↥(involutionParitySubspace (archimedeanConjInvolution GaussianField) m) = 1 := by
  have hdeg : Module.finrank ℚ GaussianField = 2 := by
    have instNe : NeZero (4 : ℕ) := ⟨by norm_num⟩
    have hCyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have hirr : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by norm_num)
    have hfr := @IsCyclotomicExtension.finrank 4 instNe ℚ (CyclotomicField 4 ℚ) _ _ _ _ hCyc hirr
    have htot : Nat.totient 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
      norm_num
    exact hfr.trans htot
  have hr1 : realPlaceCount GaussianField = 0 := by
    dsimp only [realPlaceCount, GaussianField]
    have hζ : IsPrimitiveRoot
        (@IsCyclotomicExtension.zeta 4 ⟨by norm_num⟩ ℚ (CyclotomicField 4 ℚ) _ _ _
          (CyclotomicField.isCyclotomicExtension 4 ℚ)) 4 :=
      @IsCyclotomicExtension.zeta_spec 4 ⟨by norm_num⟩ ℚ (CyclotomicField 4 ℚ) _ _ _
        (CyclotomicField.isCyclotomicExtension 4 ℚ)
    exact NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) hζ
  have hsum := realPlaceCount_add_two_mul_complexPlaceCount GaussianField
  rw [hr1, hdeg] at hsum
  have hr2 : complexPlaceCount GaussianField = 1 := by omega
  refine ⟨hdeg, hr1, hr2, fun m ↦ ?_⟩
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h := (finrank_archimedeanParitySubspaces GaussianField k).2.2.2.1
    rw [← two_mul]
    simpa [hr1, hr2] using h
  · have h := (finrank_archimedeanParitySubspaces GaussianField k).2.2.2.2.1
    simpa [hr2] using h

/-- Real quadratic number field $\mathbb{Q}(\sqrt{2}) = \mathbb{Q}(\zeta_8)^+$ realized as the
maximal real subfield of $\mathbb{Q}(\zeta_8)$ (`\label{def:brv-rlr-ground}`). -/
@[expose] def RealQuadraticTwoField : Type :=
  ↥(NumberField.maximalRealSubfield (CyclotomicField 8 ℚ))

instance instFieldRealQuadraticTwoField : Field RealQuadraticTwoField :=
  inferInstanceAs (Field ↥(NumberField.maximalRealSubfield (CyclotomicField 8 ℚ)))

instance instAlgebraRatRealQuadraticTwoField : Algebra ℚ RealQuadraticTwoField :=
  inferInstanceAs (Algebra ℚ ↥(NumberField.maximalRealSubfield (CyclotomicField 8 ℚ)))

/-- Canonical algebra embedding of `RealQuadraticTwoField` into `CyclotomicField 8 ℚ`. -/
local instance instAlgebraRealQuadCycEight :
    Algebra RealQuadraticTwoField (CyclotomicField 8 ℚ) :=
  inferInstanceAs
    (Algebra ↥(NumberField.maximalRealSubfield (CyclotomicField 8 ℚ)) (CyclotomicField 8 ℚ))

local instance instIsScalarTowerRealQuadCycEight :
    IsScalarTower ℚ RealQuadraticTwoField (CyclotomicField 8 ℚ) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instIsTotallyRealQuadraticTwoField : NumberField.IsTotallyReal RealQuadraticTwoField :=
  inferInstanceAs
    (NumberField.IsTotallyReal ↥(NumberField.maximalRealSubfield (CyclotomicField 8 ℚ)))

instance instNumberFieldRealQuadraticTwoField : NumberField RealQuadraticTwoField where
  to_charZero :=
    inferInstanceAs (CharZero ↥(NumberField.maximalRealSubfield (CyclotomicField 8 ℚ)))
  to_finiteDimensional := by
    let valLin : RealQuadraticTwoField →ₗ[ℚ] CyclotomicField 8 ℚ :=
      { toFun := Subtype.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_injective valLin Subtype.val_injective

/-- Canonical primitive $8$-th root of unity $\zeta_8 \in \mathrm{CyclotomicField}\ 8\ \mathbb{Q}$
(`\label{def:brv-rlr-ground}`). -/
@[expose] def zetaEight : CyclotomicField 8 ℚ :=
  @IsCyclotomicExtension.zeta 8 ⟨by norm_num⟩ ℚ (CyclotomicField 8 ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension 8 ℚ)

private theorem isPrimitiveRoot_zetaEight : IsPrimitiveRoot zetaEight 8 :=
  @IsCyclotomicExtension.zeta_spec 8 ⟨by norm_num⟩ ℚ (CyclotomicField 8 ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension 8 ℚ)

private theorem zetaEight_add_inv_sq : (zetaEight + zetaEight ^ 7) ^ 2 = 2 := by
  have h8 : zetaEight ^ 8 = 1 := isPrimitiveRoot_zetaEight.pow_eq_one
  have hne4 : zetaEight ^ 4 ≠ 1 := by
    intro h4
    have hdvd := (isPrimitiveRoot_zetaEight.pow_eq_one_iff_dvd 4).mp h4
    omega
  have hprod : (zetaEight ^ 4 - 1) * (zetaEight ^ 4 + 1) = 0 := by
    calc (zetaEight ^ 4 - 1) * (zetaEight ^ 4 + 1)
        = zetaEight ^ 8 - 1 := by ring
      _ = 0 := by rw [h8, sub_self]
  have hsum4 : zetaEight ^ 4 + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne4)
  have hid : (zetaEight + zetaEight ^ 7) ^ 2 - 2 =
      zetaEight ^ 2 * (zetaEight ^ 4 + 1) + (2 + zetaEight ^ 6) * (zetaEight ^ 8 - 1) := by
    ring
  have hz : (zetaEight + zetaEight ^ 7) ^ 2 - 2 = 0 := by
    rw [hid, hsum4, h8, sub_self, mul_zero, mul_zero, add_zero]
  exact sub_eq_zero.mp hz

/-- Canonical square root $\sqrt{2} = \zeta_8 + \zeta_8^7 \in \mathbb{Q}(\sqrt{2})$
(`\label{def:brv-rlr-ground}`). -/
@[expose] def sqrtTwoElem : RealQuadraticTwoField :=
  ⟨zetaEight + zetaEight ^ 7, by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    set z : ℂ := φ (zetaEight + zetaEight ^ 7)
    have hz2 : z ^ 2 = 2 := by
      dsimp only [z]
      rw [← map_pow, zetaEight_add_inv_sq, map_ofNat]
    have him2 : (z * z).im = (2 : ℂ).im := by rw [← sq, hz2]
    have hre2 : (z * z).re = (2 : ℂ).re := by rw [← sq, hz2]
    simp only [Complex.mul_im, Complex.mul_re, Complex.im_ofNat, Complex.re_ofNat] at him2 hre2
    have hzim : z.im = 0 := by
      by_contra hne
      have hprod : (2 * z.re) * z.im = 0 := by linarith
      have h2re : 2 * z.re = 0 := (mul_eq_zero.mp hprod).resolve_right hne
      have _hzre : z.re = 0 := by linarith
      nlinarith
    change star z = z
    apply Complex.ext
    · simp
    · simp [hzim]⟩

/-- Defining relation $(\sqrt{2})^2 = 2$ in `RealQuadraticTwoField`
(`\label{prop:brv-rlr-ground}`). -/
@[simp] theorem sqrtTwoElem_sq : sqrtTwoElem ^ 2 = 2 :=
  Subtype.ext zetaEight_add_inv_sq

private theorem no_rat_sq_eq_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hfrac : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by rw [Rat.num_div_den q, hq]
  rw [div_pow] at hfrac
  have hcrossQ : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hqd)).mp hfrac
  have hcrossZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hcrossQ
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by
      push_cast
      rfl
    exact_mod_cast h1.trans (hcrossZ.trans h2.symm)
  rcases hp2.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩ with ⟨m, hm⟩
  have hden_sq : q.den ^ 2 = 2 * m ^ 2 := by
    rw [hm] at hnat
    nlinarith
  have hdvd_den : 2 ∣ q.den := hp2.dvd_of_dvd_pow ⟨m ^ 2, hden_sq⟩
  have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨m, hm⟩ hdvd_den
  rw [q.reduced] at hdvd_gcd
  omega

/-- Signature $[\mathbb{Q}(\sqrt{2}) : \mathbb{Q}] = 2$, $r_1(\mathbb{Q}(\sqrt{2})) = 2$,
$r_2(\mathbb{Q}(\sqrt{2})) = 0$, and conjugation eigenspace dimensions $(2, 0)$
(`\label{prop:brv-rlr-ground}`). -/
theorem realQuadraticTwoField_finrank_and_places :
    Module.finrank ℚ RealQuadraticTwoField = 2 ∧
      realPlaceCount RealQuadraticTwoField = 2 ∧
      complexPlaceCount RealQuadraticTwoField = 0 ∧
      Module.finrank ℝ
        ↥(involutionPlusSubspace (archimedeanConjInvolution RealQuadraticTwoField)) = 2 ∧
      involutionMinusSubspace (archimedeanConjInvolution RealQuadraticTwoField) = ⊥ := by
  have hCyc8 : Module.finrank ℚ (CyclotomicField 8 ℚ) = 4 := by
    have instNe : NeZero (8 : ℕ) := ⟨by norm_num⟩
    have hExt : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
      CyclotomicField.isCyclotomicExtension 8 ℚ
    have hirr : Irreducible (Polynomial.cyclotomic 8 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by norm_num)
    rw [@IsCyclotomicExtension.finrank 8 instNe ℚ (CyclotomicField 8 ℚ) _ _ _ _ hExt hirr]
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have hMul := Module.finrank_mul_finrank ℚ RealQuadraticTwoField (CyclotomicField 8 ℚ)
  rw [hCyc8] at hMul
  set d₁ := Module.finrank ℚ RealQuadraticTwoField
  set d₂ := Module.finrank RealQuadraticTwoField (CyclotomicField 8 ℚ)
  have hd₁_ne1 : d₁ ≠ 1 := by
    intro hd1
    let algLin := Algebra.linearMap ℚ RealQuadraticTwoField
    have hinj : Function.Injective algLin := (algebraMap ℚ RealQuadraticTwoField).injective
    have hrk : Module.finrank ℚ ↥(LinearMap.range algLin) = 1 := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    have htop : LinearMap.range algLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrk.trans hd1.symm)
    have hmem : sqrtTwoElem ∈ LinearMap.range algLin := by
      rw [htop]
      trivial
    rcases hmem with ⟨q, hq⟩
    have hsq : algLin (q ^ 2) = algLin 2 := by
      change algebraMap ℚ RealQuadraticTwoField (q ^ 2) = algebraMap ℚ RealQuadraticTwoField 2
      rw [map_pow]
      change (algLin q) ^ 2 = 2
      rw [hq, sqrtTwoElem_sq]
    exact no_rat_sq_eq_two q (hinj hsq)
  have hd₂_ne1 : d₂ ≠ 1 := by
    intro hd2
    have hd1_4 : d₁ = 4 := by nlinarith
    let valLin : RealQuadraticTwoField →ₗ[ℚ] CyclotomicField 8 ℚ :=
      { toFun := Subtype.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrk : Module.finrank ℚ ↥(LinearMap.range valLin) = 4 := by
      rw [LinearMap.finrank_range_of_inj Subtype.val_injective]
      exact hd1_4
    have htopSub : LinearMap.range valLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrk.trans hCyc8.symm)
    have hmaxTop : NumberField.maximalRealSubfield (CyclotomicField 8 ℚ) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ LinearMap.range valLin := by
        rw [htopSub]
        trivial
      rcases hx with ⟨y, rfl⟩
      exact y.2
    have hTotReal : NumberField.IsTotallyReal (CyclotomicField 8 ℚ) :=
      NumberField.maximalRealSubfield_eq_top_iff_isTotallyReal.mp hmaxTop
    have hReal4 : NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 8 ℚ) = 4 := by
      rw [← hTotReal.finrank, hCyc8]
    have hReal0 : NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 8 ℚ) = 0 :=
      NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        (by omega) isPrimitiveRoot_zetaEight
    omega
  have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hMul
    omega
  have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hMul
    omega
  have hd₁_eq2 : d₁ = 2 := by
    have hge1 : 2 ≤ d₁ := by omega
    have hge2 : 2 ≤ d₂ := by omega
    nlinarith
  have hpl := placeCounts_of_isTotallyReal RealQuadraticTwoField
  have hr1 : realPlaceCount RealQuadraticTwoField = 2 := hpl.2.trans hd₁_eq2
  have hplus2 : Module.finrank ℝ
      ↥(involutionPlusSubspace (archimedeanConjInvolution RealQuadraticTwoField)) = 2 := by
    rw [(finrank_archimedeanParitySubspaces RealQuadraticTwoField 0).1, hr1, hpl.1]
  exact ⟨hd₁_eq2, hr1, hpl.1, hplus2,
    archimedeanMinusSubspace_eq_bot_of_isTotallyReal RealQuadraticTwoField⟩

/-- Elementary shear matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$ witnessing unimodular covolume invariance
(`\label{def:brv-rlr-ground}`). -/
@[expose] def slTwoShearMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, 1]

/-- Nonsingular index-$6$ sublattice matrix $\begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix} \in
\mathrm{M}_2(\mathbb{Z})$ ($\det = 6 \ne 0$) (`\label{def:brv-rlr-ground}`). -/
@[expose] def sublatticeIndexSixMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, 1; 0, 3]

/-- Closed ground verification of $2 \times 2$ lattice covolume $5$, $\mathrm{SL}_2(\mathbb{Z})$
invariance, and index-$6$ sublattice covolume scaling $5 \cdot 6 = 30$
(`\label{prop:brv-rlr-ground}`). -/
theorem ground_lattice_sublattice_covolume_scaling :
    latticeCovolume (twoByTwoLatticeBasis 2 1 1 3) = 5 ∧
      latticeCovolume (reindexedLatticeBasis slTwoShearMatrix (twoByTwoLatticeBasis 2 1 1 3)) = 5 ∧
      latticeZSubgroup (reindexedLatticeBasis slTwoShearMatrix (twoByTwoLatticeBasis 2 1 1 3)) =
        latticeZSubgroup (twoByTwoLatticeBasis 2 1 1 3) ∧
      sublatticeIndexSixMatrix.det = 6 ∧
      latticeCovolume
        (reindexedLatticeBasis sublatticeIndexSixMatrix (twoByTwoLatticeBasis 2 1 1 3)) = 30 ∧
      latticeCovolume
        (reindexedLatticeBasis sublatticeIndexSixMatrix (twoByTwoLatticeBasis 2 1 1 3)) /
        latticeCovolume (twoByTwoLatticeBasis 2 1 1 3) = 6 := by
  have hcov5 : latticeCovolume (twoByTwoLatticeBasis 2 1 1 3) = 5 := by
    rw [latticeCovolume_twoByTwo]
    norm_num
  have hfull : IsFullRankDiscreteLattice (twoByTwoLatticeBasis 2 1 1 3) :=
    (latticeCovolume_pos_iff _).mp (by linarith)
  have hdet_shear : slTwoShearMatrix.det = 1 := by
    simp [slTwoShearMatrix, Matrix.det_fin_two]
  have hdet6 : sublatticeIndexSixMatrix.det = 6 := by
    simp [sublatticeIndexSixMatrix, Matrix.det_fin_two]
  have hs := sublattice_inclusion_and_covolume_scaling hfull
    (show sublatticeIndexSixMatrix.det ≠ 0 by rw [hdet6]; omega)
  have hnat6 : (sublatticeIndexSixMatrix.det.natAbs : ℝ) = 6 := by
    rw [hdet6]
    norm_num
  have hcov30 : latticeCovolume
      (reindexedLatticeBasis sublatticeIndexSixMatrix (twoByTwoLatticeBasis 2 1 1 3)) = 30 := by
    rw [hs.2.2.2.1, hnat6, hcov5]
    norm_num
  have hdiv6 : latticeCovolume
      (reindexedLatticeBasis sublatticeIndexSixMatrix (twoByTwoLatticeBasis 2 1 1 3)) /
      latticeCovolume (twoByTwoLatticeBasis 2 1 1 3) = 6 := by
    rw [hs.2.2.2.2.1, hnat6]
  exact ⟨hcov5,
    (latticeCovolume_unimodular_invariant (Or.inl hdet_shear) _).trans hcov5,
    latticeZSubgroup_unimodular_invariant (Or.inl hdet_shear) _,
    hdet6, hcov30, hdiv6⟩

/-- Trace-zero product-formula hyperplane $\{x \in \mathbb{R}^m \mid \sum_v x_v = 0\}$ governing
Dirichlet's unit theorem (`\label{def:brv-rlr-ground}`). -/
@[expose] def traceZeroHyperplane (m : ℕ) : AddSubgroup (Fin m → ℝ) where
  carrier := {x | (∑ v : Fin m, x v) = 0}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Pi.zero_apply, Finset.sum_const_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at ha hb ⊢
    linarith
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib] at ha ⊢
    linarith

/-- Any $2$-generator frame in $\mathbb{R}^2$ lying inside the Dirichlet hyperplane $x_0 + x_1 = 0$
(`\label{def:brv-rlr-ground}`). -/
@[expose] def dirichletHyperplaneBasis (u₁ u₂ : ℝ) : FullRankLatticeBasis 2 :=
  twoByTwoLatticeBasis u₁ (-u₁) u₂ (-u₂)

/-- Logarithmic Dirichlet unit embedding $\mathbb{Z} \to_+ \mathbb{R}^2$ sending $k \mapsto
(k \cdot \eta, -k \cdot \eta)$ into `traceZeroHyperplane 2` (`\label{def:brv-rlr-ground}`). -/
@[expose] def dirichletLogEmbedding (η : ℝ) : ℤ →+ (Fin 2 → ℝ) where
  toFun k v := if v = 0 then (k : ℝ) * η else -((k : ℝ) * η)
  map_zero' := funext fun _ ↦ by
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, neg_zero, ite_self]
  map_add' a b := funext fun v ↦ by
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte, Pi.add_apply, Int.cast_add]
      ring
    · simp only [hv, ↓reduceIte, Pi.add_apply, Int.cast_add]
      ring

/-- **Dirichlet Hyperplane Obstruction vs Plus Conjugation Eigenspace**:
1. Over $\mathbb{Q}$, $\mathbb{Q}(i)$, and $\mathbb{Q}(\sqrt{2})$, `NumberField.Units.rank F`
   equals $0, 0, 1$, strictly smaller by $1$ than $\dim_{\mathbb{R}} F_\infty^+ = r_1 + r_2$
   ($1, 1, 2$).
2. Every $2 \times 2$ frame confined to `traceZeroHyperplane 2` has determinant $0$ and fails
   `IsFullRankDiscreteLattice` in $\mathbb{R}^2$ (`\label{prop:brv-rlr-ground}`). -/
theorem dirichlet_weight_one_hyperplane_sharpness (u₁ u₂ η : ℝ) :
    (NumberField.Units.rank ℚ = 0 ∧
      Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution ℚ)) = 1 ∧
      NumberField.Units.rank GaussianField = 0 ∧
      Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution GaussianField)) = 1 ∧
      NumberField.Units.rank RealQuadraticTwoField = 1 ∧
      Module.finrank ℝ
        ↥(involutionPlusSubspace (archimedeanConjInvolution RealQuadraticTwoField)) = 2) ∧
    (∀ k : ℤ, dirichletLogEmbedding η k ∈ traceZeroHyperplane 2) ∧
    ((∀ i : Fin 2, (dirichletHyperplaneBasis u₁ u₂).gen i ∈ traceZeroHyperplane 2) ∧
      latticeCovolume (dirichletHyperplaneBasis u₁ u₂) = 0 ∧
      ¬ IsFullRankDiscreteLattice (dirichletHyperplaneBasis u₁ u₂)) := by
  have hQ_u : NumberField.Units.rank ℚ = 0 := by
    rw [unitsRank_eq_infinitePlaceCount_sub_one, infinitePlaceCount_rat]
  have hQ_p : Module.finrank ℝ ↥(involutionPlusSubspace (archimedeanConjInvolution ℚ)) = 1 := by
    rw [(finrank_archimedeanParitySubspaces ℚ 0).1, realPlaceCount_rat, complexPlaceCount_rat]
  have hG_u : NumberField.Units.rank GaussianField = 0 := by
    rw [unitsRank_eq_infinitePlaceCount_sub_one, infinitePlaceCount,
      finrank_gaussianField.2.1, finrank_gaussianField.2.2.1]
  have hG_p : Module.finrank ℝ
      ↥(involutionPlusSubspace (archimedeanConjInvolution GaussianField)) = 1 := by
    rw [(finrank_archimedeanParitySubspaces GaussianField 0).1,
      finrank_gaussianField.2.1, finrank_gaussianField.2.2.1]
  have hS_u : NumberField.Units.rank RealQuadraticTwoField = 1 := by
    rw [unitsRank_eq_infinitePlaceCount_sub_one, infinitePlaceCount,
      realQuadraticTwoField_finrank_and_places.2.1,
      realQuadraticTwoField_finrank_and_places.2.2.1]
  have hS_p := realQuadraticTwoField_finrank_and_places.2.2.2.1
  have hmem_emb : ∀ k : ℤ, dirichletLogEmbedding η k ∈ traceZeroHyperplane 2 := fun k ↦ by
    change (∑ v : Fin 2, dirichletLogEmbedding η k v) = 0
    rw [Fin.sum_univ_two]
    dsimp only [dirichletLogEmbedding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    norm_num
  have hmem_bas : ∀ i : Fin 2, (dirichletHyperplaneBasis u₁ u₂).gen i ∈ traceZeroHyperplane 2 := by
    intro i
    change (∑ v : Fin 2, (dirichletHyperplaneBasis u₁ u₂).gen i v) = 0
    rw [Fin.sum_univ_two]
    fin_cases i
    · dsimp only [dirichletHyperplaneBasis, twoByTwoLatticeBasis]
      norm_num
    · dsimp only [dirichletHyperplaneBasis, twoByTwoLatticeBasis]
      norm_num
  have hcov0 : latticeCovolume (dirichletHyperplaneBasis u₁ u₂) = 0 := by
    dsimp only [dirichletHyperplaneBasis]
    rw [latticeCovolume_twoByTwo]
    have hz : u₁ * -u₂ - -u₁ * u₂ = 0 := by ring
    rw [hz, abs_zero]
  have hnot_full : ¬ IsFullRankDiscreteLattice (dirichletHyperplaneBasis u₁ u₂) := by
    intro hfull
    have hpos := (latticeCovolume_pos_iff _).mpr hfull
    linarith
  exact ⟨⟨hQ_u, hQ_p, hG_u, hG_p, hS_u, hS_p⟩, hmem_emb, ⟨hmem_bas, hcov0, hnot_full⟩⟩

end PaperLib.NumberTheory.Iwasawa.BorelRegulatorVolume.RegulatorLatticeRank
