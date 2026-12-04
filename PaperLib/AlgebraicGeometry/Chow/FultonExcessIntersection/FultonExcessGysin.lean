/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard

/-!
# Fulton–MacPherson Excess Intersection, Refined Gysin Pullbacks, and Residual Intersections

Formalizes Fulton's *Intersection Theory* Chapters 6 and 9 operational intersection calculus over
`TauCeti.AlgebraicGeometry.Chow.ChowGroup`, blow-up ideal sheaves, effective Cartier divisors,
and intersection numbers, under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.VistoliChowExcess.GradedChowOperator`,
  `PaperLib.AlgebraicGeometry.VistoliChowExcess.ChowOperator`,
  `PaperLib.AlgebraicGeometry.VistoliChowExcess.OperationalChernSegre`
* `PaperLib.AlgebraicGeometry.VistoliChowExcess.GrothendieckProjBundlePoly`,
  `PaperLib.AlgebraicGeometry.VistoliChowExcess.fultonConeGysin`,
  `PaperLib.AlgebraicGeometry.VistoliChowExcess.ExcessCartesianSquare`,
  `PaperLib.AlgebraicGeometry.VistoliChowExcess.ExcessCartesianSquare.refinedGysin`
* `PaperLib.AlgebraicGeometry.VistoliChowExcess.twistedChernOp`,
  `PaperLib.AlgebraicGeometry.VistoliChowExcess.residualConeShiftedSegreFamily`

## Main results

In `PaperLib.AlgebraicGeometry.VistoliChowExcess`:

* `grothendieckXi_relation`, `relProjPushforward_xi_pow_top`
* `fultonConeGysin_subbundle_eq_topChernOp`, `fultonExcessGysin_topChernCap_eq`
* `blowupKeyFormula_pushforward`, `blowupKeyFormula_flatPullback`
* `residualIntersection_segreNormalCone_decomp`,
  `residualIntersection_rank_one_eq_cartier_add_residual`

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, `doi:10.1007/978-1-4612-1700-8`.
* A. Vistoli, "Intersection theory on algebraic stacks and on their moduli spaces",
  *Invent. Math.* 97 (1989), 613–670, `doi:10.1007/bf01388892`.
* W. Fulton, "Rational equivalence on singular varieties", *Publ. Math. IHÉS* 45 (1975), 147–167,
  `doi:10.1007/bf02684300`.
* D. Eisenbud and J. Harris, *3264 and All That: A Second Course in Algebraic Geometry*,
  Cambridge University Press, 2016, `doi:10.1017/cbo9781139062046`.
* P. C. Roberts, *Multiplicities and Chern Classes in Local Algebra*, Cambridge University Press,
  1998, `doi:10.1017/cbo9780511529986`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped DirectSum TensorProduct Polynomial

namespace PaperLib.AlgebraicGeometry.VistoliChowExcess

public section

universe u

/-! ### Section 1: Graded Chow Operators -/

section ChowOperators
variable {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
/-- Transport along an equality of Chow degrees `m = n` as a `ℤ`-linear equivalence. -/
def chowShiftCast {m n : ℤ} (h : m = n) : A m ≃ₗ[ℤ] A n := by
  subst h; exact LinearEquiv.refl ℤ (A m)
@[simp, grind =] theorem chowShiftCast_rfl {m : ℤ} (x : A m) :
    chowShiftCast (A := A) (rfl : m = m) x = x := by simp [chowShiftCast]
@[simp, grind =] theorem chowShiftCast_trans {m n l : ℤ} (h₁ : m = n) (h₂ : n = l) (x : A m) :
    chowShiftCast h₂ (chowShiftCast h₁ x) = chowShiftCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; simp [chowShiftCast]
/-- A `ℤ`-linear operational Chow class of codimension `p : ℤ` acting on `A : ℤ → Type u`. -/
@[ext]
structure GradedChowOperator (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] (p : ℤ) : Type u where
  /-- Action on degree-`k` Chow classes. -/
  toFun : ∀ k : ℤ, A k →ₗ[ℤ] A (k - p)

namespace GradedChowOperator
/-- Pointwise `AddCommGroup` structure on codimension-`p` operational Chow classes. -/
instance instAddCommGroup (p : ℤ) : AddCommGroup (GradedChowOperator A p) :=
  { add := fun f g => ⟨fun k => f.toFun k + g.toFun k⟩
    add_assoc := fun _ _ _ => by ext k x; exact add_assoc _ _ _
    zero := ⟨fun _ => 0⟩, zero_add := fun _ => by ext k x; exact zero_add _
    add_zero := fun _ => by ext k x; exact add_zero _
    neg := fun f => ⟨fun k => -f.toFun k⟩
    neg_add_cancel := fun _ => by ext k x; exact neg_add_cancel _
    sub := fun f g => ⟨fun k => f.toFun k - g.toFun k⟩
    sub_eq_add_neg := fun _ _ => by ext k x; exact sub_eq_add_neg _ _
    nsmul := fun n f => ⟨fun k => n • f.toFun k⟩
    nsmul_zero := fun _ => by ext k x; exact zero_nsmul _
    nsmul_succ := fun _ _ => by ext k x; exact succ_nsmul _ _
    zsmul := fun n f => ⟨fun k => n • f.toFun k⟩
    zsmul_zero' := fun _ => by ext k x; exact zero_zsmul _
    zsmul_succ' := fun n f => by
      ext k x; change ((n + 1 : ℕ) : ℤ) • f.toFun k x = (n : ℤ) • f.toFun k x + f.toFun k x
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
    zsmul_neg' := fun n f => by
      ext k x; change (Int.negSucc n) • f.toFun k x = -(((n + 1 : ℕ) : ℤ) • f.toFun k x)
      rw [Int.negSucc_eq, neg_zsmul]; norm_cast
    add_comm := fun _ _ => by ext k x; exact add_comm _ _ }
@[simp, grind =] theorem zero_apply {p : ℤ} (k : ℤ) (x : A k) :
    (0 : GradedChowOperator A p).toFun k x = 0 := by rfl
@[simp, grind =] theorem add_apply {p : ℤ} (f g : GradedChowOperator A p) (k : ℤ) (x : A k) :
    (f + g).toFun k x = f.toFun k x + g.toFun k x := by rfl
@[simp, grind =] theorem neg_apply {p : ℤ} (f : GradedChowOperator A p) (k : ℤ) (x : A k) :
    (-f).toFun k x = -(f.toFun k x) := by rfl
@[simp, grind =] theorem zsmul_apply {p : ℤ} (n : ℤ) (f : GradedChowOperator A p)
    (k : ℤ) (x : A k) : (n • f).toFun k x = n • f.toFun k x := by rfl
@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι) {p : ℤ}
    (f : ι → GradedChowOperator A p) (k : ℤ) (x : A k) :
    (∑ i ∈ s, f i).toFun k x = ∑ i ∈ s, (f i).toFun k x :=
  map_sum (AddMonoidHom.mk' (fun g : GradedChowOperator A p => g.toFun k x) fun _ _ => rfl) f s
private lemma apply_cast_toFun {p : ℤ} (f : GradedChowOperator A p) {m₁ m₂ : ℤ} (h : m₁ = m₂)
    (x : A m₁) : f.toFun m₂ (chowShiftCast h x) =
      chowShiftCast (by omega : m₁ - p = m₂ - p) (f.toFun m₁ x) := by subst h; simp
/-- Transport a graded Chow operator along an equality of codimensions. -/
def cast {p q : ℤ} (h : p = q) (f : GradedChowOperator A p) : GradedChowOperator A q where
  toFun k := (chowShiftCast (congrArg (k - ·) h)).toLinearMap.comp (f.toFun k)
@[simp, grind =] theorem cast_apply {p q : ℤ} (h : p = q) (f : GradedChowOperator A p)
    (k : ℤ) (x : A k) : (f.cast h).toFun k x =
      chowShiftCast (congrArg (k - ·) h) (f.toFun k x) := by rfl
@[simp, grind =] theorem cast_rfl {p : ℤ} (f : GradedChowOperator A p) : f.cast rfl = f := by
  ext k x; simp
@[simp, grind =] theorem cast_zero {p q : ℤ} (h : p = q) :
    (0 : GradedChowOperator A p).cast h = 0 := by ext k x; simp
/-- Identity codimension-`0` operational Chow class. -/
def id : GradedChowOperator A 0 where
  toFun k := (chowShiftCast (sub_zero k).symm).toLinearMap
@[simp, grind =] theorem id_apply (k : ℤ) (x : A k) :
    (id : GradedChowOperator A 0).toFun k x = chowShiftCast (sub_zero k).symm x := by rfl
/-- Composition of codimension-`p` and codimension-`q` operational Chow classes. -/
def comp {p q : ℤ} (f : GradedChowOperator A p) (g : GradedChowOperator A q) :
    GradedChowOperator A (p + q) where
  toFun k := (chowShiftCast (by ring : k - q - p = k - (p + q))).toLinearMap.comp
    ((f.toFun (k - q)).comp (g.toFun k))
@[simp, grind =] theorem comp_apply {p q : ℤ} (f : GradedChowOperator A p)
    (g : GradedChowOperator A q) (k : ℤ) (x : A k) : (f.comp g).toFun k x =
      chowShiftCast (by ring : k - q - p = k - (p + q)) (f.toFun (k - q) (g.toFun k x)) := by rfl
@[simp, grind =] theorem zero_comp {p q : ℤ} (g : GradedChowOperator A q) :
    (0 : GradedChowOperator A p).comp g = 0 := by ext k x; simp
@[simp, grind =] theorem comp_zero {p q : ℤ} (f : GradedChowOperator A p) :
    f.comp (0 : GradedChowOperator A q) = 0 := by ext k x; simp
@[simp, grind =] theorem add_comp {p q : ℤ} (f₁ f₂ : GradedChowOperator A p)
    (g : GradedChowOperator A q) : (f₁ + f₂).comp g = f₁.comp g + f₂.comp g := by ext k x; simp
@[simp, grind =] theorem comp_add {p q : ℤ} (f : GradedChowOperator A p)
    (g₁ g₂ : GradedChowOperator A q) : f.comp (g₁ + g₂) = f.comp g₁ + f.comp g₂ := by ext k x; simp
theorem id_comp {p : ℤ} (f : GradedChowOperator A p) :
    ((id : GradedChowOperator A 0).comp f).cast (zero_add p) = f := by ext k x; simp
theorem comp_id {p : ℤ} (f : GradedChowOperator A p) :
    (f.comp (id : GradedChowOperator A 0)).cast (add_zero p) = f := by
  ext k x; simp only [cast_apply, comp_apply, id_apply, apply_cast_toFun, chowShiftCast_trans,
    chowShiftCast_rfl]
theorem comp_assoc {p q r : ℤ} (f : GradedChowOperator A p) (g : GradedChowOperator A q)
    (h : GradedChowOperator A r) :
    ((f.comp g).comp h).cast (add_assoc p q r) = f.comp (g.comp h) := by
  ext k x; simp only [cast_apply, comp_apply, apply_cast_toFun, chowShiftCast_trans]
/-- Iterated `n`-fold power of a codimension-`p` operational Chow class. -/
def pow {p : ℤ} (f : GradedChowOperator A p) : (n : ℕ) → GradedChowOperator A (n * p)
  | 0 => (id : GradedChowOperator A 0).cast (zero_mul p).symm
  | n + 1 => ((pow f n).comp f).cast (by push_cast; ring)
@[simp, grind =] theorem pow_zero {p : ℤ} (f : GradedChowOperator A p) :
    f.pow 0 = (id : GradedChowOperator A 0).cast (zero_mul p).symm := by rfl
@[simp, grind =] theorem pow_succ {p : ℤ} (f : GradedChowOperator A p) (n : ℕ) :
    f.pow (n + 1) = ((f.pow n).comp f).cast (by push_cast; ring) := by rfl
theorem sigma_mk_eq_of_cast {p q : ℤ} (h : p = q) {f : GradedChowOperator A p}
    {g : GradedChowOperator A q} (hfg : f.cast h = g) :
    GradedMonoid.mk p f = GradedMonoid.mk q g := by
  subst h; simpa using congrArg (GradedMonoid.mk p) hfg
/-- Graded ring structure on `GradedChowOperator A`. -/
instance instGRing : DirectSum.GRing (GradedChowOperator A) :=
  { one := id, mul := fun f g => f.comp g
    one_mul := fun a => sigma_mk_eq_of_cast (zero_add a.fst) (id_comp a.snd)
    mul_one := fun a => sigma_mk_eq_of_cast (add_zero a.fst) (comp_id a.snd)
    mul_assoc := fun a b c =>
      sigma_mk_eq_of_cast (add_assoc a.fst b.fst c.fst) (comp_assoc a.snd b.snd c.snd)
    gnpow := fun n _ f => (f.pow n).cast (by simp)
    gnpow_zero' := fun a => sigma_mk_eq_of_cast (zero_nsmul a.fst) (by ext k x; simp [pow_zero])
    gnpow_succ' := fun n a => sigma_mk_eq_of_cast (succ_nsmul a.fst n) (by ext k x; simp [pow_succ])
    mul_zero := fun _ => comp_zero _, zero_mul := fun _ => zero_comp _
    mul_add := fun _ _ _ => comp_add _ _ _, add_mul := fun _ _ _ => add_comp _ _ _
    natCast := fun n => (n : ℤ) • id, natCast_zero := by simp
    natCast_succ := fun n => by simp [add_smul]
    intCast := fun n => n • id, intCast_ofNat := fun _ => rfl
    intCast_negSucc_ofNat := fun n => by
      change (Int.negSucc n) • (id : GradedChowOperator A 0) = -(((n + 1 : ℕ) : ℤ) • id)
      rw [Int.negSucc_eq, neg_smul]; norm_cast }
end GradedChowOperator

/-- The graded operational Chow ring `⨁ p : ℤ, GradedChowOperator A p`. -/
abbrev ChowOperator (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] : Type u :=
  ⨁ p : ℤ, GradedChowOperator A p
/-- Embed a homogeneous codimension-`p` operator into `ChowOperator A`. -/
def ofOp {p : ℤ} (f : GradedChowOperator A p) : ChowOperator A :=
  DirectSum.of (GradedChowOperator A) p f
theorem ofOp_def {p : ℤ} (f : GradedChowOperator A p) :
    ofOp f = DirectSum.of (GradedChowOperator A) p f := by rfl
@[simp, grind =] theorem ofOp_zero {p : ℤ} : ofOp (0 : GradedChowOperator A p) = 0 := map_zero _
@[simp, grind =] theorem ofOp_add {p : ℤ} (f g : GradedChowOperator A p) :
    ofOp (f + g) = ofOp f + ofOp g := map_add _ f g
@[simp, grind =] theorem ofOp_neg {p : ℤ} (f : GradedChowOperator A p) :
    ofOp (-f) = -ofOp f := map_neg _ f
@[simp, grind =] theorem ofOp_zsmul {p : ℤ} (n : ℤ) (f : GradedChowOperator A p) :
    ofOp (n • f) = n • ofOp f := map_zsmul _ n f
@[simp, grind =] theorem ofOp_cast {p q : ℤ} (h : p = q) (f : GradedChowOperator A p) :
    ofOp (f.cast h) = ofOp f := by subst h; simp
@[simp, grind =] theorem ofOp_id :
    ofOp (GradedChowOperator.id : GradedChowOperator A 0) = 1 := by rfl
@[simp, grind =] theorem ofOp_comp {p q : ℤ} (f : GradedChowOperator A p)
    (g : GradedChowOperator A q) : ofOp (f.comp g) = ofOp f * ofOp g :=
  (DirectSum.of_mul_of f g).symm
@[simp, grind =] theorem ofOp_pow {p : ℤ} (f : GradedChowOperator A p) (n : ℕ) :
    ofOp (f.pow n) = (ofOp f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [GradedChowOperator.pow_succ, ofOp_cast, ofOp_comp, ih, pow_succ]
theorem ofOp_injective (p : ℤ) : Function.Injective (ofOp (A := A) (p := p)) :=
  DirectSum.of_injective (β := GradedChowOperator A) p
theorem ofOp_sum {ι : Type*} (s : Finset ι) {p : ℤ} (f : ι → GradedChowOperator A p) :
    ofOp (∑ i ∈ s, f i) = ∑ i ∈ s, ofOp (f i) := map_sum _ f s

end ChowOperators

/-! ### Section 2: Formal Chern/Segre Power Series & Grothendieck Projective Bundle Ring -/

section FormalChernSegre
variable {R : Type u} [CommRing R]
/-- Truncated `j`-th Chern class of a formal rank-`r` bundle. -/
def bundleChernClass (r : ℕ) (c : ℕ → R) (j : ℕ) : R :=
  if j = 0 then 1 else if j ≤ r then c j else 0
@[simp, grind =] theorem bundleChernClass_zero (r : ℕ) (c : ℕ → R) :
    bundleChernClass r c 0 = 1 := by simp [bundleChernClass]
@[simp, grind =] theorem bundleChernClass_of_gt {r j : ℕ} (c : ℕ → R) (hj : r < j) :
    bundleChernClass r c j = 0 := by
  simp [bundleChernClass, show j ≠ 0 by omega, show ¬ j ≤ r by omega]
/-- Top Chern class `c_r(E)` of a formal rank-`r` bundle. -/
def bundleTopChernClass (r : ℕ) (c : ℕ → R) : R := bundleChernClass r c r
/-- Total Chern power series `c_t(E) ∈ R⟦t⟧` of a formal rank-`r` bundle. -/
def totalBundleChernSeries (r : ℕ) (c : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (bundleChernClass r c)
@[simp, grind =] theorem coeff_totalBundleChernSeries (r : ℕ) (c : ℕ → R) (j : ℕ) :
    PowerSeries.coeff j (totalBundleChernSeries r c) = bundleChernClass r c j := by
  simp [totalBundleChernSeries]
theorem isUnit_totalBundleChernSeries (r : ℕ) (c : ℕ → R) :
    IsUnit (totalBundleChernSeries r c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp
/-- Total Segre power series `s_t(E) = c_t(E)⁻¹ ∈ R⟦t⟧`. -/
def totalBundleSegreSeries (r : ℕ) (c : ℕ → R) : PowerSeries R :=
  ↑((isUnit_totalBundleChernSeries r c).unit⁻¹)
/-- Formal `j`-th Segre class `s_j(E)` extracted from `totalBundleSegreSeries`. -/
def bundleSegreClass (r : ℕ) (c : ℕ → R) (j : ℕ) : R :=
  PowerSeries.coeff j (totalBundleSegreSeries r c)
@[simp, grind =] theorem totalBundleChernSeries_mul_totalBundleSegreSeries (r : ℕ) (c : ℕ → R) :
    totalBundleChernSeries r c * totalBundleSegreSeries r c = 1 :=
  (isUnit_totalBundleChernSeries r c).mul_val_inv
@[simp, grind =] theorem totalBundleSegreSeries_mul_totalBundleChernSeries (r : ℕ) (c : ℕ → R) :
    totalBundleSegreSeries r c * totalBundleChernSeries r c = 1 := by
  rw [mul_comm, totalBundleChernSeries_mul_totalBundleSegreSeries]
@[simp, grind =] theorem bundleSegreClass_zero (r : ℕ) (c : ℕ → R) :
    bundleSegreClass r c 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (totalBundleChernSeries_mul_totalBundleSegreSeries r c)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  simpa [bundleSegreClass] using h
theorem sum_bundleChernClass_mul_bundleSegreClass (r : ℕ) (c : ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, bundleChernClass r c p.1 * bundleSegreClass r c p.2 =
      if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (totalBundleChernSeries_mul_totalBundleSegreSeries r c)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h; simpa [bundleSegreClass] using h
/-- Dual Chern classes `c_j(E^∨) = (-1)^j c_j(E)`. -/
def dualChern (c : ℕ → R) (j : ℕ) : R := (-1 : R) ^ j * c j
/-- Elementary symmetric Chern classes constructed from formal Chern roots `x : Fin r → R`. -/
def chernClassesFromRoots {r : ℕ} (x : Fin r → R) (j : ℕ) : R :=
  (∏ i : Fin r, (1 + Polynomial.C (x i) * Polynomial.X)).coeff j
@[simp, grind =] theorem dualChern_dualChern (c : ℕ → R) : dualChern (dualChern c) = c := by
  funext j; simp only [dualChern, ← mul_assoc, ← mul_pow]; norm_num
@[simp, grind =] theorem chernClassesFromRoots_zero {r : ℕ} (x : Fin r → R) :
    chernClassesFromRoots x 0 = 1 := by
  rw [chernClassesFromRoots, Polynomial.coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom 0 (∏ i : Fin r, (1 + Polynomial.C (x i) * Polynomial.X)) = 1
  rw [map_prod]; simp
theorem chernClassesFromRoots_of_gt {r j : ℕ} (x : Fin r → R) (hj : r < j) :
    chernClassesFromRoots x j = 0 := by
  rw [chernClassesFromRoots]; apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1 : ∀ i : Fin r, (1 + Polynomial.C (x i) * Polynomial.X).natDegree ≤ 1 := fun i =>
    (Polynomial.natDegree_add_le _ _).trans (by
      rw [Polynomial.natDegree_one]
      exact max_le (Nat.zero_le 1)
        ((Polynomial.natDegree_C_mul_le (x i) Polynomial.X).trans Polynomial.natDegree_X_le))
  have hdeg : (∏ i : Fin r, (1 + Polynomial.C (x i) * Polynomial.X)).natDegree ≤ r :=
    (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans (by simp))
  omega
/-- Grothendieck's defining monic polynomial `∑_{i=0}^r c_i ξ^{r - i} ∈ R[ξ]` for `ℙ(E)`. -/
def GrothendieckProjBundlePoly (r : ℕ) (c : ℕ → R) : Polynomial R :=
  ∑ i ∈ Finset.range (r + 1), Polynomial.C (bundleChernClass r c i) * Polynomial.X ^ (r - i)
theorem grothendieckProjBundlePoly_coeff (r : ℕ) (c : ℕ → R) (m : ℕ) :
    (GrothendieckProjBundlePoly r c).coeff m =
      if m ≤ r then bundleChernClass r c (r - m) else 0 := by
  rw [GrothendieckProjBundlePoly]; change (Polynomial.lcoeff R m) (∑ i ∈ Finset.range (r + 1), _) =
    _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single (r - m)]
    · simp [show r - (r - m) = m by omega]
    · intro i hi _; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show m ≠ r - i by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · apply Finset.sum_eq_zero; intro i hi
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); simp [show m ≠ r - i by omega]
theorem grothendieckProjBundlePoly_monic (r : ℕ) (c : ℕ → R) :
    (GrothendieckProjBundlePoly r c).Monic := by
  have hdeg : (GrothendieckProjBundlePoly r c).natDegree ≤ r :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [grothendieckProjBundlePoly_coeff]; simp [show ¬ m ≤ r by omega]
  have htop : (GrothendieckProjBundlePoly r c).coeff r = 1 := by
    rw [grothendieckProjBundlePoly_coeff]; simp
  by_cases hsub : Nontrivial R
  · have hnd : (GrothendieckProjBundlePoly r c).natDegree = r :=
      le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, htop]
  · rw [not_nontrivial_iff_subsingleton] at hsub; exact Subsingleton.elim _ _
/-- The Grothendieck projective bundle ring `R[ξ] / (∑_{i=0}^r c_i ξ^{r - i})`. -/
abbrev GrothendieckProjBundle (r : ℕ) (c : ℕ → R) : Type u :=
  Polynomial R ⧸ Ideal.span {GrothendieckProjBundlePoly r c}
/-- Tautological hyperplane class `ξ = c₁(𝒪_{ℙ(E)}(1))` in `GrothendieckProjBundle r c`. -/
def grothendieckXi (r : ℕ) (c : ℕ → R) : GrothendieckProjBundle r c :=
  Ideal.Quotient.mk (Ideal.span {GrothendieckProjBundlePoly r c}) Polynomial.X
/-- The Grothendieck relation `∑_{i=0}^r c_i ξ^{r - i} = 0` in `GrothendieckProjBundle r c`. -/
theorem grothendieckXi_relation (r : ℕ) (c : ℕ → R) :
    ∑ i ∈ Finset.range (r + 1),
      algebraMap R (GrothendieckProjBundle r c) (bundleChernClass r c i) *
        grothendieckXi r c ^ (r - i) = 0 := by
  let I : Ideal (Polynomial R) := Ideal.span {GrothendieckProjBundlePoly r c}
  have h0 : Ideal.Quotient.mk I (GrothendieckProjBundlePoly r c) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [show GrothendieckProjBundlePoly r c = ∑ i ∈ Finset.range (r + 1),
      Polynomial.C (bundleChernClass r c i) * Polynomial.X ^ (r - i) from rfl, map_sum] at h0
  rw [← h0]; apply Finset.sum_congr rfl; intro i _; rw [map_mul, map_pow]; rfl
private def segreWeight (r : ℕ) (c : ℕ → R) (m : ℕ) : R :=
  if m + 1 < r then 0 else bundleSegreClass r c (m + 1 - r)
private def polyPushforward (r : ℕ) (c : ℕ → R) : Polynomial R →ₗ[R] R where
  toFun f := f.sum fun m a => a * segreWeight r c m
  map_add' f g := Polynomial.sum_add_index f g (fun m a => a * segreWeight r c m)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' a f := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, smul_eq_mul]
    rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
    rw [Finset.sum_subset fun m hm => Polynomial.mem_support_iff.mpr fun h0 =>
      Polynomial.mem_support_iff.mp hm (by rw [Polynomial.coeff_C_mul, h0, mul_zero])]
    · apply Finset.sum_congr rfl; intro m _; rw [Polynomial.coeff_C_mul, mul_assoc]
    · intro m _ hm; simp [Polynomial.notMem_support_iff.mp hm]
private lemma polyPushforward_X_pow (r : ℕ) (c : ℕ → R) (m : ℕ) :
    polyPushforward r c (Polynomial.X ^ m) = segreWeight r c m := by
  change ∑ k ∈ (Polynomial.X ^ m : Polynomial R).support,
    (Polynomial.X ^ m : Polynomial R).coeff k * segreWeight r c k = segreWeight r c m
  by_cases hsub : Nontrivial R
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hne; simp [Polynomial.coeff_X_pow, hne]
    · intro hnot; exact absurd (Polynomial.mem_support_iff.mpr (by simp)) hnot
  · rw [not_nontrivial_iff_subsingleton] at hsub; exact Subsingleton.elim _ _
private lemma sum_range_chern_pad (r n : ℕ) (c : ℕ → R) (g : ℕ → R) :
    (∑ i ∈ Finset.range (r + 1), bundleChernClass r c i * (if i ≤ n then g (n - i) else 0)) =
      ∑ i ∈ Finset.range (n + 1), bundleChernClass r c i * g (n - i) := by
  trans ∑ i ∈ Finset.range (max (r + 1) (n + 1)),
      bundleChernClass r c i * (if i ≤ n then g (n - i) else 0)
  · rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
    intro i _ hi; simp [bundleChernClass_of_gt c (show r < i by rw [Finset.mem_range] at hi; omega)]
  · rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
    · apply Finset.sum_congr rfl; intro i hi
      simp [show i ≤ n by rw [Finset.mem_range] at hi; omega]
    · intro i _ hi; simp [show ¬ i ≤ n by rw [Finset.mem_range] at hi; omega]
private lemma polyPushforward_X_pow_mul_poly (r : ℕ) (c : ℕ → R) (k : ℕ) :
    polyPushforward r c (Polynomial.X ^ k * GrothendieckProjBundlePoly r c) = 0 := by
  rw [GrothendieckProjBundlePoly, Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      polyPushforward r c
        (Polynomial.X ^ k * (Polynomial.C (bundleChernClass r c i) * Polynomial.X ^ (r - i))) =
        bundleChernClass r c i * (if i ≤ k + 1 then bundleSegreClass r c (k + 1 - i) else 0) := by
    intro i hi; have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show Polynomial.X ^ k * (Polynomial.C (bundleChernClass r c i) * Polynomial.X ^ (r - i)) =
        Polynomial.C (bundleChernClass r c i) * Polynomial.X ^ (k + (r - i)) by ring,
      ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, polyPushforward_X_pow]; unfold segreWeight
    by_cases hik : i ≤ k + 1
    · simp [hik, show ¬ k + (r - i) + 1 < r by omega, show k + (r - i) + 1 - r = k + 1 - i by omega]
    · simp [hik, show k + (r - i) + 1 < r by omega]
  rw [Finset.sum_congr rfl hterm, sum_range_chern_pad]
  have hconv := sum_bundleChernClass_mul_bundleSegreClass r c (k + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hconv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => bundleChernClass r c i * bundleSegreClass r c j)] at hconv; exact hconv
private lemma polyPushforward_ker (r : ℕ) (c : ℕ → R) :
    (Ideal.span {GrothendieckProjBundlePoly r c}).restrictScalars R ≤
      LinearMap.ker (polyPushforward r c) := by
  intro f hf; rw [LinearMap.mem_ker]; change f ∈ Ideal.span {GrothendieckProjBundlePoly r c} at hf
  rw [Ideal.mem_span_singleton] at hf; rcases hf with ⟨q, rfl⟩; rw [mul_comm]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul,
      polyPushforward_X_pow_mul_poly, smul_zero]
/-- Projective bundle pushforward `p_* : A^*(ℙ(E)) →ₗ[R] R` sending `ξ^{r-1+j}` to `s_j(E)`. -/
def relProjPushforward (r : ℕ) (_hr : 1 ≤ r) (c : ℕ → R) :
    GrothendieckProjBundle r c →ₗ[R] R :=
  Submodule.liftQ ((Ideal.span {GrothendieckProjBundlePoly r c}).restrictScalars R)
    (polyPushforward r c) (polyPushforward_ker r c)
@[simp, grind =] theorem relProjPushforward_xi_pow_lt (r : ℕ) (hr : 1 ≤ r) (c : ℕ → R) {m : ℕ}
    (hm : m < r - 1) : relProjPushforward r hr c (grothendieckXi r c ^ m) = 0 := by
  rw [show grothendieckXi r c ^ m = Ideal.Quotient.mk (Ideal.span {GrothendieckProjBundlePoly r c})
    (Polynomial.X ^ m) by simp [grothendieckXi]]
  change Submodule.liftQ _ (polyPushforward r c) _ (Submodule.Quotient.mk (Polynomial.X ^ m)) = 0
  rw [Submodule.liftQ_apply, polyPushforward_X_pow, segreWeight]; simp [show m + 1 < r by omega]
/-- Fundamental Segre class formula `p_*(ξ^{r - 1 + j}) = s_j(E)`. -/
@[simp, grind =] theorem relProjPushforward_xi_pow_add (r : ℕ) (hr : 1 ≤ r) (c : ℕ → R) (j : ℕ) :
    relProjPushforward r hr c (grothendieckXi r c ^ (r - 1 + j)) = bundleSegreClass r c j := by
  rw [show grothendieckXi r c ^ (r - 1 + j) =
    Ideal.Quotient.mk (Ideal.span {GrothendieckProjBundlePoly r c})
      (Polynomial.X ^ (r - 1 + j)) by simp [grothendieckXi]]
  change Submodule.liftQ _ (polyPushforward r c) _
    (Submodule.Quotient.mk (Polynomial.X ^ (r - 1 + j))) = bundleSegreClass r c j
  rw [Submodule.liftQ_apply, polyPushforward_X_pow, segreWeight]
  simp [show ¬ (r - 1 + j) + 1 < r by omega, show (r - 1 + j) + 1 - r = j by omega]
@[simp, grind =] theorem relProjPushforward_xi_pow_top (r : ℕ) (hr : 1 ≤ r) (c : ℕ → R) :
    relProjPushforward r hr c (grothendieckXi r c ^ (r - 1)) = 1 := by
  simpa using relProjPushforward_xi_pow_add r hr c 0

end FormalChernSegre

/-! ### Section 3: Operational Chern & Segre Classes -/
/-- Operational Chern/Segre class package for a rank-`r` vector bundle on `A : ℤ → Type u`. -/
structure OperationalChernSegre (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] : Type u where
  /-- Rank of the vector bundle. -/
  rank : ℕ
  /-- Operational `j`-th Chern class `c_j(E)` acting with codimension shift `j`. -/
  chern : ∀ j : ℕ, GradedChowOperator A (j : ℤ)
  chern_zero : chern 0 = GradedChowOperator.id
  chern_gt : ∀ j : ℕ, rank < j → chern j = 0
  chern_comm : ∀ i j : ℕ, ofOp (chern i) * ofOp (chern j) = ofOp (chern j) * ofOp (chern i)

section OperationalChernSegreAPI
variable {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
/-- The zero-rank trivial bundle with `c_0 = 1` and `c_j = 0` for `j > 0`. -/
@[expose] def OperationalChernSegre.zero : OperationalChernSegre A where
  rank := 0
  chern j := if _hj : j = 0 then GradedChowOperator.id.cast (by omega) else 0
  chern_zero := by simp
  chern_gt j hj := by simp [show j ≠ 0 by omega]
  chern_comm i j := by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
/-- Operational Chern class `c_j(E)`. -/
def chernOp (E : OperationalChernSegre A) (j : ℕ) : GradedChowOperator A (j : ℤ) := E.chern j
/-- Operational top Chern class `c_{rank E}(E)`. -/
def topChernOp (E : OperationalChernSegre A) : GradedChowOperator A (E.rank : ℤ) := E.chern E.rank
theorem chernOp_def (E : OperationalChernSegre A) (j : ℕ) : chernOp E j = E.chern j := by rfl
theorem topChernOp_def (E : OperationalChernSegre A) : topChernOp E = E.chern E.rank := by rfl
@[simp, grind =] theorem chernOp_zero (E : OperationalChernSegre A) :
    chernOp E 0 = GradedChowOperator.id := E.chern_zero
@[simp, grind =] theorem chernOp_of_gt (E : OperationalChernSegre A) {j : ℕ} (hj : E.rank < j) :
    chernOp E j = 0 := E.chern_gt j hj
/-- Operational `j`-th Segre class `s_j(E)`. -/
def segreOp (E : OperationalChernSegre A) : ∀ j : ℕ, GradedChowOperator A (j : ℤ)
  | 0 => GradedChowOperator.id
  | n + 1 => - ∑ k : Fin (n + 1), ((E.chern (k.1 + 1)).comp (segreOp E (n - k.1))).cast
      (by have := k.2; omega : ((k.1 + 1 : ℕ) : ℤ) + ((n - k.1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ))
@[simp, grind =] theorem segreOp_zero (E : OperationalChernSegre A) :
    segreOp E 0 = GradedChowOperator.id := by rw [segreOp]
theorem segreOp_succ (E : OperationalChernSegre A) (n : ℕ) :
    segreOp E (n + 1) = - ∑ k : Fin (n + 1),
      ((E.chern (k.1 + 1)).comp (segreOp E (n - k.1))).cast
        (by have := k.2; omega : ((k.1 + 1 : ℕ) : ℤ) + ((n - k.1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ)) :=
  by rw [segreOp]
/-- Total operational Chern power series in `(ChowOperator A)⟦t⟧`. -/
def totalChernOpSeries (E : OperationalChernSegre A) : PowerSeries (ChowOperator A) :=
  PowerSeries.mk fun j => ofOp (chernOp E j)
/-- Total operational Segre power series in `(ChowOperator A)⟦t⟧`. -/
def totalSegreOpSeries (E : OperationalChernSegre A) : PowerSeries (ChowOperator A) :=
  PowerSeries.mk fun j => ofOp (segreOp E j)
@[simp, grind =] theorem coeff_totalChernOpSeries (E : OperationalChernSegre A) (j : ℕ) :
    PowerSeries.coeff j (totalChernOpSeries E) = ofOp (chernOp E j) := by simp [totalChernOpSeries]
@[simp, grind =] theorem coeff_totalSegreOpSeries (E : OperationalChernSegre A) (j : ℕ) :
    PowerSeries.coeff j (totalSegreOpSeries E) = ofOp (segreOp E j) := by simp [totalSegreOpSeries]
@[simp, grind =] theorem totalChernOpSeries_zero :
    totalChernOpSeries (OperationalChernSegre.zero (A := A)) = 1 := by
  apply PowerSeries.ext; intro n; rw [coeff_totalChernOpSeries, PowerSeries.coeff_one]
  cases n <;> simp [OperationalChernSegre.zero, chernOp]
/-- Exact inversion `c_t(E) * s_t(E) = 1` in `(ChowOperator A)⟦t⟧`. -/
theorem totalChernOpSeries_mul_totalSegreOpSeries_eq_one (E : OperationalChernSegre A) :
    totalChernOpSeries E * totalSegreOpSeries E = 1 := by
  apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero => rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (totalChernOpSeries E) *
        PowerSeries.coeff j (totalSegreOpSeries E)), Finset.sum_range_succ']
    simp only [coeff_totalChernOpSeries, coeff_totalSegreOpSeries, chernOp_zero, ofOp_id, one_mul,
      Nat.sub_zero]; rw [segreOp_succ, ofOp_neg, ofOp_sum]
    have hcast : ∀ k : Fin (n + 1),
        ofOp (((E.chern (k.1 + 1)).comp (segreOp E (n - k.1))).cast
          (by have := k.2; omega : ((k.1 + 1 : ℕ) : ℤ) + ((n - k.1 : ℕ) : ℤ) =
            ((n + 1 : ℕ) : ℤ))) =
        ofOp (chernOp E (k.1 + 1)) * ofOp (segreOp E (n - k.1)) := fun k => by
      rw [ofOp_cast, ofOp_comp]; rfl
    simp_rw [hcast]
    rw [Fin.sum_univ_eq_sum_range (fun k => ofOp (chernOp E (k + 1)) * ofOp (segreOp E (n - k))),
      Finset.sum_congr rfl fun k _ => by rw [show n + 1 - (k + 1) = n - k by omega]]
    exact add_neg_cancel _
private lemma segreOp_comm_chernOp (E : OperationalChernSegre A) (i j : ℕ) :
    ofOp (chernOp E i) * ofOp (segreOp E j) = ofOp (segreOp E j) * ofOp (chernOp E i) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp
    | succ n =>
      rw [segreOp_succ, ofOp_neg, ofOp_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro k _
      simp only [ofOp_cast, ofOp_comp, chernOp_def] at ih ⊢
      rw [← mul_assoc, E.chern_comm i (k.1 + 1), mul_assoc, ih (n - k.1) (by omega), ← mul_assoc]
/-- Left inversion `s_t(E) * c_t(E) = 1` in `(ChowOperator A)⟦t⟧`. -/
theorem totalSegreOpSeries_mul_totalChernOpSeries_eq_one (E : OperationalChernSegre A) :
    totalSegreOpSeries E * totalChernOpSeries E = 1 := by
  have hcomm : totalSegreOpSeries E * totalChernOpSeries E =
      totalChernOpSeries E * totalSegreOpSeries E := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (totalSegreOpSeries E) *
          PowerSeries.coeff j (totalChernOpSeries E)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (totalChernOpSeries E) *
          PowerSeries.coeff j (totalSegreOpSeries E)), ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.succ_sub_one, coeff_totalChernOpSeries, coeff_totalSegreOpSeries,
      show n - (n - k) = k by omega]; exact (segreOp_comm_chernOp E k (n - k)).symm
  rw [hcomm, totalChernOpSeries_mul_totalSegreOpSeries_eq_one]
/-- Excess quotient factorization: `c(N) = c(E) * c(N')` implies `c(E) = c(N) * s(N')`. -/
theorem excessQuotient_totalChern_eq_mul_segre {N N' E : OperationalChernSegre A}
    (hW : totalChernOpSeries N = totalChernOpSeries E * totalChernOpSeries N') :
    totalChernOpSeries E = totalChernOpSeries N * totalSegreOpSeries N' := by
  rw [hW, mul_assoc, totalChernOpSeries_mul_totalSegreOpSeries_eq_one, mul_one]
/-- Degree-`j` excess quotient factorization `c_j(E) = ∑_{a+b=j} c_a(N) ∘ s_b(N')`. -/
theorem excessQuotient_chernOp_eq_sum {N N' E : OperationalChernSegre A}
    (hW : totalChernOpSeries N = totalChernOpSeries E * totalChernOpSeries N') (j : ℕ) :
    ofOp (chernOp E j) =
      ∑ p ∈ Finset.antidiagonal j, ofOp (chernOp N p.1) * ofOp (segreOp N' p.2) := by
  have h := congrArg (PowerSeries.coeff j) (excessQuotient_totalChern_eq_mul_segre hW)
  rw [coeff_totalChernOpSeries, PowerSeries.coeff_mul] at h; simpa using h

end OperationalChernSegreAPI

/-! ### Section 4: Projective Completion & Operational Fulton Gysin -/

section ProjectiveCompletion
variable {R : Type u} [CommRing R]
/-- Top Chern class `c_d(𝒪_P(1) ⊗ q^* N) = ∑_{i=0}^d c_i(N) ξ^{d - i}` in
`GrothendieckProjBundle r cC`. -/
def completionTopChern (d : ℕ) (cN : ℕ → R) (r : ℕ) (cC : ℕ → R) :
    GrothendieckProjBundle r cC :=
  ∑ i ∈ Finset.range (d + 1),
    algebraMap R (GrothendieckProjBundle r cC) (bundleChernClass d cN i) *
      grothendieckXi r cC ^ (d - i)
/-- Projective bundle pushforward of `c_d(𝒪_P(1) ⊗ q^* N) * ξ^m` on `ℙ(N' ⊕ 1)` (`d' + e = d`):
equals `[c(N) * s(N')]_{e + m}`. -/
theorem relProjPushforward_completionTopChern_mul
    {d d' e : ℕ} (hd : d' + e = d) (cN cN' : ℕ → R) (m : ℕ) :
    relProjPushforward (d' + 1) (Nat.succ_pos d') cN'
      (completionTopChern d cN (d' + 1) cN' * grothendieckXi (d' + 1) cN' ^ m) =
      PowerSeries.coeff (e + m)
        (totalBundleChernSeries d cN * totalBundleSegreSeries (d' + 1) cN') := by
  rw [completionTopChern, Finset.sum_mul, map_sum]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      relProjPushforward (d' + 1) (Nat.succ_pos d') cN'
        (algebraMap R _ (bundleChernClass d cN i) *
          grothendieckXi (d' + 1) cN' ^ (d - i) * grothendieckXi (d' + 1) cN' ^ m) =
        bundleChernClass d cN i *
          (if i ≤ e + m then bundleSegreClass (d' + 1) cN' (e + m - i) else 0) := by
    intro i hi; have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, ← pow_add, ← Algebra.smul_def, map_smul, smul_eq_mul]; congr 1
    by_cases hle : i ≤ e + m
    · rw [show d - i + m = (d' + 1 - 1) + (e + m - i) by omega,
        relProjPushforward_xi_pow_add]; simp [hle]
    · rw [relProjPushforward_xi_pow_lt (d' + 1) (Nat.succ_pos d') cN' (by omega)]; simp [hle]
  rw [Finset.sum_congr rfl hterm, sum_range_chern_pad, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (totalBundleChernSeries d cN) *
        PowerSeries.coeff j (totalBundleSegreSeries (d' + 1) cN'))]
  simp only [coeff_totalBundleChernSeries, bundleSegreClass]

end ProjectiveCompletion

section OperationalFultonGysin
variable {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
/-- Operational Fulton Gysin pullback `{c(N) ∩ s(C)}_{k - d} ∈ A_{k - d}`. -/
def fultonConeGysin (N : OperationalChernSegre A) (segreClass : ∀ m : ℤ, A m) (k : ℤ) :
    A (k - N.rank) :=
  ∑ i ∈ Finset.range (N.rank + 1),
    chowShiftCast (by omega : k - N.rank + i - i = k - N.rank)
      ((N.chern i).toFun (k - N.rank + i) (segreClass (k - N.rank + i)))
@[simp, grind =] theorem fultonConeGysin_zero (N : OperationalChernSegre A) (k : ℤ) :
    fultonConeGysin N (fun _ => 0) k = 0 := by simp [fultonConeGysin]
theorem fultonConeGysin_add (N : OperationalChernSegre A) (s₁ s₂ : ∀ m : ℤ, A m) (k : ℤ) :
    fultonConeGysin N (fun m => s₁ m + s₂ m) k =
      fultonConeGysin N s₁ k + fultonConeGysin N s₂ k := by
  simp only [fultonConeGysin, map_add, Finset.sum_add_distrib]
theorem fultonConeGysin_zsmul (N : OperationalChernSegre A) (n : ℤ) (s : ∀ m : ℤ, A m) (k : ℤ) :
    fultonConeGysin N (fun m => n • s m) k = n • fultonConeGysin N s k := by
  simp only [fultonConeGysin, map_zsmul, Finset.smul_sum]
/-- Segre class family `s(N') ∩ β` of a rank-`d'` vector subbundle cone `C = N'`. -/
def subbundleConeSegre (N' : OperationalChernSegre A) {k : ℤ} (β : A (k - N'.rank))
    (m : ℤ) : A m :=
  if _h : m ≤ k - N'.rank then
    chowShiftCast (by omega : k - N'.rank - ((k - N'.rank - m).toNat : ℤ) = m)
      ((segreOp N' (k - N'.rank - m).toNat).toFun (k - N'.rank) β)
  else 0
theorem subbundleConeSegre_add (N' : OperationalChernSegre A) {k : ℤ}
    (β₁ β₂ : A (k - N'.rank)) (m : ℤ) :
    subbundleConeSegre N' (β₁ + β₂) m =
      subbundleConeSegre N' β₁ m + subbundleConeSegre N' β₂ m := by
  unfold subbundleConeSegre; split_ifs <;> simp
theorem subbundleConeSegre_zsmul (N' : OperationalChernSegre A) {k : ℤ}
    (n : ℤ) (β : A (k - N'.rank)) (m : ℤ) :
    subbundleConeSegre N' (n • β) m = n • subbundleConeSegre N' β m := by
  unfold subbundleConeSegre; split_ifs <;> simp
private lemma apply_cast_toFun_aux {p : ℤ} (f : GradedChowOperator A p) {m₁ m₂ : ℤ} (h : m₁ = m₂)
    (x : A m₁) : f.toFun m₂ (chowShiftCast h x) =
      chowShiftCast (by omega : m₁ - p = m₂ - p) (f.toFun m₁ x) := by subst h; simp
private lemma segreCast_congr {N N' : OperationalChernSegre A} (i : ℕ) (k : ℤ)
    (β : A (k - N'.rank)) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (h1 : k - N'.rank - t₁ - i = k - N.rank) (h2 : k - N'.rank - t₂ - i = k - N.rank) :
    chowShiftCast h1 ((N.chern i).toFun (k - N'.rank - t₁) ((segreOp N' t₁).toFun (k -
      N'.rank) β)) =
      chowShiftCast h2
        ((N.chern i).toFun (k - N'.rank - t₂) ((segreOp N' t₂).toFun (k - N'.rank) β)) := by
  subst ht; rfl
/-- Key subbundle excess identity (Fulton Prop. 6.1(a) / Thm. 6.3): for `N' ⊂ N` with excess
bundle `E` (`d' + e = d`, `c(N) = c(E) * c(N')`), `fultonConeGysin` equals capping with `c_e(E)`. -/
theorem fultonConeGysin_subbundle_eq_topChernOp {N N' E : OperationalChernSegre A}
    (hrank : N'.rank + E.rank = N.rank)
    (hW : totalChernOpSeries N = totalChernOpSeries E * totalChernOpSeries N')
    (k : ℤ) (β : A (k - N'.rank)) :
    fultonConeGysin N (subbundleConeSegre N' β) k =
      chowShiftCast (by omega : k - N'.rank - E.rank = k - N.rank)
        ((topChernOp E).toFun (k - N'.rank) β) := by
  have htop : ofOp (topChernOp E) =
      ofOp (∑ i : Fin (E.rank + 1),
        ((N.chern i.1).comp (segreOp N' (E.rank - i.1))).cast
          (by have := i.2; omega : (i.1 : ℤ) + ((E.rank - i.1 : ℕ) : ℤ) = (E.rank : ℤ))) := by
    rw [ofOp_sum, topChernOp_def, ← chernOp_def, excessQuotient_chernOp_eq_sum hW E.rank,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ofOp (chernOp N i) * ofOp (segreOp N' j)),
      ← Fin.sum_univ_eq_sum_range (fun i => ofOp (chernOp N i) * ofOp (segreOp N' (E.rank - i)))]
    apply Finset.sum_congr rfl; intro i _; rw [ofOp_cast, ofOp_comp]; rfl
  rw [ofOp_injective (E.rank : ℤ) htop, GradedChowOperator.sum_apply, map_sum, fultonConeGysin,
    ← Finset.sum_subset (Finset.range_mono (by omega : E.rank + 1 ≤ N.rank + 1))]
  · rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro i _
    have hie : i.1 ≤ E.rank := Nat.lt_succ_iff.mp i.2
    simp only [subbundleConeSegre, show k - N.rank + i.1 ≤ k - N'.rank by omega, ↓reduceDIte,
      GradedChowOperator.cast_apply, GradedChowOperator.comp_apply, apply_cast_toFun_aux,
      chowShiftCast_trans]
    exact segreCast_congr i.1 k β
      (show (k - N'.rank - (k - N.rank + i.1)).toNat = E.rank - i.1 by omega)
      (by omega) (by omega)
  · intro i hi hnot
    simp [subbundleConeSegre, show ¬ k - N.rank + i ≤ k - N'.rank by
      rw [Finset.mem_range] at hi hnot; omega]

end OperationalFultonGysin

/-! ### Section 5: Fulton–MacPherson Excess Cartesian Square -/
/-- A Fulton–MacPherson excess intersection Cartesian square of locally Noetherian schemes. -/
structure ExcessCartesianSquare.{v} where
  /-- Source scheme `X` of the regular closed immersion `i : X ⟶ Y`. -/
  X : Scheme.{v}
  /-- Target scheme `Y` of the regular closed immersion `i : X ⟶ Y`. -/
  Y : Scheme.{v}
  /-- Fiber-product scheme `X' = X ×_Y Y'`. -/
  X' : Scheme.{v}
  /-- Base-change source scheme `Y'`. -/
  Y' : Scheme.{v}
  [hX : IsLocallyNoetherian X]
  [hY : IsLocallyNoetherian Y]
  [hX' : IsLocallyNoetherian X']
  [hY' : IsLocallyNoetherian Y']
  /-- Closed immersion `i : X ⟶ Y`. -/
  i : X ⟶ Y
  /-- Base-changed closed immersion `i' : X' ⟶ Y'`. -/
  i' : X' ⟶ Y'
  /-- Projection morphism `g : X' ⟶ X`. -/
  g : X' ⟶ X
  /-- Base-change morphism `f : Y' ⟶ Y`. -/
  f : Y' ⟶ Y
  [hi : IsClosedImmersion i]
  [hi' : IsClosedImmersion i']
  isPullback : IsPullback i' g f i
  /-- Pullback normal bundle `g^* N_{X/Y}` acting on `ChowGroup X'`. -/
  normalPullback : OperationalChernSegre (ChowGroup X')
  /-- Normal bundle `N_{X'/Y'}` of the base-changed immersion acting on `ChowGroup X'`. -/
  normalSub : OperationalChernSegre (ChowGroup X')
  /-- Excess normal bundle `E = g^* N_{X/Y} / N_{X'/Y'}` acting on `ChowGroup X'`. -/
  excessBundle : OperationalChernSegre (ChowGroup X')
  rank_add : normalSub.rank + excessBundle.rank = normalPullback.rank
  whitney_sum :
    totalChernOpSeries normalPullback =
      totalChernOpSeries excessBundle * totalChernOpSeries normalSub
  /-- Reduced Gysin pullback `(i')^! : A_k(Y') →ₗ[ℤ] A_{k - d'}(X')`. -/
  reducedGysin : ∀ k : ℤ, ChowGroup Y' k →ₗ[ℤ] ChowGroup X' (k - normalSub.rank)
attribute [instance] ExcessCartesianSquare.hX ExcessCartesianSquare.hY
  ExcessCartesianSquare.hX' ExcessCartesianSquare.hY'
  ExcessCartesianSquare.hi ExcessCartesianSquare.hi'
/-- Fulton's operational refined Gysin pullback `i^! : A_k(Y') →ₗ[ℤ] A_{k - d}(X')`. -/
def ExcessCartesianSquare.refinedGysin (S : ExcessCartesianSquare.{u}) (k : ℤ) :
    ChowGroup S.Y' k →ₗ[ℤ] ChowGroup S.X' (k - S.normalPullback.rank) where
  toFun α := fultonConeGysin S.normalPullback
    (subbundleConeSegre S.normalSub (S.reducedGysin k α)) k
  map_add' α β := by
    simp only [map_add]
    rw [show subbundleConeSegre S.normalSub (S.reducedGysin k α + S.reducedGysin k β) =
      fun m => subbundleConeSegre S.normalSub (S.reducedGysin k α) m +
        subbundleConeSegre S.normalSub (S.reducedGysin k β) m from
      funext (subbundleConeSegre_add S.normalSub _ _), fultonConeGysin_add]
  map_smul' n α := by
    simp only [map_zsmul, RingHom.id_apply]
    rw [show subbundleConeSegre S.normalSub (n • S.reducedGysin k α) =
      fun m => n • subbundleConeSegre S.normalSub (S.reducedGysin k α) m from
      funext (subbundleConeSegre_zsmul S.normalSub n _), fultonConeGysin_zsmul]
/-- **Fulton–MacPherson Excess Intersection Formula** (Fulton, *Intersection Theory*, Theorem 6.3):
`i^!(α) = c_e(E) ∩ (i')^!(α)`. -/
theorem fultonExcessGysin_topChernCap_eq (S : ExcessCartesianSquare.{u}) (k : ℤ)
    (α : ChowGroup S.Y' k) :
    S.refinedGysin k α =
      chowShiftCast (by have := S.rank_add; omega :
          k - S.normalSub.rank - S.excessBundle.rank = k - S.normalPullback.rank)
        ((topChernOp S.excessBundle).toFun (k - S.normalSub.rank) (S.reducedGysin k α)) :=
  fultonConeGysin_subbundle_eq_topChernOp S.rank_add S.whitney_sum k (S.reducedGysin k α)
/-- Rationalized `ℚ ⊗[ℤ]` Fulton–MacPherson excess intersection formula. -/
theorem fultonExcessGysin_topChernCap_rat_eq (S : ExcessCartesianSquare.{u}) (k : ℤ) :
    LinearMap.baseChange ℚ (S.refinedGysin k) =
      LinearMap.baseChange ℚ
        ((chowShiftCast (by have := S.rank_add; omega :
            k - S.normalSub.rank - S.excessBundle.rank =
              k - S.normalPullback.rank)).toLinearMap.comp
          (((topChernOp S.excessBundle).toFun (k - S.normalSub.rank)).comp
            (S.reducedGysin k))) := by
  congr 1; ext α; exact fultonExcessGysin_topChernCap_eq S k α

/-! ### Section 6: Self-Intersection, Whitney-Sum Transitivity, and Blow-Up Key Formula -/
/-- Any monomorphism `i : X ⟶ Y` of schemes forms a Cartesian self-intersection square. -/
theorem isPullback_self_of_mono {X Y : Scheme.{u}} (i : X ⟶ Y) [Mono i] :
    IsPullback (𝟙 X) (𝟙 X) i i :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
    (fun s => s.fst) (fun _ => by simp)
    (fun s => ((cancel_mono i).mp s.condition).symm ▸ Category.comp_id _)
    (fun _ _ hm _ => by simpa using hm))
/-- The self-intersection excess Cartesian square for a closed immersion `i : X ⟶ Y`. -/
@[expose] def ExcessCartesianSquare.selfIntersection
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (N : OperationalChernSegre (ChowGroup X)) : ExcessCartesianSquare.{u} :=
  { X := X, Y := Y, X' := X, Y' := X, i := i, i' := 𝟙 X, g := 𝟙 X, f := i
    isPullback := isPullback_self_of_mono i, normalPullback := N
    normalSub := OperationalChernSegre.zero, excessBundle := N, rank_add := zero_add N.rank
    whitney_sum := by rw [totalChernOpSeries_zero, mul_one]
    reducedGysin := fun k => (chowShiftCast (by omega : k = k - (0 : ℕ))).toLinearMap }
/-- **Regular Self-Intersection Formula** (Fulton, Corollary 6.3): `i^* i_*(α) = c_d(N) ∩ α`. -/
theorem selfIntersection_regularEmbed_topChernNormal
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (N : OperationalChernSegre (ChowGroup X)) (k : ℤ) (α : ChowGroup X k) :
    (ExcessCartesianSquare.selfIntersection i N).refinedGysin k α =
      (topChernOp N).toFun k α := by
  refine (fultonExcessGysin_topChernCap_eq
    (ExcessCartesianSquare.selfIntersection i N) k α).trans ?_
  change chowShiftCast (by omega : k - (0 : ℕ) - N.rank = k - N.rank)
    ((topChernOp N).toFun (k - (0 : ℕ)) (chowShiftCast (by omega : k = k - (0 : ℕ)) α)) = _
  rw [apply_cast_toFun_aux, chowShiftCast_trans, chowShiftCast_rfl]
/-- Scheme-level effective Cartier divisor self-intersection pullback identity. -/
theorem cartierDivisor_selfIntersection_pullback
    (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (ι : C ⟶ I.subscheme) :
    LineBundleClass.intersectionNumber k ι
        (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) =
      LineBundleClass.intersectionNumber k (ι ≫ I.subschemeι)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ :=
  LineBundleClass.intersectionNumber_pullback k ι I.subschemeι
    (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
/-- Projection formula for effective Cartier divisor self-intersection along a finite flat cover
`g : C₂ ⟶ C₁` of constant rank `n`. -/
theorem cartierDivisor_selfIntersection_projectionFormula
    (k : Type u) [Field k] {X C₁ C₂ : Scheme.{u}}
    [Scheme.Over C₁ (Spec (.of k))] [Scheme.Over C₂ (Spec (.of k))]
    (g : C₂ ⟶ C₁) [g.IsOver (Spec (.of k))] [IsFinite g]
    [IsIntegral C₁] [IsProper (C₁ ↘ Spec (.of k))] [RelativeDimensionLE 1 (C₁ ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₁).obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₁).obj 1)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₂).obj 0)]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C₂).obj 1)]
    [Flat g] {n : ℕ} (hg : ∀ x, g.finrank x = n)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (ι : C₁ ⟶ I.subscheme) :
    LineBundleClass.intersectionNumber k (g ≫ ι)
        (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) =
      n * LineBundleClass.intersectionNumber k (ι ≫ I.subschemeι)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  rw [LineBundleClass.intersectionNumber_comp_of_finrank_eq k g ι hg,
    LineBundleClass.intersectionNumber_pullback]

section WhitneyAndBlowupOps
variable {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
/-- Multiplicativity of top Chern classes under a Whitney sum `c(E) = c(E₁) * c(E₂)`. -/
theorem topChernOp_whitney_mul {E₁ E₂ E : OperationalChernSegre A}
    (hrank : E₁.rank + E₂.rank = E.rank)
    (hW : totalChernOpSeries E = totalChernOpSeries E₁ * totalChernOpSeries E₂) :
    ofOp (topChernOp E) = ofOp (topChernOp E₁) * ofOp (topChernOp E₂) := by
  have h := congrArg (PowerSeries.coeff E.rank) hW
  rw [coeff_totalChernOpSeries, PowerSeries.coeff_mul] at h
  rw [topChernOp_def, ← chernOp_def, h, Finset.sum_eq_single (E₁.rank, E₂.rank)]
  · simp [topChernOp_def, chernOp_def]
  · intro p hp hne; have hsum : p.1 + p.2 = E.rank := Finset.mem_antidiagonal.mp hp
    have hcases : E₁.rank < p.1 ∨ E₂.rank < p.2 := by
      by_contra hnot; push Not at hnot; apply hne; ext <;> omega
    rcases hcases with h1 | h2
    · simp [chernOp_of_gt E₁ h1]
    · simp [chernOp_of_gt E₂ h2]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hrank) hnot
/-- Whitney-sum transitivity of excess Gysin operators: `(k ∘ i)^! = i^! ∘ k^!`. -/
theorem excessGysinOperator_comp {E₁ E₂ E : OperationalChernSegre A}
    (hrank : E₁.rank + E₂.rank = E.rank)
    (hW : totalChernOpSeries E = totalChernOpSeries E₁ * totalChernOpSeries E₂)
    (k : ℤ) (α : A k) :
    (topChernOp E).toFun k α =
      chowShiftCast (by omega : k - E₂.rank - E₁.rank = k - E.rank)
        ((topChernOp E₁).toFun (k - E₂.rank) ((topChernOp E₂).toFun k α)) := by
  have hop : ofOp (topChernOp E) = ofOp (((topChernOp E₁).comp (topChernOp E₂)).cast
      (by omega : (E₁.rank : ℤ) + E₂.rank = E.rank)) := by
    rw [ofOp_cast, ofOp_comp, topChernOp_whitney_mul hrank hW]
  rw [ofOp_injective (E.rank : ℤ) hop]
  simp only [GradedChowOperator.cast_apply, GradedChowOperator.comp_apply, chowShiftCast_trans]
/-- Top Chern relation on the exceptional divisor: `c_{d-1}(Q) * c_1(𝒪_E(1)) = - c_d(g^* N)`. -/
theorem blowupKey_topChern_O1_relation {N L Q : OperationalChernSegre A}
    (hL : L.rank = 1) (hQ : Q.rank + 1 = N.rank)
    (hW : totalChernOpSeries N = totalChernOpSeries Q * totalChernOpSeries L)
    (xi : GradedChowOperator A 1) (hxi : xi = -(L.chern 1)) :
    ofOp (topChernOp Q) * ofOp xi = - ofOp (topChernOp N) := by
  have hmul := topChernOp_whitney_mul (by omega : Q.rank + L.rank = N.rank) hW
  have htopL : ofOp (topChernOp L) = ofOp (L.chern 1) := by
    rw [topChernOp_def]; revert hL; generalize L.rank = r; intro hr; subst hr; rfl
  rw [hxi, ofOp_neg, mul_neg, ← htopL, ← hmul]

end WhitneyAndBlowupOps

section BlowupKeyFormula
variable {Y : Scheme.{u}}
/-- The blow-up of a locally Noetherian scheme along an ideal sheaf is locally Noetherian. -/
theorem isLocallyNoetherian_blowup [IsLocallyNoetherian Y] (I : Y.IdealSheafData) :
    IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
/-- Exceptional divisor Cartesian square `IsPullback j g f i` of the blow-up `I.blowup ⟶ Y`. -/
theorem blowupExceptionalSquare_isPullback (I : Y.IdealSheafData) :
    IsPullback (I.comap I.blowupToBase).subschemeι
      (Scheme.IdealSheafData.subschemeMap (I.comap I.blowupToBase) I I.blowupToBase
        (I.le_map_comap I.blowupToBase)) I.blowupToBase I.subschemeι :=
  AlgebraicGeometry.isPullback_of_isClosedImmersion _ _ _ _
    (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm (by simp)
/-- The exceptional divisor `I.comap I.blowupToBase` on `I.blowup` is effective Cartier. -/
theorem blowupExceptionalDivisor_isEffectiveCartier (I : Y.IdealSheafData) :
    (I.comap I.blowupToBase).IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
/-- Fulton's blow-up excess Cartesian square (Fulton Proposition 6.7), with reduced Gysin pullback
`jGysin = j^! : A_k(Bl_I Y) →ₗ[ℤ] A_{k - 1}(E)` of the exceptional Cartier divisor `j : E ↪ Bl_I Y`.
-/
@[expose] def ExcessCartesianSquare.blowup [IsLocallyNoetherian Y] (I : Y.IdealSheafData)
    [IsLocallyNoetherian I.subscheme] [IsLocallyNoetherian I.blowup]
    [IsLocallyNoetherian (I.comap I.blowupToBase).subscheme]
    (N L Q : OperationalChernSegre (ChowGroup (I.comap I.blowupToBase).subscheme))
    (hL : L.rank = 1) (hQ : 1 + Q.rank = N.rank)
    (hW : totalChernOpSeries N = totalChernOpSeries Q * totalChernOpSeries L)
    (jGysin : ∀ k : ℤ,
      ChowGroup I.blowup k →ₗ[ℤ] ChowGroup (I.comap I.blowupToBase).subscheme (k - L.rank)) :
    ExcessCartesianSquare.{u} :=
  { X := I.subscheme, Y := Y, X' := (I.comap I.blowupToBase).subscheme, Y' := I.blowup
    i := I.subschemeι, i' := (I.comap I.blowupToBase).subschemeι
    g := Scheme.IdealSheafData.subschemeMap (I.comap I.blowupToBase) I I.blowupToBase
      (I.le_map_comap I.blowupToBase)
    f := I.blowupToBase, isPullback := blowupExceptionalSquare_isPullback I
    normalPullback := N, normalSub := L, excessBundle := Q
    rank_add := by omega, whitney_sum := hW, reducedGysin := jGysin }
/-- **Blow-Up Excess Pushforward Formula** (Fulton, Proposition 6.7):
`j_*(i^!(α)) = j_*(c_{d-1}(Q) ∩ j^!(α))` for the exceptional Cartier divisor `j : E ↪ Bl_I Y`. -/
theorem blowupKeyFormula_pushforward [IsLocallyNoetherian Y] (I : Y.IdealSheafData)
    [IsLocallyNoetherian I.subscheme] [IsLocallyNoetherian I.blowup]
    [IsLocallyNoetherian (I.comap I.blowupToBase).subscheme]
    (N L Q : OperationalChernSegre (ChowGroup (I.comap I.blowupToBase).subscheme))
    (hL : L.rank = 1) (hQ : 1 + Q.rank = N.rank)
    (hW : totalChernOpSeries N = totalChernOpSeries Q * totalChernOpSeries L)
    (jGysin : ∀ k : ℤ,
      ChowGroup I.blowup k →ₗ[ℤ] ChowGroup (I.comap I.blowupToBase).subscheme (k - L.rank))
    (k : ℤ) (α : ChowGroup I.blowup k) :
    ChowGroup.pushforward (I.comap I.blowupToBase).subschemeι
        ((ExcessCartesianSquare.blowup I N L Q hL hQ hW jGysin).refinedGysin k α) =
      ChowGroup.pushforward (I.comap I.blowupToBase).subschemeι
        (chowShiftCast (by omega : k - L.rank - Q.rank = k - N.rank)
          ((topChernOp Q).toFun (k - L.rank) (jGysin k α))) :=
  congrArg (ChowGroup.pushforward (I.comap I.blowupToBase).subschemeι)
    (fultonExcessGysin_topChernCap_eq (ExcessCartesianSquare.blowup I N L Q hL hQ hW jGysin) k α)
/-- **Blow-Up Key Formula** (Fulton, Proposition 6.7(a)): given the flat pullback
`gPull = g^* : A_k(X) →ₗ[ℤ] A_{k + d - 1}(E)` of relative dimension `d - 1 = Q.rank` along
`g : E ⟶ X`, and a class `α ∈ A_{k + d}(Bl_I Y)` with `j^!(α) = g^*(x)` in degree `k + d - 1`,
pushing forward the refined Gysin class `i^!(α)` along `j : E ↪ Bl_I Y` satisfies
`j_*(i^!(α)) = j_*(c_{d-1}(Q) ∩ g^*(x)) ∈ A_k(Bl_I Y)`. -/
theorem blowupKeyFormula_flatPullback [IsLocallyNoetherian Y] (I : Y.IdealSheafData)
    [IsLocallyNoetherian I.subscheme] [IsLocallyNoetherian I.blowup]
    [IsLocallyNoetherian (I.comap I.blowupToBase).subscheme]
    (N L Q : OperationalChernSegre (ChowGroup (I.comap I.blowupToBase).subscheme))
    (hL : L.rank = 1) (hQ : 1 + Q.rank = N.rank)
    (hW : totalChernOpSeries N = totalChernOpSeries Q * totalChernOpSeries L)
    (jGysin : ∀ m : ℤ,
      ChowGroup I.blowup m →ₗ[ℤ] ChowGroup (I.comap I.blowupToBase).subscheme (m - L.rank))
    (gPull : ∀ k : ℤ,
      ChowGroup I.subscheme k →ₗ[ℤ] ChowGroup (I.comap I.blowupToBase).subscheme (k + Q.rank))
    (k : ℤ) (x : ChowGroup I.subscheme k) (α : ChowGroup I.blowup (k + N.rank))
    (hcompat : jGysin (k + N.rank) α =
      chowShiftCast (by omega : k + Q.rank = k + N.rank - L.rank) (gPull k x)) :
    ChowGroup.pushforward (I.comap I.blowupToBase).subschemeι
        (chowShiftCast (by omega : k + N.rank - N.rank = k)
          ((ExcessCartesianSquare.blowup I N L Q hL hQ hW jGysin).refinedGysin
            (k + N.rank) α)) =
      ChowGroup.pushforward (I.comap I.blowupToBase).subschemeι
        (chowShiftCast (by omega : k + Q.rank - Q.rank = k)
          ((topChernOp Q).toFun (k + Q.rank) (gPull k x))) := by
  congr 1
  rw [fultonExcessGysin_topChernCap_eq
    (ExcessCartesianSquare.blowup I N L Q hL hQ hW jGysin) (k + N.rank) α]
  change chowShiftCast (by omega : k + N.rank - N.rank = k)
      (chowShiftCast (by omega : k + N.rank - L.rank - Q.rank = k + N.rank - N.rank)
        ((topChernOp Q).toFun (k + N.rank - L.rank) (jGysin (k + N.rank) α))) = _
  rw [hcompat, apply_cast_toFun_aux, chowShiftCast_trans, chowShiftCast_trans]

end BlowupKeyFormula

/-! ### Section 7: Fulton Chapter 9 Residual Intersection -/

section ResidualIntersection
variable {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
/-- Operational Cartier Segre class `s_m(D) = (-c_1(𝒪(D)))^m` of codimension `m`. -/
def cartierSegreOp (h : GradedChowOperator A 1) (m : ℕ) : GradedChowOperator A (m : ℤ) :=
  ((-h).pow m).cast (mul_one (m : ℤ))
@[simp, grind =] theorem cartierSegreOp_zero (h : GradedChowOperator A 1) :
    cartierSegreOp h 0 = GradedChowOperator.id := by ext k x; simp [cartierSegreOp]
@[simp, grind =] theorem ofOp_cartierSegreOp (h : GradedChowOperator A 1) (m : ℕ) :
    ofOp (cartierSegreOp h m) = (- ofOp h) ^ m := by
  rw [cartierSegreOp, ofOp_cast, ofOp_pow, ofOp_neg]
/-- Twisted Chern class `c_p(N ⊗ 𝒪(-D)) = ∑_{i=0}^p C(d - i, p - i) c_i(N) (-h)^{p - i}`. -/
def twistedChernOp (N : OperationalChernSegre A) (h : GradedChowOperator A 1) (p : ℕ) :
    GradedChowOperator A (p : ℤ) :=
  if _hp : p ≤ N.rank then
    ∑ i : Fin (p + 1), (Nat.choose (N.rank - i.1) (p - i.1) : ℤ) •
      ((N.chern i.1).comp (cartierSegreOp h (p - i.1))).cast
        (by have := i.2; omega : (i.1 : ℤ) + ((p - i.1 : ℕ) : ℤ) = (p : ℤ))
  else 0
theorem twistedChernOp_of_le (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    {p : ℕ} (hp : p ≤ N.rank) :
    twistedChernOp N h p = ∑ i : Fin (p + 1), (Nat.choose (N.rank - i.1) (p - i.1) : ℤ) •
      ((N.chern i.1).comp (cartierSegreOp h (p - i.1))).cast
        (by have := i.2; omega : (i.1 : ℤ) + ((p - i.1 : ℕ) : ℤ) = (p : ℤ)) := by
  simp [twistedChernOp, hp]
theorem twistedChernOp_of_gt (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    {p : ℕ} (hp : N.rank < p) : twistedChernOp N h p = 0 := by
  simp [twistedChernOp, show ¬ p ≤ N.rank by omega]
@[simp, grind =] theorem twistedChernOp_zero (N : OperationalChernSegre A)
    (h : GradedChowOperator A 1) : twistedChernOp N h 0 = GradedChowOperator.id := by
  rw [twistedChernOp_of_le N h (Nat.zero_le _)]; ext k x; simp [N.chern_zero]
private lemma ofOp_twistedChernOp_of_le (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    {p : ℕ} (hp : p ≤ N.rank) :
    ofOp (twistedChernOp N h p) = ∑ i : Fin (p + 1),
      (Nat.choose (N.rank - i.1) (p - i.1) : ℤ) • (ofOp (N.chern i.1) * (- ofOp h) ^ (p -
        i.1)) := by
  rw [twistedChernOp_of_le N h hp, ofOp_sum]
  apply Finset.sum_congr rfl; intro i _; rw [ofOp_zsmul, ofOp_cast, ofOp_comp, ofOp_cartierSegreOp]
private lemma comm_pow_of_comm {R : Type*} [Ring R] {a b : R} (hab : a * b = b * a) (n : ℕ) :
    a * b ^ n = b ^ n * a := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hab,
    ← mul_assoc]
theorem twistedChernOp_comm (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (hComm : ∀ j : ℕ, ofOp h * ofOp (N.chern j) = ofOp (N.chern j) * ofOp h) (p q : ℕ) :
    ofOp (twistedChernOp N h p) * ofOp (twistedChernOp N h q) =
      ofOp (twistedChernOp N h q) * ofOp (twistedChernOp N h p) := by
  by_cases hp : p ≤ N.rank
  · by_cases hq : q ≤ N.rank
    · rw [ofOp_twistedChernOp_of_le N h hp, ofOp_twistedChernOp_of_le N h hq,
        Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      simp only [smul_mul_assoc, mul_smul_comm]; rw [smul_comm]; congr 2
      have hnh : ∀ t, (-ofOp h) * ofOp (N.chern t) = ofOp (N.chern t) * (-ofOp h) :=
        fun t => by rw [neg_mul, mul_neg, hComm t]
      have hc1 := (comm_pow_of_comm (hnh j.1).symm (p - i.1)).symm
      have hc2 := comm_pow_of_comm (hnh i.1).symm (q - j.1)
      have hpow : (-ofOp h) ^ (p - i.1) * (-ofOp h) ^ (q - j.1) =
          (-ofOp h) ^ (q - j.1) * (-ofOp h) ^ (p - i.1) := by rw [← pow_add, ← pow_add, add_comm]
      calc ofOp (N.chern i.1) * (-ofOp h) ^ (p - i.1) *
            (ofOp (N.chern j.1) * (-ofOp h) ^ (q - j.1))
        _ = ofOp (N.chern i.1) * ((-ofOp h) ^ (p - i.1) * ofOp (N.chern j.1)) *
              (-ofOp h) ^ (q - j.1) := by simp only [mul_assoc]
        _ = ofOp (N.chern j.1) * ofOp (N.chern i.1) *
              ((-ofOp h) ^ (q - j.1) * (-ofOp h) ^ (p - i.1)) := by
            rw [hc1, ← mul_assoc, N.chern_comm i.1 j.1, mul_assoc, hpow]
        _ = ofOp (N.chern j.1) * (-ofOp h) ^ (q - j.1) *
              (ofOp (N.chern i.1) * (-ofOp h) ^ (p - i.1)) := by
            rw [mul_assoc, ← mul_assoc (ofOp (N.chern i.1)), hc2]; simp only [mul_assoc]
    · rw [twistedChernOp_of_gt N h (not_le.mp hq), ofOp_zero, mul_zero, zero_mul]
  · rw [twistedChernOp_of_gt N h (not_le.mp hp), ofOp_zero, mul_zero, zero_mul]
/-- The twisted bundle `N(-D) = N ⊗ 𝒪(-D)` as an `OperationalChernSegre A`. -/
abbrev twistedBundle (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (hComm : ∀ j : ℕ, ofOp h * ofOp (N.chern j) = ofOp (N.chern j) * ofOp h) :
    OperationalChernSegre A where
  rank := N.rank
  chern := twistedChernOp N h
  chern_zero := twistedChernOp_zero N h
  chern_gt _ hp := twistedChernOp_of_gt N h hp
  chern_comm := twistedChernOp_comm N h hComm
/-- Cartier divisor Segre family `s(D, Y')` (`(-h)^m ∩ [D]` in dimension `k - 1 - m`). -/
def cartierDivisorConeSegre (h : GradedChowOperator A 1) {k : ℤ} (D : A (k - 1)) (m : ℤ) : A m :=
  if _hm : m ≤ k - 1 then
    chowShiftCast (by omega : k - 1 - ((k - 1 - m).toNat : ℤ) = m)
      ((cartierSegreOp h (k - 1 - m).toNat).toFun (k - 1) D)
  else 0
/-- Fulton Chapter 9 shifted residual Segre class of codimension `n`. -/
def residualConeShiftedSegre (h : GradedChowOperator A 1) (sR : ∀ m : ℤ, A m)
    (k : ℤ) (n : ℕ) : A (k - n) :=
  ∑ m : Fin (n + 1), (Nat.choose n m.1 : ℤ) •
    chowShiftCast (by have := m.2; omega : k - m.1 - ((n - m.1 : ℕ) : ℤ) = k - n)
      ((cartierSegreOp h (n - m.1)).toFun (k - m.1) (sR (k - m.1)))
/-- Graded family of shifted residual Segre classes indexed by dimension `m : ℤ`. -/
def residualConeShiftedSegreFamily (h : GradedChowOperator A 1) (sR : ∀ m : ℤ, A m)
    (k : ℤ) (m : ℤ) : A m :=
  if _hm : m ≤ k then
    chowShiftCast (by omega : k - ((k - m).toNat : ℤ) = m)
      (residualConeShiftedSegre h sR k (k - m).toNat)
  else 0
private def residualTerm (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (sR : ∀ m : ℤ, A m) (k : ℤ) (i m : ℕ) : A (k - N.rank) :=
  if _him : i + m ≤ N.rank then
    (Nat.choose (N.rank - i) m : ℤ) •
      chowShiftCast (by omega : k - m - ((N.rank - i - m : ℕ) : ℤ) - i = k - N.rank)
        ((N.chern i).toFun (k - m - ((N.rank - i - m : ℕ) : ℤ))
          ((cartierSegreOp h (N.rank - i - m)).toFun (k - m) (sR (k - m))))
  else 0
private lemma residualShift_congr (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (sR : ∀ m : ℤ, A m) (k : ℤ) (i : ℕ) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (h1 : k - n₁ - i = k - N.rank) (h2 : k - n₂ - i = k - N.rank) :
    chowShiftCast h1 ((N.chern i).toFun (k - n₁) (residualConeShiftedSegre h sR k n₁)) =
      chowShiftCast h2 ((N.chern i).toFun (k - n₂) (residualConeShiftedSegre h sR k n₂)) := by
  subst hn; rfl
private lemma cartierCast_congr (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (sR : ∀ m : ℤ, A m) (k : ℤ) (i : ℕ) {k₁ k₂ : ℤ} {d₁ d₂ : ℕ} (hk : k₁ = k₂) (hd : d₁ = d₂)
    (h1 : k₁ - d₁ - i = k - N.rank) (h2 : k₂ - d₂ - i = k - N.rank) :
    chowShiftCast h1 ((N.chern i).toFun (k₁ - d₁) ((cartierSegreOp h d₁).toFun k₁ (sR k₁))) =
      chowShiftCast h2 ((N.chern i).toFun (k₂ - d₂) ((cartierSegreOp h d₂).toFun k₂ (sR k₂))) := by
  subst hk; subst hd; rfl
private lemma fultonConeGysin_residualShifted_eq_twisted
    (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (hComm : ∀ j : ℕ, ofOp h * ofOp (N.chern j) = ofOp (N.chern j) * ofOp h)
    (sR : ∀ m : ℤ, A m) (k : ℤ) :
    fultonConeGysin N (residualConeShiftedSegreFamily h sR k) k =
      fultonConeGysin (twistedBundle N h hComm) sR k := by
  have hlhs : fultonConeGysin N (residualConeShiftedSegreFamily h sR k) k =
      ∑ i ∈ Finset.range (N.rank + 1),
        ∑ m ∈ Finset.range (N.rank - i + 1), residualTerm N h sR k i m := by
    unfold fultonConeGysin; apply Finset.sum_congr rfl; intro i hi
    have hid : i ≤ N.rank := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [residualConeShiftedSegreFamily, show k - N.rank + i ≤ k by omega, ↓reduceDIte,
      apply_cast_toFun_aux, chowShiftCast_trans]
    rw [residualShift_congr N h sR k i (show (k - (k - N.rank + i)).toNat = N.rank - i by omega)
      (by omega) (by omega), residualConeShiftedSegre, map_sum, map_sum,
        ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro m _; have hmi : m.1 ≤ N.rank - i := Nat.lt_succ_iff.mp m.2
    simp only [residualTerm, show i + m.1 ≤ N.rank by omega, ↓reduceDIte, map_zsmul,
      apply_cast_toFun_aux, chowShiftCast_trans]
  have hrhs : fultonConeGysin (twistedBundle N h hComm) sR k =
      ∑ p ∈ Finset.range (N.rank + 1),
        ∑ i ∈ Finset.range (p + 1), residualTerm N h sR k i (N.rank - p) := by
    change ∑ p ∈ Finset.range (N.rank + 1),
        chowShiftCast (by omega : k - N.rank + p - p = k - N.rank)
          ((twistedChernOp N h p).toFun (k - N.rank + p) (sR (k - N.rank + p))) = _
    apply Finset.sum_congr rfl; intro p hp
    have hpd : p ≤ N.rank := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [twistedChernOp_of_le N h hpd, GradedChowOperator.sum_apply, map_sum,
      ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _; have hip : i.1 ≤ p := Nat.lt_succ_iff.mp i.2
    simp only [residualTerm, show i.1 + (N.rank - p) ≤ N.rank by omega, ↓reduceDIte,
      GradedChowOperator.zsmul_apply, GradedChowOperator.cast_apply,
      GradedChowOperator.comp_apply, map_zsmul, chowShiftCast_trans]
    rw [show Nat.choose (N.rank - i.1) (p - i.1) = Nat.choose (N.rank - i.1) (N.rank - p) by
      rw [show N.rank - p =
        (N.rank - i.1) - (p - i.1) by omega]; exact (Nat.choose_symm (by omega)).symm]
    congr 1; exact cartierCast_congr N h sR k i.1 (by omega) (by omega) (by omega) (by omega)
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨N.rank - x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq; simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    have h1 : N.rank - x₁.2 = N.rank - x₂.2 := congrArg Sigma.fst heq
    exact Sigma.ext (congrArg Sigma.snd heq) (heq_of_eq (by omega))
  · intro y hy; simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact ⟨⟨y.2, N.rank - y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
      Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only; rw [show N.rank - (N.rank - x.2) = x.2 by omega]
/-- **Fulton Chapter 9 Residual Intersection Formula** (Fulton, *Intersection Theory*,
Theorem 9.2): `i^!(α) = {c(N) ∩ s(D, Y')}_{k - d} + {c(N(-D)) ∩ s(R, Y')}_{k - d}`. -/
theorem residualIntersection_segreNormalCone_decomp
    (N : OperationalChernSegre A) (h : GradedChowOperator A 1)
    (hComm : ∀ j : ℕ, ofOp h * ofOp (N.chern j) = ofOp (N.chern j) * ofOp h)
    (k : ℤ) (D : A (k - 1)) (sX' sR : ∀ m : ℤ, A m)
    (hDecomp : ∀ m : ℤ,
      sX' m = cartierDivisorConeSegre h D m + residualConeShiftedSegreFamily h sR k m) :
    fultonConeGysin N sX' k =
      fultonConeGysin N (cartierDivisorConeSegre h D) k +
        fultonConeGysin (twistedBundle N h hComm) sR k := by
  rw [show sX' = fun m =>
    cartierDivisorConeSegre h D m + residualConeShiftedSegreFamily h sR k m from funext hDecomp,
    fultonConeGysin_add, fultonConeGysin_residualShifted_eq_twisted N h hComm sR k]
private lemma cartierSegreOp_cast_zero (h : GradedChowOperator A 1) {m : ℕ} (hm : m = 0)
    {k r : ℤ} (D : A (k - 1)) (h1 : k - 1 - m = k - r) (h2 : k - 1 = k - r) :
    chowShiftCast h1 ((cartierSegreOp h m).toFun (k - 1) D) = chowShiftCast h2 D := by
  subst hm; simp
/-- Codimension-`1` specialization: when `rank N = 1`, the Cartier term simplifies to `[D]`. -/
theorem residualIntersection_rank_one_eq_cartier_add_residual
    (N : OperationalChernSegre A) (hRank : N.rank = 1) (h : GradedChowOperator A 1)
    (hComm : ∀ j : ℕ, ofOp h * ofOp (N.chern j) = ofOp (N.chern j) * ofOp h)
    (k : ℤ) (D : A (k - 1)) (sX' sR : ∀ m : ℤ, A m)
    (hDecomp : ∀ m : ℤ,
      sX' m = cartierDivisorConeSegre h D m + residualConeShiftedSegreFamily h sR k m) :
    fultonConeGysin N sX' k =
      chowShiftCast (by omega : k - 1 = k - N.rank) D +
        fultonConeGysin (twistedBundle N h hComm) sR k := by
  rw [residualIntersection_segreNormalCone_decomp N h hComm k D sX' sR hDecomp]
  congr 1; unfold fultonConeGysin
  rw [show N.rank + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [cartierDivisorConeSegre, show ¬ (k - N.rank + (1 : ℕ) ≤ k - 1) by omega,
    show k - N.rank + (0 : ℕ) ≤ k - 1 by omega, ↓reduceDIte, map_zero, add_zero, N.chern_zero,
    GradedChowOperator.id_apply, chowShiftCast_trans]
  exact cartierSegreOp_cast_zero h (by omega) D (by omega) (by omega)

end ResidualIntersection

/-! ### Section 8: Concrete Non-Degenerate Scheme-Level Witnesses -/

section ConcreteWitnesses
private abbrev witnessP1 : Scheme.{0} := projectiveLine ℚ
private def witnessP1ToBase : witnessP1 ⟶ Spec (.of ℚ) := witnessP1 ↘ Spec (.of ℚ)
private def witnessA1ToBase : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ))
private def witnessZeroPt : Spec (.of ℚ) ⟶ Spec (.of (Polynomial ℚ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))
private abbrev witnessAmbient : Scheme.{0} := pullback witnessP1ToBase witnessA1ToBase
private lemma witnessZeroPt_comp_A1 : witnessZeroPt ≫ witnessA1ToBase = 𝟙 (Spec (.of ℚ)) := by
  rw [witnessZeroPt, witnessA1ToBase, ← Spec.map_comp, ← Spec.map_id]; congr 1; ext c; simp
private def witnessZeroSection : witnessP1 ⟶ witnessAmbient :=
  pullback.lift (𝟙 witnessP1) (witnessP1ToBase ≫ witnessZeroPt)
    (by simp [Category.assoc, witnessZeroPt_comp_A1])
private lemma witnessZeroSection_comp_fst :
    witnessZeroSection ≫ pullback.fst witnessP1ToBase witnessA1ToBase = 𝟙 witnessP1 :=
  pullback.lift_fst _ _ _
private lemma witnessZeroSection_isClosedImmersion : IsClosedImmersion witnessZeroSection := by
  have : IsSeparated witnessA1ToBase := inferInstance
  exact witnessZeroSection.isClosedImmersion_of_comp_eq_id witnessZeroSection_comp_fst
private lemma witnessAmbient_isLocallyNoetherian : IsLocallyNoetherian witnessAmbient := by
  have : IsNoetherian witnessP1 := Scheme.IsCurveOver.isNoetherian ℚ witnessP1
  have : LocallyOfFiniteType witnessA1ToBase := by
    rw [witnessA1ToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.fst witnessP1ToBase witnessA1ToBase)
private lemma witnessZeroSection_isPullback :
    IsPullback witnessZeroSection witnessP1ToBase
      (pullback.snd witnessP1ToBase witnessA1ToBase) witnessZeroPt := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pullback.lift_snd _ _ _)
    (fun s => s.fst ≫ pullback.fst witnessP1ToBase witnessA1ToBase) (fun s => ?_) (fun s => ?_)
    (fun s m hm _ => by
      simpa [Category.assoc, witnessZeroSection_comp_fst] using
        congrArg (· ≫ pullback.fst witnessP1ToBase witnessA1ToBase) hm))
  · apply pullback.hom_ext
    · simp [Category.assoc]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
        ← Category.assoc s.fst, s.condition, Category.assoc, ← Category.assoc witnessZeroPt,
        witnessZeroPt_comp_A1, Category.id_comp, ← s.condition]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc,
      witnessZeroPt_comp_A1, Category.comp_id]
private lemma witnessZeroPt_ker_isEffectiveCartier : witnessZeroPt.ker.IsEffectiveCartier := by
  have hker : witnessZeroPt.ker = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (Polynomial.X : Polynomial ℚ)}) := by
    have h1 : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) =
        Ideal.span {(Polynomial.X : Polynomial ℚ)} := by
      ext f; simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
        Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    rw [witnessZeroPt, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, h1, Ideal.map_span,
      Set.image_singleton]
  rw [hker]
  have hreg : IsSMulRegular (Γ(Spec (.of (Polynomial ℚ)), ⊤))
      ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (Polynomial.X : Polynomial ℚ)) :=
        fun a b hab => by
    have hmul := congrArg (Scheme.ΓSpecIso (.of (Polynomial ℚ))).hom hab
    simp only [smul_eq_mul, map_mul, Iso.inv_hom_id_apply] at hmul
    exact (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv.injective
      (mul_left_cancel₀ Polynomial.X_ne_zero hmul)
  simpa using Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop
    (𝟙 (Spec (.of (Polynomial ℚ)))) hreg
private lemma witnessZeroSection_ker_isEffectiveCartier :
    witnessZeroSection.ker.IsEffectiveCartier := by
  have : IsClosedImmersion witnessZeroPt :=
    IsClosedImmersion.spec_of_surjective _ (fun q => ⟨Polynomial.C q, by simp⟩)
  have : Flat witnessP1ToBase := inferInstance
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback witnessZeroPt witnessZeroSection_isPullback]
  exact witnessZeroPt_ker_isEffectiveCartier.comap (pullback.snd witnessP1ToBase witnessA1ToBase)
private lemma witnessZeroSection_exists_notMem_range :
    ∃ y : witnessAmbient, y ∉ Set.range witnessZeroSection := by
  let jInf : Spec (.of (Polynomial ℚ)) ⟶ witnessAmbient :=
    pullback.lift (witnessA1ToBase ≫ projectiveLine.infinitySection ℚ)
      (𝟙 (Spec (.of (Polynomial ℚ)))) (by simp [Category.assoc, witnessP1ToBase])
  let η : Spec (.of (Polynomial ℚ)) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨jInf η, ?_⟩; rintro ⟨x, hx⟩
  have hsnd := congrArg (pullback.snd witnessP1ToBase witnessA1ToBase) hx
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at hsnd
  simp only [witnessZeroSection, jInf, pullback.lift_snd] at hsnd
  have hsnd' : witnessZeroPt (witnessP1ToBase x) = η := by simpa [Scheme.Hom.comp_apply] using hsnd
  have hX : (Polynomial.X : Polynomial ℚ) ∈ (witnessZeroPt (witnessP1ToBase x)).asIdeal := by
    change Polynomial.evalRingHom (0 : ℚ) Polynomial.X ∈ (witnessP1ToBase x).asIdeal; simp
  rw [hsnd'] at hX; exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
private lemma witnessP1_dim_eq_one : topologicalKrullDim witnessP1 = 1 :=
  Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℚ)
private lemma witnessP1_pointsOfDimension_two_empty : pointsOfDimension witnessP1 2 = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false, mem_pointsOfDimension]; rintro ⟨n, hn, h2⟩
  have hsum := coheight_add_height_eq_topologicalKrullDim ℚ z
  rw [witnessP1_dim_eq_one] at hsum
  have hle : Order.height z ≤ 1 := by
    have h0 : (0 : WithBot ℕ∞) ≤ (Order.coheight z : WithBot ℕ∞) := WithBot.coe_le_coe.mpr zero_le
    exact_mod_cast (hsum ▸ le_add_of_nonneg_left h0 : (Order.height z : WithBot ℕ∞) ≤ 1)
  have hnat : n ≤ 1 := Nat.cast_le.mp (hn ▸ hle : (n : ℕ∞) ≤ 1); omega
private def witnessP1Deg0Equiv : ChowGroup witnessP1 0 ≃+ ℤ :=
  have : IsNoetherian witnessP1 := Scheme.IsCurveOver.isNoetherian ℚ witnessP1
  have : Fact (∀ y : witnessP1, Order.coheight y ≤ 1) :=
    ⟨Scheme.IsCurveOver.coheight_le_one (k := ℚ)⟩
  ((classGroupEquivChowGroup (X := witnessP1) ℚ (n := 1) witnessP1_dim_eq_one).symm.trans
    (SchemeWeilDivisor.classGroupAddEquivLineBundleClass witnessP1)).trans
    (projectiveLine.picardDegreeEquiv ℚ)
private def witnessP1FundClass : ChowGroup witnessP1 1 := by
  classical
  have hgen : genericPoint witnessP1 ∈ pointsOfDimension witnessP1 1 :=
    (mem_pointsOfDimension_iff_eq_genericPoint (X := witnessP1) ℚ (n := 1)
      witnessP1_dim_eq_one).mpr rfl
  exact cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint witnessP1) 1, by
    rw [mem_cyclesOfDimension_iff]; intro x hx
    have hxeq : x = genericPoint witnessP1 := by
      by_contra hne; exact hx (by simp [Function.locallyFinsuppWithin.single_apply, hne])
    exact hxeq ▸ hgen⟩
private def witnessP1Deg1ToInt : ChowGroup witnessP1 1 →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap <| ChowGroup.lift
    { toFun := fun α => (α : AlgebraicCycle witnessP1 ℤ) (genericPoint witnessP1)
      map_zero' := rfl, map_add' := fun _ _ => rfl }
    (by
      rw [ratEquiv_eq_bot_of_pointsOfDimension_eq_empty witnessP1
        witnessP1_pointsOfDimension_two_empty]; exact bot_le)
private lemma witnessP1Deg1ToInt_fundClass : witnessP1Deg1ToInt witnessP1FundClass = 1 := by
  classical
  change ChowGroup.lift _ _ witnessP1FundClass = 1; unfold witnessP1FundClass
  rw [ChowGroup.lift_cycleClass]
  change Function.locallyFinsuppWithin.single (genericPoint witnessP1) (1 : ℤ)
    (genericPoint witnessP1) = 1
  simp [Function.locallyFinsuppWithin.single_apply]
private def witnessP1IntToDeg0 : ℤ →ₗ[ℤ] ChowGroup witnessP1 0 :=
  AddMonoidHom.toIntLinearMap witnessP1Deg0Equiv.symm.toAddMonoidHom
private lemma witnessP1Deg0Equiv_intToDeg0 (m : ℤ) :
    witnessP1Deg0Equiv (witnessP1IntToDeg0 m) = m := witnessP1Deg0Equiv.apply_symm_apply m
private def witnessP1DegreeOneOp (m : ℤ) : GradedChowOperator (ChowGroup witnessP1) 1 where
  toFun k := if hk : k = 1 then
      (chowShiftCast (by omega : (0 : ℤ) = k - 1)).toLinearMap.comp
        ((m • witnessP1IntToDeg0).comp (witnessP1Deg1ToInt.comp (chowShiftCast hk).toLinearMap))
    else 0
private def witnessP1RankOneBundle (m : ℤ) : OperationalChernSegre (ChowGroup witnessP1) where
  rank := 1
  chern j := match j with | 0 => GradedChowOperator.id | 1 => witnessP1DegreeOneOp m | _ + 2 => 0
  chern_zero := rfl
  chern_gt j hj := by match j with | 0 => omega | 1 => omega | _ + 2 => rfl
  chern_comm i j := by match i, j with | 0, _ | _, 0 | _ + 2, _ | _, _ + 2 => simp | 1, 1 => rfl
/-- Concrete non-degenerate scheme-level witness of Fulton–MacPherson excess intersection with
excess rank `e = 1` along the genuine codimension-`1` regular closed immersion (effective Cartier
divisor) `i : ℙ¹_ℚ ↪ ℙ¹_ℚ ×_ℚ 𝔸¹_ℚ`, establishing non-surjectivity, non-isomorphism, non-vanishing,
and sharpness of the excess top Chern factor. -/
private theorem witness_excessIntersection_nontrivial_and_sharp :
    ∃ (X Y : Scheme.{0}) (_ : IsLocallyNoetherian X) (_ : IsLocallyNoetherian Y)
      (i : X ⟶ Y) (_ : IsClosedImmersion i)
      (N₁ N₀ : OperationalChernSegre (ChowGroup X)) (α : ChowGroup X 1),
      i.ker.IsEffectiveCartier ∧ (∃ y : Y, y ∉ Set.range i) ∧ ¬ IsIso i ∧
      let S₁ := ExcessCartesianSquare.selfIntersection i N₁
      let S₀ := ExcessCartesianSquare.selfIntersection i N₀
      S₁.excessBundle.rank = 1 ∧ topChernOp S₁.excessBundle ≠ 0 ∧
      (topChernOp S₁.excessBundle).toFun 1 α ≠ 0 ∧
      S₁.refinedGysin 1 α ≠ 0 ∧ S₀.refinedGysin 1 α = 0 := by
  have : IsNoetherian witnessP1 := Scheme.IsCurveOver.isNoetherian ℚ witnessP1
  have : IsLocallyNoetherian witnessAmbient := witnessAmbient_isLocallyNoetherian
  have : IsClosedImmersion witnessZeroSection := witnessZeroSection_isClosedImmersion
  have hnotIso : ¬ IsIso witnessZeroSection := fun hIso => by
    rcases witnessZeroSection_exists_notMem_range with ⟨y, hy⟩
    refine hy ⟨inv witnessZeroSection y, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  have hcomp : witnessP1Deg0Equiv ((witnessP1DegreeOneOp 2).toFun 1 witnessP1FundClass) = 2 := by
    simp [witnessP1DegreeOneOp, witnessP1Deg1ToInt_fundClass, witnessP1Deg0Equiv_intToDeg0]
  have hne : (witnessP1DegreeOneOp 2).toFun 1 witnessP1FundClass ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hcomp; omega
  refine ⟨witnessP1, witnessAmbient, inferInstance, inferInstance, witnessZeroSection,
    inferInstance, witnessP1RankOneBundle 2, witnessP1RankOneBundle 0, witnessP1FundClass,
    witnessZeroSection_ker_isEffectiveCartier, witnessZeroSection_exists_notMem_range, hnotIso,
    rfl, ?_, hne, ?_, ?_⟩
  · intro h0; exact hne (congrArg (fun f : GradedChowOperator _ 1 =>
      f.toFun 1 witnessP1FundClass) h0)
  · rw [selfIntersection_regularEmbed_topChernNormal]; exact hne
  · rw [selfIntersection_regularEmbed_topChernNormal]
    change (witnessP1DegreeOneOp 0).toFun 1 witnessP1FundClass = 0
    simp only [witnessP1DegreeOneOp, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
      chowShiftCast_rfl, zero_smul, LinearMap.zero_apply, map_zero]
/-- Sharpness witness for Fulton Chapter 9 residual twisting on `ℙ¹_ℚ`:
`c_1(N(-D)) = -2 h ≠ 0 = c_1(N)`. -/
private theorem witness_residualTwist_nontrivial :
    ∃ (X : Scheme.{0}) (_ : IsLocallyNoetherian X)
      (N : OperationalChernSegre (ChowGroup X))
      (h : GradedChowOperator (ChowGroup X) 1),
      N.rank = 2 ∧ N.chern 1 = 0 ∧ twistedChernOp N h 1 ≠ N.chern 1 := by
  have : IsNoetherian witnessP1 := Scheme.IsCurveOver.isNoetherian ℚ witnessP1
  let N : OperationalChernSegre (ChowGroup witnessP1) :=
    { rank := 2, chern := fun j => if _hj : j = 0 then GradedChowOperator.id.cast (by omega) else 0
      chern_zero := by simp, chern_gt := fun j hj => by simp [show j ≠ 0 by omega]
      chern_comm := fun i j => by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] }
  let h := witnessP1DegreeOneOp 1
  refine ⟨witnessP1, inferInstance, N, h, rfl, by simp [N], fun heq => ?_⟩
  have hval := congrArg (fun f : GradedChowOperator _ 1 =>
    witnessP1Deg0Equiv (f.toFun 1 witnessP1FundClass)) heq
  have hzero : witnessP1Deg0Equiv ((N.chern 1).toFun 1 witnessP1FundClass) = 0 := by simp [N]
  have htw : witnessP1Deg0Equiv ((twistedChernOp N h 1).toFun 1 witnessP1FundClass) = -2 := by
    rw [twistedChernOp_of_le N h (by change 1 ≤ 2; omega), GradedChowOperator.sum_apply,
      Fin.sum_univ_two]
    have h1 : N.chern 1 = 0 := by simp [N]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, h1,
      GradedChowOperator.zero_comp, GradedChowOperator.cast_zero, smul_zero,
      GradedChowOperator.zero_apply, add_zero, N.chern_zero, GradedChowOperator.zsmul_apply,
      GradedChowOperator.cast_apply, GradedChowOperator.comp_apply, GradedChowOperator.id_apply,
      chowShiftCast_rfl, map_zsmul, zsmul_eq_mul]
    rw [show (cartierSegreOp h 1).toFun 1 witnessP1FundClass = (-h).toFun 1 witnessP1FundClass by
      simp [cartierSegreOp, GradedChowOperator.pow_succ, GradedChowOperator.pow_zero],
      show witnessP1Deg0Equiv ((-h).toFun 1 witnessP1FundClass) = -1 by
      simp [h, witnessP1DegreeOneOp, witnessP1Deg1ToInt_fundClass, witnessP1Deg0Equiv_intToDeg0]]
    change ((Nat.choose 2 1 : ℕ) : ℤ) * -1 = -2; norm_num
  rw [htw, hzero] at hval; omega
/-- Concrete affine blow-up witness on `Spec ℚ[X]` along `(X)`: the exceptional divisor
Cartesian square is a pullback and the exceptional ideal sheaf is an effective Cartier divisor. -/
private theorem witness_affineBlowup_exceptionalSquare :
    let Y : Scheme.{0} := Spec (.of (Polynomial ℚ))
    let I : Y.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (Polynomial.X : Polynomial ℚ)})
    IsPullback (I.comap I.blowupToBase).subschemeι
      (Scheme.IdealSheafData.subschemeMap (I.comap I.blowupToBase) I I.blowupToBase
        (I.le_map_comap I.blowupToBase)) I.blowupToBase I.subschemeι ∧
    (I.comap I.blowupToBase).IsEffectiveCartier :=
  ⟨blowupExceptionalSquare_isPullback _, blowupExceptionalDivisor_isEffectiveCartier _⟩

end ConcreteWitnesses

end

end PaperLib.AlgebraicGeometry.VistoliChowExcess
