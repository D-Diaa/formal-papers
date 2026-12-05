/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.RacinetTakeuchiAntipode

import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Infinitesimal Commutators, $\mathfrak{dm}_0$ Lie Closure, and Tangent Convolution

This module constructs the four-dimensional commutative $\mathbb{Q}$-algebra
`DualPair` $\cong \mathbb{Q}[\varepsilon_1, \varepsilon_2] / (\varepsilon_1^2, \varepsilon_2^2)$
and derives two structural theorems unconditionally under standard Lean axioms from $\circledast$-
closure of Racinet's $\mathsf{DM}_0$:

1. **Lie-algebra closure of $\mathfrak{dm}_0$ (`dm0Submodule_lie_mem_of_closed`)**:
   For every nonzero square-zero element $e \in \mathrm{DualPair}$ and $f \in \mathrm{IharaLie}$,
   the tangent series $1 + e f$ lies in $\mathsf{DM}_0(\mathrm{DualPair})$ if and only if
   $f \in \mathfrak{dm}_0$ (`isInDMZero_expEps_iff`). Computing the group commutator in
   `DualPair` yields
   $((1 + \varepsilon_2 g) \circledast (1 + \varepsilon_1 f))^{\circledast -1} \circledast
   ((1 + \varepsilon_1 f) \circledast (1 + \varepsilon_2 g)) =
   1 + \varepsilon_1 \varepsilon_2 \{f, g\}$ (`iharaMul_expEps_commutator`). Combining this with
   Takeuchi's antipode (`isInDMZero_iharaInv_of_closed`) establishes closure of `dm0Submodule`
   under the Ihara Lie bracket (Racinet 2002, Theorem II and §3.3).
2. **Tangent functionals and convolution formula (`dm0TangentFunctional`,
   `dm0TangentFunctional_mul`, `dm0TangentFunctional_convMul`)**:
   Every $f \in \mathfrak{dm}_0$ defines a linear functional
   $\xi_f : \mathcal{Z}^f_0 \to_{\mathbb{Q}} \mathbb{Q}$ which is a derivation at `goncharovCounit`
   and satisfies $(\xi_f *_{\mathrm{conv}} \xi_g)(\zeta^f_0(w)) = (f g + D_f(g) \mid w)$ under
   Goncharov's coproduct.

## Main definitions

* `PaperLib.MultipleZeta.DualPair`: the commutative $\mathbb{Q}$-algebra
  $\mathbb{Q}[\varepsilon_1, \varepsilon_2] / (\varepsilon_1^2, \varepsilon_2^2)$.
* `PaperLib.MultipleZeta.expEps`: tangent-point series $1 + e \cdot f$ in
  `DoubleShuffleSeries DualPair`.
* `PaperLib.MultipleZeta.dm0TangentFunctional`: tangent functional
  $\xi_f : \mathcal{Z}^f_0 \to_{\mathbb{Q}} \mathbb{Q}$ attached to $f \in \mathfrak{dm}_0$.

## Main results

* `PaperLib.MultipleZeta.isInDMZero_expEps_iff`: tangent-point characterization of
  $\mathfrak{dm}_0$.
* `PaperLib.MultipleZeta.iharaMul_expEps_eps1_eps2`,
  `PaperLib.MultipleZeta.iharaMul_expEps_commutator`: infinitesimal Ihara product and commutator
  identities in `DualPair`.
* `PaperLib.MultipleZeta.dm0Submodule_lie_mem_of_closed`: closure of `dm0Submodule` under the
  Ihara Lie bracket from $\circledast$-closure.
* `PaperLib.MultipleZeta.dm0TangentFunctional_mul`,
  `PaperLib.MultipleZeta.dm0TangentFunctional_convMul`: derivation and convolution identities for
  tangent functionals.

## References

* G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ. Math.
  Inst. Hautes Études Sci. 95 (2002), 185–231, `doi:10.1007/s102400200004`.
* P. Cartier, *A primer of Hopf algebras*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer, Berlin, 2007, 537–615, `doi:10.1007/978-3-540-30308-4_12`.

## Tags

multiple zeta values, double shuffle Lie algebra, Ihara bracket, tangent functionals
-/

public section

open MultipleZeta Finset
open scoped TensorProduct

namespace PaperLib.MultipleZeta

/-! ### Section 1: The Commutative Algebra `DualPair` -/

/-- The four-dimensional commutative $\mathbb{Q}$-algebra
$\mathbb{Q}[\varepsilon_1, \varepsilon_2] / (\varepsilon_1^2, \varepsilon_2^2)$. -/
structure DualPair where
  /-- Scalar component. -/
  c0 : ℚ
  /-- $\varepsilon_1$ component. -/
  c1 : ℚ
  /-- $\varepsilon_2$ component. -/
  c2 : ℚ
  /-- $\varepsilon_1 \varepsilon_2$ component. -/
  c12 : ℚ

namespace DualPair

lemma ext {a b : DualPair} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h12 : a.c12 = b.c12) : a = b := by
  cases a; cases b; congr

instance : Zero DualPair := ⟨⟨0, 0, 0, 0⟩⟩

instance : One DualPair := ⟨⟨1, 0, 0, 0⟩⟩

instance : Add DualPair := ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c12 + b.c12⟩⟩

instance : Neg DualPair := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2, -a.c12⟩⟩

instance : Sub DualPair := ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c12 - b.c12⟩⟩

instance : Mul DualPair :=
  ⟨fun a b ↦
    ⟨a.c0 * b.c0,
     a.c0 * b.c1 + a.c1 * b.c0,
     a.c0 * b.c2 + a.c2 * b.c0,
     a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0⟩⟩

instance : SMul ℚ DualPair := ⟨fun q a ↦ ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c12⟩⟩

@[simp] lemma zero_c0 : (0 : DualPair).c0 = 0 := rfl

@[simp] lemma zero_c1 : (0 : DualPair).c1 = 0 := rfl

@[simp] lemma zero_c2 : (0 : DualPair).c2 = 0 := rfl

@[simp] lemma zero_c12 : (0 : DualPair).c12 = 0 := rfl

@[simp] lemma one_c0 : (1 : DualPair).c0 = 1 := rfl

@[simp] lemma one_c1 : (1 : DualPair).c1 = 0 := rfl

@[simp] lemma one_c2 : (1 : DualPair).c2 = 0 := rfl

@[simp] lemma one_c12 : (1 : DualPair).c12 = 0 := rfl

@[simp] lemma add_c0 (a b : DualPair) : (a + b).c0 = a.c0 + b.c0 := rfl

@[simp] lemma add_c1 (a b : DualPair) : (a + b).c1 = a.c1 + b.c1 := rfl

@[simp] lemma add_c2 (a b : DualPair) : (a + b).c2 = a.c2 + b.c2 := rfl

@[simp] lemma add_c12 (a b : DualPair) : (a + b).c12 = a.c12 + b.c12 := rfl

@[simp] lemma neg_c0 (a : DualPair) : (-a).c0 = -a.c0 := rfl

@[simp] lemma neg_c1 (a : DualPair) : (-a).c1 = -a.c1 := rfl

@[simp] lemma neg_c2 (a : DualPair) : (-a).c2 = -a.c2 := rfl

@[simp] lemma neg_c12 (a : DualPair) : (-a).c12 = -a.c12 := rfl

@[simp] lemma sub_c0 (a b : DualPair) : (a - b).c0 = a.c0 - b.c0 := rfl

@[simp] lemma sub_c1 (a b : DualPair) : (a - b).c1 = a.c1 - b.c1 := rfl

@[simp] lemma sub_c2 (a b : DualPair) : (a - b).c2 = a.c2 - b.c2 := rfl

@[simp] lemma sub_c12 (a b : DualPair) : (a - b).c12 = a.c12 - b.c12 := rfl

@[simp] lemma mul_c0 (a b : DualPair) : (a * b).c0 = a.c0 * b.c0 := rfl

@[simp] lemma mul_c1 (a b : DualPair) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl

@[simp] lemma mul_c2 (a b : DualPair) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl

@[simp] lemma mul_c12 (a b : DualPair) :
    (a * b).c12 = a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0 := rfl

@[simp] lemma smul_c0 (q : ℚ) (a : DualPair) : (q • a).c0 = q * a.c0 := rfl

@[simp] lemma smul_c1 (q : ℚ) (a : DualPair) : (q • a).c1 = q * a.c1 := rfl

@[simp] lemma smul_c2 (q : ℚ) (a : DualPair) : (q • a).c2 = q * a.c2 := rfl

@[simp] lemma smul_c12 (q : ℚ) (a : DualPair) : (q • a).c12 = q * a.c12 := rfl

instance : CommRing DualPair where
  add_assoc a b c := by apply DualPair.ext <;> simp <;> ring
  zero_add a := by apply DualPair.ext <;> simp
  add_zero a := by apply DualPair.ext <;> simp
  add_comm a b := by apply DualPair.ext <;> simp <;> ring
  neg_add_cancel a := by apply DualPair.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply DualPair.ext <;> simp <;> ring
  one_mul a := by apply DualPair.ext <;> simp
  mul_one a := by apply DualPair.ext <;> simp
  left_distrib a b c := by apply DualPair.ext <;> simp <;> ring
  right_distrib a b c := by apply DualPair.ext <;> simp <;> ring
  zero_mul a := by apply DualPair.ext <;> simp
  mul_zero a := by apply DualPair.ext <;> simp
  mul_comm a b := by apply DualPair.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply DualPair.ext <;> simp [sub_eq_add_neg]

instance : Algebra ℚ DualPair where
  algebraMap :=
    { toFun := fun q ↦ ⟨q, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by apply DualPair.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y ↦ by apply DualPair.ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' q a := by apply DualPair.ext <;> simp

@[simp] lemma algebraMap_c0 (q : ℚ) : (algebraMap ℚ DualPair q).c0 = q := rfl

@[simp] lemma algebraMap_c1 (q : ℚ) : (algebraMap ℚ DualPair q).c1 = 0 := rfl

@[simp] lemma algebraMap_c2 (q : ℚ) : (algebraMap ℚ DualPair q).c2 = 0 := rfl

@[simp] lemma algebraMap_c12 (q : ℚ) : (algebraMap ℚ DualPair q).c12 = 0 := rfl

/-- The first dual-number generator $\varepsilon_1 \in \mathrm{DualPair}$. -/
def eps1 : DualPair := ⟨0, 1, 0, 0⟩

/-- The second dual-number generator $\varepsilon_2 \in \mathrm{DualPair}$. -/
def eps2 : DualPair := ⟨0, 0, 1, 0⟩

/-- The product generator $\varepsilon_1 \varepsilon_2 \in \mathrm{DualPair}$. -/
def eps12 : DualPair := ⟨0, 0, 0, 1⟩

@[simp] lemma eps1_mul_eps1 : eps1 * eps1 = 0 := by apply DualPair.ext <;> simp [eps1]

@[simp] lemma eps2_mul_eps2 : eps2 * eps2 = 0 := by apply DualPair.ext <;> simp [eps2]

@[simp] lemma eps1_mul_eps2 : eps1 * eps2 = eps12 := by
  apply DualPair.ext <;> simp [eps1, eps2, eps12]

@[simp] lemma eps2_mul_eps1 : eps2 * eps1 = eps12 := by
  apply DualPair.ext <;> simp [eps1, eps2, eps12]

@[simp] lemma eps1_mul_eps12 : eps1 * eps12 = 0 := by apply DualPair.ext <;> simp [eps1, eps12]

@[simp] lemma eps2_mul_eps12 : eps2 * eps12 = 0 := by apply DualPair.ext <;> simp [eps2, eps12]

@[simp] lemma eps12_mul_eps12 : eps12 * eps12 = 0 := by apply DualPair.ext <;> simp [eps12]

lemma eps1_ne_zero : eps1 ≠ 0 := by intro h; have := congrArg c1 h; norm_num [eps1] at this

lemma eps2_ne_zero : eps2 ≠ 0 := by intro h; have := congrArg c2 h; norm_num [eps2] at this

lemma eps12_ne_zero : eps12 ≠ 0 := by intro h; have := congrArg c12 h; norm_num [eps12] at this

/-- Linear projection onto the $\varepsilon_1$ component. -/
def proj1 : DualPair →ₗ[ℚ] ℚ where
  toFun := c1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection onto the $\varepsilon_2$ component. -/
def proj2 : DualPair →ₗ[ℚ] ℚ where
  toFun := c2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection onto the $\varepsilon_1 \varepsilon_2$ component. -/
def proj12 : DualPair →ₗ[ℚ] ℚ where
  toFun := c12
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Algebra projection onto the scalar component. -/
def proj0AlgHom : DualPair →ₐ[ℚ] ℚ where
  toFun := c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Algebra endomorphism killing $\varepsilon_2$. -/
def kill2AlgHom : DualPair →ₐ[ℚ] DualPair where
  toFun a := ⟨a.c0, a.c1, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply DualPair.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply DualPair.ext <;> simp
  commutes' _ := rfl

/-- Algebra endomorphism killing $\varepsilon_1$. -/
def kill1AlgHom : DualPair →ₐ[ℚ] DualPair where
  toFun a := ⟨a.c0, 0, a.c2, 0⟩
  map_one' := rfl
  map_mul' a b := by apply DualPair.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply DualPair.ext <;> simp
  commutes' _ := rfl

/-- Algebra involution swapping $\varepsilon_1$ and $\varepsilon_2$. -/
def swapAlgHom : DualPair →ₐ[ℚ] DualPair where
  toFun a := ⟨a.c0, a.c2, a.c1, a.c12⟩
  map_one' := rfl
  map_mul' a b := by apply DualPair.ext <;> simp; ring
  map_zero' := rfl
  map_add' a b := by apply DualPair.ext <;> simp
  commutes' _ := rfl

end DualPair

/-! ### Section 2: Tangent Series `expEps` and Characterization of $\mathfrak{dm}_0$ -/

section TangentCharacterization

/-- Tangent-point generating series $1 + e \cdot f \in \mathrm{DualPair}\langle\langle x, y
\rangle\rangle$ for a square-zero element `e : DualPair` and a rational series `f`. -/
def expEps (e : DualPair) (f : DoubleShuffleSeries ℚ) : DoubleShuffleSeries DualPair where
  coeff w := (if w = [] then 1 else 0) + (f.coeff w) • e

@[simp]
lemma coeff_expEps (e : DualPair) (f : DoubleShuffleSeries ℚ) (w : List HoffmanLetter) :
    (expEps e f).coeff w = (if w = [] then 1 else 0) + (f.coeff w) • e := by
  rw [expEps]

lemma coeff_expEps_nil (e : DualPair) {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) :
    (expEps e f).coeff [] = 1 := by
  simp [coeff_expEps, hf]

private lemma smul_e_eq_zero_iff {e : DualPair} (he0 : e ≠ 0) (q : ℚ) :
    q • e = 0 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have : e = 0 := by
      calc e = (1 : ℚ) • e := (one_smul ℚ e).symm
        _ = (q⁻¹ * q) • e := by rw [inv_mul_cancel₀ hq]
        _ = q⁻¹ • (q • e) := mul_smul _ _ _
        _ = 0 := by rw [h, smul_zero]
    exact he0 this
  · rintro rfl; exact zero_smul ℚ e

private lemma coeff_projY_expEps (e : DualPair) {f : DoubleShuffleSeries ℚ}
    (hf : f.coeff [] = 0) (u : List ℕ+) :
    (projY (expEps e f)).coeff u = (if u = [] then 1 else 0) + (projY f).coeff u • e := by
  cases u with
  | nil => simp [coeff_projY, hf]
  | cons a u =>
    have hne : wordYToX (a :: u) ≠ [] := by
      intro h; have hlen := congrArg List.length h
      rw [length_wordYToX, List.length_nil, wordWeightY_cons] at hlen
      have := a.pos; omega
    simp [coeff_projY, coeff_expEps]

private lemma coeff_corrLogSeries_expEps (e : DualPair) {f : DoubleShuffleSeries ℚ}
    (hf : f.coeff [] = 0) (u : List ℕ+) :
    (corrLogSeries (expEps e f)).coeff u = (linCorr f).coeff u • e := by
  change (corrLogSeries (expEps e f)).coeff u = (corrLogSeries f).coeff u • e
  rw [coeff_corrLogSeries, coeff_corrLogSeries]
  split_ifs with h
  · have hne : ([u.length.toPNat'] : List ℕ+) ≠ [] := List.cons_ne_nil _ _
    rw [coeff_projY_expEps e hf, ite_eq_right hne, zero_add, smul_eq_mul, smul_smul]
  · rw [zero_smul]

private lemma pow_corrLogSeries_expEps_eq_zero {e : DualPair} (he2 : e * e = 0)
    {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) :
    ∀ k ≥ 2, (corrLogSeries (expEps e f)) ^ k = 0 := by
  have h2 : (corrLogSeries (expEps e f)) ^ 2 = 0 := by
    rw [sq]
    ext u
    rw [WordPowerSeries.coeff_mul, WordPowerSeries.coeff_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_corrLogSeries_expEps e hf, coeff_corrLogSeries_expEps e hf, smul_mul_smul_comm,
      he2, smul_zero]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, h2, zero_mul]

private lemma coeff_phiStar_expEps {e : DualPair} (he2 : e * e = 0)
    {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) (u : List ℕ+) :
    (phiStar (expEps e f)).coeff u =
      (if u = [] then 1 else 0) + (projY f + linCorr f).coeff u • e := by
  have hlin0 : (linCorr f).coeff [] = 0 := by
    change (corrLogSeries f).coeff [] = 0
    simp [coeff_corrLogSeries]
  have hcorr : corrFactor (expEps e f) = 1 + corrLogSeries (expEps e f) := by
    ext v
    rw [corrFactor_def, WordPowerSeries.coeff_expSeries, WordPowerSeries.coeff_add,
      WordPowerSeries.coeff_one]
    cases hv : v.length with
    | zero =>
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero hv
      subst hv0
      simp [coeff_corrLogSeries_expEps e hf, hlin0]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m,
          ((k + 1 + 1).factorial : ℚ)⁻¹ •
            ((corrLogSeries (expEps e f)) ^ (k + 1 + 1)).coeff v = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [pow_corrLogSeries_expEps_eq_zero he2 hf (k + 1 + 1) (by omega),
            WordPowerSeries.coeff_zero, smul_zero]
      rw [htail, zero_add]
      simp [pow_zero, pow_one, WordPowerSeries.coeff_one, add_comm]
  rw [phiStar_def, hcorr, WordPowerSeries.coeff_mul]
  have hzero : ∀ i : Fin (u.length + 1),
      (1 + corrLogSeries (expEps e f)).coeff (u.take i) *
        (projY (expEps e f)).coeff (u.drop i) =
      (if i.val = 0 then (projY (expEps e f)).coeff u else 0) +
      (if i.val = u.length then (corrLogSeries (expEps e f)).coeff u else 0) := by
    intro i
    rw [WordPowerSeries.coeff_add, WordPowerSeries.coeff_one, coeff_corrLogSeries_expEps e hf,
      coeff_projY_expEps e hf]
    by_cases hi0 : i.val = 0
    · have htake : u.take i.val = [] := by simp [hi0]
      have hdrop : u.drop i.val = u := by simp [hi0]
      rw [htake, hdrop, ite_eq_left rfl, hlin0, zero_smul, add_zero, one_mul, ite_eq_left hi0]
      by_cases hiu : i.val = u.length
      · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu0
        simp [coeff_projY_expEps e hf, coeff_corrLogSeries_expEps e hf, hlin0]
      · rw [ite_eq_right hiu, add_zero, coeff_projY_expEps e hf]
    · have htake_ne : u.take i.val ≠ [] := by
        intro h; have hlen := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt), List.length_nil] at hlen
        exact hi0 hlen
      rw [ite_eq_right htake_ne, zero_add, ite_eq_right hi0, zero_add]
      by_cases hiu : i.val = u.length
      · have htake : u.take i.val = u := List.take_of_length_le (by omega)
        have hdrop : u.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [htake, hdrop, ite_eq_left rfl, ite_eq_left hiu, coeff_corrLogSeries_expEps e hf,
          mul_add, mul_one, smul_mul_smul_comm, he2, smul_zero, add_zero]
      · have hdrop_ne : u.drop i.val ≠ [] := by
          intro h; have hlen := congrArg List.length h
          rw [List.length_drop, List.length_nil] at hlen; have := i.isLt; omega
        rw [ite_eq_right hdrop_ne, zero_add, ite_eq_right hiu, smul_mul_smul_comm, he2, smul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hzero i, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (u.length + 1), (if i.val = 0 then (projY (expEps e f)).coeff u else 0) =
      (projY (expEps e f)).coeff u := by
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
    · simp
    · intro i _ hi; rw [ite_eq_right (fun h ↦ hi (Fin.ext h))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have h2 : ∑ i : Fin (u.length + 1),
      (if i.val = u.length then (corrLogSeries (expEps e f)).coeff u else 0) =
      (corrLogSeries (expEps e f)).coeff u := by
    rw [Finset.sum_eq_single ⟨u.length, Nat.lt_succ_self _⟩]
    · simp
    · intro i _ hi; rw [ite_eq_right (fun h ↦ hi (Fin.ext h))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [h1, h2, coeff_projY_expEps e hf, coeff_corrLogSeries_expEps e hf, WordPowerSeries.coeff_add,
    add_smul, add_assoc]

private lemma list_sum_smul {α : Type*} (l : List α) (g : α → ℚ) (e : DualPair) :
    (l.map (fun w ↦ g w • e)).sum = (l.map g).sum • e := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_smul]

/-- **Tangent-point characterization of $\mathfrak{dm}_0$**: for any nonzero square-zero element
$e \in \mathrm{DualPair}$ and any $f \in \mathrm{IharaLie}$, $1 + e f \in
\mathsf{DM}_0(\mathrm{DualPair})$ if and only if $f \in \mathfrak{dm}_0$. -/
theorem isInDMZero_expEps_iff {e : DualPair} (he0 : e ≠ 0) (he2 : e * e = 0) (f : IharaLie) :
    IsInDMZero (expEps e f.val) ↔ f ∈ dm0Submodule := by
  have hf0 : f.val.coeff [] = 0 := f.coeff_nil
  rw [isInDMZero_iff]
  change ((((expEps e f.val).coeff [.x] = 0 ∧ (expEps e f.val).coeff [.y] = 0 ∧
      IsShuffleGrouplike (expEps e f.val) ∧ IsStuffleGrouplike (phiStar (expEps e f.val))) ∧
      (expEps e f.val).coeff [.x, .y] = 0)) ↔
    (f.val.coeff [.x] = 0 ∧ f.val.coeff [.y] = 0 ∧ f.val.coeff [.x, .y] = 0 ∧
      IsShufflePrimitive f.val ∧ IsStufflePrimitive (projY f.val + linCorr f.val))
  have hx : (expEps e f.val).coeff [.x] = 0 ↔ f.val.coeff [.x] = 0 := by
    simp [coeff_expEps, smul_e_eq_zero_iff he0]
  have hy : (expEps e f.val).coeff [.y] = 0 ↔ f.val.coeff [.y] = 0 := by
    simp [coeff_expEps, smul_e_eq_zero_iff he0]
  have hxy : (expEps e f.val).coeff [.x, .y] = 0 ↔ f.val.coeff [.x, .y] = 0 := by
    simp [coeff_expEps, smul_e_eq_zero_iff he0]
  have hsh_sum : ∀ {u v : List HoffmanLetter}, u ≠ [] →
      shufflePairing (expEps e f.val) (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) =
        shufflePairing f.val (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) • e := by
    intro u v hu
    rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, map_list_sum, List.map_map, List.map_map,
      ← list_sum_smul]
    congr 1
    refine List.map_congr_left fun w hw ↦ ?_
    have hwne : w ≠ [] := by
      have hlen := length_mem_listShuffle hw
      intro h0; subst h0
      have : u.length = 0 := by simp at hlen; omega
      exact hu (List.eq_nil_of_length_eq_zero this)
    simp [Function.comp_apply, shufflePairing_ofWord, coeff_expEps, hwne]
  have hsh : IsShuffleGrouplike (expEps e f.val) ↔ IsShufflePrimitive f.val := by
    constructor
    · rintro ⟨_, hmul⟩ u v hu hv
      have h := hmul u v
      rw [hsh_sum hu, coeff_expEps, coeff_expEps, ite_eq_right hu, ite_eq_right hv, zero_add,
        zero_add, smul_mul_smul_comm, he2, smul_zero, smul_e_eq_zero_iff he0] at h
      exact h
    · intro hprim
      refine ⟨coeff_expEps_nil e hf0, fun u v ↦ ?_⟩
      by_cases hu : u = []
      · subst hu
        rw [ShuffleAlgebra.ofWord_nil, one_mul, shufflePairing_ofWord, coeff_expEps_nil e hf0,
          one_mul]
      · by_cases hv : v = []
        · subst hv
          rw [ShuffleAlgebra.ofWord_nil, mul_one, shufflePairing_ofWord, coeff_expEps_nil e hf0,
            mul_one]
        · rw [hsh_sum hu, hprim u v hu hv, zero_smul, coeff_expEps, coeff_expEps,
            ite_eq_right hu, ite_eq_right hv, zero_add, zero_add, smul_mul_smul_comm, he2,
            smul_zero]
  have hst_sum : ∀ {u v : List ℕ+}, u ≠ [] →
      stufflePairing (phiStar (expEps e f.val))
          (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) =
        stufflePairing (projY f.val + linCorr f.val)
          (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) • e := by
    intro u v hu
    rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, map_list_sum, List.map_map, List.map_map,
      ← list_sum_smul]
    congr 1
    refine List.map_congr_left fun w hw ↦ ?_
    have hwne : w ≠ [] := by
      have hwt := wordWeightY_mem_indexStuffle hw
      intro h0; subst h0
      simp only [wordWeightY_nil] at hwt
      cases u with
      | nil => exact hu rfl
      | cons a u' =>
        simp only [wordWeightY_cons] at hwt
        have := a.pos; omega
    simp [Function.comp_apply, stufflePairing_ofWord, coeff_phiStar_expEps he2 hf0, hwne]
  have hst : IsStuffleGrouplike (phiStar (expEps e f.val)) ↔
      IsStufflePrimitive (projY f.val + linCorr f.val) := by
    have h0 : (phiStar (expEps e f.val)).coeff [] = 1 := by
      rw [phiStar_coeff_nil, coeff_expEps_nil e hf0]
    constructor
    · rintro ⟨_, hmul⟩ u v hu hv
      have h := hmul u v
      rw [hst_sum hu, coeff_phiStar_expEps he2 hf0, coeff_phiStar_expEps he2 hf0, ite_eq_right hu,
        ite_eq_right hv, zero_add, zero_add, smul_mul_smul_comm, he2, smul_zero,
        smul_e_eq_zero_iff he0] at h
      exact h
    · intro hprim
      refine ⟨h0, fun u v ↦ ?_⟩
      by_cases hu : u = []
      · subst hu
        simp [StuffleAlgebra.ofWord_nil, h0]
      · by_cases hv : v = []
        · subst hv
          simp [StuffleAlgebra.ofWord_nil, h0]
        · rw [hst_sum hu, hprim u v hu hv, zero_smul, coeff_phiStar_expEps he2 hf0,
            coeff_phiStar_expEps he2 hf0, ite_eq_right hu, ite_eq_right hv, zero_add, zero_add,
            smul_mul_smul_comm, he2, smul_zero]
  tauto

end TangentCharacterization

/-! ### Section 3: Infinitesimal Ihara Product, Commutator, and Lie Closure -/

section InfinitesimalCommutator

private lemma iharaDerivWord_coeff_eq_zero_of_le {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) :
    ∀ {u w : List HoffmanLetter}, w.length ≤ u.length → (iharaDerivWord f u).coeff w = 0
  | [], _, _ => by simp [iharaDerivWord_nil]
  | .x :: u, w, hlen => by
    rw [show HoffmanLetter.x :: u = [.x] ++ u from rfl, iharaDerivWord_append,
      iharaDerivWord_singleton_x, zero_mul, zero_add, WordPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : w.take i = [HoffmanLetter.x]
    · have h1 : i.val = 1 := by
        have h := congrArg List.length hi
        rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at h
        exact h
      have hdrop : (w.drop i).length ≤ u.length := by
        rw [List.length_drop, h1]; simp only [List.length_cons] at hlen; omega
      rw [iharaDerivWord_coeff_eq_zero_of_le hf hdrop, mul_zero]
    · rw [WordPowerSeries.coeff_ofWord_of_ne hi, zero_mul]
  | .y :: u, w, hlen => by
    rw [show HoffmanLetter.y :: u = [.y] ++ u from rfl, iharaDerivWord_append,
      iharaDerivWord_singleton_y, WordPowerSeries.coeff_add]
    have h1 : ((WordPowerSeries.ofWord [HoffmanLetter.y] * f -
        f * WordPowerSeries.ofWord [HoffmanLetter.y]) *
        WordPowerSeries.ofWord u).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.drop i = u
      · have htake : (w.take i).length ≤ 1 := by
          have h := congrArg List.length hi
          rw [List.length_drop] at h
          rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)]
          simp only [List.length_cons] at hlen; omega
        have hcomm : (WordPowerSeries.ofWord [HoffmanLetter.y] * f -
            f * WordPowerSeries.ofWord [HoffmanLetter.y]).coeff (w.take i) = 0 := by
          cases ht : w.take i with
          | nil => simp [WordPowerSeries.coeff_mul, hf]
          | cons a l =>
            have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by
              rw [ht, List.length_cons] at htake; omega)
            subst hl0
            rw [WordPowerSeries.coeff_sub, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
            simp [Fin.sum_univ_two, hf, mul_comm]
        rw [hcomm, zero_mul]
      · rw [WordPowerSeries.coeff_ofWord_of_ne hi, mul_zero]
    have h2 : (WordPowerSeries.ofWord [HoffmanLetter.y] * iharaDerivWord f u).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.take i = [HoffmanLetter.y]
      · have h1' : i.val = 1 := by
          have h := congrArg List.length hi
          rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at h
          exact h
        have hdrop : (w.drop i).length ≤ u.length := by
          rw [List.length_drop, h1']; simp only [List.length_cons] at hlen; omega
        rw [iharaDerivWord_coeff_eq_zero_of_le hf hdrop, mul_zero]
      · rw [WordPowerSeries.coeff_ofWord_of_ne hi, zero_mul]
    rw [h1, h2, add_zero]

private def tailSeries (u : List HoffmanLetter) (g : DoubleShuffleSeries ℚ) :
    DoubleShuffleSeries ℚ where
  coeff v := g.coeff (u ++ v)

private lemma eq_sum_ofWord_mul_tailSeries {g : DoubleShuffleSeries ℚ} {n : ℕ}
    (hg : ∀ u, u.length < n → g.coeff u = 0) :
    g = ∑ u ∈ wordsOfLength n, WordPowerSeries.ofWord u * tailSeries u g := by
  ext w
  rw [WordPowerSeries.coeff_sum]
  by_cases hw : w.length < n
  · rw [hg w hw]
    symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [WordPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : w.take i ≠ u := fun h ↦ by
      have hlen := congrArg List.length h
      rw [mem_wordsOfLength.mp hu, List.length_take] at hlen
      omega
    rw [WordPowerSeries.coeff_ofWord_of_ne hne, zero_mul]
  · push Not at hw
    rw [Finset.sum_eq_single (w.take n)]
    · rw [WordPowerSeries.coeff_mul, Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hw⟩]
      · simp [tailSeries]
      · intro i _ hi
        have hne : w.take i.val ≠ w.take n := fun h ↦ by
          have hlen := congrArg List.length h
          rw [List.length_take, List.length_take, Nat.min_eq_left hw,
            Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hlen
          exact hi (Fin.ext hlen)
        rw [WordPowerSeries.coeff_ofWord_of_ne hne, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro u hu hne
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne' : w.take i.val ≠ u := fun h ↦ by
        have hlen := congrArg List.length h
        rw [mem_wordsOfLength.mp hu, List.length_take,
          Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hlen
        exact hne (by rw [← h, hlen])
      rw [WordPowerSeries.coeff_ofWord_of_ne hne', zero_mul]
    · intro hnot
      exact absurd (mem_wordsOfLength.mpr (by rw [List.length_take, Nat.min_eq_left hw])) hnot

private lemma iharaDeriv_sum_right {ι : Type*} (s : Finset ι) (f : DoubleShuffleSeries ℚ)
    (g : ι → DoubleShuffleSeries ℚ) :
    iharaDeriv f (∑ i ∈ s, g i) = ∑ i ∈ s, iharaDeriv f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iharaDeriv_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iharaDeriv_add_right, ih]

private lemma coeff_iharaDeriv_eq_sum {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0)
    (g : DoubleShuffleSeries ℚ) (w : List HoffmanLetter) :
    (iharaDeriv f g).coeff w =
      ∑ u ∈ wordsOfLengthLT w.length, g.coeff u * (iharaDerivWord f u).coeff w := by
  let gTrunc : DoubleShuffleSeries ℚ :=
    ∑ u ∈ wordsOfLengthLT w.length, g.coeff u • WordPowerSeries.ofWord u
  have hrem0 : ∀ u, u.length < w.length → (g - gTrunc).coeff u = 0 := fun u hu ↦ by
    rw [WordPowerSeries.coeff_sub, WordPowerSeries.coeff_sum, Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      rw [WordPowerSeries.coeff_smul, WordPowerSeries.coeff_ofWord_of_ne (Ne.symm hvu), smul_zero]
    · exact fun hnot ↦ absurd (mem_wordsOfLengthLT.mpr hu) hnot
  have hkill : (iharaDeriv f (g - gTrunc)).coeff w = 0 := by
    rw [eq_sum_ofWord_mul_tailSeries hrem0, iharaDeriv_sum_right, WordPowerSeries.coeff_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hulen : u.length = w.length := mem_wordsOfLength.mp hu
    rw [iharaDeriv_mul hf, iharaDeriv_ofWord hf, WordPowerSeries.coeff_add]
    have h1 : (iharaDerivWord f u * tailSeries u (g - gTrunc)).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hle : (w.take i).length ≤ u.length := by
        rw [List.length_take, hulen]; exact Nat.min_le_right _ _
      rw [iharaDerivWord_coeff_eq_zero_of_le hf hle, zero_mul]
    have h2 : (WordPowerSeries.ofWord u *
        iharaDeriv f (tailSeries u (g - gTrunc))).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.take i.val = u
      · have hlen := congrArg List.length hi
        rw [hulen, List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hlen
        have hdrop : w.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop, iharaDeriv_coeff_nil, mul_zero]
      · rw [WordPowerSeries.coeff_ofWord_of_ne hi, zero_mul]
    rw [h1, h2, add_zero]
  have hadd : iharaDeriv f g = iharaDeriv f (g - gTrunc) + iharaDeriv f gTrunc := by
    rw [← iharaDeriv_add_right, sub_add_cancel]
  rw [hadd, WordPowerSeries.coeff_add, hkill, zero_add]
  simp only [gTrunc, iharaDeriv_sum_right, WordPowerSeries.coeff_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [iharaDeriv_smul_right, iharaDeriv_ofWord hf, WordPowerSeries.coeff_smul, smul_eq_mul]

private noncomputable def liftSeriesQ :
    DoubleShuffleSeries ℚ →ₐ[ℚ] DoubleShuffleSeries DualPair :=
  WordPowerSeries.mapAlgHom (Algebra.ofId ℚ DualPair)

private lemma coeff_liftSeriesQ (s : DoubleShuffleSeries ℚ) (w : List HoffmanLetter) :
    (liftSeriesQ s).coeff w = algebraMap ℚ DualPair (s.coeff w) := rfl

private lemma liftSeriesQ_ofWord (u : List HoffmanLetter) :
    liftSeriesQ (WordPowerSeries.ofWord u) = WordPowerSeries.ofWord u := by
  ext w
  rw [coeff_liftSeriesQ]
  by_cases h : w = u
  · subst h; simp
  · simp [h]

private lemma expEps_eq_one_add (e : DualPair) (f : DoubleShuffleSeries ℚ) :
    expEps e f = 1 + e • liftSeriesQ f := by
  ext w
  rw [coeff_expEps, WordPowerSeries.coeff_add, WordPowerSeries.coeff_one,
    WordPowerSeries.coeff_smul, coeff_liftSeriesQ, smul_eq_mul, Algebra.smul_def, mul_comm]

private lemma invSeries_expEps {e : DualPair} (he2 : e * e = 0)
    {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) :
    WordPowerSeries.invSeries (expEps e f) = expEps e (-f) := by
  have hmul : expEps e f * expEps e (-f) = 1 := by
    rw [expEps_eq_one_add e f, expEps_eq_one_add e (-f)]
    have hsq : (e • liftSeriesQ f) * (e • liftSeriesQ f) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, he2, zero_smul]
    rw [map_neg, smul_neg, mul_add, add_mul, add_mul, one_mul, mul_one, mul_neg, mul_neg, hsq,
      neg_zero, add_zero, one_mul, add_assoc, add_neg_cancel, add_zero]
  calc WordPowerSeries.invSeries (expEps e f)
      = WordPowerSeries.invSeries (expEps e f) * 1 := (mul_one _).symm
    _ = WordPowerSeries.invSeries (expEps e f) * (expEps e f * expEps e (-f)) := by rw [hmul]
    _ = (WordPowerSeries.invSeries (expEps e f) * expEps e f) * expEps e (-f) :=
        (mul_assoc _ _ _).symm
    _ = 1 * expEps e (-f) := by rw [WordPowerSeries.invSeries_mul_self (coeff_expEps_nil e hf)]
    _ = expEps e (-f) := one_mul _

private lemma kappaWord_expEps {e : DualPair} (he2 : e * e = 0)
    {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) (u : List HoffmanLetter) :
    kappaWord (expEps e f) u =
      WordPowerSeries.ofWord u + e • liftSeriesQ (iharaDerivWord f u) := by
  induction u with
  | nil =>
    have h0 : iharaDerivWord f [] = 0 := iharaDerivWord_nil f
    rw [kappaWord_nil, h0, map_zero, smul_zero, add_zero]
    rfl
  | cons a u ih =>
    rw [kappaWord_cons, ih]
    have hletter : kappaLetter (expEps e f) a =
        WordPowerSeries.ofWord [a] + e • liftSeriesQ (iharaDerivWord f [a]) := by
      cases a with
      | x =>
        have hx : kappaLetter (expEps e f) .x = WordPowerSeries.ofWord [.x] :=
          kappaLetter_x (expEps e f)
        rw [hx, iharaDerivWord_singleton_x, map_zero, smul_zero, add_zero]
      | y =>
        have hy : kappaLetter (expEps e f) .y =
            WordPowerSeries.invSeries (expEps e f) * WordPowerSeries.ofWord [.y] * expEps e f :=
          kappaLetter_y (expEps e f)
        rw [hy, invSeries_expEps he2 hf, expEps_eq_one_add e f,
          expEps_eq_one_add e (-f), iharaDerivWord_singleton_y]
        have hsq : ∀ s t : DoubleShuffleSeries DualPair, (e • s) * (e • t) = 0 := fun s t ↦ by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, he2, zero_smul]
        rw [map_neg, map_sub, map_mul, map_mul, liftSeriesQ_ofWord, smul_neg, add_mul, one_mul,
          neg_mul, mul_add, mul_one, add_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          hsq, neg_zero, add_zero, smul_sub]
        abel
    rw [hletter]
    have he2s : (e • liftSeriesQ (iharaDerivWord f [a])) *
        (e • liftSeriesQ (iharaDerivWord f u)) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, he2, zero_smul]
    have happ : iharaDerivWord f (a :: u) =
        iharaDerivWord f [a] * WordPowerSeries.ofWord u +
          WordPowerSeries.ofWord [a] * iharaDerivWord f u :=
      iharaDerivWord_append f [a] u
    rw [happ, map_add, map_mul, map_mul, liftSeriesQ_ofWord, liftSeriesQ_ofWord, mul_add, add_mul,
      add_mul, he2s, add_zero, WordPowerSeries.ofWord_mul_ofWord, List.singleton_append, smul_add,
      smul_mul_assoc, mul_smul_comm]
    abel

/-- **Infinitesimal Ihara product formula** in `DualPair`:
$(1 + \varepsilon_1 f) \circledast (1 + \varepsilon_2 g) =
1 + \varepsilon_1 f + \varepsilon_2 g + \varepsilon_1 \varepsilon_2 (f g + D_f(g))$. -/
theorem iharaMul_expEps_eps1_eps2 {f g : DoubleShuffleSeries ℚ}
    (hf : f.coeff [] = 0) (hg : g.coeff [] = 0) (w : List HoffmanLetter) :
    (iharaMul (expEps DualPair.eps1 f) (expEps DualPair.eps2 g)).coeff w =
      (if w = [] then 1 else 0) + f.coeff w • DualPair.eps1 + g.coeff w • DualPair.eps2 +
        (f * g + iharaDeriv f g).coeff w • DualPair.eps12 := by
  have hkappa : kappaSeries (expEps DualPair.eps1 f) (expEps DualPair.eps2 g) =
      expEps DualPair.eps2 g + DualPair.eps12 • liftSeriesQ (iharaDeriv f g) := by
    ext v
    rw [coeff_kappaSeries, WordPowerSeries.coeff_add, WordPowerSeries.coeff_smul, coeff_liftSeriesQ,
      coeff_iharaDeriv_eq_sum hf g v]
    have hterm : ∀ u ∈ wordsOfLengthLT (v.length + 1),
        (expEps DualPair.eps2 g).coeff u * (kappaWord (expEps DualPair.eps1 f) u).coeff v =
        (if u = v then (expEps DualPair.eps2 g).coeff v else 0) +
        (if u.length < v.length then
          (g.coeff u * (iharaDerivWord f u).coeff v) • DualPair.eps12 else 0) := fun u _ ↦ by
      rw [kappaWord_expEps DualPair.eps1_mul_eps1 hf u, WordPowerSeries.coeff_add,
        WordPowerSeries.coeff_smul, coeff_liftSeriesQ]
      by_cases hu : u = []
      · subst hu
        simp only [iharaDerivWord_nil, WordPowerSeries.coeff_zero, map_zero, smul_zero, add_zero,
          coeff_expEps_nil DualPair.eps2 hg, one_mul, hg, zero_mul, zero_smul, ite_self]
        by_cases hv : ([] : List HoffmanLetter) = v
        · subst hv; simp [hg]
        · simp [hv, Ne.symm hv]
      · rw [coeff_expEps, ite_eq_right hu, zero_add, mul_add]
        have h1 : g.coeff u • DualPair.eps2 *
            (WordPowerSeries.ofWord u : DoubleShuffleSeries DualPair).coeff v =
            if u = v then (expEps DualPair.eps2 g).coeff v else 0 := by
          by_cases huv : u = v
          · subst huv
            simp [coeff_expEps, hu]
          · rw [WordPowerSeries.coeff_ofWord_of_ne (Ne.symm huv), mul_zero, ite_eq_right huv]
        have h2 : g.coeff u • DualPair.eps2 *
            (DualPair.eps1 • algebraMap ℚ DualPair ((iharaDerivWord f u).coeff v)) =
            if u.length < v.length then
              (g.coeff u * (iharaDerivWord f u).coeff v) • DualPair.eps12 else 0 := by
          have hprod : g.coeff u • DualPair.eps2 *
              (DualPair.eps1 • algebraMap ℚ DualPair ((iharaDerivWord f u).coeff v)) =
              (g.coeff u * (iharaDerivWord f u).coeff v) • DualPair.eps12 := by
            apply DualPair.ext <;> simp [DualPair.eps1, DualPair.eps2, DualPair.eps12]
          rw [hprod]
          by_cases hlt : u.length < v.length
          · rw [ite_eq_left hlt]
          · rw [ite_eq_right hlt, iharaDerivWord_coeff_eq_zero_of_le hf (not_lt.mp hlt),
              mul_zero, zero_smul]
        rw [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ u ∈ wordsOfLengthLT (v.length + 1),
        (if u = v then (expEps DualPair.eps2 g).coeff v else 0) =
        (expEps DualPair.eps2 g).coeff v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [huv]
      · exact fun hnot ↦ absurd (mem_wordsOfLengthLT_succ.mpr le_rfl) hnot
    have hB : ∑ u ∈ wordsOfLengthLT (v.length + 1),
        (if u.length < v.length then
          (g.coeff u * (iharaDerivWord f u).coeff v) • DualPair.eps12 else 0) =
        ∑ u ∈ wordsOfLengthLT v.length,
          (g.coeff u * (iharaDerivWord f u).coeff v) • DualPair.eps12 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp only [Finset.mem_filter, mem_wordsOfLengthLT]
      omega
    rw [hA, hB, smul_eq_mul, map_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    apply DualPair.ext <;> simp [DualPair.eps12]
  rw [iharaMul_def, hkappa, expEps_eq_one_add DualPair.eps1 f,
    expEps_eq_one_add DualPair.eps2 g]
  have hmul : (1 + DualPair.eps1 • liftSeriesQ f) *
      (1 + DualPair.eps2 • liftSeriesQ g + DualPair.eps12 • liftSeriesQ (iharaDeriv f g)) =
      1 + DualPair.eps1 • liftSeriesQ f + DualPair.eps2 • liftSeriesQ g +
        DualPair.eps12 • liftSeriesQ (f * g + iharaDeriv f g) := by
    have h12 : (DualPair.eps1 • liftSeriesQ f) *
        (DualPair.eps12 • liftSeriesQ (iharaDeriv f g)) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, DualPair.eps1_mul_eps12, zero_smul]
    have hfg : (DualPair.eps1 • liftSeriesQ f) * (DualPair.eps2 • liftSeriesQ g) =
        DualPair.eps12 • liftSeriesQ (f * g) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, DualPair.eps1_mul_eps2, map_mul]
    rw [map_add, smul_add, add_mul, one_mul, mul_add, mul_add, mul_one, hfg, h12, add_zero]
    abel
  rw [hmul]
  simp only [WordPowerSeries.coeff_add, WordPowerSeries.coeff_one, WordPowerSeries.coeff_smul,
    coeff_liftSeriesQ, smul_eq_mul]
  have hq : ∀ (q : ℚ) (e : DualPair), e * algebraMap ℚ DualPair q = q • e := fun q e ↦ by
    rw [Algebra.smul_def, mul_comm]
  rw [hq, hq, hq]

private lemma iharaMul_expEps_eps12_right {S : DoubleShuffleSeries DualPair}
    (hS0 : S.coeff [] = 1) (hSc0 : ∀ w, w ≠ [] → (S.coeff w).c0 = 0)
    {h : DoubleShuffleSeries ℚ} (hh : h.coeff [] = 0) :
    iharaMul S (expEps DualPair.eps12 h) = S + DualPair.eps12 • liftSeriesQ h := by
  have hkill : ∀ a : DualPair, a.c0 = 0 → a * DualPair.eps12 = 0 := fun a ha ↦ by
    apply DualPair.ext <;> simp [ha, DualPair.eps12]
  have hkill_mul : ∀ a : DualPair, a * DualPair.eps12 = a.c0 • DualPair.eps12 := fun a ↦ by
    apply DualPair.ext <;> simp [DualPair.eps12]
  have hkappa_kill : ∀ (u : List HoffmanLetter) (v : List HoffmanLetter),
      ((kappaWord S u).coeff v).c0 = if v = u then 1 else 0 := by
    intro u v
    have hmap : WordPowerSeries.mapAlgHom DualPair.proj0AlgHom S = 1 := by
      ext z
      rw [WordPowerSeries.coeff_mapAlgHom, WordPowerSeries.coeff_one]
      by_cases hz : z = []
      · subst hz; simp [hS0, DualPair.proj0AlgHom]
      · simp [hz, DualPair.proj0AlgHom, hSc0 z hz]
    have hkw : WordPowerSeries.mapAlgHom DualPair.proj0AlgHom (kappaWord S u) =
        WordPowerSeries.ofWord u := by
      have h1 := mapAlgHom_kappaSeries DualPair.proj0AlgHom S (WordPowerSeries.ofWord u)
      have hof : WordPowerSeries.mapAlgHom DualPair.proj0AlgHom
          (WordPowerSeries.ofWord u : DoubleShuffleSeries DualPair) =
          WordPowerSeries.ofWord u := by
        ext z
        rw [WordPowerSeries.coeff_mapAlgHom]
        by_cases hz : z = u
        · subst hz; simp
        · simp [hz]
      have hone : kappaSeries (1 : DoubleShuffleSeries ℚ) (WordPowerSeries.ofWord u) =
          WordPowerSeries.ofWord u := by
        have h := one_iharaMul (WordPowerSeries.ofWord u : DoubleShuffleSeries ℚ)
        rwa [iharaMul_def, one_mul] at h
      rw [kappaSeries_ofWord, hmap, hof, hone] at h1
      exact h1
    have hv := congrArg (fun T : DoubleShuffleSeries ℚ ↦ T.coeff v) hkw
    change (WordPowerSeries.mapAlgHom DualPair.proj0AlgHom (kappaWord S u)).coeff v = _
    rw [hv]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu]
  have hkappa : kappaSeries S (expEps DualPair.eps12 h) = expEps DualPair.eps12 h := by
    ext w
    rw [coeff_kappaSeries]
    have hterm : ∀ u ∈ wordsOfLengthLT (w.length + 1),
        (expEps DualPair.eps12 h).coeff u * (kappaWord S u).coeff w =
        if u = w then (expEps DualPair.eps12 h).coeff w else 0 := fun u _ ↦ by
      by_cases hu : u = []
      · subst hu
        rw [coeff_expEps_nil DualPair.eps12 hh, one_mul, kappaWord_nil, WordPowerSeries.coeff_one]
        by_cases hw : ([] : List HoffmanLetter) = w
        · subst hw; simp [hh]
        · simp [hw, Ne.symm hw]
      · rw [coeff_expEps, ite_eq_right hu, zero_add, smul_mul_assoc, mul_comm DualPair.eps12,
          hkill_mul, hkappa_kill u w]
        by_cases huw : u = w
        · subst huw; simp [coeff_expEps, hu]
        · simp [huw, Ne.symm huw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single w]
    · simp
    · intro u _ huw; simp [huw]
    · exact fun hnot ↦ absurd (mem_wordsOfLengthLT_succ.mpr le_rfl) hnot
  rw [iharaMul_def, hkappa, expEps_eq_one_add DualPair.eps12 h, mul_add, mul_one]
  congr 1
  ext w
  rw [WordPowerSeries.coeff_mul, WordPowerSeries.coeff_smul, coeff_liftSeriesQ]
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
  · simp [hS0, smul_eq_mul, coeff_liftSeriesQ]
  · intro i _ hi
    have htake_ne : w.take i.val ≠ [] := by
      intro h0; have hlen := congrArg List.length h0
      rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt), List.length_nil] at hlen
      exact hi (Fin.ext hlen)
    rw [WordPowerSeries.coeff_smul, coeff_liftSeriesQ, smul_eq_mul, ← mul_assoc,
      hkill _ (hSc0 _ htake_ne), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Group commutator identity** in `DualPair`:
$((1 + \varepsilon_2 g) \circledast (1 + \varepsilon_1 f))^{\circledast -1} \circledast
((1 + \varepsilon_1 f) \circledast (1 + \varepsilon_2 g)) =
1 + \varepsilon_1 \varepsilon_2 \{f, g\}$. -/
theorem iharaMul_expEps_commutator (f g : IharaLie) :
    iharaMul
      (iharaInv (iharaMul (expEps DualPair.eps2 g.val) (expEps DualPair.eps1 f.val)))
      (iharaMul (expEps DualPair.eps1 f.val) (expEps DualPair.eps2 g.val)) =
    expEps DualPair.eps12 ⁅f, g⁆.val := by
  let S := iharaMul (expEps DualPair.eps2 g.val) (expEps DualPair.eps1 f.val)
  have hS0 : S.coeff [] = 1 := by
    simp [S, f.coeff_nil, g.coeff_nil]
  have hScoeff : ∀ w, S.coeff w =
      (if w = [] then 1 else 0) + g.val.coeff w • DualPair.eps2 + f.val.coeff w • DualPair.eps1 +
        (g.val * f.val + iharaDeriv g.val f.val).coeff w • DualPair.eps12 := fun w ↦ by
    have hmap : S = WordPowerSeries.mapAlgHom DualPair.swapAlgHom
        (iharaMul (expEps DualPair.eps1 g.val) (expEps DualPair.eps2 f.val)) := by
      rw [mapAlgHom_iharaMul]
      have h1 : WordPowerSeries.mapAlgHom DualPair.swapAlgHom (expEps DualPair.eps1 g.val) =
          expEps DualPair.eps2 g.val := by
        ext v; rw [WordPowerSeries.coeff_mapAlgHom, coeff_expEps, coeff_expEps]
        by_cases hv : v = [] <;>
          (apply DualPair.ext <;> simp [hv, DualPair.swapAlgHom, DualPair.eps1, DualPair.eps2])
      have h2 : WordPowerSeries.mapAlgHom DualPair.swapAlgHom (expEps DualPair.eps2 f.val) =
          expEps DualPair.eps1 f.val := by
        ext v; rw [WordPowerSeries.coeff_mapAlgHom, coeff_expEps, coeff_expEps]
        by_cases hv : v = [] <;>
          (apply DualPair.ext <;> simp [hv, DualPair.swapAlgHom, DualPair.eps1, DualPair.eps2])
      rw [h1, h2]
    rw [hmap, WordPowerSeries.coeff_mapAlgHom, iharaMul_expEps_eps1_eps2 g.coeff_nil f.coeff_nil]
    by_cases hw : w = [] <;>
      (apply DualPair.ext <;>
        simp [hw, DualPair.swapAlgHom, DualPair.eps1, DualPair.eps2, DualPair.eps12])
  have hSc0 : ∀ w, w ≠ [] → (S.coeff w).c0 = 0 := fun w hw ↦ by
    rw [hScoeff w]
    simp [hw, DualPair.eps1, DualPair.eps2, DualPair.eps12]
  have heq : iharaMul S (expEps DualPair.eps12 ⁅f, g⁆.val) =
      iharaMul (expEps DualPair.eps1 f.val) (expEps DualPair.eps2 g.val) := by
    rw [iharaMul_expEps_eps12_right hS0 hSc0 ⁅f, g⁆.coeff_nil]
    ext w
    rw [WordPowerSeries.coeff_add, WordPowerSeries.coeff_smul, coeff_liftSeriesQ, hScoeff w,
      iharaMul_expEps_eps1_eps2 f.coeff_nil g.coeff_nil w, IharaLie.val_bracket]
    by_cases hw : w = []
    · apply DualPair.ext <;> simp [hw, DualPair.eps1, DualPair.eps2, DualPair.eps12]
    · apply DualPair.ext <;> simp [hw, DualPair.eps1, DualPair.eps2, DualPair.eps12]
      ring
  calc iharaMul (iharaInv S) (iharaMul (expEps DualPair.eps1 f.val) (expEps DualPair.eps2 g.val))
      = iharaMul (iharaInv S) (iharaMul S (expEps DualPair.eps12 ⁅f, g⁆.val)) := by rw [heq]
    _ = iharaMul (iharaMul (iharaInv S) S) (expEps DualPair.eps12 ⁅f, g⁆.val) :=
        (iharaMul_assoc (iharaInv_coeff_nil S) hS0 _).symm
    _ = iharaMul 1 (expEps DualPair.eps12 ⁅f, g⁆.val) := by rw [iharaInv_iharaMul_self hS0]
    _ = expEps DualPair.eps12 ⁅f, g⁆.val := one_iharaMul _

/-- **Lie-algebra closure of $\mathfrak{dm}_0$ from $\mathsf{DM}_0$ product closure**:
if $\mathsf{DM}_0$ is closed under $\circledast$ universally and over `DualPair`, then
`dm0Submodule` is closed under the Ihara Lie bracket. -/
theorem dm0Submodule_lie_mem_of_closed
    (hmulUniv : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (hmulPair : ∀ {G H : DoubleShuffleSeries DualPair},
      IsInDMZero G → IsInDMZero H → IsInDMZero (iharaMul G H))
    {f g : IharaLie} (hf : f ∈ dm0Submodule) (hg : g ∈ dm0Submodule) :
    ⁅f, g⁆ ∈ dm0Submodule := by
  have h1 : IsInDMZero (expEps DualPair.eps1 f.val) :=
    (isInDMZero_expEps_iff DualPair.eps1_ne_zero DualPair.eps1_mul_eps1 f).mpr hf
  have h2 : IsInDMZero (expEps DualPair.eps2 g.val) :=
    (isInDMZero_expEps_iff DualPair.eps2_ne_zero DualPair.eps2_mul_eps2 g).mpr hg
  have hfg : IsInDMZero (iharaMul (expEps DualPair.eps1 f.val) (expEps DualPair.eps2 g.val)) :=
    hmulPair h1 h2
  have hgf : IsInDMZero (iharaMul (expEps DualPair.eps2 g.val) (expEps DualPair.eps1 f.val)) :=
    hmulPair h2 h1
  have hinv : IsInDMZero
      (iharaInv (iharaMul (expEps DualPair.eps2 g.val) (expEps DualPair.eps1 f.val))) :=
    isInDMZero_iharaInv_of_closed hmulUniv hgf
  have hcomm := hmulPair hinv hfg
  rw [iharaMul_expEps_commutator f g] at hcomm
  exact (isInDMZero_expEps_iff DualPair.eps12_ne_zero DualPair.eps12_mul_eps12 ⁅f, g⁆).mp hcomm

end InfinitesimalCommutator

/-! ### Section 4: Tangent Functionals and Convolution Product Formula -/

section TangentFunctionals

private lemma dmZeroEquivAlgHom_apply_word {R : Type*} [CommRing R] [Algebra ℚ R]
    (G : DoubleShuffleZeroSet R) (w : List HoffmanLetter) :
    dmZeroEquivAlgHom R G (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      G.1.coeff w := by
  rw [dmZeroEquivAlgHom_apply_quot, dmEquivAlgHom_apply_zetaShuffleFormal, shufflePairing_ofWord]

/-- Tangent linear functional $\xi_f : \mathcal{Z}^f_0 \to_{\mathbb{Q}} \mathbb{Q}$ attached to
$f \in \mathfrak{dm}_0$, satisfying $\xi_f(\zeta^f_0(w)) = (f \mid w)$ and the derivation law at
`goncharovCounit`. -/
noncomputable def dm0TangentFunctional {f : IharaLie} (hf : f ∈ dm0Submodule) :
    FormalMZVZeroAlgebra →ₗ[ℚ] ℚ :=
  DualPair.proj1.comp
    (dmZeroEquivAlgHom DualPair
      ⟨expEps DualPair.eps1 f.val,
       (isInDMZero_expEps_iff DualPair.eps1_ne_zero DualPair.eps1_mul_eps1 f).mpr hf⟩).toLinearMap

@[simp]
lemma dm0TangentFunctional_apply_quot_ofWord {f : IharaLie} (hf : f ∈ dm0Submodule)
    (w : List HoffmanLetter) :
    dm0TangentFunctional hf (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      f.val.coeff w := by
  change (dmZeroEquivAlgHom DualPair ⟨expEps DualPair.eps1 f.val, _⟩
    (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))).c1 = f.val.coeff w
  rw [dmZeroEquivAlgHom_apply_word, coeff_expEps]
  split_ifs <;> simp [DualPair.eps1]

/-- Derivation property of `dm0TangentFunctional hf` at `goncharovCounit`. -/
theorem dm0TangentFunctional_mul {f : IharaLie} (hf : f ∈ dm0Submodule)
    (a b : FormalMZVZeroAlgebra) :
    dm0TangentFunctional hf (a * b) =
      goncharovCounit a * dm0TangentFunctional hf b +
        dm0TangentFunctional hf a * goncharovCounit b := by
  let α := dmZeroEquivAlgHom DualPair
    ⟨expEps DualPair.eps1 f.val,
     (isInDMZero_expEps_iff DualPair.eps1_ne_zero DualPair.eps1_mul_eps1 f).mpr hf⟩
  have h0 : DualPair.proj0AlgHom.comp α = goncharovCounit := by
    apply formalMZVZeroAlgHom_ext
    intro w
    simp only [AlgHom.comp_apply, goncharovCounit_apply_quot_ofWord]
    change (α (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))).c0 = _
    rw [dmZeroEquivAlgHom_apply_word, coeff_expEps]
    split_ifs <;> simp [DualPair.eps1]
  have hc0 : ∀ x, (α x).c0 = goncharovCounit x := fun x ↦ congrArg (fun φ ↦ φ x) h0
  change (α (a * b)).c1 = _
  rw [map_mul, DualPair.mul_c1, hc0 a, hc0 b]
  rfl

/-- **Convolution product identity for tangent functionals**: under Goncharov's coproduct on
`FormalMZVZeroAlgebra`, the convolution product of `dm0TangentFunctional hf` and
`dm0TangentFunctional hg` evaluates on word generators to $(f g + D_f(g) \mid w)$. -/
theorem dm0TangentFunctional_convMul
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    {f g : IharaLie} (hf : f ∈ dm0Submodule) (hg : g ∈ dm0Submodule) (w : List HoffmanLetter) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    (WithConv.toConv (dm0TangentFunctional hf) * WithConv.toConv (dm0TangentFunctional hg))
      (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      (f.val * g.val + iharaDeriv f.val g.val).coeff w := by
  dsimp only
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  let α : FormalMZVZeroAlgebra →ₐ[ℚ] DualPair := dmZeroEquivAlgHom DualPair
    ⟨expEps DualPair.eps1 f.val,
     (isInDMZero_expEps_iff DualPair.eps1_ne_zero DualPair.eps1_mul_eps1 f).mpr hf⟩
  let β : FormalMZVZeroAlgebra →ₐ[ℚ] DualPair := dmZeroEquivAlgHom DualPair
    ⟨expEps DualPair.eps2 g.val,
     (isInDMZero_expEps_iff DualPair.eps2_ne_zero DualPair.eps2_mul_eps2 g).mpr hg⟩
  have hα_kill : DualPair.kill2AlgHom.comp α = α := by
    apply formalMZVZeroAlgHom_ext
    intro u
    rw [AlgHom.comp_apply, dmZeroEquivAlgHom_apply_word, coeff_expEps]
    by_cases hu : u = [] <;> (apply DualPair.ext <;> simp [hu, DualPair.kill2AlgHom, DualPair.eps1])
  have hβ_kill : DualPair.kill1AlgHom.comp β = β := by
    apply formalMZVZeroAlgHom_ext
    intro u
    rw [AlgHom.comp_apply, dmZeroEquivAlgHom_apply_word, coeff_expEps]
    by_cases hu : u = [] <;> (apply DualPair.ext <;> simp [hu, DualPair.kill1AlgHom, DualPair.eps2])
  have hα2 : ∀ a, (α a).c2 = 0 ∧ (α a).c12 = 0 := fun a ↦ by
    have h := congrArg (fun φ ↦ φ a) hα_kill
    exact ⟨(congrArg DualPair.c2 h).symm, (congrArg DualPair.c12 h).symm⟩
  have hβ1 : ∀ b, (β b).c1 = 0 ∧ (β b).c12 = 0 := fun b ↦ by
    have h := congrArg (fun φ ↦ φ b) hβ_kill
    exact ⟨(congrArg DualPair.c1 h).symm, (congrArg DualPair.c12 h).symm⟩
  have hβ2 : ∀ b, (β b).c2 = dm0TangentFunctional hg b := by
    have heq : DualPair.swapAlgHom.comp β = dmZeroEquivAlgHom DualPair
        ⟨expEps DualPair.eps1 g.val,
         (isInDMZero_expEps_iff DualPair.eps1_ne_zero DualPair.eps1_mul_eps1 g).mpr hg⟩ := by
      apply formalMZVZeroAlgHom_ext
      intro u
      rw [AlgHom.comp_apply, dmZeroEquivAlgHom_apply_word, dmZeroEquivAlgHom_apply_word,
        coeff_expEps, coeff_expEps]
      by_cases hu : u = [] <;>
        (apply DualPair.ext <;> simp [hu, DualPair.swapAlgHom, DualPair.eps1, DualPair.eps2])
    intro b
    exact congrArg (fun φ ↦ (φ b).c1) heq
  let m : TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra →ₐ[ℚ] DualPair :=
    (Algebra.TensorProduct.lmul' ℚ (S := DualPair)).comp (Algebra.TensorProduct.map α β)
  have hlin : DualPair.proj12.comp m.toLinearMap =
      LinearMap.mul' ℚ ℚ ∘ₗ
        TensorProduct.map (dm0TangentFunctional hf) (dm0TangentFunctional hg) := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, m, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, DualPair.proj12,
      LinearMap.coe_mk, AddHom.coe_mk, DualPair.mul_c12, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    rw [(hα2 a).1, (hα2 a).2, (hβ1 b).1, (hβ1 b).2, hβ2 b]
    simp [dm0TangentFunctional, DualPair.proj1, α]
  have hlhs : (WithConv.toConv (dm0TangentFunctional hf) *
      WithConv.toConv (dm0TangentFunctional hg))
      (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      (m (goncharovComulOfClosed hmul
        (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))))).c12 := by
    change (LinearMap.mul' ℚ ℚ ∘ₗ
        TensorProduct.map (dm0TangentFunctional hf) (dm0TangentFunctional hg))
        (goncharovComulOfClosed hmul
          (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) = _
    rw [← hlin]
    rfl
  rw [hlhs]
  have hmcomp : ((dmZeroEquivAlgHom DualPair).symm (m.comp (goncharovComulOfClosed hmul))).1 =
      iharaMul (expEps DualPair.eps1 f.val) (expEps DualPair.eps2 g.val) := by
    rw [dmZeroEquivAlgHom_symm_comp, dmZeroEquivAlgHom_symm_goncharovComulOfClosed,
      mapAlgHom_iharaMul]
    have hL : WordPowerSeries.mapAlgHom m univLeftSeries = expEps DualPair.eps1 f.val := by
      ext u
      simp only [WordPowerSeries.coeff_mapAlgHom, coeff_univLeftSeries, m, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, α,
        dmZeroEquivAlgHom_apply_word]
    have hR : WordPowerSeries.mapAlgHom m univRightSeries = expEps DualPair.eps2 g.val := by
      ext u
      simp only [WordPowerSeries.coeff_mapAlgHom, coeff_univRightSeries, m, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.lmul'_apply_tmul, one_mul, β,
        dmZeroEquivAlgHom_apply_word]
    rw [hL, hR]
  have hw := congrArg (fun S : DoubleShuffleSeries DualPair ↦ (S.coeff w).c12) hmcomp
  simp only [dmZeroEquivAlgHom_symm_apply_coe, WordPowerSeries.coeff_mapAlgHom,
    coeff_univFormalMZVZeroSeries, AlgHom.comp_apply] at hw
  rw [hw, iharaMul_expEps_eps1_eps2 f.coeff_nil g.coeff_nil w]
  split_ifs <;> simp [DualPair.eps1, DualPair.eps2, DualPair.eps12]

end TangentFunctionals

end PaperLib.MultipleZeta
