module

public import PaperLib.Analysis.Complex.SpectralCurve.Variation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Iterated Residues, Multivariable Residue Variation, and Higher-Order Iteration

This module develops the recursive $n$-variable iterated residue operator built from
`TauCeti.Contour.residue`, proves the multivariable residue variation commutation theorem for
families of weighted $n$-differentials under the fixed-$x$ variational operator
`PaperLib.Complex.SpectralCurve.fixedXVarForm`, and establishes higher-order variational
derivative iteration (`iteratedDeriv`) for residue hierarchies.

## Main definitions

- `PaperLib.Complex.SpectralCurve.iteratedResidue`,
  `PaperLib.Complex.SpectralCurve.IsIteratedMeromorphicAt`: recursive $n$-variable iterated
  residue operator and recursive meromorphy predicate at a pole tuple `p : Fin n → ℂ`.

## Main results

- `PaperLib.Complex.SpectralCurve.iteratedResidue_congr_nhdsNE`,
  `PaperLib.Complex.SpectralCurve.iteratedResidue_append`,
  `PaperLib.Complex.SpectralCurve.iteratedResidue_snoc`,
  `PaperLib.Complex.SpectralCurve.iteratedResidue_prod`,
  `PaperLib.Complex.SpectralCurve.isIteratedMeromorphicAt_prod`,
  `PaperLib.Complex.SpectralCurve.iteratedResidue_add`,
  `PaperLib.Complex.SpectralCurve.isIteratedMeromorphicAt_sum`,
  `PaperLib.Complex.SpectralCurve.iteratedResidue_deriv_coord_eq_zero`: punctured-neighborhood
  congruence, stage splitting (`append`/`snoc`), product factorization, finite-sum linearity, and
  coordinate-derivative vanishing.
- `PaperLib.Complex.SpectralCurve.deriv_t_multidiff_eq_sum_deriv_z_add_fixedXVarForm`,
  `PaperLib.Complex.SpectralCurve.deriv_iteratedResidue_eq_iteratedResidue_fixedXVar`,
  `PaperLib.Complex.SpectralCurve.deriv_iteratedResidue_poly_eq_iteratedResidue_fixedXVar`:
  multivariable total-derivative decomposition, multivariable residue variation commutation, and
  polynomial specialization at `0`.
- `PaperLib.Complex.SpectralCurve.iteratedDeriv_iteratedResidue_eq`,
  `PaperLib.Complex.SpectralCurve.iteratedDeriv_signed_iteratedResidue_eq`: $m$-th variational
  derivative iteration for hierarchies of meromorphic multidifferentials.

## References

- Otto Forster, *Lectures on Riemann Surfaces*, Springer, 1981,
  DOI `10.1007/978-1-4612-5961-9`.
- Peter Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, 2010,
  DOI `10.1007/978-0-8176-4992-0`.
- Bertrand Eynard and Nicolas Orantin, "Invariants of algebraic curves and topological expansion",
  *Communications in Number Theory and Physics*, 2007, DOI `10.4310/cntp.2007.v1.n2.a4`.
- Petr Dunin-Barkowski, Nicolas Orantin, Sergey Shadrin, and Loek Spitz, "Identification of the
  Givental Formula with the Spectral Curve Topological Recursion Procedure",
  *Communications in Mathematical Physics*, 2014, DOI `10.1007/s00220-014-1887-2`.
-/

public noncomputable section

open Filter Topology

namespace PaperLib.Complex.SpectralCurve

/-! ### 1. Iterated `n`-Variable Residue Operator -/

section IteratedResidue

/-- Recursive `n`-variable iterated residue operator
$\mathrm{Res}_{z_0 = p_0} \cdots \mathrm{Res}_{z_{n-1} = p_{n-1}} F(z_0, \dots, z_{n-1})$ built
from `TauCeti.Contour.residue`. -/
@[expose]
def iteratedResidue : (n : ℕ) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | 0, F, p => F p
  | n + 1, F, p =>
      TauCeti.Contour.residue
        (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)) (p 0)

@[simp, grind =]
theorem iteratedResidue_zero (F : (Fin 0 → ℂ) → ℂ) (p : Fin 0 → ℂ) :
    iteratedResidue 0 F p = F p :=
  rfl

@[simp, grind =]
theorem iteratedResidue_succ (n : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ) (p : Fin (n + 1) → ℂ) :
    iteratedResidue (n + 1) F p =
      TauCeti.Contour.residue
        (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)) (p 0) :=
  rfl

/-- Uncurried 1-variable specialization of `iteratedResidue`. -/
theorem iteratedResidue_one (F : (Fin 1 → ℂ) → ℂ) (p : Fin 1 → ℂ) :
    iteratedResidue 1 F p = TauCeti.Contour.residue (fun z₀ ↦ F (fun _ ↦ z₀)) (p 0) := by
  rw [iteratedResidue_succ]; congr 1; ext z₀; rw [iteratedResidue_zero]; congr 1; ext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

/-- Pointwise congruence of `iteratedResidue`. -/
theorem iteratedResidue_congr {n : ℕ} {F G : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ}
    (h : ∀ z : Fin n → ℂ, F z = G z) :
    iteratedResidue n F p = iteratedResidue n G p := by
  congr 1; ext z; exact h z

/-- Punctured-neighborhood congruence of `iteratedResidue`. -/
theorem iteratedResidue_congr_nhdsNE :
    ∀ {n : ℕ} {F G : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ},
      (∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (p i)) ∧
        ∀ z : Fin n → ℂ, (∀ i, z i ∈ U i) → F z = G z) →
      iteratedResidue n F p = iteratedResidue n G p
  | 0, _, _, p, ⟨_, _, hFG⟩ => hFG p fun i ↦ Fin.elim0 i
  | n + 1, F, G, p, ⟨U, hU, hFG⟩ => by
      rw [iteratedResidue_succ, iteratedResidue_succ]
      refine TauCeti.Contour.residue_congr_nhdsNE ?_
      filter_upwards [hU 0] with z₀ hz₀
      refine iteratedResidue_congr_nhdsNE ⟨fun i ↦ U i.succ, fun i ↦ hU i.succ, fun z' hz' ↦ ?_⟩
      exact hFG (Fin.cons z₀ z') fun j ↦
        Fin.cases (by simpa using hz₀) (fun i ↦ by simpa using hz' i) j

@[simp]
theorem iteratedResidue_const_mul (n : ℕ) (c : ℂ) (F : (Fin n → ℂ) → ℂ) (p : Fin n → ℂ) :
    iteratedResidue n (fun z ↦ c * F z) p = c * iteratedResidue n F p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iteratedResidue_succ, ih, TauCeti.Contour.residue_const_mul]

@[simp, grind =]
theorem iteratedResidue_zero_fn (n : ℕ) (p : Fin n → ℂ) :
    iteratedResidue n (fun _ ↦ 0) p = 0 := by
  simpa using iteratedResidue_const_mul n 0 (fun _ ↦ (0 : ℂ)) p

@[simp]
theorem iteratedResidue_neg (n : ℕ) (F : (Fin n → ℂ) → ℂ) (p : Fin n → ℂ) :
    iteratedResidue n (fun z ↦ -F z) p = -iteratedResidue n F p := by
  simpa using iteratedResidue_const_mul n (-1) F p

/-- Transporting `iteratedResidue` across an equality `h : n₁ = n₂` of arities. -/
theorem iteratedResidue_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (F : (Fin n₂ → ℂ) → ℂ) (p : Fin n₂ → ℂ) :
    iteratedResidue n₁ (fun z ↦ F (z ∘ Fin.cast h.symm)) (p ∘ Fin.cast h) =
      iteratedResidue n₂ F p := by
  subst h; rfl

/-- Splitting an `(n + m)`-variable iterated residue into outer `n` and inner `m` stages. -/
theorem iteratedResidue_append :
    ∀ (n m : ℕ) (F : (Fin (n + m) → ℂ) → ℂ) (p : Fin (n + m) → ℂ),
      iteratedResidue (n + m) F p =
        iteratedResidue n
          (fun z₁ ↦ iteratedResidue m (fun z₂ ↦ F (Fin.append z₁ z₂)) (p ∘ Fin.natAdd n))
          (p ∘ Fin.castAdd m)
  | 0, m, F, p => by
      have hzero : m = 0 + m := (Nat.zero_add m).symm
      rw [← iteratedResidue_cast hzero F p, iteratedResidue_zero]
      have hp : p ∘ Fin.natAdd 0 = p ∘ Fin.cast hzero := by ext j; congr 1; ext; simp
      rw [hp]
      refine iteratedResidue_congr fun z₂ ↦ ?_
      congr 1; ext j; symm
      refine Fin.addCases (fun i ↦ Fin.elim0 i) (fun k ↦ ?_) j
      rw [Fin.append_right]; congr 1; ext; simp
  | n + 1, m, F, p => by
      have hsucc : (n + m) + 1 = (n + 1) + m := (Nat.succ_add n m).symm
      rw [← iteratedResidue_cast hsucc F p, iteratedResidue_succ, iteratedResidue_succ]
      have hp0 : (p ∘ Fin.cast hsucc) 0 = (p ∘ Fin.castAdd m) 0 := by
        dsimp only [Function.comp_apply]; congr 1
      rw [hp0]; congr 1; ext z₀
      have htail_p : Fin.tail (p ∘ Fin.cast hsucc) =
          (fun k : Fin (n + m) ↦ p (Fin.cast hsucc k.succ)) := rfl
      rw [htail_p, iteratedResidue_append n m]
      have hp_outer : (fun k : Fin (n + m) ↦ p (Fin.cast hsucc k.succ)) ∘ Fin.castAdd m =
          Fin.tail (p ∘ Fin.castAdd m) := by
        ext i; dsimp only [Function.comp_apply, Fin.tail]; congr 1
      rw [hp_outer]
      refine iteratedResidue_congr fun z₁ ↦ ?_
      have hp_inner : (fun k : Fin (n + m) ↦ p (Fin.cast hsucc k.succ)) ∘ Fin.natAdd n =
          p ∘ Fin.natAdd (n + 1) := by
        ext j; dsimp only [Function.comp_apply]; congr 1; ext
        simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega
      rw [hp_inner]
      refine iteratedResidue_congr fun z₂ ↦ ?_
      congr 1; ext j
      refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · have hidx : Fin.cast hsucc.symm (Fin.castAdd m 0) = 0 := by ext; simp
          rw [Function.comp_apply, hidx, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
        · have hidx : Fin.cast hsucc.symm (Fin.castAdd m i'.succ) = (Fin.castAdd m i').succ := by
            ext; simp
          rw [Function.comp_apply, hidx, Fin.cons_succ, Fin.append_left, Fin.append_left,
            Fin.cons_succ]
      · have hidx : Fin.cast hsucc.symm (Fin.natAdd (n + 1) k) = (Fin.natAdd n k).succ := by
          ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
        rw [Function.comp_apply, hidx, Fin.cons_succ, Fin.append_right, Fin.append_right]

/-- Peeling the last (`n`-th) residue out of an `(n + 1)`-variable `iteratedResidue` via
`Fin.snoc`. -/
theorem iteratedResidue_snoc (n : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ) (p : Fin (n + 1) → ℂ) :
    iteratedResidue (n + 1) F p =
      iteratedResidue n
        (fun z ↦ TauCeti.Contour.residue (fun w ↦ F (Fin.snoc z w)) (p (Fin.last n)))
        (Fin.init p) := by
  rw [iteratedResidue_append n 1 F p]
  change _ = iteratedResidue n _ (p ∘ Fin.castAdd 1)
  refine iteratedResidue_congr fun z ↦ ?_
  rw [iteratedResidue_one]
  have hp_last : (p ∘ Fin.natAdd n) 0 = p (Fin.last n) := by
    dsimp only [Function.comp_apply]; congr 1
  rw [hp_last]; congr 1; ext w; congr 1; ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp [Fin.last]
    rw [Fin.snoc_last, hlast, Fin.append_right]
  · rw [Fin.snoc_castSucc]; exact Fin.append_left z (fun _ : Fin 1 ↦ w) i

/-- Recursive meromorphy predicate for `iteratedResidue` at a pole tuple `p : Fin n → ℂ`. -/
@[expose]
def IsIteratedMeromorphicAt : (n : ℕ) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → Prop
  | 0, _, _ => True
  | n + 1, F, p =>
      MeromorphicAt (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)) (p 0) ∧
        ∀ᶠ z₀ in 𝓝[≠] (p 0), IsIteratedMeromorphicAt n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)

@[simp]
theorem isIteratedMeromorphicAt_zero (F : (Fin 0 → ℂ) → ℂ) (p : Fin 0 → ℂ) :
    IsIteratedMeromorphicAt 0 F p := trivial

/-- Definitional unfolding of `IsIteratedMeromorphicAt (n + 1) F p`. -/
theorem isIteratedMeromorphicAt_succ (n : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ) (p : Fin (n + 1) → ℂ) :
    IsIteratedMeromorphicAt (n + 1) F p ↔
      MeromorphicAt (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)) (p 0) ∧
        ∀ᶠ z₀ in 𝓝[≠] (p 0),
          IsIteratedMeromorphicAt n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p) :=
  Iff.rfl

/-- Additivity of `iteratedResidue` on functions satisfying `IsIteratedMeromorphicAt`. -/
theorem iteratedResidue_add :
    ∀ {n : ℕ} {F G : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ},
      IsIteratedMeromorphicAt n F p →
      IsIteratedMeromorphicAt n G p →
      iteratedResidue n (fun z ↦ F z + G z) p =
        iteratedResidue n F p + iteratedResidue n G p
  | 0, _, _, _, _, _ => rfl
  | n + 1, F, G, p, ⟨hFm, hFev⟩, ⟨hGm, hGev⟩ => by
      rw [iteratedResidue_succ, iteratedResidue_succ, iteratedResidue_succ]
      have hcongr :
          (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z') + G (Fin.cons z₀ z'))
            (Fin.tail p)) =ᶠ[𝓝[≠] (p 0)]
          (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)) +
            (fun z₀ ↦ iteratedResidue n (fun z' ↦ G (Fin.cons z₀ z')) (Fin.tail p)) := by
        filter_upwards [hFev, hGev] with z₀ hzF hzG
        exact iteratedResidue_add hzF hzG
      rw [TauCeti.Contour.residue_congr_nhdsNE hcongr, TauCeti.Contour.residue_add hFm hGm]

/-- Closure of `IsIteratedMeromorphicAt` under binary addition. -/
theorem isIteratedMeromorphicAt_add :
    ∀ {n : ℕ} {F G : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ},
      IsIteratedMeromorphicAt n F p →
      IsIteratedMeromorphicAt n G p →
      IsIteratedMeromorphicAt n (fun z ↦ F z + G z) p
  | 0, _, _, _, _, _ => trivial
  | n + 1, F, G, p, ⟨hFm, hFev⟩, ⟨hGm, hGev⟩ => by
      have hcongr :
          (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z') + G (Fin.cons z₀ z'))
            (Fin.tail p)) =ᶠ[𝓝[≠] (p 0)]
          (fun z₀ ↦ iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p)) +
            (fun z₀ ↦ iteratedResidue n (fun z' ↦ G (Fin.cons z₀ z')) (Fin.tail p)) := by
        filter_upwards [hFev, hGev] with z₀ hzF hzG
        exact iteratedResidue_add hzF hzG
      refine ⟨(hFm.add hGm).congr hcongr.symm, ?_⟩
      filter_upwards [hFev, hGev] with z₀ hzF hzG
      exact isIteratedMeromorphicAt_add hzF hzG

/-- The identically zero function satisfies `IsIteratedMeromorphicAt` at every pole tuple. -/
theorem isIteratedMeromorphicAt_zero_fn :
    ∀ (n : ℕ) (p : Fin n → ℂ), IsIteratedMeromorphicAt n (fun _ ↦ 0) p
  | 0, _ => trivial
  | n + 1, p => by
      rw [isIteratedMeromorphicAt_succ]
      simp only [iteratedResidue_zero_fn]
      exact ⟨analyticAt_const.meromorphicAt,
        Eventually.of_forall fun _ ↦ isIteratedMeromorphicAt_zero_fn n (Fin.tail p)⟩

/-- Closure of `IsIteratedMeromorphicAt` under left scalar multiplication. -/
theorem isIteratedMeromorphicAt_const_mul :
    ∀ {n : ℕ} (c : ℂ) {F : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ},
      IsIteratedMeromorphicAt n F p → IsIteratedMeromorphicAt n (fun z ↦ c * F z) p
  | 0, _, _, _, _ => trivial
  | n + 1, c, F, p, ⟨hFm, hFev⟩ => by
      rw [isIteratedMeromorphicAt_succ]
      refine ⟨?_, hFev.mono fun _ h ↦ isIteratedMeromorphicAt_const_mul c h⟩
      have heq : (fun z₀ ↦ iteratedResidue n (fun z' ↦ c * F (Fin.cons z₀ z')) (Fin.tail p)) =
          fun z₀ ↦ c * iteratedResidue n (fun z' ↦ F (Fin.cons z₀ z')) (Fin.tail p) := by
        ext z₀; exact iteratedResidue_const_mul n c _ _
      rw [heq]; exact analyticAt_const.meromorphicAt.mul hFm

/-- Congruence of `IsIteratedMeromorphicAt` for functions agreeing on a punctured polydisk
around `p`. -/
theorem isIteratedMeromorphicAt_congr_nhdsNE :
    ∀ {n : ℕ} {F G : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ},
      (∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (p i)) ∧
        ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ U i) → F zs = G zs) →
      IsIteratedMeromorphicAt n F p → IsIteratedMeromorphicAt n G p
  | 0, _, _, _, _, _ => trivial
  | n + 1, F, G, p, ⟨U, hU, hFG⟩, ⟨hFm, hFev⟩ => by
      rw [isIteratedMeromorphicAt_succ]
      refine ⟨hFm.congr ?_, ?_⟩
      · filter_upwards [hU 0] with z₀ hz₀
        exact iteratedResidue_congr_nhdsNE ⟨fun i ↦ U i.succ, fun i ↦ hU i.succ, fun z' hz' ↦
          hFG (Fin.cons z₀ z') (Fin.cases (by simpa using hz₀) (fun i ↦ by simpa using hz' i))⟩
      · filter_upwards [hU 0, hFev] with z₀ hz₀ hFz₀
        exact isIteratedMeromorphicAt_congr_nhdsNE ⟨fun i ↦ U i.succ, fun i ↦ hU i.succ,
          fun z' hz' ↦ hFG (Fin.cons z₀ z')
            (Fin.cases (by simpa using hz₀) (fun i ↦ by simpa using hz' i))⟩ hFz₀

/-- Finite-sum closure and linearity of `iteratedResidue` under `IsIteratedMeromorphicAt`. -/
theorem isIteratedMeromorphicAt_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    {F : ι → (Fin n → ℂ) → ℂ} {p : Fin n → ℂ}
    (hs : ∀ i ∈ s, IsIteratedMeromorphicAt n (F i) p) :
    IsIteratedMeromorphicAt n (fun z ↦ ∑ i ∈ s, F i z) p ∧
      iteratedResidue n (fun z ↦ ∑ i ∈ s, F i z) p =
        ∑ i ∈ s, iteratedResidue n (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa only [Finset.sum_empty] using isIteratedMeromorphicAt_zero_fn n p
    · simp only [Finset.sum_empty, iteratedResidue_zero_fn]
  | insert a s ha ih =>
    obtain ⟨hsm, hseq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have ham : IsIteratedMeromorphicAt n (F a) p := hs a (Finset.mem_insert_self a s)
    have hfn : (fun z ↦ ∑ i ∈ insert a s, F i z) = fun z ↦ F a z + ∑ i ∈ s, F i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfn]
    exact ⟨isIteratedMeromorphicAt_add ham hsm,
      by rw [iteratedResidue_add ham hsm, hseq, Finset.sum_insert ha]⟩

/-- Vanishing of `iteratedResidue` on a partial `z i`-derivative when the `i`-th partial derivative
commutes past the inner `(n - 1 - i)` residues to an exact meromorphic derivative at `p i`. -/
theorem iteratedResidue_deriv_coord_eq_zero {n : ℕ} (i : Fin n)
    (G : (Fin n → ℂ) → ℂ) (p : Fin n → ℂ)
    (hcomm_inner : ∀ z₀ : Fin i.val → ℂ,
      (∀ j : Fin i.val, z₀ j ≠ p (Fin.castLT j (lt_trans j.isLt i.isLt))) →
      MeromorphicAt
        (fun w ↦ iteratedResidue (n - 1 - i.val)
          (fun z₂ ↦ G (Fin.append (Fin.snoc z₀ w) z₂ ∘
            Fin.cast (by have := i.isLt; omega)))
          (fun k ↦ p (Fin.cast (by have := i.isLt; omega)
            (Fin.natAdd (i.val + 1) k))))
        (p i) ∧
      (fun w ↦ iteratedResidue (n - 1 - i.val)
        (fun z₂ ↦ deriv (fun u ↦ G (Function.update
          (Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast (by have := i.isLt; omega)) i u)) w)
        (fun k ↦ p (Fin.cast (by have := i.isLt; omega)
          (Fin.natAdd (i.val + 1) k)))) =ᶠ[𝓝[≠] (p i)]
      deriv (fun w ↦ iteratedResidue (n - 1 - i.val)
        (fun z₂ ↦ G (Fin.append (Fin.snoc z₀ w) z₂ ∘
          Fin.cast (by have := i.isLt; omega)))
        (fun k ↦ p (Fin.cast (by have := i.isLt; omega)
          (Fin.natAdd (i.val + 1) k))))) :
    iteratedResidue n (fun z ↦ deriv (fun w ↦ G (Function.update z i w)) (z i)) p = 0 := by
  have hsplit : n = (i.val + 1) + (n - 1 - i.val) := by have := i.isLt; omega
  set m := n - 1 - i.val
  rw [← iteratedResidue_cast hsplit.symm
    (fun z ↦ deriv (fun w ↦ G (Function.update z i w)) (z i)) p]
  rw [iteratedResidue_append (i.val + 1) m, iteratedResidue_snoc i.val]
  set p_head := Fin.init ((p ∘ Fin.cast hsplit.symm) ∘ Fin.castAdd m)
  set p_mid := ((p ∘ Fin.cast hsplit.symm) ∘ Fin.castAdd m) (Fin.last i.val)
  set p_tail := (p ∘ Fin.cast hsplit.symm) ∘ Fin.natAdd (i.val + 1)
  have hzero_inner :
      ∃ U : Fin i.val → Set ℂ, (∀ j : Fin i.val, U j ∈ 𝓝[≠] (p_head j)) ∧
        ∀ z₀ : Fin i.val → ℂ, (∀ j, z₀ j ∈ U j) →
          TauCeti.Contour.residue
            (fun w ↦ iteratedResidue m
              (fun z₂ ↦ deriv
                (fun u ↦ G (Function.update
                  (Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast hsplit) i u))
                ((Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast hsplit) i))
              p_tail) p_mid = 0 := by
    refine ⟨fun j ↦ {p_head j}ᶜ, fun j ↦ self_mem_nhdsWithin, fun z₀ hz₀ ↦ ?_⟩
    have hz₀_ne : ∀ j : Fin i.val, z₀ j ≠ p (Fin.castLT j (lt_trans j.isLt i.isLt)) := by
      intro j
      have hidx : Fin.cast hsplit.symm (Fin.castAdd m j.castSucc) =
          Fin.castLT j (lt_trans j.isLt i.isLt) := by ext; simp
      simpa [p_head, Fin.init, hidx] using hz₀ j
    have hpi : p_mid = p i := by
      dsimp only [p_mid, Function.comp_apply]; congr 1
    rw [hpi]
    obtain ⟨hm_inner, hev_inner⟩ := hcomm_inner z₀ hz₀_ne
    have hval_i : ∀ (w : ℂ) (z₂ : Fin m → ℂ),
        (Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast hsplit) i = w := by
      intro w z₂
      have hidx : Fin.cast hsplit i = Fin.castAdd m (Fin.last i.val) := by ext; simp [Fin.last]
      rw [Function.comp_apply, hidx, Fin.append_left, Fin.snoc_last]
    have heq1 :
        (fun w ↦ iteratedResidue m
          (fun z₂ ↦ deriv
            (fun u ↦ G (Function.update
              (Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast hsplit) i u))
            ((Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast hsplit) i)) p_tail) =
        (fun w ↦ iteratedResidue m
          (fun z₂ ↦ deriv
            (fun u ↦ G (Function.update
              (Fin.append (Fin.snoc z₀ w) z₂ ∘ Fin.cast hsplit) i u)) w)
          (fun k ↦ p (Fin.cast hsplit.symm (Fin.natAdd (i.val + 1) k)))) := by
      ext w
      exact iteratedResidue_congr fun z₂ ↦ by rw [hval_i w z₂]
    rw [heq1, TauCeti.Contour.residue_congr_nhdsNE hev_inner,
      TauCeti.Contour.residue_deriv_eq_zero hm_inner]
  rw [iteratedResidue_congr_nhdsNE (G := fun _ ↦ 0) hzero_inner, iteratedResidue_zero_fn]

/-- **Product factorization of `iteratedResidue`** (`\label{prop:sc-laurent-duality}`): the iterated
residue of a product of independent single-variable functions factors into the product of their
single-variable residues. -/
theorem iteratedResidue_prod : ∀ {n : ℕ} (g : Fin n → ℂ → ℂ) (p : Fin n → ℂ),
    iteratedResidue n (fun zs ↦ ∏ i, g i (zs i)) p =
      ∏ i, TauCeti.Contour.residue (g i) (p i)
  | 0, _, _ => by simp
  | n + 1, g, p => by
    rw [iteratedResidue_succ, Fin.prod_univ_succ,
      show (fun z₀ ↦ iteratedResidue n
        (fun z' ↦ ∏ i : Fin (n + 1), g i ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i)) (Fin.tail p)) =
        fun z₀ ↦ (∏ j : Fin n, TauCeti.Contour.residue (g j.succ) (p j.succ)) * g 0 z₀ by
        ext z₀; simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [iteratedResidue_const_mul,
          iteratedResidue_prod (fun j ↦ g j.succ) (Fin.tail p), mul_comm]; rfl,
      TauCeti.Contour.residue_const_mul, mul_comm]

/-- A scalar multiple of a product of single-variable meromorphic functions satisfies
`IsIteratedMeromorphicAt`. -/
theorem isIteratedMeromorphicAt_prod :
    ∀ {n : ℕ} (c : ℂ) (g : Fin n → ℂ → ℂ) (p : Fin n → ℂ), (∀ i, MeromorphicAt (g i) (p i)) →
      IsIteratedMeromorphicAt n (fun zs ↦ c * ∏ i, g i (zs i)) p
  | 0, _, _, _, _ => trivial
  | n + 1, c, g, p, hm => by
    rw [isIteratedMeromorphicAt_succ]
    refine ⟨?_, Eventually.of_forall fun z₀ ↦ ?_⟩
    · rw [show (fun z₀ ↦ iteratedResidue n
          (fun z' ↦ c * ∏ i : Fin (n + 1), g i ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i))
          (Fin.tail p)) =
          (fun _ ↦ c * ∏ j : Fin n, TauCeti.Contour.residue (g j.succ) (p j.succ)) * g 0 by
        ext z₀; simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc,
          Pi.mul_apply]
        rw [iteratedResidue_const_mul,
          iteratedResidue_prod (fun j ↦ g j.succ) (Fin.tail p)]; ring_nf; rfl]
      exact analyticAt_const.meromorphicAt.mul (hm 0)
    · rw [show (fun z' : Fin n → ℂ ↦
          c * ∏ i : Fin (n + 1), g i ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i)) =
          fun z' ↦ (c * g 0 z₀) * ∏ j : Fin n, g j.succ (z' j) by
        ext z'; simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]]
      exact isIteratedMeromorphicAt_prod (c * g 0 z₀) (fun j ↦ g j.succ) (Fin.tail p)
        (fun j ↦ hm j.succ)

/-- Concrete non-zero 2-variable witness for `iteratedResidue_prod`:
$\mathrm{Res}_{z_0 = 0}\mathrm{Res}_{z_1 = 0} (2 / z_0) \cdot (3 / z_1) = 6$. -/
private theorem iteratedResidue_prod_witness :
    iteratedResidue 2
      (fun zs : Fin 2 → ℂ ↦ ∏ i : Fin 2, (if i = 0 then (2 : ℂ) else 3) * (zs i)⁻¹) 0 = 6 := by
  rw [iteratedResidue_prod (fun i z ↦ (if i = 0 then (2 : ℂ) else 3) * z⁻¹) 0,
    Fin.prod_univ_two]
  simp only [Pi.zero_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  have h1 : TauCeti.Contour.residue (fun z : ℂ ↦ (2 : ℂ) * z⁻¹) 0 = 2 := by
    simpa using TauCeti.Contour.residue_const_mul_sub_inv (2 : ℂ) (0 : ℂ)
  have h2 : TauCeti.Contour.residue (fun z : ℂ ↦ (3 : ℂ) * z⁻¹) 0 = 3 := by
    simpa using TauCeti.Contour.residue_const_mul_sub_inv (3 : ℂ) (0 : ℂ)
  rw [h1, h2]; norm_num

end IteratedResidue

/-! ### 2. Multivariable Residue Variation Identity -/

section MultivariableVariation

/-- **Multivariable total-derivative decomposition** of a weighted `n`-differential coefficient
$\big(\prod_{i=1}^n P_i(X(t, z_i))\big) \, W(t, z) \, \prod_{i=1}^n \partial_z X(t, z_i)$:
its `t`-derivative equals the sum of exact `z_i`-derivatives plus the fixed-$x$ variational form
$\big(\prod_{i=1}^n P_i(X(t, z_i))\big) \, \delta_t^{(n)} \omega(t, z)$. -/
theorem deriv_t_multidiff_eq_sum_deriv_z_add_fixedXVarForm
    {X : ℂ → ℂ → ℂ} {n : ℕ} {W : ℂ → (Fin n → ℂ) → ℂ} {P : Fin n → ℂ → ℂ}
    {t : ℂ} {z : Fin n → ℂ}
    (hP : ∀ i : Fin n, DifferentiableAt ℂ (P i) (X t (z i)))
    (hXt : ∀ i : Fin n, DifferentiableAt ℂ (fun s ↦ X s (z i)) t)
    (hXz_ne : ∀ i : Fin n, deriv (X t) (z i) ≠ 0)
    (hWt : DifferentiableAt ℂ (fun s ↦ W s z) t)
    (hWz : ∀ i : Fin n, DifferentiableAt ℂ (fun w ↦ W t (Function.update z i w)) (z i))
    (hdX_t : ∀ i : Fin n, DifferentiableAt ℂ (fun s ↦ deriv (X s) (z i)) t)
    (hdX_z : ∀ i : Fin n, DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t) (z i))
    (hmixed : ∀ i : Fin n,
      deriv (fun s ↦ deriv (X s) (z i)) t = deriv (fun w ↦ deriv (fun s ↦ X s w) t) (z i)) :
    deriv (fun s ↦ (∏ i : Fin n, P i (X s (z i))) * W s z * ∏ i : Fin n, deriv (X s) (z i)) t =
      (∑ i : Fin n, deriv
        (fun w ↦ (∏ j : Fin n, P j (X t (Function.update z i w j))) *
          W t (Function.update z i w) *
          (deriv (fun s ↦ X s w) t *
            ∏ j ∈ Finset.univ.erase i, deriv (X t) (z j))) (z i)) +
        (∏ i : Fin n, P i (X t (z i))) * fixedXVarForm X n W t z := by
  classical
  set A : Fin n → ℂ → ℂ := fun i s ↦ P i (X s (z i)) * deriv (X s) (z i)
  have hA_diff : ∀ i : Fin n, DifferentiableAt ℂ (A i) t := fun i ↦
    ((hP i).comp t (hXt i)).mul (hdX_t i)
  have hA_deriv : ∀ i : Fin n, deriv (A i) t =
      deriv (P i) (X t (z i)) * deriv (fun s ↦ X s (z i)) t * deriv (X t) (z i) +
        P i (X t (z i)) * deriv (fun s ↦ deriv (X s) (z i)) t := fun i ↦
    (((hP i).hasDerivAt.comp t (hXt i).hasDerivAt).mul (hdX_t i).hasDerivAt).deriv
  have hlhs_eq :
      (fun s ↦ (∏ i : Fin n, P i (X s (z i))) * W s z * ∏ i : Fin n, deriv (X s) (z i)) =
      fun s ↦ (∏ i : Fin n, A i s) * W s z := by
    ext s; rw [Finset.prod_mul_distrib]; ring
  have hprodA_diff : DifferentiableAt ℂ (fun s ↦ ∏ i : Fin n, A i s) t :=
    DifferentiableAt.fun_finsetProd fun i _ ↦ hA_diff i
  have hlhs : deriv (fun s ↦ (∏ i : Fin n, A i s) * W s z) t =
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A j t) * deriv (A i) t) * W t z +
        (∏ i : Fin n, A i t) * deriv (fun s ↦ W s z) t := by
    rw [deriv_fun_mul hprodA_diff hWt, deriv_fun_finsetProd fun i _ ↦ hA_diff i]
    simp only [smul_eq_mul]
  have hrhs_i : ∀ i : Fin n,
      deriv (fun w ↦ (∏ j : Fin n, P j (X t (Function.update z i w j))) *
        W t (Function.update z i w) *
        (deriv (fun s ↦ X s w) t *
          ∏ j ∈ Finset.univ.erase i, deriv (X t) (z j))) (z i) =
      (∏ j ∈ Finset.univ.erase i, A j t) *
        ((deriv (P i) (X t (z i)) * deriv (X t) (z i) * W t z +
          P i (X t (z i)) * deriv (fun w ↦ W t (Function.update z i w)) (z i)) *
            deriv (fun s ↦ X s (z i)) t +
          P i (X t (z i)) * W t z * deriv (fun w ↦ deriv (fun s ↦ X s w) t) (z i)) := by
    intro i
    have hXz_i : DifferentiableAt ℂ (X t) (z i) := differentiableAt_of_deriv_ne_zero (hXz_ne i)
    have hfn_i :
        (fun w ↦ (∏ j : Fin n, P j (X t (Function.update z i w j))) *
          W t (Function.update z i w) *
          (deriv (fun s ↦ X s w) t *
            ∏ j ∈ Finset.univ.erase i, deriv (X t) (z j))) =
        fun w ↦ (∏ j ∈ Finset.univ.erase i, A j t) *
          ((P i (X t w) * W t (Function.update z i w)) * deriv (fun s ↦ X s w) t) := by
      ext w
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ P j (X t (Function.update z i w j))) (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, P j (X t (Function.update z i w j)) =
          ∏ j ∈ Finset.univ.erase i, P j (X t (z j)) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, herase]
      have hcomb : (∏ j ∈ Finset.univ.erase i, P j (X t (z j))) *
          (∏ j ∈ Finset.univ.erase i, deriv (X t) (z j)) =
          ∏ j ∈ Finset.univ.erase i, A j t := Finset.prod_mul_distrib.symm
      calc P i (X t w) * (∏ j ∈ Finset.univ.erase i, P j (X t (z j))) *
              W t (Function.update z i w) *
              (deriv (fun s ↦ X s w) t * ∏ j ∈ Finset.univ.erase i, deriv (X t) (z j))
          = ((∏ j ∈ Finset.univ.erase i, P j (X t (z j))) *
              ∏ j ∈ Finset.univ.erase i, deriv (X t) (z j)) *
              ((P i (X t w) * W t (Function.update z i w)) * deriv (fun s ↦ X s w) t) := by ring
        _ = (∏ j ∈ Finset.univ.erase i, A j t) *
              ((P i (X t w) * W t (Function.update z i w)) * deriv (fun s ↦ X s w) t) := by
            rw [hcomb]
    rw [hfn_i, deriv_const_mul_field]
    have hPi_z : HasDerivAt (fun w ↦ P i (X t w))
        (deriv (P i) (X t (z i)) * deriv (X t) (z i)) (z i) :=
      (hP i).hasDerivAt.comp (z i) hXz_i.hasDerivAt
    have hhd : deriv (fun w ↦ P i (X t w) * W t (Function.update z i w) *
        deriv (fun s ↦ X s w) t) (z i) =
        (deriv (P i) (X t (z i)) * deriv (X t) (z i) * W t (Function.update z i (z i)) +
          P i (X t (z i)) * deriv (fun w ↦ W t (Function.update z i w)) (z i)) *
          deriv (fun s ↦ X s (z i)) t +
        P i (X t (z i)) * W t (Function.update z i (z i)) *
          deriv (fun w ↦ deriv (fun s ↦ X s w) t) (z i) :=
      ((hPi_z.mul (hWz i).hasDerivAt).mul (hdX_z i).hasDerivAt).deriv
    rw [hhd, Function.update_eq_self]
  have hvar_eq : (∏ i : Fin n, P i (X t (z i))) * fixedXVarForm X n W t z =
      (∏ i : Fin n, A i t) * deriv (fun s ↦ W s z) t -
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A j t) *
          (P i (X t (z i)) * deriv (fun s ↦ X s (z i)) t *
            deriv (fun w ↦ W t (Function.update z i w)) (z i)) := by
    rw [fixedXVarForm_def, fixedXVar_def]
    have hPA : (∏ i : Fin n, P i (X t (z i))) * (∏ i : Fin n, deriv (X t) (z i)) =
        ∏ i : Fin n, A i t := Finset.prod_mul_distrib.symm
    have hmul : (∏ i : Fin n, P i (X t (z i))) *
        ((deriv (fun s ↦ W s z) t -
          ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (X t) (z i)) *
            deriv (fun w ↦ W t (Function.update z i w)) (z i)) *
          ∏ i : Fin n, deriv (X t) (z i)) =
        ((∏ i : Fin n, P i (X t (z i))) * ∏ i : Fin n, deriv (X t) (z i)) *
          (deriv (fun s ↦ W s z) t -
            ∑ i : Fin n, (deriv (fun s ↦ X s (z i)) t / deriv (X t) (z i)) *
              deriv (fun w ↦ W t (Function.update z i w)) (z i)) := by ring
    rw [hmul, hPA, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ A j t) (Finset.mem_univ i)]
    dsimp only [A]; field_simp [hXz_ne i]
  rw [hlhs_eq, hlhs, hvar_eq, Finset.sum_mul]
  have hsum_match :
      (∑ i : Fin n, deriv
        (fun w ↦ (∏ j : Fin n, P j (X t (Function.update z i w j))) *
          W t (Function.update z i w) *
          (deriv (fun s ↦ X s w) t *
            ∏ j ∈ Finset.univ.erase i, deriv (X t) (z j))) (z i)) =
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A j t) * deriv (A i) t * W t z) +
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A j t) *
        (P i (X t (z i)) * deriv (fun s ↦ X s (z i)) t *
          deriv (fun w ↦ W t (Function.update z i w)) (z i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrhs_i i, hA_deriv i, hmixed i]; ring
  rw [hsum_match]; ring

/-- **Multivariable Residue Variation Commutation** for general `t`-independent multipliers
`P : Fin n → ℂ → ℂ` at an arbitrary pole tuple `p : Fin n → ℂ`. -/
theorem deriv_iteratedResidue_eq_iteratedResidue_fixedXVar
    {X : ℂ → ℂ → ℂ} {n : ℕ} {W : ℂ → (Fin n → ℂ) → ℂ} {P : Fin n → ℂ → ℂ}
    {t₀ : ℂ} {p : Fin n → ℂ}
    (hcomm : HasDerivAt
      (fun s ↦ iteratedResidue n
        (fun z ↦ (∏ i : Fin n, P i (X s (z i))) * W s z * ∏ i : Fin n, deriv (X s) (z i)) p)
      (iteratedResidue n
        (fun z ↦ deriv
          (fun s ↦ (∏ i : Fin n, P i (X s (z i))) * W s z * ∏ i : Fin n, deriv (X s) (z i)) t₀) p)
      t₀)
    (hloc : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (p i)) ∧
      ∀ z : Fin n → ℂ, (∀ i, z i ∈ U i) →
        (∀ i, DifferentiableAt ℂ (P i) (X t₀ (z i))) ∧
        (∀ i, DifferentiableAt ℂ (fun s ↦ X s (z i)) t₀) ∧
        (∀ i, deriv (X t₀) (z i) ≠ 0) ∧
        DifferentiableAt ℂ (fun s ↦ W s z) t₀ ∧
        (∀ i, DifferentiableAt ℂ (fun w ↦ W t₀ (Function.update z i w)) (z i)) ∧
        (∀ i, DifferentiableAt ℂ (fun s ↦ deriv (X s) (z i)) t₀) ∧
        (∀ i, DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t₀) (z i)) ∧
        (∀ i, deriv (fun s ↦ deriv (X s) (z i)) t₀ =
          deriv (fun w ↦ deriv (fun s ↦ X s w) t₀) (z i)))
    (hexact_mero : ∀ i : Fin n, IsIteratedMeromorphicAt n
      (fun z ↦ deriv
        (fun w ↦ (∏ j : Fin n, P j (X t₀ (Function.update z i w j))) *
          W t₀ (Function.update z i w) *
          (deriv (fun s ↦ X s w) t₀ *
            ∏ j ∈ Finset.univ.erase i, deriv (X t₀) (z j))) (z i)) p)
    (hexact_zero : ∀ i : Fin n, iteratedResidue n
      (fun z ↦ deriv
        (fun w ↦ (∏ j : Fin n, P j (X t₀ (Function.update z i w j))) *
          W t₀ (Function.update z i w) *
          (deriv (fun s ↦ X s w) t₀ *
            ∏ j ∈ Finset.univ.erase i, deriv (X t₀) (z j))) (z i)) p = 0)
    (hvar_mero : IsIteratedMeromorphicAt n
      (fun z ↦ (∏ i : Fin n, P i (X t₀ (z i))) * fixedXVarForm X n W t₀ z) p) :
    deriv (fun s ↦ iteratedResidue n
      (fun z ↦ (∏ i : Fin n, P i (X s (z i))) * W s z * ∏ i : Fin n, deriv (X s) (z i)) p) t₀ =
    iteratedResidue n
      (fun z ↦ (∏ i : Fin n, P i (X t₀ (z i))) * fixedXVarForm X n W t₀ z) p := by
  rw [hcomm.deriv]
  set E : Fin n → (Fin n → ℂ) → ℂ := fun i z ↦ deriv
    (fun w ↦ (∏ j : Fin n, P j (X t₀ (Function.update z i w j))) *
      W t₀ (Function.update z i w) *
      (deriv (fun s ↦ X s w) t₀ *
        ∏ j ∈ Finset.univ.erase i, deriv (X t₀) (z j))) (z i)
  set V : (Fin n → ℂ) → ℂ :=
    fun z ↦ (∏ i : Fin n, P i (X t₀ (z i))) * fixedXVarForm X n W t₀ z
  obtain ⟨U, hU, hU_prop⟩ := hloc
  have hcongr : iteratedResidue n
      (fun z ↦ deriv
        (fun s ↦ (∏ i : Fin n, P i (X s (z i))) * W s z * ∏ i : Fin n, deriv (X s) (z i)) t₀) p =
      iteratedResidue n (fun z ↦ (∑ i : Fin n, E i z) + V z) p := by
    refine iteratedResidue_congr_nhdsNE ⟨U, hU, fun z hz ↦ ?_⟩
    obtain ⟨hP, hXt, hXz_ne, hWt, hWz, hdX_t, hdX_z, hmixed⟩ := hU_prop z hz
    exact deriv_t_multidiff_eq_sum_deriv_z_add_fixedXVarForm
      hP hXt hXz_ne hWt hWz hdX_t hdX_z hmixed
  obtain ⟨hsum_mero, hsum_eq⟩ := isIteratedMeromorphicAt_sum Finset.univ (F := E) (p := p)
    fun i _ ↦ hexact_mero i
  rw [hcongr, iteratedResidue_add hsum_mero hvar_mero, hsum_eq,
    Finset.sum_eq_zero fun i _ ↦ hexact_zero i, zero_add]

/-- **Polynomial specialization of multivariable residue variation at `z_1 = \dots = z_n = 0`.**
For any tuple of `t`-independent polynomials `P : Fin n → Polynomial ℂ`, polynomial
differentiability is discharged automatically (`(P i).differentiableAt`). -/
theorem deriv_iteratedResidue_poly_eq_iteratedResidue_fixedXVar
    {X : ℂ → ℂ → ℂ} {n : ℕ} {W : ℂ → (Fin n → ℂ) → ℂ} {P : Fin n → Polynomial ℂ}
    {t₀ : ℂ}
    (hcomm : HasDerivAt
      (fun s ↦ iteratedResidue n
        (fun z ↦ (∏ i : Fin n, (P i).eval (X s (z i))) * W s z *
          ∏ i : Fin n, deriv (X s) (z i)) 0)
      (iteratedResidue n
        (fun z ↦ deriv
          (fun s ↦ (∏ i : Fin n, (P i).eval (X s (z i))) * W s z *
            ∏ i : Fin n, deriv (X s) (z i)) t₀) 0)
      t₀)
    (hloc : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (0 : ℂ)) ∧
      ∀ z : Fin n → ℂ, (∀ i, z i ∈ U i) →
        (∀ i, DifferentiableAt ℂ (fun s ↦ X s (z i)) t₀) ∧
        (∀ i, deriv (X t₀) (z i) ≠ 0) ∧
        DifferentiableAt ℂ (fun s ↦ W s z) t₀ ∧
        (∀ i, DifferentiableAt ℂ (fun w ↦ W t₀ (Function.update z i w)) (z i)) ∧
        (∀ i, DifferentiableAt ℂ (fun s ↦ deriv (X s) (z i)) t₀) ∧
        (∀ i, DifferentiableAt ℂ (fun w ↦ deriv (fun s ↦ X s w) t₀) (z i)) ∧
        (∀ i, deriv (fun s ↦ deriv (X s) (z i)) t₀ =
          deriv (fun w ↦ deriv (fun s ↦ X s w) t₀) (z i)))
    (hexact_mero : ∀ i : Fin n, IsIteratedMeromorphicAt n
      (fun z ↦ deriv
        (fun w ↦ (∏ j : Fin n, (P j).eval (X t₀ (Function.update z i w j))) *
          W t₀ (Function.update z i w) *
          (deriv (fun s ↦ X s w) t₀ *
            ∏ j ∈ Finset.univ.erase i, deriv (X t₀) (z j))) (z i)) 0)
    (hexact_zero : ∀ i : Fin n, iteratedResidue n
      (fun z ↦ deriv
        (fun w ↦ (∏ j : Fin n, (P j).eval (X t₀ (Function.update z i w j))) *
          W t₀ (Function.update z i w) *
          (deriv (fun s ↦ X s w) t₀ *
            ∏ j ∈ Finset.univ.erase i, deriv (X t₀) (z j))) (z i)) 0 = 0)
    (hvar_mero : IsIteratedMeromorphicAt n
      (fun z ↦ (∏ i : Fin n, (P i).eval (X t₀ (z i))) * fixedXVarForm X n W t₀ z) 0) :
    deriv (fun s ↦ iteratedResidue n
      (fun z ↦ (∏ i : Fin n, (P i).eval (X s (z i))) * W s z *
        ∏ i : Fin n, deriv (X s) (z i)) 0) t₀ =
    iteratedResidue n
      (fun z ↦ (∏ i : Fin n, (P i).eval (X t₀ (z i))) * fixedXVarForm X n W t₀ z) 0 := by
  refine deriv_iteratedResidue_eq_iteratedResidue_fixedXVar
    (P := fun i x ↦ (P i).eval x) (p := 0) hcomm ?_ hexact_mero hexact_zero hvar_mero
  obtain ⟨U, hU, hU_prop⟩ := hloc
  refine ⟨U, hU, fun z hz ↦ ?_⟩
  obtain ⟨hXt, hXz_ne, hWt, hWz, hdX_t, hdX_z, hmixed⟩ := hU_prop z hz
  exact ⟨fun i ↦ (P i).differentiableAt, hXt, hXz_ne, hWt, hWz, hdX_t, hdX_z, hmixed⟩

end MultivariableVariation

/-! ### 3. Higher-Order Variational Derivative Iteration -/

section HigherOrderIteration

/-- **Higher-order variational derivative iteration (`iteratedDeriv` form).**
If a hierarchy of differential-form coefficients `ω` satisfies residue-derivative commutation into
`δω` and the variational formula $\delta_t^{(k)} \omega_k(t, z) =
\mathrm{Res}_{w = q} V(X(t, w)) \, \omega_{k+1}(t, \mathrm{snoc}(z, w))$ on an open parameter set
`T`, then the `m`-th derivative in `t` of the `n`-fold residue evaluates to the `(n + m)`-fold
iterated residue against $\prod_{j=1}^m V(X(t, z_{n+j}))$. -/
theorem iteratedDeriv_iteratedResidue_eq
    {X : ℂ → ℂ → ℂ} {T : Set ℂ} (hT : IsOpen T)
    (ω δω : (k : ℕ) → ℂ → (Fin k → ℂ) → ℂ)
    (P : {n : ℕ} → Fin n → ℂ → ℂ) (V : ℂ → ℂ)
    {n : ℕ} (p : Fin n → ℂ) (q : ℂ)
    (hstep_deriv : ∀ (r : ℕ) (t : ℂ), t ∈ T →
      deriv (fun s ↦ iteratedResidue (n + r)
        (fun z ↦ (∏ i : Fin n, P i (X s (z (Fin.castAdd r i)))) *
          (∏ j : Fin r, V (X s (z (Fin.natAdd n j)))) * ω (n + r) s z)
        (Fin.append p (fun _ : Fin r ↦ q))) t =
      iteratedResidue (n + r)
        (fun z ↦ (∏ i : Fin n, P i (X t (z (Fin.castAdd r i)))) *
          (∏ j : Fin r, V (X t (z (Fin.natAdd n j)))) * δω (n + r) t z)
        (Fin.append p (fun _ : Fin r ↦ q)))
    (hvar_law : ∀ (r : ℕ) (t : ℂ), t ∈ T →
      ∃ U : Fin (n + r) → Set ℂ,
        (∀ k, U k ∈ 𝓝[≠] (Fin.append p (fun _ : Fin r ↦ q) k)) ∧
        ∀ z : Fin (n + r) → ℂ, (∀ k, z k ∈ U k) →
          δω (n + r) t z =
            TauCeti.Contour.residue (fun w ↦ V (X t w) * ω (n + r + 1) t (Fin.snoc z w)) q) :
    ∀ (m : ℕ) {t : ℂ}, t ∈ T →
      iteratedDeriv m
        (fun s ↦ iteratedResidue n (fun z ↦ (∏ i : Fin n, P i (X s (z i))) * ω n s z) p) t =
      iteratedResidue (n + m)
        (fun z ↦ (∏ i : Fin n, P i (X t (z (Fin.castAdd m i)))) *
          (∏ j : Fin m, V (X t (z (Fin.natAdd n j)))) * ω (n + m) t z)
        (Fin.append p (fun _ : Fin m ↦ q)) := by
  set Φ : ℕ → ℂ → ℂ := fun r s ↦
    iteratedResidue (n + r)
      (fun z ↦ (∏ i : Fin n, P i (X s (z (Fin.castAdd r i)))) *
        (∏ j : Fin r, V (X s (z (Fin.natAdd n j)))) * ω (n + r) s z)
      (Fin.append p (fun _ : Fin r ↦ q))
  have hΦ_deriv : ∀ (r : ℕ) {t : ℂ}, t ∈ T → deriv (Φ r) t = Φ (r + 1) t := by
    intro r t ht
    rw [hstep_deriv r t ht]
    obtain ⟨U, hU, hU_eq⟩ := hvar_law r t ht
    have hcongr1 :
        iteratedResidue (n + r)
          (fun z ↦ (∏ i : Fin n, P i (X t (z (Fin.castAdd r i)))) *
            (∏ j : Fin r, V (X t (z (Fin.natAdd n j)))) * δω (n + r) t z)
          (Fin.append p (fun _ : Fin r ↦ q)) =
        iteratedResidue (n + r)
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ ((∏ i : Fin n, P i (X t (z (Fin.castAdd r i)))) *
              (∏ j : Fin r, V (X t (z (Fin.natAdd n j))))) *
              (V (X t w) * ω (n + r + 1) t (Fin.snoc z w))) q)
          (Fin.append p (fun _ : Fin r ↦ q)) := by
      refine iteratedResidue_congr_nhdsNE ⟨U, hU, fun z hz ↦ ?_⟩
      rw [hU_eq z hz, ← TauCeti.Contour.residue_const_mul]
    rw [hcongr1]
    have hassoc : n + (r + 1) = (n + r) + 1 := (Nat.add_assoc n r 1).symm
    dsimp only [Φ]
    rw [← iteratedResidue_cast hassoc.symm
      (fun z ↦ (∏ i : Fin n, P i (X t (z (Fin.castAdd (r + 1) i)))) *
        (∏ j : Fin (r + 1), V (X t (z (Fin.natAdd n j)))) * ω (n + (r + 1)) t z)
      (Fin.append p (fun _ : Fin (r + 1) ↦ q))]
    rw [iteratedResidue_snoc (n + r)]
    have hp_init : Fin.init (Fin.append p (fun _ : Fin (r + 1) ↦ q) ∘ Fin.cast hassoc.symm) =
        Fin.append p (fun _ : Fin r ↦ q) := by
      ext k; dsimp only [Fin.init, Function.comp_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hidx : Fin.cast hassoc.symm (Fin.castAdd r i).castSucc = Fin.castAdd (r + 1) i := by
          ext; simp
        rw [hidx, Fin.append_left, Fin.append_left]
      · have hidx : Fin.cast hassoc.symm (Fin.natAdd n j).castSucc =
            Fin.natAdd n j.castSucc := by ext; simp
        rw [hidx, Fin.append_right, Fin.append_right]
    have hp_last : (Fin.append p (fun _ : Fin (r + 1) ↦ q) ∘ Fin.cast hassoc.symm)
        (Fin.last (n + r)) = q := by
      have hidx : Fin.cast hassoc.symm (Fin.last (n + r)) = Fin.natAdd n (Fin.last r) := by
        ext; simp [Fin.last]
      rw [Function.comp_apply, hidx, Fin.append_right]
    rw [hp_init, hp_last]
    refine iteratedResidue_congr fun z ↦ ?_
    congr 1; ext w
    have hP_eq : (∏ i : Fin n,
        P i (X t ((Fin.snoc z w ∘ Fin.cast hassoc) (Fin.castAdd (r + 1) i)))) =
        ∏ i : Fin n, P i (X t (z (Fin.castAdd r i))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : Fin.cast hassoc (Fin.castAdd (r + 1) i) = (Fin.castAdd r i).castSucc := by
        ext; simp
      rw [Function.comp_apply, hidx, Fin.snoc_castSucc]
    have hV_eq : (∏ j : Fin (r + 1),
        V (X t ((Fin.snoc z w ∘ Fin.cast hassoc) (Fin.natAdd n j)))) =
        (∏ j : Fin r, V (X t (z (Fin.natAdd n j)))) * V (X t w) := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hidx : Fin.cast hassoc (Fin.natAdd n j.castSucc) = (Fin.natAdd n j).castSucc := by
          ext; simp
        rw [Function.comp_apply, hidx, Fin.snoc_castSucc]
      · have hidx : Fin.cast hassoc (Fin.natAdd n (Fin.last r)) = Fin.last (n + r) := by
          ext; simp [Fin.last]
        rw [Function.comp_apply, hidx, Fin.snoc_last]
    have hω_eq : ω (n + (r + 1)) t (Fin.snoc z w ∘ Fin.cast hassoc) =
        ω (n + r + 1) t (Fin.snoc z w) := by cases hassoc; rfl
    rw [hP_eq, hV_eq, hω_eq]; ring
  have hiter : ∀ (m r : ℕ) {t : ℂ}, t ∈ T → iteratedDeriv m (Φ r) t = Φ (r + m) t := by
    intro m
    induction m with
    | zero => intro r t _; simp
    | succ m ih =>
      intro r t ht
      rw [iteratedDeriv_succ']
      have hev : deriv (Φ r) =ᶠ[𝓝 t] Φ (r + 1) := by
        filter_upwards [hT.mem_nhds ht] with s hs
        exact hΦ_deriv r hs
      rw [hev.iteratedDeriv_eq m, ih (r + 1) ht, show r + 1 + m = r + (m + 1) by omega]
  intro m t ht
  have hΦ0 : (fun s ↦ iteratedResidue n (fun z ↦ (∏ i : Fin n, P i (X s (z i))) * ω n s z) p) =
      Φ 0 := by
    ext s; dsimp only [Φ]
    have hp0 : Fin.append p (fun _ : Fin 0 ↦ q) = p := by
      ext i; exact Fin.append_left p (fun _ : Fin 0 ↦ q) i
    rw [hp0]; exact iteratedResidue_congr fun z ↦ by simp [Fin.castAdd]
  rw [hΦ0, hiter m 0 ht, Nat.zero_add]

/-- **Signed `(-1)^(n+m)` higher-order variational derivative formula** (matching the sign
convention $\delta_t^{(k)} \omega_k = -\mathrm{Res}_{w = 0} V(X(t, w)) \, \omega_{k+1}$). -/
theorem iteratedDeriv_signed_iteratedResidue_eq
    {X : ℂ → ℂ → ℂ} {T : Set ℂ} (hT : IsOpen T)
    (ω δω : (k : ℕ) → ℂ → (Fin k → ℂ) → ℂ)
    {n : ℕ} (k : Fin n → ℕ) (V : ℂ → ℂ)
    (hstep_deriv : ∀ (r : ℕ) (t : ℂ), t ∈ T →
      deriv (fun s ↦ iteratedResidue (n + r)
        (fun z ↦ (∏ i : Fin n, X s (z (Fin.castAdd r i)) ^ k i) *
          (∏ j : Fin r, (-V (X s (z (Fin.natAdd n j))))) * ω (n + r) s z) 0) t =
      iteratedResidue (n + r)
        (fun z ↦ (∏ i : Fin n, X t (z (Fin.castAdd r i)) ^ k i) *
          (∏ j : Fin r, (-V (X t (z (Fin.natAdd n j))))) * δω (n + r) t z) 0)
    (hvar_law : ∀ (r : ℕ) (t : ℂ), t ∈ T →
      ∃ U : Fin (n + r) → Set ℂ, (∀ j, U j ∈ 𝓝[≠] (0 : ℂ)) ∧
        ∀ z : Fin (n + r) → ℂ, (∀ j, z j ∈ U j) →
          δω (n + r) t z =
            -TauCeti.Contour.residue (fun w ↦ V (X t w) * ω (n + r + 1) t (Fin.snoc z w)) 0) :
    ∀ (m : ℕ) {t : ℂ}, t ∈ T →
      iteratedDeriv m
        (fun s ↦ (-1 : ℂ) ^ n * iteratedResidue n
          (fun z ↦ (∏ i : Fin n, X s (z i) ^ k i) * ω n s z) 0) t =
      (-1 : ℂ) ^ (n + m) * iteratedResidue (n + m)
        (fun z ↦ (∏ i : Fin n, X t (z (Fin.castAdd m i)) ^ k i) *
          (∏ j : Fin m, V (X t (z (Fin.natAdd n j)))) * ω (n + m) t z) 0 := by
  intro m t ht
  rw [iteratedDeriv_const_mul_field]
  have hp_zero : ∀ r : ℕ, Fin.append (0 : Fin n → ℂ) (fun _ : Fin r ↦ (0 : ℂ)) = 0 := by
    intro r; ext j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j
  let P_pow : {d : ℕ} → Fin d → ℂ → ℂ := fun {d} i x ↦
    if h : d = n then x ^ k (Fin.cast h i) else 0
  have hP_pow : ∀ i : Fin n, P_pow i = fun x : ℂ ↦ x ^ k i := by
    intro i; ext x; simp [P_pow]
  have hmain := iteratedDeriv_iteratedResidue_eq hT ω δω P_pow (fun x ↦ -V x)
    (0 : Fin n → ℂ) (0 : ℂ)
    (fun r s hs ↦ by simpa only [hp_zero r, hP_pow] using hstep_deriv r s hs)
    (fun r s hs ↦ by
      obtain ⟨U, hU, hU_eq⟩ := hvar_law r s hs
      refine ⟨U, fun j ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hp_zero r]; exact hU j
      · rw [hU_eq z hz]
        have hfn : (fun w ↦ -V (X s w) * ω (n + r + 1) s (Fin.snoc z w)) =
            fun w ↦ (-1 : ℂ) * (V (X s w) * ω (n + r + 1) s (Fin.snoc z w)) := by ext w; ring
        rw [hfn, TauCeti.Contour.residue_const_mul, neg_one_mul])
    m ht
  simp only [hP_pow, hp_zero m] at hmain
  rw [hmain]
  have hsign :
      iteratedResidue (n + m)
        (fun z ↦ (∏ i : Fin n, X t (z (Fin.castAdd m i)) ^ k i) *
          (∏ j : Fin m, -V (X t (z (Fin.natAdd n j)))) * ω (n + m) t z) 0 =
      (-1 : ℂ) ^ m * iteratedResidue (n + m)
        (fun z ↦ (∏ i : Fin n, X t (z (Fin.castAdd m i)) ^ k i) *
          (∏ j : Fin m, V (X t (z (Fin.natAdd n j)))) * ω (n + m) t z) 0 := by
    rw [← iteratedResidue_const_mul]
    refine iteratedResidue_congr fun z ↦ ?_
    have h1 : (fun j : Fin m ↦ -V (X t (z (Fin.natAdd n j)))) =
        fun j : Fin m ↦ (-1 : ℂ) * V (X t (z (Fin.natAdd n j))) := by ext j; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsign, ← mul_assoc, ← pow_add]

end HigherOrderIteration

end PaperLib.Complex.SpectralCurve
