/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.Basic
public import PaperLib.Combinatorics.Additive.PolynomialRank.CubeSelfCorrection
public import PaperLib.Combinatorics.Additive.PolynomialRank.FactorRegularize

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import PaperLib.Combinatorics.Additive.PolynomialRank.DiscreteDiff

/-!
# Equidistribution of Polynomial Cubes for Regular Factors

This module proves Fourier-analytic equidistribution of polynomial `K`-cubes `cubeR R x h`
attached to an `IsRegularFactor` over `ZMod p`. Using Möbius duality on cube characters,
parameterized Weyl differencing along coordinate shifts of `(x, h)`, and Fourier inversion on
the space of degree-bounded cubes `DegCubeCoeff`, we establish pointwise near-uniformity of
`cubeR R x h` and deduce:

1. near-uniform point fibers for `x ↦ (eval x (R j))_j`, and
2. transfer of derivative approximation error on `(ZMod p)^n` to `DegCubeCoeff`.

## Main declarations

* `PaperLib.Combinatorics.PolynomialRank.cubeRegTol`: regularity tolerance schedule for `K`-cubes
  over `M` polynomials of degree `≤ d_max`.
* `PaperLib.Combinatorics.PolynomialRank.cubeR`: polynomial cube map
  `(x, h) ↦ (eval (x + ∑ i ∈ I, h i) (R j))_{I, j}`.
* `PaperLib.Combinatorics.PolynomialRank.cTilde`: upper-set Möbius dual of a cube character.
* `PaperLib.Combinatorics.PolynomialRank.cube_equidist_of_regular`: near-uniform point fibers
  and cube-error transfer for a regular factor.

## References

* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contributions to Discrete Mathematics 4(2) (2009), 1–36, §2.
* T. Kaufman and S. Lovett, *Worst case to average case reductions for polynomials*, Proc. 49th
  Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008), 166–175.
-/

public section

open MvPolynomial Finset

namespace PaperLib.Combinatorics.PolynomialRank

section CubeEquidistribution

private lemma norm_stdAddChar_one {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(ZMod.stdAddChar (N := p) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Regularity tolerance schedule for `K`-cubes over `M` polynomials of degree `≤ d_max`. -/
noncomputable def cubeRegTol (p K d_max M : ℕ) : ℝ :=
  (1 / (2 * (p : ℝ) ^ (M * 2 ^ K))) ^ (2 ^ d_max)

/-- Positivity of `cubeRegTol`. -/
@[simp]
theorem cubeRegTol_pos {p : ℕ} [Fact p.Prime] (K d_max M : ℕ) :
    0 < cubeRegTol p K d_max M := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold cubeRegTol
  positivity

/-- Antitonicity of `cubeRegTol` in the factor size `M`. -/
theorem cubeRegTol_antitone {p : ℕ} [Fact p.Prime] (K d_max : ℕ) :
    Antitone (cubeRegTol p K d_max) := by
  intro M₁ M₂ hle
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := by positivity
  unfold cubeRegTol
  refine pow_le_pow_left₀ (by positivity) ?_ (2 ^ d_max)
  rw [one_div_le_one_div (by positivity) (by positivity)]
  have hpow : (p : ℝ) ^ (M₁ * 2 ^ K) ≤ (p : ℝ) ^ (M₂ * 2 ^ K) :=
    pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ hle)
  linarith

/-- Polynomial cube map `(x, h) ↦ (eval (x + ∑ i ∈ I, h i) (R j))_{I, j}`. -/
def cubeR {p n M K : ℕ} (R : Fin M → MvPolynomial (Fin n) (ZMod p))
    (x : Fin n → ZMod p) (h : Fin K → Fin n → ZMod p) :
    Finset (Fin K) → Fin M → ZMod p :=
  fun I j ↦ eval (x + ∑ i ∈ I, h i) (R j)

private lemma isDegCube_cubeR {p n M K : ℕ} (R : Fin M → MvPolynomial (Fin n) (ZMod p))
    (x : Fin n → ZMod p) (h : Fin K → Fin n → ZMod p) :
    IsDegCube (fun j ↦ (R j).totalDegree) (cubeR R x h) := by
  intro j J hJ
  rw [mobiusCube_apply]
  simpa [cubeR] using subCubeDiff_eq_zero_of_totalDegree_lt h x hJ

/-- Upper-set Möbius dual `cTilde c J j = ∑_{I ⊇ J} c I j` of a cube character `c`. -/
def cTilde {p M K : ℕ} (c : Finset (Fin K) → Fin M → ZMod p)
    (J : Finset (Fin K)) (j : Fin M) : ZMod p :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin K) ↦ J ⊆ I), c I j

private lemma sum_mul_eq_sum_cTilde_mobius {p M K : ℕ}
    (c y : Finset (Fin K) → Fin M → ZMod p) :
    ∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j =
      ∑ J : Finset (Fin K), ∑ j : Fin M, cTilde c J j * mobiusCube y J j := by
  have h1 :
      ∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j =
        ∑ j : Fin M, ∑ I : Finset (Fin K),
          ∑ J ∈ I.powerset, c I j * mobiusCube y J j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← evalMobiusCube_mobiusCube y I j, evalMobiusCube_apply, Finset.mul_sum]
  rw [h1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 :
      (∑ I : Finset (Fin K), ∑ J ∈ I.powerset, c I j * mobiusCube y J j) =
      ∑ I : Finset (Fin K), ∑ J : Finset (Fin K),
        if J ⊆ I then c I j * mobiusCube y J j else 0 :=
    Finset.sum_congr rfl fun I _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext J; simp
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [cTilde, Finset.sum_mul, Finset.sum_filter]

private lemma cTilde_injective {p M K : ℕ} :
    Function.Injective (cTilde (p := p) (M := M) (K := K)) := by
  intro c₁ c₂ h
  have hdiff : ∀ J j, cTilde (fun I j ↦ c₁ I j - c₂ I j) J j = 0 := fun J j ↦ by
    have hJ := congrFun (congrFun h J) j
    simp only [cTilde, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hJ
  let δ : Finset (Fin K) → Fin M → ZMod p := fun I j ↦ c₁ I j - c₂ I j
  have hzero : ∀ r : ℕ, ∀ I : Finset (Fin K), K - #I ≤ r → ∀ j, δ I j = 0 := by
    intro r
    induction r with
    | zero =>
      intro I hI j
      have hcard : #I = K := by
        have hle : #I ≤ K := (Finset.card_le_univ I).trans_eq (Fintype.card_fin K)
        omega
      have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
      have hfilt : Finset.univ.filter (fun A : Finset (Fin K) ↦ I ⊆ A) = {I} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hIuniv]
        exact ⟨fun hsub ↦ Finset.univ_subset_iff.mp hsub, fun heq ↦ heq ▸ le_rfl⟩
      have h0 := hdiff I j
      simpa [cTilde, δ, hfilt] using h0
    | succ r ih =>
      intro I hI j
      have h0 := hdiff I j
      have hsplit :
          cTilde δ I j = δ I j +
            ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin K) ↦ I ⊆ A).erase I, δ A j := by
        rw [cTilde]
        exact (Finset.add_sum_erase _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ I, le_rfl⟩)).symm
      have hrest :
          ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin K) ↦ I ⊆ A).erase I, δ A j = 0 := by
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        rw [Finset.mem_erase, Finset.mem_filter] at hA
        have hlt : #I < #A := Finset.card_lt_card (lt_of_le_of_ne hA.2.2 hA.1.symm)
        exact ih A (by omega) j
      rw [hsplit, hrest, add_zero] at h0
      exact h0
  funext I j
  exact sub_eq_zero.mp (hzero K I (Nat.sub_le K #I) j)

private lemma card_annihilator_mul_card_degCubeCoeff {p M K : ℕ} [NeZero p] (d : Fin M → ℕ) :
    #{c : Finset (Fin K) → Fin M → ZMod p | ∀ j J, #J ≤ d j → cTilde c J j = 0} *
      Fintype.card (DegCubeCoeff p M K d) = p ^ (M * 2 ^ K) := by
  classical
  let eT : (Finset (Fin K) → Fin M → ZMod p) ≃ (Finset (Fin K) → Fin M → ZMod p) :=
    Equiv.ofBijective cTilde ((Finite.injective_iff_bijective).mp cTilde_injective)
  have hcard1 :
      #{c : Finset (Fin K) → Fin M → ZMod p | ∀ j J, #J ≤ d j → cTilde c J j = 0} =
      #{g : Finset (Fin K) → Fin M → ZMod p | ∀ j J, #J ≤ d j → g J j = 0} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ ⟨eT c, hc⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨eT.symm g, fun j J hJ ↦ by
          have h1 : cTilde (eT.symm g) = g := eT.apply_symm_apply g
          rw [h1]
          exact hg j J hJ⟩
        left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eT.symm_apply_apply c)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (eT.apply_symm_apply g) }
  rw [hcard1]
  let eSplit :
      (Finset (Fin K) → Fin M → ZMod p) ≃
        {g : Finset (Fin K) → Fin M → ZMod p // ∀ j J, #J ≤ d j → g J j = 0} ×
          DegCubeCoeff p M K d :=
    { toFun := fun g ↦
        (⟨fun J j ↦ if #J ≤ d j then 0 else g J j, fun j J hle ↦ by simp [hle]⟩,
         fun j J ↦ g J.1 j)
      invFun := fun ⟨⟨g, _⟩, c⟩ J j ↦ if h : #J ≤ d j then c j ⟨J, h⟩ else g J j
      left_inv := fun g ↦ funext fun J ↦ funext fun j ↦ by by_cases h : #J ≤ d j <;> simp [h]
      right_inv := fun ⟨⟨g, hg⟩, c⟩ ↦ Prod.ext
        (Subtype.ext <| funext fun J ↦ funext fun j ↦ by
          by_cases h : #J ≤ d j
          · simp [h, hg j J h]
          · simp [h])
        (funext fun j ↦ funext fun J ↦ by simp [J.2]) }
  have htot := Fintype.card_congr eSplit
  rw [Fintype.card_prod, Fintype.card_subtype] at htot
  rw [← htot, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_finset, Fintype.card_fin, ← pow_mul]

/-- One-coordinate shift of `(x, h)` along `none` (shifting `x`) or `some i` (shifting `h i`). -/
private def shiftXH {p n K : ℕ} (dir : Option (Fin K)) (z : Fin n → ZMod p)
    (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) :
    (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) :=
  match dir with
  | none => (xh.1 + z, xh.2)
  | some i => (xh.1, Function.update xh.2 i (xh.2 i + z))

/-- Iterated discrete difference of a function of `(x, h)` along a list of directions. -/
private def iterDiffXH {p n K : ℕ} : ∀ {k : ℕ}, (Fin k → Option (Fin K)) →
    (((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p) →
    (Fin k → Fin n → ZMod p) →
    ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p
  | 0, _, f, _, xh => f xh
  | _ + 1, dirs, f, w, xh =>
    iterDiffXH (Fin.tail dirs)
      (fun q ↦ f (shiftXH (dirs 0) (w 0) q) - f q) (Fin.tail w) xh

private lemma iterDiffXH_zero {p n K : ℕ} :
    ∀ {k : ℕ} (dirs : Fin k → Option (Fin K)) (w : Fin k → Fin n → ZMod p)
      (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)),
      iterDiffXH dirs (fun _ ↦ (0 : ZMod p)) w xh = 0
  | 0, _, _, _ => rfl
  | _ + 1, dirs, w, xh => by
    simp only [iterDiffXH, sub_self]
    exact iterDiffXH_zero (Fin.tail dirs) (Fin.tail w) xh

private lemma iterDiffXH_sum {p n K : ℕ} {ι : Type*} (s : Finset ι) :
    ∀ {k : ℕ} (dirs : Fin k → Option (Fin K))
      (f : ι → ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p)
      (w : Fin k → Fin n → ZMod p)
      (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)),
      iterDiffXH dirs (fun q ↦ ∑ a ∈ s, f a q) w xh =
        ∑ a ∈ s, iterDiffXH dirs (f a) w xh
  | 0, _, _, _, _ => rfl
  | _ + 1, dirs, f, w, xh => by
    simp only [iterDiffXH, ← Finset.sum_sub_distrib]
    exact iterDiffXH_sum s (Fin.tail dirs)
      (fun a q ↦ f a (shiftXH (dirs 0) (w 0) q) - f a q) (Fin.tail w) xh

private lemma iterDiffXH_const_mul {p n K : ℕ} (c : ZMod p) :
    ∀ {k : ℕ} (dirs : Fin k → Option (Fin K))
      (f : ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p)
      (w : Fin k → Fin n → ZMod p)
      (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)),
      iterDiffXH dirs (fun q ↦ c * f q) w xh = c * iterDiffXH dirs f w xh
  | 0, _, _, _, _ => rfl
  | _ + 1, dirs, f, w, xh => by
    simp only [iterDiffXH, ← mul_sub]
    exact iterDiffXH_const_mul c (Fin.tail dirs)
      (fun q ↦ f (shiftXH (dirs 0) (w 0) q) - f q) (Fin.tail w) xh

private lemma eval_iterDiscreteDiff_discreteDiff {n k : ℕ} {R : Type*} [CommRing R]
    (u : Fin n → R) (w : Fin k → Fin n → R) (x : Fin n → R) (P : MvPolynomial (Fin n) R) :
    eval x (iterDiscreteDiff w (discreteDiff u P)) =
      eval x (discreteDiff u (iterDiscreteDiff w P)) := by
  rw [eval_discreteDiff, eval_iterDiscreteDiff, eval_iterDiscreteDiff, eval_iterDiscreteDiff]
  simp only [eval_discreteDiff, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 2
  abel_nf

private lemma iterDiffXH_eval_cube {p n K : ℕ} (I : Finset (Fin K)) :
    ∀ {k : ℕ} (dirs : Fin k → Option (Fin K)) (P : MvPolynomial (Fin n) (ZMod p))
      (w : Fin k → Fin n → ZMod p)
      (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)),
      iterDiffXH dirs (fun q ↦ eval (q.1 + ∑ i ∈ I, q.2 i) P) w xh =
        if ∀ t : Fin k, ∀ i, dirs t = some i → i ∈ I then
          eval (xh.1 + ∑ i ∈ I, xh.2 i) (iterDiscreteDiff w P)
        else 0
  | 0, dirs, P, w, xh => by
    simp [iterDiffXH, iterDiscreteDiff]
  | k + 1, dirs, P, w, xh => by
    simp only [iterDiffXH, iterDiscreteDiff]
    cases h0 : dirs 0 with
    | none =>
      have hstep : (fun q : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
          eval ((shiftXH none (w 0) q).1 + ∑ i ∈ I, (shiftXH none (w 0) q).2 i) P -
            eval (q.1 + ∑ i ∈ I, q.2 i) P) =
          (fun q ↦ eval (q.1 + ∑ i ∈ I, q.2 i) (discreteDiff (w 0) P)) := by
        funext ⟨x, h⟩
        simp only [shiftXH, eval_discreteDiff, add_right_comm]
      rw [hstep, iterDiffXH_eval_cube I (Fin.tail dirs) (discreteDiff (w 0) P) (Fin.tail w) xh]
      have hiff : (∀ t : Fin k, ∀ i, Fin.tail dirs t = some i → i ∈ I) ↔
          (∀ t : Fin (k + 1), ∀ i, dirs t = some i → i ∈ I) := by
        constructor
        · intro ht t i hti
          refine Fin.cases ?_ (fun t' h ↦ ht t' i h) t hti
          simp [h0]
        · intro ht t i hti
          exact ht t.succ i hti
      simp only [hiff, eval_iterDiscreteDiff_discreteDiff]
    | some i₀ =>
      by_cases hi₀ : i₀ ∈ I
      · have hstep : (fun q : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
            eval ((shiftXH (some i₀) (w 0) q).1 + ∑ i ∈ I, (shiftXH (some i₀) (w 0) q).2 i) P -
              eval (q.1 + ∑ i ∈ I, q.2 i) P) =
            (fun q ↦ eval (q.1 + ∑ i ∈ I, q.2 i) (discreteDiff (w 0) P)) := by
          funext ⟨x, h⟩
          have hsum_upd :
              ∑ i ∈ I, Function.update h i₀ (h i₀ + w 0) i = (∑ i ∈ I, h i) + w 0 := by
            rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hi₀,
              Function.update_self]
            have hrest :
                ∑ i ∈ I.erase i₀, Function.update h i₀ (h i₀ + w 0) i =
                  ∑ i ∈ I.erase i₀, h i :=
              Finset.sum_congr rfl fun i hi ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [hrest]
            abel
          simp only [shiftXH, hsum_upd, eval_discreteDiff, add_assoc]
        rw [hstep, iterDiffXH_eval_cube I (Fin.tail dirs) (discreteDiff (w 0) P) (Fin.tail w) xh]
        have hiff : (∀ t : Fin k, ∀ i, Fin.tail dirs t = some i → i ∈ I) ↔
            (∀ t : Fin (k + 1), ∀ i, dirs t = some i → i ∈ I) := by
          constructor
          · intro ht t i hti
            refine Fin.cases ?_ (fun t' h ↦ ht t' i h) t hti
            intro heq
            rw [h0, Option.some.injEq] at heq
            exact heq ▸ hi₀
          · intro ht t i hti
            exact ht t.succ i hti
        simp only [hiff, eval_iterDiscreteDiff_discreteDiff]
      · have hstep : (fun q : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
            eval ((shiftXH (some i₀) (w 0) q).1 + ∑ i ∈ I, (shiftXH (some i₀) (w 0) q).2 i) P -
              eval (q.1 + ∑ i ∈ I, q.2 i) P) = (fun _ ↦ 0) := by
          funext ⟨x, h⟩
          have hsum_upd :
              ∑ i ∈ I, Function.update h i₀ (h i₀ + w 0) i = ∑ i ∈ I, h i :=
            Finset.sum_congr rfl fun i hi ↦
              Function.update_of_ne (fun heq ↦ by subst heq; exact hi₀ hi) _ _
          simp only [shiftXH, hsum_upd, sub_self]
        rw [hstep, iterDiffXH_zero]
        have hnot : ¬ (∀ t : Fin (k + 1), ∀ i, dirs t = some i → i ∈ I) :=
          fun hall ↦ hi₀ (hall 0 i₀ h0)
        simp [hnot]

private lemma norm_avg_sq_le_diff {p n : ℕ} [Fact p.Prime] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : (Fin n → ZMod p) → Ω → ZMod p) :
    ‖(((p : ℝ) ^ n * Fintype.card Ω : ℝ) : ℂ)⁻¹ *
        ∑ u : Fin n → ZMod p, ∑ ω : Ω, (ZMod.stdAddChar (N := p) (g u ω) : ℂ)‖ ^ 2 ≤
      ‖((((p : ℝ) ^ n) ^ 2 * Fintype.card Ω : ℝ) : ℂ)⁻¹ *
        ∑ z : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ ω : Ω,
          (ZMod.stdAddChar (N := p) (g (u + z) ω - g u ω) : ℂ)‖ := by
  let e : ZMod p → ℂ := fun a ↦ (ZMod.stdAddChar (N := p) a : ℂ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let S (ω : Ω) : ℂ := ∑ u : Fin n → ZMod p, e (g u ω)
  have hswap : ∑ u : Fin n → ZMod p, ∑ ω : Ω, e (g u ω) = ∑ ω : Ω, S ω := Finset.sum_comm
  have hcs : (∑ ω : Ω, ‖S ω‖) ^ 2 ≤ (Fintype.card Ω : ℝ) * ∑ ω : Ω, ‖S ω‖ ^ 2 := by
    simpa [Finset.card_univ] using _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun ω : Ω ↦ ‖S ω‖)
  have htri : ‖∑ ω : Ω, S ω‖ ^ 2 ≤ (Fintype.card Ω : ℝ) * ∑ ω : Ω, ‖S ω‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
  have hSsq (ω : Ω) :
      ((‖S ω‖ ^ 2 : ℝ) : ℂ) = ∑ z : Fin n → ZMod p, ∑ u : Fin n → ZMod p,
        e (g (u + z) ω - g u ω) := by
    rw [show ((‖S ω‖ ^ 2 : ℝ) : ℂ) = S ω * starRingEnd ℂ (S ω) by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    simp only [S, map_sum, Finset.mul_sum, Finset.sum_mul]
    have hinner (u : Fin n → ZMod p) :
        ∑ u' : Fin n → ZMod p, e (g u' ω) * starRingEnd ℂ (e (g u ω)) =
          ∑ z : Fin n → ZMod p, e (g (u + z) ω - g u ω) := by
      refine (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun z ↦ ?_).symm
      have hconj : starRingEnd ℂ (e (g u ω)) = e (-g u ω) := by
        simp only [e, ZMod.stdAddChar_apply]
        rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
      rw [hconj, Equiv.coe_addLeft]
      simp only [e, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    simp_rw [hinner]
    exact Finset.sum_comm
  have hsum_eq :
      ((∑ ω : Ω, ‖S ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ z : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ ω : Ω, e (g (u + z) ω - g u ω) := by
    rw [Complex.ofReal_sum]
    simp_rw [hSsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
  have hnorm_rhs :
      ‖((((p : ℝ) ^ n) ^ 2 * Fintype.card Ω : ℝ) : ℂ)⁻¹ *
          ∑ z : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ ω : Ω, e (g (u + z) ω - g u ω)‖ =
        (((p : ℝ) ^ n) ^ 2 * Fintype.card Ω)⁻¹ * ∑ ω : Ω, ‖S ω‖ ^ 2 := by
    rw [← hsum_eq, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hswap, hnorm_rhs, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left htri
    (sq_nonneg ((p : ℝ) ^ n * Fintype.card Ω)⁻¹)
  have heq1 : (((p : ℝ) ^ n * Fintype.card Ω)⁻¹) ^ 2 *
      ((Fintype.card Ω : ℝ) * ∑ ω : Ω, ‖S ω‖ ^ 2) =
      (((p : ℝ) ^ n) ^ 2 * Fintype.card Ω)⁻¹ * ∑ ω : Ω, ‖S ω‖ ^ 2 := by
    field_simp [hpn_pos.ne', hΩ_pos.ne']
  linarith [heq1, hmul]

private lemma norm_avg_sq_le_shiftXH_param {p n K : ℕ} [Fact p.Prime]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (dir : Option (Fin K))
    (f : Ω → ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p) :
    ‖(((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
        ∑ ω : Ω, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (f ω xh) : ℂ)‖ ^ 2 ≤
      ‖(((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 2) : ℝ) : ℂ)⁻¹ *
        ∑ z : Fin n → ZMod p, ∑ ω : Ω,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (f ω (shiftXH dir z xh) - f ω xh) : ℂ)‖ := by
  cases dir with
  | none =>
    let Ω' := Ω × (Fin K → Fin n → ZMod p)
    have h := norm_avg_sq_le_diff (p := p) (n := n) (Ω := Ω')
      (fun x ω' ↦ f ω'.1 (x, ω'.2))
    have hcardΩ' : (Fintype.card Ω' : ℝ) = (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ K := by
      simp [Ω', ZMod.card]
    have hpow1 : (p : ℝ) ^ n * ((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ K) =
        (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 1) := by ring
    have hpow2 : ((p : ℝ) ^ n) ^ 2 * ((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ K) =
        (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 2) := by ring
    rw [hcardΩ', hpow1, hpow2] at h
    have hlhs :
        ∑ ω : Ω, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (f ω xh) : ℂ) =
        ∑ u : Fin n → ZMod p, ∑ ω' : Ω',
          (ZMod.stdAddChar (N := p) (f ω'.1 (u, ω'.2)) : ℂ) := by
      dsimp only [Ω']
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hrhs :
        ∑ z : Fin n → ZMod p, ∑ ω : Ω,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (f ω (shiftXH none z xh) - f ω xh) : ℂ) =
        ∑ z : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ ω' : Ω',
          (ZMod.stdAddChar (N := p) (f ω'.1 (u + z, ω'.2) - f ω'.1 (u, ω'.2)) : ℂ) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [Ω']
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rfl
    rw [hlhs, hrhs]
    exact h
  | some i₀ =>
    let Ω' := Ω × (Fin n → ZMod p) × ({i : Fin K // i ≠ i₀} → Fin n → ZMod p)
    let eqv : (Ω × ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p))) ≃
        (Fin n → ZMod p) × Ω' :=
      { toFun := fun ⟨ω, ⟨x, h⟩⟩ ↦ (h i₀, (ω, x, fun i ↦ h i.1))
        invFun := fun ⟨u, ⟨ω, x, h'⟩⟩ ↦
          (ω, (x, fun i ↦ if hi : i = i₀ then u else h' ⟨i, hi⟩))
        left_inv := fun ⟨ω, ⟨x, h⟩⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]))
        right_inv := fun ⟨u, ⟨ω, x, h'⟩⟩ ↦ Prod.ext (by simp)
          (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ by simp [i.2]))) }
    have h := norm_avg_sq_le_diff (p := p) (n := n) (Ω := Ω')
      (fun u ω' ↦ f (eqv.symm (u, ω')).1 (eqv.symm (u, ω')).2)
    have hK1 : 1 ≤ K := Nat.pos_of_ne_zero fun hK0 ↦ Fin.elim0 (hK0 ▸ i₀)
    have hcardΩ' : (Fintype.card Ω' : ℝ) = (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ K := by
      have hsub : Fintype.card {i : Fin K // i ≠ i₀} = K - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp only [Ω', Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, hsub]
      push_cast
      rw [← pow_succ', Nat.sub_add_cancel hK1]
    have hpow1 : (p : ℝ) ^ n * ((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ K) =
        (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 1) := by ring
    have hpow2 : ((p : ℝ) ^ n) ^ 2 * ((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ K) =
        (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 2) := by ring
    rw [hcardΩ', hpow1, hpow2] at h
    have hlhs :
        ∑ ω : Ω, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (f ω xh) : ℂ) =
        ∑ u : Fin n → ZMod p, ∑ ω' : Ω',
          (ZMod.stdAddChar (N := p) (f (eqv.symm (u, ω')).1 (eqv.symm (u, ω')).2) : ℂ) := by
      let gL : Ω × ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ℂ :=
        fun q ↦ (ZMod.stdAddChar (N := p) (f q.1 q.2) : ℂ)
      let gR : (Fin n → ZMod p) × Ω' → ℂ :=
        fun q ↦ (ZMod.stdAddChar (N := p) (f (eqv.symm q).1 (eqv.symm q).2) : ℂ)
      have h1 : ∑ ω : Ω, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p), gL (ω, xh) =
          ∑ q, gL q := (Fintype.sum_prod_type gL).symm
      have h2 : ∑ q, gL q = ∑ q, gR q :=
        Fintype.sum_equiv eqv gL gR fun ⟨ω, xh⟩ ↦ by simp [gL, gR]
      have h3 : ∑ q, gR q = ∑ u : Fin n → ZMod p, ∑ ω' : Ω', gR (u, ω') :=
        Fintype.sum_prod_type gR
      exact h1.trans (h2.trans h3)
    have hrhs :
        ∑ z : Fin n → ZMod p, ∑ ω : Ω,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (f ω (shiftXH (some i₀) z xh) - f ω xh) : ℂ) =
        ∑ z : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ ω' : Ω',
          (ZMod.stdAddChar (N := p)
            (f (eqv.symm (u + z, ω')).1 (eqv.symm (u + z, ω')).2 -
              f (eqv.symm (u, ω')).1 (eqv.symm (u, ω')).2) : ℂ) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      let gL : Ω × ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ℂ :=
        fun q ↦ (ZMod.stdAddChar (N := p) (f q.1 (shiftXH (some i₀) z q.2) - f q.1 q.2) : ℂ)
      let gR : (Fin n → ZMod p) × Ω' → ℂ :=
        fun q ↦ (ZMod.stdAddChar (N := p)
          (f (eqv.symm (q.1 + z, q.2)).1 (eqv.symm (q.1 + z, q.2)).2 -
            f (eqv.symm q).1 (eqv.symm q).2) : ℂ)
      have h1 : ∑ ω : Ω, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p), gL (ω, xh) =
          ∑ q, gL q := (Fintype.sum_prod_type gL).symm
      have h2 : ∑ q, gL q = ∑ q, gR q := by
        refine Fintype.sum_equiv eqv gL gR fun ⟨ω, ⟨x, h⟩⟩ ↦ ?_
        dsimp only [gL, gR]
        congr 2
        · have h2' : (eqv.symm (h i₀ + z, (ω, x, fun i ↦ h i.1))).2 =
              shiftXH (some i₀) z (x, h) := by
            refine Prod.ext rfl (funext fun i ↦ ?_)
            by_cases hi : i = i₀
            · subst hi; simp [eqv, shiftXH]
            · simp [eqv, shiftXH, hi]
          have h1' : (eqv.symm (h i₀ + z, (ω, x, fun i ↦ h i.1))).1 = ω := rfl
          simp only [eqv, Equiv.coe_fn_mk]
          rw [h1', h2']
        · simp
      have h3 : ∑ q, gR q = ∑ u : Fin n → ZMod p, ∑ ω' : Ω', gR (u, ω') :=
        Fintype.sum_prod_type gR
      exact h1.trans (h2.trans h3)
    rw [hlhs, hrhs]
    exact h

private lemma norm_avg_pow_le_iterDiffXH_param {p n K : ℕ} [Fact p.Prime] :
    ∀ {k : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω] (dirs : Fin k → Option (Fin K))
      (f : Ω → ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p),
      ‖(((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
          ∑ ω : Ω, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (f ω xh) : ℂ)‖ ^ (2 ^ k) ≤
        ‖(((Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (k + K + 1) : ℝ) : ℂ)⁻¹ *
          ∑ w : Fin k → Fin n → ZMod p, ∑ ω : Ω,
            ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
              (ZMod.stdAddChar (N := p) (iterDiffXH dirs (f ω) w xh) : ℂ)‖ := by
  intro k
  induction k with
  | zero =>
    intro Ω _ _ dirs f
    simp [iterDiffXH]
  | succ k ih =>
    intro Ω _ _ dirs f
    have hstep := norm_avg_sq_le_shiftXH_param (dirs 0) f
    have hpow_rw : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow_rw, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ k)).trans ?_
    let Ω1 := (Fin n → ZMod p) × Ω
    let f1 : Ω1 → ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p :=
      fun ⟨z, ω⟩ xh ↦ f ω (shiftXH (dirs 0) z xh) - f ω xh
    have hcard1 : (Fintype.card Ω1 : ℝ) * ((p : ℝ) ^ n) ^ (K + 1) =
        (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (K + 2) := by
      simp only [Ω1, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast; ring
    have hsum1 :
        ∑ z : Fin n → ZMod p, ∑ ω : Ω,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (f ω (shiftXH (dirs 0) z xh) - f ω xh) : ℂ) =
        ∑ q : Ω1, ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (f1 q xh) : ℂ) := by
      dsimp only [Ω1]
      exact (Fintype.sum_prod_type fun q : (Fin n → ZMod p) × Ω ↦
        ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (f1 q xh) : ℂ)).symm
    rw [← hcard1, hsum1]
    refine (ih (Ω := Ω1) (Fin.tail dirs) f1).trans_eq ?_
    have hcard2 : (Fintype.card Ω1 : ℝ) * ((p : ℝ) ^ n) ^ (k + K + 1) =
        (Fintype.card Ω : ℝ) * ((p : ℝ) ^ n) ^ (k + 1 + K + 1) := by
      simp only [Ω1, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast; ring
    have hsum_eq :
        ∑ w' : Fin k → Fin n → ZMod p, ∑ q : Ω1,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (iterDiffXH (Fin.tail dirs) (f1 q) w' xh) : ℂ) =
        ∑ w : Fin (k + 1) → Fin n → ZMod p, ∑ ω : Ω,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (iterDiffXH dirs (f ω) w xh) : ℂ) := by
      let eW : ((Fin k → Fin n → ZMod p) × (Fin n → ZMod p)) ≃
          (Fin (k + 1) → Fin n → ZMod p) :=
        (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin n → ZMod p))
      have hlhs_swap :
          ∑ w' : Fin k → Fin n → ZMod p, ∑ q : Ω1,
            ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
              (ZMod.stdAddChar (N := p) (iterDiffXH (Fin.tail dirs) (f1 q) w' xh) : ℂ) =
          ∑ p' : (Fin k → Fin n → ZMod p) × (Fin n → ZMod p), ∑ ω : Ω,
            ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
              (ZMod.stdAddChar (N := p)
                (iterDiffXH (Fin.tail dirs) (f1 (p'.2, ω)) p'.1 xh) : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        dsimp only [Ω1]
        exact Fintype.sum_prod_type _
      rw [hlhs_swap]
      refine Fintype.sum_equiv eW _ _ fun ⟨w', z⟩ ↦ ?_
      refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun xh _ ↦ ?_
      have hcons0 : eW (w', z) 0 = z := by simp [eW]
      have hconstail : Fin.tail (eW (w', z)) = w' := by
        funext i; simp [eW, Fin.tail]
      simp only [iterDiffXH, hcons0, hconstail, f1]
    rw [hcard2, hsum_eq]

private lemma norm_avg_pow_le_iterDiffXH {p n K : ℕ} [Fact p.Prime]
    {k : ℕ} (dirs : Fin k → Option (Fin K))
    (f : ((Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) → ZMod p) :
    ‖((((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
        ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (f xh) : ℂ)‖ ^ (2 ^ k) ≤
      ‖((((p : ℝ) ^ n) ^ (k + K + 1) : ℝ) : ℂ)⁻¹ *
        ∑ w : Fin k → Fin n → ZMod p,
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            (ZMod.stdAddChar (N := p) (iterDiffXH dirs f w xh) : ℂ)‖ := by
  have h := norm_avg_pow_le_iterDiffXH_param (Ω := Unit) dirs (fun _ ↦ f)
  simpa using h

/-- Character bias bound for non-annihilating cube characters of a regular factor. -/
private lemma norm_cubeCharAvg_lt_of_not_ann {p n M K d_max : ℕ} [Fact p.Prime]
    {R : Fin M → MvPolynomial (Fin n) (ZMod p)}
    (hreg : IsRegularFactor (cubeRegTol p K d_max) R)
    (hRdeg : ∀ j, (R j).totalDegree ≤ d_max)
    (c : Finset (Fin K) → Fin M → ZMod p)
    (hnot : ¬ ∀ j J, #J ≤ (R j).totalDegree → cTilde c J j = 0) :
    ‖((((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
      ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
        (ZMod.stdAddChar (N := p)
          (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * cubeR R xh.1 xh.2 I j) : ℂ)‖ <
      1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) := by
  classical
  let e_char : ZMod p → ℂ := fun a ↦ (ZMod.stdAddChar (N := p) a : ℂ)
  let d_R : Fin M → ℕ := fun j ↦ (R j).totalDegree
  let S_deg : Finset ℕ :=
    (Finset.univ.image d_R).filter fun e ↦
      ∃ j : Fin M, ∃ J : Finset (Fin K), d_R j = e ∧ #J ≤ e ∧ cTilde c J j ≠ 0
  have hS_ne : S_deg.Nonempty := by
    push Not at hnot
    obtain ⟨j₀, J₀, hJ₀, hc₀⟩ := hnot
    exact ⟨d_R j₀, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem d_R (Finset.mem_univ j₀), ⟨j₀, J₀, rfl, hJ₀, hc₀⟩⟩⟩
  let e : ℕ := S_deg.max' hS_ne
  have he_mem : e ∈ S_deg := Finset.max'_mem S_deg hS_ne
  obtain ⟨j₀, J₀, hj₀_deg, hJ₀_le, hc₀_ne⟩ := (Finset.mem_filter.mp he_mem).2
  have he1 : 1 ≤ e := hj₀_deg ▸ hreg.1 j₀
  have he_le : e ≤ d_max := hj₀_deg ▸ hRdeg j₀
  have hhigh_zero (j : Fin M) (hj : e < d_R j) (J : Finset (Fin K)) (hJ : #J ≤ d_R j) :
      cTilde c J j = 0 := by
    by_contra hne
    have hmem : d_R j ∈ S_deg := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem d_R (Finset.mem_univ j), ⟨j, J, rfl, hJ, hne⟩⟩
    have hle := Finset.le_max' S_deg (d_R j) hmem
    omega
  -- Rewrite the phase by dropping all j with d_R j > e (their contribution is identically 0).
  let lowJ : Finset (Fin M) := Finset.univ.filter fun j ↦ d_R j ≤ e
  let Φ (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) : ZMod p :=
    ∑ I : Finset (Fin K), ∑ j : Fin M, c I j * cubeR R xh.1 xh.2 I j
  have hΦ_eq (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) :
      Φ xh = ∑ j ∈ lowJ, ∑ I : Finset (Fin K), c I j * eval (xh.1 + ∑ i ∈ I, xh.2 i) (R j) := by
    have hswap : Φ xh = ∑ j : Fin M, ∑ I : Finset (Fin K), c I j * cubeR R xh.1 xh.2 I j :=
      Finset.sum_comm
    rw [hswap]
    refine (Finset.sum_subset (Finset.subset_univ lowJ) fun j _ hj_not ↦ ?_).symm
    have hgt : e < d_R j := by
      simp only [lowJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
      omega
    -- By Möbius duality on column j, the sum is 0.
    let c_col : Finset (Fin K) → Fin M → ZMod p := fun I j' ↦ if j' = j then c I j else 0
    have hcol := sum_mul_eq_sum_cTilde_mobius c_col (cubeR R xh.1 xh.2)
    have hlhs : ∑ I : Finset (Fin K), ∑ j' : Fin M, c_col I j' * cubeR R xh.1 xh.2 I j' =
        ∑ I : Finset (Fin K), c I j * cubeR R xh.1 xh.2 I j := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp [c_col]
    rw [hlhs] at hcol
    rw [hcol]
    refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    by_cases hjj' : j' = j
    · subst hjj'
      by_cases hJle : #J ≤ d_R j'
      · have hct : cTilde c_col J j' = cTilde c J j' := by
          simp [cTilde, c_col]
        rw [hct, hhigh_zero j' hgt J hJle, zero_mul]
      · have hmob : mobiusCube (cubeR R xh.1 xh.2) J j' = 0 :=
          isDegCube_cubeR R xh.1 xh.2 j' J (Nat.lt_of_not_le hJle)
        rw [hmob, mul_zero]
    · have hct : cTilde c_col J j' = 0 := by simp [cTilde, c_col, hjj']
      rw [hct, zero_mul]
  -- Choose e differencing directions: first the #J₀ elements of J₀, then e - #J₀ shifts in x.
  let embJ₀ : Fin #J₀ ≃ J₀ := J₀.equivFin.symm
  let dirs : Fin e → Option (Fin K) :=
    fun t ↦ if h : t.1 < #J₀ then some (embJ₀ ⟨t.1, h⟩).1 else none
  have hdirs_iff (I : Finset (Fin K)) :
      (∀ t : Fin e, ∀ i, dirs t = some i → i ∈ I) ↔ J₀ ⊆ I := by
    constructor
    · intro hall i hi
      let idx : Fin #J₀ := embJ₀.symm ⟨i, hi⟩
      have hlt : idx.1 < e := idx.2.trans_le hJ₀_le
      have hdir : dirs ⟨idx.1, hlt⟩ = some i := by
        simp only [dirs, idx.2, ↓reduceDIte]
        have h1 : embJ₀ idx = ⟨i, hi⟩ := embJ₀.apply_symm_apply ⟨i, hi⟩
        have h2 : (embJ₀ ⟨idx.1, idx.2⟩).1 = i := congrArg Subtype.val h1
        rw [h2]
      exact hall ⟨idx.1, hlt⟩ i hdir
    · intro hsub t i hti
      simp only [dirs] at hti
      by_cases h : t.1 < #J₀
      · simp only [h, ↓reduceDIte, Option.some.injEq] at hti
        exact hsub (hti ▸ (embJ₀ ⟨t.1, h⟩).2)
      · simp only [h, ↓reduceDIte, reduceCtorEq] at hti
  -- Define the degree-e linear combination R_lin.
  let c_lin : Fin M → ZMod p := fun j ↦ if d_R j = e then cTilde c J₀ j else 0
  let R_lin : MvPolynomial (Fin n) (ZMod p) := ∑ j : Fin M, C (c_lin j) * R j
  have hc_lin_deg : ∀ j, c_lin j ≠ 0 → (R j).totalDegree = e := fun j hj ↦ by
    simp only [c_lin] at hj
    split_ifs at hj with h
    · exact h
    · exact absurd rfl hj
  have hc_lin_ne : ∃ j, c_lin j ≠ 0 := ⟨j₀, by simp [c_lin, hj₀_deg, hc₀_ne]⟩
  -- Compute iterDiffXH dirs Φ w xh explicitly: it equals eval w (multiDiffPoly e R_lin).
  have hiter_eq (w : Fin e → Fin n → ZMod p)
      (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) :
      iterDiffXH dirs Φ w xh =
        eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e R_lin) := by
    have hΦfn : Φ = fun q ↦ ∑ j ∈ lowJ, ∑ I : Finset (Fin K),
        c I j * eval (q.1 + ∑ i ∈ I, q.2 i) (R j) := funext hΦ_eq
    rw [hΦfn, iterDiffXH_sum]
    have hcol_term (j : Fin M) (hj : j ∈ lowJ) :
        iterDiffXH dirs
          (fun q ↦ ∑ I : Finset (Fin K), c I j * eval (q.1 + ∑ i ∈ I, q.2 i) (R j)) w xh =
        c_lin j * eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j)) := by
      rw [iterDiffXH_sum]
      simp_rw [iterDiffXH_const_mul, iterDiffXH_eval_cube, hdirs_iff]
      have hdj_le : (R j).totalDegree ≤ e := (Finset.mem_filter.mp hj).2
      by_cases hdj_eq : d_R j = e
      · have hdeg0 : (iterDiscreteDiff w (R j)).totalDegree = 0 :=
          Nat.eq_zero_of_le_zero ((totalDegree_iterDiscreteDiff_le w (R j)).trans (by omega))
        have ha_val := totalDegree_eq_zero_iff_eq_C.mp hdeg0
        have heval_const (y : Fin n → ZMod p) :
            eval y (iterDiscreteDiff w (R j)) =
              eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j)) := by
          have h0 : eval 0 (iterDiscreteDiff w (R j)) =
              eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j)) := by
            rw [eval_iterDiscreteDiff, eval_multiDiffPoly]
            simp only [zero_add]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            have hfun : (∑ k ∈ I, w k) = (fun i ↦ ∑ k ∈ I, w k i) :=
              funext fun i ↦ Finset.sum_apply i I w
            rw [hfun]
          rw [← h0, ha_val, eval_C, eval_C]
        simp_rw [heval_const]
        have hsum_filt :
            (∑ I : Finset (Fin K), c I j *
              if J₀ ⊆ I then eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j))
              else 0) =
            (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin K) ↦ J₀ ⊆ I), c I j) *
              eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j)) := by
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
        rw [hsum_filt]
        simp [c_lin, cTilde, hdj_eq]
      · have hlt : (R j).totalDegree < e := by
          change d_R j < e
          have : d_R j ≤ e := hdj_le
          omega
        have hzero : iterDiscreteDiff w (R j) = 0 :=
          iterDiscreteDiff_eq_zero_of_totalDegree_lt w hlt
        simp [hzero, c_lin, hdj_eq]
    rw [Finset.sum_congr rfl hcol_term]
    have hfull :
        ∑ j ∈ lowJ, c_lin j * eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j)) =
        ∑ j : Fin M, c_lin j * eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e (R j)) :=
      Finset.sum_subset (Finset.subset_univ lowJ) fun j _ hj ↦ by
        have hne : d_R j ≠ e := by
          simp only [lowJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          omega
        simp [c_lin, hne]
    rw [hfull]
    -- Linearity of eval ∘ multiDiffPoly in R_lin.
    simp only [R_lin, eval_multiDiffPoly, map_sum, map_mul, eval_C]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  -- Apply k = e step Weyl differencing.
  have hweyl := norm_avg_pow_le_iterDiffXH dirs Φ
  simp_rw [hiter_eq] at hweyl
  -- Simplify RHS to ‖ZMod.polyBoxAvg Finset.univ 1 (multiDiffPolyFlat e R_lin)‖.
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hrhs_eq :
      ((((p : ℝ) ^ n) ^ (e + K + 1) : ℝ) : ℂ)⁻¹ *
        ∑ w : Fin e → Fin n → ZMod p,
          ∑ _xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            e_char (eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e R_lin)) =
      ZMod.polyBoxAvg Finset.univ 1 (multiDiffPolyFlat e R_lin) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hinv_cancel :
        ((((p : ℝ) ^ n) ^ (e + K + 1) : ℝ) : ℂ)⁻¹ * ((p ^ n * (p ^ n) ^ K : ℕ) : ℂ) =
          (((p : ℂ) ^ (e * n))⁻¹) := by
      have hne1 : (((p : ℂ) ^ n) ^ (K + 1)) ≠ 0 := by
        exact_mod_cast (pow_pos hpn_pos (K + 1)).ne'
      have hsplit : ((((p : ℝ) ^ n) ^ (e + K + 1) : ℝ) : ℂ) =
          (p : ℂ) ^ (e * n) * ((p : ℂ) ^ n) ^ (K + 1) := by
        push_cast
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      have hcast : ((p ^ n * (p ^ n) ^ K : ℕ) : ℂ) = ((p : ℂ) ^ n) ^ (K + 1) := by
        push_cast; ring
      rw [hsplit, hcast, mul_inv, mul_assoc, inv_mul_cancel₀ hne1, mul_one]
    rw [← mul_assoc, hinv_cancel]
    simp only [ZMod.polyBoxAvg_def, one_mul, Finset.card_univ, ZMod.card, e_char]
    have hpi :
        Fintype.piFinset (fun _ : Fin (e * n) ↦ (Finset.univ : Finset (ZMod p))) = Finset.univ := by
      ext z; simp
    rw [hpi, inv_pow]
    congr 1
    let eFlat : (Fin e → Fin n → ZMod p) ≃ (Fin (e * n) → ZMod p) :=
      (Equiv.curry (Fin e) (Fin n) (ZMod p)).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod p)))
    refine Fintype.sum_equiv eFlat _ _ fun w ↦ ?_
    have hev : eval (fun q : Fin e × Fin n ↦ w q.1 q.2) (multiDiffPoly e R_lin) =
        eval (eFlat w) (multiDiffPolyFlat e R_lin) := by
      rw [eval_multiDiffPolyFlat]
      have harg : (fun q : Fin e × Fin n ↦ w q.1 q.2) =
          (fun q : Fin e × Fin n ↦ eFlat w (finProdFinEquiv q)) := by
        ext ⟨k, i⟩
        simp [eFlat]
      rw [harg]
    rw [hev]
  rw [hrhs_eq] at hweyl
  have hbias_lt :
      ‖ZMod.polyBoxAvg Finset.univ 1 (multiDiffPolyFlat e R_lin)‖ <
        cubeRegTol p K d_max M := (hreg.2 e he1 c_lin hc_lin_deg hc_lin_ne).2
  have hbase_pos : 0 < 1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) := by positivity
  have hbase_le1 : 1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (M * 2 ^ K) :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    rw [div_le_one (by positivity)]
    linarith
  have htol_le : cubeRegTol p K d_max M ≤ (1 / (2 * (p : ℝ) ^ (M * 2 ^ K))) ^ (2 ^ e) := by
    unfold cubeRegTol
    exact pow_le_pow_of_le_one hbase_pos.le hbase_le1 (Nat.pow_le_pow_right (by omega) he_le)
  have hpow_lt :
      ‖((((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
        ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          (ZMod.stdAddChar (N := p) (Φ xh) : ℂ)‖ ^ (2 ^ e) <
      (1 / (2 * (p : ℝ) ^ (M * 2 ^ K))) ^ (2 ^ e) :=
    hweyl.trans_lt (hbias_lt.trans_le htol_le)
  by_contra hge
  push Not at hge
  have hcontra := pow_le_pow_left₀ hbase_pos.le hge (2 ^ e)
  linarith

/-- Equidistribution of polynomial cubes for a regular factor (`lem:poly-rank-cube-equidist`):
for every `c : DegCubeCoeff`, the probability that `cubeR R x h = cubeOfCoeff c` lies in
`[1 / (2 * #C), 2 / #C]`, yielding near-uniform point fibers for `R` and transfer of
approximation error from `(ZMod p)^n` to `DegCubeCoeff`. -/
theorem cube_equidist_of_regular {p n M K d_max : ℕ} [Fact p.Prime]
    {R : Fin M → MvPolynomial (Fin n) (ZMod p)}
    (hreg : IsRegularFactor (cubeRegTol p K d_max) R)
    (hRdeg : ∀ j, (R j).totalDegree ≤ d_max) :
    (∀ a : Fin M → ZMod p,
      (#{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} : ℝ) ≤
        2 * (p : ℝ) ^ n / (p : ℝ) ^ M) ∧
    (∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree < K →
      ∀ (G : (Fin M → ZMod p) → ZMod p) {η : ℝ},
        (#{x : Fin n → ZMod p | eval x P ≠ G (fun j ↦ eval x (R j))} : ℝ) ≤ η * (p : ℝ) ^ n →
        (#{c : DegCubeCoeff p M K (fun j ↦ (R j).totalDegree) |
          altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) ≤
          (2 : ℝ) ^ (K + 1) * η *
            Fintype.card (DegCubeCoeff p M K (fun j ↦ (R j).totalDegree))) := by
  classical
  let e_char : ZMod p → ℂ := fun a ↦ (ZMod.stdAddChar (N := p) a : ℂ)
  let d_R : Fin M → ℕ := fun j ↦ (R j).totalDegree
  let Ccard : ℝ := Fintype.card (DegCubeCoeff p M K d_R)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hC_pos : 0 < Ccard := Nat.cast_pos.mpr Fintype.card_pos
  have hC_le_tot : Ccard ≤ (p : ℝ) ^ (M * 2 ^ K) := by
    have h := card_annihilator_mul_card_degCubeCoeff (p := p) (M := M) (K := K) d_R
    have hann_pos : 1 ≤ #{c : Finset (Fin K) → Fin M → ZMod p |
        ∀ j J, #J ≤ d_R j → cTilde c J j = 0} := by
      refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j J _ ↦ by
        simp [cTilde]⟩⟩
    have hle : Fintype.card (DegCubeCoeff p M K d_R) ≤ p ^ (M * 2 ^ K) := by
      calc Fintype.card (DegCubeCoeff p M K d_R)
          = 1 * Fintype.card (DegCubeCoeff p M K d_R) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hann_pos
        _ = p ^ (M * 2 ^ K) := h
    dsimp only [Ccard]
    exact_mod_cast hle
  -- Step 1: Pointwise cube probability bounds for every y with IsDegCube d_R y.
  have hprob_bounds (y : Finset (Fin K) → Fin M → ZMod p) (hy : IsDegCube d_R y) :
      let pr : ℝ :=
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) | cubeR R xh.1 xh.2 = y} : ℝ) /
          ((p : ℝ) ^ n) ^ (K + 1)
      1 / (2 * Ccard) ≤ pr ∧ pr ≤ 2 / Ccard := by
    intro pr
    -- Fourier inversion on CubeSpace = Finset (Fin K) → Fin M → ZMod p.
    have horth (z : Finset (Fin K) → Fin M → ZMod p) :
        ∑ c : Finset (Fin K) → Fin M → ZMod p,
          e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * z I j) =
        if z = 0 then ((p : ℝ) ^ (M * 2 ^ K) : ℂ) else 0 := by
      by_cases hz : z = 0
      · subst hz
        simp [e_char, ZMod.card, ← pow_mul]
      · simp only [hz, ↓reduceIte]
        have hex : ∃ I j, z I j ≠ 0 := by
          by_contra hall; push Not at hall
          exact hz (funext fun I ↦ funext fun j ↦ hall I j)
        obtain ⟨I₀, j₀, hz₀⟩ := hex
        let shift : (Finset (Fin K) → Fin M → ZMod p) :=
          fun I j ↦ if I = I₀ ∧ j = j₀ then (z I₀ j₀)⁻¹ else 0
        have hdot : ∑ I : Finset (Fin K), ∑ j : Fin M, shift I j * z I j = 1 := by
          rw [Finset.sum_eq_single I₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [shift, inv_mul_cancel₀ hz₀]
            · intro j _ hj; simp [shift, hj]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro I _ hI
            exact Finset.sum_eq_zero fun j _ ↦ by simp [shift, hI]
          · intro h; exact absurd (Finset.mem_univ I₀) h
        let S : ℂ := ∑ c : Finset (Fin K) → Fin M → ZMod p,
          e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * z I j)
        have hmul : e_char 1 * S = S := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addRight shift) _ _ fun c ↦ ?_
          simp only [e_char, Equiv.coe_addRight, ← AddChar.map_add_eq_mul]
          congr 1
          rw [← hdot, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by
            simp only [Pi.add_apply]; ring
        have he1_ne : e_char 1 ≠ 1 := by
          intro h1
          exact ZMod.injective_stdAddChar.ne one_ne_zero
            (h1.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))).symm)
        have hzero : (e_char 1 - 1) * S = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr he1_ne)
    let Ann : Finset (Finset (Fin K) → Fin M → ZMod p) :=
      Finset.univ.filter fun c ↦ ∀ j J, #J ≤ d_R j → cTilde c J j = 0
    let μ (c : Finset (Fin K) → Fin M → ZMod p) : ℂ :=
      ((((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
        ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
          e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * cubeR R xh.1 xh.2 I j)
    have hpr_C :
        (pr : ℂ) = (((p : ℝ) ^ (M * 2 ^ K) : ℝ) : ℂ)⁻¹ *
          ∑ c : Finset (Fin K) → Fin M → ZMod p,
            μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j)) := by
      have htot_ne : ((p : ℝ) ^ (M * 2 ^ K) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_pos hp_pos (M * 2 ^ K)).ne'
      have hinner (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) :
          (((p : ℝ) ^ (M * 2 ^ K) : ℝ) : ℂ)⁻¹ *
            ∑ c : Finset (Fin K) → Fin M → ZMod p,
              e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * cubeR R xh.1 xh.2 I j) *
                e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j)) =
          if cubeR R xh.1 xh.2 = y then 1 else 0 := by
        have hcomb (c : Finset (Fin K) → Fin M → ZMod p) :
            e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * cubeR R xh.1 xh.2 I j) *
              e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j)) =
            e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * (cubeR R xh.1 xh.2 - y) I j) := by
          simp only [e_char, ← AddChar.map_add_eq_mul]
          congr 1
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
        simp_rw [hcomb, horth (cubeR R xh.1 xh.2 - y)]
        by_cases heq : cubeR R xh.1 xh.2 = y
        · simp [heq]
        · have hsub_ne : cubeR R xh.1 xh.2 - y ≠ 0 := sub_ne_zero.mpr heq
          simp [heq, hsub_ne]
      have hcount :
          (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) | cubeR R xh.1 xh.2 = y} : ℂ) =
          ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            if cubeR R xh.1 xh.2 = y then (1 : ℂ) else 0 := by
        rw [Finset.card_filter]; simp
      have hpr_rw : (pr : ℂ) =
          ((((p : ℝ) ^ n) ^ (K + 1) : ℝ) : ℂ)⁻¹ *
            ∑ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
              if cubeR R xh.1 xh.2 = y then (1 : ℂ) else 0 := by
        dsimp only [pr]
        rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul, hcount]
      rw [hpr_rw]
      simp_rw [← hinner]
      simp only [μ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      refine Finset.sum_congr rfl fun xh _ ↦ by ring
    have hann_term (c : Finset (Fin K) → Fin M → ZMod p) (hc : c ∈ Ann) :
        μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j)) = 1 := by
      have hc' := (Finset.mem_filter.mp hc).2
      have hvan (z : Finset (Fin K) → Fin M → ZMod p) (hz : IsDegCube d_R z) :
          ∑ I : Finset (Fin K), ∑ j : Fin M, c I j * z I j = 0 := by
        rw [sum_mul_eq_sum_cTilde_mobius]
        refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hJ : #J ≤ d_R j
        · rw [hc' j J hJ, zero_mul]
        · rw [hz j J (by omega), mul_zero]
      have hμ1 : μ c = 1 := by
        simp only [μ]
        have h0 : ∀ xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p),
            e_char (∑ I : Finset (Fin K), ∑ j : Fin M, c I j * cubeR R xh.1 xh.2 I j) = 1 :=
          fun xh ↦ by rw [hvan _ (isDegCube_cubeR R xh.1 xh.2)]; simp [e_char]
        simp_rw [h0]
        have hcard : (((p ^ n * (p ^ n) ^ K : ℕ) : ℂ)) = ((p : ℂ) ^ n) ^ (K + 1) := by
          push_cast; ring
        have hne : ((p : ℂ) ^ n) ^ (K + 1) ≠ 0 := by
          exact_mod_cast (pow_pos hpn_pos (K + 1)).ne'
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, hcard]
        push_cast
        exact inv_mul_cancel₀ hne
      rw [hμ1, one_mul, hvan y hy, neg_zero]
      simp [e_char]
    have hsplit :
        (pr : ℂ) - ((1 / Ccard : ℝ) : ℂ) =
        (((p : ℝ) ^ (M * 2 ^ K) : ℝ) : ℂ)⁻¹ *
          ∑ c ∈ Finset.univ \ Ann,
            μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j)) := by
      rw [hpr_C, ← Finset.sum_sdiff (Finset.subset_univ Ann), mul_add]
      have hann_sum :
          (((p : ℝ) ^ (M * 2 ^ K) : ℝ) : ℂ)⁻¹ *
            ∑ c ∈ Ann, μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j)) =
          ((1 / Ccard : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun c hc ↦ hann_term c hc, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have hprod := card_annihilator_mul_card_degCubeCoeff (p := p) (M := M) (K := K) d_R
        have hprodC : (#Ann : ℂ) * (Ccard : ℂ) = ((p : ℝ) ^ (M * 2 ^ K) : ℂ) := by
          change (#Ann : ℂ) * ((Fintype.card (DegCubeCoeff p M K d_R) : ℝ) : ℂ) = _
          exact_mod_cast hprod
        have htot_ne : ((p : ℝ) ^ (M * 2 ^ K) : ℂ) ≠ 0 := by
          exact_mod_cast (pow_pos hp_pos (M * 2 ^ K)).ne'
        have hAnn_ne : (#Ann : ℂ) ≠ 0 := fun h ↦ htot_ne (hprodC ▸ by rw [h, zero_mul])
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, ← hprodC, mul_inv,
          mul_assoc, mul_comm ((#Ann : ℂ)⁻¹), mul_assoc, mul_inv_cancel₀ hAnn_ne, mul_one,
          one_div]
      rw [hann_sum]
      ring
    have hdiff_le : |pr - 1 / Ccard| ≤ 1 / (2 * Ccard) := by
      have hnorm_eq : ‖(pr : ℂ) - ((1 / Ccard : ℝ) : ℂ)‖ = |pr - 1 / Ccard| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [← hnorm_eq, hsplit, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hterm_le (c : Finset (Fin K) → Fin M → ZMod p) (hc : c ∈ Finset.univ \ Ann) :
          ‖μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j))‖ ≤
            1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) := by
        rw [norm_mul, norm_stdAddChar_one, mul_one]
        have hnot : ¬ ∀ j J, #J ≤ d_R j → cTilde c J j = 0 := by
          intro hall
          exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hall⟩)
        exact (norm_cubeCharAvg_lt_of_not_ann hreg hRdeg c hnot).le
      have hsum_le :
          ‖∑ c ∈ Finset.univ \ Ann,
              μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j))‖ ≤
            (#(Finset.univ \ Ann) : ℝ) * (1 / (2 * (p : ℝ) ^ (M * 2 ^ K))) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ c ∈ Finset.univ \ Ann,
                ‖μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j))‖
            ≤ ∑ _c ∈ Finset.univ \ Ann, (1 / (2 * (p : ℝ) ^ (M * 2 ^ K))) :=
              Finset.sum_le_sum hterm_le
          _ = _ := by simp
      have hcard_le : (#(Finset.univ \ Ann) : ℝ) ≤ (p : ℝ) ^ (M * 2 ^ K) := by
        have h1 : #(Finset.univ \ Ann) ≤
            Fintype.card (Finset (Fin K) → Fin M → ZMod p) := Finset.card_le_univ _
        have h2 : Fintype.card (Finset (Fin K) → Fin M → ZMod p) = p ^ (M * 2 ^ K) := by
          simp [ZMod.card, ← pow_mul]
        exact_mod_cast h2 ▸ h1
      have hstep1 :
          ((p : ℝ) ^ (M * 2 ^ K))⁻¹ *
            ‖∑ c ∈ Finset.univ \ Ann,
              μ c * e_char (-(∑ I : Finset (Fin K), ∑ j : Fin M, c I j * y I j))‖ ≤
          1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) := by
        calc ((p : ℝ) ^ (M * 2 ^ K))⁻¹ * _
            ≤ ((p : ℝ) ^ (M * 2 ^ K))⁻¹ *
                ((#(Finset.univ \ Ann) : ℝ) * (1 / (2 * (p : ℝ) ^ (M * 2 ^ K)))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ ((p : ℝ) ^ (M * 2 ^ K))⁻¹ *
                ((p : ℝ) ^ (M * 2 ^ K) * (1 / (2 * (p : ℝ) ^ (M * 2 ^ K)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
          _ = 1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hp_pos _).ne', one_mul]
      have hstep2 : 1 / (2 * (p : ℝ) ^ (M * 2 ^ K)) ≤ 1 / (2 * Ccard) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith
      exact hstep1.trans hstep2
    rw [abs_le] at hdiff_le
    constructor <;> linarith [show 1 / Ccard - 1 / (2 * Ccard) = 1 / (2 * Ccard) by
      field_simp [hC_pos.ne']; ring,
      show 1 / Ccard + 1 / (2 * Ccard) ≤ 2 / Ccard by
        have : 0 ≤ 1 / (2 * Ccard) := by positivity
        field_simp [hC_pos.ne'] at this ⊢; linarith]
  -- Step 2: Deduce both conclusions from hprob_bounds.
  constructor
  · -- Part 1: Near-uniform point fibers for R.
    intro a
    have hfiber_xh :
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) | cubeR R xh.1 xh.2 ∅ = a} : ℝ) =
        (#{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} : ℝ) * ((p : ℝ) ^ n) ^ K := by
      have hset :
          (Finset.univ.filter fun xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
              cubeR R xh.1 xh.2 ∅ = a) =
          (Finset.univ.filter fun x : Fin n → ZMod p ↦ (fun j ↦ eval x (R j)) = a) ×ˢ
            (Finset.univ : Finset (Fin K → Fin n → ZMod p)) := by
        ext ⟨x, h⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
        have hcube0 : cubeR R x h ∅ = fun j ↦ eval x (R j) := by
          funext j
          simp [cubeR]
        rw [hcube0]
      rw [hset, Finset.card_product, Finset.card_univ]
      simp [ZMod.card]
    let fiberC : Finset (DegCubeCoeff p M K d_R) :=
      Finset.univ.filter fun c ↦ cubeOfCoeff c ∅ = a
    have hcard_fiberC : (#fiberC : ℝ) * (p : ℝ) ^ M = Ccard := by
      let eqv : DegCubeCoeff p M K d_R ≃ (Fin M → ZMod p) ×
          ((j : Fin M) → {J : Finset (Fin K) // J.Nonempty ∧ #J ≤ d_R j} → ZMod p) :=
        { toFun := fun c ↦ (fun j ↦ c j ⟨∅, by simp⟩, fun j J ↦ c j ⟨J.1, J.2.2⟩)
          invFun := fun ⟨b, r⟩ j J ↦
            if h : J.1 = ∅ then b j else r j ⟨J.1, Finset.nonempty_iff_ne_empty.mpr h, J.2⟩
          left_inv := fun c ↦ funext fun j ↦ funext fun J ↦ by
            by_cases h : J.1 = ∅
            · simp only [h, ↓reduceDIte]
              congr 1; exact Subtype.ext h.symm
            · simp [h]
          right_inv := fun ⟨b, r⟩ ↦ Prod.ext (funext fun j ↦ by simp)
            (funext fun j ↦ funext fun J ↦ by
              have hne : J.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp J.2.1
              simp [hne]) }
      have hbij : #fiberC =
          Fintype.card
            ((j : Fin M) → {J : Finset (Fin K) // J.Nonempty ∧ #J ≤ d_R j} → ZMod p) := by
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨c, _⟩ ↦ (eqv c).2
            invFun := fun r ↦ ⟨eqv.symm (a, r), by
              funext j
              rw [cubeOfCoeff_empty]
              simp [eqv]⟩
            left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
              apply eqv.injective
              rw [eqv.apply_symm_apply]
              refine Prod.ext (funext fun j ↦ ?_) rfl
              have hcj := congrFun hc j
              rw [cubeOfCoeff_empty] at hcj
              exact hcj.symm
            right_inv := fun r ↦ by simp }
      have htot := Fintype.card_congr eqv
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
      have hnat : #fiberC * p ^ M = Fintype.card (DegCubeCoeff p M K d_R) := by
        rw [hbij, htot, mul_comm]
      dsimp only [Ccard]
      exact_mod_cast hnat
    have hdecomp :
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) | cubeR R xh.1 xh.2 ∅ = a} : ℝ) =
        ∑ c ∈ fiberC,
          (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
            cubeR R xh.1 xh.2 = cubeOfCoeff c} : ℝ) := by
      have hnat :
          #{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) | cubeR R xh.1 xh.2 ∅ = a} =
          ∑ c ∈ fiberC,
            #{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
              cubeR R xh.1 xh.2 = cubeOfCoeff c} := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (g := fun xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
            degCubeEquiv d_R ⟨cubeR R xh.1 xh.2, isDegCube_cubeR R xh.1 xh.2⟩)
          (t := fiberC)]
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext xh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨_, hce⟩
            have h1 := congrArg (fun u ↦ (degCubeEquiv d_R).symm u) hce
            rw [Equiv.symm_apply_apply] at h1
            exact congrArg Subtype.val h1
          · intro heq
            have h2 : cubeR R xh.1 xh.2 ∅ = a := by
              rw [heq]; exact (Finset.mem_filter.mp hc).2
            refine ⟨h2, ?_⟩
            apply (degCubeEquiv d_R).symm.injective
            rw [Equiv.symm_apply_apply]
            exact Subtype.ext heq
        · intro xh hxh
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 : cubeOfCoeff (degCubeEquiv d_R
              ⟨cubeR R xh.1 xh.2, isDegCube_cubeR R xh.1 xh.2⟩) = cubeR R xh.1 xh.2 := by
            have := congrArg Subtype.val ((degCubeEquiv d_R).symm_apply_apply
              ⟨cubeR R xh.1 xh.2, isDegCube_cubeR R xh.1 xh.2⟩)
            rwa [degCubeEquiv_symm_val] at this
          rw [h1]
          exact (Finset.mem_filter.mp hxh).2
      exact_mod_cast hnat
    have hsum_ub :
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) | cubeR R xh.1 xh.2 ∅ = a} : ℝ) /
          ((p : ℝ) ^ n) ^ (K + 1) ≤ 2 / (p : ℝ) ^ M := by
      rw [hdecomp, Finset.sum_div]
      calc ∑ c ∈ fiberC,
              (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
                cubeR R xh.1 xh.2 = cubeOfCoeff c} : ℝ) / ((p : ℝ) ^ n) ^ (K + 1)
          ≤ ∑ _c ∈ fiberC, (2 / Ccard) :=
            Finset.sum_le_sum fun c _ ↦ (hprob_bounds (cubeOfCoeff c) (isDegCube_cubeOfCoeff c)).2
        _ = (#fiberC : ℝ) * (2 / Ccard) := by simp
        _ = 2 / (p : ℝ) ^ M := by
            have hpM_ne : (p : ℝ) ^ M ≠ 0 := (pow_pos hp_pos M).ne'
            have hfib_ne : (#fiberC : ℝ) ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at hcard_fiberC
              linarith
            rw [← hcard_fiberC]
            field_simp [hC_pos.ne', hpM_ne, hfib_ne]
    rw [hfiber_xh] at hsum_ub
    have hdiv_eq :
        (#{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} : ℝ) * ((p : ℝ) ^ n) ^ K /
          ((p : ℝ) ^ n) ^ (K + 1) =
        (#{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} : ℝ) / (p : ℝ) ^ n := by
      rw [pow_succ]
      have hne : ((p : ℝ) ^ n) ^ K ≠ 0 := (pow_pos hpn_pos K).ne'
      field_simp [hne, hpn_pos.ne']
    rw [hdiv_eq, div_le_iff₀ hpn_pos] at hsum_ub
    linarith [show 2 / (p : ℝ) ^ M * (p : ℝ) ^ n = 2 * (p : ℝ) ^ n / (p : ℝ) ^ M by ring]
  · -- Part 2: Transfer of η-approximation to DegCubeCoeff.
    intro P hPK G η hη_bad
    have hP_alt (xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p)) :
        ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * eval (xh.1 + ∑ i ∈ I, xh.2 i) P = 0 := by
      have hsub := subCubeDiff_eq_zero_of_totalDegree_lt xh.2 xh.1 (J := Finset.univ)
        (by simpa [Fintype.card_fin] using hPK)
      have hmul := congrArg (fun v : ZMod p ↦ (-1 : ZMod p) ^ K * v) hsub
      simp only [mul_zero, Finset.mul_sum, Finset.powerset_univ] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hle : #I ≤ K := (Finset.card_le_univ I).trans_eq (Fintype.card_fin K)
      rw [Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← pow_add,
        show K + (K - #I) = 2 * (K - #I) + #I by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hbad_subset :
        (Finset.univ.filter fun xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
          altCubeSum G (cubeR R xh.1 xh.2) ≠ 0) ⊆
        Finset.univ.biUnion fun I : Finset (Fin K) ↦
          Finset.univ.filter fun xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
            eval (xh.1 + ∑ i ∈ I, xh.2 i) P ≠ G (cubeR R xh.1 xh.2 I) := by
      intro xh hxh
      rw [Finset.mem_filter] at hxh
      rw [Finset.mem_biUnion]
      by_contra hall
      push Not at hall
      apply hxh.2
      rw [altCubeSum_apply, ← hP_alt xh]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hI := hall I (Finset.mem_univ I)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hI
      rw [hI]
    have hslice_card (I : Finset (Fin K)) :
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
          eval (xh.1 + ∑ i ∈ I, xh.2 i) P ≠ G (cubeR R xh.1 xh.2 I)} : ℝ) ≤
        η * ((p : ℝ) ^ n) ^ (K + 1) := by
      have hcard_eq :
          #{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
            eval (xh.1 + ∑ i ∈ I, xh.2 i) P ≠ G (cubeR R xh.1 xh.2 I)} =
          #{x : Fin n → ZMod p | eval x P ≠ G (fun j ↦ eval x (R j))} * (p ^ n) ^ K := by
        rw [← Fintype.card_subtype]
        have h1 :
            Fintype.card {xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) //
              eval (xh.1 + ∑ i ∈ I, xh.2 i) P ≠ G (cubeR R xh.1 xh.2 I)} =
            Fintype.card ({x : Fin n → ZMod p // eval x P ≠ G (fun j ↦ eval x (R j))} ×
              (Fin K → Fin n → ZMod p)) :=
          Fintype.card_congr
            { toFun := fun ⟨⟨x, h⟩, hx⟩ ↦ (⟨x + ∑ i ∈ I, h i, hx⟩, h)
              invFun := fun ⟨⟨u, hu⟩, h⟩ ↦
                ⟨(u - ∑ i ∈ I, h i, h), by
                  have hcube : cubeR R (u - ∑ i ∈ I, h i) h I = fun j ↦ eval u (R j) := by
                    funext j
                    simp [cubeR]
                  rw [sub_add_cancel, hcube]
                  exact hu⟩
              left_inv := fun ⟨⟨x, h⟩, _⟩ ↦ Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
              right_inv := fun ⟨⟨u, _⟩, h⟩ ↦ Prod.ext (Subtype.ext (sub_add_cancel _ _)) rfl }
        rw [h1, Fintype.card_prod, Fintype.card_subtype]
        simp [ZMod.card]
      rw [hcard_eq]
      push_cast
      calc (#{x : Fin n → ZMod p | eval x P ≠ G (fun j ↦ eval x (R j))} : ℝ) * ((p : ℝ) ^ n) ^ K
          ≤ (η * (p : ℝ) ^ n) * ((p : ℝ) ^ n) ^ K :=
            mul_le_mul_of_nonneg_right hη_bad (by positivity)
        _ = η * ((p : ℝ) ^ n) ^ (K + 1) := by ring
    have hxh_ub :
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
          altCubeSum G (cubeR R xh.1 xh.2) ≠ 0} : ℝ) / ((p : ℝ) ^ n) ^ (K + 1) ≤
        (2 : ℝ) ^ K * η := by
      have hcard_le :
          (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
            altCubeSum G (cubeR R xh.1 xh.2) ≠ 0} : ℝ) ≤
          ∑ I : Finset (Fin K),
            (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
              eval (xh.1 + ∑ i ∈ I, xh.2 i) P ≠ G (cubeR R xh.1 xh.2 I)} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_subset).trans Finset.card_biUnion_le
      have htot_le :
          (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
            altCubeSum G (cubeR R xh.1 xh.2) ≠ 0} : ℝ) ≤
          (2 : ℝ) ^ K * η * ((p : ℝ) ^ n) ^ (K + 1) := by
        calc _ ≤ ∑ _I : Finset (Fin K), (η * ((p : ℝ) ^ n) ^ (K + 1)) :=
                hcard_le.trans (Finset.sum_le_sum fun I _ ↦ hslice_card I)
          _ = (2 : ℝ) ^ K * η * ((p : ℝ) ^ n) ^ (K + 1) := by simp [mul_assoc]
      rw [div_le_iff₀ (pow_pos hpn_pos (K + 1))]
      exact htot_le
    let badC : Finset (DegCubeCoeff p M K d_R) :=
      Finset.univ.filter fun c ↦ altCubeSum G (cubeOfCoeff c) ≠ 0
    have hxh_lb :
        (#badC : ℝ) * (1 / (2 * Ccard)) ≤
        (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
          altCubeSum G (cubeR R xh.1 xh.2) ≠ 0} : ℝ) / ((p : ℝ) ^ n) ^ (K + 1) := by
      have hdecomp_bad :
          (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
            altCubeSum G (cubeR R xh.1 xh.2) ≠ 0} : ℝ) =
          ∑ c ∈ badC,
            (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
              cubeR R xh.1 xh.2 = cubeOfCoeff c} : ℝ) := by
        have hnat :
            #{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
              altCubeSum G (cubeR R xh.1 xh.2) ≠ 0} =
            ∑ c ∈ badC,
              #{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
                cubeR R xh.1 xh.2 = cubeOfCoeff c} := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
            (g := fun xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) ↦
              degCubeEquiv d_R ⟨cubeR R xh.1 xh.2, isDegCube_cubeR R xh.1 xh.2⟩)
            (t := badC)]
          · refine Finset.sum_congr rfl fun c hc ↦ ?_
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext xh
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨_, hce⟩
              have h1 := congrArg (fun u ↦ (degCubeEquiv d_R).symm u) hce
              rw [Equiv.symm_apply_apply] at h1
              exact congrArg Subtype.val h1
            · intro heq
              refine ⟨by rw [heq]; exact (Finset.mem_filter.mp hc).2, ?_⟩
              apply (degCubeEquiv d_R).symm.injective
              rw [Equiv.symm_apply_apply]
              exact Subtype.ext heq
          · intro xh hxh
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h1 : cubeOfCoeff (degCubeEquiv d_R
                ⟨cubeR R xh.1 xh.2, isDegCube_cubeR R xh.1 xh.2⟩) = cubeR R xh.1 xh.2 := by
              have := congrArg Subtype.val ((degCubeEquiv d_R).symm_apply_apply
                ⟨cubeR R xh.1 xh.2, isDegCube_cubeR R xh.1 xh.2⟩)
              rwa [degCubeEquiv_symm_val] at this
            rw [h1]
            exact (Finset.mem_filter.mp hxh).2
        exact_mod_cast hnat
      rw [hdecomp_bad, Finset.sum_div]
      calc (#badC : ℝ) * (1 / (2 * Ccard))
          = ∑ _c ∈ badC, (1 / (2 * Ccard)) := by simp
        _ ≤ ∑ c ∈ badC,
              (#{xh : (Fin n → ZMod p) × (Fin K → Fin n → ZMod p) |
                cubeR R xh.1 xh.2 = cubeOfCoeff c} : ℝ) / ((p : ℝ) ^ n) ^ (K + 1) :=
            Finset.sum_le_sum fun c _ ↦ (hprob_bounds (cubeOfCoeff c) (isDegCube_cubeOfCoeff c)).1
    have hcomb : (#badC : ℝ) * (1 / (2 * Ccard)) ≤ (2 : ℝ) ^ K * η := hxh_lb.trans hxh_ub
    have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ 2 * Ccard by positivity)
    have hlhs : (#badC : ℝ) * (1 / (2 * Ccard)) * (2 * Ccard) = (#badC : ℝ) := by
      field_simp [hC_pos.ne']
    have hrhs : (2 : ℝ) ^ K * η * (2 * Ccard) = (2 : ℝ) ^ (K + 1) * η * Ccard := by ring
    linarith

end CubeEquidistribution

end PaperLib.Combinatorics.PolynomialRank
