/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.Lumpability

/-!
# Transitive Markov Chains and Mixing-Time Preservation under Strong Lumping

Automorphism-transitivity of transition matrices (`PaperLib.Matrix.IsTransitive`), total-variation
contraction under pushed-forward distributions
(`PaperLib.ProbabilityTheory.tvDistVec_lumpedDist_le`), exact total-variation preservation for
fiber-constant vectors
(`PaperLib.ProbabilityTheory.tvDistVec_eq_tvDistVec_lumpedDist_of_fiberConst`), and exact
preservation of worst-case total-variation distance and mixing times for transitive,
fiber-stabilizing strong lumpings (`PaperLib.Matrix.maxTvDist_eq_maxTvDist_lumped`,
`PaperLib.Matrix.mixingTime_eq_mixingTime_lumped`,
`PaperLib.Matrix.maxTvDist_eq_maxTvDist_lumpedMatrix`,
`PaperLib.Matrix.mixingTime_eq_mixingTime_lumpedMatrix`). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all public
declarations live in `namespace PaperLib`.

## Main definitions

* `PaperLib.Matrix.IsTransitive`: automorphism-transitivity of a transition matrix on its state
  space.

## Main results

* `PaperLib.ProbabilityTheory.IsProbDist.lumpedDist`: pushforward of a
  `ProbabilityTheory.IsProbDist` along a map preserves probability distributions.
* `PaperLib.ProbabilityTheory.tvDistVec_lumpedDist_le`: total-variation contraction under
  `ProbabilityTheory.lumpedDist`.
* `PaperLib.ProbabilityTheory.tvDistVec_eq_tvDistVec_lumpedDist_of_fiberConst`: exact
  total-variation preservation for fiber-constant vectors.
* `PaperLib.Matrix.isTransitive_one`, `PaperLib.Matrix.IsTransitive.transpose`,
  `PaperLib.Matrix.IsTransitive.pow`: basic structural closure of matrix transitivity.
* `PaperLib.Matrix.pow_apply_equiv_of_isAutomorphism`,
  `PaperLib.Matrix.tvDistVec_row_pow_eq_of_isAutomorphism`,
  `PaperLib.Matrix.maxTvDist_eq_tvDistVec_of_isTransitive`: invariance under matrix automorphisms
  and reduction of worst-case total-variation distance to any fixed starting state.
* `PaperLib.Matrix.lumpedDist_pow_row_eq`, `PaperLib.Matrix.maxTvDist_lumped_le`,
  `PaperLib.Matrix.maxTvDist_eq_maxTvDist_lumped`,
  `PaperLib.Matrix.mixingTime_eq_mixingTime_lumped`: $t$-step row pushforward, TV contraction,
  and exact TV and mixing-time equivalence onto an explicit strongly lumped transition matrix.
* `PaperLib.Matrix.maxTvDist_lumpedMatrix_le`,
  `PaperLib.Matrix.maxTvDist_eq_maxTvDist_lumpedMatrix`,
  `PaperLib.Matrix.mixingTime_eq_mixingTime_lumpedMatrix`: bridges onto
  `ProbabilityTheory.lumpedMatrix` for `ProbabilityTheory.IsStronglyLumpable` chains.
* `PaperLib.Matrix.exists_non_transitive_tvDist_gap`,
  `PaperLib.Matrix.not_maxTvDist_eq_lumped_without_fiber_stab`: sharpness counterexamples showing
  transitivity and fiber-stabilization cannot be dropped.

## References

* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical
  Society, 2008, `doi:10.1090/mbk/058`.
* J. G. Kemeny, J. L. Snell, and A. W. Knapp, *Denumerable Markov Chains*, Springer, New York,
  1976, `doi:10.1007/978-1-4684-9455-6`.
* P. Buchholz, *Exact and ordinary lumpability in finite Markov chains*, J. Appl. Probab. **31**
  (1994), 59–75, `doi:10.1017/s0021900200107338`.
* D. Aldous and P. Diaconis, *Strong uniform times and finite random walks*, Adv. in Appl. Math.
  **8** (1987), 69–97, `doi:10.1016/0196-8858(87)90006-6`.

## Tags

Markov chain, transitive chain, strong lumpability, total variation distance, mixing time
-/

public section

open scoped BigOperators Matrix
open Finset

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section LumpedTv

variable {S SHat : Type*} [Fintype S] [DecidableEq SHat]

private lemma sum_filter_eq_card_mul_of_fiberConst {φ : S → SHat} {f : S → ℝ}
    (hf : ∀ x y : S, φ x = φ y → f x = f y) {a : SHat} {x₀ : S} (hx₀ : φ x₀ = a) :
    (∑ x ∈ univ.filter (fun x ↦ φ x = a), f x) =
      ((univ.filter (fun x : S ↦ φ x = a)).card : ℝ) * f x₀ := by
  rw [sum_congr rfl fun x hx ↦ hf x x₀ ((mem_filter.mp hx).2.trans hx₀.symm),
    sum_const, nsmul_eq_mul]

variable [Fintype SHat]

/-- Pushing forward a finite probability distribution produces a finite probability distribution. -/
theorem IsProbDist.lumpedDist {μ : S → ℝ} (hμ : IsProbDist μ) (φ : S → SHat) :
    IsProbDist (lumpedDist μ φ) :=
  ⟨lumpedDist_nonneg hμ.nonneg φ, by rw [sum_lumpedDist, hμ.sum_eq_one]⟩

/-- Contraction of total-variation distance under lumping:
$d_{\mathrm{TV}}(\varphi_* \mu, \varphi_* \nu) \le d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem tvDistVec_lumpedDist_le (μ ν : S → ℝ) (φ : S → SHat) :
    tvDistVec (lumpedDist μ φ) (lumpedDist ν φ) ≤ tvDistVec μ ν := by
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ a : SHat, |lumpedDist μ φ a - lumpedDist ν φ a|
      = ∑ a : SHat, |∑ x ∈ univ.filter (fun x ↦ φ x = a), (μ x - ν x)| := by
          refine sum_congr rfl fun a _ ↦ congrArg abs ?_
          rw [lumpedDist_apply, lumpedDist_apply, ← sum_sub_distrib]
    _ ≤ ∑ a : SHat, ∑ x ∈ univ.filter (fun x ↦ φ x = a), |μ x - ν x| :=
          sum_le_sum fun a _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ x : S, |μ x - ν x| :=
          Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := φ)
            (fun _ _ ↦ mem_univ _) (fun x ↦ |μ x - ν x|)

/-- Exact preservation of total-variation distance when both vectors are constant on every fiber
of $\varphi$. -/
theorem tvDistVec_eq_tvDistVec_lumpedDist_of_fiberConst {μ ν : S → ℝ} {φ : S → SHat}
    (hμ : ∀ x y : S, φ x = φ y → μ x = μ y) (hν : ∀ x y : S, φ x = φ y → ν x = ν y) :
    tvDistVec μ ν = tvDistVec (lumpedDist μ φ) (lumpedDist ν φ) := by
  refine le_antisymm ?_ (tvDistVec_lumpedDist_le μ ν φ)
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := φ)
    (fun _ _ ↦ mem_univ _) (fun x ↦ |μ x - ν x|)]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases hne : ∃ x₀ : S, φ x₀ = a
  · obtain ⟨x₀, hx₀⟩ := hne
    have hdiff : ∀ x y : S, φ x = φ y → μ x - ν x = μ y - ν y :=
      fun x y hxy ↦ by rw [hμ x y hxy, hν x y hxy]
    have hconst1 := sum_filter_eq_card_mul_of_fiberConst
      (fun x y hxy ↦ congrArg abs (hdiff x y hxy)) hx₀
    have hconst2 := sum_filter_eq_card_mul_of_fiberConst hdiff hx₀
    have hcard : |((univ.filter (fun x : S ↦ φ x = a)).card : ℝ)| =
        ((univ.filter (fun x : S ↦ φ x = a)).card : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [lumpedDist_apply, lumpedDist_apply, ← sum_sub_distrib, hconst1, hconst2, abs_mul, hcard]
  · push Not at hne
    have hfilt : univ.filter (fun x : S ↦ φ x = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ↦ hne x
    simp [lumpedDist_apply, hfilt]

end LumpedTv

end PaperLib.ProbabilityTheory

namespace PaperLib.Matrix

open _root_.Matrix _root_.ProbabilityTheory
open PaperLib.ProbabilityTheory

section TransitivityAndLumping

/-- A transition matrix $P$ on $S$ is *transitive* if for every pair of states $(x, y) \in S^2$
there exists a bijection $\xi : S \simeq S$ sending $x \mapsto y$ and preserving all transition
probabilities $P(z, w) = P(\xi(z), \xi(w))$. -/
@[expose]
def IsTransitive {S : Type*} (P : Matrix S S ℝ) : Prop :=
  ∀ x y : S, ∃ ξ : S ≃ S, ξ x = y ∧ ∀ z w : S, P z w = P (ξ z) (ξ w)

/-- Definitional expansion of `PaperLib.Matrix.IsTransitive`. -/
theorem isTransitive_def {S : Type*} (P : Matrix S S ℝ) :
    IsTransitive P = ∀ x y : S, ∃ ξ : S ≃ S, ξ x = y ∧ ∀ z w : S, P z w = P (ξ z) (ξ w) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsTransitive`. -/
theorem isTransitive_iff {S : Type*} (P : Matrix S S ℝ) :
    IsTransitive P ↔ ∀ x y : S, ∃ ξ : S ≃ S, ξ x = y ∧ ∀ z w : S, P z w = P (ξ z) (ξ w) :=
  Iff.rfl

/-- The identity matrix is transitive on any state space with decidable equality. -/
theorem isTransitive_one {S : Type*} [DecidableEq S] : IsTransitive (1 : Matrix S S ℝ) :=
  fun x y ↦ ⟨Equiv.swap x y, Equiv.swap_apply_left x y, fun z w ↦ by
    simp only [_root_.Matrix.one_apply, Equiv.apply_eq_iff_eq]⟩

/-- Matrix transitivity is preserved under transposition. -/
theorem IsTransitive.transpose {S : Type*} {P : Matrix S S ℝ} (hTrans : IsTransitive P) :
    IsTransitive Pᵀ := fun x y ↦
  let ⟨ξ, hxy, hξ⟩ := hTrans x y
  ⟨ξ, hxy, fun z w ↦ hξ w z⟩

variable {S : Type*} [Fintype S]

/-- Matrix automorphisms preserve all $t$-step transition probabilities $(P^t)(z, w)$. -/
theorem pow_apply_equiv_of_isAutomorphism [DecidableEq S] (P : Matrix S S ℝ) (ξ : S ≃ S)
    (hξ : ∀ z w : S, P z w = P (ξ z) (ξ w)) (t : ℕ) (z w : S) :
    (P ^ t) z w = (P ^ t) (ξ z) (ξ w) := by
  induction t generalizing z w with
  | zero =>
    simp only [pow_zero, _root_.Matrix.one_apply]
    by_cases hzw : z = w
    · subst hzw; simp
    · simp [hzw, ξ.injective.ne hzw]
  | succ t ih =>
    rw [pow_succ, _root_.Matrix.mul_apply, _root_.Matrix.mul_apply]
    refine Fintype.sum_equiv ξ _ _ fun u ↦ ?_
    rw [ih z u, hξ u w]

/-- Natural-number powers preserve matrix transitivity. -/
theorem IsTransitive.pow [DecidableEq S] {P : Matrix S S ℝ} (hTrans : IsTransitive P)
    (t : ℕ) : IsTransitive (P ^ t) := fun x y ↦
  let ⟨ξ, hxy, hξ⟩ := hTrans x y
  ⟨ξ, hxy, fun z w ↦ pow_apply_equiv_of_isAutomorphism P ξ hξ t z w⟩

/-- Matrix automorphisms fixing $\pi$ preserve the $t$-step total-variation distance from row $x$
to $\pi$. -/
theorem tvDistVec_row_pow_eq_of_isAutomorphism [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (ξ : S ≃ S) (hξ : ∀ z w : S, P z w = P (ξ z) (ξ w)) (hπ : ∀ z : S, π (ξ z) = π z)
    (t : ℕ) (x : S) :
    tvDistVec ((P ^ t) x) π = tvDistVec ((P ^ t) (ξ x)) π := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  refine Fintype.sum_equiv ξ _ _ fun y ↦ ?_
  rw [pow_apply_equiv_of_isAutomorphism P ξ hξ t x y, hπ y]

/-- For a transitive Markov chain whose stationary distribution is invariant under chain
automorphisms, the worst-case total-variation distance equals the distance from any fixed
starting state $x_0$. -/
theorem maxTvDist_eq_tvDistVec_of_isTransitive [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (hTrans : IsTransitive P)
    (hπ : ∀ ξ : S ≃ S, (∀ z w : S, P z w = P (ξ z) (ξ w)) → ∀ z : S, π (ξ z) = π z)
    (t : ℕ) (x₀ : S) :
    P.maxTvDist π t = tvDistVec ((P ^ t) x₀) π := by
  have : Nonempty S := ⟨x₀⟩
  rw [maxTvDist_eq_sup']
  refine le_antisymm (sup'_le _ _ fun x _ ↦ ?_)
    (le_sup' (fun x : S ↦ tvDistVec ((P ^ t) x) π) (mem_univ x₀))
  obtain ⟨ξ, hξx, hξP⟩ := hTrans x₀ x
  rw [← hξx, ← tvDistVec_row_pow_eq_of_isAutomorphism P π ξ hξP (hπ ξ hξP) t x₀]

section Lumpability

variable {SHat : Type*} [Fintype SHat] [DecidableEq SHat]

private lemma pi_single_one_vecMul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (x : α) :
    Pi.single x (1 : ℝ) ᵥ* M = M x := by
  ext y; simp [_root_.Matrix.vecMul, dotProduct, Pi.single_apply]

/-- One-step lumping identity pushes forward $t$-step row distributions to $t$-step rows of the
lumped transition matrix: `lumpedDist ((P ^ t) x) φ = (PHat ^ t) (φ x)`. -/
theorem lumpedDist_pow_row_eq [DecidableEq S] (P : Matrix S S ℝ) (PHat : Matrix SHat SHat ℝ)
    (φ : S → SHat)
    (hlump : ∀ (x : S) (b : SHat),
      (∑ y ∈ univ.filter (fun y ↦ φ y = b), P x y) = PHat (φ x) b)
    (t : ℕ) (x : S) :
    lumpedDist ((P ^ t) x) φ = (PHat ^ t) (φ x) := by
  have hI : P * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * PHat := by
    ext y b; rw [mul_detKernel_apply, detKernel_mul_apply, hlump]
  have hpow : P ^ t * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * PHat ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, _root_.Matrix.mul_assoc, hI, ← _root_.Matrix.mul_assoc, ih,
        _root_.Matrix.mul_assoc, ← pow_succ]
  ext b
  have hrow := congr_fun (congr_fun hpow x) b
  rwa [mul_detKernel_apply, detKernel_mul_apply, ← lumpedDist_apply] at hrow

/-- Under strong lumping onto `PHat`, the worst-case total-variation distance of the lumped chain
is at most that of the ambient chain. -/
theorem maxTvDist_lumped_le [DecidableEq S] (P : Matrix S S ℝ) (PHat : Matrix SHat SHat ℝ)
    (π : S → ℝ) (φ : S → SHat)
    (hlump : ∀ (x : S) (b : SHat),
      (∑ y ∈ univ.filter (fun y ↦ φ y = b), P x y) = PHat (φ x) b)
    (hsurj : Function.Surjective φ) (t : ℕ) :
    PHat.maxTvDist (lumpedDist π φ) t ≤ P.maxTvDist π t := by
  by_cases hE : IsEmpty SHat
  · have : IsEmpty S := Function.isEmpty φ
    simp [maxTvDist_def]
  · have : Nonempty SHat := not_isEmpty_iff.mp hE
    rw [maxTvDist_eq_sup']
    refine sup'_le _ _ fun a _ ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj a
    rw [← lumpedDist_pow_row_eq P PHat φ hlump t x]
    have hle := tvDistVec_vecMul_pow_le_maxTvDist P π t (isProbDist_pi_single x)
    rw [pi_single_one_vecMul] at hle
    exact (tvDistVec_lumpedDist_le ((P ^ t) x) π φ).trans hle

/-- Exact preservation of worst-case total-variation distance under a transitive, fiber-transitive
strong lumping onto `PHat`. -/
theorem maxTvDist_eq_maxTvDist_lumped [DecidableEq S] (P : Matrix S S ℝ)
    (PHat : Matrix SHat SHat ℝ) (π : S → ℝ) (φ : S → SHat) (x₀ : S)
    (hTrans : IsTransitive P)
    (hStab : ∀ u v : S, φ u = φ v →
      ∃ ξ : S ≃ S, ξ x₀ = x₀ ∧ ξ u = v ∧ ∀ z w : S, P z w = P (ξ z) (ξ w))
    (hπ : ∀ ξ : S ≃ S, (∀ z w : S, P z w = P (ξ z) (ξ w)) → ∀ z : S, π (ξ z) = π z)
    (hlump : ∀ (x : S) (b : SHat),
      (∑ y ∈ univ.filter (fun y ↦ φ y = b), P x y) = PHat (φ x) b)
    (hsurj : Function.Surjective φ) (t : ℕ) :
    P.maxTvDist π t = PHat.maxTvDist (lumpedDist π φ) t := by
  refine le_antisymm ?_ (maxTvDist_lumped_le P PHat π φ hlump hsurj t)
  rw [maxTvDist_eq_tvDistVec_of_isTransitive P π hTrans hπ t x₀]
  have hrow_const : ∀ u v : S, φ u = φ v → (P ^ t) x₀ u = (P ^ t) x₀ v := by
    intro u v huv
    obtain ⟨ξ, hx₀, huv', hξP⟩ := hStab u v huv
    calc
      (P ^ t) x₀ u = (P ^ t) (ξ x₀) (ξ u) := pow_apply_equiv_of_isAutomorphism P ξ hξP t x₀ u
      _ = (P ^ t) x₀ v := by rw [hx₀, huv']
  have hπ_const : ∀ u v : S, φ u = φ v → π u = π v := by
    intro u v huv
    obtain ⟨ξ, _, huv', hξP⟩ := hStab u v huv
    calc
      π u = π (ξ u) := (hπ ξ hξP u).symm
      _ = π v := by rw [huv']
  rw [tvDistVec_eq_tvDistVec_lumpedDist_of_fiberConst hrow_const hπ_const,
    lumpedDist_pow_row_eq P PHat φ hlump t x₀, ← pi_single_one_vecMul (PHat ^ t) (φ x₀)]
  exact tvDistVec_vecMul_pow_le_maxTvDist PHat (lumpedDist π φ) t
    (isProbDist_pi_single (φ x₀))

/-- Exact preservation of mixing times $t_{\mathrm{mix}}(\varepsilon)$ under a transitive,
fiber-transitive strong lumping onto `PHat`. -/
theorem mixingTime_eq_mixingTime_lumped [DecidableEq S] (P : Matrix S S ℝ)
    (PHat : Matrix SHat SHat ℝ) (π : S → ℝ) (φ : S → SHat) (x₀ : S)
    (hTrans : IsTransitive P)
    (hStab : ∀ u v : S, φ u = φ v →
      ∃ ξ : S ≃ S, ξ x₀ = x₀ ∧ ξ u = v ∧ ∀ z w : S, P z w = P (ξ z) (ξ w))
    (hπ : ∀ ξ : S ≃ S, (∀ z w : S, P z w = P (ξ z) (ξ w)) → ∀ z : S, π (ξ z) = π z)
    (hlump : ∀ (x : S) (b : SHat),
      (∑ y ∈ univ.filter (fun y ↦ φ y = b), P x y) = PHat (φ x) b)
    (hsurj : Function.Surjective φ) (ε : ℝ) :
    P.mixingTime π ε = PHat.mixingTime (lumpedDist π φ) ε := by
  simp_rw [mixingTime_def,
    maxTvDist_eq_maxTvDist_lumped P PHat π φ x₀ hTrans hStab hπ hlump hsurj]

/-- Contraction of worst-case total-variation distance for `ProbabilityTheory.lumpedMatrix` under
`ProbabilityTheory.IsStronglyLumpable`. -/
theorem maxTvDist_lumpedMatrix_le [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) (φ : S → SHat)
    (hL : IsStronglyLumpable P φ) (hsurj : Function.Surjective φ) (t : ℕ) :
    (lumpedMatrix P φ hsurj).maxTvDist (lumpedDist π φ) t ≤ P.maxTvDist π t :=
  maxTvDist_lumped_le P (lumpedMatrix P φ hsurj) π φ
    (fun x b ↦ (lumpedMatrix_apply_map hL hsurj x b).symm) hsurj t

/-- Exact preservation of worst-case total-variation distance for `ProbabilityTheory.lumpedMatrix`
under a transitive, fiber-stabilizing strongly lumpable chain. -/
theorem maxTvDist_eq_maxTvDist_lumpedMatrix [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (φ : S → SHat) (x₀ : S) (hTrans : IsTransitive P)
    (hStab : ∀ u v : S, φ u = φ v →
      ∃ ξ : S ≃ S, ξ x₀ = x₀ ∧ ξ u = v ∧ ∀ z w : S, P z w = P (ξ z) (ξ w))
    (hπ : ∀ ξ : S ≃ S, (∀ z w : S, P z w = P (ξ z) (ξ w)) → ∀ z : S, π (ξ z) = π z)
    (hL : IsStronglyLumpable P φ) (hsurj : Function.Surjective φ) (t : ℕ) :
    P.maxTvDist π t = (lumpedMatrix P φ hsurj).maxTvDist (lumpedDist π φ) t :=
  maxTvDist_eq_maxTvDist_lumped P (lumpedMatrix P φ hsurj) π φ x₀ hTrans hStab hπ
    (fun x b ↦ (lumpedMatrix_apply_map hL hsurj x b).symm) hsurj t

/-- Exact mixing-time preservation for `ProbabilityTheory.lumpedMatrix` under a transitive,
fiber-stabilizing strongly lumpable chain. -/
theorem mixingTime_eq_mixingTime_lumpedMatrix [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (φ : S → SHat) (x₀ : S) (hTrans : IsTransitive P)
    (hStab : ∀ u v : S, φ u = φ v →
      ∃ ξ : S ≃ S, ξ x₀ = x₀ ∧ ξ u = v ∧ ∀ z w : S, P z w = P (ξ z) (ξ w))
    (hπ : ∀ ξ : S ≃ S, (∀ z w : S, P z w = P (ξ z) (ξ w)) → ∀ z : S, π (ξ z) = π z)
    (hL : IsStronglyLumpable P φ) (hsurj : Function.Surjective φ) (ε : ℝ) :
    P.mixingTime π ε = (lumpedMatrix P φ hsurj).mixingTime (lumpedDist π φ) ε :=
  mixingTime_eq_mixingTime_lumped P (lumpedMatrix P φ hsurj) π φ x₀ hTrans hStab hπ
    (fun x b ↦ (lumpedMatrix_apply_map hL hsurj x b).symm) hsurj ε

end Lumpability

end TransitivityAndLumping

section ExamplesAndSharpness

private noncomputable def cycleFour : Matrix (Fin 4) (Fin 4) ℝ :=
  _root_.Matrix.of fun i j : Fin 4 ↦ if j = i + 1 ∨ i = j + 1 then (1 / 2 : ℝ) else 0

private def cycleFourShift (k : Fin 4) : Equiv.Perm (Fin 4) where
  toFun i := i + k
  invFun i := i - k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k

private lemma cycleFour_isStochasticMatrix : IsStochasticMatrix cycleFour := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [cycleFour]; split_ifs <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_four, cycleFour]

private lemma cycleFour_isTransitive : IsTransitive cycleFour := by
  intro x y
  refine ⟨cycleFourShift (y - x), ?_, fun z w ↦ ?_⟩
  · dsimp [cycleFourShift]; exact add_sub_cancel x y
  · dsimp [cycleFour, cycleFourShift]
    have h1 : w + (y - x) = z + (y - x) + 1 ↔ w = z + 1 := by
      rw [add_right_comm z (y - x) 1, add_right_cancel_iff]
    have h2 : z + (y - x) = w + (y - x) + 1 ↔ z = w + 1 := by
      rw [add_right_comm w (y - x) 1, add_right_cancel_iff]
    simp [h1, h2]

private lemma cycleFour_swap13_preserves (z w : Fin 4) :
    cycleFour z w = cycleFour (Equiv.swap (1 : Fin 4) 3 z) (Equiv.swap (1 : Fin 4) 3 w) := by
  fin_cases z <;> fin_cases w <;> norm_num [cycleFour, Equiv.swap_apply_def]

-- Positive realization: the nearest-neighbor walk on `ℤ/4ℤ` is transitive and strongly lumpable
-- onto distance shells `{0, {1, 3}, 2} ≃ Fin 3`, preserving both `maxTvDist` and `mixingTime`.
example :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (π : Fin 4 → ℝ) (φ : Fin 4 → Fin 3)
      (hsurj : Function.Surjective φ),
      IsStochasticMatrix P ∧ IsTransitive P ∧ IsProbDist π ∧ IsStronglyLumpable P φ ∧
      (∀ t : ℕ, P.maxTvDist π t = (lumpedMatrix P φ hsurj).maxTvDist (lumpedDist π φ) t) ∧
      (∀ ε : ℝ, P.mixingTime π ε = (lumpedMatrix P φ hsurj).mixingTime (lumpedDist π φ) ε) := by
  let π : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let φ : Fin 4 → Fin 3 := fun i ↦
    if i = 0 then 0 else if i = 2 then 2 else 1
  have hsurj : Function.Surjective φ := by
    intro b
    fin_cases b
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hL : IsStronglyLumpable cycleFour φ := by
    intro s₁ s₂ hs y
    fin_cases s₁ <;> fin_cases s₂ <;> simp [φ] at hs <;> fin_cases y <;>
      norm_num [Fin.sum_univ_four, Finset.sum_filter, φ, cycleFour]
  have hStab :
      ∀ u v : Fin 4, φ u = φ v →
        ∃ ξ : Fin 4 ≃ Fin 4,
          ξ 0 = 0 ∧ ξ u = v ∧ ∀ z w : Fin 4, cycleFour z w = cycleFour (ξ z) (ξ w) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [φ] at huv <;>
      first
      | exact ⟨Equiv.refl _, rfl, rfl, fun _ _ ↦ rfl⟩
      | exact ⟨Equiv.swap 1 3, by decide, by decide, cycleFour_swap13_preserves⟩
  refine ⟨cycleFour, π, φ, hsurj, cycleFour_isStochasticMatrix, cycleFour_isTransitive,
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_four, π]⟩, hL,
    fun t ↦ maxTvDist_eq_maxTvDist_lumpedMatrix cycleFour π φ 0 cycleFour_isTransitive hStab
      (fun _ _ _ ↦ rfl) hL hsurj t,
    fun ε ↦ mixingTime_eq_mixingTime_lumpedMatrix cycleFour π φ 0 cycleFour_isTransitive hStab
      (fun _ _ _ ↦ rfl) hL hsurj ε⟩

/-- Negative counterexample: without transitivity (`PaperLib.Matrix.IsTransitive`), the worst-case
TV distance `P.maxTvDist π 1` can strictly exceed the distance `tvDistVec ((P ^ 1) 0) π` from
state `0`. -/
theorem exists_non_transitive_tvDist_gap :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
      ¬ IsTransitive P ∧ tvDistVec ((P ^ 1) 0) π < P.maxTvDist π 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else 0) else 1 / 2
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hStoch : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> norm_num [Fin.sum_univ_two, P]
  have hProb : IsProbDist π :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [π], by norm_num [Fin.sum_univ_two, π]⟩
  have hStat : IsStationaryMeasure P π := by
    ext j; fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two, P, π]
  have hNotTrans : ¬ IsTransitive P := by
    intro hT
    obtain ⟨ξ, hξ0, hξP⟩ := hT 0 1
    have h01 := hξP 0 (ξ.symm 0)
    have heq : P (ξ 0) (ξ (ξ.symm 0)) = P 1 0 := by simp [hξ0]
    have hdiff : P 0 (ξ.symm 0) = 1 ∨ P 0 (ξ.symm 0) = 0 := by
      dsimp [P]; split_ifs <;> simp
    have hhalf : P 1 0 = 1 / 2 := by norm_num [P]
    rw [heq, hhalf] at h01
    rcases hdiff with h | h <;> linarith
  have htv0 : tvDistVec ((P ^ 1) 0) π = 0 := by
    have hrow : (P ^ 1) 0 = π := by
      ext j; fin_cases j <;> norm_num [pow_one, P, π]
    rw [hrow, tvDistVec_self]
  have htv1 : tvDistVec ((P ^ 1) 1) π = 1 / 2 := by
    norm_num [pow_one, tvDistVec_apply, Fin.sum_univ_two, P, π]
  have hmax : P.maxTvDist π 1 = 1 / 2 := by
    rw [maxTvDist_eq_sup']
    have hle : univ.sup' univ_nonempty (fun x : Fin 2 ↦ tvDistVec ((P ^ 1) x) π) ≤ 1 / 2 := by
      refine sup'_le _ _ fun x _ ↦ ?_
      fin_cases x <;> [exact htv0.le.trans (by norm_num); exact htv1.le]
    have hge : 1 / 2 ≤ univ.sup' univ_nonempty (fun x : Fin 2 ↦ tvDistVec ((P ^ 1) x) π) :=
      htv1 ▸ le_sup' (fun x : Fin 2 ↦ tvDistVec ((P ^ 1) x) π) (mem_univ 1)
    exact le_antisymm hle hge
  exact ⟨P, π, hStoch, hProb, hStat, hNotTrans, by linarith⟩

/-- Sharpness counterexample for the fiber-stabilizer hypothesis in
`PaperLib.Matrix.maxTvDist_eq_maxTvDist_lumpedMatrix`: folding `cycleFour` by `{0, 1} ↦ 0`,
`{2, 3} ↦ 1` is transitive, stationary and automorphism-invariant for uniform `π`, and strongly
lumpable onto `Fin 2`, yet fails fiber-stabilizer transitivity and strictly decreases `maxTvDist`
at step `1` (`0 < 1/2`). -/
theorem not_maxTvDist_eq_lumped_without_fiber_stab :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (π : Fin 4 → ℝ) (φ : Fin 4 → Fin 2)
      (hsurj : Function.Surjective φ),
      IsStochasticMatrix P ∧ IsTransitive P ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
      (∀ ξ : Fin 4 ≃ Fin 4, (∀ z w : Fin 4, P z w = P (ξ z) (ξ w)) → ∀ z : Fin 4, π (ξ z) = π z) ∧
      IsStronglyLumpable P φ ∧
      (¬ ∃ x₀ : Fin 4, ∀ u v : Fin 4, φ u = φ v →
        ∃ ξ : Fin 4 ≃ Fin 4, ξ x₀ = x₀ ∧ ξ u = v ∧ ∀ z w : Fin 4, P z w = P (ξ z) (ξ w)) ∧
      (lumpedMatrix P φ hsurj).maxTvDist (lumpedDist π φ) 1 < P.maxTvDist π 1 := by
  let π : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let φ : Fin 4 → Fin 2 := fun i ↦ if i = 0 ∨ i = 1 then 0 else 1
  have hsurj : Function.Surjective φ := by
    intro b; fin_cases b
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hStat : IsStationaryMeasure cycleFour π := by
    ext j; fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_four, cycleFour, π]
  have hL : IsStronglyLumpable cycleFour φ := by
    intro s₁ s₂ hs y
    fin_cases s₁ <;> fin_cases s₂ <;> simp [φ] at hs <;> fin_cases y <;>
      norm_num [Fin.sum_univ_four, Finset.sum_filter, φ, cycleFour]
  have hlump_entry : ∀ a b : Fin 2, lumpedMatrix cycleFour φ hsurj a b = 1 / 2 := by
    intro a b
    have hs := lumpedMatrix_apply_map hL hsurj (if a = 0 then 0 else 2) b
    have hmap : φ (if a = 0 then 0 else 2) = a := by fin_cases a <;> decide
    rw [hmap] at hs
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_four, Finset.sum_filter, φ, cycleFour] at hs <;> exact hs
  have hpi_lump : ∀ b : Fin 2, lumpedDist π φ b = 1 / 2 := fun b ↦ by
    fin_cases b <;> rw [lumpedDist_apply, Finset.sum_filter, Fin.sum_univ_four] <;>
      norm_num [φ, π]
  have hhat_zero : (lumpedMatrix cycleFour φ hsurj).maxTvDist (lumpedDist π φ) 1 = 0 := by
    rw [maxTvDist_eq_sup']
    refine le_antisymm (sup'_le _ _ fun a _ ↦ ?_) (by
      have h0 : 0 ≤ tvDistVec (((lumpedMatrix cycleFour φ hsurj) ^ 1) 0) (lumpedDist π φ) :=
        tvDistVec_nonneg _ _
      exact h0.trans (le_sup' (fun x : Fin 2 ↦
        tvDistVec (((lumpedMatrix cycleFour φ hsurj) ^ 1) x) (lumpedDist π φ)) (mem_univ 0)))
    have hrow : ((lumpedMatrix cycleFour φ hsurj) ^ 1) a = lumpedDist π φ := by
      ext b
      rw [pow_one, hlump_entry a b, hpi_lump b]
    rw [hrow, tvDistVec_self]
  have hp_pos : (1 / 2 : ℝ) ≤ cycleFour.maxTvDist π 1 := by
    have hrow0 : tvDistVec ((cycleFour ^ 1) 0) π = 1 / 2 := by
      norm_num [pow_one, tvDistVec_apply, Fin.sum_univ_four, cycleFour, π]
    rw [maxTvDist_eq_sup']
    exact hrow0 ▸ le_sup' (fun x : Fin 4 ↦ tvDistVec ((cycleFour ^ 1) x) π) (mem_univ 0)
  have hNotStab : ¬ ∃ x₀ : Fin 4, ∀ u v : Fin 4, φ u = φ v →
      ∃ ξ : Fin 4 ≃ Fin 4, ξ x₀ = x₀ ∧ ξ u = v ∧
        ∀ z w : Fin 4, cycleFour z w = cycleFour (ξ z) (ξ w) := by
    rintro ⟨x₀, hStab⟩
    have heq := maxTvDist_eq_maxTvDist_lumpedMatrix cycleFour π φ x₀
      cycleFour_isTransitive hStab (fun _ _ _ ↦ rfl) hL hsurj 1
    linarith
  exact ⟨cycleFour, π, φ, hsurj, cycleFour_isStochasticMatrix, cycleFour_isTransitive,
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_four, π]⟩, hStat,
    fun _ _ _ ↦ rfl, hL, hNotStab, by linarith⟩

end ExamplesAndSharpness

end PaperLib.Matrix
