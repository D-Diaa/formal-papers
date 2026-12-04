module

public import PaperLib.Algebra.ClusterScattering.MutationHom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pullback Construction for Mutation of the Canonical Scattering Diagram

We define the mutated chamber evaluation `mutatedEval` by pulling back chambers along the
piecewise-linear dual maps `mutDualNegQ` / `mutDualPosQ` and transporting group elements via
`mutGroupNeg` / `mutGroupPos`, together with wall-perturbation and sub-chamber independence lemmas.

## Main declarations

- `TauCeti.weightedDotQ_toRatVec`, `TauCeti.exists_inChamber_of_chamber`,
  `TauCeti.chamberPath_start_inCone`: chamber interior and cone-path helpers.
- `TauCeti.dotQ_single_mutDualNegQ`, `TauCeti.dotQ_single_mutDualPosQ`,
  `TauCeti.mutDualNegQ_eq_self_of_zero`, `TauCeti.mutDualPosQ_eq_self_of_zero`,
  `TauCeti.mutDualNegQ_neg`, `TauCeti.mutDualPosQ_neg`,
  `TauCeti.weightedDotQ_mutPrimalNeg_nat`, `TauCeti.weightedDotQ_mutPrimalPos_nat`,
  `TauCeti.mutPrimalNeg_rat_ne_zero`, `TauCeti.mutPrimalPos_rat_ne_zero`,
  `TauCeti.not_boundedNegPred_single`, `TauCeti.not_boundedPosPred_single`,
  `TauCeti.exists_ne_coord_pos_of_isPrimVec_ne_single`, `TauCeti.toRatVec_ne_smul_of_prim`,
  `TauCeti.mutPrimalNeg_rat_ne_smul`, `TauCeti.mutPrimalPos_rat_ne_smul`: linear, primal/dual,
  and non-collinearity helpers for mutation pullbacks.
- `TauCeti.exists_wall_point_avoiding`, `TauCeti.exists_wall_point_avoiding_pos`,
  `TauCeti.exists_wall_straddle`: rational wall-perturbation and wall-straddling lemmas.
- `TauCeti.mutDualNegQ_neg_pStarQ`, `TauCeti.mutDualPosQ_neg_pStarQ`,
  `TauCeti.boundedNegPred_single_of_nonpos`, `TauCeti.boundedPosPred_single_of_nonneg`,
  `TauCeti.mutGroupNeg_initWallElem`, `TauCeti.mutGroupPos_initWallElem`: incoming-ray and
  initial-wall transport under `mutDualNegQ` / `mutDualPosQ` and `mutGroupNeg` / `mutGroupPos`.
- `TauCeti.exists_pullback_neg`, `TauCeti.exists_pullback_pos`,
  `TauCeti.pullback_neg_sign_ek`, `TauCeti.pullback_pos_sign_ek`,
  `TauCeti.canonicalDiagram_wall_eq_one_of_not_boundedNeg_symm`,
  `TauCeti.canonicalDiagram_wall_eq_one_of_not_boundedPos_symm`: generic pullback representatives
  and symmetric vanishing of non-bounded walls.
- `TauCeti.mutatedEval`, `TauCeti.mutatedEval_eq_neg`, `TauCeti.mutatedEval_eq_pos`:
  representative-independent pullback chamber evaluation `mutatedEval` on both half-spaces of
  `e_k^⊥`.
-/

namespace TauCeti

section MutationPullbackSection

/-! ### 1. Linear, Dual, Primal, and Wall-Perturbation Helpers -/

public section

/-- The rational weighted pairing with `toRatVec a` agrees with `dotQ d a`. -/
@[simp] theorem weightedDotQ_toRatVec {I : Type*} [Fintype I]
    (d : I → ℤ) (a : I → ℕ) (q : I → ℚ) :
    weightedDotQ d (toRatVec a) q = dotQ d a q := rfl

/-- Every chamber of `(A, d)` contains a rational interior point satisfying `InChamber`. -/
theorem exists_inChamber_of_chamber {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} (σ : Chamber A d) : ∃ q : I → ℚ, InChamber A d σ q := by
  obtain ⟨q, hq_ne, hq_sign⟩ := σ.realizable
  refine ⟨q, fun a ha ↦ ?_⟩
  have hs := hq_sign a
  simp only [ha, ↓reduceIte] at hs
  rw [hs]
  by_cases hpos : 0 < dotQ d a q
  · simp [hpos]
  · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_le_of_ne (not_lt.mp hpos) (hq_ne a ha)

/-- The starting chamber of a `ChamberPath` inside a cone `C` lies in `C`. -/
theorem chamberPath_start_inCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} {C : Finset (I → ℚ)} {τ₁ τ₂ : Chamber A d}
    (p : ChamberPath A d C τ₁ τ₂) : InCone A d C τ₁ := by
  cases p with
  | nil _ h => exact h
  | cons h _ _ => exact h

end

/-- Applying `mutDualNegQ B₀ k` negates the weighted pairing against the coordinate vector `e_k`. -/
@[simp] public theorem dotQ_single_mutDualNegQ {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (k : I) (q : I → ℚ) :
    dotQ d (Pi.single k 1) (mutDualNegQ B₀ k q) = -dotQ d (Pi.single k 1) q := by
  rw [dotQ_single, dotQ_single, mutDualNegQ_apply]; simp

/-- Applying `mutDualPosQ B₀ k` negates the weighted pairing against the coordinate vector `e_k`. -/
@[simp] public theorem dotQ_single_mutDualPosQ {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (k : I) (q : I → ℚ) :
    dotQ d (Pi.single k 1) (mutDualPosQ B₀ k q) = -dotQ d (Pi.single k 1) q := by
  rw [dotQ_single, dotQ_single, mutDualPosQ_apply]; simp

/-- `mutDualNegQ B₀ k` fixes every rational vector whose `k`-th coordinate is zero. -/
public theorem mutDualNegQ_eq_self_of_zero {I : Type*} [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) {q : I → ℚ} (hq : q k = 0) :
    mutDualNegQ B₀ k q = q := by
  ext j; by_cases hj : j = k <;> simp [hj, hq]

/-- `mutDualPosQ B₀ k` fixes every rational vector whose `k`-th coordinate is zero. -/
public theorem mutDualPosQ_eq_self_of_zero {I : Type*} [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) {q : I → ℚ} (hq : q k = 0) :
    mutDualPosQ B₀ k q = q := by
  ext j; by_cases hj : j = k <;> simp [hj, hq]

/-- `mutDualNegQ B₀ k` commutes with negation. -/
@[simp] public theorem mutDualNegQ_neg {I : Type*} [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (q : I → ℚ) :
    mutDualNegQ B₀ k (-q) = -mutDualNegQ B₀ k q := by
  simpa using mutDualNegQ_smul B₀ k (-1) q

/-- `mutDualPosQ B₀ k` commutes with negation. -/
@[simp] public theorem mutDualPosQ_neg {I : Type*} [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (q : I → ℚ) :
    mutDualPosQ B₀ k (-q) = -mutDualPosQ B₀ k q := by
  simpa using mutDualPosQ_smul B₀ k (-1) q

/-- Adjointness of `mutPrimalNeg B₀ k` and `mutDualNegQ B₀ k` on natural-number vectors for a
`d`-skew-symmetrizable matrix `B₀`. -/
public theorem weightedDotQ_mutPrimalNeg_nat {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I)
    (a : I → ℕ) (q : I → ℚ) :
    weightedDotQ d (fun i ↦ (mutPrimalNeg B₀ k (toIntVec a) i : ℚ)) q =
      dotQ d a (mutDualNegQ B₀ k q) := by
  rw [weightedDotQ_mutPrimalNeg hB₀, ← weightedDotQ_toRatVec]
  congr 1

/-- Adjointness of `mutPrimalPos B₀ k` and `mutDualPosQ B₀ k` on natural-number vectors for a
`d`-skew-symmetrizable matrix `B₀`. -/
public theorem weightedDotQ_mutPrimalPos_nat {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I)
    (a : I → ℕ) (q : I → ℚ) :
    weightedDotQ d (fun i ↦ (mutPrimalPos B₀ k (toIntVec a) i : ℚ)) q =
      dotQ d a (mutDualPosQ B₀ k q) := by
  rw [weightedDotQ_mutPrimalPos hB₀, ← weightedDotQ_toRatVec]
  congr 1

/-- If `B₀ k k = 0` and `a ≠ 0`, then the rational image of `mutPrimalNeg B₀ k (toIntVec a)` is
nonzero. -/
public theorem mutPrimalNeg_rat_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {a : I → ℕ} (ha : a ≠ 0) :
    (fun i ↦ (mutPrimalNeg B₀ k (toIntVec a) i : ℚ)) ≠ 0 := by
  intro h0
  have hZ : mutPrimalNeg B₀ k (toIntVec a) = 0 := by
    ext i; exact Int.cast_eq_zero.mp (congr_fun h0 i)
  have hinv := congrArg (mutPrimalNeg B₀ k) hZ
  rw [mutPrimalNeg_involutive hkk, mutPrimalNeg_zero] at hinv
  apply ha; ext i
  have hi := congr_fun hinv i
  simp only [toIntVec_apply, Pi.zero_apply, Int.natCast_eq_zero] at hi
  exact hi

/-- If `B₀ k k = 0` and `a ≠ 0`, then the rational image of `mutPrimalPos B₀ k (toIntVec a)` is
nonzero. -/
public theorem mutPrimalPos_rat_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) {a : I → ℕ} (ha : a ≠ 0) :
    (fun i ↦ (mutPrimalPos B₀ k (toIntVec a) i : ℚ)) ≠ 0 := by
  intro h0
  have hZ : mutPrimalPos B₀ k (toIntVec a) = 0 := by
    ext i; exact Int.cast_eq_zero.mp (congr_fun h0 i)
  have hinv := congrArg (mutPrimalPos B₀ k) hZ
  rw [mutPrimalPos_involutive hkk, mutPrimalPos_zero] at hinv
  apply ha; ext i
  have hi := congr_fun hinv i
  simp only [toIntVec_apply, Pi.zero_apply, Int.natCast_eq_zero] at hi
  exact hi

/-- When `B₀ k k = 0`, the coordinate vector `e_k` does not satisfy `boundedNegPred B₀ k`. -/
public theorem not_boundedNegPred_single {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) :
    ¬ boundedNegPred B₀ k (Pi.single k 1) := by
  rw [boundedNegPred_iff_mutPrimalNeg_nonneg, toIntVec_single, mutPrimalNeg_apply]
  simp only [↓reduceIte, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, hkk, posPart_zero]
  decide

/-- When `B₀ k k = 0`, the coordinate vector `e_k` does not satisfy `boundedPosPred B₀ k`. -/
public theorem not_boundedPosPred_single {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) :
    ¬ boundedPosPred B₀ k (Pi.single k 1) := by
  rw [boundedPosPred_iff_mutPrimalPos_nonneg, toIntVec_single, mutPrimalPos_apply]
  simp only [↓reduceIte, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, hkk, negPart_zero]
  decide

/-- Any primitive vector `a ≠ e_k` has a strictly positive entry at some index `j ≠ k`. -/
public theorem exists_ne_coord_pos_of_isPrimVec_ne_single {I : Type*} [Fintype I] [DecidableEq I]
    {a : I → ℕ} (ha : IsPrimVec a) {k : I} (hne : a ≠ Pi.single k 1) :
    ∃ j : I, j ≠ k ∧ 0 < a j := by
  by_contra hall; push Not at hall
  have hzero : ∀ j, j ≠ k → a j = 0 := fun j hj ↦ Nat.eq_zero_of_le_zero (hall j hj)
  have hak : a = a k • (Pi.single k 1 : I → ℕ) := by
    ext j; by_cases hj : j = k
    · rw [hj]; simp
    · simp [hj, hzero j hj]
  have hgcd : Finset.univ.gcd a = a k := by
    have h1 : a k ∣ Finset.univ.gcd a := Finset.dvd_gcd fun j _ ↦ by
      by_cases hj : j = k
      · rw [hj]
      · rw [hzero j hj]; exact dvd_zero _
    have h2 : Finset.univ.gcd a ∣ a k := Finset.gcd_dvd (Finset.mem_univ k)
    exact Nat.dvd_antisymm h2 h1
  have hk1 : a k = 1 := by rw [← hgcd]; exact ha.2
  rw [hk1, one_smul] at hak
  exact hne hak

/-- Distinct primitive vectors have non-collinear images under `toRatVec`. -/
public theorem toRatVec_ne_smul_of_prim {I : Type*} [Fintype I]
    {a₀ b : I → ℕ} (ha₀ : IsPrimVec a₀) (hb : IsPrimVec b) (hne : b ≠ a₀) (c : ℚ) :
    toRatVec b ≠ c • toRatVec a₀ := by
  intro hc
  have hcomb : (1 : ℚ) • toRatVec b + (-c) • toRatVec a₀ = 0 := by
    rw [hc]; ext i; simp
  exact primVec_linear_comb_ne_zero hb ha₀ hne (Or.inl one_ne_zero) hcomb

/-- Non-collinearity of `mutPrimalNeg B₀ k (toIntVec a)` with `toRatVec a'` for primitive
vectors `a' ≠ e_k` and `a` with `a ≠ natMutNeg B₀ k a'` whenever `boundedNegPred B₀ k a'`. -/
public theorem mutPrimalNeg_rat_ne_smul {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0)
    {a' a : I → ℕ} (ha' : IsPrimVec a') (hne : a' ≠ Pi.single k 1) (ha : IsPrimVec a)
    (hdiff : boundedNegPred B₀ k a' → a ≠ natMutNeg B₀ k a') (c : ℚ) :
    (fun i ↦ (mutPrimalNeg B₀ k (toIntVec a) i : ℚ)) ≠ c • toRatVec a' := by
  intro heq
  obtain ⟨j, hjk, haj⟩ := exists_ne_coord_pos_of_isPrimVec_ne_single ha' hne
  have hc_nonneg : 0 ≤ c := by
    have hj := congr_fun heq j
    simp only [mutPrimalNeg_apply, hjk, ↓reduceIte, toIntVec_apply, Int.cast_natCast,
      Pi.smul_apply, toRatVec_apply, smul_eq_mul] at hj
    have hajQ : (0 : ℚ) < (a' j : ℚ) := by exact_mod_cast haj
    have haQ : (0 : ℚ) ≤ (a j : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_smul] at heq; exact mutPrimalNeg_rat_ne_zero hkk ha.1 heq
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg hc_ne.symm
  have hcoord : ∀ i, (a i : ℚ) = c * (mutPrimalNeg B₀ k (toIntVec a') i : ℚ) := by
    intro i
    have hinv := congr_fun (mutPrimalNeg_involutive hkk (toIntVec a)) i
    have hinvQ : (a i : ℚ) = (mutPrimalNeg B₀ k (mutPrimalNeg B₀ k (toIntVec a)) i : ℚ) := by
      have h1 : (mutPrimalNeg B₀ k (mutPrimalNeg B₀ k (toIntVec a)) i : ℚ) =
          ((toIntVec a i : ℤ) : ℚ) := by exact_mod_cast hinv
      rw [h1, toIntVec_apply]; simp
    rw [hinvQ]
    by_cases hi : i = k
    · rw [hi, mutPrimalNeg_apply]
      simp only [↓reduceIte, Int.cast_add, Int.cast_neg, Int.cast_sum, Int.cast_mul]
      have hk := congr_fun heq k
      simp only [Pi.smul_apply, toRatVec_apply, smul_eq_mul] at hk
      rw [hk]
      have hsum : ∑ r : I, (((B₀ k r)⁺ : ℤ) : ℚ) * (mutPrimalNeg B₀ k (toIntVec a) r : ℚ) =
          ∑ r : I, c * ((((B₀ k r)⁺ : ℤ) : ℚ) * (toIntVec a' r : ℚ)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr := congr_fun heq r
        simp only [Pi.smul_apply, toRatVec_apply, smul_eq_mul] at hr
        rw [hr, toIntVec_apply]; simp only [Int.cast_natCast]; ring
      rw [hsum, ← Finset.mul_sum, mutPrimalNeg_apply]
      simp only [↓reduceIte, Int.cast_add, Int.cast_neg, Int.cast_sum, Int.cast_mul,
        toIntVec_apply, Int.cast_natCast]
      ring
    · have hi' := congr_fun heq i
      simp only [mutPrimalNeg_apply, hi, ↓reduceIte, toIntVec_apply, Int.cast_natCast,
        Pi.smul_apply, toRatVec_apply, smul_eq_mul] at hi' ⊢
      exact hi'
  have hbnd : boundedNegPred B₀ k a' := by
    rw [boundedNegPred_iff_mutPrimalNeg_nonneg]
    have hk := hcoord k
    have hakQ : (0 : ℚ) ≤ (a k : ℚ) := Nat.cast_nonneg _
    have hnnQ : (0 : ℚ) ≤ (mutPrimalNeg B₀ k (toIntVec a') k : ℚ) := by nlinarith
    exact_mod_cast hnnQ
  have hcomb : (1 : ℚ) • toRatVec a + (-c) • toRatVec (natMutNeg B₀ k a') = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, toRatVec_apply, smul_eq_mul, one_mul, Pi.zero_apply]
    have hnat : ((natMutNeg B₀ k a' i : ℕ) : ℚ) = (mutPrimalNeg B₀ k (toIntVec a') i : ℚ) := by
      have hZ := congr_fun (toIntVec_natMutNeg hbnd) i
      rw [toIntVec_apply] at hZ; exact_mod_cast hZ
    rw [hnat, hcoord i]; ring
  exact primVec_linear_comb_ne_zero ha (natMutNeg_isPrimVec hkk hbnd ha') (hdiff hbnd)
    (Or.inl one_ne_zero) hcomb

/-- Non-collinearity of `mutPrimalPos B₀ k (toIntVec a)` with `toRatVec a'` for primitive
vectors `a' ≠ e_k` and `a` with `a ≠ natMutPos B₀ k a'` whenever `boundedPosPred B₀ k a'`. -/
public theorem mutPrimalPos_rat_ne_smul {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0)
    {a' a : I → ℕ} (ha' : IsPrimVec a') (hne : a' ≠ Pi.single k 1) (ha : IsPrimVec a)
    (hdiff : boundedPosPred B₀ k a' → a ≠ natMutPos B₀ k a') (c : ℚ) :
    (fun i ↦ (mutPrimalPos B₀ k (toIntVec a) i : ℚ)) ≠ c • toRatVec a' := by
  have hkk' : squareMatrixMutation B₀ k k k = 0 := by simp [hkk]
  have hdiff' : boundedNegPred (squareMatrixMutation B₀ k) k a' →
      a ≠ natMutNeg (squareMatrixMutation B₀ k) k a' := by
    intro hb
    have hb' : boundedPosPred B₀ k a' := (boundedNegPred_mutation B₀ k a').mp hb
    have hnat : natMutNeg (squareMatrixMutation B₀ k) k a' = natMutPos B₀ k a' := by
      ext i
      have h1 := congr_fun (toIntVec_natMutNeg hb) i
      have h2 := congr_fun (toIntVec_natMutPos hb') i
      rw [mutPrimalNeg_squareMatrixMutation] at h1
      rw [toIntVec_apply] at h1 h2
      exact_mod_cast h1.trans h2.symm
    rw [hnat]; exact hdiff hb'
  simpa [mutPrimalNeg_squareMatrixMutation] using
    mutPrimalNeg_rat_ne_smul hkk' ha' hne ha hdiff' c

private def kerDotSubmodule {I : Type*} [Fintype I] (d : I → ℤ) (a₀ : I → ℕ) :
    Submodule ℚ (I → ℚ) where
  carrier := {v | dotQ d a₀ v = 0}
  add_mem' {x y} hx hy := by
    change dotQ d a₀ (x + y) = 0; rw [dotQ_add_right, hx, hy, add_zero]
  zero_mem' := by change weightedDotQ d (toRatVec a₀) 0 = 0; simp
  smul_mem' c {x} hx := by
    change dotQ d a₀ (c • x) = 0; rw [dotQ_smul_right, hx, mul_zero]

private theorem exists_ker_dot_ne_zero_vec {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {a₀ : I → ℕ} (ha₀ : a₀ ≠ 0) {s : I → ℚ}
    (hs : ∀ c : ℚ, s ≠ c • toRatVec a₀) :
    ∃ u ∈ kerDotSubmodule d a₀, weightedDotQ d s u ≠ 0 := by
  set v₀ : I → ℚ := toRatVec a₀
  have hv₀_pos : 0 < weightedDotQ d v₀ v₀ := weightedDotQ_self_pos hd (toRatVec_ne_zero ha₀)
  set w : I → ℚ := (weightedDotQ d v₀ v₀) • s - (weightedDotQ d v₀ s) • v₀
  have hw0 : dotQ d a₀ w = 0 := by
    rw [← weightedDotQ_toRatVec]
    simp only [w, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
      weightedDotQ_smul_right]
    ring
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hs ((weightedDotQ d v₀ s) / (weightedDotQ d v₀ v₀))
    ext i
    have hi := congr_fun h0 i
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hne0 : weightedDotQ d v₀ v₀ ≠ 0 := hv₀_pos.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hne0]; linarith
  have hww_pos : 0 < weightedDotQ d w w := weightedDotQ_self_pos hd hw_ne
  have hww_eq : weightedDotQ d w w = weightedDotQ d v₀ v₀ * weightedDotQ d s w := by
    calc weightedDotQ d w w
        = weightedDotQ d v₀ v₀ * weightedDotQ d s w -
            weightedDotQ d v₀ s * weightedDotQ d v₀ w := by
          simp only [w, sub_eq_add_neg, weightedDotQ_add_left, weightedDotQ_neg_left,
            weightedDotQ_smul_left]
      _ = weightedDotQ d v₀ v₀ * weightedDotQ d s w := by
          have h0 : weightedDotQ d v₀ w = 0 := hw0
          rw [h0, mul_zero, sub_zero]
  refine ⟨w, hw0, fun hsw ↦ ?_⟩
  rw [hsw, mul_zero] at hww_eq; linarith

/-- Perturb a wall point `q₀ ∈ a₀^⊥` inside `a₀^⊥`, preserving strict signs on `P` and avoiding
all hyperplanes `t^⊥` for `t ∈ T` non-collinear with `toRatVec a₀`. -/
public theorem exists_wall_point_avoiding {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {a₀ : I → ℕ} (ha₀ : a₀ ≠ 0) {q₀ : I → ℚ} (hq₀ : dotQ d a₀ q₀ = 0)
    (P T : Finset (I → ℚ)) (hP : ∀ p ∈ P, weightedDotQ d p q₀ ≠ 0)
    (hT : ∀ t ∈ T, ∀ c : ℚ, t ≠ c • toRatVec a₀) :
    ∃ p₀ : I → ℚ, dotQ d a₀ p₀ = 0 ∧
      (∀ p ∈ P, (0 < weightedDotQ d p q₀ → 0 < weightedDotQ d p p₀) ∧
        (weightedDotQ d p q₀ < 0 → weightedDotQ d p p₀ < 0)) ∧
      (∀ t ∈ T, weightedDotQ d t p₀ ≠ 0) := by
  classical
  obtain ⟨v, hv_ker, hv_ne⟩ := exists_avoid_linear_subspace (d := d) (kerDotSubmodule d a₀) T
    (fun t ht ↦ exists_ker_dot_ne_zero_vec hd ha₀ (hT t ht))
  let U : Finset (I → ℚ) := P ∪ T.filter (fun t ↦ weightedDotQ d t q₀ ≠ 0)
  have hU : ∀ u ∈ U, 0 < |weightedDotQ d u q₀| := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with h | h
    · exact abs_pos.mpr (hP u h)
    · exact abs_pos.mpr (Finset.mem_filter.mp h).2
  obtain ⟨ε, hε, hbd⟩ := exists_small_pos_for_bounds U
    (fun u ↦ |weightedDotQ d u q₀|) (fun u ↦ weightedDotQ d u v) hU
  refine ⟨q₀ + ε • v, ?_, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
  · rw [dotQ_add_right, dotQ_smul_right, hq₀, hv_ker, mul_zero, add_zero]
  · have h1 := hbd p (Finset.mem_union_left _ hp)
    have hlt : |ε * weightedDotQ d p v| < |weightedDotQ d p q₀| := by
      rw [abs_mul, abs_of_pos hε]; exact h1
    have habs := abs_lt.mp hlt
    have hsum : weightedDotQ d p (q₀ + ε • v) = weightedDotQ d p q₀ + ε * weightedDotQ d p v := by
      rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    exact ⟨fun hpos ↦ by rw [abs_of_pos hpos] at habs; linarith,
      fun hneg ↦ by rw [abs_of_neg hneg] at habs; linarith⟩
  · have hsum : weightedDotQ d t (q₀ + ε • v) = weightedDotQ d t q₀ + ε * weightedDotQ d t v := by
      rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    by_cases h0 : weightedDotQ d t q₀ = 0
    · rw [hsum, h0, zero_add]; exact mul_ne_zero hε.ne' (hv_ne t ht)
    · have h1 := hbd t (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h0⟩))
      have hlt : |ε * weightedDotQ d t v| < |weightedDotQ d t q₀| := by
        rw [abs_mul, abs_of_pos hε]; exact h1
      have habs := abs_lt.mp hlt
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · rw [abs_of_neg hneg] at habs; linarith
      · rw [abs_of_pos hpos] at habs; linarith

/-- Perturb a wall point `q₀ ∈ a₀^⊥` inside `a₀^⊥`, preserving strict signs on `P`, avoiding
`T`, and making one non-collinear nonnegative linear functional `w` strictly positive. -/
public theorem exists_wall_point_avoiding_pos {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {a₀ : I → ℕ} (ha₀ : a₀ ≠ 0) {q₀ : I → ℚ} (hq₀ : dotQ d a₀ q₀ = 0)
    (P T : Finset (I → ℚ)) (hP : ∀ p ∈ P, weightedDotQ d p q₀ ≠ 0)
    (hT : ∀ t ∈ T, ∀ c : ℚ, t ≠ c • toRatVec a₀)
    (w : I → ℚ) (hw : ∀ c : ℚ, w ≠ c • toRatVec a₀) (hw0 : 0 ≤ weightedDotQ d w q₀) :
    ∃ p₀ : I → ℚ, dotQ d a₀ p₀ = 0 ∧
      (∀ p ∈ P, (0 < weightedDotQ d p q₀ → 0 < weightedDotQ d p p₀) ∧
        (weightedDotQ d p q₀ < 0 → weightedDotQ d p p₀ < 0)) ∧
      (∀ t ∈ T, weightedDotQ d t p₀ ≠ 0) ∧ 0 < weightedDotQ d w p₀ := by
  classical
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := exists_avoid_linear_subspace (d := d)
    (kerDotSubmodule d a₀) (insert w T) fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact exists_ker_dot_ne_zero_vec hd ha₀ hw
      · exact exists_ker_dot_ne_zero_vec hd ha₀ (hT t ht')
  have hvw_ne : weightedDotQ d w v₀ ≠ 0 := hv₀_ne w (Finset.mem_insert_self _ _)
  let v : I → ℚ := if 0 < weightedDotQ d w v₀ then v₀ else -v₀
  have hv_ker : dotQ d a₀ v = 0 := by
    by_cases h : 0 < weightedDotQ d w v₀
    · simp only [v, h, ↓reduceIte]; exact hv₀_ker
    · simp only [v, h, ↓reduceIte, dotQ_neg_right, neg_eq_zero]; exact hv₀_ker
  have hv_w : 0 < weightedDotQ d w v := by
    by_cases h : 0 < weightedDotQ d w v₀
    · simp only [v, h, ↓reduceIte]
    · simp only [v, h, ↓reduceIte, weightedDotQ_neg_right]
      have hlt : weightedDotQ d w v₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hvw_ne
      linarith
  have hv_T : ∀ t ∈ T, weightedDotQ d t v ≠ 0 := fun t ht ↦ by
    have hne := hv₀_ne t (Finset.mem_insert_of_mem ht)
    by_cases h : 0 < weightedDotQ d w v₀
    · simp only [v, h, ↓reduceIte]; exact hne
    · simp only [v, h, ↓reduceIte, weightedDotQ_neg_right, neg_ne_zero]; exact hne
  let U : Finset (I → ℚ) := P ∪ T.filter (fun t ↦ weightedDotQ d t q₀ ≠ 0)
  have hU : ∀ u ∈ U, 0 < |weightedDotQ d u q₀| := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with h | h
    · exact abs_pos.mpr (hP u h)
    · exact abs_pos.mpr (Finset.mem_filter.mp h).2
  obtain ⟨ε, hε, hbd⟩ := exists_small_pos_for_bounds U
    (fun u ↦ |weightedDotQ d u q₀|) (fun u ↦ weightedDotQ d u v) hU
  refine ⟨q₀ + ε • v, ?_, fun p hp ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rw [dotQ_add_right, dotQ_smul_right, hq₀, hv_ker, mul_zero, add_zero]
  · have h1 := hbd p (Finset.mem_union_left _ hp)
    have hlt : |ε * weightedDotQ d p v| < |weightedDotQ d p q₀| := by
      rw [abs_mul, abs_of_pos hε]; exact h1
    have habs := abs_lt.mp hlt
    have hsum : weightedDotQ d p (q₀ + ε • v) = weightedDotQ d p q₀ + ε * weightedDotQ d p v := by
      rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    exact ⟨fun hpos ↦ by rw [abs_of_pos hpos] at habs; linarith,
      fun hneg ↦ by rw [abs_of_neg hneg] at habs; linarith⟩
  · have hsum : weightedDotQ d t (q₀ + ε • v) = weightedDotQ d t q₀ + ε * weightedDotQ d t v := by
      rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    by_cases h0 : weightedDotQ d t q₀ = 0
    · rw [hsum, h0, zero_add]; exact mul_ne_zero hε.ne' (hv_T t ht)
    · have h1 := hbd t (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h0⟩))
      have hlt : |ε * weightedDotQ d t v| < |weightedDotQ d t q₀| := by
        rw [abs_mul, abs_of_pos hε]; exact h1
      have habs := abs_lt.mp hlt
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · rw [abs_of_neg hneg] at habs; linarith
      · rw [abs_of_pos hpos] at habs; linarith
  · rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    linarith [mul_pos hε hv_w]

/-- Straddle a wall point `p₀ ∈ a₀^⊥` by `p₀ ± δ • 1`, preserving all strict signs on `Q`. -/
public theorem exists_wall_straddle {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {a₀ : I → ℕ} (ha₀ : a₀ ≠ 0) {p₀ : I → ℚ} (hp₀ : dotQ d a₀ p₀ = 0)
    (Q : Finset (I → ℚ)) (hQ : ∀ t ∈ Q, weightedDotQ d t p₀ ≠ 0) :
    ∃ q₁ q₂ : I → ℚ, 0 < dotQ d a₀ q₁ ∧ dotQ d a₀ q₂ < 0 ∧
      (∀ t ∈ Q, (0 < weightedDotQ d t p₀ → 0 < weightedDotQ d t q₁ ∧ 0 < weightedDotQ d t q₂) ∧
        (weightedDotQ d t p₀ < 0 → weightedDotQ d t q₁ < 0 ∧ weightedDotQ d t q₂ < 0)) := by
  let u : I → ℚ := fun _ ↦ 1
  have hu : 0 < dotQ d a₀ u := dotQ_ones_pos hd ha₀
  obtain ⟨δ, hδ, hbd⟩ := exists_small_pos_for_bounds Q
    (fun t ↦ |weightedDotQ d t p₀|) (fun t ↦ weightedDotQ d t u)
    (fun t ht ↦ abs_pos.mpr (hQ t ht))
  refine ⟨p₀ + δ • u, p₀ - δ • u, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [dotQ_add_right, dotQ_smul_right, hp₀, zero_add]; exact mul_pos hδ hu
  · rw [sub_eq_add_neg, dotQ_add_right, dotQ_neg_right, dotQ_smul_right, hp₀, zero_add]
    linarith [mul_pos hδ hu]
  · have hlt : |δ * weightedDotQ d t u| < |weightedDotQ d t p₀| := by
      rw [abs_mul, abs_of_pos hδ]; exact hbd t ht
    have habs := abs_lt.mp hlt
    have hs1 : weightedDotQ d t (p₀ + δ • u) = weightedDotQ d t p₀ + δ * weightedDotQ d t u := by
      rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    have hs2 : weightedDotQ d t (p₀ - δ • u) = weightedDotQ d t p₀ - δ * weightedDotQ d t u := by
      rw [sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
        weightedDotQ_smul_right]; ring
    exact ⟨fun hpos ↦ by rw [abs_of_pos hpos] at habs; exact ⟨by linarith, by linarith⟩,
      fun hneg ↦ by rw [abs_of_neg hneg] at habs; exact ⟨by linarith, by linarith⟩⟩

/-- For `a'` satisfying `boundedNegPred B₀ k`, `mutDualNegQ B₀ k` maps `-pStarQ B' (toRatVec a')`
to `-pStarQ B₀ (toRatVec (natMutNeg B₀ k a'))`. -/
public theorem mutDualNegQ_neg_pStarQ {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I)
    {a' : I → ℕ} (ha' : boundedNegPred B₀ k a') :
    mutDualNegQ B₀ k (-pStarQ (squareMatrixMutation B₀ k) (toRatVec a')) =
      -pStarQ B₀ (toRatVec (natMutNeg B₀ k a')) := by
  rw [mutDualNegQ_neg]; congr 1
  have h1 : toRatVec a' = fun i ↦ (toIntVec a' i : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  have h2 : toRatVec (natMutNeg B₀ k a') =
      fun i ↦ (mutPrimalNeg B₀ k (toIntVec a') i : ℚ) := by
    ext i
    have hZ := congr_fun (toIntVec_natMutNeg ha') i
    rw [toIntVec_apply] at hZ; rw [toRatVec_apply]; exact_mod_cast hZ
  rw [h1, h2, ← mutDualNegQ_pStarQ_mutPrimalNeg hB₀ k (toIntVec a'),
    mutDualNegQ_involutive B₀ k]

/-- For `a'` satisfying `boundedPosPred B₀ k`, `mutDualPosQ B₀ k` maps `-pStarQ B' (toRatVec a')`
to `-pStarQ B₀ (toRatVec (natMutPos B₀ k a'))`. -/
public theorem mutDualPosQ_neg_pStarQ {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I)
    {a' : I → ℕ} (ha' : boundedPosPred B₀ k a') :
    mutDualPosQ B₀ k (-pStarQ (squareMatrixMutation B₀ k) (toRatVec a')) =
      -pStarQ B₀ (toRatVec (natMutPos B₀ k a')) := by
  rw [mutDualPosQ_neg]; congr 1
  have h1 : toRatVec a' = fun i ↦ (toIntVec a' i : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  have h2 : toRatVec (natMutPos B₀ k a') =
      fun i ↦ (mutPrimalPos B₀ k (toIntVec a') i : ℚ) := by
    ext i
    have hZ := congr_fun (toIntVec_natMutPos ha') i
    rw [toIntVec_apply] at hZ; rw [toRatVec_apply]; exact_mod_cast hZ
  rw [h1, h2, ← mutDualPosQ_pStarQ_mutPrimalPos hB₀ k (toIntVec a'),
    mutDualPosQ_involutive B₀ k]

/-- For `j ≠ k` with `B₀ k j ≤ 0`, the coordinate vector `e_j` satisfies `boundedNegPred B₀ k`
and is fixed by `natMutNeg B₀ k`. -/
public theorem boundedNegPred_single_of_nonpos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k j : I} (hjk : j ≠ k) (hB : B₀ k j ≤ 0) :
    boundedNegPred B₀ k (Pi.single j 1) ∧
      natMutNeg B₀ k (Pi.single j 1) = Pi.single j 1 := by
  have hmp : mutPrimalNeg B₀ k (toIntVec (Pi.single j 1)) = toIntVec (Pi.single j 1) := by
    ext i
    by_cases hi : i = k
    · rw [hi, mutPrimalNeg_apply]
      have hpos : (B₀ k j)⁺ = 0 := by simp [hB]
      simp [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hjk.symm, hpos]
    · rw [mutPrimalNeg_apply]; simp [hi]
  have hb : boundedNegPred B₀ k (Pi.single j 1) := by
    rw [boundedNegPred_iff_mutPrimalNeg_nonneg, hmp, toIntVec_apply]; exact Nat.cast_nonneg _
  refine ⟨hb, ?_⟩
  ext i
  have hi := congr_fun (toIntVec_natMutNeg hb) i
  rw [hmp, toIntVec_apply, toIntVec_apply] at hi; exact_mod_cast hi

/-- For `j ≠ k` with `0 ≤ B₀ k j`, the coordinate vector `e_j` satisfies `boundedPosPred B₀ k`
and is fixed by `natMutPos B₀ k`. -/
public theorem boundedPosPred_single_of_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k j : I} (hjk : j ≠ k) (hB : 0 ≤ B₀ k j) :
    boundedPosPred B₀ k (Pi.single j 1) ∧
      natMutPos B₀ k (Pi.single j 1) = Pi.single j 1 := by
  have hmp : mutPrimalPos B₀ k (toIntVec (Pi.single j 1)) = toIntVec (Pi.single j 1) := by
    ext i
    by_cases hi : i = k
    · rw [hi, mutPrimalPos_apply]
      have hneg : (B₀ k j)⁻ = 0 := by simp [hB]
      simp [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hjk.symm, hneg]
    · rw [mutPrimalPos_apply]; simp [hi]
  have hb : boundedPosPred B₀ k (Pi.single j 1) := by
    rw [boundedPosPred_iff_mutPrimalPos_nonneg, hmp, toIntVec_apply]; exact Nat.cast_nonneg _
  refine ⟨hb, ?_⟩
  ext i
  have hi := congr_fun (toIntVec_natMutPos hb) i
  rw [hmp, toIntVec_apply, toIntVec_apply] at hi; exact_mod_cast hi

/-- For `j ≠ k` with `B₀ k j ≤ 0`, `mutGroupNeg hB₀ hU k L'` sends the `j`-th initial wall
element at degree `mutScale B₀ k * L'` to the `j`-th mutated initial wall element at degree
`L'`. -/
public theorem mutGroupNeg_initWallElem {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k j : I) (hjk : j ≠ k)
    (hB : B₀ k j ≤ 0) (L' : ℕ) :
    mutGroupNeg hB₀ hU k L'
        ⟨initWallElem hB₀ hU (mutScale B₀ k * L') j,
          raySubgroup_le_boundedNegSubgroup hB₀ hU k
            (boundedNegPred_single_of_nonpos hjk hB).1
            (initWallElem_mem_raySubgroup hB₀ hU _ j)⟩ =
      initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' j := by
  have ⟨hbj, hnatj⟩ := boundedNegPred_single_of_nonpos hjk hB
  let hB' := hB₀.squareMatrixMutation k
  let hU' := isUnit_det_squareMatrixMutation hB₀ hU k
  have hlog : logMap (mutGroupNeg hB₀ hU k L'
      ⟨initWallElem hB₀ hU (mutScale B₀ k * L') j,
        raySubgroup_le_boundedNegSubgroup hB₀ hU k hbj
          (initWallElem_mem_raySubgroup hB₀ hU _ j)⟩) = initWallLie d L' j := by
    rw [logMap_mutGroupNeg, logMap_initWallElem]
    ext n'
    rw [mutLieNeg_coeff, initWallLie_coeff, initWallLie_coeff]
    have hfix : ∀ r : ℕ, boundedNegPred B₀ k (r • (Pi.single j 1 : I → ℕ)) ∧
        natMutNeg B₀ k (r • (Pi.single j 1 : I → ℕ)) = r • (Pi.single j 1 : I → ℕ) := fun r ↦ by
      refine ⟨?_, by rw [natMutNeg_smul r hbj, hnatj]⟩
      by_cases hr : r = 0
      · rw [hr, zero_smul, boundedNegPred_iff_mutPrimalNeg_nonneg]; simp [toIntVec_zero]
      · exact (boundedNegPred_smul_iff (Nat.pos_of_ne_zero hr)).mpr hbj
    by_cases h1 : n' = n' j • (Pi.single j 1 : I → ℕ) ∧ 1 ≤ n' j ∧ n' j ≤ L'
    · have hbn' : boundedNegPred B₀ k n' := h1.1 ▸ (hfix (n' j)).1
      have hnn' : natMutNeg B₀ k n' = n' := by
        conv_lhs => rw [h1.1]
        rw [(hfix (n' j)).2, ← h1.1]
      have hdeg : expDeg n' ≤ L' := by
        rw [h1.1, expDeg_def]
        have : ∑ i : I, (n' j • (Pi.single j 1 : I → ℕ)) i = n' j := by simp [Pi.single_apply]
        rw [this]; exact h1.2.2
      have hleM : n' j ≤ mutScale B₀ k * L' := le_trans h1.2.2 (le_mutScale_mul B₀ k L')
      rw [hnn']
      split_ifs with ha hb
      · rfl
      · exact absurd ⟨h1.1, h1.2.1, hleM⟩ hb
      · exact absurd ⟨hdeg, hbn'⟩ ha
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · exfalso; apply h1
        have hnr : n' = (natMutNeg B₀ k n' j) • (Pi.single j 1 : I → ℕ) := by
          have := congrArg (natMutNeg B₀ k) h3.1
          rw [natMutNeg_involutive (hB₀.apply_self k) h2.2, (hfix _).2] at this; exact this
        have hj_eq : n' j = natMutNeg B₀ k n' j := by
          simpa using congr_fun hnr j
        have hdeg_eq : expDeg n' = n' j := by
          conv_lhs => rw [hnr, expDeg_def]
          have : ∑ i : I, (natMutNeg B₀ k n' j • (Pi.single j 1 : I → ℕ)) i =
              natMutNeg B₀ k n' j := by simp [Pi.single_apply]
          rw [this, hj_eq]
        exact ⟨hj_eq ▸ hnr, hj_eq.symm ▸ h3.2.1, hdeg_eq ▸ h2.1⟩
      · rfl
      · rfl
  rw [← expMap_logMap hB' hU' (mutGroupNeg hB₀ hU k L' _), hlog]; rfl

/-- For `j ≠ k` with `0 ≤ B₀ k j`, `mutGroupPos hB₀ hU k L'` sends the `j`-th initial wall
element at degree `mutScale B₀ k * L'` to the `j`-th mutated initial wall element at degree
`L'`. -/
public theorem mutGroupPos_initWallElem {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k j : I) (hjk : j ≠ k)
    (hB : 0 ≤ B₀ k j) (L' : ℕ) :
    mutGroupPos hB₀ hU k L'
        ⟨initWallElem hB₀ hU (mutScale B₀ k * L') j,
          raySubgroup_le_boundedPosSubgroup hB₀ hU k
            (boundedPosPred_single_of_nonneg hjk hB).1
            (initWallElem_mem_raySubgroup hB₀ hU _ j)⟩ =
      initWallElem (hB₀.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB₀ hU k) L' j := by
  have ⟨hbj, hnatj⟩ := boundedPosPred_single_of_nonneg hjk hB
  let hB' := hB₀.squareMatrixMutation k
  let hU' := isUnit_det_squareMatrixMutation hB₀ hU k
  have hlog : logMap (mutGroupPos hB₀ hU k L'
      ⟨initWallElem hB₀ hU (mutScale B₀ k * L') j,
        raySubgroup_le_boundedPosSubgroup hB₀ hU k hbj
          (initWallElem_mem_raySubgroup hB₀ hU _ j)⟩) = initWallLie d L' j := by
    rw [logMap_mutGroupPos, logMap_initWallElem]
    ext n'
    rw [mutLiePos_coeff, initWallLie_coeff, initWallLie_coeff]
    have hfix : ∀ r : ℕ, boundedPosPred B₀ k (r • (Pi.single j 1 : I → ℕ)) ∧
        natMutPos B₀ k (r • (Pi.single j 1 : I → ℕ)) = r • (Pi.single j 1 : I → ℕ) := fun r ↦ by
      refine ⟨?_, by rw [natMutPos_smul r hbj, hnatj]⟩
      by_cases hr : r = 0
      · rw [hr, zero_smul, boundedPosPred_iff_mutPrimalPos_nonneg]; simp [toIntVec_zero]
      · exact (boundedPosPred_smul_iff (Nat.pos_of_ne_zero hr)).mpr hbj
    by_cases h1 : n' = n' j • (Pi.single j 1 : I → ℕ) ∧ 1 ≤ n' j ∧ n' j ≤ L'
    · have hbn' : boundedPosPred B₀ k n' := h1.1 ▸ (hfix (n' j)).1
      have hnn' : natMutPos B₀ k n' = n' := by
        conv_lhs => rw [h1.1]
        rw [(hfix (n' j)).2, ← h1.1]
      have hdeg : expDeg n' ≤ L' := by
        rw [h1.1, expDeg_def]
        have : ∑ i : I, (n' j • (Pi.single j 1 : I → ℕ)) i = n' j := by simp [Pi.single_apply]
        rw [this]; exact h1.2.2
      have hleM : n' j ≤ mutScale B₀ k * L' := le_trans h1.2.2 (le_mutScale_mul B₀ k L')
      rw [hnn']
      split_ifs with ha hb
      · rfl
      · exact absurd ⟨h1.1, h1.2.1, hleM⟩ hb
      · exact absurd ⟨hdeg, hbn'⟩ ha
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · exfalso; apply h1
        have hnr : n' = (natMutPos B₀ k n' j) • (Pi.single j 1 : I → ℕ) := by
          have := congrArg (natMutPos B₀ k) h3.1
          rw [natMutPos_involutive (hB₀.apply_self k) h2.2, (hfix _).2] at this; exact this
        have hj_eq : n' j = natMutPos B₀ k n' j := by
          simpa using congr_fun hnr j
        have hdeg_eq : expDeg n' = n' j := by
          conv_lhs => rw [hnr, expDeg_def]
          have : ∑ i : I, (natMutPos B₀ k n' j • (Pi.single j 1 : I → ℕ)) i =
              natMutPos B₀ k n' j := by simp [Pi.single_apply]
          rw [this, hj_eq]
        exact ⟨hj_eq ▸ hnr, hj_eq.symm ▸ h3.2.1, hdeg_eq ▸ h2.1⟩
      · rfl
      · rfl
  rw [← expMap_logMap hB' hU' (mutGroupPos hB₀ hU k L' _), hlog]; rfl

/-! ### 2. Pullback Chamber Existence and Sub-Chamber Independence -/

/-- Every degree-`L'` chamber `σ'` contains a rational interior point `q'` whose image
`mutDualNegQ B₀ k q'` avoids all primitive walls of degree at most `mutScale B₀ k * L'`. -/
public theorem exists_pullback_neg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    (σ' : Chamber (primVecs I L') d) :
    ∃ q' : I → ℚ, InChamber (primVecs I L') d σ' q' ∧
      ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualNegQ B₀ k q') ≠ 0 := by
  classical
  obtain ⟨q'₀, hq'₀⟩ := exists_inChamber_of_chamber σ'
  let P : Finset (I → ℚ) := (primVecs I L').image
    (fun a' ↦ if σ'.sign a' then toRatVec a' else -toRatVec a')
  let T : Finset (I → ℚ) := (primVecs I (mutScale B₀ k * L')).image
    (fun a ↦ fun i ↦ (mutPrimalNeg B₀ k (toIntVec a) i : ℚ))
  have hP : ∀ p ∈ P, 0 < weightedDotQ d p q'₀ := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨a', ha', rfl⟩
    have h := hq'₀ a' ha'
    cases hs : σ'.sign a'
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [weightedDotQ_neg_left, weightedDotQ_toRatVec]; linarith
    · simp only [hs, ↓reduceIte] at h ⊢; rwa [weightedDotQ_toRatVec]
  have hT : ∀ t ∈ T, t ≠ 0 := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    exact mutPrimalNeg_rat_ne_zero (hB₀.apply_self k) (primVecs_ne_zero a ha)
  obtain ⟨q', hq'P, hq'T⟩ := exists_small_perturb hB₀.pos q'₀ P T hP hT
  refine ⟨q', fun a' ha' ↦ ?_, fun a ha ↦ ?_⟩
  · have hp := hq'P _ (Finset.mem_image.mpr ⟨a', ha', rfl⟩)
    cases hs : σ'.sign a'
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hp; linarith
    · simp only [hs, ↓reduceIte] at hp ⊢; rwa [weightedDotQ_toRatVec] at hp
  · rw [← weightedDotQ_mutPrimalNeg_nat hB₀ k]
    exact hq'T _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

/-- Every degree-`L'` chamber `σ'` contains a rational interior point `q'` whose image
`mutDualPosQ B₀ k q'` avoids all primitive walls of degree at most `mutScale B₀ k * L'`. -/
public theorem exists_pullback_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (L' : ℕ)
    (σ' : Chamber (primVecs I L') d) :
    ∃ q' : I → ℚ, InChamber (primVecs I L') d σ' q' ∧
      ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualPosQ B₀ k q') ≠ 0 := by
  classical
  obtain ⟨q'₀, hq'₀⟩ := exists_inChamber_of_chamber σ'
  let P : Finset (I → ℚ) := (primVecs I L').image
    (fun a' ↦ if σ'.sign a' then toRatVec a' else -toRatVec a')
  let T : Finset (I → ℚ) := (primVecs I (mutScale B₀ k * L')).image
    (fun a ↦ fun i ↦ (mutPrimalPos B₀ k (toIntVec a) i : ℚ))
  have hP : ∀ p ∈ P, 0 < weightedDotQ d p q'₀ := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨a', ha', rfl⟩
    have h := hq'₀ a' ha'
    cases hs : σ'.sign a'
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [weightedDotQ_neg_left, weightedDotQ_toRatVec]; linarith
    · simp only [hs, ↓reduceIte] at h ⊢; rwa [weightedDotQ_toRatVec]
  have hT : ∀ t ∈ T, t ≠ 0 := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    exact mutPrimalPos_rat_ne_zero (hB₀.apply_self k) (primVecs_ne_zero a ha)
  obtain ⟨q', hq'P, hq'T⟩ := exists_small_perturb hB₀.pos q'₀ P T hP hT
  refine ⟨q', fun a' ha' ↦ ?_, fun a ha ↦ ?_⟩
  · have hp := hq'P _ (Finset.mem_image.mpr ⟨a', ha', rfl⟩)
    cases hs : σ'.sign a'
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hp; linarith
    · simp only [hs, ↓reduceIte] at hp ⊢; rwa [weightedDotQ_toRatVec] at hp
  · rw [← weightedDotQ_mutPrimalPos_nat hB₀ k]
    exact hq'T _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

/-- Pulling back a chamber with positive `e_k`-sign via `mutDualNegQ B₀ k` produces a chamber
with negative `e_k`-sign. -/
public theorem pullback_neg_sign_ek {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {k : I} {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = true)
    {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
    (hq : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualNegQ B₀ k q') ≠ 0) :
    (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq).sign (Pi.single k 1) = false := by
  have hpos : 0 < dotQ d (Pi.single k 1) q' := by
    have h := hq' (Pi.single k 1) (single_mem_primVecs hL' k)
    simp only [hσ', ↓reduceIte] at h; exact h
  rw [chamberOfPoint_sign hq (single_mem_primVecs (le_trans hL' (le_mutScale_mul B₀ k L')) k),
    dotQ_single_mutDualNegQ]
  simp [not_lt.mpr (by linarith : -dotQ d (Pi.single k 1) q' ≤ 0)]

/-- Pulling back a chamber with negative `e_k`-sign via `mutDualPosQ B₀ k` produces a chamber
with positive `e_k`-sign. -/
public theorem pullback_pos_sign_ek {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {k : I} {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = false)
    {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
    (hq : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualPosQ B₀ k q') ≠ 0) :
    (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq).sign (Pi.single k 1) = true := by
  have hneg : dotQ d (Pi.single k 1) q' < 0 := by
    have h := hq' (Pi.single k 1) (single_mem_primVecs hL' k)
    simp only [hσ', Bool.false_eq_true, ↓reduceIte] at h; exact h
  rw [chamberOfPoint_sign hq (single_mem_primVecs (le_trans hL' (le_mutScale_mul B₀ k L')) k),
    dotQ_single_mutDualPosQ]
  simp [show 0 < -dotQ d (Pi.single k 1) q' by linarith]

/-- Symmetric form of `canonicalDiagram_wall_eq_one_of_not_boundedNeg`: the crossing of
`canonicalDiagram hB₀ hU L` across a non-`boundedNegPred` wall `a ≠ e_k` between chambers in
`H_{e_k}^-` is `1`. -/
public theorem canonicalDiagram_wall_eq_one_of_not_boundedNeg_symm
    {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L : ℕ} (hL : 1 ≤ L)
    {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hadj : AdjacentSymm (primVecs I L) d a σ₁ σ₂) (hne : a ≠ Pi.single k 1)
    (hσ₁ : σ₁.sign (Pi.single k 1) = false) (hσ₂ : σ₂.sign (Pi.single k 1) = false)
    (hnb : ¬ boundedNegPred B₀ k a) :
    ((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂ = 1 := by
  rcases hadj with h | h
  · exact canonicalDiagram_wall_eq_one_of_not_boundedNeg hB₀ hU k hL h hne hσ₁ hnb
  · have h1 := canonicalDiagram_wall_eq_one_of_not_boundedNeg hB₀ hU k hL h hne hσ₂ hnb
    simpa [mul_inv_rev] using congrArg Inv.inv h1

/-- Symmetric form of `canonicalDiagram_wall_eq_one_of_not_boundedPos`: the crossing of
`canonicalDiagram hB₀ hU L` across a non-`boundedPosPred` wall `a ≠ e_k` between chambers in
`H_{e_k}^+` is `1`. -/
public theorem canonicalDiagram_wall_eq_one_of_not_boundedPos_symm
    {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L : ℕ} (hL : 1 ≤ L)
    {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hadj : AdjacentSymm (primVecs I L) d a σ₁ σ₂) (hne : a ≠ Pi.single k 1)
    (hσ₁ : σ₁.sign (Pi.single k 1) = true) (hσ₂ : σ₂.sign (Pi.single k 1) = true)
    (hnb : ¬ boundedPosPred B₀ k a) :
    ((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂ = 1 := by
  rcases hadj with h | h
  · exact canonicalDiagram_wall_eq_one_of_not_boundedPos hB₀ hU k hL h hne hσ₁ hnb
  · have h1 := canonicalDiagram_wall_eq_one_of_not_boundedPos hB₀ hU k hL h hne hσ₂ hnb
    simpa [mul_inv_rev] using congrArg Inv.inv h1

private theorem mutatedEval_neg_indep {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = true)
    {q'₁ q'₂ : I → ℚ}
    (hq'₁ : InChamber (primVecs I L') d σ' q'₁) (hq'₂ : InChamber (primVecs I L') d σ' q'₂)
    (hq₁ : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualNegQ B₀ k q'₁) ≠ 0)
    (hq₂ : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualNegQ B₀ k q'₂) ≠ 0) :
    mutGroupNeg hB₀ hU k L'
        ⟨(initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
              (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq₁),
          canonicalDiagram_mem_boundedNeg hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_neg_sign_ek hL' hσ' hq'₁ hq₁)⟩ =
      mutGroupNeg hB₀ hU k L'
        ⟨(initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
              (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq₂),
          canonicalDiagram_mem_boundedNeg hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_neg_sign_ek hL' hσ' hq'₂ hq₂)⟩ := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let D := canonicalDiagram hB₀ hU L
  let C : Finset (I → ℚ) := insert (-toRatVec (Pi.single k 1))
    (((primVecs I L').filter (boundedNegPred B₀ k)).image
      (fun a' ↦ if σ'.sign a' then toRatVec (natMutNeg B₀ k a')
        else -toRatVec (natMutNeg B₀ k a')))
  have hcone_of : ∀ {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
      (hq : ∀ a ∈ primVecs I L, dotQ d a (mutDualNegQ B₀ k q') ≠ 0),
      InCone (primVecs I L) d C (chamberOfPoint (primVecs I L) d hq) := by
    intro q' hq' hq
    refine ⟨mutDualNegQ B₀ k q', inChamber_chamberOfPoint hq, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [weightedDotQ_neg_left, weightedDotQ_toRatVec, dotQ_single_mutDualNegQ, neg_neg]
      have h := hq' (Pi.single k 1) (single_mem_primVecs hL' k)
      simp only [hσ', ↓reduceIte] at h; exact h
    · rcases Finset.mem_image.mp hc' with ⟨a', ha'f, rfl⟩
      obtain ⟨ha', hb'⟩ := Finset.mem_filter.mp ha'f
      have h := hq' a' ha'
      have hdot := dotQ_natMutNeg hB₀ k hb' q'
      cases hs : σ'.sign a'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [weightedDotQ_neg_left, weightedDotQ_toRatVec, hdot]; linarith
      · simp only [hs, ↓reduceIte] at h ⊢; rw [weightedDotQ_toRatVec, hdot]; exact h
  have hsign_ek : ∀ {τ : Chamber (primVecs I L) d}, InCone (primVecs I L) d C τ →
      τ.sign (Pi.single k 1) = false := by
    intro τ ⟨q, hq_ch, hq_c⟩
    have hc := hq_c (-toRatVec (Pi.single k 1)) (Finset.mem_insert_self _ _)
    rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hc
    have hch := hq_ch (Pi.single k 1) (single_mem_primVecs hL k)
    cases hs : τ.sign (Pi.single k 1)
    · rfl
    · simp only [hs, ↓reduceIte] at hch; linarith
  obtain ⟨p, _, _⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
    (hcone_of hq'₁ hq₁) (hcone_of hq'₂ hq₂)
  have hwalk : ∀ {τ₁ τ₂ : Chamber (primVecs I L) d} (p : ChamberPath (primVecs I L) d C τ₁ τ₂),
      ∀ (h₁ : τ₁.sign (Pi.single k 1) = false) (h₂ : τ₂.sign (Pi.single k 1) = false),
      mutGroupNeg hB₀ hU k L' ⟨(initWallElem hB₀ hU L k)⁻¹ * D.eval τ₁,
        canonicalDiagram_mem_boundedNeg hB₀ hU k hL h₁⟩ =
      mutGroupNeg hB₀ hU k L' ⟨(initWallElem hB₀ hU L k)⁻¹ * D.eval τ₂,
        canonicalDiagram_mem_boundedNeg hB₀ hU k hL h₂⟩ := by
    intro τ₁ τ₂ p
    induction p with
    | nil _ _ => intro _ _; rfl
    | cons hcone₁ hadj rest ih =>
      rename_i τ₁ τ₂ τ₃ a
      intro h₁ h₃
      have h₂ : τ₂.sign (Pi.single k 1) = false := hsign_ek (chamberPath_start_inCone rest)
      rw [← ih h₂ h₃]
      have hne_ek : a ≠ Pi.single k 1 := fun heq ↦ by
        subst heq; rcases hadj with h | h
        · exact Bool.noConfusion (h₁.symm.trans h.2.1)
        · exact Bool.noConfusion (h₂.symm.trans h.2.1)
      have hdiff : (initWallElem hB₀ hU L k)⁻¹ * D.eval τ₂ =
          ((initWallElem hB₀ hU L k)⁻¹ * D.eval τ₁) * ((D.eval τ₁)⁻¹ * D.eval τ₂) := by group
      have hstep_mem : (D.eval τ₁)⁻¹ * D.eval τ₂ ∈ boundedNegSubgroup hB₀ hU k := by
        have hrew : (D.eval τ₁)⁻¹ * D.eval τ₂ =
            ((initWallElem hB₀ hU L k)⁻¹ * D.eval τ₁)⁻¹ *
              ((initWallElem hB₀ hU L k)⁻¹ * D.eval τ₂) := by group
        rw [hrew]
        exact (boundedNegSubgroup hB₀ hU k).mul_mem
          ((boundedNegSubgroup hB₀ hU k).inv_mem (canonicalDiagram_mem_boundedNeg hB₀ hU k hL h₁))
          (canonicalDiagram_mem_boundedNeg hB₀ hU k hL h₂)
      have hstep_one : mutGroupNeg hB₀ hU k L' ⟨(D.eval τ₁)⁻¹ * D.eval τ₂, hstep_mem⟩ = 1 := by
        by_cases hba : boundedNegPred B₀ k a
        · have haA : a ∈ primVecs I L := adjacentSymm_mem hadj
          have hgt : L' < expDeg (natMutNeg B₀ k a) := by
            by_contra hle; push Not at hle
            let a' := natMutNeg B₀ k a
            have ha'_mem : a' ∈ primVecs I L' := mem_primVecs.mpr
              ⟨hle, natMutNeg_isPrimVec (hB₀.apply_self k) hba (primVecs_isPrimVec a haA)⟩
            have hmemC : (if σ'.sign a' then toRatVec a else -toRatVec a) ∈ C := by
              apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr
                ⟨ha'_mem, natMutNeg_boundedNegPred (hB₀.apply_self k) hba⟩, ?_⟩
              rw [natMutNeg_involutive (hB₀.apply_self k) hba]
            have hsign_eq : ∀ {τ : Chamber (primVecs I L) d}, InCone (primVecs I L) d C τ →
                τ.sign a = σ'.sign a' := by
              intro τ ⟨q, hq_ch, hq_c⟩
              have hc := hq_c _ hmemC
              have hch := hq_ch a haA
              cases hs' : σ'.sign a' <;> cases hs : τ.sign a
              · rfl
              · simp only [hs', Bool.false_eq_true, ↓reduceIte] at hc
                simp only [hs, ↓reduceIte] at hch
                rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hc
                linarith
              · simp only [hs', ↓reduceIte] at hc
                simp only [hs, Bool.false_eq_true, ↓reduceIte] at hch
                rw [weightedDotQ_toRatVec] at hc
                linarith
              · rfl
            have hs1 := hsign_eq hcone₁
            have hs2 := hsign_eq (chamberPath_start_inCone rest)
            rcases hadj with h | h
            · exact Bool.noConfusion (h.2.1.symm.trans (hs1.trans (hs2.symm.trans h.2.2.1)))
            · exact Bool.noConfusion (h.2.1.symm.trans (hs2.trans (hs1.symm.trans h.2.2.1)))
          exact mutGroupNeg_eq_one_of_gt hB₀ hU k L' hba hgt (D.wall_mem_symm hadj)
        · have heq1 := canonicalDiagram_wall_eq_one_of_not_boundedNeg_symm
            hB₀ hU k hL hadj hne_ek h₁ h₂ hba
          have hsub : (⟨(D.eval τ₁)⁻¹ * D.eval τ₂, hstep_mem⟩ :
              boundedNegSubgroup (L := L) hB₀ hU k) = 1 := Subtype.ext heq1
          rw [hsub, map_one]
      have hmul : (⟨(initWallElem hB₀ hU L k)⁻¹ * D.eval τ₂,
            canonicalDiagram_mem_boundedNeg hB₀ hU k hL h₂⟩ :
          boundedNegSubgroup (L := L) hB₀ hU k) =
          ⟨(initWallElem hB₀ hU L k)⁻¹ * D.eval τ₁,
            canonicalDiagram_mem_boundedNeg hB₀ hU k hL h₁⟩ *
          ⟨(D.eval τ₁)⁻¹ * D.eval τ₂, hstep_mem⟩ := Subtype.ext hdiff
      rw [hmul, map_mul, hstep_one, mul_one]
  exact hwalk p (pullback_neg_sign_ek hL' hσ' hq'₁ hq₁) (pullback_neg_sign_ek hL' hσ' hq'₂ hq₂)

private theorem mutatedEval_pos_indep {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = false)
    {q'₁ q'₂ : I → ℚ}
    (hq'₁ : InChamber (primVecs I L') d σ' q'₁) (hq'₂ : InChamber (primVecs I L') d σ' q'₂)
    (hq₁ : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualPosQ B₀ k q'₁) ≠ 0)
    (hq₂ : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualPosQ B₀ k q'₂) ≠ 0) :
    mutGroupPos hB₀ hU k L'
        ⟨(canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
            (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq₁),
          canonicalDiagram_mem_boundedPos hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_pos_sign_ek hL' hσ' hq'₁ hq₁)⟩ =
      mutGroupPos hB₀ hU k L'
        ⟨(canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
            (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq₂),
          canonicalDiagram_mem_boundedPos hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_pos_sign_ek hL' hσ' hq'₂ hq₂)⟩ := by
  classical
  let L := mutScale B₀ k * L'
  have hL : 1 ≤ L := le_trans hL' (le_mutScale_mul B₀ k L')
  let D := canonicalDiagram hB₀ hU L
  let C : Finset (I → ℚ) := insert (toRatVec (Pi.single k 1))
    (((primVecs I L').filter (boundedPosPred B₀ k)).image
      (fun a' ↦ if σ'.sign a' then toRatVec (natMutPos B₀ k a')
        else -toRatVec (natMutPos B₀ k a')))
  have hcone_of : ∀ {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
      (hq : ∀ a ∈ primVecs I L, dotQ d a (mutDualPosQ B₀ k q') ≠ 0),
      InCone (primVecs I L) d C (chamberOfPoint (primVecs I L) d hq) := by
    intro q' hq' hq
    refine ⟨mutDualPosQ B₀ k q', inChamber_chamberOfPoint hq, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [weightedDotQ_toRatVec, dotQ_single_mutDualPosQ]
      have h := hq' (Pi.single k 1) (single_mem_primVecs hL' k)
      simp only [hσ', Bool.false_eq_true, ↓reduceIte] at h; linarith
    · rcases Finset.mem_image.mp hc' with ⟨a', ha'f, rfl⟩
      obtain ⟨ha', hb'⟩ := Finset.mem_filter.mp ha'f
      have h := hq' a' ha'
      have hdot := dotQ_natMutPos hB₀ k hb' q'
      cases hs : σ'.sign a'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [weightedDotQ_neg_left, weightedDotQ_toRatVec, hdot]; linarith
      · simp only [hs, ↓reduceIte] at h ⊢; rw [weightedDotQ_toRatVec, hdot]; exact h
  have hsign_ek : ∀ {τ : Chamber (primVecs I L) d}, InCone (primVecs I L) d C τ →
      τ.sign (Pi.single k 1) = true := by
    intro τ ⟨q, hq_ch, hq_c⟩
    have hc := hq_c (toRatVec (Pi.single k 1)) (Finset.mem_insert_self _ _)
    rw [weightedDotQ_toRatVec] at hc
    have hch := hq_ch (Pi.single k 1) (single_mem_primVecs hL k)
    cases hs : τ.sign (Pi.single k 1)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hch; linarith
    · rfl
  obtain ⟨p, _, _⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
    (hcone_of hq'₁ hq₁) (hcone_of hq'₂ hq₂)
  have hwalk : ∀ {τ₁ τ₂ : Chamber (primVecs I L) d} (p : ChamberPath (primVecs I L) d C τ₁ τ₂),
      ∀ (h₁ : τ₁.sign (Pi.single k 1) = true) (h₂ : τ₂.sign (Pi.single k 1) = true),
      mutGroupPos hB₀ hU k L' ⟨D.eval τ₁, canonicalDiagram_mem_boundedPos hB₀ hU k hL h₁⟩ =
      mutGroupPos hB₀ hU k L' ⟨D.eval τ₂, canonicalDiagram_mem_boundedPos hB₀ hU k hL h₂⟩ := by
    intro τ₁ τ₂ p
    induction p with
    | nil _ _ => intro _ _; rfl
    | cons hcone₁ hadj rest ih =>
      rename_i τ₁ τ₂ τ₃ a
      intro h₁ h₃
      have h₂ : τ₂.sign (Pi.single k 1) = true := hsign_ek (chamberPath_start_inCone rest)
      rw [← ih h₂ h₃]
      have hne_ek : a ≠ Pi.single k 1 := fun heq ↦ by
        subst heq; rcases hadj with h | h
        · exact Bool.noConfusion (h₂.symm.trans h.2.2.1)
        · exact Bool.noConfusion (h₁.symm.trans h.2.2.1)
      have hdiff : D.eval τ₂ = D.eval τ₁ * ((D.eval τ₁)⁻¹ * D.eval τ₂) := by group
      have hstep_mem : (D.eval τ₁)⁻¹ * D.eval τ₂ ∈ boundedPosSubgroup hB₀ hU k :=
        (boundedPosSubgroup hB₀ hU k).mul_mem
          ((boundedPosSubgroup hB₀ hU k).inv_mem (canonicalDiagram_mem_boundedPos hB₀ hU k hL h₁))
          (canonicalDiagram_mem_boundedPos hB₀ hU k hL h₂)
      have hstep_one : mutGroupPos hB₀ hU k L' ⟨(D.eval τ₁)⁻¹ * D.eval τ₂, hstep_mem⟩ = 1 := by
        by_cases hba : boundedPosPred B₀ k a
        · have haA : a ∈ primVecs I L := adjacentSymm_mem hadj
          have hgt : L' < expDeg (natMutPos B₀ k a) := by
            by_contra hle; push Not at hle
            let a' := natMutPos B₀ k a
            have ha'_mem : a' ∈ primVecs I L' := mem_primVecs.mpr
              ⟨hle, natMutPos_isPrimVec (hB₀.apply_self k) hba (primVecs_isPrimVec a haA)⟩
            have hmemC : (if σ'.sign a' then toRatVec a else -toRatVec a) ∈ C := by
              apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr
                ⟨ha'_mem, natMutPos_boundedPosPred (hB₀.apply_self k) hba⟩, ?_⟩
              rw [natMutPos_involutive (hB₀.apply_self k) hba]
            have hsign_eq : ∀ {τ : Chamber (primVecs I L) d}, InCone (primVecs I L) d C τ →
                τ.sign a = σ'.sign a' := by
              intro τ ⟨q, hq_ch, hq_c⟩
              have hc := hq_c _ hmemC
              have hch := hq_ch a haA
              cases hs' : σ'.sign a' <;> cases hs : τ.sign a
              · rfl
              · simp only [hs', Bool.false_eq_true, ↓reduceIte] at hc
                simp only [hs, ↓reduceIte] at hch
                rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hc
                linarith
              · simp only [hs', ↓reduceIte] at hc
                simp only [hs, Bool.false_eq_true, ↓reduceIte] at hch
                rw [weightedDotQ_toRatVec] at hc
                linarith
              · rfl
            have hs1 := hsign_eq hcone₁
            have hs2 := hsign_eq (chamberPath_start_inCone rest)
            rcases hadj with h | h
            · exact Bool.noConfusion (h.2.1.symm.trans (hs1.trans (hs2.symm.trans h.2.2.1)))
            · exact Bool.noConfusion (h.2.1.symm.trans (hs2.trans (hs1.symm.trans h.2.2.1)))
          exact mutGroupPos_eq_one_of_gt hB₀ hU k L' hba hgt (D.wall_mem_symm hadj)
        · have heq1 := canonicalDiagram_wall_eq_one_of_not_boundedPos_symm
            hB₀ hU k hL hadj hne_ek h₁ h₂ hba
          have hsub : (⟨(D.eval τ₁)⁻¹ * D.eval τ₂, hstep_mem⟩ :
              boundedPosSubgroup (L := L) hB₀ hU k) = 1 := Subtype.ext heq1
          rw [hsub, map_one]
      have hmul : (⟨D.eval τ₂, canonicalDiagram_mem_boundedPos hB₀ hU k hL h₂⟩ :
          boundedPosSubgroup (L := L) hB₀ hU k) =
          ⟨D.eval τ₁, canonicalDiagram_mem_boundedPos hB₀ hU k hL h₁⟩ *
          ⟨(D.eval τ₁)⁻¹ * D.eval τ₂, hstep_mem⟩ := Subtype.ext hdiff
      rw [hmul, map_mul, hstep_one, mul_one]
  exact hwalk p (pullback_pos_sign_ek hL' hσ' hq'₁ hq₁) (pullback_pos_sign_ek hL' hσ' hq'₂ hq₂)

/-! ### 3. Definition of `mutatedEval` and Characterization -/

/-- Mutated scattering diagram chamber evaluation obtained by pulling back `canonicalDiagram` along
the piecewise-linear mutation transformation `T_k` on the two half-spaces of `e_k^⊥`. -/
public noncomputable def mutatedEval {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) (L' : ℕ) (hL' : 1 ≤ L')
    (σ' : Chamber (primVecs I L') d) :
    ScatteringGroup (squareMatrixMutation B₀ k) d L' :=
  if hσ' : σ'.sign (Pi.single k 1) = true then
    let h := exists_pullback_neg hB₀ k L' σ'
    mutGroupNeg hB₀ hU k L'
      ⟨(initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ *
          (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
            (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d h.choose_spec.2),
        canonicalDiagram_mem_boundedNeg hB₀ hU k
          (le_trans hL' (le_mutScale_mul B₀ k L'))
          (pullback_neg_sign_ek hL' hσ' h.choose_spec.1 h.choose_spec.2)⟩
  else
    let h := exists_pullback_pos hB₀ k L' σ'
    initWallElem (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
      mutGroupPos hB₀ hU k L'
        ⟨(canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
            (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d h.choose_spec.2),
          canonicalDiagram_mem_boundedPos hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_pos_sign_ek hL' (Bool.eq_false_iff.mpr hσ')
              h.choose_spec.1 h.choose_spec.2)⟩

/-- Characterization of `mutatedEval` on a chamber `σ'` with positive `e_k`-sign using any
generic representative `q' ∈ σ'` avoiding all pulled-back degree-`mutScale B₀ k * L'` walls. -/
public theorem mutatedEval_eq_neg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = true)
    {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
    (hq : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualNegQ B₀ k q') ≠ 0) :
    mutatedEval hB₀ hU k L' hL' σ' =
      mutGroupNeg hB₀ hU k L'
        ⟨(initWallElem hB₀ hU (mutScale B₀ k * L') k)⁻¹ *
            (canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
              (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq),
          canonicalDiagram_mem_boundedNeg hB₀ hU k
            (le_trans hL' (le_mutScale_mul B₀ k L'))
            (pullback_neg_sign_ek hL' hσ' hq' hq)⟩ := by
  unfold mutatedEval
  simp only [hσ', ↓reduceDIte]
  exact mutatedEval_neg_indep hB₀ hU k hL' hσ'
    (exists_pullback_neg hB₀ k L' σ').choose_spec.1 hq'
    (exists_pullback_neg hB₀ k L' σ').choose_spec.2 hq

/-- Characterization of `mutatedEval` on a chamber `σ'` with negative `e_k`-sign using any
generic representative `q' ∈ σ'` avoiding all pulled-back degree-`mutScale B₀ k * L'` walls. -/
public theorem mutatedEval_eq_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L' : ℕ} (hL' : 1 ≤ L')
    {σ' : Chamber (primVecs I L') d} (hσ' : σ'.sign (Pi.single k 1) = false)
    {q' : I → ℚ} (hq' : InChamber (primVecs I L') d σ' q')
    (hq : ∀ a ∈ primVecs I (mutScale B₀ k * L'), dotQ d a (mutDualPosQ B₀ k q') ≠ 0) :
    mutatedEval hB₀ hU k L' hL' σ' =
      initWallElem (hB₀.squareMatrixMutation k) (isUnit_det_squareMatrixMutation hB₀ hU k) L' k *
        mutGroupPos hB₀ hU k L'
          ⟨(canonicalDiagram hB₀ hU (mutScale B₀ k * L')).eval
              (chamberOfPoint (primVecs I (mutScale B₀ k * L')) d hq),
            canonicalDiagram_mem_boundedPos hB₀ hU k
              (le_trans hL' (le_mutScale_mul B₀ k L'))
              (pullback_pos_sign_ek hL' hσ' hq' hq)⟩ := by
  unfold mutatedEval
  have hnot : ¬ σ'.sign (Pi.single k 1) = true := by rw [hσ']; decide
  rw [dite_eq_right (fun h ↦ absurd h hnot)]
  dsimp only
  congr 1
  exact mutatedEval_pos_indep hB₀ hU k hL' hσ'
    (exists_pullback_pos hB₀ k L' σ').choose_spec.1 hq'
    (exists_pullback_pos hB₀ k L' σ').choose_spec.2 hq

end MutationPullbackSection

end TauCeti
