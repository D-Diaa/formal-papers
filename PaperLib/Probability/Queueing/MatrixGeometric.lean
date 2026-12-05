module

public import PaperLib.Probability.Queueing.HypoexponentialRate

/-!
# Infinite-Buffer Hypoexponential Queues and Matrix-Geometric Stationary Laws

State space $\mathcal{S}_\infty(J)$, continuous-time Markov generator kernel $Q_\infty$, global
balance equations, and existence, strict positivity, uniqueness, and Gelfand $\ell^1$ geometric
level decay of the matrix-geometric stationary distribution of the infinite-buffer
$M/\mathrm{Hypo}/1/\infty$ queue.

## Main declarations

* `ProbabilityTheory.HypoQueueInfState`, `ProbabilityTheory.hypoInfOffDiagRate`,
  `ProbabilityTheory.hypoInfOutgoingRate`, `ProbabilityTheory.hypoInfGen`.
* `ProbabilityTheory.IsHypoInfBalanced`, `ProbabilityTheory.hypoInfStationary`,
  `ProbabilityTheory.hypoInfLevelVec`, `ProbabilityTheory.hypoInfLevelProb`.
* `ProbabilityTheory.mul_eq_mul_hypoInfStationary_of_isHypoInfBalanced`,
  `ProbabilityTheory.hasSum_hypoInfStationary`,
  `ProbabilityTheory.isHypoInfBalanced_hypoInfStationary`,
  `ProbabilityTheory.existsUnique_hypoInfStationary`,
  `ProbabilityTheory.exists_hypoInfLevelVec_vecL1Norm_geometric_bound`,
  `ProbabilityTheory.exists_hypoInfLevelProb_geometric_bound`.
-/
@[expose] public section

section InfiniteBufferHypoexponentialQueue
open Filter Finset Matrix Topology

namespace ProbabilityTheory

/-- Countable state space $\mathcal{S}_\infty(J)$ of the $M/\mathrm{Hypo}/1/\infty$ queue: `none`
is empty, and `some (n, j)` is $n$ customers waiting plus $1$ in service at phase $j$. -/
abbrev HypoQueueInfState (J : ℕ) : Type := Option (ℕ × Fin J)

private lemma hasSum_three {α : Type*} (f : α → ℝ) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    HasSum f (f a + f b + f c) := by
  classical
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional α) (s := ({a, b, c} : Finset α))
    fun x hx ↦ hz x (fun h ↦ hx (by simp [h])) (fun h ↦ hx (by simp [h])) (fun h ↦ hx (by simp [h]))
  rwa [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
    ← add_assoc] at hs

section InfGeneralPhases
variable {J : ℕ}

/-- A function on `HypoQueueInfState J` vanishing at level `M` and above has an explicit finite
sum over `none` and levels `0, …, M - 1`. -/
lemma hasSum_hypoQueueInfState_of_ge_eq_zero (f : HypoQueueInfState J → ℝ) (M : ℕ)
    (hf : ∀ m ≥ M, ∀ k : Fin J, f (some (m, k)) = 0) :
    HasSum f (f none + ∑ m ∈ range M, ∑ k : Fin J, f (some (m, k))) := by
  let s : Finset (HypoQueueInfState J) :=
    insert none ((range M ×ˢ (univ : Finset (Fin J))).image some)
  have hs : HasSum f (∑ x ∈ s, f x) := hasSum_sum_of_ne_finset_zero fun x hx ↦ by
    rcases x with _ | ⟨m, k⟩
    · exact (hx (mem_insert_self _ _)).elim
    · refine hf m (not_lt.mp fun hm ↦ hx (mem_insert_of_mem ?_)) k
      exact mem_image_of_mem some (mem_product.mpr ⟨mem_range.mpr hm, mem_univ k⟩)
  have hval : ∑ x ∈ s, f x = f none + ∑ m ∈ range M, ∑ k : Fin J, f (some (m, k)) := by
    rw [sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h), sum_product]
  rwa [hval] at hs

/-- Total outgoing transition rate from each state of $M/\mathrm{Hypo}/1/\infty$. -/
def hypoInfOutgoingRate (lam : ℝ) (μ : Fin J → ℝ) : HypoQueueInfState J → ℝ
  | none => lam
  | some (_, j) => lam + μ j

/-- Outgoing transition rate from the empty state `none`. -/
@[simp, grind =] lemma hypoInfOutgoingRate_none (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfOutgoingRate lam μ none = lam := rfl

/-- Outgoing transition rate from a busy state `some (n, j)`. -/
@[simp, grind =] lemma hypoInfOutgoingRate_some (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) (j : Fin J) :
    hypoInfOutgoingRate lam μ (some (n, j)) = lam + μ j := rfl
end InfGeneralPhases

section InfNonemptyPhases
variable {J : ℕ} [NeZero J]

/-- Off-diagonal continuous-time transition rates of $M/\mathrm{Hypo}/1/\infty$. -/
def hypoInfOffDiagRate (lam : ℝ) (μ : Fin J → ℝ) : HypoQueueInfState J → HypoQueueInfState J → ℝ
  | none, none => 0
  | none, some (m, k) => if m = 0 ∧ k = 0 then lam else 0
  | some (n, j), none => if n = 0 ∧ j.val + 1 = J then μ j else 0
  | some (n, j), some (m, k) =>
      if m = n + 1 ∧ k = j then lam
      else if m = n ∧ j.val + 1 = k.val then μ j
      else if n = m + 1 ∧ j.val + 1 = J ∧ k = 0 then μ j else 0

/-- Off-diagonal transition rate from `none` to `none` vanishes. -/
@[simp, grind =] lemma hypoInfOffDiagRate_none_none (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfOffDiagRate lam μ none none = 0 := rfl

/-- Off-diagonal transition rate from `none` to `some (m, k)`. -/
@[simp, grind =] lemma hypoInfOffDiagRate_none_some (lam : ℝ) (μ : Fin J → ℝ) (m : ℕ) (k : Fin J) :
    hypoInfOffDiagRate lam μ none (some (m, k)) = if m = 0 ∧ k = 0 then lam else 0 := rfl

/-- Off-diagonal transition rate from `some (n, j)` to `none`. -/
@[simp, grind =] lemma hypoInfOffDiagRate_some_none (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) (j : Fin J) :
    hypoInfOffDiagRate lam μ (some (n, j)) none = if n = 0 ∧ j.val + 1 = J then μ j else 0 := rfl

/-- Off-diagonal transition rate from `some (n, j)` to `some (m, k)`. -/
@[simp, grind =] lemma hypoInfOffDiagRate_some_some (lam : ℝ) (μ : Fin J → ℝ)
    (n : ℕ) (j : Fin J) (m : ℕ) (k : Fin J) :
    hypoInfOffDiagRate lam μ (some (n, j)) (some (m, k)) = if m = n + 1 ∧ k = j then lam
      else if m = n ∧ j.val + 1 = k.val then μ j
      else if n = m + 1 ∧ j.val + 1 = J ∧ k = 0 then μ j else 0 := rfl

/-- Diagonal entries of `ProbabilityTheory.hypoInfOffDiagRate` vanish. -/
lemma hypoInfOffDiagRate_self (lam : ℝ) (μ : Fin J → ℝ) (x : HypoQueueInfState J) :
    hypoInfOffDiagRate lam μ x x = 0 := by
  rcases x with _ | ⟨n, j⟩; · rfl
  rw [hypoInfOffDiagRate_some_some, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Conservative transition rate kernel $Q_\infty$ of $M/\mathrm{Hypo}/1/\infty$. -/
def hypoInfGen (lam : ℝ) (μ : Fin J → ℝ) (x y : HypoQueueInfState J) : ℝ :=
  if x = y then -hypoInfOutgoingRate lam μ x else hypoInfOffDiagRate lam μ x y

/-- Definitional equation for `ProbabilityTheory.hypoInfGen`. -/
lemma hypoInfGen_def (lam : ℝ) (μ : Fin J → ℝ) (x y : HypoQueueInfState J) : hypoInfGen lam μ x y =
    if x = y then -hypoInfOutgoingRate lam μ x else hypoInfOffDiagRate lam μ x y := rfl

/-- Diagonal entry $Q_\infty(x, x) = -q_x$ of `ProbabilityTheory.hypoInfGen`. -/
@[simp, grind =] lemma hypoInfGen_self (lam : ℝ) (μ : Fin J → ℝ) (x : HypoQueueInfState J) :
    hypoInfGen lam μ x x = -hypoInfOutgoingRate lam μ x := by simp only [hypoInfGen_def, ↓reduceIte]

/-- Off-diagonal entry of `ProbabilityTheory.hypoInfGen` for distinct states $x \ne y$. -/
@[grind =] lemma hypoInfGen_of_ne (lam : ℝ) (μ : Fin J → ℝ) {x y : HypoQueueInfState J}
    (hxy : x ≠ y) : hypoInfGen lam μ x y = hypoInfOffDiagRate lam μ x y := by
  simp only [hypoInfGen_def, hxy, ↓reduceIte]

/-- Off-diagonal transition rates of `hypoInfGen` are nonnegative for $\lambda, \mu_j \ge 0$. -/
theorem hypoInfGen_nonneg_of_ne {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j)
    {x y : HypoQueueInfState J} (hxy : x ≠ y) : 0 ≤ hypoInfGen lam μ x y := by
  rw [hypoInfGen_of_ne lam μ hxy]; rcases x with _ | ⟨n, j⟩ <;> rcases y with _ | ⟨m, k⟩
  · exact le_rfl
  · rw [hypoInfOffDiagRate_none_some]; split_ifs <;> linarith
  · rw [hypoInfOffDiagRate_some_none]; split_ifs <;> linarith [hμ j]
  · rw [hypoInfOffDiagRate_some_some]; split_ifs <;> linarith [hμ j]

/-- Conservative row-sum property $\sum_y Q_\infty(x, y) = 0$ for every state $x$. -/
theorem hasSum_hypoInfGen_right (lam : ℝ) (μ : Fin J → ℝ) (x : HypoQueueInfState J) :
    HasSum (hypoInfGen lam μ x) 0 := by
  rcases x with _ | ⟨n, j⟩
  · have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := hypoInfGen lam μ none)
      (s := {none, some (0, (0 : Fin J))}) fun y hy ↦ by
        rcases y with _ | ⟨m, k⟩; · exact (hy (by simp)).elim
        rw [hypoInfGen_of_ne lam μ (by simp), hypoInfOffDiagRate_none_some]
        exact ite_eq_right fun ⟨hm, hk⟩ ↦ hy (by subst hm hk; simp)
    rw [sum_pair (by simp), hypoInfGen_self, hypoInfOutgoingRate_none,
      hypoInfGen_of_ne lam μ (by simp), hypoInfOffDiagRate_none_some, ite_eq_left ⟨rfl, rfl⟩,
      neg_add_cancel] at hs
    exact hs
  · let svc : HypoQueueInfState J := if hj : j.val + 1 < J then some (n, ⟨j.val + 1, hj⟩)
      else match n with | 0 => none | r + 1 => some (r, 0)
    have h12 : (some (n, j) : HypoQueueInfState J) ≠ some (n + 1, j) := by simp
    have h13 : (some (n, j) : HypoQueueInfState J) ≠ svc := by
      by_cases hj : j.val + 1 < J
      · simp [svc, hj, Fin.ext_iff]
      · rcases n with _ | r <;> simp [svc, hj]
    have h23 : (some (n + 1, j) : HypoQueueInfState J) ≠ svc := by
      by_cases hj : j.val + 1 < J
      · simp [svc, hj]
      · rcases n with _ | r
        · simp [svc, hj]
        · simp only [svc, hj, ↓reduceDIte, ne_eq, Option.some.injEq, Prod.mk.injEq]; omega
    have hs := hasSum_three (hypoInfGen lam μ (some (n, j))) h12 h13 h23 fun y hy1 hy2 hy3 ↦ by
      have hj_iff : j.val + 1 = J ↔ ¬ j.val + 1 < J := by have := j.isLt; omega
      rw [hypoInfGen_of_ne lam μ hy1.symm]; rcases y with _ | ⟨m, k⟩
      · rw [hypoInfOffDiagRate_some_none]; refine ite_eq_right fun ⟨hm, hjJ⟩ ↦ hy3 ?_
        subst hm; simp [svc, hj_iff.mp hjJ]
      · rw [hypoInfOffDiagRate_some_some, ite_eq_right fun ⟨hm, hk⟩ ↦ hy2 (by subst hm hk; rfl),
          ite_eq_right fun ⟨hm, hjk⟩ ↦ hy3 (by
            subst hm; have hj : j.val + 1 < J := hjk ▸ k.isLt
            simp [svc, hj, Fin.ext_iff, hjk.symm]),
          ite_eq_right fun ⟨hnm, hjJ, hk0⟩ ↦ hy3 (by subst hnm hk0; simp [svc, hj_iff.mp hjJ])]
    have hv2 : hypoInfGen lam μ (some (n, j)) (some (n + 1, j)) = lam := by
      rw [hypoInfGen_of_ne lam μ h12, hypoInfOffDiagRate_some_some, ite_eq_left ⟨rfl, rfl⟩]
    have hv3 : hypoInfGen lam μ (some (n, j)) svc = μ j := by
      rw [hypoInfGen_of_ne lam μ h13]; by_cases hj : j.val + 1 < J
      · simp [svc, hj]
      · have hjJ : j.val + 1 = J := by have := j.isLt; omega
        dsimp only [svc]; rw [dite_eq_right hj]; rcases n with _ | r
        · simp only [hypoInfOffDiagRate_some_none, hjJ, and_self, ↓reduceIte]
        · simp only [hypoInfOffDiagRate_some_some, hjJ, and_self,
            show r ≠ r + 1 + 1 by omega, show r ≠ r + 1 by omega, false_and, ↓reduceIte]
    rwa [hypoInfGen_self, hypoInfOutgoingRate_some, hv2, hv3,
      show -(lam + μ j) + lam + μ j = 0 by ring] at hs

/-- Level-$n$ phase slice of a state function $\nu : \mathcal{S}_\infty(J) \to \mathbb{R}$. -/
def hypoMeasureLevelVec (ν : HypoQueueInfState J → ℝ) : ℕ → Fin J → ℝ
  | 0 => fun j ↦ if j = 0 then ν none else 0
  | k + 1 => fun j ↦ ν (some (k, j))

/-- Level-$0$ phase slice of `ProbabilityTheory.hypoMeasureLevelVec` supported on phase $0$. -/
@[simp, grind =] lemma hypoMeasureLevelVec_zero (ν : HypoQueueInfState J → ℝ) (j : Fin J) :
    hypoMeasureLevelVec ν 0 j = if j = 0 then ν none else 0 := rfl

/-- Level-$(k + 1)$ phase slice of `ProbabilityTheory.hypoMeasureLevelVec`. -/
@[simp, grind =] lemma hypoMeasureLevelVec_succ (ν : HypoQueueInfState J → ℝ) (k : ℕ) (j : Fin J) :
    hypoMeasureLevelVec ν (k + 1) j = ν (some (k, j)) := rfl

/-- Explicit finite-sum evaluation of $\sum_x \nu(x) Q_\infty(x, y)$ at each state $y$. -/
def hypoInfBalanceResidual (lam : ℝ) (μ : Fin J → ℝ) (ν : HypoQueueInfState J → ℝ) :
    HypoQueueInfState J → ℝ
  | none =>
      let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
      μ jlast * ν (some (0, jlast)) - lam * ν none
  | some (n, j) =>
      let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
      lam * hypoMeasureLevelVec ν n j +
        (if hj : 0 < j.val then μ ⟨j.val - 1, by omega⟩ * ν (some (n, ⟨j.val - 1, by omega⟩))
        else μ jlast * ν (some (n + 1, jlast))) - (lam + μ j) * ν (some (n, j))

/-- Balance residual at the empty state `none`. -/
@[simp, grind =] lemma hypoInfBalanceResidual_none (lam : ℝ) (μ : Fin J → ℝ)
    (ν : HypoQueueInfState J → ℝ) : hypoInfBalanceResidual lam μ ν none =
      μ ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩ *
        ν (some (0, ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩)) - lam * ν none := rfl

/-- Balance residual at a busy state `some (n, j)` with nonzero phase $j > 0$. -/
lemma hypoInfBalanceResidual_some_of_pos (lam : ℝ) (μ : Fin J → ℝ) (ν : HypoQueueInfState J → ℝ)
    (n : ℕ) {j : Fin J} (hj : 0 < j.val) :
    hypoInfBalanceResidual lam μ ν (some (n, j)) = lam * hypoMeasureLevelVec ν n j +
      μ ⟨j.val - 1, by omega⟩ * ν (some (n, ⟨j.val - 1, by omega⟩)) -
      (lam + μ j) * ν (some (n, j)) := by simp only [hypoInfBalanceResidual, hj, ↓reduceDIte]

/-- Balance residual at a busy state `some (n, 0)` in initial service phase $0$. -/
lemma hypoInfBalanceResidual_some_zero (lam : ℝ) (μ : Fin J → ℝ) (ν : HypoQueueInfState J → ℝ)
    (n : ℕ) : hypoInfBalanceResidual lam μ ν (some (n, 0)) = lam * hypoMeasureLevelVec ν n 0 +
      μ ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩ *
        ν (some (n + 1, ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩)) -
      (lam + μ 0) * ν (some (n, 0)) := by
  simp only [hypoInfBalanceResidual, Fin.val_zero, lt_self_iff_false, ↓reduceDIte]

/-- Unconditional column-sum identity identifying $\sum_x \nu(x) Q_\infty(x, y)$ with
`ProbabilityTheory.hypoInfBalanceResidual`. -/
lemma hasSum_mul_hypoInfGen (lam : ℝ) (μ : Fin J → ℝ) (ν : HypoQueueInfState J → ℝ)
    (y : HypoQueueInfState J) : HasSum (fun x : HypoQueueInfState J ↦ ν x * hypoInfGen lam μ x y)
      (hypoInfBalanceResidual lam μ ν y) := by
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  have hjlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J)
  have hlast_iff : ∀ i : Fin J, i.val + 1 = J ↔ i = jlast := fun i ↦
    ⟨fun h ↦ Fin.ext (by dsimp only [jlast]; omega), fun h ↦ h ▸ hjlast⟩
  rcases y with _ | ⟨n, j⟩
  · have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (f := fun x ↦ ν x * hypoInfGen lam μ x none) (s := {some (0, jlast), none}) fun x hx ↦ by
        rcases x with _ | ⟨m, i⟩; · exact (hx (by simp)).elim
        rw [hypoInfGen_of_ne lam μ (by simp), hypoInfOffDiagRate_some_none,
          ite_eq_right fun ⟨hm, hi⟩ ↦ hx (by subst hm; rw [(hlast_iff i).mp hi]; simp), mul_zero]
    rw [sum_pair (by simp), hypoInfGen_of_ne lam μ (by simp), hypoInfOffDiagRate_some_none,
      ite_eq_left ⟨rfl, hjlast⟩, hypoInfGen_self, hypoInfOutgoingRate_none] at hs
    have hres : ν (some (0, jlast)) * μ jlast + ν none * -lam =
        hypoInfBalanceResidual lam μ ν none := by
      rw [hypoInfBalanceResidual_none]; dsimp only [jlast]; ring
    rwa [hres] at hs
  · let arr : HypoQueueInfState J := match n with | 0 => none | r + 1 => some (r, j)
    let svc : HypoQueueInfState J := if hj : 0 < j.val then some (n, ⟨j.val - 1, by omega⟩)
      else some (n + 1, jlast)
    have h12 : arr ≠ svc := by
      rcases n with _ | r
      · by_cases hj : 0 < j.val <;> simp [arr, svc, hj]
      · by_cases hj : 0 < j.val <;>
          simp only [arr, svc, hj, ↓reduceDIte, ne_eq, Option.some.injEq, Prod.mk.injEq] <;> omega
    have h13 : arr ≠ some (n, j) := by rcases n with _ | r <;> simp [arr]
    have h23 : svc ≠ some (n, j) := by
      by_cases hj : 0 < j.val
      · simp only [svc, hj, ↓reduceDIte, ne_eq, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
        omega
      · simp [svc, hj]
    have hs := hasSum_three (fun x ↦ ν x * hypoInfGen lam μ x (some (n, j))) h12 h13 h23
      fun x hx1 hx2 hx3 ↦ by
        rw [hypoInfGen_of_ne lam μ hx3]; rcases x with _ | ⟨m, i⟩
        · rw [hypoInfOffDiagRate_none_some, ite_eq_right fun ⟨hn0, _⟩ ↦ hx1 (by subst hn0; rfl),
            mul_zero]
        · rw [hypoInfOffDiagRate_some_some,
            ite_eq_right fun ⟨hnm, hji⟩ ↦ hx1 (by subst hnm hji; rfl),
            ite_eq_right fun ⟨hnm, hij⟩ ↦ hx2 (by
              subst hnm; have hj : 0 < j.val := by omega
              simp [svc, hj, Fin.ext_iff]; omega),
            ite_eq_right fun ⟨hmn, hiJ, hj0⟩ ↦ hx2 (by
              subst hmn hj0; simp [svc, (hlast_iff i).mp hiJ]), mul_zero]
    have hv1 : ν arr * hypoInfGen lam μ arr (some (n, j)) = lam * hypoMeasureLevelVec ν n j := by
      rw [hypoInfGen_of_ne lam μ h13]; rcases n with _ | r
      · simp only [arr, hypoInfOffDiagRate_none_some, true_and, hypoMeasureLevelVec_zero]
        split_ifs <;> ring
      · simp [arr, mul_comm]
    have hv2 : ν svc * hypoInfGen lam μ svc (some (n, j)) =
        if hj : 0 < j.val then μ ⟨j.val - 1, by omega⟩ * ν (some (n, ⟨j.val - 1, by omega⟩))
        else μ jlast * ν (some (n + 1, jlast)) := by
      rw [hypoInfGen_of_ne lam μ h23]; by_cases hj : 0 < j.val
      · simp only [svc, hj, ↓reduceDIte, hypoInfOffDiagRate_some_some, Nat.left_eq_add,
          one_ne_zero, false_and, ↓reduceIte, show j.val - 1 + 1 = j.val by omega, and_self,
          mul_comm]
      · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj); subst hj0
        simp only [svc, hj, ↓reduceDIte, hypoInfOffDiagRate_some_some, show n ≠ n + 1 + 1 by omega,
          show n ≠ n + 1 by omega, false_and, ↓reduceIte, hjlast, and_self, mul_comm]
    have hv3 : ν (some (n, j)) * hypoInfGen lam μ (some (n, j)) (some (n, j)) =
        -((lam + μ j) * ν (some (n, j))) := by
      rw [hypoInfGen_self, hypoInfOutgoingRate_some]; ring
    rw [hv1, hv2, hv3] at hs; have hres : lam * hypoMeasureLevelVec ν n j +
        (if hj : 0 < j.val then μ ⟨j.val - 1, by omega⟩ * ν (some (n, ⟨j.val - 1, by omega⟩))
          else μ jlast * ν (some (n + 1, jlast))) + -((lam + μ j) * ν (some (n, j))) =
        hypoInfBalanceResidual lam μ ν (some (n, j)) := by
      dsimp only [hypoInfBalanceResidual, jlast]; ring
    rwa [hres] at hs

/-- Global balance predicate $\sum_x \nu(x) Q_\infty(x, y) = 0$ on `HypoQueueInfState`. -/
def IsHypoInfBalanced (lam : ℝ) (μ : Fin J → ℝ) (ν : HypoQueueInfState J → ℝ) : Prop :=
  ∀ y : HypoQueueInfState J, HasSum (fun x : HypoQueueInfState J ↦ ν x * hypoInfGen lam μ x y) 0

/-- Definitional characterization of `ProbabilityTheory.IsHypoInfBalanced`. -/
@[simp, grind =] lemma isHypoInfBalanced_iff {lam : ℝ} {μ : Fin J → ℝ}
    {ν : HypoQueueInfState J → ℝ} : IsHypoInfBalanced lam μ ν ↔ ∀ y : HypoQueueInfState J,
      HasSum (fun x : HypoQueueInfState J ↦ ν x * hypoInfGen lam μ x y) 0 := Iff.rfl

/-- Equivalence of `ProbabilityTheory.IsHypoInfBalanced` with pointwise vanishing of
`ProbabilityTheory.hypoInfBalanceResidual`. -/
lemma isHypoInfBalanced_iff_hypoInfBalanceResidual {lam : ℝ} {μ : Fin J → ℝ}
    {ν : HypoQueueInfState J → ℝ} :
    IsHypoInfBalanced lam μ ν ↔ ∀ y : HypoQueueInfState J, hypoInfBalanceResidual lam μ ν y = 0 :=
  ⟨fun h y ↦ (hasSum_mul_hypoInfGen lam μ ν y).unique (h y),
    fun h y ↦ h y ▸ hasSum_mul_hypoInfGen lam μ ν y⟩

/-- Matrix-geometric stationary probability distribution $\widetilde{\eta}$ of
$M/\mathrm{Hypo}/1/\infty$. -/
noncomputable def hypoInfStationary (lam : ℝ) (μ : Fin J → ℝ) : HypoQueueInfState J → ℝ
  | none => 1 - hypoQueueUtilization lam μ
  | some (n, j) => (1 - hypoQueueUtilization lam μ) *
      (((hypoRateMatrix lam μ) ^ (n + 1)) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)) j

/-- Empty-state weight $\widetilde{\eta}(\mathrm{none}) = 1 - \rho(\lambda, \mu)$. -/
@[simp, grind =] lemma hypoInfStationary_none (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfStationary lam μ none = 1 - hypoQueueUtilization lam μ := rfl

/-- Busy-state weight of `ProbabilityTheory.hypoInfStationary` at `some (n, j)`. -/
@[simp, grind =] lemma hypoInfStationary_some (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) (j : Fin J) :
    hypoInfStationary lam μ (some (n, j)) = (1 - hypoQueueUtilization lam μ) *
      (((hypoRateMatrix lam μ) ^ (n + 1)) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)) j := rfl

/-- Matrix-entry form of `ProbabilityTheory.hypoInfStationary` at `some (n, j)`. -/
lemma hypoInfStationary_some_eq_pow_apply (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) (j : Fin J) :
    hypoInfStationary lam μ (some (n, j)) =
      (1 - hypoQueueUtilization lam μ) * ((hypoRateMatrix lam μ) ^ (n + 1)) j 0 := by
  rw [hypoInfStationary_some, mulVec_single_one]; rfl

/-- Level-$n$ phase probability vector $\widetilde{\boldsymbol{\eta}}(n, \cdot)$. -/
noncomputable def hypoInfLevelVec (lam : ℝ) (μ : Fin J → ℝ) : ℕ → Fin J → ℝ :=
  hypoMeasureLevelVec (hypoInfStationary lam μ)

/-- Definitional equation for `ProbabilityTheory.hypoInfLevelVec`. -/
lemma hypoInfLevelVec_def (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfLevelVec lam μ = hypoMeasureLevelVec (hypoInfStationary lam μ) := rfl

/-- Level-$0$ phase vector of `ProbabilityTheory.hypoInfLevelVec`. -/
@[simp, grind =] lemma hypoInfLevelVec_zero (lam : ℝ) (μ : Fin J → ℝ) (j : Fin J) :
    hypoInfLevelVec lam μ 0 j = if j = 0 then hypoInfStationary lam μ none else 0 := rfl

/-- Level-$(k + 1)$ phase vector of `ProbabilityTheory.hypoInfLevelVec`. -/
@[simp, grind =] lemma hypoInfLevelVec_succ (lam : ℝ) (μ : Fin J → ℝ) (k : ℕ) (j : Fin J) :
    hypoInfLevelVec lam μ (k + 1) j = hypoInfStationary lam μ (some (k, j)) := rfl

/-- Total stationary probability $\widetilde{\eta}_{\mathrm{lvl}}(n)$ of $n$ customers in system. -/
noncomputable def hypoInfLevelProb (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin J, hypoInfLevelVec lam μ n j

/-- Definitional evaluation of `ProbabilityTheory.hypoInfLevelProb`. -/
@[simp, grind =] lemma hypoInfLevelProb_apply (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) :
    hypoInfLevelProb lam μ n = ∑ j : Fin J, hypoInfLevelVec lam μ n j := rfl

/-- Empty-system level probability $\widetilde{\eta}_{\mathrm{lvl}}(0) = 1 - \rho(\lambda, \mu)$.
-/
lemma hypoInfLevelProb_zero (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfLevelProb lam μ 0 = 1 - hypoQueueUtilization lam μ := by
  simp only [hypoInfLevelProb_apply, hypoInfLevelVec_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    hypoInfStationary_none]

/-- One-step matrix-geometric recursion $\widetilde{\boldsymbol{\eta}}(n + 1, \cdot) =
\mathbf{R}(\lambda, \mu)\,\widetilde{\boldsymbol{\eta}}(n, \cdot)$. -/
lemma hypoInfLevelVec_succ_eq_hypoRateMatrix_mulVec (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) :
    hypoInfLevelVec lam μ (n + 1) = hypoRateMatrix lam μ *ᵥ hypoInfLevelVec lam μ n := by
  ext j; rcases n with _ | k
  · have h0 : hypoInfLevelVec lam μ 0 =
        (1 - hypoQueueUtilization lam μ) • Pi.single (0 : Fin J) (1 : ℝ) := by
      ext i; simp only [hypoInfLevelVec_zero, hypoInfStationary_none, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hypoInfLevelVec_succ, hypoInfStationary_some, pow_one, h0, mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
  · have hk : hypoInfLevelVec lam μ (k + 1) = (1 - hypoQueueUtilization lam μ) •
        (((hypoRateMatrix lam μ) ^ (k + 1)) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)) := by
      ext i; simp only [hypoInfLevelVec_succ, hypoInfStationary_some, Pi.smul_apply, smul_eq_mul]
    rw [hypoInfLevelVec_succ, hypoInfStationary_some, hk, mulVec_smul, mulVec_mulVec, ← pow_succ',
      Pi.smul_apply, smul_eq_mul]

/-- **Neuts' Matrix-Geometric Level Recursion** $\widetilde{\boldsymbol{\eta}}(n + 1, \cdot) =
\mathbf{R}(\lambda, \mu)^n \widetilde{\boldsymbol{\eta}}(1, \cdot)$. -/
theorem hypoInfLevelVec_succ_eq_hypoRateMatrix_pow_mulVec (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) :
    hypoInfLevelVec lam μ (n + 1) = (hypoRateMatrix lam μ ^ n) *ᵥ hypoInfLevelVec lam μ 1 := by
  induction n with
  | zero => simp only [pow_zero, one_mulVec]
  | succ n ih =>
    rw [hypoInfLevelVec_succ_eq_hypoRateMatrix_mulVec, ih, mulVec_mulVec, ← pow_succ']

/-- Inter-level completion flux identity $\mu_{J-1} \widetilde{\eta}(B, J - 1) = \lambda \sum_i
\widetilde{\boldsymbol{\eta}}(B, i)$ for $\lambda > 0$ and $\mu_j > 0$. -/
theorem mu_last_mul_hypoInfStationary_last {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (B : ℕ) :
    μ ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩ *
      hypoInfStationary lam μ (some (B, ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩)) =
      lam * ∑ i : Fin J, hypoInfLevelVec lam μ B i := by
  rw [← hypoInfLevelVec_succ, hypoInfLevelVec_succ_eq_hypoRateMatrix_mulVec]
  exact mu_last_mul_hypoRateMatrix_mulVec hlam hμ _

/-- Strict positivity $\widetilde{\eta}(x) > 0$ on every state under stability. -/
theorem hypoInfStationary_pos {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (x : HypoQueueInfState J) :
    0 < hypoInfStationary lam μ x := by
  rcases x with _ | ⟨n, j⟩
  · exact h.one_sub_utilization_pos
  · rw [hypoInfStationary_some_eq_pow_apply]
    have hpos := hypoRateMatrix_pos h.lam_pos h.mu_pos
    have hpow : ∀ m : ℕ, 0 < ((hypoRateMatrix lam μ) ^ (m + 1)) j 0 := fun m ↦ by
      induction m generalizing j with
      | zero => rw [pow_one]; exact hpos j 0
      | succ m ih =>
        rw [pow_succ', Matrix.mul_apply]
        exact sum_pos (fun k _ ↦ mul_pos (hpos j k) (ih k)) univ_nonempty
    exact mul_pos h.one_sub_utilization_pos (hpow n)

/-- Entrywise nonnegativity of `ProbabilityTheory.hypoInfLevelVec` under stability. -/
lemma hypoInfLevelVec_nonneg {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (n : ℕ) (j : Fin J) : 0 ≤ hypoInfLevelVec lam μ n j := by
  rcases n with _ | k
  · rw [hypoInfLevelVec_zero]; split_ifs
    · exact h.one_sub_utilization_pos.le
    · exact le_rfl
  · exact (hypoInfStationary_pos h (some (k, j))).le

/-- Identification of $\widetilde{\eta}_{\mathrm{lvl}}(n + 1)$ with `Matrix.vecL1Norm` of the
level-$(n + 1)$ phase vector under stability. -/
lemma hypoInfLevelProb_succ_eq_vecL1Norm {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (n : ℕ) :
    hypoInfLevelProb lam μ (n + 1) =
      PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ (n + 1)) := by
  rw [hypoInfLevelProb_apply, Matrix.vecL1Norm_eq_sum_of_nonneg (hypoInfLevelVec_nonneg h (n + 1))]

/-- Marginal phase occupancy $\sum_{n=0}^\infty \widetilde{\eta}(n, j) = \lambda \mu_j^{-1}$ under
stability. -/
theorem hasSum_hypoInfStationary_phase {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (j : Fin J) :
    HasSum (fun n : ℕ ↦ hypoInfStationary lam μ (some (n, j))) (lam * (μ j)⁻¹) := by
  let R := hypoRateMatrix lam μ; let U := 1 + lam • hypoDriftResolvent lam μ
  let ρ := hypoQueueUtilization lam μ; have hgeom := hasSum_hypoRateMatrix_pow h
  have hmul : HasSum (fun n : ℕ ↦ (R ^ n * R) j 0) ((U * R) j 0) := by
    simp only [Matrix.mul_apply]
    exact hasSum_sum fun k _ ↦ ((Pi.hasSum.mp (Pi.hasSum.mp hgeom j) k).mul_right (R k 0))
  have hUR : U * R = lam • hypoDriftResolvent lam μ := by
    have hsub : U - U * R = 1 := by
      simpa only [U, R, mul_sub, mul_one] using
        mul_eq_one_comm.mp (one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent h)
    calc U * R = U - (U - U * R) := by abel
      _ = lam • hypoDriftResolvent lam μ := by rw [hsub]; dsimp only [U]; abel
  have hval : (1 - ρ) * ((U * R) j 0) = lam * (μ j)⁻¹ := by
    rw [hUR, Matrix.smul_apply, smul_eq_mul, hypoDriftResolvent_apply, ite_eq_left (Fin.zero_le j),
      show ∑ m ∈ Ici (0 : Fin J), (μ m)⁻¹ = ∑ m,
      (μ m)⁻¹ from sum_congr (by ext m; simp only [mem_Ici, Fin.zero_le, mem_univ]) fun _ _ ↦ rfl]
    have hden := mul_inv_cancel₀ h.one_sub_utilization_pos.ne'
    have h1 : (1 - ρ) * (lam * ((μ j)⁻¹ * (1 + lam / (1 - ρ) * ∑ m, (μ m)⁻¹))) =
        lam * (μ j)⁻¹ * ((1 - ρ) + lam * ∑ m, (μ m)⁻¹) := by
      rw [div_eq_mul_inv]; linear_combination lam * (μ j)⁻¹ * lam * (∑ m, (μ m)⁻¹) * hden
    rw [h1]; dsimp only [ρ]; rw [← hypoQueueUtilization_apply]; ring
  rw [← hval]; refine (hmul.mul_left (1 - ρ)).congr_fun fun n ↦ ?_
  rw [hypoInfStationary_some_eq_pow_apply, pow_succ]

/-- Unit-mass normalization $\sum_x \widetilde{\eta}(x) = 1$ under stability. -/
theorem hasSum_hypoInfStationary {lam : ℝ} {μ : Fin J → ℝ} (h : IsHypoQueueUnderloaded lam μ) :
    HasSum (hypoInfStationary lam μ) 1 := by
  let f : (Σ _ : Fin J, ℕ) → ℝ := fun p ↦ hypoInfStationary lam μ (some (p.2, p.1))
  have hphase := hasSum_hypoInfStationary_phase h
  have hsumm : Summable f :=
    (summable_sigma_of_nonneg (f := f) fun p ↦ (hypoInfStationary_pos h _).le).mpr
      ⟨fun j ↦ (hphase j).summable, Summable.of_finite⟩
  have hsig : HasSum f (hypoQueueUtilization lam μ) := by
    have hs := HasSum.sigma_of_hasSum (f := f) (hasSum_fintype fun j : Fin J ↦ lam * (μ j)⁻¹)
      hphase hsumm
    rwa [← mul_sum, ← hypoQueueUtilization_apply] at hs
  have hsome : HasSum (fun p : ℕ × Fin J ↦ hypoInfStationary lam μ (some p))
      (hypoQueueUtilization lam μ) :=
    ((Equiv.sigmaEquivProd (Fin J) ℕ).trans (Equiv.prodComm (Fin J) ℕ)).hasSum_iff
      (f := fun p ↦ hypoInfStationary lam μ (some p)) |>.mp hsig
  have htot : HasSum (hypoInfStationary lam μ)
      (hypoQueueUtilization lam μ + hypoInfStationary lam μ none) :=
    (Equiv.optionEquivSumPUnit _).symm.hasSum_iff.mp
      (hsome.sum (hasSum_unique (fun _ : Unit ↦ hypoInfStationary lam μ none)))
  rwa [hypoInfStationary_none, add_comm, sub_add_cancel] at htot

/-- Unit-mass level normalization $\sum_{n=0}^\infty \widetilde{\eta}_{\mathrm{lvl}}(n) = 1$ under
stability. -/
theorem hasSum_hypoInfLevelProb {lam : ℝ} {μ : Fin J → ℝ} (h : IsHypoQueueUnderloaded lam μ) :
    HasSum (hypoInfLevelProb lam μ) 1 := by
  have hs := hasSum_sum fun j (_ : j ∈ univ) ↦ hasSum_hypoInfStationary_phase h j
  rw [← mul_sum, ← hypoQueueUtilization_apply] at hs
  rw [← hasSum_nat_add_iff' 1, sum_range_one, hypoInfLevelProb_zero,
    show 1 - (1 - hypoQueueUtilization lam μ) = hypoQueueUtilization lam μ by ring]
  exact hs.congr_fun fun k ↦ by simp only [hypoInfLevelProb_apply, hypoInfLevelVec_succ]

/-- Summability of the shifted level-probability tail $k \mapsto
\widetilde{\eta}_{\mathrm{lvl}}(M + k)$ under stability. -/
lemma summable_hypoInfLevelProb_add {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (M : ℕ) :
    Summable (fun k : ℕ ↦ hypoInfLevelProb lam μ (M + k)) :=
  (((hasSum_nat_add_iff' M).mpr (hasSum_hypoInfLevelProb h)).summable).congr
    fun k ↦ congr_arg (hypoInfLevelProb lam μ) (add_comm k M)

/-- Partial-sum complement identity $\sum_{n < M} \widetilde{\eta}_{\mathrm{lvl}}(n) = 1 -
\sum_{k=0}^\infty \widetilde{\eta}_{\mathrm{lvl}}(M + k)$ under stability. -/
theorem sum_range_hypoInfLevelProb_eq_one_sub_tsum {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (M : ℕ) :
    ∑ n ∈ range M, hypoInfLevelProb lam μ n = 1 - ∑' k : ℕ, hypoInfLevelProb lam μ (M + k) := by
  have h2 := ((hasSum_nat_add_iff' M).mpr (hasSum_hypoInfLevelProb h)).tsum_eq
  rw [show (fun k : ℕ ↦ hypoInfLevelProb lam μ (k + M)) = fun k ↦ hypoInfLevelProb lam μ (M + k)
    from funext fun k ↦ congr_arg (hypoInfLevelProb lam μ) (add_comm k M)] at h2
  linarith

private lemma hypoInfBalanceResidual_some_add_mulVec (lam : ℝ) (μ : Fin J → ℝ)
    (ν : HypoQueueInfState J → ℝ) (n : ℕ) (j : Fin J) :
    let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
    hypoInfBalanceResidual lam μ ν (some (n, j)) + ((hypoPhaseMatrix lam μ -
      lam • hypoRankOneRowZero J) *ᵥ hypoMeasureLevelVec ν (n + 1)) j =
      lam * hypoMeasureLevelVec ν n j + if j = 0 then μ jlast * hypoMeasureLevelVec ν (n + 2) jlast
        - lam * ∑ i, hypoMeasureLevelVec ν (n + 1) i else 0 := by
  intro jlast; rw [sub_mulVec, Pi.sub_apply, hypoPhaseMatrix_mulVec]; by_cases hj : 0 < j.val
  · have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
    have he0 : ((lam • hypoRankOneRowZero J) *ᵥ hypoMeasureLevelVec ν (n + 1)) j = 0 := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, hypoRankOneRowZero_apply, hj0, ↓reduceIte,
        smul_zero, zero_mul, sum_const_zero]
    rw [hypoInfBalanceResidual_some_of_pos lam μ ν n hj, dite_eq_left hj, ite_eq_right hj0, he0]
    simp only [hypoMeasureLevelVec_succ]; ring
  · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj); subst hj0
    have he0 : ((lam • hypoRankOneRowZero J) *ᵥ hypoMeasureLevelVec ν (n + 1)) 0 =
        lam * ∑ i, hypoMeasureLevelVec ν (n + 1) i := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, hypoRankOneRowZero_apply, ↓reduceIte,
        smul_eq_mul, mul_one, ← mul_sum]
    rw [hypoInfBalanceResidual_some_zero, dite_eq_right hj, ite_eq_left rfl, he0]
    simp only [hypoMeasureLevelVec_succ, jlast]; ring

private lemma isHypoInfBalanced_iff_level_rateMatrix {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (ν : HypoQueueInfState J → ℝ) :
    IsHypoInfBalanced lam μ ν ↔ ∀ n : ℕ, hypoMeasureLevelVec ν (n + 1) =
      ν none • (((hypoRateMatrix lam μ) ^ (n + 1)) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)) := by
  rw [isHypoInfBalanced_iff_hypoInfBalanceResidual]
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  set M := hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J; set R := hypoRateMatrix lam μ
  set u := hypoMeasureLevelVec ν; have h0_eq : u 0 = ν none • Pi.single (0 : Fin J) (1 : ℝ) := by
    ext j; simp only [u, hypoMeasureLevelVec_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hsum_sub : ∀ w : Fin J → ℝ, ∑ j, (M *ᵥ w) j = μ jlast * w jlast := fun w ↦ by
    have hd := dotProduct_mulVec (fun _ : Fin J ↦ (1 : ℝ)) M w
    simp only [dotProduct, one_mul, M, ones_vecMul_hypoPhaseMatrix_sub] at hd
    rw [hd, sum_eq_single jlast (fun i _ hi ↦ by
      rw [ite_eq_right fun h ↦ hi (Fin.ext (by dsimp [jlast]; omega)), zero_mul])
      (fun h ↦ (h (mem_univ jlast)).elim)]
    have hlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J); rw [ite_eq_left hlast]
  constructor
  · intro hstat
    have hflux : ∀ n, μ jlast * u (n + 1) jlast = lam * ∑ j, u n j := fun n ↦ by
      induction n with
      | zero =>
        have h0 := hstat none; rw [hypoInfBalanceResidual_none] at h0
        simp only [u, hypoMeasureLevelVec_zero, sum_ite_eq', mem_univ, ↓reduceIte,
          hypoMeasureLevelVec_succ, jlast]; linarith
      | succ n ih =>
        have hs := congr_arg (∑ j, · j) (funext (hypoInfBalanceResidual_some_add_mulVec lam μ ν n))
        simp only [sum_add_distrib, hstat (some (n, _)), zero_add, ← mul_sum, sum_ite_eq',
          mem_univ, ↓reduceIte] at hs
        rw [show ∑ x, ((hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) *ᵥ
          hypoMeasureLevelVec ν (n + 1)) x = μ jlast * u (n + 1) jlast from hsum_sub (u (n + 1))]
          at hs
        dsimp only [jlast, u] at hs ih ⊢; linarith
    have hstep : ∀ n, u (n + 1) = R *ᵥ u n := fun n ↦ by
      have hlin : M *ᵥ u (n + 1) = lam • u n := by
        ext j; have hrel := hypoInfBalanceResidual_some_add_mulVec lam μ ν n j
        have hfn := hflux (n + 1); dsimp only [jlast, u] at hrel hfn
        rw [hstat (some (n, j)), zero_add, hfn, sub_self, ite_self, add_zero] at hrel
        simpa only [Pi.smul_apply, smul_eq_mul] using hrel
      have hm := congr_arg (R *ᵥ ·) hlin
      rw [mulVec_mulVec, hypoRateMatrix_mul_hypoPhaseMatrix_sub hlam hμ, smul_mulVec, one_mulVec,
        mulVec_smul] at hm
      ext j; exact mul_left_cancel₀ hlam.ne' (congr_fun hm j)
    intro n; induction n with
    | zero => rw [hstep 0, h0_eq, pow_one, mulVec_smul]
    | succ n ih => rw [hstep (n + 1), ih, mulVec_smul, mulVec_mulVec, ← pow_succ']
  · intro hrec
    have hstep : ∀ n, u (n + 1) = R *ᵥ u n := fun n ↦ by
      rcases n with _ | m
      · rw [hrec 0, h0_eq, pow_one, mulVec_smul]
      · rw [hrec (m + 1), hrec m, mulVec_smul, mulVec_mulVec, ← pow_succ']
    intro y; rcases y with _ | ⟨n, j⟩
    · rw [hypoInfBalanceResidual_none]
      have hfl := mu_last_mul_hypoRateMatrix_mulVec hlam hμ (u 0); rw [← hstep 0] at hfl
      simp only [u, hypoMeasureLevelVec_succ, hypoMeasureLevelVec_zero, sum_ite_eq', mem_univ,
        ↓reduceIte] at hfl
      linarith
    · have hrel := hypoInfBalanceResidual_some_add_mulVec lam μ ν n j
      have hfl := mu_last_mul_hypoRateMatrix_mulVec hlam hμ (u (n + 1))
      rw [← hstep (n + 1)] at hfl; have hBR : (M *ᵥ u (n + 1)) j = lam * u n j := by
        rw [hstep n, mulVec_mulVec, hypoPhaseMatrix_sub_mul_hypoRateMatrix hlam hμ, smul_mulVec,
          one_mulVec, Pi.smul_apply, smul_eq_mul]
      change hypoInfBalanceResidual lam μ ν (some (n, j)) + (M *ᵥ u (n + 1)) j =
        lam * u n j + if j = 0 then μ jlast * u (n + 2) jlast - lam * ∑ i, u (n + 1) i else 0
        at hrel
      rw [hBR, hfl, sub_self, ite_self, add_zero] at hrel; linarith

/-- `hypoInfStationary` satisfies `IsHypoInfBalanced` under `IsHypoQueueUnderloaded`. -/
theorem isHypoInfBalanced_hypoInfStationary {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : IsHypoInfBalanced lam μ (hypoInfStationary lam μ) :=
  (isHypoInfBalanced_iff_level_rateMatrix h.lam_pos h.mu_pos _).mpr fun n ↦ by ext j; rfl

/-- Proportionality $(1 - \rho(\lambda, \mu)) \nu(x) = \nu(\varnothing) \widetilde{\eta}(x)$ for
every global balance solution $\nu$ when $\lambda > 0$ and $\mu_j > 0$. -/
theorem mul_eq_mul_hypoInfStationary_of_isHypoInfBalanced {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) {ν : HypoQueueInfState J → ℝ}
    (hstat : IsHypoInfBalanced lam μ ν) (x : HypoQueueInfState J) :
    (1 - hypoQueueUtilization lam μ) * ν x = ν none * hypoInfStationary lam μ x := by
  have hrec := (isHypoInfBalanced_iff_level_rateMatrix hlam hμ ν).mp hstat
  rcases x with _ | ⟨n, j⟩
  · rw [hypoInfStationary_none, mul_comm]
  · have hnj := congr_fun (hrec n) j
    simp only [hypoMeasureLevelVec_succ, Pi.smul_apply, smul_eq_mul] at hnj
    rw [hnj, hypoInfStationary_some]; ring

/-- **Uniqueness of the Normalized Stationary Law of $M/\mathrm{Hypo}/1/\infty$**. -/
theorem eq_hypoInfStationary_of_isHypoInfBalanced {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) {ν : HypoQueueInfState J → ℝ}
    (hstat : IsHypoInfBalanced lam μ ν) (hsum : HasSum ν 1) : ν = hypoInfStationary lam μ := by
  have hprop := mul_eq_mul_hypoInfStationary_of_isHypoInfBalanced h.lam_pos h.mu_pos hstat
  have h1 : HasSum (fun x ↦ (1 - hypoQueueUtilization lam μ) * ν x)
      (1 - hypoQueueUtilization lam μ) := by
    simpa only [mul_one] using hsum.mul_left (1 - hypoQueueUtilization lam μ)
  have h2 : HasSum (fun x ↦ ν none * hypoInfStationary lam μ x) (ν none) := by
    simpa only [mul_one] using (hasSum_hypoInfStationary h).mul_left (ν none)
  have hnone : ν none = 1 - hypoQueueUtilization lam μ :=
    ((h1.congr_fun fun x ↦ (hprop x).symm).unique h2).symm
  ext x; exact mul_left_cancel₀ h.one_sub_utilization_pos.ne' (hnone ▸ hprop x)

/-- Packaged existence and uniqueness of a unit-mass global balance distribution of
$M/\mathrm{Hypo}/1/\infty$ under `ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem existsUnique_hypoInfStationary {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    ∃! ν : HypoQueueInfState J → ℝ, IsHypoInfBalanced lam μ ν ∧ HasSum ν 1 :=
  ⟨hypoInfStationary lam μ, ⟨isHypoInfBalanced_hypoInfStationary h, hasSum_hypoInfStationary h⟩,
    fun _ ⟨hstat, hsum⟩ ↦ eq_hypoInfStationary_of_isHypoInfBalanced h hstat hsum⟩

/-- **Gelfand $\ell^1$ Exponential Decay of $M/\mathrm{Hypo}/1/\infty$ Queue-Length Levels**. -/
theorem exists_hypoInfLevelVec_vecL1Norm_geometric_bound {lam : ℝ} {μ : Fin J → ℝ} {p : ℝ}
    (hp : (hypoRateMatrix lam μ).realSpectralRadius < p) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ (n + 1)) ≤
      p ^ n * PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ 1) := by
  obtain ⟨N, hN1, hN⟩ := Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (hypoRateMatrix lam μ) hp
  refine ⟨N, hN1, fun n hn ↦ ?_⟩
  rw [hypoInfLevelVec_succ_eq_hypoRateMatrix_pow_mulVec]
  exact (Matrix.vecL1Norm_mulVec_le _ _).trans
    (mul_le_mul_of_nonneg_right (hN n hn) (PaperLib.Matrix.vecL1Norm_nonneg _))

/-- Scalar queue-length level geometric bound $\widetilde{\eta}_{\mathrm{lvl}}(n + 1) \le p^n
\widetilde{\eta}_{\mathrm{lvl}}(1)$ under `ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem exists_hypoInfLevelProb_geometric_bound {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) {p : ℝ}
    (hp : (hypoRateMatrix lam μ).realSpectralRadius < p) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      hypoInfLevelProb lam μ (n + 1) ≤ p ^ n * hypoInfLevelProb lam μ 1 := by
  obtain ⟨N, hN1, hN⟩ := exists_hypoInfLevelVec_vecL1Norm_geometric_bound hp
  refine ⟨N, hN1, fun n hn ↦ ?_⟩
  rw [hypoInfLevelProb_succ_eq_vecL1Norm h n, hypoInfLevelProb_succ_eq_vecL1Norm h 0]
  exact hN n hn
end InfNonemptyPhases

/-- Exact level-$0$ mass $\widetilde{\eta}_{\mathrm{lvl}}(0) = \frac{1}{2}$ at $J = 2$, $\lambda =
\frac{1}{4}$, $\mu = (1, 1)$. -/
theorem hypoInfLevelProb_two_quarter_one_zero :
    hypoInfLevelProb (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 0 = 1 / 2 := by
  rw [hypoInfLevelProb_zero, hypoQueueUtilization_apply, Fin.sum_univ_two]; norm_num

/-- Exact level-$1$ mass $\widetilde{\eta}_{\mathrm{lvl}}(1) = \frac{9}{32}$ at $J = 2$, $\lambda =
\frac{1}{4}$, $\mu = (1, 1)$. -/
theorem hypoInfLevelProb_two_quarter_one_one :
    hypoInfLevelProb (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 9 / 32 := by
  rw [hypoInfLevelProb_apply, Fin.sum_univ_two, hypoInfLevelVec_succ, hypoInfLevelVec_succ,
    hypoInfStationary_some_eq_pow_apply, hypoInfStationary_some_eq_pow_apply, pow_one,
    hypoRateMatrix_two_quarter_one_zero_zero, hypoRateMatrix_two_quarter_one_one_zero,
    hypoQueueUtilization_apply, Fin.sum_univ_two]; norm_num

/-- Non-vacuity witness for `ProbabilityTheory.IsHypoInfBalanced` on `Fin 2` with unit mass. -/
theorem exists_nontrivial_isHypoInfBalanced :
    ∃ (lam : ℝ) (μ : Fin 2 → ℝ) (ν : HypoQueueInfState 2 → ℝ),
      HasSum ν 1 ∧ IsHypoInfBalanced lam μ ν :=
  ⟨1 / 4, fun _ ↦ 1, hypoInfStationary (1 / 4) (fun _ ↦ 1),
    hasSum_hypoInfStationary isHypoQueueUnderloaded_two_quarter_one,
    isHypoInfBalanced_hypoInfStationary isHypoQueueUnderloaded_two_quarter_one⟩

/-- Non-tautology witness for `ProbabilityTheory.IsHypoInfBalanced` on `Fin 2` with unit mass. -/
theorem exists_nontrivial_not_isHypoInfBalanced :
    ∃ (lam : ℝ) (μ : Fin 2 → ℝ) (ν : HypoQueueInfState 2 → ℝ),
      HasSum ν 1 ∧ ¬ IsHypoInfBalanced lam μ ν := by
  refine ⟨1 / 4, fun _ ↦ 1, fun x ↦ if x = none then 1 else 0, hasSum_ite_eq none 1, ?_⟩
  rw [isHypoInfBalanced_iff_hypoInfBalanceResidual]; intro h
  have h0 := h none; rw [hypoInfBalanceResidual_none] at h0
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, mul_one] at h0; norm_num at h0
end ProbabilityTheory
end InfiniteBufferHypoexponentialQueue
