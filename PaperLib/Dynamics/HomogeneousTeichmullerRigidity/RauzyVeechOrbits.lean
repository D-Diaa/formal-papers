module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVeechPaths

/-!
# Rauzy–Veech Orbit Paths, Cylinder Bijection, Scale Invariance, and Infinite Recurrence

Connects iterated Rauzy–Veech induction `Dynamics.rauzyVeechIter` to finite combinatorial paths
from `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVeechPaths`:

1. **Orbit path encoding (`Dynamics.rvStepType`, `Dynamics.rvOrbitPath`)**: records the sequence of
   Type-0 / Type-1 steps of `(π, ℓ)` and recovers `rauzyVeechPermIter` and
   `rauzyVeechCocycleMatrix`.
2. **Cylinder bijection (`Dynamics.rauzyVeechIter_of_rvPathMat_mulVec`,
   `Dynamics.isInfinitelyRauzyInducible_rvPathMat_mulVec_iff`)**: multiplying a positive length
   vector `v` by `rvPathMat π p` produces a vector `x` whose first `p.length` Rauzy–Veech steps are
   tie-free, follow `p`, and land at `(rvPathPerm π p, v)`.
3. **Positive scalar homogeneity (`Dynamics.rauzyVeechIter_smul`,
   `Dynamics.rauzyVeechCocycleMatrix_smul`, `Dynamics.isInfinitelyRauzyInducible_smul`)**: scaling
   length vectors by `c > 0` leaves all combinatorial iterates and cocycle matrices invariant.
4. **Infinite winners and losers (`Dynamics.frequently_win_of_isInfinitelyRauzyInducible`,
   `Dynamics.frequently_lose_of_isInfinitelyRauzyInducible`,
   `Dynamics.exists_colSum_ge_of_isInfinitelyRauzyInducible`)**: along any infinitely Rauzy–Veech
   inducible orbit of an irreducible pair (`2 ≤ |𝒜|`), every label wins infinitely often, loses
   infinitely often, and drives every column sum unboundedly to `∞`.

## Main declarations

- `Dynamics.rvStepType`, `Dynamics.rvOrbitPath`, `Dynamics.rvPathPerm_rvOrbitPath`,
  `Dynamics.rvPathMat_rvOrbitPath`, `Dynamics.rvOrbitPath_add`, `Dynamics.rvOrbitPath_take_of_le`.
- `Dynamics.rauzyVeechIter_of_rvPathMat_mulVec`,
  `Dynamics.isInfinitelyRauzyInducible_rvPathMat_mulVec_iff`.
- `Dynamics.rauzyVeechIter_smul`, `Dynamics.rauzyVeechCocycleMatrix_smul`,
  `Dynamics.isInfinitelyRauzyInducible_smul`.
- `Dynamics.frequently_win_of_isInfinitelyRauzyInducible`,
  `Dynamics.frequently_lose_of_isInfinitelyRauzyInducible`,
  `Dynamics.exists_colSum_ge_of_isInfinitelyRauzyInducible`.
-/

@[expose] public section

open Filter Function Set
open scoped Matrix

namespace Dynamics

section DynamicsBridge

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Step type `Bool` of a single Rauzy–Veech step: `false` when
`ℓ (botRightLabel π) < ℓ (topRightLabel π)` (Type 0), `true` otherwise (Type 1). -/
noncomputable def rvStepType (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : Bool :=
  let := Classical.propDecidable
  if ℓ (botRightLabel π) < ℓ (topRightLabel π) then false else true

lemma rvStepType_of_typeZero {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (h : ℓ (botRightLabel π) < ℓ (topRightLabel π)) : rvStepType π ℓ = false := by
  dsimp only [rvStepType]; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

lemma rvStepType_of_typeOne {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (h : ℓ (topRightLabel π) < ℓ (botRightLabel π)) : rvStepType π ℓ = true := by
  dsimp only [rvStepType]; exact ite_eq_right_iff.mpr fun hc ↦ (not_lt.mpr h.le hc).elim

lemma rauzyVeechStep_fst_eq_rvStepPerm (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    (rauzyVeechStep π ℓ).1 = rvStepPerm π (rvStepType π ℓ) := by
  rw [rauzyVeechStep_def]; dsimp only [rvStepType]; split_ifs <;> rfl

lemma rauzyVeechMatrix_eq_rvStepMat (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechMatrix π ℓ = rvStepMat π (rvStepType π ℓ) := by
  rw [rauzyVeechMatrix_def]; dsimp only [rvStepType]; split_ifs <;> rfl

/-- Sequence of the first `k` Rauzy–Veech step types along the orbit of `(π, ℓ)`. -/
noncomputable def rvOrbitPath : ℕ → PermPair 𝒜 → (𝒜 → ℝ) → List Bool
  | 0, _, _ => []
  | k + 1, π, ℓ =>
      rvOrbitPath k π ℓ ++ [rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)]

@[simp, grind =] lemma rvOrbitPath_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvOrbitPath 0 π ℓ = [] := rfl

@[simp, grind =] lemma rvOrbitPath_succ (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvOrbitPath (k + 1) π ℓ =
      rvOrbitPath k π ℓ ++ [rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)] := rfl

@[simp] lemma length_rvOrbitPath (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    (rvOrbitPath k π ℓ).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [ih]

/-- `rvPathPerm` along `rvOrbitPath k π ℓ` recovers `rauzyVeechPermIter k π ℓ`. -/
@[simp] lemma rvPathPerm_rvOrbitPath (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvPathPerm π (rvOrbitPath k π ℓ) = rauzyVeechPermIter k π ℓ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [rvOrbitPath_succ, rvPathPerm_append, ih, rvPathPerm_cons, rvPathPerm_nil,
      rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]

/-- `rvPathMat` along `rvOrbitPath k π ℓ` recovers `rauzyVeechCocycleMatrix 0 k π ℓ`. -/
@[simp] lemma rvPathMat_rvOrbitPath (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvPathMat π (rvOrbitPath k π ℓ) = rauzyVeechCocycleMatrix 0 k π ℓ := by
  classical
  induction k with
  | zero =>
    rw [rvOrbitPath_zero, rvPathMat_nil, rauzyVeechCocycleMatrix_self]
  | succ m ih =>
    rw [rvOrbitPath_succ, rvPathMat_append, ih, rvPathPerm_rvOrbitPath,
      rvPathMat_cons, rvPathMat_nil_of_decidableEq, Matrix.mul_one,
      rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le m), rauzyVeechStepMatrix_def,
      rauzyVeechMatrix_eq_rvStepMat]

/-- Concatenation law for `rvOrbitPath` under shift `m + k`. -/
lemma rvOrbitPath_add (m k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvOrbitPath (m + k) π ℓ =
      rvOrbitPath m π ℓ ++
        rvOrbitPath k (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, rvOrbitPath_succ, ih, rvOrbitPath_succ, List.append_assoc]
    congr 2
    have h := rauzyVeechIter_add m r π ℓ
    rw [show rauzyVeechPermIter (m + r) π ℓ =
        rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) from
        congrArg Prod.fst h,
      show rauzyVeechLenIter (m + r) π ℓ =
        rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) from
        congrArg Prod.snd h]

/-- Prefix truncation of `rvOrbitPath`: `(rvOrbitPath k π ℓ).take j = rvOrbitPath j π ℓ` for
`j ≤ k`. -/
lemma rvOrbitPath_take_of_le {j k : ℕ} (hjk : j ≤ k) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    (rvOrbitPath k π ℓ).take j = rvOrbitPath j π ℓ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [rvOrbitPath_add, List.take_left' (length_rvOrbitPath j π ℓ)]

omit [Nonempty 𝒜] in
/-- Positivity of `B *ᵥ v` for nonnegative `B` with diagonal `≥ 1` and `IsPosLengthVec v`. -/
lemma isPosLengthVec_mulVec_of_nonneg_diag {B : Matrix 𝒜 𝒜 ℤ} (hnn : ∀ α β, 0 ≤ B α β)
    (hdiag : ∀ α, 1 ≤ B α α) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) :
    IsPosLengthVec (B.map (Int.cast : ℤ → ℝ) *ᵥ v) := fun α ↦ by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have h1 : (1 : ℝ) ≤ (B α α : ℝ) := by exact_mod_cast hdiag α
  have hpos : 0 < (B α α : ℝ) * v α := by nlinarith [hv α]
  exact hpos.trans_le (Finset.single_le_sum
    (fun β _ ↦ mul_nonneg (show (0 : ℝ) ≤ (B α β : ℝ) by exact_mod_cast hnn α β) (hv β).le)
    (Finset.mem_univ α))

/-- **Cylinder Bijection Lemma**: multiplying a positive length vector `v` by `rvPathMat π p`
produces a positive length vector `x` whose first `p.length` Rauzy–Veech steps are tie-free,
follow `p`, land at `(rvPathPerm π p, v)`, and produce cocycle matrix `rvPathMat π p`. -/
theorem rauzyVeechIter_of_rvPathMat_mulVec {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (p : List Bool) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) :
    let x := (rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v
    IsPosLengthVec x ∧
    (∀ k < p.length,
      rauzyVeechLenIter k π x (topRightLabel (rauzyVeechPermIter k π x)) ≠
        rauzyVeechLenIter k π x (botRightLabel (rauzyVeechPermIter k π x))) ∧
    rvOrbitPath p.length π x = p ∧
    rauzyVeechIter p.length π x = (rvPathPerm π p, v) ∧
    rauzyVeechCocycleMatrix 0 p.length π x = rvPathMat π p := by
  classical
  induction p generalizing π with
  | nil =>
    dsimp only
    have hx : (rvPathMat π []).map (Int.cast : ℤ → ℝ) *ᵥ v = v := by
      rw [rvPathMat_nil_of_decidableEq]
      have h1 : (1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [h1, Matrix.one_mulVec]
    rw [hx]
    refine ⟨hv, fun k hk ↦ by simp at hk, rfl, rfl, ?_⟩
    rw [List.length_nil, rauzyVeechCocycleMatrix_self, rvPathMat_nil]
  | cons b p' ih =>
    dsimp only
    let π₁ := rvStepPerm π b
    have hπ₁ : IsIrreduciblePermPair π₁ := isIrreduciblePermPair_rvStepPerm hπ hm b
    let y := (rvPathMat π₁ p').map (Int.cast : ℤ → ℝ) *ᵥ v
    obtain ⟨hy_pos, hy_tie, hy_path, hy_iter, hy_coc⟩ := ih hπ₁
    let x := (rvPathMat π (b :: p')).map (Int.cast : ℤ → ℝ) *ᵥ v
    have hx_eq : x = (rvStepMat π b).map (Int.cast : ℤ → ℝ) *ᵥ y := by
      have hmap_mul : ∀ A B : Matrix 𝒜 𝒜 ℤ,
          (A * B).map (Int.cast : ℤ → ℝ) =
            A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := fun A B ↦ by
        ext i j; simp [Matrix.mul_apply]
      simp only [x, y, π₁, rvPathMat_cons, hmap_mul, Matrix.mulVec_mulVec]
    have hx_pos : IsPosLengthVec x :=
      isPosLengthVec_mulVec_of_nonneg_diag (rvPathMat_nonneg π (b :: p'))
        (one_le_rvPathMat_diag hπ hm (b :: p')) hv
    have hne_lr := hπ.topRightLabel_ne_botRightLabel hm
    have hstep_tie_and_eq :
        x (topRightLabel π) ≠ x (botRightLabel π) ∧
        rvStepType π x = b ∧
        rauzyVeechStep π x = (π₁, y) := by
      cases b
      · have hx_eval : ∀ α, x α = if α = topRightLabel π
            then y (topRightLabel π) + y (botRightLabel π) else y α := fun α ↦ by
          rw [hx_eq, rvStepMat_false, elemAddMat_mulVec]; split_ifs with h <;> simp [h]
        have hlt : x (botRightLabel π) < x (topRightLabel π) := by
          rw [hx_eval (botRightLabel π), hx_eval (topRightLabel π)]
          simp only [hne_lr.symm, ↓reduceIte]
          linarith [hy_pos (topRightLabel π)]
        have hlen_eq : rvZeroLen π x = y := by
          ext α
          by_cases hα : α = topRightLabel π
          · subst hα
            rw [rvZeroLen_topRightLabel, hx_eval (topRightLabel π), hx_eval (botRightLabel π)]
            simp only [↓reduceIte, hne_lr.symm]
            ring
          · rw [rvZeroLen_of_ne π x hα, hx_eval α]
            simp only [hα, ↓reduceIte]
        exact ⟨hlt.ne', rvStepType_of_typeZero hlt,
          by rw [rauzyVeechStep_of_typeZero hlt, hlen_eq]; rfl⟩
      · have hx_eval : ∀ α, x α = if α = botRightLabel π
            then y (botRightLabel π) + y (topRightLabel π) else y α := fun α ↦ by
          rw [hx_eq, rvStepMat_true, elemAddMat_mulVec]; split_ifs with h <;> simp [h]
        have hlt : x (topRightLabel π) < x (botRightLabel π) := by
          rw [hx_eval (topRightLabel π), hx_eval (botRightLabel π)]
          simp only [hne_lr, ↓reduceIte]
          linarith [hy_pos (botRightLabel π)]
        have hlen_eq : rvZeroLen π.swap x = y := by
          ext α
          by_cases hα : α = botRightLabel π
          · subst hα
            rw [← topRightLabel_swap π, rvZeroLen_topRightLabel, topRightLabel_swap,
              botRightLabel_swap, hx_eval (botRightLabel π), hx_eval (topRightLabel π)]
            simp only [↓reduceIte, hne_lr]
            ring
          · rw [rvZeroLen_of_ne π.swap x (by simpa using hα), hx_eval α]
            simp only [hα, ↓reduceIte]
        exact ⟨hlt.ne, rvStepType_of_typeOne hlt,
          by rw [rauzyVeechStep_of_typeOne hlt, hlen_eq]; rfl⟩
    obtain ⟨hx_tie0, hx_type0, hx_step0⟩ := hstep_tie_and_eq
    have hshift : ∀ k : ℕ, rauzyVeechIter (1 + k) π x = rauzyVeechIter k π₁ y := fun k ↦ by
      rw [rauzyVeechIter_add 1 k π x]
      have h1 : rauzyVeechPermIter 1 π x = π₁ := congrArg Prod.fst hx_step0
      have h2 : rauzyVeechLenIter 1 π x = y := congrArg Prod.snd hx_step0
      rw [h1, h2]
    refine ⟨hx_pos, ?_, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => exact hx_tie0
      | succ r =>
        have h1 : r + 1 = 1 + r := by omega
        have hperm : rauzyVeechPermIter (r + 1) π x = rauzyVeechPermIter r π₁ y := by
          rw [rauzyVeechPermIter_def, h1, hshift r]; rfl
        have hlen : rauzyVeechLenIter (r + 1) π x = rauzyVeechLenIter r π₁ y := by
          rw [rauzyVeechLenIter_def, h1, hshift r]; rfl
        rw [hperm, hlen]
        exact hy_tie r (by simpa using hk)
    · rw [List.length_cons, show p'.length + 1 = 1 + p'.length by omega,
        rvOrbitPath_add 1 p'.length π x]
      have h1 : rauzyVeechPermIter 1 π x = π₁ := congrArg Prod.fst hx_step0
      have h2 : rauzyVeechLenIter 1 π x = y := congrArg Prod.snd hx_step0
      rw [h1, h2, hy_path]
      simp [hx_type0]
    · rw [List.length_cons, show p'.length + 1 = 1 + p'.length by omega, hshift p'.length, hy_iter]
      rfl
    · rw [← rvPathMat_rvOrbitPath, List.length_cons,
        show p'.length + 1 = 1 + p'.length by omega, rvOrbitPath_add 1 p'.length π x]
      have h1 : rauzyVeechPermIter 1 π x = π₁ := congrArg Prod.fst hx_step0
      have h2 : rauzyVeechLenIter 1 π x = y := congrArg Prod.snd hx_step0
      rw [h1, h2, hy_path]
      simp [hx_type0]

/-- Infinite Rauzy–Veech inducibility transfers cleanly across cylinder maps
`rvPathMat π p *ᵥ v`. -/
lemma isInfinitelyRauzyInducible_rvPathMat_mulVec_iff {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (p : List Bool) {v : 𝒜 → ℝ}
    (hv : IsPosLengthVec v) :
    IsInfinitelyRauzyInducible π ((rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v) ↔
      IsInfinitelyRauzyInducible (rvPathPerm π p) v := by
  let x := (rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v
  obtain ⟨hx_pos, hx_tie, _, hx_iter, _⟩ := rauzyVeechIter_of_rvPathMat_mulVec hπ hm p hv
  have hperm_p : rauzyVeechPermIter p.length π x = rvPathPerm π p := congrArg Prod.fst hx_iter
  have hlen_p : rauzyVeechLenIter p.length π x = v := congrArg Prod.snd hx_iter
  refine ⟨fun hx ↦ ?_, fun hv_ind ↦ ⟨hx_pos, fun k ↦ ?_⟩⟩
  · have hiter := hx.iter hπ hm p.length
    rwa [hperm_p, hlen_p] at hiter
  · by_cases hlt : k < p.length
    · exact hx_tie k hlt
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
      have hadd := rauzyVeechIter_add p.length r π x
      rw [show rauzyVeechPermIter (p.length + r) π x = rauzyVeechPermIter r (rvPathPerm π p) v by
          rw [rauzyVeechPermIter_def, hadd, hperm_p, hlen_p]; rfl,
        show rauzyVeechLenIter (p.length + r) π x = rauzyVeechLenIter r (rvPathPerm π p) v by
          rw [rauzyVeechLenIter_def, hadd, hperm_p, hlen_p]; rfl]
      exact hv_ind.2 r

/-- Positive scalar homogeneity of `rauzyVeechIter`. -/
theorem rauzyVeechIter_smul (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rauzyVeechIter k π (c • ℓ) =
      (rauzyVeechPermIter k π ℓ, c • rauzyVeechLenIter k π ℓ) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [rauzyVeechIter_succ, ih, rauzyVeechPermIter_succ, rauzyVeechLenIter_succ]
    let ρ := rauzyVeechPermIter m π ℓ
    let v := rauzyVeechLenIter m π ℓ
    have hlt_iff : (c • v) (botRightLabel ρ) < (c • v) (topRightLabel ρ) ↔
        v (botRightLabel ρ) < v (topRightLabel ρ) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_lt_mul_iff_right₀ hc
    have hzero_smul : ∀ π₀ : PermPair 𝒜, rvZeroLen π₀ (c • v) = c • rvZeroLen π₀ v := fun π₀ ↦ by
      ext α
      by_cases hα : α = topRightLabel π₀
      · subst hα; simp [rvZeroLen_topRightLabel, mul_sub]
      · simp [rvZeroLen_of_ne π₀ _ hα]
    rw [rauzyVeechStep_def, rauzyVeechStep_def]; dsimp only
    by_cases h : v (botRightLabel ρ) < v (topRightLabel ρ)
    · rw [ite_eq_left_iff.mpr (fun hc' ↦ (hc' (hlt_iff.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hc' ↦ (hc' h).elim), hzero_smul]
    · rw [ite_eq_right_iff.mpr (fun hc' ↦ (h (hlt_iff.mp hc')).elim),
        ite_eq_right_iff.mpr (fun hc' ↦ (h hc').elim), hzero_smul]

/-- Positive scalar homogeneity of `rauzyVeechStepMatrix`. -/
lemma rauzyVeechStepMatrix_smul (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rauzyVeechStepMatrix k π (c • ℓ) = rauzyVeechStepMatrix k π ℓ := by
  rw [rauzyVeechStepMatrix_def, rauzyVeechStepMatrix_def,
    rauzyVeechPermIter_def, rauzyVeechLenIter_def, rauzyVeechIter_smul k π ℓ hc]
  dsimp only
  rw [rauzyVeechMatrix_def, rauzyVeechMatrix_def]; dsimp only
  have hlt_iff :
      (c • rauzyVeechLenIter k π ℓ) (botRightLabel (rauzyVeechPermIter k π ℓ)) <
        (c • rauzyVeechLenIter k π ℓ) (topRightLabel (rauzyVeechPermIter k π ℓ)) ↔
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) <
        rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_iff_right₀ hc
  by_cases h : rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) <
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ))
  · rw [ite_eq_left_iff.mpr (fun hc' ↦ (hc' (hlt_iff.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hc' ↦ (hc' h).elim)]
  · rw [ite_eq_right_iff.mpr (fun hc' ↦ (h (hlt_iff.mp hc')).elim),
      ite_eq_right_iff.mpr (fun hc' ↦ (h hc').elim)]

/-- Positive scalar homogeneity of `rauzyVeechCocycleMatrix`. -/
theorem rauzyVeechCocycleMatrix_smul (m k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rauzyVeechCocycleMatrix m k π (c • ℓ) = rauzyVeechCocycleMatrix m k π ℓ := by
  induction k with
  | zero => rfl
  | succ r ih =>
    by_cases hrm : r < m
    · rw [rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hrm),
        rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hrm)]
    · rw [rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hrm),
        rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hrm), ih,
        rauzyVeechStepMatrix_smul r π ℓ hc]

/-- Positive scalar invariance of `IsInfinitelyRauzyInducible`. -/
theorem isInfinitelyRauzyInducible_smul {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {c : ℝ} (hc : 0 < c) :
    IsInfinitelyRauzyInducible π (c • ℓ) ↔ IsInfinitelyRauzyInducible π ℓ := by
  simp only [isInfinitelyRauzyInducible_iff, isPosLengthVec_iff, Pi.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun α ↦ mul_pos_iff_of_pos_left hc) (forall_congr' fun k ↦ ?_)
  rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, rauzyVeechIter_smul k π ℓ hc]
  dsimp only
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_mul_left_iff, hc.ne', or_false]

private lemma eventually_const_of_monotone_bdd {f : ℕ → ℕ} {T B : ℕ}
    (hmono : ∀ k ≥ T, f k ≤ f (k + 1)) (hbdd : ∀ k ≥ T, f k ≤ B) :
    ∃ T' ≥ T, ∀ k ≥ T', f k = f T' := by
  have hle : ∀ a b, T ≤ a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ r ih => exact ih.trans (hmono (a + r) (by omega))
  let S : Set ℕ := Set.range fun k : ℕ ↦ f (T + k)
  have hS_ne : S.Nonempty := ⟨f T, 0, by simp⟩
  have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨k, rfl⟩; exact hbdd (T + k) (by omega)⟩
  let M := sSup S
  have hM_mem : M ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨k₀, hk₀⟩ := hM_mem
  refine ⟨T + k₀, by omega, fun k hk ↦ le_antisymm ?_ (hle (T + k₀) k (by omega) hk)⟩
  have hfk_le : f k ≤ M := le_csSup hS_bdd ⟨k - T, by dsimp only; rw [Nat.add_sub_of_le (by omega)]⟩
  dsimp only at hk₀
  rw [← hk₀] at hfk_le
  exact hfk_le

omit [Nonempty 𝒜] in
private lemma card_filter_equiv_lt_orbits (e : 𝒜 ≃ Fin (Fintype.card 𝒜)) (k : ℕ)
    (hk : k ≤ Fintype.card 𝒜) :
    (Finset.univ.filter fun y : 𝒜 ↦ (e y : ℕ) < k).card = k := by
  trans (Finset.range k).card
  · exact Finset.card_bij (fun y _ ↦ (e y : ℕ))
      (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      (fun a _ b _ h ↦ e.injective (Fin.ext h))
      (fun r hr ↦ ⟨e.symm ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hr]⟩, by simp⟩)
  · exact Finset.card_range k

/-- Along any infinitely Rauzy–Veech inducible orbit of an irreducible pair (`2 ≤ |𝒜|`), every
label wins infinitely often. -/
theorem frequently_win_of_isInfinitelyRauzyInducible {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (u : 𝒜) (N : ℕ) :
    ∃ k ≥ N,
      rvStepWinner (rauzyVeechPermIter k π ℓ)
        (rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)) = u := by
  classical
  let win : ℕ → 𝒜 := fun k ↦
    rvStepWinner (rauzyVeechPermIter k π ℓ)
      (rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ))
  let lose : ℕ → 𝒜 := fun k ↦
    rvStepLoser (rauzyVeechPermIter k π ℓ)
      (rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ))
  let W : Set 𝒜 := {x : 𝒜 | ∃ M : ℕ, ∀ k ≥ M, win k ≠ x}
  by_contra hnot
  push Not at hnot
  have huW : u ∈ W := ⟨N, hnot⟩
  let Wfin : Finset 𝒜 := Finset.univ.filter fun x ↦ x ∈ W
  have hWne : Wfin.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huW⟩⟩
  have hT1_each : ∀ x ∈ Wfin, ∃ M : ℕ, ∀ k ≥ M, win k ≠ x := fun x hx ↦ (Finset.mem_filter.mp hx).2
  choose M_of hM_of using hT1_each
  let T₁ : ℕ := Wfin.attach.sup fun x ↦ M_of x.1 x.2
  have hno_win : ∀ k ≥ T₁, ∀ x ∈ W, win k ≠ x := by
    intro k hk x hx
    have hx' : x ∈ Wfin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hle : M_of x hx' ≤ T₁ := Finset.le_sup (f := fun y : {a // a ∈ Wfin} ↦ M_of y.1 y.2)
      (Finset.mem_attach Wfin ⟨x, hx'⟩)
    exact hM_of x hx' k (hle.trans hk)
  have hlen_const : ∀ x ∈ W, ∀ k ≥ T₁,
      rauzyVeechLenIter k π ℓ x = rauzyVeechLenIter T₁ π ℓ x := by
    intro x hx k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => rfl
    | succ r ih =>
      rw [Nat.add_succ, rauzyVeechLenIter_succ, ← ih]
      let ρ := rauzyVeechPermIter (T₁ + r) π ℓ
      let v := rauzyVeechLenIter (T₁ + r) π ℓ
      have hnw : win (T₁ + r) ≠ x := hno_win (T₁ + r) (by omega) x hx
      have htie := hind.2 (T₁ + r)
      rcases lt_or_gt_of_ne htie with hlt | hgt
      · have hne : x ≠ botRightLabel ρ := by
          intro heq; apply hnw; dsimp only [win, ρ, v]
          rw [rvStepType_of_typeOne hlt]; exact heq.symm
        rw [rauzyVeechStep_of_typeOne hlt]
        exact rvZeroLen_of_ne ρ.swap v (by simpa using hne)
      · have hne : x ≠ topRightLabel ρ := by
          intro heq; apply hnw; dsimp only [win, ρ, v]
          rw [rvStepType_of_typeZero hgt]; exact heq.symm
        rw [rauzyVeechStep_of_typeZero hgt]
        exact rvZeroLen_of_ne ρ v hne
  let cmin : ℝ := Wfin.inf' hWne fun x ↦ rauzyVeechLenIter T₁ π ℓ x
  have hcmin_pos : 0 < cmin :=
    (Finset.lt_inf'_iff hWne).mpr fun x _ ↦ hind.isPosLengthVec hπ hm T₁ x
  have hstep_dec : ∀ k : ℕ,
      ietTotalLength (rauzyVeechLenIter (k + 1) π ℓ) =
        ietTotalLength (rauzyVeechLenIter k π ℓ) - rauzyVeechLenIter k π ℓ (lose k) := fun k ↦ by
    rw [rauzyVeechLenIter_succ, ietTotalLength_rauzyVeechStep (hind.2 k)]
    rcases lt_or_gt_of_ne (hind.2 k) with hlt | hgt
    · rw [min_eq_left hlt.le]; dsimp only [lose]
      rw [rvStepType_of_typeOne hlt, rvStepLoser_true]
    · rw [min_eq_right hgt.le]; dsimp only [lose]
      rw [rvStepType_of_typeZero hgt, rvStepLoser_false]
  have hsum_dec : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, rauzyVeechLenIter (T₁ + k) π ℓ (lose (T₁ + k))) ≤
        ietTotalLength (rauzyVeechLenIter T₁ π ℓ) := by
    intro M
    have htel : ietTotalLength (rauzyVeechLenIter (T₁ + M) π ℓ) +
        (∑ k ∈ Finset.range M, rauzyVeechLenIter (T₁ + k) π ℓ (lose (T₁ + k))) =
        ietTotalLength (rauzyVeechLenIter T₁ π ℓ) := by
      induction M with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Nat.add_succ, hstep_dec (T₁ + r)]
        linarith
    have hnn := (hind.isPosLengthVec hπ hm (T₁ + M)).ietTotalLength_pos.le
    linarith
  have hfin_lose : ∃ T₂ ≥ T₁, ∀ k ≥ T₂, lose k ∉ W := by
    by_contra hall
    push Not at hall
    have hbuild : ∀ m : ℕ, ∃ S : Finset ℕ, S.card = m ∧ ∀ r ∈ S, lose (T₁ + r) ∈ W := by
      intro m
      induction m with
      | zero => exact ⟨∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | succ r ih =>
        obtain ⟨S, hSc, hSw⟩ := ih
        let B := if hne : S.Nonempty then S.max' hne + 1 else 0
        obtain ⟨k, hk, hkl⟩ := hall (T₁ + B) (by omega)
        refine ⟨insert (k - T₁) S, ?_, fun j hj ↦ ?_⟩
        · have hnot : k - T₁ ∉ S := fun hmem ↦ by
            have hle : k - T₁ ≤ S.max' ⟨k - T₁, hmem⟩ := Finset.le_max' S _ hmem
            have hB : B = S.max' ⟨k - T₁, hmem⟩ + 1 := by
              simp only [B, show S.Nonempty from ⟨k - T₁, hmem⟩, ↓reduceDIte]
            omega
          rw [Finset.card_insert_of_notMem hnot, hSc]
        · rcases Finset.mem_insert.mp hj with rfl | hjS
          · rwa [Nat.add_sub_of_le (by omega)]
          · exact hSw j hjS
    obtain ⟨m, hm_big⟩ := exists_nat_gt (ietTotalLength (rauzyVeechLenIter T₁ π ℓ) / cmin)
    obtain ⟨S, hSc, hSw⟩ := hbuild m
    let M := if hne : S.Nonempty then S.max' hne + 1 else 0
    have hS_sub : S ⊆ Finset.range M := fun j hj ↦ by
      rw [Finset.mem_range]
      have hle := Finset.le_max' S j hj
      have hM : M = S.max' ⟨j, hj⟩ + 1 := by
        simp only [M, show S.Nonempty from ⟨j, hj⟩, ↓reduceDIte]
      omega
    have hsum_ge : (m : ℝ) * cmin ≤
        ∑ k ∈ Finset.range M, rauzyVeechLenIter (T₁ + k) π ℓ (lose (T₁ + k)) := by
      calc (m : ℝ) * cmin
        _ = ∑ _j ∈ S, cmin := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, rauzyVeechLenIter (T₁ + j) π ℓ (lose (T₁ + j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [hlen_const (lose (T₁ + j)) (hSw j hj) (T₁ + j) (by omega)]
            exact Finset.inf'_le (f := fun x ↦ rauzyVeechLenIter T₁ π ℓ x)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSw j hj⟩)
        _ ≤ ∑ k ∈ Finset.range M, rauzyVeechLenIter (T₁ + k) π ℓ (lose (T₁ + k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦
              (hind.isPosLengthVec hπ hm (T₁ + k) _).le
    have hle_tot := hsum_ge.trans (hsum_dec M)
    have hgt_tot : ietTotalLength (rauzyVeechLenIter T₁ π ℓ) < (m : ℝ) * cmin :=
      (div_lt_iff₀ hcmin_pos).mp hm_big
    linarith
  obtain ⟨T₂, hT₂_ge, hno_lose⟩ := hfin_lose
  have hno_right : ∀ k ≥ T₂, ∀ x ∈ W,
      x ≠ topRightLabel (rauzyVeechPermIter k π ℓ) ∧
      x ≠ botRightLabel (rauzyVeechPermIter k π ℓ) := by
    intro k hk x hx
    have hnw := hno_win k (hT₂_ge.trans hk) x hx
    have hnl : lose k ≠ x := fun h ↦ hno_lose k hk (h ▸ hx)
    dsimp only [win, lose] at hnw hnl
    cases htype : rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)
    · rw [htype, rvStepWinner_false] at hnw
      rw [htype, rvStepLoser_false] at hnl
      exact ⟨Ne.symm hnw, Ne.symm hnl⟩
    · rw [htype, rvStepWinner_true] at hnw
      rw [htype, rvStepLoser_true] at hnl
      exact ⟨Ne.symm hnl, Ne.symm hnw⟩
  have hmono_top : ∀ x ∈ W, ∀ k ≥ T₂,
      ((rauzyVeechPermIter k π ℓ).top x : ℕ) ≤
        ((rauzyVeechPermIter (k + 1) π ℓ).top x : ℕ) := by
    intro x hx k hk
    rw [rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]
    have hnr := hno_right k hk x hx
    cases rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)
    · rw [rvStepPerm_false, rvZeroPerm_top]
    · rw [rvStepPerm_true, PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot,
        topRightLabel_swap]
      by_cases hle : ((rauzyVeechPermIter k π ℓ).top x : ℕ) ≤
          ((rauzyVeechPermIter k π ℓ).top (botRightLabel (rauzyVeechPermIter k π ℓ)) : ℕ)
      · rw [coe_rvCycle_of_le hle]
      · have hlt_m : ((rauzyVeechPermIter k π ℓ).top x : ℕ) + 1 < Fintype.card 𝒜 := by
          have := top_lt_card_sub_one_iff.mpr hnr.1; omega
        rw [coe_rvCycle_of_gt_of_lt (not_le.mp hle) hlt_m]; omega
  have hmono_bot : ∀ x ∈ W, ∀ k ≥ T₂,
      ((rauzyVeechPermIter k π ℓ).bot x : ℕ) ≤
        ((rauzyVeechPermIter (k + 1) π ℓ).bot x : ℕ) := by
    intro x hx k hk
    rw [rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]
    have hnr := hno_right k hk x hx
    cases rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)
    · rw [rvStepPerm_false, rvZeroPerm_bot_apply]
      by_cases hle : ((rauzyVeechPermIter k π ℓ).bot x : ℕ) ≤
          ((rauzyVeechPermIter k π ℓ).bot (topRightLabel (rauzyVeechPermIter k π ℓ)) : ℕ)
      · rw [coe_rvCycle_of_le hle]
      · have hlt_m : ((rauzyVeechPermIter k π ℓ).bot x : ℕ) + 1 < Fintype.card 𝒜 := by
          have := bot_lt_card_sub_one_iff.mpr hnr.2; omega
        rw [coe_rvCycle_of_gt_of_lt (not_le.mp hle) hlt_m]; omega
    · rw [rvStepPerm_true, PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top]
  have hconst_each : ∀ x ∈ Wfin, ∃ T' ≥ T₂, ∀ k ≥ T',
      ((rauzyVeechPermIter k π ℓ).top x : ℕ) = ((rauzyVeechPermIter T' π ℓ).top x : ℕ) ∧
      ((rauzyVeechPermIter k π ℓ).bot x : ℕ) = ((rauzyVeechPermIter T' π ℓ).bot x : ℕ) := by
    intro x hx
    have hxW : x ∈ W := (Finset.mem_filter.mp hx).2
    obtain ⟨Ta, hTa, hfa⟩ := eventually_const_of_monotone_bdd (hmono_top x hxW)
      (fun k _ ↦ ((rauzyVeechPermIter k π ℓ).top x).isLt.le)
    obtain ⟨Tb, hTb, hfb⟩ := eventually_const_of_monotone_bdd (hmono_bot x hxW)
      (fun k _ ↦ ((rauzyVeechPermIter k π ℓ).bot x).isLt.le)
    refine ⟨max Ta Tb, hTa.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    exact ⟨(hfa k ((le_max_left _ _).trans hk)).trans (hfa _ (le_max_left _ _)).symm,
      (hfb k ((le_max_right _ _).trans hk)).trans (hfb _ (le_max_right _ _)).symm⟩
  choose Tc hTc_ge hTc_eq using hconst_each
  let T₃ : ℕ := max T₂ (Wfin.attach.sup fun x ↦ Tc x.1 x.2)
  have hfix_W : ∀ x ∈ W, ∀ k ≥ T₃,
      ((rauzyVeechPermIter k π ℓ).top x : ℕ) = ((rauzyVeechPermIter T₃ π ℓ).top x : ℕ) ∧
      ((rauzyVeechPermIter k π ℓ).bot x : ℕ) = ((rauzyVeechPermIter T₃ π ℓ).bot x : ℕ) := by
    intro x hx k hk
    have hx' : x ∈ Wfin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hle : Tc x hx' ≤ T₃ := (Finset.le_sup (f := fun y : {a // a ∈ Wfin} ↦ Tc y.1 y.2)
      (Finset.mem_attach Wfin ⟨x, hx'⟩)).trans (le_max_right _ _)
    have h1 := hTc_eq x hx' k (hle.trans hk)
    have h2 := hTc_eq x hx' T₃ hle
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hT₃_ge : T₂ ≤ T₃ := le_max_left _ _
  have hlt_type0 : ∀ k ≥ T₃,
      rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ) = false →
      ∀ x ∈ W, ((rauzyVeechPermIter k π ℓ).bot x : ℕ) <
        ((rauzyVeechPermIter k π ℓ).bot (topRightLabel (rauzyVeechPermIter k π ℓ)) : ℕ) := by
    intro k hk htype x hx
    have hnr := hno_right k (hT₃_ge.trans hk) x hx
    have hbot_eq : ((rauzyVeechPermIter (k + 1) π ℓ).bot x : ℕ) =
        ((rauzyVeechPermIter k π ℓ).bot x : ℕ) :=
      ((hfix_W x hx (k + 1) (by omega)).2).trans (hfix_W x hx k hk).2.symm
    rw [rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm, htype, rvStepPerm_false,
      rvZeroPerm_bot_apply] at hbot_eq
    by_contra hnot
    push Not at hnot
    have hgt : ((rauzyVeechPermIter k π ℓ).bot (topRightLabel (rauzyVeechPermIter k π ℓ)) : ℕ) <
        ((rauzyVeechPermIter k π ℓ).bot x : ℕ) := lt_of_le_of_ne hnot fun heq ↦
      hnr.1 ((rauzyVeechPermIter k π ℓ).bot.injective (Fin.ext heq.symm))
    have hlt_m : ((rauzyVeechPermIter k π ℓ).bot x : ℕ) + 1 < Fintype.card 𝒜 := by
      have := bot_lt_card_sub_one_iff.mpr hnr.2; omega
    rw [coe_rvCycle_of_gt_of_lt hgt hlt_m] at hbot_eq
    omega
  have hlt_type1 : ∀ k ≥ T₃,
      rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ) = true →
      ∀ x ∈ W, ((rauzyVeechPermIter k π ℓ).top x : ℕ) <
        ((rauzyVeechPermIter k π ℓ).top (botRightLabel (rauzyVeechPermIter k π ℓ)) : ℕ) := by
    intro k hk htype x hx
    have hnr := hno_right k (hT₃_ge.trans hk) x hx
    have htop_eq : ((rauzyVeechPermIter (k + 1) π ℓ).top x : ℕ) =
        ((rauzyVeechPermIter k π ℓ).top x : ℕ) :=
      ((hfix_W x hx (k + 1) (by omega)).1).trans (hfix_W x hx k hk).1.symm
    rw [rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm, htype, rvStepPerm_true,
      PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot, topRightLabel_swap] at htop_eq
    by_contra hnot
    push Not at hnot
    have hgt : ((rauzyVeechPermIter k π ℓ).top (botRightLabel (rauzyVeechPermIter k π ℓ)) : ℕ) <
        ((rauzyVeechPermIter k π ℓ).top x : ℕ) := lt_of_le_of_ne hnot fun heq ↦
      hnr.2 ((rauzyVeechPermIter k π ℓ).top.injective (Fin.ext heq.symm))
    have hlt_m : ((rauzyVeechPermIter k π ℓ).top x : ℕ) + 1 < Fintype.card 𝒜 := by
      have := top_lt_card_sub_one_iff.mpr hnr.1; omega
    rw [coe_rvCycle_of_gt_of_lt hgt hlt_m] at htop_eq
    omega
  let ρ₃ := rauzyVeechPermIter T₃ π ℓ
  let mt : ℕ := Wfin.sup' hWne fun x ↦ (ρ₃.top x : ℕ)
  let mb : ℕ := Wfin.sup' hWne fun x ↦ (ρ₃.bot x : ℕ)
  obtain ⟨xt, hxt_mem, hxt_eq⟩ := Finset.exists_mem_eq_sup' hWne fun x ↦ (ρ₃.top x : ℕ)
  obtain ⟨xb, hxb_mem, hxb_eq⟩ := Finset.exists_mem_eq_sup' hWne fun x ↦ (ρ₃.bot x : ℕ)
  have hxt_mt : mt = (ρ₃.top xt : ℕ) := hxt_eq
  have hxb_mb : mb = (ρ₃.bot xb : ℕ) := hxb_eq
  have hxtW : xt ∈ W := (Finset.mem_filter.mp hxt_mem).2
  have hxbW : xb ∈ W := (Finset.mem_filter.mp hxb_mem).2
  have hmt_lt : mt < Fintype.card 𝒜 - 1 := by
    rw [hxt_mt]; exact top_lt_card_sub_one_iff.mpr (hno_right T₃ hT₃_ge xt hxtW).1
  have hmb_lt : mb < Fintype.card 𝒜 - 1 := by
    rw [hxb_mb]; exact bot_lt_card_sub_one_iff.mpr (hno_right T₃ hT₃_ge xb hxbW).2
  have hdown_top : ∀ y : 𝒜, (ρ₃.top y : ℕ) ≤ mt → y ∈ W := by
    intro y hy
    have hfix_y : ∀ k ≥ T₃, ((rauzyVeechPermIter k π ℓ).top y : ℕ) = (ρ₃.top y : ℕ) := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => rfl
      | succ r ih =>
        rw [Nat.add_succ, rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]
        cases htype : rvStepType (rauzyVeechPermIter (T₃ + r) π ℓ)
            (rauzyVeechLenIter (T₃ + r) π ℓ)
        · rw [rvStepPerm_false, rvZeroPerm_top]; exact ih
        · rw [rvStepPerm_true, PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot,
            topRightLabel_swap]
          have hlt := hlt_type1 (T₃ + r) (by omega) htype xt hxtW
          have htx := (hfix_W xt hxtW (T₃ + r) (by omega)).1
          have htx' : ((rauzyVeechPermIter (T₃ + r) π ℓ).top xt : ℕ) = mt := by
            rw [htx]; exact hxt_mt.symm
          rw [coe_rvCycle_of_le (by omega)]; exact ih
    refine ⟨T₃, fun k hk hwin ↦ ?_⟩
    dsimp only [win] at hwin
    cases htype : rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)
    · rw [htype, rvStepWinner_false] at hwin
      have h1 := hfix_y k hk
      have h2 : ((rauzyVeechPermIter k π ℓ).top y : ℕ) = Fintype.card 𝒜 - 1 := by
        rw [← hwin, coe_top_topRightLabel]
      omega
    · rw [htype, rvStepWinner_true] at hwin
      have h1 := hfix_y k hk
      have htx : ((rauzyVeechPermIter k π ℓ).top xt : ℕ) = mt := by
        rw [(hfix_W xt hxtW k hk).1]; exact hxt_mt.symm
      have hlt := hlt_type1 k hk htype xt hxtW
      rw [hwin] at hlt
      omega
  have hdown_bot : ∀ y : 𝒜, (ρ₃.bot y : ℕ) ≤ mb → y ∈ W := by
    intro y hy
    have hfix_y : ∀ k ≥ T₃, ((rauzyVeechPermIter k π ℓ).bot y : ℕ) = (ρ₃.bot y : ℕ) := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => rfl
      | succ r ih =>
        rw [Nat.add_succ, rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]
        cases htype : rvStepType (rauzyVeechPermIter (T₃ + r) π ℓ)
            (rauzyVeechLenIter (T₃ + r) π ℓ)
        · rw [rvStepPerm_false, rvZeroPerm_bot_apply]
          have hlt := hlt_type0 (T₃ + r) (by omega) htype xb hxbW
          have hbx : ((rauzyVeechPermIter (T₃ + r) π ℓ).bot xb : ℕ) = mb := by
            rw [(hfix_W xb hxbW (T₃ + r) (by omega)).2]; exact hxb_mb.symm
          rw [coe_rvCycle_of_le (by omega)]; exact ih
        · rw [rvStepPerm_true, PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top]; exact ih
    refine ⟨T₃, fun k hk hwin ↦ ?_⟩
    dsimp only [win] at hwin
    cases htype : rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)
    · rw [htype, rvStepWinner_false] at hwin
      have h1 := hfix_y k hk
      have hbx : ((rauzyVeechPermIter k π ℓ).bot xb : ℕ) = mb := by
        rw [(hfix_W xb hxbW k hk).2]; exact hxb_mb.symm
      have hlt := hlt_type0 k hk htype xb hxbW
      rw [hwin] at hlt
      omega
    · rw [htype, rvStepWinner_true] at hwin
      have h1 := hfix_y k hk
      have h2 : ((rauzyVeechPermIter k π ℓ).bot y : ℕ) = Fintype.card 𝒜 - 1 := by
        rw [← hwin, coe_bot_botRightLabel]
      omega
  have hW_top : W = {y : 𝒜 | (ρ₃.top y : ℕ) < mt + 1} := by
    ext y
    refine ⟨fun hy ↦ Nat.lt_succ_of_le (Finset.le_sup' (fun x ↦ (ρ₃.top x : ℕ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)),
      fun hy ↦ hdown_top y (Nat.lt_succ_iff.mp hy)⟩
  have hW_bot : W = {y : 𝒜 | (ρ₃.bot y : ℕ) < mb + 1} := by
    ext y
    refine ⟨fun hy ↦ Nat.lt_succ_of_le (Finset.le_sup' (fun x ↦ (ρ₃.bot x : ℕ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)),
      fun hy ↦ hdown_bot y (Nat.lt_succ_iff.mp hy)⟩
  have hmt_eq_mb : mt + 1 = mb + 1 := by
    have hft : (Finset.univ.filter fun y : 𝒜 ↦ (ρ₃.top y : ℕ) < mt + 1) =
        Finset.univ.filter fun y : 𝒜 ↦ (ρ₃.bot y : ℕ) < mb + 1 := by
      ext y
      have h1 : y ∈ {z : 𝒜 | (ρ₃.top z : ℕ) < mt + 1} ↔
          y ∈ {z : 𝒜 | (ρ₃.bot z : ℕ) < mb + 1} := by
        rw [← hW_top, ← hW_bot]
      simpa using h1
    have hc := congrArg Finset.card hft
    rw [card_filter_equiv_lt_orbits ρ₃.top (mt + 1) (by omega),
      card_filter_equiv_lt_orbits ρ₃.bot (mb + 1) (by omega)] at hc
    exact hc
  refine isIrreduciblePermPair_iff.mp (hind.isIrreduciblePermPair hπ hm T₃)
    (mt + 1) (by omega) (by omega) ?_
  change {y : 𝒜 | (ρ₃.top y : ℕ) < mt + 1} = {y : 𝒜 | (ρ₃.bot y : ℕ) < mt + 1}
  rw [← hW_top, hW_bot, ← hmt_eq_mb]

/-- Along any infinitely Rauzy–Veech inducible orbit of an irreducible pair (`2 ≤ |𝒜|`), every
label loses infinitely often. -/
theorem frequently_lose_of_isInfinitelyRauzyInducible {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (u : 𝒜) (N : ℕ) :
    ∃ k ≥ N,
      rvStepLoser (rauzyVeechPermIter k π ℓ)
        (rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)) = u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨k₀, hk₀, hwin₀⟩ := frequently_win_of_isInfinitelyRauzyInducible hπ hm hind u N
  have hwin_of_stay : ∀ (ρ : PermPair 𝒜) (b : Bool),
      (u = topRightLabel ρ ∨ u = botRightLabel ρ) → rvStepLoser ρ b ≠ u →
      rvStepWinner ρ b = u := fun ρ b hst hnl ↦ by
    cases b
    · rcases hst with h1 | h2
      · exact h1.symm
      · exact absurd h2.symm hnl
    · rcases hst with h1 | h2
      · exact absurd h1.symm hnl
      · exact h2.symm
  have hall_win : ∀ k ≥ k₀,
      rvStepWinner (rauzyVeechPermIter k π ℓ)
        (rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)) = u := by
    have hstay : ∀ k ≥ k₀,
        u = topRightLabel (rauzyVeechPermIter k π ℓ) ∨
        u = botRightLabel (rauzyVeechPermIter k π ℓ) := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero =>
        rw [Nat.add_zero]
        cases ht : rvStepType (rauzyVeechPermIter k₀ π ℓ) (rauzyVeechLenIter k₀ π ℓ)
        · rw [ht, rvStepWinner_false] at hwin₀; exact Or.inl hwin₀.symm
        · rw [ht, rvStepWinner_true] at hwin₀; exact Or.inr hwin₀.symm
      | succ r ih =>
        rw [Nat.add_succ, rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]
        have hwin_r := hwin_of_stay _ _ ih (hnot (k₀ + r) (by omega))
        rw [← hwin_r]
        exact rvStepWinner_mem_rightLabels_after _ _
    intro k hk
    exact hwin_of_stay _ _ (hstay k hk) (hnot k (hk₀.trans hk))
  have hne_exists : ∃ v : 𝒜, v ≠ u := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card 𝒜 ≤ 1 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card fun x _ ↦ Finset.mem_singleton.mpr (hall x)).trans (by simp)
    omega
  obtain ⟨v, hvu⟩ := hne_exists
  obtain ⟨k, hk, hkv⟩ := frequently_win_of_isInfinitelyRauzyInducible hπ hm hind v k₀
  exact hvu (hkv.symm.trans (hall_win k hk))

/-- Every column sum of `B * rauzyVeechCocycleMatrix 0 t π ℓ` grows unboundedly along any
infinitely Rauzy–Veech inducible orbit. -/
theorem exists_colSum_ge_of_isInfinitelyRauzyInducible {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {B : Matrix 𝒜 𝒜 ℤ} (hBnn : ∀ α β, 0 ≤ B α β)
    (hBd : ∀ α, 1 ≤ B α α) (s : 𝒜) (M : ℤ) :
    ∃ t : ℕ, M ≤ rvColSum (B * rauzyVeechCocycleMatrix 0 t π ℓ) s := by
  classical
  suffices hnat : ∀ m : ℕ, ∃ t : ℕ,
      (m : ℤ) ≤ rvColSum (B * rauzyVeechCocycleMatrix 0 t π ℓ) s by
    obtain ⟨t, ht⟩ := hnat (M.toNat)
    exact ⟨t, (Int.self_le_toNat M).trans ht⟩
  intro m
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    rw [rauzyVeechCocycleMatrix_self]
    have h1 : (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.mul_one]
    exact le_trans (by omega) (one_le_rvColSum_of_nonneg_diag hBnn hBd s)
  | succ r ih =>
    obtain ⟨t₀, ht₀⟩ := ih
    obtain ⟨k, hk, hkl⟩ := frequently_lose_of_isInfinitelyRauzyInducible hπ hm hind s t₀
    refine ⟨k + 1, ?_⟩
    have hB_k_nn : ∀ α β, 0 ≤ (B * rauzyVeechCocycleMatrix 0 k π ℓ) α β := fun α β ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun γ _ ↦
        mul_nonneg (hBnn α γ) (rauzyVeechCocycleMatrix_entry_nonneg 0 k π ℓ γ β)
    have hB_k_d : ∀ α, 1 ≤ (B * rauzyVeechCocycleMatrix 0 k π ℓ) α α := fun α ↦ by
      rw [Matrix.mul_apply]
      have hterm : 1 ≤ B α α * rauzyVeechCocycleMatrix 0 k π ℓ α α := by
        nlinarith [hBd α, hind.one_le_cocycleMatrix_diag hπ hm 0 k α]
      exact hterm.trans (Finset.single_le_sum
        (fun γ _ ↦ mul_nonneg (hBnn α γ) (rauzyVeechCocycleMatrix_entry_nonneg 0 k π ℓ γ α))
        (Finset.mem_univ α))
    have hmono : rvColSum (B * rauzyVeechCocycleMatrix 0 t₀ π ℓ) s ≤
        rvColSum (B * rauzyVeechCocycleMatrix 0 k π ℓ) s := by
      rw [← rauzyVeechCocycleMatrix_mul (Nat.zero_le t₀) hk π ℓ, ← Matrix.mul_assoc]
      refine rvColSum_le_mul_of_nonneg_diag
        (fun α β ↦ by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun γ _ ↦
            mul_nonneg (hBnn α γ) (rauzyVeechCocycleMatrix_entry_nonneg 0 t₀ π ℓ γ β))
        (rauzyVeechCocycleMatrix_entry_nonneg t₀ k π ℓ)
        (hind.one_le_cocycleMatrix_diag hπ hm t₀ k) s
    rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k), ← Matrix.mul_assoc,
      rauzyVeechStepMatrix_def, rauzyVeechMatrix_eq_rvStepMat, rvStepMat_def,
      ← hkl, rvColSum_mul_elemAddMat_self, hkl]
    have hwin_pos : 1 ≤ rvColSum (B * rauzyVeechCocycleMatrix 0 k π ℓ)
        (rvStepWinner (rauzyVeechPermIter k π ℓ)
          (rvStepType (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ))) :=
      one_le_rvColSum_of_nonneg_diag hB_k_nn hB_k_d _
    push_cast
    linarith

end DynamicsBridge

end Dynamics
