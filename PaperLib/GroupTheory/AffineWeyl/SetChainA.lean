module

public import PaperLib.GroupTheory.AffineWeyl.Action

/-!
# Type-$\mathbf{A}_n^{(1)}$ Set Chains, Inverse-Cartan Evaluations, and Permutation Orbit Closure

Set-chain generator words of affine type $\mathbf{A}_n^{(1)}$ on consecutive and wrap-around
blocks, closed-form evaluations via `AlgebraicGeometry.invCartanA` and shifted-parameter sums,
proper-subset orbit closure on $\Gamma_{\mathbf{A}}(\bm{\mu})$, interior agreement with type
$\mathbf{C}_n^{(1),t}$, and permutation-formula orbit closure over `Equiv.Perm (Fin (n + 1))`.

## Main declarations

- `AffineWeyl.shiftedMuA`, `AffineWeyl.two_mul_shiftedMuA_eq_cyc`,
  `AffineWeyl.reflA_apply_self_eq_add_shiftedMuA`, `AffineWeyl.shiftedMuA_comp_cyclicShiftPerm`,
  `AffineWeyl.sum_two_mul_shiftedMuA_range`: shifted parameters and cyclic telescoping sums.
- `AffineWeyl.jChainSweepA`, `AffineWeyl.jChainWordA`, `AffineWeyl.length_jChainWordA`,
  `AffineWeyl.mem_jChainWordA_bounds`, `AffineWeyl.wrapJChainWordA`: set-chain words and bounds.
- `AffineWeyl.sum_invCartanA_symm_eq_double_sum`, `AffineWeyl.blockUpdateA`,
  `AffineWeyl.blockChainEvalA`, `AffineWeyl.applyWordA_jChainWordA`,
  `AffineWeyl.blockChainEvalA_mem_orbitA`: finite-$\mathbf{A}_{l+1}$ inverse-Cartan telescoping
  and consecutive-block evaluation.
- `AffineWeyl.wrapBlockChainEvalA`, `AffineWeyl.applyWordA_wrapJChainWordA`,
  `AffineWeyl.consecBlockWordA`, `AffineWeyl.consecBlockShiftA`, `AffineWeyl.linearBlockOf`,
  `AffineWeyl.properSubsetEvalA`, `AffineWeyl.exists_word_applyWordA_eq_properSubsetEvalA`,
  `AffineWeyl.properSubsetEvalA_mem_orbitA`: wrap-around, multi-block, and proper-subset closure.
- `AffineWeyl.reflCt_eq_reflA_of_interior`, `AffineWeyl.applyWordCt_eq_applyWordA_of_interior`:
  interior reflection and word agreement between $\mathbf{C}_n^{(1),t}$ and $\mathbf{A}_n^{(1)}$.
- `AffineWeyl.shiftedMuPrefixSumA`, `AffineWeyl.permOrbitVecA`, `AffineWeyl.permOrbitVecA_one`,
  `AffineWeyl.permOrbitVecA_last`, `AffineWeyl.permOrbitVecA_mul_adjSwap`,
  `AffineWeyl.permOrbitVecA_mem_orbitA`, `AffineWeyl.embedBlockPerm`,
  `AffineWeyl.permOrbitVecA_embedBlockPerm_mem_orbitA`: permutation-formula orbit closure.
- `AffineWeyl.exists_jChainWordA_eval_witness`, `AffineWeyl.exists_permOrbitVecA_witness`:
  concrete non-vacuity witnesses at $n = 2$.
-/

@[expose] public section

namespace AffineWeyl

/-! ### Section 1: Shifted Parameters and Interior Reflection Agreement -/

/-- Shifted parameter $\mu_s^* = \mu_s - \frac{1}{2}\sum_{t} k_{st}\sigma_t$ for type
$\mathbf{A}_n^{(1)}$. -/
noncomputable def shiftedMuA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) : ℝ :=
  μ s - (1 / 2 : ℝ) * ∑ t : Fin (n + 1), (affineCartanA n s t : ℝ) * σ t

/-- Definitional unfolding of `AffineWeyl.shiftedMuA`. -/
theorem shiftedMuA_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    shiftedMuA μ σ s = μ s - (1 / 2 : ℝ) * ∑ t : Fin (n + 1), (affineCartanA n s t : ℝ) * σ t := rfl

/-- Doubling `shiftedMuA μ σ s` clears the factor `1 / 2`. -/
theorem two_mul_shiftedMuA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    2 * shiftedMuA μ σ s = 2 * μ s - ∑ t : Fin (n + 1), (affineCartanA n s t : ℝ) * σ t := by
  rw [shiftedMuA_def]; ring

/-- For `2 ≤ n`, `2 * shiftedMuA μ σ s` expands in terms of `cycPrev` and `cycNext`. -/
theorem two_mul_shiftedMuA_eq_cyc {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    2 * shiftedMuA μ σ s = 2 * μ s - 2 * σ s + σ (cycPrev n s) + σ (cycNext n s) := by
  rw [two_mul_shiftedMuA, affineCartanA_mulVec_apply hn]; ring

/-- For `2 ≤ n`, `shiftedMuA μ σ s` expands in terms of `cycPrev` and `cycNext`. -/
theorem shiftedMuA_eq_cyc {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    shiftedMuA μ σ s = μ s - σ s + (1 / 2 : ℝ) * (σ (cycPrev n s) + σ (cycNext n s)) := by
  have h := two_mul_shiftedMuA_eq_cyc hn μ σ s; linarith

/-- Evaluation of `reflA n μ s σ s` as `σ s + 2 * shiftedMuA μ σ s`. -/
theorem reflA_apply_self_eq_add_shiftedMuA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    reflA n μ s σ s = σ s + 2 * shiftedMuA μ σ s := by
  rw [reflA_apply_self, two_mul_shiftedMuA]; ring

private lemma affineCartanA_cyclicShiftPerm_eq (n : ℕ) (r s t : Fin (n + 1)) :
    affineCartanA n (cyclicShiftPerm n r s) (cyclicShiftPerm n r t) = affineCartanA n s t := by
  have hnext (a b : Fin (n + 1)) :
      cycNext n (cyclicShiftPerm n r a) = cyclicShiftPerm n r b ↔ cycNext n a = b := by
    rw [← show cyclicShiftPerm n r (cycNext n a) = cycNext n (cyclicShiftPerm n r a) by
      simpa [cycNext_def] using cyclicShiftPerm_next n r a]
    exact (cyclicShiftPerm n r).injective.eq_iff
  simp only [affineCartanA_apply, (cyclicShiftPerm n r).injective.eq_iff, hnext]

/-- Cyclic index shifts commute with `shiftedMuA`. -/
@[simp] theorem shiftedMuA_comp_cyclicShiftPerm {n : ℕ} (r : Fin (n + 1)) (μ σ : Fin (n + 1) → ℝ)
    (s : Fin (n + 1)) : shiftedMuA (μ ∘ cyclicShiftPerm n r) (σ ∘ cyclicShiftPerm n r) s =
      shiftedMuA μ σ (cyclicShiftPerm n r s) := by
  rw [shiftedMuA_def, shiftedMuA_def, Function.comp_apply]; congr 2
  rw [(Equiv.sum_comp (cyclicShiftPerm n r)
    (fun t ↦ (affineCartanA n (cyclicShiftPerm n r s) t : ℝ) * σ t)).symm]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Function.comp_apply, affineCartanA_cyclicShiftPerm_eq]

/-- Cyclic-shift equivariance for `applyWordA` over any generator word `w`. -/
theorem applyWordA_comp_cyclicShiftPerm_eq (n : ℕ) (r : Fin (n + 1)) (μ σ : Fin (n + 1) → ℝ)
    (w : List (Fin (n + 1))) :
    applyWordA n (μ ∘ cyclicShiftPerm n r) w (σ ∘ cyclicShiftPerm n r) =
      applyWordA n μ (w.map (cyclicShiftPerm n r)) σ ∘ cyclicShiftPerm n r := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [applyWordA_cons, List.map_cons, applyWordA_cons, ih]
    let τ := applyWordA n μ (w.map (cyclicShiftPerm n r)) σ
    ext k; simp only [Function.comp_apply, reflA_apply, (cyclicShiftPerm n r).injective.eq_iff]
    split_ifs with hki
    · subst hki; rw [(Equiv.sum_comp (cyclicShiftPerm n r)
        (fun t ↦ (affineCartanA n (cyclicShiftPerm n r k) t : ℝ) * τ t)).symm]
      exact congrArg (fun S ↦ 2 * μ (cyclicShiftPerm n r k) - S + τ (cyclicShiftPerm n r k))
        (Finset.sum_congr rfl fun t _ ↦ by rw [affineCartanA_cyclicShiftPerm_eq])
    · rfl
private lemma cycPrev_eq_sub_one {n : ℕ} {i : Fin (n + 1)} (hi : 0 < i.val) :
    cycPrev n i = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  ext; simp only [val_cycPrev]; have := i.isLt
  rw [show i.val + n = (i.val - 1) + (n + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
private lemma cycNext_eq_add_one {n : ℕ} {i : Fin (n + 1)} (hi : i.val < n) :
    cycNext n i = ⟨i.val + 1, by omega⟩ := by
  ext; simp only [val_cycNext, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]

/-- Telescoping sum of `2 * shiftedMuA μ σ` over `{j, …, j + m}` (`2 ≤ n`, `j + m ≤ n`). -/
theorem sum_two_mul_shiftedMuA_range {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    (j m : ℕ) (hjm : j + m ≤ n) :
    ∑ k : Fin (m + 1), 2 * shiftedMuA μ σ ⟨j + k.val, by omega⟩ =
      (∑ k : Fin (m + 1), 2 * μ ⟨j + k.val, by omega⟩) + σ (cycPrev n ⟨j, by omega⟩) -
        σ ⟨j, by omega⟩ - σ ⟨j + m, by omega⟩ + σ (cycNext n ⟨j + m, by omega⟩) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp only [Fin.val_zero, add_zero]
    rw [two_mul_shiftedMuA_eq_cyc hn]; ring
  | succ m ih =>
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1 + 1) ↦
        2 * shiftedMuA μ σ ⟨j + k.val, by omega⟩),
      Fin.sum_univ_castSucc (f := fun k : Fin (m + 1 + 1) ↦ 2 * μ ⟨j + k.val, by omega⟩)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev : cycPrev n ⟨j + (m + 1), by omega⟩ = ⟨j + m, by omega⟩ := by
      rw [cycPrev_eq_sub_one (by dsimp; omega)]; ext; dsimp
    have hnext : cycNext n ⟨j + m, by omega⟩ = ⟨j + (m + 1), by omega⟩ :=
      cycNext_eq_add_one (by dsimp; omega)
    rw [ih (by omega), two_mul_shiftedMuA_eq_cyc hn μ σ ⟨j + (m + 1), by omega⟩, hprev, hnext]; ring

/-- On any interior index `0 < i.val < n`, row `i` of `affineCartanCt n` equals row `i` of
`affineCartanA n`. -/
theorem affineCartanCt_apply_eq_affineCartanA_of_interior {n : ℕ} {i : Fin (n + 1)}
    (h0 : 0 < i.val) (hn_lt : i.val < n) (t : Fin (n + 1)) :
    affineCartanCt n i t = affineCartanA n i t := by
  have ht := t.isLt
  simp only [affineCartanCt_def, affineCartanA_def, Matrix.of_apply, Fin.ext_iff, val_cycNext]
  by_cases hit : i.val = t.val
  · simp [hit]
  · rw [ite_eq_right hit, ite_eq_right hit, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]
    by_cases ht_last : t.val = n
    · rw [ht_last, Nat.mod_self]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < n + 1)]; split_ifs <;> omega

/-- For any interior index `0 < i.val < n`, `reflCt n μ i = reflA n μ i`. -/
theorem reflCt_eq_reflA_of_interior {n : ℕ} (μ : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (h0 : 0 < i.val) (hn_lt : i.val < n) : reflCt n μ i = reflA n μ i := by
  ext σ j; simp only [reflCt_apply, reflA_apply]; split_ifs with hji
  · congr 2; exact Finset.sum_congr rfl fun t _ ↦ by
      rw [affineCartanCt_apply_eq_affineCartanA_of_interior h0 hn_lt t]
  · rfl

/-- `applyWordCt n μ w` agrees with `applyWordA n μ w` when `w` lies in `{1, …, n - 1}`. -/
theorem applyWordCt_eq_applyWordA_of_interior {n : ℕ} (μ σ : Fin (n + 1) → ℝ)
    {w : List (Fin (n + 1))} (hw : ∀ t ∈ w, 0 < t.val ∧ t.val < n) :
    applyWordCt n μ w σ = applyWordA n μ w σ := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨ht0, htn⟩ := hw t List.mem_cons_self
    rw [applyWordCt_cons, applyWordA_cons,
      ih (fun s hs ↦ hw s (List.mem_cons_of_mem t hs)), reflCt_eq_reflA_of_interior μ ht0 htn]

/-! ### Section 2: Type-$\mathbf{A}_n^{(1)}$ Set-Chain Words -/

/-- Single sweep word $W_J = \mathfrak{R}_{j+1}\cdots\mathfrak{R}_{j+l}
\mathfrak{R}_{j+l-2}\cdots\mathfrak{R}_j$ on $\{j, \dots, j + l\}$ (`j + l ≤ n`). -/
def jChainSweepA (n j l : ℕ) (hjl : j + l ≤ n) : List (Fin (n + 1)) :=
  (List.finRange l).map (fun k ↦ ⟨j + 1 + k.val, by omega⟩) ++
    ((List.finRange (l - 1)).map (fun k ↦ ⟨j + k.val, by omega⟩)).reverse

/-- Definitional unfolding of `AffineWeyl.jChainSweepA`. -/
theorem jChainSweepA_def (n j l : ℕ) (hjl : j + l ≤ n) :
    jChainSweepA n j l hjl = (List.finRange l).map (fun k ↦ ⟨j + 1 + k.val, by omega⟩) ++
      ((List.finRange (l - 1)).map (fun k ↦ ⟨j + k.val, by omega⟩)).reverse := rfl

/-- Length of `jChainSweepA n j l hjl` for `1 ≤ l`. -/
theorem length_jChainSweepA {n j l : ℕ} (hl : 1 ≤ l) (hjl : j + l ≤ n) :
    (jChainSweepA n j l hjl).length = 2 * l - 1 := by
  simp only [jChainSweepA_def, List.length_append, List.length_reverse, List.length_map,
    List.length_finRange]; omega

/-- Every generator in `jChainSweepA n j l hjl` lies in `{j, …, j + l}`. -/
theorem mem_jChainSweepA_bounds {n j l : ℕ} {hjl : j + l ≤ n} {t : Fin (n + 1)}
    (ht : t ∈ jChainSweepA n j l hjl) : j ≤ t.val ∧ t.val ≤ j + l := by
  rw [jChainSweepA_def, List.mem_append, List.mem_reverse] at ht
  rcases ht with ht | ht <;>
    (rcases List.mem_map.mp ht with ⟨k, _, rfl⟩; dsimp; have := k.isLt; omega)

/-- Type-$\mathbf{A}_n^{(1)}$ set-chain word $\mathfrak{R}_J$ on `{j, …, j + l}` (`j + l ≤ n`),
defined by the 5-case recursion on `l`. -/
def jChainWordA (n j l : ℕ) (hjl : j + l ≤ n) : List (Fin (n + 1)) := match l with
  | 0 => [⟨j, by omega⟩]
  | 1 => [⟨j, by omega⟩, ⟨j + 1, by omega⟩, ⟨j, by omega⟩]
  | 2 =>
    let w : List (Fin (n + 1)) := [⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j, by omega⟩]; w ++ w
  | 3 =>
    let w : List (Fin (n + 1)) :=
      [⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩, ⟨j + 1, by omega⟩, ⟨j, by omega⟩]
    w ++ w
  | l' + 4 =>
    let w := jChainSweepA n j (l' + 4) hjl; jChainWordA n (j + 2) l' (by omega) ++ (w ++ w)

@[simp] theorem jChainWordA_zero (n j : ℕ) (hjl : j + 0 ≤ n) :
    jChainWordA n j 0 hjl = [⟨j, by omega⟩] := rfl
@[simp] theorem jChainWordA_one (n j : ℕ) (hjl : j + 1 ≤ n) :
    jChainWordA n j 1 hjl = [⟨j, by omega⟩, ⟨j + 1, by omega⟩, ⟨j, by omega⟩] := rfl
@[simp] theorem jChainWordA_two (n j : ℕ) (hjl : j + 2 ≤ n) :
    jChainWordA n j 2 hjl = [⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j, by omega⟩,
      ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j, by omega⟩] := rfl
@[simp] theorem jChainWordA_three (n j : ℕ) (hjl : j + 3 ≤ n) : jChainWordA n j 3 hjl =
    [⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩, ⟨j + 1, by omega⟩, ⟨j, by omega⟩,
     ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩, ⟨j + 1, by omega⟩, ⟨j, by omega⟩] :=
  rfl
@[simp] theorem jChainWordA_add_four (n j l' : ℕ) (hjl : j + (l' + 4) ≤ n) :
    jChainWordA n j (l' + 4) hjl = jChainWordA n (j + 2) l' (by omega) ++
      (jChainSweepA n j (l' + 4) hjl ++ jChainSweepA n j (l' + 4) hjl) := rfl

/-- `jChainWordA` is proof-irrelevant in `hjl : j + l ≤ n`. -/
theorem jChainWordA_proof_irrel (n j l : ℕ) (h₁ h₂ : j + l ≤ n) :
    jChainWordA n j l h₁ = jChainWordA n j l h₂ := rfl

/-- The consecutive set-chain word `jChainWordA n j l hjl` has length `(l + 1) * (l + 2) / 2`. -/
@[simp] theorem length_jChainWordA (n j l : ℕ) (hjl : j + l ≤ n) :
    (jChainWordA n j l hjl).length = (l + 1) * (l + 2) / 2 := by
  induction l using Nat.strongRecOn generalizing j with
  | ind l ih =>
    match l with
    | 0 | 1 | 2 | 3 => rfl
    | l' + 4 =>
      rw [jChainWordA_add_four, List.length_append, List.length_append,
        ih l' (by omega) (j + 2) (by omega), length_jChainSweepA (by omega) hjl,
        show (l' + 4 + 1) * (l' + 4 + 2) = (l' + 1) * (l' + 2) + (4 * l' + 14) * 2 by ring,
        Nat.add_mul_div_right _ _ (by positivity)]; omega

/-- Every generator in `jChainWordA n j l hjl` belongs to `{j, …, j + l}`. -/
theorem mem_jChainWordA_bounds {n j l : ℕ} {hjl : j + l ≤ n} {t : Fin (n + 1)}
    (ht : t ∈ jChainWordA n j l hjl) : j ≤ t.val ∧ t.val ≤ j + l := by
  induction l using Nat.strongRecOn generalizing j with
  | ind l ih =>
    match l with
    | 0 => simp only [jChainWordA_zero, List.mem_singleton] at ht; subst ht; dsimp; omega
    | 1 =>
      simp only [jChainWordA_one, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> (dsimp; omega)
    | 2 =>
      simp only [jChainWordA_two, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
    | 3 =>
      simp only [jChainWordA_three, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
    | l' + 4 =>
      rw [jChainWordA_add_four, List.mem_append, List.mem_append] at ht
      rcases ht with ht | ht | ht
      · have h := ih l' (by omega) ht; omega
      · exact mem_jChainSweepA_bounds ht
      · exact mem_jChainSweepA_bounds ht

/-- Every generator in `jChainWordA n j l hjl` lies in `consecutiveFinset n j l`. -/
theorem mem_consecutiveFinset_of_mem_jChainWordA {n j l : ℕ} {hjl : j + l ≤ n} {t : Fin (n + 1)}
    (ht : t ∈ jChainWordA n j l hjl) : t ∈ consecutiveFinset n j l :=
  mem_consecutiveFinset.mpr (mem_jChainWordA_bounds ht)

/-- Wrap-around set-chain word $\mathfrak{R}_{J_0}$ on `{0, …, r₁} ∪ {r₂, …, n}`. -/
def wrapJChainWordA (n r₁ r₂ : ℕ) (hr₁₂ : r₁ + 1 < r₂) (hr₂ : r₂ ≤ n) : List (Fin (n + 1)) :=
  (jChainWordA n 0 (n + 1 + r₁ - r₂) (by omega)).map (cyclicShiftPerm n ⟨r₂, by omega⟩)

/-- Definitional unfolding of `AffineWeyl.wrapJChainWordA`. -/
theorem wrapJChainWordA_def (n r₁ r₂ : ℕ) (hr₁₂ : r₁ + 1 < r₂) (hr₂ : r₂ ≤ n) :
    wrapJChainWordA n r₁ r₂ hr₁₂ hr₂ =
      (jChainWordA n 0 (n + 1 + r₁ - r₂) (by omega)).map (cyclicShiftPerm n ⟨r₂, by omega⟩) := rfl

/-- Length of `wrapJChainWordA n r₁ r₂ hr₁₂ hr₂`. -/
@[simp] theorem length_wrapJChainWordA (n r₁ r₂ : ℕ) (hr₁₂ : r₁ + 1 < r₂) (hr₂ : r₂ ≤ n) :
    (wrapJChainWordA n r₁ r₂ hr₁₂ hr₂).length = (n + 2 + r₁ - r₂) * (n + 3 + r₁ - r₂) / 2 := by
  rw [wrapJChainWordA_def, List.length_map, length_jChainWordA,
    show n + 1 + r₁ - r₂ + 1 = n + 2 + r₁ - r₂ by omega,
    show n + 1 + r₁ - r₂ + 2 = n + 3 + r₁ - r₂ by omega]

/-- Every generator in `wrapJChainWordA n r₁ r₂ hr₁₂ hr₂` belongs to `{0, …, r₁} ∪ {r₂, …, n}`. -/
theorem mem_wrapJChainWordA_bounds {n r₁ r₂ : ℕ} {hr₁₂ : r₁ + 1 < r₂} {hr₂ : r₂ ≤ n}
    {t : Fin (n + 1)} (ht : t ∈ wrapJChainWordA n r₁ r₂ hr₁₂ hr₂) :
    t.val ≤ r₁ ∨ r₂ ≤ t.val := by
  rw [wrapJChainWordA_def, List.mem_map] at ht; rcases ht with ⟨m, hm, rfl⟩
  have hm_le := (mem_jChainWordA_bounds hm).2; simp only [val_cyclicShiftPerm_apply]
  by_cases hlt : m.val + r₂ < n + 1
  · right; rw [Nat.mod_eq_of_lt hlt]; omega
  · left; rw [show m.val + r₂ = (m.val + r₂ - (n + 1)) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

/-! ### Section 3: Inverse-Cartan Telescoping Identity and Set-Chain Evaluations -/

private lemma sum_ite_val_eq_fin {m : ℕ} (f : Fin m → ℝ) (k : ℕ) :
    ∑ b : Fin m, (if b.val = k then f b else 0) = if h : k < m then f ⟨k, h⟩ else 0 := by
  split_ifs with h
  · refine (Finset.sum_eq_single ⟨k, h⟩ (fun b _ hb ↦ ?_) fun hm ↦
      (hm (Finset.mem_univ _)).elim).trans (by simp)
    rw [ite_eq_right]; exact fun hv ↦ (hb (Fin.ext hv)).elim
  · exact Finset.sum_eq_zero fun b _ ↦ by rw [ite_eq_right]; have := b.isLt; omega
private lemma sum_ite_val_succ_eq_fin {m : ℕ} (f : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    ∑ b : Fin m, (if b.val + 1 = k then f b else 0) =
      if h : 0 < k then f ⟨k - 1, by omega⟩ else 0 := by
  split_ifs with h
  · refine (Finset.sum_eq_single ⟨k - 1, by omega⟩ (fun b _ hb ↦ ?_) fun hm ↦
      (hm (Finset.mem_univ _)).elim).trans (ite_eq_left (by dsimp; omega))
    rw [ite_eq_right]; exact fun hv ↦ (hb (Fin.ext (by dsimp; omega))).elim
  · exact Finset.sum_eq_zero fun b _ ↦ by rw [ite_eq_right]; omega
private lemma double_sum_anti_symm (g : ℕ → ℝ) {l m c : ℕ} (hmc : m + 2 * c = l + 2) :
    ∑ q ∈ Finset.range m,
      ((∑ k ∈ Finset.range (l + 1 - (q + c)), g k) - (∑ k ∈ Finset.range (q + c), g k)) = 0 := by
  let d : ℕ → ℝ := fun q ↦ (∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)
  change ∑ q ∈ Finset.range m, d (q + c) = 0
  have href : ∑ q ∈ Finset.range m, d (q + c) = ∑ q ∈ Finset.range m, d (l + 1 - c - q) := by
    rw [← Finset.sum_range_reflect (fun q ↦ d (q + c)) m]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [Finset.mem_range] at hq; congr 1; omega
  have hneg : ∑ q ∈ Finset.range m, d (l + 1 - c - q) = -(∑ q ∈ Finset.range m, d (q + c)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq; simp only [d, show l + 1 - (l + 1 - c - q) = q + c by omega,
      show l + 1 - (q + c) = l + 1 - c - q by omega]; ring
  linarith
private lemma double_sum_at_last (g : ℕ → ℝ) (l : ℕ) :
    ∑ q ∈ Finset.range (l + 1),
      ((∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)) =
      ∑ k ∈ Finset.range (l + 1), g k := by
  rw [Finset.sum_range_succ', double_sum_anti_symm g (by omega : l + 2 * 1 = l + 2)]; simp
private lemma double_sum_at_pred_last (g : ℕ → ℝ) {l : ℕ} (hl : 2 ≤ l) :
    ∑ q ∈ Finset.range l, ((∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)) =
      (∑ k ∈ Finset.range (l + 1), g k) + ((∑ k ∈ Finset.range l, g k) - g 0) := by
  let d : ℕ → ℝ := fun q ↦ (∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)
  change ∑ q ∈ Finset.range l, d q = _
  conv_lhs => rw [show l = (l - 2) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [show ∑ q ∈ Finset.range (l - 2), d (q + 1 + 1) = 0 from
    double_sum_anti_symm g (c := 2) (by omega)]; dsimp only [d]
  rw [Nat.sub_zero, show l + 1 - 1 = l by omega, Finset.range_zero, Finset.sum_empty,
    Finset.range_one, Finset.sum_singleton]; ring

/-- Exact algebraic identity between the finite-$\mathbf{A}_{l+1}$ inverse-Cartan symmetrized sum
and the telescoping double sum over `Finset.range`. -/
theorem sum_invCartanA_symm_eq_double_sum {l : ℕ} (f : ℕ → ℝ) (j : ℕ) (b : Fin (l + 1)) :
    ∑ t : Fin (l + 1), (AlgebraicGeometry.invCartanA (l + 1) b t : ℝ) *
      (f (j + t.val) + f (j + l - t.val)) = ∑ q ∈ Finset.range (b.val + 1),
        ((∑ k ∈ Finset.range (l + 1 - q), f (j + k)) - (∑ k ∈ Finset.range q, f (j + k))) := by
  let g : ℕ → ℝ := fun k ↦ f (j + k)
  let d : ℕ → ℝ := fun q ↦ (∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)
  let v : ℕ → ℝ := fun m ↦ ∑ q ∈ Finset.range (m + 1), d q
  have hv_succ (m : ℕ) : v (m + 1) = v m + d (m + 1) := by simp [v, Finset.sum_range_succ]
  have hdd {a : ℕ} (ha : a < l) : d a - d (a + 1) = g a + g (l - a) := by
    simp only [d, show l + 1 - a = (l - a) + 1 by omega, show l + 1 - (a + 1) = l - a by omega,
      Finset.sum_range_succ g (l - a), Finset.sum_range_succ g a]; ring
  have hAv (a : Fin (l + 1)) :
      ∑ c : Fin (l + 1), (AlgebraicGeometry.cartanMatrixA (l + 1) a c : ℝ) * v c.val =
        g a.val + g (l - a.val) := by
    have hterm (c : Fin (l + 1)) :
        (AlgebraicGeometry.cartanMatrixA (l + 1) a c : ℝ) * v c.val =
          (if c = a then 2 * v c.val else 0) + (if c.val + 1 = a.val then -v c.val else 0) +
          (if c.val = a.val + 1 then -v c.val else 0) := by
      rw [AlgebraicGeometry.cartanMatrixA_apply]; by_cases hca : c = a
      · subst hca; simp
      · rw [ite_eq_right (Ne.symm hca), ite_eq_right hca]
        push_cast; split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a),
      sum_ite_val_succ_eq_fin (fun c : Fin (l + 1) ↦ -v c.val) a.val a.isLt,
      sum_ite_val_eq_fin (fun c : Fin (l + 1) ↦ -v c.val) (a.val + 1)]
    have ha_lt := a.isLt; by_cases hl0 : l = 0
    · subst hl0; rw [dite_eq_right (by omega : ¬ 0 < a.val),
        dite_eq_right (by omega : ¬ a.val + 1 < 0 + 1), show a.val = 0 by omega]; simp [v, d]; ring
    · by_cases ha0 : a.val = 0
      · simp only [ha0, lt_irrefl, dite_false, zero_add, dite_eq_left (by omega : 1 < l + 1),
          Nat.sub_zero]
        have hv0 : v 0 = d 0 := by simp [v]
        have hv1 := hv_succ 0; have hd01 := hdd (Nat.pos_of_ne_zero hl0)
        rw [zero_add, Nat.sub_zero] at hd01; linarith
      · by_cases hal : a.val = l
        · rw [dite_eq_left (Nat.pos_of_ne_zero ha0), dite_eq_right (by omega : ¬ a.val + 1 < l + 1)]
          dsimp only; rw [hal, Nat.sub_self]
          have hvl : v l = ∑ k ∈ Finset.range (l + 1), g k := double_sum_at_last g l
          have hvl_step : v l = v (l - 1) + d l := by
            simpa [show l - 1 + 1 = l by omega] using hv_succ (l - 1)
          have hdl : d l = g 0 - ∑ k ∈ Finset.range l, g k := by
            simp only [d, show l + 1 - l = 1 by omega, Finset.range_one, Finset.sum_singleton]
          have hgl := Finset.sum_range_succ g l; linarith
        · rw [dite_eq_left (Nat.pos_of_ne_zero ha0), dite_eq_left (by omega : a.val + 1 < l + 1)]
          have hv1 : v a.val = v (a.val - 1) + d a.val := by
            simpa [show a.val - 1 + 1 = a.val by omega] using hv_succ (a.val - 1)
          have hv2 := hv_succ a.val; have hda := hdd (by omega : a.val < l); linarith
  have hinv_v : ∑ t : Fin (l + 1), (AlgebraicGeometry.invCartanA (l + 1) b t : ℝ) *
      (g t.val + g (l - t.val)) = v b.val := by
    simp_rw [← hAv, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinv (c : Fin (l + 1)) : ∑ t : Fin (l + 1),
        (AlgebraicGeometry.invCartanA (l + 1) b t : ℝ) *
          ((AlgebraicGeometry.cartanMatrixA (l + 1) t c : ℝ) * v c.val) =
          (if b = c then (1 : ℝ) else 0) * v c.val := by
      rw [show ∑ t : Fin (l + 1), (AlgebraicGeometry.invCartanA (l + 1) b t : ℝ) *
            ((AlgebraicGeometry.cartanMatrixA (l + 1) t c : ℝ) * v c.val) =
          (∑ t : Fin (l + 1), (AlgebraicGeometry.invCartanA (l + 1) b t : ℝ) *
            (AlgebraicGeometry.cartanMatrixA (l + 1) t c : ℝ)) * v c.val by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      congr 1; have hQ := congrFun₂ (AlgebraicGeometry.invCartanA_mul_cartanMatrixA (l + 1)) b c
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hQ
      have hR := congrArg (Rat.cast : ℚ → ℝ) hQ; push_cast at hR
      simpa [apply_ite (Rat.cast : ℚ → ℝ)] using hR
    simp_rw [hinv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    exact ite_eq_left (Finset.mem_univ b)
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hinv_v
  have := t.isLt; simp only [g, show j + (l - t.val) = j + l - t.val by omega]

/-- Finite-$\mathbf{A}_{l+1}$ block update of `σ` on `{j, …, j + l}` (`j + l ≤ n`) with respect
to an arbitrary shifted-parameter vector `μStar : Fin (n + 1) → ℝ`. -/
noncomputable def blockUpdateA {n : ℕ} (μStar σ : Fin (n + 1) → ℝ) (j l : ℕ) (hjl : j + l ≤ n)
    (s : Fin (n + 1)) : ℝ :=
  if hs : j ≤ s.val ∧ s.val ≤ j + l then
    σ s + 2 * ∑ t : Fin (l + 1),
      (AlgebraicGeometry.invCartanA (l + 1) ⟨s.val - j, by omega⟩ t : ℝ) *
        (μStar ⟨j + t.val, by omega⟩ + μStar ⟨j + l - t.val, by omega⟩)
  else σ s

/-- Definitional unfolding of `AffineWeyl.blockUpdateA`. -/
theorem blockUpdateA_def {n : ℕ} (μStar σ : Fin (n + 1) → ℝ) (j l : ℕ) (hjl : j + l ≤ n)
    (s : Fin (n + 1)) : blockUpdateA μStar σ j l hjl s = if hs : j ≤ s.val ∧ s.val ≤ j + l then
      σ s + 2 * ∑ t : Fin (l + 1),
        (AlgebraicGeometry.invCartanA (l + 1) ⟨s.val - j, by omega⟩ t : ℝ) *
          (μStar ⟨j + t.val, by omega⟩ + μStar ⟨j + l - t.val, by omega⟩)
    else σ s := rfl

theorem blockUpdateA_of_notMem {n : ℕ} (μStar σ : Fin (n + 1) → ℝ) (j l : ℕ) (hjl : j + l ≤ n)
    {s : Fin (n + 1)} (hs : s ∉ consecutiveFinset n j l) : blockUpdateA μStar σ j l hjl s = σ s :=
  dite_eq_right (mt mem_consecutiveFinset.mpr hs)

theorem blockUpdateA_of_mem {n : ℕ} (μStar σ : Fin (n + 1) → ℝ) (j l : ℕ) (hjl : j + l ≤ n)
    {s : Fin (n + 1)} (hs : j ≤ s.val ∧ s.val ≤ j + l) :
    blockUpdateA μStar σ j l hjl s = σ s + 2 * ∑ t : Fin (l + 1),
      (AlgebraicGeometry.invCartanA (l + 1) ⟨s.val - j, by omega⟩ t : ℝ) *
        (μStar ⟨j + t.val, by omega⟩ + μStar ⟨j + l - t.val, by omega⟩) := dite_eq_left hs

theorem blockUpdateA_eq_double_sum {n : ℕ} (μStar σ : Fin (n + 1) → ℝ) (j l : ℕ)
    (hjl : j + l ≤ n) {s : Fin (n + 1)} (hs : j ≤ s.val ∧ s.val ≤ j + l) :
    let g : ℕ → ℝ := fun k ↦ if hk : j + k < n + 1 then μStar ⟨j + k, hk⟩ else 0
    blockUpdateA μStar σ j l hjl s = σ s + 2 * ∑ q ∈ Finset.range (s.val - j + 1),
      ((∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)) := by
  intro g; rw [blockUpdateA_of_mem μStar σ j l hjl hs]
  let f : ℕ → ℝ := fun m ↦ if hm : m < n + 1 then μStar ⟨m, hm⟩ else 0
  rw [show ∑ t : Fin (l + 1), (AlgebraicGeometry.invCartanA (l + 1) ⟨s.val - j, by omega⟩ t : ℝ) *
        (μStar ⟨j + t.val, by omega⟩ + μStar ⟨j + l - t.val, by omega⟩) =
      ∑ t : Fin (l + 1), (AlgebraicGeometry.invCartanA (l + 1) ⟨s.val - j, by omega⟩ t : ℝ) *
        (f (j + t.val) + f (j + l - t.val)) from Finset.sum_congr rfl fun t _ ↦ by
      have := t.isLt; simp only [f, dite_eq_left (by omega : j + t.val < n + 1),
        dite_eq_left (by omega : j + l - t.val < n + 1)],
    sum_invCartanA_symm_eq_double_sum f j ⟨s.val - j, by omega⟩]

/-- Closed-form consecutive-block set-chain evaluation vector for type $\mathbf{A}_n^{(1)}$. -/
noncomputable def blockChainEvalA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (j l : ℕ) (hjl : j + l ≤ n) :
    Fin (n + 1) → ℝ := blockUpdateA (shiftedMuA μ σ) σ j l hjl

/-- Definitional unfolding of `AffineWeyl.blockChainEvalA`. -/
theorem blockChainEvalA_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (j l : ℕ) (hjl : j + l ≤ n) :
    blockChainEvalA μ σ j l hjl = blockUpdateA (shiftedMuA μ σ) σ j l hjl := rfl

private lemma applyWordA_eq_of_notMem {n : ℕ} (μ σ : Fin (n + 1) → ℝ) {w : List (Fin (n + 1))}
    {s : Fin (n + 1)} (hs : s ∉ w) : applyWordA n μ w σ s = σ s := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.mem_cons, not_or] at hs; rw [applyWordA_cons, reflA_apply_ne n μ hs.1, ih hs.2]
private lemma cycPrev_not_in_proper_block {n j l : ℕ} (hjl : j + l ≤ n) (hl : l < n) :
    ¬ (j ≤ (cycPrev n ⟨j, by omega⟩).val ∧ (cycPrev n ⟨j, by omega⟩).val ≤ j + l) := by
  simp only [val_cycPrev]; by_cases hj0 : j = 0
  · subst hj0; rw [zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]; omega
  · rw [show j + n = (j - 1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
private lemma cycNext_not_in_proper_block {n j l : ℕ} (hjl : j + l ≤ n) (hl : l < n) :
    ¬ (j ≤ (cycNext n ⟨j + l, by omega⟩).val ∧ (cycNext n ⟨j + l, by omega⟩).val ≤ j + l) := by
  simp only [val_cycNext]; by_cases hlast : j + l = n
  · rw [hlast, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega : j + l + 1 < n + 1)]; omega
private def ascChainAux (n j m : ℕ) (hjm : j + m ≤ n + 1) : List (Fin (n + 1)) :=
  match m with | 0 => [] | m' + 1 => ⟨j + m', by omega⟩ :: ascChainAux n j m' (by omega)
private lemma map_finRange_reverse_eq_ascChainAux (n j m : ℕ) (hjm : j + m ≤ n + 1) :
    ((List.finRange m).map (fun k ↦ (⟨j + k.val, by omega⟩ : Fin (n + 1)))).reverse =
      ascChainAux n j m hjm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
    exact congrArg (⟨j + m, by omega⟩ :: ·) (ih (by omega))
private noncomputable def muSumIcc {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (a b : Fin (n + 1)) : ℝ :=
  ∑ k ∈ Finset.Icc a b, 2 * shiftedMuA μ σ k
private lemma muSumIcc_step_right {n : ℕ} (μ σ : Fin (n + 1) → ℝ) {a b c : Fin (n + 1)}
    (hab : a.val ≤ b.val) (hbc : c.val = b.val + 1) :
    muSumIcc μ σ a c = 2 * shiftedMuA μ σ c + muSumIcc μ σ a b := by
  dsimp only [muSumIcc]; rw [show Finset.Icc a c = insert c (Finset.Icc a b) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, Fin.le_def]; omega)]
private lemma muSumIcc_eq_sum_fin {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (j m : ℕ) (hjm : j + m ≤ n) :
    muSumIcc μ σ ⟨j, by omega⟩ ⟨j + m, by omega⟩ =
      ∑ k : Fin (m + 1), 2 * shiftedMuA μ σ ⟨j + k.val, by omega⟩ := by
  induction m with
  | zero =>
    dsimp only [muSumIcc]
    rw [show (⟨j + 0, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ from Fin.ext (add_zero j),
      Finset.Icc_self, Finset.sum_singleton, Fin.sum_univ_one]; simp only [Fin.val_zero, add_zero]
  | succ m ih =>
    rw [muSumIcc_step_right μ σ (b := ⟨j + m, by omega⟩) (by dsimp; omega) (by dsimp; omega),
      ih (by omega), Fin.sum_univ_castSucc (n := m + 1)]
    simp only [Fin.val_castSucc, Fin.val_last]; ring
private lemma applyWordA_ascChainAux {n j l m : ℕ} (hn : 2 ≤ n) (hjl : j + l ≤ n)
    (hm : m ≤ l) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    applyWordA n μ (ascChainAux n j m (by omega)) σ s =
      if j ≤ s.val ∧ s.val < j + m then σ s + muSumIcc μ σ ⟨j, by omega⟩ s else σ s := by
  induction m generalizing s with
  | zero => simp only [ascChainAux, applyWordA_nil]; exact (ite_eq_right (by omega)).symm
  | succ m ih =>
    simp only [ascChainAux, applyWordA_cons]; by_cases hsm : s = ⟨j + m, by omega⟩
    · subst hsm; rw [reflA_apply_eq_add_cyc hn, ite_eq_left (by dsimp; omega)]
      have hself : applyWordA n μ (ascChainAux n j m (by omega)) σ ⟨j + m, by omega⟩ =
          σ ⟨j + m, by omega⟩ := by rw [ih (by omega), ite_eq_right (by dsimp; omega)]
      have hnext_val : applyWordA n μ (ascChainAux n j m (by omega)) σ
          (cycNext n ⟨j + m, by omega⟩) = σ (cycNext n ⟨j + m, by omega⟩) := by
        rw [cycNext_eq_add_one (by dsimp; omega), ih (by omega), ite_eq_right (by dsimp; omega)]
      by_cases hm0 : m = 0
      · subst hm0
        have hprev_val : applyWordA n μ (ascChainAux n j 0 (by omega)) σ
            (cycPrev n ⟨j + 0, by omega⟩) = σ (cycPrev n ⟨j + 0, by omega⟩) := by simp [ascChainAux]
        have hIcc : muSumIcc μ σ ⟨j, by omega⟩ ⟨j + 0, by omega⟩ =
            2 * shiftedMuA μ σ ⟨j + 0, by omega⟩ := by
          dsimp only [muSumIcc]; rw [show Finset.Icc (⟨j, by omega⟩ : Fin (n + 1)) ⟨j + 0, by omega⟩
            = {⟨j + 0, by omega⟩} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton,
              Fin.le_def, Fin.ext_iff]; omega, Finset.sum_singleton]
        rw [hself, hnext_val, hprev_val, hIcc, two_mul_shiftedMuA_eq_cyc hn]; ring
      · have hprev_eq : cycPrev n ⟨j + m, by omega⟩ = ⟨j + (m - 1), by omega⟩ := by
          rw [cycPrev_eq_sub_one (by dsimp; omega)]; ext; dsimp; omega
        have hprev_val : applyWordA n μ (ascChainAux n j m (by omega)) σ
            (cycPrev n ⟨j + m, by omega⟩) = σ (cycPrev n ⟨j + m, by omega⟩) +
              muSumIcc μ σ ⟨j, by omega⟩ ⟨j + (m - 1), by omega⟩ := by
          rw [hprev_eq, ih (by omega), ite_eq_left (by dsimp; omega)]
        have hstep := muSumIcc_step_right μ σ (a := ⟨j, by omega⟩) (b := ⟨j + (m - 1), by omega⟩)
          (c := ⟨j + m, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        rw [hself, hprev_val, hnext_val, hstep,
          two_mul_shiftedMuA_eq_cyc hn μ σ ⟨j + m, by omega⟩]; ring
    · rw [reflA_apply_ne n μ hsm, ih (by omega)]; by_cases hs1 : j ≤ s.val ∧ s.val < j + (m + 1)
      · rw [ite_eq_left hs1, ite_eq_left ⟨hs1.1,
          by have hne : s.val ≠ j + m := fun hv ↦ hsm (Fin.ext hv); omega⟩]
      · rw [ite_eq_right hs1,
          ite_eq_right (fun h : j ≤ s.val ∧ s.val < j + m ↦ hs1 ⟨h.1, by omega⟩)]
private def descChainAux (n j l m : ℕ) (hjl : j + l ≤ n) (hm : m ≤ l - 1) : List (Fin (n + 1)) :=
  match m with
  | 0 => []
  | m' + 1 => ⟨j + (l - 1 - m'), by omega⟩ :: descChainAux n j l m' hjl (by omega)
private lemma map_finRange_eq_descChainAux_append (n j l : ℕ) (hl : 1 ≤ l) (hjl : j + l ≤ n) :
    (List.finRange l).map (fun k ↦ (⟨j + 1 + k.val, by omega⟩ : Fin (n + 1))) =
      descChainAux n j l (l - 1) hjl le_rfl ++ [⟨j + l, by omega⟩] := by
  have haux : ∀ m (hm : m ≤ l - 1), descChainAux n j l m hjl hm =
      (List.finRange m).map (fun k ↦ (⟨j + (l - m) + k.val, by omega⟩ : Fin (n + 1))) := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      rw [descChainAux, ih (by omega), List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg₂ List.cons (by ext; dsimp; omega)
        (List.map_congr_left fun k _ ↦ by ext; dsimp; omega)
  rw [haux (l - 1) le_rfl]; rcases l with _ | l'; · omega
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun k _ ↦ by ext; dsimp; omega)
    (by simp only [List.cons.injEq, and_true]; ext; dsimp; omega)
private lemma applyWordA_jChainSweepA {n j l : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ l) (hjl : j + l ≤ n)
    (hl_lt : l < n) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    applyWordA n μ (jChainSweepA n j l hjl) σ s =
      if s = ⟨j, by omega⟩ ∨ s = ⟨j + l, by omega⟩ then σ s + 2 * shiftedMuA μ σ s
      else if j + 1 ≤ s.val ∧ s.val ≤ j + l - 1 then
        σ s + muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩
      else σ s := by
  let Sfull : ℝ := muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩
  let τ₁ := applyWordA n μ (ascChainAux n j (l - 1) (by omega)) σ
  have hτ₁ (x : Fin (n + 1)) : τ₁ x =
      if j ≤ x.val ∧ x.val < j + (l - 1) then σ x + muSumIcc μ σ ⟨j, by omega⟩ x else σ x :=
    applyWordA_ascChainAux hn hjl (by omega) μ σ x
  let τ₂ := reflA n μ ⟨j + l, by omega⟩ τ₁
  have hτ₂_last : τ₂ ⟨j + l, by omega⟩ =
      σ ⟨j + l, by omega⟩ + 2 * shiftedMuA μ σ ⟨j + l, by omega⟩ := by
    dsimp only [τ₂]; rw [reflA_apply_eq_add_cyc hn]
    have hnext_out := cycNext_not_in_proper_block hjl hl_lt
    rw [show τ₁ ⟨j + l, by omega⟩ = σ ⟨j + l, by omega⟩ by rw [hτ₁, ite_eq_right (by dsimp; omega)],
      show τ₁ (cycPrev n ⟨j + l, by omega⟩) = σ (cycPrev n ⟨j + l, by omega⟩) by
        rw [cycPrev_eq_sub_one (by dsimp; omega), hτ₁, ite_eq_right (by dsimp; omega)],
      show τ₁ (cycNext n ⟨j + l, by omega⟩) = σ (cycNext n ⟨j + l, by omega⟩) by
        rw [hτ₁, ite_eq_right (by omega)], two_mul_shiftedMuA_eq_cyc hn]; ring
  have hτ₂_ne {x : Fin (n + 1)} (hx : x ≠ ⟨j + l, by omega⟩) : τ₂ x = τ₁ x :=
    reflA_apply_ne n μ hx τ₁
  have hdesc : ∀ m (hm : m ≤ l - 1) (x : Fin (n + 1)),
      applyWordA n μ (descChainAux n j l m hjl hm) τ₂ x =
        if j + l - m ≤ x.val ∧ x.val ≤ j + l - 1 then σ x + Sfull else τ₂ x := by
    intro m hm; induction m with
    | zero => intro x; rw [descChainAux, applyWordA_nil, ite_eq_right (by omega)]
    | succ m ih =>
      intro x; let p : Fin (n + 1) := ⟨j + (l - 1 - m), by omega⟩
      rw [descChainAux, applyWordA_cons]
      change reflA n μ p (applyWordA n μ (descChainAux n j l m hjl (by omega)) τ₂) x = _
      by_cases hxp : x = p
      · subst hxp; rw [reflA_apply_eq_add_cyc hn, ite_eq_left (by dsimp [p]; omega)]
        have hp_prev_eq : cycPrev n p = ⟨j + (l - 2 - m), by omega⟩ := by
          rw [cycPrev_eq_sub_one (by dsimp [p]; omega)]; ext; dsimp [p]; omega
        have hp_next_eq : cycNext n p = ⟨j + (l - m), by omega⟩ := by
          rw [cycNext_eq_add_one (by dsimp [p]; omega)]; ext; dsimp [p]; omega
        have hp_prev : applyWordA n μ (descChainAux n j l m hjl (by omega)) τ₂ (cycPrev n p) =
            σ (cycPrev n p) + muSumIcc μ σ ⟨j, by omega⟩ (cycPrev n p) := by
          rw [ih (by omega) (cycPrev n p), hp_prev_eq, ite_eq_right (by dsimp; omega),
            hτ₂_ne (Fin.ne_of_val_ne (by dsimp; omega)), hτ₁, ite_eq_left (by dsimp; omega)]
        by_cases hm0 : m = 0
        · subst hm0
          have hp_self : applyWordA n μ (descChainAux n j l 0 hjl (by omega)) τ₂ p = σ p := by
            rw [descChainAux, applyWordA_nil, hτ₂_ne (Fin.ne_of_val_ne (by dsimp [p]; omega)),
              hτ₁, ite_eq_right (by dsimp [p]; omega)]
          have hp_next : applyWordA n μ (descChainAux n j l 0 hjl (by omega)) τ₂ (cycNext n p) =
              σ (cycNext n p) + 2 * shiftedMuA μ σ ⟨j + l, by omega⟩ := by
            rw [descChainAux, applyWordA_nil, hp_next_eq]; simpa [Nat.sub_zero] using hτ₂_last
          have h1 := muSumIcc_step_right μ σ (a := ⟨j, by omega⟩) (b := p)
            (c := ⟨j + l, by omega⟩) (by dsimp [p]; omega) (by dsimp [p]; omega)
          have h2 := muSumIcc_step_right μ σ (a := ⟨j, by omega⟩) (b := cycPrev n p) (c := p)
            (by rw [hp_prev_eq]; dsimp; omega) (by rw [hp_prev_eq]; dsimp [p]; omega)
          rw [hp_self, hp_prev, hp_next]; dsimp only [Sfull]
          rw [h1, h2, two_mul_shiftedMuA_eq_cyc hn μ σ p]; ring
        · have hp_self : applyWordA n μ (descChainAux n j l m hjl (by omega)) τ₂ p =
              σ p + muSumIcc μ σ ⟨j, by omega⟩ p := by
            rw [ih (by omega) p, ite_eq_right (by dsimp [p]; omega),
              hτ₂_ne (Fin.ne_of_val_ne (by dsimp [p]; omega)), hτ₁,
              ite_eq_left (by dsimp [p]; omega)]
          have hp_next : applyWordA n μ (descChainAux n j l m hjl (by omega)) τ₂ (cycNext n p) =
              σ (cycNext n p) + Sfull := by
            rw [ih (by omega) (cycNext n p), hp_next_eq, ite_eq_left (by dsimp; omega)]
          have hstep := muSumIcc_step_right μ σ (a := ⟨j, by omega⟩) (b := cycPrev n p) (c := p)
            (by rw [hp_prev_eq]; dsimp; omega) (by rw [hp_prev_eq]; dsimp [p]; omega)
          rw [hp_self, hp_prev, hp_next, hstep, two_mul_shiftedMuA_eq_cyc hn μ σ p]; ring
      · rw [reflA_apply_ne n μ hxp, ih (by omega) x]
        by_cases hx1 : j + l - (m + 1) ≤ x.val ∧ x.val ≤ j + l - 1
        · rw [ite_eq_left hx1, ite_eq_left
            (by have hne : x.val ≠ j + (l - 1 - m) := fun hv ↦ hxp (Fin.ext hv); omega)]
        · rw [ite_eq_right hx1, ite_eq_right (fun h : j + l - m ≤ x.val ∧ x.val ≤ j + l - 1 ↦
            hx1 ⟨by omega, h.2⟩)]
  rw [show applyWordA n μ (jChainSweepA n j l hjl) σ s =
      applyWordA n μ (descChainAux n j l (l - 1) hjl le_rfl) τ₂ s by
        rw [jChainSweepA_def, map_finRange_eq_descChainAux_append n j l (by omega) hjl,
          map_finRange_reverse_eq_ascChainAux n j (l - 1) (by omega),
          applyWordA_append, applyWordA_append, applyWordA_singleton], hdesc (l - 1) le_rfl s]
  by_cases hend : s = ⟨j, by omega⟩ ∨ s = ⟨j + l, by omega⟩
  · rw [ite_eq_left hend]; rcases hend with rfl | rfl
    · rw [ite_eq_right (by dsimp; omega), hτ₂_ne (Fin.ne_of_val_ne (by dsimp; omega)), hτ₁,
        ite_eq_left (by dsimp; omega)]; dsimp only [muSumIcc]
      rw [Finset.Icc_self, Finset.sum_singleton]
    · rw [ite_eq_right (by dsimp; omega), hτ₂_last]
  · rw [ite_eq_right hend]
    have hnj : s.val ≠ j := fun hv ↦ hend (.inl (Fin.ext hv))
    have hnl : s.val ≠ j + l := fun hv ↦ hend (.inr (Fin.ext hv))
    by_cases hmid : j + 1 ≤ s.val ∧ s.val ≤ j + l - 1
    · rw [ite_eq_left hmid, ite_eq_left (by omega)]
    · rw [ite_eq_right hmid, ite_eq_right (by omega), hτ₂_ne (fun h ↦ hend (.inr h)), hτ₁,
        ite_eq_right (by omega)]
private lemma applyWordA_jChainSweepA_twice {n j l : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ l)
    (hjl : j + l ≤ n) (hl_lt : l < n) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    applyWordA n μ (jChainSweepA n j l hjl ++ jChainSweepA n j l hjl) σ s =
      if s = ⟨j, by omega⟩ ∨ s = ⟨j + l, by omega⟩ then
        σ s + muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩
      else if j + 1 ≤ s.val ∧ s.val ≤ j + l - 1 then
        σ s + muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩ +
          muSumIcc μ σ ⟨j + 1, by omega⟩ ⟨j + l - 1, by omega⟩
      else σ s := by
  let Sfull : ℝ := muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩
  let σ' := applyWordA n μ (jChainSweepA n j l hjl) σ
  have hσ' (x : Fin (n + 1)) : σ' x =
      if x = ⟨j, by omega⟩ ∨ x = ⟨j + l, by omega⟩ then σ x + 2 * shiftedMuA μ σ x
      else if j + 1 ≤ x.val ∧ x.val ≤ j + l - 1 then σ x + Sfull
      else σ x := applyWordA_jChainSweepA hn hl hjl hl_lt μ σ x
  rw [applyWordA_append, show applyWordA n μ (jChainSweepA n j l hjl) σ = σ' from rfl,
    applyWordA_jChainSweepA hn hl hjl hl_lt μ σ' s]
  have hp_out := cycPrev_not_in_proper_block hjl hl_lt
  have hn_out := cycNext_not_in_proper_block hjl hl_lt
  have hp_eq : σ' (cycPrev n ⟨j, by omega⟩) = σ (cycPrev n ⟨j, by omega⟩) := by
    rw [hσ', ite_eq_right (fun h ↦ by
        rcases h with h | h <;> exact hp_out (by rw [h]; dsimp; omega)),
      ite_eq_right (fun h ↦ hp_out ⟨by omega, by omega⟩)]
  have hn_eq : σ' (cycNext n ⟨j + l, by omega⟩) = σ (cycNext n ⟨j + l, by omega⟩) := by
    rw [hσ', ite_eq_right (fun h ↦ by
        rcases h with h | h <;> exact hn_out (by rw [h]; dsimp; omega)),
      ite_eq_right (fun h ↦ hn_out ⟨by omega, by omega⟩)]
  have hj_eq : σ' ⟨j, by omega⟩ = σ ⟨j, by omega⟩ + 2 * shiftedMuA μ σ ⟨j, by omega⟩ := by
    rw [hσ', ite_eq_left (.inl rfl)]
  have hl_eq : σ' ⟨j + l, by omega⟩ = σ ⟨j + l, by omega⟩ + 2 * shiftedMuA μ σ ⟨j + l, by omega⟩ :=
    by rw [hσ', ite_eq_left (.inr rfl)]
  have hS_σ' : muSumIcc μ σ' ⟨j, by omega⟩ ⟨j + l, by omega⟩ =
      muSumIcc μ σ ⟨j + 1, by omega⟩ ⟨j + l - 1, by omega⟩ := by
    rw [muSumIcc_eq_sum_fin μ σ' j l hjl, sum_two_mul_shiftedMuA_range hn μ σ' j l hjl]
    have hS_σ : Sfull = (∑ k : Fin (l + 1), 2 * μ ⟨j + k.val, by omega⟩) +
        σ (cycPrev n ⟨j, by omega⟩) - σ ⟨j, by omega⟩ -
        σ ⟨j + l, by omega⟩ + σ (cycNext n ⟨j + l, by omega⟩) := by
      dsimp only [Sfull]; rw [muSumIcc_eq_sum_fin μ σ j l hjl,
        sum_two_mul_shiftedMuA_range hn μ σ j l hjl]
    have hS_split : Sfull = 2 * shiftedMuA μ σ ⟨j, by omega⟩ +
        muSumIcc μ σ ⟨j + 1, by omega⟩ ⟨j + l - 1, by omega⟩ +
        2 * shiftedMuA μ σ ⟨j + l, by omega⟩ := by
      dsimp only [Sfull]; rw [muSumIcc_step_right μ σ (b := ⟨j + l - 1, by omega⟩) (by dsimp; omega)
        (by dsimp; omega)]; dsimp only [muSumIcc]
      rw [show Finset.Icc (⟨j, by omega⟩ : Fin (n + 1)) ⟨j + l - 1, by omega⟩
          = insert ⟨j, by omega⟩ (Finset.Icc ⟨j + 1, by omega⟩ ⟨j + l - 1, by omega⟩) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc, Fin.le_def]; omega)]; ring
    rw [hp_eq, hn_eq, hj_eq, hl_eq]; linarith
  by_cases hend : s = ⟨j, by omega⟩ ∨ s = ⟨j + l, by omega⟩
  · rw [ite_eq_left hend, ite_eq_left hend]; rcases hend with rfl | rfl
    · have hn_j : σ' (cycNext n ⟨j, by omega⟩) = σ (cycNext n ⟨j, by omega⟩) + Sfull := by
        rw [cycNext_eq_add_one (by dsimp; omega), hσ',
          ite_eq_right (by intro h; rcases h with h | h <;>
            (have := congrArg Fin.val h; dsimp at this; omega)), ite_eq_left (by dsimp; omega)]
      rw [two_mul_shiftedMuA_eq_cyc hn μ σ' ⟨j, by omega⟩, hj_eq, hp_eq, hn_j]
      have h2 := two_mul_shiftedMuA_eq_cyc hn μ σ ⟨j, by omega⟩; linarith
    · have hp_l : σ' (cycPrev n ⟨j + l, by omega⟩) = σ (cycPrev n ⟨j + l, by omega⟩) + Sfull := by
        rw [cycPrev_eq_sub_one (by dsimp; omega), hσ',
          ite_eq_right (by intro h; rcases h with h | h <;>
            (have := congrArg Fin.val h; dsimp at this; omega)), ite_eq_left (by dsimp; omega)]
      rw [two_mul_shiftedMuA_eq_cyc hn μ σ' ⟨j + l, by omega⟩, hl_eq, hp_l, hn_eq]
      have h2 := two_mul_shiftedMuA_eq_cyc hn μ σ ⟨j + l, by omega⟩; linarith
  · rw [ite_eq_right hend, ite_eq_right hend]; by_cases hmid : j + 1 ≤ s.val ∧ s.val ≤ j + l - 1
    · rw [ite_eq_left hmid, ite_eq_left hmid, hσ' s, ite_eq_right hend, ite_eq_left hmid, hS_σ']
    · rw [ite_eq_right hmid, ite_eq_right hmid, hσ' s, ite_eq_right hend, ite_eq_right hmid]
private lemma muSumIcc_full_eq_range {n j l : ℕ} (hjl : j + l ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩ = 2 * ∑ k ∈ Finset.range (l + 1),
      (if hk : j + k < n + 1 then shiftedMuA μ σ ⟨j + k, hk⟩ else 0) := by
  rw [muSumIcc_eq_sum_fin μ σ j l hjl, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left (by have := k.isLt; omega)]
private lemma muSumIcc_mid_eq_range {n j l : ℕ} (hl : 2 ≤ l) (hjl : j + l ≤ n)
    (μ σ : Fin (n + 1) → ℝ) :
    let g : ℕ → ℝ := fun k ↦ if hk : j + k < n + 1 then shiftedMuA μ σ ⟨j + k, hk⟩ else 0
    muSumIcc μ σ ⟨j + 1, by omega⟩ ⟨j + l - 1, by omega⟩ =
      2 * ((∑ k ∈ Finset.range l, g k) - g 0) := by
  intro g; rw [show (⟨j + l - 1, by omega⟩ : Fin (n + 1)) = ⟨(j + 1) + (l - 2), by omega⟩ from
      Fin.ext (by dsimp; omega), muSumIcc_eq_sum_fin μ σ (j + 1) (l - 2) (by omega),
    show ∑ k : Fin (l - 2 + 1), 2 * shiftedMuA μ σ ⟨j + 1 + k.val, by omega⟩ =
      ∑ k : Fin (l - 2 + 1), 2 * g (k.val + 1) from Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [g]; rw [show j + (k.val + 1) = j + 1 + k.val by omega,
          dite_eq_left (by have := k.isLt; omega)],
    Fin.sum_univ_eq_sum_range (fun k ↦ 2 * g (k + 1)) (l - 2 + 1), show l - 2 + 1 = l - 1 by omega]
  have hgsplit : ∑ k ∈ Finset.range l, g k = g 0 + ∑ k ∈ Finset.range (l - 1), g (k + 1) := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, Finset.sum_range_succ']
    ring
  rw [hgsplit, add_sub_cancel_left, Finset.mul_sum]
private lemma sweep_twice_eq_double_sum_on_collar {n j l : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ l)
    (hjl : j + l ≤ n) (hl_lt : l < n) (μ σ : Fin (n + 1) → ℝ) {s : Fin (n + 1)}
    (hs_col : s.val = j ∨ s.val = j + 1 ∨ s.val = j + l - 1 ∨ s.val = j + l) :
    let g : ℕ → ℝ := fun k ↦ if hk : j + k < n + 1 then shiftedMuA μ σ ⟨j + k, hk⟩ else 0
    applyWordA n μ (jChainSweepA n j l hjl ++ jChainSweepA n j l hjl) σ s =
      σ s + 2 * ∑ q ∈ Finset.range (s.val - j + 1),
        ((∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)) := by
  intro g; rw [applyWordA_jChainSweepA_twice hn hl hjl hl_lt μ σ s]
  have hSfull : muSumIcc μ σ ⟨j, by omega⟩ ⟨j + l, by omega⟩ =
      2 * ∑ k ∈ Finset.range (l + 1), g k := muSumIcc_full_eq_range hjl μ σ
  have hSmid : muSumIcc μ σ ⟨j + 1, by omega⟩ ⟨j + l - 1, by omega⟩ =
      2 * ((∑ k ∈ Finset.range l, g k) - g 0) := muSumIcc_mid_eq_range hl hjl μ σ
  rcases hs_col with hv | hv | hv | hv
  · rw [ite_eq_left (.inl (Fin.ext hv)), hSfull, hv, Nat.sub_self, zero_add]
    simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
      sub_zero, Nat.sub_zero]
  · rw [ite_eq_right (by intro h; rcases h with h | h <;>
        (have := congrArg Fin.val h; dsimp at this; omega)),
      ite_eq_left (by omega), hSfull, hSmid, show s.val - j + 1 = 2 by omega,
      Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, Finset.range_one,
      Finset.sum_singleton, show l + 1 - 1 = l by omega]; ring
  · rw [ite_eq_right (by intro h; rcases h with h | h <;>
        (have := congrArg Fin.val h; dsimp at this; omega)),
      ite_eq_left (by omega), hSfull, hSmid, show s.val - j + 1 = l by omega,
      double_sum_at_pred_last g hl]; ring
  · rw [ite_eq_left (.inr (Fin.ext hv)), hSfull, show s.val - j + 1 = l + 1 by omega,
      double_sum_at_last g l]

/-- Closed-form evaluation of `jChainWordA n j l hjl` for `2 ≤ n` and `l < n`. -/
theorem applyWordA_jChainWordA {n j l : ℕ} (hn : 2 ≤ n) (hjl : j + l ≤ n) (hl_lt : l < n)
    (μ σ : Fin (n + 1) → ℝ) :
    applyWordA n μ (jChainWordA n j l hjl) σ = blockChainEvalA μ σ j l hjl := by
  induction l using Nat.strongRecOn generalizing j σ with
  | ind l ih =>
    ext s; by_cases hs : j ≤ s.val ∧ s.val ≤ j + l
    · let g : ℕ → ℝ := fun k ↦ if hk : j + k < n + 1 then shiftedMuA μ σ ⟨j + k, hk⟩ else 0
      rw [blockChainEvalA_def, blockUpdateA_eq_double_sum (shiftedMuA μ σ) σ j l hjl hs]
      change applyWordA n μ (jChainWordA n j l hjl) σ s = σ s +
        2 * ∑ q ∈ Finset.range (s.val - j + 1),
          ((∑ k ∈ Finset.range (l + 1 - q), g k) - (∑ k ∈ Finset.range q, g k))
      rcases l with _ | _ | _ | _ | l'
      · rw [jChainWordA_zero, applyWordA_singleton, show s = ⟨j, by omega⟩ from
          Fin.ext (by dsimp; omega), reflA_apply_self_eq_add_shiftedMuA]; dsimp only [g]
        simp only [Nat.sub_self, zero_add, Nat.sub_zero, Finset.range_one, Finset.sum_singleton,
          Finset.range_zero, Finset.sum_empty, sub_zero, add_zero]; rw [dite_eq_left (by omega)]
      · rw [jChainWordA_one, applyWordA_cons, applyWordA_cons, applyWordA_singleton]
        let a : Fin (n + 1) := ⟨j, by omega⟩; let b : Fin (n + 1) := ⟨j + 1, by omega⟩
        have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
        have h1_a := reflA_apply_self_eq_add_shiftedMuA μ σ a
        have h2_b : reflA n μ b (reflA n μ a σ) b =
            σ b + 2 * shiftedMuA μ σ a + 2 * shiftedMuA μ σ b := by
          rw [reflA_apply_eq_add_cyc hn]
          have hp : cycPrev n b = a := cycPrev_eq_sub_one (by dsimp [b]; omega)
          have hn_ne : cycNext n b ≠ a := fun h ↦ cycNext_not_in_proper_block hjl hl_lt
            (by have hv := congrArg Fin.val h; dsimp [a, b] at hv ⊢; omega)
          rw [hp, h1_a, reflA_apply_ne n μ hn_ne, reflA_apply_ne n μ hab.symm,
            two_mul_shiftedMuA_eq_cyc hn μ σ b]
          have hp' : σ (cycPrev n b) = σ a := congrArg σ hp; linarith
        have hg0 : g 0 = shiftedMuA μ σ a := by dsimp [g, a]; exact dite_eq_left (by omega)
        have hg1 : g 1 = shiftedMuA μ σ b := by dsimp [g, b]; exact dite_eq_left (by omega)
        rcases (by omega : s.val = j ∨ s.val = j + 1) with hv | hv
        · have hsa : s = a := Fin.ext hv; rw [hsa, reflA_apply_eq_add_cyc hn]
          have hp_ne1 : cycPrev n a ≠ b := fun h ↦ cycPrev_not_in_proper_block hjl hl_lt
            (by have hv' := congrArg Fin.val h; dsimp [a, b] at hv' ⊢; omega)
          have hn_a : cycNext n a = b := cycNext_eq_add_one (by dsimp [a]; omega)
          rw [reflA_apply_ne n μ hp_ne1, reflA_apply_ne n μ (cycPrev_ne_self (by omega) a), hn_a,
            h2_b, reflA_apply_ne n μ hab, h1_a]
          have hn_a' : σ (cycNext n a) = σ b := congrArg σ hn_a
          have h2a := two_mul_shiftedMuA_eq_cyc hn μ σ a
          simp only [a, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
            Finset.range_zero, Finset.sum_empty, sub_zero, Finset.sum_range_succ, hg0, hg1]
          linarith
        · have hsb : s = b := Fin.ext hv; rw [hsb, reflA_apply_ne n μ hab.symm, h2_b]
          simp only [b, show j + 1 - j + 1 = 2 by omega, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, hg0, hg1]; ring
      · exact sweep_twice_eq_double_sum_on_collar hn (by omega) hjl hl_lt μ σ (by omega)
      · exact sweep_twice_eq_double_sum_on_collar hn (by omega) hjl hl_lt μ σ (by omega)
      · let L := l' + 4; rw [jChainWordA_add_four, applyWordA_append]
        let τ := applyWordA n μ (jChainSweepA n j L hjl ++ jChainSweepA n j L hjl) σ
        have hih := congrFun (ih l' (by omega) (j := j + 2) (by omega) (by omega) τ) s
        rw [show applyWordA n μ (jChainSweepA n j (l' + 4) hjl ++
            jChainSweepA n j (l' + 4) hjl) σ = τ from rfl, hih]
        by_cases hstar : j + 2 ≤ s.val ∧ s.val ≤ j + 2 + l'
        · let g' : ℕ → ℝ := fun k ↦
            if hk : j + 2 + k < n + 1 then shiftedMuA μ τ ⟨j + 2 + k, hk⟩ else 0
          rw [blockChainEvalA_def,
            blockUpdateA_eq_double_sum (shiftedMuA μ τ) τ (j + 2) l' (by omega) hstar]
          change τ s + 2 * ∑ q ∈ Finset.range (s.val - (j + 2) + 1),
              ((∑ k ∈ Finset.range (l' + 1 - q), g' k) - (∑ k ∈ Finset.range q, g' k)) = _
          let C : ℝ := (2 * ∑ k ∈ Finset.range (L + 1), g k) +
            2 * ((∑ k ∈ Finset.range L, g k) - g 0)
          have hconst (x : Fin (n + 1)) (hx : j + 1 ≤ x.val ∧ x.val ≤ j + L - 1) :
              τ x = σ x + C := by
            dsimp only [τ, C]; rw [applyWordA_jChainSweepA_twice hn (by omega) hjl hl_lt μ σ x,
              ite_eq_right (by intro h; rcases h with h | h <;>
                (have := congrArg Fin.val h; dsimp [L] at this; omega)),
              ite_eq_left hx, muSumIcc_full_eq_range hjl μ σ,
              muSumIcc_mid_eq_range (by omega) hjl μ σ]; ring
          have hμ_eq (m : ℕ) (hm : m ≤ l') : g' m = g (m + 2) := by
            dsimp only [g', g]; rw [dite_eq_left (by omega : j + 2 + m < n + 1),
              show j + (m + 2) = j + 2 + m by omega, dite_eq_left (by omega : j + 2 + m < n + 1)]
            let x : Fin (n + 1) := ⟨j + 2 + m, by omega⟩
            have hx := hconst x (by dsimp [x, L]; omega)
            have hxp := hconst (cycPrev n x)
              (by rw [cycPrev_eq_sub_one (by dsimp [x]; omega)]; dsimp [x, L]; omega)
            have hxn := hconst (cycNext n x)
              (by rw [cycNext_eq_add_one (by dsimp [x]; omega)]; dsimp [x, L]; omega)
            have h2τ := two_mul_shiftedMuA_eq_cyc hn μ τ x
            have h2σ := two_mul_shiftedMuA_eq_cyc hn μ σ x; linarith
          have hshift (m : ℕ) (hm : m ≤ l' + 1) : ∑ k ∈ Finset.range (m + 2), g k =
              g 0 + g 1 + ∑ k ∈ Finset.range m, g' k := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ', show ∑ k ∈ Finset.range m,
              g (k + 1 + 1) = ∑ k ∈ Finset.range m, g' k from Finset.sum_congr rfl fun k hk ↦
                (hμ_eq k (by rw [Finset.mem_range] at hk; omega)).symm]; ring
          have htail : ∑ q ∈ Finset.range (s.val - (j + 2) + 1),
              ((∑ k ∈ Finset.range (l' + 1 - q), g' k) - (∑ k ∈ Finset.range q, g' k)) =
              ∑ q ∈ Finset.range (s.val - j - 1),
                ((∑ k ∈ Finset.range (L + 1 - (q + 2)), g k) -
                 (∑ k ∈ Finset.range (q + 2), g k)) := by
            rw [show s.val - j - 1 = s.val - (j + 2) + 1 by omega]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_range] at hq; rw [show L + 1 - (q + 2) = (l' + 1 - q) + 2 by omega,
              hshift (l' + 1 - q) (by omega), hshift q (by omega)]; ring
          rw [hconst s (by omega), htail]
          have hrhs_split : ∑ q ∈ Finset.range (s.val - j + 1),
              ((∑ k ∈ Finset.range (L + 1 - q), g k) - (∑ k ∈ Finset.range q, g k)) =
              (∑ k ∈ Finset.range (L + 1), g k) + ((∑ k ∈ Finset.range L, g k) - g 0) +
              ∑ q ∈ Finset.range (s.val - j - 1),
                ((∑ k ∈ Finset.range (L + 1 - (q + 2)), g k) -
                 (∑ k ∈ Finset.range (q + 2), g k)) := by
            conv_lhs => rw [show s.val - j + 1 = (s.val - j - 1) + 2 by omega,
              Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [Nat.sub_zero, zero_add, Finset.range_zero, Finset.sum_empty,
              Finset.range_one, Finset.sum_singleton, show L + 1 - 1 = L by omega]; ring
          dsimp only [C]; rw [hrhs_split]; ring
        · rw [blockChainEvalA_def, blockUpdateA_of_notMem _ _ _ _ _
            (by rw [mem_consecutiveFinset]; exact hstar)]
          exact sweep_twice_eq_double_sum_on_collar hn (by omega) hjl hl_lt μ σ (by omega)
    · rw [blockChainEvalA_def,
        blockUpdateA_of_notMem _ _ _ _ _ (by rw [mem_consecutiveFinset]; exact hs)]
      exact applyWordA_eq_of_notMem μ σ (fun hm ↦ hs (mem_jChainWordA_bounds hm))

/-- Orbit closure under consecutive-block set-chain evaluation for `2 ≤ n` and `l < n`. -/
theorem blockChainEvalA_mem_orbitA {n j l : ℕ} (hn : 2 ≤ n) (hjl : j + l ≤ n) (hl_lt : l < n)
    {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitA n μ) : blockChainEvalA μ σ j l hjl ∈ orbitA n μ := by
  rw [← applyWordA_jChainWordA hn hjl hl_lt μ σ]; exact applyWordA_mem_orbitA hσ _

/-- Closed-form wrap-around block evaluation vector on `{0, …, r₁} ∪ {r₂, …, n}`. -/
noncomputable def wrapBlockChainEvalA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (r₁ r₂ : ℕ)
    (hr₁₂ : r₁ + 1 < r₂) (hr₂ : r₂ ≤ n) (s : Fin (n + 1)) : ℝ :=
  let l₀ := n + 1 + r₁ - r₂; let τ := cyclicShiftPerm n ⟨r₂, by omega⟩
  if hs : (τ.symm s).val ≤ l₀ then
    σ s + 2 * ∑ b : Fin (l₀ + 1),
      (AlgebraicGeometry.invCartanA (l₀ + 1) ⟨(τ.symm s).val, by omega⟩ b : ℝ) *
        (shiftedMuA μ σ (τ ⟨b.val, by omega⟩) + shiftedMuA μ σ (τ ⟨l₀ - b.val, by omega⟩))
  else σ s

/-- Definitional unfolding of `AffineWeyl.wrapBlockChainEvalA`. -/
theorem wrapBlockChainEvalA_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (r₁ r₂ : ℕ)
    (hr₁₂ : r₁ + 1 < r₂) (hr₂ : r₂ ≤ n) (s : Fin (n + 1)) :
    wrapBlockChainEvalA μ σ r₁ r₂ hr₁₂ hr₂ s =
      let l₀ := n + 1 + r₁ - r₂; let τ := cyclicShiftPerm n ⟨r₂, by omega⟩
      if hs : (τ.symm s).val ≤ l₀ then
        σ s + 2 * ∑ b : Fin (l₀ + 1),
          (AlgebraicGeometry.invCartanA (l₀ + 1) ⟨(τ.symm s).val, by omega⟩ b : ℝ) *
            (shiftedMuA μ σ (τ ⟨b.val, by omega⟩) + shiftedMuA μ σ (τ ⟨l₀ - b.val, by omega⟩))
      else σ s := rfl

/-- Closed-form evaluation of `wrapJChainWordA n r₁ r₂ hr₁₂ hr₂` for `2 ≤ n`. -/
theorem applyWordA_wrapJChainWordA {n r₁ r₂ : ℕ} (hn : 2 ≤ n) (hr₁₂ : r₁ + 1 < r₂) (hr₂ : r₂ ≤ n)
    (μ σ : Fin (n + 1) → ℝ) :
    applyWordA n μ (wrapJChainWordA n r₁ r₂ hr₁₂ hr₂) σ =
      wrapBlockChainEvalA μ σ r₁ r₂ hr₁₂ hr₂ := by
  let l₀ := n + 1 + r₁ - r₂; let τ := cyclicShiftPerm n ⟨r₂, by omega⟩
  have heq := applyWordA_comp_cyclicShiftPerm_eq n ⟨r₂, by omega⟩ μ σ
    (jChainWordA n 0 l₀ (by omega))
  rw [← wrapJChainWordA_def n r₁ r₂ hr₁₂ hr₂,
    applyWordA_jChainWordA hn (by omega : 0 + l₀ ≤ n) (by omega : l₀ < n)] at heq
  ext s; have hs := (congrFun heq (τ.symm s)).symm; dsimp only [τ] at hs
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hs
  rw [hs, blockChainEvalA_def, blockUpdateA_def, wrapBlockChainEvalA_def]
  simp only [l₀, zero_le, true_and, zero_add, Nat.sub_zero, Function.comp_apply,
    Equiv.apply_symm_apply, shiftedMuA_comp_cyclicShiftPerm]

/-- Orbit closure under wrap-around set-chain evaluation for `2 ≤ n` and `r₁ + 1 < r₂ ≤ n`. -/
theorem wrapBlockChainEvalA_mem_orbitA {n r₁ r₂ : ℕ} (hn : 2 ≤ n) (hr₁₂ : r₁ + 1 < r₂)
    (hr₂ : r₂ ≤ n) {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitA n μ) :
    wrapBlockChainEvalA μ σ r₁ r₂ hr₁₂ hr₂ ∈ orbitA n μ := by
  rw [← applyWordA_wrapJChainWordA hn hr₁₂ hr₂ μ σ]; exact applyWordA_mem_orbitA hσ _

/-! #### Multi-Block and Arbitrary Proper-Subset Set-Chain Evaluations -/

private lemma jChainWordA_congr {n j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (h₁ : j₁ + l₁ ≤ n) (h₂ : j₂ + l₂ ≤ n) :
    jChainWordA n j₁ l₁ h₁ = jChainWordA n j₂ l₂ h₂ := by subst hj; subst hl; rfl

/-- Set-chain generator word associated to a consecutive finset `B ⊆ Fin (n + 1)` (`[]` if `∅`). -/
def consecBlockWordA {n : ℕ} (B : Finset (Fin (n + 1))) : List (Fin (n + 1)) :=
  if hB : B.Nonempty then jChainWordA n (B.min' hB).val ((B.max' hB).val - (B.min' hB).val)
    (by have := (B.max' hB).isLt; have := Fin.le_def.mp (B.min'_le _ (B.max'_mem hB)); omega)
  else []

/-- Definitional unfolding of `AffineWeyl.consecBlockWordA`. -/
theorem consecBlockWordA_def {n : ℕ} (B : Finset (Fin (n + 1))) :
    consecBlockWordA B = if hB : B.Nonempty then
      jChainWordA n (B.min' hB).val ((B.max' hB).val - (B.min' hB).val)
        (by have := (B.max' hB).isLt; have := Fin.le_def.mp (B.min'_le _ (B.max'_mem hB)); omega)
    else [] := rfl

private lemma consecutiveFinset_min_max {n j l : ℕ} (hjl : j + l ≤ n)
    (hB : (consecutiveFinset n j l).Nonempty) :
    ((consecutiveFinset n j l).min' hB).val = j ∧
      ((consecutiveFinset n j l).max' hB).val = j + l := by
  have hmin_mem := mem_consecutiveFinset.mp ((consecutiveFinset n j l).min'_mem hB)
  have hmax_mem := mem_consecutiveFinset.mp ((consecutiveFinset n j l).max'_mem hB)
  have hmin_le : ((consecutiveFinset n j l).min' hB).val ≤ j := by
    simpa using Fin.le_def.mp ((consecutiveFinset n j l).min'_le ⟨j, by omega⟩
      (mem_consecutiveFinset.mpr ⟨by dsimp; omega, by dsimp; omega⟩))
  have hmax_ge : j + l ≤ ((consecutiveFinset n j l).max' hB).val := by
    simpa using Fin.le_def.mp ((consecutiveFinset n j l).le_max' ⟨j + l, by omega⟩
      (mem_consecutiveFinset.mpr ⟨by dsimp; omega, by dsimp; omega⟩))
  exact ⟨by omega, by omega⟩

/-- On `consecutiveFinset n j l` (`j + l ≤ n`), `consecBlockWordA` agrees with `jChainWordA`. -/
@[simp] theorem consecBlockWordA_consecutiveFinset {n j l : ℕ} (hjl : j + l ≤ n) :
    consecBlockWordA (consecutiveFinset n j l) = jChainWordA n j l hjl := by
  have hB : (consecutiveFinset n j l).Nonempty := consecutiveFinset_nonempty (by omega)
  rw [consecBlockWordA_def, dite_eq_left hB]
  obtain ⟨hmin, hmax⟩ := consecutiveFinset_min_max hjl hB
  exact jChainWordA_congr hmin (by omega) _ hjl

/-- Additive inverse-Cartan shift on a consecutive block `B ⊆ Fin (n + 1)` at `s` (`0` outside). -/
noncomputable def consecBlockShiftA {n : ℕ} (μStar : Fin (n + 1) → ℝ) (B : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) : ℝ := if hs : s ∈ B then
      blockUpdateA μStar 0 (B.min' ⟨s, hs⟩).val ((B.max' ⟨s, hs⟩).val - (B.min' ⟨s, hs⟩).val)
        (by have := (B.max' ⟨s, hs⟩).isLt
            have := Fin.le_def.mp (B.min'_le _ (B.max'_mem ⟨s, hs⟩)); omega) s
    else 0

/-- Definitional unfolding of `AffineWeyl.consecBlockShiftA`. -/
theorem consecBlockShiftA_def {n : ℕ} (μStar : Fin (n + 1) → ℝ) (B : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) : consecBlockShiftA μStar B s = if hs : s ∈ B then
      blockUpdateA μStar 0 (B.min' ⟨s, hs⟩).val ((B.max' ⟨s, hs⟩).val - (B.min' ⟨s, hs⟩).val)
        (by have := (B.max' ⟨s, hs⟩).isLt
            have := Fin.le_def.mp (B.min'_le _ (B.max'_mem ⟨s, hs⟩)); omega) s
    else 0 := rfl

/-- Outside `B`, `consecBlockShiftA μStar B` vanishes. -/
theorem consecBlockShiftA_of_notMem {n : ℕ} (μStar : Fin (n + 1) → ℝ) {B : Finset (Fin (n + 1))}
    {s : Fin (n + 1)} (hs : s ∉ B) : consecBlockShiftA μStar B s = 0 := dite_eq_right hs
private lemma blockUpdateA_congr {n j₁ j₂ l₁ l₂ : ℕ} {μ₁ μ₂ : Fin (n + 1) → ℝ}
    (σ : Fin (n + 1) → ℝ) (hj : j₁ = j₂) (hl : l₁ = l₂) (h₁ : j₁ + l₁ ≤ n) (h₂ : j₂ + l₂ ≤ n)
    (hμ : ∀ x ∈ consecutiveFinset n j₁ l₁, μ₁ x = μ₂ x) (s : Fin (n + 1)) :
    blockUpdateA μ₁ σ j₁ l₁ h₁ s = blockUpdateA μ₂ σ j₂ l₂ h₂ s := by
  subst hj; subst hl; simp only [blockUpdateA_def]; split_ifs with hs
  · refine congrArg (fun x ↦ σ s + 2 * x) (Finset.sum_congr rfl fun t _ ↦ ?_); have := t.isLt
    rw [hμ ⟨j₁ + t.val, by omega⟩ (mem_consecutiveFinset.mpr ⟨by dsimp; omega, by dsimp; omega⟩),
      hμ ⟨j₁ + l₁ - t.val, by omega⟩ (mem_consecutiveFinset.mpr ⟨by dsimp; omega, by dsimp; omega⟩)]
  · rfl

/-- Adding `consecBlockShiftA μStar (consecutiveFinset n j l) s` to `σ s` yields `blockUpdateA`. -/
theorem add_consecBlockShiftA_consecutiveFinset {n j l : ℕ} (hjl : j + l ≤ n)
    (μStar σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    σ s + consecBlockShiftA μStar (consecutiveFinset n j l) s = blockUpdateA μStar σ j l hjl s := by
  by_cases hs : s ∈ consecutiveFinset n j l
  · obtain ⟨hmin, hmax⟩ := consecutiveFinset_min_max hjl ⟨s, hs⟩
    have hsb := mem_consecutiveFinset.mp hs
    rw [consecBlockShiftA_def, dite_eq_left hs,
      blockUpdateA_congr 0 hmin (by omega) _ hjl (fun _ _ ↦ rfl) s,
      blockUpdateA_of_mem μStar 0 j l hjl hsb, blockUpdateA_of_mem μStar σ j l hjl hsb]; simp
  · rw [consecBlockShiftA_of_notMem _ hs, add_zero, blockUpdateA_of_notMem _ _ _ _ _ hs]

private lemma shiftedMuA_eq_of_areSeparatedBlocks {n : ℕ} (hn : 2 ≤ n)
    {A U : Finset (Fin (n + 1))} (hsep : AreSeparatedBlocks A U)
    {μ σ τ : Fin (n + 1) → ℝ} (hτ : ∀ x ∉ U, τ x = σ x) {a : Fin (n + 1)} (ha : a ∈ A) :
    τ a = σ a ∧ shiftedMuA μ τ a = shiftedMuA μ σ a := by
  have haU : a ∉ U := fun hu ↦ (hsep a ha a hu).1 rfl
  have hpU : cycPrev n a ∉ U := fun hu ↦ (hsep a ha (cycPrev n a) hu).2.2 (by
    have h := congrArg Fin.val (cycNext_cycPrev n a); rwa [val_cycNext] at h)
  have hnU : cycNext n a ∉ U := fun hu ↦ (hsep a ha (cycNext n a) hu).2.1 rfl
  refine ⟨hτ a haU, ?_⟩
  have h1 := two_mul_shiftedMuA_eq_cyc hn μ τ a; have h2 := two_mul_shiftedMuA_eq_cyc hn μ σ a
  rw [hτ a haU, hτ (cycPrev n a) hpU, hτ (cycNext n a) hnU] at h1; linarith
private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {x : α} {bs : List (Finset α)} :
    x ∈ bs.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ bs, x ∈ B := by
  induction bs with | nil => simp | cons B bs ih => simp [ih]

/-- Multi-block set-chain evaluation for pairwise cyclically separated proper consecutive blocks. -/
theorem applyWordA_consecBlockWordA_flatten {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    {blocks : List (Finset (Fin (n + 1)))} (hpw : blocks.Pairwise AreSeparatedBlocks)
    (hcon : ∀ B ∈ blocks, IsConsecutiveBlock B) (hprop : ∀ B ∈ blocks, B ≠ Finset.univ)
    (s : Fin (n + 1)) : applyWordA n μ ((blocks.map consecBlockWordA).flatten) σ s =
      σ s + (blocks.map (fun B ↦ consecBlockShiftA (shiftedMuA μ σ) B s)).sum := by
  induction blocks generalizing s with
  | nil => simp
  | cons B bs ih =>
    obtain ⟨hBsep, hpws⟩ := List.pairwise_cons.mp hpw
    obtain ⟨j, l, hjl_lt, hBeq⟩ := hcon B List.mem_cons_self; have hjl : j + l ≤ n := by omega
    have hl_lt : l < n := Nat.lt_of_le_of_ne (by omega) fun hln ↦
      hprop B List.mem_cons_self (Finset.eq_univ_of_forall fun x ↦
        hBeq ▸ mem_consecutiveFinset.mpr ⟨by omega, by have := x.isLt; omega⟩)
    let τ := applyWordA n μ ((bs.map consecBlockWordA).flatten) σ
    have hτ (x : Fin (n + 1)) :
        τ x = σ x + (bs.map (fun C ↦ consecBlockShiftA (shiftedMuA μ σ) C x)).sum :=
      ih hpws (fun C hC ↦ hcon C (List.mem_cons_of_mem B hC))
        (fun C hC ↦ hprop C (List.mem_cons_of_mem B hC)) x
    let U := bs.foldr (· ∪ ·) ∅
    have hsepU : AreSeparatedBlocks B U := fun a ha b hb ↦ by
      obtain ⟨C, hC, hbC⟩ := mem_foldr_union_iff.mp hb; exact hBsep C hC a ha b hbC
    have hτ_out {x : Fin (n + 1)} (hx : x ∉ U) : τ x = σ x := by
      rw [hτ x, List.sum_eq_zero, add_zero]; intro r hr; rcases List.mem_map.mp hr with ⟨C, hC, rfl⟩
      exact consecBlockShiftA_of_notMem _ fun hxC ↦ hx (mem_foldr_union_iff.mpr ⟨C, hC, hxC⟩)
    rw [List.map_cons, List.flatten_cons, applyWordA_append,
      show applyWordA n μ ((bs.map consecBlockWordA).flatten) σ = τ from rfl,
      hBeq, consecBlockWordA_consecutiveFinset hjl, applyWordA_jChainWordA hn hjl hl_lt μ τ,
      blockChainEvalA_def, ← add_consecBlockShiftA_consecutiveFinset hjl (shiftedMuA μ τ) τ s,
      ← hBeq, List.map_cons, List.sum_cons]
    by_cases hsB : s ∈ B
    · have hsU : s ∉ U := fun hu ↦ (hsepU s hsB s hu).1 rfl
      have hsum0 : (bs.map (fun C ↦ consecBlockShiftA (shiftedMuA μ σ) C s)).sum = 0 := by
        have h := hτ_out hsU; rw [hτ s] at h; linarith
      rw [hτ_out hsU, hsum0, add_zero, hBeq,
        add_consecBlockShiftA_consecutiveFinset hjl, add_consecBlockShiftA_consecutiveFinset hjl]
      exact blockUpdateA_congr σ rfl rfl hjl hjl
        (fun x hx ↦ (shiftedMuA_eq_of_areSeparatedBlocks hn hsepU (fun _ ↦ hτ_out) (hBeq ▸ hx)).2) s
    · rw [consecBlockShiftA_of_notMem _ hsB, consecBlockShiftA_of_notMem _ hsB,
        add_zero, zero_add, hτ s]

/-- Maximal consecutive block of `K` containing `y` (`∅` when `y ∉ K`). -/
def linearBlockOf {n : ℕ} (K : Finset (Fin (n + 1))) (y : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  if hy : y ∈ K then
    let L := Finset.univ.filter fun a ↦ a ≤ y ∧ Finset.Icc a y ⊆ K
    let R := Finset.univ.filter fun b ↦ y ≤ b ∧ Finset.Icc y b ⊆ K
    have hL : L.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl, by simp [hy]⟩⟩
    have hR : R.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl, by simp [hy]⟩⟩
    consecutiveFinset n (L.min' hL).val ((R.max' hR).val - (L.min' hL).val)
  else ∅

/-- Definitional unfolding of `AffineWeyl.linearBlockOf`. -/
theorem linearBlockOf_def {n : ℕ} (K : Finset (Fin (n + 1))) (y : Fin (n + 1)) :
    linearBlockOf K y = if hy : y ∈ K then
      let L := Finset.univ.filter fun a ↦ a ≤ y ∧ Finset.Icc a y ⊆ K
      let R := Finset.univ.filter fun b ↦ y ≤ b ∧ Finset.Icc y b ⊆ K
      have hL : L.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl, by simp [hy]⟩⟩
      have hR : R.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl, by simp [hy]⟩⟩
      consecutiveFinset n (L.min' hL).val ((R.max' hR).val - (L.min' hL).val)
    else ∅ := rfl

/-- Proper-subset set-chain evaluation vector $\bm{\sigma}^*$ on `J ⊆ Fin (n + 1)`. -/
noncomputable def properSubsetEvalA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (J : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) : ℝ := if hJc : (Finset.univ \ J).Nonempty then
      let x₀ := (Finset.univ \ J).min' hJc
      let r₀ : Fin (n + 1) := ⟨(x₀.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      let τ := cyclicShiftPerm n r₀; let J' := J.map τ.symm.toEmbedding
      σ s + consecBlockShiftA (shiftedMuA (μ ∘ τ) (σ ∘ τ)) (linearBlockOf J' (τ.symm s)) (τ.symm s)
    else σ s

/-- Definitional unfolding of `AffineWeyl.properSubsetEvalA`. -/
theorem properSubsetEvalA_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (J : Finset (Fin (n + 1)))
    (s : Fin (n + 1)) : properSubsetEvalA μ σ J s = if hJc : (Finset.univ \ J).Nonempty then
      let x₀ := (Finset.univ \ J).min' hJc
      let r₀ : Fin (n + 1) := ⟨(x₀.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      let τ := cyclicShiftPerm n r₀; let J' := J.map τ.symm.toEmbedding
      σ s + consecBlockShiftA (shiftedMuA (μ ∘ τ) (σ ∘ τ)) (linearBlockOf J' (τ.symm s)) (τ.symm s)
    else σ s := rfl

/-- Outside `J`, `properSubsetEvalA μ σ J` agrees with `σ`. -/
theorem properSubsetEvalA_of_notMem {n : ℕ} (μ σ : Fin (n + 1) → ℝ) {J : Finset (Fin (n + 1))}
    {s : Fin (n + 1)} (hs : s ∉ J) : properSubsetEvalA μ σ J s = σ s := by
  rw [properSubsetEvalA_def]; by_cases hJc : (Finset.univ \ J).Nonempty
  · rw [dite_eq_left hJc]
    let x₀ := (Finset.univ \ J).min' hJc
    let r₀ : Fin (n + 1) := ⟨(x₀.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    let τ := cyclicShiftPerm n r₀
    have hs' : τ.symm s ∉ J.map τ.symm.toEmbedding := by
      rw [Finset.mem_map_equiv]; simp only [Equiv.symm_symm, Equiv.apply_symm_apply]; exact hs
    change σ s + consecBlockShiftA _ (linearBlockOf (J.map τ.symm.toEmbedding) (τ.symm s))
      (τ.symm s) = σ s
    rw [linearBlockOf_def, dite_eq_right hs',
      consecBlockShiftA_of_notMem _ (Finset.notMem_empty _), add_zero]
  · exact dite_eq_right hJc

private lemma cyclicShiftPerm_succ_last {n : ℕ} (x : Fin (n + 1)) :
    cyclicShiftPerm n ⟨(x.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ (Fin.last n) = x := by
  ext; simp only [val_cyclicShiftPerm_apply, Fin.val_last, Nat.add_mod_mod]
  rw [show n + (x.val + 1) = x.val + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
private lemma sub_eq_of_eq {a b j l : ℕ} (ha : a = j) (hb : b = j + l) : b - a = l := by omega
private lemma linearBlockOf_eq_of_separated {n j l : ℕ} (hjl : j + l ≤ n)
    {K : Finset (Fin (n + 1))} (hsub : consecutiveFinset n j l ⊆ K)
    (hsep : AreLinearlySeparatedBlocks (consecutiveFinset n j l) (K \ consecutiveFinset n j l))
    {y : Fin (n + 1)} (hy : y ∈ consecutiveFinset n j l) :
    linearBlockOf K y = consecutiveFinset n j l := by
  have hyK : y ∈ K := hsub hy; have hyb := mem_consecutiveFinset.mp hy
  rw [linearBlockOf_def, dite_eq_left hyK]
  let L := Finset.univ.filter fun a : Fin (n + 1) ↦ a ≤ y ∧ Finset.Icc a y ⊆ K
  let R := Finset.univ.filter fun b : Fin (n + 1) ↦ y ≤ b ∧ Finset.Icc y b ⊆ K
  have hjL : (⟨j, by omega⟩ : Fin (n + 1)) ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega), fun x hx ↦
      hsub (mem_consecutiveFinset.mpr ⟨by have := Fin.le_def.mp (Finset.mem_Icc.mp hx).1; omega,
        by have := Fin.le_def.mp (Finset.mem_Icc.mp hx).2; omega⟩)⟩
  have hL_ge : ∀ a ∈ L, j ≤ a.val := fun a ha ↦ by
    by_contra hlt; let z : Fin (n + 1) := ⟨j - 1, by omega⟩
    have hzK : z ∈ K := (Finset.mem_filter.mp ha).2.2
      (Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp [z]; omega),
        Fin.le_def.mpr (by dsimp [z]; omega)⟩)
    have hzB : z ∉ consecutiveFinset n j l := by rw [mem_consecutiveFinset]; dsimp [z]; omega
    exact (hsep ⟨j, by omega⟩ (mem_consecutiveFinset.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
      z (Finset.mem_sdiff.mpr ⟨hzK, hzB⟩)).2.2 (by dsimp [z]; omega)
  have hlR : (⟨j + l, by omega⟩ : Fin (n + 1)) ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega), fun x hx ↦
      hsub (mem_consecutiveFinset.mpr ⟨by have := Fin.le_def.mp (Finset.mem_Icc.mp hx).1; omega,
        by have := Fin.le_def.mp (Finset.mem_Icc.mp hx).2; dsimp at this; omega⟩)⟩
  have hR_le : ∀ b ∈ R, b.val ≤ j + l := fun b hb ↦ by
    by_contra hgt; have := b.isLt; let w : Fin (n + 1) := ⟨j + l + 1, by omega⟩
    have hwK : w ∈ K := (Finset.mem_filter.mp hb).2.2
      (Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp [w]; omega),
        Fin.le_def.mpr (by dsimp [w]; omega)⟩)
    have hwB : w ∉ consecutiveFinset n j l := by rw [mem_consecutiveFinset]; dsimp [w]; omega
    exact (hsep ⟨j + l, by omega⟩ (mem_consecutiveFinset.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
      w (Finset.mem_sdiff.mpr ⟨hwK, hwB⟩)).2.1 rfl
  have hmin (p : L.Nonempty) : (L.min' p).val = j := le_antisymm
    (by simpa using Fin.le_def.mp (L.min'_le ⟨j, by omega⟩ hjL)) (hL_ge _ (L.min'_mem p))
  have hmax (p : R.Nonempty) : (R.max' p).val = j + l := le_antisymm
    (hR_le _ (R.max'_mem p)) (by simpa using Fin.le_def.mp (R.le_max' ⟨j + l, by omega⟩ hlR))
  exact congrArg₂ (consecutiveFinset n) (hmin _) (sub_eq_of_eq (hmin _) (hmax _))
private lemma pairwise_areSeparatedBlocks_of_ne {n : ℕ} {blocks : List (Finset (Fin (n + 1)))}
    (hpw : blocks.Pairwise AreSeparatedBlocks) {A B : Finset (Fin (n + 1))}
    (hA : A ∈ blocks) (hB : B ∈ blocks) (hne : A ≠ B) : AreSeparatedBlocks A B := by
  induction blocks with
  | nil => cases hA
  | cons C bs ih =>
    obtain ⟨hC, hpws⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · exact (hne rfl).elim
    · exact hC B hB'
    · exact (hC A hA').symm
    · exact ih hpws hA' hB'
private lemma sum_consecBlockShiftA_eq_single {n : ℕ} (μStar : Fin (n + 1) → ℝ)
    {blocks : List (Finset (Fin (n + 1)))} (hpw : blocks.Pairwise AreSeparatedBlocks)
    {B : Finset (Fin (n + 1))} (hB : B ∈ blocks) {y : Fin (n + 1)} (hy : y ∈ B) :
    (blocks.map (fun C ↦ consecBlockShiftA μStar C y)).sum = consecBlockShiftA μStar B y := by
  induction blocks with
  | nil => cases hB
  | cons C bs ih =>
    obtain ⟨hC, hpws⟩ := List.pairwise_cons.mp hpw; rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hB with rfl | hB'
    · rw [List.sum_eq_zero, add_zero]; intro r hr; rcases List.mem_map.mp hr with ⟨D, hD, rfl⟩
      exact consecBlockShiftA_of_notMem _ fun hyD ↦ (hC D hD y hy y hyD).1 rfl
    · rw [consecBlockShiftA_of_notMem _ (fun hyC ↦ (hC B hB' y hyC y hy).1 rfl), zero_add,
        ih hpws hB']

/-- For `2 ≤ n` and any proper subset `J ≠ Finset.univ`, there exists a generator word `w`
supported in `J` whose type-$\mathbf{A}_n^{(1)}$ action on `σ` equals `properSubsetEvalA μ σ J`. -/
theorem exists_word_applyWordA_eq_properSubsetEvalA {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    {J : Finset (Fin (n + 1))} (hJlt : J ≠ Finset.univ) :
    ∃ w : List (Fin (n + 1)), (∀ t ∈ w, t ∈ J) ∧ applyWordA n μ w σ = properSubsetEvalA μ σ J := by
  have hJc : (Finset.univ \ J).Nonempty := Finset.sdiff_nonempty.mpr fun huniv ↦
    hJlt (Finset.eq_univ_iff_forall.mpr fun x ↦ huniv (Finset.mem_univ x))
  let x₀ := (Finset.univ \ J).min' hJc
  let r₀ : Fin (n + 1) := ⟨(x₀.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  let τ := cyclicShiftPerm n r₀; let J' := J.map τ.symm.toEmbedding
  have hr_last : Fin.last n ∉ J' := by
    dsimp only [J', τ]; rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_symm, r₀, cyclicShiftPerm_succ_last]
    exact (Finset.mem_sdiff.mp ((Finset.univ \ J).min'_mem hJc)).2
  by_cases hJ'ne : J'.Nonempty
  · have hJ'lt : J' ≠ Finset.univ := fun huniv ↦ hr_last (huniv ▸ Finset.mem_univ _)
    rcases exists_cyclic_block_decomp hn hJ'ne hJ'lt with ⟨_, blocks, _, hJ'eq, hpw, hcon⟩ |
      ⟨⟨_, hlast_in⟩, _⟩
    · have hprop : ∀ B ∈ blocks, B ≠ Finset.univ := fun B hB huniv ↦
        hJ'lt (Finset.eq_univ_of_forall fun y ↦
          hJ'eq ▸ mem_foldr_union_iff.mpr ⟨B, hB, huniv ▸ Finset.mem_univ y⟩)
      let w' := (blocks.map consecBlockWordA).flatten
      refine ⟨w'.map τ, fun t ht ↦ ?_, ?_⟩
      · rcases List.mem_map.mp ht with ⟨y, hyw, rfl⟩
        rcases List.mem_flatten.mp hyw with ⟨u, hu, hyu⟩
        rcases List.mem_map.mp hu with ⟨B, hB, rfl⟩; obtain ⟨j, l, hjl_lt, hBeq⟩ := hcon B hB
        rw [hBeq, consecBlockWordA_consecutiveFinset (by omega)] at hyu
        have hyJ' : y ∈ J' := hJ'eq ▸ mem_foldr_union_iff.mpr
          ⟨B, hB, hBeq ▸ mem_consecutiveFinset_of_mem_jChainWordA hyu⟩
        dsimp only [J'] at hyJ'; rw [Finset.mem_map_equiv] at hyJ'
        simpa only [Equiv.symm_symm] using hyJ'
      · have heval : properSubsetEvalA μ σ J ∘ τ = applyWordA n (μ ∘ τ) w' (σ ∘ τ) := by
          ext y; simp only [Function.comp_apply, properSubsetEvalA_def, dite_eq_left hJc]
          change σ (τ y) + consecBlockShiftA (shiftedMuA (μ ∘ τ) (σ ∘ τ))
              (linearBlockOf J' (τ.symm (τ y))) (τ.symm (τ y)) = _
          rw [Equiv.symm_apply_apply,
            applyWordA_consecBlockWordA_flatten hn (μ ∘ τ) (σ ∘ τ) hpw hcon hprop y]
          dsimp only [Function.comp_apply]; by_cases hy : y ∈ J'
          · obtain ⟨B, hB, hyB⟩ := mem_foldr_union_iff.mp (hJ'eq ▸ hy)
            have hsub : B ⊆ J' := fun z hz ↦ hJ'eq ▸ mem_foldr_union_iff.mpr ⟨B, hB, hz⟩
            have hsep : AreLinearlySeparatedBlocks B (J' \ B) :=
              AreSeparatedBlocks.areLinearlySeparatedBlocks fun a ha b hb ↦ by
                obtain ⟨hbJ', hbB⟩ := Finset.mem_sdiff.mp hb
                obtain ⟨C, hC, hbC⟩ := mem_foldr_union_iff.mp (hJ'eq ▸ hbJ')
                exact pairwise_areSeparatedBlocks_of_ne hpw hB hC (fun hEq ↦ hbB (hEq ▸ hbC))
                  a ha b hbC
            obtain ⟨j, l, hjl_lt, rfl⟩ := hcon B hB
            rw [linearBlockOf_eq_of_separated (by omega) hsub hsep hyB,
              sum_consecBlockShiftA_eq_single _ hpw hB hyB]
          · rw [linearBlockOf_def, dite_eq_right hy,
              consecBlockShiftA_of_notMem _ (Finset.notMem_empty y), List.sum_eq_zero]
            intro r hr; rcases List.mem_map.mp hr with ⟨C, hC, rfl⟩
            exact consecBlockShiftA_of_notMem _ fun hyC ↦
              hy (hJ'eq ▸ mem_foldr_union_iff.mpr ⟨C, hC, hyC⟩)
        rw [applyWordA_comp_cyclicShiftPerm_eq n r₀ μ σ w'] at heval
        ext s; have hs := congrFun heval (τ.symm s); dsimp only [τ] at hs ⊢
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs.symm
    · exact (hr_last hlast_in).elim
  · refine ⟨[], by simp, ?_⟩; ext s; rw [applyWordA_nil, properSubsetEvalA_of_notMem μ σ]
    intro hs; exact hJ'ne ⟨τ.symm s,
      by rw [Finset.mem_map_equiv]; simpa only [Equiv.symm_symm, Equiv.apply_symm_apply] using hs⟩

/-- Orbit closure under set-chain evaluation on any proper subset `J ≠ Finset.univ` (`2 ≤ n`). -/
theorem properSubsetEvalA_mem_orbitA {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin (n + 1))}
    (hJlt : J ≠ Finset.univ) {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitA n μ) :
    properSubsetEvalA μ σ J ∈ orbitA n μ := by
  obtain ⟨w, _, hw⟩ := exists_word_applyWordA_eq_properSubsetEvalA hn μ σ hJlt
  exact hw ▸ applyWordA_mem_orbitA hσ w

/-! ### Section 4: Type-$\mathbf{A}_n^{(1)}$ Permutation-Formula Orbit Closure -/

/-- Prefix sum $A(m) = \sum_{k < m} \mu_k^*$ of `shiftedMuA μ σ` for `m : Fin (n + 1)`. -/
noncomputable def shiftedMuPrefixSumA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) : ℝ :=
  ∑ k ∈ Finset.Iio m, shiftedMuA μ σ k

/-- Definitional unfolding of `AffineWeyl.shiftedMuPrefixSumA`. -/
theorem shiftedMuPrefixSumA_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    shiftedMuPrefixSumA μ σ m = ∑ k ∈ Finset.Iio m, shiftedMuA μ σ k := rfl

@[simp] theorem shiftedMuPrefixSumA_zero {n : ℕ} (μ σ : Fin (n + 1) → ℝ) :
    shiftedMuPrefixSumA μ σ 0 = 0 := by
  rw [shiftedMuPrefixSumA_def]; exact Finset.sum_eq_zero fun k hk ↦
    (Nat.not_lt_zero k.val (Fin.lt_def.mp (Finset.mem_Iio.mp hk))).elim

@[simp] theorem shiftedMuPrefixSumA_succ_sub_castSucc {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (r : Fin n) :
    shiftedMuPrefixSumA μ σ r.succ - shiftedMuPrefixSumA μ σ r.castSucc =
      shiftedMuA μ σ r.castSucc := by
  rw [shiftedMuPrefixSumA_def, shiftedMuPrefixSumA_def,
    show Finset.Iio r.succ = insert r.castSucc (Finset.Iio r.castSucc) by
      ext x; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]; omega, Finset.sum_insert Finset.notMem_Iio_self]; ring

/-- Type-$\mathbf{A}_n^{(1)}$ permutation-formula vector $\bm{\sigma}_f^{\mathbf{A}}$. -/
noncomputable def permOrbitVecA {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : ℝ :=
  σ i + 2 * ∑ q ∈ Finset.Iic i, (shiftedMuPrefixSumA μ σ (f q) - shiftedMuPrefixSumA μ σ q)

/-- Definitional unfolding of `AffineWeyl.permOrbitVecA`. -/
theorem permOrbitVecA_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : permOrbitVecA μ σ f i =
      σ i + 2 * ∑ q ∈ Finset.Iic i, (shiftedMuPrefixSumA μ σ (f q) - shiftedMuPrefixSumA μ σ q) :=
  rfl

@[simp] theorem permOrbitVecA_one {n : ℕ} (μ σ : Fin (n + 1) → ℝ) :
    permOrbitVecA μ σ 1 = σ := by ext i; simp [permOrbitVecA_def]
private lemma sum_perm_eq_of_mapsTo {α : Type*} {S : Finset α} (f : Equiv.Perm α)
    (hf : ∀ q ∈ S, f q ∈ S) (A : α → ℝ) : ∑ q ∈ S, A (f q) = ∑ q ∈ S, A q := by
  classical
  have heq : S.map f.toEmbedding = S := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨q, hq, rfl⟩; exact hf q hq)
    (by rw [Finset.card_map])
  conv_rhs => rw [← heq, Finset.sum_map]
  rfl

/-- At `Fin.last n`, `permOrbitVecA μ σ f` always equals `σ (Fin.last n)`. -/
@[simp] theorem permOrbitVecA_last {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (n + 1))) :
    permOrbitVecA μ σ f (Fin.last n) = σ (Fin.last n) := by
  rw [permOrbitVecA_def, Finset.sum_sub_distrib,
    show Finset.Iic (Fin.last n) = Finset.univ by ext x; simp [Fin.le_last],
    sum_perm_eq_of_mapsTo f (fun _ _ ↦ Finset.mem_univ _) (shiftedMuPrefixSumA μ σ),
    sub_self, mul_zero, add_zero]

private lemma sum_Iic_step {n : ℕ} (f : Fin (n + 1) → ℝ) {a b : Fin (n + 1)}
    (hab : b.val = a.val + 1) : ∑ q ∈ Finset.Iic b, f q = f b + ∑ q ∈ Finset.Iic a, f q := by
  rw [show Finset.Iic b = insert b (Finset.Iic a) by
    ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Iic, Fin.le_def]; omega)]

/-- Right-multiplying `f` by `adjSwap n r` applies `reflA n μ r.castSucc` (`2 ≤ n`). -/
theorem permOrbitVecA_mul_adjSwap {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    (f : Equiv.Perm (Fin (n + 1))) (r : Fin n) :
    permOrbitVecA μ σ (f * adjSwap n r) = reflA n μ r.castSucc (permOrbitVecA μ σ f) := by
  let A := shiftedMuPrefixSumA μ σ; let τ := permOrbitVecA μ σ f; ext k
  by_cases hkr : k = r.castSucc
  · subst hkr
    have hA_step : A r.succ - A r.castSucc = shiftedMuA μ σ r.castSucc :=
      shiftedMuPrefixSumA_succ_sub_castSucc μ σ r
    have hlhs : permOrbitVecA μ σ (f * adjSwap n r) r.castSucc - τ r.castSucc =
        2 * (A (f r.succ) - A (f r.castSucc)) := by
      dsimp only [τ, A]; rw [permOrbitVecA_def, permOrbitVecA_def]
      have hsplit (g : Equiv.Perm (Fin (n + 1))) :
          ∑ q ∈ Finset.Iic r.castSucc, (A (g q) - A q) =
            (A (g r.castSucc) - A r.castSucc) + ∑ q ∈ Finset.Iio r.castSucc, (A (g q) - A q) := by
        rw [show Finset.Iic r.castSucc = insert r.castSucc (Finset.Iio r.castSucc) by
          ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt],
          Finset.sum_insert Finset.notMem_Iio_self]
      rw [hsplit (f * adjSwap n r), hsplit f, show ∑ q ∈ Finset.Iio r.castSucc,
          (A ((f * adjSwap n r) q) - A q) = ∑ q ∈ Finset.Iio r.castSucc, (A (f q) - A q) from
        Finset.sum_congr rfl fun q hq ↦ by
          rw [Finset.mem_Iio, Fin.lt_def, Fin.val_castSucc] at hq
          rw [Equiv.Perm.mul_apply, adjSwap_def,
            Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
              (Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega))],
        Equiv.Perm.mul_apply, adjSwap_apply_castSucc]; ring
    have hnext_eq : cycNext n r.castSucc = r.succ := cycNext_eq_add_one r.isLt
    have hτ_succ : τ r.succ - τ r.castSucc =
        σ r.succ - σ r.castSucc + 2 * (A (f r.succ) - A r.succ) := by
      dsimp only [τ, A]; rw [permOrbitVecA_def, permOrbitVecA_def,
        sum_Iic_step _ (a := r.castSucc) rfl]; ring
    have hτ_prev : τ r.castSucc - τ (cycPrev n r.castSucc) =
        σ r.castSucc - σ (cycPrev n r.castSucc) + 2 * (A (f r.castSucc) - A r.castSucc) := by
      by_cases hr0 : r.val = 0
      · dsimp only [τ, A]
        rw [show r.castSucc = 0 from Fin.ext hr0, show cycPrev n (0 : Fin (n + 1)) = Fin.last n by
          ext; simp [val_cycPrev, Nat.mod_eq_of_lt (Nat.lt_succ_self n)], permOrbitVecA_last,
          permOrbitVecA_def, show Finset.Iic (0 : Fin (n + 1)) = {0} by ext x; simp only
            [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.val_zero]; omega,
          Finset.sum_singleton]; ring
      · dsimp only [τ, A]; rw [cycPrev_eq_sub_one (Nat.pos_of_ne_zero hr0),
          permOrbitVecA_def, permOrbitVecA_def, sum_Iic_step _ (a := ⟨r.castSucc.val - 1, by omega⟩)
            (by simp only [Fin.val_castSucc]; omega)]; ring
    have hrefl := reflA_apply_eq_add_cyc hn μ τ r.castSucc
    have h2μ := two_mul_shiftedMuA_eq_cyc hn μ σ r.castSucc
    rw [hnext_eq] at hrefl h2μ; linarith
  · rw [reflA_apply_ne n μ hkr, permOrbitVecA_def, permOrbitVecA_def,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hmaps : ∀ q ∈ Finset.Iic k, adjSwap n r q ∈ Finset.Iic k := fun q hq ↦ by
      rw [Finset.mem_Iic, Fin.le_def] at hq ⊢
      have hne_val : k.val ≠ r.val := fun hv ↦ hkr (Fin.ext hv); rw [adjSwap_def]
      by_cases hqc : q = r.castSucc
      · subst hqc; rw [Equiv.swap_apply_left]; simp only [Fin.val_castSucc] at hq
        simp only [Fin.val_succ]; omega
      · by_cases hqs : q = r.succ
        · subst hqs; rw [Equiv.swap_apply_right]; simp only [Fin.val_succ] at hq
          simp only [Fin.val_castSucc]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hqc hqs]; exact hq
    have hsum := sum_perm_eq_of_mapsTo (adjSwap n r) hmaps (fun q ↦ A (f q))
    dsimp only [A] at hsum; simp_rw [Equiv.Perm.mul_apply, hsum]

/-- Orbit closure under `permOrbitVecA` for every `f : Equiv.Perm (Fin (n + 1))` (`2 ≤ n`). -/
theorem permOrbitVecA_mem_orbitA {n : ℕ} (hn : 2 ≤ n) {μ σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitA n μ) (f : Equiv.Perm (Fin (n + 1))) : permOrbitVecA μ σ f ∈ orbitA n μ := by
  induction f using perm_induction_adjSwap with
  | h1 => simpa using hσ
  | hmul g r ih => rw [permOrbitVecA_mul_adjSwap hn]; exact reflA_mem_orbitA ih r.castSucc

/-- Embedding of `g : Equiv.Perm (Fin (l + 2))` onto `{j, …, j + l + 1}` inside `Fin (n + 1)` when
`j + l < n`, fixing all indices outside `{j, …, j + l + 1}`. -/
def embedBlockPerm (n j l : ℕ) (hjl : j + l < n) (g : Equiv.Perm (Fin (l + 2))) :
    Equiv.Perm (Fin (n + 1)) :=
  let F (h : Equiv.Perm (Fin (l + 2))) (x : Fin (n + 1)) : Fin (n + 1) :=
    if hx : j ≤ x.val ∧ x.val ≤ j + l + 1 then
      ⟨j + (h ⟨x.val - j, by omega⟩).val, by have := (h ⟨x.val - j, by omega⟩).isLt; omega⟩
    else x
  have hinv (h₁ h₂ : Equiv.Perm (Fin (l + 2))) (hh : ∀ z, h₁ (h₂ z) = z) (i : Fin (n + 1)) :
      F h₁ (F h₂ i) = i := by
    by_cases hi : j ≤ i.val ∧ i.val ≤ j + l + 1
    · rw [show F h₂ i = ⟨j + (h₂ ⟨i.val - j, by omega⟩).val,
        by have := (h₂ ⟨i.val - j, by omega⟩).isLt; omega⟩ from dite_eq_left hi]; dsimp only [F]
      rw [dite_eq_left (by have := (h₂ ⟨i.val - j, by omega⟩).isLt; omega)]; ext; dsimp
      rw [show (⟨j + (h₂ ⟨i.val - j, by omega⟩).val - j, by omega⟩ : Fin (l + 2)) =
        h₂ ⟨i.val - j, by omega⟩ from Fin.ext (by dsimp; omega), hh]; dsimp; omega
    · rw [show F h₂ i = i from dite_eq_right hi]; exact dite_eq_right hi
  ⟨F g, F g.symm, hinv g.symm g g.symm_apply_apply, hinv g g.symm g.apply_symm_apply⟩

/-- Definitional unfolding of `AffineWeyl.embedBlockPerm` at `i`. -/
@[simp, grind =] theorem embedBlockPerm_apply (n j l : ℕ) (hjl : j + l < n)
    (g : Equiv.Perm (Fin (l + 2))) (i : Fin (n + 1)) :
    embedBlockPerm n j l hjl g i = if hi : j ≤ i.val ∧ i.val ≤ j + l + 1 then
      ⟨j + (g ⟨i.val - j, by omega⟩).val, by have := (g ⟨i.val - j, by omega⟩).isLt; omega⟩
    else i := rfl

/-- Outside `consecutiveFinset n j l`, `permOrbitVecA` for `embedBlockPerm` fixes `σ`. -/
theorem permOrbitVecA_embedBlockPerm_of_notMem {n j l : ℕ} (hjl : j + l < n)
    (μ σ : Fin (n + 1) → ℝ) (g : Equiv.Perm (Fin (l + 2))) {i : Fin (n + 1)}
    (hi : i ∉ consecutiveFinset n j l) :
    permOrbitVecA μ σ (embedBlockPerm n j l hjl g) i = σ i := by
  rw [mem_consecutiveFinset] at hi; rw [permOrbitVecA_def, Finset.sum_sub_distrib,
    sum_perm_eq_of_mapsTo (embedBlockPerm n j l hjl g) (fun q hq ↦ ?_) (shiftedMuPrefixSumA μ σ),
    sub_self, mul_zero, add_zero]
  rw [Finset.mem_Iic, Fin.le_def] at hq ⊢; rw [embedBlockPerm_apply]; split_ifs with hqb
  · dsimp; have := (g ⟨q.val - j, by omega⟩).isLt; omega
  · exact hq

/-- Orbit closure under `permOrbitVecA` for any `embedBlockPerm` (`2 ≤ n`). -/
theorem permOrbitVecA_embedBlockPerm_mem_orbitA {n j l : ℕ} (hn : 2 ≤ n) (hjl : j + l < n)
    {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitA n μ) (g : Equiv.Perm (Fin (l + 2))) :
    permOrbitVecA μ σ (embedBlockPerm n j l hjl g) ∈ orbitA n μ :=
  permOrbitVecA_mem_orbitA hn hσ (embedBlockPerm n j l hjl g)

/-! ### Section 5: Non-Vacuity Concrete Witnesses -/

/-- Concrete `n = 2` witness for `jChainWordA`, `blockChainEvalA`, and `properSubsetEvalA`. -/
theorem exists_jChainWordA_eval_witness :
    ∃ (μ : Fin 3 → ℝ) (hjl : 0 + 1 ≤ 2),
      jChainWordA 2 0 1 hjl = [0, 1, 0] ∧ blockChainEvalA μ 0 0 1 hjl 0 = 4 ∧
      blockChainEvalA μ 0 0 1 hjl ≠ 0 ∧ blockChainEvalA μ 0 0 1 hjl ∈ orbitA 2 μ ∧
      properSubsetEvalA μ 0 (consecutiveFinset 2 0 1) ∈ orbitA 2 μ := by
  let μ : Fin 3 → ℝ := ![1, 1, 1]; have hjl : 0 + 1 ≤ 2 := by decide
  have heval0 : blockChainEvalA μ 0 0 1 hjl 0 = 4 := by
    rw [← applyWordA_jChainWordA (by decide : 2 ≤ 2) hjl (by decide : 1 < 2) μ 0]
    change reflA 2 μ 0 (reflA 2 μ 1 (reflA 2 μ 0 0)) 0 = 4
    have hc : cycPrev 2 0 = 2 ∧ cycNext 2 0 = 1 ∧ cycPrev 2 1 = 0 ∧ cycNext 2 1 = 2 := by decide
    rw [reflA_apply_eq_add_cyc (by decide), hc.1, hc.2.1,
      reflA_apply_ne 2 μ (by decide : (2 : Fin 3) ≠ 1),
      reflA_apply_ne 2 μ (by decide : (2 : Fin 3) ≠ 0), reflA_apply_eq_add_cyc (by decide),
      hc.2.2.1, hc.2.2.2, reflA_apply_ne 2 μ (by decide : (0 : Fin 3) ≠ 1),
      reflA_apply_eq_add_cyc (by decide), hc.1, hc.2.1,
      reflA_apply_ne 2 μ (by decide : (2 : Fin 3) ≠ 0)]; norm_num [μ]
  exact ⟨μ, hjl, rfl, heval0, fun h0 ↦ by have := congrFun h0 0; norm_num [heval0] at this,
    blockChainEvalA_mem_orbitA (by decide) hjl (by decide) (zero_mem_orbitA 2 μ),
    properSubsetEvalA_mem_orbitA (by decide) (by decide) (zero_mem_orbitA 2 μ)⟩

/-- Concrete `n = 2` witness for `permOrbitVecA` at `μ = ![1, 1, 1]` and `f = adjSwap 2 0`. -/
theorem exists_permOrbitVecA_witness : ∃ (μ : Fin 3 → ℝ) (f : Equiv.Perm (Fin 3)),
    permOrbitVecA μ 0 f 0 = 2 ∧ permOrbitVecA μ 0 f ≠ 0 ∧ permOrbitVecA μ 0 f ∈ orbitA 2 μ := by
  let μ : Fin 3 → ℝ := ![1, 1, 1]; let f : Equiv.Perm (Fin 3) := adjSwap 2 0
  have hf0 : permOrbitVecA μ 0 f 0 = 2 := by
    rw [show f = 1 * adjSwap 2 0 from (one_mul _).symm,
      permOrbitVecA_mul_adjSwap (by decide : 2 ≤ 2) μ 0 1 0, permOrbitVecA_one]
    change reflA 2 μ 0 0 0 = 2; rw [reflA_apply_eq_add_cyc (by decide)]; norm_num [μ]
  exact ⟨μ, f, hf0, fun h0 ↦ by have := congrFun h0 0; norm_num [hf0] at this,
    permOrbitVecA_mem_orbitA (by decide) (zero_mem_orbitA 2 μ) f⟩
end AffineWeyl
