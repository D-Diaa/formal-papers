module

public import PaperLib.Combinatorics.KeyPolynomial.GreedyPerturbation

/-!
# Top-Down Thread-Step Operator and Kohnert-Drop Monotonicity

This module defines the top-down level-by-level greedy thread-step operator `threadStep u S k`,
establishes its support, value bounds, threshold splitting, and exact fiber decomposition, and
proves that it preserves `GaleSetLe` and `IsLeftSwap` under Kohnert-type drops on `S`.

## Main declarations

- `KeyPolynomial.IsLeftSwapOn`: left-swap chains supported on a subset `A ⊆ Fin n`.
- `KeyPolynomial.threadStepAux`, `KeyPolynomial.threadStep`, `KeyPolynomial.threadStep_def`:
  recursive top-down greedy matching by length level from column `k + 1` to column `k`.
- `KeyPolynomial.threadStepAux_eq_of_sup_le`, `KeyPolynomial.threadStepAux_eq_zero_of_notMem`,
  `KeyPolynomial.threadStepAux_bounds`, `KeyPolynomial.threadStepAux_congr_le`,
  `KeyPolynomial.threadStepAux_split_threshold`: structural properties of `threadStepAux`.
- `KeyPolynomial.threadStep_pos_iff`, `KeyPolynomial.threadStep_gt_iff`,
  `KeyPolynomial.threadStep_fiber`: support, upper-level, and exact fiber characterizations.
- `KeyPolynomial.isLeftSwap_threadStep_dropSet`: left-swap monotonicity and Gale preservation of
  `threadStep` under a Kohnert-type drop `r ↦ r'` on `S`.
-/

@[expose] public section

namespace KeyPolynomial

section ThreadStep

variable {n : ℕ}

/-- Left-swap chains whose swaps all lie inside a fixed subset `A ⊆ Fin n`. -/
def IsLeftSwapOn (A : Finset (Fin n)) (α β : Fin n → ℕ) : Prop :=
  Relation.ReflTransGen
    (fun f g ↦ ∃ i j : Fin n,
      i ∈ A ∧ j ∈ A ∧ i < j ∧ f i < f j ∧ g = f ∘ Equiv.swap i j) α β

/-- Reflexivity of `IsLeftSwapOn`. -/
theorem isLeftSwapOn_refl (A : Finset (Fin n)) (α : Fin n → ℕ) : IsLeftSwapOn A α α :=
  Relation.ReflTransGen.refl

/-- Single-step constructor for `IsLeftSwapOn`. -/
theorem isLeftSwapOn_single {A : Finset (Fin n)} {α : Fin n → ℕ} {i j : Fin n}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) (hlt : α i < α j) :
    IsLeftSwapOn A α (α ∘ Equiv.swap i j) :=
  Relation.ReflTransGen.single ⟨i, j, hi, hj, hij, hlt, rfl⟩

/-- Transitivity of `IsLeftSwapOn`. -/
theorem IsLeftSwapOn.trans {A : Finset (Fin n)} {α β γ : Fin n → ℕ}
    (h1 : IsLeftSwapOn A α β) (h2 : IsLeftSwapOn A β γ) : IsLeftSwapOn A α γ :=
  Relation.ReflTransGen.trans h1 h2

/-- Enlarging the support set preserves `IsLeftSwapOn`. -/
theorem IsLeftSwapOn.mono {A B : Finset (Fin n)} (hsub : A ⊆ B) {α β : Fin n → ℕ}
    (h : IsLeftSwapOn A α β) : IsLeftSwapOn B α β := by
  induction h with
  | refl => exact isLeftSwapOn_refl _ _
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, hi, hj, hij, hlt, rfl⟩
    exact ih.trans (isLeftSwapOn_single (hsub hi) (hsub hj) hij hlt)

/-- Forgetting the support set embeds `IsLeftSwapOn` into `IsLeftSwap`. -/
theorem IsLeftSwapOn.isLeftSwap {A : Finset (Fin n)} {α β : Fin n → ℕ}
    (h : IsLeftSwapOn A α β) : IsLeftSwap α β := by
  induction h with
  | refl => exact isLeftSwap_refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, _, _, hij, hlt, rfl⟩
    exact ih.trans (IsLeftSwapStep.isLeftSwap ⟨i, j, hij, hlt, rfl⟩)

/-- Overwriting entries on a set `M` disjoint from `A` preserves `IsLeftSwapOn A`. -/
theorem IsLeftSwapOn.overwrite_disjoint {A M : Finset (Fin n)} (hdisj : Disjoint A M)
    (g : Fin n → ℕ) {α β : Fin n → ℕ} (h : IsLeftSwapOn A α β) :
    IsLeftSwapOn A (fun x ↦ if x ∈ M then g x else α x)
      (fun x ↦ if x ∈ M then g x else β x) := by
  induction h with
  | refl => exact isLeftSwapOn_refl _ _
  | @tail β' γ' _ hstep ih =>
    rcases hstep with ⟨i, j, hi, hj, hij, hlt, rfl⟩
    have hiM : i ∉ M := Finset.disjoint_left.mp hdisj hi
    have hjM : j ∉ M := Finset.disjoint_left.mp hdisj hj
    refine ih.trans ?_
    have hstep' := isLeftSwapOn_single (A := A) (α := fun x ↦ if x ∈ M then g x else β' x)
      hi hj hij (by simp only [hiM, hjM, ite_false]; exact hlt)
    have heq : ((fun x ↦ if x ∈ M then g x else β' x) ∘ Equiv.swap i j) =
        (fun x ↦ if x ∈ M then g x else (β' ∘ Equiv.swap i j) x) := by
      ext x; simp only [Function.comp_apply]
      by_cases hxi : x = i
      · subst hxi; simp [hiM, hjM]
      · by_cases hxj : x = j
        · subst hxj; simp [hiM, hjM]
        · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    rwa [heq] at hstep'

/-- Recursive top-down thread-step operator processing levels `L, L - 1, …, 1` via `greedyMatch`
and assigning leftover cells in `S` the new-thread length `k + 1`. -/
def threadStepAux (u : Fin n → ℕ) (S : Finset (Fin n)) (k : ℕ) : ℕ → Fin n → ℕ
  | 0 => fun x ↦ if x ∈ S then k + 1 else 0
  | L + 1 =>
    let V := Finset.univ.filter fun v : Fin n ↦ u v = L + 1
    let M := greedyMatch V S
    let rest := threadStepAux u (S \ M) k L
    fun x ↦ if x ∈ M then L + 1 else rest x

/-- Base equation for `threadStepAux` at level `0`. -/
@[simp]
theorem threadStepAux_zero (u : Fin n → ℕ) (S : Finset (Fin n)) (k : ℕ) (x : Fin n) :
    threadStepAux u S k 0 x = if x ∈ S then k + 1 else 0 := rfl

/-- Recursive step equation for `threadStepAux` at level `L + 1`. -/
theorem threadStepAux_succ (u : Fin n → ℕ) (S : Finset (Fin n)) (k L : ℕ) (x : Fin n) :
    threadStepAux u S k (L + 1) x =
      let M := greedyMatch (Finset.univ.filter fun v : Fin n ↦ u v = L + 1) S
      if x ∈ M then L + 1 else threadStepAux u (S \ M) k L x := rfl

/-- Top-down thread-step operator from column `k + 1` (with length vector `u`) to column `k` (with
occupied row set `S`). -/
def threadStep (u : Fin n → ℕ) (S : Finset (Fin n)) (k : ℕ) : Fin n → ℕ :=
  threadStepAux u S k (Finset.univ.sup u)

/-- Defining equation for `threadStep`. -/
theorem threadStep_def (u : Fin n → ℕ) (S : Finset (Fin n)) (k : ℕ) :
    threadStep u S k = threadStepAux u S k (Finset.univ.sup u) := rfl

/-- Evaluating `threadStepAux` at any upper bound `L ≥ sup u` gives `threadStep u S k`. -/
theorem threadStepAux_eq_of_sup_le (u : Fin n → ℕ) (S : Finset (Fin n)) (k : ℕ) {L : ℕ}
    (hL : Finset.univ.sup u ≤ L) :
    threadStepAux u S k L = threadStep u S k := by
  rw [threadStep_def]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc]
    have hV : (Finset.univ.filter fun v : Fin n ↦ u v = Finset.univ.sup u + t + 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun v _ h ↦ by
        have := Finset.le_sup (f := u) (Finset.mem_univ v); omega
    ext x
    simp only [threadStepAux, hV, greedyMatch_empty, Finset.sdiff_empty, Finset.notMem_empty,
      ite_false]
    exact congrFun ih x

/-- `threadStepAux u S k L` vanishes outside `S`. -/
theorem threadStepAux_eq_zero_of_notMem (u : Fin n → ℕ) (S : Finset (Fin n)) (k L : ℕ)
    {x : Fin n} (hx : x ∉ S) :
    threadStepAux u S k L x = 0 := by
  induction L generalizing S with
  | zero => simp [threadStepAux, hx]
  | succ L ih =>
    simp only [threadStepAux]
    have hxM : x ∉ greedyMatch (Finset.univ.filter fun v ↦ u v = L + 1) S :=
      fun h ↦ hx (greedyMatch_subset _ _ h)
    simp only [hxM, ite_false]
    exact ih _ fun h ↦ hx (Finset.mem_sdiff.mp h).1

/-- Bounds for `threadStepAux`: on `S` its values lie in `[k + 1, max (k + 1) L]`, and outside `S`
it vanishes. -/
theorem threadStepAux_bounds (u : Fin n → ℕ) (S : Finset (Fin n)) (k L : ℕ)
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v) (x : Fin n) :
    (x ∈ S → k + 1 ≤ threadStepAux u S k L x ∧
      threadStepAux u S k L x ≤ max (k + 1) L) ∧
    (x ∉ S → threadStepAux u S k L x = 0) := by
  induction L generalizing S with
  | zero =>
    exact ⟨fun hx ↦ by simp [threadStepAux, hx], fun hx ↦ by simp [threadStepAux, hx]⟩
  | succ L ih =>
    refine ⟨fun hx ↦ ?_, fun hx ↦ threadStepAux_eq_zero_of_notMem u S k (L + 1) hx⟩
    simp only [threadStepAux]
    by_cases hxM : x ∈ greedyMatch (Finset.univ.filter fun v ↦ u v = L + 1) S
    · simp only [hxM, ite_true]
      have hVne : (Finset.univ.filter fun v : Fin n ↦ u v = L + 1).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, greedyMatch_empty] at hxM; exact Finset.notMem_empty _ hxM
      rcases hVne with ⟨v, hv⟩
      have h1 := (Finset.mem_filter.mp hv).2
      have := hu v (by omega); omega
    · simp only [hxM, ite_false]
      have := (ih (S \ greedyMatch (Finset.univ.filter fun v ↦ u v = L + 1) S)).1
        (Finset.mem_sdiff.mpr ⟨hx, hxM⟩); omega

/-- Congruence of `threadStepAux` when `u₁` and `u₂` agree on all positive levels `≤ L`. -/
theorem threadStepAux_congr_le {u₁ u₂ : Fin n → ℕ} {S : Finset (Fin n)} {k L : ℕ}
    (h : ∀ v : Fin n, ∀ l ≤ L, l ≠ 0 → (u₁ v = l ↔ u₂ v = l)) :
    threadStepAux u₁ S k L = threadStepAux u₂ S k L := by
  induction L generalizing S with
  | zero => rfl
  | succ L ih =>
    have hV : (Finset.univ.filter fun v : Fin n ↦ u₁ v = L + 1) =
        Finset.univ.filter fun v : Fin n ↦ u₂ v = L + 1 :=
      Finset.filter_congr fun v _ ↦ h v (L + 1) le_rfl (Nat.succ_ne_zero L)
    ext x; simp only [threadStepAux, hV]
    rw [ih (fun v l hl h0 ↦ h v l (Nat.le_succ_of_le hl) h0)]

/-- Threshold splitting of `threadStepAux`: cells matched at levels `(a, L]` match identically when
restricted to `Mhi`, while all remaining cells match identically on `S \ Mhi` at levels
`≤ min a L`. -/
theorem threadStepAux_split_threshold (u : Fin n → ℕ) (S : Finset (Fin n)) (k a L : ℕ) :
    let Mhi := greedyMatch (Finset.univ.filter fun v : Fin n ↦ a < u v ∧ u v ≤ L) S
    (∀ x ∈ Mhi, threadStepAux u S k L x =
      threadStepAux (fun v ↦ if a < u v then u v else 0) Mhi (a - 1) L x) ∧
    (∀ x ∉ Mhi, threadStepAux u S k L x = threadStepAux u (S \ Mhi) k (min a L) x) := by
  induction L generalizing S with
  | zero =>
    have hV : (Finset.univ.filter fun v : Fin n ↦ a < u v ∧ u v ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ by omega
    dsimp only; rw [hV, greedyMatch_empty, Finset.sdiff_empty]; simp
  | succ L ih =>
    by_cases haL : a < L + 1
    · set V := Finset.univ.filter fun v : Fin n ↦ u v = L + 1
      set M := greedyMatch V S
      set Vrem := Finset.univ.filter fun v : Fin n ↦ a < u v ∧ u v ≤ L
      set Mrem := greedyMatch Vrem (S \ M)
      have hdisj : Disjoint V Vrem := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion :
          (Finset.univ.filter fun v : Fin n ↦ a < u v ∧ u v ≤ L + 1) = V ∪ Vrem := by
        ext v; simp only [V, Vrem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      have hMhi : greedyMatch (Finset.univ.filter fun v : Fin n ↦ a < u v ∧ u v ≤ L + 1) S =
          M ∪ Mrem := by rw [hunion, greedyMatch_union hdisj]
      have hV_hi : (Finset.univ.filter fun v : Fin n ↦
          (if a < u v then u v else 0) = L + 1) = V := by
        ext v; simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : a < u v
        · simp [h]
        · simp only [h, ite_false]; constructor <;> intro h1 <;> omega
      have hM_in_Mhi : greedyMatch V (M ∪ Mrem) = M :=
        greedyMatch_subset_eq Finset.subset_union_left
          (Finset.union_subset (greedyMatch_subset _ _)
            ((greedyMatch_subset _ _).trans Finset.sdiff_subset))
      have hdisj_M : Disjoint M Mrem :=
        Finset.disjoint_of_subset_right (greedyMatch_subset _ _) disjoint_sdiff_self_right
      have hih := ih (S \ M)
      have hmin : min a (L + 1) = min a L := by omega
      dsimp only; rw [hMhi]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · change (if x ∈ M then L + 1 else threadStepAux u (S \ M) k L x) =
          (if x ∈ greedyMatch (Finset.univ.filter fun v ↦ (if a < u v then u v else 0) = L + 1)
              (M ∪ Mrem) then L + 1
            else threadStepAux (fun v ↦ if a < u v then u v else 0)
              ((M ∪ Mrem) \ greedyMatch (Finset.univ.filter fun v ↦
                (if a < u v then u v else 0) = L + 1) (M ∪ Mrem)) (a - 1) L x)
        rw [hV_hi, hM_in_Mhi, Finset.union_sdiff_cancel_left hdisj_M]
        by_cases hxM : x ∈ M
        · simp [hxM]
        · simp only [hxM, ite_false]
          exact hih.1 x ((Finset.mem_union.mp hx).resolve_left hxM)
      · have hxM : x ∉ M := fun h ↦ hx (Finset.mem_union_left _ h)
        have hxMrem : x ∉ Mrem := fun h ↦ hx (Finset.mem_union_right _ h)
        have hsdiff : S \ (M ∪ Mrem) = (S \ M) \ Mrem := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
        rw [hsdiff, hmin]
        change (if x ∈ M then L + 1 else threadStepAux u (S \ M) k L x) = _
        simp only [hxM, ite_false]; exact hih.2 x hxMrem
    · have hV : (Finset.univ.filter fun v : Fin n ↦ a < u v ∧ u v ≤ L + 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ by omega
      have hmin : min a (L + 1) = L + 1 := by omega
      dsimp only; rw [hV, greedyMatch_empty, Finset.sdiff_empty, hmin]; simp

/-- Support characterization of `threadStep`: when all positive entries of `u` exceed `k + 1`,
`threadStep u S k x > 0` iff `x ∈ S`. -/
theorem threadStep_pos_iff {u : Fin n → ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v) {x : Fin n} :
    0 < threadStep u S k x ↔ x ∈ S := by
  rw [threadStep_def]
  have hb := threadStepAux_bounds u S k (Finset.univ.sup u) hu x
  constructor
  · intro hpos; by_contra hx; have := hb.2 hx; omega
  · intro hx; have := (hb.1 hx).1; omega

/-- Upper-level characterization of `threadStepAux`: for `k + 1 ≤ l`, `l < threadStepAux u S k L x`
iff `x` is matched at some level in `(l, L]`. -/
theorem threadStepAux_gt_iff {u : Fin n → ℕ} {S : Finset (Fin n)} {k l L : ℕ}
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v) (hl : k + 1 ≤ l) {x : Fin n} :
    l < threadStepAux u S k L x ↔
      x ∈ greedyMatch (Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ L) S := by
  induction L generalizing S with
  | zero =>
    have hV : (Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, h2⟩ ↦ by omega
    rw [hV, greedyMatch_empty]
    simp only [threadStepAux, Finset.notMem_empty, iff_false]
    split_ifs <;> omega
  | succ L ih =>
    by_cases hlL : l < L + 1
    · set V := Finset.univ.filter fun v : Fin n ↦ u v = L + 1
      set M := greedyMatch V S
      set Vrem := Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ L
      have hdisj : Disjoint V Vrem := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion :
          (Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ L + 1) = V ∪ Vrem := by
        ext v; simp only [V, Vrem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [hunion, greedyMatch_union hdisj, Finset.mem_union]
      change (l < if x ∈ M then L + 1 else threadStepAux u (S \ M) k L x) ↔
        x ∈ M ∨ x ∈ greedyMatch Vrem (S \ M)
      by_cases hxM : x ∈ M
      · simp [hxM, hlL]
      · simp only [hxM, ite_false, false_or]; exact ih
    · have hV : (Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ L + 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ by omega
      rw [hV, greedyMatch_empty]
      simp only [Finset.notMem_empty, iff_false, not_lt]
      have hb := threadStepAux_bounds u S k (L + 1) hu x
      by_cases hxS : x ∈ S
      · have := (hb.1 hxS).2; omega
      · rw [hb.2 hxS]; exact Nat.zero_le l

/-- Upper-level characterization of `threadStep`: for `k + 1 ≤ l`, `l < threadStep u S k x` iff `x`
is greedily matched into `S` by `{v | l < u v}`. -/
theorem threadStep_gt_iff {u : Fin n → ℕ} {S : Finset (Fin n)} {k l : ℕ}
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v) (hl : k + 1 ≤ l) {x : Fin n} :
    l < threadStep u S k x ↔ x ∈ greedyMatch (Finset.univ.filter fun v : Fin n ↦ l < u v) S := by
  rw [threadStep_def, threadStepAux_gt_iff hu hl]
  have hEq : (Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ Finset.univ.sup u) =
      Finset.univ.filter fun v : Fin n ↦ l < u v :=
    Finset.filter_congr fun v _ ↦ and_iff_left (Finset.le_sup (f := u) (Finset.mem_univ v))
  rw [hEq]

/-- Exact fiber characterization of `threadStep` at every level `l > k + 1`. -/
theorem threadStep_fiber {u : Fin n → ℕ} {S : Finset (Fin n)} {k l : ℕ}
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v) (hl : k + 1 < l) :
    (Finset.univ.filter fun x : Fin n ↦ threadStep u S k x = l) =
      greedyMatch (Finset.univ.filter fun v : Fin n ↦ u v = l)
        (S \ greedyMatch (Finset.univ.filter fun v : Fin n ↦ l < u v) S) := by
  set L := max (Finset.univ.sup u) l
  have hL_sup : Finset.univ.sup u ≤ L := le_max_left _ _
  have hL_l : l ≤ L := le_max_right _ _
  have hVhi_eq : (Finset.univ.filter fun v : Fin n ↦ l < u v ∧ u v ≤ L) =
      Finset.univ.filter fun v : Fin n ↦ l < u v :=
    Finset.filter_congr fun v _ ↦
      and_iff_left ((Finset.le_sup (f := u) (Finset.mem_univ v)).trans hL_sup)
  set Mhi := greedyMatch (Finset.univ.filter fun v : Fin n ↦ l < u v) S
  have hsp := threadStepAux_split_threshold u S k l L
  dsimp only at hsp
  rw [hVhi_eq, min_eq_left hL_l] at hsp
  obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  set M_l := greedyMatch (Finset.univ.filter fun v : Fin n ↦ u v = l) (S \ Mhi)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hxhi : x ∈ Mhi
  · have hgt : l < threadStep u S k x := (threadStep_gt_iff hu (le_of_lt hl)).mpr hxhi
    have hnot : x ∉ M_l := fun h ↦ (Finset.mem_sdiff.mp (greedyMatch_subset _ _ h)).2 hxhi
    simp only [hnot, iff_false]; omega
  · have hstep_eq : threadStep u S k x =
        if x ∈ M_l then l else threadStepAux u ((S \ Mhi) \ M_l) k l' x := by
      rw [← threadStepAux_eq_of_sup_le u S k hL_sup, hsp.2 x hxhi]
      change threadStepAux u (S \ Mhi) k l x = _
      conv_lhs => rw [hl']
      simp only [threadStepAux]
      have hVl : (Finset.univ.filter fun v : Fin n ↦ u v = l' + 1) =
          Finset.univ.filter fun v : Fin n ↦ u v = l := by rw [hl']
      rw [hVl]
      change (if x ∈ M_l then l' + 1 else threadStepAux u ((S \ Mhi) \ M_l) k l' x) =
        if x ∈ M_l then l else threadStepAux u ((S \ Mhi) \ M_l) k l' x
      rw [hl']
    rw [hstep_eq]
    by_cases hxM : x ∈ M_l
    · simp [hxM]
    · simp only [hxM, ite_false, iff_false]
      have hb := threadStepAux_bounds u ((S \ Mhi) \ M_l) k l' hu x
      by_cases hxm : x ∈ (S \ Mhi) \ M_l
      · have := (hb.1 hxm).2; omega
      · rw [hb.2 hxm]; omega

/-- Generalized Kohnert-drop monotonicity of `threadStepAux` (Lemma A). -/
private lemma isLeftSwapOn_threadStepAux_dropSet (u : Fin n → ℕ) (k L : ℕ) :
    ∀ (S : Finset (Fin n)) (r' r : Fin n),
      GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L) S →
      r' < r → r ∈ S → r' ∉ S → u r = 0 →
      (∀ s : Fin n, r' < s → s < r → 0 < u s → u s ≤ L → s ∈ S) →
      GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L)
        (insert r' (S.erase r)) ∧
      IsLeftSwapOn (insert r' S)
        (threadStepAux u S k L) (threadStepAux u (insert r' (S.erase r)) k L) := by
  induction L with
  | zero =>
    intro S r' r _ hrr hrS hr'S _ _
    have hV0 : (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ by omega
    refine ⟨hV0 ▸ galeSetLe_empty _, ?_⟩
    have hstep := isLeftSwapOn_single (A := insert r' S) (α := threadStepAux u S k 0)
      (Finset.mem_insert_self r' S) (Finset.mem_insert_of_mem hrS) hrr
      (by simp [threadStepAux, hr'S, hrS])
    have heq : threadStepAux u S k 0 ∘ Equiv.swap r' r =
        threadStepAux u (insert r' (S.erase r)) k 0 := by
      ext x; simp only [Function.comp_apply, threadStepAux]
      by_cases hxr' : x = r'
      · subst hxr'; simp [hrS]
      · by_cases hxr : x = r
        · subst hxr; simp [hrr.ne', hr'S]
        · simp [Equiv.swap_apply_of_ne_of_ne hxr' hxr, hxr', hxr]
    rwa [heq] at hstep
  | succ L ih =>
    intro S r' r hgale hrr hrS hr'S hur hmid
    set V := Finset.univ.filter fun v : Fin n ↦ u v = L + 1
    set Vrem := Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L
    have hdisj : Disjoint V Vrem := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion :
        (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L + 1) = V ∪ Vrem := by
      ext v; simp only [V, Vrem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hunion] at hgale ⊢
    have hgV := galeSetLe_of_subset_left Finset.subset_union_left hgale
    have hgrem := galeSetLe_sdiff_greedyMatch hdisj hgale
    have hrV : r ∉ V := by simp [V, hur]
    have hmidV : ∀ s : Fin n, r' < s → s < r → s ∈ V → s ∈ S := fun s h1 h2 hsV ↦
      hmid s h1 h2 (by have := (Finset.mem_filter.mp hsV).2; omega)
        (by have := (Finset.mem_filter.mp hsV).2; omega)
    set S' := insert r' (S.erase r)
    set M := greedyMatch V S
    set M' := greedyMatch V S'
    set S₁ := S \ M
    set S₁' := S' \ M'
    have hpert : GaleSetLe V S' ∧
        ((M' = M ∧ r ∉ M ∧ ∀ s : Fin n, r' < s → s < r → s ∈ M → s ∈ V) ∨
         (r ∈ M ∧ M' = insert r' (M.erase r)) ∨
         (r ∉ M ∧ ∃ q : Fin n, r' < q ∧ q < r ∧ q ∈ M ∧ M' = insert r' (M.erase q) ∧
            ∀ s : Fin n, q < s → s < r → s ∈ M → s ∈ V)) :=
      greedyMatch_dropSet hgV hrr hrS hr'S hrV hmidV
    have hGale_of : GaleSetLe Vrem S₁' → GaleSetLe (V ∪ Vrem) S' := fun hrem' ↦ by
      rw [← greedyMatchDebt_eq_zero_iff_galeSetLe, greedyMatchDebt_union hdisj n]
      have h1 := (greedyMatchDebt_eq_zero_iff_galeSetLe V S').mpr hpert.1
      have h2 : greedyMatchDebt Vrem (S' \ greedyMatch V S') n = 0 :=
        (greedyMatchDebt_eq_zero_iff_galeSetLe Vrem S₁').mpr hrem'
      omega
    rcases hpert.2 with ⟨hM'_eq, hrNotM, hMidM⟩ | ⟨hrM, hM'_eq⟩ |
        ⟨hrNotM, q, hr'q, hqr, hqM, hM'_eq, hMidM⟩
    · have hrS₁ : r ∈ S₁ := Finset.mem_sdiff.mpr ⟨hrS, hrNotM⟩
      have hr'NotS₁ : r' ∉ S₁ := fun h ↦ hr'S (Finset.mem_sdiff.mp h).1
      have hS₁'_eq : S₁' = insert r' (S₁.erase r) := by
        ext x
        simp only [S₁', S₁, S', hM'_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        have hr'NotM : r' ∉ M := fun h ↦ hr'S (greedyMatch_subset _ _ h)
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun ⟨h3, h4⟩ ↦ Or.inr ⟨h3, h4, h2⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hr'NotM⟩)
            fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, h3⟩⟩
      have hmid₁ : ∀ s : Fin n, r' < s → s < r → 0 < u s → u s ≤ L → s ∈ S₁ :=
        fun s h1 h2 h3 h4 ↦
          Finset.mem_sdiff.mpr ⟨hmid s h1 h2 h3 (Nat.le_succ_of_le h4), fun hsM ↦ by
            have := (Finset.mem_filter.mp (hMidM s h1 h2 hsM)).2; omega⟩
      rcases ih S₁ r' r hgrem hrr hrS₁ hr'NotS₁ hur hmid₁ with ⟨hgrem', hswap_ih⟩
      rw [← hS₁'_eq] at hgrem' hswap_ih
      refine ⟨hGale_of hgrem', ?_⟩
      have hdisj_M : Disjoint (insert r' S₁) M := Finset.disjoint_insert_left.mpr
        ⟨fun h ↦ hr'S (greedyMatch_subset _ _ h), disjoint_sdiff_self_left⟩
      have hmain := (hswap_ih.overwrite_disjoint hdisj_M (fun _ ↦ L + 1)).mono
        (Finset.insert_subset_insert r' Finset.sdiff_subset)
      have hRhs : threadStepAux u S' k (L + 1) =
          fun x ↦ if x ∈ M then L + 1 else threadStepAux u S₁' k L x := by
        ext x; change (if x ∈ M' then L + 1 else threadStepAux u S₁' k L x) = _; simp [hM'_eq]
      rwa [hRhs]
    · have hS₁'_eq : S₁' = S₁ := by
        ext x
        simp only [S₁', S₁, S', hM'_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd (Or.inl h) h2)
          fun ⟨hxr, hxS⟩ ↦ ⟨hxS, fun hxM ↦ h2 (Or.inr ⟨hxr, hxM⟩)⟩,
          fun ⟨hxS, hxNotM⟩ ↦ ⟨Or.inr ⟨fun h ↦ hxNotM (h ▸ hrM), hxS⟩,
            fun h ↦ h.elim (fun h1 ↦ hr'S (h1 ▸ hxS)) fun ⟨_, hxM⟩ ↦ hxNotM hxM⟩⟩
      refine ⟨hGale_of (hS₁'_eq ▸ hgrem), ?_⟩
      have hval_r' : threadStepAux u S k (L + 1) r' = 0 :=
        threadStepAux_eq_zero_of_notMem u S k (L + 1) hr'S
      have hval_r : threadStepAux u S k (L + 1) r = L + 1 := by
        change (if r ∈ M then L + 1 else _) = L + 1; simp [hrM]
      have hstep := isLeftSwapOn_single (A := insert r' S) (α := threadStepAux u S k (L + 1))
        (Finset.mem_insert_self r' S) (Finset.mem_insert_of_mem hrS) hrr
        (by rw [hval_r', hval_r]; exact Nat.succ_pos L)
      have heq : threadStepAux u S k (L + 1) ∘ Equiv.swap r' r =
          threadStepAux u S' k (L + 1) := by
        ext x; simp only [Function.comp_apply]
        by_cases hxr' : x = r'
        · subst hxr'; rw [Equiv.swap_apply_left, hval_r]
          change L + 1 = if x ∈ M' then L + 1 else _; simp [hM'_eq]
        · by_cases hxr : x = r
          · subst hxr; rw [Equiv.swap_apply_right, hval_r']
            exact (threadStepAux_eq_zero_of_notMem u S' k (L + 1) (by simp [S', hrr.ne'])).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hxr' hxr]
            change (if x ∈ M then L + 1 else threadStepAux u S₁ k L x) =
              if x ∈ M' then L + 1 else threadStepAux u S₁' k L x
            simp [hM'_eq, hS₁'_eq, hxr', hxr]
      rwa [heq] at hstep
    · have hqS : q ∈ S := greedyMatch_subset V S hqM
      have hrS₁ : r ∈ S₁ := Finset.mem_sdiff.mpr ⟨hrS, hrNotM⟩
      have hqNotS₁ : q ∉ S₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hqM
      have hS₁'_eq : S₁' = insert q (S₁.erase r) := by
        ext x
        simp only [S₁', S₁, S', hM'_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxr, hxS⟩, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · by_cases hxq : x = q
            · exact Or.inl hxq
            · exact Or.inr ⟨hxr, hxS, fun hxM ↦ hnot (Or.inr ⟨hxq, hxM⟩)⟩
        · rintro (rfl | ⟨hxr, hxS, hxNotM⟩)
          · exact ⟨Or.inr ⟨hqr.ne, hqS⟩, by simp [hr'q.ne']⟩
          · exact ⟨Or.inr ⟨hxr, hxS⟩, fun h ↦ h.elim (fun h1 ↦ hr'S (h1 ▸ hxS))
              fun ⟨_, hxM⟩ ↦ hxNotM hxM⟩
      have hmid₁ : ∀ s : Fin n, q < s → s < r → 0 < u s → u s ≤ L → s ∈ S₁ :=
        fun s h1 h2 h3 h4 ↦ Finset.mem_sdiff.mpr
          ⟨hmid s (hr'q.trans h1) h2 h3 (Nat.le_succ_of_le h4), fun hsM ↦ by
            have := (Finset.mem_filter.mp (hMidM s h1 h2 hsM)).2; omega⟩
      rcases ih S₁ q r hgrem hqr hrS₁ hqNotS₁ hur hmid₁ with ⟨hgrem', hswap_ih⟩
      rw [← hS₁'_eq] at hgrem' hswap_ih
      refine ⟨hGale_of hgrem', ?_⟩
      have hval_r' : threadStepAux u S k (L + 1) r' = 0 :=
        threadStepAux_eq_zero_of_notMem u S k (L + 1) hr'S
      have hval_q : threadStepAux u S k (L + 1) q = L + 1 := by
        change (if q ∈ M then L + 1 else _) = L + 1; simp [hqM]
      have hstep1 := isLeftSwapOn_single (A := insert r' S) (α := threadStepAux u S k (L + 1))
        (Finset.mem_insert_self r' S) (Finset.mem_insert_of_mem hqS) hr'q
        (by rw [hval_r', hval_q]; exact Nat.succ_pos L)
      have hdisj_M' : Disjoint (insert q S₁) M' := by
        rw [hM'_eq, Finset.disjoint_insert_left]
        refine ⟨by simp [hr'q.ne'], Finset.disjoint_left.mpr fun x hxS₁ hxM' ↦ ?_⟩
        rcases Finset.mem_insert.mp hxM' with rfl | hxMe
        · exact hr'S (Finset.mem_sdiff.mp hxS₁).1
        · exact (Finset.mem_sdiff.mp hxS₁).2 (Finset.mem_of_mem_erase hxMe)
      have hsub : insert q S₁ ⊆ insert r' S :=
        Finset.insert_subset (Finset.mem_insert_of_mem hqS)
          (Finset.sdiff_subset.trans (Finset.subset_insert r' S))
      have hstep2 := (hswap_ih.overwrite_disjoint hdisj_M' (fun _ ↦ L + 1)).mono hsub
      have hMid : threadStepAux u S k (L + 1) ∘ Equiv.swap r' q =
          fun x ↦ if x ∈ M' then L + 1 else threadStepAux u S₁ k L x := by
        ext x; simp only [Function.comp_apply]
        by_cases hxr' : x = r'
        · subst hxr'; rw [Equiv.swap_apply_left, hval_q]; simp [hM'_eq]
        · by_cases hxq : x = q
          · subst hxq; rw [Equiv.swap_apply_right, hval_r']
            simp only [hM'_eq, Finset.mem_insert, hr'q.ne', false_or, Finset.notMem_erase,
              ite_false]
            exact (threadStepAux_eq_zero_of_notMem u S₁ k L hqNotS₁).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hxr' hxq]
            change (if x ∈ M then L + 1 else threadStepAux u S₁ k L x) = _
            simp [hM'_eq, hxr', hxq]
      exact (hMid ▸ hstep1).trans hstep2

/-- Kohnert-drop monotonicity of `threadStep` (Lemma A): dropping `r ∈ S` to `r' ∉ S` (`r' < r`)
when `u r = 0` and every `s ∈ (r', r)` with `0 < u s` lies in `S` preserves `GaleSetLe` and
produces a left-swap on `threadStep u S k`. -/
theorem isLeftSwap_threadStep_dropSet {u : Fin n → ℕ} {S : Finset (Fin n)} {k : ℕ}
    {r' r : Fin n}
    (hgale : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v) S)
    (hrr : r' < r) (hrS : r ∈ S) (hr'S : r' ∉ S) (hur : u r = 0)
    (hmid : ∀ s : Fin n, r' < s → s < r → 0 < u s → s ∈ S) :
    GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v) (insert r' (S.erase r)) ∧
    IsLeftSwap (threadStep u S k) (threadStep u (insert r' (S.erase r)) k) := by
  let L := Finset.univ.sup u
  have hV_eq : (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L) =
      Finset.univ.filter fun v : Fin n ↦ 0 < u v :=
    Finset.filter_congr fun v _ ↦ and_iff_left (Finset.le_sup (f := u) (Finset.mem_univ v))
  have h := isLeftSwapOn_threadStepAux_dropSet u k L S r' r (hV_eq.symm ▸ hgale) hrr hrS hr'S hur
    (fun s h1 h2 h3 _ ↦ hmid s h1 h2 h3)
  rw [hV_eq] at h
  exact ⟨h.1, h.2.isLeftSwap⟩

end ThreadStep

end KeyPolynomial
