module

public import PaperLib.GroupTheory.AffineWeyl.Action

import CslibFrontier.Tactic.FinIndex

/-!
# Type-$\mathbf{C}_n^{(1),t}$ Set Chains, Signed-Permutation Actions, and Orbit Closure

Boundary and interior set chains for the affine Weyl group action of type $\mathbf{C}_n^{(1),t}$ on
$\mathbb{R}^{n+1}$, `Fin.rev` symmetry, inverse-Cartan and explicit evaluations, signed-permutation
and interior block orbit closure, and linear-separation commutation on consecutive blocks.

## Main declarations

- `AffineWeyl.μStarCt`, `AffineWeyl.affineCartanCt_rev`, `AffineWeyl.μStarCt_comp_rev`,
  `AffineWeyl.reflCt_comp_rev`, `AffineWeyl.applyWordCt_comp_rev`,
  `AffineWeyl.comp_rev_mem_orbitCt_iff`: shifted parameters $\mu_s^*$ and `Fin.rev` equivariance.
- `AffineWeyl.betaLeft`, `AffineWeyl.signedPermUpdateCtLeft`,
  `AffineWeyl.signedPermUpdateCtLeft_mem_orbitCt`, `AffineWeyl.betaRight`,
  `AffineWeyl.signedPermUpdateCtRight`, `AffineWeyl.signedPermUpdateCtRight_mem_orbitCt`:
  boundary signed-permutation orbit closure.
- `AffineWeyl.sweepCtLeft`, `AffineWeyl.jChainCtLeft`, `AffineWeyl.sweepCtRight`,
  `AffineWeyl.jChainCtRight`, `AffineWeyl.applyWordCt_jChainCtLeft`,
  `AffineWeyl.applyWordCt_jChainCtLeft_explicit`, `AffineWeyl.applyWordCt_jChainCtRight`,
  `AffineWeyl.applyWordCt_jChainCtRight_explicit`: boundary $J$-chains and exact evaluations.
- `AffineWeyl.permBlockUpdateCtInterior`, `AffineWeyl.permBlockUpdateCtInterior_mem_orbitCt`,
  `AffineWeyl.jChainCtInterior`, `AffineWeyl.applyWordCt_jChainCtInterior`: interior block
  orbit closure and $J$-chains.
- `AffineWeyl.applyWordCt_comm_of_areLinearlySeparatedBlocks`,
  `AffineWeyl.applyWordCt_append_apply_left_of_sep`,
  `AffineWeyl.applyWordCt_append_apply_right_of_sep`: commutation on separated blocks.
-/

@[expose] public section

namespace AffineWeyl

/-! ### Section 1: Shifted Parameters `μStarCt` and `Fin.rev` Symmetry -/

/-- Shifted parameter $\mu_s^* = \mu_s - \frac{1}{2} \sum_t k_{st}^{\mathbf{c}^t} \sigma_t$ for
affine type $\mathbf{C}_n^{(1),t}$. -/
noncomputable def μStarCt (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) : ℝ :=
  μ s - (1 / 2 : ℝ) * ∑ t : Fin (n + 1), (affineCartanCt n s t : ℝ) * σ t

theorem μStarCt_def (n : ℕ) (μ σ : Fin (n + 1) → ℝ) : μStarCt n μ σ =
    fun s ↦ μ s - (1 / 2 : ℝ) * ∑ t : Fin (n + 1), (affineCartanCt n s t : ℝ) * σ t := rfl

@[simp, grind =] theorem μStarCt_apply (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    μStarCt n μ σ s = μ s - (1 / 2 : ℝ) * ∑ t : Fin (n + 1), (affineCartanCt n s t : ℝ) * σ t := rfl

private lemma μStarCt_apply_zero {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    μStarCt n μ σ ⟨0, Nat.succ_pos n⟩ =
      μ ⟨0, Nat.succ_pos n⟩ - σ ⟨0, Nat.succ_pos n⟩ + σ ⟨1, by omega⟩ := by
  rw [μStarCt_apply, affineCartanCt_mulVec_apply hn]; simp; ring

private lemma μStarCt_apply_mid {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) {s : Fin (n + 1)}
    (h0 : 0 < s.val) (hn_lt : s.val < n) : μStarCt n μ σ s =
      μ s - σ s + (1 / 2 : ℝ) * (σ ⟨s.val - 1, by omega⟩ + σ ⟨s.val + 1, by omega⟩) := by
  rw [μStarCt_apply, affineCartanCt_mulVec_apply hn,
    dite_eq_right (by omega : s.val ≠ 0), dite_eq_left ⟨h0, hn_lt⟩]; ring

/-- Invariance of `affineCartanCt n` under index reversal `Fin.rev`. -/
theorem affineCartanCt_rev (n : ℕ) (i j : Fin (n + 1)) :
    affineCartanCt n (Fin.rev i) (Fin.rev j) = affineCartanCt n i j := by
  fin_index [affineCartanCt_apply]

/-- Equivariance of `μStarCt` under index reversal `Fin.rev`. -/
theorem μStarCt_comp_rev (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    μStarCt n (μ ∘ Fin.rev) (σ ∘ Fin.rev) s = μStarCt n μ σ (Fin.rev s) := by
  simp only [μStarCt_apply, Function.comp_apply]; congr 2; rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun t _ ↦ by
    have h := affineCartanCt_rev n s (Fin.rev t); simp_all [Fin.revPerm_apply, Fin.rev_rev]

/-- Equivariance of `reflCt` under index reversal `Fin.rev`. -/
theorem reflCt_comp_rev (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflCt n (μ ∘ Fin.rev) i (σ ∘ Fin.rev) = reflCt n μ (Fin.rev i) σ ∘ Fin.rev := by
  ext k; simp only [Function.comp_apply, reflCt_apply, Fin.rev_inj]; split_ifs with hki
  · subst hki
    rw [← Equiv.sum_comp Fin.revPerm (fun t ↦ (affineCartanCt n (Fin.rev k) t : ℝ) * σ t)]
    exact congrArg (fun S ↦ 2 * μ (Fin.rev k) - S + σ (Fin.rev k))
      (Finset.sum_congr rfl fun t _ ↦ by simp only [Fin.revPerm_apply, affineCartanCt_rev])
  · rfl

/-- Equivariance of `applyWordCt` under index reversal `Fin.rev`. -/
theorem applyWordCt_comp_rev (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) :
    applyWordCt n (μ ∘ Fin.rev) w (σ ∘ Fin.rev) = applyWordCt n μ (w.map Fin.rev) σ ∘ Fin.rev := by
  induction w <;> simp_all [applyWordCt_cons, reflCt_comp_rev]

/-- Orbit membership in `orbitCt` is invariant under precomposition with `Fin.rev`. -/
theorem comp_rev_mem_orbitCt_iff (n : ℕ) (μ σ : Fin (n + 1) → ℝ) :
    σ ∘ Fin.rev ∈ orbitCt n (μ ∘ Fin.rev) ↔ σ ∈ orbitCt n μ := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.map Fin.rev, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w.map Fin.rev, ?_⟩⟩
  · have h := applyWordCt_comp_rev n μ 0 w
    rw [show (0 : Fin (n + 1) → ℝ) ∘ Fin.rev = 0 from rfl, hw] at h
    ext k; simpa using (congrFun h (Fin.rev k)).symm
  · have h := applyWordCt_comp_rev n μ 0 (w.map Fin.rev)
    rwa [show (0 : Fin (n + 1) → ℝ) ∘ Fin.rev = 0 from rfl, List.map_map,
      show w.map (Fin.rev ∘ Fin.rev) = w by simp [Function.comp_def], hw] at h

/-! ### Section 2: Prefix-Sum and `invCartanA` Algebraic Helpers -/

private def prefixSum {m : ℕ} (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < k), b r

private lemma prefixSum_succ {m : ℕ} (b : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    prefixSum b (k + 1) = prefixSum b k + b ⟨k, hk⟩ := by
  unfold prefixSum
  rw [show (Finset.univ.filter fun r : Fin m ↦ r.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun r : Fin m ↦ r.val < k) by
    ext r; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]

private lemma sum_filter_rev {N : ℕ} {P Q : Fin N → Prop} [DecidablePred P] [DecidablePred Q]
    (f : Fin N → ℝ) (hPQ : ∀ i : Fin N, P i ↔ Q (Fin.rev i)) :
    ∑ i ∈ Finset.univ.filter P, f (Fin.rev i) = ∑ i ∈ Finset.univ.filter Q, f i :=
  Finset.sum_bij (fun i _ ↦ Fin.rev i)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hPQ i).mp (Finset.mem_filter.mp hi).right⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun i hi ↦ ⟨Fin.rev i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hPQ _).mpr (by simpa using (Finset.mem_filter.mp hi).right)⟩, Fin.rev_rev i⟩)
    fun _ _ ↦ rfl

private lemma prefixSum_sub_rev_add {m : ℕ} {b : Fin m → ℝ}
    (hb : ∀ r : Fin m, b (Fin.rev r) = b r) {k : ℕ} (hk : k ≤ m) :
    prefixSum b (m - k) + prefixSum b k = ∑ r : Fin m, b r := by
  unfold prefixSum
  have hrev : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < m - k), b r =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ k ≤ r.val), b r :=
    (Finset.sum_congr rfl fun r _ ↦ (hb r).symm).trans <|
      sum_filter_rev b (fun r ↦ by simp only [Fin.val_rev]; have := r.isLt; constructor <;> omega)
  rw [hrev, ← Finset.sum_union (by rw [Finset.disjoint_filter]; intro r _ h1 h2; omega)]
  exact Finset.sum_congr (by ext r; simp; omega) fun _ _ ↦ rfl

private lemma delta_step {N : ℕ} (F : Fin N → ℝ) (m : ℕ) (hm : m < N) :
    (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q.val ≤ m), F q) =
      (if m = 0 then 0 else ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q.val ≤ m - 1), F q) +
        F ⟨m, hm⟩ := by
  by_cases hm0 : m = 0
  · subst hm0; rw [ite_eq_left rfl, zero_add,
      show (Finset.univ.filter fun q : Fin N ↦ q.val ≤ 0) = {⟨0, hm⟩} by ext q; simp [Fin.ext_iff],
      Finset.sum_singleton]
  · rw [ite_eq_right hm0,
      show (Finset.univ.filter fun q : Fin N ↦ q.val ≤ m) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun q : Fin N ↦ q.val ≤ m - 1) by
        ext q; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp; omega), add_comm]

private lemma sum_filter_le_comp_perm {N : ℕ} (F : Fin N → ℝ) (p : Equiv.Perm (Fin N))
    (hp : p * p = 1) {m idx : ℕ} (hidx : idx + 1 < N)
    (hp_lt : ∀ j : Fin N, j.val < idx → p j = j) (hp_eq : p ⟨idx, by omega⟩ = ⟨idx + 1, hidx⟩)
    (hp_ne : m ≠ idx → ∀ j : Fin N, j.val ≤ m → (p j).val ≤ m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ m), F (p j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ m), F j) +
        if m = idx then F ⟨idx + 1, hidx⟩ - F ⟨idx, by omega⟩ else 0 := by
  by_cases hmeq : m = idx
  · subst hmeq; rw [ite_eq_left rfl]
    let j₀ : Fin N := ⟨m, by omega⟩
    have hj0 : j₀ ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < m) := by simp [j₀]
    rw [show (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m) =
        insert j₀ (Finset.univ.filter fun j : Fin N ↦ j.val < m) by
      ext j; simp [j₀, Fin.ext_iff]; omega, Finset.sum_insert hj0, Finset.sum_insert hj0, hp_eq,
      Finset.sum_congr rfl fun j hj ↦ by rw [hp_lt j (Finset.mem_filter.mp hj).2]]; ring
  · rw [ite_eq_right hmeq, add_zero]
    exact Finset.sum_bij (fun j _ ↦ p j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp_ne hmeq j (Finset.mem_filter.mp hj).2⟩) (fun _ _ _ _ h ↦ p.injective h)
      (fun j hj ↦ ⟨p j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp_ne hmeq j (Finset.mem_filter.mp hj).2⟩, congrArg (fun g : Equiv.Perm (Fin N) ↦ g j) hp⟩)
      fun _ _ ↦ rfl

private lemma sum_invCartanA_mul_add_rev {m : ℕ} (b : Fin m → ℝ) (a : Fin m) :
    ∑ c : Fin m, (AlgebraicGeometry.invCartanA m a c : ℝ) * (b c + b (Fin.rev c)) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) ↦ q.val ≤ a.val),
        ((∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < m - q.val), b r) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < q.val), b r)) := by
  let d (q : ℕ) := prefixSum b (m - q) - prefixSum b q
  let v (i : Fin m) := ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q.val ≤ i.val), d q.val
  have hv_eq : ∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) ↦ q.val ≤ a.val), d q.val = v a :=
    Finset.sum_bij (fun q hq ↦ ⟨q.val, by
      have := (Finset.mem_filter.mp hq).right; have := a.isLt; omega⟩)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).right⟩)
      (fun _ _ _ _ h ↦ by fin_index)
      (fun q hq ↦ ⟨q.castSucc,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).right⟩, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  change _ = ∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) ↦ q.val ≤ a.val), d q.val; rw [hv_eq]
  have hv_step (i : Fin m) (hi : 0 < i.val) : v i = v ⟨i.val - 1, by omega⟩ + d i.val := by
    have h := delta_step (fun q : Fin m ↦ d q.val) i.val i.isLt
    rw [ite_eq_right (by omega)] at h; exact h
  have hd_diff (i : Fin m) (hi : i.val + 1 < m) :
      d i.val - d (i.val + 1) = b i + b (Fin.rev i) := by
    have hlt1 : m - (i.val + 1) < m := by omega
    dsimp only [d]; rw [show m - i.val = m - (i.val + 1) + 1 by omega, prefixSum_succ b hlt1,
      prefixSum_succ b i.isLt, show (⟨m - (i.val + 1), hlt1⟩ : Fin m) = Fin.rev i by fin_index]
    ring
  have hCv (i : Fin m) :
      ∑ j : Fin m, (AlgebraicGeometry.cartanMatrixA m i j : ℝ) * v j = b i + b (Fin.rev i) := by
    have hrow : ∑ j : Fin m, (AlgebraicGeometry.cartanMatrixA m i j : ℝ) * v j =
        2 * v i + (if h : 0 < i.val then -v ⟨i.val - 1, by omega⟩ else 0) +
          (if h : i.val + 1 < m then -v ⟨i.val + 1, h⟩ else 0) := by
      have hsingle (k : ℕ) (c : ℝ) : ∑ j : Fin m, (if j.val = k then c * v j else 0) =
          if hk : k < m then c * v ⟨k, hk⟩ else 0 := by
        split_ifs with hk
        · exact (Finset.sum_eq_single_of_mem (M := ℝ) (⟨k, hk⟩ : Fin m) (Finset.mem_univ _)
            fun j _ hj ↦ ite_eq_right (by fin_index)).trans (ite_eq_left rfl)
        · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)
      have hterm (j : Fin m) : (AlgebraicGeometry.cartanMatrixA m i j : ℝ) * v j =
          (if j.val = i.val then 2 * v j else (0 : ℝ)) +
          (if 0 < i.val then if j.val = i.val - 1 then (-1 : ℝ) * v j else (0 : ℝ) else (0 : ℝ)) +
          (if j.val = i.val + 1 then (-1 : ℝ) * v j else (0 : ℝ)) := by
        rw [AlgebraicGeometry.cartanMatrixA_apply]; simp only [Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      simp_rw [hterm, Finset.sum_add_distrib, hsingle, dite_eq_left i.isLt]
      congr 1
      · congr 1; split_ifs with h0
        · rw [hsingle, dite_eq_left (by omega)]; ring
        · simp
      · split_ifs <;> ring
    rw [hrow]; by_cases hhi : i.val + 1 < m
    · rw [dite_eq_left hhi]; have hvp := hv_step ⟨i.val + 1, hhi⟩ (by dsimp; omega)
      rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i by fin_index] at hvp
      by_cases h0 : 0 < i.val
      · rw [dite_eq_left h0]; have := hv_step i h0; have := hd_diff i hhi
        dsimp only at hvp; linarith
      · rw [dite_eq_right h0]; have hv0 := delta_step (fun q : Fin m ↦ d q.val) i.val i.isLt
        rw [ite_eq_left (by omega), zero_add] at hv0
        have := hd_diff i hhi; dsimp only [v] at hv0 hvp ⊢; linarith
    · rw [dite_eq_right hhi]; have him : i.val = m - 1 := by have := i.isLt; omega
      have hfull : prefixSum b m = ∑ r : Fin m, b r :=
        Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl
      have hvm : v i = ∑ r : Fin m, b r := by
        dsimp only [v, d]
        rw [show (Finset.univ.filter fun q : Fin m ↦ q.val ≤ i.val) = Finset.univ by
            ext q; simp; have := q.isLt; omega, Finset.sum_sub_distrib]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i.isLt; omega⟩
        have h1 : ∑ q : Fin (m' + 1), prefixSum b (m' + 1 - q.val) =
            prefixSum b (m' + 1) + ∑ q : Fin m', prefixSum b (q.val + 1) := by
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]; congr 1
          exact Finset.sum_bij (fun q _ ↦ Fin.rev q) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.rev_injective h)
            (fun q _ ↦ ⟨Fin.rev q, Finset.mem_univ _, Fin.rev_rev q⟩)
            fun q _ ↦ congrArg (prefixSum b) (by fin_index)
        rw [h1, Fin.sum_univ_succ (f := fun q : Fin (m' + 1) ↦ prefixSum b q.val), Fin.val_zero,
          show prefixSum b 0 = 0 by simp [prefixSum], zero_add, hfull]; dsimp only [Fin.val_succ]
        ring
      by_cases h0 : 0 < i.val
      · rw [dite_eq_left h0]; have hstep := hv_step i h0
        have hd_m : d i.val = b ⟨0, by omega⟩ - prefixSum b (m - 1) := by
          dsimp only [d]; rw [him, show m - (m - 1) = 1 by omega, prefixSum_succ b (by omega),
            show prefixSum b 0 = 0 by simp [prefixSum], zero_add]
        have hp := prefixSum_succ b (k := m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega, hfull] at hp
        rw [show Fin.rev i = ⟨0, by omega⟩ by fin_index,
          show b i = b ⟨m - 1, by omega⟩ from congrArg b (by fin_index)]; linarith
      · rw [dite_eq_right h0]; have hm1 : m = 1 := by omega
        subst hm1; rw [hvm, Fin.sum_univ_one, Fin.eq_zero i, Fin.rev_zero, Fin.last_zero]; ring
  calc
    ∑ c : Fin m, (AlgebraicGeometry.invCartanA m a c : ℝ) * (b c + b (Fin.rev c))
      = ∑ j : Fin m, (∑ c : Fin m, (AlgebraicGeometry.invCartanA m a c : ℝ) *
          (AlgebraicGeometry.cartanMatrixA m c j : ℝ)) * v j := by
        simp_rw [← hCv, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin m, (if a = j then (1 : ℝ) else 0) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * v j) ?_
        have hR := congrArg (Rat.cast : ℚ → ℝ)
          (congrFun₂ (AlgebraicGeometry.invCartanA_mul_cartanMatrixA m) a j)
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hR
        push_cast at hR; simpa [apply_ite (Rat.cast : ℚ → ℝ)] using hR
    _ = v a := by simp

/-! ### Section 3: Signed-Permutation Action and Orbit Closure for Type $\mathbf{C}_n^{(1),t}$ -/

/-- Folded left-boundary parameter vector $\hat{\mu}_r^*$ of length `2 * l + 1` on `{0, …, l}`:
equals `v (l - r)` for `r ≤ l` and `v (r - l)` for `l + 1 ≤ r ≤ 2 * l`. -/
def betaLeft (n l : ℕ) (hl : l < n) (v : Fin (n + 1) → ℝ) (r : Fin (2 * l + 1)) : ℝ :=
  if h : r.val < l + 1 then v ⟨l - r.val, by omega⟩ else v ⟨r.val - l, by have := r.isLt; omega⟩

theorem betaLeft_def (n l : ℕ) (hl : l < n) (v : Fin (n + 1) → ℝ) : betaLeft n l hl v =
    fun r ↦ if h : r.val < l + 1 then v ⟨l - r.val, by omega⟩
      else v ⟨r.val - l, by have := r.isLt; omega⟩ := rfl

@[simp, grind =] theorem betaLeft_apply (n l : ℕ) (hl : l < n) (v : Fin (n + 1) → ℝ)
    (r : Fin (2 * l + 1)) : betaLeft n l hl v r =
      if h : r.val < l + 1 then v ⟨l - r.val, by omega⟩
      else v ⟨r.val - l, by have := r.isLt; omega⟩ := rfl

/-- Palindromic symmetry of `betaLeft` under `Fin.rev`. -/
theorem betaLeft_rev (n l : ℕ) (hl : l < n) (v : Fin (n + 1) → ℝ) (r : Fin (2 * l + 1)) :
    betaLeft n l hl v (Fin.rev r) = betaLeft n l hl v r := by
  simp only [betaLeft_apply]; split_ifs <;> exact congrArg v (by fin_index)

/-- Signed-permutation update $\bm{\sigma}_f^{\mathbf{C}^t, L}$ on a left-boundary block
`{0, …, l}` (`l < n`) for `f : Equiv.Perm (Fin (2 * l + 2))`. -/
noncomputable def signedPermUpdateCtLeft (n l : ℕ) (hl : l < n) (μ σ : Fin (n + 1) → ℝ)
    (f : Equiv.Perm (Fin (2 * l + 2))) (s : Fin (n + 1)) : ℝ :=
  if s.val ≤ l then
    σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ l - s.val),
      ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
          betaLeft n l hl (μStarCt n μ σ) r) -
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val),
          betaLeft n l hl (μStarCt n μ σ) r)) else σ s

theorem signedPermUpdateCtLeft_def (n l : ℕ) (hl : l < n) (μ σ : Fin (n + 1) → ℝ)
    (f : Equiv.Perm (Fin (2 * l + 2))) : signedPermUpdateCtLeft n l hl μ σ f = fun s ↦
      if s.val ≤ l then
        σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ l - s.val),
          ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
              betaLeft n l hl (μStarCt n μ σ) r) -
           (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val),
              betaLeft n l hl (μStarCt n μ σ) r)) else σ s := rfl

@[simp, grind =] theorem signedPermUpdateCtLeft_apply (n l : ℕ) (hl : l < n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (2 * l + 2))) (s : Fin (n + 1)) :
    signedPermUpdateCtLeft n l hl μ σ f s = if s.val ≤ l then
      σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ l - s.val),
        ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
            betaLeft n l hl (μStarCt n μ σ) r) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val),
            betaLeft n l hl (μStarCt n μ σ) r)) else σ s := rfl

@[simp] theorem signedPermUpdateCtLeft_one (n l : ℕ) (hl : l < n) (μ σ : Fin (n + 1) → ℝ) :
    signedPermUpdateCtLeft n l hl μ σ 1 = σ := by
  ext s; rw [signedPermUpdateCtLeft_apply]; split_ifs
  · rw [Finset.sum_eq_zero fun j _ ↦ sub_self _, mul_zero, add_zero]
  · rfl

/-- Right-multiplying by a simple generator `simpleSignedPermC l idx` in `signedPermUpdateCtLeft`
equals applying `reflCt n μ (l - idx)`. -/
theorem signedPermUpdateCtLeft_mul_simpleSignedPermC {n l : ℕ} (hn : 2 ≤ n) (hl : l < n)
    (μ σ : Fin (n + 1) → ℝ) {f : Equiv.Perm (Fin (2 * l + 2))} (hf : f ∈ signedPermC l)
    (idx : Fin (l + 1)) :
    signedPermUpdateCtLeft n l hl μ σ (f * simpleSignedPermC l idx) =
      reflCt n μ ⟨l - idx.val, by omega⟩ (signedPermUpdateCtLeft n l hl μ σ f) := by
  have hidx := idx.isLt; let b := betaLeft n l hl (μStarCt n μ σ); let A := prefixSum b
  let Δ (m : ℕ) := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ m),
    (A (f j).val - A j.val)
  have hτ (g : Equiv.Perm (Fin (2 * l + 2))) (s : Fin (n + 1)) :
      signedPermUpdateCtLeft n l hl μ σ g s = if s.val ≤ l then
        σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ l - s.val),
          (A (g j).val - A j.val) else σ s := rfl
  have hΔ_step (m : ℕ) (hm : m < 2 * l + 2) :
      Δ m = (if m = 0 then 0 else Δ (m - 1)) + (A (f ⟨m, hm⟩).val - A m) :=
    delta_step (fun j : Fin (2 * l + 2) ↦ A (f j).val - A j.val) m hm
  have hcomp {m : ℕ} (hm : m ≤ l) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ m),
          A (f (simpleSignedPermC l idx j)).val =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ m), A (f j).val) +
          if m = idx.val then A (f ⟨idx.val + 1, by omega⟩).val - A (f ⟨idx.val, by omega⟩).val
          else 0 :=
    sum_filter_le_comp_perm (fun j ↦ A (f j).val) (simpleSignedPermC l idx)
      (simpleSignedPermC_mul_self l idx) (by omega)
      (fun j hj ↦ by fin_index [val_simpleSignedPermC_apply])
      (by fin_index [val_simpleSignedPermC_apply, true_or])
      (fun hne j hj ↦ by fin_index [val_simpleSignedPermC_apply])
  ext s; by_cases hs : s = ⟨l - idx.val, by omega⟩
  · subst hs; have hsl : (⟨l - idx.val, by omega⟩ : Fin (n + 1)).val ≤ l := by dsimp; omega
    have hlhs : signedPermUpdateCtLeft n l hl μ σ (f * simpleSignedPermC l idx)
        ⟨l - idx.val, by omega⟩ = signedPermUpdateCtLeft n l hl μ σ f ⟨l - idx.val, by omega⟩ +
          2 * (A (f ⟨idx.val + 1, by omega⟩).val - A (f ⟨idx.val, by omega⟩).val) := by
      rw [hτ, ite_eq_left hsl, hτ, ite_eq_left hsl,
        show l - (⟨l - idx.val, by omega⟩ : Fin (n + 1)).val = idx.val by dsimp; omega,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp_rw [Equiv.Perm.mul_apply]; rw [hcomp (by omega), ite_eq_left rfl]; ring
    rw [hlhs]; by_cases hlt : idx.val < l
    · rw [reflCt_apply_mid hn μ _ (by dsimp; omega) (by dsimp; omega)]
      have hμs := μStarCt_apply_mid hn μ σ (s := ⟨l - idx.val, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      have hA_step : A (idx.val + 1) - A idx.val = μStarCt n μ σ ⟨l - idx.val, by omega⟩ := by
        dsimp only [A]; rw [prefixSum_succ b (by omega)]
        simp only [b, betaLeft_apply, dite_eq_left (by omega : idx.val < l + 1)]; ring
      have hτ0 : signedPermUpdateCtLeft n l hl μ σ f ⟨l - idx.val, by omega⟩ =
          σ ⟨l - idx.val, by omega⟩ + 2 * Δ idx.val := by
        rw [hτ, ite_eq_left hsl, show l - (l - idx.val) = idx.val by omega]
      have hτ_prev : signedPermUpdateCtLeft n l hl μ σ f ⟨l - idx.val - 1, by omega⟩ =
          σ ⟨l - idx.val - 1, by omega⟩ + 2 * Δ (idx.val + 1) := by
        rw [hτ, ite_eq_left (by dsimp; omega), show l - (l - idx.val - 1) = idx.val + 1 by omega]
      have hτ_next : signedPermUpdateCtLeft n l hl μ σ f ⟨l - idx.val + 1, by omega⟩ =
          σ ⟨l - idx.val + 1, by omega⟩ + 2 * (if idx.val = 0 then 0 else Δ (idx.val - 1)) := by
        rw [hτ]; by_cases hidx0 : idx.val = 0
        · rw [ite_eq_right (by dsimp; omega), ite_eq_left hidx0]; ring
        · rw [ite_eq_left (by dsimp; omega), ite_eq_right hidx0,
            show l - (l - idx.val + 1) = idx.val - 1 by omega]
      have hΔ1 := hΔ_step (idx.val + 1) (by omega)
      rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at hΔ1
      have hΔ0 := hΔ_step idx.val (by omega)
      dsimp only at hμs hτ0 hτ_prev hτ_next ⊢; rw [hτ0, hτ_prev, hτ_next]; linarith
    · rw [show (⟨l - idx.val, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ by fin_index,
        reflCt_apply_zero hn]
      have hμ0 := μStarCt_apply_zero hn μ σ
      have hτ0 : signedPermUpdateCtLeft n l hl μ σ f ⟨0, Nat.succ_pos n⟩ =
          σ ⟨0, Nat.succ_pos n⟩ + 2 * Δ l := by rw [hτ, ite_eq_left (Nat.zero_le l)]; simp [Δ]
      have hτ1 : signedPermUpdateCtLeft n l hl μ σ f ⟨1, by omega⟩ =
          σ ⟨1, by omega⟩ + 2 * (if l = 0 then 0 else Δ (l - 1)) := by
        rw [hτ]; by_cases hl0 : l = 0
        · rw [ite_eq_right (by dsimp; omega), ite_eq_left hl0]; ring
        · rw [ite_eq_left (by dsimp; omega), ite_eq_right hl0]
      have hΔl := hΔ_step l (by omega)
      have hb_symm : ∀ r : Fin (2 * l + 1), b (Fin.rev r) = b r := betaLeft_rev n l hl _
      have hsym_f := prefixSum_sub_rev_add hb_symm (k := (f ⟨l, by omega⟩).val) (by omega)
      have hsym_l := prefixSum_sub_rev_add hb_symm (k := l) (by omega)
      have hfl1 : (f ⟨l + 1, by omega⟩).val = 2 * l + 1 - (f ⟨l, by omega⟩).val := by
        have hsum := mem_signedPermC_iff_val.mp hf ⟨l, by omega⟩
        rw [show (⟨2 * l + 1 - l, by omega⟩ : Fin (2 * l + 2)) = ⟨l + 1, by omega⟩ by fin_index]
          at hsum
        omega
      have hAl1 : A (l + 1) = A l + μStarCt n μ σ ⟨0, Nat.succ_pos n⟩ := by
        dsimp only [A]; rw [prefixSum_succ b (by omega)]; congr 1; simp [b, betaLeft_apply]
      have hA_diff : A (f ⟨idx.val + 1, by omega⟩).val - A (f ⟨idx.val, by omega⟩).val =
          μStarCt n μ σ ⟨0, Nat.succ_pos n⟩ - 2 * (A (f ⟨l, by omega⟩).val - A l) := by
        rw [show (⟨idx.val + 1, by omega⟩ : Fin (2 * l + 2)) = ⟨l + 1, by omega⟩ by fin_index,
          show (⟨idx.val, by omega⟩ : Fin (2 * l + 2)) = ⟨l, by omega⟩ by fin_index, hfl1]
        change prefixSum b (2 * l + 1 - (f ⟨l, by omega⟩).val) -
          prefixSum b (f ⟨l, by omega⟩).val = _
        rw [show 2 * l + 1 - l = l + 1 by omega] at hsym_l
        change prefixSum b (l + 1) = prefixSum b l + _ at hAl1; linarith
      rw [hτ0, hτ1]; linarith
  · rw [reflCt_apply_ne n μ hs]; by_cases hsl : s.val ≤ l
    · rw [hτ, ite_eq_left hsl, hτ, ite_eq_left hsl, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp_rw [Equiv.Perm.mul_apply]
      rw [hcomp (by omega), ite_eq_right (by fin_index), add_zero]
    · rw [hτ, ite_eq_right hsl, hτ, ite_eq_right hsl]

/-- Left-boundary signed-permutation orbit closure: if `σ ∈ orbitCt n μ` and `f ∈ signedPermC l`,
then `signedPermUpdateCtLeft n l hl μ σ f ∈ orbitCt n μ`. -/
theorem signedPermUpdateCtLeft_mem_orbitCt {n l : ℕ} (hn : 2 ≤ n) (hl : l < n)
    {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitCt n μ) {f : Equiv.Perm (Fin (2 * l + 2))}
    (hf : f ∈ signedPermC l) : signedPermUpdateCtLeft n l hl μ σ f ∈ orbitCt n μ :=
  signedPermC_induction (P := fun g ↦ signedPermUpdateCtLeft n l hl μ σ g ∈ orbitCt n μ)
    (by simpa using hσ) (fun g hg idx ih ↦ by
      rw [signedPermUpdateCtLeft_mul_simpleSignedPermC hn hl μ σ hg idx]
      exact reflCt_mem_orbitCt ih _) hf

/-- Folded right-boundary parameter vector $\hat{\mu}_r^*$ of length `2 * l + 1` on `{i₀, …, n}`:
equals `v (i₀ + r)` for `r ≤ l` and `v (2 * l + i₀ - r)` for `l + 1 ≤ r ≤ 2 * l`. -/
def betaRight (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n) (v : Fin (n + 1) → ℝ)
    (r : Fin (2 * l + 1)) : ℝ :=
  if h : r.val < l + 1 then v ⟨i₀ + r.val, by omega⟩
  else v ⟨2 * l + i₀ - r.val, by have := r.isLt; omega⟩

theorem betaRight_def (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n) (v : Fin (n + 1) → ℝ) :
    betaRight n i₀ l hi₀ heq v = fun r ↦ if h : r.val < l + 1 then v ⟨i₀ + r.val, by omega⟩
      else v ⟨2 * l + i₀ - r.val, by have := r.isLt; omega⟩ := rfl

@[simp, grind =] theorem betaRight_apply (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n)
    (v : Fin (n + 1) → ℝ) (r : Fin (2 * l + 1)) : betaRight n i₀ l hi₀ heq v r =
      if h : r.val < l + 1 then v ⟨i₀ + r.val, by omega⟩
      else v ⟨2 * l + i₀ - r.val, by have := r.isLt; omega⟩ := rfl

/-- `betaRight` is obtained from `betaLeft` by index reversal `Fin.rev`. -/
theorem betaRight_eq_betaLeft_comp_rev (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n)
    (v : Fin (n + 1) → ℝ) (r : Fin (2 * l + 1)) :
    betaRight n i₀ l hi₀ heq v r = betaLeft n l (by omega) (v ∘ Fin.rev) r := by
  simp only [betaRight_apply, betaLeft_apply, Function.comp_apply]
  split_ifs <;> exact congrArg v (by fin_index)

/-- Signed-permutation update $\bm{\sigma}_f^{\mathbf{C}^t, R}$ on a right-boundary block
`{i₀, …, n}` (`0 < i₀`, `i₀ + l = n`) for `f : Equiv.Perm (Fin (2 * l + 2))`. -/
noncomputable def signedPermUpdateCtRight (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (2 * l + 2))) (s : Fin (n + 1)) : ℝ :=
  if i₀ ≤ s.val then
    σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ s.val - i₀),
      ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
          betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r) -
       (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val),
          betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r)) else σ s

theorem signedPermUpdateCtRight_def (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (2 * l + 2))) :
    signedPermUpdateCtRight n i₀ l hi₀ heq μ σ f = fun s ↦ if i₀ ≤ s.val then
      σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ s.val - i₀),
        ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
            betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val),
            betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r)) else σ s := rfl

@[simp, grind =] theorem signedPermUpdateCtRight_apply (n i₀ l : ℕ) (hi₀ : 0 < i₀)
    (heq : i₀ + l = n) (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (2 * l + 2)))
    (s : Fin (n + 1)) : signedPermUpdateCtRight n i₀ l hi₀ heq μ σ f s = if i₀ ≤ s.val then
      σ s + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ s.val - i₀),
        ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
            betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val),
            betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r)) else σ s := rfl

/-- `signedPermUpdateCtRight` is the `Fin.rev`-conjugate of `signedPermUpdateCtLeft`. -/
theorem signedPermUpdateCtRight_eq_comp_rev (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (2 * l + 2))) :
    signedPermUpdateCtRight n i₀ l hi₀ heq μ σ f =
      signedPermUpdateCtLeft n l (by omega) (μ ∘ Fin.rev) (σ ∘ Fin.rev) f ∘ Fin.rev := by
  ext s; have := s.isLt
  simp only [signedPermUpdateCtRight_apply, signedPermUpdateCtLeft_apply, Function.comp_apply,
    Fin.rev_rev, Fin.val_rev]; rw [show n + 1 - (s.val + 1) = n - s.val by omega]
  have hiff : i₀ ≤ s.val ↔ n - s.val ≤ l := by omega
  by_cases hsi : i₀ ≤ s.val
  · rw [ite_eq_left hsi, ite_eq_left (hiff.mp hsi), show l - (n - s.val) = s.val - i₀ by omega]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb (r : Fin (2 * l + 1)) : betaRight n i₀ l hi₀ heq (μStarCt n μ σ) r =
        betaLeft n l (by omega) (μStarCt n (μ ∘ Fin.rev) (σ ∘ Fin.rev)) r := by
      rw [betaRight_eq_betaLeft_comp_rev,
        show μStarCt n (μ ∘ Fin.rev) (σ ∘ Fin.rev) = μStarCt n μ σ ∘ Fin.rev from
          funext fun t ↦ μStarCt_comp_rev n μ σ t]
    simp_rw [hb]
  · rw [ite_eq_right hsi, ite_eq_right (mt hiff.mpr hsi)]

@[simp] theorem signedPermUpdateCtRight_one (n i₀ l : ℕ) (hi₀ : 0 < i₀) (heq : i₀ + l = n)
    (μ σ : Fin (n + 1) → ℝ) : signedPermUpdateCtRight n i₀ l hi₀ heq μ σ 1 = σ := by
  rw [signedPermUpdateCtRight_eq_comp_rev, signedPermUpdateCtLeft_one]; ext s; simp

/-- Right-multiplying by `simpleSignedPermC l idx` in `signedPermUpdateCtRight` equals applying
`reflCt n μ (i₀ + idx)`. -/
theorem signedPermUpdateCtRight_mul_simpleSignedPermC {n i₀ l : ℕ} (hn : 2 ≤ n) (hi₀ : 0 < i₀)
    (heq : i₀ + l = n) (μ σ : Fin (n + 1) → ℝ) {f : Equiv.Perm (Fin (2 * l + 2))}
    (hf : f ∈ signedPermC l) (idx : Fin (l + 1)) :
    signedPermUpdateCtRight n i₀ l hi₀ heq μ σ (f * simpleSignedPermC l idx) =
      reflCt n μ ⟨i₀ + idx.val, by omega⟩ (signedPermUpdateCtRight n i₀ l hi₀ heq μ σ f) := by
  rw [signedPermUpdateCtRight_eq_comp_rev, signedPermUpdateCtRight_eq_comp_rev,
    signedPermUpdateCtLeft_mul_simpleSignedPermC hn (by omega) (μ ∘ Fin.rev) (σ ∘ Fin.rev) hf idx]
  let τ := signedPermUpdateCtLeft n l (by omega) (μ ∘ Fin.rev) (σ ∘ Fin.rev) f
  have h := reflCt_comp_rev n μ (τ ∘ Fin.rev) ⟨l - idx.val, by omega⟩
  rw [show Fin.rev (⟨l - idx.val, by omega⟩ : Fin (n + 1)) = ⟨i₀ + idx.val, by omega⟩ by fin_index,
      show (τ ∘ Fin.rev) ∘ Fin.rev = τ from funext fun k ↦ by simp] at h
  ext k; have hk := congrFun h (Fin.rev k)
  simp only [Function.comp_apply, Fin.rev_rev] at hk ⊢; exact hk

/-- Right-boundary signed-permutation orbit closure: if `σ ∈ orbitCt n μ` and `f ∈ signedPermC l`,
then `signedPermUpdateCtRight n i₀ l hi₀ heq μ σ f ∈ orbitCt n μ`. -/
theorem signedPermUpdateCtRight_mem_orbitCt {n i₀ l : ℕ} (hn : 2 ≤ n) (hi₀ : 0 < i₀)
    (heq : i₀ + l = n) {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitCt n μ)
    {f : Equiv.Perm (Fin (2 * l + 2))} (hf : f ∈ signedPermC l) :
    signedPermUpdateCtRight n i₀ l hi₀ heq μ σ f ∈ orbitCt n μ := by
  rw [signedPermUpdateCtRight_eq_comp_rev, ← comp_rev_mem_orbitCt_iff,
    show (signedPermUpdateCtLeft n l (by omega) (μ ∘ Fin.rev) (σ ∘ Fin.rev) f ∘ Fin.rev) ∘
      Fin.rev = signedPermUpdateCtLeft n l (by omega) (μ ∘ Fin.rev) (σ ∘ Fin.rev) f from
      funext fun k ↦ by simp]
  exact signedPermUpdateCtLeft_mem_orbitCt hn (by omega)
    ((comp_rev_mem_orbitCt_iff n μ σ).mpr hσ) hf

/-! ### Section 4: Boundary $J$-Chains `jChainCtLeft` and `jChainCtRight` -/

/-- Single left-boundary reflection sweep `[l, l - 1, …, 1, 0]` on `{0, …, l}` (`l < n`). -/
def sweepCtLeft (n l : ℕ) (hl : l < n) : List (Fin (n + 1)) :=
  (List.finRange (l + 1)).reverse.map fun k ↦ ⟨k.val, by omega⟩

theorem sweepCtLeft_def (n l : ℕ) (hl : l < n) :
    sweepCtLeft n l hl = (List.finRange (l + 1)).reverse.map fun k ↦ ⟨k.val, by omega⟩ := rfl

/-- Left-boundary $J$-chain $(\mathfrak{R}_l \cdots \mathfrak{R}_1 \mathfrak{R}_0)^{l+1}$ on
`{0, …, l}` (`l < n`). -/
def jChainCtLeft (n l : ℕ) (hl : l < n) : List (Fin (n + 1)) :=
  (List.replicate (l + 1) (sweepCtLeft n l hl)).flatten

theorem jChainCtLeft_def (n l : ℕ) (hl : l < n) :
    jChainCtLeft n l hl = (List.replicate (l + 1) (sweepCtLeft n l hl)).flatten := rfl

/-- Single right-boundary reflection sweep `[n - l, …, n]` on `{n - l, …, n}` (`l < n`). -/
def sweepCtRight (n l : ℕ) (hl : l < n) : List (Fin (n + 1)) :=
  (List.finRange (l + 1)).map fun k ↦ ⟨n - l + k.val, by omega⟩

theorem sweepCtRight_def (n l : ℕ) (hl : l < n) :
    sweepCtRight n l hl = (List.finRange (l + 1)).map fun k ↦ ⟨n - l + k.val, by omega⟩ := rfl

/-- Right-boundary $J$-chain $(\mathfrak{R}_{n-l} \cdots \mathfrak{R}_n)^{l+1}$ on
`{n - l, …, n}` (`l < n`). -/
def jChainCtRight (n l : ℕ) (hl : l < n) : List (Fin (n + 1)) :=
  (List.replicate (l + 1) (sweepCtRight n l hl)).flatten

theorem jChainCtRight_def (n l : ℕ) (hl : l < n) :
    jChainCtRight n l hl = (List.replicate (l + 1) (sweepCtRight n l hl)).flatten := rfl

/-- `sweepCtRight` is the `Fin.rev`-image of `sweepCtLeft`. -/
theorem sweepCtLeft_map_rev (n l : ℕ) (hl : l < n) :
    (sweepCtLeft n l hl).map Fin.rev = sweepCtRight n l hl := by
  refine List.ext_getElem (by simp [sweepCtLeft, sweepCtRight]) fun i _ hi₂ ↦ ?_
  simp only [sweepCtLeft, sweepCtRight, List.getElem_map, List.getElem_reverse,
    List.length_finRange, List.getElem_finRange]
  simp only [sweepCtRight, List.length_map, List.length_finRange] at hi₂
  fin_index

/-- `jChainCtRight` is the `Fin.rev`-image of `jChainCtLeft`. -/
theorem jChainCtLeft_map_rev (n l : ℕ) (hl : l < n) :
    (jChainCtLeft n l hl).map Fin.rev = jChainCtRight n l hl := by
  simp only [jChainCtLeft_def, jChainCtRight_def, List.map_flatten, List.map_replicate,
    sweepCtLeft_map_rev]

/-- Every generator in `jChainCtLeft n l hl` lies in `consecutiveFinset n 0 l`. -/
theorem mem_consecutiveFinset_of_mem_jChainCtLeft {n l : ℕ} (hl : l < n) {i : Fin (n + 1)}
    (hi : i ∈ jChainCtLeft n l hl) : i ∈ consecutiveFinset n 0 l := by
  rw [jChainCtLeft_def, List.mem_flatten] at hi; rcases hi with ⟨w, hw, hiw⟩
  rw [(List.mem_replicate.mp hw).2, sweepCtLeft_def, List.mem_map] at hiw
  rcases hiw with ⟨k, _, rfl⟩
  rw [mem_consecutiveFinset]; exact ⟨Nat.zero_le _, by have := k.isLt; dsimp; omega⟩

/-- Every generator in `jChainCtRight n l hl` lies in `consecutiveFinset n (n - l) l`. -/
theorem mem_consecutiveFinset_of_mem_jChainCtRight {n l : ℕ} (hl : l < n) {i : Fin (n + 1)}
    (hi : i ∈ jChainCtRight n l hl) : i ∈ consecutiveFinset n (n - l) l := by
  rw [jChainCtRight_def, List.mem_flatten] at hi; rcases hi with ⟨w, hw, hiw⟩
  rw [(List.mem_replicate.mp hw).2, sweepCtRight_def, List.mem_map] at hiw
  rcases hiw with ⟨k, _, rfl⟩; rw [mem_consecutiveFinset]; have := k.isLt; dsimp; omega

private lemma prod_finRange_simpleSignedPermC_val : ∀ (l k : ℕ), (hk : k ≤ l) →
    ∀ x : Fin (2 * l + 2),
      ((((List.finRange k).reverse.map fun i : Fin k ↦
          simpleSignedPermC l ⟨i.val, by omega⟩).prod) x).val =
        if x.val = 0 then k else if x.val ≤ k then x.val - 1
        else if 2 * l + 1 - k ≤ x.val ∧ x.val < 2 * l + 1 then x.val + 1
        else if x.val = 2 * l + 1 then 2 * l + 1 - k else x.val
  | _, 0, _, x => by
    simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Equiv.Perm.coe_one, id_eq]; split_ifs <;> omega
  | l, k + 1, hk, x => by
    have := x.isLt
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← List.map_reverse, List.map_map,
      show (fun i : Fin (k + 1) ↦ simpleSignedPermC l ⟨i.val, by omega⟩) ∘ Fin.castSucc =
        fun i : Fin k ↦ simpleSignedPermC l ⟨i.val, by omega⟩ from rfl,
      val_simpleSignedPermC_apply, prod_finRange_simpleSignedPermC_val l k (by omega) x]
    simp only [Fin.val_last]; split_ifs <;> omega

private lemma applyWordCt_jChainCtLeft_eq_signedPermUpdateCtLeft {n l : ℕ} (hn : 2 ≤ n)
    (hl : l < n) (μ σ : Fin (n + 1) → ℝ) :
    applyWordCt n μ (jChainCtLeft n l hl) σ = signedPermUpdateCtLeft n l hl μ σ Fin.revPerm := by
  let sw : Equiv.Perm (Fin (2 * l + 2)) :=
    ((List.finRange (l + 1)).reverse.map (simpleSignedPermC l)).prod
  have hprod_mem (L : List (Fin (l + 1))) : (L.map (simpleSignedPermC l)).prod ∈ signedPermC l := by
    induction L with
    | nil => exact one_mem _
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons]; exact mul_mem (simpleSignedPermC_mem l i) ih
  have hsw_mem : sw ∈ signedPermC l := hprod_mem (List.finRange (l + 1)).reverse
  have hsw_val (j : Fin (2 * l + 2)) : (sw j).val =
      if j.val = 0 then l + 1 else if j.val ≤ l then j.val - 1
      else if j.val < 2 * l + 1 then j.val + 1 else l := by
    have := j.isLt; dsimp only [sw]
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← List.map_reverse, List.map_map,
      show simpleSignedPermC l ∘ Fin.castSucc =
        fun i : Fin l ↦ simpleSignedPermC l ⟨i.val, by omega⟩ from rfl,
      val_simpleSignedPermC_apply, prod_finRange_simpleSignedPermC_val l l le_rfl j]
    simp only [Fin.val_last]; split_ifs <;> omega
  have hpow : ∀ r : ℕ, r ≤ l + 1 → ∀ j : Fin (2 * l + 2), j.val ≤ l →
      ((sw ^ r) j).val = if r ≤ j.val then j.val - r else l + r - j.val := by
    intro r; induction r with
    | zero => intro _ j _; simp
    | succ r ih =>
      intro hr j hj; rw [pow_succ', Equiv.Perm.mul_apply, hsw_val, ih (by omega) j hj]
      split_ifs <;> omega
  have hrev_eq : sw ^ (l + 1) = Fin.revPerm := by
    ext j; by_cases hjl : j.val ≤ l
    · rw [hpow (l + 1) le_rfl j hjl]; fin_index [Fin.revPerm_apply]
    · have h1 := (mem_signedPermC_iff (f := sw ^ (l + 1))).mp (pow_mem hsw_mem (l + 1)) (Fin.rev j)
      rw [Fin.rev_rev] at h1
      have h2 := hpow (l + 1) le_rfl (Fin.rev j) (by fin_index)
      rw [h1]; fin_index [Fin.revPerm_apply, h2]
  have hgen (L : List (Fin (l + 1))) : ∀ g ∈ signedPermC l,
      applyWordCt n μ (L.map fun k ↦ ⟨l - k.val, by omega⟩)
          (signedPermUpdateCtLeft n l hl μ σ g) =
        signedPermUpdateCtLeft n l hl μ σ (g * (L.reverse.map (simpleSignedPermC l)).prod) := by
    induction L with
    | nil => intro g _; simp
    | cons k L ih =>
      intro g hg
      rw [List.map_cons, applyWordCt_cons, ih g hg, List.reverse_cons, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc]
      exact (signedPermUpdateCtLeft_mul_simpleSignedPermC hn hl μ σ
        (mul_mem hg (hprod_mem _)) k).symm
  have hsw_word : sweepCtLeft n l hl = (List.finRange (l + 1)).map fun k ↦ ⟨l - k.val, by omega⟩ :=
    List.ext_getElem (by simp [sweepCtLeft]) fun i _ _ ↦ by
      simp only [sweepCtLeft, List.getElem_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange]; ext; simp
  have hrep (r : ℕ) : applyWordCt n μ (List.replicate r (sweepCtLeft n l hl)).flatten σ =
      signedPermUpdateCtLeft n l hl μ σ (sw ^ r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, applyWordCt_append, ih, hsw_word,
        hgen (List.finRange (l + 1)) _ (pow_mem hsw_mem r), ← pow_succ]
  rw [jChainCtLeft_def, hrep (l + 1), hrev_eq]

/-- Exact `AlgebraicGeometry.invCartanA` evaluation of the left-boundary $J$-chain
`jChainCtLeft n l hl`. -/
theorem applyWordCt_jChainCtLeft {n l : ℕ} (hn : 2 ≤ n) (hl : l < n) (μ σ : Fin (n + 1) → ℝ)
    (s : Fin (n + 1)) : applyWordCt n μ (jChainCtLeft n l hl) σ s =
      if hs : s.val ≤ l then
        σ s + 2 * ∑ b : Fin (2 * l + 1),
          (AlgebraicGeometry.invCartanA (2 * l + 1) ⟨l - s.val, by omega⟩ b : ℝ) *
            (betaLeft n l hl (μStarCt n μ σ) b + betaLeft n l hl (μStarCt n μ σ) (Fin.rev b))
      else σ s := by
  rw [applyWordCt_jChainCtLeft_eq_signedPermUpdateCtLeft hn hl μ σ, signedPermUpdateCtLeft_apply]
  split_ifs with hs
  · rw [sum_invCartanA_mul_add_rev (betaLeft n l hl (μStarCt n μ σ)) ⟨l - s.val, by omega⟩]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_rev]
  · rfl

private lemma sum_betaLeft_window {n l : ℕ} (hn : 2 ≤ n) (hl : l < n) (μ σ : Fin (n + 1) → ℝ) :
    ∀ {m : ℕ} (hm : m ≤ l),
      prefixSum (betaLeft n l hl (μStarCt n μ σ)) (l + 1 + m) -
        prefixSum (betaLeft n l hl (μStarCt n μ σ)) (l - m) =
      2 * (∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ t.val ≤ m), μ t) -
        μ ⟨0, Nat.succ_pos n⟩ - σ ⟨m, by omega⟩ + σ ⟨m + 1, by omega⟩
  | 0, _ => by
    have hps := prefixSum_succ (betaLeft n l hl (μStarCt n μ σ)) (k := l) (by omega)
    rw [show l + 1 + 0 = l + 1 from rfl, show l - 0 = l from rfl, hps,
      show betaLeft n l hl (μStarCt n μ σ) ⟨l, by omega⟩ =
        μStarCt n μ σ ⟨0, Nat.succ_pos n⟩ by simp [betaLeft_apply], μStarCt_apply_zero hn,
      show (Finset.univ.filter fun t : Fin (n + 1) ↦ t.val ≤ 0) = {0} by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]; omega,
      Finset.sum_singleton, show (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from rfl]; ring
  | m + 1, hm => by
    have ih := sum_betaLeft_window hn hl μ σ (m := m) (by omega)
    have h1 := prefixSum_succ (betaLeft n l hl (μStarCt n μ σ)) (k := l + 1 + m) (by omega)
    have h2 := prefixSum_succ (betaLeft n l hl (μStarCt n μ σ)) (k := l - (m + 1)) (by omega)
    rw [show l - (m + 1) + 1 = l - m by omega] at h2
    have hb1 : betaLeft n l hl (μStarCt n μ σ) ⟨l + 1 + m, by omega⟩ =
        μStarCt n μ σ ⟨m + 1, by omega⟩ := by
      rw [betaLeft_apply, dite_eq_right (by dsimp only; omega)]; exact congrArg _ (by fin_index)
    have hb2 : betaLeft n l hl (μStarCt n μ σ) ⟨l - (m + 1), by omega⟩ =
        μStarCt n μ σ ⟨m + 1, by omega⟩ := by
      rw [betaLeft_apply, dite_eq_left (by dsimp only; omega)]; exact congrArg _ (by fin_index)
    have hμm := μStarCt_apply_mid hn μ σ (s := ⟨m + 1, by omega⟩)
      (by dsimp only; omega) (by dsimp only; omega)
    rw [show l + 1 + (m + 1) = l + 1 + m + 1 by omega, h1, hb1,
      show (Finset.univ.filter fun t : Fin (n + 1) ↦ t.val ≤ m + 1) =
        insert ⟨m + 1, by omega⟩ (Finset.univ.filter fun t : Fin (n + 1) ↦ t.val ≤ m) by
        ext t; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel] at hμm; linarith

/-- Explicit parameter evaluation of the left-boundary $J$-chain `jChainCtLeft n l hl` for `s ≤ l`:
`4 * ∑ q ∈ [s, l], ∑ t ∈ [0, q], μ t - 2 * (l + 1 - s) * μ 0 - σ s + 2 * σ (l + 1)`. -/
theorem applyWordCt_jChainCtLeft_explicit {n l : ℕ} (hn : 2 ≤ n) (hl : l < n)
    (μ σ : Fin (n + 1) → ℝ) {s : Fin (n + 1)} (hs : s.val ≤ l) :
    applyWordCt n μ (jChainCtLeft n l hl) σ s =
      4 * ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ s.val ≤ q.val ∧ q.val ≤ l),
            ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ t.val ≤ q.val), μ t -
        2 * ((l + 1 - s.val : ℕ) : ℝ) * μ ⟨0, Nat.succ_pos n⟩ - σ s + 2 * σ ⟨l + 1, by omega⟩ := by
  let b := betaLeft n l hl (μStarCt n μ σ)
  let F (j : Fin (2 * l + 2)) := prefixSum b (Fin.revPerm j).val - prefixSum b j.val
  have hterm (j : Fin (2 * l + 2)) (hj : j.val ≤ l) : F j =
      2 * (∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ t.val ≤ l - j.val), μ t) -
        μ ⟨0, Nat.succ_pos n⟩ - σ ⟨l - j.val, by omega⟩ + σ ⟨l - j.val + 1, by omega⟩ := by
    have hw := sum_betaLeft_window hn hl μ σ (m := l - j.val) (Nat.sub_le l j.val)
    dsimp only [F]; rw [Fin.revPerm_apply, Fin.val_rev,
      show 2 * l + 2 - (j.val + 1) = l + 1 + (l - j.val) by omega,
      show prefixSum b j.val = prefixSum b (l - (l - j.val)) from congrArg (prefixSum b) (by omega)]
    exact hw
  have hind (d : ℕ) : (hd : d ≤ l) → σ ⟨l - d, by omega⟩ +
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val ≤ d), F j =
      4 * ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ l - d ≤ q.val ∧ q.val ≤ l),
            ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ t.val ≤ q.val), μ t -
        2 * ((d + 1 : ℕ) : ℝ) * μ ⟨0, Nat.succ_pos n⟩ - σ ⟨l - d, by omega⟩ +
        2 * σ ⟨l + 1, by omega⟩ := by
    induction d with
    | zero =>
      intro _; rw [delta_step F 0 (by omega), ite_eq_left rfl, zero_add,
        hterm ⟨0, by omega⟩ (by dsimp; omega),
        show (Finset.univ.filter fun q : Fin (n + 1) ↦ l - 0 ≤ q.val ∧ q.val ≤ l) =
          {⟨l, by omega⟩} by ext q; simp [Fin.ext_iff]; omega, Finset.sum_singleton]
      dsimp only; rw [show (⟨l - 0, by omega⟩ : Fin (n + 1)) = ⟨l, by omega⟩ from rfl,
        show (⟨l - 0 + 1, by omega⟩ : Fin (n + 1)) = ⟨l + 1, by omega⟩ from rfl]
      simp only [Nat.sub_zero, Nat.zero_add, Nat.cast_one]; ring
    | succ d ih =>
      intro hd; have ih' := ih (by omega)
      rw [delta_step F (d + 1) (by omega), ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel,
        hterm ⟨d + 1, by omega⟩ (by dsimp; omega),
        show (Finset.univ.filter fun q : Fin (n + 1) ↦ l - (d + 1) ≤ q.val ∧ q.val ≤ l) =
          insert ⟨l - (d + 1), by omega⟩
            (Finset.univ.filter fun q : Fin (n + 1) ↦ l - d ≤ q.val ∧ q.val ≤ l) by
          ext q; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp; omega)]
      dsimp only; rw [show (⟨l - (d + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨l - d, by omega⟩ by
        fin_index]; push_cast at ih' ⊢; linarith
  rw [applyWordCt_jChainCtLeft_eq_signedPermUpdateCtLeft hn hl μ σ, signedPermUpdateCtLeft_apply,
    ite_eq_left hs]
  have h := hind (l - s.val) (Nat.sub_le l s.val)
  rw [show (⟨l - (l - s.val), by omega⟩ : Fin (n + 1)) = s by fin_index,
    show (Finset.univ.filter fun q : Fin (n + 1) ↦ l - (l - s.val) ≤ q.val ∧ q.val ≤ l) =
      Finset.univ.filter (fun q : Fin (n + 1) ↦ s.val ≤ q.val ∧ q.val ≤ l) by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    show l - s.val + 1 = l + 1 - s.val by omega] at h; exact h

/-- Exact `AlgebraicGeometry.invCartanA` evaluation of the right-boundary $J$-chain
`jChainCtRight n l hl`. -/
theorem applyWordCt_jChainCtRight {n l : ℕ} (hn : 2 ≤ n) (hl : l < n) (μ σ : Fin (n + 1) → ℝ)
    (s : Fin (n + 1)) : applyWordCt n μ (jChainCtRight n l hl) σ s =
      if hs : n - l ≤ s.val then
        σ s + 2 * ∑ b : Fin (2 * l + 1),
          (AlgebraicGeometry.invCartanA (2 * l + 1)
            ⟨s.val - (n - l), by have := s.isLt; omega⟩ b : ℝ) *
            (betaRight n (n - l) l (by omega) (by omega) (μStarCt n μ σ) b +
              betaRight n (n - l) l (by omega) (by omega) (μStarCt n μ σ) (Fin.rev b))
      else σ s := by
  have heq : applyWordCt n μ (jChainCtRight n l hl) σ =
      signedPermUpdateCtRight n (n - l) l (by omega) (by omega) μ σ Fin.revPerm := by
    rw [signedPermUpdateCtRight_eq_comp_rev,
      ← applyWordCt_jChainCtLeft_eq_signedPermUpdateCtLeft hn hl,
      applyWordCt_comp_rev, jChainCtLeft_map_rev]; ext k; simp
  rw [heq, signedPermUpdateCtRight_apply]; split_ifs with hs
  · rw [sum_invCartanA_mul_add_rev (betaRight n (n - l) l (by omega) (by omega) (μStarCt n μ σ))
      ⟨s.val - (n - l), by have := s.isLt; omega⟩]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_rev]
  · rfl

/-- Explicit parameter evaluation of the right-boundary $J$-chain `jChainCtRight n l hl` for
`n - l ≤ s`. -/
theorem applyWordCt_jChainCtRight_explicit {n l : ℕ} (hn : 2 ≤ n) (hl : l < n)
    (μ σ : Fin (n + 1) → ℝ) {s : Fin (n + 1)} (hs : n - l ≤ s.val) :
    applyWordCt n μ (jChainCtRight n l hl) σ s =
      4 * ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ n - l ≤ q.val ∧ q.val ≤ s.val),
            ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ q.val ≤ t.val), μ t -
        2 * ((s.val - (n - l) + 1 : ℕ) : ℝ) * μ ⟨n, Nat.lt_succ_self n⟩ - σ s +
        2 * σ ⟨n - l - 1, by omega⟩ := by
  have hs_lt := s.isLt
  have h0 := congrFun (applyWordCt_comp_rev n μ σ (jChainCtLeft n l hl)) (Fin.rev s)
  rw [jChainCtLeft_map_rev] at h0; simp only [Function.comp_apply, Fin.rev_rev] at h0
  rw [← h0, applyWordCt_jChainCtLeft_explicit hn hl (μ ∘ Fin.rev) (σ ∘ Fin.rev)
    (by rw [Fin.val_rev]; omega)]; simp only [Function.comp_apply, Fin.rev_rev]
  have hsum : ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ (Fin.rev s).val ≤ q.val ∧ q.val ≤ l),
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ t.val ≤ q.val), μ (Fin.rev t) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ n - l ≤ q.val ∧ q.val ≤ s.val),
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ q.val ≤ t.val), μ t := by
    have hinner (q : Fin (n + 1)) :
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ t.val ≤ q.val), μ (Fin.rev t) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ (Fin.rev q).val ≤ t.val), μ t :=
      sum_filter_rev μ (fun t ↦ by simp only [Fin.val_rev]; have := t.isLt; have := q.isLt; omega)
    simp_rw [hinner]
    exact sum_filter_rev
      (fun q ↦ ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) ↦ q.val ≤ t.val), μ t)
      (fun q ↦ by simp only [Fin.val_rev]; have := q.isLt; omega)
  rw [show Fin.rev (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ by fin_index,
    show Fin.rev (⟨l + 1, by omega⟩ : Fin (n + 1)) = ⟨n - l - 1, by omega⟩ by fin_index,
    show l + 1 - (Fin.rev s).val = s.val - (n - l) + 1 by fin_index, hsum]

/-! ### Section 5: Interior Type-$\mathbf{A}$ Block Permutation Action and $J$-Chains -/

/-- Interior type-$\mathbf{A}$ block permutation update on a consecutive block
`{j, …, j + l}` (`j + l < n`) for `f : Equiv.Perm (Fin (l + 2))`. -/
noncomputable def permBlockUpdateCtInterior (n j l : ℕ) (hjl : j + l < n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (l + 2))) (s : Fin (n + 1)) : ℝ :=
  if j ≤ s.val ∧ s.val ≤ j + l then
    σ s + 2 * ∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ s.val - j),
      ((∑ r ∈ Finset.univ.filter (fun r : Fin (l + 1) ↦ r.val < (f q).val),
          μStarCt n μ σ ⟨j + r.val, by omega⟩) -
       (∑ r ∈ Finset.univ.filter (fun r : Fin (l + 1) ↦ r.val < q.val),
          μStarCt n μ σ ⟨j + r.val, by omega⟩)) else σ s

theorem permBlockUpdateCtInterior_def (n j l : ℕ) (hjl : j + l < n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (l + 2))) :
    permBlockUpdateCtInterior n j l hjl μ σ f = fun s ↦ if j ≤ s.val ∧ s.val ≤ j + l then
      σ s + 2 * ∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ s.val - j),
        ((∑ r ∈ Finset.univ.filter (fun r : Fin (l + 1) ↦ r.val < (f q).val),
            μStarCt n μ σ ⟨j + r.val, by omega⟩) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin (l + 1) ↦ r.val < q.val),
            μStarCt n μ σ ⟨j + r.val, by omega⟩)) else σ s := rfl

@[simp, grind =] theorem permBlockUpdateCtInterior_apply (n j l : ℕ) (hjl : j + l < n)
    (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (l + 2))) (s : Fin (n + 1)) :
    permBlockUpdateCtInterior n j l hjl μ σ f s = if j ≤ s.val ∧ s.val ≤ j + l then
      σ s + 2 * ∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ s.val - j),
        ((∑ r ∈ Finset.univ.filter (fun r : Fin (l + 1) ↦ r.val < (f q).val),
            μStarCt n μ σ ⟨j + r.val, by omega⟩) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin (l + 1) ↦ r.val < q.val),
            μStarCt n μ σ ⟨j + r.val, by omega⟩)) else σ s := rfl

@[simp] theorem permBlockUpdateCtInterior_one (n j l : ℕ) (hjl : j + l < n)
    (μ σ : Fin (n + 1) → ℝ) : permBlockUpdateCtInterior n j l hjl μ σ 1 = σ := by
  ext s; rw [permBlockUpdateCtInterior_apply]; split_ifs
  · rw [Finset.sum_eq_zero fun q _ ↦ sub_self _, mul_zero, add_zero]
  · rfl

/-- Right-multiplying by an adjacent transposition `adjSwap (l + 1) idx` in
`permBlockUpdateCtInterior` equals applying `reflCt n μ (j + idx)` when `1 ≤ j` and `j + l < n`. -/
theorem permBlockUpdateCtInterior_mul_adjSwap {n j l : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hjl : j + l < n) (μ σ : Fin (n + 1) → ℝ) (f : Equiv.Perm (Fin (l + 2)))
    (idx : Fin (l + 1)) : permBlockUpdateCtInterior n j l hjl μ σ (f * adjSwap (l + 1) idx) =
      reflCt n μ ⟨j + idx.val, by omega⟩ (permBlockUpdateCtInterior n j l hjl μ σ f) := by
  have hidx := idx.isLt
  let b : Fin (l + 1) → ℝ := fun r ↦ μStarCt n μ σ ⟨j + r.val, by omega⟩; let A := prefixSum b
  let Δ (m : ℕ) := ∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ m),
    (A (f q).val - A q.val)
  have hΔ_top : Δ (l + 1) = 0 := by
    dsimp only [Δ]
    rw [show (Finset.univ.filter fun q : Fin (l + 2) ↦ q.val ≤ l + 1) = Finset.univ by
        ext q; simp; have := q.isLt; omega,
      Finset.sum_sub_distrib, Equiv.sum_comp f (fun q ↦ A q.val), sub_self]
  have hΔ_step (m : ℕ) (hm : m < l + 2) :
      Δ m = (if m = 0 then 0 else Δ (m - 1)) + (A (f ⟨m, hm⟩).val - A m) :=
    delta_step (fun q : Fin (l + 2) ↦ A (f q).val - A q.val) m hm
  have hτ (g : Equiv.Perm (Fin (l + 2))) (s : Fin (n + 1)) :
      permBlockUpdateCtInterior n j l hjl μ σ g s = if j ≤ s.val ∧ s.val ≤ j + l then
        σ s + 2 * ∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ s.val - j),
          (A (g q).val - A q.val) else σ s := rfl
  have hcomp {k : ℕ} (hk : k < l + 1) :
      ∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ k),
          A (f (adjSwap (l + 1) idx q)).val =
        (∑ q ∈ Finset.univ.filter (fun q : Fin (l + 2) ↦ q.val ≤ k), A (f q).val) +
          if k = idx.val then A (f idx.succ).val - A (f idx.castSucc).val else 0 :=
    sum_filter_le_comp_perm (fun q ↦ A (f q).val) (adjSwap (l + 1) idx)
      (adjSwap_mul_self (l + 1) idx) (by omega)
      (fun q hq ↦ by rw [adjSwap_def, Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)])
      (adjSwap_apply_castSucc (l + 1) idx)
      (fun hne q hq ↦ by rw [adjSwap_def, Equiv.swap_apply_def]; fin_index)
  ext s; by_cases hs : s = ⟨j + idx.val, by omega⟩
  · subst hs; have hsin : j ≤ (⟨j + idx.val, by omega⟩ : Fin (n + 1)).val ∧
        (⟨j + idx.val, by omega⟩ : Fin (n + 1)).val ≤ j + l := by dsimp; omega
    have hlhs : permBlockUpdateCtInterior n j l hjl μ σ (f * adjSwap (l + 1) idx)
        ⟨j + idx.val, by omega⟩ =
        permBlockUpdateCtInterior n j l hjl μ σ f ⟨j + idx.val, by omega⟩ +
          2 * (A (f idx.succ).val - A (f idx.castSucc).val) := by
      rw [hτ, ite_eq_left hsin, hτ, ite_eq_left hsin,
        show (⟨j + idx.val, by omega⟩ : Fin (n + 1)).val - j = idx.val by dsimp; omega,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp_rw [Equiv.Perm.mul_apply]; rw [hcomp hidx, ite_eq_left rfl]; ring
    rw [hlhs, reflCt_apply_mid hn μ _ (by dsimp; omega) (by dsimp; omega)]
    have hμs := μStarCt_apply_mid hn μ σ (s := ⟨j + idx.val, by omega⟩)
      (by dsimp; omega) (by dsimp; omega)
    have hA_step : A (idx.val + 1) - A idx.val = μStarCt n μ σ ⟨j + idx.val, by omega⟩ := by
      dsimp only [A]; rw [prefixSum_succ b hidx]; dsimp only [b]; ring
    have hτ0 : permBlockUpdateCtInterior n j l hjl μ σ f ⟨j + idx.val, by omega⟩ =
        σ ⟨j + idx.val, by omega⟩ + 2 * Δ idx.val := by
      rw [hτ, ite_eq_left hsin, show (⟨j + idx.val, by omega⟩ : Fin (n + 1)).val - j = idx.val by
        dsimp; omega]
    have hτ_prev : permBlockUpdateCtInterior n j l hjl μ σ f ⟨j + idx.val - 1, by omega⟩ =
        σ ⟨j + idx.val - 1, by omega⟩ + 2 * (if idx.val = 0 then 0 else Δ (idx.val - 1)) := by
      rw [hτ]; by_cases hidx0 : idx.val = 0
      · rw [ite_eq_right (by dsimp; omega), ite_eq_left hidx0]; ring
      · rw [ite_eq_left (by dsimp; omega), ite_eq_right hidx0,
          show (⟨j + idx.val - 1, by omega⟩ : Fin (n + 1)).val - j = idx.val - 1 by dsimp; omega]
    have hτ_next : permBlockUpdateCtInterior n j l hjl μ σ f ⟨j + idx.val + 1, by omega⟩ =
        σ ⟨j + idx.val + 1, by omega⟩ + 2 * Δ (idx.val + 1) := by
      rw [hτ]; by_cases htop : idx.val = l
      · have hΔ0 : Δ (idx.val + 1) = 0 := by rw [htop]; exact hΔ_top
        rw [ite_eq_right (by dsimp; omega), hΔ0]; ring
      · rw [ite_eq_left (by dsimp; omega),
          show (⟨j + idx.val + 1, by omega⟩ : Fin (n + 1)).val - j = idx.val + 1 by dsimp; omega]
    have hΔ1 := hΔ_step (idx.val + 1) (by omega)
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at hΔ1
    have hΔ0 := hΔ_step idx.val (by omega)
    rw [show (⟨idx.val, by omega⟩ : Fin (l + 2)) = idx.castSucc from rfl] at hΔ0
    rw [show (⟨idx.val + 1, by omega⟩ : Fin (l + 2)) = idx.succ from rfl] at hΔ1
    dsimp only at hμs hτ0 hτ_prev hτ_next ⊢; rw [hτ0, hτ_prev, hτ_next]; linarith
  · rw [reflCt_apply_ne n μ hs]; by_cases hsin : j ≤ s.val ∧ s.val ≤ j + l
    · rw [hτ, ite_eq_left hsin, hτ, ite_eq_left hsin, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      simp_rw [Equiv.Perm.mul_apply]
      rw [hcomp (by omega), ite_eq_right (by fin_index), add_zero]
    · rw [hτ, ite_eq_right hsin, hτ, ite_eq_right hsin]

/-- Interior block permutation orbit closure: if `σ ∈ orbitCt n μ`, then
`permBlockUpdateCtInterior n j l hjl μ σ f ∈ orbitCt n μ` for every
`f : Equiv.Perm (Fin (l + 2))`. -/
theorem permBlockUpdateCtInterior_mem_orbitCt {n j l : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hjl : j + l < n) {μ σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitCt n μ)
    (f : Equiv.Perm (Fin (l + 2))) : permBlockUpdateCtInterior n j l hjl μ σ f ∈ orbitCt n μ :=
  perm_induction_adjSwap (P := fun g ↦ permBlockUpdateCtInterior n j l hjl μ σ g ∈ orbitCt n μ)
    (by simpa using hσ) (fun g idx ih ↦ by
      rw [permBlockUpdateCtInterior_mul_adjSwap hn hj hjl μ σ g idx]
      exact reflCt_mem_orbitCt ih _) f

/-- Interior type-$\mathbf{A}$ $J$-chain word on a strictly interior consecutive block
`{j, …, j + l}` (`j + l < n`), defined recursively on `l` to realize `Fin.revPerm` in
`permBlockUpdateCtInterior`. -/
def jChainCtInterior (n j : ℕ) : (l : ℕ) → (hjl : j + l < n) → List (Fin (n + 1))
  | 0, hjl => [⟨j, by omega⟩]
  | l + 1, hjl => jChainCtInterior n j l (by omega) ++
      (List.finRange (l + 2)).reverse.map fun idx ↦ ⟨j + idx.val, by omega⟩

/-- Base case (`l = 0`) of `AffineWeyl.jChainCtInterior`. -/
@[simp] theorem jChainCtInterior_zero (n j : ℕ) (hj : j < n) :
    jChainCtInterior n j 0 hj = [⟨j, by omega⟩] := rfl

/-- Recursive step (`l + 1`) of `AffineWeyl.jChainCtInterior`. -/
@[simp] theorem jChainCtInterior_succ (n j l : ℕ) (hjl : j + (l + 1) < n) :
    jChainCtInterior n j (l + 1) hjl = jChainCtInterior n j l (by omega) ++
      (List.finRange (l + 2)).reverse.map fun idx ↦ ⟨j + idx.val, by omega⟩ := rfl

/-- Every generator in `jChainCtInterior n j l hjl` lies in `consecutiveFinset n j l`. -/
theorem mem_consecutiveFinset_of_mem_jChainCtInterior {n j : ℕ} :
    ∀ {l : ℕ} (hjl : j + l < n) {i : Fin (n + 1)},
      i ∈ jChainCtInterior n j l hjl → i ∈ consecutiveFinset n j l
  | 0, _, i, hi => by
    rw [jChainCtInterior_zero, List.mem_singleton] at hi; subst hi
    rw [mem_consecutiveFinset]; dsimp; omega
  | l + 1, hjl, i, hi => by
    rw [jChainCtInterior_succ, List.mem_append] at hi; rcases hi with hi | hi
    · have hprev := mem_consecutiveFinset_of_mem_jChainCtInterior (by omega) hi
      rw [mem_consecutiveFinset] at hprev ⊢; omega
    · rw [List.mem_map] at hi; rcases hi with ⟨idx, _, rfl⟩
      rw [mem_consecutiveFinset]; have := idx.isLt; dsimp; omega

private lemma prod_map_castSucc_adjSwap {m : ℕ} (L : List (Fin m)) (y : Fin (m + 2)) :
    ((L.map Fin.castSucc).map (adjSwap (m + 1))).prod y =
      if hy : y.val < m + 1 then ((L.map (adjSwap m)).prod ⟨y.val, hy⟩).castSucc
      else Fin.last (m + 1) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> [rfl; fin_index]
  | cons i L ihL =>
    rw [List.map_cons, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ihL]
    split_ifs with hy
    · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, adjSwap_def, adjSwap_def,
        Equiv.swap_apply_def, Equiv.swap_apply_def]
      fin_index
    · rw [adjSwap_def, Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)]

private lemma prod_finRange_adjSwap_val : ∀ (m : ℕ) (x : Fin (m + 1)),
    (((List.finRange m).map (adjSwap m)).prod x).val = if x.val = m then 0 else x.val + 1
  | 0, x => by simp [Fin.eq_zero x]
  | m + 1, x => by
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Equiv.Perm.mul_apply, adjSwap_def, Equiv.swap_apply_def]
    by_cases hx1 : x = (Fin.last m).castSucc
    · subst hx1; rw [ite_eq_left rfl, prod_map_castSucc_adjSwap,
        dite_eq_right (by fin_index)]; fin_index
    · rw [ite_eq_right hx1]; by_cases hx2 : x = (Fin.last m).succ
      · subst hx2; rw [ite_eq_left rfl, prod_map_castSucc_adjSwap,
          dite_eq_left (by fin_index), Fin.val_castSucc, prod_finRange_adjSwap_val]; fin_index
      · have hlt : x.val < m + 1 := by fin_index
        rw [ite_eq_right hx2, prod_map_castSucc_adjSwap, dite_eq_left hlt, Fin.val_castSucc,
          prod_finRange_adjSwap_val m ⟨x.val, hlt⟩]
        fin_index

private lemma jChainCtInterior_eq_map (n j : ℕ) :
    ∀ (l : ℕ) (hjl : j + l < n), ∃ W : List (Fin (l + 1)),
      jChainCtInterior n j l hjl = W.map (fun idx ↦ ⟨j + idx.val, by omega⟩) ∧
        (W.reverse.map (adjSwap (l + 1))).prod = Fin.revPerm
  | 0, _ => ⟨[0], by simp [jChainCtInterior_zero], by
      ext x; have hx := prod_finRange_adjSwap_val 1 x
      simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_singleton,
        List.prod_singleton, List.reverse_singleton] at hx ⊢
      rw [hx, Fin.revPerm_apply, Fin.val_rev]; have := x.isLt; split_ifs <;> omega⟩
  | l + 1, _ => by
    obtain ⟨W, hW_eq, hW_prod⟩ := jChainCtInterior_eq_map n j l (by omega)
    refine ⟨W.map Fin.castSucc ++ (List.finRange (l + 2)).reverse, ?_, ?_⟩
    · rw [jChainCtInterior_succ, hW_eq, List.map_append, List.map_map]; rfl
    · rw [List.reverse_append, List.reverse_reverse, ← List.map_reverse, List.map_append,
        List.prod_append]
      ext x; rw [Equiv.Perm.mul_apply, prod_map_castSucc_adjSwap, hW_prod,
        prod_finRange_adjSwap_val (l + 2)]
      fin_index [Fin.revPerm_apply]

/-- Exact `AlgebraicGeometry.invCartanA` evaluation of the interior $J$-chain
`jChainCtInterior n j l hjl` (including singleton interior blocks `l = 0`). -/
theorem applyWordCt_jChainCtInterior {n j l : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjl : j + l < n)
    (μ σ : Fin (n + 1) → ℝ) (s : Fin (n + 1)) :
    applyWordCt n μ (jChainCtInterior n j l hjl) σ s =
      if hs : j ≤ s.val ∧ s.val ≤ j + l then
        σ s + 2 * ∑ b : Fin (l + 1),
          (AlgebraicGeometry.invCartanA (l + 1) ⟨s.val - j, by omega⟩ b : ℝ) *
            (μStarCt n μ σ ⟨j + b.val, by omega⟩ + μStarCt n μ σ ⟨j + l - b.val, by omega⟩)
      else σ s := by
  have heq : applyWordCt n μ (jChainCtInterior n j l hjl) σ =
      permBlockUpdateCtInterior n j l hjl μ σ Fin.revPerm := by
    obtain ⟨W, hW_eq, hW_prod⟩ := jChainCtInterior_eq_map n j l hjl
    have hgen (L : List (Fin (l + 1))) (g : Equiv.Perm (Fin (l + 2))) :
        applyWordCt n μ (L.map fun idx ↦ ⟨j + idx.val, by omega⟩)
            (permBlockUpdateCtInterior n j l hjl μ σ g) =
          permBlockUpdateCtInterior n j l hjl μ σ (g * (L.reverse.map (adjSwap (l + 1))).prod) := by
      induction L with
      | nil => simp
      | cons idx L ih =>
        rw [List.map_cons, applyWordCt_cons, ih, List.reverse_cons, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc]
        exact (permBlockUpdateCtInterior_mul_adjSwap hn hj hjl μ σ _ idx).symm
    have h := hgen W 1; rw [permBlockUpdateCtInterior_one, one_mul, hW_prod] at h; rwa [hW_eq]
  rw [heq, permBlockUpdateCtInterior_apply]; split_ifs with hs
  · have hinv := sum_invCartanA_mul_add_rev
      (fun r : Fin (l + 1) ↦ μStarCt n μ σ ⟨j + r.val, by omega⟩) ⟨s.val - j, by omega⟩
    congr 2; refine (Finset.sum_congr rfl fun q _ ↦ by simp [Fin.val_rev]).trans hinv.symm |>.trans
      (Finset.sum_congr rfl fun b _ ↦ ?_)
    congr 2; exact congrArg (μStarCt n μ σ) (by fin_index)
  · rfl

/-- Singleton block evaluation for any index `j : Fin (n + 1)` (including `j = 0` and
`j = Fin.last n`): `applyWordCt n μ [j] σ s = if s = j then σ j + 2 * μStarCt n μ σ j else σ s`. -/
theorem applyWordCt_singleton_eq_μStarCt (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (j s : Fin (n + 1)) :
    applyWordCt n μ [j] σ s = if s = j then σ j + 2 * μStarCt n μ σ j else σ s := by
  rw [applyWordCt_singleton]; split_ifs with h
  · subst h; rw [reflCt_apply_self, μStarCt_apply]; ring
  · exact reflCt_apply_ne n μ h σ

/-! ### Section 6: Linear-Separation Commutation and Block Independence -/

/-- Any coordinate outside the letters of `w` is fixed by `applyWordCt n μ w`. -/
theorem applyWordCt_apply_of_notMem (n : ℕ) (μ σ : Fin (n + 1) → ℝ) {w : List (Fin (n + 1))}
    {s : Fin (n + 1)} (hs : s ∉ w) : applyWordCt n μ w σ s = σ s := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.mem_cons, not_or] at hs; rw [applyWordCt_cons, reflCt_apply_ne n μ hs.1, ih hs.2]

/-- A reflection `reflCt n μ i` leaves `μStarCt n μ σ s` unchanged whenever `|i - s| > 1`. -/
theorem μStarCt_reflCt_of_sep (n : ℕ) (μ σ : Fin (n + 1) → ℝ) {i s : Fin (n + 1)}
    (hne : i ≠ s) (h1 : i.val + 1 ≠ s.val) (h2 : s.val + 1 ≠ i.val) :
    μStarCt n μ (reflCt n μ i σ) s = μStarCt n μ σ s := by
  simp only [μStarCt_apply]; congr 2; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hti : t = i
  · subst hti; simp only [show affineCartanCt n s t = 0 by
      simp only [affineCartanCt_apply, Fin.ext_iff]; split_ifs <;> first | rfl | (exfalso; omega),
      Int.cast_zero, zero_mul]
  · rw [reflCt_apply_ne n μ hti]

/-- Words supported on linearly separated blocks commute under `applyWordCt`. -/
theorem applyWordCt_comm_of_areLinearlySeparatedBlocks {n : ℕ} (hn : 2 ≤ n)
    (μ σ : Fin (n + 1) → ℝ) {A B : Finset (Fin (n + 1))}
    (hsep : AreLinearlySeparatedBlocks A B) {w₁ w₂ : List (Fin (n + 1))}
    (hw₁ : ∀ i ∈ w₁, i ∈ A) (hw₂ : ∀ j ∈ w₂, j ∈ B) :
    applyWordCt n μ (w₁ ++ w₂) σ = applyWordCt n μ (w₂ ++ w₁) σ := by
  have hstep (w : List (Fin (n + 1))) : (∀ i ∈ w, i ∈ A) → ∀ j ∈ B, ∀ τ,
      applyWordCt n μ w (reflCt n μ j τ) = reflCt n μ j (applyWordCt n μ w τ) := by
    induction w with
    | nil => intro _ _ _ _; rfl
    | cons i w ih =>
      intro hw j hj τ; obtain ⟨hne, h1, h2⟩ := hsep i (hw i (List.mem_cons_self ..)) j hj
      have hcomm := congrArg (fun p : Equiv.Perm (Fin (n + 1) → ℝ) ↦ p (applyWordCt n μ w τ))
        (reflCt_comm hn μ (i := i) (j := j) (by fin_index))
      simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hcomm
      rw [applyWordCt_cons, ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)) j hj τ, hcomm,
        applyWordCt_cons]
  rw [applyWordCt_append, applyWordCt_append]; induction w₂ with
  | nil => rfl
  | cons j w₂ ih => rw [applyWordCt_cons, hstep w₁ hw₁ j (hw₂ j (List.mem_cons_self ..)),
      ih (fun x hx ↦ hw₂ x (List.mem_cons_of_mem _ hx)), applyWordCt_cons]

/-- On coordinates in `A`, `applyWordCt n μ (w₁ ++ w₂)` agrees with `applyWordCt n μ w₁` when `w₁`
and `w₂` are supported on linearly separated blocks `A` and `B`. -/
theorem applyWordCt_append_apply_left_of_sep {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    {A B : Finset (Fin (n + 1))} (hsep : AreLinearlySeparatedBlocks A B)
    {w₁ w₂ : List (Fin (n + 1))} (hw₁ : ∀ i ∈ w₁, i ∈ A) (hw₂ : ∀ j ∈ w₂, j ∈ B)
    {s : Fin (n + 1)} (hs : s ∈ A) :
    applyWordCt n μ (w₁ ++ w₂) σ s = applyWordCt n μ w₁ σ s := by
  rw [applyWordCt_comm_of_areLinearlySeparatedBlocks hn μ σ hsep hw₁ hw₂, applyWordCt_append]
  exact applyWordCt_apply_of_notMem n μ _ fun hm ↦ (hsep s hs s (hw₂ s hm)).1 rfl

/-- On coordinates in `B`, `applyWordCt n μ (w₁ ++ w₂)` agrees with `applyWordCt n μ w₂` when `w₁`
and `w₂` are supported on linearly separated blocks `A` and `B`. -/
theorem applyWordCt_append_apply_right_of_sep {n : ℕ} (μ σ : Fin (n + 1) → ℝ)
    {A B : Finset (Fin (n + 1))} (hsep : AreLinearlySeparatedBlocks A B)
    {w₁ w₂ : List (Fin (n + 1))} (hw₁ : ∀ i ∈ w₁, i ∈ A) {s : Fin (n + 1)} (hs : s ∈ B) :
    applyWordCt n μ (w₁ ++ w₂) σ s = applyWordCt n μ w₂ σ s := by
  rw [applyWordCt_append]
  exact applyWordCt_apply_of_notMem n μ _ fun hm ↦ (hsep s (hw₁ s hm) s hs).1 rfl

/-! ### Section 7: Non-Vacuity `[Nontrivial]` Witnesses -/

/-- Explicit evaluation witness for `jChainCtLeft 3 1` on `Fin 4 → ℝ` with `μ = ![1, 1, 1, 1]` and
`σ = 0`, producing `![8, 6, 0, 0] ∈ orbitCt 3 μ`. -/
theorem exists_jChainCtLeft_witness :
    ∃ (μ : Fin 4 → ℝ), applyWordCt 3 μ (jChainCtLeft 3 1 (by decide)) 0 = ![8, 6, 0, 0] ∧
      applyWordCt 3 μ (jChainCtLeft 3 1 (by decide)) 0 ≠ 0 ∧
      applyWordCt 3 μ (jChainCtLeft 3 1 (by decide)) 0 ∈ orbitCt 3 μ := by
  let μ : Fin 4 → ℝ := ![1, 1, 1, 1]
  have heq : applyWordCt 3 μ (jChainCtLeft 3 1 (by decide)) 0 = ![8, 6, 0, 0] := by
    ext s; fin_cases s <;> dsimp only
    · rw [applyWordCt_jChainCtLeft_explicit (by decide) (by decide) μ 0 (by decide),
        show (Finset.univ.filter fun q : Fin 4 ↦ 0 ≤ q.val ∧ q.val ≤ 1) = {0, 1} by decide,
        Finset.sum_pair (by decide), Fin.val_zero, Fin.val_one,
        show (Finset.univ.filter fun t : Fin 4 ↦ t.val ≤ 0) = {0} by decide,
        show (Finset.univ.filter fun t : Fin 4 ↦ t.val ≤ 1) = {0, 1} by decide]; norm_num [μ]
    · rw [applyWordCt_jChainCtLeft_explicit (by decide) (by decide) μ 0 (by decide),
        show (Finset.univ.filter fun q : Fin 4 ↦ 1 ≤ q.val ∧ q.val ≤ 1) = {1} by decide,
        Finset.sum_singleton, Fin.val_one,
        show (Finset.univ.filter fun t : Fin 4 ↦ t.val ≤ 1) = {0, 1} by decide]; norm_num [μ]
    · rw [applyWordCt_jChainCtLeft (by decide) (by decide) μ 0]; simp
    · rw [applyWordCt_jChainCtLeft (by decide) (by decide) μ 0]; simp
  refine ⟨μ, heq, ?_, applyWordCt_mem_orbitCt (zero_mem_orbitCt 3 μ) _⟩
  rw [heq]; intro h; have h0 := congrFun h 0; norm_num at h0

/-- Explicit nontrivial witness for `signedPermUpdateCtLeft 3 1` on `Fin 4 → ℝ` with
`f = simpleSignedPermC 1 0 ∈ signedPermC 1`. -/
theorem exists_signedPermUpdateCtLeft_witness :
    ∃ (μ : Fin 4 → ℝ) (f : Equiv.Perm (Fin 4)), f ∈ signedPermC 1 ∧
      signedPermUpdateCtLeft 3 1 (by decide) μ 0 f ≠ 0 ∧
      signedPermUpdateCtLeft 3 1 (by decide) μ 0 f ∈ orbitCt 3 μ := by
  let μ : Fin 4 → ℝ := ![1, 1, 1, 1]
  refine ⟨μ, simpleSignedPermC 1 0, simpleSignedPermC_mem 1 0, ?_,
    signedPermUpdateCtLeft_mem_orbitCt (by decide) (by decide) (zero_mem_orbitCt 3 μ)
      (simpleSignedPermC_mem 1 0)⟩
  have hstep := signedPermUpdateCtLeft_mul_simpleSignedPermC (by decide : 2 ≤ 3) (by decide : 1 < 3)
    μ 0 (one_mem (signedPermC 1)) 0
  rw [one_mul, signedPermUpdateCtLeft_one] at hstep; rw [hstep]; intro h
  have h1 := congrFun h 1
  rw [show (⟨1 - (0 : Fin 2).val, by omega⟩ : Fin 4) = 1 from rfl, reflCt_apply_self] at h1
  norm_num [μ] at h1

end AffineWeyl
