module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyGraph

/-!
# Symmetric Interval Exchange Transformations and Involution Symmetry

Develops combinatorial and dynamical properties of symmetric interval exchange transformations
whose combinatorial datum is the order-reversing permutation `Fin.revPerm` on `Fin d`.

## Main declarations

* `Dynamics.revPermPair`: canonical symmetric permutation pair `(id, Fin.revPerm)` on `Fin d`.
* `Dynamics.isIrreduciblePermPair_revPermPair`, `Dynamics.rvPathPerm_revPermPair_replicate_false`,
  `Dynamics.rvPathPerm_revPermPair_replicate_true`,
  `Dynamics.rvPathMat_revPermPair_replicate_false`,
  `Dynamics.rvPathMat_revPermPair_replicate_false_mul`,
  `Dynamics.rvPathMat_revPermPair_replicate_true`: irreducibility, simple Rauzy–Veech loops, and
  explicit cocycle matrices at `revPermPair d`.
* `Dynamics.symFlip`, `Dynamics.ietSymmetricPoints`: spatial reflection `x ↦ L - x` and the
  `d + 1` symmetric points `{L / 2} ∪ {mid(I_i) | i : Fin d}`.
* `Dynamics.ietMap_swap_symFlip_revPermPair`, `Dynamics.ietMap_symFlip_revPermPair`,
  `Dynamics.iterate_swap_half_eq_symFlip_iterate`,
  `Dynamics.iterate_succ_midpoint_eq_symFlip_iterate_swap`: spatial-reflection conjugacies and
  symmetric orbit pairings around `L / 2` and subinterval midpoints.
* `Dynamics.rvRightEndStep`, `Dynamics.rvRightEndOwner`,
  `Dynamics.rvRightEndOwner_mem_pair`,
  `Dynamics.rvRightEndOwner_append_replicate_true`: tracking the Rokhlin tower owning the right
  endpoint of the ambient interval across the hyperelliptic Rauzy class of `revPermPair d`.
-/

@[expose] public section

open Function Set
open scoped BigOperators Matrix

namespace Dynamics

section SymmetricPermutationPair

/-- Canonical symmetric permutation pair `(id, Fin.revPerm)` on `Fin d`. -/
def revPermPair (d : ℕ) : PermPair (Fin d) :=
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  ⟨e, (Fin.revPerm (n := d)).trans e⟩

lemma revPermPair_def (d : ℕ) :
    revPermPair d =
      let e : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
      ⟨e, (Fin.revPerm (n := d)).trans e⟩ := rfl

@[simp, grind =] lemma revPermPair_top_val (d : ℕ) (i : Fin d) :
    ((revPermPair d).top i : ℕ) = i := rfl

@[simp, grind =] lemma revPermPair_bot_val (d : ℕ) (i : Fin d) :
    ((revPermPair d).bot i : ℕ) = d - 1 - (i : ℕ) := by
  simp only [revPermPair, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply,
    Fin.val_rev]
  omega

lemma topRightLabel_revPermPair {d : ℕ} [NeZero d] :
    topRightLabel (revPermPair d) = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := by
  apply (revPermPair d).top.injective
  apply Fin.ext
  rw [coe_top_topRightLabel]
  simp [Fintype.card_fin]

lemma botRightLabel_revPermPair {d : ℕ} [NeZero d] :
    botRightLabel (revPermPair d) = 0 := by
  apply (revPermPair d).bot.injective
  apply Fin.ext
  rw [coe_bot_botRightLabel]
  simp only [Fintype.card_fin, revPermPair_bot_val, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Nat.sub_zero]

/-- Reversing `d ≥ 2` intervals gives an irreducible permutation pair. -/
theorem isIrreduciblePermPair_revPermPair {d : ℕ} (hd : 2 ≤ d) :
    IsIrreduciblePermPair (revPermPair d) := by
  rw [isIrreduciblePermPair_iff]
  intro k hk1 hkd heq
  simp only [Fintype.card_fin] at hkd
  have hmem := Set.ext_iff.mp heq ⟨0, by omega⟩
  simp only [Set.mem_ofPred_eq, revPermPair_top_val, revPermPair_bot_val] at hmem
  have hlt : d - 1 - 0 < k := hmem.mp (by omega)
  omega

/-- Repeating `false` (`Type 0`) `d - 1` times at `revPermPair d` returns to `revPermPair d`. -/
theorem rvPathPerm_revPermPair_replicate_false {d : ℕ} [NeZero d] :
    fvPathPerm (List.replicate (d - 1) false) (revPermPair d) = revPermPair d := by
  have h := rvPathPerm_replicate_false (revPermPair d)
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have htop : (topRightLabel (revPermPair d)).val = d - 1 := by
    rw [topRightLabel_revPermPair]
  have hbot_top : ((revPermPair d).bot (topRightLabel (revPermPair d)) : ℕ) = 0 := by
    rw [revPermPair_bot_val, htop]; omega
  have hr : Fintype.card (Fin d) - 1 -
      ((revPermPair d).bot (topRightLabel (revPermPair d)) : ℕ) = d - 1 := by
    rw [hbot_top, hcard]; omega
  rwa [hr] at h

/-- Repeating `true` (`Type 1`) `d - 1` times at `revPermPair d` returns to `revPermPair d`. -/
theorem rvPathPerm_revPermPair_replicate_true {d : ℕ} [NeZero d] :
    fvPathPerm (List.replicate (d - 1) true) (revPermPair d) = revPermPair d := by
  have h := rvPathPerm_replicate_true (revPermPair d)
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hbot : (botRightLabel (revPermPair d)).val = 0 := by
    rw [botRightLabel_revPermPair]; rfl
  have htop_bot : ((revPermPair d).top (botRightLabel (revPermPair d)) : ℕ) = 0 := by
    rw [revPermPair_top_val, hbot]
  have hs : Fintype.card (Fin d) - 1 -
      ((revPermPair d).top (botRightLabel (revPermPair d)) : ℕ) = d - 1 := by
    rw [htop_bot, hcard]; omega
  rwa [hs] at h

/-- Cocycle matrix of the `d - 1` Type-0 cycle at `revPermPair d`: identity plus ones in the last
row for columns `j < d - 1`. -/
theorem rvPathMat_revPermPair_replicate_false {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    fvPathMat (List.replicate (d - 1) false) (revPermPair d) =
      (1 : Matrix (Fin d) (Fin d) ℤ) + Matrix.of fun i j : Fin d ↦
        if (i : ℕ) = d - 1 ∧ (j : ℕ) < d - 1 then 1 else 0 := by
  have h := rvPathMat_replicate_false (isIrreduciblePermPair_revPermPair hd)
    (by simpa [Fintype.card_fin] using hd)
  dsimp only at h
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have htop : (topRightLabel (revPermPair d)).val = d - 1 := by
    rw [topRightLabel_revPermPair]
  have hbot_top : ((revPermPair d).bot (topRightLabel (revPermPair d)) : ℕ) = 0 := by
    rw [revPermPair_bot_val, htop]; omega
  have hr : Fintype.card (Fin d) - 1 -
      ((revPermPair d).bot (topRightLabel (revPermPair d)) : ℕ) = d - 1 := by
    rw [hbot_top, hcard]; omega
  rw [hr] at h
  rw [h]
  congr 1
  ext i j
  simp only [Matrix.of_apply, hbot_top, revPermPair_bot_val]
  have hi_eq : i = topRightLabel (revPermPair d) ↔ (i : ℕ) = d - 1 := by
    constructor
    · intro hi; subst hi; exact htop
    · intro hi
      apply Fin.ext
      rw [htop]
      exact hi
  by_cases h1 : (i : ℕ) = d - 1 <;> by_cases h2 : (j : ℕ) < d - 1 <;>
    simp [hi_eq, h1, h2]

/-- Cocycle matrix of `M` repetitions of the `d - 1` Type-0 cycle at `revPermPair d`. -/
theorem rvPathMat_revPermPair_replicate_false_mul {d : ℕ} [NeZero d] (hd : 2 ≤ d) (M : ℕ) :
    fvPathMat (List.replicate (M * (d - 1)) false) (revPermPair d) =
      (1 : Matrix (Fin d) (Fin d) ℤ) + Matrix.of fun i j : Fin d ↦
        if (i : ℕ) = d - 1 ∧ (j : ℕ) < d - 1 then (M : ℤ) else 0 := by
  induction M with
  | zero =>
    ext i j
    simp [fvPathMat_nil, Matrix.one_apply]
  | succ M ih =>
    have hsplit : (M + 1) * (d - 1) = M * (d - 1) + (d - 1) := Nat.succ_mul M (d - 1)
    have hpermM : fvPathPerm (List.replicate (M * (d - 1)) false) (revPermPair d) =
        revPermPair d := by
      clear ih hsplit
      induction M with
      | zero => simp
      | succ k ihk =>
        rw [Nat.succ_mul, List.replicate_add, fvPathPerm_append, ihk,
          rvPathPerm_revPermPair_replicate_false]
    rw [hsplit, List.replicate_add, fvPathMat_append, hpermM, ih,
      rvPathMat_revPermPair_replicate_false hd]
    let A : Matrix (Fin d) (Fin d) ℤ :=
      (1 : Matrix (Fin d) (Fin d) ℤ) + Matrix.of fun p q : Fin d ↦
        if (p : ℕ) = d - 1 ∧ (q : ℕ) < d - 1 then (M : ℤ) else 0
    let B : Matrix (Fin d) (Fin d) ℤ :=
      (1 : Matrix (Fin d) (Fin d) ℤ) + Matrix.of fun p q : Fin d ↦
        if (p : ℕ) = d - 1 ∧ (q : ℕ) < d - 1 then 1 else 0
    change A * B = _
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin d, A i k * B k j =
        (if i = j then 1 else 0) +
          if (i : ℕ) = d - 1 ∧ (j : ℕ) < d - 1 then (M : ℤ) + 1 else 0 := by
      let last : Fin d := ⟨d - 1, by omega⟩
      by_cases hjd : (j : ℕ) < d - 1
      · have hjne : j ≠ last := fun h ↦ by subst h; simp [last] at hjd
        have hjval : (j : ℕ) ≠ d - 1 := by omega
        rw [← Finset.sum_subset (Finset.subset_univ ({j, last} : Finset (Fin d)))]
        · rw [Finset.sum_pair hjne]
          have hlast : (last : ℕ) = d - 1 := rfl
          simp only [A, B, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, hjd, hlast,
            lt_irrefl, and_false, and_true, ↓reduceIte, add_zero]
          by_cases hi : i = last
          · subst hi
            simp [hjne.symm, hlast, hjval]
          · have hival : (i : ℕ) ≠ d - 1 := fun h ↦ hi (Fin.ext h)
            by_cases hij : i = j <;> simp [hij, hjne, hi, hival, hjval]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk1 : k ≠ j := hk.1
          have hk2 : (k : ℕ) ≠ d - 1 := fun h ↦ hk.2 (Fin.ext h)
          simp [A, B, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, hk1, hk2]
      · rw [Finset.sum_eq_single j]
        · simp [A, B, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, hjd]
        · intro k _ hkj
          simp [A, B, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, hkj, hjd]
        · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hsum]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Nat.cast_add, Nat.cast_one]

/-- Cocycle matrix of the `d - 1` Type-1 cycle at `revPermPair d`: identity plus ones in row `0`
 for columns `j > 0`. -/
theorem rvPathMat_revPermPair_replicate_true {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    fvPathMat (List.replicate (d - 1) true) (revPermPair d) =
      (1 : Matrix (Fin d) (Fin d) ℤ) + Matrix.of fun i j : Fin d ↦
        if i = 0 ∧ 0 < (j : ℕ) then 1 else 0 := by
  have hstep_gen : ∀ n ≤ d - 1,
      fvPathMat (List.replicate n true) (revPermPair d) =
        (1 : Matrix (Fin d) (Fin d) ℤ) + Matrix.of fun i j : Fin d ↦
          if i = 0 ∧ d - n ≤ (j : ℕ) then 1 else 0 := by
    intro n hn
    induction n with
    | zero =>
      ext i j
      rw [List.replicate_zero, fvPathMat_nil]
      have hj : (j : ℕ) < d := j.isLt
      have hnot : ¬ d ≤ (j : ℕ) := by omega
      simp [Matrix.one_apply, hnot]
    | succ n ih =>
      have hrep : List.replicate (n + 1) true = List.replicate n true ++ [true] := by
        simp [List.replicate_succ']
      rw [hrep, fvPathMat_append, ih (by omega)]
      have hstep : fvPathMat [true] (fvPathPerm (List.replicate n true) (revPermPair d)) =
          fvStepMat true (fvPathPerm (List.replicate n true) (revPermPair d)) := by
        ext i j
        rw [fvPathMat_cons, fvPathMat_nil, Matrix.mul_apply]
        simp [Matrix.one_apply]
      rw [hstep]
      have hperm_n := rvPathPerm_replicate_false_apply (revPermPair d).swap n
      have hmap_n : (List.replicate n false).map (!·) = List.replicate n true := by simp
      have hsw_n := rvPathPerm_swap (List.replicate n false) (revPermPair d).swap
      rw [PermPair.swap_swap, hmap_n] at hsw_n
      let zCard : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
      have htop_n : ∀ i : Fin d,
          ((fvPathPerm (List.replicate n true) (revPermPair d)).top i : ℕ) =
            (rvCycle zCard)^[n] ((revPermPair d).top i) := by
        intro i
        rw [hsw_n, PermPair.swap_top]
        have h0 : topRightLabel (revPermPair d).swap = 0 := by
          rw [topRightLabel_swap, botRightLabel_revPermPair]
        have hb0 : (revPermPair d).swap.bot (topRightLabel (revPermPair d).swap) = zCard := by
          apply Fin.ext
          rw [h0, PermPair.swap_bot, revPermPair_top_val]
          rfl
        have h1 := hperm_n.2 i
        rw [hb0] at h1
        rw [PermPair.swap_bot] at h1
        exact congrArg Fin.val h1
      have hbot_n : (fvPathPerm (List.replicate n true) (revPermPair d)).bot =
          (revPermPair d).bot := by
        rw [hsw_n, PermPair.swap_bot, hperm_n.1]; rfl
      have hwin : fvStepWinner true (fvPathPerm (List.replicate n true) (revPermPair d)) = 0 := by
        rw [fvStepWinner_true]
        apply (fvPathPerm (List.replicate n true) (revPermPair d)).bot.injective
        apply Fin.ext
        rw [coe_bot_botRightLabel, hbot_n, revPermPair_bot_val]
        simp only [Fintype.card_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero]
      set b := fvStepLoser true (fvPathPerm (List.replicate n true) (revPermPair d))
      have hb_val : (b : ℕ) = d - 1 - n := by
        have htop_b : ((fvPathPerm (List.replicate n true) (revPermPair d)).top b : ℕ) = d - 1 := by
          dsimp only [b]; rw [fvStepLoser_true, coe_top_topRightLabel]; simp [Fintype.card_fin]
        rw [htop_n, rvCycle_iterate_apply] at htop_b
        have hb_lt : (b : ℕ) < d := b.isLt
        have hz_val : (zCard : ℕ) = 0 := rfl
        have hcard_val : Fintype.card (Fin d) = d := Fintype.card_fin d
        simp only [hz_val, revPermPair_top_val, hcard_val, zero_add, Nat.sub_zero] at htop_b
        split_ifs at htop_b
        · omega
        · have hmod : ((b : ℕ) - 1 + n) % (d - 1) = d - 2 := by omega
          have hlt1 : (b : ℕ) - 1 < d - 1 := by omega
          have hlt2 : n < d - 1 := by omega
          by_cases hsum : (b : ℕ) - 1 + n < d - 1
          · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
          · have hsub : (b : ℕ) - 1 + n - (d - 1) < d - 1 := by omega
            have hm2 : (((b : ℕ) - 1 + n - (d - 1)) + (d - 1)) % (d - 1) =
                (b : ℕ) - 1 + n - (d - 1) := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
            have hsplit : (b : ℕ) - 1 + n = ((b : ℕ) - 1 + n - (d - 1)) + (d - 1) := by omega
            rw [← hsplit] at hm2
            rw [hm2] at hmod; omega
        · omega
      have hne0b : (0 : Fin d) ≠ b := fun h ↦ by
        have := congrArg Fin.val h; simp [hb_val] at this; omega
      let Mprev : Matrix (Fin d) (Fin d) ℤ :=
        (1 : Matrix (Fin d) (Fin d) ℤ) +
          Matrix.of fun p q : Fin d ↦ if p = 0 ∧ d - n ≤ (q : ℕ) then 1 else 0
      ext i j
      rw [Matrix.mul_apply, fvStepMat_def, hwin]
      have hsum : ∑ k : Fin d, Mprev i k * elemAddMat (0 : Fin d) b k j =
          Mprev i j + if j = b then Mprev i 0 else 0 := by
        by_cases hjb : j = b
        · subst hjb
          rw [← Finset.sum_subset (Finset.subset_univ ({b, (0 : Fin d)} : Finset (Fin d)))]
          · rw [Finset.sum_pair hne0b.symm]
            simp [elemAddMat_apply, hne0b, hne0b.symm]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [elemAddMat_apply, hk.1, hk.2]
        · rw [Finset.sum_eq_single j]
          · simp [elemAddMat_apply, hjb]
          · intro k _ hkj
            simp [elemAddMat_apply, hkj, hjb]
          · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum]
      simp only [Mprev, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
      have h0_val : ((0 : Fin d) : ℕ) = 0 := rfl
      split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all <;> omega
  have hfinal := hstep_gen (d - 1) le_rfl
  rw [hfinal]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have hj : (j : ℕ) < d := j.isLt
  by_cases hi0 : i = 0 <;> by_cases hj0 : 0 < (j : ℕ) <;> simp [hi0, hj0] <;> omega

end SymmetricPermutationPair

section SpatialReflectionAndInvolution

/-- Spatial reflection `x ↦ L - x` on `[0, L)`. -/
def symFlip (L x : ℝ) : ℝ := L - x

lemma symFlip_def (L x : ℝ) : symFlip L x = L - x := rfl

@[grind =] lemma symFlip_apply (L x : ℝ) : symFlip L x = L - x := rfl

@[simp, grind =] lemma symFlip_symFlip (L x : ℝ) : symFlip L (symFlip L x) = x := by
  simp [symFlip]

@[simp] lemma symFlip_half (L : ℝ) : symFlip L (L / 2) = L / 2 := by
  simp [symFlip]; ring

/-- The `d + 1` symmetric points `{L / 2} ∪ {mid(I_i) | i : Fin d}` of a symmetric IET with
lengths `ℓ : Fin d → ℝ`. -/
noncomputable def ietSymmetricPoints {d : ℕ} (ℓ : Fin d → ℝ) : Set ℝ :=
  {ietTotalLength ℓ / 2} ∪
    Set.range fun i : Fin d ↦ ietTopLeft (revPermPair d) ℓ i + ℓ i / 2

lemma mem_ietSymmetricPoints_iff {d : ℕ} {ℓ : Fin d → ℝ} {x : ℝ} :
    x ∈ ietSymmetricPoints ℓ ↔
      x = ietTotalLength ℓ / 2 ∨
        ∃ i : Fin d, ietTopLeft (revPermPair d) ℓ i + ℓ i / 2 = x := Iff.rfl

lemma half_mem_ietSymmetricPoints {d : ℕ} (ℓ : Fin d → ℝ) :
    ietTotalLength ℓ / 2 ∈ ietSymmetricPoints ℓ :=
  Or.inl rfl

lemma midpoint_mem_ietSymmetricPoints {d : ℕ} (ℓ : Fin d → ℝ) (i : Fin d) :
    ietTopLeft (revPermPair d) ℓ i + ℓ i / 2 ∈ ietSymmetricPoints ℓ :=
  Or.inr ⟨i, rfl⟩

/-- For `revPermPair d`, the bottom left endpoint of piece `i` is
`L - ietTopRight (revPermPair d) ℓ i`. -/
lemma ietBotLeft_revPermPair {d : ℕ} (ℓ : Fin d → ℝ) (i : Fin d) :
    ietTopLeft (revPermPair d).swap ℓ i =
      ietTotalLength ℓ - ietTopRight (revPermPair d) ℓ i := by
  rw [ietTopLeft_def, ietTopRight_def, ietTotalLength_apply]
  have hpart : (∑ j : Fin d with (revPermPair d).swap.top j < (revPermPair d).swap.top i, ℓ j) +
      (∑ j : Fin d with (revPermPair d).top j ≤ (revPermPair d).top i, ℓ j) =
      ∑ j : Fin d, ℓ j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ (revPermPair d).top j ≤ (revPermPair d).top i) ℓ, add_comm]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PermPair.swap_top, Fin.lt_def,
      Fin.le_def, revPermPair_bot_val, revPermPair_top_val, not_le]
    have hi := i.isLt
    have hj := j.isLt
    omega
  linarith

/-- On the open subinterval `(c_i, c_{i+1})`, `ietMap (revPermPair d) ℓ` reflects `x` around
`c_i + ℓ_i / 2` and shifts to `L - (c_i + ℓ_i / 2)`:
`ietMap (revPermPair d) ℓ x = symFlip L (ietTopLeft + ietTopRight - x)`. -/
lemma ietMap_revPermPair_of_mem_Ioo {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    (i : Fin d) {x : ℝ}
    (hx : x ∈ Set.Ioo (ietTopLeft (revPermPair d) ℓ i) (ietTopRight (revPermPair d) ℓ i)) :
    ietMap (revPermPair d) ℓ x =
      ietTotalLength ℓ -
        (ietTopLeft (revPermPair d) ℓ i + ietTopRight (revPermPair d) ℓ i - x) := by
  have hmem : x ∈ ietTopSubinterval (revPermPair d) ℓ i := by
    rw [mem_ietTopSubinterval_iff]
    exact ⟨hx.1.le, hx.2⟩
  rw [ietMap_of_mem_ietTopSubinterval hℓ hmem, ietTranslationVec_apply, ietBotLeft_revPermPair]
  ring

/-- At the midpoint `m_i = c_i + ℓ_i / 2` (`0 < ℓ_i`), `ietMap (revPermPair d) ℓ m_i = L - m_i`. -/
theorem ietMap_revPermPair_midpoint {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : IsPosLengthVec ℓ) (i : Fin d) :
    ietMap (revPermPair d) ℓ (ietTopLeft (revPermPair d) ℓ i + ℓ i / 2) =
      symFlip (ietTotalLength ℓ) (ietTopLeft (revPermPair d) ℓ i + ℓ i / 2) := by
  have hi : 0 < ℓ i := hℓ i
  have hx : ietTopLeft (revPermPair d) ℓ i + ℓ i / 2 ∈
      Set.Ioo (ietTopLeft (revPermPair d) ℓ i) (ietTopRight (revPermPair d) ℓ i) := by
    rw [ietTopRight_eq_add]
    exact ⟨by linarith, by linarith⟩
  rw [ietMap_revPermPair_of_mem_Ioo hℓ.nonneg i hx, ietTopRight_eq_add, symFlip_apply]
  ring

/-- **Spatial Reflection Conjugacy (Backward)**: for every `x` in the open subinterval
`(c_i, c_{i+1})`,
`ietMap (revPermPair d).swap ℓ (symFlip L x) = symFlip L (ietMap (revPermPair d) ℓ x)`. -/
theorem ietMap_swap_symFlip_revPermPair {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    (i : Fin d) {x : ℝ}
    (hx : x ∈ Set.Ioo (ietTopLeft (revPermPair d) ℓ i) (ietTopRight (revPermPair d) ℓ i)) :
    ietMap (revPermPair d).swap ℓ (symFlip (ietTotalLength ℓ) x) =
      symFlip (ietTotalLength ℓ) (ietMap (revPermPair d) ℓ x) := by
  have hx' : ietTopLeft (revPermPair d) ℓ i < x ∧
      x < ietTopLeft (revPermPair d) ℓ i + ℓ i := by
    simpa [ietTopRight_eq_add] using hx
  have hbot : symFlip (ietTotalLength ℓ) x ∈ ietBotSubinterval (revPermPair d) ℓ i := by
    rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff, ietTopRight_eq_add,
      ietBotLeft_revPermPair, ietTopRight_eq_add, symFlip_apply]
    exact ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  rw [ietMap_of_mem_ietTopSubinterval hℓ (by rwa [ietTopSubinterval_swap]),
    ietTranslationVec_apply, PermPair.swap_swap, ietBotLeft_revPermPair,
    ietMap_revPermPair_of_mem_Ioo hℓ i hx, symFlip_apply, symFlip_apply]
  ring

/-- **Spatial Reflection Conjugacy (Forward)**: whenever `symFlip L x` lies in an open subinterval
`(c_j, c_{j+1})`,
`ietMap (revPermPair d) ℓ (symFlip L x) = symFlip L (ietMap (revPermPair d).swap ℓ x)`. -/
theorem ietMap_symFlip_revPermPair {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    (j : Fin d) {x : ℝ}
    (hj : symFlip (ietTotalLength ℓ) x ∈
      Set.Ioo (ietTopLeft (revPermPair d) ℓ j) (ietTopRight (revPermPair d) ℓ j)) :
    ietMap (revPermPair d) ℓ (symFlip (ietTotalLength ℓ) x) =
      symFlip (ietTotalLength ℓ) (ietMap (revPermPair d).swap ℓ x) := by
  have h := ietMap_swap_symFlip_revPermPair hℓ j hj
  rw [symFlip_symFlip] at h
  rw [h, symFlip_symFlip]

/-- Backward iterates of `L / 2` under `T⁻¹ = ietMap (revPermPair d).swap ℓ` equal
`L - T^[k] (L / 2)` as long as the forward orbit of `L / 2` stays away from discontinuities. -/
theorem iterate_swap_half_eq_symFlip_iterate {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    {k : ℕ}
    (havoid : ∀ m < k, ∃ i : Fin d,
      (ietMap (revPermPair d) ℓ)^[m] (ietTotalLength ℓ / 2) ∈
        Set.Ioo (ietTopLeft (revPermPair d) ℓ i) (ietTopRight (revPermPair d) ℓ i)) :
    (ietMap (revPermPair d).swap ℓ)^[k] (ietTotalLength ℓ / 2) =
      symFlip (ietTotalLength ℓ) ((ietMap (revPermPair d) ℓ)^[k] (ietTotalLength ℓ / 2)) := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, symFlip_apply]; ring
  | succ k ih =>
    have ih' := ih fun m hm ↦ havoid m (Nat.lt_succ_of_lt hm)
    obtain ⟨i, hi⟩ := havoid k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih',
      ietMap_swap_symFlip_revPermPair hℓ i hi]

/-- Forward iterates `T^[k + 1] m_i` of a subinterval midpoint `m_i = c_i + ℓ_i / 2` equal
`L - (T⁻¹)^[k] m_i` as long as the reflected backward orbit `symFlip L ((T⁻¹)^[m] m_i)` (`m < k`)
avoids discontinuities. -/
theorem iterate_succ_midpoint_eq_symFlip_iterate_swap {d : ℕ} {ℓ : Fin d → ℝ}
    (hℓ : IsPosLengthVec ℓ) (i : Fin d) {k : ℕ}
    (havoid : ∀ m < k, ∃ j : Fin d,
      symFlip (ietTotalLength ℓ)
        ((ietMap (revPermPair d).swap ℓ)^[m] (ietTopLeft (revPermPair d) ℓ i + ℓ i / 2)) ∈
        Set.Ioo (ietTopLeft (revPermPair d) ℓ j) (ietTopRight (revPermPair d) ℓ j)) :
    (ietMap (revPermPair d) ℓ)^[k + 1] (ietTopLeft (revPermPair d) ℓ i + ℓ i / 2) =
      symFlip (ietTotalLength ℓ)
        ((ietMap (revPermPair d).swap ℓ)^[k] (ietTopLeft (revPermPair d) ℓ i + ℓ i / 2)) := by
  induction k with
  | zero =>
    rw [Function.iterate_one, Function.iterate_zero, id_eq]
    exact ietMap_revPermPair_midpoint hℓ i
  | succ k ih =>
    have ih' := ih fun m hm ↦ havoid m (Nat.lt_succ_of_lt hm)
    obtain ⟨j, hj⟩ := havoid k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply' (ietMap (revPermPair d) ℓ) (k + 1), ih',
      Function.iterate_succ_apply' (ietMap (revPermPair d).swap ℓ) k,
      ietMap_symFlip_revPermPair hℓ.nonneg j hj]

end SpatialReflectionAndInvolution

section HyperellipticRightEndOwner

/-- Combinatorial transition of the label whose Rokhlin tower contains a right-end slice under one
Rauzy–Veech step `t` at `π`: when `p` is the winning label, its right slice moves to the losing
label; otherwise `p` is unchanged. -/
def rvRightEndStep {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜]
    (t : Bool) (π : PermPair 𝒜) (p : 𝒜) : 𝒜 :=
  if p = fvStepWinner t π then fvStepLoser t π else p

lemma rvRightEndStep_def {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜]
    (t : Bool) (π : PermPair 𝒜) (p : 𝒜) :
    rvRightEndStep t π p = if p = fvStepWinner t π then fvStepLoser t π else p := rfl

/-- Iterated transition of a right-end slice label along a combinatorial Rauzy–Veech path `γ`. -/
def rvRightEndPath {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] :
    List Bool → PermPair 𝒜 → 𝒜 → 𝒜
  | [], _, p => p
  | t :: γ, π, p => rvRightEndPath γ (fvStepPerm t π) (rvRightEndStep t π p)

@[simp, grind =] lemma rvRightEndPath_nil {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜]
    (π : PermPair 𝒜) (p : 𝒜) :
    rvRightEndPath [] π p = p := rfl

@[simp, grind =] lemma rvRightEndPath_cons {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜]
    (t : Bool) (γ : List Bool) (π : PermPair 𝒜) (p : 𝒜) :
    rvRightEndPath (t :: γ) π p = rvRightEndPath γ (fvStepPerm t π) (rvRightEndStep t π p) := rfl

lemma rvRightEndPath_append {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜]
    (γ₁ γ₂ : List Bool) (π : PermPair 𝒜) (p : 𝒜) :
    rvRightEndPath (γ₁ ++ γ₂) π p =
      rvRightEndPath γ₂ (fvPathPerm γ₁ π) (rvRightEndPath γ₁ π p) := by
  induction γ₁ generalizing π p with
  | nil => rfl
  | cons t γ₁ ih => exact ih (fvStepPerm t π) (rvRightEndStep t π p)

/-- Label in `Fin d` whose Rokhlin tower contains the ambient right endpoint `L` after following a
combinatorial path `γ` starting at `revPermPair d`. -/
def rvRightEndOwner {d : ℕ} [NeZero d] (γ : List Bool) : Fin d :=
  rvRightEndPath γ (revPermPair d) (topRightLabel (revPermPair d))

lemma rvRightEndOwner_def {d : ℕ} [NeZero d] (γ : List Bool) :
    rvRightEndOwner (d := d) γ =
      rvRightEndPath γ (revPermPair d) (topRightLabel (revPermPair d)) := rfl

@[simp] lemma rvRightEndOwner_nil {d : ℕ} [NeZero d] :
    rvRightEndOwner (d := d) [] = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ :=
  topRightLabel_revPermPair

lemma rvRightEndOwner_append {d : ℕ} [NeZero d] (γ₁ γ₂ : List Bool) :
    rvRightEndOwner (d := d) (γ₁ ++ γ₂) =
      rvRightEndPath γ₂ (fvPathPerm γ₁ (revPermPair d)) (rvRightEndOwner (d := d) γ₁) :=
  rvRightEndPath_append γ₁ γ₂ (revPermPair d) (topRightLabel (revPermPair d))

private lemma count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

private lemma rvCycle_eq_refl_of_pred {m : ℕ} {k : Fin m} (hk : (k : ℕ) = m - 2) :
    rvCycle k = Equiv.refl (Fin m) := by
  ext i
  rcases le_or_gt (i : ℕ) (k : ℕ) with hle | hgt
  · rw [coe_rvCycle_of_le hle]; rfl
  · have hi_lt : (i : ℕ) < m := i.isLt
    have hi_eq : (i : ℕ) = m - 1 := by omega
    have hkm : (k : ℕ) + 1 < m := by omega
    rw [coe_rvCycle_last hkm hi_eq]
    simp [hk, hi_eq]; omega

private lemma coe_rvZeroPerm_bot_of_irred {d : ℕ} [NeZero d] {π : PermPair (Fin d)}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ d) (a : Fin d) :
    ((rvZeroPerm π).bot a : ℕ) =
      if a = botRightLabel π then (π.bot (topRightLabel π) : ℕ) + 1
      else if (π.bot a : ℕ) ≤ (π.bot (topRightLabel π) : ℕ) then (π.bot a : ℕ)
      else (π.bot a : ℕ) + 1 := by
  have hm : 2 ≤ Fintype.card (Fin d) := by simpa [Fintype.card_fin] using hd
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  have hkm : (π.bot (topRightLabel π) : ℕ) + 1 < Fintype.card (Fin d) := by
    have := bot_lt_card_sub_one_iff.mpr hab; omega
  rw [rvZeroPerm_bot_apply]
  split_ifs with hab' hle
  · subst hab'; exact coe_rvCycle_last hkm (coe_bot_botRightLabel π)
  · exact coe_rvCycle_of_le hle
  · have hltm : (π.bot a : ℕ) + 1 < Fintype.card (Fin d) := by
      have := bot_lt_card_sub_one_iff.mpr hab'; omega
    exact coe_rvCycle_of_gt_of_lt (by omega) hltm

private lemma short_word_revPermPair_spec {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∀ (w : List Bool) (hw : w.length ≤ d - 2),
      let π := fvPathPerm w (revPermPair d)
      let c₀ := w.count false
      let c₁ := w.count true
      have hc₀_lt : c₀ < d := by have := count_false_add_count_true w; omega
      have hc₁_lt : d - 1 - c₁ < d := by omega
      (∀ a : Fin d, c₀ < (a : ℕ) → (a : ℕ) ≤ d - 1 - c₁ → (π.top a : ℕ) = (a : ℕ) + c₁) ∧
      (∀ a : Fin d, c₀ ≤ (a : ℕ) → (a : ℕ) < d - 1 - c₁ →
        (π.bot a : ℕ) = d - 1 - (a : ℕ) + c₀) ∧
      (π.bot ⟨d - 1 - c₁, hc₁_lt⟩ : ℕ) ≤ w.length ∧
      (π.top ⟨c₀, hc₀_lt⟩ : ℕ) ≤ w.length ∧
      ((∃ u, w = u ++ [false]) → (π.top ⟨c₀, hc₀_lt⟩ : ℕ) = w.length) ∧
      ((∃ u, w = u ++ [true]) → (π.bot ⟨d - 1 - c₁, hc₁_lt⟩ : ℕ) = w.length) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _ _; simp
    · intro a _ _; simp
    · simp
    · simp
    · rintro ⟨u, hu⟩; simp at hu
    · rintro ⟨u, hu⟩; simp at hu
  | append_singleton w t ih =>
    intro hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hsum := count_false_add_count_true w
    obtain ⟨htop, hbot, hbot_le, htop_le, _, _⟩ := ih (by omega)
    set π := fvPathPerm w (revPermPair d)
    set c₀ := w.count false
    set c₁ := w.count true
    have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
    have hm : 2 ≤ Fintype.card (Fin d) := by omega
    have hπ_irr : IsIrreduciblePermPair π :=
      isIrred_fvPathPerm (isIrreduciblePermPair_revPermPair hd) hm w
    have hwt : topRightLabel π = ⟨d - 1 - c₁, by omega⟩ := by
      apply π.top.injective; apply Fin.ext
      rw [coe_top_topRightLabel, htop ⟨d - 1 - c₁, by omega⟩ (by dsimp; omega) le_rfl, hcard]
      dsimp; omega
    have hwb : botRightLabel π = ⟨c₀, by omega⟩ := by
      apply π.bot.injective; apply Fin.ext
      rw [coe_bot_botRightLabel, hbot ⟨c₀, by omega⟩ le_rfl (by dsimp; omega), hcard]
      dsimp; omega
    cases t
    · have hc₀ : (w ++ [false]).count false = c₀ + 1 := by simp [c₀]
      have hc₁ : (w ++ [false]).count true = c₁ := by simp [c₁]
      have hstep : fvPathPerm (w ++ [false]) (revPermPair d) = rvZeroPerm π := by
        rw [fvPathPerm_append]; rfl
      simp only [hstep, hc₀, hc₁, List.length_append, List.length_singleton]
      have htop_c01 : (π.top ⟨c₀ + 1, by omega⟩ : ℕ) = w.length + 1 := by
        rw [htop ⟨c₀ + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha1 ha2
        rw [rvZeroPerm_top]
        exact htop a (by omega) ha2
      · intro a ha1 ha2
        rw [coe_rvZeroPerm_bot_of_irred hπ_irr hd a, hwt]
        have hba := hbot a (by omega) ha2
        have hbot_le' : (π.bot ⟨d - 1 - c₁, by omega⟩ : ℕ) ≤ w.length := hbot_le
        have haneb : a ≠ botRightLabel π := by
          rw [hwb]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        split_ifs with h1 h2
        · exact (haneb h1).elim
        · rw [hba] at h2; omega
        · rw [hba]; omega
      · rw [coe_rvZeroPerm_bot_of_irred hπ_irr hd, hwt]
        have hneb : (⟨d - 1 - c₁, by omega⟩ : Fin d) ≠ botRightLabel π := by
          rw [hwb]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hneb, ↓reduceIte, le_rfl]
        exact le_trans hbot_le (Nat.le_succ _)
      · rw [rvZeroPerm_top]; exact htop_c01.le
      · intro _; rw [rvZeroPerm_top]; exact htop_c01
      · rintro ⟨u, hu⟩
        have := List.append_inj' hu rfl
        simp at this
    · have hc₀ : (w ++ [true]).count false = c₀ := by simp [c₀]
      have hc₁ : (w ++ [true]).count true = c₁ + 1 := by simp [c₁]
      have hstep : fvPathPerm (w ++ [true]) (revPermPair d) = (rvZeroPerm π.swap).swap := by
        rw [fvPathPerm_append]; rfl
      simp only [hstep, hc₀, hc₁, List.length_append, List.length_singleton]
      have hwt_sw : topRightLabel π.swap = ⟨c₀, by omega⟩ := by
        rw [topRightLabel_swap, hwb]
      have hwb_sw : botRightLabel π.swap = ⟨d - 1 - c₁, by omega⟩ := by
        rw [botRightLabel_swap, hwt]
      have hbot_c11 : (π.bot ⟨d - 1 - (c₁ + 1), by omega⟩ : ℕ) = w.length + 1 := by
        rw [hbot ⟨d - 1 - (c₁ + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha1 ha2
        rw [PermPair.swap_top, coe_rvZeroPerm_bot_of_irred hπ_irr.swap hd a, hwt_sw,
          PermPair.swap_bot]
        have hta := htop a ha1 (by omega)
        have htop_le' : (π.top ⟨c₀, by omega⟩ : ℕ) ≤ w.length := htop_le
        have haneb : a ≠ botRightLabel π.swap := by
          rw [hwb_sw]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        split_ifs with h1 h2
        · exact (haneb h1).elim
        · rw [hta] at h2; omega
        · rw [hta]; omega
      · intro a ha1 ha2
        rw [PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top]
        exact hbot a ha1 (by omega)
      · rw [PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top]; exact hbot_c11.le
      · rw [PermPair.swap_top, coe_rvZeroPerm_bot_of_irred hπ_irr.swap hd, hwt_sw,
          PermPair.swap_bot]
        have hneb : (⟨c₀, by omega⟩ : Fin d) ≠ botRightLabel π.swap := by
          rw [hwb_sw]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hneb, ↓reduceIte, le_rfl]
        exact le_trans htop_le (Nat.le_succ _)
      · rintro ⟨u, hu⟩
        have := List.append_inj' hu rfl
        simp at this
      · intro _
        rw [PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top]; exact hbot_c11

private lemma exists_eq_replicate_or_append_not_replicate (w : List Bool) (t : Bool) :
    w = List.replicate w.length t ∨
      ∃ (u : List Bool) (k : ℕ), w = (u ++ [!t]) ++ List.replicate k t := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton v b ih =>
    by_cases hbt : b = t
    · subst hbt
      rcases ih with hrep | ⟨u, k, hk⟩
      · left
        simp only [List.length_append, List.length_singleton, List.replicate_add,
          List.replicate_one]
        exact congrArg (· ++ [b]) hrep
      · right
        refine ⟨u, k + 1, ?_⟩
        rw [List.replicate_add, List.replicate_one, ← List.append_assoc, hk]
    · right
      have hbnot : b = !t := by cases b <;> cases t <;> simp_all
      subst hbnot
      exact ⟨v, 0, by simp⟩

private def IsHyperellipticRVState {d : ℕ} [NeZero d] (π : PermPair (Fin d)) (p : Fin d) : Prop :=
  (π = revPermPair d ∧
    (p = 0 ∨ p = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩)) ∨
  (∃ (b : Bool) (v : List Bool), (b :: v).length ≤ d - 2 ∧
    π = fvPathPerm (b :: v) (revPermPair d) ∧
    p = if b then ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ else 0)

private lemma isHyperellipticRVState_step {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {π : PermPair (Fin d)} {p : Fin d} (h : IsHyperellipticRVState π p) (t : Bool) :
    IsHyperellipticRVState (fvStepPerm t π) (rvRightEndStep t π p) := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  rcases h with ⟨rfl, hp⟩ | ⟨b, v, hlen, rfl, hp⟩
  · cases t
    · have hp' : rvRightEndStep false (revPermPair d) p = 0 := by
        rw [rvRightEndStep_def, fvStepWinner_false, fvStepLoser_false,
          topRightLabel_revPermPair, botRightLabel_revPermPair]
        rcases hp with rfl | rfl
        · split_ifs with h0
          · rfl
          · rfl
        · simp
      rw [hp']
      rcases eq_or_lt_of_le hd with rfl | hd3
      · left
        have hrep : fvStepPerm false (revPermPair 2) =
            fvPathPerm (List.replicate (2 - 1) false) (revPermPair 2) := rfl
        rw [hrep, rvPathPerm_revPermPair_replicate_false]
        exact ⟨rfl, Or.inl rfl⟩
      · right
        exact ⟨false, [], by simp; omega, rfl, rfl⟩
    · have hp' : rvRightEndStep true (revPermPair d) p = last := by
        rw [rvRightEndStep_def, fvStepWinner_true, fvStepLoser_true,
          topRightLabel_revPermPair, botRightLabel_revPermPair]
        rcases hp with rfl | rfl
        · simp [last]
        · split_ifs with h0
          · rfl
          · rfl
      rw [hp']
      rcases eq_or_lt_of_le hd with rfl | hd3
      · left
        have hrep : fvStepPerm true (revPermPair 2) =
            fvPathPerm (List.replicate (2 - 1) true) (revPermPair 2) := rfl
        rw [hrep, rvPathPerm_revPermPair_replicate_true]
        exact ⟨rfl, Or.inr rfl⟩
      · right
        exact ⟨true, [], by simp; omega, rfl, rfl⟩
  · set w := b :: v
    have hsum := count_false_add_count_true w
    obtain ⟨htop, hbot, _, _, hendF, hendT⟩ := short_word_revPermPair_spec hd w hlen
    set πw := fvPathPerm w (revPermPair d)
    set c₀ := w.count false
    set c₁ := w.count true
    have hwt : topRightLabel πw = ⟨d - 1 - c₁, by omega⟩ := by
      apply πw.top.injective; apply Fin.ext
      rw [coe_top_topRightLabel, htop ⟨d - 1 - c₁, by omega⟩ (by dsimp; omega) le_rfl, hcard]
      dsimp; omega
    have hwb : botRightLabel πw = ⟨c₀, by omega⟩ := by
      apply πw.bot.injective; apply Fin.ext
      rw [coe_bot_botRightLabel, hbot ⟨c₀, by omega⟩ le_rfl (by dsimp; omega), hcard]
      dsimp; omega
    have hp_fix : rvRightEndStep t πw p = p := by
      rw [rvRightEndStep_def]
      split_ifs with hwin
      · exfalso
        cases b
        · have hc₀_pos : 1 ≤ c₀ := by simp [c₀, w]
          have hp0 : p = 0 := hp
          cases t
          · rw [hp0, fvStepWinner_false, hwt] at hwin
            have := congrArg Fin.val hwin; dsimp at this; omega
          · rw [hp0, fvStepWinner_true, hwb] at hwin
            have := congrArg Fin.val hwin; dsimp at this; omega
        · have hc₁_pos : 1 ≤ c₁ := by simp [c₁, w]
          have hpl : p = last := hp
          cases t
          · rw [hpl, fvStepWinner_false, hwt] at hwin
            have := congrArg Fin.val hwin; dsimp [last] at this; omega
          · rw [hpl, fvStepWinner_true, hwb] at hwin
            have := congrArg Fin.val hwin; dsimp [last] at this; omega
      · rfl
    rw [hp_fix]
    have hstep_append : fvStepPerm t πw = fvPathPerm (w ++ [t]) (revPermPair d) := by
      rw [fvPathPerm_append]; rfl
    rcases lt_or_eq_of_le hlen with hlt | heq
    · right
      refine ⟨b, v ++ [t], ?_, ?_, hp⟩
      · simp only [w, List.length_cons, List.length_append, List.length_nil] at hlt ⊢
        omega
      · rw [hstep_append]; rfl
    · rcases exists_eq_replicate_or_append_not_replicate w t with hrep | ⟨u, k, hw_eq⟩
      · left
        have hrep' : w ++ [t] = List.replicate (d - 1) t := by
          have hw1 : w ++ [t] = List.replicate w.length t ++ List.replicate 1 t := by
            rw [← hrep, List.replicate_one]
          rw [hw1, ← List.replicate_add, show w.length + 1 = d - 1 by omega]
        rw [hstep_append, hrep']
        cases t
        · rw [rvPathPerm_revPermPair_replicate_false]
          exact ⟨rfl, hp ▸ by cases b <;> simp⟩
        · rw [rvPathPerm_revPermPair_replicate_true]
          exact ⟨rfl, hp ▸ by cases b <;> simp⟩
      · cases k with
        | zero =>
          simp only [List.replicate_zero, List.append_nil] at hw_eq
          have hfix : fvStepPerm t πw = πw := by
            cases t
            · rw [fvStepPerm_false]
              have hk_eq : (πw.bot (topRightLabel πw) : ℕ) = Fintype.card (Fin d) - 2 := by
                rw [hwt, hendT ⟨u, hw_eq⟩, hcard, heq]
              ext : 1
              · rfl
              · ext a; rw [rvZeroPerm_bot_apply, rvCycle_eq_refl_of_pred hk_eq]; rfl
            · rw [fvStepPerm_true]
              have hk_eq : (πw.swap.bot (topRightLabel πw.swap) : ℕ) =
                  Fintype.card (Fin d) - 2 := by
                rw [topRightLabel_swap, PermPair.swap_bot, hwb, hendF ⟨u, hw_eq⟩, hcard, heq]
              ext : 1
              · ext a
                rw [PermPair.swap_top, rvZeroPerm_bot_apply, rvCycle_eq_refl_of_pred hk_eq]
                rfl
              · rfl
          rw [hfix]
          exact Or.inr ⟨b, v, hlen, rfl, hp⟩
        | succ k =>
          set v₀ := u ++ [!t]
          have hw_v₀ : w = v₀ ++ List.replicate (k + 1) t := hw_eq
          have hv₀_len : v₀.length ≤ d - 2 := by
            have := congrArg List.length hw_v₀
            simp only [List.length_append, List.length_replicate] at this
            omega
          have hv₀_cons : ∃ v', v₀ = b :: v' := by
            cases u with
            | nil =>
              simp only [List.nil_append, v₀] at hw_eq ⊢
              simp only [w, List.singleton_append, List.cons.injEq] at hw_eq
              exact ⟨[], congrArg (· :: []) hw_eq.1.symm⟩
            | cons b' u' =>
              simp only [List.cons_append, v₀] at hw_eq ⊢
              simp only [w, List.cons.injEq] at hw_eq
              exact ⟨u' ++ [!t], congrArg (· :: (u' ++ [!t])) hw_eq.1.symm⟩
          obtain ⟨v', hv'⟩ := hv₀_cons
          obtain ⟨htop₀, hbot₀, _, _, hendF₀, hendT₀⟩ := short_word_revPermPair_spec hd v₀ hv₀_len
          set π₀ := fvPathPerm v₀ (revPermPair d)
          have hsum₀ := count_false_add_count_true v₀
          have hlen_eq : v₀.length + (k + 1) = d - 2 := by
            have := congrArg List.length hw_v₀
            simp only [List.length_append, List.length_replicate] at this
            omega
          have hcollapse : fvPathPerm (w ++ [t]) (revPermPair d) = π₀ := by
            have hw_t : w ++ [t] = v₀ ++ List.replicate (k + 2) t := by
              rw [hw_eq, List.append_assoc, ← List.replicate_succ']
            rw [hw_t, fvPathPerm_append]
            cases t
            · have hwt₀ : topRightLabel π₀ = ⟨d - 1 - v₀.count true, by omega⟩ := by
                apply π₀.top.injective; apply Fin.ext
                rw [coe_top_topRightLabel, htop₀ ⟨d - 1 - v₀.count true, by omega⟩
                  (by dsimp; omega) le_rfl, hcard]
                dsimp; omega
              have hb₀ : (π₀.bot (topRightLabel π₀) : ℕ) = v₀.length := by
                rw [hwt₀]; exact hendT₀ ⟨u, rfl⟩
              have hk2 : k + 2 = Fintype.card (Fin d) - 1 - (π₀.bot (topRightLabel π₀) : ℕ) := by
                rw [hb₀, hcard]; omega
              rw [hk2]; exact rvPathPerm_replicate_false π₀
            · have hwb₀ : botRightLabel π₀ = ⟨v₀.count false, by omega⟩ := by
                apply π₀.bot.injective; apply Fin.ext
                rw [coe_bot_botRightLabel, hbot₀ ⟨v₀.count false, by omega⟩
                  le_rfl (by dsimp; omega), hcard]
                dsimp; omega
              have ht₀ : (π₀.top (botRightLabel π₀) : ℕ) = v₀.length := by
                rw [hwb₀]; exact hendF₀ ⟨u, rfl⟩
              have hk2 : k + 2 = Fintype.card (Fin d) - 1 - (π₀.top (botRightLabel π₀) : ℕ) := by
                rw [ht₀, hcard]; omega
              rw [hk2]; exact rvPathPerm_replicate_true π₀
          right
          refine ⟨b, v', hv' ▸ hv₀_len, ?_, hp⟩
          rw [hstep_append, hcollapse, ← hv']

private lemma isHyperellipticRVState_path {d : ℕ} [NeZero d] (hd : 2 ≤ d) (γ : List Bool)
    {π : PermPair (Fin d)} {p : Fin d} (h : IsHyperellipticRVState π p) :
    IsHyperellipticRVState (fvPathPerm γ π) (rvRightEndPath γ π p) := by
  induction γ generalizing π p with
  | nil => exact h
  | cons t γ ih => exact ih (isHyperellipticRVState_step hd h t)

/-- Across the entire Rauzy class of `revPermPair d` (`d ≥ 2`), the label `rvRightEndOwner γ`
owning the ambient right endpoint is always `0` or `d - 1`. -/
theorem rvRightEndOwner_mem_pair {d : ℕ} [NeZero d] (hd : 2 ≤ d) (γ : List Bool) :
    rvRightEndOwner (d := d) γ = 0 ∨
      rvRightEndOwner (d := d) γ = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := by
  have h0 : IsHyperellipticRVState (revPermPair d) (topRightLabel (revPermPair d)) :=
    Or.inl ⟨rfl, Or.inr topRightLabel_revPermPair⟩
  rcases isHyperellipticRVState_path hd γ h0 with ⟨_, hp⟩ | ⟨b, _, _, _, hp⟩
  · exact hp
  · cases b
    · exact Or.inl hp
    · exact Or.inr hp

/-- After any Rauzy–Veech loop `γ` at `revPermPair d` (`d ≥ 2`), appending `d - 1` Type-1 steps
`List.replicate (d - 1) true` places the ambient right endpoint in tower `d - 1`. -/
theorem rvRightEndOwner_append_replicate_true {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : List Bool}
    (hloop : fvPathPerm γ (revPermPair d) = revPermPair d) :
    rvRightEndOwner (d := d) (γ ++ List.replicate (d - 1) true) =
      ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  rw [rvRightEndOwner_append, hloop]
  have hmem := rvRightEndOwner_mem_pair hd γ
  have hrep1 : List.replicate (d - 1) true = [true] ++ List.replicate (d - 2) true := by
    have h1 : d - 1 = 1 + (d - 2) := by omega
    rw [h1, List.replicate_add, List.replicate_one]
  rw [hrep1, rvRightEndPath_append, rvRightEndPath_cons, rvRightEndPath_nil]
  have hp1 : rvRightEndStep true (revPermPair d) (rvRightEndOwner (d := d) γ) = last := by
    rw [rvRightEndStep_def, fvStepWinner_true, fvStepLoser_true,
      topRightLabel_revPermPair, botRightLabel_revPermPair]
    rcases hmem with hp0 | hpl
    · rw [hp0]; simp [last]
    · rw [hpl]
      split_ifs with h0
      · rfl
      · rfl
  rw [hp1]
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rfl
  · have hfix : ∀ k ≤ d - 2,
        rvRightEndPath (List.replicate k true)
          (fvPathPerm [true] (revPermPair d)) last = last := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k ≤ d - 2 := by omega
        rw [List.replicate_succ', rvRightEndPath_append, ih hk', rvRightEndPath_cons,
          rvRightEndPath_nil, ← fvPathPerm_append]
        set w := [true] ++ List.replicate k true
        have hw_len : w.length ≤ d - 2 := by simp [w]; omega
        have hsum := count_false_add_count_true w
        obtain ⟨_, hbot, _, _, _, _⟩ := short_word_revPermPair_spec hd w hw_len
        have hwb : botRightLabel (fvPathPerm w (revPermPair d)) =
            ⟨w.count false, by omega⟩ := by
          apply (fvPathPerm w (revPermPair d)).bot.injective; apply Fin.ext
          rw [coe_bot_botRightLabel, hbot ⟨w.count false, by omega⟩ le_rfl (by dsimp; omega),
            Fintype.card_fin]
          dsimp; omega
        have hc0 : w.count false = 0 := by simp [w, List.count_replicate]
        rw [rvRightEndStep_def, fvStepWinner_true, hwb]
        split_ifs with heq
        · exfalso; have := congrArg Fin.val heq; simp [last, hc0] at this; omega
        · rfl
    exact hfix (d - 2) le_rfl

end HyperellipticRightEndOwner

end Dynamics
