module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform Boundedness, 1D Harmonic Continuity, and Torus-Shift Bounds

This module proves three foundational properties of multidimensional generalized $\Lambda$-variation
and harmonic variation on $T^d = [0, 2\pi]^d$:

* `exists_bound_of_mem_bvH` and `exists_bound_of_mem_torusClass_bvH`: uniform boundedness of
  functions in $BV_H(T^d)$ and in the $2\pi$-periodic torus class of $BV_H(T^d)$.
* `bvh_one_subset_cvh_one` and `bvh_one_eq_cvh_one`: the Waterman--Perlman theorem that every
  1D function of bounded harmonic variation is continuous in harmonic variation ($BV_H(T^1) =
  CV_H(T^1)$).
* `IsHalfTorusIntervalFamily` and `variationFiniteSum_orthantShift_sub_le`: a $2^{|\alpha|}$
  variation bound with zero index-shift loss for orthant-reflected torus translates
  $t \mapsto f(x \pm t) - c$ over half-torus interval families in $[0, \pi]$.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace LambdaVariation

open Set Filter Topology BigOperators Finset
open scoped ENNReal

/-! ## Part 1: Periodicity Reduction and Uniform Boundedness for `BVH d` -/

private theorem isCoordPeriodic_add_zsmul {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (i : Fin d) (x : Fin d → ℝ) (k : ℤ) :
    f (Function.update x i (x i + (k : ℝ) * (2 * Real.pi))) = f x := by
  rw [isCoordPeriodic_def] at hf
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep :
        Function.update x i (x i + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update x i (x i + (n : ℝ) * (2 * Real.pi))) i
            ((Function.update x i (x i + (n : ℝ) * (2 * Real.pi))) i + 2 * Real.pi) := by
      ext j; by_cases h : j = i
      · subst h; simp only [Function.update_self]; push_cast; ring
      · simp [h]
    rw [hstep, hf i _]
    simpa using ih
  | pred n ih =>
    have hstep :
        Function.update (Function.update x i (x i + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) i
          ((Function.update x i (x i + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) i +
            2 * Real.pi) =
        Function.update x i (x i + (-(n : ℤ) : ℝ) * (2 * Real.pi)) := by
      ext j; by_cases h : j = i
      · subst h; simp only [Function.update_self]; push_cast; ring
      · simp [h]
    rw [← hf i _, hstep]
    simpa using ih

private theorem isCoordPeriodic_shift_all {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (x : Fin d → ℝ) (k : Fin d → ℤ) :
    f (fun i ↦ x i + (k i : ℝ) * (2 * Real.pi)) = f x := by
  have hrec : ∀ n : ℕ, n ≤ d →
      f (fun i : Fin d ↦ if i.val < n then x i + (k i : ℝ) * (2 * Real.pi) else x i) = f x := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      let idx : Fin d := ⟨n, hn⟩
      let y : Fin d → ℝ := fun i ↦ if i.val < n then x i + (k i : ℝ) * (2 * Real.pi) else x i
      have heq :
          (fun i : Fin d ↦ if i.val < n + 1 then x i + (k i : ℝ) * (2 * Real.pi) else x i) =
            Function.update y idx (y idx + (k idx : ℝ) * (2 * Real.pi)) := by
        ext i; by_cases hi : i = idx
        · subst hi; simp [y, idx]
        · have hne : i.val ≠ n := fun h ↦ hi (Fin.ext h)
          simp [y, hi, (by omega : i.val < n + 1 ↔ i.val < n)]
      rw [heq, isCoordPeriodic_add_zsmul hf idx y (k idx)]
      exact ih (Nat.le_of_succ_le hn)
  simpa using hrec d le_rfl

private def torusShift (t : ℝ) : ℤ := -⌊t / (2 * Real.pi)⌋

private def torusMod (t : ℝ) : ℝ := t + (torusShift t : ℝ) * (2 * Real.pi)

private theorem torusMod_bounds (t : ℝ) : 0 ≤ torusMod t ∧ torusMod t < 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
  simp only [torusMod, torusShift, Int.cast_neg]
  exact ⟨by linarith, by linarith⟩

private theorem exists_torusCube_eq_of_isCoordPeriodic {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (x : Fin d → ℝ) :
    ∃ y ∈ torusCube d, f y = f x :=
  ⟨fun i ↦ torusMod (x i),
    mem_torusCube_iff.mpr fun i ↦ ⟨(torusMod_bounds (x i)).1, (torusMod_bounds (x i)).2.le⟩,
    isCoordPeriodic_shift_all hf x (fun i ↦ torusShift (x i))⟩

private theorem abs_sub_update_zero_le_coordVar {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {i : Fin d} (hfin : indexSetVariation (fun _ ↦ harmonicSeq) {i} f < ⊤)
    {y : Fin d → ℝ} (hy : y ∈ torusCube d) {t : ℝ} (ht : t ∈ torusInterval) :
    |f (Function.update y i t) - f (Function.update y i 0)| ≤
      (indexSetVariation (fun _ ↦ harmonicSeq) {i} f).toReal := by
  rw [mem_torusInterval_iff] at ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp [ENNReal.toReal_nonneg]
  · have hfam : ∀ _ : Fin d, IsTorusIntervalFamily 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ t) := fun _ ↦
      isTorusIntervalFamily_singleton le_rfl hpos ht.2
    have hle := variationFiniteSum_le_indexSetVariation
      (fun _ : Fin d ↦ harmonicSeq) ({i} : Finset (Fin d)) f hfam hy
    have hbox : boxIndexFinset ({i} : Finset (Fin d)) (fun _ ↦ 1) = {0} := by
      ext g; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ funext fun j ↦ by
        by_cases h : j = i
        · subst h; exact Nat.lt_one_iff.mp (h1 j rfl)
        · exact h2 j h,
        fun h ↦ by subst h; exact ⟨fun _ _ ↦ Nat.zero_lt_one, fun _ _ ↦ rfl⟩⟩
    rw [variationFiniteSum_def, hbox, Finset.sum_singleton, Finset.prod_singleton,
      mixedDiff_singleton, selectEndpoint_apply_of_lt _ 0 Nat.zero_lt_one,
      selectEndpoint_apply_of_lt _ 0 Nat.zero_lt_one] at hle
    simp only [Pi.zero_apply, zero_add, harmonicSeq_apply, Nat.cast_one, abs_one, div_one] at hle
    rw [← ENNReal.ofReal_toReal hfin.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

/-- Every function in $BV_H(T^d)$ is uniformly bounded on the cube $T^d = [0, 2\pi]^d$. -/
theorem exists_bound_of_mem_bvH {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ BVH d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ torusCube d, |f x| ≤ M := by
  rw [mem_bvH_iff, mem_bvLambda_iff_forall_nonempty] at hf
  let V : Fin d → ℝ := fun i ↦ (indexSetVariation (fun _ ↦ harmonicSeq) {i} f).toReal
  refine ⟨|f 0| + ∑ i : Fin d, V i,
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg), fun x hx ↦ ?_⟩
  let proj : ℕ → Fin d → ℝ := fun k j ↦ if j.val < k then x j else 0
  have hproj_mem : ∀ k, proj k ∈ torusCube d := fun k ↦ mem_torusCube_iff.mpr fun j ↦ by
    dsimp [proj]; split_ifs
    · exact (mem_torusCube_iff.mp hx) j
    · exact ⟨le_rfl, by positivity⟩
  have hrec : ∀ k : ℕ, k ≤ d →
      |f (proj k) - f 0| ≤ ∑ j : Fin d, if j.val < k then V j else 0 := by
    intro k hk; induction k with
    | zero =>
      have h0 : proj 0 = 0 := funext fun j ↦ by simp [proj]
      simp [h0]
    | succ k ih =>
      let idx : Fin d := ⟨k, hk⟩
      have hsucc : proj (k + 1) = Function.update (proj k) idx (x idx) := funext fun j ↦ by
        by_cases h : j = idx
        · subst h; simp [proj, idx]
        · have hne : j.val ≠ k := fun heq ↦ h (Fin.ext heq)
          simp [proj, h, (by omega : j.val < k + 1 ↔ j.val < k)]
      have hcur : proj k = Function.update (proj k) idx 0 := funext fun j ↦ by
        by_cases h : j = idx
        · subst h; simp [proj, idx]
        · simp [h]
      have hstep : |f (proj (k + 1)) - f (proj k)| ≤ V idx := by
        rw [hsucc]; conv_lhs => arg 1; arg 2; rw [hcur]
        exact abs_sub_update_zero_le_coordVar (hf {idx} (Finset.singleton_nonempty idx))
          (hproj_mem k) (mem_torusInterval_iff.mpr ((mem_torusCube_iff.mp hx) idx))
      have hsum_eq :
          (∑ j : Fin d, if j.val < k + 1 then V j else 0) =
            V idx + ∑ j : Fin d, if j.val < k then V j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        simp only [idx, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [(by omega : j.val < k + 1 ↔ j.val < k)]
      rw [hsum_eq]
      linarith [abs_sub_le (f (proj (k + 1))) (f (proj k)) (f 0), ih (Nat.le_of_succ_le hk)]
  have hpd : proj d = x := funext fun j ↦ by simp [proj, j.isLt]
  have hbound : |f x - f 0| ≤ ∑ j : Fin d, V j := by simpa [hpd, Fin.isLt] using hrec d le_rfl
  have htri : |f x| ≤ |f 0| + |f x - f 0| := by simpa using abs_add_le (f 0) (f x - f 0)
  linarith

/-- Every coordinatewise $2\pi$-periodic function in $BV_H(T^d)$ is uniformly bounded on
$\mathbb{R}^d$. -/
theorem exists_bound_of_mem_torusClass_bvH {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ torusClass (BVH d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin d → ℝ, |f x| ≤ M := by
  rw [mem_torusClass_iff, isTorusFunction_iff] at hf
  rcases exists_bound_of_mem_bvH hf.1 with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun x ↦ ?_⟩
  rcases exists_torusCube_eq_of_isCoordPeriodic hf.2.2 x with ⟨y, hy, hfy⟩
  exact hfy ▸ hM y hy

/-! ## Part 2: 1D Harmonic Variation Continuity (`BVH 1 ⊆ CVH 1`) -/

private def subIntervalFamily (A B : ℝ) (m : ℕ) (a b : Fin m → ℝ) : Prop :=
  (∀ k : Fin m, A ≤ a k ∧ a k < b k ∧ b k ≤ B) ∧
    Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))

private def shiftedSubSum (g : ℝ → ℝ) (n : ℕ) {m : ℕ} (a b : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, |g (b k) - g (a k)| / ((n + k.val : ℕ) : ℝ)

private def shiftedSubVar (g : ℝ → ℝ) (A B : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (a : Fin m → ℝ) (b : Fin m → ℝ) (_ : subIntervalFamily A B m a b),
    ENNReal.ofReal (shiftedSubSum g n a b)

private theorem subIntervalFamily_zero (A B : ℝ) (a b : Fin 0 → ℝ) :
    subIntervalFamily A B 0 a b :=
  ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩

private theorem ofReal_shiftedSubSum_le {g : ℝ → ℝ} {A B : ℝ} {n m : ℕ}
    {a b : Fin m → ℝ} (hab : subIntervalFamily A B m a b) :
    ENNReal.ofReal (shiftedSubSum g n a b) ≤ shiftedSubVar g A B n :=
  le_iSup_of_le m <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab le_rfl

private theorem shiftedSubVar_mono_interval (g : ℝ → ℝ) {A A' B' B : ℝ}
    (hA : A ≤ A') (hB : B' ≤ B) (n : ℕ) :
    shiftedSubVar g A' B' n ≤ shiftedSubVar g A B n :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hab ↦
    ofReal_shiftedSubSum_le
      ⟨fun k ↦ ⟨hA.trans (hab.1 k).1, (hab.1 k).2.1, (hab.1 k).2.2.trans hB⟩, hab.2⟩

private theorem shiftedSubVar_anti_nat (g : ℝ → ℝ) (A B : ℝ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    shiftedSubVar g A B n₂ ≤ shiftedSubVar g A B n₁ :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hab ↦
    (ENNReal.ofReal_le_ofReal <| Finset.sum_le_sum fun k _ ↦
      div_le_div_of_nonneg_left (abs_nonneg _)
        (by exact_mod_cast (by omega : 0 < n₁ + k.val))
        (by exact_mod_cast (by omega : n₁ + k.val ≤ n₂ + k.val))).trans
      (ofReal_shiftedSubSum_le hab)

private theorem shiftedSubVar_self (g : ℝ → ℝ) (A : ℝ) (n : ℕ) :
    shiftedSubVar g A A n = 0 := by
  refine le_antisymm (iSup_le fun m ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hab ↦ ?_) bot_le
  cases m with
  | zero => simp [shiftedSubSum]
  | succ m => linarith [(hab.1 0).1, (hab.1 0).2.1, (hab.1 0).2.2]

private theorem shiftedIndexSetVariation_eq_shiftedSubVar (f : (Fin 1 → ℝ) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) ({0} : Finset (Fin 1)) 0 n f =
      shiftedSubVar (fun t ↦ f (fun _ ↦ t)) 0 (2 * Real.pi) n := by
  let g : ℝ → ℝ := fun t ↦ f (fun _ ↦ t)
  have heval : ∀ (m : Fin 1 → ℕ) (a b : ∀ j, Fin (m j) → ℝ) (x : Fin 1 → ℝ),
      variationFiniteSum (Function.update (fun _ : Fin 1 ↦ harmonicSeq) 0
          (shiftSeq harmonicSeq n)) ({0} : Finset (Fin 1)) f m a b x =
        ENNReal.ofReal (shiftedSubSum g n (a 0) (b 0)) := by
    intro m a b x
    rw [variationFiniteSum_def, shiftedSubSum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    let emb : Fin (m 0) → (Fin 1 → ℕ) := fun k _ ↦ k.val
    have hbox : boxIndexFinset ({0} : Finset (Fin 1)) m = Finset.univ.image emb := by
      ext q; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨⟨q 0, h1 0 rfl⟩, funext fun i ↦ by fin_cases i; rfl⟩,
        fun ⟨k, hk⟩ ↦ by subst hk; exact ⟨fun j _ ↦ by fin_cases j; exact k.isLt,
          fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩⟩
    rw [hbox, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (congrFun h 0))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_singleton, Function.update_self, shiftSeq_apply, harmonicSeq_apply,
      mixedDiff_singleton, selectEndpoint_apply_of_lt a (emb k) k.isLt,
      selectEndpoint_apply_of_lt b (emb k) k.isLt]
    have hidx : n + (emb k 0 + 1) - 1 = n + k.val := rfl
    have hup_b : Function.update x 0 (b 0 ⟨emb k 0, k.isLt⟩) = fun _ ↦ b 0 k :=
      funext fun i ↦ by fin_cases i; rfl
    have hup_a : Function.update x 0 (a 0 ⟨emb k 0, k.isLt⟩) = fun _ ↦ a 0 k :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hidx, hup_b, hup_a, abs_of_pos (a := ((n + k.val : ℕ) : ℝ))
      (by exact_mod_cast (by omega : 0 < n + k.val))]
  rw [shiftedIndexSetVariation_def, indexSetVariation_def]
  simp_rw [sliceVariation_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x _ ↦ iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦
      iSup_le fun hab ↦ ?_
    rw [heval m a b x]
    exact ofReal_shiftedSubSum_le (isTorusIntervalFamily_iff.mp (hab 0))
  · refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
    have htor : IsTorusIntervalFamily m a b := isTorusIntervalFamily_iff.mpr hab
    refine (?_ : ENNReal.ofReal (shiftedSubSum g n a b) ≤ _).trans
      (le_biSup (fun x ↦ _) (zero_mem_torusCube 1))
    rw [← heval (fun _ ↦ m) (fun _ ↦ a) (fun _ ↦ b) 0]
    exact le_iSup_of_le (fun _ ↦ m) <| le_iSup_of_le (fun _ ↦ a) <|
      le_iSup_of_le (fun _ ↦ b) <| le_iSup_of_le (fun _ ↦ htor) le_rfl

private theorem abs_sub_le_shiftedSubVar_one {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    |g b - g a| ≤ (shiftedSubVar g 0 (2 * Real.pi) 1).toReal := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [ENNReal.toReal_nonneg]
  · have hfam : subIntervalFamily 0 (2 * Real.pi) 1 (fun _ ↦ a) (fun _ ↦ b) :=
      isTorusIntervalFamily_iff.mp (isTorusIntervalFamily_singleton ha hlt hb)
    have hle := ofReal_shiftedSubSum_le (g := g) (n := 1) hfam
    have hsum : shiftedSubSum g 1 (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) = |g b - g a| := by
      simp [shiftedSubSum]
    rw [hsum, ← ENNReal.ofReal_toReal hfin.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private theorem shiftedSubSum_le_toReal {g : ℝ → ℝ} {A B : ℝ} {n m : ℕ}
    (hfin : shiftedSubVar g A B n < ⊤) {a b : Fin m → ℝ}
    (hab : subIntervalFamily A B m a b) :
    shiftedSubSum g n a b ≤ (shiftedSubVar g A B n).toReal := by
  have hle := ofReal_shiftedSubSum_le (g := g) (n := n) hab
  rw [← ENNReal.ofReal_toReal hfin.ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private theorem exists_subIntervalFamily_gt {g : ℝ → ℝ} {A B : ℝ} {n : ℕ}
    (hfin : shiftedSubVar g A B n < ⊤) {t : ℝ} (ht : t < (shiftedSubVar g A B n).toReal) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), subIntervalFamily A B m a b ∧ t < shiftedSubSum g n a b := by
  by_contra hcon; push Not at hcon
  have h0 : 0 ≤ t := by
    have := hcon 0 Fin.elim0 Fin.elim0 (subIntervalFamily_zero A B _ _)
    simpa [shiftedSubSum] using this
  have hle : shiftedSubVar g A B n ≤ ENNReal.ofReal t :=
    iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦
      ENNReal.ofReal_le_ofReal (hcon m a b hab)
  rw [← ENNReal.ofReal_toReal hfin.ne] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff h0).mp hle]

private theorem strictMono_fin_id_le {p m : ℕ} (e : Fin p ↪o Fin m) (r : Fin p) :
    r.val ≤ (e r).val := by
  obtain ⟨k, hk⟩ := r
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
      (e.strictMono (Nat.lt_succ_self k)))

private theorem subIntervalFamily_restrict {A B A' B' : ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : subIntervalFamily A B m a b) (S : Finset (Fin m))
    (hA' : ∀ k ∈ S, A' ≤ a k) (hB' : ∀ k ∈ S, b k ≤ B') :
    let e := S.orderEmbOfFin rfl
    subIntervalFamily A' B' S.card (fun r ↦ a (e r)) (fun r ↦ b (e r)) := by
  intro e
  exact ⟨fun r ↦ ⟨hA' (e r) (Finset.orderEmbOfFin_mem S rfl r), (hab.1 (e r)).2.1,
    hB' (e r) (Finset.orderEmbOfFin_mem S rfl r)⟩,
    fun _ _ hij ↦ hab.2 (fun h ↦ hij (e.injective h))⟩

private theorem finset_eq_image_orderEmbOfFin {m : ℕ} (S : Finset (Fin m)) :
    S = Finset.univ.image (S.orderEmbOfFin rfl) := by
  ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun hk ↦ by
      have hk' : k ∈ (S : Set (Fin m)) := Finset.mem_coe.mpr hk
      rwa [← Finset.range_orderEmbOfFin S rfl] at hk',
    fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem S rfl r⟩

private theorem sum_subset_le_shiftedSubSum_restrict (g : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ} (a b : Fin m → ℝ) (S : Finset (Fin m)) :
    let e := S.orderEmbOfFin rfl
    (∑ k ∈ S, |g (b k) - g (a k)| / ((n + k.val : ℕ) : ℝ)) ≤
      shiftedSubSum g n (fun r ↦ a (e r)) (fun r ↦ b (e r)) := by
  intro e
  conv_lhs => rw [finset_eq_image_orderEmbOfFin S]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), shiftedSubSum]
  refine Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_left (abs_nonneg _)
    (by exact_mod_cast (by omega : 0 < n + r.val))
    (by exact_mod_cast (Nat.add_le_add_left (strictMono_fin_id_le e r) n))

private theorem subIntervalFamily_append {A B : ℝ} {m₁ m₂ : ℕ}
    {a₁ b₁ : Fin m₁ → ℝ} {a₂ b₂ : Fin m₂ → ℝ}
    (h₁ : subIntervalFamily A B m₁ a₁ b₁) (h₂ : subIntervalFamily A B m₂ a₂ b₂)
    (hdisj : ∀ (i : Fin m₁) (j : Fin m₂),
      Disjoint (Set.Ioo (a₁ i) (b₁ i)) (Set.Ioo (a₂ j) (b₂ j))) :
    subIntervalFamily A B (m₁ + m₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂) := by
  refine ⟨Fin.addCases (fun i ↦ by simpa [Fin.append_left] using h₁.1 i)
    (fun j ↦ by simpa [Fin.append_right] using h₂.1 j), fun i j ↦ ?_⟩
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ hij ↦ ?_) j
  · simp only [Fin.append_left]; exact h₁.2 (fun h ↦ hij (by rw [h]))
  · simp only [Fin.append_left, Fin.append_right]; exact hdisj i₁ j₂
  · simp only [Fin.append_left, Fin.append_right]; exact (hdisj j₁ i₂).symm
  · simp only [Fin.append_right]; exact h₂.2 (fun h ↦ hij (by rw [h]))

private theorem shiftedSubSum_append (g : ℝ → ℝ) (n : ℕ) {m₁ m₂ : ℕ}
    (a₁ b₁ : Fin m₁ → ℝ) (a₂ b₂ : Fin m₂ → ℝ) :
    shiftedSubSum g n (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      shiftedSubSum g n a₁ b₁ + shiftedSubSum g (n + m₁) a₂ b₂ := by
  rw [shiftedSubSum, Fin.sum_univ_add, shiftedSubSum, shiftedSubSum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_left]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_right, add_assoc]

private def limVar (g : ℝ → ℝ) (A B : ℝ) : ℝ :=
  ⨅ k : ℕ, (shiftedSubVar g A B (k + 1)).toReal

private theorem shiftedSubVar_lt_top_of_sub {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤) {A B : ℝ}
    (hA : 0 ≤ A) (hB : B ≤ 2 * Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    shiftedSubVar g A B n < ⊤ :=
  ((shiftedSubVar_anti_nat g A B le_rfl hn).trans
    (shiftedSubVar_mono_interval g hA hB 1)).trans_lt hfin

private theorem tendsto_shiftedSubVar_toReal_limVar {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤) {A B : ℝ}
    (hA : 0 ≤ A) (hB : B ≤ 2 * Real.pi) :
    Tendsto (fun k : ℕ ↦ (shiftedSubVar g A B (k + 1)).toReal) atTop (𝓝 (limVar g A B)) :=
  tendsto_atTop_ciInf
    (fun k₁ k₂ hle ↦ ENNReal.toReal_mono
      (shiftedSubVar_lt_top_of_sub hfin hA hB (Nat.succ_pos k₁)).ne
      (shiftedSubVar_anti_nat g A B (Nat.succ_pos k₁) (Nat.succ_le_succ hle)))
    ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩

private theorem limVar_nonneg (g : ℝ → ℝ) (A B : ℝ) : 0 ≤ limVar g A B :=
  le_ciInf fun _ ↦ ENNReal.toReal_nonneg

private theorem limVar_le_shiftedSubVar_toReal (g : ℝ → ℝ) (A B : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    limVar g A B ≤ (shiftedSubVar g A B n).toReal := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩ k

private theorem limVar_add {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤)
    {A C B : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C) (hCB : C ≤ B) (hB : B ≤ 2 * Real.pi) :
    limVar g A B = limVar g A C + limVar g C B := by
  let V : ℝ := (shiftedSubVar g 0 (2 * Real.pi) 1).toReal
  refine le_antisymm ?_ ?_
  · have hstep : ∀ k : ℕ, (shiftedSubVar g A B (k + 1)).toReal ≤
        (shiftedSubVar g A C (k + 1)).toReal + (shiftedSubVar g C B (k + 1)).toReal +
          V / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
      have hfinAB := shiftedSubVar_lt_top_of_sub hfin hA hB (Nat.succ_pos k)
      have hfinAC := shiftedSubVar_lt_top_of_sub hfin hA (hCB.trans hB) (Nat.succ_pos k)
      have hfinCB := shiftedSubVar_lt_top_of_sub hfin (hA.trans hAC) hB (Nat.succ_pos k)
      have hbound : shiftedSubVar g A B (k + 1) ≤
          ENNReal.ofReal ((shiftedSubVar g A C (k + 1)).toReal +
            (shiftedSubVar g C B (k + 1)).toReal + V / ((k + 1 : ℕ) : ℝ)) := by
        refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦
          ENNReal.ofReal_le_ofReal ?_
        let S₁ := Finset.univ.filter (fun j : Fin m ↦ b j ≤ C)
        let S₂ := Finset.univ.filter (fun j : Fin m ↦ C ≤ a j)
        let S₃ := Finset.univ.filter (fun j : Fin m ↦ a j < C ∧ C < b j)
        have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          linarith [(hab.1 j).2.1]
        have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun j h12 h3 ↦ by
          simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at h12 h3
          rcases h12 with h1 | h2 <;> linarith
        have hunion : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
          ext j; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          rcases le_or_gt (b j) C with h1 | h2
          · exact Or.inl (Or.inl h1)
          · rcases le_or_gt C (a j) with h3 | h4
            · exact Or.inl (Or.inr h3)
            · exact Or.inr ⟨h4, h2⟩
        rw [shiftedSubSum, ← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
        have hS1 := (sum_subset_le_shiftedSubSum_restrict g (Nat.succ_pos k) a b S₁).trans
          (shiftedSubSum_le_toReal hfinAC (subIntervalFamily_restrict hab S₁
            (fun j _ ↦ (hab.1 j).1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)))
        have hS2 := (sum_subset_le_shiftedSubSum_restrict g (Nat.succ_pos k) a b S₂).trans
          (shiftedSubSum_le_toReal hfinCB (subIntervalFamily_restrict hab S₂
            (fun j hj ↦ (Finset.mem_filter.mp hj).2) (fun j _ ↦ (hab.1 j).2.2)))
        have hS3_card : S₃.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
          by_contra hij
          exact Set.disjoint_left.mp (hab.2 hij)
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        have hS3 : (∑ j ∈ S₃, |g (b j) - g (a j)| / ((k + 1 + j.val : ℕ) : ℝ)) ≤
            V / ((k + 1 : ℕ) : ℝ) := by
          calc _ ≤ ∑ _j ∈ S₃, (V / ((k + 1 : ℕ) : ℝ)) := Finset.sum_le_sum fun j _ ↦
                (div_le_div_of_nonneg_right
                  (abs_sub_le_shiftedSubVar_one hfin (hA.trans (hab.1 j).1)
                    (hab.1 j).2.1.le ((hab.1 j).2.2.trans hB)) (by positivity)).trans
                  (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
                    (by exact_mod_cast Nat.succ_pos k)
                    (by exact_mod_cast Nat.le_add_right (k + 1) j.val))
            _ = (S₃.card : ℝ) * (V / ((k + 1 : ℕ) : ℝ)) := by simp
            _ ≤ 1 * (V / ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hS3_card) (div_nonneg ENNReal.toReal_nonneg (by positivity))
            _ = V / ((k + 1 : ℕ) : ℝ) := one_mul _
        linarith
      rw [← ENNReal.ofReal_toReal hfinAB.ne] at hbound
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg (by positivity)))).mp hbound
    have htV : Tendsto (fun k : ℕ ↦ V / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have htRHS := ((tendsto_shiftedSubVar_toReal_limVar hfin hA (hCB.trans hB)).add
      (tendsto_shiftedSubVar_toReal_limVar hfin (hA.trans hAC) hB)).add htV
    rw [add_zero] at htRHS
    exact le_of_tendsto_of_tendsto (tendsto_shiftedSubVar_toReal_limVar hfin hA hB) htRHS
      (Filter.Eventually.of_forall hstep)
  · refine le_ciInf fun k ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfinAC := shiftedSubVar_lt_top_of_sub hfin hA (hCB.trans hB) (Nat.succ_pos k)
    have hfinAB := shiftedSubVar_lt_top_of_sub hfin hA hB (Nat.succ_pos k)
    rcases exists_subIntervalFamily_gt hfinAC
      (by linarith [limVar_le_shiftedSubVar_toReal g A C (Nat.succ_pos k)] :
        limVar g A C - ε / 2 < _) with ⟨m₁, a₁, b₁, hfam₁, hsum₁⟩
    have hfinCB := shiftedSubVar_lt_top_of_sub hfin (hA.trans hAC) hB (by omega : 1 ≤ k + 1 + m₁)
    rcases exists_subIntervalFamily_gt hfinCB
      (by linarith [limVar_le_shiftedSubVar_toReal g C B (by omega : 1 ≤ k + 1 + m₁)] :
        limVar g C B - ε / 2 < _) with ⟨m₂, a₂, b₂, hfam₂, hsum₂⟩
    have hcat := subIntervalFamily_append
      ⟨fun i ↦ ⟨(hfam₁.1 i).1, (hfam₁.1 i).2.1, (hfam₁.1 i).2.2.trans hCB⟩, hfam₁.2⟩
      ⟨fun j ↦ ⟨hAC.trans (hfam₂.1 j).1, (hfam₂.1 j).2.1, (hfam₂.1 j).2.2⟩, hfam₂.2⟩
      (fun i j ↦ Set.disjoint_left.mpr fun t h1 h2 ↦
        by linarith [h1.2, (hfam₁.1 i).2.2, (hfam₂.1 j).1, h2.1])
    have hle := shiftedSubSum_le_toReal hfinAB hcat
    rw [shiftedSubSum_append] at hle
    linarith

private theorem sorted_complement_decomposition {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤)
    {M : ℕ} {a b : Fin M → ℝ} (hab : subIntervalFamily 0 (2 * Real.pi) M a b) :
    let σ : Equiv.Perm (Fin M) := Tuple.sort a
    let u : Fin (M + 1) → ℝ := fun r ↦ if h : r.val = 0 then 0 else b (σ ⟨r.val - 1, by omega⟩)
    let v : Fin (M + 1) → ℝ := fun r ↦ if h : r.val < M then a (σ ⟨r.val, h⟩) else 2 * Real.pi
    (∀ r : Fin (M + 1), 0 ≤ u r ∧ u r ≤ v r ∧ v r ≤ 2 * Real.pi) ∧
    (∀ r : Fin M, ∀ hr : r.val + 1 < M, b (σ r) ≤ a (σ ⟨r.val + 1, hr⟩)) ∧
    limVar g 0 (2 * Real.pi) =
      (∑ r : Fin (M + 1), limVar g (u r) (v r)) + ∑ k : Fin M, limVar g (a k) (b k) := by
  intro σ u v
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hsep : ∀ r : Fin M, ∀ hr : r.val + 1 < M, b (σ r) ≤ a (σ ⟨r.val + 1, hr⟩) := by
    intro r hr; by_contra hlt; push Not at hlt
    have ha_le : a (σ r) ≤ a (σ ⟨r.val + 1, hr⟩) := hmono (Nat.le_succ r.val)
    have hne : σ r ≠ σ ⟨r.val + 1, hr⟩ := fun h ↦ by
      have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    let mid := (a (σ ⟨r.val + 1, hr⟩) + min (b (σ r)) (b (σ ⟨r.val + 1, hr⟩))) / 2
    have hmg := lt_min hlt (hab.1 (σ ⟨r.val + 1, hr⟩)).2.1
    have hdisj := Set.disjoint_left.mp (hab.2 hne)
    exact hdisj (a := mid)
      ⟨by dsimp [mid]; linarith,
        by dsimp [mid]; linarith [min_le_left (b (σ r)) (b (σ ⟨r.val + 1, hr⟩))]⟩
      ⟨by dsimp [mid]; linarith,
        by dsimp [mid]; linarith [min_le_right (b (σ r)) (b (σ ⟨r.val + 1, hr⟩))]⟩
  have huv : ∀ r : Fin (M + 1), 0 ≤ u r ∧ u r ≤ v r ∧ v r ≤ 2 * Real.pi := by
    intro r; dsimp [u, v]; split_ifs with h0 hM hM
    · exact ⟨le_rfl, (hab.1 _).1, (hab.1 _).2.1.le.trans (hab.1 _).2.2⟩
    · exact ⟨le_rfl, by positivity, le_rfl⟩
    · have hlt : r.val - 1 < M := by omega
      have hsucc : (⟨r.val - 1, hlt⟩ : Fin M).val + 1 < M := by dsimp; omega
      have hidx : (⟨(⟨r.val - 1, hlt⟩ : Fin M).val + 1, hsucc⟩ : Fin M) = ⟨r.val, hM⟩ := by
        ext; dsimp; omega
      exact ⟨(hab.1 _).1.trans (hab.1 _).2.1.le, by simpa [hidx] using hsep ⟨r.val - 1, hlt⟩ hsucc,
        (hab.1 _).2.1.le.trans (hab.1 _).2.2⟩
    · exact ⟨(hab.1 _).1.trans (hab.1 _).2.1.le, (hab.1 _).2.2, le_rfl⟩
  refine ⟨huv, hsep, ?_⟩
  rw [← Equiv.sum_comp σ (fun k ↦ limVar g (a k) (b k))]
  have hrec : ∀ p : ℕ, ∀ hp : p ≤ M,
      limVar g 0 (v ⟨p, by omega⟩) =
        (∑ r : Fin (p + 1), limVar g (u ⟨r.val, by omega⟩) (v ⟨r.val, by omega⟩)) +
          ∑ r : Fin p, limVar g (a (σ ⟨r.val, by omega⟩)) (b (σ ⟨r.val, by omega⟩)) := by
    intro p hp; induction p with
    | zero => simp [u]
    | succ p ih =>
      conv_rhs => arg 1; rw [Fin.sum_univ_castSucc]
      conv_rhs => arg 2; rw [Fin.sum_univ_castSucc]
      have hpM : p < M := hp
      have hv_p : v ⟨p, by omega⟩ = a (σ ⟨p, hpM⟩) := by simp [v, hpM]
      have hu_p1 : u ⟨p + 1, by omega⟩ = b (σ ⟨p, hpM⟩) := by simp [u]
      have h1 := limVar_add hfin le_rfl
        ((huv ⟨p, by omega⟩).1.trans (huv ⟨p, by omega⟩).2.1)
        (by rw [hv_p]; exact (hab.1 (σ ⟨p, hpM⟩)).2.1.le)
        (hab.1 (σ ⟨p, hpM⟩)).2.2
      have h2 := limVar_add hfin le_rfl
        ((hab.1 (σ ⟨p, hpM⟩)).1.trans (hab.1 (σ ⟨p, hpM⟩)).2.1.le)
        (by rw [← hu_p1]; exact (huv ⟨p + 1, Nat.lt_succ_of_le hp⟩).2.1)
        (huv ⟨p + 1, Nat.lt_succ_of_le hp⟩).2.2
      have hih := ih (Nat.le_of_succ_le hp)
      dsimp only [Fin.val_castSucc, Fin.val_last] at *
      rw [h2, h1, hih, hv_p, hu_p1]; ring
  have hM := hrec M le_rfl
  have hvM : v ⟨M, Nat.lt_succ_self M⟩ = 2 * Real.pi := by simp [v]
  simpa [hvM] using hM

private theorem sum_limVar_le {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤)
    {M : ℕ} {a b : Fin M → ℝ} (hab : subIntervalFamily 0 (2 * Real.pi) M a b) :
    (∑ k : Fin M, limVar g (a k) (b k)) ≤ limVar g 0 (2 * Real.pi) := by
  rcases sorted_complement_decomposition hfin hab with ⟨_, _, heq⟩
  rw [heq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ limVar_nonneg _ _ _)

private theorem exists_complement_family_gt {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤)
    {M : ℕ} {a b : Fin M → ℝ} (hab : subIntervalFamily 0 (2 * Real.pi) M a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c d : Fin m → ℝ),
      subIntervalFamily 0 (2 * Real.pi) m c d ∧
      (∀ (i : Fin m) (k : Fin M), Disjoint (Set.Ioo (c i) (d i)) (Set.Ioo (a k) (b k))) ∧
      limVar g 0 (2 * Real.pi) - (∑ k : Fin M, limVar g (a k) (b k)) - ε <
        shiftedSubSum g n c d := by
  let σ : Equiv.Perm (Fin M) := Tuple.sort a
  let u : Fin (M + 1) → ℝ := fun r ↦ if h : r.val = 0 then 0 else b (σ ⟨r.val - 1, by omega⟩)
  let v : Fin (M + 1) → ℝ := fun r ↦ if h : r.val < M then a (σ ⟨r.val, h⟩) else 2 * Real.pi
  rcases sorted_complement_decomposition hfin hab with ⟨huv, hsep, hsum_comp⟩
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hbuild : ∀ p : ℕ, ∀ hp : p ≤ M + 1, ∀ (n₀ : ℕ), 1 ≤ n₀ → ∀ δ : ℝ, 0 < δ →
      ∃ (m : ℕ) (c d : Fin m → ℝ),
        subIntervalFamily 0 (2 * Real.pi) m c d ∧
        (∀ i : Fin m, ∃ r : Fin p, u ⟨r.val, by omega⟩ ≤ c i ∧ d i ≤ v ⟨r.val, by omega⟩) ∧
        (∑ r : Fin p, limVar g (u ⟨r.val, by omega⟩) (v ⟨r.val, by omega⟩)) - δ <
          shiftedSubSum g n₀ c d := by
    intro p hp; induction p with
    | zero =>
      intro _ _ δ hδ
      exact ⟨0, Fin.elim0, Fin.elim0, subIntervalFamily_zero _ _ _ _,
        fun i ↦ Fin.elim0 i, by simp [shiftedSubSum]; linarith⟩
    | succ p ih =>
      intro n₀ hn₀ δ hδ
      rcases ih (Nat.le_of_succ_le hp) n₀ hn₀ (δ / 2) (half_pos hδ) with
        ⟨m₁, c₁, d₁, hfam₁, hloc₁, hsum₁⟩
      let rl : Fin (M + 1) := ⟨p, hp⟩
      have hfin_l := shiftedSubVar_lt_top_of_sub hfin (huv rl).1 (huv rl).2.2
        (by omega : 1 ≤ n₀ + m₁)
      rcases exists_subIntervalFamily_gt hfin_l
        (by linarith [limVar_le_shiftedSubVar_toReal g (u rl) (v rl) (by omega : 1 ≤ n₀ + m₁)] :
          limVar g (u rl) (v rl) - δ / 2 < _) with ⟨m₂, c₂, d₂, hfam₂, hsum₂⟩
      have hv_le_u : ∀ r : Fin p, v ⟨r.val, by omega⟩ ≤ u rl := fun r ↦ by
        have hrM : r.val < M := by omega
        have hp0 : p ≠ 0 := by omega
        have h1 : v ⟨r.val, by omega⟩ = a (σ ⟨r.val, hrM⟩) := by simp [v, hrM]
        have h2 : u rl = b (σ ⟨p - 1, by omega⟩) := by simp [u, rl, hp0]
        rw [h1, h2]
        exact (hmono (by change r.val ≤ p - 1; omega)).trans (hab.1 _).2.1.le
      refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append d₁ d₂,
        subIntervalFamily_append hfam₁
          ⟨fun j ↦ ⟨(huv rl).1.trans (hfam₂.1 j).1, (hfam₂.1 j).2.1,
            (hfam₂.1 j).2.2.trans (huv rl).2.2⟩, hfam₂.2⟩
          (fun i j ↦ Set.disjoint_left.mpr fun t h1 h2 ↦ by
            rcases hloc₁ i with ⟨r, _, hdi⟩
            linarith [h1.2, hdi, hv_le_u r, (hfam₂.1 j).1, h2.1]),
        Fin.addCases (fun i₁ ↦ by
          rcases hloc₁ i₁ with ⟨r, hr1, hr2⟩
          exact ⟨r.castSucc, by simpa [Fin.append_left] using hr1,
            by simpa [Fin.append_left] using hr2⟩)
          (fun i₂ ↦ ⟨Fin.last p, by simpa [Fin.append_right, rl] using (hfam₂.1 i₂).1,
            by simpa [Fin.append_right, rl] using (hfam₂.1 i₂).2.2⟩), ?_⟩
      rw [Fin.sum_univ_castSucc, shiftedSubSum_append]
      dsimp only [Fin.val_castSucc, Fin.val_last, rl] at hsum₂ ⊢
      linarith
  rcases hbuild (M + 1) le_rfl n hn ε hε with ⟨m, c, d, hfam, hloc, hsum⟩
  refine ⟨m, c, d, hfam, fun i k ↦ ?_, by linarith⟩
  rcases hloc i with ⟨r, hcr, hdr⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin M, σ j = k := ⟨σ.symm k, σ.apply_symm_apply k⟩
  rw [Set.disjoint_left]; intro t ht1 ht2
  rcases le_or_gt r.val j.val with hrj | hjr
  · have hrM : r.val < M := by omega
    have hvr : v r = a (σ ⟨r.val, hrM⟩) := by simp [v, hrM]
    have hle : a (σ ⟨r.val, hrM⟩) ≤ a (σ j) := hmono (by change r.val ≤ j.val; exact hrj)
    linarith [ht1.2, hdr, hvr, hle, ht2.1]
  · have hr0 : r.val ≠ 0 := by omega
    have hur : u r = b (σ ⟨r.val - 1, by omega⟩) := by
      dsimp [u]; split_ifs with h
      · exact absurd h hr0
      · rfl
    have hle : b (σ j) ≤ b (σ ⟨r.val - 1, by omega⟩) := by
      rcases eq_or_lt_of_le (by omega : j.val ≤ r.val - 1) with heq | hlt
      · exact le_of_eq (congrArg (fun x ↦ b (σ x)) (Fin.ext heq))
      · exact (hsep j (by omega)).trans
          ((hmono (by change j.val + 1 ≤ r.val - 1; omega)).trans (hab.1 _).2.1.le)
    linarith [ht1.1, hcr, hur, hle, ht2.2]

private theorem shiftedSubSum_restrict_eq_rank (g : ℝ → ℝ) (N : ℕ) {m : ℕ}
    (a b : Fin m → ℝ) (S : Finset (Fin m)) :
    let e := S.orderEmbOfFin rfl
    shiftedSubSum g N (fun r ↦ a (e r)) (fun r ↦ b (e r)) =
      ∑ i ∈ S, |g (b i) - g (a i)| / ((N + (S.filter (· < i)).card : ℕ) : ℝ) := by
  intro e
  conv_rhs => rw [finset_eq_image_orderEmbOfFin S]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), shiftedSubSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (Finset.univ.image e).filter (· < e r) = (Finset.Iio r).image e := by
    ext k; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_Iio]
    exact ⟨fun ⟨⟨j, hj⟩, hklt⟩ ↦ ⟨j, e.lt_iff_lt.mp (hj.symm ▸ hklt), hj⟩,
      fun ⟨j, hjlt, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ e.strictMono hjlt⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

private theorem card_filter_eq_coord {m R : ℕ} (T : Finset (Fin m → Fin R)) (j : Fin m)
    (hT : ∀ σ ∈ T, ∀ c : Fin R, Function.update σ j c ∈ T) (c : Fin R) :
    R * (T.filter (fun σ ↦ σ j = c)).card = T.card := by
  have hsame : ∀ c' : Fin R, (T.filter (fun σ ↦ σ j = c')).card =
      (T.filter (fun σ ↦ σ j = c)).card := fun c' ↦
    Finset.card_bij (fun σ _ ↦ Function.update σ j c)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨hT σ (Finset.mem_filter.mp hσ).1 c, by simp⟩)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun k ↦ by
        by_cases h : k = j
        · subst h; exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        · have := congrFun heq k; simpa [h] using this)
      (fun τ hτ ↦ ⟨Function.update τ j c',
        Finset.mem_filter.mpr ⟨hT τ (Finset.mem_filter.mp hτ).1 c', by simp⟩,
        funext fun k ↦ by by_cases h : k = j <;> simp [h, (Finset.mem_filter.mp hτ).2]⟩)
  have hpart : T = Finset.univ.biUnion (fun c' : Fin R ↦ T.filter (fun σ ↦ σ j = c')) := by
    ext σ; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R)))
      (fun c' : Fin R ↦ T.filter (fun σ ↦ σ j = c')) := fun c₁ _ c₂ _ hne ↦ by
    change Disjoint _ _
    exact Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun c' _ ↦ hsame c'] at hcard
  simpa using hcard.symm

private theorem thinning_average_bound (g : ℝ → ℝ) {N R m : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (a b : Fin m → ℝ) :
    let z : Fin R := ⟨0, by omega⟩
    let S : (Fin m → Fin R) → Finset (Fin m) := fun σ ↦ Finset.univ.filter (fun i ↦ σ i = z)
    shiftedSubSum g (R * N) a b ≤
      (1 / ((R : ℝ) ^ m)) *
        ∑ σ : Fin m → Fin R,
          shiftedSubSum g N (fun r ↦ a ((S σ).orderEmbOfFin rfl r))
            (fun r ↦ b ((S σ).orderEmbOfFin rfl r)) := by
  intro z S
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRm_pos : (0 : ℝ) < (R : ℝ) ^ m := pow_pos hR_pos m
  let rk : (Fin m → Fin R) → Fin m → ℕ := fun σ i ↦ ((S σ).filter (· < i)).card
  have hswap :
      (∑ σ : Fin m → Fin R, shiftedSubSum g N (fun r ↦ a ((S σ).orderEmbOfFin rfl r))
        (fun r ↦ b ((S σ).orderEmbOfFin rfl r))) =
      ∑ i : Fin m, |g (b i) - g (a i)| *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin R ↦ σ i = z),
          (((N : ℝ) + (rk σ i : ℝ))⁻¹) := by
    have h1 : ∀ σ, shiftedSubSum g N (fun r ↦ a ((S σ).orderEmbOfFin rfl r))
        (fun r ↦ b ((S σ).orderEmbOfFin rfl r)) =
        ∑ i : Fin m, if σ i = z then |g (b i) - g (a i)| * ((N : ℝ) + (rk σ i : ℝ))⁻¹ else 0 := by
      intro σ; rw [shiftedSubSum_restrict_eq_rank, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [S, rk, div_eq_mul_inv]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hswap, Finset.mul_sum, shiftedSubSum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let T : Finset (Fin m → Fin R) := Finset.univ.filter (fun σ ↦ σ i = z)
  have hT_card : (R : ℝ) * (T.card : ℝ) = (R : ℝ) ^ m := by
    have hc := card_filter_eq_coord (Finset.univ : Finset (Fin m → Fin R)) i
      (fun _ _ _ ↦ Finset.mem_univ _) z
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hsum_rk : (R : ℝ) * (∑ σ ∈ T, (rk σ i : ℝ)) = (i.val : ℝ) * (T.card : ℝ) := by
    have hnat : R * (∑ σ ∈ T, rk σ i) = i.val * T.card := by
      have hrk : ∀ σ ∈ T, rk σ i = ∑ j ∈ Finset.Iio i, if σ j = z then 1 else 0 := fun σ _ ↦ by
        dsimp [rk, S]; rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext j; simp [and_comm]
      rw [Finset.sum_congr rfl hrk, Finset.sum_comm, Finset.mul_sum]
      have hinner : ∀ j ∈ Finset.Iio i, R * (∑ σ ∈ T, if σ j = z then 1 else 0) = T.card := by
        intro j hj; rw [Finset.sum_boole, Nat.cast_id]
        exact card_filter_eq_coord T j (fun σ hσ c ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [(ne_of_lt (Finset.mem_Iio.mp hj)).symm,
            (Finset.mem_filter.mp hσ).2]⟩) z
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Fin.card_Iio, smul_eq_mul]
    exact_mod_cast hnat
  let α : ℝ := (N : ℝ) + (i.val : ℝ) / (R : ℝ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hα_pos : 0 < α := by positivity
  have htan : ∀ σ ∈ T,
      α⁻¹ - (((N : ℝ) + (rk σ i : ℝ)) - α) * (α ^ 2)⁻¹ ≤ ((N : ℝ) + (rk σ i : ℝ))⁻¹ := by
    intro σ _; have hb_pos : 0 < (N : ℝ) + (rk σ i : ℝ) := by positivity
    have hdiff : ((N : ℝ) + (rk σ i : ℝ))⁻¹ -
        (α⁻¹ - (((N : ℝ) + (rk σ i : ℝ)) - α) * (α ^ 2)⁻¹) =
        (((N : ℝ) + (rk σ i : ℝ)) - α) ^ 2 / (α ^ 2 * ((N : ℝ) + (rk σ i : ℝ))) := by
      field_simp; ring
    linarith [div_nonneg (sq_nonneg (((N : ℝ) + (rk σ i : ℝ)) - α))
      (mul_nonneg (sq_nonneg α) hb_pos.le)]
  have hzero : ∑ σ ∈ T, (((N : ℝ) + (rk σ i : ℝ)) - α) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have hrk' : (∑ σ ∈ T, (rk σ i : ℝ)) = (T.card : ℝ) * ((i.val : ℝ) / (R : ℝ)) := by
      field_simp; linarith [hsum_rk]
    dsimp [α]; linarith
  have hsum_ge : (T.card : ℝ) * α⁻¹ ≤ ∑ σ ∈ T, ((N : ℝ) + (rk σ i : ℝ))⁻¹ := by
    have h1 := Finset.sum_le_sum htan
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero,
      Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hscale : (1 / (R : ℝ) ^ m) * ((T.card : ℝ) * α⁻¹) = ((R * N + i.val : ℕ) : ℝ)⁻¹ := by
    have hTR : (T.card : ℝ) / (R : ℝ) ^ m = 1 / (R : ℝ) := by
      rw [div_eq_div_iff hRm_pos.ne' hR_pos.ne']; linarith [hT_card]
    calc _ = ((T.card : ℝ) / (R : ℝ) ^ m) * α⁻¹ := by ring
      _ = (1 / (R : ℝ)) * α⁻¹ := by rw [hTR]
      _ = ((R : ℝ) * α)⁻¹ := by field_simp
      _ = ((R * N + i.val : ℕ) : ℝ)⁻¹ := by congr 1; dsimp [α]; push_cast; field_simp
  have hcoeff := hscale ▸ mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  calc |g (b i) - g (a i)| / ((R * N + i.val : ℕ) : ℝ)
      = |g (b i) - g (a i)| * ((R * N + i.val : ℕ) : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff (abs_nonneg _)
    _ = _ := by ring

private theorem thinning_step {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤) (hL : 0 < limVar g 0 (2 * Real.pi))
    {M : ℕ} {a b : Fin M → ℝ} (hab : subIntervalFamily 0 (2 * Real.pi) M a b)
    (hlim_le : (∑ k : Fin M, limVar g (a k) (b k)) ≤ limVar g 0 (2 * Real.pi) / 2) (k : ℕ) :
    ∃ (m : ℕ) (c d : Fin m → ℝ),
      subIntervalFamily 0 (2 * Real.pi) m c d ∧
      (∀ (i : Fin m) (j : Fin M), Disjoint (Set.Ioo (c i) (d i)) (Set.Ioo (a j) (b j))) ∧
      limVar g 0 (2 * Real.pi) / 4 < shiftedSubSum g (M + 1) c d ∧
      (∑ i : Fin m, limVar g (c i) (d i)) ≤ limVar g 0 (2 * Real.pi) / (2 : ℝ) ^ (k + 2) := by
  let L : ℝ := limVar g 0 (2 * Real.pi)
  let V : ℝ := (shiftedSubVar g 0 (2 * Real.pi) 1).toReal
  let R : ℕ := Nat.ceil (8 * (2 : ℝ) ^ (k + 2) * (V + 1) / L) + 1
  have hR1 : 1 ≤ R := Nat.succ_pos _
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hRm_pos : ∀ m : ℕ, (0 : ℝ) < (R : ℝ) ^ m := fun m ↦ pow_pos hR_pos m
  have hRV : (2 : ℝ) ^ (k + 2) * V / (R : ℝ) ≤ L / 8 := by
    have h1 : 8 * (2 : ℝ) ^ (k + 2) * (V + 1) / L ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [R]; push_cast; linarith)
    have h2 : 8 * (2 : ℝ) ^ (k + 2) * (V + 1) ≤ (R : ℝ) * L := (div_le_iff₀ hL).mp h1
    rw [div_le_iff₀ hR_pos]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    nlinarith
  rcases exists_complement_family_gt hfin hab (Nat.mul_pos hR1 (Nat.succ_pos M))
    (by positivity : 0 < L / 8) with ⟨m, c, d, hfamH, hdisjH, hsumH⟩
  let z : Fin R := ⟨0, hR1⟩
  let S : (Fin m → Fin R) → Finset (Fin m) := fun σ ↦ Finset.univ.filter (fun i ↦ σ i = z)
  let X : (Fin m → Fin R) → ℝ := fun σ ↦ shiftedSubSum g (M + 1)
    (fun r ↦ c ((S σ).orderEmbOfFin rfl r)) (fun r ↦ d ((S σ).orderEmbOfFin rfl r))
  let Y : (Fin m → Fin R) → ℝ := fun σ ↦ ∑ i ∈ S σ, limVar g (c i) (d i)
  have hX_avg : 3 * L / 8 < (1 / (R : ℝ) ^ m) * ∑ σ, X σ :=
    (by dsimp [L] at hsumH ⊢; linarith : 3 * L / 8 < shiftedSubSum g (R * (M + 1)) c d).trans_le
      (thinning_average_bound g (Nat.succ_pos M) hR1 c d)
  have hX_le_V : ∀ σ, X σ ≤ V := fun σ ↦
    (shiftedSubSum_le_toReal (shiftedSubVar_lt_top_of_sub hfin le_rfl le_rfl (Nat.succ_pos M))
      (subIntervalFamily_restrict hfamH (S σ) (fun i _ ↦ (hfamH.1 i).1)
        (fun i _ ↦ (hfamH.1 i).2.2))).trans
      (ENNReal.toReal_mono hfin.ne
        (shiftedSubVar_anti_nat g 0 (2 * Real.pi) le_rfl (Nat.succ_pos M)))
  have hY_sum : (∑ σ, Y σ) ≤ (R : ℝ) ^ m * (L / (R : ℝ)) := by
    have hswapY : (∑ σ, Y σ) = ∑ i : Fin m,
        ((Finset.univ.filter (fun σ : Fin m →
          Fin R ↦ σ i = z)).card : ℝ) * limVar g (c i) (d i) := by
      simp_rw [Y, S, Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswapY]
    have hcard : ∀ i : Fin m,
        ((Finset.univ.filter (fun σ : Fin m → Fin R ↦ σ i = z)).card : ℝ) =
        (R : ℝ) ^ m / (R : ℝ) := fun i ↦ by
      have hc := card_filter_eq_coord (Finset.univ : Finset (Fin m → Fin R)) i
        (fun _ _ _ ↦ Finset.mem_univ _) z
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
      rw [eq_div_iff hR_pos.ne', mul_comm]; exact_mod_cast hc
    simp_rw [hcard]; rw [← Finset.mul_sum]
    calc _ ≤ ((R : ℝ) ^ m / (R : ℝ)) * L :=
          mul_le_mul_of_nonneg_left (sum_limVar_le hfin hfamH) (by positivity)
      _ = _ := by ring
  let Bad := Finset.univ.filter (fun σ : Fin m → Fin R ↦ L / (2 : ℝ) ^ (k + 2) < Y σ)
  let Good := Finset.univ.filter (fun σ : Fin m → Fin R ↦ Y σ ≤ L / (2 : ℝ) ^ (k + 2))
  have hBad_card : (Bad.card : ℝ) ≤ (R : ℝ) ^ m * ((2 : ℝ) ^ (k + 2) / (R : ℝ)) := by
    have h1 : (Bad.card : ℝ) * (L / (2 : ℝ) ^ (k + 2)) ≤ ∑ σ ∈ Bad, Y σ := by
      calc _ = ∑ _σ ∈ Bad, (L / (2 : ℝ) ^ (k + 2)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.le
    have h2 : ∑ σ ∈ Bad, Y σ ≤ ∑ σ, Y σ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ limVar_nonneg _ _ _
    have h3 := (le_div_iff₀ (by positivity : 0 < L / (2 : ℝ) ^ (k + 2))).mpr
      (h1.trans (h2.trans hY_sum))
    calc (Bad.card : ℝ) ≤ _ := h3
      _ = (R : ℝ) ^ m * ((2 : ℝ) ^ (k + 2) / (R : ℝ)) := by
          field_simp [hL.ne']; exact div_self hL.ne'
  have hpart : (∑ σ, X σ) = (∑ σ ∈ Good, X σ) + ∑ σ ∈ Bad, X σ := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
      simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith)]
    congr 1; ext σ
    simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact le_or_gt _ _
  have hBad_sum : ∑ σ ∈ Bad, X σ ≤ (R : ℝ) ^ m * (L / 8) := calc
    _ ≤ ∑ _σ ∈ Bad, V := Finset.sum_le_sum fun σ _ ↦ hX_le_V σ
    _ = (Bad.card : ℝ) * V := by simp
    _ ≤ ((R : ℝ) ^ m * ((2 : ℝ) ^ (k + 2) / (R : ℝ))) * V :=
        mul_le_mul_of_nonneg_right hBad_card ENNReal.toReal_nonneg
    _ = (R : ℝ) ^ m * ((2 : ℝ) ^ (k + 2) * V / (R : ℝ)) := by ring
    _ ≤ (R : ℝ) ^ m * (L / 8) := mul_le_mul_of_nonneg_left hRV (hRm_pos m).le
  have hGood_sum : (R : ℝ) ^ m * (L / 4) < ∑ σ ∈ Good, X σ := by
    have hmul := mul_lt_mul_of_pos_left hX_avg (hRm_pos m)
    have hsimp : (R : ℝ) ^ m * ((1 / (R : ℝ) ^ m) * ∑ σ, X σ) = ∑ σ, X σ := by
      have := (hRm_pos m).ne'; field_simp
    linarith
  have hex : ∃ σ ∈ Good, L / 4 < X σ := by
    by_contra hcon; push Not at hcon
    have hGc : (Good.card : ℝ) ≤ (R : ℝ) ^ m := by
      have hle := Finset.card_le_univ Good
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
      exact_mod_cast hle
    have h1 : ∑ σ ∈ Good, X σ ≤ (Good.card : ℝ) * (L / 4) := by
      calc _ ≤ ∑ _σ ∈ Good, (L / 4) := Finset.sum_le_sum hcon
        _ = _ := by simp
    linarith [mul_le_mul_of_nonneg_right hGc (by positivity : 0 ≤ L / 4)]
  rcases hex with ⟨σ, hσGood, hσX⟩
  let e := (S σ).orderEmbOfFin rfl
  refine ⟨(S σ).card, fun r ↦ c (e r), fun r ↦ d (e r),
    subIntervalFamily_restrict hfamH (S σ) (fun i _ ↦ (hfamH.1 i).1) (fun i _ ↦ (hfamH.1 i).2.2),
    fun r j ↦ hdisjH (e r) j, hσX, ?_⟩
  have hYeq : (∑ r : Fin (S σ).card, limVar g (c (e r)) (d (e r))) = Y σ := by
    dsimp [Y]; conv_rhs => rw [finset_eq_image_orderEmbOfFin (S σ)]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  exact hYeq.symm ▸ (Finset.mem_filter.mp hσGood).2

private theorem limVar_eq_zero_of_lt_top {g : ℝ → ℝ}
    (hfin : shiftedSubVar g 0 (2 * Real.pi) 1 < ⊤) :
    limVar g 0 (2 * Real.pi) = 0 := by
  by_contra hne
  have hL : 0 < limVar g 0 (2 * Real.pi) :=
    lt_of_le_of_ne (limVar_nonneg g 0 (2 * Real.pi)) (Ne.symm hne)
  let L := limVar g 0 (2 * Real.pi)
  let V := (shiftedSubVar g 0 (2 * Real.pi) 1).toReal
  have hiter : ∀ k : ℕ, ∃ (M : ℕ) (a b : Fin M → ℝ),
      subIntervalFamily 0 (2 * Real.pi) M a b ∧ (k : ℝ) * (L / 4) ≤ shiftedSubSum g 1 a b ∧
      (∑ j : Fin M, limVar g (a j) (b j)) ≤ L / 2 * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k; induction k with
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, subIntervalFamily_zero _ _ _ _,
        by simp [shiftedSubSum], by simp⟩
    | succ k ih =>
      rcases ih with ⟨M, a, b, hfam, hsum, hlim⟩
      have hhalf : (∑ j : Fin M, limVar g (a j) (b j)) ≤ L / 2 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        nlinarith
      rcases thinning_step hfin hL hfam hhalf k with ⟨m, c, d, hfamG, hdisjG, hsumG, hlimG⟩
      refine ⟨M + m, Fin.append a c, Fin.append b d,
        subIntervalFamily_append hfam hfamG (fun i j ↦ (hdisjG j i).symm), ?_, ?_⟩
      · rw [shiftedSubSum_append, Nat.add_comm 1 M]; push_cast; linarith
      · rw [Fin.sum_univ_add]
        have h1 : (∑ i : Fin M, limVar g (Fin.append a c (Fin.castAdd m i))
            (Fin.append b d (Fin.castAdd m i))) = ∑ i : Fin M, limVar g (a i) (b i) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_left]
        have h2 : (∑ j : Fin m, limVar g (Fin.append a c (Fin.natAdd M j))
            (Fin.append b d (Fin.natAdd M j))) = ∑ j : Fin m, limVar g (c j) (d j) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_right]
        rw [h1, h2]
        have hgeom : L / 2 * (1 - (1 / 2 : ℝ) ^ k) + L / (2 : ℝ) ^ (k + 2) =
            L / 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [one_div, inv_pow, inv_pow]; field_simp; ring
        linarith
  let K : ℕ := Nat.ceil (4 * V / L) + 1
  rcases hiter K with ⟨M, a, b, hfam, hsum, _⟩
  have hK : 4 * V / L < (K : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [K]; push_cast; linarith)
  linarith [shiftedSubSum_le_toReal hfin hfam, (div_lt_iff₀ hL).mp hK]

/-- Waterman--Perlman 1D continuity theorem: every function of bounded harmonic variation on
$T^1 = [0, 2\pi]$ is continuous in harmonic variation ($BV_H(T^1) \subseteq CV_H(T^1)$). -/
theorem bvh_one_subset_cvh_one : BVH 1 ⊆ CVH 1 := by
  intro f hf
  rw [mem_bvH_iff] at hf
  rw [mem_cvH_iff, mem_cvLambda_iff]
  refine ⟨hf, fun α _ k hk ↦ ?_⟩
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  have hα0 : α = {0} := by ext i; simp [Subsingleton.elim i 0, hk]
  subst hα0
  have hshift1 : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) ({0} : Finset (Fin 1)) 0 1 f =
      indexSetVariation (fun _ ↦ harmonicSeq) ({0} : Finset (Fin 1)) f := by
    rw [shiftedIndexSetVariation_def]; congr 1; ext j s; fin_cases j; simp
  have hfin : shiftedSubVar (fun t ↦ f (fun _ ↦ t)) 0 (2 * Real.pi) 1 < ⊤ := by
    rw [← shiftedIndexSetVariation_eq_shiftedSubVar f le_rfl, hshift1]
    exact (mem_bvLambda_iff_forall_nonempty.mp hf) {0} (Finset.singleton_nonempty 0)
  have ht_real : Tendsto (fun k : ℕ ↦
      (shiftedSubVar (fun t ↦ f (fun _ ↦ t)) 0 (2 * Real.pi) (k + 1)).toReal) atTop (𝓝 0) := by
    simpa [limVar_eq_zero_of_lt_top hfin] using
      tendsto_shiftedSubVar_toReal_limVar hfin le_rfl le_rfl
  have ht_enn : Tendsto (fun k : ℕ ↦ shiftedSubVar (fun t ↦ f (fun _ ↦ t)) 0 (2 * Real.pi) (k + 1))
      atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
    rw [ENNReal.ofReal_zero] at hc
    exact hc.congr fun k ↦ ENNReal.ofReal_toReal
      (shiftedSubVar_lt_top_of_sub hfin le_rfl le_rfl (Nat.succ_pos k)).ne
  refine ((tendsto_add_atTop_iff_nat 1).mp ht_enn).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (shiftedIndexSetVariation_eq_shiftedSubVar f hn).symm

/-- In dimension $1$, bounded harmonic variation coincides with continuity in harmonic variation:
$BV_H(T^1) = CV_H(T^1)$. -/
theorem bvh_one_eq_cvh_one : BVH 1 = CVH 1 :=
  Set.Subset.antisymm bvh_one_subset_cvh_one (cvH_subset_bvH 1)

/-! ## Part 3: Torus Shift & Reflection Variation Bound (`2^{|α|}`) -/

/-- Predicate expressing that `a b : Fin m → ℝ` define $m$ nondegenerate pairwise nonoverlapping
open subintervals $(a_k, b_k) \subset [0, \pi]$. -/
def IsHalfTorusIntervalFamily (m : ℕ) (a b : Fin m → ℝ) : Prop :=
  (∀ k : Fin m, 0 ≤ a k ∧ a k < b k ∧ b k ≤ Real.pi) ∧
    Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))

@[simp]
theorem isHalfTorusIntervalFamily_iff {m : ℕ} {a b : Fin m → ℝ} :
    IsHalfTorusIntervalFamily m a b ↔
      (∀ k : Fin m, 0 ≤ a k ∧ a k < b k ∧ b k ≤ Real.pi) ∧
        Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) := by
  rfl

private theorem mixedDiff_sub_const {d : ℕ} (h : (Fin d → ℝ) → ℝ) (c : ℝ)
    {α : Finset (Fin d)} (hα : α.Nonempty) (a b x : Fin d → ℝ) :
    mixedDiff (fun t ↦ h t - c) α a b x = mixedDiff h α a b x := by
  rcases hα with ⟨k, hk⟩
  rw [mixedDiff_eq_sum_singleton_erase _ hk, mixedDiff_eq_sum_singleton_erase _ hk]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mixedDiff_singleton, mixedDiff_singleton]; ring

private theorem mixedDiff_orthantShift {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (ε : Fin d → Bool) (α : Finset (Fin d)) (u v y : Fin d → ℝ) :
    mixedDiff (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s)) α u v y =
      (∏ j ∈ α, if ε j then (1 : ℝ) else -1) *
        mixedDiff f α (fun s ↦ if ε s then x s + u s else x s - v s)
          (fun s ↦ if ε s then x s + v s else x s - u s)
          (fun s ↦ if ε s then x s + y s else x s - y s) := by
  induction α using Finset.induction_on generalizing y with
  | empty => simp
  | @insert k α hk ih =>
    rw [mixedDiff_insert _ hk, Finset.prod_insert hk, mixedDiff_insert _ hk]
    have hup : ∀ t : ℝ,
        (fun s ↦ if ε s then x s + Function.update y k t s else x s - Function.update y k t s) =
          Function.update (fun s ↦ if ε s then x s + y s else x s - y s) k
            (if ε k then x k + t else x k - t) := fun t ↦ funext fun s ↦ by
      by_cases h : s = k <;> simp [h]
    rw [ih (Function.update y k (v k)), ih (Function.update y k (u k)), hup (v k), hup (u k)]
    cases ε k <;> simp <;> ring

private theorem mixedDiff_shift_periodic {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (α : Finset (Fin d)) (u v y : Fin d → ℝ) (k l : Fin d → ℤ) :
    mixedDiff f α (fun s ↦ u s + (k s : ℝ) * (2 * Real.pi))
      (fun s ↦ v s + (k s : ℝ) * (2 * Real.pi))
      (fun s ↦ y s + (l s : ℝ) * (2 * Real.pi)) = mixedDiff f α u v y := by
  rw [mixedDiff_def, mixedDiff_def]
  refine Finset.sum_congr rfl fun β _ ↦ congrArg _ ?_
  have hpt : cornerPoint α β (fun s ↦ u s + (k s : ℝ) * (2 * Real.pi))
      (fun s ↦ v s + (k s : ℝ) * (2 * Real.pi)) (fun s ↦ y s + (l s : ℝ) * (2 * Real.pi)) =
      fun s ↦ cornerPoint α β u v y s + ((if s ∈ α then k s else l s : ℤ) : ℝ) * (2 * Real.pi) :=
    funext fun s ↦ by
      by_cases hsα : s ∈ α
      · by_cases hsβ : s ∈ β <;> simp [hsα, hsβ]
      · simp [hsα]
  rw [hpt, isCoordPeriodic_shift_all hf]

private def splitBucketFlag (x₀ : ℝ) (pos : Bool) (a b : ℝ) (tag : Bool) : Bool := by
  classical
  exact if pos then (if tag then decide (2 * Real.pi < x₀ + b) else decide (x₀ + a < 2 * Real.pi))
    else (if tag then decide (x₀ - b < 0) else decide (0 < x₀ - a))

private theorem splitBucketFlag_eq_true (x₀ : ℝ) (pos : Bool) (a b : ℝ) (tag : Bool) :
    splitBucketFlag x₀ pos a b tag = true ↔
      if pos then (if tag then 2 * Real.pi < x₀ + b else x₀ + a < 2 * Real.pi)
      else (if tag then x₀ - b < 0 else 0 < x₀ - a) := by
  unfold splitBucketFlag
  cases pos <;> cases tag <;> simp

private def splitBucketA (x₀ : ℝ) (pos : Bool) (a b : ℝ) (tag : Bool) : ℝ :=
  if pos then (if tag then max (x₀ + a) (2 * Real.pi) - 2 * Real.pi else x₀ + a)
  else (if tag then x₀ - b + 2 * Real.pi else max (x₀ - b) 0)

private def splitBucketB (x₀ : ℝ) (pos : Bool) (a b : ℝ) (tag : Bool) : ℝ :=
  if pos then (if tag then x₀ + b - 2 * Real.pi else min (x₀ + b) (2 * Real.pi))
  else (if tag then min (x₀ - a) 0 + 2 * Real.pi else x₀ - a)

private theorem splitBucket_diff_eq {x₀ : ℝ} {pos : Bool} {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hper : ∀ t : ℝ, h (t + 2 * Real.pi) = h t) :
    h (if pos then x₀ + b else x₀ - a) - h (if pos then x₀ + a else x₀ - b) =
      (if splitBucketFlag x₀ pos a b false = true then
          h (splitBucketB x₀ pos a b false) - h (splitBucketA x₀ pos a b false) else 0) +
      (if splitBucketFlag x₀ pos a b true = true then
          h (splitBucketB x₀ pos a b true) - h (splitBucketA x₀ pos a b true) else 0) := by
  have hsub : ∀ t : ℝ, h (t - 2 * Real.pi) = h t := fun t ↦ by
    simpa [sub_add_cancel] using (hper (t - 2 * Real.pi)).symm
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, splitBucketFlag_eq_true, splitBucketA, splitBucketB]
    rcases le_or_gt 0 (x₀ - b) with h1 | h1
    · simp [(by linarith : 0 < x₀ - a), not_lt.mpr h1, max_eq_left h1]
    · rcases le_or_gt (x₀ - a) 0 with h2 | h2
      · simp [h1, not_lt.mpr h2, min_eq_left h2, hper]
      · simp [h1, h2, max_eq_right h1.le, min_eq_right h2.le, hper]
        have h0 := hper 0; rw [zero_add] at h0; linarith
  · simp only [↓reduceIte, Bool.false_eq_true, splitBucketFlag_eq_true, splitBucketA, splitBucketB]
    rcases le_or_gt (x₀ + b) (2 * Real.pi) with h1 | h1
    · simp [(by linarith : x₀ + a < 2 * Real.pi), not_lt.mpr h1, min_eq_left h1]
    · rcases le_or_gt (2 * Real.pi) (x₀ + a) with h2 | h2
      · simp [h1, not_lt.mpr h2, max_eq_left h2, hsub]
      · simp [h1, h2, min_eq_right h1.le, max_eq_right h2.le, hsub]
        have h0 := hper 0; rw [zero_add] at h0; linarith

private theorem splitBucket_isTorusIntervalFamily {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx2 : x₀ < 2 * Real.pi)
    (pos : Bool) {m : ℕ} {a b : Fin m → ℝ} (hab : IsHalfTorusIntervalFamily m a b) (tag : Bool) :
    let S : Finset (Fin m) :=
      Finset.univ.filter (fun k ↦ splitBucketFlag x₀ pos (a k) (b k) tag = true)
    let e := S.orderEmbOfFin rfl
    IsTorusIntervalFamily S.card
      (fun r ↦ splitBucketA x₀ pos (a (e r)) (b (e r)) tag)
      (fun r ↦ splitBucketB x₀ pos (a (e r)) (b (e r)) tag) := by
  intro S e; rw [isTorusIntervalFamily_iff]
  refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_⟩
  · have hmem := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl r)).2
    have hk := hab.1 (e r)
    cases pos <;> cases tag <;>
      simp only [splitBucketFlag_eq_true, splitBucketA, splitBucketB, Bool.false_eq_true,
        ↓reduceIte] at hmem ⊢
    · exact ⟨le_max_right _ _, max_lt (by linarith [hk.2.1]) hmem, by linarith [hk.1, hx2]⟩
    · exact ⟨by linarith [hk.2.2, hx0],
        by linarith [lt_min (by linarith [hk.2.1] : x₀ - b (e r) < x₀ - a (e r)) hmem],
        by linarith [min_le_right (x₀ - a (e r)) 0]⟩
    · exact ⟨by linarith [hk.1, hx0], lt_min (by linarith [hk.2.1]) hmem, min_le_right _ _⟩
    · exact ⟨by linarith [le_max_right (x₀ + a (e r)) (2 * Real.pi)],
        by linarith [max_lt (by linarith [hk.2.1] : x₀ + a (e r) < x₀ + b (e r)) hmem],
        by linarith [hk.2.2, hx2]⟩
  · have hdisj := Set.disjoint_left.mp (hab.2 (fun h ↦ hij (e.injective h)))
    change Disjoint _ _; rw [Set.disjoint_left]; intro t hti htj
    cases pos <;> cases tag <;>
      simp only [Set.mem_Ioo, splitBucketA, splitBucketB, Bool.false_eq_true, ↓reduceIte] at hti htj
    · exact hdisj (a := x₀ - t)
        ⟨by linarith [hti.2], by linarith [hti.1, le_max_left (x₀ - b (e i)) 0]⟩
        ⟨by linarith [htj.2], by linarith [htj.1, le_max_left (x₀ - b (e j)) 0]⟩
    · exact hdisj (a := x₀ + 2 * Real.pi - t)
        ⟨by linarith [hti.2, min_le_left (x₀ - a (e i)) 0], by linarith [hti.1]⟩
        ⟨by linarith [htj.2, min_le_left (x₀ - a (e j)) 0], by linarith [htj.1]⟩
    · have hi2 := min_le_left (x₀ + b (e i)) (2 * Real.pi)
      have hj2 := min_le_left (x₀ + b (e j)) (2 * Real.pi)
      exact hdisj (a := t - x₀)
        ⟨by linarith [hti.1], by linarith [hti.2]⟩
        ⟨by linarith [htj.1], by linarith [htj.2]⟩
    · have hi1 := le_max_left (x₀ + a (e i)) (2 * Real.pi)
      have hj1 := le_max_left (x₀ + a (e j)) (2 * Real.pi)
      exact hdisj (a := t + 2 * Real.pi - x₀)
        ⟨by linarith [hti.1], by linarith [hti.2]⟩
        ⟨by linarith [htj.1], by linarith [htj.2]⟩

private def boolBox {d : ℕ} (α : Finset (Fin d)) : Finset (Fin d → Bool) :=
  Fintype.piFinset fun j : Fin d ↦ if j ∈ α then (Finset.univ : Finset Bool) else {false}

private theorem card_boolBox {d : ℕ} (α : Finset (Fin d)) : (boolBox α).card = 2 ^ α.card := by
  rw [boolBox, Fintype.card_piFinset]
  calc (∏ j : Fin d, (if j ∈ α then (Finset.univ : Finset Bool) else {false}).card)
      = ∏ j : Fin d, if j ∈ α then 2 else 1 := Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
    _ = 2 ^ α.card := by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; simp

private theorem mixedDiff_split_boolBox {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (x₀ : Fin d → ℝ) (ε : Fin d → Bool)
    (α : Finset (Fin d)) (u v : Fin d → ℝ) (huv : ∀ j ∈ α, u j < v j) (y : Fin d → ℝ) :
    mixedDiff f α (fun s ↦ if ε s then x₀ s + u s else x₀ s - v s)
      (fun s ↦ if ε s then x₀ s + v s else x₀ s - u s) y =
    ∑ σ ∈ boolBox α,
      if ∀ j ∈ α, splitBucketFlag (x₀ j) (ε j) (u j) (v j) (σ j) = true then
        mixedDiff f α (fun s ↦ splitBucketA (x₀ s) (ε s) (u s) (v s) (σ s))
          (fun s ↦ splitBucketB (x₀ s) (ε s) (u s) (v s) (σ s)) y
      else 0 := by
  induction α using Finset.induction_on generalizing y with
  | empty =>
    have h0 : boolBox (∅ : Finset (Fin d)) = {fun _ ↦ false} := by
      ext σ; simp only [boolBox, Fintype.mem_piFinset, Finset.notMem_empty, ↓reduceIte,
        Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h j ↦ by rw [h]⟩
    simp [h0]
  | @insert k α hk ih =>
    rw [mixedDiff_insert _ hk]
    let h1D : ℝ → ℝ := fun t ↦ mixedDiff f α (fun s ↦ if ε s then x₀ s + u s else x₀ s - v s)
      (fun s ↦ if ε s then x₀ s + v s else x₀ s - u s) (Function.update y k t)
    have h1D_per : ∀ t : ℝ, h1D (t + 2 * Real.pi) = h1D t := fun t ↦ by
      dsimp [h1D]
      have hupd : Function.update y k (t + 2 * Real.pi) =
          fun s ↦ Function.update y k t s + ((if s = k then (1 : ℤ) else 0 : ℤ) : ℝ) *
            (2 * Real.pi) := funext fun s ↦ by by_cases h : s = k <;> simp [h]
      rw [hupd]
      simpa using mixedDiff_shift_periodic hf α (fun s ↦ if ε s then x₀ s + u s else x₀ s - v s)
        (fun s ↦ if ε s then x₀ s + v s else x₀ s - u s) (Function.update y k t) 0
        (fun s ↦ if s = k then 1 else 0)
    change h1D (if ε k then x₀ k + v k else x₀ k - u k) -
      h1D (if ε k then x₀ k + u k else x₀ k - v k) = _
    rw [splitBucket_diff_eq (huv k (Finset.mem_insert_self k α)) h1D_per]
    have hterm : ∀ b : Bool,
        (if splitBucketFlag (x₀ k) (ε k) (u k) (v k) b = true then
          h1D (splitBucketB (x₀ k) (ε k) (u k) (v k) b) -
            h1D (splitBucketA (x₀ k) (ε k) (u k) (v k) b) else 0) =
        ∑ σ ∈ boolBox α,
          if ∀ j ∈ insert k α,
              splitBucketFlag (x₀ j) (ε j) (u j) (v j) (Function.update σ k b j) = true then
            mixedDiff f (insert k α)
              (fun s ↦ splitBucketA (x₀ s) (ε s) (u s) (v s) (Function.update σ k b s))
              (fun s ↦ splitBucketB (x₀ s) (ε s) (u s) (v s) (Function.update σ k b s)) y
          else 0 := fun b ↦ by
      by_cases hmb : splitBucketFlag (x₀ k) (ε k) (u k) (v k) b = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmb h)]; dsimp [h1D]
        have huv' : ∀ j ∈ α, u j < v j := fun j hj ↦ huv j (Finset.mem_insert_of_mem hj)
        rw [ih huv' _, ih huv' _, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hαm : ∀ j ∈ α, splitBucketFlag (x₀ j) (ε j) (u j) (v j) (σ j) = true
        · have hall : ∀ j ∈ insert k α,
              splitBucketFlag (x₀ j) (ε j) (u j) (v j) (Function.update σ k b j) = true := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjα
            · simpa using hmb
            · have hjk : j ≠ k := fun h ↦ hk (h ▸ hjα)
              simpa [hjk] using hαm j hjα
          simp only [eq_true hαm, eq_true hall, ↓reduceIte]; rw [mixedDiff_insert _ hk]
          have hcongr : ∀ t : ℝ, mixedDiff f α
              (fun s ↦ splitBucketA (x₀ s) (ε s) (u s) (v s) (σ s))
              (fun s ↦ splitBucketB (x₀ s) (ε s) (u s) (v s) (σ s)) (Function.update y k t) =
              mixedDiff f α
                (fun s ↦ splitBucketA (x₀ s) (ε s) (u s) (v s) (Function.update σ k b s))
                (fun s ↦ splitBucketB (x₀ s) (ε s) (u s) (v s) (Function.update σ k b s))
                (Function.update y k t) := fun t ↦ by
            rw [mixedDiff_def, mixedDiff_def]
            exact Finset.sum_congr rfl fun β _ ↦ congrArg _ <| congrArg f <| funext fun s ↦ by
              by_cases hsα : s ∈ α
              · have hsk : s ≠ k := fun h ↦ hk (h ▸ hsα)
                by_cases hsβ : s ∈ β <;> simp [hsα, hsβ, hsk]
              · simp [hsα]
          rw [hcongr, hcongr]; simp only [Function.update_self]
        · have hnot : ¬ ∀ j ∈ insert k α,
              splitBucketFlag (x₀ j) (ε j) (u j) (v j) (Function.update σ k b j) = true :=
            fun hall ↦ hαm fun j hjα ↦ by
              have hjk : j ≠ k := fun h ↦ hk (h ▸ hjα)
              simpa [hjk] using hall j (Finset.mem_insert_of_mem hjα)
          simp only [eq_false hαm, eq_false hnot, ↓reduceIte, sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmb)]
        exact (Finset.sum_eq_zero fun σ _ ↦ by
          have hnot : ¬ ∀ j ∈ insert k α,
              splitBucketFlag (x₀ j) (ε j) (u j) (v j) (Function.update σ k b j) = true :=
            fun hall ↦ hmb (by simpa using hall k (Finset.mem_insert_self k α))
          simp only [eq_false hnot, ↓reduceIte]).symm
    rw [hterm false, hterm true]
    have hbox_eq : boolBox (insert k α) =
        (boolBox α).image (fun σ ↦ Function.update σ k false) ∪
          (boolBox α).image (fun σ ↦ Function.update σ k true) := by
      ext τ; simp only [boolBox, Finset.mem_union, Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · intro hτ
        have hrest : ∀ j : Fin d, Function.update τ k false j ∈
            if j ∈ α then (Finset.univ : Finset Bool) else {false} := fun j ↦ by
          by_cases h : j = k
          · subst h; simp [hk]
          · simpa [Finset.mem_insert, h] using hτ j
        cases hτk : τ k
        · exact Or.inl ⟨Function.update τ k false, hrest,
            funext fun j ↦ by by_cases h : j = k <;> simp [h, hτk]⟩
        · exact Or.inr ⟨Function.update τ k false, hrest,
            funext fun j ↦ by by_cases h : j = k <;> simp [h, hτk]⟩
      · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩) <;> intro j <;> by_cases h : j = k
        · subst h; simp
        · simpa [Finset.mem_insert, h] using hσ j
        · subst h; simp
        · simpa [Finset.mem_insert, h] using hσ j
    have hdisj : Disjoint ((boolBox α).image (fun σ ↦ Function.update σ k false))
        ((boolBox α).image (fun σ ↦ Function.update σ k true)) :=
          Finset.disjoint_left.mpr fun τ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      simpa using congrFun heq k
    have hinj : ∀ b : Bool,
        Set.InjOn (fun σ : Fin d → Bool ↦ Function.update σ k b) (↑(boolBox α)) :=
      fun b σ₁ h₁ σ₂ h₂ heq ↦ funext fun j ↦ by
        by_cases h : j = k
        · subst h
          rw [Finset.mem_coe] at h₁ h₂
          have h1 := (Fintype.mem_piFinset.mp h₁) j
          have h2 := (Fintype.mem_piFinset.mp h₂) j
          simp only [hk, ↓reduceIte, Finset.mem_singleton] at h1 h2
          rw [h1, h2]
        · simpa [h] using congrFun heq j
    rw [hbox_eq, Finset.sum_union hdisj, Finset.sum_image (hinj false),
      Finset.sum_image (hinj true)]

/-- For a coordinatewise $2\pi$-periodic function $f$ and positive monotone weight sequences
$\Lambda$, any finite variation sum of $t \mapsto f(x \pm t) - c$ over half-torus interval
families in $[0, \pi]$ is bounded by $2^{|\alpha|} V^\alpha_\Lambda(f)$ with zero index-shift
loss. -/
theorem variationFiniteSum_orthantShift_sub_le {d : ℕ}
    {Λ : Fin d → ℕ → ℝ}
    (hΛ_pos : ∀ j : Fin d, ∀ s : ℕ, 1 ≤ s → 0 < Λ j s)
    (hΛ_mono : ∀ j : Fin d, MonotoneOn (Λ j) (Set.Ici 1))
    {f : (Fin d → ℝ) → ℝ} (hf_per : IsCoordPeriodic f)
    (x : Fin d → ℝ) (ε : Fin d → Bool) (c : ℝ)
    {α : Finset (Fin d)} (hα : α.Nonempty)
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j ∈ α, IsHalfTorusIntervalFamily (m j) (a j) (b j))
    (y : Fin d → ℝ) :
    variationFiniteSum Λ α
      (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - c) m a b y ≤
      (2 : ℝ≥0∞) ^ α.card * indexSetVariation Λ α f := by
  let x₀ : Fin d → ℝ := fun s ↦ torusMod (x s)
  let y₀ : Fin d → ℝ := fun s ↦ torusMod (if ε s then x₀ s + y s else x₀ s - y s)
  have hy₀_mem : y₀ ∈ torusCube d := mem_torusCube_iff.mpr fun s ↦
    ⟨(torusMod_bounds _).1, (torusMod_bounds _).2.le⟩
  have hterm_le : ∀ g ∈ boxIndexFinset α m,
      ENNReal.ofReal
        (|mixedDiff (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - c) α
            (selectEndpoint a g) (selectEndpoint b g) y| / ∏ j ∈ α, |Λ j (g j + 1)|) ≤
      ∑ σ ∈ boolBox α,
        if ∀ j ∈ α,
            splitBucketFlag (x₀ j) (ε j) (selectEndpoint a g j) (selectEndpoint b g j) (σ j) = true
        then ENNReal.ofReal (|mixedDiff f α
          (fun s ↦ splitBucketA (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
          (fun s ↦ splitBucketB (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
          y₀| / ∏ j ∈ α, |Λ j (g j + 1)|)
        else 0 := fun g hg ↦ by
    have hg_lt := (mem_boxIndexFinset_iff.mp hg).1
    have huv : ∀ j ∈ α, selectEndpoint a g j < selectEndpoint b g j := fun j hj ↦ by
      rw [selectEndpoint_apply_of_lt a g (hg_lt j hj), selectEndpoint_apply_of_lt b g (hg_lt j hj)]
      exact ((hab j hj).1 ⟨g j, hg_lt j hj⟩).2.1
    have hshift :
        |mixedDiff (fun t ↦ f (fun s ↦ if ε s then x s + t s else x s - t s) - c) α
          (selectEndpoint a g) (selectEndpoint b g) y| =
        |mixedDiff f α
          (fun s ↦ if ε s then x₀ s + selectEndpoint a g s else x₀ s - selectEndpoint b g s)
          (fun s ↦ if ε s then x₀ s + selectEndpoint b g s
            else x₀ s - selectEndpoint a g s) y₀| := by
      rw [mixedDiff_sub_const _ c hα, mixedDiff_orthantShift, abs_mul,
        show |∏ j ∈ α, if ε j then (1 : ℝ) else -1| = 1 by
          rw [Finset.abs_prod]; exact Finset.prod_eq_one fun j _ ↦ by cases ε j <;> simp,
        one_mul]
      congr 1
      have h1 := mixedDiff_shift_periodic hf_per α
        (fun s ↦ if ε s then x s + selectEndpoint a g s else x s - selectEndpoint b g s)
        (fun s ↦ if ε s then x s + selectEndpoint b g s else x s - selectEndpoint a g s)
        (fun s ↦ if ε s then x s + y s else x s - y s)
        (fun s ↦ torusShift (x s))
        (fun s ↦ torusShift (x s) + torusShift (if ε s then x₀ s + y s else x₀ s - y s))
      rw [← h1]
      congr 1 <;> ext s <;> cases hε : ε s <;> simp [hε, x₀, y₀, torusMod] <;> ring
    rw [hshift, mixedDiff_split_boolBox hf_per x₀ ε α _ _ huv y₀]
    let term : (Fin d → Bool) → ℝ := fun σ ↦
      if ∀ j ∈ α,
          splitBucketFlag (x₀ j) (ε j) (selectEndpoint a g j) (selectEndpoint b g j) (σ j) = true
      then mixedDiff f α
        (fun s ↦ splitBucketA (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
        (fun s ↦ splitBucketB (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s)) y₀
      else 0
    have htri : |∑ σ ∈ boolBox α, term σ| / (∏ j ∈ α, |Λ j (g j + 1)|) ≤
        ∑ σ ∈ boolBox α,
          if ∀ j ∈ α,
              splitBucketFlag (x₀ j) (ε j) (selectEndpoint a g j) (selectEndpoint b g j)
                (σ j) = true
          then |mixedDiff f α
            (fun s ↦ splitBucketA (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
            (fun s ↦ splitBucketB (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
            y₀| / ∏ j ∈ α, |Λ j (g j + 1)|
          else 0 := by
      refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).trans ?_
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_le_sum fun σ _ ↦ by dsimp [term]; split_ifs <;> simp [div_eq_mul_inv]
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ by split_ifs <;> positivity)]
    exact Finset.sum_le_sum fun σ _ ↦ by split_ifs <;> simp
  rw [variationFiniteSum_def]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [Finset.sum_comm]
  have hbucket : ∀ σ ∈ boolBox α,
      (∑ g ∈ boxIndexFinset α m,
        if ∀ j ∈ α,
            splitBucketFlag (x₀ j) (ε j) (selectEndpoint a g j) (selectEndpoint b g j) (σ j) = true
        then ENNReal.ofReal (|mixedDiff f α
          (fun s ↦ splitBucketA (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
          (fun s ↦ splitBucketB (x₀ s) (ε s) (selectEndpoint a g s) (selectEndpoint b g s) (σ s))
          y₀| / ∏ j ∈ α, |Λ j (g j + 1)|)
        else 0) ≤ indexSetVariation Λ α f := by
    intro σ _
    let S : ∀ j : Fin d, Finset (Fin (m j)) := fun j ↦
      Finset.univ.filter (fun k ↦ splitBucketFlag (x₀ j) (ε j) (a j k) (b j k) (σ j) = true)
    let mσ : Fin d → ℕ := fun j ↦ if j ∈ α then (S j).card else 0
    let aσ : ∀ j : Fin d, Fin (mσ j) → ℝ := fun j r ↦
      if hj : j ∈ α then splitBucketA (x₀ j) (ε j)
        (a j ((S j).orderEmbOfFin rfl (Fin.cast (by simp [mσ, hj]) r)))
        (b j ((S j).orderEmbOfFin rfl (Fin.cast (by simp [mσ, hj]) r))) (σ j) else 0
    let bσ : ∀ j : Fin d, Fin (mσ j) → ℝ := fun j r ↦
      if hj : j ∈ α then splitBucketB (x₀ j) (ε j)
        (a j ((S j).orderEmbOfFin rfl (Fin.cast (by simp [mσ, hj]) r)))
        (b j ((S j).orderEmbOfFin rfl (Fin.cast (by simp [mσ, hj]) r))) (σ j) else 0
    have hfamσ : ∀ j : Fin d, IsTorusIntervalFamily (mσ j) (aσ j) (bσ j) := fun j ↦ by
      rw [isTorusIntervalFamily_iff]
      by_cases hj : j ∈ α
      · have hbase := isTorusIntervalFamily_iff.mp (splitBucket_isTorusIntervalFamily
          (torusMod_bounds (x j)).1 (torusMod_bounds (x j)).2 (ε j) (hab j hj) (σ j))
        have hcard : mσ j = (S j).card := ite_eq_left_iff.mpr fun h ↦ absurd hj h
        refine ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
        · simpa only [aσ, bσ, hj, ↓reduceDIte] using hbase.1 (Fin.cast hcard r)
        · have hne : Fin.cast hcard r₁ ≠ Fin.cast hcard r₂ :=
            fun heq ↦ hr (Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val heq))
          simpa only [aσ, bσ, hj, ↓reduceDIte] using hbase.2 hne
      · have hm0 : mσ j = 0 := by simp [mσ, hj]
        exact ⟨fun r ↦ absurd r.isLt (by omega), fun r ↦ absurd r.isLt (by omega)⟩
    let lift : (Fin d → ℕ) → (Fin d → ℕ) := fun g' j ↦
      if h : j ∈ α ∧ g' j < (S j).card then ((S j).orderEmbOfFin rfl ⟨g' j, h.2⟩).val else 0
    let filt := (boxIndexFinset α m).filter fun g ↦
      ∀ j ∈ α,
        splitBucketFlag (x₀ j) (ε j) (selectEndpoint a g j) (selectEndpoint b g j) (σ j) = true
    have hfilt_eq : filt = (boxIndexFinset α mσ).image lift := by
      ext g; simp only [filt, Finset.mem_filter, Finset.mem_image, mem_boxIndexFinset_iff]
      constructor
      · rintro ⟨⟨hg_lt, hg_out⟩, hg_mem⟩
        have hex : ∀ j ∈ α, ∃ r : Fin (S j).card, ((S j).orderEmbOfFin rfl r).val = g j := by
          intro j hj
          have hkS : (⟨g j, hg_lt j hj⟩ : Fin (m j)) ∈ Set.range ((S j).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; simp only [S, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_univ, true_and]
            have h1 := hg_mem j hj
            rwa [selectEndpoint_apply_of_lt a g (hg_lt j hj),
              selectEndpoint_apply_of_lt b g (hg_lt j hj)] at h1
          rcases hkS with ⟨r, hr⟩; exact ⟨r, congrArg Fin.val hr⟩
        let g' : Fin d → ℕ := fun j ↦ if hj : j ∈ α then (Classical.choose (hex j hj)).val else 0
        refine ⟨g', ⟨fun j hj ↦ by
            simp only [g', hj, ↓reduceDIte, mσ]; exact (Classical.choose (hex j hj)).isLt,
          fun j hj ↦ by simp [g', hj]⟩, funext fun j ↦ ?_⟩
        by_cases hj : j ∈ α
        · have hlt' : g' j < (S j).card := by
            simp only [g', hj, ↓reduceDIte]; exact (Classical.choose (hex j hj)).isLt
          simp only [lift, hj, hlt', and_self, ↓reduceDIte]
          have hc : (⟨g' j, hlt'⟩ : Fin (S j).card) = Classical.choose (hex j hj) :=
            Fin.ext (by simp [g', hj])
          exact hc.symm ▸ Classical.choose_spec (hex j hj)
        · simp [lift, hj, hg_out j hj]
      · rintro ⟨g', ⟨hg'_lt, _⟩, rfl⟩
        refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ by simp [lift, hj]⟩, fun j hj ↦ ?_⟩
        · have hlt' : g' j < (S j).card := by simpa [mσ, hj] using hg'_lt j hj
          simp only [lift, hj, hlt', and_self, ↓reduceDIte]
          exact ((S j).orderEmbOfFin rfl ⟨g' j, hlt'⟩).isLt
        · have hlt' : g' j < (S j).card := by simpa [mσ, hj] using hg'_lt j hj
          have hltm : lift g' j < m j := by
            simp only [lift, hj, hlt', and_self, ↓reduceDIte]
            exact ((S j).orderEmbOfFin rfl ⟨g' j, hlt'⟩).isLt
          rw [selectEndpoint_apply_of_lt a (lift g') hltm,
            selectEndpoint_apply_of_lt b (lift g') hltm]
          have hfeq : (⟨lift g' j, hltm⟩ : Fin (m j)) = (S j).orderEmbOfFin rfl ⟨g' j, hlt'⟩ :=
            Fin.ext (by simp [lift, hj, hlt'])
          exact hfeq.symm ▸
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (S j) rfl ⟨g' j, hlt'⟩)).2
    have hlift_inj : Set.InjOn lift (↑(boxIndexFinset α mσ)) := fun g₁ h₁ g₂ h₂ heq ↦ by
      rw [Finset.mem_coe, mem_boxIndexFinset_iff] at h₁ h₂
      ext j; by_cases hj : j ∈ α
      · have h1 : g₁ j < (S j).card := by simpa [mσ, hj] using h₁.1 j hj
        have h2 : g₂ j < (S j).card := by simpa [mσ, hj] using h₂.1 j hj
        have hj_eq := congrFun heq j
        simp only [lift, hj, h1, h2, and_self, ↓reduceDIte] at hj_eq
        exact congrArg Fin.val (((S j).orderEmbOfFin rfl).injective (Fin.ext hj_eq))
      · rw [h₁.2 j hj, h₂.2 j hj]
    rw [← Finset.sum_filter]; change ∑ g ∈ filt, _ ≤ _
    rw [hfilt_eq, Finset.sum_image hlift_inj]
    refine (Finset.sum_le_sum fun g' hg' ↦ ?_).trans
      (by rw [← variationFiniteSum_def]
          exact variationFiniteSum_le_indexSetVariation Λ α f hfamσ hy₀_mem)
    rw [mem_boxIndexFinset_iff] at hg'
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_eq : mixedDiff f α
        (fun s ↦ splitBucketA (x₀ s) (ε s) (selectEndpoint a (lift g') s)
          (selectEndpoint b (lift g') s) (σ s))
        (fun s ↦ splitBucketB (x₀ s) (ε s) (selectEndpoint a (lift g') s)
          (selectEndpoint b (lift g') s) (σ s))
        y₀ = mixedDiff f α (selectEndpoint aσ g') (selectEndpoint bσ g') y₀ := by
      rw [mixedDiff_def, mixedDiff_def]
      refine Finset.sum_congr rfl fun β _ ↦ congrArg _ <| congrArg f <| funext fun s ↦ ?_
      by_cases hsα : s ∈ α
      · have hlt' : g' s < (S s).card := by simpa [mσ, hsα] using hg'.1 s hsα
        have hltm : lift g' s < m s := by
          simp only [lift, hsα, hlt', and_self, ↓reduceDIte]
          exact ((S s).orderEmbOfFin rfl ⟨g' s, hlt'⟩).isLt
        have hfeq : (⟨lift g' s, hltm⟩ : Fin (m s)) = (S s).orderEmbOfFin rfl ⟨g' s, hlt'⟩ :=
          Fin.ext (by simp [lift, hsα, hlt'])
        have hcast : Fin.cast (by simp [mσ, hsα]) ⟨g' s, hg'.1 s hsα⟩ = ⟨g' s, hlt'⟩ := rfl
        by_cases hsβ : s ∈ β
        · simp only [cornerPoint_apply_of_mem_of_mem hsα hsβ,
            selectEndpoint_apply_of_lt a (lift g') hltm,
            selectEndpoint_apply_of_lt b (lift g') hltm,
            selectEndpoint_apply_of_lt bσ g' (hg'.1 s hsα),
            bσ, hsα, ↓reduceDIte, hfeq, hcast]
        · simp only [cornerPoint_apply_of_mem_of_notMem hsα hsβ,
            selectEndpoint_apply_of_lt a (lift g') hltm,
            selectEndpoint_apply_of_lt b (lift g') hltm,
            selectEndpoint_apply_of_lt aσ g' (hg'.1 s hsα),
            aσ, hsα, ↓reduceDIte, hfeq, hcast]
      · simp [hsα]
    rw [hdiff_eq]
    refine div_le_div_of_nonneg_left (abs_nonneg _)
      (Finset.prod_pos fun j _ ↦ abs_pos.mpr (hΛ_pos j _ (Nat.succ_pos _)).ne') ?_
    gcongr with j hj
    · exact (hΛ_pos j _ (Nat.succ_pos _)).le
    · have hlt' : g' j < (S j).card := by simpa [mσ, hj] using hg'.1 j hj
      have hle_val : g' j ≤ lift g' j := by
        simp only [lift, hj, hlt', and_self, ↓reduceDIte]
        exact strictMono_fin_id_le ((S j).orderEmbOfFin rfl) ⟨g' j, hlt'⟩
      exact hΛ_mono j (Set.mem_Ici.mpr (Nat.succ_pos _)) (Set.mem_Ici.mpr (Nat.succ_pos _))
        (Nat.succ_le_succ hle_val)
  calc (∑ σ ∈ boolBox α, _)
      ≤ ∑ _σ ∈ boolBox α, indexSetVariation Λ α f := Finset.sum_le_sum hbucket
    _ = ((boolBox α).card : ℝ≥0∞) * indexSetVariation Λ α f := by simp
    _ = (2 : ℝ≥0∞) ^ α.card * indexSetVariation Λ α f := by rw [card_boolBox]; norm_cast

end LambdaVariation

end
end
