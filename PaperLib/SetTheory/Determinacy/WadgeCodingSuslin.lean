module

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.Wadge
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.Descriptive.SuslinBaire

/-!
# Wadge Comparison Games, Martin–Monk for `<_W`, and Moschovakis's Coding Lemma

Under standard Lean axioms, descriptive set theory and determinacy foundations over Baire space
$\mathbb{N}^\omega$:
1. **Wadge comparison game and Wadge's lemma (`Descriptive`)**:
   Player II's pass/output comparison game `wadgePayoff X Y`, Borel measurability of
   `wadgePayoff X Y` for Borel `X, Y`, continuous reduction extraction
   (`wadgeReducible_of_winningTwo_wadgePayoff`, `wadgeReducible_compl_of_winningOne_wadgePayoff`),
   and Wadge's semi-linear ordering lemma (`wadgeReducible_or_compl_of_isDetermined`), complementing
   Borel Wadge semi-linearity in `ProjectiveDeterminacy`.
2. **Martin–Monk well-foundedness of `<_W` and Borel Wadge rank (`Descriptive`)**:
   `not_exists_wadgeStrictLT_descending`, `wellFoundedOn_wadgeStrictLT`,
   `wellFoundedOn_wadgeStrictLT_of_determinacy`, `wellFoundedOn_wadgeStrictLT_measurableSet`,
   and the ordinal rank `borelWadgeRank` on Borel sets with concrete rank witnesses.
3. **Moschovakis prewellorderings, coding systems, and the Coding Lemma (`Descriptive`)**:
   `IsPrewellordering`, `IsUniversalFor`, `IsBoldfaceAdequate`, `IsCodingSystem`, Kleene's
   recursion theorem (`IsCodingSystem.exists_recursion_code`), `HasPrewellorderingBoundedness`,
   `hasPrewellorderingBoundedness_of_not_analyticSet`, `moschovakis_coding_lemma`,
   `moschovakis_coding_lemma_global`, the universal analytic coding system
   `isCodingSystem_analyticSet`, and the non-degenerate witness `exists_moschovakis_coding_witness`.
-/

public section

open scoped Cardinal Topology
open Cardinal Filter Function MeasureTheory PiNat Set TopologicalSpace Topology

namespace Descriptive

private lemma isOpen_preimage_eq_nat {X : Type*} [TopologicalSpace X] {f : X → ℕ}
    (hf : Continuous f) (c : ℕ) : IsOpen {x : X | f x = c} :=
  (isOpen_discrete ({c} : Set ℕ)).preimage hf

private lemma isOpen_preimage_ne_nat {X : Type*} [TopologicalSpace X] {f : X → ℕ}
    (hf : Continuous f) (c : ℕ) : IsOpen {x : X | f x ≠ c} :=
  (isOpen_discrete ({c}ᶜ : Set ℕ)).preimage hf

/-! ### 1. Wadge Comparison Game and Wadge's Lemma -/

section WadgeComparisonGame

/-- Next index `m ≥ start` where `w m ≠ 0`, defaulting to `start` if none exists. -/
noncomputable def wadgeNextNonzero (w : ℕ → ℕ) (start : ℕ) : ℕ :=
  @dite _ (∃ m : ℕ, start ≤ m ∧ w m ≠ 0) (Classical.propDecidable _)
    (fun h ↦ Nat.find h) (fun _ ↦ start)

/-- Index of the `k`-th nonzero output move of Player II's raw move stream `w : ℕ → ℕ`. -/
noncomputable def wadgeStep (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => wadgeNextNonzero w 0
  | k + 1 => wadgeNextNonzero w (wadgeStep w k + 1)

/-- Player II emits infinitely many nonzero output moves in the play `z : ℕ → ℕ`. -/
def wadgeHasInfOutputs (z : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ z (2 * m + 1) ≠ 0

lemma wadgeHasInfOutputs_def (z : ℕ → ℕ) :
    wadgeHasInfOutputs z = ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ z (2 * m + 1) ≠ 0 := propext Iff.rfl

@[simp, grind =] lemma wadgeHasInfOutputs_iff {z : ℕ → ℕ} :
    wadgeHasInfOutputs z ↔ ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ z (2 * m + 1) ≠ 0 := Iff.rfl

/-- Decoded output sequence `y : ℕ → ℕ` produced by Player II in the play `z : ℕ → ℕ`
(converting nonzero move `m + 1` to `m`). -/
noncomputable def wadgeDecode (z : ℕ → ℕ) (k : ℕ) : ℕ :=
  oddSubseq z (wadgeStep (oddSubseq z) k) - 1

lemma wadgeDecode_def (z : ℕ → ℕ) :
    wadgeDecode z = fun k ↦ oddSubseq z (wadgeStep (oddSubseq z) k) - 1 := by
  funext k; rw [wadgeDecode]

@[simp, grind =] lemma wadgeDecode_apply (z : ℕ → ℕ) (k : ℕ) :
    wadgeDecode z k = oddSubseq z (wadgeStep (oddSubseq z) k) - 1 := by rw [wadgeDecode]

/-- **Wadge comparison game payoff**: Player I plays `x = evenSubseq z` and Player II plays raw
moves `w = oddSubseq z` (`0` = pass, `k + 1` = output `k`). Player I wins iff either Player II
passes cofinitely often (`¬ wadgeHasInfOutputs z`) or `(x ∈ X ↔ wadgeDecode z ∉ Y)`. -/
def wadgePayoff (X Y : Set (ℕ → ℕ)) : Set (ℕ → ℕ) :=
  {z : ℕ → ℕ | wadgeHasInfOutputs z → (evenSubseq z ∈ X ↔ wadgeDecode z ∉ Y)}

lemma wadgePayoff_def (X Y : Set (ℕ → ℕ)) :
    wadgePayoff X Y =
      {z : ℕ → ℕ | wadgeHasInfOutputs z → (evenSubseq z ∈ X ↔ wadgeDecode z ∉ Y)} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_wadgePayoff_iff {X Y : Set (ℕ → ℕ)} {z : ℕ → ℕ} :
    z ∈ wadgePayoff X Y ↔
      (wadgeHasInfOutputs z → (evenSubseq z ∈ X ↔ wadgeDecode z ∉ Y)) := Iff.rfl

private lemma wadgeNextNonzero_eq_find {w : ℕ → ℕ} {start : ℕ}
    (h : ∃ m : ℕ, start ≤ m ∧ w m ≠ 0) : wadgeNextNonzero w start = Nat.find h := by
  unfold wadgeNextNonzero; split_ifs; rfl

private lemma wadgeNextNonzero_spec {w : ℕ → ℕ} {start : ℕ}
    (h : ∃ m : ℕ, start ≤ m ∧ w m ≠ 0) :
    start ≤ wadgeNextNonzero w start ∧ w (wadgeNextNonzero w start) ≠ 0 := by
  rw [wadgeNextNonzero_eq_find h]; exact Nat.find_spec h

private lemma wadgeNextNonzero_congr {w₁ w₂ : ℕ → ℕ} {start : ℕ}
    (h : ∃ m : ℕ, start ≤ m ∧ w₁ m ≠ 0)
    (heq : ∀ i ≤ wadgeNextNonzero w₁ start, w₁ i = w₂ i) :
    wadgeNextNonzero w₂ start = wadgeNextNonzero w₁ start := by
  have h1 := wadgeNextNonzero_spec h
  have h2 : ∃ m : ℕ, start ≤ m ∧ w₂ m ≠ 0 :=
    ⟨wadgeNextNonzero w₁ start, h1.1, by rw [← heq _ le_rfl]; exact h1.2⟩
  rw [wadgeNextNonzero_eq_find h, wadgeNextNonzero_eq_find h2]
  refine le_antisymm (Nat.find_min' h2 ⟨by rw [← wadgeNextNonzero_eq_find h]; exact h1.1,
    by rw [← wadgeNextNonzero_eq_find h, ← heq _ le_rfl]; exact h1.2⟩) (Nat.find_min' h ?_)
  have hsp := Nat.find_spec h2
  have hle : Nat.find h2 ≤ wadgeNextNonzero w₁ start :=
    Nat.find_min' h2 ⟨h1.1, by rw [← heq _ le_rfl]; exact h1.2⟩
  exact ⟨hsp.1, by rw [heq _ hle]; exact hsp.2⟩

private lemma wadgeStep_congr {w₁ w₂ : ℕ → ℕ}
    (hw₁ : ∀ s : ℕ, ∃ m : ℕ, s ≤ m ∧ w₁ m ≠ 0) (k : ℕ)
    (heq : ∀ i ≤ wadgeStep w₁ k, w₁ i = w₂ i) : wadgeStep w₂ k = wadgeStep w₁ k := by
  induction k with
  | zero => exact wadgeNextNonzero_congr (hw₁ 0) heq
  | succ k ih =>
    have hle_step : wadgeStep w₁ k ≤ wadgeStep w₁ (k + 1) := by
      have h := wadgeNextNonzero_spec (hw₁ (wadgeStep w₁ k + 1))
      change wadgeStep w₁ k ≤ wadgeNextNonzero w₁ (wadgeStep w₁ k + 1); omega
    have hprev : wadgeStep w₂ k = wadgeStep w₁ k := ih fun i hi ↦ heq i (hi.trans hle_step)
    change wadgeNextNonzero w₂ (wadgeStep w₂ k + 1) = wadgeNextNonzero w₁ (wadgeStep w₁ k + 1)
    rw [hprev]; exact wadgeNextNonzero_congr (hw₁ (wadgeStep w₁ k + 1)) heq

private lemma wadgeStep_succ_seq (y : ℕ → ℕ) (k : ℕ) :
    wadgeStep (fun n ↦ y n + 1) k = k := by
  induction k with
  | zero =>
    have h : ∃ m : ℕ, 0 ≤ m ∧ y m + 1 ≠ 0 := ⟨0, le_rfl, Nat.succ_ne_zero _⟩
    change wadgeNextNonzero (fun n ↦ y n + 1) 0 = 0
    rw [wadgeNextNonzero_eq_find h]
    exact le_antisymm (Nat.find_min' h ⟨le_rfl, Nat.succ_ne_zero _⟩) (Nat.zero_le _)
  | succ k ih =>
    have h : ∃ m : ℕ, wadgeStep (fun n ↦ y n + 1) k + 1 ≤ m ∧ y m + 1 ≠ 0 :=
      ⟨k + 1, by rw [ih], Nat.succ_ne_zero _⟩
    change wadgeNextNonzero (fun n ↦ y n + 1) (wadgeStep (fun n ↦ y n + 1) k + 1) = k + 1
    rw [wadgeNextNonzero_eq_find h]
    refine le_antisymm (Nat.find_min' h ⟨by rw [ih], Nat.succ_ne_zero _⟩) ?_
    have hsp := (Nat.find_spec h).1
    omega

private lemma measurableSet_wadgeHasInfOutputs :
    MeasurableSet {z : ℕ → ℕ | wadgeHasInfOutputs z} := by
  have heq : {z : ℕ → ℕ | wadgeHasInfOutputs z} =
      ⋂ k : ℕ, ⋃ m : {m : ℕ // k ≤ m}, {z : ℕ → ℕ | z (2 * m.1 + 1) ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, wadgeHasInfOutputs_iff, mem_iInter, mem_iUnion, Subtype.exists,
      exists_prop]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
    (isOpen_preimage_ne_nat (continuous_apply (2 * m.1 + 1)) 0).measurableSet

private lemma continuous_wadgeDecode_subtype :
    Continuous (fun z : {z : ℕ → ℕ | wadgeHasInfOutputs z} ↦ wadgeDecode z.1) := by
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
  let M := wadgeStep (oddSubseq z.1) k
  let U : Set (ℕ → ℕ) := ⋂ i : Fin (2 * M + 2), {z' : ℕ → ℕ | z' i.1 = z.1 i.1}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_preimage_eq_nat (continuous_apply i.1) (z.1 i.1)
  have hnhds : Subtype.val ⁻¹' U ∈ 𝓝 z :=
    (hU_open.preimage continuous_subtype_val).mem_nhds (mem_iInter.mpr fun _ ↦ rfl)
  have hev : ∀ᶠ z' : {z : ℕ → ℕ | wadgeHasInfOutputs z} in 𝓝 z,
      wadgeDecode z'.1 k = wadgeDecode z.1 k := by
    filter_upwards [hnhds] with z' hz'
    have hodd : ∀ i ≤ M, oddSubseq z.1 i = oddSubseq z'.1 i := fun i hi ↦
      (mem_iInter.mp hz' ⟨2 * i + 1, by omega⟩).symm
    have hstep : wadgeStep (oddSubseq z'.1) k = M := wadgeStep_congr z.2 k hodd
    simp only [wadgeDecode_apply, hstep]
    rw [← hodd M le_rfl]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- If `X, Y ⊆ (ℕ → ℕ)` are Borel measurable, then `wadgePayoff X Y` is Borel measurable. -/
theorem measurableSet_wadgePayoff {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) : MeasurableSet (wadgePayoff X Y) := by
  let H : Set (ℕ → ℕ) := {z : ℕ → ℕ | wadgeHasInfOutputs z}
  have hH : MeasurableSet H := measurableSet_wadgeHasInfOutputs
  have hY_H : MeasurableSet (H ∩ wadgeDecode ⁻¹' Y) := by
    have himg : Subtype.val '' ((fun z : H ↦ wadgeDecode z.1) ⁻¹' Y) = H ∩ wadgeDecode ⁻¹' Y := by
      ext z; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff]; tauto
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe hH).measurableSet_image.mpr
      (continuous_wadgeDecode_subtype.measurable hY)
  have hX_H : MeasurableSet (H ∩ evenSubseq ⁻¹' X) := hH.inter (continuous_evenSubseq.measurable hX)
  have heq : wadgePayoff X Y = Hᶜ ∪ symmDiff (H ∩ evenSubseq ⁻¹' X) (H ∩ wadgeDecode ⁻¹' Y) := by
    ext z
    simp only [mem_wadgePayoff_iff, mem_union, mem_compl_iff, mem_symmDiff, mem_inter_iff,
      mem_preimage]
    change (wadgeHasInfOutputs z → (evenSubseq z ∈ X ↔ wadgeDecode z ∉ Y)) ↔
      ¬ wadgeHasInfOutputs z ∨
      ((wadgeHasInfOutputs z ∧ evenSubseq z ∈ X) ∧ ¬ (wadgeHasInfOutputs z ∧ wadgeDecode z ∈ Y)) ∨
      ((wadgeHasInfOutputs z ∧ wadgeDecode z ∈ Y) ∧ ¬ (wadgeHasInfOutputs z ∧ evenSubseq z ∈ X))
    tauto
  rw [heq]; exact hH.compl.union (hX_H.symmDiff hY_H)

/-- For Borel measurable sets `X, Y ⊆ (ℕ → ℕ)`, the Wadge comparison game `wadgePayoff X Y` is
determined. -/
theorem isDetermined_wadgePayoff_of_measurableSet {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) : IsDetermined (wadgePayoff X Y) :=
  borel_determinacy (measurableSet_wadgePayoff hX hY)

/-- If Player II has a winning strategy in `wadgePayoff X Y`, then `WadgeReducible X Y`. -/
theorem wadgeReducible_of_winningTwo_wadgePayoff {X Y : Set (ℕ → ℕ)}
    (h : ∃ τ : PlayerTwoStrategy ℕ, IsWinningTwo (wadgePayoff X Y) τ) : WadgeReducible X Y := by
  rcases h with ⟨τ, hτ⟩
  let f : (ℕ → ℕ) → (ℕ → ℕ) := fun x ↦ wadgeDecode (playAgainstTwo τ x)
  have hinf (x : ℕ → ℕ) : wadgeHasInfOutputs (playAgainstTwo τ x) := by
    have hwin := isWinningTwo_iff_forall_playAgainstTwo.mp hτ x
    simp only [mem_wadgePayoff_iff, not_imp] at hwin; exact hwin.1
  have hf_cont : Continuous f := by
    refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
    let z := playAgainstTwo τ x; let M := wadgeStep (oddSubseq z) k
    have hU : IsOpen (⋂ i : Fin (M + 1), {x' : ℕ → ℕ | x' i.1 = x i.1}) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_preimage_eq_nat (continuous_apply i.1) (x i.1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU.mem_nhds (mem_iInter.mpr fun _ ↦ rfl)] with x' hx'
    have hodd : ∀ i ≤ M, oddSubseq z i = oddSubseq (playAgainstTwo τ x') i := fun i hi ↦
      playAgainstTwo_two_mul_add_one_congr τ fun j hj ↦
        (mem_iInter.mp hx' ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩).symm
    have hstep : wadgeStep (oddSubseq (playAgainstTwo τ x')) k = M :=
      wadgeStep_congr (hinf x) k hodd
    simp only [f, wadgeDecode_apply, hstep]; rw [← hodd M le_rfl]
  refine ⟨f, hf_cont, Set.ext fun x ↦ ?_⟩
  have hwin := isWinningTwo_iff_forall_playAgainstTwo.mp hτ x
  simp only [mem_wadgePayoff_iff, evenSubseq_playAgainstTwo, not_imp] at hwin
  change f x ∈ Y ↔ x ∈ X; tauto

/-- If Player I has a winning strategy in `wadgePayoff X Y`, then `WadgeReducible Y Xᶜ`. -/
theorem wadgeReducible_compl_of_winningOne_wadgePayoff {X Y : Set (ℕ → ℕ)}
    (h : ∃ σ : PlayerOneStrategy ℕ, IsWinningOne (wadgePayoff X Y) σ) :
    WadgeReducible Y Xᶜ := by
  rcases h with ⟨σ, hσ⟩
  let g : (ℕ → ℕ) → (ℕ → ℕ) := fun y ↦ evenSubseq (playAgainstOne σ (fun n ↦ y n + 1))
  have hg_con : IsContractiveMap g :=
    isContractiveMap_iff_forall_apply_congr.mpr fun y₁ y₂ k hy ↦
      playAgainstOne_two_mul_congr σ fun i hi ↦ by
        have heq : y₁ i = y₂ i := by
          have hget := congrArg (fun l ↦ l[i]?) hy
          rw [List.getElem?_eq_getElem (by rw [length_seqPrefix]; exact hi),
            List.getElem?_eq_getElem (by rw [length_seqPrefix]; exact hi),
            getElem_seqPrefix, getElem_seqPrefix] at hget
          exact Option.some.inj hget
        simp [heq]
  refine ⟨g, hg_con.continuous, Set.ext fun y ↦ ?_⟩
  let b : ℕ → ℕ := fun n ↦ y n + 1
  let z := playAgainstOne σ b
  have hwin := isWinningOne_iff_forall_playAgainstOne.mp hσ b
  have hinf : wadgeHasInfOutputs z := fun k ↦ by
    refine ⟨k, le_rfl, ?_⟩
    change playAgainstOne σ b (2 * k + 1) ≠ 0
    rw [playAgainstOne_two_mul_add_one]
    exact Nat.succ_ne_zero _
  have hdec : wadgeDecode z = y := by
    ext k
    have hodd : oddSubseq z = b := oddSubseq_playAgainstOne σ b
    simp only [wadgeDecode_apply, hodd, wadgeStep_succ_seq, b, Nat.add_sub_cancel]
  have hiff := hwin hinf
  rw [hdec] at hiff
  change g y ∈ Xᶜ ↔ y ∈ Y
  simp only [mem_compl_iff]
  tauto

/-- **Wadge's Semi-Linear Ordering Lemma**: whenever `wadgePayoff X Y` is determined, either
`WadgeReducible X Y` or `WadgeReducible Y Xᶜ`. -/
theorem wadgeReducible_or_compl_of_isDetermined {X Y : Set (ℕ → ℕ)}
    (h : IsDetermined (wadgePayoff X Y)) :
    WadgeReducible X Y ∨ WadgeReducible Y Xᶜ := by
  rcases isDetermined_iff.mp h with h1 | h2
  · exact Or.inr (wadgeReducible_compl_of_winningOne_wadgePayoff h1)
  · exact Or.inl (wadgeReducible_of_winningTwo_wadgePayoff h2)

end WadgeComparisonGame

/-! ### 2. Martin–Monk Well-Foundedness of `WadgeStrictLT` and Borel Wadge Rank -/

section MartinMonkWadge

private def wadgeMmChain {A : Type*} (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A)) (z : ℕ → Bool) :
    ℕ → ℕ → ℕ → A
  | 0, _, _ => d
  | m + 1, n, i => f n (z n) (wadgeMmChain d f z m (n + 1)) i

private lemma wadgeMmChain_eq_of_lt {A : Type*} (d : A) {f : ℕ → Bool → (ℕ → A) → (ℕ → A)}
    (hf : ∀ n b, IsContractiveMap (f n b)) (z : ℕ → Bool) :
    ∀ {k m : ℕ}, k ≤ m → ∀ (n i : ℕ), i < k →
      wadgeMmChain d f z m n i = wadgeMmChain d f z k n i
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, m + 1, hkm, n, i, hi => by
    have hk_le : k ≤ m := Nat.le_of_succ_le_succ hkm
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp hi
    have hpref : seqPrefix (wadgeMmChain d f z m (n + 1)) i =
        seqPrefix (wadgeMmChain d f z k (n + 1)) i :=
      List.ext_getElem (by simp) fun j hj₁ _ ↦ by
        rw [getElem_seqPrefix, getElem_seqPrefix]
        have hj_lt : j < k := Nat.lt_of_lt_of_le (by simpa using hj₁) hi_le
        exact wadgeMmChain_eq_of_lt d hf z hk_le (n + 1) j hj_lt
    exact (hf n (z n)).apply_congr hpref

private def wadgeMmLimit {A : Type*} (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A))
    (z : ℕ → Bool) (n i : ℕ) : A :=
  wadgeMmChain d f z (i + 1) n i

private lemma wadgeMmLimit_fixed {A : Type*} (d : A) {f : ℕ → Bool → (ℕ → A) → (ℕ → A)}
    (hf : ∀ n b, IsContractiveMap (f n b)) (z : ℕ → Bool) (n : ℕ) :
    wadgeMmLimit d f z n = f n (z n) (wadgeMmLimit d f z (n + 1)) := by
  ext i
  change f n (z n) (wadgeMmChain d f z i (n + 1)) i =
    f n (z n) (wadgeMmLimit d f z (n + 1)) i
  refine (hf n (z n)).apply_congr (List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_)
  rw [getElem_seqPrefix, getElem_seqPrefix]
  have hj : j < i := by simpa using hj₁
  change wadgeMmChain d f z i (n + 1) j = wadgeMmChain d f z (j + 1) (n + 1) j
  exact wadgeMmChain_eq_of_lt d hf z (Nat.succ_le_of_lt hj) (n + 1) j (Nat.lt_succ_self j)

private lemma wadgeMmChain_congr_z {A : Type*} (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A)) :
    ∀ (m n : ℕ) {z₁ z₂ : ℕ → Bool},
      (∀ r, n ≤ r → r < n + m → z₁ r = z₂ r) →
      wadgeMmChain d f z₁ m n = wadgeMmChain d f z₂ m n
  | 0, _, _, _, _ => rfl
  | m + 1, n, z₁, z₂, hz => by
    ext i
    change f n (z₁ n) (wadgeMmChain d f z₁ m (n + 1)) i =
      f n (z₂ n) (wadgeMmChain d f z₂ m (n + 1)) i
    rw [hz n le_rfl (by omega),
      wadgeMmChain_congr_z d f m (n + 1) fun r hr1 hr2 ↦ hz r (by omega) (by omega)]

private lemma continuous_wadgeMmLimit_zero {A : Type*} [TopologicalSpace A]
    (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A)) :
    Continuous (fun z : ℕ → Bool ↦ wadgeMmLimit d f z 0) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
  have hnhds : wordCylinder (seqPrefix z (i + 1)) ∈ 𝓝 z :=
    (isOpen_wordCylinder _).mem_nhds (self_mem_wordCylinder_seqPrefix z (i + 1))
  have heq : ∀ᶠ z' : ℕ → Bool in 𝓝 z,
      wadgeMmLimit d f z' 0 i = wadgeMmLimit d f z 0 i := by
    filter_upwards [hnhds] with z' hz'
    have hpref := mem_wordCylinder_iff_seqPrefix_eq.mp hz'
    rw [length_seqPrefix] at hpref
    have hidx : ∀ r ≤ i, z' r = z r := fun r hr ↦ by
      have hget := congrArg (fun l ↦ l[r]?) hpref
      rw [List.getElem?_eq_getElem (by rw [length_seqPrefix]; omega),
        List.getElem?_eq_getElem (by rw [length_seqPrefix]; omega),
        getElem_seqPrefix, getElem_seqPrefix] at hget
      exact Option.some.inj hget
    exact congrFun (wadgeMmChain_congr_z d f (i + 1) 0 fun r _ hr ↦ hidx r (by omega)) i
  exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Martin–Monk Theorem for `<_W`**: over a discrete alphabet `A`, if every pair `(U, V)` in `Γ`
has determined Lipschitz comparison games `L(U, V)` and `L(Uᶜ, V)` and every continuous Cantor
pullback of an element of `Γ` has the property of Baire, then `Γ` admits no infinite
`<_W`-descending sequence. -/
theorem not_exists_wadgeStrictLT_descending {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      IsDetermined (lipschitzPayoff U V) ∧ IsDetermined (lipschitzPayoff Uᶜ V))
    (hbaire : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A),
      Continuous Φ → BaireMeasurableSet (Φ ⁻¹' U)) :
    ¬ ∃ X : ℕ → Set (ℕ → A), (∀ n, X n ∈ Γ) ∧ ∀ n, WadgeStrictLT (X (n + 1)) (X n) := by
  rintro ⟨X, hXΓ, hdesc⟩
  rcases isEmpty_or_nonempty A with hE | ⟨⟨d⟩⟩
  · have hsub : Subsingleton (Set (ℕ → A)) :=
      ⟨fun S T ↦ Set.ext fun x ↦ isEmptyElim (x 0)⟩
    exact (hdesc 0).2 (Subsingleton.elim (X 0) (X 1) ▸ wadgeReducible_refl _)
  have hex0 (n : ℕ) :
      ∃ g : (ℕ → A) → (ℕ → A), IsContractiveMap g ∧ g ⁻¹' X n = (X (n + 1))ᶜ := by
    rcases isDetermined_iff.mp (hdet (X n) (hXΓ n) (X (n + 1)) (hXΓ (n + 1))).1 with h1 | h2
    · exact exists_contractive_of_isWinningOne_lipschitzPayoff h1
    · exact False.elim
        ((hdesc n).2 (exists_isWinningTwo_lipschitzPayoff_iff.mp h2).wadgeReducible)
  have hex1 (n : ℕ) :
      ∃ g : (ℕ → A) → (ℕ → A), IsContractiveMap g ∧ g ⁻¹' X n = X (n + 1) := by
    have hnot : ¬ WadgeReducible (X n)ᶜ (X (n + 1)) := (hdesc n).not_wadgeReducible_compl
    rcases isDetermined_iff.mp (hdet (X n) (hXΓ n) (X (n + 1)) (hXΓ (n + 1))).2 with h1 | h2
    · obtain ⟨g, hg, hpre⟩ := exists_contractive_of_isWinningOne_lipschitzPayoff h1
      rw [preimage_compl] at hpre
      exact ⟨g, hg, compl_inj_iff.mp hpre⟩
    · exact False.elim
        (hnot (exists_isWinningTwo_lipschitzPayoff_iff.mp h2).wadgeReducible)
  choose f0 hf0_con hf0_pre using hex0
  choose f1 hf1_con hf1_pre using hex1
  let f : ℕ → Bool → (ℕ → A) → (ℕ → A) := fun n b ↦ if b then f1 n else f0 n
  have hf_con (n : ℕ) (b : Bool) : IsContractiveMap (f n b) := by
    cases b <;> [exact hf0_con n; exact hf1_con n]
  let Φ : (ℕ → Bool) → (ℕ → A) := fun z ↦ wadgeMmLimit d f z 0
  let E : Set (ℕ → Bool) := Φ ⁻¹' X 0
  have hflip (m : ℕ) (z : ℕ → Bool) : flipAt m z ∈ E ↔ z ∉ E := by
    have htail : wadgeMmLimit d f (flipAt m z) (m + 1) = wadgeMmLimit d f z (m + 1) := by
      ext i
      exact congrFun (wadgeMmChain_congr_z d f (i + 1) (m + 1) fun r hr _ ↦
        flipAt_apply_of_ne (by omega) z) i
    have hprop : ∀ k ≤ m,
        (wadgeMmLimit d f (flipAt m z) (m - k) ∈ X (m - k) ↔
          wadgeMmLimit d f z (m - k) ∉ X (m - k)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.sub_zero]
        rw [wadgeMmLimit_fixed d hf_con (flipAt m z) m, wadgeMmLimit_fixed d hf_con z m, htail,
          flipAt_apply_self]
        let y := wadgeMmLimit d f z (m + 1)
        have h0 := Set.ext_iff.mp (hf0_pre m) y
        have h1 := Set.ext_iff.mp (hf1_pre m) y
        cases hzm : z m <;>
          simp only [f, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            mem_preimage, mem_compl_iff] at h0 h1 ⊢ <;> tauto
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have hprev := ih hk_lt.le
        have hsub_eq : m - k = (m - (k + 1)) + 1 := by omega
        let r := m - (k + 1)
        have hzr : flipAt m z r = z r := flipAt_apply_of_ne (by omega) z
        change wadgeMmLimit d f (flipAt m z) r ∈ X r ↔ wadgeMmLimit d f z r ∉ X r
        rw [wadgeMmLimit_fixed d hf_con (flipAt m z) r, wadgeMmLimit_fixed d hf_con z r, hzr,
          show r + 1 = m - k by omega]
        cases hzb : z r
        · have ha := Set.ext_iff.mp (hf0_pre r) (wadgeMmLimit d f (flipAt m z) (m - k))
          have hb := Set.ext_iff.mp (hf0_pre r) (wadgeMmLimit d f z (m - k))
          rw [← hsub_eq] at ha hb
          simp only [f, Bool.false_eq_true, ↓reduceIte, mem_preimage, mem_compl_iff] at ha hb ⊢
          tauto
        · have ha := Set.ext_iff.mp (hf1_pre r) (wadgeMmLimit d f (flipAt m z) (m - k))
          have hb := Set.ext_iff.mp (hf1_pre r) (wadgeMmLimit d f z (m - k))
          rw [← hsub_eq] at ha hb
          simp only [f, ↓reduceIte, mem_preimage] at ha hb ⊢
          tauto
    simpa [E, Φ] using hprop m le_rfl
  exact not_baireMeasurableSet_of_forall_mem_flipAt_iff_not hflip
    (hbaire (X 0) (hXΓ 0) Φ (continuous_wadgeMmLimit_zero d f))

/-- **Martin–Monk Well-Foundedness of `<_W`**: over a discrete alphabet `A`, `WadgeStrictLT` is
well-founded on any pointclass `Γ` with determined Lipschitz comparison games and Baire-measurable
continuous Cantor pullbacks. -/
theorem wellFoundedOn_wadgeStrictLT {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      IsDetermined (lipschitzPayoff U V) ∧ IsDetermined (lipschitzPayoff Uᶜ V))
    (hbaire : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A),
      Continuous Φ → BaireMeasurableSet (Φ ⁻¹' U)) :
    Γ.WellFoundedOn WadgeStrictLT := by
  rw [Set.wellFoundedOn_iff_no_descending_seq]
  intro g hgΓ
  exact not_exists_wadgeStrictLT_descending hdet hbaire
    ⟨g, hgΓ, fun n ↦ g.map_rel_iff.mpr (Nat.lt_succ_self n)⟩

/-- Pure-determinacy well-foundedness of `WadgeStrictLT` on a pointclass `Γ ⊆ 𝒫(ℕ → ℕ)` from
determinacy of Lipschitz comparison games and localized Banach–Mazur Cantor pullbacks. -/
theorem wellFoundedOn_wadgeStrictLT_of_determinacy {Γ : Set (Set (ℕ → ℕ))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      IsDetermined (lipschitzPayoff U V) ∧ IsDetermined (lipschitzPayoff Uᶜ V))
    (hbm : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → ℕ), Continuous Φ →
      ∀ u : List Bool, IsDetermined (banachMazurPayoff (shiftSet u (Φ ⁻¹' U)))) :
    Γ.WellFoundedOn WadgeStrictLT :=
  wellFoundedOn_wadgeStrictLT hdet fun U hU Φ hΦ ↦
    baireMeasurableSet_of_forall_isDetermined_banachMazur (hbm U hU Φ hΦ)

/-- **Borel Martin–Monk Well-Foundedness**: `WadgeStrictLT` is well-founded on the Borel subsets
of Baire space `ℕ → ℕ`. -/
theorem wellFoundedOn_wadgeStrictLT_measurableSet :
    {X : Set (ℕ → ℕ) | MeasurableSet X}.WellFoundedOn WadgeStrictLT := by
  refine wellFoundedOn_wadgeStrictLT ?_ ?_
  · intro U hU V hV
    refine ⟨borel_determinacy ?_, borel_determinacy ?_⟩
    · rw [lipschitzPayoff_eq_symmDiff]
      exact (continuous_evenSubseq.measurable hU).symmDiff (continuous_oddSubseq.measurable hV)
    · rw [lipschitzPayoff_eq_symmDiff]
      exact (continuous_evenSubseq.measurable hU.compl).symmDiff
        (continuous_oddSubseq.measurable hV)
  · intro U hU Φ hΦ
    exact (hΦ.measurable hU).baireMeasurableSet

/-- Ordinal **Borel Wadge rank** on `{X : Set (ℕ → ℕ) | MeasurableSet X}` (defaulting to `0`
outside Borel sets). -/
noncomputable def borelWadgeRank (X : Set (ℕ → ℕ)) : Ordinal.{0} :=
  @dite _ (MeasurableSet X) (Classical.propDecidable _)
    (fun hX ↦ (wellFoundedOn_wadgeStrictLT_measurableSet.apply ⟨X, hX⟩).rank) (fun _ ↦ 0)

/-- Strict Wadge reducibility between Borel sets strictly increases `borelWadgeRank`. -/
theorem borelWadgeRank_lt_of_wadgeStrictLT {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXY : WadgeStrictLT X Y) :
    borelWadgeRank X < borelWadgeRank Y := by
  have hx : borelWadgeRank X = (wellFoundedOn_wadgeStrictLT_measurableSet.apply ⟨X, hX⟩).rank := by
    unfold borelWadgeRank; split_ifs; rfl
  have hy : borelWadgeRank Y = (wellFoundedOn_wadgeStrictLT_measurableSet.apply ⟨Y, hY⟩).rank := by
    unfold borelWadgeRank; split_ifs; rfl
  rw [hx, hy]
  exact (wellFoundedOn_wadgeStrictLT_measurableSet.apply ⟨Y, hY⟩).rank_lt_of_rel
    (show Subrel WadgeStrictLT (fun x ↦ x ∈ {X : Set (ℕ → ℕ) | MeasurableSet X}) ⟨X, hX⟩ ⟨Y, hY⟩
      from hXY)

/-- Concrete rank witness: `∅ <_W {x : ℕ → ℕ | x 0 = 0}` implies
`borelWadgeRank ∅ < borelWadgeRank {x : ℕ → ℕ | x 0 = 0}`. -/
theorem borelWadgeRank_empty_lt_eval_zero :
    borelWadgeRank (∅ : Set (ℕ → ℕ)) < borelWadgeRank {x : ℕ → ℕ | x 0 = 0} := by
  refine borelWadgeRank_lt_of_wadgeStrictLT MeasurableSet.empty
    (isOpen_preimage_eq_nat (continuous_apply 0) 0).measurableSet
    ⟨⟨fun _ _ ↦ 1, continuous_const, Set.ext fun x ↦ by simp⟩, ?_⟩
  rintro ⟨f, _, hpre⟩
  have hx := Set.ext_iff.mp hpre (fun _ ↦ 0)
  simp at hx

/-- Concrete non-degenerate clopen vs open rank witness:
`{x : ℕ → ℕ | x 0 = 0} <_W {x : ℕ → ℕ | ∃ n, x n = 0}` strictly increases `borelWadgeRank`. -/
theorem borelWadgeRank_clopen_lt_open :
    borelWadgeRank {x : ℕ → ℕ | x 0 = 0} < borelWadgeRank {x : ℕ → ℕ | ∃ n : ℕ, x n = 0} := by
  have hopen : IsOpen {x : ℕ → ℕ | ∃ n : ℕ, x n = 0} := by
    rw [show {x : ℕ → ℕ | ∃ n : ℕ, x n = 0} = ⋃ n : ℕ, {x : ℕ → ℕ | x n = 0} by ext x; simp]
    exact isOpen_iUnion fun n ↦ isOpen_preimage_eq_nat (continuous_apply n) 0
  refine borelWadgeRank_lt_of_wadgeStrictLT
    (isOpen_preimage_eq_nat (continuous_apply 0) 0).measurableSet hopen.measurableSet
    ⟨⟨fun x _ ↦ x 0, continuous_pi fun _ ↦ continuous_apply 0, Set.ext fun x ↦ by simp⟩, ?_⟩
  rintro ⟨f, hf_cont, hpre⟩
  have hcl : IsClosed {x : ℕ → ℕ | ∃ n : ℕ, x n = 0} :=
    hpre ▸ (isClosed_eq (continuous_apply 0) continuous_const).preimage hf_cont
  have hmem : (fun _ : ℕ ↦ 1) ∈ closure {x : ℕ → ℕ | ∃ n : ℕ, x n = 0} := by
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hxU
    refine ⟨fun i ↦ if i < n then 1 else 0, hn ?_, ⟨n, by simp⟩⟩
    rw [mem_wordCylinder_iff_seqPrefix_eq, length_seqPrefix]
    exact List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      have hi : i < n := by simpa using hi₁
      simp [getElem_seqPrefix, hi]
  rw [hcl.closure_eq] at hmem
  rcases hmem with ⟨n, hn⟩
  exact Nat.one_ne_zero hn

end MartinMonkWadge

/-! ### 3. Moschovakis Prewellorderings, Coding Systems, and the Coding Lemma -/

section MoschovakisCoding

/-- A relation `le : A → A → Prop` is a **prewellordering** on `A` if it is total, transitive,
and its strict part `fun x y ↦ le x y ∧ ¬ le y x` is well-founded. -/
def IsPrewellordering {A : Type*} (le : A → A → Prop) : Prop :=
  (∀ x y : A, le x y ∨ le y x) ∧ (∀ x y z : A, le x y → le y z → le x z) ∧
  WellFounded (fun x y : A ↦ le x y ∧ ¬ le y x)

lemma isPrewellordering_def {A : Type*} (le : A → A → Prop) :
    IsPrewellordering le = ((∀ x y : A, le x y ∨ le y x) ∧
      (∀ x y z : A, le x y → le y z → le x z) ∧ WellFounded (fun x y : A ↦ le x y ∧ ¬ le y x)) :=
  propext Iff.rfl

@[simp, grind =] lemma isPrewellordering_iff {A : Type*} {le : A → A → Prop} :
    IsPrewellordering le ↔ (∀ x y : A, le x y ∨ le y x) ∧
      (∀ x y z : A, le x y → le y z → le x z) ∧ WellFounded (fun x y : A ↦ le x y ∧ ¬ le y x) :=
  Iff.rfl

lemma IsPrewellordering.refl {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) (x : A) : le x x := (h.1 x x).elim id id

lemma IsPrewellordering.trans {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) {x y z : A} (hxy : le x y) (hyz : le y z) : le x z :=
  h.2.1 x y z hxy hyz

lemma IsPrewellordering.total {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) (x y : A) : le x y ∨ le y x := h.1 x y

lemma IsPrewellordering.strict_wf {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) : WellFounded (fun x y ↦ le x y ∧ ¬ le y x) := h.2.2

/-- Ordinal rank of an element `x : A` under a prewellordering `le`. -/
noncomputable def IsPrewellordering.rank {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) (x : A) : Ordinal :=
  (h.strict_wf.apply x).rank

private lemma IsPrewellordering.rank_eq_of_equiv {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) {x y : A} (hxy : le x y) (hyx : le y x) :
    h.rank x = h.rank y := by
  have hle : ∀ {u v : A}, le u v → le v u → h.rank u ≤ h.rank v := by
    intro u v huv hvu
    rw [IsPrewellordering.rank, IsPrewellordering.rank, Acc.rank_eq, Acc.rank_eq]
    refine ciSup_le' fun ⟨z, hz⟩ ↦ ?_
    have hzv : le z v ∧ ¬ le v z := ⟨h.trans hz.1 huv, fun hvz ↦ hz.2 (h.trans huv hvz)⟩
    exact le_ciSup Ordinal.bddAbove_of_small (⟨z, hzv⟩ : {z // le z v ∧ ¬ le v z})
  exact le_antisymm (hle hxy hyx) (hle hyx hxy)

@[simp] theorem IsPrewellordering.rank_lt_iff {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) {x y : A} :
    h.rank x < h.rank y ↔ le x y ∧ ¬ le y x := by
  refine ⟨fun hlt ↦ ?_, fun hxy ↦ (h.strict_wf.apply y).rank_lt_of_rel hxy⟩
  rcases h.total x y with hxy | hyx
  · exact ⟨hxy, fun hyx ↦ lt_irrefl _ (h.rank_eq_of_equiv hxy hyx ▸ hlt)⟩
  · by_cases hxy : le x y
    · exact False.elim (lt_irrefl _ (h.rank_eq_of_equiv hxy hyx ▸ hlt))
    · exact absurd ((h.strict_wf.apply x).rank_lt_of_rel ⟨hyx, hxy⟩) (not_lt.mpr hlt.le)

@[simp] theorem IsPrewellordering.rank_le_iff {A : Type*} {le : A → A → Prop}
    (h : IsPrewellordering le) {x y : A} :
    h.rank x ≤ h.rank y ↔ le x y := by
  rw [← not_lt, h.rank_lt_iff]
  rcases h.total x y with hxy | hyx
  · exact ⟨fun _ ↦ hxy, fun _ ⟨_, hnx⟩ ↦ hnx hxy⟩
  · exact ⟨fun hnot ↦ by_contra fun hnx ↦ hnot ⟨hyx, hnx⟩, fun hxy ⟨_, hnx⟩ ↦ hnx hxy⟩

/-- `U ⊆ (ℕ → ℕ)` is **universal** for a pointclass `Γ ⊆ 𝒫(ℕ → ℕ)` if every `B ∈ Γ` equals
`{x | interleaveSeq c x ∈ U}` for some code `c : ℕ → ℕ`. -/
def IsUniversalFor (Γ : Set (Set (ℕ → ℕ))) (U : Set (ℕ → ℕ)) : Prop :=
  ∀ B ∈ Γ, ∃ c : ℕ → ℕ, B = {x : ℕ → ℕ | interleaveSeq c x ∈ U}

lemma isUniversalFor_def (Γ : Set (Set (ℕ → ℕ))) (U : Set (ℕ → ℕ)) :
    IsUniversalFor Γ U = ∀ B ∈ Γ, ∃ c : ℕ → ℕ, B = {x : ℕ → ℕ | interleaveSeq c x ∈ U} :=
  propext Iff.rfl

@[simp, grind =] lemma isUniversalFor_iff {Γ : Set (Set (ℕ → ℕ))} {U : Set (ℕ → ℕ)} :
    IsUniversalFor Γ U ↔ ∀ B ∈ Γ, ∃ c : ℕ → ℕ, B = {x : ℕ → ℕ | interleaveSeq c x ∈ U} := Iff.rfl

/-- `Γ ⊆ 𝒫(ℕ → ℕ)` is a **boldface adequate** pointclass if it contains all closed sets and is
closed under continuous preimages, finite intersections, countable unions, and existential Baire
projections. -/
def IsBoldfaceAdequate (Γ : Set (Set (ℕ → ℕ))) : Prop :=
  (∀ {F : Set (ℕ → ℕ)}, IsClosed F → F ∈ Γ) ∧
  (∀ {B : Set (ℕ → ℕ)} {g : (ℕ → ℕ) → (ℕ → ℕ)}, Continuous g → B ∈ Γ → g ⁻¹' B ∈ Γ) ∧
  (∀ {B₁ B₂ : Set (ℕ → ℕ)}, B₁ ∈ Γ → B₂ ∈ Γ → B₁ ∩ B₂ ∈ Γ) ∧
  (∀ {B : ℕ → Set (ℕ → ℕ)}, (∀ n : ℕ, B n ∈ Γ) → (⋃ n : ℕ, B n) ∈ Γ) ∧
  (∀ {B : Set (ℕ → ℕ)}, B ∈ Γ → {x : ℕ → ℕ | ∃ y : ℕ → ℕ, interleaveSeq x y ∈ B} ∈ Γ)

@[simp, grind =] lemma isBoldfaceAdequate_iff {Γ : Set (Set (ℕ → ℕ))} :
    IsBoldfaceAdequate Γ ↔
      (∀ {F : Set (ℕ → ℕ)}, IsClosed F → F ∈ Γ) ∧
      (∀ {B : Set (ℕ → ℕ)} {g : (ℕ → ℕ) → (ℕ → ℕ)}, Continuous g → B ∈ Γ → g ⁻¹' B ∈ Γ) ∧
      (∀ {B₁ B₂ : Set (ℕ → ℕ)}, B₁ ∈ Γ → B₂ ∈ Γ → B₁ ∩ B₂ ∈ Γ) ∧
      (∀ {B : ℕ → Set (ℕ → ℕ)}, (∀ n : ℕ, B n ∈ Γ) → (⋃ n : ℕ, B n) ∈ Γ) ∧
      (∀ {B : Set (ℕ → ℕ)}, B ∈ Γ → {x : ℕ → ℕ | ∃ y : ℕ → ℕ, interleaveSeq x y ∈ B} ∈ Γ) := Iff.rfl

private lemma IsBoldfaceAdequate.union {Γ : Set (Set (ℕ → ℕ))} (hadq : IsBoldfaceAdequate Γ)
    {B₁ B₂ : Set (ℕ → ℕ)} (hB₁ : B₁ ∈ Γ) (hB₂ : B₂ ∈ Γ) : B₁ ∪ B₂ ∈ Γ := by
  have heq : B₁ ∪ B₂ = ⋃ n : ℕ, if n = 0 then B₁ else B₂ := by
    ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨0, by simpa using h1⟩) (fun h2 ↦ ⟨1, by simpa using h2⟩),
      fun ⟨n, hn⟩ ↦ by by_cases h0 : n = 0 <;> simp [h0] at hn <;> tauto⟩
  rw [heq]; exact hadq.2.2.2.1 fun n ↦ by split_ifs <;> assumption

/-- A **coding system** for a pointclass `Γ ⊆ 𝒫(ℕ → ℕ)`: a universal set `U ∈ Γ` equipped
with a continuous s-m-n parameter-fixing function `smn`. -/
def IsCodingSystem (Γ : Set (Set (ℕ → ℕ))) (U : Set (ℕ → ℕ))
    (smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  U ∈ Γ ∧ IsUniversalFor Γ U ∧
  Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ smn p.1 p.2) ∧
  ∀ c e z : ℕ → ℕ, interleaveSeq (smn c e) z ∈ U ↔ interleaveSeq c (interleaveSeq e z) ∈ U

@[simp, grind =] lemma isCodingSystem_iff {Γ : Set (Set (ℕ → ℕ))} {U : Set (ℕ → ℕ)}
    {smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)} :
    IsCodingSystem Γ U smn ↔
      U ∈ Γ ∧ IsUniversalFor Γ U ∧
      Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ smn p.1 p.2) ∧
      ∀ c e z : ℕ → ℕ,
        interleaveSeq (smn c e) z ∈ U ↔ interleaveSeq c (interleaveSeq e z) ∈ U := Iff.rfl

/-- **Kleene's Recursion Theorem** for any boldface adequate pointclass `Γ` with a coding system
`(U, smn)`: every uniformly `Γ`-coded family `G` has a self-referential code `eStar`. -/
theorem IsCodingSystem.exists_recursion_code {Γ : Set (Set (ℕ → ℕ))} {U : Set (ℕ → ℕ)}
    {smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)}
    (hadq : IsBoldfaceAdequate Γ) (hcs : IsCodingSystem Γ U smn)
    (G : (ℕ → ℕ) → Set (ℕ → ℕ)) (hG : {w : ℕ → ℕ | oddSubseq w ∈ G (evenSubseq w)} ∈ Γ) :
    ∃ eStar : ℕ → ℕ, ∀ z : ℕ → ℕ, interleaveSeq eStar z ∈ U ↔ z ∈ G eStar := by
  let diagMap : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦
    interleaveSeq (smn (evenSubseq w) (evenSubseq w)) (oddSubseq w)
  have hdiag_cont : Continuous diagMap :=
    continuous_interleaveSeq.comp
      ((hcs.2.2.1.comp (continuous_evenSubseq.prodMk continuous_evenSubseq)).prodMk
        continuous_oddSubseq)
  let D : Set (ℕ → ℕ) := diagMap ⁻¹' {w : ℕ → ℕ | oddSubseq w ∈ G (evenSubseq w)}
  obtain ⟨c₀, hc₀⟩ := hcs.2.1 D (hadq.2.1 hdiag_cont hG)
  refine ⟨smn c₀ c₀, fun z ↦ ?_⟩
  rw [hcs.2.2.2 c₀ c₀ z]
  simpa [D, diagMap, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using
    (Set.ext_iff.mp hc₀ (interleaveSeq c₀ z)).symm

/-- **Prewellordering boundedness**: every analytic subset `E ⊆ A` is bounded in `(A, le)`. -/
def HasPrewellorderingBoundedness (A : Set (ℕ → ℕ)) (le : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ E : Set (ℕ → ℕ), AnalyticSet E → E ⊆ A → ∃ b ∈ A, ∀ x ∈ E, le x b

@[simp, grind =] lemma hasPrewellorderingBoundedness_iff {A : Set (ℕ → ℕ)}
    {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop} :
    HasPrewellorderingBoundedness A le ↔
      ∀ E : Set (ℕ → ℕ), AnalyticSet E → E ⊆ A → ∃ b ∈ A, ∀ x ∈ E, le x b := Iff.rfl

/-- If `A ⊆ (ℕ → ℕ)` is non-analytic and `le` is a downward-closed prewellordering on `A` whose
relation `{p | le p.1 p.2}` is analytic, then `(A, le)` satisfies prewellordering boundedness. -/
theorem hasPrewellorderingBoundedness_of_not_analyticSet {A : Set (ℕ → ℕ)}
    {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hpre : IsPrewellordering (fun a b : A ↦ le a.1 b.1))
    (hdown : ∀ a b : ℕ → ℕ, b ∈ A → le a b → a ∈ A)
    (hle_an : AnalyticSet {p : (ℕ → ℕ) × (ℕ → ℕ) | le p.1 p.2})
    (hA_not : ¬ AnalyticSet A) : HasPrewellorderingBoundedness A le := by
  intro E hE hEA; by_contra hunb; push Not at hunb
  have hA_eq : A = Prod.fst '' ({p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 ∈ E} ∩
      {p : (ℕ → ℕ) × (ℕ → ℕ) | le p.1 p.2}) := by
    ext a
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ha ↦ ?_, fun ⟨y, hyE, hle⟩ ↦ hdown a y (hEA hyE) hle⟩
    obtain ⟨y, hyE, hnle⟩ := hunb a ha
    exact (hpre.total ⟨a, ha⟩ ⟨y, hEA hyE⟩).elim (fun hle ↦ ⟨y, hyE, hle⟩) (fun h ↦ absurd h hnle)
  have hE_prod : IsProjectiveSigma 1 {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 ∈ E} :=
    (isProjectiveSigma_one_iff_analyticSet.mpr hE).preimage continuous_snd
  exact hA_not (hA_eq ▸ (hE_prod.inter hle_an.isProjectiveSigma_one).fst_image.analyticSet)

private lemma continuous_interleaveSeq_right (x : ℕ → ℕ) :
    Continuous (fun y : ℕ → ℕ ↦ interleaveSeq x y) :=
  continuous_interleaveSeq.comp (continuous_const.prodMk continuous_id)

/-- Soundness and strict-initial-segment norm coverage of the `x`-section of code `e` in `U`. -/
def moschovakisGoodSection (U A : Set (ℕ → ℕ))
    (le : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (e x : ℕ → ℕ) : Prop :=
  (∀ u v : ℕ → ℕ, interleaveSeq e (interleaveSeq x (interleaveSeq u v)) ∈ U → u ∈ A ∧ R u v) ∧
  (∀ u ∈ A, (le u x ∧ ¬ le x u) → (∃ v : ℕ → ℕ, R u v) →
    ∃ u' ∈ A, le u' u ∧ le u u' ∧
      ∃ v : ℕ → ℕ, interleaveSeq e (interleaveSeq x (interleaveSeq u' v)) ∈ U)

@[simp, grind =] lemma moschovakisGoodSection_iff {U A : Set (ℕ → ℕ)}
    {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {e x : ℕ → ℕ} :
    moschovakisGoodSection U A le R e x ↔
      (∀ u v : ℕ → ℕ, interleaveSeq e (interleaveSeq x (interleaveSeq u v)) ∈ U →
        u ∈ A ∧ R u v) ∧
      (∀ u ∈ A, (le u x ∧ ¬ le x u) → (∃ v : ℕ → ℕ, R u v) →
        ∃ u' ∈ A, le u' u ∧ le u u' ∧
          ∃ v : ℕ → ℕ, interleaveSeq e (interleaveSeq x (interleaveSeq u' v)) ∈ U) := Iff.rfl

/-- Soundness and weak-initial-segment norm coverage of code `c` in `U` up to `x`. -/
def moschovakisGoodCode (U A : Set (ℕ → ℕ))
    (le : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (c x : ℕ → ℕ) : Prop :=
  (∀ u v : ℕ → ℕ, interleaveSeq c (interleaveSeq u v) ∈ U → u ∈ A ∧ R u v) ∧
  (∀ u ∈ A, le u x → (∃ v : ℕ → ℕ, R u v) →
    ∃ u' ∈ A, le u' u ∧ le u u' ∧ ∃ v : ℕ → ℕ, interleaveSeq c (interleaveSeq u' v) ∈ U)

@[simp, grind =] lemma moschovakisGoodCode_iff {U A : Set (ℕ → ℕ)}
    {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {c x : ℕ → ℕ} :
    moschovakisGoodCode U A le R c x ↔
      (∀ u v : ℕ → ℕ, interleaveSeq c (interleaveSeq u v) ∈ U → u ∈ A ∧ R u v) ∧
      (∀ u ∈ A, le u x → (∃ v : ℕ → ℕ, R u v) →
        ∃ u' ∈ A, le u' u ∧ le u u' ∧
          ∃ v : ℕ → ℕ, interleaveSeq c (interleaveSeq u' v) ∈ U) := Iff.rfl

/-- Payoff of the Moschovakis coding game for a universal set `U`, domain `A`, prewellordering
`le`, and relation `R`. Player I plays `(e, x)` and Player II plays a code `c`. -/
def moschovakisCodingPayoff (U A : Set (ℕ → ℕ))
    (le : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Set (ℕ → ℕ) :=
  {p : ℕ → ℕ |
    let e := evenSubseq (evenSubseq p)
    let x := oddSubseq (evenSubseq p)
    let c := oddSubseq p
    x ∈ A ∧ moschovakisGoodSection U A le R e x ∧ ¬ moschovakisGoodCode U A le R c x}

@[simp, grind =] lemma mem_moschovakisCodingPayoff_iff {U A : Set (ℕ → ℕ)}
    {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {p : ℕ → ℕ} :
    p ∈ moschovakisCodingPayoff U A le R ↔
      oddSubseq (evenSubseq p) ∈ A ∧
      moschovakisGoodSection U A le R (evenSubseq (evenSubseq p)) (oddSubseq (evenSubseq p)) ∧
      ¬ moschovakisGoodCode U A le R (oddSubseq p) (oddSubseq (evenSubseq p)) := Iff.rfl

private lemma continuous_playAgainstOne (σ : PlayerOneStrategy ℕ) :
    Continuous (fun c : ℕ → ℕ ↦ playAgainstOne σ c) := by
  refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun c ↦ ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hU : IsOpen (⋂ i : Fin k, {c' : ℕ → ℕ | c' i.1 = c i.1}) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_preimage_eq_nat (continuous_apply i.1) (c i.1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU.mem_nhds (mem_iInter.mpr fun _ ↦ rfl)] with c' hc'
    rw [show k + k = 2 * k by omega]
    exact playAgainstOne_two_mul_congr σ fun i hi ↦ (mem_iInter.mp hc' ⟨i, hi⟩).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isOpen_preimage_eq_nat (continuous_apply k) (c k)).mem_nhds rfl] with c' hc'
    simp only [playAgainstOne_two_mul_add_one]; exact hc'.symm

private lemma continuous_playAgainstTwo (τ : PlayerTwoStrategy ℕ) :
    Continuous (fun a : ℕ → ℕ ↦ playAgainstTwo τ a) := by
  refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun a ↦ ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isOpen_preimage_eq_nat (continuous_apply k) (a k)).mem_nhds rfl] with a' ha'
    rw [show k + k = 2 * k by omega]
    change evenSubseq (playAgainstTwo τ a) k = evenSubseq (playAgainstTwo τ a') k
    simp only [evenSubseq_playAgainstTwo]; exact ha'.symm
  · have hU : IsOpen (⋂ i : Fin (k + 1), {a' : ℕ → ℕ | a' i.1 = a i.1}) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_preimage_eq_nat (continuous_apply i.1) (a i.1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU.mem_nhds (mem_iInter.mpr fun _ ↦ rfl)] with a' ha'
    exact playAgainstTwo_two_mul_add_one_congr τ fun i hi ↦
      (mem_iInter.mp ha' ⟨i, Nat.lt_succ_of_le hi⟩).symm

private lemma not_isWinningOne_moschovakisCodingPayoff {Γ : Set (Set (ℕ → ℕ))}
    {U : Set (ℕ → ℕ)} {smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)}
    (hadq : IsBoldfaceAdequate Γ) (hcs : IsCodingSystem Γ U smn)
    {A : Set (ℕ → ℕ)} {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hpre : IsPrewellordering (fun a b : A ↦ le a.1 b.1))
    {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hinv : ∀ x₁ x₂ y : ℕ → ℕ, x₁ ∈ A → x₂ ∈ A → le x₁ x₂ → le x₂ x₁ → R x₁ y → R x₂ y)
    {σ : PlayerOneStrategy ℕ}
    (hσ : IsWinningOne (moschovakisCodingPayoff U A le R) σ) : False := by
  let eOf : (ℕ → ℕ) → (ℕ → ℕ) := fun c ↦ evenSubseq (evenSubseq (playAgainstOne σ c))
  let xOf : (ℕ → ℕ) → (ℕ → ℕ) := fun c ↦ oddSubseq (evenSubseq (playAgainstOne σ c))
  have hwin (c : ℕ → ℕ) : xOf c ∈ A ∧
      moschovakisGoodSection U A le R (eOf c) (xOf c) ∧
      ¬ moschovakisGoodCode U A le R c (xOf c) := by
    have h := isWinningOne_iff_forall_playAgainstOne.mp hσ c
    simpa [mem_moschovakisCodingPayoff_iff, oddSubseq_playAgainstOne, eOf, xOf] using h
  have he_cont : Continuous eOf :=
    continuous_evenSubseq.comp (continuous_evenSubseq.comp (continuous_playAgainstOne σ))
  have hx_cont : Continuous xOf :=
    continuous_oddSubseq.comp (continuous_evenSubseq.comp (continuous_playAgainstOne σ))
  let M : Set (ℕ → ℕ) :=
    {w : ℕ → ℕ |
      interleaveSeq (eOf (oddSubseq w))
        (interleaveSeq (xOf (oddSubseq w)) (evenSubseq w)) ∈ U}
  have hM_Γ : M ∈ Γ :=
    hadq.2.1
      (continuous_interleaveSeq.comp
        ((he_cont.comp continuous_oddSubseq).prodMk
          (continuous_interleaveSeq.comp
            ((hx_cont.comp continuous_oddSubseq).prodMk continuous_evenSubseq))))
      hcs.1
  let S₀ : Set (ℕ → ℕ) :=
    {z : ℕ → ℕ | ∃ c : ℕ → ℕ, interleaveSeq (eOf c) (interleaveSeq (xOf c) z) ∈ U}
  have hS₀_Γ : S₀ ∈ Γ := by
    have heq : S₀ = {z : ℕ → ℕ | ∃ c : ℕ → ℕ, interleaveSeq z c ∈ M} := by
      ext z; simp [S₀, M, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    rw [heq]
    exact hadq.2.2.2.2 hM_Γ
  have hS₀_sound : ∀ u v : ℕ → ℕ, interleaveSeq u v ∈ S₀ → u ∈ A ∧ R u v := by
    rintro u v ⟨c, hc⟩
    exact (hwin c).2.1.1 u v hc
  by_cases hmax : ∃ cStar : ℕ → ℕ, ∀ c : ℕ → ℕ, le (xOf c) (xOf cStar)
  · rcases hmax with ⟨cStar, hcStar⟩
    let b := xOf cStar
    have hbA : b ∈ A := (hwin cStar).1
    by_cases hRb : ∃ y_b : ℕ → ℕ, R b y_b
    · rcases hRb with ⟨y_b, hy_b⟩
      let S₁ : Set (ℕ → ℕ) := S₀ ∪ {interleaveSeq b y_b}
      obtain ⟨c₁, hc₁⟩ := hcs.2.1 S₁ (hadq.union hS₀_Γ (hadq.1 isClosed_singleton))
      refine (hwin c₁).2.2 ⟨fun u v hmem ↦ ?_, fun u huA hule ⟨v, huv⟩ ↦ ?_⟩
      · rcases (Set.ext_iff.mp hc₁ _).mpr hmem with h0 | h1
        · exact hS₀_sound u v h0
        · rw [mem_singleton_iff] at h1
          have hu : u = b := by simpa [evenSubseq_interleaveSeq] using congrArg evenSubseq h1
          have hv : v = y_b := by simpa [oddSubseq_interleaveSeq] using congrArg oddSubseq h1
          rw [hu, hv]; exact ⟨hbA, hy_b⟩
      · have hub : le u b := hpre.trans (x := ⟨u, huA⟩) (y := ⟨xOf c₁, (hwin c₁).1⟩)
          (z := ⟨b, hbA⟩) hule (hcStar c₁)
        by_cases hbu : le b u
        · exact ⟨b, hbA, hbu, hub, y_b, (Set.ext_iff.mp hc₁ _).mp (Or.inr rfl)⟩
        · obtain ⟨u', hu'A, h1, h2, v', hv'⟩ := (hwin cStar).2.1.2 u huA ⟨hub, hbu⟩ ⟨v, huv⟩
          exact ⟨u', hu'A, h1, h2, v', (Set.ext_iff.mp hc₁ _).mp (Or.inl ⟨cStar, hv'⟩)⟩
    · obtain ⟨c₀, hc₀⟩ := hcs.2.1 S₀ hS₀_Γ
      refine (hwin c₀).2.2 ⟨fun u v hmem ↦ hS₀_sound u v ((Set.ext_iff.mp hc₀ _).mpr hmem),
        fun u huA hule ⟨v, huv⟩ ↦ ?_⟩
      have hub : le u b := hpre.trans (x := ⟨u, huA⟩) (y := ⟨xOf c₀, (hwin c₀).1⟩)
        (z := ⟨b, hbA⟩) hule (hcStar c₀)
      have hnbu : ¬ le b u := fun hbu ↦ hRb ⟨v, hinv u b v huA hbA hub hbu huv⟩
      obtain ⟨u', hu'A, h1, h2, v', hv'⟩ := (hwin cStar).2.1.2 u huA ⟨hub, hnbu⟩ ⟨v, huv⟩
      exact ⟨u', hu'A, h1, h2, v', (Set.ext_iff.mp hc₀ _).mp ⟨cStar, hv'⟩⟩
  · push Not at hmax
    obtain ⟨c₀, hc₀⟩ := hcs.2.1 S₀ hS₀_Γ
    obtain ⟨c', hc'⟩ := hmax c₀
    have hlt_c : le (xOf c₀) (xOf c') ∧ ¬ le (xOf c') (xOf c₀) :=
      (hpre.total ⟨xOf c₀, (hwin c₀).1⟩ ⟨xOf c', (hwin c').1⟩).elim (fun h1 ↦ ⟨h1, hc'⟩)
        (fun h2 ↦ False.elim (hc' h2))
    refine (hwin c₀).2.2 ⟨fun u v hmem ↦ hS₀_sound u v ((Set.ext_iff.mp hc₀ _).mpr hmem),
      fun u huA hule ⟨v, huv⟩ ↦ ?_⟩
    have hult : le u (xOf c') ∧ ¬ le (xOf c') u :=
      ⟨hpre.trans (x := ⟨u, huA⟩) (y := ⟨xOf c₀, (hwin c₀).1⟩) (z := ⟨xOf c', (hwin c').1⟩)
        hule hlt_c.1,
       fun hcu ↦ hlt_c.2 (hpre.trans (x := ⟨xOf c', (hwin c').1⟩) (y := ⟨u, huA⟩)
        (z := ⟨xOf c₀, (hwin c₀).1⟩) hcu hule)⟩
    obtain ⟨u', hu'A, h1, h2, v', hv'⟩ := (hwin c').2.1.2 u huA hult ⟨v, huv⟩
    exact ⟨u', hu'A, h1, h2, v', (Set.ext_iff.mp hc₀ _).mp ⟨c', hv'⟩⟩

private lemma exists_uniform_code_of_isWinningTwo {Γ : Set (Set (ℕ → ℕ))}
    {U : Set (ℕ → ℕ)} {smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)}
    (hadq : IsBoldfaceAdequate Γ) (hcs : IsCodingSystem Γ U smn)
    {A : Set (ℕ → ℕ)} {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hpre : IsPrewellordering (fun a b : A ↦ le a.1 b.1))
    {P_lt : Set (ℕ → ℕ)} (hP_Γ : P_lt ∈ Γ)
    (hP_spec : ∀ x ∈ A, ∀ w : ℕ → ℕ,
      interleaveSeq w x ∈ P_lt ↔ w ∈ A ∧ le w x ∧ ¬ le x w)
    {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    {τ : PlayerTwoStrategy ℕ}
    (hτ : IsWinningTwo (moschovakisCodingPayoff U A le R) τ) :
    ∃ (f : (ℕ → ℕ) → (ℕ → ℕ)), Continuous f ∧
      ∀ x ∈ A, moschovakisGoodCode U A le R (f x) x := by
  let strat2 (e x : ℕ → ℕ) : ℕ → ℕ :=
    oddSubseq (playAgainstTwo τ (interleaveSeq e x))
  have hstrat_cont : Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ strat2 p.1 p.2) :=
    continuous_oddSubseq.comp ((continuous_playAgainstTwo τ).comp continuous_interleaveSeq)
  have hτ_win (e x : ℕ → ℕ) (hxA : x ∈ A)
      (hsec : moschovakisGoodSection U A le R e x) :
      moschovakisGoodCode U A le R (strat2 e x) x := by
    have hwin := isWinningTwo_iff_forall_playAgainstTwo.mp hτ (interleaveSeq e x)
    simp only [mem_moschovakisCodingPayoff_iff, evenSubseq_playAgainstTwo,
      evenSubseq_interleaveSeq, oddSubseq_interleaveSeq, not_and, not_not] at hwin
    exact hwin hxA hsec
  let G (e : ℕ → ℕ) : Set (ℕ → ℕ) :=
    {xz : ℕ → ℕ | ∃ w : ℕ → ℕ,
      interleaveSeq w (evenSubseq xz) ∈ P_lt ∧
      interleaveSeq (strat2 e w) (oddSubseq xz) ∈ U}
  have hG : {q : ℕ → ℕ | oddSubseq q ∈ G (evenSubseq q)} ∈ Γ := by
    let M₁ : Set (ℕ → ℕ) :=
      {r : ℕ → ℕ | interleaveSeq (oddSubseq r) (evenSubseq (oddSubseq (evenSubseq r))) ∈ P_lt}
    let M₂ : Set (ℕ → ℕ) :=
      {r : ℕ → ℕ |
        interleaveSeq (strat2 (evenSubseq (evenSubseq r)) (oddSubseq r))
          (oddSubseq (oddSubseq (evenSubseq r))) ∈ U}
    have hM₁ : M₁ ∈ Γ :=
      hadq.2.1
        (continuous_interleaveSeq.comp
          (continuous_oddSubseq.prodMk
            (continuous_evenSubseq.comp (continuous_oddSubseq.comp continuous_evenSubseq))))
        hP_Γ
    have hM₂ : M₂ ∈ Γ :=
      hadq.2.1
        (continuous_interleaveSeq.comp
          ((hstrat_cont.comp
              ((continuous_evenSubseq.comp continuous_evenSubseq).prodMk
                continuous_oddSubseq)).prodMk
            (continuous_oddSubseq.comp (continuous_oddSubseq.comp continuous_evenSubseq))))
        hcs.1
    have heq : {q : ℕ → ℕ | oddSubseq q ∈ G (evenSubseq q)} =
        {q : ℕ → ℕ | ∃ w : ℕ → ℕ, interleaveSeq q w ∈ M₁ ∩ M₂} := by
      ext q; simp [G, M₁, M₂, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    rw [heq]
    exact hadq.2.2.2.2 (hadq.2.2.1 hM₁ hM₂)
  obtain ⟨eStar, heStar⟩ := hcs.exists_recursion_code hadq G hG
  have hind : ∀ a : A, moschovakisGoodCode U A le R (strat2 eStar a.1) a.1 := by
    intro a
    refine hpre.strict_wf.induction
      (C := fun x : A ↦ moschovakisGoodCode U A le R (strat2 eStar x.1) x.1)
      a fun x ih ↦ ?_
    refine hτ_win eStar x.1 x.2 ⟨fun u v hmem ↦ ?_, fun u huA hult ⟨v, huv⟩ ↦ ?_⟩
    · obtain ⟨w, hwP, hwU⟩ := (heStar (interleaveSeq x.1 (interleaveSeq u v))).mp hmem
      simp only [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] at hwP hwU
      have ⟨hwA, hwlt⟩ := (hP_spec x.1 x.2 w).mp hwP
      exact (ih ⟨w, hwA⟩ hwlt).1 u v hwU
    · obtain ⟨u', hu'A, h1, h2, v', hv'⟩ :=
        (ih ⟨u, huA⟩ hult).2 u huA (hpre.refl ⟨u, huA⟩) ⟨v, huv⟩
      refine ⟨u', hu'A, h1, h2, v', (heStar _).mpr ⟨u, ?_, ?_⟩⟩
      · simp only [evenSubseq_interleaveSeq]
        exact (hP_spec x.1 x.2 u).mpr ⟨huA, hult⟩
      · simpa [oddSubseq_interleaveSeq] using hv'
  exact ⟨fun x ↦ strat2 eStar x, hstrat_cont.comp (continuous_const.prodMk continuous_id),
    fun x hxA ↦ hind ⟨x, hxA⟩⟩

/-- **Moschovakis's Coding Lemma**: over a boldface adequate pointclass `Γ` with coding system
`(U, smn)`, if `(A, le)` is a prewellordering whose strict initial-segment relation is
`Γ`-represented by `P_lt ∈ Γ`, `R` is `≡`-invariant on `A`, and the coding game
`moschovakisCodingPayoff` is determined, then every initial segment `{u ∈ A | le u x₀}` of `R` is
coded by a set `S ∈ Γ`. -/
theorem moschovakis_coding_lemma {Γ : Set (Set (ℕ → ℕ))}
    {U : Set (ℕ → ℕ)} {smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)}
    (hadq : IsBoldfaceAdequate Γ) (hcs : IsCodingSystem Γ U smn)
    {A : Set (ℕ → ℕ)} {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hpre : IsPrewellordering (fun a b : A ↦ le a.1 b.1))
    {P_lt : Set (ℕ → ℕ)} (hP_Γ : P_lt ∈ Γ)
    (hP_spec : ∀ x ∈ A, ∀ w : ℕ → ℕ,
      interleaveSeq w x ∈ P_lt ↔ w ∈ A ∧ le w x ∧ ¬ le x w)
    {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hinv : ∀ x₁ x₂ y : ℕ → ℕ, x₁ ∈ A → x₂ ∈ A → le x₁ x₂ → le x₂ x₁ → R x₁ y → R x₂ y)
    (hdet : IsDetermined (moschovakisCodingPayoff U A le R)) :
    ∀ x₀ ∈ A, ∃ S ∈ Γ,
      (∀ u v : ℕ → ℕ, interleaveSeq u v ∈ S → u ∈ A ∧ R u v) ∧
      (∀ u ∈ A, le u x₀ → (∃ v : ℕ → ℕ, R u v) →
        ∃ u' ∈ A, le u' u ∧ le u u' ∧ ∃ v : ℕ → ℕ, interleaveSeq u' v ∈ S) := by
  rcases isDetermined_iff.mp hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · exact False.elim (not_isWinningOne_moschovakisCodingPayoff hadq hcs hpre hinv hσ)
  · obtain ⟨f, _, hf⟩ := exists_uniform_code_of_isWinningTwo hadq hcs hpre hP_Γ hP_spec hτ
    intro x₀ hx₀
    exact ⟨{z : ℕ → ℕ | interleaveSeq (f x₀) z ∈ U},
      hadq.2.1 (continuous_interleaveSeq_right (f x₀)) hcs.1,
      (hf x₀ hx₀).1, (hf x₀ hx₀).2⟩

/-- **Global Moschovakis Coding Lemma**: under the hypotheses of `moschovakis_coding_lemma`
together with `A ∈ Γ`, there is a single set `S ∈ Γ` coding `R` across all ranks of `(A, le)`. -/
theorem moschovakis_coding_lemma_global {Γ : Set (Set (ℕ → ℕ))}
    {U : Set (ℕ → ℕ)} {smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)}
    (hadq : IsBoldfaceAdequate Γ) (hcs : IsCodingSystem Γ U smn)
    {A : Set (ℕ → ℕ)} (hA_Γ : A ∈ Γ) {le : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hpre : IsPrewellordering (fun a b : A ↦ le a.1 b.1))
    {P_lt : Set (ℕ → ℕ)} (hP_Γ : P_lt ∈ Γ)
    (hP_spec : ∀ x ∈ A, ∀ w : ℕ → ℕ,
      interleaveSeq w x ∈ P_lt ↔ w ∈ A ∧ le w x ∧ ¬ le x w)
    {R : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hinv : ∀ x₁ x₂ y : ℕ → ℕ, x₁ ∈ A → x₂ ∈ A → le x₁ x₂ → le x₂ x₁ → R x₁ y → R x₂ y)
    (hdet : IsDetermined (moschovakisCodingPayoff U A le R)) :
    ∃ S ∈ Γ,
      (∀ u v : ℕ → ℕ, interleaveSeq u v ∈ S → u ∈ A ∧ R u v) ∧
      (∀ u ∈ A, (∃ v : ℕ → ℕ, R u v) →
        ∃ u' ∈ A, le u' u ∧ le u u' ∧ ∃ v : ℕ → ℕ, interleaveSeq u' v ∈ S) := by
  rcases isDetermined_iff.mp hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · exact False.elim (not_isWinningOne_moschovakisCodingPayoff hadq hcs hpre hinv hσ)
  · obtain ⟨f, hf_cont, hf⟩ := exists_uniform_code_of_isWinningTwo hadq hcs hpre hP_Γ hP_spec hτ
    let M₁ : Set (ℕ → ℕ) := {r : ℕ → ℕ | oddSubseq r ∈ A}
    let M₂ : Set (ℕ → ℕ) := {r : ℕ → ℕ | interleaveSeq (f (oddSubseq r)) (evenSubseq r) ∈ U}
    have hM₁ : M₁ ∈ Γ := hadq.2.1 continuous_oddSubseq hA_Γ
    have hM₂ : M₂ ∈ Γ :=
      hadq.2.1 (continuous_interleaveSeq.comp
        ((hf_cont.comp continuous_oddSubseq).prodMk continuous_evenSubseq)) hcs.1
    let S : Set (ℕ → ℕ) := {z : ℕ → ℕ | ∃ x : ℕ → ℕ, interleaveSeq z x ∈ M₁ ∩ M₂}
    refine ⟨S, hadq.2.2.2.2 (hadq.2.2.1 hM₁ hM₂), fun u v ⟨x, hxA, hxU⟩ ↦ ?_,
      fun u huA ⟨v, huv⟩ ↦ ?_⟩
    · simp only [M₁, M₂, mem_ofPred_eq, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
        at hxA hxU
      exact (hf x hxA).1 u v hxU
    · obtain ⟨u', hu'A, h1, h2, v', hv'⟩ :=
        (hf u huA).2 u huA (hpre.refl ⟨u, huA⟩) ⟨v, huv⟩
      refine ⟨u', hu'A, h1, h2, v', u, ?_, ?_⟩
      · simpa [M₁, oddSubseq_interleaveSeq] using huA
      · simpa [M₂, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using hv'

/-- The boldface pointclass `{B : Set (ℕ → ℕ) | AnalyticSet B}` is boldface adequate. -/
theorem isBoldfaceAdequate_analyticSet :
    IsBoldfaceAdequate {B : Set (ℕ → ℕ) | AnalyticSet B} := by
  refine ⟨fun hF ↦ hF.analyticSet,
    fun hg hB ↦ ((isProjectiveSigma_one_iff_analyticSet.mpr hB).preimage hg).analyticSet,
    fun h1 h2 ↦ (h1.isProjectiveSigma_one.inter h2.isProjectiveSigma_one).analyticSet,
    fun hB ↦ AnalyticSet.iUnion hB,
    fun {B} hB ↦ ?_⟩
  have hpre : IsProjectiveSigma 1 ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ interleaveSeq p.1 p.2) ⁻¹' B) :=
    (isProjectiveSigma_one_iff_analyticSet.mpr hB).preimage continuous_interleaveSeq
  have heq : {x : ℕ → ℕ | ∃ y : ℕ → ℕ, interleaveSeq x y ∈ B} =
      Prod.fst '' ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ interleaveSeq p.1 p.2) ⁻¹' B) := by
    ext x; simp [mem_image, Prod.exists]
  rw [heq]
  exact hpre.fst_image.analyticSet

private def patchInterleavePrefix (e : ℕ → ℕ) (u : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin u.length ↦
    if i.1 % 2 = 1 then u[i.1]
    else if (i.1 / 2) % 2 = 0 then e (i.1 / 4)
    else u[2 * ((i.1 / 2) / 2)]'(by omega)

private lemma patchInterleavePrefix_seqPrefix (e z y : ℕ → ℕ) (n : ℕ) :
    patchInterleavePrefix e (seqPrefix (interleaveSeq z y) n) =
      seqPrefix (interleaveSeq (interleaveSeq e z) y) n := by
  apply List.ext_getElem (by simp [patchInterleavePrefix])
  intro i hi₁ hi₂
  have hi : i < n := by simpa [patchInterleavePrefix] using hi₁
  simp only [patchInterleavePrefix, List.getElem_ofFn, getElem_seqPrefix]
  by_cases hodd : i % 2 = 1
  · have hne : i % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte]
    rw [interleaveSeq_def, interleaveSeq_def]
    simp [hne]
  · have hev : i % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte]
    by_cases hdiv : (i / 2) % 2 = 0
    · simp only [hdiv, ↓reduceIte]
      rw [interleaveSeq_def]
      simp only [hev, ↓reduceIte]
      rw [interleaveSeq_def]
      simp [hdiv, Nat.div_div_eq_div_mul]
    · simp only [hdiv, ↓reduceIte]
      rw [interleaveSeq_def, interleaveSeq_def]
      simp only [hev, ↓reduceIte]
      rw [interleaveSeq_def]
      have h2m : (2 * (i / 2 / 2)) % 2 = 0 := by omega
      have h2d : (2 * (i / 2 / 2)) / 2 = i / 2 / 2 := by omega
      simp [hdiv, h2m, h2d]

private def codeList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (codeList xs) + 1

private def decodeList : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    have : (Nat.unpair k).2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
    (Nat.unpair k).1 :: decodeList (Nat.unpair k).2

private lemma decodeList_codeList (s : List ℕ) : decodeList (codeList s) = s := by
  induction s with
  | nil => simp [codeList, decodeList]
  | cons x xs ih =>
    simp only [codeList, decodeList, Nat.unpair_pair, ih]

/-- Universal analytic set on Baire space coding projections of closed subsets of
`(ℕ → ℕ) × (ℕ → ℕ)` via finite-prefix indicators. -/
def analyticUnivSet : Set (ℕ → ℕ) :=
  {w : ℕ → ℕ | ∃ y : ℕ → ℕ, ∀ n : ℕ,
    evenSubseq w (codeList (seqPrefix (interleaveSeq (oddSubseq w) y) n)) = 0}

/-- Continuous s-m-n parameter-fixing function for `analyticUnivSet`. -/
def analyticSmn (c e : ℕ → ℕ) (k : ℕ) : ℕ :=
  c (codeList (patchInterleavePrefix e (decodeList k)))

private lemma continuous_analyticSmn :
    Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ analyticSmn p.1 p.2) := by
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun p ↦ ?_
  let u := decodeList k
  let idx := codeList (patchInterleavePrefix p.2 u)
  let U : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    {q | q.1 idx = p.1 idx} ∩ (⋂ i : Fin u.length, {q | q.2 (i.1 / 4) = p.2 (i.1 / 4)})
  have hU_open : IsOpen U :=
    (isOpen_preimage_eq_nat ((continuous_apply idx).comp continuous_fst) (p.1 idx)).inter
      (isOpen_iInter_of_finite fun i : Fin u.length ↦
        isOpen_preimage_eq_nat ((continuous_apply (i.1 / 4)).comp continuous_snd) (p.2 (i.1 / 4)))
  have hev : ∀ᶠ q : (ℕ → ℕ) × (ℕ → ℕ) in 𝓝 p, analyticSmn q.1 q.2 k = analyticSmn p.1 p.2 k := by
    filter_upwards [hU_open.mem_nhds ⟨rfl, mem_iInter.mpr fun _ ↦ rfl⟩] with q hq
    have hpatch : patchInterleavePrefix q.2 u = patchInterleavePrefix p.2 u :=
      List.ext_getElem (by simp [patchInterleavePrefix]) fun i hi₁ _ ↦ by
        have hi : i < u.length := by simpa [patchInterleavePrefix] using hi₁
        simp only [patchInterleavePrefix, List.getElem_ofFn]
        split_ifs
        · rfl
        · exact mem_iInter.mp hq.2 ⟨i, hi⟩
        · rfl
    simp only [analyticSmn, u, hpatch]
    exact hq.1
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma analyticSet_analyticUnivSet : AnalyticSet analyticUnivSet := by
  let F : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    ⋂ n : ℕ, {p | evenSubseq p.1 (codeList (seqPrefix (interleaveSeq (oddSubseq p.1) p.2) n)) = 0}
  have hF_closed : IsClosed F := by
    refine isClosed_iInter fun n ↦ isClosed_iff_clusterPt.mpr fun p hp ↦ ?_
    let s := seqPrefix (interleaveSeq (oddSubseq p.1) p.2) n
    let idx := codeList s
    let U : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
      {q | evenSubseq q.1 idx = evenSubseq p.1 idx} ∩
      (⋂ i : Fin n, {q | oddSubseq q.1 i.1 = oddSubseq p.1 i.1}) ∩
      (⋂ i : Fin n, {q | q.2 i.1 = p.2 i.1})
    have hU : IsOpen U :=
      ((isOpen_preimage_eq_nat
          ((continuous_apply idx).comp (continuous_evenSubseq.comp continuous_fst))
          (evenSubseq p.1 idx)).inter
        (isOpen_iInter_of_finite fun i : Fin n ↦
          isOpen_preimage_eq_nat
            ((continuous_apply i.1).comp (continuous_oddSubseq.comp continuous_fst))
            (oddSubseq p.1 i.1))).inter
      (isOpen_iInter_of_finite fun i : Fin n ↦
        isOpen_preimage_eq_nat ((continuous_apply i.1).comp continuous_snd) (p.2 i.1))
    obtain ⟨q, hqU, hqF⟩ := (clusterPt_principal_iff.mp hp) U
      (hU.mem_nhds ⟨⟨rfl, mem_iInter.mpr fun _ ↦ rfl⟩, mem_iInter.mpr fun _ ↦ rfl⟩)
    have hseq : seqPrefix (interleaveSeq (oddSubseq q.1) q.2) n = s :=
      List.ext_getElem (by simp [s]) fun i hi₁ _ ↦ by
        have hi : i < n := by simpa using hi₁
        simp only [s, getElem_seqPrefix, interleaveSeq_def]
        split_ifs
        · exact mem_iInter.mp hqU.1.2 ⟨i / 2, by omega⟩
        · exact mem_iInter.mp hqU.2 ⟨i / 2, by omega⟩
    exact hqU.1.1.symm.trans (by simpa [idx, hseq] using hqF)
  have heq : analyticUnivSet = Prod.fst '' F := by
    ext w
    simp only [analyticUnivSet, F, mem_ofPred_eq, mem_image, mem_iInter, Prod.exists,
      exists_and_right, exists_eq_right]
  exact (isProjectiveSigma_one_iff.mpr ⟨F, hF_closed, heq⟩).analyticSet

/-- Canonical **universal analytic coding system** on `{B : Set (ℕ → ℕ) | AnalyticSet B}` with
continuous s-m-n parameter fixing. -/
theorem isCodingSystem_analyticSet :
    IsCodingSystem {B : Set (ℕ → ℕ) | AnalyticSet B} analyticUnivSet analyticSmn := by
  classical
  refine ⟨analyticSet_analyticUnivSet, ?_, continuous_analyticSmn, fun c e z ↦ ?_⟩
  · intro B hB
    obtain ⟨F, hF_closed, hB_eq⟩ := isProjectiveSigma_one_iff.mp hB.isProjectiveSigma_one
    let F' : Set (ℕ → ℕ) := {z : ℕ → ℕ | (evenSubseq z, oddSubseq z) ∈ F}
    have hF'_closed : IsClosed F' :=
      hF_closed.preimage (continuous_evenSubseq.prodMk continuous_oddSubseq)
    let c : ℕ → ℕ := fun k ↦ if (wordCylinder (decodeList k) ∩ F').Nonempty then 0 else 1
    refine ⟨c, Set.ext fun x ↦ ?_⟩
    rw [hB_eq]
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_ofPred_eq,
      analyticUnivSet, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    refine ⟨fun ⟨y, hyF⟩ ↦ ⟨y, fun n ↦ ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
    · have hne : (wordCylinder (decodeList (codeList (seqPrefix (interleaveSeq x y) n))) ∩
          F').Nonempty := by
        rw [decodeList_codeList]
        exact ⟨interleaveSeq x y, self_mem_wordCylinder_seqPrefix _ n,
          by simpa [F', evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using hyF⟩
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hne)
    · have hmemF' : interleaveSeq x y ∈ F' := by
        rw [← hF'_closed.closure_eq, mem_closure_iff]
        intro U hU hzU
        obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hzU
        have hcn : c (codeList (seqPrefix (interleaveSeq x y) n)) = 0 := hy n
        have hne : (wordCylinder (seqPrefix (interleaveSeq x y) n) ∩ F').Nonempty := by
          by_contra hnot
          have hc1 : c (codeList (seqPrefix (interleaveSeq x y) n)) = 1 := by
            simp only [c, decodeList_codeList]
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
          omega
        obtain ⟨z, hz1, hz2⟩ := hne
        exact ⟨z, hn hz1, hz2⟩
      simpa [F', evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using hmemF'
  · simp only [analyticUnivSet, mem_ofPred_eq, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq,
      analyticSmn, decodeList_codeList, patchInterleavePrefix_seqPrefix]

/-- Unconditional `0`-axiom non-degenerate witness for Moschovakis's coding framework on the
boldface adequate analytic pointclass `{B : Set (ℕ → ℕ) | AnalyticSet B}` and the infinite
prewellordering `x 0 ≤ y 0` of order type `ω`. -/
theorem exists_moschovakis_coding_witness :
    ∃ (Γ : Set (Set (ℕ → ℕ))) (U : Set (ℕ → ℕ)) (smn : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ))
      (A P_lt : Set (ℕ → ℕ))
      (le : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop),
      IsBoldfaceAdequate Γ ∧ IsCodingSystem Γ U smn ∧ A ∈ Γ ∧ P_lt ∈ Γ ∧
      IsPrewellordering (fun a b : A ↦ le a.1 b.1) ∧
      (∀ x ∈ A, ∀ w : ℕ → ℕ, interleaveSeq w x ∈ P_lt ↔ w ∈ A ∧ le w x ∧ ¬ le x w) ∧
      (∀ x₁ x₂ y : ℕ → ℕ, x₁ ∈ A → x₂ ∈ A → le x₁ x₂ → le x₂ x₁ → R x₁ y → R x₂ y) ∧
      (∀ x ∈ A, ∃ y : ℕ → ℕ, R x y) ∧
      ∃ c : ℕ → ℕ,
        (∀ u v : ℕ → ℕ, interleaveSeq c (interleaveSeq u v) ∈ U → u ∈ A ∧ R u v) ∧
        (∀ u ∈ A, (∃ v : ℕ → ℕ, R u v) → ∃ u' ∈ A, le u' u ∧ le u u' ∧
          ∃ v : ℕ → ℕ, interleaveSeq c (interleaveSeq u' v) ∈ U) := by
  let Γ : Set (Set (ℕ → ℕ)) := {B : Set (ℕ → ℕ) | AnalyticSet B}
  let A : Set (ℕ → ℕ) := Set.univ
  let le : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun x y ↦ x 0 ≤ y 0
  let P_lt : Set (ℕ → ℕ) := {w : ℕ → ℕ | evenSubseq w 0 < oddSubseq w 0}
  let R : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun x y ↦ y 0 = x 0
  let S : Set (ℕ → ℕ) := {z : ℕ → ℕ | oddSubseq z 0 = evenSubseq z 0}
  have hP_open : IsOpen P_lt := by
    have heq : P_lt = ⋃ n : ℕ, ⋃ m : {m : ℕ // n < m},
        ({w : ℕ → ℕ | evenSubseq w 0 = n} ∩ {w : ℕ → ℕ | oddSubseq w 0 = m.1}) := by
      ext w
      simp only [P_lt, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Subtype.exists]
      exact ⟨fun h ↦ ⟨evenSubseq w 0, oddSubseq w 0, h, rfl, rfl⟩,
        fun ⟨n, m, hnm, hn, hm⟩ ↦ hn.symm ▸ hm.symm ▸ hnm⟩
    rw [heq]
    exact isOpen_iUnion fun n ↦ isOpen_iUnion fun m ↦
      (isOpen_preimage_eq_nat ((continuous_apply 0).comp continuous_evenSubseq) n).inter
        (isOpen_preimage_eq_nat ((continuous_apply 0).comp continuous_oddSubseq) m.1)
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_apply 0).comp continuous_oddSubseq)
      ((continuous_apply 0).comp continuous_evenSubseq)
  have hS_an : S ∈ Γ := hS_closed.analyticSet
  obtain ⟨c, hc⟩ := isCodingSystem_analyticSet.2.1 S hS_an
  refine ⟨Γ, analyticUnivSet, analyticSmn, A, P_lt, le, R, isBoldfaceAdequate_analyticSet,
    isCodingSystem_analyticSet, isClosed_univ.analyticSet, hP_open.measurableSet.analyticSet,
    ?_, ?_, ?_, ?_, c, ?_, ?_⟩
  · exact ⟨fun x y ↦ le_total (x.1 0) (y.1 0), fun _ _ _ h1 h2 ↦ h1.trans h2,
      (InvImage.wf (fun a : A ↦ a.1 0) wellFounded_lt).mono fun a b h ↦ by
        change a.1 0 < b.1 0; omega⟩
  · intro x _ w
    change evenSubseq (interleaveSeq w x) 0 < oddSubseq (interleaveSeq w x) 0 ↔
      w ∈ Set.univ ∧ w 0 ≤ x 0 ∧ ¬ x 0 ≤ w 0
    rw [evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    simp only [mem_univ, true_and]; omega
  · intro x₁ x₂ y _ _ h1 h2 hy; exact hy.trans (le_antisymm h1 h2)
  · intro x _; exact ⟨x, rfl⟩
  · intro u v hmem
    have hS : interleaveSeq u v ∈ S := (Set.ext_iff.mp hc _).mpr hmem
    change oddSubseq (interleaveSeq u v) 0 = evenSubseq (interleaveSeq u v) 0 at hS
    rw [oddSubseq_interleaveSeq, evenSubseq_interleaveSeq] at hS
    exact ⟨trivial, hS⟩
  · intro u _ _
    refine ⟨u, trivial, le_rfl, le_rfl, u, (Set.ext_iff.mp hc _).mp ?_⟩
    change oddSubseq (interleaveSeq u u) 0 = evenSubseq (interleaveSeq u u) 0
    rw [oddSubseq_interleaveSeq, evenSubseq_interleaveSeq]

end MoschovakisCoding

end Descriptive
