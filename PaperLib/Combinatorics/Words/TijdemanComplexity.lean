module

public import PaperLib.Combinatorics.Words.AbelianBalance
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tijdeman's Complexity Theorem via Recurrent Rauzy Coboundaries

This module formalizes Tijdeman's subword complexity theorem for one-sided infinite words over
finite alphabets under standard Lean axioms, using an algebraic coboundary argument on the
recurrent Rauzy factor graph. If `w : ℕ → α` admits asymptotic letter frequencies and satisfies
`oneSidedComplexity w n ≤ (Fintype.card α - 1) * n` at some length `n : ℕ`, then the letter
frequency vector `letterFrequency w : α → ℝ` is linearly dependent over `ℚ`; equivalently, any
word with rationally independent letter frequencies satisfies
`(Fintype.card α - 1) * n + 1 ≤ oneSidedComplexity w n` for every `n : ℕ`.

## Main declarations

* `InfiniteWord.exists_lt_oneSidedComplexity_succ_add_one_le`: if `p_w(n) ≤ c * n`, some level
  `k < n` satisfies `p_w(k + 1) + 1 ≤ p_w(k) + c`.
* `InfiniteWord.recurrentLanguageOfLength`, `InfiniteWord.recurrentComplexity`,
  `InfiniteWord.exists_forall_mem_recurrentLanguageOfLength_of_ge`,
  `InfiniteWord.recurrentComplexity_succ_add_oneSidedComplexity_le`: the language and complexity
  of infinitely occurring length-`n` factors, uniform tail thresholds, and growth dominance by
  ordinary subword complexity.
* `InfiniteWord.eq_of_forall_recurrentLanguageOfLength_succ`,
  `InfiniteWord.exists_ne_zero_coboundary_of_recurrentComplexity_succ_le`: connectedness
  invariance on the recurrent Rauzy graph and rank-nullity existence of a nonzero rational letter
  weight that is a coboundary on recurrent `(k + 1)`-factors.
* `InfiniteWord.sum_smul_letterFrequency_eq_zero_of_bounded_prefix_sum`,
  `InfiniteWord.exists_ne_zero_sum_smul_letterFrequency_eq_zero_of_oneSidedComplexity_le`,
  `InfiniteWord.not_linearIndependent_letterFrequency_of_oneSidedComplexity_le`: bounded prefix
  sums force frequency orthogonality, yielding Tijdeman's theorem.
* `InfiniteWord.not_hasRationallyIndependentFrequencies_of_oneSidedComplexity_le`,
  `InfiniteWord.add_one_mul_le_oneSidedComplexity_of_hasRationallyIndependentFrequencies`,
  `InfiniteWord.add_one_le_oneSidedComplexity_bool_of_hasRationallyIndependentFrequencies`:
  contrapositive complexity lower bounds for rationally independent letter frequencies.
* `InfiniteWord.altBool_tijdeman_sharpness`, `InfiniteWord.finThree_tijdeman_sharpness`: concrete
  sharpness witnesses over `Bool` and `Fin 3` attaining `(Fintype.card α - 1) * n` with equality.
-/

public section

open Filter

namespace InfiniteWord

/-! ### 1. Low-Growth Level Extraction -/

section LowGrowth

variable {α : Type*}

/-- If `oneSidedComplexity w n ≤ c * n`, then some level `k < n` has strict growth `< c`, i.e.,
`oneSidedComplexity w (k + 1) + 1 ≤ oneSidedComplexity w k + c`. -/
theorem exists_lt_oneSidedComplexity_succ_add_one_le {w : ℕ → α} {c n : ℕ}
    (hn : oneSidedComplexity w n ≤ c * n) :
    ∃ k < n, oneSidedComplexity w (k + 1) + 1 ≤ oneSidedComplexity w k + c := by
  by_contra h
  push Not at h
  have hind : ∀ m ≤ n, 1 + c * m ≤ oneSidedComplexity w m := by
    intro m hm
    induction m with
    | zero => simp [oneSidedComplexity_zero]
    | succ m ih =>
      have hm' : m < n := Nat.lt_of_succ_le hm
      have h1 := ih (Nat.le_of_lt hm')
      have h2 := h m hm'
      rw [Nat.mul_succ]
      omega
  have hn' := hind n le_rfl
  omega

end LowGrowth

/-! ### 2. Recurrent Factor Language and Recurrent Rauzy Graph -/

section RecurrentLanguage

variable {α : Type*}

/-- The recurrent factor language of length `n` of `w : ℕ → α`: the set of length-`n` factors
that occur at arbitrarily large positions in `w`. -/
def recurrentLanguageOfLength (w : ℕ → α) (n : ℕ) : Set (List α) :=
  {u | ∀ N : ℕ, ∃ i ≥ N, infSlice w i n = u}

/-- Definitional unfolding of `InfiniteWord.recurrentLanguageOfLength`. -/
theorem recurrentLanguageOfLength_def (w : ℕ → α) (n : ℕ) :
    recurrentLanguageOfLength w n = {u | ∀ N : ℕ, ∃ i ≥ N, infSlice w i n = u} := by rfl

/-- Membership characterization for `InfiniteWord.recurrentLanguageOfLength`. -/
@[simp, grind =]
theorem mem_recurrentLanguageOfLength_iff {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ recurrentLanguageOfLength w n ↔ ∀ N : ℕ, ∃ i ≥ N, infSlice w i n = u := by rfl

/-- Every recurrent factor of length `n` occurs in `oneSidedLanguageOfLength w n`. -/
theorem recurrentLanguageOfLength_subset_oneSidedLanguageOfLength (w : ℕ → α) (n : ℕ) :
    recurrentLanguageOfLength w n ⊆ oneSidedLanguageOfLength w n := by
  intro u hu
  obtain ⟨i, _, hi⟩ := hu 0
  exact mem_oneSidedLanguageOfLength_iff.2 ⟨i, hi⟩

/-- Every factor in `recurrentLanguageOfLength w n` has length `n`. -/
theorem length_eq_of_mem_recurrentLanguageOfLength {w : ℕ → α} {n : ℕ} {u : List α}
    (hu : u ∈ recurrentLanguageOfLength w n) : u.length = n :=
  length_eq_of_mem_oneSidedLanguageOfLength
    (recurrentLanguageOfLength_subset_oneSidedLanguageOfLength w n hu)

/-- At length `0`, the recurrent factor language consists solely of `[]`. -/
@[simp]
theorem recurrentLanguageOfLength_zero (w : ℕ → α) : recurrentLanguageOfLength w 0 = {[]} := by
  ext u
  simp only [mem_recurrentLanguageOfLength_iff, infSlice_zero, Set.mem_singleton_iff]
  exact ⟨fun h ↦ (h 0).choose_spec.2.symm, fun hu N ↦ ⟨N, le_rfl, hu.symm⟩⟩

/-- Over a finite alphabet, `recurrentLanguageOfLength w n` is finite. -/
theorem recurrentLanguageOfLength_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (recurrentLanguageOfLength w n).Finite :=
  (oneSidedLanguageOfLength_finite w n).subset
    (recurrentLanguageOfLength_subset_oneSidedLanguageOfLength w n)

/-- Over a finite alphabet, there is a uniform index `N₀` beyond which every length-`n` slice of
`w` belongs to `recurrentLanguageOfLength w n`. -/
theorem exists_forall_mem_recurrentLanguageOfLength_of_ge [Finite α] (w : ℕ → α) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀, infSlice w i n ∈ recurrentLanguageOfLength w n := by
  classical
  let S : Set (List α) := oneSidedLanguageOfLength w n \ recurrentLanguageOfLength w n
  have hSfin : S.Finite := (oneSidedLanguageOfLength_finite w n).sdiff
  have hex : ∀ u : S, ∃ B : ℕ, ∀ i ≥ B, infSlice w i n ≠ u.1 := by
    intro u
    have hnot : u.1 ∉ recurrentLanguageOfLength w n := u.2.2
    rw [mem_recurrentLanguageOfLength_iff] at hnot
    push Not at hnot
    exact hnot
  choose B hB using hex
  have : Finite S := hSfin.to_subtype
  let eS : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let N₀ : ℕ := (Finset.univ : Finset (Fin (Nat.card S))).sup fun j ↦ B (eS.symm j)
  refine ⟨N₀, fun i hi ↦ ?_⟩
  by_contra hnot
  have huS : infSlice w i n ∈ S := ⟨mem_oneSidedLanguageOfLength_iff.2 ⟨i, rfl⟩, hnot⟩
  let u : S := ⟨infSlice w i n, huS⟩
  have hle : B u ≤ N₀ := by
    have h1 : B (eS.symm (eS u)) ≤ N₀ :=
      Finset.le_sup (f := fun j ↦ B (eS.symm j)) (Finset.mem_univ (eS u))
    rwa [Equiv.symm_apply_apply] at h1
  exact hB u i (hle.trans hi) rfl

/-- The length-`k` prefix of a recurrent `(k + 1)`-factor is a recurrent `k`-factor. -/
theorem take_mem_recurrentLanguageOfLength {w : ℕ → α} {k : ℕ} {e : List α}
    (he : e ∈ recurrentLanguageOfLength w (k + 1)) :
    e.take k ∈ recurrentLanguageOfLength w k := by
  intro N
  obtain ⟨i, hi, rfl⟩ := he N
  exact ⟨i, hi, by simp [infSlice_take]⟩

/-- The length-`k` suffix of a recurrent `(k + 1)`-factor is a recurrent `k`-factor. -/
theorem drop_one_mem_recurrentLanguageOfLength {w : ℕ → α} {k : ℕ} {e : List α}
    (he : e ∈ recurrentLanguageOfLength w (k + 1)) :
    e.drop 1 ∈ recurrentLanguageOfLength w k := by
  intro N
  obtain ⟨i, hi, rfl⟩ := he N
  exact ⟨i + 1, by omega, by simp [infSlice_drop]⟩

/-- For a recurrent one-sided word, `recurrentLanguageOfLength` coincides with
`oneSidedLanguageOfLength`. -/
theorem recurrentLanguageOfLength_eq_oneSidedLanguageOfLength_of_isRecurrentOneSided
    {w : ℕ → α} (hw : IsRecurrentOneSided w) (n : ℕ) :
    recurrentLanguageOfLength w n = oneSidedLanguageOfLength w n := by
  refine Set.Subset.antisymm (recurrentLanguageOfLength_subset_oneSidedLanguageOfLength w n) ?_
  intro u hu N
  have hlen : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
  obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hu
  have hmem : infSlice w i n ∈ oneSidedWordFactors w := by
    rw [mem_oneSidedWordFactors_iff, hlen]
    exact ⟨i, rfl⟩
  simpa [hlen] using isRecurrentOneSided_iff.1 hw (infSlice w i n) hmem N

/-- Recurrent subword complexity: the number of length-`n` factors occurring infinitely often
in `w`. -/
noncomputable def recurrentComplexity (w : ℕ → α) (n : ℕ) : ℕ :=
  (recurrentLanguageOfLength w n).ncard

/-- Definitional unfolding of `InfiniteWord.recurrentComplexity`. -/
theorem recurrentComplexity_def (w : ℕ → α) (n : ℕ) :
    recurrentComplexity w n = (recurrentLanguageOfLength w n).ncard := by rfl

/-- Recurrent complexity at length `0` is `1`. -/
@[simp]
theorem recurrentComplexity_zero (w : ℕ → α) : recurrentComplexity w 0 = 1 := by
  rw [recurrentComplexity_def, recurrentLanguageOfLength_zero, Set.ncard_singleton]

/-- Over a finite alphabet, recurrent complexity is strictly positive at every length. -/
theorem recurrentComplexity_pos [Finite α] (w : ℕ → α) (n : ℕ) : 0 < recurrentComplexity w n := by
  obtain ⟨N₀, hN₀⟩ := exists_forall_mem_recurrentLanguageOfLength_of_ge w n
  exact (Set.ncard_pos (recurrentLanguageOfLength_finite w n)).2 ⟨infSlice w N₀ n, hN₀ N₀ le_rfl⟩

/-- Recurrent complexity is at most ordinary subword complexity. -/
theorem recurrentComplexity_le_oneSidedComplexity [Finite α] (w : ℕ → α) (n : ℕ) :
    recurrentComplexity w n ≤ oneSidedComplexity w n :=
  Set.ncard_le_ncard (recurrentLanguageOfLength_subset_oneSidedLanguageOfLength w n)
    (oneSidedLanguageOfLength_finite w n)

/-- For a recurrent one-sided word, `recurrentComplexity` equals `oneSidedComplexity`. -/
theorem recurrentComplexity_eq_oneSidedComplexity_of_isRecurrentOneSided
    {w : ℕ → α} (hw : IsRecurrentOneSided w) (n : ℕ) :
    recurrentComplexity w n = oneSidedComplexity w n := by
  rw [recurrentComplexity_def, oneSidedComplexity_def,
    recurrentLanguageOfLength_eq_oneSidedLanguageOfLength_of_isRecurrentOneSided hw]

/-- First-difference comparison between recurrent complexity and subword complexity: every
transient `k`-factor admits at least one transient `(k + 1)`-factor right extension, whence
`recurrentComplexity w (k + 1) - recurrentComplexity w k ≤
oneSidedComplexity w (k + 1) - oneSidedComplexity w k`. -/
theorem recurrentComplexity_succ_add_oneSidedComplexity_le [Finite α] (w : ℕ → α) (k : ℕ) :
    recurrentComplexity w (k + 1) + oneSidedComplexity w k ≤
      oneSidedComplexity w (k + 1) + recurrentComplexity w k := by
  let L₀ := oneSidedLanguageOfLength w k
  let L₁ := oneSidedLanguageOfLength w (k + 1)
  let V₀ := recurrentLanguageOfLength w k
  let E₀ := recurrentLanguageOfLength w (k + 1)
  have hL₀ : L₀.Finite := oneSidedLanguageOfLength_finite w k
  have hL₁ : L₁.Finite := oneSidedLanguageOfLength_finite w (k + 1)
  have hpart₀ : (L₀ \ V₀).ncard + V₀.ncard = L₀.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset
      (recurrentLanguageOfLength_subset_oneSidedLanguageOfLength w k) hL₀
  have hpart₁ : (L₁ \ E₀).ncard + E₀.ncard = L₁.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset
      (recurrentLanguageOfLength_subset_oneSidedLanguageOfLength w (k + 1)) hL₁
  have hsub : L₀ \ V₀ ⊆ (fun e : List α ↦ e.take k) '' (L₁ \ E₀) := by
    rintro v ⟨hvL, hvV⟩
    obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hvL
    refine ⟨infSlice w i (k + 1), ⟨mem_oneSidedLanguageOfLength_iff.2 ⟨i, rfl⟩, ?_⟩, ?_⟩
    · intro heE
      apply hvV
      have hmem : (infSlice w i (k + 1)).take k ∈ recurrentLanguageOfLength w k :=
        take_mem_recurrentLanguageOfLength heE
      rwa [infSlice_take, min_eq_left (by omega)] at hmem
    · simp [infSlice_take]
  have hdiff_le : (L₀ \ V₀).ncard ≤ (L₁ \ E₀).ncard :=
    (Set.ncard_le_ncard hsub (hL₁.sdiff.image _)).trans (Set.ncard_image_le hL₁.sdiff)
  rw [recurrentComplexity_def, recurrentComplexity_def, oneSidedComplexity_def,
    oneSidedComplexity_def]
  change E₀.ncard + L₀.ncard ≤ L₁.ncard + V₀.ncard
  omega

/-- **Recurrent Rauzy invariance**: over a finite alphabet, any function on
`recurrentLanguageOfLength w k` that is invariant along every recurrent `(k + 1)`-factor
transition `e.take k ↦ e.drop 1` is constant. -/
theorem eq_of_forall_recurrentLanguageOfLength_succ [Finite α] {w : ℕ → α} {k : ℕ} {β : Type*}
    (y : recurrentLanguageOfLength w k → β)
    (hy : ∀ e : recurrentLanguageOfLength w (k + 1),
      y ⟨e.1.drop 1, drop_one_mem_recurrentLanguageOfLength e.2⟩ =
        y ⟨e.1.take k, take_mem_recurrentLanguageOfLength e.2⟩)
    (u v : recurrentLanguageOfLength w k) : y u = y v := by
  obtain ⟨N₀, hN₀⟩ := exists_forall_mem_recurrentLanguageOfLength_of_ge w (k + 1)
  have hv_mem : ∀ j ≥ N₀, infSlice w j k ∈ recurrentLanguageOfLength w k := fun j hj ↦ by
    simpa [infSlice_take] using take_mem_recurrentLanguageOfLength (hN₀ j hj)
  have hstep : ∀ m : ℕ,
      y ⟨infSlice w (N₀ + m) k, hv_mem (N₀ + m) (by omega)⟩ =
        y ⟨infSlice w N₀ k, hv_mem N₀ le_rfl⟩ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have he : infSlice w (N₀ + m) (k + 1) ∈ recurrentLanguageOfLength w (k + 1) :=
        hN₀ (N₀ + m) (by omega)
      have h1 := hy ⟨infSlice w (N₀ + m) (k + 1), he⟩
      have hsrc : (⟨(infSlice w (N₀ + m) (k + 1)).take k,
          take_mem_recurrentLanguageOfLength he⟩ : recurrentLanguageOfLength w k) =
          ⟨infSlice w (N₀ + m) k, hv_mem (N₀ + m) (by omega)⟩ :=
        Subtype.ext (by simp [infSlice_take])
      have hdst : (⟨(infSlice w (N₀ + m) (k + 1)).drop 1,
          drop_one_mem_recurrentLanguageOfLength he⟩ : recurrentLanguageOfLength w k) =
          ⟨infSlice w (N₀ + (m + 1)) k, hv_mem (N₀ + (m + 1)) (by omega)⟩ :=
        Subtype.ext (by simp [infSlice_drop, Nat.add_assoc])
      rw [← hdst, h1, hsrc, ih]
  have heq_base : ∀ x : recurrentLanguageOfLength w k,
      y x = y ⟨infSlice w N₀ k, hv_mem N₀ le_rfl⟩ := by
    intro x
    obtain ⟨i, hi, hix⟩ := x.2 N₀
    have hx : x = ⟨infSlice w (N₀ + (i - N₀)) k, hv_mem (N₀ + (i - N₀)) (by omega)⟩ :=
      Subtype.ext (by dsimp only; rw [Nat.add_sub_of_le hi, hix])
    rw [hx, hstep (i - N₀)]
  rw [heq_base u, heq_base v]

end RecurrentLanguage

/-! ### 3. Rauzy Coboundary Existence and Bounded Prefix Sums -/

section Coboundary

variable {α : Type*}

/-- **Recurrent Rauzy coboundary existence**: if at level `k` the recurrent complexities satisfy
`recurrentComplexity w (k + 1) + 2 ≤ Fintype.card α + recurrentComplexity w k`, then there exist a
nonzero rational weight vector `q : α → ℚ` and a vertex potential
`y : recurrentLanguageOfLength w k → ℚ` such that `q (e[0]) = y (e.drop 1) - y (e.take k)` for
every recurrent `(k + 1)`-factor `e`. -/
theorem exists_ne_zero_coboundary_of_recurrentComplexity_succ_le [Fintype α] {w : ℕ → α} {k : ℕ}
    (hk : recurrentComplexity w (k + 1) + 2 ≤ Fintype.card α + recurrentComplexity w k) :
    ∃ (q : α → ℚ) (y : recurrentLanguageOfLength w k → ℚ), q ≠ 0 ∧
      ∀ (e : List α) (he : e ∈ recurrentLanguageOfLength w (k + 1)),
        q (e[0]'(by rw [length_eq_of_mem_recurrentLanguageOfLength he]; omega)) =
          y ⟨e.drop 1, drop_one_mem_recurrentLanguageOfLength he⟩ -
            y ⟨e.take k, take_mem_recurrentLanguageOfLength he⟩ := by
  classical
  let V₀ := recurrentLanguageOfLength w k
  let E₀ := recurrentLanguageOfLength w (k + 1)
  have hfinV : Finite V₀ := (recurrentLanguageOfLength_finite w k).to_subtype
  have hfinE : Finite E₀ := (recurrentLanguageOfLength_finite w (k + 1)).to_subtype
  let vCard := Nat.card V₀
  let eCard := Nat.card E₀
  have hvCard : vCard = recurrentComplexity w k := by
    rw [recurrentComplexity_def, ← Nat.card_coe_set_eq]
  have heCard : eCard = recurrentComplexity w (k + 1) := by
    rw [recurrentComplexity_def, ← Nat.card_coe_set_eq]
  let eV : V₀ ≃ Fin vCard := Finite.equivFin V₀
  let eE : E₀ ≃ Fin eCard := Finite.equivFin E₀
  let Φ : ((α → ℚ) × (Fin vCard → ℚ)) →ₗ[ℚ] (Fin eCard → ℚ) :=
    { toFun := fun p j ↦
        let e : E₀ := eE.symm j
        p.1 (e.1[0]'(by rw [length_eq_of_mem_recurrentLanguageOfLength e.2]; omega)) -
          (p.2 (eV ⟨e.1.drop 1, drop_one_mem_recurrentLanguageOfLength e.2⟩) -
            p.2 (eV ⟨e.1.take k, take_mem_recurrentLanguageOfLength e.2⟩))
      map_add' := fun x y ↦ by ext j; simp; ring
      map_smul' := fun c x ↦ by ext j; simp; ring }
  let ψ : ℚ →ₗ[ℚ] ((α → ℚ) × (Fin vCard → ℚ)) :=
    { toFun := fun c ↦ (0, fun _ ↦ c)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp }
  have hdim_dom : Module.finrank ℚ ((α → ℚ) × (Fin vCard → ℚ)) = Fintype.card α + vCard := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
  have hdim_cod : Module.finrank ℚ (Fin eCard → ℚ) = eCard := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hrnΦ := LinearMap.finrank_range_add_finrank_ker Φ
  have hle_cod : Module.finrank ℚ (LinearMap.range Φ) ≤ eCard := by
    simpa [hdim_cod] using Submodule.finrank_le (LinearMap.range Φ)
  have hkerΦ : 2 ≤ Module.finrank ℚ (LinearMap.ker Φ) := by
    rw [hdim_dom] at hrnΦ
    omega
  have hrnψ := LinearMap.finrank_range_add_finrank_ker ψ
  have hrangeψ : Module.finrank ℚ (LinearMap.range ψ) ≤ 1 := by
    rw [Module.finrank_self] at hrnψ
    omega
  have hnot_le : ¬ (LinearMap.ker Φ ≤ LinearMap.range ψ) := fun hle ↦ by
    have hm := Submodule.finrank_mono hle
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨⟨q, yFin⟩, hzK, hznot⟩ := hnot_le
  let y : V₀ → ℚ := fun u ↦ yFin (eV u)
  have hcob : ∀ (e : List α) (he : e ∈ E₀),
      q (e[0]'(by rw [length_eq_of_mem_recurrentLanguageOfLength he]; omega)) =
        y ⟨e.drop 1, drop_one_mem_recurrentLanguageOfLength he⟩ -
          y ⟨e.take k, take_mem_recurrentLanguageOfLength he⟩ := by
    intro e he
    have h0 := congrFun (LinearMap.mem_ker.1 hzK) (eE ⟨e, he⟩)
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Pi.zero_apply] at h0
    dsimp only [y]
    linarith
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hznot
    obtain ⟨N₀, hN₀⟩ := exists_forall_mem_recurrentLanguageOfLength_of_ge w k
    let v₀ : V₀ := ⟨infSlice w N₀ k, hN₀ N₀ le_rfl⟩
    have hy_inv : ∀ e : E₀,
        y ⟨e.1.drop 1, drop_one_mem_recurrentLanguageOfLength e.2⟩ =
          y ⟨e.1.take k, take_mem_recurrentLanguageOfLength e.2⟩ := by
      intro e
      have hc := hcob e.1 e.2
      rw [hq0, Pi.zero_apply] at hc
      linarith
    have hy_const : ∀ u : V₀, y u = y v₀ := fun u ↦
      eq_of_forall_recurrentLanguageOfLength_succ y hy_inv u v₀
    refine ⟨y v₀, ?_⟩
    ext a
    · simp [ψ, hq0]
    · have hc := hy_const (eV.symm a)
      dsimp only [y] at hc ⊢
      rw [Equiv.apply_symm_apply] at hc
      simp [ψ, hc]
  exact ⟨q, y, hq_ne, hcob⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_range_weight_eq_sum_count [Fintype α] [DecidableEq α]
    (w : ℕ → α) (q : α → ℚ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (q (w i) : ℝ) =
      ∑ a : α, (q a : ℝ) * ((infSlice w 0 N).count a : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hsp : infSlice w 0 (N + 1) = infSlice w 0 N ++ [w N] := by
      simpa [infSlice_one] using infSlice_add w 0 N 1
    rw [hsp]
    have hrhs : ∑ a : α, (q a : ℝ) * (((infSlice w 0 N ++ [w N]).count a : ℕ) : ℝ) =
        (∑ a : α, (q a : ℝ) * ((infSlice w 0 N).count a : ℝ)) +
          ∑ a : α, (q a : ℝ) * (if w N = a then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [List.count_append, List.count_singleton, Nat.cast_add, mul_add]
      by_cases hwa : w N = a <;> simp [hwa]
    rw [hrhs]
    congr 1
    rw [Fintype.sum_eq_single (w N)]
    · simp
    · intro a ha
      simp [Ne.symm ha]

/-- **Bounded weighted prefix sums force frequency orthogonality**: if `w : ℕ → α` admits letter
frequencies over a finite alphabet and `|∑ i ∈ Finset.range N, (q (w i) : ℝ)| ≤ M` eventually for
some rational weight vector `q : α → ℚ`, then `∑ a : α, q a • letterFrequency w a = 0`. -/
theorem sum_smul_letterFrequency_eq_zero_of_bounded_prefix_sum
    [Fintype α] [DecidableEq α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w)
    (q : α → ℚ) {M : ℝ}
    (hbdd : ∀ᶠ N : ℕ in atTop, |∑ i ∈ Finset.range N, (q (w i) : ℝ)| ≤ M) :
    ∑ a : α, q a • letterFrequency w a = 0 := by
  have hf : HasLetterFrequency w (letterFrequency w) :=
    hasLetterFrequency_letterFrequency_of_admits hw
  have htend₁ : Tendsto
      (fun N : ℕ ↦ ∑ a : α, (q a : ℝ) * (((infSlice w 0 N).count a : ℝ) / (N : ℝ)))
      atTop (nhds (∑ a : α, (q a : ℝ) * letterFrequency w a)) :=
    tendsto_finset_sum_real Finset.univ fun a _ ↦
      (hasLetterFrequency_iff.1 hf a).const_mul (q a : ℝ)
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  have htend_bound : Tendsto (fun N : ℕ ↦ max M 0 / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend₀ : Tendsto
      (fun N : ℕ ↦ ∑ a : α, (q a : ℝ) * (((infSlice w 0 N).count a : ℝ) / (N : ℝ)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ htend_bound
    filter_upwards [hbdd, eventually_ge_atTop 1] with N hN hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
    have heq : (∑ a : α, (q a : ℝ) * (((infSlice w 0 N).count a : ℝ) / (N : ℝ))) =
        (∑ i ∈ Finset.range N, (q (w i) : ℝ)) / (N : ℝ) := by
      rw [sum_range_weight_eq_sum_count, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_div_assoc]
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (hN.trans (le_max_left M 0)) hN_pos.le
  have hzero := tendsto_nhds_unique htend₁ htend₀
  simpa only [Rat.smul_def] using hzero

end Coboundary

/-! ### 4. Tijdeman's Complexity Theorem and Corollaries -/

section Tijdeman

variable {α : Type*}

/-- **Quantitative Tijdeman relation**: if `w : ℕ → α` admits letter frequencies over a finite
alphabet and satisfies `oneSidedComplexity w n ≤ (Fintype.card α - 1) * n` for some `n : ℕ`, then
there exists a nonzero rational vector `q : α → ℚ` such that
`∑ a : α, q a • letterFrequency w a = 0`. -/
theorem exists_ne_zero_sum_smul_letterFrequency_eq_zero_of_oneSidedComplexity_le
    [Fintype α] [DecidableEq α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w)
    {n : ℕ} (hn : oneSidedComplexity w n ≤ (Fintype.card α - 1) * n) :
    ∃ q : α → ℚ, q ≠ 0 ∧ ∑ a : α, q a • letterFrequency w a = 0 := by
  classical
  have hpos : 0 < oneSidedComplexity w n := oneSidedComplexity_pos w n
  have hd2 : 2 ≤ Fintype.card α := by
    by_contra hd
    have h0 : Fintype.card α - 1 = 0 := by omega
    rw [h0, Nat.zero_mul] at hn
    omega
  obtain ⟨k, _, hk⟩ := exists_lt_oneSidedComplexity_succ_add_one_le hn
  have hrec := recurrentComplexity_succ_add_oneSidedComplexity_le w k
  have hk_rec : recurrentComplexity w (k + 1) + 2 ≤ Fintype.card α + recurrentComplexity w k := by
    omega
  obtain ⟨q, y, hq_ne, hcob⟩ := exists_ne_zero_coboundary_of_recurrentComplexity_succ_le hk_rec
  obtain ⟨N₀, hN₀⟩ := exists_forall_mem_recurrentLanguageOfLength_of_ge w (k + 1)
  have hv_mem : ∀ j ≥ N₀, infSlice w j k ∈ recurrentLanguageOfLength w k := fun j hj ↦ by
    simpa [infSlice_take] using take_mem_recurrentLanguageOfLength (hN₀ j hj)
  let pot : ℕ → ℚ := fun j ↦ if hj : N₀ ≤ j then y ⟨infSlice w j k, hv_mem j hj⟩ else 0
  have hstep : ∀ i ≥ N₀, q (w i) = pot (i + 1) - pot i := by
    intro i hi
    have he : infSlice w i (k + 1) ∈ recurrentLanguageOfLength w (k + 1) := hN₀ i hi
    have hc := hcob (infSlice w i (k + 1)) he
    have h0 : (infSlice w i (k + 1))[0]'(by
        rw [length_eq_of_mem_recurrentLanguageOfLength he]; omega) = w i := by
      simp [getElem_infSlice]
    have hdst : y ⟨(infSlice w i (k + 1)).drop 1, drop_one_mem_recurrentLanguageOfLength he⟩ =
        pot (i + 1) := by
      have hi1 : N₀ ≤ i + 1 := by omega
      simp only [pot, hi1, ↓reduceDIte]
      congr 1
      exact Subtype.ext (by simp [infSlice_drop])
    have hsrc : y ⟨(infSlice w i (k + 1)).take k, take_mem_recurrentLanguageOfLength he⟩ =
        pot i := by
      simp only [pot, hi, ↓reduceDIte]
      congr 1
      exact Subtype.ext (by simp [infSlice_take])
    rw [← h0, hc, hdst, hsrc]
  have htele : ∀ N ≥ N₀, ∑ i ∈ Finset.Ico N₀ N, q (w i) = pot N - pot N₀ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top hN, ih, hstep N hN]
      ring
  let V₀ := recurrentLanguageOfLength w k
  have hfinV : Finite V₀ := (recurrentLanguageOfLength_finite w k).to_subtype
  let eV : V₀ ≃ Fin (Nat.card V₀) := Finite.equivFin V₀
  let B : ℝ := ∑ j : Fin (Nat.card V₀), |(y (eV.symm j) : ℝ)|
  have hpot_le : ∀ j ≥ N₀, |(pot j : ℝ)| ≤ B := by
    intro j hj
    let u : V₀ := ⟨infSlice w j k, hv_mem j hj⟩
    have hp : pot j = y u := by simp only [pot, hj, ↓reduceDIte]; rfl
    rw [hp]
    have h1 : |(y (eV.symm (eV u)) : ℝ)| ≤ B :=
      Finset.single_le_sum (f := fun m : Fin (Nat.card V₀) ↦ |(y (eV.symm m) : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (eV u))
    rwa [Equiv.symm_apply_apply] at h1
  let C₀ : ℝ := |∑ i ∈ Finset.range N₀, (q (w i) : ℝ)|
  have hbdd : ∀ᶠ N : ℕ in atTop, |∑ i ∈ Finset.range N, (q (w i) : ℝ)| ≤ C₀ + 2 * B := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hsplit : ∑ i ∈ Finset.range N, (q (w i) : ℝ) =
        (∑ i ∈ Finset.range N₀, (q (w i) : ℝ)) + ∑ i ∈ Finset.Ico N₀ N, (q (w i) : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hN]
    have hcast : ∑ i ∈ Finset.Ico N₀ N, (q (w i) : ℝ) = (pot N : ℝ) - (pot N₀ : ℝ) := by
      have ht := congrArg (fun r : ℚ ↦ (r : ℝ)) (htele N hN)
      simpa using ht
    rw [hsplit, hcast]
    have h1 : |(∑ i ∈ Finset.range N₀, (q (w i) : ℝ)) + ((pot N : ℝ) - (pot N₀ : ℝ))| ≤
        |∑ i ∈ Finset.range N₀, (q (w i) : ℝ)| + |(pot N : ℝ) - (pot N₀ : ℝ)| := abs_add_le _ _
    have h2 : |(pot N : ℝ) - (pot N₀ : ℝ)| ≤ |(pot N : ℝ)| + |(pot N₀ : ℝ)| := abs_sub _ _
    have h3 := hpot_le N hN
    have h4 := hpot_le N₀ le_rfl
    dsimp only [C₀]
    linarith
  exact ⟨q, hq_ne, sum_smul_letterFrequency_eq_zero_of_bounded_prefix_sum hw q hbdd⟩

/-- **Tijdeman's theorem**: if a one-sided infinite word `w : ℕ → α` over a finite alphabet admits
letter frequencies and satisfies `oneSidedComplexity w n ≤ (Fintype.card α - 1) * n` for some
`n : ℕ`, then its letter frequencies are `ℚ`-linearly dependent. -/
theorem not_linearIndependent_letterFrequency_of_oneSidedComplexity_le
    [Fintype α] [DecidableEq α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w)
    {n : ℕ} (hn : oneSidedComplexity w n ≤ (Fintype.card α - 1) * n) :
    ¬ LinearIndependent ℚ (letterFrequency w) := by
  obtain ⟨q, hq_ne, hsum⟩ :=
    exists_ne_zero_sum_smul_letterFrequency_eq_zero_of_oneSidedComplexity_le hw hn
  intro hli
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hq_ne
  exact ha (Fintype.linearIndependent_iff.1 hli q hsum a)

/-- If `oneSidedComplexity w n ≤ (Fintype.card α - 1) * n` for some `n : ℕ`, then `w` does not
have rationally independent letter frequencies. -/
theorem not_hasRationallyIndependentFrequencies_of_oneSidedComplexity_le
    [Fintype α] [DecidableEq α] {w : ℕ → α} {n : ℕ}
    (hn : oneSidedComplexity w n ≤ (Fintype.card α - 1) * n) :
    ¬ HasRationallyIndependentFrequencies w := by
  intro h
  obtain ⟨hw, hli⟩ := hasRationallyIndependentFrequencies_iff.1 h
  exact not_linearIndependent_letterFrequency_of_oneSidedComplexity_le hw hn hli

/-- Contrapositive lower bound of Tijdeman's theorem: if `w : ℕ → α` has rationally independent
letter frequencies over a finite alphabet, then
`(Fintype.card α - 1) * n + 1 ≤ oneSidedComplexity w n` for every `n : ℕ`. -/
theorem add_one_mul_le_oneSidedComplexity_of_hasRationallyIndependentFrequencies
    [Fintype α] [DecidableEq α] {w : ℕ → α}
    (hw : HasRationallyIndependentFrequencies w) (n : ℕ) :
    (Fintype.card α - 1) * n + 1 ≤ oneSidedComplexity w n := by
  by_contra hlt
  exact not_hasRationallyIndependentFrequencies_of_oneSidedComplexity_le (n := n) (by omega) hw

/-- Binary specialization of Tijdeman's complexity lower bound: any word `w : ℕ → Bool` with
rationally independent letter frequencies satisfies `n + 1 ≤ oneSidedComplexity w n` for every
`n : ℕ`. -/
theorem add_one_le_oneSidedComplexity_bool_of_hasRationallyIndependentFrequencies
    {w : ℕ → Bool} (hw : HasRationallyIndependentFrequencies w) (n : ℕ) :
    n + 1 ≤ oneSidedComplexity w n := by
  simpa using add_one_mul_le_oneSidedComplexity_of_hasRationallyIndependentFrequencies hw n

end Tijdeman

/-! ### 5. Concrete Sharpness Witnesses -/

section Witnesses

private lemma infSlice_two {α : Type*} (w : ℕ → α) (i : ℕ) :
    infSlice w i 2 = [w i, w (i + 1)] := by
  simpa [infSlice_one] using infSlice_add w i 1 1

private def altBoolWord (i : ℕ) : Bool := decide (i % 2 = 0)

/-- **Binary sharpness witness**: the alternating word `i ↦ decide (i % 2 = 0)` on `Bool` admits
letter frequencies, attains Tijdeman's threshold `oneSidedComplexity w 2 = (2 - 1) * 2 = 2` with
equality at `n = 2`, and has `ℚ`-linearly dependent letter frequencies. -/
theorem altBool_tijdeman_sharpness :
    AdmitsLetterFrequencies (fun i : ℕ ↦ decide (i % 2 = 0)) ∧
      oneSidedComplexity (fun i : ℕ ↦ decide (i % 2 = 0)) 2 = (Fintype.card Bool - 1) * 2 ∧
      ¬ LinearIndependent ℚ (letterFrequency (fun i : ℕ ↦ decide (i % 2 = 0))) ∧
      ¬ HasRationallyIndependentFrequencies (fun i : ℕ ↦ decide (i % 2 = 0)) := by
  have hevp : IsEventuallyPeriodicOneSided altBoolWord :=
    ⟨2, by decide, 0, fun i _ ↦ by simp [altBoolWord]⟩
  have hadm : AdmitsLetterFrequencies altBoolWord :=
    (exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided hevp).1
  have hlang : oneSidedLanguageOfLength altBoolWord 2 = {[true, false], [false, true]} := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, infSlice_two, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
        simp [altBoolWord, Nat.add_mod, hi]
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  have hp2 : oneSidedComplexity altBoolWord 2 = (Fintype.card Bool - 1) * 2 := by
    rw [oneSidedComplexity_def, hlang, Set.ncard_pair (by decide)]
    decide
  exact ⟨hadm, hp2,
    not_linearIndependent_letterFrequency_of_oneSidedComplexity_le hadm hp2.le,
    not_hasRationallyIndependentFrequencies_of_oneSidedComplexity_le hp2.le⟩

private def finThreeWitness (i : ℕ) : Fin 3 :=
  if i % 4 = 1 then 1 else if i % 4 = 3 then 2 else 0

/-- **Ternary sharpness witness**: the `4`-periodic word `0, 1, 0, 2, 0, 1, 0, 2, …` over `Fin 3`
uses all three letters (`oneSidedComplexity w 1 = 3 > (3 - 1) * 1`), attains Tijdeman's threshold
`oneSidedComplexity w 2 = (3 - 1) * 2 = 4` with equality at `n = 2`, admits letter frequencies,
and has `ℚ`-linearly dependent letter frequencies. -/
theorem finThree_tijdeman_sharpness :
    let w : ℕ → Fin 3 := fun i ↦ if i % 4 = 1 then 1 else if i % 4 = 3 then 2 else 0
    AdmitsLetterFrequencies w ∧
      oneSidedComplexity w 1 = 3 ∧
      oneSidedComplexity w 2 = (Fintype.card (Fin 3) - 1) * 2 ∧
      ¬ LinearIndependent ℚ (letterFrequency w) ∧
      ¬ HasRationallyIndependentFrequencies w := by
  change AdmitsLetterFrequencies finThreeWitness ∧
    oneSidedComplexity finThreeWitness 1 = 3 ∧
    oneSidedComplexity finThreeWitness 2 = (Fintype.card (Fin 3) - 1) * 2 ∧
    ¬ LinearIndependent ℚ (letterFrequency finThreeWitness) ∧
    ¬ HasRationallyIndependentFrequencies finThreeWitness
  have hevp : IsEventuallyPeriodicOneSided finThreeWitness :=
    ⟨4, by decide, 0, fun i _ ↦ by simp [finThreeWitness]⟩
  have hadm : AdmitsLetterFrequencies finThreeWitness :=
    (exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided hevp).1
  have hlang1 : oneSidedLanguageOfLength finThreeWitness 1 = {[0], [1], [2]} := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, infSlice_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hmod : i % 4 < 4 := Nat.mod_lt i (by decide)
      interval_cases hr : i % 4 <;> simp [finThreeWitness, hr]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
  have hp1 : oneSidedComplexity finThreeWitness 1 = 3 := by
    rw [oneSidedComplexity_def, hlang1, Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  have hlang2 : oneSidedLanguageOfLength finThreeWitness 2 =
      {[0, 1], [1, 0], [0, 2], [2, 0]} := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, infSlice_two, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hmod : i % 4 < 4 := Nat.mod_lt i (by decide)
      interval_cases hr : i % 4 <;> simp [finThreeWitness, Nat.add_mod, hr]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
  have hp2 : oneSidedComplexity finThreeWitness 2 = (Fintype.card (Fin 3) - 1) * 2 := by
    rw [oneSidedComplexity_def, hlang2, Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    decide
  exact ⟨hadm, hp1, hp2,
    not_linearIndependent_letterFrequency_of_oneSidedComplexity_le hadm hp2.le,
    not_hasRationallyIndependentFrequencies_of_oneSidedComplexity_le hp2.le⟩

end Witnesses

end InfiniteWord
