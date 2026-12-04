module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.DyadicBlocks
public import PaperLib.Analysis.DiscreteMarcinkiewicz.LittlewoodPaley1D

import Mathlib.Analysis.MeanInequalities

/-!
# 1D Sharp Dyadic Littlewood–Paley Equivalence on `ZMod (2 * L)`

Establishes the uniform Hilbert-space-valued 1D sharp dyadic Littlewood–Paley square-function
equivalence on $\mathbb{Z}/(2L)\mathbb{Z}$ (`ZMod (2 * L)`, $L \ge 1$) for all $1 < p < \infty$,
with explicit constants independent of $L$ and the complex Hilbert space $E$:

* Each sharp dyadic projection `ZMod.sharpDyadicProj` onto `ZMod.dyadicBlock L ℓ` is supported on
  at most two adjacent smooth de la Vallée Poussin blocks (`ZMod.smoothIdx₁`, `ZMod.smoothIdx₂`),
  and each smooth block covers at most $3$ (resp. $2$) sharp blocks.
* Combining `ZMod.intervalProj_vector_lp_bound` with `ZMod.littlewoodPaley_upper_bound` yields
  `ZMod.sharpLittlewoodPaley_upper_bound_1D` with constant
  `ZMod.sharpLPUpperConst p = 4 * intervalProjConst p * lpUpperConst p`.
* Exact frequency-domain orthogonality of the sharp dyadic partition yields the reverse inequality
  `ZMod.sharpLittlewoodPaley_lower_bound_1D` by Hilbert-space duality with constant
  `ZMod.sharpLPLowerConst p = sharpLPUpperConst (p / (p - 1))`.

## Main declarations

* `ZMod.sharpDyadicProj`, `ZMod.dft_sharpDyadicProj_apply`, `ZMod.sum_sharpDyadicProj_eq`:
  1D sharp dyadic projection and exact partition-of-unity resolution.
* `ZMod.smoothIdx₁`, `ZMod.smoothIdx₂`: at-most-two smooth de la Vallée Poussin blocks covering
  each sharp dyadic block.
* `ZMod.sharpLPUpperConst`, `ZMod.sharpLPLowerConst`,
  `ZMod.sharpLittlewoodPaley_upper_bound_1D`, `ZMod.sharpLittlewoodPaley_lower_bound_1D`:
  uniform two-sided 1D sharp Littlewood–Paley inequalities for all $1 < p < \infty$.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace ZMod

namespace ZMod

section SharpLP1D

/-- 1D sharp dyadic Fourier projection onto `dyadicBlock L ℓ` on `ZMod (2 * L) → E`.
Returns `0` when `ℓ ∉ activeDyadicIndices L`. -/
noncomputable def sharpDyadicProj (L : ℕ) [NeZero (2 * L)] (ℓ : ℤ) {E : Type*}
    [AddCommGroup E] [Module ℂ E] (f : ZMod (2 * L) → E) : ZMod (2 * L) → E :=
  if ℓ ∈ activeDyadicIndices L then
    intervalProj (2 * L) (dyadicBlockLo L ℓ) (dyadicBlockHi L ℓ) f
  else 0

/-- Definitional formula for `ZMod.sharpDyadicProj`. -/
theorem sharpDyadicProj_def (L : ℕ) [NeZero (2 * L)] (ℓ : ℤ) {E : Type*}
    [AddCommGroup E] [Module ℂ E] (f : ZMod (2 * L) → E) :
    sharpDyadicProj L ℓ f =
      if ℓ ∈ activeDyadicIndices L then
        intervalProj (2 * L) (dyadicBlockLo L ℓ) (dyadicBlockHi L ℓ) f
      else 0 := by rfl

theorem dft_sharpDyadicProj_apply {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (ℓ : ℤ) (f : ZMod (2 * L) → E) (k : ZMod (2 * L)) :
    𝓕 (sharpDyadicProj L ℓ f) k =
      if symmRep L k ∈ dyadicBlock L ℓ then 𝓕 f k else 0 := by
  rw [sharpDyadicProj_def]
  by_cases hℓ : ℓ ∈ activeDyadicIndices L
  · simp only [hℓ, ↓reduceIte, dft_intervalProj_apply, mem_dyadicBlock_iff_val_mem_Icc hL hℓ k]
  · simp only [hℓ, ↓reduceIte, map_zero, Pi.zero_apply]
    have hnot : symmRep L k ∉ dyadicBlock L ℓ := fun hm ↦
      hℓ ((mem_activeDyadicIndices_iff L ℓ).mpr ⟨_, hm⟩)
    simp [hnot]

theorem sum_sharpDyadicProj_eq {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (f : ZMod (2 * L) → E) (x : ZMod (2 * L)) :
    ∑ ℓ ∈ activeDyadicIndices L, sharpDyadicProj L ℓ f x = f x := by
  suffices hfn : ∑ ℓ ∈ activeDyadicIndices L, sharpDyadicProj L ℓ f = f by
    rw [← Finset.sum_apply, hfn]
  apply dft.injective; ext k
  rw [map_sum, Finset.sum_apply]
  rcases existsUnique_activeDyadic_of_zmod hL k with ⟨ℓ₀, ⟨hℓ₀, hm₀⟩, huniq⟩
  rw [Finset.sum_eq_single ℓ₀]
  · simp [dft_sharpDyadicProj_apply hL ℓ₀ f k, hm₀]
  · intro ℓ hℓ hne
    have hnot : symmRep L k ∉ dyadicBlock L ℓ := fun hm ↦ hne (huniq ℓ ⟨hℓ, hm⟩)
    simp [dft_sharpDyadicProj_apply hL ℓ f k, hnot]
  · intro hnot; exact (hnot hℓ₀).elim

private lemma inner_sum_sharpDyadicProj {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f g : ZMod (2 * L) → E) :
    ∑ x : ZMod (2 * L), ⟪f x, g x⟫_ℂ =
      ∑ x : ZMod (2 * L), ∑ ℓ ∈ activeDyadicIndices L,
        ⟪sharpDyadicProj L ℓ f x, sharpDyadicProj L ℓ g x⟫_ℂ := by
  have hN : ((2 * L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hN
  rw [← sum_inner_dft_eq, Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ ℓ ∈ activeDyadicIndices L,
      ((2 * L : ℕ) : ℂ) * ∑ x : ZMod (2 * L),
        ⟪sharpDyadicProj L ℓ f x, sharpDyadicProj L ℓ g x⟫_ℂ =
      ∑ k : ZMod (2 * L),
        if symmRep L k ∈ dyadicBlock L ℓ then ⟪𝓕 f k, 𝓕 g k⟫_ℂ else 0 := fun ℓ _ ↦ by
    rw [← sum_inner_dft_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dft_sharpDyadicProj_apply hL, dft_sharpDyadicProj_apply hL]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases existsUnique_activeDyadic_of_zmod hL k with ⟨ℓ₀, ⟨hℓ₀, hm₀⟩, huniq⟩
  rw [Finset.sum_eq_single ℓ₀]
  · simp [hm₀]
  · intro ℓ hℓ hne
    have hnot : symmRep L k ∉ dyadicBlock L ℓ := fun hm ↦ hne (huniq ℓ ⟨hℓ, hm⟩)
    simp [hnot]
  · intro hnot; exact (hnot hℓ₀).elim

/-- First smooth de la Vallée Poussin scale covering `dyadicBlock L ℓ`. -/
def smoothIdx₁ (L : ℕ) (ℓ : ℤ) : Fin (dlvpScaleCount (2 * L) + 1) :=
  ⟨min (ℓ.natAbs - 1) (dlvpScaleCount (2 * L)), Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

/-- Second smooth de la Vallée Poussin scale covering `dyadicBlock L ℓ`. -/
def smoothIdx₂ (L : ℕ) (ℓ : ℤ) : Fin (dlvpScaleCount (2 * L) + 1) :=
  ⟨min (if ℓ.natAbs ≤ 1 then 0 else ℓ.natAbs) (dlvpScaleCount (2 * L)),
    Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

theorem smoothIdx₁_def (L : ℕ) (ℓ : ℤ) :
    (smoothIdx₁ L ℓ).val = min (ℓ.natAbs - 1) (dlvpScaleCount (2 * L)) := by rfl

theorem smoothIdx₂_def (L : ℕ) (ℓ : ℤ) :
    (smoothIdx₂ L ℓ).val =
      min (if ℓ.natAbs ≤ 1 then 0 else ℓ.natAbs) (dlvpScaleCount (2 * L)) := by rfl

private lemma dlvpScaleCount_two_mul (L : ℕ) : dlvpScaleCount (2 * L) = Nat.log 2 L := by
  rw [dlvpScaleCount_def, Nat.mul_div_cancel_left L (by norm_num)]

private lemma dlvpPartialHatReal_eq_one_of_le {N j : ℕ} {k : ZMod N}
    (h : circDist N k 0 ≤ (2 : ℝ) ^ j) : dlvpPartialHatReal N j k = 1 := by
  rw [dlvpPartialHatReal_def]
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
  rw [h2j1]
  have ha : 0 ≤ 1 - circDist N k 0 / (2 * (2 : ℝ) ^ j) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hb : 0 ≤ 1 - circDist N k 0 / (2 : ℝ) ^ j := by
    rw [sub_nonneg, div_le_one h2j]; exact h
  rw [max_eq_right ha, max_eq_right hb]
  field_simp [h2j.ne']; ring

private lemma dlvpPartialHatReal_eq_zero_of_ge {N j : ℕ} {k : ZMod N}
    (h : (2 : ℝ) ^ (j + 1) ≤ circDist N k 0) : dlvpPartialHatReal N j k = 0 := by
  rw [dlvpPartialHatReal_def]
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
  rw [h2j1] at h ⊢
  have ha : 1 - circDist N k 0 / (2 * (2 : ℝ) ^ j) ≤ 0 := by
    rw [sub_nonpos, one_le_div (by positivity)]; exact h
  have hb : 1 - circDist N k 0 / (2 : ℝ) ^ j ≤ 0 := by
    rw [sub_nonpos, one_le_div h2j]; linarith
  rw [max_eq_left ha, max_eq_left hb]; ring

private lemma dft_dlvpKernel_eq_zero_outside_cover {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    {ℓ : ℤ} {k : ZMod (2 * L)} (hk : symmRep L k ∈ dyadicBlock L ℓ)
    {j : Fin (dlvpScaleCount (2 * L) + 1)}
    (hj1 : j ≠ smoothIdx₁ L ℓ) (hj2 : j ≠ smoothIdx₂ L ℓ) :
    𝓕 (dlvpKernel (2 * L) j) k = 0 := by
  rw [dft_dlvpKernel_eq_ofReal]
  suffices h0 : dlvpKernelHatReal (2 * L) j k = 0 by rw [h0, Complex.ofReal_zero]
  have hd : circDist (2 * L) k 0 = ((symmRep L k).natAbs : ℝ) := by
    rw [circDist_sub_zero, circDistNat_eq_natAbs_symmRep hL]
  have hj1' : j.val ≠ min (ℓ.natAbs - 1) (dlvpScaleCount (2 * L)) := fun heq ↦
    hj1 (Fin.ext heq)
  have hj2' : j.val ≠ min (if ℓ.natAbs ≤ 1 then 0 else ℓ.natAbs) (dlvpScaleCount (2 * L)) :=
    fun heq ↦ hj2 (Fin.ext heq)
  have hbounds := natAbs_bounds_of_mem_dyadicBlock hk
  set d := (symmRep L k).natAbs
  have hcase_low : ∀ (m : ℕ), d ≤ 2 ^ m → dlvpPartialHatReal (2 * L) m k = 1 := fun m hm ↦
    dlvpPartialHatReal_eq_one_of_le (by rw [hd]; exact_mod_cast hm)
  have hcase_hi : ∀ (m : ℕ), 2 ^ (m + 1) ≤ d → dlvpPartialHatReal (2 * L) m k = 0 := fun m hm ↦
    dlvpPartialHatReal_eq_zero_of_ge (by rw [hd]; exact_mod_cast hm)
  rw [dlvpKernelHatReal_def]
  have hjlt : j.val ≤ dlvpScaleCount (2 * L) := Nat.lt_succ_iff.mp j.isLt
  rcases hbounds with ⟨rfl, h0⟩ | ⟨hn1, hlo, hhi⟩
  · have hd0 : d = 0 := by simp [d, h0]
    have hne0 : j.val ≠ 0 := by
      have : min ((0 : ℤ).natAbs - 1) (dlvpScaleCount (2 * L)) = 0 := by simp
      omega
    by_cases h1 : j.val = dlvpScaleCount (2 * L)
    · have hJpos : dlvpScaleCount (2 * L) ≠ 0 := by omega
      simp only [h1, ↓reduceIte, hJpos]
      rw [hcase_low (dlvpScaleCount (2 * L) - 1) (by rw [hd0]; exact Nat.zero_le _), sub_self]
    · simp only [h1, ↓reduceIte, hne0]
      rw [hcase_low j.val (by rw [hd0]; exact Nat.zero_le _),
        hcase_low (j.val - 1) (by rw [hd0]; exact Nat.zero_le _), sub_self]
  · by_cases hnle1 : ℓ.natAbs ≤ 1
    · have hd1 : d ≤ 1 := by
        have h1 : ℓ.natAbs = 1 := by omega
        rw [h1] at hhi; exact Nat.lt_succ_iff.mp hhi
      have hne0 : j.val ≠ 0 := by
        have : min (ℓ.natAbs - 1) (dlvpScaleCount (2 * L)) = 0 := by omega
        omega
      by_cases h1 : j.val = dlvpScaleCount (2 * L)
      · have hJpos : dlvpScaleCount (2 * L) ≠ 0 := by omega
        simp only [h1, ↓reduceIte, hJpos]
        rw [hcase_low (dlvpScaleCount (2 * L) - 1) (hd1.trans (Nat.one_le_pow _ 2 (by norm_num))),
          sub_self]
      · simp only [h1, ↓reduceIte, hne0]
        rw [hcase_low j.val (hd1.trans (Nat.one_le_pow _ 2 (by norm_num))),
          hcase_low (j.val - 1) (hd1.trans (Nat.one_le_pow _ 2 (by norm_num))), sub_self]
    · have hnotle : ¬ ℓ.natAbs ≤ 1 := hnle1
      simp only [hnotle, ↓reduceIte] at hj2'
      split_ifs with h1 h2 h3
      · omega
      · have hleJ : ℓ.natAbs ≤ dlvpScaleCount (2 * L) - 1 := by omega
        have hdle : d ≤ 2 ^ (dlvpScaleCount (2 * L) - 1) :=
          hhi.le.trans (Nat.pow_le_pow_right (by norm_num) hleJ)
        rw [hcase_low (dlvpScaleCount (2 * L) - 1) hdle, sub_self]
      · exact hcase_hi 0
          ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ ℓ.natAbs - 1)).trans hlo)
      · by_cases hlt : j.val < ℓ.natAbs - 1
        · have hge1 : 2 ^ (j.val + 1) ≤ d :=
            (Nat.pow_le_pow_right (by norm_num) (by omega : j.val + 1 ≤ ℓ.natAbs - 1)).trans hlo
          have hge2 : 2 ^ (j.val - 1 + 1) ≤ d :=
            (Nat.pow_le_pow_right (by norm_num) (by omega : j.val - 1 + 1 ≤ ℓ.natAbs - 1)).trans hlo
          rw [hcase_hi j.val hge1, hcase_hi (j.val - 1) hge2, sub_self]
        · have hle1 : d ≤ 2 ^ j.val :=
            hhi.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hle2 : d ≤ 2 ^ (j.val - 1) :=
            hhi.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          rw [hcase_low j.val hle1, hcase_low (j.val - 1) hle2, sub_self]

private lemma sharpDyadicProj_eq_add_smooth {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (ℓ : ℤ) (f : ZMod (2 * L) → E) :
    sharpDyadicProj L ℓ f =
      sharpDyadicProj L ℓ (cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₁ L ℓ)) f) +
        if smoothIdx₂ L ℓ = smoothIdx₁ L ℓ then 0
        else sharpDyadicProj L ℓ (cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₂ L ℓ)) f) := by
  apply dft.injective; ext k
  rw [map_add, Pi.add_apply, dft_sharpDyadicProj_apply hL]
  by_cases hk : symmRep L k ∈ dyadicBlock L ℓ
  · simp only [hk, ↓reduceIte]
    have hsum1 : ∑ j : Fin (dlvpScaleCount (2 * L) + 1), 𝓕 (dlvpKernel (2 * L) j) k = 1 :=
      sum_dft_dlvpKernel_eq_one k
    by_cases heq : smoothIdx₂ L ℓ = smoothIdx₁ L ℓ
    · simp only [heq, ↓reduceIte, map_zero, Pi.zero_apply, add_zero,
        dft_sharpDyadicProj_apply hL, hk, dft_cyclicConvVec]
      have honly : 𝓕 (dlvpKernel (2 * L) (smoothIdx₁ L ℓ)) k = 1 := by
        rw [← hsum1]
        symm
        refine Finset.sum_eq_single (smoothIdx₁ L ℓ) (fun j _ hj ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ _)).elim)
        exact dft_dlvpKernel_eq_zero_outside_cover hL hk hj (heq.symm ▸ hj)
      rw [honly, one_smul]
    · simp only [heq, ↓reduceIte, dft_sharpDyadicProj_apply hL, hk, dft_cyclicConvVec, ← add_smul]
      have hpair : 𝓕 (dlvpKernel (2 * L) (smoothIdx₁ L ℓ)) k +
          𝓕 (dlvpKernel (2 * L) (smoothIdx₂ L ℓ)) k = 1 := by
        have hsp : ∑ j ∈ ({smoothIdx₁ L ℓ, smoothIdx₂ L ℓ} :
              Finset (Fin (dlvpScaleCount (2 * L) + 1))), 𝓕 (dlvpKernel (2 * L) j) k =
            𝓕 (dlvpKernel (2 * L) (smoothIdx₁ L ℓ)) k +
              𝓕 (dlvpKernel (2 * L) (smoothIdx₂ L ℓ)) k :=
          Finset.sum_pair (Ne.symm heq)
        rw [← hsum1, ← hsp]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact dft_dlvpKernel_eq_zero_outside_cover hL hk hj.1 hj.2
      rw [hpair, one_smul]
  · simp only [hk, ↓reduceIte]
    split_ifs <;> simp [dft_sharpDyadicProj_apply hL, hk]

private lemma card_fiber_smoothIdx₁_le {L : ℕ} (j : Fin (dlvpScaleCount (2 * L) + 1)) :
    ((activeDyadicIndices L).filter fun ℓ ↦ smoothIdx₁ L ℓ = j).card ≤ 3 := by
  by_cases hL : L = 0
  · subst hL
    have : activeDyadicIndices 0 = ∅ := by
      ext ℓ; rw [mem_activeDyadicIndices_iff]
      simp only [Finset.notMem_empty, iff_false, Finset.not_nonempty_iff_eq_empty]
      ext ν; simp [dyadicBlock_def, symmInterval_def]
    rw [this]; simp
  · have hJeq : dlvpScaleCount (2 * L) = Nat.log 2 L := dlvpScaleCount_two_mul L
    by_cases hj0 : j.val = 0
    · by_cases hJ0 : dlvpScaleCount (2 * L) = 0
      · have hsub : (activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₁ L ℓ = j) ⊆
            ({-1, 0, 1} : Finset ℤ) := fun ℓ hℓ ↦ by
          have ha := natAbs_le_of_mem_activeDyadicIndices (Finset.mem_filter.mp hℓ).1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : (activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₁ L ℓ = j) ⊆
            ({-1, 0, 1} : Finset ℤ) := fun ℓ hℓ ↦ by
          have hm := congrArg Fin.val (Finset.mem_filter.mp hℓ).2
          rw [smoothIdx₁_def] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₁ L ℓ = j) ⊆
          ({-((j.val + 1 : ℕ) : ℤ), ((j.val + 1 : ℕ) : ℤ)} : Finset ℤ) := fun ℓ hℓ ↦ by
        have ha := natAbs_le_of_mem_activeDyadicIndices (Finset.mem_filter.mp hℓ).1
        have hm := congrArg Fin.val (Finset.mem_filter.mp hℓ).2
        rw [smoothIdx₁_def] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two |>.trans (by norm_num)

private lemma card_fiber_smoothIdx₂_le {L : ℕ} (j : Fin (dlvpScaleCount (2 * L) + 1)) :
    ((activeDyadicIndices L).filter
      fun ℓ ↦ smoothIdx₂ L ℓ ≠ smoothIdx₁ L ℓ ∧ smoothIdx₂ L ℓ = j).card ≤ 2 := by
  have hsub : ((activeDyadicIndices L).filter
      fun ℓ ↦ smoothIdx₂ L ℓ ≠ smoothIdx₁ L ℓ ∧ smoothIdx₂ L ℓ = j) ⊆
      ({-(j.val : ℤ), (j.val : ℤ)} : Finset ℤ) := fun ℓ hℓ ↦ by
    have ⟨hne, heq⟩ := (Finset.mem_filter.mp hℓ).2
    have hm1 : (smoothIdx₁ L ℓ).val ≠ (smoothIdx₂ L ℓ).val := fun h ↦ hne (Fin.ext h.symm)
    have hm2 : (smoothIdx₂ L ℓ).val = j.val := congrArg Fin.val heq
    rw [smoothIdx₁_def, smoothIdx₂_def] at hm1
    rw [smoothIdx₂_def] at hm2
    have hge2 : ¬ ℓ.natAbs ≤ 1 := by
      intro hle; simp only [hle, ↓reduceIte] at hm1; omega
    simp only [hge2, ↓reduceIte] at hm1 hm2
    have hlt : ℓ.natAbs ≤ dlvpScaleCount (2 * L) := by
      have ha := natAbs_le_of_mem_activeDyadicIndices (Finset.mem_filter.mp hℓ).1
      have hJeq := dlvpScaleCount_two_mul L
      by_contra hgt; push Not at hgt
      have h1 : min (ℓ.natAbs - 1) (dlvpScaleCount (2 * L)) = dlvpScaleCount (2 * L) := by omega
      have h2 : min ℓ.natAbs (dlvpScaleCount (2 * L)) = dlvpScaleCount (2 * L) := by omega
      omega
    have hnat : ℓ.natAbs = j.val := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Explicit uniform 1D sharp dyadic Littlewood–Paley upper-bound constant (`1 < p < ∞`),
independent of $L \ge 1$ and Hilbert space $E$:
`4 * intervalProjConst p * lpUpperConst p`. -/
noncomputable def sharpLPUpperConst (p : ℝ) : ℝ :=
  4 * intervalProjConst p * lpUpperConst p

/-- Definitional formula for `ZMod.sharpLPUpperConst`. -/
theorem sharpLPUpperConst_def (p : ℝ) :
    sharpLPUpperConst p = 4 * intervalProjConst p * lpUpperConst p := by rfl

@[simp]
theorem sharpLPUpperConst_two : sharpLPUpperConst 2 = 40 := by
  rw [sharpLPUpperConst_def, intervalProjConst_two, lpUpperConst_two]; norm_num

theorem sharpLPUpperConst_pos {p : ℝ} (hp : 1 < p) : 0 < sharpLPUpperConst p := by
  rw [sharpLPUpperConst_def]
  exact mul_pos (mul_pos (by norm_num) (intervalProjConst_pos hp)) (lpUpperConst_pos hp)

/-- Explicit uniform 1D sharp dyadic Littlewood–Paley lower-bound constant (`1 < p < ∞`),
obtained by Hilbert-space duality: `sharpLPUpperConst (p / (p - 1))`. -/
noncomputable def sharpLPLowerConst (p : ℝ) : ℝ :=
  sharpLPUpperConst (p / (p - 1))

/-- Definitional formula for `ZMod.sharpLPLowerConst`. -/
theorem sharpLPLowerConst_def (p : ℝ) :
    sharpLPLowerConst p = sharpLPUpperConst (p / (p - 1)) := by rfl

@[simp]
theorem sharpLPLowerConst_two : sharpLPLowerConst 2 = 40 := by
  rw [sharpLPLowerConst_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num, sharpLPUpperConst_two]

theorem sharpLPLowerConst_pos {p : ℝ} (hp : 1 < p) : 0 < sharpLPLowerConst p := by
  rw [sharpLPLowerConst_def]
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  exact sharpLPUpperConst_pos hq

private lemma intervalProj_zero_fn {N a b : ℕ} [NeZero N] {E : Type*}
    [AddCommGroup E] [Module ℂ E] : intervalProj N a b (0 : ZMod N → E) = 0 := by
  apply dft.injective; ext k; simp [dft_intervalProj_apply]

/-- **1D sharp dyadic Littlewood–Paley upper bound** on `ZMod (2 * L)`: for every $L \ge 1$,
complex Hilbert space $E$, $1 < p < \infty$, and $f : \mathbb{Z}/(2L)\mathbb{Z} \to E$,
$$
  \Bigl(\sum_{x} \Bigl(\sum_{\ell \in A_L} \|P_\ell f(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}
  \le \mathrm{sharpLPUpperConst}(p) \Bigl(\sum_x \|f(x)\|^p\Bigr)^{1/p}.
$$ -/
theorem sharpLittlewoodPaley_upper_bound_1D {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : ZMod (2 * L) → E) :
    (∑ x : ZMod (2 * L), (∑ ℓ ∈ activeDyadicIndices L,
        ‖sharpDyadicProj L ℓ f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      sharpLPUpperConst p * (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  let ι := {ℓ : ℤ // ℓ ∈ activeDyadicIndices L}
  let g₁ : ι → ZMod (2 * L) → E := fun ℓ ↦
    cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₁ L ℓ.val)) f
  let g₂ : ι → ZMod (2 * L) → E := fun ℓ ↦
    if smoothIdx₂ L ℓ.val = smoothIdx₁ L ℓ.val then 0
    else cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₂ L ℓ.val)) f
  let a : ι → ℕ := fun ℓ ↦ dyadicBlockLo L ℓ.val
  let b : ι → ℕ := fun ℓ ↦ dyadicBlockHi L ℓ.val
  have hab : ∀ ℓ : ι, a ℓ ≤ b ℓ ∧ b ℓ < 2 * L := fun ℓ ↦
    dyadicBlockLo_le_hi_and_lt hL ℓ.property
  let P₁ : ZMod (2 * L) → PiLp 2 (fun _ : ι ↦ E) := fun x ↦
    WithLp.toLp 2 fun ℓ ↦ intervalProj (2 * L) (a ℓ) (b ℓ) (g₁ ℓ) x
  let P₂ : ZMod (2 * L) → PiLp 2 (fun _ : ι ↦ E) := fun x ↦
    WithLp.toLp 2 fun ℓ ↦ intervalProj (2 * L) (a ℓ) (b ℓ) (g₂ ℓ) x
  let P : ZMod (2 * L) → PiLp 2 (fun _ : ι ↦ E) := fun x ↦
    WithLp.toLp 2 fun ℓ ↦ sharpDyadicProj L ℓ.val f x
  have hP_eq : ∀ x : ZMod (2 * L), P x = P₁ x + P₂ x := fun x ↦ by
    ext ℓ
    change sharpDyadicProj L ℓ.val f x =
      intervalProj (2 * L) (a ℓ) (b ℓ) (g₁ ℓ) x + intervalProj (2 * L) (a ℓ) (b ℓ) (g₂ ℓ) x
    have hsplit := congrFun (sharpDyadicProj_eq_add_smooth hL ℓ.val f) x
    rw [hsplit, Pi.add_apply]
    congr 1
    · simp only [sharpDyadicProj_def, ℓ.property, ↓reduceIte]; rfl
    · split_ifs with heq
      · simp only [g₂, heq, ↓reduceIte, intervalProj_zero_fn, Pi.zero_apply]
      · simp only [g₂, heq, ↓reduceIte, sharpDyadicProj_def, ℓ.property]; rfl
  have hnorm_p : ∀ (h : ZMod (2 * L) → PiLp 2 (fun _ : ι ↦ E)) (x : ZMod (2 * L)),
      ‖h x‖ ^ p = (∑ ℓ : ι, ‖(h x).ofLp ℓ‖ ^ 2) ^ (p / 2) := fun h x ↦ by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
  have hLHS : (∑ x : ZMod (2 * L), (∑ ℓ ∈ activeDyadicIndices L,
        ‖sharpDyadicProj L ℓ f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) =
      (∑ x : ZMod (2 * L), ‖P x‖ ^ p) ^ (1 / p) := by
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hnorm_p P x]; congr 1
    exact (Finset.sum_coe_sort (activeDyadicIndices L)
      (fun ℓ ↦ ‖sharpDyadicProj L ℓ f x‖ ^ 2)).symm
  have htri : (∑ x : ZMod (2 * L), ‖P x‖ ^ p) ^ (1 / p) ≤
      (∑ x : ZMod (2 * L), ‖P₁ x‖ ^ p) ^ (1 / p) +
        (∑ x : ZMod (2 * L), ‖P₂ x‖ ^ p) ^ (1 / p) := by
    simpa only [hP_eq] using lpSumNorm_add_le hp1 P₁ P₂
  have hb1 : (∑ x : ZMod (2 * L), ‖P₁ x‖ ^ p) ^ (1 / p) ≤
      intervalProjConst p * (∑ x : ZMod (2 * L),
        (∑ ℓ : ι, ‖g₁ ℓ x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
    have := intervalProj_vector_lp_bound hp a b hab g₁
    simpa only [hnorm_p P₁] using this
  have hb2 : (∑ x : ZMod (2 * L), ‖P₂ x‖ ^ p) ^ (1 / p) ≤
      intervalProjConst p * (∑ x : ZMod (2 * L),
        (∑ ℓ : ι, ‖g₂ ℓ x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
    have := intervalProj_vector_lp_bound hp a b hab g₂
    simpa only [hnorm_p P₂] using this
  set S : ZMod (2 * L) → ℝ := fun x ↦
    ∑ j : Fin (dlvpScaleCount (2 * L) + 1), ‖cyclicConvVec (dlvpKernel (2 * L) j) f x‖ ^ 2
  have hS_nn : ∀ x, 0 ≤ S x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg1_pt : ∀ x : ZMod (2 * L), ∑ ℓ : ι, ‖g₁ ℓ x‖ ^ 2 ≤ 4 * S x := fun x ↦ by
    rw [Finset.sum_coe_sort (activeDyadicIndices L)
      (fun ℓ ↦ ‖cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₁ L ℓ)) f x‖ ^ 2)]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := smoothIdx₁ L) (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ j : Fin (dlvpScaleCount (2 * L) + 1),
          ∑ ℓ ∈ (activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₁ L ℓ = j),
            ‖cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₁ L ℓ)) f x‖ ^ 2
      _ = ∑ j : Fin (dlvpScaleCount (2 * L) + 1),
            (((activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₁ L ℓ = j)).card : ℝ) *
              ‖cyclicConvVec (dlvpKernel (2 * L) j) f x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin (dlvpScaleCount (2 * L) + 1),
            4 * ‖cyclicConvVec (dlvpKernel (2 * L) j) f x‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (card_fiber_smoothIdx₁_le j).trans (by norm_num : 3 ≤ 4)
      _ = 4 * S x := (Finset.mul_sum ..).symm
  have hg2_pt : ∀ x : ZMod (2 * L), ∑ ℓ : ι, ‖g₂ ℓ x‖ ^ 2 ≤ 4 * S x := fun x ↦ by
    have hcoe : ∑ ℓ : ι, ‖g₂ ℓ x‖ ^ 2 =
        ∑ ℓ ∈ (activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₂ L ℓ ≠ smoothIdx₁ L ℓ),
          ‖cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₂ L ℓ)) f x‖ ^ 2 := by
      rw [Finset.sum_coe_sort (activeDyadicIndices L)
        (fun ℓ ↦ ‖(if smoothIdx₂ L ℓ = smoothIdx₁ L ℓ then (0 : ZMod (2 * L) → E)
          else cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₂ L ℓ)) f) x‖ ^ 2)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases heq : smoothIdx₂ L ℓ = smoothIdx₁ L ℓ <;> simp [heq]
    rw [hcoe, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := smoothIdx₂ L) (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ j : Fin (dlvpScaleCount (2 * L) + 1),
          ∑ ℓ ∈ ((activeDyadicIndices L).filter (fun ℓ ↦ smoothIdx₂ L ℓ ≠ smoothIdx₁ L ℓ)).filter
              (fun ℓ ↦ smoothIdx₂ L ℓ = j),
            ‖cyclicConvVec (dlvpKernel (2 * L) (smoothIdx₂ L ℓ)) f x‖ ^ 2
      _ = ∑ j : Fin (dlvpScaleCount (2 * L) + 1),
            ((((activeDyadicIndices L).filter
              (fun ℓ ↦ smoothIdx₂ L ℓ ≠ smoothIdx₁ L ℓ ∧ smoothIdx₂ L ℓ = j)).card : ℝ) *
              ‖cyclicConvVec (dlvpKernel (2 * L) j) f x‖ ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.filter_filter]
          rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2.2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin (dlvpScaleCount (2 * L) + 1),
            4 * ‖cyclicConvVec (dlvpKernel (2 * L) j) f x‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (card_fiber_smoothIdx₂_le j).trans (by norm_num : 2 ≤ 4)
      _ = 4 * S x := (Finset.mul_sum ..).symm
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hscale : ∀ (g : ι → ZMod (2 * L) → E),
      (∀ x, ∑ ℓ : ι, ‖g ℓ x‖ ^ 2 ≤ 4 * S x) →
      (∑ x : ZMod (2 * L), (∑ ℓ : ι, ‖g ℓ x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
        2 * (∑ x : ZMod (2 * L), (S x) ^ (p / 2)) ^ (1 / p) := fun g hg ↦ by
    calc (∑ x : ZMod (2 * L), (∑ ℓ : ι, ‖g ℓ x‖ ^ 2) ^ (p / 2)) ^ (1 / p)
      _ ≤ (∑ x : ZMod (2 * L), (4 * S x) ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
            (Finset.sum_le_sum fun x _ ↦
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg x) (by positivity))
            (by positivity)
      _ = ((4 : ℝ) ^ (p / 2) * ∑ x : ZMod (2 * L), (S x) ^ (p / 2)) ^ (1 / p) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ Real.mul_rpow (by norm_num) (hS_nn x)
      _ = 2 * (∑ x : ZMod (2 * L), (S x) ^ (p / 2)) ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity)
              (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hS_nn x) _),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
            show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
            ← Real.sqrt_eq_rpow, hsqrt4]
  have hlp := littlewoodPaley_upper_bound (N := 2 * L) hp f
  rw [hLHS]
  calc (∑ x : ZMod (2 * L), ‖P x‖ ^ p) ^ (1 / p)
    _ ≤ (∑ x : ZMod (2 * L), ‖P₁ x‖ ^ p) ^ (1 / p) +
          (∑ x : ZMod (2 * L), ‖P₂ x‖ ^ p) ^ (1 / p) := htri
    _ ≤ intervalProjConst p * (2 * (∑ x : ZMod (2 * L), (S x) ^ (p / 2)) ^ (1 / p)) +
          intervalProjConst p * (2 * (∑ x : ZMod (2 * L), (S x) ^ (p / 2)) ^ (1 / p)) :=
        add_le_add
          (hb1.trans (mul_le_mul_of_nonneg_left (hscale g₁ hg1_pt) (intervalProjConst_pos hp).le))
          (hb2.trans (mul_le_mul_of_nonneg_left (hscale g₂ hg2_pt) (intervalProjConst_pos hp).le))
    _ = 4 * intervalProjConst p * (∑ x : ZMod (2 * L), (S x) ^ (p / 2)) ^ (1 / p) := by ring
    _ ≤ 4 * intervalProjConst p * (lpUpperConst p * (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hlp (by linarith [intervalProjConst_pos hp])
    _ = sharpLPUpperConst p * (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p) := by
        rw [sharpLPUpperConst_def]; ring

private lemma cs_sum_mul_le_sqrt_slp {α : Type*} (s : Finset α) (a b : α → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)

/-- **1D sharp dyadic Littlewood–Paley lower bound** on `ZMod (2 * L)` by Hilbert-space duality:
for every $L \ge 1$, complex Hilbert space $E$, $1 < p < \infty$, and
$f : \mathbb{Z}/(2L)\mathbb{Z} \to E$,
$$
  \Bigl(\sum_x \|f(x)\|^p\Bigr)^{1/p}
  \le \mathrm{sharpLPLowerConst}(p)
    \Bigl(\sum_x \Bigl(\sum_{\ell \in A_L} \|P_\ell f(x)\|^2\Bigr)^{p/2}\Bigr)^{1/p}.
$$ -/
theorem sharpLittlewoodPaley_lower_bound_1D {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : ZMod (2 * L) → E) :
    (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p) ≤
      sharpLPLowerConst p *
        (∑ x : ZMod (2 * L), (∑ ℓ ∈ activeDyadicIndices L,
          ‖sharpDyadicProj L ℓ f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q : ℝ := p / (p - 1)
  have hq : 1 < q := by rw [one_lt_div (by linarith)]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; field_simp [sub_ne_zero.mpr hp.ne']; ring⟩
  by_cases hf0 : ∑ x : ZMod (2 * L), ‖f x‖ ^ p = 0
  · rw [hf0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact mul_nonneg (sharpLPLowerConst_pos hp).le
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)
  have hf_pos : 0 < ∑ x : ZMod (2 * L), ‖f x‖ ^ p :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Ne.symm hf0)
  let g : ZMod (2 * L) → E := fun x ↦ (‖f x‖ ^ (p - 2) : ℝ) • f x
  have hinner_fg : (∑ x : ZMod (2 * L), ⟪f x, g x⟫_ℂ).re = ∑ x : ZMod (2 * L), ‖f x‖ ^ p := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [g, hfx, Real.zero_rpow hp0.ne']
    · have hnx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      have h1 : ⟪f x, g x⟫_ℂ = ((‖f x‖ ^ (p - 2) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [g]; rw [inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K]
        simp [Complex.ofReal_mul]
      rw [h1, Complex.ofReal_re, ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_add hnx]; norm_num
  have hnorm_g : ∑ x : ZMod (2 * L), ‖g x‖ ^ q = ∑ x : ZMod (2 * L), ‖f x‖ ^ p := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [g, hfx, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have hnx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      have hng : ‖g x‖ = ‖f x‖ ^ (p - 1) := by
        dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
          ← Real.rpow_add_one hnx.ne']; congr 1; ring
      rw [hng, ← Real.rpow_mul hnx.le]; congr 1; dsimp [q]
      field_simp [sub_ne_zero.mpr hp.ne']
  set Sf : ZMod (2 * L) → ℝ := fun x ↦
    Real.sqrt (∑ ℓ ∈ activeDyadicIndices L, ‖sharpDyadicProj L ℓ f x‖ ^ 2)
  set Sg : ZMod (2 * L) → ℝ := fun x ↦
    Real.sqrt (∑ ℓ ∈ activeDyadicIndices L, ‖sharpDyadicProj L ℓ g x‖ ^ 2)
  have hmain : ∑ x : ZMod (2 * L), ‖f x‖ ^ p ≤
      (∑ x : ZMod (2 * L), (Sf x) ^ p) ^ (1 / p) * (∑ x : ZMod (2 * L), (Sg x) ^ q) ^ (1 / q) := by
    rw [← hinner_fg, inner_sum_sharpDyadicProj hL f g, Complex.re_sum]
    have hcs : ∀ x : ZMod (2 * L),
        (∑ ℓ ∈ activeDyadicIndices L,
          ⟪sharpDyadicProj L ℓ f x, sharpDyadicProj L ℓ g x⟫_ℂ).re ≤ Sf x * Sg x := fun x ↦ by
      rw [Complex.re_sum]
      calc ∑ ℓ ∈ activeDyadicIndices L,
            (⟪sharpDyadicProj L ℓ f x, sharpDyadicProj L ℓ g x⟫_ℂ).re
        _ ≤ ∑ ℓ ∈ activeDyadicIndices L,
              ‖sharpDyadicProj L ℓ f x‖ * ‖sharpDyadicProj L ℓ g x‖ :=
            Finset.sum_le_sum fun ℓ _ ↦ (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ Sf x * Sg x := cs_sum_mul_le_sqrt_slp (activeDyadicIndices L)
            (fun ℓ ↦ ‖sharpDyadicProj L ℓ f x‖) (fun ℓ ↦ ‖sharpDyadicProj L ℓ g x‖)
    exact (Finset.sum_le_sum fun x _ ↦ hcs x).trans
      (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun _ _ ↦ Real.sqrt_nonneg _))
  have hSf_eq : (∑ x : ZMod (2 * L), (Sf x) ^ p) ^ (1 / p) =
      (∑ x : ZMod (2 * L), (∑ ℓ ∈ activeDyadicIndices L,
        ‖sharpDyadicProj L ℓ f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [Sf]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_div_mul_eq_div]
  have hSg_eq : (∑ x : ZMod (2 * L), (Sg x) ^ q) ^ (1 / q) =
      (∑ x : ZMod (2 * L), (∑ ℓ ∈ activeDyadicIndices L,
        ‖sharpDyadicProj L ℓ g x‖ ^ 2) ^ (q / 2)) ^ (1 / q) := by
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [Sg]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_div_mul_eq_div]
  have hSg_le : (∑ x : ZMod (2 * L), (Sg x) ^ q) ^ (1 / q) ≤
      sharpLPUpperConst q * (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / q) := by
    rw [hSg_eq, ← hnorm_g]
    exact sharpLittlewoodPaley_upper_bound_1D hL hq g
  have hcomb : ∑ x : ZMod (2 * L), ‖f x‖ ^ p ≤
      (sharpLPUpperConst q * (∑ x : ZMod (2 * L), (Sf x) ^ p) ^ (1 / p)) *
        (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / q) := by
    calc ∑ x : ZMod (2 * L), ‖f x‖ ^ p
      _ ≤ (∑ x : ZMod (2 * L), (Sf x) ^ p) ^ (1 / p) *
            (∑ x : ZMod (2 * L), (Sg x) ^ q) ^ (1 / q) := hmain
      _ ≤ (∑ x : ZMod (2 * L), (Sf x) ^ p) ^ (1 / p) *
            (sharpLPUpperConst q * (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hSg_le (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) p) _)
      _ = _ := by ring
  have hfactor : ∑ x : ZMod (2 * L), ‖f x‖ ^ p =
      (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / p) * (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / q) := by
    rw [one_div, one_div, ← Real.rpow_add hf_pos, hpq.inv_add_inv_eq_one, Real.rpow_one]
  conv_lhs at hcomb => rw [hfactor]
  have hqpow_pos : 0 < (∑ x : ZMod (2 * L), ‖f x‖ ^ p) ^ (1 / q) := Real.rpow_pos_of_pos hf_pos _
  have hfin := le_of_mul_le_mul_right hcomb hqpow_pos
  rw [sharpLPLowerConst_def, ← hSf_eq]
  exact hfin

end SharpLP1D

end ZMod
