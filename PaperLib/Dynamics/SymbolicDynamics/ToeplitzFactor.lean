module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.RegularToeplitz
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

import Mathlib.Topology.Algebra.Group.Compact

/-!
# Regular Toeplitz Dynamics: Unique Ergodicity, Zero Entropy, and Odometer Factor Theory

This module develops the dynamical and factor theory of regular and universal regular Toeplitz
sequences and subshifts on top of `PaperLib.Dynamics.SymbolicDynamics.RegularToeplitz`:

1. **Unique ergodicity and zero topological entropy**: every regular Toeplitz subshift over a
   finite discrete alphabet is uniquely ergodic
   (`Dynamics.IsRegularToeplitzSubshift.isUniquelyErgodic`) via Oxtoby's uniform word-frequency
   criterion, and has zero Bowen–Dinaburg topological cover entropy
   (`Dynamics.IsRegularToeplitzSubshift.coverEntropy_eq_zero`).
2. **Almost one-to-one universal odometer factor**: every universal regular Toeplitz subshift
   admits a continuous surjective factor map onto `Dynamics.universalOdometer` intertwining the
   unit left shift with `Dynamics.universalOdometerAddOne`, with a singleton fiber at the defining
   Toeplitz point
   (`Dynamics.IsUniversalRegularToeplitzSeq.exists_almostOneToOne_factor_universalOdometer`).
3. **Finite-to-one factor preservation**: if a minimal subshift factors almost one-to-one onto
   `Dynamics.universalOdometer` and admits a continuous surjective finite-to-one factor map onto a
   compact Hausdorff system `(Y, f)`, then the universal odometer factor descends to `Y` with a
   singleton fiber (`Dynamics.exists_factor_universalOdometer_of_finiteToOne_factor`), and every
   sliding-block image of a regular Toeplitz sequence is regular Toeplitz with the same period
   structure (`Dynamics.isRegularToeplitzSeq_of_slidingBlockCode`).

## Main declarations

- `Dynamics.IsRegularToeplitzSubshift.isUniquelyErgodic`
- `Dynamics.IsRegularToeplitzSubshift.coverEntropy_eq_zero`
- `Dynamics.IsUniversalRegularToeplitzSeq.exists_almostOneToOne_factor_universalOdometer`
- `Dynamics.exists_factor_universalOdometer_of_finiteToOne_factor`
- `Dynamics.isRegularToeplitzSeq_of_slidingBlockCode`
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Set SymbolicDynamics.FullShift UniformSpace
open PaperLib.Dynamics
open scoped Topology BigOperators

namespace Dynamics

section Helpers

private lemma card_range_filter_not_eq_sub {P : ℕ → Prop} [DecidablePred P] (p : ℕ) :
    (((Finset.range p).filter fun i ↦ ¬ P i).card : ℝ) =
      (p : ℝ) - (((Finset.range p).filter P).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range p) (p := P)
  rw [Finset.card_range] at h
  have hR : (((Finset.range p).filter P).card : ℝ) +
      (((Finset.range p).filter fun i ↦ ¬ P i).card : ℝ) = (p : ℝ) := by exact_mod_cast h
  linarith

private lemma periodicPart_sub_eq_of_mod_pos {A : Type*} {x : ℤ → A} {p : ℕ} (hp : 0 < p)
    (n : ℤ) :
    ((n % (p : ℤ)).toNat : ℤ) ∈ periodicPart x p ↔ n ∈ periodicPart x p := by
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hpz.ne'
  have hcast : ((n % (p : ℤ)).toNat : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hnn
  refine periodicPart_congr_mod ⟨n / (p : ℤ), ?_⟩
  have hdiv := Int.emod_add_mul_ediv n (p : ℤ)
  rw [hcast]; linarith

private lemma eq_of_mem_periodicPart_of_mod_eq {A : Type*} {x : ℤ → A} {p : ℕ}
    {m n : ℤ} (hm : m ∈ periodicPart x p) (hdvd : (p : ℤ) ∣ n - m) :
    x n = x m := by
  rcases hdvd with ⟨k, hk⟩
  have hn : n = m + k * (p : ℤ) := by linarith
  rw [hn]
  exact hm k

private lemma tendsto_one_sub_periodicDensity {A : Type*} {x : ℤ → A} {p : ℕ → ℕ}
    (hlim : Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦ 1 - periodicDensity x (p m)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rwa [show (1 : ℝ) - 1 = 0 by norm_num] at h

end Helpers

/-! ### 1. Unique Ergodicity of Regular Toeplitz Subshifts -/

section UniqueErgodicity

private lemma bad_window_card_le {A : Type*} (x : ℤ → A) {p : ℕ} (hp : 0 < p) (L : ℕ) :
    by classical
      exact
        let badRes : Finset ℕ := (Finset.range p).filter fun r ↦ (r : ℤ) ∉ periodicPart x p
        let badWin : Finset ℕ := (Finset.range p).filter fun r ↦
          ∃ j < L, (r : ℤ) + (j : ℤ) ∉ periodicPart x p
        badWin.card ≤ L * badRes.card := by
  classical
  intro badRes badWin
  have hsub : badWin ⊆ (Finset.range L).biUnion fun j ↦
      badRes.image fun s ↦ (s + p - j % p) % p := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨j, hjL, hjnot⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hjL, Finset.mem_image.mpr ?_⟩
    set s : ℕ := (r + j) % p
    have hs_lt : s < p := Nat.mod_lt _ hp
    have hs_bad : s ∈ badRes := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hs_lt, fun hs_per ↦ hjnot ?_⟩
      have hdvd : (p : ℤ) ∣ ((r : ℤ) + (j : ℤ)) - (s : ℤ) := by
        refine ⟨((r + j) / p : ℕ), ?_⟩
        have h1 := Nat.div_add_mod (r + j) p
        have h2 : (r : ℤ) + (j : ℤ) = (p : ℤ) * ((r + j) / p : ℕ) + (s : ℤ) := by
          dsimp [s]; exact_mod_cast h1.symm
        linarith
      exact (periodicPart_congr_mod hdvd).mp hs_per
    refine ⟨s, hs_bad, ?_⟩
    have hmod_eq : (s + p - j % p) % p = r := by
      have hjp : j % p < p := Nat.mod_lt j hp
      have hdiv_r : (r + j % p) % p = s := by
        dsimp [s]
        rw [Nat.add_mod, Nat.add_mod r j p, Nat.mod_mod]
      by_cases hle : j % p ≤ s
      · have h1 : s + p - j % p = (s - j % p) + p := by omega
        rw [h1, Nat.add_mod_right]
        have h2 : (s - j % p) % p = s - j % p := Nat.mod_eq_of_lt (by omega)
        rw [h2]
        have h3 : r + j % p < 2 * p := by omega
        by_cases hlt : r + j % p < p
        · rw [Nat.mod_eq_of_lt hlt] at hdiv_r; omega
        · have : (r + j % p) % p = r + j % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hdiv_r; omega
      · have h1 : s + p - j % p < p := by omega
        rw [Nat.mod_eq_of_lt h1]
        by_cases hlt : r + j % p < p
        · rw [Nat.mod_eq_of_lt hlt] at hdiv_r; omega
        · have : (r + j % p) % p = r + j % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hdiv_r; omega
    exact hmod_eq
  calc
    badWin.card ≤ ((Finset.range L).biUnion fun j ↦
        badRes.image fun s ↦ (s + p - j % p) % p).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range L, (badRes.image fun s ↦ (s + p - j % p) % p).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range L, badRes.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = L * badRes.card := by simp

private lemma biSlice_eq_of_all_periodicPart {A : Type*} {x : ℤ → A} {p : ℕ} {a b : ℤ} {L : ℕ}
    (hper : ∀ j < L, a + (j : ℤ) ∈ periodicPart x p) (hdvd : (p : ℤ) ∣ b - a) :
    InfiniteWord.biSlice x b L = InfiniteWord.biSlice x a L := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [InfiniteWord.length_biSlice] at hj
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  refine eq_of_mem_periodicPart_of_mod_eq (hper j hj) ?_
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

private lemma count_in_period_block {A : Type*} [DecidableEq A] (x : ℤ → A) (u : List A)
    {p : ℕ} (hp : 0 < p) (b : ℤ) :
    by classical
      exact
        let goodU : Finset ℕ := (Finset.range p).filter fun r ↦
          (∀ j < u.length, (r : ℤ) + (j : ℤ) ∈ periodicPart x p) ∧
            InfiniteWord.biSlice x (r : ℤ) u.length = u
        let badWin : Finset ℕ := (Finset.range p).filter fun r ↦
          ∃ j < u.length, (r : ℤ) + (j : ℤ) ∉ periodicPart x p
        let blockCnt : ℕ := ((Finset.range p).filter fun k : ℕ ↦
          InfiniteWord.biSlice x (b + (k : ℤ)) u.length = u).card
        goodU.card ≤ blockCnt ∧ blockCnt ≤ goodU.card + badWin.card := by
  classical
  intro goodU badWin blockCnt
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  let res : ℕ → ℕ := fun k ↦ ((b + (k : ℤ)) % (p : ℤ)).toNat
  have hres_lt : ∀ k : ℕ, res k < p := fun k ↦ by
    have h1 := Int.emod_lt_of_pos (b + (k : ℤ)) hpz
    have h2 := Int.emod_nonneg (b + (k : ℤ)) hpz.ne'
    dsimp [res]; omega
  have hres_inj : Set.InjOn res (Finset.range p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hEq
    have h1 : k₁ < p := Finset.mem_range.mp hk₁
    have h2 : k₂ < p := Finset.mem_range.mp hk₂
    have hm1 := Int.emod_nonneg (b + (k₁ : ℤ)) hpz.ne'
    have hm2 := Int.emod_nonneg (b + (k₂ : ℤ)) hpz.ne'
    have hmod : (b + (k₁ : ℤ)) % (p : ℤ) = (b + (k₂ : ℤ)) % (p : ℤ) := by
      have c1 : ((res k₁ : ℕ) : ℤ) = (b + (k₁ : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hm1
      have c2 : ((res k₂ : ℕ) : ℤ) = (b + (k₂ : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hm2
      rw [← c1, ← c2, hEq]
    have hdvd : (p : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
      have := Int.ModEq.dvd hmod.symm
      convert this using 1; ring
    rcases hdvd with ⟨c, hc⟩
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · have : c ≤ -1 := by omega
      nlinarith
    · omega
    · have : 1 ≤ c := by omega
      nlinarith
  have hres_surj : Finset.image res (Finset.range p) = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (hres_lt k)
    · rw [Finset.card_image_of_injOn hres_inj]
  have hres_dvd : ∀ k : ℕ, (p : ℤ) ∣ (b + (k : ℤ)) - (res k : ℤ) := fun k ↦ by
    refine ⟨(b + (k : ℤ)) / (p : ℤ), ?_⟩
    have hdiv := Int.emod_add_mul_ediv (b + (k : ℤ)) (p : ℤ)
    have hcast : (res k : ℤ) = (b + (k : ℤ)) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
    linarith
  let S : Finset ℕ := (Finset.range p).filter fun k : ℕ ↦
    InfiniteWord.biSlice x (b + (k : ℤ)) u.length = u
  have hlow : goodU ⊆ S.image res := by
    intro r hr
    have hr_range : r ∈ Finset.range p := (Finset.mem_filter.mp hr).1
    rw [← hres_surj] at hr_range
    rcases Finset.mem_image.mp hr_range with ⟨k, hk_range, hkr⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_range, ?_⟩, hkr⟩
    have hr_prop := (Finset.mem_filter.mp hr).2
    have hdvd : (p : ℤ) ∣ (b + (k : ℤ)) - (r : ℤ) := hkr ▸ hres_dvd k
    exact (biSlice_eq_of_all_periodicPart hr_prop.1 hdvd).trans hr_prop.2
  have hhi : S.image res ⊆ goodU ∪ badWin := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hkS, rfl⟩
    have hk_filt := Finset.mem_filter.mp hkS
    have hr_range : res k ∈ Finset.range p := Finset.mem_range.mpr (hres_lt k)
    by_cases hall : ∀ j < u.length, (res k : ℤ) + (j : ℤ) ∈ periodicPart x p
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr_range, hall, ?_⟩)
      exact (biSlice_eq_of_all_periodicPart hall (hres_dvd k)).symm.trans hk_filt.2
    · push Not at hall
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_range, hall⟩)
  have hcard_img : (S.image res).card = S.card :=
    Finset.card_image_of_injOn (hres_inj.mono (Finset.filter_subset _ _))
  refine ⟨?_, ?_⟩
  · exact (Finset.card_le_card hlow).trans_eq hcard_img
  · exact hcard_img.symm.trans_le ((Finset.card_le_card hhi).trans (Finset.card_union_le _ _))

/-- Every regular Toeplitz subshift over a finite discrete alphabet is uniquely ergodic. -/
theorem IsRegularToeplitzSubshift.isUniquelyErgodic {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {X : Subshift A ℤ}
    (hX : IsRegularToeplitzSubshift X) :
    MeasureTheory.IsUniquelyErgodic (X.restrictShift (1 : ℤ)) := by
  classical
  rcases hX with ⟨x, ⟨p, hp, _, hlim⟩, rfl⟩
  rw [isUniquelyErgodic_hull_singleton_iff_forall_eps]
  intro u
  let goodU : ℕ → Finset ℕ := fun m ↦ (Finset.range (p m)).filter fun r ↦
    (∀ j < u.length, (r : ℤ) + (j : ℤ) ∈ periodicPart x (p m)) ∧
      InfiniteWord.biSlice x (r : ℤ) u.length = u
  let badWin : ℕ → Finset ℕ := fun m ↦ (Finset.range (p m)).filter fun r ↦
    ∃ j < u.length, (r : ℤ) + (j : ℤ) ∉ periodicPart x (p m)
  let c : ℕ → ℝ := fun m ↦ ((goodU m).card : ℝ) / (p m : ℝ)
  let e : ℕ → ℝ := fun m ↦ ((badWin m).card : ℝ) / (p m : ℝ)
  have he_le : ∀ m : ℕ, e m ≤ (u.length : ℝ) * (1 - periodicDensity x (p m)) := fun m ↦ by
    have hpm_pos : (0 : ℝ) < p m := Nat.cast_pos.mpr (hp.pos m)
    have hbd := bad_window_card_le x (hp.pos m) u.length
    have hbad_real : ((((Finset.range (p m)).filter fun r : ℕ ↦
        (r : ℤ) ∉ periodicPart x (p m)).card : ℝ)) / (p m : ℝ) =
        1 - periodicDensity x (p m) := by
      rw [card_range_filter_not_eq_sub, sub_div, div_self hpm_pos.ne', periodicDensity_def]
    calc
      e m = ((badWin m).card : ℝ) / (p m : ℝ) := rfl
      _ ≤ ((u.length * ((Finset.range (p m)).filter fun r : ℕ ↦
            (r : ℤ) ∉ periodicPart x (p m)).card : ℕ) : ℝ) / (p m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbd) hpm_pos.le
      _ = (u.length : ℝ) * ((((Finset.range (p m)).filter fun r : ℕ ↦
            (r : ℤ) ∉ periodicPart x (p m)).card : ℝ) / (p m : ℝ)) := by
          push_cast; ring
      _ = (u.length : ℝ) * (1 - periodicDensity x (p m)) := by rw [hbad_real]
  have he_zero : Tendsto e atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (u.length : ℝ) * (1 - periodicDensity x (p m)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_one_sub_periodicDensity hlim).const_mul (u.length : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun m ↦ by dsimp [e]; positivity) he_le
  have hblock_occ : ∀ (m N : ℕ) (i : ℤ), 0 < N →
      let q : ℕ := N / p m
      (q : ℝ) * ((goodU m).card : ℝ) - (u.length : ℝ) ≤
        (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) : ℝ) ∧
      (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) : ℝ) ≤
        (q : ℝ) * (((goodU m).card : ℝ) + ((badWin m).card : ℝ)) + (p m : ℝ) := by
    intro m N i hN
    set q : ℕ := N / p m
    set r : ℕ := N % p m
    have hpm_pos : 0 < p m := hp.pos m
    have hr_lt : r < p m := Nat.mod_lt N hpm_pos
    have hN_eq : N = q * p m + r := by rw [mul_comm]; exact (Nat.div_add_mod N (p m)).symm
    let Sfull : Finset ℕ := (Finset.range N).filter fun k ↦
      InfiniteWord.biSlice x (i + (k : ℤ)) u.length = u
    let Socc : Finset ℕ := (Finset.range N).filter fun k ↦
      k + u.length ≤ N ∧ ((InfiniteWord.biSlice x i N).drop k).take u.length = u
    have hocc_eq : InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) = Socc.card := by
      rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.length_biSlice]
    have hSocc_sub : Socc ⊆ Sfull := fun k hk ↦ by
      simp only [Socc, Sfull, Finset.mem_filter, Finset.mem_range] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have h := hk.2.2
      rwa [InfiniteWord.biSlice_drop, InfiniteWord.biSlice_take, Nat.min_eq_left (by omega)] at h
    have hSfull_sub : Sfull ⊆ Socc ∪ Finset.Ico (N - u.length) N := fun k hk ↦ by
      simp only [Sfull, Socc, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ico] at hk ⊢
      by_cases hfit : k + u.length ≤ N
      · exact Or.inl ⟨hk.1, hfit, by
          rw [InfiniteWord.biSlice_drop, InfiniteWord.biSlice_take, Nat.min_eq_left (by omega)]
          exact hk.2⟩
      · exact Or.inr ⟨by omega, hk.1⟩
    have hSfull_le : Sfull.card ≤ Socc.card + u.length :=
      (Finset.card_le_card hSfull_sub).trans <| (Finset.card_union_le _ _).trans <| by
        simp only [Nat.card_Ico]; omega
    let blockSet : ℕ → Finset ℕ := fun t ↦ (Finset.range (p m)).filter fun k ↦
      InfiniteWord.biSlice x ((i + ((t * p m : ℕ) : ℤ)) + (k : ℤ)) u.length = u
    let unionBlocks : Finset ℕ := (Finset.range q).biUnion fun t ↦
      (blockSet t).image fun k ↦ t * p m + k
    have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ) fun t ↦
        (blockSet t).image fun k ↦ t * p m + k := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨k₂, hk₂, hEq⟩
      have hk1_lt : k₁ < p m := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
      have hk2_lt : k₂ < p m := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
      have hdiv1 : (t₁ * p m + k₁) / p m = t₁ := by
        rw [mul_comm, Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt hk1_lt, add_zero]
      have hdiv2 : (t₂ * p m + k₂) / p m = t₂ := by
        rw [mul_comm, Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt hk2_lt, add_zero]
      exact hne (by rw [← hdiv1, ← hdiv2, hEq])
    have hunion_card : unionBlocks.card = ∑ t ∈ Finset.range q, (blockSet t).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.card_image_of_injective _ fun k₁ k₂ h ↦ by omega
    have hunion_sub : unionBlocks ⊆ Sfull := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨t, ht, hv'⟩
      rcases Finset.mem_image.mp hv' with ⟨k, hk, rfl⟩
      have ht_lt : t < q := Finset.mem_range.mp ht
      have hk_f := Finset.mem_filter.mp hk
      have hk_lt : k < p m := Finset.mem_range.mp hk_f.1
      have hlt_N : t * p m + k < N := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_N, ?_⟩
      simpa only [Nat.cast_add, add_assoc] using hk_f.2
    have hSfull_sub_union : Sfull ⊆ unionBlocks ∪ Finset.Ico (q * p m) N := by
      intro v hv
      have hv_f := Finset.mem_filter.mp hv
      have hv_lt : v < N := Finset.mem_range.mp hv_f.1
      by_cases hlt : v < q * p m
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v / p m, ?_, ?_⟩)
        · exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))
        · refine Finset.mem_image.mpr ⟨v % p m, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt v hpm_pos), ?_⟩, ?_⟩
          · have hdecomp : v = (v / p m) * p m + v % p m := by
              rw [mul_comm]; exact (Nat.div_add_mod v (p m)).symm
            have hv2 := hv_f.2
            conv_lhs at hv2 => rw [hdecomp]
            simpa only [Nat.cast_add, add_assoc] using hv2
          · rw [mul_comm]; exact Nat.div_add_mod v (p m)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hv_lt⟩)
    have hsum_lo : q * (goodU m).card ≤ unionBlocks.card := by
      rw [hunion_card]
      calc
        q * (goodU m).card = ∑ _t ∈ Finset.range q, (goodU m).card := by simp
        _ ≤ ∑ t ∈ Finset.range q, (blockSet t).card :=
            Finset.sum_le_sum fun t _ ↦ (count_in_period_block x u hpm_pos _).1
    have hsum_hi : unionBlocks.card ≤ q * ((goodU m).card + (badWin m).card) := by
      rw [hunion_card]
      calc
        ∑ t ∈ Finset.range q, (blockSet t).card
            ≤ ∑ _t ∈ Finset.range q, ((goodU m).card + (badWin m).card) :=
              Finset.sum_le_sum fun t _ ↦ (count_in_period_block x u hpm_pos _).2
        _ = q * ((goodU m).card + (badWin m).card) := by simp
    have hSfull_hi : Sfull.card ≤ unionBlocks.card + p m :=
      (Finset.card_le_card hSfull_sub_union).trans <| (Finset.card_union_le _ _).trans <| by
        simp only [Nat.card_Ico]; omega
    rw [hocc_eq]
    have hlo_nat : q * (goodU m).card ≤ Socc.card + u.length :=
      hsum_lo.trans ((Finset.card_le_card hunion_sub).trans hSfull_le)
    have hhi_nat : Socc.card ≤ q * ((goodU m).card + (badWin m).card) + p m :=
      (Finset.card_le_card hSocc_sub).trans (hSfull_hi.trans (Nat.add_le_add_right hsum_hi _))
    refine ⟨?_, ?_⟩
    · have : (q : ℝ) * ((goodU m).card : ℝ) ≤ (Socc.card : ℝ) + (u.length : ℝ) := by
        exact_mod_cast hlo_nat
      linarith
    · exact_mod_cast hhi_nat
  have hfreq_sandwich : ∀ (m N : ℕ) (i : ℤ), 0 < N →
      c m - ((p m : ℝ) + (u.length : ℝ)) / (N : ℝ) ≤
        InfiniteWord.wordFrequency u (InfiniteWord.biSlice x i N) ∧
      InfiniteWord.wordFrequency u (InfiniteWord.biSlice x i N) ≤
        c m + e m + (p m : ℝ) / (N : ℝ) := by
    intro m N i hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpm_pos : 0 < p m := hp.pos m
    have hpm_r : (0 : ℝ) < p m := Nat.cast_pos.mpr hpm_pos
    obtain ⟨hlo, hhi⟩ := hblock_occ m N i hN
    set q : ℕ := N / p m
    have hq_lo : (N : ℝ) - (p m : ℝ) ≤ (q : ℝ) * (p m : ℝ) := by
      have h1 := Nat.div_add_mod N (p m)
      have h2 := Nat.mod_lt N hpm_pos
      have h1R : (p m : ℝ) * (q : ℝ) + ((N % p m : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
      have h2R : ((N % p m : ℕ) : ℝ) < (p m : ℝ) := by exact_mod_cast h2
      linarith
    have hq_hi : (q : ℝ) * (p m : ℝ) ≤ (N : ℝ) := by
      have h1 := Nat.div_add_mod N (p m)
      have h1R : (p m : ℝ) * (q : ℝ) + ((N % p m : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
      have : (0 : ℝ) ≤ ((N % p m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hc_le1 : c m ≤ 1 := by
      dsimp [c]
      rw [div_le_one hpm_r]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hc_nn : 0 ≤ c m := by dsimp [c]; positivity
    have hwf : InfiniteWord.wordFrequency u (InfiniteWord.biSlice x i N) =
        (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) : ℝ) / (N : ℝ) := by
      rw [InfiniteWord.wordFrequency_def, InfiniteWord.length_biSlice]
    rw [hwf]
    refine ⟨?_, ?_⟩
    · have h1 : c m * ((N : ℝ) - (p m : ℝ)) ≤ (q : ℝ) * ((goodU m).card : ℝ) := by
        have hcg : ((goodU m).card : ℝ) = c m * (p m : ℝ) := by
          dsimp [c]; exact (div_mul_cancel₀ _ hpm_r.ne').symm
        rw [hcg, ← mul_assoc, mul_comm (q : ℝ) (c m), mul_assoc]
        exact mul_le_mul_of_nonneg_left hq_lo hc_nn
      have h2 : c m * (N : ℝ) - (p m : ℝ) - (u.length : ℝ) ≤
          (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) : ℝ) := by
        nlinarith
      rw [le_div_iff₀ hNr]
      calc
        (c m - ((p m : ℝ) + (u.length : ℝ)) / (N : ℝ)) * (N : ℝ)
            = c m * (N : ℝ) - ((p m : ℝ) + (u.length : ℝ)) := by
              rw [sub_mul, div_mul_cancel₀ _ hNr.ne']
        _ ≤ (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) : ℝ) := by linarith
    · have h1 : (q : ℝ) * (((goodU m).card : ℝ) + ((badWin m).card : ℝ)) ≤
          (c m + e m) * (N : ℝ) := by
        have hce : ((goodU m).card : ℝ) + ((badWin m).card : ℝ) = (c m + e m) * (p m : ℝ) := by
          dsimp [c, e]; rw [← add_div, div_mul_cancel₀ _ hpm_r.ne']
        rw [hce, ← mul_assoc, mul_comm (q : ℝ) (c m + e m), mul_assoc]
        exact mul_le_mul_of_nonneg_left hq_hi (by dsimp [c, e]; positivity)
      rw [div_le_iff₀ hNr]
      calc
        (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x i N) : ℝ)
            ≤ (c m + e m) * (N : ℝ) + (p m : ℝ) := by linarith
        _ = (c m + e m + (p m : ℝ) / (N : ℝ)) * (N : ℝ) := by
              rw [add_mul (c m + e m), div_mul_cancel₀ _ hNr.ne']
  have hc_mono : Monotone c := by
    intro m n hmn
    have hdiv : p m ∣ p n := hp.dvd_of_le hmn
    rcases hdiv with ⟨d, hd⟩
    have hd_pos : 0 < d := by
      have := hp.pos n; nlinarith
    have hpm_r : (0 : ℝ) < p m := Nat.cast_pos.mpr (hp.pos m)
    have hpn_r : (0 : ℝ) < p n := Nat.cast_pos.mpr (hp.pos n)
    have hcard_ge : d * (goodU m).card ≤ (goodU n).card := by
      let f : ℕ × ℕ → ℕ := fun qr ↦ qr.1 * p m + qr.2
      have hsub : ((Finset.range d) ×ˢ goodU m).image f ⊆ goodU n := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨⟨t, r⟩, htr, rfl⟩
        rcases Finset.mem_product.mp htr with ⟨ht, hr⟩
        have ht_lt : t < d := Finset.mem_range.mp ht
        have hr_f := Finset.mem_filter.mp hr
        have hr_lt : r < p m := Finset.mem_range.mp hr_f.1
        have hs_lt : t * p m + r < p n := by rw [hd]; nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, ?_, ?_⟩
        · intro j hj
          have h1 := hr_f.2.1 j hj
          have h2 : ((t * p m + r : ℕ) : ℤ) + (j : ℤ) ∈ periodicPart x (p m) := by
            refine (periodicPart_congr_mod ⟨(t : ℤ), ?_⟩).mp h1
            push_cast; ring
          exact periodicPart_mono_dvd (hp.dvd_of_le hmn) h2
        · refine (biSlice_eq_of_all_periodicPart hr_f.2.1 ⟨(t : ℤ), ?_⟩).trans hr_f.2.2
          dsimp [f]; ring
      have hinj : Set.InjOn f ((Finset.range d ×ˢ goodU m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨t₁, r₁⟩ h₁ ⟨t₂, r₂⟩ h₂ hEq
        have hr1 : r₁ < p m :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
        have hr2 : r₂ < p m :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1
        dsimp [f] at hEq
        have hdiv1 : (t₁ * p m + r₁) / p m = t₁ := by
          rw [mul_comm, Nat.mul_add_div (hp.pos m), Nat.div_eq_of_lt hr1, add_zero]
        have hdiv2 : (t₂ * p m + r₂) / p m = t₂ := by
          rw [mul_comm, Nat.mul_add_div (hp.pos m), Nat.div_eq_of_lt hr2, add_zero]
        have ht : t₁ = t₂ := by rw [← hdiv1, ← hdiv2, hEq]
        subst ht; exact Prod.ext rfl (by omega)
      calc
        d * (goodU m).card = (Finset.range d ×ˢ goodU m).card := by
            rw [Finset.card_product, Finset.card_range]
        _ = ((Finset.range d ×ˢ goodU m).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (goodU n).card := Finset.card_le_card hsub
    dsimp [c]
    rw [div_le_div_iff₀ hpm_r hpn_r]
    have hpn_eq : (p n : ℝ) = (p m : ℝ) * (d : ℝ) := by exact_mod_cast hd
    have hcardR : (d : ℝ) * ((goodU m).card : ℝ) ≤ ((goodU n).card : ℝ) := by
      exact_mod_cast hcard_ge
    nlinarith
  have hc_bdd : BddAbove (Set.range c) := ⟨1, by
    rintro _ ⟨m, rfl⟩
    dsimp [c]
    rw [div_le_one (Nat.cast_pos.mpr (hp.pos m))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)⟩
  let L : ℝ := ⨆ m, c m
  have hc_tendsto : Tendsto c atTop (𝓝 L) := tendsto_atTop_ciSup hc_mono hc_bdd
  refine ⟨L, fun ε hε ↦ ?_⟩
  have hev_c := hc_tendsto.eventually (Metric.ball_mem_nhds L (by linarith : 0 < ε / 3))
  have hev_e := he_zero.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 3))
  obtain ⟨m, hm_c, hm_e⟩ := (hev_c.and hev_e).exists
  rw [Real.dist_eq] at hm_c hm_e
  rw [sub_zero] at hm_e
  have hN0_exists : ∃ N₀ : ℕ, 0 < N₀ ∧ ((p m : ℝ) + (u.length : ℝ)) / (N₀ : ℝ) < ε / 3 := by
    have ht : Tendsto (fun N : ℕ ↦ ((p m : ℝ) + (u.length : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    exact ⟨max N₁ 1, by omega, hN₁ _ (le_max_left _ _)⟩
  obtain ⟨N₀, hN₀_pos, hN₀_lt⟩ := hN0_exists
  refine ⟨N₀, fun N hN i ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN
  obtain ⟨hlo, hhi⟩ := hfreq_sandwich m N i hN_pos
  have htail_le : ((p m : ℝ) + (u.length : ℝ)) / (N : ℝ) < ε / 3 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr hN₀_pos) (by exact_mod_cast hN)) hN₀_lt
  have htail2_le : (p m : ℝ) / (N : ℝ) < ε / 3 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) u.length])
      (Nat.cast_nonneg N)) htail_le
  have hem_nn : 0 ≤ e m := by dsimp [e]; positivity
  rw [abs_of_nonneg hem_nn] at hm_e
  rw [abs_lt] at hm_c ⊢
  constructor <;> linarith

end UniqueErgodicity

/-! ### 2. Zero Topological Entropy of Regular Toeplitz Subshifts -/

section ZeroEntropy

private lemma ncard_twoSidedWordSet_eq_biComplexity {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℤ) (n : ℕ) :
    (twoSidedWordSet (X : Set (ℤ → A)) n).ncard = X.biComplexity n := by
  rw [Subshift.biComplexity_def]
  have himg : List.ofFn '' twoSidedWordSet (X : Set (ℤ → A)) n = X.biLanguageOfLength n := by
    ext u
    simp only [mem_image, mem_twoSidedWordSet_iff, Subshift.mem_biLanguageOfLength_iff_zero]
    constructor
    · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      apply List.ext_getElem (by simp)
      intro k hk _
      rw [InfiniteWord.length_biSlice] at hk
      rw [InfiniteWord.getElem_biSlice, List.getElem_ofFn, zero_add]
      exact hxw ⟨k, hk⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun k : Fin n ↦ x (k.1 : ℤ), ⟨x, hx, fun _ ↦ rfl⟩,
        List.ext_getElem (by simp) fun k hk _ ↦ by
          rw [List.length_ofFn] at hk
          rw [List.getElem_ofFn, InfiniteWord.getElem_biSlice, zero_add]⟩
  rw [← himg, Set.ncard_image_of_injective _ List.ofFn_injective]

private lemma biComplexity_regularToeplitz_le {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {x : ℤ → A} {p : ℕ} (hp : 0 < p) (m : ℕ) :
    by classical
      exact
        let b : ℕ := ((Finset.range p).filter fun r : ℕ ↦ (r : ℤ) ∉ periodicPart x p).card
        (Subshift.hull ({x} : Set (ℤ → A))).biComplexity (m * p) ≤
          p * (Fintype.card A) ^ (m * b) := by
  classical
  intro b
  rw [Subshift.biComplexity_hull_singleton, InfiniteWord.biComplexity_def]
  set badRes : Finset ℕ := (Finset.range p).filter fun r : ℕ ↦ (r : ℤ) ∉ periodicPart x p
  have hb_card : badRes.card = b := rfl
  let enc : ℤ → Fin p × (Fin m → badRes → A) := fun a ↦
    let r0 : ℕ := (a % (p : ℤ)).toNat
    have hr0 : r0 < p := by
      have h1 := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hp)
      have h2 := Int.emod_nonneg a (Nat.cast_pos.mpr hp).ne'
      dsimp [r0]; omega
    (⟨r0, hr0⟩, fun t s ↦
      let off : ℕ := (s.1 + p - r0) % p
      x (a + ((t.1 * p + off : ℕ) : ℤ)))
  have hcode_eq : ∀ a₁ a₂ : ℤ, enc a₁ = enc a₂ →
      InfiniteWord.biSlice x a₁ (m * p) = InfiniteWord.biSlice x a₂ (m * p) := by
    intro a₁ a₂ hEq
    have hr_eq : (a₁ % (p : ℤ)).toNat = (a₂ % (p : ℤ)).toNat := by
      have h := congrArg (fun q ↦ (q.1 : ℕ)) hEq
      exact h
    have hfun_eq : (enc a₁).2 = (enc a₂).2 := congrArg Prod.snd hEq
    have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
    have hmod_a : a₁ % (p : ℤ) = a₂ % (p : ℤ) := by
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg a₁ hpz.ne')
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg a₂ hpz.ne')
      rw [← h1, ← h2, hr_eq]
    have hdvd_a : (p : ℤ) ∣ a₂ - a₁ := Int.ModEq.dvd hmod_a
    apply List.ext_getElem (by simp)
    intro k hk _
    rw [InfiniteWord.length_biSlice] at hk
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    by_cases hper : a₁ + (k : ℤ) ∈ periodicPart x p
    · refine (eq_of_mem_periodicPart_of_mod_eq hper ?_).symm
      rcases hdvd_a with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    · set s : ℕ := ((a₁ + (k : ℤ)) % (p : ℤ)).toNat
      have hs_lt : s < p := by
        have h1 := Int.emod_lt_of_pos (a₁ + (k : ℤ)) hpz
        have h2 := Int.emod_nonneg (a₁ + (k : ℤ)) hpz.ne'
        dsimp [s]; omega
      have hs_bad : s ∈ badRes := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hs_lt, fun hs_per ↦
          hper ((periodicPart_sub_eq_of_mod_pos hp (a₁ + (k : ℤ))).mp hs_per)⟩
      set t : ℕ := k / p
      have ht_lt : t < m := Nat.div_lt_of_lt_mul (by linarith)
      have hval := congrFun (congrFun hfun_eq ⟨t, ht_lt⟩) ⟨s, hs_bad⟩
      dsimp only [enc] at hval
      have hoff : (s + p - (a₁ % (p : ℤ)).toNat) % p = k % p := by
        set r0 : ℕ := (a₁ % (p : ℤ)).toNat
        have hr0_lt : r0 < p := by
          have h1 := Int.emod_lt_of_pos a₁ hpz
          have h2 := Int.emod_nonneg a₁ hpz.ne'
          dsimp [r0]; omega
        have hs_mod : (r0 + k % p) % p = s := by
          have hcast_r0 : (r0 : ℤ) = a₁ % (p : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg a₁ hpz.ne')
          have hcast_s : (s : ℤ) = (a₁ + (k : ℤ)) % (p : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
          have hz : ((r0 + k % p : ℕ) : ℤ) % (p : ℤ) = (s : ℤ) := by
            rw [hcast_s, Nat.cast_add, hcast_r0, Int.natCast_emod,
              Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
          exact_mod_cast hz
        have hkp_lt : k % p < p := Nat.mod_lt k hp
        by_cases hle : r0 ≤ s
        · have h1 : s + p - r0 = (s - r0) + p := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hlt : r0 + k % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hs_mod; omega
          · have : (r0 + k % p) % p = r0 + k % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at hs_mod; omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          by_cases hlt : r0 + k % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hs_mod; omega
          · have : (r0 + k % p) % p = r0 + k % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at hs_mod; omega
      have hdecomp : t * p + k % p = k := by rw [mul_comm]; exact Nat.div_add_mod k p
      rw [hoff, hdecomp] at hval
      have hoff2 : (s + p - (a₂ % (p : ℤ)).toNat) % p = k % p := hr_eq ▸ hoff
      rw [hoff2, hdecomp] at hval
      exact hval
  have hcard_le : (InfiniteWord.biLanguageOfLength x (m * p)).ncard ≤
      Fintype.card (Fin p × (Fin m → badRes → A)) := by
    let φ : Set.range enc → List A := fun y ↦ InfiniteWord.biSlice x y.2.choose (m * p)
    have hcov : InfiniteWord.biLanguageOfLength x (m * p) ⊆ Set.range φ := by
      rintro u ⟨a, rfl⟩
      refine ⟨⟨enc a, a, rfl⟩, ?_⟩
      exact hcode_eq _ a (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, enc b = enc a))
    calc
      (InfiniteWord.biLanguageOfLength x (m * p)).ncard
          ≤ (Set.range φ).ncard := Set.ncard_le_ncard hcov (Set.finite_range φ)
      _ ≤ Nat.card (Set.range enc) := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
      _ = (Set.range enc).ncard := (Set.ncard_def (Set.range enc)).symm
      _ ≤ (Set.univ : Set (Fin p × (Fin m → badRes → A))).ncard :=
          Set.ncard_le_ncard (subset_univ _) Set.finite_univ
      _ = Fintype.card (Fin p × (Fin m → badRes → A)) := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  refine hcard_le.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hb_card, ← pow_mul, mul_comm b m]

/-- Every regular Toeplitz subshift over a finite discrete alphabet has zero topological cover
entropy. -/
theorem IsRegularToeplitzSubshift.coverEntropy_eq_zero {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {X : Subshift A ℤ} (hX : IsRegularToeplitzSubshift X) :
    coverEntropy ⇑(twoSidedShift A) (X : Set (ℤ → A)) = 0 := by
  classical
  cases nonempty_fintype A
  rcases hX with ⟨x, ⟨p, hp, _, hlim⟩, rfl⟩
  set X : Subshift A ℤ := Subshift.hull ({x} : Set (ℤ → A))
  have hX_ne : (X : Set (ℤ → A)).Nonempty := ⟨x, Subshift.subset_hull _ rfl⟩
  have hbiinv : ⇑(twoSidedShift A) '' (X : Set (ℤ → A)) = (X : Set (ℤ → A)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (coe_twoSidedShift_eq_fullShift A ▸ X.mapsTo (1 : ℤ) hz)
    · intro hy
      refine ⟨shift (-1 : ℤ) y, X.mapsTo (-1 : ℤ) hy, ?_⟩
      rw [coe_twoSidedShift_eq_fullShift, ← shift_add, neg_add_cancel, shift_zero]
  rw [coverEntropy_twoSidedShift_eq_expGrowthSup hbiinv]
  have h0_le :
      (0 : EReal) ≤ expGrowthSup fun n ↦ ((twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ℝ≥0∞) := by
    rw [← expGrowthSup_const one_ne_zero ENNReal.one_ne_top]
    refine expGrowthSup_monotone fun n ↦ ?_
    rw [ncard_twoSidedWordSet_eq_biComplexity]
    exact_mod_cast X.biComplexity_pos hX_ne n
  refine le_antisymm ?_ h0_le
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      expGrowthSup (fun n ↦ ((twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ℝ≥0∞)) ≤
        (ε : EReal) := by
    intro ε hε
    have hcard_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨x 0⟩
    have hlog_nn : 0 ≤ Real.log (Fintype.card A : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hcard_pos)
    have htarget : 0 < ε / (Real.log (Fintype.card A : ℝ) + 1) := by positivity
    obtain ⟨m, hm⟩ := ((tendsto_one_sub_periodicDensity hlim).eventually
      (gt_mem_nhds htarget)).exists
    set pm : ℕ := p m
    have hpm_pos : 0 < pm := hp.pos m
    have hpm_r : (0 : ℝ) < pm := Nat.cast_pos.mpr hpm_pos
    set b : ℕ := ((Finset.range pm).filter fun r : ℕ ↦ (r : ℤ) ∉ periodicPart x pm).card
    have hbp : (b : ℝ) / (pm : ℝ) = 1 - periodicDensity x pm := by
      dsimp [b]
      rw [card_range_filter_not_eq_sub, sub_div, div_self hpm_r.ne', periodicDensity_def]
    have hrate_lt : ((b : ℝ) / (pm : ℝ)) * Real.log (Fintype.card A : ℝ) < ε := by
      rw [hbp]
      have h1 : (1 - periodicDensity x pm) * (Real.log (Fintype.card A : ℝ) + 1) < ε :=
        (lt_div_iff₀ (by linarith)).mp hm
      have hnn : 0 ≤ 1 - periodicDensity x pm := by linarith [periodicDensity_le_one x pm]
      nlinarith
    have hmono : Monotone fun n ↦ ((twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ℝ≥0∞) :=
      fun a b hab ↦ Nat.cast_le.mpr (ncard_twoSidedWordSet_monotone _ hab)
    have hcomp_mul :
        expGrowthSup (fun k ↦ ((twoSidedWordSet (X : Set (ℤ → A)) (pm * k)).ncard : ℝ≥0∞)) =
          (pm : EReal) *
            expGrowthSup (fun n ↦ ((twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ℝ≥0∞)) := by
      simpa only [Function.comp_def] using hmono.expGrowthSup_comp_mul hpm_pos.ne'
    have hupper :
        expGrowthSup (fun k ↦ ((twoSidedWordSet (X : Set (ℤ → A)) (pm * k)).ncard : ℝ≥0∞)) ≤
          (((b : ℝ) * Real.log (Fintype.card A : ℝ) : ℝ) : EReal) := by
      have hbound : ∀ᶠ k in atTop,
          ((twoSidedWordSet (X : Set (ℤ → A)) (pm * k)).ncard : ℝ≥0∞) ≤
            (pm : ℝ≥0∞) * (((Fintype.card A : ℝ≥0∞) ^ b) ^ k) :=
        Filter.Eventually.of_forall fun k ↦ by
          rw [ncard_twoSidedWordSet_eq_biComplexity, mul_comm pm k, ← pow_mul, mul_comm b k]
          exact_mod_cast biComplexity_regularToeplitz_le hpm_pos k
      calc
        expGrowthSup (fun k ↦ ((twoSidedWordSet (X : Set (ℤ → A)) (pm * k)).ncard : ℝ≥0∞))
            ≤ expGrowthSup (fun k ↦ ((Fintype.card A : ℝ≥0∞) ^ b) ^ k) :=
              expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top pm) hbound
        _ = ENNReal.log ((Fintype.card A : ℝ≥0∞) ^ b) := expGrowthSup_pow
        _ = (b : EReal) * ENNReal.log (Fintype.card A : ℝ≥0∞) := ENNReal.log_pow
        _ = (((b : ℝ) * Real.log (Fintype.card A : ℝ) : ℝ) : EReal) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by exact_mod_cast hcard_pos)]
            simp [EReal.coe_mul]
    rw [hcomp_mul] at hupper
    set hval := expGrowthSup (fun n ↦ ((twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ℝ≥0∞))
    rcases eq_or_ne hval ⊤ with htop | hne_top
    · rw [htop, EReal.mul_top_of_pos (by exact_mod_cast hpm_pos)] at hupper
      exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hupper))
    · have hne_bot : hval ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_zero) h0_le)
      have hval_eq : hval = (hval.toReal : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
      rw [hval_eq] at hupper ⊢
      have hmul_le : ((pm : ℝ) * hval.toReal : ℝ) ≤ (b : ℝ) * Real.log (Fintype.card A : ℝ) := by
        rw [← EReal.coe_le_coe_iff]
        simpa only [EReal.coe_mul, EReal.coe_natCast] using hupper
      rw [EReal.coe_le_coe_iff]
      have hdiv_le : hval.toReal ≤ ((b : ℝ) / (pm : ℝ)) * Real.log (Fintype.card A : ℝ) := by
        rw [show ((b : ℝ) / (pm : ℝ)) * Real.log (Fintype.card A : ℝ) =
          ((b : ℝ) * Real.log (Fintype.card A : ℝ)) / (pm : ℝ) by ring, le_div_iff₀ hpm_r]
        linarith
      exact hdiv_le.trans hrate_lt.le
  by_contra hgt
  push Not at hgt
  set h := expGrowthSup fun n ↦ ((twoSidedWordSet (X : Set (ℤ → A)) n).ncard : ℝ≥0∞)
  rcases eq_or_ne h ⊤ with htop | hne_top
  · have h1 := hle_eps 1 one_pos
    rw [htop] at h1
    exact EReal.coe_ne_top (1 : ℝ) (top_le_iff.mp h1)
  · have hne_bot : h ≠ ⊥ := ne_of_gt (lt_of_le_of_lt (by simp : (⊥ : EReal) ≤ 0) hgt)
    have hreal_pos : 0 < h.toReal := by
      have := EReal.coe_toReal hne_top hne_bot
      rw [← this] at hgt
      exact EReal.coe_pos.mp hgt
    have hle := hle_eps (h.toReal / 2) (half_pos hreal_pos)
    have hle' : ((h.toReal : ℝ) : EReal) ≤ ((h.toReal / 2 : ℝ) : EReal) := by
      rwa [EReal.coe_toReal hne_top hne_bot]
    rw [EReal.coe_le_coe_iff] at hle'
    linarith

end ZeroEntropy

/-! ### 3. Almost One-to-One Factor onto the Universal Odometer -/

section UniversalOdometerFactor

private lemma dense_orbit_in_hull_singleton {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    let X : Subshift A ℤ := Subshift.hull ({x} : Set (ℤ → A))
    DenseRange (fun k : ℤ ↦
      (⟨shift k x, X.mapsTo k (Subshift.subset_hull _ rfl)⟩ : X)) := by
  intro X
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro y
  have hmem : y.1 ∈ closure (Set.range fun k : ℤ ↦ shift k x) := by
    let Y : Subshift A ℤ :=
      ⟨closure (Set.range fun k : ℤ ↦ shift k x), isClosed_closure, fun g z hz ↦ by
        have hcont : Continuous (shift g : (ℤ → A) → ℤ → A) := continuous_shift g
        have h1 := image_closure_subset_closure_image hcont ⟨z, hz, rfl⟩
        refine closure_mono ?_ h1
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k + g, by dsimp only; rw [shift_add]⟩⟩
    have hsub : Subshift.hull ({x} : Set (ℤ → A)) ≤ Y := by
      rw [Subshift.hull_le_iff]
      rintro y hy
      rw [mem_singleton_iff.mp hy]
      exact subset_closure ⟨0, shift_zero x⟩
    exact hsub y.2
  rw [mem_closure_iff] at hmem ⊢
  intro U hU hyU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  rcases hmem V hV hyU with ⟨_, hVmem, k, rfl⟩
  exact ⟨⟨shift k x, X.mapsTo k (Subshift.subset_hull _ rfl)⟩, hVmem, k, rfl⟩

private lemma zmod_intCast_eq_iff_dvd {p : ℕ} (hp : 0 < p) (k : ℤ) (r : ZMod p) :
    (k : ZMod p) = r ↔ (p : ℤ) ∣ k - (r.val : ℤ) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [← sub_eq_zero]
  conv_lhs => rw [← ZMod.natCast_zmod_val r, ← Int.cast_natCast, ← Int.cast_sub]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- Every universal regular Toeplitz subshift over a finite discrete alphabet admits a continuous
surjective factor map onto `Dynamics.universalOdometer` intertwining the unit left shift with
`Dynamics.universalOdometerAddOne`, such that the fiber over the image of the defining Toeplitz
sequence is a singleton. -/
theorem IsUniversalRegularToeplitzSeq.exists_almostOneToOne_factor_universalOdometer
    {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {x : ℤ → A} (hx : IsUniversalRegularToeplitzSeq x) :
    let X : Subshift A ℤ := Subshift.hull ({x} : Set (ℤ → A))
    ∃ p_X : X → universalOdometer, Continuous p_X ∧ Surjective p_X ∧
      Semiconj p_X (X.restrictShift (1 : ℤ)) universalOdometerAddOne ∧
      p_X ⁻¹' {p_X ⟨x, Subshift.subset_hull _ rfl⟩} = {⟨x, Subshift.subset_hull _ rfl⟩} := by
  classical
  rcases hx with ⟨p, hp, hess, hdiv, hunion, _⟩
  intro X
  let orb : ℤ → X := fun k ↦ ⟨shift k x, X.mapsTo k (Subshift.subset_hull _ rfl)⟩
  have horb_dense : DenseRange orb := dense_orbit_in_hull_singleton x
  let S : (m : ℕ) → ZMod (p m) → Set X := fun m r ↦
    {y : X | ∃ k : ℤ, (k : ZMod (p m)) = r ∧ y = orb k}
  let Cl : (m : ℕ) → ZMod (p m) → Set X := fun m r ↦ closure (S m r)
  have hCl_per : ∀ (m : ℕ) (r : ZMod (p m)) (y : X), y ∈ Cl m r →
      ∀ n ∈ periodicPart x (p m), y.1 (n - (r.val : ℤ)) = x n := by
    intro m r y hy n hn
    have hclosed : IsClosed {z : X | z.1 (n - (r.val : ℤ)) = x n} :=
      isClosed_eq ((continuous_apply (n - (r.val : ℤ))).comp continuous_subtype_val)
        continuous_const
    have hsub : S m r ⊆ {z : X | z.1 (n - (r.val : ℤ)) = x n} := by
      rintro z ⟨k, hk, rfl⟩
      change x (k + (n - (r.val : ℤ))) = x n
      have hdvd : (p m : ℤ) ∣ k - (r.val : ℤ) := (zmod_intCast_eq_iff_dvd (hp.pos m) k r).mp hk
      refine eq_of_mem_periodicPart_of_mod_eq hn ?_
      rcases hdvd with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    exact (closure_minimal hsub hclosed) hy
  have hCl_disj : ∀ (m : ℕ) {r₁ r₂ : ZMod (p m)}, r₁ ≠ r₂ → Disjoint (Cl m r₁) (Cl m r₂) := by
    intro m r₁ r₂ hne
    have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hndvd : ¬ ((p m : ℤ) ∣ (r₂.val : ℤ) - (r₁.val : ℤ)) := by
      intro hdvd
      have h0 : (((r₂.val : ℤ) - (r₁.val : ℤ) : ℤ) : ZMod (p m)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, sub_eq_zero] at h0
      exact hne h0.symm
    obtain ⟨n, hn_per, hn_ne⟩ := (hess m).2 ((r₂.val : ℤ) - (r₁.val : ℤ)) hndvd
    have hmem_u : n + ((r₂.val : ℤ) - (r₁.val : ℤ)) ∈ ⋃ M : ℕ, periodicPart x (p M) :=
      hunion.symm ▸ mem_univ _
    rcases mem_iUnion.mp hmem_u with ⟨M₁, hM₁⟩
    set M : ℕ := max m M₁
    have hdiv_mM : p m ∣ p M := hp.dvd_of_le (le_max_left m M₁)
    have hper_M : n + ((r₂.val : ℤ) - (r₁.val : ℤ)) ∈ periodicPart x (p M) :=
      periodicPart_mono_dvd (hp.dvd_of_le (le_max_right m M₁)) hM₁
    rcases hdiv_mM with ⟨d, hd⟩
    have hd_pos : 0 < d := by have := hp.pos M; nlinarith
    have hdz_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd_pos
    let F : Finset ℤ := (Finset.range d).image fun c : ℕ ↦
      n - (c : ℤ) * (p m : ℤ) - (r₁.val : ℤ)
    let U : Set X := {z : X | ∀ t ∈ F, z.1 t = y.1 t}
    have hU_open : IsOpen U := by
      have hEq : U = ⋂ t ∈ (F : Set ℤ),
          ((fun z : X ↦ z.1 t) ⁻¹' {y.1 t}) := by ext z; simp [U]
      rw [hEq]
      exact F.finite_toSet.isOpen_biInter fun t _ ↦
        (isOpen_discrete {y.1 t}).preimage ((continuous_apply t).comp continuous_subtype_val)
    have hyU : y ∈ U := fun _ _ ↦ rfl
    rcases mem_closure_iff.mp hy₂ U hU_open hyU with ⟨z, hzU, k, hk, rfl⟩
    have hdvd_k : (p m : ℤ) ∣ k - (r₂.val : ℤ) := (zmod_intCast_eq_iff_dvd (hp.pos m) k r₂).mp hk
    rcases hdvd_k with ⟨q, hq⟩
    set c : ℕ := (q % (d : ℤ)).toNat
    set j : ℤ := q / (d : ℤ)
    have hc_lt : c < d := by
      have h1 := Int.emod_lt_of_pos q hdz_pos
      have h2 := Int.emod_nonneg q hdz_pos.ne'
      dsimp [c]; omega
    have hq_eq : q = j * (d : ℤ) + (c : ℤ) := by
      have h1 := Int.emod_add_mul_ediv q (d : ℤ)
      have h2 : (c : ℤ) = q % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg q hdz_pos.ne')
      dsimp [j]; linarith
    set n' : ℤ := n - (c : ℤ) * (p m : ℤ)
    have hn'_per : n' ∈ periodicPart x (p m) := by
      rw [show n' = n + (-(c : ℤ)) * (p m : ℤ) by dsimp [n']; ring]
      exact (periodicPart_add_mul_iff n (-(c : ℤ))).mpr hn_per
    have hxn' : x n' = x n := by
      rw [show n' = n + (-(c : ℤ)) * (p m : ℤ) by dsimp [n']; ring]
      exact hn_per (-(c : ℤ))
    have ht_mem : n' - (r₁.val : ℤ) ∈ F :=
      Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc_lt, rfl⟩
    have h1 : y.1 (n' - (r₁.val : ℤ)) = x n :=
      (hCl_per m r₁ y hy₁ n' hn'_per).trans hxn'
    have h2 : (orb k).1 (n' - (r₁.val : ℤ)) = x (n + ((r₂.val : ℤ) - (r₁.val : ℤ))) := by
      change x (k + (n' - (r₁.val : ℤ))) = x (n + ((r₂.val : ℤ) - (r₁.val : ℤ)))
      have hk_eq : k = (r₂.val : ℤ) + q * (p m : ℤ) := by linarith
      have hpM_eq : (p M : ℤ) = (p m : ℤ) * (d : ℤ) := by exact_mod_cast hd
      have harg : k + (n' - (r₁.val : ℤ)) =
          (n + ((r₂.val : ℤ) - (r₁.val : ℤ))) + j * (p M : ℤ) := by
        rw [hk_eq, hq_eq, hpM_eq]; dsimp [n']; ring
      rw [harg]
      exact hper_M j
    exact hn_ne (h2.symm.trans ((hzU (n' - (r₁.val : ℤ)) ht_mem).trans h1))
  have hCl_cover : ∀ (m : ℕ) (y : X), ∃ r : ZMod (p m), y ∈ Cl m r := by
    intro m y
    have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
    have hun : (⋃ r : ZMod (p m), Cl m r) = Set.univ := by
      rw [← closure_iUnion_of_finite]
      have hsub : Set.range orb ⊆ ⋃ r : ZMod (p m), S m r := by
        rintro _ ⟨k, rfl⟩
        exact mem_iUnion.mpr ⟨(k : ZMod (p m)), k, rfl, rfl⟩
      exact eq_univ_of_subset (closure_mono hsub) horb_dense.closure_eq
    exact mem_iUnion.mp (hun.symm ▸ mem_univ y)
  let φ : (m : ℕ) → X → ZMod (p m) := fun m y ↦ (hCl_cover m y).choose
  have hφ_mem : ∀ (m : ℕ) (y : X), y ∈ Cl m (φ m y) := fun m y ↦ (hCl_cover m y).choose_spec
  have hφ_eq_of_mem : ∀ {m : ℕ} {y : X} {r : ZMod (p m)}, y ∈ Cl m r → φ m y = r := by
    intro m y r hr
    by_contra hne
    exact Set.disjoint_left.mp (hCl_disj m hne) (hφ_mem m y) hr
  have hφ_orb : ∀ (m : ℕ) (k : ℤ), φ m (orb k) = (k : ZMod (p m)) := fun m k ↦
    hφ_eq_of_mem (subset_closure ⟨k, rfl, rfl⟩)
  have hφ_cont : ∀ m : ℕ, Continuous (φ m) := by
    intro m
    have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
    rw [continuous_discrete_rng]
    intro r
    have hpre : φ m ⁻¹' {r} = Cl m r := by
      ext y
      exact ⟨fun h ↦ h ▸ hφ_mem m y, fun hy ↦ hφ_eq_of_mem hy⟩
    rw [hpre]
    have hcompl : (Cl m r)ᶜ = ⋃ (r' : ZMod (p m)) (_ : r' ≠ r), Cl m r' := by
      ext y
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro hy
        refine ⟨φ m y, fun hEq ↦ hy (hEq ▸ hφ_mem m y), hφ_mem m y⟩
      · rintro ⟨r', hne, hy'⟩ hy
        exact Set.disjoint_left.mp (hCl_disj m hne) hy' hy
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun r' ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hφ_cast : ∀ {m₁ m₂ : ℕ} (hdvd : p m₁ ∣ p m₂) (y : X),
      ZMod.castHom hdvd (ZMod (p m₁)) (φ m₂ y) = φ m₁ y := by
    intro m₁ m₂ hdvd y
    have : NeZero (p m₁) := ⟨(hp.pos m₁).ne'⟩
    have : NeZero (p m₂) := ⟨(hp.pos m₂).ne'⟩
    have hEq : (fun z : X ↦ ZMod.castHom hdvd (ZMod (p m₁)) (φ m₂ z)) = φ m₁ := by
      refine horb_dense.equalizer (continuous_of_discreteTopology.comp (hφ_cont m₂))
        (hφ_cont m₁) (funext fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hφ_orb m₂ k, hφ_orb m₁ k, map_intCast]
    exact congrFun hEq y
  let M : ℕ → ℕ := Odometer.partialProd (fun j : ℕ ↦ j + 2)
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦
    Odometer.partialProd_pos (fun j ↦ Nat.succ_pos (j + 1)) k
  let idx : ℕ → ℕ := fun k ↦ (hdiv (M k) (hM_pos k)).choose
  have hidx_dvd : ∀ k : ℕ, M k ∣ p (idx k) := fun k ↦ (hdiv (M k) (hM_pos k)).choose_spec
  let coord : (k : ℕ) → X → ZMod (M k) := fun k y ↦
    ZMod.castHom (hidx_dvd k) (ZMod (M k)) (φ (idx k) y)
  have hcoord_cont : ∀ k : ℕ, Continuous (coord k) := fun k ↦
    continuous_of_discreteTopology.comp (hφ_cont (idx k))
  have hcoord_orb : ∀ (k : ℕ) (n : ℤ), coord k (orb n) = (n : ZMod (M k)) := fun k n ↦ by
    dsimp [coord]
    rw [hφ_orb (idx k) n]
    exact map_intCast (ZMod.castHom (hidx_dvd k) (ZMod (M k))) n
  have hcompat : ∀ (y : X) (k : ℕ),
      ZMod.castHom (Odometer.partialProd_dvd_succ (fun j : ℕ ↦ j + 2) k) (ZMod (M k))
        (coord (k + 1) y) = coord k y := by
    intro y k
    have : NeZero (M k) := ⟨(hM_pos k).ne'⟩
    have hEq : (fun z : X ↦ ZMod.castHom (Odometer.partialProd_dvd_succ (fun j : ℕ ↦ j + 2) k)
        (ZMod (M k)) (coord (k + 1) z)) = coord k := by
      refine horb_dense.equalizer (continuous_of_discreteTopology.comp (hcoord_cont (k + 1)))
        (hcoord_cont k) (funext fun n ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hcoord_orb (k + 1) n, hcoord_orb k n, map_intCast]
    exact congrFun hEq y
  let p_X : X → universalOdometer := fun y ↦ ⟨fun k ↦ coord k y, fun k ↦ hcompat y k⟩
  have hp_X_cont : Continuous p_X :=
    (continuous_pi hcoord_cont).subtype_mk fun y k ↦ hcompat y k
  have hp_X_orb : ∀ n : ℤ, ∀ k : ℕ, (p_X (orb n)).1 k = (n : ZMod (M k)) := fun n k ↦
    hcoord_orb k n
  have hp_X_semi : Semiconj p_X (X.restrictShift (1 : ℤ)) universalOdometerAddOne := by
    have hEq : p_X ∘ X.restrictShift (1 : ℤ) = universalOdometerAddOne ∘ p_X := by
      refine horb_dense.equalizer (hp_X_cont.comp (X.continuous_restrictShift 1))
        (continuous_universalOdometerAddOne.comp hp_X_cont) (funext fun n ↦ ?_)
      apply Subtype.ext
      funext k
      have hshift : X.restrictShift (1 : ℤ) (orb n) = orb (n + 1) := by
        apply Subtype.ext
        change shift 1 (shift n x) = shift (n + 1) x
        rw [← shift_add, add_comm]
      change (p_X (X.restrictShift (1 : ℤ) (orb n))).1 k =
        (universalOdometerAddOne (p_X (orb n))).1 k
      rw [hshift, hp_X_orb (n + 1) k]
      change ((n + 1 : ℤ) : ZMod (M k)) = (p_X (orb n)).1 k + 1
      rw [hp_X_orb n k, Int.cast_add, Int.cast_one]
    exact congrFun hEq
  have hp_X_surj : Surjective p_X := by
    have : CompactSpace universalOdometer := compactSpace_universalOdometer
    have hne : (Set.range p_X).Nonempty := ⟨p_X (orb 0), orb 0, rfl⟩
    have hclosed : IsClosed (Set.range p_X) := (isCompact_range hp_X_cont).isClosed
    have hinv : MapsTo universalOdometerAddOne (Set.range p_X) (Set.range p_X) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨X.restrictShift (1 : ℤ) y, hp_X_semi y⟩
    have huniv : Set.range p_X = Set.univ :=
      isMinimalSubset_universalOdometerAddOne.eq_of_subset (subset_univ _) hne hclosed hinv
    exact Set.range_eq_univ.mp huniv
  have hfib :
      p_X ⁻¹' {p_X ⟨x, Subshift.subset_hull _ rfl⟩} = {⟨x, Subshift.subset_hull _ rfl⟩} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy
      have hx0 : (⟨x, Subshift.subset_hull _ rfl⟩ : X) = orb 0 := Subtype.ext (shift_zero x).symm
      have hp0 : ∀ k : ℕ, coord k y = 0 := fun k ↦ by
        have h := congrArg (fun g : universalOdometer ↦ g.1 k) hy
        rw [hx0, hp_X_orb 0 k, Int.cast_zero] at h
        exact h
      have hφ0 : ∀ m : ℕ, φ m y = 0 := fun m ↦ by
        set k : ℕ := p m
        have h1 : p m ∣ M k := dvd_partialProd_universalOdometer (hp.pos m)
        have h2 : M k ∣ p (idx k) := hidx_dvd k
        have h12 : p m ∣ p (idx k) := dvd_trans h1 h2
        have hcomp : ZMod.castHom h12 (ZMod (p m)) =
            (ZMod.castHom h1 (ZMod (p m))).comp (ZMod.castHom h2 (ZMod (M k))) := by
          ext
          simp
        rw [← hφ_cast h12 y, hcomp, RingHom.comp_apply]
        change ZMod.castHom h1 (ZMod (p m)) (coord k y) = 0
        rw [hp0 k, map_zero]
      apply Subtype.ext
      funext n
      have hn_mem : n ∈ ⋃ m : ℕ, periodicPart x (p m) := hunion.symm ▸ mem_univ n
      rcases mem_iUnion.mp hn_mem with ⟨m, hm⟩
      have hy_cl : y ∈ Cl m 0 := hφ0 m ▸ hφ_mem m y
      have hval := hCl_per m 0 y hy_cl n hm
      have hzval : ((0 : ZMod (p m)).val : ℤ) = 0 := by
        have : NeZero (p m) := ⟨(hp.pos m).ne'⟩
        simp
      rw [hzval, sub_zero] at hval
      exact hval
    · rintro rfl; rfl
  exact ⟨p_X, hp_X_cont, hp_X_surj, hp_X_semi, hfib⟩

end UniversalOdometerFactor

/-! ### 4. Finite-to-One Factor Preservation for Universal Odometer Factors -/

section FiniteToOneFactor

private lemma universalOdometer_iterate_eq_add (n : ℕ) (g : universalOdometer) :
    universalOdometerAddOne^[n] g = g + universalOdometerAddOne^[n] 0 := by
  change (InvLimOdometer.addOne (fun k : ℕ ↦ k + 2))^[n] g =
    g + (InvLimOdometer.addOne (fun k : ℕ ↦ k + 2))^[n] 0
  rw [InvLimOdometer.iterate_apply, InvLimOdometer.iterate_apply, zero_add]

private lemma exists_cluster_shift_pair
    {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace Y] [T2Space Y]
    {T : Z → Z} {f : Y → Y} {p_Z : Z → universalOdometer}
    (hp_Z_cont : Continuous p_Z) (hp_Z_semi : Semiconj p_Z T universalOdometerAddOne)
    {π : Z → Y} (hπ_cont : Continuous π) (hπ_semi : Semiconj π T f)
    {u₁ u₂ : Z} (hπ_eq : π u₁ = π u₂) (h : universalOdometer) :
    ∃ v₁ v₂ : Z, π v₁ = π v₂ ∧ p_Z v₁ = p_Z u₁ + h ∧ p_Z v₂ = p_Z u₂ + h := by
  let φ : ℕ → universalOdometer := fun n ↦ universalOdometerAddOne^[n] 0
  have hdense : Dense (Set.range φ) :=
    InvLimOdometer.dense_forwardOrbit_zero (fun k : ℕ ↦ Nat.succ_pos (k + 1))
  let F : Filter ℕ := Filter.comap φ (𝓝 h)
  have hF_neBot : F.NeBot := by
    rw [Filter.comap_neBot_iff]
    intro U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hhV⟩
    rcases hdense.inter_open_nonempty V hVopen ⟨h, hhV⟩ with ⟨_, hVmem, n, rfl⟩
    exact ⟨n, hVU hVmem⟩
  let ψ : ℕ → Z × Z := fun n ↦ (T^[n] u₁, T^[n] u₂)
  have hmap_neBot : (Filter.map ψ F).NeBot := hF_neBot.map ψ
  obtain ⟨⟨v₁, v₂⟩, -, hcl⟩ := isCompact_univ.exists_clusterPt (f := Filter.map ψ F)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hp_tendsto : ∀ u : Z, Tendsto (fun n : ℕ ↦ p_Z (T^[n] u)) F (𝓝 (p_Z u + h)) := fun u ↦ by
    have hEq : (fun n : ℕ ↦ p_Z (T^[n] u)) = (fun g : universalOdometer ↦ p_Z u + g) ∘ φ := by
      funext n
      dsimp [φ]
      rw [hp_Z_semi.iterate_right n u, universalOdometer_iterate_eq_add]
    rw [hEq]
    exact ((continuous_const.add continuous_id).tendsto h).comp tendsto_comap
  have hv₁ : p_Z v₁ = p_Z u₁ + h := by
    have hcl1 : ClusterPt (p_Z v₁) (Filter.map (fun n : ℕ ↦ p_Z (T^[n] u₁)) F) := by
      have h1 := hcl.map (hp_Z_cont.comp continuous_fst).continuousAt tendsto_map
      rwa [Filter.map_map] at h1
    have hcl2 : ClusterPt (p_Z v₁) (𝓝 (p_Z u₁ + h)) := hcl1.mono (hp_tendsto u₁)
    exact eq_of_nhds_neBot hcl2
  have hv₂ : p_Z v₂ = p_Z u₂ + h := by
    have hcl1 : ClusterPt (p_Z v₂) (Filter.map (fun n : ℕ ↦ p_Z (T^[n] u₂)) F) := by
      have h1 := hcl.map (hp_Z_cont.comp continuous_snd).continuousAt tendsto_map
      rwa [Filter.map_map] at h1
    have hcl2 : ClusterPt (p_Z v₂) (𝓝 (p_Z u₂ + h)) := hcl1.mono (hp_tendsto u₂)
    exact eq_of_nhds_neBot hcl2
  have hπv : π v₁ = π v₂ := by
    let D : Set (Z × Z) := {q : Z × Z | π q.1 = π q.2}
    have hD_closed : IsClosed D :=
      isClosed_eq (hπ_cont.comp continuous_fst) (hπ_cont.comp continuous_snd)
    have hD_mem : D ∈ Filter.map ψ F := by
      rw [Filter.mem_map]
      refine Filter.Eventually.of_forall fun n ↦ ?_
      change π (T^[n] u₁) = π (T^[n] u₂)
      rw [hπ_semi.iterate_right n u₁, hπ_semi.iterate_right n u₂, hπ_eq]
    have hmem_cl : (v₁, v₂) ∈ closure D := by
      rw [mem_closure_iff_clusterPt]
      exact hcl.mono (Filter.le_principal_iff.mpr hD_mem)
    rwa [hD_closed.closure_eq] at hmem_cl
  exact ⟨v₁, v₂, hπv, hv₁, hv₂⟩

/-- If a compact Hausdorff dynamical system `(Z, T)` admits a continuous surjective factor map
`p_Z : Z → universalOdometer` with a singleton fiber `p_Z ⁻¹' {g₀} = {z₀}`, and `π : Z → Y` is a
continuous surjective finite-to-one factor map onto a compact Hausdorff system `(Y, f)`, then `p_Z`
descends through `π` to a continuous surjective factor map `p_Y : Y → universalOdometer` with
`p_Y ∘ π = p_Z` and singleton fiber `p_Y ⁻¹' {g₀} = {π z₀}`. -/
theorem exists_factor_universalOdometer_of_finiteToOne_factor
    {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace Y] [T2Space Y]
    {T : Z → Z} {f : Y → Y}
    {p_Z : Z → universalOdometer} (hp_Z_cont : Continuous p_Z) (hp_Z_surj : Surjective p_Z)
    (hp_Z_semi : Semiconj p_Z T universalOdometerAddOne)
    {g₀ : universalOdometer} {z₀ : Z} (hfib : p_Z ⁻¹' {g₀} = {z₀})
    {π : Z → Y} (hπ_cont : Continuous π) (hπ_surj : Surjective π)
    (hπ_semi : Semiconj π T f) (hπ_fin : ∀ y : Y, (π ⁻¹' {y}).Finite) :
    ∃ p_Y : Y → universalOdometer, Continuous p_Y ∧ Surjective p_Y ∧
      Semiconj p_Y f universalOdometerAddOne ∧ p_Y ∘ π = p_Z ∧
      p_Y ⁻¹' {g₀} = {π z₀} := by
  have hz₀_val : p_Z z₀ = g₀ := by
    have : z₀ ∈ p_Z ⁻¹' {g₀} := hfib.symm ▸ mem_singleton z₀
    exact mem_singleton_iff.mp this
  have hfib_eq : ∀ z : Z, p_Z z = g₀ → z = z₀ := fun z hz ↦
    mem_singleton_iff.mp (hfib ▸ (mem_preimage.mpr (mem_singleton_iff.mpr hz)))
  have hsub_mem : ∀ {h₁ h₂ : universalOdometer},
      (∃ u₁ : Z, π u₁ = π z₀ ∧ p_Z u₁ = g₀ + h₁) →
      (∃ u₂ : Z, π u₂ = π z₀ ∧ p_Z u₂ = g₀ + h₂) →
      ∃ v : Z, π v = π z₀ ∧ p_Z v = g₀ + (h₂ - h₁) := by
    rintro h₁ h₂ ⟨u₁, hπ1, hp1⟩ ⟨u₂, hπ2, hp2⟩
    obtain ⟨v₁, v₂, hπv, hpv1, hpv2⟩ := exists_cluster_shift_pair hp_Z_cont hp_Z_semi hπ_cont
      hπ_semi (hπ1.trans hπ2.symm) (-h₁)
    have hv₁_eq : v₁ = z₀ := hfib_eq v₁ (by rw [hpv1, hp1, add_assoc, add_neg_cancel, add_zero])
    refine ⟨v₂, hπv.symm.trans (hv₁_eq ▸ rfl), ?_⟩
    rw [hpv2, hp2, add_assoc, sub_eq_add_neg]
  let H₀ : AddSubgroup universalOdometer :=
    { carrier := {h : universalOdometer | ∃ z : Z, π z = π z₀ ∧ p_Z z = g₀ + h}
      zero_mem' := ⟨z₀, rfl, by rw [add_zero, hz₀_val]⟩
      neg_mem' := fun {h} hh ↦ by
        obtain ⟨v, hv1, hv2⟩ := hsub_mem hh ⟨z₀, rfl, by rw [add_zero, hz₀_val]⟩
        exact ⟨v, hv1, by rwa [zero_sub] at hv2⟩
      add_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ by
        obtain ⟨v₁, hv₁1, hv₁2⟩ := hsub_mem hh₁ ⟨z₀, rfl, by rw [add_zero, hz₀_val]⟩
        rw [zero_sub] at hv₁2
        obtain ⟨v₂, hv₂1, hv₂2⟩ := hsub_mem ⟨v₁, hv₁1, hv₁2⟩ hh₂
        exact ⟨v₂, hv₂1, by rw [hv₂2]; abel⟩ }
  have hH₀_fin : (H₀ : Set universalOdometer).Finite := by
    have hsub : (H₀ : Set universalOdometer) ⊆ (fun z : Z ↦ p_Z z - g₀) '' (π ⁻¹' {π z₀}) := by
      rintro h ⟨z, hπz, hpz⟩
      exact ⟨z, hπz, by dsimp only; rw [hpz]; abel⟩
    exact ((hπ_fin (π z₀)).image (fun z : Z ↦ p_Z z - g₀)).subset hsub
  have hH₀_bot : ∀ h ∈ H₀, h = 0 := by
    intro h hh
    have : Finite H₀ := hH₀_fin.to_subtype
    have hfin : IsOfFinAddOrder (⟨h, hh⟩ : H₀) := isOfFinAddOrder_of_finite (⟨h, hh⟩ : H₀)
    have hpos : 0 < addOrderOf (⟨h, hh⟩ : H₀) := hfin.addOrderOf_pos
    have hzero : addOrderOf (⟨h, hh⟩ : H₀) • (⟨h, hh⟩ : H₀) = 0 := addOrderOf_nsmul_eq_zero _
    have hzero' : addOrderOf (⟨h, hh⟩ : H₀) • h = 0 := congrArg Subtype.val hzero
    exact eq_zero_of_nsmul_eq_zero_universalOdometer hpos hzero'
  have hwell : ∀ z₁ z₂ : Z, π z₁ = π z₂ → p_Z z₁ = p_Z z₂ := by
    intro z₁ z₂ hπeq
    obtain ⟨v₁, v₂, hπv, hpv1, hpv2⟩ := exists_cluster_shift_pair hp_Z_cont hp_Z_semi hπ_cont
      hπ_semi hπeq (g₀ - p_Z z₁)
    have hv₁_eq : v₁ = z₀ := hfib_eq v₁ (by rw [hpv1, add_sub_cancel])
    have hmem : p_Z z₂ - p_Z z₁ ∈ H₀ :=
      ⟨v₂, hπv.symm.trans (hv₁_eq ▸ rfl), by rw [hpv2]; abel⟩
    exact (sub_eq_zero.mp (hH₀_bot _ hmem)).symm
  let p_Y : Y → universalOdometer := fun y ↦ p_Z (hπ_surj y).choose
  have hcomp : p_Y ∘ π = p_Z := by
    funext z
    exact hwell (hπ_surj (π z)).choose z (hπ_surj (π z)).choose_spec
  have hq : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
  have hp_Y_cont : Continuous p_Y := hq.continuous_iff.mpr (hcomp ▸ hp_Z_cont)
  have hp_Y_surj : Surjective p_Y := fun g ↦ by
    obtain ⟨z, rfl⟩ := hp_Z_surj g
    exact ⟨π z, congrFun hcomp z⟩
  have hp_Y_semi : Semiconj p_Y f universalOdometerAddOne := fun y ↦ by
    obtain ⟨z, rfl⟩ := hπ_surj y
    rw [← hπ_semi z]
    have h1 : p_Y (π (T z)) = p_Z (T z) := congrFun hcomp (T z)
    have h2 : p_Y (π z) = p_Z z := congrFun hcomp z
    rw [h1, h2]
    exact hp_Z_semi z
  have hp_Y_fib : p_Y ⁻¹' {g₀} = {π z₀} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := hπ_surj y
      have hz : p_Z z = g₀ := (congrFun hcomp z).symm.trans hy
      rw [hfib_eq z hz]
    · rintro rfl
      exact (congrFun hcomp z₀).trans hz₀_val
  exact ⟨p_Y, hp_Y_cont, hp_Y_surj, hp_Y_semi, hcomp, hp_Y_fib⟩

end FiniteToOneFactor

/-! ### 5. Sliding-Block Preservation of Regular Toeplitz Sequences -/

section SlidingBlockPreservation

/-- Every sliding-block image of a regular Toeplitz sequence is regular Toeplitz with the same
period structure. -/
theorem isRegularToeplitzSeq_of_slidingBlockCode {A B : Type*} {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hunion : ⋃ m : ℕ, periodicPart x (p m) = Set.univ)
    (hlim : Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1))
    (U : Finset ℤ) (f : (U → A) → B) :
    let y : ℤ → B := slidingBlockCode U f x
    (⋃ m : ℕ, periodicPart y (p m) = Set.univ) ∧
      Tendsto (fun m : ℕ ↦ periodicDensity y (p m)) atTop (𝓝 1) := by
  classical
  intro y
  have hQ_sub : ∀ (m : ℕ) (n : ℤ), (∀ u ∈ U, n + u ∈ periodicPart x (p m)) →
      n ∈ periodicPart y (p m) := by
    intro m n hn k
    change f (fun u : U ↦ x (n + k * (p m : ℤ) + u.1)) = f (fun u : U ↦ x (n + u.1))
    congr 1
    funext u
    rw [show n + k * (p m : ℤ) + u.1 = (n + u.1) + k * (p m : ℤ) by ring]
    exact hn u.1 u.2 k
  refine ⟨?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro n
    have hall : ∀ u : U, ∃ m : ℕ, n + u.1 ∈ periodicPart x (p m) := fun u ↦
      mem_iUnion.mp (hunion.symm ▸ mem_univ (n + u.1))
    choose g hg using hall
    let M : ℕ := U.attach.sup g
    refine mem_iUnion.mpr ⟨M, hQ_sub M n fun u hu ↦ ?_⟩
    have hle : g ⟨u, hu⟩ ≤ M := Finset.le_sup (f := g) (Finset.mem_attach U ⟨u, hu⟩)
    exact periodicPart_mono_dvd (hp.dvd_of_le hle) (hg ⟨u, hu⟩)
  · have hbound : ∀ m : ℕ, 1 - (U.card : ℝ) * (1 - periodicDensity x (p m)) ≤
        periodicDensity y (p m) := fun m ↦ by
      have hpm_pos : 0 < p m := hp.pos m
      have hpm_r : (0 : ℝ) < p m := Nat.cast_pos.mpr hpm_pos
      have hpmz : (0 : ℤ) < p m := Nat.cast_pos.mpr hpm_pos
      let badX : Finset ℕ := (Finset.range (p m)).filter fun r : ℕ ↦
        (r : ℤ) ∉ periodicPart x (p m)
      let badY : Finset ℕ := (Finset.range (p m)).filter fun r : ℕ ↦
        (r : ℤ) ∉ periodicPart y (p m)
      have hsub : badY ⊆ U.biUnion fun u ↦
          badX.image fun s : ℕ ↦ (((s : ℤ) - u) % (p m : ℤ)).toNat := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hnotall : ¬ ∀ u ∈ U, (r : ℤ) + u ∈ periodicPart x (p m) :=
          fun hall ↦ hr.2 (hQ_sub m (r : ℤ) hall)
        push Not at hnotall
        rcases hnotall with ⟨u, huU, hu_not⟩
        rw [Finset.mem_biUnion]
        refine ⟨u, huU, Finset.mem_image.mpr ?_⟩
        set s : ℕ := (((r : ℤ) + u) % (p m : ℤ)).toNat
        have hs_lt : s < p m := by
          have h1 := Int.emod_lt_of_pos ((r : ℤ) + u) hpmz
          have h2 := Int.emod_nonneg ((r : ℤ) + u) hpmz.ne'
          dsimp [s]; omega
        have hs_bad : s ∈ badX := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hs_lt, fun hs_per ↦
            hu_not ((periodicPart_sub_eq_of_mod_pos hpm_pos ((r : ℤ) + u)).mp hs_per)⟩
        refine ⟨s, hs_bad, ?_⟩
        have hs_cast : (s : ℤ) = ((r : ℤ) + u) % (p m : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ hpmz.ne')
        have hmod : ((s : ℤ) - u) % (p m : ℤ) = (r : ℤ) := by
          have h1 : ((s : ℤ) - u) % (p m : ℤ) = (r : ℤ) % (p m : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            refine Int.emod_eq_zero_of_dvd ⟨-(((r : ℤ) + u) / (p m : ℤ)), ?_⟩
            have hdiv := Int.emod_add_mul_ediv ((r : ℤ) + u) (p m : ℤ)
            rw [hs_cast]; linarith
          rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr.1)]
        rw [hmod]
        exact Int.toNat_natCast r
      have hcard_le : badY.card ≤ U.card * badX.card := by
        calc
          badY.card ≤ (U.biUnion fun u ↦
              badX.image fun s : ℕ ↦ (((s : ℤ) - u) % (p m : ℤ)).toNat).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ u ∈ U, (badX.image fun s : ℕ ↦ (((s : ℤ) - u) % (p m : ℤ)).toNat).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ U, badX.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ = U.card * badX.card := by simp
      have hbadX_eq : (badX.card : ℝ) / (p m : ℝ) = 1 - periodicDensity x (p m) := by
        dsimp [badX]
        rw [card_range_filter_not_eq_sub, sub_div, div_self hpm_r.ne', periodicDensity_def]
      have hbadY_eq : (badY.card : ℝ) / (p m : ℝ) = 1 - periodicDensity y (p m) := by
        dsimp [badY]
        rw [card_range_filter_not_eq_sub, sub_div, div_self hpm_r.ne', periodicDensity_def]
      have hdiv_le :
          (badY.card : ℝ) / (p m : ℝ) ≤ (U.card : ℝ) * ((badX.card : ℝ) / (p m : ℝ)) := by
        calc
          (badY.card : ℝ) / (p m : ℝ)
              ≤ ((U.card * badX.card : ℕ) : ℝ) / (p m : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hpm_r.le
          _ = (U.card : ℝ) * ((badX.card : ℝ) / (p m : ℝ)) := by push_cast; ring
      rw [hbadY_eq, hbadX_eq] at hdiv_le
      linarith
    have hlow : Tendsto (fun m : ℕ ↦ 1 - (U.card : ℝ) * (1 - periodicDensity x (p m)))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (U.card : ℝ) * (1 - periodicDensity x (p m)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_one_sub_periodicDensity hlim).const_mul (U.card : ℝ)
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      rw [sub_zero] at h1
      exact h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      hbound (fun m ↦ periodicDensity_le_one y (p m))

end SlidingBlockPreservation

end Dynamics

