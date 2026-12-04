module

public import PaperLib.Analysis.TranslationalTiling.Periodicity

/-!
# Symbolic Subshift Periodicity and Finite Local Complexity Gap Sequences

Under standard Lean axioms, symbolic dynamics and finite local complexity (FLC) gap-sequence
infrastructure for
one-dimensional translational tilings:

1. **Two-sided unique determination implies periodicity**: for any two-sided sequence `d : ℤ → α`
   taking values in a finite discrete space `α`, its shift orbit closure `orbitClosureSeq d` in
   `ℤ → α` satisfies forward and backward unique determination if and only if `d` is periodic.
2. **FLC gap-sequence bridge**: consecutive gaps `gapSeq s`, shift orbit closure
   `orbitClosureGapSeq s` in `ℤ → ℝ`, cumulative enumeration `cumulEnumOfGapSeq x` with
   `s̃ 0 = 0` and `s̃ (n + 1) = s̃ n + x n`, uniform positive FLC gap bounds, finite-window matching
   between `cumulEnumOfGapSeq x` and translated enumerations `s (· + k) - s k`, and reduction of
   `IsPeriodicSet S` to periodic gaps or two-sided unique determination on `orbitClosureGapSeq s`.
3. **Positive and negative witnesses**: nontrivial period-`2` binary shift, integer lattice `ℤ`,
   and single-defect counterexamples on `Bool` and `ℤ \ {0}` failing unique determination and
   periodicity.

## Main declarations

* `MeasureTheory.orbitClosureSeq`, `MeasureTheory.mem_orbitClosureSeq_iff`,
  `MeasureTheory.exists_window_backwardDetermination`,
  `MeasureTheory.exists_period_of_twoSidedDetermination`,
  `MeasureTheory.exists_period_iff_twoSidedDetermination`.
* `MeasureTheory.isPeriodicSet_of_periodic_gap_enumeration`, `MeasureTheory.gapSeq`,
  `MeasureTheory.orbitClosureGapSeq`, `MeasureTheory.cumulEnumOfGapSeq`,
  `MeasureTheory.exists_uniform_bounds_of_mem_orbitClosureGapSeq`,
  `MeasureTheory.exists_shift_window_eq_of_mem_orbitClosureGapSeq`,
  `MeasureTheory.isPeriodicSet_of_twoSidedDetermination_orbitClosureGapSeq`.
* `MeasureTheory.twoSidedDetermination_alternating_bool`,
  `MeasureTheory.isPeriodicSet_range_intCast_via_gapSeq`,
  `MeasureTheory.not_twoSidedDetermination_singleDefect_bool`,
  `MeasureTheory.not_twoSidedDetermination_orbitClosureGapSeq_int_sdiff_zero`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### 1. Orbit Closures of Two-Sided Sequences and Symbolic Periodicity -/

/-- The shift orbit closure of a two-sided sequence `d : ℤ → α` under the product topology on
`ℤ → α`. -/
def orbitClosureSeq {α : Type*} [TopologicalSpace α] (d : ℤ → α) : Set (ℤ → α) :=
  closure (Set.range fun n : ℤ ↦ fun k : ℤ ↦ d (n + k))

/-- Definitional equality for `MeasureTheory.orbitClosureSeq`. -/
theorem orbitClosureSeq_def {α : Type*} [TopologicalSpace α] (d : ℤ → α) :
    orbitClosureSeq d = closure (Set.range fun n : ℤ ↦ fun k : ℤ ↦ d (n + k)) := rfl

/-- The shift orbit closure `orbitClosureSeq d` is closed in `ℤ → α`. -/
theorem isClosed_orbitClosureSeq {α : Type*} [TopologicalSpace α] (d : ℤ → α) :
    IsClosed (orbitClosureSeq d) := isClosed_closure

/-- Every two-sided sequence `d` lies in its own shift orbit closure `orbitClosureSeq d`. -/
theorem self_mem_orbitClosureSeq {α : Type*} [TopologicalSpace α] (d : ℤ → α) :
    d ∈ orbitClosureSeq d :=
  subset_closure ⟨0, funext fun k ↦ by simp⟩

/-- Every integer shift `k ↦ d (m + k)` lies in `orbitClosureSeq d`. -/
theorem shift_self_mem_orbitClosureSeq {α : Type*} [TopologicalSpace α] (d : ℤ → α) (m : ℤ) :
    (fun k : ℤ ↦ d (m + k)) ∈ orbitClosureSeq d :=
  subset_closure ⟨m, rfl⟩

/-- `orbitClosureSeq d` is invariant under integer shifts `x ↦ (k ↦ x (m + k))`. -/
theorem shift_mem_orbitClosureSeq {α : Type*} [TopologicalSpace α] {d x : ℤ → α}
    (hx : x ∈ orbitClosureSeq d) (m : ℤ) :
    (fun k : ℤ ↦ x (m + k)) ∈ orbitClosureSeq d := by
  let σ : (ℤ → α) → (ℤ → α) := fun y k ↦ y (m + k)
  have hcont : Continuous σ := continuous_pi fun k ↦ continuous_apply (m + k)
  have hsub : σ '' Set.range (fun n : ℤ ↦ fun k : ℤ ↦ d (n + k)) ⊆
      Set.range (fun n : ℤ ↦ fun k : ℤ ↦ d (n + k)) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + m, funext fun k ↦ by simp [σ, add_assoc]⟩
  exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)

/-- Right-shift form of shift invariance: `x ∈ orbitClosureSeq d → (k ↦ x (k + m)) ∈ ...`. -/
theorem shift_right_mem_orbitClosureSeq {α : Type*} [TopologicalSpace α] {d x : ℤ → α}
    (hx : x ∈ orbitClosureSeq d) (m : ℤ) :
    (fun k : ℤ ↦ x (k + m)) ∈ orbitClosureSeq d := by
  simpa only [add_comm] using shift_mem_orbitClosureSeq hx m

/-- When `α` is finite, `orbitClosureSeq d` is compact in `ℤ → α`. -/
theorem isCompact_orbitClosureSeq {α : Type*} [TopologicalSpace α] [Finite α] (d : ℤ → α) :
    IsCompact (orbitClosureSeq d) :=
  (isClosed_orbitClosureSeq d).isCompact

/-- Characterization of `orbitClosureSeq d` in a discrete space: `x ∈ orbitClosureSeq d` iff
every finite window `F : Finset ℤ` of `x` appears as a translate of `d`. -/
@[simp, grind =]
theorem mem_orbitClosureSeq_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {d x : ℤ → α} :
    x ∈ orbitClosureSeq d ↔ ∀ F : Finset ℤ, ∃ k : ℤ, ∀ n ∈ F, x n = d (k + n) := by
  constructor
  · intro hx F
    let U : Set (ℤ → α) := ⋂ n ∈ F, (fun y : ℤ → α ↦ y n) ⁻¹' {x n}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun n _ ↦ (isOpen_discrete {x n}).preimage (continuous_apply n)
    have hxU : x ∈ U := Set.mem_iInter₂.mpr fun n _ ↦ rfl
    obtain ⟨_, hkU, k, rfl⟩ := mem_closure_iff.mp hx U hU_open hxU
    exact ⟨k, fun n hn ↦ (Set.mem_iInter₂.mp hkU n hn).symm⟩
  · intro hF
    rw [orbitClosureSeq_def, mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI_fin, t, ht_nhds, hI_sub⟩ := hU
    obtain ⟨k, hk⟩ := hF hI_fin.toFinset
    refine ⟨fun n ↦ d (k + n), hI_sub fun i hi ↦ ?_, ⟨k, rfl⟩⟩
    rw [← hk i (hI_fin.mem_toFinset.mpr hi)]
    exact mem_of_mem_nhds (ht_nhds i)

/-- Symmetric-window extraction: if `x ∈ orbitClosureSeq d` in a discrete space, then for every
`N : ℕ` there exists `k : ℤ` such that `x` agrees with `n ↦ d (k + n)` on `[-N, N]`. -/
theorem exists_shift_eq_on_abs_le_of_mem_orbitClosureSeq {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {d x : ℤ → α} (hx : x ∈ orbitClosureSeq d) (N : ℕ) :
    ∃ k : ℤ, ∀ n : ℤ, |n| ≤ (N : ℤ) → x n = d (k + n) := by
  obtain ⟨k, hk⟩ := mem_orbitClosureSeq_iff.mp hx (Finset.Icc (-(N : ℤ)) (N : ℤ))
  exact ⟨k, fun n hn ↦ hk n (Finset.mem_Icc.mpr (abs_le.mp hn))⟩

/-- Every coordinate value of `x ∈ orbitClosureSeq d` belongs to `Set.range d`. -/
theorem mem_range_of_mem_orbitClosureSeq {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {d x : ℤ → α} (hx : x ∈ orbitClosureSeq d) (n : ℤ) : x n ∈ Set.range d := by
  obtain ⟨k, hk⟩ := mem_orbitClosureSeq_iff.mp hx {n}
  exact ⟨k + n, (hk n (Finset.mem_singleton_self n)).symm⟩

/-- **Compactness window for backward determination.** Over a finite discrete alphabet `α`, if
backward unique determination holds on `orbitClosureSeq d`, then there is a finite horizon `L : ℕ`
such that agreement on `[0, L)` forces agreement at `-1`. -/
theorem exists_window_backwardDetermination {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Finite α] {d : ℤ → α}
    (hbwd : ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) :
    ∃ L : ℕ, ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ k : ℕ, k < L → x (k : ℤ) = y (k : ℤ)) → x (-1) = y (-1) := by
  by_contra! h
  choose xseq hxseq yseq hyseq hagree hne using h
  let u : ℕ → (ℤ → α) × (ℤ → α) := fun L ↦ (xseq L, yseq L)
  have hcomp : IsCompact (orbitClosureSeq d ×ˢ orbitClosureSeq d) :=
    (isCompact_orbitClosureSeq d).prod (isCompact_orbitClosureSeq d)
  have hu_mem : ∀ᶠ L in atTop, u L ∈ orbitClosureSeq d ×ˢ orbitClosureSeq d :=
    Eventually.of_forall fun L ↦ ⟨hxseq L, hyseq L⟩
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hcl⟩ :=
    hcomp.exists_mapClusterPt (f := atTop) (u := u) (Filter.tendsto_principal.mpr hu_mem)
  have hfreq (m : ℤ) (N : ℕ) : ∃ L ≥ N, xseq L m = x₀ m ∧ yseq L m = y₀ m := by
    let ev : (ℤ → α) × (ℤ → α) → α × α := fun p ↦ (p.1 m, p.2 m)
    have hcont : Continuous ev :=
      (continuous_apply m).comp continuous_fst |>.prodMk ((continuous_apply m).comp continuous_snd)
    have hpre : ev ⁻¹' {(x₀ m, y₀ m)} ∈ 𝓝 (x₀, y₀) :=
      (isOpen_discrete {(x₀ m, y₀ m)}).preimage hcont |>.mem_nhds rfl
    have hfr : ∃ᶠ L in atTop, u L ∈ ev ⁻¹' {(x₀ m, y₀ m)} :=
      (mapClusterPt_iff_frequently.mp hcl) _ hpre
    obtain ⟨L, hLN, hLeq⟩ := Filter.frequently_atTop.mp hfr N
    exact ⟨L, hLN, Prod.mk.inj hLeq⟩
  have hnonneg : ∀ n : ℤ, 0 ≤ n → x₀ n = y₀ n := by
    intro n hn
    obtain ⟨L, hL, hxL, hyL⟩ := hfreq n (n.toNat + 1)
    have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    have heq := hagree L n.toNat (by omega)
    rw [hkn, hxL, hyL] at heq
    exact heq
  obtain ⟨L, -, hxL, hyL⟩ := hfreq (-1) 0
  exact hne L (by rw [hxL, hyL, hbwd x₀ hx₀ y₀ hy₀ hnonneg (-1)])

private lemma eq_of_lt_zero_of_window {α : Type*} [TopologicalSpace α] {d : ℤ → α} {L : ℕ}
    (hL : ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ k : ℕ, k < L → x (k : ℤ) = y (k : ℤ)) → x (-1) = y (-1))
    {x y : ℤ → α} (hx : x ∈ orbitClosureSeq d) (hy : y ∈ orbitClosureSeq d)
    (hinit : ∀ k : ℕ, k < L → x (k : ℤ) = y (k : ℤ)) :
    ∀ n : ℤ, n < 0 → x n = y n := by
  have hind : ∀ m : ℕ, ∀ n : ℤ, -(m : ℤ) ≤ n → n < (L : ℤ) → x n = y n := by
    intro m
    induction m with
    | zero =>
      intro n hn0 hnL
      have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
      simpa [hkn] using hinit n.toNat (by omega)
    | succ m ih =>
      have hstep : x (-((m + 1 : ℕ) : ℤ)) = y (-((m + 1 : ℕ) : ℤ)) := by
        have h := hL (fun k ↦ x (-(m : ℤ) + k)) (shift_mem_orbitClosureSeq hx (-(m : ℤ)))
          (fun k ↦ y (-(m : ℤ) + k)) (shift_mem_orbitClosureSeq hy (-(m : ℤ)))
          (fun k hk ↦ ih (-(m : ℤ) + (k : ℤ)) (by omega) (by omega))
        simpa [show -(m : ℤ) + (-1) = -((m + 1 : ℕ) : ℤ) by omega] using h
      intro n hlo hhi
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · exact hstep
      · exact ih n (by omega) hhi
  intro n hn
  exact hind (-n).toNat n (by omega) (by omega)

/-- **Two-sided unique determination implies periodicity.** If `d : ℤ → α` takes values in a
finite discrete space `α` and `orbitClosureSeq d` satisfies both forward and backward unique
determination, then `d` is periodic with some period `p > 0`. -/
theorem exists_period_of_twoSidedDetermination {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [Finite α] {d : ℤ → α}
    (hfwd : ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, n < 0 → x n = y n) → ∀ n : ℤ, x n = y n)
    (hbwd : ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) :
    ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, d (n + (p : ℤ)) = d n := by
  obtain ⟨L, hL⟩ := exists_window_backwardDetermination hbwd
  let block : ℕ → (Fin L → α) := fun k j ↦ d ((k : ℤ) + (j.1 : ℤ))
  obtain ⟨a, b, hab, hblk⟩ := Finite.exists_ne_map_eq_of_infinite block
  have hpair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ block k₁ = block k₂ := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hblk⟩
    · exact ⟨b, a, hgt, hblk.symm⟩
  obtain ⟨k₁, k₂, hlt, heq_blk⟩ := hpair
  have hneg : ∀ n : ℤ, n < 0 → d ((k₁ : ℤ) + n) = d ((k₂ : ℤ) + n) :=
    eq_of_lt_zero_of_window hL
      (shift_self_mem_orbitClosureSeq d (k₁ : ℤ)) (shift_self_mem_orbitClosureSeq d (k₂ : ℤ))
      (fun j hj ↦ congrFun heq_blk ⟨j, hj⟩)
  have hall : ∀ n : ℤ, d ((k₁ : ℤ) + n) = d ((k₂ : ℤ) + n) :=
    hfwd _ (shift_self_mem_orbitClosureSeq d (k₁ : ℤ))
      _ (shift_self_mem_orbitClosureSeq d (k₂ : ℤ)) hneg
  refine ⟨k₂ - k₁, Nat.sub_pos_of_lt hlt, fun m ↦ ?_⟩
  have hm := hall (m - (k₁ : ℤ))
  have h1 : (k₁ : ℤ) + (m - (k₁ : ℤ)) = m := by ring
  have h2 : (k₂ : ℤ) + (m - (k₁ : ℤ)) = m + ((k₂ - k₁ : ℕ) : ℤ) := by omega
  rw [h1, h2] at hm
  exact hm.symm

private lemma periodic_add_mul {α : Type*} {d : ℤ → α} {p : ℕ}
    (hper : ∀ n : ℤ, d (n + (p : ℤ)) = d n) (n q : ℤ) :
    d (n + q * (p : ℤ)) = d n := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (p : ℤ) = (n + (k : ℤ) * (p : ℤ)) + (p : ℤ) by ring, hper, ih]
  | pred k ih =>
    have hstep := hper (n + (-(k : ℤ) - 1) * (p : ℤ))
    rw [show n + (-(k : ℤ) - 1) * (p : ℤ) + (p : ℤ) = n + (-(k : ℤ)) * (p : ℤ) by ring] at hstep
    exact hstep.symm.trans ih

/-- **Exact characterization of periodicity via two-sided unique determination.** Over a finite
discrete space `α`, a two-sided sequence `d : ℤ → α` is periodic iff `orbitClosureSeq d` satisfies
both forward and backward unique determination. -/
theorem exists_period_iff_twoSidedDetermination {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [Finite α] {d : ℤ → α} :
    (∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, d (n + (p : ℤ)) = d n) ↔
      (∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
        (∀ n : ℤ, n < 0 → x n = y n) → ∀ n : ℤ, x n = y n) ∧
      (∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
        (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) := by
  refine ⟨?_, fun ⟨hfwd, hbwd⟩ ↦ exists_period_of_twoSidedDetermination hfwd hbwd⟩
  rintro ⟨p, hp, hper⟩
  have hper_cl : ∀ x ∈ orbitClosureSeq d, ∀ n : ℤ, x (n + (p : ℤ)) = x n := by
    intro x hx n
    obtain ⟨k, hk⟩ := mem_orbitClosureSeq_iff.mp hx {n, n + (p : ℤ)}
    rw [hk (n + (p : ℤ)) (by simp), hk n (by simp), ← add_assoc, hper]
  refine ⟨fun x hx y hy hlt n ↦ ?_, fun x hx y hy hge n ↦ ?_⟩
  · have hq : n + (-|n| - 1) * (p : ℤ) < 0 := by
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
      nlinarith [le_abs_self n, abs_nonneg n]
    rw [← periodic_add_mul (hper_cl x hx) n (-|n| - 1),
      ← periodic_add_mul (hper_cl y hy) n (-|n| - 1), hlt _ hq]
  · have hq : 0 ≤ n + (|n| + 1) * (p : ℤ) := by
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
      nlinarith [neg_abs_le n, abs_nonneg n]
    rw [← periodic_add_mul (hper_cl x hx) n (|n| + 1),
      ← periodic_add_mul (hper_cl y hy) n (|n| + 1), hge _ hq]

/-! ### 2. Bridge to Finite Local Complexity Sets on `ℝ` -/

/-- If `s : ℤ → ℝ` is a strictly increasing enumeration of `S` whose consecutive gaps are
`p`-periodic (`p > 0`), then `S` is periodic with period `s p - s 0 > 0`. -/
theorem isPeriodicSet_of_periodic_gap_enumeration {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hper : ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, s (n + (p : ℤ) + 1) - s (n + (p : ℤ)) = s (n + 1) - s n) :
    IsPeriodicSet S := by
  classical
  obtain ⟨p, hp, hgap⟩ := hper
  set a : ℝ := s (p : ℤ) - s 0
  have ha : 0 < a := sub_pos.mpr (hs_mono (by omega : (0 : ℤ) < (p : ℤ)))
  have hshift (n : ℤ) : s (n + (p : ℤ)) - s n = a := by
    induction n using Int.induction_on with
    | zero => simp [a]
    | succ k ih =>
      have h1 := hgap (k : ℤ)
      rw [show (k : ℤ) + 1 + (p : ℤ) = (k : ℤ) + (p : ℤ) + 1 by ring]; linarith
    | pred k ih =>
      have h1 := hgap (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + (p : ℤ) + 1 = -(k : ℤ) + (p : ℤ) by ring,
        show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h1
      linarith
  have hmul (k r : ℤ) : s (k * (p : ℤ) + r) = a * (k : ℝ) + s r := by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have h1 := hshift ((m : ℤ) * (p : ℤ) + r)
      rw [show ((m : ℤ) + 1) * (p : ℤ) + r = (m : ℤ) * (p : ℤ) + r + (p : ℤ) by ring]
      push_cast at ih ⊢; linarith
    | pred m ih =>
      have h1 := hshift ((-(m : ℤ) - 1) * (p : ℤ) + r)
      rw [show (-(m : ℤ) - 1) * (p : ℤ) + r + (p : ℤ) = (-(m : ℤ)) * (p : ℤ) + r by ring] at h1
      push_cast at ih ⊢; linarith
  refine ⟨a, ha, (Finset.range p).image (fun j : ℕ ↦ s (j : ℤ)), Set.ext fun x ↦ ?_⟩
  simp only [← hs_range, Set.mem_range, mem_ofPred_eq, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    have hpz : (0 : ℤ) < (p : ℤ) := by omega
    set r : ℕ := (n % (p : ℤ)).toNat
    have hr_eq : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hpz.ne')
    have hr_lt : r < p := by exact_mod_cast hr_eq.trans_lt (Int.emod_lt_of_pos n hpz)
    have hn_eq : n = (n / (p : ℤ)) * (p : ℤ) + (r : ℤ) := by
      rw [hr_eq, mul_comm]; exact (Int.mul_ediv_add_emod n (p : ℤ)).symm
    exact ⟨n / (p : ℤ), s (r : ℤ), ⟨r, hr_lt, rfl⟩, by conv_lhs => rw [hn_eq, hmul]⟩
  · rintro ⟨k, _, ⟨j, -, rfl⟩, rfl⟩
    exact ⟨k * (p : ℤ) + (j : ℤ), hmul k (j : ℤ)⟩

/-- The consecutive-gap sequence `n ↦ s (n + 1) - s n` of an enumeration `s : ℤ → ℝ`. -/
def gapSeq (s : ℤ → ℝ) : ℤ → ℝ := fun n ↦ s (n + 1) - s n

/-- Definitional equality for `MeasureTheory.gapSeq`. -/
theorem gapSeq_def (s : ℤ → ℝ) : gapSeq s = fun n ↦ s (n + 1) - s n := rfl

@[simp, grind =]
theorem gapSeq_apply (s : ℤ → ℝ) (n : ℤ) : gapSeq s n = s (n + 1) - s n := rfl

/-- The shift orbit closure in `ℤ → ℝ` of the consecutive-gap sequence `gapSeq s`. -/
def orbitClosureGapSeq (s : ℤ → ℝ) : Set (ℤ → ℝ) := orbitClosureSeq (gapSeq s)

/-- Definitional equality for `MeasureTheory.orbitClosureGapSeq`. -/
theorem orbitClosureGapSeq_def (s : ℤ → ℝ) : orbitClosureGapSeq s = orbitClosureSeq (gapSeq s) :=
  rfl

/-- `orbitClosureGapSeq s` is closed in `ℤ → ℝ`. -/
theorem isClosed_orbitClosureGapSeq (s : ℤ → ℝ) : IsClosed (orbitClosureGapSeq s) :=
  isClosed_orbitClosureSeq (gapSeq s)

/-- `gapSeq s` belongs to `orbitClosureGapSeq s`. -/
theorem self_mem_orbitClosureGapSeq (s : ℤ → ℝ) : gapSeq s ∈ orbitClosureGapSeq s :=
  self_mem_orbitClosureSeq (gapSeq s)

/-- `orbitClosureGapSeq s` is invariant under integer shifts. -/
theorem shift_mem_orbitClosureGapSeq {s x : ℤ → ℝ} (hx : x ∈ orbitClosureGapSeq s) (m : ℤ) :
    (fun k : ℤ ↦ x (m + k)) ∈ orbitClosureGapSeq s :=
  shift_mem_orbitClosureSeq hx m

/-- When `gapSeq s` takes only finitely many values, every `x ∈ orbitClosureGapSeq s` takes
values in `Set.range (gapSeq s)`. -/
theorem mem_range_gapSeq_of_mem_orbitClosureGapSeq {s x : ℤ → ℝ}
    (hs_fin : (Set.range (gapSeq s)).Finite) (hx : x ∈ orbitClosureGapSeq s) (n : ℤ) :
    x n ∈ Set.range (gapSeq s) := by
  have hclosed : IsClosed {y : ℤ → ℝ | y n ∈ Set.range (gapSeq s)} :=
    hs_fin.isClosed.preimage (continuous_apply n)
  have hsub : Set.range (fun m : ℤ ↦ fun k : ℤ ↦ gapSeq s (m + k)) ⊆
      {y : ℤ → ℝ | y n ∈ Set.range (gapSeq s)} := by
    rintro _ ⟨m, rfl⟩; exact ⟨m + n, rfl⟩
  exact closure_minimal hsub hclosed hx

/-- When `gapSeq s` takes only finitely many values, `orbitClosureGapSeq s` is compact in
`ℤ → ℝ`. -/
theorem isCompact_orbitClosureGapSeq {s : ℤ → ℝ} (hs_fin : (Set.range (gapSeq s)).Finite) :
    IsCompact (orbitClosureGapSeq s) :=
  (isCompact_univ_pi fun _ : ℤ ↦ hs_fin.isCompact).of_isClosed_subset
    (isClosed_orbitClosureGapSeq s)
    fun _ hx n _ ↦ mem_range_gapSeq_of_mem_orbitClosureGapSeq hs_fin hx n

private lemma lift_orbitClosureGapSeq {s x : ℤ → ℝ} (hs_fin : (Set.range (gapSeq s)).Finite)
    (hx : x ∈ orbitClosureGapSeq s) :
    let G := Set.range (gapSeq s)
    let dG : ℤ → ↥G := fun n ↦ ⟨gapSeq s n, ⟨n, rfl⟩⟩
    let xG : ℤ → ↥G := fun n ↦ ⟨x n, mem_range_gapSeq_of_mem_orbitClosureGapSeq hs_fin hx n⟩
    xG ∈ orbitClosureSeq dG := by
  intro G dG xG
  have : Finite ↥G := hs_fin.to_subtype
  have : DiscreteTopology ↥G := Finite.instDiscreteTopology
  rw [mem_orbitClosureSeq_iff]
  intro F
  have hopen_pt (g : ↥G) : ∃ U : Set ℝ, IsOpen U ∧ (g : ℝ) ∈ U ∧ U ∩ G = {(g : ℝ)} := by
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({g} : Set ↥G))
    refine ⟨U, hU_open, ?_, Set.ext fun r ↦ ?_⟩
    · have : g ∈ (Subtype.val : ↥G → ℝ) ⁻¹' U := by rw [hU_eq]; rfl
      exact this
    · constructor
      · rintro ⟨hrU, hrG⟩
        have : (⟨r, hrG⟩ : ↥G) ∈ (Subtype.val : ↥G → ℝ) ⁻¹' U := hrU
        rw [hU_eq, Set.mem_singleton_iff] at this
        exact congrArg Subtype.val this
      · rintro rfl
        have : g ∈ (Subtype.val : ↥G → ℝ) ⁻¹' U := by rw [hU_eq]; rfl
        exact ⟨this, g.2⟩
  choose U hU_open hU_mem hU_inter using hopen_pt
  let W : Set (ℤ → ℝ) := ⋂ n ∈ F, (fun y : ℤ → ℝ ↦ y n) ⁻¹' U (xG n)
  have hW_open : IsOpen W :=
    isOpen_biInter_finset fun n _ ↦ (hU_open (xG n)).preimage (continuous_apply n)
  have hxW : x ∈ W := Set.mem_iInter₂.mpr fun n _ ↦ hU_mem (xG n)
  obtain ⟨_, hkW, k, rfl⟩ := mem_closure_iff.mp hx W hW_open hxW
  refine ⟨k, fun n hn ↦ Subtype.ext ?_⟩
  have hmem : gapSeq s (k + n) ∈ U (xG n) ∩ G :=
    ⟨Set.mem_iInter₂.mp hkW n hn, ⟨k + n, rfl⟩⟩
  rw [hU_inter (xG n), Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- Finite-window characterization of `orbitClosureGapSeq s` when `gapSeq s` has finite range. -/
theorem mem_orbitClosureGapSeq_iff_forall_finset {s x : ℤ → ℝ}
    (hs_fin : (Set.range (gapSeq s)).Finite) :
    x ∈ orbitClosureGapSeq s ↔ ∀ F : Finset ℤ, ∃ k : ℤ, ∀ n ∈ F, x n = gapSeq s (k + n) := by
  constructor
  · intro hx F
    have : Finite ↥(Set.range (gapSeq s)) := hs_fin.to_subtype
    have : DiscreteTopology ↥(Set.range (gapSeq s)) := Finite.instDiscreteTopology
    obtain ⟨k, hk⟩ := mem_orbitClosureSeq_iff.mp (lift_orbitClosureGapSeq hs_fin hx) F
    exact ⟨k, fun n hn ↦ congrArg Subtype.val (hk n hn)⟩
  · intro hF
    rw [orbitClosureGapSeq_def, orbitClosureSeq_def, mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI_fin, t, ht_nhds, hI_sub⟩ := hU
    obtain ⟨k, hk⟩ := hF hI_fin.toFinset
    refine ⟨fun n ↦ gapSeq s (k + n), hI_sub fun i hi ↦ ?_, ⟨k, rfl⟩⟩
    rw [← hk i (hI_fin.mem_toFinset.mpr hi)]
    exact mem_of_mem_nhds (ht_nhds i)

/-- **Uniform FLC bounds on the orbit closure.** If `s : ℤ → ℝ` is strictly increasing with
finitely many gap values, then there exist `0 < δ₀ ≤ L` such that `δ₀ ≤ x n ≤ L` for all
`x ∈ orbitClosureGapSeq s` and `n : ℤ`. -/
theorem exists_uniform_bounds_of_mem_orbitClosureGapSeq {s : ℤ → ℝ} (hs_mono : StrictMono s)
    (hs_fin : (Set.range (gapSeq s)).Finite) :
    ∃ δ₀ L : ℝ, 0 < δ₀ ∧ δ₀ ≤ L ∧
      ∀ x ∈ orbitClosureGapSeq s, ∀ n : ℤ, δ₀ ≤ x n ∧ x n ≤ L := by
  set G : Finset ℝ := hs_fin.toFinset
  have hG_ne : G.Nonempty := ⟨gapSeq s 0, hs_fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  set δ₀ : ℝ := G.min' hG_ne
  set L : ℝ := G.max' hG_ne
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨n, hn⟩ := hs_fin.mem_toFinset.mp (Finset.min'_mem G hG_ne)
    dsimp only [δ₀]; rw [← hn, gapSeq_apply]; exact sub_pos.mpr (hs_mono (lt_add_one n))
  refine ⟨δ₀, L, hδ₀_pos, Finset.min'_le G L (Finset.max'_mem G hG_ne), fun x hx n ↦ ?_⟩
  have hmem : x n ∈ G :=
    hs_fin.mem_toFinset.mpr (mem_range_gapSeq_of_mem_orbitClosureGapSeq hs_fin hx n)
  exact ⟨Finset.min'_le G _ hmem, Finset.le_max' G _ hmem⟩

/-- Cumulative enumeration `s̃ : ℤ → G` reconstructed from a two-sided gap sequence `x : ℤ → G`,
normalized by `s̃ 0 = 0` and `s̃ (n + 1) = s̃ n + x n`. -/
def cumulEnumOfGapSeq {G : Type*} [AddCommGroup G] (x : ℤ → G) : ℤ → G
  | Int.ofNat n => ∑ k ∈ Finset.range n, x (k : ℤ)
  | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), x (-((k + 1 : ℕ) : ℤ))

@[simp, grind =]
theorem cumulEnumOfGapSeq_zero {G : Type*} [AddCommGroup G] (x : ℤ → G) :
    cumulEnumOfGapSeq x 0 = 0 := by
  simp [cumulEnumOfGapSeq]

@[simp]
theorem cumulEnumOfGapSeq_add_one {G : Type*} [AddCommGroup G] (x : ℤ → G) (n : ℤ) :
    cumulEnumOfGapSeq x (n + 1) = cumulEnumOfGapSeq x n + x n := by
  cases n with
  | ofNat m =>
    change (∑ k ∈ Finset.range (m + 1), x (k : ℤ)) = (∑ k ∈ Finset.range m, x (k : ℤ)) + x (m : ℤ)
    rw [Finset.sum_range_succ]
  | negSucc m =>
    cases m with
    | zero =>
      change (0 : G) = -(∑ k ∈ Finset.range 1, x (-((k + 1 : ℕ) : ℤ))) + x (-1)
      simp
    | succ m =>
      change -(∑ k ∈ Finset.range (m + 1), x (-((k + 1 : ℕ) : ℤ))) =
        -(∑ k ∈ Finset.range (m + 2), x (-((k + 1 : ℕ) : ℤ))) + x (-((m + 2 : ℕ) : ℤ))
      conv_rhs => rw [Finset.sum_range_succ]
      rw [neg_add, neg_add_cancel_right]

/-- Backward one-step recurrence `s̃ (n - 1) = s̃ n - x (n - 1)` for `cumulEnumOfGapSeq`. -/
theorem cumulEnumOfGapSeq_sub_one {G : Type*} [AddCommGroup G] (x : ℤ → G) (n : ℤ) :
    cumulEnumOfGapSeq x (n - 1) = cumulEnumOfGapSeq x n - x (n - 1) := by
  have h := cumulEnumOfGapSeq_add_one x (n - 1)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

@[simp]
theorem gapSeq_cumulEnumOfGapSeq (x : ℤ → ℝ) : gapSeq (cumulEnumOfGapSeq x) = x := by
  ext n; simp [gapSeq_apply, cumulEnumOfGapSeq_add_one]

/-- Reconstructing from `gapSeq s` recovers `n ↦ s n - s 0`. -/
theorem cumulEnumOfGapSeq_gapSeq (s : ℤ → ℝ) (n : ℤ) :
    cumulEnumOfGapSeq (gapSeq s) n = s n - s 0 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [cumulEnumOfGapSeq_add_one, ih, gapSeq_apply]; ring
  | pred k ih =>
    rw [cumulEnumOfGapSeq_sub_one, ih, gapSeq_apply, sub_add_cancel]; ring

/-- Every strictly positive gap sequence produces a strictly increasing cumulative enumeration. -/
theorem strictMono_cumulEnumOfGapSeq {x : ℤ → ℝ} (hpos : ∀ n : ℤ, 0 < x n) :
    StrictMono (cumulEnumOfGapSeq x) :=
  strictMono_int_of_lt_succ fun n ↦ by rw [cumulEnumOfGapSeq_add_one]; linarith [hpos n]

/-- If `x` matches the `k`-shifted gap sequence `n ↦ gapSeq s (n + k)` on `[-N, N]`, then
`cumulEnumOfGapSeq x` matches `n ↦ s (n + k) - s k` on `[-N, N]`. -/
theorem cumulEnumOfGapSeq_eq_shift_sub_of_eq_on_abs_le {s x : ℤ → ℝ} {k : ℤ} {N : ℕ}
    (hmatch : ∀ n : ℤ, |n| ≤ (N : ℤ) → x n = gapSeq s (n + k)) :
    ∀ n : ℤ, |n| ≤ (N : ℤ) → cumulEnumOfGapSeq x n = s (n + k) - s k := by
  have hpos : ∀ m : ℕ, m ≤ N → cumulEnumOfGapSeq x (m : ℤ) = s ((m : ℤ) + k) - s k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Nat.cast_succ, cumulEnumOfGapSeq_add_one, ih (by omega),
        hmatch (m : ℤ) (by rw [abs_of_nonneg (by omega)]; omega), gapSeq_apply]
      rw [show (m : ℤ) + k + 1 = (m : ℤ) + 1 + k by ring]; ring
  have hneg : ∀ m : ℕ, m ≤ N → cumulEnumOfGapSeq x (-(m : ℤ)) = s (-(m : ℤ) + k) - s k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep := cumulEnumOfGapSeq_sub_one x (-(m : ℤ))
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega] at hstep
      rw [hstep, ih (by omega),
        hmatch (-((m + 1 : ℕ) : ℤ)) (by rw [abs_neg, abs_of_nonneg (by omega)]; omega),
        gapSeq_apply]
      rw [show -((m + 1 : ℕ) : ℤ) + k + 1 = -(m : ℤ) + k by omega]; ring
  intro n hn
  rcases le_or_gt 0 n with hge | hlt
  · have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hge
    rw [← hkn]; exact hpos n.toNat (by rw [abs_of_nonneg hge] at hn; omega)
  · have hkn : -((-n).toNat : ℤ) = n := by omega
    rw [← hkn]; exact hneg (-n).toNat (by rw [abs_of_neg hlt] at hn; omega)

/-- **Finite-window sequential extraction.** For every `x ∈ orbitClosureGapSeq s` (with finitely
many gaps), every symmetric window `[-N, N]` of `x` equals a window of `n ↦ gapSeq s (n + k)` for
some `k : ℤ`, and simultaneously `cumulEnumOfGapSeq x` equals `n ↦ s (n + k) - s k` on
`[-N, N]`. -/
theorem exists_shift_window_eq_of_mem_orbitClosureGapSeq {s x : ℤ → ℝ}
    (hs_fin : (Set.range (gapSeq s)).Finite) (hx : x ∈ orbitClosureGapSeq s) (N : ℕ) :
    ∃ k : ℤ, (∀ n : ℤ, |n| ≤ (N : ℤ) → x n = gapSeq s (n + k)) ∧
      (∀ n : ℤ, |n| ≤ (N : ℤ) → cumulEnumOfGapSeq x n = s (n + k) - s k) := by
  obtain ⟨k, hk⟩ :=
    (mem_orbitClosureGapSeq_iff_forall_finset hs_fin).mp hx (Finset.Icc (-(N : ℤ)) (N : ℤ))
  have hmatch : ∀ n : ℤ, |n| ≤ (N : ℤ) → x n = gapSeq s (n + k) := fun n hn ↦ by
    rw [add_comm]; exact hk n (Finset.mem_Icc.mpr (abs_le.mp hn))
  exact ⟨k, hmatch, cumulEnumOfGapSeq_eq_shift_sub_of_eq_on_abs_le hmatch⟩

/-- Every element `x ∈ orbitClosureGapSeq s` of an FLC enumeration induces an FLC set
`Set.range (cumulEnumOfGapSeq x)`. -/
theorem hasFiniteLocalComplexity_range_cumulEnumOfGapSeq {s x : ℤ → ℝ} (hs_mono : StrictMono s)
    (hs_fin : (Set.range (gapSeq s)).Finite) (hx : x ∈ orbitClosureGapSeq s) :
    HasFiniteLocalComplexity (Set.range (cumulEnumOfGapSeq x)) := by
  obtain ⟨δ₀, _, hδ₀, -, hbd⟩ := exists_uniform_bounds_of_mem_orbitClosureGapSeq hs_mono hs_fin
  refine ⟨cumulEnumOfGapSeq x,
    strictMono_cumulEnumOfGapSeq fun n ↦ hδ₀.trans_le (hbd x hx n).1, rfl, ?_⟩
  have hsub : Set.range (fun n : ℤ ↦ cumulEnumOfGapSeq x (n + 1) - cumulEnumOfGapSeq x n) ⊆
      Set.range (gapSeq s) := by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]
    exact mem_range_gapSeq_of_mem_orbitClosureGapSeq hs_fin hx n
  exact hs_fin.subset hsub

/-- Nonnegative half-line agreement of gap sequences is equivalent to nonnegative half-line
agreement of their cumulative enumerations. -/
theorem cumulEnumOfGapSeq_eq_on_nonneg_iff {x y : ℤ → ℝ} :
    (∀ n : ℤ, 0 ≤ n → cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n) ↔
      ∀ n : ℤ, 0 ≤ n → x n = y n := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have h1 := h (n + 1) (by omega); have h0 := h n hn
    rw [cumulEnumOfGapSeq_add_one, cumulEnumOfGapSeq_add_one, h0] at h1
    exact add_left_cancel h1
  · have hind : ∀ m : ℕ, cumulEnumOfGapSeq x (m : ℤ) = cumulEnumOfGapSeq y (m : ℤ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, cumulEnumOfGapSeq_add_one, cumulEnumOfGapSeq_add_one,
          ih, h (m : ℤ) (by omega)]
    have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hkn]; exact hind n.toNat

/-- Nonpositive half-line agreement of cumulative enumerations is equivalent to negative half-line
agreement of their gap sequences. -/
theorem cumulEnumOfGapSeq_eq_on_nonpos_iff {x y : ℤ → ℝ} :
    (∀ n : ℤ, n ≤ 0 → cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n) ↔
      ∀ n : ℤ, n < 0 → x n = y n := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have h1 := h (n + 1) (by omega); have h0 := h n (by omega)
    rw [cumulEnumOfGapSeq_add_one, cumulEnumOfGapSeq_add_one, h0] at h1
    exact add_left_cancel h1
  · have hind : ∀ m : ℕ, cumulEnumOfGapSeq x (-(m : ℤ)) = cumulEnumOfGapSeq y (-(m : ℤ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hx := cumulEnumOfGapSeq_sub_one x (-(m : ℤ))
        have hy := cumulEnumOfGapSeq_sub_one y (-(m : ℤ))
        rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega] at hx hy
        rw [hx, hy, ih, h (-((m + 1 : ℕ) : ℤ)) (by omega)]
    have hkn : -((-n).toNat : ℤ) = n := by omega
    rw [← hkn]; exact hind (-n).toNat

/-- **FLC periodicity from two-sided unique determination.** If `S = Set.range s` for a strictly
increasing enumeration `s : ℤ → ℝ` with finitely many gap values and `orbitClosureGapSeq s`
satisfies forward and backward unique determination, then `S` is periodic. -/
theorem isPeriodicSet_of_twoSidedDetermination_orbitClosureGapSeq {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S) (hs_fin : (Set.range (gapSeq s)).Finite)
    (hfwd : ∀ x ∈ orbitClosureGapSeq s, ∀ y ∈ orbitClosureGapSeq s,
      (∀ n : ℤ, n < 0 → x n = y n) → ∀ n : ℤ, x n = y n)
    (hbwd : ∀ x ∈ orbitClosureGapSeq s, ∀ y ∈ orbitClosureGapSeq s,
      (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) :
    IsPeriodicSet S := by
  let G := Set.range (gapSeq s)
  have : Finite ↥G := hs_fin.to_subtype
  have : DiscreteTopology ↥G := Finite.instDiscreteTopology
  let dG : ℤ → ↥G := fun n ↦ ⟨gapSeq s n, ⟨n, rfl⟩⟩
  have hcoe_mem {x : ℤ → ↥G} (hx : x ∈ orbitClosureSeq dG) :
      (fun n ↦ (x n : ℝ)) ∈ orbitClosureGapSeq s := by
    rw [mem_orbitClosureGapSeq_iff_forall_finset hs_fin]
    intro F
    obtain ⟨k, hk⟩ := mem_orbitClosureSeq_iff.mp hx F
    exact ⟨k, fun n hn ↦ congrArg Subtype.val (hk n hn)⟩
  obtain ⟨p, hp, hper⟩ := exists_period_of_twoSidedDetermination (d := dG)
    (fun x hx y hy hlt n ↦ Subtype.ext (hfwd _ (hcoe_mem hx) _ (hcoe_mem hy)
      (fun m hm ↦ congrArg Subtype.val (hlt m hm)) n))
    (fun x hx y hy hge n ↦ Subtype.ext (hbwd _ (hcoe_mem hx) _ (hcoe_mem hy)
      (fun m hm ↦ congrArg Subtype.val (hge m hm)) n))
  exact isPeriodicSet_of_periodic_gap_enumeration hs_mono hs_range
    ⟨p, hp, fun n ↦ congrArg Subtype.val (hper n)⟩

/-! ### 3. Positive and Negative Witnesses -/

/-- **Positive symbolic witness**: the alternating period-`2` sequence `n ↦ decide (n % 2 = 0)`
is non-constant, `2`-periodic, and satisfies two-sided unique determination on its orbit closure. -/
theorem twoSidedDetermination_alternating_bool :
    let d : ℤ → Bool := fun n ↦ decide (n % 2 = 0)
    d 0 ≠ d 1 ∧
    (∀ n : ℤ, d (n + (2 : ℕ)) = d n) ∧
    (∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, n < 0 → x n = y n) → ∀ n : ℤ, x n = y n) ∧
    (∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) := by
  intro d
  have hper : ∀ n : ℤ, d (n + (2 : ℕ)) = d n := fun n ↦ by simp [d]
  obtain ⟨hfwd, hbwd⟩ := exists_period_iff_twoSidedDetermination.mp ⟨2, by decide, hper⟩
  exact ⟨by decide, hper, hfwd, hbwd⟩

/-- **Positive real FLC witness**: `ℤ ⊆ ℝ` has constant gap sequence `1`, satisfies two-sided
unique determination on `orbitClosureGapSeq (Int.cast : ℤ → ℝ)`, and is periodic. -/
theorem isPeriodicSet_range_intCast_via_gapSeq :
    let s : ℤ → ℝ := Int.cast
    StrictMono s ∧
    (∀ n : ℤ, gapSeq s n = 1) ∧
    (∀ x ∈ orbitClosureGapSeq s, ∀ n : ℤ, x n = 1) ∧
    IsPeriodicSet (Set.range s) := by
  intro s
  have hmono : StrictMono s := fun a b hab ↦ Int.cast_lt.mpr hab
  have hgap : ∀ n : ℤ, gapSeq s n = 1 := fun n ↦ by simp [gapSeq, s]
  have hfin : (Set.range (gapSeq s)).Finite :=
    (Set.finite_singleton (1 : ℝ)).subset fun _ ⟨n, hn⟩ ↦ by rw [← hn, hgap]; rfl
  have hconst : ∀ x ∈ orbitClosureGapSeq s, ∀ n : ℤ, x n = 1 := fun x hx n ↦ by
    obtain ⟨m, hm⟩ := mem_range_gapSeq_of_mem_orbitClosureGapSeq hfin hx n
    rw [← hm, hgap]
  exact ⟨hmono, hgap, hconst,
    isPeriodicSet_of_twoSidedDetermination_orbitClosureGapSeq hmono rfl hfin
      (fun x hx y hy _ n ↦ by rw [hconst x hx n, hconst y hy n])
      (fun x hx y hy _ n ↦ by rw [hconst x hx n, hconst y hy n])⟩

/-- **Negative symbolic witness**: the single-defect binary sequence `d n := decide (n = 0)` is
aperiodic and its orbit closure fails both forward and backward unique determination. -/
theorem not_twoSidedDetermination_singleDefect_bool :
    let d : ℤ → Bool := fun n ↦ decide (n = 0)
    (¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, d (n + (p : ℤ)) = d n) ∧
    (¬ ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, n < 0 → x n = y n) → ∀ n : ℤ, x n = y n) ∧
    (¬ ∀ x ∈ orbitClosureSeq d, ∀ y ∈ orbitClosureSeq d,
      (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) := by
  intro d
  have hfalse_mem : (fun _ : ℤ ↦ false) ∈ orbitClosureSeq d := by
    rw [mem_orbitClosureSeq_iff]
    intro F
    refine ⟨((F.sup Int.natAbs : ℕ) : ℤ) + 1, fun n hn ↦ ?_⟩
    have hle : (n.natAbs : ℤ) ≤ ((F.sup Int.natAbs : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) hn)
    have hne : (((F.sup Int.natAbs : ℕ) : ℤ) + 1) + n ≠ 0 := by omega
    simp [d, hne]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp, hper⟩
    have h0 := hper 0
    simp [d, hp.ne'] at h0
  · intro hfwd
    have heq := hfwd d (self_mem_orbitClosureSeq d) (fun _ ↦ false) hfalse_mem
      (fun n hn ↦ by simp [d, hn.ne]) 0
    simp [d] at heq
  · intro hbwd
    have heq := hbwd (fun k ↦ d (1 + k)) (shift_self_mem_orbitClosureSeq d 1)
      (fun _ ↦ false) hfalse_mem
      (fun n hn ↦ by simp [d, show (1 : ℤ) + n ≠ 0 by omega]) (-1)
    simp [d] at heq

/-- **Negative real FLC witness**: the enumeration of `ℤ \ {0}` has finitely many gaps (`{1, 2}`),
yet its gap orbit closure fails both forward and backward unique determination and `ℤ \ {0}` is not
periodic. -/
theorem not_twoSidedDetermination_orbitClosureGapSeq_int_sdiff_zero :
    let s : ℤ → ℝ := fun n ↦ if n < 0 then (n : ℝ) else ((n + 1 : ℤ) : ℝ)
    StrictMono s ∧
    Set.range s = Set.range (Int.cast : ℤ → ℝ) \ {0} ∧
    (Set.range (gapSeq s)).Finite ∧
    (¬ ∀ x ∈ orbitClosureGapSeq s, ∀ y ∈ orbitClosureGapSeq s,
      (∀ n : ℤ, n < 0 → x n = y n) → ∀ n : ℤ, x n = y n) ∧
    (¬ ∀ x ∈ orbitClosureGapSeq s, ∀ y ∈ orbitClosureGapSeq s,
      (∀ n : ℤ, 0 ≤ n → x n = y n) → ∀ n : ℤ, x n = y n) ∧
    ¬ IsPeriodicSet (Set.range s) := by
  intro s
  have hmono : StrictMono s := strictMono_int_of_lt_succ fun n ↦ by
    dsimp only [s]
    split_ifs <;> exact_mod_cast (by omega : _ < _)
  have hrange : Set.range s = Set.range (Int.cast : ℤ → ℝ) \ {0} := by
    ext r
    simp only [Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      dsimp only [s]
      split_ifs with hn
      · exact ⟨⟨n, rfl⟩, Int.cast_ne_zero.mpr hn.ne⟩
      · exact ⟨⟨n + 1, rfl⟩, Int.cast_ne_zero.mpr (by omega)⟩
    · rintro ⟨⟨k, rfl⟩, hk0⟩
      have hk : k ≠ 0 := fun h ↦ hk0 (by simp [h])
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact ⟨k, by simp [s, hlt]⟩
      · exact ⟨k - 1, by
          have hge : ¬ (k - 1 < 0) := by omega
          simp [s, hge]⟩
  have hgap (n : ℤ) : gapSeq s n = if n = -1 then 2 else 1 := by
    dsimp only [gapSeq, s]
    by_cases h1 : n = -1
    · subst h1; norm_num
    · by_cases h2 : n < 0
      · have h3 : n + 1 < 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; push_cast; ring
      · have h3 : ¬ n + 1 < 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; push_cast; ring
  have hfin : (Set.range (gapSeq s)).Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert 2).subset fun _ ⟨n, hn⟩ ↦ by
      rw [← hn, hgap]; split_ifs <;> simp
  have hone_mem : (fun _ : ℤ ↦ (1 : ℝ)) ∈ orbitClosureGapSeq s := by
    rw [mem_orbitClosureGapSeq_iff_forall_finset hfin]
    intro F
    refine ⟨((F.sup Int.natAbs : ℕ) : ℤ) + 1, fun n hn ↦ ?_⟩
    have hle : (n.natAbs : ℤ) ≤ ((F.sup Int.natAbs : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) hn)
    have hne : (((F.sup Int.natAbs : ℕ) : ℤ) + 1) + n ≠ -1 := by omega
    rw [hgap]; simp only [hne, ↓reduceIte]
  refine ⟨hmono, hrange, hfin, ?_, ?_, hrange ▸ not_isPeriodicSet_int_sdiff_zero⟩
  · intro hfwd
    have heq := hfwd (fun k ↦ gapSeq s (-1 + k)) (shift_mem_orbitClosureGapSeq
      (self_mem_orbitClosureGapSeq s) (-1)) (fun _ ↦ 1) hone_mem
      (fun n hn ↦ by rw [hgap]; simp only [show (-1 : ℤ) + n ≠ -1 by omega, ↓reduceIte]) 0
    rw [add_zero, hgap] at heq
    norm_num at heq
  · intro hbwd
    have heq := hbwd (gapSeq s) (self_mem_orbitClosureGapSeq s) (fun _ ↦ 1) hone_mem
      (fun n hn ↦ by rw [hgap]; simp only [show n ≠ -1 by omega, ↓reduceIte]) (-1)
    rw [hgap] at heq
    norm_num at heq

end MeasureTheory
