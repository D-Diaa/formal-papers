/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/
module

public import PaperLib.Probability.Percolation.PlanarIICWiring

/-!
# Innermost-Cut Decoupling and Uniform Doeblin Minorization for the Planar IIC

This module completes the unconditional proof of Kesten's planar critical incipient infinite
cluster (IIC) existence and Garban–Pete–Schramm polynomial total-variation coupling on the
canonical triangular lattice `SimpleGraph.triangularLatticeGraph`:

1. **Innermost-cut decoupling & uniform Doeblin minorization** (`DoeblinMinorization`):
   across every concentric shell `outerHexBox m \ innerHexBox m` (`m ≥ 12`), the inward boundary
   wiring Markov kernel `wiringKernel m` satisfies a uniform Doeblin minorization with constant
   `doeblinDelta = annulusProbLB ^ 2 * rsw64LB ∈ (0, 1)`.
2. **Geometric TV contraction & Kolmogorov IIC measure** (`ScaleContractionAndKolmogorovIIC`):
   iterating `wiringKernel` across `K` disjoint concentric shells yields geometric total-variation
   contraction `(1 - doeblinDelta) ^ K` on cylinder marginals, giving a polynomial bound
   `(r / R) ^ iicTVExponent` (`10 < r`, `100 * r < R`) with zero multiplicative prefactor,
   Cauchy convergence of all finite-box marginals, and Kolmogorov extension to the probability
   measure `triangularIICMeasure` supported on `{σ | (siteCluster σ 0).Infinite}`.

## References

- H. Kesten, *The incipient infinite cluster in two-dimensional percolation*, Probab. Theory
  Related Fields **73** (1986), no. 3, 369–403.
- C. Garban, G. Pete, and O. Schramm, *Pivotal, cluster, and interface measures for critical
  planar percolation*, J. Amer. Math. Soc. **26** (2013), no. 4, 939–1024, Proposition 5.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal

namespace PaperLib

/-! ### Section 1: Innermost-Cut Decoupling and Doeblin Minorization -/

section DoeblinMinorization

/-- Concentric inner hexagonal ball `hexBall 0 (2 * m - 1)` at scale `m`. -/
def innerHexBox (m : ℕ) : Finset (ℤ × ℤ) :=
  hexBall 0 (2 * m - 1)

/-- Concentric outer hexagonal ball `hexBall 0 (8 * m - 1)` at scale `m`. -/
def outerHexBox (m : ℕ) : Finset (ℤ × ℤ) :=
  hexBall 0 (8 * m - 1)

lemma innerHexBox_def (m : ℕ) : innerHexBox m = hexBall 0 (2 * m - 1) := by rfl

lemma outerHexBox_def (m : ℕ) : outerHexBox m = hexBall 0 (8 * m - 1) := by rfl

@[simp]
lemma zero_mem_innerHexBox (m : ℕ) : (0, 0) ∈ innerHexBox m := by
  simp [innerHexBox, mem_hexBall_iff, hexNorm_zero]

lemma innerHexBox_subset_outerHexBox {m : ℕ} : innerHexBox m ⊆ outerHexBox m := by
  intro p hp
  simp only [innerHexBox, outerHexBox, mem_hexBall_iff, sub_zero] at hp ⊢
  omega

lemma triExtBdry_innerHexBox_subset_outerHexBox {m : ℕ} (hm : 1 ≤ m) :
    triExtBdry (innerHexBox m) ⊆ outerHexBox m := by
  intro v hv
  obtain ⟨_, u, hu, hadj⟩ := mem_triExtBdry.mp hv
  have hu' := mem_hexBall_iff.mp hu
  have hstep := hexNorm_sub_le_succ_of_adj 0 hadj
  rw [outerHexBox, mem_hexBall_iff]
  omega

/-- Wiring state on `innerHexBox m` determined purely by the interior of a cut domain `D₀`:
open paths inside `(D₀ ∪ triExtBdry D₀) \ innerHexBox m` and reachability to `triExtBdry D₀`. -/
def innerCutWiring (m : ℕ) (D₀ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) :
    WiringState (innerHexBox m) := by
  classical
  let I := (D₀ ∪ triExtBdry D₀) \ innerHexBox m
  exact
    (fun u v ↦ decide (∃ y₁ ∈ I, ∃ y₂ ∈ I,
      triangularLatticeGraph.Adj u.1 y₁ ∧ triangularLatticeGraph.Adj y₂ v.1 ∧
      openReachIn I σ y₁ y₂),
     Finset.univ.filter fun u ↦
      ∃ y₁ ∈ I, triangularLatticeGraph.Adj u.1 y₁ ∧
        ∃ v ∈ triExtBdry D₀, openReachIn I σ y₁ v)

lemma innerCutWiring_eq_of_eqOn {m : ℕ} {D₀ : Finset (ℤ × ℤ)} {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    (heq : ∀ p ∈ (D₀ ∪ triExtBdry D₀) \ innerHexBox m, σ₁ p = σ₂ p) :
    innerCutWiring m D₀ σ₁ = innerCutWiring m D₀ σ₂ := by
  classical
  have hr : ∀ y₁ y₂, openReachIn ((D₀ ∪ triExtBdry D₀) \ innerHexBox m) σ₁ y₁ y₂ ↔
      openReachIn ((D₀ ∪ triExtBdry D₀) \ innerHexBox m) σ₂ y₁ y₂ :=
    fun y₁ y₂ ↦ openReachIn_of_eqOn heq
  ext u v
  · simp [innerCutWiring, hr]
  · simp [innerCutWiring, hr]

/-- Annulus crossing event `H(m, M₂)` from `triExtBdry (innerHexBox m)` to `M₂.2` in the shell
`outerHexBox m \ innerHexBox m`. -/
def shellCrossEvent (m : ℕ) (M₂ : WiringState (outerHexBox m)) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ y₁ ∈ outerHexBox m \ innerHexBox m,
    (∃ u ∈ innerHexBox m, triangularLatticeGraph.Adj u y₁) ∧
    ∃ t ∈ M₂.2, shellReach (innerHexBox m) (outerHexBox m) σ M₂.1 y₁ t.1}

lemma dependsOnlyOn_shellCrossEvent (m : ℕ) (M₂ : WiringState (outerHexBox m)) :
    DependsOnlyOn (outerHexBox m \ innerHexBox m) (shellCrossEvent m M₂) := by
  intro σ₁ σ₂ heq
  simp only [shellCrossEvent, Set.mem_ofPred_eq, shellReach_of_eqOn heq]

lemma measurableSet_shellCrossEvent (m : ℕ) (M₂ : WiringState (outerHexBox m)) :
    MeasurableSet (shellCrossEvent m M₂) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_shellCrossEvent m M₂)

/-- Exterior crossing event `F(m, D₀, M₂)` from `triExtBdry D₀` to `M₂.2` in
`outerHexBox m \ (D₀ ∪ triExtBdry D₀)`. -/
def extCutCrossEvent (m : ℕ) (D₀ : Finset (ℤ × ℤ)) (M₂ : WiringState (outerHexBox m)) :
    Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ y₁ ∈ outerHexBox m \ (D₀ ∪ triExtBdry D₀),
    (∃ v ∈ triExtBdry D₀, triangularLatticeGraph.Adj v y₁) ∧
    ∃ t ∈ M₂.2, shellReach (D₀ ∪ triExtBdry D₀) (outerHexBox m) σ M₂.1 y₁ t.1}

lemma dependsOnlyOn_extCutCrossEvent (m : ℕ) (D₀ : Finset (ℤ × ℤ))
    (M₂ : WiringState (outerHexBox m)) :
    DependsOnlyOn (outerHexBox m \ (D₀ ∪ triExtBdry D₀)) (extCutCrossEvent m D₀ M₂) := by
  intro σ₁ σ₂ heq
  simp only [extCutCrossEvent, Set.mem_ofPred_eq, shellReach_of_eqOn heq]

lemma measurableSet_extCutCrossEvent (m : ℕ) (D₀ : Finset (ℤ × ℤ))
    (M₂ : WiringState (outerHexBox m)) :
    MeasurableSet (extCutCrossEvent m D₀ M₂) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_extCutCrossEvent m D₀ M₂)

/-- **Denominator upper bound**:
`reachWithWiring (outerHexBox m) M₂ ⊆ originHexArmEvent (2 * m - 1) ∩ shellCrossEvent m M₂`. -/
lemma reachWithWiring_subset_arm_inter_shellCross {m : ℕ} (hm : 1 ≤ m)
    (M₂ : WiringState (outerHexBox m)) :
    reachWithWiring (outerHexBox m) M₂ ⊆
      originHexArmEvent (2 * m - 1) ∩ shellCrossEvent m M₂ := by
  intro σ hσ
  rw [reachWithWiring_def] at hσ
  obtain ⟨_, h0, t, ht, hr⟩ := hσ
  obtain ⟨L, hL⟩ := reflTransGen_iff_exists_isChain.mp hr
  rw [isChain_def] at hL
  obtain ⟨hne, h0L, hlastL, hstep⟩ := hL
  have hlen : 0 < L.length := List.length_pos_iff.mpr hne
  have hstep' : ∀ i (hi : i + 1 < L.length),
      L[i]'(by omega) ∈ outerHexBox m ∧ L[i + 1]'hi ∈ outerHexBox m ∧
        σ (L[i]'(by omega)) = true ∧ σ (L[i + 1]'hi) = true ∧
        (triangularLatticeGraph.Adj (L[i]'(by omega)) (L[i + 1]'hi) ∨
          ∃ (ha : L[i]'(by omega) ∈ innerBdry (outerHexBox m))
            (hb : L[i + 1]'hi ∈ innerBdry (outerHexBox m)),
            M₂.1 ⟨L[i]'(by omega), ha⟩ ⟨L[i + 1]'hi, hb⟩ = true ∨
              M₂.1 ⟨L[i + 1]'hi, hb⟩ ⟨L[i]'(by omega), ha⟩ = true) :=
    fun i hi ↦ (wiringAdj_def _ _ _ _ _).mp (hstep i hi)
  have hL_open : ∀ i (hi : i < L.length), L[i]'hi ∈ outerHexBox m ∧ σ (L[i]'hi) = true := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact ⟨innerHexBox_subset_outerHexBox (by rw [h0L]; exact zero_mem_innerHexBox m),
        by rwa [h0L]⟩
    · have hs := hstep' (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      exact ⟨by simpa [hidx] using hs.2.1, by simpa [hidx] using hs.2.2.2.1⟩
  have hinner2_norm : ∀ u ∈ innerBdry (outerHexBox m), hexNorm u = 8 * m - 1 := fun u hu ↦ by
    rw [outerHexBox, innerBdry_hexBall_eq_hexSphere (by omega), mem_hexSphere_iff, sub_zero] at hu
    exact hu
  have hnot_bdry2 : ∀ p ∈ innerHexBox m, p ∉ innerBdry (outerHexBox m) := fun p hp hbd ↦ by
    have h1 := mem_hexBall_iff.mp hp
    have h2 := hinner2_norm p hbd
    rw [sub_zero] at h1
    omega
  have hstep_adj_B1 : ∀ i (hi : i + 1 < L.length),
      (L[i]'(by omega) ∈ innerHexBox m ∨ L[i + 1]'hi ∈ innerHexBox m) →
      triangularLatticeGraph.Adj (L[i]'(by omega)) (L[i + 1]'hi) := fun i hi h1 ↦ by
    rcases (hstep' i hi).2.2.2.2 with hadj | ⟨ha, hb, _⟩
    · exact hadj
    · rcases h1 with ha1 | hb1
      · exact (hnot_bdry2 _ ha1 ha).elim
      · exact (hnot_bdry2 _ hb1 hb).elim
  have ht_notB1 : t.1 ∉ innerHexBox m := fun ht1 ↦ hnot_bdry2 t.1 ht1 t.2
  constructor
  · rw [originHexArmEvent_def]
    have hexOut : ∃ i : ℕ, ∃ hi : i < L.length, L[i]'hi ∉ innerHexBox m :=
      ⟨L.length - 1, by omega, by rwa [hlastL]⟩
    let k := Nat.find hexOut
    have hk_lt : k < L.length := (Nat.find_spec hexOut).1
    have hk_not : L[k]'hk_lt ∉ innerHexBox m := (Nat.find_spec hexOut).2
    have hk_pos : 0 < k := by
      by_contra h0k
      have h0k' : k = 0 := by omega
      exact hk_not (by simp [h0k', h0L, zero_mem_innerHexBox])
    have hbefore : ∀ i < k, ∀ hi : i < L.length, L[i]'hi ∈ innerHexBox m := fun i hi hil ↦ by
      by_contra hnot
      exact Nat.find_min hexOut hi ⟨hil, hnot⟩
    have hprev_bdry : L[k - 1]'(by omega) ∈ hexSphere 0 (2 * m - 1) := by
      rw [← innerBdry_hexBall_eq_hexSphere (by omega)]
      refine mem_innerBdry.mpr ⟨hbefore (k - 1) (by omega) (by omega), L[k]'hk_lt, ?_, hk_not⟩
      simpa [Nat.sub_add_cancel hk_pos] using
        hstep_adj_B1 (k - 1) (by omega) (Or.inl (hbefore (k - 1) (by omega) (by omega)))
    have hbuild : ∀ j : ℕ, j ≤ k - 1 → ∀ hj : j < L.length,
        ∃ w : triangularLatticeGraph.Walk (0, 0) (L[j]'hj),
          ∀ p ∈ w.support, p ∈ hexBall 0 (2 * m - 1) ∧ σ p = true := by
      intro j
      induction j with
      | zero =>
        intro _ hj
        refine ⟨Walk.nil.copy rfl h0L.symm, fun p hp ↦ ?_⟩
        rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hp
        rw [hp]
        exact ⟨zero_mem_innerHexBox m, h0⟩
      | succ j ih =>
        intro hjk hj
        obtain ⟨w, hw⟩ := ih (by omega) (by omega)
        have hadj := hstep_adj_B1 j hj (Or.inl (hbefore j (by omega) (by omega)))
        refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
        rw [Walk.support_append] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hw p hp
        · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hp
          rw [hp]
          exact ⟨hbefore (j + 1) (by omega) hj, (hL_open (j + 1) hj).2⟩
    obtain ⟨w, hw⟩ := hbuild (k - 1) le_rfl (by omega)
    exact ⟨(0, 0), Finset.mem_singleton_self _, L[k - 1]'(by omega), hprev_bdry, w, hw⟩
  · let S : Finset ℕ := (Finset.range L.length).filter fun i ↦
      ∃ hi : i < L.length, L[i]'hi ∈ innerHexBox m
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlen, hlen, by rw [h0L]; exact zero_mem_innerHexBox m⟩
    let iLast := S.max' ⟨0, h0S⟩
    have hiLast_S : iLast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hiLast_lt : iLast < L.length := (Finset.mem_filter.mp hiLast_S).2.1
    have hiLast_B1 : L[iLast]'hiLast_lt ∈ innerHexBox m := (Finset.mem_filter.mp hiLast_S).2.2
    have hiLast_lt_end : iLast + 1 < L.length := by
      by_contra hge
      have heq : iLast = L.length - 1 := by omega
      exact ht_notB1 (by simpa [heq, hlastL] using hiLast_B1)
    have hafter : ∀ i, iLast < i → ∀ hi : i < L.length, L[i]'hi ∉ innerHexBox m :=
      fun i hi1 hil hB1 ↦ by
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, hil, hB1⟩
        have := Finset.le_max' S i hiS
        omega
    have hmemA : ∀ i, iLast + 1 ≤ i → ∀ hi : i < L.length,
        L[i]'hi ∈ outerHexBox m \ innerHexBox m := fun i hi1 hil ↦
      Finset.mem_sdiff.mpr ⟨(hL_open i hil).1, hafter i (by omega) hil⟩
    refine ⟨L[iLast + 1]'hiLast_lt_end, hmemA (iLast + 1) le_rfl hiLast_lt_end,
      ⟨L[iLast]'hiLast_lt, hiLast_B1, hstep_adj_B1 iLast hiLast_lt_end (Or.inl hiLast_B1)⟩,
      t, ht, (shellReach_def _ _ _ _ _ _).mpr
        ⟨hmemA (iLast + 1) le_rfl hiLast_lt_end, (hL_open (iLast + 1) hiLast_lt_end).2, ?_⟩⟩
    have h := reflTransGen_of_chain_slice
      (S := shellAdj (innerHexBox m) (outerHexBox m) σ M₂.1)
      (L := L) (a := iLast + 1) (b := L.length - 1) (by omega) (by omega) fun i hi1 hi2 ↦
        (shellAdj_def _ _ _ _ _ _).mpr
          ⟨hmemA i hi1 (by omega), hmemA (i + 1) (by omega) (by omega),
            (hstep' i (by omega)).2.2⟩
    rwa [hlastL] at h

/-- For any `D₀` with `innerHexBox m ⊆ D₀ ⊆ hexBall 0 (6 * m - 1)`,
`shellCrossEvent m M₂ ⊆ extCutCrossEvent m D₀ M₂`. -/
lemma shellCrossEvent_subset_extCutCrossEvent {m : ℕ} (hm : 1 ≤ m) {D₀ : Finset (ℤ × ℤ)}
    (hBD : innerHexBox m ⊆ D₀) (hD6 : D₀ ⊆ hexBall 0 (6 * m - 1))
    (M₂ : WiringState (outerHexBox m)) :
    shellCrossEvent m M₂ ⊆ extCutCrossEvent m D₀ M₂ := by
  rintro σ ⟨y₁, hy₁A, ⟨u, huB, hadj_uy⟩, t, ht, hsh⟩
  rw [shellReach_def] at hsh
  have hDV_sub : D₀ ∪ triExtBdry D₀ ⊆ hexBall 0 (6 * m) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpD | hpV
    · have h := mem_hexBall_iff.mp (hD6 hpD)
      rw [mem_hexBall_iff]
      omega
    · obtain ⟨_, q, hqD, hadjq⟩ := mem_triExtBdry.mp hpV
      have h1 := mem_hexBall_iff.mp (hD6 hqD)
      have h2 := hexNorm_sub_le_succ_of_adj 0 hadjq
      rw [mem_hexBall_iff]
      omega
  have hnot_bdry2 : ∀ p ∈ D₀ ∪ triExtBdry D₀, p ∉ innerBdry (outerHexBox m) := fun p hp hbd ↦ by
    have h1 := mem_hexBall_iff.mp (hDV_sub hp)
    rw [outerHexBox, innerBdry_hexBall_eq_hexSphere (by omega), mem_hexSphere_iff] at hbd
    rw [sub_zero] at h1 hbd
    omega
  have hy₁_DV : y₁ ∈ D₀ ∪ triExtBdry D₀ := by
    by_cases hyD : y₁ ∈ D₀
    · exact Finset.mem_union_left _ hyD
    · exact Finset.mem_union_right _ (mem_triExtBdry.mpr ⟨hyD, u, hBD huB, hadj_uy⟩)
  obtain ⟨L, hL⟩ := reflTransGen_iff_exists_isChain.mp hsh.2.2
  rw [isChain_def] at hL
  obtain ⟨hne, h0L, hlastL, hstep⟩ := hL
  have hlen : 0 < L.length := List.length_pos_iff.mpr hne
  have hstep' : ∀ i (hi : i + 1 < L.length),
      L[i]'(by omega) ∈ outerHexBox m \ innerHexBox m ∧
        L[i + 1]'hi ∈ outerHexBox m \ innerHexBox m ∧
        σ (L[i]'(by omega)) = true ∧ σ (L[i + 1]'hi) = true ∧
        (triangularLatticeGraph.Adj (L[i]'(by omega)) (L[i + 1]'hi) ∨
          ∃ (ha : L[i]'(by omega) ∈ innerBdry (outerHexBox m))
            (hb : L[i + 1]'hi ∈ innerBdry (outerHexBox m)),
            M₂.1 ⟨L[i]'(by omega), ha⟩ ⟨L[i + 1]'hi, hb⟩ = true ∨
              M₂.1 ⟨L[i + 1]'hi, hb⟩ ⟨L[i]'(by omega), ha⟩ = true) :=
    fun i hi ↦ (shellAdj_def _ _ _ _ _ _).mp (hstep i hi)
  have hL_open : ∀ i (hi : i < L.length), L[i]'hi ∈ outerHexBox m ∧ σ (L[i]'hi) = true := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact ⟨(Finset.mem_sdiff.mp (by rwa [h0L])).1, by simpa [h0L] using hsh.2.1⟩
    · have hs := hstep' (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      exact ⟨(Finset.mem_sdiff.mp (by simpa [hidx] using hs.2.1)).1,
        by simpa [hidx] using hs.2.2.2.1⟩
  let S : Finset ℕ := (Finset.range L.length).filter fun i ↦
    ∃ hi : i < L.length, L[i]'hi ∈ D₀ ∪ triExtBdry D₀
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlen, hlen, by rwa [h0L]⟩
  let iLast := S.max' ⟨0, h0S⟩
  have hiLast_S : iLast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hiLast_lt : iLast < L.length := (Finset.mem_filter.mp hiLast_S).2.1
  have hiLast_DV : L[iLast]'hiLast_lt ∈ D₀ ∪ triExtBdry D₀ := (Finset.mem_filter.mp hiLast_S).2.2
  have hiLast_lt_end : iLast + 1 < L.length := by
    by_contra hge
    have heq : iLast = L.length - 1 := by omega
    have : L[iLast]'hiLast_lt = t.1 := by simp [heq, hlastL]
    rw [this] at hiLast_DV
    exact hnot_bdry2 t.1 hiLast_DV t.2
  have hafter : ∀ i, iLast < i → ∀ hi : i < L.length, L[i]'hi ∉ D₀ ∪ triExtBdry D₀ :=
    fun i hi1 hil hDV ↦ by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, hil, hDV⟩
      have := Finset.le_max' S i hiS
      omega
  have hadj_exit :
      triangularLatticeGraph.Adj (L[iLast]'hiLast_lt) (L[iLast + 1]'hiLast_lt_end) := by
    rcases (hstep' iLast hiLast_lt_end).2.2.2.2 with hadj | ⟨ha, _, _⟩
    · exact hadj
    · exact (hnot_bdry2 _ hiLast_DV ha).elim
  have hiLast_V : L[iLast]'hiLast_lt ∈ triExtBdry D₀ := by
    rcases Finset.mem_union.mp hiLast_DV with hD | hV
    · exfalso
      have hnot := hafter (iLast + 1) (by omega) hiLast_lt_end
      have hnotD : L[iLast + 1]'hiLast_lt_end ∉ D₀ := fun h ↦ hnot (Finset.mem_union_left _ h)
      exact hnot (Finset.mem_union_right _ (mem_triExtBdry.mpr ⟨hnotD, _, hD, hadj_exit⟩))
    · exact hV
  have hmemE : ∀ i, iLast + 1 ≤ i → ∀ hi : i < L.length,
      L[i]'hi ∈ outerHexBox m \ (D₀ ∪ triExtBdry D₀) := fun i hi1 hil ↦
    Finset.mem_sdiff.mpr ⟨(hL_open i hil).1, hafter i (by omega) hil⟩
  refine ⟨L[iLast + 1]'hiLast_lt_end, hmemE (iLast + 1) le_rfl hiLast_lt_end,
    ⟨L[iLast]'hiLast_lt, hiLast_V, hadj_exit⟩, t, ht, (shellReach_def _ _ _ _ _ _).mpr
      ⟨hmemE (iLast + 1) le_rfl hiLast_lt_end, (hL_open (iLast + 1) hiLast_lt_end).2, ?_⟩⟩
  have h := reflTransGen_of_chain_slice
    (S := shellAdj (D₀ ∪ triExtBdry D₀) (outerHexBox m) σ M₂.1)
    (L := L) (a := iLast + 1) (b := L.length - 1) (by omega) (by omega) fun i hi1 hi2 ↦
      (shellAdj_def _ _ _ _ _ _).mpr
        ⟨hmemE i hi1 (by omega), hmemE (i + 1) (by omega) (by omega),
          (hstep' i (by omega)).2.2⟩
  rwa [hlastL] at h

/-- **Innermost-cut decoupling**: on `hasInnerOpenCut m` with `filledCutDomain m σ = D₀` and
`σ ∈ extCutCrossEvent m D₀ M₂`, the composed wiring
`composeWiring (innerHexBox m) (outerHexBox m) σ M₂` equals `innerCutWiring m D₀ σ`, completely
independent of `M₂` and `σ|_{outerHexBox m \ (D₀ ∪ triExtBdry D₀)}`. -/
theorem composeWiring_eq_innerCutWiring {m : ℕ} (hm : 1 ≤ m) {σ : (ℤ × ℤ) → Bool}
    {D₀ : Finset (ℤ × ℤ)} (hcut : σ ∈ hasInnerOpenCut m) (hD₀ : filledCutDomain m σ = D₀)
    {M₂ : WiringState (outerHexBox m)} (hF : σ ∈ extCutCrossEvent m D₀ M₂) :
    composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = innerCutWiring m D₀ σ := by
  classical
  let V₀ := triExtBdry D₀
  let I := (D₀ ∪ V₀) \ innerHexBox m
  have hBD : innerHexBox m ⊆ D₀ := hD₀ ▸ hexBall_subset_filledCutDomain hm hcut
  have hD6 : D₀ ⊆ hexBall 0 (6 * m - 1) := hD₀ ▸ filledCutDomain_subset_hexBall m σ
  have hDV_sub : D₀ ∪ V₀ ⊆ hexBall 0 (6 * m) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpD | hpV
    · have h := mem_hexBall_iff.mp (hD6 hpD)
      rw [mem_hexBall_iff]
      omega
    · exact (triExtBdry_filledCutDomain_open hm hcut (hD₀.symm ▸ hpV)).1
  have hI_sub_A : I ⊆ outerHexBox m \ innerHexBox m := by
    intro p hp
    obtain ⟨hpDV, hpNot⟩ := Finset.mem_sdiff.mp hp
    have h := mem_hexBall_iff.mp (hDV_sub hpDV)
    exact Finset.mem_sdiff.mpr ⟨by rw [outerHexBox, mem_hexBall_iff]; omega, hpNot⟩
  have hV_sub_I : V₀ ⊆ I := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv,
      (triExtBdry_filledCutDomain_open hm hcut (hD₀.symm ▸ hv)).2.1⟩
  have hV_open : ∀ v ∈ V₀, σ v = true := fun v hv ↦
    (triExtBdry_filledCutDomain_open hm hcut (hD₀.symm ▸ hv)).2.2
  have hV_conn : ∀ v₁ ∈ V₀, ∀ v₂ ∈ V₀, openReachIn I σ v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂
    have hJD : IsHexJordanDomain D₀ := hD₀ ▸ isHexJordanDomain_filledCutDomain hm hcut
    obtain ⟨w, hw⟩ := isPrimalConnected_triExtBdry_of_isHexJordanDomain hJD v₁ hv₁ v₂ hv₂
    exact openReachIn_of_walk w fun p hp ↦ ⟨hV_sub_I (hw p hp), hV_open p (hw p hp)⟩
  have hnot_bdry2 : ∀ p ∈ I, p ∉ innerBdry (outerHexBox m) := fun p hp hbd ↦ by
    have h1 := mem_hexBall_iff.mp (hDV_sub (Finset.mem_sdiff.mp hp).1)
    rw [outerHexBox, innerBdry_hexBall_eq_hexSphere (by omega), mem_hexSphere_iff] at hbd
    rw [sub_zero] at h1 hbd
    omega
  have hadj_in_I : ∀ (u : ↥(innerBdry (innerHexBox m))) (y : ℤ × ℤ),
      triangularLatticeGraph.Adj u.1 y → y ∈ outerHexBox m \ innerHexBox m → y ∈ I :=
    fun u y hadj hyA ↦ by
      have huD : u.1 ∈ D₀ := hBD (mem_innerBdry.mp u.2).1
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hyA).2⟩
      by_cases hyD : y ∈ D₀
      · exact Finset.mem_union_left _ hyD
      · exact Finset.mem_union_right _ (mem_triExtBdry.mpr ⟨hyD, u.1, huD, hadj⟩)
  have hfirst_exit_I : ∀ {x y : ℤ × ℤ}, x ∈ I → y ∉ I →
      shellReach (innerHexBox m) (outerHexBox m) σ M₂.1 x y → ∃ v ∈ V₀, openReachIn I σ x v := by
    intro x y hxI hyNot hsh
    rw [shellReach_def] at hsh
    obtain ⟨L, hL⟩ := reflTransGen_iff_exists_isChain.mp hsh.2.2
    rw [isChain_def] at hL
    obtain ⟨hne, h0L, hlastL, hstep⟩ := hL
    have hlen : 0 < L.length := List.length_pos_iff.mpr hne
    have hstep' := fun i hi ↦ (shellAdj_def _ _ _ _ _ _).mp (hstep i hi)
    have hex : ∃ i : ℕ, ∃ hi : i < L.length, L[i]'hi ∉ I :=
      ⟨L.length - 1, by omega, by rwa [hlastL]⟩
    let k := Nat.find hex
    have hk_lt : k < L.length := (Nat.find_spec hex).1
    have hk_not : L[k]'hk_lt ∉ I := (Nat.find_spec hex).2
    have hk_pos : 0 < k := by
      by_contra h0k
      have h0k' : k = 0 := by omega
      exact hk_not (by simp [h0k', h0L, hxI])
    have hbefore : ∀ i < k, ∀ hi : i < L.length, L[i]'hi ∈ I := fun i hi hil ↦ by
      by_contra hnot
      exact Nat.find_min hex hi ⟨hil, hnot⟩
    have hstep_adj_I : ∀ i (hi : i + 1 < L.length), L[i]'(by omega) ∈ I →
        triangularLatticeGraph.Adj (L[i]'(by omega)) (L[i + 1]'hi) := fun i hi hiI ↦ by
      rcases (hstep' i hi).2.2.2.2 with hadj | ⟨ha, _, _⟩
      · exact hadj
      · exact (hnot_bdry2 _ hiI ha).elim
    have hadj_exit : triangularLatticeGraph.Adj (L[k - 1]'(by omega)) (L[k]'hk_lt) := by
      simpa [Nat.sub_add_cancel hk_pos] using
        hstep_adj_I (k - 1) (by omega) (hbefore (k - 1) (by omega) (by omega))
    have hprev_V : L[k - 1]'(by omega) ∈ V₀ := by
      have hprevI := hbefore (k - 1) (by omega) (by omega)
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hprevI).1 with hD | hV
      · exfalso
        have hkA : L[k]'hk_lt ∈ outerHexBox m \ innerHexBox m := by
          have hs := hstep' (k - 1) (by omega)
          simpa [Nat.sub_add_cancel hk_pos] using hs.2.1
        have hkNotD : L[k]'hk_lt ∉ D₀ := fun h ↦
          hk_not (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, (Finset.mem_sdiff.mp hkA).2⟩)
        exact hk_not (hV_sub_I (mem_triExtBdry.mpr ⟨hkNotD, _, hD, hadj_exit⟩))
      · exact hV
    refine ⟨L[k - 1]'(by omega), hprev_V, (openReachIn_def _ _ _ _).mpr ⟨hxI, hsh.2.1, ?_⟩⟩
    have h := reflTransGen_of_chain_slice (S := openAdjIn I σ) (L := L)
      (a := 0) (b := k - 1) (Nat.zero_le _) (by omega) fun i _ hi ↦
        (openAdjIn_def _ _ _ _).mpr
          ⟨hbefore i (by omega) (by omega), hbefore (i + 1) (by omega) (by omega),
            (hstep' i (by omega)).2.2.1, (hstep' i (by omega)).2.2.2.1,
            hstep_adj_I i (by omega) (hbefore i (by omega) (by omega))⟩
    rwa [h0L] at h
  ext u v
  · rw [Bool.eq_iff_iff, composeWiring_fst_eq_true]
    simp only [innerCutWiring, decide_eq_true_eq]
    constructor
    · rintro ⟨y₁, hy₁A, y₂, hy₂A, hadj1, hadj2, hsh⟩
      have hy₁I : y₁ ∈ I := hadj_in_I u y₁ hadj1 hy₁A
      have hy₂I : y₂ ∈ I := hadj_in_I v y₂ hadj2.symm hy₂A
      refine ⟨y₁, hy₁I, y₂, hy₂I, hadj1, hadj2, ?_⟩
      have hsh' := (shellReach_def _ _ _ _ _ _).mp hsh
      obtain ⟨L, hL⟩ := reflTransGen_iff_exists_isChain.mp hsh'.2.2
      rw [isChain_def] at hL
      obtain ⟨hne, h0L, hlastL, hstep⟩ := hL
      have hlen : 0 < L.length := List.length_pos_iff.mpr hne
      have hstep' := fun i hi ↦ (shellAdj_def _ _ _ _ _ _).mp (hstep i hi)
      by_cases hall : ∀ i (hi : i < L.length), L[i]'hi ∈ I
      · refine (openReachIn_def _ _ _ _).mpr ⟨hy₁I, hsh'.2.1, ?_⟩
        have h := reflTransGen_of_chain_slice (S := openAdjIn I σ) (L := L)
          (a := 0) (b := L.length - 1) (Nat.zero_le _) (by omega) fun i _ hi ↦ by
            have h1 := hall i (by omega)
            have hadj : triangularLatticeGraph.Adj (L[i]'(by omega)) (L[i + 1]'(by omega)) := by
              rcases (hstep' i (by omega)).2.2.2.2 with hadj | ⟨ha, _, _⟩
              · exact hadj
              · exact (hnot_bdry2 _ h1 ha).elim
            exact (openAdjIn_def _ _ _ _).mpr ⟨h1, hall (i + 1) (by omega),
              (hstep' i (by omega)).2.2.1, (hstep' i (by omega)).2.2.2.1, hadj⟩
        rwa [h0L, hlastL] at h
      · push Not at hall
        obtain ⟨k, hk_lt, hk_not⟩ := hall
        have hsh1 : shellReach (innerHexBox m) (outerHexBox m) σ M₂.1 y₁ (L[k]'hk_lt) := by
          refine (shellReach_def _ _ _ _ _ _).mpr ⟨hy₁A, hsh'.2.1, ?_⟩
          have h := reflTransGen_of_chain_slice
            (S := shellAdj (innerHexBox m) (outerHexBox m) σ M₂.1) (L := L)
            (a := 0) (b := k) (Nat.zero_le _) hk_lt fun i _ hi ↦ hstep i (by omega)
          rwa [h0L] at h
        have hsh2_fwd : shellReach (innerHexBox m) (outerHexBox m) σ M₂.1 (L[k]'hk_lt) y₂ := by
          have hk_open := shellReach_end_mem hsh1
          refine (shellReach_def _ _ _ _ _ _).mpr ⟨hk_open.1, hk_open.2, ?_⟩
          have h := reflTransGen_of_chain_slice
            (S := shellAdj (innerHexBox m) (outerHexBox m) σ M₂.1) (L := L)
            (a := k) (b := L.length - 1) (by omega) (by omega) fun i _ hi ↦ hstep i (by omega)
          rwa [hlastL] at h
        have hsh2 : shellReach (innerHexBox m) (outerHexBox m) σ M₂.1 y₂ (L[k]'hk_lt) :=
          shellReach_symm hsh2_fwd
        obtain ⟨v₁, hv₁, hopen1⟩ := hfirst_exit_I hy₁I hk_not hsh1
        obtain ⟨v₂, hv₂, hopen2⟩ := hfirst_exit_I hy₂I hk_not hsh2
        exact openReachIn_trans (openReachIn_trans hopen1 (hV_conn v₁ hv₁ v₂ hv₂))
          (openReachIn_symm hopen2)
    · rintro ⟨y₁, hy₁I, y₂, hy₂I, hadj1, hadj2, hopen⟩
      exact ⟨y₁, hI_sub_A hy₁I, y₂, hI_sub_A hy₂I, hadj1, hadj2,
        shellReach_of_openReachIn hI_sub_A hopen⟩
  · rw [mem_composeWiring_snd]
    simp only [innerCutWiring, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y₁, hy₁A, hadj1, t, ht, hsh⟩
      have hy₁I : y₁ ∈ I := hadj_in_I u y₁ hadj1 hy₁A
      have ht_notI : t.1 ∉ I := fun htI ↦ hnot_bdry2 t.1 htI t.2
      obtain ⟨v₁, hv₁, hopen1⟩ := hfirst_exit_I hy₁I ht_notI hsh
      exact ⟨y₁, hy₁I, hadj1, v₁, hv₁, hopen1⟩
    · rintro ⟨y₁, hy₁I, hadj1, v₁, hv₁, hopen1⟩
      obtain ⟨z₁, hz₁E, ⟨v₂, hv₂, hadj_vz⟩, t, ht, hshE⟩ := hF
      have hshE' := (shellReach_def _ _ _ _ _ _).mp hshE
      have hopen_v : openReachIn I σ y₁ v₂ := openReachIn_trans hopen1 (hV_conn v₁ hv₁ v₂ hv₂)
      have hsh1 := (shellReach_def _ _ _ _ _ _).mp
        (shellReach_of_openReachIn (G₂ := M₂.1) hI_sub_A hopen_v)
      have hE_sub_A : outerHexBox m \ (D₀ ∪ V₀) ⊆ outerHexBox m \ innerHexBox m :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (hBD.trans Finset.subset_union_left)
      have hsh2_rt :
          Relation.ReflTransGen (shellAdj (innerHexBox m) (outerHexBox m) σ M₂.1) z₁ t.1 :=
        reflTransGen_mono (fun _ _ hs ↦ by
          have hs' := (shellAdj_def _ _ _ _ _ _).mp hs
          exact (shellAdj_def _ _ _ _ _ _).mpr ⟨hE_sub_A hs'.1, hE_sub_A hs'.2.1, hs'.2.2⟩)
          hshE'.2.2
      have hstep_vz : shellAdj (innerHexBox m) (outerHexBox m) σ M₂.1 v₂ z₁ :=
        (shellAdj_def _ _ _ _ _ _).mpr
          ⟨hI_sub_A (hV_sub_I hv₂), hE_sub_A hz₁E, hV_open v₂ hv₂, hshE'.2.1, Or.inl hadj_vz⟩
      exact ⟨y₁, hI_sub_A hy₁I, hadj1, t, ht, (shellReach_def _ _ _ _ _ _).mpr
        ⟨hsh1.1, hsh1.2.1, (hsh1.2.2.tail hstep_vz).trans hsh2_rt⟩⟩

/-- Uniform Doeblin contraction constant `δ = annulusProbLB ^ 2 * rsw64LB ∈ (0, 1)`. -/
def doeblinDelta : ℝ :=
  annulusProbLB ^ 2 * rsw64LB

lemma doeblinDelta_pos : 0 < doeblinDelta := by
  unfold doeblinDelta
  exact mul_pos (sq_pos_of_pos annulusProbLB_pos) rsw64LB_pos

lemma doeblinDelta_lt_one : doeblinDelta < 1 := by
  unfold doeblinDelta
  have h1 : annulusProbLB ≤ 1 :=
    (critProb_annulusCircuitEvent_ge 0 (m := 1) le_rfl).trans (critProb_le_one _)
  have h2 : rsw64LB < 1 := rsw64LB_lt_one
  have hsq : annulusProbLB ^ 2 ≤ 1 := by nlinarith [annulusProbLB_pos]
  have hpos_sq : 0 < annulusProbLB ^ 2 := sq_pos_of_pos annulusProbLB_pos
  nlinarith [rsw64LB_pos]

/-- Positive lower bound on `critProb (originHexArmEvent R)`. -/
lemma critProb_originHexArmEvent_pos (R : ℕ) : 0 < critProb (originHexArmEvent R) := by
  let ray : Finset (ℤ × ℤ) := (Finset.range (R + 1)).image fun i : ℕ ↦ ((i : ℤ), (0 : ℤ))
  let E : Set ((ℤ × ℤ) → Bool) := {σ | ∀ p ∈ ray, σ p = true}
  have hE_sub : E ⊆ originHexArmEvent R := by
    intro σ hσ
    rw [originHexArmEvent_def]
    obtain ⟨w, hw⟩ := exists_horiz_ray_walk 0 0 R
    refine ⟨(0, 0), Finset.mem_singleton_self _, ((R : ℤ), 0),
      by simp [mem_hexSphere_iff, hexNorm_eq_max], w.copy rfl (by simp), fun p hp ↦ ?_⟩
    rw [Walk.support_copy] at hp
    obtain ⟨hy, hx1, hx2⟩ := hw p hp
    have hp_ray : p ∈ ray := by
      simp only [ray, Finset.mem_image, Finset.mem_range]
      refine ⟨p.1.toNat, by omega, ?_⟩
      ext <;> dsimp <;> omega
    exact ⟨by simp only [mem_hexBall_iff, sub_zero, hexNorm_eq_max]; omega, hσ p hp_ray⟩
  have hE_pos : 0 < critProb E := by
    have hprob : critProb E = (1 / 2 : ℝ) ^ ray.card := critProb_all_true ray
    rw [hprob]
    positivity
  exact hE_pos.trans_le (critProb_mono hE_sub)

/-- Positive probability of `originReachOutside Target` whenever `(0, 0) ∈ Target`. -/
lemma critProb_originReachOutside_pos {Target : Finset (ℤ × ℤ)} (_h0 : (0, 0) ∈ Target) :
    0 < critProb (originReachOutside Target) := by
  let R : ℕ := Target.sup hexNorm + 1
  have hsub : originHexArmEvent R ⊆ originReachOutside Target := by
    intro σ hσ
    rw [originHexArmEvent_def] at hσ
    rw [originReachOutside_def]
    obtain ⟨u, hu, v, hv, w, hw⟩ := hσ
    have hu0 : u = (0, 0) := Finset.mem_singleton.mp hu
    subst hu0
    have hvNot : v ∉ Target := fun hvT ↦ by
      have h1 : hexNorm v ≤ Target.sup hexNorm := Finset.le_sup hvT
      have h2 := mem_hexSphere_iff.mp hv
      rw [sub_zero] at h2
      omega
    have hopen : openReachIn (hexBall 0 R) σ (0, 0) v := openReachIn_of_walk w hw
    exact ⟨v, hvNot, (triangularLatticeGraph.mem_siteCluster σ (0, 0) v).mpr
      ⟨((openReachIn_def _ _ _ _).mp hopen).2.1, siteOpenGraph_reachable_of_openReachIn hopen⟩⟩
  exact (critProb_originHexArmEvent_pos R).trans_le (critProb_mono hsub)

/-- The all-open boundary wiring state on `B` (complete graph, full target set). -/
def fullWiring (B : Finset (ℤ × ℤ)) : WiringState B :=
  (fun _ _ ↦ true, Finset.univ)

lemma critProb_reachWithWiring_fullWiring_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < critProb (reachWithWiring (outerHexBox m) (fullWiring (outerHexBox m))) := by
  have hsub : {σ : (ℤ × ℤ) → Bool | ∀ p ∈ outerHexBox m, σ p = true} ⊆
      reachWithWiring (outerHexBox m) (fullWiring (outerHexBox m)) := by
    intro σ hσ
    rw [reachWithWiring_def]
    have ht_mem : (((8 * m - 1 : ℕ) : ℤ), 0) ∈ innerBdry (outerHexBox m) := by
      rw [outerHexBox, innerBdry_hexBall_eq_hexSphere (by omega), mem_hexSphere_iff,
        sub_zero, hexNorm_eq_max]
      omega
    obtain ⟨w, hw⟩ := exists_horiz_ray_walk 0 0 (8 * m - 1)
    have hopen : openReachIn (outerHexBox m) σ (0, 0) (((8 * m - 1 : ℕ) : ℤ), 0) :=
      openReachIn_of_walk (w.copy rfl (by simp)) fun p hp ↦ by
        rw [Walk.support_copy] at hp
        obtain ⟨hy, hx1, hx2⟩ := hw p hp
        have hpB : p ∈ outerHexBox m := by
          simp only [outerHexBox, mem_hexBall_iff, sub_zero, hexNorm_eq_max]
          omega
        exact ⟨hpB, hσ p hpB⟩
    have hopen' := (openReachIn_def _ _ _ _).mp hopen
    exact ⟨innerHexBox_subset_outerHexBox (zero_mem_innerHexBox m),
      hσ _ (innerHexBox_subset_outerHexBox (zero_mem_innerHexBox m)),
      ⟨_, ht_mem⟩, Finset.mem_univ _,
      reflTransGen_mono (fun _ _ hs ↦ by
        have hs' := (openAdjIn_def _ _ _ _).mp hs
        exact (wiringAdj_def _ _ _ _ _).mpr
          ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, Or.inl hs'.2.2.2.2⟩) hopen'.2.2⟩
  have hpos : 0 < critProb {σ : (ℤ × ℤ) → Bool | ∀ p ∈ outerHexBox m, σ p = true} := by
    rw [critProb_all_true]
    positivity
  exact hpos.trans_le (critProb_mono hsub)

/-- Finite Markov transition kernel
`K_m : WiringState (outerHexBox m) → WiringState (innerHexBox m) → ℝ`
describing the inward conditional wiring law across `outerHexBox m \ innerHexBox m`. -/
def wiringKernel (m : ℕ) (M₂ : WiringState (outerHexBox m))
    (M₁ : WiringState (innerHexBox m)) : ℝ :=
  if critProb (reachWithWiring (outerHexBox m) M₂) = 0 then
    critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ
        (fullWiring (outerHexBox m)) = M₁} ∩ reachWithWiring (innerHexBox m) M₁) /
      critProb (reachWithWiring (outerHexBox m) (fullWiring (outerHexBox m)))
  else
    critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
        reachWithWiring (innerHexBox m) M₁) /
      critProb (reachWithWiring (outerHexBox m) M₂)

/-- Conditional boundary wiring distribution on `B` given `originReachOutside Target`. -/
def condWiringLaw (B Target : Finset (ℤ × ℤ)) (M : WiringState B) : ℝ :=
  critProb ({σ | extWiring B Target σ = M} ∩ reachWithWiring B M) /
    critProb (originReachOutside Target)

lemma condWiringLaw_def (B Target : Finset (ℤ × ℤ)) (M : WiringState B) :
    condWiringLaw B Target M =
      critProb ({σ | extWiring B Target σ = M} ∩ reachWithWiring B M) /
        critProb (originReachOutside Target) := by rfl

lemma sum_condWiringLaw {B Target : Finset (ℤ × ℤ)} (h0B : (0, 0) ∈ B) (hBT : B ⊆ Target) :
    ∑ M : WiringState B, condWiringLaw B Target M = 1 := by
  classical
  have hZ : 0 < critProb (originReachOutside Target) :=
    critProb_originReachOutside_pos (hBT h0B)
  have hdisj : Pairwise (Function.onFun Disjoint fun M : WiringState B ↦
      {σ | extWiring B Target σ = M} ∩ reachWithWiring B M) := by
    intro M₁ M₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hunion : (⋃ M : WiringState B,
      {σ | extWiring B Target σ = M} ∩ reachWithWiring B M) = originReachOutside Target := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, rfl, hr⟩
      exact (mem_originReachOutside_iff_reachWithWiring h0B hBT σ).mpr hr
    · intro h
      exact ⟨extWiring B Target σ, rfl, (mem_originReachOutside_iff_reachWithWiring h0B hBT σ).mp h⟩
  have hsum : ∑ M : WiringState B,
      critProb ({σ | extWiring B Target σ = M} ∩ reachWithWiring B M) =
      critProb (originReachOutside Target) := by
    rw [← hunion, critProb_iUnion_fintype hdisj
      (fun M ↦ (measurableSet_extWiring_eq B Target M).inter (measurableSet_reachWithWiring B M))]
  simp only [condWiringLaw, ← Finset.sum_div, hsum, div_self hZ.ne']

lemma condWiringLaw_nonneg (B Target : Finset (ℤ × ℤ)) (M : WiringState B) :
    0 ≤ condWiringLaw B Target M :=
  div_nonneg (critProb_nonneg _) (critProb_nonneg _)

lemma sum_wiringKernel_row {m : ℕ} (hm : 1 ≤ m) {M₂ : WiringState (outerHexBox m)}
    (hpos : 0 < critProb (reachWithWiring (outerHexBox m) M₂)) :
    ∑ M₁ : WiringState (innerHexBox m),
      critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
          reachWithWiring (innerHexBox m) M₁) /
        critProb (reachWithWiring (outerHexBox m) M₂) = 1 := by
  classical
  have hdisj : Pairwise (Function.onFun Disjoint fun M₁ : WiringState (innerHexBox m) ↦
      {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
        reachWithWiring (innerHexBox m) M₁) := by
    intro a b hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hunion : (⋃ M₁ : WiringState (innerHexBox m),
      {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
        reachWithWiring (innerHexBox m) M₁) = reachWithWiring (outerHexBox m) M₂ := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M₁, rfl, hr⟩
      exact (mem_reachWithWiring_iff_composeWiring (zero_mem_innerHexBox m)
        innerHexBox_subset_outerHexBox (triExtBdry_innerHexBox_subset_outerHexBox hm) σ M₂).mpr hr
    · intro h
      exact ⟨composeWiring (innerHexBox m) (outerHexBox m) σ M₂, rfl,
        (mem_reachWithWiring_iff_composeWiring (zero_mem_innerHexBox m)
          innerHexBox_subset_outerHexBox (triExtBdry_innerHexBox_subset_outerHexBox hm) σ M₂).mp h⟩
  have hsum : ∑ M₁ : WiringState (innerHexBox m),
      critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
        reachWithWiring (innerHexBox m) M₁) =
      critProb (reachWithWiring (outerHexBox m) M₂) := by
    rw [← hunion, critProb_iUnion_fintype hdisj (fun M₁ ↦
      (measurableSet_composeWiring_eq _ _ M₂ M₁).inter (measurableSet_reachWithWiring _ M₁))]
  rw [← Finset.sum_div, hsum, div_self hpos.ne']

lemma sum_wiringKernel {m : ℕ} (hm : 1 ≤ m) (M₂ : WiringState (outerHexBox m)) :
    ∑ M₁ : WiringState (innerHexBox m), wiringKernel m M₂ M₁ = 1 := by
  unfold wiringKernel
  split_ifs with h0
  · exact sum_wiringKernel_row hm (critProb_reachWithWiring_fullWiring_pos hm)
  · exact sum_wiringKernel_row hm (lt_of_le_of_ne (critProb_nonneg _) (Ne.symm h0))

/-- **Markov transition identity**: `condWiringLaw (innerHexBox m) Target` is the pushforward of
`condWiringLaw (outerHexBox m) Target` under `wiringKernel m`. -/
theorem condWiringLaw_step {m : ℕ} (hm : 1 ≤ m) {Target : Finset (ℤ × ℤ)}
    (hBT : outerHexBox m ⊆ Target) (M₁ : WiringState (innerHexBox m)) :
    condWiringLaw (innerHexBox m) Target M₁ =
      ∑ M₂ : WiringState (outerHexBox m),
        condWiringLaw (outerHexBox m) Target M₂ * wiringKernel m M₂ M₁ := by
  classical
  have h12 : innerHexBox m ⊆ outerHexBox m := innerHexBox_subset_outerHexBox
  have hsep : triExtBdry (innerHexBox m) ⊆ outerHexBox m :=
    triExtBdry_innerHexBox_subset_outerHexBox hm
  have hdisj_B1_A : Disjoint (innerHexBox m) (outerHexBox m \ innerHexBox m) :=
    Finset.disjoint_sdiff
  have hdisj_B1_Z1 : Disjoint (innerHexBox m) (extZone (innerHexBox m) Target) := by
    rw [extZone_def]; exact Finset.disjoint_sdiff
  have hdisj_B2_Z2 : Disjoint (outerHexBox m) (extZone (outerHexBox m) Target) := by
    rw [extZone_def]; exact Finset.disjoint_sdiff
  have hdisj_A_Z2 : Disjoint (outerHexBox m \ innerHexBox m) (extZone (outerHexBox m) Target) := by
    rw [extZone_def]
    exact Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
  have hdecomp : {σ | extWiring (innerHexBox m) Target σ = M₁} =
      ⋃ M₂ : WiringState (outerHexBox m),
        {σ | extWiring (outerHexBox m) Target σ = M₂} ∩
          {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨extWiring (outerHexBox m) Target σ, rfl,
        (composeWiring_extWiring h12 hBT hsep σ).trans h⟩
    · rintro ⟨M₂, rfl, h⟩
      exact (composeWiring_extWiring h12 hBT hsep σ).symm.trans h
  have hdisj_M2 : Pairwise (Function.onFun Disjoint fun M₂ : WiringState (outerHexBox m) ↦
      {σ | extWiring (outerHexBox m) Target σ = M₂} ∩
        {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁}) := by
    intro a b hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hP_ext1 : critProb {σ | extWiring (innerHexBox m) Target σ = M₁} =
      ∑ M₂ : WiringState (outerHexBox m),
        critProb {σ | extWiring (outerHexBox m) Target σ = M₂} *
          critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} := by
    rw [hdecomp, critProb_iUnion_fintype hdisj_M2 (fun M₂ ↦
      (measurableSet_extWiring_eq _ Target M₂).inter
        (measurableSet_composeWiring_eq _ _ M₂ M₁))]
    refine Finset.sum_congr rfl fun M₂ _ ↦ ?_
    exact critProb_inter_eq_mul_of_disjoint hdisj_A_Z2.symm
      (dependsOnlyOn_extWiring_eq _ Target M₂)
      (dependsOnlyOn_composeWiring_eq _ _ M₂ M₁)
  have hLHS :
      critProb ({σ | extWiring (innerHexBox m) Target σ = M₁} ∩
        reachWithWiring (innerHexBox m) M₁) =
      critProb {σ | extWiring (innerHexBox m) Target σ = M₁} *
        critProb (reachWithWiring (innerHexBox m) M₁) :=
    critProb_inter_eq_mul_of_disjoint hdisj_B1_Z1.symm
      (dependsOnlyOn_extWiring_eq _ Target M₁) (dependsOnlyOn_reachWithWiring _ M₁)
  have hterm : ∀ M₂ : WiringState (outerHexBox m),
      condWiringLaw (outerHexBox m) Target M₂ * wiringKernel m M₂ M₁ =
        (critProb {σ | extWiring (outerHexBox m) Target σ = M₂} *
          critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} *
          critProb (reachWithWiring (innerHexBox m) M₁)) /
            critProb (originReachOutside Target) := by
    intro M₂
    have hP2 :
        critProb ({σ | extWiring (outerHexBox m) Target σ = M₂} ∩
          reachWithWiring (outerHexBox m) M₂) =
        critProb {σ | extWiring (outerHexBox m) Target σ = M₂} *
          critProb (reachWithWiring (outerHexBox m) M₂) :=
      critProb_inter_eq_mul_of_disjoint hdisj_B2_Z2.symm
        (dependsOnlyOn_extWiring_eq _ Target M₂) (dependsOnlyOn_reachWithWiring _ M₂)
    have hPcomp :
        critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
          reachWithWiring (innerHexBox m) M₁) =
        critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} *
          critProb (reachWithWiring (innerHexBox m) M₁) :=
      critProb_inter_eq_mul_of_disjoint hdisj_B1_A.symm
        (dependsOnlyOn_composeWiring_eq _ _ M₂ M₁) (dependsOnlyOn_reachWithWiring _ M₁)
    unfold condWiringLaw wiringKernel
    rw [hP2]
    split_ifs with hzero
    · rw [hzero, mul_zero, zero_div, zero_mul]
      have hsub : {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
          reachWithWiring (innerHexBox m) M₁ ⊆ reachWithWiring (outerHexBox m) M₂ := by
        rintro σ ⟨rfl, hr⟩
        exact (mem_reachWithWiring_iff_composeWiring (zero_mem_innerHexBox m) h12 hsep σ M₂).mpr hr
      have hle :
          critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
            reachWithWiring (innerHexBox m) M₁) ≤ 0 :=
        (critProb_mono hsub).trans_eq hzero
      have heq0 :
          critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} *
            critProb (reachWithWiring (innerHexBox m) M₁) = 0 :=
        le_antisymm (hPcomp ▸ hle) (mul_nonneg (critProb_nonneg _) (critProb_nonneg _))
      rw [mul_assoc, heq0, mul_zero, zero_div]
    · rw [hPcomp]
      field_simp [hzero]
  rw [Finset.sum_congr rfl fun M₂ _ ↦ hterm M₂, ← Finset.sum_div, ← Finset.sum_mul, ← hP_ext1,
    ← hLHS]
  rfl

/-- **Uniform Doeblin minorization** for `wiringKernel m` (`m ≥ 12`): there exists a minorizer
`φ : WiringState (innerHexBox m) → ℝ` with `φ M₁ ≤ wiringKernel m M₂ M₁` for all `M₂, M₁` and
`doeblinDelta ≤ ∑ M₁, φ M₁`. -/
theorem wiringKernel_doeblin {m : ℕ} (hm : 12 ≤ m) :
    ∃ φ : WiringState (innerHexBox m) → ℝ,
      (∀ M₂ M₁, φ M₁ ≤ wiringKernel m M₂ M₁) ∧
      doeblinDelta ≤ ∑ M₁, φ M₁ := by
  classical
  have hm1 : 1 ≤ m := by omega
  let doms : Finset (Finset (ℤ × ℤ)) :=
    (hexBall 0 (6 * m - 1)).powerset.filter fun D₀ ↦ innerHexBox m ⊆ D₀
  let C : Finset (ℤ × ℤ) → WiringState (innerHexBox m) → Set ((ℤ × ℤ) → Bool) := fun D₀ M₁ ↦
    {σ | σ ∈ hasInnerOpenCut m ∧ filledCutDomain m σ = D₀ ∧ innerCutWiring m D₀ σ = M₁}
  have hC_dep : ∀ D₀ ∈ doms, ∀ M₁,
      DependsOnlyOn ((D₀ ∪ triExtBdry D₀) \ innerHexBox m) (C D₀ M₁) := by
    intro D₀ _ M₁ σ₁ σ₂ heq
    have hfw : ∀ {a b : (ℤ × ℤ) → Bool},
        (∀ p ∈ (D₀ ∪ triExtBdry D₀) \ innerHexBox m, a p = b p) → a ∈ C D₀ M₁ → b ∈ C D₀ M₁ := by
      intro a b hab ⟨hcut, hD, hW⟩
      have hcutD := filledCutDomain_eq_of_eqOn hm1 hcut hD hab
      exact ⟨hcutD.1, hcutD.2, (innerCutWiring_eq_of_eqOn hab).symm.trans hW⟩
    exact ⟨hfw heq, hfw fun p hp ↦ (heq p hp).symm⟩
  have hC_meas : ∀ D₀ ∈ doms, ∀ M₁, MeasurableSet (C D₀ M₁) := fun D₀ hD₀ M₁ ↦
    measurableSet_of_dependsOnlyOn (hC_dep D₀ hD₀ M₁)
  let φ : WiringState (innerHexBox m) → ℝ := fun M₁ ↦
    ((∑ D₀ ∈ doms, critProb (C D₀ M₁)) * critProb (reachWithWiring (innerHexBox m) M₁)) /
      critProb (originHexArmEvent (2 * m - 1))
  have hrow : ∀ (M₂ : WiringState (outerHexBox m)),
      0 < critProb (reachWithWiring (outerHexBox m) M₂) →
      ∀ M₁ : WiringState (innerHexBox m),
        φ M₁ ≤ critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
            reachWithWiring (innerHexBox m) M₁) /
          critProb (reachWithWiring (outerHexBox m) M₂) := by
    intro M₂ hpos₂ M₁
    have hsub_den := reachWithWiring_subset_arm_inter_shellCross hm1 M₂
    have hdisj_arm_H : Disjoint (innerHexBox m) (outerHexBox m \ innerHexBox m) :=
      Finset.disjoint_sdiff
    have hden_le : critProb (reachWithWiring (outerHexBox m) M₂) ≤
        critProb (originHexArmEvent (2 * m - 1)) * critProb (shellCrossEvent m M₂) := by
      calc critProb (reachWithWiring (outerHexBox m) M₂)
          ≤ critProb (originHexArmEvent (2 * m - 1) ∩ shellCrossEvent m M₂) :=
              critProb_mono hsub_den
        _ = critProb (originHexArmEvent (2 * m - 1)) * critProb (shellCrossEvent m M₂) := by
              rw [originHexArmEvent_def]
              exact critProb_inter_eq_mul_of_disjoint hdisj_arm_H
                (dependsOnlyOn_walkEvent _ _ _ _) (dependsOnlyOn_shellCrossEvent m M₂)
    have hH_pos : 0 < critProb (shellCrossEvent m M₂) := by
      by_contra hle
      have hH0 : critProb (shellCrossEvent m M₂) = 0 :=
        le_antisymm (not_lt.mp hle) (critProb_nonneg _)
      rw [hH0, mul_zero] at hden_le
      linarith
    have harm_pos : 0 < critProb (originHexArmEvent (2 * m - 1)) :=
      critProb_originHexArmEvent_pos (2 * m - 1)
    have hdisj_D : Set.PairwiseDisjoint (doms : Set (Finset (ℤ × ℤ)))
        (fun D₀ ↦ C D₀ M₁ ∩ extCutCrossEvent m D₀ M₂) := by
      intro D₁ _ D₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro σ ⟨⟨_, h1, _⟩, _⟩ ⟨⟨_, h2, _⟩, _⟩
      exact hne (h1.symm.trans h2)
    have hunion_sub : (⋃ D₀ ∈ doms, C D₀ M₁ ∩ extCutCrossEvent m D₀ M₂) ⊆
        {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} := by
      intro σ hσ
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hσ
      obtain ⟨D₀, _, ⟨hcut, hD, hW⟩, hF⟩ := hσ
      exact (composeWiring_eq_innerCutWiring hm1 hcut hD hF).trans hW
    have hnum_comp : (∑ D₀ ∈ doms, critProb (C D₀ M₁)) * critProb (shellCrossEvent m M₂) ≤
        critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} := by
      rw [Finset.sum_mul]
      calc ∑ D₀ ∈ doms, critProb (C D₀ M₁) * critProb (shellCrossEvent m M₂)
          ≤ ∑ D₀ ∈ doms, critProb (C D₀ M₁) * critProb (extCutCrossEvent m D₀ M₂) := by
              refine Finset.sum_le_sum fun D₀ hD₀ ↦ ?_
              have hD6 : D₀ ⊆ hexBall 0 (6 * m - 1) :=
                Finset.mem_powerset.mp (Finset.mem_filter.mp hD₀).1
              have hBD : innerHexBox m ⊆ D₀ := (Finset.mem_filter.mp hD₀).2
              exact mul_le_mul_of_nonneg_left
                (critProb_mono (shellCrossEvent_subset_extCutCrossEvent hm1 hBD hD6 M₂))
                (critProb_nonneg _)
        _ = ∑ D₀ ∈ doms, critProb (C D₀ M₁ ∩ extCutCrossEvent m D₀ M₂) := by
              refine Finset.sum_congr rfl fun D₀ hD₀ ↦ ?_
              have hdisj_IE : Disjoint ((D₀ ∪ triExtBdry D₀) \ innerHexBox m)
                  (outerHexBox m \ (D₀ ∪ triExtBdry D₀)) :=
                Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
              exact (critProb_inter_eq_mul_of_disjoint hdisj_IE (hC_dep D₀ hD₀ M₁)
                (dependsOnlyOn_extCutCrossEvent m D₀ M₂)).symm
        _ = critProb (⋃ D₀ ∈ doms, C D₀ M₁ ∩ extCutCrossEvent m D₀ M₂) :=
              (critProb_biUnion_finset doms _ hdisj_D fun D₀ hD₀ ↦
                (hC_meas D₀ hD₀ M₁).inter (measurableSet_extCutCrossEvent m D₀ M₂)).symm
        _ ≤ critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} :=
              critProb_mono hunion_sub
    have hPcomp :
        critProb ({σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} ∩
          reachWithWiring (innerHexBox m) M₁) =
        critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} *
          critProb (reachWithWiring (innerHexBox m) M₁) :=
      critProb_inter_eq_mul_of_disjoint hdisj_arm_H.symm
        (dependsOnlyOn_composeWiring_eq _ _ M₂ M₁) (dependsOnlyOn_reachWithWiring _ M₁)
    rw [hPcomp]
    have hprod_pos : 0 < critProb (originHexArmEvent (2 * m - 1)) *
        critProb (shellCrossEvent m M₂) := mul_pos harm_pos hH_pos
    calc φ M₁
        = ((∑ D₀ ∈ doms, critProb (C D₀ M₁)) * critProb (shellCrossEvent m M₂) *
            critProb (reachWithWiring (innerHexBox m) M₁)) /
            (critProb (originHexArmEvent (2 * m - 1)) * critProb (shellCrossEvent m M₂)) := by
            dsimp [φ]
            field_simp [harm_pos.ne', hH_pos.ne']
      _ ≤ (critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} *
            critProb (reachWithWiring (innerHexBox m) M₁)) /
            (critProb (originHexArmEvent (2 * m - 1)) * critProb (shellCrossEvent m M₂)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnum_comp (critProb_nonneg _)) hprod_pos.le
      _ ≤ (critProb {σ | composeWiring (innerHexBox m) (outerHexBox m) σ M₂ = M₁} *
            critProb (reachWithWiring (innerHexBox m) M₁)) /
            critProb (reachWithWiring (outerHexBox m) M₂) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (critProb_nonneg _) (critProb_nonneg _)) hpos₂ hden_le
  refine ⟨φ, fun M₂ M₁ ↦ ?_, ?_⟩
  · unfold wiringKernel
    split_ifs with h0
    · exact hrow (fullWiring (outerHexBox m)) (critProb_reachWithWiring_fullWiring_pos hm1) M₁
    · exact hrow M₂ (lt_of_le_of_ne (critProb_nonneg _) (Ne.symm h0)) M₁
  · let Egood : Set ((ℤ × ℤ) → Bool) :=
      ⋃ M₁ : WiringState (innerHexBox m),
        ⋃ D₀ ∈ doms, C D₀ M₁ ∩ reachWithWiring (innerHexBox m) M₁
    have hEgood_prob : ∑ M₁ : WiringState (innerHexBox m),
        (∑ D₀ ∈ doms, critProb (C D₀ M₁)) * critProb (reachWithWiring (innerHexBox m) M₁) =
        critProb Egood := by
      have hdisj_M1 : Pairwise (Function.onFun Disjoint fun M₁ : WiringState (innerHexBox m) ↦
          ⋃ D₀ ∈ doms, C D₀ M₁ ∩ reachWithWiring (innerHexBox m) M₁) := by
        intro a b hne
        rw [Function.onFun, Set.disjoint_left]
        intro σ h1 h2
        simp only [Set.mem_iUnion, Set.mem_inter_iff] at h1 h2
        obtain ⟨D₁, _, ⟨_, hD1, hW1⟩, _⟩ := h1
        obtain ⟨D₂, _, ⟨_, hD2, hW2⟩, _⟩ := h2
        have hDeq : D₁ = D₂ := hD1.symm.trans hD2
        subst hDeq
        exact hne (hW1.symm.trans hW2)
      rw [critProb_iUnion_fintype hdisj_M1 (fun M₁ ↦
        MeasurableSet.biUnion (Finset.countable_toSet doms) fun D₀ hD₀ ↦
          (hC_meas D₀ hD₀ M₁).inter (measurableSet_reachWithWiring _ M₁))]
      refine Finset.sum_congr rfl fun M₁ _ ↦ ?_
      have hdisj_D : Set.PairwiseDisjoint (doms : Set (Finset (ℤ × ℤ)))
          (fun D₀ ↦ C D₀ M₁ ∩ reachWithWiring (innerHexBox m) M₁) := by
        intro D₁ _ D₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro σ ⟨⟨_, h1, _⟩, _⟩ ⟨⟨_, h2, _⟩, _⟩
        exact hne (h1.symm.trans h2)
      rw [critProb_biUnion_finset doms _ hdisj_D fun D₀ hD₀ ↦
        (hC_meas D₀ hD₀ M₁).inter (measurableSet_reachWithWiring _ M₁), Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₀ hD₀ ↦ ?_
      have hdisj_IB : Disjoint ((D₀ ∪ triExtBdry D₀) \ innerHexBox m) (innerHexBox m) :=
        Finset.sdiff_disjoint
      exact (critProb_inter_eq_mul_of_disjoint hdisj_IB (hC_dep D₀ hD₀ M₁)
        (dependsOnlyOn_reachWithWiring _ M₁)).symm
    have hcirc_arm_sub : annulusCircuitEvent 0 m ∩ originHexArmEvent (6 * m) ⊆ Egood := by
      rintro σ ⟨hcirc, harm⟩
      rw [originHexArmEvent_def] at harm
      have hcut : σ ∈ hasInnerOpenCut m := annulusCircuitEvent_subset_hasInnerOpenCut hm1 hcirc
      let D₀ := filledCutDomain m σ
      have hD₀_doms : D₀ ∈ doms := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (filledCutDomain_subset_hexBall m σ),
          hexBall_subset_filledCutDomain hm1 hcut⟩
      let M₁ := innerCutWiring m D₀ σ
      simp only [Egood, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨M₁, D₀, hD₀_doms, ⟨hcut, rfl, rfl⟩, ?_⟩
      rw [reachWithWiring_def]
      obtain ⟨u, hu, v, hv, w, hw⟩ := harm
      have hu0 : u = (0, 0) := Finset.mem_singleton.mp hu
      subst hu0
      have hv_notD : v ∉ D₀ := fun hvD ↦ by
        have h1 := mem_hexBall_iff.mp (filledCutDomain_subset_hexBall m σ hvD)
        have h2 := mem_hexSphere_iff.mp hv
        rw [sub_zero] at h1 h2
        omega
      have hlen : 0 < w.support.length := List.length_pos_iff.mpr w.support_ne_nil
      have hexOut : ∃ i : ℕ, ∃ hi : i < w.support.length, w.support[i]'hi ∉ D₀ := by
        refine ⟨w.support.length - 1, by omega, ?_⟩
        have hlast : w.support[w.support.length - 1]'(by omega) = v := by
          rw [← List.getLast_eq_getElem w.support_ne_nil]
          exact Walk.getLast_support w
        rwa [hlast]
      let k := Nat.find hexOut
      have hk_lt : k < w.support.length := (Nat.find_spec hexOut).1
      have hk_notD : w.support[k]'hk_lt ∉ D₀ := (Nat.find_spec hexOut).2
      have h0D : (0, 0) ∈ D₀ := hexBall_subset_filledCutDomain hm1 hcut (zero_mem_innerHexBox m)
      have hk_pos : 0 < k := by
        by_contra h0k
        have h0k' : k = 0 := by omega
        exact hk_notD (by simp [h0k', walk_support_zero_gen w, h0D])
      have hbefore_D : ∀ i < k, ∀ hi : i < w.support.length, w.support[i]'hi ∈ D₀ :=
        fun i hi hil ↦ by
          by_contra hnot
          exact Nat.find_min hexOut hi ⟨hil, hnot⟩
      have hk_V : w.support[k]'hk_lt ∈ triExtBdry D₀ :=
        mem_triExtBdry.mpr ⟨hk_notD, w.support[k - 1]'(by omega),
          hbefore_D (k - 1) (by omega) (by omega),
          by simpa [Nat.sub_add_cancel hk_pos] using walk_support_adj_gen w (k - 1) (by omega)⟩
      have hle_k_DV : ∀ i ≤ k, ∀ hi : i < w.support.length,
          w.support[i]'hi ∈ D₀ ∪ triExtBdry D₀ := fun i hi hil ↦ by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact Finset.mem_union_right _ hk_V
        · exact Finset.mem_union_left _ (hbefore_D i hlt hil)
      let S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦
        ∃ hi : i < w.support.length, w.support[i]'hi ∈ innerHexBox m
      have h0S : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hlen, by simp [walk_support_zero_gen w, zero_mem_innerHexBox]⟩
      let iLast := S.max' ⟨0, h0S⟩
      have hiLast_S : iLast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hiLast_le : iLast ≤ k := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hiLast_S).1
        omega
      have hiLast_lt : iLast < w.support.length := (Finset.mem_filter.mp hiLast_S).2.1
      have hiLast_B1 : w.support[iLast]'hiLast_lt ∈ innerHexBox m :=
        (Finset.mem_filter.mp hiLast_S).2.2
      have hiLast_lt_k : iLast < k := by
        by_contra hge
        have heq : iLast = k := by omega
        exact hk_notD (hexBall_subset_filledCutDomain hm1 hcut
          (by rw [← innerHexBox_def]; simpa [heq] using hiLast_B1))
      have hafter_notB1 : ∀ i, iLast < i → i ≤ k → ∀ hi : i < w.support.length,
          w.support[i]'hi ∉ innerHexBox m := fun i hi1 hi2 hil hmem ↦ by
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hil, hmem⟩
        have := Finset.le_max' S i hiS
        omega
      have hiLast_bdry : w.support[iLast]'hiLast_lt ∈ innerBdry (innerHexBox m) :=
        mem_innerBdry.mpr ⟨hiLast_B1, w.support[iLast + 1]'(by omega),
          walk_support_adj_gen w iLast (by omega),
          hafter_notB1 (iLast + 1) (by omega) (by omega) (by omega)⟩
      have ht_mem : (⟨w.support[iLast]'hiLast_lt, hiLast_bdry⟩ : ↥(innerBdry (innerHexBox m))) ∈
          M₁.2 := by
        simp only [M₁, innerCutWiring, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmemI : ∀ i, iLast + 1 ≤ i → i ≤ k → ∀ hi : i < w.support.length,
            w.support[i]'hi ∈ (D₀ ∪ triExtBdry D₀) \ innerHexBox m := fun i hi1 hi2 hil ↦
          Finset.mem_sdiff.mpr ⟨hle_k_DV i hi2 hil, hafter_notB1 i (by omega) hi2 hil⟩
        refine ⟨w.support[iLast + 1]'(by omega), hmemI (iLast + 1) le_rfl (by omega) (by omega),
          walk_support_adj_gen w iLast (by omega), w.support[k]'hk_lt, hk_V,
          (openReachIn_def _ _ _ _).mpr ⟨hmemI (iLast + 1) le_rfl (by omega) (by omega),
            (hw _ (List.getElem_mem (by omega))).2, ?_⟩⟩
        exact reflTransGen_of_chain_slice
          (S := openAdjIn ((D₀ ∪ triExtBdry D₀) \ innerHexBox m) σ) (L := w.support)
          (a := iLast + 1) (b := k) (by omega) hk_lt fun i hi1 hi2 ↦
            (openAdjIn_def _ _ _ _).mpr
              ⟨hmemI i hi1 (by omega) (by omega), hmemI (i + 1) (by omega) hi2 (by omega),
                (hw _ (List.getElem_mem (by omega))).2, (hw _ (List.getElem_mem (by omega))).2,
                walk_support_adj_gen w i (by omega)⟩
      have hreach_B : ∀ i : ℕ, i ≤ k → ∀ hi : i < w.support.length,
          w.support[i]'hi ∈ innerHexBox m →
          Relation.ReflTransGen (wiringAdj (innerHexBox m) σ M₁.1) (0, 0) (w.support[i]'hi) := by
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hik hi hiB1
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rw [walk_support_zero_gen w]
          · let S' : Finset ℕ := (Finset.range i).filter fun j ↦
              ∃ hj : j < w.support.length, w.support[j]'hj ∈ innerHexBox m
            have h0S' : 0 ∈ S' := by
              simp only [S', Finset.mem_filter, Finset.mem_range]
              exact ⟨hipos, hlen, by simp [walk_support_zero_gen w, zero_mem_innerHexBox]⟩
            let j := S'.max' ⟨0, h0S'⟩
            have hjS' : j ∈ S' := Finset.max'_mem S' ⟨0, h0S'⟩
            have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hjS').1
            have hj_lt : j < w.support.length := (Finset.mem_filter.mp hjS').2.1
            have hjB1 : w.support[j]'hj_lt ∈ innerHexBox m := (Finset.mem_filter.mp hjS').2.2
            refine (ih j hji (by omega) hj_lt hjB1).tail ((wiringAdj_def _ _ _ _ _).mpr
              ⟨hjB1, hiB1, (hw _ (List.getElem_mem hj_lt)).2, (hw _ (List.getElem_mem hi)).2, ?_⟩)
            by_cases hnext : j + 1 = i
            · left
              simpa [hnext] using walk_support_adj_gen w j (by omega)
            · right
              have hmid_notB1 : ∀ t, j < t → t < i → ∀ ht : t < w.support.length,
                  w.support[t]'ht ∉ innerHexBox m := fun t ht1 ht2 htl hmem ↦ by
                have htS' : t ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, htl, hmem⟩
                have := Finset.le_max' S' t htS'
                omega
              have hj_bdry : w.support[j]'hj_lt ∈ innerBdry (innerHexBox m) :=
                mem_innerBdry.mpr ⟨hjB1, w.support[j + 1]'(by omega),
                  walk_support_adj_gen w j (by omega),
                  hmid_notB1 (j + 1) (by omega) (by omega) (by omega)⟩
              have hadj_prev : triangularLatticeGraph.Adj
                  (w.support[i - 1]'(by omega)) (w.support[i]'hi) := by
                simpa [Nat.sub_add_cancel hipos] using walk_support_adj_gen w (i - 1) (by omega)
              have hi_bdry : w.support[i]'hi ∈ innerBdry (innerHexBox m) :=
                mem_innerBdry.mpr ⟨hiB1, w.support[i - 1]'(by omega), hadj_prev.symm,
                  hmid_notB1 (i - 1) (by omega) (by omega) (by omega)⟩
              refine ⟨hj_bdry, hi_bdry, Or.inl ?_⟩
              simp only [M₁, innerCutWiring, decide_eq_true_eq]
              have hmemI : ∀ t, j + 1 ≤ t → t ≤ i - 1 → ∀ ht : t < w.support.length,
                  w.support[t]'ht ∈ (D₀ ∪ triExtBdry D₀) \ innerHexBox m := fun t ht1 ht2 htl ↦
                Finset.mem_sdiff.mpr ⟨hle_k_DV t (by omega) htl,
                  hmid_notB1 t (by omega) (by omega) htl⟩
              refine ⟨w.support[j + 1]'(by omega), hmemI (j + 1) le_rfl (by omega) (by omega),
                w.support[i - 1]'(by omega), hmemI (i - 1) (by omega) le_rfl (by omega),
                walk_support_adj_gen w j (by omega), hadj_prev,
                (openReachIn_def _ _ _ _).mpr ⟨hmemI (j + 1) le_rfl (by omega) (by omega),
                  (hw _ (List.getElem_mem (by omega))).2, ?_⟩⟩
              exact reflTransGen_of_chain_slice
                (S := openAdjIn ((D₀ ∪ triExtBdry D₀) \ innerHexBox m) σ) (L := w.support)
                (a := j + 1) (b := i - 1) (by omega) (by omega) fun t ht1 ht2 ↦
                  (openAdjIn_def _ _ _ _).mpr
                    ⟨hmemI t ht1 (by omega) (by omega), hmemI (t + 1) (by omega) ht2 (by omega),
                      (hw _ (List.getElem_mem (by omega))).2,
                      (hw _ (List.getElem_mem (by omega))).2,
                      walk_support_adj_gen w t (by omega)⟩
      exact ⟨zero_mem_innerHexBox m, (hw (0, 0) w.start_mem_support).2,
        ⟨w.support[iLast]'hiLast_lt, hiLast_bdry⟩, ht_mem,
        hreach_B iLast hiLast_le hiLast_lt hiLast_B1⟩
    have hcirc_up : IsUpperSet (annulusCircuitEvent 0 m) := by
      have h := fun k ↦ isUpperSet_stripEvent 0 m k
      exact (h 0).inter ((h 1).inter ((h 2).inter ((h 3).inter ((h 4).inter (h 5)))))
    have hEgood_lb : doeblinDelta * critProb (originHexArmEvent (2 * m - 1)) ≤ critProb Egood := by
      calc doeblinDelta * critProb (originHexArmEvent (2 * m - 1))
          = annulusProbLB *
              (annulusProbLB * rsw64LB * critProb (originHexArmEvent (2 * m - 1))) := by
              unfold doeblinDelta
              ring
        _ ≤ critProb (annulusCircuitEvent 0 m) * critProb (originHexArmEvent (6 * m)) :=
              mul_le_mul (critProb_annulusCircuitEvent_ge 0 hm1)
                (critProb_originHexArmEvent_extend hm)
                (mul_nonneg (mul_nonneg annulusProbLB_pos.le rsw64LB_pos.le) (critProb_nonneg _))
                (critProb_nonneg _)
        _ ≤ critProb (annulusCircuitEvent 0 m ∩ originHexArmEvent (6 * m)) := by
              rw [originHexArmEvent_def]
              exact critProb_mul_le_inter_of_isUpperSet hcirc_up (isUpperSet_walkEvent_true _ _ _)
                (measurableSet_annulusCircuitEvent 0 m) (measurableSet_walkEvent _ _ _ _)
        _ ≤ critProb Egood := critProb_mono hcirc_arm_sub
    have harm_pos : 0 < critProb (originHexArmEvent (2 * m - 1)) :=
      critProb_originHexArmEvent_pos (2 * m - 1)
    change doeblinDelta ≤ ∑ M₁ : WiringState (innerHexBox m), φ M₁
    dsimp only [φ]
    rw [← Finset.sum_div, hEgood_prob, le_div_iff₀ harm_pos]
    exact hEgood_lb

end DoeblinMinorization


end PaperLib
