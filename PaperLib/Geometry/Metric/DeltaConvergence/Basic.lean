module

public import PaperLib.Geometry.Metric.CATSpace
public import PaperLib.Geometry.Metric.HadamardProximal.AsymptoticCenter

import PaperLib.Geometry.Hyperbolic.Horoconvex

/-!
# $\Delta$-Convergence in Hadamard Spaces

This module extends canonical `Metric.DeltaConverges` (from
`PaperLib.Geometry.Metric.HadamardProximal.AsymptoticCenter`) with bridges to the `CATSpace`
asymptotic-center functionals, shift-invariance lemmas, $\omega_\Delta$-cluster sets,
$\Delta$-closed sets, and the Kirk--Panyanak and Dhompongsa--Panyanak theorems on Hadamard
(complete $\mathrm{CAT}(0)$) spaces.

## Main definitions

- `PaperLib.Metric.omegaDelta`: the $\Delta$-cluster set $\omega_\Delta(u)$ of $\Delta$-limits of
  subsequences of `u`.
- `PaperLib.Metric.IsDeltaClosed`: sequential $\Delta$-closedness of a subset `C : Set X`.

## Main results

- `PaperLib.Metric.asymptoticCenterSet_eq_asymptoticCenterOn`,
  `PaperLib.Metric.deltaConverges_iff_asymptoticCenterOn`: bridges between `asymptoticCenterSet`
  and `asymptoticCenterOn`, and between `Metric.DeltaConverges` and `asymptoticCenterOn`.
- `PaperLib.Metric.asymptoticLimsup_comp_le`, `PaperLib.Metric.asymptoticLimsup_add_nat`,
  `PaperLib.Metric.asymptoticRadiusOn_add_nat`, `PaperLib.Metric.asymptoticCenterOn_add_nat`,
  `PaperLib.Metric.asymptoticCenterSet_add_nat`, `PaperLib.Metric.deltaConverges_add_nat`,
  `PaperLib.Metric.deltaConverges_add_nat_iff`: subsequence monotonicity and shift invariance.
- `PaperLib.Metric.deltaConverges_asymptoticCenterOn_eq`,
  `PaperLib.Metric.deltaConverges_asymptoticCenterOn_self`,
  `PaperLib.Metric.deltaConverges_asymptoticLimsup_le`, `PaperLib.Metric.deltaConverges_const`:
  asymptotic-center and constant-sequence API for `Metric.DeltaConverges`.
- `PaperLib.Metric.mem_omegaDelta_iff`, `PaperLib.Metric.mem_omegaDelta_of_deltaConverges`,
  `PaperLib.Metric.omegaDelta_subseq_subset`, `PaperLib.Metric.isDeltaClosed_iff`,
  `PaperLib.Metric.isDeltaClosed_empty`, `PaperLib.Metric.isDeltaClosed_univ`,
  `PaperLib.Metric.IsDeltaClosed.inter`, `PaperLib.Metric.isDeltaClosed_iInter`,
  `PaperLib.Metric.IsDeltaClosed.isClosed`: calculus of $\omega_\Delta$ and $\Delta$-closed sets.
- `PaperLib.Metric.deltaConverges_iff_mem_asymptoticCenterOn`,
  `PaperLib.Metric.deltaConverges_of_forall_subseq_asymptoticLimsup_le`: Hadamard-space
  characterizations of $\Delta$-convergence.
- `PaperLib.Metric.exists_subseq_deltaConverges`, `PaperLib.Metric.nonempty_omegaDelta`:
  Kirk--Panyanak subsequence lemma and nonemptiness of $\omega_\Delta$.
- `PaperLib.Metric.eq_of_isBounded_of_tendsto_dist`: Dhompongsa--Panyanak asymptotic-center
  coincidence lemma in $\mathrm{CAT}(0)$ spaces.
- `PaperLib.Metric.isDeltaClosed_of_isClosed_of_isGeodesicallyConvex`,
  `PaperLib.Metric.isDeltaClosed_closedBall`: $\Delta$-closedness of closed geodesically convex
  sets and closed balls in Hadamard spaces.
- `PaperLib.Metric.not_deltaConverges_alternating_euclideanSpace_fin_two`,
  `PaperLib.Metric.single_mem_omegaDelta_alternating_euclideanSpace_fin_two`: separation of unique
  global asymptotic centers from $\Delta$-convergence on `EuclideanSpace ℝ (Fin 2)`.

## References

- T. C. Lim, *Remarks on some fixed point theorems*, Proc. Amer. Math. Soc. **60** (1976),
  179–182, `doi:10.1090/s0002-9939-1976-0423139-x`.
- W. A. Kirk and B. Panyanak, *A concept of convergence in geodesic spaces*, Nonlinear Anal. **68**
  (2008), 3689–3696, `doi:10.1016/j.na.2007.04.011`.
- S. Dhompongsa and B. Panyanak, *On Δ-convergence theorems in CAT(0) spaces*, Comput. Math. Appl.
  **56** (2008), 2572–2579, `doi:10.1016/j.camwa.2008.05.036`.
- M. Bačák, *Convex Analysis and Optimization in Hadamard Spaces*, De Gruyter Series in
  Nonlinear Analysis and Applications **22**, Walter de Gruyter, Berlin, 2014,
  `doi:10.1515/9783110361629`.
-/

public section
open PaperLib.Geometry.Hyperbolic

namespace PaperLib.Metric

open _root_.Metric Filter Set
open scoped Topology

/-! ### 1. Bridges and Asymptotic Limsup Helpers -/

section AsymptoticHelpers

variable {X : Type*} [PseudoMetricSpace X]

private lemma isBoundedUnder_dist_seq {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u))
    (x : X) : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x
  exact isBoundedUnder_of ⟨R, fun n ↦ mem_closedBall'.1 (hR (mem_range_self n))⟩

private lemma isCoboundedUnder_dist_seq (u : ℕ → X) (x : X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) :=
  isCoboundedUnder_le_of_le atTop (fun _ ↦ dist_nonneg)

private lemma eventually_dist_lt_of_limsup_lt {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) {x : X} {r : ℝ}
    (hr : asymptoticLimsup x u < r) : ∀ᶠ n in atTop, dist x (u n) < r :=
  eventually_lt_of_limsup_lt hr (isBoundedUnder_dist_seq hbdd x)

private lemma asymptoticLimsup_le_of_ev_le {u : ℕ → X} {x : X} {r : ℝ}
    (h : ∀ᶠ n in atTop, dist x (u n) ≤ r) : asymptoticLimsup x u ≤ r :=
  limsup_le_of_le (isCoboundedUnder_dist_seq u x) h

/-- For a bounded sequence `u`, the two canonical asymptotic-center set constructions
`Metric.asymptoticCenterSet C u` and `Metric.asymptoticCenterOn C u` coincide. -/
theorem asymptoticCenterSet_eq_asymptoticCenterOn (C : Set X) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    asymptoticCenterSet C u = asymptoticCenterOn C u := by
  ext x
  exact mem_asymptoticCenterSet_iff_asymptoticRadius_eq hbdd

/-- Characterization of `Metric.DeltaConverges` in terms of `Metric.asymptoticCenterOn`. -/
theorem deltaConverges_iff_asymptoticCenterOn {u : ℕ → X} {z : X} :
    DeltaConverges u z ↔
      Bornology.IsBounded (Set.range u) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → asymptoticCenterOn Set.univ (u ∘ φ) = {z} := by
  rw [deltaConverges_iff]
  refine and_congr_right fun hbdd ↦ forall₂_congr fun φ _ ↦ ?_
  rw [asymptoticCenterSet_eq_asymptoticCenterOn Set.univ
    (hbdd.subset (Set.range_comp_subset_range _ _))]

/-- Passing to a subsequence never increases `Metric.asymptoticLimsup` for a bounded sequence. -/
theorem asymptoticLimsup_comp_le {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : X) :
    asymptoticLimsup x (u ∘ φ) ≤ asymptoticLimsup x u :=
  asymptoticRadius_subseq_le hφ hbdd x

/-- Shifting a bounded sequence by a fixed offset `k` leaves `Metric.asymptoticLimsup`
unchanged. -/
@[simp]
theorem asymptoticLimsup_add_nat {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u))
    (k : ℕ) (x : X) :
    asymptoticLimsup x (fun n ↦ u (n + k)) = asymptoticLimsup x u := by
  refine le_antisymm ?_ ?_
  · exact asymptoticLimsup_comp_le hbdd (fun a b hab ↦ Nat.add_lt_add_right hab k) x
  · have hbdd' : Bornology.IsBounded (Set.range (fun n ↦ u (n + k))) :=
      hbdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + k, rfl⟩)
    refine le_of_forall_pos_le_add fun ε hε ↦ asymptoticLimsup_le_of_ev_le ?_
    have hev := eventually_dist_lt_of_limsup_lt hbdd'
      (lt_add_of_pos_right (asymptoticLimsup x (fun n ↦ u (n + k))) hε)
    rw [eventually_atTop] at hev ⊢
    obtain ⟨N, hN⟩ := hev
    refine ⟨N + k, fun n hn ↦ ?_⟩
    have hlt := hN (n - k) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hlt
    exact hlt.le

/-- Shifting a bounded sequence by a fixed offset `k` leaves `Metric.asymptoticRadiusOn`
unchanged. -/
@[simp]
theorem asymptoticRadiusOn_add_nat (C : Set X) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) (k : ℕ) :
    asymptoticRadiusOn C (fun n ↦ u (n + k)) = asymptoticRadiusOn C u := by
  simp only [asymptoticRadiusOn_def, asymptoticLimsup_add_nat hbdd k]

/-- Shifting a bounded sequence by a fixed offset `k` leaves `Metric.asymptoticCenterOn`
unchanged. -/
@[simp]
theorem asymptoticCenterOn_add_nat (C : Set X) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) (k : ℕ) :
    asymptoticCenterOn C (fun n ↦ u (n + k)) = asymptoticCenterOn C u := by
  ext x
  simp only [mem_asymptoticCenterOn_iff, asymptoticLimsup_add_nat hbdd k,
    asymptoticRadiusOn_add_nat C hbdd k]

/-- Shifting a bounded sequence by a fixed offset `k` leaves `Metric.asymptoticCenterSet`
unchanged. -/
@[simp]
theorem asymptoticCenterSet_add_nat (C : Set X) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) (k : ℕ) :
    asymptoticCenterSet C (fun n ↦ u (n + k)) = asymptoticCenterSet C u := by
  have hbdd' : Bornology.IsBounded (Set.range (fun n ↦ u (n + k))) :=
    hbdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + k, rfl⟩)
  rw [asymptoticCenterSet_eq_asymptoticCenterOn C hbdd',
    asymptoticCenterSet_eq_asymptoticCenterOn C hbdd,
    asymptoticCenterOn_add_nat C hbdd k]

end AsymptoticHelpers

/-! ### 2. $\Delta$-Convergence Extensions, $\omega_\Delta$, and $\Delta$-Closed Sets -/

section DeltaConvergence

variable {X : Type*} [PseudoMetricSpace X]

/-- Every subsequence of a $\Delta$-convergent sequence has global asymptotic center `{z}`. -/
theorem deltaConverges_asymptoticCenterOn_eq {u : ℕ → X} {z : X} (h : DeltaConverges u z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    asymptoticCenterOn Set.univ (u ∘ φ) = {z} :=
  (deltaConverges_iff_asymptoticCenterOn.1 h).2 φ hφ

/-- A $\Delta$-convergent sequence has global asymptotic center `{z}`. -/
theorem deltaConverges_asymptoticCenterOn_self {u : ℕ → X} {z : X} (h : DeltaConverges u z) :
    asymptoticCenterOn Set.univ u = {z} :=
  deltaConverges_asymptoticCenterOn_eq h strictMono_id

/-- At any subsequence `u ∘ φ` of a $\Delta$-convergent sequence `u Δ→ z`, `z` minimizes
`Metric.asymptoticLimsup`. -/
theorem deltaConverges_asymptoticLimsup_le {u : ℕ → X} {z : X} (h : DeltaConverges u z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (y : X) :
    asymptoticLimsup z (u ∘ φ) ≤ asymptoticLimsup y (u ∘ φ) := by
  have hz_mem : z ∈ asymptoticCenterSet Set.univ (u ∘ φ) := by
    rw [h.2 φ hφ]; exact mem_singleton z
  exact hz_mem.2 y (mem_univ y)

/-- Shifting a $\Delta$-convergent sequence forward by `k` preserves $\Delta$-convergence. -/
theorem deltaConverges_add_nat {u : ℕ → X} {z : X} (h : DeltaConverges u z) (k : ℕ) :
    DeltaConverges (fun n ↦ u (n + k)) z :=
  h.subseq (φ := fun n ↦ n + k) (fun _ _ hab ↦ Nat.add_lt_add_right hab k)

/-- For a bounded sequence `u`, `n ↦ u (n + k)` $\Delta$-converges to `z` if and only if `u`
$\Delta$-converges to `z`. -/
theorem deltaConverges_add_nat_iff {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u))
    (k : ℕ) (z : X) :
    DeltaConverges (fun n ↦ u (n + k)) z ↔ DeltaConverges u z := by
  refine ⟨fun h ↦ ⟨hbdd, fun φ hφ ↦ ?_⟩, fun h ↦ deltaConverges_add_nat h k⟩
  have hbdd' : Bornology.IsBounded (Set.range (u ∘ φ)) :=
    hbdd.subset (Set.range_comp_subset_range _ _)
  have hψ : StrictMono (fun n ↦ φ (n + k) - k) := by
    intro a b hab
    have ha : k ≤ φ (a + k) := le_trans (Nat.le_add_left k a) (hφ.id_le (a + k))
    exact Nat.sub_lt_sub_right ha (hφ (Nat.add_lt_add_right hab k))
  have heq : (fun n ↦ (u ∘ φ) (n + k)) = (fun n ↦ u (n + k)) ∘ (fun n ↦ φ (n + k) - k) := by
    funext n
    dsimp only [Function.comp_def]
    have hn : k ≤ φ (n + k) := le_trans (Nat.le_add_left k n) (hφ.id_le (n + k))
    rw [Nat.sub_add_cancel hn]
  rw [← asymptoticCenterSet_add_nat Set.univ hbdd' k, heq]
  exact h.2 _ hψ

/-- The *$\Delta$-cluster set* `PaperLib.Metric.omegaDelta u` consisting of all $\Delta$-limits of
subsequences of `u`. -/
@[expose] def omegaDelta (u : ℕ → X) : Set X :=
  {z : X | ∃ φ : ℕ → ℕ, StrictMono φ ∧ DeltaConverges (u ∘ φ) z}

/-- Characterization of membership in `PaperLib.Metric.omegaDelta u`. -/
@[grind =]
theorem mem_omegaDelta_iff {u : ℕ → X} {z : X} :
    z ∈ omegaDelta u ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ DeltaConverges (u ∘ φ) z :=
  Iff.rfl

/-- If `u` $\Delta$-converges to `z`, then `z ∈ PaperLib.Metric.omegaDelta u`. -/
theorem mem_omegaDelta_of_deltaConverges {u : ℕ → X} {z : X} (h : DeltaConverges u z) :
    z ∈ omegaDelta u :=
  ⟨id, strictMono_id, h⟩

/-- The $\Delta$-cluster set of any subsequence is contained in that of the ambient sequence. -/
theorem omegaDelta_subseq_subset {u : ℕ → X} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    omegaDelta (u ∘ φ) ⊆ omegaDelta u := by
  rintro z ⟨ψ, hψ, hz⟩
  exact ⟨φ ∘ ψ, hφ.comp hψ, hz⟩

/-- A subset `C : Set X` is *$\Delta$-closed* if whenever a sequence in `C` $\Delta$-converges to
`z : X`, the limit `z` belongs to `C`. -/
@[expose] def IsDeltaClosed (C : Set X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄, (∀ n, u n ∈ C) → DeltaConverges u z → z ∈ C

/-- Characterization of `PaperLib.Metric.IsDeltaClosed`. -/
@[grind =]
theorem isDeltaClosed_iff {C : Set X} :
    IsDeltaClosed C ↔ ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄, (∀ n, u n ∈ C) → DeltaConverges u z → z ∈ C :=
  Iff.rfl

/-- The empty subset of a pseudometric space is $\Delta$-closed. -/
theorem isDeltaClosed_empty : IsDeltaClosed (∅ : Set X) := by
  intro u _ hu _
  exact hu 0

/-- The whole space `Set.univ` is $\Delta$-closed. -/
theorem isDeltaClosed_univ : IsDeltaClosed (Set.univ : Set X) :=
  fun _ _ _ _ ↦ mem_univ _

/-- The intersection of two $\Delta$-closed sets is $\Delta$-closed. -/
theorem IsDeltaClosed.inter {C₁ C₂ : Set X} (h₁ : IsDeltaClosed C₁) (h₂ : IsDeltaClosed C₂) :
    IsDeltaClosed (C₁ ∩ C₂) :=
  fun _ _ hu hz ↦ ⟨h₁ (fun n ↦ (hu n).1) hz, h₂ (fun n ↦ (hu n).2) hz⟩

/-- An arbitrary indexed intersection of $\Delta$-closed sets is $\Delta$-closed. -/
theorem isDeltaClosed_iInter {ι : Sort*} {C : ι → Set X} (hC : ∀ i, IsDeltaClosed (C i)) :
    IsDeltaClosed (⋂ i, C i) :=
  fun _ _ hu hz ↦ mem_iInter.2 fun i ↦ hC i (fun n ↦ mem_iInter.1 (hu n) i) hz

end DeltaConvergence

/-! ### 3. Metric-Space Implications -/

section MetricSpaceDelta

variable {X : Type*} [MetricSpace X]

/-- Any constant sequence in a metric space $\Delta$-converges to its value. -/
theorem deltaConverges_const (z : X) : DeltaConverges (fun _ : ℕ ↦ z) z :=
  DeltaConverges.of_tendsto tendsto_const_nhds

/-- Every $\Delta$-closed subset of a metric space is closed in the metric topology. -/
theorem IsDeltaClosed.isClosed {C : Set X} (hC : IsDeltaClosed C) : IsClosed C :=
  isSeqClosed_iff_isClosed.1 fun _ _ hu hlim ↦ hC hu (DeltaConverges.of_tendsto hlim)

end MetricSpaceDelta

/-! ### 4. Hadamard-Space $\Delta$-Convergence Theory -/

section HadamardDelta

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a Hadamard space, a bounded sequence `u` $\Delta$-converges to `z` if and only if `z` lies
in the global asymptotic center set of every subsequence of `u`. -/
theorem deltaConverges_iff_mem_asymptoticCenterOn {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) {z : X} :
    DeltaConverges u z ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → z ∈ asymptoticCenterOn Set.univ (u ∘ φ) := by
  rw [deltaConverges_iff_asymptoticCenterOn]
  refine ⟨fun h φ hφ ↦ by rw [h.2 φ hφ]; exact mem_singleton z, fun h ↦ ⟨hbdd, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨c, hc, huniq⟩ := TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn
    ⟨u 0, mem_univ _⟩ isClosed_univ isGeodesicallyConvex_univ
    (hbdd.subset (Set.range_comp_subset_range _ _))
  have hzc : z = c := huniq z (h φ hφ)
  subst hzc
  ext y
  exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hc⟩

/-- In a Hadamard space, a bounded sequence `u` $\Delta$-converges to `z` if `z` minimizes
`Metric.asymptoticLimsup · (u ∘ φ)` on `X` along every subsequence `u ∘ φ`. -/
theorem deltaConverges_of_forall_subseq_asymptoticLimsup_le {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) {z : X}
    (hmin : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : X,
      asymptoticLimsup z (u ∘ φ) ≤ asymptoticLimsup y (u ∘ φ)) :
    DeltaConverges u z := by
  rw [deltaConverges_iff_mem_asymptoticCenterOn hbdd]
  intro φ hφ
  refine ⟨mem_univ z, le_antisymm ?_
    (asymptoticRadiusOn_le_asymptoticLimsup
      (hbdd.subset (Set.range_comp_subset_range _ _)) (mem_univ z))⟩
  obtain ⟨c, hc, -⟩ := TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn
    ⟨u 0, mem_univ _⟩ isClosed_univ isGeodesicallyConvex_univ
    (hbdd.subset (Set.range_comp_subset_range _ _))
  exact (hmin φ hφ c).trans hc.2.le

end HadamardDelta

section SubseqHelpers

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def subseqInfRadius (v : ℕ → X) : ℝ :=
  sInf {r : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ r = asymptoticRadiusOn Set.univ (v ∘ ψ)}

private lemma bddBelow_subseqRadii (v : ℕ → X)
    (hbdd : Bornology.IsBounded (Set.range v)) :
    BddBelow
      {r : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ r = asymptoticRadiusOn Set.univ (v ∘ ψ)} :=
  ⟨0, by
    rintro _ ⟨ψ, _, rfl⟩
    exact asymptoticRadiusOn_nonneg ⟨v (ψ 0), mem_univ _⟩
      (hbdd.subset (Set.range_comp_subset_range _ _))⟩

private lemma subseqInfRadius_nonneg {v : ℕ → X} (hbdd : Bornology.IsBounded (Set.range v)) :
    0 ≤ subseqInfRadius v :=
  Real.sInf_nonneg <| by
    rintro _ ⟨ψ, _, rfl⟩
    exact asymptoticRadiusOn_nonneg ⟨v (ψ 0), mem_univ _⟩
      (hbdd.subset (Set.range_comp_subset_range _ _))

private lemma subseqInfRadius_le_asymptoticRadiusOn {v : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range v)) :
    subseqInfRadius v ≤ asymptoticRadiusOn Set.univ v :=
  csInf_le (bddBelow_subseqRadii v hbdd) ⟨id, strictMono_id, rfl⟩

private lemma subseqInfRadius_le_of_subseq {v : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range v)) {α : ℕ → ℕ} (hα : StrictMono α) :
    subseqInfRadius v ≤ asymptoticRadiusOn Set.univ (v ∘ α) :=
  csInf_le (bddBelow_subseqRadii v hbdd) ⟨α, hα, rfl⟩

private lemma exists_good_next_subseq {v : ℕ → X} (hbdd : Bornology.IsBounded (Set.range v))
    (k : ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ 1 ≤ ψ 0 ∧
      asymptoticRadiusOn Set.univ (v ∘ ψ) < subseqInfRadius v + 1 / (k + 1 : ℝ) := by
  have hne : {r : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      r = asymptoticRadiusOn Set.univ (v ∘ ψ)}.Nonempty :=
    ⟨asymptoticRadiusOn Set.univ v, id, strictMono_id, rfl⟩
  have hlt : subseqInfRadius v < subseqInfRadius v + 1 / (k + 1 : ℝ) :=
    lt_add_of_pos_right _ (by positivity)
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hr⟩ := (csInf_lt_iff (bddBelow_subseqRadii v hbdd) hne).1 hlt
  refine ⟨fun n ↦ ψ (n + 1), fun a b hab ↦ hψ (Nat.add_lt_add_right hab 1), ?_, ?_⟩
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (ψ 0)) (hψ zero_lt_one))
  · have hrad : asymptoticRadiusOn Set.univ (v ∘ fun n ↦ ψ (n + 1)) =
        asymptoticRadiusOn Set.univ (v ∘ ψ) :=
      asymptoticRadiusOn_add_nat Set.univ
        (hbdd.subset (Set.range_comp_subset_range _ _)) 1
    rwa [hrad]

end SubseqHelpers

section HadamardSubseq

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- **Kirk--Panyanak Subsequence Lemma**: every bounded sequence in a Hadamard space admits a
$\Delta$-convergent subsequence. -/
theorem exists_subseq_deltaConverges {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : X, DeltaConverges (u ∘ φ) z := by
  classical
  have hstep (g : ℕ → ℕ) (_hg : StrictMono g) (k : ℕ) :
      {ψ : ℕ → ℕ // StrictMono ψ ∧ 1 ≤ ψ 0 ∧
        asymptoticRadiusOn Set.univ ((u ∘ g) ∘ ψ) <
          subseqInfRadius (u ∘ g) + 1 / (k + 1 : ℝ)} := by
    have hg_bdd : Bornology.IsBounded (Set.range (u ∘ g)) :=
      hbdd.subset (Set.range_comp_subset_range _ _)
    let h := exists_good_next_subseq hg_bdd k
    exact ⟨Classical.choose h, Classical.choose_spec h⟩
  let tower : ℕ → {g : ℕ → ℕ // StrictMono g} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      let nxt := hstep prev.1 prev.2 k
      ⟨prev.1 ∘ nxt.1, prev.2.comp nxt.2.1⟩
  let δ : ℕ → ℕ := fun k ↦ (tower k).1 0
  have hδ_lt (k : ℕ) : δ k < δ (k + 1) :=
    (tower k).2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hstep (tower k).1 (tower k).2 k).2.2.1)
  have hδ : StrictMono δ := strictMono_nat_of_lt_succ hδ_lt
  let relComp (k : ℕ) : ℕ → {g : ℕ → ℕ // StrictMono g} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      let nxt := hstep (tower (k + m)).1 (tower (k + m)).2 (k + m)
      ⟨prev.1 ∘ nxt.1, prev.2.comp nxt.2.1⟩
  have hrel_eq (k m : ℕ) : (tower (k + m)).1 = (tower k).1 ∘ (relComp k m).1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (tower (k + m)).1 ∘
          (hstep (tower (k + m)).1 (tower (k + m)).2 (k + m)).1 =
        (tower k).1 ∘ ((relComp k m).1 ∘
          (hstep (tower (k + m)).1 (tower (k + m)).2 (k + m)).1)
      exact congrArg (· ∘ (hstep (tower (k + m)).1 (tower (k + m)).2 (k + m)).1) ih
  let β (k : ℕ) : ℕ → ℕ := fun m ↦ (relComp k m).1 0
  have hβ_lt (k m : ℕ) : β k m < β k (m + 1) :=
    (relComp k m).2
      (Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hstep (tower (k + m)).1 (tower (k + m)).2 (k + m)).2.2.1)
  have hβ (k : ℕ) : StrictMono (β k) := strictMono_nat_of_lt_succ (hβ_lt k)
  have hδ_tail (k m : ℕ) : δ (k + m) = (tower k).1 (β k m) := by
    change (tower (k + m)).1 0 = (tower k).1 ((relComp k m).1 0)
    rw [hrel_eq k m]
    rfl
  let z (k : ℕ) : X :=
    (TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn ⟨u 0, mem_univ _⟩
      isClosed_univ isGeodesicallyConvex_univ
      (hbdd.subset (Set.range_comp_subset_range (tower (k + 1)).1 u))).choose
  have hz_mem (k : ℕ) : z k ∈ asymptoticCenterOn Set.univ (u ∘ (tower (k + 1)).1) :=
    (TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn ⟨u 0, mem_univ _⟩
      isClosed_univ isGeodesicallyConvex_univ
      (hbdd.subset (Set.range_comp_subset_range (tower (k + 1)).1 u))).choose_spec.1
  have hcenter_tendsto : ∀ {α : ℕ → ℕ}, StrictMono α → ∀ {c : X},
      c ∈ asymptoticCenterOn Set.univ ((u ∘ δ) ∘ α) →
      Tendsto z atTop (𝓝 c) := by
    intro α hα c hc
    set w : ℕ → X := (u ∘ δ) ∘ α
    have hw_bdd : Bornology.IsBounded (Set.range w) :=
      hbdd.subset ((Set.range_comp_subset_range α (u ∘ δ)).trans
        (Set.range_comp_subset_range δ u))
    have hdist_sq (k : ℕ) :
        dist c (z k) ^ 2 ≤
          2 * asymptoticRadiusOn Set.univ u * (1 / (k + 1 : ℝ)) +
            (1 / (k + 1 : ℝ)) ^ 2 := by
      let γ : ℕ → ℕ := fun m ↦ β (k + 1) (α (m + (k + 1)) - (k + 1))
      have hγ : StrictMono γ := by
        refine (hβ (k + 1)).comp fun a b hab ↦ ?_
        have ha : k + 1 ≤ α (a + (k + 1)) :=
          le_trans (Nat.le_add_left (k + 1) a) (hα.id_le (a + (k + 1)))
        exact Nat.sub_lt_sub_right ha (hα (Nat.add_lt_add_right hab (k + 1)))
      have hw_tail : (fun m ↦ w (m + (k + 1))) = (u ∘ (tower (k + 1)).1) ∘ γ := by
        funext m
        dsimp only [w, γ, Function.comp_def]
        have hm : k + 1 ≤ α (m + (k + 1)) :=
          le_trans (Nat.le_add_left (k + 1) m) (hα.id_le (m + (k + 1)))
        rw [← hδ_tail (k + 1) (α (m + (k + 1)) - (k + 1)), Nat.add_sub_cancel' hm]
      have hk_bdd : Bornology.IsBounded (Set.range (u ∘ (tower k).1)) :=
        hbdd.subset (Set.range_comp_subset_range _ _)
      have hk1_bdd : Bornology.IsBounded (Set.range (u ∘ (tower (k + 1)).1)) :=
        hbdd.subset (Set.range_comp_subset_range _ _)
      set rk := subseqInfRadius (u ∘ (tower k).1)
      have hrk_nonneg : 0 ≤ rk := subseqInfRadius_nonneg hk_bdd
      have hrk_le_u : rk ≤ asymptoticRadiusOn Set.univ u := by
        calc rk ≤ asymptoticRadiusOn Set.univ (u ∘ (tower k).1) :=
              subseqInfRadius_le_asymptoticRadiusOn hk_bdd
          _ ≤ asymptoticRadiusOn Set.univ u := by
              rw [asymptoticRadiusOn_def, asymptoticRadiusOn_def]
              obtain ⟨c₀, hc₀, -⟩ := TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn
                ⟨u 0, mem_univ _⟩ isClosed_univ isGeodesicallyConvex_univ hbdd
              calc sInf ((fun x ↦ asymptoticLimsup x (u ∘ (tower k).1)) '' Set.univ)
                  ≤ asymptoticLimsup c₀ (u ∘ (tower k).1) :=
                    csInf_le ⟨0, by
                        rintro _ ⟨y, _, rfl⟩
                        exact asymptoticLimsup_nonneg hk_bdd y⟩
                      ⟨c₀, mem_univ c₀, rfl⟩
                _ ≤ asymptoticLimsup c₀ u :=
                    asymptoticLimsup_comp_le hbdd (tower k).2 c₀
                _ = asymptoticRadiusOn Set.univ u := hc₀.2
      have hw_tail_sub_k :
          (fun m ↦ w (m + (k + 1))) =
            (u ∘ (tower k).1) ∘ ((hstep (tower k).1 (tower k).2 k).1 ∘ γ) := by
        rw [hw_tail]; rfl
      have hrk_le_w : rk ≤ asymptoticLimsup c w := by
        calc rk ≤ asymptoticRadiusOn Set.univ (fun m ↦ w (m + (k + 1))) := by
              rw [hw_tail_sub_k]
              exact subseqInfRadius_le_of_subseq hk_bdd ((hstep _ _ k).2.1.comp hγ)
          _ = asymptoticRadiusOn Set.univ w :=
              asymptoticRadiusOn_add_nat Set.univ hw_bdd (k + 1)
          _ = asymptoticLimsup c w := hc.2.symm
      have hzk_lt : asymptoticLimsup (z k) w < rk + 1 / (k + 1 : ℝ) := by
        calc asymptoticLimsup (z k) w
            = asymptoticLimsup (z k) (fun m ↦ w (m + (k + 1))) :=
              (asymptoticLimsup_add_nat hw_bdd (k + 1) (z k)).symm
          _ ≤ asymptoticLimsup (z k) (u ∘ (tower (k + 1)).1) := by
              rw [hw_tail]
              exact asymptoticLimsup_comp_le hk1_bdd hγ (z k)
          _ = asymptoticRadiusOn Set.univ (u ∘ (tower (k + 1)).1) := (hz_mem k).2
          _ < rk + 1 / (k + 1 : ℝ) := (hstep (tower k).1 (tower k).2 k).2.2.2
      have hquad := TauCeti.IsCATZeroSpace.asymptoticLimsup_sq_add_dist_sq_le
        isGeodesicallyConvex_univ hw_bdd hc (mem_univ (z k))
      have hcw_sq : rk ^ 2 ≤ asymptoticLimsup c w ^ 2 := by nlinarith
      have hzw_sq : asymptoticLimsup (z k) w ^ 2 ≤ (rk + 1 / (k + 1 : ℝ)) ^ 2 := by
        have hzn : 0 ≤ asymptoticLimsup (z k) w :=
          asymptoticLimsup_nonneg hw_bdd (z k)
        nlinarith [hzk_lt.le]
      have hdiff : dist c (z k) ^ 2 ≤ 2 * rk * (1 / (k + 1 : ℝ)) + (1 / (k + 1 : ℝ)) ^ 2 := by
        linarith
      refine hdiff.trans ?_
      have h1 : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
      nlinarith
    rw [_root_.Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦
        2 * asymptoticRadiusOn Set.univ u * (1 / (k + 1 : ℝ)) + (1 / (k + 1 : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using
        ((tendsto_const_nhds (x := 2 * asymptoticRadiusOn Set.univ u)).mul hinv).add
          (hinv.pow 2)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsq : dist (z k) c ^ 2 < ε ^ 2 := by
      rw [dist_comm]
      exact (hdist_sq k).trans_lt (hN k hk)
    nlinarith [dist_nonneg (x := z k) (y := c)]
  have hδ_bdd : Bornology.IsBounded (Set.range (u ∘ δ)) :=
    hbdd.subset (Set.range_comp_subset_range _ _)
  obtain ⟨c₀, hc₀, -⟩ := TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn
    ⟨u 0, mem_univ _⟩ isClosed_univ isGeodesicallyConvex_univ hδ_bdd
  have hz_c₀ : Tendsto z atTop (𝓝 c₀) := hcenter_tendsto strictMono_id hc₀
  refine ⟨δ, hδ, c₀, (deltaConverges_iff_mem_asymptoticCenterOn hδ_bdd).2 fun α hα ↦ ?_⟩
  obtain ⟨c, hc, -⟩ := TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn
    ⟨u 0, mem_univ _⟩ isClosed_univ isGeodesicallyConvex_univ
    (hδ_bdd.subset (Set.range_comp_subset_range _ _))
  have hz_c : Tendsto z atTop (𝓝 c) := hcenter_tendsto hα hc
  rwa [tendsto_nhds_unique hz_c₀ hz_c]

end HadamardSubseq

section CATZeroDhompongsa

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- **Dhompongsa--Panyanak Lemma**: in a $\mathrm{CAT}(0)$ metric space, if a bounded sequence `u`
has global asymptotic center `{x}`, a subsequence `u ∘ φ` has global asymptotic center `{y}`, and
`n ↦ dist (u n) y` converges in `ℝ`, then `x = y`. -/
theorem eq_of_isBounded_of_tendsto_dist {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) {x y : X}
    (hx : asymptoticCenterOn Set.univ u = {x}) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hy : asymptoticCenterOn Set.univ (u ∘ φ) = {y})
    (htend : ∃ l : ℝ, Tendsto (fun n ↦ dist (u n) y) atTop (𝓝 l)) :
    x = y := by
  obtain ⟨l, hl⟩ := htend
  have hl' : Tendsto (fun n ↦ dist y (u n)) atTop (𝓝 l) := by
    simpa only [dist_comm] using hl
  have hsub : Tendsto (fun n ↦ dist y (u (φ n))) atTop (𝓝 l) := hl'.comp hφ.tendsto_atTop
  have hry : asymptoticLimsup y u = l := hl'.limsup_eq
  have hry_sub : asymptoticLimsup y (u ∘ φ) = l := hsub.limsup_eq
  have hx_mem : x ∈ asymptoticCenterOn Set.univ u := by
    rw [hx]; exact mem_singleton x
  have hy_mem : y ∈ asymptoticCenterOn Set.univ (u ∘ φ) := by
    rw [hy]; exact mem_singleton y
  have h1 := TauCeti.IsCATZeroSpace.asymptoticLimsup_sq_add_dist_sq_le
    isGeodesicallyConvex_univ hbdd hx_mem (mem_univ y)
  have h2 := TauCeti.IsCATZeroSpace.asymptoticLimsup_sq_add_dist_sq_le
    isGeodesicallyConvex_univ (hbdd.subset (Set.range_comp_subset_range _ _)) hy_mem (mem_univ x)
  have hrx_le : asymptoticLimsup x (u ∘ φ) ≤ asymptoticLimsup x u :=
    asymptoticLimsup_comp_le hbdd hφ x
  have hrx_nonneg : 0 ≤ asymptoticLimsup x (u ∘ φ) :=
    asymptoticLimsup_nonneg (hbdd.subset (Set.range_comp_subset_range _ _)) x
  rw [hry] at h1
  rw [hry_sub] at h2
  have hrx_sq : asymptoticLimsup x (u ∘ φ) ^ 2 ≤ asymptoticLimsup x u ^ 2 := by
    nlinarith
  have hdist0 : dist x y ^ 2 ≤ 0 := by
    rw [dist_comm y x] at h2
    linarith
  exact dist_eq_zero.1 (by nlinarith [hdist0, sq_nonneg (dist x y), dist_nonneg (x := x) (y := y)])

end CATZeroDhompongsa

section HadamardDeltaClosed

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a Hadamard space, the $\Delta$-cluster set `PaperLib.Metric.omegaDelta u` of any bounded
sequence `u` is nonempty. -/
theorem nonempty_omegaDelta {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u)) :
    (omegaDelta u).Nonempty := by
  obtain ⟨φ, hφ, z, hz⟩ := exists_subseq_deltaConverges hbdd
  exact ⟨z, φ, hφ, hz⟩

/-- Every closed, geodesically convex subset of a Hadamard space is $\Delta$-closed. -/
theorem isDeltaClosed_of_isClosed_of_isGeodesicallyConvex {C : Set X} (hC_cl : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) : IsDeltaClosed C :=
  fun _ _ hu hz ↦ hz.mem_of_forall_mem hC_cl hC_conv hu

/-- Every closed ball in a Hadamard space is $\Delta$-closed. -/
theorem isDeltaClosed_closedBall (p : X) (r : ℝ) : IsDeltaClosed (closedBall p r) :=
  isDeltaClosed_of_isClosed_of_isGeodesicallyConvex isClosed_closedBall
    (isGeodesicallyConvex_closedBall p r)

end HadamardDeltaClosed

/-! ### 5. Separation Theorems and Sanity Witnesses -/

section Witnesses

private lemma dist_toLp_fin_two (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a₂, b₂]) =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs]

private theorem deltaConverges_inv_succ_euclideanSpace_fin_two :
    DeltaConverges
      (fun n : ℕ ↦ (WithLp.toLp 2 ![(1 / (n + 1 : ℝ)), 0] : EuclideanSpace ℝ (Fin 2))) 0 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> rfl
  refine DeltaConverges.of_tendsto ?_
  rw [_root_.Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hzero, dist_toLp_fin_two]
  simp only [sub_zero, zero_pow two_ne_zero, add_zero]
  rw [Real.sqrt_sq (by positivity)]
  calc 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    _ < ε := hN

/-- Separation theorem in `EuclideanSpace ℝ (Fin 2)`: the alternating sequence `((-1)^n, 0)` has
unique global asymptotic center `{0}`, yet fails to $\Delta$-converge to `0`. -/
theorem not_deltaConverges_alternating_euclideanSpace_fin_two :
    asymptoticCenterOn Set.univ
        (fun n : ℕ ↦ (WithLp.toLp 2 ![(-1 : ℝ) ^ n, 0] : EuclideanSpace ℝ (Fin 2))) = {0} ∧
      ¬ DeltaConverges
        (fun n : ℕ ↦ (WithLp.toLp 2 ![(-1 : ℝ) ^ n, 0] : EuclideanSpace ℝ (Fin 2))) 0 := by
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ n, 0]
  change asymptoticCenterOn Set.univ u = {0} ∧ ¬ DeltaConverges u 0
  have hpos : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  have hdist (y : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
      dist y (u n) = Real.sqrt ((y 0 - (-1 : ℝ) ^ n) ^ 2 + (y 1) ^ 2) := by
    have hy : y = WithLp.toLp 2 ![y 0, y 1] := by
      ext i; fin_cases i <;> rfl
    conv_lhs => rw [hy]
    rw [dist_toLp_fin_two, sub_zero]
  have hdist0 (n : ℕ) : dist (0 : EuclideanSpace ℝ (Fin 2)) (u n) = 1 := by
    rw [hdist]
    simp only [PiLp.zero_apply, zero_sub, neg_sq, zero_pow two_ne_zero, add_zero]
    rw [show ((-1 : ℝ) ^ n) ^ 2 = 1 by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num]
    exact Real.sqrt_one
  have hr0 : asymptoticLimsup 0 u = 1 := by
    simp only [asymptoticLimsup_def, hdist0, limsup_const]
  have hbdd : Bornology.IsBounded (Set.range u) := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall, dist_comm]
    exact (hdist0 n).le
  have hry (y : EuclideanSpace ℝ (Fin 2)) : 1 ≤ asymptoticLimsup y u := by
    refine le_limsup_of_le (isBoundedUnder_dist_seq hbdd y) fun b hb ↦ ?_
    rw [eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    rcases le_total 0 (y 0) with hy0 | hy0
    · have h := hN (2 * N + 1) (by omega)
      rw [hdist, pow_add, pow_mul, pow_one] at h
      norm_num at h
      have hsq : 1 ≤ (y 0 + 1) ^ 2 + (y 1) ^ 2 := by nlinarith [sq_nonneg (y 1)]
      exact (Real.one_le_sqrt.2 hsq).trans h
    · have h := hN (2 * N) (by omega)
      rw [hdist, pow_mul] at h
      norm_num at h
      have hsq : 1 ≤ (y 0 - 1) ^ 2 + (y 1) ^ 2 := by nlinarith [sq_nonneg (y 1)]
      exact (Real.one_le_sqrt.2 hsq).trans h
  have hcen : (0 : EuclideanSpace ℝ (Fin 2)) ∈ asymptoticCenterOn Set.univ u := by
    refine ⟨mem_univ 0, le_antisymm ?_ (asymptoticRadiusOn_le_asymptoticLimsup hbdd (mem_univ 0))⟩
    rw [hr0, asymptoticRadiusOn_def]
    refine le_csInf ⟨asymptoticLimsup 0 u, 0, mem_univ 0, rfl⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    exact hry y
  have hsing : asymptoticCenterOn Set.univ u = {0} := by
    obtain ⟨c, -, huniq⟩ := TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn
      ⟨(0 : EuclideanSpace ℝ (Fin 2)), mem_univ _⟩ isClosed_univ isGeodesicallyConvex_univ hbdd
    have h0c : (0 : EuclideanSpace ℝ (Fin 2)) = c := huniq 0 hcen
    ext y
    exact ⟨fun hy ↦ (huniq y hy).trans h0c.symm, fun hy ↦ hy ▸ hcen⟩
  refine ⟨hsing, fun hconv ↦ ?_⟩
  have heven : StrictMono (fun n : ℕ ↦ 2 * n) :=
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab two_pos
  have heven_eq : u ∘ (fun n : ℕ ↦ 2 * n) =
      fun _ : ℕ ↦ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    funext n; simp [u, pow_mul]
  have h1 := deltaConverges_asymptoticCenterOn_eq hconv heven
  rw [heven_eq, deltaConverges_asymptoticCenterOn_self (deltaConverges_const _)] at h1
  exact hpos (singleton_injective h1)

/-- The point `(1, 0)` lies in `PaperLib.Metric.omegaDelta` of the alternating sequence
`((-1)^n, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem single_mem_omegaDelta_alternating_euclideanSpace_fin_two :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      omegaDelta (fun n : ℕ ↦ (WithLp.toLp 2 ![(-1 : ℝ) ^ n, 0] : EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨fun n ↦ 2 * n, fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab two_pos, ?_⟩
  have heq : (fun n : ℕ ↦ (WithLp.toLp 2 ![(-1 : ℝ) ^ (2 * n), 0] : EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ WithLp.toLp 2 ![1, 0] := by
    funext n; simp [pow_mul]
  change DeltaConverges _ _
  rw [show ((fun n : ℕ ↦ (WithLp.toLp 2 ![(-1 : ℝ) ^ n, 0] : EuclideanSpace ℝ (Fin 2))) ∘
      fun n ↦ 2 * n) = fun n ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ (2 * n), 0] from rfl, heq]
  exact deltaConverges_const _

private theorem isDeltaClosed_closedBall_hyperboloid (r : ℝ) :
    IsDeltaClosed
      (closedBall (HyperboloidSpace.origin :
        HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) r) :=
  isDeltaClosed_closedBall _ r

end Witnesses

end PaperLib.Metric
