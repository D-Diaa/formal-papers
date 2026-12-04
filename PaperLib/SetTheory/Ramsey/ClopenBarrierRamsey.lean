module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import PaperLib.SetTheory.Ramsey.CanonicalNashWilliams

import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.StrictFinitization

/-!
# Nash–Williams and Galvin–Prikry Clopen and Open Ramsey Theory

This module develops clopen and open Ramsey theory on `Descriptive.InfSubNat` (`[ℕ]^∞`) under
standard Lean axioms, bridging
`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.abstractEllentuck_partition` and
`PaperLib.SetTheory.Ramsey` (`IsNashWilliamsFront`, `IsNashWilliamsBarrier`, `schreierFamily`).

## Main definitions

- `PaperLib.SetTheory.Ramsey.IsClopenInfSubPartition`: indexed clopen partitions of
  `Descriptive.InfSubNat`.
- `PaperLib.SetTheory.Ramsey.frontColorFiber`: open fiber of a coloring on a family of finite
  subsets of `ℕ`.
- `PaperLib.SetTheory.Ramsey.frontInducedPartition`: extension of `frontColorFiber` to a global
  clopen partition of `Descriptive.InfSubNat`.

## Main results

- `PaperLib.SetTheory.Ramsey.isClopenInfSubPartition_of_isOpen`: any pairwise disjoint open cover
  of `Descriptive.InfSubNat` is a clopen partition.
- `PaperLib.SetTheory.Ramsey.isClopenInfSubPartition_frontColorFiber_univ` and
  `PaperLib.SetTheory.Ramsey.isClopenInfSubPartition_frontInducedPartition`: Nash–Williams fronts
  on `ℕ` or any infinite `M ⊆ ℕ` induce clopen partitions of `Descriptive.InfSubNat`.
- `PaperLib.SetTheory.Ramsey.nashWilliams_openPartition_infSubNat`,
  `PaperLib.SetTheory.Ramsey.nashWilliams_openRamsey_infSubNat`, and
  `PaperLib.SetTheory.Ramsey.nashWilliams_openPartition_infSubNat_rel`: Galvin–Prikry open
  partition and open Ramsey theorems on `Descriptive.InfSubNat`.
- `PaperLib.SetTheory.Ramsey.nashWilliams_clopenPartition_cone` and
  `PaperLib.SetTheory.Ramsey.nashWilliams_clopenPartition_cone_rel`: clopen partition cone
  homogeneity.
- `PaperLib.SetTheory.Ramsey.nashWilliams_clopenFront_ramseyTheorem` and
  `PaperLib.SetTheory.Ramsey.nashWilliams_clopenBarrier_ramseyTheorem`: Nash–Williams clopen front
  and barrier Ramsey theorems with Schreier barrier applications.

## References

- C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge
  Philos. Soc. 61 (1965), 33–39, doi:10.1017/S0305004100038603.
- F. Galvin and K. Prikry, *Borel sets and Ramsey's theorem*, J. Symbolic Logic 38 (1973),
  193–198, doi:10.2307/2272055.
- S. Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies 174, Princeton
  University Press, 2010, doi:10.1515/9781400835409.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
-/

namespace PaperLib.SetTheory.Ramsey

public section

open Function Set

/-! ## Section 1: Clopen Partitions of `Descriptive.InfSubNat` -/

section ClopenPartitions

/-- A family `P : ι → Set Descriptive.InfSubNat` is a **clopen partition of `[ℕ]^∞`** if every
piece `P i` is clopen in the Polish topology on `Descriptive.InfSubNat`, the pieces are pairwise
disjoint, and `⋃ i, P i = Set.univ`. -/
def IsClopenInfSubPartition {ι : Type*} (P : ι → Set Descriptive.InfSubNat) : Prop :=
  (∀ i : ι, IsClopen (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : ι, P i) = Set.univ

/-- Unapplied definitional equation for `IsClopenInfSubPartition`. -/
theorem isClopenInfSubPartition_def {ι : Type*} (P : ι → Set Descriptive.InfSubNat) :
    IsClopenInfSubPartition P =
      ((∀ i : ι, IsClopen (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : ι, P i) = Set.univ) := by
  rfl

/-- Characterization of `IsClopenInfSubPartition`. -/
@[grind =]
theorem isClopenInfSubPartition_iff {ι : Type*} {P : ι → Set Descriptive.InfSubNat} :
    IsClopenInfSubPartition P ↔
      (∀ i : ι, IsClopen (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : ι, P i) = Set.univ :=
  Iff.rfl

/-- Accessor for clopenness of each piece of `IsClopenInfSubPartition`. -/
theorem IsClopenInfSubPartition.isClopen {ι : Type*} {P : ι → Set Descriptive.InfSubNat}
    (h : IsClopenInfSubPartition P) (i : ι) : IsClopen (P i) := h.1 i

/-- Accessor for openness of each piece of `IsClopenInfSubPartition`. -/
theorem IsClopenInfSubPartition.isOpen {ι : Type*} {P : ι → Set Descriptive.InfSubNat}
    (h : IsClopenInfSubPartition P) (i : ι) : IsOpen (P i) := (h.1 i).isOpen

/-- Accessor for closedness of each piece of `IsClopenInfSubPartition`. -/
theorem IsClopenInfSubPartition.isClosed {ι : Type*} {P : ι → Set Descriptive.InfSubNat}
    (h : IsClopenInfSubPartition P) (i : ι) : IsClosed (P i) := (h.1 i).isClosed

/-- Accessor for pairwise disjointness of `IsClopenInfSubPartition`. -/
theorem IsClopenInfSubPartition.pairwise_disjoint {ι : Type*} {P : ι → Set Descriptive.InfSubNat}
    (h : IsClopenInfSubPartition P) : Pairwise (Disjoint on P) := h.2.1

/-- Accessor for full covering of `IsClopenInfSubPartition`. -/
theorem IsClopenInfSubPartition.iUnion_eq_univ {ι : Type*} {P : ι → Set Descriptive.InfSubNat}
    (h : IsClopenInfSubPartition P) : (⋃ i : ι, P i) = Set.univ := h.2.2

/-- Any pairwise disjoint open cover of `Descriptive.InfSubNat` is automatically a clopen
partition (`IsClopenInfSubPartition`). -/
theorem isClopenInfSubPartition_of_isOpen {ι : Type*} {P : ι → Set Descriptive.InfSubNat}
    (hopen : ∀ i : ι, IsOpen (P i)) (hdisj : Pairwise (Disjoint on P))
    (hcov : (⋃ i : ι, P i) = Set.univ) : IsClopenInfSubPartition P := by
  refine ⟨fun i ↦ ⟨?_, hopen i⟩, hdisj, hcov⟩
  rw [← isOpen_compl_iff]
  have hcompl : (P i)ᶜ = ⋃ j : ι, ⋃ (_ : j ≠ i), P j := by
    ext X
    simp only [Set.mem_compl_iff, Set.mem_iUnion, ne_eq]
    refine ⟨fun hXi ↦ ?_, fun ⟨j, hji, hj⟩ hXi ↦ Set.disjoint_left.mp (hdisj hji) hj hXi⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ X)
    exact ⟨j, fun hji ↦ hXi (hji ▸ hj), hj⟩
  rw [hcompl]
  exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen j

/-- Trivial non-vacuity witness for `IsClopenInfSubPartition`. -/
theorem isClopenInfSubPartition_singleton_univ :
    IsClopenInfSubPartition (fun _ : Fin 1 ↦ (Set.univ : Set Descriptive.InfSubNat)) :=
  isClopenInfSubPartition_of_isOpen (fun _ ↦ isOpen_univ)
    (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))) (Set.iUnion_const _)

/-- Nontrivial `Bool`-indexed clopen partition witness `{X | 0 ∈ X}` vs `{X | 0 ∉ X}` on
`Descriptive.InfSubNat`. -/
theorem isClopenInfSubPartition_zeroMem :
    IsClopenInfSubPartition (fun b : Bool ↦
      if b then {X : Descriptive.InfSubNat | 0 ∈ X}
      else {X : Descriptive.InfSubNat | 0 ∉ X}) := by
  refine ⟨fun b ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · cases b
    · exact Descriptive.InfSubNat.isClopen_setOf_notMem 0
    · exact Descriptive.InfSubNat.isClopen_setOf_mem 0
  · cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact Set.disjoint_left.mpr fun X h0 h1 ↦ h0 h1
    · exact Set.disjoint_left.mpr fun X h0 h1 ↦ h1 h0
    · exact False.elim (hij rfl)
  · ext X
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : 0 ∈ X
    · exact ⟨true, by simpa using h0⟩
    · exact ⟨false, by simpa using h0⟩

/-- Separation witness: `Descriptive.infSubCube Descriptive.InfSubNat.evens` and its complement do
not form an `IsClopenInfSubPartition`. -/
theorem not_isClopenInfSubPartition_evens :
    ¬ IsClopenInfSubPartition (fun b : Bool ↦
      if b then Descriptive.infSubCube Descriptive.InfSubNat.evens
      else (Descriptive.infSubCube Descriptive.InfSubNat.evens)ᶜ) := fun h ↦
  Descriptive.InfSubNat.not_isOpen_infSubCube_evens (h.isOpen true)

end ClopenPartitions

/-! ## Section 2: Front-Induced Clopen Partitions -/

section FrontInducedPartitions

/-- Equivalence between `PaperLib.SetTheory.Ramsey.IsInitialSegmentOf` and
`Descriptive.IsNatInitialSegment` on any infinite set `X : Descriptive.InfSubNat`. -/
theorem isInitialSegmentOf_infSubNat_iff_isNatInitialSegment
    {s : Finset ℕ} {X : Descriptive.InfSubNat} :
    IsInitialSegmentOf s ↑X ↔ Descriptive.IsNatInitialSegment s ↑X := by
  classical
  rw [isInitialSegmentOf_iff]
  constructor
  · intro ⟨hsX, hdown⟩
    have hex : ∃ k : ℕ, k ∈ X ∧ k ∉ s := (X.infinite.sdiff s.finite_toSet).nonempty
    let k : ℕ := Nat.find hex
    have hk : k ∈ X ∧ k ∉ s := Nat.find_spec hex
    rw [Descriptive.isNatInitialSegment_coe_iff_exists]
    refine ⟨k, hk.1, Set.ext fun n ↦ ⟨fun hn ↦ ⟨hsX hn, ?_⟩, fun ⟨hnX, hnk⟩ ↦ ?_⟩⟩
    · exact lt_of_not_ge fun hkn ↦ hk.2 (hkn.eq_or_lt.elim (· ▸ hn) fun hlt ↦
        hdown k hk.1 n hn hlt)
    · by_contra hns
      exact Nat.find_min hex hnk ⟨hnX, hns⟩
  · intro hinit
    obtain ⟨k, -, hseq⟩ := Descriptive.isNatInitialSegment_coe_iff_exists.mp hinit
    refine ⟨hinit.subset, fun a ha b hb hab ↦ ?_⟩
    rw [← Finset.mem_coe, hseq] at hb ⊢
    exact ⟨ha, hab.trans hb.2⟩

/-- The fiber `{X : Descriptive.InfSubNat | ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X ∧ c s = i}`
induced by a coloring `c : Finset ℕ → ι` of a family `ℱ`. -/
def frontColorFiber {ι : Type*} (ℱ : Set (Finset ℕ)) (c : Finset ℕ → ι) (i : ι) :
    Set Descriptive.InfSubNat :=
  {X : Descriptive.InfSubNat | ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X ∧ c s = i}

/-- Unapplied definitional equation for `frontColorFiber`. -/
theorem frontColorFiber_def {ι : Type*} (ℱ : Set (Finset ℕ)) (c : Finset ℕ → ι) (i : ι) :
    frontColorFiber ℱ c i =
      {X : Descriptive.InfSubNat | ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X ∧ c s = i} := by
  rfl

/-- Membership characterization for `frontColorFiber`. -/
@[grind =]
theorem mem_frontColorFiber_iff {ι : Type*} {ℱ : Set (Finset ℕ)} {c : Finset ℕ → ι}
    {i : ι} {X : Descriptive.InfSubNat} :
    X ∈ frontColorFiber ℱ c i ↔ ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X ∧ c s = i := Iff.rfl

/-- Each `frontColorFiber ℱ c i` is a union of clopen basic cylinders
`Descriptive.infSubCylinder s`. -/
theorem frontColorFiber_eq_biUnion_infSubCylinder {ι : Type*} (ℱ : Set (Finset ℕ))
    (c : Finset ℕ → ι) (i : ι) :
    frontColorFiber ℱ c i = ⋃ s ∈ {s ∈ ℱ | c s = i}, Descriptive.infSubCylinder s := by
  ext X
  simp only [mem_frontColorFiber_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    Descriptive.mem_infSubCylinder_iff, ← isInitialSegmentOf_infSubNat_iff_isNatInitialSegment]
  exact ⟨fun ⟨s, hs, hinit, hci⟩ ↦ ⟨s, ⟨hs, hci⟩, hinit⟩,
    fun ⟨s, ⟨hs, hci⟩, hinit⟩ ↦ ⟨s, hs, hinit, hci⟩⟩

/-- Every `frontColorFiber ℱ c i` is open in `Descriptive.InfSubNat`. -/
theorem isOpen_frontColorFiber {ι : Type*} (ℱ : Set (Finset ℕ)) (c : Finset ℕ → ι) (i : ι) :
    IsOpen (frontColorFiber ℱ c i) := by
  rw [frontColorFiber_eq_biUnion_infSubCylinder]
  exact isOpen_biUnion fun s _ ↦ Descriptive.isOpen_infSubCylinder s

/-- When `ℱ` is thin, the fibers `frontColorFiber ℱ c i` are pairwise disjoint. -/
theorem frontColorFiber_pairwise_disjoint {ι : Type*} {ℱ : Set (Finset ℕ)}
    (hℱ : IsThinFamily ℱ) (c : Finset ℕ → ι) :
    Pairwise (Disjoint on frontColorFiber ℱ c) := by
  rw [isThinFamily_iff] at hℱ
  intro i j hij
  refine Set.disjoint_left.mpr fun X ⟨s, hsℱ, hsX, hcs⟩ ⟨t, htℱ, htX, hct⟩ ↦ ?_
  have not_proper {a b : Finset ℕ} (ha : a ∈ ℱ) (hb : b ∈ ℱ) (hne : c a ≠ c b)
      (hab : IsFinsetInitialSegment a b) : False := by
    by_cases heq : a = b
    · exact hne (congrArg c heq)
    · exact hℱ a ha b hb ((isProperInitialSegment_iff _ _).mpr ⟨hab, heq⟩)
  rcases isInitialSegmentOf_total hsX htX with hst | hts
  · exact not_proper hsℱ htℱ (hcs ▸ hct ▸ hij) hst
  · exact not_proper htℱ hsℱ (hct ▸ hcs ▸ hij.symm) hts

/-- When `ℱ` is a Nash–Williams front on `Set.univ`, `frontColorFiber ℱ c` forms a clopen
partition of `Descriptive.InfSubNat`. -/
theorem isClopenInfSubPartition_frontColorFiber_univ {ι : Type*} {ℱ : Set (Finset ℕ)}
    (hℱ : IsNashWilliamsFront ℱ Set.univ) (c : Finset ℕ → ι) :
    IsClopenInfSubPartition (frontColorFiber ℱ c) := by
  rw [isNashWilliamsFront_iff] at hℱ
  refine isClopenInfSubPartition_of_isOpen (isOpen_frontColorFiber ℱ c)
    (frontColorFiber_pairwise_disjoint hℱ.2.2.1 c) ?_
  ext X
  simp only [Set.mem_iUnion, mem_frontColorFiber_iff, Set.mem_univ, iff_true]
  obtain ⟨s, hsℱ, hsX⟩ := hℱ.2.2.2 ↑X (Set.subset_univ _) X.infinite
  exact ⟨c s, s, hsℱ, hsX, rfl⟩

/-- Extension of `frontColorFiber ℱ c` to a global partition of `Descriptive.InfSubNat` for an
arbitrary front `ℱ` on `M ⊆ ℕ` by assigning elements outside the domain of `ℱ` to `i₀`. -/
noncomputable def frontInducedPartition {ι : Type*} (ℱ : Set (Finset ℕ)) (c : Finset ℕ → ι)
    (i₀ : ι) (i : ι) : Set Descriptive.InfSubNat := by
  classical
  exact if i = i₀ then
    frontColorFiber ℱ c i₀ ∪
      {X : Descriptive.InfSubNat | ¬ ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X}
  else frontColorFiber ℱ c i

/-- Unapplied definitional equation for `frontInducedPartition`. -/
theorem frontInducedPartition_def {ι : Type*} [DecidableEq ι] (ℱ : Set (Finset ℕ))
    (c : Finset ℕ → ι) (i₀ i : ι) :
    frontInducedPartition ℱ c i₀ i =
      if i = i₀ then
        frontColorFiber ℱ c i₀ ∪
          {X : Descriptive.InfSubNat | ¬ ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X}
      else frontColorFiber ℱ c i := by
  classical
  simp [frontInducedPartition]

/-- Membership characterization for `frontInducedPartition` when `X` has an initial segment in
a thin family `ℱ`. -/
theorem mem_frontInducedPartition_of_initialSegment {ι : Type*} {ℱ : Set (Finset ℕ)}
    (hℱ : IsThinFamily ℱ) (c : Finset ℕ → ι) (i₀ i : ι) {X : Descriptive.InfSubNat}
    {s : Finset ℕ} (hsℱ : s ∈ ℱ) (hsX : IsInitialSegmentOf s ↑X) :
    X ∈ frontInducedPartition ℱ c i₀ i ↔ c s = i := by
  classical
  have hex : ∃ s' ∈ ℱ, IsInitialSegmentOf s' ↑X := ⟨s, hsℱ, hsX⟩
  have hfiber : X ∈ frontColorFiber ℱ c i ↔ c s = i :=
    ⟨fun ⟨t, htℱ, htX, hct⟩ ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (frontColorFiber_pairwise_disjoint hℱ c hne)
        ⟨s, hsℱ, hsX, rfl⟩ ⟨t, htℱ, htX, hct⟩,
      fun hcs ↦ ⟨s, hsℱ, hsX, hcs⟩⟩
  by_cases hi : i = i₀
  · subst hi
    simp only [frontInducedPartition, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq, hex,
      not_true, or_false]
    exact hfiber
  · simp only [frontInducedPartition, hi, ↓reduceIte]
    exact hfiber

private lemma isOpen_noFrontInitialSegment {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsNashWilliamsFront ℱ M) :
    IsOpen {X : Descriptive.InfSubNat | ¬ ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X} := by
  rw [isNashWilliamsFront_iff] at hℱ
  rw [isOpen_iff_forall_mem_open]
  intro X hX
  have hnot_sub : ¬ (↑X : Set ℕ) ⊆ M := fun hXM ↦ hX (hℱ.2.2.2 ↑X hXM X.infinite)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨k, hkX, hkM⟩ := hnot_sub
  obtain ⟨m, rfl⟩ := X.mem_iff_exists_enum_eq.mp hkX
  let t : Finset ℕ := X.initialFinset (m + 1)
  refine ⟨Descriptive.infSubCylinder t, fun Y hY ⟨s, hsℱ, hsY⟩ ↦ ?_,
    Descriptive.isOpen_infSubCylinder t, X.isNatInitialSegment_initialFinset (m + 1)⟩
  have htY := isInitialSegmentOf_infSubNat_iff_isNatInitialSegment.mpr hY
  rcases isInitialSegmentOf_total hsY htY with hst | hts
  · exact hX ⟨s, hsℱ, hst.trans_set (isInitialSegmentOf_infSubNat_iff_isNatInitialSegment.mpr
      (X.isNatInitialSegment_initialFinset (m + 1)))⟩
  · rw [isFinsetInitialSegment_iff] at hts
    exact hkM (hℱ.2.1 s hsℱ (hts.1 (Descriptive.InfSubNat.mem_initialFinset.mpr
      ⟨X.enum_mem m, X.enum_lt_enum.mpr (Nat.lt_succ_self m)⟩)))

/-- Every Nash–Williams front `ℱ` on an infinite set `M ⊆ ℕ` and coloring `c : Finset ℕ → ι`
induce a clopen partition `IsClopenInfSubPartition (frontInducedPartition ℱ c i₀)` on
`Descriptive.InfSubNat`. -/
theorem isClopenInfSubPartition_frontInducedPartition {ι : Type*} {ℱ : Set (Finset ℕ)}
    {M : Set ℕ} (hℱ : IsNashWilliamsFront ℱ M) (c : Finset ℕ → ι) (i₀ : ι) :
    IsClopenInfSubPartition (frontInducedPartition ℱ c i₀) := by
  classical
  have hℱ' := (isNashWilliamsFront_iff ℱ M).mp hℱ
  refine isClopenInfSubPartition_of_isOpen (fun i ↦ ?_) (fun i j hij ↦ ?_) ?_
  · by_cases hi : i = i₀
    · subst hi
      simp only [frontInducedPartition, ↓reduceIte]
      exact (isOpen_frontColorFiber ℱ c i).union (isOpen_noFrontInitialSegment hℱ)
    · simp only [frontInducedPartition, hi, ↓reduceIte]
      exact isOpen_frontColorFiber ℱ c i
  · refine Set.disjoint_left.mpr fun X hXi hXj ↦ ?_
    by_cases hhex : ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X
    · obtain ⟨s, hsℱ, hsX⟩ := hhex
      exact hij (((mem_frontInducedPartition_of_initialSegment hℱ'.2.2.1 c i₀ i hsℱ hsX).mp
        hXi).symm.trans
        ((mem_frontInducedPartition_of_initialSegment hℱ'.2.2.1 c i₀ j hsℱ hsX).mp hXj))
    · have mem_eq_i₀ {k : ι} (hXk : X ∈ frontInducedPartition ℱ c i₀ k) : k = i₀ := by
        by_contra hne
        simp only [frontInducedPartition, hne, ↓reduceIte, mem_frontColorFiber_iff] at hXk
        obtain ⟨s, hsℱ, hsX, _⟩ := hXk
        exact hhex ⟨s, hsℱ, hsX⟩
      exact hij ((mem_eq_i₀ hXi).trans (mem_eq_i₀ hXj).symm)
  · ext X
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hhex : ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X
    · obtain ⟨s, hsℱ, hsX⟩ := hhex
      exact ⟨c s, (mem_frontInducedPartition_of_initialSegment hℱ'.2.2.1 c i₀ (c s) hsℱ hsX).mpr
        rfl⟩
    · refine ⟨i₀, ?_⟩
      simp only [frontInducedPartition, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr hhex

end FrontInducedPartitions

/-! ## Section 3: Open and Clopen Ramsey Theorems and Schreier Witnesses -/

section NashWilliamsClopenRamsey

/-- **Galvin–Prikry Open Partition Cone Theorem**: every finite open cover of
`Descriptive.InfSubNat` admits an infinite set `H : Descriptive.InfSubNat` whose cube
`Descriptive.infSubCube H` lies inside a single piece `P i` (via
`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.abstractEllentuck_partition`). -/
theorem nashWilliams_openPartition_infSubNat {ι : Type*} [Finite ι]
    {P : ι → Set Descriptive.InfSubNat} (hP : ∀ i : ι, IsOpen (P i))
    (hcov : (⋃ i : ι, P i) = Set.univ) :
    ∃ (H : Descriptive.InfSubNat) (i : ι), Descriptive.infSubCube H ⊆ P i := by
  have hBaire : ∀ i : ι,
      @BaireMeasurableSet Descriptive.InfSubNat
        (TopologicalRamseySpace.ellentuckTopology Descriptive.InfSubNat) (P i) :=
    fun i ↦ @IsOpen.baireMeasurableSet Descriptive.InfSubNat
      (TopologicalRamseySpace.ellentuckTopology Descriptive.InfSubNat) (P i)
      (TopologicalRamseySpace.ellentuckTopology_le_instTopologicalSpace (P i) (hP i))
  obtain ⟨H, i, hsub⟩ := TopologicalRamseySpace.abstractEllentuck_partition hBaire hcov
  rw [TopologicalRamseySpace.cone_infSubNat_eq_infSubCube] at hsub
  exact ⟨H, i, hsub⟩

/-- **Galvin–Prikry Open Ramsey Theorem on `[ℕ]^∞`**: every open subset `U` of
`Descriptive.InfSubNat` and every `M : Descriptive.InfSubNat` admit an infinite `H ⊆ M` whose
cube `Descriptive.infSubCube H` is either contained in `U` or disjoint from `U`. -/
theorem nashWilliams_openRamsey_infSubNat {U : Set Descriptive.InfSubNat} (hU : IsOpen U)
    (M : Descriptive.InfSubNat) :
    ∃ H : Descriptive.InfSubNat, (H : Set ℕ) ⊆ M ∧
      (Descriptive.infSubCube H ⊆ U ∨ Disjoint (Descriptive.infSubCube H) U) := by
  obtain ⟨H, hHM, -, hAlt⟩ :=
    TopologicalRamseySpace.isCompletelyRamsey_iff_matSet_nonempty.mp
      (TopologicalRamseySpace.isCompletelyRamsey_of_isOpen hU)
      (TopologicalRamseySpace.approx 0 M) M
      (by rw [← TopologicalRamseySpace.approxSet_def,
            TopologicalRamseySpace.approxSet_zero]
          exact TopologicalRamseySpace.cone_nonempty M)
  rw [TopologicalRamseySpace.approx_zero_eq M H,
    ← TopologicalRamseySpace.approxSet_def,
    TopologicalRamseySpace.approxSet_zero,
    TopologicalRamseySpace.cone_infSubNat_eq_infSubCube] at hAlt
  exact ⟨H, Descriptive.InfSubNat.le_iff_subset.mp hHM, hAlt⟩

/-- **Relativized Galvin–Prikry Open Partition Theorem**: if a finite family of open sets `P i`
covers `Descriptive.infSubCube M`, then there exist `H ≤ M` and `i : ι` with
`Descriptive.infSubCube H ⊆ P i`. -/
theorem nashWilliams_openPartition_infSubNat_rel {ι : Type*} [Finite ι]
    {P : ι → Set Descriptive.InfSubNat} (hP : ∀ i : ι, IsOpen (P i))
    {M : Descriptive.InfSubNat} (hcov : Descriptive.infSubCube M ⊆ ⋃ i : ι, P i) :
    ∃ (H : Descriptive.InfSubNat) (i : ι),
      (H : Set ℕ) ⊆ M ∧ Descriptive.infSubCube H ⊆ P i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ (s : Finset ι) (A : Descriptive.InfSubNat),
      Descriptive.infSubCube A ⊆ ⋃ i ∈ s, P i →
      ∃ H : Descriptive.InfSubNat, (H : Set ℕ) ⊆ A ∧ ∃ i ∈ s, Descriptive.infSubCube H ⊆ P i := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro A hsub; exact absurd (hsub (Descriptive.self_mem_infSubCube A)) (by simp)
    | @insert i₀ s _ ih =>
      intro A hsub
      obtain ⟨B, hBA, hAlt⟩ := nashWilliams_openRamsey_infSubNat (hP i₀) A
      rcases hAlt with hBsub | hBdisj
      · exact ⟨B, hBA, i₀, Finset.mem_insert_self i₀ s, hBsub⟩
      · obtain ⟨H, hHB, i, his, hHsub⟩ := ih B fun X hXB ↦ by
          obtain ⟨i, hi, hXi⟩ := Set.mem_iUnion₂.mp (hsub (Descriptive.infSubCube_mono hBA hXB))
          rcases Finset.mem_insert.mp hi with rfl | his'
          · exact absurd hXi (Set.disjoint_left.mp hBdisj hXB)
          · exact Set.mem_biUnion his' hXi
        exact ⟨H, hHB.trans hBA, i, Finset.mem_insert_of_mem his, hHsub⟩
  obtain ⟨H, hHM, i, -, hsub⟩ := hfin Finset.univ M fun X hXM ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hXM); exact Set.mem_biUnion (Finset.mem_univ i) hi
  exact ⟨H, i, hHM, hsub⟩

/-- **Clopen Partition Cone Homogeneity**: every finite `IsClopenInfSubPartition P` admits
`H : Descriptive.InfSubNat` and `i : ι` with `Descriptive.infSubCube H ⊆ P i`. -/
theorem nashWilliams_clopenPartition_cone {ι : Type*} [Finite ι]
    {P : ι → Set Descriptive.InfSubNat} (hP : IsClopenInfSubPartition P) :
    ∃ (H : Descriptive.InfSubNat) (i : ι), Descriptive.infSubCube H ⊆ P i :=
  nashWilliams_openPartition_infSubNat hP.isOpen hP.iUnion_eq_univ

/-- **Relativized Clopen Partition Cone Homogeneity** below `M : Descriptive.InfSubNat`. -/
theorem nashWilliams_clopenPartition_cone_rel {ι : Type*} [Finite ι]
    {P : ι → Set Descriptive.InfSubNat} (hP : IsClopenInfSubPartition P)
    (M : Descriptive.InfSubNat) :
    ∃ (H : Descriptive.InfSubNat) (i : ι),
      (H : Set ℕ) ⊆ M ∧ Descriptive.infSubCube H ⊆ P i :=
  nashWilliams_openPartition_infSubNat_rel hP.isOpen (hP.iUnion_eq_univ ▸ Set.subset_univ _)

/-- **Nash–Williams Clopen Front Ramsey Theorem**: every finite coloring `c` of a Nash–Williams
front `ℱ` on an infinite set `M ⊆ ℕ` induces a clopen partition on `Descriptive.InfSubNat`
yielding an infinite `H ⊆ M` whose cube is homogeneous for the induced partition and on which
every `s ∈ ℱ` contained in `H` receives the same color `i`. -/
theorem nashWilliams_clopenFront_ramseyTheorem {ι : Type*} [Finite ι]
    {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsNashWilliamsFront ℱ M) (c : Finset ℕ → ι) :
    ∃ (H : Descriptive.InfSubNat) (i : ι),
      (H : Set ℕ) ⊆ M ∧
      Descriptive.infSubCube H ⊆ frontColorFiber ℱ c i ∧
      ∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → c s = i := by
  have hℱ' := (isNashWilliamsFront_iff ℱ M).mp hℱ
  obtain ⟨s₀, -, -⟩ := hℱ'.2.2.2 M Set.Subset.rfl hℱ'.1
  let i₀ : ι := c s₀
  obtain ⟨H, i, hHM, hHsub⟩ := nashWilliams_clopenPartition_cone_rel
    (isClopenInfSubPartition_frontInducedPartition hℱ c i₀) ⟨M, hℱ'.1⟩
  refine ⟨H, i, hHM, fun X hXH ↦ ?_, fun s hsℱ hsH ↦ ?_⟩
  · obtain ⟨s, hsℱ, hsX⟩ := hℱ'.2.2.2 ↑X (hXH.trans hHM) X.infinite
    exact ⟨s, hsℱ, hsX,
      (mem_frontInducedPartition_of_initialSegment hℱ'.2.2.1 c i₀ i hsℱ hsX).mp (hHsub hXH)⟩
  · let X : Descriptive.InfSubNat := Descriptive.InfSubNat.appendFinset s (H.dropFinset s)
    have hXH : X ∈ Descriptive.infSubCube H := by
      rw [Descriptive.mem_infSubCube_iff, Descriptive.InfSubNat.coe_appendFinset]
      exact Set.union_subset hsH (H.dropFinset_subset s)
    have hsX := isInitialSegmentOf_infSubNat_iff_isNatInitialSegment.mpr
      (Descriptive.InfSubNat.isNatInitialSegment_appendFinset (H.finsetLtInfSub_dropFinset s))
    exact (mem_frontInducedPartition_of_initialSegment hℱ'.2.2.1 c i₀ i hsℱ hsX).mp (hHsub hXH)

/-- **Nash–Williams Clopen Barrier Ramsey Theorem**: for every finite coloring `c` of a
Nash–Williams barrier `ℱ` on `M ⊆ ℕ`, the induced clopen partition on `Descriptive.InfSubNat`
admits an infinite `H ⊆ M` and color `i : ι` such that `Descriptive.infSubCube H` lies inside
`frontColorFiber ℱ c i` and every `s ∈ ℱ` with `s ⊆ H` has color `c s = i`. -/
theorem nashWilliams_clopenBarrier_ramseyTheorem {ι : Type*} [Finite ι]
    {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsNashWilliamsBarrier ℱ M) (c : Finset ℕ → ι) :
    ∃ (H : Descriptive.InfSubNat) (i : ι),
      (H : Set ℕ) ⊆ M ∧
      Descriptive.infSubCube H ⊆
        {X : Descriptive.InfSubNat | ∃ s ∈ ℱ, IsInitialSegmentOf s ↑X ∧ c s = i} ∧
      ∀ s ∈ ℱ, (s : Set ℕ) ⊆ H → c s = i :=
  nashWilliams_clopenFront_ramseyTheorem ((isNashWilliamsBarrier_iff ℱ M).mp hℱ).1 c

/-- **Schreier Barrier Clopen Ramsey Witness**: every finite coloring of `schreierFamily` admits
an infinite `H : Descriptive.InfSubNat` whose cube `Descriptive.infSubCube H` is homogeneous in
the induced clopen partition and on which `schreierFamily` is monochromatic. -/
theorem nashWilliams_schreierBarrier_ramseyWitness {ι : Type*} [Finite ι] (c : Finset ℕ → ι) :
    ∃ (H : Descriptive.InfSubNat) (i : ι),
      Descriptive.infSubCube H ⊆ frontColorFiber schreierFamily c i ∧
      ∀ s ∈ schreierFamily, (s : Set ℕ) ⊆ H → c s = i := by
  obtain ⟨H, i, -, hcube, hmono⟩ :=
    nashWilliams_clopenBarrier_ramseyTheorem schreierFamily_isNashWilliamsBarrier c
  exact ⟨H, i, hcube, hmono⟩

/-- **Concrete Schreier Parity Ramsey Witness**: there exist `H : Descriptive.InfSubNat` and
`b : Fin 2` such that every Schreier set `s ⊆ H` has `s.card % 2 = b.val`. -/
theorem nashWilliams_schreierBarrier_parityWitness :
    ∃ (H : Descriptive.InfSubNat) (b : Fin 2),
      ∀ s ∈ schreierFamily,
        (s : Set ℕ) ⊆ H → (if s.card % 2 = 0 then (0 : Fin 2) else 1) = b := by
  obtain ⟨H, b, -, hmono⟩ := nashWilliams_schreierBarrier_ramseyWitness
    (fun s : Finset ℕ ↦ if s.card % 2 = 0 then (0 : Fin 2) else 1)
  exact ⟨H, b, hmono⟩

end NashWilliamsClopenRamsey

end

end PaperLib.SetTheory.Ramsey
