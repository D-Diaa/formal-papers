module

public import PaperLib.Order.FreeLattice.Bounded
public import PaperLib.Order.FreeLattice.Canonical

/-!
# Boundedness Hierarchy, `[FJN Thm 2.50]` Join-Dependency, and Doubly-Irreducible Generators

This module develops the `X^{\wedge(\vee\wedge)^k}` hierarchy in `FreeLattice α`
(`FreeLattice.iterMeetJoin`), identifies it with `Lattice.lowerDSet (FreeLattice α)` (`D_k`),
proves `[FJN Thm 2.50]` (`FreeLattice.exists_joinDep_of_supIrred_not_supPrime`), and characterizes
the doubly-irreducible elements of `FreeLattice α` as the generators `FreeLattice.of a`.

## Main declarations

- `Lattice.finInfClosure`, `Lattice.finSupClosure`: finitary nonempty meet and join closures.
- `FreeLattice.iterMeetJoin`, `FreeLattice.iterMeetJoin_finite`,
  `FreeLattice.mem_lowerDSet_zero_iff_mem_iterMeetJoin`,
  `FreeLattice.mem_lowerDSet_succ_iff_mem_iterMeetJoin`,
  `FreeLattice.supIrred_and_mem_lowerDSet_iff`: the `X^{\wedge(\vee\wedge)^k}` hierarchy and its
  identification with `Lattice.lowerDSet (FreeLattice α)`.
- `FreeLattice.exists_joinDep_of_supIrred_not_supPrime`,
  `FreeLattice.supIrred_and_infIrred_iff_exists_of`: join-dependency existence and unique
  doubly-irreducible generators.
-/

@[expose] public section

section BoundedHierarchy

namespace Lattice

variable {L : Type*} [Lattice L]

/-- Finitary nonempty meet closure of a set `S` in a lattice. -/
def finInfClosure (S : Set L) : Set L :=
  {x | ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ T.inf' hT id = x}

/-- Finitary nonempty join closure of a set `S` in a lattice. -/
def finSupClosure (S : Set L) : Set L :=
  {x | ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ T.sup' hT id = x}

lemma finInfClosure_def (S : Set L) : finInfClosure S =
    {x | ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ T.inf' hT id = x} := rfl

lemma finSupClosure_def (S : Set L) : finSupClosure S =
    {x | ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ T.sup' hT id = x} := rfl

@[simp, grind =]
lemma mem_finInfClosure_iff {S : Set L} {x : L} :
    x ∈ finInfClosure S ↔
      ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ T.inf' hT id = x := Iff.rfl

@[simp, grind =]
lemma mem_finSupClosure_iff {S : Set L} {x : L} :
    x ∈ finSupClosure S ↔
      ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ T.sup' hT id = x := Iff.rfl

lemma subset_finInfClosure (S : Set L) : S ⊆ finInfClosure S := fun x hx ↦
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, by simpa using hx, by simp⟩

lemma subset_finSupClosure (S : Set L) : S ⊆ finSupClosure S := fun x hx ↦
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, by simpa using hx, by simp⟩

omit [Lattice L] in
private lemma finOpClosure_finite {S : Set L} (hS : S.Finite)
    (op : ∀ T : Finset L, T.Nonempty → L) :
    {x | ∃ (T : Finset L) (hT : T.Nonempty), (↑T : Set L) ⊆ S ∧ op T hT = x}.Finite := by
  classical
  refine ((hS.toFinset.powerset.filter Finset.Nonempty).attach.image fun T ↦
    op T.1 (Finset.mem_filter.mp T.2).2).finite_toSet.subset ?_
  rintro x ⟨T, hT, hTS, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨T, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun z hz ↦ hS.mem_toFinset.mpr (hTS hz), hT⟩⟩,
    Finset.mem_attach _ _, rfl⟩)

/-- Finitary nonempty meet closure preserves finiteness. -/
theorem finInfClosure_finite {S : Set L} (hS : S.Finite) : (finInfClosure S).Finite :=
  finOpClosure_finite hS fun T hT ↦ T.inf' hT id

/-- Finitary nonempty join closure preserves finiteness. -/
theorem finSupClosure_finite {S : Set L} (hS : S.Finite) : (finSupClosure S).Finite :=
  finOpClosure_finite hS fun T hT ↦ T.sup' hT id

end Lattice

namespace FreeLattice

variable {α : Type*}

/-- The `X^{\wedge(\vee\wedge)^k}` hierarchy in `FreeLattice α`. -/
def iterMeetJoin (α : Type*) : ℕ → Set (FreeLattice α)
  | 0 => Lattice.finInfClosure (Set.range of)
  | k + 1 => Lattice.finInfClosure (Lattice.finSupClosure (iterMeetJoin α k))

@[simp, grind =]
lemma iterMeetJoin_zero_def : iterMeetJoin α 0 = Lattice.finInfClosure (Set.range of) := rfl

@[simp, grind =]
lemma iterMeetJoin_succ_def (k : ℕ) : iterMeetJoin α (k + 1) =
    Lattice.finInfClosure (Lattice.finSupClosure (iterMeetJoin α k)) := rfl

/-- `iterMeetJoin α` is monotone in the level `k`. -/
theorem iterMeetJoin_mono {k m : ℕ} (h : k ≤ m) : iterMeetJoin α k ⊆ iterMeetJoin α m := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    exact ih.trans ((Lattice.subset_finSupClosure _).trans (Lattice.subset_finInfClosure _))

/-- `iterMeetJoin α k` is finite whenever `α` is finite (in particular for `α = Fin n`). -/
theorem iterMeetJoin_finite [Finite α] (k : ℕ) : (iterMeetJoin α k).Finite := by
  induction k with
  | zero => exact Lattice.finInfClosure_finite ((Set.finite_univ.image of).subset
      (by rintro _ ⟨a, rfl⟩; exact ⟨a, trivial, rfl⟩))
  | succ k ih => exact Lattice.finInfClosure_finite (Lattice.finSupClosure_finite ih)

/-- Each finite-stage sub-poset `iterMeetJoin α k` is finite when `α` is finite. -/
instance instFinite_iterMeetJoin [Finite α] (k : ℕ) : Finite (iterMeetJoin α k) :=
  (iterMeetJoin_finite k).to_subtype

private lemma sup'_le_pair_of_joinCoverRefines [DecidableEq (FreeLattice α)]
    {U : Finset (FreeLattice α)} (hU : U.Nonempty)
    {a b : FreeLattice α} (href : Lattice.JoinCoverRefines U {a, b}) : U.sup' hU id ≤ a ⊔ b :=
  Finset.sup'_le hU id fun u hu ↦ let ⟨_, hv, huv⟩ := href u hu
    Finset.mem_insert.mp hv |>.elim (fun h ↦ h ▸ huv.trans le_sup_left)
      fun h ↦ (Finset.mem_singleton.mp h) ▸ huv.trans le_sup_right

/-- Exact characterization of `D_0(FreeLattice α)` (`SupPrime w`): `w` is a nonempty finite meet
of generators and is not minimal. -/
theorem mem_lowerDSet_zero_iff_mem_iterMeetJoin (w : FreeLattice α) :
    w ∈ Lattice.lowerDSet (FreeLattice α) 0 ↔ ¬ IsMin w ∧ w ∈ iterMeetJoin α 0 := by
  classical
  rw [Lattice.mem_lowerDSet_zero_iff]
  refine ⟨fun hw ↦ ⟨hw.not_isMin, ?_⟩, fun ⟨hnmin, hw⟩ ↦ ⟨hnmin, fun {a b} hle ↦ ?_⟩⟩
  · obtain ⟨M, ⟨hM, hMinf, -, -⟩, hMfac⟩ := exists_canonicalMeet_with_factors w
    refine ⟨M, hM, fun m hm ↦ ?_, hMinf⟩
    rcases hMfac m hm with ⟨a, rfl⟩ | ⟨m₁, m₂, hm_eq, h1, h2⟩
    · exact ⟨a, rfl⟩
    · rcases hw.2 (hm_eq ▸ hMinf ▸ Finset.inf'_le id hm) with h | h <;>
        [exact (h1 h).elim; exact (h2 h).elim]
  · obtain ⟨T, hT, hTrng, rfl⟩ := hw
    have hpair : T.inf' hT id ≤ ({a, b} : Finset (FreeLattice α)).sup'
        ⟨a, Finset.mem_insert_self _ _⟩ id := by simpa [Finset.sup'_insert] using hle
    rcases (freeLattice_satisfiesWhitman α).inf'_le_sup' hT
        ⟨a, Finset.mem_insert_self _ _⟩ id id hpair with ⟨t, ht, htle⟩ | ⟨c, hc, hcle⟩
    · obtain ⟨x, hx⟩ := hTrng ht
      rw [← hx, Finset.sup'_insert ⟨b, Finset.mem_singleton_self b⟩,
        Finset.sup'_singleton, id_eq] at htle
      rcases (of_le_sup_iff x a b).mp htle with hxa | hxb <;>
        [exact Or.inl ((Finset.inf'_le id ht).trans (hx ▸ hxa));
         exact Or.inr ((Finset.inf'_le id ht).trans (hx ▸ hxb))]
    · exact Finset.mem_insert.mp hc |>.elim (fun h ↦ Or.inl (h ▸ hcle))
        fun h ↦ Or.inr ((Finset.mem_singleton.mp h) ▸ hcle)

/-- For `k ≥ 1` (written `k + 1`), `D_{k+1}(FreeLattice α)` coincides unconditionally with
`iterMeetJoin α (k + 1)`. -/
theorem mem_lowerDSet_succ_iff_mem_iterMeetJoin (k : ℕ) (w : FreeLattice α) :
    w ∈ Lattice.lowerDSet (FreeLattice α) (k + 1) ↔ w ∈ iterMeetJoin α (k + 1) := by
  classical
  induction k generalizing w with
  | zero =>
    refine ⟨fun hw ↦ ?_, fun hw V ⟨hVcov, hVnt⟩ ↦ ?_⟩
    · by_cases hmin : IsMin w
      · obtain ⟨M, ⟨hM, hMinf, -, -⟩, hMfac⟩ := exists_canonicalMeet_with_factors w
        have hM_gen : ∀ m ∈ M, m ∈ iterMeetJoin α 0 := fun m hm ↦ by
          rcases hMfac m hm with ⟨a, rfl⟩ | ⟨m₁, m₂, hm_eq, h1, h2⟩
          · exact Lattice.subset_finInfClosure _ ⟨a, rfl⟩
          · exfalso
            have hw_le : w ≤ m₁ ⊔ m₂ := hm_eq ▸ hMinf ▸ Finset.inf'_le id hm
            have hm1 : w ≤ m₁ := hmin (inf_le_right : m₁ ⊓ w ≤ w) |>.trans inf_le_left
            exact h1 hm1
        exact ⟨M, hM, fun m hm ↦ Lattice.subset_finSupClosure _ (hM_gen m hm), hMinf⟩
      · have hpair : ∀ x y : FreeLattice α, w ≤ x ⊔ y → ¬ w ≤ x → ¬ w ≤ y →
            ∃ (U : Finset (FreeLattice α)) (hU : U.Nonempty),
              (↑U : Set _) ⊆ iterMeetJoin α 0 ∧ w ≤ U.sup' hU id ∧ U.sup' hU id ≤ x ⊔ y :=
          fun x y hle hnx hny ↦ by
            obtain ⟨U, hUsub, hUcov, href⟩ := hw {x, y}
              ⟨(Lattice.isJoinCover_pair_iff w x y).mpr hle,
                fun v hv ↦ Finset.mem_insert.mp hv |>.elim (fun h ↦ h ▸ hnx)
                  fun h ↦ (Finset.mem_singleton.mp h) ▸ hny⟩
            have hUne : U.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              exact hmin ((Lattice.isJoinCover_empty_iff w).mp (hemp ▸ hUcov))
            exact ⟨U, hUne,
              fun u hu ↦ ((mem_lowerDSet_zero_iff_mem_iterMeetJoin u).mp (hUsub hu)).2,
              (Lattice.isJoinCover_iff_le_sup' hUne).mp hUcov,
              sup'_le_pair_of_joinCoverRefines hUne href⟩
        by_cases hred : ∃ w₁ w₂ : FreeLattice α, w = w₁ ⊔ w₂ ∧ ¬ w ≤ w₁ ∧ ¬ w ≤ w₂
        · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hred
          obtain ⟨U, hU, hUk, hUle, hUle2⟩ := hpair w₁ w₂ le_rfl h1 h2
          exact Lattice.subset_finInfClosure _ ⟨U, hU, hUk, le_antisymm hUle2 hUle⟩
        · obtain ⟨M, ⟨hM, hMinf, -, -⟩, hMfac⟩ := exists_canonicalMeet_with_factors w
          have hMsub : ∀ m ∈ M, ∃ (U : Finset (FreeLattice α)) (hU : U.Nonempty),
              (↑U : Set _) ⊆ iterMeetJoin α 0 ∧ w ≤ U.sup' hU id ∧ U.sup' hU id ≤ m :=
            fun m hm ↦ (hMfac m hm).elim
              (fun ⟨a, ha⟩ ↦ ⟨{of a}, ⟨of a, Finset.mem_singleton_self _⟩, fun x hx ↦
                (Finset.mem_singleton.mp hx) ▸ Lattice.subset_finInfClosure _ ⟨a, rfl⟩,
                by rw [← ha, ← hMinf]; exact Finset.inf'_le id hm, by simp [ha]⟩)
              fun ⟨m₁, m₂, heq, h1, h2⟩ ↦ by
                rw [heq] at hm; rw [heq]; exact hpair m₁ m₂ (hMinf ▸ Finset.inf'_le id hm) h1 h2
          choose U hU hUk hwU hUm using hMsub
          refine ⟨M.attach.image fun m ↦ (U m.1 m.2).sup' (hU m.1 m.2) id,
            (M.attach_nonempty_iff.mpr hM).image _, fun x hx ↦ ?_, le_antisymm ?_
            (Finset.le_inf' ((M.attach_nonempty_iff.mpr hM).image _) id fun x hx ↦ ?_)⟩
          · obtain ⟨⟨m, hm⟩, -, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨U m hm, hU m hm, hUk m hm, rfl⟩
          · exact hMinf ▸ Finset.le_inf' hM id fun m hm ↦
              (Finset.inf'_le id (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩) :
                _ ≤ (U m hm).sup' (hU m hm) id).trans (hUm m hm)
          · obtain ⟨⟨m, hm⟩, -, rfl⟩ := Finset.mem_image.mp hx; exact hwU m hm
    · by_cases hmin : IsMin w
      · exact Lattice.isMin_mem_lowerDSet_one hmin V ⟨hVcov, hVnt⟩
      · have hVne : V.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hmin ((Lattice.isJoinCover_empty_iff w).mp (hemp ▸ hVcov))
        obtain ⟨M, hM, hMsup, rfl⟩ := hw
        rcases (freeLattice_satisfiesWhitman α).inf'_le_sup' hM hVne id id
            ((Lattice.isJoinCover_iff_le_sup' hVne).mp hVcov) with ⟨m, hm, hmV⟩ | ⟨v, hv, hMv⟩
        · obtain ⟨J, hJ, hJ0, rfl⟩ := hMsup hm
          have hstep : ∀ j ∈ J, ∃ Uj : Finset (FreeLattice α),
              (↑Uj : Set _) ⊆ Lattice.lowerDSet (FreeLattice α) 0 ∧
              Lattice.IsJoinCover j Uj ∧ Lattice.JoinCoverRefines Uj V := fun j hj ↦ by
            by_cases hjmin : IsMin j
            · exact ⟨∅, by simp, (Lattice.isJoinCover_empty_iff j).mpr hjmin,
                fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
            · have hj0 : j ∈ Lattice.lowerDSet (FreeLattice α) 0 :=
                (mem_lowerDSet_zero_iff_mem_iterMeetJoin j).mpr ⟨hjmin, hJ0 hj⟩
              have hjV : ∃ v ∈ V, j ≤ v := by
                by_contra hntj; push Not at hntj
                exact hj0 V ⟨(Lattice.isJoinCover_iff_le_sup' hVne).mpr
                  ((Finset.le_sup' id hj).trans hmV), hntj⟩
              obtain ⟨v, hv, hjv⟩ := hjV
              exact ⟨{j}, by simpa using hj0, (Lattice.isJoinCover_singleton_iff j j).mpr le_rfl,
                fun x hx ↦ ⟨v, hv, (Finset.mem_singleton.mp hx) ▸ hjv⟩⟩
          choose Uj hUjD hUjcov hrefj using hstep
          let U := J.attach.biUnion fun j ↦ Uj j.1 j.2
          refine ⟨U, fun u hu ↦ ?_, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
          · obtain ⟨⟨j, hj⟩, -, hu'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
            exact hUjD j hj hu'
          · exact (Finset.inf'_le id hm).trans (Finset.sup'_le hJ id fun j hj ↦
              hUjcov j hj x fun u hu ↦
                hx u (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hu⟩))
          · obtain ⟨⟨j, hj⟩, -, hu'⟩ := Finset.mem_biUnion.mp hu; exact hrefj j hj u hu'
        · exact (hVnt v hv hMv).elim
  | succ k ih =>
    refine ⟨fun hw ↦ ?_, fun hw V ⟨hVcov, hVnt⟩ ↦ ?_⟩
    · by_cases hmin : IsMin w
      · obtain ⟨M, ⟨hM, hMinf, -, -⟩, hMfac⟩ := exists_canonicalMeet_with_factors w
        have hM_gen : ∀ m ∈ M, m ∈ iterMeetJoin α (k + 1) := fun m hm ↦ by
          rcases hMfac m hm with ⟨a, rfl⟩ | ⟨m₁, m₂, hm_eq, h1, -⟩
          · exact iterMeetJoin_mono (Nat.zero_le _) (Lattice.subset_finInfClosure _ ⟨a, rfl⟩)
          · exfalso
            exact h1 ((hmin (inf_le_right : m₁ ⊓ w ≤ w)).trans inf_le_left)
        exact ⟨M, hM, fun m hm ↦ Lattice.subset_finSupClosure _ (hM_gen m hm), hMinf⟩
      · have hpair : ∀ x y : FreeLattice α, w ≤ x ⊔ y → ¬ w ≤ x → ¬ w ≤ y →
            ∃ (U : Finset (FreeLattice α)) (hU : U.Nonempty),
              (↑U : Set _) ⊆ iterMeetJoin α (k + 1) ∧ w ≤ U.sup' hU id ∧ U.sup' hU id ≤ x ⊔ y :=
          fun x y hle hnx hny ↦ by
            obtain ⟨U, hUsub, hUcov, href⟩ := hw {x, y}
              ⟨(Lattice.isJoinCover_pair_iff w x y).mpr hle,
                fun v hv ↦ Finset.mem_insert.mp hv |>.elim (fun h ↦ h ▸ hnx)
                  fun h ↦ (Finset.mem_singleton.mp h) ▸ hny⟩
            have hUne : U.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              exact hmin ((Lattice.isJoinCover_empty_iff w).mp (hemp ▸ hUcov))
            exact ⟨U, hUne, fun u hu ↦ (ih u).mp (hUsub hu),
              (Lattice.isJoinCover_iff_le_sup' hUne).mp hUcov,
              sup'_le_pair_of_joinCoverRefines hUne href⟩
        by_cases hred : ∃ w₁ w₂ : FreeLattice α, w = w₁ ⊔ w₂ ∧ ¬ w ≤ w₁ ∧ ¬ w ≤ w₂
        · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hred
          obtain ⟨U, hU, hUk, hUle, hUle2⟩ := hpair w₁ w₂ le_rfl h1 h2
          exact Lattice.subset_finInfClosure _ ⟨U, hU, hUk, le_antisymm hUle2 hUle⟩
        · obtain ⟨M, ⟨hM, hMinf, -, -⟩, hMfac⟩ := exists_canonicalMeet_with_factors w
          have hMsub : ∀ m ∈ M, ∃ (U : Finset (FreeLattice α)) (hU : U.Nonempty),
              (↑U : Set _) ⊆ iterMeetJoin α (k + 1) ∧ w ≤ U.sup' hU id ∧ U.sup' hU id ≤ m :=
            fun m hm ↦ (hMfac m hm).elim
              (fun ⟨a, ha⟩ ↦ ⟨{of a}, ⟨of a, Finset.mem_singleton_self _⟩, fun x hx ↦
                (Finset.mem_singleton.mp hx) ▸ iterMeetJoin_mono (Nat.zero_le _)
                  (Lattice.subset_finInfClosure _ ⟨a, rfl⟩),
                by rw [← ha, ← hMinf]; exact Finset.inf'_le id hm, by simp [ha]⟩)
              fun ⟨m₁, m₂, heq, h1, h2⟩ ↦ by
                rw [heq] at hm; rw [heq]; exact hpair m₁ m₂ (hMinf ▸ Finset.inf'_le id hm) h1 h2
          choose U hU hUk hwU hUm using hMsub
          refine ⟨M.attach.image fun m ↦ (U m.1 m.2).sup' (hU m.1 m.2) id,
            (M.attach_nonempty_iff.mpr hM).image _, fun x hx ↦ ?_, le_antisymm ?_
            (Finset.le_inf' ((M.attach_nonempty_iff.mpr hM).image _) id fun x hx ↦ ?_)⟩
          · obtain ⟨⟨m, hm⟩, -, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨U m hm, hU m hm, hUk m hm, rfl⟩
          · exact hMinf ▸ Finset.le_inf' hM id fun m hm ↦
              (Finset.inf'_le id (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩) :
                _ ≤ (U m hm).sup' (hU m hm) id).trans (hUm m hm)
          · obtain ⟨⟨m, hm⟩, -, rfl⟩ := Finset.mem_image.mp hx; exact hwU m hm
    · by_cases hmin : IsMin w
      · exact Lattice.lowerDSet_mono (FreeLattice α) (Nat.le_add_left 1 (k + 1))
          (Lattice.isMin_mem_lowerDSet_one hmin) V ⟨hVcov, hVnt⟩
      · have hVne : V.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hmin ((Lattice.isJoinCover_empty_iff w).mp (hemp ▸ hVcov))
        obtain ⟨M, hM, hMsup, rfl⟩ := hw
        rcases (freeLattice_satisfiesWhitman α).inf'_le_sup' hM hVne id id
            ((Lattice.isJoinCover_iff_le_sup' hVne).mp hVcov) with ⟨m, hm, hmV⟩ | ⟨v, hv, hMv⟩
        · obtain ⟨J, hJ, hJk, rfl⟩ := hMsup hm
          have hstep : ∀ j ∈ J, ∃ Uj : Finset (FreeLattice α),
              (↑Uj : Set _) ⊆ Lattice.lowerDSet (FreeLattice α) (k + 1) ∧
              Lattice.IsJoinCover j Uj ∧ Lattice.JoinCoverRefines Uj V := fun j hj ↦ by
            by_cases htriv : ∃ v ∈ V, j ≤ v
            · obtain ⟨v, hv, hjv⟩ := htriv
              exact ⟨{j}, by simpa using (ih j).mpr (hJk hj),
                (Lattice.isJoinCover_singleton_iff j j).mpr le_rfl,
                fun x hx ↦ ⟨v, hv, (Finset.mem_singleton.mp hx) ▸ hjv⟩⟩
            · push Not at htriv
              exact Lattice.lowerDSet_mono (FreeLattice α) (Nat.le_succ (k + 1))
                ((ih j).mpr (hJk hj)) V ⟨(Lattice.isJoinCover_iff_le_sup' hVne).mpr
                  ((Finset.le_sup' id hj).trans hmV), htriv⟩
          choose Uj hUjD hUjcov hrefj using hstep
          let U := J.attach.biUnion fun j ↦ Uj j.1 j.2
          refine ⟨U, fun u hu ↦ ?_, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
          · obtain ⟨⟨j, hj⟩, -, hu'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
            exact hUjD j hj hu'
          · exact (Finset.inf'_le id hm).trans (Finset.sup'_le hJ id fun j hj ↦
              hUjcov j hj x fun u hu ↦
                hx u (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hu⟩))
          · obtain ⟨⟨j, hj⟩, -, hu'⟩ := Finset.mem_biUnion.mp hu; exact hrefj j hj u hu'
        · exact (hVnt v hv hMv).elim

/-- Join-irreducibles of `D_k(FreeLattice α)` coincide with the join-irreducibles of
`iterMeetJoin α k` whenever `¬ IsMin w` (and unconditionally for `k ≥ 1`). -/
theorem supIrred_and_mem_lowerDSet_iff (k : ℕ) (w : FreeLattice α) :
    SupIrred w ∧ w ∈ Lattice.lowerDSet (FreeLattice α) k ↔
      SupIrred w ∧ w ∈ iterMeetJoin α k := by
  cases k with
  | zero =>
    rw [mem_lowerDSet_zero_iff_mem_iterMeetJoin]
    exact ⟨fun ⟨hs, _, hm⟩ ↦ ⟨hs, hm⟩, fun ⟨hs, hm⟩ ↦ ⟨hs, hs.not_isMin, hm⟩⟩
  | succ k =>
    exact and_congr_right fun _ ↦ mem_lowerDSet_succ_iff_mem_iterMeetJoin k w

/-- In `FreeLattice α`, every sup-irreducible non-sup-prime element `u` admits a
sup-irreducible element `v` with `Lattice.JoinDep (FreeLattice α) u v`. -/
theorem exists_joinDep_of_supIrred_not_supPrime {u : FreeLattice α}
    (hu : SupIrred u) (hnp : ¬ SupPrime u) :
    ∃ v : FreeLattice α, Lattice.JoinDep (FreeLattice α) u v := by
  classical
  have hu0 : u ∉ iterMeetJoin α 0 := fun h0 ↦ hnp
    ((mem_lowerDSet_zero_iff_mem_iterMeetJoin u).mpr ⟨hu.not_isMin, h0⟩ |>
      (Lattice.mem_lowerDSet_zero_iff).mp)
  obtain ⟨M, ⟨hM, hMinf, hManti, -⟩, hMfac⟩ := exists_canonicalMeet_with_factors u
  obtain ⟨m, hm, m₁, m₂, hm_eq, hm1, hm2⟩ :
      ∃ m ∈ M, ∃ m₁ m₂ : FreeLattice α, m = m₁ ⊔ m₂ ∧ ¬ u ≤ m₁ ∧ ¬ u ≤ m₂ := by
    by_contra hall; apply hu0; refine ⟨M, hM, fun m hm ↦ ?_, hMinf⟩
    exact (hMfac m hm).elim (fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩)
      fun ⟨m₁, m₂, heq, h1, h2⟩ ↦ (hall ⟨m, hm, m₁, m₂, heq, h1, h2⟩).elim
  have hm_nmin : ¬ IsMin m :=
    fun hmin ↦ hm1 ((hMinf ▸ Finset.inf'_le id hm).trans (hmin (hm_eq ▸ le_sup_left)))
  obtain ⟨J, hJcan, -⟩ := exists_canonicalJoin_with_factors m
  have ⟨hJ, hJsup, hJanti, hJref⟩ := hJcan
  have hnuJ : ∀ v ∈ J, ¬ u ≤ v := fun v hv huv ↦ by
    obtain ⟨b, hb, hvb⟩ := hJref {m₁, m₂} ⟨m₁, Finset.mem_insert_self _ _⟩
      (by simpa [Finset.sup'_insert] using hm_eq.symm) v hv
    rcases Finset.mem_insert.mp hb with rfl | hb' <;>
      [exact hm1 (huv.trans hvb); exact hm2 (huv.trans ((Finset.mem_singleton.mp hb') ▸ hvb))]
  have ⟨v, hv⟩ := hJ
  have hJ'_ne : (J.erase v).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hJeq : J = {v} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hJ, fun x hx ↦
      by_contra fun hne ↦ Finset.notMem_empty x (hemp ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)⟩
    rcases ((by simpa [hJeq] using hJsup : v = m) ▸ hJcan.supIrred_of_mem hm_nmin hv).2
        hm_eq.symm with h1 | h2 <;>
      [exact hm1 ((hMinf ▸ Finset.inf'_le id hm).trans h1.symm.le);
       exact hm2 ((hMinf ▸ Finset.inf'_le id hm).trans h2.symm.le)]
  let q := (J.erase v).sup' hJ'_ne id
  refine ⟨v, fun huv ↦ hnuJ v hv huv.le,
    hJcan.supIrred_of_mem hm_nmin hv, q, ?_, fun s hs hus ↦ ?_⟩
  · have hsp : (insert v (J.erase v)).sup' ⟨v, Finset.mem_insert_self _ _⟩ id = v ⊔ q := by
      rw [Finset.sup'_insert hJ'_ne]; rfl
    exact (hMinf ▸ Finset.inf'_le id hm).trans (hJsup.symm.trans
      ((Finset.sup'_congr hJ (Finset.insert_erase hv).symm fun _ _ ↦ rfl).trans hsp)).le
  · let B := insert s (J.erase v); have hB : B.Nonempty := ⟨s, Finset.mem_insert_self _ _⟩
    have hBsup : B.sup' hB id = s ⊔ q := by dsimp [B, q]; rw [Finset.sup'_insert hJ'_ne]; rfl
    rcases (freeLattice_satisfiesWhitman α).inf'_le_sup' hM hB id id
        (by rwa [hMinf, hBsup]) with ⟨m', hm', hm'B⟩ | ⟨b, hb, hub⟩
    · have hBm : B.sup' hB id ≤ m := hBsup ▸ sup_le (hs.le.trans (hJsup ▸ Finset.le_sup' id hv))
        (Finset.sup'_le hJ'_ne id fun z hz ↦ hJsup ▸ Finset.le_sup' id (Finset.erase_subset v J hz))
      obtain ⟨b, hbB, hvb⟩ :=
        hJref B hB (le_antisymm hBm ((hManti.eq hm' hm (hm'B.trans hBm)) ▸ hm'B)) v hv
      rcases Finset.mem_insert.mp hbB with rfl | hb'
      · exact hs.not_ge hvb
      · obtain ⟨hne, hbJ⟩ := Finset.mem_erase.mp hb'; exact hJanti hv hbJ hne.symm hvb
    · exact Finset.mem_insert.mp hb |>.elim (fun h ↦ hnuJ v hv (hMinf ▸ (h ▸ hub).trans hs.le))
        fun h ↦ hnuJ b (Finset.erase_subset v J h) (hMinf ▸ hub)

/-- The generators `FreeLattice.of a` are the unique doubly-irreducible (`SupIrred ∧ InfIrred`)
elements of `FreeLattice α` when `α` is nontrivial. -/
theorem supIrred_and_infIrred_iff_exists_of [Nontrivial α] (x : FreeLattice α) :
    SupIrred x ∧ InfIrred x ↔ ∃ a : α, x = of a := by
  classical
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ?_, fun ⟨a, ha⟩ ↦
    ⟨ha ▸ (of_supPrime a).supIrred, ha ▸ (of_infPrime a).infIrred⟩⟩
  have hex : ∃ n : ℕ, ∃ t : LatticeTerm α, mk t = x ∧ t.size = n :=
    let ⟨t, ht⟩ := Quotient.exists_rep x; ⟨t.size, t, ht, rfl⟩
  obtain ⟨t, htx, htsize⟩ := Nat.find_spec hex
  have hmin : ∀ s : LatticeTerm α, mk s = x → t.size ≤ s.size :=
    fun s hs ↦ htsize ▸ Nat.find_min' hex ⟨s, hs, rfl⟩
  cases t with
  | var a => exact ⟨a, htx.symm⟩
  | sup t₁ t₂ =>
    rcases hsup.2 (by rw [← htx, mk_sup] : mk t₁ ⊔ mk t₂ = x) with h | h <;>
      [have hs := hmin t₁ h; have hs := hmin t₂ h] <;>
      simp only [LatticeTerm.size_sup] at hs <;> omega
  | inf t₁ t₂ =>
    rcases hinf.2 (by rw [← htx, mk_inf] : mk t₁ ⊓ mk t₂ = x) with h | h <;>
      [have hs := hmin t₁ h; have hs := hmin t₂ h] <;>
      simp only [LatticeTerm.size_inf] at hs <;> omega

end FreeLattice

end BoundedHierarchy

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: in `FreeLattice (Fin 3)`, `u = (of 0 ⊔ of 1) ⊓ (of 0 ⊔ of 2)`
satisfies `JoinDep (FreeLattice (Fin 3)) u v` for some `v`. -/
theorem FreeLattice.exists_joinDep_fin_three :
    ∃ u v : FreeLattice (Fin 3), Lattice.JoinDep (FreeLattice (Fin 3)) u v := by
  let u : FreeLattice (Fin 3) := (of (0 : Fin 3) ⊔ of 1) ⊓ (of 0 ⊔ of 2)
  obtain ⟨v, hv⟩ := exists_joinDep_of_supIrred_not_supPrime
    ((freeLattice_satisfiesWhitman (Fin 3)).supIrred_inf (by decide) (by decide) fun h ↦
      (by decide : ¬ u ≤ of (0 : Fin 3)) (h (le_inf le_sup_left le_sup_left)))
    fun hp ↦ by
      rcases hp.2 (inf_le_left : u ≤ of 0 ⊔ of 1) with h0 | h1 <;>
        [exact (by decide : ¬ u ≤ of (0 : Fin 3)) h0;
         exact (by decide : ¬ u ≤ of (1 : Fin 3)) h1]
  exact ⟨u, v, hv⟩

/-- Non-tautology witness: in `FreeLattice (Fin 3)`, `of 0 ⊔ of 1` is `SupPrime` and therefore
does not lie in `iterMeetJoin (Fin 3) 0`. -/
theorem FreeLattice.exists_not_mem_iterMeetJoin_zero :
    ∃ w : FreeLattice (Fin 3), w ∉ iterMeetJoin (Fin 3) 0 := by
  refine ⟨of 0 ⊔ of 1, fun h ↦ ?_⟩
  have hsp : SupPrime (of (0 : Fin 3) ⊔ of 1) :=
    ((mem_lowerDSet_zero_iff_mem_iterMeetJoin _).mpr
      ⟨fun hmin ↦ (by decide : ¬ of (0 : Fin 3) ⊔ of 1 ≤ of 0) (hmin le_sup_left), h⟩ |>
        (Lattice.mem_lowerDSet_zero_iff).mp)
  rcases hsp.2 (le_refl (of (0 : Fin 3) ⊔ of 1)) with h0 | h1
  · exact (by decide : ¬ of (0 : Fin 3) ⊔ of 1 ≤ of 0) h0
  · exact (by decide : ¬ of (0 : Fin 3) ⊔ of 1 ≤ of 1) h1

end Witnesses
