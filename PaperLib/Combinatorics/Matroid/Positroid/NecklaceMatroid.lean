module

public import PaperLib.Combinatorics.Matroid.Positroid.ArrowCount
public import PaperLib.Combinatorics.Matroid.LatticePath

/-!
# Oh's Positroid Construction from Decorated Permutations and Grassmann Necklaces

Constructs the matroid `PaperLib.Matroid.DecoratedPerm.toMatroid` (and
`PaperLib.Matroid.GrassmannNecklace.toMatroid`) on `Set.univ : Set (Fin n)` from the
intersecting-submodular CCW rank bound `ccwSubmod` via `Matroid.ofIntersectingSubmodular`, proves
Oh's cyclic-Gale basis characterization, Whitney duality, injectivity, loop/coloop identification,
Oh–Xiang's cyclic-interval rank formula, the CW rank upper bound, and Mcalmon–Oh's partition rank
formula.

## Main declarations

- `PaperLib.Matroid.DecoratedPerm.toMatroid`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_indep_coe_iff`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_isBase_coe_iff`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_rank`:
  Oh's positroid construction and cyclic-Gale basis characterization.
- `PaperLib.Matroid.DecoratedPerm.toMatroid_dual`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_eq_iff`,
  `PaperLib.Matroid.DecoratedPerm.isLoop_toMatroid_iff`,
  `PaperLib.Matroid.DecoratedPerm.isColoop_toMatroid_iff`:
  duality, injectivity, and loop/coloop correspondence.
- `PaperLib.Matroid.DecoratedPerm.toMatroid_rk_cyclicIcc`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_rk_add_cwCount_le`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_rk_le_card_sub_cwCount`,
  `PaperLib.Matroid.DecoratedPerm.exists_isPartition_toMatroid_rk_eq_sum_ccwCount`:
  Oh–Xiang cyclic-interval rank formula, proper-subset CW upper bound, and Mcalmon–Oh partition
  rank formula.
- `PaperLib.Matroid.GrassmannNecklace.toMatroid`,
  `PaperLib.Matroid.GrassmannNecklace.toMatroid_isBase_coe_iff`,
  `PaperLib.Matroid.GrassmannNecklace.toMatroid_rank`,
  `PaperLib.Matroid.GrassmannNecklace.toMatroid_toDecoratedPerm`,
  `PaperLib.Matroid.DecoratedPerm.toMatroid_toGrassmannNecklace`:
  Grassmann-necklace matroid API.
-/

public section

namespace PaperLib.Matroid

open _root_.Matroid

namespace DecoratedPerm

section CyclicHelpers

private lemma val_finCycle_symm_shift {n : ℕ} (a u x : Fin n) :
    ((finCycle u).symm x).val =
      if ((finCycle a).symm u).val ≤ ((finCycle a).symm x).val
      then ((finCycle a).symm x).val - ((finCycle a).symm u).val
      else ((finCycle a).symm x).val + n - ((finCycle a).symm u).val := by
  match n with
  | 0 => exact a.elim0
  | m + 1 =>
    have hshift : (finCycle u).symm x = (finCycle a).symm x - (finCycle a).symm u :=
      (sub_sub_sub_cancel_right x u a).symm
    rw [hshift, Fin.val_sub]
    have hu := ((finCycle a).symm u).isLt; have hx := ((finCycle a).symm x).isLt
    split_ifs with hux
    · rw [show m + 1 - ((finCycle a).symm u).val + ((finCycle a).symm x).val =
          (((finCycle a).symm x).val - ((finCycle a).symm u).val) + 1 * (m + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show m + 1 - ((finCycle a).symm u).val + ((finCycle a).symm x).val =
          ((finCycle a).symm x).val + (m + 1) - ((finCycle a).symm u).val by omega,
        Nat.mod_eq_of_lt (by omega)]

private lemma val_finCycle_symm_pred_self {n : ℕ} [NeZero n] (a : Fin n) :
    ((finCycle a).symm ((finRotate n).symm a)).val = n - 1 := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · have hpred : (finRotate (m + 1)).symm a = a - 1 := by
      apply (finRotate (m + 1)).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp only [coe_finRotate]
      rcases m with _ | m'
      · simp [Fin.eq_zero a]
      · have ha := a.isLt; have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
        by_cases ha0 : a.val = 0
        · have ham : a - 1 = Fin.last (m' + 1) := by apply Fin.ext; simp [Fin.val_sub, ha0]
          rw [ite_eq_left ham, ha0]
        · have ham : a - 1 ≠ Fin.last (m' + 1) := fun heq ↦ by
            have hv := congr_arg Fin.val heq
            rw [Fin.val_sub, h1, Fin.val_last,
              show m' + 2 - 1 + a.val = (a.val - 1) + 1 * (m' + 2) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          rw [ite_eq_right ham]
          change a.val = (a - 1).val + 1
          rw [Fin.val_sub, h1, show m' + 2 - 1 + a.val = (a.val - 1) + 1 * (m' + 2) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hpred, show (finCycle a).symm (a - 1) = (a - 1) - a by rfl, sub_sub_cancel_left]
    rcases m with _ | m'
    · simp
    · have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
      rw [show (-1 : Fin (m' + 2)) = 0 - 1 by simp, Fin.val_sub, h1,
        show m' + 2 - 1 + (0 : Fin (m' + 2)).val = m' + 1 by simp, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma val_finCycle_symm_finRotate {n : ℕ} {a x : Fin n}
    (hx : x ≠ (finRotate n).symm a) :
    ((finCycle a).symm (finRotate n x)).val = ((finCycle a).symm x).val + 1 := by
  match n with
  | 0 => exact a.elim0
  | m + 1 =>
    have hnot_last : (finCycle a).symm x ≠ Fin.last m := fun hlast ↦ by
      have heq := congr_arg (finRotate (m + 1) ∘ finCycle a) hlast
      dsimp only [Function.comp_def] at heq; rw [Equiv.apply_symm_apply] at heq
      apply hx; apply (finRotate (m + 1)).injective; rw [Equiv.apply_symm_apply, heq]
      apply Fin.ext; simp only [coe_finRotate, finCycle_apply]
      rcases m with _ | m'
      · simp [Fin.eq_zero a]
      · have ha := a.isLt; have hlast_eq : (Fin.last (m' + 1)).val = m' + 1 := rfl
        by_cases ha0 : a.val = 0
        · have ha_zero : a = 0 := Fin.ext ha0
          rw [ite_eq_left (by simp [ha_zero]), ha0]
        · have hne : Fin.last (m' + 1) + a ≠ Fin.last (m' + 1) := fun h ↦ by
            have hv := congr_arg Fin.val h
            rw [Fin.val_add, hlast_eq,
              show m' + 1 + a.val = (a.val - 1) + 1 * (m' + 2) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          rw [ite_eq_right hne, Fin.val_add, hlast_eq,
            show m' + 1 + a.val = (a.val - 1) + 1 * (m' + 2) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
    rcases m with _ | m'
    · exact absurd (Fin.eq_zero _) hnot_last
    · change (finRotate (m' + 2) x - a).val = (x - a).val + 1
      have hrx : finRotate (m' + 2) x = x + 1 := by
        apply Fin.ext; simp only [coe_finRotate, Fin.val_add]
        have hx' := x.isLt; have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
        by_cases hxl : x = Fin.last (m' + 1)
        · rw [ite_eq_left hxl, hxl, Fin.val_last, h1, Nat.mod_self]
        · rw [ite_eq_right hxl, h1, Nat.mod_eq_of_lt (by
            have : x.val ≠ m' + 1 := fun hv ↦ hxl (Fin.ext hv); omega)]
      rw [hrx, add_sub_right_comm x 1 a, Fin.val_add]
      have hxa := (x - a).isLt; have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by
        have : (x - a).val ≠ m' + 1 := fun hv ↦ hnot_last (Fin.ext hv); omega)]

private lemma antiExceedance_cyclicGaleLe_antiExceedance {n : ℕ} (π : DecoratedPerm n)
    (i r : Fin n) :
    Finset.CyclicGaleLe r (π.antiExceedance r) (π.antiExceedance i) := by
  have hmem := BoundedAffinePerm.grassmannNecklace_mem_positroidBases
    (equivBoundedAffinePerm n π) i
  rw [BoundedAffinePerm.mem_positroidBases_iff] at hmem
  have hleft : (π.antiExceedance r).map (finCycle r).symm.toEmbedding =
      (equivBoundedAffinePerm n π).juggling r := by
    rw [← grassmannNecklace_equivBoundedAffinePerm,
      BoundedAffinePerm.grassmannNecklace_map_finCycle_symm]
  rw [Finset.cyclicGaleLe_def, hleft, ← grassmannNecklace_equivBoundedAffinePerm]
  exact hmem.2 r

end CyclicHelpers

section ConstructionAndOhBases

variable {n : ℕ}

private noncomputable def nonloopMatroid (π : DecoratedPerm n) : Matroid (Fin n) :=
  ofIntersectingSubmodular π.nonloopGround π.ccwSubmod
    (fun _ _ hXY _ hX ↦ π.ccwSubmod_mono hXY hX)
    π.isIntersectingSubmodularOn_ccwSubmod
    (fun _ hXE hX ↦ π.ccwSubmod_nonneg hXE hX)

/-- The **positroid** `π.toMatroid : Matroid (Fin n)` associated to a decorated permutation `π`,
constructed from the intersecting-submodular CCW rank bound on non-loops and extended by loops to
`Set.univ : Set (Fin n)` (Oh; Mcalmon–Oh). -/
noncomputable def toMatroid (π : DecoratedPerm n) : Matroid (Fin n) :=
  π.nonloopMatroid ↾ Set.univ

theorem toMatroid_def (π : DecoratedPerm n) :
    π.toMatroid =
      (ofIntersectingSubmodular π.nonloopGround π.ccwSubmod
        (fun _ _ hXY _ hX ↦ π.ccwSubmod_mono hXY hX)
        π.isIntersectingSubmodularOn_ccwSubmod
        (fun _ hXE hX ↦ π.ccwSubmod_nonneg hXE hX)) ↾ Set.univ := by
  exact Eq.refl _

@[simp, grind =] theorem toMatroid_ground (π : DecoratedPerm n) : π.toMatroid.E = Set.univ := by
  rw [toMatroid, restrict_ground_eq]

instance instFiniteToMatroid (π : DecoratedPerm n) : π.toMatroid.Finite :=
  ⟨Set.finite_univ⟩

/-- Independence characterization in `π.toMatroid`: a finite subset `I : Finset (Fin n)` is
independent if and only if `X.card + π.ccwCount (Finset.univ \ X) ≤ π.rank` for every nonempty
`X ⊆ I`. -/
theorem toMatroid_indep_coe_iff (π : DecoratedPerm n) {I : Finset (Fin n)} :
    π.toMatroid.Indep (I : Set (Fin n)) ↔
      ∀ ⦃X : Finset (Fin n)⦄, X ⊆ I → X.Nonempty →
        X.card + π.ccwCount (Finset.univ \ X) ≤ π.rank := by
  rw [toMatroid, restrict_indep_iff, and_iff_left (Set.subset_univ _), nonloopMatroid,
    ofIntersectingSubmodular_indep_coe_iff]
  constructor
  · rintro ⟨_, hbound⟩ X hXI hXne
    have hz := hbound hXI hXne; rw [ccwSubmod_def] at hz; omega
  · intro hbound
    refine ⟨fun e heI ↦ ?_, fun X hXI hXne ↦ ?_⟩
    · rw [mem_nonloopGround_iff]
      intro hl
      have h1 := hbound (Finset.singleton_subset_iff.mpr heI) (Finset.singleton_nonempty e)
      rw [Finset.card_singleton, show Finset.univ \ ({e} : Finset (Fin n)) =
          Finset.univ.erase e by ext; simp, π.ccwCount_univ_erase_of_isLoop hl] at h1
      omega
    · rw [ccwSubmod_def]; have h1 := hbound hXI hXne; omega

private lemma card_le_rank_of_indep {π : DecoratedPerm n} {I : Finset (Fin n)}
    (hI : π.toMatroid.Indep (I : Set (Fin n))) : I.card ≤ π.rank := by
  by_cases hIne : I.Nonempty
  · have h := (π.toMatroid_indep_coe_iff.mp hI) Finset.Subset.rfl hIne; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.card_empty]; exact Nat.zero_le _

private lemma val_finCycle_symm_self {n : ℕ} (u : Fin n) :
    ((finCycle u).symm u).val = 0 := by
  have _ : NeZero n := ⟨u.pos.ne'⟩; simp

private lemma finCycle_symm_val_ne_zero {n : ℕ} {u x : Fin n} (h : x ≠ u) :
    ((finCycle u).symm x).val ≠ 0 := fun hv ↦ h ((finCycle u).symm.injective (Fin.ext (by
  rw [hv, val_finCycle_symm_self])))

private lemma cyclicLt_asym_pair {u₁ u₂ y : Fin n} (hne : u₁ ≠ u₂)
    (h1 : Fin.CyclicLt u₁ y u₂) (h2 : Fin.CyclicLt u₂ y u₁) : False := by
  rw [Fin.cyclicLt_def, Fin.lt_def, val_finCycle_symm_shift u₁ u₂ y,
    val_finCycle_symm_shift u₁ u₂ u₁] at h2
  rw [Fin.cyclicLt_def, Fin.lt_def] at h1
  have hu₁ := val_finCycle_symm_self u₁
  have hneq := finCycle_symm_val_ne_zero hne.symm
  rw [hu₁] at h2
  split_ifs at h2 <;> omega

private lemma cyclicLt_mem_sdiff_cyclicIcc_iff {u v y : Fin n} (huv : u ≠ v) (hyu : y ≠ u) :
    Fin.CyclicLt u y v ↔ y ∈ Finset.univ \ Fin.cyclicIcc v u := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, Fin.mem_cyclicIcc, true_and, Fin.not_cyclicLe]
  rw [Fin.cyclicLt_def, Fin.cyclicLt_def, Fin.lt_def, Fin.lt_def,
    val_finCycle_symm_shift u v u, val_finCycle_symm_shift u v y]
  have hu := val_finCycle_symm_self u
  have hy' := finCycle_symm_val_ne_zero hyu
  have hv' := finCycle_symm_val_ne_zero huv.symm
  rw [hu]
  split_ifs <;> omega

private lemma cyclicLt_mem_cyclicIcc_of_notMem {u v a b z : Fin n} (huv : u ≠ v)
    (hbu : b ≠ u) (hbv : Fin.CyclicLt u b v) (hu_not : u ∉ Fin.cyclicIcc a b)
    (hz : z ∈ Fin.cyclicIcc a b) : Fin.CyclicLt u z v := by
  rw [Fin.mem_cyclicIcc] at hu_not hz; rw [Fin.not_cyclicLe] at hu_not
  rw [Fin.cyclicLt_def, Fin.lt_def] at hbv ⊢
  rw [Fin.cyclicLt_def, Fin.lt_def, val_finCycle_symm_shift u a b,
    val_finCycle_symm_shift u a u] at hu_not
  rw [Fin.cyclicLe_def, Fin.le_def, val_finCycle_symm_shift u a z,
    val_finCycle_symm_shift u a b] at hz
  have hu := val_finCycle_symm_self u
  have hbu' := finCycle_symm_val_ne_zero hbu
  have huv' := finCycle_symm_val_ne_zero huv.symm
  rw [hu] at hu_not
  split_ifs at hu_not hz <;> omega

private lemma indep_of_card_eq_rank_of_forall_cyclicGaleLe {π : DecoratedPerm n}
    {B : Finset (Fin n)} (hcard : B.card = π.rank)
    (hgale : ∀ i : Fin n, Finset.CyclicGaleLe i (π.antiExceedance i) B) :
    π.toMatroid.Indep (B : Set (Fin n)) := by
  rw [toMatroid_indep_coe_iff]
  intro X hXB hXne
  let gap : Fin n → Finset (Fin n) := fun u ↦
    Finset.univ.filter fun y : Fin n ↦ y ∉ X ∧ ∀ z ∈ X, z ≠ u → Fin.CyclicLt u y z
  have hgap_sub : ∀ u : Fin n, gap u ⊆ Finset.univ \ X := fun u y hy ↦ by
    simp only [gap, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and] at hy ⊢
    exact hy.1
  have hgap_disj : (X : Set (Fin n)).PairwiseDisjoint gap := fun u₁ _ u₂ _ hne ↦
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      simp only [gap, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact cyclicLt_asym_pair hne (hy1.2 u₂ ‹_› hne.symm) (hy2.2 u₁ ‹_› hne)
  have hgap_cover : ∀ y ∈ Finset.univ \ X, ∃ u ∈ X, y ∈ gap u := fun y hy ↦ by
    have hyX : y ∉ X := (Finset.mem_sdiff.mp hy).2
    obtain ⟨u, huX, hmin⟩ := X.exists_min_image (fun z ↦ ((finCycle z).symm y).val) hXne
    refine ⟨u, huX, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyX, fun z hzX hzu ↦ ?_⟩⟩
    by_contra hle; rw [Fin.not_cyclicLt] at hle
    have hyu : y ≠ u := fun h ↦ hyX (h ▸ huX)
    have hmin_le := hmin z hzX
    rw [Fin.cyclicLe_def, Fin.le_def] at hle
    rw [val_finCycle_symm_shift u z y] at hmin_le
    have hyu' := finCycle_symm_val_ne_zero hyu
    have hzu' := finCycle_symm_val_ne_zero hzu
    rw [ite_eq_left hle] at hmin_le
    omega
  have hgap_eq_sdiff : ∀ u ∈ X, ∃ v ∈ X, gap u = Finset.univ \ Fin.cyclicIcc v u := by
    intro u huX
    by_cases hsing : (X.erase u).Nonempty
    · obtain ⟨v, hv_er, hv_min⟩ :=
        (X.erase u).exists_min_image (fun z ↦ ((finCycle u).symm z).val) hsing
      have hvX : v ∈ X := (Finset.mem_erase.mp hv_er).2
      have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
      refine ⟨v, hvX, ?_⟩; ext y
      simp only [gap, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyX, hlt_all⟩
        exact (cyclicLt_mem_sdiff_cyclicIcc_iff hvu.symm (fun (h : y = u) ↦ hyX (h ▸ huX))).mp
          (hlt_all v hvX hvu)
      · intro hy_sdiff
        have hyu : y ≠ u := fun h ↦ by simp [h] at hy_sdiff
        have hlt_v := (cyclicLt_mem_sdiff_cyclicIcc_iff hvu.symm hyu).mpr hy_sdiff
        have hyX : y ∉ X := fun hyX' ↦ by
          have hle := hv_min y (Finset.mem_erase.mpr ⟨hyu, hyX'⟩)
          rw [Fin.cyclicLt_def, Fin.lt_def] at hlt_v; omega
        refine ⟨hyX, fun z hzX hzu ↦ ?_⟩
        have hle := hv_min z (Finset.mem_erase.mpr ⟨hzu, hzX⟩)
        rw [Fin.cyclicLt_def, Fin.lt_def] at hlt_v ⊢; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hsing
      refine ⟨u, huX, ?_⟩; ext y
      simp only [gap, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Fin.cyclicIcc_self, Finset.mem_singleton]
      exact ⟨fun ⟨hyX, _⟩ h ↦ hyX (h ▸ huX), fun hyu ↦ ⟨fun hyX ↦ Finset.notMem_empty y
        (hsing ▸ Finset.mem_erase.mpr ⟨hyu, hyX⟩), fun z hzX hzu ↦ absurd
        (Finset.mem_erase.mpr ⟨hzu, hzX⟩) (hsing ▸ Finset.notMem_empty z)⟩⟩
  have hnu_sdiffX : Finset.univ \ X ≠ Finset.univ := fun h ↦ by
    obtain ⟨x, hx⟩ := hXne; have := h ▸ Finset.mem_univ x; simp [hx] at this
  have hccw_sum : π.ccwCount (Finset.univ \ X) = ∑ u ∈ X, π.ccwCount (gap u) := by
    rw [ccwCount_of_ne_univ hnu_sdiffX]
    let S := Finset.univ.filter fun b : Fin n ↦ π.ccwArrow b ⊆ Finset.univ \ X
    let Su : Fin n → Finset (Fin n) := fun u ↦
      Finset.univ.filter fun b : Fin n ↦ π.ccwArrow b ⊆ gap u
    have hbiU : X.biUnion Su = S := by
      ext b; simp only [Finset.mem_biUnion, Su, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, huX, hsub⟩; exact hsub.trans (hgap_sub u)
      · intro hsub
        have hb_sdiff : b ∈ Finset.univ \ X := hsub (π.self_mem_ccwArrow b)
        obtain ⟨u, huX, hbu⟩ := hgap_cover b hb_sdiff
        obtain ⟨v, _, hgap_eq⟩ := hgap_eq_sdiff u huX
        have hnl : ¬ π.IsLoop b := fun hl ↦ hnu_sdiffX (Finset.eq_univ_iff_forall.mpr fun z ↦
          hsub ((ccwArrow_of_isLoop hl).symm ▸ Finset.mem_univ z))
        refine ⟨u, huX, fun z hz ↦ ?_⟩
        rw [ccwArrow_of_not_isLoop hnl] at hz
        have hbu' : b ≠ u := fun h ↦ (Finset.mem_sdiff.mp hb_sdiff).2 (h ▸ huX)
        have hu_not : u ∉ Fin.cyclicIcc (π.toPerm b) b := fun hu_in ↦
          (Finset.mem_sdiff.mp (hsub (by rw [ccwArrow_of_not_isLoop hnl]; exact hu_in))).2 huX
        by_cases huv : u = v
        · subst huv
          rw [hgap_eq, Fin.cyclicIcc_self]
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
          rintro rfl; exact hu_not hz
        · rw [hgap_eq]
          have hbv := (cyclicLt_mem_sdiff_cyclicIcc_iff huv hbu').mpr (hgap_eq ▸ hbu)
          exact (cyclicLt_mem_sdiff_cyclicIcc_iff huv (fun h ↦ hu_not (h ▸ hz))).mp
            (cyclicLt_mem_cyclicIcc_of_notMem huv hbu' hbv hu_not hz)
    have hS_disj : (X : Set (Fin n)).PairwiseDisjoint Su := fun u₁ hu₁ u₂ hu₂ hne ↦
      Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
        exact Finset.disjoint_left.mp (hgap_disj hu₁ hu₂ hne)
          (hb1 (π.self_mem_ccwArrow b)) (hb2 (π.self_mem_ccwArrow b))
    change S.card = ∑ u ∈ X, π.ccwCount (gap u)
    rw [← hbiU, Finset.card_biUnion hS_disj]
    refine Finset.sum_congr rfl fun u huX ↦ ?_
    have hnu_gap : gap u ≠ Finset.univ := fun h ↦ by
      have := hgap_sub u (h ▸ Finset.mem_univ u); simp [huX] at this
    rw [ccwCount_of_ne_univ hnu_gap]
  have hstep_le : ∀ u ∈ X, π.ccwCount (gap u) ≤ (B ∩ gap u).card := fun u huX ↦ by
    obtain ⟨v, _, hgap_eq⟩ := hgap_eq_sdiff u huX; rw [hgap_eq]
    have hccw := π.ccwCount_sdiff_cyclicIcc_add v u
    have hle_I := ((Finset.cyclicGaleLe_iff_card_inter_cyclicIcc v
      (π.antiExceedance v) B).mp (hgale v)).2 u
    have hpart_B := Finset.card_inter_add_card_sdiff B (Fin.cyclicIcc v u)
    have hsdiff_eq : B \ Fin.cyclicIcc v u = B ∩ (Finset.univ \ Fin.cyclicIcc v u) := by
      ext x; simp
    rw [hsdiff_eq, hcard] at hpart_B; omega
  have hsum_B : ∑ u ∈ X, (B ∩ gap u).card ≤ (B \ X).card := by
    have hbi_sub : X.biUnion (fun u ↦ B ∩ gap u) ⊆ B \ X := fun x hx ↦ by
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx; rw [Finset.mem_inter] at hxu
      exact Finset.mem_sdiff.mpr ⟨hxu.1, (Finset.mem_sdiff.mp (hgap_sub u hxu.2)).2⟩
    have hB_disj : (X : Set (Fin n)).PairwiseDisjoint (fun u ↦ B ∩ gap u) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦
        (hgap_disj hu₁ hu₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hB_disj]; exact Finset.card_le_card hbi_sub
  have hB_sdiff := Finset.card_sdiff_add_card_eq_card hXB
  have htot := (hccw_sum ▸ Finset.sum_le_sum hstep_le).trans hsum_B
  omega

/-- **Oh's basis characterization theorem**: for any `π : DecoratedPerm n` and `B : Finset (Fin n)`,
`B` is a base of `π.toMatroid` if and only if `B.card = π.rank` and
`Finset.CyclicGaleLe i (π.antiExceedance i) B` for every `i : Fin n` (Oh 2011, Theorem 6). -/
theorem toMatroid_isBase_coe_iff (π : DecoratedPerm n) (B : Finset (Fin n)) :
    π.toMatroid.IsBase (B : Set (Fin n)) ↔
      B.card = π.rank ∧ ∀ i : Fin n, Finset.CyclicGaleLe i (π.antiExceedance i) B := by
  constructor
  · intro hB
    have hBcard : B.card = π.rank := by
      apply le_antisymm (card_le_rank_of_indep hB.indep)
      cases n with
      | zero => rw [Finset.eq_empty_of_isEmpty B, Finset.card_empty, Nat.le_zero.mp π.rank_le]
      | succ m =>
        let B₀ := π.antiExceedance 0
        have hB₀_ind : π.toMatroid.Indep (B₀ : Set (Fin (m + 1))) :=
          indep_of_card_eq_rank_of_forall_cyclicGaleLe (π.card_antiExceedance 0)
            (fun i ↦ π.antiExceedance_cyclicGaleLe_antiExceedance 0 i)
        have hle := hB₀_ind.encard_le_eRk_of_subset
          (by simp : (B₀ : Set (Fin (m + 1))) ⊆ π.toMatroid.E)
        have hfin : (B₀ : Set (Fin (m + 1))).encard ≤ (B : Set (Fin (m + 1))).encard := by
          calc (B₀ : Set (Fin (m + 1))).encard ≤ π.toMatroid.eRk π.toMatroid.E := hle
            _ = π.toMatroid.eRk (B : Set (Fin (m + 1))) := by
                rw [← hB.spanning.closure_eq, eRk_closure_eq]
            _ = (B : Set (Fin (m + 1))).encard := hB.indep.eRk_eq_encard
        rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hfin
        rwa [π.card_antiExceedance 0] at hfin
    refine ⟨hBcard, fun i ↦ ?_⟩
    rw [Finset.cyclicGaleLe_iff_card_inter_cyclicIcc]
    refine ⟨(π.card_antiExceedance i).trans hBcard.symm, fun j ↦ ?_⟩
    let X := B ∩ Fin.cyclicIcc i j
    by_cases hXne : X.Nonempty
    · have hind := (π.toMatroid_indep_coe_iff.mp hB.indep) Finset.inter_subset_left hXne
      have hne_sdiff : Finset.univ \ X ≠ Finset.univ := fun h ↦ by
        obtain ⟨x, hx⟩ := hXne; have := h ▸ Finset.mem_univ x; simp [hx] at this
      have hmono := π.ccwCount_mono_of_ne_univ
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.inter_subset_right) hne_sdiff
      have hadd := π.ccwCount_sdiff_cyclicIcc_add i j
      omega
    · change X.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hXne, Finset.card_empty]; exact Nat.zero_le _
  · rintro ⟨hcard, hgale⟩
    refine (indep_of_card_eq_rank_of_forall_cyclicGaleLe hcard hgale).isBase_of_forall_insert
      fun e he_ground he_ind ↦ ?_
    have heB : e ∉ B := he_ground.2
    have hle := card_le_rank_of_indep
      (by simpa only [Finset.coe_insert] using he_ind :
        π.toMatroid.Indep ((insert e B : Finset (Fin n)) : Set (Fin n)))
    rw [Finset.card_insert_of_notMem heB, hcard] at hle
    omega

/-- The rank of `π.toMatroid` equals `π.rank`. -/
@[simp] theorem toMatroid_rank (π : DecoratedPerm n) : π.toMatroid.rank = π.rank := by
  cases n with
  | zero =>
    have hr0 : π.rank = 0 := Nat.le_zero.mp π.rank_le
    rw [hr0, ← π.toMatroid.rk_ground, toMatroid_ground,
      Set.eq_empty_of_isEmpty (Set.univ : Set (Fin 0)), rk_empty]
  | succ m =>
    have hB₀ :
        π.toMatroid.IsBase ((π.antiExceedance 0 : Finset (Fin (m + 1))) : Set (Fin (m + 1))) :=
      (π.toMatroid_isBase_coe_iff (π.antiExceedance 0)).mpr
        ⟨π.card_antiExceedance 0, fun i ↦ π.antiExceedance_cyclicGaleLe_antiExceedance 0 i⟩
    have hc := hB₀.ncard_eq_rank
    rw [Set.ncard_coe_finset, π.card_antiExceedance 0] at hc
    exact hc.symm

end ConstructionAndOhBases

section RankFormulasAndDuality

variable {n : ℕ}

/-- **Oh–Xiang cyclic-interval rank formula**: for every `π : DecoratedPerm n` and `i, j : Fin n`,
`π.toMatroid.rk [i, j]_cyc = |[i, j]_cyc| - π.cwCount [i, j]_cyc` (Oh–Xiang 2022, Prop. 3.4). -/
theorem toMatroid_rk_cyclicIcc (π : DecoratedPerm n) (i j : Fin n) :
    π.toMatroid.rk (Fin.cyclicIcc i j : Set (Fin n)) =
      (Fin.cyclicIcc i j).card - π.cwCount (Fin.cyclicIcc i j) := by
  let J := Fin.cyclicIcc i j
  by_cases hJ : J = Finset.univ
  · have hJu : (Fin.cyclicIcc i j : Set (Fin n)) = Set.univ := by
      change (J : Set (Fin n)) = Set.univ; rw [hJ]; simp
    rw [hJu, ← toMatroid_ground π, rk_ground, toMatroid_rank]
    change π.rank = J.card - π.cwCount J
    rw [hJ, cwCount_univ, Finset.card_univ, Fintype.card_fin]
    have hle := π.rank_le; omega
  · have hBi : π.toMatroid.IsBase ((π.antiExceedance i : Finset (Fin n)) : Set (Fin n)) :=
      (π.toMatroid_isBase_coe_iff (π.antiExceedance i)).mpr
        ⟨π.card_antiExceedance i, fun r ↦ π.antiExceedance_cyclicGaleLe_antiExceedance i r⟩
    have hI_ind : π.toMatroid.Indep ((π.antiExceedance i ∩ J : Finset (Fin n)) : Set (Fin n)) :=
      hBi.indep.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
    have hle_rk : (π.antiExceedance i ∩ J).card ≤ π.toMatroid.rk (J : Set (Fin n)) := by
      have h1 := hI_ind.rk_eq_ncard; rw [Set.ncard_coe_finset] at h1; rw [← h1]
      exact π.toMatroid.rk_mono (Finset.coe_subset.mpr Finset.inter_subset_right)
    have hrk_le : π.toMatroid.rk (J : Set (Fin n)) ≤ (π.antiExceedance i ∩ J).card := by
      obtain ⟨I, hI⟩ := π.toMatroid.exists_isBasis (J : Set (Fin n)) (by simp)
      obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
      let Bf : Finset (Fin n) := B.toFinite.toFinset
      have hBf : π.toMatroid.IsBase (Bf : Set (Fin n)) := by
        simpa [Bf, Set.Finite.coe_toFinset] using hB
      have hg := ((π.toMatroid_isBase_coe_iff Bf).mp hBf).2 i
      rw [Finset.cyclicGaleLe_iff_card_inter_cyclicIcc] at hg
      have hIJ : I ⊆ ((Bf ∩ J : Finset (Fin n)) : Set (Fin n)) := fun x hx ↦
        Finset.mem_coe.mpr (Finset.mem_inter.mpr
          ⟨B.toFinite.mem_toFinset.mpr (hIB hx), Finset.mem_coe.mp (hI.subset hx)⟩)
      have hnc := Set.ncard_le_ncard hIJ (Finset.finite_toSet _)
      rw [← hI.rk_eq_ncard, Set.ncard_coe_finset] at hnc
      exact hnc.trans (hg.2 j)
    rw [le_antisymm hrk_le hle_rk, π.card_antiExceedance_inter_cyclicIcc hJ]

private lemma cyclicIcc_subset_or_disjoint {a b u v : Fin n}
    (hnu : Fin.cyclicIcc a b ≠ Finset.univ)
    (hpred : (finRotate n).symm a ∉ Fin.cyclicIcc u v)
    (hsucc : finRotate n b ∉ Fin.cyclicIcc u v) :
    Fin.cyclicIcc u v ⊆ Fin.cyclicIcc a b ∨ Disjoint (Fin.cyclicIcc u v) (Fin.cyclicIcc a b) := by
  have _ : NeZero n := ⟨a.pos.ne'⟩
  have hpred_val := val_finCycle_symm_pred_self a
  have hnot_lt : ¬ (((finCycle a).symm v).val < ((finCycle a).symm u).val) := by
    intro hlt; apply hpred
    rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def,
      val_finCycle_symm_shift a u ((finRotate n).symm a), val_finCycle_symm_shift a u v, hpred_val]
    have hnm1 : ((finCycle a).symm u).val ≤ n - 1 := by
      have := ((finCycle a).symm u).isLt; omega
    split_ifs <;> omega
  have hba_lt : ((finCycle a).symm b).val + 1 < n := by
    by_contra hge
    have hbm : ((finCycle a).symm b).val = n - 1 := by
      have := ((finCycle a).symm b).isLt; omega
    apply hnu; ext x
    simp only [Finset.mem_univ, iff_true, Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def]
    have := ((finCycle a).symm x).isLt; omega
  have hsucc_val : ((finCycle a).symm (finRotate n b)).val = ((finCycle a).symm b).val + 1 :=
    val_finCycle_symm_finRotate fun h ↦ by
      have hv := congr_arg (fun z ↦ ((finCycle a).symm z).val) h
      rw [hpred_val] at hv; omega
  have hI_iff : ∀ x : Fin n, x ∈ Fin.cyclicIcc u v ↔
      ((finCycle a).symm u).val ≤ ((finCycle a).symm x).val ∧
        ((finCycle a).symm x).val ≤ ((finCycle a).symm v).val := fun x ↦ by
    rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def, val_finCycle_symm_shift a u x,
      val_finCycle_symm_shift a u v]
    have huv : ((finCycle a).symm u).val ≤ ((finCycle a).symm v).val := le_of_not_gt hnot_lt
    split_ifs <;> omega
  by_cases huC : ((finCycle a).symm u).val ≤ ((finCycle a).symm b).val
  · left; intro x hx
    rw [hI_iff] at hx
    rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def]
    have hsucc_not := (mt (hI_iff _).mpr) hsucc
    rw [hsucc_val] at hsucc_not
    omega
  · right; rw [Finset.disjoint_left]; intro x hx hxC
    rw [hI_iff] at hx
    rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def] at hxC
    omega

private lemma exists_cyclicIcc_split_of_ne_univ (π : DecoratedPerm n) {A : Finset (Fin n)}
    (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    ∃ (i j : Fin n),
      let C := Fin.cyclicIcc i j
      C ⊆ A ∧ C.Nonempty ∧ π.cwCount A = π.cwCount C + π.cwCount (A \ C) := by
  have hnot : ∃ z : Fin n, z ∉ A := by
    by_contra h; push Not at h; exact hAnu (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨z, hzA⟩ := hnot
  obtain ⟨a, haA, ha_min⟩ :=
    A.exists_min_image (fun x ↦ ((finCycle (finRotate n z)).symm x).val) hAne
  let T := A.filter fun y ↦ Fin.cyclicIcc a y ⊆ A
  have hTne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haA, by simpa [Fin.cyclicIcc_self]⟩⟩
  obtain ⟨b, hbT, hb_max⟩ := T.exists_max_image (fun y ↦ ((finCycle a).symm y).val) hTne
  have hCA : Fin.cyclicIcc a b ⊆ A := (Finset.mem_filter.mp hbT).2
  have hCnu : Fin.cyclicIcc a b ≠ Finset.univ := fun h ↦ hzA (hCA (h ▸ Finset.mem_univ z))
  have _ : NeZero n := ⟨a.pos.ne'⟩
  have hpred_a : (finRotate n).symm a ∉ A := fun hpa ↦ by
    have haz : a ≠ finRotate n z := fun h ↦
      hzA (by rw [h, Equiv.symm_apply_apply] at hpa; exact hpa)
    have hpred_r : (finRotate n).symm a ≠ z := fun h ↦ haz (by rw [← h, Equiv.apply_symm_apply])
    have hle := ha_min ((finRotate n).symm a) hpa
    have hlt := val_finCycle_symm_finRotate
      (a := finRotate n z) (x := (finRotate n).symm a) (by simpa using hpred_r)
    rw [Equiv.apply_symm_apply] at hlt
    omega
  have hsucc_b : finRotate n b ∉ A := fun hsb ↦ by
    have hne_pred : b ≠ (finRotate n).symm a := fun h ↦ by
      apply hCnu; ext x
      simp only [Finset.mem_univ, iff_true, Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def]
      have hp := val_finCycle_symm_pred_self a
      have hx := ((finCycle a).symm x).isLt
      rw [h, hp]; omega
    have hrot_val := val_finCycle_symm_finRotate hne_pred
    have hCsub : Fin.cyclicIcc a (finRotate n b) ⊆ A := fun x hx ↦ by
      rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def, hrot_val] at hx
      rcases Nat.lt_or_eq_of_le hx with hlt | heq
      · exact hCA (Fin.mem_cyclicIcc.mpr ((Fin.cyclicLe_def a x b).mpr (Fin.le_def.mpr (by omega))))
      · have hxb : x = finRotate n b :=
          (finCycle a).symm.injective (Fin.ext (by rw [heq, hrot_val]))
        rwa [hxb]
    have hmax := hb_max (finRotate n b) (Finset.mem_filter.mpr ⟨hsb, hCsub⟩)
    omega
  refine ⟨a, b, hCA, ⟨a, Fin.left_mem_cyclicIcc a b⟩, ?_⟩
  let C := Fin.cyclicIcc a b
  have hAC_nu : A \ C ≠ Finset.univ := fun h ↦ hzA (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ z)).1
  rw [cwCount_of_ne_univ hAnu, cwCount_of_ne_univ hCnu, cwCount_of_ne_univ hAC_nu]
  let S := Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A
  let SC := Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ C
  let SAC := Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A \ C
  have hpart : S = SC ∪ SAC := by
    ext i; simp only [S, SC, SAC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsub
      have hnc : ¬ π.IsColoop i := fun hc ↦ hAnu (Finset.eq_univ_iff_forall.mpr fun w ↦
        hsub ((cwArrow_of_isColoop hc).symm ▸ Finset.mem_univ w))
      rw [cwArrow_of_not_isColoop hnc] at hsub ⊢
      rcases cyclicIcc_subset_or_disjoint hCnu (fun h ↦ hpred_a (hsub h))
          (fun h ↦ hsucc_b (hsub h)) with hsubC | hdisjC
      · exact Or.inl hsubC
      · exact Or.inr (Finset.subset_sdiff.mpr ⟨hsub, hdisjC⟩)
    · rintro (h | h); exacts [h.trans hCA, h.trans Finset.sdiff_subset]
  have hdisj : Disjoint SC SAC := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    (Finset.mem_sdiff.mp (h2 (π.self_mem_cwArrow i))).2 (h1 (π.self_mem_cwArrow i))
  change S.card = SC.card + SAC.card
  rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- Additive CW-count rank bound on proper subsets `A ≠ Finset.univ`:
`π.toMatroid.rk A + π.cwCount A ≤ A.card`. -/
theorem toMatroid_rk_add_cwCount_le (π : DecoratedPerm n) {A : Finset (Fin n)}
    (hAnu : A ≠ Finset.univ) :
    π.toMatroid.rk (A : Set (Fin n)) + π.cwCount A ≤ A.card := by
  have hstrong : ∀ m : ℕ, ∀ A : Finset (Fin n), A.card ≤ m → A ≠ Finset.univ →
      π.toMatroid.rk (A : Set (Fin n)) + π.cwCount A ≤ A.card := by
    intro m
    induction m with
    | zero =>
      intro A hle _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hle)]
      cases n with
      | zero => simp [cwCount_def]
      | succ k => simp
    | succ m ih =>
      intro A hle hAnu
      by_cases hAne : A.Nonempty
      · obtain ⟨i, j, hCA, hCne, hsplit⟩ := exists_cyclicIcc_split_of_ne_univ π hAne hAnu
        have hAC_le : (A \ Fin.cyclicIcc i j).card ≤ m := by
          have := Finset.card_sdiff_add_card_eq_card hCA
          have := hCne.card_pos; omega
        have hAC_nu : A \ Fin.cyclicIcc i j ≠ Finset.univ := fun h ↦ hAnu
          (Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.sdiff_subset (h ▸ Finset.mem_univ x))
        have hih := ih (A \ Fin.cyclicIcc i j) hAC_le hAC_nu
        have hrkC := π.toMatroid_rk_cyclicIcc i j
        have hsubmod := π.toMatroid.rk_submod (Fin.cyclicIcc i j : Set (Fin n))
          ((A \ Fin.cyclicIcc i j : Finset (Fin n)) : Set (Fin n))
        have hu : (Fin.cyclicIcc i j : Set (Fin n)) ∪
            ((A \ Fin.cyclicIcc i j : Finset (Fin n)) : Set (Fin n)) = (A : Set (Fin n)) := by
          rw [← Finset.coe_union, Finset.union_sdiff_of_subset hCA]
        have hi : (Fin.cyclicIcc i j : Set (Fin n)) ∩
            ((A \ Fin.cyclicIcc i j : Finset (Fin n)) : Set (Fin n)) = ∅ := by
          rw [← Finset.coe_inter, Finset.inter_sdiff_self, Finset.coe_empty]
        rw [hu, hi, rk_empty, zero_add] at hsubmod
        have hcw_le_C : π.cwCount (Fin.cyclicIcc i j) ≤ (Fin.cyclicIcc i j).card := by
          by_cases hCnu : Fin.cyclicIcc i j = Finset.univ
          · exact absurd (Finset.eq_univ_iff_forall.mpr fun x ↦
              hCA (hCnu ▸ Finset.mem_univ x)) hAnu
          · rw [← π.card_antiExceedance_inter_cyclicIcc_add_cwCount hCnu]; omega
        have hcard_split := Finset.card_sdiff_add_card_eq_card hCA
        rw [hsplit]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
        cases n with
        | zero => simp [cwCount_def]
        | succ k => simp
  exact hstrong A.card A le_rfl hAnu

/-- **Proper-subset CW rank upper bound**: for every proper subset `A ≠ Finset.univ`,
`π.toMatroid.rk A ≤ A.card - π.cwCount A`. -/
theorem toMatroid_rk_le_card_sub_cwCount (π : DecoratedPerm n) {A : Finset (Fin n)}
    (hAnu : A ≠ Finset.univ) :
    π.toMatroid.rk (A : Set (Fin n)) ≤ A.card - π.cwCount A := by
  have h := π.toMatroid_rk_add_cwCount_le hAnu; omega

/-- **Whitney duality**: `(π.toMatroid)✶ = π.dual.toMatroid` for every `π : DecoratedPerm n`. -/
@[simp] theorem toMatroid_dual (π : DecoratedPerm n) :
    π.toMatroid✶ = π.dual.toMatroid := by
  refine ext_isBase (by simp) fun S _ ↦ ?_
  let B : Finset (Fin n) := S.toFinite.toFinset
  rw [show S = (B : Set (Fin n)) from S.toFinite.coe_toFinset.symm,
    dual_isBase_iff (by simp), toMatroid_ground,
    show (Set.univ : Set (Fin n)) \ (B : Set (Fin n)) = ↑(Finset.univ \ B) by simp]
  suffices hfwd : ∀ (σ : DecoratedPerm n) (Bf : Finset (Fin n)),
      σ.toMatroid.IsBase (Bf : Set (Fin n)) →
        σ.dual.toMatroid.IsBase ((Finset.univ \ Bf : Finset (Fin n)) : Set (Fin n)) by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := hfwd π (Finset.univ \ B) h
      rwa [sdiff_sdiff_eq_self (Finset.subset_univ B)] at h'
    · have h' := hfwd π.dual B h
      rwa [dual_dual] at h'
  intro σ Bf hBf
  have hBcard : Bf.card = σ.rank := by
    have h := hBf.ncard_eq_rank; rwa [Set.ncard_coe_finset, toMatroid_rank] at h
  have hcompl_card : (Finset.univ \ Bf).card = σ.dual.rank := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bf)
    have hd := σ.rank_dual; rw [Finset.card_univ, Fintype.card_fin, hBcard] at hs; omega
  have hind : σ.dual.toMatroid.Indep ((Finset.univ \ Bf : Finset (Fin n)) : Set (Fin n)) := by
    rw [toMatroid_indep_coe_iff]
    intro Y hYB hYne
    have hBA : Bf ⊆ Finset.univ \ Y := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxY ↦ (Finset.mem_sdiff.mp (hYB hxY)).2 hx⟩
    have hAnu : Finset.univ \ Y ≠ Finset.univ := fun h ↦ by
      obtain ⟨y, hy⟩ := hYne; have := h ▸ Finset.mem_univ y; simp [hy] at this
    have hrk_B : σ.rank ≤ σ.toMatroid.rk ((Finset.univ \ Y : Finset (Fin n)) : Set (Fin n)) := by
      have h1 := hBf.indep.rk_eq_ncard
      rw [Set.ncard_coe_finset, hBcard] at h1
      rw [← h1]
      exact σ.toMatroid.rk_mono (Finset.coe_subset.mpr hBA)
    have hcw := σ.toMatroid_rk_add_cwCount_le hAnu
    have hYcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
    have hdual_rk := σ.rank_dual
    rw [Finset.card_univ, Fintype.card_fin] at hYcard
    rw [ccwCount_dual]
    omega
  refine hind.isBase_of_forall_insert fun e he_ground he_ind ↦ ?_
  have he_mem : e ∉ Finset.univ \ Bf := he_ground.2
  have hle := card_le_rank_of_indep
    (by simpa only [Finset.coe_insert] using he_ind :
      σ.dual.toMatroid.Indep ((insert e (Finset.univ \ Bf) : Finset (Fin n)) : Set (Fin n)))
  rw [Finset.card_insert_of_notMem he_mem, hcompl_card] at hle
  omega

/-- Loop correspondence between `π.toMatroid` and `π : DecoratedPerm n`. -/
@[simp] theorem isLoop_toMatroid_iff (π : DecoratedPerm n) (i : Fin n) :
    π.toMatroid.IsLoop i ↔ π.IsLoop i := by
  have hind_loop : π.toMatroid.IsLoop i ↔
      ¬ π.toMatroid.Indep (({i} : Finset (Fin n)) : Set (Fin n)) := by
    rw [Finset.coe_singleton, indep_singleton, not_isNonloop_iff (by simp [toMatroid_ground])]
  rw [hind_loop, toMatroid_indep_coe_iff]
  constructor
  · intro hnot; by_contra hnl; apply hnot; intro X hX hXne
    have hXi : X = {i} := Finset.subset_singleton_iff.mp hX |>.resolve_left hXne.ne_empty
    subst hXi
    rw [Finset.card_singleton, show Finset.univ \ ({i} : Finset (Fin n)) =
      Finset.univ.erase i by ext; simp]
    have h1 := π.ccwCount_univ_erase_of_not_isLoop hnl; omega
  · intro hl hall
    have h1 := hall Finset.Subset.rfl (Finset.singleton_nonempty i)
    rw [Finset.card_singleton, show Finset.univ \ ({i} : Finset (Fin n)) =
      Finset.univ.erase i by ext; simp, π.ccwCount_univ_erase_of_isLoop hl] at h1
    omega

/-- Coloop correspondence between `π.toMatroid` and `π : DecoratedPerm n`. -/
@[simp] theorem isColoop_toMatroid_iff (π : DecoratedPerm n) (i : Fin n) :
    π.toMatroid.IsColoop i ↔ π.IsColoop i := by
  rw [← dual_isLoop_iff_isColoop, toMatroid_dual, isLoop_toMatroid_iff, isLoop_dual_iff]

private lemma toDecoratedPerm_congr {k₁ k₂ m : ℕ} (hk : k₁ = k₂)
    (I₁ : GrassmannNecklace k₁ m) (I₂ : GrassmannNecklace k₂ m) (h : ∀ i, I₁ i = I₂ i) :
    I₁.toDecoratedPerm = I₂.toDecoratedPerm := by
  subst hk; congr 1; exact GrassmannNecklace.ext h

/-- Injectivity of `DecoratedPerm.toMatroid`: `π₁.toMatroid = π₂.toMatroid ↔ π₁ = π₂`. -/
theorem toMatroid_eq_iff (π₁ π₂ : DecoratedPerm n) :
    π₁.toMatroid = π₂.toMatroid ↔ π₁ = π₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  cases n with
  | zero => exact DecoratedPerm.ext (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  | succ m =>
    have hI : ∀ i : Fin (m + 1), π₁.antiExceedance i = π₂.antiExceedance i := fun i ↦ by
      have hmin₁ : ∀ B : Finset (Fin (m + 1)), π₁.toMatroid.IsBase (B : Set (Fin (m + 1))) →
          Finset.CyclicGaleLe i (π₁.antiExceedance i) B := fun B hB ↦
        ((π₁.toMatroid_isBase_coe_iff B).mp hB).2 i
      have hmin₂ : ∀ B : Finset (Fin (m + 1)), π₂.toMatroid.IsBase (B : Set (Fin (m + 1))) →
          Finset.CyclicGaleLe i (π₂.antiExceedance i) B := fun B hB ↦
        ((π₂.toMatroid_isBase_coe_iff B).mp hB).2 i
      have hB₁ : π₁.toMatroid.IsBase ((π₁.antiExceedance i : Finset _) : Set _) :=
        (π₁.toMatroid_isBase_coe_iff _).mpr ⟨π₁.card_antiExceedance i,
          fun r ↦ π₁.antiExceedance_cyclicGaleLe_antiExceedance i r⟩
      have hB₂ : π₂.toMatroid.IsBase ((π₂.antiExceedance i : Finset _) : Set _) :=
        (π₂.toMatroid_isBase_coe_iff _).mpr ⟨π₂.card_antiExceedance i,
          fun r ↦ π₂.antiExceedance_cyclicGaleLe_antiExceedance i r⟩
      exact (hmin₁ _ (h ▸ hB₂)).antisymm (hmin₂ _ (h ▸ hB₁))
    have hr : π₁.rank = π₂.rank := by rw [← toMatroid_rank, h, toMatroid_rank]
    rw [← π₁.toDecoratedPerm_toGrassmannNecklace, ← π₂.toDecoratedPerm_toGrassmannNecklace]
    exact toDecoratedPerm_congr hr π₁.toGrassmannNecklace π₂.toGrassmannNecklace
      (fun i ↦ by simpa only [toGrassmannNecklace_apply] using hI i)

/-- **Mcalmon–Oh partition rank formula**: for any loop-free `π : DecoratedPerm n` and any
`A : Finset (Fin n)`, there exists a partition `P` of `A` such that
`π.toMatroid.rk A = ∑ X ∈ P, (π.rank - π.ccwCount (Finset.univ \ X))` (Mcalmon–Oh 2020, Thm 25). -/
theorem exists_isPartition_toMatroid_rk_eq_sum_ccwCount (π : DecoratedPerm n)
    (hnl : ∀ i : Fin n, ¬ π.IsLoop i) (A : Finset (Fin n)) :
    ∃ P : Finset (Finset (Fin n)), Matroid.IsPartition P A ∧
      π.toMatroid.rk (A : Set (Fin n)) =
        ∑ X ∈ P, (π.rank - π.ccwCount (Finset.univ \ X)) := by
  have hE : π.nonloopGround = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i ↦ mem_nonloopGround_iff.mpr (hnl i)
  have hsingle : ∀ ⦃e⦄, e ∈ π.nonloopGround → π.ccwSubmod {e} ≤ 1 := fun e he ↦ by
    rw [π.ccwSubmod_singleton he]
  have hrk_int : (π.toMatroid.rk (A : Set (Fin n)) : ℤ) =
      partitionTrunc π.ccwSubmod A := by
    rw [toMatroid, restrict_rk_eq' _ Set.univ, Set.inter_univ, nonloopMatroid]
    exact ofIntersectingSubmodular_rk_eq_partitionTrunc hsingle (hE ▸ Finset.subset_univ A)
  obtain ⟨P, hP, hPeq⟩ := exists_isPartition_partitionTrunc_eq π.ccwSubmod A
  refine ⟨P, hP, ?_⟩
  have hsum_int : ((∑ X ∈ P, (π.rank - π.ccwCount (Finset.univ \ X)) : ℕ) : ℤ) =
      ∑ X ∈ P, π.ccwSubmod X := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hle := π.ccwCount_le (Finset.univ \ X)
    rw [ccwSubmod_def]
    omega
  exact_mod_cast (hrk_int.trans (hPeq.trans hsum_int.symm))

/-- Concrete non-uniform `Fin 4` witness for `DecoratedPerm.toMatroid`: exhibits a decorated
permutation with a loop, a coloop, and a `2`-cycle, verifying base and non-base membership,
rank, and distinctness from `Matroid.unif 2 4`. -/
private theorem exists_fin4_toMatroid_witness :
    ∃ π : DecoratedPerm 4,
      π.IsLoop 2 ∧ π.IsColoop 3 ∧ π.toMatroid.rank = 2 ∧
      π.toMatroid.IsBase ({0, 3} : Set (Fin 4)) ∧
      ¬ π.toMatroid.IsBase ({0, 2} : Set (Fin 4)) ∧
      π.toMatroid ≠ Matroid.unif 2 4 := by
  let π : DecoratedPerm 4 :=
    { toPerm := Equiv.swap 0 1
      col := fun i ↦ if i = 2 then 1 else if i = 3 then -1 else 0
      col_mem := fun i ↦ by fin_cases i <;> decide
      col_eq_zero_iff := fun i ↦ by fin_cases i <;> decide }
  have hrk : π.rank = 2 := by rw [rank_def]; decide
  have hloop2 : π.IsLoop 2 := isLoop_def.mpr rfl
  have hcol3 : π.IsColoop 3 := isColoop_def.mpr rfl
  have hB03 : π.toMatroid.IsBase (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [toMatroid_isBase_coe_iff, hrk]
    refine ⟨by decide, fun i ↦ ?_⟩
    rw [Finset.cyclicGaleLe_iff_card_inter_cyclicIcc]
    refine ⟨by rw [card_antiExceedance, hrk]; decide, fun j ↦ ?_⟩
    simp only [antiExceedance_def, Fin.cyclicIcc_def, Fin.cyclicLt_def, Fin.cyclicLe_def,
      Fin.lt_def, Fin.le_def]
    fin_cases i <;> fin_cases j <;> decide
  have hnB02 : ¬ π.toMatroid.IsBase (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := fun hB ↦ by
    have hloop : π.toMatroid.IsLoop 2 := (π.isLoop_toMatroid_iff 2).mpr hloop2
    exact hloop.not_indep_of_mem (by simp) hB.indep
  refine ⟨π, hloop2, hcol3, by rw [toMatroid_rank, hrk], ?_, ?_, fun heq ↦ hnB02 ?_⟩
  · simpa using hB03
  · simpa using hnB02
  · rw [heq, unif_isBase_iff (by decide), Set.encard_coe_eq_coe_finsetCard]; decide

end RankFormulasAndDuality

end DecoratedPerm

namespace GrassmannNecklace

variable {k n : ℕ}

/-- The **positroid** `I.toMatroid : Matroid (Fin n)` associated to a Grassmann necklace `I`. -/
noncomputable def toMatroid (I : GrassmannNecklace k n) : Matroid (Fin n) :=
  I.toDecoratedPerm.toMatroid

theorem toMatroid_def (I : GrassmannNecklace k n) :
    I.toMatroid = I.toDecoratedPerm.toMatroid := by
  exact Eq.refl _

@[simp, grind =] theorem toMatroid_ground (I : GrassmannNecklace k n) : I.toMatroid.E = Set.univ :=
  I.toDecoratedPerm.toMatroid_ground

instance instFiniteToMatroid (I : GrassmannNecklace k n) : I.toMatroid.Finite :=
  I.toDecoratedPerm.instFiniteToMatroid

/-- **Oh's theorem** for Grassmann necklaces: for `[NeZero n]`, `B` is a base of `I.toMatroid`
iff `B.card = k` and `PaperLib.Finset.CyclicGaleLe i (I i) B` for every `i : Fin n`. -/
theorem toMatroid_isBase_coe_iff [NeZero n] (I : GrassmannNecklace k n) (B : Finset (Fin n)) :
    I.toMatroid.IsBase (B : Set (Fin n)) ↔
      B.card = k ∧ ∀ i : Fin n, Finset.CyclicGaleLe i (I i) B := by
  rw [toMatroid, DecoratedPerm.toMatroid_isBase_coe_iff, I.rank_toDecoratedPerm]
  simp only [I.antiExceedance_toDecoratedPerm]

@[simp] theorem toMatroid_rank [NeZero n] (I : GrassmannNecklace k n) : I.toMatroid.rank = k := by
  rw [toMatroid, DecoratedPerm.toMatroid_rank, I.rank_toDecoratedPerm]

@[simp] theorem toMatroid_toDecoratedPerm (I : GrassmannNecklace k n) :
    I.toDecoratedPerm.toMatroid = I.toMatroid := by
  exact Eq.refl _

end GrassmannNecklace

namespace DecoratedPerm

@[simp] theorem toMatroid_toGrassmannNecklace {n : ℕ} (π : DecoratedPerm n) :
    π.toGrassmannNecklace.toMatroid = π.toMatroid := by
  rw [GrassmannNecklace.toMatroid, π.toDecoratedPerm_toGrassmannNecklace]

end DecoratedPerm

end PaperLib.Matroid

end
