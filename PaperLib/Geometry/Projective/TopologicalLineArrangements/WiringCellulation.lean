module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.KellyMoser
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Melchior
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringRealization

import PaperLib.Geometry.Projective.TopologicalLineArrangements.ProjectiveCellSurgery
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Projective Cellulations of Wiring Diagrams

This module proves that projective cellulations of topological line arrangements are invariant
under combinatorial isomorphism, and constructs an explicit polygonal surface cellulation of
$\mathbb{RP}^2$ realizing any projective wiring diagram `LineArrangement.WiringDiagram n` by an
elementary combinatorial sweep using `PaperLib.LineArrangement.baseProjectiveCycle`,
`PaperLib.LineArrangement.splitAndSubdivide`, `PaperLib.LineArrangement.peelPocket`, and
`PaperLib.LineArrangement.peelChords`.

## Main results

- `PaperLib.LineArrangement.hasProjectiveCellulation_of_isCombIso`: transfer of projective
  cellulations across combinatorial isomorphisms of topological line arrangements.
- `PaperLib.LineArrangement.exists_hasProjectiveCellulation_of_wiringDiagram`: existence of a
  projective arrangement cellulation `S : TauCeti.SurfaceModel.{0, 0, 0}` for `W.arrangement`.

## References

- E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Mathematik 5 (1941), 461–475.
- B. Grünbaum, *Arrangements and Spreads*, CBMS Regional Conference Series in Mathematics, vol. 10,
  American Mathematical Society, Providence, RI, 1972, Chapter 3, ISBN 978-0-8218-1659-2.
- J. E. Goodman, *Proof of a conjecture of Burr, Grünbaum, and Sloane*, Discrete Mathematics 32
  (1980), 27–35, doi:10.1016/0012-365X(80)90096-5.
-/

public section

universe u v w

open LineArrangement

namespace PaperLib.LineArrangement

section CombinatorialTransfer

private lemma multiplicity_eq_of_isCombIso {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (eL : ↥𝒜 ≃ ↥ℬ) (eV : ↥(vertices 𝒜) ≃ ↥(vertices ℬ))
    (hinc : ∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.1 ∈ L.1 ↔ (eV p).1 ∈ (eL L).1)
    (p : ↥(vertices 𝒜)) :
    multiplicity 𝒜 p.1 = multiplicity ℬ (eV p).1 := by
  rw [multiplicity_def, multiplicity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let eqv : ↥{L ∈ 𝒜 | p.1 ∈ L} ≃ ↥{M ∈ ℬ | (eV p).1 ∈ M} :=
    { toFun := fun L ↦ ⟨(eL ⟨L.1, L.2.1⟩).1, (eL ⟨L.1, L.2.1⟩).2,
        (hinc p ⟨L.1, L.2.1⟩).mp L.2.2⟩
      invFun := fun M ↦ ⟨(eL.symm ⟨M.1, M.2.1⟩).1, (eL.symm ⟨M.1, M.2.1⟩).2, by
        have h := (hinc p (eL.symm ⟨M.1, M.2.1⟩)).mpr
        rw [eL.apply_symm_apply] at h
        exact h M.2.2⟩
      left_inv := fun L ↦ Subtype.ext (by dsimp; rw [Subtype.coe_eta, eL.symm_apply_apply])
      right_inv := fun M ↦ Subtype.ext (by dsimp; rw [Subtype.coe_eta, eL.apply_symm_apply]) }
  exact Nat.card_congr eqv

/-- Projective cellulations transfer along combinatorial isomorphisms of topological line
arrangements. -/
theorem hasProjectiveCellulation_of_isCombIso {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    {S : TauCeti.SurfaceModel.{u, v, w}}
    (h𝒜 : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hiso : IsCombIso 𝒜 ℬ) (hcell : HasProjectiveCellulation ℬ S) :
    HasProjectiveCellulation 𝒜 S := by
  rw [hasProjectiveCellulation_iff] at hcell ⊢
  rw [isCombIso_iff] at hiso
  obtain ⟨eL, eV, hinc⟩ := hiso
  obtain ⟨-, hS, φ, hφ⟩ := hcell
  refine ⟨h𝒜, hS, eV.trans φ, fun p ↦ ?_⟩
  rw [Equiv.trans_apply, hφ (eV p), multiplicity_eq_of_isCombIso eL eV hinc p]

end CombinatorialTransfer

section WiringSweep

open TauCeti

private instance instDecidableWiringInEvent {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) : Decidable (W.inEvent t i) :=
  inferInstanceAs (Decidable
    (W.leftIdx t ≤ (W.permAt t.val i).val ∧ (W.permAt t.val i).val ≤ W.rightIdx t))

private lemma countP_finRange_eq_card_filter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (List.finRange n).countP (fun i ↦ decide (P i)) = (Finset.univ.filter P).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter (fun i ↦ decide (P i))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private lemma card_filter_Ioo_fin {n : ℕ} {l r : ℕ} (hr : r < n) :
    (Finset.univ.filter (fun p : Fin n ↦ l < p.val ∧ p.val < r)).card = r - l - 1 := by
  rw [← Nat.card_Ioo l r]
  refine Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_) (fun p _ q _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_Ioo.mpr hp
  · simp only [Finset.mem_Ioo] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩

private lemma card_filter_Icc_fin {n : ℕ} {l r : ℕ} (hlr : l ≤ r) (hr : r < n) :
    (Finset.univ.filter (fun p : Fin n ↦ l ≤ p.val ∧ p.val ≤ r)).card = r - l + 1 := by
  have hcard : (Finset.Icc l r).card = r - l + 1 := by
    rw [Nat.card_Icc]; omega
  rw [← hcard]
  refine Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_) (fun p _ q _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_Icc.mpr hp
  · simp only [Finset.mem_Icc] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩

private lemma card_filter_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun p : Fin n ↦ P (σ.symm p))).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun p _ ↦ σ.symm p) (fun p hp ↦ ?_)
    (fun p _ q _ h ↦ σ.symm.injective h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨σ i, by simp [hi], by simp⟩

private def slopeList {n : ℕ} (W : WiringDiagram n) : List ℤ :=
  (Finset.univ.image W.slope).sort (· ≥ ·)

private lemma mem_slopeList_iff {n : ℕ} (W : WiringDiagram n) (z : ℤ) :
    z ∈ slopeList W ↔ ∃ i : Fin n, W.slope i = z := by
  simp [slopeList]

private lemma nodup_slopeList {n : ℕ} (W : WiringDiagram n) : (slopeList W).Nodup :=
  (Finset.univ.image W.slope).sort_nodup (· ≥ ·)

private lemma pairwise_gt_slopeList {n : ℕ} (W : WiringDiagram n) :
    (slopeList W).Pairwise (· > ·) := by
  have hge : (slopeList W).Pairwise (· ≥ ·) := Finset.pairwise_sort _ (· ≥ ·)
  have hnd : (slopeList W).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (nodup_slopeList W)
  exact (hge.and hnd).imp fun {a b} h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2)

private lemma two_le_length_slopeList {n : ℕ} (W : WiringDiagram n) :
    2 ≤ (slopeList W).length := by
  rw [slopeList, Finset.length_sort]
  let t₀ : Fin W.numEvents := ⟨0, W.pos_numEvents⟩
  have hlt := W.lt_idx t₀
  have hr := W.rightIdx_lt t₀
  let u : Fin n := ⟨W.leftIdx t₀, lt_trans hlt hr⟩
  let v : Fin n := ⟨W.rightIdx t₀, hr⟩
  have huv : u ≠ v := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [u, v] at hv
    omega
  have hsl : W.slope u ≠ W.slope v := fun h ↦
    huv (W.parallel_disjoint t₀ u v h
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)
  have hsub : ({W.slope u, W.slope v} : Finset ℤ) ⊆ Finset.univ.image W.slope := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  calc
    2 = ({W.slope u, W.slope v} : Finset ℤ).card := by rw [Finset.card_pair hsl]
    _ ≤ (Finset.univ.image W.slope).card := Finset.card_le_card hsub

private noncomputable def slopeEquiv {n : ℕ} (W : WiringDiagram n) :
    Fin (slopeList W).length ≃ ↥(Set.range W.slope) :=
  Equiv.ofBijective
    (fun s ↦ ⟨(slopeList W)[s.val], by
      have hmem : (slopeList W)[s.val] ∈ slopeList W := List.getElem_mem s.isLt
      exact (mem_slopeList_iff W _).mp hmem⟩)
    ⟨fun s₁ s₂ h ↦ by
      have hval : (slopeList W)[s₁.val] = (slopeList W)[s₂.val] := congrArg Subtype.val h
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_slopeList W)).mp hval),
     fun ⟨z, i, hi⟩ ↦ by
      have hmem : z ∈ slopeList W := (mem_slopeList_iff W z).mpr ⟨i, hi⟩
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hmem
      exact ⟨⟨k, hk⟩, Subtype.ext hzk⟩⟩

private lemma coe_slopeEquiv {n : ℕ} (W : WiringDiagram n) (s : Fin (slopeList W).length) :
    (slopeEquiv W s).1 = (slopeList W)[s.val] :=
  rfl

private noncomputable def slopeRank {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    Fin (slopeList W).length :=
  (slopeEquiv W).symm ⟨W.slope i, ⟨i, rfl⟩⟩

private lemma getElem_slopeList_slopeRank {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    (slopeList W)[(slopeRank W i).val] = W.slope i :=
  congrArg Subtype.val ((slopeEquiv W).apply_symm_apply ⟨W.slope i, ⟨i, rfl⟩⟩)

private lemma slopeRank_eq_iff {n : ℕ} (W : WiringDiagram n) (i j : Fin n) :
    slopeRank W i = slopeRank W j ↔ W.slope i = W.slope j := by
  constructor
  · intro h
    rw [← getElem_slopeList_slopeRank W i, ← getElem_slopeList_slopeRank W j]
    exact congrArg (fun s : Fin (slopeList W).length ↦ (slopeList W)[s.val]) h
  · intro h
    apply (slopeEquiv W).injective
    apply Subtype.ext
    rw [coe_slopeEquiv, coe_slopeEquiv, getElem_slopeList_slopeRank, getElem_slopeList_slopeRank, h]

private lemma slopeRank_lt_iff {n : ℕ} (W : WiringDiagram n) (i j : Fin n) :
    slopeRank W i < slopeRank W j ↔ W.slope j < W.slope i := by
  constructor
  · intro hlt
    have hgt := List.pairwise_iff_getElem.mp (pairwise_gt_slopeList W)
      (slopeRank W i).val (slopeRank W j).val (slopeRank W i).isLt (slopeRank W j).isLt hlt
    rwa [getElem_slopeList_slopeRank, getElem_slopeList_slopeRank] at hgt
  · intro hgt
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have hEq := (slopeRank_eq_iff W j i).mp heq
      omega
    · have hgt' := List.pairwise_iff_getElem.mp (pairwise_gt_slopeList W)
        (slopeRank W j).val (slopeRank W i).val (slopeRank W j).isLt (slopeRank W i).isLt hlt'
      rw [getElem_slopeList_slopeRank, getElem_slopeList_slopeRank] at hgt'
      omega

private lemma slopeRank_monotone {n : ℕ} (W : WiringDiagram n) : Monotone (slopeRank W) := by
  intro i j hij
  by_contra hlt
  push Not at hlt
  have hgt : W.slope i < W.slope j := (slopeRank_lt_iff W j i).mp hlt
  have hle : W.slope j ≤ W.slope i := W.slope_antitone hij
  omega

private lemma permAt_gt_after_crossing {n : ℕ} (W : WiringDiagram n) {i j : Fin n} (hij : i < j)
    {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    ∀ k, t₀.val + 1 ≤ k → k ≤ W.numEvents → W.permAt k j < W.permAt k i := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hge hle
    have hklt : k < W.numEvents := by omega
    rw [W.permAt_succ_of_lt hklt]
    simp only [Equiv.trans_apply]
    by_cases hEq : k = t₀.val
    · have ht : (⟨k, hklt⟩ : Fin W.numEvents) = t₀ := Fin.ext hEq
      have hboth : W.inEvent ⟨k, hklt⟩ i ∧ W.inEvent ⟨k, hklt⟩ j := (huniq _).mpr ht
      have hbef : W.permAt k i < W.permAt k j :=
        W.permAt_lt_before_crossing hij huniq k (by omega)
      exact (reverseIntervalPerm_lt_iff_of_both (W.rightIdx_lt ⟨k, hklt⟩) hboth.2 hboth.1).mpr hbef
    · have hnot : ¬ (W.inEvent ⟨k, hklt⟩ j ∧ W.inEvent ⟨k, hklt⟩ i) := by
        intro hboth
        have ht := (huniq ⟨k, hklt⟩).mp ⟨hboth.2, hboth.1⟩
        exact hEq (congrArg Fin.val ht)
      exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨k, hklt⟩) hnot).mpr
        (ih (by omega) (by omega))

private lemma slopeRank_permAt_numEvents_antitone {n : ℕ} (W : WiringDiagram n) :
    Antitone (fun p : Fin n ↦ slopeRank W ((W.permAt W.numEvents).symm p)) := by
  intro p q hpq
  by_contra hlt
  push Not at hlt
  let i := (W.permAt W.numEvents).symm p
  let j := (W.permAt W.numEvents).symm q
  have hgt : W.slope j < W.slope i := (slopeRank_lt_iff W i j).mp hlt
  have hij : i < j := by
    by_contra hji
    push Not at hji
    have hle := W.slope_antitone hji
    omega
  obtain ⟨t₀, ht₀, huniq⟩ := W.existsUnique_crossing i j (by omega)
  have hafter := permAt_gt_after_crossing W hij
    (fun t ↦ ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₀⟩) W.numEvents t₀.isLt le_rfl
  simp only [i, j, Equiv.apply_symm_apply] at hafter
  exact not_lt_of_ge hpq hafter

private lemma card_inEvent_eq {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) :
    (Finset.univ.filter fun i : Fin n ↦ W.inEvent t i).card =
      W.rightIdx t - W.leftIdx t + 1 := by
  have h1 := card_filter_perm (W.permAt t.val) (fun i : Fin n ↦ W.inEvent t i)
  rw [← h1]
  have hfilt : (Finset.univ.filter fun p : Fin n ↦ W.inEvent t ((W.permAt t.val).symm p)) =
      Finset.univ.filter fun p : Fin n ↦ W.leftIdx t ≤ p.val ∧ p.val ≤ W.rightIdx t := by
    ext p
    simp [WiringDiagram.inEvent_iff]
  rw [hfilt]
  exact card_filter_Icc_fin (W.lt_idx t).le (W.rightIdx_lt t)

private lemma multiplicity_vertexEquiv_inl {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) :
    multiplicity W.arrangement (W.vertexEquiv (.inl t)).1 = W.rightIdx t - W.leftIdx t + 1 := by
  classical
  rw [multiplicity_def, ← Nat.card_coe_set_eq]
  let eqv : ↥{L ∈ W.arrangement | (W.vertexEquiv (.inl t)).1 ∈ L} ≃
      {i : Fin n // W.inEvent t i} :=
    { toFun := fun ⟨L, hLA, hpL⟩ ↦
        let a := W.lineEquiv.symm ⟨L, hLA⟩
        have hmem : (W.vertexEquiv (.inl t)).1 ∈ (W.lineEquiv a).1 := by
          simpa [a] using hpL
        have hex := (W.mem_vertexEquiv_iff (.inl t) a).mp hmem
        ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
      invFun := fun ⟨i, hi⟩ ↦
        ⟨(W.lineEquiv i.castSucc).1, (W.lineEquiv i.castSucc).2,
          (W.mem_vertexEquiv_iff (.inl t) i.castSucc).mpr ⟨i, rfl, hi⟩⟩
      left_inv := fun ⟨L, hLA, hpL⟩ ↦ by
        apply Subtype.ext
        dsimp only
        let a := W.lineEquiv.symm ⟨L, hLA⟩
        have hmem : (W.vertexEquiv (.inl t)).1 ∈ (W.lineEquiv a).1 := by
          simpa [a] using hpL
        have hex := (W.mem_vertexEquiv_iff (.inl t) a).mp hmem
        have ha : a = (Classical.choose hex).castSucc := (Classical.choose_spec hex).1
        rw [← ha]
        exact congrArg Subtype.val (W.lineEquiv.apply_symm_apply ⟨L, hLA⟩)
      right_inv := fun ⟨i, hi⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hspec := Classical.choose_spec
          ((W.mem_vertexEquiv_iff (.inl t) (W.lineEquiv.symm (W.lineEquiv i.castSucc))).mp
            (by simpa using (W.mem_vertexEquiv_iff (.inl t) i.castSucc).mpr ⟨i, rfl, hi⟩))
        have h1 := (Equiv.symm_apply_apply W.lineEquiv i.castSucc).symm.trans hspec.1
        exact (Fin.castSucc_injective n h1).symm }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_inEvent_eq W t

private lemma multiplicity_vertexEquiv_inr {n : ℕ} (W : WiringDiagram n)
    (s : Fin (slopeList W).length) :
    multiplicity W.arrangement (W.vertexEquiv (.inr (slopeEquiv W s))).1 =
      1 + (Finset.univ.filter fun i : Fin n ↦ slopeRank W i = s).card := by
  classical
  rw [multiplicity_def, ← Nat.card_coe_set_eq]
  let s' := slopeEquiv W s
  have hslope_of_rank : ∀ i : Fin n, slopeRank W i = s → W.slope i = s'.1 := by
    intro i hi
    rw [← getElem_slopeList_slopeRank W i]
    exact congrArg (fun u : Fin (slopeList W).length ↦ (slopeList W)[u.val]) hi
  let eqv : ↥{L ∈ W.arrangement | (W.vertexEquiv (.inr s')).1 ∈ L} ≃
      Unit ⊕ {i : Fin n // slopeRank W i = s} :=
    { toFun := fun ⟨L, hLA, hpL⟩ ↦
        let a := W.lineEquiv.symm ⟨L, hLA⟩
        if hlast : a = Fin.last n then .inl ()
        else
          have hmem : (W.vertexEquiv (.inr s')).1 ∈ (W.lineEquiv a).1 := by
            simpa [a] using hpL
          have hor := (W.mem_vertexEquiv_iff (.inr s') a).mp hmem
          have hex : ∃ i : Fin n, a = i.castSucc ∧ W.slope i = s'.1 :=
            hor.resolve_left hlast
          .inr ⟨Classical.choose hex, by
            apply (slopeEquiv W).injective
            apply Subtype.ext
            rw [coe_slopeEquiv, getElem_slopeList_slopeRank]
            exact (Classical.choose_spec hex).2⟩
      invFun := fun
        | .inl () => ⟨(W.lineEquiv (Fin.last n)).1, (W.lineEquiv (Fin.last n)).2,
            (W.mem_vertexEquiv_iff (.inr s') (Fin.last n)).mpr (Or.inl rfl)⟩
        | .inr ⟨i, hi⟩ => ⟨(W.lineEquiv i.castSucc).1, (W.lineEquiv i.castSucc).2,
            (W.mem_vertexEquiv_iff (.inr s') i.castSucc).mpr (Or.inr ⟨i, rfl, hslope_of_rank i hi⟩)⟩
      left_inv := fun ⟨L, hLA, hpL⟩ ↦ by
        apply Subtype.ext
        dsimp only
        by_cases hlast : W.lineEquiv.symm ⟨L, hLA⟩ = Fin.last n
        · simp only [hlast, ↓reduceDIte]
          rw [← hlast]
          exact congrArg Subtype.val (W.lineEquiv.apply_symm_apply ⟨L, hLA⟩)
        · simp only [hlast, ↓reduceDIte]
          have hmem : (W.vertexEquiv (.inr s')).1 ∈
              (W.lineEquiv (W.lineEquiv.symm ⟨L, hLA⟩)).1 := by
            simpa using hpL
          have hex : ∃ i : Fin n, W.lineEquiv.symm ⟨L, hLA⟩ = i.castSucc ∧ W.slope i = s'.1 :=
            ((W.mem_vertexEquiv_iff (.inr s') _).mp hmem).resolve_left hlast
          have ha : W.lineEquiv.symm ⟨L, hLA⟩ = (Classical.choose hex).castSucc :=
            (Classical.choose_spec hex).1
          rw [← ha]
          exact congrArg Subtype.val (W.lineEquiv.apply_symm_apply ⟨L, hLA⟩)
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨i, hi⟩
        · dsimp only
          have hlast : W.lineEquiv.symm (W.lineEquiv (Fin.last n)) = Fin.last n :=
            Equiv.symm_apply_apply _ _
          simp only [hlast, ↓reduceDIte]
        · dsimp only
          have hne : W.lineEquiv.symm (W.lineEquiv i.castSucc) ≠ Fin.last n := by
            rw [Equiv.symm_apply_apply]
            exact (Fin.castSucc_lt_last i).ne
          simp only [hne, ↓reduceDIte, Sum.inr.injEq]
          apply Subtype.ext
          have hmem : (W.vertexEquiv (.inr s')).1 ∈
              (W.lineEquiv (W.lineEquiv.symm (W.lineEquiv i.castSucc))).1 := by
            simpa using (W.mem_vertexEquiv_iff (.inr s') i.castSucc).mpr
              (Or.inr ⟨i, rfl, hslope_of_rank i hi⟩)
          have hspec := Classical.choose_spec
            (((W.mem_vertexEquiv_iff (.inr s') _).mp hmem).resolve_left hne)
          have h1 := (Equiv.symm_apply_apply W.lineEquiv i.castSucc).symm.trans hspec.1
          exact (Fin.castSucc_injective n h1).symm }
  rw [Nat.card_congr eqv, Nat.card_sum, Nat.card_unique, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

private def seenEvents {n : ℕ} (W : WiringDiagram n) (k : ℕ) (hk : k ≤ W.numEvents)
    (i : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun t : Fin k ↦ W.inEvent ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ i

private noncomputable def curVertex {n : ℕ} (W : WiringDiagram n) (k : ℕ) (hk : k ≤ W.numEvents)
    (i : Fin n) : Fin k ⊕ Fin (slopeList W).length :=
  if h : (seenEvents W k hk i).Nonempty then
    .inl ((seenEvents W k hk i).max' h)
  else
    .inr (slopeRank W i)

private lemma curVertex_zero {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    curVertex W 0 (Nat.zero_le _) i = .inr (slopeRank W i) := by
  unfold curVertex
  have hnot : ¬ (seenEvents W 0 (Nat.zero_le _) i).Nonempty := by
    rintro ⟨t, -⟩
    exact Fin.elim0 t
  simp [hnot]

private lemma curVertex_eq_inr_iff {n : ℕ} (W : WiringDiagram n) {k : ℕ} (hk : k ≤ W.numEvents)
    (i : Fin n) (s : Fin (slopeList W).length) :
    curVertex W k hk i = .inr s ↔
      slopeRank W i = s ∧ ¬ (seenEvents W k hk i).Nonempty := by
  unfold curVertex
  by_cases h : (seenEvents W k hk i).Nonempty
  · simp [h]
  · simp [h]

private lemma curVertex_eq_inl_iff {n : ℕ} (W : WiringDiagram n) {k : ℕ} (hk : k ≤ W.numEvents)
    (i : Fin n) (t : Fin k) :
    curVertex W k hk i = .inl t ↔
      W.inEvent ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ i ∧
        ∀ t' : Fin k, t < t' → ¬ W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk⟩ i := by
  unfold curVertex
  constructor
  · intro heq
    by_cases h : (seenEvents W k hk i).Nonempty
    · simp only [h, ↓reduceDIte, Sum.inl.injEq] at heq
      have htmem : t ∈ seenEvents W k hk i := heq ▸ Finset.max'_mem _ h
      refine ⟨(Finset.mem_filter.mp htmem).2, fun t' hlt ht' ↦ ?_⟩
      have hle : t' ≤ (seenEvents W k hk i).max' h :=
        Finset.le_max' _ t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩)
      rw [heq] at hle
      exact not_lt_of_ge hle hlt
    · simp [h] at heq
  · rintro ⟨ht, hmax⟩
    have htmem : t ∈ seenEvents W k hk i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hne : (seenEvents W k hk i).Nonempty := ⟨t, htmem⟩
    simp only [hne, ↓reduceDIte, Sum.inl.injEq]
    apply le_antisymm
    · refine Finset.max'_le _ hne t fun t' ht' ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hmax t' hlt (Finset.mem_filter.mp ht').2
    · exact Finset.le_max' _ t htmem

private lemma curVertex_succ_of_inEvent {n : ℕ} (W : WiringDiagram n) {k : ℕ}
    (hk : k < W.numEvents) {i : Fin n} (hi : W.inEvent ⟨k, hk⟩ i) :
    curVertex W (k + 1) hk i = .inl (Fin.last k) := by
  rw [curVertex_eq_inl_iff]
  refine ⟨hi, fun t' hlt ↦ ?_⟩
  exact False.elim (not_lt_of_ge (Fin.le_last t') hlt)

private lemma curVertex_succ_of_not_inEvent {n : ℕ} (W : WiringDiagram n) {k : ℕ}
    (hk : k < W.numEvents) {i : Fin n} (hi : ¬ W.inEvent ⟨k, hk⟩ i) :
    curVertex W (k + 1) hk i = Sum.map Fin.castSucc id (curVertex W k hk.le i) := by
  cases hcur : curVertex W k hk.le i with
  | inr s =>
    simp only [Sum.map_inr, id_eq]
    rw [curVertex_eq_inr_iff] at hcur ⊢
    refine ⟨hcur.1, fun ⟨t, ht⟩ ↦ ?_⟩
    have htev := (Finset.mem_filter.mp ht).2
    refine Fin.lastCases (fun h ↦ hi h) (fun j h ↦ hcur.2 ⟨j, ?_⟩) t htev
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  | inl t =>
    simp only [Sum.map_inl]
    rw [curVertex_eq_inl_iff] at hcur ⊢
    refine ⟨hcur.1, fun t' hlt ↦ ?_⟩
    refine Fin.lastCases (fun _ ↦ hi)
      (fun j hlt' ↦ hcur.2 j (Fin.castSucc_lt_castSucc_iff.mp hlt')) t' hlt

private lemma curVertex_ne_of_inEvent_both {n : ℕ} (W : WiringDiagram n) {k : ℕ}
    (hk : k < W.numEvents) {i j : Fin n} (hne : i ≠ j)
    (hi : W.inEvent ⟨k, hk⟩ i) (hj : W.inEvent ⟨k, hk⟩ j) :
    curVertex W k hk.le i ≠ curVertex W k hk.le j := by
  intro heq
  cases hcur : curVertex W k hk.le i with
  | inr s =>
    have hjcur : curVertex W k hk.le j = .inr s := heq.symm.trans hcur
    rw [curVertex_eq_inr_iff] at hcur hjcur
    have hsl : W.slope i = W.slope j := (slopeRank_eq_iff W i j).mp (hcur.1.trans hjcur.1.symm)
    exact hne (W.parallel_disjoint ⟨k, hk⟩ i j hsl hi hj)
  | inl t =>
    have hjcur : curVertex W k hk.le j = .inl t := heq.symm.trans hcur
    rw [curVertex_eq_inl_iff] at hcur hjcur
    have hsl : W.slope i ≠ W.slope j := fun h ↦
      hne (W.parallel_disjoint ⟨k, hk⟩ i j h hi hj)
    obtain ⟨t₀, _, huniq⟩ := W.existsUnique_crossing i j hsl
    have h1 : (⟨t.val, lt_of_lt_of_le t.isLt hk.le⟩ : Fin W.numEvents) = t₀ :=
      huniq _ ⟨hcur.1, hjcur.1⟩
    have h2 : (⟨k, hk⟩ : Fin W.numEvents) = t₀ := huniq _ ⟨hi, hj⟩
    have hval := congrArg Fin.val (h1.trans h2.symm)
    dsimp only at hval
    omega

private lemma exists_inEvent_of_wire {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    (seenEvents W W.numEvents le_rfl i).Nonempty := by
  have hm := two_le_length_slopeList W
  let s₀ : Fin (slopeList W).length := ⟨0, by omega⟩
  let s₁ : Fin (slopeList W).length := ⟨1, by omega⟩
  have hsne : s₀ ≠ s₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [s₀, s₁] at hv; omega
  let s_other : Fin (slopeList W).length := if slopeRank W i = s₀ then s₁ else s₀
  have hne_rank : slopeRank W i ≠ s_other := by
    dsimp [s_other]
    split_ifs with h
    · exact h ▸ hsne
    · exact h
  obtain ⟨j, hj⟩ := (slopeEquiv W s_other).2
  have hsl : W.slope i ≠ W.slope j := by
    intro h
    apply hne_rank
    have hrj : slopeRank W j = s_other := by
      apply (slopeEquiv W).injective
      apply Subtype.ext
      rw [coe_slopeEquiv, getElem_slopeList_slopeRank, hj]
    exact ((slopeRank_eq_iff W i j).mpr h).trans hrj
  obtain ⟨t₀, ht₀, _⟩ := W.existsUnique_crossing i j hsl
  exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀.1⟩⟩

private lemma curVertex_numEvents_is_inl {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    ∃ t : Fin W.numEvents, curVertex W W.numEvents le_rfl i = .inl t := by
  have hne := exists_inEvent_of_wire W i
  exact ⟨(seenEvents W W.numEvents le_rfl i).max' hne, by simp [curVertex, hne]⟩

private lemma curVertex_numEvents_ne_of_parallel {n : ℕ} (W : WiringDiagram n) {i j : Fin n}
    (hne : i ≠ j) (hsl : W.slope i = W.slope j) :
    curVertex W W.numEvents le_rfl i ≠ curVertex W W.numEvents le_rfl j := by
  obtain ⟨t, ht⟩ := curVertex_numEvents_is_inl W i
  intro heq
  have hj : curVertex W W.numEvents le_rfl j = .inl t := heq.symm.trans ht
  rw [curVertex_eq_inl_iff] at ht hj
  exact hne (W.parallel_disjoint t i j hsl ht.1 hj.1)

private lemma reverseIntervalPerm_symm_mem {n : ℕ} {l r : ℕ} (hr : r < n) {p : Fin n}
    (h1 : l ≤ p.val) (h2 : p.val ≤ r) :
    l ≤ ((reverseIntervalPerm l r hr).symm p).val ∧
      ((reverseIntervalPerm l r hr).symm p).val ≤ r := by
  let q : Fin n := ⟨l + r - p.val, by omega⟩
  have hq : reverseIntervalPerm l r hr q = p := by
    apply Fin.ext
    rw [reverseIntervalPerm_apply_of_mem hr (by dsimp [q]; omega) (by dsimp [q]; omega)]
    dsimp [q]; omega
  have hsymm : (reverseIntervalPerm l r hr).symm p = q := by
    rw [← hq, Equiv.symm_apply_apply]
  rw [hsymm]
  exact ⟨by dsimp [q]; omega, by dsimp [q]; omega⟩

private lemma sweep_step {n : ℕ} (W : WiringDiagram n) {k : ℕ} (hk : k < W.numEvents)
    (S : SurfaceModel.{0, 0, 0}) (R : S.Face)
    (eV : (Fin k ⊕ Fin (slopeList W).length) ≃ S.graph.V)
    (leftC : List S.graph.V) (pos : Fin n → ℕ)
    (heu : S.eulerChar = 1) (hori : ¬ S.IsOrientable) (hb : S.boundaryDarts = ∅)
    (hother : ∀ g : S.Face, g ≠ R → 3 ≤ S.sides g)
    (hR : faceCorners S.toPolygonalComplex R =
      leftC ++ (List.finRange (slopeList W).length).map (fun s ↦ eV (.inr s)))
    (hleft_len : 2 ≤ leftC.length)
    (hleft_first : leftC[0]? = some (eV (.inr ⟨0, by have := two_le_length_slopeList W; omega⟩)))
    (hleft_last : leftC[leftC.length - 1]? =
      some (eV (.inr ⟨(slopeList W).length - 1, by have := two_le_length_slopeList W; omega⟩)))
    (hpos_lt : ∀ p : Fin n, pos p < leftC.length)
    (hpos_mono : Monotone pos)
    (hpos_get : ∀ p : Fin n,
      leftC[pos p]? = some (eV (curVertex W k hk.le ((W.permAt k).symm p))))
    (hpos_sep : ∀ p q : Fin n, p < q →
      curVertex W k hk.le ((W.permAt k).symm p) ≠ curVertex W k hk.le ((W.permAt k).symm q) →
      pos p < pos q)
    (hdeg_inr : ∀ s : Fin (slopeList W).length,
      S.graph.vertexDegree (eV (.inr s)) =
        2 + (Finset.univ.filter fun i : Fin n ↦
          slopeRank W i = s ∧ (seenEvents W k hk.le i).Nonempty).card)
    (hdeg_inl : ∀ t : Fin k,
      S.graph.vertexDegree (eV (.inl t)) =
        (W.rightIdx ⟨t.val, lt_of_lt_of_le t.isLt hk.le⟩ -
          W.leftIdx ⟨t.val, lt_of_lt_of_le t.isLt hk.le⟩ + 1) +
        (Finset.univ.filter fun i : Fin n ↦
          W.inEvent ⟨t.val, lt_of_lt_of_le t.isLt hk.le⟩ i ∧
            ∃ t' : Fin k, t < t' ∧
              W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk.le⟩ i).card) :
    ∃ (S' : SurfaceModel.{0, 0, 0}) (R' : S'.Face)
      (eV' : (Fin (k + 1) ⊕ Fin (slopeList W).length) ≃ S'.graph.V)
      (leftC' : List S'.graph.V) (pos' : Fin n → ℕ),
      S'.eulerChar = 1 ∧ ¬ S'.IsOrientable ∧ S'.boundaryDarts = ∅ ∧
      (∀ g : S'.Face, g ≠ R' → 3 ≤ S'.sides g) ∧
      faceCorners S'.toPolygonalComplex R' =
        leftC' ++ (List.finRange (slopeList W).length).map (fun s ↦ eV' (.inr s)) ∧
      2 ≤ leftC'.length ∧
      leftC'[0]? = some (eV' (.inr ⟨0, by have := two_le_length_slopeList W; omega⟩)) ∧
      leftC'[leftC'.length - 1]? =
        some (eV' (.inr ⟨(slopeList W).length - 1, by
          have := two_le_length_slopeList W; omega⟩)) ∧
      (∀ p : Fin n, pos' p < leftC'.length) ∧
      Monotone pos' ∧
      (∀ p : Fin n,
        leftC'[pos' p]? = some (eV' (curVertex W (k + 1) hk ((W.permAt (k + 1)).symm p)))) ∧
      (∀ p q : Fin n, p < q →
        curVertex W (k + 1) hk ((W.permAt (k + 1)).symm p) ≠
          curVertex W (k + 1) hk ((W.permAt (k + 1)).symm q) →
        pos' p < pos' q) ∧
      (∀ s : Fin (slopeList W).length,
        S'.graph.vertexDegree (eV' (.inr s)) =
          2 + (Finset.univ.filter fun i : Fin n ↦
            slopeRank W i = s ∧ (seenEvents W (k + 1) hk i).Nonempty).card) ∧
      (∀ t : Fin (k + 1),
        S'.graph.vertexDegree (eV' (.inl t)) =
          (W.rightIdx ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ -
            W.leftIdx ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ + 1) +
          (Finset.univ.filter fun i : Fin n ↦
            W.inEvent ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ i ∧
              ∃ t' : Fin (k + 1), t < t' ∧
                W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk⟩ i).card) := by
  classical
  let m := (slopeList W).length
  have hm : 2 ≤ m := two_le_length_slopeList W
  let t₀ : Fin W.numEvents := ⟨k, hk⟩
  let l := W.leftIdx t₀
  let r := W.rightIdx t₀
  have hlr : l < r := W.lt_idx t₀
  have hrn : r < n := W.rightIdx_lt t₀
  let pl : Fin n := ⟨l, lt_trans hlr hrn⟩
  let pr : Fin n := ⟨r, hrn⟩
  have hin_slot : ∀ p : Fin n, l ≤ p.val → p.val ≤ r → W.inEvent t₀ ((W.permAt k).symm p) := by
    intro p h1 h2
    change l ≤ (W.permAt k ((W.permAt k).symm p)).val ∧
      (W.permAt k ((W.permAt k).symm p)).val ≤ r
    rw [Equiv.apply_symm_apply]
    exact ⟨h1, h2⟩
  have hcur_ne_in : ∀ p q : Fin n, l ≤ p.val → p.val ≤ r → l ≤ q.val → q.val ≤ r → p ≠ q →
      curVertex W k hk.le ((W.permAt k).symm p) ≠ curVertex W k hk.le ((W.permAt k).symm q) :=
    fun p q hp1 hp2 hq1 hq2 hpq ↦
      curVertex_ne_of_inEvent_both W hk (fun h ↦ hpq ((W.permAt k).symm.injective h))
        (hin_slot p hp1 hp2) (hin_slot q hq1 hq2)
  have hpos_in_lt : ∀ p q : Fin n, l ≤ p.val → p.val < q.val → q.val ≤ r → pos p < pos q :=
    fun p q hp1 hpq hq2 ↦
      hpos_sep p q hpq (hcur_ne_in p q hp1 (by omega) (by omega) hq2 (Fin.ne_of_lt hpq))
  have hpos_lr : pos pl < pos pr := hpos_in_lt pl pr le_rfl hlr le_rfl
  have hR_len : S.sides R = leftC.length + m := by
    rw [← length_faceCorners, hR, List.length_append, List.length_map, List.length_finRange]
  have hpos_pr_R : pos pr < S.sides R := by have := hpos_lt pr; omega
  let S₁ := splitAndSubdivide S R (pos pl) (pos pr) hpos_lr hpos_pr_R
  let P₁ : S₁.Face := .inr true
  let R₁ : S₁.Face := .inr false
  let M : ℕ := pos pr - pos pl
  have hM : 1 ≤ M := by omega
  have hP₁_corners : faceCorners S₁.toPolygonalComplex P₁ =
      ((leftC.drop (pos pl)).take (M + 1)).map some ++ [none] := by
    rw [faceCorners_splitAndSubdivide_inr_true, hR,
      List.drop_append_of_le_length (by have := hpos_lt pl; omega),
      List.take_append_of_le_length (by simp; have := hpos_lt pr; omega)]
  have hP₁_sides : S₁.sides P₁ = M + 2 := by
    rw [← length_faceCorners, hP₁_corners]
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
      List.length_singleton]
    have := hpos_lt pr
    omega
  let leftC₁ : List S₁.graph.V :=
    (leftC.take (pos pl + 1)).map some ++ [none] ++ (leftC.drop (pos pr)).map some
  have hR₁_corners : faceCorners S₁.toPolygonalComplex R₁ =
      leftC₁ ++ (List.finRange m).map (fun s ↦ some (eV (.inr s))) := by
    rw [faceCorners_splitAndSubdivide_inr_false, hR,
      List.take_append_of_le_length (by have := hpos_lt pl; omega),
      List.drop_append_of_le_length (by have := hpos_lt pr; omega),
      List.map_append, List.map_map]
    simp only [leftC₁, List.append_assoc]
    rfl
  have hother₁ : ∀ g : S₁.Face, g ≠ R₁ → g ≠ P₁ → 3 ≤ S₁.sides g := by
    intro g hgR hgP
    rcases g with ⟨g₀, hg₀⟩ | b
    · rw [← length_faceCorners, faceCorners_splitAndSubdivide_inl, List.length_map,
        length_faceCorners]
      exact hother g₀ hg₀
    · cases b with
      | true => exact False.elim (hgP rfl)
      | false => exact False.elim (hgR rfl)
  let midSlots : List (Fin n) := (List.finRange n).filter (fun p ↦ decide (l < p.val ∧ p.val < r))
  let qs : List ℕ := midSlots.map (fun p ↦ pos p - pos pl)
  have hqs_pw : qs.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have hmid_pw : midSlots.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
    refine hmid_pw.imp_of_mem fun {p q} hp hq hpq ↦ ?_
    simp only [midSlots, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hp hq
    have hlt := hpos_in_lt p q (by omega) hpq (by omega)
    have hpl := hpos_in_lt pl p le_rfl hp.1 (by omega)
    omega
  have hqs_mem : ∀ q ∈ qs, 0 < q ∧ q < M := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    simp only [midSlots, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hp
    have h1 := hpos_in_lt pl p le_rfl hp.1 (by omega)
    have h2 := hpos_in_lt p pr (by omega) hp.2 le_rfl
    omega
  obtain ⟨S', eV₂, R', heu', hori', hb', hR', hother', hdeg'⟩ :=
    peelPocket qs S₁ R₁ P₁ (fun h ↦ Bool.noConfusion (Sum.inr.inj h)) M
      (by rw [eulerChar_splitAndSubdivide]; exact heu)
      (by rw [isOrientable_splitAndSubdivide_iff]; exact hori)
      (boundaryDarts_splitAndSubdivide_of_empty S R hpos_lr hpos_pr_R hb)
      hother₁ hM hP₁_sides hqs_pw hqs_mem
  let eV₁ : (Fin (k + 1) ⊕ Fin m) ≃ S₁.graph.V :=
    { toFun := fun
        | .inl t => Fin.lastCases none (fun j ↦ some (eV (.inl j))) t
        | .inr s => some (eV (.inr s))
      invFun := fun
        | none => .inl (Fin.last k)
        | some v => Sum.map Fin.castSucc id (eV.symm v)
      left_inv := fun x ↦ by
        rcases x with t | s
        · refine Fin.lastCases ?_ (fun j ↦ ?_) t <;> simp
        · simp
      right_inv := fun v ↦ by
        cases v with
        | none => simp
        | some v₀ =>
          cases hv : eV.symm v₀ with
          | inl j =>
            have hv' : eV (.inl j) = v₀ := by rw [← hv, Equiv.apply_symm_apply]
            simp [hv, hv']
          | inr s =>
            have hv' : eV (.inr s) = v₀ := by rw [← hv, Equiv.apply_symm_apply]
            simp [hv, hv'] }
  let eV' : (Fin (k + 1) ⊕ Fin m) ≃ S'.graph.V := eV₁.trans eV₂
  let leftC' : List S'.graph.V := leftC₁.map eV₂
  let pos' : Fin n → ℕ := fun p ↦
    if p.val < l then pos p
    else if p.val ≤ r then pos pl + 1
    else (pos pl + 2) + (pos p - pos pr)
  have hleftC₁_len : leftC₁.length = (pos pl + 2) + (leftC.length - pos pr) := by
    simp only [leftC₁, List.length_append, List.length_map, List.length_take,
      List.length_singleton, List.length_drop]
    have := hpos_lt pl
    have := hpos_lt pr
    omega
  have hleftC'_len : leftC'.length = (pos pl + 2) + (leftC.length - pos pr) := by
    rw [List.length_map, hleftC₁_len]
  have hperm_out : ∀ p : Fin n, ¬ (l ≤ p.val ∧ p.val ≤ r) →
      (W.permAt (k + 1)).symm p = (W.permAt k).symm p := by
    intro p hnot
    rw [W.permAt_succ_of_lt hk]
    simp only [Equiv.symm_trans_apply]
    have hfix : (reverseIntervalPerm l r hrn).symm p = p := by
      apply (reverseIntervalPerm l r hrn).injective
      rw [Equiv.apply_symm_apply, reverseIntervalPerm_apply_of_not_mem hrn hnot]
    rw [hfix]
  have hperm_in : ∀ p : Fin n, l ≤ p.val → p.val ≤ r →
      W.inEvent t₀ ((W.permAt (k + 1)).symm p) := by
    intro p h1 h2
    rw [W.permAt_succ_of_lt hk]
    change l ≤ (W.permAt k ((W.permAt k).symm ((reverseIntervalPerm l r hrn).symm p))).val ∧
      (W.permAt k ((W.permAt k).symm ((reverseIntervalPerm l r hrn).symm p))).val ≤ r
    rw [Equiv.apply_symm_apply]
    exact reverseIntervalPerm_symm_mem hrn h1 h2
  have hnot_in_out : ∀ p : Fin n, ¬ (l ≤ p.val ∧ p.val ≤ r) →
      ¬ W.inEvent t₀ ((W.permAt k).symm p) := by
    intro p hnot hev
    rw [WiringDiagram.inEvent_iff, Equiv.apply_symm_apply] at hev
    exact hnot hev
  have heV₁_map : ∀ x : Fin k ⊕ Fin m,
      eV₁ (Sum.map Fin.castSucc id x) = some (eV x) := by
    intro x
    rcases x with t | s <;> simp [eV₁]
  have hdeg_sum : ∀ x : Fin k ⊕ Fin m,
      S'.graph.vertexDegree (eV₂ (some (eV x))) =
        S.graph.vertexDegree (eV x) +
          (Finset.univ.filter fun i : Fin n ↦ W.inEvent t₀ i ∧ curVertex W k hk.le i = x).card := by
    intro x
    rw [hdeg' (some (eV x)), vertexDegree_splitAndSubdivide_some S R hpos_lr hpos_pr_R (eV x)]
    have hlast_ne : (faceCorners S₁.toPolygonalComplex P₁)[M + 1]? ≠ some (some (eV x)) := by
      rw [hP₁_corners, List.getElem?_append_right (by
        simp only [List.length_map, List.length_take, List.length_drop]
        have := hpos_lt pr; omega)]
      have hlen_m : (((leftC.drop (pos pl)).take (M + 1)).map some).length = M + 1 := by
        simp only [List.length_map, List.length_take, List.length_drop]
        have := hpos_lt pr; omega
      rw [hlen_m, Nat.sub_self]
      simp
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlast_ne h)), add_zero]
    have hpl_val : (faceCorners S.toPolygonalComplex R)[pos pl]'(by
        rw [length_faceCorners]; omega) = eV (curVertex W k hk.le ((W.permAt k).symm pl)) := by
      have hRget : (faceCorners S.toPolygonalComplex R)[pos pl]? = leftC[pos pl]? := by
        rw [hR, List.getElem?_append_left (hpos_lt pl)]
      rw [List.getElem?_eq_getElem (by rw [length_faceCorners]; omega)] at hRget
      exact Option.some.inj (hRget.trans (hpos_get pl))
    have hpr_val : (faceCorners S.toPolygonalComplex R)[pos pr]'(by
        rw [length_faceCorners]; exact hpos_pr_R) =
        eV (curVertex W k hk.le ((W.permAt k).symm pr)) := by
      have hRget : (faceCorners S.toPolygonalComplex R)[pos pr]? = leftC[pos pr]? := by
        rw [hR, List.getElem?_append_left (hpos_lt pr)]
      rw [List.getElem?_eq_getElem (by rw [length_faceCorners]; exact hpos_pr_R)] at hRget
      exact Option.some.inj (hRget.trans (hpos_get pr))
    have hqs_cnt : qs.countP (fun q ↦
          decide ((faceCorners S₁.toPolygonalComplex P₁)[q]? = some (some (eV x)))) =
        (Finset.univ.filter fun p : Fin n ↦
          l < p.val ∧ p.val < r ∧ curVertex W k hk.le ((W.permAt k).symm p) = x).card := by
      rw [List.countP_map]
      have hcongr : midSlots.countP
            ((fun q ↦ decide ((faceCorners S₁.toPolygonalComplex P₁)[q]? = some (some (eV x)))) ∘
              fun p ↦ pos p - pos pl) =
          midSlots.countP (fun p ↦ decide (curVertex W k hk.le ((W.permAt k).symm p) = x)) := by
        refine List.countP_congr fun p hp ↦ ?_
        simp only [midSlots, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hp
        have h1 := hpos_in_lt pl p le_rfl hp.1 (by omega)
        have h2 := hpos_in_lt p pr (by omega) hp.2 le_rfl
        dsimp only [Function.comp_apply]
        rw [hP₁_corners, List.getElem?_append_left (by
          simp only [List.length_map, List.length_take, List.length_drop]
          have := hpos_lt pr; omega),
          List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          show pos pl + (pos p - pos pl) = pos p by omega, hpos_get p]
        simp [eV.injective.eq_iff]
      rw [hcongr, List.countP_eq_length_filter, List.filter_filter]
      have hEqf : ((List.finRange n).filter fun a ↦
          decide (curVertex W k hk.le ((W.permAt k).symm a) = x) &&
            decide (l < a.val ∧ a.val < r)) =
          (List.finRange n).filter (fun a ↦
            decide (l < a.val ∧ a.val < r ∧
              curVertex W k hk.le ((W.permAt k).symm a) = x)) := by
        congr 1; funext a; by_cases h1 : l < a.val ∧ a.val < r <;>
          by_cases h2 : curVertex W k hk.le ((W.permAt k).symm a) = x <;> simp [h1, h2]
      rw [hEqf, ← List.countP_eq_length_filter, countP_finRange_eq_card_filter]
    rw [hpl_val, hpr_val, hqs_cnt]
    have hperm_cnt : (Finset.univ.filter fun i : Fin n ↦
          W.inEvent t₀ i ∧ curVertex W k hk.le i = x).card =
        (Finset.univ.filter fun p : Fin n ↦
          l ≤ p.val ∧ p.val ≤ r ∧ curVertex W k hk.le ((W.permAt k).symm p) = x).card := by
      rw [← card_filter_perm (W.permAt k)]
      congr 1; ext p
      have hmem_iff : W.inEvent t₀ ((W.permAt k).symm p) ↔ l ≤ p.val ∧ p.val ≤ r := by
        change l ≤ (W.permAt k ((W.permAt k).symm p)).val ∧
          (W.permAt k ((W.permAt k).symm p)).val ≤ r ↔ _
        rw [Equiv.apply_symm_apply]
      simp [hmem_iff, and_assoc]
    rw [hperm_cnt]
    let A := Finset.univ.filter fun p : Fin n ↦
      l < p.val ∧ p.val < r ∧ curVertex W k hk.le ((W.permAt k).symm p) = x
    let B := Finset.univ.filter fun p : Fin n ↦
      p = pl ∧ curVertex W k hk.le ((W.permAt k).symm p) = x
    let C := Finset.univ.filter fun p : Fin n ↦
      p = pr ∧ curVertex W k hk.le ((W.permAt k).symm p) = x
    have hU : (Finset.univ.filter fun p : Fin n ↦
        l ≤ p.val ∧ p.val ≤ r ∧ curVertex W k hk.le ((W.permAt k).symm p) = x) =
        (A ∪ B) ∪ C := by
      ext p
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, pl, pr]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases eq_or_lt_of_le h1 with hl' | hl'
        · exact Or.inl (Or.inr ⟨hl'.symm, h3⟩)
        · rcases eq_or_lt_of_le h2 with hr' | hr'
          · exact Or.inr ⟨hr', h3⟩
          · exact Or.inl (Or.inl ⟨hl', hr', h3⟩)
      · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h3⟩) | ⟨h1, h3⟩) <;> refine ⟨by omega, by omega, h3⟩
    have hdAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, pl] at hpA hpB
      omega
    have hdC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro p hpAB hpC
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, pl, pr] at hpAB hpC
      omega
    have hB : B.card =
        if eV (curVertex W k hk.le ((W.permAt k).symm pl)) = eV x then 1 else 0 := by
      rw [eV.injective.eq_iff]
      by_cases hx : curVertex W k hk.le ((W.permAt k).symm pl) = x
      · have hBeq : B = {pl} := by
          ext p
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx⟩⟩
        simp [hBeq, hx]
      · have hBeq : B = ∅ := by
          ext p
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl; exact hx
        simp [hBeq, hx]
    have hC : C.card =
        if eV (curVertex W k hk.le ((W.permAt k).symm pr)) = eV x then 1 else 0 := by
      rw [eV.injective.eq_iff]
      by_cases hx : curVertex W k hk.le ((W.permAt k).symm pr) = x
      · have hCeq : C = {pr} := by
          ext p
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx⟩⟩
        simp [hCeq, hx]
      · have hCeq : C = ∅ := by
          ext p
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl; exact hx
        simp [hCeq, hx]
    rw [hU, Finset.card_union_of_disjoint hdC, Finset.card_union_of_disjoint hdAB]
    change S.graph.vertexDegree (eV x) +
        (if eV (curVertex W k hk.le ((W.permAt k).symm pl)) = eV x then 1 else 0) +
        (if eV (curVertex W k hk.le ((W.permAt k).symm pr)) = eV x then 1 else 0) + A.card =
      S.graph.vertexDegree (eV x) + (A.card + B.card + C.card)
    rw [hB, hC]
    omega
  refine ⟨S', R', eV', leftC', pos', heu', hori', hb', hother', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hR', hR₁_corners, List.map_append, List.map_map]
    rfl
  · have := hpos_lt pr; omega
  · simp only [leftC', List.getElem?_map, leftC₁]
    rw [List.append_assoc, List.getElem?_append_left (by simp; have := hpos_lt pl; omega),
      List.getElem?_map, List.getElem?_take_of_lt (by omega), hleft_first]
    rfl
  · simp only [leftC', List.getElem?_map, hleftC'_len, leftC₁]
    have hpos_pr_lt := hpos_lt pr
    have hidx : (pos pl + 2) + (leftC.length - pos pr) - 1 =
        ((leftC.take (pos pl + 1)).map some ++ [none]).length + (leftC.length - pos pr - 1) := by
      simp only [List.length_append, List.length_map, List.length_take, List.length_singleton]
      omega
    rw [hidx, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_drop]
    have hidx2 : pos pr + (leftC.length - pos pr - 1) = leftC.length - 1 := by omega
    rw [hidx2, hleft_last]
    rfl
  · intro p
    dsimp only [pos']
    have hp := hpos_lt p
    have hpr := hpos_lt pr
    split_ifs with h1 h2
    · have hle : pos p ≤ pos pl := hpos_mono (show p ≤ pl from le_of_lt h1)
      omega
    · omega
    · omega
  · intro p q hpq
    dsimp only [pos']
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hpos_mono hpq
    · have := hpos_mono (show p ≤ pl from le_of_lt h1); omega
    · have := hpos_mono (show p ≤ pl from le_of_lt h1); omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hprp := hpos_mono (show pr ≤ p by change r ≤ p.val; omega)
      have hmn := hpos_mono hpq
      omega
  · intro p
    simp only [leftC', List.getElem?_map, pos', eV', Equiv.trans_apply]
    split_ifs with h1 h2
    · have hnot : ¬ (l ≤ p.val ∧ p.val ≤ r) := by omega
      have hle : pos p ≤ pos pl := hpos_mono (show p ≤ pl from le_of_lt h1)
      rw [hperm_out p hnot, curVertex_succ_of_not_inEvent W hk (hnot_in_out p hnot), heV₁_map]
      simp only [leftC₁]
      rw [List.append_assoc, List.getElem?_append_left (by simp; have := hpos_lt pl; omega),
        List.getElem?_map, List.getElem?_take_of_lt (by omega), hpos_get p]
      rfl
    · have hle1 : l ≤ p.val := by omega
      rw [curVertex_succ_of_inEvent W hk (hperm_in p hle1 h2)]
      simp only [leftC₁, eV₁]
      have hlen_take : ((leftC.take (pos pl + 1)).map some).length = pos pl + 1 := by
        simp only [List.length_map, List.length_take]
        have := hpos_lt pl; omega
      rw [List.getElem?_append_left (by rw [List.length_append, hlen_take]; simp),
        List.getElem?_append_right (by omega), hlen_take, Nat.sub_self]
      simp
    · have hnot : ¬ (l ≤ p.val ∧ p.val ≤ r) := by omega
      have hprp : pos pr ≤ pos p := hpos_mono (show pr ≤ p by change r ≤ p.val; omega)
      rw [hperm_out p hnot, curVertex_succ_of_not_inEvent W hk (hnot_in_out p hnot), heV₁_map]
      have hpref_len : ((leftC.take (pos pl + 1)).map some ++ [none]).length = pos pl + 2 := by
        simp only [List.length_append, List.length_map, List.length_take, List.length_singleton]
        have := hpos_lt pl; omega
      simp only [leftC₁]
      rw [List.getElem?_append_right (by omega), hpref_len, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_drop, show pos pr + (pos p - pos pr) = pos p by omega,
        hpos_get p]
      rfl
  · intro p q hpq hne
    dsimp only [pos']
    have hpq' : p.val < q.val := hpq
    by_cases hp1 : p.val < l
    · simp only [hp1, ↓reduceIte]
      by_cases hq1 : q.val < l
      · simp only [hq1, ↓reduceIte]
        have hnotp : ¬ (l ≤ p.val ∧ p.val ≤ r) := by omega
        have hnotq : ¬ (l ≤ q.val ∧ q.val ≤ r) := by omega
        rw [hperm_out p hnotp, hperm_out q hnotq,
          curVertex_succ_of_not_inEvent W hk (hnot_in_out p hnotp),
          curVertex_succ_of_not_inEvent W hk (hnot_in_out q hnotq)] at hne
        exact hpos_sep p q hpq (fun h ↦ hne (congrArg (Sum.map Fin.castSucc id) h))
      · have hle := hpos_mono (show p ≤ pl from le_of_lt hp1)
        simp only [hq1, ↓reduceIte]
        split_ifs <;> omega
    · simp only [hp1, ↓reduceIte]
      by_cases hp2 : p.val ≤ r
      · simp only [hp2, ↓reduceIte]
        have hq1 : ¬ q.val < l := by omega
        simp only [hq1, ↓reduceIte]
        by_cases hq2 : q.val ≤ r
        · exfalso
          rw [curVertex_succ_of_inEvent W hk (hperm_in p (by omega) hp2),
            curVertex_succ_of_inEvent W hk (hperm_in q (by omega) hq2)] at hne
          exact hne rfl
        · simp only [hq2, ↓reduceIte]; omega
      · simp only [hp2, ↓reduceIte]
        have hq1 : ¬ q.val < l := by omega
        have hq2 : ¬ q.val ≤ r := by omega
        simp only [hq1, hq2, ↓reduceIte]
        have hnotp : ¬ (l ≤ p.val ∧ p.val ≤ r) := by omega
        have hnotq : ¬ (l ≤ q.val ∧ q.val ≤ r) := by omega
        rw [hperm_out p hnotp, hperm_out q hnotq,
          curVertex_succ_of_not_inEvent W hk (hnot_in_out p hnotp),
          curVertex_succ_of_not_inEvent W hk (hnot_in_out q hnotq)] at hne
        have hsep := hpos_sep p q hpq (fun h ↦ hne (congrArg (Sum.map Fin.castSucc id) h))
        have hprp := hpos_mono (show pr ≤ p by change r ≤ p.val; omega)
        omega
  · intro s
    change S'.graph.vertexDegree (eV₂ (some (eV (.inr s)))) = _
    rw [hdeg_sum (.inr s), hdeg_inr s]
    let X := Finset.univ.filter fun i : Fin n ↦
      slopeRank W i = s ∧ (seenEvents W k hk.le i).Nonempty
    let Y := Finset.univ.filter fun i : Fin n ↦ W.inEvent t₀ i ∧ curVertex W k hk.le i = .inr s
    have hdXY : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro i hiX hiY
      simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and,
        curVertex_eq_inr_iff] at hiX hiY
      exact hiY.2.2 hiX.2
    have hUXY : (Finset.univ.filter fun i : Fin n ↦
        slopeRank W i = s ∧ (seenEvents W (k + 1) hk i).Nonempty) = X ∪ Y := by
      ext i
      simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        curVertex_eq_inr_iff]
      constructor
      · rintro ⟨hs, ⟨t, ht⟩⟩
        have htev := (Finset.mem_filter.mp ht).2
        by_cases hseen : (seenEvents W k hk.le i).Nonempty
        · exact Or.inl ⟨hs, hseen⟩
        · refine Or.inr ⟨?_, hs, hseen⟩
          refine Fin.lastCases (fun h ↦ h) (fun j h ↦ False.elim (hseen ⟨j, ?_⟩)) t htev
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · rintro (⟨hs, ⟨j, hj⟩⟩ | ⟨hev, hs, _⟩)
        · exact ⟨hs, ⟨j.castSucc, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩⟩
        · exact ⟨hs, ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩⟩⟩
    rw [hUXY, Finset.card_union_of_disjoint hdXY]
    change 2 + X.card + Y.card = 2 + (X.card + Y.card)
    omega
  · intro t
    refine Fin.lastCases ?_ (fun j ↦ ?_) t
    · have hev_last : eV' (.inl (Fin.last k)) = eV₂ none := by
        simp [eV', eV₁]
      rw [hev_last, hdeg' none, vertexDegree_splitAndSubdivide_none]
      have hlast_eq : (faceCorners S₁.toPolygonalComplex P₁)[M + 1]? = some none := by
        rw [hP₁_corners, List.getElem?_append_right (by
          simp only [List.length_map, List.length_take, List.length_drop]
          have := hpos_lt pr; omega)]
        have hlen_m : (((leftC.drop (pos pl)).take (M + 1)).map some).length = M + 1 := by
          simp only [List.length_map, List.length_take, List.length_drop]
          have := hpos_lt pr; omega
        rw [hlen_m, Nat.sub_self]
        rfl
      have hqs_zero : qs.countP
          (fun q ↦ decide ((faceCorners S₁.toPolygonalComplex P₁)[q]? = some none)) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        have hqm := hqs_mem q hq
        rw [hP₁_corners, List.getElem?_append_left (by
          simp only [List.length_map, List.length_take, List.length_drop]
          have := hpos_lt pr; omega),
          List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        have hlt : pos pl + q < leftC.length := by have := hpos_lt pr; omega
        rw [List.getElem?_eq_getElem hlt]
        simp
      have hqs_len : qs.length = r - l - 1 := by
        rw [List.length_map, ← List.countP_eq_length_filter, countP_finRange_eq_card_filter,
          card_filter_Ioo_fin hrn]
      have hempty : (Finset.univ.filter fun i : Fin n ↦
          W.inEvent ⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hk⟩ i ∧
            ∃ t' : Fin (k + 1), Fin.last k < t' ∧
              W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk⟩ i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_exists]
        intro _ t' hlt
        exact False.elim (not_lt_of_ge (Fin.le_last t') hlt)
      rw [hqs_zero, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlast_eq)), hqs_len, hempty,
        Finset.card_empty]
      change 2 + 0 + (r - l - 1) = r - l + 1 + 0
      omega
    · have hev_eq : eV' (.inl j.castSucc) = eV₂ (some (eV (.inl j))) := by
        simp [eV', eV₁]
      rw [hev_eq, hdeg_sum (.inl j), hdeg_inl j]
      let X := Finset.univ.filter fun i : Fin n ↦
        W.inEvent ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ i ∧
          ∃ t' : Fin k, j < t' ∧ W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk.le⟩ i
      let Y := Finset.univ.filter fun i : Fin n ↦ W.inEvent t₀ i ∧ curVertex W k hk.le i = .inl j
      have hdXY : Disjoint X Y := by
        rw [Finset.disjoint_left]
        intro i hiX hiY
        simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and,
          curVertex_eq_inl_iff] at hiX hiY
        obtain ⟨t', hlt, ht'⟩ := hiX.2
        exact hiY.2.2 t' hlt ht'
      have hUXY : (Finset.univ.filter fun i : Fin n ↦
          W.inEvent ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt hk⟩ i ∧
            ∃ t' : Fin (k + 1), j.castSucc < t' ∧
              W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk⟩ i) = X ∪ Y := by
        ext i
        simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          curVertex_eq_inl_iff]
        constructor
        · rintro ⟨hj_ev, ⟨t', hlt, ht'⟩⟩
          by_cases hprev : ∃ u : Fin k, j < u ∧ W.inEvent ⟨u.val, lt_of_lt_of_le u.isLt hk.le⟩ i
          · exact Or.inl ⟨hj_ev, hprev⟩
          · push Not at hprev
            refine Or.inr ⟨?_, hj_ev, hprev⟩
            refine Fin.lastCases (fun _ h ↦ h)
              (fun u hlt' h ↦ False.elim (hprev u (Fin.castSucc_lt_castSucc_iff.mp hlt') h))
              t' hlt ht'
        · rintro (⟨hj_ev, ⟨u, hlt, hu⟩⟩ | ⟨ht0, hj_ev, _⟩)
          · exact ⟨hj_ev, ⟨u.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hlt, hu⟩⟩
          · exact ⟨hj_ev, ⟨Fin.last k, Fin.castSucc_lt_last j, ht0⟩⟩
      rw [hUXY, Finset.card_union_of_disjoint hdXY]
      have hidx_eq : (⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt hk⟩ : Fin W.numEvents) =
          ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ := rfl
      rw [hidx_eq]
      change _ + X.card + Y.card = _ + (X.card + Y.card)
      omega

private lemma sweep_induction {n : ℕ} (W : WiringDiagram n) :
    ∀ (k : ℕ) (hk : k ≤ W.numEvents),
      ∃ (S : SurfaceModel.{0, 0, 0}) (R : S.Face)
        (eV : (Fin k ⊕ Fin (slopeList W).length) ≃ S.graph.V)
        (leftC : List S.graph.V) (pos : Fin n → ℕ),
        S.eulerChar = 1 ∧ ¬ S.IsOrientable ∧ S.boundaryDarts = ∅ ∧
        (∀ g : S.Face, g ≠ R → 3 ≤ S.sides g) ∧
        faceCorners S.toPolygonalComplex R =
          leftC ++ (List.finRange (slopeList W).length).map (fun s ↦ eV (.inr s)) ∧
        2 ≤ leftC.length ∧
        leftC[0]? = some (eV (.inr ⟨0, by have := two_le_length_slopeList W; omega⟩)) ∧
        leftC[leftC.length - 1]? =
          some (eV (.inr ⟨(slopeList W).length - 1, by
            have := two_le_length_slopeList W; omega⟩)) ∧
        (∀ p : Fin n, pos p < leftC.length) ∧
        Monotone pos ∧
        (∀ p : Fin n,
          leftC[pos p]? = some (eV (curVertex W k hk ((W.permAt k).symm p)))) ∧
        (∀ p q : Fin n, p < q →
          curVertex W k hk ((W.permAt k).symm p) ≠ curVertex W k hk ((W.permAt k).symm q) →
          pos p < pos q) ∧
        (∀ s : Fin (slopeList W).length,
          S.graph.vertexDegree (eV (.inr s)) =
            2 + (Finset.univ.filter fun i : Fin n ↦
              slopeRank W i = s ∧ (seenEvents W k hk i).Nonempty).card) ∧
        (∀ t : Fin k,
          S.graph.vertexDegree (eV (.inl t)) =
            (W.rightIdx ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ -
              W.leftIdx ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ + 1) +
            (Finset.univ.filter fun i : Fin n ↦
              W.inEvent ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ i ∧
                ∃ t' : Fin k, t < t' ∧
                  W.inEvent ⟨t'.val, lt_of_lt_of_le t'.isLt hk⟩ i).card) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hm : 2 ≤ (slopeList W).length := two_le_length_slopeList W
    obtain ⟨S₀, R₀, eV₀, L₀, heu, hori, hb, huniq, hdeg, _, _, _, hsides, hsrc⟩ :=
      baseProjectiveCycle (slopeList W).length (by omega)
    let eV : (Fin 0 ⊕ Fin (slopeList W).length) ≃ S₀.graph.V :=
      (Equiv.emptySum (Fin 0) (Fin (slopeList W).length)).trans eV₀
    let leftC : List S₀.graph.V := (List.finRange (slopeList W).length).map (fun s ↦ eV (.inr s))
    let pos : Fin n → ℕ := fun p ↦ (slopeRank W p).val
    have hR₀ : faceCorners S₀.toPolygonalComplex R₀ = leftC ++ leftC := by
      rw [faceCorners_eq_map_src, hsides, List.map_append, hsrc]
      rfl
    refine ⟨S₀, R₀, eV, leftC, pos, heu, hori, hb, fun g hg ↦ False.elim (hg (huniq g)), hR₀,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ↦ Fin.elim0 t⟩
    · simp only [leftC, List.length_map, List.length_finRange]; omega
    · simp [leftC, show 0 < (slopeList W).length by omega]
    · simp only [leftC, List.length_map, List.length_finRange, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; omega)]
      simp
    · intro p
      simp only [leftC, pos, List.length_map, List.length_finRange]
      exact (slopeRank W p).isLt
    · intro p q hpq
      exact slopeRank_monotone W hpq
    · intro p
      have hsymm0 : (W.permAt 0).symm p = p := rfl
      rw [hsymm0, curVertex_zero]
      simp only [leftC, pos, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (slopeRank W p).isLt)]
      simp
    · intro p q hpq hne
      have hp0 : (W.permAt 0).symm p = p := rfl
      have hq0 : (W.permAt 0).symm q = q := rfl
      rw [hp0, hq0, curVertex_zero, curVertex_zero] at hne
      have hle : slopeRank W p ≤ slopeRank W q := slopeRank_monotone W hpq.le
      have hne' : slopeRank W p ≠ slopeRank W q := fun h ↦ hne (congrArg Sum.inr h)
      exact Fin.lt_def.mp (lt_of_le_of_ne hle hne')
    · intro s
      have hempty : (Finset.univ.filter fun i : Fin n ↦
          slopeRank W i = s ∧ (seenEvents W 0 (Nat.zero_le _) i).Nonempty) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        rintro _ ⟨t, -⟩
        exact Fin.elim0 t
      rw [hempty, Finset.card_empty, add_zero]
      exact hdeg (eV (.inr s))
  | succ k ih =>
    intro hk
    obtain ⟨S, R, eV, leftC, pos, heu, hori, hb, hother, hR, hlen, hfirst, hlast, hpos_lt,
      hpos_mono, hpos_get, hpos_sep, hdeg_inr, hdeg_inl⟩ := ih (Nat.le_of_succ_le hk)
    exact sweep_step W hk S R eV leftC pos heu hori hb hother hR hlen hfirst hlast hpos_lt
      hpos_mono hpos_get hpos_sep hdeg_inr hdeg_inl

/-- Every projective wiring diagram admits a polygonal cellulation of $\mathbb{RP}^2$ whose
vertices match the intersection vertices of `W.arrangement` with equal line multiplicities. -/
theorem exists_hasProjectiveCellulation_of_wiringDiagram {n : ℕ} (W : WiringDiagram n) :
    ∃ S : TauCeti.SurfaceModel.{0, 0, 0}, HasProjectiveCellulation W.arrangement S := by
  classical
  let m := (slopeList W).length
  have hn : 2 ≤ n := W.two_le
  obtain ⟨S, R, eV, leftC, pos, heu, hori, hb, hother, hR, hlen, hfirst, hlast, hpos_lt,
    hpos_mono, hpos_get, hpos_sep, hdeg_inr, hdeg_inl⟩ :=
    sweep_induction W W.numEvents le_rfl
  let wAt : Fin n → Fin n := fun p ↦ (W.permAt W.numEvents).symm p
  have hpos_pos : ∀ p : Fin n, 0 < pos p := by
    intro p
    by_contra h0
    have hz : pos p = 0 := by omega
    obtain ⟨t, ht⟩ := curVertex_numEvents_is_inl W (wAt p)
    have h1 := hpos_get p
    rw [hz, hfirst, ht] at h1
    have hEq := eV.injective (Option.some.inj h1)
    exact absurd hEq (by simp)
  have hpos_lt_pred : ∀ p : Fin n, pos p + 1 < leftC.length := by
    intro p
    have hlt := hpos_lt p
    by_contra hge
    have heq : pos p = leftC.length - 1 := by omega
    obtain ⟨t, ht⟩ := curVertex_numEvents_is_inl W (wAt p)
    have h1 := hpos_get p
    rw [heq, hlast, ht] at h1
    have hEq := eV.injective (Option.some.inj h1)
    exact absurd hEq (by simp)
  have hR_len : S.sides R = leftC.length + m := by
    rw [← length_faceCorners, hR, List.length_append, List.length_map, List.length_finRange]
  let ps : List (ℕ × ℕ) :=
    (List.finRange n).map fun p ↦ (pos p, leftC.length + (slopeRank W (wAt p)).val)
  have hps_ne : ps ≠ [] := by
    intro h
    have hlen_ps := congrArg List.length h
    simp only [ps, List.length_map, List.length_finRange, List.length_nil] at hlen_ps
    omega
  have hhead : ∀ c d rest, ps = (c, d) :: rest → d < S.sides R ∧ 2 ≤ c + (S.sides R - d) := by
    intro c d rest hEq
    have h0 : (c, d) =
      (pos ⟨0, by omega⟩, leftC.length + (slopeRank W (wAt ⟨0, by omega⟩)).val) := by
      have hget := congrArg (fun l ↦ l[0]?) hEq
      simp only [ps, List.getElem?_map, List.getElem?_cons_zero] at hget
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; omega),
        List.getElem_finRange] at hget
      exact (Option.some.inj hget).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    have hc : 0 < pos ⟨0, by omega⟩ := hpos_pos ⟨0, by omega⟩
    have hd : (slopeRank W (wAt ⟨0, by omega⟩)).val < m := (slopeRank W _).isLt
    omega
  have hgap : ∀ q ∈ ps, q.1 + 2 ≤ q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
    have := hpos_lt_pred p
    omega
  have hpw : ps.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ b.2 ≤ a.2 ∧ (a.1 < b.1 ∨ b.2 < a.2)) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp_of_mem fun {p q} _ _ hpq ↦ ?_
    have hc : pos p ≤ pos q := hpos_mono hpq.le
    have hd : slopeRank W (wAt q) ≤ slopeRank W (wAt p) :=
      slopeRank_permAt_numEvents_antitone W hpq.le
    refine ⟨hc, by omega, ?_⟩
    rcases eq_or_lt_of_le hd with hEq | hLt
    · refine Or.inl (hpos_sep p q hpq ?_)
      exact curVertex_numEvents_ne_of_parallel W
        (fun h ↦ hpq.ne ((W.permAt W.numEvents).symm.injective h))
        ((slopeRank_eq_iff W _ _).mp hEq.symm)
    · exact Or.inr (Nat.add_lt_add_left hLt leftC.length)
  obtain ⟨S', eV₂, heu', hori', hb', hfaces', hdeg'⟩ :=
    peelChords ps S R heu hori hb hother (fun h ↦ False.elim (hps_ne h)) hhead hgap hpw
  let idxEquiv : W.VertexIndex ≃ (Fin W.numEvents ⊕ Fin m) :=
    Equiv.sumCongr (Equiv.refl _) (slopeEquiv W).symm
  let φ : ↥(vertices W.arrangement) ≃ S'.graph.V :=
    ((W.vertexEquiv.symm.trans idxEquiv).trans eV).trans eV₂
  have hdeg_vertex : ∀ v : W.VertexIndex,
      S'.graph.vertexDegree (eV₂ (eV (idxEquiv v))) =
        2 * multiplicity W.arrangement (W.vertexEquiv v).1 := by
    intro v
    rcases v with t | s'
    · rw [multiplicity_vertexEquiv_inl]
      change S'.graph.vertexDegree (eV₂ (eV (.inl t))) = _
      rw [hdeg' (eV (.inl t)), hdeg_inl t]
      have hcnt1 : ps.countP (fun q ↦
            decide ((faceCorners S.toPolygonalComplex R)[q.1]? = some (eV (.inl t)))) =
          (Finset.univ.filter fun i : Fin n ↦
            W.inEvent t i ∧ ∀ t' : Fin W.numEvents, t < t' → ¬ W.inEvent t' i).card := by
        rw [List.countP_map]
        have hcongr : (List.finRange n).countP
              ((fun q : ℕ × ℕ ↦
                decide ((faceCorners S.toPolygonalComplex R)[q.1]? = some (eV (.inl t)))) ∘
                fun p ↦ (pos p, leftC.length + (slopeRank W (wAt p)).val)) =
            (List.finRange n).countP (fun p ↦
              decide (curVertex W W.numEvents le_rfl (wAt p) = .inl t)) := by
          refine List.countP_congr fun p _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [hR, List.getElem?_append_left (hpos_lt p), hpos_get p]
          simp [eV.injective.eq_iff, wAt]
        rw [hcongr, countP_finRange_eq_card_filter]
        dsimp only [wAt]
        rw [card_filter_perm (W.permAt W.numEvents)
          (fun i ↦ curVertex W W.numEvents le_rfl i = .inl t)]
        congr 1; ext i; simp [curVertex_eq_inl_iff]
      have hcnt2 : ps.countP (fun q ↦
            decide ((faceCorners S.toPolygonalComplex R)[q.2]? = some (eV (.inl t)))) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
        rw [hR, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_map,
          List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (slopeRank W _).isLt)]
        simp [eV.injective.eq_iff]
      rw [hcnt1, hcnt2, add_zero]
      let A := Finset.univ.filter fun i : Fin n ↦
        W.inEvent t i ∧ ∃ t' : Fin W.numEvents, t < t' ∧ W.inEvent t' i
      let B := Finset.univ.filter fun i : Fin n ↦
        W.inEvent t i ∧ ∀ t' : Fin W.numEvents, t < t' → ¬ W.inEvent t' i
      have hdAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
        obtain ⟨t', hlt, ht'⟩ := hiA.2
        exact hiB.2 t' hlt ht'
      have hUAB : (Finset.univ.filter fun i : Fin n ↦ W.inEvent t i) = A ∪ B := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hex : ∃ t' : Fin W.numEvents, t < t' ∧ W.inEvent t' i
        · simp [hex]
        · exact ⟨fun h ↦ Or.inr ⟨h, fun t' hlt ht' ↦ hex ⟨t', hlt, ht'⟩⟩,
            fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
      have hsum : A.card + B.card = W.rightIdx t - W.leftIdx t + 1 := by
        rw [← Finset.card_union_of_disjoint hdAB, ← hUAB, card_inEvent_eq W t]
      change (W.rightIdx t - W.leftIdx t + 1) + A.card + B.card =
        2 * (W.rightIdx t - W.leftIdx t + 1)
      omega
    · let s : Fin m := (slopeEquiv W).symm s'
      have hs' : slopeEquiv W s = s' := (slopeEquiv W).apply_symm_apply s'
      rw [← hs', multiplicity_vertexEquiv_inr W s]
      have hidx : idxEquiv (.inr (slopeEquiv W s)) = .inr s := by
        change Sum.inr ((slopeEquiv W).symm (slopeEquiv W s)) = Sum.inr s
        rw [(slopeEquiv W).symm_apply_apply]
      rw [hidx, hdeg' (eV (.inr s)), hdeg_inr s]
      have hseen : (Finset.univ.filter fun i : Fin n ↦
          slopeRank W i = s ∧ (seenEvents W W.numEvents le_rfl i).Nonempty) =
          Finset.univ.filter fun i : Fin n ↦ slopeRank W i = s := by
        ext i; simp [exists_inEvent_of_wire W i]
      have hcnt1 : ps.countP (fun q ↦
            decide ((faceCorners S.toPolygonalComplex R)[q.1]? = some (eV (.inr s)))) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
        rw [hR, List.getElem?_append_left (hpos_lt p), hpos_get p]
        obtain ⟨t, ht⟩ := curVertex_numEvents_is_inl W (wAt p)
        simp [wAt, ht, eV.injective.eq_iff]
      have hcnt2 : ps.countP (fun q ↦
            decide ((faceCorners S.toPolygonalComplex R)[q.2]? = some (eV (.inr s)))) =
          (Finset.univ.filter fun i : Fin n ↦ slopeRank W i = s).card := by
        rw [List.countP_map]
        have hcongr : (List.finRange n).countP
              ((fun q : ℕ × ℕ ↦
                decide ((faceCorners S.toPolygonalComplex R)[q.2]? = some (eV (.inr s)))) ∘
                fun p ↦ (pos p, leftC.length + (slopeRank W (wAt p)).val)) =
            (List.finRange n).countP (fun p ↦ decide (slopeRank W (wAt p) = s)) := by
          refine List.countP_congr fun p _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [hR, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_map,
            List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (slopeRank W _).isLt)]
          simp [eV.injective.eq_iff]
        rw [hcongr, countP_finRange_eq_card_filter]
        dsimp only [wAt]
        exact card_filter_perm (W.permAt W.numEvents) (fun i ↦ slopeRank W i = s)
      rw [hseen, hcnt1, hcnt2]
      omega
  refine ⟨S', ?_⟩
  rw [hasProjectiveCellulation_iff]
  refine ⟨W.isCrossingPseudolineArrangement.isTopologicalLineArrangement, ?_, φ, fun p ↦ ?_⟩
  · rw [SurfaceModel.isProjectiveArrangementCellulation_iff]
    refine ⟨hb', hori', heu', hfaces', fun v ↦ ?_⟩
    obtain ⟨p, rfl⟩ := φ.surjective v
    have hv : φ p = eV₂ (eV (idxEquiv (W.vertexEquiv.symm p))) := rfl
    rw [hv, hdeg_vertex (W.vertexEquiv.symm p), Equiv.apply_symm_apply]
    have h2 : 2 ≤ multiplicity W.arrangement p.1 :=
      (mem_vertices_iff_two_le_multiplicity W.finite_arrangement).mp p.2
    exact ⟨by omega, even_two_mul _⟩
  · rw [SurfaceModel.lineMultiplicity_def]
    have hv : φ p = eV₂ (eV (idxEquiv (W.vertexEquiv.symm p))) := rfl
    rw [hv, hdeg_vertex (W.vertexEquiv.symm p), Equiv.apply_symm_apply,
      Nat.mul_div_right _ two_pos]

private theorem exists_hasProjectiveCellulation_triangleWiringDiagram :
    ∃ S : TauCeti.SurfaceModel.{0, 0, 0},
      HasProjectiveCellulation triangleWiringDiagram.arrangement S :=
  exists_hasProjectiveCellulation_of_wiringDiagram triangleWiringDiagram

end WiringSweep

end PaperLib.LineArrangement

end
