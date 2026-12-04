module

public import PaperLib.ModelTheory.OMinimality.EulerCharacteristic
public import PaperLib.ModelTheory.OMinimality.Monotonicity.Global

/-!
# Cylindrical Fiber Formulas, Fubini Additivity, and Product Multiplicativity

One-dimensional ray and open order-connected Euler characteristics, finite pairwise-disjoint union
additivity, cylindrical fiber constancy, Fubini summation formulas for
`TauCeti.realSemialgebraicEulerChar`, equality of Euler characteristics from fiberwise Euler
equality, and Cartesian product multiplicativity.

## Main declarations

- `FirstOrder.Language.realSemialgebraicEulerChar_Iio`,
  `FirstOrder.Language.realSemialgebraicEulerChar_Ioi`,
  `FirstOrder.Language.realSemialgebraicEulerChar_Iic`,
  `FirstOrder.Language.realSemialgebraicEulerChar_Ici`,
  `FirstOrder.Language.isOpenIntervalOrRay_of_isOpen_ordConnected`,
  `FirstOrder.Language.isSemialgebraic_and_euler_of_isOpenIntervalOrRay`.
- `FirstOrder.Language.isSemialgebraic_biUnion_finset`,
  `FirstOrder.Language.realSemialgebraicEulerChar_biUnion_finset`,
  `FirstOrder.Language.realSemialgebraicEulerChar_preimage_finCongr`.
- `FirstOrder.Language.exists_isCAD_const_fiber_one`,
  `FirstOrder.Language.realSemialgebraicEulerChar_const_fiber_one`,
  `FirstOrder.Language.realSemialgebraicEulerChar_eq_of_fiber_eq_one`,
  `FirstOrder.Language.exists_isCAD_const_fiber_eulerChar`,
  `FirstOrder.Language.realSemialgebraicEulerChar_const_fiber`,
  `FirstOrder.Language.realSemialgebraicEulerChar_eq_of_fiber_eq`,
  `FirstOrder.Language.realSemialgebraicEulerChar_eq_zero_of_fiber_eq_zero`,
  `FirstOrder.Language.realSemialgebraicEulerChar_prod`.

## Source correspondence

- Lou van den Dries, *Tame Topology and O-Minimal Structures*, LMS Lecture Note Series 248,
  Cambridge University Press (1998), Chapter 4, §2 (Euler characteristic, multiplicativity, and
  definable fiber formulas).
- Specification outline (`\label{subsec:ominimality-euler-fubini}`):
  - `\label{prop:ominimality-euler-rays}`: `realSemialgebraicEulerChar_Iio`,
    `realSemialgebraicEulerChar_Ioi`, `realSemialgebraicEulerChar_Iic`,
    `realSemialgebraicEulerChar_Ici`, `isOpenIntervalOrRay_of_isOpen_ordConnected`,
    `isSemialgebraic_and_euler_of_isOpenIntervalOrRay`.
  - `\label{thm:ominimality-euler-fubini}`: `isSemialgebraic_biUnion_finset`,
    `realSemialgebraicEulerChar_biUnion_finset`, `realSemialgebraicEulerChar_preimage_finCongr`,
    `exists_isCAD_const_fiber_one`, `realSemialgebraicEulerChar_const_fiber_one`,
    `realSemialgebraicEulerChar_eq_of_fiber_eq_one`, `exists_isCAD_const_fiber_eulerChar`,
    `realSemialgebraicEulerChar_const_fiber`, `realSemialgebraicEulerChar_eq_of_fiber_eq`,
    `realSemialgebraicEulerChar_eq_zero_of_fiber_eq_zero`, `realSemialgebraicEulerChar_prod`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder MvPolynomial Set TauCeti Topology

section OneDimRays

private lemma fin_one_eq_iff {a b : Fin 1 → ℝ} : a = b ↔ a 0 = b 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h⟩

private lemma fin_one_le_iff {a b : Fin 1 → ℝ} : a ≤ b ↔ a 0 ≤ b 0 := Unique.forall_iff

private lemma fin_one_lt_iff {a b : Fin 1 → ℝ} : a < b ↔ a 0 < b 0 := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, fin_one_le_iff, fin_one_le_iff]

private lemma isSemialgebraic_Iio_fin_one (b : Fin 1 → ℝ) : IsSemialgebraic (Set.Iio b) := by
  convert isSemialgebraic_eval_lt (X (0 : Fin 1)) (C (b 0)) using 1
  ext y; simp [Set.mem_Iio, fin_one_lt_iff]

private lemma isSemialgebraic_Ioi_fin_one (a : Fin 1 → ℝ) : IsSemialgebraic (Set.Ioi a) := by
  convert isSemialgebraic_eval_lt (C (a 0)) (X (0 : Fin 1)) using 1
  ext y; simp [Set.mem_Ioi, fin_one_lt_iff]

private lemma isSemialgebraic_Ioo_fin_one (a b : Fin 1 → ℝ) : IsSemialgebraic (Set.Ioo a b) :=
  Set.Ioi_inter_Iio (a := a) (b := b) ▸
    (isSemialgebraic_Ioi_fin_one a).inter (isSemialgebraic_Iio_fin_one b)

/-- Every open lower ray `Set.Iio b ⊆ ℝ^1` has semialgebraic Euler characteristic `-1`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_Iio (b : Fin 1 → ℝ) :
    realSemialgebraicEulerChar (Set.Iio b) = -1 := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have hcell : (Language.ring.sum Language.order).IsTypedOMinimalCell (Fin.cons true Fin.elim0)
      {y : Fin 1 → ℝ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧ y 0 < b 0} :=
    .sectorIio .zero
      ((Language.ring.sum Language.order).definableFun_const _ (Set.mem_univ (b 0)))
      continuous_const.continuousOn fun _ _ ↦ exists_lt (b 0)
  have heq : {y : Fin 1 → ℝ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧ y 0 < b 0} =
      Set.Iio b := by ext y; simp [Set.mem_Iio, fin_one_lt_iff]
  have htyped := heq ▸ hcell
  rw [realSemialgebraicEulerChar_eq_oMinimalCellEuler ⟨_, htyped⟩]; dsimp only
  rw [htyped.oMinimalCellEuler_eq, cellTypeEuler_cons, cellTypeEuler_zero]; rfl

/-- Every open upper ray `Set.Ioi a ⊆ ℝ^1` has semialgebraic Euler characteristic `-1`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_Ioi (a : Fin 1 → ℝ) :
    realSemialgebraicEulerChar (Set.Ioi a) = -1 := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have hcell : (Language.ring.sum Language.order).IsTypedOMinimalCell (Fin.cons true Fin.elim0)
      {y : Fin 1 → ℝ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧ a 0 < y 0} :=
    .sectorIoi .zero
      ((Language.ring.sum Language.order).definableFun_const _ (Set.mem_univ (a 0)))
      continuous_const.continuousOn fun _ _ ↦ exists_gt (a 0)
  have heq : {y : Fin 1 → ℝ | Fin.tail y ∈ (Set.univ : Set (Fin 0 → ℝ)) ∧ a 0 < y 0} =
      Set.Ioi a := by ext y; simp [Set.mem_Ioi, fin_one_lt_iff]
  have htyped := heq ▸ hcell
  rw [realSemialgebraicEulerChar_eq_oMinimalCellEuler ⟨_, htyped⟩]; dsimp only
  rw [htyped.oMinimalCellEuler_eq, cellTypeEuler_cons, cellTypeEuler_zero]; rfl

/-- Every closed lower ray `Set.Iic b ⊆ ℝ^1` has semialgebraic Euler characteristic `0`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_Iic (b : Fin 1 → ℝ) :
    realSemialgebraicEulerChar (Set.Iic b) = 0 := by
  have hIic : Set.Iic b = Set.Iio b ∪ {b} := by
    ext y; simp [Set.mem_Iic, fin_one_lt_iff, fin_one_eq_iff, le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Iio b) {b} := Set.disjoint_singleton_right.mpr (lt_irrefl b)
  rw [hIic,
    (isSemialgebraic_Iio_fin_one b).realSemialgebraicEulerChar_union_of_disjoint
      (isSemialgebraic_singleton b) hdisj,
    realSemialgebraicEulerChar_Iio, realSemialgebraicEulerChar_singleton]
  ring

/-- Every closed upper ray `Set.Ici a ⊆ ℝ^1` has semialgebraic Euler characteristic `0`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_Ici (a : Fin 1 → ℝ) :
    realSemialgebraicEulerChar (Set.Ici a) = 0 := by
  have hIci : Set.Ici a = {a} ∪ Set.Ioi a := by
    ext y; simp [Set.mem_Ici, fin_one_lt_iff, fin_one_eq_iff, le_iff_lt_or_eq]
  have hdisj : Disjoint {a} (Set.Ioi a) := Set.disjoint_singleton_left.mpr (lt_irrefl a)
  rw [hIci,
    (isSemialgebraic_singleton a).realSemialgebraicEulerChar_union_of_disjoint
      (isSemialgebraic_Ioi_fin_one a) hdisj,
    realSemialgebraicEulerChar_singleton, realSemialgebraicEulerChar_Ioi]
  ring

/-- Every open order-connected subset `U ⊆ ℝ` is empty, all of `ℝ`, an open ray, or a bounded
open interval (`Set.IsOpenIntervalOrRay`). -/
theorem isOpenIntervalOrRay_of_isOpen_ordConnected {U : Set ℝ} (hopen : IsOpen U)
    (hord : U.OrdConnected) : U.IsOpenIntervalOrRay := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact .empty
  · let L : Set ℝ := if BddBelow U then Set.Ioi (sInf U) else Set.univ
    let R : Set ℝ := if BddAbove U then Set.Iio (sSup U) else Set.univ
    have hL : L.IsOpenIntervalOrRay := by dsimp [L]; split_ifs; exacts [.Ioi _, .univ]
    have hR : R.IsOpenIntervalOrRay := by dsimp [R]; split_ifs; exacts [.Iio _, .univ]
    suffices hUeq : U = L ∩ R from hUeq ▸ hL.inter hR
    ext x; constructor
    · intro hx
      obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hx)
      refine ⟨?_, ?_⟩
      · dsimp [L]; split_ifs with hb
        · exact Set.mem_Ioi.mpr <| (csInf_le hb (hab ⟨by linarith, by linarith⟩ :
            (a + x) / 2 ∈ U)).trans_lt (by linarith)
        · trivial
      · dsimp [R]; split_ifs with ha
        · exact Set.mem_Iio.mpr <| (by linarith : x < (x + b) / 2).trans_le
            (le_csSup ha (hab ⟨by linarith, by linarith⟩))
        · trivial
    · rintro ⟨hxL, hxR⟩
      obtain ⟨u, huU, hux⟩ : ∃ u ∈ U, u < x := by
        dsimp [L] at hxL; split_ifs at hxL with hb
        exacts [exists_lt_of_csInf_lt hne hxL, not_bddBelow_iff.mp hb x]
      obtain ⟨v, hvU, hxv⟩ : ∃ v ∈ U, x < v := by
        dsimp [R] at hxR; split_ifs at hxR with ha
        exacts [exists_lt_of_lt_csSup hne hxR, not_bddAbove_iff.mp ha x]
      exact hord.out huU hvU ⟨hux.le, hxv.le⟩

/-- Every nonempty subset `{t : Fin 1 → ℝ | t 0 ∈ U}` cut out by an open interval or ray
`U ⊆ ℝ` is semialgebraic of Euler characteristic `-1`. -/
theorem isSemialgebraic_and_euler_of_isOpenIntervalOrRay {U : Set ℝ}
    (hU : U.IsOpenIntervalOrRay) (hne : U.Nonempty) :
    IsSemialgebraic {t : Fin 1 → ℝ | t 0 ∈ U} ∧
      realSemialgebraicEulerChar {t : Fin 1 → ℝ | t 0 ∈ U} = -1 := by
  rcases Set.isOpenIntervalOrRay_iff.mp hU with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact False.elim (Set.not_nonempty_empty hne)
  · exact ⟨isSemialgebraic_univ, by simp⟩
  · have heq : {t : Fin 1 → ℝ | t 0 ∈ Set.Iio b} = Set.Iio ![b] := by
      ext t; simp [Set.mem_Iio, fin_one_lt_iff]
    exact heq ▸ ⟨isSemialgebraic_Iio_fin_one ![b], realSemialgebraicEulerChar_Iio ![b]⟩
  · have heq : {t : Fin 1 → ℝ | t 0 ∈ Set.Ioi a} = Set.Ioi ![a] := by
      ext t; simp [Set.mem_Ioi, fin_one_lt_iff]
    exact heq ▸ ⟨isSemialgebraic_Ioi_fin_one ![a], realSemialgebraicEulerChar_Ioi ![a]⟩
  · obtain ⟨z, haz, hzb⟩ := hne
    have hab : (![a] : Fin 1 → ℝ) < ![b] := fin_one_lt_iff.mpr (haz.trans hzb)
    have heq : {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo a b} = Set.Ioo ![a] ![b] := by
      ext t; simp [Set.mem_Ioo, fin_one_lt_iff]
    exact heq ▸ ⟨isSemialgebraic_Ioo_fin_one ![a] ![b], realSemialgebraicEulerChar_Ioo hab⟩

end OneDimRays

section FiberFormulas

/-- Finite `Finset`-indexed union closure for `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_biUnion_finset {ι : Type*} {n : ℕ} (I : Finset ι)
    {A : ι → Set (Fin n → ℝ)} (hsemi : ∀ i ∈ I, IsSemialgebraic (A i)) :
    IsSemialgebraic (⋃ i ∈ I, A i) := by
  simpa using IsSemialgebraic.biUnion I.finite_toSet (by simpa using hsemi)

/-- Finite additivity of `TauCeti.realSemialgebraicEulerChar` across a `Finset`-indexed family of
pairwise-disjoint semialgebraic sets. -/
theorem realSemialgebraicEulerChar_biUnion_finset {ι : Type*} {n : ℕ} (I : Finset ι)
    {A : ι → Set (Fin n → ℝ)} (hsemi : ∀ i ∈ I, IsSemialgebraic (A i))
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    realSemialgebraicEulerChar (⋃ i ∈ I, A i) =
      ∑ i ∈ I, realSemialgebraicEulerChar (A i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hsemi_s : ∀ i ∈ s, IsSemialgebraic (A i) :=
      fun i hi ↦ hsemi i (Finset.mem_insert_of_mem hi)
    have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s))
    have hdisj_i₀ : Disjoint (A i₀) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj (Finset.mem_insert_self i₀ s)
        (Finset.mem_insert_of_mem hj) (fun heq ↦ hi₀ (heq ▸ hj))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi₀,
      (hsemi i₀ (Finset.mem_insert_self i₀ s)).realSemialgebraicEulerChar_union_of_disjoint
        (isSemialgebraic_biUnion_finset s hsemi_s) hdisj_i₀, ih hsemi_s hdisj_s]

/-- Invariance of `TauCeti.realSemialgebraicEulerChar` under `finCongr` coordinate casts. -/
theorem realSemialgebraicEulerChar_preimage_finCongr {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (S : Set (Fin n₁ → ℝ)) :
    realSemialgebraicEulerChar
      ((fun z : Fin n₂ → ℝ ↦ z ∘ (finCongr h : Fin n₁ → Fin n₂)) ⁻¹' S) =
      realSemialgebraicEulerChar S := by
  subst h; rfl

private lemma isSemialgebraic_append_left {d m : ℕ} {S : Set (Fin (d + m) → ℝ)}
    (hS : IsSemialgebraic S) (y : Fin m → ℝ) :
    IsSemialgebraic {x : Fin d → ℝ | Fin.append x y ∈ S} := by
  convert hS.preimage_eval (Fin.addCases (fun i ↦ X i) (fun j ↦ C (y j))) using 1
  ext x
  have hfun : (fun k ↦ eval x (Fin.addCases (fun i ↦ X i) (fun j ↦ C (y j)) k)) =
      Fin.append x y := by
    funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  simp [Set.mem_preimage, hfun]

private lemma isSemialgebraic_append_right {d m : ℕ} {S : Set (Fin (d + m) → ℝ)}
    (hS : IsSemialgebraic S) (x : Fin d → ℝ) :
    IsSemialgebraic {y : Fin m → ℝ | Fin.append x y ∈ S} := by
  convert hS.preimage_eval (Fin.addCases (fun i ↦ C (x i)) (fun j ↦ X j)) using 1
  ext y
  have hfun : (fun k ↦ eval y (Fin.addCases (fun i ↦ C (x i)) (fun j ↦ X j) k)) =
      Fin.append x y := by
    funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  simp [Set.mem_preimage, hfun]

private lemma sector_fiber_not_subsingleton {k : ℕ} {c : Fin k → ℝ} (hc : StrictMono c)
    (j : Fin (k + 1)) :
    ¬ {t : ℝ | ((), t) ∈ sectorSet (fun i (_ : Unit) ↦ c i) j}.Subsingleton := by
  intro hsub
  cases k with
  | zero =>
    have h01 : (0 : ℝ) = 1 := hsub (by simp) (by simp)
    norm_num at h01
  | succ r =>
    have hm : ∀ _ : Unit, Monotone fun i : Fin (r + 1) ↦ c i := fun _ ↦ hc.monotone
    cases j using Fin.cases with
    | zero =>
      have h1 : ((), c 0 - 1) ∈ sectorSet (fun i (_ : Unit) ↦ c i) 0 := by
        rw [sectorSet_zero hm]; dsimp; linarith
      have h2 : ((), c 0 - 2) ∈ sectorSet (fun i (_ : Unit) ↦ c i) 0 := by
        rw [sectorSet_zero hm]; dsimp; linarith
      linarith [hsub h1 h2]
    | succ j' =>
      cases j' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last] at hsub
        have h1 : ((), c (Fin.last r) + 1) ∈
            sectorSet (fun i (_ : Unit) ↦ c i) (Fin.last (r + 1)) := by
          rw [sectorSet_last hm]; dsimp; linarith
        have h2 : ((), c (Fin.last r) + 2) ∈
            sectorSet (fun i (_ : Unit) ↦ c i) (Fin.last (r + 1)) := by
          rw [sectorSet_last hm]; dsimp; linarith
        linarith [hsub h1 h2]
      | cast i =>
        have hlt := hc i.castSucc_lt_succ
        let u₁ := (2 * c i.castSucc + c i.succ) / 3
        let u₂ := (c i.castSucc + 2 * c i.succ) / 3
        have h1 : ((), u₁) ∈ sectorSet (fun r' (_ : Unit) ↦ c r') i.castSucc.succ := by
          rw [sectorSet_castSucc_succ hm i]; dsimp [u₁]; constructor <;> linarith
        have h2 : ((), u₂) ∈ sectorSet (fun r' (_ : Unit) ↦ c r') i.castSucc.succ := by
          rw [sectorSet_castSucc_succ hm i]; dsimp [u₂]; constructor <;> linarith
        have heq : u₁ = u₂ := hsub h1 h2
        dsimp [u₁, u₂] at heq; linarith

private lemma stackCell_euler_mul {m k : ℕ} {𝒞 : Set (Set (Fin (m + 1) → ℝ))}
    (h𝒞 : IsCAD (m + 1) 𝒞) {B : Set (Fin m → ℝ)}
    (hB :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsOMinimalCell m B)
    {θ : Fin k → B → ℝ} (hmono : ∀ x : B, StrictMono fun i ↦ θ i x)
    (hsub : stackCells B θ ⊆ 𝒞) {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ B)
    {E : Set (Fin (m + 1) → ℝ)} (hE : E ∈ stackCells B θ) :
    let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
    (Language.ring.sum Language.order).oMinimalCellEuler E =
      (Language.ring.sum Language.order).oMinimalCellEuler
        {t : Fin 1 → ℝ | Fin.cons (t 0) x₀ ∈ E} *
        (Language.ring.sum Language.order).oMinimalCellEuler B := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  dsimp only
  let c : Fin k → ℝ := fun i ↦ θ i ⟨x₀, hx₀⟩
  have hc : StrictMono c := hmono ⟨x₀, hx₀⟩
  let U0 : Set (Fin 0 → ℝ) := Set.univ
  let θ₀ : Fin k → U0 → ℝ := fun i _ ↦ c i
  have h𝒞₁ : IsCAD 1 (stackCells U0 θ₀) := isCAD_stackCells_const hc
  obtain ⟨ιB, hB_typed⟩ := hB
  obtain ⟨κ, hE_typed⟩ := h𝒞.isOMinimalCellDecomp.isOMinimalCell (hsub hE)
  have htail_E : Fin.tail '' E = B := image_tail_of_mem_stackCells hmono hE
  have htail_κ : Fin.tail κ = ιB :=
    (htail_E ▸ hE_typed.image_tail).eq_of_isTypedOMinimalCell hB_typed
  have hE_cons : (Language.ring.sum Language.order).IsTypedOMinimalCell
      (Fin.cons (κ 0) ιB) E := by rw [← htail_κ, Fin.cons_self_tail]; exact hE_typed
  let E₁ : Set (Fin 1 → ℝ) := {t : Fin 1 → ℝ | Fin.cons (t 0) x₀ ∈ E}
  rcases mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hE₁_eq : E₁ = cylinder U0 '' sectionSet θ₀ i := by
      ext t; simp only [E₁, Set.mem_ofPred_eq]
      rw [mem_image_cylinder, mem_image_cylinder]; simp [hx₀, θ₀, c, U0]
    have hE₁_mem : E₁ ∈ stackCells U0 θ₀ := hE₁_eq ▸ image_cylinder_sectionSet_mem_stackCells i
    have hx₀_tail : x₀ ∈ Fin.tail '' (cylinder B '' sectionSet θ i) := by rw [htail_E]; exact hx₀
    have hκ0 : κ 0 = false := by
      by_contra htrue
      rw [Bool.eq_true_of_not_eq_false htrue] at hE_cons
      exact fiber_infinite_of_cons_true hE_cons hx₀_tail
        ((Set.finite_singleton (c i)).subset fun t ht ↦
          (mem_sectionSet.mp (mem_image_cylinder.mp ht).2).symm)
    rw [hκ0] at hE_cons
    have hE₁_sin : E₁ = {![c i]} := by
      ext t; rw [hE₁_eq, mem_image_cylinder, Set.mem_singleton_iff, fin_one_eq_iff]
      simp [θ₀, c, U0, eq_comm]
    have hE₁_euler : (Language.ring.sum Language.order).oMinimalCellEuler E₁ = 1 := by
      rw [← realSemialgebraicEulerChar_eq_oMinimalCellEuler
        (h𝒞₁.isOMinimalCellDecomp.isOMinimalCell hE₁_mem), hE₁_sin,
        realSemialgebraicEulerChar_singleton]
    rw [show {t : Fin 1 → ℝ | Fin.cons (t 0) x₀ ∈ cylinder B '' sectionSet θ i} = E₁ from rfl,
      hE₁_euler, one_mul, hE_cons.oMinimalCellEuler_eq, hB_typed.oMinimalCellEuler_eq,
      cellTypeEuler_cons]; rfl
  · have hE₁_eq : E₁ = cylinder U0 '' sectorSet θ₀ j := by
      ext t; simp only [E₁, Set.mem_ofPred_eq]
      rw [mem_image_cylinder, mem_image_cylinder]; simp [hx₀, θ₀, c, U0]
    have hE₁_mem : E₁ ∈ stackCells U0 θ₀ := hE₁_eq ▸ image_cylinder_sectorSet_mem_stackCells j
    have hfib_eq : {t : ℝ | Fin.cons t x₀ ∈ cylinder B '' sectorSet θ j} =
        {t : ℝ | ((), t) ∈ sectorSet (fun r (_ : Unit) ↦ c r) j} := by
      ext t; simp only [Set.mem_ofPred_eq]; rw [mem_image_cylinder]; simp [hx₀, c]
    have hκ0 : κ 0 = true := by
      cases h0 : κ 0
      · rw [h0] at hE_cons
        exact False.elim (sector_fiber_not_subsingleton hc j
          (hfib_eq ▸ fiber_subsingleton_of_cons_false hE_cons x₀))
      · rfl
    rw [hκ0] at hE_cons
    obtain ⟨κ₁, hE₁_typed⟩ := h𝒞₁.isOMinimalCellDecomp.isOMinimalCell hE₁_mem
    have hE₁_cons : (Language.ring.sum Language.order).IsTypedOMinimalCell
        (Fin.cons (κ₁ 0) Fin.elim0) E₁ := by
      have hsub0 : Fin.tail κ₁ = Fin.elim0 := Subsingleton.elim _ _
      rw [← hsub0, Fin.cons_self_tail]; exact hE₁_typed
    have hfib₁_eq : {t : ℝ | Fin.cons t Fin.elim0 ∈ E₁} =
        {t : ℝ | ((), t) ∈ sectorSet (fun r (_ : Unit) ↦ c r) j} := by
      ext t; have hcons0 : (Fin.cons t Fin.elim0 : Fin 1 → ℝ) 0 = t := rfl
      simp only [E₁, Set.mem_ofPred_eq, hcons0]; rw [mem_image_cylinder]; simp [hx₀, c]
    have hκ₁0 : κ₁ 0 = true := by
      cases h0 : κ₁ 0
      · rw [h0] at hE₁_cons
        exact False.elim (sector_fiber_not_subsingleton hc j
          (hfib₁_eq ▸ fiber_subsingleton_of_cons_false hE₁_cons Fin.elim0))
      · rfl
    rw [hκ₁0] at hE₁_cons
    rw [show {t : Fin 1 → ℝ | Fin.cons (t 0) x₀ ∈ cylinder B '' sectorSet θ j} = E₁ from rfl,
      hE_cons.oMinimalCellEuler_eq, hB_typed.oMinimalCellEuler_eq, hE₁_cons.oMinimalCellEuler_eq,
      cellTypeEuler_cons, cellTypeEuler_cons, cellTypeEuler_zero]
    simp

/-- **1D cylindrical Fubini decomposition.** For every semialgebraic subset `S ⊆ ℝ^(m + 1)`, there
exists a cylindrical algebraic decomposition `ℬ` of `ℝ^m` on each cell `B` of which the vertical
fiber Euler characteristic `x ↦ χ({t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S})` takes a constant value
`c B`, with `χ(S) = ∑_{B ∈ ℬ} c B * χ(B)`. -/
theorem exists_isCAD_const_fiber_one {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsSemialgebraic S) :
    ∃ (ℬ : Set (Set (Fin m → ℝ))) (hℬ : IsCAD m ℬ) (c : Set (Fin m → ℝ) → ℤ),
      (∀ B ∈ ℬ, ∀ x ∈ B,
        realSemialgebraicEulerChar {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S} = c B) ∧
      realSemialgebraicEulerChar S =
        ∑ B ∈ hℬ.finite.toFinset, c B * realSemialgebraicEulerChar B := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  obtain ⟨𝒞, h𝒞, hadap⟩ := hS.exists_isCAD_subset_or_disjoint
  have h𝒞_full := h𝒞
  cases h𝒞 with
  | @succ _ ℬ k θ hℬ hθ =>
    let c : Set (Fin m → ℝ) → ℤ := fun B ↦
      ∑ E ∈ (finite_stackCells B (θ B)).toFinset.filter (· ⊆ S),
        (Language.ring.sum Language.order).oMinimalCellEuler E *
          (Language.ring.sum Language.order).oMinimalCellEuler B
    have hB_sq : ∀ B ∈ ℬ,
        (Language.ring.sum Language.order).oMinimalCellEuler B *
          (Language.ring.sum Language.order).oMinimalCellEuler B = 1 := fun B hB ↦ by
      rw [(hℬ.isOMinimalCellDecomp.isOMinimalCell hB).oMinimalCellEuler_eq_pow, ← pow_add,
        ← two_mul]; simp
    have hc_sum : ∀ B ∈ ℬ, c B * realSemialgebraicEulerChar B =
        ∑ E ∈ (finite_stackCells B (θ B)).toFinset.filter (· ⊆ S),
          (Language.ring.sum Language.order).oMinimalCellEuler E := fun B hB ↦ by
      rw [realSemialgebraicEulerChar_eq_oMinimalCellEuler
        (hℬ.isOMinimalCellDecomp.isOMinimalCell hB)]
      dsimp only [c]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun E _ ↦ by rw [mul_assoc, hB_sq B hB, mul_one]
    refine ⟨ℬ, hℬ, c, fun B hB x₀ hx₀ ↦ ?_, ?_⟩
    · let c₀ : Fin (k B) → ℝ := fun i ↦ θ B i ⟨x₀, hx₀⟩
      have hc₀ : StrictMono c₀ := (hθ B hB).strictMono ⟨x₀, hx₀⟩
      let U0 : Set (Fin 0 → ℝ) := Set.univ
      let θ₀ : Fin (k B) → U0 → ℝ := fun i _ ↦ c₀ i
      let 𝒞₁ : Set (Set (Fin 1 → ℝ)) := stackCells U0 θ₀
      have h𝒞₁ : IsCAD 1 𝒞₁ := isCAD_stackCells_const hc₀
      let Φ : Set (Fin (m + 1) → ℝ) → Set (Fin 1 → ℝ) :=
        fun E ↦ {t : Fin 1 → ℝ | Fin.cons (t 0) x₀ ∈ E}
      have hΦ_sec : ∀ i, Φ (cylinder B '' sectionSet (θ B) i) = cylinder U0 '' sectionSet θ₀ i :=
        fun i ↦ by
          ext t; simp only [Φ, Set.mem_ofPred_eq]
          rw [mem_image_cylinder, mem_image_cylinder]; simp [hx₀, θ₀, c₀, U0]
      have hΦ_sct : ∀ j, Φ (cylinder B '' sectorSet (θ B) j) = cylinder U0 '' sectorSet θ₀ j :=
        fun j ↦ by
          ext t; simp only [Φ, Set.mem_ofPred_eq]
          rw [mem_image_cylinder, mem_image_cylinder]; simp [hx₀, θ₀, c₀, U0]
      have hΦ_mem : ∀ E ∈ stackCells B (θ B), Φ E ∈ 𝒞₁ := fun E hE ↦
        (mem_stackCells.mp hE).elim
          (fun ⟨i, hi⟩ ↦ hi ▸ (hΦ_sec i).symm ▸ image_cylinder_sectionSet_mem_stackCells i)
          (fun ⟨j, hj⟩ ↦ hj ▸ (hΦ_sct j).symm ▸ image_cylinder_sectorSet_mem_stackCells j)
      have hΦ_surj : ∀ E₁ ∈ 𝒞₁, ∃ E ∈ stackCells B (θ B), Φ E = E₁ := fun E₁ hE₁ ↦
        (mem_stackCells.mp hE₁).elim
          (fun ⟨i, hi⟩ ↦ ⟨_, image_cylinder_sectionSet_mem_stackCells i, hi ▸ hΦ_sec i⟩)
          (fun ⟨j, hj⟩ ↦ ⟨_, image_cylinder_sectorSet_mem_stackCells j, hj ▸ hΦ_sct j⟩)
      have hΦ_inj : Set.InjOn Φ (stackCells B (θ B)) := fun E₁ hE₁ E₂ hE₂ heq ↦ by
        obtain ⟨t₀, ht₀⟩ := (h𝒞₁.isConnected (hΦ_mem E₁ hE₁)).nonempty
        have ht₀' : t₀ ∈ Φ E₂ := heq ▸ ht₀
        by_contra hne
        exact (pairwiseDisjoint_stackCells (fun x ↦ ((hθ B hB).strictMono x).injective)
          hE₁ hE₂ hne).le_bot ⟨ht₀, ht₀'⟩
      have hsub_𝒞 : stackCells B (θ B) ⊆ ⋃ C ∈ ℬ, stackCells C (θ C) :=
        fun E hE ↦ Set.mem_iUnion₂.mpr ⟨B, hB, hE⟩
      have hadap₁ : IsAdaptedCellDecomp 𝒞₁ (Φ S) := fun E₁ hE₁ ↦ by
        obtain ⟨E, hE, rfl⟩ := hΦ_surj E₁ hE₁
        exact (hadap E (hsub_𝒞 hE)).elim (fun hs ↦ Or.inl fun _ ht ↦ hs ht) fun hd ↦
          Or.inr (Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ Set.disjoint_left.mp hd ht₁ ht₂)
      have hsub_iff : ∀ E ∈ stackCells B (θ B), Φ E ⊆ Φ S ↔ E ⊆ S := fun E hE ↦
        ⟨fun hs ↦ (hadap E (hsub_𝒞 hE)).resolve_right fun hd ↦
          let ⟨t₀, ht₀⟩ := (h𝒞₁.isConnected (hΦ_mem E hE)).nonempty
          Set.disjoint_left.mp hd ht₀ (hs ht₀), fun hs _ ht ↦ hs ht⟩
      rw [(hS.preimage_cons_right x₀).realSemialgebraicEulerChar_eq_cad h𝒞₁ hadap₁]; dsimp only
      rw [decompEulerChar_eq_sum_filter h𝒞₁.finite (Φ S)]
      have himg_filt : h𝒞₁.finite.toFinset.filter (· ⊆ Φ S) =
          ((finite_stackCells B (θ B)).toFinset.filter (· ⊆ S)).image Φ := by
        ext E₁; simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_image]
        refine ⟨fun ⟨hE₁, hsub⟩ ↦ ?_, fun ⟨E, ⟨hE, hsub⟩, hEq⟩ ↦
          hEq ▸ ⟨hΦ_mem E hE, (hsub_iff E hE).mpr hsub⟩⟩
        obtain ⟨E, hE, hEq⟩ := hΦ_surj E₁ hE₁
        exact ⟨E, ⟨hE, (hsub_iff E hE).mp (hEq ▸ hsub)⟩, hEq⟩
      rw [himg_filt, Finset.sum_image fun E₁ h₁ E₂ h₂ h ↦ hΦ_inj
        ((finite_stackCells B (θ B)).mem_toFinset.mp (Finset.mem_filter.mp h₁).1)
        ((finite_stackCells B (θ B)).mem_toFinset.mp (Finset.mem_filter.mp h₂).1) h]
      dsimp only [c]; refine Finset.sum_congr rfl fun E hEf ↦ ?_
      have hE := (finite_stackCells B (θ B)).mem_toFinset.mp (Finset.mem_filter.mp hEf).1
      have hm := stackCell_euler_mul h𝒞_full (hℬ.isOMinimalCellDecomp.isOMinimalCell hB)
        (hθ B hB).strictMono hsub_𝒞 hx₀ hE
      dsimp only at hm; rw [hm, mul_assoc, hB_sq B hB, mul_one]
    · rw [hS.realSemialgebraicEulerChar_eq_cad h𝒞_full hadap]; dsimp only
      rw [decompEulerChar_eq_sum_filter h𝒞_full.finite S]
      have hbiUnion : h𝒞_full.finite.toFinset.filter (· ⊆ S) =
          hℬ.finite.toFinset.biUnion fun B ↦
            (finite_stackCells B (θ B)).toFinset.filter (· ⊆ S) := by
        ext E
        simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_biUnion, Set.mem_iUnion₂]
        exact ⟨fun ⟨⟨B, hB, hEB⟩, hES⟩ ↦ ⟨B, hB, hEB, hES⟩,
          fun ⟨B, hB, hEB, hES⟩ ↦ ⟨⟨B, hB, hEB⟩, hES⟩⟩
      have hdisj : (hℬ.finite.toFinset : Set (Set (Fin m → ℝ))).PairwiseDisjoint
          fun B ↦ (finite_stackCells B (θ B)).toFinset.filter (· ⊆ S) :=
        fun B₁ hB₁ B₂ hB₂ hne ↦ Finset.disjoint_left.mpr fun E hE₁ hE₂ ↦ hne <|
          (image_tail_of_mem_stackCells
            (hθ B₁ (hℬ.finite.mem_toFinset.mp hB₁)).strictMono
            ((finite_stackCells B₁ _).mem_toFinset.mp (Finset.mem_filter.mp hE₁).1)).symm.trans
          (image_tail_of_mem_stackCells
            (hθ B₂ (hℬ.finite.mem_toFinset.mp hB₂)).strictMono
            ((finite_stackCells B₂ _).mem_toFinset.mp (Finset.mem_filter.mp hE₂).1))
      rw [hbiUnion, Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun B hBf ↦ (hc_sum B (hℬ.finite.mem_toFinset.mp hBf)).symm

private lemma sum_cad_refinement_const {m : ℕ} {ℬ₁ ℬ : Set (Set (Fin m → ℝ))}
    (hℬ₁ : IsCAD m ℬ₁) (hℬ : IsCAD m ℬ) (href : ∀ B₁ ∈ ℬ₁, IsAdaptedCellDecomp ℬ B₁)
    {c : Set (Fin m → ℝ) → ℤ} {f : (Fin m → ℝ) → ℤ} (hf : ∀ B₁ ∈ ℬ₁, ∀ y ∈ B₁, f y = c B₁)
    (y₀ : ∀ B ∈ ℬ, Fin m → ℝ) (hy₀ : ∀ B (hB : B ∈ ℬ), y₀ B hB ∈ B) :
    ∑ B₁ ∈ hℬ₁.finite.toFinset, c B₁ * realSemialgebraicEulerChar B₁ =
      ∑ B ∈ hℬ.finite.toFinset.attach,
        f (y₀ B.1 (hℬ.finite.mem_toFinset.mp B.2)) * realSemialgebraicEulerChar B.1 := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have hB₁_sum : ∀ B₁ ∈ hℬ₁.finite.toFinset,
      c B₁ * realSemialgebraicEulerChar B₁ =
        ∑ B ∈ hℬ.finite.toFinset.attach.filter (fun B ↦ B.1 ⊆ B₁),
          f (y₀ B.1 (hℬ.finite.mem_toFinset.mp B.2)) * realSemialgebraicEulerChar B.1 :=
    fun B₁ hB₁f ↦ by
      have hB₁ : B₁ ∈ ℬ₁ := hℬ₁.finite.mem_toFinset.mp hB₁f
      rw [(hℬ₁.isSemialgebraic hB₁).realSemialgebraicEulerChar_eq_cad hℬ (href B₁ hB₁)]
      dsimp only
      rw [decompEulerChar_eq_sum_filter hℬ.finite B₁, Finset.mul_sum, Finset.sum_filter,
        ← Finset.sum_attach, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hB_mem : B.1 ∈ ℬ := hℬ.finite.mem_toFinset.mp B.2
      split_ifs with hsub
      · rw [hf B₁ hB₁ _ (hsub (hy₀ B.1 hB_mem)),
          realSemialgebraicEulerChar_eq_oMinimalCellEuler
            (hℬ.isOMinimalCellDecomp.isOMinimalCell hB_mem)]
      · rfl
  rw [Finset.sum_congr rfl hB₁_sum]
  have hdisj : (hℬ₁.finite.toFinset : Set (Set (Fin m → ℝ))).PairwiseDisjoint
      fun B₁ ↦ hℬ.finite.toFinset.attach.filter (fun B ↦ B.1 ⊆ B₁) :=
    fun B₁ hB₁ B₂ hB₂ hne ↦ Finset.disjoint_left.mpr fun B h₁ h₂ ↦ by
      have hB_mem : B.1 ∈ ℬ := hℬ.finite.mem_toFinset.mp B.2
      exact (hℬ₁.isPartition.pairwiseDisjoint (hℬ₁.finite.mem_toFinset.mp hB₁)
        (hℬ₁.finite.mem_toFinset.mp hB₂) hne).le_bot
        ⟨(Finset.mem_filter.mp h₁).2 (hy₀ B.1 hB_mem),
          (Finset.mem_filter.mp h₂).2 (hy₀ B.1 hB_mem)⟩
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext B
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach,
    true_and, Finite.mem_toFinset]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hB_mem : B.1 ∈ ℬ := hℬ.finite.mem_toFinset.mp B.2
  obtain ⟨B₁, hB₁, hyB₁⟩ := Set.mem_sUnion.mp
    (hℬ₁.isPartition.sUnion_eq_univ ▸ Set.mem_univ (y₀ B.1 hB_mem))
  exact ⟨B₁, hB₁, (href B₁ hB₁ B.1 hB_mem).resolve_right
    fun hd ↦ Set.disjoint_left.mp hd (hy₀ B.1 hB_mem) hyB₁⟩

private lemma euler_eq_mul_of_cad_const {m : ℕ} {B₀ : Set (Fin m → ℝ)} (hB₀ : IsSemialgebraic B₀)
    {ℬ₁ : Set (Set (Fin m → ℝ))} (hℬ₁ : IsCAD m ℬ₁) {c₁ : Set (Fin m → ℝ) → ℤ}
    {f : (Fin m → ℝ) → ℤ} (hf : ∀ B₁ ∈ ℬ₁, ∀ y ∈ B₁, f y = c₁ B₁) {c : ℤ}
    (hconst : ∀ y ∈ B₀, f y = c) (hzero : ∀ y ∉ B₀, f y = 0) :
    ∑ B₁ ∈ hℬ₁.finite.toFinset, c₁ B₁ * realSemialgebraicEulerChar B₁ =
      c * realSemialgebraicEulerChar B₀ := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  obtain ⟨ℬ₂, hℬ₂, hadap₂⟩ := hB₀.exists_isCAD_subset_or_disjoint
  obtain ⟨ℬ, hℬ, href₁, href₂⟩ := hℬ₁.exists_common_refinement hℬ₂
  have hadap_B₀ : IsAdaptedCellDecomp ℬ B₀ := fun B hB ↦ by
    obtain ⟨y, hyB⟩ := (hℬ.isConnected hB).nonempty
    obtain ⟨B₂, hB₂, hyB₂⟩ := Set.mem_sUnion.mp (hℬ₂.isPartition.sUnion_eq_univ ▸ Set.mem_univ y)
    have hBB₂ : B ⊆ B₂ := (href₂ B₂ hB₂ B hB).resolve_right
      fun hd ↦ Set.disjoint_left.mp hd hyB hyB₂
    exact (hadap₂ B₂ hB₂).elim (fun hs ↦ Or.inl (hBB₂.trans hs))
      fun hd ↦ Or.inr (hd.mono_left hBB₂)
  let y₀ : ∀ B ∈ ℬ, Fin m → ℝ := fun B hB ↦ (hℬ.isConnected hB).nonempty.some
  have hy₀ : ∀ B (hB : B ∈ ℬ), y₀ B hB ∈ B := fun B hB ↦ (hℬ.isConnected hB).nonempty.some_mem
  rw [sum_cad_refinement_const hℬ₁ hℬ href₁ hf y₀ hy₀,
    hB₀.realSemialgebraicEulerChar_eq_cad hℬ hadap_B₀]
  dsimp only
  conv_rhs => rw [decompEulerChar_eq_sum_filter hℬ.finite B₀, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hB_mem : B.1 ∈ ℬ := hℬ.finite.mem_toFinset.mp B.2
  rw [← realSemialgebraicEulerChar_eq_oMinimalCellEuler
    (hℬ.isOMinimalCellDecomp.isOMinimalCell hB_mem)]
  split_ifs with hBB₀
  · rw [hconst _ (hBB₀ (hy₀ B.1 hB_mem))]
  · rw [hzero _ (Set.disjoint_left.mp
      ((hadap_B₀ B.1 hB_mem).resolve_left hBB₀) (hy₀ B.1 hB_mem)), zero_mul]

/-- **1D constant-fiber product formula.** If `S ⊆ ℝ^(m+1)` and `B₀ ⊆ ℝ^m` are semialgebraic,
`Fin.tail '' S ⊆ B₀`, and every vertical fiber `{t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S}` over
`x ∈ B₀` has Euler characteristic `c`, then `χ(S) = c * χ(B₀)`. -/
theorem realSemialgebraicEulerChar_const_fiber_one {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    {B₀ : Set (Fin m → ℝ)} {c : ℤ} (hS : IsSemialgebraic S) (hB₀ : IsSemialgebraic B₀)
    (hsub : ∀ z ∈ S, Fin.tail z ∈ B₀)
    (hconst : ∀ x ∈ B₀, realSemialgebraicEulerChar {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S} = c) :
    realSemialgebraicEulerChar S = c * realSemialgebraicEulerChar B₀ := by
  obtain ⟨ℬ₁, hℬ₁, c₁, hc₁, hS_sum⟩ := exists_isCAD_const_fiber_one hS
  rw [hS_sum]
  refine euler_eq_mul_of_cad_const hB₀ hℬ₁ hc₁ hconst fun x hx ↦ ?_
  have hemp : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ hx (hsub _ ht)
  rw [hemp, realSemialgebraicEulerChar_empty]

/-- **1D fiberwise equality criterion.** Two semialgebraic sets `S₁, S₂ ⊆ ℝ^(m+1)` whose vertical
fibers over every `x ∈ ℝ^m` have equal Euler characteristic satisfy `χ(S₁) = χ(S₂)`. -/
theorem realSemialgebraicEulerChar_eq_of_fiber_eq_one {m : ℕ} {S₁ S₂ : Set (Fin (m + 1) → ℝ)}
    (hS₁ : IsSemialgebraic S₁) (hS₂ : IsSemialgebraic S₂)
    (hfib : ∀ x : Fin m → ℝ,
      realSemialgebraicEulerChar {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S₁} =
        realSemialgebraicEulerChar {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ S₂}) :
    realSemialgebraicEulerChar S₁ = realSemialgebraicEulerChar S₂ := by
  classical
  obtain ⟨ℬ₁, hℬ₁, c₁, hc₁, hsum₁⟩ := exists_isCAD_const_fiber_one hS₁
  obtain ⟨ℬ₂, hℬ₂, c₂, hc₂, hsum₂⟩ := exists_isCAD_const_fiber_one hS₂
  obtain ⟨ℬ, hℬ, href₁, href₂⟩ := hℬ₁.exists_common_refinement hℬ₂
  let y₀ : ∀ B ∈ ℬ, Fin m → ℝ := fun B hB ↦ (hℬ.isConnected hB).nonempty.some
  have hy₀ : ∀ B (hB : B ∈ ℬ), y₀ B hB ∈ B := fun B hB ↦ (hℬ.isConnected hB).nonempty.some_mem
  rw [hsum₁, sum_cad_refinement_const hℬ₁ hℬ href₁ hc₁ y₀ hy₀,
    hsum₂, sum_cad_refinement_const hℬ₂ hℬ href₂ hc₂ y₀ hy₀]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [hfib]

private lemma exists_common_cad_finset {ι : Type*} {m : ℕ} (I : Finset ι)
    {ℬ_fam : ι → Set (Set (Fin m → ℝ))} (hcad : ∀ i ∈ I, IsCAD m (ℬ_fam i)) :
    ∃ ℬ : Set (Set (Fin m → ℝ)), IsCAD m ℬ ∧
      ∀ i ∈ I, ∀ B₀ ∈ ℬ_fam i, IsAdaptedCellDecomp ℬ B₀ := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨{Set.univ}, isCAD_singleton_univ m, fun _ h ↦ False.elim (by simp at h)⟩
  | insert i₀ s hi₀ ih =>
    obtain ⟨ℬ_s, hℬ_s, href_s⟩ := ih (fun i hi ↦ hcad i (Finset.mem_insert_of_mem hi))
    obtain ⟨ℬ, hℬ, href_i₀, href_rest⟩ :=
      (hcad i₀ (Finset.mem_insert_self i₀ s)).exists_common_refinement hℬ_s
    refine ⟨ℬ, hℬ, fun i hi B₀ hB₀ E hE ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi_s
    · exact href_i₀ B₀ hB₀ E hE
    · obtain ⟨x, hxE⟩ := (hℬ.isConnected hE).nonempty
      obtain ⟨B_s, hB_s, hxB_s⟩ :=
        Set.mem_sUnion.mp (hℬ_s.isPartition.sUnion_eq_univ ▸ Set.mem_univ x)
      have hsub : E ⊆ B_s := (href_rest B_s hB_s E hE).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hxE hxB_s
      exact (href_s i hi_s B₀ hB₀ B_s hB_s).elim
        (fun hs ↦ Or.inl (hsub.trans hs)) fun hd ↦ Or.inr (hd.mono_left hsub)

private lemma cons_append_comp_finCongr {d m : ℕ} (t : ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    (Fin.cons t (Fin.append x y)) ∘ finCongr (Nat.succ_add d m) =
      Fin.append (Fin.cons t x) y := by
  funext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · cases i using Fin.cases with
    | zero =>
      have h0 : finCongr (Nat.succ_add d m) (Fin.castAdd m (0 : Fin (d + 1))) = 0 := by ext; simp
      simp [Function.comp_apply, h0]
    | succ i' =>
      have hs : finCongr (Nat.succ_add d m) (Fin.castAdd m i'.succ) = (Fin.castAdd m i').succ := by
        ext; simp
      simp [Function.comp_apply, hs]
  · have hn : finCongr (Nat.succ_add d m) (Fin.natAdd (d + 1) j) = (Fin.natAdd d j).succ := by
      ext; simp [Nat.succ_add]
    simp [Function.comp_apply, hn]

/-- **Cylindrical Fubini decomposition over `ℝ^m`.** For every semialgebraic subset
`S ⊆ ℝ^(d + m)`, there exists a cylindrical algebraic decomposition `ℬ` of `ℝ^m` on each cell `B`
of which the fiber Euler characteristic `y ↦ χ({x : Fin d → ℝ | Fin.append x y ∈ S})` takes a
constant value `c B`, with `χ(S) = ∑_{B ∈ ℬ} c B * χ(B)`. -/
theorem exists_isCAD_const_fiber_eulerChar (d : ℕ) {m : ℕ} {S : Set (Fin (d + m) → ℝ)}
    (hS : IsSemialgebraic S) :
    ∃ (ℬ : Set (Set (Fin m → ℝ))) (hℬ : IsCAD m ℬ) (c : Set (Fin m → ℝ) → ℤ),
      (∀ B ∈ ℬ, ∀ y ∈ B,
        realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ S} = c B) ∧
      realSemialgebraicEulerChar S =
        ∑ B ∈ hℬ.finite.toFinset, c B * realSemialgebraicEulerChar B := by
  classical
  induction d with
  | zero =>
    let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
    let e0 : Fin (0 + m) ≃ Fin m := finCongr (Nat.zero_add m)
    let S' : Set (Fin m → ℝ) := (fun y : Fin m → ℝ ↦ y ∘ e0) ⁻¹' S
    have hS' : IsSemialgebraic S' := hS.preimage_comp e0
    obtain ⟨ℬ, hℬ, hadap⟩ := hS'.exists_isCAD_subset_or_disjoint
    let c : Set (Fin m → ℝ) → ℤ := fun B ↦ if B ⊆ S' then 1 else 0
    have happ0 : ∀ (x : Fin 0 → ℝ) (y : Fin m → ℝ), Fin.append x y = y ∘ e0 := fun x y ↦ by
      funext r
      have hr : r = Fin.natAdd 0 (e0 r) := by ext; simp [e0]
      conv_lhs => rw [hr, Fin.append_right]
      rfl
    refine ⟨ℬ, hℬ, c, fun B hB y hy ↦ ?_, ?_⟩
    · by_cases hBS' : B ⊆ S'
      · have huniv : {x : Fin 0 → ℝ | Fin.append x y ∈ S} = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ by rw [Set.mem_ofPred_eq, happ0]; exact hBS' hy
        simp [c, hBS', huniv]
      · have hy_not : y ∉ S' := Set.disjoint_left.mp ((hadap B hB).resolve_left hBS') hy
        have hemp : {x : Fin 0 → ℝ | Fin.append x y ∈ S} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
            hy_not (by change y ∘ e0 ∈ S; rwa [← happ0 x y])
        simp [c, hBS', hemp]
    · rw [← realSemialgebraicEulerChar_preimage_finCongr (Nat.zero_add m) S,
        hS'.realSemialgebraicEulerChar_eq_cad hℬ hadap]
      dsimp only
      rw [decompEulerChar_eq_sum_filter hℬ.finite S', Finset.sum_filter]
      refine Finset.sum_congr rfl fun B hBf ↦ ?_
      rw [realSemialgebraicEulerChar_eq_oMinimalCellEuler
        (hℬ.isOMinimalCellDecomp.isOMinimalCell (hℬ.finite.mem_toFinset.mp hBf))]
      dsimp only [c]; split_ifs <;> simp
  | succ d ih =>
    let e : Fin ((d + 1) + m) ≃ Fin ((d + m) + 1) := finCongr (Nat.succ_add d m)
    let S' : Set (Fin ((d + m) + 1) → ℝ) := (fun w ↦ w ∘ e) ⁻¹' S
    have hS' : IsSemialgebraic S' := hS.preimage_comp e
    obtain ⟨𝒟, h𝒟, a, ha, hS'_sum⟩ := exists_isCAD_const_fiber_one hS'
    choose ℬ_E hℬ_E b_E hb_E hE_sum using fun E : h𝒟.finite.toFinset ↦
      ih (h𝒟.isSemialgebraic (h𝒟.finite.mem_toFinset.mp E.2))
    obtain ⟨ℬ, hℬ, href⟩ := exists_common_cad_finset h𝒟.finite.toFinset.attach
      (ℬ_fam := ℬ_E) (fun E _ ↦ hℬ_E E)
    let y₀ : ∀ B ∈ ℬ, Fin m → ℝ := fun B hB ↦ (hℬ.isConnected hB).nonempty.some
    have hy₀ : ∀ B (hB : B ∈ ℬ), y₀ B hB ∈ B := fun B hB ↦ (hℬ.isConnected hB).nonempty.some_mem
    have hfib_formula : ∀ y : Fin m → ℝ,
        realSemialgebraicEulerChar {u : Fin (d + 1) → ℝ | Fin.append u y ∈ S} =
          ∑ E ∈ h𝒟.finite.toFinset,
            a E * realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ E} := fun y ↦ by
      let Ey : Set (Fin (d + m) → ℝ) → Set (Fin d → ℝ) :=
        fun E ↦ {x : Fin d → ℝ | Fin.append x y ∈ E}
      let FyE : Set (Fin (d + m) → ℝ) → Set (Fin (d + 1) → ℝ) :=
        fun E ↦ {u : Fin (d + 1) → ℝ | Fin.tail u ∈ Ey E ∧ Fin.append u y ∈ S}
      have hFy_eq : {u : Fin (d + 1) → ℝ | Fin.append u y ∈ S} =
          ⋃ E ∈ h𝒟.finite.toFinset, FyE E := by
        ext u; simp only [FyE, Ey, Set.mem_iUnion, Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨fun hu ↦ ?_, fun ⟨_, _, _, hu⟩ ↦ hu⟩
        obtain ⟨E, hE, huE⟩ := Set.mem_sUnion.mp
          (h𝒟.isPartition.sUnion_eq_univ ▸ Set.mem_univ (Fin.append (Fin.tail u) y))
        exact ⟨E, hE, huE, hu⟩
      have hFyE_semi : ∀ E ∈ h𝒟.finite.toFinset, IsSemialgebraic (FyE E) := fun E hEf ↦
        ((isSemialgebraic_append_left (h𝒟.isSemialgebraic (h𝒟.finite.mem_toFinset.mp hEf))
          y).preimage_tail).inter (isSemialgebraic_append_left hS y)
      have hFyE_disj : (h𝒟.finite.toFinset : Set (Set (Fin (d + m) → ℝ))).PairwiseDisjoint FyE :=
        fun E₁ hE₁ E₂ hE₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
          (h𝒟.isPartition.pairwiseDisjoint (h𝒟.finite.mem_toFinset.mp hE₁)
            (h𝒟.finite.mem_toFinset.mp hE₂) hne).le_bot ⟨hu₁.1, hu₂.1⟩
      rw [hFy_eq, realSemialgebraicEulerChar_biUnion_finset h𝒟.finite.toFinset hFyE_semi hFyE_disj]
      refine Finset.sum_congr rfl fun E hEf ↦ ?_
      have hE : E ∈ 𝒟 := h𝒟.finite.mem_toFinset.mp hEf
      refine realSemialgebraicEulerChar_const_fiber_one (hFyE_semi E hEf)
        (isSemialgebraic_append_left (h𝒟.isSemialgebraic hE) y) (fun _ hu ↦ hu.1) fun x hx ↦ ?_
      have hfib_eq : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ FyE E} =
          {t : Fin 1 → ℝ | Fin.cons (t 0) (Fin.append x y) ∈ S'} := by
        ext t; simp only [FyE, Ey, S', Set.mem_ofPred_eq, Set.mem_preimage, Fin.tail_cons]
        rw [cons_append_comp_finCongr (t 0) x y]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
      rw [hfib_eq, ha E hE (Fin.append x y) hx]
    have hconst_B : ∀ E : h𝒟.finite.toFinset, ∀ B (hB : B ∈ ℬ), ∀ y ∈ B,
        realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ E.1} =
          realSemialgebraicEulerChar
            {x : Fin d → ℝ | Fin.append x (y₀ B hB) ∈ E.1} := fun E B hB y hy ↦ by
      obtain ⟨B_E, hB_E_mem, hy0_BE⟩ := Set.mem_sUnion.mp
        ((hℬ_E E).isPartition.sUnion_eq_univ ▸ Set.mem_univ (y₀ B hB))
      have hsub : B ⊆ B_E := (href E (Finset.mem_attach _ _) B_E hB_E_mem B hB).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd (hy₀ B hB) hy0_BE
      rw [hb_E E B_E hB_E_mem y (hsub hy), hb_E E B_E hB_E_mem (y₀ B hB) hy0_BE]
    let c : Set (Fin m → ℝ) → ℤ := fun B ↦
      if hB : B ∈ ℬ then
        ∑ E ∈ h𝒟.finite.toFinset,
          a E * realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x (y₀ B hB) ∈ E}
      else 0
    refine ⟨ℬ, hℬ, c, fun B hB y hy ↦ ?_, ?_⟩
    · simp only [c, hB, ↓reduceDIte]
      rw [hfib_formula y]
      conv_lhs => rw [← Finset.sum_attach]
      conv_rhs => rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun E _ ↦ by rw [hconst_B E B hB y hy]
    · rw [← realSemialgebraicEulerChar_preimage_finCongr (Nat.succ_add d m) S, hS'_sum,
        ← Finset.sum_attach]
      have hterm : ∀ E ∈ h𝒟.finite.toFinset.attach,
          a E.1 * realSemialgebraicEulerChar E.1 =
            ∑ B ∈ hℬ.finite.toFinset.attach,
              a E.1 * realSemialgebraicEulerChar
                {x : Fin d → ℝ | Fin.append x (y₀ B.1 (hℬ.finite.mem_toFinset.mp B.2)) ∈ E.1} *
                realSemialgebraicEulerChar B.1 := fun E _ ↦ by
        rw [hE_sum E, sum_cad_refinement_const (hℬ_E E) hℬ
          (href E (Finset.mem_attach _ _)) (hb_E E) y₀ hy₀, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      conv_rhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hB : B.1 ∈ ℬ := hℬ.finite.mem_toFinset.mp B.2
      simp only [c, hB, ↓reduceDIte, Finset.sum_mul]
      exact Finset.sum_attach h𝒟.finite.toFinset fun E ↦
        a E * realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x (y₀ B.1 hB) ∈ E} *
          realSemialgebraicEulerChar B.1

/-- **Multi-dimensional constant-fiber product formula.** If `S ⊆ ℝ^(d + m)` and `B₀ ⊆ ℝ^m` are
semialgebraic, `(fun j ↦ z (Fin.natAdd d j)) ∈ B₀` for all `z ∈ S`, and every fiber
`{x : Fin d → ℝ | Fin.append x y ∈ S}` over `y ∈ B₀` has Euler characteristic `c`, then
`χ(S) = c * χ(B₀)`. -/
theorem realSemialgebraicEulerChar_const_fiber {d m : ℕ} {S : Set (Fin (d + m) → ℝ)}
    {B₀ : Set (Fin m → ℝ)} {c : ℤ} (hS : IsSemialgebraic S) (hB₀ : IsSemialgebraic B₀)
    (hsub : ∀ z ∈ S, (fun j ↦ z (Fin.natAdd d j)) ∈ B₀)
    (hconst : ∀ y ∈ B₀, realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ S} = c) :
    realSemialgebraicEulerChar S = c * realSemialgebraicEulerChar B₀ := by
  obtain ⟨ℬ₁, hℬ₁, c₁, hc₁, hS_sum⟩ := exists_isCAD_const_fiber_eulerChar d hS
  rw [hS_sum]
  refine euler_eq_mul_of_cad_const hB₀ hℬ₁ hc₁ hconst fun y hy ↦ ?_
  have hemp : {x : Fin d → ℝ | Fin.append x y ∈ S} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy (by simpa using hsub _ hx)
  rw [hemp, realSemialgebraicEulerChar_empty]

/-- **Fiberwise equality criterion for semialgebraic Euler characteristic.** Two semialgebraic
subsets `S₁, S₂ ⊆ ℝ^(d + m)` whose `d`-dimensional fibers over every `y ∈ ℝ^m` have equal Euler
characteristic satisfy `χ(S₁) = χ(S₂)`. -/
theorem realSemialgebraicEulerChar_eq_of_fiber_eq {d m : ℕ} {S₁ S₂ : Set (Fin (d + m) → ℝ)}
    (hS₁ : IsSemialgebraic S₁) (hS₂ : IsSemialgebraic S₂)
    (hfib : ∀ y : Fin m → ℝ,
      realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ S₁} =
        realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ S₂}) :
    realSemialgebraicEulerChar S₁ = realSemialgebraicEulerChar S₂ := by
  classical
  obtain ⟨ℬ₁, hℬ₁, c₁, hc₁, hsum₁⟩ := exists_isCAD_const_fiber_eulerChar d hS₁
  obtain ⟨ℬ₂, hℬ₂, c₂, hc₂, hsum₂⟩ := exists_isCAD_const_fiber_eulerChar d hS₂
  obtain ⟨ℬ, hℬ, href₁, href₂⟩ := hℬ₁.exists_common_refinement hℬ₂
  let y₀ : ∀ B ∈ ℬ, Fin m → ℝ := fun B hB ↦ (hℬ.isConnected hB).nonempty.some
  have hy₀ : ∀ B (hB : B ∈ ℬ), y₀ B hB ∈ B := fun B hB ↦ (hℬ.isConnected hB).nonempty.some_mem
  rw [hsum₁, sum_cad_refinement_const hℬ₁ hℬ href₁ hc₁ y₀ hy₀,
    hsum₂, sum_cad_refinement_const hℬ₂ hℬ href₂ hc₂ y₀ hy₀]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [hfib]

/-- If every `d`-dimensional fiber of a semialgebraic subset `S ⊆ ℝ^(d + m)` over `y ∈ ℝ^m` has
Euler characteristic `0`, then `χ(S) = 0`. -/
theorem realSemialgebraicEulerChar_eq_zero_of_fiber_eq_zero {d m : ℕ}
    {S : Set (Fin (d + m) → ℝ)} (hS : IsSemialgebraic S)
    (hfib : ∀ y : Fin m → ℝ,
      realSemialgebraicEulerChar {x : Fin d → ℝ | Fin.append x y ∈ S} = 0) :
    realSemialgebraicEulerChar S = 0 := by
  rw [realSemialgebraicEulerChar_eq_of_fiber_eq hS isSemialgebraic_empty
      (fun y ↦ (hfib y).trans (realSemialgebraicEulerChar_empty d).symm),
    realSemialgebraicEulerChar_empty]

/-- **Cartesian product multiplicativity.** For any `A ⊆ ℝ^d` and `B ⊆ ℝ^m`, the concatenated
product `Fin.appendEquiv d m '' (A ×ˢ B) ⊆ ℝ^(d + m)` has Euler characteristic `χ(A) * χ(B)`. -/
@[simp, grind =]
theorem realSemialgebraicEulerChar_prod {d m : ℕ} (A : Set (Fin d → ℝ)) (B : Set (Fin m → ℝ)) :
    realSemialgebraicEulerChar (Fin.appendEquiv d m '' (A ×ˢ B)) =
      realSemialgebraicEulerChar A * realSemialgebraicEulerChar B := by
  have hfib_eq : ∀ y ∈ B,
      {x : Fin d → ℝ | Fin.append x y ∈ Fin.appendEquiv d m '' (A ×ˢ B)} = A := fun y hy ↦ by
    ext x
    change Fin.appendEquiv d m (x, y) ∈ Fin.appendEquiv d m '' (A ×ˢ B) ↔ x ∈ A
    rw [(Fin.appendEquiv d m).injective.mem_set_image, Set.mem_prod]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rcases B.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  by_cases hP : IsSemialgebraic (Fin.appendEquiv d m '' (A ×ˢ B))
  · have hB_eq : {y : Fin m → ℝ | Fin.append x₀ y ∈ Fin.appendEquiv d m '' (A ×ˢ B)} = B := by
      ext y
      change Fin.appendEquiv d m (x₀, y) ∈ Fin.appendEquiv d m '' (A ×ˢ B) ↔ y ∈ B
      rw [(Fin.appendEquiv d m).injective.mem_set_image, Set.mem_prod]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx₀, h⟩⟩
    refine realSemialgebraicEulerChar_const_fiber hP (hB_eq ▸ isSemialgebraic_append_right hP x₀)
      ?_ fun y hy ↦ by rw [hfib_eq y hy]
    rintro z ⟨⟨x, y⟩, ⟨_, hyB⟩, rfl⟩
    change (fun j ↦ (Fin.append x y) (Fin.natAdd d j)) ∈ B
    simpa using hyB
  · rw [realSemialgebraicEulerChar_of_not_isSemialgebraic hP]
    by_cases hA : IsSemialgebraic A
    · rw [realSemialgebraicEulerChar_of_not_isSemialgebraic
        (fun hB ↦ hP (hA.image_appendEquiv_prod hB)), mul_zero]
    · rw [realSemialgebraicEulerChar_of_not_isSemialgebraic hA, zero_mul]

end FiberFormulas

end FirstOrder.Language
