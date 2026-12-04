module

public import PaperLib.Computability.ComputableStructure.Basic
public import PaperLib.Computability.ComputableStructure.Spectrum
public import PaperLib.Computability.TuringDegree.CEDegree

import PaperLib.Computability.Halting.Completeness
import Mathlib.Computability.Halting
import Mathlib.Data.Finset.Card
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Computable Categoricity, Relative Categoricity, and Degrees of Categoricity

This module develops computable categoricity, $\Delta^0_{k+1}$-categoricity, relative
categoricity, categoricity spectra, and degrees of categoricity for countable first-order
structures over computable languages `ComputableLanguage L`, building on
`PaperLib.Computability.ComputableStructure.Basic` and
`PaperLib.Computability.ComputableStructure.Spectrum`:

- **Categoricity hierarchies**: `IsDeltaSuccCategorical L M k`, `IsComputablyCategorical L M`,
  `IsRelativelyDeltaSuccCategorical L M k`, and `IsRelativelyComputablyCategorical L M`,
  including monotonicity in `k` and the implication from relative categoricity plus computable
  presentability to plain categoricity.
- **Categoricity spectra and degrees of categoricity**: `categoricitySpectrum L M`, upper-set
  closure, isomorphism invariance, `IsDegreeOfCategoricity L M d` (uniqueness and `Set.Ici d`
  characterization), and `IsStrongDegreeOfCategoricity L M d`.
- **Benchmarks and separations**: every finite computably presentable structure and every
  countable structure in `Language.empty` is computably categorical, whereas `(ℕ, ≤)`
  (`Language.order`) is `Δ⁰₂`-categorical (`IsDeltaSuccCategorical Language.order ℕ 1`), not
  computably categorical, and has strong degree of categoricity `TuringDegree.halting` (`0'`).

## Main declarations

- `FirstOrder.Language.IsDeltaSuccCategorical`, `FirstOrder.Language.IsComputablyCategorical`,
  `FirstOrder.Language.IsRelativelyDeltaSuccCategorical`,
  `FirstOrder.Language.IsRelativelyComputablyCategorical`.
- `FirstOrder.Language.categoricitySpectrum`, `FirstOrder.Language.IsDegreeOfCategoricity`,
  `FirstOrder.Language.IsStrongDegreeOfCategoricity`.
- `FirstOrder.Language.isComputablyCategorical_of_finite`,
  `FirstOrder.Language.isComputablyCategorical_empty`,
  `FirstOrder.Language.isDeltaSuccCategorical_one_order_nat`,
  `FirstOrder.Language.isStrongDegreeOfCategoricity_halting_order_nat`,
  `FirstOrder.Language.not_isComputablyCategorical_order_nat`.
-/

@[expose] public section

open scoped Computability

namespace FirstOrder.Language

open FirstOrder

/-! ### Private Helpers -/

section Helpers

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computable_of_finite_support {f : ℕ → ℕ} (hf : {n : ℕ | f n ≠ 0}.Finite) :
    Computable f := by
  classical
  let s : List ℕ := hf.toFinset.toList
  have hg : Computable fun n : ℕ ↦
      s.foldr (fun k acc ↦ if n = k then f k else acc) 0 := by
    induction s with
    | nil => exact Computable.const 0
    | cons k l ih =>
      refine (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const k))
        (Computable.const (f k)) ih).of_eq fun n ↦ ?_
      dsimp only [List.foldr_cons]
      by_cases hnk : n = k <;> simp [hnk]
  refine hg.of_eq fun n ↦ ?_
  have hfold : ∀ (l : List ℕ) (x : ℕ),
      (l.foldr (fun k acc ↦ if x = k then f k else acc) 0 =
        if x ∈ l then f x else 0) := by
    intro l x
    induction l with
    | nil => simp
    | cons k t iht =>
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hxk : x = k
      · subst hxk; simp
      · simp [hxk, iht]
  have heq := hfold s n
  by_cases hn : n ∈ s
  · simpa [hn] using heq
  · have hnot : n ∉ hf.toFinset := by simpa [s] using hn
    have hzero : f n = 0 := by
      by_contra hnz
      exact hnot (hf.mem_toFinset.mpr hnz)
    simpa [hn, hzero] using heq

private lemma computable_of_mem_or_const {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) {f g : α → β}
    (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ by classical exact if p a then f a else g a := by
  classical
  exact (Computable.cond hp.decide hf hg).of_eq fun a ↦ by by_cases ha : p a <;> simp [ha]

private lemma exists_gt_of_infinite {U : Set ℕ} (hInf : U.Infinite) (a : ℕ) :
    ∃ m, m ∈ U ∧ a < m := by
  obtain ⟨m, hmU, hmR⟩ := hInf.exists_notMem_finset (Finset.range (a + 1))
  exact ⟨m, hmU, Nat.lt_of_not_le fun hle ↦ hmR (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))⟩

private noncomputable def enumInf (U : Set ℕ) (hInf : U.Infinite) : ℕ → ℕ :=
  let e0 : ℕ := by classical exact Nat.find hInf.nonempty
  let step : ℕ → ℕ := fun a ↦ by classical exact Nat.find (exists_gt_of_infinite hInf a)
  fun n ↦ step^[n] e0

private lemma computable_enumInf {U : Set ℕ} (hU : ComputablePred (· ∈ U)) (hInf : U.Infinite) :
    Computable (enumInf U hInf) := by
  classical
  have he0 : Computable (fun _ : ℕ ↦ Nat.find hInf.nonempty) :=
    Computable.const (Nat.find hInf.nonempty)
  have hlt : ComputablePred fun p : ℕ × ℕ ↦ p.1 < p.2 :=
    (Primrec.nat_lt.decide.to_comp.computablePred_eq (Computable.const true)).of_eq fun p ↦ by
      simp
  have hstep : Computable fun a : ℕ ↦ Nat.find (exists_gt_of_infinite hInf a) :=
    Computable.find
      ((computablePred_and (computablePred_comp hU Computable.snd) hlt).of_eq fun _ ↦ by
        simp [and_comm])
      (exists_gt_of_infinite hInf)
  refine (Computable.nat_rec Computable.id he0
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => simp [enumInf]
  | succ k ih =>
    dsimp only [enumInf] at ih ⊢
    rw [Function.iterate_succ_apply', ← ih]; rfl

private lemma enumInf_mem {U : Set ℕ} (hInf : U.Infinite) (n : ℕ) : enumInf U hInf n ∈ U := by
  classical
  induction n with
  | zero => exact Nat.find_spec hInf.nonempty
  | succ _ _ =>
    dsimp only [enumInf]; rw [Function.iterate_succ_apply']
    exact (Nat.find_spec (exists_gt_of_infinite hInf _)).1

private lemma strictMono_enumInf {U : Set ℕ} (hInf : U.Infinite) :
    StrictMono (enumInf U hInf) := by
  classical
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [enumInf]; rw [Function.iterate_succ_apply']
  exact (Nat.find_spec (exists_gt_of_infinite hInf _)).2

private lemma enumInf_surjOn {U : Set ℕ} (hInf : U.Infinite) :
    Set.range (enumInf U hInf) = U := by
  classical
  ext u; constructor
  · rintro ⟨n, rfl⟩; exact enumInf_mem hInf n
  · intro hu
    have hge : ∀ k, k ≤ enumInf U hInf k := (strictMono_enumInf hInf).id_le
    have hex : ∃ k, u ≤ enumInf U hInf k := ⟨u + 1, le_trans (Nat.le_succ u) (hge (u + 1))⟩
    let n : ℕ := Nat.find hex
    have hn : u ≤ enumInf U hInf n := Nat.find_spec hex
    cases hnc : n with
    | zero =>
      have h0 : enumInf U hInf 0 ≤ u := Nat.find_min' hInf.nonempty hu
      exact ⟨0, le_antisymm h0 (hnc ▸ hn)⟩
    | succ m =>
      have hlt : enumInf U hInf m < u :=
        lt_of_not_ge (Nat.find_min hex (show m < Nat.find hex by dsimp only [n] at hnc; omega))
      have hle : enumInf U hInf (m + 1) ≤ u := by
        dsimp only [enumInf]; rw [Function.iterate_succ_apply']
        exact Nat.find_min' (exists_gt_of_infinite hInf _) ⟨hu, hlt⟩
      exact ⟨m + 1, le_antisymm hle (hnc ▸ hn)⟩

private noncomputable def enumInfEquiv {U : Set ℕ} (hInf : U.Infinite) : ℕ ≃ U where
  toFun n := ⟨enumInf U hInf n, enumInf_mem hInf n⟩
  invFun u := by
    classical
    have hex : ∃ n, enumInf U hInf n = u.1 := (enumInf_surjOn hInf).symm.subset u.2
    exact Nat.find hex
  left_inv n := by
    classical
    exact (strictMono_enumInf hInf).injective
      (Nat.find_spec (show ∃ m, enumInf U hInf m = enumInf U hInf n from ⟨n, rfl⟩))
  right_inv u := by
    classical
    have hex : ∃ m, enumInf U hInf m = u.1 := (enumInf_surjOn hInf).symm.subset u.2
    exact Subtype.ext (Nat.find_spec hex)

private lemma computable_enumInfEquiv_inv {U : Set ℕ} (hU : ComputablePred (· ∈ U))
    (hInf : U.Infinite) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ u : U, g u.1 = (enumInfEquiv hInf).symm u := by
  classical
  let e := enumInf U hInf
  have he := computable_enumInf hU hInf
  let P : ℕ → ℕ → Prop := fun x n ↦ x ∈ U → e n = x
  have hP : ComputablePred fun q : ℕ × ℕ ↦ P q.1 q.2 :=
    (computablePred_or (computablePred_comp hU.not Computable.fst)
      ((he.comp Computable.snd).computablePred_eq Computable.fst)).of_eq
      fun q ↦ by simp [P, e, imp_iff_not_or]
  have hEx : ∀ x : ℕ, ∃ n, P x n := fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := (enumInf_surjOn hInf).symm.subset hx
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  refine ⟨fun x ↦ Nat.find (hEx x), Computable.find hP hEx, fun u ↦ ?_⟩
  have hspec := Nat.find_spec (hEx u.1) u.2
  have hex : ∃ m, enumInf U hInf m = u.1 := (enumInf_surjOn hInf).symm.subset u.2
  exact (strictMono_enumInf hInf).injective (hspec.trans (Nat.find_spec hex).symm)

end Helpers

/-! ### 1. Categoricity Hierarchies and Categoricity Spectra -/

section CategoricityDefs

/-- A structure `M` is *`Δ⁰_{k+1}`-categorical* if it is computably presentable and any two
computable copies of `M` admit an isomorphism of Turing degree `≤ 0⁽ᵏ⁾`. -/
def IsDeltaSuccCategorical (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (k : ℕ) : Prop :=
  IsComputablyPresentable L M ∧
  ∀ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) → Nonempty (M ≃[L] B.carrier) →
    ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ TuringDegree.ofSet (Set.jump^[k] ∅)

theorem isDeltaSuccCategorical_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (k : ℕ) :
    IsDeltaSuccCategorical L M k =
      (IsComputablyPresentable L M ∧
        ∀ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) → Nonempty (M ≃[L] B.carrier) →
          ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ TuringDegree.ofSet (Set.jump^[k] ∅)) :=
  rfl

/-- `M` is *computably categorical* if it is `Δ⁰₁`-categorical (`IsDeltaSuccCategorical L M 0`). -/
def IsComputablyCategorical (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop :=
  IsDeltaSuccCategorical L M 0

theorem isComputablyCategorical_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    IsComputablyCategorical L M ↔
      IsComputablyPresentable L M ∧
      ∀ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) → Nonempty (M ≃[L] B.carrier) →
        ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e = ⊥ := by
  simp [IsComputablyCategorical, isDeltaSuccCategorical_def]

theorem IsDeltaSuccCategorical.mono {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {j k : ℕ} (hjk : j ≤ k) (h : IsDeltaSuccCategorical L M j) :
    IsDeltaSuccCategorical L M k := by
  refine ⟨h.1, fun A B hA hB ↦ ?_⟩
  obtain ⟨e, he⟩ := h.2 A B hA hB
  exact ⟨e, he.trans (TuringDegree.ofSet_le_ofSet_iff.mpr
    (Set.turingReducible_iterate_jump_of_le ∅ hjk))⟩

theorem IsComputablyCategorical.isDeltaSuccCategorical {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] (h : IsComputablyCategorical L M) (k : ℕ) :
    IsDeltaSuccCategorical L M k :=
  h.mono (Nat.zero_le k)

/-- `M` is *relatively `Δ⁰_{k+1}`-categorical* if for any two copies of `M` on computable subsets
`U, V ⊆ ℕ` with diagrams `D_U, D_V`, there exists an isomorphism computable in `(D_U ⊕ D_V)⁽ᵏ⁾`. -/
def IsRelativelyDeltaSuccCategorical (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (k : ℕ) : Prop :=
  ∀ (U V : Set ℕ) [L.Structure U] [L.Structure V],
    ComputablePred (· ∈ U) → ComputablePred (· ∈ V) →
    Nonempty (M ≃[L] U) → Nonempty (M ≃[L] V) →
    ∃ e : U ≃[L] V,
      codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ e ≤
        (TuringDegree.isTotal_ofSet
          (atomicDiagramOn L (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ ℕ) |>.turingJoin
            (atomicDiagramOn L (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ ℕ)))).iterateJump k

/-- `M` is *relatively computably categorical* if it is `IsRelativelyDeltaSuccCategorical L M 0`. -/
def IsRelativelyComputablyCategorical (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop :=
  IsRelativelyDeltaSuccCategorical L M 0

theorem IsRelativelyDeltaSuccCategorical.isDeltaSuccCategorical {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M] {k : ℕ}
    (hRel : IsRelativelyDeltaSuccCategorical L M k) (hPres : IsComputablyPresentable L M) :
    IsDeltaSuccCategorical L M k := by
  refine ⟨hPres, fun A B hA hB ↦ ?_⟩
  let _ := A.str; let _ := B.str
  obtain ⟨e, he⟩ := hRel A.carrier B.carrier A.carrier_computable B.carrier_computable hA hB
  refine ⟨e, he.trans ?_⟩
  have hbot : TuringDegree.ofSet
      ((@atomicDiagramOn L _ A.carrier ⟨Subtype.val, Subtype.val_injective⟩ A.str).turingJoin
        (@atomicDiagramOn L _ B.carrier ⟨Subtype.val, Subtype.val_injective⟩ B.str)) =
      TuringDegree.ofSet (∅ : Set ℕ) := by
    let _ := A.str; let _ := B.str
    have hA0 : TuringDegree.ofSet (@atomicDiagramOn L _ A.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ A.str) = ⊥ :=
      TuringDegree.ofSet_eq_bot_iff.mpr A.computablePred_diagram
    have hB0 : TuringDegree.ofSet (@atomicDiagramOn L _ B.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ B.str) = ⊥ :=
      TuringDegree.ofSet_eq_bot_iff.mpr B.computablePred_diagram
    rw [TuringDegree.ofSet_empty, TuringDegree.ofSet_turingJoin, hA0, hB0, bot_sup_eq]
  have h1 : (TuringDegree.isTotal_ofSet
      ((@atomicDiagramOn L _ A.carrier ⟨Subtype.val, Subtype.val_injective⟩ A.str).turingJoin
        (@atomicDiagramOn L _ B.carrier ⟨Subtype.val, Subtype.val_injective⟩ B.str))).iterateJump
        k =
      TuringDegree.ofSet (Set.jump^[k]
        ((@atomicDiagramOn L _ A.carrier ⟨Subtype.val, Subtype.val_injective⟩ A.str).turingJoin
          (@atomicDiagramOn L _ B.carrier ⟨Subtype.val, Subtype.val_injective⟩ B.str))) :=
    TuringDegree.isTotal_ofSet_iterateJump _ k
  have h2 : TuringDegree.ofSet (Set.jump^[k]
      ((@atomicDiagramOn L _ A.carrier ⟨Subtype.val, Subtype.val_injective⟩ A.str).turingJoin
        (@atomicDiagramOn L _ B.carrier ⟨Subtype.val, Subtype.val_injective⟩ B.str))) =
      TuringDegree.ofSet (Set.jump^[k] ∅) := by
    have hbotJ := (TuringDegree.isTotal_ofSet (∅ : Set ℕ)).iterateJump_eq_ofSet hbot k
    rw [TuringDegree.isTotal_ofSet_iterateJump] at hbotJ
    exact hbotJ.symm
  rw [h1, h2]

theorem IsRelativelyComputablyCategorical.isComputablyCategorical {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M]
    (hRel : IsRelativelyComputablyCategorical L M) (hPres : IsComputablyPresentable L M) :
    IsComputablyCategorical L M :=
  IsRelativelyDeltaSuccCategorical.isDeltaSuccCategorical hRel hPres

/-- The **categoricity spectrum** of `M`: degrees `d` computing an isomorphism between every pair
of computable copies of `M`. -/
def categoricitySpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Set TuringDegree :=
  { d : TuringDegree |
    ∀ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) → Nonempty (M ≃[L] B.carrier) →
      ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ d }

theorem categoricitySpectrum_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    categoricitySpectrum L M =
      { d : TuringDegree |
        ∀ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) → Nonempty (M ≃[L] B.carrier) →
          ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ d } := rfl

@[simp, grind =]
theorem mem_categoricitySpectrum_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) :
    d ∈ categoricitySpectrum L M ↔
      ∀ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) → Nonempty (M ≃[L] B.carrier) →
        ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ d := Iff.rfl

theorem isUpperSet_categoricitySpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : IsUpperSet (categoricitySpectrum L M) :=
  fun _ _ hle hd A B hA hB ↦
    let ⟨e, he⟩ := hd A B hA hB
    ⟨e, he.trans hle⟩

theorem categoricitySpectrum_eq_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    categoricitySpectrum L M = categoricitySpectrum L N := by
  ext d; simp only [mem_categoricitySpectrum_iff]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ⟨fA⟩ ⟨fB⟩ ↦ h ⟨fA.comp e⟩ ⟨fB.comp e⟩,
    fun h ⟨fA⟩ ⟨fB⟩ ↦ h ⟨fA.comp e.symm⟩ ⟨fB.comp e.symm⟩⟩

theorem isDeltaSuccCategorical_iff_mem_categoricitySpectrum (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] (k : ℕ) :
    IsDeltaSuccCategorical L M k ↔
      IsComputablyPresentable L M ∧
      TuringDegree.ofSet (Set.jump^[k] ∅) ∈ categoricitySpectrum L M := Iff.rfl

/-- `d` is a **degree of categoricity** of `M` if `M` is computably presentable and `d` is the
least degree in `categoricitySpectrum L M`. -/
def IsDegreeOfCategoricity (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) : Prop :=
  IsComputablyPresentable L M ∧ d ∈ categoricitySpectrum L M ∧ ∀ c ∈ categoricitySpectrum L M, d ≤ c

theorem isDegreeOfCategoricity_iff_eq_Ici (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) :
    IsDegreeOfCategoricity L M d ↔
      IsComputablyPresentable L M ∧ categoricitySpectrum L M = Set.Ici d := by
  constructor
  · rintro ⟨hP, hd, hmin⟩
    exact ⟨hP, Set.Subset.antisymm (fun c hc ↦ hmin c hc)
      (fun c hc ↦ isUpperSet_categoricitySpectrum L M hc hd)⟩
  · rintro ⟨hP, hEq⟩
    exact ⟨hP, by rw [hEq]; exact (le_rfl : d ≤ d), fun c hc ↦ by rw [hEq] at hc; exact hc⟩

theorem IsDegreeOfCategoricity.unique {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {d₁ d₂ : TuringDegree}
    (h₁ : IsDegreeOfCategoricity L M d₁) (h₂ : IsDegreeOfCategoricity L M d₂) : d₁ = d₂ :=
  le_antisymm (h₁.2.2 d₂ h₂.2.1) (h₂.2.2 d₁ h₁.2.1)

/-- `d` is a **strong degree of categoricity** of `M` if `d ∈ categoricitySpectrum L M` and there
exist computable copies `A, B` of `M` such that every isomorphism `A ≃[L] B` computes `d`. -/
def IsStrongDegreeOfCategoricity (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) : Prop :=
  d ∈ categoricitySpectrum L M ∧
  ∃ (A B : ComputableCopy L), Nonempty (M ≃[L] A.carrier) ∧ Nonempty (M ≃[L] B.carrier) ∧
    ∀ e : A.carrier ≃[L] B.carrier, d ≤ A.isoDeg e

theorem IsStrongDegreeOfCategoricity.isDegreeOfCategoricity {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M] {d : TuringDegree}
    (h : IsStrongDegreeOfCategoricity L M d) : IsDegreeOfCategoricity L M d := by
  obtain ⟨hd, A, B, hA, hB, hlow⟩ := h
  refine ⟨⟨⟨A, hA⟩⟩, hd, fun c hc ↦ ?_⟩
  obtain ⟨e, he⟩ := hc A B hA hB
  exact (hlow e).trans he

end CategoricityDefs

/-! ### 2. Positive Benchmarks: Finite and Pure-Equality Structures -/

section PositiveBenchmarks

/-- Every finite computably presentable structure is computably categorical. -/
theorem isComputablyCategorical_of_finite (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] [Finite M] (hPres : IsComputablyPresentable L M) :
    IsComputablyCategorical L M := by
  rw [isComputablyCategorical_iff]
  refine ⟨hPres, fun A B ⟨eA⟩ ⟨eB⟩ ↦ ?_⟩
  let e : A.carrier ≃[L] B.carrier := eB.comp eA.symm
  refine ⟨e, ?_⟩
  rw [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff]
  refine computable_of_finite_support ?_
  have hFinA : A.carrier.Finite := by
    have : Finite A.carrier := (Equiv.finite_iff eA.toEquiv).mp inferInstance
    exact Set.finite_coe_iff.mp this
  refine hFinA.subset fun n hn ↦ ?_
  by_contra hnA
  exact hn (codedMapFun_of_notMem ⟨Subtype.val, Subtype.val_injective⟩
    ⟨Subtype.val, Subtype.val_injective⟩ e (by simpa using hnA))

/-- Every countable structure in `Language.empty` is computably categorical. -/
theorem isComputablyCategorical_empty (M : Type*) [Countable M]
    [Language.empty.Structure M] : IsComputablyCategorical Language.empty M := by
  have hPres : IsComputablyPresentable Language.empty M :=
    (bot_mem_degreeSpectrum_iff Language.empty M).mp
      (by rw [degreeSpectrum_empty_eq_singleton_bot]; rfl)
  rw [isComputablyCategorical_iff]
  refine ⟨hPres, fun A B ⟨eA⟩ ⟨eB⟩ ↦ ?_⟩
  by_cases hFin : Finite M
  · exact ((isComputablyCategorical_iff Language.empty M).mp
      (isComputablyCategorical_of_finite Language.empty M hPres)).2 A B ⟨eA⟩ ⟨eB⟩
  · have : Infinite M := not_finite_iff_infinite.mp hFin
    have hInfA : A.carrier.Infinite :=
      Set.infinite_coe_iff.mp ((Equiv.infinite_iff eA.toEquiv).mp inferInstance)
    have hInfB : B.carrier.Infinite :=
      Set.infinite_coe_iff.mp ((Equiv.infinite_iff eB.toEquiv).mp inferInstance)
    let eAB : A.carrier ≃ B.carrier := (enumInfEquiv hInfA).symm.trans (enumInfEquiv hInfB)
    let e : A.carrier ≃[Language.empty] B.carrier :=
      { toEquiv := eAB, map_fun' := fun f ↦ Empty.elim f, map_rel' := fun r ↦ Empty.elim r }
    refine ⟨e, ?_⟩
    rw [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff]
    obtain ⟨gA, hgA, hgASpec⟩ := computable_enumInfEquiv_inv A.carrier_computable hInfA
    have heB := computable_enumInf B.carrier_computable hInfB
    refine (computable_of_mem_or_const A.carrier_computable
      (Computable.succ.comp (heB.comp hgA)) (Computable.const 0)).of_eq fun n ↦ ?_
    classical
    by_cases hn : n ∈ A.carrier
    · have hc := @codedMapFun_apply A.carrier B.carrier ⟨Subtype.val, Subtype.val_injective⟩
        ⟨Subtype.val, Subtype.val_injective⟩ e ⟨n, hn⟩
      dsimp only [Function.Embedding.coeFn_mk] at hc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, hc]
      have hidx : e ⟨n, hn⟩ = enumInfEquiv hInfB ((enumInfEquiv hInfA).symm ⟨n, hn⟩) := rfl
      rw [hidx, ← hgASpec ⟨n, hn⟩]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      exact (@codedMapFun_of_notMem A.carrier B.carrier ⟨Subtype.val, Subtype.val_injective⟩
        ⟨Subtype.val, Subtype.val_injective⟩ e n (by simpa using hn)).symm

end PositiveBenchmarks

/-! ### 3. Categoricity Separation on `(ℕ, ≤)`: `Δ⁰₂`-Categorical and Strong Degree `0'` -/

section OrderSeparation

private lemma computableIn_halting_of_rePred_not {p : ℕ → Prop} (hp : REPred fun a ↦ ¬ p a) :
    ComputableIn {((∅ : Set ℕ).jump).oracle} (fun a ↦ by classical exact decide (p a)) := by
  classical
  have hp' : REPred (· ∈ {a : ℕ | ¬ p a}) := hp
  obtain ⟨f, hf, hfm⟩ := (Set.oneOneReducible_jump_of_rePred ∅ hp').to_many_one
  have hdec : ComputableIn {((∅ : Set ℕ).jump).oracle} fun a : ℕ ↦
      ((∅ : Set ℕ).jump).indicator 1 (f a) :=
    (Set.computableIn_indicator (∅ : Set ℕ).jump).comp hf.computableIn
  exact (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0)).computableIn.comp
    hdec |>.of_eq fun a ↦ by
    have hpa : ¬ p a ↔ f a ∈ (∅ : Set ℕ).jump := by simpa using hfm a
    by_cases ha : p a
    · have hnf : f a ∉ (∅ : Set ℕ).jump := fun hfJ ↦ absurd ha (hpa.mpr hfJ)
      simp [ha, Set.indicator_of_notMem hnf]
    · simp [ha, Set.indicator_of_mem (hpa.mp ha)]

private lemma order_iso_to_copy_computableIn_halting (A : ComputableCopy Language.order)
    (e : @Language.Equiv Language.order ℕ A.carrier (orderStructure ℕ) A.str) :
    codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
      ⟨Subtype.val, Subtype.val_injective⟩ e ≤ TuringDegree.halting := by
  classical
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  let _ := A.str
  have hA_unif := (@isComputableOn_of_isRelational_iff Language.order _ _ A.carrier
    ⟨Subtype.val, Subtype.val_injective⟩ A.str).mp A.isComputable
  let leCode : ℕ := ComputableLanguage.encodeRel (L := Language.order) .le
  let relA : ℕ → ℕ → Prop := fun x y ↦
    ∃ (r : Language.order.Relations 2) (xs : Fin 2 → A.carrier),
      ComputableLanguage.encodeRel r = leCode ∧
      (List.ofFn fun i ↦ (xs i).1) = [x, y] ∧ Structure.RelMap r xs
  have hrelA_comp : ComputablePred fun p : ℕ × ℕ ↦ relA p.1 p.2 :=
    (computablePred_comp hA_unif.2 (Computable.const 2 |>.pair
      (Computable.const leCode |>.pair
        (Computable.list_cons.comp Computable.fst
          (Computable.list_cons.comp Computable.snd (Computable.const [])))))).of_eq
      fun p ↦ by simp [relA]
  have hrelA_iff : ∀ x y : A.carrier, relA x.1 y.1 ↔
      Structure.RelMap (L := Language.order) .le ![x, y] := by
    intro x y; constructor
    · rintro ⟨r, xs, _, hxs, hrel⟩; cases r
      have hx0 : xs 0 = x := Subtype.ext (by
        have hcon := congrArg (·[0]?) hxs
        simpa using hcon)
      have hx1 : xs 1 = y := Subtype.ext (by
        have hcon := congrArg (·[1]?) hxs
        simpa using hcon)
      have hfx : xs = ![x, y] :=
        funext fun i ↦ Fin.cases hx0 (fun j ↦ by simp [Fin.eq_zero j, hx1]) i
      exact hfx ▸ hrel
    · intro hrel; exact ⟨.le, ![x, y], rfl, by simp, hrel⟩
  have he_mono : ∀ m n : ℕ, m ≤ n ↔ relA (e m).1 (e n).1 := fun m n ↦ by
    rw [hrelA_iff (e m) (e n)]
    have h := e.map_rel (L := Language.order) .le ![m, n]
    have h1 : (⇑e ∘ ![m, n]) = ![e m, e n] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [h1] at h
    exact ⟨fun hmn ↦ h.mpr hmn, fun hrel ↦ h.mp hrel⟩
  let K : Set ℕ := (∅ : Set ℕ).jump
  let leastP : ℕ → Prop := fun x ↦ x ∈ A.carrier ∧ ∀ z : ℕ, z ∈ A.carrier → relA x z
  let succP : ℕ × ℕ → Prop := fun p ↦
    p.1 ∈ A.carrier ∧ p.2 ∈ A.carrier ∧ relA p.1 p.2 ∧ p.1 ≠ p.2 ∧
      ∀ z : ℕ, z ∈ A.carrier → relA z p.1 ∨ relA p.2 z
  have hsucc_inK : ComputableIn {K.oracle} (fun p : ℕ × ℕ ↦ decide (succP p)) := by
    have hq := computableIn_halting_of_rePred_not (p := fun q : ℕ ↦ succP q.unpair) <| by
      have heq : (fun q : ℕ ↦ ¬ succP q.unpair) =
          fun q ↦ ¬ (q.unpair.1 ∈ A.carrier ∧ q.unpair.2 ∈ A.carrier ∧
            relA q.unpair.1 q.unpair.2 ∧ q.unpair.1 ≠ q.unpair.2) ∨
            ∃ z : ℕ, z ∈ A.carrier ∧ ¬ (relA z q.unpair.1 ∨ relA q.unpair.2 z) := by
        ext q; simp only [succP]; constructor
        · intro h
          by_cases h1 : q.unpair.1 ∈ A.carrier ∧ q.unpair.2 ∈ A.carrier ∧
              relA q.unpair.1 q.unpair.2 ∧ q.unpair.1 ≠ q.unpair.2
          · right; by_contra hfa; push Not at hfa; exact h ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hfa⟩
          · left; exact h1
        · rintro (h1 | ⟨z, hz, hnz⟩) hs
          · exact h1 ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
          · exact hnz (hs.2.2.2.2 z hz)
      rw [heq]
      have hneq : ComputablePred fun q : ℕ ↦ q.unpair.1 = q.unpair.2 :=
        (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair)).computablePred
      have hrelq : ComputablePred fun q : ℕ ↦ relA q.unpair.1 q.unpair.2 :=
        (computablePred_comp hrelA_comp Computable.unpair).of_eq fun _ ↦ Iff.rfl
      have hpart1 : ComputablePred fun q : ℕ ↦
          q.unpair.1 ∈ A.carrier ∧ q.unpair.2 ∈ A.carrier ∧
          relA q.unpair.1 q.unpair.2 ∧ q.unpair.1 ≠ q.unpair.2 :=
        computablePred_and (computablePred_comp A.carrier_computable
            (Computable.fst.comp Computable.unpair)) <|
          computablePred_and (computablePred_comp A.carrier_computable
              (Computable.snd.comp Computable.unpair)) <|
            computablePred_and hrelq hneq.not
      have hf1 : Computable fun q : ℕ × ℕ ↦ (q.2, q.1.unpair.1) :=
        Computable.snd.pair (Computable.fst.comp (Computable.unpair.comp Computable.fst))
      have hf2 : Computable fun q : ℕ × ℕ ↦ (q.1.unpair.2, q.2) :=
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)).pair Computable.snd
      have hrel_left : ComputablePred fun q : ℕ × ℕ ↦ relA q.2 q.1.unpair.1 :=
        (computablePred_comp hrelA_comp hf1).of_eq fun _ ↦ Iff.rfl
      have hrel_right : ComputablePred fun q : ℕ × ℕ ↦ relA q.1.unpair.2 q.2 :=
        (computablePred_comp hrelA_comp hf2).of_eq fun _ ↦ Iff.rfl
      have hpart2 : ComputablePred fun q : ℕ × ℕ ↦
          q.2 ∈ A.carrier ∧ ¬ (relA q.2 q.1.unpair.1 ∨ relA q.1.unpair.2 q.2) :=
        computablePred_and (computablePred_comp A.carrier_computable Computable.snd)
          (computablePred_or hrel_left hrel_right).not
      have h1_re : REPred fun q : ℕ ↦ ¬ (q.unpair.1 ∈ A.carrier ∧ q.unpair.2 ∈ A.carrier ∧
          relA q.unpair.1 q.unpair.2 ∧ q.unpair.1 ≠ q.unpair.2) := hpart1.not.to_re
      have h2_re : REPred fun q : ℕ ↦
          ∃ z : ℕ, z ∈ A.carrier ∧ ¬ (relA z q.unpair.1 ∨ relA q.unpair.2 z) :=
        ComputablePred.rePred_exists hpart2
      exact h1_re.or h2_re
    exact (hq.comp (Primrec₂.natPair.to_comp.computableIn)).of_eq fun p ↦ by simp
  have hleast_ex : ∃ x, leastP x := ⟨(e 0).1, (e 0).2, fun z hz ↦ by
    obtain ⟨m, hm⟩ := e.surjective ⟨z, hz⟩
    have hm' : (e m).1 = z := Subtype.ext_iff.mp hm
    rw [← hm']; exact (he_mono 0 m).mp (Nat.zero_le m)⟩
  have hsucc_ex : ∀ x, ∃ y, x ∈ A.carrier → succP (x, y) := fun x ↦ by
    by_cases hx : x ∈ A.carrier
    · obtain ⟨m, hm⟩ := e.surjective ⟨x, hx⟩
      have hm_eq : (e m).1 = x := Subtype.ext_iff.mp hm
      refine ⟨(e (m + 1)).1, fun _ ↦ ⟨hx, (e (m + 1)).2, ?_, ?_, fun z hz ↦ ?_⟩⟩
      · rw [← hm_eq]; exact (he_mono m (m + 1)).mp (Nat.le_succ m)
      · intro heq; rw [← hm_eq] at heq; exact absurd (e.injective (Subtype.ext heq)) (by omega)
      · obtain ⟨k, hk⟩ := e.surjective ⟨z, hz⟩
        have hk_eq : (e k).1 = z := Subtype.ext_iff.mp hk
        rw [← hm_eq, ← hk_eq, ← he_mono, ← he_mono]; omega
    · exact ⟨0, fun h ↦ absurd h hx⟩
  have hstep_ex : ∀ x, ∃ y, (if x ∈ A.carrier then !decide (succP (x, y)) else false) = false :=
    fun x ↦ by
    by_cases hx : x ∈ A.carrier
    · obtain ⟨y, hy⟩ := hsucc_ex x; exact ⟨y, by simp [hx, hy hx]⟩
    · exact ⟨0, by simp [hx]⟩
  have hstep_tot : ComputableIn {K.oracle} fun x ↦ Nat.find (hstep_ex x) := by
    have hcnd : ComputableIn {K.oracle} fun z : ℕ ↦ decide (z.unpair.1 ∈ A.carrier) :=
      (A.carrier_computable.decide.comp (Computable.fst.comp Computable.unpair)).computableIn
    have hnsuc : ComputableIn {K.oracle} fun z : ℕ ↦ !decide (succP z.unpair) :=
      Primrec.not.to_comp.computableIn.comp (hsucc_inK.comp Computable.unpair.computableIn)
    have hcond_nat : ComputableIn {K.oracle} fun z : ℕ ↦
        if z.unpair.1 ∈ A.carrier then !decide (succP z.unpair) else false :=
      (Nat.RecursiveIn.cond hcnd hnsuc (Computable.const (α := ℕ) false).computableIn).of_eq
        fun z ↦ by by_cases hp : z.unpair.1 ∈ A.carrier <;> simp [hp]
    have hzero : ComputableIn₂ {K.oracle} fun x y : ℕ ↦
        if x ∈ A.carrier then (if succP (x, y) then 0 else 1) else 0 := by
      have h0 : ComputableIn {K.oracle} fun p : ℕ × ℕ ↦
          if p.1 ∈ A.carrier then (if succP p then 0 else 1) else 0 :=
        ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.computableIn.comp
          (hcond_nat.comp Primrec₂.natPair.to_comp.computableIn)).of_eq fun p ↦ by
          by_cases h1 : p.1 ∈ A.carrier <;> by_cases h2 : succP p <;> simp [h1, h2]
      exact h0
    have hrf := (ComputableIn₂.iff_nat.mp hzero).rfind
    refine RecursiveIn.iff_nat.mpr (hrf.of_eq_tot fun x ↦ Nat.mem_rfind.mpr ⟨?_, fun {y} hy ↦ ?_⟩)
    · have hs := Nat.find_spec (hstep_ex x)
      by_cases hx : x ∈ A.carrier
      · simp [hx]; simpa [hx] using hs
      · simp [hx]
    · have hm := Nat.find_min (hstep_ex x) hy
      by_cases hx : x ∈ A.carrier
      · have hm' : ¬ succP (x, y) := by simpa [hx] using hm
        simp [hx, hm']
      · exfalso
        have hz : Nat.find (hstep_ex x) = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact Nat.find_min' (hstep_ex x) (by simp [hx])
        omega
  have hrec : ComputableIn {K.oracle} fun n : ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hleast_ex)
        (fun _ acc ↦ Nat.find (hstep_ex acc)) n := by
    have hh : ComputableIn₂ {K.oracle} fun (_ : ℕ) (p : ℕ × ℕ) ↦ Nat.find (hstep_ex p.2) :=
      hstep_tot.comp (Computable.snd.comp Computable.snd).computableIn
    exact ComputableIn.nat_rec ComputableIn.id
      (Computable.const (Nat.find hleast_ex)).computableIn hh
  have hrec_eq : ∀ n : ℕ, Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hleast_ex)
      (fun _ acc ↦ Nat.find (hstep_ex acc)) n = (e n).1 := by
    intro n; induction n with
    | zero =>
      have h0 := Nat.find_spec hleast_ex
      have hle1 : relA (Nat.find hleast_ex) (e 0).1 := h0.2 (e 0).1 (e 0).2
      obtain ⟨m1, hm1⟩ := e.surjective ⟨Nat.find hleast_ex, h0.1⟩
      have hm1_eq : (e m1).1 = Nat.find hleast_ex := Subtype.ext_iff.mp hm1
      have h1 : m1 ≤ 0 := (he_mono m1 0).mpr (hm1_eq ▸ hle1)
      have hm0 : m1 = 0 := by omega
      change Nat.find hleast_ex = (e 0).1; rw [← hm1_eq, hm0]
    | succ k ih =>
      have hstep_ih : Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hleast_ex)
          (fun _ acc ↦ Nat.find (hstep_ex acc)) (k + 1) = Nat.find (hstep_ex (e k).1) := by
        change Nat.find (hstep_ex (Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hleast_ex)
          (fun _ acc ↦ Nat.find (hstep_ex acc)) k)) = Nat.find (hstep_ex (e k).1)
        rw [ih]
      rw [hstep_ih]
      have hs := Nat.find_spec (hstep_ex (e k).1)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (e k).2 h] at hs
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hs
      let nxt := Nat.find (hstep_ex (e k).1)
      have hnxt_succ : succP ((e k).1, nxt) := hs
      obtain ⟨m, hm⟩ := e.surjective ⟨nxt, hnxt_succ.2.1⟩
      have hm_eq : (e m).1 = nxt := Subtype.ext_iff.mp hm
      have hk_lt_m : k < m := lt_of_le_of_ne ((he_mono k m).mpr (hm_eq ▸ hnxt_succ.2.2.1))
        fun hkm ↦ hnxt_succ.2.2.2.1 (by rw [← hm_eq, ← hkm])
      have hm_le : m ≤ k + 1 := by
        rcases hnxt_succ.2.2.2.2 (e (k + 1)).1 (e (k + 1)).2 with h1 | h2
        · have : k + 1 ≤ k := (he_mono (k + 1) k).mpr h1; omega
        · exact (he_mono m (k + 1)).mpr (hm_eq ▸ h2)
      have hmk : m = k + 1 := by omega
      change nxt = (e (k + 1)).1
      rw [← hm_eq, hmk]
  have hcomp : ComputableIn {K.oracle} fun n : ℕ ↦
      codedMapFun (⟨Encodable.encode, Encodable.encode_injective⟩ : ℕ ↪ ℕ)
        ⟨Subtype.val, Subtype.val_injective⟩ e n :=
    ((Primrec.succ.computableIn).comp hrec).of_eq fun n ↦ by
      have happ := @codedMapFun_apply ℕ A.carrier
        ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ e n
      dsimp only [Function.Embedding.coeFn_mk] at happ ⊢
      rw [hrec_eq n]
      exact congrArg Part.some happ.symm
  rw [codedMapDeg_def, TuringDegree.halting_def]
  exact TuringDegree.ofFun_le_ofSet_iff.mpr hcomp

/-- `(ℕ, ≤)` (`Language.order`) is `Δ⁰₂`-categorical (`IsDeltaSuccCategorical Language.order ℕ 1`).
-/
theorem isDeltaSuccCategorical_one_order_nat :
    @IsDeltaSuccCategorical Language.order _ ℕ (orderStructure ℕ) 1 := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  let _ : @IsComputableStructure Language.order _ ℕ _ (orderStructure ℕ) :=
    isComputableStructure_order_nat
  refine ⟨isComputablyPresentable_ofPrimcodable Language.order ℕ, fun A B ⟨eA⟩ ⟨eB⟩ ↦ ?_⟩
  let _ := A.str; let _ := B.str
  refine ⟨eB.comp eA.symm, ?_⟩
  have hleA := order_iso_to_copy_computableIn_halting A eA
  have hleB := order_iso_to_copy_computableIn_halting B eB
  have hsymmA : codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩
      ⟨Encodable.encode, Encodable.encode_injective⟩ eA.symm ≤ TuringDegree.halting := by
    have hA_rng : ComputablePred (· ∈ Set.range (Subtype.val : A.carrier → ℕ)) :=
      A.carrier_computable.of_eq fun n ↦ ⟨fun hn ↦ ⟨⟨n, hn⟩, rfl⟩, fun ⟨⟨_, hm⟩, heq⟩ ↦ heq ▸ hm⟩
    have hs := @codedMapDeg_symm ℕ A.carrier
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
      eA.toEquiv Primcodable.mem_range_encode.computablePred hA_rng
    exact hs.trans_le hleA
  have hcomp : A.isoDeg (eB.comp eA.symm) ≤ codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩
      ⟨Encodable.encode, Encodable.encode_injective⟩ eA.symm ⊔
      codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
        ⟨Subtype.val, Subtype.val_injective⟩ eB := codedMapDeg_comp_le eA.symm eB
  have hhalt : TuringDegree.halting = TuringDegree.ofSet (Set.jump^[1] ∅) := by
    simp [TuringDegree.halting_def]
  exact (hcomp.trans (sup_le hsymmA hleB)).trans_eq hhalt

private def haltsAtStep (e s : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e).isSome &&
  match s with
  | 0 => true
  | s' + 1 => !(Nat.Partrec.Code.evaln s' (Denumerable.ofNat Nat.Partrec.Code e) e).isSome

private lemma primrec₂_haltsAtStep : Primrec₂ haltsAtStep := by
  have hev : Primrec fun p : ℕ × ℕ ↦
      (Nat.Partrec.Code.evaln p.2 (Denumerable.ofNat Nat.Partrec.Code p.1) p.1).isSome := by
    have hstep : Primrec fun q : (ℕ × Nat.Partrec.Code) × ℕ ↦
        Nat.Partrec.Code.evaln q.1.1 q.1.2 q.2 := Nat.Partrec.Code.primrec_evaln
    exact Primrec.option_isSome.comp (hstep.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair Primrec.fst))
  have hprev : Primrec fun p : ℕ × ℕ ↦
      match p.2 with
      | 0 => true
      | s' + 1 =>
        !(Nat.Partrec.Code.evaln s' (Denumerable.ofNat Nat.Partrec.Code p.1) p.1).isSome := by
    have hstep2 : Primrec₂ fun (p : ℕ × ℕ) (n : ℕ) ↦
        !(Nat.Partrec.Code.evaln n (Denumerable.ofNat Nat.Partrec.Code p.1) p.1).isSome :=
      Primrec.not.comp (hev.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (Primrec.nat_casesOn Primrec.snd (Primrec.const true) hstep2).of_eq fun p ↦ by
      cases p.2 <;> rfl
  exact (Primrec.and.comp hev hprev).to₂

private lemma haltsAtStep_unique {e s₁ s₂ : ℕ}
    (h₁ : haltsAtStep e s₁ = true) (h₂ : haltsAtStep e s₂ = true) : s₁ = s₂ := by
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hs2_pos : 0 < s₂ := by omega
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs2_pos.ne'
  have hs1 : (Nat.Partrec.Code.evaln s₁ (Denumerable.ofNat Nat.Partrec.Code e) e).isSome = true :=
    (Bool.and_eq_true _ _ |>.mp h₁).1
  have hs2 : !(Nat.Partrec.Code.evaln s' (Denumerable.ofNat Nat.Partrec.Code e) e).isSome = true :=
    (Bool.and_eq_true _ _ |>.mp h₂).2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs1
  have hsome : (Nat.Partrec.Code.evaln s' (Denumerable.ofNat Nat.Partrec.Code e) e).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (Nat.lt_succ_iff.mp hlt) hv⟩
  simp [hsome] at hs2

private lemma mem_diagonalHaltingSet_iff_exists_haltsAtStep (e : ℕ) :
    e ∈ Nat.Partrec.diagonalHaltingSet ↔ ∃ s, haltsAtStep e s = true := by
  classical
  constructor
  · intro he
    have hdom : ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom := by simpa using he
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    have hex : ∃ k, (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code e) e).isSome =
        true := ⟨k, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩
    let s := Nat.find hex
    refine ⟨s, ?_⟩
    have hs : (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e).isSome = true :=
      Nat.find_spec hex
    cases hsc : s with
    | zero =>
      rw [hsc] at hs
      simp [haltsAtStep, hs]
    | succ s' =>
      have hm : (Nat.Partrec.Code.evaln s' (Denumerable.ofNat Nat.Partrec.Code e) e).isSome ≠
          true := Nat.find_min hex (show s' < s by rw [hsc]; exact Nat.lt_succ_self s')
      rw [hsc] at hs
      simp [haltsAtStep, hs, hm]
  · rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ |>.mp hs).1
    exact (Nat.Partrec.mem_diagonalHaltingSet).mpr
      (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)

private def diagOrderSet : Set ℕ :=
  { n : ℕ | n % 2 = 0 ∨ (n % 2 = 1 ∧ haltsAtStep (n / 2).unpair.1 (n / 2).unpair.2 = true) }

private def diagOrderKey (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 0 then (if n % 4 = 0 then (n / 4, 0) else (n / 4, 2))
  else ((n / 2).unpair.1, 1)

private lemma diagOrderKey_injOn : Set.InjOn diagOrderKey diagOrderSet := by
  intro x hx y hy hxy
  dsimp only [diagOrderKey] at hxy; dsimp only [diagOrderSet, Set.mem_ofPred_eq] at hx hy
  rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
  · simp only [show (2 * a) % 2 = 0 by omega, show (2 * b) % 2 = 0 by omega, ↓reduceIte] at hxy
    rcases Nat.even_or_odd' a with ⟨e₁, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨e₂, rfl | rfl⟩ <;>
      simp [show (2 * (2 * e₁)) % 4 = 0 by omega, show ¬ (2 * (2 * e₁ + 1)) % 4 = 0 by omega,
        show (2 * (2 * e₂)) % 4 = 0 by omega, show ¬ (2 * (2 * e₂ + 1)) % 4 = 0 by omega] at hxy <;>
      omega
  · simp only [show (2 * a) % 2 = 0 by omega, show (2 * b + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hxy
    split_ifs at hxy <;> simp at hxy
  · simp only [show (2 * a + 1) % 2 ≠ 0 by omega, show (2 * b) % 2 = 0 by omega, ↓reduceIte] at hxy
    split_ifs at hxy <;> simp at hxy
  · simp only [show (2 * a + 1) % 2 ≠ 0 by omega, show (2 * b + 1) % 2 ≠ 0 by omega,
      ↓reduceIte, Prod.mk.injEq, and_true] at hxy
    have ha_div : (2 * a + 1) / 2 = a := by omega
    have hb_div : (2 * b + 1) / 2 = b := by omega
    rw [ha_div, hb_div] at hxy
    have hha : haltsAtStep a.unpair.1 a.unpair.2 = true := by
      rcases hx with h0 | ⟨_, h⟩
      · omega
      · simpa [ha_div] using h
    have hhb : haltsAtStep b.unpair.1 b.unpair.2 = true := by
      rcases hy with h0 | ⟨_, h⟩
      · omega
      · simpa [hb_div] using h
    have hs := haltsAtStep_unique (hxy ▸ hha) hhb
    have hab : a = b := by rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, hxy, hs]
    omega

private lemma orderIso_of_locallyFiniteBelow {α : Type*} [LinearOrder α] [Infinite α]
    (hFin : ∀ a : α, Set.Finite {b : α | b < a}) : Nonempty (ℕ ≃o α) := by
  classical
  let pos : α → ℕ := fun a ↦ (hFin a).toFinset.card
  have hpos_sm : StrictMono pos := fun a b hab ↦ Finset.card_lt_card <|
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦
        (Set.Finite.mem_toFinset _).mpr (lt_trans ((Set.Finite.mem_toFinset _).mp hx) hab),
       fun heq ↦ lt_irrefl a
         ((Set.Finite.mem_toFinset _).mp (heq ▸ (Set.Finite.mem_toFinset (hFin b)).mpr hab))⟩
  have hpos_surj : Function.Surjective pos := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨a₀⟩ := (inferInstance : Infinite α).nonempty
      have hle_fin : Set.Finite {x : α | x ≤ a₀} :=
        ((hFin a₀).union (Set.finite_singleton a₀)).subset fun x hx ↦ lt_or_eq_of_le hx
      let S := hle_fin.toFinset
      have hSne : S.Nonempty := ⟨a₀, hle_fin.mem_toFinset.mpr le_rfl⟩
      refine ⟨S.min' hSne, Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_)⟩
      have hxS : x ∈ S := hle_fin.mem_toFinset.mpr (le_trans
        ((Set.Finite.mem_toFinset _).mp hx).le (hle_fin.mem_toFinset.mp (S.min'_mem hSne)))
      exact not_lt_of_ge (S.min'_le x hxS) ((Set.Finite.mem_toFinset _).mp hx)
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      have hle_fin : Set.Finite {x : α | x ≤ a} :=
        ((hFin a).union (Set.finite_singleton a)).subset fun x hx ↦ lt_or_eq_of_le hx
      obtain ⟨c, hc⟩ := (inferInstance : Infinite α).exists_notMem_finset hle_fin.toFinset
      have hac : a < c := lt_of_not_ge fun hle ↦ hc (hle_fin.mem_toFinset.mpr hle)
      have hint_fin : Set.Finite {x : α | a < x ∧ x ≤ c} :=
        ((hFin c).union (Set.finite_singleton c)).subset fun x hx ↦ lt_or_eq_of_le hx.2
      let T := hint_fin.toFinset
      have hTne : T.Nonempty := ⟨c, hint_fin.mem_toFinset.mpr ⟨hac, le_rfl⟩⟩
      let b := T.min' hTne
      have hba : a < b := (hint_fin.mem_toFinset.mp (T.min'_mem hTne)).1
      have hbc : b ≤ c := (hint_fin.mem_toFinset.mp (T.min'_mem hTne)).2
      have hset : (hFin b).toFinset = insert a (hFin a).toFinset := by
        ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · intro hxb
          by_cases hxa : a < x
          · exact absurd hxb (not_lt_of_ge (T.min'_le x (hint_fin.mem_toFinset.mpr
              ⟨hxa, le_trans hxb.le hbc⟩)))
          · exact (lt_or_eq_of_le (not_lt.mp hxa)).symm
        · rintro (rfl | hxa)
          · exact hba
          · exact lt_trans hxa hba
      exact ⟨b, by
        dsimp only [pos]
        rw [hset, Finset.card_insert_of_notMem (by simp)]
        exact congrArg (· + 1) ha⟩
  let e := Equiv.ofBijective pos ⟨hpos_sm.injective, hpos_surj⟩
  exact ⟨⟨e.symm, fun {m n} ↦ by
    have h1 : pos (e.symm m) ≤ pos (e.symm n) ↔ e.symm m ≤ e.symm n := hpos_sm.le_iff_le
    have hm : pos (e.symm m) = m := e.apply_symm_apply m
    have hn : pos (e.symm n) = n := e.apply_symm_apply n
    rw [hm, hn] at h1
    exact h1.symm⟩⟩

/-- `TuringDegree.halting` (`0'`) is the strong degree of categoricity of `(ℕ, ≤)`. -/
theorem isStrongDegreeOfCategoricity_halting_order_nat :
    @IsStrongDegreeOfCategoricity Language.order _ ℕ (orderStructure ℕ) TuringDegree.halting := by
  classical
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  let _ : @IsComputableStructure Language.order _ ℕ _ (orderStructure ℕ) :=
    isComputableStructure_order_nat
  refine ⟨by simpa [TuringDegree.halting_def] using isDeltaSuccCategorical_one_order_nat.2, ?_⟩
  have hdiagU : ComputablePred (· ∈ diagOrderSet) := by
    have hp : Primrec fun n : ℕ ↦
        decide (n % 2 = 0) ||
        (decide (n % 2 = 1) && haltsAtStep (n / 2).unpair.1 (n / 2).unpair.2) :=
      Primrec.or.comp
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 0))
        (Primrec.and.comp
          (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
            (Primrec.const 1))
          (primrec₂_haltsAtStep.comp
            (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id
              (Primrec.const 2))))
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id
              (Primrec.const 2))))))
    exact (hp.to_comp.computablePred_eq (Computable.const true)).of_eq fun n ↦ by
      simp [diagOrderSet]
  have hkey_prim : Primrec diagOrderKey :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 4))
        (Primrec.const 0))
        ((Primrec.nat_div.comp Primrec.id (Primrec.const 4)).pair (Primrec.const 0))
        ((Primrec.nat_div.comp Primrec.id (Primrec.const 4)).pair (Primrec.const 2)))
      ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id
        (Primrec.const 2)))).pair (Primrec.const 1))
  let linDiag : LinearOrder diagOrderSet :=
    LinearOrder.lift' (toLex ∘ diagOrderKey ∘ Subtype.val)
      fun x y h ↦ Subtype.ext (diagOrderKey_injOn x.2 y.2 (by simpa using h))
  let sDiag : Language.order.Structure diagOrderSet := @orderStructure diagOrderSet linDiag.toLE
  have hInfDiag : Infinite diagOrderSet :=
    Infinite.of_injective (fun n : ℕ ↦ ⟨4 * n, Or.inl (by omega)⟩)
      fun _ _ h ↦ by
        have hv : 4 * _ = 4 * _ := congrArg Subtype.val h
        omega
  have hFinBelow : ∀ a : diagOrderSet, @Set.Finite diagOrderSet
      {b : diagOrderSet | @LT.lt diagOrderSet linDiag.toLT b a} :=
    fun a ↦ by
    let F : Finset (ℕ × ℕ) :=
      (Finset.range ((diagOrderKey a.1).1 + 1)) ×ˢ (Finset.range 3)
    refine Set.Finite.of_finite_image (f := fun b : diagOrderSet ↦ diagOrderKey b.1) ?_
      (fun x _ y _ hxy ↦ Subtype.ext (diagOrderKey_injOn x.2 y.2 hxy))
    refine F.finite_toSet.subset ?_
    rintro _ ⟨b, hba, rfl⟩
    have hlex : toLex (diagOrderKey b.1) < toLex (diagOrderKey a.1) := hba
    have h1 : (diagOrderKey b.1).1 ≤ (diagOrderKey a.1).1 := by
      rcases Prod.Lex.lt_iff.mp hlex with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have h2 : (diagOrderKey b.1).2 < 3 := by
      dsimp only [diagOrderKey]; split_ifs <;> omega
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), Finset.mem_range.mpr h2⟩)
  obtain ⟨e₀⟩ := @orderIso_of_locallyFiniteBelow diagOrderSet linDiag hInfDiag hFinBelow
  have heL₀ : @Language.Equiv Language.order ℕ diagOrderSet (orderStructure ℕ) sDiag :=
    { toEquiv := e₀.toEquiv
      map_fun' := fun f ↦ Empty.elim f
      map_rel' := fun r xs ↦ by
        cases r
        exact @OrderIso.le_iff_le ℕ diagOrderSet inferInstance linDiag.toLE e₀ (xs 0) (xs 1) }
  let leCode : ℕ := ComputableLanguage.encodeRel (L := Language.order) .le
  have hcompDiag : @IsComputableOn Language.order _ diagOrderSet
      ⟨Subtype.val, Subtype.val_injective⟩ sDiag := by
    rw [isComputableOn_of_isRelational_iff]
    refine ⟨by simpa using hdiagU, ?_⟩
    have hlex_prim : PrimrecPred fun p : ℕ × ℕ ↦
        (diagOrderKey p.1).1 < (diagOrderKey p.2).1 ∨
        ((diagOrderKey p.1).1 = (diagOrderKey p.2).1 ∧
          (diagOrderKey p.1).2 ≤ (diagOrderKey p.2).2) := by
      have hk1 : Primrec fun p : ℕ × ℕ ↦ (diagOrderKey p.1).1 :=
        Primrec.fst.comp (hkey_prim.comp Primrec.fst)
      have hk2 : Primrec fun p : ℕ × ℕ ↦ (diagOrderKey p.2).1 :=
        Primrec.fst.comp (hkey_prim.comp Primrec.snd)
      have hl1 : Primrec fun p : ℕ × ℕ ↦ (diagOrderKey p.1).2 :=
        Primrec.snd.comp (hkey_prim.comp Primrec.fst)
      have hl2 : Primrec fun p : ℕ × ℕ ↦ (diagOrderKey p.2).2 :=
        Primrec.snd.comp (hkey_prim.comp Primrec.snd)
      exact PrimrecPred.or (Primrec.nat_lt.comp hk1 hk2)
        (PrimrecPred.and (Primrec.eq.comp hk1 hk2) (Primrec.nat_le.comp hl1 hl2))
    have hbody : ComputablePred fun p : ℕ × ℕ × List ℕ ↦
        (p.1 = 2 ∧ p.2.1 = leCode ∧ p.2.2.length = 2) ∧
        (p.2.2[0]?.getD 0 ∈ diagOrderSet ∧ p.2.2[1]?.getD 0 ∈ diagOrderSet ∧
          ((diagOrderKey (p.2.2[0]?.getD 0)).1 < (diagOrderKey (p.2.2[1]?.getD 0)).1 ∨
           ((diagOrderKey (p.2.2[0]?.getD 0)).1 = (diagOrderKey (p.2.2[1]?.getD 0)).1 ∧
             (diagOrderKey (p.2.2[0]?.getD 0)).2 ≤ (diagOrderKey (p.2.2[1]?.getD 0)).2))) :=
      computablePred_and
        (computablePred_and (Computable.fst.computablePred_eq (Computable.const 2))
          (computablePred_and ((Computable.fst.comp Computable.snd).computablePred_eq
            (Computable.const leCode))
            ((Computable.list_length.comp (Computable.snd.comp Computable.snd)).computablePred_eq
              (Computable.const 2))))
        (computablePred_and
          (computablePred_comp hdiagU (Primrec.option_getD.comp (Primrec.list_getElem?.comp
            (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const 0)).to_comp)
          (computablePred_and
            (computablePred_comp hdiagU (Primrec.option_getD.comp (Primrec.list_getElem?.comp
              (Primrec.snd.comp Primrec.snd) (Primrec.const 1)) (Primrec.const 0)).to_comp)
            (hlex_prim.comp ((Primrec.option_getD.comp (Primrec.list_getElem?.comp
              (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const 0)).pair
              (Primrec.option_getD.comp (Primrec.list_getElem?.comp
                (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
                (Primrec.const 0)))).computablePred))
    refine hbody.of_eq fun ⟨n, rCode, args⟩ ↦ ?_
    constructor
    · rintro ⟨⟨hn, hr, hlen⟩, ha, hb, hlex⟩
      dsimp only at hn hr hlen ha hb hlex; subst hn; subst hr
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      refine ⟨.le, ![⟨a, ha⟩, ⟨b, hb⟩], rfl, by simp, ?_⟩
      change toLex (diagOrderKey a) ≤ toLex (diagOrderKey b)
      rcases hlex with hlt | ⟨heq, hle⟩
      · exact (Prod.Lex.lt_iff.mpr (Or.inl hlt)).le
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨heq, hle⟩)
    · rintro ⟨r, xs, hr, hxs, hrel⟩; cases r
      have ha : (xs 0).1 ∈ diagOrderSet := (xs 0).2
      have hb : (xs 1).1 ∈ diagOrderSet := (xs 1).2
      dsimp only at hxs hr
      have hlen : args.length = 2 := by rw [← hxs]; simp
      have ha0 : args[0]?.getD 0 = (xs 0).1 := by rw [← hxs]; simp
      have hb1 : args[1]?.getD 0 = (xs 1).1 := by rw [← hxs]; simp
      have hlex : toLex (diagOrderKey (xs 0).1) ≤ toLex (diagOrderKey (xs 1).1) := hrel
      refine ⟨⟨rfl, hr.symm, hlen⟩, ha0 ▸ ha, hb1 ▸ hb, ?_⟩
      rw [ha0, hb1]
      exact Prod.Lex.le_iff.mp hlex
  let B : ComputableCopy Language.order :=
    @ComputableCopy.ofIsComputableOn Language.order _ diagOrderSet sDiag hcompDiag
  let A : ComputableCopy Language.order :=
    @ComputableCopy.ofPrimcodable Language.order _ ℕ _ (orderStructure ℕ) _
  let eA : @Language.Equiv Language.order ℕ A.carrier (orderStructure ℕ) A.str :=
    @ComputableCopy.equivOfPrimcodable Language.order _ ℕ _ (orderStructure ℕ) _
  refine ⟨A, B, ⟨eA⟩, ⟨heL₀⟩, fun e ↦ ?_⟩
  let _ := A.str; let _ := B.str
  have he_symm_deg : B.isoDeg e.symm = A.isoDeg e := ComputableCopy.isoDeg_symm e
  rw [← he_symm_deg]
  let φ : diagOrderSet → ℕ := fun x ↦ eA.symm (e.symm ⟨x.1, x.2⟩)
  let φInv : ℕ → diagOrderSet := fun k ↦ ⟨(e (eA k)).1, (e (eA k)).2⟩
  have hφ_right : ∀ k : ℕ, φ (φInv k) = k := fun k ↦ by
    have hsub : (⟨(φInv k).1, (φInv k).2⟩ : B.carrier) = e (eA k) := Subtype.ext rfl
    change eA.symm (e.symm ⟨(φInv k).1, (φInv k).2⟩) = k
    rw [hsub, e.symm_apply_apply, eA.symm_apply_apply]
  have hφ_le : ∀ x y : diagOrderSet,
      toLex (diagOrderKey x.1) ≤ toLex (diagOrderKey y.1) ↔ φ x ≤ φ y := fun x y ↦ by
    have h1 := (eA.symm.comp e.symm).map_rel (L := Language.order) .le ![⟨x.1, x.2⟩, ⟨y.1, y.2⟩]
    have hx0 : (⇑(eA.symm.comp e.symm) ∘ ![⟨x.1, x.2⟩, ⟨y.1, y.2⟩]) =
        ![φ x, φ y] := funext fun z ↦ by fin_cases z <;> rfl
    rw [hx0] at h1
    exact h1.symm
  have hφ_lt : ∀ x y : diagOrderSet,
      toLex (diagOrderKey x.1) < toLex (diagOrderKey y.1) ↔ φ x < φ y := fun x y ↦ by
    rw [lt_iff_not_ge, lt_iff_not_ge, not_iff_not]
    exact hφ_le y x
  have hK_iff : ∀ n : ℕ, n ∈ Nat.Partrec.diagonalHaltingSet ↔
      φ ⟨4 * n + 2, Or.inl (by omega)⟩ = φ ⟨4 * n, Or.inl (by omega)⟩ + 2 := by
    intro n
    let a0 : diagOrderSet := ⟨4 * n, Or.inl (by omega)⟩
    let a2 : diagOrderSet := ⟨4 * n + 2, Or.inl (by omega)⟩
    change n ∈ Nat.Partrec.diagonalHaltingSet ↔ φ a2 = φ a0 + 2
    have ha02 : toLex (diagOrderKey a0.1) < toLex (diagOrderKey a2.1) := by
      simp [a0, a2, diagOrderKey, show (4 * n) % 2 = 0 by omega,
        show (4 * n) % 4 = 0 by omega, show (4 * n + 2) % 2 = 0 by omega,
        show (4 * n) / 4 = n by omega, show (4 * n + 2) / 4 = n by omega, Prod.Lex.lt_iff]
    have hlt_φ : φ a0 < φ a2 := (hφ_lt a0 a2).mp ha02
    have hmid : ∀ x : diagOrderSet,
        toLex (diagOrderKey a0.1) < toLex (diagOrderKey x.1) →
        toLex (diagOrderKey x.1) < toLex (diagOrderKey a2.1) →
        diagOrderKey x.1 = (n, 1) := fun x hl1 hl2 ↦ by
      have hk0 : diagOrderKey a0.1 = (n, 0) := by
        simp [a0, diagOrderKey, show (4 * n) % 2 = 0 by omega, show (4 * n) % 4 = 0 by omega,
          show (4 * n) / 4 = n by omega]
      have hk2 : diagOrderKey a2.1 = (n, 2) := by
        simp [a2, diagOrderKey, show (4 * n + 2) % 2 = 0 by omega,
          show (4 * n + 2) / 4 = n by omega]
      rw [hk0] at hl1; rw [hk2] at hl2
      have h1_le : n ≤ (diagOrderKey x.1).1 := by
        rcases Prod.Lex.lt_iff.mp hl1 with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq (show n = (diagOrderKey x.1).1 from h1)
      have h2_le : (diagOrderKey x.1).1 ≤ n := by
        rcases Prod.Lex.lt_iff.mp hl2 with h2 | ⟨h2, _⟩
        · exact le_of_lt h2
        · exact le_of_eq (show (diagOrderKey x.1).1 = n from h2)
      have heq1 : (diagOrderKey x.1).1 = n := le_antisymm h2_le h1_le
      have hl1' : (diagOrderKey x.1).2 > 0 := by
        rcases Prod.Lex.lt_iff.mp hl1 with h1 | ⟨_, h1b⟩
        · exact absurd heq1 (ne_of_gt h1)
        · exact h1b
      have hl2' : (diagOrderKey x.1).2 < 2 := by
        rcases Prod.Lex.lt_iff.mp hl2 with h2 | ⟨_, h2b⟩
        · exact absurd heq1 (ne_of_lt h2)
        · exact h2b
      ext <;> omega
    constructor
    · intro hn
      obtain ⟨s, hs⟩ := (mem_diagonalHaltingSet_iff_exists_haltsAtStep n).mp hn
      let w : diagOrderSet := ⟨2 * Nat.pair n s + 1, Or.inr ⟨by omega, by
        simpa [show (2 * Nat.pair n s + 1) / 2 = Nat.pair n s by omega] using hs⟩⟩
      have haw : toLex (diagOrderKey a0.1) < toLex (diagOrderKey w.1) := by
        simp [a0, w, diagOrderKey, show (4 * n) % 2 = 0 by omega, show (4 * n) % 4 = 0 by omega,
          show (4 * n) / 4 = n by omega,
          show (2 * Nat.pair n s + 1) / 2 = Nat.pair n s by omega, Prod.Lex.lt_iff]
      have hwa : toLex (diagOrderKey w.1) < toLex (diagOrderKey a2.1) := by
        simp [a2, w, diagOrderKey, show (4 * n + 2) % 2 = 0 by omega,
          show (4 * n + 2) / 4 = n by omega,
          show (2 * Nat.pair n s + 1) / 2 = Nat.pair n s by omega, Prod.Lex.lt_iff]
      have huniq : ∀ x : diagOrderSet,
          toLex (diagOrderKey a0.1) < toLex (diagOrderKey x.1) →
          toLex (diagOrderKey x.1) < toLex (diagOrderKey a2.1) → x = w :=
        fun x h1 h2 ↦ by
        refine Subtype.ext (diagOrderKey_injOn x.2 w.2 ?_)
        rw [hmid x h1 h2]
        simp [w, diagOrderKey, show (2 * Nat.pair n s + 1) / 2 = Nat.pair n s by omega]
      have hφw1 : φ a0 < φ w := (hφ_lt a0 w).mp haw
      have hφw2 : φ w < φ a2 := (hφ_lt w a2).mp hwa
      have hbetween : ∀ k : ℕ, φ a0 < k → k < φ a2 → k = φ w := fun k hk1 hk2 ↦ by
        have h1 : toLex (diagOrderKey a0.1) < toLex (diagOrderKey (φInv k).1) :=
          (hφ_lt a0 (φInv k)).mpr (by simpa [hφ_right k] using hk1)
        have h2 : toLex (diagOrderKey (φInv k).1) < toLex (diagOrderKey a2.1) :=
          (hφ_lt (φInv k) a2).mpr (by simpa [hφ_right k] using hk2)
        have hxw := congrArg φ (huniq (φInv k) h1 h2)
        simpa [hφ_right k] using hxw
      by_cases hgt : φ a0 + 1 < φ a2
      · have hw_eq := hbetween (φ a0 + 1) (by omega) hgt
        by_contra hne
        have hlt2 : φ w + 1 < φ a2 := by omega
        have hw2 := hbetween (φ w + 1) (by omega) hlt2
        omega
      · omega
    · intro h2
      have h2' : φ a0 + 2 = φ a2 := h2.symm
      let k := φ a0 + 1
      have hk1 : φ a0 < k := by omega
      have hk2 : k < φ a2 := by omega
      have h1 : toLex (diagOrderKey a0.1) < toLex (diagOrderKey (φInv k).1) :=
        (hφ_lt a0 (φInv k)).mpr (by simpa [hφ_right k] using hk1)
      have h2'' : toLex (diagOrderKey (φInv k).1) < toLex (diagOrderKey a2.1) :=
        (hφ_lt (φInv k) a2).mpr (by simpa [hφ_right k] using hk2)
      have hkey := hmid (φInv k) h1 h2''
      by_cases heven : (φInv k).1 % 2 = 0
      · dsimp only [diagOrderKey] at hkey
        simp only [heven, ↓reduceIte] at hkey
        split_ifs at hkey <;> simp at hkey
      · have hkey' : (((φInv k).1 / 2).unpair.1, 1) = (n, 1) := by
          simpa [diagOrderKey, heven] using hkey
        have hmem := (φInv k).2
        dsimp only [diagOrderSet, Set.mem_ofPred_eq] at hmem
        rcases hmem with h0 | ⟨_, hs⟩
        · exact absurd h0 heven
        · rw [Prod.mk.injEq] at hkey'
          exact (mem_diagonalHaltingSet_iff_exists_haltsAtStep n).mpr
            ⟨((φInv k).1 / 2).unpair.2, hkey'.1 ▸ hs⟩
  have hhalting_eq : TuringDegree.halting =
      TuringDegree.ofSet Nat.Partrec.diagonalHaltingSet := by
    rw [TuringDegree.halting_def, TuringDegree.ofSet_eq_ofSet_iff]
    exact ⟨Set.oneOneEquiv_diagonalHaltingSet_jump_empty.2.to_many_one.turingReducible_oracle,
      Set.oneOneEquiv_diagonalHaltingSet_jump_empty.1.to_many_one.turingReducible_oracle⟩
  let g := codedMapFun (⟨Subtype.val, Subtype.val_injective⟩ : B.carrier ↪ ℕ)
    (⟨Subtype.val, Subtype.val_injective⟩ : A.carrier ↪ ℕ) e.symm
  rw [hhalting_eq, ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_ofPFun_coe,
    TuringDegree.ofSet_eq_ofPFun_oracle, TuringDegree.ofPFun_le_ofPFun_iff]
  have hφ_eval : ∀ x : diagOrderSet, (φ x : ℕ) = g x.1 - 1 := fun x ↦ by
    have hxB : x.1 ∈ B.carrier := x.2
    let xB : B.carrier := ⟨x.1, hxB⟩
    have hg : g xB.1 = (e.symm xB : ℕ) + 1 := @codedMapFun_apply B.carrier A.carrier
      ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ e.symm xB
    have hc : (eA.symm (e.symm xB) : ℕ) = (e.symm xB : ℕ) := by
      have := ComputableCopy.coe_equivOfPrimcodable_apply (L := Language.order)
        (eA.symm (e.symm xB))
      simpa [eA, A] using this.symm
    change (eA.symm (e.symm xB) : ℕ) = g x.1 - 1
    rw [hc]; exact (Nat.eq_sub_of_add_eq hg.symm)
  have hg_or : ComputableIn {(g : ℕ →. ℕ)} g := RecursiveIn.oracle _ rfl
  have hdec : ComputableIn {(g : ℕ →. ℕ)} fun n : ℕ ↦
      if g (4 * n + 2) - 1 = g (4 * n) - 1 + 2 then 1 else 0 := by
    have h1 : ComputableIn {(g : ℕ →. ℕ)} fun n : ℕ ↦ g (4 * n + 2) - 1 :=
      Primrec.pred.computableIn.comp (hg_or.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
          (Primrec.const 2)).to_comp.computableIn)
    have h2 : ComputableIn {(g : ℕ →. ℕ)} fun n : ℕ ↦ g (4 * n) - 1 + 2 :=
      (Primrec.nat_add.comp Primrec.pred (Primrec.const 2)).to_comp.computableIn.comp
        (hg_or.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).to_comp.computableIn)
    exact ((Primrec.ite Primrec.eq (Primrec.const 1) (Primrec.const 0)).to_comp.computableIn.comp
      (h1.pair h2)).of_eq fun _ ↦ rfl
  rw [Set.turingReducible_iff_computableIn_indicator]
  refine hdec.of_eq fun n ↦ ?_
  by_cases hn : n ∈ Nat.Partrec.diagonalHaltingSet
  · have htrue : g (4 * n + 2) - 1 = g (4 * n) - 1 + 2 := by
      simpa [hφ_eval ⟨4 * n + 2, Or.inl (by omega)⟩, hφ_eval ⟨4 * n, Or.inl (by omega)⟩]
        using (hK_iff n).mp hn
    simp [hn, htrue]
  · have hfalse : g (4 * n + 2) - 1 ≠ g (4 * n) - 1 + 2 := fun heq ↦ hn <|
      (hK_iff n).mpr (by
        simpa [hφ_eval ⟨4 * n + 2, Or.inl (by omega)⟩, hφ_eval ⟨4 * n, Or.inl (by omega)⟩]
          using heq)
    simp [hn, hfalse]

/-- `(ℕ, ≤)` (`Language.order`) is **not** computably categorical (`0'` is a strong degree of
categoricity strictly above `⊥`). -/
theorem not_isComputablyCategorical_order_nat :
    ¬ @IsComputablyCategorical Language.order _ ℕ (orderStructure ℕ) := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  intro hcat
  obtain ⟨_, A, B, hA, hB, hlow⟩ := isStrongDegreeOfCategoricity_halting_order_nat
  obtain ⟨e, he⟩ := ((isComputablyCategorical_iff Language.order ℕ).mp hcat).2 A B hA hB
  have hbot : TuringDegree.halting ≤ ⊥ := (hlow e).trans he.le
  exact TuringDegree.bot_lt_halting.not_ge hbot

end OrderSeparation

end FirstOrder.Language
