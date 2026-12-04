module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

import PaperLib.SetTheory.ZFC.ChoicePrinciples.Basic
import PaperLib.SetTheory.FineStructureDeterminacy.BanachMazur

/-!
# Incompatibility of Full Choice with Real Determinacy in $L(\mathbb{R})$

Mycielski–Steinhaus / Mycielski–Świerczkowski determinacy obstruction to the Axiom of Choice inside
Gödel's constructible reals inner model `ZFSet.constructibleReals` ($L(\mathbb{R})$), proved under
standard Lean axioms:

1. **Internal Baire-space carrier
   (`PaperLib.ZFSet.baireSetToZFSet_univ_mem_constructibleReals`)**:
   the set `ZFSet.baireSetToZFSet Set.univ` of all encoded Baire reals belongs to
   `ZFSet.constructibleReals`.
2. **Mycielski–Steinhaus obstruction
   (`PaperLib.ZFClass.not_satisfiesChoice_constructibleReals_of_satisfiesRealDeterminacy`)**:
   if `ZFSet.constructibleReals` satisfies `ZFClass.SatisfiesRealDeterminacy`, then it refutes
   `ZFClass.SatisfiesChoice` (and hence refutes `ZFClass.IsZFCModel` and `ZFClass.IsInnerModelZFC`).

## Main results

* `PaperLib.ZFSet.baireSetToZFSet_univ_mem_constructibleReals`.
* `PaperLib.ZFClass.not_satisfiesChoice_constructibleReals_of_satisfiesRealDeterminacy`,
  `PaperLib.ZFClass.not_isZFCModel_constructibleReals_of_satisfiesRealDeterminacy`,
  `PaperLib.ZFClass.not_isInnerModelZFC_constructibleReals_of_satisfiesRealDeterminacy`.

## References

* J. Mycielski, *On the axiom of determinateness*, Fund. Math. 53 (1964), 205–224,
  DOI `10.4064/fm-53-2-205-224`.
* J. Mycielski and S. Świerczkowski, *On the Lebesgue measurability and the axiom of
  determinateness*, Fund. Math. 54 (1964), 67–71, DOI `10.4064/fm-54-1-67-71`.
* A. Kanamori, *The Higher Infinite*, Perspectives in Mathematical Logic, Springer-Verlag, Berlin,
  1997, DOI `10.1007/978-3-662-13167-1`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  DOI `10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
-/

public section

universe u

open Cardinal Ordinal

namespace PaperLib.ZFSet

open _root_.ZFSet

/-- The set `ZFSet.baireSetToZFSet Set.univ` of all encoded Baire reals belongs to Gödel's
constructible reals inner model `ZFSet.constructibleReals` ($L(\mathbb{R})$). -/
theorem baireSetToZFSet_univ_mem_constructibleReals :
    baireSetToZFSet.{u} (Set.univ : Set (ℕ → ℕ)) ∈ constructibleReals.{u} := by
  let M := constructibleReals.{u}
  have hM : M.IsZFModel := isInnerModel_constructibleReals.isZFModel
  let L₀ := constructibleRealsStage.{u} 0
  have hL₀M : L₀ ∈ M := mem_constructibleReals_iff.mpr
    ⟨1, constructibleRealsStage_mem_of_lt zero_lt_one⟩
  have hωM : _root_.ZFSet.omega ∈ M := hM.isRudimentaryClosed.omega_mem
  have hEq : baireSetToZFSet.{u} (Set.univ : Set (ℕ → ℕ)) =
      L₀.sep (IsFunc _root_.ZFSet.omega _root_.ZFSet.omega) := by
    ext z; dsimp only [L₀]
    rw [mem_sep, constructibleRealsStage_zero, mem_union]
    refine ⟨fun hz ↦ ⟨Or.inr hz, ?_⟩, fun ⟨hz, hf⟩ ↦ hz.resolve_left fun hv ↦ ?_⟩
    · obtain ⟨x, _, rfl⟩ := mem_baireSetToZFSet.mp hz
      exact mem_funs.mp (baireRealToZFSet_mem_funs_omega x)
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (mem_vonNeumann.mp hv)
      obtain ⟨y, hny, _⟩ := hf.2 (n : Ordinal.{u}).toZFSet
        (omega_eq_toZFSet_omega0 ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
      have hlt := ((rank_lt_of_mem (mem_singleton.mpr rfl)).trans
        (rank_lt_of_mem (mem_insert _ _))).trans (rank_lt_of_mem hny)
      rw [Ordinal.rank_toZFSet, hn] at hlt; exact lt_irrefl _ hlt
  exact hEq ▸ (((_root_.ZFClass.isClassDefinable_isFunc hM.isTransitiveClass).fix
    ⟨_root_.ZFSet.omega, hωM⟩).fix ⟨_root_.ZFSet.omega, hωM⟩).sep_mem
    hM.isTransitiveClass hM.satisfiesComprehension hL₀M

end PaperLib.ZFSet

namespace PaperLib.ZFClass

open _root_.ZFClass

section ConstructibleRealsDeterminacy

private lemma natToZF_mem_omega0 (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

private lemma exists_nat_of_mem_omega0 {u : _root_.ZFSet.{u}}
    (hu : u ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet) :
    ∃ n : ℕ, u = (n : Ordinal.{u}).toZFSet := by
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  exact ⟨n, rfl⟩

private lemma natToZF_inj {m n : ℕ} (h : (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet) :
    m = n :=
  Nat.cast_injective (Ordinal.toZFSet_injective h)

private lemma natToZF_succ (n : ℕ) :
    ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
      insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

private lemma pair_mem_baireReal_iff {x : ℕ → ℕ} {n : ℕ} {v : _root_.ZFSet.{u}} :
    _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet v ∈ _root_.ZFSet.baireRealToZFSet.{u} x ↔
      v = (x n : Ordinal.{u}).toZFSet := by
  rw [_root_.ZFSet.mem_baireRealToZFSet_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨n, by rw [h]⟩⟩
  obtain ⟨h1, h2⟩ := _root_.ZFSet.pair_injective hm
  rw [h2, natToZF_inj h1]

private lemma isClassDefinable_ex_mem {M : ZFClass.{u}} {n : ℕ}
    {B : _root_.ZFSet.{u}} (hBM : B ∈ M) {R : (Fin (n + 1) → M) → Prop}
    (hR : M.IsClassDefinable (n + 1) R) :
    M.IsClassDefinable n (fun xs ↦ ∃ b : M, b.1 ∈ B ∧ R (Matrix.vecCons b xs)) :=
  IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨B, hBM⟩).and hR)

private lemma isClassDefinable_all_mem {M : ZFClass.{u}} {n : ℕ}
    {B : _root_.ZFSet.{u}} (hBM : B ∈ M) {R : (Fin (n + 1) → M) → Prop}
    (hR : M.IsClassDefinable (n + 1) R) :
    M.IsClassDefinable n (fun xs ↦ ∀ b : M, b.1 ∈ B → R (Matrix.vecCons b xs)) :=
  IsClassDefinable.all ((IsClassDefinable.of_mem_const 0 ⟨B, hBM⟩).imp hR)

private def encodeBoolList : List Bool → ℕ
  | [] => 0
  | false :: l => 2 * encodeBoolList l + 1
  | true :: l => 2 * encodeBoolList l + 2

private def decodeBoolList : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if n % 2 = 0 then false :: decodeBoolList (n / 2)
    else true :: decodeBoolList (n / 2)

private lemma decodeBoolList_encodeBoolList : ∀ l : List Bool, decodeBoolList (encodeBoolList l) = l
  | [] => by simp [encodeBoolList, decodeBoolList]
  | false :: l => by
    rw [encodeBoolList, decodeBoolList]
    have hdiv : (2 * encodeBoolList l) / 2 = encodeBoolList l := by omega
    split_ifs
    · rw [hdiv, decodeBoolList_encodeBoolList l]
    · omega
  | true :: l => by
    have hstep : 2 * encodeBoolList l + 2 = (2 * encodeBoolList l + 1) + 1 := by omega
    rw [encodeBoolList, hstep, decodeBoolList]
    have hdiv : (2 * encodeBoolList l + 1) / 2 = encodeBoolList l := by omega
    split_ifs
    · omega
    · rw [hdiv, decodeBoolList_encodeBoolList l]

private lemma encodeBoolList_decodeBoolList (n : ℕ) : encodeBoolList (decodeBoolList n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simp [decodeBoolList, encodeBoolList]
    · rw [decodeBoolList]; split_ifs
      · simp only [encodeBoolList, ih (m / 2) (by omega)]; omega
      · simp only [encodeBoolList, ih (m / 2) (by omega)]; omega

private def nonemptyWordBoolEquivNat : Descriptive.NonemptyWord Bool ≃ ℕ where
  toFun w := encodeBoolList w.1 - 1
  invFun m := ⟨decodeBoolList (m + 1), fun h ↦ by
    have := congrArg encodeBoolList h
    rw [encodeBoolList_decodeBoolList] at this; simp [encodeBoolList] at this⟩
  left_inv w := Subtype.ext <| by
    dsimp only
    have hpos : 0 < encodeBoolList w.1 := by
      rcases w with ⟨_ | ⟨b, l⟩, hw⟩
      · exact (hw rfl).elim
      · cases b <;> simp [encodeBoolList]
    rw [Nat.sub_add_cancel hpos, decodeBoolList_encodeBoolList]
  right_inv m := by dsimp only; rw [encodeBoolList_decodeBoolList]; omega

private noncomputable def natPairFstSet : _root_.ZFSet.{u} :=
  _root_.ZFSet.baireRealToZFSet.{u} fun p ↦ ((Denumerable.eqv (ℕ × ℕ)).symm p).1

private noncomputable def natPairSndSet : _root_.ZFSet.{u} :=
  _root_.ZFSet.baireRealToZFSet.{u} fun p ↦ ((Denumerable.eqv (ℕ × ℕ)).symm p).2

private noncomputable def binNatFuncSet (G : ℕ → ℕ → ℕ) : _root_.ZFSet.{u} :=
  _root_.ZFSet.baireRealToZFSet.{u} fun p ↦
    G ((Denumerable.eqv (ℕ × ℕ)).symm p).1 ((Denumerable.eqv (ℕ × ℕ)).symm p).2

private def AppBinNat (GSet a b c : _root_.ZFSet.{u}) : Prop :=
  ∃ p ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
    _root_.ZFSet.pair p a ∈ natPairFstSet.{u} ∧ _root_.ZFSet.pair p b ∈ natPairSndSet.{u} ∧
      _root_.ZFSet.pair p c ∈ GSet

private lemma appBinNat_iff (G : ℕ → ℕ → ℕ) (a b c : ℕ) :
    AppBinNat (binNatFuncSet.{u} G) (a : Ordinal.{u}).toZFSet
      (b : Ordinal.{u}).toZFSet (c : Ordinal.{u}).toZFSet ↔ G a b = c := by
  refine ⟨fun ⟨p, hp, hp1, hp2, hp3⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0 hp
    have ha := natToZF_inj (pair_mem_baireReal_iff.mp hp1).symm
    have hb := natToZF_inj (pair_mem_baireReal_iff.mp hp2).symm
    have hc := natToZF_inj (pair_mem_baireReal_iff.mp hp3).symm
    rwa [ha, hb] at hc
  · let k := Denumerable.eqv (ℕ × ℕ) (a, b)
    exact ⟨(k : Ordinal.{u}).toZFSet, natToZF_mem_omega0 k,
      pair_mem_baireReal_iff.mpr (by simp [k]), pair_mem_baireReal_iff.mpr (by simp [k]),
      pair_mem_baireReal_iff.mpr (by simp [k, hEq])⟩

private lemma isClassDefinable_appBinNat {G : ℕ → ℕ → ℕ} {n : ℕ} (i j k : Fin n) :
    _root_.ZFSet.constructibleReals.{u}.IsClassDefinable n
      (fun xs ↦ AppBinNat (binNatFuncSet.{u} G) (xs i).1 (xs j).1 (xs k).1) := by
  have hM := _root_.ZFSet.isInnerModel_constructibleReals.{u}.isZFModel
  let htr := hM.isTransitiveClass
  exact IsClassDefinable.congr
    (fun _ ↦ ⟨fun ⟨p, hp, h1, h2, h3⟩ ↦
        ⟨⟨p, htr.mem_of_mem (IsZFModel.toZFSet_omega0_mem hM) hp⟩, hp, h1, h2, h3⟩,
      fun ⟨p, hp, h1, h2, h3⟩ ↦ ⟨p.1, hp, h1, h2, h3⟩⟩)
    (isClassDefinable_ex_mem (IsZFModel.toZFSet_omega0_mem hM)
      ((isClassDefinable_pairMem_const htr
          ⟨natPairFstSet, _root_.ZFSet.baireRealToZFSet_mem_constructibleReals _⟩ 0 i.succ).and
        ((isClassDefinable_pairMem_const htr
            ⟨natPairSndSet, _root_.ZFSet.baireRealToZFSet_mem_constructibleReals _⟩ 0 j.succ).and
          (isClassDefinable_pairMem_const htr
            ⟨binNatFuncSet G, _root_.ZFSet.baireRealToZFSet_mem_constructibleReals _⟩ 0 k.succ))))

private def stepListCode (s a : ℕ) : ℕ :=
  Denumerable.eqv (List ℕ) ((Denumerable.eqv (List ℕ)).symm s ++ [a])

private def IsPrefixTrace (ax st : _root_.ZFSet.{u}) : Prop :=
  _root_.ZFSet.pair ((0 : ℕ) : Ordinal.{u}).toZFSet
      (Denumerable.eqv (List ℕ) [] : Ordinal.{u}).toZFSet ∈ st ∧
    ∀ j ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
      ∀ s ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
      ∀ a ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
      ∀ s' ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
        _root_.ZFSet.pair j s ∈ st → _root_.ZFSet.pair j a ∈ ax →
          _root_.ZFSet.pair (insert j j) s' ∈ st →
          AppBinNat (binNatFuncSet.{u} stepListCode) s a s'

private lemma isPrefixTrace_iff {x t : ℕ → ℕ} :
    IsPrefixTrace (_root_.ZFSet.baireRealToZFSet.{u} x) (_root_.ZFSet.baireRealToZFSet.{u} t) ↔
      ∀ j : ℕ, t j = Denumerable.eqv (List ℕ) (Descriptive.seqPrefix x j) := by
  refine ⟨fun ⟨h0, hstep⟩ j ↦ ?_, fun ht ↦ ⟨pair_mem_baireReal_iff.mpr (by simp [ht 0]),
    fun j hj s _ a _ s' _ hjs hja hjs' ↦ ?_⟩⟩
  · induction j with
    | zero => exact natToZF_inj (pair_mem_baireReal_iff.mp h0).symm
    | succ j ih =>
      have hab := hstep _ (natToZF_mem_omega0 j) _ (natToZF_mem_omega0 (t j)) _
        (natToZF_mem_omega0 (x j)) _ (natToZF_mem_omega0 (t (j + 1)))
        (pair_mem_baireReal_iff.mpr rfl) (pair_mem_baireReal_iff.mpr rfl)
        (natToZF_succ j ▸ pair_mem_baireReal_iff.mpr rfl)
      rw [((appBinNat_iff stepListCode _ _ _).mp hab).symm, ih, stepListCode,
        Equiv.symm_apply_apply, Descriptive.seqPrefix_succ]
  · obtain ⟨m, rfl⟩ := exists_nat_of_mem_omega0 hj
    have hs := pair_mem_baireReal_iff.mp hjs
    have ha := pair_mem_baireReal_iff.mp hja
    have hs' := pair_mem_baireReal_iff.mp ((natToZF_succ m).symm ▸ hjs')
    rw [hs, ha, hs']
    exact (appBinNat_iff stepListCode _ _ _).mpr
      (by simp [ht m, ht (m + 1), stepListCode, Descriptive.seqPrefix_succ])

private lemma isClassDefinable_isPrefixTrace :
    _root_.ZFSet.constructibleReals.{u}.IsClassDefinable 2
      (fun xs ↦ IsPrefixTrace (xs 0).1 (xs 1).1) := by
  have hM := _root_.ZFSet.isInnerModel_constructibleReals.{u}.isZFModel
  let htr := hM.isTransitiveClass
  have hωM := IsZFModel.toZFSet_omega0_mem hM
  let c0 : ℕ := Denumerable.eqv (List ℕ) []
  let pInit := _root_.ZFSet.pair ((0 : ℕ) : Ordinal.{u}).toZFSet (c0 : Ordinal.{u}).toZFSet
  have hpInitM :=
    IsZFModel.pair_mem hM (IsZFModel.natToZFSet_mem hM 0) (IsZFModel.natToZFSet_mem hM c0)
  refine IsClassDefinable.congr (fun xs ↦ by
    simp only [IsPrefixTrace, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun ⟨h0, hS⟩ ↦ ⟨h0, fun j hj s hs a ha s' hs' _ hj' hjs hja hjs' ↦
      hS j.1 hj s.1 hs a.1 ha s'.1 hs' hjs hja (hj' ▸ hjs')⟩,
     fun ⟨h0, hS⟩ ↦ ⟨h0, fun j hj s hs a ha s' hs' hjs hja hjs' ↦
      let hjM := htr.mem_of_mem hωM hj
      hS ⟨j, hjM⟩ hj ⟨s, htr.mem_of_mem hωM hs⟩ hs ⟨a, htr.mem_of_mem hωM ha⟩ ha
        ⟨s', htr.mem_of_mem hωM hs'⟩ hs'
        ⟨insert j j, IsZFModel.insert_mem hM hjM hjM⟩ rfl hjs hja hjs'⟩⟩) <|
    (((IsClassDefinable.of_mem 0 1).fix ⟨pInit, hpInitM⟩).relabel ![1]).and
      (isClassDefinable_all_mem hωM <| isClassDefinable_all_mem hωM <|
        isClassDefinable_all_mem hωM <| isClassDefinable_all_mem hωM <|
          IsClassDefinable.all (((isClassDefinable_isInsert htr).relabel ![4, 4, 0]).imp
            (((isClassDefinable_pairMem htr).relabel ![4, 3, 6]).imp
              (((isClassDefinable_pairMem htr).relabel ![4, 2, 5]).imp
                (((isClassDefinable_pairMem htr).relabel ![0, 1, 6]).imp
                  (isClassDefinable_appBinNat 3 2 1))))))

private def bmPlayMap (u : List Bool) (x : ℕ → ℕ) : ℕ → Bool :=
  PiNat.prependWord u (Descriptive.concatPlay (nonemptyWordBoolEquivNat.symm ∘ x))

private lemma bmPlayMap_congr (u : List Bool) {x₁ x₂ : ℕ → ℕ} {k : ℕ}
    (h : ∀ i < k + 1, x₁ i = x₂ i) : bmPlayMap u x₁ k = bmPlayMap u x₂ k := by
  dsimp only [bmPlayMap]
  rcases lt_or_ge k u.length with hk | hk
  · rw [PiNat.prependWord_apply_of_lt hk, PiNat.prependWord_apply_of_lt hk]
  · let j := k - u.length
    have hj_le : j ≤ k := Nat.sub_le k u.length
    rw [← Nat.add_sub_of_le hk, PiNat.prependWord_apply_length_add,
      PiNat.prependWord_apply_length_add]
    let ws₁ := nonemptyWordBoolEquivNat.symm ∘ x₁
    let ws₂ := nonemptyWordBoolEquivNat.symm ∘ x₂
    let m := Descriptive.concatBlockIndex ws₁ j
    have hm_le : m ≤ j := (Descriptive.self_le_concatOffset ws₁ m).trans
      (Descriptive.concatOffset_concatBlockIndex_le ws₁ j)
    have hoff : ∀ r ≤ m + 1, Descriptive.concatOffset ws₁ r = Descriptive.concatOffset ws₂ r := by
      intro r; induction r with
      | zero => exact fun _ ↦ rfl
      | succ r ih =>
        intro hr
        have hwsEq : ws₁ r = ws₂ r := congrArg nonemptyWordBoolEquivNat.symm (h r (by omega))
        rw [Descriptive.concatOffset_succ, Descriptive.concatOffset_succ,
          ih (Nat.le_of_succ_le hr), hwsEq]
    have h1 := Descriptive.concatOffset_concatBlockIndex_le ws₁ j
    have h2 := Descriptive.lt_concatOffset_concatBlockIndex_succ ws₁ j
    have h1' : Descriptive.concatOffset ws₂ m ≤ j := hoff m (Nat.le_succ m) ▸ h1
    have h2' : j < Descriptive.concatOffset ws₂ (m + 1) := hoff (m + 1) le_rfl ▸ h2
    have hws_m : ws₁ m = ws₂ m := congrArg nonemptyWordBoolEquivNat.symm (h m (by omega))
    rw [Descriptive.concatPlay_apply_of_mem_interval ws₁ h1 h2,
      Descriptive.concatPlay_apply_of_mem_interval ws₂ h1' h2']
    have hlen₁ : j - Descriptive.concatOffset ws₁ m < (ws₁ m).1.length := by
      have h1m : Descriptive.concatOffset ws₁ m ≤ j := h1
      have h2m : j < Descriptive.concatOffset ws₁ (m + 1) := h2
      rw [Descriptive.concatOffset_succ] at h2m; omega
    have hlen₂ : j - Descriptive.concatOffset ws₂ m < (ws₂ m).1.length := by
      rw [Descriptive.concatOffset_succ] at h2'; omega
    have hopt : (ws₁ m).1[j - Descriptive.concatOffset ws₁ m]? =
        (ws₂ m).1[j - Descriptive.concatOffset ws₂ m]? := by
      rw [hws_m, hoff m (Nat.le_succ m)]
    rw [List.getElem?_eq_getElem hlen₁, List.getElem?_eq_getElem hlen₂, Option.some.injEq] at hopt
    exact hopt

private def psiBitCode (u : List Bool) (s k : ℕ) : ℕ :=
  (bmPlayMap u (PiNat.prependWord ((Denumerable.eqv (List ℕ)).symm s) (fun _ ↦ 0)) k).toNat

private noncomputable def oddDiffCode (s₁ s₂ : ℕ) : ℕ := by
  classical
  let w₁ := (Denumerable.eqv (List ℕ)).symm s₁
  let w₂ := (Denumerable.eqv (List ℕ)).symm s₂
  exact if Odd ({m : ℕ | decide ((w₁[m]?).getD 0 ≠ 0) ≠
    decide ((w₂[m]?).getD 0 ≠ 0)}.ncard) then 1 else 0

private def IsOddFinDiff (R_all a r : _root_.ZFSet.{u}) : Prop :=
  ∃ N ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
    (∀ m ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet, (N = m ∨ N ∈ m) →
      ∀ v ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
        _root_.ZFSet.pair m v ∈ a → _root_.ZFSet.pair m v ∈ r) ∧
    ∃ st₁ ∈ R_all, ∃ st₂ ∈ R_all,
      ∃ s₁ ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
      ∃ s₂ ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
        IsPrefixTrace a st₁ ∧ IsPrefixTrace r st₂ ∧
        _root_.ZFSet.pair N s₁ ∈ st₁ ∧ _root_.ZFSet.pair N s₂ ∈ st₂ ∧
        AppBinNat (binNatFuncSet.{u} oddDiffCode) s₁ s₂ ((1 : ℕ) : Ordinal.{u}).toZFSet

private lemma isOddFinDiff_iff {x₁ x₂ : ℕ → ℕ} (hev : ∃ N : ℕ, ∀ m ≥ N, x₁ m = x₂ m) :
    IsOddFinDiff (_root_.ZFSet.baireSetToZFSet.{u} Set.univ)
      (_root_.ZFSet.baireRealToZFSet.{u} x₁) (_root_.ZFSet.baireRealToZFSet.{u} x₂) ↔
      Odd ({m : ℕ | decide (x₁ m ≠ 0) ≠ decide (x₂ m ≠ 0)}.ncard) := by
  have hset_eq : ∀ {N : ℕ}, (∀ m ≥ N, x₁ m = x₂ m) →
      {m : ℕ | decide (((Descriptive.seqPrefix x₁ N)[m]?).getD 0 ≠ 0) ≠
        decide (((Descriptive.seqPrefix x₂ N)[m]?).getD 0 ≠ 0)} =
        {m : ℕ | decide (x₁ m ≠ 0) ≠ decide (x₂ m ≠ 0)} :=
    fun {N} hN ↦ Set.ext fun m ↦ by
      simp only [Set.mem_ofPred_eq]
      rcases lt_or_ge m N with hlt | hge
      · have hl₁ : m < (Descriptive.seqPrefix x₁ N).length := by
          rw [Descriptive.length_seqPrefix]; exact hlt
        have hl₂ : m < (Descriptive.seqPrefix x₂ N).length := by
          rw [Descriptive.length_seqPrefix]; exact hlt
        rw [List.getElem?_eq_getElem hl₁, List.getElem?_eq_getElem hl₂,
          Option.getD_some, Option.getD_some,
          Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
      · have hl₁ : (Descriptive.seqPrefix x₁ N).length ≤ m := by
          rw [Descriptive.length_seqPrefix]; exact hge
        have hl₂ : (Descriptive.seqPrefix x₂ N).length ≤ m := by
          rw [Descriptive.length_seqPrefix]; exact hge
        rw [List.getElem?_eq_none hl₁, List.getElem?_eq_none hl₂]
        simp [hN m hge]
  refine ⟨fun ⟨Nu, hNu, hag, st₁, hst₁R, st₂, hst₂R, _, _, _, _, htr₁, htr₂, hp₁, hp₂, hodd⟩ ↦ ?_,
    fun hodd ↦ ?_⟩
  · obtain ⟨N, rfl⟩ := exists_nat_of_mem_omega0 hNu
    have hN : ∀ m ≥ N, x₁ m = x₂ m := fun m hm ↦ by
      have hord : (N : Ordinal.{u}).toZFSet = (m : Ordinal.{u}).toZFSet ∨
          (N : Ordinal.{u}).toZFSet ∈ (m : Ordinal.{u}).toZFSet :=
        (eq_or_lt_of_le hm).imp (fun e ↦ by rw [e])
          (fun hlt ↦ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))
      exact natToZF_inj (pair_mem_baireReal_iff.mp (hag _ (natToZF_mem_omega0 m) hord
        _ (natToZF_mem_omega0 _) (pair_mem_baireReal_iff.mpr rfl)))
    obtain ⟨t₁, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hst₁R
    obtain ⟨t₂, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hst₂R
    rw [pair_mem_baireReal_iff.mp hp₁, pair_mem_baireReal_iff.mp hp₂] at hodd
    have hcode := (appBinNat_iff oddDiffCode _ _ _).mp hodd
    rw [isPrefixTrace_iff.mp htr₁ N, isPrefixTrace_iff.mp htr₂ N] at hcode
    dsimp only [oddDiffCode] at hcode
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hset_eq hN] at hcode
    split_ifs at hcode with h
    exact h
  · obtain ⟨N, hN⟩ := hev
    let t₁ : ℕ → ℕ := fun j ↦ Denumerable.eqv (List ℕ) (Descriptive.seqPrefix x₁ j)
    let t₂ : ℕ → ℕ := fun j ↦ Denumerable.eqv (List ℕ) (Descriptive.seqPrefix x₂ j)
    refine ⟨_, natToZF_mem_omega0 N, fun m hm hord v _ hv ↦ ?_,
      _root_.ZFSet.baireRealToZFSet.{u} t₁, _root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial,
      _root_.ZFSet.baireRealToZFSet.{u} t₂, _root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial,
      _, natToZF_mem_omega0 _, _, natToZF_mem_omega0 _,
      isPrefixTrace_iff.mpr fun _ ↦ rfl, isPrefixTrace_iff.mpr fun _ ↦ rfl,
      pair_mem_baireReal_iff.mpr rfl, pair_mem_baireReal_iff.mpr rfl,
      (appBinNat_iff oddDiffCode _ _ _).mpr ?_⟩
    · obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0 hm
      have hNk : N ≤ k := hord.elim (fun e ↦ (natToZF_inj e).le)
        (fun hlt ↦ (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt)).le)
      rw [pair_mem_baireReal_iff.mp hv, hN k hNk]; exact pair_mem_baireReal_iff.mpr rfl
    · dsimp only [oddDiffCode, t₁, t₂]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hset_eq hN]
      split_ifs
      rfl

private def EvEqZF (a b : _root_.ZFSet.{u}) : Prop :=
  ∃ u ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
    ∀ m ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet, (u = m ∨ u ∈ m) →
      ∀ v ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet,
        _root_.ZFSet.pair m v ∈ a → _root_.ZFSet.pair m v ∈ b

private lemma evEqZF_iff (x₁ x₂ : ℕ → ℕ) :
    EvEqZF (_root_.ZFSet.baireRealToZFSet.{u} x₁) (_root_.ZFSet.baireRealToZFSet.{u} x₂) ↔
      ∃ N : ℕ, ∀ m ≥ N, x₁ m = x₂ m := by
  refine ⟨fun ⟨u, hu, hm⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨_, natToZF_mem_omega0 N, fun m hm hord _ _ hv ↦ ?_⟩⟩
  · obtain ⟨N, rfl⟩ := exists_nat_of_mem_omega0 hu
    refine ⟨N, fun m hge ↦ ?_⟩
    have hord : (N : Ordinal.{u}).toZFSet = (m : Ordinal.{u}).toZFSet ∨
        (N : Ordinal.{u}).toZFSet ∈ (m : Ordinal.{u}).toZFSet :=
      (eq_or_lt_of_le hge).imp (fun e ↦ by rw [e])
        (fun hlt ↦ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))
    exact natToZF_inj (pair_mem_baireReal_iff.mp (hm _ (natToZF_mem_omega0 m) hord
      _ (natToZF_mem_omega0 _) (pair_mem_baireReal_iff.mpr rfl)))
  · obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0 hm
    have hNk : N ≤ k := hord.elim (fun e ↦ (natToZF_inj e).le)
      (fun hlt ↦ (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt)).le)
    rw [pair_mem_baireReal_iff.mp hv, hN k hNk]; exact pair_mem_baireReal_iff.mpr rfl

private lemma isClassDefinable_evEqZF :
    _root_.ZFSet.constructibleReals.{u}.IsClassDefinable 2
      (fun xs ↦ EvEqZF (xs 0).1 (xs 1).1) := by
  have hM := _root_.ZFSet.isInnerModel_constructibleReals.{u}.isZFModel
  let htr := hM.isTransitiveClass
  have hωM := IsZFModel.toZFSet_omega0_mem hM
  exact IsClassDefinable.congr (fun _ ↦
    ⟨fun ⟨u, hu, hm⟩ ↦ ⟨⟨u, htr.mem_of_mem hωM hu⟩, hu, fun m hmω hord v hvω hv ↦
      hm m.1 hmω (hord.imp (congrArg Subtype.val) id) v.1 hvω hv⟩,
     fun ⟨u, hu, hm⟩ ↦ ⟨u.1, hu, fun m hmω hord v hvω hv ↦
      hm ⟨m, htr.mem_of_mem hωM hmω⟩ hmω (hord.imp Subtype.ext id)
        ⟨v, htr.mem_of_mem hωM hvω⟩ hvω hv⟩⟩)
    (isClassDefinable_ex_mem hωM <| isClassDefinable_all_mem hωM <|
      (((IsClassDefinable.of_eq 1 0).or (IsClassDefinable.of_mem 1 0)).imp
        (isClassDefinable_all_mem hωM (((isClassDefinable_pairMem htr).relabel ![1, 0, 3]).imp
          ((isClassDefinable_pairMem htr).relabel ![1, 0, 4])))))

private noncomputable def eZeroQuotientLR : _root_.ZFSet.{u} :=
  let R_all := _root_.ZFSet.baireSetToZFSet.{u} (Set.univ : Set (ℕ → ℕ))
  (R_all.powerset.sep (· ∈ _root_.ZFSet.constructibleReals.{u})).sep fun K ↦
    ∃ a ∈ R_all, ∀ b, b ∈ K ↔ b ∈ R_all ∧ EvEqZF a b

private lemma eZeroQuotientLR_mem_and_nonempty :
    eZeroQuotientLR.{u} ∈ _root_.ZFSet.constructibleReals.{u} ∧
      (∅ : _root_.ZFSet.{u}) ∉ eZeroQuotientLR.{u} ∧
      (∀ x : ℕ → ℕ, (_root_.ZFSet.baireSetToZFSet.{u} Set.univ).sep
        (EvEqZF (_root_.ZFSet.baireRealToZFSet.{u} x)) ∈ eZeroQuotientLR.{u}) ∧
      (∀ {x : ℕ → ℕ} {K : _root_.ZFSet.{u}}, K ∈ eZeroQuotientLR.{u} →
        _root_.ZFSet.baireRealToZFSet.{u} x ∈ K →
        K = (_root_.ZFSet.baireSetToZFSet.{u} Set.univ).sep
          (EvEqZF (_root_.ZFSet.baireRealToZFSet.{u} x))) := by
  let M := _root_.ZFSet.constructibleReals.{u}
  have hM : M.IsZFModel := _root_.ZFSet.isInnerModel_constructibleReals.isZFModel
  let htr := hM.isTransitiveClass
  let R_all := _root_.ZFSet.baireSetToZFSet.{u} (Set.univ : Set (ℕ → ℕ))
  have hRM := PaperLib.ZFSet.baireSetToZFSet_univ_mem_constructibleReals.{u}
  have hQM : eZeroQuotientLR.{u} ∈ M := by
    dsimp only [eZeroQuotientLR]
    exact (IsClassDefinable.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero]
        exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨⟨a, htr.mem_of_mem hRM ha⟩, ha, fun b ↦ hEq b.1⟩,
          fun ⟨a, ha, hEq⟩ ↦ ⟨a.1, ha, fun b ↦
            ⟨fun hbK ↦ (hEq ⟨b, htr.mem_of_mem (xs 0).2 hbK⟩).mp hbK,
             fun hbR ↦ (hEq ⟨b, htr.mem_of_mem hRM hbR.1⟩).mpr hbR⟩⟩⟩) <|
      isClassDefinable_ex_mem hRM (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff
        ((IsClassDefinable.of_mem_const 0 ⟨R_all, hRM⟩).and
          (isClassDefinable_evEqZF.relabel ![1, 0]))))).sep_mem
      htr hM.satisfiesComprehension (IsZFModel.powerset_sep_mem hM hRM)
  refine ⟨hQM, fun hemp ↦ ?_, fun x ↦ ?_, fun {x K} hKQ hxK ↦ ?_⟩
  · dsimp only [eZeroQuotientLR] at hemp
    obtain ⟨_, a, haR, hEq⟩ := _root_.ZFSet.mem_sep.mp hemp
    obtain ⟨x, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp haR
    exact _root_.ZFSet.notMem_empty _ ((hEq _).mpr ⟨haR, (evEqZF_iff x x).mpr ⟨0, fun _ _ ↦ rfl⟩⟩)
  · dsimp only [eZeroQuotientLR]
    have haR : _root_.ZFSet.baireRealToZFSet.{u} x ∈ R_all :=
      _root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial
    have hclsM : R_all.sep (EvEqZF (_root_.ZFSet.baireRealToZFSet.{u} x)) ∈ M :=
      ((isClassDefinable_evEqZF.fix ⟨_, htr.mem_of_mem hRM haR⟩).congr fun _ ↦ Iff.rfl).sep_mem
        htr hM.satisfiesComprehension hRM
    exact _root_.ZFSet.mem_sep.mpr
      ⟨_root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.mem_powerset.mpr _root_.ZFSet.sep_subset, hclsM⟩,
        _, haR, fun _ ↦ _root_.ZFSet.mem_sep⟩
  · dsimp only [eZeroQuotientLR] at hKQ
    obtain ⟨_, a₀, ha₀R, hEq₀⟩ := _root_.ZFSet.mem_sep.mp hKQ
    obtain ⟨x₀, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp ha₀R
    obtain ⟨_, N₀, hN₀⟩ := (hEq₀ _).mp hxK |> And.imp_right (evEqZF_iff x₀ x).mp
    ext b; rw [hEq₀ b, _root_.ZFSet.mem_sep]; refine and_congr_right fun hbR ↦ ?_
    obtain ⟨x', _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hbR
    rw [evEqZF_iff, evEqZF_iff]
    exact ⟨fun ⟨N₁, hN₁⟩ ↦ ⟨max N₀ N₁, fun m hm ↦
      (hN₀ m (le_of_max_le_left hm)).symm.trans (hN₁ m (le_of_max_le_right hm))⟩,
      fun ⟨N₁, hN₁⟩ ↦ ⟨max N₀ N₁, fun m hm ↦
        (hN₀ m (le_of_max_le_left hm)).trans (hN₁ m (le_of_max_le_right hm))⟩⟩

private noncomputable def flipSetOfChoice (c : _root_.ZFSet.{u}) : Set (ℕ → Bool) :=
  let R_all := _root_.ZFSet.baireSetToZFSet.{u} (Set.univ : Set (ℕ → ℕ))
  {z | ∃ K ∈ eZeroQuotientLR.{u}, ∃ r ∈ R_all,
    _root_.ZFSet.baireRealToZFSet.{u} (fun n ↦ (z n).toNat) ∈ K ∧ _root_.ZFSet.pair K r ∈ c ∧
      IsOddFinDiff R_all (_root_.ZFSet.baireRealToZFSet.{u} (fun n ↦ (z n).toNat)) r}

private lemma flipAt_mem_flipSetOfChoice_iff_not {c : _root_.ZFSet.{u}}
    (hcF : _root_.ZFSet.IsFunc eZeroQuotientLR.{u} (_root_.ZFSet.sUnion eZeroQuotientLR.{u}) c)
    (hcMem : ∀ K ∈ eZeroQuotientLR.{u}, ∀ r, _root_.ZFSet.pair K r ∈ c → r ∈ K)
    (n : ℕ) (z : ℕ → Bool) :
    PiNat.flipAt n z ∈ flipSetOfChoice.{u} c ↔ z ∉ flipSetOfChoice.{u} c := by
  obtain ⟨_, _, hclsQ, hcls_eq⟩ := eZeroQuotientLR_mem_and_nonempty.{u}
  let bz : ℕ → ℕ := fun m ↦ (z m).toNat
  let Kz := (_root_.ZFSet.baireSetToZFSet.{u} Set.univ).sep
    (EvEqZF (_root_.ZFSet.baireRealToZFSet.{u} bz))
  have hKzQ : Kz ∈ eZeroQuotientLR.{u} := hclsQ bz
  obtain ⟨rSet, hKzr, hr_uniq⟩ := hcF.2 Kz hKzQ
  obtain ⟨hrR, hev_zr⟩ := _root_.ZFSet.mem_sep.mp (hcMem Kz hKzQ rSet hKzr)
  obtain ⟨rz, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hrR
  have hev_nat : ∃ N : ℕ, ∀ m ≥ N, bz m = rz m := (evEqZF_iff bz rz).mp hev_zr
  have hev_fl : ∃ N : ℕ, ∀ m ≥ N, (PiNat.flipAt n z m).toNat = rz m :=
    let ⟨N, hN⟩ := hev_nat
    ⟨max N (n + 1), fun m hm ↦ by
      rw [PiNat.flipAt_apply_of_ne (by omega)]; exact hN m (le_of_max_le_left hm)⟩
  have hzKz : _root_.ZFSet.baireRealToZFSet.{u} bz ∈ Kz := _root_.ZFSet.mem_sep.mpr
    ⟨_root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial, (evEqZF_iff bz bz).mpr ⟨0, fun _ _ ↦ rfl⟩⟩
  have hfKz : _root_.ZFSet.baireRealToZFSet.{u} (fun m ↦ (PiNat.flipAt n z m).toNat) ∈ Kz :=
    _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial,
      (evEqZF_iff bz _).mpr ⟨n + 1, fun m hm ↦ by
        dsimp only [bz]; rw [PiNat.flipAt_apply_of_ne (by omega)]⟩⟩
  have hmem : ∀ (w : ℕ → Bool),
      _root_.ZFSet.baireRealToZFSet.{u} (fun m ↦ (w m).toNat) ∈ Kz →
      (∃ N : ℕ, ∀ m ≥ N, (w m).toNat = rz m) →
      (w ∈ flipSetOfChoice.{u} c ↔ Odd ({m : ℕ | w m ≠ decide (rz m ≠ 0)}.ncard)) :=
    fun w hwKz hev_w ↦ by
      have hb_eq : ∀ m, decide ((w m).toNat ≠ 0) = w m := fun m ↦ by cases w m <;> rfl
      have hset : {m : ℕ | decide ((w m).toNat ≠ 0) ≠ decide (rz m ≠ 0)} =
          {m : ℕ | w m ≠ decide (rz m ≠ 0)} := by
        ext m; simp only [Set.mem_ofPred_eq, hb_eq]
      simp only [flipSetOfChoice, Set.mem_ofPred_eq]
      refine ⟨fun ⟨K', hK'Q, r', _, hwK', hK'r', hodd⟩ ↦ ?_,
        fun hodd ↦ ⟨Kz, hKzQ, _, hrR, hwKz, hKzr, (isOddFinDiff_iff hev_w).mpr
          (by rwa [hset])⟩⟩
      have hK'Eq : K' = Kz := (hcls_eq hK'Q hwK').trans (hcls_eq hKzQ hwKz).symm
      rw [hK'Eq] at hK'r'
      have hr'Eq := hr_uniq r' hK'r'
      rw [hr'Eq] at hodd
      have hodd' := (isOddFinDiff_iff hev_w).mp hodd
      rwa [hset] at hodd'
  rw [hmem (PiNat.flipAt n z) hfKz hev_fl, hmem z hzKz hev_nat]
  have hfin : {m : ℕ | z m ≠ decide (rz m ≠ 0)}.Finite :=
    let ⟨N, hN⟩ := hev_nat
    (Set.finite_lt_nat N).subset fun m hm ↦ by
      by_contra hge; apply hm
      have hbm : (z m).toNat = rz m := hN m (not_lt.mp hge)
      rw [← hbm]; cases z m <;> decide
  let f : ℕ → Bool := fun m ↦ decide (rz m ≠ 0)
  change Odd {m : ℕ | PiNat.flipAt n z m ≠ f m}.ncard ↔ ¬ Odd {m : ℕ | z m ≠ f m}.ncard
  have hfin' : {m : ℕ | z m ≠ f m}.Finite := hfin
  clear_value f
  clear Kz bz hKzQ hKzr hr_uniq hrR hev_zr hev_nat hev_fl hzKz hfKz hmem hfin
  clear hclsQ hcls_eq hcF hcMem
  by_cases hn : n ∈ {m : ℕ | z m ≠ f m}
  · have hS' : {m : ℕ | PiNat.flipAt n z m ≠ f m} = {m : ℕ | z m ≠ f m} \ {n} := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      rcases eq_or_ne m n with rfl | hne
      · have hzr : z m ≠ f m := hn
        rw [PiNat.flipAt_apply_self]
        cases hzm : z m <;> cases hfm : f m <;> simp [hzm, hfm] at hzr ⊢
      · simp [PiNat.flipAt_apply_of_ne hne, hne]
    have hcard : {m : ℕ | PiNat.flipAt n z m ≠ f m}.ncard + 1 = {m : ℕ | z m ≠ f m}.ncard := by
      rw [hS']; exact Set.ncard_sdiff_singleton_add_one hn hfin'
    rw [← hcard, Nat.odd_add_one, Decidable.not_not]
  · have hS' : {m : ℕ | PiNat.flipAt n z m ≠ f m} = insert n {m : ℕ | z m ≠ f m} := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      rcases eq_or_ne m n with rfl | hne
      · have hzr : ¬ z m ≠ f m := hn
        rw [PiNat.flipAt_apply_self]
        cases hzm : z m <;> cases hfm : f m <;> simp [hzm, hfm] at hzr ⊢
      · simp [PiNat.flipAt_apply_of_ne hne, hne]
    rw [hS', Set.ncard_insert_of_notMem hn hfin', Nat.odd_add_one]

private lemma isClassDefinable_isOddFinDiff :
    _root_.ZFSet.constructibleReals.{u}.IsClassDefinable 2 (fun xs ↦
      IsOddFinDiff (_root_.ZFSet.baireSetToZFSet.{u} Set.univ) (xs 0).1 (xs 1).1) := by
  have hM := _root_.ZFSet.isInnerModel_constructibleReals.{u}.isZFModel
  let htr := hM.isTransitiveClass
  have hωM := IsZFModel.toZFSet_omega0_mem hM
  have hRM := PaperLib.ZFSet.baireSetToZFSet_univ_mem_constructibleReals.{u}
  have hz1M := IsZFModel.natToZFSet_mem hM 1
  refine IsClassDefinable.congr (fun xs ↦ by
    simp only [IsOddFinDiff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun ⟨N, hN, hag, st₁, hst₁, st₂, hst₂, s₁, hs₁, s₂, hs₂, ht₁, ht₂, hp₁, hp₂, ho⟩ ↦
      ⟨⟨N, htr.mem_of_mem hωM hN⟩, hN,
        fun m hm hord v hv ha ↦ hag m.1 hm (hord.imp (congrArg Subtype.val) id) v.1 hv ha,
        ⟨st₁, htr.mem_of_mem hRM hst₁⟩, hst₁, ⟨st₂, htr.mem_of_mem hRM hst₂⟩, hst₂,
        ⟨s₁, htr.mem_of_mem hωM hs₁⟩, hs₁, ⟨s₂, htr.mem_of_mem hωM hs₂⟩, hs₂,
        ht₁, ht₂, hp₁, hp₂, ho⟩,
     fun ⟨N, hN, hag, st₁, hst₁, st₂, hst₂, s₁, hs₁, s₂, hs₂, ht₁, ht₂, hp₁, hp₂, ho⟩ ↦
      ⟨N.1, hN, fun m hm hord v hv ha ↦ hag ⟨m, htr.mem_of_mem hωM hm⟩ hm
        (hord.imp Subtype.ext id) ⟨v, htr.mem_of_mem hωM hv⟩ hv ha,
        st₁.1, hst₁, st₂.1, hst₂, s₁.1, hs₁, s₂.1, hs₂, ht₁, ht₂, hp₁, hp₂, ho⟩⟩) <|
    isClassDefinable_ex_mem hωM <|
      (isClassDefinable_all_mem hωM <|
        (((IsClassDefinable.of_eq 1 0).or (IsClassDefinable.of_mem 1 0)).imp
          (isClassDefinable_all_mem hωM (((isClassDefinable_pairMem htr).relabel ![1, 0, 3]).imp
            ((isClassDefinable_pairMem htr).relabel ![1, 0, 4]))))).and <|
      isClassDefinable_ex_mem hRM <| isClassDefinable_ex_mem hRM <|
        isClassDefinable_ex_mem hωM <| isClassDefinable_ex_mem hωM <|
          (isClassDefinable_isPrefixTrace.relabel ![5, 3]).and <|
            (isClassDefinable_isPrefixTrace.relabel ![6, 2]).and <|
              ((isClassDefinable_pairMem htr).relabel ![4, 1, 3]).and <|
                ((isClassDefinable_pairMem htr).relabel ![4, 0, 2]).and <|
                  (((isClassDefinable_appBinNat (G := oddDiffCode) 2 1 0).fix
                    ⟨((1 : ℕ) : Ordinal.{u}).toZFSet, hz1M⟩).relabel ![0, 1])

private noncomputable def bmPullbackSet (c : _root_.ZFSet.{u}) (u : List Bool) : _root_.ZFSet.{u} :=
  let R_all := _root_.ZFSet.baireSetToZFSet.{u} (Set.univ : Set (ℕ → ℕ))
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  R_all.sep fun ax ↦ ∃ st ∈ R_all, ∃ y ∈ R_all,
    ∃ K ∈ eZeroQuotientLR.{u}, ∃ r ∈ R_all,
      IsPrefixTrace ax st ∧
      (∀ k ∈ ωSet, ∀ s ∈ ωSet, ∀ b ∈ ωSet,
        _root_.ZFSet.pair (insert k k) s ∈ st → _root_.ZFSet.pair k b ∈ y →
          AppBinNat (binNatFuncSet.{u} (psiBitCode u)) s k b) ∧
      y ∈ K ∧ _root_.ZFSet.pair K r ∈ c ∧ IsOddFinDiff R_all y r

private lemma bmPullback_mem_constructibleReals {c : _root_.ZFSet.{u}}
    (hcM : c ∈ _root_.ZFSet.constructibleReals.{u}) (u : List Bool) :
    _root_.ZFSet.baireSetToZFSet.{u} (bmPlayMap u ⁻¹' flipSetOfChoice.{u} c) ∈
      _root_.ZFSet.constructibleReals.{u} := by
  have hM := _root_.ZFSet.isInnerModel_constructibleReals.{u}.isZFModel
  let htr := hM.isTransitiveClass
  have hωM := IsZFModel.toZFSet_omega0_mem hM
  have hRM := PaperLib.ZFSet.baireSetToZFSet_univ_mem_constructibleReals.{u}
  have hQM := eZeroQuotientLR_mem_and_nonempty.{u}.1
  have hAM : bmPullbackSet.{u} c u ∈ _root_.ZFSet.constructibleReals.{u} := by
    dsimp only [bmPullbackSet]
    exact (IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨st, hst, y, hy, K, hK, r, hr, htrAx, hbit, hyK, hKc, hodd⟩ ↦
        ⟨⟨st, htr.mem_of_mem hRM hst⟩, hst, ⟨y, htr.mem_of_mem hRM hy⟩, hy,
          ⟨K, htr.mem_of_mem hQM hK⟩, hK, ⟨r, htr.mem_of_mem hRM hr⟩, hr, htrAx,
          fun k hk s hs b hb _ hk' hks hkb ↦ hbit k.1 hk s.1 hs b.1 hb (hk' ▸ hks) hkb,
          hyK, hKc, hodd⟩,
       fun ⟨st, hst, y, hy, K, hK, r, hr, htrAx, hbit, hyK, hKc, hodd⟩ ↦
        ⟨st.1, hst, y.1, hy, K.1, hK, r.1, hr, htrAx,
          fun k hk s hs b hb hks hkb ↦ let hkM := htr.mem_of_mem hωM hk
            hbit ⟨k, hkM⟩ hk ⟨s, htr.mem_of_mem hωM hs⟩ hs ⟨b, htr.mem_of_mem hωM hb⟩ hb
              ⟨insert k k, IsZFModel.insert_mem hM hkM hkM⟩ rfl hks hkb,
          hyK, hKc, hodd⟩⟩) <|
      isClassDefinable_ex_mem hRM <| isClassDefinable_ex_mem hRM <|
        isClassDefinable_ex_mem hQM <| isClassDefinable_ex_mem hRM <|
          (isClassDefinable_isPrefixTrace.relabel ![4, 3]).and <|
          (isClassDefinable_all_mem hωM <| isClassDefinable_all_mem hωM <|
            isClassDefinable_all_mem hωM <| IsClassDefinable.all <|
              ((isClassDefinable_isInsert htr).relabel ![3, 3, 0]).imp <|
                ((isClassDefinable_pairMem htr).relabel ![0, 2, 7]).imp <|
                  ((isClassDefinable_pairMem htr).relabel ![3, 1, 6]).imp <|
                    isClassDefinable_appBinNat (G := psiBitCode u) 2 3 1).and <|
          (IsClassDefinable.of_mem 2 1).and <|
            (isClassDefinable_pairMem_const htr ⟨c, hcM⟩ 1 0).and
              (isClassDefinable_isOddFinDiff.relabel ![2, 0])).sep_mem
      htr hM.satisfiesComprehension hRM
  have hpsi_bit : ∀ (x : ℕ → ℕ) (m : ℕ),
      psiBitCode u (Denumerable.eqv (List ℕ) (Descriptive.seqPrefix x (m + 1))) m =
        (bmPlayMap u x m).toNat := fun x m ↦ by
    dsimp only [psiBitCode]; rw [Equiv.symm_apply_apply]
    exact congrArg Bool.toNat (bmPlayMap_congr u fun i hi ↦
      (PiNat.prependWord_apply_of_lt
        (by rw [Descriptive.length_seqPrefix]; exact hi)).trans
        (Descriptive.getElem_seqPrefix x (m + 1) i
          (by rw [Descriptive.length_seqPrefix]; exact hi)))
  have hAEq : _root_.ZFSet.baireSetToZFSet.{u} (bmPlayMap u ⁻¹' flipSetOfChoice.{u} c) =
      bmPullbackSet.{u} c u := by
    ext ax; dsimp only [bmPullbackSet]; rw [_root_.ZFSet.mem_sep]
    refine ⟨fun hax ↦ ?_,
      fun ⟨haxR, st, hstR, y, hyR, K, hKQ, r, hrR, htrAx, hbit, hyK, hKc, ho⟩ ↦ ?_⟩
    · obtain ⟨x, ⟨K, hKQ, r, hrR, hyK, hKc, ho⟩, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hax
      let t : ℕ → ℕ := fun j ↦ Denumerable.eqv (List ℕ) (Descriptive.seqPrefix x j)
      refine ⟨_root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial,
        _root_.ZFSet.baireRealToZFSet.{u} t, _root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial,
        _root_.ZFSet.baireRealToZFSet.{u} (fun m ↦ (bmPlayMap u x m).toNat),
        _root_.ZFSet.mem_baireSetToZFSet_iff.mpr trivial, K, hKQ, r, hrR,
        isPrefixTrace_iff.mpr fun _ ↦ rfl, fun k hk s _ b _ hks hkb ↦ ?_, hyK, hKc, ho⟩
      obtain ⟨m, rfl⟩ := exists_nat_of_mem_omega0 hk
      have hs := pair_mem_baireReal_iff.mp ((natToZF_succ m).symm ▸ hks)
      have hb := pair_mem_baireReal_iff.mp hkb
      rw [hs, hb]
      exact (appBinNat_iff (psiBitCode u) _ _ _).mpr (hpsi_bit x m)
    · obtain ⟨x, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp haxR
      obtain ⟨t, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hstR
      obtain ⟨yfn, _, rfl⟩ := _root_.ZFSet.mem_baireSetToZFSet.mp hyR
      have ht := isPrefixTrace_iff.mp htrAx
      have hyEq : yfn = fun m ↦ (bmPlayMap u x m).toNat := funext fun m ↦ by
        have hb := hbit _ (natToZF_mem_omega0 m) _ (natToZF_mem_omega0 (t (m + 1))) _
          (natToZF_mem_omega0 (yfn m)) (natToZF_succ m ▸ pair_mem_baireReal_iff.mpr rfl)
          (pair_mem_baireReal_iff.mpr rfl)
        have hc := (appBinNat_iff (psiBitCode u) _ _ _).mp hb
        rw [ht (m + 1), hpsi_bit x m] at hc; exact hc.symm
      subst hyEq
      exact _root_.ZFSet.mem_baireSetToZFSet_iff.mpr ⟨K, hKQ, r, hrR, hyK, hKc, ho⟩
  rw [hAEq]; exact hAM

/-- **Mycielski–Steinhaus Obstruction in $L(\mathbb{R})$**: if Gödel's constructible reals universe
`ZFSet.constructibleReals` satisfies `SatisfiesRealDeterminacy`, then it does not satisfy
`SatisfiesChoice`. -/
theorem not_satisfiesChoice_constructibleReals_of_satisfiesRealDeterminacy
    (hAD : SatisfiesRealDeterminacy _root_.ZFSet.constructibleReals.{u}) :
    ¬ SatisfiesChoice _root_.ZFSet.constructibleReals.{u} := by
  intro hAC
  obtain ⟨hQM, h0Q, _, _⟩ := eZeroQuotientLR_mem_and_nonempty.{u}
  obtain ⟨c, hcM, hcF, hcMem⟩ := hAC eZeroQuotientLR.{u} hQM h0Q
  obtain ⟨u, huNot⟩ :=
    Descriptive.exists_not_isDetermined_banachMazurPayoff_of_forall_mem_flipAt_iff_not
      (flipAt_mem_flipSetOfChoice_iff_not hcF hcMem)
  have hDetA := satisfiesRealDeterminacy_constructibleReals_iff.mp hAD
    (bmPlayMap u ⁻¹' flipSetOfChoice.{u} c) (bmPullback_mem_constructibleReals hcM u)
  let eW := nonemptyWordBoolEquivNat
  have hLiftEq : bmPlayMap u ⁻¹' flipSetOfChoice.{u} c =
      Descriptive.liftPayoffInjective eW
        (Descriptive.banachMazurPayoff (Descriptive.shiftSet u (flipSetOfChoice.{u} c))) := by
    ext x; rw [Descriptive.mem_liftPayoffInjective_iff]
    refine ⟨fun hx ↦ Or.inr ⟨eW.symm ∘ x, hx, funext fun m ↦ eW.apply_symm_apply (x m)⟩, ?_⟩
    rintro (⟨k, _, hnot⟩ | ⟨ws, hws, rfl⟩)
    · exact (hnot ⟨eW.symm (x (2 * k + 1)), eW.apply_symm_apply _⟩).elim
    · simpa [bmPlayMap, eW, Function.comp_def] using hws
  rw [hLiftEq] at hDetA
  exact huNot (hDetA.of_liftPayoffInjective eW.injective)

/-- Under `SatisfiesRealDeterminacy ZFSet.constructibleReals`, `ZFSet.constructibleReals` is not a
transitive $\mathrm{ZFC}$-model class. -/
theorem not_isZFCModel_constructibleReals_of_satisfiesRealDeterminacy
    (hAD : SatisfiesRealDeterminacy _root_.ZFSet.constructibleReals.{u}) :
    ¬ IsZFCModel _root_.ZFSet.constructibleReals.{u} :=
  fun h ↦ not_satisfiesChoice_constructibleReals_of_satisfiesRealDeterminacy hAD h.satisfiesChoice

/-- Under `SatisfiesRealDeterminacy ZFSet.constructibleReals`, `ZFSet.constructibleReals` is not an
inner model of $\mathrm{ZFC}$. -/
theorem not_isInnerModelZFC_constructibleReals_of_satisfiesRealDeterminacy
    (hAD : SatisfiesRealDeterminacy _root_.ZFSet.constructibleReals.{u}) :
    ¬ IsInnerModelZFC _root_.ZFSet.constructibleReals.{u} :=
  fun h ↦ not_satisfiesChoice_constructibleReals_of_satisfiesRealDeterminacy hAD h.satisfiesChoice

end ConstructibleRealsDeterminacy

end PaperLib.ZFClass
