module

public import PaperLib.SetTheory.FineStructureDeterminacy.SharpGamePositions

/-!
# Moschovakis Open-Game Winning Hierarchy inside $L[x]$

For any tree `T : tree ℕ` and ordinal `μ`, this module constructs the transfinite Moschovakis
open-game winning hierarchy `winSet T μ α ⊆ AllPos μ` and its prefix functions
`winSeq T μ α ∈ L[treeReal T]`, proves $\Delta_0$ definability and uniqueness of `isWinSeqF`,
and proves cardinality stabilization at some ordinal `αStar`.

## Main declarations
* `Descriptive.winStep`, `Descriptive.winSet`, `Descriptive.exists_winSet_stabilize`,
  `Descriptive.winSeq`.
* `Descriptive.isWinStepMemF`, `Descriptive.isWinStepF`, `Descriptive.isWinSeqF`.
* `Descriptive.winStep_mem_LClass`, `Descriptive.winSeq_mem_LClass`,
  `Descriptive.winSet_mem_LClass`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal Cardinal
open ZFSet ZFClass

namespace Descriptive

/-! ### Section 3: Moschovakis open-game winning hierarchy in $L[\text{treeReal } T]$ -/

section WinningHierarchy

/-- One step of the Moschovakis open-game winning operator for Player II. -/
noncomputable def winStep (μ : Ordinal.{u}) (W : ZFSet.{u}) : ZFSet.{u} :=
  (AllPos μ).sep fun p ↦
    p ∈ W ∨
    ∃ m : ℕ, IsFn p (zfNat.{u} m) ∧
      ((Even m ∧ ∀ mv ∈ MoveSet μ, insert (pair (zfNat.{u} m) mv) p ∈ W) ∨
       (Odd m ∧ ∃ n : ℕ,
         insert (pair (zfNat.{u} m) (pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅))) p ∈ W))

lemma mem_winStep_iff {μ : Ordinal.{u}} {W p : ZFSet.{u}} :
    p ∈ winStep μ W ↔
      p ∈ AllPos μ ∧
      (p ∈ W ∨
       ∃ m : ℕ, IsFn p (zfNat.{u} m) ∧
         ((Even m ∧ ∀ mv ∈ MoveSet μ, insert (pair (zfNat.{u} m) mv) p ∈ W) ∨
          (Odd m ∧ ∃ n : ℕ,
            insert (pair (zfNat.{u} m) (pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅))) p ∈ W))) := by
  simp only [winStep, mem_sep]

lemma winStep_subset_allPos (μ : Ordinal.{u}) (W : ZFSet.{u}) :
    winStep μ W ⊆ AllPos μ :=
  fun _ hp ↦ (mem_sep.mp hp).1

lemma subset_winStep {μ : Ordinal.{u}} {W : ZFSet.{u}} (hW : W ⊆ AllPos μ) :
    W ⊆ winStep μ W :=
  fun _ hp ↦ mem_sep.mpr ⟨hW hp, Or.inl hp⟩

lemma winStep_mono {μ : Ordinal.{u}} {W1 W2 : ZFSet.{u}} (h : W1 ⊆ W2) :
    winStep μ W1 ⊆ winStep μ W2 := by
  intro p hp
  obtain ⟨hpA, hp1 | ⟨m, hm, ⟨hev, hall⟩ | ⟨hodd, n, hn⟩⟩⟩ := mem_sep.mp hp
  · exact mem_sep.mpr ⟨hpA, Or.inl (h hp1)⟩
  · exact mem_sep.mpr ⟨hpA, Or.inr ⟨m, hm, Or.inl ⟨hev, fun mv hmv ↦ h (hall mv hmv)⟩⟩⟩
  · exact mem_sep.mpr ⟨hpA, Or.inr ⟨m, hm, Or.inr ⟨hodd, n, h hn⟩⟩⟩

/-- Transfinite Moschovakis open-game winning hierarchy `winSet T μ α ⊆ AllPos μ`. -/
noncomputable def winSet (T : tree ℕ) (μ : Ordinal.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn α
    (BadPos T μ)
    (fun _ W ↦ winStep μ W)
    (fun o _ ih ↦ (AllPos μ).sep fun p ↦ ∃ b : o.ToType,
      p ∈ ih (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2)

@[simp] lemma winSet_zero (T : tree ℕ) (μ : Ordinal.{u}) :
    winSet T μ 0 = BadPos T μ :=
  Ordinal.limitRecOn_zero _ _ _

lemma winSet_add_one (T : tree ℕ) (μ α : Ordinal.{u}) :
    winSet T μ (α + 1) = winStep μ (winSet T μ α) :=
  Ordinal.limitRecOn_add_one α _ _ _

lemma winSet_limit (T : tree ℕ) (μ : Ordinal.{u}) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    winSet T μ o = (AllPos μ).sep (fun p ↦ ∃ β < o, p ∈ winSet T μ β) := by
  rw [winSet, Ordinal.limitRecOn_limit o _ _ _ ho]
  ext p
  simp only [mem_sep]
  refine and_congr Iff.rfl
    ⟨fun ⟨b, hb⟩ ↦ ⟨(Ordinal.ToType.toOrd b).1, (Ordinal.ToType.toOrd b).2, hb⟩,
     fun ⟨β, hβ, hp⟩ ↦ ⟨Ordinal.ToType.mk ⟨β, hβ⟩, by simpa [winSet] using hp⟩⟩

lemma winSet_subset_allPos (T : tree ℕ) (μ α : Ordinal.{u}) :
    winSet T μ α ⊆ AllPos μ := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [winSet_zero]; exact badPos_subset_allPos T μ
  | add_one α _ => rw [winSet_add_one]; exact winStep_subset_allPos μ _
  | limit o ho _ => rw [winSet_limit T μ ho]; exact fun _ hp ↦ (mem_sep.mp hp).1

lemma winSet_mono (T : tree ℕ) (μ : Ordinal.{u}) {α β : Ordinal.{u}} (h : α ≤ β) :
    winSet T μ α ⊆ winSet T μ β := by
  induction β using Ordinal.limitRecOn generalizing α with
  | zero =>
    rw [le_antisymm h zero_le]
  | add_one β ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact fun _ hp ↦ hp
    · rw [winSet_add_one]
      exact (ih (Order.lt_succ_iff.mp hlt)).trans (subset_winStep (winSet_subset_allPos T μ β))
  | limit o ho ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact fun _ hp ↦ hp
    · intro p hp
      rw [winSet_limit T μ ho, mem_sep]
      exact ⟨winSet_subset_allPos T μ α hp, α, hlt, hp⟩

/-- Stabilization of the monotone hierarchy `winSet T μ` inside `AllPos μ`. -/
theorem exists_winSet_stabilize (T : tree ℕ) (μ : Ordinal.{u}) :
    ∃ αStar : Ordinal.{u},
      winSet T μ (αStar + 1) = winSet T μ αStar ∧
      ∀ δ : Ordinal.{u}, winSet T μ δ ⊆ winSet T μ αStar := by
  classical
  have hfix : ∃ αStar : Ordinal.{u}, winSet T μ (αStar + 1) = winSet T μ αStar := by
    by_contra hno
    push Not at hno
    let S := Shrink.{u} (AllPos μ)
    let θ : Cardinal.{u} := Order.succ #S
    have hstrict (δ : Ordinal.{u}) : ∃ p ∈ winSet T μ (δ + 1), p ∉ winSet T μ δ := by
      by_contra hall
      push Not at hall
      apply hno δ
      exact subset_antisymm hall (winSet_mono T μ (le_of_lt (lt_add_one δ)))
    choose f hf1 hf2 using hstrict
    let g : θ.ord.ToType → S := fun x ↦
      equivShrink (AllPos μ)
        ⟨f (Ordinal.ToType.toOrd x).1,
          winSet_subset_allPos T μ _ (hf1 (Ordinal.ToType.toOrd x).1)⟩
    have hginj : Function.Injective g := by
      intro x1 x2 hEq
      have hsub := (equivShrink (AllPos μ)).injective hEq
      have hfEq : f (Ordinal.ToType.toOrd x1).1 = f (Ordinal.ToType.toOrd x2).1 :=
        congrArg Subtype.val hsub
      rcases lt_trichotomy (Ordinal.ToType.toOrd x1).1 (Ordinal.ToType.toOrd x2).1 with
        hlt | hEqo | hgt
      · have hle : (Ordinal.ToType.toOrd x1).1 + 1 ≤ (Ordinal.ToType.toOrd x2).1 :=
          Order.succ_le_of_lt hlt
        have hmem := winSet_mono T μ hle (hf1 (Ordinal.ToType.toOrd x1).1)
        rw [hfEq] at hmem
        exact (hf2 (Ordinal.ToType.toOrd x2).1 hmem).elim
      · exact Ordinal.ToType.mk.symm.injective (Subtype.ext hEqo)
      · have hle : (Ordinal.ToType.toOrd x2).1 + 1 ≤ (Ordinal.ToType.toOrd x1).1 :=
          Order.succ_le_of_lt hgt
        have hmem := winSet_mono T μ hle (hf1 (Ordinal.ToType.toOrd x2).1)
        rw [← hfEq] at hmem
        exact (hf2 (Ordinal.ToType.toOrd x1).1 hmem).elim
    have hcard : θ ≤ #S := by
      have h1 := Cardinal.mk_le_of_injective hginj
      rw [Cardinal.mk_toType, Cardinal.card_ord] at h1
      exact h1
    exact (Order.lt_succ #S).not_ge hcard
  obtain ⟨αStar, hαStar⟩ := hfix
  refine ⟨αStar, hαStar, fun δ ↦ ?_⟩
  induction δ using Ordinal.limitRecOn with
  | zero => exact winSet_mono T μ zero_le
  | add_one δ ih =>
    rw [winSet_add_one]
    have hstep := winStep_mono (μ := μ) ih
    rw [← winSet_add_one T μ αStar, hαStar] at hstep
    exact hstep
  | limit o ho ih =>
    intro p hp
    rw [winSet_limit T μ ho, mem_sep] at hp
    obtain ⟨_, β, hβ, hpβ⟩ := hp
    exact ih β hβ hpβ

/-- The prefix function `winSeq T μ α` mapping `β.toZFSet ↦ winSet T μ β` for `β < α`. -/
noncomputable def winSeq (T : tree ℕ) (μ : Ordinal.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  mkFn α.toZFSet (fun z ↦ winSet T μ z.rank)

private lemma rank_toZFSet_eq (β : Ordinal.{u}) : β.toZFSet.rank = β :=
  Ordinal.toZFSet_injective (isOrdinal_toZFSet β).toZFSet_rank_eq

lemma pair_mem_winSeq_iff {T : tree ℕ} {μ α : Ordinal.{u}} {x y : ZFSet.{u}} :
    pair x y ∈ winSeq T μ α ↔ ∃ β < α, x = β.toZFSet ∧ y = winSet T μ β := by
  rw [winSeq, pair_mem_mkFn_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨β, hβ, rfl, by rw [rank_toZFSet_eq]⟩
  · rintro ⟨β, hβ, rfl, rfl⟩
    exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, by rw [rank_toZFSet_eq]⟩

lemma isFn_winSeq (T : tree ℕ) (μ α : Ordinal.{u}) : IsFn (winSeq T μ α) α.toZFSet :=
  isFn_mkFn α.toZFSet _

/-! #### $\Delta_0$ formulas for `winStep` and `winSeq` -/

section WinDelta0

variable {α : Type*}

/-- $\Delta_0$ membership predicate for `winStep T μ W` on `p ∈ AllPos μ`. -/
def isWinStepMemF {n : ℕ} (G M w W p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  p.bdMem W ⊔
  bdEx w
    (isFnF (liftT p) (lastVar n) ⊓
     ((bdEx (liftT w) (isTagPairMemF 2 (liftT2 G) (lastVar (n + 1)) (liftT (lastVar n))) ⊓
       bdAll (liftT M)
         (isInsertPairMemF (liftT (lastVar n)) (lastVar (n + 1)) (liftT2 p) (liftT2 W))) ⊔
      (bdEx (liftT w) (isTagPairMemF 3 (liftT2 G) (lastVar (n + 1)) (liftT (lastVar n))) ⊓
       bdEx (liftT w)
         (bdEx (liftT2 M)
           (isMoveNatF (lastVar (n + 2)) (liftT (lastVar (n + 1))) ⊓
            isMoveNoneF (lastVar (n + 2)) ⊓
            isInsertPairMemF (liftT2 (lastVar n)) (lastVar (n + 2))
              (liftT3 p) (liftT3 W))))))

lemma isDelta0_isWinStepMemF {n : ℕ} (G M w W p : Language.set.Term (α ⊕ Fin n)) :
    (isWinStepMemF G M w W p).IsDelta0 :=
  (IsDelta0.mem _ _).sup
    (IsDelta0.bdEx _
      ((isDelta0_isFnF _ _).inf
        (((IsDelta0.bdEx _ (isDelta0_isTagPairMemF 2 _ _ _)).inf
          (IsDelta0.bdAll _ (isDelta0_isInsertPairMemF _ _ _ _))).sup
         ((IsDelta0.bdEx _ (isDelta0_isTagPairMemF 3 _ _ _)).inf
          (IsDelta0.bdEx _ (IsDelta0.bdEx _
            (((isDelta0_isMoveNatF _ _).inf (isDelta0_isMoveNoneF _)).inf
              (isDelta0_isInsertPairMemF _ _ _ _))))))))

lemma realize_isWinStepMemF_zfSet {n : ℕ} (G M w W p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) {T : tree ℕ} {μ0 : Ordinal.{u}}
    (hG : G.realize (Sum.elim v xs) = gameCodeSet.{u} T)
    (hM : M.realize (Sum.elim v xs) = MoveSet μ0)
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega)
    (hpA : p.realize (Sum.elim v xs) ∈ AllPos μ0) :
    (isWinStepMemF G M w W p).Realize v xs ↔
      p.realize (Sum.elim v xs) ∈ winStep μ0 (W.realize (Sum.elim v xs)) := by
  rw [winStep, mem_sep, and_iff_right hpA]
  simp only [isWinStepMemF, realize_sup, realize_inf, realize_bdEx, realize_bdAll,
    realize_isFnF_zfSet, realize_isTagPairMemF_zfSet, realize_isInsertPairMemF_zfSet,
    realize_isMoveNatF_zfSet, realize_isMoveNoneF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hG, hM, hw]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨m0, hm0ω, hfn, ⟨⟨k0, _, htag2⟩, hall⟩ | ⟨⟨k0, _, htag3⟩, n0, hn0ω, mv, hmv,
      ⟨⟨t, hmt⟩, ⟨a, hma⟩⟩, hins⟩⟩
    · obtain ⟨k, _, rfl⟩ := pair_tag2_mem_gameCodeSet_iff.mp htag2
      exact ⟨2 * k, hfn, Or.inl ⟨⟨k, by omega⟩, hall⟩⟩
    · obtain ⟨k, _, rfl⟩ := pair_tag3_mem_gameCodeSet_iff.mp htag3
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hn0ω
      have ha : a = zfNat.{u} n := (pair_inj.mp (hma.symm.trans hmt)).1
      rw [hma, ha] at hins
      exact ⟨2 * k + 1, hfn, Or.inr ⟨⟨k, rfl⟩, n, hins⟩⟩
  · rintro ⟨m, hfn, ⟨⟨k, hk⟩, hall⟩ | ⟨⟨k, hk⟩, n, hn⟩⟩
    · have hm : m = 2 * k := by omega
      subst hm
      exact ⟨zfNat.{u} (2 * k), zfNat_mem_omega (2 * k), hfn, Or.inl
        ⟨⟨zfNat.{u} k, zfNat_mem_omega k, pair_tag2_mem_gameCodeSet_iff.mpr ⟨k, rfl, rfl⟩⟩, hall⟩⟩
    · subst hk
      refine ⟨zfNat.{u} (2 * k + 1), zfNat_mem_omega (2 * k + 1), hfn, Or.inr
        ⟨⟨zfNat.{u} k, zfNat_mem_omega k, pair_tag3_mem_gameCodeSet_iff.mpr ⟨k, rfl, rfl⟩⟩,
         zfNat.{u} n, zfNat_mem_omega n, pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅),
         mem_moveSet_iff.mpr (Or.inl ⟨n, rfl⟩), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hn⟩⟩

/-- $\Delta_0$ formula characterizing `W' = winStep μ W` (for `G, M, A, w`). -/
def isWinStepF {n : ℕ} (G M A w W W' : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isSubsetF W' A ⊓
  bdAll A (((lastVar n).bdMem (liftT W')).iff
    (isWinStepMemF (liftT G) (liftT M) (liftT w) (liftT W) (lastVar n)))

lemma isDelta0_isWinStepF {n : ℕ} (G M A w W W' : Language.set.Term (α ⊕ Fin n)) :
    (isWinStepF G M A w W W').IsDelta0 :=
  (isDelta0_isSubsetF _ _).inf
    (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff (isDelta0_isWinStepMemF _ _ _ _ _)))

lemma realize_isWinStepF_zfSet {n : ℕ} (G M A w W W' : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) {T : tree ℕ} {μ0 : Ordinal.{u}}
    (hG : G.realize (Sum.elim v xs) = gameCodeSet.{u} T)
    (hM : M.realize (Sum.elim v xs) = MoveSet μ0)
    (hA : A.realize (Sum.elim v xs) = AllPos μ0)
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isWinStepF G M A w W W').Realize v xs ↔
      W'.realize (Sum.elim v xs) = winStep μ0 (W.realize (Sum.elim v xs)) := by
  simp only [isWinStepF, realize_inf, realize_isSubsetF_zfSet, realize_bdAll, realize_iff,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hA]
  constructor
  · rintro ⟨hsub, hall⟩
    ext p
    constructor
    · intro hp
      have hpA := hsub hp
      simpa using (realize_isWinStepMemF_zfSet (liftT G) (liftT M) (liftT w) (liftT W) (lastVar n) v
        (Fin.snoc xs p) (by simpa using hG) (by simpa using hM) (by simpa using hw)
        (by simpa using hpA)).mp ((hall p hpA).mp hp)
    · intro hp
      have hpA := winStep_subset_allPos μ0 _ hp
      exact (hall p hpA).mpr
        ((realize_isWinStepMemF_zfSet (liftT G) (liftT M) (liftT w) (liftT W) (lastVar n) v
          (Fin.snoc xs p) (by simpa using hG) (by simpa using hM) (by simpa using hw)
          (by simpa using hpA)).mpr (by simpa using hp))
  · intro hW'
    rw [hW']
    refine ⟨winStep_subset_allPos μ0 _, fun p hpA ↦ ?_⟩
    have hiff := realize_isWinStepMemF_zfSet (liftT G) (liftT M) (liftT w) (liftT W) (lastVar n) v
      (Fin.snoc xs p) (by simpa using hG) (by simpa using hM) (by simpa using hw)
      (by simpa using hpA)
    simpa using hiff.symm

/-- $\Delta_0$ formula characterizing `F = winSeq T μ α` relative to `G, M, A, B, w`. -/
def isWinSeqF {n : ℕ} (F d G M A B w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isOrdF d ⊓ isFnF F d ⊓
  bdAll d
    (((isEmptyF (lastVar n)).imp
        (bdAllApp (liftT F) (lastVar n) ((lastVar (n + 1)).bdEqual (liftT2 B)))) ⊓
     (bdAll (lastVar n)
        ((isSuccF (lastVar (n + 1)) (liftT (lastVar n))).imp
          (bdAllApp (liftT2 F) (liftT (lastVar n))
            (bdAllApp (liftT3 F) (liftT (lastVar (n + 1)))
              (isWinStepF (liftT4 G) (liftT4 M) (liftT4 A) (liftT4 w)
                (lastVar (n + 3)) (liftT (lastVar (n + 2)))))))) ⊓
     (((isEmptyF (lastVar n)).not ⊓
       (bdEx (lastVar n) (isSuccF (lastVar (n + 1)) (liftT (lastVar n)))).not).imp
        (bdAllApp (liftT F) (lastVar n)
          (isSUnionAppF (liftT2 F) (liftT (lastVar n)) (lastVar (n + 1))))))

lemma isDelta0_isWinSeqF {n : ℕ} (F d G M A B w : Language.set.Term (α ⊕ Fin n)) :
    (isWinSeqF F d G M A B w).IsDelta0 :=
  ((isDelta0_isOrdF _).inf (isDelta0_isFnF _ _)).inf
    (IsDelta0.bdAll _
      ((((isDelta0_isEmptyF _).imp (isDelta0_bdAllApp _ _ (IsDelta0.equal _ _))).inf
        (IsDelta0.bdAll _ ((isDelta0_isSuccF _ _).imp
          (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _ (isDelta0_isWinStepF _ _ _ _ _ _)))))).inf
       (((isDelta0_isEmptyF _).not.inf
         (IsDelta0.bdEx _ (isDelta0_isSuccF _ _)).not).imp
         (isDelta0_bdAllApp _ _ (isDelta0_isSUnionAppF _ _ _)))))

lemma realize_isWinSeqF_zfSet {n : ℕ} (F d G M A B w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) {T : tree ℕ} {μ0 : Ordinal.{u}}
    (hG : G.realize (Sum.elim v xs) = gameCodeSet.{u} T)
    (hM : M.realize (Sum.elim v xs) = MoveSet μ0)
    (hA : A.realize (Sum.elim v xs) = AllPos μ0)
    (hB : B.realize (Sum.elim v xs) = BadPos T μ0)
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isWinSeqF F d G M A B w).Realize v xs ↔
      ∃ δ : Ordinal.{u},
        d.realize (Sum.elim v xs) = δ.toZFSet ∧ F.realize (Sum.elim v xs) = winSeq T μ0 δ := by
  simp only [isWinSeqF, realize_inf, realize_imp, realize_not, realize_isOrdF_zfSet,
    realize_isFnF_zfSet, realize_bdAll, realize_bdEx, realize_isEmptyF_zfSet,
    realize_bdAllApp_zfSet, realize_bdEqual, realize_isSuccF_zfSet, realize_isSUnionAppF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨hord, hfn⟩, hrec⟩
    let δ : Ordinal.{u} := (d.realize (Sum.elim v xs)).rank
    have hdEq : d.realize (Sum.elim v xs) = δ.toZFSet := hord.toZFSet_rank_eq.symm
    refine ⟨δ, hdEq, ?_⟩
    have hval : ∀ β : Ordinal.{u}, β < δ →
        ∀ W : ZFSet.{u}, pair β.toZFSet W ∈ F.realize (Sum.elim v xs) → W = winSet T μ0 β := by
      intro β
      induction β using Ordinal.limitRecOn with
      | zero =>
        intro h0 W hW
        have h0mem : (0 : Ordinal.{u}).toZFSet ∈ d.realize (Sum.elim v xs) :=
          hdEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h0
        have hEq := (hrec _ h0mem).1.1 Ordinal.toZFSet_zero W hW
        rw [hEq, hB, winSet_zero]
      | add_one β ih =>
        intro hβ1 W hW
        have hβ : β < δ := (lt_add_one β).trans hβ1
        have hβ1mem : (β + 1).toZFSet ∈ d.realize (Sum.elim v xs) :=
          hdEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ1
        have hβmem : β.toZFSet ∈ (β + 1).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one β)
        obtain ⟨W0, hW0⟩ := hfn.2.1 β.toZFSet (hdEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
        have hW0Eq : W0 = winSet T μ0 β := ih hβ W0 hW0
        have hstep := (hrec _ hβ1mem).1.2 β.toZFSet hβmem (Ordinal.toZFSet_add_one β) W hW W0 hW0
        have hst := (realize_isWinStepF_zfSet (liftT4 G) (liftT4 M) (liftT4 A) (liftT4 w)
          (lastVar (n + 3)) (liftT (lastVar (n + 2))) v
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs (β + 1).toZFSet) β.toZFSet) W) W0)
          (by simpa using hG) (by simpa using hM) (by simpa using hA) (by simpa using hw)).mp hstep
        simp only [realize_lastVar, realize_liftT] at hst
        rw [hst, hW0Eq, winSet_add_one]
      | limit o ho ih =>
        intro hoδ W hW
        have hom : o.toZFSet ∈ d.realize (Sum.elim v xs) :=
          hdEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hoδ
        have hne0 : o.toZFSet ≠ ∅ := fun h0 ↦
          ho.pos.ne' (Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm))
        have hnsucc : ¬ ∃ γ ∈ o.toZFSet, o.toZFSet = insert γ γ := by
          rintro ⟨γ, hγ, hEq⟩
          obtain ⟨β, hβo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
          have hoEq : o = β + 1 :=
            Ordinal.toZFSet_injective (hEq.trans (Ordinal.toZFSet_add_one β).symm)
          exact (lt_irrefl o) (hoEq ▸ ho.succ_lt hβo)
        have hsun := (hrec _ hom).2 ⟨hne0, hnsucc⟩ W hW
        rw [winSet_limit T μ0 ho]
        ext p
        rw [hsun p, mem_sep]
        constructor
        · rintro ⟨x, hxo, y, hxy, hpy⟩
          obtain ⟨β, hβo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxo
          have hyEq : y = winSet T μ0 β := ih β hβo (hβo.trans hoδ) y hxy
          rw [hyEq] at hpy
          exact ⟨winSet_subset_allPos T μ0 β hpy, β, hβo, hpy⟩
        · rintro ⟨_, β, hβo, hpβ⟩
          obtain ⟨y, hy⟩ := hfn.2.1 β.toZFSet
            (hdEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβo.trans hoδ))
          have hyEq : y = winSet T μ0 β := ih β hβo (hβo.trans hoδ) y hy
          exact ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβo, y, hy, hyEq ▸ hpβ⟩
    refine IsFn.ext (hdEq ▸ hfn) (isFn_winSeq T μ0 δ) fun x hx y ↦ ?_
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    rw [pair_mem_winSeq_iff]
    constructor
    · intro hy
      exact ⟨β, hβ, rfl, hval β hβ y hy⟩
    · rintro ⟨β', _, hEq, rfl⟩
      have hβEq : β = β' := Ordinal.toZFSet_injective hEq
      subst hβEq
      obtain ⟨W, hW⟩ := hfn.2.1 β.toZFSet (hdEq ▸ hx)
      rwa [hval β hβ W hW] at hW
  · rintro ⟨δ, hdEq, hFEq⟩
    rw [hdEq, hFEq]
    refine ⟨⟨isOrdinal_toZFSet δ, isFn_winSeq T μ0 δ⟩, fun x hx ↦ ?_⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0 W hW
      have hβ0 : β = 0 := Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm)
      subst hβ0
      obtain ⟨β', _, hEq, rfl⟩ := pair_mem_winSeq_iff.mp hW
      have h0' : (0 : Ordinal.{u}) = β' := Ordinal.toZFSet_injective hEq
      subst h0'; rw [winSet_zero, hB]
    · intro γ hγ hsucc W hW W0 hW0
      obtain ⟨η, hηβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      have hβη : β = η + 1 :=
        Ordinal.toZFSet_injective (hsucc.trans (Ordinal.toZFSet_add_one η).symm)
      subst hβη
      obtain ⟨β', _, hEq1, rfl⟩ := pair_mem_winSeq_iff.mp hW
      obtain ⟨η', _, hEq2, rfl⟩ := pair_mem_winSeq_iff.mp hW0
      have h1 : η + 1 = β' := Ordinal.toZFSet_injective hEq1
      have h2 : η = η' := Ordinal.toZFSet_injective hEq2
      subst h1; subst h2
      refine (realize_isWinStepF_zfSet (liftT4 G) (liftT4 M) (liftT4 A) (liftT4 w)
        (lastVar (n + 3)) (liftT (lastVar (n + 2))) v
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs (η + 1).toZFSet) η.toZFSet)
          (winSet T μ0 (η + 1))) (winSet T μ0 η))
        (by simpa using hG) (by simpa using hM) (by simpa using hA) (by simpa using hw)).mpr ?_
      simp only [realize_lastVar, realize_liftT, winSet_add_one]
    · rintro ⟨hne0, hnsucc⟩ W hW
      have hβ0 : β ≠ 0 := fun h0 ↦ hne0 (h0 ▸ Ordinal.toZFSet_zero)
      have hlim : Order.IsSuccLimit β := by
        rw [Order.isSuccLimit_iff]
        refine ⟨fun hmin ↦ hβ0 (le_antisymm (hmin zero_le) zero_le), ?_⟩
        rw [Order.isSuccPrelimit_iff_succ_lt]
        intro γ hγ
        by_contra hnot
        have hEq : β = γ + 1 := le_antisymm (not_lt.mp hnot) (Order.succ_le_of_lt hγ)
        exact hnsucc ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ,
          hEq ▸ Ordinal.toZFSet_add_one γ⟩
      obtain ⟨β', _, hEq, rfl⟩ := pair_mem_winSeq_iff.mp hW
      have h1 : β = β' := Ordinal.toZFSet_injective hEq
      subst h1
      intro z
      rw [winSet_limit T μ0 hlim, mem_sep]
      constructor
      · rintro ⟨_, γ, hγβ, hzγ⟩
        exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ, winSet T μ0 γ,
          pair_mem_winSeq_iff.mpr ⟨γ, hγβ.trans hβ, rfl, rfl⟩, hzγ⟩
      · rintro ⟨u, hu, y, huy, hzy⟩
        obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
        obtain ⟨γ', _, hEq', rfl⟩ := pair_mem_winSeq_iff.mp huy
        have h2 : γ = γ' := Ordinal.toZFSet_injective hEq'
        subst h2
        exact ⟨winSet_subset_allPos T μ0 γ hzy, γ, hγβ, hzy⟩

end WinDelta0

lemma winStep_mem_LClass (T : tree ℕ) (μ : Ordinal.{u}) {W : ZFSet.{u}}
    (hW : W ∈ LClass (baireRealToZFSet.{u} (treeReal.{u} T))) :
    winStep μ W ∈ LClass (baireRealToZFSet.{u} (treeReal.{u} T)) := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL : (LClass a).IsInnerModel := isInnerModel_relConstructibleClass _
  let GL : LClass a := ⟨gameCodeSet.{u} T, gameCodeSet_mem_LClass T⟩
  let ML : LClass a := ⟨MoveSet μ, moveSet_mem_of_isInnerModel hL μ⟩
  let wL : LClass a := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
  let WL : LClass a := ⟨W, hW⟩
  let φ : Language.set.BoundedFormula (LClass a) 1 :=
    isWinStepMemF (Term.var (Sum.inl GL)) (Term.var (Sum.inl ML))
      (Term.var (Sum.inl wL)) (Term.var (Sum.inl WL)) (lastVar 0)
  have hEq : winStep μ W = (AllPos μ).sep (fun p ↦ φ.Realize Subtype.val ![p]) := by
    ext p
    rw [mem_sep]
    constructor
    · intro hp
      have hpA := winStep_subset_allPos μ W hp
      exact ⟨hpA, (realize_isWinStepMemF_zfSet _ _ _ _ _ Subtype.val ![p]
        rfl rfl rfl hpA).mpr hp⟩
    · rintro ⟨hpA, hφ⟩
      exact (realize_isWinStepMemF_zfSet _ _ _ _ _ Subtype.val ![p]
        rfl rfl rfl hpA).mp hφ
  rw [hEq]
  exact hL.sep_of_delta0 (allPos_mem_of_isInnerModel hL μ) φ (isDelta0_isWinStepMemF _ _ _ _ _)

/-- Every prefix `winSeq T μ α` of the Moschovakis open-game hierarchy belongs to
`L[treeReal T]`. -/
theorem winSeq_mem_LClass (T : tree ℕ) (μ : Ordinal.{u}) (α : Ordinal.{u}) :
    winSeq T μ α ∈ LClass (baireRealToZFSet.{u} (treeReal.{u} T)) := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL : (LClass a).IsInnerModel := isInnerModel_relConstructibleClass _
  have hrc := hL.isRudimentaryClosed
  have hG : gameCodeSet.{u} T ∈ LClass a := gameCodeSet_mem_LClass T
  have hM : MoveSet μ ∈ LClass a := moveSet_mem_of_isInnerModel hL μ
  have hA : AllPos μ ∈ LClass a := allPos_mem_of_isInnerModel hL μ
  have hB : BadPos T μ ∈ LClass a := badPos_mem_LClass T μ
  have hw : ZFSet.omega ∈ LClass a := hrc.omega_mem
  have hstep_set : ∀ β : Ordinal.{u}, winSeq T μ β ∈ LClass a → winSet T μ β ∈ LClass a := by
    intro β hseq
    induction β using Ordinal.limitRecOn with
    | zero => rw [winSet_zero]; exact hB
    | add_one β _ =>
      rw [winSet_add_one]
      have hpair : pair β.toZFSet (winSet T μ β) ∈ LClass a :=
        hL.isTransitiveClass.mem_of_mem hseq (pair_mem_winSeq_iff.mpr ⟨β, lt_add_one β, rfl, rfl⟩)
      obtain ⟨u, hu, hwu⟩ := exists_mem_pair_mem_right β.toZFSet (winSet T μ β)
      have hWβ : winSet T μ β ∈ LClass a :=
        hL.isTransitiveClass.mem_of_mem (hL.isTransitiveClass.mem_of_mem hpair hu) hwu
      exact winStep_mem_LClass T μ hWβ
    | limit o ho _ =>
      let oL : LClass a := ⟨o.toZFSet, hL.toZFSet_mem o⟩
      let FL : LClass a := ⟨winSeq T μ o, hseq⟩
      let φ : Language.set.BoundedFormula (LClass a) 1 :=
        bdEx (Term.var (Sum.inl oL))
          (bdExApp (Term.var (Sum.inl FL)) (lastVar 1)
            ((liftT2 (lastVar 0)).bdMem (lastVar 2)))
      have hEq : winSet T μ o = (AllPos μ).sep (fun p ↦ φ.Realize Subtype.val ![p]) := by
        ext p
        rw [winSet_limit T μ ho, mem_sep, mem_sep]
        refine and_congr Iff.rfl ?_
        have hlv0 : (lastVar (α := LClass a) 0).realize (Sum.elim Subtype.val ![p]) = p := rfl
        simp only [φ, realize_bdEx, realize_bdExApp_zfSet, Term.realize_bdMem,
          ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
          Term.realize_var, Sum.elim_inl, realize_lastVar, realize_liftT, hlv0, oL, FL]
        constructor
        · rintro ⟨β, hβo, hpβ⟩
          exact ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβo, winSet T μ β,
            pair_mem_winSeq_iff.mpr ⟨β, hβo, rfl, rfl⟩, hpβ⟩
        · rintro ⟨x, hxo, y, hxy, hpy⟩
          obtain ⟨β, hβo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxo
          obtain ⟨β', _, hEq', rfl⟩ := pair_mem_winSeq_iff.mp hxy
          have h1 : β = β' := Ordinal.toZFSet_injective hEq'
          subst h1
          exact ⟨β, hβo, hpy⟩
      rw [hEq]
      exact hL.sep_of_delta0 hA φ (IsDelta0.bdEx _ (isDelta0_bdExApp _ _ (IsDelta0.mem _ _)))
  induction α using Ordinal.limitRecOn with
  | zero =>
    have h0 : winSeq T μ 0 = ∅ := by ext p; simp [winSeq, mem_mkFn_iff, Ordinal.toZFSet_zero]
    rw [h0]; exact hrc.empty_mem
  | add_one α ih =>
    have hEq : winSeq T μ (α + 1) = insert (pair α.toZFSet (winSet T μ α)) (winSeq T μ α) := by
      ext p
      simp only [winSeq, mem_mkFn_iff, mem_insert_iff, Ordinal.toZFSet_add_one]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with rfl | hx'
        · exact Or.inl (by rw [rank_toZFSet_eq])
        · exact Or.inr ⟨x, hx', rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨α.toZFSet, Or.inl rfl, by rw [rank_toZFSet_eq]⟩
        · exact ⟨x, Or.inr hx, rfl⟩
    rw [hEq]
    exact hrc.insert_mem (hrc.pair_mem (hL.toZFSet_mem α) (hstep_set α ih)) ih
  | limit o ho ih =>
    let GL : LClass a := ⟨gameCodeSet.{u} T, hG⟩
    let ML : LClass a := ⟨MoveSet μ, hM⟩
    let AL : LClass a := ⟨AllPos μ, hA⟩
    let BL : LClass a := ⟨BadPos T μ, hB⟩
    let wL : LClass a := ⟨ZFSet.omega, hw⟩
    -- `ψRep(ξ, p) := ∃ y F ξ', p = pair ξ y ∧ ξ' = succ ξ ∧ isWinSeqF F ξ' ∧ pair ξ y ∈ F`
    let v0 : Language.set.Term (LClass a ⊕ Fin 5) := Term.var (Sum.inr 0)
    let v1 : Language.set.Term (LClass a ⊕ Fin 5) := Term.var (Sum.inr 1)
    let v2 : Language.set.Term (LClass a ⊕ Fin 5) := Term.var (Sum.inr 2)
    let v3 : Language.set.Term (LClass a ⊕ Fin 5) := Term.var (Sum.inr 3)
    let v4 : Language.set.Term (LClass a ⊕ Fin 5) := Term.var (Sum.inr 4)
    let body : Language.set.BoundedFormula (LClass a) 5 :=
      isPairF v0 v2 v1 ⊓
      isSuccF v0 v4 ⊓
      isWinSeqF v3 v4 (Term.var (Sum.inl GL)) (Term.var (Sum.inl ML))
        (Term.var (Sum.inl AL)) (Term.var (Sum.inl BL)) (Term.var (Sum.inl wL)) ⊓
      isPairMemF v0 v2 v3
    have hbodyΔ0 : body.IsDelta0 :=
      (((isDelta0_isPairF _ _ _).inf (isDelta0_isSuccF _ _)).inf
        (isDelta0_isWinSeqF _ _ _ _ _ _ _)).inf (isDelta0_isPairMemF _ _ _)
    let ψRep : Language.set.BoundedFormula (LClass a) 2 := body.ex.ex.ex
    have hψRep_real (ξ p : LClass a) :
        ψRep.Realize id ![ξ, p] ↔
          ∃ y F ξ' : LClass a, p.1 = pair ξ.1 y.1 ∧ ξ'.1 = insert ξ.1 ξ.1 ∧
            (∃ δ : Ordinal.{u}, ξ'.1 = δ.toZFSet ∧ F.1 = winSeq T μ δ) ∧
            pair ξ.1 y.1 ∈ F.1 := by
      simp only [ψRep, realize_ex]
      refine exists_congr fun y ↦ exists_congr fun F ↦ exists_congr fun ξ' ↦ ?_
      rw [← hbodyΔ0.realize_subtype_iff hL.isTransitiveClass id
        (Fin.snoc (Fin.snoc (Fin.snoc ![ξ, p] y) F) ξ')]
      have hvec : Subtype.val ∘ (Fin.snoc (Fin.snoc (Fin.snoc ![ξ, p] y) F) ξ' :
          Fin 5 → LClass a) = ![ξ.1, p.1, y.1, F.1, ξ'.1] := by
        ext k; fin_cases k <;> rfl
      rw [Function.comp_id, hvec]
      simp only [body, realize_inf, realize_isPairF_zfSet, realize_isSuccF_zfSet,
        realize_isPairMemF_zfSet, v0, v1, v2, v3, v4, Term.realize_var, Sum.elim_inr]
      have hwin := realize_isWinSeqF_zfSet (T := T) (μ0 := μ)
        (Term.var (Sum.inr 3)) (Term.var (Sum.inr 4))
        (Term.var (Sum.inl GL)) (Term.var (Sum.inl ML))
        (Term.var (Sum.inl AL)) (Term.var (Sum.inl BL)) (Term.var (Sum.inl wL))
        Subtype.val ![ξ.1, p.1, y.1, F.1, ξ'.1] rfl rfl rfl rfl rfl
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, hwin.mp h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, hwin.mpr h3⟩, h4⟩⟩
    have huniq : ∀ ξ : LClass a, ξ.1 ∈ o.toZFSet → ∃! p : LClass a, ψRep.Realize id ![ξ, p] := by
      intro ξ hξ
      obtain ⟨β, hβo, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      have hβ1o : β + 1 < o := ho.succ_lt hβo
      have hFβ1 : winSeq T μ (β + 1) ∈ LClass a := ih (β + 1) hβ1o
      have hWβ : winSet T μ β ∈ LClass a := hstep_set β (ih β hβo)
      let p0 : LClass a := ⟨pair ξ.1 (winSet T μ β), hrc.pair_mem ξ.2 hWβ⟩
      refine ⟨p0, (hψRep_real ξ p0).mpr ⟨⟨winSet T μ β, hWβ⟩, ⟨winSeq T μ (β + 1), hFβ1⟩,
        ⟨(β + 1).toZFSet, hL.toZFSet_mem (β + 1)⟩, rfl, hξEq ▸ Ordinal.toZFSet_add_one β,
        ⟨β + 1, rfl, rfl⟩, hξEq ▸ pair_mem_winSeq_iff.mpr ⟨β, lt_add_one β, rfl, rfl⟩⟩, ?_⟩
      intro p hp
      obtain ⟨y, F, ξ', hpEq, hsucc, ⟨δ, hδEq, hFEq⟩, hmemF⟩ := (hψRep_real ξ p).mp hp
      rw [hFEq, ← hξEq] at hmemF
      obtain ⟨β', _, hβEq, hyEq⟩ := pair_mem_winSeq_iff.mp hmemF
      have h1 : β = β' := Ordinal.toZFSet_injective hβEq
      subst h1
      exact Subtype.ext (by rw [hpEq, hyEq])
    obtain ⟨g, hgL, hgSpec⟩ :=
      (satisfiesReplacement_iff_boundedFormula.mp hL.satisfiesReplacement)
        o.toZFSet (hL.toZFSet_mem o) ψRep huniq
    suffices hgEq : g = winSeq T μ o by rwa [← hgEq]
    ext p
    rw [hgSpec p, winSeq, mem_mkFn_iff]
    constructor
    · rintro ⟨hpL, ξ, hξ, hψ⟩
      obtain ⟨y, F, ξ', hpEq, _, ⟨δ, _, hFEq⟩, hmemF⟩ := (hψRep_real ξ ⟨p, hpL⟩).mp hψ
      dsimp only at hpEq
      obtain ⟨β, hβo, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      rw [hFEq, ← hξEq] at hmemF
      obtain ⟨β', _, hβEq, hyEq⟩ := pair_mem_winSeq_iff.mp hmemF
      have h1 : β = β' := Ordinal.toZFSet_injective hβEq
      subst h1
      exact ⟨ξ.1, hξ, by rw [hpEq, hyEq, ← hξEq, rank_toZFSet_eq]⟩
    · rintro ⟨x, hxo, rfl⟩
      obtain ⟨β, hβo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxo
      have hβ1o : β + 1 < o := ho.succ_lt hβo
      have hFβ1 : winSeq T μ (β + 1) ∈ LClass a := ih (β + 1) hβ1o
      have hWβ : winSet T μ β ∈ LClass a := hstep_set β (ih β hβo)
      have hpL : pair β.toZFSet (winSet T μ β.toZFSet.rank) ∈ LClass a := by
        rw [rank_toZFSet_eq]; exact hrc.pair_mem (hL.toZFSet_mem β) hWβ
      refine ⟨hpL, ⟨β.toZFSet, hL.toZFSet_mem β⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβo, ?_⟩
      refine (hψRep_real _ _).mpr ⟨⟨winSet T μ β, hWβ⟩, ⟨winSeq T μ (β + 1), hFβ1⟩,
        ⟨(β + 1).toZFSet, hL.toZFSet_mem (β + 1)⟩,
        by change pair β.toZFSet (winSet T μ β.toZFSet.rank) = pair β.toZFSet (winSet T μ β)
           rw [rank_toZFSet_eq],
        Ordinal.toZFSet_add_one β, ⟨β + 1, rfl, rfl⟩,
        pair_mem_winSeq_iff.mpr ⟨β, lt_add_one β, rfl, rfl⟩⟩

lemma winSet_mem_LClass (T : tree ℕ) (μ α : Ordinal.{u}) :
    winSet T μ α ∈ LClass (baireRealToZFSet.{u} (treeReal.{u} T)) := by
  have hL := isInnerModel_relConstructibleClass (baireRealToZFSet.{u} (treeReal.{u} T) : ZFClass)
  have hseq := winSeq_mem_LClass T μ (α + 1)
  have hp := hL.isTransitiveClass.mem_of_mem hseq
    (pair_mem_winSeq_iff.mpr ⟨α, lt_add_one α, rfl, rfl⟩)
  obtain ⟨u, hu, hwu⟩ := exists_mem_pair_mem_right α.toZFSet (winSet T μ α)
  exact hL.isTransitiveClass.mem_of_mem (hL.isTransitiveClass.mem_of_mem hp hu) hwu

end WinningHierarchy

end Descriptive

end
