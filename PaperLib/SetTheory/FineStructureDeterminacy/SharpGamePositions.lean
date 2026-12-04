module

public import PaperLib.SetTheory.FineStructureDeterminacy.AnalyticDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.SharpIndiscernibles

import PaperLib.SetTheory.FineStructureDeterminacy.Rudimentary.Closure

/-!
# Tree Coding and Martin Game Positions inside $L[x]$

For any tree `T : tree ℕ` and ordinal `μ`, this module:
1. Codes the fiber-tree prefix relation `inFiberPrefix T`, the Kleene–Brouwer order `kbLT`,
   and the even/odd doubling graphs inside a subset `gameCodeSet T ⊆ V_ω`, encoded as a single
   Baire real `treeReal T : ℕ → ℕ` so that `gameCodeSet T ∈ L[treeReal T]`.
2. Encodes Martin moves `MartinMove μ.ToType`, finite positions `AllPos μ`, and losing positions
   `BadPos T μ` of the closed game `martinGameSet T μ.ToType` inside `L[treeReal T]`, with
   exact $\Delta_0$ characterizations.

## Main declarations
* `Descriptive.zfList`, `Descriptive.InGameCode`, `Descriptive.gameCodeSet`,
  `Descriptive.treeReal`, `Descriptive.gameCodeSet_mem_LClass`.
* `Descriptive.MoveSet`, `Descriptive.AllPos`, `Descriptive.encMoveAt`, `Descriptive.encHist`,
  `Descriptive.BadPos`, `Descriptive.badPos_mem_LClass`.
* `Descriptive.isMoveSetF`, `Descriptive.isAllPosF`, `Descriptive.isBadPosF`,
  `Descriptive.isBadPosSetF`.
* `Descriptive.encHist_mem_badPos_iff`,
  `Descriptive.mem_martinGameSet_iff_forall_not_mem_badPos`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal Cardinal
open ZFSet ZFClass

namespace Descriptive

/-! ### Section 1: Tree coding inside $V_\omega$ -/

section GameTreeCode

/-- Encode a finite list `w : List ℕ` as a finite `ZFSet` function `zfNat w.length → ω`. -/
noncomputable def zfList (w : List ℕ) : ZFSet.{u} :=
  mkFnPrefix w.length (fun i ↦ zfNat.{u} (w.getD i 0))

@[simp] lemma zfList_nil : zfList.{u} [] = ∅ := by
  ext p; simp [zfList, mem_mkFnPrefix_iff]

lemma zfNat_mem_vonNeumann_omega0 (k : ℕ) :
    zfNat.{u} k ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
  toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨k, rfl⟩)

lemma mkFnPrefix_mem_vonNeumann_omega0 {g : ℕ → ZFSet.{u}}
    (hg : ∀ i : ℕ, g i ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    ∀ m : ℕ, mkFnPrefix m g ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})
  | 0 => by
    have h0 : mkFnPrefix 0 g = ∅ := by ext p; simp [mem_mkFnPrefix_iff]
    rw [h0]; exact isRudClosedSet_vonNeumann_omega0.empty_mem
  | m + 1 => by
    have hs : mkFnPrefix (m + 1) g = insert (pair (zfNat.{u} m) (g m)) (mkFnPrefix m g) := by
      ext p
      simp only [mem_mkFnPrefix_iff, mem_insert_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inr ⟨k, hlt, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨m, Nat.lt_succ_self m, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    rw [hs]
    exact isRudClosedSet_vonNeumann_omega0.insert_mem
      (isRudClosedSet_vonNeumann_omega0.pair_mem (zfNat_mem_vonNeumann_omega0 m) (hg m))
      (mkFnPrefix_mem_vonNeumann_omega0 hg m)

lemma zfList_mem_vonNeumann_omega0 (w : List ℕ) :
    zfList.{u} w ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
  mkFnPrefix_mem_vonNeumann_omega0 (fun i ↦ zfNat_mem_vonNeumann_omega0 (w.getD i 0)) w.length

lemma pair_mem_zfList_iff {w : List ℕ} {r n : ℕ} :
    pair (zfNat.{u} r) (zfNat.{u} n) ∈ zfList.{u} w ↔ r < w.length ∧ w.getD r 0 = n := by
  simp only [zfList, pair_mem_mkFnPrefix_iff]
  exact ⟨fun ⟨hr, hEq⟩ ↦ ⟨hr, zfNat_injective hEq.symm⟩,
    fun ⟨hr, hEq⟩ ↦ ⟨hr, congrArg zfNat hEq.symm⟩⟩

lemma pair_mem_zfList_general {w : List ℕ} {x y : ZFSet.{u}} :
    pair x y ∈ zfList.{u} w ↔
      ∃ r : ℕ, r < w.length ∧ x = zfNat.{u} r ∧ y = zfNat.{u} (w.getD r 0) := by
  simp only [zfList, mem_mkFnPrefix_iff, pair_inj]

lemma zfList_injective : Function.Injective (zfList.{u}) := by
  intro w1 w2 hEq
  have hlen : w1.length = w2.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : pair (zfNat.{u} w1.length) (zfNat.{u} (w2.getD w1.length 0)) ∈ zfList.{u} w1 :=
        hEq ▸ pair_mem_zfList_iff.mpr ⟨hlt, rfl⟩
      exact (lt_irrefl _) (pair_mem_zfList_iff.mp hmem).1
    · have hmem : pair (zfNat.{u} w2.length) (zfNat.{u} (w1.getD w2.length 0)) ∈ zfList.{u} w2 :=
        hEq.symm ▸ pair_mem_zfList_iff.mpr ⟨hgt, rfl⟩
      exact (lt_irrefl _) (pair_mem_zfList_iff.mp hmem).1
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hmem : pair (zfNat.{u} i) (zfNat.{u} (w1.getD i 0)) ∈ zfList.{u} w2 :=
    hEq ▸ pair_mem_zfList_iff.mpr ⟨hi1, rfl⟩
  have hgd := (pair_mem_zfList_iff.mp hmem).2
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using hgd.symm

/-- Membership predicate of the $V_\omega$ code `gameCodeSet T` for Martin's game on `T`. -/
def InGameCode (T : tree ℕ) (z : ZFSet.{u}) : Prop :=
  (∃ k : ℕ, ∃ w : List ℕ, w.length = 2 * k ∧ inFiberPrefix T w (decodeList k) ∧
    z = pair (zfNat.{u} 0) (pair (zfNat.{u} k) (zfList.{u} w))) ∨
  (∃ i j : ℕ, kbLT (decodeList i) (decodeList j) ∧
    z = pair (zfNat.{u} 1) (pair (zfNat.{u} i) (zfNat.{u} j))) ∨
  (∃ k : ℕ, z = pair (zfNat.{u} 2) (pair (zfNat.{u} k) (zfNat.{u} (2 * k)))) ∨
  (∃ k : ℕ, z = pair (zfNat.{u} 3) (pair (zfNat.{u} k) (zfNat.{u} (2 * k + 1))))

lemma inGameCode_mem_vonNeumann_omega0 {T : tree ℕ} {z : ZFSet.{u}} (hz : InGameCode T z) :
    z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  have hrc := isRudClosedSet_vonNeumann_omega0.{u}
  rcases hz with ⟨k, w, _, _, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hrc.pair_mem (zfNat_mem_vonNeumann_omega0 0)
      (hrc.pair_mem (zfNat_mem_vonNeumann_omega0 k) (zfList_mem_vonNeumann_omega0 w))
  · exact hrc.pair_mem (zfNat_mem_vonNeumann_omega0 1)
      (hrc.pair_mem (zfNat_mem_vonNeumann_omega0 i) (zfNat_mem_vonNeumann_omega0 j))
  · exact hrc.pair_mem (zfNat_mem_vonNeumann_omega0 2)
      (hrc.pair_mem (zfNat_mem_vonNeumann_omega0 k) (zfNat_mem_vonNeumann_omega0 (2 * k)))
  · exact hrc.pair_mem (zfNat_mem_vonNeumann_omega0 3)
      (hrc.pair_mem (zfNat_mem_vonNeumann_omega0 k) (zfNat_mem_vonNeumann_omega0 (2 * k + 1)))

/-- The $V_\omega$ code set for Martin's unfolded game on tree `T`. -/
noncomputable def gameCodeSet (T : tree ℕ) : ZFSet.{u} :=
  (vonNeumann (Ordinal.omega0 : Ordinal.{u})).sep (InGameCode T)

@[simp] lemma mem_gameCodeSet_iff {T : tree ℕ} {z : ZFSet.{u}} :
    z ∈ gameCodeSet.{u} T ↔ InGameCode T z := by
  simp only [gameCodeSet, mem_sep]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inGameCode_mem_vonNeumann_omega0 h, h⟩⟩

lemma gameCodeSet_subset_vonNeumann_omega0 (T : tree ℕ) :
    gameCodeSet.{u} T ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
  fun _ hz ↦ (mem_sep.mp hz).1

private lemma zfNat_ne_of_ne {a b : ℕ} (h : a ≠ b) : (zfNat.{u} a) ≠ zfNat.{u} b :=
  fun heq ↦ h (zfNat_injective heq)

lemma pair_tag0_mem_gameCodeSet_iff {T : tree ℕ} {q : ZFSet.{u}} :
    pair (zfNat.{u} 0) q ∈ gameCodeSet.{u} T ↔
      ∃ k : ℕ, ∃ w : List ℕ, w.length = 2 * k ∧ inFiberPrefix T w (decodeList k) ∧
        q = pair (zfNat.{u} k) (zfList.{u} w) := by
  rw [mem_gameCodeSet_iff]
  constructor
  · rintro (⟨k, w, hl, hf, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩)
    · exact ⟨k, w, hl, hf, (pair_inj.mp hEq).2⟩
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
  · rintro ⟨k, w, hl, hf, rfl⟩
    exact Or.inl ⟨k, w, hl, hf, rfl⟩

lemma pair_tag1_mem_gameCodeSet_iff {T : tree ℕ} {a b : ZFSet.{u}} :
    pair (zfNat.{u} 1) (pair a b) ∈ gameCodeSet.{u} T ↔
      ∃ i j : ℕ, a = zfNat.{u} i ∧ b = zfNat.{u} j ∧ kbLT (decodeList i) (decodeList j) := by
  rw [mem_gameCodeSet_iff]
  constructor
  · rintro (⟨_, _, _, _, hEq⟩ | ⟨i, j, hkb, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩)
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · obtain ⟨ha, hb⟩ := pair_inj.mp (pair_inj.mp hEq).2
      exact ⟨i, j, ha, hb, hkb⟩
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
  · rintro ⟨i, j, rfl, rfl, hkb⟩
    exact Or.inr (Or.inl ⟨i, j, hkb, rfl⟩)

lemma pair_tag2_mem_gameCodeSet_iff {T : tree ℕ} {a b : ZFSet.{u}} :
    pair (zfNat.{u} 2) (pair a b) ∈ gameCodeSet.{u} T ↔
      ∃ k : ℕ, a = zfNat.{u} k ∧ b = zfNat.{u} (2 * k) := by
  rw [mem_gameCodeSet_iff]
  constructor
  · rintro (⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨k, hEq⟩ | ⟨_, hEq⟩)
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · obtain ⟨ha, hb⟩ := pair_inj.mp (pair_inj.mp hEq).2
      exact ⟨k, ha, hb⟩
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
  · rintro ⟨k, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))

lemma pair_tag3_mem_gameCodeSet_iff {T : tree ℕ} {a b : ZFSet.{u}} :
    pair (zfNat.{u} 3) (pair a b) ∈ gameCodeSet.{u} T ↔
      ∃ k : ℕ, a = zfNat.{u} k ∧ b = zfNat.{u} (2 * k + 1) := by
  rw [mem_gameCodeSet_iff]
  constructor
  · rintro (⟨_, _, _, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, hEq⟩ | ⟨k, hEq⟩)
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · exact (zfNat_ne_of_ne (by decide) (pair_inj.mp hEq).1).elim
    · obtain ⟨ha, hb⟩ := pair_inj.mp (pair_inj.mp hEq).2
      exact ⟨k, ha, hb⟩
  · rintro ⟨k, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))

/-- The Baire real `treeReal T : ℕ → ℕ` coding `gameCodeSet T` via `eVOmega`. -/
noncomputable def treeReal (T : tree ℕ) : ℕ → ℕ := by
  classical
  exact fun n ↦ if (eVOmega.{u} n).1 ∈ gameCodeSet.{u} T then 1 else 0

lemma treeReal_apply_eq_one_iff (T : tree ℕ) (n : ℕ) :
    treeReal.{u} T n = 1 ↔ (eVOmega.{u} n).1 ∈ gameCodeSet.{u} T := by
  classical
  unfold treeReal
  split_ifs with h <;> simp [h]

lemma gameCodeSet_mem_LClass (T : tree ℕ) :
    gameCodeSet.{u} T ∈ LClass (baireRealToZFSet.{u} (treeReal.{u} T)) := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL : (LClass a).IsInnerModel := isInnerModel_relConstructibleClass _
  have hVω : vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∈ LClass a := vonNeumann_omega0_mem_LClass
  have hE : enumVOmega.{u} ∈ LClass a := enumVOmega_mem_of_isInnerModel hL
  have haL : a ∈ LClass a := baireRealToZFSet_mem_relConstructibleReal (treeReal.{u} T)
  let wL : LClass a := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
  let EL : LClass a := ⟨enumVOmega.{u}, hE⟩
  let aL : LClass a := ⟨a, haL⟩
  let oneL : LClass a := ⟨zfNat.{u} 1, hL.isRudimentaryClosed.natCast_toZFSet_mem 1⟩
  let φ : Language.set.BoundedFormula (LClass a) 1 :=
    bdEx (Term.var (Sum.inl wL))
      (isPairMemF (lastVar 1) (liftT (lastVar 0)) (Term.var (Sum.inl EL)) ⊓
       isPairMemF (lastVar 1) (Term.var (Sum.inl oneL)) (Term.var (Sum.inl aL)))
  have hΔ0 : φ.IsDelta0 :=
    IsDelta0.bdEx _ ((isDelta0_isPairMemF _ _ _).inf (isDelta0_isPairMemF _ _ _))
  have hEq : gameCodeSet.{u} T =
      (vonNeumann (Ordinal.omega0 : Ordinal.{u})).sep (fun z ↦ φ.Realize Subtype.val ![z]) := by
    ext z
    rw [mem_sep, mem_gameCodeSet_iff]
    have hlv0 : (lastVar (α := LClass a) 0).realize (Sum.elim Subtype.val ![z]) = z := rfl
    simp only [φ, realize_bdEx, realize_inf, realize_isPairMemF_zfSet, Term.realize_var,
      Sum.elim_inl, realize_lastVar, realize_liftT, hlv0, wL, EL, aL, oneL]
    constructor
    · intro hz
      have hzV : z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
        inGameCode_mem_vonNeumann_omega0 hz
      let n : ℕ := (eVOmega.{u}).symm ⟨z, hzV⟩
      have hnEq : (eVOmega.{u} n).1 = z := by simp [n]
      refine ⟨hzV, zfNat.{u} n, zfNat_mem_omega n, ?_, ?_⟩
      · rw [pair_mem_enumVOmega_iff]; exact ⟨n, rfl, hnEq.symm⟩
      · rw [mem_baireRealToZFSet_iff]
        refine ⟨n, ?_⟩
        have ht1 : treeReal.{u} T n = 1 :=
          (treeReal_apply_eq_one_iff T n).mpr (by rw [hnEq, mem_gameCodeSet_iff]; exact hz)
        rw [ht1]; rfl
    · rintro ⟨hzV, k, hkω, hEk, hAk⟩
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hkω
      obtain ⟨m, hmn, hzEq⟩ := pair_mem_enumVOmega_iff.mp hEk
      have hEqm : n = m := zfNat_injective hmn
      subst hEqm
      obtain ⟨r, hr⟩ := mem_baireRealToZFSet_iff.mp hAk
      obtain ⟨h1, h2⟩ := pair_inj.mp hr
      have hnr : n = r := zfNat_injective h1
      subst hnr
      have ht1 : treeReal.{u} T n = 1 := zfNat_injective h2.symm
      rw [hzEq]
      exact mem_gameCodeSet_iff.mp ((treeReal_apply_eq_one_iff T n).mp ht1)
  rw [hEq]
  exact hL.sep_of_delta0 hVω φ hΔ0

end GameTreeCode

/-! ### Section 2: Encoded moves, finite positions, `AllPos`, and `BadPos` -/

section GamePositions

/-- The set of encoded Martin moves over ordinals `< μ`. -/
noncomputable def MoveSet (μ : Ordinal.{u}) : ZFSet.{u} :=
  prod ZFSet.omega
    (insert (pair (zfNat.{u} 0) ∅) (prod {zfNat.{u} 1} μ.toZFSet))

lemma mem_moveSet_iff {μ : Ordinal.{u}} {mv : ZFSet.{u}} :
    mv ∈ MoveSet μ ↔
      (∃ n : ℕ, mv = pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅)) ∨
      (∃ n : ℕ, ∃ α < μ, mv = pair (zfNat.{u} n) (pair (zfNat.{u} 1) α.toZFSet)) := by
  simp only [MoveSet, mem_prod, mem_insert_iff, mem_singleton]
  constructor
  · rintro ⟨a, haω, b, hb, rfl⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp haω
    rcases hb with rfl | ⟨c, rfl, d, hd, rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
      exact Or.inr ⟨n, α, hα, rfl⟩
  · rintro (⟨n, rfl⟩ | ⟨n, α, hα, rfl⟩)
    · exact ⟨zfNat.{u} n, zfNat_mem_omega n, pair (zfNat.{u} 0) ∅, Or.inl rfl, rfl⟩
    · exact ⟨zfNat.{u} n, zfNat_mem_omega n, pair (zfNat.{u} 1) α.toZFSet,
        Or.inr ⟨zfNat.{u} 1, rfl, α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα, rfl⟩, rfl⟩

lemma moveSet_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (μ : Ordinal.{u}) :
    MoveSet μ ∈ M := by
  have hrc := hM.isRudimentaryClosed
  exact hrc.prod_mem hrc.omega_mem
    (hrc.insert_mem (hrc.pair_mem (hrc.natCast_toZFSet_mem 0) hrc.empty_mem)
      (hrc.prod_mem (hrc.singleton_mem (hrc.natCast_toZFSet_mem 1)) (hM.toZFSet_mem μ)))

lemma mem_tuplePower_iff_isMapInto {t s : ZFSet.{u}} :
    ∀ {m : ℕ}, s ∈ tuplePower t m ↔ IsMapInto s (zfNat.{u} m) t
  | 0 => by
    rw [mem_tuplePower_zero]
    constructor
    · rintro rfl
      refine ⟨⟨fun _ hp ↦ (notMem_empty _ hp).elim,
        fun x hx ↦ (notMem_empty x (zfNat_zero ▸ hx)).elim,
        fun x hx ↦ (notMem_empty x (zfNat_zero ▸ hx)).elim⟩,
        fun x hx ↦ (notMem_empty x (zfNat_zero ▸ hx)).elim⟩
    · intro h
      ext p
      simp only [notMem_empty, iff_false]
      intro hp
      obtain ⟨x, hx, _, _⟩ := h.1.1 p hp
      exact notMem_empty x (zfNat_zero ▸ hx)
  | m + 1 => by
    rw [mem_tuplePower_succ]
    constructor
    · rintro ⟨s', hs', y, hy, rfl⟩
      have hm := (mem_tuplePower_iff_isMapInto (t := t) (s := s') (m := m)).mp hs'
      have hsucc : zfNat.{u} (m + 1) = insert (zfNat.{u} m) (zfNat.{u} m) := zfNat_succ m
      refine ⟨⟨fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx y1 y2 h1 h2 ↦ ?_⟩, fun x hx y' hy' ↦ ?_⟩
      · rcases mem_insert_iff.mp hp with rfl | hp'
        · exact ⟨zfNat.{u} m, zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_self m), y, rfl⟩
        · obtain ⟨x, hx, z, rfl⟩ := hm.1.1 p hp'
          exact ⟨x, hsucc ▸ mem_insert_iff.mpr (Or.inr hx), z, rfl⟩
      · rw [hsucc, mem_insert_iff] at hx
        rcases hx with rfl | hx'
        · exact ⟨y, mem_insert_iff.mpr (Or.inl rfl)⟩
        · obtain ⟨z, hz⟩ := hm.1.2.1 x hx'
          exact ⟨z, mem_insert_iff.mpr (Or.inr hz)⟩
      · have hnot : ∀ z, pair (zfNat.{u} m) z ∉ s' := fun z hz ↦ by
          obtain ⟨a, ha, b, hab⟩ := hm.1.1 _ hz
          rw [← (pair_inj.mp hab).1] at ha
          exact (lt_irrefl m) (zfNat_mem_zfNat_iff.mp ha)
        rcases mem_insert_iff.mp h1 with h1e | h1' <;>
          rcases mem_insert_iff.mp h2 with h2e | h2'
        · exact (pair_inj.mp h1e).2.trans (pair_inj.mp h2e).2.symm
        · rw [(pair_inj.mp h1e).1] at h2'; exact (hnot y2 h2').elim
        · rw [(pair_inj.mp h2e).1] at h1'; exact (hnot y1 h1').elim
        · rw [hsucc, mem_insert_iff] at hx
          rcases hx with rfl | hx'
          · exact (hnot y1 h1').elim
          · exact hm.1.2.2 x hx' y1 y2 h1' h2'
      · rcases mem_insert_iff.mp hy' with hye | hy''
        · exact (pair_inj.mp hye).2 ▸ hy
        · obtain ⟨a, ha, b, hab⟩ := hm.1.1 _ hy''
          obtain ⟨rfl, rfl⟩ := pair_inj.mp hab
          exact hm.2 x ha y' hy''
    · intro h
      have hm_in : zfNat.{u} m ∈ zfNat.{u} (m + 1) := zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_self m)
      obtain ⟨y, hy⟩ := h.1.2.1 (zfNat.{u} m) hm_in
      have hyt : y ∈ t := h.2 (zfNat.{u} m) hm_in y hy
      let s' := s.sep (fun p ↦ p ≠ pair (zfNat.{u} m) y)
      have hsucc : zfNat.{u} (m + 1) = insert (zfNat.{u} m) (zfNat.{u} m) := zfNat_succ m
      have hs'map : IsMapInto s' (zfNat.{u} m) t := by
        refine ⟨⟨fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx y1 y2 h1 h2 ↦ ?_⟩, fun x hx z hz ↦ ?_⟩
        · obtain ⟨hps, hne⟩ := mem_sep.mp hp
          obtain ⟨x, hx, z, rfl⟩ := h.1.1 p hps
          rw [hsucc, mem_insert_iff] at hx
          rcases hx with rfl | hx'
          · have hzy : z = y := h.1.2.2 (zfNat.{u} m) hm_in z y hps hy
            exact (hne (by rw [hzy])).elim
          · exact ⟨x, hx', z, rfl⟩
        · have hx1 : x ∈ zfNat.{u} (m + 1) := hsucc ▸ mem_insert_iff.mpr (Or.inr hx)
          obtain ⟨z, hz⟩ := h.1.2.1 x hx1
          refine ⟨z, mem_sep.mpr ⟨hz, fun hEq ↦ ?_⟩⟩
          have hxEq : x = zfNat.{u} m := (pair_inj.mp hEq).1
          exact (lt_irrefl m) (zfNat_mem_zfNat_iff.mp (hxEq ▸ hx))
        · exact h.1.2.2 x (hsucc ▸ mem_insert_iff.mpr (Or.inr hx)) y1 y2
            (mem_sep.mp h1).1 (mem_sep.mp h2).1
        · exact h.2 x (hsucc ▸ mem_insert_iff.mpr (Or.inr hx)) z (mem_sep.mp hz).1
      refine ⟨s', (mem_tuplePower_iff_isMapInto (t := t) (s := s') (m := m)).mpr hs'map, y, hyt, ?_⟩
      ext p
      simp only [s', mem_insert_iff, mem_sep]
      constructor
      · intro hp
        by_cases hEq : p = pair (zfNat.{u} m) y
        · exact Or.inl hEq
        · exact Or.inr ⟨hp, hEq⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact hy
        · exact hp

/-- The set of all finite encoded positions of Martin's game below `μ`. -/
noncomputable def AllPos (μ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (tuplePower (MoveSet μ))

lemma mem_allPos_iff {μ : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ AllPos μ ↔ ∃ m : ℕ, IsMapInto p (zfNat.{u} m) (MoveSet μ) := by
  simp only [AllPos, mem_iUnion, mem_tuplePower_iff_isMapInto]

@[simp] lemma empty_mem_allPos (μ : Ordinal.{u}) : (∅ : ZFSet.{u}) ∈ AllPos μ :=
  mem_allPos_iff.mpr ⟨0, mem_tuplePower_iff_isMapInto.mp (mem_tuplePower_zero.mpr rfl)⟩

lemma allPos_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (μ : Ordinal.{u}) :
    AllPos μ ∈ M :=
  hM.iUnion_mem_of_mkFnNat (powSeq_mem_of_isInnerModel hM (moveSet_mem_of_isInnerModel hM μ))

lemma isFn_zfNat_unique {p : ZFSet.{u}} {m1 m2 : ℕ}
    (h1 : IsFn p (zfNat.{u} m1)) (h2 : IsFn p (zfNat.{u} m2)) : m1 = m2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨y, hy⟩ := h2.2.1 (zfNat.{u} m1) (zfNat_mem_zfNat_iff.mpr hlt)
    obtain ⟨x, hx, _, hEq⟩ := h1.1 _ hy
    rw [← (pair_inj.mp hEq).1] at hx
    exact (lt_irrefl m1) (zfNat_mem_zfNat_iff.mp hx)
  · obtain ⟨y, hy⟩ := h1.2.1 (zfNat.{u} m2) (zfNat_mem_zfNat_iff.mpr hgt)
    obtain ⟨x, hx, _, hEq⟩ := h2.1 _ hy
    rw [← (pair_inj.mp hEq).1] at hx
    exact (lt_irrefl m2) (zfNat_mem_zfNat_iff.mp hx)

/-- Encode a single Martin move at turn `r` (discarding Player II's unused `.ord` coordinate). -/
noncomputable def encMoveAt {μ : Ordinal.{u}} (r : ℕ) (mv : MartinMove μ.ToType) : ZFSet.{u} :=
  if Even r then
    match mv.ord with
    | none => pair (zfNat.{u} mv.nat) (pair (zfNat.{u} 0) ∅)
    | some α => pair (zfNat.{u} mv.nat) (pair (zfNat.{u} 1) (Ordinal.ToType.toOrd α).1.toZFSet)
  else
    pair (zfNat.{u} mv.nat) (pair (zfNat.{u} 0) ∅)

lemma encMoveAt_mem_moveSet {μ : Ordinal.{u}} (r : ℕ) (mv : MartinMove μ.ToType) :
    encMoveAt r mv ∈ MoveSet μ := by
  unfold encMoveAt
  split_ifs with hr
  · cases hord : mv.ord with
    | none => exact mem_moveSet_iff.mpr (Or.inl ⟨mv.nat, rfl⟩)
    | some α => exact mem_moveSet_iff.mpr (Or.inr ⟨mv.nat, _, (Ordinal.ToType.toOrd α).2, rfl⟩)
  · exact mem_moveSet_iff.mpr (Or.inl ⟨mv.nat, rfl⟩)

lemma encMoveAt_even_none {μ : Ordinal.{u}} {r : ℕ} (hr : Even r) (n : ℕ) :
    encMoveAt (μ := μ) r ⟨n, none⟩ = pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅) := by
  simp [encMoveAt, hr]

lemma encMoveAt_even_some {μ : Ordinal.{u}} {r : ℕ} (hr : Even r) (n : ℕ) (α : μ.ToType) :
    encMoveAt (μ := μ) r ⟨n, some α⟩ =
      pair (zfNat.{u} n) (pair (zfNat.{u} 1) (Ordinal.ToType.toOrd α).1.toZFSet) := by
  simp [encMoveAt, hr]

lemma encMoveAt_odd {μ : Ordinal.{u}} {r : ℕ} (hr : Odd r) (mv : MartinMove μ.ToType) :
    encMoveAt r mv = pair (zfNat.{u} mv.nat) (pair (zfNat.{u} 0) ∅) := by
  simp [encMoveAt, Nat.not_even_iff_odd.mpr hr]

/-- Encode a finite Martin game history `h : List (MartinMove μ.ToType)` as a `ZFSet` in `AllPos μ`.
-/
noncomputable def encHist {μ : Ordinal.{u}} (h : List (MartinMove μ.ToType)) : ZFSet.{u} :=
  mkFnPrefix h.length (fun r ↦ encMoveAt r (h.getD r ⟨0, none⟩))

@[simp] lemma encHist_nil {μ : Ordinal.{u}} : encHist (μ := μ) [] = ∅ := by
  ext p; simp [encHist, mem_mkFnPrefix_iff]

lemma encHist_append_singleton {μ : Ordinal.{u}} (h : List (MartinMove μ.ToType))
    (mv : MartinMove μ.ToType) :
    encHist (h ++ [mv]) =
      insert (pair (zfNat.{u} h.length) (encMoveAt h.length mv)) (encHist h) := by
  ext p
  simp only [encHist, List.length_append, List.length_singleton, mem_mkFnPrefix_iff, mem_insert_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · refine Or.inr ⟨k, hlt, ?_⟩
      congr 2
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · refine Or.inl ?_
      congr 2
      simp [List.getD_eq_getElem?_getD]
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨h.length, Nat.lt_succ_self _, ?_⟩
      congr 2
      simp [List.getD_eq_getElem?_getD]
    · refine ⟨k, Nat.lt_succ_of_lt hk, ?_⟩
      congr 2
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma isMapInto_encHist {μ : Ordinal.{u}} (h : List (MartinMove μ.ToType)) :
    IsMapInto (encHist h) (zfNat.{u} h.length) (MoveSet μ) := by
  refine ⟨isFn_mkFnPrefix h.length _, fun x hx y hy ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_zfNat_iff.mp hx
  rw [(pair_mem_mkFnPrefix_iff.mp hy).2]
  exact encMoveAt_mem_moveSet r _

lemma encHist_mem_allPos {μ : Ordinal.{u}} (h : List (MartinMove μ.ToType)) :
    encHist h ∈ AllPos μ :=
  mem_allPos_iff.mpr ⟨h.length, isMapInto_encHist h⟩

lemma pair_mem_encHist_iff {μ : Ordinal.{u}} {h : List (MartinMove μ.ToType)}
    {r : ℕ} {y : ZFSet.{u}} :
    pair (zfNat.{u} r) y ∈ encHist h ↔
      ∃ hr : r < h.length, y = encMoveAt r (h[r]'hr) := by
  simp only [encHist, pair_mem_mkFnPrefix_iff]
  constructor
  · rintro ⟨hr, rfl⟩
    exact ⟨hr, by simp [List.getD_eq_getElem?_getD, hr]⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨hr, by simp [List.getD_eq_getElem?_getD, hr]⟩

/-! #### $\Delta_0$ formulas for moves, `MoveSet`, `AllPos`, and `BadPos` -/

section GameDelta0

variable {α : Type*}

/-- Lift a term by 5 bound variables. -/
abbrev liftT5 {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) : Language.set.Term (α ⊕ Fin (n + 5)) :=
  liftT (liftT4 t)

/-- `pair (zfNat tag) (pair a b) ∈ G`. -/
def isTagPairMemF (tag : ℕ) {n : ℕ} (G a b : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx G
    (bdExPair (lastVar n)
      (isNatConstF tag (liftT (lastVar (n + 1))) ⊓
       isPairF (liftT3 a) (liftT3 b) (lastVar (n + 2))))

lemma isDelta0_isTagPairMemF (tag : ℕ) {n : ℕ} (G a b : Language.set.Term (α ⊕ Fin n)) :
    (isTagPairMemF tag G a b).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExPair _
    ((isDelta0_isNatConstF tag _).inf (isDelta0_isPairF _ _ _)))

@[simp] lemma realize_isTagPairMemF_zfSet (tag : ℕ) {n : ℕ}
    (G a b : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isTagPairMemF tag G a b).Realize v xs ↔
      pair (zfNat.{u} tag) (pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs))) ∈
        G.realize (Sum.elim v xs) := by
  simp only [isTagPairMemF, realize_bdEx, realize_bdExPair_zfSet, realize_inf,
    realize_isNatConstF_zfSet, realize_isPairF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨q, hq, x, y, rfl, rfl, rfl⟩; exact hq
  · intro h; exact ⟨_, h, zfNat.{u} tag, pair _ _, rfl, rfl, rfl⟩

/-- `∃ t, m = pair n t` (first coordinate of encoded move `m` is `n`). -/
def isMoveNatF {n : ℕ} (m k : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair m ((liftT (lastVar n)).bdEqual (liftT2 k))

lemma isDelta0_isMoveNatF {n : ℕ} (m k : Language.set.Term (α ⊕ Fin n)) :
    (isMoveNatF m k).IsDelta0 :=
  isDelta0_bdExPair _ (IsDelta0.equal _ _)

@[simp] lemma realize_isMoveNatF_zfSet {n : ℕ} (m k : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isMoveNatF m k).Realize v xs ↔
      ∃ t : ZFSet.{u}, m.realize (Sum.elim v xs) = pair (k.realize (Sum.elim v xs)) t := by
  simp only [isMoveNatF, realize_bdExPair_zfSet, realize_bdEqual, realize_lastVar, realize_liftT]
  exact ⟨fun ⟨a, b, hm, hEq⟩ ↦ ⟨b, hEq ▸ hm⟩, fun ⟨t, hm⟩ ↦ ⟨_, t, hm, rfl⟩⟩

/-- `∃ a, m = pair a (pair (zfNat 0) ∅)` (encoded move has `ord = none`). -/
def isMoveNoneF {n : ℕ} (m : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair m
    (bdExPair (lastVar (n + 1))
      (isNatConstF 0 (liftT (lastVar (n + 2))) ⊓ isEmptyF (lastVar (n + 3))))

lemma isDelta0_isMoveNoneF {n : ℕ} (m : Language.set.Term (α ⊕ Fin n)) :
    (isMoveNoneF m).IsDelta0 :=
  isDelta0_bdExPair _ (isDelta0_bdExPair _
    ((isDelta0_isNatConstF 0 _).inf (isDelta0_isEmptyF _)))

@[simp] lemma realize_isMoveNoneF_zfSet {n : ℕ} (m : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isMoveNoneF m).Realize v xs ↔
      ∃ a : ZFSet.{u}, m.realize (Sum.elim v xs) = pair a (pair (zfNat.{u} 0) ∅) := by
  simp only [isMoveNoneF, realize_bdExPair_zfSet, realize_inf, realize_isNatConstF_zfSet,
    realize_isEmptyF_zfSet, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨a, b, hm, c, d, rfl, rfl, rfl⟩; exact ⟨a, hm⟩
  · rintro ⟨a, hm⟩; exact ⟨a, pair (zfNat.{u} 0) ∅, hm, zfNat.{u} 0, ∅, rfl, rfl, rfl⟩

/-- `∃ a, m = pair a (pair (zfNat 1) ξ)` (encoded move has `ord = some ξ`). -/
def isMoveSomeF {n : ℕ} (m ξ : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair m
    (bdExPair (lastVar (n + 1))
      (isNatConstF 1 (liftT (lastVar (n + 2))) ⊓ (lastVar (n + 3)).bdEqual (liftT4 ξ)))

lemma isDelta0_isMoveSomeF {n : ℕ} (m ξ : Language.set.Term (α ⊕ Fin n)) :
    (isMoveSomeF m ξ).IsDelta0 :=
  isDelta0_bdExPair _ (isDelta0_bdExPair _
    ((isDelta0_isNatConstF 1 _).inf (IsDelta0.equal _ _)))

@[simp] lemma realize_isMoveSomeF_zfSet {n : ℕ} (m ξ : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isMoveSomeF m ξ).Realize v xs ↔
      ∃ a : ZFSet.{u},
        m.realize (Sum.elim v xs) = pair a (pair (zfNat.{u} 1) (ξ.realize (Sum.elim v xs))) := by
  simp only [isMoveSomeF, realize_bdExPair_zfSet, realize_inf, realize_isNatConstF_zfSet,
    realize_bdEqual, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨a, b, hm, c, d, rfl, rfl, rfl⟩; exact ⟨a, hm⟩
  · rintro ⟨a, hm⟩; exact ⟨a, pair (zfNat.{u} 1) _, hm, zfNat.{u} 1, _, rfl, rfl, rfl⟩

/-- $\Delta_0$ formula characterizing `M = MoveSet μ` (for `w = ZFSet.omega` and `μ = μ0.toZFSet`).
-/
def isMoveSetF {n : ℕ} (M μ w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll M
    (bdEx (liftT w)
      (isMoveNatF (liftT (lastVar n)) (lastVar (n + 1)) ⊓
       (isMoveNoneF (liftT (lastVar n)) ⊔
        bdEx (liftT2 μ) (isMoveSomeF (liftT2 (lastVar n)) (lastVar (n + 2)))))) ⊓
  bdAll w
    (bdEx (liftT M) (isMoveNatF (lastVar (n + 1)) (liftT (lastVar n)) ⊓
       isMoveNoneF (lastVar (n + 1))) ⊓
     bdAll (liftT μ)
       (bdEx (liftT2 M) (isMoveNatF (lastVar (n + 2)) (liftT2 (lastVar n)) ⊓
         isMoveSomeF (lastVar (n + 2)) (liftT (lastVar (n + 1))))))

lemma isDelta0_isMoveSetF {n : ℕ} (M μ w : Language.set.Term (α ⊕ Fin n)) :
    (isMoveSetF M μ w).IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _
    ((isDelta0_isMoveNatF _ _).inf
      ((isDelta0_isMoveNoneF _).sup (IsDelta0.bdEx _ (isDelta0_isMoveSomeF _ _)))))).inf
    (IsDelta0.bdAll _
      ((IsDelta0.bdEx _ ((isDelta0_isMoveNatF _ _).inf (isDelta0_isMoveNoneF _))).inf
       (IsDelta0.bdAll _ (IsDelta0.bdEx _
         ((isDelta0_isMoveNatF _ _).inf (isDelta0_isMoveSomeF _ _))))))

lemma realize_isMoveSetF_zfSet {n : ℕ} (M μ w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) {μ0 : Ordinal.{u}}
    (hμ : μ.realize (Sum.elim v xs) = μ0.toZFSet)
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isMoveSetF M μ w).Realize v xs ↔ M.realize (Sum.elim v xs) = MoveSet μ0 := by
  simp only [isMoveSetF, realize_inf, realize_sup, realize_bdAll, realize_bdEx,
    realize_isMoveNatF_zfSet, realize_isMoveNoneF_zfSet, realize_isMoveSomeF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hμ, hw]
  constructor
  · rintro ⟨h1, h2⟩
    ext mv
    rw [mem_moveSet_iff]
    constructor
    · intro hmv
      obtain ⟨k, hkω, ⟨t, hmt⟩, ⟨a, hma⟩ | ⟨ξ, hξ, a, hma⟩⟩ := h1 mv hmv
      · obtain ⟨k0, rfl⟩ := mem_omega_iff_exists_zfNat.mp hkω
        have ha : a = zfNat.{u} k0 := (pair_inj.mp (hma.symm.trans hmt)).1
        exact Or.inl ⟨k0, ha ▸ hma⟩
      · obtain ⟨k0, rfl⟩ := mem_omega_iff_exists_zfNat.mp hkω
        obtain ⟨α0, hα0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
        have ha : a = zfNat.{u} k0 := (pair_inj.mp (hma.symm.trans hmt)).1
        exact Or.inr ⟨k0, α0, hα0, ha ▸ hma⟩
    · rintro (⟨k0, rfl⟩ | ⟨k0, α0, hα0, rfl⟩)
      · obtain ⟨mv, hmv, ⟨t, hmt⟩, ⟨a, hma⟩⟩ := (h2 (zfNat.{u} k0) (zfNat_mem_omega k0)).1
        have ha : a = zfNat.{u} k0 := (pair_inj.mp (hma.symm.trans hmt)).1
        rwa [hma, ha] at hmv
      · obtain ⟨mv, hmv, ⟨t, hmt⟩, ⟨a, hma⟩⟩ :=
          (h2 (zfNat.{u} k0) (zfNat_mem_omega k0)).2 α0.toZFSet
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα0)
        have ha : a = zfNat.{u} k0 := (pair_inj.mp (hma.symm.trans hmt)).1
        rwa [hma, ha] at hmv
  · intro hM
    rw [hM]
    refine ⟨fun mv hmv ↦ ?_, fun k hkω ↦ ?_⟩
    · rcases mem_moveSet_iff.mp hmv with ⟨k0, rfl⟩ | ⟨k0, α0, hα0, rfl⟩
      · exact ⟨zfNat.{u} k0, zfNat_mem_omega k0, ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩⟩
      · exact ⟨zfNat.{u} k0, zfNat_mem_omega k0, ⟨_, rfl⟩,
          Or.inr ⟨α0.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα0, _, rfl⟩⟩
    · obtain ⟨k0, rfl⟩ := mem_omega_iff_exists_zfNat.mp hkω
      refine ⟨⟨pair (zfNat.{u} k0) (pair (zfNat.{u} 0) ∅),
          mem_moveSet_iff.mpr (Or.inl ⟨k0, rfl⟩), ⟨_, rfl⟩, ⟨_, rfl⟩⟩, fun ξ hξ ↦ ?_⟩
      obtain ⟨α0, hα0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      exact ⟨pair (zfNat.{u} k0) (pair (zfNat.{u} 1) α0.toZFSet),
        mem_moveSet_iff.mpr (Or.inr ⟨k0, α0, hα0, rfl⟩), ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- $\Delta_0$ formula characterizing `A = AllPos μ` (given `M = MoveSet μ`, `w = ZFSet.omega`). -/
def isAllPosF {n : ℕ} (A M w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll A (bdEx (liftT w) (isMapIntoF (liftT (lastVar n)) (lastVar (n + 1)) (liftT2 M))) ⊓
  bdEx A (isEmptyF (lastVar n)) ⊓
  bdAll A
    (bdAll (liftT w)
      ((isFnF (liftT (lastVar n)) (lastVar (n + 1))).imp
        (bdAll (liftT2 M)
          (isInsertPairMemF (liftT (lastVar (n + 1))) (lastVar (n + 2))
            (liftT2 (lastVar n)) (liftT3 A)))))

lemma isDelta0_isAllPosF {n : ℕ} (A M w : Language.set.Term (α ⊕ Fin n)) :
    (isAllPosF A M w).IsDelta0 :=
  ((IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_isMapIntoF _ _ _))).inf
    (IsDelta0.bdEx _ (isDelta0_isEmptyF _))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ ((isDelta0_isFnF _ _).imp
      (IsDelta0.bdAll _ (isDelta0_isInsertPairMemF _ _ _ _)))))

lemma realize_isAllPosF_zfSet {n : ℕ} (A M w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) {μ0 : Ordinal.{u}}
    (hM : M.realize (Sum.elim v xs) = MoveSet μ0)
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isAllPosF A M w).Realize v xs ↔ A.realize (Sum.elim v xs) = AllPos μ0 := by
  simp only [isAllPosF, realize_inf, realize_bdAll, realize_bdEx, realize_imp,
    realize_isMapIntoF_zfSet, realize_isEmptyF_zfSet, realize_isFnF_zfSet,
    realize_isInsertPairMemF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftT, hM, hw]
  constructor
  · rintro ⟨⟨hsub, ⟨e, heA, rfl⟩⟩, hstep⟩
    ext p
    rw [mem_allPos_iff]
    constructor
    · intro hpA
      obtain ⟨m, hmω, hmap⟩ := hsub p hpA
      obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hmω
      exact ⟨k, hmap⟩
    · rintro ⟨k, hmap⟩
      have htp : ∀ m : ℕ, ∀ q ∈ tuplePower (MoveSet μ0) m, q ∈ A.realize (Sum.elim v xs) := by
        intro m
        induction m with
        | zero => intro q hq; rw [mem_tuplePower_zero.mp hq]; exact heA
        | succ m ih =>
          intro q hq
          obtain ⟨q', hq', mv, hmv, rfl⟩ := mem_tuplePower_succ.mp hq
          have hq'fn : IsFn q' (zfNat.{u} m) := (mem_tuplePower_iff_isMapInto.mp hq').1
          exact hstep q' (ih q' hq') (zfNat.{u} m) (zfNat_mem_omega m) hq'fn mv hmv
      exact htp k p (mem_tuplePower_iff_isMapInto.mpr hmap)
  · intro hA
    rw [hA]
    refine ⟨⟨fun p hp ↦ ?_, ⟨∅, empty_mem_allPos μ0, rfl⟩⟩, fun p hp m hmω hfn mv hmv ↦ ?_⟩
    · obtain ⟨k, hmap⟩ := mem_allPos_iff.mp hp
      exact ⟨zfNat.{u} k, zfNat_mem_omega k, hmap⟩
    · obtain ⟨k, hmap⟩ := mem_allPos_iff.mp hp
      obtain ⟨r, rfl⟩ := mem_omega_iff_exists_zfNat.mp hmω
      have hkr : k = r := isFn_zfNat_unique hmap.1 hfn
      subst hkr
      rw [mem_allPos_iff]
      refine ⟨k + 1, mem_tuplePower_iff_isMapInto.mp (mem_tuplePower_succ.mpr ?_)⟩
      exact ⟨p, mem_tuplePower_iff_isMapInto.mpr hmap, mv, hmv, rfl⟩

/-- `∀ r ∈ d, ∃ mv, pair r mv ∈ p ∧ ∃ n, pair r n ∈ lst ∧ isMoveNatF mv n`. -/
def posMatchesListF {n : ℕ} (p d lst : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll d
    (bdExApp (liftT p) (lastVar n)
      (bdExApp (liftT2 lst) (liftT (lastVar n))
        (isMoveNatF (liftT (lastVar (n + 1))) (lastVar (n + 2)))))

lemma isDelta0_posMatchesListF {n : ℕ} (p d lst : Language.set.Term (α ⊕ Fin n)) :
    (posMatchesListF p d lst).IsDelta0 :=
  IsDelta0.bdAll _ (isDelta0_bdExApp _ _ (isDelta0_bdExApp _ _ (isDelta0_isMoveNatF _ _)))

@[simp] lemma realize_posMatchesListF_zfSet {n : ℕ} (p d lst : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (posMatchesListF p d lst).Realize v xs ↔
      ∀ r ∈ d.realize (Sum.elim v xs),
        ∃ mv : ZFSet.{u}, pair r mv ∈ p.realize (Sum.elim v xs) ∧
          ∃ k : ZFSet.{u}, pair r k ∈ lst.realize (Sum.elim v xs) ∧
            ∃ t : ZFSet.{u}, mv = pair k t := by
  simp only [posMatchesListF, realize_bdAll, realize_bdExApp_zfSet, realize_isMoveNatF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]

/-- `∃ q ∈ G, ∃ lst, q = pair 0 (pair k lst) ∧ posMatchesListF p twoK lst`. -/
def hasTag0MatchF {n : ℕ} (G p k twoK : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx G
    (bdExPair (lastVar n)
      (isNatConstF 0 (liftT (lastVar (n + 1))) ⊓
       bdExPair (lastVar (n + 2))
         ((liftT (lastVar (n + 3))).bdEqual (liftT5 k) ⊓
          posMatchesListF (liftT5 p) (liftT5 twoK) (lastVar (n + 4)))))

lemma isDelta0_hasTag0MatchF {n : ℕ} (G p k twoK : Language.set.Term (α ⊕ Fin n)) :
    (hasTag0MatchF G p k twoK).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExPair _
    ((isDelta0_isNatConstF 0 _).inf
      (isDelta0_bdExPair _ ((IsDelta0.equal _ _).inf (isDelta0_posMatchesListF _ _ _)))))

@[simp] lemma realize_hasTag0MatchF_zfSet {n : ℕ} (G p k twoK : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasTag0MatchF G p k twoK).Realize v xs ↔
      ∃ lst : ZFSet.{u},
        pair (zfNat.{u} 0) (pair (k.realize (Sum.elim v xs)) lst) ∈ G.realize (Sum.elim v xs) ∧
        ∀ r ∈ twoK.realize (Sum.elim v xs),
          ∃ mv : ZFSet.{u}, pair r mv ∈ p.realize (Sum.elim v xs) ∧
            ∃ val : ZFSet.{u}, pair r val ∈ lst ∧ ∃ t : ZFSet.{u}, mv = pair val t := by
  simp only [hasTag0MatchF, realize_bdEx, realize_bdExPair_zfSet, realize_inf,
    realize_isNatConstF_zfSet, realize_bdEqual, realize_posMatchesListF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨q, hq, t0, pr, rfl, rfl, k', lst, rfl, rfl, hmatch⟩
    exact ⟨lst, hq, hmatch⟩
  · rintro ⟨lst, hq, hmatch⟩
    exact ⟨_, hq, zfNat.{u} 0, pair _ lst, rfl, rfl, _, lst, rfl, rfl, hmatch⟩

/-- Condition 1 violation: at some `2*k ∈ dom p`, `isMoveNone` disagrees with `hasTag0Match`. -/
def isBadCond1F {n : ℕ} (G w p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx w
    (bdEx (liftT w)
      (isTagPairMemF 2 (liftT2 G) (liftT (lastVar n)) (lastVar (n + 1)) ⊓
       bdExApp (liftT2 p) (lastVar (n + 1))
         ((isMoveNoneF (lastVar (n + 2)) ⊓
            hasTag0MatchF (liftT3 G) (liftT3 p) (liftT2 (lastVar n)) (liftT (lastVar (n + 1)))) ⊔
          ((isMoveNoneF (lastVar (n + 2))).not ⊓
            (hasTag0MatchF (liftT3 G) (liftT3 p)
              (liftT2 (lastVar n)) (liftT (lastVar (n + 1)))).not))))

lemma isDelta0_isBadCond1F {n : ℕ} (G w p : Language.set.Term (α ⊕ Fin n)) :
    (isBadCond1F G w p).IsDelta0 :=
  IsDelta0.bdEx _ (IsDelta0.bdEx _
    ((isDelta0_isTagPairMemF 2 _ _ _).inf
      (isDelta0_bdExApp _ _
        (((isDelta0_isMoveNoneF _).inf (isDelta0_hasTag0MatchF _ _ _ _)).sup
          ((isDelta0_isMoveNoneF _).not.inf (isDelta0_hasTag0MatchF _ _ _ _).not)))))

/-- Helper: `∃ twoI ∈ w, isTagPairMemF 2 G i twoI ∧ ∃ mv, pair twoI mv ∈ p ∧ isMoveSomeF mv ξ`. -/
def hasOrdAtF {n : ℕ} (G w p i ξ : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx w
    (isTagPairMemF 2 (liftT G) (liftT i) (lastVar n) ⊓
     bdExApp (liftT p) (lastVar n) (isMoveSomeF (lastVar (n + 1)) (liftT2 ξ)))

lemma isDelta0_hasOrdAtF {n : ℕ} (G w p i ξ : Language.set.Term (α ⊕ Fin n)) :
    (hasOrdAtF G w p i ξ).IsDelta0 :=
  IsDelta0.bdEx _ ((isDelta0_isTagPairMemF 2 _ _ _).inf
    (isDelta0_bdExApp _ _ (isDelta0_isMoveSomeF _ _)))

@[simp] lemma realize_hasOrdAtF_zfSet {n : ℕ} (G w p i ξ : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasOrdAtF G w p i ξ).Realize v xs ↔
      ∃ twoI ∈ w.realize (Sum.elim v xs),
        pair (zfNat.{u} 2) (pair (i.realize (Sum.elim v xs)) twoI) ∈ G.realize (Sum.elim v xs) ∧
        ∃ mv : ZFSet.{u}, pair twoI mv ∈ p.realize (Sum.elim v xs) ∧
          ∃ a : ZFSet.{u}, mv = pair a (pair (zfNat.{u} 1) (ξ.realize (Sum.elim v xs))) := by
  simp only [hasOrdAtF, realize_bdEx, realize_inf, realize_isTagPairMemF_zfSet,
    realize_bdExApp_zfSet, realize_isMoveSomeF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]

/-- Condition 2 violation: `kbLT (decode i) (decode j)` with `α` at `2*i`, `β` at `2*j`, `α ∉ β`. -/
def isBadCond2F {n : ℕ} (G μ w p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx w
    (bdEx (liftT w)
      (isTagPairMemF 1 (liftT2 G) (liftT (lastVar n)) (lastVar (n + 1)) ⊓
       bdEx (liftT2 μ)
         (hasOrdAtF (liftT3 G) (liftT3 w) (liftT3 p) (liftT2 (lastVar n)) (lastVar (n + 2)) ⊓
          bdEx (liftT3 μ)
            (hasOrdAtF (liftT4 G) (liftT4 w) (liftT4 p)
                (liftT2 (lastVar (n + 1))) (lastVar (n + 3)) ⊓
             ((liftT (lastVar (n + 2))).bdMem (lastVar (n + 3))).not))))

lemma isDelta0_isBadCond2F {n : ℕ} (G μ w p : Language.set.Term (α ⊕ Fin n)) :
    (isBadCond2F G μ w p).IsDelta0 :=
  IsDelta0.bdEx _ (IsDelta0.bdEx _
    ((isDelta0_isTagPairMemF 1 _ _ _).inf
      (IsDelta0.bdEx _ ((isDelta0_hasOrdAtF _ _ _ _ _).inf
        (IsDelta0.bdEx _ ((isDelta0_hasOrdAtF _ _ _ _ _).inf (IsDelta0.mem _ _).not))))))

/-- $\Delta_0$ formula expressing that position `p` violates Martin's closed game rules. -/
def isBadPosF {n : ℕ} (G μ w p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isBadCond1F G w p ⊔ isBadCond2F G μ w p

lemma isDelta0_isBadPosF {n : ℕ} (G μ w p : Language.set.Term (α ⊕ Fin n)) :
    (isBadPosF G μ w p).IsDelta0 :=
  (isDelta0_isBadCond1F _ _ _).sup (isDelta0_isBadCond2F _ _ _ _)

/-- $\Delta_0$ formula characterizing `B = BadPos T μ` relative to `G, μ, A, w`. -/
def isBadPosSetF {n : ℕ} (B G μ A w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isSubsetF B A ⊓
  bdAll A (((lastVar n).bdMem (liftT B)).iff (isBadPosF (liftT G) (liftT μ) (liftT w) (lastVar n)))

lemma isDelta0_isBadPosSetF {n : ℕ} (B G μ A w : Language.set.Term (α ⊕ Fin n)) :
    (isBadPosSetF B G μ A w).IsDelta0 :=
  (isDelta0_isSubsetF _ _).inf
    (IsDelta0.bdAll _ ((IsDelta0.mem _ _).iff (isDelta0_isBadPosF _ _ _ _)))

end GameDelta0

/-- The set of losing finite positions `BadPos T μ ⊆ AllPos μ` for Player I in `martinGameSet`. -/
noncomputable def BadPos (T : tree ℕ) (μ : Ordinal.{u}) : ZFSet.{u} :=
  (AllPos μ).sep fun p ↦
    (isBadPosF (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
      (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3))).Realize
        (Empty.elim : Empty → ZFSet.{u}) ![gameCodeSet.{u} T, μ.toZFSet, ZFSet.omega, p]

lemma badPos_subset_allPos (T : tree ℕ) (μ : Ordinal.{u}) : BadPos T μ ⊆ AllPos μ :=
  fun _ hp ↦ (mem_sep.mp hp).1

lemma realize_isBadPosSetF_zfSet {α : Type*} {n : ℕ}
    (B G μ A w : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    {T : tree ℕ} {μ0 : Ordinal.{u}}
    (hG : G.realize (Sum.elim v xs) = gameCodeSet.{u} T)
    (hμ : μ.realize (Sum.elim v xs) = μ0.toZFSet)
    (hA : A.realize (Sum.elim v xs) = AllPos μ0)
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isBadPosSetF B G μ A w).Realize v xs ↔ B.realize (Sum.elim v xs) = BadPos T μ0 := by
  have hbad_iff (p : ZFSet.{u}) :
      (isBadPosF (liftT G) (liftT μ) (liftT w) (lastVar n)).Realize v (Fin.snoc xs p) ↔
      (isBadPosF (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
        (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3))).Realize
          (Empty.elim : Empty → ZFSet.{u}) ![gameCodeSet.{u} T, μ0.toZFSet, ZFSet.omega, p] := by
    simp only [isBadPosF, isBadCond1F, isBadCond2F, realize_sup, realize_inf, realize_not,
      realize_bdEx, realize_isTagPairMemF_zfSet, realize_bdExApp_zfSet, realize_isMoveNoneF_zfSet,
      realize_hasTag0MatchF_zfSet, realize_hasOrdAtF_zfSet, Term.realize_bdMem,
      ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      realize_lastVar, realize_liftT, Term.realize_var, Sum.elim_inr, hG, hμ, hw]
    rfl
  simp only [isBadPosSetF, realize_inf, realize_isSubsetF_zfSet, realize_bdAll, realize_iff,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hA]
  constructor
  · rintro ⟨hsub, hall⟩
    ext p
    rw [BadPos, mem_sep]
    exact ⟨fun hp ↦ ⟨hsub hp, (hbad_iff p).mp ((hall p (hsub hp)).mp hp)⟩,
      fun ⟨hpA, hbp⟩ ↦ (hall p hpA).mpr ((hbad_iff p).mpr hbp)⟩
  · intro hB
    rw [hB]
    refine ⟨badPos_subset_allPos T μ0, fun p hpA ↦ ?_⟩
    rw [BadPos, mem_sep, and_iff_right hpA, hbad_iff p]

lemma badPos_mem_LClass (T : tree ℕ) (μ : Ordinal.{u}) :
    BadPos T μ ∈ LClass (baireRealToZFSet.{u} (treeReal.{u} T)) := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL : (LClass a).IsInnerModel := isInnerModel_relConstructibleClass _
  let GL : LClass a := ⟨gameCodeSet.{u} T, gameCodeSet_mem_LClass T⟩
  let μL : LClass a := ⟨μ.toZFSet, hL.toZFSet_mem μ⟩
  let wL : LClass a := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
  let φ : Language.set.BoundedFormula (LClass a) 1 :=
    isBadPosF (Term.var (Sum.inl GL)) (Term.var (Sum.inl μL))
      (Term.var (Sum.inl wL)) (lastVar 0)
  have hEq : BadPos T μ = (AllPos μ).sep (fun p ↦ φ.Realize Subtype.val ![p]) := by
    ext p
    rw [BadPos, mem_sep, mem_sep]
    refine and_congr Iff.rfl ?_
    simp only [φ, isBadPosF, isBadCond1F, isBadCond2F, realize_sup, realize_inf, realize_not,
      realize_bdEx, realize_isTagPairMemF_zfSet, realize_bdExApp_zfSet, realize_isMoveNoneF_zfSet,
      realize_hasTag0MatchF_zfSet, realize_hasOrdAtF_zfSet, Term.realize_bdMem,
      ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      realize_lastVar, realize_liftT, Term.realize_var, Sum.elim_inl, Sum.elim_inr, GL, μL, wL]
    rfl
  rw [hEq]
  exact hL.sep_of_delta0 (allPos_mem_of_isInnerModel hL μ) φ (isDelta0_isBadPosF _ _ _ _)

/-- Exact characterization of `encHist h ∈ BadPos T μ` in terms of Martin's game rules. -/
lemma encHist_mem_badPos_iff (T : tree ℕ) (μ : Ordinal.{u}) (h : List (MartinMove μ.ToType)) :
    encHist h ∈ BadPos T μ ↔
      (∃ k : ℕ, ∃ hk : 2 * k < h.length,
        ¬ ((h[2 * k]'hk).ord.isSome ↔
          inFiberPrefix T ((h.take (2 * k)).map MartinMove.nat) (decodeList k))) ∨
      (∃ i j : ℕ, ∃ hi : 2 * i < h.length, ∃ hj : 2 * j < h.length,
        kbLT (decodeList i) (decodeList j) ∧
        ∃ α β : μ.ToType, (h[2 * i]'hi).ord = some α ∧ (h[2 * j]'hj).ord = some β ∧ ¬ α < β) := by
  rw [BadPos, mem_sep, and_iff_right (encHist_mem_allPos h)]
  simp only [isBadPosF, isBadCond1F, isBadCond2F, realize_sup, realize_inf, realize_not,
    realize_bdEx, realize_isTagPairMemF_zfSet, realize_bdExApp_zfSet, realize_isMoveNoneF_zfSet,
    realize_hasTag0MatchF_zfSet, realize_hasOrdAtF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, realize_lastVar, realize_liftT,
    Term.realize_var, Sum.elim_inr]
  have hmatch_iff (k : ℕ) (hk : 2 * k < h.length) :
      (∃ lst : ZFSet.{u},
        pair (zfNat.{u} 0) (pair (zfNat.{u} k) lst) ∈ gameCodeSet.{u} T ∧
        ∀ r ∈ zfNat.{u} (2 * k), ∃ mv : ZFSet.{u}, pair r mv ∈ encHist h ∧
          ∃ val : ZFSet.{u}, pair r val ∈ lst ∧ ∃ t : ZFSet.{u}, mv = pair val t) ↔
      inFiberPrefix T ((h.take (2 * k)).map MartinMove.nat) (decodeList k) := by
    let u : List ℕ := (h.take (2 * k)).map MartinMove.nat
    have hu_len : u.length = 2 * k := by simp [u]; omega
    constructor
    · rintro ⟨lst, hcode, hall⟩
      obtain ⟨k', w, hwlen, hwf, hEq⟩ := pair_tag0_mem_gameCodeSet_iff.mp hcode
      obtain ⟨hkEq, rfl⟩ := pair_inj.mp hEq
      have hk' : k = k' := zfNat_injective hkEq
      subst hk'
      have hwu : w = u := by
        refine List.ext_getElem (hwlen.trans hu_len.symm) fun r hrw hru ↦ ?_
        have hr2k : r < 2 * k := hwlen ▸ hrw
        obtain ⟨mv, hmv, val, hval, t, hmt⟩ := hall (zfNat.{u} r) (zfNat_mem_zfNat_iff.mpr hr2k)
        obtain ⟨hrh, hmvEq⟩ := pair_mem_encHist_iff.mp hmv
        obtain ⟨r', hr'w, hrEq, hvalEq⟩ := pair_mem_zfList_general.mp hval
        have hrr' : r = r' := zfNat_injective hrEq
        subst hrr'
        have hmvNat : ∃ t', mv = pair (zfNat.{u} (h[r]'hrh).nat) t' := by
          rw [hmvEq]; unfold encMoveAt; split_ifs
          · cases (h[r]'hrh).ord <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        obtain ⟨t', hmt'⟩ := hmvNat
        have hnatEq : (h[r]'hrh).nat = w.getD r 0 :=
          zfNat_injective (hvalEq ▸ (pair_inj.mp (hmt'.symm.trans hmt)).1)
        have h1 : w.getD r 0 = w[r]'hrw := by simp [List.getD_eq_getElem?_getD, hrw]
        have h2 : u[r]'hru = (h[r]'hrh).nat := by simp [u]
        rw [← h1, ← hnatEq, h2]
      change inFiberPrefix T u (decodeList k)
      rw [← hwu]; exact hwf
    · intro huf
      refine ⟨zfList.{u} u, pair_tag0_mem_gameCodeSet_iff.mpr ⟨k, u, hu_len, huf, rfl⟩, ?_⟩
      intro r hr
      obtain ⟨r0, hr0, rfl⟩ := mem_zfNat_iff.mp hr
      have hr0h : r0 < h.length := hr0.trans hk
      refine ⟨encMoveAt r0 (h[r0]'hr0h), pair_mem_encHist_iff.mpr ⟨hr0h, rfl⟩,
        zfNat.{u} (u.getD r0 0), pair_mem_zfList_iff.mpr ⟨hu_len ▸ hr0, rfl⟩, ?_⟩
      have hu_at : u.getD r0 0 = (h[r0]'hr0h).nat := by
        simp [List.getD_eq_getElem?_getD, u, hr0, hr0h]
      rw [hu_at]; unfold encMoveAt; split_ifs
      · cases (h[r0]'hr0h).ord <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  have hnone_iff (k : ℕ) (hk : 2 * k < h.length) :
      (∃ a : ZFSet.{u}, encMoveAt (2 * k) (h[2 * k]'hk) = pair a (pair (zfNat.{u} 0) ∅)) ↔
        ¬ (h[2 * k]'hk).ord.isSome := by
    have hev : Even (2 * k) := ⟨k, by omega⟩
    unfold encMoveAt
    simp only [hev, ↓reduceIte]
    cases hord : (h[2 * k]'hk).ord with
    | none => simp
    | some α =>
      simp only [Option.isSome_some, not_true_eq_false, iff_false, not_exists]
      intro a hEq
      exact zfNat_ne_of_ne (by decide) (pair_inj.mp (pair_inj.mp hEq).2).1
  have hsome_iff (k : ℕ) (hk : 2 * k < h.length) (α : Ordinal.{u}) (hα : α < μ) :
      (∃ a : ZFSet.{u},
        encMoveAt (2 * k) (h[2 * k]'hk) = pair a (pair (zfNat.{u} 1) α.toZFSet)) ↔
        (h[2 * k]'hk).ord = some (Ordinal.ToType.mk ⟨α, hα⟩) := by
    have hev : Even (2 * k) := ⟨k, by omega⟩
    unfold encMoveAt
    simp only [hev, ↓reduceIte]
    cases hord : (h[2 * k]'hk).ord with
    | none =>
      simp only [reduceCtorEq, iff_false, not_exists]
      intro a hEq
      exact zfNat_ne_of_ne (by decide) (pair_inj.mp (pair_inj.mp hEq).2).1
    | some β =>
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨a, hEq⟩
        have hβEq : (Ordinal.ToType.toOrd β).1 = α :=
          Ordinal.toZFSet_injective (pair_inj.mp (pair_inj.mp hEq).2).2
        have hsub : Ordinal.ToType.toOrd β = ⟨α, hα⟩ := Subtype.ext hβEq
        simp [← hsub]
      · rintro rfl
        exact ⟨zfNat.{u} (h[2 * k]'hk).nat, by simp⟩
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨k0, hk0ω, twoK, h2kω, htag2, mv, hmv, hdisj⟩
      obtain ⟨k, hk0Eq, h2kEq⟩ := pair_tag2_mem_gameCodeSet_iff.mp htag2
      subst hk0Eq; subst h2kEq
      obtain ⟨hk, rfl⟩ := pair_mem_encHist_iff.mp hmv
      refine ⟨k, hk, ?_⟩
      rw [hnone_iff k hk, hmatch_iff k hk] at hdisj
      rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro hiff; exact h1 (hiff.mpr h2)
      · intro hiff; exact h2 (hiff.mp (not_not.mp h1))
    · rintro ⟨k, hk, hneg⟩
      refine ⟨zfNat.{u} k, zfNat_mem_omega k, zfNat.{u} (2 * k), zfNat_mem_omega (2 * k),
        pair_tag2_mem_gameCodeSet_iff.mpr ⟨k, rfl, rfl⟩,
        encMoveAt (2 * k) (h[2 * k]'hk), pair_mem_encHist_iff.mpr ⟨hk, rfl⟩, ?_⟩
      rw [hnone_iff k hk, hmatch_iff k hk]
      by_cases hs : (h[2 * k]'hk).ord.isSome
      · exact Or.inr ⟨not_not.mpr hs, fun hf ↦ hneg ⟨fun _ ↦ hf, fun _ ↦ hs⟩⟩
      · exact Or.inl ⟨hs, by_contra fun hnf ↦ hneg ⟨fun h ↦ (hs h).elim, fun hf ↦ (hnf hf).elim⟩⟩
  · constructor
    · rintro ⟨i0, _, j0, _, htag1, ξ, hξ, ⟨twoI, _, h2i, mvi, hmvi, hai⟩,
        η, hη, ⟨twoJ, _, h2j, mvj, hmvj, hbj⟩, hnotmem⟩
      obtain ⟨i, j, rfl, rfl, hkb⟩ := pair_tag1_mem_gameCodeSet_iff.mp htag1
      obtain ⟨i', hiEq, h2iEq⟩ := pair_tag2_mem_gameCodeSet_iff.mp h2i
      obtain ⟨j', hjEq, h2jEq⟩ := pair_tag2_mem_gameCodeSet_iff.mp h2j
      have hii' : i = i' := zfNat_injective hiEq
      have hjj' : j = j' := zfNat_injective hjEq
      subst hii'; subst hjj'; subst h2iEq; subst h2jEq
      obtain ⟨hi, rfl⟩ := pair_mem_encHist_iff.mp hmvi
      obtain ⟨hj, rfl⟩ := pair_mem_encHist_iff.mp hmvj
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
      refine ⟨i, j, hi, hj, hkb, Ordinal.ToType.mk ⟨α, hα⟩, Ordinal.ToType.mk ⟨β, hβ⟩,
        (hsome_iff i hi α hα).mp hai, (hsome_iff j hj β hβ).mp hbj, fun hlt ↦ ?_⟩
      have hlt' : α < β := Ordinal.ToType.mk.lt_iff_lt.mp hlt
      exact hnotmem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt')
    · rintro ⟨i, j, hi, hj, hkb, α, β, hαord, hβord, hnotlt⟩
      refine ⟨zfNat.{u} i, zfNat_mem_omega i, zfNat.{u} j, zfNat_mem_omega j,
        pair_tag1_mem_gameCodeSet_iff.mpr ⟨i, j, rfl, rfl, hkb⟩,
        (Ordinal.ToType.toOrd α).1.toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.ToType.toOrd α).2,
        ⟨zfNat.{u} (2 * i), zfNat_mem_omega (2 * i),
          pair_tag2_mem_gameCodeSet_iff.mpr ⟨i, rfl, rfl⟩,
          encMoveAt (2 * i) (h[2 * i]'hi), pair_mem_encHist_iff.mpr ⟨hi, rfl⟩,
          (hsome_iff i hi _ (Ordinal.ToType.toOrd α).2).mpr (by simpa using hαord)⟩,
        (Ordinal.ToType.toOrd β).1.toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.ToType.toOrd β).2,
        ⟨zfNat.{u} (2 * j), zfNat_mem_omega (2 * j),
          pair_tag2_mem_gameCodeSet_iff.mpr ⟨j, rfl, rfl⟩,
          encMoveAt (2 * j) (h[2 * j]'hj), pair_mem_encHist_iff.mpr ⟨hj, rfl⟩,
          (hsome_iff j hj _ (Ordinal.ToType.toOrd β).2).mpr (by simpa using hβord)⟩, ?_⟩
      intro hmem
      have hlt : (Ordinal.ToType.toOrd α).1 < (Ordinal.ToType.toOrd β).1 :=
        Ordinal.toZFSet_mem_toZFSet_iff.mp hmem
      exact hnotlt (Ordinal.ToType.mk.symm.lt_iff_lt.mp hlt)

/-- A play `P` wins `martinGameSet T μ.ToType` iff no finite prefix `encHist (seqPrefix P m)`
enters `BadPos T μ`. -/
theorem mem_martinGameSet_iff_forall_not_mem_badPos (T : tree ℕ) (μ : Ordinal.{u})
    (P : ℕ → MartinMove μ.ToType) :
    P ∈ martinGameSet T μ.ToType ↔ ∀ m : ℕ, encHist (seqPrefix P m) ∉ BadPos T μ := by
  constructor
  · intro hP m hm
    obtain ⟨h1, h2⟩ := hP
    rcases (encHist_mem_badPos_iff T μ (seqPrefix P m)).mp hm with
      ⟨k, hk, hneg⟩ | ⟨i, j, hi, hj, hkb, α, β, hα, hβ, hnotlt⟩
    · have hk2 : 2 * k < m := by simpa using hk
      have htake : ((seqPrefix P m).take (2 * k)).map MartinMove.nat =
          seqPrefix (projPlay P) (2 * k) := by
        rw [seqPrefix_projPlay]
        congr 1
        refine List.ext_getElem (by simp; omega) fun r hr1 hr2 ↦ ?_
        simp
      have hlen : (decodeList k).length ≤ (seqPrefix (projPlay P) (2 * k)).length := by
        rw [length_seqPrefix]
        exact (length_decodeList_le k).trans (by omega)
      have hfib := inFiberPrefix_iff_mem_fiberTree T (projPlay P)
        (by rw [length_seqPrefix]) hlen
      rw [htake, hfib] at hneg
      have hget : (seqPrefix P m)[2 * k]'hk = P (2 * k) := by simp
      rw [hget] at hneg
      exact hneg (h1 k)
    · have hgi : (seqPrefix P m)[2 * i]'hi = P (2 * i) := by simp
      have hgj : (seqPrefix P m)[2 * j]'hj = P (2 * j) := by simp
      rw [hgi] at hα; rw [hgj] at hβ
      exact hnotlt (h2 i j α β hα hβ hkb)
  · intro hall
    refine ⟨fun k ↦ ?_, fun i j α β hα hβ hkb ↦ ?_⟩
    · by_contra hneg
      have hnot := hall (2 * k + 1)
      apply hnot
      rw [encHist_mem_badPos_iff]
      refine Or.inl ⟨k, by simp, ?_⟩
      have htake : ((seqPrefix P (2 * k + 1)).take (2 * k)).map MartinMove.nat =
          seqPrefix (projPlay P) (2 * k) := by
        rw [seqPrefix_projPlay]
        congr 1
        refine List.ext_getElem (by simp) fun r hr1 hr2 ↦ ?_
        simp
      have hlen : (decodeList k).length ≤ (seqPrefix (projPlay P) (2 * k)).length := by
        rw [length_seqPrefix]
        exact (length_decodeList_le k).trans (by omega)
      have hfib := inFiberPrefix_iff_mem_fiberTree T (projPlay P)
        (by rw [length_seqPrefix]) hlen
      rw [htake, hfib]
      simpa using hneg
    · by_contra hnotlt
      let m := max (2 * i) (2 * j) + 1
      apply hall m
      rw [encHist_mem_badPos_iff]
      refine Or.inr ⟨i, j, by simp [m], by simp [m], hkb, α, β, ?_, ?_, hnotlt⟩
      · simpa using hα
      · simpa using hβ

end GamePositions

end Descriptive

end
