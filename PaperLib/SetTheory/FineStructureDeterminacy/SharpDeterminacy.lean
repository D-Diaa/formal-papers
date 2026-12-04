module

public import PaperLib.SetTheory.FineStructureDeterminacy.SharpGameHierarchy

/-!
# Analytic Determinacy from Real Sharps

Combines Silver indiscernibles in $L[\text{treeReal } T]$ (`exists_sharp_indiscernibles`) with
the Moschovakis open-game winning hierarchy (`SharpGameHierarchy`) and the Martin closed game
transfer lemmas (`AnalyticDeterminacy`) to prove:
if `∀ x : ℕ → ℕ, HasRealSharp.{v} x`, then every $\boldsymbol{\Sigma}^1_1$ subset of Baire space
is determined.

## Main declarations
* `Descriptive.isDetermined_isProjectiveSigma_one_of_forall_hasRealSharp_core`:
  proof under standard Lean axioms of the $\forall x, x^\#$ branch of
  `Descriptive.martin_analytic_determinacy`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal Cardinal
open ZFSet ZFClass Function

namespace Descriptive

/-! ### Section 1: Canonical Player II move from the Moschovakis winning hierarchy -/

section CanonicalBestMove

/-- `HasStepRank T μ p m n` holds when `p` first enters `winSet T μ` at some successor stage
`γ + 1` and `n` is the least natural number whose Player II move `(n, none)` at turn `m` lands in
`winSet T μ γ`. -/
private def HasStepRank (T : tree ℕ) (μ : Ordinal.{u}) (p : ZFSet.{u}) (m n : ℕ) : Prop :=
  ∃ γ : Ordinal.{u},
    p ∈ winSet T μ (γ + 1) ∧
    p ∉ winSet T μ γ ∧
    insert (pair (zfNat.{u} m) (pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅))) p ∈ winSet T μ γ ∧
    ∀ n' < n,
      insert (pair (zfNat.{u} m) (pair (zfNat.{u} n') (pair (zfNat.{u} 0) ∅))) p ∉ winSet T μ γ

private lemma winSet_step_rank_unique {T : tree ℕ} {μ γ1 γ2 : Ordinal.{u}} {p : ZFSet.{u}}
    (h1a : p ∈ winSet T μ (γ1 + 1)) (h1b : p ∉ winSet T μ γ1)
    (h2a : p ∈ winSet T μ (γ2 + 1)) (h2b : p ∉ winSet T μ γ2) : γ1 = γ2 := by
  rcases lt_trichotomy γ1 γ2 with hlt | rfl | hgt
  · exact (h2b (winSet_mono T μ (Order.succ_le_of_lt hlt) h1a)).elim
  · rfl
  · exact (h1b (winSet_mono T μ (Order.succ_le_of_lt hgt) h2a)).elim

private lemma hasStepRank_unique {T : tree ℕ} {μ : Ordinal.{u}} {p : ZFSet.{u}} {m n1 n2 : ℕ}
    (h1 : HasStepRank T μ p m n1) (h2 : HasStepRank T μ p m n2) : n1 = n2 := by
  obtain ⟨γ1, h1a, h1b, h1in, h1min⟩ := h1
  obtain ⟨γ2, h2a, h2b, h2in, h2min⟩ := h2
  have hγ : γ1 = γ2 := winSet_step_rank_unique h1a h1b h2a h2b
  subst hγ
  rcases lt_trichotomy n1 n2 with hlt | rfl | hgt
  · exact (h2min n1 hlt h1in).elim
  · rfl
  · exact (h1min n2 hgt h2in).elim

/-- Canonical least-move response for Player II at an odd-length position `p` of length `m`. -/
private noncomputable def bestNat (T : tree ℕ) (μ : Ordinal.{u}) (p : ZFSet.{u}) (m : ℕ) : ℕ := by
  classical exact if h : ∃ n : ℕ, HasStepRank T μ p m n then h.choose else 0

private lemma bestNat_eq_of_hasStepRank {T : tree ℕ} {μ : Ordinal.{u}} {p : ZFSet.{u}} {m n : ℕ}
    (hn : HasStepRank T μ p m n) : bestNat T μ p m = n := by
  classical
  have hex : ∃ k : ℕ, HasStepRank T μ p m k := ⟨n, hn⟩
  change (if h : ∃ k : ℕ, HasStepRank T μ p m k then h.choose else 0) = n
  simp only [hex, ↓reduceDIte]
  exact hasStepRank_unique hex.choose_spec hn

private lemma bestNat_eq_zero_of_not_exists {T : tree ℕ} {μ : Ordinal.{u}} {p : ZFSet.{u}} {m : ℕ}
    (hno : ¬ ∃ n : ℕ, HasStepRank T μ p m n) : bestNat T μ p m = 0 := by
  classical
  change (if h : ∃ k : ℕ, HasStepRank T μ p m k then h.choose else 0) = 0
  simp only [hno, ↓reduceDIte]

private lemma bestNat_eq_iff {T : tree ℕ} {μ : Ordinal.{u}} {p : ZFSet.{u}} {m r : ℕ} :
    bestNat T μ p m = r ↔
      HasStepRank T μ p m r ∨ ((∀ n : ℕ, ¬ HasStepRank T μ p m n) ∧ r = 0) := by
  by_cases hex : ∃ n : ℕ, HasStepRank T μ p m n
  · obtain ⟨n, hn⟩ := hex
    rw [bestNat_eq_of_hasStepRank hn]
    constructor
    · rintro rfl; exact Or.inl hn
    · rintro (hr | ⟨hno, _⟩)
      · exact hasStepRank_unique hn hr
      · exact (hno n hn).elim
  · rw [bestNat_eq_zero_of_not_exists hex]
    constructor
    · rintro rfl; exact Or.inr ⟨fun n hn ↦ hex ⟨n, hn⟩, rfl⟩
    · rintro (hr | ⟨_, rfl⟩)
      · exact (hex ⟨r, hr⟩).elim
      · rfl

private lemma exists_min_stage_succ {T : tree ℕ} {μ α : Ordinal.{u}} {p : ZFSet.{u}}
    (hp : p ∈ winSet T μ α) (hnotB : p ∉ BadPos T μ) :
    ∃ γ : Ordinal.{u}, p ∈ winSet T μ (γ + 1) ∧ p ∉ winSet T μ γ := by
  let S : Set Ordinal.{u} := {δ | p ∈ winSet T μ δ}
  let β : Ordinal.{u} := WellFounded.min wellFounded_lt S ⟨α, hp⟩
  have hβ_mem : p ∈ winSet T μ β := WellFounded.min_mem wellFounded_lt S ⟨α, hp⟩
  have hβ_min : ∀ δ < β, p ∉ winSet T μ δ := fun δ hδ hmem ↦
    WellFounded.not_lt_min wellFounded_lt S hmem hδ
  have hsucc : ∀ o : Ordinal.{u}, p ∈ winSet T μ o →
      (∀ δ < o, p ∉ winSet T μ δ) → ∃ γ : Ordinal.{u}, o = γ + 1 := by
    intro o
    induction o using Ordinal.limitRecOn with
    | zero => intro hm _; rw [winSet_zero] at hm; exact (hnotB hm).elim
    | add_one γ _ => intro _ _; exact ⟨γ, rfl⟩
    | limit o ho _ =>
      intro hm hmin
      rw [winSet_limit T μ ho, mem_sep] at hm
      obtain ⟨_, δ, hδo, hpδ⟩ := hm
      exact (hmin δ hδo hpδ).elim
  obtain ⟨γ, hβEq⟩ := hsucc β hβ_mem hβ_min
  exact ⟨γ, hβEq ▸ hβ_mem, hβ_min γ (hβEq ▸ lt_add_one γ)⟩

end CanonicalBestMove

/-! ### Section 2: First-order definability of `bestNat` and finite play simulation in `L[x]` -/

section PlayDefinability

/-- Relabel free variables of a parameter-free bounded formula along `f : Fin k → Fin n`. -/
private def applyBF {n k : ℕ} (f : Fin k → Fin n) (φ : Language.set.BoundedFormula Empty k) :
    Language.set.BoundedFormula Empty n :=
  substBoundBF (fun i ↦ Sum.inr (f i)) φ

private lemma realize_applyBF {M : Type*} [Language.set.Structure M] {n k : ℕ}
    (f : Fin k → Fin n) (φ : Language.set.BoundedFormula Empty k) (xs : Fin n → M) :
    (applyBF f φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim (xs ∘ f) := by
  have h1 := realize_substBoundBF (fun i ↦ Sum.inr (f i)) φ (Empty.elim : Empty → M) xs
  have hcomp : (fun i ↦ Sum.elim (Empty.elim : Empty → M) xs (Sum.inr (f i))) = xs ∘ f := rfl
  rwa [hcomp] at h1

/-- $\Delta_0$ formula expressing `q = insert (pair x y) p`. -/
private def isInsertPairEqF {α : Type*} {n : ℕ}
    (x y p q : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  isPairMemF x y q ⊓
  isSubsetF p q ⊓
  bdAll q ((lastVar n).bdMem (liftT p) ⊔ isPairF (liftT x) (liftT y) (lastVar n))

private lemma isDelta0_isInsertPairEqF {α : Type*} {n : ℕ}
    (x y p q : Language.set.Term (α ⊕ Fin n)) : (isInsertPairEqF x y p q).IsDelta0 :=
  ((isDelta0_isPairMemF _ _ _).inf (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ ((IsDelta0.mem _ _).sup (isDelta0_isPairF _ _ _)))

private lemma realize_isInsertPairEqF_zfSet {α : Type*} {n : ℕ}
    (x y p q : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isInsertPairEqF x y p q).Realize v xs ↔
      q.realize (Sum.elim v xs) =
        insert (pair (x.realize (Sum.elim v xs)) (y.realize (Sum.elim v xs)))
          (p.realize (Sum.elim v xs)) := by
  simp only [isInsertPairEqF, realize_inf, realize_sup, realize_isPairMemF_zfSet,
    realize_isSubsetF_zfSet, realize_bdAll, realize_isPairF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨hxy, hsub⟩, hall⟩
    ext z
    rw [mem_insert_iff]
    exact ⟨fun hz ↦ (hall z hz).symm, fun h ↦ h.elim (fun hEq ↦ hEq ▸ hxy) (fun hzp ↦ hsub hzp)⟩
  · intro hEq
    rw [hEq]
    refine ⟨⟨mem_insert_iff.mpr (Or.inl rfl), fun z hz ↦ mem_insert_iff.mpr (Or.inr hz)⟩,
      fun z hz ↦ (mem_insert_iff.mp hz).symm⟩

/-- $\Delta_0$ matrix of `hasStepRankCoreF` with 6 free variables `(G, μ, w, p, m, n)` and
9 existentially quantified witnesses `(M, A, B, γ, β, β', F, Wγ, Wβ)`. -/
private def hasStepRankBody : Language.set.BoundedFormula Empty 15 :=
  let v (i : Fin 15) : Language.set.Term (Empty ⊕ Fin 15) := Term.var (Sum.inr i)
  isMoveSetF (v 6) (v 1) (v 2) ⊓
  isAllPosF (v 7) (v 6) (v 2) ⊓
  isBadPosSetF (v 8) (v 0) (v 1) (v 7) (v 2) ⊓
  isOrdF (v 9) ⊓
  isSuccF (v 9) (v 10) ⊓
  isSuccF (v 10) (v 11) ⊓
  isWinSeqF (v 12) (v 11) (v 0) (v 6) (v 7) (v 8) (v 2) ⊓
  isPairMemF (v 9) (v 13) (v 12) ⊓
  isPairMemF (v 10) (v 14) (v 12) ⊓
  (v 3).bdMem (v 14) ⊓
  ((v 3).bdMem (v 13)).not ⊓
  bdEx (v 6)
    (isMoveNatF (lastVar 15) (liftT (v 5)) ⊓
     isMoveNoneF (lastVar 15) ⊓
     isInsertPairMemF (liftT (v 4)) (lastVar 15) (liftT (v 3)) (liftT (v 13))) ⊓
  bdAll (v 5)
    (bdAll (liftT (v 6))
      ((isMoveNatF (lastVar 16) (liftT (lastVar 15)) ⊓ isMoveNoneF (lastVar 16)).imp
        (isInsertPairMemF (liftT2 (v 4)) (lastVar 16) (liftT2 (v 3)) (liftT2 (v 13))).not))

private lemma isDelta0_hasStepRankBody : hasStepRankBody.IsDelta0 := by
  dsimp only [hasStepRankBody]
  refine ((((((((((((isDelta0_isMoveSetF _ _ _).inf (isDelta0_isAllPosF _ _ _)).inf
    (isDelta0_isBadPosSetF _ _ _ _ _)).inf (isDelta0_isOrdF _)).inf
    (isDelta0_isSuccF _ _)).inf (isDelta0_isSuccF _ _)).inf
    (isDelta0_isWinSeqF _ _ _ _ _ _ _)).inf (isDelta0_isPairMemF _ _ _)).inf
    (isDelta0_isPairMemF _ _ _)).inf (IsDelta0.mem _ _)).inf
    (IsDelta0.mem _ _).not).inf
    (IsDelta0.bdEx _ (((isDelta0_isMoveNatF _ _).inf (isDelta0_isMoveNoneF _)).inf
      (isDelta0_isInsertPairMemF _ _ _ _)))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _
      (((isDelta0_isMoveNatF _ _).inf (isDelta0_isMoveNoneF _)).imp
        (isDelta0_isInsertPairMemF _ _ _ _).not)))

private lemma zfNat_mem_LClass {a : ZFSet.{u}} (k : ℕ) : zfNat.{u} k ∈ LClass a :=
  (isInnerModel_relConstructibleClass (a : ZFClass.{u})).toZFSet_mem (k : Ordinal.{u})

private noncomputable abbrev gameL (T : tree ℕ) :
    LClass (baireRealToZFSet.{u} (treeReal.{u} T)) :=
  ⟨gameCodeSet.{u} T, gameCodeSet_mem_LClass T⟩

private noncomputable abbrev ordL (T : tree ℕ) (μ : Ordinal.{u}) :
    LClass (baireRealToZFSet.{u} (treeReal.{u} T)) :=
  ⟨μ.toZFSet, (isInnerModel_relConstructibleClass _).toZFSet_mem μ⟩

private noncomputable abbrev omegaL (T : tree ℕ) :
    LClass (baireRealToZFSet.{u} (treeReal.{u} T)) :=
  ⟨ZFSet.omega, (isInnerModel_relConstructibleClass _).isRudimentaryClosed.omega_mem⟩

private noncomputable abbrev natL {a : ZFSet.{u}} (k : ℕ) : LClass a :=
  ⟨zfNat.{u} k, zfNat_mem_LClass k⟩

/-- $\mathcal{L}_{\in}$-formula defining `HasStepRank T μ p m n` in `L[treeReal T]` on
`![GL, μL, wL, pL, zfNat m, zfNat n]`. -/
private def hasStepRankCoreF : Language.set.BoundedFormula Empty 6 :=
  hasStepRankBody.ex.ex.ex.ex.ex.ex.ex.ex.ex

private lemma realize_hasStepRankCoreF_LClass (T : tree ℕ) (μ : Ordinal.{u})
    (pL : LClass (baireRealToZFSet.{u} (treeReal.{u} T))) (m n : ℕ) :
    hasStepRankCoreF.Realize Empty.elim
      ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, natL.{u} n] ↔
      HasStepRank T μ pL.1 m n := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  simp only [hasStepRankCoreF, realize_ex]
  constructor
  · rintro ⟨M, A, B, γ, β, β', F, Wγ, Wβ, hbody⟩
    let vec : Fin 15 → LClass a :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, natL.{u} n] M) A) B)
        γ) β) β') F) Wγ) Wβ
    have hbodyZ : hasStepRankBody.Realize Empty.elim (Subtype.val ∘ vec) := by
      have hsub := isDelta0_hasStepRankBody.realize_subtype_iff hL.isTransitiveClass Empty.elim vec
      have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim :=
        funext fun x ↦ x.elim
      rw [hc] at hsub
      exact hsub.mpr hbody
    simp only [hasStepRankBody, realize_inf, realize_not, realize_imp, realize_bdEx, realize_bdAll,
      realize_isMoveNatF_zfSet, realize_isMoveNoneF_zfSet, realize_isInsertPairMemF_zfSet,
      Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      realize_lastVar, realize_liftT] at hbodyZ
    rcases hbodyZ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hA⟩, hB⟩, hord⟩, hsucc1⟩, hsucc2⟩, hF⟩, hWγ⟩, hWβ⟩,
      hpWβ⟩, hpWγ⟩, ⟨mv, _, ⟨⟨t, hmt⟩, ⟨c, hmc⟩⟩, hins⟩⟩, hmin⟩
    have hMEq : M.1 = MoveSet μ :=
      (realize_isMoveSetF_zfSet (Term.var (Sum.inr 6)) (Term.var (Sum.inr 1))
        (Term.var (Sum.inr 2)) Empty.elim (Subtype.val ∘ vec) rfl rfl).mp hM
    have hAEq : A.1 = AllPos μ :=
      (realize_isAllPosF_zfSet (Term.var (Sum.inr 7)) (Term.var (Sum.inr 6))
        (Term.var (Sum.inr 2)) Empty.elim (Subtype.val ∘ vec) hMEq rfl).mp hA
    have hBEq : B.1 = BadPos T μ :=
      (realize_isBadPosSetF_zfSet (Term.var (Sum.inr 8)) (Term.var (Sum.inr 0))
        (Term.var (Sum.inr 1)) (Term.var (Sum.inr 7)) (Term.var (Sum.inr 2))
        Empty.elim (Subtype.val ∘ vec) rfl rfl hAEq rfl).mp hB
    have hord' : IsOrdinal γ.1 := (realize_isOrdF_zfSet _ Empty.elim (Subtype.val ∘ vec)).mp hord
    let γ0 : Ordinal.{u} := γ.1.rank
    have hγEq : γ.1 = γ0.toZFSet := hord'.toZFSet_rank_eq.symm
    have hβEq : β.1 = (γ0 + 1).toZFSet := by
      have h1 := (realize_isSuccF_zfSet _ _ Empty.elim (Subtype.val ∘ vec)).mp hsucc1
      change β.1 = insert γ.1 γ.1 at h1
      rw [h1, hγEq, ← Ordinal.toZFSet_add_one]
    have hβ'Eq : β'.1 = (γ0 + 1 + 1).toZFSet := by
      have h1 := (realize_isSuccF_zfSet _ _ Empty.elim (Subtype.val ∘ vec)).mp hsucc2
      change β'.1 = insert β.1 β.1 at h1
      rw [h1, hβEq, ← Ordinal.toZFSet_add_one]
    obtain ⟨δ, _, hFEq⟩ :=
      (realize_isWinSeqF_zfSet (Term.var (Sum.inr 12)) (Term.var (Sum.inr 11))
        (Term.var (Sum.inr 0)) (Term.var (Sum.inr 6)) (Term.var (Sum.inr 7))
        (Term.var (Sum.inr 8)) (Term.var (Sum.inr 2)) Empty.elim (Subtype.val ∘ vec)
        rfl hMEq hAEq hBEq rfl).mp hF
    change F.1 = winSeq T μ δ at hFEq
    have hWγ' : pair γ0.toZFSet Wγ.1 ∈ winSeq T μ δ := by
      have h1 := (realize_isPairMemF_zfSet _ _ _ Empty.elim (Subtype.val ∘ vec)).mp hWγ
      change pair γ.1 Wγ.1 ∈ F.1 at h1
      rwa [hγEq, hFEq] at h1
    have hWβ' : pair (γ0 + 1).toZFSet Wβ.1 ∈ winSeq T μ δ := by
      have h1 := (realize_isPairMemF_zfSet _ _ _ Empty.elim (Subtype.val ∘ vec)).mp hWβ
      change pair β.1 Wβ.1 ∈ F.1 at h1
      rwa [hβEq, hFEq] at h1
    obtain ⟨γ1, _, hγ1Eq, hWγEq⟩ := pair_mem_winSeq_iff.mp hWγ'
    obtain ⟨β1, _, hβ1Eq, hWβEq⟩ := pair_mem_winSeq_iff.mp hWβ'
    have hγ1 : γ0 = γ1 := Ordinal.toZFSet_injective hγ1Eq
    have hβ1 : γ0 + 1 = β1 := Ordinal.toZFSet_injective hβ1Eq
    subst hγ1; subst hβ1
    change mv = pair (zfNat.{u} n) t at hmt
    change insert (pair (zfNat.{u} m) mv) pL.1 ∈ Wγ.1 at hins
    change pL.1 ∈ Wβ.1 at hpWβ
    change pL.1 ∉ Wγ.1 at hpWγ
    have hc : c = zfNat.{u} n := (pair_inj.mp (hmc.symm.trans hmt)).1
    rw [hmc, hc, hWγEq] at hins
    rw [hWβEq] at hpWβ
    rw [hWγEq] at hpWγ
    refine ⟨γ0, hpWβ, hpWγ, hins, fun n' hn' ↦ ?_⟩
    have hn'm : zfNat.{u} n' ∈ (natL.{u} (a := a) n).1 := zfNat_mem_zfNat_iff.mpr hn'
    have hmvM : pair (zfNat.{u} n') (pair (zfNat.{u} 0) ∅) ∈ M.1 :=
      hMEq ▸ mem_moveSet_iff.mpr (Or.inl ⟨n', rfl⟩)
    have hnot := hmin (zfNat.{u} n') hn'm _ hmvM ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    change insert (pair (zfNat.{u} m) (pair (zfNat.{u} n') (pair (zfNat.{u} 0) ∅))) pL.1 ∉ Wγ.1
      at hnot
    rwa [hWγEq] at hnot
  · rintro ⟨γ0, hpWβ, hpWγ, hins, hmin⟩
    let M : LClass a := ⟨MoveSet μ, moveSet_mem_of_isInnerModel hL μ⟩
    let A : LClass a := ⟨AllPos μ, allPos_mem_of_isInnerModel hL μ⟩
    let B : LClass a := ⟨BadPos T μ, badPos_mem_LClass T μ⟩
    let γ : LClass a := ⟨γ0.toZFSet, hL.toZFSet_mem γ0⟩
    let β : LClass a := ⟨(γ0 + 1).toZFSet, hL.toZFSet_mem (γ0 + 1)⟩
    let β' : LClass a := ⟨(γ0 + 1 + 1).toZFSet, hL.toZFSet_mem (γ0 + 1 + 1)⟩
    let F : LClass a := ⟨winSeq T μ (γ0 + 1 + 1), winSeq_mem_LClass T μ (γ0 + 1 + 1)⟩
    let Wγ : LClass a := ⟨winSet T μ γ0, winSet_mem_LClass T μ γ0⟩
    let Wβ : LClass a := ⟨winSet T μ (γ0 + 1), winSet_mem_LClass T μ (γ0 + 1)⟩
    refine ⟨M, A, B, γ, β, β', F, Wγ, Wβ, ?_⟩
    let vec : Fin 15 → LClass a :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, natL.{u} n] M) A) B)
        γ) β) β') F) Wγ) Wβ
    have hsub := isDelta0_hasStepRankBody.realize_subtype_iff hL.isTransitiveClass Empty.elim vec
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim :=
      funext fun x ↦ x.elim
    rw [hc] at hsub
    refine hsub.mp ?_
    simp only [hasStepRankBody, realize_inf, realize_not, realize_imp, realize_bdEx, realize_bdAll,
      realize_isMoveNatF_zfSet, realize_isMoveNoneF_zfSet, realize_isInsertPairMemF_zfSet,
      Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      realize_lastVar, realize_liftT]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      (realize_isMoveSetF_zfSet _ _ _ Empty.elim (Subtype.val ∘ vec) rfl rfl).mpr rfl,
      (realize_isAllPosF_zfSet _ _ _ Empty.elim (Subtype.val ∘ vec) rfl rfl).mpr rfl⟩,
      (realize_isBadPosSetF_zfSet _ _ _ _ _ Empty.elim (Subtype.val ∘ vec)
        rfl rfl rfl rfl).mpr rfl⟩,
      (realize_isOrdF_zfSet _ Empty.elim (Subtype.val ∘ vec)).mpr (isOrdinal_toZFSet γ0)⟩,
      (realize_isSuccF_zfSet _ _ Empty.elim (Subtype.val ∘ vec)).mpr
        (Ordinal.toZFSet_add_one γ0)⟩,
      (realize_isSuccF_zfSet _ _ Empty.elim (Subtype.val ∘ vec)).mpr
        (Ordinal.toZFSet_add_one (γ0 + 1))⟩,
      (realize_isWinSeqF_zfSet _ _ _ _ _ _ _ Empty.elim (Subtype.val ∘ vec)
        rfl rfl rfl rfl rfl).mpr ⟨γ0 + 1 + 1, rfl, rfl⟩⟩,
      (realize_isPairMemF_zfSet _ _ _ Empty.elim (Subtype.val ∘ vec)).mpr
        (pair_mem_winSeq_iff.mpr ⟨γ0, (lt_add_one γ0).trans (lt_add_one _), rfl, rfl⟩)⟩,
      (realize_isPairMemF_zfSet _ _ _ Empty.elim (Subtype.val ∘ vec)).mpr
        (pair_mem_winSeq_iff.mpr ⟨γ0 + 1, lt_add_one _, rfl, rfl⟩)⟩,
      hpWβ⟩, hpWγ⟩,
      ⟨pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅), mem_moveSet_iff.mpr (Or.inl ⟨n, rfl⟩),
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hins⟩⟩, ?_⟩
    intro n' hn' mv _ ⟨⟨t, hmt⟩, ⟨c, hmc⟩⟩
    obtain ⟨k, hkn, rfl⟩ := mem_zfNat_iff.mp hn'
    have hc : c = zfNat.{u} k := (pair_inj.mp (hmc.symm.trans hmt)).1
    change insert (pair (zfNat.{u} m) mv) pL.1 ∉ winSet T μ γ0
    rw [hmc, hc]
    exact hmin k hkn

/-- $\mathcal{L}_{\in}$-formula defining `bestNat T μ p m = r` on
`![GL, μL, wL, pL, zfNat m, zfNat r]`. -/
private def isBestNatCoreF : Language.set.BoundedFormula Empty 6 :=
  hasStepRankCoreF ⊔
  (bdAll (Term.var (Sum.inr 2)) (applyBF ![0, 1, 2, 3, 4, 6] hasStepRankCoreF).not ⊓
   isEmptyF (Term.var (Sum.inr 5)))

private lemma realize_isBestNatCoreF_LClass (T : tree ℕ) (μ : Ordinal.{u})
    (pL : LClass (baireRealToZFSet.{u} (treeReal.{u} T))) (m r : ℕ) :
    isBestNatCoreF.Realize Empty.elim
      ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, natL.{u} r] ↔
      bestNat T μ pL.1 m = r := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  rw [bestNat_eq_iff]
  simp only [isBestNatCoreF, realize_sup, realize_inf, realize_bdAll, realize_not, realize_applyBF]
  refine or_congr (realize_hasStepRankCoreF_LClass T μ pL m r) (and_congr ?_ ?_)
  · constructor
    · intro hall n
      have hvec : (Fin.snoc ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m,
          natL.{u} r] (natL.{u} (a := a) n)) ∘ ![0, 1, 2, 3, 4, 6] =
          ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, natL.{u} n] := by
        funext i; fin_cases i <;> rfl
      have hnot := hall (natL.{u} (a := a) n) (zfNat_mem_omega n)
      rw [hvec] at hnot
      exact fun h ↦ hnot ((realize_hasStepRankCoreF_LClass T μ pL m n).mpr h)
    · intro hall nL hnω
      obtain ⟨n, hnEq⟩ := mem_omega_iff_exists_zfNat.mp hnω
      have hnL : nL = natL.{u} n := Subtype.ext hnEq
      have hvec : (Fin.snoc ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m,
          natL.{u} r] nL) ∘ ![0, 1, 2, 3, 4, 6] =
          ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, nL] := by
        funext i; fin_cases i <;> rfl
      rw [hvec, hnL, realize_hasStepRankCoreF_LClass T μ pL m n]
      exact hall n
  · have hsub :=
      (isDelta0_isEmptyF (α := Empty) (n := 6) (Term.var (Sum.inr 5))).realize_subtype_iff
      hL.isTransitiveClass Empty.elim
      ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} m, natL.{u} r]
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim :=
      funext fun x ↦ x.elim
    rw [hc] at hsub
    rw [← hsub, realize_isEmptyF_zfSet]
    change zfNat.{u} r = ∅ ↔ r = 0
    rw [← zfNat_zero]
    exact ⟨fun h ↦ zfNat_injective h, fun h ↦ h ▸ rfl⟩

/-- Formula `q = insert (pair (zfNat step) (pair (zfNat natVal) (pair (zfNat 0) ∅))) p`. -/
private def isStepEvenToOddNoneF (step natVal : ℕ) : Language.set.BoundedFormula Empty 2 :=
  let v (i : Fin 5) : Language.set.Term (Empty ⊕ Fin 5) := Term.var (Sum.inr i)
  (isNatConstF step (v 2) ⊓
   isNatConstF natVal (v 3) ⊓
   isMoveNatF (v 4) (v 3) ⊓
   isMoveNoneF (v 4) ⊓
   isInsertPairEqF (v 2) (v 4) (v 0) (v 1)).ex.ex.ex

private lemma realize_isStepEvenToOddNoneF_LClass {a : ZFSet.{u}}
    (step natVal : ℕ) (pL qL : LClass a) :
    (isStepEvenToOddNoneF step natVal).Realize Empty.elim ![pL, qL] ↔
      qL.1 = insert (pair (zfNat.{u} step)
        (pair (zfNat.{u} natVal) (pair (zfNat.{u} 0) ∅))) pL.1 := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have hrc := hL.isRudimentaryClosed
  let body : Language.set.BoundedFormula Empty 5 :=
    let v (i : Fin 5) : Language.set.Term (Empty ⊕ Fin 5) := Term.var (Sum.inr i)
    isNatConstF step (v 2) ⊓ isNatConstF natVal (v 3) ⊓
    isMoveNatF (v 4) (v 3) ⊓ isMoveNoneF (v 4) ⊓ isInsertPairEqF (v 2) (v 4) (v 0) (v 1)
  have hΔ0 : body.IsDelta0 :=
    ((((isDelta0_isNatConstF step _).inf (isDelta0_isNatConstF natVal _)).inf
      (isDelta0_isMoveNatF _ _)).inf (isDelta0_isMoveNoneF _)).inf
        (isDelta0_isInsertPairEqF _ _ _ _)
  simp only [isStepEvenToOddNoneF, realize_ex]
  constructor
  · rintro ⟨mL, nL, mvL, h⟩
    let vec : Fin 5 → LClass a := Fin.snoc (Fin.snoc (Fin.snoc ![pL, qL] mL) nL) mvL
    have hsub := hΔ0.realize_subtype_iff hL.isTransitiveClass Empty.elim vec
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    have hz : body.Realize Empty.elim (Subtype.val ∘ vec) := hsub.mpr h
    simp only [body, realize_inf, realize_isNatConstF_zfSet, realize_isMoveNatF_zfSet,
      realize_isMoveNoneF_zfSet, realize_isInsertPairEqF_zfSet] at hz
    rcases hz with ⟨⟨⟨⟨hm, hn⟩, ⟨t, hmt⟩⟩, ⟨c, hmc⟩⟩, hq⟩
    change mL.1 = zfNat.{u} step at hm
    change nL.1 = zfNat.{u} natVal at hn
    change mvL.1 = pair nL.1 t at hmt
    change mvL.1 = pair c (pair (zfNat.{u} 0) ∅) at hmc
    change qL.1 = insert (pair mL.1 mvL.1) pL.1 at hq
    have hcEq : c = zfNat.{u} natVal := (pair_inj.mp (hmc.symm.trans hmt)).1.trans hn
    rw [hq, hm, hmc, hcEq]
  · intro hq
    let mL : LClass a := ⟨zfNat.{u} step, zfNat_mem_LClass step⟩
    let nL : LClass a := ⟨zfNat.{u} natVal, zfNat_mem_LClass natVal⟩
    let mvL : LClass a := ⟨pair (zfNat.{u} natVal) (pair (zfNat.{u} 0) ∅),
      hrc.pair_mem (zfNat_mem_LClass natVal)
        (hrc.pair_mem (zfNat_mem_LClass 0) hrc.empty_mem)⟩
    refine ⟨mL, nL, mvL, ?_⟩
    let vec : Fin 5 → LClass a := Fin.snoc (Fin.snoc (Fin.snoc ![pL, qL] mL) nL) mvL
    have hsub := hΔ0.realize_subtype_iff hL.isTransitiveClass Empty.elim vec
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    refine hsub.mp ?_
    simp only [body, realize_inf, realize_isNatConstF_zfSet, realize_isMoveNatF_zfSet,
      realize_isMoveNoneF_zfSet, realize_isInsertPairEqF_zfSet]
    exact ⟨⟨⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩, ⟨_, rfl⟩⟩, hq⟩

/-- Formula `q = insert (pair (zfNat step) (pair (zfNat natVal) (pair (zfNat 1) ord))) p`. -/
private def isStepEvenToOddSomeF (step natVal : ℕ) : Language.set.BoundedFormula Empty 3 :=
  let v (i : Fin 6) : Language.set.Term (Empty ⊕ Fin 6) := Term.var (Sum.inr i)
  (isNatConstF step (v 3) ⊓
   isNatConstF natVal (v 4) ⊓
   isMoveNatF (v 5) (v 4) ⊓
   isMoveSomeF (v 5) (v 0) ⊓
   isInsertPairEqF (v 3) (v 5) (v 1) (v 2)).ex.ex.ex

private lemma realize_isStepEvenToOddSomeF_LClass {a : ZFSet.{u}}
    (step natVal : ℕ) (ordL pL qL : LClass a) :
    (isStepEvenToOddSomeF step natVal).Realize Empty.elim ![ordL, pL, qL] ↔
      qL.1 = insert (pair (zfNat.{u} step) (pair (zfNat.{u} natVal)
        (pair (zfNat.{u} 1) ordL.1))) pL.1 := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have hrc := hL.isRudimentaryClosed
  let body : Language.set.BoundedFormula Empty 6 :=
    let v (i : Fin 6) : Language.set.Term (Empty ⊕ Fin 6) := Term.var (Sum.inr i)
    isNatConstF step (v 3) ⊓ isNatConstF natVal (v 4) ⊓
    isMoveNatF (v 5) (v 4) ⊓ isMoveSomeF (v 5) (v 0) ⊓ isInsertPairEqF (v 3) (v 5) (v 1) (v 2)
  have hΔ0 : body.IsDelta0 :=
    ((((isDelta0_isNatConstF step _).inf (isDelta0_isNatConstF natVal _)).inf
      (isDelta0_isMoveNatF _ _)).inf (isDelta0_isMoveSomeF _ _)).inf
        (isDelta0_isInsertPairEqF _ _ _ _)
  simp only [isStepEvenToOddSomeF, realize_ex]
  constructor
  · rintro ⟨mL, nL, mvL, h⟩
    let vec : Fin 6 → LClass a := Fin.snoc (Fin.snoc (Fin.snoc ![ordL, pL, qL] mL) nL) mvL
    have hsub := hΔ0.realize_subtype_iff hL.isTransitiveClass Empty.elim vec
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    have hz : body.Realize Empty.elim (Subtype.val ∘ vec) := hsub.mpr h
    simp only [body, realize_inf, realize_isNatConstF_zfSet, realize_isMoveNatF_zfSet,
      realize_isMoveSomeF_zfSet, realize_isInsertPairEqF_zfSet] at hz
    rcases hz with ⟨⟨⟨⟨hm, hn⟩, ⟨t, hmt⟩⟩, ⟨c, hmc⟩⟩, hq⟩
    change mL.1 = zfNat.{u} step at hm
    change nL.1 = zfNat.{u} natVal at hn
    change mvL.1 = pair nL.1 t at hmt
    change mvL.1 = pair c (pair (zfNat.{u} 1) ordL.1) at hmc
    change qL.1 = insert (pair mL.1 mvL.1) pL.1 at hq
    have hcEq : c = zfNat.{u} natVal := (pair_inj.mp (hmc.symm.trans hmt)).1.trans hn
    rw [hq, hm, hmc, hcEq]
  · intro hq
    let mL : LClass a := ⟨zfNat.{u} step, zfNat_mem_LClass step⟩
    let nL : LClass a := ⟨zfNat.{u} natVal, zfNat_mem_LClass natVal⟩
    let mvL : LClass a := ⟨pair (zfNat.{u} natVal) (pair (zfNat.{u} 1) ordL.1),
      hrc.pair_mem (zfNat_mem_LClass natVal) (hrc.pair_mem (zfNat_mem_LClass 1) ordL.2)⟩
    refine ⟨mL, nL, mvL, ?_⟩
    let vec : Fin 6 → LClass a := Fin.snoc (Fin.snoc (Fin.snoc ![ordL, pL, qL] mL) nL) mvL
    have hsub := hΔ0.realize_subtype_iff hL.isTransitiveClass Empty.elim vec
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    refine hsub.mp ?_
    simp only [body, realize_inf, realize_isNatConstF_zfSet, realize_isMoveNatF_zfSet,
      realize_isMoveSomeF_zfSet, realize_isInsertPairEqF_zfSet]
    exact ⟨⟨⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩, ⟨_, rfl⟩⟩, hq⟩

/-- Formula `q = insert (pair (zfNat step) (pair (zfNat (bestNat T μ p step)) (pair 0 ∅))) p`. -/
private def isStepOddToEvenF (step : ℕ) : Language.set.BoundedFormula Empty 5 :=
  let v (i : Fin 8) : Language.set.Term (Empty ⊕ Fin 8) := Term.var (Sum.inr i)
  (isNatConstF step (v 5) ⊓
   (v 6).bdMem (v 2) ⊓
   applyBF ![0, 1, 2, 3, 5, 6] isBestNatCoreF ⊓
   isMoveNatF (v 7) (v 6) ⊓
   isMoveNoneF (v 7) ⊓
   isInsertPairEqF (v 5) (v 7) (v 3) (v 4)).ex.ex.ex

private lemma realize_isStepOddToEvenF_LClass (T : tree ℕ) (μ : Ordinal.{u}) (step : ℕ)
    (pL qL : LClass (baireRealToZFSet.{u} (treeReal.{u} T))) :
    (isStepOddToEvenF step).Realize Empty.elim
      ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, qL] ↔
      qL.1 = insert (pair (zfNat.{u} step)
        (pair (zfNat.{u} (bestNat T μ pL.1 step)) (pair (zfNat.{u} 0) ∅))) pL.1 := by
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have hrc := hL.isRudimentaryClosed
  simp only [isStepOddToEvenF, realize_ex, realize_inf, realize_applyBF]
  have hΔ0_nat (v : Fin 8 → LClass a) :
      (isNatConstF step (Term.var (Sum.inr 5))).Realize Empty.elim v ↔
        (v 5).1 = zfNat.{u} step := by
    have hsub := (isDelta0_isNatConstF (α := Empty) step (Term.var (Sum.inr 5))).realize_subtype_iff
      hL.isTransitiveClass Empty.elim v
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    rw [← hsub, realize_isNatConstF_zfSet]; rfl
  have hΔ0_mn (v : Fin 8 → LClass a) :
      (isMoveNatF (Term.var (Sum.inr 7)) (Term.var (Sum.inr 6))).Realize Empty.elim v ↔
        ∃ t, (v 7).1 = pair (v 6).1 t := by
    have hsub := (isDelta0_isMoveNatF (α := Empty) (Term.var (Sum.inr 7))
      (Term.var (Sum.inr 6))).realize_subtype_iff hL.isTransitiveClass Empty.elim v
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    rw [← hsub, realize_isMoveNatF_zfSet]; rfl
  have hΔ0_no (v : Fin 8 → LClass a) :
      (isMoveNoneF (Term.var (Sum.inr 7))).Realize Empty.elim v ↔
        ∃ c, (v 7).1 = pair c (pair (zfNat.{u} 0) ∅) := by
    have hsub := (isDelta0_isMoveNoneF (α := Empty) (Term.var (Sum.inr 7))).realize_subtype_iff
      hL.isTransitiveClass Empty.elim v
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    rw [← hsub, realize_isMoveNoneF_zfSet]; rfl
  have hΔ0_ins (v : Fin 8 → LClass a) :
      (isInsertPairEqF (Term.var (Sum.inr 5)) (Term.var (Sum.inr 7))
        (Term.var (Sum.inr 3)) (Term.var (Sum.inr 4))).Realize Empty.elim v ↔
        (v 4).1 = insert (pair (v 5).1 (v 7).1) (v 3).1 := by
    have hsub := (isDelta0_isInsertPairEqF (α := Empty) (Term.var (Sum.inr 5))
      (Term.var (Sum.inr 7)) (Term.var (Sum.inr 3)) (Term.var (Sum.inr 4))).realize_subtype_iff
      hL.isTransitiveClass Empty.elim v
    have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim := funext fun x ↦ x.elim
    rw [hc] at hsub
    rw [← hsub, realize_isInsertPairEqF_zfSet]; rfl
  constructor
  · rintro ⟨mL, rL, mvL, ⟨⟨⟨⟨⟨hm, hrω⟩, hbest⟩, hmn⟩, hno⟩, hins⟩⟩
    let vec : Fin 8 → LClass a :=
      Fin.snoc (Fin.snoc (Fin.snoc ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, qL] mL) rL) mvL
    have hmEq : mL.1 = zfNat.{u} step := (hΔ0_nat vec).mp hm
    have hmL : mL = natL.{u} step := Subtype.ext hmEq
    have hrω' : rL.1 ∈ ZFSet.omega := hrω
    obtain ⟨r, hrEq⟩ := mem_omega_iff_exists_zfNat.mp hrω'
    have hrL : rL = natL.{u} r := Subtype.ext hrEq
    have hvec : vec ∘ ![0, 1, 2, 3, 5, 6] =
        ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, mL, rL] := by
      funext i; fin_cases i <;> rfl
    change isBestNatCoreF.Realize Empty.elim (vec ∘ ![0, 1, 2, 3, 5, 6]) at hbest
    rw [hvec, hmL, hrL, realize_isBestNatCoreF_LClass T μ pL step r] at hbest
    obtain ⟨t, hmt⟩ := (hΔ0_mn vec).mp hmn
    obtain ⟨c, hmc⟩ := (hΔ0_no vec).mp hno
    have hq := (hΔ0_ins vec).mp hins
    change mvL.1 = pair rL.1 t at hmt
    change mvL.1 = pair c (pair (zfNat.{u} 0) ∅) at hmc
    change qL.1 = insert (pair mL.1 mvL.1) pL.1 at hq
    have hcEq : c = zfNat.{u} r := (pair_inj.mp (hmc.symm.trans hmt)).1.trans hrEq
    rw [hq, hmEq, hmc, hcEq, hbest]
  · intro hq
    let r : ℕ := bestNat T μ pL.1 step
    let mvL : LClass a := ⟨pair (zfNat.{u} r) (pair (zfNat.{u} 0) ∅),
      hrc.pair_mem (zfNat_mem_LClass r) (hrc.pair_mem (zfNat_mem_LClass 0) hrc.empty_mem)⟩
    refine ⟨natL.{u} step, natL.{u} r, mvL, ?_⟩
    let vec : Fin 8 → LClass a :=
      Fin.snoc (Fin.snoc (Fin.snoc ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, qL]
        (natL.{u} step)) (natL.{u} r)) mvL
    have hvec : vec ∘ ![0, 1, 2, 3, 5, 6] =
        ![gameL.{u} T, ordL.{u} T μ, omegaL.{u} T, pL, natL.{u} step, natL.{u} r] := by
      funext i; fin_cases i <;> rfl
    refine ⟨⟨⟨⟨⟨(hΔ0_nat vec).mpr rfl, zfNat_mem_omega r⟩, ?_⟩,
      (hΔ0_mn vec).mpr ⟨_, rfl⟩⟩, (hΔ0_no vec).mpr ⟨_, rfl⟩⟩, (hΔ0_ins vec).mpr hq⟩
    change isBestNatCoreF.Realize Empty.elim (vec ∘ ![0, 1, 2, 3, 5, 6])
    rw [hvec, realize_isBestNatCoreF_LClass T μ pL step r]

/-- Extend an even-position predicate `φEven` across Player I's move at round `2 * j`. -/
private def extendEvenToOddF {m k : ℕ} (xs : Fin (m + 1) → ℕ) (mask : Fin (m + 1) → Bool)
    (perm : {i : Fin (m + 1) // mask i = true} ≃ Fin k)
    (j : ℕ) (hj : j ≤ m) (φEven : Language.set.BoundedFormula Empty (4 + k + 1)) :
    Language.set.BoundedFormula Empty (4 + k + 1) :=
  let prevIdx : Fin (4 + k + 1) → Fin (4 + k + 2) := fun i ↦
    if h : i.1 < 4 + k then ⟨i.1, by omega⟩ else ⟨4 + k + 1, by omega⟩
  let stepF : Language.set.BoundedFormula Empty (4 + k + 2) :=
    if hmask : mask ⟨j, Nat.lt_succ_of_le hj⟩ = true then
      let idx : Fin k := perm ⟨⟨j, Nat.lt_succ_of_le hj⟩, hmask⟩
      applyBF ![⟨4 + idx.1, by omega⟩, ⟨4 + k + 1, by omega⟩, ⟨4 + k, by omega⟩]
        (isStepEvenToOddSomeF (2 * j) (xs ⟨j, Nat.lt_succ_of_le hj⟩))
    else
      applyBF ![⟨4 + k + 1, by omega⟩, ⟨4 + k, by omega⟩]
        (isStepEvenToOddNoneF (2 * j) (xs ⟨j, Nat.lt_succ_of_le hj⟩))
  (applyBF prevIdx φEven ⊓ stepF).ex

/-- Extend an odd-position predicate `φOdd` across Player II's `bestNat` move at round `2 * j + 1`.
-/
private def extendOddToEvenF {k : ℕ} (j : ℕ)
    (φOdd : Language.set.BoundedFormula Empty (4 + k + 1)) :
    Language.set.BoundedFormula Empty (4 + k + 1) :=
  let prevIdx : Fin (4 + k + 1) → Fin (4 + k + 2) := fun i ↦
    if h : i.1 < 4 + k then ⟨i.1, by omega⟩ else ⟨4 + k + 1, by omega⟩
  (applyBF prevIdx φOdd ⊓
   applyBF ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
     ⟨4 + k + 1, by omega⟩, ⟨4 + k, by omega⟩] (isStepOddToEvenF (2 * j + 1))).ex

/-- Recursively constructed formula characterizing `pos = encHist (seqPrefix P (2 * j))`. -/
private def isEvenPosF {m k : ℕ} (xs : Fin (m + 1) → ℕ) (mask : Fin (m + 1) → Bool)
    (perm : {i : Fin (m + 1) // mask i = true} ≃ Fin k) :
    (j : ℕ) → j ≤ m → Language.set.BoundedFormula Empty (4 + k + 1)
  | 0, _ => isEmptyF (lastVar (4 + k))
  | j + 1, hj =>
    extendOddToEvenF j
      (extendEvenToOddF xs mask perm j (Nat.le_of_succ_le hj)
        (isEvenPosF xs mask perm j (Nat.le_of_succ_le hj)))

/-- Formula on `4 + k` variables `![GL, μL, wL, rL] ++ (ordL ∘ t)` characterizing
`natResp τM m (mkMoves t) = r`. -/
private def playRespF {m k : ℕ} (xs : Fin (m + 1) → ℕ) (mask : Fin (m + 1) → Bool)
    (perm : {i : Fin (m + 1) // mask i = true} ≃ Fin k) :
    Language.set.BoundedFormula Empty (4 + k) :=
  let φOdd : Language.set.BoundedFormula Empty (4 + k + 1) :=
    extendEvenToOddF xs mask perm m le_rfl (isEvenPosF xs mask perm m le_rfl)
  (applyBF (fun i : Fin (4 + k + 1) ↦ i.castSucc) φOdd ⊓
   isNatConstF (2 * m + 1) (lastVar (4 + k + 1)) ⊓
   applyBF ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
     ⟨4 + k, by omega⟩, ⟨4 + k + 1, by omega⟩, ⟨3, by omega⟩] isBestNatCoreF).ex.ex

end PlayDefinability

/-! ### Section 3: Dichotomy via Moschovakis stabilization and Silver indiscernibles -/

section SharpBranch

/-- Canonical Player II strategy in `martinGameSet T μ.ToType` defined by `bestNat`. -/
private noncomputable def canonStratTwo (T : tree ℕ) (μ : Ordinal.{u}) :
    PlayerTwoStrategy (MartinMove μ.ToType) :=
  fun h ↦ ⟨bestNat T μ (encHist h.1) h.1.length, none⟩

private lemma winningOne_of_empty_notMem_winSet (T : tree ℕ) (μ αStar : Ordinal.{u})
    (hfix : winSet T μ (αStar + 1) = winSet T μ αStar)
    (hnot0 : (∅ : ZFSet.{u}) ∉ winSet T μ αStar) :
    ∃ σM : PlayerOneStrategy (MartinMove μ.ToType),
      IsWinningOne (martinGameSet T μ.ToType) σM := by
  classical
  have hexStep (h : EvenHistory (MartinMove μ.ToType)) (hp : encHist h.1 ∉ winSet T μ αStar) :
      ∃ mv : MartinMove μ.ToType, encHist (h.1 ++ [mv]) ∉ winSet T μ αStar := by
    by_contra hall
    push Not at hall
    apply hp
    rw [← hfix, winSet_add_one, mem_winStep_iff]
    refine ⟨encHist_mem_allPos h.1, Or.inr ⟨h.1.length, (isMapInto_encHist h.1).1,
      Or.inl ⟨h.2, fun z hz ↦ ?_⟩⟩⟩
    rcases mem_moveSet_iff.mp hz with ⟨n, rfl⟩ | ⟨n, α, hα, rfl⟩
    · have h1 := hall ⟨n, none⟩
      rwa [encHist_append_singleton, encMoveAt_even_none h.2] at h1
    · have h1 := hall ⟨n, some (Ordinal.ToType.mk ⟨α, hα⟩)⟩
      rw [encHist_append_singleton, encMoveAt_even_some h.2] at h1
      simpa using h1
  let σM : PlayerOneStrategy (MartinMove μ.ToType) := fun h ↦
    if hp : encHist h.1 ∉ winSet T μ αStar then (hexStep h hp).choose else ⟨0, none⟩
  refine ⟨σM, fun P hP ↦ ?_⟩
  have hinv : ∀ n : ℕ, encHist (seqPrefix P n) ∉ winSet T μ αStar := by
    intro n
    induction n with
    | zero =>
      have hz : encHist (seqPrefix P 0) = ∅ := by
        rw [List.eq_nil_of_length_eq_zero (length_seqPrefix P 0), encHist_nil]
      rwa [hz]
    | succ n ih =>
      rw [seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hev : Even (seqPrefix P (2 * k)).length := by simp
        let h : EvenHistory (MartinMove μ.ToType) := ⟨seqPrefix P (2 * k), hev⟩
        have hP2k : P (2 * k) = σM h := hP k
        rw [hP2k]
        dsimp only [σM]
        split_ifs with h'
        · exact (ih h').elim
        · exact (hexStep h h').choose_spec
      · intro hmem
        apply ih
        rw [← hfix, winSet_add_one, mem_winStep_iff]
        have hodd : Odd (seqPrefix P (2 * k + 1)).length := by simp
        refine ⟨encHist_mem_allPos _, Or.inr ⟨(seqPrefix P (2 * k + 1)).length,
          (isMapInto_encHist _).1, Or.inr ⟨hodd, (P (2 * k + 1)).nat, ?_⟩⟩⟩
        rw [encHist_append_singleton, encMoveAt_odd hodd] at hmem
        exact hmem
  rw [mem_martinGameSet_iff_forall_not_mem_badPos]
  intro m hm
  exact hinv m (winSet_mono T μ zero_le (winSet_zero T μ ▸ hm))

private lemma winningTwo_of_empty_mem_winSet (T : tree ℕ) (μ αStar : Ordinal.{u})
    (h0 : (∅ : ZFSet.{u}) ∈ winSet T μ αStar) :
    IsWinningTwo (martinGameSet T μ.ToType) (canonStratTwo T μ) := by
  intro P hP hwin
  have hP_notBad : ∀ m : ℕ, encHist (seqPrefix P m) ∉ BadPos T μ :=
    (mem_martinGameSet_iff_forall_not_mem_badPos T μ P).mp hwin
  have hno : ∀ (γ : Ordinal.{u}) (k : ℕ),
      encHist (seqPrefix P (2 * k)) ∈ winSet T μ γ → False := by
    intro γ
    induction γ using Ordinal.limitRecOn with
    | zero =>
      intro k hk
      rw [winSet_zero] at hk
      exact hP_notBad (2 * k) hk
    | add_one γ ih =>
      intro k hk
      by_cases hγ : encHist (seqPrefix P (2 * k)) ∈ winSet T μ γ
      · exact ih k hγ
      · rw [winSet_add_one, mem_winStep_iff] at hk
        rcases hk.2 with hmem | ⟨m, hfn, ⟨_, hall⟩ | ⟨hodd, _, _⟩⟩
        · exact hγ hmem
        · have hmEq : m = 2 * k := by
            have h1 := isFn_zfNat_unique hfn (isMapInto_encHist (seqPrefix P (2 * k))).1
            simpa using h1
          subst hmEq
          have hp_odd_mem : encHist (seqPrefix P (2 * k + 1)) ∈ winSet T μ γ := by
            rw [seqPrefix_succ, encHist_append_singleton, length_seqPrefix]
            exact hall _ (encMoveAt_mem_moveSet (2 * k) (P (2 * k)))
          obtain ⟨δ, hδ1, hδ0⟩ := exists_min_stage_succ hp_odd_mem (hP_notBad (2 * k + 1))
          have hδ_lt : δ < γ := by
            by_contra hge
            exact hδ0 (winSet_mono T μ (not_lt.mp hge) hp_odd_mem)
          rw [winSet_add_one, mem_winStep_iff] at hδ1
          rcases hδ1.2 with hmem | ⟨m', hfn', ⟨hev', _⟩ | ⟨_, n0, hn0⟩⟩
          · exact hδ0 hmem
          · have hm' : m' = 2 * k + 1 := by
              have h1 := isFn_zfNat_unique hfn' (isMapInto_encHist (seqPrefix P (2 * k + 1))).1
              simpa using h1
            subst hm'
            exact (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩) hev'
          · have hm' : m' = 2 * k + 1 := by
              have h1 := isFn_zfNat_unique hfn' (isMapInto_encHist (seqPrefix P (2 * k + 1))).1
              simpa using h1
            subst hm'
            classical
            let Q : ℕ → Prop := fun n ↦
              insert (pair (zfNat.{u} (2 * k + 1)) (pair (zfNat.{u} n) (pair (zfNat.{u} 0) ∅)))
                (encHist (seqPrefix P (2 * k + 1))) ∈ winSet T μ δ
            have hQex : ∃ n, Q n := ⟨n0, hn0⟩
            let nBest : ℕ := Nat.find hQex
            have hstepRank : HasStepRank T μ (encHist (seqPrefix P (2 * k + 1))) (2 * k + 1)
                nBest :=
              ⟨δ, winSet_add_one T μ δ ▸ mem_winStep_iff.mpr
                ⟨encHist_mem_allPos _, Or.inr ⟨2 * k + 1,
                  by simpa using (isMapInto_encHist (seqPrefix P (2 * k + 1))).1,
                  Or.inr ⟨⟨k, rfl⟩, n0, hn0⟩⟩⟩,
               hδ0, Nat.find_spec hQex, fun n' hn' ↦ Nat.find_min hQex hn'⟩
            have hbestEq : bestNat T μ (encHist (seqPrefix P (2 * k + 1))) (2 * k + 1) = nBest :=
              bestNat_eq_of_hasStepRank hstepRank
            have hnext : encHist (seqPrefix P (2 * (k + 1))) ∈ winSet T μ δ := by
              have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
              rw [h2k2, seqPrefix_succ, encHist_append_singleton, length_seqPrefix]
              have hP2k1 : P (2 * k + 1) =
                  ⟨bestNat T μ (encHist (seqPrefix P (2 * k + 1))) (2 * k + 1), none⟩ := by
                simpa [canonStratTwo] using hP k
              rw [hP2k1, encMoveAt_odd ⟨k, rfl⟩, hbestEq]
              exact Nat.find_spec hQex
            exact ih (k + 1) (winSet_mono T μ hδ_lt.le hnext)
        · have hmEq : m = 2 * k := by
            have h1 := isFn_zfNat_unique hfn (isMapInto_encHist (seqPrefix P (2 * k))).1
            simpa using h1
          subst hmEq
          exact (Nat.not_even_iff_odd.mpr hodd) ⟨k, by omega⟩
    | limit o ho ih =>
      intro k hk
      rw [winSet_limit T μ ho, mem_sep] at hk
      obtain ⟨_, β, hβo, hpβ⟩ := hk
      exact ih β hβo k hpβ
  have hz : encHist (seqPrefix P (2 * 0)) = ∅ := by
    rw [Nat.mul_zero, List.eq_nil_of_length_eq_zero (length_seqPrefix P 0), encHist_nil]
  exact hno αStar 0 (hz.symm ▸ h0)

private lemma isOrderIndiscernible_canonStratTwo (T : tree ℕ) (μ : Ordinal.{u})
    (H : Set μ.ToType)
    (hH_ind : ∀ {m n : ℕ} (ps : Fin m → relConstructibleReal.{u} (treeReal.{u} T))
      (_hps : ∀ k, (ps k).1 ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∨ (ps k).1 = μ.toZFSet)
      (φ : Language.set.BoundedFormula Empty (m + n)) (α β : Fin n → μ.ToType),
      StrictMono α → StrictMono β → (∀ r, α r ∈ H) → (∀ r, β r ∈ H) →
      (φ.Realize Empty.elim
        (Fin.append ps (fun r ↦ ⟨(Ordinal.ToType.toOrd (α r)).1.toZFSet,
          toZFSet_mem_relConstructibleClass _ _⟩)) ↔
       φ.Realize Empty.elim
        (Fin.append ps (fun r ↦ ⟨(Ordinal.ToType.toOrd (β r)).1.toZFSet,
          toZFSet_mem_relConstructibleClass _ _⟩)))) :
    IsOrderIndiscernible (canonStratTwo T μ) H := by
  classical
  let a := baireRealToZFSet.{u} (treeReal.{u} T)
  have hL : (LClass a).IsInnerModel := isInnerModel_relConstructibleClass _
  have hrc := hL.isRudimentaryClosed
  let GL : LClass a := ⟨gameCodeSet.{u} T, gameCodeSet_mem_LClass T⟩
  let μL : LClass a := ⟨μ.toZFSet, hL.toZFSet_mem μ⟩
  let wL : LClass a := ⟨ZFSet.omega, hrc.omega_mem⟩
  intro m mvA mvB hab
  rcases hab with ⟨hnat, hisSome, haH, hbH, hainj, hord⟩
  let xs : Fin (m + 1) → ℕ := fun i ↦ (mvA i).nat
  let mask : Fin (m + 1) → Bool := fun i ↦ (mvA i).ord.isSome
  let Active := {i : Fin (m + 1) // mask i = true}
  let aVal (i : Active) : μ.ToType := (mvA i.1).ord.get i.2
  let bVal (i : Active) : μ.ToType := (mvB i.1).ord.get ((hisSome i.1).symm.trans i.2)
  have haVal_inj : Injective aVal := by
    intro i j hij
    by_contra hne
    exact hainj i.1 j.1 (aVal i) (aVal j) (fun h ↦ hne (Subtype.ext h))
      (Option.some_get i.2).symm (Option.some_get j.2).symm hij
  let k : ℕ := Fintype.card Active
  have hlt_card (i : Active) :
      (Finset.univ.filter fun j : Active ↦ aVal j < aVal i).card < k := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hi : i ∈ Finset.univ.filter fun j : Active ↦ aVal j < aVal i := by
      rw [heq]; exact Finset.mem_univ i
    exact (lt_irrefl (aVal i)) (Finset.mem_filter.mp hi).2
  let rankA (i : Active) : Fin k :=
    ⟨(Finset.univ.filter fun j : Active ↦ aVal j < aVal i).card, hlt_card i⟩
  have hrankA_mono : ∀ i j : Active, aVal i < aVal j → rankA i < rankA j := by
    intro i j hij
    refine Fin.mk_lt_mk.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩))
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr.trans hij
    · intro heq
      have hi : i ∈ Finset.univ.filter fun r : Active ↦ aVal r < aVal j := by simp [hij]
      rw [← heq] at hi
      exact lt_irrefl (aVal i) (Finset.mem_filter.mp hi).2
  have hrankA_inj : Injective rankA := by
    intro i j hij
    rcases lt_trichotomy (aVal i) (aVal j) with hlt | heq | hgt
    · exact absurd (hij ▸ hrankA_mono i j hlt) (lt_irrefl _)
    · exact haVal_inj heq
    · exact absurd (hij ▸ hrankA_mono j i hgt) (lt_irrefl _)
  have hrankA_bij : Bijective rankA :=
    (Fintype.bijective_iff_injective_and_card rankA).mpr ⟨hrankA_inj, by simp [k]⟩
  let perm : Active ≃ Fin k := Equiv.ofBijective rankA hrankA_bij
  let ta : Fin k → μ.ToType := fun r ↦ aVal (perm.symm r)
  let tb : Fin k → μ.ToType := fun r ↦ bVal (perm.symm r)
  have hta_mono : StrictMono ta := by
    intro r₁ r₂ hr
    rcases lt_trichotomy (ta r₁) (ta r₂) with hlt | heq | hgt
    · exact hlt
    · exact absurd (perm.symm.injective (haVal_inj heq)) hr.ne
    · have h1 : rankA (perm.symm r₂) < rankA (perm.symm r₁) := hrankA_mono _ _ hgt
      have hp1 : rankA (perm.symm r₁) = r₁ := perm.apply_symm_apply r₁
      have hp2 : rankA (perm.symm r₂) = r₂ := perm.apply_symm_apply r₂
      rw [hp1, hp2] at h1
      exact absurd (hr.trans h1) (lt_irrefl _)
  have htb_mono : StrictMono tb := fun r₁ r₂ hr ↦ by
    have h1 : ta r₁ < ta r₂ := hta_mono hr
    have ha1 : (mvA (perm.symm r₁).1).ord = some (ta r₁) :=
      (Option.some_get (perm.symm r₁).2).symm
    have ha2 : (mvA (perm.symm r₂).1).ord = some (ta r₂) :=
      (Option.some_get (perm.symm r₂).2).symm
    have hb1 : (mvB (perm.symm r₁).1).ord = some (tb r₁) :=
      (Option.some_get ((hisSome _).symm.trans (perm.symm r₁).2)).symm
    have hb2 : (mvB (perm.symm r₂).1).ord = some (tb r₂) :=
      (Option.some_get ((hisSome _).symm.trans (perm.symm r₂).2)).symm
    exact (hord _ _ _ _ _ _ ha1 ha2 hb1 hb2).mp h1
  have hta_H (r : Fin k) : ta r ∈ H :=
    haH (perm.symm r).1 (ta r) (Option.some_get (perm.symm r).2).symm
  have htb_H (r : Fin k) : tb r ∈ H :=
    hbH (perm.symm r).1 (tb r) (Option.some_get ((hisSome _).symm.trans (perm.symm r).2)).symm
  let mkMoves (t : Fin k → μ.ToType) : Fin (m + 1) → MartinMove μ.ToType := fun i ↦
    ⟨xs i, if hi : mask i = true then some (t (perm ⟨i, hi⟩)) else none⟩
  have ha_eq : mvA = mkMoves ta := by
    funext i
    apply MartinMove.ext
    · rfl
    · dsimp only [mkMoves, ta]
      split_ifs with hi
      · rw [Equiv.symm_apply_apply]; exact (Option.some_get hi).symm
      · exact Option.eq_none_iff_forall_ne_some.mpr fun α hα ↦ hi (by simp [mask, hα])
  have hb_eq : mvB = mkMoves tb := by
    funext i
    apply MartinMove.ext
    · exact (hnat i).symm
    · dsimp only [mkMoves, tb]
      split_ifs with hi
      · rw [Equiv.symm_apply_apply]
        exact (Option.some_get ((hisSome i).symm.trans hi)).symm
      · exact Option.eq_none_iff_forall_ne_some.mpr fun β hβ ↦
          hi ((hisSome i).trans (by simp [hβ]))
  -- Prove `playRespF` characterizes `natResp (canonStratTwo T μ) m (mkMoves t) = r` for any `t`.
  have hplay_real (r : ℕ) (t : Fin k → μ.ToType) :
      let rL : LClass a := ⟨zfNat.{u} r, zfNat_mem_LClass r⟩
      let ps : Fin 4 → LClass a := ![GL, μL, wL, rL]
      let ts : Fin k → LClass a := fun idx ↦
        ⟨(Ordinal.ToType.toOrd (t idx)).1.toZFSet, hL.toZFSet_mem _⟩
      (playRespF xs mask perm).Realize Empty.elim (Fin.append ps ts) ↔
        natResp (canonStratTwo T μ) m (mkMoves t) = r := by
    intro rL ps ts
    have hcompSnoc {n : ℕ} (v : Fin n → LClass a) (x : LClass a) :
        Subtype.val ∘ Fin.snoc v x = Fin.snoc (Subtype.val ∘ v) x.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    let P : ℕ → MartinMove μ.ToType := playAgainstTwo (canonStratTwo T μ) (extendMoves (mkMoves t))
    have hP_mem (n : ℕ) : encHist (seqPrefix P n) ∈ LClass a :=
      hL.isTransitiveClass.mem_of_mem (allPos_mem_of_isInnerModel hL μ) (encHist_mem_allPos _)
    have hextOdd (j : ℕ) (hj : j ≤ m) (φEven : Language.set.BoundedFormula Empty (4 + k + 1))
        (hφ : ∀ qL : LClass a,
          φEven.Realize Empty.elim (Fin.snoc (Fin.append ps ts) qL) ↔
            qL.1 = encHist (seqPrefix P (2 * j)))
        (qL : LClass a) :
        (extendEvenToOddF xs mask perm j hj φEven).Realize Empty.elim
            (Fin.snoc (Fin.append ps ts) qL) ↔
          qL.1 = encHist (seqPrefix P (2 * j + 1)) := by
      simp only [extendEvenToOddF, realize_ex, realize_inf, realize_applyBF]
      have hP2j : P (2 * j) = mkMoves t ⟨j, Nat.lt_succ_of_le hj⟩ := by
        dsimp only [P]
        rw [playAgainstTwo_two_mul]
        change (if h : j < m + 1 then mkMoves t ⟨j, h⟩ else ⟨0, none⟩) = _
        have hlt : j < m + 1 := Nat.lt_succ_of_le hj
        simp only [hlt, ↓reduceDIte]
      have hstepEq : encHist (seqPrefix P (2 * j + 1)) =
          insert (pair (zfNat.{u} (2 * j))
            (encMoveAt (2 * j) (mkMoves t ⟨j, Nat.lt_succ_of_le hj⟩)))
            (encHist (seqPrefix P (2 * j))) := by
        rw [seqPrefix_succ, encHist_append_singleton, length_seqPrefix, hP2j]
      have hprev (pL : LClass a) :
          (Fin.snoc (Fin.snoc (Fin.append ps ts) qL) pL) ∘
            (fun i : Fin (4 + k + 1) ↦
              if h : i.1 < 4 + k then ⟨i.1, by omega⟩ else ⟨4 + k + 1, by omega⟩) =
            Fin.snoc (Fin.append ps ts) pL := by
        funext i
        dsimp only [Function.comp_apply]
        by_cases hi : i.1 < 4 + k
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨i.1, by omega⟩ : Fin (4 + k + 2)) =
              ((⟨i.1, hi⟩ : Fin (4 + k)).castSucc).castSucc := Fin.ext rfl
          have hi' : i = (⟨i.1, hi⟩ : Fin (4 + k)).castSucc := Fin.ext rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
          conv_rhs => rw [hi']
          rw [Fin.snoc_castSucc]
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨4 + k + 1, by omega⟩ : Fin (4 + k + 2)) = Fin.last (4 + k + 1) :=
            Fin.ext rfl
          have hi' : i = Fin.last (4 + k) := Fin.ext (by rw [Fin.val_last]; omega)
          rw [h1, hi', Fin.snoc_last, Fin.snoc_last]
      split_ifs with hmask
      · let idx : Fin k := perm ⟨⟨j, Nat.lt_succ_of_le hj⟩, hmask⟩
        have henc : encMoveAt (2 * j) (mkMoves t ⟨j, Nat.lt_succ_of_le hj⟩) =
            pair (zfNat.{u} (xs ⟨j, Nat.lt_succ_of_le hj⟩))
              (pair (zfNat.{u} 1) (ts idx).1) := by
          dsimp only [mkMoves]
          simp only [hmask, ↓reduceDIte]
          rw [encMoveAt_even_some ⟨j, by omega⟩]
        have harg (pL : LClass a) :
            (Fin.snoc (Fin.snoc (Fin.append ps ts) qL) pL) ∘
              ![⟨4 + idx.1, by omega⟩, ⟨4 + k + 1, by omega⟩, ⟨4 + k, by omega⟩] =
              ![ts idx, pL, qL] := by
          funext i
          fin_cases i
          · dsimp only [Function.comp_apply]
            rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, Matrix.cons_val_zero,
              Matrix.cons_val_zero,
              show (⟨4 + idx.1, by omega⟩ : Fin (4 + k + 2)) =
                (Fin.natAdd 4 idx).castSucc.castSucc from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
          · dsimp only [Function.comp_apply, Matrix.cons_val_one, Matrix.head_cons]
            rw [show (⟨4 + k + 1, by omega⟩ : Fin (4 + k + 2)) =
              Fin.last (4 + k + 1) from Fin.ext rfl]
            simp [Fin.snoc_last]
          · dsimp only [Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons]
            rw [show (⟨4 + k, by omega⟩ : Fin (4 + k + 2)) =
              (Fin.last (4 + k)).castSucc from Fin.ext rfl]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
        constructor
        · rintro ⟨pL, hp, hst⟩
          rw [hprev pL, hφ pL] at hp
          rw [realize_applyBF, harg pL, realize_isStepEvenToOddSomeF_LClass] at hst
          rw [hst, hp, hstepEq, henc]
        · intro hq
          refine ⟨⟨encHist (seqPrefix P (2 * j)), hP_mem (2 * j)⟩, ?_, ?_⟩
          · rw [hprev, hφ]
          · rw [realize_applyBF, harg, realize_isStepEvenToOddSomeF_LClass]
            rw [hq, hstepEq, henc]
      · have henc : encMoveAt (2 * j) (mkMoves t ⟨j, Nat.lt_succ_of_le hj⟩) =
            pair (zfNat.{u} (xs ⟨j, Nat.lt_succ_of_le hj⟩)) (pair (zfNat.{u} 0) ∅) := by
          dsimp only [mkMoves]
          split_ifs
          exact encMoveAt_even_none ⟨j, by omega⟩ _
        have harg (pL : LClass a) :
            (Fin.snoc (Fin.snoc (Fin.append ps ts) qL) pL) ∘
              ![⟨4 + k + 1, by omega⟩, ⟨4 + k, by omega⟩] = ![pL, qL] := by
          funext i
          fin_cases i
          · dsimp only [Function.comp_apply, Matrix.cons_val_zero]
            rw [show (⟨4 + k + 1, by omega⟩ : Fin (4 + k + 2)) =
              Fin.last (4 + k + 1) from Fin.ext rfl]
            simp [Fin.snoc_last]
          · dsimp only [Function.comp_apply, Matrix.cons_val_one, Matrix.head_cons]
            rw [show (⟨4 + k, by omega⟩ : Fin (4 + k + 2)) =
              (Fin.last (4 + k)).castSucc from Fin.ext rfl]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
        constructor
        · rintro ⟨pL, hp, hst⟩
          rw [hprev pL, hφ pL] at hp
          rw [realize_applyBF, harg pL, realize_isStepEvenToOddNoneF_LClass] at hst
          rw [hst, hp, hstepEq, henc]
        · intro hq
          refine ⟨⟨encHist (seqPrefix P (2 * j)), hP_mem (2 * j)⟩, ?_, ?_⟩
          · rw [hprev, hφ]
          · rw [realize_applyBF, harg, realize_isStepEvenToOddNoneF_LClass]
            rw [hq, hstepEq, henc]
    have hextEven (j : ℕ) (φOdd : Language.set.BoundedFormula Empty (4 + k + 1))
        (hφ : ∀ qL : LClass a,
          φOdd.Realize Empty.elim (Fin.snoc (Fin.append ps ts) qL) ↔
            qL.1 = encHist (seqPrefix P (2 * j + 1)))
        (qL : LClass a) :
        (extendOddToEvenF j φOdd).Realize Empty.elim (Fin.snoc (Fin.append ps ts) qL) ↔
          qL.1 = encHist (seqPrefix P (2 * (j + 1))) := by
      simp only [extendOddToEvenF, realize_ex, realize_inf, realize_applyBF]
      have hstepEq : encHist (seqPrefix P (2 * (j + 1))) =
          insert (pair (zfNat.{u} (2 * j + 1))
            (pair (zfNat.{u} (bestNat T μ (encHist (seqPrefix P (2 * j + 1))) (2 * j + 1)))
              (pair (zfNat.{u} 0) ∅)))
            (encHist (seqPrefix P (2 * j + 1))) := by
        have h2j2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [h2j2, seqPrefix_succ, encHist_append_singleton, length_seqPrefix]
        have hP2j1 : P (2 * j + 1) =
            ⟨bestNat T μ (encHist (seqPrefix P (2 * j + 1))) (2 * j + 1), none⟩ := by
          dsimp only [P]
          rw [playAgainstTwo_two_mul_add_one]
          simp [canonStratTwo]
        rw [hP2j1, encMoveAt_odd ⟨j, rfl⟩]
      have hprev (pL : LClass a) :
          (Fin.snoc (Fin.snoc (Fin.append ps ts) qL) pL) ∘
            (fun i : Fin (4 + k + 1) ↦
              if h : i.1 < 4 + k then ⟨i.1, by omega⟩ else ⟨4 + k + 1, by omega⟩) =
            Fin.snoc (Fin.append ps ts) pL := by
        funext i
        dsimp only [Function.comp_apply]
        by_cases hi : i.1 < 4 + k
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨i.1, by omega⟩ : Fin (4 + k + 2)) =
              ((⟨i.1, hi⟩ : Fin (4 + k)).castSucc).castSucc := Fin.ext rfl
          have hi' : i = (⟨i.1, hi⟩ : Fin (4 + k)).castSucc := Fin.ext rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
          conv_rhs => rw [hi']
          rw [Fin.snoc_castSucc]
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨4 + k + 1, by omega⟩ : Fin (4 + k + 2)) = Fin.last (4 + k + 1) :=
            Fin.ext rfl
          have hi' : i = Fin.last (4 + k) := Fin.ext (by rw [Fin.val_last]; omega)
          rw [h1, hi', Fin.snoc_last, Fin.snoc_last]
      have harg (pL : LClass a) :
          (Fin.snoc (Fin.snoc (Fin.append ps ts) qL) pL) ∘
            ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
              ⟨4 + k + 1, by omega⟩, ⟨4 + k, by omega⟩] = ![GL, μL, wL, pL, qL] := by
        funext i
        fin_cases i
        · dsimp only [Function.comp_apply, Matrix.cons_val_zero]
          rw [show (⟨0, by omega⟩ : Fin (4 + k + 2)) =
            (Fin.castAdd k (0 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
          simp [Fin.snoc_castSucc, Fin.append_left, ps]
        · dsimp only [Function.comp_apply, Matrix.cons_val_one, Matrix.head_cons]
          rw [show (⟨1, by omega⟩ : Fin (4 + k + 2)) =
            (Fin.castAdd k (1 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
          simp [Fin.snoc_castSucc, Fin.append_left, ps]
        · dsimp only [Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [show (⟨2, by omega⟩ : Fin (4 + k + 2)) =
            (Fin.castAdd k (2 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
          simp [Fin.snoc_castSucc, Fin.append_left, ps]
        · dsimp only [Function.comp_apply, Matrix.cons_val_three, Matrix.tail_cons,
            Matrix.head_cons]
          rw [show (⟨4 + k + 1, by omega⟩ : Fin (4 + k + 2)) =
            Fin.last (4 + k + 1) from Fin.ext rfl]
          simp [Fin.snoc_last]
        · dsimp only [Function.comp_apply, Matrix.cons_val_four, Matrix.tail_cons,
            Matrix.head_cons]
          rw [show (⟨4 + k, by omega⟩ : Fin (4 + k + 2)) =
            (Fin.last (4 + k)).castSucc from Fin.ext rfl]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
      constructor
      · rintro ⟨pL, hp, hst⟩
        rw [hprev pL, hφ pL] at hp
        rw [harg pL, realize_isStepOddToEvenF_LClass T μ (2 * j + 1) pL qL] at hst
        rw [hst, hp, hstepEq]
      · intro hq
        refine ⟨⟨encHist (seqPrefix P (2 * j + 1)), hP_mem (2 * j + 1)⟩, ?_, ?_⟩
        · rw [hprev, hφ]
        · rw [harg, realize_isStepOddToEvenF_LClass T μ (2 * j + 1)]
          rw [hq, hstepEq]
    have heven : ∀ (j : ℕ) (hj : j ≤ m) (qL : LClass a),
        (isEvenPosF xs mask perm j hj).Realize Empty.elim (Fin.snoc (Fin.append ps ts) qL) ↔
          qL.1 = encHist (seqPrefix P (2 * j)) := by
      intro j
      induction j with
      | zero =>
        intro _ qL
        dsimp only [isEvenPosF]
        have hsub := (isDelta0_isEmptyF (α := Empty) (lastVar (4 + k))).realize_subtype_iff
          hL.isTransitiveClass Empty.elim (Fin.snoc (Fin.append ps ts) qL)
        have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim :=
          funext fun x ↦ x.elim
        rw [hc] at hsub
        rw [← hsub, realize_isEmptyF_zfSet, hcompSnoc, realize_lastVar, Nat.mul_zero,
          List.eq_nil_of_length_eq_zero (length_seqPrefix P 0), encHist_nil]
      | succ j ih =>
        intro hj qL
        exact hextEven j _ (hextOdd j (Nat.le_of_succ_le hj) _ (ih (Nat.le_of_succ_le hj))) qL
    have hoddM : ∀ qL : LClass a,
        (extendEvenToOddF xs mask perm m le_rfl (isEvenPosF xs mask perm m le_rfl)).Realize
          Empty.elim (Fin.snoc (Fin.append ps ts) qL) ↔
          qL.1 = encHist (seqPrefix P (2 * m + 1)) :=
      hextOdd m le_rfl _ (heven m le_rfl)
    have hnatResp_eq : natResp (canonStratTwo T μ) m (mkMoves t) =
        bestNat T μ (encHist (seqPrefix P (2 * m + 1))) (2 * m + 1) := by
      change (P (2 * m + 1)).nat = _
      dsimp only [P]
      rw [playAgainstTwo_two_mul_add_one]
      simp [canonStratTwo]
    rw [hnatResp_eq]
    simp only [playRespF, realize_ex, realize_inf, realize_applyBF]
    have hΔ0_m (pL mL : LClass a) :
        (isNatConstF (2 * m + 1) (lastVar (4 + k + 1))).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.append ps ts) pL) mL) ↔ mL.1 = zfNat.{u} (2 * m + 1) := by
      have hsub := (isDelta0_isNatConstF (α := Empty) (2 * m + 1)
        (lastVar (4 + k + 1))).realize_subtype_iff hL.isTransitiveClass Empty.elim
          (Fin.snoc (Fin.snoc (Fin.append ps ts) pL) mL)
      have hc : Subtype.val ∘ (Empty.elim : Empty → LClass a) = Empty.elim :=
        funext fun x ↦ x.elim
      rw [hc] at hsub
      rw [← hsub, realize_isNatConstF_zfSet, hcompSnoc, realize_lastVar]
    have hcast (pL mL : LClass a) :
        (Fin.snoc (Fin.snoc (Fin.append ps ts) pL) mL) ∘
          (fun i : Fin (4 + k + 1) ↦ i.castSucc) = Fin.snoc (Fin.append ps ts) pL := by
      funext i; simp [Fin.snoc_castSucc]
    have harg6 (pL mL : LClass a) :
        (Fin.snoc (Fin.snoc (Fin.append ps ts) pL) mL) ∘
          ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
            ⟨4 + k, by omega⟩, ⟨4 + k + 1, by omega⟩, ⟨3, by omega⟩] =
          ![GL, μL, wL, pL, mL, rL] := by
      funext i
      fin_cases i
      · dsimp only [Function.comp_apply, Matrix.cons_val_zero]
        rw [show (⟨0, by omega⟩ : Fin (4 + k + 2)) =
          (Fin.castAdd k (0 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
        simp [Fin.snoc_castSucc, Fin.append_left, ps]
      · dsimp only [Function.comp_apply, Matrix.cons_val_one, Matrix.head_cons]
        rw [show (⟨1, by omega⟩ : Fin (4 + k + 2)) =
          (Fin.castAdd k (1 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
        simp [Fin.snoc_castSucc, Fin.append_left, ps]
      · dsimp only [Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [show (⟨2, by omega⟩ : Fin (4 + k + 2)) =
          (Fin.castAdd k (2 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
        simp [Fin.snoc_castSucc, Fin.append_left, ps]
      · dsimp only [Function.comp_apply, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        rw [show (⟨4 + k, by omega⟩ : Fin (4 + k + 2)) =
          (Fin.last (4 + k)).castSucc from Fin.ext rfl]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      · dsimp only [Function.comp_apply, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
        rw [show (⟨4 + k + 1, by omega⟩ : Fin (4 + k + 2)) =
          Fin.last (4 + k + 1) from Fin.ext rfl]
        simp [Fin.snoc_last]
      · dsimp only [Function.comp_apply, Matrix.cons_val_fin_one, Matrix.tail_cons,
          Matrix.head_cons]
        rw [show (⟨3, by omega⟩ : Fin (4 + k + 2)) =
          (Fin.castAdd k (3 : Fin 4)).castSucc.castSucc from Fin.ext rfl]
        simp [Fin.snoc_castSucc, Fin.append_left, ps]
    constructor
    · rintro ⟨pL, mL, ⟨hp, hm⟩, hbest⟩
      rw [hcast pL mL, hoddM pL] at hp
      have hmEq : mL.1 = zfNat.{u} (2 * m + 1) := (hΔ0_m pL mL).mp hm
      have hmL : mL = ⟨zfNat.{u} (2 * m + 1), zfNat_mem_LClass (2 * m + 1)⟩ := Subtype.ext hmEq
      rw [harg6 pL mL, hmL, realize_isBestNatCoreF_LClass T μ pL (2 * m + 1) r] at hbest
      rwa [← hp]
    · intro hbest
      refine ⟨⟨encHist (seqPrefix P (2 * m + 1)), hP_mem (2 * m + 1)⟩,
        ⟨zfNat.{u} (2 * m + 1), zfNat_mem_LClass (2 * m + 1)⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hcast, hoddM]
      · exact (hΔ0_m _ _).mpr rfl
      · rw [harg6, realize_isBestNatCoreF_LClass T μ _ (2 * m + 1) r]
        exact hbest
  -- Apply Silver indiscernibility to `ta` and `tb` with `r := natResp (canonStratTwo T μ) m mvA`!
  let r : ℕ := natResp (canonStratTwo T μ) m (mkMoves ta)
  let rL : LClass a := ⟨zfNat.{u} r, zfNat_mem_LClass r⟩
  let ps : Fin 4 → relConstructibleReal.{u} (treeReal.{u} T) := ![GL, μL, wL, rL]
  have hps : ∀ i : Fin 4,
      (ps i).1 ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∨ (ps i).1 = μ.toZFSet := by
    intro i
    fin_cases i
    · exact Or.inl (gameCodeSet_subset_vonNeumann_omega0 T)
    · exact Or.inr rfl
    · refine Or.inl fun z hz ↦ ?_
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hz
      exact zfNat_mem_vonNeumann_omega0 n
    · refine Or.inl fun z hz ↦ ?_
      exact isTransitive_vonNeumann _ _ (zfNat_mem_vonNeumann_omega0 r) hz
  have hiff := hH_ind ps hps (playRespF xs mask perm) ta tb hta_mono htb_mono hta_H htb_H
  have ha_holds : (playRespF xs mask perm).Realize Empty.elim
      (Fin.append ps (fun idx ↦ ⟨(Ordinal.ToType.toOrd (ta idx)).1.toZFSet,
        toZFSet_mem_relConstructibleClass _ _⟩)) :=
    (hplay_real r ta).mpr rfl
  have hb_holds : natResp (canonStratTwo T μ) m (mkMoves tb) = r :=
    (hplay_real r tb).mp (hiff.mp ha_holds)
  rw [ha_eq, hb_eq, hb_holds]

/-- **Martin's Analytic Determinacy from Real Sharps**: if `HasRealSharp x` holds for every Baire
real `x : ℕ → ℕ`, then every $\boldsymbol{\Sigma}^1_1$ subset of `ℕ → ℕ` is determined. -/
theorem isDetermined_isProjectiveSigma_one_of_forall_hasRealSharp_core.{v}
    (hsharp : ∀ x : ℕ → ℕ, HasRealSharp.{v} x) {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma 1 A) :
    IsDetermined A := by
  have hPi : ∀ B : Set (ℕ → ℕ), IsProjectivePi 1 B → IsDetermined B := by
    intro B hB
    have hBc : IsProjectiveSigma 1 Bᶜ := hB
    obtain ⟨T, hT⟩ := exists_tree_compl_eq_setOf_isWellFounded_fiberTree hBc
    rw [compl_compl] at hT
    rw [hT]
    obtain ⟨μ, H, hH_card, hH_ind⟩ :=
      exists_sharp_indiscernibles.{v} (treeReal.{v} T) (hsharp (treeReal.{v} T))
    obtain ⟨αStar, hαStar_fix, _⟩ := exists_winSet_stabilize T μ
    by_cases h0 : (∅ : ZFSet.{v}) ∈ winSet T μ αStar
    · have hτM := winningTwo_of_empty_mem_winSet T μ αStar h0
      have hind := isOrderIndiscernible_canonStratTwo T μ H hH_ind
      exact Or.inr (exists_isWinningTwo_fiberTree_of_indiscernible hτM hH_card hind)
    · obtain ⟨σM, hσM⟩ := winningOne_of_empty_notMem_winSet T μ αStar hαStar_fix h0
      exact Or.inl (exists_isWinningOne_fiberTree_of_martinGame hσM)
  exact (forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma 1).mp hPi A hA

end SharpBranch

end Descriptive

end
