module

public import PaperLib.SetTheory.FineStructureDeterminacy.SharpEmbeddings

/-!
# Gaifman–Kunen Factorization of Sharp Embeddings

Factors an $\mathcal{L}_{\in, P}$-elementary self-embedding of $(L[x], \in, x)$ through the
Skolem hull $H_1 = \{e_0(f)(\kappa) \mid f \in L[x],\, \mathrm{dom}(f) = \kappa\}$ to obtain a
generator $\mathcal{L}_{\in}$-elementary self-embedding $i : L[x] \to L[x]$ with critical point
$\kappa > \omega$, cardinal bound $|i(\delta)| \le (|\delta| + 1)^{|\kappa|}$, and fixed-point
criterion at cofinality $> |\kappa|$.

## Main declarations
* `Descriptive.kunenHull`, `Descriptive.isElemSubmodel_kunenHull`.
* `Descriptive.hasRealSharp_factorization`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal Cardinal
open ZFSet ZFClass

namespace Descriptive

section GaifmanKunen

variable {a : ZFSet.{u}}

/-- The Skolem hull `{ e0(f)(κ) | f ∈ L[a], IsFn f κ }` inside `L[a]`. -/
def kunenHull (e0 : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ : Ordinal.{u}) :
    ZFClass.{u} :=
  {y : ZFSet.{u} | ∃ f : LClass a, IsFn f.1 κ.toZFSet ∧ pair κ.toZFSet y ∈ (e0 f).1}

private lemma mem_LClass_of_mem_kunenHull
    {e0 : Language.set.ElementaryEmbedding (LClass a) (LClass a)} {κ : Ordinal.{u}}
    {y : ZFSet.{u}} (hy : y ∈ kunenHull e0 κ) : y ∈ LClass a := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  obtain ⟨f, _, hpair⟩ := hy
  have hp := hL.isTransitiveClass.mem_of_mem (e0 f).2 hpair
  have h2 := hL.isTransitiveClass.mem_of_mem hp
    (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))
  exact hL.isTransitiveClass.mem_of_mem h2 (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))

private lemma fin_snoc_append {α : Type*} {m k : ℕ}
    (xs : Fin m → α) (us : Fin k → α) (u : α) :
    Fin.snoc (Fin.append xs us) u = Fin.append xs (Fin.snoc us u) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (m.add k) = Fin.natAdd m (Fin.last k) := Fin.ext rfl
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · rw [Fin.append_left]
      have hcast : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := Fin.ext rfl
      rw [hcast, Fin.append_left]
    · rw [Fin.append_right]
      have hcast : (Fin.natAdd m b).castSucc = Fin.natAdd m b.castSucc := Fin.ext rfl
      rw [hcast, Fin.append_right, Fin.snoc_castSucc]

/-- Peel `k` function-application variables from `ψ : BoundedFormula α (k + m)` using
`fs : Fin k → Term (α ⊕ Fin m)` at argument term `tξ : Term (α ⊕ Fin m)`. -/
private def peelAppsEx {α : Type*} {m : ℕ} (tξ : Language.set.Term (α ⊕ Fin m)) :
    (k : ℕ) → (Fin k → Language.set.Term (α ⊕ Fin m)) →
    Language.set.BoundedFormula α (m + k) → Language.set.BoundedFormula α m
  | 0, _, ψ => ψ
  | k + 1, fs, ψ =>
    let tξ' : Language.set.Term (α ⊕ Fin (m + k + 1)) :=
      reindexTerm (fun i ↦ Fin.castAdd (k + 1) i) id tξ
    let tf' : Language.set.Term (α ⊕ Fin (m + k + 1)) :=
      reindexTerm (fun i ↦ Fin.castAdd (k + 1) i) id (fs (Fin.last k))
    peelAppsEx tξ k (fun i ↦ fs i.castSucc)
      ((isPairMemF tξ' (lastVar (m + k)) tf' ⊓ ψ).ex)

private lemma realize_peelAppsEx {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {α : Type*} {m : ℕ} (tξ : Language.set.Term (α ⊕ Fin m))
    (k : ℕ) (fs : Fin k → Language.set.Term (α ⊕ Fin m))
    (ψ : Language.set.BoundedFormula α (m + k)) (v : α → M) (xs : Fin m → M) :
    (peelAppsEx tξ k fs ψ).Realize v xs ↔
      ∃ us : Fin k → M,
        (∀ i : Fin k, pair (tξ.realize (Sum.elim v xs)).1 (us i).1 ∈
          ((fs i).realize (Sum.elim v xs)).1) ∧
        ψ.Realize v (Fin.append xs us) := by
  induction k with
  | zero =>
    simp only [peelAppsEx]
    refine ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩, fun ⟨w, _, h⟩ ↦ ?_⟩
    · convert h using 1; funext i; exact Fin.append_left xs Fin.elim0 i
    · convert h using 1; funext i; exact (Fin.append_left xs w i).symm
  | succ k ih =>
    simp only [peelAppsEx, ih]
    constructor
    · rintro ⟨us, hus, hstep⟩
      simp only [realize_ex, realize_inf] at hstep
      obtain ⟨u, hpair, hψ⟩ := hstep
      have hΔ0 := isDelta0_isPairMemF
        (reindexTerm (fun i ↦ Fin.castAdd (k + 1) i) id tξ)
        (lastVar (α := α) (m + k))
        (reindexTerm (fun i ↦ Fin.castAdd (k + 1) i) id (fs (Fin.last k)))
      rw [← hΔ0.realize_subtype_iff hM, realize_isPairMemF_zfSet] at hpair
      have hsnoc_append := fin_snoc_append xs us u
      refine ⟨Fin.snoc us u, fun i ↦ ?_, hsnoc_append ▸ hψ⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        have hcomp : (Subtype.val ∘ Fin.snoc (Fin.append xs us) u) ∘
            (fun j ↦ Fin.castAdd (k + 1) j) = Subtype.val ∘ xs := by
          funext j
          simp only [Function.comp_apply]
          rw [show Fin.castAdd (k + 1) j = (Fin.castAdd k j).castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.append_left]
        have htr : ∀ t : Language.set.Term (α ⊕ Fin m),
            (reindexTerm (fun j ↦ Fin.castAdd (k + 1) j) id t).realize
              (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ Fin.snoc (Fin.append xs us) u)) =
            (t.realize (Sum.elim v xs)).1 := by
          intro t
          rw [realize_reindexTerm, hcomp]
          cases t with
          | var z => cases z <;> rfl
          | func fn _ => exact Empty.elim fn
        rw [htr tξ, htr (fs (Fin.last k))] at hpair
        simpa [realize_lastVar] using hpair
      · simp only [Fin.snoc_castSucc]; exact hus j
    · rintro ⟨us, hus, hψ⟩
      refine ⟨fun j ↦ us j.castSucc, fun j ↦ hus j.castSucc, ?_⟩
      simp only [realize_ex, realize_inf]
      refine ⟨us (Fin.last k), ?_, ?_⟩
      · have hΔ0 := isDelta0_isPairMemF
          (reindexTerm (fun i ↦ Fin.castAdd (k + 1) i) id tξ)
          (lastVar (α := α) (m + k))
          (reindexTerm (fun i ↦ Fin.castAdd (k + 1) i) id (fs (Fin.last k)))
        rw [← hΔ0.realize_subtype_iff hM, realize_isPairMemF_zfSet]
        have hcomp :
            (Subtype.val ∘ Fin.snoc (Fin.append xs (fun j ↦ us j.castSucc)) (us (Fin.last k))) ∘
              (fun j ↦ Fin.castAdd (k + 1) j) = Subtype.val ∘ xs := by
          funext j
          simp only [Function.comp_apply]
          rw [show Fin.castAdd (k + 1) j = (Fin.castAdd k j).castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.append_left]
        have htr : ∀ t : Language.set.Term (α ⊕ Fin m),
            (reindexTerm (fun j ↦ Fin.castAdd (k + 1) j) id t).realize
              (Sum.elim (Subtype.val ∘ v)
                (Subtype.val ∘
                  Fin.snoc (Fin.append xs (fun j ↦ us j.castSucc)) (us (Fin.last k)))) =
            (t.realize (Sum.elim v xs)).1 := by
          intro t
          rw [realize_reindexTerm, hcomp]
          cases t with
          | var z => cases z <;> rfl
          | func fn _ => exact Empty.elim fn
        rw [htr tξ, htr (fs (Fin.last k))]
        simpa [realize_lastVar] using hus (Fin.last k)
      · have hsnoc_us : Fin.snoc (fun j : Fin k ↦ us j.castSucc) (us (Fin.last k)) = us := by
          funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
        rw [fin_snoc_append, hsnoc_us]
        exact hψ

/-- The Skolem hull `kunenHull e0 κ` is an $\mathcal{L}_{\in}$-elementary submodel of `LClass a`
whenever `a ∈ LClass a` and `κ < embOrd e0 κ`. -/
lemma isElemSubmodel_kunenHull (haL : a ∈ LClass a)
    {e0 : Language.set.ElementaryEmbedding (LClass a) (LClass a)} {κ : Ordinal.{u}}
    (hcrit : κ < embOrd e0 κ) :
    IsElemSubmodel (kunenHull e0 κ) (LClass a) := by
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have hsub : kunenHull e0 κ ⊆ LClass a := fun _ hy ↦ mem_LClass_of_mem_kunenHull hy
  refine isElemSubmodel_of_tarskiVaught hsub fun {n} φ xs hex ↦ ?_
  choose fs hfs_fn hfs_pair using fun i : Fin n ↦ (xs i).2
  -- Build a single formula `φEval : BoundedFormula (LClass a) 2` (0 := ξ, 1 := y)
  -- asserting `∃ u_0 ... u_{n-1}, (∀ k, pair ξ u_k ∈ fs k) ∧ φ(u_0, ..., u_{n-1}, y)`.
  let σ_eval : Fin (n + 1) → Fin (2 + n) :=
    Fin.snoc (fun i : Fin n ↦ Fin.natAdd 2 i) ⟨1, by omega⟩
  let φEval : Language.set.BoundedFormula (LClass a) 2 :=
    peelAppsEx (Term.var (Sum.inr (⟨0, by omega⟩ : Fin 2))) n
      (fun i ↦ Term.var (Sum.inl (fs i)))
      (reindexBF σ_eval Empty.elim φ)
  have hEval (ξ y : LClass a) :
      φEval.Realize id ![ξ, y] ↔
        ∃ us : Fin n → LClass a,
          (∀ i : Fin n, pair ξ.1 (us i).1 ∈ (fs i).1) ∧
          φ.Realize Empty.elim (Fin.snoc us y) := by
    rw [realize_peelAppsEx hL.isTransitiveClass]
    refine exists_congr fun us ↦ and_congr Iff.rfl ?_
    rw [realize_reindexBF]
    have he0 : (id ∘ Empty.elim : Empty → LClass a) = Empty.elim := funext fun z ↦ z.elim
    have hcomp : Fin.append ![ξ, y] us ∘ σ_eval = Fin.snoc us y := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, σ_eval, Fin.snoc_last]
        have h1 : (⟨1, by omega⟩ : Fin (2 + n)) = Fin.castAdd n ⟨1, by omega⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]; rfl
      · simp [σ_eval, Fin.append_right]
    rw [he0, hcomp]
  -- Build the Skolem function `g ∈ L[a]` on `κ.toZFSet` via Replacement!
  let aL : LClass a := ⟨a, haL⟩
  let wL : LClass a := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
  let emptyL : LClass a := ⟨∅, hL.isRudimentaryClosed.empty_mem⟩
  -- For `ψRep : BoundedFormula (LClass a) 2` (0 := ξ, 1 := p):
  -- ∃ y, pair ξ y = p ∧ ((φEval(ξ, y) ∧ ∀ z, z <_{L[a]} y → ¬ φEval(ξ, z)) ∨
  --   ((¬ ∃ z, φEval(ξ, z)) ∧ y = ∅)).
  let φEval_02 : Language.set.BoundedFormula (LClass a) 3 :=
    reindexBF ![⟨0, by omega⟩, ⟨2, by omega⟩] id φEval
  let φEval_03 : Language.set.BoundedFormula (LClass a) 4 :=
    reindexBF ![⟨0, by omega⟩, ⟨3, by omega⟩] id φEval
  let minBody : Language.set.BoundedFormula (LClass a) 3 :=
    φEval_02 ⊓
    ((relConstructibleLTF (Term.var (Sum.inl aL)) (Term.var (Sum.inl wL))
        (Term.var (Sum.inr ⟨3, by omega⟩)) (Term.var (Sum.inr ⟨2, by omega⟩))).imp
      φEval_03.not).all
  let noWit : Language.set.BoundedFormula (LClass a) 3 :=
    (φEval_03.ex).not ⊓
      (Term.var (Sum.inr (⟨2, by omega⟩ : Fin 3))).bdEqual (Term.var (Sum.inl emptyL))
  let ψRep : Language.set.BoundedFormula (LClass a) 2 :=
    (isPairF (Term.var (Sum.inr ⟨0, by omega⟩)) (Term.var (Sum.inr ⟨2, by omega⟩))
      (Term.var (Sum.inr ⟨1, by omega⟩)) ⊓ (minBody ⊔ noWit)).ex
  have hψRep_real (ξ p : LClass a) :
      ψRep.Realize id ![ξ, p] ↔
        ∃ y : LClass a, p.1 = pair ξ.1 y.1 ∧
          ((φEval.Realize id ![ξ, y] ∧
            ∀ z : LClass a, relConstructibleLT a z.1 y.1 → ¬ φEval.Realize id ![ξ, z]) ∨
           ((¬ ∃ z : LClass a, φEval.Realize id ![ξ, z]) ∧ y.1 = ∅)) := by
    simp only [ψRep, realize_ex, realize_inf, realize_sup, minBody, noWit, realize_all,
      realize_imp, realize_not, realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Subtype.ext_iff, id_eq, emptyL]
    refine exists_congr fun y ↦ ?_
    have hp : (isPairF (Term.var (Sum.inr (⟨0, by omega⟩ : Fin 3)))
        (Term.var (Sum.inr ⟨2, by omega⟩))
        (Term.var (Sum.inr ⟨1, by omega⟩))).Realize id (Fin.snoc ![ξ, p] y) ↔
        p.1 = pair ξ.1 y.1 := by
      rw [← (isDelta0_isPairF _ _ _).realize_subtype_iff hL.isTransitiveClass,
        realize_isPairF_zfSet]
      rfl
    have h02 : φEval_02.Realize id (Fin.snoc ![ξ, p] y) ↔ φEval.Realize id ![ξ, y] := by
      rw [realize_reindexBF]
      refine iff_of_eq (congrArg (φEval.Realize id) ?_)
      funext i; fin_cases i <;> simp
    have h03 (z : LClass a) :
        φEval_03.Realize id (Fin.snoc (Fin.snoc ![ξ, p] y) z) ↔ φEval.Realize id ![ξ, z] := by
      rw [realize_reindexBF]
      refine iff_of_eq (congrArg (φEval.Realize id) ?_)
      funext i; fin_cases i <;> simp
    have hlt (z : LClass a) :
        (relConstructibleLTF (Term.var (Sum.inl aL)) (Term.var (Sum.inl wL))
          (Term.var (Sum.inr ⟨3, by omega⟩)) (Term.var (Sum.inr ⟨2, by omega⟩))).Realize id
            (Fin.snoc (Fin.snoc ![ξ, p] y) z) ↔
        relConstructibleLT a z.1 y.1 := by
      rw [realize_relConstructibleLTF_iff hL _ _ _ _ id _ rfl]
      simp [aL]
    have hy2 : ((Fin.snoc ![ξ, p] y : Fin 3 → LClass a) ⟨2, by omega⟩).1 = y.1 := rfl
    simp only [hp, h02, h03, hlt, hy2]
  have huniq : ∀ ξ : LClass a, ξ.1 ∈ κ.toZFSet → ∃! p : LClass a, ψRep.Realize id ![ξ, p] := by
    intro ξ _
    by_cases hE : ∃ z : LClass a, φEval.Realize id ![ξ, z]
    · let S : Set (LClass a) := {z | φEval.Realize id ![ξ, z]}
      let hwf := wellFounded_relConstructibleLT a
      let y0 := hwf.min S hE
      have hy0 : φEval.Realize id ![ξ, y0] := hwf.min_mem S hE
      have hmin : ∀ z : LClass a, relConstructibleLT a z.1 y0.1 → ¬ φEval.Realize id ![ξ, z] :=
        fun z hlt hz ↦ WellFounded.not_lt_min hwf S hz hlt
      refine ⟨⟨pair ξ.1 y0.1, hL.isRudimentaryClosed.pair_mem ξ.2 y0.2⟩,
        (hψRep_real _ _).mpr ⟨y0, rfl, Or.inl ⟨hy0, hmin⟩⟩, fun p hp ↦ ?_⟩
      obtain ⟨y, hpEq, hyCase⟩ := (hψRep_real _ _).mp hp
      rcases hyCase with ⟨hyφ, hymin⟩ | ⟨hno, _⟩
      · apply Subtype.ext; rw [hpEq]
        rcases relConstructibleLT_trichotomous y.2 y0.2 with hEq | hlt | hgt
        · rw [hEq]
        · exact (hmin y hlt hyφ).elim
        · exact (hymin y0 hgt hy0).elim
      · exact (hno hE).elim
    · refine ⟨⟨pair ξ.1 ∅, hL.isRudimentaryClosed.pair_mem ξ.2 emptyL.2⟩,
        (hψRep_real _ _).mpr ⟨emptyL, rfl, Or.inr ⟨hE, rfl⟩⟩, fun p hp ↦ ?_⟩
      obtain ⟨y, hpEq, hyCase⟩ := (hψRep_real _ _).mp hp
      rcases hyCase with ⟨hyφ, _⟩ | ⟨_, hy0⟩
      · exact (hE ⟨y, hyφ⟩).elim
      · apply Subtype.ext; rw [hpEq, hy0]
  obtain ⟨g, hgL, hgSpec⟩ :=
    (satisfiesReplacement_iff_boundedFormula.mp hL.satisfiesReplacement)
      κ.toZFSet (hL.toZFSet_mem κ) ψRep huniq
  have hgFn : IsFn g κ.toZFSet := by
    refine ⟨fun p hp ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ y1 y2 h1 h2 ↦ ?_⟩
    · obtain ⟨hpL, ξ, hξ, hψ⟩ := (hgSpec p).mp hp
      obtain ⟨y, hpEq, _⟩ := (hψRep_real ξ ⟨p, hpL⟩).mp hψ
      exact ⟨ξ.1, hξ, y.1, hpEq⟩
    · have hξL : ξ ∈ LClass a := hL.isTransitiveClass.mem_of_mem (hL.toZFSet_mem κ) hξ
      obtain ⟨p, hp, _⟩ := huniq ⟨ξ, hξL⟩ hξ
      obtain ⟨y, hpEq, _⟩ := (hψRep_real ⟨ξ, hξL⟩ p).mp hp
      have hpMem : pair ξ y.1 ∈ LClass a := hpEq ▸ p.2
      have hpSub : (⟨pair ξ y.1, hpMem⟩ : LClass a) = p := Subtype.ext hpEq.symm
      exact ⟨y.1, (hgSpec _).mpr ⟨hpMem, ⟨ξ, hξL⟩, hξ, hpSub.symm ▸ hp⟩⟩
    · have hξL : ξ ∈ LClass a := hL.isTransitiveClass.mem_of_mem (hL.toZFSet_mem κ) hξ
      obtain ⟨h1L, ξ1, _, hψ1⟩ := (hgSpec (pair ξ y1)).mp h1
      obtain ⟨h2L, ξ2, _, hψ2⟩ := (hgSpec (pair ξ y2)).mp h2
      obtain ⟨_, hp1, _⟩ := (hψRep_real ξ1 ⟨pair ξ y1, h1L⟩).mp hψ1
      obtain ⟨_, hp2, _⟩ := (hψRep_real ξ2 ⟨pair ξ y2, h2L⟩).mp hψ2
      have hξ1eq : ξ1 = ⟨ξ, hξL⟩ := Subtype.ext (pair_inj.mp hp1).1.symm
      have hξ2eq : ξ2 = ⟨ξ, hξL⟩ := Subtype.ext (pair_inj.mp hp2).1.symm
      have hpEq : (⟨pair ξ y1, h1L⟩ : LClass a) = ⟨pair ξ y2, h2L⟩ :=
        (huniq ⟨ξ, hξL⟩ hξ).unique (hξ1eq ▸ hψ1) (hξ2eq ▸ hψ2)
      exact (pair_inj.mp (congrArg Subtype.val hpEq)).2
  -- Express the Skolem property of `g` as a pure `BoundedFormula Empty (2 + n)`:
  -- vars `0 := κ`, `1 := g`, `2..n+1 := fs_0..fs_{n-1}`.
  let σ_sk : Fin (n + 1) → Fin ((2 + n + 2) + n) :=
    Fin.snoc (fun i : Fin n ↦ Fin.natAdd (2 + n + 2) i) ⟨2 + n + 1, by omega⟩
  let φAt : Language.set.BoundedFormula Empty (2 + n + 2) :=
    peelAppsEx (Term.var (Sum.inr (⟨2 + n, by omega⟩ : Fin (2 + n + 2)))) n
      (fun i ↦ Term.var (Sum.inr (⟨2 + i.1, by omega⟩ : Fin (2 + n + 2))))
      (reindexBF σ_sk Empty.elim φ)
  let skF : Language.set.BoundedFormula Empty (2 + n) :=
    isFnF (Term.var (Sum.inr ⟨1, by omega⟩)) (Term.var (Sum.inr ⟨0, by omega⟩)) ⊓
    bdAll (Term.var (Sum.inr (⟨0, by omega⟩ : Fin (2 + n))))
      (φAt.ex.imp
        ((isPairMemF (Term.var (Sum.inr ⟨2 + n, by omega⟩)) (lastVar (2 + n + 1))
            (Term.var (Sum.inr ⟨1, by omega⟩))).imp φAt).all)
  have hφAt_real (K G : LClass a) (gs : Fin n → LClass a) (ξ y : LClass a) :
      φAt.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y) ↔
        ∃ us : Fin n → LClass a,
          (∀ i : Fin n, pair ξ.1 (us i).1 ∈ (gs i).1) ∧
          φ.Realize Empty.elim (Fin.snoc us y) := by
    rw [realize_peelAppsEx hL.isTransitiveClass]
    refine exists_congr fun us ↦ and_congr ?_ ?_
    · refine forall_congr' fun i ↦ ?_
      have hξval : (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y : Fin (2 + n + 2) → LClass a)
          ⟨2 + n, by omega⟩ = ξ := by
        have h1 : (⟨2 + n, by omega⟩ : Fin (2 + n + 2)) = (Fin.last (2 + n)).castSucc := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_last]
      have hgval : (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y : Fin (2 + n + 2) → LClass a)
          ⟨2 + i.1, by omega⟩ = gs i := by
        have h1 : (⟨2 + i.1, by omega⟩ : Fin (2 + n + 2)) =
            (Fin.natAdd 2 i).castSucc.castSucc := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
      simp [hξval, hgval]
    · rw [realize_reindexBF]
      have hcomp0 : (Empty.elim ∘ Empty.elim : Empty → LClass a) = Empty.elim :=
        funext fun z ↦ z.elim
      have hcomp :
          Fin.append (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y) us ∘ σ_sk =
          Fin.snoc us y := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Function.comp_apply, σ_sk, Fin.snoc_last]
          have h1 : (⟨2 + n + 1, by omega⟩ : Fin ((2 + n + 2) + n)) =
              Fin.castAdd n (Fin.last (2 + n + 1)) := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.snoc_last]
        · simp [σ_sk, Fin.append_right]
      rw [hcomp0, hcomp]
  have hskF_real (K G : LClass a) (gs : Fin n → LClass a) :
      skF.Realize Empty.elim (Fin.append ![K, G] gs) ↔
        IsFn G.1 K.1 ∧
        ∀ ξ : LClass a, ξ.1 ∈ K.1 →
          (∃ y : LClass a, ∃ us : Fin n → LClass a,
            (∀ i : Fin n, pair ξ.1 (us i).1 ∈ (gs i).1) ∧
            φ.Realize Empty.elim (Fin.snoc us y)) →
          ∀ y : LClass a, pair ξ.1 y.1 ∈ G.1 →
            ∃ us : Fin n → LClass a,
              (∀ i : Fin n, pair ξ.1 (us i).1 ∈ (gs i).1) ∧
              φ.Realize Empty.elim (Fin.snoc us y) := by
    simp only [skF, realize_inf, realize_bdAll, realize_imp, realize_ex, realize_all]
    have hfn : (isFnF (Term.var (Sum.inr (⟨1, by omega⟩ : Fin (2 + n))))
        (Term.var (Sum.inr (⟨0, by omega⟩ : Fin (2 + n))))).Realize Empty.elim
          (Fin.append ![K, G] gs) ↔ IsFn G.1 K.1 := by
      rw [← (isDelta0_isFnF _ _).realize_subtype_iff hL.isTransitiveClass, realize_isFnF_zfSet]
      have h0 : (Fin.append ![K, G] gs) (⟨0, by omega⟩ : Fin (2 + n)) = K := by
        change (Fin.append ![K, G] gs) (Fin.castAdd n ⟨0, by omega⟩) = K
        rw [Fin.append_left]; rfl
      have h1 : (Fin.append ![K, G] gs) (⟨1, by omega⟩ : Fin (2 + n)) = G := by
        change (Fin.append ![K, G] gs) (Fin.castAdd n ⟨1, by omega⟩) = G
        rw [Fin.append_left]; rfl
      simp only [Term.realize_var, Sum.elim_inr, Function.comp_apply, h0, h1]
    have hK : (Fin.append ![K, G] gs (⟨0, by omega⟩ : Fin (2 + n))).1 = K.1 := by
      change ((Fin.append ![K, G] gs) (Fin.castAdd n ⟨0, by omega⟩)).1 = K.1
      rw [Fin.append_left]; rfl
    refine and_congr hfn (forall_congr' fun ξ ↦ imp_congr ?_ ?_)
    · simp only [Term.realize_var, Sum.elim_inr]
      change ξ.1 ∈ (Fin.append ![K, G] gs ⟨0, by omega⟩).1 ↔ ξ.1 ∈ K.1
      rw [hK]
    refine imp_congr (exists_congr fun y ↦ hφAt_real K G gs ξ y) (forall_congr' fun y ↦ ?_)
    have hpm : (isPairMemF (Term.var (Sum.inr (⟨2 + n, by omega⟩ : Fin (2 + n + 2))))
        (lastVar (2 + n + 1))
        (Term.var (Sum.inr (⟨1, by omega⟩ : Fin (2 + n + 2))))).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y) ↔
        pair ξ.1 y.1 ∈ G.1 := by
      rw [← (isDelta0_isPairMemF _ _ _).realize_subtype_iff hL.isTransitiveClass,
        realize_isPairMemF_zfSet]
      have hξ : (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y : Fin (2 + n + 2) → LClass a)
          ⟨2 + n, by omega⟩ = ξ := by
        have h1 : (⟨2 + n, by omega⟩ : Fin (2 + n + 2)) = (Fin.last (2 + n)).castSucc := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_last]
      have hG : (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y : Fin (2 + n + 2) → LClass a)
          ⟨1, by omega⟩ = G := by
        have h1 : (⟨1, by omega⟩ : Fin (2 + n + 2)) =
            (Fin.castAdd n ⟨1, by omega⟩).castSucc.castSucc := Fin.ext rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]; rfl
      have hy : Term.realize
          (Sum.elim (Subtype.val ∘ (Empty.elim : Empty → LClass a))
            (Subtype.val ∘
              (Fin.snoc (Fin.snoc (Fin.append ![K, G] gs) ξ) y : Fin (2 + n + 2) → LClass a)))
          (lastVar (2 + n + 1)) = y.1 := by
        rw [comp_snoc, realize_lastVar]
      simp only [Term.realize_var, Sum.elim_inr, Function.comp_apply, hξ, hG, hy]
    exact imp_congr hpm (hφAt_real K G gs ξ y)
  let κL : LClass a := ⟨κ.toZFSet, hL.toZFSet_mem κ⟩
  let gL : LClass a := ⟨g, hgL⟩
  have hsk_holds : skF.Realize Empty.elim (Fin.append ![κL, gL] fs) := by
    rw [hskF_real]
    refine ⟨hgFn, fun ξ hξ hexξ y hpair ↦ ?_⟩
    have hexEval : ∃ z : LClass a, φEval.Realize id ![ξ, z] := by
      obtain ⟨z, us, hus, hφ⟩ := hexξ
      exact ⟨z, (hEval ξ z).mpr ⟨us, hus, hφ⟩⟩
    obtain ⟨hpL, ξ', _, hψ⟩ := (hgSpec (pair ξ.1 y.1)).mp hpair
    obtain ⟨y', hpEq, hyCase⟩ := (hψRep_real ξ' ⟨pair ξ.1 y.1, hpL⟩).mp hψ
    have hξEq : ξ' = ξ := Subtype.ext (pair_inj.mp hpEq).1.symm
    have hyEq : y' = y := Subtype.ext (pair_inj.mp hpEq).2.symm
    subst hξEq; subst hyEq
    rcases hyCase with ⟨hyφ, _⟩ | ⟨hno, _⟩
    · exact (hEval ξ' y').mp hyφ
    · exact (hno hexEval).elim
  have hsk_e0 := (e0.map_boundedFormula skF Empty.elim (Fin.append ![κL, gL] fs)).mpr hsk_holds
  have hcomp0 : e0 ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
  have hcomp : e0 ∘ Fin.append ![κL, gL] fs = Fin.append ![e0 κL, e0 gL] (e0 ∘ fs) := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · fin_cases a <;> simp [Fin.append_left]
    · simp [Fin.append_right]
  rw [hcomp0, hcomp, hskF_real] at hsk_e0
  have hκ_mem : κ.toZFSet ∈ (e0 κL).1 := by
    rw [← toZFSet_embOrd e0 κ]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hcrit
  obtain ⟨y0, hy0_pair⟩ := hsk_e0.1.2.1 κ.toZFSet hκ_mem
  have hy0_hull : y0 ∈ kunenHull e0 κ := ⟨gL, hgFn, hy0_pair⟩
  have hy0L : y0 ∈ LClass a := hsub hy0_hull
  have hex_at_κ : ∃ y : LClass a, ∃ us : Fin n → LClass a,
      (∀ i : Fin n, pair κ.toZFSet (us i).1 ∈ (e0 (fs i)).1) ∧
      φ.Realize Empty.elim (Fin.snoc us y) := by
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, fun i ↦ ⟨(xs i).1, hsub (xs i).2⟩, hfs_pair, hy⟩
  obtain ⟨us, hus, hφ_y0⟩ := hsk_e0.2 κL hκ_mem hex_at_κ ⟨y0, hy0L⟩ hy0_pair
  have hus_eq : us = fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : LClass a) := by
    funext i; apply Subtype.ext
    have hfi_fn : IsFn (e0 (fs i)).1 (e0 κL).1 := by
      have hf1 := e0.map_boundedFormula
        (isFnF (Term.var (Sum.inr ⟨0, by omega⟩)) (Term.var (Sum.inr ⟨1, by omega⟩)))
        Empty.elim ![fs i, κL]
      have hc : e0 ∘ ![fs i, κL] = ![e0 (fs i), e0 κL] := by ext k; fin_cases k <;> rfl
      rw [hcomp0, hc, ← (isDelta0_isFnF _ _).realize_subtype_iff hL.isTransitiveClass,
        ← (isDelta0_isFnF _ _).realize_subtype_iff hL.isTransitiveClass,
        realize_isFnF_zfSet, realize_isFnF_zfSet] at hf1
      have hf1' : IsFn (e0 (fs i)).1 (e0 κL).1 ↔ IsFn (fs i).1 κ.toZFSet := by simpa using hf1
      exact hf1'.mpr (hfs_fn i)
    exact hfi_fn.2.2 κ.toZFSet hκ_mem (us i).1 (xs i).1 (hus i) (hfs_pair i)
  rw [hus_eq] at hφ_y0
  exact ⟨⟨y0, hy0_hull⟩, hφ_y0⟩

/-- **Gaifman–Kunen factorization**: from `HasRealSharp x`, extract an $\mathcal{L}_{\in}$-
elementary self-embedding `i` of `L[x]` with critical point `κ > ω`, cardinality bound
`(embOrd i δ).card ≤ (δ.card + 1) ^ κ.card`, and fixed-point criterion at cofinality `> κ.card`. -/
theorem hasRealSharp_factorization (x : ℕ → ℕ) (hsharp : HasRealSharp.{u} x) :
    let a := baireRealToZFSet.{u} x
    ∃ (i : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ : Ordinal.{u}),
      Ordinal.omega0 < κ ∧
      (∀ ξ < κ, embOrd i ξ = ξ) ∧
      κ < embOrd i κ ∧
      (∀ δ : Ordinal.{u}, (embOrd i δ).card ≤ (δ.card + 1) ^ κ.card) ∧
      (∀ γ : Ordinal.{u}, κ.card < γ.cof → (∀ δ < γ, embOrd i δ < γ) → embOrd i γ = γ) := by
  classical
  let a := baireRealToZFSet.{u} x
  have haL : a ∈ LClass a := baireRealToZFSet_mem_relConstructibleReal x
  have haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := fun z hz ↦
    mem_vonNeumann.mpr ((rank_lt_of_mem hz).trans_eq (rank_baireRealToZFSet_eq_omega0 x))
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  obtain ⟨j, κ, hfix0, hcrit0⟩ := hsharp
  have hωκ : Ordinal.omega0 < κ := omega0_lt_crit hcrit0
  let e0 : Language.set.ElementaryEmbedding (LClass a) (LClass a) := elemToSet j
  have he0_fix : ∀ ξ < κ, embOrd e0 ξ = ξ := fun ξ hξ ↦ by
    apply Ordinal.toZFSet_injective; rw [toZFSet_embOrd]; exact hfix0 ξ hξ
  have he0_crit : κ < embOrd e0 κ := by
    rw [← Ordinal.toZFSet_mem_toZFSet_iff, toZFSet_embOrd]; exact hcrit0
  let H1 : ZFClass.{u} := kunenHull e0 κ
  have hH1 : IsElemSubmodel H1 (LClass a) := isElemSubmodel_kunenHull haL he0_crit
  let κL : LClass a := ⟨κ.toZFSet, hL.toZFSet_mem κ⟩
  have hκ_mem : κ.toZFSet ∈ (e0 κL).1 := by
    rw [← toZFSet_embOrd e0 κ]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr he0_crit
  have hrange_sub : ∀ z : LClass a, (e0 z).1 ∈ H1 := by
    intro z
    let f : ZFSet.{u} := prod κ.toZFSet {z.1}
    have hfL : f ∈ LClass a :=
      hL.isRudimentaryClosed.prod_mem (hL.toZFSet_mem κ) (hL.isRudimentaryClosed.singleton_mem z.2)
    have hfFn : IsFn f κ.toZFSet := by
      refine ⟨fun p hp ↦ ?_, fun ξ hξ ↦ ⟨z.1, pair_mem_prod.mpr ⟨hξ, mem_singleton.mpr rfl⟩⟩,
        fun ξ _ y1 y2 h1 h2 ↦ ?_⟩
      · obtain ⟨ξ, hξ, y, _, rfl⟩ := mem_prod.mp hp; exact ⟨ξ, hξ, y, rfl⟩
      · exact (mem_singleton.mp (pair_mem_prod.mp h1).2).trans
          (mem_singleton.mp (pair_mem_prod.mp h2).2).symm
    let φc : Language.set.BoundedFormula Empty 3 :=
      bdAll (liftT2 (lastVar 0)) (isPairMemF (lastVar 3) (liftT2 (lastVar 1)) (liftT (lastVar 2)))
    have hΔ0 : φc.IsDelta0 := IsDelta0.bdAll _ (isDelta0_isPairMemF _ _ _)
    have hsat : φc.Realize Empty.elim ![κL, z, ⟨f, hfL⟩] := by
      rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass]
      simp only [φc, realize_bdAll, realize_isPairMemF_zfSet, realize_liftT, realize_lastVar]
      exact fun ξ hξ ↦ pair_mem_prod.mpr ⟨hξ, mem_singleton.mpr rfl⟩
    have hesat := (e0.map_boundedFormula φc Empty.elim ![κL, z, ⟨f, hfL⟩]).mpr hsat
    have hcomp0 : e0 ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
    have hcomp : e0 ∘ ![κL, z, ⟨f, hfL⟩] = ![e0 κL, e0 z, e0 ⟨f, hfL⟩] := by
      ext k; fin_cases k <;> rfl
    rw [hcomp0, hcomp, ← hΔ0.realize_subtype_iff hL.isTransitiveClass] at hesat
    simp only [φc, realize_bdAll, realize_isPairMemF_zfSet, realize_liftT, realize_lastVar] at hesat
    exact ⟨⟨f, hfL⟩, hfFn, hesat κ.toZFSet hκ_mem⟩
  have hκ_H1 : κ.toZFSet ∈ H1 := by
    let pF : Language.set.BoundedFormula (LClass a) 1 :=
      bdExPair (lastVar 0) ((liftT (lastVar 1)).bdEqual (lastVar 2))
    have hΔ0p : pF.IsDelta0 := isDelta0_bdExPair _ (IsDelta0.equal _ _)
    let idκ : ZFSet.{u} := (prod κ.toZFSet κ.toZFSet).sep fun p ↦ pF.Realize Subtype.val ![p]
    have hidL : idκ ∈ LClass a :=
      hL.sep_of_delta0 (hL.isRudimentaryClosed.prod_mem κL.2 κL.2) pF hΔ0p
    have hmem_id (p : ZFSet.{u}) : p ∈ idκ ↔ ∃ ξ ∈ κ.toZFSet, p = pair ξ ξ := by
      rw [mem_sep]
      simp only [pF, realize_bdExPair_zfSet, realize_bdEqual, realize_liftT, realize_lastVar]
      constructor
      · rintro ⟨hpr, u, v, rfl, rfl⟩; exact ⟨u, (pair_mem_prod.mp hpr).1, rfl⟩
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨pair_mem_prod.mpr ⟨hξ, hξ⟩, ξ, ξ, rfl, rfl⟩
    have hidFn : IsFn idκ κ.toZFSet := by
      refine ⟨fun p hp ↦ ?_, fun ξ hξ ↦ ⟨ξ, (hmem_id _).mpr ⟨ξ, hξ, rfl⟩⟩,
        fun ξ _ y1 y2 h1 h2 ↦ ?_⟩
      · obtain ⟨ξ, hξ, rfl⟩ := (hmem_id p).mp hp; exact ⟨ξ, hξ, ξ, rfl⟩
      · obtain ⟨u1, _, hp1⟩ := (hmem_id _).mp h1
        obtain ⟨u2, _, hp2⟩ := (hmem_id _).mp h2
        have e1 := pair_inj.mp hp1; have e2 := pair_inj.mp hp2
        exact e1.2.trans (e1.1.symm.trans (e2.1.trans e2.2.symm))
    let φid : Language.set.BoundedFormula Empty 2 :=
      bdAll (liftT (lastVar 0)) (isPairMemF (lastVar 2) (lastVar 2) (liftT (lastVar 1)))
    have hΔ0i : φid.IsDelta0 := IsDelta0.bdAll _ (isDelta0_isPairMemF _ _ _)
    have hsat : φid.Realize Empty.elim ![κL, ⟨idκ, hidL⟩] := by
      rw [← hΔ0i.realize_subtype_iff hL.isTransitiveClass]
      simp only [φid, realize_bdAll, realize_isPairMemF_zfSet, realize_liftT, realize_lastVar]
      exact fun ξ hξ ↦ (hmem_id _).mpr ⟨ξ, hξ, rfl⟩
    have hesat := (e0.map_boundedFormula φid Empty.elim ![κL, ⟨idκ, hidL⟩]).mpr hsat
    have hcomp0 : e0 ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
    have hcomp : e0 ∘ ![κL, ⟨idκ, hidL⟩] = ![e0 κL, e0 ⟨idκ, hidL⟩] := by
      ext k; fin_cases k <;> rfl
    rw [hcomp0, hcomp, ← hΔ0i.realize_subtype_iff hL.isTransitiveClass] at hesat
    simp only [φid, realize_bdAll, realize_isPairMemF_zfSet, realize_liftT,
      realize_lastVar] at hesat
    exact ⟨⟨idκ, hidL⟩, hidFn, hesat κ.toZFSet hκ_mem⟩
  have haH1 : a ∈ H1 := by
    rw [← emb_eq_self_of_subset_vonNeumann_omega0 e0 haV haL]
    exact hrange_sub ⟨a, haL⟩
  have hunbH1 : ∀ α : Ordinal.{u}, ∃ β ≥ α, β.toZFSet ∈ H1 := fun α ↦
    ⟨embOrd e0 α, le_embOrd e0 α,
      (toZFSet_embOrd e0 α).symm ▸ hrange_sub ⟨α.toZFSet, hL.toZFSet_mem α⟩⟩
  let r := Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ H1)
  let hwf : WellFounded r := wellFounded_subrel_elem H1
  let hsm : ∀ y : H1, Small.{u} {z : H1 // r z y} := small_predecessors_subrel_elem H1
  let hext : Relation.IsExtensional r :=
    isExtensional_subrel_of_isElemSubmodel hL.isTransitiveClass hH1
  let hImg : mostowskiImage.{u} r = LClass a :=
    @mostowskiImage_eq_relConstructibleClass a haL haV H1 hH1 haH1 hunbH1 hwf hsm
  let cInv : Language.set.ElementaryEmbedding (LClass a) (LClass a) :=
    invCollapseEmb haL haV hH1 haH1 hunbH1
  let iFun : LClass a → LClass a := fun z ↦
    ⟨@mostowskiCollapse.{u} H1 r hwf hsm ⟨(e0 z).1, hrange_sub z⟩,
      hImg.le (@mostowskiCollapse_mem_mostowskiImage.{u} H1 r hwf hsm ⟨(e0 z).1, hrange_sub z⟩)⟩
  have hcInv_i : ∀ z : LClass a, cInv (iFun z) = e0 z := fun z ↦ by
    apply Subtype.ext
    change ((@mostowskiRelIso.{u} H1 r hwf hsm hext).symm ⟨(iFun z).1, _⟩).1 = (e0 z).1
    exact congrArg Subtype.val
      (@mostowskiRelIso_symm_apply.{u} H1 r hwf hsm hext ⟨(e0 z).1, hrange_sub z⟩ _)
  let i : Language.set.ElementaryEmbedding (LClass a) (LClass a) :=
    { toFun := iFun
      map_formula' := fun {n} φ vs ↦ by
        have hcomp : cInv ∘ (iFun ∘ vs) = e0 ∘ vs := funext fun k ↦ hcInv_i (vs k)
        exact (cInv.map_formula φ (iFun ∘ vs)).symm.trans
          ((by rw [hcomp] : φ.Realize (cInv ∘ (iFun ∘ vs)) ↔ φ.Realize (e0 ∘ vs)).trans
            (e0.map_formula φ vs)) }
  have hcInv_comp_i : ∀ z : LClass a, cInv (i z) = e0 z := hcInv_i
  -- `mostowskiCollapse r` fixes every `ξ ≤ κ`
  have hξ_H1 : ∀ ξ ≤ κ, ξ.toZFSet ∈ H1 := by
    intro ξ hξ
    rcases eq_or_lt_of_le hξ with rfl | hlt
    · exact hκ_H1
    · have h1 : (e0 ⟨ξ.toZFSet, hL.toZFSet_mem ξ⟩).1 = ξ.toZFSet := by
        rw [← toZFSet_embOrd e0 ξ, he0_fix ξ hlt]
      exact h1 ▸ hrange_sub ⟨ξ.toZFSet, hL.toZFSet_mem ξ⟩
  have hcoll_fix : ∀ ξ : Ordinal.{u}, ∀ hξ : ξ ≤ κ,
      @mostowskiCollapse.{u} H1 r hwf hsm ⟨ξ.toZFSet, hξ_H1 ξ hξ⟩ = ξ.toZFSet := by
    intro ξ
    refine Ordinal.lt_wf.induction
      (motive := fun ξ ↦ ∀ hξ : ξ ≤ κ,
        @mostowskiCollapse.{u} H1 r hwf hsm ⟨ξ.toZFSet, hξ_H1 ξ hξ⟩ = ξ.toZFSet)
      ξ fun ξ ih hξκ ↦ ?_
    ext z
    rw [@mem_mostowskiCollapse_iff.{u} H1 r hwf hsm]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨η, hηξ, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp hy
      have hηκ : η ≤ κ := hηξ.le.trans hξκ
      have hsub : y = ⟨η.toZFSet, hξ_H1 η hηκ⟩ := Subtype.ext hyEq.symm
      rw [hsub, ih η hηξ hηκ]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ
    · intro hz
      obtain ⟨η, hηξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      have hηκ : η ≤ κ := hηξ.le.trans hξκ
      exact ⟨⟨η.toZFSet, hξ_H1 η hηκ⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ,
        ih η hηξ hηκ⟩
  have hcInv_κ : cInv κL = κL := by
    apply Subtype.ext
    change ((@mostowskiRelIso.{u} H1 r hwf hsm hext).symm ⟨κ.toZFSet, _⟩).1 = κ.toZFSet
    have hsymm : (@mostowskiRelIso.{u} H1 r hwf hsm hext).symm ⟨κ.toZFSet, hImg.symm ▸ κL.2⟩ =
        ⟨κ.toZFSet, hκ_H1⟩ := by
      apply (@mostowskiRelIso.{u} H1 r hwf hsm hext).injective
      apply Subtype.ext
      simp only [RelIso.apply_symm_apply, mostowskiRelIso_apply]
      exact (hcoll_fix κ le_rfl).symm
    rw [hsymm]
  have hi_fix : ∀ ξ < κ, embOrd i ξ = ξ := by
    intro ξ hξ
    apply Ordinal.toZFSet_injective
    rw [toZFSet_embOrd]
    have heq : (e0 ⟨ξ.toZFSet, hL.toZFSet_mem ξ⟩).1 = ξ.toZFSet := by
      rw [← toZFSet_embOrd e0 ξ, he0_fix ξ hξ]
    have hsub : (⟨(e0 ⟨ξ.toZFSet, hL.toZFSet_mem ξ⟩).1, hrange_sub _⟩ : H1) =
        ⟨ξ.toZFSet, hξ_H1 ξ hξ.le⟩ := Subtype.ext heq
    change @mostowskiCollapse.{u} H1 r hwf hsm ⟨(e0 _).1, hrange_sub _⟩ = ξ.toZFSet
    rw [hsub, hcoll_fix ξ hξ.le]
  have hi_crit : κ < embOrd i κ := by
    rw [← Ordinal.toZFSet_mem_toZFSet_iff, toZFSet_embOrd]
    change κ.toZFSet ∈ @mostowskiCollapse.{u} H1 r hwf hsm ⟨(e0 κL).1, hrange_sub κL⟩
    rw [← hcoll_fix κ le_rfl]
    exact (@mostowskiCollapse_mem_mostowskiCollapse_iff.{u} H1 r hwf hsm hext
      ⟨(e0 κL).1, hrange_sub κL⟩ ⟨κ.toZFSet, hκ_H1⟩).mpr hκ_mem
  -- Generator property: every `y : LClass a` is of the form `i(f)(κ)` for some `f ∈ L[a]` on `κ`.
  have hgen : ∀ y : LClass a,
      ∃ f : LClass a, IsFn f.1 κ.toZFSet ∧ pair κ.toZFSet y.1 ∈ (i f).1 := by
    intro y
    have hyH1 : (cInv y).1 ∈ H1 := by
      rw [← embRange_invCollapseEmb haL haV hH1 haH1 hunbH1]
      exact ⟨y, rfl⟩
    obtain ⟨f, hfFn, hpair⟩ := hyH1
    refine ⟨f, hfFn, ?_⟩
    have hpm := cInv.map_boundedFormula
      (isPairMemF (Term.var (Sum.inr ⟨0, by omega⟩)) (Term.var (Sum.inr ⟨1, by omega⟩))
        (Term.var (Sum.inr ⟨2, by omega⟩))) Empty.elim ![κL, y, i f]
    have hcomp0 : cInv ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
    have hcomp : cInv ∘ ![κL, y, i f] = ![cInv κL, cInv y, cInv (i f)] := by
      ext k; fin_cases k <;> rfl
    rw [hcomp0, hcomp, ← (isDelta0_isPairMemF _ _ _).realize_subtype_iff hL.isTransitiveClass,
      ← (isDelta0_isPairMemF _ _ _).realize_subtype_iff hL.isTransitiveClass,
      realize_isPairMemF_zfSet, realize_isPairMemF_zfSet] at hpm
    have hpm' : pair κ.toZFSet (cInv y).1 ∈ (e0 f).1 ↔ pair κ.toZFSet y.1 ∈ (i f).1 := by
      simpa [hcInv_κ, hcInv_comp_i] using hpm
    exact hpm'.mp hpair
  -- Cardinality bound `(embOrd i δ).card ≤ (δ.card + 1) ^ κ.card`
  have hcard : ∀ δ : Ordinal.{u}, (embOrd i δ).card ≤ (δ.card + 1) ^ κ.card := by
    intro δ
    have hwit : ∀ y : (embOrd i δ).ToType, ∃ f : LClass a,
        IsFn f.1 κ.toZFSet ∧
        pair κ.toZFSet (Ordinal.ToType.toOrd y).1.toZFSet ∈ (i f).1 := fun y ↦
      hgen ⟨(Ordinal.ToType.toOrd y).1.toZFSet, hL.toZFSet_mem _⟩
    choose fn hfn_isFn hfn_mem using hwit
    let Φ : (embOrd i δ).ToType → (κ.ToType → Option δ.ToType) := fun y x ↦
      if h : ∃ η : δ.ToType,
          pair (Ordinal.ToType.toOrd x).1.toZFSet (Ordinal.ToType.toOrd η).1.toZFSet ∈ (fn y).1
      then some (Classical.choose h) else none
    have hΦ_iff (y : (embOrd i δ).ToType) (x : κ.ToType) (η : δ.ToType) :
        pair (Ordinal.ToType.toOrd x).1.toZFSet (Ordinal.ToType.toOrd η).1.toZFSet ∈ (fn y).1 ↔
          Φ y x = some η := by
      dsimp only [Φ]
      split_ifs with h
      · constructor
        · intro hmem
          have hspec := Classical.choose_spec h
          have hEq := (hfn_isFn y).2.2 (Ordinal.ToType.toOrd x).1.toZFSet
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.ToType.toOrd x).2) _ _ hspec hmem
          have hOrdEq := Ordinal.toZFSet_injective hEq
          have hSub : Classical.choose h = η :=
            Ordinal.ToType.mk.symm.injective (Subtype.ext hOrdEq)
          rw [hSub]
        · intro hEq
          have hSub := Option.some.inj hEq
          rw [← hSub]
          exact Classical.choose_spec h
      · exact ⟨fun hmem ↦ (h ⟨η, hmem⟩).elim, fun hEq ↦ by cases hEq⟩
    have hΦ_inj : Function.Injective Φ := by
      intro y1 y2 hEq
      let eqF : Language.set.BoundedFormula Empty 4 :=
        bdAll (Term.var (Sum.inr ⟨0, by omega⟩))
          (bdAll (Term.var (Sum.inr ⟨1, by omega⟩))
            ((isPairMemF (Term.var (Sum.inr ⟨4, by omega⟩)) (Term.var (Sum.inr ⟨5, by omega⟩))
                (Term.var (Sum.inr ⟨2, by omega⟩))).iff
             (isPairMemF (Term.var (Sum.inr ⟨4, by omega⟩)) (Term.var (Sum.inr ⟨5, by omega⟩))
                (Term.var (Sum.inr ⟨3, by omega⟩)))))
      have hΔ0e : eqF.IsDelta0 := IsDelta0.bdAll _ (IsDelta0.bdAll _
        ((isDelta0_isPairMemF _ _ _).iff (isDelta0_isPairMemF _ _ _)))
      have heqF_real (K D F1 F2 : LClass a) :
          eqF.Realize Empty.elim ![K, D, F1, F2] ↔
            ∀ u ∈ K.1, ∀ v ∈ D.1, (pair u v ∈ F1.1 ↔ pair u v ∈ F2.1) := by
        rw [← hΔ0e.realize_subtype_iff hL.isTransitiveClass]
        have hval : Subtype.val ∘ ![K, D, F1, F2] = ![K.1, D.1, F1.1, F2.1] := by
          ext k; fin_cases k <;> rfl
        rw [hval]
        simp only [eqF, realize_bdAll, realize_iff, realize_isPairMemF_zfSet, Term.realize_var,
          Sum.elim_inr]
        rfl
      let δL : LClass a := ⟨δ.toZFSet, hL.toZFSet_mem δ⟩
      have hsat : eqF.Realize Empty.elim ![κL, δL, fn y1, fn y2] := by
        rw [heqF_real]
        intro u hu v hv
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
        obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
        have hx := hΦ_iff y1 (Ordinal.ToType.mk ⟨ξ, hξ⟩) (Ordinal.ToType.mk ⟨η, hη⟩)
        have hy := hΦ_iff y2 (Ordinal.ToType.mk ⟨ξ, hξ⟩) (Ordinal.ToType.mk ⟨η, hη⟩)
        simp only [OrderIso.symm_apply_apply] at hx hy
        rw [hx, hy, hEq]
      have hisat := (i.map_boundedFormula eqF Empty.elim ![κL, δL, fn y1, fn y2]).mpr hsat
      have hcomp0 : i ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
      have hcomp : i ∘ ![κL, δL, fn y1, fn y2] = ![i κL, i δL, i (fn y1), i (fn y2)] := by
        ext k; fin_cases k <;> rfl
      rw [hcomp0, hcomp, heqF_real] at hisat
      have hκi : κ.toZFSet ∈ (i κL).1 := by
        rw [← toZFSet_embOrd i κ]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hi_crit
      have hy1i : (Ordinal.ToType.toOrd y1).1.toZFSet ∈ (i δL).1 := by
        rw [← toZFSet_embOrd i δ]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.ToType.toOrd y1).2
      have hmem2 : pair κ.toZFSet (Ordinal.ToType.toOrd y1).1.toZFSet ∈ (i (fn y2)).1 :=
        (hisat κ.toZFSet hκi _ hy1i).mp (hfn_mem y1)
      have hfn2_i : IsFn (i (fn y2)).1 (i κL).1 := by
        have h1 := i.map_boundedFormula
          (isFnF (Term.var (Sum.inr ⟨0, by omega⟩)) (Term.var (Sum.inr ⟨1, by omega⟩)))
          Empty.elim ![fn y2, κL]
        have hc : i ∘ ![fn y2, κL] = ![i (fn y2), i κL] := by ext k; fin_cases k <;> rfl
        rw [hcomp0, hc, ← (isDelta0_isFnF _ _).realize_subtype_iff hL.isTransitiveClass,
          ← (isDelta0_isFnF _ _).realize_subtype_iff hL.isTransitiveClass,
          realize_isFnF_zfSet, realize_isFnF_zfSet] at h1
        have h1' : IsFn (i (fn y2)).1 (i κL).1 ↔ IsFn (fn y2).1 κ.toZFSet := by simpa using h1
        exact h1'.mpr (hfn_isFn y2)
      have hordEq := Ordinal.toZFSet_injective
        (hfn2_i.2.2 κ.toZFSet hκi _ _ hmem2 (hfn_mem y2))
      exact Ordinal.ToType.mk.symm.injective (Subtype.ext hordEq)
    have hle := Cardinal.mk_le_of_injective hΦ_inj
    rw [Cardinal.mk_toType, Cardinal.mk_arrow, Cardinal.mk_option, Cardinal.mk_toType,
      Cardinal.mk_toType] at hle
    simpa using hle
  -- Fixed-point criterion: `κ.card < γ.cof → (∀ δ < γ, embOrd i δ < γ) → embOrd i γ = γ`
  have hfp : ∀ γ : Ordinal.{u}, κ.card < γ.cof → (∀ δ < γ, embOrd i δ < γ) → embOrd i γ = γ := by
    intro γ hκγ hltγ
    refine le_antisymm ?_ (le_embOrd i γ)
    have hγlim : Order.IsSuccLimit γ := by
      have h0lt : (ℵ₀ : Cardinal.{u}) < γ.cof :=
        (Ordinal.aleph0_le_card.mpr hωκ.le).trans_lt hκγ
      rw [Order.isSuccLimit_iff]
      refine ⟨fun hmin ↦ ?_, ?_⟩
      · have hγ0 : γ = 0 := le_antisymm (hmin zero_le) zero_le
        rw [hγ0, Ordinal.cof_zero] at h0lt
        exact not_lt_of_ge zero_le h0lt
      · rw [Order.isSuccPrelimit_iff_succ_lt]
        intro α hα
        by_contra hnot
        have hEq : γ = α + 1 :=
          le_antisymm (not_lt.mp hnot) (Order.succ_eq_add_one α ▸ Order.succ_le_of_lt hα)
        rw [hEq, Ordinal.cof_add_one] at h0lt
        exact not_lt_of_ge Cardinal.one_le_aleph0 h0lt
    by_contra hnot
    obtain ⟨η, hηlt, hηge⟩ : ∃ η < embOrd i γ, γ ≤ η := ⟨γ, not_le.mp hnot, le_rfl⟩
    obtain ⟨f, hfFn, hpair⟩ := hgen ⟨η.toZFSet, hL.toZFSet_mem η⟩
    let val : κ.ToType → Ordinal.{u} := fun x ↦
      if h : ∃ α < γ, pair (Ordinal.ToType.toOrd x).1.toZFSet α.toZFSet ∈ f.1
      then Classical.choose h + 1 else 0
    have hval_lt (x : κ.ToType) : val x < γ := by
      dsimp only [val]
      split_ifs with h
      · exact hγlim.succ_lt (Classical.choose_spec h).1
      · exact hγlim.pos
    let δ : Ordinal.{u} := ⨆ x : κ.ToType, val x
    have hδlt : δ < γ :=
      Ordinal.iSup_lt_of_lt_cof (Cardinal.mk_toType κ ▸ hκγ) hval_lt
    let bdF : Language.set.BoundedFormula Empty 4 :=
      bdAll (Term.var (Sum.inr ⟨0, by omega⟩))
        (bdAll (Term.var (Sum.inr ⟨1, by omega⟩))
          ((isPairMemF (Term.var (Sum.inr ⟨4, by omega⟩)) (Term.var (Sum.inr ⟨5, by omega⟩))
              (Term.var (Sum.inr ⟨3, by omega⟩))).imp
            ((Term.var (Sum.inr ⟨5, by omega⟩)).bdMem (Term.var (Sum.inr ⟨2, by omega⟩)))))
    have hΔ0b : bdF.IsDelta0 := IsDelta0.bdAll _ (IsDelta0.bdAll _
      ((isDelta0_isPairMemF _ _ _).imp (IsDelta0.mem _ _)))
    have hbdF_real (K G D F : LClass a) :
        bdF.Realize Empty.elim ![K, G, D, F] ↔
          ∀ u ∈ K.1, ∀ v ∈ G.1, pair u v ∈ F.1 → v ∈ D.1 := by
      rw [← hΔ0b.realize_subtype_iff hL.isTransitiveClass]
      have hval : Subtype.val ∘ ![K, G, D, F] = ![K.1, G.1, D.1, F.1] := by
        ext k; fin_cases k <;> rfl
      rw [hval]
      simp only [bdF, realize_bdAll, realize_imp, realize_isPairMemF_zfSet, Term.realize_bdMem,
        ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr]
      rfl
    let γL : LClass a := ⟨γ.toZFSet, hL.toZFSet_mem γ⟩
    let δL : LClass a := ⟨δ.toZFSet, hL.toZFSet_mem δ⟩
    have hsat : bdF.Realize Empty.elim ![κL, γL, δL, f] := by
      rw [hbdF_real]
      intro u hu v hv hmem
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
      let x : κ.ToType := Ordinal.ToType.mk ⟨ξ, hξ⟩
      have hex : ∃ β < γ, pair (Ordinal.ToType.toOrd x).1.toZFSet β.toZFSet ∈ f.1 :=
        ⟨α, hα, by simpa [x] using hmem⟩
      have hspec := Classical.choose_spec hex
      have hαEq : Classical.choose hex = α :=
        Ordinal.toZFSet_injective (hfFn.2.2 ξ.toZFSet hu _ _ (by simpa [x] using hspec.2) hmem)
      have hαlt : α < val x := by
        dsimp only [val]; simp only [hex, ↓reduceDIte, hαEq]; exact lt_add_one α
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (hαlt.trans_le (le_ciSup (Ordinal.bddAbove_iff_small.mpr (small_range val)) x))
    have hisat := (i.map_boundedFormula bdF Empty.elim ![κL, γL, δL, f]).mpr hsat
    have hcomp0 : i ∘ Empty.elim = Empty.elim := funext fun w ↦ w.elim
    have hcomp : i ∘ ![κL, γL, δL, f] = ![i κL, i γL, i δL, i f] := by
      ext k; fin_cases k <;> rfl
    rw [hcomp0, hcomp, hbdF_real] at hisat
    have hκi : κ.toZFSet ∈ (i κL).1 := by
      rw [← toZFSet_embOrd i κ]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hi_crit
    have hηi : η.toZFSet ∈ (i γL).1 := by
      rw [← toZFSet_embOrd i γ]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hηlt
    have hηδ : η.toZFSet ∈ (i δL).1 := hisat κ.toZFSet hκi η.toZFSet hηi hpair
    rw [← toZFSet_embOrd i δ, Ordinal.toZFSet_mem_toZFSet_iff] at hηδ
    exact not_lt_of_ge hηge (hηδ.trans (hltγ δ hδlt))
  exact ⟨i, κ, hωκ, hi_fix, hi_crit, hcard, hfp⟩

end GaifmanKunen

end Descriptive
