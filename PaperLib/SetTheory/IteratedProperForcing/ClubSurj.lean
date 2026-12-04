module

public import PaperLib.SetTheory.IteratedProperForcing.IterMix

/-!
# Kueker Club Surjection Formulas and Forced Surjection Names

This module develops the Kueker functional club surjection encoding used at successor stages
of Shelah's countable-support properness preservation theorem:

1. **Unbinding and Kueker surjection formulas**: `unbindZero`, `fIsFinite`, `fInBase`,
   `fPairPairMem`, `fClubSurjBd`/`fClubSurj`, `fAppValEqBd`/`fAppValEq`, and
   `fMasterWitBd`/`fMasterWit` with exact transitive-class realizations.
2. **Ground-model and forced Kueker surjections**: `IsZFCModel.exists_clubSurj_of_isModelProper`,
   `IsForcedProper.exists_clubSurjName`, and `IsZFCModel.exists_clubSurjAppName`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

/-! ### 1. Unbinding Bound Variable 0 and Kueker Surjection Formulas -/

section ClubSurjFormulas

/-- Reindexes a term with `m + 1` bound variables by promoting bound variable `0` to the last
free variable `Fin.last k`. -/
def unbindZeroTerm {k m : ℕ} (t : Language.set.Term (Fin k ⊕ Fin (m + 1))) :
    Language.set.Term (Fin (k + 1) ⊕ Fin m) :=
  t.relabel fun s ↦ match s with
    | Sum.inl i => Sum.inl i.castSucc
    | Sum.inr j => Fin.cases (Sum.inl (Fin.last k)) Sum.inr j

/-- Promotes bound variable `0` of a bounded formula to free variable `Fin.last k`. -/
def unbindZero {k : ℕ} :
    ∀ {m : ℕ}, Language.set.BoundedFormula (Fin k) (m + 1) →
      Language.set.BoundedFormula (Fin (k + 1)) m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (unbindZeroTerm t₁) (unbindZeroTerm t₂)
  | _, .rel r ts => .rel r (fun i ↦ unbindZeroTerm (ts i))
  | _, .imp φ ψ => .imp (unbindZero φ) (unbindZero ψ)
  | _, .all φ => .all (unbindZero φ)

@[simp]
theorem evalSetTerm_unbindZeroTerm {k m : ℕ} (t : Language.set.Term (Fin k ⊕ Fin (m + 1)))
    (v : Fin k → ZFSet.{u}) (σ : ZFSet.{u}) (xs : Fin m → ZFSet.{u}) :
    evalSetTerm (unbindZeroTerm t) (Fin.snoc v σ) xs =
      evalSetTerm t v (Fin.cons σ xs) := by
  cases t with
  | var x =>
    cases x with
    | inl i => simp [unbindZeroTerm, Fin.snoc_castSucc]
    | inr j =>
      refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        simp [unbindZeroTerm, Fin.snoc_last]
  | func f _ => exact Empty.elim f

@[simp]
theorem realize_unbindZeroTerm {M : Type*} [Language.set.Structure M] {k m : ℕ}
    (t : Language.set.Term (Fin k ⊕ Fin (m + 1)))
    (v : Fin k → M) (a : M) (xs : Fin m → M) :
    (unbindZeroTerm t).realize (Sum.elim (Fin.snoc v a) xs) =
      t.realize (Sum.elim v (Fin.cons a xs)) := by
  cases t with
  | var x =>
    cases x with
    | inl i => simp [unbindZeroTerm, Fin.snoc_castSucc]
    | inr j =>
      refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        simp [unbindZeroTerm, Fin.snoc_last]
  | func f _ => exact Empty.elim f

private lemma fin_snoc_cons {α : Type*} {m : ℕ} (a : α) (xs : Fin m → α) (b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.cons a xs) b =
      Fin.cons a (Fin.snoc (α := fun _ ↦ α) xs b) := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [Fin.snoc_last]
    have h : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := Fin.ext rfl
    rw [h, Fin.cons_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero]
    · have h : i'.succ.castSucc = i'.castSucc.succ := Fin.ext rfl
      rw [h, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

@[simp]
theorem realize_unbindZero {M : Type*} [Language.set.Structure M] {k : ℕ} :
    ∀ {m : ℕ} (φ : Language.set.BoundedFormula (Fin k) (m + 1))
      (v : Fin k → M) (a : M) (xs : Fin m → M),
      (unbindZero φ).Realize (Fin.snoc v a) xs ↔ φ.Realize v (Fin.cons a xs)
  | _, .falsum, _, _, _ => by simp only [unbindZero, BoundedFormula.Realize]
  | _, .equal t₁ t₂, v, a, xs => by
    simp only [unbindZero, BoundedFormula.Realize, realize_unbindZeroTerm]
  | _, .rel r ts, v, a, xs => by
    simp only [unbindZero, BoundedFormula.Realize, realize_unbindZeroTerm]
  | _, .imp φ ψ, v, a, xs => by
    simp only [unbindZero, BoundedFormula.realize_imp]
    exact imp_congr (realize_unbindZero φ v a xs) (realize_unbindZero ψ v a xs)
  | _, .all φ, v, a, xs => by
    simp only [unbindZero, BoundedFormula.realize_all]
    exact forall_congr' fun b ↦ by
      rw [realize_unbindZero φ v a (Fin.snoc xs b), fin_snoc_cons]
termination_by _ φ _ _ _ => sizeOf φ

theorem forces_unbindZero_iff {M : ZFClass.{u}} {pSet leSet : ZFSet.{u}} {k : ℕ} :
    ∀ {m : ℕ} (φ : Language.set.BoundedFormula (Fin k) (m + 1))
      (p : ZFSet.{u}) (v : Fin k → ZFSet.{u}) (σ : ZFSet.{u}) (xs : Fin m → ZFSet.{u}),
      PfaForces M pSet leSet p (unbindZero φ) (Fin.snoc v σ) xs ↔
        PfaForces M pSet leSet p φ v (Fin.cons σ xs)
  | _, .falsum, _, _, _, _ => by simp only [unbindZero, pfa_falsum]
  | _, .equal t₁ t₂, p, v, σ, xs => by
    simp only [unbindZero, pfa_equal, evalSetTerm_unbindZeroTerm]
  | _, .rel r ts, p, v, σ, xs => by
    rw [unbindZero]
    cases r
    simp only [forces_mem, evalSetTerm_unbindZeroTerm]
  | _, .imp φ ψ, p, v, σ, xs => by
    simp only [unbindZero, pfa_imp]
    exact and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ forall_congr' fun _ ↦
      imp_congr (forces_unbindZero_iff φ q v σ xs) (forces_unbindZero_iff ψ q v σ xs)
  | _, .all φ, p, v, σ, xs => by
    simp only [unbindZero, pfa_all]
    exact and_congr_right fun _ ↦ forall₂_congr fun τ _ ↦ by
      rw [forces_unbindZero_iff φ p v σ (Fin.snoc xs τ), fin_snoc_cons]
termination_by _ φ _ _ _ _ => sizeOf φ

theorem forces_unbindZero_one_iff {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {k : ℕ}
    (φ : Language.set.BoundedFormula (Fin k) 1) (v : Fin k → ZFSet.{u}) (σ : ZFSet.{u}) :
    PfaForces M pSet leSet p (unbindZero φ) (Fin.snoc v σ) default ↔
      PfaForces M pSet leSet p φ v ![σ] := by
  have hcons : Fin.cons σ (default : Fin 0 → ZFSet.{u}) = ![σ] := by
    funext i; fin_cases i; rfl
  rw [forces_unbindZero_iff, hcons]

/-- Finiteness formula `∃ n ∈ tom, ∃ f, ZFSet.IsZFInjection tS n f`. -/
def fIsFinite {k m : ℕ} (tS tom : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let n := bVar (k := k) (Fin.last m).castSucc
  let f := bVar (k := k) (Fin.last (m + 1))
  ((n.bdMem (liftT (liftT tom))) ⊓ fIsInj (liftT (liftT tS)) n f).ex.ex

/-- Proper-base membership formula `tz ∈ tQ ∨ tz ⊆ tQ`. -/
def fInBase {k m : ℕ} (tQ tz : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  tz.bdMem tQ ⊔ fSub tz tQ

/-- Nested pair membership formula `ZFSet.pair (ZFSet.pair ts tn) tz ∈ th`. -/
def fPairPairMem {k m : ℕ} (ts tn tz th : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let p := bVar (k := k) (Fin.last m)
  (fPair (liftT ts) (liftT tn) p ⊓ fPairMem p (liftT tz) (liftT th)).ex

/-- Kueker club surjection formula in 3 free vars `(0 = Q, 1 = leQ, 2 = om)` and 1 bound var
`(0 = h)`: `h` is a partial function on pairs `(s, n)` with values in `properBase Q` such that
every countable `Y ⊆ properBase Q` closed under `h` admits `(Y, Q)`-generic extensions. -/
def fClubSurjBd : Language.set.BoundedFormula (Fin 3) 1 :=
  let Q0 := fVar (k := 3) (m := 1) 0
  let le0 := fVar (k := 3) (m := 1) 1
  let om0 := fVar (k := 3) (m := 1) 2
  let h0 := bVar (k := 3) (m := 1) 0
  -- 1. Range in properBase Q: ∀ s n z, ((s, n), z) ∈ h → z ∈ Q ∨ z ⊆ Q
  let s1 := bVar (k := 3) (Fin.last 1).castSucc.castSucc
  let n1 := bVar (k := 3) (Fin.last 2).castSucc
  let z1 := bVar (k := 3) (Fin.last 3)
  let hRan :=
    ((fPairPairMem s1 n1 z1 (liftT (liftT (liftT h0)))).imp
      (fInBase (liftT (liftT (liftT Q0))) z1)).all.all.all
  -- 2. Single-valued on pairs `(s, n)`
  let s2 := bVar (k := 3) (Fin.last 1).castSucc.castSucc.castSucc
  let n2 := bVar (k := 3) (Fin.last 2).castSucc.castSucc
  let z2a := bVar (k := 3) (Fin.last 3).castSucc
  let z2b := bVar (k := 3) (Fin.last 4)
  let hFunc :=
    ((fPairPairMem s2 n2 z2a (liftT (liftT (liftT (liftT h0))))).imp <|
      (fPairPairMem s2 n2 z2b (liftT (liftT (liftT (liftT h0))))).imp <|
        z2a.bdEqual z2b).all.all.all.all
  -- 3. Closure implies genericity
  let Y := bVar (k := 3) (Fin.last 1)
  let zY := bVar (k := 3) (Fin.last 2)
  let hYbase := ((zY.bdMem (liftT Y)).imp (fInBase (liftT (liftT Q0)) zY)).all
  let hYcnt := fIsCountable Y (liftT om0)
  let s3 := bVar (k := 3) (Fin.last 2).castSucc.castSucc
  let n3 := bVar (k := 3) (Fin.last 3).castSucc
  let z3 := bVar (k := 3) (Fin.last 4)
  let hYcl :=
    ((fSub s3 (liftT (liftT (liftT Y)))).imp <|
      (fIsFinite s3 (liftT (liftT (liftT (liftT om0))))).imp <|
        (n3.bdMem (liftT (liftT (liftT (liftT om0))))).imp <|
          (fPairPairMem s3 n3 z3 (liftT (liftT (liftT (liftT h0))))).imp <|
            z3.bdMem (liftT (liftT (liftT Y)))).all.all.all
  let a := bVar (k := 3) (Fin.last 2)
  let b := bVar (k := 3) (Fin.last 3)
  let hYgen :=
    ((a.bdMem (liftT Y)).imp <| (a.bdMem (liftT (liftT Q0))).imp <|
      (b.bdMem (liftT (liftT (liftT Q0))) ⊓
        (fPairMem b (liftT a) (liftT (liftT (liftT le0))) ⊓
          fIsGenCond (liftT (liftT (liftT Q0))) (liftT (liftT (liftT le0)))
            (liftT (liftT Y)) b)).ex).all
  let hClosed := (hYbase.imp (hYcnt.imp (hYcl.imp hYgen))).all
  hRan ⊓ (hFunc ⊓ hClosed)

/-- Free-variable `Formula (Fin 4)` form of `fClubSurjBd` (`0 = Q, 1 = leQ, 2 = om, 3 = h`). -/
abbrev fClubSurj : Language.set.Formula (Fin 4) := unbindZero fClubSurjBd

/-- Evaluation witness formula in 4 free vars `(0 = Q, 1 = s, 2 = n, 3 = h)` and 1 bound var
`(0 = w)`: `(w ∈ Q ∨ w ⊆ Q) ∧ ∀ z, ((s, n), z) ∈ h → z = w`. -/
def fAppValEqBd : Language.set.BoundedFormula (Fin 4) 1 :=
  let Q0 := fVar (k := 4) (m := 1) 0
  let s0 := fVar (k := 4) (m := 1) 1
  let n0 := fVar (k := 4) (m := 1) 2
  let h0 := fVar (k := 4) (m := 1) 3
  let w0 := bVar (k := 4) (m := 1) 0
  let z := bVar (k := 4) (Fin.last 1)
  fInBase Q0 w0 ⊓
    ((fPairPairMem (liftT s0) (liftT n0) z (liftT h0)).imp (z.bdEqual (liftT w0))).all

/-- Free-variable `Formula (Fin 5)` form of `fAppValEqBd`. -/
abbrev fAppValEq : Language.set.Formula (Fin 5) := unbindZero fAppValEqBd

/-- Master condition witness formula in 4 free vars `(0 = Q, 1 = leQ, 2 = Xname, 3 = a)` and
1 bound var `(0 = b)`: `b ∈ Q ∧ (b, a) ∈ leQ ∧ IsModelGenericCond Q leQ Xname b`. -/
def fMasterWitBd : Language.set.BoundedFormula (Fin 4) 1 :=
  let Q0 := fVar (k := 4) (m := 1) 0
  let le0 := fVar (k := 4) (m := 1) 1
  let X0 := fVar (k := 4) (m := 1) 2
  let a0 := fVar (k := 4) (m := 1) 3
  let b0 := bVar (k := 4) (m := 1) 0
  b0.bdMem Q0 ⊓ (fPairMem b0 a0 le0 ⊓ fIsGenCond Q0 le0 X0 b0)

/-- Free-variable `Formula (Fin 5)` form of `fMasterWitBd`. -/
abbrev fMasterWit : Language.set.Formula (Fin 5) := unbindZero fMasterWitBd

theorem realize_fIsFinite {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tS tom : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C)
    (hom : (tom.realize (Sum.elim v xs)).1 = Ordinal.omega0.toZFSet) :
    (fIsFinite tS tom).Realize v xs ↔
      ∃ n : ℕ, ∃ f ∈ C, ZFSet.IsZFInjection (tS.realize (Sum.elim v xs)).1
        (n : Ordinal.{u}).toZFSet f := by
  simp only [fIsFinite, BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
    realize_fIsInj htr, realize_liftT, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc]
  constructor
  · rintro ⟨n, f, hn, hfinj⟩
    change n.1 ∈ (tom.realize (Sum.elim v xs)).1 at hn
    rw [hom] at hn
    obtain ⟨α, hα, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hn
    obtain ⟨m', rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨m', f.1, f.2, hEq ▸ hfinj⟩
  · rintro ⟨n, f, hfC, hfinj⟩
    have hn : (n : Ordinal.{u}).toZFSet ∈ (tom.realize (Sum.elim v xs)).1 :=
      hom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    exact ⟨⟨_, htr.mem_of_mem (tom.realize (Sum.elim v xs)).2 hn⟩, ⟨f, hfC⟩, hn, hfinj⟩

@[simp]
theorem realize_fInBase {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tQ tz : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fInBase tQ tz).Realize v xs ↔
      (tz.realize (Sum.elim v xs)).1 ∈ (tQ.realize (Sum.elim v xs)).1 ∨
        (tz.realize (Sum.elim v xs)).1 ⊆ (tQ.realize (Sum.elim v xs)).1 := by
  simp only [fInBase, BoundedFormula.realize_sup, Term.realize_bdMem, realize_fSub htr]
  exact Iff.rfl

@[simp]
theorem realize_fPairPairMem {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (ts tn tz th : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fPairPairMem ts tn tz th).Realize v xs ↔
      ZFSet.pair (ZFSet.pair (ts.realize (Sum.elim v xs)).1 (tn.realize (Sum.elim v xs)).1)
        (tz.realize (Sum.elim v xs)).1 ∈ (th.realize (Sum.elim v xs)).1 := by
  simp only [fPairPairMem, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fPair htr, realize_fPairMem htr, realize_liftT, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  constructor
  · rintro ⟨p, hpEq, hpMem⟩; exact hpEq ▸ hpMem
  · intro hmem
    have hpC := pfa_pairL_mem htr (htr.mem_of_mem (th.realize (Sum.elim v xs)).2 hmem)
    exact ⟨⟨_, hpC⟩, rfl, hmem⟩

theorem realize_fClubSurj {C : ZFClass.{u}} (htr : C.IsTransitiveClass) (v : Fin 4 → C)
    (hom : (v 2).1 = Ordinal.omega0.toZFSet) :
    fClubSurj.Realize v ↔
      (∀ s ∈ C, ∀ n ∈ C, ∀ z ∈ C,
        ZFSet.pair (ZFSet.pair s n) z ∈ (v 3).1 → z ∈ (v 0).1 ∨ z ⊆ (v 0).1) ∧
      (∀ s ∈ C, ∀ n ∈ C, ∀ z₁ ∈ C, ∀ z₂ ∈ C,
        ZFSet.pair (ZFSet.pair s n) z₁ ∈ (v 3).1 →
        ZFSet.pair (ZFSet.pair s n) z₂ ∈ (v 3).1 → z₁ = z₂) ∧
      (∀ Y ∈ C, (∀ z ∈ Y, z ∈ (v 0).1 ∨ z ⊆ (v 0).1) →
        (∃ f ∈ C, ZFSet.IsZFInjection Y Ordinal.omega0.toZFSet f) →
        (∀ s ∈ C, s ⊆ Y →
          (∃ n : ℕ, ∃ f ∈ C, ZFSet.IsZFInjection s (n : Ordinal.{u}).toZFSet f) →
          ∀ n ∈ Ordinal.omega0.toZFSet, ∀ z ∈ C,
            ZFSet.pair (ZFSet.pair s n) z ∈ (v 3).1 → z ∈ Y) →
        ∀ a ∈ Y, a ∈ (v 0).1 →
          ∃ b ∈ (v 0).1, ZFSet.pair b a ∈ (v 1).1 ∧
            IsModelGenericCond (v 0).1 (v 1).1 Y b) := by
  have hvEq : Fin.snoc (fun i : Fin 3 ↦ v i.castSucc) (v 3) = v := by
    funext i; fin_cases i <;> rfl
  have hcons : Fin.cons (v 3) (default : Fin 0 → C) = ![v 3] := by
    funext i; fin_cases i; rfl
  rw [Formula.Realize, ← hvEq, fClubSurj, realize_unbindZero, hcons]
  simp only [fClubSurjBd, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_bdMem, realize_fPairPairMem htr, realize_fInBase htr, realize_fSub htr,
    realize_fIsCountable htr, realize_fPairMem htr, realize_fIsGenCond htr, realize_liftT,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Subtype.ext_iff]
  have h1 :
      (∀ s n z : C, ZFSet.pair (ZFSet.pair s.1 n.1) z.1 ∈ (v 3).1 →
        z.1 ∈ (v 0).1 ∨ z.1 ⊆ (v 0).1) ↔
      (∀ s ∈ C, ∀ n ∈ C, ∀ z ∈ C,
        ZFSet.pair (ZFSet.pair s n) z ∈ (v 3).1 → z ∈ (v 0).1 ∨ z ⊆ (v 0).1) :=
    ⟨fun h s hs n hn z hz ↦ h ⟨s, hs⟩ ⟨n, hn⟩ ⟨z, hz⟩,
     fun h s n z ↦ h s.1 s.2 n.1 n.2 z.1 z.2⟩
  have h2 :
      (∀ s n z₁ z₂ : C, ZFSet.pair (ZFSet.pair s.1 n.1) z₁.1 ∈ (v 3).1 →
        ZFSet.pair (ZFSet.pair s.1 n.1) z₂.1 ∈ (v 3).1 → z₁.1 = z₂.1) ↔
      (∀ s ∈ C, ∀ n ∈ C, ∀ z₁ ∈ C, ∀ z₂ ∈ C,
        ZFSet.pair (ZFSet.pair s n) z₁ ∈ (v 3).1 →
        ZFSet.pair (ZFSet.pair s n) z₂ ∈ (v 3).1 → z₁ = z₂) :=
    ⟨fun h s hs n hn z₁ hz₁ z₂ hz₂ ↦
        h ⟨s, hs⟩ ⟨n, hn⟩ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩,
     fun h s n z₁ z₂ ↦ h s.1 s.2 n.1 n.2 z₁.1 z₁.2 z₂.1 z₂.2⟩
  refine and_congr h1 (and_congr h2 ?_)
  constructor
  · intro h Y hYC hYb hYcnt hYcl a haY haQ
    have hfin := fun (s : C) (n : C) (z : C) ↦
      realize_fIsFinite htr (bVar (k := 3) (Fin.last 2).castSucc.castSucc)
        (liftT (liftT (liftT (liftT (fVar (k := 3) (m := 1) 2)))))
        (fun i : Fin 3 ↦ v i.castSucc)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![v 3] ⟨Y, hYC⟩) s) n) z) (by simpa using hom)
    have hY0 := h ⟨Y, hYC⟩ (fun z hz ↦ hYb z.1 hz) (hom ▸ hYcnt)
      (fun s n z hsY hsf hn hmem ↦ by
        have hsf' := (hfin s n z).mp hsf
        change n.1 ∈ (v 2).1 at hn
        exact hYcl s.1 s.2 hsY hsf' n.1 (hom ▸ hn) z.1 z.2 hmem)
      ⟨a, htr.mem_of_mem hYC haY⟩ haY haQ
    obtain ⟨b, hbQ, hba, hgen⟩ := hY0
    exact ⟨b.1, hbQ, hba, hgen⟩
  · intro h Y hYb hYcnt hYcl a haY haQ
    have hfin := fun (s : C) (n : C) (z : C) ↦
      realize_fIsFinite htr (bVar (k := 3) (Fin.last 2).castSucc.castSucc)
        (liftT (liftT (liftT (liftT (fVar (k := 3) (m := 1) 2)))))
        (fun i : Fin 3 ↦ v i.castSucc)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![v 3] Y) s) n) z) (by simpa using hom)
    obtain ⟨b, hbQ, hba, hgen⟩ := h Y.1 Y.2
      (fun z hz ↦ hYb ⟨z, htr.mem_of_mem Y.2 hz⟩ hz) (hom ▸ hYcnt)
      (fun s hsC hsY hsf n hn z hzC hmem ↦ by
        have hnv : n ∈ (v 2).1 := hom.symm ▸ hn
        let nC : C := ⟨n, htr.mem_of_mem (v 2).2 hnv⟩
        exact hYcl ⟨s, hsC⟩ nC ⟨z, hzC⟩ hsY
          ((hfin ⟨s, hsC⟩ nC ⟨z, hzC⟩).mpr hsf) hnv hmem)
      a.1 haY haQ
    exact ⟨⟨b, htr.mem_of_mem (v 0).2 hbQ⟩, hbQ, hba, hgen⟩

theorem realize_fAppValEq {C : ZFClass.{u}} (htr : C.IsTransitiveClass) (v : Fin 5 → C) :
    fAppValEq.Realize v ↔
      ((v 4).1 ∈ (v 0).1 ∨ (v 4).1 ⊆ (v 0).1) ∧
      ∀ z ∈ C, ZFSet.pair (ZFSet.pair (v 1).1 (v 2).1) z ∈ (v 3).1 → z = (v 4).1 := by
  have hvEq : Fin.snoc (fun i : Fin 4 ↦ v i.castSucc) (v 4) = v := by
    funext i; fin_cases i <;> rfl
  rw [Formula.Realize, ← hvEq, fAppValEq, realize_unbindZero]
  simp only [fAppValEqBd, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_fInBase htr,
    realize_fPairPairMem htr, realize_liftT, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.cons_zero, Subtype.ext_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h z hzC hm ↦ h ⟨z, hzC⟩ hm, fun h z hm ↦ h z.1 z.2 hm⟩

theorem realize_fMasterWit {C : ZFClass.{u}} (htr : C.IsTransitiveClass) (v : Fin 5 → C) :
    fMasterWit.Realize v ↔
      (v 4).1 ∈ (v 0).1 ∧ ZFSet.pair (v 4).1 (v 3).1 ∈ (v 1).1 ∧
        IsModelGenericCond (v 0).1 (v 1).1 (v 2).1 (v 4).1 := by
  have hvEq : Fin.snoc (fun i : Fin 4 ↦ v i.castSucc) (v 4) = v := by
    funext i; fin_cases i <;> rfl
  rw [Formula.Realize, ← hvEq, fMasterWit, realize_unbindZero]
  simp only [fMasterWitBd, BoundedFormula.realize_inf, Term.realize_bdMem,
    realize_fPairMem htr, realize_fIsGenCond htr, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero]
  exact Iff.rfl

end ClubSurjFormulas

/-! ### 2. Ground-Model and Forced Kueker Surjections -/

section ForcedClubSurj

private lemma rank_pair_le_max (a b : ZFSet.{u}) :
    (ZFSet.pair a b).rank ≤ max a.rank b.rank + 2 := by
  refine ZFSet.subset_vonNeumann.mp fun u hu ↦ ZFSet.mem_vonNeumann.mpr ?_
  have h1 : ∀ w ∈ u, w.rank ≤ max a.rank b.rank := fun w hw ↦ by
    rcases ZFSet.mem_insert_iff.mp hu with rfl | hu'
    · rw [ZFSet.mem_singleton.mp hw]; exact le_max_left _ _
    · rw [ZFSet.mem_singleton.mp hu'] at hw
      rcases ZFSet.mem_insert_iff.mp hw with rfl | hw'
      · exact le_max_left _ _
      · rw [ZFSet.mem_singleton.mp hw']; exact le_max_right _ _
  have huLe : u.rank ≤ max a.rank b.rank + 1 := ZFSet.subset_vonNeumann.mp fun w hw ↦
    ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (h1 w hw))
  exact (Order.lt_succ_of_le huLe).trans_le (by
    rw [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two])

theorem natCast_toZFSet_eq_succIter :
    ∀ n : ℕ, (n : Ordinal.{u}).toZFSet = succIter n (∅ : ZFSet.{u})
  | 0 => by simp [succIter]
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one, succIter,
      natCast_toZFSet_eq_succIter n]

theorem isElementaryEmbedding_empty {M₀ M : ZFClass.{u}} (htr₀ : M₀.IsTransitiveClass)
    (htr : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) (he₀ : (∅ : ZFSet.{u}) ∈ M₀) : j ∅ = ∅ :=
  (uDef_isEmpty.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨∅, he₀⟩]).mp rfl

theorem forces_formula_elem_iff {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsZFModel) (hM : M.IsZFModel)
    {j : ZFSet.{u} → ZFSet.{u}} (hj : IsElementaryEmbedding M₀ M j) {k : ℕ}
    (φ : Language.set.Formula (Fin k)) (pSet leSet p : M₀) (v : Fin k → M₀) :
    PfaForces M₀ pSet.1 leSet.1 p.1 φ (fun i ↦ (v i).1) default ↔
      PfaForces M (j pSet.1) (j leSet.1) (j p.1) φ (fun i ↦ j (v i).1) default := by
  let fargs : Fin (3 + k) → M₀ := Fin.append ![pSet, leSet, p] v
  have h := (uDef_forces_formula φ).iff_of_isElementaryEmbedding hM₀ hM hj fargs
  have h0 : (fargs ⟨0, by omega⟩).1 = pSet.1 := rfl
  have h1 : (fargs ⟨1, by omega⟩).1 = leSet.1 := rfl
  have h2 : (fargs ⟨2, by omega⟩).1 = p.1 := rfl
  have hv : (fun i : Fin k ↦ (fargs ⟨3 + i.1, by omega⟩).1) = fun i ↦ (v i).1 := by
    funext i; simp [fargs, Fin.append, Fin.addCases]
  have hjv : (fun i : Fin k ↦ j (fargs ⟨3 + i.1, by omega⟩).1) = fun i ↦ j (v i).1 := by
    funext i; simp [fargs, Fin.append, Fin.addCases]
  simpa only [h0, h1, h2, hv, hjv] using h

/-- Every proper forcing `(Q, leQ, ∅)` in a `ZFC` model `M` admits a Kueker club surjection
`h ∈ M` of rank `< properSliceOrd Q` realizing `fClubSurj`. -/
theorem IsZFCModel.exists_clubSurj_of_isModelProper {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {Q leQ : ZFSet.{u}} (hProp : M.IsModelProper Q leQ ∅) :
    ∃ h : M, h.1.rank < properSliceOrd Q ∧
      fClubSurj.Realize (M := M)
        ![⟨Q, hProp.2.1⟩, ⟨leQ, hProp.2.2.1⟩,
          ⟨Ordinal.omega0.toZFSet, hM.isZFModel.pfa_omega0_mem⟩, h] := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hP, hQM, hleM, _, hPropBase⟩ := hM.isModelProper_iff_isModelProperOn_base.mp hProp
  obtain ⟨C, hCM, hC, hCgen⟩ := isModelProperOn_iff.mp hPropBase
  let B := properBase M Q
  have hBM : B ∈ M := hzf.properBase_mem hQM
  obtain ⟨g, hgM, hgFunc, hgSelf, hgMono⟩ := hM.exists_monotone_club_selector hBM hCM hC
  let I := finSubsetsM M B
  have hIM : I ∈ M := hzf.finSubsetsM_mem hBM
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  let PωB := M.powersetM (Ordinal.omega0.toZFSet.prod B)
  have hPωBM : PωB ∈ M := hzf.powersetM_mem (hrud.prod_mem hωM hBM)
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun s e ↦
    ZFSet.IsFunc Ordinal.omega0.toZFSet B e ∧
    ∃ y ∈ M, ZFSet.pair s y ∈ g ∧
      ∀ z ∈ y, ∃ n ∈ Ordinal.omega0.toZFSet, ZFSet.pair n z ∈ e
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine and_congr_right fun _ ↦
        ⟨fun ⟨y, hyM, hsy, hcov⟩ ↦ ⟨⟨y, hyM⟩, hsy, fun z hz ↦ ?_⟩,
         fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy.1, fun z hz ↦ ?_⟩⟩
      · obtain ⟨n, hnω, hnz⟩ := hcov z.1 hz
        exact ⟨⟨n, htr.mem_of_mem hωM hnω⟩, hnω, hnz⟩
      · obtain ⟨n, hnω, hnz⟩ := hy.2 ⟨z, htr.mem_of_mem y.2 hz⟩ hz
        exact ⟨n.1, hnω, hnz⟩) <|
      (((uDef_isFunc.toModelDef htr).fix ⟨Ordinal.omega0.toZFSet, hωM⟩).fix
        ⟨B, hBM⟩).relabel ![1] |>.and <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨g, hgM⟩ 1 0).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
            (uDef_pairMem.toModelDef htr).relabel ![0, 1, 4]
  have hRtot : ∀ s ∈ I, ∃ e ∈ PωB, R s e := fun s hsI ↦ by
    obtain ⟨y, hsy, _⟩ := hgFunc.2 s hsI
    have hyC : y ∈ C := (ZFSet.pair_mem_prod.mp (hgFunc.1 hsy)).2
    have hyM : y ∈ M := htr.mem_of_mem hCM hyC
    obtain ⟨hyB, hycnt⟩ := (isModelClub_iff.mp hC).1 y hyC
    let A := insert (∅ : ZFSet.{u}) y
    have hAM : A ∈ M := hrud.insert_mem hrud.empty_mem hyM
    have hAsub : A ⊆ B := fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hzy
      · exact mem_properBase_iff.mpr (.inl hP.1)
      · exact hyB hzy
    have hAcnt : M.IsModelCountable A := by
      have hEq : A = ({∅} : ZFSet.{u}) ∪ y := by ext z; simp [A]
      exact hEq ▸ hM.pfa_countable_union (hM.isModelCountable_singleton hrud.empty_mem) hycnt
    obtain ⟨e, heM, heFunc, heSurj⟩ :=
      hM.exists_surj_omega_of_isModelCountable hAcnt (ZFSet.mem_insert ∅ y)
    have heFuncB : ZFSet.IsFunc Ordinal.omega0.toZFSet B e :=
      ⟨fun w hw ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (heFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hAsub hb⟩, heFunc.2⟩
    refine ⟨e, mem_powersetM_iff.mpr ⟨heFuncB.1, heM⟩, heFuncB, y, hyM, hsy,
      fun z hz ↦ ?_⟩
    obtain ⟨n, hnz⟩ := heSurj z (ZFSet.mem_insert_iff.mpr (.inr hz))
    exact ⟨(n : Ordinal.{u}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), hnz⟩
  obtain ⟨E, hEM, hEFunc, hESpec⟩ := hM.pfa_exists_choice hIM hPωBM hRdef hRtot
  let h := ((I.prod Ordinal.omega0.toZFSet).prod B).sep fun w ↦
    ∃ s n z e : M, s.1 ∈ I ∧ n.1 ∈ Ordinal.omega0.toZFSet ∧ z.1 ∈ B ∧
      w = ZFSet.pair (ZFSet.pair s.1 n.1) z.1 ∧
      ZFSet.pair s.1 e.1 ∈ E ∧ ZFSet.pair n.1 z.1 ∈ e.1
  have hhM : h ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine exists_congr fun s ↦ exists_congr fun n ↦
        exists_congr fun z ↦ exists_congr fun e ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_left fun _ ↦ ⟨fun hEq ↦ ⟨⟨_, hrud.pair_mem s.2 n.2⟩, rfl, hEq⟩,
          fun ⟨p, hp, hEq⟩ ↦ hp ▸ hEq⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 3 ⟨I, hIM⟩).and <|
        (ModelDef.of_mem_const 2 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        (ModelDef.of_mem_const 1 ⟨B, hBM⟩).and <|
        (ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![4, 3, 0]).and
          ((uDef_isPair.toModelDef htr).relabel ![0, 2, 5])).and <|
        (mDef_pairMem_const htr ⟨E, hEM⟩ 3 0).and
        ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem (hrud.prod_mem hIM hωM) hBM)
  have hhMem : ∀ s n z, ZFSet.pair (ZFSet.pair s n) z ∈ h ↔
      s ∈ I ∧ n ∈ Ordinal.omega0.toZFSet ∧ z ∈ B ∧
        ZFSet.pair n z ∈ ZFSet.zfApp E s := by
    intro s n z
    simp only [h, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨⟨hsI, hnω⟩, hzB⟩, s', n', z', e', _, _, _, hEq, hse, hnz⟩
      obtain ⟨hsn, rfl⟩ := ZFSet.pair_injective hEq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hsn
      rw [ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hse]
      exact ⟨hsI, hnω, hzB, hnz⟩
    · rintro ⟨hsI, hnω, hzB, hnz⟩
      obtain ⟨e, hse, _⟩ := hEFunc.2 s hsI
      have heEq : ZFSet.zfApp E s = e := ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hse
      exact ⟨⟨⟨hsI, hnω⟩, hzB⟩, ⟨s, htr.mem_of_mem hIM hsI⟩,
        ⟨n, htr.mem_of_mem hωM hnω⟩,
        ⟨z, htr.mem_of_mem hBM hzB⟩, ⟨e, pfa_pairR_mem htr (htr.mem_of_mem hEM hse)⟩,
        hsI, hnω, hzB, rfl, hse, heEq ▸ hnz⟩
  have hBLe : ∀ z ∈ B, z.rank ≤ Q.rank := fun z hz ↦ by
    rcases mem_properBase_iff.mp hz with hzQ | ⟨hzsub, _⟩
    · exact (ZFSet.rank_lt_of_mem hzQ).le
    · exact ZFSet.subset_vonNeumann.mp fun y hy ↦
        ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hzsub hy))
  have hhRk : h.rank < properSliceOrd Q := by
    set μ := max Q.rank Ordinal.omega0
    have h6lt : μ + 6 < μ + 10 :=
      (add_lt_add_iff_left μ).mpr (by exact_mod_cast (by decide : (6 : ℕ) < 10))
    refine (ZFSet.subset_vonNeumann.mp fun w hw ↦ ZFSet.mem_vonNeumann.mpr ?_).trans_lt h6lt
    obtain ⟨sn, hsn, z, hz, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hw)
    obtain ⟨s, hs, n, hn, rfl⟩ := ZFSet.mem_prod.mp hsn
    have hsRk : s.rank ≤ μ + 1 := ZFSet.subset_vonNeumann.mp fun y hy ↦
      ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le
        ((hBLe y ((mem_finSubsetsM_iff.mp hs).2.1 hy)).trans (le_max_left _ _)))
    have hnRk : n.rank ≤ μ + 1 :=
      ((ZFSet.rank_lt_of_mem hn).trans_le
        (by rw [Ordinal.rank_toZFSet]; exact le_max_right _ _)).le.trans (Order.le_succ μ)
    have hsnRk : (ZFSet.pair s n).rank ≤ μ + 3 :=
      (rank_pair_le_max s n).trans <| by
        calc
          max s.rank n.rank + 2 ≤ (μ + 1) + 2 := add_le_add_left (max_le hsRk hnRk) 2
          _ = μ + 3 := by rw [add_assoc]; congr 1; exact_mod_cast (by decide : (1 : ℕ) + 2 = 3)
    have hzRk : z.rank ≤ μ + 3 :=
      ((hBLe z hz).trans (le_max_left _ _)).trans le_self_add
    have hpairRk : (ZFSet.pair (ZFSet.pair s n) z).rank ≤ μ + 5 :=
      (rank_pair_le_max _ _).trans <| by
        calc
          max (ZFSet.pair s n).rank z.rank + 2 ≤ (μ + 3) + 2 :=
            add_le_add_left (max_le hsnRk hzRk) 2
          _ = μ + 5 := by rw [add_assoc]; congr 1; exact_mod_cast (by decide : (3 : ℕ) + 2 = 5)
    exact hpairRk.trans_lt
      ((add_lt_add_iff_left μ).mpr (by exact_mod_cast (by decide : (5 : ℕ) < 6)))
  refine ⟨⟨h, hhM⟩, hhRk, (realize_fClubSurj htr _ rfl).mpr ⟨?_, ?_, ?_⟩⟩
  · intro s _ n _ z _ hmem
    rcases mem_properBase_iff.mp ((hhMem s n z).mp hmem).2.2.1 with hzQ | ⟨hzsub, _⟩
    · exact .inl hzQ
    · exact .inr hzsub
  · intro s _ n _ z₁ _ z₂ _ hm1 hm2
    obtain ⟨hsI, _, _, h1⟩ := (hhMem s n z₁).mp hm1
    obtain ⟨_, _, _, h2⟩ := (hhMem s n z₂).mp hm2
    obtain ⟨e, hse, _⟩ := hEFunc.2 s hsI
    have heEq : ZFSet.zfApp E s = e := ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hse
    have heFunc := (hESpec s hsI e hse).1
    exact heFunc.isZFPartialFunc.2 n z₁ z₂ (heEq ▸ h1) (heEq ▸ h2)
  · intro Y hYM hYb hYcnt hYcl a haY haQ
    have hYB : Y ⊆ B := fun z hz ↦ mem_properBase_iff.mpr <| by
      rcases hYb z hz with hzQ | hzsub
      · exact .inl hzQ
      · exact .inr ⟨hzsub, htr.mem_of_mem hYM hz⟩
    have hYcntM : M.IsModelCountable Y := ⟨hYM, hYcnt⟩
    have hYC : Y ∈ C := hM.mem_club_of_closed_under_monotone hBM hCM hgM hC hgFunc hgSelf hgMono
      hYB hYcntM fun s hsI hsY ↦ fun z hzgs ↦ by
        obtain ⟨hsM, _, hfin⟩ := mem_finSubsetsM_iff.mp hsI
        obtain ⟨e, hse, _⟩ := hEFunc.2 s hsI
        have heEq : ZFSet.zfApp E s = e := ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hse
        obtain ⟨_, y, _, hsy, hySurj⟩ := hESpec s hsI e hse
        have hyEq : ZFSet.zfApp g s = y := ZFSet.zfApp_eq_of_pair_mem hgFunc.isZFPartialFunc hsy
        have hyC := (ZFSet.pair_mem_prod.mp (hgFunc.1 hsy)).2
        have hzM : z ∈ M := htr.mem_of_mem (htr.mem_of_mem hCM hyC) (hyEq ▸ hzgs)
        obtain ⟨n, hnω, hnz⟩ := hySurj z (hyEq ▸ hzgs)
        have hzB : z ∈ B := (isModelClub_iff.mp hC).1 y hyC |>.1 (hyEq ▸ hzgs)
        exact hYcl s hsM hsY hfin n hnω z hzM
          ((hhMem s n z).mpr ⟨hsI, hnω, hzB, heEq.symm ▸ hnz⟩)
    exact hCgen Y hYC a haY haQ

private lemma succIter_mem_of_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed) :
    ∀ (n : ℕ) {x : ZFSet.{u}}, x ∈ M → succIter n x ∈ M
  | 0, _, hx => hx
  | n + 1, _, hx => hrud.insert_mem (succIter_mem_of_mem hrud n hx) (succIter_mem_of_mem hrud n hx)

/-- Every forced-proper name poset `(Q, leDot)` over `P` admits a `P`-name
`hDot ∈ nameSlice M pSet (properSliceOrd Q)` forced by `∅` to satisfy `fClubSurj`. -/
theorem IsForcedProper.exists_clubSurjName {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (hleDotM : leDot ∈ M) (hFP : IsForcedProper M pSet leSet Q leDot) :
    ∃ hDot ∈ nameSlice M pSet (properSliceOrd Q),
      PfaForces M pSet leSet ∅ fClubSurj
        ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot]
        default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let δ : Ordinal.{u} := max Q.rank Ordinal.omega0 + 9
  have hδ1 : δ + 1 = properSliceOrd Q := by
    have h91 : (9 : Ordinal.{u}) + 1 = 10 := by
      rw [← Nat.cast_ofNat (n := 9), ← Nat.cast_one, ← Nat.cast_add]; rfl
    exact (add_assoc (max Q.rank Ordinal.omega0) 9 1).trans (congrArg _ h91)
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hUM : Q ∪ Ordinal.omega0.toZFSet ∈ M := hrud.union_mem hQM hωM
  have hsM : properSliceSet Q ∈ M := by
    rw [properSliceSet_eq_succIter hQ]
    exact succIter_mem_of_mem hrud 10 hUM
  have hδM : δ.toZFSet ∈ M :=
    hzf.ord_mem_of_lt (Order.lt_succ δ) (by rw [Order.succ_eq_add_one, hδ1]; exact hsM)
  have hKM : nameSlice M pSet (properSliceOrd Q) ∈ M := hzf.nameSlice_mem hpM hsM
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hcωM : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem hωM
  let v : Fin 3 → M := ![⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨leDot, hleDotM⟩,
    ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcωM⟩]
  have hdense : ∀ u ∈ pSet, ∃ r ∈ pSet, ZFSet.pair r u ∈ leSet ∧
      ∃ σ ∈ nameSlice M pSet (δ + 1),
        PfaForces M pSet leSet r fClubSurjBd (fun a ↦ (v a).1) ![σ] := by
    intro u hu
    let tuple : Fin 12 → M :=
      ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩,
        ⟨u, htr.mem_of_mem hpM hu⟩, ⟨Ordinal.omega0.toZFSet, hωM⟩,
        ⟨Q ∪ Ordinal.omega0.toZFSet, hUM⟩, ⟨properSliceSet Q, hsM⟩,
        ⟨nameSlice M pSet (properSliceOrd Q), hKM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩,
        ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcωM⟩, ⟨∅, hrud.empty_mem⟩]
    obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    let pre : Fin 12 → M₀ := fun idx ↦
      ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
    have hpre : ∀ idx, j (pre idx).1 = (tuple idx).1 := fun idx ↦
      (Classical.choose_spec (hcov idx)).2
    have hje : j ∅ = ∅ :=
      isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
    have hP₀ : ZFSet.IsZFForcingPoset (pre 0).1 (pre 1).1 ∅ :=
      (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
        (by simpa [tuple, hpre 0, hpre 1, hje] using hP)
    have hu₀ : (pre 4).1 ∈ (pre 0).1 :=
      ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 4, pre 0]).mpr
        (by simpa [tuple, hpre 4, hpre 0] using hu)
    have hQ₀Ord : (pre 2).1.IsOrdinal :=
      (uDef_isOrd.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2]).mpr
        (by simpa [tuple, hpre 2] using hQ)
    have hω₀ : (pre 5).1 = Ordinal.omega0.toZFSet :=
      (uDef_isOmega.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 5]).mpr
        (by simpa [tuple] using hpre 5)
    have hU₀ : (pre 6).1 = (pre 2).1 ∪ Ordinal.omega0.toZFSet := by
      have h := (uDef_isUnion.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 2, pre 5, pre 6]).mpr (by simp [tuple, hpre 2, hpre 5, hpre 6])
      exact hω₀ ▸ h
    have hs₀ : (pre 7).1 = properSliceSet (pre 2).1 := by
      rw [properSliceSet_eq_succIter hQ₀Ord, ← hU₀]
      exact (uDef_succIter 10 |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 6, pre 7]).mpr
        (by simpa [tuple, hpre 6, hpre 7] using properSliceSet_eq_succIter hQ)
    have hK₀ : (pre 8).1 = nameSlice M₀ (pre 0).1 (properSliceOrd (pre 2).1) := by
      have hNS0 : M.HasNameSlice pSet (properSliceSet Q) (nameSlice M pSet (properSliceOrd Q)) :=
        (hasNameSlice_iff_eq hzf hpM hsM).mpr rfl
      have hNS := (uDef_hasNameSlice.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 7, pre 8]).mpr (by simpa [tuple, hpre 0, hpre 7, hpre 8] using hNS0)
      have hs₀M : properSliceSet (pre 2).1 ∈ M₀ := hs₀ ▸ (pre 7).2
      have hNS' : M₀.HasNameSlice (pre 0).1 (properSliceSet (pre 2).1) (pre 8).1 := hs₀ ▸ hNS
      exact (hasNameSlice_iff_eq hzf₀ (pre 0).2 hs₀M).mp hNS'
    have hcQ₀ : (pre 9).1 = ZFSet.checkName ∅ (pre 2).1 :=
      (hasCheckName_iff_eq hzf₀ (pre 2).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 9]).mpr
          (by simpa [tuple, hpre 2, hpre 9] using (hasCheckName_iff_eq hzf hQM).mpr rfl)
    have hcω₀ : (pre 10).1 = ZFSet.checkName ∅ Ordinal.omega0.toZFSet := by
      have hc := (hasCheckName_iff_eq hzf₀ (pre 5).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 5, pre 10]).mpr
          (by simpa [tuple, hpre 5, hpre 10] using (hasCheckName_iff_eq hzf hωM).mpr rfl)
      exact hω₀ ▸ hc
    have hFP₀ : IsForcedProper M₀ (pre 0).1 (pre 1).1 (pre 2).1 (pre 3).1 :=
      (isClassForcedProper_iff_isForcedProper hzf₀ (pre 0).2 (pre 1).2 (pre 2).2 (pre 3).2).mp <|
        (uDef_isClassForcedProper.iff_of_isElementaryEmbedding htr₀ htr hj
          ![pre 0, pre 1, pre 2, pre 3]).mpr
          (by simpa [tuple, hpre 0, hpre 1, hpre 2, hpre 3] using
            (isClassForcedProper_iff_isForcedProper hzf hpM hleM hQM hleDotM).mpr hFP)
    obtain ⟨G₀, hu₀G, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hu₀
    have hN : (M₀.genericExtension G₀).IsZFCModel :=
      genericExtension_isZFCModel hM₀ hP₀ (pre 0).2 (pre 1).2 hG₀
    have hPropN :=
      hFP₀.isModelProper_nameVal hM₀ hP₀ (pre 0).2 (pre 1).2 (pre 2).2 (pre 3).2 hG₀
    obtain ⟨h, hhRk, hhReal⟩ := hN.exists_clubSurj_of_isModelProper hPropN
    have hhSlice : h.1 ∈ rankSlice (M₀.genericExtension G₀) (properSliceOrd (pre 2).1) :=
      mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hhRk, h.2⟩
    have hnvEq := nameVal_nameSlice_prod_singleton hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀
      (hs₀ ▸ (pre 7).2)
    rw [← hnvEq] at hhSlice
    obtain ⟨hDot₀, _, _, hpair, hhVal⟩ := ZFSet.mem_nameVal_iff.mp hhSlice
    have hhDot₀K : hDot₀ ∈ nameSlice M₀ (pre 0).1 (properSliceOrd (pre 2).1) :=
      (ZFSet.pair_mem_prod.mp hpair).1
    have hhDot₀M : hDot₀ ∈ M₀ := htr₀.mem_of_mem (hK₀ ▸ (pre 8).2) hhDot₀K
    let v₀ : Fin 4 → M₀ := ![pre 9, pre 3, pre 10, ⟨hDot₀, hhDot₀M⟩]
    have hv₀Val : (fun i : Fin 4 ↦ (⟨ZFSet.nameVal G₀ (v₀ i).1,
        ⟨(v₀ i).1, (v₀ i).2, rfl⟩⟩ : M₀.genericExtension G₀)) =
        ![⟨(pre 2).1, hPropN.2.1⟩, ⟨ZFSet.nameVal G₀ (pre 3).1, hPropN.2.2.1⟩,
          ⟨Ordinal.omega0.toZFSet, hN.isZFModel.pfa_omega0_mem⟩, h] := by
      funext i; fin_cases i
      · exact Subtype.ext (by simp [v₀, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1])
      · exact Subtype.ext (by simp [v₀])
      · exact Subtype.ext (by simp [v₀, hcω₀, ZFSet.nameVal_checkName hG₀.2.1])
      · exact Subtype.ext (by simp [v₀, hhVal])
    obtain ⟨r₀, hr₀G, hFor₀⟩ :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₀ fClubSurj).mp
        (hv₀Val.symm ▸ hhReal)
    obtain ⟨r', hr'G, hr'u, hr'r₀⟩ := hG₀.2.2.2.1 (pre 4).1 hu₀G r₀ hr₀G
    have hr'P : r' ∈ (pre 0).1 := hG₀.1 r' hr'G
    have hr'M : r' ∈ M₀ := htr₀.mem_of_mem (pre 0).2 hr'P
    have hFor' : PfaForces M₀ (pre 0).1 (pre 1).1 r' fClubSurj (fun i ↦ (v₀ i).1) default :=
      hFor₀.mono hP₀ hr'P hr'r₀
    have hForM :=
      (forces_formula_elem_iff hzf₀ hzf hj fClubSurj (pre 0) (pre 1) ⟨r', hr'M⟩ v₀).mp hFor'
    have hjrP : j r' ∈ pSet := by
      have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨r', hr'M⟩, pre 0]).mp hr'P
      simpa [tuple, hpre 0] using h
    have hjru : ZFSet.pair (j r') u ∈ leSet := by
      have h := (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨r', hr'M⟩, pre 4, pre 1]).mp hr'u
      simpa [tuple, hpre 4, hpre 1] using h
    have hjhK : j hDot₀ ∈ nameSlice M pSet (δ + 1) := by
      rw [hδ1]
      have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨hDot₀, hhDot₀M⟩, pre 8]).mp
        (hK₀.symm ▸ hhDot₀K)
      simpa [tuple, hpre 8] using h
    have hvM : (fun i : Fin 4 ↦ j (v₀ i).1) = Fin.snoc (fun a ↦ (v a).1) (j hDot₀) := by
      funext i; fin_cases i
      · exact hpre 9
      · exact hpre 3
      · exact hpre 10
      · rfl
    have hForM' : PfaForces M pSet leSet (j r') fClubSurj
        (Fin.snoc (fun a ↦ (v a).1) (j hDot₀)) default := by
      simpa [tuple, hpre 0, hpre 1, hvM] using hForM
    exact ⟨j r', hjrP, hjru, j hDot₀, hjhK,
      (forces_unbindZero_one_iff fClubSurjBd _ _).mp hForM'⟩
  obtain ⟨hDot, hhDotK, hFor⟩ :=
    hM.exists_nameSlice_succ_witness hP hpM hleM hδM v fClubSurjBd hdense
  have hsnoc : Fin.snoc (fun a ↦ (v a).1) hDot =
      ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot] := by
    funext i; fin_cases i <;> rfl
  exact ⟨hDot, hδ1 ▸ hhDotK, hsnoc ▸ (forces_unbindZero_one_iff fClubSurjBd _ _).mpr hFor⟩

/-- For any forced Kueker club surjection `hDot`, any name `sDot ∈ M`, and any `n : ℕ`, there
exists a witness `wDot ∈ nameSlice M pSet (Q.rank + 1)` forced by `∅` to lie in `properBase Q`
and equal any `z` with `((sDot, check n), z) ∈ hDot`. -/
theorem IsZFCModel.exists_clubSurjAppName {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot hDot sDot : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (hleDotM : leDot ∈ M) (hhDotM : hDot ∈ M) (hsDotM : sDot ∈ M) (n : ℕ)
    (hFor : PfaForces M pSet leSet ∅ fClubSurj
      ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot] default) :
    ∃ wDot ∈ nameSlice M pSet (Q.rank + 1),
      PfaForces M pSet leSet ∅ fAppValEq
        ![ZFSet.checkName ∅ Q, sDot, ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet,
          hDot, wDot] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hQrkM : Q.rank.toZFSet ∈ M := by rw [hQ.toZFSet_rank_eq]; exact hQM
  have hQ1Eq : (Q.rank + 1).toZFSet = insert Q Q := by
    rw [Ordinal.toZFSet_add_one, hQ.toZFSet_rank_eq]
  have hQ1M : (Q.rank + 1).toZFSet ∈ M := hQ1Eq.symm ▸ hrud.insert_mem hQM hQM
  have hKM : nameSlice M pSet (Q.rank + 1) ∈ M := hzf.nameSlice_mem hpM hQ1M
  have hnM : (n : Ordinal.{u}).toZFSet ∈ M :=
    htr.mem_of_mem hωM (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hcωM : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem hωM
  have hcnM : ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem hnM
  let v : Fin 4 → M := ![⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨sDot, hsDotM⟩,
    ⟨ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, hcnM⟩, ⟨hDot, hhDotM⟩]
  have hdense : ∀ u ∈ pSet, ∃ r ∈ pSet, ZFSet.pair r u ∈ leSet ∧
      ∃ σ ∈ nameSlice M pSet (Q.rank + 1),
        PfaForces M pSet leSet r fAppValEqBd (fun a ↦ (v a).1) ![σ] := by
    intro u hu
    let tuple : Fin 14 → M :=
      ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩,
        ⟨hDot, hhDotM⟩, ⟨sDot, hsDotM⟩, ⟨u, htr.mem_of_mem hpM hu⟩,
        ⟨Ordinal.omega0.toZFSet, hωM⟩, ⟨insert Q Q, hrud.insert_mem hQM hQM⟩,
        ⟨nameSlice M pSet (Q.rank + 1), hKM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩,
        ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcωM⟩,
        ⟨(n : Ordinal.{u}).toZFSet, hnM⟩,
        ⟨ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, hcnM⟩]
    obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    let pre : Fin 14 → M₀ := fun idx ↦
      ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
    have hpre : ∀ idx, j (pre idx).1 = (tuple idx).1 := fun idx ↦
      (Classical.choose_spec (hcov idx)).2
    have hje : j ∅ = ∅ :=
      isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
    have hP₀ : ZFSet.IsZFForcingPoset (pre 0).1 (pre 1).1 ∅ :=
      (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
        (by simpa [tuple, hpre 0, hpre 1, hje] using hP)
    have hu₀ : (pre 6).1 ∈ (pre 0).1 :=
      ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 6, pre 0]).mpr
        (by simpa [tuple, hpre 6, hpre 0] using hu)
    have hQ₀Ord : (pre 2).1.IsOrdinal :=
      (uDef_isOrd.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2]).mpr
        (by simpa [tuple, hpre 2] using hQ)
    have hω₀ : (pre 7).1 = Ordinal.omega0.toZFSet :=
      (uDef_isOmega.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 7]).mpr
        (by simpa [tuple] using hpre 7)
    have hQ₀1 : (pre 8).1 = ((pre 2).1.rank + 1).toZFSet := by
      rw [Ordinal.toZFSet_add_one, hQ₀Ord.toZFSet_rank_eq]
      exact (uDef_isInsert.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 2, pre 8]).mpr
        (by simp [tuple, hpre 2, hpre 8])
    have hK₀ : (pre 9).1 = nameSlice M₀ (pre 0).1 ((pre 2).1.rank + 1) := by
      have hNS0 : M.HasNameSlice pSet (insert Q Q) (nameSlice M pSet (Q.rank + 1)) :=
        hQ1Eq ▸ (hasNameSlice_iff_eq hzf hpM hQ1M).mpr rfl
      have hNS := (uDef_hasNameSlice.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 8, pre 9]).mpr (by simpa [tuple, hpre 0, hpre 8, hpre 9] using hNS0)
      have hEq := hNS.eq htr₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hEq
      rw [hQ₀1, Ordinal.rank_toZFSet] at hEq
      exact hEq
    have hcQ₀ : (pre 10).1 = ZFSet.checkName ∅ (pre 2).1 :=
      (hasCheckName_iff_eq hzf₀ (pre 2).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 10]).mpr
          (by simpa [tuple, hpre 2, hpre 10] using (hasCheckName_iff_eq hzf hQM).mpr rfl)
    have hcω₀ : (pre 11).1 = ZFSet.checkName ∅ Ordinal.omega0.toZFSet := by
      have hc := (hasCheckName_iff_eq hzf₀ (pre 7).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 7, pre 11]).mpr
          (by simpa [tuple, hpre 7, hpre 11] using (hasCheckName_iff_eq hzf hωM).mpr rfl)
      exact hω₀ ▸ hc
    have hn₀ : (pre 12).1 = (n : Ordinal.{u}).toZFSet := by
      rw [natCast_toZFSet_eq_succIter n]
      exact (uDef_succIter n |>.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩, pre 12]).mpr
        (by simpa [tuple, hje, hpre 12] using natCast_toZFSet_eq_succIter n)
    have hcn₀ : (pre 13).1 = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet := by
      have hc := (hasCheckName_iff_eq hzf₀ (pre 12).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 12, pre 13]).mpr
          (by simpa [tuple, hpre 12, hpre 13] using (hasCheckName_iff_eq hzf hnM).mpr rfl)
      exact hn₀ ▸ hc
    let vc₀ : Fin 4 → M₀ := ![pre 10, pre 3, pre 11, pre 4]
    have hFor₀ :
        PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fClubSurj (fun i ↦ (vc₀ i).1) default := by
      have hjv0 : (fun i : Fin 4 ↦ j (vc₀ i).1) =
          ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot] := by
        funext i; fin_cases i
        · simpa [vc₀, tuple] using hpre 10
        · simpa [vc₀, tuple] using hpre 3
        · simpa [vc₀, tuple] using hpre 11
        · simpa [vc₀, tuple] using hpre 4
      exact (forces_formula_elem_iff hzf₀ hzf hj fClubSurj (pre 0) (pre 1)
        ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩ vc₀).mpr
        (by simpa [tuple, hpre 0, hpre 1, hje, hjv0] using hFor)
    obtain ⟨G₀, hu₀G, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hu₀
    have hN : (M₀.genericExtension G₀).IsZFCModel :=
      genericExtension_isZFCModel hM₀ hP₀ (pre 0).2 (pre 1).2 hG₀
    have htrN := hN.isZFModel.isTransitiveClass
    have hQ₀N : (pre 2).1 ∈ M₀.genericExtension G₀ :=
      ⟨(pre 10).1, (pre 10).2, by rw [hcQ₀, ZFSet.nameVal_checkName hG₀.2.1]⟩
    have hω₀N : Ordinal.omega0.toZFSet ∈ M₀.genericExtension G₀ :=
      ⟨(pre 11).1, (pre 11).2, by rw [hcω₀, ZFSet.nameVal_checkName hG₀.2.1]⟩
    have hClubReal : fClubSurj.Realize (M := M₀.genericExtension G₀)
        ![⟨(pre 2).1, hQ₀N⟩,
          ⟨ZFSet.nameVal G₀ (pre 3).1, ⟨(pre 3).1, (pre 3).2, rfl⟩⟩,
          ⟨Ordinal.omega0.toZFSet, hω₀N⟩,
          ⟨ZFSet.nameVal G₀ (pre 4).1, ⟨(pre 4).1, (pre 4).2, rfl⟩⟩] := by
      have hT := (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀
        vc₀ fClubSurj).mpr ⟨∅, hG₀.2.1, hFor₀⟩
      have hvEq : (fun i : Fin 4 ↦ (⟨ZFSet.nameVal G₀ (vc₀ i).1,
          ⟨(vc₀ i).1, (vc₀ i).2, rfl⟩⟩ : M₀.genericExtension G₀)) =
          ![⟨(pre 2).1, hQ₀N⟩,
            ⟨ZFSet.nameVal G₀ (pre 3).1, ⟨(pre 3).1, (pre 3).2, rfl⟩⟩,
            ⟨Ordinal.omega0.toZFSet, hω₀N⟩,
            ⟨ZFSet.nameVal G₀ (pre 4).1, ⟨(pre 4).1, (pre 4).2, rfl⟩⟩] := by
        funext i; fin_cases i
        · exact Subtype.ext (by simp [vc₀, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1])
        · rfl
        · exact Subtype.ext (by simp [vc₀, hcω₀, ZFSet.nameVal_checkName hG₀.2.1])
        · rfl
      exact hvEq ▸ hT
    obtain ⟨hCRan, hCFunc, _⟩ := (realize_fClubSurj htrN _ rfl).mp hClubReal
    set sV := ZFSet.nameVal G₀ (pre 5).1
    set hV := ZFSet.nameVal G₀ (pre 4).1
    have hsVN : sV ∈ M₀.genericExtension G₀ := ⟨(pre 5).1, (pre 5).2, rfl⟩
    have hnVN : (n : Ordinal.{u}).toZFSet ∈ M₀.genericExtension G₀ :=
      ⟨(pre 13).1, (pre 13).2, by rw [hcn₀, ZFSet.nameVal_checkName hG₀.2.1]⟩
    have hexW : ∃ w ∈ M₀.genericExtension G₀, w.rank < (pre 2).1.rank + 1 ∧
        (w ∈ (pre 2).1 ∨ w ⊆ (pre 2).1) ∧
        ∀ z ∈ M₀.genericExtension G₀,
          ZFSet.pair (ZFSet.pair sV (n : Ordinal.{u}).toZFSet) z ∈ hV → z = w := by
      by_cases hex : ∃ z ∈ M₀.genericExtension G₀,
          ZFSet.pair (ZFSet.pair sV (n : Ordinal.{u}).toZFSet) z ∈ hV
      · obtain ⟨w, hwN, hwm⟩ := hex
        have hwBase : w ∈ (pre 2).1 ∨ w ⊆ (pre 2).1 := hCRan sV hsVN _ hnVN w hwN hwm
        have hwRk : w.rank < (pre 2).1.rank + 1 := Order.lt_succ_of_le <| by
          rcases hwBase with hwQ | hwSub
          · exact (ZFSet.rank_lt_of_mem hwQ).le
          · exact ZFSet.subset_vonNeumann.mp fun y hy ↦
              ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hwSub hy))
        exact ⟨w, hwN, hwRk, hwBase,
          fun z hzN hzm ↦ hCFunc sV hsVN _ hnVN z hzN w hwN hzm hwm⟩
      · refine ⟨∅, hN.isZFModel.isRudimentaryClosed.empty_mem, ?_,
          .inr (fun _ h ↦ (ZFSet.notMem_empty _ h).elim),
          fun z hzN hzm ↦ (hex ⟨z, hzN, hzm⟩).elim⟩
        rw [ZFSet.rank_empty, ← Order.succ_eq_add_one]
        exact Order.lt_succ_of_le (bot_le : (0 : Ordinal.{u}) ≤ _)
    obtain ⟨w, hwN, hwRk, hwBase, hwUniq⟩ := hexW
    have hwSlice : w ∈ rankSlice (M₀.genericExtension G₀) ((pre 2).1.rank + 1) :=
      mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hwRk, hwN⟩
    have hnvEq := nameVal_nameSlice_prod_singleton hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀
      (hQ₀1 ▸ (pre 8).2)
    rw [← hnvEq] at hwSlice
    obtain ⟨wDot₀, _, _, hpair, hwVal⟩ := ZFSet.mem_nameVal_iff.mp hwSlice
    have hwDot₀K : wDot₀ ∈ nameSlice M₀ (pre 0).1 ((pre 2).1.rank + 1) :=
      (ZFSet.pair_mem_prod.mp hpair).1
    have hwDot₀M : wDot₀ ∈ M₀ := htr₀.mem_of_mem (hK₀ ▸ (pre 9).2) hwDot₀K
    let v₀ : Fin 5 → M₀ := ![pre 10, pre 5, pre 13, pre 4, ⟨wDot₀, hwDot₀M⟩]
    have hRealW : fAppValEq.Realize (M := M₀.genericExtension G₀)
        (fun i ↦ ⟨ZFSet.nameVal G₀ (v₀ i).1, ⟨(v₀ i).1, (v₀ i).2, rfl⟩⟩) := by
      refine (realize_fAppValEq htrN _).mpr ⟨?_, ?_⟩
      · simpa [v₀, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1, hwVal] using hwBase
      · intro z hzN hzm
        have hzm' : ZFSet.pair (ZFSet.pair sV (n : Ordinal.{u}).toZFSet) z ∈ hV := by
          simpa [v₀, sV, hV, hcn₀, ZFSet.nameVal_checkName hG₀.2.1] using hzm
        simpa [v₀, hwVal] using hwUniq z hzN hzm'
    obtain ⟨r₀, hr₀G, hForR₀⟩ :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₀ fAppValEq).mp hRealW
    obtain ⟨r', hr'G, hr'u, hr'r₀⟩ := hG₀.2.2.2.1 (pre 6).1 hu₀G r₀ hr₀G
    have hr'P : r' ∈ (pre 0).1 := hG₀.1 r' hr'G
    have hr'M : r' ∈ M₀ := htr₀.mem_of_mem (pre 0).2 hr'P
    have hFor' : PfaForces M₀ (pre 0).1 (pre 1).1 r' fAppValEq (fun i ↦ (v₀ i).1) default :=
      hForR₀.mono hP₀ hr'P hr'r₀
    have hForM :=
      (forces_formula_elem_iff hzf₀ hzf hj fAppValEq (pre 0) (pre 1) ⟨r', hr'M⟩ v₀).mp hFor'
    have hjrP : j r' ∈ pSet := by
      have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨r', hr'M⟩, pre 0]).mp hr'P
      simpa [tuple, hpre 0] using h
    have hjru : ZFSet.pair (j r') u ∈ leSet := by
      have h := (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨r', hr'M⟩, pre 6, pre 1]).mp hr'u
      simpa [tuple, hpre 6, hpre 1] using h
    have hjwK : j wDot₀ ∈ nameSlice M pSet (Q.rank + 1) := by
      have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨wDot₀, hwDot₀M⟩, pre 9]).mp
        (hK₀.symm ▸ hwDot₀K)
      simpa [tuple, hpre 9] using h
    have hvM : (fun i : Fin 5 ↦ j (v₀ i).1) = Fin.snoc (fun a ↦ (v a).1) (j wDot₀) := by
      funext i; fin_cases i
      · exact hpre 10
      · exact hpre 5
      · exact hpre 13
      · exact hpre 4
      · rfl
    have hForM' : PfaForces M pSet leSet (j r') fAppValEq
        (Fin.snoc (fun a ↦ (v a).1) (j wDot₀)) default := by
      simpa [tuple, hpre 0, hpre 1, hvM] using hForM
    exact ⟨j r', hjrP, hjru, j wDot₀, hjwK,
      (forces_unbindZero_one_iff fAppValEqBd _ _).mp hForM'⟩
  obtain ⟨wDot, hwDotK, hForW⟩ :=
    hM.exists_nameSlice_succ_witness hP hpM hleM hQrkM v fAppValEqBd hdense
  have hsnoc : Fin.snoc (fun a ↦ (v a).1) wDot =
      ![ZFSet.checkName ∅ Q, sDot, ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet,
        hDot, wDot] := by
    funext i; fin_cases i <;> rfl
  exact ⟨wDot, hwDotK, hsnoc ▸ (forces_unbindZero_one_iff fAppValEqBd _ _).mpr hForW⟩

end ForcedClubSurj

end ZFClass

