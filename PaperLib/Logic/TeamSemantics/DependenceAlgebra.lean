module

public import PaperLib.Logic.TeamSemantics.DependenceSyntax

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Atoms.Finite

/-!
# Dependence Algebras $\mathsf{DA}$ and Nakov–Quadrellaro Algebraic Completeness

Variety $\mathsf{DA} = \mathbb{V}(\mathsf{InqBAlg}^\otimes_{\mathrm{FRSI}})$ of dependence
algebras (`IsFiniteRSIInqBTensorAlgebra`, `IsInDA`), finite regularly generated subdirectly
irreducible $\mathtt{ND}$-algebra classification (`exists_orderIso_teamDownset_of_finite_rfsi_nd`),
unconditional negative soundness (`DepFormula.dnaValid_of_mem_inqBTensor`), membership of regularly
generated $\mathsf{InqB}^\otimes$-algebras in $\mathsf{DA}$ (`isInDA_of_isRegularlyGenerated`),
Nakov–Quadrellaro algebraic completeness of $\mathsf{InqB}^\otimes$ over $\mathsf{DA}$
(`mem_inqBTensor_iff_forall_inDA_dnaValid`), and nontrivial positive/negative witnesses.

## Main declarations

- Algebraic validity & variety: `DepFormula.eval`, `DepFormula.DnaValid`, `DepFormula.Valid`,
  `DepFormula.EqValid`, `DepFormula.dnaValid_iff_eqValid_dnaTrans_top`,
  `IsFiniteRSIInqBTensorAlgebra`, `IsInDA`, `TeamDownset.isFiniteRSI_fin`.
- Completeness & representation: `exists_orderIso_teamDownset_of_finite_rfsi_nd`,
  `DepFormula.dnaValid_of_mem_inqBTensor`, `mem_inqBTensor_iff_forall_frsi_dnaValid`,
  `mem_inqBTensor_iff_forall_inDA_dnaValid`, `isInDA_of_isRegularlyGenerated`,
  `TeamDownset.isInDA`, `IsInDA.tensorOp_assoc`, `IsInDA.tensorOp_bot_right`.
- Witnesses & sharpness: `isInDA_bool`, `isInDA_teamDownset_fin_two`,
  `not_dnaValid_em_teamDownset_fin_two`, `exists_noncomm_tensor_op_teamDownset_fin_two`.
-/

@[expose] public section

/-! ### Variety $\mathsf{DA}$ and Nakov–Quadrellaro Algebraic Completeness -/

section AlgebraicCompleteness

namespace DepFormula
variable {P : Type*}

/-- Algebraic evaluation of `φ : DepFormula P` in any `InqBTensorAlgebra A`. -/
abbrev eval {A : Type*} [InqBTensorAlgebra A] (v : P → A) (φ : DepFormula P) : A :=
  φ.evalWithOp InqBTensorAlgebra.tensorOp v

lemma eval_congr {A : Type*} [InqBTensorAlgebra A] {v₁ v₂ : P → A}
    {φ : DepFormula P} (h : ∀ p ∈ φ.varSet, v₁ p = v₂ p) : φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p) | bot | top => rfl
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ (· ⊓ ·) (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | tensor _ _ ih₁ ih₂ =>
    exact congrArg₂ InqBTensorAlgebra.tensorOp
      (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ (· ⊔ ·) (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  | imp _ _ ih₁ ih₂ =>
    exact congrArg₂ (· ⇨ ·) (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))

@[simp, grind =] theorem eval_map {Q A : Type*} [InqBTensorAlgebra A] (f : P → Q) (v : Q → A)
    (φ : DepFormula P) : (φ.map f).eval v = φ.eval (v ∘ f) := by induction φ <;> simp [eval, *]

@[simp, grind =] theorem eval_bind {Q A : Type*} [InqBTensorAlgebra A] (σ : P → DepFormula Q)
    (v : Q → A) (φ : DepFormula P) : (φ.bind σ).eval v = φ.eval (fun p ↦ (σ p).eval v) := by
  induction φ <;> simp [eval, *]

@[simp, grind =] theorem eval_dnaTrans {A : Type*} [InqBTensorAlgebra A] (v : P → A)
    (φ : DepFormula P) : φ.dnaTrans.eval v = φ.eval (fun p ↦ (v p)ᶜ) := by
  rw [dnaTrans_def, eval_bind]; exact eval_congr fun p _ ↦ by simp [eval]

theorem eval_biimp_eq_top_iff {A : Type*} [InqBTensorAlgebra A] (v : P → A)
    (φ ψ : DepFormula P) : (φ.biimp ψ).eval v = ⊤ ↔ φ.eval v = ψ.eval v := by
  rw [biimp_def, eval, evalWithOp_and, evalWithOp_imp, evalWithOp_imp, inf_eq_top_iff,
    himp_eq_top_iff, himp_eq_top_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

theorem map_eval_of_isInqBTensorHom {A B : Type*} [InqBTensorAlgebra A] [InqBTensorAlgebra B]
    {f : A → B} (hf : IsInqBTensorHom f) (v : P → A) (φ : DepFormula P) :
    f (φ.eval v) = φ.eval (f ∘ v) := by
  induction φ with
  | var _ => rfl | bot => exact hf.1.map_bot | top => exact hf.1.map_top
  | and _ _ ih₁ ih₂ => exact (hf.1.map_inf _ _).trans (congrArg₂ (· ⊓ ·) ih₁ ih₂)
  | tensor _ _ ih₁ ih₂ => exact (hf.2 _ _).trans (congrArg₂ InqBTensorAlgebra.tensorOp ih₁ ih₂)
  | or _ _ ih₁ ih₂ => exact (hf.1.map_sup _ _).trans (congrArg₂ (· ⊔ ·) ih₁ ih₂)
  | imp _ _ ih₁ ih₂ => exact (hf.1.map_himp _ _).trans (congrArg₂ (· ⇨ ·) ih₁ ih₂)

/-- Negative ($\mathsf{DNA}$) validity of `φ : DepFormula P` in an `InqBTensorAlgebra A`. -/
def DnaValid (A : Type*) [InqBTensorAlgebra A] (φ : DepFormula P) : Prop :=
  ∀ v : P → A, IsNegativeValuation v → φ.eval v = ⊤

lemma dnaValid_def (A : Type*) [InqBTensorAlgebra A] (φ : DepFormula P) :
    DnaValid A φ = ∀ v : P → A, IsNegativeValuation v → φ.eval v = ⊤ := rfl

@[simp, grind =] lemma dnaValid_iff {A : Type*} [InqBTensorAlgebra A] {φ : DepFormula P} :
    DnaValid A φ ↔ ∀ v : P → A, IsNegativeValuation v → φ.eval v = ⊤ := Iff.rfl

/-- Ordinary algebraic validity of `φ : DepFormula P` in an `InqBTensorAlgebra A`. -/
def Valid (A : Type*) [InqBTensorAlgebra A] (φ : DepFormula P) : Prop :=
  ∀ v : P → A, φ.eval v = ⊤

lemma valid_def (A : Type*) [InqBTensorAlgebra A] (φ : DepFormula P) :
    Valid A φ = ∀ v : P → A, φ.eval v = ⊤ := rfl

@[simp, grind =] lemma valid_iff {A : Type*} [InqBTensorAlgebra A] {φ : DepFormula P} :
    Valid A φ ↔ ∀ v : P → A, φ.eval v = ⊤ := Iff.rfl

/-- Equational validity `φ ≈ ψ` in an `InqBTensorAlgebra A`. -/
def EqValid (A : Type*) [InqBTensorAlgebra A] (φ ψ : DepFormula P) : Prop :=
  ∀ v : P → A, φ.eval v = ψ.eval v

lemma eqValid_def (A : Type*) [InqBTensorAlgebra A] (φ ψ : DepFormula P) :
    EqValid A φ ψ = ∀ v : P → A, φ.eval v = ψ.eval v := rfl

@[simp, grind =] lemma eqValid_iff {A : Type*} [InqBTensorAlgebra A] {φ ψ : DepFormula P} :
    EqValid A φ ψ ↔ ∀ v : P → A, φ.eval v = ψ.eval v := Iff.rfl

/-- Equational bridge: `DnaValid A φ` is equivalent to `EqValid A φ.dnaTrans .top`. -/
theorem dnaValid_iff_eqValid_dnaTrans_top (A : Type*) [InqBTensorAlgebra A] (φ : DepFormula P) :
    DnaValid A φ ↔ EqValid A φ.dnaTrans .top := by
  refine ⟨fun h v ↦ by rw [eval_dnaTrans]; exact h _ fun _ ↦ Heyting.isRegular_compl _,
    fun h v hv ↦ ?_⟩
  have hv' : v = fun p ↦ (v p)ᶜᶜ := funext fun p ↦ (hv p).eq.symm
  rw [hv', ← eval_dnaTrans]; exact h fun p ↦ (v p)ᶜ

end DepFormula

/-- Finite, regularly generated, subdirectly irreducible $\mathsf{InqB}^\otimes$-algebras
($\mathsf{InqBAlg}^\otimes_{\mathrm{FRSI}}$). -/
def IsFiniteRSIInqBTensorAlgebra (A : Type*) [InqBTensorAlgebra A] : Prop :=
  Finite A ∧ Heyting.IsRegularlyGenerated A ∧ HeytingAlgebra.IsSubdirectlyIrreducible A

lemma isFiniteRSIInqBTensorAlgebra_def (A : Type*) [InqBTensorAlgebra A] :
    IsFiniteRSIInqBTensorAlgebra A =
      (Finite A ∧ Heyting.IsRegularlyGenerated A ∧ HeytingAlgebra.IsSubdirectlyIrreducible A) := rfl

@[simp, grind =] lemma isFiniteRSIInqBTensorAlgebra_iff {A : Type*} [InqBTensorAlgebra A] :
    IsFiniteRSIInqBTensorAlgebra A ↔
      Finite A ∧ Heyting.IsRegularlyGenerated A ∧ HeytingAlgebra.IsSubdirectlyIrreducible A :=
  Iff.rfl

/-- Equational variety $\mathsf{DA} = \mathbb{V}(\mathsf{InqBAlg}^\otimes_{\mathrm{FRSI}})$ of
dependence algebras. -/
def IsInDA (A : Type*) [InqBTensorAlgebra A] : Prop :=
  ∀ φ ψ : DepFormula ℕ,
    (∀ (B : Type) [InqBTensorAlgebra B],
      IsFiniteRSIInqBTensorAlgebra B → DepFormula.EqValid B φ ψ) →
    DepFormula.EqValid A φ ψ

lemma isInDA_def (A : Type*) [InqBTensorAlgebra A] :
    IsInDA A = ∀ φ ψ : DepFormula ℕ,
      (∀ (B : Type) [InqBTensorAlgebra B],
        IsFiniteRSIInqBTensorAlgebra B → DepFormula.EqValid B φ ψ) →
      DepFormula.EqValid A φ ψ := rfl

@[simp, grind =] lemma isInDA_iff {A : Type*} [InqBTensorAlgebra A] :
    IsInDA A ↔ ∀ φ ψ : DepFormula ℕ,
      (∀ (B : Type) [InqBTensorAlgebra B],
        IsFiniteRSIInqBTensorAlgebra B → DepFormula.EqValid B φ ψ) →
      DepFormula.EqValid A φ ψ := Iff.rfl

/-- Every `TeamDownset (Fin n)` with `0 < n` is a finite, regularly generated, subdirectly
irreducible $\mathsf{InqB}^\otimes$-algebra. -/
theorem TeamDownset.isFiniteRSI_fin {n : ℕ} (hn : 0 < n) :
    IsFiniteRSIInqBTensorAlgebra (TeamDownset (Fin n)) :=
  ⟨inferInstance, isRegularlyGenerated_teamDownset_fin n,
    isSubdirectlyIrreducible_teamDownset_fin hn⟩

private lemma himp_finset_sup_le_of_ndAxiom {A : Type*} [HeytingAlgebra A]
    (hnd : ∀ k : ℕ, HeytingValid A (ndAxiom k)) {a : A} (ha : Heyting.IsRegular a)
    {S : Finset A} (hSne : S.Nonempty) (hS : ∀ r ∈ S, Heyting.IsRegular r) :
    a ⇨ S.sup id ≤ S.sup (fun r ↦ a ⇨ r) := by
  classical
  let l := S.toList
  have hlen : 0 < l.length := let ⟨_, hx⟩ := hSne; List.length_pos_of_mem (Finset.mem_toList.mpr hx)
  let k := l.length - 1; have hk : k + 1 = l.length := by omega
  let w : ℕ → A := fun m ↦ match m with
    | 0 => aᶜ | i + 1 => if hi : i < l.length then (l[i])ᶜ else ⊤
  have hval := hnd k w
  rw [ndAxiom_def, IntFormula.eval_imp, IntFormula.eval_imp, IntFormula.eval_neg,
    IntFormula.eval_var, himp_eq_top_iff] at hval
  have hbig : ∀ (f : ℕ → IntFormula ℕ) (m : ℕ),
      (IntFormula.bigOr f m).eval w = (Finset.range (m + 1)).sup (fun i ↦ (f i).eval w) := by
    intro f m; induction m with
    | zero => simp
    | succ m ih =>
      rw [IntFormula.bigOr_succ, IntFormula.eval_or, ih]
      symm; rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
  rw [hbig, hbig, hk, show (w 0)ᶜ = a from ha.eq] at hval
  have h1 : S.sup id ≤ (Finset.range l.length).sup
      (fun i ↦ (IntFormula.var (i + 1)).neg.eval w) := Finset.sup_le fun r hr ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr)
    have hi' : i < l.length := hi
    have hfi : (IntFormula.var (i + 1)).neg.eval w = l[i] := by
      simp only [IntFormula.eval_neg, IntFormula.eval_var, w, hi', ↓reduceDIte]; exact (hS _ hr).eq
    exact hfi ▸ Finset.le_sup (f := fun i ↦ (IntFormula.var (i + 1)).neg.eval w)
      (Finset.mem_range.mpr hi')
  have h2 : (Finset.range l.length).sup
      (fun i ↦ ((IntFormula.var 0).neg.imp (IntFormula.var (i + 1)).neg).eval w) ≤
      S.sup (fun r ↦ a ⇨ r) := Finset.sup_le fun i hi ↦ by
    have hi' : i < l.length := Finset.mem_range.mp hi
    have hmem : l[i] ∈ S := Finset.mem_toList.mp (List.getElem_mem hi')
    have hfi : ((IntFormula.var 0).neg.imp (IntFormula.var (i + 1)).neg).eval w = a ⇨ l[i] := by
      simp only [IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_var, w, hi', ↓reduceDIte]
      rw [ha.eq, (hS _ hmem).eq]
    exact hfi ▸ Finset.le_sup (f := fun r ↦ a ⇨ r) hmem
  exact (himp_le_himp_left h1).trans (hval.trans h2)

/-- Every finite, regularly generated, subdirectly irreducible Heyting algebra validating
`ndAxiom k` for all `k` is order- (hence Heyting-) isomorphic to `TeamDownset (Fin n)` ($Dw^+(2^n)$)
for some `n > 0`. -/
theorem exists_orderIso_teamDownset_of_finite_rfsi_nd {A : Type*} [HeytingAlgebra A]
    [Finite A] (hreg : Heyting.IsRegularlyGenerated A)
    (hsi : HeytingAlgebra.IsSubdirectlyIrreducible A)
    (hnd : ∀ k : ℕ, HeytingValid A (ndAxiom k)) :
    ∃ n > 0, Nonempty (A ≃o TeamDownset (Fin n)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Finite (Heyting.Regular A) := Subtype.finite
  have : Fintype (Heyting.Regular A) := Fintype.ofFinite _
  let caba : CompleteAtomicBooleanAlgebra (Heyting.Regular A) :=
    Fintype.toCompleteAtomicBooleanAlgebra (Heyting.Regular A)
  let : CompleteAtomicBooleanAlgebra (Heyting.Regular A) := caba
  let eSet : Heyting.Regular A ≃o Set {a : Heyting.Regular A // IsAtom a} :=
    CompleteAtomicBooleanAlgebra.toSetOfIsAtom
  have hcard_pos : 0 < Fintype.card {a : Heyting.Regular A // IsAtom a} := by
    obtain ⟨s, hs⟩ := hsi
    by_contra hzero; push Not at hzero
    have : IsEmpty {a : Heyting.Regular A // IsAtom a} :=
      Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hzero)
    have hRsub : Subsingleton (Heyting.Regular A) := eSet.toEquiv.subsingleton
    have hbt : (⊥ : A) = ⊤ :=
      congrArg Subtype.val (hRsub.elim (⊥ : Heyting.Regular A) (⊤ : Heyting.Regular A))
    exact hs.lt_top.ne (top_unique (hbt ▸ bot_le))
  let eAt := Fintype.equivFin {a : Heyting.Regular A // IsAtom a}
  let eImg : Set {a : Heyting.Regular A // IsAtom a} ≃o
      Set (Fin (Fintype.card {a : Heyting.Regular A // IsAtom a})) :=
    ⟨⟨(eAt '' ·), (eAt.symm '' ·), fun s ↦ by ext x; simp, fun t ↦ by ext y; simp⟩,
      Set.image_subset_image_iff eAt.injective⟩
  let eReg := eSet.trans eImg
  let Φ : A → TeamDownset (Fin (Fintype.card {a : Heyting.Regular A // IsAtom a})) := fun x ↦
    ⟨⟨{t | (eReg.symm t : A) ≤ x}, fun _ _ hst ht ↦
        (Subtype.coe_le_coe.mpr (eReg.symm.monotone hst)).trans ht⟩,
      by change (eReg.symm ⊥ : A) ≤ x; rw [map_bot]; exact bot_le⟩
  have hΦ_mono : ∀ {x y : A}, x ≤ y → Φ x ≤ Φ y := fun hxy _ ht ↦ ht.trans hxy
  have hΦ_reflect : ∀ {x y : A}, Φ x ≤ Φ y → x ≤ y := fun {x y} hle ↦ by
    obtain ⟨S, hS, rfl⟩ := (HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_ndAxiom hnd x).mp
      (Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg x)
    refine Finset.sup_le fun r hr ↦ ?_
    let r' : Heyting.Regular A := ⟨r, hS r hr⟩
    have hr_mem : eReg r' ∈ Φ (S.sup id) := by
      change ((eReg.symm (eReg r') : Heyting.Regular A) : A) ≤ S.sup id
      rw [eReg.symm_apply_apply]; exact Finset.le_sup (f := id) hr
    have := hle hr_mem; change ((eReg.symm (eReg r') : Heyting.Regular A) : A) ≤ y at this
    rwa [eReg.symm_apply_apply] at this
  have hΦ_surj : Function.Surjective Φ := fun D ↦ by
    let S : Finset (Set (Fin (Fintype.card {a : Heyting.Regular A // IsAtom a}))) :=
      (Set.toFinite (D : Set _)).toFinset
    refine ⟨S.sup (fun t ↦ (eReg.symm t : A)), TeamDownset.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
    · change (eReg.symm t : A) ≤ S.sup (fun u ↦ (eReg.symm u : A)) at ht
      let S' : Finset A := S.image (fun u ↦ (eReg.symm u : A))
      have hSne : S.Nonempty := ⟨∅, (Set.Finite.mem_toFinset _).mpr D.empty_mem⟩
      have hS'ne : S'.Nonempty := hSne.image _
      have hS'reg : ∀ a ∈ S', Heyting.IsRegular a := fun _ ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩; exact (eReg.symm u).2
      have hsup_eq : S.sup (fun u ↦ (eReg.symm u : A)) = S'.sup id := by rw [Finset.sup_image]; rfl
      have hsup_top : S'.sup (fun a ↦ (eReg.symm t : A) ⇨ a) = ⊤ := top_unique <|
        (himp_eq_top_iff.mpr (hsup_eq ▸ ht)).symm.le.trans
          (himp_finset_sup_le_of_ndAxiom hnd (eReg.symm t).2 hS'ne hS'reg)
      obtain ⟨s, hs⟩ := hsi
      have hex : ∃ a ∈ S', (eReg.symm t : A) ⇨ a = ⊤ := by
        by_contra hnone; push Not at hnone
        exact hs.lt_top.ne (top_unique (hsup_top ▸ Finset.sup_le fun a ha ↦
          hs.le_of_lt_top (lt_top_iff_ne_top.mpr (hnone a ha))))
      obtain ⟨_, haS', hatop⟩ := hex
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp haS'
      exact D.mem_of_subset ((Set.Finite.mem_toFinset _).mp huS)
        (eReg.symm.le_iff_le.mp (Subtype.coe_le_coe.mp (himp_eq_top_iff.mp hatop)))
    · exact Finset.le_sup (f := fun u ↦ (eReg.symm u : A)) ((Set.Finite.mem_toFinset _).mpr ht)
  exact ⟨_, hcard_pos, ⟨OrderIso.ofSurjective
    ⟨⟨Φ, fun _ _ h ↦ le_antisymm (hΦ_reflect h.le) (hΦ_reflect h.ge)⟩, ⟨hΦ_reflect, hΦ_mono⟩⟩
    hΦ_surj⟩⟩

private theorem dnaValid_of_frsi_of_mem_inqBTensor {B : Type*} [InqBTensorAlgebra B]
    (hB : IsFiniteRSIInqBTensorAlgebra B) {φ : DepFormula ℕ} (hφ : φ ∈ inqBTensor) :
    DepFormula.DnaValid B φ := by
  have : Finite B := hB.1
  obtain ⟨n, _, ⟨e⟩⟩ := exists_orderIso_teamDownset_of_finite_rfsi_nd hB.2.1 hB.2.2
    (InqBTensorAlgebra.ndAxiom_valid (A := B))
  let eh : HeytingHom B (TeamDownset (Fin n)) := e
  have he : IsInqBTensorHom (eh : B → TeamDownset (Fin n)) :=
    isInqBTensorHom_of_isHeytingHom_of_isRegularlyGenerated hB.2.1 (HeytingHomClass.isHeytingHom eh)
  intro v hv; apply e.injective
  rw [show e (φ.eval v) = eh (φ.eval v) from rfl, DepFormula.map_eval_of_isInqBTensorHom he,
    map_top]
  exact TeamDownset.evalWithOp_eq_top_of_mem_inqBTensor hφ fun p ↦ (hv p).map eh

private theorem mem_inqBTensor_of_forall_teamDownset_fin_dnaValid {φ : DepFormula ℕ}
    (h : ∀ n > 0, DepFormula.DnaValid (TeamDownset (Fin n)) φ) : φ ∈ inqBTensor := by
  classical
  let S : Finset ℕ := φ.varList.toFinset
  let A : Type := S → Bool
  let restrict : PropAssignment ℕ → A := fun w p ↦ w p.1
  let v : ℕ → TeamDownset A := fun p ↦
    if hp : p ∈ S then TeamDownset.powerset {u : A | u ⟨p, hp⟩ = true} else ⊥
  have hv_reg : IsNegativeValuation v := fun p ↦ by
    by_cases hp : p ∈ S <;> simp only [v, hp, ↓reduceDIte]
    · exact TeamDownset.isRegular_powerset _
    · exact Heyting.isRegular_bot
  have hbridge : ∀ (ψ : DepFormula ℕ), ψ.varSet ⊆ (S : Set ℕ) → ∀ t : PropTeam ℕ,
      ψ.TeamModels t ↔ (restrict '' t) ∈ ψ.eval v := by
    intro ψ hψ t; induction ψ generalizing t with
    | var p =>
      have hp : p ∈ S := hψ (by simp)
      change (∀ w ∈ t, w p = true) ↔ restrict '' t ∈ v p
      rw [show v p = TeamDownset.powerset {u : A | u ⟨p, hp⟩ = true} by simp [v, hp]]
      exact ⟨by rintro hw _ ⟨w, hwt, rfl⟩; exact hw w hwt,
        fun hu w hwt ↦ hu (Set.mem_image_of_mem restrict hwt)⟩
    | bot | top => simp
    | and _ _ ih₁ ih₂ =>
      rw [DepFormula.varSet_and, Set.union_subset_iff] at hψ; simp [ih₁ hψ.1, ih₂ hψ.2]
    | or _ _ ih₁ ih₂ =>
      rw [DepFormula.varSet_or, Set.union_subset_iff] at hψ; simp [ih₁ hψ.1, ih₂ hψ.2]
    | tensor _ _ ih₁ ih₂ =>
      rw [DepFormula.varSet_tensor, Set.union_subset_iff] at hψ
      simp only [DepFormula.teamModels_tensor, DepFormula.eval, DepFormula.evalWithOp_tensor]
      change (∃ s r, s ∪ r = t ∧ _ ∧ _) ↔ (∃ u r, u ∪ r = restrict '' t ∧ _ ∧ _)
      refine ⟨fun ⟨s, r, hsr, hs, hr⟩ ↦ ⟨restrict '' s, restrict '' r,
          by rw [← Set.image_union, hsr], (ih₁ hψ.1 s).mp hs, (ih₂ hψ.2 r).mp hr⟩,
        fun ⟨u, r, hur, hu, hr⟩ ↦ ?_⟩
      have h1 : restrict '' (t ∩ restrict ⁻¹' u) = u := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (hur ▸ Set.subset_union_left)]
      have h2 : restrict '' (t ∩ restrict ⁻¹' r) = r := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (hur ▸ Set.subset_union_right)]
      refine ⟨t ∩ restrict ⁻¹' u, t ∩ restrict ⁻¹' r, Set.Subset.antisymm
        (Set.union_subset Set.inter_subset_left Set.inter_subset_left) fun w hwt ↦
          (hur.symm ▸ Set.mem_image_of_mem restrict hwt : restrict w ∈ u ∪ r).elim
            (fun h ↦ Or.inl ⟨hwt, h⟩) (fun h ↦ Or.inr ⟨hwt, h⟩),
        (ih₁ hψ.1 _).mpr (h1.symm ▸ hu), (ih₂ hψ.2 _).mpr (h2.symm ▸ hr)⟩
    | imp _ _ ih₁ ih₂ =>
      rw [DepFormula.varSet_imp, Set.union_subset_iff] at hψ
      simp only [DepFormula.teamModels_imp, DepFormula.eval, DepFormula.evalWithOp_imp,
        TeamDownset.mem_himp]
      refine ⟨fun himp r hr hψr ↦ ?_, fun himp s hst hsψ ↦
        (ih₂ hψ.2 s).mpr (himp (restrict '' s) (Set.image_mono hst) ((ih₁ hψ.1 s).mp hsψ))⟩
      have himg : restrict '' (t ∩ restrict ⁻¹' r) = r := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hr]
      rw [← himg] at hψr ⊢
      exact (ih₂ hψ.2 _).mp (himp _ Set.inter_subset_left ((ih₁ hψ.1 _).mpr hψr))
  let e : TeamDownset A ≃o TeamDownset (Fin (Fintype.card A)) :=
    TeamDownset.orderIsoOfEquiv (Fintype.equivFin A)
  let eh : HeytingHom (TeamDownset A) (TeamDownset (Fin (Fintype.card A))) := e
  have he : IsInqBTensorHom (eh : TeamDownset A → TeamDownset (Fin (Fintype.card A))) :=
    isInqBTensorHom_of_isHeytingHom_of_isRegularlyGenerated TeamDownset.isRegularlyGenerated
      (HeytingHomClass.isHeytingHom eh)
  have heval_top : φ.eval v = ⊤ := e.injective <| by
    rw [show e (φ.eval v) = eh (φ.eval v) from rfl, DepFormula.map_eval_of_isInqBTensorHom he,
      map_top]
    exact h (Fintype.card A) (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩) _ fun p ↦ (hv_reg p).map eh
  exact fun t ↦ (hbridge φ (fun _ hp ↦ Finset.mem_coe.mpr
    (List.mem_toFinset.mpr (DepFormula.mem_varList_iff.mpr hp))) t).mpr
    (heval_top ▸ TeamDownset.mem_top _)

/-- Completeness of `inqBTensor` over finite, regularly generated, subdirectly irreducible
$\mathsf{InqB}^\otimes$-algebras ($\mathsf{InqBAlg}^\otimes_{\mathrm{FRSI}}$). -/
theorem mem_inqBTensor_iff_forall_frsi_dnaValid {φ : DepFormula ℕ} :
    φ ∈ inqBTensor ↔ ∀ (B : Type) [InqBTensorAlgebra B],
      IsFiniteRSIInqBTensorAlgebra B → DepFormula.DnaValid B φ :=
  ⟨fun hφ _ _ hB ↦ dnaValid_of_frsi_of_mem_inqBTensor hB hφ, fun h ↦
    mem_inqBTensor_of_forall_teamDownset_fin_dnaValid fun n hn ↦
      h (TeamDownset (Fin n)) (TeamDownset.isFiniteRSI_fin hn)⟩

/-- **Nakov–Quadrellaro Algebraic Completeness Theorem**: a formula `φ : DepFormula ℕ` belongs to
propositional dependence logic `inqBTensor` ($\mathsf{InqB}^\otimes$) iff it is negatively valid in
every dependence algebra $A \in \mathsf{DA}$ (`IsInDA A`). -/
theorem mem_inqBTensor_iff_forall_inDA_dnaValid {φ : DepFormula ℕ} :
    φ ∈ inqBTensor ↔
      ∀ (A : Type) [InqBTensorAlgebra A], IsInDA A → DepFormula.DnaValid A φ := by
  refine ⟨fun hφ A _ hDA ↦ (DepFormula.dnaValid_iff_eqValid_dnaTrans_top A φ).mpr
      (hDA φ.dnaTrans .top fun B _ hB ↦ (DepFormula.dnaValid_iff_eqValid_dnaTrans_top B φ).mp
        (dnaValid_of_frsi_of_mem_inqBTensor hB hφ)),
    fun h ↦ mem_inqBTensor_of_forall_teamDownset_fin_dnaValid fun n hn ↦
      h (TeamDownset (Fin n)) (fun _ _ hEq ↦ hEq (TeamDownset (Fin n))
        (TeamDownset.isFiniteRSI_fin hn))⟩

/-- `tensorOp` is associative in every dependence algebra `A ∈ DA`. -/
theorem IsInDA.tensorOp_assoc {A : Type*} [InqBTensorAlgebra A] (hDA : IsInDA A) (x y z : A) :
    InqBTensorAlgebra.tensorOp (InqBTensorAlgebra.tensorOp x y) z =
      InqBTensorAlgebra.tensorOp x (InqBTensorAlgebra.tensorOp y z) :=
  hDA (((DepFormula.var 0).tensor (DepFormula.var 1)).tensor (DepFormula.var 2))
    ((DepFormula.var 0).tensor ((DepFormula.var 1).tensor (DepFormula.var 2)))
    (fun _ _ hB v ↦ tensorOp_assoc_of_isRegularlyGenerated hB.2.1 (v 0) (v 1) (v 2))
    (fun n ↦ match n with | 0 => x | 1 => y | _ => z)

/-- `⊥` is a neutral element for `tensorOp` in every dependence algebra `A ∈ DA`. -/
theorem IsInDA.tensorOp_bot_right {A : Type*} [InqBTensorAlgebra A] (hDA : IsInDA A) (x : A) :
    InqBTensorAlgebra.tensorOp x ⊥ = x :=
  hDA ((DepFormula.var 0).tensor DepFormula.bot) (DepFormula.var 0)
    (fun _ _ hB v ↦ tensorOp_bot_right_of_isRegularlyGenerated hB.2.1 (v 0)) (fun _ ↦ x)

@[instance_reducible]
private def quotientInqBTensorAlgebra {A : Type*} [InqBTensorAlgebra A] (F : Order.PFilter A) :
    InqBTensorAlgebra F.HeytingQuotient where
  toHeytingAlgebra := inferInstance
  tensorOp := Quotient.lift₂ (fun x y ↦ F.heytingMk (InqBTensorAlgebra.tensorOp x y))
    (fun _ _ _ _ hx hy ↦ Quotient.sound
      ⟨F.mem_of_le (InqBTensorAlgebra.himp_inf_himp_le_tensorOp _ _ _ _) (F.inf_mem hx.1 hy.1),
       F.mem_of_le (InqBTensorAlgebra.himp_inf_himp_le_tensorOp _ _ _ _) (F.inf_mem hx.2 hy.2)⟩)
  ml_valid φ hφ :=
    HeytingValid.of_surjective F.heytingMk_surjective (InqBTensorAlgebra.ml_valid φ hφ)
  tensorOp_eq_of_isRegular q₁ q₂ hq₁ hq₂ := by
    induction q₁ using F.heytingMk_ind with | h x =>
    induction q₂ using F.heytingMk_ind with | h y =>
    have hx : F.heytingMk x = F.heytingMk xᶜᶜ := by
      have := hq₁.eq.symm; simpa only [← map_compl] using this
    have hy : F.heytingMk y = F.heytingMk yᶜᶜ := by
      have := hq₂.eq.symm; simpa only [← map_compl] using this
    rw [hx, hy]
    change F.heytingMk (InqBTensorAlgebra.tensorOp xᶜᶜ yᶜᶜ) =
      ((F.heytingMk xᶜᶜ)ᶜ ⊓ (F.heytingMk yᶜᶜ)ᶜ)ᶜ
    rw [InqBTensorAlgebra.tensorOp_eq_of_isRegular xᶜᶜ yᶜᶜ (Heyting.isRegular_compl _)
      (Heyting.isRegular_compl _)]
    simp only [← map_compl, ← map_inf]
  tensorOp_comm q₁ q₂ := by
    induction q₁ using F.heytingMk_ind with | h x =>
    induction q₂ using F.heytingMk_ind with | h y =>
    exact congrArg F.heytingMk (InqBTensorAlgebra.tensorOp_comm x y)
  tensorOp_sup_left q₁ q₂ q₃ := by
    induction q₁ using F.heytingMk_ind with | h x =>
    induction q₂ using F.heytingMk_ind with | h y =>
    induction q₃ using F.heytingMk_ind with | h z =>
    change F.heytingMk (InqBTensorAlgebra.tensorOp x (y ⊔ z)) =
      F.heytingMk (InqBTensorAlgebra.tensorOp x y) ⊔ F.heytingMk (InqBTensorAlgebra.tensorOp x z)
    rw [← map_sup, InqBTensorAlgebra.tensorOp_sup_left]
  himp_inf_himp_le_tensorOp q₁ q₂ q₃ q₄ := by
    induction q₁ using F.heytingMk_ind with | h x =>
    induction q₂ using F.heytingMk_ind with | h y =>
    induction q₃ using F.heytingMk_ind with | h z =>
    induction q₄ using F.heytingMk_ind with | h k =>
    change (F.heytingMk x ⇨ F.heytingMk z) ⊓ (F.heytingMk y ⇨ F.heytingMk k) ≤
      F.heytingMk (InqBTensorAlgebra.tensorOp x y) ⇨ F.heytingMk (InqBTensorAlgebra.tensorOp z k)
    rw [← map_himp, ← map_himp, ← map_inf, ← map_himp]
    exact OrderHomClass.mono F.heytingMk (InqBTensorAlgebra.himp_inf_himp_le_tensorOp x y z k)

@[instance_reducible]
private def subalgebraInqBTensorAlgebra {A : Type*} [InqBTensorAlgebra A]
    (K : HeytingSubalgebra A)
    (hK : ∀ ⦃x y : A⦄, x ∈ K → y ∈ K → InqBTensorAlgebra.tensorOp x y ∈ K) :
    InqBTensorAlgebra K where
  toHeytingAlgebra := inferInstance
  tensorOp x y := ⟨InqBTensorAlgebra.tensorOp x.1 y.1, hK x.2 y.2⟩
  ml_valid _ h := (InqBTensorAlgebra.ml_valid _ h).subalgebra K
  tensorOp_eq_of_isRegular x y hx hy := Subtype.ext <|
    InqBTensorAlgebra.tensorOp_eq_of_isRegular x.1 y.1
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  tensorOp_comm x y := Subtype.ext (InqBTensorAlgebra.tensorOp_comm x.1 y.1)
  tensorOp_sup_left x y z := Subtype.ext (InqBTensorAlgebra.tensorOp_sup_left x.1 y.1 z.1)
  himp_inf_himp_le_tensorOp x y z k :=
    InqBTensorAlgebra.himp_inf_himp_le_tensorOp x.1 y.1 z.1 k.1

private theorem dnaValid_of_finite_regGen {K : Type*} [InqBTensorAlgebra K] [Finite K]
    (hK_reg : Heyting.IsRegularlyGenerated K) {φ : DepFormula ℕ} (hφ : φ ∈ inqBTensor) :
    DepFormula.DnaValid K φ := fun u hu ↦
  HeytingAlgebra.subdirectEmbedding_injective K <| funext fun F ↦ by
    rw [HeytingAlgebra.subdirectEmbedding_apply, map_top]
    let : InqBTensorAlgebra F.1.HeytingQuotient := quotientInqBTensorAlgebra F.1
    have hmk : IsInqBTensorHom (F.1.heytingMk : K → F.1.HeytingQuotient) :=
      ⟨HeytingHomClass.isHeytingHom F.1.heytingMk, fun _ _ ↦ rfl⟩
    rw [DepFormula.map_eval_of_isInqBTensorHom hmk]
    have hQ : IsFiniteRSIInqBTensorAlgebra F.1.HeytingQuotient :=
      ⟨Finite.of_surjective _ F.1.heytingMk_surjective,
        hK_reg.isRegularlyGenerated_subdirectFactor F,
        HeytingAlgebra.isSubdirectlyIrreducible_subdirectFactor F⟩
    exact dnaValid_of_frsi_of_mem_inqBTensor hQ hφ _ fun p ↦ (hu p).map F.1.heytingMk

private theorem isRegularlyGenerated_subalgebra_of_finset_sup {A : Type*} [HeytingAlgebra A]
    (K : HeytingSubalgebra A) (hgen : ∀ x ∈ K, ∃ U : Finset (Heyting.Regular A),
      (∀ r ∈ U, (r : A) ∈ K) ∧ U.sup (fun r : Heyting.Regular A ↦ (r : A)) = x) :
    Heyting.IsRegularlyGenerated K := by
  classical
  have hsup_mem : ∀ (T : Finset (Heyting.Regular A)), (∀ r ∈ T, (r : A) ∈ K) →
      T.sup (fun r : Heyting.Regular A ↦ (r : A)) ∈ K := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; exact K.bot_mem
    | insert b S _ ihS =>
      intro hT; rw [Finset.sup_insert]
      exact K.sup_mem (hT b (Finset.mem_insert_self b S))
        (ihS fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))
  rw [Heyting.isRegularlyGenerated_iff_forall_mem_closure]
  rintro ⟨x, hx⟩; obtain ⟨U, hUK, rfl⟩ := hgen x hx
  have hmem : ∀ (T : Finset (Heyting.Regular A)), (∀ r ∈ T, (r : A) ∈ K) →
      (hT : T.sup (fun r : Heyting.Regular A ↦ (r : A)) ∈ K) →
      (⟨T.sup (fun r : Heyting.Regular A ↦ (r : A)), hT⟩ : K) ∈
        HeytingSubalgebra.regularClosure K := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ _; exact (HeytingSubalgebra.regularClosure K).bot_mem
    | insert a T' _ ih =>
      intro hTK hTmem
      have haK : (a : A) ∈ K := hTK a (Finset.mem_insert_self a T')
      have hT'K : ∀ r ∈ T', (r : A) ∈ K := fun r hr ↦ hTK r (Finset.mem_insert_of_mem hr)
      have hT'mem : T'.sup (fun r : Heyting.Regular A ↦ (r : A)) ∈ K := hsup_mem T' hT'K
      have heq : (⟨(insert a T').sup (fun r : Heyting.Regular A ↦ (r : A)), hTmem⟩ : K) =
          ⟨(a : A), haK⟩ ⊔ ⟨T'.sup (fun r : Heyting.Regular A ↦ (r : A)), hT'mem⟩ :=
        Subtype.ext Finset.sup_insert
      rw [heq]
      exact (HeytingSubalgebra.regularClosure K).sup_mem
        (HeytingSubalgebra.mem_closure_of_mem (Subtype.ext a.2.eq)) (ih hT'K hT'mem)
  exact hmem U hUK hx

private theorem eval_eq_top_via_finite_regGen_subalgebra {A : Type*} [InqBTensorAlgebra A]
    (K : HeytingSubalgebra A)
    (hK_ten : ∀ ⦃x y : A⦄, x ∈ K → y ∈ K → InqBTensorAlgebra.tensorOp x y ∈ K)
    [Finite K] (hK_reg : Heyting.IsRegularlyGenerated K) {φ : DepFormula ℕ} (hφ : φ ∈ inqBTensor)
    {v : ℕ → A} (hv : IsNegativeValuation v) (hmem : ∀ p ∈ φ.varSet, v p ∈ K) :
    φ.eval v = ⊤ := by
  classical
  let : InqBTensorAlgebra K := subalgebraInqBTensorAlgebra K hK_ten
  let u : ℕ → K := fun p ↦ if hp : p ∈ φ.varSet then ⟨v p, hmem p hp⟩ else ⊥
  have hu : IsNegativeValuation u := fun p ↦ by
    by_cases hp : p ∈ φ.varSet <;> simp only [u, hp, ↓reduceDIte]
    · exact Subtype.ext (hv p).eq
    · exact Heyting.isRegular_bot
  have hsub : IsInqBTensorHom (K.subtype : K → A) :=
    ⟨HeytingHomClass.isHeytingHom K.subtype, fun _ _ ↦ rfl⟩
  have hcongr : φ.eval v = φ.eval (K.subtype ∘ u) :=
    DepFormula.eval_congr fun p hp ↦ by simp [u, hp]
  rw [hcongr, ← DepFormula.map_eval_of_isInqBTensorHom hsub,
    dnaValid_of_finite_regGen hK_reg hφ u hu, map_top]

private lemma inf_finset_sup_distrib {L α : Type*} [DistribLattice L] [OrderBot L]
    (x : L) (s : Finset α) (f : α → L) : x ⊓ s.sup f = s.sup (fun a ↦ x ⊓ f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ _ ih => simp [Finset.sup_insert, inf_sup_left, ih]

private lemma minterm_partition_top {B : Type*} [BooleanAlgebra B] (S : Finset ℕ) (f : ℕ → B) :
    (Finset.univ : Finset (S → Bool)).sup
      (fun w ↦ S.attach.inf fun p ↦ if w p then f p.1 else (f p.1)ᶜ) = ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine top_unique ?_
    have h0 : (∅ : Finset ℕ).attach.inf
        (fun p ↦ if (fun _ ↦ false) p then f p.1 else (f p.1)ᶜ) = ⊤ := Finset.inf_empty
    exact h0 ▸ Finset.le_sup (f := fun w : ↥(∅ : Finset ℕ) → Bool ↦
      (∅ : Finset ℕ).attach.inf fun p ↦ if w p then f p.1 else (f p.1)ᶜ) (Finset.mem_univ _)
  | @insert a T _ ih =>
    refine top_unique ?_
    let T' : Finset ℕ := insert a T
    have hbranch : ∀ b : Bool, (if b then f a else (f a)ᶜ) ≤
        (Finset.univ : Finset (T' → Bool)).sup
          (fun w ↦ T'.attach.inf fun p ↦ if w p then f p.1 else (f p.1)ᶜ) := fun b ↦ by
      rw [← inf_top_eq (if b then f a else (f a)ᶜ), ← ih, inf_finset_sup_distrib]
      refine Finset.sup_le fun u _ ↦ ?_
      let w : T' → Bool := fun p ↦ if h : p.1 = a then b else
        u ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left h⟩
      refine le_trans (Finset.le_inf fun p _ ↦ ?_) (Finset.le_sup
        (f := fun w : T' → Bool ↦ T'.attach.inf fun p ↦ if w p then f p.1 else (f p.1)ᶜ)
        (Finset.mem_univ w))
      by_cases hpa : p.1 = a
      · simp only [w, hpa, ↓reduceDIte]; exact inf_le_left
      · have hpT : p.1 ∈ T := (Finset.mem_insert.mp p.2).resolve_left hpa
        simp only [w, hpa, ↓reduceDIte]
        exact inf_le_right.trans (Finset.inf_le (f := fun q : T ↦ if u q then f q.1 else (f q.1)ᶜ)
          (Finset.mem_attach T ⟨p.1, hpT⟩))
    exact (sup_compl_eq_top (x := f a)).symm.le.trans (sup_le (hbranch true) (hbranch false))

/-- Unconditional negative soundness: every `InqBTensorAlgebra A` (finite or infinite, regularly
generated or not, in any universe) negatively validates every formula in `inqBTensor`. -/
theorem DepFormula.dnaValid_of_mem_inqBTensor {A : Type*} [InqBTensorAlgebra A]
    {φ : DepFormula ℕ} (hφ : φ ∈ inqBTensor) : DepFormula.DnaValid A φ := by
  classical
  intro v hv
  let S : Finset ℕ := φ.varList.toFinset
  let rv : ℕ → Heyting.Regular A := fun n ↦ ⟨v n, hv n⟩
  let m : (S → Bool) → Heyting.Regular A :=
    fun w ↦ S.attach.inf fun p ↦ if w p then rv p.1 else (rv p.1)ᶜ
  let g : Finset (S → Bool) → Heyting.Regular A := fun u ↦ u.sup m
  have hm_disj : ∀ {w₁ w₂ : S → Bool}, w₁ ≠ w₂ → m w₁ ⊓ m w₂ = ⊥ := fun {w₁ w₂} hne ↦ by
    obtain ⟨p, hp⟩ : ∃ p : S, w₁ p ≠ w₂ p := by by_contra h; push Not at h; exact hne (funext h)
    have h1 := Finset.inf_le (f := fun q : S ↦ if w₁ q then rv q.1 else (rv q.1)ᶜ)
      (Finset.mem_attach S p)
    have h2 := Finset.inf_le (f := fun q : S ↦ if w₂ q then rv q.1 else (rv q.1)ᶜ)
      (Finset.mem_attach S p)
    cases hw1 : w₁ p <;> cases hw2 : w₂ p
    · exact (hp (hw1.trans hw2.symm)).elim
    · rw [hw1] at h1; rw [hw2] at h2; exact le_bot_iff.mp ((inf_le_inf h1 h2).trans (by simp))
    · rw [hw1] at h1; rw [hw2] at h2; exact le_bot_iff.mp ((inf_le_inf h1 h2).trans (by simp))
    · exact (hp (hw1.trans hw2.symm)).elim
  have hg_inf : ∀ u₁ u₂ : Finset (S → Bool), g (u₁ ∩ u₂) = g u₁ ⊓ g u₂ := fun u₁ u₂ ↦
    le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
      (Finset.sup_mono Finset.inter_subset_right)) <| by
        rw [show g u₁ ⊓ g u₂ = u₁.sup (fun w₁ ↦ u₂.sup fun w₂ ↦ m w₁ ⊓ m w₂) by
          simp only [g, inf_finset_sup_distrib, Finset.sup_inf_distrib_right]
          exact Finset.sup_comm (s := u₂) (t := u₁) (f := fun w₂ w₁ ↦ m w₁ ⊓ m w₂)]
        refine Finset.sup_le fun w₁ hw₁ ↦ Finset.sup_le fun w₂ hw₂ ↦ ?_
        by_cases h : w₁ = w₂
        · subst h; rw [inf_idem]; exact Finset.le_sup (Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
        · rw [hm_disj h]; exact bot_le
  have hg_top : g Finset.univ = ⊤ := minterm_partition_top S rv
  have hg_sdiff : ∀ u : Finset (S → Bool), g (Finset.univ \ u) = (g u)ᶜ := fun u ↦ (compl_unique
    (by rw [← hg_inf, Finset.inter_sdiff_self]; exact Finset.sup_empty)
    (by
      rw [show g u ⊔ g (Finset.univ \ u) = (u ∪ (Finset.univ \ u)).sup m from Finset.sup_union.symm,
        Finset.union_sdiff_of_subset (Finset.subset_univ u)]
      exact hg_top)).symm
  let B : Finset (Heyting.Regular A) := Finset.univ.image g
  have hB_bot : (⊥ : Heyting.Regular A) ∈ B :=
    Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, Finset.sup_empty⟩
  have hB_top : (⊤ : Heyting.Regular A) ∈ B :=
    Finset.mem_image.mpr ⟨Finset.univ, Finset.mem_univ _, hg_top⟩
  have hB_sup : ∀ a ∈ B, ∀ b ∈ B, a ⊔ b ∈ B := fun _ ha _ hb ↦ by
    rcases Finset.mem_image.mp ha with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨u₂, _, rfl⟩
    exact Finset.mem_image.mpr ⟨u₁ ∪ u₂, Finset.mem_univ _, Finset.sup_union⟩
  have hB_inf : ∀ a ∈ B, ∀ b ∈ B, a ⊓ b ∈ B := fun _ ha _ hb ↦ by
    rcases Finset.mem_image.mp ha with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨u₂, _, rfl⟩
    exact Finset.mem_image.mpr ⟨u₁ ∩ u₂, Finset.mem_univ _, hg_inf u₁ u₂⟩
  have hB_compl : ∀ a ∈ B, aᶜ ∈ B := fun _ ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
    exact Finset.mem_image.mpr ⟨Finset.univ \ u, Finset.mem_univ _, hg_sdiff u⟩
  have hB_var : ∀ p ∈ S, rv p ∈ B := fun p hp ↦ by
    let u : Finset (S → Bool) := Finset.univ.filter fun w ↦ w ⟨p, hp⟩ = true
    refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, le_antisymm ?_ ?_⟩
    · refine Finset.sup_le fun w hw ↦ ?_
      have hwp : w ⟨p, hp⟩ = true := (Finset.mem_filter.mp hw).2
      simpa [hwp] using Finset.inf_le (f := fun q : S ↦
        if w q then rv q.1 else (rv q.1)ᶜ) (Finset.mem_attach S ⟨p, hp⟩)
    · have hcomp : g (Finset.univ \ u) ≤ (rv p)ᶜ := Finset.sup_le fun w hw ↦ by
        have hwp : w ⟨p, hp⟩ = false := Bool.eq_false_iff.mpr fun h ↦
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
        simpa [hwp] using Finset.inf_le (f := fun q : S ↦
          if w q then rv q.1 else (rv q.1)ᶜ) (Finset.mem_attach S ⟨p, hp⟩)
      have htop_u : g u ⊔ g (Finset.univ \ u) = ⊤ := by
        rw [show g u ⊔ g (Finset.univ \ u) = (u ∪ (Finset.univ \ u)).sup m from
          Finset.sup_union.symm, Finset.union_sdiff_of_subset (Finset.subset_univ u)]
        exact hg_top
      calc rv p = rv p ⊓ (g u ⊔ g (Finset.univ \ u)) := by rw [htop_u, inf_top_eq]
        _ = (rv p ⊓ g u) ⊔ (rv p ⊓ g (Finset.univ \ u)) := inf_sup_left _ _ _
        _ ≤ g u ⊔ (rv p ⊓ (rv p)ᶜ) := sup_le_sup inf_le_right (inf_le_inf_left _ hcomp)
        _ = g u := by simp
  let J : Finset A := B.powerset.image fun U ↦ U.sup fun r : Heyting.Regular A ↦ (r : A)
  have hJ_mem : ∀ x : A, x ∈ J ↔ ∃ U ⊆ B, U.sup (fun r : Heyting.Regular A ↦ (r : A)) = x :=
    fun _ ↦ by simp only [J, Finset.mem_image, Finset.mem_powerset]
  have hJ_top : (⊤ : A) ∈ J := (hJ_mem ⊤).mpr ⟨{⊤}, Finset.singleton_subset_iff.mpr hB_top,
    by rw [Finset.sup_singleton]; exact Heyting.Regular.coe_top⟩
  have hJ_bot : (⊥ : A) ∈ J := (hJ_mem ⊥).mpr ⟨∅, Finset.empty_subset B, by simp⟩
  have hJ_sup : ∀ ⦃x y : A⦄, x ∈ J → y ∈ J → x ⊔ y ∈ J := fun _ _ hx hy ↦ by
    obtain ⟨U₁, hU₁, rfl⟩ := (hJ_mem _).mp hx; obtain ⟨U₂, hU₂, rfl⟩ := (hJ_mem _).mp hy
    exact (hJ_mem _).mpr ⟨U₁ ∪ U₂, Finset.union_subset hU₁ hU₂, Finset.sup_union⟩
  have hJ_inf : ∀ ⦃x y : A⦄, x ∈ J → y ∈ J → x ⊓ y ∈ J := fun _ _ hx hy ↦ by
    obtain ⟨U₁, hU₁, rfl⟩ := (hJ_mem _).mp hx; obtain ⟨U₂, hU₂, rfl⟩ := (hJ_mem _).mp hy
    refine (hJ_mem _).mpr ⟨(U₁ ×ˢ U₂).image (fun p : Heyting.Regular A × Heyting.Regular A ↦
        p.1 ⊓ p.2), ?_, ?_⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩; exact hB_inf _ (hU₁ ha) _ (hU₂ hb)
    · rw [Finset.sup_image]
      refine le_antisymm (Finset.sup_le fun ⟨a, b⟩ hab ↦ by
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          exact inf_le_inf (Finset.le_sup (f := fun r : Heyting.Regular A ↦ (r : A)) ha)
            (Finset.le_sup (f := fun r : Heyting.Regular A ↦ (r : A)) hb)) <| by
        rw [Finset.sup_inf_distrib_right]
        refine Finset.sup_le fun a ha ↦ ?_; rw [inf_finset_sup_distrib]
        exact Finset.sup_le fun b hb ↦
          Finset.le_sup (f := fun p : Heyting.Regular A × Heyting.Regular A ↦
            ((p.1 ⊓ p.2 : Heyting.Regular A) : A)) (b := (a, b)) (Finset.mem_product.mpr ⟨ha, hb⟩)
  have hJ_himp_reg : ∀ {a : Heyting.Regular A}, a ∈ B → ∀ ⦃z : A⦄, z ∈ J → (a : A) ⇨ z ∈ J :=
    fun {a} ha _ hz ↦ by
      obtain ⟨U, hU, rfl⟩ := (hJ_mem _).mp hz
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · refine (hJ_mem _).mpr ⟨{aᶜ}, Finset.singleton_subset_iff.mpr (hB_compl _ ha), ?_⟩
        rw [Finset.sup_singleton, Finset.sup_empty, himp_bot]; exact Heyting.Regular.coe_compl a
      · have hS'ne : (U.image (fun r : Heyting.Regular A ↦ (r : A))).Nonempty := hUne.image _
        have hS'reg : ∀ y ∈ U.image (fun r : Heyting.Regular A ↦ (r : A)), Heyting.IsRegular y :=
          fun _ hy ↦ by rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩; exact r.2
        refine (hJ_mem _).mpr ⟨U.image (fun b : Heyting.Regular A ↦ aᶜ ⊔ b), fun _ hr ↦ by
            rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
            exact hB_sup _ (hB_compl _ ha) _ (hU hb), ?_⟩
        have hreg_himp : ∀ b : Heyting.Regular A, ((aᶜ ⊔ b : Heyting.Regular A) : A) =
            (a : A) ⇨ (b : A) := fun b ↦ by
          have h1 : (aᶜ ⊔ b : Heyting.Regular A) = a ⇨ b := (himp_eq.trans (sup_comm _ _)).symm
          rw [h1]; rfl
        rw [Finset.sup_image]
        refine le_antisymm (Finset.sup_le fun b hb ↦ by
          change ((aᶜ ⊔ b : Heyting.Regular A) : A) ≤ _; rw [hreg_himp b]
          exact himp_le_himp_left (Finset.le_sup (f := fun r : Heyting.Regular A ↦ (r : A)) hb)) ?_
        have hstep := himp_finset_sup_le_of_ndAxiom (InqBTensorAlgebra.ndAxiom_valid (A := A))
          a.2 hS'ne hS'reg
        rw [Finset.sup_image, Finset.sup_image] at hstep
        refine hstep.trans (Finset.sup_le fun b hb ↦ ?_)
        change (a : A) ⇨ (b : A) ≤ _; rw [← hreg_himp b]
        exact Finset.le_sup (f := fun r : Heyting.Regular A ↦ ((aᶜ ⊔ r : Heyting.Regular A) : A)) hb
  have hJ_himp : ∀ ⦃x y : A⦄, x ∈ J → y ∈ J → x ⇨ y ∈ J := fun _ y hx hy ↦ by
    obtain ⟨U, hU, rfl⟩ := (hJ_mem _).mp hx; clear hx
    induction U using Finset.induction_on with
    | empty => simpa using hJ_top
    | insert a T _ ih =>
      rw [Finset.sup_insert, sup_himp_distrib]
      exact hJ_inf (hJ_himp_reg (hU (Finset.mem_insert_self a T)) hy)
        (ih fun r hr ↦ hU (Finset.mem_insert_of_mem hr))
  have hJ_tensor : ∀ ⦃x y : A⦄, x ∈ J → y ∈ J → InqBTensorAlgebra.tensorOp x y ∈ J :=
    fun _ _ hx hy ↦ by
      obtain ⟨U₁, hU₁, rfl⟩ := (hJ_mem _).mp hx; obtain ⟨U₂, hU₂, rfl⟩ := (hJ_mem _).mp hy
      let U₁' := insert (⊥ : Heyting.Regular A) U₁; let U₂' := insert (⊥ : Heyting.Regular A) U₂
      have h1 : U₁'.sup (fun r : Heyting.Regular A ↦ (r : A)) =
          U₁.sup (fun r : Heyting.Regular A ↦ (r : A)) := by
        rw [Finset.sup_insert, Heyting.Regular.coe_bot, bot_sup_eq]
      have h2 : U₂'.sup (fun r : Heyting.Regular A ↦ (r : A)) =
          U₂.sup (fun r : Heyting.Regular A ↦ (r : A)) := by
        rw [Finset.sup_insert, Heyting.Regular.coe_bot, bot_sup_eq]
      rw [← h1, ← h2, InqBTensorAlgebra.tensorOp_finset_sup_nonempty (Finset.insert_nonempty _ _)
        (Finset.insert_nonempty _ _) (fun r : Heyting.Regular A ↦ (r : A))
        (fun r : Heyting.Regular A ↦ (r : A)) (fun r _ ↦ r.2) (fun r _ ↦ r.2)]
      refine (hJ_mem _).mpr ⟨(U₁' ×ˢ U₂').image (fun p : Heyting.Regular A × Heyting.Regular A ↦
          p.1 ⊔ p.2), ?_, ?_⟩
      · intro r hr; rcases Finset.mem_image.mp hr with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact hB_sup _ ((Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hB_bot) (fun h ↦ hU₁ h))
          _ ((Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ hB_bot) (fun h ↦ hU₂ h))
      · rw [Finset.sup_image]
        exact Finset.sup_congr rfl fun p _ ↦ by
          change ((p.1 ⊔ p.2 : Heyting.Regular A) : A) = ((p.1 : A) ⊔ (p.2 : A))ᶜᶜ
          exact Heyting.Regular.coe_sup p.1 p.2
  let K : HeytingSubalgebra A := HeytingSubalgebra.ofSet (J : Set A)
    ⟨hJ_top, hJ_bot, hJ_sup, hJ_inf, hJ_himp⟩
  have hK_fin : Finite K := J.finite_toSet
  have hK_reg : Heyting.IsRegularlyGenerated K :=
    isRegularlyGenerated_subalgebra_of_finset_sup K fun x hx ↦ by
      obtain ⟨U, hU, rfl⟩ := (hJ_mem x).mp hx
      exact ⟨U, fun r hr ↦ (hJ_mem _).mpr ⟨{r}, Finset.singleton_subset_iff.mpr (hU hr), by simp⟩,
        rfl⟩
  exact @eval_eq_top_via_finite_regGen_subalgebra A _ K hJ_tensor hK_fin hK_reg φ hφ v hv
    fun p hp ↦ (hJ_mem _).mpr ⟨{rv p}, Finset.singleton_subset_iff.mpr
      (hB_var p (List.mem_toFinset.mpr (DepFormula.mem_varList_iff.mpr hp))),
      Finset.sup_singleton⟩

/-- Every regularly generated `InqBTensorAlgebra A` (finite or infinite, in any universe) belongs
to the dependence-algebra variety `IsInDA` ($\mathsf{DA}$). -/
theorem isInDA_of_isRegularlyGenerated {A : Type*} [InqBTensorAlgebra A]
    (hreg : Heyting.IsRegularlyGenerated A) : IsInDA A := fun φ ψ hEq v ↦ by
  have hex : ∀ p : ℕ, ∃ (θ : IntFormula ℕ) (w : ℕ → A), IsNegativeValuation w ∧ θ.eval w = v p :=
    fun p ↦ exists_eval_eq_of_mem_regularClosure
      (Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg (v p))
  let θ (p : ℕ) := Classical.choose (hex p)
  let w (p : ℕ) := Classical.choose (Classical.choose_spec (hex p))
  let σ : ℕ → DepFormula ℕ := fun p ↦ DepFormula.ofIntFormula ((θ p).map fun m ↦ Nat.pair p m)
  let μ : ℕ → A := fun k ↦ w (Nat.unpair k).1 (Nat.unpair k).2
  have hμ : IsNegativeValuation μ :=
    fun _ ↦ (Classical.choose_spec (Classical.choose_spec (hex _))).1 _
  have hσ_eval : (fun p ↦ (σ p).eval μ) = v := funext fun p ↦ by
    rw [show (σ p).eval μ = ((θ p).map fun m ↦ Nat.pair p m).eval μ from
      DepFormula.evalWithOp_ofIntFormula _ _ _, IntFormula.eval_map,
      (funext fun m ↦ by simp [μ] : (μ ∘ fun m ↦ Nat.pair p m) = w p)]
    exact (Classical.choose_spec (Classical.choose_spec (hex p))).2
  have hmem : (φ.bind σ).biimp (ψ.bind σ) ∈ inqBTensor :=
    mem_inqBTensor_iff_forall_frsi_dnaValid.mpr fun B _ hB u _ ↦
      (DepFormula.eval_biimp_eq_top_iff u _ _).mpr <| by
        rw [DepFormula.eval_bind, DepFormula.eval_bind]
        exact hEq B hB (fun p ↦ (σ p).eval u)
  have htop := DepFormula.dnaValid_of_mem_inqBTensor (A := A) hmem μ hμ
  rw [DepFormula.eval_biimp_eq_top_iff, DepFormula.eval_bind, DepFormula.eval_bind, hσ_eval] at htop
  exact htop

/-- Every finite nonempty team-downset algebra `TeamDownset α` belongs to `DA`. -/
theorem TeamDownset.isInDA {α : Type*} [Finite α] : IsInDA (TeamDownset α) :=
  isInDA_of_isRegularlyGenerated TeamDownset.isRegularlyGenerated

end AlgebraicCompleteness

/-! ### Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Non-vacuity witness: `Bool` (with `InqBTensorAlgebra.ofBooleanAlgebra Bool`) lies in `DA`. -/
theorem isInDA_bool :
    @IsInDA Bool (InqBTensorAlgebra.ofBooleanAlgebra Bool) :=
  @isInDA_of_isRegularlyGenerated Bool (InqBTensorAlgebra.ofBooleanAlgebra Bool)
    Heyting.isRegularlyGenerated_bool

/-- Non-vacuity witness: `TeamDownset (Fin 2)` is a nontrivial finite RSI dependence algebra. -/
theorem isInDA_teamDownset_fin_two :
    Nontrivial (TeamDownset (Fin 2)) ∧ IsInDA (TeamDownset (Fin 2)) :=
  ⟨TeamDownset.nontrivial_fin_two, TeamDownset.isInDA⟩

/-- Non-tautology witness: excluded middle `p₀ ∨ ¬p₀` is NOT negatively valid in
`TeamDownset (Fin 2)`. -/
theorem not_dnaValid_em_teamDownset_fin_two :
    ¬ DepFormula.DnaValid (TeamDownset (Fin 2))
        ((DepFormula.var (0 : ℕ)).or (DepFormula.var 0).neg) := fun h ↦ by
  let D : TeamDownset (Fin 2) := TeamDownset.powerset ({0} : Set (Fin 2))
  have htop : D ⊔ Dᶜ = ⊤ := by
    simpa [DepFormula.eval] using h (fun _ ↦ D) (fun _ ↦ TeamDownset.isRegular_powerset _)
  have huniv : (Set.univ : Set (Fin 2)) ∈ D ⊔ Dᶜ := htop ▸ TeamDownset.mem_top Set.univ
  rcases huniv with h0 | h1
  · exact (by decide : (1 : Fin 2) ≠ 0) (Set.mem_singleton_iff.mp (h0 (Set.mem_univ 1)))
  · exact TeamDownset.mem_compl_iff.mp h1 0 (Set.mem_univ 0) Set.Subset.rfl

/-- Sharpness counterexample for commutativity in `InqBTensorAlgebra`: on the finite regularly
generated subdirectly irreducible Medvedev algebra `TeamDownset (Fin 2)`, the asymmetric binary
operation `op x y := xᶜᶜ.tensor y` satisfies every `InqBTensorAlgebra` axiom EXCEPT commutativity
(`tensorOp_comm`), yet refutes the `inqBTensor`-valid formula
`((p₀ ∨ ¬ p₀) ⊗ ⊥) ↔ (p₀ ∨ ¬ p₀)` under a negative valuation. -/
theorem exists_noncomm_tensor_op_teamDownset_fin_two :
    ∃ op : TeamDownset (Fin 2) → TeamDownset (Fin 2) → TeamDownset (Fin 2),
      (∀ x y, Heyting.IsRegular x → Heyting.IsRegular y → op x y = (xᶜ ⊓ yᶜ)ᶜ) ∧
      (∀ x y z, op x (y ⊔ z) = op x y ⊔ op x z) ∧
      (∀ x y z k, (x ⇨ z) ⊓ (y ⇨ k) ≤ op x y ⇨ op z k) ∧
      (∃ φ ∈ inqBTensor, ∃ v : ℕ → TeamDownset (Fin 2), IsNegativeValuation v ∧
        φ.evalWithOp op v ≠ ⊤) := by
  let op : TeamDownset (Fin 2) → TeamDownset (Fin 2) → TeamDownset (Fin 2) :=
    fun x y ↦ xᶜᶜ.tensor y
  refine ⟨op, fun x y hx hy ↦ by simp [op, hx.eq, TeamDownset.tensor_eq_of_isRegular hx hy],
    fun x y z ↦ TeamDownset.tensor_sup_left xᶜᶜ y z, fun x y z k ↦ ?_, ?_⟩
  · have hcc : x ⇨ z ≤ xᶜᶜ ⇨ zᶜᶜ := fun t hxz s hst hs ↦
      TeamDownset.mem_compl_compl_iff.mpr fun w hws ↦
        hxz {w} ((Set.singleton_subset_iff.mpr hws).trans hst)
          (TeamDownset.mem_compl_compl_iff.mp hs w hws)
    exact (inf_le_inf_right (y ⇨ k) hcc).trans (TeamDownset.himp_inf_himp_le_tensor xᶜᶜ y zᶜᶜ k)
  · let φ : DepFormula ℕ :=
      (((DepFormula.var 0).or (DepFormula.var 0).neg).tensor .bot).imp
        ((DepFormula.var 0).or (DepFormula.var 0).neg)
    refine ⟨φ, fun t s _ hs ↦ ?_, fun _ ↦ TeamDownset.powerset ({0} : Set (Fin 2)),
      fun _ ↦ TeamDownset.isRegular_powerset _, fun htop ↦ ?_⟩
    · rcases hs with ⟨u, r, hur, hu, hr⟩
      rw [DepFormula.teamModels_bot] at hr; rw [hr, Set.union_empty] at hur; exact hur ▸ hu
    · let D : TeamDownset (Fin 2) := TeamDownset.powerset ({0} : Set (Fin 2))
      have hle : (D ⊔ Dᶜ)ᶜᶜ.tensor ⊥ ≤ D ⊔ Dᶜ := by
        have := htop; simp only [φ, DepFormula.evalWithOp_imp, DepFormula.evalWithOp_tensor,
          DepFormula.evalWithOp_or, DepFormula.evalWithOp_var, DepFormula.evalWithOp_neg,
          DepFormula.evalWithOp_bot, himp_eq_top_iff] at this
        exact this
      have hcc_top : (D ⊔ Dᶜ)ᶜᶜ = ⊤ := by rw [compl_sup, inf_compl_eq_bot, compl_bot]
      have huniv : (Set.univ : Set (Fin 2)) ∈ D ⊔ Dᶜ :=
        hle (by rw [hcc_top]; exact ⟨Set.univ, ∅, Set.union_empty _, TeamDownset.mem_top _,
          TeamDownset.empty_mem _⟩)
      rcases huniv with h0 | h1
      · exact (by decide : (1 : Fin 2) ≠ 0) (Set.mem_singleton_iff.mp (h0 (Set.mem_univ 1)))
      · exact TeamDownset.mem_compl_iff.mp h1 0 (Set.mem_univ 0) Set.Subset.rfl

end Witnesses
