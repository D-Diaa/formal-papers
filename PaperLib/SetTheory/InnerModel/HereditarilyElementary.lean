module

public import PaperLib.SetTheory.InnerModel.HereditarilyLT

/-!
# Forcing Truth Lemma, Maximal Principle, and Shelah's Forcing Elementarity Theorem

For a transitive $\mathrm{ZFC}$-model class `V`, a $V$-regular cardinal $\theta > \omega$, and a
forcing preorder $\mathbb{P} = (pSet, leSet, one) \in H_\theta^V$, this module proves the Forcing
Truth Lemma and Maximal Principle for $H_\theta^V$, characterizes $\Vdash_{\mathbb{P}}$ inside
$H_\theta^V$ via transitive-closure tables, and establishes **Shelah's Forcing Elementarity
Theorem** ([Shelah, *Proper and Improper Forcing*, Theorem III.2.11]): if
$M \prec H_\theta^V$ (`ZFClass.IsElementaryEmbedding M (V.modelHereditarilyLT θ) id`) with
$pSet, leSet \in M$ and $G$ is $V$-generic over $\mathbb{P}$, then $M[G] \prec H_\theta^V[G]$.

## Main declarations

- `ZFClass.IsZFCModel.pfa_truth_modelHereditarilyLT_iff`: Forcing Truth Lemma for $H_\theta^V[G]$.
- `ZFClass.IsZFCModel.exists_uniform_forces_witness_modelHereditarilyLT` and
  `ZFClass.IsZFCModel.exists_forces_witness_modelHereditarilyLT`: Uniform and pointwise Maximal
  Principle for $H_\theta^V$.
- `ZFClass.ForcesSubStep` and `ZFClass.IsZFCModel.forcesSub_iff_table_in_modelHereditarilyLT`:
  internal transitive-closure table characterization of `ForcesSub` in $H_\theta^V$.
- `ZFClass.IsZFCModel.isElementaryEmbedding_genericExtension_of_isElementaryEmbedding`: Shelah's
  elementarity preservation $M \prec H_\theta^V \implies M[G] \prec H_\theta^V[G]$.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

/-! ### 1. Forcing Truth Lemma, Maximal Principle, and Shelah's Elementarity Theorem -/

section ShelahElementarity

private noncomputable def nameValH {M : ZFClass.{u}} (G : Set ZFSet.{u}) (x : M) :
    M.genericExtension G :=
  ⟨ZFSet.nameVal G x.1, ⟨x.1, x.2, rfl⟩⟩

private lemma realize_evalSetTermH {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    {α : Type*} {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t.realize (Sum.elim (fun a ↦ nameValH G (v a)) (fun i ↦ nameValH G (xs i)))).1 =
    ZFSet.nameVal G (evalSetTerm t (fun a ↦ (v a).1) (fun i ↦ (xs i).1)) := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact Empty.elim f

private lemma evalSetTerm_mem {M : ZFClass.{u}} {α : Type*} {n : ℕ}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    evalSetTerm t (fun a ↦ (v a).1) (fun i ↦ (xs i).1) ∈ M := by
  cases t with
  | var x => cases x with | inl a => exact (v a).2 | inr i => exact (xs i).2
  | func f _ => exact Empty.elim f

private lemma nameValH_snoc {M : ZFClass.{u}} (G : Set ZFSet.{u}) {m : ℕ}
    (xs : Fin m → M) (τ : M) :
    Fin.snoc (α := fun _ ↦ M.genericExtension G) (fun i ↦ nameValH G (xs i)) (nameValH G τ) =
      fun i ↦ nameValH G (Fin.snoc (α := fun _ ↦ M) xs τ i) :=
  funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j

private lemma mDef_fixTail {M : ZFClass.{u}} {m : ℕ} (xs : Fin m → M)
    {P : (Fin (m + 1) → M) → Prop} (hP : M.ModelDef (m + 1) P) :
    M.ModelDef 1 fun ys ↦ P (Fin.cases (ys 0) xs) := by
  obtain ⟨φ, hφ⟩ := hP
  let g : M ⊕ Fin (m + 1) → M ⊕ Fin 1 :=
    Sum.elim Sum.inl (Fin.cases (Sum.inr 0) (fun j : Fin m ↦ Sum.inl (xs j)))
  refine ⟨φ.relabel g, fun ys ↦ ?_⟩
  rw [Formula.realize_relabel]
  have hargs : Sum.elim id ys ∘ g = Sum.elim id (Fin.cases (ys 0) xs) := by
    funext t
    rcases t with _ | k
    · rfl
    · refine Fin.cases rfl (fun i ↦ ?_) k; rfl
  rw [hargs, ← hφ]

private lemma mDef_fixTailSnoc {M : ZFClass.{u}} {m : ℕ} (xs : Fin m → M)
    {P : (Fin (m + 2) → M) → Prop} (hP : M.ModelDef (m + 2) P) :
    M.ModelDef 2 fun ys ↦ P (Fin.cases (ys 0) (Fin.snoc xs (ys 1))) := by
  obtain ⟨φ, hφ⟩ := hP
  let g : M ⊕ Fin (m + 2) → M ⊕ Fin 2 :=
    Sum.elim Sum.inl (Fin.cases (Sum.inr 0)
      (Fin.lastCases (Sum.inr 1) (fun j : Fin m ↦ Sum.inl (xs j))))
  refine ⟨φ.relabel g, fun ys ↦ ?_⟩
  rw [Formula.realize_relabel]
  have hargs : Sum.elim id ys ∘ g = Sum.elim id (Fin.cases (ys 0) (Fin.snoc xs (ys 1))) := by
    funext t
    rcases t with _ | k
    · rfl
    · refine Fin.cases rfl (fun i ↦ ?_) k
      simp only [Function.comp_apply, Sum.elim_inr, g, Fin.cases_succ]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hargs, ← hφ]

/-- **Truth Lemma for $H_\theta^V[G]$**: for any $V$-generic filter $G$ on a forcing preorder
`(pSet, leSet, one) ∈ H_\theta^V`,
$H_\theta^V[G] \models \varphi(\mathrm{val}_G(v), \mathrm{val}_G(xs))$ iff some $p \in G$ forces
$\varphi(v, xs)$ in $H_\theta^V$. -/
theorem IsZFCModel.pfa_truth_modelHereditarilyLT_iff {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ V.modelHereditarilyLT θ) (hleSet : leSet ∈ V.modelHereditarilyLT θ)
    {G : Set ZFSet.{u}} (hG : V.IsGenericFilter pSet leSet one G)
    {α : Type*} (v : α → V.modelHereditarilyLT θ) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula α n) (xs : Fin n → V.modelHereditarilyLT θ),
      φ.Realize
        (fun a ↦ (⟨ZFSet.nameVal G (v a).1, ⟨(v a).1, (v a).2, rfl⟩⟩ :
          (V.modelHereditarilyLT θ).genericExtension G))
        (fun i ↦ (⟨ZFSet.nameVal G (xs i).1, ⟨(xs i).1, (xs i).2, rfl⟩⟩ :
          (V.modelHereditarilyLT θ).genericExtension G)) ↔
      ∃ p ∈ G, PfaForces (V.modelHereditarilyLT θ) pSet leSet p φ
        (fun a ↦ (v a).1) (fun i ↦ (xs i).1) := by
  let H := V.modelHereditarilyLT θ
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass
  have hMemH := hV.mDef_mem_modelHereditarilyLT hθCard
  let vV : α → V := fun a ↦ ⟨(v a).1, (v a).2.1⟩
  intro n φ
  induction φ with
  | falsum => intro _; exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | equal t₁ t₂ =>
    intro xs
    let xsV : Fin _ → V := fun i ↦ ⟨(xs i).1, (xs i).2.1⟩
    change (Term.realize (Sum.elim (fun a ↦ nameValH G (v a)) (fun i ↦ nameValH G (xs i)))
      t₁ = Term.realize (Sum.elim (fun a ↦ nameValH G (v a)) (fun i ↦ nameValH G (xs i)))
      t₂) ↔ _
    rw [Subtype.ext_iff, realize_evalSetTermH, realize_evalSetTermH,
      pfaEq_truth_iff hzf hP hpSet.1 hleSet.1 hG
        (evalSetTerm_mem t₁ vV xsV) (evalSetTerm_mem t₂ vV xsV)]
    rfl
  | rel R ts =>
    intro xs
    cases R
    let xsV : Fin _ → V := fun i ↦ ⟨(xs i).1, (xs i).2.1⟩
    change (Term.realize (Sum.elim (fun a ↦ nameValH G (v a)) (fun i ↦ nameValH G (xs i)))
      (ts 0)).1 ∈ (Term.realize (Sum.elim (fun a ↦ nameValH G (v a))
      (fun i ↦ nameValH G (xs i))) (ts 1)).1 ↔ _
    rw [realize_evalSetTermH, realize_evalSetTermH,
      pfaMem_truth_iff hzf hP hpSet.1 hleSet.1 hG
        (evalSetTerm_mem (ts 0) vV xsV) (evalSetTerm_mem (ts 1) vV xsV)]
    rfl
  | @imp m φ ψ ihφ ihψ =>
    intro xs
    let xsV : Fin m → V := fun i ↦ ⟨(xs i).1, (xs i).2.1⟩
    rw [BoundedFormula.realize_imp, ihφ xs, ihψ xs]
    constructor
    · intro himp
      let D := pSet.sep fun q ↦
        PfaForces H pSet leSet q (φ.imp ψ) (fun a ↦ (v a).1) (fun i ↦ (xs i).1) ∨
        (PfaForces H pSet leSet q φ (fun a ↦ (v a).1) (fun i ↦ (xs i).1) ∧
          ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
            ¬ PfaForces H pSet leSet r ψ (fun a ↦ (v a).1) (fun i ↦ (xs i).1))
      have hDM : D ∈ V := by
        have hMφ : V.ModelDef 1 fun ys ↦
            PfaForces H pSet leSet (ys 0).1 φ (fun a ↦ (v a).1) (fun i ↦ (xs i).1) :=
          ModelDef.congr (fun _ ↦ Iff.rfl)
            (mDef_fixTail xsV (hV.mDef_pfaForces_modelHereditarilyLT hθCard hpSet.1 hleSet.1 vV φ))
        have hMψ : V.ModelDef 1 fun ys ↦
            PfaForces H pSet leSet (ys 0).1 ψ (fun a ↦ (v a).1) (fun i ↦ (xs i).1) :=
          ModelDef.congr (fun _ ↦ Iff.rfl)
            (mDef_fixTail xsV (hV.mDef_pfaForces_modelHereditarilyLT hθCard hpSet.1 hleSet.1 vV ψ))
        have hMimp : V.ModelDef 1 fun ys ↦
            PfaForces H pSet leSet (ys 0).1 (φ.imp ψ) (fun a ↦ (v a).1) (fun i ↦ (xs i).1) :=
          ModelDef.congr (fun ys ↦ by
            simp only [pfa_imp, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact and_congr_right fun _ ↦
              ⟨fun h q hq hqp hφ ↦ h q.1 hq hqp hφ,
               fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem hpSet.1 hq⟩ hq hqp hφ⟩) <|
            (ModelDef.of_mem_const 0 ⟨pSet, hpSet.1⟩).and <|
            ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet.1⟩).imp <|
              (mDef_pairMem_const htr ⟨leSet, hleSet.1⟩ 0 1).imp <|
              (hMφ.relabel ![0]).imp (hMψ.relabel ![0]))
        have hMnot : V.ModelDef 1 fun ys ↦
            ∀ r ∈ pSet, ZFSet.pair r (ys 0).1 ∈ leSet →
              ¬ PfaForces H pSet leSet r ψ (fun a ↦ (v a).1) (fun i ↦ (xs i).1) :=
          ModelDef.congr (fun ys ↦ by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨fun h r hr hrq ↦ h r.1 hr hrq,
              fun h r hr hrq ↦ h ⟨r, htr.mem_of_mem hpSet.1 hr⟩ hr hrq⟩) <|
            ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet.1⟩).imp <|
              (mDef_pairMem_const htr ⟨leSet, hleSet.1⟩ 0 1).imp (hMψ.relabel ![0]).not)
        exact (hMimp.or (hMφ.and hMnot)).sep_mem htr hzf.satisfiesComprehension hpSet.1
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
        by_cases h1 : PfaForces H pSet leSet q (φ.imp ψ) (fun a ↦ (v a).1) (fun i ↦ (xs i).1)
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl h1⟩, hP.2.2.1 q hq⟩
        · rw [pfa_imp] at h1
          push Not at h1
          obtain ⟨q₁, hq₁, hq₁q, hq₁φ, hnotψ⟩ := h1 hq
          have hno : ∃ q₂ ∈ pSet, ZFSet.pair q₂ q₁ ∈ leSet ∧
              ∀ r ∈ pSet, ZFSet.pair r q₂ ∈ leSet →
                ¬ PfaForces H pSet leSet r ψ (fun a ↦ (v a).1) (fun i ↦ (xs i).1) := by
            by_contra! hall
            exact hnotψ (forces_of_dense hP hq₁ hall)
          obtain ⟨q₂, hq₂, hq₂q₁, hq₂no⟩ := hno
          exact ⟨q₂, ZFSet.mem_sep.mpr ⟨hq₂, .inr ⟨hq₁φ.mono hP hq₂ hq₂q₁, hq₂no⟩⟩,
            hP.2.2.2.1 q₂ hq₂ q₁ hq₁ q hq hq₂q₁ hq₁q⟩
      obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      obtain ⟨_, h1 | ⟨hqφ, hqno⟩⟩ := ZFSet.mem_sep.mp hqD
      · exact ⟨q, hqG, h1⟩
      · exfalso
        obtain ⟨s, hsG, hsψ⟩ := himp ⟨q, hqG, hqφ⟩
        obtain ⟨r, hrG, hrq, hrs⟩ := hG.2.2.2.1 q hqG s hsG
        exact hqno r (hG.1 r hrG) hrq (hsψ.mono hP (hG.1 r hrG) hrs)
    · rintro ⟨p, hpG, hpimp⟩ ⟨q, hqG, hqφ⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      have hr : r ∈ pSet := hG.1 r hrG
      exact ⟨r, hrG, hpimp.2 r hr hrp (hqφ.mono hP hr hrq)⟩
  | @all m φ ih =>
    intro xs
    let xsV : Fin m → V := fun i ↦ ⟨(xs i).1, (xs i).2.1⟩
    rw [BoundedFormula.realize_all]
    constructor
    · intro hall
      let D := pSet.sep fun q ↦
        PfaForces H pSet leSet q φ.all (fun a ↦ (v a).1) (fun i ↦ (xs i).1) ∨
        ∃ τ ∈ H, ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
          ¬ PfaForces H pSet leSet r φ (fun a ↦ (v a).1) (Fin.snoc (fun i ↦ (xs i).1) τ)
      have hDM : D ∈ V := by
        have hMφ2 : V.ModelDef 2 fun ys ↦
            PfaForces H pSet leSet (ys 0).1 φ (fun a ↦ (v a).1)
              (Fin.snoc (fun i ↦ (xs i).1) (ys 1).1) := by
          refine ModelDef.congr (fun ys ↦ ?_)
            (mDef_fixTailSnoc xsV
              (hV.mDef_pfaForces_modelHereditarilyLT hθCard hpSet.1 hleSet.1 vV φ))
          refine iff_of_eq (congrArg (PfaForces H pSet leSet (ys 0).1 φ (fun a ↦ (v a).1))
            (funext fun j ↦ ?_))
          simp only [Fin.cases_succ, xsV]
          exact Fin.lastCases (by simp) (fun i ↦ by simp) j
        have hMall : V.ModelDef 1 fun ys ↦
            PfaForces H pSet leSet (ys 0).1 φ.all (fun a ↦ (v a).1) (fun i ↦ (xs i).1) :=
          ModelDef.congr (fun ys ↦ by
            simp only [pfa_all]
            exact and_congr_right fun _ ↦
              ⟨fun h τ hτ ↦ h τ.1 hτ, fun h τ hτ ↦ h ⟨τ, modelHereditarilyLT_subset V θ hτ⟩ hτ⟩) <|
            (ModelDef.of_mem_const 0 ⟨pSet, hpSet.1⟩).and
              (ModelDef.all ((hMemH.relabel ![0]).imp (hMφ2.relabel ![1, 0])))
        have hMno : V.ModelDef 1 fun ys ↦
            ∃ τ : V, τ.1 ∈ H ∧ ∀ r : V, r.1 ∈ pSet → ZFSet.pair r.1 (ys 0).1 ∈ leSet →
              ¬ PfaForces H pSet leSet r.1 φ (fun a ↦ (v a).1)
                (Fin.snoc (fun i ↦ (xs i).1) τ.1) :=
          ModelDef.congr (fun _ ↦ Iff.rfl) <|
            ModelDef.ex ((hMemH.relabel ![0]).and <|
              ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet.1⟩).imp <|
                (mDef_pairMem_const htr ⟨leSet, hleSet.1⟩ 0 2).imp (hMφ2.relabel ![0, 1]).not))
        refine (ModelDef.congr (fun ys ↦ or_congr_right
          ⟨fun ⟨τ, hτ, hno⟩ ↦ ⟨⟨τ, hτ.1⟩, hτ, fun r hr hrq ↦ hno r.1 hr hrq⟩,
           fun ⟨τ, hτ, hno⟩ ↦ ⟨τ.1, hτ, fun r hr hrq ↦
             hno ⟨r, htr.mem_of_mem hpSet.1 hr⟩ hr hrq⟩⟩) (hMall.or hMno)).sep_mem
          htr hzf.satisfiesComprehension hpSet.1
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
        by_cases h1 : PfaForces H pSet leSet q φ.all (fun a ↦ (v a).1) (fun i ↦ (xs i).1)
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl h1⟩, hP.2.2.1 q hq⟩
        · rw [pfa_all] at h1
          push Not at h1
          obtain ⟨τ, hτ, hnot⟩ := h1 hq
          have hno : ∃ q₁ ∈ pSet, ZFSet.pair q₁ q ∈ leSet ∧
              ∀ r ∈ pSet, ZFSet.pair r q₁ ∈ leSet →
                ¬ PfaForces H pSet leSet r φ (fun a ↦ (v a).1) (Fin.snoc (fun i ↦ (xs i).1) τ) := by
            by_contra! hcont
            exact hnot (forces_of_dense hP hq hcont)
          obtain ⟨q₁, hq₁, hq₁q, hq₁no⟩ := hno
          exact ⟨q₁, ZFSet.mem_sep.mpr ⟨hq₁, .inr ⟨τ, hτ, hq₁no⟩⟩, hq₁q⟩
      obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      obtain ⟨_, h1 | ⟨τ, hτ, hqno⟩⟩ := ZFSet.mem_sep.mp hqD
      · exact ⟨q, hqG, h1⟩
      · exfalso
        have hreal : φ.Realize (fun a ↦ nameValH G (v a))
            (Fin.snoc (fun i ↦ nameValH G (xs i)) (nameValH G ⟨τ, hτ⟩)) :=
          hall (nameValH G ⟨τ, hτ⟩)
        rw [nameValH_snoc] at hreal
        obtain ⟨s, hsG, hsφ⟩ := (ih (Fin.snoc xs ⟨τ, hτ⟩)).mp hreal
        obtain ⟨r, hrG, hrq, hrs⟩ := hG.2.2.2.1 q hqG s hsG
        have hsnoc' : (fun i ↦ (Fin.snoc (α := fun _ ↦ H) xs ⟨τ, hτ⟩ i).1) =
            Fin.snoc (fun i ↦ (xs i).1) τ :=
          funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
        exact hqno r (hG.1 r hrG) hrq (hsnoc' ▸ hsφ.mono hP (hG.1 r hrG) hrs)
    · rintro ⟨p, hpG, hpall⟩ y
      obtain ⟨τ, hτ, hyEq⟩ := y.2
      have hy : y = nameValH G ⟨τ, hτ⟩ := Subtype.ext hyEq.symm
      rw [hy]
      change φ.Realize (fun a ↦ nameValH G (v a))
        (Fin.snoc (fun i ↦ nameValH G (xs i)) (nameValH G ⟨τ, hτ⟩))
      rw [nameValH_snoc]
      have hsnoc' : (fun i ↦ (Fin.snoc (α := fun _ ↦ H) xs ⟨τ, hτ⟩ i).1) =
          Fin.snoc (fun i ↦ (xs i).1) τ :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
      exact (ih (Fin.snoc xs ⟨τ, hτ⟩)).mpr ⟨p, hpG, hsnoc'.symm ▸ hpall.2 τ hτ⟩

/-- **Uniform Maximal Principle for $H_\theta^V$**: given `pSet, leSet, one ∈ H_\theta^V` and
`H_\theta^V`-name parameters `v, xs`, there exists a single name `τ ∈ H_\theta^V` such that
every `q ∈ pSet` forcing `∃ y, φ(v, xs, y)` in $H_\theta^V$ already forces `φ(v, xs, τ)` in
$H_\theta^V$. -/
theorem IsZFCModel.exists_uniform_forces_witness_modelHereditarilyLT {V : ZFClass.{u}}
    (hV : V.IsZFCModel) {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ V.modelHereditarilyLT θ) (hleSet : leSet ∈ V.modelHereditarilyLT θ)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → V.modelHereditarilyLT θ) (xs : Fin n → V.modelHereditarilyLT θ) :
    ∃ τ ∈ V.modelHereditarilyLT θ, ∀ q ∈ pSet,
      PfaForces (V.modelHereditarilyLT θ) pSet leSet q φ.ex
        (fun a ↦ (v a).1) (fun i ↦ (xs i).1) →
      PfaForces (V.modelHereditarilyLT θ) pSet leSet q φ
        (fun a ↦ (v a).1) (Fin.snoc (fun i ↦ (xs i).1) τ) := by
  let H := V.modelHereditarilyLT θ
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hHtr := hV.isTransitiveClass_modelHereditarilyLT θ
  have hMemH := hV.mDef_mem_modelHereditarilyLT hθCard
  let vV : α → V := fun a ↦ ⟨(v a).1, (v a).2.1⟩
  let xsV : Fin n → V := fun i ↦ ⟨(xs i).1, (xs i).2.1⟩
  have hFdef : V.ModelDef 2 fun ys ↦
      PfaForces H pSet leSet (ys 0).1 φ (fun a ↦ (v a).1)
        (Fin.snoc (fun i ↦ (xs i).1) (ys 1).1) := by
    refine ModelDef.congr (fun ys ↦ ?_)
      (mDef_fixTailSnoc xsV (hV.mDef_pfaForces_modelHereditarilyLT hθCard hpSet.1 hleSet.1 vV φ))
    refine iff_of_eq (congrArg (PfaForces H pSet leSet (ys 0).1 φ (fun a ↦ (v a).1))
      (funext fun j ↦ ?_))
    simp only [Fin.cases_succ, xsV]
    exact Fin.lastCases (by simp) (fun i ↦ by simp) j
  let D := pSet.sep fun q ↦
    ∃ τ ∈ H, PfaForces H pSet leSet q φ (fun a ↦ (v a).1) (Fin.snoc (fun i ↦ (xs i).1) τ)
  have hDM : D ∈ V :=
    (ModelDef.congr (fun ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero]
      exact ⟨fun ⟨τ, hτH, hf⟩ ↦ ⟨⟨τ, hτH.1⟩, hτH, hf⟩, fun ⟨τ, hτH, hf⟩ ↦ ⟨τ.1, hτH, hf⟩⟩) <|
      ModelDef.ex ((hMemH.relabel ![0]).and (hFdef.relabel ![1, 0]))).sep_mem
      htr hzf.satisfiesComprehension hpSet.1
  obtain ⟨A, hAM, hAD, hAanti, hAmax⟩ :=
    hV.exists_maxAntichain_subset hP hpSet.1 hleSet.1 hDM ZFSet.sep_subset
  -- Choose a witness `τ_a ∈ H` of minimal rank for each `a ∈ A`.
  let HasW : V → V → Prop := fun a y ↦
    y.1.IsOrdinal ∧ ∃ S τ : V, S.1 = rankSlice V y.1.rank ∧ τ.1 ∈ S.1 ∧ τ.1 ∈ H ∧
      PfaForces H pSet leSet a.1 φ (fun b ↦ (v b).1) (Fin.snoc (fun i ↦ (xs i).1) τ.1)
  have hHasW : V.ModelDef 2 fun ys ↦ HasW (ys 0) (ys 1) :=
    ModelDef.congr (fun ys ↦ by
      simp only [HasW, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨hOrd, S, τ, hS, hτS, hτH, hf⟩ ↦ ⟨S, τ, ⟨hOrd, hS⟩, hτS, hτH, hf⟩,
        fun ⟨S, τ, ⟨hOrd, hS⟩, hτS, hτH, hf⟩ ↦ ⟨hOrd, S, τ, hS, hτS, hτH, hf⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isRankSlice.toModelDef hzf).relabel ![3, 1]).and <|
        (ModelDef.of_mem 0 1).and ((hMemH.relabel ![0]).and (hFdef.relabel ![2, 0]))
  let Rmin : V → V → Prop := fun a y ↦ HasW a y ∧ ∀ γ : V, γ.1 ∈ y.1 → ¬ HasW a γ
  have hRmin : V.ModelDef 2 fun ys ↦ Rmin (ys 0) (ys 1) :=
    ModelDef.congr (fun ys ↦ by
      simp only [Rmin, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      hHasW.and (ModelDef.all ((ModelDef.of_mem 0 2).imp ((hHasW.relabel ![1, 0]).not)))
  have htot : ∀ a : V, a.1 ∈ A → ∃! y : V, Rmin a y := fun a haA ↦ by
    obtain ⟨_, τ, hτH, hτf⟩ := ZFSet.mem_sep.mp (hAD haA)
    let Sord : Set Ordinal.{u} := {o | ∃ ho : o.toZFSet ∈ V, HasW a ⟨o.toZFSet, ho⟩}
    have hSne : Sord.Nonempty := by
      let o := τ.rank + 1
      have hoV : o.toZFSet ∈ V :=
        hV.isZFModel.succ_ord_mem (hV.isZFModel.pfa_rank_mem hτH.1)
      refine ⟨o, hoV, ZFSet.isOrdinal_toZFSet o,
        ⟨rankSlice V o, hV.isZFModel.pfa_rSlice_mem hoV⟩,
        ⟨τ, hτH.1⟩, by rw [Ordinal.rank_toZFSet], mem_rankSlice_iff.mpr
          ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ _), hτH.1⟩, hτH, hτf⟩
    obtain ⟨ho₀, hHas0⟩ := csInf_mem hSne
    refine ⟨⟨(sInf Sord).toZFSet, ho₀⟩, ⟨hHas0, fun γ hγ hγHas ↦ ?_⟩, fun y hy ↦ ?_⟩
    · obtain ⟨o, ho, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      have hoS : o ∈ Sord := ⟨hγEq ▸ γ.2, by convert hγHas using 1; exact Subtype.ext hγEq⟩
      exact not_le_of_gt ho (csInf_le (OrderBot.bddBelow Sord) hoS)
    · have hyOrd : y.1.IsOrdinal := hy.1.1
      have hyEq : y.1.rank.toZFSet = y.1 := hyOrd.toZFSet_rank_eq
      have hyS : y.1.rank ∈ Sord :=
        ⟨hyEq.symm ▸ y.2, by convert hy.1 using 1; exact Subtype.ext hyEq⟩
      have hle : sInf Sord ≤ y.1.rank := csInf_le (OrderBot.bddBelow Sord) hyS
      have hge : y.1.rank ≤ sInf Sord := by
        by_contra! hlt
        exact hy.2 ⟨(sInf Sord).toZFSet, ho₀⟩
          (hyEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hHas0
      exact Subtype.ext (hyEq.symm.trans (congrArg Ordinal.toZFSet (le_antisymm hge hle)))
  obtain ⟨Rα, hRαM, hRα⟩ := hRmin.replacement hzf.satisfiesReplacement hAM htot
  let B := ZFSet.sUnion (ZFSet.iUnion fun y : Rα ↦ {rankSlice V y.1.rank})
  have hBM : B ∈ V := by
    let Rslice : V → V → Prop := fun y S ↦ y.1 ∈ Rα ∧ y.1.IsOrdinal ∧ S.1 = rankSlice V y.1.rank
    have hRsliceDef : V.ModelDef 2 fun xs ↦ Rslice (xs 0) (xs 1) :=
      ModelDef.congr (fun (xs : Fin 2 → V) ↦ by
        dsimp only [Rslice, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl) <|
        (ModelDef.of_mem_const 0 ⟨Rα, hRαM⟩).and
          ((uDef_isRankSlice.toModelDef hzf).relabel ![0, 1])
    obtain ⟨RF, hRFM, hRF⟩ :=
      hRsliceDef.replacement hzf.satisfiesReplacement hRαM fun y hyR ↦ by
        obtain ⟨_, _, _, hmin⟩ := (hRα y.1).mp hyR
        exact ⟨(⟨rankSlice V y.1.rank,
            hV.isZFModel.pfa_rSlice_mem (hV.isZFModel.pfa_rank_mem y.2)⟩ : V),
          ⟨hyR, hmin.1.1, rfl⟩, fun (S : V) ⟨_, _, hS⟩ ↦ Subtype.ext hS⟩
    have hBEq : B = ZFSet.sUnion RF := ZFSet.ext fun z ↦ by
      simp only [B, ZFSet.mem_sUnion, ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists]
      refine ⟨fun ⟨S, ⟨y, hyR, hS⟩, hzS⟩ ↦ ?_, fun ⟨S, hSRF, hzS⟩ ↦ ?_⟩
      · subst hS
        obtain ⟨_, _, _, hmin⟩ := (hRα y).mp hyR
        have hyV : y ∈ V := htr.mem_of_mem hRαM hyR
        refine ⟨rankSlice V y.rank, ?_, hzS⟩
        exact (hRF (rankSlice V y.rank)).mpr
          ⟨hV.isZFModel.pfa_rSlice_mem (hV.isZFModel.pfa_rank_mem hyV),
            ⟨y, hyV⟩, hyR, ⟨hyR, hmin.1.1, rfl⟩⟩
      · obtain ⟨_, y, _, hyR, _, hSeq⟩ := (hRF S).mp hSRF
        exact ⟨S, ⟨y.1, hyR, hSeq⟩, hzS⟩
    exact hBEq ▸ hrud.sUnion_mem hRFM
  have hChoiceDef : V.ModelDef 2 fun xs ↦
      PfaForces H pSet leSet (xs 0).1 φ (fun b ↦ (v b).1) (Fin.snoc (fun i ↦ (xsV i).1) (xs 1).1) ∧
        (xs 1).1 ∈ H :=
    ModelDef.congr (fun _ ↦ Iff.rfl) (hFdef.and (hMemH.relabel ![1]))
  obtain ⟨f, hfM, hfFunc, hfSpec⟩ :=
    hV.pfa_exists_choice hAM hBM
      (R := fun a τ ↦ PfaForces H pSet leSet a φ (fun b ↦ (v b).1)
        (Fin.snoc (fun i ↦ (xsV i).1) τ) ∧ τ ∈ H)
      hChoiceDef fun a haA ↦ by
      obtain ⟨y, hyR, _⟩ := htot ⟨a, htr.mem_of_mem hAM haA⟩ haA
      have hyRα : y.1 ∈ Rα := (hRα y.1).mpr ⟨y.2, ⟨a, htr.mem_of_mem hAM haA⟩, haA, hyR⟩
      obtain ⟨_, S, τ, hS, hτS, hτH, hτf⟩ := hyR.1
      have hτB : τ.1 ∈ B := by
        simp only [B, ZFSet.mem_sUnion, ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists]
        refine ⟨rankSlice V y.1.rank, ⟨y.1, hyRα, rfl⟩, ?_⟩
        rw [← hS]; exact hτS
      exact ⟨τ.1, hτB, ⟨hτf, hτH⟩⟩
  -- Construct the mixed name restricted to `U.prod pSet ∈ H` so that `τ ∈ H`.
  let U := ZFSet.trcl (ZFSet.sUnion (ZFSet.pfaRn f))
  have hUH : U ∈ H := by
    have hRanV : ZFSet.pfaRn f ∈ V := hzf.zfRan_mem hfM
    have hRanSub : ∀ σ ∈ ZFSet.pfaRn f, σ ∈ H := fun σ hσ ↦ by
      obtain ⟨a, ha⟩ := ZFSet.pfa_mem_ran_i.mp hσ
      have haA : a ∈ A := (ZFSet.pair_mem_prod.mp (hfFunc.1 ha)).1
      exact (hfSpec a haA σ ha).2
    have hRanCard : V.modelCard (ZFSet.pfaRn f) < θ := by
      have hfFuncRan : ZFSet.IsFunc A (ZFSet.pfaRn f) f :=
        ⟨fun z hz ↦ by
          obtain ⟨a, haA, b, _, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hz)
          exact ZFSet.pair_mem_prod.mpr ⟨haA, ZFSet.pfa_mem_ran_i.mpr ⟨a, hz⟩⟩,
         hfFunc.2⟩
      have hleA : V.modelCard (ZFSet.pfaRn f) ≤ V.modelCard A :=
        hV.modelCard_le_of_surjection hAM hRanV hfM hfFuncRan fun σ hσ ↦ by
          obtain ⟨a, ha⟩ := ZFSet.pfa_mem_ran_i.mp hσ
          exact ⟨a, (ZFSet.pair_mem_prod.mp (hfFunc.1 ha)).1, ha⟩
      exact (hleA.trans
        (hV.modelCard_le_of_subset hAM hpSet.1 (hAD.trans ZFSet.sep_subset))).trans_lt
        (by
          have hp_sub : pSet ⊆ ZFSet.trcl {pSet} := fun z hz ↦
            ZFSet.isTransitive_trcl {pSet} pSet
              (ZFSet.subset_trcl {pSet} (ZFSet.mem_singleton.mpr rfl)) hz
          exact (hV.modelCard_le_of_subset hpSet.1
            (hzf.trcl_mem (hrud.singleton_mem hpSet.1)) hp_sub).trans_lt hpSet.2)
    have hRanH : ZFSet.pfaRn f ∈ H :=
      hV.subset_modelHereditarilyLT_mem_of_modelCard_lt hθCard hθReg hω hRanV hRanSub hRanCard
    exact hV.trcl_mem_modelHereditarilyLT hθCard hθReg hω
      ((hV.isRudimentaryClosed_modelHereditarilyLT hθCard hθReg hω).sUnion_mem hRanH)
  have hHrud := hV.isRudimentaryClosed_modelHereditarilyLT hθCard hθReg hω
  let τ := (U.prod pSet).sep fun z ↦
    ∃ π r : ZFSet.{u}, z = ZFSet.pair π r ∧
      ∃ a ∈ A, ∃ σ s : ZFSet.{u}, ZFSet.pair a σ ∈ f ∧ ZFSet.pair π s ∈ σ ∧
        ZFSet.pair r a ∈ leSet ∧ ZFSet.pair r s ∈ leSet
  have hτV : τ ∈ V :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨π, r, hz, a, ha, σ, s, haf, hπs, hra, hrs⟩
        exact ⟨⟨π, pfa_pairL_mem htr (hz ▸ (xs 0).2)⟩, ⟨r, pfa_pairR_mem htr (hz ▸ (xs 0).2)⟩,
          hz, ⟨a, htr.mem_of_mem hAM ha⟩, ha,
          ⟨σ, pfa_pairR_mem htr (htr.mem_of_mem hfM haf)⟩,
          ⟨s, pfa_pairR_mem htr (htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hfM haf)) hπs)⟩,
          haf, hπs, hra, hrs⟩
      · rintro ⟨π, r, hz, a, ha, σ, s, haf, hπs, hra, hrs⟩
        exact ⟨π.1, r.1, hz, a.1, ha, σ.1, s.1, haf, hπs, hra, hrs⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
        ModelDef.ex <| ModelDef.ex <|
          (mDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and <|
          ((uDef_pairMem.toModelDef htr).relabel ![4, 0, 1]).and <|
          (mDef_pairMem_const htr ⟨leSet, hleSet.1⟩ 3 2).and <|
          (mDef_pairMem_const htr ⟨leSet, hleSet.1⟩ 3 0)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hUH.1 hpSet.1)
  have hτH : τ ∈ H :=
    hV.subset_mem_modelHereditarilyLT hθCard hθReg hω (hHrud.prod_mem hUH hpSet) hτV
      fun _ hz ↦ (ZFSet.mem_sep.mp hz).1
  have hτMix : ∀ a ∈ A, ∀ σ, ZFSet.pair a σ ∈ f → ForcesEq pSet leSet a τ σ := fun a haA σ haf ↦ by
    have hap : a ∈ pSet := hAanti.1 haA
    refine ⟨forcesSub_iff.mpr ⟨hap, fun π r hπr hr q hq hqa hqr ↦ ?_⟩,
      forcesSub_iff.mpr ⟨hap, fun π s hπs hs q hq hqa hqs ↦ ?_⟩⟩
    · obtain ⟨_, π', r', hEq, a', ha'A, σ', s', ha'f, hπ's', hr'a', hr's'⟩ := ZFSet.mem_sep.mp hπr
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hqa' : ZFSet.pair q a' ∈ leSet := hP.2.2.2.1 q hq r hr a' (hAanti.1 ha'A) hqr hr'a'
      have haEq : a' = a := by
        by_contra hne
        exact hAanti.2 a' ha'A a haA hne ⟨hAanti.1 ha'A, hap, q, hq, hqa', hqa⟩
      have hσEq : σ' = σ := hfFunc.isZFPartialFunc.2 a σ' σ (haEq ▸ ha'f) haf
      have hs'p : s' ∈ pSet := (ZFSet.pair_mem_prod.mp (hP.2.1 hr's')).2
      have hqs' : ZFSet.pair q s' ∈ leSet := hP.2.2.2.1 q hq r hr s' hs'p hqr hr's'
      exact ⟨q, hq, hP.2.2.1 q hq, π, s', hσEq ▸ hπ's', hs'p, hqs',
        forcesSub_refl hP hq, forcesSub_refl hP hq⟩
    · have hπU : π ∈ U := by
        have hσran : σ ∈ ZFSet.pfaRn f := ZFSet.pfa_mem_ran_i.mpr ⟨a, haf⟩
        have hpairU : ZFSet.pair π s ∈ U :=
          ZFSet.subset_trcl _ (ZFSet.mem_sUnion.mpr ⟨σ, hσran, hπs⟩)
        exact ZFSet.isTransitive_trcl _ ({π, s} : ZFSet.{u})
          (ZFSet.isTransitive_trcl _ (ZFSet.pair π s) hpairU
            (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
          (ZFSet.mem_insert _ _)
      have hmem : ZFSet.pair π q ∈ τ := ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hπU, hq⟩, π, q, rfl, a, haA, σ, s, haf, hπs, hqa, hqs⟩
      exact ⟨q, hq, hP.2.2.1 q hq, π, q, hmem, hq, hP.2.2.1 q hq,
        forcesSub_refl hP hq, forcesSub_refl hP hq⟩
  refine ⟨τ, hτH, fun q hq hqex ↦ forces_of_dense hP hq fun r hr hrq ↦ ?_⟩
  have hrex : PfaForces H pSet leSet r φ.ex (fun a ↦ (v a).1) (fun i ↦ (xs i).1) :=
    hqex.mono hP hr hrq
  rw [pfa_ex_iff] at hrex
  obtain ⟨r₁, hr₁, hr₁r, σ₀, hσ₀H, hr₁φ⟩ := hrex.2 r hr (hP.2.2.1 r hr)
  have hr₁D : r₁ ∈ D := ZFSet.mem_sep.mpr ⟨hr₁, σ₀, hσ₀H, hr₁φ⟩
  obtain ⟨a, haA, _, _, s, hs, hsr₁, hsa⟩ := hAmax r₁ hr₁D
  obtain ⟨σ, haf, _⟩ := hfFunc.2 a haA
  have haφ := (hfSpec a haA σ haf).1
  have haEq := hτMix a haA σ haf
  have hsφ : PfaForces H pSet leSet s φ (fun b ↦ (v b).1) (Fin.snoc (fun i ↦ (xs i).1) σ) :=
    haφ.mono hP hs hsa
  have hsEq : ForcesEq pSet leSet s τ σ := ForcesEq.mono hP hs hsa haEq
  have hcongr : PfaForces H pSet leSet s φ (fun b ↦ (v b).1) (Fin.snoc (fun i ↦ (xs i).1) τ) :=
    hsφ.congr_eq hP (fun _ ↦ forcesEq_refl hP hs)
      (fun j ↦ Fin.lastCases (by simpa using hsEq.symm)
        (fun i ↦ by simpa using forcesEq_refl (σ := (xs i).1) hP hs) j)
  exact ⟨s, hs, hP.2.2.2.1 s hs r₁ hr₁ r hr hsr₁ hr₁r, hcongr⟩

/-- **Maximal Principle for $H_\theta^V$**: if `p ⊩_H ∃ y, φ(v, xs, y)`, then there exists a name
`τ ∈ H_\theta^V` such that `p ⊩_H φ(v, xs, τ)`. -/
theorem IsZFCModel.exists_forces_witness_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ V.modelHereditarilyLT θ) (hleSet : leSet ∈ V.modelHereditarilyLT θ)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → V.modelHereditarilyLT θ) (xs : Fin n → V.modelHereditarilyLT θ)
    (hfor : PfaForces (V.modelHereditarilyLT θ) pSet leSet p φ.ex
      (fun a ↦ (v a).1) (fun i ↦ (xs i).1)) :
    ∃ τ ∈ V.modelHereditarilyLT θ,
      PfaForces (V.modelHereditarilyLT θ) pSet leSet p φ
        (fun a ↦ (v a).1) (Fin.snoc (fun i ↦ (xs i).1) τ) := by
  obtain ⟨τ, hτH, hunif⟩ :=
    hV.exists_uniform_forces_witness_modelHereditarilyLT hθCard hθReg hω hP hpSet hleSet φ v xs
  exact ⟨τ, hτH, hunif p hfor.mem_pSet hfor⟩

private theorem uDef_pairPairMem :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ (xs 3).1) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨_, ?_⟩, rfl, h⟩, fun ⟨_, hu, h⟩ ↦ hu ▸ h⟩
    have h1 := hM.mem_of_mem (xs 3).2 h
    have h2 := hM.mem_of_mem h1 (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
    exact hM.mem_of_mem h2 (ZFSet.mem_singleton.mpr rfl))
    (UniformDef.ex ((uDef_isPair.relabel ![1, 2, 0]).and (uDef_pairMem.relabel ![0, 3, 4])))

/-- Single-step recursive consistency condition for an internal `ForcesSub` table `F` on `T × T`. -/
def ForcesSubStep (pSet leSet c d F S : ZFSet.{u}) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ S ↔
    q ∈ pSet ∧
    ∀ π s : ZFSet.{u}, ZFSet.pair π s ∈ c → s ∈ pSet →
      ∀ q' ∈ pSet, ZFSet.pair q' q ∈ leSet → ZFSet.pair q' s ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q' ∈ leSet ∧
          ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ d ∧ s' ∈ pSet ∧
            ZFSet.pair r s' ∈ leSet ∧
            (∃ S1, ZFSet.pair (ZFSet.pair π π') S1 ∈ F ∧ r ∈ S1) ∧
            (∃ S2, ZFSet.pair (ZFSet.pair π' π) S2 ∈ F ∧ r ∈ S2)

private theorem uDef_forcesSubBody :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦
        (xs 5).1 ∈ (xs 0).1 ∧
        ∀ π s : ZFSet.{u}, ZFSet.pair π s ∈ (xs 2).1 → s ∈ (xs 0).1 →
          ∀ q' ∈ (xs 0).1, ZFSet.pair q' (xs 5).1 ∈ (xs 1).1 → ZFSet.pair q' s ∈ (xs 1).1 →
            ∃ r ∈ (xs 0).1, ZFSet.pair r q' ∈ (xs 1).1 ∧
              ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ (xs 3).1 ∧ s' ∈ (xs 0).1 ∧
                ZFSet.pair r s' ∈ (xs 1).1 ∧
                (∃ S1, ZFSet.pair (ZFSet.pair π π') S1 ∈ (xs 4).1 ∧ r ∈ S1) ∧
                (∃ S2, ZFSet.pair (ZFSet.pair π' π) S2 ∈ (xs 4).1 ∧ r ∈ S2)) := by
  have pairFst {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b c : ZFSet.{u}}
      (hc : c ∈ M) (hp : ZFSet.pair a b ∈ c) : a ∈ M :=
    hM.mem_of_mem (hM.mem_of_mem (hM.mem_of_mem hc hp)
      (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)
  have pairSnd {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b c : ZFSet.{u}}
      (hc : c ∈ M) (hp : ZFSet.pair a b ∈ c) : b ∈ M :=
    hM.mem_of_mem (hM.mem_of_mem (hM.mem_of_mem hc hp)
      (by rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
      (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
  have hinner : UniformDef IsTransitiveClass.{u} 9
      (fun M ys ↦
        ∃ r : M, r.1 ∈ (ys 3).1 ∧ ZFSet.pair r.1 (ys 0).1 ∈ (ys 4).1 ∧
          ∃ π' s' : M, ZFSet.pair π'.1 s'.1 ∈ (ys 6).1 ∧ s'.1 ∈ (ys 3).1 ∧
            ZFSet.pair r.1 s'.1 ∈ (ys 4).1 ∧
            (∃ S1 : M, ZFSet.pair (ZFSet.pair (ys 2).1 π'.1) S1.1 ∈ (ys 7).1 ∧ r.1 ∈ S1.1) ∧
            (∃ S2 : M, ZFSet.pair (ZFSet.pair π'.1 (ys 2).1) S2.1 ∈ (ys 7).1 ∧ r.1 ∈ S2.1)) :=
    UniformDef.congr (fun _ _ ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      UniformDef.ex ((UniformDef.of_mem 0 4).and <|
        (uDef_pairMem.relabel ![0, 1, 5]).and <|
        UniformDef.ex (UniformDef.ex
          ((uDef_pairMem.relabel ![1, 0, 9]).and <|
          (UniformDef.of_mem 0 6).and <|
          (uDef_pairMem.relabel ![2, 0, 7]).and <|
          (UniformDef.ex ((uDef_pairPairMem.relabel ![6, 2, 0, 11]).and
            (UniformDef.of_mem 3 0))).and <|
          (UniformDef.ex ((uDef_pairPairMem.relabel ![2, 6, 0, 11]).and
            (UniformDef.of_mem 3 0))))))
  refine UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨fun h π s hπs hs q' hq' hq'q hq's ↦ ?_,
      fun h π s hπs hs q' hq' hq'q hq's ↦ ?_⟩
    · obtain ⟨r, hr, hrq', π', s', hπ's', hs', hrs', ⟨S1, hS1, hrS1⟩, ⟨S2, hS2, hrS2⟩⟩ :=
        h π.1 s.1 hπs hs q'.1 hq' hq'q hq's
      exact ⟨⟨r, hM.mem_of_mem (xs 0).2 hr⟩, hr, hrq',
        ⟨π', pairFst hM (xs 3).2 hπ's'⟩, ⟨s', pairSnd hM (xs 3).2 hπ's'⟩,
        hπ's', hs', hrs',
        ⟨⟨S1, pairSnd hM (xs 4).2 hS1⟩, hS1, hrS1⟩,
        ⟨⟨S2, pairSnd hM (xs 4).2 hS2⟩, hS2, hrS2⟩⟩
    · obtain ⟨r, hr, hrq', π', s', hπ's', hs', hrs', ⟨S1, hS1, hrS1⟩, ⟨S2, hS2, hrS2⟩⟩ :=
        h ⟨π, pairFst hM (xs 2).2 hπs⟩ ⟨s, pairSnd hM (xs 2).2 hπs⟩ hπs hs
          ⟨q', hM.mem_of_mem (xs 0).2 hq'⟩ hq' hq'q hq's
      exact ⟨r.1, hr, hrq', π'.1, s'.1, hπ's', hs', hrs',
        ⟨S1.1, hS1, hrS1⟩, ⟨S2.1, hS2, hrS2⟩⟩) <|
    (UniformDef.of_mem 5 0).and <|
    UniformDef.all (UniformDef.all
      ((uDef_pairMem.relabel ![1, 0, 4]).imp <|
      (UniformDef.of_mem 0 2).imp <|
      UniformDef.all
        ((UniformDef.of_mem 0 3).imp <|
        (uDef_pairMem.relabel ![0, 8, 4]).imp <|
        (uDef_pairMem.relabel ![0, 1, 4]).imp hinner)))

private theorem uDef_forcesSubStep :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ ForcesSubStep (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) :=
  UniformDef.congr (fun _ hC xs ↦ by
    simp only [ForcesSubStep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun h a ↦ h a.1, fun h q ↦
      ⟨fun hq5 ↦ (h ⟨q, hC.mem_of_mem (xs 5).2 hq5⟩).mp hq5,
       fun hq ↦ (h ⟨q, hC.mem_of_mem (xs 0).2 hq.1⟩).mpr hq⟩⟩) <|
    UniformDef.all ((UniformDef.of_mem 0 6).iff (uDef_forcesSubBody.relabel ![1, 2, 3, 4, 5, 0]))

/-- **Internal Table Characterization of `ForcesSub` in $H_\theta^V$**: for `pSet, leSet, p, σ, τ`
in $H_\theta^V$, `ForcesSub pSet leSet p σ τ` holds iff there exist a transitive set
`T ∈ H_\theta^V` and a function table `F ∈ H_\theta^V` (`F ⊆ (T × T) × 𝒫(pSet)`)
satisfying `ForcesSubStep`. -/
theorem IsZFCModel.forcesSub_iff_table_in_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpSet : pSet ∈ V.modelHereditarilyLT θ) (hleSet : leSet ∈ V.modelHereditarilyLT θ)
    (hσ : σ ∈ V.modelHereditarilyLT θ) (hτ : τ ∈ V.modelHereditarilyLT θ) :
    ForcesSub pSet leSet p σ τ ↔
      ∃ T ∈ V.modelHereditarilyLT θ, ∃ F ∈ V.modelHereditarilyLT θ,
        T.IsTransitive ∧ σ ∈ T ∧ τ ∈ T ∧
        (∀ z ∈ F, ∃ c ∈ T, ∃ d ∈ T, ∃ S ⊆ pSet, z = ZFSet.pair (ZFSet.pair c d) S) ∧
        (∀ c ∈ T, ∀ d ∈ T, ∃ S, ZFSet.pair (ZFSet.pair c d) S ∈ F ∧
          ∀ S', ZFSet.pair (ZFSet.pair c d) S' ∈ F → S' = S) ∧
        (∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
          ForcesSubStep pSet leSet c d F S) ∧
        ∃ S, ZFSet.pair (ZFSet.pair σ τ) S ∈ F ∧ p ∈ S := by
  let H := V.modelHereditarilyLT θ
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hHtr := hV.isTransitiveClass_modelHereditarilyLT θ
  have hHrud := hV.isRudimentaryClosed_modelHereditarilyLT hθCard hθReg hω
  constructor
  · intro hfor
    let T := ZFSet.trcl ({σ, τ} : ZFSet.{u})
    have hTH : T ∈ H :=
      hV.trcl_mem_modelHereditarilyLT hθCard hθReg hω (hHrud.upair_mem hσ hτ)
    have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl _
    have hσT : σ ∈ T := ZFSet.subset_trcl _ (ZFSet.mem_insert_iff.mpr (.inl rfl))
    have hτT : τ ∈ T :=
      ZFSet.subset_trcl _ (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    obtain ⟨F, hFV, hFfunc, hFspec⟩ :=
      hzf.exists_forcesSub_table hpSet.1 hleSet.1 hTH.1 hTtr
    have hFsubH : ∀ z ∈ F, z ∈ V.modelHereditarilyLT θ := fun z hz ↦ by
      obtain ⟨u, hu, S, hS, rfl⟩ := ZFSet.mem_prod.mp (hFfunc.1 hz)
      obtain ⟨c, hcT, d, hdT, rfl⟩ := ZFSet.mem_prod.mp hu
      have hSH : S ∈ H := hV.subset_mem_modelHereditarilyLT hθCard hθReg hω hpSet
        (htr.mem_of_mem (hzf.powersetM_mem hpSet.1) hS) (mem_powersetM_iff.mp hS).1
      exact hHrud.pair_mem (hHrud.pair_mem (hHtr.mem_of_mem hTH hcT) (hHtr.mem_of_mem hTH hdT)) hSH
    have hFcard : V.modelCard F < θ := by
      have hTT : T.prod T ∈ H := hHrud.prod_mem hTH hTH
      have hTT_sub : T.prod T ⊆ ZFSet.trcl {T.prod T} := fun z hz ↦
        ZFSet.isTransitive_trcl {T.prod T} (T.prod T)
          (ZFSet.subset_trcl {T.prod T} (ZFSet.mem_singleton.mpr rfl)) hz
      have hTTcard : V.modelCard (T.prod T) < θ :=
        (hV.modelCard_le_of_subset hTT.1 (hzf.trcl_mem (hrud.singleton_mem hTT.1))
          hTT_sub).trans_lt hTT.2
      let Gproj := ((T.prod T).prod F).sep fun w ↦
        ∃ u S, w = ZFSet.pair u (ZFSet.pair u S) ∧ ZFSet.pair u S ∈ F
      have hGprojV : Gproj ∈ V :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          refine ⟨fun ⟨u, S, hw, huS⟩ ↦ ?_, fun ⟨u, S, p, hp, hw, huS⟩ ↦ ⟨u.1, S.1, ?_, huS⟩⟩
          · have huV : u ∈ V := pfa_pairL_mem htr (hw ▸ (xs 0).2)
            have hSV : S ∈ V := pfa_pairR_mem htr (htr.mem_of_mem hFV huS)
            exact ⟨⟨u, huV⟩, ⟨S, hSV⟩, ⟨ZFSet.pair u S, htr.mem_of_mem hFV huS⟩, rfl, hw, huS⟩
          · rw [hw, hp]) <|
          ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and <|
            ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]).and <|
            (mDef_pairMem_const htr ⟨F, hFV⟩ 2 1)).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hTT.1 hFV)
      have hGprojFunc : ZFSet.IsFunc (T.prod T) F Gproj := by
        refine ⟨ZFSet.sep_subset, fun u hu ↦ ?_⟩
        obtain ⟨S, hS, huniq⟩ := hFfunc.2 u hu
        refine ⟨ZFSet.pair u S, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hS⟩, u, S, rfl, hS⟩, fun z' hz' ↦ ?_⟩
        obtain ⟨_, u', S', hEq, hS'⟩ := ZFSet.mem_sep.mp hz'
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        rw [huniq S' hS']
      have hcardLe : V.modelCard F ≤ V.modelCard (T.prod T) :=
        hV.modelCard_le_of_surjection hTT.1 hFV hGprojV hGprojFunc fun z hz ↦ by
          obtain ⟨u, hu, S, _, rfl⟩ := ZFSet.mem_prod.mp (hFfunc.1 hz)
          exact ⟨u, hu, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hz⟩, u, S, rfl, hz⟩⟩
      exact hcardLe.trans_lt hTTcard
    have hFH : F ∈ H :=
      hV.subset_modelHereditarilyLT_mem_of_modelCard_lt hθCard hθReg hω hFV hFsubH hFcard
    obtain ⟨S, hS, _⟩ := hFfunc.2 (ZFSet.pair σ τ) (ZFSet.pair_mem_prod.mpr ⟨hσT, hτT⟩)
    refine ⟨T, hTH, F, hFH, hTtr, hσT, hτT,
      fun z hz ↦ by
        obtain ⟨u, hu, S', hS', rfl⟩ := ZFSet.mem_prod.mp (hFfunc.1 hz)
        obtain ⟨c, hcT, d, hdT, rfl⟩ := ZFSet.mem_prod.mp hu
        exact ⟨c, hcT, d, hdT, S', (mem_powersetM_iff.mp hS').1, rfl⟩,
      fun c hcT d hdT ↦ hFfunc.2 (ZFSet.pair c d) (ZFSet.pair_mem_prod.mpr ⟨hcT, hdT⟩),
      fun c hcT d hdT S' hS' q ↦ by
        rw [hFspec c hcT d hdT S' hS' q, forcesSub_iff]
        refine and_congr_right fun _ ↦
          forall_congr' fun π ↦ forall_congr' fun s ↦
          imp_congr_right fun hπs ↦ imp_congr_right fun _ ↦
          forall_congr' fun q' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
          imp_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ exists_congr fun π' ↦ exists_congr fun s' ↦
          and_congr_right fun hπ's' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        have hπT : π ∈ T := hTtr _
          (hTtr _ (hTtr _ hcT hπs) (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
          (ZFSet.mem_insert _ _)
        have hπ'T : π' ∈ T := hTtr _
          (hTtr _ (hTtr _ hdT hπ's') (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
          (ZFSet.mem_insert _ _)
        obtain ⟨S1, hS1, _⟩ := hFfunc.2 (ZFSet.pair π π') (ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩)
        obtain ⟨S2, hS2, _⟩ := hFfunc.2 (ZFSet.pair π' π) (ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩)
        exact and_congr
          ⟨fun h ↦ ⟨S1, hS1, (hFspec π hπT π' hπ'T S1 hS1 r).mpr h⟩,
           fun ⟨S1', hS1', hr1⟩ ↦ (hFspec π hπT π' hπ'T S1' hS1' r).mp hr1⟩
          ⟨fun h ↦ ⟨S2, hS2, (hFspec π' hπ'T π hπT S2 hS2 r).mpr h⟩,
           fun ⟨S2', hS2', hr2⟩ ↦ (hFspec π' hπ'T π hπT S2' hS2' r).mp hr2⟩,
      S, hS, (hFspec σ hσT τ hτT S hS p).mpr hfor⟩
  · rintro ⟨T, _, F, _, hTtr, hσT, hτT, _, hFtot, hFstep, S, hS, hpS⟩
    let rk (ab : ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} := max ab.1.rank ab.2.rank
    have hmatch : ∀ ab : ZFSet.{u} × ZFSet.{u}, ab.1 ∈ T → ab.2 ∈ T →
        ∀ S', ZFSet.pair (ZFSet.pair ab.1 ab.2) S' ∈ F →
        ∀ q, q ∈ S' ↔ ForcesSub pSet leSet q ab.1 ab.2 := by
      intro ab
      induction ab using (InvImage.wf rk (wellFounded_lt (α := Ordinal.{u}))).induction with
      | h ab ih =>
        rcases ab with ⟨c, d⟩
        intro hcT hdT S' hS' q
        rw [hFstep c hcT d hdT S' hS' q, forcesSub_iff]
        refine and_congr_right fun _ ↦
          forall_congr' fun π ↦ forall_congr' fun s ↦
          imp_congr_right fun hπs ↦ imp_congr_right fun _ ↦
          forall_congr' fun q' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
          imp_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ exists_congr fun π' ↦ exists_congr fun s' ↦
          and_congr_right fun hπ's' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        have hπT : π ∈ T := hTtr _
          (hTtr _ (hTtr _ hcT hπs) (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
          (ZFSet.mem_insert _ _)
        have hπ'T : π' ∈ T := hTtr _
          (hTtr _ (hTtr _ hdT hπ's') (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
          (ZFSet.mem_insert _ _)
        have hlt1 : rk (π, π') < rk (c, d) :=
          max_lt_iff.mpr ⟨(ZFSet.rank_lt_of_pair_mem hπs).trans_le (le_max_left _ _),
            (ZFSet.rank_lt_of_pair_mem hπ's').trans_le (le_max_right _ _)⟩
        have hlt2 : rk (π', π) < rk (c, d) :=
          max_lt_iff.mpr ⟨(ZFSet.rank_lt_of_pair_mem hπ's').trans_le (le_max_right _ _),
            (ZFSet.rank_lt_of_pair_mem hπs).trans_le (le_max_left _ _)⟩
        obtain ⟨S1, hS1, _⟩ := hFtot π hπT π' hπ'T
        obtain ⟨S2, hS2, _⟩ := hFtot π' hπ'T π hπT
        exact and_congr
          ⟨fun ⟨S1', hS1', hr1⟩ ↦ (ih (π, π') hlt1 hπT hπ'T S1' hS1' r).mp hr1,
           fun h ↦ ⟨S1, hS1, (ih (π, π') hlt1 hπT hπ'T S1 hS1 r).mpr h⟩⟩
          ⟨fun ⟨S2', hS2', hr2⟩ ↦ (ih (π', π) hlt2 hπ'T hπT S2' hS2' r).mp hr2,
           fun h ↦ ⟨S2, hS2, (ih (π', π) hlt2 hπ'T hπT S2 hS2 r).mpr h⟩⟩
    exact (hmatch (σ, τ) hσT hτT S hS p).mp hpS

private lemma mem_right_of_pair_mem {C : ZFClass.{u}} (hC : C.IsTransitiveClass)
    {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ C) : b ∈ C :=
  hC.mem_of_mem
    (hC.mem_of_mem hp
      (by rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

private def pfaForcesIdxOf {m : ℕ} : Empty ⊕ Fin m → Fin (m + 3)
  | .inl a => Empty.elim a
  | .inr i => ⟨3 + i.1, by omega⟩

private def pfaForcesPackArgs {C : ZFClass.{u}} {m : ℕ}
    (p le q : C) (xs : Fin m → C) (idx : Fin (m + 3)) : C :=
  match idx.1, idx.2 with
  | 0, _ => p
  | 1, _ => le
  | 2, _ => q
  | k + 3, hk => xs ⟨k, by omega⟩

private def pfaForcesUniformPred (PSub : ∀ C : ZFClass.{u}, (Fin 5 → C) → Prop) :
    ∀ {m : ℕ}, Language.set.BoundedFormula Empty m →
      ∀ C : ZFClass.{u}, (Fin (m + 3) → C) → Prop
  | _, .falsum, _, _ => False
  | _, .equal (.var i₁) (.var i₂), C, args =>
      PSub C ![args 0, args 1, args 2, args (pfaForcesIdxOf i₁), args (pfaForcesIdxOf i₂)] ∧
      PSub C ![args 0, args 1, args 2, args (pfaForcesIdxOf i₂), args (pfaForcesIdxOf i₁)]
  | _, .equal (.func f _) _, _, _ => Empty.elim f
  | _, .equal _ (.func f _), _, _ => Empty.elim f
  | _, .rel R ts, C, args =>
      match R with
      | .mem =>
        match ts 0, ts 1 with
        | .var i₁, .var i₂ =>
            let i₁' := pfaForcesIdxOf i₁
            let i₂' := pfaForcesIdxOf i₂
            (args 2).1 ∈ (args 0).1 ∧
            ∀ q : C, q.1 ∈ (args 0).1 → ZFSet.pair q.1 (args 2).1 ∈ (args 1).1 →
              ∃ r : C, r.1 ∈ (args 0).1 ∧ ZFSet.pair r.1 q.1 ∈ (args 1).1 ∧
                ∃ π' s' : C, ZFSet.pair π'.1 s'.1 ∈ (args i₂').1 ∧ s'.1 ∈ (args 0).1 ∧
                  ZFSet.pair r.1 s'.1 ∈ (args 1).1 ∧
                  PSub C ![args 0, args 1, r, π', args i₁'] ∧
                  PSub C ![args 0, args 1, r, args i₁', π']
        | .func f _, _ => Empty.elim f
        | _, .func f _ => Empty.elim f
  | _, .imp φ ψ, C, args =>
      (args 2).1 ∈ (args 0).1 ∧
      ∀ r : C, r.1 ∈ (args 0).1 → ZFSet.pair r.1 (args 2).1 ∈ (args 1).1 →
        pfaForcesUniformPred PSub φ C (fun j ↦ if j.1 = 2 then r else args j) →
        pfaForcesUniformPred PSub ψ C (fun j ↦ if j.1 = 2 then r else args j)
  | m, .all φ, C, args =>
      (args 2).1 ∈ (args 0).1 ∧
      ∀ τ : C, pfaForcesUniformPred PSub φ C (fun idx : Fin ((m + 1) + 3) ↦
        if h : idx.1 < 3 + m then args ⟨idx.1, by omega⟩ else τ)

/-- **Shelah's Forcing Elementarity Theorem** ([Shelah, *Proper and Improper Forcing*,
Theorem III.2.11]): if $M \prec H_\theta^V$ contains $\mathbb{P} = (pSet, leSet, one)$ and $G$ is
$V$-generic over $\mathbb{P}$, then $M[G] \prec H_\theta^V[G]$. -/
theorem IsZFCModel.isElementaryEmbedding_genericExtension_of_isElementaryEmbedding
    {V M : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hMH : IsElementaryEmbedding M (V.modelHereditarilyLT θ) id)
    (hpSetM : pSet ∈ M) (hleSetM : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : V.IsGenericFilter pSet leSet one G) :
    IsElementaryEmbedding (M.genericExtension G)
      ((V.modelHereditarilyLT θ).genericExtension G) id := by
  let H := V.modelHereditarilyLT θ
  have hHtr := hV.isTransitiveClass_modelHereditarilyLT θ
  have hpSetH : pSet ∈ H := hMH.1 pSet hpSetM
  have hleSetH : leSet ∈ H := hMH.1 leSet hleSetM
  have hsub : M.genericExtension G ⊆ H.genericExtension G := fun _ ⟨τ, hτM, hy⟩ ↦
    ⟨τ, hMH.1 τ hτM, hy⟩
  -- Parameter-free `UniformDef IsTransitiveClass` for `ForcesSub` evaluated on `H`.
  let PSub : ∀ C : ZFClass.{u}, (Fin 5 → C) → Prop := fun C xs ↦
    ∃ T F : C, T.1.IsTransitive ∧ (xs 3).1 ∈ T.1 ∧ (xs 4).1 ∈ T.1 ∧
      (∀ z : C, z.1 ∈ F.1 → ∃ c d S : C, c.1 ∈ T.1 ∧ d.1 ∈ T.1 ∧ S.1 ⊆ (xs 0).1 ∧
        z.1 = ZFSet.pair (ZFSet.pair c.1 d.1) S.1) ∧
      (∀ c d : C, c.1 ∈ T.1 → d.1 ∈ T.1 → ∃ S : C, ZFSet.pair (ZFSet.pair c.1 d.1) S.1 ∈ F.1 ∧
        ∀ S' : C, ZFSet.pair (ZFSet.pair c.1 d.1) S'.1 ∈ F.1 → S' = S) ∧
      (∀ c d S : C, c.1 ∈ T.1 → d.1 ∈ T.1 → ZFSet.pair (ZFSet.pair c.1 d.1) S.1 ∈ F.1 →
        ForcesSubStep (xs 0).1 (xs 1).1 c.1 d.1 F.1 S.1) ∧
      ∃ S : C, ZFSet.pair (ZFSet.pair (xs 3).1 (xs 4).1) S.1 ∈ F.1 ∧ (xs 2).1 ∈ S.1
  have hUForcesSub : UniformDef IsTransitiveClass.{u} 5 PSub := by
    refine UniformDef.congr (fun C hC xs ↦ ?_) <|
      UniformDef.ex <| UniformDef.ex <|
        ((uDef_isTransitive.relabel ![1]).and <|
        (UniformDef.of_mem 5 1).and <|
        (UniformDef.of_mem 6 1).and <|
        (UniformDef.all ((UniformDef.of_mem 0 1).imp <|
          UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
            (UniformDef.of_mem 2 5).and <|
            (UniformDef.of_mem 1 5).and <|
            ((uDef_sub.relabel ![0, 6]).and
              (UniformDef.ex ((uDef_isPair.relabel ![3, 2, 0]).and
                (uDef_isPair.relabel ![0, 1, 4])))))).and <|
        (UniformDef.all <| UniformDef.all <|
          (UniformDef.of_mem 1 3).imp <|
          (UniformDef.of_mem 0 3).imp <|
          UniformDef.ex <|
            ((uDef_pairPairMem.relabel ![2, 1, 0, 3]).and <|
              UniformDef.all
                ((uDef_pairPairMem.relabel ![3, 2, 0, 4]).imp (UniformDef.of_eq 0 1)))).and <|
        (UniformDef.all <| UniformDef.all <| UniformDef.all <|
          (UniformDef.of_mem 2 4).imp <|
          (UniformDef.of_mem 1 4).imp <|
          ((uDef_pairPairMem.relabel ![2, 1, 0, 3]).imp
            ((uDef_forcesSubStep.relabel ![5, 6, 2, 1, 3, 0])))).and <|
        UniformDef.ex ((uDef_pairPairMem.relabel ![6, 7, 0, 1]).and (UniformDef.of_mem 5 0)))
    simp only [PSub, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine exists_congr fun T ↦ exists_congr fun F ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have huniqCongr :
        (∀ c d : C, c.1 ∈ T.1 → d.1 ∈ T.1 → ∃ S : C,
          ZFSet.pair (ZFSet.pair c.1 d.1) S.1 ∈ F.1 ∧
            ∀ S' : C, ZFSet.pair (ZFSet.pair c.1 d.1) S'.1 ∈ F.1 → S' = S) ↔
        (∀ c d : C, c.1 ∈ T.1 → d.1 ∈ T.1 → ∃ S : C,
          ZFSet.pair (ZFSet.pair c.1 d.1) S.1 ∈ F.1 ∧
            ∀ S' : C, ZFSet.pair (ZFSet.pair c.1 d.1) S'.1 ∈ F.1 → S' = S) := Iff.rfl
    refine and_congr ?_ (and_congr huniqCongr (and_congr_right fun _ ↦ Iff.rfl))
    refine forall_congr' fun z ↦ imp_congr_right fun hzF ↦ ⟨?_, ?_⟩
    · intro h
      rcases h with ⟨c, d, S, hcT, hdT, hSp, hz⟩
      have hp1 : ZFSet.pair (ZFSet.pair c.1 d.1) S.1 ∈ F.1 := hz ▸ hzF
      have hpC : ZFSet.pair c.1 d.1 ∈ C :=
        hC.mem_of_mem
          (hC.mem_of_mem (hC.mem_of_mem F.2 hp1)
            (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _))
          (ZFSet.mem_singleton.mpr rfl)
      exact ⟨c, d, S, hcT, hdT, hSp, ⟨ZFSet.pair c.1 d.1, hpC⟩, rfl, hz⟩
    · intro h
      rcases h with ⟨c, d, S, hcT, hdT, hSp, u, hu, hz⟩
      exact ⟨c, d, S, hcT, hdT, hSp, hz.trans (congrArg (fun x ↦ ZFSet.pair x S.1) hu)⟩
  have hSubH : ∀ (p σ τ : H), ForcesSub pSet leSet p.1 σ.1 τ.1 ↔
      PSub H ![⟨pSet, hpSetH⟩, ⟨leSet, hleSetH⟩, p, σ, τ] := by
    intro p σ τ
    rw [hV.forcesSub_iff_table_in_modelHereditarilyLT hθCard hθReg hω hpSetH hleSetH σ.2 τ.2]
    simp only [PSub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]
    constructor
    · rintro ⟨T, hTH, F, hFH, hTtr, hσT, hτT, hFdom, hFtot, hFstep, S, hS, hpS⟩
      refine ⟨⟨T, hTH⟩, ⟨F, hFH⟩, hTtr, hσT, hτT, fun z hzF ↦ ?_,
        fun c d hcT hdT ↦ ?_, fun c d S' hcT hdT hS' ↦ hFstep c.1 hcT d.1 hdT S'.1 hS',
        ⟨S, mem_right_of_pair_mem hHtr (hHtr.mem_of_mem hFH hS)⟩, hS, hpS⟩
      · obtain ⟨c, hcT, d, hdT, S', hSp, hz⟩ := hFdom z.1 hzF
        have hpair : ZFSet.pair (ZFSet.pair c d) S' ∈ F := hz ▸ hzF
        have hS'V : S' ∈ V :=
          mem_right_of_pair_mem hV.isZFModel.isTransitiveClass
            (hV.isZFModel.isTransitiveClass.mem_of_mem hFH.1 hpair)
        exact ⟨⟨c, hHtr.mem_of_mem hTH hcT⟩, ⟨d, hHtr.mem_of_mem hTH hdT⟩,
          ⟨S', hV.subset_mem_modelHereditarilyLT hθCard hθReg hω hpSetH hS'V hSp⟩,
          hcT, hdT, hSp, hz⟩
      · obtain ⟨S', hS', huniq⟩ := hFtot c.1 hcT d.1 hdT
        exact ⟨⟨S', mem_right_of_pair_mem hHtr (hHtr.mem_of_mem hFH hS')⟩,
          hS', fun S'' hS'' ↦ huniq S''.1 hS''⟩
    · rintro ⟨T, F, hTtr, hσT, hτT, hFdom, hFtot, hFstep, S, hS, hpS⟩
      refine ⟨T.1, T.2, F.1, F.2, hTtr, hσT, hτT, fun z hzF ↦ ?_,
        fun c hcT d hdT ↦ ?_, fun c hcT d hdT S' hS' ↦ ?_, S.1, hS, hpS⟩
      · obtain ⟨c, d, S', hcT, hdT, hSp, hz⟩ := hFdom ⟨z, hHtr.mem_of_mem F.2 hzF⟩ hzF
        exact ⟨c.1, hcT, d.1, hdT, S'.1, hSp, hz⟩
      · obtain ⟨S', hS', huniq⟩ :=
          hFtot ⟨c, hHtr.mem_of_mem T.2 hcT⟩ ⟨d, hHtr.mem_of_mem T.2 hdT⟩ hcT hdT
        exact ⟨S'.1, hS', fun S'' hS'' ↦
          huniq ⟨S'', mem_right_of_pair_mem hHtr (hHtr.mem_of_mem F.2 hS'')⟩ hS''⟩
      · exact hFstep ⟨c, hHtr.mem_of_mem T.2 hcT⟩ ⟨d, hHtr.mem_of_mem T.2 hdT⟩
          ⟨S', mem_right_of_pair_mem hHtr (hHtr.mem_of_mem F.2 hS')⟩ hcT hdT hS'
  have hUForcesEq : UniformDef IsTransitiveClass.{u} 5
      (fun C zs ↦
        PSub C ![zs 0, zs 1, zs 2, zs 3, zs 4] ∧ PSub C ![zs 0, zs 1, zs 2, zs 4, zs 3]) :=
    (hUForcesSub.relabel ![0, 1, 2, 3, 4]).and (hUForcesSub.relabel ![0, 1, 2, 4, 3])
  have hEqH : ∀ (p σ τ : H), ForcesEq pSet leSet p.1 σ.1 τ.1 ↔
      (PSub H ![⟨pSet, hpSetH⟩, ⟨leSet, hleSetH⟩, p, σ, τ] ∧
       PSub H ![⟨pSet, hpSetH⟩, ⟨leSet, hleSetH⟩, p, τ, σ]) := fun p σ τ ↦ by
    rw [forcesEq_iff, hSubH p σ τ, hSubH p τ σ]
  have hMemH : ∀ (p σ τ : H), ForcesMem pSet leSet p.1 σ.1 τ.1 ↔
      (p.1 ∈ pSet ∧ ∀ q : H, q.1 ∈ pSet → ZFSet.pair q.1 p.1 ∈ leSet →
        ∃ r : H, r.1 ∈ pSet ∧ ZFSet.pair r.1 q.1 ∈ leSet ∧
          ∃ π' s' : H, ZFSet.pair π'.1 s'.1 ∈ τ.1 ∧ s'.1 ∈ pSet ∧ ZFSet.pair r.1 s'.1 ∈ leSet ∧
            PSub H ![⟨pSet, hpSetH⟩, ⟨leSet, hleSetH⟩, r, π', σ] ∧
            PSub H ![⟨pSet, hpSetH⟩, ⟨leSet, hleSetH⟩, r, σ, π']) := by
    intro p σ τ
    rw [forcesMem_iff]
    refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp ↦ ?_⟩
    · obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ := h q.1 hq hqp
      have hrH : r ∈ H := hHtr.mem_of_mem hpSetH hr
      have hpairH : ZFSet.pair π' s' ∈ H := hHtr.mem_of_mem τ.2 hπ's'
      have hupH : ({π', s'} : ZFSet.{u}) ∈ H :=
        hHtr.mem_of_mem hpairH (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      have hπ'H : π' ∈ H := hHtr.mem_of_mem hupH (ZFSet.mem_insert _ _)
      have hs'H : s' ∈ H :=
        hHtr.mem_of_mem hupH (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      exact ⟨⟨r, hrH⟩, hr, hrq, ⟨π', hπ'H⟩, ⟨s', hs'H⟩, hπ's', hs', hrs',
        (hEqH ⟨r, hrH⟩ ⟨π', hπ'H⟩ σ).mp ⟨hEq.2, hEq.1⟩⟩
    · obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ := h ⟨q, hHtr.mem_of_mem hpSetH hq⟩ hq hqp
      let hEq' := (hEqH r π' σ).mpr hEq
      exact ⟨r.1, hr, hrq, π'.1, s'.1, hπ's', hs', hrs', ⟨hEq'.2, hEq'.1⟩⟩
  have hUPFor : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty m),
      UniformDef IsTransitiveClass.{u} (m + 3) (pfaForcesUniformPred PSub ψ) := by
    intro m ψ
    induction ψ with
    | falsum =>
      refine UniformDef.congr (fun _ _ _ ↦ ?_) UniformDef.of_false
      simp [pfaForcesUniformPred]
    | equal t₁ t₂ =>
      cases t₁ with
      | func f _ => exact Empty.elim f
      | var i₁ =>
        cases t₂ with
        | func f _ => exact Empty.elim f
        | var i₂ =>
          refine UniformDef.congr (fun _ _ _ ↦ ?_)
            (hUForcesEq.relabel ![0, 1, 2, pfaForcesIdxOf i₁, pfaForcesIdxOf i₂])
          simp [pfaForcesUniformPred]
    | rel R ts =>
      cases R
      cases h0 : ts 0 with
      | func f _ => exact Empty.elim f
      | var i₁ =>
        cases h1 : ts 1 with
        | func f _ => exact Empty.elim f
        | var i₂ =>
          have hUrel : UniformDef IsTransitiveClass.{u} 5 (fun C zs ↦
              (zs 2).1 ∈ (zs 0).1 ∧
              ∀ q : C, q.1 ∈ (zs 0).1 → ZFSet.pair q.1 (zs 2).1 ∈ (zs 1).1 →
                ∃ r : C, r.1 ∈ (zs 0).1 ∧ ZFSet.pair r.1 q.1 ∈ (zs 1).1 ∧
                  ∃ π' s' : C, ZFSet.pair π'.1 s'.1 ∈ (zs 4).1 ∧ s'.1 ∈ (zs 0).1 ∧
                    ZFSet.pair r.1 s'.1 ∈ (zs 1).1 ∧
                    PSub C ![zs 0, zs 1, r, π', zs 3] ∧ PSub C ![zs 0, zs 1, r, zs 3, π']) := by
            refine UniformDef.congr (fun C _ zs ↦ ?_) <|
              (UniformDef.of_mem 2 0).and <|
              UniformDef.all ((UniformDef.of_mem 0 1).imp <|
                ((uDef_pairMem.relabel ![0, 3, 2]).imp <|
                  UniformDef.ex ((UniformDef.of_mem 0 2).and <|
                    ((uDef_pairMem.relabel ![0, 1, 3]).and <|
                      UniformDef.ex <| UniformDef.ex <|
                        ((uDef_pairMem.relabel ![1, 0, 8]).and <|
                          (UniformDef.of_mem 0 4).and <|
                          ((uDef_pairMem.relabel ![2, 0, 5]).and <|
                            (hUForcesEq.relabel ![4, 5, 2, 1, 7])))))))
            simp [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Subtype.forall, Subtype.exists]
          refine UniformDef.congr (fun C _ args ↦ ?_)
            (hUrel.relabel ![0, 1, 2, pfaForcesIdxOf i₁, pfaForcesIdxOf i₂])
          simp only [pfaForcesUniformPred, h0, h1, Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
    | @imp m φ ψ ihφ ihψ =>
      let rImp : Fin (m + 3) → Fin (m + 4) := fun j ↦
        if j.1 = 2 then 0 else j.succ
      refine UniformDef.congr (fun C _ args ↦ ?_)
        ((UniformDef.of_mem 2 0).and <|
          UniformDef.all ((UniformDef.of_mem 0 1).imp <|
            ((uDef_pairMem.relabel ![0, 3, 2]).imp <|
              (ihφ.relabel rImp).imp (ihψ.relabel rImp))))
      simp only [pfaForcesUniformPred, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun _ ↦
        forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
      have hvec : (Matrix.vecCons r args ∘ rImp) =
          fun j : Fin (m + 3) ↦ if j.1 = 2 then r else args j := by
        ext j; dsimp only [Function.comp_apply, rImp]; split_ifs <;> rfl
      rw [hvec]
    | @all m φ ih =>
      let rAll : Fin ((m + 1) + 3) → Fin (m + 4) := fun idx ↦
        if h : idx.1 < 3 + m then ⟨idx.1 + 1, by omega⟩ else 0
      refine UniformDef.congr (fun C _ args ↦ ?_)
        ((UniformDef.of_mem 2 0).and (UniformDef.all (ih.relabel rAll)))
      simp only [pfaForcesUniformPred]
      refine and_congr_right fun _ ↦ forall_congr' fun τ ↦ ?_
      have hvec : (Matrix.vecCons τ args ∘ rAll) =
          fun idx : Fin ((m + 1) + 3) ↦
            if h : idx.1 < 3 + m then args ⟨idx.1, by omega⟩ else τ := by
        ext idx; dsimp only [Function.comp_apply, rAll]; split_ifs <;> rfl
      rw [hvec]
  have hPForH : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty m)
      (q : H) (xs : Fin m → H),
      pfaForcesUniformPred PSub ψ H (pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs) ↔
        PfaForces H pSet leSet q.1 ψ (fun a : Empty ↦ (Empty.elim a : H).1) (fun i ↦ (xs i).1) := by
    have hidxVal : ∀ {m : ℕ} (p le q : H) (xs : Fin m → H) (x : Empty ⊕ Fin m),
        (pfaForcesPackArgs p le q xs (pfaForcesIdxOf x)).1 =
          evalSetTerm (.var x) (fun a : Empty ↦ (Empty.elim a : H).1) (fun i ↦ (xs i).1) := by
      intro m p le q xs x
      cases x with
      | inl a => exact Empty.elim a
      | inr i =>
        rw [evalSetTerm_var_inr]
        have hidx : pfaForcesIdxOf (.inr i) = ⟨i.1 + 3, by omega⟩ := Fin.ext (Nat.add_comm 3 i.1)
        rw [hidx]
        rfl
    have hpack0 : ∀ {m : ℕ} (p le q : H) (xs : Fin m → H),
        pfaForcesPackArgs p le q xs 0 = p := fun _ _ _ _ ↦ rfl
    have hpack1 : ∀ {m : ℕ} (p le q : H) (xs : Fin m → H),
        pfaForcesPackArgs p le q xs ⟨1, by omega⟩ = le := fun _ _ _ _ ↦ rfl
    have hpack2 : ∀ {m : ℕ} (p le q : H) (xs : Fin m → H),
        pfaForcesPackArgs p le q xs ⟨2, by omega⟩ = q := fun _ _ _ _ ↦ rfl
    have h1eq : ∀ (m : ℕ), (1 : Fin (m + 3)) = ⟨1, by omega⟩ := fun m ↦
      Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m + 3))
    have h2eq : ∀ (m : ℕ), (2 : Fin (m + 3)) = ⟨2, by omega⟩ := fun m ↦
      Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < m + 3))
    intro m ψ
    induction ψ with
    | falsum =>
      intro _ _
      simp [pfaForcesUniformPred]
    | equal t₁ t₂ =>
      intro q xs
      cases t₁ with
      | func f _ => exact Empty.elim f
      | var i₁ =>
        cases t₂ with
        | func f _ => exact Empty.elim f
        | var i₂ =>
          rw [pfa_equal, ← hidxVal ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs i₁,
            ← hidxVal ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs i₂]
          simp only [pfaForcesUniformPred, h1eq, h2eq, hpack0, hpack1, hpack2]
          exact (hEqH q _ _).symm
    | rel R ts =>
      intro q xs
      cases R
      cases h0 : ts 0 with
      | func f _ => exact Empty.elim f
      | var i₁ =>
        cases h1 : ts 1 with
        | func f _ => exact Empty.elim f
        | var i₂ =>
          change pfaForcesUniformPred PSub (.rel .mem ts) H _ ↔
            ForcesMem pSet leSet q.1
              (evalSetTerm (ts 0) (fun a : Empty ↦ (Empty.elim a : H).1) (fun i ↦ (xs i).1))
              (evalSetTerm (ts 1) (fun a : Empty ↦ (Empty.elim a : H).1) (fun i ↦ (xs i).1))
          rw [h0, h1, ← hidxVal ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs i₁,
            ← hidxVal ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs i₂]
          simp only [pfaForcesUniformPred, h0, h1, h1eq, h2eq, hpack0, hpack1, hpack2]
          exact (hMemH q _ _).symm
    | @imp m φ ψ ihφ ihψ =>
      intro q xs
      simp only [pfaForcesUniformPred, pfa_imp, h1eq, h2eq, hpack0, hpack1, hpack2]
      refine and_congr_right fun _ ↦ ?_
      have hupd : ∀ r : H,
          (fun j : Fin (m + 3) ↦
            if j.1 = 2 then r else
              pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs j) =
          pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ r xs := by
        intro r; funext ⟨j, hj⟩
        rcases j with _ | _ | _ | k <;> simp [pfaForcesPackArgs]
      constructor
      · intro h r hr hrq hφ
        have h' := h ⟨r, hHtr.mem_of_mem hpSetH hr⟩ hr hrq
        rw [hupd ⟨r, hHtr.mem_of_mem hpSetH hr⟩] at h'
        exact (ihψ ⟨r, hHtr.mem_of_mem hpSetH hr⟩ xs).mp
          (h' ((ihφ ⟨r, hHtr.mem_of_mem hpSetH hr⟩ xs).mpr hφ))
      · intro h r hr hrq hφ
        rw [hupd r] at hφ ⊢
        exact (ihψ r xs).mpr (h r.1 hr hrq ((ihφ r xs).mp hφ))
    | @all m φ ih =>
      intro q xs
      simp only [pfaForcesUniformPred, pfa_all, h2eq, hpack0, hpack2]
      refine and_congr_right fun _ ↦ ?_
      have hsnoc : ∀ τ : H, (fun idx : Fin ((m + 1) + 3) ↦
          if h : idx.1 < 3 + m then
            pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q xs ⟨idx.1, by omega⟩
          else τ) =
          pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q (Fin.snoc (α := fun _ ↦ H) xs τ) := by
        intro τ; funext ⟨j, hj⟩
        rcases j with _ | _ | _ | k
        · dsimp only [pfaForcesPackArgs]; split_ifs <;> first | rfl | omega
        · dsimp only [pfaForcesPackArgs]; split_ifs <;> first | rfl | omega
        · dsimp only [pfaForcesPackArgs]; split_ifs <;> first | rfl | omega
        · dsimp only [pfaForcesPackArgs]
          split_ifs with hlt
          · have hk : k < m := by omega
            have heq : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, hk⟩ := rfl
            rw [heq, Fin.snoc_castSucc]
          · have hk : k = m := by omega
            have heq : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hk
            rw [heq, Fin.snoc_last]
      have hsnocVal : ∀ τ : H,
          (fun i ↦ (Fin.snoc (α := fun _ ↦ H) xs τ i).1) = Fin.snoc (fun i ↦ (xs i).1) τ.1 :=
        fun τ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      refine ⟨fun h τ hτ ↦ ?_, fun h τ ↦ ?_⟩
      · have h1 := h ⟨τ, hτ⟩
        rw [hsnoc ⟨τ, hτ⟩, ih q (Fin.snoc (α := fun _ ↦ H) xs ⟨τ, hτ⟩), hsnocVal] at h1
        exact h1
      · rw [hsnoc τ, ih q (Fin.snoc (α := fun _ ↦ H) xs τ), hsnocVal]
        exact h τ.1 τ.2
  -- Apply Tarski–Vaught to `M[G] ⊆ H[G]`.
  refine isElementaryEmbedding_id_of_tarskiVaught hsub ?_
  intro n ψ xs hex
  choose τs hτsM hτsVal using fun i : Fin n ↦ (xs i).2
  let vM : Fin n → M := fun i ↦ ⟨τs i, hτsM i⟩
  let vH : Fin n → H := fun i ↦ ⟨τs i, hMH.1 (τs i) (hτsM i)⟩
  have hrealEx : ψ.ex.Realize
      (fun a : Empty ↦
        (⟨ZFSet.nameVal G (Empty.elim a : H).1, ⟨_, (Empty.elim a : H).2, rfl⟩⟩ :
          H.genericExtension G))
      (fun i ↦ ⟨ZFSet.nameVal G (vH i).1, ⟨(vH i).1, (vH i).2, rfl⟩⟩) := by
    rw [BoundedFormula.realize_ex]
    obtain ⟨y, hy⟩ := hex
    refine ⟨y, ?_⟩
    have hvEq : (fun a : Empty ↦
        (⟨ZFSet.nameVal G (Empty.elim a : H).1, ⟨_, (Empty.elim a : H).2, rfl⟩⟩ :
          H.genericExtension G)) = Empty.elim := funext fun a ↦ Empty.elim a
    have hsnocEq' :
        Fin.snoc (α := fun _ ↦ H.genericExtension G)
          (fun i ↦ ⟨ZFSet.nameVal G (vH i).1, ⟨(vH i).1, (vH i).2, rfl⟩⟩) y =
        Fin.snoc (α := fun _ ↦ H.genericExtension G)
          (fun i ↦ ⟨(xs i).1, hsub (xs i).2⟩) y := by
      funext i
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      simp only [Fin.snoc_castSucc, Subtype.ext_iff, vH]
      exact hτsVal j
    rwa [hvEq, hsnocEq']
  obtain ⟨p, hpG, hpFor⟩ :=
    (hV.pfa_truth_modelHereditarilyLT_iff hθCard hP hpSetH hleSetH hG
      (Empty.elim : Empty → H) ψ.ex vH).mp hrealEx
  obtain ⟨τ₀, hτ₀H, hunif⟩ :=
    hV.exists_uniform_forces_witness_modelHereditarilyLT
      hθCard hθReg hω hP hpSetH hleSetH ψ (Empty.elim : Empty → H) vH
  -- Parameter-free `UniformDef IsTransitiveClass` for `∀ q ∈ pSet, q ⊩ ψ.ex → q ⊩ ψ(τ)`.
  let insQ : ∀ {C : ZFClass.{u}}, (Fin (n + 3) → C) → C → Fin (n + 3) → C :=
    fun ys q idx ↦
      match idx.1, idx.2 with
      | 0, _ => ys 0
      | 1, _ => ys 1
      | 2, _ => q
      | k + 3, hk => ys ⟨k + 2, by omega⟩
  let insQTau : ∀ {C : ZFClass.{u}}, (Fin (n + 3) → C) → C → Fin ((n + 1) + 3) → C :=
    fun ys q idx ↦
      match idx.1, idx.2 with
      | 0, _ => ys 0
      | 1, _ => ys 1
      | 2, _ => q
      | k + 3, hk => if k < n then ys ⟨k + 2, by omega⟩ else ys ⟨n + 2, by omega⟩
  let rQ : Fin (n + 3) → Fin (n + 4) := fun idx ↦
    match idx.1, idx.2 with
    | 0, _ => 1
    | 1, _ => 2
    | 2, _ => 0
    | k + 3, hk => ⟨k + 3, by omega⟩
  let rQTau : Fin ((n + 1) + 3) → Fin (n + 4) := fun idx ↦
    match idx.1, idx.2 with
    | 0, _ => 1
    | 1, _ => 2
    | 2, _ => 0
    | k + 3, hk => if k < n then ⟨k + 3, by omega⟩ else ⟨n + 3, by omega⟩
  have hUWitBody : UniformDef IsTransitiveClass.{u} (n + 3) fun C ys ↦
      ∀ q : C, q.1 ∈ (ys 0).1 →
        pfaForcesUniformPred PSub ψ.ex C (insQ ys q) →
        pfaForcesUniformPred PSub ψ C (insQTau ys q) := by
    refine UniformDef.congr (fun C _ ys ↦ ?_) <|
      UniformDef.all ((UniformDef.of_mem 0 1).imp <|
        ((hUPFor ψ.ex).relabel rQ).imp ((hUPFor ψ).relabel rQTau))
    simp only [Matrix.cons_val_zero]
    refine forall_congr' fun q ↦ imp_congr_right fun _ ↦ ?_
    have h1 : (Matrix.vecCons q ys ∘ rQ) = insQ ys q := by
      funext ⟨j, hj⟩
      rcases j with _ | _ | _ | k <;> rfl
    have h2 : (Matrix.vecCons q ys ∘ rQTau) = insQTau ys q := by
      funext ⟨j, hj⟩
      rcases j with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · dsimp only [Function.comp_apply, rQTau, insQTau]
        split_ifs <;> rfl
    rw [h1, h2]
  obtain ⟨φBody, hφBody⟩ := hUWitBody.toBoundedFormula
  let paramsM : Fin (n + 2) → M :=
    Fin.cases ⟨pSet, hpSetM⟩ (Fin.cases ⟨leSet, hleSetM⟩ vM)
  let paramsH : Fin (n + 2) → H :=
    Fin.cases ⟨pSet, hpSetH⟩ (Fin.cases ⟨leSet, hleSetH⟩ vH)
  have hparamsEq :
      (fun i : Fin (n + 2) ↦ (⟨id (paramsM i).1, hMH.1 (paramsM i).1 (paramsM i).2⟩ : H)) =
        paramsH := by
    funext i
    apply Subtype.ext
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hpackQ : ∀ (τ q : H),
      insQ (Fin.snoc (α := fun _ ↦ H) paramsH τ) q =
        pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q vH := by
    intro τ q
    funext ⟨j, hj⟩
    rcases j with _ | _ | _ | k
    · have h0' : (0 : Fin (n + 3)) = Fin.castSucc 0 := rfl
      dsimp only [pfaForcesPackArgs, insQ]; rw [h0', Fin.snoc_castSucc]; rfl
    · have h1' : (⟨1, by omega⟩ : Fin (n + 3)) = Fin.castSucc (Fin.succ 0) :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n + 3))
      have h1eq : (1 : Fin (n + 3)) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n + 3))
      dsimp only [pfaForcesPackArgs, insQ]
      rw [h1eq, h1', Fin.snoc_castSucc]
      simp only [paramsH, Fin.cases_succ, Fin.cases_zero]
    · rfl
    · have hk : k < n := by omega
      have hidx' : (⟨k + 2, by omega⟩ : Fin (n + 3)) =
          Fin.castSucc (Fin.succ (Fin.succ ⟨k, hk⟩)) := Fin.ext (by simp)
      dsimp only [pfaForcesPackArgs, insQ]
      rw [hidx', Fin.snoc_castSucc]
      simp only [paramsH, Fin.cases_succ]
  have hpackQTau : ∀ (τ q : H),
      insQTau (Fin.snoc (α := fun _ ↦ H) paramsH τ) q =
        pfaForcesPackArgs ⟨pSet, hpSetH⟩ ⟨leSet, hleSetH⟩ q (Fin.snoc (α := fun _ ↦ H) vH τ) := by
    intro τ q
    funext ⟨j, hj⟩
    rcases j with _ | _ | _ | k
    · have h0' : (0 : Fin (n + 3)) = Fin.castSucc 0 := rfl
      dsimp only [pfaForcesPackArgs, insQTau]; rw [h0', Fin.snoc_castSucc]; rfl
    · have h1' : (⟨1, by omega⟩ : Fin (n + 3)) = Fin.castSucc (Fin.succ 0) :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n + 3))
      have h1eq : (1 : Fin (n + 3)) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n + 3))
      dsimp only [pfaForcesPackArgs, insQTau]
      rw [h1eq, h1', Fin.snoc_castSucc]
      simp only [paramsH, Fin.cases_succ, Fin.cases_zero]
    · rfl
    · dsimp only [pfaForcesPackArgs, insQTau]
      split_ifs with hk
      · have heq : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, hk⟩ := rfl
        have hidx' : (⟨k + 2, by omega⟩ : Fin (n + 3)) =
            Fin.castSucc (Fin.succ (Fin.succ ⟨k, hk⟩)) := Fin.ext (by simp)
        rw [hidx', Fin.snoc_castSucc, heq, Fin.snoc_castSucc]
        simp only [paramsH, Fin.cases_succ]
      · have hlast1 : (⟨n + 2, by omega⟩ : Fin (n + 3)) = Fin.last (n + 2) := rfl
        have hlast2 : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [hlast1, Fin.snoc_last, hlast2, Fin.snoc_last]
  let τ₀H : H := ⟨τ₀, hτ₀H⟩
  have hexH : φBody.ex.Realize Empty.elim paramsH := by
    rw [BoundedFormula.realize_ex]
    refine ⟨τ₀H, (hφBody H hHtr (Fin.snoc (α := fun _ ↦ H) paramsH τ₀H)).mp fun q hq hqEx ↦ ?_⟩
    have hq0 : q.1 ∈ pSet := by
      have h0' : (0 : Fin (n + 3)) = Fin.castSucc 0 := rfl
      rw [h0', Fin.snoc_castSucc] at hq
      exact hq
    have hqEx' : PfaForces H pSet leSet q.1 ψ.ex
        (fun a : Empty ↦ (Empty.elim a : H).1) (fun i ↦ (vH i).1) := by
      rw [← hPForH ψ.ex q vH, ← hpackQ]
      exact hqEx
    have hqWit := hunif q.1 hq0 hqEx'
    have hsnoc0 : (fun i ↦ (Fin.snoc (α := fun _ ↦ H) vH τ₀H i).1) =
        Fin.snoc (fun i ↦ (vH i).1) τ₀ :=
      funext fun i ↦ Fin.lastCases (by simp [τ₀H]) (fun j ↦ by simp) i
    rw [hpackQTau, hPForH ψ q (Fin.snoc (α := fun _ ↦ H) vH τ₀H), hsnoc0]
    exact hqWit
  have hexM : φBody.ex.Realize Empty.elim paramsM := by
    rw [hMH.2 φBody.ex paramsM, hparamsEq]
    exact hexH
  rw [BoundedFormula.realize_ex] at hexM
  obtain ⟨τM, hτM_rel⟩ := hexM
  let τMH : H := ⟨τM.1, hMH.1 τM.1 τM.2⟩
  have hτMH_rel : ∀ q : H, q.1 ∈ (Fin.snoc (α := fun _ ↦ H) paramsH τMH 0).1 →
      pfaForcesUniformPred PSub ψ.ex H (insQ (Fin.snoc (α := fun _ ↦ H) paramsH τMH) q) →
      pfaForcesUniformPred PSub ψ H (insQTau (Fin.snoc (α := fun _ ↦ H) paramsH τMH) q) := by
    refine (hφBody H hHtr _).mpr ?_
    have hsnocEq : (fun i : Fin (n + 3) ↦
        (⟨id (Fin.snoc (α := fun _ ↦ M) paramsM τM i).1,
          hMH.1 (Fin.snoc (α := fun _ ↦ M) paramsM τM i).1
            (Fin.snoc (α := fun _ ↦ M) paramsM τM i).2⟩ : H)) =
        Fin.snoc (α := fun _ ↦ H) paramsH τMH := by
      funext i; refine Fin.lastCases (by simp [τMH]) (fun j ↦ ?_) i
      simp only [Fin.snoc_castSucc]
      exact congrFun hparamsEq j
    rw [← hsnocEq, ← hMH.2 φBody (Fin.snoc (α := fun _ ↦ M) paramsM τM)]
    exact hτM_rel
  let pH : H := ⟨p, hHtr.mem_of_mem hpSetH (hG.1 p hpG)⟩
  have hpWit : PfaForces H pSet leSet p ψ
      (fun a : Empty ↦ (Empty.elim a : H).1)
      (fun i ↦ (Fin.snoc (α := fun _ ↦ H) vH τMH i).1) := by
    have hp0 : pH.1 ∈ (Fin.snoc (α := fun _ ↦ H) paramsH τMH 0).1 := by
      have h0' : (0 : Fin (n + 3)) = Fin.castSucc 0 := rfl
      rw [h0', Fin.snoc_castSucc]
      exact hG.1 p hpG
    have hstep := hτMH_rel pH hp0 (by
      rw [hpackQ, hPForH ψ.ex pH vH]
      exact hpFor)
    rw [← hPForH ψ pH (Fin.snoc (α := fun _ ↦ H) vH τMH), ← hpackQTau]
    exact hstep
  refine ⟨⟨ZFSet.nameVal G τM.1, ⟨τM.1, τM.2, rfl⟩⟩, ?_⟩
  have htrue :=
    (hV.pfa_truth_modelHereditarilyLT_iff hθCard hP hpSetH hleSetH hG
      (Empty.elim : Empty → H) ψ (Fin.snoc (α := fun _ ↦ H) vH τMH)).mpr
      ⟨p, hpG, hpWit⟩
  have hvEq : (fun a : Empty ↦
      (⟨ZFSet.nameVal G (Empty.elim a : H).1, ⟨_, (Empty.elim a : H).2, rfl⟩⟩ :
        H.genericExtension G)) = Empty.elim := funext fun a ↦ Empty.elim a
  have hsnocOut :
      (fun i ↦ (⟨ZFSet.nameVal G (Fin.snoc (α := fun _ ↦ H) vH τMH i).1,
        ⟨_, (Fin.snoc (α := fun _ ↦ H) vH τMH i).2, rfl⟩⟩ : H.genericExtension G)) =
      Fin.snoc (α := fun _ ↦ H.genericExtension G)
        (fun i ↦ ⟨(xs i).1, hsub (xs i).2⟩)
        ⟨ZFSet.nameVal G τM.1, hsub ⟨τM.1, τM.2, rfl⟩⟩ := by
    funext i
    refine Fin.lastCases (by simp [τMH]) (fun j ↦ ?_) i
    simp only [Fin.snoc_castSucc, Subtype.ext_iff, vH]
    exact hτsVal j
  rwa [hvEq, hsnocOut] at htrue

end ShelahElementarity

end ZFClass

