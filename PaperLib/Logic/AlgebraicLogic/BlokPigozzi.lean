module

public import PaperLib.Algebra.Universal.PrincipalCongruence
public import PaperLib.Logic.AlgebraicLogic.LanguageReduct
public import PaperLib.Logic.MatrixLogic.Calculi

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Blok–Pigozzi Algebraizable Logics, Leibniz Criterion, and Fragment Conservativity

General abstract algebraic logic over arbitrary first-order signatures `L : Language.{u, v}`,
building on bundled reducts, `EqSemantic`, Tarski congruences, and the Leibniz operator `Ω` from
`PaperLib.Logic.AlgebraicLogic.LanguageReduct`:

- Preimage theories of sound logical matrices
  (`SetFmlaCalculus.SoundForMatrix.isTheory_preimage_hom`).
- Blok–Pigozzi algebraizable and strongly algebraizable logics (`SatisfiesAlgInv`,
  `IsAlgebraizable`, `IsStronglyAlgebraizable`), syntactic `(Alg2)`, equivalence congruences
  (`IsAlgebraizable.hasEquivCongruence`), the Lindenbaum–Tarski completeness builder
  (`isAlgebraizable_of_tarski`), universe lifting for equational classes, and the Hilbert calculus
  strong algebraizability theorem (`isStronglyAlgebraizable_modelsFinEquations_of_hilbert`).
- Blok–Pigozzi Leibniz injectivity (`mem_theory_iff_defEq_mem_leibnizCongruence`,
  `eq_of_leibnizCongruence_eq`) and the non-algebraizability criterion
  (`not_isAlgebraizable_of_leibnizCongruence_eq`).
- Fragment algebraizability (`IsAlgebraizable.of_fragment`, `of_fragment_classS`,
  `of_fragment_between`) and syntactic conservativity from subreduct inclusion
  (`conservative_of_subreduct_subset`).
- Concrete non-algebraizability witness (`bciImpCalculus` via `(ℤ, (a, b) ↦ b - a)`).

## Main declarations

- `AlgebraicLogic.SetFmlaCalculus.SoundForMatrix.isTheory_preimage_hom`: matrix theory lift.
- `AlgebraicLogic.SatisfiesAlgInv`, `AlgebraicLogic.IsAlgebraizable`,
  `AlgebraicLogic.IsStronglyAlgebraizable`, `AlgebraicLogic.IsAlgebraizable.hasEquivCongruence`,
  `AlgebraicLogic.isAlgebraizable_of_tarski`,
  `AlgebraicLogic.isStronglyAlgebraizable_modelsFinEquations_of_hilbert`,
  `AlgebraicLogic.isStronglyAlgebraizable_modelsFinEquations_of_hilbert₀`: Blok–Pigozzi
  algebraizability and Lindenbaum–Tarski strong algebraizability theorem.
- `AlgebraicLogic.mem_theory_iff_defEq_mem_leibnizCongruence`,
  `AlgebraicLogic.eq_of_leibnizCongruence_eq`,
  `AlgebraicLogic.not_isAlgebraizable_of_leibnizCongruence_eq`: Leibniz injectivity criterion.
- `AlgebraicLogic.IsAlgebraizable.of_fragment`,
  `AlgebraicLogic.IsAlgebraizable.of_fragment_between`,
  `AlgebraicLogic.conservative_of_subreduct_subset`: fragment algebraizability and conservativity.
- `AlgebraicLogic.impOnlyLang`, `AlgebraicLogic.bciImpCalculus`,
  `AlgebraicLogic.bciImpCalculus_not_isAlgebraizable`: `BCI` implicational non-algebraizability
  witness.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ w w' w''

open FirstOrder FirstOrder.Language CategoryTheory

namespace AlgebraicLogic

open MatrixLogic

section MatrixTheory

/-- The preimage of the designated set of a sound logical matrix along an `L`-homomorphism
`h : L.Term P →[L] A` is an `H`-theory. -/
theorem SetFmlaCalculus.SoundForMatrix.isTheory_preimage_hom {L : Language.{u, v}} {P : Type w}
    {A : Type*} [L.Structure A] [Nonempty A] {H : SetFmlaCalculus L P} {M : LogicalMatrix L A}
    (hsound : H.SoundForMatrix M) (h : L.Term P →[L] A) :
    IsTheory (SetFmlaProvable H) (h ⁻¹' M.designated) := by
  intro φ hφ
  have hsem := SetFmlaCalculus.sound hsound hφ
  rw [LogicalMatrix.setFmlaRel_iff] at hsem
  let v : P → A := fun p ↦ h (Term.var p)
  have heq : h = Term.evalHom v := (Term.eq_evalHom_iff (L := L) (M := A)).mpr rfl
  have hv : ∀ γ ∈ h ⁻¹' M.designated, γ.realize v ∈ M.designated := fun γ hγ ↦ by
    have hγ' : h γ ∈ M.designated := hγ
    rwa [heq, Term.evalHom_apply] at hγ'
  have hres := hsem v hv
  change h φ ∈ M.designated
  rwa [heq, Term.evalHom_apply]

end MatrixTheory

/-! ### 1. Blok–Pigozzi Algebraizability and Lindenbaum–Tarski Builder -/

section Algebraizability

variable {L : Language.{u, v}}

/-- Algebraic inverse-definability condition in `K`: in every `A ∈ K`, `a = b` iff
`(δ i)(Δⱼ(a, b)) = (ε i)(Δⱼ(a, b))` for all `i : Fin m` and `j : Fin k`. -/
def SatisfiesAlgInv (K : Set (Bundled.{w'} L.Structure)) {m k : ℕ}
    (Δ : Fin k → L.Term (Fin 2)) (δ ε : Fin m → L.Term Unit) : Prop :=
  ∀ A ∈ K, ∀ a b : A,
    (∀ (i : Fin m) (j : Fin k),
      (δ i).realize (fun _ ↦ (Δ j).realize ![a, b]) =
      (ε i).realize (fun _ ↦ (Δ j).realize ![a, b])) ↔ a = b

/-- Definitional expansion of `SatisfiesAlgInv`. -/
theorem satisfiesAlgInv_def (K : Set (Bundled.{w'} L.Structure)) {m k : ℕ}
    (Δ : Fin k → L.Term (Fin 2)) (δ ε : Fin m → L.Term Unit) :
    SatisfiesAlgInv K Δ δ ε =
      (∀ A ∈ K, ∀ a b : A,
        (∀ (i : Fin m) (j : Fin k),
          (δ i).realize (fun _ ↦ (Δ j).realize ![a, b]) =
          (ε i).realize (fun _ ↦ (Δ j).realize ![a, b])) ↔ a = b) := rfl

/-- Pointwise characterization of `SatisfiesAlgInv`. -/
@[simp, grind =]
theorem satisfiesAlgInv_iff {K : Set (Bundled.{w'} L.Structure)} {m k : ℕ}
    {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit} :
    SatisfiesAlgInv K Δ δ ε ↔
      ∀ A ∈ K, ∀ a b : A,
        (∀ (i : Fin m) (j : Fin k),
          (δ i).realize (fun _ ↦ (Δ j).realize ![a, b]) =
          (ε i).realize (fun _ ↦ (Δ j).realize ![a, b])) ↔ a = b := Iff.rfl

/-- `SatisfiesAlgInv` reverses class inclusion `K₁ ⊆ K₂`. -/
theorem SatisfiesAlgInv.anti {K₁ K₂ : Set (Bundled.{w'} L.Structure)} (hK : K₁ ⊆ K₂)
    {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit}
    (h : SatisfiesAlgInv K₂ Δ δ ε) : SatisfiesAlgInv K₁ Δ δ ε :=
  fun A hA ↦ h A (hK hA)

/-- `SatisfiesAlgInv` is preserved and reflected by `classS`. -/
theorem satisfiesAlgInv_classS_iff {K : Set (Bundled.{w'} L.Structure)} {m k : ℕ}
    {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit} :
    SatisfiesAlgInv (classS K) Δ δ ε ↔ SatisfiesAlgInv K Δ δ ε := by
  refine ⟨fun h ↦ h.anti (subset_classS K), fun h B hB a b ↦ ?_⟩
  rcases hB with ⟨A, hA, ⟨e⟩⟩
  have hvec : ∀ x y : B, (e ∘ ![x, y] : Fin 2 → A) = ![e x, e y] := fun x y ↦ by
    funext idx; fin_cases idx <;> rfl
  have hcompat : ∀ (x y : B) (i : Fin m) (j : Fin k),
      e ((δ i).realize (fun _ ↦ (Δ j).realize ![x, y])) =
        (δ i).realize (fun _ ↦ (Δ j).realize ![e x, e y]) ∧
      e ((ε i).realize (fun _ ↦ (Δ j).realize ![x, y])) =
        (ε i).realize (fun _ ↦ (Δ j).realize ![e x, e y]) := by
    intro x y i j
    have harg : (e ∘ fun _ : Unit ↦ (Δ j).realize ![x, y]) =
        fun _ : Unit ↦ (Δ j).realize ![e x, e y] := funext fun _ ↦ by
      change e ((Δ j).realize ![x, y]) = _
      rw [← HomClass.realize_term e, hvec]
    constructor
    · rw [← HomClass.realize_term e]
      change (δ i).realize (e ∘ fun _ : Unit ↦ (Δ j).realize ![x, y]) = _
      rw [harg]
    · rw [← HomClass.realize_term e]
      change (ε i).realize (e ∘ fun _ : Unit ↦ (Δ j).realize ![x, y]) = _
      rw [harg]
  constructor
  · intro heq
    apply e.injective
    refine (h A hA (e a) (e b)).mp fun i j ↦ ?_
    rw [← (hcompat a b i j).1, ← (hcompat a b i j).2]
    exact congrArg e (heq i j)
  · rintro rfl i j
    apply e.injective
    rw [(hcompat a a i j).1, (hcompat a a i j).2]
    exact (h A hA (e a) (e a)).mpr rfl i j

/-- `SatisfiesAlgInv` is preserved and reflected by `classP`. -/
theorem satisfiesAlgInv_classP_iff {K : Set (Bundled.{w'} L.Structure)} {m k : ℕ}
    {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit} :
    SatisfiesAlgInv (classP K) Δ δ ε ↔ SatisfiesAlgInv K Δ δ ε := by
  refine ⟨fun h ↦ h.anti (subset_classP K), fun h B hB a b ↦ ?_⟩
  rcases hB with ⟨ι, A, hA, ⟨e⟩⟩
  have hpi : ∀ (x y : B) (t : L.Term Unit) (j : Fin k) (idx : ι),
      (e (t.realize (fun _ ↦ (Δ j).realize ![x, y]))) idx =
        t.realize (fun _ ↦ (Δ j).realize ![e x idx, e y idx]) := by
    intro x y t j idx
    rw [← HomClass.realize_term e, Term.realize_pi_apply]
    have hΔ : (fun (_ : Unit) ↦ (e ∘ fun _ : Unit ↦ (Δ j).realize ![x, y]) () idx) =
        fun _ : Unit ↦ (Δ j).realize ![e x idx, e y idx] := funext fun _ ↦ by
      change (e ((Δ j).realize ![x, y])) idx = _
      rw [← HomClass.realize_term e, Term.realize_pi_apply]
      congr 1; funext r; fin_cases r <;> rfl
    rw [hΔ]
  constructor
  · intro heq
    apply e.injective
    funext idx
    refine (h (A idx) (hA idx) (e a idx) (e b idx)).mp fun i j ↦ ?_
    rw [← hpi a b (δ i) j idx, ← hpi a b (ε i) j idx]
    exact congrArg (fun fn : ∀ j, A j ↦ fn idx) (congrArg e (heq i j))
  · rintro rfl i j
    apply e.injective
    funext idx
    rw [hpi a a (δ i) j idx, hpi a a (ε i) j idx]
    exact (h (A idx) (hA idx) (e a idx) (e a idx)).mpr rfl i j

/-- Blok–Pigozzi algebraizability of `R : SetFmlaRelation L P` with equivalent algebraic
semantics `K`, congruence formulas `Δ : Fin k → L.Term (Fin 2)`, and defining equations
`(δ i)(p) ≈ (ε i)(p)`. -/
def IsAlgebraizable {P : Type w} (R : SetFmlaRelation L P) (K : Set (Bundled.{w'} L.Structure))
    {m k : ℕ} (Δ : Fin k → L.Term (Fin 2)) (δ ε : Fin m → L.Term Unit) : Prop :=
  (∀ (Γ : Set (L.Term P)) (φ : L.Term P),
    R Γ φ ↔ ∀ i : Fin m, EqSemantic K (defEqsOfSet δ ε Γ)
      ((δ i).applyUnary φ, (ε i).applyUnary φ)) ∧
  SatisfiesAlgInv K Δ δ ε

/-- Definitional characterization of `IsAlgebraizable`. -/
@[simp, grind =]
theorem isAlgebraizable_iff {P : Type w} {R : SetFmlaRelation L P}
    {K : Set (Bundled.{w'} L.Structure)} {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)}
    {δ ε : Fin m → L.Term Unit} :
    IsAlgebraizable R K Δ δ ε ↔
      (∀ (Γ : Set (L.Term P)) (φ : L.Term P),
        R Γ φ ↔ ∀ i : Fin m, EqSemantic K (defEqsOfSet δ ε Γ)
          ((δ i).applyUnary φ, (ε i).applyUnary φ)) ∧
      SatisfiesAlgInv K Δ δ ε := Iff.rfl

/-- A deductive system `R` is strongly algebraizable with equivalent algebraic semantics `V` if
`R` is algebraizable with `V` and `V` is an equational variety (`IsEquationalVariety V`). -/
def IsStronglyAlgebraizable {P : Type w} (R : SetFmlaRelation L P)
    (V : Set (Bundled.{w'} L.Structure)) {m k : ℕ} (Δ : Fin k → L.Term (Fin 2))
    (δ ε : Fin m → L.Term Unit) : Prop :=
  IsAlgebraizable R V Δ δ ε ∧ IsEquationalVariety V

/-- Definitional characterization of `IsStronglyAlgebraizable`. -/
@[simp, grind =]
theorem isStronglyAlgebraizable_iff {P : Type w} {R : SetFmlaRelation L P}
    {V : Set (Bundled.{w'} L.Structure)} {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)}
    {δ ε : Fin m → L.Term Unit} :
    IsStronglyAlgebraizable R V Δ δ ε ↔
      IsAlgebraizable R V Δ δ ε ∧ IsEquationalVariety V := Iff.rfl

section GeneralProperties

variable {P : Type w} {R : SetFmlaRelation L P} {K : Set (Bundled.{w'} L.Structure)}
  {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit}

/-- Syntactic characterization of `(Alg2)` derived from `IsAlgebraizable`. -/
theorem IsAlgebraizable.equiv_defEq_self (hAlg : IsAlgebraizable R K Δ δ ε) (φ : L.Term P) :
    (∀ (i : Fin m) (j : Fin k),
      R {φ} ((Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ))) ∧
    R (⋃ i : Fin m, equivFmlSet Δ ((δ i).applyUnary φ) ((ε i).applyUnary φ)) φ := by
  constructor
  · intro i j
    refine (hAlg.1 {φ} _).mpr fun i' A hA v hv ↦ ?_
    have hi : ((δ i).applyUnary φ).realize v = ((ε i).applyUnary φ).realize v := by
      simpa only [Term.realize_applyUnary] using
        hv ((δ i).applyUnary φ, (ε i).applyUnary φ) (mem_defEqsOfSet_iff.mpr ⟨φ, rfl, i, rfl⟩)
    simp only [Term.realize_applyUnary, Term.realize_applyBin]
    have hdiag := (hAlg.2 A hA (((ε i).applyUnary φ).realize v)
      (((ε i).applyUnary φ).realize v)).mpr rfl i' j
    simp only [Term.realize_applyUnary] at hdiag hi
    rw [hi]
    exact hdiag
  · refine (hAlg.1 _ φ).mpr fun i A hA v hv ↦ ?_
    have hpre : ∀ (i' : Fin m) (j : Fin k),
        (δ i').realize (fun _ ↦ (Δ j).realize
          ![((δ i).applyUnary φ).realize v, ((ε i).applyUnary φ).realize v]) =
        (ε i').realize (fun _ ↦ (Δ j).realize
          ![((δ i).applyUnary φ).realize v, ((ε i).applyUnary φ).realize v]) := by
      intro i' j
      have hmem : ((δ i').applyUnary ((Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ)),
          (ε i').applyUnary ((Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ))) ∈
          defEqsOfSet δ ε (⋃ r : Fin m, equivFmlSet Δ ((δ r).applyUnary φ)
            ((ε r).applyUnary φ)) :=
        mem_defEqsOfSet_iff.mpr ⟨_, Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩, i', rfl⟩
      simpa only [Term.realize_applyUnary, Term.realize_applyBin] using hv _ hmem
    exact (hAlg.2 A hA _ _).mp hpre

/-- Any equivalence formula `Δⱼ(φ, φ)` is a theorem of an algebraizable logic. -/
theorem IsAlgebraizable.provable_equiv_refl (hAlg : IsAlgebraizable R K Δ δ ε)
    (φ : L.Term P) (j : Fin k) : R ∅ ((Δ j).applyBin φ φ) := by
  refine (hAlg.1 ∅ _).mpr fun i A hA v _ ↦ ?_
  simpa only [Term.realize_applyUnary, Term.realize_applyBin] using
    (hAlg.2 A hA (φ.realize v) (φ.realize v)).mpr rfl i j

/-- Any algebraizable logic makes `Δ` a congruence system (`HasEquivCongruence R Δ`). -/
theorem IsAlgebraizable.hasEquivCongruence (hAlg : IsAlgebraizable R K Δ δ ε) :
    HasEquivCongruence R Δ where
  refl := hAlg.provable_equiv_refl
  symm φ ψ j := (hAlg.1 _ _).mpr fun i A hA v hv ↦ by
    have hφψ : φ.realize v = ψ.realize v := (hAlg.2 A hA _ _).mp fun i' j' ↦ by
      have hmem : ((δ i').applyUnary ((Δ j').applyBin φ ψ),
          (ε i').applyUnary ((Δ j').applyBin φ ψ)) ∈
          defEqsOfSet δ ε (equivFmlSet Δ φ ψ) :=
        mem_defEqsOfSet_iff.mpr ⟨_, ⟨j', rfl⟩, i', rfl⟩
      simpa only [Term.realize_applyUnary, Term.realize_applyBin] using hv _ hmem
    simp only [Term.realize_applyUnary, Term.realize_applyBin, hφψ]
    exact (hAlg.2 A hA (ψ.realize v) (ψ.realize v)).mpr rfl i j
  trans φ ψ χ j := (hAlg.1 _ _).mpr fun i A hA v hv ↦ by
    have hφψ : φ.realize v = ψ.realize v := (hAlg.2 A hA _ _).mp fun i' j' ↦ by
      have hmem : ((δ i').applyUnary ((Δ j').applyBin φ ψ),
          (ε i').applyUnary ((Δ j').applyBin φ ψ)) ∈
          defEqsOfSet δ ε (equivFmlSet Δ φ ψ ∪ equivFmlSet Δ ψ χ) :=
        mem_defEqsOfSet_iff.mpr ⟨_, Or.inl ⟨j', rfl⟩, i', rfl⟩
      simpa only [Term.realize_applyUnary, Term.realize_applyBin] using hv _ hmem
    have hψχ : ψ.realize v = χ.realize v := (hAlg.2 A hA _ _).mp fun i' j' ↦ by
      have hmem : ((δ i').applyUnary ((Δ j').applyBin ψ χ),
          (ε i').applyUnary ((Δ j').applyBin ψ χ)) ∈
          defEqsOfSet δ ε (equivFmlSet Δ φ ψ ∪ equivFmlSet Δ ψ χ) :=
        mem_defEqsOfSet_iff.mpr ⟨_, Or.inr ⟨j', rfl⟩, i', rfl⟩
      simpa only [Term.realize_applyUnary, Term.realize_applyBin] using hv _ hmem
    simp only [Term.realize_applyUnary, Term.realize_applyBin, hφψ, hψχ]
    exact (hAlg.2 A hA (χ.realize v) (χ.realize v)).mpr rfl i j
  func {n} f ts₁ ts₂ j := (hAlg.1 _ _).mpr fun i A hA v hv ↦ by
    have hts : ∀ r : Fin n, (ts₁ r).realize v = (ts₂ r).realize v := fun r ↦
      (hAlg.2 A hA _ _).mp fun i' j' ↦ by
        have hmem : ((δ i').applyUnary ((Δ j').applyBin (ts₁ r) (ts₂ r)),
            (ε i').applyUnary ((Δ j').applyBin (ts₁ r) (ts₂ r))) ∈
            defEqsOfSet δ ε (⋃ q : Fin n, equivFmlSet Δ (ts₁ q) (ts₂ q)) :=
          mem_defEqsOfSet_iff.mpr ⟨_, Set.mem_iUnion.mpr ⟨r, ⟨j', rfl⟩⟩, i', rfl⟩
        simpa only [Term.realize_applyUnary, Term.realize_applyBin] using hv _ hmem
    have hfn : (Term.func f ts₁).realize v = (Term.func f ts₂).realize v := by
      simp only [Term.realize_func]
      exact congrArg (Structure.funMap f) (funext hts)
    simp only [Term.realize_applyUnary, Term.realize_applyBin, hfn]
    exact (hAlg.2 A hA _ _).mpr rfl i j

end GeneralProperties

section TarskiBuilder

private lemma realize_quotMk_var {P : Type w} (θ : L.Congruence (L.Term P)) (t : L.Term P) :
    t.realize (fun p ↦ θ.quotMk (Term.var p)) = θ.quotMk t := by
  induction t with
  | var p => rfl
  | func f ts ih =>
    simp only [Term.realize_func]
    have hfun : (fun i ↦ (ts i).realize (fun p ↦ θ.quotMk (Term.var p))) =
        fun i ↦ θ.quotMk (ts i) := funext ih
    rw [hfun, Congruence.funMap_quotMk]
    rfl

/-- **Lindenbaum–Tarski Algebraization Builder**: if `R` is a `SetFmlaLogic`, `Δ` is a congruence
system modulo `R`, `φ ⊣⊢_R Δ(δ(φ), ε(φ))`, `R` is sound for `K` wrt `δ ≈ ε`, `K` satisfies
`(Alg2)`, and every Tarski quotient `L.Term P ⧸ tarskiCongruence R Δ Γ` belongs to `K`, then
`IsAlgebraizable R K Δ δ ε`. -/
theorem isAlgebraizable_of_tarski {P : Type w} {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    {K : Set (Bundled.{max u w} L.Structure)} {m k : ℕ}
    (Δ : Fin k → L.Term (Fin 2)) (hΔ : HasEquivCongruence R Δ)
    (δ ε : Fin m → L.Term Unit)
    (hDet₁ : ∀ (φ : L.Term P) (i : Fin m) (j : Fin k),
      R {φ} ((Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ)))
    (hDet₂ : ∀ φ : L.Term P,
      R (⋃ i : Fin m, equivFmlSet Δ ((δ i).applyUnary φ) ((ε i).applyUnary φ)) φ)
    (hSound : ∀ (Γ : Set (L.Term P)) (φ : L.Term P), R Γ φ →
      ∀ i : Fin m, EqSemantic K (defEqsOfSet δ ε Γ)
        ((δ i).applyUnary φ, (ε i).applyUnary φ))
    (hInv : SatisfiesAlgInv K Δ δ ε)
    (hTarski : ∀ Γ : Set (L.Term P),
      Bundled.of (c := L.Structure) (tarskiCongruence R Δ hΔ Γ).Quotient ∈ K) :
    IsAlgebraizable R K Δ δ ε := by
  refine ⟨fun Γ φ ↦ ⟨hSound Γ φ, fun hsem ↦ ?_⟩, hInv⟩
  let θ := tarskiCongruence R Δ hΔ Γ
  let A := Bundled.of (c := L.Structure) θ.Quotient
  let v₀ : P → A := fun p ↦ θ.quotMk (Term.var p)
  have hv₀_realize : ∀ t : L.Term P, t.realize v₀ = θ.quotMk t := realize_quotMk_var θ
  have hv₀ : ∀ e ∈ defEqsOfSet δ ε Γ, e.1.realize v₀ = e.2.realize v₀ := by
    rintro e he
    rcases mem_defEqsOfSet_iff.mp he with ⟨γ, hγ, i, rfl⟩
    rw [hv₀_realize, hv₀_realize]
    apply Quotient.sound
    intro j
    exact IsSetFmlaLogic.trans (hDet₁ γ i j) fun χ hχ ↦ by
      rw [Set.mem_singleton_iff] at hχ; subst hχ; exact IsSetFmlaLogic.refl hγ
  have hgoal : ∀ i : Fin m,
      ((δ i).applyUnary φ).realize v₀ = ((ε i).applyUnary φ).realize v₀ :=
    fun i ↦ hsem i A (hTarski Γ) v₀ hv₀
  refine IsSetFmlaLogic.trans (hDet₂ φ) fun χ hχ ↦ ?_
  simp only [Set.mem_iUnion, mem_equivFmlSet_iff] at hχ
  rcases hχ with ⟨i, j, rfl⟩
  have hq : θ.quotMk ((δ i).applyUnary φ) = θ.quotMk ((ε i).applyUnary φ) := by
    rw [← hv₀_realize, ← hv₀_realize]; exact hgoal i
  exact Quotient.exact hq j

@[instance_reducible]
private def uliftStructure (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    L.Structure (ULift.{w'} A) where
  funMap f xs := ⟨Structure.funMap f (fun i ↦ (xs i).down)⟩
  RelMap r xs := Structure.RelMap r (fun i ↦ (xs i).down)

private def uliftEquiv (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    let _ := uliftStructure L A
    ULift.{w'} A ≃[L] A :=
  let _ := uliftStructure L A
  { toEquiv := _root_.Equiv.ulift
    map_fun' _ _ := rfl
    map_rel' _ _ := Iff.rfl }

private lemma satisfiesAlgInv_modelsFinEquations_aux [L.IsAlgebraic]
    (E : Set L.FinEquation) {m k : ℕ} (Δ : Fin k → L.Term (Fin 2))
    (δ ε : Fin m → L.Term Unit)
    (h : SatisfiesAlgInv (modelsFinEquations.{u, v, max u w''} E) Δ δ ε) :
    SatisfiesAlgInv (modelsFinEquations.{u, v, max u w'} E) Δ δ ε := by
  intro A hA a b
  let _ := A.str
  let v : Fin 2 → A := ![a, b]
  let θ := Congruence.ker (Term.evalHom (L := L) (M := A) v)
  let Q := θ.Quotient
  let emb : Q ↪[L] A := Congruence.kerLiftEmbedding (Term.evalHom (L := L) (M := A) v)
  let _ : L.Structure (ULift.{w''} Q) := uliftStructure L Q
  let ueq : ULift.{w''} Q ≃[L] Q := uliftEquiv L Q
  have hU : Bundled.of (c := L.Structure) (ULift.{w''} Q) ∈
      modelsFinEquations.{u, v, max u w''} E := fun e he ↦
    ueq.toEmbedding.satisfiesEquation (emb.satisfiesEquation (hA e he))
  let qa : ULift.{w''} Q := ⟨θ.quotMk (Term.var 0)⟩
  let qb : ULift.{w''} Q := ⟨θ.quotMk (Term.var 1)⟩
  have hqa : emb (ueq qa) = a := rfl
  have hqb : emb (ueq qb) = b := rfl
  have hvec : ∀ x y : ULift.{w''} Q,
      (emb ∘ (ueq ∘ ![x, y]) : Fin 2 → A) = ![emb (ueq x), emb (ueq y)] := fun x y ↦ by
    funext idx; fin_cases idx <;> rfl
  have hcompat : ∀ (x y : ULift.{w''} Q) (i : Fin m) (j : Fin k),
      emb (ueq ((δ i).realize (fun _ ↦ (Δ j).realize ![x, y]))) =
        (δ i).realize (fun _ ↦ (Δ j).realize ![emb (ueq x), emb (ueq y)]) ∧
      emb (ueq ((ε i).realize (fun _ ↦ (Δ j).realize ![x, y]))) =
        (ε i).realize (fun _ ↦ (Δ j).realize ![emb (ueq x), emb (ueq y)]) := by
    intro x y i j
    constructor
    · rw [← HomClass.realize_term ueq, ← HomClass.realize_term emb]
      have hcomp : (emb ∘ (ueq ∘ fun _ : Unit ↦ (Δ j).realize ![x, y])) =
          fun _ : Unit ↦ (Δ j).realize ![emb (ueq x), emb (ueq y)] := funext fun _ ↦ by
        change emb (ueq ((Δ j).realize ![x, y])) = _
        rw [← HomClass.realize_term ueq, ← HomClass.realize_term emb, hvec]
      change (δ i).realize (emb ∘ (ueq ∘ fun _ : Unit ↦ (Δ j).realize ![x, y])) = _
      rw [hcomp]
    · rw [← HomClass.realize_term ueq, ← HomClass.realize_term emb]
      have hcomp : (emb ∘ (ueq ∘ fun _ : Unit ↦ (Δ j).realize ![x, y])) =
          fun _ : Unit ↦ (Δ j).realize ![emb (ueq x), emb (ueq y)] := funext fun _ ↦ by
        change emb (ueq ((Δ j).realize ![x, y])) = _
        rw [← HomClass.realize_term ueq, ← HomClass.realize_term emb, hvec]
      change (ε i).realize (emb ∘ (ueq ∘ fun _ : Unit ↦ (Δ j).realize ![x, y])) = _
      rw [hcomp]
  constructor
  · intro heq
    have hUeq := (h (Bundled.of (ULift.{w''} Q)) hU qa qb).mp fun i j ↦ by
      apply ueq.injective; apply emb.injective
      rw [(hcompat qa qb i j).1, (hcompat qa qb i j).2, hqa, hqb]
      exact heq i j
    exact hqa ▸ hqb ▸ congrArg (fun z ↦ emb (ueq z)) hUeq
  · rintro rfl i j
    have hUeq := (h (Bundled.of (ULift.{w''} Q)) hU qa qa).mpr rfl i j
    rw [← hqa, ← (hcompat qa qa i j).1, ← (hcompat qa qa i j).2]
    exact congrArg (fun z ↦ emb (ueq z)) hUeq

/-- `SatisfiesAlgInv` for `modelsFinEquations E` transfers between any universe `max u w'` and
`max u w''` when `[L.IsAlgebraic]`. -/
theorem satisfiesAlgInv_modelsFinEquations_iff_univ [L.IsAlgebraic]
    (E : Set L.FinEquation) {m k : ℕ} (Δ : Fin k → L.Term (Fin 2))
    (δ ε : Fin m → L.Term Unit) :
    SatisfiesAlgInv (modelsFinEquations.{u, v, max u w'} E) Δ δ ε ↔
      SatisfiesAlgInv (modelsFinEquations.{u, v, max u w''} E) Δ δ ε :=
  ⟨fun h ↦ satisfiesAlgInv_modelsFinEquations_aux E Δ δ ε h,
   fun h ↦ satisfiesAlgInv_modelsFinEquations_aux E Δ δ ε h⟩

/-- `EqSemantic` over `modelsFinEquations E` transfers between `max u w` and `max u w w'`
for arbitrary `P : Type w` when `[L.IsAlgebraic]`. -/
theorem eqSemantic_modelsFinEquations_iff_univ [L.IsAlgebraic] {P : Type w}
    (E : Set L.FinEquation) (Γₑ : Set (L.Term P × L.Term P)) (φₑ : L.Term P × L.Term P) :
    EqSemantic (modelsFinEquations.{u, v, max u w} E) Γₑ φₑ ↔
      EqSemantic (modelsFinEquations.{u, v, max u w w'} E) Γₑ φₑ := by
  constructor <;> intro h A hA v hv
  · let _ := A.str
    let θ := Congruence.ker (Term.evalHom (L := L) (M := A) v)
    let Q := θ.Quotient
    let emb : Q ↪[L] A := Congruence.kerLiftEmbedding (Term.evalHom (L := L) (M := A) v)
    have hQ : Bundled.of (c := L.Structure) Q ∈ modelsFinEquations.{u, v, max u w} E :=
      fun e he ↦ emb.satisfiesEquation (hA e he)
    let vQ : P → Q := fun p ↦ θ.quotMk (Term.var p)
    have hemb : ∀ t : L.Term P, emb (t.realize vQ) = t.realize v := fun t ↦ by
      rw [← HomClass.realize_term emb]
      have hsub : (emb ∘ vQ : P → A) = v := funext fun _ ↦ rfl
      rw [hsub]
    rw [← hemb φₑ.1, ← hemb φₑ.2]
    have hvQ : ∀ e ∈ Γₑ, e.1.realize vQ = e.2.realize vQ := fun e he ↦
      emb.injective (by rw [hemb, hemb]; exact hv e he)
    exact congrArg emb (h (Bundled.of Q) hQ vQ hvQ)
  · let _ := A.str
    let θ := Congruence.ker (Term.evalHom (L := L) (M := A) v)
    let Q := θ.Quotient
    let emb : Q ↪[L] A := Congruence.kerLiftEmbedding (Term.evalHom (L := L) (M := A) v)
    let _ : L.Structure (ULift.{w'} Q) := uliftStructure L Q
    let ueq : ULift.{w'} Q ≃[L] Q := uliftEquiv L Q
    have hU : Bundled.of (c := L.Structure) (ULift.{w'} Q) ∈
        modelsFinEquations.{u, v, max u w w'} E := fun e he ↦
      ueq.toEmbedding.satisfiesEquation (emb.satisfiesEquation (hA e he))
    let vU : P → ULift.{w'} Q := fun p ↦ ⟨θ.quotMk (Term.var p)⟩
    have hemb : ∀ t : L.Term P, emb (ueq (t.realize vU)) = t.realize v := fun t ↦ by
      rw [← HomClass.realize_term ueq, ← HomClass.realize_term emb]
      have hsub : (emb ∘ (ueq ∘ vU) : P → A) = v := funext fun _ ↦ rfl
      change t.realize (emb ∘ (ueq ∘ vU)) = t.realize v
      rw [hsub]
    rw [← hemb φₑ.1, ← hemb φₑ.2]
    have hvU : ∀ e ∈ Γₑ, e.1.realize vU = e.2.realize vU := fun e he ↦
      ueq.injective (emb.injective (by rw [hemb, hemb]; exact hv e he))
    exact congrArg (fun z ↦ emb (ueq z)) (h (Bundled.of (ULift.{w'} Q)) hU vU hvU)

/-- **Hilbert Calculus Strong Algebraizability Theorem**: to show that a finitary calculus
`H : SetFmlaCalculus L P` is strongly algebraizable with equational variety
`V = modelsFinEquations.{u, v, max u w w'} E`, it suffices to verify `Δ`-congruence,
mutual detachment, rule soundness wrt `δ ≈ ε`, inverse definability on `V`, and derivability of
every equation in `E` via `Δ`. -/
theorem isStronglyAlgebraizable_modelsFinEquations_of_hilbert [L.IsAlgebraic] {P : Type w}
    (H : SetFmlaCalculus L P) (hfin : H.IsFinitary) (E : Set L.FinEquation)
    {m k : ℕ} (Δ : Fin k → L.Term (Fin 2)) (hΔ : HasEquivCongruence (SetFmlaProvable H) Δ)
    (δ ε : Fin m → L.Term Unit)
    (hDet₁ : ∀ (φ : L.Term P) (i : Fin m) (j : Fin k),
      SetFmlaProvable H {φ} ((Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ)))
    (hDet₂ : ∀ φ : L.Term P,
      SetFmlaProvable H (⋃ i : Fin m, equivFmlSet Δ ((δ i).applyUnary φ) ((ε i).applyUnary φ)) φ)
    (hRule : ∀ r ∈ H.schemas, ∀ i : Fin m,
      EqSemantic (modelsFinEquations.{u, v, max u w w'} E) (defEqsOfSet δ ε r.premises)
        ((δ i).applyUnary r.conclusion, (ε i).applyUnary r.conclusion))
    (hInv : SatisfiesAlgInv (modelsFinEquations.{u, v, max u w w'} E) Δ δ ε)
    (hEq : ∀ e ∈ E, ∀ (σ : Fin e.1 → L.Term P) (j : Fin k),
      SetFmlaProvable H ∅ ((Δ j).applyBin (e.2.1.subst σ) (e.2.2.subst σ))) :
    IsStronglyAlgebraizable (SetFmlaProvable H) (modelsFinEquations.{u, v, max u w w'} E)
      Δ δ ε := by
  let _ : IsSetFmlaLogic (SetFmlaProvable H) := H.isSetFmlaLogic hfin
  have hSoundW : ∀ (Γ : Set (L.Term P)) (φ : L.Term P),
      SetFmlaProvable H Γ φ → ∀ i : Fin m,
        EqSemantic (modelsFinEquations.{u, v, max u w w'} E) (defEqsOfSet δ ε Γ)
          ((δ i).applyUnary φ, (ε i).applyUnary φ) := by
    intro Γ φ hd
    rw [setFmlaProvable_iff] at hd
    induction hd with
    | @hyp φ hφ =>
      intro i
      exact EqSemantic.refl _ (mem_defEqsOfSet_iff.mpr ⟨φ, hφ, i, rfl⟩)
    | @rule r σ hr _ ih =>
      intro i
      have hs := (hRule r hr i).subst σ
      simp only [Term.subst_applyUnary] at hs
      refine hs.trans fun e he ↦ ?_
      rcases he with ⟨⟨a, b⟩, ha, rfl⟩
      rcases mem_defEqsOfSet_iff.mp ha with ⟨γ, hγ, i', hEq'⟩
      cases hEq'
      simpa only [Term.subst_applyUnary] using ih γ hγ i'
  have hSound : ∀ Γ φ, SetFmlaProvable H Γ φ → ∀ i : Fin m,
      EqSemantic (modelsFinEquations.{u, v, max u w} E) (defEqsOfSet δ ε Γ)
        ((δ i).applyUnary φ, (ε i).applyUnary φ) := fun Γ φ hd i ↦
    (eqSemantic_modelsFinEquations_iff_univ (P := P) E _ _).mpr (hSoundW Γ φ hd i)
  have hInv' : SatisfiesAlgInv (modelsFinEquations.{u, v, max u w} E) Δ δ ε :=
    (satisfiesAlgInv_modelsFinEquations_iff_univ.{u, v, w, max w w'} E Δ δ ε).mpr hInv
  have hTarski : ∀ Γ : Set (L.Term P),
      Bundled.of (c := L.Structure) (tarskiCongruence (SetFmlaProvable H) Δ hΔ Γ).Quotient ∈
        modelsFinEquations.{u, v, max u w} E := by
    intro Γ e he
    rw [satisfiesEquation_iff]
    intro v
    choose σ hσ using fun p : Fin e.1 ↦ Quotient.exists_rep (v p)
    have hreal : ∀ t : L.Term (Fin e.1),
        t.realize v = (tarskiCongruence (SetFmlaProvable H) Δ hΔ Γ).quotMk (t.subst σ) := by
      intro t
      induction t with
      | var p => exact (hσ p).symm
      | func f ts ih =>
        simp only [Term.realize_func, Term.subst]
        have hfun : (fun i ↦ (ts i).realize v) =
            (fun i ↦ (tarskiCongruence (SetFmlaProvable H) Δ hΔ Γ).quotMk ((ts i).subst σ)) :=
          funext ih
        rw [hfun, Congruence.funMap_quotMk]
        rfl
    rw [hreal, hreal]
    apply Quotient.sound
    intro j
    exact SetFmlaDeriv.mono (hEq e he σ j) (Set.empty_subset Γ)
  have hAlgMax := isAlgebraizable_of_tarski Δ hΔ δ ε hDet₁ hDet₂ hSound hInv' hTarski
  refine ⟨⟨fun Γ φ ↦ ⟨fun hd i ↦ hSoundW Γ φ hd i, fun hsem ↦ ?_⟩, hInv⟩,
    isEquationalVariety_modelsFinEquations E⟩
  exact (hAlgMax.1 Γ φ).mpr fun i ↦
    (eqSemantic_modelsFinEquations_iff_univ (P := P) E _ _).mpr (hsem i)

/-- Specialization of `isStronglyAlgebraizable_modelsFinEquations_of_hilbert` to
`L : Language.{0, v}` and `P : Type`, yielding `modelsFinEquations.{0, v, w'} E` for every
universe `w'`. -/
theorem isStronglyAlgebraizable_modelsFinEquations_of_hilbert₀ {L : Language.{0, v}}
    [L.IsAlgebraic] {P : Type} (H : SetFmlaCalculus L P) (hfin : H.IsFinitary)
    (E : Set L.FinEquation) {m k : ℕ} (Δ : Fin k → L.Term (Fin 2))
    (hΔ : HasEquivCongruence (SetFmlaProvable H) Δ) (δ ε : Fin m → L.Term Unit)
    (hDet₁ : ∀ (φ : L.Term P) (i : Fin m) (j : Fin k),
      SetFmlaProvable H {φ} ((Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ)))
    (hDet₂ : ∀ φ : L.Term P,
      SetFmlaProvable H (⋃ i : Fin m, equivFmlSet Δ ((δ i).applyUnary φ) ((ε i).applyUnary φ)) φ)
    (hRule : ∀ r ∈ H.schemas, ∀ i : Fin m,
      EqSemantic (modelsFinEquations.{0, v, w'} E) (defEqsOfSet δ ε r.premises)
        ((δ i).applyUnary r.conclusion, (ε i).applyUnary r.conclusion))
    (hInv : SatisfiesAlgInv (modelsFinEquations.{0, v, w'} E) Δ δ ε)
    (hEq : ∀ e ∈ E, ∀ (σ : Fin e.1 → L.Term P) (j : Fin k),
      SetFmlaProvable H ∅ ((Δ j).applyBin (e.2.1.subst σ) (e.2.2.subst σ))) :
    IsStronglyAlgebraizable (SetFmlaProvable H) (modelsFinEquations.{0, v, w'} E) Δ δ ε :=
  isStronglyAlgebraizable_modelsFinEquations_of_hilbert H hfin E Δ hΔ δ ε hDet₁ hDet₂ hRule hInv hEq

end TarskiBuilder

/-! ### 2. Leibniz Injectivity, Fragment Inheritance, and Syntactic Conservativity -/

section LeibnizCriterion

variable {P : Type w} {R : SetFmlaRelation L P} {K : Set (Bundled.{w'} L.Structure)}
  {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit}

/-- **Blok–Pigozzi Leibniz Characterization**: in an algebraizable logic, a formula `φ` belongs to
an `R`-theory `T` if and only if all defining equation pairs `((δ i)(φ), (ε i)(φ))` lie in the
Leibniz congruence `leibnizCongruence L T`. -/
theorem mem_theory_iff_defEq_mem_leibnizCongruence [IsSetFmlaLogic R]
    (hAlg : IsAlgebraizable R K Δ δ ε) {T : Set (L.Term P)} (hT : IsTheory R T) (φ : L.Term P) :
    φ ∈ T ↔ ∀ i : Fin m, ((δ i).applyUnary φ, (ε i).applyUnary φ) ∈
      {p : L.Term P × L.Term P | leibnizCongruence L T p.1 p.2} := by
  constructor
  · intro hφ i c
    have hstep : ∀ (a b : L.Term P),
        (∀ A ∈ K, ∀ v : P → A, ((δ i).applyUnary φ).realize v = ((ε i).applyUnary φ).realize v →
          a.realize v = b.realize v) →
        R {φ, a} b := by
      intro a b hab
      refine (hAlg.1 {φ, a} b).mpr fun i' A hA v hv ↦ ?_
      have hφv : ((δ i).applyUnary φ).realize v = ((ε i).applyUnary φ).realize v := by
        simpa only [Term.realize_applyUnary] using
          hv _ (mem_defEqsOfSet_iff.mpr ⟨φ, Or.inl rfl, i, rfl⟩)
      have habv : a.realize v = b.realize v := hab A hA v hφv
      have haeq := hv _ (mem_defEqsOfSet_iff.mpr ⟨a, Or.inr rfl, i', rfl⟩)
      simp only [Term.realize_applyUnary] at haeq ⊢
      rw [← habv]
      exact haeq
    constructor
    · intro hc
      refine hT _ (IsSetFmlaLogic.mono
        (hstep (substHole ((δ i).applyUnary φ) c) (substHole ((ε i).applyUnary φ) c)
          fun A hA v hφv ↦ ?_) ?_)
      · simp only [realize_substHole]; rw [hφv]
      · rintro _ (rfl | rfl) <;> assumption
    · intro hc
      refine hT _ (IsSetFmlaLogic.mono
        (hstep (substHole ((ε i).applyUnary φ) c) (substHole ((δ i).applyUnary φ) c)
          fun A hA v hφv ↦ ?_) ?_)
      · simp only [realize_substHole]; rw [hφv]
      · rintro _ (rfl | rfl) <;> assumption
  · intro hmem
    have h1 : ∀ (i : Fin m) (j : Fin k),
        (Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ) ∈ T := by
      intro i j
      have hrefl : (Δ j).applyBin ((ε i).applyUnary φ) ((ε i).applyUnary φ) ∈ T :=
        hT _ (IsSetFmlaLogic.mono (hAlg.provable_equiv_refl _ j) (Set.empty_subset _))
      let c : L.Term (Unit ⊕ P) :=
        (Δ j).subst ![Term.var (Sum.inl ()), ((ε i).applyUnary φ).relabel Sum.inr]
      have hL : substHole ((δ i).applyUnary φ) c =
          (Δ j).applyBin ((δ i).applyUnary φ) ((ε i).applyUnary φ) := by
        simp only [substHole_def, c, Term.applyBin_def, Term.subst_subst]
        congr 1; funext x; fin_cases x
        · rfl
        · exact substHole_relabel_inr ((δ i).applyUnary φ) ((ε i).applyUnary φ)
      have hR : substHole ((ε i).applyUnary φ) c =
          (Δ j).applyBin ((ε i).applyUnary φ) ((ε i).applyUnary φ) := by
        simp only [substHole_def, c, Term.applyBin_def, Term.subst_subst]
        congr 1; funext x; fin_cases x
        · rfl
        · exact substHole_relabel_inr ((ε i).applyUnary φ) ((ε i).applyUnary φ)
      have hiff := hmem i c
      rw [hL, hR] at hiff
      exact hiff.mpr hrefl
    refine hT φ (IsSetFmlaLogic.trans (hAlg.equiv_defEq_self φ).2 fun χ hχ ↦ ?_)
    simp only [Set.mem_iUnion, mem_equivFmlSet_iff] at hχ
    rcases hχ with ⟨i, j, rfl⟩
    exact IsSetFmlaLogic.refl (h1 i j)

/-- **Leibniz Operator Injectivity Theorem** (Blok–Pigozzi 1989): in any algebraizable logic, the
Leibniz congruence map `T ↦ leibnizCongruence L T` is injective on `R`-theories. -/
theorem eq_of_leibnizCongruence_eq [IsSetFmlaLogic R] (hAlg : IsAlgebraizable R K Δ δ ε)
    {T₁ T₂ : Set (L.Term P)} (hT₁ : IsTheory R T₁) (hT₂ : IsTheory R T₂)
    (hΩ : leibnizCongruence L T₁ = leibnizCongruence L T₂) : T₁ = T₂ := by
  ext φ
  rw [mem_theory_iff_defEq_mem_leibnizCongruence hAlg hT₁ φ,
      mem_theory_iff_defEq_mem_leibnizCongruence hAlg hT₂ φ]
  simp only [Set.mem_ofPred_eq, hΩ]

/-- **Non-Algebraizability Criterion**: if two distinct `R`-theories share the same Leibniz
congruence, then `R` is not algebraizable with respect to any algebraic semantics and transformers.
-/
theorem not_isAlgebraizable_of_leibnizCongruence_eq [IsSetFmlaLogic R]
    {T₁ T₂ : Set (L.Term P)} (hT₁ : IsTheory R T₁) (hT₂ : IsTheory R T₂)
    (hne : T₁ ≠ T₂) (hΩ : leibnizCongruence L T₁ = leibnizCongruence L T₂)
    {m k : ℕ} (K : Set (Bundled.{w'} L.Structure))
    (Δ : Fin k → L.Term (Fin 2)) (δ ε : Fin m → L.Term Unit) :
    ¬ IsAlgebraizable R K Δ δ ε :=
  fun hAlg ↦ hne (eq_of_leibnizCongruence_eq hAlg hT₁ hT₂ hΩ)

/-- Any `SetFmlaLogic` with no theorems (over a nonempty variable type) is non-algebraizable. -/
theorem not_isAlgebraizable_of_no_theorems [Nonempty P] [IsSetFmlaLogic R]
    (hNo : ∀ φ : L.Term P, ¬ R ∅ φ)
    {m k : ℕ} (K : Set (Bundled.{w'} L.Structure))
    (Δ : Fin k → L.Term (Fin 2)) (δ ε : Fin m → L.Term Unit) :
    ¬ IsAlgebraizable R K Δ δ ε := by
  refine not_isAlgebraizable_of_leibnizCongruence_eq (isTheory_empty_of_no_theorems hNo)
    (isTheory_univ R) ?_ ?_ K Δ δ ε
  · intro heq
    obtain ⟨p⟩ := ‹Nonempty P›
    have hmem : (Term.var p : L.Term P) ∈ (∅ : Set (L.Term P)) := by rw [heq]; trivial
    exact hmem
  · simp

end LeibnizCriterion

section FragmentsAndConservativity

/-- **Blok–Pigozzi Fragment Algebraizability (Corollary 2.12)**: if `R₁` is the `ϕ`-fragment of
`R₂` (`R₁ Γ φ ↔ R₂ (ϕ.onTerm '' Γ) (ϕ.onTerm φ)`), and `R₂` is algebraizable with `K₂` via
`ϕ`-translations of `(Δ₁, δ₁, ε₁)`, then `R₁` is algebraizable with `ϕ.reductClass K₂` via
`(Δ₁, δ₁, ε₁)`. -/
theorem IsAlgebraizable.of_fragment {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {P : Type w} (ϕ : L₁ →ᴸ L₂) {R₁ : SetFmlaRelation L₁ P} {R₂ : SetFmlaRelation L₂ P}
    (hFrag : ∀ Γ φ, R₁ Γ φ ↔ R₂ (ϕ.onTerm '' Γ) (ϕ.onTerm φ))
    {K₂ : Set (Bundled.{w'} L₂.Structure)} {m k : ℕ}
    {Δ₁ : Fin k → L₁.Term (Fin 2)} {δ₁ ε₁ : Fin m → L₁.Term Unit}
    (hAlg₂ : IsAlgebraizable R₂ K₂ (ϕ.onTerm ∘ Δ₁) (ϕ.onTerm ∘ δ₁) (ϕ.onTerm ∘ ε₁)) :
    IsAlgebraizable R₁ (ϕ.reductClass K₂) Δ₁ δ₁ ε₁ := by
  constructor
  · intro Γ φ
    rw [hFrag Γ φ, hAlg₂.1]
    refine forall_congr' fun i ↦ ?_
    rw [defEqsOfSet_onTerm_image, Function.comp_apply, Function.comp_apply,
      ← ϕ.onTerm_applyUnary (δ₁ i) φ, ← ϕ.onTerm_applyUnary (ε₁ i) φ]
    exact eqSemantic_onTerm_iff_reductClass ϕ K₂ (defEqsOfSet δ₁ ε₁ Γ)
      ((δ₁ i).applyUnary φ, (ε₁ i).applyUnary φ)
  · rintro _ ⟨A, hA, rfl⟩ a b
    let _ := A.str
    let _ : L₁.Structure A.α := ϕ.reduct A.α
    have _ : ϕ.IsExpansionOn A.α := ϕ.isExpansionOn_reduct A.α
    let a' : A.α := a
    let b' : A.α := b
    have hinv := hAlg₂.2 A hA a' b'
    simp only [Function.comp_apply, LHom.realize_onTerm] at hinv
    exact hinv

/-- Subreduct variant of Corollary 2.12: `R₁` is algebraizable with `classS (ϕ.reductClass K₂)`.
-/
theorem IsAlgebraizable.of_fragment_classS {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {P : Type w} (ϕ : L₁ →ᴸ L₂) {R₁ : SetFmlaRelation L₁ P} {R₂ : SetFmlaRelation L₂ P}
    (hFrag : ∀ Γ φ, R₁ Γ φ ↔ R₂ (ϕ.onTerm '' Γ) (ϕ.onTerm φ))
    {K₂ : Set (Bundled.{w'} L₂.Structure)} {m k : ℕ}
    {Δ₁ : Fin k → L₁.Term (Fin 2)} {δ₁ ε₁ : Fin m → L₁.Term Unit}
    (hAlg₂ : IsAlgebraizable R₂ K₂ (ϕ.onTerm ∘ Δ₁) (ϕ.onTerm ∘ δ₁) (ϕ.onTerm ∘ ε₁)) :
    IsAlgebraizable R₁ (classS (ϕ.reductClass K₂)) Δ₁ δ₁ ε₁ := by
  have hRed := IsAlgebraizable.of_fragment ϕ hFrag hAlg₂
  refine ⟨fun Γ φ ↦ ?_, satisfiesAlgInv_classS_iff.mpr hRed.2⟩
  rw [hRed.1]
  exact forall_congr' fun i ↦ eqSemantic_classS_iff.symm

/-- Subreduct-equality transport for Corollary 2.12: if `K₁` lies between `ϕ.reductClass K₂`
and `classP (classS (ϕ.reductClass K₂))` (in particular whenever `K₁ = classS (ϕ.reductClass K₂)`),
then `IsAlgebraizable R₁ K₁ Δ₁ δ₁ ε₁`. -/
theorem IsAlgebraizable.of_fragment_between {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {P : Type w} (ϕ : L₁ →ᴸ L₂) {R₁ : SetFmlaRelation L₁ P} {R₂ : SetFmlaRelation L₂ P}
    (hFrag : ∀ Γ φ, R₁ Γ φ ↔ R₂ (ϕ.onTerm '' Γ) (ϕ.onTerm φ))
    {K₁ : Set (Bundled.{w'} L₁.Structure)} {K₂ : Set (Bundled.{w'} L₂.Structure)}
    (hSub₁ : ϕ.reductClass K₂ ⊆ K₁) (hSub₂ : K₁ ⊆ classP (classS (ϕ.reductClass K₂)))
    {m k : ℕ} {Δ₁ : Fin k → L₁.Term (Fin 2)} {δ₁ ε₁ : Fin m → L₁.Term Unit}
    (hAlg₂ : IsAlgebraizable R₂ K₂ (ϕ.onTerm ∘ Δ₁) (ϕ.onTerm ∘ δ₁) (ϕ.onTerm ∘ ε₁)) :
    IsAlgebraizable R₁ K₁ Δ₁ δ₁ ε₁ := by
  have hRed := IsAlgebraizable.of_fragment ϕ hFrag hAlg₂
  refine ⟨fun Γ φ ↦ ?_, (satisfiesAlgInv_classP_iff.mpr
    (satisfiesAlgInv_classS_iff.mpr hRed.2)).anti hSub₂⟩
  rw [hRed.1]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ h.anti hSub₁⟩
  exact (eqSemantic_classP_iff.mpr (eqSemantic_classS_iff.mpr h)).anti hSub₂

/-- **Syntactic Conservativity from Algebraic Subreduct Inclusion**: if `R₁` and `R₂` are
algebraizable with `K₁` and `K₂` via matching `(Δ₁, δ₁, ε₁)` and `ϕ.reductClass K₂ ⊆ K₁ ⊆
classP (classS (ϕ.reductClass K₂))`, then `R₂` is a conservative extension of `R₁`:
`R₂ (ϕ.onTerm '' Γ) (ϕ.onTerm φ) ↔ R₁ Γ φ`. -/
theorem conservative_of_subreduct_subset {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {P : Type w} (ϕ : L₁ →ᴸ L₂) {R₁ : SetFmlaRelation L₁ P} {R₂ : SetFmlaRelation L₂ P}
    {K₁ : Set (Bundled.{w'} L₁.Structure)} {K₂ : Set (Bundled.{w'} L₂.Structure)}
    {m k : ℕ} {Δ₁ : Fin k → L₁.Term (Fin 2)} {δ₁ ε₁ : Fin m → L₁.Term Unit}
    (hAlg₁ : IsAlgebraizable R₁ K₁ Δ₁ δ₁ ε₁)
    (hAlg₂ : IsAlgebraizable R₂ K₂ (ϕ.onTerm ∘ Δ₁) (ϕ.onTerm ∘ δ₁) (ϕ.onTerm ∘ ε₁))
    (hSub₁ : ϕ.reductClass K₂ ⊆ K₁) (hSub₂ : K₁ ⊆ classP (classS (ϕ.reductClass K₂)))
    (Γ : Set (L₁.Term P)) (φ : L₁.Term P) :
    R₂ (ϕ.onTerm '' Γ) (ϕ.onTerm φ) ↔ R₁ Γ φ := by
  rw [hAlg₁.1, hAlg₂.1]
  refine forall_congr' fun i ↦ ?_
  rw [defEqsOfSet_onTerm_image, Function.comp_apply, Function.comp_apply,
    ← ϕ.onTerm_applyUnary (δ₁ i) φ, ← ϕ.onTerm_applyUnary (ε₁ i) φ,
    eqSemantic_onTerm_iff_reductClass ϕ K₂ (defEqsOfSet δ₁ ε₁ Γ)
      ((δ₁ i).applyUnary φ, (ε₁ i).applyUnary φ)]
  exact ⟨fun h ↦ (eqSemantic_classP_iff.mpr (eqSemantic_classS_iff.mpr h)).anti hSub₂,
    fun h ↦ h.anti hSub₁⟩

end FragmentsAndConservativity

end Algebraizability

/-! ### 3. Negative Witness: Non-Algebraizability of `BCI` Implication -/

section BciWitness

/-- Operation symbol for the purely implicational signature `{→}`. -/
inductive ImpOnlySymbol : Type
  | imp
  deriving DecidableEq

/-- Purely implicational algebraic language `{→}` with one binary operation. -/
abbrev impOnlyLang : Language.{0, 0} where
  Functions | 2 => ImpOnlySymbol | _ => Empty
  Relations _ := Empty

instance : impOnlyLang.IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Implication term `s → t` in `impOnlyLang`. -/
def impOnlyOp {α : Type*} (s t : impOnlyLang.Term α) : impOnlyLang.Term α :=
  Term.func (l := 2) ImpOnlySymbol.imp ![s, t]

/-- The purely implicational Hilbert calculus `BCI` (`(B)`, `(C)`, `(I)`, and `(MP)`). -/
noncomputable def bciImpCalculus (P : Type w) [Infinite P] : SetFmlaCalculus impOnlyLang P where
  schemas :=
    let v : Fin 3 → impOnlyLang.Term P := fun i ↦ Term.var (Infinite.natEmbedding P i.1)
    { ⟨∅, impOnlyOp (impOnlyOp (v 0) (v 1))
        (impOnlyOp (impOnlyOp (v 2) (v 0)) (impOnlyOp (v 2) (v 1)))⟩,
      ⟨∅, impOnlyOp (impOnlyOp (v 0) (impOnlyOp (v 1) (v 2)))
        (impOnlyOp (v 1) (impOnlyOp (v 0) (v 2)))⟩,
      ⟨∅, impOnlyOp (v 0) (v 0)⟩,
      ⟨{v 0, impOnlyOp (v 0) (v 1)}, v 1⟩ }

private lemma bci_isFinitary {P : Type w} [Infinite P] : (bciImpCalculus P).IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl) <;> simp

private local instance instImpOnlyInt : impOnlyLang.Structure ℤ where
  funMap {_n} _ xs := match _n with | 2 => xs 1 - xs 0 | _ => 0
  RelMap r _ := Empty.elim r

private lemma bci_sound (P : Type w) [Infinite P] (D : Set ℤ)
    (h0 : (0 : ℤ) ∈ D) (hadd : ∀ a b : ℤ, a ∈ D → b - a ∈ D → b ∈ D) :
    (bciImpCalculus P).SoundForMatrix (⟨D⟩ : LogicalMatrix impOnlyLang ℤ) := by
  rintro r (rfl | rfl | rfl | rfl) v hv
  · change (((v (Infinite.natEmbedding P 1)) - (v (Infinite.natEmbedding P 2))) -
        ((v (Infinite.natEmbedding P 0)) - (v (Infinite.natEmbedding P 2)))) -
        ((v (Infinite.natEmbedding P 1)) - (v (Infinite.natEmbedding P 0))) ∈ D
    have heq : ((v (Infinite.natEmbedding P 1) - v (Infinite.natEmbedding P 2)) -
        (v (Infinite.natEmbedding P 0) - v (Infinite.natEmbedding P 2))) -
        (v (Infinite.natEmbedding P 1) - v (Infinite.natEmbedding P 0)) = 0 := by omega
    rw [heq]; exact h0
  · change ((v (Infinite.natEmbedding P 2) - v (Infinite.natEmbedding P 0)) -
        v (Infinite.natEmbedding P 1)) -
        ((v (Infinite.natEmbedding P 2) - v (Infinite.natEmbedding P 1)) -
          v (Infinite.natEmbedding P 0)) ∈ D
    have heq : ((v (Infinite.natEmbedding P 2) - v (Infinite.natEmbedding P 0)) -
        v (Infinite.natEmbedding P 1)) -
        ((v (Infinite.natEmbedding P 2) - v (Infinite.natEmbedding P 1)) -
          v (Infinite.natEmbedding P 0)) = 0 := by omega
    rw [heq]; exact h0
  · change v (Infinite.natEmbedding P 0) - v (Infinite.natEmbedding P 0) ∈ D
    rw [sub_self]; exact h0
  · have h1 := hv _ (Or.inl rfl)
    have h2 := hv _ (Or.inr rfl)
    exact hadd _ _ h1 h2

private noncomputable def bciIntTerm {P : Type w} [Infinite P] : ℤ → impOnlyLang.Term P
  | Int.ofNat n =>
    let t1 : impOnlyLang.Term P := Term.var (Infinite.natEmbedding P 0)
    let t0 : impOnlyLang.Term P := impOnlyOp t1 t1
    let tm1 : impOnlyLang.Term P := impOnlyOp t1 t0
    Nat.rec t0 (fun _ acc ↦ impOnlyOp tm1 acc) n
  | Int.negSucc n =>
    let t1 : impOnlyLang.Term P := Term.var (Infinite.natEmbedding P 0)
    let t0 : impOnlyLang.Term P := impOnlyOp t1 t1
    Nat.rec (impOnlyOp t1 t0) (fun _ acc ↦ impOnlyOp t1 acc) n

private lemma bci_eval_intTerm {P : Type w} [Infinite P] (h : impOnlyLang.Term P →[impOnlyLang] ℤ)
    (hvar : ∀ p : P, h (Term.var p) = 1) (z : ℤ) : h (bciIntTerm z) = z := by
  have himp : ∀ s t : impOnlyLang.Term P, h (impOnlyOp s t) = h t - h s := fun s t ↦ by
    change h (Structure.funMap (L := impOnlyLang) (n := 2) ImpOnlySymbol.imp ![s, t]) = h t - h s
    rw [h.map_fun]
    rfl
  cases z with
  | ofNat n =>
    induction n with
    | zero => simp [bciIntTerm, himp, hvar]
    | succ n ih =>
      simp only [bciIntTerm] at ih ⊢
      rw [himp, himp, himp, hvar, ih]
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      omega
  | negSucc n =>
    induction n with
    | zero => simp [bciIntTerm, himp, hvar]
    | succ n ih =>
      simp only [bciIntTerm] at ih ⊢
      rw [himp, hvar, ih]
      omega

private lemma substHole_bciCtx {P : Type w} (s t : impOnlyLang.Term P) :
    substHole s (impOnlyOp (Term.var (Sum.inl ())) (t.relabel Sum.inr)) = impOnlyOp s t := by
  simp only [impOnlyOp, substHole_func]
  congr 1; funext i; fin_cases i <;> simp

/-- **Non-Algebraizability of `BCI` Implication**: over any infinite variable type `P`, the
purely implicational calculus `bciImpCalculus P` is not algebraizable wrt any model class `K` and
transformers `(Δ, δ, ε)`, witnessed by two distinct `(ℤ, b - a)` preimage theories sharing the
same Leibniz congruence. -/
theorem bciImpCalculus_not_isAlgebraizable {P : Type w} [Infinite P] {m k : ℕ}
    (K : Set (Bundled.{w'} impOnlyLang.Structure)) (Δ : Fin k → impOnlyLang.Term (Fin 2))
    (δ ε : Fin m → impOnlyLang.Term Unit) :
    ¬ IsAlgebraizable (SetFmlaProvable (bciImpCalculus P)) K Δ δ ε := by
  let _ : IsSetFmlaLogic (SetFmlaProvable (bciImpCalculus P)) :=
    (bciImpCalculus P).isSetFmlaLogic bci_isFinitary
  let h : impOnlyLang.Term P →[impOnlyLang] ℤ := Term.evalHom (fun _ ↦ (1 : ℤ))
  have hvar : ∀ p : P, h (Term.var p) = 1 := fun _ ↦ rfl
  have himp : ∀ s t : impOnlyLang.Term P, h (impOnlyOp s t) = h t - h s := fun s t ↦ by
    change h (Structure.funMap (L := impOnlyLang) (n := 2) ImpOnlySymbol.imp ![s, t]) = h t - h s
    rw [h.map_fun]
    rfl
  let M₁ : LogicalMatrix impOnlyLang ℤ := ⟨{0}⟩
  let M₂ : LogicalMatrix impOnlyLang ℤ := ⟨{z : ℤ | 0 ≤ z}⟩
  have hS₁ : (bciImpCalculus P).SoundForMatrix M₁ :=
    bci_sound P {0} rfl fun a b ha hba ↦ by rw [Set.mem_singleton_iff] at ha hba ⊢; omega
  have hS₂ : (bciImpCalculus P).SoundForMatrix M₂ :=
    bci_sound P {z | 0 ≤ z} (by change (0 : ℤ) ≤ 0; omega) fun a b ha hba ↦ by
      change 0 ≤ a at ha; change 0 ≤ b - a at hba; change 0 ≤ b; omega
  let T₁ := h ⁻¹' M₁.designated
  let T₂ := h ⁻¹' M₂.designated
  have hT₁ : IsTheory (SetFmlaProvable (bciImpCalculus P)) T₁ :=
    SetFmlaCalculus.SoundForMatrix.isTheory_preimage_hom hS₁ h
  have hT₂ : IsTheory (SetFmlaProvable (bciImpCalculus P)) T₂ :=
    SetFmlaCalculus.SoundForMatrix.isTheory_preimage_hom hS₂ h
  have hne : T₁ ≠ T₂ := by
    intro heq
    let p₀ := Infinite.natEmbedding P 0
    have hmem₂ : Term.var p₀ ∈ T₂ := by change (0 : ℤ) ≤ h (Term.var p₀); rw [hvar]; omega
    have hmem₁ : Term.var p₀ ∈ T₁ := heq ▸ hmem₂
    change h (Term.var p₀) = 0 at hmem₁
    rw [hvar] at hmem₁
    omega
  have hΩ₁ : leibnizCongruence impOnlyLang T₁ = Congruence.ker h := by
    refine le_antisymm ?_ (ker_le_leibnizCongruence_preimage h M₁.designated)
    intro φ ψ hΩ
    let c : impOnlyLang.Term (Unit ⊕ P) :=
      impOnlyOp (Term.var (Sum.inl ())) ((bciIntTerm (h φ)).relabel Sum.inr)
    have hL : substHole φ c = impOnlyOp φ (bciIntTerm (h φ)) := substHole_bciCtx φ _
    have hR : substHole ψ c = impOnlyOp ψ (bciIntTerm (h φ)) := substHole_bciCtx ψ _
    have hmemL : substHole φ c ∈ T₁ := by
      rw [hL]
      change h (impOnlyOp φ (bciIntTerm (h φ))) = 0
      rw [himp, bci_eval_intTerm h hvar, sub_self]
    have hmemR := (hΩ c).mp hmemL
    rw [hR] at hmemR
    change h (impOnlyOp ψ (bciIntTerm (h φ))) = 0 at hmemR
    rw [himp, bci_eval_intTerm h hvar] at hmemR
    change h φ = h ψ
    omega
  have hΩ₂ : leibnizCongruence impOnlyLang T₂ = Congruence.ker h := by
    refine le_antisymm ?_ (ker_le_leibnizCongruence_preimage h M₂.designated)
    intro φ ψ hΩ
    let c₁ : impOnlyLang.Term (Unit ⊕ P) :=
      impOnlyOp (Term.var (Sum.inl ())) ((bciIntTerm (h φ)).relabel Sum.inr)
    let c₂ : impOnlyLang.Term (Unit ⊕ P) :=
      impOnlyOp (Term.var (Sum.inl ())) ((bciIntTerm (h ψ)).relabel Sum.inr)
    have hL₁ : substHole φ c₁ ∈ T₂ := by
      rw [show substHole φ c₁ = impOnlyOp φ (bciIntTerm (h φ)) from substHole_bciCtx φ _]
      change 0 ≤ h (impOnlyOp φ (bciIntTerm (h φ)))
      rw [himp, bci_eval_intTerm h hvar, sub_self]
    have hR₁ := (hΩ c₁).mp hL₁
    rw [show substHole ψ c₁ = impOnlyOp ψ (bciIntTerm (h φ)) from substHole_bciCtx ψ _] at hR₁
    change 0 ≤ h (impOnlyOp ψ (bciIntTerm (h φ))) at hR₁
    rw [himp, bci_eval_intTerm h hvar] at hR₁
    have hR₂ : substHole ψ c₂ ∈ T₂ := by
      rw [show substHole ψ c₂ = impOnlyOp ψ (bciIntTerm (h ψ)) from substHole_bciCtx ψ _]
      change 0 ≤ h (impOnlyOp ψ (bciIntTerm (h ψ)))
      rw [himp, bci_eval_intTerm h hvar, sub_self]
    have hL₂ := (hΩ c₂).mpr hR₂
    rw [show substHole φ c₂ = impOnlyOp φ (bciIntTerm (h ψ)) from substHole_bciCtx φ _] at hL₂
    change 0 ≤ h (impOnlyOp φ (bciIntTerm (h ψ))) at hL₂
    rw [himp, bci_eval_intTerm h hvar] at hL₂
    change h φ = h ψ
    omega
  exact not_isAlgebraizable_of_leibnizCongruence_eq hT₁ hT₂ hne (hΩ₁.trans hΩ₂.symm) K Δ δ ε

end BciWitness

end AlgebraicLogic

