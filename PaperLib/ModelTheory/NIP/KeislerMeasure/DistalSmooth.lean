module

public import PaperLib.ModelTheory.Classification.Distal
public import PaperLib.ModelTheory.NIP.KeislerMeasure.Properties

import Mathlib.Analysis.Real.Cardinality
import PaperLib.ModelTheory.Classification.DistalHonestDef

/-!
# Smoothness of Generically Stable Keisler Measures in Distal Theories

This module proves Simon's theorem on smoothness of generically stable Keisler measures in distal
theories (Simon 2013, Theorem 1.1; Simon 2015, Lemma 7.17 and Proposition 9.26) completely under
standard Lean axioms via Strong Honest Definitions
(`PaperLib.ModelTheory.Classification.DistalHonestDef`), derives its reduct consequences (used
directly for distal-reduct smoothness), and proves both base-case witnesses and a
hypothesis-sharpness counterexample showing that distality (`L.IsDistalIn M`) cannot be dropped.

## Main definitions

- `PaperLib.FirstOrder.Language.ElementarySubstructure.reduct`: reduct of an elementary
  substructure along an expansion `ι : L' →ᴸ L`.
- `PaperLib.FirstOrder.Language.emptyElementarySubstructureOfInfinite`: elementary substructure of
  `(M, Language.empty)` induced by any infinite subset.
- `PaperLib.FirstOrder.Language.cofiniteKeislerMeasure`: global cofinite `0-1` Keisler measure on
  an infinite pure set `(M, Language.empty)`.

## Main results

- `PaperLib.FirstOrder.Language.IsTypeSaturated.reduct`,
  `PaperLib.FirstOrder.Language.ElementarySubstructure.coe_reduct`: reduct stability of
  `κ`-saturation and carrier equality for elementary substructure reducts.
- `PaperLib.FirstOrder.Language.KeislerMeasure.isGenericallyStableOver_dirac_of_mem`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.distalSmooth_baseCase_rat`: base cases where
  realized Dirac measures are simultaneously generically stable and smooth (including on `(ℚ, ≤)`).
- `PaperLib.FirstOrder.Language.isTypeSaturated_empty_of_le_mk`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.distalSmooth_sharpness_not_isDistalIn`: sharpness
  counterexample on `(ℝ, Language.empty)` with `κ = ℵ₁` and countable elementary submodel `ℕ ≺ ℝ`,
  where the global cofinite `0-1` measure is generically stable over `ℕ` yet fails to be smooth
  over `ℕ` because `Language.empty` on `ℝ` is not distal.
- Simon's distal smoothness theorem (Simon 2013, Thm 1.1; Simon 2015, Lem 7.17 / Prop 9.26):
`PaperLib.FirstOrder.Language.KeislerMeasure.isSmoothOver_of_isDistalIn_of_isGenericallyStableOver`
- Reduct smoothness and agreement corollaries for distal reducts in
  `PaperLib.FirstOrder.Language.KeislerMeasure`:
  `KeislerMeasure.isSmoothOver_reduct_of_isDistalIn_of_isGenericallyStableOver`,
  `KeislerMeasure.apply_ofExpansion_eq_of_isDistalIn_of_isGenericallyStableOver`.

## References

- P. Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic **164** (2013), 294–318,
  doi:10.1016/j.apal.2012.10.015.
- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University Press,
  2015, doi:10.1017/CBO9781107415133.
-/

public section

open Cardinal FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder

universe u u' v v' w u₁

namespace PaperLib.FirstOrder.Language

/-! ### 1. Reduct Helpers for Saturation and Elementary Substructures -/

section ReductHelpers

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
variable [Language.Structure L M] [Language.Structure L' M]

/-- The `L'`-reduct of a `κ`-saturated `L`-structure along `ι : L' →ᴸ L` is `κ`-saturated. -/
theorem IsTypeSaturated.reduct (ι : L' →ᴸ L) [ι.IsExpansionOn M] {κ : Cardinal.{w}}
    (hM : L.IsTypeSaturated M κ) : L'.IsTypeSaturated M κ := by
  intro A hA Φ hfin
  have : (ι.addConstants A).IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
  let Φ' : Set (L[[A]].Formula Unit) := (ι.addConstants A).onFormula '' Φ
  have hfin' : ∀ Δ' : Finset (L[[A]].Formula Unit), (Δ' : Set _) ⊆ Φ' →
      ∃ d : M, ∀ ψ' ∈ Δ', ψ'.Realize (fun _ ↦ d) := by
    intro Δ' hΔ'
    classical
    let Δ : Finset (L'[[A]].Formula Unit) :=
      Δ'.attach.image fun p ↦ (hΔ' p.2).choose
    have hΔsub : (Δ : Set _) ⊆ Φ := by
      rintro ψ hψ
      rcases Finset.mem_image.mp hψ with ⟨p, _, rfl⟩
      exact (hΔ' p.2).choose_spec.1
    obtain ⟨d, hd⟩ := hfin Δ hΔsub
    refine ⟨d, fun ψ' hψ' ↦ ?_⟩
    have hspec := (hΔ' hψ').choose_spec
    have hmem : (hΔ' hψ').choose ∈ Δ :=
      Finset.mem_image.mpr ⟨⟨ψ', hψ'⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hspec.2, LHom.realize_onFormula]
    exact hd _ hmem
  obtain ⟨d, hd⟩ := hM A hA Φ' hfin'
  exact ⟨d, fun ψ hψ ↦ (LHom.realize_onFormula (ι.addConstants A) ψ).mp
    (hd _ ⟨ψ, hψ, rfl⟩)⟩

/-- The `L'`-reduct of an elementary substructure `N : L.ElementarySubstructure M` along an
expansion `ι : L' →ᴸ L`. -/
def ElementarySubstructure.reduct (ι : L' →ᴸ L) [ι.IsExpansionOn M]
    (N : L.ElementarySubstructure M) : L'.ElementarySubstructure M :=
  let S : L'.Substructure M :=
    { carrier := (N : Set M)
      fun_mem := fun f x hx ↦ by
        rw [← ι.map_onFunction f x]
        exact N.toSubstructure.fun_mem (ι.onFunction f) x hx }
  { toSubstructure := S
    isElementary' := by
      have : ι.IsExpansionOn S :=
        { map_onFunction := fun f x ↦ Subtype.ext (ι.map_onFunction f (Subtype.val ∘ x))
          map_onRelation := fun r x ↦ ι.map_onRelation r (Subtype.val ∘ x) }
      intro n φ x
      have h1 : φ.Realize (((↑) : S → M) ∘ x) ↔ (ι.onFormula φ).Realize (((↑) : S → M) ∘ x) :=
        (LHom.realize_onFormula ι φ).symm
      have h2 : φ.Realize x ↔ (ι.onFormula φ).Realize x :=
        (LHom.realize_onFormula ι φ).symm
      exact h1.trans ((N.isElementary (ι.onFormula φ) x).trans h2.symm) }

/-- The underlying carrier of `ElementarySubstructure.reduct ι N` equals the carrier of `N`. -/
@[simp]
theorem ElementarySubstructure.coe_reduct (ι : L' →ᴸ L) [ι.IsExpansionOn M]
    (N : L.ElementarySubstructure M) :
    ((ElementarySubstructure.reduct ι N : L'.ElementarySubstructure M) : Set M) =
      (N : Set M) := by
  rfl

end ReductHelpers

/-! ### 2. Base Cases and Hypothesis-Sharpness Counterexample under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- Indicator function of a clopen set into `ℝ` is continuous. -/
private theorem continuous_clopen_indicator {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) [DecidablePred (· ∈ U)] :
    Continuous (fun x : X ↦ if x ∈ U then (1 : ℝ) else 0) := by
  rw [continuous_def]
  intro V _
  by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
  · have : (fun x : X ↦ if x ∈ U then (1 : ℝ) else 0) ⁻¹' V = Set.univ := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    rw [this]; exact isOpen_univ
  · have : (fun x : X ↦ if x ∈ U then (1 : ℝ) else 0) ⁻¹' V = U := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    rw [this]; exact hU.isOpen
  · have : (fun x : X ↦ if x ∈ U then (1 : ℝ) else 0) ⁻¹' V = Uᶜ := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    rw [this]; exact hU.isClosed.isOpen_compl
  · have : (fun x : X ↦ if x ∈ U then (1 : ℝ) else 0) ⁻¹' V = ∅ := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
    rw [this]; exact isOpen_empty

/-- Every realized Dirac measure `dirac L Set.univ α a` at a tuple `a : α → M` with coordinates in
`A` is generically stable over `A`. -/
theorem KeislerMeasure.isGenericallyStableOver_dirac_of_mem {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {A : Set M} {α : Type u₁}
    {a : α → M} (ha : ∀ i, a i ∈ A) :
    KeislerMeasure.IsGenericallyStableOver
      (FirstOrder.Language.KeislerMeasure.dirac L (Set.univ : Set M) α a) A := by
  have hfs : KeislerMeasure.IsFinitelySatisfiableIn
      (FirstOrder.Language.KeislerMeasure.dirac L (Set.univ : Set M) α a) A := by
    intro D hD
    by_contra hno
    have haD : a ∉ D := fun hmem ↦ hno ⟨a, ha, hmem⟩
    rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_notMem a haD] at hD
    exact lt_irrefl 0 hD
  refine ⟨⟨hfs.isInvariantOver, fun d φ ↦ ?_⟩, hfs⟩
  let ψ : L[[A]].Formula (Fin d) :=
    ((L.lhomWithConstants A).onFormula φ).subst
      (Sum.elim (fun i ↦ (L.con (⟨a i, ha i⟩ : ↥A)).term) Term.var)
  let Dψ : L.DefinableSet A (Fin d) := DefinableSet.ofFormula ψ
  classical
  let F : (L[[A]].completeTheory M).CompleteType (Fin d) → ℝ :=
    fun q ↦ if q ∈ DefinableSet.typeSet Dψ then 1 else 0
  have hFcont : Continuous F := continuous_clopen_indicator (DefinableSet.isClopen_typeSet Dψ)
  refine ⟨F, hFcont, fun b ↦ ?_⟩
  have hψb : ψ.Realize b ↔ φ.Realize (Sum.elim a b) := by
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
    refine Eq.to_iff (congrArg φ.Realize ?_)
    ext (_ | _) <;> simp
  have hmem : (L[[A]].completeTheory M).typeOf b ∈ DefinableSet.typeSet Dψ ↔
      a ∈ DefinableSet.ofFiber φ b := by
    change DefinableSet.memCompleteType Dψ ((L[[A]].completeTheory M).typeOf b) ↔ _
    rw [DefinableSet.memCompleteType_typeOf]
    exact hψb
  by_cases haF : a ∈ DefinableSet.ofFiber φ b
  · rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem a haF]
    dsimp only [F]; split_ifs with h
    · rfl
    · exact absurd (hmem.mpr haF) h
  · rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_notMem a haF]
    dsimp only [F]; split_ifs with h
    · exact absurd (hmem.mp h) haF
    · rfl

/-- Base case under standard Lean axioms on the distal structure `(ℚ, ≤)`: the Dirac measure at `0`
is both generically stable and smooth over the elementary submodel `⊤`. -/
theorem KeislerMeasure.distalSmooth_baseCase_rat :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    let μ := FirstOrder.Language.KeislerMeasure.dirac
      Language.order (Set.univ : Set ℚ) Unit (fun _ ↦ 0)
    Language.order.IsDistalIn ℚ ∧
      KeislerMeasure.IsGenericallyStableOver μ
        ((⊤ : Language.order.ElementarySubstructure ℚ) : Set ℚ) ∧
      KeislerMeasure.IsSmoothOver μ
        ((⊤ : Language.order.ElementarySubstructure ℚ) : Set ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  refine ⟨isDistalIn_order_rat, ?_, ?_⟩
  · exact KeislerMeasure.isGenericallyStableOver_dirac_of_mem (A := Set.univ)
      fun _ ↦ Set.mem_univ _
  · exact KeislerMeasure.isSmoothOver_dirac_of_mem (A := Set.univ) fun _ ↦ Set.mem_univ _

section PureSetSharpness

/-- Any permutation of `M` is an automorphism of `M` in `Language.empty`. -/
private def emptyAut {M : Type w} [Language.empty.Structure M] (e : _root_.Equiv.Perm M) :
    M ≃[Language.empty] M where
  toEquiv := e
  map_fun' := fun f ↦ f.elim
  map_rel' := fun r ↦ r.elim

@[simp]
private theorem emptyAut_apply {M : Type w} [Language.empty.Structure M] (e : _root_.Equiv.Perm M)
    (x : M) : emptyAut e x = e x := rfl

private theorem empty_formula_exists_support {M : Type w} [Language.empty.Structure M]
    [DecidableEq M] {A : Set M} {α : Type u₁} (ψ : Language.empty[[A]].Formula α) :
    ∃ S : Finset M, (↑S : Set M) ⊆ A ∧
      ∀ (x y : M), x ∉ S → y ∉ S → ∀ v : α → M,
        ψ.Realize (_root_.Equiv.swap x y ∘ v) ↔ ψ.Realize v := by
  classical
  let ψ₀ : Language.empty.Formula (A ⊕ α) := BoundedFormula.constantsVarsEquiv ψ
  let SA : Finset A := ψ₀.freeVarFinset.toLeft
  let S : Finset M := SA.image Subtype.val
  refine ⟨S, ?_, fun x y hx hy v ↦ ?_⟩
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
    exact a.2
  · let σ : M ≃[Language.empty] M := emptyAut (_root_.Equiv.swap x y)
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    change ψ₀.Realize (Sum.elim Subtype.val (_root_.Equiv.swap x y ∘ v)) ↔
      ψ₀.Realize (Sum.elim Subtype.val v)
    have hσ : ψ₀.Realize (σ ∘ Sum.elim Subtype.val v) ↔ ψ₀.Realize (Sum.elim Subtype.val v) :=
      StrongHomClass.realize_formula σ ψ₀
    refine Iff.trans ?_ hσ
    have hcongr : ∀ z ∈ ψ₀.freeVarFinset,
        Sum.elim Subtype.val (_root_.Equiv.swap x y ∘ v) z =
          (σ ∘ Sum.elim Subtype.val v) z := by
      intro z hz
      rcases z with a | i
      · have haS : (a : M) ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_toLeft.mpr hz, rfl⟩
        have hax : (a : M) ≠ x := fun h ↦ hx (h ▸ haS)
        have hay : (a : M) ≠ y := fun h ↦ hy (h ▸ haS)
        change (a : M) = _root_.Equiv.swap x y (a : M)
        exact (_root_.Equiv.swap_apply_of_ne_of_ne hax hay).symm
      · rfl
    have hrf := BoundedFormula.realize_restrictFreeVar (L := Language.empty) (φ := ψ₀)
      (f := Subtype.val) (v := Sum.elim Subtype.val (_root_.Equiv.swap x y ∘ v))
      (xs := default) (v' := σ ∘ Sum.elim Subtype.val v) (fun z ↦ hcongr z.1 z.2)
    have hrf2 := BoundedFormula.realize_restrictFreeVar (L := Language.empty) (φ := ψ₀)
      (f := Subtype.val) (v := Sum.elim Subtype.val (_root_.Equiv.swap x y ∘ v))
      (xs := default) (v' := Sum.elim Subtype.val (_root_.Equiv.swap x y ∘ v)) (fun _ ↦ rfl)
    exact hrf2.symm.trans hrf

private theorem empty_definableSet_finite_or_cofinite {M : Type w} [Language.empty.Structure M]
    {A : Set M} (D : Language.empty.DefinableSet A Unit) :
    ∃ S : Finset M, (↑S : Set M) ⊆ A ∧
      ((∀ x : M, (fun _ ↦ x) ∈ D → x ∈ S) ∨ (∀ x : M, x ∉ S → (fun _ ↦ x) ∈ D)) := by
  classical
  rcases D.2 with ⟨ψ, hψ⟩
  obtain ⟨S, hSA, hswap⟩ := empty_formula_exists_support ψ
  refine ⟨S, hSA, ?_⟩
  by_cases hex : ∃ x : M, x ∉ S ∧ (fun _ ↦ x) ∈ D
  · right
    rcases hex with ⟨x₀, hx₀S, hx₀D⟩
    intro x hxS
    have h1 : ψ.Realize (fun _ ↦ x₀) := by
      change (fun _ ↦ x₀) ∈ D.1 at hx₀D
      rw [hψ] at hx₀D
      exact hx₀D
    have h2 : ψ.Realize (fun _ ↦ x) := by
      have heq : (_root_.Equiv.swap x₀ x ∘ fun _ : Unit ↦ x₀) = fun _ : Unit ↦ x := by
        ext; simp
      exact (heq ▸ (hswap x₀ x hx₀S hxS (fun _ ↦ x₀))).mpr h1
    change (fun _ ↦ x) ∈ D.1
    rw [hψ]
    exact h2
  · left
    push Not at hex
    intro x hxD
    by_contra hxS
    exact hex x hxS hxD

/-- Any `M : Type w` equipped with `Language.empty` is `κ`-saturated whenever `κ ≤ #M`. -/
theorem isTypeSaturated_empty_of_le_mk (M : Type w) [Language.empty.Structure M]
    {κ : Cardinal.{w}} (hκ : κ ≤ #M) : Language.empty.IsTypeSaturated M κ := by
  classical
  intro A hA Φ hfin
  have hlt : #A < #M := hA.trans_le hκ
  have hex_out : ∃ b₀ : M, b₀ ∉ A := by
    by_contra hno
    push Not at hno
    have hsub : (Set.univ : Set M) ⊆ A := fun x _ ↦ hno x
    have hle : #M ≤ #A := by
      simpa only [Cardinal.mk_univ] using Cardinal.mk_le_mk_of_subset hsub
    exact not_lt_of_ge hle hlt
  obtain ⟨b₀, hb₀A⟩ := hex_out
  by_cases hall : ∀ ψ ∈ Φ, ψ.Realize (fun _ ↦ b₀)
  · exact ⟨b₀, hall⟩
  · push Not at hall
    obtain ⟨ψ₀, hψ₀Φ, hψ₀nb₀⟩ := hall
    obtain ⟨S₀, hS₀A, hswap₀⟩ := empty_formula_exists_support ψ₀
    have hb₀S₀ : b₀ ∉ S₀ := fun h ↦ hb₀A (hS₀A h)
    have hψ₀_only_S₀ : ∀ d : M, ψ₀.Realize (fun _ ↦ d) → d ∈ S₀ := by
      intro d hd
      by_contra hdS₀
      have heq : (_root_.Equiv.swap d b₀ ∘ fun _ : Unit ↦ d) = fun _ : Unit ↦ b₀ := by
        ext; simp
      exact hψ₀nb₀ ((heq ▸ (hswap₀ d b₀ hdS₀ hb₀S₀ (fun _ ↦ d))).mpr hd)
    by_contra hno
    push Not at hno
    let bad : M → Language.empty[[A]].Formula Unit := fun d ↦ (hno d).choose
    have hbad_mem : ∀ d : M, bad d ∈ Φ := fun d ↦ (hno d).choose_spec.1
    have hbad_not : ∀ d : M, ¬ (bad d).Realize (fun _ ↦ d) := fun d ↦ (hno d).choose_spec.2
    let Δ : Finset (Language.empty[[A]].Formula Unit) := insert ψ₀ (S₀.image bad)
    have hΔsub : (Δ : Set _) ⊆ Φ := by
      intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl | hmem
      · exact hψ₀Φ
      · rcases Finset.mem_image.mp hmem with ⟨d, _, rfl⟩
        exact hbad_mem d
    obtain ⟨d, hd⟩ := hfin Δ hΔsub
    have hdS₀ : d ∈ S₀ := hψ₀_only_S₀ d (hd ψ₀ (Finset.mem_insert_self _ _))
    exact hbad_not d (hd (bad d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bad hdS₀)))

/-- Every infinite subset `N₀ : Set M` forms an elementary substructure of `(M, Language.empty)`. -/
def emptyElementarySubstructureOfInfinite {M : Type w} [Language.empty.Structure M]
    (N₀ : Set M) (hN₀ : N₀.Infinite) : Language.empty.ElementarySubstructure M :=
  let S : Language.empty.Substructure M :=
    { carrier := N₀
      fun_mem := fun f ↦ f.elim }
  { toSubstructure := S
    isElementary' := S.isElementary_of_exists fun n φ x a ha ↦ by
      classical
      by_cases haN : a ∈ N₀
      · exact ⟨⟨a, haN⟩, ha⟩
      · have hfin : (Set.range (Subtype.val ∘ x)).Finite := Set.finite_range _
        obtain ⟨b, hbN, hbr⟩ := (hN₀.sdiff hfin).nonempty
        refine ⟨⟨b, hbN⟩, ?_⟩
        let σ : M ≃[Language.empty] M := emptyAut (_root_.Equiv.swap a b)
        have hσ := (StrongHomClass.realize_boundedFormula σ φ
          (v := default) (xs := Fin.snoc (Subtype.val ∘ x) a)).mpr ha
        have hsnoc : σ ∘ Fin.snoc (Subtype.val ∘ x) a =
            Fin.snoc (Subtype.val ∘ x) b := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [σ]
          · simp only [Function.comp_apply, Fin.snoc_castSucc, σ, emptyAut_apply]
            have hne1 : (x i : M) ≠ a := fun h ↦ haN (h ▸ (x i).2)
            have hne2 : (x i : M) ≠ b := fun h ↦ hbr ⟨i, h⟩
            exact _root_.Equiv.swap_apply_of_ne_of_ne hne1 hne2
        have helim : σ ∘ (default : Empty → M) = default := funext fun e ↦ Empty.elim e
        rw [helim, hsnoc] at hσ
        exact hσ }

/-- Carrier of `emptyElementarySubstructureOfInfinite`. -/
@[simp]
theorem coe_emptyElementarySubstructureOfInfinite {M : Type w} [Language.empty.Structure M]
    (N₀ : Set M) (hN₀ : N₀.Infinite) :
    ((emptyElementarySubstructureOfInfinite N₀ hN₀ :
      Language.empty.ElementarySubstructure M) : Set M) = N₀ := by
  rfl

/-- The global cofinite `0-1` Keisler measure on an infinite pure set `(M, Language.empty)`:
assigns `0` to finite definable subsets and `1` to cofinite definable subsets. -/
noncomputable def cofiniteKeislerMeasure (M : Type w) [Language.empty.Structure M] [Infinite M] :
    Language.empty.KeislerMeasure (Set.univ : Set M) Unit := by
  classical
  have hfin_iff : ∀ D : Language.empty.DefinableSet (Set.univ : Set M) Unit,
      (D : Set (Unit → M)).Finite ∨ (Dᶜ : Set (Unit → M)).Finite := fun D ↦ by
    obtain ⟨S, -, hfin | hcof⟩ := empty_definableSet_finite_or_cofinite D
    · left
      refine (S.finite_toSet.image (fun x (_ : Unit) ↦ x)).subset ?_
      intro f hf
      have hf' : (fun _ : Unit ↦ f ()) ∈ D := by
        have hfeq : (fun _ : Unit ↦ f ()) = f := funext fun ⟨⟩ ↦ rfl
        rwa [hfeq]
      exact ⟨f (), hfin (f ()) hf', funext fun ⟨⟩ ↦ rfl⟩
    · right
      refine (S.finite_toSet.image (fun x (_ : Unit) ↦ x)).subset ?_
      intro f hf
      refine ⟨f (), ?_, funext fun ⟨⟩ ↦ rfl⟩
      by_contra hfS
      have hfeq : (fun _ : Unit ↦ f ()) = f := funext fun ⟨⟩ ↦ rfl
      exact hf (hfeq ▸ hcof (f ()) hfS)
  refine
    { toFun := fun D ↦ if (D : Set (Unit → M)).Finite then 0 else 1
      nonneg' := fun D ↦ by split_ifs <;> norm_num
      map_bot' := by simp
      map_top' := by simp [Set.infinite_univ]
      map_sup_disjoint' := fun D₁ D₂ hdisj ↦ by
        by_cases h1 : (D₁ : Set (Unit → M)).Finite <;>
          by_cases h2 : (D₂ : Set (Unit → M)).Finite
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · exfalso
          have hc1 : (D₁ᶜ : Set (Unit → M)).Finite := (hfin_iff D₁).resolve_left h1
          have hsub : (D₂ : Set (Unit → M)) ⊆ (D₁ᶜ : Set (Unit → M)) := by
            intro f hf2 hf1
            have : f ∈ (D₁ ⊓ D₂ : Language.empty.DefinableSet (Set.univ : Set M) Unit) :=
              ⟨hf1, hf2⟩
            rw [hdisj.eq_bot] at this
            exact this
          exact h2 (hc1.subset hsub) }

/-- Evaluation of `cofiniteKeislerMeasure`. -/
@[simp]
theorem cofiniteKeislerMeasure_apply {M : Type w} [Language.empty.Structure M] [Infinite M]
    (D : Language.empty.DefinableSet (Set.univ : Set M) Unit) :
    let := Classical.propDecidable
    cofiniteKeislerMeasure M D = if (D : Set (Unit → M)).Finite then 0 else 1 := by
  classical
  dsimp only [cofiniteKeislerMeasure]
  rfl

/-- Hypothesis-sharpness counterexample under standard Lean axioms for Simon's distal smoothness
theorem: dropping `L.IsDistalIn M` allows a generically stable global Keisler measure over a small
elementary submodel `N ≺ M` inside a `κ`-saturated structure (`ℵ₀ < κ`, `#N < κ`) that is **not**
smooth over `N`. Concretely, on `(ℝ, Language.empty)` with `κ = ℵ₁` and `N = ℕ ≺ ℝ`, the cofinite
`0-1` measure `cofiniteKeislerMeasure ℝ` is generically stable over `ℕ` yet not smooth over `ℕ`. -/
theorem KeislerMeasure.distalSmooth_sharpness_not_isDistalIn :
    let _ : Language.empty.Structure ℝ := Language.emptyStructure
    ∃ (κ : Cardinal.{0}) (N : Language.empty.ElementarySubstructure ℝ)
      (μ : Language.empty.KeislerMeasure (Set.univ : Set ℝ) Unit),
      ℵ₀ < κ ∧ Language.empty.IsTypeSaturated ℝ κ ∧ ¬ Language.empty.IsDistalIn ℝ ∧
        #(N : Set ℝ) < κ ∧ KeislerMeasure.IsGenericallyStableOver μ (N : Set ℝ) ∧
        ¬ KeislerMeasure.IsSmoothOver μ (N : Set ℝ) := by
  let _ : Language.empty.Structure ℝ := Language.emptyStructure
  let N₀ : Set ℝ := Set.range ((↑) : ℕ → ℝ)
  have hN₀_inf : N₀.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  let N : Language.empty.ElementarySubstructure ℝ :=
    emptyElementarySubstructureOfInfinite N₀ hN₀_inf
  let κ : Cardinal.{0} := Cardinal.aleph 1
  let μ : Language.empty.KeislerMeasure (Set.univ : Set ℝ) Unit := cofiniteKeislerMeasure ℝ
  have hκ_gt : ℵ₀ < κ := by
    simp [κ]
  have hκ_le : κ ≤ #ℝ := by
    rw [Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  have hN_lt : #(N : Set ℝ) < κ := by
    have hmkN : #(N : Set ℝ) = ℵ₀ := by
      rw [coe_emptyElementarySubstructureOfInfinite]
      exact (Cardinal.mk_range_eq Nat.cast Nat.cast_injective).trans Cardinal.mk_nat
    rwa [hmkN]
  have hfs : KeislerMeasure.IsFinitelySatisfiableIn μ (N : Set ℝ) := by
    intro D hD
    have hinf : ¬ (D : Set (Unit → ℝ)).Finite := by
      intro hfin
      have : μ D = 0 := by simp [μ, hfin]
      linarith
    obtain ⟨S, -, hSfin | hScof⟩ := empty_definableSet_finite_or_cofinite D
    · exfalso
      apply hinf
      refine (S.finite_toSet.image (fun x (_ : Unit) ↦ x)).subset ?_
      intro f hf
      have hf' : (fun _ : Unit ↦ f ()) ∈ D := by
        have hfeq : (fun _ : Unit ↦ f ()) = f := funext fun ⟨⟩ ↦ rfl
        rwa [hfeq]
      exact ⟨f (), hSfin (f ()) hf', funext fun ⟨⟩ ↦ rfl⟩
    · obtain ⟨x, hxN, hxS⟩ := (hN₀_inf.sdiff S.finite_toSet).nonempty
      exact ⟨fun _ ↦ x, fun _ ↦ hxN, hScof x hxS⟩
  have hdef : KeislerMeasure.IsDefinableOver μ (N : Set ℝ) := by
    refine ⟨hfs.isInvariantOver, fun d φ ↦ ?_⟩
    classical
    let body : Language.empty.Formula (Fin d ⊕ Unit) :=
      (Formula.iInf fun j : Fin d ↦ ∼((Term.var (Sum.inr ())).equal (Term.var (Sum.inl j)))) ⊓
        φ.relabel (_root_.Equiv.sumComm Unit (Fin d))
    let θ : Language.empty.Formula (Fin d) := body.iExs Unit
    have hθ_iff : ∀ b : Fin d → ℝ,
        θ.Realize b ↔ ¬ ((DefinableSet.ofFiber φ b : Set (Unit → ℝ))).Finite := by
      intro b
      dsimp only [θ]
      rw [Formula.realize_iExs]
      simp only [body, Formula.realize_inf, Formula.realize_iInf,
        Formula.realize_not, Formula.realize_relabel]
      constructor
      · rintro ⟨a, hne, hreal⟩
        have hne' : ∀ j : Fin d, a () ≠ b j := fun j ↦ by
          have hj := hne j
          simpa [Term.equal, Formula.Realize] using hj
        have ha_real : φ.Realize (Sum.elim a b) := by
          have hcomp : Sum.elim b a ∘ _root_.Equiv.sumComm Unit (Fin d) = Sum.elim a b := by
            ext (_ | _) <;> rfl
          rwa [hcomp] at hreal
        have hforall : ∀ x : ℝ, x ∉ Set.range b →
            (fun _ : Unit ↦ x) ∈ DefinableSet.ofFiber φ b := by
          intro x hx
          let σ : ℝ ≃[Language.empty] ℝ := emptyAut (_root_.Equiv.swap (a ()) x)
          have hσ := (StrongHomClass.realize_formula σ φ (v := Sum.elim a b)).mpr ha_real
          have hcomp : σ ∘ Sum.elim a b = Sum.elim (fun _ : Unit ↦ x) b := by
            ext (u | j)
            · simp [σ]
            · simp only [Function.comp_apply, Sum.elim_inr, σ, emptyAut_apply]
              have h1 : b j ≠ a () := Ne.symm (hne' j)
              have h2 : b j ≠ x := fun h ↦ hx ⟨j, h⟩
              exact _root_.Equiv.swap_apply_of_ne_of_ne h1 h2
          rw [hcomp] at hσ
          exact hσ
        intro hfin
        have huniv : ((Set.range b)ᶜ : Set ℝ).Infinite := by
          rw [Set.compl_eq_univ_sdiff]
          exact Set.infinite_univ.sdiff (Set.finite_range b)
        have hsub : ((fun x (_ : Unit) ↦ x) '' (Set.range b)ᶜ) ⊆
            (DefinableSet.ofFiber φ b : Set (Unit → ℝ)) := by
          rintro _ ⟨x, hx, rfl⟩
          exact hforall x hx
        have hinj : Function.Injective (fun (x : ℝ) (_ : Unit) ↦ x) := fun x y h ↦
          congrFun h ()
        exact (huniv.image hinj.injOn) (hfin.subset hsub)
      · intro hinf
        have hex : ∃ x : ℝ, x ∉ Set.range b ∧ (fun _ : Unit ↦ x) ∈ DefinableSet.ofFiber φ b := by
          by_contra hno
          push Not at hno
          apply hinf
          refine ((Set.finite_range b).image (fun x (_ : Unit) ↦ x)).subset ?_
          intro f hf
          refine ⟨f (), ?_, funext fun ⟨⟩ ↦ rfl⟩
          by_contra hfr
          have hfeq : (fun _ : Unit ↦ f ()) = f := funext fun ⟨⟩ ↦ rfl
          exact hno (f ()) hfr (hfeq.symm ▸ hf)
        obtain ⟨x, hx, hreal⟩ := hex
        refine ⟨fun _ ↦ x, fun j ↦ ?_, ?_⟩
        · have hne : x ≠ b j := fun hxj ↦ hx ⟨j, hxj.symm⟩
          simpa [Term.equal, Formula.Realize] using hne
        · have hcomp : Sum.elim b (fun _ : Unit ↦ x) ∘ _root_.Equiv.sumComm Unit (Fin d) =
              Sum.elim (fun _ : Unit ↦ x) b := by ext (_ | _) <;> rfl
          rw [hcomp]
          exact hreal
    let Dθ : Language.empty.DefinableSet (N : Set ℝ) (Fin d) :=
      DefinableSet.ofFormula ((Language.empty.lhomWithConstants (N : Set ℝ)).onFormula θ)
    let F : (Language.empty[[(N : Set ℝ)]].completeTheory ℝ).CompleteType (Fin d) → ℝ :=
      fun q ↦ if q ∈ DefinableSet.typeSet Dθ then 1 else 0
    have hFcont : Continuous F := continuous_clopen_indicator (DefinableSet.isClopen_typeSet Dθ)
    refine ⟨F, hFcont, fun b ↦ ?_⟩
    have hmem : (Language.empty[[(N : Set ℝ)]].completeTheory ℝ).typeOf b ∈
        DefinableSet.typeSet Dθ ↔ ¬ (DefinableSet.ofFiber φ b : Set (Unit → ℝ)).Finite := by
      change DefinableSet.memCompleteType Dθ
        ((Language.empty[[(N : Set ℝ)]].completeTheory ℝ).typeOf b) ↔ _
      rw [DefinableSet.memCompleteType_typeOf]
      change ((Language.empty.lhomWithConstants (N : Set ℝ)).onFormula θ).Realize b ↔ _
      rw [LHom.realize_onFormula]
      exact hθ_iff b
    by_cases hfin : (DefinableSet.ofFiber φ b : Set (Unit → ℝ)).Finite
    · have hnmem : (Language.empty[[(N : Set ℝ)]].completeTheory ℝ).typeOf b ∉
          DefinableSet.typeSet Dθ := fun h ↦ hmem.mp h hfin
      have hμ0 : μ (DefinableSet.ofFiber φ b) = 0 := by simp [μ, hfin]
      rw [hμ0]
      dsimp only [F]; split_ifs with h
      · exact absurd h hnmem
      · rfl
    · have hmem' : (Language.empty[[(N : Set ℝ)]].completeTheory ℝ).typeOf b ∈
          DefinableSet.typeSet Dθ := hmem.mpr hfin
      have hμ1 : μ (DefinableSet.ofFiber φ b) = 1 := by simp [μ, hfin]
      rw [hμ1]
      dsimp only [F]; split_ifs with h
      · rfl
      · exact absurd hmem' h
  have hnsmooth : ¬ KeislerMeasure.IsSmoothOver μ (N : Set ℝ) := by
    intro hsmooth
    let b₀ : ℝ := (1 / 2 : ℝ)
    have hb₀N : b₀ ∉ (N : Set ℝ) := by
      rintro ⟨n, hn⟩
      dsimp only [b₀] at hn
      have h2 : (2 * n : ℕ) = 1 := by
        have : ((2 * n : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_injective this
      omega
    let ν : Language.empty.KeislerMeasure (Set.univ : Set ℝ) Unit :=
      FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℝ) Unit (fun _ ↦ b₀)
    have hres : KeislerMeasure.restrict (Set.subset_univ (N : Set ℝ)) ν =
        KeislerMeasure.restrict (Set.subset_univ (N : Set ℝ)) μ := by
      ext D
      rw [KeislerMeasure.restrict_apply, KeislerMeasure.restrict_apply]
      obtain ⟨S, hSN, hfin | hcof⟩ := empty_definableSet_finite_or_cofinite D
      · have hb₀S : b₀ ∉ S := fun h ↦ hb₀N (hSN h)
        have hb₀D : (fun _ : Unit ↦ b₀) ∉ DefinableSet.mono (Set.subset_univ (N : Set ℝ)) D :=
          fun h ↦ hb₀S (hfin b₀ h)
        have hDfin : ((DefinableSet.mono (Set.subset_univ (N : Set ℝ)) D :
            Language.empty.DefinableSet (Set.univ : Set ℝ) Unit) : Set (Unit → ℝ)).Finite := by
          refine (S.finite_toSet.image (fun x (_ : Unit) ↦ x)).subset ?_
          intro f hf
          have hfeq : (fun _ : Unit ↦ f ()) = f := funext fun ⟨⟩ ↦ rfl
          exact ⟨f (), hfin (f ()) (hfeq.symm ▸ hf), hfeq⟩
        rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_notMem _ hb₀D]
        simp [μ, hDfin]
      · have hb₀S : b₀ ∉ S := fun h ↦ hb₀N (hSN h)
        have hb₀D : (fun _ : Unit ↦ b₀) ∈ DefinableSet.mono (Set.subset_univ (N : Set ℝ)) D :=
          hcof b₀ hb₀S
        have hDinf : ¬ ((DefinableSet.mono (Set.subset_univ (N : Set ℝ)) D :
            Language.empty.DefinableSet (Set.univ : Set ℝ) Unit) : Set (Unit → ℝ)).Finite := by
          intro hfin
          have huniv : ((S : Set ℝ)ᶜ).Infinite := by
            rw [Set.compl_eq_univ_sdiff]
            exact Set.infinite_univ.sdiff S.finite_toSet
          have hsub : ((fun x (_ : Unit) ↦ x) '' (S : Set ℝ)ᶜ) ⊆
              ((DefinableSet.mono (Set.subset_univ (N : Set ℝ)) D :
                Language.empty.DefinableSet (Set.univ : Set ℝ) Unit) : Set (Unit → ℝ)) := by
            rintro _ ⟨x, hx, rfl⟩
            exact hcof x hx
          have hinj : Function.Injective (fun (x : ℝ) (_ : Unit) ↦ x) := fun x y h ↦
            congrFun h ()
          exact (huniv.image hinj.injOn) (hfin.subset hsub)
        rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem _ hb₀D]
        simp [μ, hDinf]
    have heq : ν = μ := hsmooth ν hres
    let D₀ : Language.empty.DefinableSet (Set.univ : Set ℝ) Unit :=
      ⟨{f : Unit → ℝ | f = fun _ ↦ b₀},
        ⟨(Term.var ()).equal (Language.empty.con (⟨b₀, Set.mem_univ b₀⟩ : (Set.univ : Set ℝ))).term,
          by ext f; simp [funext_iff, Unique.forall_iff]⟩⟩
    have hD₀fin : (D₀ : Set (Unit → ℝ)).Finite := Set.finite_singleton (fun _ : Unit ↦ b₀)
    have hval := congrArg (fun η : Language.empty.KeislerMeasure (Set.univ : Set ℝ) Unit ↦ η D₀) heq
    have hν1 : ν D₀ = 1 := FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem _ rfl
    have hμ0 : μ D₀ = 0 := by simp [μ, hD₀fin]
    linarith
  exact ⟨κ, N, μ, hκ_gt, isTypeSaturated_empty_of_le_mk ℝ hκ_le,
    not_isDistalIn_empty_of_infinite ℝ, hN_lt, ⟨hdef, hfs⟩, hnsmooth⟩

end PureSetSharpness

end BaseCasesAndSharpness

/-! ### 3. Simon's Distal Smoothness Theorem and Reduct Corollaries -/

namespace KeislerMeasure

/-- The finite number of constants from `A` occurring freely in an `L[[A]]`-formula `η`. -/
private noncomputable def extractConstantsCard {L : Language.{u, v}} {A : Type*} {α : Type u₁}
    [DecidableEq A] [DecidableEq α] (η : L[[A]].Formula α) : ℕ :=
  (BoundedFormula.constantsVarsEquiv η).freeVarFinset.toLeft.card

/-- Tuple of constants from `A` occurring freely in `η`. -/
private noncomputable def extractConstantsIdx {L : Language.{u, v}} {A : Type*} {α : Type u₁}
    [DecidableEq A] [DecidableEq α] (η : L[[A]].Formula α) : Fin (extractConstantsCard η) → A :=
  fun j ↦ ((BoundedFormula.constantsVarsEquiv η).freeVarFinset.toLeft.equivFin.symm j).1

/-- Pure `L`-formula obtained from `η : L[[A]].Formula α` by replacing its finitely many free
constants from `A` with extra variables `Fin (extractConstantsCard η)`. -/
private noncomputable def extractConstantsFormula {L : Language.{u, v}} {A : Type*} {α : Type u₁}
    [DecidableEq A] [DecidableEq α] (η : L[[A]].Formula α) :
    L.Formula (α ⊕ Fin (extractConstantsCard η)) :=
  let η₁ := BoundedFormula.constantsVarsEquiv η
  let eS := η₁.freeVarFinset.toLeft.equivFin
  η₁.restrictFreeVar fun z ↦
    match z with
    | ⟨Sum.inl a, ha⟩ => Sum.inr (eS ⟨a, Finset.mem_toLeft.mpr ha⟩)
    | ⟨Sum.inr i, _⟩ => Sum.inl i

/-- Realization of `extractConstantsFormula η` agrees with `η` uniformly across all `L`-structures
`N` and constant interpretations `g : A → N`. -/
private theorem realize_extractConstantsFormula {L : Language.{u, v}} {A : Type*} {α : Type u₁}
    [DecidableEq A] [DecidableEq α] (η : L[[A]].Formula α) {N : Type*} [L.Structure N]
    (g : A → N) (x : α → N) :
    let _ : (constantsOn A).Structure N := constantsOn.structure g
    let _ : L[[A]].Structure N := L.withConstantsStructure A
    (extractConstantsFormula η).Realize (Sum.elim x (g ∘ extractConstantsIdx η)) ↔ η.Realize x := by
  dsimp only
  let _ : (constantsOn A).Structure N := constantsOn.structure g
  let _ : L[[A]].Structure N := L.withConstantsStructure A
  let η₁ : L.Formula (A ⊕ α) := BoundedFormula.constantsVarsEquiv η
  let eS := η₁.freeVarFinset.toLeft.equivFin
  let f : ↥η₁.freeVarFinset → α ⊕ Fin (extractConstantsCard η) := fun z ↦
    match z with
    | ⟨Sum.inl a, ha⟩ => Sum.inr (eS ⟨a, Finset.mem_toLeft.mpr ha⟩)
    | ⟨Sum.inr i, _⟩ => Sum.inl i
  have h1 : (extractConstantsFormula η).Realize (Sum.elim x (g ∘ extractConstantsIdx η)) ↔
      η₁.Realize (Sum.elim g x) :=
    BoundedFormula.realize_restrictFreeVar (f := f) (v := Sum.elim x (g ∘ extractConstantsIdx η))
      (xs := default) (v' := Sum.elim g x) fun z ↦ by
        rcases z with ⟨a | i, hz⟩
        · change g (extractConstantsIdx η (eS ⟨a, Finset.mem_toLeft.mpr hz⟩)) = g a
          simp [extractConstantsIdx, eS, η₁]
        · rfl
  have h2 : η.Realize x ↔ η₁.Realize (Sum.elim g x) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    refine Eq.to_iff (congrArg (Formula.Realize η₁) ?_)
    ext (a | i)
    · rfl
    · rfl
  exact h1.trans h2.symm

/-- Realization of `L[[A]]`-formulas is preserved along an `L`-elementary embedding `e : M ↪ₑ[L] M'`
when constants from `A` are interpreted in `M'` via `e ∘ Subtype.val`. -/
private theorem realize_withConstants_along_emb {L : Language.{u, v}} {M : Type w} {M' : Type*}
    [L.Structure M] [L.Structure M'] (e : M ↪ₑ[L] M') (A : Set M) {β : Type*}
    (γ : L[[A]].Formula β) (x : β → M) :
    let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e a.1)
    let _ : L[[A]].Structure M' := L.withConstantsStructure A
    γ.Realize (e ∘ x) ↔ γ.Realize x := by
  dsimp only
  let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e a.1)
  let _ : L[[A]].Structure M' := L.withConstantsStructure A
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  change Formula.Realize (BoundedFormula.constantsVarsEquiv γ)
      (Sum.elim (fun a : A ↦ e a.1) (e ∘ x)) ↔
    Formula.Realize (BoundedFormula.constantsVarsEquiv γ)
      (Sum.elim (fun a : A ↦ a.1) x)
  have hsum : Sum.elim (fun a : A ↦ e a.1) (e ∘ x) = e ∘ Sum.elim (fun a : A ↦ a.1) x := by
    ext (_ | _) <;> rfl
  rw [hsum]
  exact e.map_formula (BoundedFormula.constantsVarsEquiv γ) _

/-- The complete `A`-type over `M` realized by a tuple `w' : β → M'` in an elementary extension
`e : M ↪ₑ[L] M'`. -/
private noncomputable def completeTypeAlongEmb {L : Language.{u, v}} {M : Type w} {M' : Type*}
    [L.Structure M] [L.Structure M'] [Nonempty M']
    (e : M ↪ₑ[L] M') (A : Set M) {β : Type*} (w' : β → M') :
    (L[[A]].completeTheory M).CompleteType β :=
  let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e a.1)
  let sA' : L[[A]].Structure M' := L.withConstantsStructure A
  { toTheory :=
      { σ | @Formula.Realize L[[A]] M' sA' β (Formula.equivSentence.symm σ) w' }
    subset' := by
      rintro σ ⟨τ, hτ, rfl⟩
      change @Formula.Realize L[[A]] M' sA' β
        (Formula.equivSentence.symm ((L[[A]].lhomWithConstants β).onSentence τ)) w'
      let instC : (constantsOn β).Structure M' := constantsOn.structure w'
      let instM : L[[A]][[β]].Structure M' :=
        @Language.withConstantsStructure L[[A]] M' sA' β instC
      have hexp : @LHom.IsExpansionOn L[[A]] L[[A]][[β]]
          (L[[A]].lhomWithConstants β) M' sA' instM :=
        @Language.withConstants_expansion L[[A]] M' sA' β instC
      rw [@Formula.realize_equivSentence_symm L[[A]] M' sA' β _ w',
        @LHom.realize_onSentence L[[A]] L[[A]][[β]] M' sA' instM
          (L[[A]].lhomWithConstants β) hexp τ]
      have hτM' := (realize_withConstants_along_emb e A τ (default : Empty → M)).mpr hτ
      have hempty : e ∘ (default : Empty → M) = default := funext fun x ↦ Empty.elim x
      rw [hempty] at hτM'
      exact hτM'
    isMaximal' := by
      let instC : (constantsOn β).Structure M' := constantsOn.structure w'
      let instM : L[[A]][[β]].Structure M' :=
        @Language.withConstantsStructure L[[A]] M' sA' β instC
      refine ⟨?_, fun σ ↦ ?_⟩
      · have hmod : @Theory.Model L[[A]][[β]] M' instM
            { σ | @Formula.Realize L[[A]] M' sA' β (Formula.equivSentence.symm σ) w' } :=
          ⟨fun σ hσ ↦ (@Formula.realize_equivSentence_symm L[[A]] M' sA' β σ w').mp hσ⟩
        exact @Theory.Model.isSatisfiable L[[A]][[β]] _ M' inferInstance instM hmod
      · by_cases h : @Formula.Realize L[[A]] M' sA' β (Formula.equivSentence.symm σ) w'
        · exact Or.inl h
        · refine Or.inr ?_
          change @Formula.Realize L[[A]] M' sA' β (Formula.equivSentence.symm (∼σ)) w'
          rw [@Formula.realize_equivSentence_symm L[[A]] M' sA' β (∼σ) w',
            @Sentence.realize_not L[[A]][[β]] M' instM,
            ← @Formula.realize_equivSentence_symm L[[A]] M' sA' β σ w']
          exact h }

private theorem formula_mem_completeTypeAlongEmb_iff {L : Language.{u, v}} {M : Type w} {M' : Type*}
    [L.Structure M] [L.Structure M'] [Nonempty M']
    (e : M ↪ₑ[L] M') (A : Set M) {β : Type*} (w' : β → M') (γ : L[[A]].Formula β) :
    let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e a.1)
    let _ : L[[A]].Structure M' := L.withConstantsStructure A
    Formula.equivSentence γ ∈ completeTypeAlongEmb e A w' ↔ γ.Realize w' := by
  let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e a.1)
  let sA' : L[[A]].Structure M' := L.withConstantsStructure A
  change @Formula.Realize L[[A]] M' sA' β
    (Formula.equivSentence.symm (Formula.equivSentence γ)) w' ↔ _
  simp only [_root_.Equiv.symm_apply_apply]

/-- Combined difference formula `φ(x, y) ∧ ¬ψ(x, z)` in `α ⊕ Fin (d + k)`. -/
private def diffFiberFormula {L : Language.{u, v}} {α : Type u₁} {d k : ℕ}
    (φ : L.Formula (α ⊕ Fin d)) (ψ : L.Formula (α ⊕ Fin k)) : L.Formula (α ⊕ Fin (d + k)) :=
  φ.relabel (Sum.map id (fun j ↦ finSumFinEquiv (Sum.inl j))) ⊓
    ∼(ψ.relabel (Sum.map id (fun j ↦ finSumFinEquiv (Sum.inr j))))

private theorem realize_diffFiberFormula {L : Language.{u, v}} {α : Type u₁} {d k : ℕ}
    (φ : L.Formula (α ⊕ Fin d)) (ψ : L.Formula (α ⊕ Fin k))
    {N : Type*} [L.Structure N] (x : α → N) (b₀ : Fin d → N) (c₀ : Fin k → N) :
    (diffFiberFormula φ ψ).Realize (Sum.elim x (Sum.elim b₀ c₀ ∘ finSumFinEquiv.symm)) ↔
      φ.Realize (Sum.elim x b₀) ∧ ¬ ψ.Realize (Sum.elim x c₀) := by
  simp only [diffFiberFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel]
  have hL : Sum.elim x (Sum.elim b₀ c₀ ∘ finSumFinEquiv.symm) ∘
      Sum.map id (fun j ↦ finSumFinEquiv (Sum.inl j)) = Sum.elim x b₀ := by
    ext (i | j)
    · rfl
    · simp
  have hR : Sum.elim x (Sum.elim b₀ c₀ ∘ finSumFinEquiv.symm) ∘
      Sum.map id (fun j ↦ finSumFinEquiv (Sum.inr j)) = Sum.elim x c₀ := by
    ext (i | j)
    · rfl
    · simp
  rw [hL, hR]

/-- Inner `A`-definable approximation of a global fiber formula under distality and generic
stability: for every `ε > 0`, there is an `A`-definable subset `E ≤ ofFiber φ b` with
`μ(ofFiber φ b) - μ(E) < ε`. -/
private theorem exists_inner_approx_over_of_isDistalIn_of_isGenericallyStableOver
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hM : L.IsTypeSaturated M κ)
    (hdist : L.IsDistalIn M) {A : Set M} (hA : #A < κ)
    {α : Type u₁} [Finite α] {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hgs : IsGenericallyStableOver μ A)
    {d : ℕ} (φ : L.Formula (α ⊕ Fin d)) (b : Fin d → M) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : L.DefinableSet A α,
      DefinableSet.mono (Set.subset_univ A) E ≤ DefinableSet.ofFiber φ b ∧
      μ (DefinableSet.ofFiber φ b) - μ (DefinableSet.mono (Set.subset_univ A) E) < ε := by
  classical
  -- Step 1: Pass to a sufficiently saturated L[P]-elementary extension (M, A) ≺ (M', N').
  let L1 : Language.{u, v} :=
    { Functions := fun _ ↦ PEmpty.{u + 1}
      Relations := fun n ↦ match n with | 1 => PUnit.{v + 1} | _ => PEmpty.{v + 1} }
  let LP : Language.{u, v} := L.sum L1
  let ιP : L →ᴸ LP := LHom.sumInl
  let s1 : L1.Structure M :=
    { funMap := fun f ↦ f.elim
      RelMap := fun {n} r x ↦ match n, r with
        | 1, PUnit.unit => x 0 ∈ A | 0, r => r.elim | _ + 2, r => r.elim }
  let sPM : LP.Structure M := @sumStructure L L1 M _ s1
  have hexpM : @LHom.IsExpansionOn L LP ιP M _ sPM := @LHom.sumInl_isExpansionOn L L1 M _ s1
  let φP : LP.Formula Unit := Relations.boundedFormula₁ (Sum.inr PUnit.unit) (Term.var (Sum.inl ()))
  have hφP_M : ∀ x : M, @Formula.Realize LP M sPM Unit φP (fun _ ↦ x) ↔ x ∈ A := fun _ ↦ Iff.rfl
  let κ₁ : Cardinal.{max u v w} := Order.succ (max ℵ₀ (Cardinal.lift.{max u v} #M))
  obtain ⟨M', sP, e₁, hM'⟩ := @exists_elementaryEmbedding_isLambdaSaturated LP M sPM κ₁
  let sL' : L.Structure M' := ιP.reduct M'
  have hexp' : ιP.IsExpansionOn M' := LHom.isExpansionOn_reduct ιP M'
  let e₁_L : M ↪ₑ[L] M' :=
    @ElementaryEmbedding.reduct L LP M M' _ sPM sL' sP ιP hexpM hexp' e₁
  have _ : Nonempty M' := e₁_L.nonempty_iff.mpr inferInstance
  -- Step 2: Obtain a Strong Honest Definition θ ∈ L[[N']](α) and extract its L-formula ψ(x; z).
  obtain ⟨θ, hθ_pos, hθ_imp⟩ :=
    @exists_strongHonestDef_of_isDistalIn L LP M _ sPM inferInstance ιP hexpM κ hκ hM hdist φP
      M' sP sL' hexp' e₁ hM' α _ d φ b
  let N' : Set M' := { x : M' | φP.Realize (fun _ ↦ x) }
  let k : ℕ := extractConstantsCard θ
  let ψ : L.Formula (α ⊕ Fin k) := extractConstantsFormula θ
  let c'Sub : Fin k → N' := extractConstantsIdx θ
  let c' : Fin k → M' := fun j ↦ (c'Sub j).1
  have hc'_mem : ∀ j : Fin k, φP.Realize (fun _ ↦ c' j) := fun j ↦ (c'Sub j).2
  have hψ_iff : ∀ x : α → M', ψ.Realize (Sum.elim x c') ↔ θ.Realize x := fun x ↦ by
    simpa [ψ, c', c'Sub, Function.comp_def] using
      realize_extractConstantsFormula θ (N := M') Subtype.val x
  -- Step 3: Form χ(x; y, z) := φ(x, y) ∧ ¬ψ(x, z) and evaluate the defining function F at (b', c').
  let χ : L.Formula (α ⊕ Fin (d + k)) := diffFiberFormula φ ψ
  let w' : Fin (d + k) → M' := Sum.elim (e₁ ∘ b) c' ∘ finSumFinEquiv.symm
  let q : (L[[A]].completeTheory M).CompleteType (Fin (d + k)) := completeTypeAlongEmb e₁_L A w'
  let F := hgs.1.fiberFunc (d + k) χ
  -- Step 4: Prove F q = 0 using κ-saturation of M and finite satisfiability of μ in A.
  have hFq_eq : F q = 0 := by
    obtain ⟨w₀, hw₀⟩ := exists_typeOf_eq_of_isTypeSaturated hκ.le hA hM q
    have hFq_val : F q = μ (DefinableSet.ofFiber χ w₀) := by
      rw [← hw₀, hgs.1.fiberFunc_typeOf]
    have hFq_nonneg : 0 ≤ F q := by rw [hFq_val]; exact μ.apply_nonneg _
    by_contra hne
    have hFq_pos : 0 < μ (DefinableSet.ofFiber χ w₀) := by
      rw [← hFq_val]; exact lt_of_le_of_ne hFq_nonneg (Ne.symm hne)
    obtain ⟨a, haA, haχ⟩ := hgs.2 (DefinableSet.ofFiber χ w₀) hFq_pos
    let χ_a : L[[A]].Formula (Fin (d + k)) :=
      ((L.lhomWithConstants A).onFormula χ).subst
        (Sum.elim (fun i ↦ (L.con (⟨a i, haA i⟩ : A)).term) Term.var)
    have hχ_a_M : χ_a.Realize w₀ := by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      have hsum : (fun z ↦ Term.realize w₀
          (Sum.elim (fun i ↦ (L.con (⟨a i, haA i⟩ : A)).term) Term.var z)) = Sum.elim a w₀ := by
        ext (i | j) <;> simp
      rw [hsum]
      exact haχ
    have hχ_a_q : Formula.equivSentence χ_a ∈ q := by
      rw [← hw₀]
      exact Theory.CompleteType.mem_typeOf.mpr (by simpa using hχ_a_M)
    let instCA' : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e₁ a.1)
    let sA' : L[[A]].Structure M' := @Language.withConstantsStructure L M' sL' A instCA'
    have hχ_a_M' : @Formula.Realize L[[A]] M' sA' (Fin (d + k)) χ_a w' :=
      (formula_mem_completeTypeAlongEmb_iff e₁_L A w' χ_a).mp hχ_a_q
    have hχ_M' : χ.Realize (Sum.elim (e₁ ∘ a) w') := by
      have _ : @LHom.IsExpansionOn L L[[A]] (L.lhomWithConstants A) M' sL' sA' :=
        @Language.withConstants_expansion L M' sL' A instCA'
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula (L.lhomWithConstants A) χ] at hχ_a_M'
      have hsum : (fun z ↦ @Term.realize L[[A]] M' sA' (Fin (d + k)) w'
          (Sum.elim (fun i ↦ (L.con (⟨a i, haA i⟩ : A)).term) Term.var z)) =
          Sum.elim (e₁ ∘ a) w' := by
        ext (i | j)
        · rfl
        · rfl
      rwa [hsum] at hχ_a_M'
    obtain ⟨hφ_M', hψ_not⟩ := (realize_diffFiberFormula φ ψ (e₁ ∘ a) (e₁ ∘ b) c').mp hχ_M'
    have hφ_M : φ.Realize (Sum.elim a b) := by
      have hsum : Sum.elim (e₁ ∘ a) (e₁ ∘ b) = e₁_L ∘ Sum.elim a b := by ext (_ | _) <;> rfl
      rw [hsum] at hφ_M'
      exact (e₁_L.map_formula φ (Sum.elim a b)).mp hφ_M'
    exact hψ_not ((hψ_iff (e₁ ∘ a)).mpr (hθ_pos a (fun i ↦ (hφP_M (a i)).mpr (haA i)) hφ_M))
  -- Step 5: Use continuity of F at q to find an L[[A]]-formula η isolating F < ε around q.
  have hU_open : IsOpen (F ⁻¹' Set.Iio ε) := isOpen_Iio.preimage F.continuous
  have hqU : q ∈ F ⁻¹' Set.Iio ε := by
    change F q < ε; rwa [hFq_eq]
  obtain ⟨_, ⟨σ, rfl⟩, hqσ, hσU⟩ :=
    CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.mp hU_open q hqU
  let η : L[[A]].Formula (Fin (d + k)) := Formula.equivSentence.symm σ
  have hη_M' :
      let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e₁ a.1)
      let _ : L[[A]].Structure M' := L.withConstantsStructure A
      η.Realize w' := by
    let _ : (constantsOn A).Structure M' := constantsOn.structure (fun a : A ↦ e₁ a.1)
    let _ : L[[A]].Structure M' := L.withConstantsStructure A
    refine (formula_mem_completeTypeAlongEmb_iff e₁_L A w' η).mp ?_
    simpa [η] using hqσ
  have hη_small : ∀ w : Fin (d + k) → M, η.Realize w → μ (DefinableSet.ofFiber χ w) < ε := by
    intro w hw
    have hmem : (L[[A]].completeTheory M).typeOf w ∈ (L[[A]].completeTheory M).typesWith σ := by
      have hmem' : Formula.equivSentence η ∈ (L[[A]].completeTheory M).typeOf w :=
        Theory.CompleteType.mem_typeOf.mpr (by simpa using hw)
      simpa [η] using hmem'
    have hlt : F ((L[[A]].completeTheory M).typeOf w) < ε := hσU hmem
    rwa [hgs.1.fiberFunc_typeOf] at hlt
  -- Step 6: Extract the finitely many A-constants of η and reflect c' back to c : Fin k → A via e₁.
  let r : ℕ := extractConstantsCard η
  let η₀ : L.Formula (Fin (d + k) ⊕ Fin r) := extractConstantsFormula η
  let idxA : Fin r → A := extractConstantsIdx η
  let a_η : Fin r → M := fun l ↦ (idxA l).1
  let body₁ : LP.Formula ((Fin r ⊕ Fin d) ⊕ Fin k) :=
    Formula.iInf fun j : Fin k ↦ φP.relabel (fun _ : Unit ↦ Sum.inr j)
  let body₂ : LP.Formula ((Fin r ⊕ Fin d) ⊕ Fin k) :=
    ιP.onFormula (η₀.relabel (Sum.elim
      (fun m ↦ match finSumFinEquiv.symm m with
        | Sum.inl j => Sum.inl (Sum.inr j)
        | Sum.inr j => Sum.inr j)
      (fun l ↦ Sum.inl (Sum.inl l))))
  let body₃ : LP.Formula ((Fin r ⊕ Fin d) ⊕ Fin k) :=
    Formula.iAlls α (ιP.onFormula
      (ψ.relabel (Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inr j))) ⟹
        φ.relabel (Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inl (Sum.inr j))))))
  let Ξ : LP.Formula (Fin r ⊕ Fin d) := (body₁ ⊓ body₂ ⊓ body₃).iExs (Fin k)
  have hΞ_M' : @Formula.Realize LP M' sP (Fin r ⊕ Fin d) Ξ (e₁ ∘ Sum.elim a_η b) := by
    rw [Formula.realize_iExs]
    refine ⟨c', ?_⟩
    simp only [Formula.realize_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Formula.realize_iInf]
      intro j
      rw [Formula.realize_relabel]
      exact hc'_mem j
    · rw [LHom.realize_onFormula, Formula.realize_relabel]
      have hcomp : Sum.elim (e₁ ∘ Sum.elim a_η b) c' ∘
          Sum.elim
            (fun m ↦ match finSumFinEquiv.symm m with
              | Sum.inl j => Sum.inl (Sum.inr j)
              | Sum.inr j => Sum.inr j)
            (fun l ↦ Sum.inl (Sum.inl l)) =
          Sum.elim w' ((fun a : A ↦ e₁ a.1) ∘ idxA) := by
        ext (m | l)
        · simp only [Function.comp_apply, Sum.elim_inl, w']
          cases finSumFinEquiv.symm m <;> rfl
        · rfl
      rw [hcomp]
      exact (realize_extractConstantsFormula η (N := M') (fun a : A ↦ e₁ a.1) w').mpr hη_M'
    · rw [Formula.realize_iAlls]
      intro x
      rw [LHom.realize_onFormula, Formula.realize_imp, Formula.realize_relabel,
        Formula.realize_relabel]
      have hL : Sum.elim (Sum.elim (e₁ ∘ Sum.elim a_η b) c') x ∘
          Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inr j)) = Sum.elim x c' := by
        ext (_ | _) <;> rfl
      have hR : Sum.elim (Sum.elim (e₁ ∘ Sum.elim a_η b) c') x ∘
          Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inl (Sum.inr j))) = Sum.elim x (e₁ ∘ b) := by
        ext (_ | _) <;> rfl
      rw [hL, hR]
      intro hxψ
      exact hθ_imp x ((hψ_iff x).mp hxψ)
  let _ : LP.Structure M := sPM
  have _ : ιP.IsExpansionOn M := hexpM
  have hΞ_M : Ξ.Realize (Sum.elim a_η b) := (e₁.map_formula Ξ (Sum.elim a_η b)).mp hΞ_M'
  rw [Formula.realize_iExs] at hΞ_M
  obtain ⟨c, hc_body⟩ := hΞ_M
  simp only [Formula.realize_inf] at hc_body
  obtain ⟨⟨hc_mem', hc_η⟩, hc_imp⟩ := hc_body
  have hcA : ∀ j : Fin k, c j ∈ A := fun j ↦ by
    have hj := (Formula.realize_iInf.mp hc_mem') j
    rw [Formula.realize_relabel] at hj
    exact (hφP_M (c j)).mp hj
  have hη_bc : η.Realize (Sum.elim b c ∘ finSumFinEquiv.symm) := by
    rw [LHom.realize_onFormula, Formula.realize_relabel] at hc_η
    have hcomp : Sum.elim (Sum.elim a_η b) c ∘
        Sum.elim
          (fun m ↦ match finSumFinEquiv.symm m with
            | Sum.inl j => Sum.inl (Sum.inr j)
            | Sum.inr j => Sum.inr j)
          (fun l ↦ Sum.inl (Sum.inl l)) =
        Sum.elim (Sum.elim b c ∘ finSumFinEquiv.symm) (Subtype.val ∘ idxA) := by
      ext (m | l)
      · simp only [Function.comp_apply, Sum.elim_inl]
        cases finSumFinEquiv.symm m <;> rfl
      · rfl
    rw [hcomp] at hc_η
    exact (realize_extractConstantsFormula η (N := M) Subtype.val
      (Sum.elim b c ∘ finSumFinEquiv.symm)).mp hc_η
  have himp_M : ∀ x : α → M, ψ.Realize (Sum.elim x c) → φ.Realize (Sum.elim x b) := by
    intro x hxψ
    have hx := (Formula.realize_iAlls.mp hc_imp) x
    rw [LHom.realize_onFormula, Formula.realize_imp, Formula.realize_relabel,
      Formula.realize_relabel] at hx
    have hL : Sum.elim (Sum.elim (Sum.elim a_η b) c) x ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inr j)) = Sum.elim x c := by
      ext (_ | _) <;> rfl
    have hR : Sum.elim (Sum.elim (Sum.elim a_η b) c) x ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (Sum.inl (Sum.inr j))) = Sum.elim x b := by
      ext (_ | _) <;> rfl
    rw [hL, hR] at hx
    exact hx hxψ
  -- Step 7: Package E := ofFiberOver ψ hcA and bound μ(ofFiber φ b) - μ(E) < ε.
  let E : L.DefinableSet A α := DefinableSet.ofFiberOver ψ hcA
  have hle : DefinableSet.mono (Set.subset_univ A) E ≤ DefinableSet.ofFiber φ b := fun x hx ↦
    himp_M x ((DefinableSet.mem_ofFiberOver_iff ψ hcA x).mp
      ((DefinableSet.mem_mono_iff (Set.subset_univ A) E x).mp hx))
  have hsdiff : (DefinableSet.ofFiber φ b) \ (DefinableSet.mono (Set.subset_univ A) E) =
      DefinableSet.ofFiber χ (Sum.elim b c ∘ finSumFinEquiv.symm) := by
    ext x
    change (x ∈ DefinableSet.ofFiber φ b ∧ x ∉ DefinableSet.mono (Set.subset_univ A) E) ↔ _
    rw [DefinableSet.mem_ofFiber_iff, DefinableSet.mem_mono_iff,
      DefinableSet.mem_ofFiberOver_iff, DefinableSet.mem_ofFiber_iff,
      realize_diffFiberFormula φ ψ x b c]
  refine ⟨E, hle, ?_⟩
  have hdiff_eq : μ (DefinableSet.ofFiber φ b) - μ (DefinableSet.mono (Set.subset_univ A) E) =
      μ ((DefinableSet.ofFiber φ b) \ (DefinableSet.mono (Set.subset_univ A) E)) := by
    rw [map_sdiff μ, inf_eq_right.mpr hle]
  rw [hdiff_eq, hsdiff]
  exact hη_small (Sum.elim b c ∘ finSumFinEquiv.symm) hη_bc

/-- **Simon's Distal Smoothness Theorem** (Simon 2013, Theorem 1.1; Simon 2015, Lemma 7.17 and
Proposition 9.26): in a `κ`-saturated distal `L`-structure `M` (`ℵ₀ < κ`), every global Keisler
measure `μ` in finitely many variables that is generically stable over a small elementary submodel
`N : L.ElementarySubstructure M` (`#(N : Set M) < κ`) is smooth over `N`. -/
theorem isSmoothOver_of_isDistalIn_of_isGenericallyStableOver
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hM : L.IsTypeSaturated M κ)
    (hdist : L.IsDistalIn M) (N : L.ElementarySubstructure M)
    (hN : #(N : Set M) < κ) {α : Type u₁} [Finite α]
    {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hgs : IsGenericallyStableOver μ (N : Set M)) :
    IsSmoothOver μ (N : Set M) := by
  intro ν hres
  ext D
  obtain ⟨d, φ, b, rfl⟩ := DefinableSet.exists_ofFiber_fin D
  by_contra hne
  let ε : ℝ := |ν (DefinableSet.ofFiber φ b) - μ (DefinableSet.ofFiber φ b)|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨E₁, hE₁_le, hE₁_gap⟩ :=
    exists_inner_approx_over_of_isDistalIn_of_isGenericallyStableOver
      hκ hM hdist hN hgs φ b (half_pos hε)
  obtain ⟨F₁, hF₁_le, hF₁_gap⟩ :=
    exists_inner_approx_over_of_isDistalIn_of_isGenericallyStableOver
      hκ hM hdist hN hgs (∼φ) b (half_pos hε)
  have hcompl_eq : DefinableSet.ofFiber (∼φ) b = (DefinableSet.ofFiber φ b)ᶜ := by
    ext x
    change Formula.Realize (∼φ) (Sum.elim x b) ↔ ¬ φ.Realize (Sum.elim x b)
    exact Formula.realize_not
  rw [hcompl_eq] at hF₁_le hF₁_gap
  let E₂ : L.DefinableSet (N : Set M) α := F₁ᶜ
  have hE₂_mono : DefinableSet.mono (Set.subset_univ (N : Set M)) E₂ =
      (DefinableSet.mono (Set.subset_univ (N : Set M)) F₁)ᶜ := by
    ext x
    change x ∉ F₁ ↔ x ∉ DefinableSet.mono (Set.subset_univ (N : Set M)) F₁
    rw [DefinableSet.mem_mono_iff]
  have hD_le_E₂ :
      DefinableSet.ofFiber φ b ≤ DefinableSet.mono (Set.subset_univ (N : Set M)) E₂ := by
    rw [hE₂_mono]
    exact le_compl_iff_le_compl.mp hF₁_le
  have hE₂_gap :
      μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₂) - μ (DefinableSet.ofFiber φ b) <
        ε / 2 := by
    rw [hE₂_mono, μ.map_compl]
    have hμc := μ.map_compl (DefinableSet.ofFiber φ b)
    linarith
  have hνE₁ : ν (DefinableSet.mono (Set.subset_univ (N : Set M)) E₁) =
      μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₁) := by
    simpa [KeislerMeasure.restrict_apply] using
      congrArg (fun η : L.KeislerMeasure (N : Set M) α ↦ η E₁) hres
  have hνE₂ : ν (DefinableSet.mono (Set.subset_univ (N : Set M)) E₂) =
      μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₂) := by
    simpa [KeislerMeasure.restrict_apply] using
      congrArg (fun η : L.KeislerMeasure (N : Set M) α ↦ η E₂) hres
  have hν_lo :
      μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₁) ≤ ν (DefinableSet.ofFiber φ b) := by
    rw [← hνE₁]; exact ν.mono hE₁_le
  have hν_hi :
      ν (DefinableSet.ofFiber φ b) ≤ μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₂) := by
    rw [← hνE₂]; exact ν.mono hD_le_E₂
  have hμ_lo :
      μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₁) ≤ μ (DefinableSet.ofFiber φ b) :=
    μ.mono hE₁_le
  have hμ_hi :
      μ (DefinableSet.ofFiber φ b) ≤ μ (DefinableSet.mono (Set.subset_univ (N : Set M)) E₂) :=
    μ.mono hD_le_E₂
  have habs_lt : |ν (DefinableSet.ofFiber φ b) - μ (DefinableSet.ofFiber φ b)| < ε := by
    rw [abs_lt]
    constructor <;> linarith [hμ_lo, hμ_hi]
  exact lt_irrefl ε habs_lt

/-- **Distal-Reduct Smoothness Corollary**: if `μ : L.KeislerMeasure Set.univ α` is generically
stable over a small elementary submodel `N : L.ElementarySubstructure M` of a `κ`-saturated
`L`-structure `M` (`ℵ₀ < κ`, `#(N : Set M) < κ`), and the `L'`-reduct along `ι : L' →ᴸ L` is
distal (`L'.IsDistalIn M`), then the reduct measure `reduct ι μ` is smooth over `N`. -/
theorem isSmoothOver_reduct_of_isDistalIn_of_isGenericallyStableOver
    {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] [Nonempty M]
    (ι : L' →ᴸ L) [ι.IsExpansionOn M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hM : L.IsTypeSaturated M κ)
    (hdist : L'.IsDistalIn M) (N : L.ElementarySubstructure M)
    (hN : #(N : Set M) < κ) {α : Type u₁} [Finite α]
    {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hgs : IsGenericallyStableOver μ (N : Set M)) :
    IsSmoothOver (reduct ι μ) (N : Set M) := by
  have hgs' : IsGenericallyStableOver (reduct ι μ) (N : Set M) :=
    hgs.reduct ι (le_of_lt hκ) hN hM
  exact isSmoothOver_of_isDistalIn_of_isGenericallyStableOver
    (L := L') (M := M) hκ (IsTypeSaturated.reduct ι hM) hdist
    (ElementarySubstructure.reduct ι N) hN hgs'

/-- **Distal-Reduct Agreement Corollary**: under the hypotheses of
`isSmoothOver_reduct_of_isDistalIn_of_isGenericallyStableOver`, any global measure
`ν : L.KeislerMeasure Set.univ α` agreeing with `μ` on `N` agrees with `μ` on every `L'`-definable
global set `DefinableSet.ofExpansion ι D`. -/
theorem apply_ofExpansion_eq_of_isDistalIn_of_isGenericallyStableOver
    {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] [Nonempty M]
    (ι : L' →ᴸ L) [ι.IsExpansionOn M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hM : L.IsTypeSaturated M κ)
    (hdist : L'.IsDistalIn M) (N : L.ElementarySubstructure M)
    (hN : #(N : Set M) < κ) {α : Type u₁} [Finite α]
    {μ ν : L.KeislerMeasure (Set.univ : Set M) α}
    (hgs : IsGenericallyStableOver μ (N : Set M))
    (hagree : restrict (Set.subset_univ (N : Set M)) ν =
      restrict (Set.subset_univ (N : Set M)) μ)
    (D : L'.DefinableSet (Set.univ : Set M) α) :
    ν (DefinableSet.ofExpansion ι D) = μ (DefinableSet.ofExpansion ι D) := by
  have hsmooth := isSmoothOver_reduct_of_isDistalIn_of_isGenericallyStableOver
    ι hκ hM hdist N hN hgs
  have hred : restrict (Set.subset_univ (N : Set M)) (reduct ι ν) =
      restrict (Set.subset_univ (N : Set M)) (reduct ι μ) := by
    rw [restrict_reduct, restrict_reduct, hagree]
  simpa only [reduct_apply] using
    congrArg (fun η : L'.KeislerMeasure (Set.univ : Set M) α ↦ η D)
      (hsmooth (reduct ι ν) hred)

end KeislerMeasure

end PaperLib.FirstOrder.Language
