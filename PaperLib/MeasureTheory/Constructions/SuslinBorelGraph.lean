module

public import PaperLib.MeasureTheory.Constructions.FilippovSelection
public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Graph

/-!
# Borel Graphs, Analytic Images, and Evaluation Impossibility on Suslin Spaces

This module extends the descriptive set theory of Suslin spaces (`MeasureTheory.IsSuslinSpace`)
and analytic sets (`MeasureTheory.AnalyticSet`) in three directions:

1. **Borel $\sigma$-algebras on products of Suslin spaces**: for Suslin spaces $X, Y$ and any
   countable family $(X_i)_{i \in \iota}$ of Suslin spaces, the Borel $\sigma$-algebra of the
   product topology coincides with the product $\sigma$-algebra of the Borel $\sigma$-algebras
   (`borel_prod_eq_of_isSuslinSpace`, `borel_pi_eq_of_isSuslinSpace`), via the hereditarily
   Lindelöf property.
2. **Bogachev's Borel-graph and analytic-projection theorems**: for a map $f : X \to Y$ between
   Suslin spaces equipped with their Borel $\sigma$-algebras, $f$ is Borel measurable if and only
   if its graph `Function.graph f` is Borel measurable, if and only if its graph is analytic
   (`analyticSet_graph_iff_measurable_of_isSuslinSpace`). Moreover, images and preimages of
   analytic sets under Borel measurable maps between Suslin spaces remain analytic
   (`AnalyticSet.image_of_measurable_of_isSuslinSpace`,
   `AnalyticSet.preimage_of_measurable_of_isSuslinSpace`).
3. **Aumann's evaluation impossibility theorem**: there is no $\sigma$-algebra on the space of
   Borel measurable maps $\mathbb{R} \to \mathrm{Bool}$ making the evaluation map
   $(f, x) \mapsto f(x)$ jointly measurable (`not_exists_measurable_eval_borel_bool`).

## Main declarations

- `MeasureTheory.borel_prod_eq_of_isSuslinSpace`, `MeasureTheory.borelSpace_prod_of_isSuslinSpace`,
  `MeasureTheory.borel_pi_eq_of_isSuslinSpace`, `MeasureTheory.borelSpace_pi_of_isSuslinSpace`:
  product Borel $\sigma$-algebra identities for finite and countable products of Suslin spaces.
- `MeasureTheory.measurableSet_graph_of_isSuslinSpace`,
  `MeasureTheory.AnalyticSet.measurable_of_graph_of_isSuslinSpace`,
  `MeasureTheory.analyticSet_graph_iff_measurable_of_isSuslinSpace`:
  Borel and analytic graph characterizations for maps between Suslin spaces.
- `MeasureTheory.AnalyticSet.image_of_measurable_of_isSuslinSpace`,
  `MeasureTheory.AnalyticSet.preimage_of_measurable_of_isSuslinSpace`:
  preservation of analytic sets under Borel measurable images and preimages between Suslin spaces.
- `MeasureTheory.not_exists_measurable_eval_borel_bool_of_polishSpace`,
  `MeasureTheory.not_exists_measurable_eval_borel_bool`:
  Aumann's impossibility theorem for evaluation on Borel maps into $\mathrm{Bool}$.
- `MeasureTheory.analyticSet_graph_id_real`,
  `MeasureTheory.not_analyticSet_graph_vitali_bool_real`:
  `[Nontrivial]` positive and negative graph witnesses on $\mathbb{R}$.

## Source correspondence

- Subsection (`\label{subsec:suslin-borel-graph}`): module overview.
- Theorem (`\label{thm:suslin-borel-prod-pi}`):
  `MeasureTheory.borel_prod_eq_of_isSuslinSpace`,
  `MeasureTheory.borelSpace_prod_of_isSuslinSpace`,
  `MeasureTheory.borel_pi_eq_of_isSuslinSpace`,
  `MeasureTheory.borelSpace_pi_of_isSuslinSpace`.
- Theorem (`\label{thm:suslin-borel-graph}`):
  `MeasureTheory.measurableSet_graph_of_isSuslinSpace`,
  `MeasureTheory.analyticSet_graph_of_measurable_of_isSuslinSpace`,
  `MeasureTheory.AnalyticSet.measurable_of_graph_of_isSuslinSpace`,
  `MeasureTheory.analyticSet_graph_iff_measurable_of_isSuslinSpace`
  (V. I. Bogachev, *Measure Theory*, Vol. 2, Springer, 2007, Lemma 6.7.1).
- Theorem (`\label{thm:suslin-borel-image-preimage}`):
  `MeasureTheory.AnalyticSet.image_of_measurable_of_isSuslinSpace`,
  `MeasureTheory.AnalyticSet.preimage_of_measurable_of_isSuslinSpace`
  (V. I. Bogachev, *Measure Theory*, Vol. 2, Springer, 2007, Corollary 6.7.6).
- Theorem (`\label{thm:aumann-eval-impossibility}`):
  `MeasureTheory.not_exists_measurable_eval_borel_bool_of_polishSpace`,
  `MeasureTheory.not_exists_measurable_eval_borel_bool`
  (R. J. Aumann, *Borel Structures for Function Spaces*, Illinois J. Math. 5 (1961), 614–630).
- Lemma (`\label{lem:suslin-borel-graph-witnesses}`):
  `MeasureTheory.analyticSet_graph_id_real`,
  `MeasureTheory.not_analyticSet_graph_vitali_bool_real`.
-/

public section

open Set Function Filter Topology TopologicalSpace MeasurableSpace

namespace MeasureTheory

/-! ### Product Borel $\sigma$-algebras on Suslin spaces -/

section ProductBorel

/-- On the product $X \times Y$ of two Suslin topological spaces, the Borel $\sigma$-algebra
equals the product of the Borel $\sigma$-algebras on $X$ and $Y$. -/
private
theorem borel_prod_eq_of_isSuslinSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] [IsSuslinSpace Y] :
    borel (X × Y) = (borel X).prod (borel Y) := by
  let _mX : MeasurableSpace X := borel X
  let _mY : MeasurableSpace Y := borel Y
  have _hbX : BorelSpace X := ⟨rfl⟩
  have _hbY : BorelSpace Y := ⟨rfl⟩
  have hle : (borel X).prod (borel Y) ≤ borel (X × Y) := by
    let _mXY : MeasurableSpace (X × Y) := borel (X × Y)
    have _hbXY : BorelSpace (X × Y) := ⟨rfl⟩
    exact prod_le_borel_prod
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_) hle
  have hrect : ∀ p : U, ∃ A B : Set _, IsOpen A ∧ IsOpen B ∧ p.1 ∈ A ×ˢ B ∧ A ×ˢ B ⊆ U := by
    intro p
    obtain ⟨A, B, hA, hB, hpA, hpB, hsub⟩ := isOpen_prod_iff.mp hU p.1.1 p.1.2 p.2
    exact ⟨A, B, hA, hB, ⟨hpA, hpB⟩, hsub⟩
  choose A B hA_open hB_open hpAB hAB_sub using hrect
  have hcov : (⋃ p : U, A p ×ˢ B p) = U := by
    refine Subset.antisymm (iUnion_subset fun p ↦ hAB_sub p) fun x hx ↦ ?_
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpAB ⟨x, hx⟩⟩
  obtain ⟨t, ht_cnt, ht_eq⟩ :=
    eq_open_union_countable (fun p : U ↦ A p ×ˢ B p) fun p ↦ (hA_open p).prod (hB_open p)
  rw [← hcov, ← ht_eq]
  exact MeasurableSet.biUnion ht_cnt fun p _ ↦
    @MeasurableSet.prod _ _ (borel X) (borel Y) _ _
      (MeasurableSpace.measurableSet_generateFrom (hA_open p))
      (MeasurableSpace.measurableSet_generateFrom (hB_open p))

/-- If $X$ and $Y$ are Suslin Borel spaces, then $X \times Y$ is a Borel space with the product
measurable space. -/
theorem borelSpace_prod_of_isSuslinSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] [IsSuslinSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace (X × Y) :=
  ⟨(congrArg₂ MeasurableSpace.prod
    (BorelSpace.measurable_eq (α := X)) (BorelSpace.measurable_eq (α := Y))).trans
    (borel_prod_eq_of_isSuslinSpace X Y).symm⟩

/-- On a countable product $\prod_{i \in \iota} X_i$ of Suslin topological spaces, the Borel
$\sigma$-algebra equals the product $\sigma$-algebra of the coordinate Borel $\sigma$-algebras. -/
private theorem borel_pi_eq_of_isSuslinSpace {ι : Type*} [Countable ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)] :
    borel (∀ i, X i) = @MeasurableSpace.pi ι X (fun i ↦ borel (X i)) := by
  let _mi (i : ι) : MeasurableSpace (X i) := borel (X i)
  have _hbi (i : ι) : BorelSpace (X i) := ⟨rfl⟩
  have hle : MeasurableSpace.pi ≤ borel (∀ i, X i) := by
    let _mPi : MeasurableSpace (∀ i, X i) := borel (∀ i, X i)
    have _hbPi : BorelSpace (∀ i, X i) := ⟨rfl⟩
    exact iSup_le fun i ↦ (continuous_apply i).measurable.comap_le
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_) hle
  have hcyl : ∀ x : U, ∃ (s : Finset ι) (V : ∀ i, Set (X i)),
      (∀ i ∈ s, IsOpen (V i)) ∧ x.1 ∈ Set.pi s V ∧ Set.pi (s : Set ι) V ⊆ U := by
    intro x
    obtain ⟨s, V, hV, hsub⟩ := (isOpen_pi_iff.mp hU) x.1 x.2
    exact ⟨s, V, fun i hi ↦ (hV i hi).1, fun i hi ↦ (hV i hi).2, hsub⟩
  choose s V hV_open hxV hV_sub using hcyl
  have hcov : (⋃ x : U, Set.pi (s x : Set ι) (V x)) = U := by
    refine Subset.antisymm (iUnion_subset fun x ↦ hV_sub x) fun x hx ↦ ?_
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht_cnt, ht_eq⟩ :=
    eq_open_union_countable (fun x : U ↦ Set.pi (s x : Set ι) (V x))
      fun x ↦ isOpen_set_pi (s x).finite_toSet (fun i hi ↦ hV_open x i hi)
  rw [← hcov, ← ht_eq]
  exact MeasurableSet.biUnion (m := MeasurableSpace.pi) ht_cnt fun x _ ↦
    MeasurableSet.pi (s x).countable_toSet fun i hi ↦
      MeasurableSpace.measurableSet_generateFrom (hV_open x i hi)

/-- If $(X_i)_{i \in \iota}$ is a countable family of Suslin Borel spaces, then $\prod_i X_i$ is
a Borel space with the product measurable space. -/
theorem borelSpace_pi_of_isSuslinSpace {ι : Type*} [Countable ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] :
    BorelSpace (∀ i, X i) :=
  ⟨(congrArg (@MeasurableSpace.pi ι X) (funext fun _ ↦ BorelSpace.measurable_eq)).trans
    (borel_pi_eq_of_isSuslinSpace X).symm⟩

end ProductBorel

/-! ### Borel graphs and analytic images/preimages on Suslin spaces -/

section BorelGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [IsSuslinSpace X] [IsSuslinSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- The graph of a Borel measurable map $f : X \to Y$ between Suslin Borel spaces is Borel
measurable in $X \times Y$ (equipped with either the product or the Borel $\sigma$-algebra). -/
theorem measurableSet_graph_of_isSuslinSpace {f : X → Y} (hf : Measurable f) :
    @MeasurableSet (X × Y) (borel (X × Y)) f.graph := by
  have hb : BorelSpace (X × Y) := borelSpace_prod_of_isSuslinSpace X Y
  have _meq : MeasurableEq Y := IsSuslinSpace.measurableEq
  have hmeas : MeasurableSet f.graph := hf.measurableSet_graph
  rwa [← hb.measurable_eq]

/-- The graph of a Borel measurable map between Suslin Borel spaces is analytic in $X \times Y$. -/
theorem analyticSet_graph_of_measurable_of_isSuslinSpace {f : X → Y} (hf : Measurable f) :
    AnalyticSet f.graph := by
  let _mXY : MeasurableSpace (X × Y) := borel (X × Y)
  have _hbXY : BorelSpace (X × Y) := ⟨rfl⟩
  have hG : MeasurableSet f.graph := measurableSet_graph_of_isSuslinSpace hf
  simpa only [Set.univ_inter] using
    (IsSuslinSpace.analyticSet_univ (X := X × Y)).inter_measurableSet hG

/-- **Bogachev's Borel graph theorem (Lemma 6.7.1) for Suslin spaces**: a map $f : X \to Y$
between Suslin Borel spaces whose graph `Function.graph f` is analytic in $X \times Y$ is Borel
measurable. -/
theorem AnalyticSet.measurable_of_graph_of_isSuslinSpace {f : X → Y} (hf : AnalyticSet f.graph) :
    Measurable f := by
  intro S hS
  have hS_an : AnalyticSet S := by
    simpa only [Set.univ_inter] using
      (IsSuslinSpace.analyticSet_univ (X := Y)).inter_measurableSet hS
  have hSc_an : AnalyticSet Sᶜ := by
    simpa only [Set.univ_inter] using
      (IsSuslinSpace.analyticSet_univ (X := Y)).inter_measurableSet hS.compl
  have hpre : f ⁻¹' S = Prod.fst '' (f.graph ∩ (Set.univ ×ˢ S)) := by
    ext x
    simp [Function.mem_graph]
  have hprec : f ⁻¹' Sᶜ = Prod.fst '' (f.graph ∩ (Set.univ ×ˢ Sᶜ)) := by
    ext x
    simp [Function.mem_graph]
  have h1 : AnalyticSet (f ⁻¹' S) := by
    rw [hpre]
    exact (hf.inter ((IsSuslinSpace.analyticSet_univ (X := X)).prod hS_an)).image_fst
  have h2 : AnalyticSet (f ⁻¹' S)ᶜ := by
    rw [← preimage_compl, hprec]
    exact (hf.inter ((IsSuslinSpace.analyticSet_univ (X := X)).prod hSc_an)).image_fst
  exact AnalyticSet.measurableSet_of_compl h1 h2

/-- A map $f : X \to Y$ between Suslin Borel spaces is Borel measurable if and only if its graph
is analytic in $X \times Y$. -/
theorem analyticSet_graph_iff_measurable_of_isSuslinSpace {f : X → Y} :
    AnalyticSet f.graph ↔ Measurable f :=
  ⟨AnalyticSet.measurable_of_graph_of_isSuslinSpace,
    analyticSet_graph_of_measurable_of_isSuslinSpace⟩

/-- **Bogachev's analytic image theorem (Corollary 6.7.6) for Suslin spaces**: the image of an
analytic subset under a Borel measurable map between Suslin Borel spaces is analytic. -/
theorem AnalyticSet.image_of_measurable_of_isSuslinSpace {f : X → Y} (hf : Measurable f)
    {S : Set X} (hS : AnalyticSet S) :
    AnalyticSet (f '' S) := by
  have hG : AnalyticSet f.graph := analyticSet_graph_of_measurable_of_isSuslinSpace hf
  have him : f '' S = Prod.snd '' (f.graph ∩ (S ×ˢ Set.univ)) := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_graph, mem_prod, mem_univ, and_true, Prod.exists,
      exists_eq_right]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hfx, hx⟩, fun ⟨x, hfx, hx⟩ ↦ ⟨x, hx, hfx⟩⟩
  rw [him]
  exact (hG.inter (hS.prod (IsSuslinSpace.analyticSet_univ (X := Y)))).image_snd

/-- **Bogachev's analytic preimage theorem (Corollary 6.7.6) for Suslin spaces**: the preimage of
an analytic subset under a Borel measurable map between Suslin Borel spaces is analytic. -/
theorem AnalyticSet.preimage_of_measurable_of_isSuslinSpace {f : X → Y} (hf : Measurable f)
    {T : Set Y} (hT : AnalyticSet T) :
    AnalyticSet (f ⁻¹' T) := by
  have hG : AnalyticSet f.graph := analyticSet_graph_of_measurable_of_isSuslinSpace hf
  have hpre : f ⁻¹' T = Prod.fst '' (f.graph ∩ (Set.univ ×ˢ T)) := by
    ext x
    simp [Function.mem_graph]
  rw [hpre]
  exact (hG.inter ((IsSuslinSpace.analyticSet_univ (X := X)).prod hT)).image_fst

end BorelGraph

/-! ### Aumann's impossibility theorem for evaluation on Borel maps into $\mathrm{Bool}$ -/

section AumannImpossibility

private lemma exists_countable_coord_borel_set_of_mem_prod {α β : Type*}
    (mα : MeasurableSpace α) [mβ : MeasurableSpace β] {E : Set (α × β)}
    (hE : MeasurableSet[mα.prod mβ] E) :
    ∃ (A : ℕ → Set α) (U : Set ((ℕ → Bool) × β)),
      (∀ n, MeasurableSet[mα] (A n)) ∧ MeasurableSet U ∧
      let ψ : α → (ℕ → Bool) := by
        classical
        exact fun a n ↦ decide (a ∈ A n)
      ∀ a b, (a, b) ∈ E ↔ (ψ a, b) ∈ U := by
  classical
  let G : Set (Set (α × β)) :=
    {S | ∃ (C : Set α) (D : Set β), MeasurableSet[mα] C ∧ MeasurableSet D ∧ S = C ×ˢ D}
  have hprod_le : mα.prod mβ ≤ MeasurableSpace.generateFrom G := by
    refine sup_le ?_ ?_
    · intro S ⟨C, hC, hS⟩
      subst hS
      refine MeasurableSpace.measurableSet_generateFrom ⟨C, Set.univ, hC, MeasurableSet.univ, ?_⟩
      ext ⟨a, b⟩
      simp
    · intro S ⟨D, hD, hS⟩
      subst hS
      refine MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, D, MeasurableSet.univ, hD, ?_⟩
      ext ⟨a, b⟩
      simp
  obtain ⟨T, hTG, hT_cnt, hE_T⟩ :=
    MeasurableSet.exists_countable_subset_generateFrom (hprod_le E hE)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have hE_eq : E = ∅ ∨ E = Set.univ := by
      have hgen : MeasurableSpace.generateFrom (∅ : Set (Set (α × β))) = ⊥ :=
        MeasurableSpace.generateFrom_empty
      rw [hgen] at hE_T
      exact measurableSet_bot_iff.mp hE_T
    rcases hE_eq with rfl | rfl
    · exact ⟨fun _ ↦ ∅, ∅, fun _ ↦ @MeasurableSet.empty α mα, MeasurableSet.empty, by simp⟩
    · exact ⟨fun _ ↦ Set.univ, Set.univ, fun _ ↦ @MeasurableSet.univ α mα,
        MeasurableSet.univ, by simp⟩
  · have : Nonempty T := hTne.coe_sort
    have : Countable T := hT_cnt.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat T
    have hAB : ∀ n : ℕ, ∃ C : Set α, ∃ D : Set β,
        MeasurableSet[mα] C ∧ MeasurableSet D ∧ (g n).1 = C ×ˢ D :=
      fun n ↦ hTG (g n).2
    choose A B hA_m hB_m hAB_eq using hAB
    let ψ : α → (ℕ → Bool) := fun a n ↦ decide (a ∈ A n)
    let φ : α × β → (ℕ → Bool) × β := fun p ↦ (ψ p.1, p.2)
    have hT_le : MeasurableSpace.generateFrom T ≤ MeasurableSpace.comap φ inferInstance := by
      refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
      obtain ⟨n, hn⟩ := hg ⟨S, hS⟩
      have hSn : S = A n ×ˢ B n := by
        rw [← hAB_eq n]
        exact congrArg Subtype.val hn.symm
      refine ⟨({c : ℕ → Bool | c n = true} : Set (ℕ → Bool)) ×ˢ B n, ?_, ?_⟩
      · exact ((measurable_pi_apply n : Measurable fun c : ℕ → Bool ↦ c n)
          (measurableSet_singleton true)).prod (hB_m n)
      · ext ⟨a, b⟩
        simp [φ, ψ, hSn]
    obtain ⟨U, hU_m, hU_eq⟩ := hT_le E hE_T
    refine ⟨A, U, hA_m, hU_m, fun a b ↦ ?_⟩
    rw [← hU_eq]
    rfl

/-- **Aumann's evaluation impossibility theorem (general Polish spaces)**: for any uncountable
Polish Borel space $X$, there is no $\sigma$-algebra on the space of Borel measurable maps
$X \to \mathrm{Bool}$ making the evaluation map $(f, x) \mapsto f(x)$ jointly measurable with
respect to the product $\sigma$-algebra. -/
theorem not_exists_measurable_eval_borel_bool_of_polishSpace {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (hunc : ¬ Countable X)
    (mF : MeasurableSpace {f : X → Bool // Measurable f}) :
    ¬ @Measurable ({f : X → Bool // Measurable f} × X) Bool
        (mF.prod inferInstance) inferInstance (fun p ↦ p.1.1 p.2) := by
  intro hm
  let E : Set ({f : X → Bool // Measurable f} × X) := {p | p.1.1 p.2 = true}
  have hE : MeasurableSet[mF.prod inferInstance] E := hm (measurableSet_singleton true)
  obtain ⟨A, U, _hA_m, hU_m, hU_iff⟩ := exists_countable_coord_borel_set_of_mem_prod mF hE
  classical
  let ψ : {f : X → Bool // Measurable f} → (ℕ → Bool) := fun f n ↦ decide (f ∈ A n)
  let e : X ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivNatBoolOfNotCountable hunc
  let D : Set X := {x | (e x, x) ∉ U}
  have hD_m : MeasurableSet D := by
    have he_pair : Measurable (fun x : X ↦ (e x, x)) := e.measurable.prodMk measurable_id
    exact (hU_m.preimage he_pair).compl
  let f₀ : X → Bool := fun x ↦ decide (x ∈ D)
  have hf₀_m : Measurable f₀ := by
    intro s hs
    have hif : (fun x ↦ decide (x ∈ D)) = fun x ↦ if x ∈ D then true else false := by
      ext x; simp
    rw [show f₀ = fun x ↦ decide (x ∈ D) from rfl, hif]
    exact (Measurable.ite hD_m measurable_const measurable_const) hs
  let f : {f : X → Bool // Measurable f} := ⟨f₀, hf₀_m⟩
  let x₀ : X := e.symm (ψ f)
  have hx₀_e : e x₀ = ψ f := e.apply_symm_apply (ψ f)
  have hdiag : x₀ ∈ D ↔ x₀ ∉ D := by
    calc x₀ ∈ D
        ↔ (e x₀, x₀) ∉ U := Iff.rfl
      _ ↔ (ψ f, x₀) ∉ U := by rw [hx₀_e]
      _ ↔ (f, x₀) ∉ E := by rw [hU_iff f x₀]
      _ ↔ f₀ x₀ ≠ true := Iff.rfl
      _ ↔ x₀ ∉ D := by simp [f₀]
  exact iff_not_self hdiag

/-- **Aumann's evaluation impossibility theorem on $\mathbb{R}$**: there is no $\sigma$-algebra
on the space of Borel measurable maps $\mathbb{R} \to \mathrm{Bool}$ making the evaluation map
$(f, x) \mapsto f(x)$ jointly measurable. -/
theorem not_exists_measurable_eval_borel_bool
    (mF : MeasurableSpace {f : ℝ → Bool // Measurable f}) :
    ¬ @Measurable ({f : ℝ → Bool // Measurable f} × ℝ) Bool
        (mF.prod inferInstance) inferInstance (fun p ↦ p.1.1 p.2) := by
  have hunc : ¬ Countable ℝ := by
    intro h
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)
  exact not_exists_measurable_eval_borel_bool_of_polishSpace hunc mF

end AumannImpossibility

/-! ### `[Nontrivial]` graph and non-measurability witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the identity map on $\mathbb{R}$ has an analytic graph. -/
theorem analyticSet_graph_id_real :
    Nontrivial ℝ ∧ AnalyticSet (Function.graph (id : ℝ → ℝ)) :=
  ⟨inferInstance, analyticSet_graph_of_measurable_of_isSuslinSpace measurable_id⟩

/-- Negative `[Nontrivial]` witness: the indicator of a non-universally-measurable subset of
$\mathbb{R}$ does not have an analytic graph. -/
theorem not_analyticSet_graph_vitali_bool_real :
    Nontrivial ℝ ∧ ∃ f : ℝ → Bool, ¬ AnalyticSet f.graph := by
  refine ⟨inferInstance, ?_⟩
  classical
  obtain ⟨S, hS⟩ := exists_not_universallyMeasurableSet_real
  refine ⟨fun x ↦ decide (x ∈ S), fun hG ↦ hS ?_⟩
  have hm : Measurable (fun x : ℝ ↦ decide (x ∈ S)) :=
    AnalyticSet.measurable_of_graph_of_isSuslinSpace hG
  have hSm : MeasurableSet S := by
    have hpre : (fun x : ℝ ↦ decide (x ∈ S)) ⁻¹' {true} = S := by
      ext x
      simp
    rw [← hpre]
    exact hm (measurableSet_singleton true)
  exact hSm.universallyMeasurableSet

end Witnesses

end MeasureTheory
