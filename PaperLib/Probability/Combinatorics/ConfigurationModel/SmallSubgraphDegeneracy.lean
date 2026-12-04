module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoringAnalytic
import PaperLib.Probability.Combinatorics.ConfigurationModel.SparseIndep
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Small-Subgraph Degeneracy in the Regular Configuration Model

This module proves that in the `r(n)`-regular Bollobás configuration model with `r n → ∞`,
`r n ≤ C * log n`, and `Even (r n * n)`, every vertex subset of size at most
`⌊δ * n / (128 * log (r n))⌋` induces a `(2 * ⌈δ * r n / (8 * log (r n))⌉)`-colorable subgraph
outside an event of probability `o(exp(-r(n)^2 / 4))`.

## Main declarations

- `PaperLib.SimpleGraph.tendsto_configPairingMeasure_small_subgraph_not_colorable`
-/

public section

namespace PaperLib.SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

section SmallSubgraphDegeneracy

/-- If `G.induce U` is not `(2 * r')`-colorable (`1 ≤ r'`), then `U` contains a nonempty subset
`S` of cardinality at least `2 * r' + 1` such that `G.induce S` has at least `r' * #S` edges. -/
private lemma exists_dense_subset_of_not_colorable_induce
    {n r' : ℕ} (hr' : 1 ≤ r') (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : Finset (Fin n)} (hnc : ¬ (G.induce (U : Set (Fin n))).Colorable (2 * r')) :
    ∃ S : Finset (Fin n), S ⊆ U ∧ 2 * r' + 1 ≤ #S ∧
      r' * #S ≤ #(G.induce (S : Set (Fin n))).edgeFinset := by
  classical
  have hndeg : ¬ (G.induce (U : Set (Fin n))).IsSubgraphDegenerate (2 * r' - 1) := by
    intro hdeg
    have hcol := hdeg.colorable_of_finite
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * r')] at hcol
    exact hnc hcol
  rw [_root_.SimpleGraph.isSubgraphDegenerate_iff_forall_induce] at hndeg
  push Not at hndeg
  obtain ⟨T, hTne, hTdeg⟩ := hndeg
  let S : Finset (Fin n) := T.image Subtype.val
  have hSU : S ⊆ U := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    exact w.2
  have hSne : S.Nonempty := hTne.image _
  have hdegS : ∀ v : (S : Set (Fin n)), 2 * r' ≤ (G.induce (S : Set (Fin n))).degree v := by
    intro v
    obtain ⟨w, hwT, hwv⟩ := Finset.mem_image.mp v.2
    have hlt := hTdeg ⟨w, hwT⟩
    have hge : 2 * r' ≤ (((G.induce (U : Set (Fin n))).induce (T : Set (U : Set (Fin n)))).degree
        ⟨w, hwT⟩) := by omega
    refine hge.trans_eq ?_
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
      ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩)
      (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      (fun y hy ↦ ?_)
    · rw [_root_.SimpleGraph.mem_neighborFinset] at hx ⊢
      have hadj : G.Adj w.1 x.1.1 := hx
      simpa [hwv] using hadj
    · rw [_root_.SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨z, hzT, hzy⟩ := Finset.mem_image.mp y.2
      refine ⟨⟨z, hzT⟩, ?_, Subtype.ext hzy⟩
      rw [_root_.SimpleGraph.mem_neighborFinset]
      change G.Adj w.1 z.1
      rw [hwv, hzy]
      exact hy
  have hcardS : Fintype.card (S : Set (Fin n)) = #S := by simp
  obtain ⟨v₀, hv₀⟩ := hSne
  have hcard_ge : 2 * r' + 1 ≤ #S := by
    have hd1 : 2 * r' ≤ (G.induce (S : Set (Fin n))).degree ⟨v₀, hv₀⟩ :=
      hdegS ⟨v₀, hv₀⟩
    have hd2 : (G.induce (S : Set (Fin n))).degree ⟨v₀, hv₀⟩ <
        Fintype.card (S : Set (Fin n)) :=
      (G.induce (S : Set (Fin n))).degree_lt_card_verts ⟨v₀, hv₀⟩
    rw [hcardS] at hd2
    omega
  have hshake := (G.induce (S : Set (Fin n))).sum_degrees_eq_twice_card_edges
  have hsum_ge : 2 * (r' * #S) ≤
      ∑ v : (S : Set (Fin n)), (G.induce (S : Set (Fin n))).degree v := by
    calc 2 * (r' * #S) = ∑ _v : (S : Set (Fin n)), (2 * r') := by
            rw [Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul]; ring
      _ ≤ ∑ v : (S : Set (Fin n)), (G.induce (S : Set (Fin n))).degree v :=
            Finset.sum_le_sum fun v _ ↦ hdegS v
  exact ⟨S, hSU, hcard_ge, by omega⟩

/-- Probability bound for a fixed vertex subset `S` of size `s` inducing at least `m = r' * s`
edges in the `r`-regular configuration model. -/
private lemma configPairingMeasure_real_card_edges_induce_ge_le
    {n r r' : ℕ}
    [instMS : MeasurableSpace (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    [instMSC : MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (heven : Even (n * r))
    (S : Finset (Fin n)) (hS_pos : 1 ≤ #S) (h4m : 4 * (r' * #S) ≤ n * r) :
    (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | r' * #S ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (S : Set (Fin n))).edgeFinset} ≤
      (2 * Real.exp 1 * ((r : ℝ) / (r' : ℝ)) * ((#S : ℝ) / (n : ℝ))) ^ (r' * #S) := by
  classical
  set s : ℕ := #S
  set m : ℕ := r' * s
  let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)
  let HS := {x : H // x.1 ∈ S}
  have hcard_H : Fintype.card H = n * r := by simp [H]
  have hcard_HS : Fintype.card HS = s * r := by
    have hbij : Fintype.card HS = #(S ×ˢ (Finset.univ : Finset (Fin r))) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ ↦ (x.1.1, x.1.2))
        (fun x _ ↦ Finset.mem_product.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun x₁ _ x₂ _ h ↦ by
          rcases x₁ with ⟨⟨v₁, j₁⟩, _⟩; rcases x₂ with ⟨⟨v₂, j₂⟩, _⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun p hp ↦
          ⟨⟨⟨p.1, p.2⟩, (Finset.mem_product.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  let lin : HS ≃ Fin (s * r) := Fintype.equivFinOfCardEq hcard_HS
  let GoodPairs : Finset ((Fin m → HS) × (Fin m → HS)) :=
    Finset.univ.filter fun p ↦
      StrictMono (lin ∘ p.1) ∧ Function.Injective (Sum.elim p.1 p.2)
  have hGood_card : #GoodPairs ≤ (s * r).choose m * (s * r) ^ m := by
    have hinj :
        Set.InjOn (fun p : (Fin m → HS) × (Fin m → HS) ↦ (Finset.univ.image p.1, p.2))
          (GoodPairs : Set ((Fin m → HS) × (Fin m → HS))) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨himg, rfl⟩
      have hs1 : StrictMono (lin ∘ a₁) := (Finset.mem_filter.mp h1).2.1
      have hs2 : StrictMono (lin ∘ a₂) := (Finset.mem_filter.mp h2).2.1
      have himg_lin : Finset.univ.image (lin ∘ a₁) = Finset.univ.image (lin ∘ a₂) := by
        rw [← Finset.image_image, ← Finset.image_image, himg]
      have heq_lin : lin ∘ a₁ = lin ∘ a₂ := by
        have h1' : Set.range (lin ∘ a₁) = Set.range (lin ∘ a₂) := by
          ext y
          have hmem := congrArg (fun t : Finset (Fin (s * r)) ↦ y ∈ t) himg_lin
          simpa [Finset.mem_image] using hmem
        exact (StrictMono.range_inj_of_wellFoundedLT hs1 hs2).mp h1'
      refine Prod.ext (funext fun i ↦ lin.injective (congrFun heq_lin i)) rfl
    let Tgt : Finset (Finset HS × (Fin m → HS)) :=
      (Finset.univ : Finset HS).powersetCard m ×ˢ (Finset.univ : Finset (Fin m → HS))
    have hmaps :
        Set.MapsTo (fun p : (Fin m → HS) × (Fin m → HS) ↦ (Finset.univ.image p.1, p.2))
          (GoodPairs : Set ((Fin m → HS) × (Fin m → HS))) (Tgt : Set _) := by
      rintro ⟨a, b⟩ hp
      have hs1 : StrictMono (lin ∘ a) := (Finset.mem_filter.mp hp).2.1
      have hinj_a : Function.Injective a := fun i j h ↦ hs1.injective (congrArg lin h)
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_univ _⟩)
      rw [Finset.card_image_of_injective _ hinj_a, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    dsimp only [Tgt] at hle
    rwa [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_HS] at hle
  -- Every pairing with `≥ m` induced edges on `S` contains some `(a, b) ∈ GoodPairs`.
  have hsub :
      {σ : Equiv.Perm H | _root_.SimpleGraph.IsPairing σ ∧
        m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (S : Set (Fin n))).edgeFinset} ⊆
      ⋃ p ∈ GoodPairs, {σ : Equiv.Perm H | ∀ i : Fin m, σ (p.1 i).1 = (p.2 i).1} := by
    rintro σ ⟨hσP, hme⟩
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hme
    let eEnum : Fin m ≃ E := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hEcard])).symm
    have hex : ∀ i : Fin m, ∃ (x : HS) (hxS : (σ x.1).1 ∈ S),
        s((⟨x.1.1, x.2⟩ : (S : Set (Fin n))),
          (⟨(σ x.1).1, hxS⟩ : (S : Set (Fin n)))) = (eEnum i).1 := by
      intro i
      have hmemE := _root_.SimpleGraph.mem_edgeFinset.mp (hEsub (eEnum i).2)
      revert hmemE
      refine Sym2.inductionOn (eEnum i).1 fun u v hmem ↦ ?_
      have hadj : (_root_.SimpleGraph.pairingToSimpleGraph σ).Adj u.1 v.1 := hmem
      obtain ⟨hne, j₁, hstep⟩ := hσP.pairingToSimpleGraph_adj.mp hadj
      refine ⟨⟨⟨u.1, j₁⟩, u.2⟩, hstep ▸ v.2, ?_⟩
      exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext rfl) (Subtype.ext hstep)
    choose a₀ ha₀_mem ha₀_eq using hex
    let b₀ : Fin m → HS := fun i ↦ ⟨σ (a₀ i).1, ha₀_mem i⟩
    have hinj₀ : Function.Injective (Sum.elim a₀ b₀) := by
      have hne_same : ∀ i : Fin m, a₀ i ≠ b₀ i := fun i h ↦
        hσP.apply_ne (a₀ i).1 (congrArg Subtype.val h).symm
      have hne_diff : ∀ i j : Fin m, i ≠ j →
          a₀ i ≠ a₀ j ∧ a₀ i ≠ b₀ j ∧ b₀ i ≠ a₀ j ∧ b₀ i ≠ b₀ j := by
        intro i j hij
        have he_ne : (eEnum i).1 ≠ (eEnum j).1 := fun h ↦ hij (eEnum.injective (Subtype.ext h))
        have hpair_eq : ∀ (x y : HS),
            (σ x.1 = y.1 ∨ x.1 = y.1) →
            ∀ (hxS : (σ x.1).1 ∈ S) (hyS : (σ y.1).1 ∈ S),
            s((⟨x.1.1, x.2⟩ : (S : Set (Fin n))), ⟨(σ x.1).1, hxS⟩) =
            s((⟨y.1.1, y.2⟩ : (S : Set (Fin n))), ⟨(σ y.1).1, hyS⟩) := by
          intro x y hxy hxS hyS
          rcases hxy with h | h
          · rw [Sym2.eq_swap]
            refine congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext (congrArg Sigma.fst h))
              (Subtype.ext ?_)
            have h2 : σ y.1 = x.1 := by rw [← h, hσP.apply_apply]
            exact congrArg Sigma.fst h2.symm
          · refine congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext (congrArg Sigma.fst h))
              (Subtype.ext (congrArg Sigma.fst (congrArg σ h)))
        refine ⟨fun h ↦ he_ne ?_, fun h ↦ he_ne ?_, fun h ↦ he_ne ?_, fun h ↦ he_ne ?_⟩
        · rw [← ha₀_eq i, ← ha₀_eq j]
          exact hpair_eq (a₀ i) (a₀ j) (Or.inr (congrArg Subtype.val h)) _ _
        · rw [← ha₀_eq i, ← ha₀_eq j]
          exact hpair_eq (a₀ i) (a₀ j)
            (Or.inl (hσP.apply_eq_iff.mp (congrArg Subtype.val h).symm)) _ _
        · rw [← ha₀_eq i, ← ha₀_eq j]
          exact hpair_eq (a₀ i) (a₀ j) (Or.inl (congrArg Subtype.val h)) _ _
        · rw [← ha₀_eq i, ← ha₀_eq j]
          exact hpair_eq (a₀ i) (a₀ j)
            (Or.inr (σ.injective (congrArg Subtype.val h))) _ _
      intro s₁ s₂ hEq
      cases s₁ with
      | inl i =>
        cases s₂ with
        | inl j =>
          by_contra hij; exact (hne_diff i j (fun h ↦ hij (congrArg Sum.inl h))).1 hEq
        | inr j =>
          by_cases hij : i = j
          · subst hij; exact (hne_same i hEq).elim
          · exact ((hne_diff i j hij).2.1 hEq).elim
      | inr i =>
        cases s₂ with
        | inl j =>
          by_cases hij : i = j
          · subst hij; exact (hne_same i hEq.symm).elim
          · exact ((hne_diff i j hij).2.2.1 hEq).elim
        | inr j =>
          by_contra hij; exact (hne_diff i j (fun h ↦ hij (congrArg Sum.inr h))).2.2.2 hEq
    have hinj_la : Function.Injective (lin ∘ a₀) :=
      fun i j h ↦ Sum.inl.inj (hinj₀ (lin.injective h))
    let img : Finset (Fin (s * r)) := Finset.univ.image (lin ∘ a₀)
    have himg_card : #img = m := by
      rw [Finset.card_image_of_injective _ hinj_la, Finset.card_univ, Fintype.card_fin]
    let eOrd : Fin m ≃o img := img.orderIsoOfFin himg_card
    have hpre : ∀ i : Fin m, ∃ j : Fin m, lin (a₀ j) = (eOrd i).1 := by
      intro i
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (eOrd i).2
      exact ⟨j, hj⟩
    choose perm hperm using hpre
    have hperm_inj : Function.Injective perm := by
      intro i₁ i₂ h
      have : (eOrd i₁).1 = (eOrd i₂).1 := by rw [← hperm i₁, ← hperm i₂, h]
      exact eOrd.injective (Subtype.ext this)
    let a : Fin m → HS := a₀ ∘ perm
    let b : Fin m → HS := b₀ ∘ perm
    have ha_strict : StrictMono (lin ∘ a) := by
      intro i₁ i₂ hlt
      change lin (a₀ (perm i₁)) < lin (a₀ (perm i₂))
      rw [hperm i₁, hperm i₂]
      exact eOrd.strictMono hlt
    have hab_inj : Function.Injective (Sum.elim a b) := by
      have hcomp : Sum.elim a b = Sum.elim a₀ b₀ ∘ Sum.map perm perm := by
        funext x; cases x <;> rfl
      rw [hcomp]
      exact hinj₀.comp (Function.Injective.sumMap hperm_inj hperm_inj)
    refine Set.mem_biUnion (x := (a, b))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_strict, hab_inj⟩) ?_
    intro i; rfl
  -- Bound the probability of each `p ∈ GoodPairs` using `uniformPairingMeasure_real_pairs`.
  let μ := _root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)
  have : IsProbabilityMeasure μ :=
    _root_.SimpleGraph.isProbabilityMeasure_configPairingMeasure (by simpa using heven)
  have hmeas_eq :
      μ.real {σ : Equiv.Perm H | m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (S : Set (Fin n))).edgeFinset} =
      μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsPairing σ ∧
        m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (S : Set (Fin n))).edgeFinset} := by
    have hset : ({σ : Equiv.Perm H | m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (S : Set (Fin n))).edgeFinset} : Set (Equiv.Perm H)) =
        ((Finset.univ.filter fun σ : Equiv.Perm H ↦
          m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
            (S : Set (Fin n))).edgeFinset : Finset (Equiv.Perm H)) : Set (Equiv.Perm H)) := by
      ext σ; simp
    have hset2 : ({σ : Equiv.Perm H | _root_.SimpleGraph.IsPairing σ ∧
          m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
            (S : Set (Fin n))).edgeFinset} : Set (Equiv.Perm H)) =
        ((Finset.univ.filter fun σ : Equiv.Perm H ↦ _root_.SimpleGraph.IsPairing σ ∧
          m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
            (S : Set (Fin n))).edgeFinset : Finset (Equiv.Perm H)) : Set (Equiv.Perm H)) := by
      ext σ; simp
    have hinter :
        _root_.SimpleGraph.pairingFinset H ∩
          Finset.univ.filter (fun σ : Equiv.Perm H ↦
            m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (S : Set (Fin n))).edgeFinset) =
        _root_.SimpleGraph.pairingFinset H ∩
          Finset.univ.filter (fun σ : Equiv.Perm H ↦ _root_.SimpleGraph.IsPairing σ ∧
            m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (S : Set (Fin n))).edgeFinset) := by
      ext σ; simp [_root_.SimpleGraph.mem_pairingFinset]
    dsimp only [μ]
    rw [measureReal_def, measureReal_def, _root_.SimpleGraph.configPairingMeasure_def,
      hset, hset2, ProbabilityTheory.uniformOn_apply_finset,
      ProbabilityTheory.uniformOn_apply_finset, hinter]
  rw [hmeas_eq]
  have hunion :
      μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsPairing σ ∧
        m ≤ #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
          (S : Set (Fin n))).edgeFinset} ≤
      ∑ p ∈ GoodPairs, μ.real {σ : Equiv.Perm H | ∀ i : Fin m, σ (p.1 i).1 = (p.2 i).1} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ p ∈ GoodPairs,
      μ.real {σ : Equiv.Perm H | ∀ i : Fin m, σ (p.1 i).1 = (p.2 i).1} ≤
        (2 / ((n : ℝ) * (r : ℝ))) ^ m := by
    intro p hp
    have hinj_p : Function.Injective (Sum.elim (fun i ↦ (p.1 i).1) (fun i ↦ (p.2 i).1)) := by
      have hcomp : Sum.elim (fun i ↦ (p.1 i).1) (fun i ↦ (p.2 i).1) =
          Subtype.val ∘ Sum.elim p.1 p.2 := by funext x; cases x <;> rfl
      rw [hcomp]
      exact Subtype.val_injective.comp (Finset.mem_filter.mp hp).2.2
    have heq_p := _root_.SimpleGraph.uniformPairingMeasure_real_pairs hinj_p (hcard_H ▸ heven)
    rw [← _root_.SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure] at heq_p
    rw [heq_p, hcard_H]
    have hnr_pos : (0 : ℝ) < (n : ℝ) * (r : ℝ) := by
      have hm_pos : 0 < m := Nat.mul_pos hr' hS_pos
      have : 0 < n * r := by omega
      exact_mod_cast this
    have hprod_lb : ((n : ℝ) * (r : ℝ) / 2) ^ m ≤
        ∏ j ∈ Finset.range m, (((n * r : ℕ) : ℝ) - 1 - 2 * (j : ℝ)) := by
      conv_lhs => rw [← Finset.card_range m, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      have h2j : 2 * j + 1 ≤ 2 * m := by omega
      have hnr_ge : 4 * m ≤ n * r := h4m
      have h2jR : (2 : ℝ) * (j : ℝ) + 1 ≤ (n : ℝ) * (r : ℝ) / 2 := by
        have h1 : (2 * j + 1 : ℕ) * 2 ≤ n * r := by omega
        have h1R : ((2 * j + 1 : ℕ) : ℝ) * 2 ≤ ((n * r : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1R; linarith
      push_cast; linarith
    calc 1 / ∏ j ∈ Finset.range m, (((n * r : ℕ) : ℝ) - 1 - 2 * (j : ℝ))
        ≤ 1 / ((n : ℝ) * (r : ℝ) / 2) ^ m :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hprod_lb
      _ = (2 / ((n : ℝ) * (r : ℝ))) ^ m := by
          rw [one_div, ← inv_pow, inv_div]
  refine hunion.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hm_pos : 1 ≤ m := Nat.mul_pos hr' hS_pos
  have hchoose_le := nat_choose_le_exp_mul_div_pow (n := s * r) hm_pos
  have hGood_R : (#GoodPairs : ℝ) ≤
      (Real.exp 1 * ((s * r : ℕ) : ℝ) / (m : ℝ)) ^ m * (((s * r : ℕ) : ℝ)) ^ m := by
    have h1 : (#GoodPairs : ℝ) ≤ ((s * r).choose m : ℝ) * (((s * r : ℕ) : ℝ)) ^ m := by
      exact_mod_cast hGood_card
    exact h1.trans (mul_le_mul_of_nonneg_right hchoose_le (by positivity))
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr'_ne : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : 0 < n * r := by omega
    have : 0 < n := Nat.pos_of_mul_pos_right this
    exact Nat.cast_ne_zero.mpr this.ne'
  calc (#GoodPairs : ℝ) * (2 / ((n : ℝ) * (r : ℝ))) ^ m
      ≤ ((Real.exp 1 * ((s * r : ℕ) : ℝ) / (m : ℝ)) ^ m * (((s * r : ℕ) : ℝ)) ^ m) *
          (2 / ((n : ℝ) * (r : ℝ))) ^ m :=
        mul_le_mul_of_nonneg_right hGood_R (by positivity)
    _ = (2 * Real.exp 1 * ((r : ℝ) / (r' : ℝ)) * ((s : ℝ) / (n : ℝ))) ^ m := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        dsimp only [m]
        push_cast
        field_simp [hs_ne, hr_ne, hr'_ne, hn_ne]

/-- Small-range (`2 * r' + 1 ≤ s ≤ Nat.sqrt n`) sum bound for small-subgraph degeneracy. -/
private lemma small_subgraph_lo_sum_bound
    {n rn r' s_max : ℕ} {C δ A : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hn1000 : 1000 ≤ n) (hr100 : 100 ≤ rn)
    (hr'_ge8 : 8 ≤ r') (hA_pos : 0 < A)
    (hrl : (rn : ℝ) ≤ C * Real.log (n : ℝ))
    (hl8 : (Real.log (n : ℝ)) ^ 1 ≤ (64 * Real.exp 1 ^ 2 / δ)⁻¹ * (n : ℝ) ^ (1 / 8 : ℝ))
    (hl2n : (Real.log (n : ℝ)) ^ 2 ≤ (16 * C ^ 2)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ))
    (hlln : Real.log (C * Real.log (n : ℝ)) ≤ (δ / 32) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ))
    (hr'_ge : δ * (rn : ℝ) / (8 * Real.log (rn : ℝ)) ≤ (r' : ℝ))
    (hA_ub : A ≤ (16 * Real.exp 1 / δ) * Real.log (rn : ℝ)) :
    Real.exp ((rn : ℝ) ^ 2 / 4) *
      ∑ s ∈ (Finset.Icc (2 * r' + 1) s_max).filter (fun s ↦ s ≤ Nat.sqrt n),
        (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s ≤
      Real.exp (-((rn : ℝ) ^ 2 / 4)) := by
  have hr_pos : (0 : ℝ) < (rn : ℝ) := by exact_mod_cast (by omega : 0 < rn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogr_pos : 0 < Real.log (rn : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < rn))
  have hlogr_le_n : Real.log (rn : ℝ) ≤ (δ / 32) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    (Real.log_le_log hr_pos hrl).trans hlln
  have heA_le_n18 : Real.exp 1 * A ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hlogr_le_logn : Real.log (rn : ℝ) ≤ Real.log (n : ℝ) := by
      have hr_le_n : (rn : ℝ) ≤ (n : ℝ) := by
        have h1 : (rn : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 16 := by
          calc (rn : ℝ) ^ 2 ≤ (C * Real.log (n : ℝ)) ^ 2 := by gcongr
            _ = C ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
            _ ≤ C ^ 2 * ((16 * C ^ 2)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
            _ = (n : ℝ) ^ (1 / 2 : ℝ) / 16 := by field_simp [hC.ne']
        have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
            (by norm_num)
        nlinarith
      exact Real.log_le_log hr_pos hr_le_n
    calc Real.exp 1 * A
        ≤ Real.exp 1 * ((16 * Real.exp 1 / δ) * Real.log (rn : ℝ)) := by gcongr
      _ ≤ Real.exp 1 * ((16 * Real.exp 1 / δ) * Real.log (n : ℝ)) := by gcongr
      _ = (16 * Real.exp 1 ^ 2 / δ) * (Real.log (n : ℝ)) ^ 1 := by ring
      _ ≤ (16 * Real.exp 1 ^ 2 / δ) *
            ((64 * Real.exp 1 ^ 2 / δ)⁻¹ * (n : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = (1 / 4) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            field_simp [hδ.ne', (Real.exp_pos 1).ne']; ring
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith [Real.rpow_nonneg hn_pos.le (1 / 8 : ℝ)]
  set S_lo := (Finset.Icc (2 * r' + 1) s_max).filter fun s ↦ s ≤ Nat.sqrt n
  have hterm_lo : ∀ s ∈ S_lo,
      (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s ≤
        Real.exp (-((r' : ℝ) ^ 2 / 2 * Real.log (n : ℝ))) := by
    intro s hs
    obtain ⟨hs_icc, hs_sq⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs_lo, _⟩ := Finset.mem_Icc.mp hs_icc
    have hs_div : (s : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hs2 : s * s ≤ n := (Nat.mul_le_mul hs_sq hs_sq).trans (Nat.sqrt_le n)
      have hsR : (s : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h2 : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using hs2)
        have hrt := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s)] at hrt
        norm_num at hrt
        exact hrt
      calc (s : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
            have h1 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            field_simp [(Real.rpow_pos_of_pos hn_pos _).ne', hn_pos.ne']
            linarith
    have hbase_le :
        Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1) ≤ (n : ℝ) ^ (-((r' : ℝ) / 4)) := by
      have h1 : Real.exp 1 * A ^ r' ≤ (Real.exp 1 * A) ^ r' := by
        rw [mul_pow]
        have he_pow : Real.exp 1 ≤ (Real.exp 1) ^ r' :=
          le_self_pow₀ (by linarith [config_two_le_exp_one]) (by omega)
        exact mul_le_mul_of_nonneg_right he_pow (by positivity)
      have h2 : (Real.exp 1 * A) ^ r' ≤ (n : ℝ) ^ ((r' : ℝ) / 8) := by
        have := pow_le_pow_left₀ (by positivity) heA_le_n18 r'
        refine this.trans_eq ?_
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      have h3 : ((s : ℝ) / (n : ℝ)) ^ (r' - 1) ≤
          (n : ℝ) ^ (-(((r' : ℝ) - 1) / 2)) := by
        have := pow_le_pow_left₀ (by positivity) hs_div (r' - 1)
        refine this.trans_eq ?_
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hn_pos.le,
          Nat.cast_sub (by omega : 1 ≤ r'), Nat.cast_one]
        congr 1; ring
      have hexp_le : (r' : ℝ) / 8 + -(((r' : ℝ) - 1) / 2) ≤ -((r' : ℝ) / 4) := by
        have hr'8 : (8 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_ge8
        linarith
      calc Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)
          ≤ (n : ℝ) ^ ((r' : ℝ) / 8) * (n : ℝ) ^ (-(((r' : ℝ) - 1) / 2)) :=
            mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((r' : ℝ) / 8 + -(((r' : ℝ) - 1) / 2)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (-((r' : ℝ) / 4)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
    have hpow_le := pow_le_pow_left₀ (by positivity) hbase_le s
    refine hpow_le.trans ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-((r' : ℝ) / 4))), ← Real.rpow_mul hn_pos.le,
      Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    have hs_ge2r' : 2 * (r' : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 * r' ≤ s)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hmul : (r' : ℝ) ^ 2 / 2 ≤ ((r' : ℝ) / 4) * (s : ℝ) := by nlinarith
    nlinarith
  have hSlo_card : #S_lo ≤ n := by
    have hsub : S_lo ⊆ Finset.Icc 1 n := by
      intro s hs
      obtain ⟨hs_icc, hs_sq⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs_lo, _⟩ := Finset.mem_Icc.mp hs_icc
      exact Finset.mem_Icc.mpr ⟨by omega, hs_sq.trans (Nat.sqrt_le_self n)⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsum_lo :
      ∑ s ∈ S_lo, (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s ≤
        (n : ℝ) * Real.exp (-((r' : ℝ) ^ 2 / 2 * Real.log (n : ℝ))) := by
    refine (Finset.sum_le_sum hterm_lo).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSlo_card) (Real.exp_pos _).le
  have hr'2_logn :
      (rn : ℝ) ^ 2 + Real.log (n : ℝ) ≤ (r' : ℝ) ^ 2 / 2 * Real.log (n : ℝ) := by
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := config_exp_one_le_four.trans
        (by exact_mod_cast (by omega : 4 ≤ n))
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have hlogr_sq : (Real.log (rn : ℝ)) ^ 2 ≤ (δ ^ 2 / 1024) * Real.log (n : ℝ) := by
      have hsq := pow_le_pow_left₀ hlogr_pos.le hlogr_le_n 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by linarith),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      ring
    have h1 : 4 * (rn : ℝ) ^ 2 ≤ (r' : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have hr'2 := pow_le_pow_left₀ (by positivity) hr'_ge 2
      calc 4 * (rn : ℝ) ^ 2
          ≤ 16 * (rn : ℝ) ^ 2 := by nlinarith
        _ = (δ ^ 2 * (rn : ℝ) ^ 2 / (64 * ((δ ^ 2 / 1024) * Real.log (n : ℝ)))) *
              Real.log (n : ℝ) := by
                field_simp [hδ.ne', (by linarith : (0 : ℝ) < Real.log (n : ℝ)).ne']; ring
        _ ≤ (δ ^ 2 * (rn : ℝ) ^ 2 / (64 * (Real.log (rn : ℝ)) ^ 2)) *
              Real.log (n : ℝ) := by gcongr
        _ = (δ * (rn : ℝ) / (8 * Real.log (rn : ℝ))) ^ 2 * Real.log (n : ℝ) := by ring
        _ ≤ (r' : ℝ) ^ 2 * Real.log (n : ℝ) := by gcongr
    have h2 : 2 ≤ (r' : ℝ) ^ 2 / 4 := by
      have hr'8 : (8 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_ge8
      nlinarith
    nlinarith
  calc Real.exp ((rn : ℝ) ^ 2 / 4) *
          ∑ s ∈ S_lo, (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s
      ≤ Real.exp ((rn : ℝ) ^ 2 / 4) *
          ((n : ℝ) * Real.exp (-((r' : ℝ) ^ 2 / 2 * Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_lo (Real.exp_pos _).le
    _ = Real.exp ((rn : ℝ) ^ 2 / 4 + Real.log (n : ℝ) -
          (r' : ℝ) ^ 2 / 2 * Real.log (n : ℝ)) := by
        have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
        conv_lhs => rw [hn_exp]
        rw [← Real.exp_add, ← Real.exp_add, Real.log_exp]; congr 1; ring
    _ ≤ Real.exp (-((rn : ℝ) ^ 2 / 4)) := by
        apply Real.exp_le_exp.mpr; linarith [sq_nonneg (rn : ℝ)]

/-- Large-range (`Nat.sqrt n < s ≤ s_max`) sum bound for small-subgraph degeneracy. -/
private lemma small_subgraph_hi_sum_bound
    {n rn r' s_max : ℕ} {C δ A : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hδ_half : δ < 1 / 2) (hn1000 : 1000 ≤ n) (hr100 : 100 ≤ rn)
    (hr'_ge8 : 8 ≤ r') (hA_pos : 0 < A)
    (hrl : (rn : ℝ) ≤ C * Real.log (n : ℝ))
    (hl2n : (Real.log (n : ℝ)) ^ 2 ≤ (16 * C ^ 2)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ))
    (hl1n : (Real.log (n : ℝ)) ^ 1 ≤ (16 : ℝ)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ))
    (hl2r : (Real.log (rn : ℝ)) ^ 2 ≤ (δ ^ 2 / 8192) * (rn : ℝ))
    (hl1r : Real.log (rn : ℝ) ≤ (δ / 64) * (rn : ℝ))
    (hr'_ge : δ * (rn : ℝ) / (8 * Real.log (rn : ℝ)) ≤ (r' : ℝ))
    (hs_max_le : (s_max : ℝ) ≤ δ * (n : ℝ) / (128 * Real.log (rn : ℝ)))
    (hA_ub : A ≤ (16 * Real.exp 1 / δ) * Real.log (rn : ℝ)) :
    Real.exp ((rn : ℝ) ^ 2 / 4) *
      ∑ s ∈ (Finset.Icc (2 * r' + 1) s_max).filter (fun s ↦ ¬ s ≤ Nat.sqrt n),
        (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s ≤
      Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 8)) := by
  have hr_pos : (0 : ℝ) < (rn : ℝ) := by exact_mod_cast (by omega : 0 < rn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogr_ge1 : 1 ≤ Real.log (rn : ℝ) := by
    have : Real.exp 1 ≤ (rn : ℝ) := config_exp_one_le_four.trans
      (by exact_mod_cast (by omega : 4 ≤ rn))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (rn : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hlogr_pos : 0 < Real.log (rn : ℝ) := by linarith
  have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  set S_hi := (Finset.Icc (2 * r' + 1) s_max).filter fun s ↦ ¬ s ≤ Nat.sqrt n
  have hterm_hi : ∀ s ∈ S_hi,
      (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s ≤
        (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) := by
    intro s hs
    obtain ⟨hs_icc, hs_gt⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, hs_hi⟩ := Finset.mem_Icc.mp hs_icc
    have hs_gt' : Nat.sqrt n + 1 ≤ s := by omega
    have hAs_le : A * ((s : ℝ) / (n : ℝ)) ≤ 3 / 8 := by
      have hs_div : (s : ℝ) / (n : ℝ) ≤ δ / (128 * Real.log (rn : ℝ)) := by
        rw [div_le_iff₀ hn_pos]
        have h1 : (s : ℝ) ≤ δ * (n : ℝ) / (128 * Real.log (rn : ℝ)) :=
          (Nat.cast_le.mpr hs_hi).trans hs_max_le
        linarith [show δ / (128 * Real.log (rn : ℝ)) * (n : ℝ) =
          δ * (n : ℝ) / (128 * Real.log (rn : ℝ)) by ring]
      calc A * ((s : ℝ) / (n : ℝ))
          ≤ ((16 * Real.exp 1 / δ) * Real.log (rn : ℝ)) *
              (δ / (128 * Real.log (rn : ℝ))) :=
            mul_le_mul hA_ub hs_div (by positivity) (by positivity)
        _ = Real.exp 1 / 8 := by field_simp [hδ.ne', hlogr_pos.ne']; ring
        _ ≤ 3 / 8 := by linarith
    have hbern : 2 * Real.exp 1 * A ≤ (8 / 3 : ℝ) ^ (r' - 1) := by
      have h1 : 2 * Real.exp 1 * A ≤ (288 / δ) * Real.log (rn : ℝ) := by
        have he2 : Real.exp 1 ^ 2 ≤ 9 := by nlinarith [Real.exp_pos 1]
        calc 2 * Real.exp 1 * A
            ≤ 2 * Real.exp 1 * ((16 * Real.exp 1 / δ) * Real.log (rn : ℝ)) := by gcongr
          _ = (32 * Real.exp 1 ^ 2 / δ) * Real.log (rn : ℝ) := by ring
          _ ≤ (32 * 9 / δ) * Real.log (rn : ℝ) := by gcongr
          _ = (288 / δ) * Real.log (rn : ℝ) := by ring
      have h2 : (288 / δ) * Real.log (rn : ℝ) ≤ ((r' - 1 : ℕ) : ℝ) := by
        have hr'_sub :
            δ * (rn : ℝ) / (16 * Real.log (rn : ℝ)) ≤ ((r' - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ r'), Nat.cast_one]
          have h16 : (1 : ℝ) ≤ δ * (rn : ℝ) / (16 * Real.log (rn : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith [show δ * (rn : ℝ) / (8 * Real.log (rn : ℝ)) =
            2 * (δ * (rn : ℝ) / (16 * Real.log (rn : ℝ))) by ring]
        have h3 : (288 / δ) * Real.log (rn : ℝ) ≤
            δ * (rn : ℝ) / (16 * Real.log (rn : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h4 := mul_le_mul_of_nonneg_left hl2r (show (0 : ℝ) ≤ 4608 / δ by positivity)
          have h5 : (288 / δ) * Real.log (rn : ℝ) * (16 * Real.log (rn : ℝ)) =
              (4608 / δ) * (Real.log (rn : ℝ)) ^ 2 := by ring
          have h6 : (4608 / δ) * ((δ ^ 2 / 8192) * (rn : ℝ)) =
              (9 / 16) * (δ * (rn : ℝ)) := by field_simp [hδ.ne']; ring
          have hpos_dr : 0 ≤ δ * (rn : ℝ) := by positivity
          linarith
        exact h3.trans hr'_sub
      have h3 : 1 + ((r' - 1 : ℕ) : ℝ) * (5 / 3 : ℝ) ≤ (1 + (5 / 3 : ℝ)) ^ (r' - 1) :=
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 5 / 3) (r' - 1)
      have h83 : (1 + (5 / 3 : ℝ)) = (8 / 3 : ℝ) := by norm_num
      rw [h83] at h3
      linarith [Nat.cast_nonneg (α := ℝ) (r' - 1)]
    have hbase_half : Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1) ≤ 1 / 2 := by
      have heq : Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1) =
          (Real.exp 1 * A) * (A * ((s : ℝ) / (n : ℝ))) ^ (r' - 1) := by
        have hr'_pow : A ^ r' = A * A ^ (r' - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r'), pow_succ']
        rw [hr'_pow, mul_pow]; ring
      rw [heq]
      calc (Real.exp 1 * A) * (A * ((s : ℝ) / (n : ℝ))) ^ (r' - 1)
          ≤ (Real.exp 1 * A) * (3 / 8 : ℝ) ^ (r' - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAs_le _)
              (by positivity)
        _ ≤ 1 / 2 := by
            have hpos : (0 : ℝ) < (8 / 3 : ℝ) ^ (r' - 1) := by positivity
            have hinv : (3 / 8 : ℝ) ^ (r' - 1) = ((8 / 3 : ℝ) ^ (r' - 1))⁻¹ := by
              rw [← inv_pow]; norm_num
            rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]
            linarith
    calc (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s
        ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_half s
      _ ≤ (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs_gt'
  have hShi_card : #S_hi ≤ n := by
    have hsub : S_hi ⊆ Finset.Icc 1 n := by
      intro s hs
      obtain ⟨hs_icc, _⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hs_icc
      have hs_le_n : s ≤ n := by
        have h1 : (s : ℝ) ≤ δ * (n : ℝ) / (128 * Real.log (rn : ℝ)) :=
          (Nat.cast_le.mpr hs_hi).trans hs_max_le
        have h2 : δ * (n : ℝ) / (128 * Real.log (rn : ℝ)) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        exact_mod_cast (h1.trans h2)
      exact Finset.mem_Icc.mpr ⟨by omega, hs_le_n⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsum_hi :
      ∑ s ∈ S_hi, (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) := by
    refine (Finset.sum_le_sum hterm_hi).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hShi_card) (by positivity)
  have hsqrt_lb : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
    have hlt : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hle : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt.le
    have hrt := Real.rpow_le_rpow hn_pos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hrt
    exact hrt
  have hr2_ub : (rn : ℝ) ^ 2 / 4 ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 64 := by
    calc (rn : ℝ) ^ 2 / 4
        ≤ (C * Real.log (n : ℝ)) ^ 2 / 4 := by gcongr
      _ = (C ^ 2 / 4) * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ (C ^ 2 / 4) * ((16 * C ^ 2)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (1 / 2 : ℝ) / 64 := by field_simp [hC.ne']; ring
  have hlogn_ub : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 16 := by
    simpa [pow_one, div_eq_inv_mul] using hl1n
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  calc Real.exp ((rn : ℝ) ^ 2 / 4) *
          ∑ s ∈ S_hi, (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s
      ≤ Real.exp ((rn : ℝ) ^ 2 / 4) * ((n : ℝ) * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1)) :=
        mul_le_mul_of_nonneg_left hsum_hi (Real.exp_pos _).le
    _ = Real.exp ((rn : ℝ) ^ 2 / 4 + Real.log (n : ℝ) -
          ((Nat.sqrt n + 1 : ℕ) : ℝ) * Real.log 2) := by
        have hhalf : (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) =
            Real.exp (-(((Nat.sqrt n + 1 : ℕ) : ℝ) * Real.log 2)) := by
          have h2 : (2 : ℝ) = Real.exp (Real.log 2) :=
            (Real.exp_log (show (0 : ℝ) < 2 by norm_num)).symm
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
          conv_lhs => rw [h2]
          rw [← Real.exp_nat_mul, ← Real.exp_neg]
        have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
        rw [hhalf]
        conv_lhs => rw [hn_exp]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 8)) := by
        apply Real.exp_le_exp.mpr
        have hprod :
            (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) * Real.log 2 := by
          nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
        linarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]

/-- **Small-subgraph degeneracy in the regular configuration model**: for every `C > 0`, degree
sequence `r : ℕ → ℕ` with `Even (r n * n)` eventually, `r n → ∞`, and `r n ≤ C * log n`
eventually, and every `δ ∈ (0, 1/2)`, setting `s_max = ⌊δ * n / (128 * log (r n))⌋` and
`r' = ⌈δ * r n / (8 * log (r n))⌉`, the probability that some subset `U` of size at most
`s_max` fails to be `(2 * r')`-colorable is `o(exp(-r(n)^2 / 4))`. -/
theorem tendsto_configPairingMeasure_small_subgraph_not_colorable
    {C : ℝ} (hC : 0 < C) (r : ℕ → ℕ)
    (heven : ∀ᶠ n in Filter.atTop, Even (r n * n))
    (hr_inf : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hr_log : ∀ᶠ n in Filter.atTop, (r n : ℝ) ≤ C * Real.log (n : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ < 1 / 2)
    [instMS : ∀ n, MeasurableSpace
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)))]
    [instMSC : ∀ n, MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)))] :
    Filter.Tendsto
      (fun n ↦
        Real.exp ((r n : ℝ) ^ 2 / 4) *
          (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)).real
            {σ | ∃ U : Finset (Fin n),
              #U ≤ Nat.floor (δ * (n : ℝ) / (128 * Real.log (r n : ℝ))) ∧
              ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
                (U : Set (Fin n))).Colorable
                (2 * Nat.ceil (δ * (r n : ℝ) / (8 * Real.log (r n : ℝ))))})
      Filter.atTop (nhds 0) := by
  have hlog_n_8 := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1 / 8)
    (c := (64 * Real.exp 1 ^ 2 / δ)⁻¹) (by norm_num) (by positivity)
  have hlog2_n := eventually_log_pow_le_rpow (k := 2) (by omega) (p := 1 / 2)
    (c := (16 * C ^ 2)⁻¹) (by norm_num) (by positivity)
  have hlog1_n := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1 / 2)
    (c := (16 : ℝ)⁻¹) (by norm_num) (by positivity)
  have hlog_log_n : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (C * Real.log (n : ℝ)) ≤ (δ / 32) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
      (show (0 : ℝ) < δ / 64 by positivity)
    have htend : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 := htend.eventually hlo
    have h2 := htend.eventually
      (Filter.eventually_ge_atTop (max 2 ((Real.log C * (64 / δ)) ^ 2)))
    filter_upwards [h1, h2] with n hn1 hn2
    have hln_ge2 : 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hn2
    have hln_pos : 0 < Real.log (n : ℝ) := by linarith
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hll_nn,
      Real.norm_of_nonneg (Real.rpow_nonneg hln_pos.le _)] at hn1
    rw [Real.log_mul hC.ne' hln_pos.ne']
    have hlogC : Real.log C ≤ (δ / 64) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      by_cases hC0 : Real.log C ≤ 0
      · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ δ / 64)
          (Real.rpow_nonneg hln_pos.le (1 / 2 : ℝ))]
      · push Not at hC0
        have hsq : (Real.log C * (64 / δ)) ^ 2 ≤ Real.log (n : ℝ) :=
          le_trans (le_max_right _ _) hn2
        have hrt := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrt
        norm_num at hrt
        have := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ δ / 64)
        rw [show (δ / 64) * (Real.log C * (64 / δ)) = Real.log C by
          field_simp [hδ.ne']] at this
        exact this
    linarith
  have hlog2_r : ∀ᶠ n in Filter.atTop,
      (Real.log (r n : ℝ)) ^ 2 ≤ (δ ^ 2 / 8192) * (r n : ℝ) := by
    have hlo := eventually_log_pow_le_rpow (k := 2) (by omega) (p := 1)
      (c := δ ^ 2 / 8192) zero_lt_one (by positivity)
    filter_upwards [hr_inf.eventually hlo] with n hn
    simpa using hn
  have hlog1_r : ∀ᶠ n in Filter.atTop,
      Real.log (r n : ℝ) ≤ (δ / 64) * (r n : ℝ) := by
    have hlo := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1)
      (c := δ / 64) zero_lt_one (by positivity)
    filter_upwards [hr_inf.eventually hlo] with n hn
    simpa using hn
  have hev : ∀ᶠ n in Filter.atTop,
      Real.exp ((r n : ℝ) ^ 2 / 4) *
        (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)).real
          {σ | ∃ U : Finset (Fin n),
            #U ≤ Nat.floor (δ * (n : ℝ) / (128 * Real.log (r n : ℝ))) ∧
            ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (U : Set (Fin n))).Colorable
              (2 * Nat.ceil (δ * (r n : ℝ) / (8 * Real.log (r n : ℝ))))} ≤
      Real.exp (-((r n : ℝ) ^ 2 / 4)) + Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 8)) := by
    filter_upwards [heven, hr_log, hlog_n_8, hlog2_n, hlog1_n, hlog_log_n, hlog2_r, hlog1_r,
      hr_inf.eventually_ge_atTop 100, Filter.eventually_ge_atTop 1000] with
      n hev_n hrl hl8 hl2n hl1n hlln hl2r hl1r hr100 hn1000
    classical
    have hev_nr : Even (n * r n) := by rwa [mul_comm]
    have hr_pos : (0 : ℝ) < (r n : ℝ) := by exact_mod_cast (by omega : 0 < r n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogr_ge1 : 1 ≤ Real.log (r n : ℝ) := by
      have : Real.exp 1 ≤ (r n : ℝ) := config_exp_one_le_four.trans
        (by exact_mod_cast (by omega : 4 ≤ r n))
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (r n : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have hlogr_pos : 0 < Real.log (r n : ℝ) := by linarith
    set s_max : ℕ := Nat.floor (δ * (n : ℝ) / (128 * Real.log (r n : ℝ)))
    set r' : ℕ := Nat.ceil (δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)))
    have hr'_ge : δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)) ≤ (r' : ℝ) := Nat.le_ceil _
    have hr'_ge8 : 8 ≤ r' := by
      have h1 : (8 : ℝ) ≤ δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have : (8 : ℝ) ≤ (r' : ℝ) := h1.trans hr'_ge
      exact_mod_cast this
    have hr'_le : (r' : ℝ) ≤ δ * (r n : ℝ) / (4 * Real.log (r n : ℝ)) := by
      have hceil : (r' : ℝ) ≤ δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1_le : (1 : ℝ) ≤ δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith [show δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)) +
        δ * (r n : ℝ) / (8 * Real.log (r n : ℝ)) =
        δ * (r n : ℝ) / (4 * Real.log (r n : ℝ)) by ring]
    have hs_max_le : (s_max : ℝ) ≤ δ * (n : ℝ) / (128 * Real.log (r n : ℝ)) :=
      Nat.floor_le (by positivity)
    let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)
    let μ := _root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)
    have : IsProbabilityMeasure μ :=
      _root_.SimpleGraph.isProbabilityMeasure_configPairingMeasure (by simpa using hev_nr)
    have hsub_ev :
        {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
          ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
            (U : Set (Fin n))).Colorable (2 * r')} ⊆
        ⋃ s ∈ Finset.Icc (2 * r' + 1) s_max,
          ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            {σ : Equiv.Perm H | r' * #S ≤
              #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
                (S : Set (Fin n))).edgeFinset} := by
      rintro σ ⟨U, hU, hnc⟩
      obtain ⟨S, hSU, hS_ge, hS_edge⟩ :=
        exists_dense_subset_of_not_colorable_induce (by omega : 1 ≤ r')
          (_root_.SimpleGraph.pairingToSimpleGraph σ) hnc
      have hS_le : #S ≤ s_max := (Finset.card_le_card hSU).trans hU
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hS_ge, hS_le⟩) ?_
      exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) hS_edge
    set A : ℝ := 2 * Real.exp 1 * ((r n : ℝ) / (r' : ℝ))
    have hA_pos : 0 < A := by
      have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
      dsimp only [A]; positivity
    have hA_ub : A ≤ (16 * Real.exp 1 / δ) * Real.log (r n : ℝ) := by
      have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
      dsimp only [A]
      rw [← mul_div_assoc, div_le_iff₀ hr'_pos]
      calc 2 * Real.exp 1 * (r n : ℝ)
          = (16 * Real.exp 1 / δ) * Real.log (r n : ℝ) *
              (δ * (r n : ℝ) / (8 * Real.log (r n : ℝ))) := by
                field_simp [hδ.ne', hlogr_pos.ne']; ring
        _ ≤ (16 * Real.exp 1 / δ) * Real.log (r n : ℝ) * (r' : ℝ) :=
              mul_le_mul_of_nonneg_left hr'_ge (by positivity)
    have hper_s : ∀ s ∈ Finset.Icc (2 * r' + 1) s_max,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          μ.real {σ : Equiv.Perm H | r' * #S ≤
            #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (S : Set (Fin n))).edgeFinset} ≤
        (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s := by
      intro s hs
      obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hs
      have hs_pos : 1 ≤ s := by omega
      have hs_pos_R : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
      have h4m : 4 * (r' * s) ≤ n * r n := by
        have hR : 4 * ((r' : ℝ) * (s : ℝ)) ≤ (n : ℝ) * (r n : ℝ) := by
          have hs_R : (s : ℝ) ≤ δ * (n : ℝ) / (128 * Real.log (r n : ℝ)) :=
            (Nat.cast_le.mpr hs_hi).trans hs_max_le
          calc 4 * ((r' : ℝ) * (s : ℝ))
              ≤ 4 * ((δ * (r n : ℝ) / (4 * Real.log (r n : ℝ))) *
                  (δ * (n : ℝ) / (128 * Real.log (r n : ℝ)))) := by gcongr
            _ = (δ ^ 2 / (128 * (Real.log (r n : ℝ)) ^ 2)) * ((n : ℝ) * (r n : ℝ)) := by ring
            _ ≤ 1 * ((n : ℝ) * (r n : ℝ)) := by
                  gcongr
                  rw [div_le_one (by positivity)]
                  have h1 : δ ^ 2 ≤ 1 := by nlinarith
                  have h2 : 1 ≤ (Real.log (r n : ℝ)) ^ 2 := by nlinarith
                  nlinarith
            _ = (n : ℝ) * (r n : ℝ) := one_mul _
        exact_mod_cast hR
      have hS_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          μ.real {σ : Equiv.Perm H | r' * #S ≤
            #((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
              (S : Set (Fin n))).edgeFinset} ≤
          (A * ((s : ℝ) / (n : ℝ))) ^ (r' * s) := by
        intro S hS
        have hSc : #S = s := (Finset.mem_powersetCard.mp hS).2
        simpa [hSc, A] using configPairingMeasure_real_card_edges_induce_ge_le
          (by omega : 1 ≤ r n) (by omega : 1 ≤ r') hev_nr S (by omega)
          (by simpa [hSc] using h4m)
      refine (Finset.sum_le_sum hS_term).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      have hchoose := nat_choose_le_exp_mul_div_pow (n := n) hs_pos
      calc (n.choose s : ℝ) * (A * ((s : ℝ) / (n : ℝ))) ^ (r' * s)
          ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (A * ((s : ℝ) / (n : ℝ))) ^ (r' * s) :=
            mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = (Real.exp 1 * (n : ℝ) / (s : ℝ) * (A * ((s : ℝ) / (n : ℝ))) ^ r') ^ s := by
            rw [pow_mul, ← mul_pow]
        _ = (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s := by
            congr 1
            have hr'_pow : ((s : ℝ) / (n : ℝ)) ^ r' =
                ((s : ℝ) / (n : ℝ)) ^ (r' - 1) * ((s : ℝ) / (n : ℝ)) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r'), pow_succ]
            rw [mul_pow, hr'_pow]
            field_simp [hs_pos_R.ne', hn_pos.ne']
    have hsum_all :
        μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
          ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
            (U : Set (Fin n))).Colorable (2 * r')} ≤
        ∑ s ∈ Finset.Icc (2 * r' + 1) s_max,
          (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s := by
      refine (measureReal_mono hsub_ev (measure_ne_top μ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ?_)
      refine Finset.sum_le_sum fun s hs ↦ ?_
      exact (measureReal_biUnion_finset_le _ _).trans (hper_s s hs)
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc (2 * r' + 1) s_max)
        (fun s ↦ s ≤ Nat.sqrt n)
        (fun s ↦ (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s)).symm
    have hlo_bound := small_subgraph_lo_sum_bound (s_max := s_max) hC hδ hn1000 hr100
      hr'_ge8 hA_pos hrl hl8 hl2n hlln hr'_ge hA_ub
    have hhi_bound := small_subgraph_hi_sum_bound hC hδ hδ_half hn1000 hr100
      hr'_ge8 hA_pos hrl hl2n hl1n hl2r hl1r hr'_ge hs_max_le hA_ub
    calc Real.exp ((r n : ℝ) ^ 2 / 4) *
            μ.real {σ : Equiv.Perm H | ∃ U : Finset (Fin n), #U ≤ s_max ∧
              ¬ ((_root_.SimpleGraph.pairingToSimpleGraph σ).induce
                (U : Set (Fin n))).Colorable (2 * r')}
        ≤ Real.exp ((r n : ℝ) ^ 2 / 4) *
            ∑ s ∈ Finset.Icc (2 * r' + 1) s_max,
              (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s :=
          mul_le_mul_of_nonneg_left hsum_all (Real.exp_pos _).le
      _ = Real.exp ((r n : ℝ) ^ 2 / 4) *
            (∑ s ∈ (Finset.Icc (2 * r' + 1) s_max).filter (fun s ↦ s ≤ Nat.sqrt n),
              (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s) +
          Real.exp ((r n : ℝ) ^ 2 / 4) *
            (∑ s ∈ (Finset.Icc (2 * r' + 1) s_max).filter (fun s ↦ ¬ s ≤ Nat.sqrt n),
              (Real.exp 1 * A ^ r' * ((s : ℝ) / (n : ℝ)) ^ (r' - 1)) ^ s) := by
          rw [hsplit, mul_add]
      _ ≤ Real.exp (-((r n : ℝ) ^ 2 / 4)) + Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 8)) :=
          add_le_add hlo_bound hhi_bound
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((r n : ℝ) ^ 2 / 4)))
      Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
    have hrR : Filter.Tendsto (fun n : ℕ ↦ (r n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hr_inf
    have hsq : Filter.Tendsto (fun n : ℕ ↦ (r n : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hrR
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4) hsq
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 8)))
      Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
    have hrt : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 8) hrt
  have hsum0 : Filter.Tendsto
      (fun n : ℕ ↦
        Real.exp (-((r n : ℝ) ^ 2 / 4)) + Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 8)))
      Filter.atTop (nhds 0) := by
    simpa using ht1.add ht2
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) hev hsum0

end SmallSubgraphDegeneracy

end PaperLib.SimpleGraph
