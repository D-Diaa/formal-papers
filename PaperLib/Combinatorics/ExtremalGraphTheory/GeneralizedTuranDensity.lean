module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.FlagAlgebra.Inducibility
public import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Generalized Turán Densities, Induced Extremal Densities, and Graph Blow-Ups

This module develops the asymptotic theory of generalized Turán numbers and balanced graph blow-ups
for finite simple graphs under standard Lean axioms:

1. **Subgraph vs. induced copy counts and double counting**: exact subset-averaging for
   `SimpleGraph.copyCount` across `m`-element vertex subsets, the universal comparison
   `H.inducedSubgraphCount G ≤ G.copyCount H`, the sharp upper bound
   `G.copyCount H ≤ (⊤ : SimpleGraph W).copyCount H * (Fintype.card V).choose (Fintype.card W)`,
   and sufficient criteria for `G.copyCount H = H.inducedSubgraphCount G` (including complete
   pattern graphs `⊤` and pentagons `cycleGraph 5` in triangle-free host graphs).
2. **Generalized Turán density (`SimpleGraph.generalizedTuranDensity`)**: one-step deletion
   inequality `(n + 1 - |W|) * ex(n + 1, H, F) ≤ (n + 1) * ex(n, H, F)`, antitonicity of the
   normalized ratios `ex(n, H, F) / n.choose |W|` on `Set.Ici |W|`, greatest-lower-bound and
   `sInf` characterizations, convergence `tendsto_generalizedTuranDensity`, asymptotic lower and
   upper bound criteria, isomorphism invariance, and specialization at `K₂` recovering
   `SimpleGraph.turanDensity`.
3. **Induced generalized Turán numbers and density (`SimpleGraph.inducedExtremalNumber`,
   `SimpleGraph.inducedTuranDensity`)**: the induced counterpart maximizing
   `H.inducedSubgraphCount G` over `F`-free graphs on `n` vertices, satisfying unconditional unit
   normalization `inducedTuranDensity H F ≤ 1` and agreeing with `generalizedTuranDensity` whenever
   every copy of `H` in `F`-free graphs is induced.
4. **Balanced graph blow-ups (`SimpleGraph.blowUp`, `SimpleGraph.blowUpFin`)**: the `n`-fold
   balanced blow-up on `V × Fin n` and its `Fin (m * n)` reindexing, preservation of `CliqueFree r`
   and `K_r`-freeness, the `n ^ |V|` lower bound on induced and unlabelled copy counts, lower bounds
   for `inducedExtremalNumber` and `generalizedExtremalNumber`, and a concrete separation witness
   showing `9 / 8 ≤ generalizedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5))` (hence strict
   separation from `inducedTuranDensity ≤ 1`).

## Main declarations

* Copy-count identities & comparisons:
  `SimpleGraph.sum_copyCount_induce_powersetCard`,
  `SimpleGraph.copyCount_le_copyCount_top_mul_choose`,
  `SimpleGraph.inducedSubgraphCount_le_copyCount`,
  `SimpleGraph.copyCount_eq_inducedSubgraphCount_of_forall_copy`,
  `SimpleGraph.copyCount_top_eq_inducedSubgraphCount`,
  `SimpleGraph.copyCount_cycleGraph_five_eq_inducedSubgraphCount`.
* Generalized Turán density:
  `SimpleGraph.generalizedExtremalNumber_succ_mul_le`,
  `SimpleGraph.antitoneOn_generalizedExtremalNumber_div_choose`,
  `SimpleGraph.generalizedTuranDensity`, `SimpleGraph.generalizedTuranDensity_def`,
  `SimpleGraph.isGLB_generalizedTuranDensity`,
  `SimpleGraph.generalizedTuranDensity_eq_csInf`,
  `SimpleGraph.tendsto_generalizedTuranDensity`,
  `SimpleGraph.generalizedTuranDensity_nonneg`,
  `SimpleGraph.generalizedTuranDensity_le_copyCount_top`,
  `SimpleGraph.generalizedTuranDensity_top_le_one`,
  `SimpleGraph.generalizedTuranDensity_le_one_of_forall_free_copy`,
  `SimpleGraph.generalizedTuranDensity_le_div_choose`,
  `SimpleGraph.le_generalizedTuranDensity_of_seq`,
  `SimpleGraph.le_generalizedTuranDensity_of_subseq`,
  `SimpleGraph.generalizedTuranDensity_le_of_eventually`,
  `SimpleGraph.generalizedTuranDensity_iso_congr`,
  `SimpleGraph.generalizedTuranDensity_top_fin_two_eq_turanDensity`.
* Induced generalized Turán numbers and density:
  `SimpleGraph.inducedExtremalNumber`, `SimpleGraph.inducedExtremalNumber_def`,
  `SimpleGraph.inducedExtremalNumber_succ_mul_le`,
  `SimpleGraph.antitoneOn_inducedExtremalNumber_div_choose`,
  `SimpleGraph.inducedTuranDensity`, `SimpleGraph.inducedTuranDensity_def`,
  `SimpleGraph.inducedTuranDensity_eq_csInf`,
  `SimpleGraph.tendsto_inducedTuranDensity`,
  `SimpleGraph.inducedTuranDensity_nonneg`,
  `SimpleGraph.inducedTuranDensity_le_one`,
  `SimpleGraph.inducedTuranDensity_le_div_choose`,
  `SimpleGraph.le_inducedTuranDensity_of_seq`,
  `SimpleGraph.le_inducedTuranDensity_of_subseq`,
  `SimpleGraph.inducedTuranDensity_le_of_eventually`,
  `SimpleGraph.inducedTuranDensity_le_generalizedTuranDensity`,
  `SimpleGraph.inducedTuranDensity_top_eq_generalizedTuranDensity`,
  `SimpleGraph.inducedTuranDensity_cycleGraph_five_top_fin_three_eq`.
* Balanced graph blow-ups & sharpness witness:
  `SimpleGraph.blowUp`, `SimpleGraph.blowUp_adj`,
  `SimpleGraph.blowUp_cliqueFree`, `SimpleGraph.blowUp_free_top`,
  `SimpleGraph.pow_le_inducedSubgraphCount_blowUp`,
  `SimpleGraph.blowUpFin`, `SimpleGraph.blowUpIsoBlowUpFin`,
  `SimpleGraph.blowUpFin_cliqueFree`, `SimpleGraph.pow_le_inducedSubgraphCount_blowUpFin`,
  `SimpleGraph.pow_le_inducedExtremalNumber_blowUp`,
  `SimpleGraph.pow_le_generalizedExtremalNumber_blowUp`,
  `SimpleGraph.one_lt_generalizedTuranDensity_pathGraph_four_top_fin_five`.
-/

public section

namespace SimpleGraph

open Filter Finset
open scoped Topology

/-! ### 1. Subgraph vs. Induced Copy Counts and Subset Double Counting -/

section CopyComparisonAndDoubleCount

private lemma natCard_iso_pos {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) := by
  have hfin : Finite (H ≃g H) :=
    Finite.of_injective (fun e : H ≃g H ↦ e.toEquiv) fun a b h ↦
      RelIso.toEquiv_injective h
  exact @Nat.card_pos (H ≃g H) ⟨Iso.refl⟩ hfin

private lemma copy_coe_injective {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) : Function.Injective f :=
  f.coe_toHom ▸ f.injective

private lemma labelledCopyCount_eq_natCard_copy {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H = Nat.card (Copy H G) := by
  rw [← card_injective_hom_eq_labelledCopyCount]
  exact Nat.card_congr
    { toFun := fun f ↦ ⟨f.1, f.2⟩
      invFun := fun f ↦ ⟨f.toHom, f.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def copyInduceEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (T : Finset V) :
    Copy H (G.induce (T : Set V)) ≃ {f : Copy H G // ∀ w, f w ∈ T} where
  toFun g :=
    ⟨(Copy.induce G (T : Set V)).comp g, fun w ↦ (g w).2⟩
  invFun f :=
    { toHom :=
        { toFun := fun w ↦ ⟨f.1 w, f.2 w⟩
          map_rel' := fun hadj ↦ f.1.toHom.map_adj hadj }
      injective' := fun _ _ h ↦ f.1.injective (congrArg Subtype.val h) }
  left_inv _ := by ext w; rfl
  right_inv _ := by ext w; rfl

/-- Exact subset-averaging identity for unlabelled subgraph copies: summing
`(G.induce T).copyCount H` over all `m`-element vertex subsets `T ⊆ V` multiplies `G.copyCount H`
by `(|V| - |W|).choose (m - |W|)` whenever `|W| ≤ m`. -/
theorem sum_copyCount_induce_powersetCard {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {m : ℕ} (hWm : Fintype.card W ≤ m) :
    ∑ T ∈ (Finset.univ : Finset V).powersetCard m, (G.induce (T : Set V)).copyCount H =
      (Fintype.card V - Fintype.card W).choose (m - Fintype.card W) * G.copyCount H := by
  classical
  have hterm : ∀ T : Finset V,
      (G.induce (T : Set V)).labelledCopyCount H =
        ∑ f : Copy H G, if Finset.univ.image f ⊆ T then 1 else 0 := by
    intro T
    rw [labelledCopyCount_eq_natCard_copy, Nat.card_congr (copyInduceEquiv G H T),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
    congr 1; ext f
    simp [Finset.image_subset_iff]
  have hlab :
      ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
        (G.induce (T : Set V)).labelledCopyCount H =
      (Fintype.card V - Fintype.card W).choose (m - Fintype.card W) *
        G.labelledCopyCount H := by
    calc
      ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
          (G.induce (T : Set V)).labelledCopyCount H
        = ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
            ∑ f : Copy H G, if Finset.univ.image f ⊆ T then 1 else 0 :=
          Finset.sum_congr rfl fun T _ ↦ hterm T
      _ = ∑ f : Copy H G,
            ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
              if Finset.univ.image f ⊆ T then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ _f : Copy H G,
            (Fintype.card V - Fintype.card W).choose (m - Fintype.card W) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hcard : (Finset.univ.image f).card = Fintype.card W := by
            rw [Finset.card_image_of_injective _ (copy_coe_injective f), Finset.card_univ]
          rw [Finset.sum_boole, Nat.cast_id,
            Finset.card_filter_powersetCard_subset (Finset.univ.image f) Finset.univ m
              (Finset.subset_univ _) (hcard.symm ▸ hWm),
            Finset.card_univ, hcard]
      _ = (Fintype.card V - Fintype.card W).choose (m - Fintype.card W) *
            G.labelledCopyCount H := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
            labelledCopyCount_eq_natCard_copy, Nat.card_eq_fintype_card]
  have hmul :
      Nat.card (H ≃g H) *
        ∑ T ∈ (Finset.univ : Finset V).powersetCard m, (G.induce (T : Set V)).copyCount H =
      Nat.card (H ≃g H) *
        ((Fintype.card V - Fintype.card W).choose (m - Fintype.card W) * G.copyCount H) := by
    rw [Finset.mul_sum]
    simp_rw [← labelledCopyCount_eq_card_iso_mul_copyCount]
    rw [hlab, labelledCopyCount_eq_card_iso_mul_copyCount, mul_left_comm]
  exact Nat.mul_left_cancel (natCard_iso_pos H) hmul

/-- Sharp universal upper bound on unlabelled subgraph copies: every `|W|`-element vertex subset of
`G` supports at most `(⊤ : SimpleGraph W).copyCount H` copies of `H`. -/
theorem copyCount_le_copyCount_top_mul_choose {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H ≤
      (⊤ : SimpleGraph W).copyCount H * (Fintype.card V).choose (Fintype.card W) := by
  have htop : (⊤ : SimpleGraph W).labelledCopyCount H = (Fintype.card W).factorial := by
    rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_top,
      Nat.card_eq_fintype_card, Nat.descFactorial_self]
  have hle : G.labelledCopyCount H ≤
      (Fintype.card W).factorial * (Fintype.card V).choose (Fintype.card W) := by
    calc
      G.labelledCopyCount H
        ≤ (Fintype.card V).descFactorial (Fintype.card W) := by
          rw [← card_injective_hom_eq_labelledCopyCount]
          simpa only [Nat.card_eq_fintype_card] using card_injective_hom_le H G
      _ = (Fintype.card W).factorial * (Fintype.card V).choose (Fintype.card W) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [htop.symm, labelledCopyCount_eq_card_iso_mul_copyCount,
    labelledCopyCount_eq_card_iso_mul_copyCount, mul_assoc] at hle
  exact (Nat.mul_le_mul_left_iff (natCard_iso_pos H)).mp hle

/-- Every induced copy of `H` in `G` is in particular an unlabelled subgraph copy of `H` in `G`. -/
theorem inducedSubgraphCount_le_copyCount {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    H.inducedSubgraphCount G ≤ G.copyCount H := by
  classical
  let indFinset : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard (Fintype.card W)).filter
      fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))
  let toCopyFun : {S : Finset V // S ∈ indFinset} × (H ≃g H) → Copy H G :=
    fun ⟨⟨S, hS⟩, σ⟩ ↦
      let e₀ : H ≃g G.induce (S : Set V) := (Finset.mem_filter.mp hS).2.some
      (Copy.induce G (S : Set V)).comp (e₀.comp σ).toCopy
  have himg : ∀ (S : Finset V) (hS : S ∈ indFinset) (σ : H ≃g H),
      Finset.univ.image (toCopyFun (⟨S, hS⟩, σ)) = S := by
    intro S hS σ
    let e₀ : H ≃g G.induce (S : Set V) := (Finset.mem_filter.mp hS).2.some
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, toCopyFun]
    refine ⟨?_, fun hv ↦ ⟨(e₀.comp σ).symm ⟨v, hv⟩, ?_⟩⟩
    · rintro ⟨w, rfl⟩
      exact ((e₀.comp σ) w).2
    · change ((e₀.comp σ) ((e₀.comp σ).symm ⟨v, hv⟩)).1 = v
      rw [(e₀.comp σ).apply_symm_apply]
  have hinj : Function.Injective toCopyFun := by
    rintro ⟨⟨S₁, hS₁⟩, σ₁⟩ ⟨⟨S₂, hS₂⟩, σ₂⟩ h
    have hS : S₁ = S₂ := by
      rw [← himg S₁ hS₁ σ₁, ← himg S₂ hS₂ σ₂, h]
    subst hS
    refine Prod.ext rfl ?_
    ext w
    have hw : toCopyFun (⟨S₁, hS₁⟩, σ₁) w = toCopyFun (⟨S₁, hS₁⟩, σ₂) w :=
      congrArg (fun f ↦ f w) h
    let e₀ : H ≃g G.induce (S₁ : Set V) := (Finset.mem_filter.mp hS₁).2.some
    have he : e₀ (σ₁ w) = e₀ (σ₂ w) := Subtype.ext hw
    exact e₀.injective he
  have hcard :
      Nat.card (H ≃g H) * H.inducedSubgraphCount G ≤ Nat.card (H ≃g H) * G.copyCount H := by
    rw [← labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_natCard_copy,
      inducedSubgraphCount_def, mul_comm]
    have hdom :
        Nat.card ({S : Finset V // S ∈ indFinset} × (H ≃g H)) =
          indFinset.card * Nat.card (H ≃g H) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← hdom]
    exact Nat.card_le_card_of_injective toCopyFun hinj
  exact (Nat.mul_le_mul_left_iff (natCard_iso_pos H)).mp hcard

/-- Whenever every injective homomorphism from `H` into `G` also reflects adjacency (so every
subgraph copy of `H` in `G` is induced), `G.copyCount H = H.inducedSubgraphCount G`. -/
theorem copyCount_eq_inducedSubgraphCount_of_forall_copy {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (hind : ∀ (f : Copy H G) ⦃u v : W⦄, G.Adj (f u) (f v) → H.Adj u v) :
    G.copyCount H = H.inducedSubgraphCount G := by
  classical
  refine le_antisymm ?_ (inducedSubgraphCount_le_copyCount H G)
  have hfinAut : Finite (H ≃g H) :=
    Finite.of_injective (fun e : H ≃g H ↦ e.toEquiv) fun _ _ h ↦
      RelIso.toEquiv_injective h
  let _ : Fintype (H ≃g H) := Fintype.ofFinite (H ≃g H)
  let indFinset : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard (Fintype.card W)).filter
      fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))
  let toCopyFun : {S : Finset V // S ∈ indFinset} × (H ≃g H) → Copy H G :=
    fun ⟨⟨S, hS⟩, σ⟩ ↦
      let e₀ : H ≃g G.induce (S : Set V) := (Finset.mem_filter.mp hS).2.some
      (Copy.induce G (S : Set V)).comp (e₀.comp σ).toCopy
  have hsurj : Function.Surjective toCopyFun := by
    intro f
    let S : Finset V := Finset.univ.image f
    let toS : W → (S : Set V) :=
      fun w ↦ ⟨f w, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ w))⟩
    have hbij : Function.Bijective toS := by
      refine ⟨fun u v h ↦ f.injective (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ ?_⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact ⟨w, rfl⟩
    let fIso : H ≃g G.induce (S : Set V) :=
      { toEquiv := Equiv.ofBijective toS hbij
        map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ hind f h, fun h ↦ f.toHom.map_adj h⟩ }
    have hS : S ∈ indFinset := by
      simp only [indFinset, S, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨by rw [Finset.card_image_of_injective _ (copy_coe_injective f), Finset.card_univ],
        ⟨fIso⟩⟩
    let e₀ : H ≃g G.induce (S : Set V) := (Finset.mem_filter.mp hS).2.some
    refine ⟨(⟨S, hS⟩, e₀.symm.comp fIso), ?_⟩
    ext w
    change (e₀ (e₀.symm (fIso w))).1 = f w
    rw [e₀.apply_symm_apply]
    rfl
  have hcard :
      Nat.card (H ≃g H) * G.copyCount H ≤ Nat.card (H ≃g H) * H.inducedSubgraphCount G := by
    rw [← labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_natCard_copy,
      inducedSubgraphCount_def, mul_comm (Nat.card (H ≃g H)) indFinset.card]
    have hdom :
        Nat.card ({S : Finset V // S ∈ indFinset} × (H ≃g H)) =
          indFinset.card * Nat.card (H ≃g H) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← hdom]
    exact Nat.card_le_card_of_surjective toCopyFun hsurj
  exact (Nat.mul_le_mul_left_iff (natCard_iso_pos H)).mp hcard

/-- Complete subgraphs are automatically induced: `G.copyCount ⊤ = ⊤.inducedSubgraphCount G`. -/
theorem copyCount_top_eq_inducedSubgraphCount {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) :
    G.copyCount (⊤ : SimpleGraph W) = (⊤ : SimpleGraph W).inducedSubgraphCount G :=
  copyCount_eq_inducedSubgraphCount_of_forall_copy fun f _ _ hadj hEq ↦
    G.ne_of_adj hadj (congrArg f hEq)

private lemma exists_common_adj_cycleGraph_five :
    ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
      ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj v w := by
  decide

/-- In any triangle-free finite graph `G`, every `5`-cycle subgraph is chordless and therefore
induced: `G.copyCount (cycleGraph 5) = (cycleGraph 5).inducedSubgraphCount G`. -/
theorem copyCount_cycleGraph_five_eq_inducedSubgraphCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hfree : G.CliqueFree 3) :
    G.copyCount (cycleGraph 5) = (cycleGraph 5).inducedSubgraphCount G := by
  classical
  refine copyCount_eq_inducedSubgraphCount_of_forall_copy fun f u v hadj ↦ ?_
  by_contra hnotadj
  have hne : u ≠ v := fun h ↦ G.ne_of_adj hadj (congrArg f h)
  obtain ⟨w, huw, hvw⟩ := exists_common_adj_cycleGraph_five u v hne hnotadj
  exact hfree {f u, f v, f w}
    (is3Clique_triple_iff.mpr ⟨hadj, f.toHom.map_adj huw, f.toHom.map_adj hvw⟩)

end CopyComparisonAndDoubleCount

/-! ### 2. Generalized Turán Density -/

section GeneralizedTuranDensity

/-- One-step vertex-deletion inequality for generalized Turán numbers:
`(n + 1 - |W|) * ex(n + 1, H, F) ≤ (n + 1) * ex(n, H, F)` whenever `|W| ≤ n`. -/
theorem generalizedExtremalNumber_succ_mul_le {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {n : ℕ} (hWn : Fintype.card W ≤ n) :
    (n + 1 - Fintype.card W) * generalizedExtremalNumber (n + 1) H F ≤
      (n + 1) * generalizedExtremalNumber n H F := by
  by_cases hex : ∃ G : SimpleGraph (Fin (n + 1)), F.Free G
  · obtain ⟨G, hGfree, hGcount⟩ := exists_free_copyCount_eq_generalizedExtremalNumber hex (H := H)
    have hsub1 : n + 1 - Fintype.card W = n - Fintype.card W + 1 := Nat.succ_sub hWn
    have hsum := sum_copyCount_induce_powersetCard G H hWn
    rw [Fintype.card_fin, hGcount, hsub1, Nat.choose_succ_self_right, ← hsub1] at hsum
    rw [← hsum]
    calc
      ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard n,
          (G.induce (T : Set (Fin (n + 1)))).copyCount H
        ≤ ∑ _T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard n,
            generalizedExtremalNumber n H F := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hcardT : Fintype.card (T : Set (Fin (n + 1))) = n := by
            simp only [Finset.coe_sort_coe, Fintype.card_coe, (Finset.mem_powersetCard.mp hT).2]
          have hTfree : F.Free (G.induce (T : Set (Fin (n + 1)))) := fun hcont ↦
            hGfree (hcont.trans ⟨Copy.induce G (T : Set (Fin (n + 1)))⟩)
          exact copyCount_le_generalizedExtremalNumber hcardT hTfree
      _ = (n + 1) * generalizedExtremalNumber n H F := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            Nat.choose_succ_self_right, smul_eq_mul]
  · have hzero : generalizedExtremalNumber (n + 1) H F = 0 := by
      rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]
      intro G hG
      exact False.elim (hex ⟨G, hG⟩)
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- Normalized generalized Turán ratios `ex(n, H, F) / n.choose |W|` are antitone for
`n ≥ |W|`. -/
theorem antitoneOn_generalizedExtremalNumber_div_choose {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    AntitoneOn
      (fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ))
      (Set.Ici (Fintype.card W)) := by
  refine antitoneOn_nat_Ici_of_succ_le fun n hn ↦ ?_
  have hpos_n : (0 : ℝ) < (n.choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hpos_succ : (0 : ℝ) < ((n + 1).choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hn.trans (Nat.le_succ n)))
  rw [div_le_div_iff₀ hpos_succ hpos_n]
  have hsub1 : n + 1 - Fintype.card W = n - Fintype.card W + 1 := Nat.succ_sub hn
  have hchoose :
      (n + 1) * n.choose (Fintype.card W) =
        (n + 1).choose (Fintype.card W) * (n + 1 - Fintype.card W) := by
    have hm := Nat.choose_mul hn (n := n + 1)
    rw [Nat.choose_succ_self_right, hsub1, Nat.choose_succ_self_right, ← hsub1] at hm
    exact hm
  have hnat :
      (n + 1 - Fintype.card W) *
        (generalizedExtremalNumber (n + 1) H F * n.choose (Fintype.card W)) ≤
      (n + 1 - Fintype.card W) *
        (generalizedExtremalNumber n H F * (n + 1).choose (Fintype.card W)) := by
    calc
      (n + 1 - Fintype.card W) *
          (generalizedExtremalNumber (n + 1) H F * n.choose (Fintype.card W))
        = (n + 1 - Fintype.card W) * generalizedExtremalNumber (n + 1) H F *
            n.choose (Fintype.card W) := (mul_assoc _ _ _).symm
      _ ≤ (n + 1) * generalizedExtremalNumber n H F * n.choose (Fintype.card W) :=
          Nat.mul_le_mul_right _ (generalizedExtremalNumber_succ_mul_le H F hn)
      _ = (n + 1) * n.choose (Fintype.card W) * generalizedExtremalNumber n H F := by ring
      _ = (n + 1).choose (Fintype.card W) * (n + 1 - Fintype.card W) *
            generalizedExtremalNumber n H F := by rw [hchoose]
      _ = (n + 1 - Fintype.card W) *
            (generalizedExtremalNumber n H F * (n + 1).choose (Fintype.card W)) := by ring
  have hpos_diff : 0 < n + 1 - Fintype.card W := by omega
  exact_mod_cast (Nat.mul_le_mul_left_iff hpos_diff).mp hnat

/-- The **generalized Turán density** `π(H, F)` of a finite target graph `H` with respect to a
forbidden graph `F`, defined as the limit of `ex(n, H, F) / n.choose |W|` as `n → ∞`. -/
noncomputable def generalizedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ))

/-- Definitional unfolding of `SimpleGraph.generalizedTuranDensity`. -/
theorem generalizedTuranDensity_def {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    generalizedTuranDensity H F =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) := by
  rfl

private lemma bddBelow_image_generalizedExtremalNumber_div_choose {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    BddBelow
      ((fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) ''
        Set.Ici (Fintype.card W)) :=
  ⟨0, by rintro _ ⟨n, _, rfl⟩; positivity⟩

/-- `generalizedTuranDensity H F` is the greatest lower bound of the normalized extremal ratios
`ex(n, H, F) / n.choose |W|` for `n ≥ |W|`. -/
theorem isGLB_generalizedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    IsGLB
      ((fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) ''
        Set.Ici (Fintype.card W))
      (generalizedTuranDensity H F) := by
  have hbdd := bddBelow_image_generalizedExtremalNumber_div_choose H F
  have htend := Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_generalizedExtremalNumber_div_choose H F) hbdd
  rw [generalizedTuranDensity_def, htend.limUnder_eq]
  exact Real.isGLB_of_tendsto_antitoneOn_bddBelow_nat_Ici htend
    (antitoneOn_generalizedExtremalNumber_div_choose H F) hbdd

/-- Infimum characterization of `SimpleGraph.generalizedTuranDensity`. -/
theorem generalizedTuranDensity_eq_csInf {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    generalizedTuranDensity H F =
      sInf
        ((fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) ''
          Set.Ici (Fintype.card W)) := by
  have h := isGLB_generalizedTuranDensity H F
  exact (h.csInf_eq h.nonempty).symm

/-- Convergence theorem for generalized Turán density: `ex(n, H, F) / n.choose |W|` converges to
`generalizedTuranDensity H F` as `n → ∞`. -/
theorem tendsto_generalizedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    Tendsto
      (fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ))
      atTop (𝓝 (generalizedTuranDensity H F)) := by
  have htend := Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_generalizedExtremalNumber_div_choose H F)
    (bddBelow_image_generalizedExtremalNumber_div_choose H F)
  rwa [generalizedTuranDensity_eq_csInf]

/-- Generalized Turán density is nonnegative. -/
theorem generalizedTuranDensity_nonneg {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    0 ≤ generalizedTuranDensity H F := by
  rw [generalizedTuranDensity_eq_csInf]
  refine le_csInf (Set.Nonempty.image _ Set.nonempty_Ici) ?_
  rintro _ ⟨n, _, rfl⟩
  positivity

/-- For every `n ≥ |W|`, `generalizedTuranDensity H F` is bounded above by the finite ratio
`ex(n, H, F) / n.choose |W|`. -/
theorem generalizedTuranDensity_le_div_choose {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {n : ℕ} (hn : Fintype.card W ≤ n) :
    generalizedTuranDensity H F ≤
      (generalizedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ) := by
  rw [generalizedTuranDensity_eq_csInf]
  exact csInf_le (bddBelow_image_generalizedExtremalNumber_div_choose H F) ⟨n, hn, rfl⟩

/-- Sharp universal upper bound on `generalizedTuranDensity H F`: at most
`(⊤ : SimpleGraph W).copyCount H`. -/
theorem generalizedTuranDensity_le_copyCount_top {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    generalizedTuranDensity H F ≤ ((⊤ : SimpleGraph W).copyCount H : ℝ) := by
  refine (generalizedTuranDensity_le_div_choose H F le_rfl).trans ?_
  have hpos : (0 : ℝ) < ((Fintype.card W).choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos le_rfl)
  rw [div_le_iff₀ hpos]
  have hex :
      generalizedExtremalNumber (Fintype.card W) H F ≤
        (⊤ : SimpleGraph W).copyCount H * (Fintype.card W).choose (Fintype.card W) := by
    rw [generalizedExtremalNumber_le_iff]
    intro G _
    simpa only [Fintype.card_fin] using copyCount_le_copyCount_top_mul_choose G H
  exact_mod_cast hex

/-- Whenever every copy of `H` in every `F`-free finite graph is induced,
`generalizedTuranDensity H F ≤ 1`. -/
theorem generalizedTuranDensity_le_one_of_forall_free_copy {W U : Type*} [Fintype W]
    {H : SimpleGraph W} {F : SimpleGraph U}
    (hind : ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), F.Free G →
      ∀ (f : Copy H G) ⦃u v : W⦄, G.Adj (f u) (f v) → H.Adj u v) :
    generalizedTuranDensity H F ≤ 1 := by
  refine (generalizedTuranDensity_le_div_choose H F le_rfl).trans ?_
  have hpos : (0 : ℝ) < ((Fintype.card W).choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos le_rfl)
  rw [div_le_one hpos]
  have hex :
      generalizedExtremalNumber (Fintype.card W) H F ≤
        (Fintype.card W).choose (Fintype.card W) := by
    rw [generalizedExtremalNumber_le_iff]
    intro G hG
    rw [copyCount_eq_inducedSubgraphCount_of_forall_copy (hind G hG)]
    simpa only [Fintype.card_fin] using inducedSubgraphCount_le_choose H G
  exact_mod_cast hex

/-- For any complete target graph `⊤ : SimpleGraph W`, `generalizedTuranDensity ⊤ F ≤ 1`. -/
theorem generalizedTuranDensity_top_le_one {W U : Type*} [Fintype W] (F : SimpleGraph U) :
    generalizedTuranDensity (⊤ : SimpleGraph W) F ≤ 1 := by
  refine generalizedTuranDensity_le_one_of_forall_free_copy ?_
  intro n G _ f u v hadj hEq
  exact G.ne_of_adj hadj (congrArg f hEq)

/-- Sequential lower-bound criterion for `generalizedTuranDensity`: if `(G k)` is an eventually
`F`-free sequence of finite graphs with `|V k| → ∞` whose normalized `H`-copy counts converge to
`c`, then `c ≤ generalizedTuranDensity H F`. -/
theorem le_generalizedTuranDensity_of_seq {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U)
    {V : ℕ → Type*} [∀ k, Fintype (V k)] (G : ∀ k, SimpleGraph (V k)) {c : ℝ}
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (hfree : ∀ᶠ k in atTop, F.Free (G k))
    (hdens : Tendsto
      (fun k ↦ ((G k).copyCount H : ℝ) / ((Fintype.card (V k)).choose (Fintype.card W) : ℝ))
      atTop (𝓝 c)) :
    c ≤ generalizedTuranDensity H F := by
  refine le_of_tendsto_of_tendsto hdens
    ((tendsto_generalizedTuranDensity H F).comp hcard) ?_
  filter_upwards [hfree] with k hk
  dsimp only [Function.comp_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (copyCount_le_generalizedExtremalNumber (H := H) rfl hk)

/-- Subsequence lower-bound criterion for `generalizedTuranDensity`: if `n k → ∞` and
`c ≤ ex(n k, H, F) / (n k).choose |W|` eventually, then `c ≤ generalizedTuranDensity H F`. -/
theorem le_generalizedTuranDensity_of_subseq {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {n : ℕ → ℕ} {c : ℝ}
    (hn : Tendsto n atTop atTop)
    (hle : ∀ᶠ k in atTop,
      c ≤ (generalizedExtremalNumber (n k) H F : ℝ) / ((n k).choose (Fintype.card W) : ℝ)) :
    c ≤ generalizedTuranDensity H F :=
  ge_of_tendsto ((tendsto_generalizedTuranDensity H F).comp hn) hle

/-- Asymptotic upper-bound criterion for `generalizedTuranDensity`: if `0 ≤ c` and every
sufficiently large `F`-free graph on `Fin n` has normalized `H`-copy count at most `c`, then
`generalizedTuranDensity H F ≤ c`. -/
theorem generalizedTuranDensity_le_of_eventually {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), F.Free G →
      (G.copyCount H : ℝ) / (n.choose (Fintype.card W) : ℝ) ≤ c) :
    generalizedTuranDensity H F ≤ c := by
  refine le_of_tendsto (tendsto_generalizedTuranDensity H F) ?_
  filter_upwards [h] with n hn
  by_cases hex : ∃ G : SimpleGraph (Fin n), F.Free G
  · obtain ⟨G, hGfree, hGcount⟩ := exists_free_copyCount_eq_generalizedExtremalNumber hex (H := H)
    simpa only [hGcount] using hn G hGfree
  · have hzero : generalizedExtremalNumber n H F = 0 := by
      rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]
      intro G hG
      exact False.elim (hex ⟨G, hG⟩)
    simpa only [hzero, Nat.cast_zero, zero_div] using hc

/-- Graph isomorphisms on the target and forbidden graphs preserve `generalizedTuranDensity`. -/
theorem generalizedTuranDensity_iso_congr {W₁ W₂ U₁ U₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    generalizedTuranDensity H₁ F₁ = generalizedTuranDensity H₂ F₂ := by
  rw [generalizedTuranDensity_eq_csInf, generalizedTuranDensity_eq_csInf,
    Fintype.card_congr eH.toEquiv]
  refine congrArg sInf (Set.image_congr fun n _ ↦ ?_)
  rw [generalizedExtremalNumber_iso_congr eH eF]

/-- Counting copies of `K₂` (`⊤ : SimpleGraph (Fin 2)`) recovers the classical Turán density:
`generalizedTuranDensity ⊤ F = turanDensity F`. -/
theorem generalizedTuranDensity_top_fin_two_eq_turanDensity {U : Type*} (F : SimpleGraph U) :
    generalizedTuranDensity (⊤ : SimpleGraph (Fin 2)) F = turanDensity F := by
  rw [generalizedTuranDensity_eq_csInf, turanDensity_eq_csInf, Fintype.card_fin]
  refine congrArg sInf ?_
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq,
    generalizedExtremalNumber_top_fin_two_eq_extremalNumber]

end GeneralizedTuranDensity

/-! ### 3. Induced Generalized Turán Numbers and Density -/

section InducedGeneralizedTuran

/-- The **induced generalized Turán number** `ex_ind(n, H, F)`: the maximum number of induced
copies (`H.inducedSubgraphCount G`) of a finite target graph `H` in an `F`-free simple graph `G`
on `n` vertices (`0` if no `F`-free simple graph on `n` vertices exists). -/
noncomputable def inducedExtremalNumber (n : ℕ) {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ H.inducedSubgraphCount G = m}

/-- Definitional unfolding of `SimpleGraph.inducedExtremalNumber`. -/
theorem inducedExtremalNumber_def (n : ℕ) {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedExtremalNumber n H F =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ H.inducedSubgraphCount G = m} := by
  rfl

private lemma bddAbove_inducedExtremalSet (n : ℕ) {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ H.inducedSubgraphCount G = m} :=
  ⟨n.choose (Fintype.card W), by
    rintro _ ⟨G, -, rfl⟩
    simpa only [Fintype.card_fin] using inducedSubgraphCount_le_choose H G⟩

/-- Any `F`-free simple graph on `n` vertices has at most `inducedExtremalNumber n H F` induced
copies of `H`. -/
theorem inducedSubgraphCount_le_inducedExtremalNumber {n : ℕ} {W U V : Type*}
    [Fintype W] [Fintype V] {H : SimpleGraph W} {F : SimpleGraph U} {G : SimpleGraph V}
    (hc : Fintype.card V = n) (hF : F.Free G) :
    H.inducedSubgraphCount G ≤ inducedExtremalNumber n H F := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc).toEmbedding := Iso.map _ G
  rw [inducedSubgraphCount_congr .refl iso]
  exact le_csSup (bddAbove_inducedExtremalSet n H F) ⟨_, (free_congr .refl iso).mp hF, rfl⟩

/-- Upper-bound characterization of `inducedExtremalNumber n H F` over `Fin n`. -/
theorem inducedExtremalNumber_le_iff {n m : ℕ} {W U : Type*} [Fintype W]
    {H : SimpleGraph W} {F : SimpleGraph U} :
    inducedExtremalNumber n H F ≤ m ↔
      ∀ G : SimpleGraph (Fin n), F.Free G → H.inducedSubgraphCount G ≤ m := by
  refine ⟨fun h G hF ↦ (inducedSubgraphCount_le_inducedExtremalNumber
    (Fintype.card_fin n) hF).trans h, fun h ↦ ?_⟩
  rw [inducedExtremalNumber_def]
  let s := {k : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ H.inducedSubgraphCount G = k}
  change sSup s ≤ m
  by_cases hne : s.Nonempty
  · exact csSup_le hne fun _ ⟨G, hF, hk⟩ ↦ hk ▸ h G hF
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le m

/-- Whenever at least one `F`-free graph on `Fin n` exists, `inducedExtremalNumber n H F` is
attained on `Fin n`. -/
theorem exists_free_inducedSubgraphCount_eq_inducedExtremalNumber
    {n : ℕ} {W U : Type*} [Fintype W] {H : SimpleGraph W} {F : SimpleGraph U}
    (hex : ∃ G : SimpleGraph (Fin n), F.Free G) :
    ∃ G : SimpleGraph (Fin n),
      F.Free G ∧ H.inducedSubgraphCount G = inducedExtremalNumber n H F := by
  obtain ⟨G₀, hG₀⟩ := hex
  exact Nat.sSup_mem
    (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ H.inducedSubgraphCount G = m})
    ⟨H.inducedSubgraphCount G₀, G₀, hG₀, rfl⟩
    (bddAbove_inducedExtremalSet n H F)

/-- Every `inducedExtremalNumber n H F` is bounded above by `n.choose |W|`. -/
theorem inducedExtremalNumber_le_choose (n : ℕ) {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedExtremalNumber n H F ≤ n.choose (Fintype.card W) := by
  rw [inducedExtremalNumber_le_iff]
  intro G _
  simpa only [Fintype.card_fin] using inducedSubgraphCount_le_choose H G

/-- `inducedExtremalNumber n H F ≤ generalizedExtremalNumber n H F` for all `n`, `H`, and `F`. -/
theorem inducedExtremalNumber_le_generalizedExtremalNumber (n : ℕ) {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedExtremalNumber n H F ≤ generalizedExtremalNumber n H F := by
  rw [inducedExtremalNumber_le_iff]
  intro G hF
  exact (inducedSubgraphCount_le_copyCount H G).trans
    (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hF)

/-- Whenever every copy of `H` in every `F`-free graph on `Fin n` is induced,
`inducedExtremalNumber n H F = generalizedExtremalNumber n H F`. -/
theorem inducedExtremalNumber_eq_generalizedExtremalNumber_of_forall_free_copy
    {n : ℕ} {W U : Type*} [Fintype W] {H : SimpleGraph W} {F : SimpleGraph U}
    (hind : ∀ G : SimpleGraph (Fin n), F.Free G →
      ∀ (f : Copy H G) ⦃u v : W⦄, G.Adj (f u) (f v) → H.Adj u v) :
    inducedExtremalNumber n H F = generalizedExtremalNumber n H F := by
  refine le_antisymm (inducedExtremalNumber_le_generalizedExtremalNumber n H F) ?_
  rw [generalizedExtremalNumber_le_iff]
  intro G hF
  rw [copyCount_eq_inducedSubgraphCount_of_forall_copy (hind G hF)]
  exact inducedSubgraphCount_le_inducedExtremalNumber (Fintype.card_fin n) hF

/-- One-step deletion inequality for `inducedExtremalNumber`:
`(n + 1 - |W|) * ex_ind(n + 1, H, F) ≤ (n + 1) * ex_ind(n, H, F)` whenever `|W| ≤ n`. -/
theorem inducedExtremalNumber_succ_mul_le {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {n : ℕ} (hWn : Fintype.card W ≤ n) :
    (n + 1 - Fintype.card W) * inducedExtremalNumber (n + 1) H F ≤
      (n + 1) * inducedExtremalNumber n H F := by
  by_cases hex : ∃ G : SimpleGraph (Fin (n + 1)), F.Free G
  · obtain ⟨G, hGfree, hGcount⟩ :=
      exists_free_inducedSubgraphCount_eq_inducedExtremalNumber hex (H := H)
    have hsub1 : n + 1 - Fintype.card W = n - Fintype.card W + 1 := Nat.succ_sub hWn
    have hsum := sum_inducedSubgraphCount_induce_powersetCard H G hWn
    rw [Fintype.card_fin, hGcount, hsub1, Nat.choose_succ_self_right, ← hsub1] at hsum
    rw [← hsum]
    calc
      ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard n,
          H.inducedSubgraphCount (G.induce (T : Set (Fin (n + 1))))
        ≤ ∑ _T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard n,
            inducedExtremalNumber n H F := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hcardT : Fintype.card (T : Set (Fin (n + 1))) = n := by
            simp only [Finset.coe_sort_coe, Fintype.card_coe, (Finset.mem_powersetCard.mp hT).2]
          have hTfree : F.Free (G.induce (T : Set (Fin (n + 1)))) := fun hcont ↦
            hGfree (hcont.trans ⟨Copy.induce G (T : Set (Fin (n + 1)))⟩)
          exact inducedSubgraphCount_le_inducedExtremalNumber hcardT hTfree
      _ = (n + 1) * inducedExtremalNumber n H F := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            Nat.choose_succ_self_right, smul_eq_mul]
  · have hzero : inducedExtremalNumber (n + 1) H F = 0 := by
      rw [← Nat.le_zero, inducedExtremalNumber_le_iff]
      intro G hG
      exact False.elim (hex ⟨G, hG⟩)
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- Normalized induced extremal ratios `ex_ind(n, H, F) / n.choose |W|` are antitone on
`Set.Ici |W|`. -/
theorem antitoneOn_inducedExtremalNumber_div_choose {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    AntitoneOn
      (fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ))
      (Set.Ici (Fintype.card W)) := by
  refine antitoneOn_nat_Ici_of_succ_le fun n hn ↦ ?_
  have hpos_n : (0 : ℝ) < (n.choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hpos_succ : (0 : ℝ) < ((n + 1).choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hn.trans (Nat.le_succ n)))
  rw [div_le_div_iff₀ hpos_succ hpos_n]
  have hsub1 : n + 1 - Fintype.card W = n - Fintype.card W + 1 := Nat.succ_sub hn
  have hchoose :
      (n + 1) * n.choose (Fintype.card W) =
        (n + 1).choose (Fintype.card W) * (n + 1 - Fintype.card W) := by
    have hm := Nat.choose_mul hn (n := n + 1)
    rw [Nat.choose_succ_self_right, hsub1, Nat.choose_succ_self_right, ← hsub1] at hm
    exact hm
  have hnat :
      (n + 1 - Fintype.card W) *
        (inducedExtremalNumber (n + 1) H F * n.choose (Fintype.card W)) ≤
      (n + 1 - Fintype.card W) *
        (inducedExtremalNumber n H F * (n + 1).choose (Fintype.card W)) := by
    calc
      (n + 1 - Fintype.card W) *
          (inducedExtremalNumber (n + 1) H F * n.choose (Fintype.card W))
        = (n + 1 - Fintype.card W) * inducedExtremalNumber (n + 1) H F *
            n.choose (Fintype.card W) := (mul_assoc _ _ _).symm
      _ ≤ (n + 1) * inducedExtremalNumber n H F * n.choose (Fintype.card W) :=
          Nat.mul_le_mul_right _ (inducedExtremalNumber_succ_mul_le H F hn)
      _ = (n + 1) * n.choose (Fintype.card W) * inducedExtremalNumber n H F := by ring
      _ = (n + 1).choose (Fintype.card W) * (n + 1 - Fintype.card W) *
            inducedExtremalNumber n H F := by rw [hchoose]
      _ = (n + 1 - Fintype.card W) *
            (inducedExtremalNumber n H F * (n + 1).choose (Fintype.card W)) := by ring
  have hpos_diff : 0 < n + 1 - Fintype.card W := by omega
  exact_mod_cast (Nat.mul_le_mul_left_iff hpos_diff).mp hnat

/-- The **induced generalized Turán density** `π_ind(H, F)`: the limiting maximum induced subgraph
density of a finite target graph `H` over `F`-free graphs as the vertex count tends to `∞`. -/
noncomputable def inducedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ))

/-- Definitional unfolding of `SimpleGraph.inducedTuranDensity`. -/
theorem inducedTuranDensity_def {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedTuranDensity H F =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) := by
  rfl

private lemma bddBelow_image_inducedExtremalNumber_div_choose {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    BddBelow
      ((fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) ''
        Set.Ici (Fintype.card W)) :=
  ⟨0, by rintro _ ⟨n, _, rfl⟩; positivity⟩

/-- `inducedTuranDensity H F` is the greatest lower bound of
`inducedExtremalNumber n H F / n.choose |W|` over `n ≥ |W|`. -/
theorem isGLB_inducedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    IsGLB
      ((fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) ''
        Set.Ici (Fintype.card W))
      (inducedTuranDensity H F) := by
  have hbdd := bddBelow_image_inducedExtremalNumber_div_choose H F
  have htend := Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_inducedExtremalNumber_div_choose H F) hbdd
  rw [inducedTuranDensity_def, htend.limUnder_eq]
  exact Real.isGLB_of_tendsto_antitoneOn_bddBelow_nat_Ici htend
    (antitoneOn_inducedExtremalNumber_div_choose H F) hbdd

/-- Infimum characterization of `SimpleGraph.inducedTuranDensity`. -/
theorem inducedTuranDensity_eq_csInf {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedTuranDensity H F =
      sInf
        ((fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ)) ''
          Set.Ici (Fintype.card W)) := by
  have h := isGLB_inducedTuranDensity H F
  exact (h.csInf_eq h.nonempty).symm

/-- Convergence theorem for `SimpleGraph.inducedTuranDensity`. -/
theorem tendsto_inducedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    Tendsto
      (fun n : ℕ ↦ (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ))
      atTop (𝓝 (inducedTuranDensity H F)) := by
  have htend := Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_inducedExtremalNumber_div_choose H F)
    (bddBelow_image_inducedExtremalNumber_div_choose H F)
  rwa [inducedTuranDensity_eq_csInf]

/-- Induced generalized Turán density is nonnegative. -/
theorem inducedTuranDensity_nonneg {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    0 ≤ inducedTuranDensity H F := by
  rw [inducedTuranDensity_eq_csInf]
  refine le_csInf (Set.Nonempty.image _ Set.nonempty_Ici) ?_
  rintro _ ⟨n, _, rfl⟩
  positivity

/-- For every `n ≥ |W|`, `inducedTuranDensity H F ≤ ex_ind(n, H, F) / n.choose |W|`. -/
theorem inducedTuranDensity_le_div_choose {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {n : ℕ} (hn : Fintype.card W ≤ n) :
    inducedTuranDensity H F ≤
      (inducedExtremalNumber n H F : ℝ) / (n.choose (Fintype.card W) : ℝ) := by
  rw [inducedTuranDensity_eq_csInf]
  exact csInf_le (bddBelow_image_inducedExtremalNumber_div_choose H F) ⟨n, hn, rfl⟩

/-- Unconditional unit upper bound: `inducedTuranDensity H F ≤ 1` for all finite target graphs `H`
and forbidden graphs `F`. -/
theorem inducedTuranDensity_le_one {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedTuranDensity H F ≤ 1 := by
  refine (inducedTuranDensity_le_div_choose H F le_rfl).trans ?_
  have hpos : (0 : ℝ) < ((Fintype.card W).choose (Fintype.card W) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos le_rfl)
  rw [div_le_one hpos]
  exact_mod_cast inducedExtremalNumber_le_choose (Fintype.card W) H F

/-- Sequential lower-bound criterion for `inducedTuranDensity`. -/
theorem le_inducedTuranDensity_of_seq {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U)
    {V : ℕ → Type*} [∀ k, Fintype (V k)] (G : ∀ k, SimpleGraph (V k)) {c : ℝ}
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (hfree : ∀ᶠ k in atTop, F.Free (G k))
    (hdens : Tendsto (fun k ↦ H.inducedSubgraphDensity (G k)) atTop (𝓝 c)) :
    c ≤ inducedTuranDensity H F := by
  refine le_of_tendsto_of_tendsto hdens
    ((tendsto_inducedTuranDensity H F).comp hcard) ?_
  filter_upwards [hfree] with k hk
  dsimp only [Function.comp_apply]
  rw [inducedSubgraphDensity_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (inducedSubgraphCount_le_inducedExtremalNumber (H := H) rfl hk)

/-- Subsequence lower-bound criterion for `inducedTuranDensity`. -/
theorem le_inducedTuranDensity_of_subseq {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {n : ℕ → ℕ} {c : ℝ}
    (hn : Tendsto n atTop atTop)
    (hle : ∀ᶠ k in atTop,
      c ≤ (inducedExtremalNumber (n k) H F : ℝ) / ((n k).choose (Fintype.card W) : ℝ)) :
    c ≤ inducedTuranDensity H F :=
  ge_of_tendsto ((tendsto_inducedTuranDensity H F).comp hn) hle

/-- Asymptotic upper-bound criterion for `inducedTuranDensity`. -/
theorem inducedTuranDensity_le_of_eventually {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), F.Free G →
      H.inducedSubgraphDensity G ≤ c) :
    inducedTuranDensity H F ≤ c := by
  refine le_of_tendsto (tendsto_inducedTuranDensity H F) ?_
  filter_upwards [h] with n hn
  by_cases hex : ∃ G : SimpleGraph (Fin n), F.Free G
  · obtain ⟨G, hGfree, hGcount⟩ :=
      exists_free_inducedSubgraphCount_eq_inducedExtremalNumber hex (H := H)
    have hG := hn G hGfree
    rwa [inducedSubgraphDensity_def, Fintype.card_fin, hGcount] at hG
  · have hzero : inducedExtremalNumber n H F = 0 := by
      rw [← Nat.le_zero, inducedExtremalNumber_le_iff]
      intro G hG
      exact False.elim (hex ⟨G, hG⟩)
    simpa only [hzero, Nat.cast_zero, zero_div] using hc

/-- Graph isomorphisms on the target and forbidden graphs preserve `inducedTuranDensity`. -/
theorem inducedTuranDensity_iso_congr {W₁ W₂ U₁ U₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    inducedTuranDensity H₁ F₁ = inducedTuranDensity H₂ F₂ := by
  have hext : ∀ n : ℕ, inducedExtremalNumber n H₁ F₁ = inducedExtremalNumber n H₂ F₂ := by
    intro n
    rw [inducedExtremalNumber_def, inducedExtremalNumber_def]
    congr 1; ext m
    exact exists_congr fun G ↦ and_congr (free_congr eF .refl)
      (by rw [inducedSubgraphCount_congr eH (.refl : G ≃g G)])
  rw [inducedTuranDensity_eq_csInf, inducedTuranDensity_eq_csInf,
    Fintype.card_congr eH.toEquiv]
  refine congrArg sInf (Set.image_congr fun n _ ↦ ?_)
  rw [hext n]

/-- `inducedTuranDensity H F ≤ generalizedTuranDensity H F` for all finite target graphs `H` and
forbidden graphs `F`. -/
theorem inducedTuranDensity_le_generalizedTuranDensity {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) :
    inducedTuranDensity H F ≤ generalizedTuranDensity H F := by
  refine le_of_tendsto_of_tendsto (tendsto_inducedTuranDensity H F)
    (tendsto_generalizedTuranDensity H F)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast inducedExtremalNumber_le_generalizedExtremalNumber n H F

/-- Whenever every copy of `H` in every `F`-free finite graph is induced,
`inducedTuranDensity H F = generalizedTuranDensity H F`. -/
theorem inducedTuranDensity_eq_generalizedTuranDensity_of_forall_free_copy
    {W U : Type*} [Fintype W] {H : SimpleGraph W} {F : SimpleGraph U}
    (hind : ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), F.Free G →
      ∀ (f : Copy H G) ⦃u v : W⦄, G.Adj (f u) (f v) → H.Adj u v) :
    inducedTuranDensity H F = generalizedTuranDensity H F := by
  rw [inducedTuranDensity_eq_csInf, generalizedTuranDensity_eq_csInf]
  refine congrArg sInf (Set.image_congr fun n _ ↦ ?_)
  rw [inducedExtremalNumber_eq_generalizedExtremalNumber_of_forall_free_copy (hind (n := n))]

/-- For complete target graphs `⊤ : SimpleGraph W`, induced and uninduced generalized Turán
densities coincide. -/
@[simp]
theorem inducedTuranDensity_top_eq_generalizedTuranDensity {W U : Type*} [Fintype W]
    (F : SimpleGraph U) :
    inducedTuranDensity (⊤ : SimpleGraph W) F = generalizedTuranDensity (⊤ : SimpleGraph W) F := by
  refine inducedTuranDensity_eq_generalizedTuranDensity_of_forall_free_copy ?_
  intro n G _ f u v hadj hEq
  exact G.ne_of_adj hadj (congrArg f hEq)

/-- Specialization of `inducedTuranDensity` at `K₂` (`⊤ : SimpleGraph (Fin 2)`) recovers
`turanDensity F`. -/
theorem inducedTuranDensity_top_fin_two_eq_turanDensity {U : Type*} (F : SimpleGraph U) :
    inducedTuranDensity (⊤ : SimpleGraph (Fin 2)) F = turanDensity F := by
  rw [inducedTuranDensity_top_eq_generalizedTuranDensity,
    generalizedTuranDensity_top_fin_two_eq_turanDensity]

/-- For the Erdős pentagon problem (`H = cycleGraph 5`, `F = ⊤ : SimpleGraph (Fin 3)`), induced
and uninduced generalized Turán numbers coincide for every `n`. -/
theorem inducedExtremalNumber_cycleGraph_five_top_fin_three_eq (n : ℕ) :
    inducedExtremalNumber n (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) =
      generalizedExtremalNumber n (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) := by
  refine le_antisymm
    (inducedExtremalNumber_le_generalizedExtremalNumber n _ _) ?_
  rw [generalizedExtremalNumber_le_iff]
  intro G hF
  have hcf : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr hF
  rw [copyCount_cycleGraph_five_eq_inducedSubgraphCount hcf]
  exact inducedSubgraphCount_le_inducedExtremalNumber (Fintype.card_fin n) hF

/-- For the Erdős pentagon problem (`H = cycleGraph 5`, `F = ⊤ : SimpleGraph (Fin 3)`), induced
and uninduced generalized Turán densities coincide. -/
theorem inducedTuranDensity_cycleGraph_five_top_fin_three_eq :
    inducedTuranDensity (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) =
      generalizedTuranDensity (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) := by
  rw [inducedTuranDensity_eq_csInf, generalizedTuranDensity_eq_csInf]
  refine congrArg sInf (Set.image_congr fun n _ ↦ ?_)
  rw [inducedExtremalNumber_cycleGraph_five_top_fin_three_eq]

end InducedGeneralizedTuran

/-! ### 4. Balanced Graph Blow-Ups and Extremal Lower Bounds -/

section BlowUp

/-- The balanced `n`-fold blow-up of a simple graph `G` on `V`, with vertex set `V × Fin n`, where
`(v, i)` and `(w, j)` are adjacent iff `G.Adj v w` (in particular, each fiber `{v} × Fin n` is an
independent set). -/
def blowUp {V : Type*} (G : SimpleGraph V) (n : ℕ) : SimpleGraph (V × Fin n) where
  Adj v w := G.Adj v.1 w.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.ne_of_adj h rfl⟩

/-- Definitional characterization of `SimpleGraph.blowUp` via `SimpleGraph.comap Prod.fst`. -/
theorem blowUp_def {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    blowUp G n = G.comap Prod.fst := by
  ext v w; rfl

@[simp, grind =]
lemma blowUp_adj {V : Type*} (G : SimpleGraph V) (n : ℕ) (v w : V × Fin n) :
    (blowUp G n).Adj v w ↔ G.Adj v.1 w.1 := by
  rfl

/-- Decidable adjacency on `SimpleGraph.blowUp`. -/
instance instDecidableRelBlowUpAdj {V : Type*} (G : SimpleGraph V) (n : ℕ)
    [DecidableRel G.Adj] : DecidableRel (blowUp G n).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (G.Adj v.1 w.1))

/-- Balanced blow-ups preserve `r`-clique-freeness: projecting an `r`-clique in `blowUp G n` onto
its first coordinates is injective (fibers are independent) and produces an `r`-clique in `G`. -/
theorem blowUp_cliqueFree {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hfree : G.CliqueFree r) (n : ℕ) :
    (blowUp G n).CliqueFree r := by
  classical
  intro s hs
  have hinj : (s : Set (V × Fin n)).InjOn Prod.fst := by
    intro u hu v hv heq
    by_contra hne
    have hadj : G.Adj u.1 v.1 := hs.isClique hu hv hne
    exact G.ne_of_adj hadj heq
  have hclq : G.IsClique (s.image Prod.fst : Set V) := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact hs.isClique hu hv fun huv ↦ hab (congrArg Prod.fst huv)
  exact hfree (s.image Prod.fst)
    ⟨hclq, by rw [Finset.card_image_of_injOn hinj, hs.card_eq]⟩

/-- `K_r`-free reformulation of `SimpleGraph.blowUp_cliqueFree`. -/
theorem blowUp_free_top {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hfree : (⊤ : SimpleGraph (Fin r)).Free G) (n : ℕ) :
    (⊤ : SimpleGraph (Fin r)).Free (blowUp G n) :=
  cliqueFree_iff_free_top_fin.mp (blowUp_cliqueFree (cliqueFree_iff_free_top_fin.mpr hfree) n)

/-- Every transversal choice function `f : V → Fin n` selects a `|V|`-element subset of `V × Fin n`
inducing an isomorphic copy of `G`, yielding at least `n ^ |V|` induced copies of `G` in
`blowUp G n`. -/
theorem pow_le_inducedSubgraphCount_blowUp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) :
    n ^ Fintype.card V ≤ G.inducedSubgraphCount (blowUp G n) := by
  classical
  rw [inducedSubgraphCount_def]
  let secSet : (V → Fin n) → Finset (V × Fin n) :=
    fun f ↦ Finset.univ.map ⟨fun v ↦ (v, f v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hmem : ∀ f : V → Fin n,
      secSet f ∈
        ((Finset.univ : Finset (V × Fin n)).powersetCard (Fintype.card V)).filter
          fun S : Finset (V × Fin n) ↦
            Nonempty (G ≃g (blowUp G n).induce (S : Set (V × Fin n))) := by
    intro f
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by rw [Finset.card_map, Finset.card_univ], ?_⟩
    refine ⟨{
      toFun := fun v ↦
        ⟨(v, f v), Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)⟩
      invFun := fun y ↦ y.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨v, i⟩, hy⟩ ↦ by
        obtain ⟨v', -, hv'⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        cases hv'
        rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl
    }⟩
  have hinj : Set.InjOn secSet ((Finset.univ : Finset (V → Fin n)) : Set (V → Fin n)) := by
    intro f _ g _ hfg
    funext v
    have hv : (v, f v) ∈ secSet g := by
      rw [← hfg]
      exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
    obtain ⟨v', -, hv'⟩ := Finset.mem_map.mp hv
    have hfst : v' = v := (Prod.mk.inj hv').1
    subst hfst
    exact ((Prod.mk.inj hv').2).symm
  have hle := Finset.card_le_card_of_injOn secSet (fun f _ ↦ hmem f) hinj
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hle

/-- Lower bound on unlabelled subgraph copies of `G` in its `n`-fold blow-up `blowUp G n`. -/
theorem pow_le_copyCount_blowUp {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    n ^ Fintype.card V ≤ (blowUp G n).copyCount G :=
  (pow_le_inducedSubgraphCount_blowUp G n).trans (inducedSubgraphCount_le_copyCount G (blowUp G n))

/-- The balanced `n`-fold blow-up of `G : SimpleGraph (Fin m)` reindexed onto `Fin (m * n)` via
`finProdFinEquiv`. -/
def blowUpFin {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) : SimpleGraph (Fin (m * n)) :=
  (blowUp G n).comap finProdFinEquiv.symm

/-- Definitional unfolding of `SimpleGraph.blowUpFin`. -/
theorem blowUpFin_def {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    blowUpFin G n = (blowUp G n).comap finProdFinEquiv.symm := by rfl

@[simp, grind =]
lemma blowUpFin_adj {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (i j : Fin (m * n)) :
    (blowUpFin G n).Adj i j ↔
      G.Adj (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 := by
  rfl

/-- Canonical graph isomorphism `blowUp G n ≃g blowUpFin G n` induced by `finProdFinEquiv`. -/
def blowUpIsoBlowUpFin {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    blowUp G n ≃g blowUpFin G n where
  toEquiv := finProdFinEquiv
  map_rel_iff' {u v} := by simp [blowUpFin_adj]

@[simp]
lemma blowUpIsoBlowUpFin_apply {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ)
    (v : Fin m × Fin n) :
    blowUpIsoBlowUpFin G n v = finProdFinEquiv v := by
  rfl

@[simp]
lemma blowUpIsoBlowUpFin_symm_apply {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ)
    (i : Fin (m * n)) :
    (blowUpIsoBlowUpFin G n).symm i = finProdFinEquiv.symm i := by
  rfl

/-- `blowUpFin G n` preserves `r`-clique-freeness. -/
theorem blowUpFin_cliqueFree {m r : ℕ} {G : SimpleGraph (Fin m)}
    (hfree : G.CliqueFree r) (n : ℕ) :
    (blowUpFin G n).CliqueFree r := by
  rw [cliqueFree_iff_free_top_fin] at hfree ⊢
  exact (free_congr .refl (blowUpIsoBlowUpFin G n)).mp (blowUp_free_top hfree n)

/-- `K_r`-free reformulation of `SimpleGraph.blowUpFin_cliqueFree`. -/
theorem blowUpFin_free_top {m r : ℕ} {G : SimpleGraph (Fin m)}
    (hfree : (⊤ : SimpleGraph (Fin r)).Free G) (n : ℕ) :
    (⊤ : SimpleGraph (Fin r)).Free (blowUpFin G n) :=
  (free_congr .refl (blowUpIsoBlowUpFin G n)).mp (blowUp_free_top hfree n)

/-- `blowUpFin G n` contains at least `n ^ m` induced copies of `G`. -/
theorem pow_le_inducedSubgraphCount_blowUpFin {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    n ^ m ≤ G.inducedSubgraphCount (blowUpFin G n) := by
  rw [← inducedSubgraphCount_congr (.refl : G ≃g G) (blowUpIsoBlowUpFin G n)]
  simpa only [Fintype.card_fin] using pow_le_inducedSubgraphCount_blowUp G n

/-- Blow-up lower bound for `inducedExtremalNumber`: if `G : SimpleGraph (Fin m)` is
`r`-clique-free, then `n ^ m ≤ inducedExtremalNumber (m * n) G (⊤ : SimpleGraph (Fin r))`. -/
theorem pow_le_inducedExtremalNumber_blowUp {m r : ℕ} {G : SimpleGraph (Fin m)}
    (hfree : G.CliqueFree r) (n : ℕ) :
    n ^ m ≤ inducedExtremalNumber (m * n) G (⊤ : SimpleGraph (Fin r)) :=
  (pow_le_inducedSubgraphCount_blowUpFin G n).trans <|
    inducedSubgraphCount_le_inducedExtremalNumber (Fintype.card_fin (m * n))
      (cliqueFree_iff_free_top_fin.mp (blowUpFin_cliqueFree hfree n))

/-- Blow-up lower bound for `generalizedExtremalNumber`: if `G : SimpleGraph (Fin m)` is
`r`-clique-free, then `n ^ m ≤ generalizedExtremalNumber (m * n) G (⊤ : SimpleGraph (Fin r))`. -/
theorem pow_le_generalizedExtremalNumber_blowUp {m r : ℕ} {G : SimpleGraph (Fin m)}
    (hfree : G.CliqueFree r) (n : ℕ) :
    n ^ m ≤ generalizedExtremalNumber (m * n) G (⊤ : SimpleGraph (Fin r)) :=
  (pow_le_inducedExtremalNumber_blowUp hfree n).trans
    (inducedExtremalNumber_le_generalizedExtremalNumber (m * n) G _)

end BlowUp

/-! ### 5. Separation Witness Between Uninduced and Induced Generalized Turán Densities -/

section SeparationWitness

private lemma natCard_iso_pathGraph_four_le_two :
    Nat.card (pathGraph 4 ≃g pathGraph 4) ≤ 2 := by
  classical
  let validPerm : Finset (Equiv.Perm (Fin 4)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter fun σ ↦
      ∀ i j : Fin 4, (pathGraph 4).Adj (σ i) (σ j) ↔ (pathGraph 4).Adj i j
  have hcard : validPerm.card = 2 := by decide
  let toSub : (pathGraph 4 ≃g pathGraph 4) → {σ : Equiv.Perm (Fin 4) // σ ∈ validPerm} :=
    fun e ↦ ⟨e.toEquiv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ e.map_rel_iff⟩⟩
  have hinj : Function.Injective toSub := fun _ _ h ↦
    RelIso.toEquiv_injective (congrArg Subtype.val h)
  calc
    Nat.card (pathGraph 4 ≃g pathGraph 4)
      ≤ Nat.card {σ : Equiv.Perm (Fin 4) // σ ∈ validPerm} :=
        Nat.card_le_card_of_injective toSub hinj
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

private lemma twelve_mul_pow_le_copyCount_pathGraph_four_blowUp_top (m : ℕ) :
    12 * m ^ 4 ≤ (blowUp (⊤ : SimpleGraph (Fin 4)) m).copyCount (pathGraph 4) := by
  classical
  let mkCopy : (Fin 4 → Fin m) × Equiv.Perm (Fin 4) →
      Copy (pathGraph 4) (blowUp (⊤ : SimpleGraph (Fin 4)) m) :=
    fun ⟨f, σ⟩ ↦
      { toHom :=
          { toFun := fun i ↦ (σ i, f (σ i))
            map_rel' := fun hadj ↦ σ.injective.ne ((pathGraph 4).ne_of_adj hadj) }
        injective' := fun _ _ h ↦ σ.injective (Prod.mk.inj h).1 }
  have hinj : Function.Injective mkCopy := by
    rintro ⟨f₁, σ₁⟩ ⟨f₂, σ₂⟩ h
    have hσ : σ₁ = σ₂ := by
      ext i
      exact congrArg Fin.val ((Prod.mk.inj (congrArg (fun c ↦ c i) h)).1)
    subst hσ
    refine Prod.ext ?_ rfl
    funext k
    have hk := congrArg (fun c ↦ c (σ₁.symm k)) h
    simpa only [mkCopy, Equiv.apply_symm_apply] using (Prod.mk.inj hk).2
  have hlab :
      24 * m ^ 4 ≤
        (blowUp (⊤ : SimpleGraph (Fin 4)) m).labelledCopyCount (pathGraph 4) := by
    rw [labelledCopyCount_eq_natCard_copy]
    have hdom : Nat.card ((Fin 4 → Fin m) × Equiv.Perm (Fin 4)) = 24 * m ^ 4 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_perm, Fintype.card_fin]
      have h4 : Nat.factorial 4 = 24 := by decide
      rw [h4, mul_comm]
    rw [← hdom]
    exact Nat.card_le_card_of_injective mkCopy hinj
  rw [labelledCopyCount_eq_card_iso_mul_copyCount] at hlab
  have hmul :
      2 * (12 * m ^ 4) ≤ 2 * (blowUp (⊤ : SimpleGraph (Fin 4)) m).copyCount (pathGraph 4) :=
    calc
      2 * (12 * m ^ 4) = 24 * m ^ 4 := by ring
      _ ≤ Nat.card (pathGraph 4 ≃g pathGraph 4) *
            (blowUp (⊤ : SimpleGraph (Fin 4)) m).copyCount (pathGraph 4) := hlab
      _ ≤ 2 * (blowUp (⊤ : SimpleGraph (Fin 4)) m).copyCount (pathGraph 4) :=
          Nat.mul_le_mul_right _ natCard_iso_pathGraph_four_le_two
  exact (Nat.mul_le_mul_left_iff (by decide : 0 < 2)).mp hmul

/-- Concrete lower bound: the balanced blow-ups of `K₄` are `K₅`-free and contain at least
`12 * m ^ 4` unlabelled copies of `P₄`, yielding
`9 / 8 ≤ generalizedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5))`. -/
theorem nine_div_eight_le_generalizedTuranDensity_pathGraph_four_top_fin_five :
    (9 / 8 : ℝ) ≤ generalizedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) := by
  have hcf4 : (⊤ : SimpleGraph (Fin 4)).CliqueFree 5 := by
    intro s hs
    have hle : s.card ≤ Fintype.card (Fin 4) := s.card_le_univ
    rw [hs.card_eq, Fintype.card_fin] at hle
    omega
  have hsub : Tendsto (fun m : ℕ ↦ 4 * (m + 1)) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B, fun m hm ↦ by omega⟩
  refine le_generalizedTuranDensity_of_subseq (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) hsub ?_
  refine Filter.Eventually.of_forall fun m ↦ ?_
  set k := m + 1
  have hk_pos : 0 < k := Nat.succ_pos m
  have hex : 12 * k ^ 4 ≤
      generalizedExtremalNumber (4 * k) (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) := by
    have hfree : (⊤ : SimpleGraph (Fin 5)).Free (blowUpFin (⊤ : SimpleGraph (Fin 4)) k) :=
      cliqueFree_iff_free_top_fin.mp (blowUpFin_cliqueFree hcf4 k)
    have hcnt :
        12 * k ^ 4 ≤ (blowUpFin (⊤ : SimpleGraph (Fin 4)) k).copyCount (pathGraph 4) := by
      rw [← copyCount_iso_congr (blowUpIsoBlowUpFin (⊤ : SimpleGraph (Fin 4)) k) .refl]
      exact twelve_mul_pow_le_copyCount_pathGraph_four_blowUp_top k
    exact hcnt.trans (copyCount_le_generalizedExtremalNumber (Fintype.card_fin (4 * k)) hfree)
  have hchoose_le : (4 * k).choose 4 * 24 ≤ 256 * k ^ 4 := by
    have hdesc : (4 * k).choose 4 * 24 = (4 * k).descFactorial 4 := by
      have h4 : Nat.factorial 4 = 24 := by decide
      rw [← h4, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [hdesc]
    calc
      (4 * k).descFactorial 4 ≤ (4 * k) ^ 4 := Nat.descFactorial_le_pow (4 * k) 4
      _ = 256 * k ^ 4 := by ring
  have hchoose_pos : (0 : ℝ) < ((4 * k).choose 4 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Fintype.card_fin, le_div_iff₀ hchoose_pos]
  have hR1 : (12 : ℝ) * (k : ℝ) ^ 4 ≤
      (generalizedExtremalNumber (4 * k) (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) : ℝ) := by
    exact_mod_cast hex
  have hR2 : ((4 * k).choose 4 : ℝ) * 24 ≤ 256 * (k : ℝ) ^ 4 := by
    exact_mod_cast hchoose_le
  linarith

/-- Uninduced generalized Turán density can strictly exceed `1`:
`1 < generalizedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5))`. -/
theorem one_lt_generalizedTuranDensity_pathGraph_four_top_fin_five :
    1 < generalizedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) :=
  lt_of_lt_of_le (by norm_num)
    nine_div_eight_le_generalizedTuranDensity_pathGraph_four_top_fin_five

/-- Strict separation between `inducedTuranDensity` and `generalizedTuranDensity` at
`(pathGraph 4, ⊤ : SimpleGraph (Fin 5))`. -/
theorem inducedTuranDensity_lt_generalizedTuranDensity_pathGraph_four_top_fin_five :
    inducedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) <
      generalizedTuranDensity (pathGraph 4) (⊤ : SimpleGraph (Fin 5)) :=
  lt_of_le_of_lt (inducedTuranDensity_le_one _ _)
    one_lt_generalizedTuranDensity_pathGraph_four_top_fin_five

end SeparationWitness

end SimpleGraph
