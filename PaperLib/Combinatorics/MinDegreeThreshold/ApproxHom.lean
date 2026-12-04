module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
import PaperLib.Combinatorics.Regularity.CliqueRemoval
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Approximate Graph Homomorphisms and Fox–Zhao's Triangle Theorem

This module defines $\varepsilon$-approximate graph homomorphisms on finite simple graphs and proves
the Fox–Zhao approximate homomorphism theorem for triangle-free graphs via Szemerédi's regularity
lemma and the $3$-clique counting lemma, together with exact sharpness at $\varepsilon = 0$ via
Erdős high-chromatic triangle-free graphs.

## Main declarations

* `SimpleGraph.HasApproxHom`: predicate asserting that a finite simple graph `G` admits a vertex map
  `f : V → W` into `F` under which at most `ε * |V|^2` edges of `G` fail to map to edges of `F`.
* `SimpleGraph.hasApproxHom_def`, `SimpleGraph.hasApproxHom_iff`: definitional unfolding and
  `Iff` characterization of `SimpleGraph.HasApproxHom`.
* `SimpleGraph.HasApproxHom.of_hom`, `SimpleGraph.HasApproxHom.mono`,
  `SimpleGraph.HasApproxHom.congr`: exact-homomorphism inclusion, tolerance monotonicity, and
  isomorphism invariance.
* `SimpleGraph.exists_triangleFree_approxHom`, `SimpleGraph.foxZhao_approxHom_triangle`:
  **Fox–Zhao approximate homomorphism theorem** — for every `ε > 0`, there exists a finite
  triangle-free simple graph `F` on `Fin m` to which every finite triangle-free simple graph admits
  an `ε`-approximate homomorphism.
* `SimpleGraph.hasApproxHom_top_fin_two_zero`,
  `SimpleGraph.not_hasApproxHom_top_fin_two_bot_zero`,
  `SimpleGraph.not_hasApproxHom_top_fin_three_zero`: basic examples and sharpness showing that
  `ε > 0` cannot be strengthened to `ε = 0` in Fox–Zhao's theorem.
-/

open scoped Finset

namespace SimpleGraph

/-! ### Approximate Graph Homomorphisms -/

section ApproxHom

/-- A finite simple graph `G` on `V` admits an `ε`-*approximate homomorphism* to `F` on `W` if
there exists a map `f : V → W` under which at most `ε * |V| ^ 2` edges of `G` fail to map to edges
of `F`. -/
@[expose] public def HasApproxHom {V W : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) :
    Prop :=
  ∃ f : V → W,
    (#(G.edgeFinset.filter fun e ↦ Sym2.map f e ∉ F.edgeSet) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

/-- Definitional unfolding of `SimpleGraph.HasApproxHom`. -/
public theorem hasApproxHom_def {V W : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) [DecidableRel F.Adj] (ε : ℝ) :
    HasApproxHom G F ε =
      (∃ f : V → W,
        (#(G.edgeFinset.filter fun e ↦ Sym2.map f e ∉ F.edgeSet) : ℝ) ≤
          ε * (Fintype.card V : ℝ) ^ 2) :=
  rfl

/-- Characterization of `SimpleGraph.HasApproxHom`. -/
public theorem hasApproxHom_iff {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj] {ε : ℝ} :
    HasApproxHom G F ε ↔
      ∃ f : V → W,
        (#(G.edgeFinset.filter fun e ↦ Sym2.map f e ∉ F.edgeSet) : ℝ) ≤
          ε * (Fintype.card V : ℝ) ^ 2 :=
  Iff.rfl

/-- Every exact graph homomorphism `φ : G →g F` is a `0`-approximate homomorphism. -/
public theorem HasApproxHom.of_hom {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
    (φ : G →g F) : HasApproxHom G F 0 := by
  refine ⟨φ, ?_⟩
  have hemp : (G.edgeFinset.filter fun e ↦ Sym2.map φ e ∉ F.edgeSet) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he
    push Not
    exact φ.image_edgeSet_subset ⟨e, mem_edgeFinset.mp he, rfl⟩
  simp [hemp]

/-- Upward monotonicity of `SimpleGraph.HasApproxHom` in the error tolerance `ε`. -/
public theorem HasApproxHom.mono {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
    {ε₁ ε₂ : ℝ} (h : HasApproxHom G F ε₁) (hle : ε₁ ≤ ε₂) : HasApproxHom G F ε₂ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

/-- Isomorphism invariance of `SimpleGraph.HasApproxHom` in both source and target graphs. -/
public theorem HasApproxHom.congr {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {F₁ : SimpleGraph W₁} [DecidableRel F₁.Adj] {F₂ : SimpleGraph W₂} [DecidableRel F₂.Adj]
    {ε : ℝ} (eG : G₁ ≃g G₂) (eF : F₁ ≃g F₂) (h : HasApproxHom G₁ F₁ ε) :
    HasApproxHom G₂ F₂ ε := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨eF ∘ f ∘ eG.symm, ?_⟩
  have hcardV : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr eG.toEquiv
  have hcard_eq :
      #(G₂.edgeFinset.filter fun e ↦ Sym2.map (eF ∘ f ∘ eG.symm) e ∉ F₂.edgeSet) =
        #(G₁.edgeFinset.filter fun e ↦ Sym2.map f e ∉ F₁.edgeSet) := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map eG.symm e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he ⊢
      refine ⟨eG.symm.map_mem_edgeSet_iff.mpr he.1, fun hmem ↦ he.2 ?_⟩
      have hmap :
          Sym2.map (eF ∘ f ∘ eG.symm) e = Sym2.map eF (Sym2.map f (Sym2.map eG.symm e)) := by
        induction e using Sym2.ind with | _ a b
        rfl
      rw [hmap]
      exact eF.map_mem_edgeSet_iff.mpr hmem
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective eG.symm.injective heq
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      refine ⟨Sym2.map eG e, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_edgeFinset]
        refine ⟨eG.map_mem_edgeSet_iff.mpr he.1, fun hmem ↦ he.2 ?_⟩
        have hmap :
            Sym2.map (eF ∘ f ∘ eG.symm) (Sym2.map eG e) = Sym2.map eF (Sym2.map f e) := by
          induction e using Sym2.ind with | _ a b
          simp
        rw [hmap] at hmem
        exact eF.map_mem_edgeSet_iff.mp hmem
      · induction e using Sym2.ind with | _ a b
        simp
  rw [hcard_eq, ← hcardV]
  exact hf

/-- `K_2` admits a `0`-approximate homomorphism to itself. -/
public theorem hasApproxHom_top_fin_two_zero :
    HasApproxHom (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 :=
  HasApproxHom.of_hom Hom.id

/-- `K_2` admits no `0`-approximate homomorphism to the edgeless graph on `Fin 2`. -/
public theorem not_hasApproxHom_top_fin_two_bot_zero :
    ¬ HasApproxHom (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) 0 := by
  rintro ⟨f, hf⟩
  have hmem : s((0 : Fin 2), (1 : Fin 2)) ∈
      ((⊤ : SimpleGraph (Fin 2)).edgeFinset.filter fun e ↦
        Sym2.map f e ∉ (⊥ : SimpleGraph (Fin 2)).edgeSet) := by
    simp
  have hpos : (0 : ℝ) < (#((⊤ : SimpleGraph (Fin 2)).edgeFinset.filter fun e ↦
      Sym2.map f e ∉ (⊥ : SimpleGraph (Fin 2)).edgeSet) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  linarith

end ApproxHom

/-! ### Fox–Zhao Approximate Homomorphism Theorem for Triangle-Free Graphs -/

section FoxZhao

/-- Disjoint union of all triangle-free simple graphs on `Fin k` for `k < K`. -/
private def triangleFreeCatalog (K : ℕ) :
    SimpleGraph (Σ (k : Fin K) (_ : {H : SimpleGraph (Fin k.1) // H.CliqueFree 3}), Fin k.1) where
  Adj p q := ∃ (hk : p.1 = q.1) (hH : hk ▸ p.2.1 = q.2.1),
    q.2.1.1.Adj (Fin.cast (congrArg Fin.val hk) p.2.2) q.2.2
  symm := ⟨by
    rintro ⟨k₁, H₁, u₁⟩ ⟨k₂, H₂, u₂⟩ ⟨hk, hH, hadj⟩
    dsimp only at hk hH hadj ⊢
    subst hk
    subst hH
    exact ⟨rfl, rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro ⟨k, H, u⟩ ⟨hk, hH, hadj⟩
    have hk_rfl : hk = rfl := Subsingleton.elim _ _
    subst hk_rfl
    have hH_rfl : hH = rfl := Subsingleton.elim _ _
    subst hH_rfl
    exact H.1.loopless.irrefl u hadj⟩

private lemma cliqueFree_triangleFreeCatalog (K : ℕ) :
    (triangleFreeCatalog K).CliqueFree 3 := by
  rw [cliqueFree_iff_free_top_fin]
  rintro ⟨φ⟩
  have h01 : (triangleFreeCatalog K).Adj (φ 0) (φ 1) := φ.toHom.map_adj (by decide)
  have h02 : (triangleFreeCatalog K).Adj (φ 0) (φ 2) := φ.toHom.map_adj (by decide)
  have h12 : (triangleFreeCatalog K).Adj (φ 1) (φ 2) := φ.toHom.map_adj (by decide)
  rcases h0 : φ 0 with ⟨k₀, H₀, u₀⟩
  rcases h1 : φ 1 with ⟨k₁, H₁, u₁⟩
  rcases h2 : φ 2 with ⟨k₂, H₂, u₂⟩
  rw [h0, h1] at h01
  rw [h0, h2] at h02
  rw [h1, h2] at h12
  obtain ⟨hk01, hH01, hadj01⟩ := h01
  obtain ⟨hk02, hH02, hadj02⟩ := h02
  obtain ⟨hk12, hH12, hadj12⟩ := h12
  dsimp only at hk01 hk02
  subst hk01
  subst hk02
  have hk12_rfl : hk12 = rfl := Subsingleton.elim _ _
  subst hk12_rfl
  dsimp only at hH01 hH02 hH12
  subst hH01
  subst hH02
  have hH12_rfl : hH12 = rfl := Subsingleton.elim _ _
  subst hH12_rfl
  dsimp only [Fin.cast_refl] at hadj01 hadj02 hadj12
  let g : Fin 3 → Fin k₀.1 := fun i ↦ if i = 0 then u₀ else if i = 1 then u₁ else u₂
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [g] at hij
    all_goals first
      | rfl
      | exact ((H₀.1.ne_of_adj hadj01) hij).elim
      | exact ((H₀.1.ne_of_adj hadj02) hij).elim
      | exact ((H₀.1.ne_of_adj hadj12) hij).elim
      | exact ((H₀.1.ne_of_adj hadj01) hij.symm).elim
      | exact ((H₀.1.ne_of_adj hadj02) hij.symm).elim
      | exact ((H₀.1.ne_of_adj hadj12) hij.symm).elim
  refine cliqueFree_iff_free_top_fin.mp H₀.2 ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [g]
  all_goals first
    | exact (hij rfl).elim
    | exact hadj01
    | exact hadj02
    | exact hadj12
    | exact hadj01.symm
    | exact hadj02.symm
    | exact hadj12.symm

private def catalogHom {K k : ℕ} (hk : k < K) (H : SimpleGraph (Fin k)) (hH : H.CliqueFree 3) :
    H →g triangleFreeCatalog K where
  toFun u := ⟨⟨k, hk⟩, ⟨H, hH⟩, u⟩
  map_rel' hadj := ⟨rfl, rfl, hadj⟩

/-- **Fox–Zhao approximate homomorphism theorem (universe-polymorphic form)**: for every `ε > 0`,
there exists a finite triangle-free simple graph `F` on `Fin m` (`DecidableRel F.Adj`) such that
every finite triangle-free simple graph `G` admits an `ε`-approximate homomorphism to `F`. -/
public theorem exists_triangleFree_approxHom.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (_ : DecidableRel F.Adj),
      (⊤ : SimpleGraph (Fin 3)).Free F ∧
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (⊤ : SimpleGraph (Fin 3)).Free G → HasApproxHom G F ε := by
  classical
  let δ₀ : ℝ := min (ε / 4) 1
  let ε' : ℝ := min (ε / 8) (cliqueCountingEps 3 δ₀)
  let l : ℕ := ⌈4 / ε⌉₊
  let M : ℕ := SzemerediRegularity.bound ε' l
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) zero_lt_one
  have hε' : 0 < ε' := lt_min (by positivity) (cliqueCountingEps_pos (by decide) hδ₀)
  let K : ℕ := max l M + 1
  let Cat := Σ (k : Fin K) (_ : {H : SimpleGraph (Fin k.1) // H.CliqueFree 3}), Fin k.1
  let m : ℕ := Fintype.card Cat
  let eqv : Cat ≃ Fin m := Fintype.equivFin Cat
  let F : SimpleGraph (Fin m) := (triangleFreeCatalog K).comap eqv.symm
  have hiso : triangleFreeCatalog K ≃g F :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        change (triangleFreeCatalog K).Adj (eqv.symm (eqv a)) (eqv.symm (eqv b)) ↔ _
        simp }
  have hF_free : (⊤ : SimpleGraph (Fin 3)).Free F := by
    rw [← free_congr_right hiso, ← cliqueFree_iff_free_top_fin]
    exact cliqueFree_triangleFreeCatalog K
  refine ⟨m, F, inferInstance, hF_free, ?_⟩
  intro V _ G _ hG_free
  have hG_cf : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr hG_free
  rcases lt_or_ge (Fintype.card V) l with hsmall | hlarge
  · let n : ℕ := Fintype.card V
    let eV : V ≃ Fin n := Fintype.equivFin V
    let H : SimpleGraph (Fin n) := G.comap eV.symm
    have hGH : G ≃g H :=
      { toEquiv := eV
        map_rel_iff' := by
          intro a b
          change G.Adj (eV.symm (eV a)) (eV.symm (eV b)) ↔ _
          simp }
    have hH_cf : H.CliqueFree 3 := by
      rw [cliqueFree_iff_free_top_fin, ← free_congr_right hGH]
      exact hG_free
    have hnK : n < K := lt_of_lt_of_le hsmall (Nat.le_succ_of_le (le_max_left l M))
    let φ : G →g F := hiso.toHom.comp ((catalogHom hnK H hH_cf).comp hGH.toHom)
    exact (HasApproxHom.of_hom φ).mono hε.le
  · have hl_pos : 0 < l := Nat.ceil_pos.mpr (by positivity)
    have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le hl_pos hlarge
    have : Nonempty V := Fintype.card_pos_iff.mp hV_pos
    obtain ⟨P, hP_eq, hP_ge, hP_le, hP_unif⟩ := szemeredi_regularity G hε' hlarge
    let G' : SimpleGraph V := G.regularityReduced P ε' (ε / 4)
    have hP_parts : 4 / ε ≤ #P.parts := (Nat.le_ceil (4 / ε)).trans (Nat.cast_le.mpr hP_ge)
    have hedges : (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 :=
      regularityReduced_edges_card_lt hε hε' (min_le_left _ _) hP_eq hP_unif hP_parts
    let k : ℕ := #P.parts
    have hkK : k < K := lt_of_le_of_lt hP_le (Nat.lt_succ_of_le (le_max_right l M))
    let eP : P.parts ≃ Fin k := P.parts.equivFin
    let R : SimpleGraph (Fin k) :=
      { Adj := fun i j ↦ i ≠ j ∧ G.IsUniform ε' (eP.symm i).1 (eP.symm j).1 ∧
          (ε / 4 : ℝ) ≤ G.edgeDensity (eP.symm i).1 (eP.symm j).1
        symm := ⟨fun i j ⟨hij, hunif, hdens⟩ ↦
          ⟨hij.symm, hunif.symm, by rwa [G.edgeDensity_comm]⟩⟩
        loopless := ⟨fun i ⟨hii, _⟩ ↦ hii rfl⟩ }
    have hR_cf : R.CliqueFree 3 := by
      rw [cliqueFree_iff_free_top_fin]
      rintro ⟨ψ⟩
      let U : Fin 3 → Finset V := fun t ↦ (eP.symm (ψ t)).1
      have hU_mem : ∀ t, U t ∈ P.parts := fun t ↦ (eP.symm (ψ t)).2
      have hpair : ∀ ⦃s t : Fin 3⦄, s ≠ t →
          U s ≠ U t ∧ G.IsUniform ε' (U s) (U t) ∧ (ε / 4 : ℝ) ≤ G.edgeDensity (U s) (U t) := by
        intro s t hst
        have hadj : R.Adj (ψ s) (ψ t) := ψ.toHom.map_adj hst
        refine ⟨?_, hadj.2.1, hadj.2.2⟩
        intro heq
        exact hadj.1 (eP.symm.injective (Subtype.ext heq))
      have hdisj : Pairwise (Function.onFun Disjoint U) := fun s t hst ↦
        P.disjoint (hU_mem s) (hU_mem t) (hpair hst).1
      have hunif : ∀ ⦃s t : Fin 3⦄, s ≠ t → G.IsUniform ε' (U s) (U t) :=
        fun _ _ hst ↦ (hpair hst).2.1
      have hdens : ∀ ⦃s t : Fin 3⦄, s ≠ t → δ₀ ≤ G.edgeDensity (U s) (U t) :=
        fun _ _ hst ↦ (min_le_left _ _).trans (hpair hst).2.2
      have hcount := clique_counting G (by decide : 2 ≤ 3) hδ₀ hε' (min_le_right _ _)
        hdisj hunif hdens
      have hprod_pos : (0 : ℝ) < ∏ t : Fin 3, (#(U t) : ℝ) :=
        Finset.prod_pos fun t _ ↦ Nat.cast_pos.mpr (P.nonempty_of_mem_parts (hU_mem t)).card_pos
      have hc_pos : 0 < cliqueCountingConst 3 δ₀ := cliqueCountingConst_pos (by decide) hδ₀
      have hcliq_pos : (0 : ℝ) < (#(G.cliqueFinset 3) : ℝ) :=
        lt_of_lt_of_le (mul_pos hc_pos hprod_pos) hcount
      rw [G.cliqueFinset_eq_empty_iff.mpr hG_cf, Finset.card_empty, Nat.cast_zero] at hcliq_pos
      exact lt_irrefl _ hcliq_pos
    let π : G' →g R :=
      { toFun := fun v ↦ eP ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
        map_rel' := by
          intro u v ⟨hadj, A, hA, B, hB, huA, hvB, hAB, hunif, hdens⟩
          have hAu : A = P.part u :=
            P.disjoint.elim_finset hA (P.part_mem.mpr (Finset.mem_univ u)) u huA
              (P.mem_part (Finset.mem_univ u))
          have hBv : B = P.part v :=
            P.disjoint.elim_finset hB (P.part_mem.mpr (Finset.mem_univ v)) v hvB
              (P.mem_part (Finset.mem_univ v))
          subst hAu hBv
          have hne_idx :
              eP ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u)⟩ ≠
                eP ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩ := by
            intro heq
            exact hAB (congrArg Subtype.val (eP.injective heq))
          refine ⟨hne_idx, ?_, ?_⟩
          · simpa only [Equiv.symm_apply_apply] using hunif
          · simpa only [Equiv.symm_apply_apply] using hdens }
    let f : V → Fin m := hiso.toHom.comp ((catalogHom hkK R hR_cf).comp π)
    refine ⟨f, ?_⟩
    have hsub_fail :
        (G.edgeFinset.filter fun e ↦ Sym2.map f e ∉ F.edgeSet) ⊆
          G.edgeFinset \ G'.edgeFinset := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_sdiff]
      refine ⟨he.1, fun heG' ↦ he.2 ?_⟩
      exact (hiso.toHom.comp ((catalogHom hkK R hR_cf).comp π)).image_edgeSet_subset
        ⟨e, mem_edgeFinset.mp heG', rfl⟩
    have hcard_le :
        (#(G.edgeFinset.filter fun e ↦ Sym2.map f e ∉ F.edgeSet) : ℝ) ≤
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_fail)
    have hG'sub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono regularityReduced_le
    have hsdiff_eq :
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) = (#G.edgeFinset - #G'.edgeFinset : ℝ) := by
      rw [Finset.card_sdiff_of_subset hG'sub, Nat.cast_sub (Finset.card_le_card hG'sub)]
    exact (hcard_le.trans_eq hsdiff_eq).trans hedges.le

/-- **Fox–Zhao approximate homomorphism theorem**: for every `ε > 0`, there exists a finite
triangle-free simple graph `F` on `Fin m` (`DecidableRel F.Adj`) such that every finite
triangle-free simple graph `G` on `Fin n` admits an `ε`-approximate homomorphism to `F`. -/
public theorem foxZhao_approxHom_triangle :
    ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (_ : DecidableRel F.Adj),
        (⊤ : SimpleGraph (Fin 3)).Free F ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (⊤ : SimpleGraph (Fin 3)).Free G → HasApproxHom G F ε := by
  intro ε hε
  obtain ⟨m, F, hdec, hF_free, happrox⟩ := exists_triangleFree_approxHom.{0} hε
  exact ⟨m, F, hdec, hF_free, fun n G _ hG ↦ happrox G hG⟩

/-- Sharpness of `0 < ε` in `foxZhao_approxHom_triangle`: there is no finite simple graph `F` on
`Fin m` to which every finite triangle-free simple graph `G` on `Fin n` admits a `0`-approximate
homomorphism, witnessed by Erdős triangle-free graphs of chromatic number at least `m + 1`. -/
public theorem not_hasApproxHom_top_fin_three_zero :
    ¬ ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (_ : DecidableRel F.Adj),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (⊤ : SimpleGraph (Fin 3)).Free G → HasApproxHom G F 0 := by
  classical
  rintro ⟨m, F, _, hall⟩
  obtain ⟨n, G, hcf, hχ⟩ := exists_cliqueFree_three_and_chromaticNumber_ge (m + 1)
  have hfree : (⊤ : SimpleGraph (Fin 3)).Free G := cliqueFree_iff_free_top_fin.mp hcf
  obtain ⟨f, hf⟩ := hall n G hfree
  rw [zero_mul, Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hf
  let φ : G →g F :=
    { toFun := f
      map_rel' := fun {u v} hadj ↦ by
        have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)
        have hnot := hf hmem
        push Not at hnot
        simpa using hnot }
  have hcol : G.Colorable m := F.selfColoring.comap φ |> Nonempty.intro
  have hle : G.chromaticNumber ≤ (m : ℕ∞) := hcol.chromaticNumber_le
  have hbad : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hχ.trans hle
  exact Nat.not_succ_le_self m (Nat.cast_le.mp hbad)

end FoxZhao

end SimpleGraph
