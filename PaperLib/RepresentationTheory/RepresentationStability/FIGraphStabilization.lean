module

public import PaperLib.RepresentationTheory.RepresentationStability.FIGraph
public import PaperLib.RepresentationTheory.RepresentationStability.FIModule
public import PaperLib.RepresentationTheory.RepresentationStability.FISetOrbit

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fintype

/-!
# $\mathrm{FI}$-Graph Stabilization, Tail Complements, Copy Counts, and Dimension Polynomiality

Establishes eventual embedding-inducedness and stabilized tail complements (`FIGraph.tailCompl`)
for finitely generated $\mathrm{FI}$-graphs, canonical linear/quadratic tail characterizations,
Ramos–White polynomiality of subgraph and induced-subgraph copy counts, and Church–Ellenberg–Farb
dimension polynomiality for finitely generated $\mathrm{FI}$-modules over a field.

## Main declarations

* `FIGraph.IsFinitelyGenerated.isEventuallyInduced`, `isEventuallyEmbeddingInduced`,
  `tailComplThreshold`, `tailCompl`, `isEmbeddingInduced_tailCompl`,
  `isFinitelyGenerated_tailCompl`, `tailComplGraphIso`, `indepNumSeq_tailCompl`,
  `cliqueNumSeq_tailCompl`, `tailComplVerticesTailIso`, `isVertexLinear_tailCompl_iff`,
  `isVertexQuadratic_tailCompl_iff`.
* `FIGraph.isVertexLinear_iff_isFinitelyGenerated_and_hasLinearVertexTail`,
  `FIGraph.isVertexQuadratic_iff_isFinitelyGenerated_and_hasQuadraticVertexTail`.
* `FIGraph.existsUnique_copyCount_polynomial`,
  `FIGraph.existsUnique_inducedSubgraphCopyCount_polynomial`.
* `FIModule.IsFinitelyGenerated.existsUnique_finrank_polynomial`.
* Witnesses: `FIGraph.tailCompl_witness_edgeAt`, `FIGraph.copyCount_top_fin_two_complete`,
  `FIGraph.not_exists_copyCount_polynomial_bot_powerset`,
  `FIGraph.not_exists_inducedSubgraphCopyCount_polynomial_bot_powerset`,
  `FIModule.finrank_degZeroTorsion_rat_eventually_zero`,
  `FIModule.not_exists_finrank_polynomial_linearize_powerset`.
-/

@[expose] public section

open scoped DirectSum

universe u v w

/-! ### 1. Eventual Embedding-Inducedness and Stabilized Tail Complements -/

namespace FIGraph

private lemma exists_perm_fix_inter_map_subset {N m n : ℕ} (hNm : N ≤ m)
    (h : Fin N ↪ Fin n) (f : Fin m ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ x : Fin n, x ∈ Set.range h → x ∈ Set.range f → π x = x) ∧
      (∀ i : Fin N, π (h i) ∈ Set.range f) := by
  classical
  let sH := Finset.univ.map h; let sF := Finset.univ.map f
  have hAB : (sH \ sF).card ≤ (sF \ sH).card := by
    have := Finset.card_sdiff_add_card_inter sH sF
    have := Finset.card_sdiff_add_card_inter sF sH; rw [Finset.inter_comm] at this
    simp only [sH, sF, Finset.card_map, Finset.card_univ, Fintype.card_fin] at *; omega
  let A := sH \ sF; let B := sF \ sH
  let ι : A ↪ B := A.equivFin.toEmbedding.trans
    ((Fin.castLEEmb hAB).trans B.equivFin.symm.toEmbedding)
  let mkA (i : Fin N) (hi : h i ∉ sF) : A := ⟨h i, Finset.mem_sdiff.mpr ⟨by simp [sH], hi⟩⟩
  let φ : Fin N → Fin n := fun i ↦ if hi : h i ∈ sF then h i else (ι (mkA i hi)).1
  have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦ by
    dsimp only [φ] at heq; split_ifs at heq with h₁ h₂ h₂
    · exact h.injective heq
    · exact ((Finset.mem_sdiff.mp (ι (mkA i₂ h₂)).2).2 (heq ▸ by simp [sH])).elim
    · exact ((Finset.mem_sdiff.mp (ι (mkA i₁ h₁)).2).2 (heq.symm ▸ by simp [sH])).elim
    · exact h.injective (congrArg Subtype.val (ι.injective (Subtype.ext heq)))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair h φ h.injective hφ_inj
  refine ⟨π, fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ by subst hi; rw [hπ i]; simp [φ, sF, ← hj], fun i ↦ ?_⟩
  rw [hπ i]; dsimp only [φ]
  split_ifs with hi <;> [simpa [sF] using hi; simpa [sF] using (Finset.mem_sdiff.mp (ι _).2).1]

private lemma perm_smul_eq_of_map_eq_sigma_quotientTuple {r : ℕ} (d : Fin r → ℕ)
    (H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))) {N m n : ℕ}
    (h : Fin N ↪ Fin n) (f : Fin m ↪ Fin n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ x : Fin n, x ∈ Set.range h → x ∈ Set.range f → π x = x)
    {a : (FISet.sigma fun i ↦ FISet.quotientTuple (d i) (H i)).obj N}
    {b : (FISet.sigma fun i ↦ FISet.quotientTuple (d i) (H i)).obj m}
    (heq : (FISet.sigma fun i ↦ FISet.quotientTuple (d i) (H i)).map h a =
      (FISet.sigma fun i ↦ FISet.quotientTuple (d i) (H i)).map f b) :
    π • (FISet.sigma fun i ↦ FISet.quotientTuple (d i) (H i)).map h a =
      (FISet.sigma fun i ↦ FISet.quotientTuple (d i) (H i)).map h a := by
  rcases a with ⟨i, qa⟩; rcases b with ⟨j, qb⟩
  have hij : i = j := congrArg Sigma.fst heq; subst hij
  have hq : (FISet.quotientTuple (d i) (H i)).map h qa =
      (FISet.quotientTuple (d i) (H i)).map f qb := eq_of_heq (Sigma.ext_iff.mp heq).2
  revert hq; refine Quotient.inductionOn₂ qa qb fun ea eb hq ↦ ?_
  obtain ⟨τ, _, hτ⟩ := Quotient.exact (s := FISet.quotientTupleSetoid (d i) (H i) n) hq
  have hfix : (ea.trans h).trans π.toEmbedding = ea.trans h :=
    Function.Embedding.ext fun t ↦ hπ (h (ea t)) ⟨ea t, rfl⟩ ⟨eb (τ⁻¹ t), by
      simpa [Function.Embedding.trans_apply] using (DFunLike.congr_fun hτ (τ⁻¹ t)).symm⟩
  let Q := FISet.quotientTuple (d i) (H i); rw [FISet.smul_def]
  exact Sigma.ext rfl (heq_of_eq (show Q.map π.toEmbedding (Q.map h (⟦ea⟧ : Q.obj N)) =
    Q.map h ⟦ea⟧ by simp only [Q, FISet.quotientTuple_map_mk]; rw [hfix]))

/-- Every finitely generated $\mathrm{FI}$-graph is eventually induced. -/
theorem IsFinitelyGenerated.isEventuallyInduced {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    G.IsEventuallyInduced := by
  obtain ⟨M₀, r, d, H, ⟨e⟩⟩ := FISet.exists_tailIsoFrom_sigma_quotientTuple hG.1
  obtain ⟨g, hg⟩ := (G.isFinitelyGenerated_iff_orderedEdges.mp hG).2.2
  let X := FISet.sigma fun i : Fin r ↦ FISet.quotientTuple (d i) (H i)
  have hXinj : X.IsInjective :=
    FISet.isInjective_sigma fun i ↦ FISet.isInjective_quotientTuple (d i) (H i)
  refine ⟨max M₀ g, fun {m n} hm f u v ↦ ⟨fun hadj ↦ ?_, G.map_adj f⟩⟩
  have hM₀N : M₀ ≤ max M₀ g := le_max_left _ _; have hM₀m : M₀ ≤ m := hM₀N.trans hm
  have hmn : m ≤ n := Fin.le_of_embedding f
  obtain ⟨k, hkg, h₀, e₀, he₀⟩ := hg n ⟨(G.vertices.map f u, G.vertices.map f v), hadj⟩
  obtain ⟨σ₀, hσ₀⟩ := FISet.exists_perm_trans_castLEEmb h₀
  let h : Fin (max M₀ g) ↪ Fin n := (Fin.castLEEmb (hm.trans hmn)).trans σ₀.toEmbedding
  let e₁ : G.orderedEdges.obj (max M₀ g) :=
    G.orderedEdges.castLEMap (hkg.trans (le_max_right _ _)) e₀
  have he₁ : G.orderedEdges.map h e₁ = ⟨(G.vertices.map f u, G.vertices.map f v), hadj⟩ := by
    dsimp only [e₁]; rw [FISet.castLEMap_def, ← G.orderedEdges.map_comp,
      show (Fin.castLEEmb _).trans h = h₀ from by rw [← hσ₀]; rfl, he₀]
  obtain ⟨π, hπ_fix, hπ_img⟩ := exists_perm_fix_inter_map_subset hm h f
  choose h'fun hh'fun using hπ_img
  let h' : Fin (max M₀ g) ↪ Fin m :=
    ⟨h'fun, fun i j hij ↦ h.injective (π.injective (by rw [← hh'fun i, ← hh'fun j, hij]))⟩
  have hfinj : Function.Injective (G.vertices.map f) := fun x y hxy ↦ by
    have hsym := congrArg (e.objEquiv (hM₀m.trans hmn)).symm hxy
    rw [e.naturality_symm hM₀m f x, e.naturality_symm hM₀m f y] at hsym
    exact (e.objEquiv hM₀m).symm.injective (hXinj f hsym)
  have hpull (a : G.vertices.obj (max M₀ g)) (b : G.vertices.obj m)
      (hab : G.vertices.map h a = G.vertices.map f b) : G.vertices.map h' a = b := hfinj <| by
    have hXeq : X.map h ((e.objEquiv hM₀N).symm a) = X.map f ((e.objEquiv hM₀m).symm b) := by
      rw [← e.naturality_symm hM₀N h a, ← e.naturality_symm hM₀m f b, hab]
    have hnat := e.naturality (hM₀m.trans hmn) π.toEmbedding (X.map h ((e.objEquiv hM₀N).symm a))
    rw [FISet.map_toEmbedding, FISet.map_toEmbedding,
      perm_smul_eq_of_map_eq_sigma_quotientTuple d H h f π hπ_fix hXeq,
      ← e.naturality_symm hM₀N h a, Equiv.apply_symm_apply] at hnat
    rw [← G.vertices.map_comp, show h'.trans f = h.trans π.toEmbedding from
      Function.Embedding.ext hh'fun, FISet.map_perm_right, ← hnat, hab]
  rw [← hpull e₁.1.1 u (congrArg (fun p : G.orderedEdges.obj n ↦ p.1.1) he₁),
    ← hpull e₁.1.2 v (congrArg (fun p : G.orderedEdges.obj n ↦ p.1.2) he₁)]
  exact G.map_adj h' e₁.2

/-- Every finitely generated $\mathrm{FI}$-graph is eventually embedding-induced. -/
theorem IsFinitelyGenerated.isEventuallyEmbeddingInduced {G : FIGraph.{u}}
    (hG : G.IsFinitelyGenerated) : G.IsEventuallyEmbeddingInduced :=
  ⟨hG.1.isEventuallyInjective, hG.isEventuallyInduced⟩

/-- Stabilization threshold above which `G` is both vertex-injective and induced. -/
noncomputable def tailComplThreshold (G : FIGraph.{u}) (hG : G.IsFinitelyGenerated) : ℕ :=
  max (Classical.choose hG.1.isEventuallyInjective) (Classical.choose hG.isEventuallyInduced)

lemma tailComplThreshold_def (G : FIGraph.{u}) (hG : G.IsFinitelyGenerated) :
    G.tailComplThreshold hG = max (Classical.choose hG.1.isEventuallyInjective)
      (Classical.choose hG.isEventuallyInduced) := rfl

lemma tailComplThreshold_injective {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) {m n : ℕ}
    (hm : G.tailComplThreshold hG ≤ m) (f : Fin m ↪ Fin n) :
    Function.Injective (G.vertices.map f) :=
  Classical.choose_spec hG.1.isEventuallyInjective ((le_max_left _ _).trans hm) f

lemma tailComplThreshold_adj_iff {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) {m n : ℕ}
    (hm : G.tailComplThreshold hG ≤ m) (f : Fin m ↪ Fin n) (u v : G.vertices.obj m) :
    (G.graph n).Adj (G.vertices.map f u) (G.vertices.map f v) ↔ (G.graph m).Adj u v :=
  Classical.choose_spec hG.isEventuallyInduced ((le_max_right _ _).trans hm) f u v

/-- Stabilized tail complement of `G`: empty below `tailComplThreshold` and `(G.graph n)ᶜ` above. -/
noncomputable def tailCompl (G : FIGraph.{u}) (hG : G.IsFinitelyGenerated) : FIGraph.{u} where
  vertices :=
    { obj := fun n ↦ {_x : G.vertices.obj n // G.tailComplThreshold hG ≤ n}
      map := fun f x ↦ ⟨G.vertices.map f x.1, x.2.trans (Fin.le_of_embedding f)⟩
      map_id := fun n x ↦ Subtype.ext (G.vertices.map_id n x.1)
      map_comp := fun g f x ↦ Subtype.ext (G.vertices.map_comp g f x.1) }
  graph n := SimpleGraph.comap Subtype.val (G.graph n)ᶜ
  map_adj {_ _} f {u v} hadj := by
    rw [SimpleGraph.comap_adj, SimpleGraph.compl_adj] at hadj ⊢
    exact ⟨fun h ↦ hadj.1 (G.tailComplThreshold_injective hG u.2 f h),
      fun h ↦ hadj.2 ((G.tailComplThreshold_adj_iff hG u.2 f u.1 v.1).mp h)⟩

@[simp, grind =] lemma tailCompl_vertices_obj (G : FIGraph.{u}) (hG : G.IsFinitelyGenerated)
    (n : ℕ) : (G.tailCompl hG).vertices.obj n =
      {_x : G.vertices.obj n // G.tailComplThreshold hG ≤ n} := rfl

@[simp, grind =] lemma tailCompl_vertices_map_val (G : FIGraph.{u}) (hG : G.IsFinitelyGenerated)
    {m n : ℕ} (f : Fin m ↪ Fin n) (u : (G.tailCompl hG).vertices.obj m) :
    ((G.tailCompl hG).vertices.map f u).1 = G.vertices.map f u.1 := rfl

@[simp, grind =] lemma tailCompl_graph_adj (G : FIGraph.{u}) (hG : G.IsFinitelyGenerated)
    (n : ℕ) (u v : (G.tailCompl hG).vertices.obj n) :
    ((G.tailCompl hG).graph n).Adj u v ↔ (G.graph n)ᶜ.Adj u.1 v.1 := Iff.rfl

/-- `G.tailCompl hG` is globally embedding-induced. -/
theorem isEmbeddingInduced_tailCompl {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    (G.tailCompl hG).IsEmbeddingInduced := by
  refine ⟨fun f u v h ↦ Subtype.ext
      (G.tailComplThreshold_injective hG u.2 f (congrArg Subtype.val h)), fun f u v ↦ ?_⟩
  simp only [tailCompl_graph_adj, tailCompl_vertices_map_val, SimpleGraph.compl_adj, ne_eq,
    G.tailComplThreshold_adj_iff hG u.2 f u.1 v.1]
  exact and_congr_left' (not_congr (G.tailComplThreshold_injective hG u.2 f).eq_iff)

/-- Canonical tail isomorphism `(G.tailCompl hG).vertices ≅ G.vertices` above the threshold. -/
noncomputable def tailComplVerticesTailIso {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    FISet.TailIsoFrom (G.tailComplThreshold hG) (G.tailCompl hG).vertices G.vertices where
  objEquiv hn := ⟨Subtype.val, fun x ↦ ⟨x, hn⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  naturality _ _ _ := rfl

/-- `G.tailCompl hG` is finitely generated. -/
theorem isFinitelyGenerated_tailCompl {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    (G.tailCompl hG).IsFinitelyGenerated :=
  (G.tailCompl hG).isFinitelyGenerated_of_isInduced (isEmbeddingInduced_tailCompl hG).2 <|
    (tailComplVerticesTailIso hG).symm.isFinitelyGenerated_of_lt hG.1 fun n hn ↦
      have : IsEmpty ((G.tailCompl hG).vertices.obj n) := ⟨fun x ↦ (Nat.not_le_of_lt hn) x.2⟩
      inferInstance

/-- Degree-$n$ graph isomorphism `(G.tailCompl hG).graph n ≃g (G.graph n)ᶜ` above the threshold. -/
noncomputable def tailComplGraphIso {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) {n : ℕ}
    (hn : G.tailComplThreshold hG ≤ n) : (G.tailCompl hG).graph n ≃g (G.graph n)ᶜ :=
  ⟨(tailComplVerticesTailIso hG).objEquiv hn, Iff.rfl⟩

/-- Above `tailComplThreshold`, `(G.tailCompl hG).indepNumSeq n = G.cliqueNumSeq n`. -/
theorem indepNumSeq_tailCompl {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) {n : ℕ}
    (hn : G.tailComplThreshold hG ≤ n) : (G.tailCompl hG).indepNumSeq n = G.cliqueNumSeq n := by
  rw [indepNumSeq_def, SimpleGraph.indepNum_eq_of_iso (tailComplGraphIso hG hn),
    SimpleGraph.indepNum_compl, cliqueNumSeq_def]

/-- Above `tailComplThreshold`, `(G.tailCompl hG).cliqueNumSeq n = G.indepNumSeq n`. -/
theorem cliqueNumSeq_tailCompl {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) {n : ℕ}
    (hn : G.tailComplThreshold hG ≤ n) : (G.tailCompl hG).cliqueNumSeq n = G.indepNumSeq n := by
  rw [cliqueNumSeq_def, SimpleGraph.cliqueNum_eq_of_iso (tailComplGraphIso hG hn),
    SimpleGraph.cliqueNum_compl, indepNumSeq_def]

private lemma hasVertexPolyDegLE_tailCompl_iff {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated)
    (d : ℕ) : (G.tailCompl hG).HasVertexPolyDegLE d ↔ G.HasVertexPolyDegLE d :=
  ⟨fun ⟨P, hP, M, hM⟩ ↦ ⟨P, hP, max M (G.tailComplThreshold hG), fun n hn ↦ by
      rw [← (tailComplVerticesTailIso hG).natCard_eq (by omega)]; exact hM n (by omega)⟩,
   fun ⟨P, hP, M, hM⟩ ↦ ⟨P, hP, max M (G.tailComplThreshold hG), fun n hn ↦ by
      rw [(tailComplVerticesTailIso hG).natCard_eq (by omega)]; exact hM n (by omega)⟩⟩

/-- `G.tailCompl hG` is vertex-linear iff `G` is vertex-linear. -/
theorem isVertexLinear_tailCompl_iff {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    (G.tailCompl hG).IsVertexLinear ↔ G.IsVertexLinear :=
  and_congr (iff_of_true (isFinitelyGenerated_tailCompl hG) hG)
    (hasVertexPolyDegLE_tailCompl_iff hG 1)

/-- `G.tailCompl hG` is vertex-quadratic iff `G` is vertex-quadratic. -/
theorem isVertexQuadratic_tailCompl_iff {G : FIGraph.{u}} (hG : G.IsFinitelyGenerated) :
    (G.tailCompl hG).IsVertexQuadratic ↔ G.IsVertexQuadratic :=
  and_congr (iff_of_true (isFinitelyGenerated_tailCompl hG) hG)
    (hasVertexPolyDegLE_tailCompl_iff hG 2)

/-! ### 2. Vertex-Linear and Vertex-Quadratic Structural Equivalences -/

/-- An $\mathrm{FI}$-graph is vertex-linear iff it is f.g. and has a linear vertex tail. -/
theorem isVertexLinear_iff_isFinitelyGenerated_and_hasLinearVertexTail (G : FIGraph.{u}) :
    G.IsVertexLinear ↔ G.IsFinitelyGenerated ∧ G.HasLinearVertexTail := by
  refine ⟨fun ⟨hG, P, hPdeg, _, hNP⟩ ↦ ⟨hG, ?_⟩, fun ⟨hG, h⟩ ↦ ⟨hG, h.hasVertexPolyDegLE⟩⟩
  obtain ⟨M, c₁, c₀, ⟨e⟩, _⟩ := FISet.exists_tailIsoFrom_linear hG.1
    (by rw [← FISet.cardPoly_eq hG.1 hNP]; exact hPdeg)
  exact ⟨c₁, c₀, M, ⟨e⟩⟩

/-- An $\mathrm{FI}$-graph is vertex-quadratic iff it is f.g. and has a quadratic vertex tail. -/
theorem isVertexQuadratic_iff_isFinitelyGenerated_and_hasQuadraticVertexTail (G : FIGraph.{u}) :
    G.IsVertexQuadratic ↔ G.IsFinitelyGenerated ∧ G.HasQuadraticVertexTail := by
  refine ⟨fun ⟨hG, P, hPdeg, _, hNP⟩ ↦ ⟨hG, ?_⟩, fun ⟨hG, h⟩ ↦ ⟨hG, h.hasVertexPolyDegLE⟩⟩
  obtain ⟨M, c₁, c₂, c₃, c₄, ⟨e⟩, _⟩ := FISet.exists_tailIsoFrom_quadratic hG.1
    (by rw [← FISet.cardPoly_eq hG.1 hNP]; exact hPdeg)
  exact ⟨c₁, c₂, c₃, c₄, M, ⟨e⟩⟩

/-! ### 3. Ramos–White Subgraph and Induced-Subgraph Copy-Count Polynomiality -/

private def funFISet (W : Type v) (X : FISet.{u}) : FISet.{max u v} where
  obj n := W → X.obj n
  map f φ w := X.map f (φ w)
  map_id n φ := funext fun w ↦ X.map_id n (φ w)
  map_comp g f φ := funext fun w ↦ X.map_comp g f (φ w)

private lemma isFinitelyGenerated_funFISet_fin {X : FISet.{u}} (hX : X.IsFinitelyGenerated) :
    ∀ k : ℕ, (funFISet (Fin k) X).IsFinitelyGenerated
  | 0 => (⟨fun _ ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ PUnit.unit, fun _ ↦ rfl,
      fun _ ↦ funext fun i ↦ Fin.elim0 i⟩, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩ :
      FISet.Iso (FISet.const PUnit.{u + 1}) (funFISet (Fin 0) X)).isFinitelyGenerated_iff.mp
      ((FISet.isFinitelyGenerated_const_iff _).mpr inferInstance)
  | k + 1 => (⟨fun _ ↦ ⟨fun p ↦ Fin.cons p.1 p.2, fun φ ↦ (φ 0, fun i ↦ φ i.succ),
      fun _ ↦ Prod.ext rfl rfl, fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl)⟩,
      fun _ _ ↦ funext (Fin.cases rfl fun _ ↦ rfl)⟩ :
      FISet.Iso (X.prod (funFISet (Fin k) X)) (funFISet (Fin (k + 1)) X)).isFinitelyGenerated_iff.mp
      (FISet.isFinitelyGenerated_prod hX (isFinitelyGenerated_funFISet_fin hX k))

private lemma isFinitelyGenerated_funFISet {W : Type v} [Finite W] {X : FISet.{u}}
    (hX : X.IsFinitelyGenerated) : (funFISet W X).IsFinitelyGenerated := by
  classical
  let e := Finite.equivFin W
  exact (⟨fun _ ↦ ⟨fun φ w ↦ φ (e w), fun ψ i ↦ ψ (e.symm i),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩,
    fun _ _ ↦ rfl⟩ : FISet.Iso (funFISet (Fin (Nat.card W)) X) (funFISet W X))
    |>.isFinitelyGenerated_iff.mp (isFinitelyGenerated_funFISet_fin hX (Nat.card W))

private lemma existsUnique_poly_of_shift_and_scale {f : ℕ → ℕ} {a : ℕ} (N : ℕ) (ha : 0 < a)
    {S : FISet.{w}} (hS : S.IsFinitelyGenerated)
    (hrel : ∀ k : ℕ, f (k + N) * a = Nat.card (S.obj k)) :
    ∃! P : Polynomial ℚ, ∃ M : ℕ, ∀ n ≥ M, (f n : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨Q, ⟨M, hMQ⟩, _⟩ := FISet.existsUnique_card_polynomial_of_isFinitelyGenerated hS
  let P := Polynomial.C (1 / (a : ℚ)) * Q.comp (Polynomial.X - Polynomial.C (N : ℚ))
  have hP : ∀ n ≥ M + N, (f n : ℚ) = P.eval (n : ℚ) := fun n hn ↦ by
    have hmul : (f n : ℚ) * (a : ℚ) = (Nat.card (S.obj (n - N)) : ℚ) := by
      exact_mod_cast (by simpa [Nat.sub_add_cancel (by omega : N ≤ n)] using hrel (n - N))
    have heval : P.eval (n : ℚ) = Q.eval ((n - N : ℕ) : ℚ) / (a : ℚ) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Nat.cast_sub (by omega : N ≤ n)]; ring
    rw [heval, ← hMQ (n - N) (by omega), ← hmul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ha.ne')]
  exact ⟨P, ⟨M + N, hP⟩, fun R ⟨M', hR⟩ ↦ FISet.polynomial_eq_of_eventually_eval_nat
    (N := max (M + N) M') fun n hn ↦ (hR n (by omega)).symm.trans (hP n (by omega))⟩

private lemma aut_card_pos {W : Type v} [Finite W] (H : SimpleGraph W) : 0 < Nat.card (H ≃g H) :=
  have : Finite (H ≃g H) :=
    Finite.of_injective (fun e : H ≃g H ↦ (e : W → W)) DFunLike.coe_injective
  Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩, inferInstance⟩

/-- **Ramos–White subgraph copy-count polynomiality**: for any finitely generated
$\mathrm{FI}$-graph `G` and finite pattern graph `H`, $n \mapsto \mathrm{copyCount}(G_n, H)$ is
eventually given by a unique rational polynomial. -/
theorem existsUnique_copyCount_polynomial {G : FIGraph.{u}} [∀ n, Fintype (G.vertices.obj n)]
    (hG : G.IsFinitelyGenerated) {W : Type v} [Finite W] (H : SimpleGraph W) :
    ∃! P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N, ((G.graph n).copyCount H : ℚ) = P.eval (n : ℚ) := by
  let N := G.tailComplThreshold hG; let G' := G.shift N
  let S : FISubset (funFISet W G'.vertices) :=
    { carrier := fun k ↦
        {φ | Function.Injective φ ∧ ∀ u v, H.Adj u v → (G'.graph k).Adj (φ u) (φ v)}
      map_mem := fun f _ hφ ↦
        ⟨(G.tailComplThreshold_injective hG (Nat.le_add_left N _) (FISet.shiftEmb N f)).comp hφ.1,
          fun u v huv ↦ G'.map_adj f (hφ.2 u v huv)⟩ }
  refine existsUnique_poly_of_shift_and_scale N (aut_card_pos H)
    (S.isFinitelyGenerated (isFinitelyGenerated_funFISet (FISet.isFinitelyGenerated_shift N hG.1)))
    fun k ↦ (SimpleGraph.copyCount_mul_card_aut_eq_card_emb _ _).trans <| Nat.card_congr
      ⟨fun f ↦ ⟨⇑f.1, f.1.injective, f.2⟩, fun φ ↦ ⟨⟨φ.1, φ.2.1⟩, φ.2.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Ramos–White induced-subgraph copy-count polynomiality**: for any finitely generated
$\mathrm{FI}$-graph `G` and finite pattern graph `H`,
$n \mapsto \mathrm{inducedSubgraphCopyCount}(G_n, H)$ is eventually a unique rational polynomial. -/
theorem existsUnique_inducedSubgraphCopyCount_polynomial {G : FIGraph.{u}}
    (hG : G.IsFinitelyGenerated) {W : Type v} [Finite W] (H : SimpleGraph W) :
    ∃! P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      ((G.graph n).inducedSubgraphCopyCount H : ℚ) = P.eval (n : ℚ) := by
  let N := G.tailComplThreshold hG; let G' := G.shift N
  have hG'ind : G'.IsInduced :=
    isInduced_shift_of_eventuallyInduced N (G.tailComplThreshold_adj_iff hG)
  let S : FISubset (funFISet W G'.vertices) :=
    { carrier := fun k ↦
        {φ | Function.Injective φ ∧ ∀ u v, (G'.graph k).Adj (φ u) (φ v) ↔ H.Adj u v}
      map_mem := fun f _ hφ ↦
        ⟨(G.tailComplThreshold_injective hG (Nat.le_add_left N _) (FISet.shiftEmb N f)).comp hφ.1,
          fun u v ↦ (hG'ind f _ _).trans (hφ.2 u v)⟩ }
  refine existsUnique_poly_of_shift_and_scale N (aut_card_pos H)
    (S.isFinitelyGenerated (isFinitelyGenerated_funFISet (FISet.isFinitelyGenerated_shift N hG.1)))
    fun k ↦ by
      have : Finite (G.vertices.obj (k + N)) := hG.1.1 (k + N)
      exact (SimpleGraph.inducedSubgraphCopyCount_mul_card_aut _ _).trans <| Nat.card_congr
        ⟨fun f ↦ ⟨⇑f, f.injective, fun _ _ ↦ f.map_rel_iff'⟩,
         fun φ ↦ ⟨⟨φ.1, φ.2.1⟩, φ.2.2 _ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end FIGraph

/-! ### 4. Church–Ellenberg–Farb Dimension Polynomiality for `FIModule`s over a Field -/

namespace FIModule

private lemma finrank_eq_card_pivots {K : Type u} [Field K] {α : Type*} [Finite α]
    [LinearOrder α] (U : Submodule K (α →₀ K)) :
    Module.finrank K U =
      Nat.card {b : α // ∃ (v : α →₀ K) (hv : v ≠ 0), v ∈ U ∧
        v.support.max' (Finsupp.support_nonempty_iff.mpr hv) = b} := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let P := {b : α // ∃ (v : α →₀ K) (hv : v ≠ 0), v ∈ U ∧
    v.support.max' (Finsupp.support_nonempty_iff.mpr hv) = b}
  choose vec hvec_ne hvec_max using
    (fun p : P ↦ let ⟨v, hv, hvU, hm⟩ := p.2; ⟨⟨v, hvU⟩, hv, hm⟩ :
      ∀ p : P, ∃ (v : U) (hv : v.1 ≠ 0),
        v.1.support.max' (Finsupp.support_nonempty_iff.mpr hv) = p.1)
  have hvec_nz (p : P) : (vec p).1 p.1 ≠ 0 :=
    Finsupp.mem_support_iff.mp (hvec_max p ▸ Finset.max'_mem _ _)
  have hvec_gt (p : P) {a : α} (ha : p.1 < a) : (vec p).1 a = 0 := by
    by_contra h
    exact not_lt_of_ge (hvec_max p ▸ Finset.le_max' _ a (Finsupp.mem_support_iff.mpr h)) ha
  have hind : LinearIndependent K vec := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    by_contra hne
    let t := Finset.univ.filter fun p : P ↦ c p ≠ 0
    have ht : t.Nonempty := by
      obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by by_contra h; push Not at h; exact hne h
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    obtain ⟨p₀, hp₀t, hp₀eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (ht.image Subtype.val))
    have hsum0 : ∑ p : P, c p * (vec p).1 p₀.1 = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, map_sum,
        LinearMap.map_smul, map_zero, Finsupp.lapply_apply, smul_eq_mul] using
        congrArg (Finsupp.lapply (R := K) p₀.1) (congrArg Subtype.val hc)
    rw [Finset.sum_eq_single p₀ (fun p _ hpp₀ ↦ by
      by_cases hcp : c p = 0
      · simp [hcp]
      · have hle : p.1 ≤ p₀.1 := hp₀eq ▸ Finset.le_max' (t.image Subtype.val) p.1
          (Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩))
        simp [hvec_gt p (lt_of_le_of_ne hle fun h ↦ hpp₀ (Subtype.ext h))])
      fun h ↦ (h (Finset.mem_univ p₀)).elim] at hsum0
    exact mul_ne_zero (Finset.mem_filter.mp hp₀t).2 (hvec_nz p₀) hsum0
  have hspan : ⊤ ≤ Submodule.span K (Set.range vec) := fun u _ ↦ by
    by_cases hu : u.1 = 0
    · rw [show u = 0 from Subtype.ext hu]; exact Submodule.zero_mem _
    · exact WellFoundedLT.induction
        (motive := fun b ↦ ∀ (u : U) (hu : u.1 ≠ 0),
          u.1.support.max' (Finsupp.support_nonempty_iff.mpr hu) = b →
            u ∈ Submodule.span K (Set.range vec)) _ (fun b ih u hu hmax ↦ by
        let p : P := ⟨b, u.1, hu, u.2, hmax⟩; let r := u.1 b / (vec p).1 b; let u' := u - r • vec p
        rw [← sub_add_cancel u (r • vec p)]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ r (Submodule.subset_span ⟨p, rfl⟩))
        by_cases hu' : u'.1 = 0
        · rw [show u - r • vec p = 0 from Subtype.ext hu']; exact Submodule.zero_mem _
        · refine ih _ ((Finset.max'_lt_iff _ _).mpr fun a ha ↦ ?_) u' hu' rfl
          have hnz : u'.1 a ≠ 0 := Finsupp.mem_support_iff.mp ha
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact hlt
          · exact absurd (by rw [div_mul_cancel₀ _ (hvec_nz p), sub_self] :
              u.1 a - r * (vec p).1 a = 0) hnz
          · have hua : u.1 a = 0 := not_not.mp fun h ↦
              not_lt_of_ge (hmax ▸ Finset.le_max' _ a (Finsupp.mem_support_iff.mpr h)) hgt
            exact absurd (by rw [hua, hvec_gt p hgt, mul_zero, sub_self] :
              u.1 a - r * (vec p).1 a = 0) hnz)
        u hu rfl
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hind hspan), Nat.card_eq_fintype_card]

private def extPos {k n : ℕ} (e : Fin k ↪o Fin n) (i : Fin (k + 2)) : ℕ :=
  if _ : i.val = 0 then 0 else if _ : i.val ≤ k then (e ⟨i.val - 1, by omega⟩).val + 1 else n + 1

private lemma extPos_strictMono {k n : ℕ} (e : Fin k ↪o Fin n) (j : Fin (k + 1)) :
    extPos e j.castSucc < extPos e j.succ := by
  by_cases h0 : j.val = 0
  · simp only [extPos, Fin.val_castSucc, Fin.val_succ, h0, ↓reduceDIte, Nat.zero_add,
      show ¬ (1 : ℕ) = 0 by omega]; split_ifs <;> omega
  · simp only [extPos, Fin.val_castSucc, Fin.val_succ, h0, Nat.le_of_lt_succ j.isLt, ↓reduceDIte,
      show ¬ j.val + 1 = 0 by omega]
    split_ifs
    · exact Nat.add_lt_add_right (e.strictMono (show (⟨j.val - 1, by omega⟩ : Fin k) <
        ⟨j.val + 1 - 1, by omega⟩ from by change j.val - 1 < j.val + 1 - 1; omega)) 1
    · exact Nat.add_lt_add_right (e ⟨j.val - 1, by omega⟩).isLt 1

private def gaps {k n : ℕ} (e : Fin k ↪o Fin n) (j : Fin (k + 1)) : ℕ :=
  extPos e j.succ - extPos e j.castSucc - 1

private lemma extPos_eq_sum_gaps {k n : ℕ} (e : Fin k ↪o Fin n) :
    ∀ (m : ℕ) (hm : m ≤ k + 1),
      extPos e ⟨m, by omega⟩ = ∑ j : Fin m, (gaps e ⟨j.val, by omega⟩ + 1)
  | 0, _ => by simp [extPos]
  | m + 1, hm => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← extPos_eq_sum_gaps e m (by omega)]
    have := extPos_strictMono e ⟨m, by omega⟩
    dsimp only [gaps] at *; rw [Fin.castSucc_mk, Fin.succ_mk] at *; omega

private lemma gaps_injective {k n : ℕ} : Function.Injective (gaps (k := k) (n := n)) :=
  fun e₁ e₂ h ↦ RelEmbedding.ext fun i ↦ Fin.ext <| by
    have h1 := (extPos_eq_sum_gaps e₁ (i.val + 1) (by omega)).trans <|
      (Finset.sum_congr rfl fun j _ ↦ by rw [h]).trans
      (extPos_eq_sum_gaps e₂ (i.val + 1) (by omega)).symm
    simp only [extPos, show i.val + 1 ≠ 0 by omega, show i.val + 1 ≤ k by omega, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta] at h1; omega

private lemma add_sum_gaps {k n : ℕ} (e : Fin k ↪o Fin n) :
    k + ∑ j : Fin (k + 1), gaps e j = n := by
  have h := extPos_eq_sum_gaps e (k + 1) le_rfl
  simp only [Fin.eta, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  have : extPos e ⟨k + 1, by omega⟩ = n + 1 := by simp [extPos]
  omega

private lemma exists_succAbove_gaps {k m : ℕ} (e : Fin k ↪o Fin m) (r : Fin (k + 1)) :
    ∃ f : Fin m ↪o Fin (m + 1), ∀ j : Fin (k + 1),
      gaps (e.trans f) j = gaps e j + if j = r then 1 else 0 := by
  let p : Fin (m + 1) := if _ : r.val = 0 then 0 else (e ⟨r.val - 1, by omega⟩).succ
  let f := OrderEmbedding.ofStrictMono p.succAbove (Fin.strictMono_succAbove p)
  have hext (i : Fin (k + 2)) :
      extPos (e.trans f) i = extPos e i + if r.val < i.val then 1 else 0 := by
    dsimp only [extPos]; split_ifs
    · omega
    · rfl
    · change (p.succAbove _).val + 1 = _; rw [Fin.succAbove_of_le_castSucc _ _ (by
        dsimp only [p]; split_ifs
        · exact Fin.zero_le _
        · exact Fin.succ_le_castSucc_iff.mpr (e.strictMono <|
            show (⟨r.val - 1, by omega⟩ : Fin k) < ⟨i.val - 1, by omega⟩ by
              change r.val - 1 < i.val - 1; omega)), Fin.val_succ]; rfl
    · change (p.succAbove _).val + 1 = _; rw [Fin.succAbove_of_castSucc_lt _ _ (by
        dsimp only [p]; split_ifs
        · omega
        · exact Fin.castSucc_lt_succ_iff.mpr (e.monotone <|
            show (⟨i.val - 1, by omega⟩ : Fin k) ≤ ⟨r.val - 1, by omega⟩ by
              change i.val - 1 ≤ r.val - 1; omega)), Fin.val_castSucc]; rfl
    · omega
    · omega
  refine ⟨f, fun j ↦ ?_⟩
  have hlt := extPos_strictMono e j; dsimp only [gaps]
  rw [hext j.succ, hext j.castSucc]; simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hjr : j = r
  · subst hjr; simp; omega
  · have := Fin.val_ne_of_ne hjr; simp only [hjr, ↓reduceIte]; split_ifs <;> omega

private lemma exists_orderEmb_of_gaps_le {k : ℕ} :
    ∀ (d m : ℕ) (e : Fin k ↪o Fin m) (g' : Fin (k + 1) → ℕ),
      gaps e ≤ g' → ∑ j, (g' j - gaps e j) = d →
        ∃ (n : ℕ) (f : Fin m ↪o Fin n), gaps (e.trans f) = g'
  | 0, m, e, g', hle, hsum => ⟨m, RelEmbedding.refl _, funext fun j ↦ by
      rw [show e.trans (RelEmbedding.refl _) = e from RelEmbedding.ext fun _ ↦ rfl]
      exact le_antisymm (hle j) (Nat.le_of_sub_eq_zero <| Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := fun i ↦ g' i - gaps e i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le)⟩
  | d + 1, m, e, g', hle, hsum => by
    obtain ⟨r, hr⟩ : ∃ r : Fin (k + 1), gaps e r < g' r := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ Nat.sub_eq_zero_of_le (hall j)
      omega
    obtain ⟨f₁, hf₁⟩ := exists_succAbove_gaps e r
    have hle₁ : gaps (e.trans f₁) ≤ g' := fun j ↦ by
      rw [hf₁ j]; split_ifs with h <;> [subst h; skip] <;> [exact hr; simpa using hle j]
    have hadd : (∑ j, (g' j - gaps (e.trans f₁) j)) + 1 = ∑ j, (g' j - gaps e j) := by
      have h1 := Finset.sum_add_distrib (s := Finset.univ)
        (f := fun j ↦ g' j - gaps (e.trans f₁) j) (g := fun j ↦ if j = r then 1 else 0)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf₁ j]; split_ifs with h <;> [subst h; skip] <;> omega
    obtain ⟨n, f₂, hf₂⟩ := exists_orderEmb_of_gaps_le d (m + 1) (e.trans f₁) g' hle₁ (by omega)
    exact ⟨n, f₁.trans f₂, by rwa [← RelEmbedding.trans_assoc]⟩

private noncomputable def gapsEquiv (k n : ℕ) (hn : k ≤ n) :
    (Fin k ↪o Fin n) ≃ {g : Fin (k + 1) → ℕ // ∑ j : Fin (k + 1), g j = n - k} :=
  Equiv.ofBijective (fun e ↦ ⟨gaps e, by have := add_sum_gaps e; omega⟩)
    ⟨fun _ _ h ↦ gaps_injective (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
      let e₀ : Fin k ↪o Fin k := RelEmbedding.refl _
      have h0 : gaps e₀ = 0 := funext fun j ↦ by
        have := add_sum_gaps e₀
        have := Finset.single_le_sum (f := gaps e₀) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simp only [Pi.zero_apply]; omega
      obtain ⟨m, f, hf⟩ := exists_orderEmb_of_gaps_le (∑ j, (g j - gaps e₀ j)) k e₀ g
        (by rw [h0]; exact fun _ ↦ Nat.zero_le _) rfl
      have hmn : m = n := by have := add_sum_gaps (e₀.trans f); rw [hf, hg] at this; omega
      subst hmn; exact ⟨e₀.trans f, Subtype.ext hf⟩⟩

private noncomputable def coneCard (k : ℕ) (B : Finset (Fin (k + 1) → ℕ)) (n : ℕ) : ℕ :=
  Nat.card {g : Fin (k + 1) → ℕ // (∃ b ∈ B, b ≤ g) ∧ ∑ j, g j = n - k}

private lemma exists_poly_cone (k : ℕ) (b : Fin (k + 1) → ℕ) :
    ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N, (coneCard k {b} n : ℚ) = P.eval (n : ℚ) := by
  let S := ∑ j : Fin (k + 1), b j
  refine ⟨(FISet.quotientTupleCardPoly k ⊤).comp (Polynomial.X - Polynomial.C (S : ℚ)),
    S + k, fun n hn ↦ ?_⟩
  have h1 : coneCard k {b} n = Nat.card {h : Fin (k + 1) → ℕ // ∑ j, h j = n - k - S} :=
    (Nat.card_congr <| Equiv.subtypeEquivRight
      (q := fun g ↦ b ≤ g ∧ ∑ j, g j = n - k) fun _ ↦ by simp).trans (Nat.card_congr
      ⟨fun g ↦ ⟨fun j ↦ g.1 j - b j, Nat.eq_sub_of_add_eq <| by
          rw [← Finset.sum_add_distrib,
            Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (g.2.1 j), g.2.2]⟩,
       fun h ↦ ⟨fun j ↦ h.1 j + b j, ⟨fun _ ↦ Nat.le_add_left _ _, by
          rw [Finset.sum_add_distrib, h.2]; change n - k - S + S = n - k; omega⟩⟩,
       fun g ↦ Subtype.ext (funext fun j ↦ Nat.sub_add_cancel (g.2.1 j)),
       fun _ ↦ Subtype.ext (funext fun _ ↦ Nat.add_sub_cancel _ _)⟩)
  have hchoose (r : ℕ) : Nat.card {g : Fin (k + 1) → ℕ // ∑ j, g j = r} = (r + k).choose k := by
    rw [← Nat.card_congr ((gapsEquiv k (r + k) (Nat.le_add_left k r)).trans
        (Equiv.subtypeEquivRight fun _ ↦ by rw [Nat.add_sub_cancel])),
      Nat.card_congr (⟨fun e ↦ ⟨Finset.univ.map e.toEmbedding, by simp⟩,
        fun s ↦ s.1.orderEmbOfFin s.2,
        fun e ↦ (Finset.orderEmbOfFin_unique' (s := Finset.univ.map e.toEmbedding) (by simp)
          fun i ↦ Finset.mem_map_of_mem e.toEmbedding (Finset.mem_univ i)).symm,
        fun s ↦ Subtype.ext <| by ext x; simp⟩ :
        (Fin k ↪o Fin (r + k)) ≃ (FISet.powersetCard k).obj (r + k)), FISet.natCard_powersetCard]
  rw [h1, hchoose, show n - k - S + k = n - S by omega, ← FISet.natCard_powersetCard,
    ← (FISet.quotientTupleTopIso k).natCard_eq (n - S),
    FISet.natCard_quotientTuple_cast_eq_eval k ⊤ (n - S), Nat.cast_sub (by omega),
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma exists_poly_finset_cones (k : ℕ) :
    ∀ (c : ℕ) (B : Finset (Fin (k + 1) → ℕ)), B.card ≤ c →
      ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N, (coneCard k B n : ℚ) = P.eval (n : ℚ)
  | 0, B, hB => by
    have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB); subst hBe
    exact ⟨0, 0, fun n _ ↦ by
      have : IsEmpty {g : Fin (k + 1) → ℕ // (∃ b ∈ (∅ : Finset _), b ≤ g) ∧ ∑ j, g j = n - k} :=
        ⟨fun ⟨_, ⟨_, hb, _⟩, _⟩ ↦ Finset.notMem_empty _ hb⟩
      simp [coneCard]⟩
  | c + 1, B, hB => by
    classical
    by_cases hBe : B = ∅
    · subst hBe; exact exists_poly_finset_cones k 0 ∅ (Nat.zero_le 0)
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
      let B₀ := B.erase a; let B' := B₀.image (fun b ↦ a ⊔ b)
      have hB₀ : B₀.card ≤ c := by have := Finset.card_erase_of_mem ha; dsimp [B₀]; omega
      obtain ⟨Pa, Na, hPa⟩ := exists_poly_cone k a
      obtain ⟨P₀, N₀, hP₀⟩ := exists_poly_finset_cones k c B₀ hB₀
      obtain ⟨P', N', hP'⟩ := exists_poly_finset_cones k c B' (Finset.card_image_le.trans hB₀)
      refine ⟨Pa + P₀ - P', max (max Na N₀) (max N' k), fun n hn ↦ ?_⟩
      let Base := {g : Fin (k + 1) → ℕ // ∑ j, g j = n - k}
      have : Finite (Fin k ↪o Fin n) := Finite.of_injective _ DFunLike.coe_injective
      have : Finite Base := Finite.of_equiv _ (gapsEquiv k n (by omega))
      have : Fintype Base := Fintype.ofFinite Base
      let filt (C : Finset (Fin (k + 1) → ℕ)) : Finset Base :=
        Finset.univ.filter fun g ↦ ∃ b ∈ C, b ≤ g.1
      have hcard (C : Finset (Fin (k + 1) → ℕ)) : (filt C).card = coneCard k C n := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, coneCard]
        exact Nat.card_congr ⟨fun ⟨⟨g, hs⟩, hp⟩ ↦ ⟨g, (Finset.mem_filter.mp hp).2, hs⟩,
          fun ⟨g, hp, hs⟩ ↦ ⟨⟨g, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hU : filt {a} ∪ filt B₀ = filt B := by
        ext g; simp only [filt, B₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.mem_erase]; grind
      have hI : filt {a} ∩ filt B₀ = filt B' := by
        ext g; simp only [filt, B', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.mem_image]
        exact ⟨fun ⟨⟨_, h1, hag⟩, b, hb, hbg⟩ ↦ ⟨a ⊔ b, ⟨b, hb, rfl⟩, sup_le (h1 ▸ hag) hbg⟩,
          fun ⟨_, ⟨b, hb, rfl⟩, hle⟩ ↦ ⟨⟨a, rfl, le_sup_left.trans hle⟩, b, hb,
            le_sup_right.trans hle⟩⟩
      have hinc : (coneCard k B n : ℚ) + coneCard k B' n = coneCard k {a} n + coneCard k B₀ n := by
        exact_mod_cast (by simpa only [hU, hI, hcard] using
          Finset.card_union_add_card_inter (filt {a}) (filt B₀))
      rw [Polynomial.eval_sub, Polynomial.eval_add, ← hPa n (by omega), ← hP₀ n (by omega),
        ← hP' n (by omega)]; linarith

private lemma exists_poly_of_oi_closed (k : ℕ) (E : ∀ n, Set (Fin k ↪o Fin n))
    (hE : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (e : Fin k ↪o Fin m), e ∈ E m → e.trans f ∈ E n) :
    ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N, (Nat.card (E n) : ℚ) = P.eval (n : ℚ) := by
  classical
  let U : Set (Fin (k + 1) → ℕ) := {g | ∃ (m : ℕ) (e : Fin k ↪o Fin m), gaps e = g ∧ e ∈ E m}
  have hM_fin : {a : Fin (k + 1) → ℕ | Minimal (· ∈ U) a}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain fun _ ha _ hb hne hle ↦
      hne (le_antisymm hle (hb.2 ha.1 hle))
  let B := hM_fin.toFinset
  have hU_iff (g : Fin (k + 1) → ℕ) : g ∈ U ↔ ∃ b ∈ B, b ≤ g :=
    ⟨fun hg ↦ let ⟨b, hbg, hb⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hg
        ⟨b, hM_fin.mem_toFinset.mpr hb, hbg⟩,
     fun ⟨_, hb, hbg⟩ ↦ by
       obtain ⟨m, e, rfl, he⟩ := (hM_fin.mem_toFinset.mp hb).1
       obtain ⟨n, f, hf⟩ := exists_orderEmb_of_gaps_le (∑ j, (g j - gaps e j)) m e g hbg rfl
       exact ⟨n, e.trans f, hf, hE f e he⟩⟩
  obtain ⟨P, N, hP⟩ := exists_poly_finset_cones k B.card B le_rfl
  refine ⟨P, max N k, fun n hn ↦ ?_⟩
  have he_iff (e : Fin k ↪o Fin n) : e ∈ E n ↔ ∃ b ∈ B, b ≤ gaps e := by
    rw [← hU_iff]; refine ⟨fun he ↦ ⟨n, e, rfl, he⟩, fun ⟨m, e', hg, he'⟩ ↦ ?_⟩
    have hmn : m = n := by rw [← add_sum_gaps e', ← add_sum_gaps e, hg]
    subst hmn; rwa [gaps_injective hg] at he'
  rw [show Nat.card (E n) = coneCard k B n from Nat.card_congr <|
    (Equiv.subtypeEquiv (gapsEquiv k n (by omega)) (q := fun x ↦ ∃ b ∈ B, b ≤ x.1) he_iff).trans
      ⟨fun ⟨⟨g, hs⟩, hg⟩ ↦ ⟨g, hg, hs⟩, fun ⟨g, hg, hs⟩ ↦ ⟨⟨g, hs⟩, hg⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  exact hP n (by omega)

private lemma list_cons_lt_iff {a b : ℕ} {t₁ t₂ : List ℕ} :
    a :: t₁ < b :: t₂ ↔ a < b ∨ (a = b ∧ t₁ < t₂) :=
  ⟨fun h ↦ by cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl, h⟩,
   fun h ↦ h.elim List.Lex.rel fun ⟨hab, ht⟩ ↦ hab ▸ List.Lex.cons ht⟩

private lemma list_map_lt_of_orderEmb {m n : ℕ} (f : Fin m ↪o Fin n) :
    ∀ {l₁ l₂ : List (Fin m)}, l₁.length = l₂.length →
      l₁.map Fin.val < l₂.map Fin.val → l₁.map (fun x ↦ (f x).val) < l₂.map (fun x ↦ (f x).val)
  | [], [], _, h => absurd h (lt_irrefl _)
  | a :: t₁, b :: t₂, hlen, h => by
    simp only [List.map_cons, list_cons_lt_iff] at h ⊢
    exact h.elim (fun hlt ↦ Or.inl (f.strictMono hlt)) fun ⟨heq, ht⟩ ↦
      Or.inr ⟨congrArg (fun x ↦ (f x).val) (Fin.ext heq),
        list_map_lt_of_orderEmb f (by simpa using hlen) ht⟩

private noncomputable def embEquivPermOrderEmb (k n : ℕ) :
    (Equiv.Perm (Fin k) × (Fin k ↪o Fin n)) ≃ (Fin k ↪ Fin n) :=
  Equiv.ofBijective (fun p ↦ p.1.toEmbedding.trans p.2.toEmbedding)
    ⟨fun ⟨σ₁, e₁⟩ ⟨σ₂, e₂⟩ h ↦ by
      have hr : Finset.univ.map e₁.toEmbedding = Finset.univ.map e₂.toEmbedding := by
        ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ₂ (σ₁⁻¹ i), by
            simpa [Function.Embedding.trans_apply, hi] using (DFunLike.congr_fun h (σ₁⁻¹ i)).symm⟩,
          fun ⟨i, hi⟩ ↦ ⟨σ₁ (σ₂⁻¹ i), by
            simpa [Function.Embedding.trans_apply, hi] using DFunLike.congr_fun h (σ₂⁻¹ i)⟩⟩
      have he : e₁ = e₂ :=
        (Finset.orderEmbOfFin_unique' (s := Finset.univ.map e₁.toEmbedding) (by simp)
          fun i ↦ Finset.mem_map_of_mem e₁.toEmbedding (Finset.mem_univ i)).trans
        (Finset.orderEmbOfFin_unique' (s := Finset.univ.map e₁.toEmbedding) (by simp)
          fun i ↦ hr ▸ Finset.mem_map_of_mem e₂.toEmbedding (Finset.mem_univ i)).symm
      subst he; exact Prod.ext (Equiv.ext fun i ↦ e₁.injective (DFunLike.congr_fun h i)) rfl,
     fun g ↦ by
      let S := Finset.univ.map g; have hS : S.card = k := by simp [S]
      let e := S.orderEmbOfFin hS
      choose σfun hσfun using (fun i : Fin k ↦ Set.mem_range.mp <| by
        rw [Finset.range_orderEmbOfFin S hS]; exact Finset.mem_map_of_mem g (Finset.mem_univ i) :
        ∀ i : Fin k, ∃ j, e j = g i)
      exact ⟨(Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp fun _ _ heq ↦
        g.injective (by rw [← hσfun, ← hσfun, heq])), e), Function.Embedding.ext hσfun⟩⟩

private lemma exists_poly_finrank_fisubmodule_directSum_freeMod {K : Type u} [Field K] {r : ℕ}
    (d : Fin r → ℕ) (L : FISubmodule (directSum fun i : Fin r ↦ freeMod K (d i))) :
    ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N,
      (Module.finrank K (L.carrier n) : ℚ) = P.eval (n : ℚ) := by
  classical
  let F : FIModule.{u, u} K := directSum fun i : Fin r ↦ freeMod K (d i)
  let Idx := Σ i : Fin r, Equiv.Perm (Fin (d i))
  let eIdx := Fintype.equivFin Idx; let BIdx (n : ℕ) := Σ p : Idx, (Fin (d p.1) ↪o Fin n)
  have _ (n : ℕ) : Finite (BIdx n) :=
    have (p : Idx) : Finite (Fin (d p.1) ↪o Fin n) := Finite.of_injective _ DFunLike.coe_injective
    inferInstance
  let key (n : ℕ) : BIdx n → List ℕ := fun ⟨p, e⟩ ↦ (eIdx p).val :: (List.ofFn e).map Fin.val
  have hkey_inj (n : ℕ) : Function.Injective (key n) := fun ⟨p₁, _⟩ ⟨p₂, _⟩ h ↦ by
    have hp : p₁ = p₂ := eIdx.injective (Fin.ext (List.cons.inj h).1); subst hp
    have ht := List.ofFn_inj.mp (by simpa [List.map_ofFn] using (List.cons.inj h).2)
    exact Sigma.ext rfl (heq_of_eq (RelEmbedding.ext fun j ↦ Fin.ext (congrFun ht j)))
  let _ (n : ℕ) : LinearOrder (BIdx n) := LinearOrder.lift' (key n) (hkey_inj n)
  let mapBIdx {m n : ℕ} (f : Fin m ↪o Fin n) : BIdx m → BIdx n := fun ⟨p, e⟩ ↦ ⟨p, e.trans f⟩
  have hmapBIdx_strict {m n : ℕ} (f : Fin m ↪o Fin n) : StrictMono (mapBIdx f) :=
    fun ⟨p₁, _⟩ ⟨p₂, _⟩ hlt ↦ by
      change (eIdx p₁).val :: _ < (eIdx p₂).val :: _ at hlt ⊢; rw [list_cons_lt_iff] at hlt ⊢
      rcases hlt with hhead | ⟨heq, htail⟩
      · exact Or.inl hhead
      · have hp : p₁ = p₂ := eIdx.injective (Fin.ext heq); subst hp
        exact Or.inr ⟨rfl, by simpa only [List.map_ofFn, Function.comp_def, RelEmbedding.coe_trans]
          using list_map_lt_of_orderEmb f (by simp) htail⟩
  let basisEquiv (n : ℕ) : BIdx n ≃ Σ i : Fin r, (Fin (d i) ↪ Fin n) :=
    ⟨fun ⟨⟨i, σ⟩, e⟩ ↦ ⟨i, embEquivPermOrderEmb (d i) n (σ, e)⟩,
     fun ⟨i, g⟩ ↦ ⟨⟨i, ((embEquivPermOrderEmb (d i) n).symm g).1⟩,
       ((embEquivPermOrderEmb (d i) n).symm g).2⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ by dsimp only; rw [Equiv.symm_apply_apply],
     fun ⟨_, _⟩ ↦ by dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  let DS (n : ℕ) := ⨁ i : Fin r, ((Fin (d i) ↪ Fin n) →₀ K)
  let linEquiv (n : ℕ) : F.obj n ≃ₗ[K] (BIdx n →₀ K) :=
    (sigmaFinsuppLequivDFinsupp (R := K) (η := fun i : Fin r ↦ Fin (d i) ↪ Fin n)).symm.trans
      (Finsupp.domLCongr (basisEquiv n).symm)
  have hlin_apply (n : ℕ) (x : DS n) (b : BIdx n) :
      linEquiv n x b = x b.1.1 (embEquivPermOrderEmb (d b.1.1) n (b.1.2, b.2)) := by
    change ((Finsupp.domLCongr (R := K) (basisEquiv n).symm)
      ((sigmaFinsuppLequivDFinsupp K).symm x)) b = _
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]; rfl
  have hlin_nat {m n : ℕ} (f : Fin m ↪o Fin n) (x : F.obj m) :
      linEquiv n (F.map f.toEmbedding x) = Finsupp.mapDomain (mapBIdx f) (linEquiv m x) := by
    let x' : DS m := x; let fx' : DS n := F.map f.toEmbedding x
    ext ⟨⟨i, σ⟩, e⟩; change linEquiv n fx' ⟨⟨i, σ⟩, e⟩ = _; rw [hlin_apply]
    change Finsupp.mapDomain (fun g : Fin (d i) ↪ Fin m ↦ g.trans f.toEmbedding) (x' i) _ = _
    have hf_inj : Function.Injective (fun g : Fin (d i) ↪ Fin m ↦ g.trans f.toEmbedding) :=
      fun _ _ h ↦ Function.Embedding.ext fun t ↦ f.injective (DFunLike.congr_fun h t)
    by_cases hmem : ∃ e₀ : Fin (d i) ↪o Fin m, e₀.trans f = e
    · obtain ⟨e₀, rfl⟩ := hmem
      rw [show embEquivPermOrderEmb (d i) n (σ, e₀.trans f) =
          (embEquivPermOrderEmb (d i) m (σ, e₀)).trans f.toEmbedding from
            Function.Embedding.ext fun _ ↦ rfl,
        Finsupp.mapDomain_apply_of_injective hf_inj,
        show (⟨⟨i, σ⟩, e₀.trans f⟩ : BIdx n) = mapBIdx f ⟨⟨i, σ⟩, e₀⟩ from rfl,
        Finsupp.mapDomain_apply_of_injective (hmapBIdx_strict f).injective (linEquiv m x)
          ⟨⟨i, σ⟩, e₀⟩, show linEquiv m x = linEquiv m x' from rfl, hlin_apply]
    · have hnot₁ : embEquivPermOrderEmb (d i) n (σ, e) ∉
          Set.range (fun g : Fin (d i) ↪ Fin m ↦ g.trans f.toEmbedding) := by
        rintro ⟨g, hg⟩; rcases hp : (embEquivPermOrderEmb (d i) m).symm g with ⟨σ', e'⟩
        have hg' : embEquivPermOrderEmb (d i) m (σ', e') = g := by
          rw [← hp, (embEquivPermOrderEmb (d i) m).apply_symm_apply]
        exact hmem ⟨e', congrArg Prod.snd ((embEquivPermOrderEmb (d i) n).injective
          (show embEquivPermOrderEmb (d i) n (σ', e'.trans f) =
            embEquivPermOrderEmb (d i) n (σ, e) by rw [← hg, ← hg']; rfl))⟩
      have hnot₂ : (⟨⟨i, σ⟩, e⟩ : BIdx n) ∉ Set.range (mapBIdx f) := by
        rintro ⟨⟨_, e₀⟩, heq⟩; cases heq; exact hmem ⟨e₀, rfl⟩
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot₁, Finsupp.mapDomain_of_notMem_range _ _ hnot₂]
  let W (n : ℕ) := (L.carrier n).map (linEquiv n).toLinearMap
  let E (p : Idx) (n : ℕ) : Set (Fin (d p.1) ↪o Fin n) :=
    {e | ∃ (w : BIdx n →₀ K) (hw : w ≠ 0), w ∈ W n ∧
      w.support.max' (Finsupp.support_nonempty_iff.mpr hw) = ⟨p, e⟩}
  have hE_oi (p : Idx) {m n : ℕ} (f : Fin m ↪o Fin n) (e : Fin (d p.1) ↪o Fin m)
      (he : e ∈ E p m) : e.trans f ∈ E p n := by
    obtain ⟨w, hw, ⟨x, hxL, rfl⟩, hwmax⟩ := he
    let emb : BIdx m ↪ BIdx n := ⟨mapBIdx f, (hmapBIdx_strict f).injective⟩
    have hsupp := Finsupp.support_mapDomain_embedding emb (linEquiv m x)
    refine ⟨Finsupp.mapDomain emb (linEquiv m x), fun h0 ↦ hw (Finsupp.support_eq_empty.mp
        (Finset.map_eq_empty.mp (hsupp.symm.trans (by simp [h0])))),
      ⟨F.map f.toEmbedding x, L.map_mem f.toEmbedding hxL, hlin_nat f x⟩,
      le_antisymm (Finset.max'_le _ _ _ fun b hb ↦ by
        rw [hsupp, Finset.mem_map] at hb; obtain ⟨a, ha, rfl⟩ := hb
        exact (hmapBIdx_strict f).monotone (hwmax ▸ Finset.le_max' _ a ha))
      (Finset.le_max' _ (emb ⟨p, e⟩) <| by
        rw [hsupp, Finset.mem_map]; exact ⟨⟨p, e⟩, hwmax ▸ Finset.max'_mem _ _, rfl⟩)⟩
  choose P_p N_p hP_p using fun p : Idx ↦ exists_poly_of_oi_closed (d p.1) (E p) (hE_oi p)
  refine ⟨∑ p : Idx, P_p p, Finset.univ.sup N_p, fun n hn ↦ ?_⟩
  rw [((linEquiv n).submoduleMap (L.carrier n)).finrank_eq, finrank_eq_card_pivots (W n),
    Nat.card_congr (⟨fun ⟨⟨p, e⟩, h⟩ ↦ ⟨p, e, h⟩, fun ⟨p, e, h⟩ ↦ ⟨⟨p, e⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ : _ ≃ Σ p : Idx, E p n),
    Nat.card_sigma, Nat.cast_sum]
  change _ = Polynomial.evalRingHom (n : ℚ) (∑ p : Idx, P_p p); rw [map_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    hP_p p n ((Finset.le_sup (f := N_p) (Finset.mem_univ p)).trans hn)

/-- **Church–Ellenberg–Farb dimension polynomiality**: for any finitely generated
$\mathrm{FI}$-module `M` over a field `K`, $n \mapsto \dim_K(M_n)$ is eventually given by a
unique rational polynomial. -/
theorem IsFinitelyGenerated.existsUnique_finrank_polynomial
    {K : Type u} [Field K] {M : FIModule.{u, v} K} (hM : M.IsFinitelyGenerated) :
    ∃! P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      (Module.finrank K (M.obj n) : ℚ) = P.eval (n : ℚ) := by
  classical
  obtain ⟨S, hS⟩ := hM
  let r := S.card; let eS : Fin r ≃ S := S.equivFin.symm
  let d : Fin r → ℕ := fun i ↦ (eS i).1.1; let v : ∀ i : Fin r, M.obj (d i) := fun i ↦ (eS i).1.2
  let F : FIModule.{u, u} K := directSum fun i : Fin r ↦ freeMod K (d i)
  let φ (i : Fin r) : Hom (freeMod K (d i)) M := (freeModHomEquiv K (d i) M).symm (v i)
  let toF (n : ℕ) := DirectSum.toModule K (Fin r) (M.obj n) fun i ↦ (φ i).toFun n
  let Φ : Hom F M :=
    { toFun := toF
      naturality := fun {m n} f x ↦ DirectSum.induction_on
        (motive := fun x : ⨁ i : Fin r, (freeMod K (d i)).obj m ↦
          toF n ((DirectSum.lmap fun j ↦ (freeMod K (d j)).map f) x) = M.map f (toF m x))
        x (by simp)
        (fun i y ↦ by
          change toF n ((DirectSum.lmap fun j ↦ (freeMod K (d j)).map f)
            (DirectSum.lof K _ _ i y)) = M.map f (toF m (DirectSum.lof K _ _ i y))
          dsimp only [toF]
          rw [DirectSum.lmap_lof, DirectSum.toModule_lof, DirectSum.toModule_lof, (φ i).naturality])
        (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]) }
  have hΦ_surj (n : ℕ) : Function.Surjective (Φ.toFun n) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hS n, Submodule.span_le]
    rintro _ ⟨⟨m₀, y₀⟩, hp, f, rfl⟩
    let i := eS.symm ⟨⟨m₀, y₀⟩, hp⟩
    have hi : (⟨d i, v i⟩ : Σ k, M.obj k) = ⟨m₀, y₀⟩ :=
      congrArg Subtype.val (eS.apply_symm_apply ⟨⟨m₀, y₀⟩, hp⟩)
    let f' : (FISet.orderedTuple (d i)).obj n :=
      (Fin.castOrderIso (congrArg Sigma.fst hi)).toEquiv.toEmbedding.trans f
    let g' : (freeMod K (d i)).obj n := Finsupp.single f' (1 : K)
    refine ⟨DirectSum.lof K _ (fun j ↦ (freeMod K (d j)).obj n) i g', ?_⟩
    change toF n (DirectSum.lof K _ _ i g') = _
    dsimp only [toF]; rw [DirectSum.toModule_lof]
    change ((freeModHomEquiv K (d i) M).symm (v i)).toFun n (Finsupp.single f' (1 : K)) = _
    rw [freeModHomEquiv_symm_single, one_smul]
    have hmap_eq : ∀ {a b : ℕ} {x : M.obj a} {y : M.obj b}
        (h : (⟨a, x⟩ : Σ k, M.obj k) = ⟨b, y⟩) (f : Fin b ↪ Fin n),
        M.map ((Fin.castOrderIso (congrArg Sigma.fst h)).toEquiv.toEmbedding.trans f) x =
          M.map f y := fun h _ ↦ by cases h; rfl
    exact hmap_eq hi f
  obtain ⟨P_K, N_K, hker_poly⟩ := exists_poly_finrank_fisubmodule_directSum_freeMod d Φ.ker
  let P_F : Polynomial ℚ := ∑ i : Fin r, descPochhammer ℚ (d i)
  have hM_poly : ∀ n ≥ N_K, (Module.finrank K (M.obj n) : ℚ) = (P_F - P_K).eval (n : ℚ) := by
    intro n hn
    have _ (i : Fin r) : Module.Finite K ((freeMod K (d i)).obj n) :=
      FISet.isFiniteDegree_linearize K (FISet.isFiniteDegree_orderedTuple (d i)) n
    have _ : Module.Finite K (F.obj n) := isFiniteDegree_directSum
      (fun i : Fin r ↦ FISet.isFiniteDegree_linearize K (FISet.isFiniteDegree_orderedTuple (d i))) n
    have hF_poly : (Module.finrank K (F.obj n) : ℚ) = P_F.eval (n : ℚ) := by
      change (Module.finrank K (⨁ i : Fin r, (freeMod K (d i)).obj n) : ℚ) = _
      rw [Module.finrank_directSum (R := K) (fun i : Fin r ↦ (freeMod K (d i)).obj n), Nat.cast_sum]
      change _ = Polynomial.evalRingHom (n : ℚ) (∑ i : Fin r, descPochhammer ℚ (d i))
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [finrank_freeMod, Polynomial.coe_evalRingHom, descPochhammer_eval_eq_descFactorial]
    have hrank := LinearMap.finrank_range_add_finrank_ker (Φ.toFun n)
    rw [LinearMap.range_eq_top.mpr (hΦ_surj n), finrank_top] at hrank
    have hrankQ : (Module.finrank K (M.obj n) : ℚ) + Module.finrank K (Φ.ker.carrier n) =
        Module.finrank K (F.obj n) := by exact_mod_cast hrank
    rw [Polynomial.eval_sub, ← hF_poly, ← hker_poly n hn]; linarith
  exact ⟨P_F - P_K, ⟨N_K, hM_poly⟩, fun Q ⟨N', hQ⟩ ↦ FISet.polynomial_eq_of_eventually_eval_nat
    (N := max N_K N') fun n hn ↦ (hQ n (by omega)).symm.trans (hM_poly n (by omega))⟩

end FIModule

/-! ### 5. Concrete and Separation Witnesses -/

namespace FIGraph

/-- Concrete witness: `edgeAt k` is not induced, yet is eventually embedding-induced and its
`tailCompl` is globally embedding-induced and finitely generated. -/
theorem tailCompl_witness_edgeAt (k : ℕ) :
    ¬ (edgeAt k).IsInduced ∧ (edgeAt k).IsEventuallyEmbeddingInduced ∧
    ((edgeAt k).tailCompl (isFinitelyGenerated_edgeAt k)).IsEmbeddingInduced ∧
    ((edgeAt k).tailCompl (isFinitelyGenerated_edgeAt k)).IsFinitelyGenerated :=
  ⟨not_isInduced_edgeAt k, (isFinitelyGenerated_edgeAt k).isEventuallyEmbeddingInduced,
    isEmbeddingInduced_tailCompl (isFinitelyGenerated_edgeAt k),
    isFinitelyGenerated_tailCompl (isFinitelyGenerated_edgeAt k)⟩

/-- Concrete copy-count witness: $\mathrm{copyCount}(K_n, K_2) = \frac{1}{2} n(n - 1)$. -/
theorem copyCount_top_fin_two_complete (n : ℕ) [Fintype (complete.vertices.obj n)] :
    ((complete.graph n).copyCount (⊤ : SimpleGraph (Fin 2)) : ℚ) =
      (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X * (Polynomial.X - 1))).eval (n : ℚ) := by
  have hmul := SimpleGraph.copyCount_mul_card_aut_eq_card_emb
    (complete.graph n) (⊤ : SimpleGraph (Fin 2))
  have haut : Nat.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [Nat.card_congr (⟨fun e ↦ e.toEquiv, fun σ ↦ ⟨σ, fun {a b} ↦ σ.injective.ne_iff⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ Equiv.Perm (Fin 2)), Nat.card_eq_fintype_card]; decide
  have hemb : Nat.card {f : Fin 2 ↪ complete.vertices.obj n //
      ∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u v → (complete.graph n).Adj (f u) (f v)} =
      n.descFactorial 2 :=
    (Nat.card_congr (⟨Subtype.val, fun f ↦ ⟨f, fun _ _ h ↦ f.injective.ne h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ (Fin 2 ↪ Fin n))).trans <| by
        rw [← FISet.orderedTuple_obj 2 n, FISet.natCard_orderedTuple]
  have hq : (((complete.graph n).copyCount (⊤ : SimpleGraph (Fin 2)) : ℕ) : ℚ) * 2 =
      (n.descFactorial 2 : ℚ) := by exact_mod_cast (by rwa [haut, hemb] at hmul)
  have hdesc : (n.descFactorial 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    rw [← descPochhammer_eval_eq_descFactorial ℚ n 2, descPochhammer_succ_right,
      descPochhammer_one]; simp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]; linarith

private lemma aut_card_bot_fin_one :
    Nat.card ((⊥ : SimpleGraph (Fin 1)) ≃g (⊥ : SimpleGraph (Fin 1))) = 1 :=
  have : Unique ((⊥ : SimpleGraph (Fin 1)) ≃g (⊥ : SimpleGraph (Fin 1))) :=
    ⟨⟨SimpleGraph.Iso.refl⟩, fun e ↦ RelIso.ext fun x ↦ Subsingleton.elim (e x) x⟩
  Nat.card_unique

/-- Separation witness: `bot FISet.powerset` has $K_1$-copy count $2^n$ (not polynomial). -/
theorem not_exists_copyCount_polynomial_bot_powerset :
    ¬ ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      ((⊥ : SimpleGraph (Finset (Fin n))).copyCount (⊥ : SimpleGraph (Fin 1)) : ℚ) =
        P.eval (n : ℚ) := fun ⟨P, N, hP⟩ ↦
  FISet.not_exists_card_polynomial_powerset ⟨P, N, fun n hn ↦ by
    have hmul := SimpleGraph.copyCount_mul_card_aut_eq_card_emb
      (⊥ : SimpleGraph (Finset (Fin n))) (⊥ : SimpleGraph (Fin 1))
    rw [aut_card_bot_fin_one, mul_one] at hmul; rw [← hP n hn, hmul]; congr 1
    exact (Nat.card_congr ⟨fun f ↦ f.1 0, fun v ↦ ⟨⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun _ _ h ↦ h.elim⟩, fun f ↦ Subtype.ext (Function.Embedding.ext fun i ↦ by
        rw [Subsingleton.elim i 0]; rfl), fun _ ↦ rfl⟩).symm⟩

/-- Separation witness: `bot FISet.powerset` has induced $K_1$-copy count $2^n$ (not poly). -/
theorem not_exists_inducedSubgraphCopyCount_polynomial_bot_powerset :
    ¬ ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      (((bot FISet.powerset).graph n).inducedSubgraphCopyCount (⊥ : SimpleGraph (Fin 1)) : ℚ) =
        P.eval (n : ℚ) := fun ⟨P, N, hP⟩ ↦
  FISet.not_exists_card_polynomial_powerset ⟨P, N, fun n hn ↦ by
    have : Finite ((bot FISet.powerset).vertices.obj n) := FISet.isFiniteDegree_powerset n
    have hmul := SimpleGraph.inducedSubgraphCopyCount_mul_card_aut
      ((bot FISet.powerset).graph n) (⊥ : SimpleGraph (Fin 1))
    rw [aut_card_bot_fin_one, mul_one] at hmul; rw [← hP n hn, hmul]; congr 1
    exact (Nat.card_congr ⟨fun f ↦ f 0, fun v ↦ ⟨⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      Iff.rfl⟩, fun f ↦ RelEmbedding.ext fun i ↦ by rw [Subsingleton.elim i 0]; rfl,
      fun _ ↦ rfl⟩).symm⟩

end FIGraph

namespace FIModule

/-- Concrete torsion witness: `degZeroTorsion ℚ` has dimension `1` at `0` and `0` for `n ≥ 1`. -/
theorem finrank_degZeroTorsion_rat_eventually_zero :
    Module.finrank ℚ ((degZeroTorsion ℚ).obj 0) = 1 ∧
      ∀ n ≥ 1, (Module.finrank ℚ ((degZeroTorsion ℚ).obj n) : ℚ) =
        (0 : Polynomial ℚ).eval (n : ℚ) :=
  ⟨finrank_degZeroTorsion_zero ℚ, fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [finrank_degZeroTorsion_succ]⟩

/-- Separation witness: `FISet.powerset.linearize ℚ` has dimension $2^n$ (not polynomial). -/
theorem not_exists_finrank_polynomial_linearize_powerset :
    ¬ ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      (Module.finrank ℚ ((FISet.powerset.linearize ℚ).obj n) : ℚ) = P.eval (n : ℚ) :=
  fun ⟨P, N, hP⟩ ↦ FISet.not_exists_card_polynomial_powerset ⟨P, N, fun n hn ↦ by
    have := hP n hn; rwa [finrank_linearize_powerset_rat, ← FISet.natCard_powerset] at this⟩

end FIModule
