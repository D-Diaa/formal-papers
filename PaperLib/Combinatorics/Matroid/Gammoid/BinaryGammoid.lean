module

public import PaperLib.Combinatorics.Matroid.Gammoid.Defs
public import PaperLib.Combinatorics.Matroid.Gammoid.BinarySplitting
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

import PaperLib.Combinatorics.Matroid.Gammoid.Closure
import PaperLib.Combinatorics.Matroid.Gammoid.StrongBaseOrderable
import PaperLib.Combinatorics.Matroid.EsSplitting.Basic
import PaperLib.Combinatorics.StructuralDecomposition.TutteProof
import PaperLib.Combinatorics.StructuralDecomposition.ContractibleEdge
import PaperLib.Combinatorics.StructuralDecomposition.SignedLift
import PaperLib.Combinatorics.StructuralDecomposition.TwoSumSplit

/-!
# Excluded-Minor and Binary-Splitting Characterizations of Binary Gammoids

This module proves the excluded-minor characterization of binary gammoids (Ingleton--Piff 1973 /
Brylawski 1971) and the 3-element binary-splitting characterization of gammoid preservation for
binary gammoids (Raghunathan--Shikare--Waphare 1998; Borse--Dalvi--Shikare 2009;
Solanki--Mundhe--Dhotre 2023).

## Main declarations

- `PaperLib.Matroid.isGammoid_of_isBinary_not_hasIsoMinor_cycleMatroidK4`,
  `PaperLib.Matroid.isGammoid_iff_not_hasIsoMinor_cycleMatroidK4`: a finite binary matroid `M` is
  a gammoid if and only if it has no minor isomorphic to $M(K_4)$.
- `PaperLib.Matroid.isGammoid_binarySplit_of_not_hasIsoMinor`: if `M` is a binary gammoid
  avoiding $M(G_1)$ (`PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid`) and $M(G_3)$
  (`PaperLib.Graph.doubledTriangle.cycleMatroid`), then `PaperLib.Matroid.binarySplit M T` is a
  gammoid for every `T`.
- `PaperLib.Matroid.isIso_binarySplit_triangleTwoDoublesLoop_cycleMatroidK4`,
  `PaperLib.Matroid.isIso_binarySplit_doubledTriangle_cycleMatroidK4`: explicit 3-element
  splitting witnesses producing $M(K_4)$ from $M(G_1)$ and $M(G_3)$.
- `PaperLib.Matroid.forall_ncard_eq_three_isGammoid_binarySplit_iff`: for a binary gammoid `M`,
  every 3-element binary splitting `PaperLib.Matroid.binarySplit M T` is a gammoid if and only if
  `M` avoids $M(G_1)$ and $M(G_3)$.

## References

- T. H. Brylawski, *A Combinatorial Model for Series-Parallel Networks*, Transactions of the
  American Mathematical Society (1971), `doi:10.1090/s0002-9947-1971-0288039-7`.
- J. H. Mason, *On a Class of Matroids Arising From Paths in Graphs*, Proceedings of the London
  Mathematical Society, s3-25(1) (1972), 55–74, `doi:10.1112/plms/s3-25.1.55`.
- A. W. Ingleton and M. J. Piff, *Gammoids and transversal matroids*, Journal of Combinatorial
  Theory, Series B, 15(1) (1973), 51–68, `doi:10.1016/0095-8956(73)90031-2`.
- T. T. Raghunathan, M. M. Shikare, and B. N. Waphare, *Splitting in a binary matroid*,
  Discrete Mathematics (1998), `doi:10.1016/s0012-365x(97)00202-1`.
- Y. M. Borse, K. Dalvi, and M. M. Shikare, *Forbidden-minor characterization for the class of
  graphic element splitting matroids*, Discussiones Mathematicae Graph Theory (2009),
  `doi:10.7151/dmgt.1469`.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011),
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
- A. Schrijver, *Combinatorial Optimization. Polyhedra and Efficiency*, Springer (2003).
-/

public section

open Set Function Submodule
open scoped Graph symmDiff

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Self-Duality of $M(K_4)$ and Excluded Binary Graphic Minors -/

section ExcludedBinaryMinors

private def k4EdgeFun : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(0, 3)
  | 3 => s(1, 2) | 4 => s(1, 3) | 5 => s(2, 3)

private def k4IncFun : Fin 6 → Fin 4 → ZMod 2 :=
  ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]]

private lemma k4IncFun_ne_zero (i : Fin 6) : k4IncFun i ≠ 0 := fun h0 ↦
  let ⟨v, hv⟩ := (by decide : ∀ j : Fin 6, ∃ v : Fin 4, k4IncFun j v ≠ 0) i
  hv (congr_fun h0 v)

private lemma k4IncFun_inj : Injective k4IncFun := fun a b h ↦
  (by decide : ∀ x y : Fin 6, (∀ v : Fin 4, k4IncFun x v = k4IncFun y v) → x = y) a b
    (congr_fun h)

private noncomputable def k4EdgeEquiv :
    Fin 6 ≃ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) :=
  Equiv.ofBijective
    (fun i ↦ ⟨k4EdgeFun i, by rw [Graph.edgeSet_ofSimpleGraph]; fin_cases i <;> simp [k4EdgeFun]⟩)
    ⟨fun i j h ↦ by have h' := congrArg Subtype.val h; revert i j h'; decide,
     fun ⟨e, he⟩ ↦ by
      rw [Graph.edgeSet_ofSimpleGraph] at he; induction e using Sym2.ind with | _ a b =>
      obtain ⟨i, hi⟩ := (by decide : ∀ x y : Fin 4, x ≠ y → ∃ i : Fin 6, k4EdgeFun i = s(x, y))
        a b (by simpa [SimpleGraph.mem_edgeSet] using he)
      exact ⟨i, Subtype.ext hi⟩⟩

private lemma k4EdgeFun_graphIncVec (i : Fin 6) :
    graphIncVec (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) (k4EdgeFun i) =
      k4IncFun i := by
  let p : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hl : (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).IsLink
      (k4EdgeFun i) (p i).1 (p i).2 := by
    rw [Graph.ofSimpleGraph_isLink]; fin_cases i <;> simp [p, k4EdgeFun]
  ext v; rw [graphIncVec_of_isLink hl v]
  fin_cases i <;> fin_cases v <;> simp [p, k4IncFun, Fin.ext_iff]

private lemma cycleMatroidK4_iso_vec :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid.IsIso
      (vectorMatroid (ZMod 2) k4IncFun Set.univ) := by
  rw [cycleMatroid_eq_vectorMatroid_zmod_two]
  refine vectorMatroid_isIso_of_equiv (k4EdgeEquiv.symm.trans (Equiv.Set.univ (Fin 6)).symm)
    LinearMap.id LinearMap.ker_id fun x ↦ ?_
  have hx : x.1 = k4EdgeFun (k4EdgeEquiv.symm x) :=
    (congrArg Subtype.val (k4EdgeEquiv.apply_symm_apply x)).symm
  rw [LinearMap.id_apply, hx, k4EdgeFun_graphIncVec]; rfl

private lemma vectorMatroid_fin6_indep_triple (u : Fin 6 → Fin 4 → ZMod 2)
    (hne0 : ∀ i, u i ≠ 0) (hinj : Injective u) {S : Finset (Fin 6)} (hS : S.card = 3) :
    (vectorMatroid (ZMod 2) u Set.univ).Indep (S : Set (Fin 6)) ↔ ∑ i ∈ S, u i ≠ 0 := by
  classical
  rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ _),
    linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
  refine ⟨fun h ↦ h S Subset.rfl (Finset.card_pos.mp (by omega)), fun hsum t ht hne ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le ((Finset.card_le_card ht).trans_eq hS) with hlt | heq
  · rcases (by have := hne.card_pos; omega : t.card = 1 ∨ t.card = 2) with h1 | h2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simpa using hne0 a
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2; rw [Finset.sum_pair hab]; intro h0
      have hz : ∀ x : Fin 4 → ZMod 2, x + x = 0 := fun _ ↦
        funext fun _ ↦ (by decide : ∀ z : ZMod 2, z + z = 0) _
      exact hab (hinj (by simpa [add_assoc, hz] using congrArg (· + u b) h0))
  · rwa [Finset.eq_of_subset_of_card_le ht (hS.trans heq.symm).le]

private lemma vectorMatroid_k4Inc_rank : (vectorMatroid (ZMod 2) k4IncFun Set.univ).rank = 3 := by
  rw [vectorMatroid_rank_eq_finrank]
  let f0 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g ↦ ∑ v : Fin 4, g v, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hle : span (ZMod 2) (k4IncFun '' Set.univ) ≤ LinearMap.ker f0 := Submodule.span_le.mpr
    fun _ ⟨i, _, hi⟩ ↦ by rw [← hi]; change ∑ v : Fin 4, k4IncFun i v = 0; fin_cases i <;> decide
  have h1 := LinearMap.finrank_range_add_finrank_ker f0
  rw [show LinearMap.range f0 = ⊤ from eq_top_iff.mpr
      fun c _ ↦ ⟨fun v ↦ if v = 0 then c else 0, by simp [f0]⟩,
    finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  have hsp : (vectorMatroid (ZMod 2) k4IncFun Set.univ).Indep
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) :=
    (vectorMatroid_fin6_indep_triple k4IncFun k4IncFun_ne_zero k4IncFun_inj (by decide)).mpr
      (by decide)
  have hrk := vectorMatroid_rk_eq_finrank (ZMod 2) k4IncFun Set.univ
    (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))
  rw [inter_univ, hsp.rk_eq_ncard, ncard_coe_finset] at hrk
  have hfm : Module.finrank (ZMod 2)
      (span (ZMod 2) (k4IncFun '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)))) ≤
      Module.finrank (ZMod 2) (span (ZMod 2) (k4IncFun '' Set.univ)) :=
    Submodule.finrank_mono (Submodule.span_mono (image_mono (subset_univ _)))
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f0) = 3 := by omega
  have hupper := (Submodule.finrank_mono hle).trans_eq hker_dim
  have hc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  omega

private lemma cycleMatroidK4_selfDual :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid✶.IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  classical
  let w : Fin 6 → Fin 4 → ZMod 2 := fun i ↦ k4IncFun (5 - i)
  let M₁ := vectorMatroid (ZMod 2) k4IncFun Set.univ
  let M₂ := vectorMatroid (ZMod 2) w Set.univ
  have _ : M₁.Finite := ⟨Set.finite_univ⟩; have _ : M₂.Finite := ⟨Set.finite_univ⟩
  obtain ⟨e₂₁⟩ : M₂.IsIso M₁ := vectorMatroid_isIso_of_equiv ((Equiv.Set.univ (Fin 6)).trans
    ⟨fun i ↦ 5 - i, fun i ↦ 5 - i, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩ |>.trans (Equiv.Set.univ (Fin 6)).symm)
    LinearMap.id LinearMap.ker_id fun _ ↦ rfl
  have hrk₁ : M₁.rank = 3 := vectorMatroid_k4Inc_rank
  have hrk₂ : M₂.rank = 3 := by rw [e₂₁.rank_eq, hrk₁]
  have hB : ∀ {N : Matroid (Fin 6)} [N.Finite] {B : Set (Fin 6)},
      N.IsBase B ↔ N.Indep B ∧ B.ncard = N.rank := fun {N} _ {B} ↦
    ⟨fun h ↦ ⟨h.indep, h.ncard_eq_rank⟩, fun ⟨h, hc⟩ ↦ by
      obtain ⟨B', hB', hBB'⟩ := h.exists_isBase_superset
      rwa [eq_of_subset_of_ncard_le hBB' (hB'.ncard_eq_rank ▸ hc.ge) hB'.finite]⟩
  have hchar2 : ∀ x : Fin 4 → ZMod 2, x + x = 0 := fun _ ↦
    funext fun _ ↦ (by decide : ∀ t : ZMod 2, t + t = 0) _
  have hdual_eq : M₁✶ = M₂ := by
    refine ext_isBase rfl fun B _ ↦ ?_
    obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin 6), (S : Set (Fin 6)) = B :=
      ⟨B.toFinite.toFinset, B.toFinite.coe_toFinset⟩
    rw [dual_isBase_iff, show M₁.E \ (S : Set (Fin 6)) = ((Sᶜ : Finset (Fin 6)) : Set (Fin 6)) by
        ext x; simp [M₁],
      hB, hB, ncard_coe_finset, ncard_coe_finset, hrk₁, hrk₂, Finset.card_compl, Fintype.card_fin,
      show 6 - S.card = 3 ↔ S.card = 3 by omega]
    refine and_congr_left fun h3 ↦ ?_
    have hSc : Sᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hinj_w : Injective w := fun a b h ↦ by have h' := k4IncFun_inj h; revert a b h'; decide
    have hsum_eq : ∑ i ∈ Sᶜ, k4IncFun i = ∑ i ∈ S, w i := by
      have h1' : ∑ i ∈ Sᶜ, k4IncFun i + ∑ i ∈ S, k4IncFun i = fun _ ↦ 1 := by
        rw [← (funext (by decide) : ∑ i : Fin 6, k4IncFun i = fun _ ↦ 1),
          ← Finset.sum_union disjoint_compl_left]; congr 1; ext x; simp
      have h2' : ∑ i ∈ S, w i = ∑ i ∈ S, ((fun _ ↦ 1) + k4IncFun i) :=
        Finset.sum_congr rfl fun i _ ↦ funext fun v ↦ by
          have hp := (by decide : ∀ j : Fin 6, ∀ u : Fin 4, k4IncFun j u + w j u = 1) i v
          exact (by decide : ∀ a b : ZMod 2, a + b = 1 → b = 1 + a) _ _ hp
      rw [h2', Finset.sum_add_distrib, Finset.sum_const, h3,
        show (3 • (fun _ : Fin 4 ↦ (1 : ZMod 2))) = fun _ ↦ 1 from funext (by decide),
        ← h1', add_assoc, hchar2, add_zero]
    rw [vectorMatroid_fin6_indep_triple k4IncFun k4IncFun_ne_zero k4IncFun_inj hSc,
      vectorMatroid_fin6_indep_triple w (fun i ↦ k4IncFun_ne_zero _) hinj_w h3, hsum_eq]
  obtain ⟨eK4⟩ := cycleMatroidK4_iso_vec
  exact _root_.Matroid.IsIso.trans ⟨eK4.dual⟩
    (by rw [hdual_eq]; exact _root_.Matroid.IsIso.trans ⟨e₂₁⟩ cycleMatroidK4_iso_vec.symm)

private lemma fanoMatroid_hasIsoMinor_cycleMatroidK4 :
    fanoMatroid.HasIsoMinor
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  let K4 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  let φ : Fin 6 → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
  have hφ_inj : Injective φ := fun _ _ h ↦ by simpa [φ, Fin.ext_iff] using h
  have hE1 : (fanoMatroid ＼ {6}).E = Set.range φ := by
    ext x; simp only [delete_ground, fanoMatroid_ground, mem_sdiff, mem_univ, mem_singleton_iff,
      true_and, mem_range, φ]
    exact ⟨fun hx ↦ ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ Fin.ne_of_lt i.2⟩
  let L : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun u ↦ ![u 0, u 1, u 2, u 0 + u 1 + u 2]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp [add_assoc, add_comm, add_left_comm]
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp [mul_add] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hEq ↦ by
    have h0 := congr_fun hEq 0; have h1 := congr_fun hEq 1; have h2 := congr_fun hEq 2
    ext k; fin_cases k <;> assumption
  let ψ : Fin 6 → Fin 6 := ![2, 4, 5, 0, 3, 1]
  let e : (Set.range φ) ≃ E(K4) :=
    (Equiv.ofInjective φ hφ_inj).symm.trans ((Equiv.ofBijective ψ (by decide)).trans k4EdgeEquiv)
  refine ⟨fanoMatroid ＼ {6}, by simpa using contract_delete_isMinor fanoMatroid ∅ {6}, ?_⟩
  rw [show fanoMatroid ＼ {6} = vectorMatroid (ZMod 2) fanoVec (Set.range φ) from by
      rw [← hE1]; change (vectorMatroid (ZMod 2) fanoVec Set.univ) ＼ {6} = _
      rw [vectorMatroid_delete]; rfl,
    cycleMatroid_eq_vectorMatroid_zmod_two]
  refine vectorMatroid_isIso_of_equiv e L hker fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨i, rfl⟩ := hx
  have hev : (e ⟨φ i, mem_range_self i⟩).1 = k4EdgeFun (ψ i) :=
    congrArg (fun k ↦ k4EdgeFun (ψ k)) ((Equiv.ofInjective φ hφ_inj).symm_apply_apply i)
  rw [hev, k4EdgeFun_graphIncVec]; ext v; fin_cases i <;> fin_cases v <;> decide

private lemma fanoMatroid_dual_hasIsoMinor_cycleMatroidK4 :
    fanoMatroid✶.HasIsoMinor
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
  (hasIsoMinor_dual_iff.mpr fanoMatroid_hasIsoMinor_cycleMatroidK4).trans
    cycleMatroidK4_selfDual.hasIsoMinor

private lemma bondMatroidK5_hasIsoMinor_cycleMatroidK4 :
    bondMatroidK5.HasIsoMinor
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  let K4 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  let K5 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))
  let D : Set (Sym2 (Fin 5)) := {s(0, 4), s(1, 4), s(2, 4), s(3, 4)}
  have hE : (E(K5) \ D) = (Sym2.map Fin.castSucc) '' E(K4) := by
    ext e; rw [Graph.edgeSet_ofSimpleGraph, Graph.edgeSet_ofSimpleGraph]
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_sdiff, SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.top_adj, mem_insert_iff, mem_singleton_iff, mem_image, D]
    fin_cases a <;> fin_cases b <;> decide
  let e : E(K4) ≃ ↑(E(K5) \ D) := Equiv.ofBijective
    (fun x ↦ ⟨Sym2.map Fin.castSucc x.1, hE ▸ mem_image_of_mem _ x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Sym2.map.injective (Fin.castSucc_injective (n := 4))
        (congrArg Subtype.val h)),
     fun ⟨_, hy⟩ ↦ let ⟨x, hx, h⟩ := hE ▸ hy; ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    { toFun := fun g i ↦ if h : i.1 < 4 then g ⟨i.1, h⟩ else 0
      map_add' := fun _ _ ↦ by ext i; by_cases hi : i.1 < 4 <;> simp [hi]
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : i.1 < 4 <;> simp [hi] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hEq ↦ by
    ext i; simpa [L, i.isLt] using congr_fun hEq i.castSucc
  have hk5_minor : cycleMatroidK5.HasIsoMinor K4.cycleMatroid := by
    refine ⟨cycleMatroidK5 ＼ D, by simpa using contract_delete_isMinor cycleMatroidK5 ∅ D, ?_⟩
    symm; rw [cycleMatroidK5_def, cycleMatroid_eq_vectorMatroid_zmod_two,
      cycleMatroid_eq_vectorMatroid_zmod_two, vectorMatroid_delete]
    refine vectorMatroid_isIso_of_equiv e L hker fun ⟨x, hx⟩ ↦ ?_
    rw [Graph.edgeSet_ofSimpleGraph] at hx; induction x using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [SimpleGraph.mem_edgeSet] using hx
    have hl4 : K4.IsLink s(a, b) a b := (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, by simpa⟩
    have hl5 : K5.IsLink s(a.castSucc, b.castSucc) a.castSucc b.castSucc :=
      (Graph.ofSimpleGraph_isLink ..).mpr
        ⟨rfl, by simpa using (Fin.castSucc_injective (n := 4)).ne hab⟩
    have ha := a.isLt; have hb := b.isLt
    ext i; change (if h : i.1 < 4 then graphIncVec K4 s(a, b) ⟨i.1, h⟩ else 0) =
      graphIncVec K5 s(a.castSucc, b.castSucc) i
    rw [graphIncVec_of_isLink hl5]
    by_cases hi : i.1 < 4
    · simp only [hi, ↓reduceDIte]; rw [graphIncVec_of_isLink hl4]
      simp only [Fin.ext_iff, Fin.val_castSucc]
    · simp only [hi, ↓reduceDIte]; have hi4 : i = 4 := by omega
      subst hi4; simp [Fin.ext_iff, Fin.val_castSucc, ha.ne', hb.ne']
  rw [bondMatroidK5_def]
  exact (hasIsoMinor_dual_iff.mpr hk5_minor).trans cycleMatroidK4_selfDual.hasIsoMinor

private def k33EndPts : Fin 6 → (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) :=
  ![(Sum.inl 1, Sum.inr 0), (Sum.inl 2, Sum.inr 0), (Sum.inl 0, Sum.inr 2),
    (Sum.inl 2, Sum.inr 1), (Sum.inl 1, Sum.inr 2), (Sum.inl 2, Sum.inr 2)]

private def k33SixEdge (i : Fin 6) : Sym2 (Fin 3 ⊕ Fin 3) := s((k33EndPts i).1, (k33EndPts i).2)

private lemma bondMatroidK33_hasIsoMinor_cycleMatroidK4 :
    bondMatroidK33.HasIsoMinor
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  let K4 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  let K33 := Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))
  let C : Set (Sym2 (Fin 3 ⊕ Fin 3)) := {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 1)}
  let D : Set (Sym2 (Fin 3 ⊕ Fin 3)) := {s(Sum.inl 0, Sum.inr 1)}
  let W : Submodule (ZMod 2) ((Fin 3 ⊕ Fin 3) → ZMod 2) :=
    span (ZMod 2) (graphIncVec K33 '' (C ∩ E(K33)))
  let q : ((Fin 3 ⊕ Fin 3) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun f ↦ ![f (Sum.inl 0) + f (Sum.inr 0),
        f (Sum.inl 1) + f (Sum.inr 1), f (Sum.inl 2), f (Sum.inr 2)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_assoc, add_comm, add_left_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add] }
  have hc0 : K33.IsLink s(Sum.inl 0, Sum.inr 0) (Sum.inl 0) (Sum.inr 0) :=
    (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, by simp⟩
  have hc1 : K33.IsLink s(Sum.inl 1, Sum.inr 1) (Sum.inl 1) (Sum.inr 1) :=
    (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, by simp⟩
  have hker : LinearMap.ker q = W := by
    refine le_antisymm (fun f hf ↦ ?_) (span_le.mpr ?_)
    · rw [LinearMap.mem_ker] at hf
      have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have hfeq : f = f (Sum.inl 0) • graphIncVec K33 s(Sum.inl 0, Sum.inr 0) +
          f (Sum.inl 1) • graphIncVec K33 s(Sum.inl 1, Sum.inr 1) := by
        ext x; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          graphIncVec_of_isLink hc0, graphIncVec_of_isLink hc1]
        have h2 : f (Sum.inl 2) = 0 := congr_fun hf 2
        have h3 : f (Sum.inr 2) = 0 := congr_fun hf 3
        rcases x with a | b
        · fin_cases a <;> simp [hz _ _ (congr_fun hf 0), hz _ _ (congr_fun hf 1), h2]
        · fin_cases b <;> simp [hz _ _ (congr_fun hf 0), hz _ _ (congr_fun hf 1), h3]
      rw [hfeq]; exact add_mem (smul_mem _ _ (subset_span ⟨_, ⟨Or.inl rfl, hc0.edge_mem⟩, rfl⟩))
        (smul_mem _ _ (subset_span ⟨_, ⟨Or.inr rfl, hc1.edge_mem⟩, rfl⟩))
    · rintro _ ⟨e, ⟨rfl | rfl, _⟩, rfl⟩ <;> change q (graphIncVec K33 _) = 0 <;>
        ext i <;> fin_cases i <;>
        simp [q, graphIncVec_of_isLink hc0, graphIncVec_of_isLink hc1,
          (by decide : (1 : ZMod 2) + 1 = 0)]
  have hE : ((E(K33) \ C) \ D) = Set.range k33SixEdge := by
    ext e; rw [Graph.edgeSet_ofSimpleGraph]
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_range, C, D]
    induction e using Sym2.ind with | _ a b =>
    rcases a with i | i <;> rcases b with j | j
    · simp only [SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inl, Bool.false_eq_true, and_false, and_true, or_self, false_and, false_iff]
      rintro ⟨k, hk⟩; revert i j k hk; decide
    · simp only [SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inr, Sum.isRight_inl, Sum.isLeft_inr, true_and]
      revert i j; decide
    · simp only [SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj, Sum.isLeft_inr,
        Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, true_and]
      revert i j; decide
    · simp only [SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, and_false, and_true, or_self, false_and, false_iff]
      rintro ⟨k, hk⟩; revert i j k hk; decide
  have hk33_inj : Injective k33SixEdge := fun a b hab ↦ by revert a b hab; decide
  have hk33_minor : cycleMatroidK33.HasIsoMinor K4.cycleMatroid := by
    refine ⟨cycleMatroidK33 ／ C ＼ D, contract_delete_isMinor _ _ _, ?_⟩
    rw [show cycleMatroidK33 ／ C ＼ D =
        vectorMatroid (ZMod 2) (Submodule.mkQ W ∘ graphIncVec K33) (Set.range k33SixEdge) from by
      rw [← hE, cycleMatroidK33_def, cycleMatroid_eq_vectorMatroid_zmod_two,
        vectorMatroid_contract, vectorMatroid_delete], cycleMatroid_eq_vectorMatroid_zmod_two]
    let e₁ : (Set.range k33SixEdge) ≃ Fin 6 := (Equiv.ofInjective k33SixEdge hk33_inj).symm
    refine vectorMatroid_isIso_of_equiv (e₁.trans k4EdgeEquiv) (W.liftQ q hker.ge)
      (W.ker_liftQ_eq_bot q hker.ge hker.le) fun ⟨_, ⟨i, rfl⟩⟩ ↦ ?_
    have hev : ((e₁.trans k4EdgeEquiv) ⟨k33SixEdge i, mem_range_self i⟩).1 = k4EdgeFun i :=
      congrArg k4EdgeFun ((Equiv.ofInjective k33SixEdge hk33_inj).symm_apply_apply i)
    rw [hev, k4EdgeFun_graphIncVec, comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
    have hl : K33.IsLink (k33SixEdge i) (k33EndPts i).1 (k33EndPts i).2 :=
      (Graph.ofSimpleGraph_isLink ..).mpr
        ⟨rfl, by fin_cases i <;> simp [k33SixEdge, k33EndPts]⟩
    have h0 := funext (graphIncVec_of_isLink hl)
    ext v; rw [h0]; fin_cases i <;> fin_cases v <;> simp [q, k33EndPts, k4IncFun]
  rw [bondMatroidK33_def]
  exact (hasIsoMinor_dual_iff.mpr hk33_minor).trans cycleMatroidK4_selfDual.hasIsoMinor

end ExcludedBinaryMinors

/-! ### 2. Equality of `binarySum` and `twoSum` on Valid Binary 2-Sums -/

section BinarySumTwoSum

private lemma binarySum_indep_iff' {α : Type*} (M₁ M₂ : Matroid α) [Finite ↑(M₁.E ∆ M₂.E)]
    (I : Set α) :
    (binarySum M₁ M₂).Indep I ↔ I ⊆ M₁.E ∆ M₂.E ∧ ∀ z ∈ binarySumCycleSpace M₁ M₂,
      (∀ e : ↑(M₁.E ∆ M₂.E), z e ≠ 0 → e.1 ∈ I) → z = 0 :=
  ofBinaryCycleSpace_indep_iff

private lemma isBinaryTwoSum_symm {α : Type*} {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : IsBinaryTwoSum M₂ M₁ p := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨h2, h1, h4, h3, inter_comm M₁.E M₂.E ▸ h5, h7, h6, h10, h11, h8, h9⟩

private lemma indep_inter_of_binarySum_indep {α : Type*} {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) {I : Set α} (hInd : (binarySum M₁ M₂).Indep I) :
    M₁.Indep (I ∩ M₁.E) := by
  classical
  have _ := h.1; have _ := h.2.1
  have hE_eq : M₁.E ∆ M₂.E = (M₁.E ∪ M₂.E) \ {p} := by
    rw [← binarySum_ground M₁ M₂, h.ground_eq_union, union_sdiff_distrib]
  have hp₁ : p ∈ M₁.E := (h.2.2.2.2.1.symm.subset rfl).1
  have : Finite ↑(M₁.E ∆ M₂.E) :=
    (hE_eq ▸ (h.1.ground_finite.union h.2.1.ground_finite).sdiff).to_subtype
  have : Finite M₁.E := h.1.ground_finite.to_subtype
  obtain ⟨hIE, hbinSum⟩ := (binarySum_indep_iff' M₁ M₂ I).mp hInd
  have hEq := congr_arg (fun N : Matroid α ↦ N.Indep (I ∩ M₁.E))
    (ofBinaryCycleSpace_binaryCycleSpace_eq h.2.2.1)
  rw [ofBinaryCycleSpace_indep_iff] at hEq
  rw [eq_iff_iff.mp hEq.symm, and_iff_right inter_subset_right]
  intro x₁ hx₁ hsupp
  have hx₁p : x₁ ⟨p, hp₁⟩ = 0 := by_contra fun hne ↦ (hE_eq ▸ hIE (hsupp ⟨p, hp₁⟩ hne).1).2 rfl
  let z : (M₁.E ∆ M₂.E : Set α) → ZMod 2 := fun e ↦ if he : e.1 ∈ M₁.E then x₁ ⟨e.1, he⟩ else 0
  have hz_ext : zeroExt x₁ + zeroExt (0 : M₂.E → ZMod 2) = zeroExt z := by
    rw [zeroExt_zero, add_zero]; ext a
    by_cases ha : a ∈ M₁.E ∆ M₂.E
    · rw [zeroExt_of_mem _ ha]; dsimp only [z]; by_cases ha1 : a ∈ M₁.E <;> simp [ha1]
    · rw [zeroExt_of_notMem _ ha]
      by_cases ha1 : a ∈ M₁.E
      · have hap : a = p := by_contra fun hne ↦ ha (hE_eq ▸ ⟨Or.inl ha1, hne⟩)
        subst hap; simp [ha1, hx₁p]
      · simp [ha1]
  have hz0 := hbinSum z ⟨x₁, hx₁, 0, M₂.binaryCycleSpace.zero_mem, hz_ext⟩ fun e he ↦ by
    by_cases he1 : e.1 ∈ M₁.E
    · exact (hsupp ⟨e.1, he1⟩ (by simpa [z, he1] using he)).1
    · exact (he (by simp [z, he1])).elim
  rw [hz0, zeroExt_zero, zeroExt_zero, add_zero] at hz_ext
  exact zeroExt_injective (hz_ext.trans zeroExt_zero.symm)

private lemma binarySum_eq_twoSum {α : Type*} {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : binarySum M₁ M₂ = twoSum M₁ M₂ p := by
  classical
  have _ := h.1; have _ := h.2.1; have hbin₁ := h.2.2.1; have hbin₂ := h.2.2.2.1
  have hinter : M₁.E ∩ M₂.E = {p} := h.2.2.2.2.1
  have hp₁E : p ∈ M₁.E := (hinter.symm.subset rfl).1
  have hp₂E : p ∈ M₂.E := (hinter.symm.subset rfl).2
  have hp₁ : M₁.IsNonloop p := M₁.isNonloop_of_not_isLoop hp₁E h.2.2.2.2.2.2.2.1
  have hE_eq : M₁.E ∆ M₂.E = (M₁.E ∪ M₂.E) \ {p} := by
    rw [← binarySum_ground M₁ M₂, h.ground_eq_union, union_sdiff_distrib]
  have hp_not : p ∉ M₁.E ∆ M₂.E := fun hmem ↦ (hE_eq ▸ hmem).2 rfl
  have : Finite ↑(M₁.E ∆ M₂.E) :=
    (hE_eq ▸ (M₁.ground_finite.union M₂.ground_finite).sdiff).to_subtype
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite M₂.E := M₂.ground_finite.to_subtype
  have hInd : ∀ {N : Matroid α} [N.Finite], N.IsBinary → ∀ J, N.Indep J ↔
      J ⊆ N.E ∧ ∀ x ∈ N.binaryCycleSpace, (∀ e : N.E, x e ≠ 0 → e.1 ∈ J) → x = 0 :=
    fun {N} _ hN J ↦ by
      have _ : Finite N.E := N.ground_finite.to_subtype
      have hEq := congr_arg (fun K : Matroid α ↦ K.Indep J)
        (ofBinaryCycleSpace_binaryCycleSpace_eq hN)
      rw [ofBinaryCycleSpace_indep_iff] at hEq; exact eq_iff_iff.mp hEq.symm
  refine ext_indep (by rw [binarySum_ground, twoSum_ground, hE_eq]) fun I hIE ↦ ?_
  rw [binarySum_ground] at hIE
  have hpI : p ∉ I := fun hp ↦ hp_not (hIE hp)
  rw [binarySum_indep_iff', and_iff_right hIE, twoSum_def, delete_indep_iff,
    parallelConn_indep_iff hinter (.inl hp₁), parallelConnIndep_def, disjoint_singleton_right,
    and_iff_left hpI, and_iff_right ((hE_eq ▸ hIE).trans sdiff_subset)]
  constructor
  · intro hbinSum
    have hSum : (binarySum M₁ M₂).Indep I := (binarySum_indep_iff' M₁ M₂ I).mpr ⟨hIE, hbinSum⟩
    have hI₁ := indep_inter_of_binarySum_indep h hSum
    have hI₂ := indep_inter_of_binarySum_indep (isBinaryTwoSum_symm h) (by rwa [binarySum_comm])
    refine ⟨hI₁, hI₂, ?_⟩
    by_contra hnot; push Not at hnot
    rw [hInd hbin₁, not_and] at hnot; have h1 := hnot.1 (insert_subset hp₁E inter_subset_right)
    rw [hInd hbin₂, not_and] at hnot; have h2 := hnot.2 (insert_subset hp₂E inter_subset_right)
    push Not at h1 h2
    obtain ⟨x₁, hx₁, hsupp₁, hx₁_ne⟩ := h1; obtain ⟨x₂, hx₂, hsupp₂, hx₂_ne⟩ := h2
    have hx₁p : x₁ ⟨p, hp₁E⟩ ≠ 0 := fun hp0 ↦ hx₁_ne <|
      ((hInd hbin₁ _).mp hI₁).2 x₁ hx₁ fun e he ↦
        (hsupp₁ e he).elim (fun hEp ↦ absurd hp0 ((Subtype.ext hEp : e = ⟨p, hp₁E⟩) ▸ he)) id
    have hx₂p : x₂ ⟨p, hp₂E⟩ ≠ 0 := fun hp0 ↦ hx₂_ne <|
      ((hInd hbin₂ _).mp hI₂).2 x₂ hx₂ fun e he ↦
        (hsupp₂ e he).elim (fun hEp ↦ absurd hp0 ((Subtype.ext hEp : e = ⟨p, hp₂E⟩) ▸ he)) id
    let z : (M₁.E ∆ M₂.E : Set α) → ZMod 2 := fun e ↦ zeroExt x₁ e.1 + zeroExt x₂ e.1
    have hz_ext : zeroExt x₁ + zeroExt x₂ = zeroExt z := by
      ext a; by_cases ha : a ∈ M₁.E ∆ M₂.E; · simp [z, ha]
      rw [Pi.add_apply, zeroExt_of_notMem _ ha]; by_cases hap : a = p
      · subst hap
        rw [zeroExt_of_mem _ hp₁E, zeroExt_of_mem _ hp₂E,
          (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hx₁p,
          (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hx₂p]
        decide
      · simp [show a ∉ M₁.E from fun h1' ↦ ha (hE_eq ▸ ⟨Or.inl h1', hap⟩),
          show a ∉ M₂.E from fun h2' ↦ ha (hE_eq ▸ ⟨Or.inr h2', hap⟩)]
    have hz0 := hbinSum z ⟨x₁, hx₁, x₂, hx₂, hz_ext⟩ fun e he ↦ by
      change zeroExt x₁ e.1 + zeroExt x₂ e.1 ≠ 0 at he
      have hne : e.1 ≠ p := fun hEp ↦ hp_not (hEp ▸ e.2)
      rcases (hE_eq ▸ e.2 : e.1 ∈ (M₁.E ∪ M₂.E) \ {p}).1 with he1 | he2
      · have he2' : e.1 ∉ M₂.E := fun h2' ↦ hne (mem_singleton_iff.mp (hinter ▸ ⟨he1, h2'⟩))
        simp only [zeroExt_of_mem _ he1, zeroExt_of_notMem _ he2', add_zero] at he
        exact ((hsupp₁ ⟨e.1, he1⟩ he).resolve_left hne).1
      · have he1' : e.1 ∉ M₁.E := fun h1' ↦ hne (mem_singleton_iff.mp (hinter ▸ ⟨h1', he2⟩))
        simp only [zeroExt_of_notMem _ he1', zeroExt_of_mem _ he2, zero_add] at he
        exact ((hsupp₂ ⟨e.1, he2⟩ he).resolve_left hne).1
    have hx₁_sing : ∀ e : M₁.E, x₁ e ≠ 0 → e.1 ∈ ({p} : Set α) := fun e he ↦ by
      by_contra hne
      have heD : e.1 ∈ M₁.E ∆ M₂.E := hE_eq ▸ ⟨Or.inl e.2, hne⟩
      have he2 : e.1 ∉ M₂.E := fun h2' ↦ hne (mem_singleton_iff.mp (hinter ▸ ⟨e.2, h2'⟩))
      have hz_val : z ⟨e.1, heD⟩ = x₁ e := by
        change zeroExt x₁ e.1 + zeroExt x₂ e.1 = x₁ e
        rw [zeroExt_of_mem _ e.2, zeroExt_of_notMem _ he2, add_zero]
      rw [hz0] at hz_val; exact he hz_val.symm
    exact hx₁p (by rw [((hInd hbin₁ {p}).mp (indep_singleton.mpr hp₁)).2 x₁ hx₁ hx₁_sing]; rfl)
  · rintro ⟨hI₁, hI₂, h12⟩ z ⟨x₁, hx₁, x₂, hx₂, hxz⟩ hsupp
    have hxp_eq : x₁ ⟨p, hp₁E⟩ = x₂ ⟨p, hp₂E⟩ := by
      have hv := congr_fun hxz p
      simp only [Pi.add_apply, zeroExt_of_mem _ hp₁E, zeroExt_of_mem _ hp₂E,
        zeroExt_of_notMem _ hp_not] at hv
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hv
    have hx₁_supp : ∀ e : M₁.E, x₁ e ≠ 0 → e.1 ∈ insert p (I ∩ M₁.E) := fun e he ↦ by
      by_cases hep : e.1 = p; · exact Or.inl hep
      have heD : e.1 ∈ M₁.E ∆ M₂.E := hE_eq ▸ ⟨Or.inl e.2, hep⟩
      have he2 : e.1 ∉ M₂.E := fun h2' ↦ hep (mem_singleton_iff.mp (hinter ▸ ⟨e.2, h2'⟩))
      have hv := congr_fun hxz e.1
      simp only [Pi.add_apply, zeroExt_of_mem _ e.2, zeroExt_of_notMem _ he2, add_zero,
        zeroExt_of_mem _ heD] at hv
      exact Or.inr ⟨hsupp ⟨e.1, heD⟩ (hv ▸ he), e.2⟩
    have hx₂_supp : ∀ e : M₂.E, x₂ e ≠ 0 → e.1 ∈ insert p (I ∩ M₂.E) := fun e he ↦ by
      by_cases hep : e.1 = p; · exact Or.inl hep
      have heD : e.1 ∈ M₁.E ∆ M₂.E := hE_eq ▸ ⟨Or.inr e.2, hep⟩
      have he1 : e.1 ∉ M₁.E := fun h1' ↦ hep (mem_singleton_iff.mp (hinter ▸ ⟨h1', e.2⟩))
      have hv := congr_fun hxz e.1
      simp only [Pi.add_apply, zeroExt_of_notMem _ he1, zeroExt_of_mem _ e.2, zero_add,
        zeroExt_of_mem _ heD] at hv
      exact Or.inr ⟨hsupp ⟨e.1, heD⟩ (hv ▸ he), e.2⟩
    have hxp0 : x₁ ⟨p, hp₁E⟩ = 0 := by
      rcases h12 with h1p | h2p
      · rw [((hInd hbin₁ _).mp h1p).2 x₁ hx₁ hx₁_supp]; rfl
      · rw [hxp_eq, ((hInd hbin₂ _).mp h2p).2 x₂ hx₂ hx₂_supp]; rfl
    have hx₁0 : x₁ = 0 := ((hInd hbin₁ _).mp hI₁).2 x₁ hx₁ fun e he ↦
      (hx₁_supp e he).elim (fun hEp ↦ absurd hxp0 ((Subtype.ext hEp : e = ⟨p, hp₁E⟩) ▸ he)) id
    have hx₂0 : x₂ = 0 := ((hInd hbin₂ _).mp hI₂).2 x₂ hx₂ fun e he ↦
      (hx₂_supp e he).elim
        (fun hEp ↦ absurd (hxp_eq.symm.trans hxp0) ((Subtype.ext hEp : e = ⟨p, hp₂E⟩) ▸ he)) id
    rw [hx₁0, hx₂0, zeroExt_zero, zeroExt_zero, add_zero] at hxz
    exact zeroExt_injective (hxz.symm.trans zeroExt_zero.symm)

end BinarySumTwoSum

/-! ### 3. Three-Connected Simple Graphs and Excluded-Minor Reduction -/

section ThreeConnGraphK4

private lemma degree_eq_ncard_neighborSet' {α β : Type*} {G : Graph α β} (hS : G.Simple) (v : α) :
    G.degree v = {w : α | G.Adj v w}.ncard := by
  let _ := hS; let _ := hS.toLoopless
  choose f hf using fun e : G.incidenceSet v ↦ (e.2 : ∃ w, G.IsLink e.1 v w)
  have hbij : Bijective (fun e : G.incidenceSet v ↦ (⟨f e, ⟨e.1, hf e⟩⟩ : {w | G.Adj v w})) :=
    ⟨fun e₁ e₂ hEq ↦ by
      have hfe : f e₁ = f e₂ := congrArg Subtype.val hEq
      have h2 := hf e₂; rw [← hfe] at h2
      exact Subtype.ext (hS.eq_of_isLink (hf e₁) h2),
     fun ⟨_, e, hvw⟩ ↦ ⟨⟨e, hvw.inc_left⟩, Subtype.ext (((hf ⟨e, hvw.inc_left⟩).right_eq_or_eq
       hvw).resolve_left fun h ↦ (hf ⟨e, hvw.inc_left⟩).ne h.symm)⟩⟩
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

private lemma isIso_cycleMatroidK4_of_isThreeConnSimple_ncard_four {γ δ : Type*}
    (G : Graph γ δ) [Finite V(G)] [Finite E(G)] (hG : G.IsThreeConnSimple) (hV4 : V(G).ncard = 4) :
    G.cycleMatroid.IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  classical
  let _ := hG.simple; let _ := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hcomplete : ∀ x y : V(G), G.Adj x.1 y.1 ↔ x ≠ y := fun x y ↦ by
    refine ⟨fun h heq ↦ G.not_adj_self x.1 (heq ▸ h), fun hne ↦ ?_⟩
    have hdeg := hG.three_le_degree x.2
    rw [degree_eq_ncard_neighborSet' hG.simple x.1] at hdeg
    have hsub : {w : γ | G.Adj x.1 w} ⊆ V(G) \ {x.1} := fun _ hw ↦
      ⟨hw.right_mem, fun h ↦ G.not_adj_self x.1 (h ▸ hw)⟩
    have hc := Set.ncard_sdiff_singleton_add_one x.2 hVfin
    have heq : {w : γ | G.Adj x.1 w} = V(G) \ {x.1} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) hVfin.sdiff
    have hmem : y.1 ∈ V(G) \ {x.1} := ⟨y.2, fun h ↦ hne (Subtype.ext h.symm)⟩
    rwa [← heq] at hmem
  let eV : V(G) ≃ Fin 4 := Finite.equivFinOfCardEq (by rwa [Nat.card_coe_set_eq])
  let K4 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  choose u₀ w₀ huw₀ using fun e : E(G) ↦
    let ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet e.2
    (⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩ : ∃ x y : V(G), G.IsLink e.1 x.1 y.1)
  let toE : E(G) → E(K4) := fun e ↦ ⟨s(eV (u₀ e), eV (w₀ e)), by
    rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
    exact eV.injective.ne ((hcomplete (u₀ e) (w₀ e)).mp ⟨e.1, huw₀ e⟩)⟩
  have htoE_eq : ∀ (e : E(G)) (x y : V(G)), G.IsLink e.1 x.1 y.1 →
      (toE e).1 = s(eV x, eV y) := fun e x y hxy ↦ by
    change s(eV (u₀ e), eV (w₀ e)) = s(eV x, eV y)
    rcases (huw₀ e).eq_and_eq_or_eq_and_eq hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  have htoE_bij : Bijective toE := ⟨fun e₁ e₂ hEq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq :
        s(eV (u₀ e₁), eV (w₀ e₁)) = s(eV (u₀ e₂), eV (w₀ e₂))) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Subtype.ext (hG.simple.eq_of_isLink
        (eV.injective hx ▸ eV.injective hy ▸ huw₀ e₁) (huw₀ e₂))
    · exact Subtype.ext (hG.simple.eq_of_isLink
        (eV.injective hx ▸ eV.injective hy ▸ (huw₀ e₁).symm) (huw₀ e₂)),
   fun ⟨p, hp⟩ ↦ by
    rw [Graph.edgeSet_ofSimpleGraph] at hp; induction p using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using hp
    obtain ⟨e, he⟩ := (hcomplete (eV.symm u) (eV.symm v)).mpr (eV.symm.injective.ne huv)
    exact ⟨⟨e, he.edge_mem⟩, Subtype.ext (by
      rw [htoE_eq ⟨e, he.edge_mem⟩ (eV.symm u) (eV.symm v) he]; simp)⟩⟩
  let eE : E(G) ≃ E(K4) := Equiv.ofBijective toE htoE_bij
  let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (γ → ZMod 2) :=
    { toFun := fun g a ↦ if ha : a ∈ V(G) then g (eV ⟨a, ha⟩) else 0
      map_add' := fun _ _ ↦ by ext a; by_cases ha : a ∈ V(G) <;> simp [ha]
      map_smul' := fun _ _ ↦ by ext a; by_cases ha : a ∈ V(G) <;> simp [ha] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hEq ↦ by
    ext i; simpa [L, (eV.symm i).2] using congr_fun hEq (eV.symm i).1
  suffices h : K4.cycleMatroid.IsIso G.cycleMatroid from h.symm
  rw [cycleMatroid_eq_vectorMatroid_zmod_two, cycleMatroid_eq_vectorMatroid_zmod_two]
  refine vectorMatroid_isIso_of_equiv eE.symm L hker fun ⟨y, hy⟩ ↦ ?_
  let x := eE.symm ⟨y, hy⟩
  have hev : y = s(eV (u₀ x), eV (w₀ x)) :=
    (congrArg Subtype.val (eE.apply_symm_apply ⟨y, hy⟩)).symm
  have huw2 : K4.IsLink y (eV (u₀ x)) (eV (w₀ x)) := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨hev, by simpa [hev] using eV.injective.ne (Subtype.coe_ne_coe.mp (huw₀ x).ne)⟩
  ext a; change (if ha : a ∈ V(G) then graphIncVec K4 y (eV ⟨a, ha⟩) else 0) = graphIncVec G x.1 a
  rw [graphIncVec_of_isLink (huw₀ x)]
  by_cases ha : a ∈ V(G)
  · simp only [ha, ↓reduceDIte]; rw [graphIncVec_of_isLink huw2]
    have hEq_iff : ∀ z : V(G), eV ⟨a, ha⟩ = eV z ↔ a = z.1 := fun z ↦
      ⟨fun h ↦ congrArg Subtype.val (eV.injective h), fun h ↦ congrArg eV (Subtype.ext h)⟩
    simp only [hEq_iff (u₀ x), hEq_iff (w₀ x)]
  · simp only [ha, ↓reduceDIte]
    simp [show a ≠ (u₀ x).1 from fun h ↦ ha (h ▸ (u₀ x).2),
      show a ≠ (w₀ x).1 from fun h ↦ ha (h ▸ (w₀ x).2)]

private lemma exists_simplify_threeConn' {α β : Type*} (H : Graph α β) [Finite V(H)]
    (hloop : H.Loopless) (hV4 : 4 ≤ V(H).ncard) (hconn : H.IsVertexConnected 3) :
    ∃ D : Set β, (H.deleteEdges D).IsThreeConnSimple ∧ V(H.deleteEdges D) = V(H) := by
  classical
  let P : Set (Sym2 α) := {p | ∃ e u v, H.IsLink e u v ∧ p = s(u, v)}
  let rep : P → β := fun p ↦ Classical.choose p.2
  have hrep : ∀ p : P, ∃ u v, H.IsLink (rep p) u v ∧ p.1 = s(u, v) :=
    fun p ↦ Classical.choose_spec p.2
  let D : Set β := E(H) \ Set.range rep; let Hs := H.deleteEdges D
  have hVeq : V(Hs) = V(H) := Graph.vertexSet_deleteEdges H D
  have _ : Finite V(Hs) := by rw [hVeq]; infer_instance
  have hHs_simple : Hs.Simple :=
    Graph.Simple.mk (toLoopless := hloop.anti Graph.deleteEdges_le) fun e₁ e₂ u v h₁ h₂ ↦ by
      have h₁H := ((Graph.deleteEdges_isLink ..).mp h₁).1
      have h₂H := ((Graph.deleteEdges_isLink ..).mp h₂).1
      obtain ⟨p₁, rfl⟩ : e₁ ∈ Set.range rep :=
        by_contra fun hn ↦ ((Graph.deleteEdges_isLink ..).mp h₁).2 ⟨h₁H.edge_mem, hn⟩
      obtain ⟨p₂, rfl⟩ : e₂ ∈ Set.range rep :=
        by_contra fun hn ↦ ((Graph.deleteEdges_isLink ..).mp h₂).2 ⟨h₂H.edge_mem, hn⟩
      obtain ⟨_, _, hab₁, hp₁⟩ := hrep p₁; obtain ⟨_, _, hab₂, hp₂⟩ := hrep p₂
      have heq₁ : s(u, v) = p₁.1 := hp₁ ▸ (h₁H.eq_and_eq_or_eq_and_eq hab₁).elim
        (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ Sym2.eq_swap)
      have heq₂ : s(u, v) = p₂.1 := hp₂ ▸ (h₂H.eq_and_eq_or_eq_and_eq hab₂).elim
        (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ Sym2.eq_swap)
      exact congr_arg rep (Subtype.ext (heq₁.symm.trans heq₂))
  have hadj : ∀ x y, Hs.Adj x y ↔ H.Adj x y := fun x y ↦
    ⟨fun ⟨e, he⟩ ↦ ⟨e, ((Graph.deleteEdges_isLink ..).mp he).1⟩, fun ⟨e, he⟩ ↦ by
      let p : P := ⟨s(x, y), e, x, y, he, rfl⟩; obtain ⟨_, _, hab, hp⟩ := hrep p
      have hlink : H.IsLink (rep p) x y := (Sym2.eq_iff.mp hp.symm).elim
        (fun ⟨rfl, rfl⟩ ↦ hab) (fun ⟨rfl, rfl⟩ ↦ hab.symm)
      exact ⟨rep p, (Graph.deleteEdges_isLink ..).mpr ⟨hlink, fun hD ↦ hD.2 ⟨p, rfl⟩⟩⟩⟩
  refine ⟨D, ⟨hHs_simple, hVeq ▸ hV4,
    SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun u v ↦ ?_⟩⟩, hVeq⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, hVeq]; exact_mod_cast hV4
  · change Hs.IsVertexReachable 3 u v; rw [Graph.isVertexReachable_iff]; intro T hT huT hvT
    obtain ⟨hu_del, ⟨w⟩⟩ := Graph.reachable_def.mp (Graph.isVertexReachable_iff.mp
      (hconn.isVertexReachable ⟨u.1, by rw [← hVeq]; exact u.2⟩
        ⟨v.1, by rw [← hVeq]; exact v.2⟩) hT huT hvT)
    have hwalk : ∀ {x y : α}, x ∈ V(H.deleteVerts T) → (H.deleteVerts T).Walk x y →
        (Hs.deleteVerts T).Reachable x y := fun hx p ↦ by
      induction p with
      | nil => exact Graph.Reachable.refl (by simpa [Graph.vertexSet_deleteVerts, hVeq] using hx)
      | @cons a b c e hab _ ih =>
        have habH := (Graph.deleteVerts_isLink ..).mp hab
        obtain ⟨e', he'⟩ := (hadj a b).mpr ⟨e, habH.1⟩
        exact ((Graph.deleteVerts_isLink ..).mpr ⟨he', habH.2.1, habH.2.2⟩).reachable.trans
          (ih hab.right_mem)
    exact hwalk hu_del w

private lemma hasIsoMinor_cycleMatroidK4_of_isThreeConnSimple {γ δ : Type*}
    (G : Graph γ δ) [Finite V(G)] [Finite E(G)] (hG : G.IsThreeConnSimple) :
    G.cycleMatroid.HasIsoMinor
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  generalize hn : V(G).ncard = n
  induction n using Nat.strong_induction_on generalizing γ G with
  | _ n ih =>
    have h4 : 4 ≤ n := hn ▸ hG.four_le_ncard_vertexSet
    by_cases hV4 : n = 4
    · exact (isIso_cycleMatroidK4_of_isThreeConnSimple_ncard_four G hG (hn.trans hV4)).hasIsoMinor
    have hV5 : 5 ≤ V(G).ncard := by omega
    obtain ⟨e, he⟩ := hG.exists_isContractibleEdge hV5
    obtain ⟨hL, h4c, hconn⟩ := hG.contractEdges_singleton_threeConn hV5 he
    let H := G.contractEdges {e}
    have hVfinG : V(G).Finite := Set.toFinite V(G)
    have hVH_fin : V(H).Finite := by rw [Graph.vertexSet_contractEdges]; exact hVfinG.image _
    have hEH_fin : E(H).Finite := by
      rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff
    have _ : Finite V(H) := hVH_fin.to_subtype; have _ : Finite E(H) := hEH_fin.to_subtype
    let _ := hG.loopless
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he.1
    have hproj_uv : G.contractProj {e} u = G.contractProj {e} v :=
      (G.contractProj_eq_iff_reachable_restrict huv.left_mem).mpr
        (Graph.IsLink.reachable ⟨mem_singleton e, huv⟩)
    have hVH_lt : V(H).ncard < V(G).ncard := by
      rw [Graph.vertexSet_contractEdges]
      have himg : G.contractProj {e} '' V(G) = G.contractProj {e} '' (V(G) \ {v}) := by
        refine subset_antisymm ?_ (image_mono sdiff_subset)
        rintro _ ⟨x, hxV, rfl⟩
        by_cases hxv : x = v
        · exact ⟨u, ⟨huv.left_mem, huv.ne⟩, hxv ▸ hproj_uv⟩
        · exact ⟨x, ⟨hxV, hxv⟩, rfl⟩
      have hle := ncard_image_le (f := G.contractProj {e}) (s := V(G) \ {v}) hVfinG.sdiff
      have hnc := ncard_sdiff_singleton_add_one huv.right_mem hVfinG
      rw [himg]; omega
    obtain ⟨D, hHs, hVHs⟩ := exists_simplify_threeConn' H hL h4c hconn
    let Hs := H.deleteEdges D
    have _ : Finite V(Hs) := by rw [hVHs]; infer_instance
    have _ : Finite E(Hs) :=
      (hEH_fin.subset (by rw [Graph.edgeSet_deleteEdges]; exact sdiff_subset)).to_subtype
    have hminor_Hs : Hs.cycleMatroid ≤m G.cycleMatroid := by
      rw [Graph.cycleMatroid_deleteEdges, Graph.cycleMatroid_contractEdges]
      exact contract_delete_isMinor _ _ _
    exact hminor_Hs.hasIsoMinor.trans (ih V(Hs).ncard (by rw [hVHs, ← hn]; exact hVH_lt) Hs hHs rfl)

end ThreeConnGraphK4

/-! ### 4. Excluded-Minor Characterization of Binary Gammoids -/

section BinaryGammoidCharacterization

/-- **Excluded-minor characterization of binary gammoids** (sufficiency): every finite binary
matroid with no minor isomorphic to $M(K_4)$ is a gammoid. -/
theorem isGammoid_of_isBinary_not_hasIsoMinor_cycleMatroidK4 {α : Type*} {M : Matroid α}
    [M.Finite] (hbin : M.IsBinary)
    (hno : ¬ M.HasIsoMinor
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid) :
    IsGammoid M := by
  have hgr_all : ∀ {N : Matroid α}, N ≤m M → N.IsGraphic := fun {N} hNM ↦ by
    have _ : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
    have hNno : ¬ N.HasIsoMinor
        (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
      fun h ↦ hno (hNM.hasIsoMinor.trans h)
    have rej : ∀ {β : Type} {Q : Matroid β},
        Q.HasIsoMinor (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid →
        ¬ ∃ P, P ≤m N ∧ P.IsIso Q :=
      fun hQ ⟨P, hPN, hPiso⟩ ↦ hNno ((hasIsoMinor_iff.mpr ⟨P, hPN, hPiso⟩).trans hQ)
    exact isGraphic_of_not_hasIsoMinor_excluded_binary (hbin.minor hNM)
      (rej fanoMatroid_hasIsoMinor_cycleMatroidK4)
      (rej fanoMatroid_dual_hasIsoMinor_cycleMatroidK4)
      (rej bondMatroidK5_hasIsoMinor_cycleMatroidK4)
      (rej bondMatroidK33_hasIsoMinor_cycleMatroidK4)
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases h3 : M.E.ncard ≤ 3; · exact isGammoid_of_ncard_le_three h3
    have ih_minor : ∀ {N : Matroid α}, N ≤m M → N.E.ncard < n → IsGammoid N :=
      fun {N} hNM hlt ↦ let _ : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
        ih N.E.ncard hlt (hbin.minor hNM) (fun h ↦ hno (hNM.hasIsoMinor.trans h))
          (fun hPN ↦ hgr_all (hPN.trans hNM)) rfl
    by_cases hconn : M.Connected
    · by_cases hsep2 : ∃ X, M.IsTutteSeparation 2 X
      · obtain ⟨X, hsep⟩ := hsep2
        obtain ⟨M₁, M₂, htwo, hiso, ⟨N₁, hN₁m, hN₁c, hiso₁⟩, ⟨N₂, hN₂m, hN₂c, hiso₂⟩⟩ :=
          exists_twoSum_of_isTutteSeparation_two hbin hconn hsep
        have hp₁_nl : M₁.IsNonloop none :=
          M₁.isNonloop_of_not_isLoop (htwo.2.2.2.2.1.symm.subset rfl).1 htwo.2.2.2.2.2.2.2.1
        have hp₂_nl : M₂.IsNonloop none :=
          M₂.isNonloop_of_not_isLoop (htwo.2.2.2.2.1.symm.subset rfl).2
            htwo.2.2.2.2.2.2.2.2.2.1
        rw [← IsIso.isGammoid_iff hiso, binarySum_eq_twoSum htwo]
        exact IsGammoid.twoSum htwo.2.2.2.2.1 hp₁_nl hp₂_nl
          ((IsIso.isGammoid_iff hiso₁).mp (ih_minor hN₁m (hn ▸ hN₁c)))
          ((IsIso.isGammoid_iff hiso₂).mp (ih_minor hN₂m (hn ▸ hN₂c)))
      · have h3conn : M.ThreeConnected := fun X ↦
          ⟨connected_iff_forall_not_isTutteSeparation_one.mp hconn X, fun h2 ↦ hsep2 ⟨X, h2⟩⟩
        obtain ⟨G, _, _, hG3, hMG⟩ :=
          exists_isThreeConnSimple_of_threeConnected_isGraphic h3conn (hgr_all IsMinor.refl)
            (by omega)
        exact absurd (hMG ▸ hasIsoMinor_cycleMatroidK4_of_isThreeConnSimple G hG3) hno
    · rw [connected_iff_forall_not_isTutteSeparation_one] at hconn; push Not at hconn
      obtain ⟨X, h1⟩ := hconn; obtain ⟨hsep, -, -⟩ := isTutteSeparation_one_iff.mp h1
      have hXE : X ⊆ M.E := hsep.subset_ground
      have hM₁_minor : M ↾ X ≤m M := by
        rw [← delete_compl hXE]; simpa using contract_delete_isMinor M ∅ (M.E \ X)
      have hM₂_minor : M ↾ (M.E \ X) ≤m M := by
        rw [← delete_compl sdiff_subset, sdiff_sdiff_cancel_left hXE]
        simpa using contract_delete_isMinor M ∅ X
      have hcard_sum := ncard_sdiff_add_ncard_of_subset hXE M.ground_finite
      have hg₁ := ih_minor hM₁_minor
        (by rw [restrict_ground_eq, ← hn]; have := h1.le_ncard_compl; omega)
      have hg₂ := ih_minor hM₂_minor
        (by rw [restrict_ground_eq, ← hn]; have := h1.le_ncard; omega)
      have hdisj : Disjoint (M ↾ X).E (M ↾ (M.E \ X)).E := by
        rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_self_right
      exact hsep.eq_disjointSum ▸ IsGammoid.disjointSum hdisj hg₁ hg₂

/-- **Excluded-minor characterization of binary gammoids**: a finite binary matroid `M` is a
gammoid if and only if it has no minor isomorphic to $M(K_4)$. -/
theorem isGammoid_iff_not_hasIsoMinor_cycleMatroidK4 {α : Type*} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) :
    IsGammoid M ↔
      ¬ M.HasIsoMinor (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
  ⟨IsGammoid.not_hasIsoMinor_cycleMatroidK4,
    isGammoid_of_isBinary_not_hasIsoMinor_cycleMatroidK4 hbin⟩

end BinaryGammoidCharacterization

/-! ### 5. Binary-Splitting Characterization for Binary Gammoids -/

section BinarySplittingCharacterization

private lemma isoMap_image_eq_image {α β : Type*} (M : Matroid α) {f : α → β} (hf : InjOn f M.E)
    {S : Set α} (hS : S ⊆ M.E) : (isoMap M hf).image S = f '' S := by
  ext y; constructor
  · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨x.1, hxS, rfl⟩
  · rintro ⟨x, hxS, rfl⟩
    exact ⟨⟨f x, by rw [map_ground]; exact mem_image_of_mem f (hS hxS)⟩,
      ⟨⟨x, hS hxS⟩, hxS, rfl⟩, rfl⟩

private lemma map_some_congr {α : Type*} {M₁ M₂ : Matroid α} (hEq : M₁ = M₂)
    (h₁ : InjOn some M₁.E) : M₁.map some h₁ = M₂.map some (hEq ▸ h₁) := by subst hEq; rfl

private lemma vectorMatroid_map_some {α V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E : Set α) :
    (vectorMatroid (ZMod 2) v E).map some
        (by rw [vectorMatroid_ground]; exact (Option.some_injective α).injOn) =
      vectorMatroid (ZMod 2) (fun | some a => v a | none => 0) (some '' E) := by
  let v' : Option α → V := fun | some a => v a | none => 0
  refine ext_indep (by rw [map_ground, vectorMatroid_ground, vectorMatroid_ground]) fun J hJE ↦ ?_
  rw [map_ground, vectorMatroid_ground] at hJE
  have hJeq : J = some '' (some ⁻¹' J) := Subset.antisymm
    (fun x hx ↦ let ⟨a, _, ha⟩ := hJE hx; ⟨a, show some a ∈ J from ha.symm ▸ hx, ha⟩)
    (image_preimage_subset _ _)
  have hKE : some ⁻¹' J ⊆ E := fun a ha ↦ by
    obtain ⟨b, hb, hb'⟩ := hJE ha; exact Option.some_injective α hb' ▸ hb
  let eJ : ↑(some ⁻¹' J) ≃ J :=
    (Equiv.Set.imageOfInjOn some (some ⁻¹' J) (Option.some_injective α).injOn).trans
      (Set.equivOfEq hJeq.symm)
  rw [map_indep_iff, vectorMatroid_indep_iff, and_iff_right hJE]
  change (∃ K, (vectorMatroid (ZMod 2) v E).Indep K ∧ J = some '' K) ↔
    LinearIndependent (ZMod 2) (fun y : J ↦ v' y.1)
  rw [← linearIndependent_equiv eJ,
    show (fun y : J ↦ v' y.1) ∘ eJ = fun x : ↑(some ⁻¹' J) ↦ v x.1 from funext fun _ ↦ rfl]
  refine ⟨fun ⟨K, hK, hKJ⟩ ↦ ?_,
    fun hLI ↦ ⟨some ⁻¹' J, (vectorMatroid_indep_iff ..).mpr ⟨hKE, hLI⟩, hJeq⟩⟩
  rw [vectorMatroid_indep_iff] at hK
  have hKeq : K = some ⁻¹' J := by ext a; rw [← (Option.some_injective α).mem_set_image, ← hKJ]; rfl
  exact hKeq ▸ hK.2

private lemma binarySplit_map_some {α : Type*} {M : Matroid α} (hbin : M.IsBinary) (T : Set α) :
    (binarySplit M T).map some
        (by rw [binarySplit_ground]; exact (Option.some_injective α).injOn) =
      binarySplit (M.map some (Option.some_injective α).injOn) (some '' T) := by
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hbin)
  let v' : Option α → (M.E →₀ ZMod 2) := fun | some a => v a | none => 0
  have hmap : M.map some (Option.some_injective α).injOn =
      vectorMatroid (ZMod 2) v' (some '' M.E) := by rw [map_some_congr hv, vectorMatroid_map_some]
  have hmapE : (M.map some (Option.some_injective α).injOn).E = some '' M.E := map_ground M some _
  have hsplit_l : binarySplit M T = vectorMatroid (ZMod 2) (binarySplitVec v T) M.E := by
    rw [binarySplit_eq_binarySplitVectorMatroid hv T, binarySplitVectorMatroid_def]
  have hsplit_r : binarySplit (M.map some (Option.some_injective α).injOn) (some '' T) =
      vectorMatroid (ZMod 2) (binarySplitVec v' (some '' T)) (some '' M.E) := by
    rw [binarySplit_eq_binarySplitVectorMatroid (hmapE ▸ hmap) (some '' T),
      binarySplitVectorMatroid_def, hmapE]
  have hvec_eq : (fun | some a => binarySplitVec v T a | none => 0) =
      binarySplitVec v' (some '' T) := by
    ext o
    · rcases o with _ | a; · simp [binarySplitVec_def]
      by_cases ha : a ∈ T <;> simp [binarySplitVec_def, ha, (Option.some_injective α).mem_set_image]
    · rcases o with _ | a <;> simp [binarySplitVec_def, v']
  rw [hsplit_r, map_some_congr hsplit_l, vectorMatroid_map_some, hvec_eq]

/-- If `M` is a binary gammoid avoiding $M(G_1)$ and $M(G_3)$ as isomorphic minors, then
`binarySplit M T` is a gammoid for every subset `T : Set α`. -/
theorem isGammoid_binarySplit_of_not_hasIsoMinor {α : Type*} {M : Matroid α}
    (hbin : M.IsBinary) (hgam : IsGammoid M)
    (hG1 : ¬ M.HasIsoMinor PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid)
    (hG3 : ¬ M.HasIsoMinor PaperLib.Graph.doubledTriangle.cycleMatroid) (T : Set α) :
    IsGammoid (binarySplit M T) := by
  have _ : M.Finite := IsGammoid.finite hgam
  rw [isGammoid_iff_not_hasIsoMinor_cycleMatroidK4 (binarySplit_isBinary M T)]
  rintro ⟨M', hM'_minor, hM'_iso⟩
  obtain ⟨Y₂, Y₁, hY₂E, hY₁E, hY₂₁, hM'_eq⟩ := hM'_minor.exists_eq_contract_delete_disjoint
  rw [binarySplit_ground] at hY₂E hY₁E
  let D₁ := Y₁ \ T; let Y₁' := Y₁ ∩ T; let C₂ := Y₂ \ T; let Y₂' := Y₂ ∩ T
  let R : Matroid α := M ＼ D₁ ／ C₂; let R' : Matroid α := R ＼ Y₁'
  let T' : Set α := (T \ Y₁') ∩ R'.E
  have hR_minor : R ≤m M := by
    dsimp only [R]; rw [← contract_delete_comm _ (hY₂₁.mono sdiff_subset sdiff_subset)]
    exact contract_delete_isMinor M C₂ D₁
  have hR'_minor : R' ≤m M :=
    (by simpa using contract_delete_isMinor R ∅ Y₁' : R' ≤m R).trans hR_minor
  have hR'bin : R'.IsBinary := hbin.minor hR'_minor
  have hM'_split : M' = (binarySplit R' T') ／ Y₂' := by
    have hMD : M ＼ D₁ ≤m M := by simpa using contract_delete_isMinor M ∅ D₁
    rw [hM'_eq, contract_delete_comm _ hY₂₁, (sdiff_union_inter Y₁ T).symm, ← delete_delete,
      (sdiff_union_inter Y₂ T).symm, ← contract_contract,
      ← contract_delete_comm _ (hY₂₁.mono sdiff_subset inter_subset_left),
      binarySplit_delete' hbin T D₁, binarySplit_contract (hbin.minor hMD) disjoint_sdiff_left,
      binarySplit_delete (hbin.minor hR_minor) T Y₁', ← binarySplit_inter_ground R' (T \ Y₁')]
  have hY₂'_sub : Y₂' ⊆ R'.E := fun y hy ↦ by
    simp only [R', R, delete_ground, contract_ground, mem_sdiff]
    exact ⟨⟨⟨hY₂E hy.1, fun h ↦ disjoint_left.mp hY₂₁.symm h.1 hy.1⟩, fun h ↦ h.2 hy.2⟩,
      fun h ↦ disjoint_left.mp hY₂₁.symm h.1 hy.1⟩
  let fSome := Option.some_injective α; let eMap := isoMap R' fSome.injOn
  let R'' : Matroid (Option α) := R'.map some fSome.injOn
  have hR''_bin : R''.IsBinary :=
    isBinary_iff.mpr (eMap.symm.isRepresentableOver_iff.mpr (isBinary_iff.mp hR'bin))
  have hnone_not : (none : Option α) ∉ R''.E := by
    rw [map_ground]; rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h
  let T'' : Set (Option α) := some '' T'
  let P : Matroid (Option α) := binaryElemSplit R'' T'' none
  let Q : Matroid (Option α) := P ／ (some '' Y₂')
  have hQ_bin : Q.IsBinary := (binaryElemSplit_isBinary R'' T'' none).minor
    (by simpa using contract_delete_isMinor P (some '' Y₂') ∅)
  have hnone_Q : (none : Option α) ∈ Q.E := by
    rw [contract_ground, binaryElemSplit_ground]
    exact ⟨mem_insert _ _, fun ⟨_, _, h⟩ ↦ Option.some_ne_none _ h⟩
  have hQ_del : (Q ＼ {none}).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
    have hdisj_n : Disjoint (some '' Y₂') {none} :=
      disjoint_singleton_right.mpr fun ⟨_, _, h⟩ ↦ Option.some_ne_none _ h
    have hdel_eq : Q ＼ {none} = binarySplit R'' T'' ／ (some '' Y₂') := by
      dsimp only [Q]
      rw [contract_delete_comm P hdisj_n, binaryElemSplit_deleteElem hR''_bin T'' hnone_not]
    let eBS := isoMap (binarySplit R' T') (by rw [binarySplit_ground]; exact fSome.injOn)
    have hsub : Y₂' ⊆ (binarySplit R' T').E := by rw [binarySplit_ground]; exact hY₂'_sub
    have hiso_con : ((binarySplit R' T') ／ Y₂').Iso (binarySplit R'' T'' ／ (some '' Y₂')) := by
      have hcon := eBS.contract hsub
      rwa [isoMap_image_eq_image (binarySplit R' T') _ hsub, binarySplit_map_some hR'bin T'] at hcon
    rw [hdel_eq]; exact _root_.Matroid.IsIso.trans ⟨hiso_con.symm⟩ (hM'_split ▸ hM'_iso)
  have hQ_con : (Q ／ {none}).IsIso (R' ／ Y₂') := by
    dsimp only [Q]
    rw [contract_contract, union_comm, ← contract_contract,
      binaryElemSplit_contractElem hR''_bin T'' hnone_not]
    have himgY : eMap.image Y₂' = some '' Y₂' := isoMap_image_eq_image R' fSome.injOn hY₂'_sub
    exact ⟨(by simpa [himgY] using
      eMap.contract hY₂'_sub : (R' ／ Y₂').Iso (R'' ／ (some '' Y₂'))).symm⟩
  have hR'Y₂'_minor : R' ／ Y₂' ≤m M :=
    (by simpa using contract_delete_isMinor R' Y₂' ∅ : R' ／ Y₂' ≤m R').trans hR'_minor
  rcases exists_isIso_quotient_cycleMatroidK4 hQ_bin hnone_Q hQ_del with hK4 | h1 | h3
  · exact IsGammoid.not_hasIsoMinor_cycleMatroidK4 hgam
      ⟨R' ／ Y₂', hR'Y₂'_minor, hQ_con.symm.trans hK4⟩
  · exact hG1 ⟨R' ／ Y₂', hR'Y₂'_minor, hQ_con.symm.trans h1⟩
  · exact hG3 ⟨R' ／ Y₂', hR'Y₂'_minor, hQ_con.symm.trans h3⟩

private lemma endpointsGraph_cycleMatroid_eq {G : Graph (Fin 3) (Fin 6)}
    (f : Fin 6 → Fin 3 × Fin 3) (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hlink : ∀ e u v, G.IsLink e u v ↔
      (u = (f e).1 ∧ v = (f e).2) ∨ (u = (f e).2 ∧ v = (f e).1))
    (v : Fin 6 → Fin 2 → ZMod 2)
    (hvals : ∀ e : Fin 6, (if (f e).1 = (f e).2 then (0 : Fin 2 → ZMod 2)
      else ![if (f e).1 = 0 ∨ (f e).2 = 0 then (if (f e).1 = 0 ∧ (f e).2 = 0 then 0 else 1) else 0,
        if (f e).1 = 2 ∨ (f e).2 = 2 then (if (f e).1 = 2 ∧ (f e).2 = 2 then 0 else 1) else 0]) =
      v e) :
    G.cycleMatroid = vectorMatroid (ZMod 2) v Set.univ := by
  classical
  let proj : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun g i ↦ if i = 0 then g 0 else g 2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  rw [cycleMatroid_eq_vectorMatroid_zmod_two, hE]
  refine ext_indep rfl fun I _ ↦ ?_
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right (subset_univ _),
    and_iff_right (subset_univ _)]
  have hinj : InjOn proj (span (ZMod 2) (range (graphIncVec G))) := fun u hu v' hv' huv ↦ by
    have hsum0 : ∀ w ∈ span (ZMod 2) (range (graphIncVec G)), w 0 + w 1 + w 2 = 0 := fun w hw ↦ by
      refine Submodule.span_induction ?_ (by decide)
        (fun a b _ _ ha hb ↦ by simp only [Pi.add_apply]; linear_combination ha + hb)
        (fun c a _ ha ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha) hw
      rintro _ ⟨e, rfl⟩
      have h : ∑ x : Fin 3, graphIncVec G e x = 0 := by
        let ev : V(G) ≃ Fin 3 := (Set.equivOfEq hV).trans (Equiv.Set.univ (Fin 3))
        rw [← Fintype.sum_equiv ev _ _ (fun _ ↦ rfl)]; exact graphIncVec_sum_over_verts (G := G) e
      rw [Fin.sum_univ_three] at h; simpa [add_assoc] using h
    have hu0 := hsum0 u hu; have hv0 := hsum0 v' hv'
    have h0 : u 0 = v' 0 := by simpa [proj] using congr_fun huv 0
    have h2 : u 2 = v' 2 := by simpa [proj] using congr_fun huv 1
    ext i; fin_cases i
    · exact h0
    · change u 1 = v' 1; linear_combination hu0 - hv0 - h0 - h2
    · exact h2
  let S := span (ZMod 2) (range (graphIncVec G))
  let φ : S →ₗ[ZMod 2] (Fin 2 → ZMod 2) := proj.comp S.subtype
  let vS : Fin 6 → S := fun e ↦ ⟨graphIncVec G e, subset_span ⟨e, rfl⟩⟩
  have hinc : ∀ e x, graphIncVec G e x = if (f e).1 = (f e).2 then 0
      else (if x = (f e).1 then 1 else 0) + (if x = (f e).2 then 1 else 0) := fun e x ↦ by
    rw [graphIncVec_of_isLink ((hlink e (f e).1 (f e).2).mpr (Or.inl ⟨rfl, rfl⟩)) x]
    by_cases hloop : (f e).1 = (f e).2
    · simp only [hloop, ↓reduceIte]
      by_cases hx : x = (f e).2 <;> simp [hx, (by decide : (1 : ZMod 2) + 1 = 0)]
    · simp only [hloop, ↓reduceIte]; convert rfl
  have hfcomp : φ ∘ vS = v := by
    ext e i; rw [← congr_fun (hvals e) i]
    change (if i = 0 then graphIncVec G e 0 else graphIncVec G e 2) = _
    rw [hinc e 0, hinc e 2]; rcases he : f e with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> simp
  have h1 : (fun x : I ↦ graphIncVec G x.1) = S.subtype ∘ (fun x : I ↦ vS x.1) := rfl
  have h2 : (fun x : I ↦ v x.1) = φ ∘ (fun x : I ↦ vS x.1) :=
    funext fun x ↦ (congr_fun hfcomp x.1).symm
  rw [h1, h2, LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
    LinearMap.linearIndependent_iff φ
      (LinearMap.ker_eq_bot.mpr fun ⟨_, hu⟩ ⟨_, hw⟩ h ↦ Subtype.ext (hinj hu hw h))]

private lemma isIso_binarySplit_fin6_cycleMatroidK4 (G : Graph (Fin 3) (Fin 6))
    (f : Fin 6 → Fin 3 × Fin 3) (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hlink : ∀ e u v, G.IsLink e u v ↔
      (u = (f e).1 ∧ v = (f e).2) ∨ (u = (f e).2 ∧ v = (f e).1))
    (v : Fin 6 → Fin 2 → ZMod 2)
    (hvals : ∀ e : Fin 6, (if (f e).1 = (f e).2 then (0 : Fin 2 → ZMod 2)
      else ![if (f e).1 = 0 ∨ (f e).2 = 0 then (if (f e).1 = 0 ∧ (f e).2 = 0 then 0 else 1) else 0,
        if (f e).1 = 2 ∨ (f e).2 = 2 then (if (f e).1 = 2 ∧ (f e).2 = 2 then 0 else 1) else 0]) =
      v e)
    (T : Set (Fin 6)) (L : (ZMod 2 × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] (Fin 4 → ZMod 2))
    (hker : LinearMap.ker L = ⊥) (ψ : Fin 6 → Fin 6) (hψ : Bijective ψ)
    (hmap : ∀ i : Fin 6, L (binarySplitVec v T i) = k4IncFun (ψ i)) :
    (binarySplit G.cycleMatroid T).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  have hG := endpointsGraph_cycleMatroid_eq f hV hE hlink v hvals
  have hEG : G.cycleMatroid.E = Set.univ := (Graph.cycleMatroid_ground G).trans hE
  rw [binarySplit_eq_binarySplitVectorMatroid (hEG ▸ hG) T, binarySplitVectorMatroid_def, hEG,
    cycleMatroid_eq_vectorMatroid_zmod_two]
  let e : (Set.univ : Set (Fin 6)) ≃
      E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) :=
    (Equiv.Set.univ (Fin 6)).trans ((Equiv.ofBijective ψ hψ).trans k4EdgeEquiv)
  refine vectorMatroid_isIso_of_equiv e L hker fun ⟨i, _⟩ ↦ ?_
  rw [show (e ⟨i, trivial⟩).1 = k4EdgeFun (ψ i) from rfl, k4EdgeFun_graphIncVec, hmap i]

/-- Explicit 3-element binary splitting witness on $G_1$ (`PaperLib.Graph.triangleTwoDoublesLoop`):
splitting at `{0, 1, 3}` produces a matroid isomorphic to $M(K_4)$. -/
theorem isIso_binarySplit_triangleTwoDoublesLoop_cycleMatroidK4 :
    (binarySplit PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid
        ({0, 1, 3} : Set (Fin 6))).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  let v₁ : Fin 6 → Fin 2 → ZMod 2 := ![0, ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1]]
  let L : (ZMod 2 × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1, p.2 0, p.2 1, p.1 + p.2 0 + p.2 1]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp [add_assoc, add_left_comm]
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp [mul_add] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦
    Prod.ext (congr_fun hEq 0) (funext fun j ↦ by
      fin_cases j
      · exact congr_fun hEq 1
      · exact congr_fun hEq 2)
  exact isIso_binarySplit_fin6_cycleMatroidK4 _ ![(1, 1), (0, 1), (0, 1), (1, 2), (1, 2), (2, 0)]
    rfl rfl (fun _ _ _ ↦ Iff.rfl) v₁ (by intro e; fin_cases e <;> decide) {0, 1, 3} L hker
    ![2, 0, 4, 1, 5, 3] (by decide) fun i ↦ by
      ext k; fin_cases i <;> fin_cases k <;>
        simp [L, v₁, binarySplitVec_def, k4IncFun, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- Explicit 3-element binary splitting witness on $G_3$ (`PaperLib.Graph.doubledTriangle`):
splitting at `{0, 2, 4}` produces a matroid isomorphic to $M(K_4)$. -/
theorem isIso_binarySplit_doubledTriangle_cycleMatroidK4 :
    (binarySplit PaperLib.Graph.doubledTriangle.cycleMatroid
        ({0, 2, 4} : Set (Fin 6))).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid := by
  let v₃ : Fin 6 → Fin 2 → ZMod 2 := ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]]
  let L : (ZMod 2 × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1 + p.2 0 + p.2 1, p.1 + p.2 0, p.1 + p.2 1, p.1]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp [add_assoc, add_left_comm]
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp [mul_add] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun ⟨_, b₁⟩ ⟨_, b₂⟩ hEq ↦ by
    have h1 := congr_fun hEq 1; have h2 := congr_fun hEq 2; have h3 := congr_fun hEq 3
    dsimp [L] at h1 h2 h3
    have hb0 : b₁ 0 = b₂ 0 := by linear_combination h1 - h3
    have hb1 : b₁ 1 = b₂ 1 := by linear_combination h2 - h3
    exact Prod.ext h3 (funext fun j ↦ by fin_cases j <;> assumption)
  exact isIso_binarySplit_fin6_cycleMatroidK4 _ ![(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)]
    rfl rfl (fun _ _ _ ↦ Iff.rfl) v₃ (by intro e; fin_cases e <;> decide) {0, 2, 4} L hker
    ![5, 0, 4, 1, 2, 3] (by decide) fun i ↦ by
      ext k; fin_cases i <;> fin_cases k <;>
        simp [L, v₃, binarySplitVec_def, k4IncFun, (by decide : (1 : ZMod 2) + 1 = 0)]

private lemma not_forall_ncard_three_split_of_hasIsoMinor {α : Type*} {M : Matroid α}
    (hbin : M.IsBinary) {N : Matroid (Fin 6)} (hmin : M.HasIsoMinor N)
    {T₀ : Set (Fin 6)} (hT₀sub : T₀ ⊆ N.E) (hT₀card : T₀.ncard = 3)
    (hK4 : (binarySplit N T₀).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid)
    (hAll : ∀ T ⊆ M.E, T.ncard = 3 → IsGammoid (binarySplit M T)) : False := by
  obtain ⟨M', hM'_minor, ⟨e⟩⟩ := hmin
  obtain ⟨C, D, _, _, _, hM'_eq⟩ := hM'_minor.exists_eq_contract_delete_disjoint
  let T : Set α := e.symm.image T₀
  have hTM' : T ⊆ M'.E := e.symm.image_subset_ground T₀
  have hgamT : IsGammoid (binarySplit M T) :=
    hAll T (hTM'.trans hM'_minor.subset) (by rw [e.symm.ncard_image hT₀sub, hT₀card])
  have hCT : Disjoint C T := disjoint_left.mpr fun c hcC hcT ↦ by
    have hcM' : c ∈ M'.E := hTM' hcT
    rw [hM'_eq, delete_ground, contract_ground] at hcM'; exact hcM'.1.2 hcC
  have hsplit_minor : binarySplit M' T ≤m binarySplit M T := by
    have hMC : M ／ C ≤m M := by simpa using contract_delete_isMinor M C ∅
    rw [hM'_eq, ← binarySplit_delete' (hbin.minor hMC) T D, ← binarySplit_contract hbin hCT]
    exact contract_delete_isMinor _ C D
  have hisoK4 : (binarySplit M' T).IsIso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
    _root_.Matroid.IsIso.trans
      ⟨e.image_symm_image hT₀sub ▸ Iso.binarySplit e (hbin.minor hM'_minor) T⟩ hK4
  exact not_isGammoid_cycleMatroidK4
    ((IsIso.isGammoid_iff hisoK4).mp (IsGammoid.of_isMinor hsplit_minor hgamT))

/-- **3-element binary-splitting characterization for binary gammoids**: for a binary gammoid `M`,
`binarySplit M T` is a gammoid for every `3`-element subset `T ⊆ M.E` if and only if `M` has no
minor isomorphic to $M(G_1)$ or $M(G_3)$. -/
theorem forall_ncard_eq_three_isGammoid_binarySplit_iff {α : Type*} {M : Matroid α}
    (hbin : M.IsBinary) (hgam : IsGammoid M) :
    (∀ T ⊆ M.E, T.ncard = 3 → IsGammoid (binarySplit M T)) ↔
      ¬ M.HasIsoMinor PaperLib.Graph.triangleTwoDoublesLoop.cycleMatroid ∧
      ¬ M.HasIsoMinor PaperLib.Graph.doubledTriangle.cycleMatroid := by
  refine ⟨fun hAll ↦ ⟨fun hG1 ↦ ?_, fun hG3 ↦ ?_⟩,
    fun ⟨hG1, hG3⟩ T _ _ ↦ isGammoid_binarySplit_of_not_hasIsoMinor hbin hgam hG1 hG3 T⟩
  · exact not_forall_ncard_three_split_of_hasIsoMinor hbin hG1 (T₀ := {0, 1, 3})
      (Graph.cycleMatroid_ground _ ▸ subset_univ _)
      ((ncard_insert_of_notMem (by simp)).trans (congrArg Nat.succ (ncard_pair (by decide))))
      isIso_binarySplit_triangleTwoDoublesLoop_cycleMatroidK4 hAll
  · exact not_forall_ncard_three_split_of_hasIsoMinor hbin hG3 (T₀ := {0, 2, 4})
      (Graph.cycleMatroid_ground _ ▸ subset_univ _)
      ((ncard_insert_of_notMem (by simp)).trans (congrArg Nat.succ (ncard_pair (by decide))))
      isIso_binarySplit_doubledTriangle_cycleMatroidK4 hAll

end BinarySplittingCharacterization

end PaperLib.Matroid
