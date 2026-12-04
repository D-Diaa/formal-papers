module

public import PaperLib.Combinatorics.Hypergraph.PatternLagrangian

import PaperLib.Combinatorics.HypergraphRegularity.RemovalConsequences
import Mathlib.Data.Fintype.Perm

/-!
# Minimal Pattern Endomorphism Rigidity, Cloning Degrees, and Subconstruction Stability

This module develops the structural and variational machinery for minimal `r`-uniform hypergraph
patterns (`TauCeti.UniformPattern.IsMinimal`) used in the proof of Pikhurko's minimal pattern
theorem:

1. **Multinomial pushforward and endomorphism rigidity of minimal patterns**:
   - Ordered-tuple expansion of `lagrangianPoly` and the multinomial pushforward inequality
     `lagrangianPoly_le_of_map_mem_edges` for part maps preserving pattern edges.
   - Endomorphism rigidity `IsMinimal.bijective_of_map_mem_edges`: every part map
     `τ : Fin m → Fin m` sending `P.edges` into `P.edges` on a minimal pattern `P` is a bijection
     and a pattern automorphism (`Y ∈ P.edges ↔ Y.map τ ∈ P.edges`).
   - Separating link profiles `IsMinimal.exists_link_mem_and_notMem`: for any distinct parts
     `i₀ ≠ i₁` of a minimal pattern `P` (`1 ≤ r`), some `(r - 1)`-multiset `L` satisfies
     `i₀ ::ₘ L ∈ P.edges` and `i₁ ::ₘ L ∉ P.edges`.
2. **Simplex interior margin and approximate first-order upper bounds**:
   - `IsMinimal.exists_coord_lower_bound`: near-optimal simplex vectors of a minimal pattern are
     uniformly bounded away from every boundary face of `stdSimplexSet m`.
   - `exists_partialDeriv_le_add_of_lagrangianPoly_ge`: near-optimal simplex vectors satisfy uniform
     upper bounds `P.partialDeriv j x ≤ P.lagrangian + δ` across all parts `j : Fin m`.
3. **Bounded-order non-subconstruction forbidden families, cloning degrees, and edit stability**:
   - `nonSubconstructionFamily P M`: all `r`-uniform hypergraphs on `Fin s` (`s ≤ M`) that are not
     `P`-subconstructions, with finiteness, blowup freeness, subset coloring on `≤ M` vertices, and
     exact `P`-construction structure for all extremal hypergraphs of order `n ≤ M`.
   - Vertex-cloning minimum-degree inequality
     `degree_le_degree_add_pow_of_isFree_nonSubconstructionFamily` on extremal
     `(nonSubconstructionFamily P M)`-free hypergraphs.
   - Edit-distance stability `exists_editDist_blowup_le_of_isFree_nonSubconstructionFamily` derived
     from the induced hypergraph removal lemma
     (`TauCeti.UniformHypergraph.induced_hypergraph_removal`).
4. **Clean-template coloring rigidity and product-tuple template existence**:
   - `exists_automorphism_of_clean_template`: in any `(P.nonSubconstructionFamily M)`-free
     hypergraph on `Fin n`, a clean disjoint block family `W : Fin m → Finset (Fin n)` forces a
     pattern automorphism `π : Fin m → Fin m` matching the induced coloring on good protected
     vertices.
   - `exists_clean_template_of_bounds`: first-moment product-tuple counting producing a clean block
     family whenever part sizes are large and missing-edge counts are small.

## Main declarations

- `TauCeti.UniformPattern.lagrangianPoly_le_of_map_mem_edges`,
  `TauCeti.UniformPattern.IsMinimal.bijective_of_map_mem_edges`,
  `TauCeti.UniformPattern.IsMinimal.exists_link_mem_and_notMem`.
- `TauCeti.UniformPattern.IsMinimal.exists_coord_lower_bound`,
  `TauCeti.UniformPattern.exists_partialDeriv_le_add_of_lagrangianPoly_ge`.
- `TauCeti.UniformPattern.nonSubconstructionFamily`,
  `TauCeti.UniformPattern.nonSubconstructionFamily_def`,
  `TauCeti.UniformPattern.mem_nonSubconstructionFamily_iff`,
  `TauCeti.UniformPattern.finite_nonSubconstructionFamily`,
  `TauCeti.UniformPattern.isFree_blowup_nonSubconstructionFamily`,
  `TauCeti.UniformPattern.maxEdges_le_turanNumber_nonSubconstructionFamily`,
  `TauCeti.UniformPattern.exists_color_of_card_le_of_isFree_nonSubconstructionFamily`,
  `TauCeti.UniformPattern.isConstruction_of_le_of_isFree_nonSubconstructionFamily`,
  `TauCeti.UniformPattern.degree_le_degree_add_pow_of_isFree_nonSubconstructionFamily`,
  `TauCeti.UniformPattern.exists_editDist_blowup_le_of_isFree_nonSubconstructionFamily`.
- `TauCeti.UniformPattern.exists_automorphism_of_clean_template`,
  `TauCeti.UniformPattern.exists_clean_template_of_bounds`,
  `TauCeti.UniformPattern.localDefect`, `TauCeti.UniformPattern.localDefect_def`,
  `TauCeti.UniformPattern.sum_localDefect_eq_mul_editDist`,
  `TauCeti.UniformPattern.localDefect_add_degree_le_of_editDist_le`,
  `TauCeti.UniformPattern.factorial_mul_degree_blowup_update_le`.
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti.UniformPattern

/-! ### 1. Multinomial Pushforward and Endomorphism Rigidity of Minimal Patterns -/

section EndomorphismRigidity

private def tupleProfile {r m : ℕ} (g : Fin r → Fin m) : Multiset (Fin m) :=
  (univ : Finset (Fin r)).val.map g

private lemma count_tupleProfile {r m : ℕ} (g : Fin r → Fin m) (i : Fin m) :
    (tupleProfile g).count i = #(univ.filter (g · = i)) := by
  rw [tupleProfile, Multiset.count_eq_card_filter_eq, Multiset.filter_map]
  simp [Finset.filter, eq_comm]

private lemma map_tupleProfile {r m k : ℕ} (g : Fin r → Fin m) (τ : Fin m → Fin k) :
    (tupleProfile g).map τ = tupleProfile (τ ∘ g) := by
  rw [tupleProfile, tupleProfile, Multiset.map_map]

private lemma sum_count_multiset {m : ℕ} (Y : Multiset (Fin m)) :
    ∑ i : Fin m, Y.count i = Y.card := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, ← ih]
    simp_rw [Multiset.count_cons]
    rw [sum_add_distrib, sum_ite_eq' univ a (fun _ ↦ 1), ite_eq_left (mem_univ a), add_comm]

private lemma sigma_cast_snd {m : ℕ} {f : Fin m → ℕ} (p : Σ i : Fin m, Fin (f i)) {i : Fin m}
    (h : p.1 = i) : (⟨i, cast (congrArg (fun j ↦ Fin (f j)) h) p.2⟩ : Σ j, Fin (f j)) = p := by
  rcases p with ⟨j, kj⟩
  dsimp only at h
  subst h
  rfl

private lemma card_tuples_with_profile_mul_prod_factorial {r m : ℕ} (Y : Multiset (Fin m))
    (hY : Y.card = r) :
    #(univ.filter fun g : Fin r → Fin m ↦ tupleProfile g = Y) *
      ∏ i : Fin m, (Y.count i).factorial = r.factorial := by
  classical
  let Q := Σ i : Fin m, Fin (Y.count i)
  have hQcard : Fintype.card Q = r := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact (sum_count_multiset Y).trans hY
  have hperm : Fintype.card (Fin r ≃ Q) = r.factorial := by
    let eqv := Equiv.equivCongr (Equiv.refl (Fin r)) (Fintype.equivFinOfCardEq hQcard)
    rw [Fintype.card_congr eqv, Fintype.card_perm, Fintype.card_fin]
  let S := univ.filter fun g : Fin r → Fin m ↦ tupleProfile g = Y
  have hpart : Fintype.card (Fin r ≃ Q) =
      ∑ g ∈ S, #(univ.filter fun e : Fin r ≃ Q ↦ (fun t ↦ (e t).1) = g) := by
    rw [← card_univ]
    have hsub : ∀ e : Fin r ≃ Q, (fun t ↦ (e t).1) ∈ S := fun e ↦ by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      ext i
      rw [count_tupleProfile]
      let φ : {t : Fin r // (e t).1 = i} ≃ Fin (Y.count i) :=
        { toFun := fun x ↦ cast (congrArg (fun j ↦ Fin (Y.count j)) x.2) (e x.1).2
          invFun := fun k ↦ ⟨e.symm ⟨i, k⟩, by simp⟩
          left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
            dsimp only
            rw [sigma_cast_snd (e t) ht, e.symm_apply_apply]
          right_inv := fun k ↦ by
            dsimp only
            have h1 : e (e.symm ⟨i, k⟩) = ⟨i, k⟩ := e.apply_symm_apply ⟨i, k⟩
            have h2 : (e (e.symm ⟨i, k⟩)).2 ≍ k := by
              generalize e (e.symm ⟨i, k⟩) = p at h1 ⊢
              subst h1
              rfl
            exact eq_of_heq ((cast_heq _ _).trans h2) }
      have hfc := Fintype.card_congr φ
      rwa [Fintype.card_subtype, Fintype.card_fin] at hfc
    simpa using (card_eq_sum_card_fiberwise (f := fun e : Fin r ≃ Q ↦ fun t ↦ (e t).1)
      (s := univ) (t := S) fun e _ ↦ hsub e)
  have hfib : ∀ g ∈ S,
      #(univ.filter fun e : Fin r ≃ Q ↦ (fun t ↦ (e t).1) = g) =
        ∏ i : Fin m, (Y.count i).factorial := by
    intro g hg
    have hprof : tupleProfile g = Y := (mem_filter.mp hg).2
    let F := ∀ i : Fin m, {t : Fin r // g t = i} ≃ Fin (Y.count i)
    have hFcard : Fintype.card F = ∏ i : Fin m, (Y.count i).factorial := by
      rw [Fintype.card_pi]
      refine prod_congr rfl fun i _ ↦ ?_
      have hci : Fintype.card {t : Fin r // g t = i} = Y.count i := by
        rw [Fintype.card_subtype, ← count_tupleProfile, hprof]
      rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hci) (Equiv.refl _)),
        Fintype.card_perm, Fintype.card_fin]
    let ψ : {e : Fin r ≃ Q // (fun t ↦ (e t).1) = g} ≃ F :=
      { toFun := fun ⟨e, he⟩ i ↦
          { toFun := fun ⟨t, ht⟩ ↦
              cast (congrArg (fun j ↦ Fin (Y.count j)) ((congrFun he t).trans ht)) (e t).2
            invFun := fun k ↦ ⟨e.symm ⟨i, k⟩, by
              have h1 := congrFun he (e.symm ⟨i, k⟩)
              simpa using h1.symm⟩
            left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
              dsimp only
              rw [sigma_cast_snd (e t) ((congrFun he t).trans ht), e.symm_apply_apply]
            right_inv := fun k ↦ by
              dsimp only
              have h1 : e (e.symm ⟨i, k⟩) = ⟨i, k⟩ := e.apply_symm_apply ⟨i, k⟩
              have h2 : (e (e.symm ⟨i, k⟩)).2 ≍ k := by
                generalize e (e.symm ⟨i, k⟩) = p at h1 ⊢
                subst h1
                rfl
              exact eq_of_heq ((cast_heq _ _).trans h2) }
        invFun := fun fam ↦
          ⟨{ toFun := fun t ↦ ⟨g t, fam (g t) ⟨t, rfl⟩⟩
             invFun := fun ⟨i, k⟩ ↦ ((fam i).symm k).1
             left_inv := fun t ↦ by
               have h := (fam (g t)).symm_apply_apply ⟨t, rfl⟩
               exact congrArg Subtype.val h
             right_inv := fun ⟨i, k⟩ ↦ by
               have hi : g (((fam i).symm k).1) = i := ((fam i).symm k).2
               refine Sigma.ext hi ?_
               have hfam : fam (g (((fam i).symm k).1)) ⟨((fam i).symm k).1, rfl⟩ ≍
                   fam i ((fam i).symm k) := by
                 generalize htk : (fam i).symm k = tk at hi ⊢
                 rcases tk with ⟨t, ht⟩
                 dsimp only at hi ⊢
                 subst hi
                 rfl
               exact hfam.trans (heq_of_eq ((fam i).apply_symm_apply k)) }, rfl⟩
        left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| Equiv.ext fun t ↦ by
          dsimp only
          exact sigma_cast_snd (e t) (congrFun he t)
        right_inv := fun fam ↦ funext fun i ↦ Equiv.ext fun ⟨t, ht⟩ ↦ by
          subst ht
          rfl }
    rw [← hFcard, ← Fintype.card_congr ψ, Fintype.card_subtype]
  rw [← hperm, hpart, sum_congr rfl hfib, sum_const, smul_eq_mul]

private lemma prod_tuple_eq_prod_pow {r m : ℕ} (g : Fin r → Fin m) (x : Fin m → ℝ) :
    ∏ t : Fin r, x (g t) = ∏ i : Fin m, (x i) ^ ((tupleProfile g).count i) := by
  have hpart : (univ : Finset (Fin r)) = univ.biUnion (fun i : Fin m ↦ univ.filter (g · = i)) := by
    ext t; simp
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin m)) : Set (Fin m))
      (fun i : Fin m ↦ univ.filter (g · = i)) := fun i _ j _ hij ↦
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)
  conv_lhs => rw [hpart, prod_biUnion hdisj]
  refine prod_congr rfl fun i _ ↦ ?_
  have hconst : ∏ t ∈ univ.filter (g · = i), x (g t) = ∏ _t ∈ univ.filter (g · = i), x i :=
    prod_congr rfl fun t ht ↦ congrArg x (mem_filter.mp ht).2
  rw [hconst, prod_const, count_tupleProfile]

private lemma lagrangianPoly_eq_sum_tuples {r m : ℕ} (P : UniformPattern r m) (x : Fin m → ℝ) :
    P.lagrangianPoly x =
      ∑ g ∈ univ.filter (fun g : Fin r → Fin m ↦ tupleProfile g ∈ P.edges),
        ∏ t : Fin r, x (g t) := by
  have hpart : (univ.filter fun g : Fin r → Fin m ↦ tupleProfile g ∈ P.edges) =
      P.edges.biUnion (fun Y ↦ univ.filter fun g : Fin r → Fin m ↦ tupleProfile g = Y) := by
    ext g; simp
  have hdisj : Set.PairwiseDisjoint (P.edges : Set (Multiset (Fin m)))
      (fun Y ↦ univ.filter fun g : Fin r → Fin m ↦ tupleProfile g = Y) :=
    fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpart, sum_biUnion hdisj, lagrangianPoly_def, mul_sum]
  refine sum_congr rfl fun Y hY ↦ ?_
  have hsum : ∑ g ∈ univ.filter (fun g : Fin r → Fin m ↦ tupleProfile g = Y),
        ∏ t : Fin r, x (g t) =
      (#(univ.filter fun g : Fin r → Fin m ↦ tupleProfile g = Y) : ℝ) *
        ∏ i : Fin m, (x i) ^ (Y.count i) := by
    have hcongr : ∑ g ∈ univ.filter (fun g : Fin r → Fin m ↦ tupleProfile g = Y),
          ∏ t : Fin r, x (g t) =
        ∑ _g ∈ univ.filter (fun g : Fin r → Fin m ↦ tupleProfile g = Y),
          ∏ i : Fin m, (x i) ^ (Y.count i) :=
      sum_congr rfl fun g hg ↦ by rw [prod_tuple_eq_prod_pow, (mem_filter.mp hg).2]
    rw [hcongr, sum_const, nsmul_eq_mul]
  rw [hsum, prod_div_distrib]
  have hfac_nat := card_tuples_with_profile_mul_prod_factorial Y (P.edge_card Y hY)
  have hfac : (#(univ.filter fun g : Fin r → Fin m ↦ tupleProfile g = Y) : ℝ) *
      (∏ i : Fin m, ((Y.count i).factorial : ℝ)) = (r.factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hprod_ne : (∏ i : Fin m, ((Y.count i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfac]
  field_simp [hprod_ne]

/-- **Multinomial pushforward inequality**: if `τ : Fin m → Fin m` maps every multiset edge of `P`
into `P.edges`, then pushing forward any nonnegative vector `x : Fin m → ℝ` along `τ` does not
decrease `P.lagrangianPoly`. -/
theorem lagrangianPoly_le_of_map_mem_edges {r m : ℕ} (P : UniformPattern r m)
    {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : Fin m → Fin m}
    (hτ : ∀ Y ∈ P.edges, Y.map τ ∈ P.edges) :
    P.lagrangianPoly x ≤ P.lagrangianPoly (fun j ↦ ∑ i ∈ univ.filter (τ · = j), x i) := by
  classical
  let y : Fin m → ℝ := fun j ↦ ∑ i ∈ univ.filter (τ · = j), x i
  rw [lagrangianPoly_eq_sum_tuples P x, lagrangianPoly_eq_sum_tuples P y]
  have hexpand : ∀ h : Fin r → Fin m,
      ∏ t : Fin r, y (h t) =
        ∑ g ∈ univ.filter (fun g : Fin r → Fin m ↦ τ ∘ g = h), ∏ t : Fin r, x (g t) := by
    intro h
    dsimp only [y]
    rw [Finset.prod_sum]
    refine sum_bij (fun g _ t ↦ g t (mem_univ t)) ?_ ?_ ?_ ?_
    · intro g hg
      rw [mem_pi] at hg
      rw [mem_filter]
      refine ⟨mem_univ _, funext fun t ↦ (mem_filter.mp (hg t (mem_univ t))).2⟩
    · intro g₁ _ g₂ _ hEq
      funext t ht
      exact congrFun hEq t
    · intro g hg
      have hgh : τ ∘ g = h := (mem_filter.mp hg).2
      refine ⟨fun t _ ↦ g t, mem_pi.mpr fun t _ ↦ mem_filter.mpr ⟨mem_univ _, congrFun hgh t⟩,
        rfl⟩
    · intro g _
      exact prod_attach univ (fun t ↦ x (g t (mem_univ t)))
  have hsum_rhs :
      (∑ h ∈ univ.filter (fun h : Fin r → Fin m ↦ tupleProfile h ∈ P.edges),
        ∏ t : Fin r, y (h t)) =
      ∑ g ∈ univ.filter (fun g : Fin r → Fin m ↦ tupleProfile (τ ∘ g) ∈ P.edges),
        ∏ t : Fin r, x (g t) := by
    simp_rw [hexpand]
    have hdisj : Set.PairwiseDisjoint
        ((univ.filter fun h : Fin r → Fin m ↦ tupleProfile h ∈ P.edges) : Set (Fin r → Fin m))
        (fun h ↦ univ.filter fun g : Fin r → Fin m ↦ τ ∘ g = h) :=
      fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← sum_biUnion hdisj]
    congr 1
    ext g
    simp
  rw [hsum_rhs]
  refine sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_)
    (fun g _ _ ↦ prod_nonneg fun t _ ↦ hx (g t))
  rw [mem_filter] at hg ⊢
  rw [← map_tupleProfile]
  exact ⟨mem_univ _, hτ _ hg.2⟩

/-- **Endomorphism rigidity of minimal patterns**: on a minimal pattern `P`, every part map
`τ : Fin m → Fin m` sending `P.edges` into `P.edges` is bijective and preserves `P.edges` in both
directions (`Y ∈ P.edges ↔ Y.map τ ∈ P.edges`). -/
theorem IsMinimal.bijective_of_map_mem_edges {r m : ℕ} {P : UniformPattern r m}
    (hP : P.IsMinimal) {τ : Fin m → Fin m} (hτ : ∀ Y ∈ P.edges, Y.map τ ∈ P.edges) :
    Function.Bijective τ ∧ ∀ Y : Multiset (Fin m), Y ∈ P.edges ↔ Y.map τ ∈ P.edges := by
  have hm : 0 < m := (isMinimal_iff.mp hP).1
  have hsurj : Function.Surjective τ := by
    by_contra hnsurj
    unfold Function.Surjective at hnsurj
    push Not at hnsurj
    rcases hnsurj with ⟨j₀, hj₀⟩
    obtain ⟨x, hx, hmax⟩ := P.exists_lagrangianPoly_eq_lagrangian hm
    obtain ⟨hx_nn, hx_sum⟩ := mem_stdSimplexSet_iff.mp hx
    let y : Fin m → ℝ := fun j ↦ ∑ i ∈ univ.filter (τ · = j), x i
    have hy_mem : y ∈ stdSimplexSet m := by
      refine mem_stdSimplexSet_iff.mpr ⟨fun j ↦ sum_nonneg fun i _ ↦ hx_nn i, ?_⟩
      dsimp only [y]
      have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin m)) : Set (Fin m))
          (fun j : Fin m ↦ univ.filter (τ · = j)) :=
        fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [← sum_biUnion hdisj]
      have hall : univ.biUnion (fun j : Fin m ↦ univ.filter (τ · = j)) = univ := by ext i; simp
      rw [hall, hx_sum]
    have hy_zero : y j₀ = 0 := by
      dsimp only [y]
      have hemp : univ.filter (τ · = j₀) = ∅ :=
        filter_eq_empty_iff.mpr fun i _ ↦ hj₀ i
      rw [hemp, sum_empty]
    have hle1 : P.lagrangian ≤ P.lagrangianPoly y := by
      rw [← hmax]
      exact P.lagrangianPoly_le_of_map_mem_edges hx_nn hτ
    have hle2 : P.lagrangianPoly y ≤ (P.deletePart j₀).lagrangian := by
      rw [← P.lagrangianPoly_deletePart_of_eq_zero hy_zero]
      exact (P.deletePart j₀).lagrangianPoly_le_lagrangian hy_mem
    exact not_lt_of_ge (hle1.trans hle2) ((isMinimal_iff.mp hP).2 j₀)
  have hbij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨hbij, fun Y ↦ ⟨hτ Y, fun hmap ↦ ?_⟩⟩
  have hinj : Function.Injective (Multiset.map τ) := Multiset.map_injective hbij.1
  have hsub : P.edges.image (Multiset.map τ) ⊆ P.edges := by
    intro Z hZ
    rcases mem_image.mp hZ with ⟨W, hW, rfl⟩
    exact hτ W hW
  have hEq : P.edges.image (Multiset.map τ) = P.edges :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hinj])
  rw [← hEq, mem_image] at hmap
  rcases hmap with ⟨W, hW, hWY⟩
  exact hinj hWY ▸ hW

/-- **Separating link profile for minimal patterns**: if `P` is minimal (`1 ≤ r`) and `i₀ ≠ i₁`
in `Fin m`, there exists an `(r - 1)`-multiset `L` such that `i₀ ::ₘ L ∈ P.edges` and
`i₁ ::ₘ L ∉ P.edges`. -/
theorem IsMinimal.exists_link_mem_and_notMem {r m : ℕ} {P : UniformPattern r m}
    (hr : 1 ≤ r) (hP : P.IsMinimal) {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) :
    ∃ L : Multiset (Fin m), L.card = r - 1 ∧ i₀ ::ₘ L ∈ P.edges ∧ i₁ ::ₘ L ∉ P.edges := by
  by_contra hall
  push Not at hall
  let τ : Fin m → Fin m := fun i ↦ if i = i₀ then i₁ else i
  have hstep : ∀ k : ℕ, ∀ Y : Multiset (Fin m),
      Y.card = r → Y.count i₀ = k → Y ∈ P.edges → Y.map τ ∈ P.edges := by
    intro k
    induction k with
    | zero =>
      intro Y _ hcnt hYP
      have hnot : i₀ ∉ Y := Multiset.count_eq_zero.mp hcnt
      have hmap_id : Y.map τ = Y := by
        conv_rhs => rw [← Multiset.map_id' Y]
        refine Multiset.map_congr rfl fun a ha ↦ ?_
        have ha_ne : a ≠ i₀ := fun h ↦ hnot (h ▸ ha)
        simp [τ, ha_ne]
      rwa [hmap_id]
    | succ k ih =>
      intro Y hcard hcnt hYP
      have hi₀ : i₀ ∈ Y := Multiset.count_pos.mp (by omega)
      let L := Y.erase i₀
      have hLcard : L.card = r - 1 := by
        rw [Multiset.card_erase_of_mem hi₀, hcard, Nat.pred_eq_sub_one]
      have hcons : i₀ ::ₘ L = Y := Multiset.cons_erase hi₀
      have hY'mem : i₁ ::ₘ L ∈ P.edges := hall L hLcard (hcons.symm ▸ hYP)
      have hY'card : (i₁ ::ₘ L).card = r := by rw [Multiset.card_cons, hLcard]; omega
      have hY'cnt : (i₁ ::ₘ L).count i₀ = k := by
        rw [Multiset.count_cons_of_ne hne, Multiset.count_erase_self, hcnt, Nat.add_sub_cancel]
      have hrec := ih (i₁ ::ₘ L) hY'card hY'cnt hY'mem
      have hmap_eq : Y.map τ = (i₁ ::ₘ L).map τ := by
        rw [← hcons, Multiset.map_cons, Multiset.map_cons]
        simp [τ]
      rwa [hmap_eq]
  have hτ : ∀ Y ∈ P.edges, Y.map τ ∈ P.edges :=
    fun Y hY ↦ hstep (Y.count i₀) Y (P.edge_card Y hY) rfl hY
  have hbij := (hP.bijective_of_map_mem_edges hτ).1
  have heq : τ i₀ = τ i₁ := by simp [τ]
  exact hne (hbij.1 heq)

end EndomorphismRigidity

/-! ### 2. Simplex Interior Margin and Approximate First-Order Upper Bounds -/

section SimplexStability

/-- **Simplex interior margin for minimal patterns**: for any minimal pattern `P`, there exist
`η₀ > 0` and `α₀ > 0` such that every `x ∈ stdSimplexSet m` with
`P.lagrangian - η₀ ≤ P.lagrangianPoly x` satisfies `α₀ ≤ x i` for every `i : Fin m`. -/
theorem IsMinimal.exists_coord_lower_bound {r m : ℕ} {P : UniformPattern r m} (hP : P.IsMinimal) :
    ∃ η₀ > 0, ∃ α₀ > 0, ∀ x ∈ stdSimplexSet m,
      P.lagrangian - η₀ ≤ P.lagrangianPoly x → ∀ i : Fin m, α₀ ≤ x i := by
  obtain ⟨hm, hlt_del⟩ := isMinimal_iff.mp hP
  have hne_univ : (univ : Finset (Fin m)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let bnd : ℝ := (univ : Finset (Fin m)).sup' hne_univ fun i ↦ (P.deletePart i).lagrangian
  have hbnd_lt : bnd < P.lagrangian := (sup'_lt_iff hne_univ).mpr fun i _ ↦ hlt_del i
  let η₀ : ℝ := (P.lagrangian - bnd) / 2
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; linarith
  let S : Set (Fin m → ℝ) := stdSimplexSet m ∩ {x | P.lagrangian - η₀ ≤ P.lagrangianPoly x}
  have hS_compact : IsCompact S :=
    (isCompact_stdSimplexSet m).inter_right
      (isClosed_le continuous_const P.continuous_lagrangianPoly)
  obtain ⟨xOpt, hxOpt, hOptEq⟩ := P.exists_lagrangianPoly_eq_lagrangian hm
  have hS_ne : S.Nonempty := ⟨xOpt, hxOpt, by
    change P.lagrangian - η₀ ≤ P.lagrangianPoly xOpt
    linarith⟩
  have hpos_on_S : ∀ x ∈ S, ∀ i : Fin m, 0 < x i := by
    intro x hx i
    rcases ((mem_stdSimplexSet_iff.mp hx.1).1 i).eq_or_lt with h0 | hpos
    · exfalso
      have hpoly_le : P.lagrangianPoly x ≤ bnd := by
        rw [← P.lagrangianPoly_deletePart_of_eq_zero h0.symm]
        exact ((P.deletePart i).lagrangianPoly_le_lagrangian hx.1).trans
          (le_sup' (fun j ↦ (P.deletePart j).lagrangian) (mem_univ i))
      have hge : P.lagrangian - η₀ ≤ P.lagrangianPoly x := hx.2
      dsimp only [η₀] at hge
      linarith
    · exact hpos
  choose xmin hxmin_mem hxmin_le using fun i : Fin m ↦
    hS_compact.exists_isMinOn hS_ne (continuous_apply i).continuousOn
  let α₀ : ℝ := (univ : Finset (Fin m)).inf' hne_univ fun i ↦ xmin i i
  have hα₀ : 0 < α₀ := (lt_inf'_iff hne_univ).mpr fun i _ ↦ hpos_on_S (xmin i) (hxmin_mem i) i
  refine ⟨η₀, hη₀, α₀, hα₀, fun x hx hge i ↦ ?_⟩
  exact (inf'_le (fun j ↦ xmin j j) (mem_univ i)).trans (hxmin_le i ⟨hx, hge⟩)

/-- **Approximate first-order KKT upper bound**: for any `P : UniformPattern r m` (`1 ≤ r`,
`0 < m`) and `δ > 0`, there exists `η > 0` such that every `x ∈ stdSimplexSet m` with
`P.lagrangian - η ≤ P.lagrangianPoly x` satisfies `P.partialDeriv j x ≤ P.lagrangian + δ` for all
`j : Fin m`. -/
theorem exists_partialDeriv_le_add_of_lagrangianPoly_ge {r m : ℕ} (P : UniformPattern r m)
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ∈ stdSimplexSet m, P.lagrangian - η ≤ P.lagrangianPoly x →
      ∀ j : Fin m, P.partialDeriv j x ≤ P.lagrangian + δ := by
  let K : Set (Fin m → ℝ) :=
    stdSimplexSet m ∩ ⋃ j : Fin m, {x | P.lagrangian + δ ≤ P.partialDeriv j x}
  have hK_compact : IsCompact K :=
    (isCompact_stdSimplexSet m).inter_right
      (isClosed_iUnion_of_finite fun j ↦ isClosed_le continuous_const (P.continuous_partialDeriv j))
  rcases K.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun x hx _ j ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : x ∈ K := ⟨hx, Set.mem_iUnion.mpr ⟨j, hlt.le⟩⟩
    rw [hemp] at hmem
    exact hmem
  · obtain ⟨x₀, hx₀, hisMax⟩ :=
      hK_compact.exists_isMaxOn hne P.continuous_lagrangianPoly.continuousOn
    have hlt_lag : P.lagrangianPoly x₀ < P.lagrangian := by
      refine lt_of_le_of_ne (P.lagrangianPoly_le_lagrangian hx₀.1) fun hEq ↦ ?_
      rcases Set.mem_iUnion.mp hx₀.2 with ⟨j, hj⟩
      have hle := P.partialDeriv_le_lagrangian_of_lagrangianPoly_eq hr hx₀.1 hEq j
      have hge : P.lagrangian + δ ≤ P.partialDeriv j x₀ := hj
      linarith
    let η : ℝ := (P.lagrangian - P.lagrangianPoly x₀) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    refine ⟨η, hη, fun x hx hge j ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : x ∈ K := ⟨hx, Set.mem_iUnion.mpr ⟨j, hlt.le⟩⟩
    have hle : P.lagrangianPoly x ≤ P.lagrangianPoly x₀ := hisMax hmem
    dsimp only [η] at hge
    linarith

end SimplexStability

/-! ### 3. Bounded-Order Non-Subconstruction Families, Cloning Degrees, and Edit Stability -/

section NonSubconstructionFamily

/-- The finite forbidden family of all `r`-uniform hypergraphs on `Fin s` (`s ≤ M`) that are not
`P`-subconstructions. -/
def nonSubconstructionFamily {r m : ℕ} (P : UniformPattern r m) (M : ℕ) :
    Set (Σ s : ℕ, UniformHypergraph r (Fin s)) :=
  {G | G.1 ≤ M ∧ ¬ P.IsSubconstruction G.2}

/-- Definitional unfolding of `TauCeti.UniformPattern.nonSubconstructionFamily`. -/
lemma nonSubconstructionFamily_def {r m : ℕ} (P : UniformPattern r m) (M : ℕ) :
    P.nonSubconstructionFamily M = {G | G.1 ≤ M ∧ ¬ P.IsSubconstruction G.2} := by rfl

/-- Membership characterization for `P.nonSubconstructionFamily M`. -/
@[simp, grind =] lemma mem_nonSubconstructionFamily_iff {r m M : ℕ} {P : UniformPattern r m}
    {G : Σ s : ℕ, UniformHypergraph r (Fin s)} :
    G ∈ P.nonSubconstructionFamily M ↔ G.1 ≤ M ∧ ¬ P.IsSubconstruction G.2 := Iff.rfl

/-- For every `M : ℕ`, `P.nonSubconstructionFamily M` is finite. -/
theorem finite_nonSubconstructionFamily {r m : ℕ} (P : UniformPattern r m) (M : ℕ) :
    (P.nonSubconstructionFamily M).Finite := by
  let U : Finset (Σ s : ℕ, UniformHypergraph r (Fin s)) :=
    (Finset.range (M + 1)).sigma fun s ↦ UniformHypergraph.freeHypergraphs r ∅ s
  refine U.finite_toSet.subset fun ⟨s, F⟩ hF ↦ ?_
  rcases mem_nonSubconstructionFamily_iff.mp hF with ⟨hs, _⟩
  rw [mem_coe, mem_sigma, mem_range, UniformHypergraph.mem_freeHypergraphs_iff]
  exact ⟨Nat.lt_succ_of_le hs, UniformHypergraph.isFree_iff.mpr fun _ h ↦ False.elim h⟩

/-- Every `P`-blowup is `(P.nonSubconstructionFamily M)`-free. -/
theorem isFree_blowup_nonSubconstructionFamily {r m : ℕ} (P : UniformPattern r m) (M : ℕ)
    (n : ℕ) (c : Fin n → Fin m) :
    (P.blowup c).IsFree (P.nonSubconstructionFamily M) := by
  rw [UniformHypergraph.isFree_iff]
  rintro ⟨s, F⟩ hF hemb
  rcases mem_nonSubconstructionFamily_iff.mp hF with ⟨_, hnot⟩
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine hnot (isSubconstruction_iff.mpr ⟨c ∘ f, fun e he ↦ ?_⟩)
  rw [mem_edges_blowup_iff, ← profile_image hfinj c e, ← mem_edges_blowup_iff]
  exact (UniformHypergraph.isHom_iff.mp hfhom) e he

/-- When `0 < m`, `P.maxEdges n ≤ turanNumber r (P.nonSubconstructionFamily M) n` for all `n`. -/
theorem maxEdges_le_turanNumber_nonSubconstructionFamily {r m : ℕ} (hm : 0 < m)
    (P : UniformPattern r m) (M n : ℕ) :
    P.maxEdges n ≤ UniformHypergraph.turanNumber r (P.nonSubconstructionFamily M) n := by
  obtain ⟨c, hc⟩ := P.exists_card_edges_blowup_eq_maxEdges hm n
  rw [← hc]
  exact UniformHypergraph.card_edges_le_turanNumber
    (P.isFree_blowup_nonSubconstructionFamily M n c)

/-- In any `(P.nonSubconstructionFamily M)`-free hypergraph `H` on `Fin n` (`0 < m`), every vertex
subset `U ⊆ Fin n` of cardinality `#U ≤ M` admits a global coloring `c' : Fin n → Fin m` under
which every hyperedge `e ∈ H.edges` contained in `U` has `profile c' e ∈ P.edges`. -/
theorem exists_color_of_card_le_of_isFree_nonSubconstructionFamily {r m M n : ℕ} (hm : 0 < m)
    {P : UniformPattern r m} {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M)) {U : Finset (Fin n)} (hU : #U ≤ M) :
    ∃ c' : Fin n → Fin m, ∀ e ∈ H.edges, e ⊆ U → profile c' e ∈ P.edges := by
  classical
  let s := #U
  let φ : Fin s ≃ ↥U := (U.equivFinOfCardEq rfl).symm
  let ι : Fin s → Fin n := fun i ↦ (φ i).1
  have hι : Function.Injective ι := Subtype.val_injective.comp φ.injective
  let F : UniformHypergraph r (Fin s) :=
    { edges := (univ : Finset (Fin s)).powersetCard r |>.filter fun a ↦ a.image ι ∈ H.edges
      edge_card := fun _ ha ↦ (mem_powersetCard.mp (mem_filter.mp ha).1).2 }
  have hemb : F.Embeds H :=
    UniformHypergraph.embeds_iff.mpr ⟨ι, UniformHypergraph.isEmbed_iff.mpr
      ⟨hι, UniformHypergraph.isHom_iff.mpr fun _ ha ↦ (mem_filter.mp ha).2⟩⟩
  have hsub : P.IsSubconstruction F := by
    by_contra hnot
    exact UniformHypergraph.isFree_iff.mp hfree ⟨s, F⟩
      (mem_nonSubconstructionFamily_iff.mpr ⟨hU, hnot⟩) hemb
  obtain ⟨c₀, hc₀⟩ := isSubconstruction_iff.mp hsub
  let c' : Fin n → Fin m := fun v ↦ if hv : v ∈ U then c₀ (φ.symm ⟨v, hv⟩) else ⟨0, hm⟩
  refine ⟨c', fun e he heU ↦ ?_⟩
  let a : Finset (Fin s) := (e.subtype (· ∈ U)).map φ.symm.toEmbedding
  have ha_img : a.image ι = e := by
    ext v
    simp only [a, ι, mem_image, Finset.mem_map, mem_subtype, Equiv.coe_toEmbedding, Subtype.exists]
    refine ⟨?_, fun hv ↦ ⟨φ.symm ⟨v, heU hv⟩, ⟨v, heU hv, hv, rfl⟩, by simp⟩⟩
    rintro ⟨i, ⟨w, hwU, hw, rfl⟩, rfl⟩
    simpa using hw
  have ha_card : #a = r := by
    rw [← card_image_of_injective a hι, ha_img]
    exact H.edge_card e he
  have ha_mem : a ∈ F.edges :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ha_card⟩, ha_img ▸ he⟩
  have hprof_a : profile c₀ a ∈ P.edges := mem_edges_blowup_iff.mp (hc₀ ha_mem)
  have hcomp : c' ∘ ι = c₀ := funext fun i ↦ by simp [c', ι]
  rw [← ha_img, profile_image hι c' a, hcomp]
  exact hprof_a

/-- For every `n ≤ M`, any maximum `(P.nonSubconstructionFamily M)`-free `r`-uniform hypergraph on
`Fin n` is a `P`-construction. -/
theorem isConstruction_of_le_of_isFree_nonSubconstructionFamily {r m M n : ℕ}
    {P : UniformPattern r m} {H : UniformHypergraph r (Fin n)} (hn : n ≤ M)
    (hfree : H.IsFree (P.nonSubconstructionFamily M))
    (hcard : #H.edges = UniformHypergraph.turanNumber r (P.nonSubconstructionFamily M) n) :
    P.IsConstruction H := by
  have hsub : P.IsSubconstruction H := by
    by_contra hnot
    have hemb : H.Embeds H :=
      UniformHypergraph.embeds_iff.mpr ⟨id, UniformHypergraph.isEmbed_iff.mpr
        ⟨Function.injective_id, UniformHypergraph.isHom_iff.mpr fun e he ↦ by simpa using he⟩⟩
    exact UniformHypergraph.isFree_iff.mp hfree ⟨n, H⟩
      (mem_nonSubconstructionFamily_iff.mpr ⟨hn, hnot⟩) hemb
  obtain ⟨c, hc⟩ := isSubconstruction_iff.mp hsub
  have hle : #(P.blowup c).edges ≤ #H.edges := by
    rw [hcard]
    exact UniformHypergraph.card_edges_le_turanNumber
      (P.isFree_blowup_nonSubconstructionFamily M n c)
  exact isConstruction_iff.mpr ⟨c, UniformHypergraph.ext (eq_of_subset_of_card_le hc hle)⟩

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter_filter_not s s p), filter_union_filter_not_eq]

/-- **Vertex-cloning degree inequality**: in any maximum `(P.nonSubconstructionFamily M)`-free
`r`-uniform hypergraph `H` on `Fin n` (`2 ≤ r`, `0 < m`), every pair of vertices `u, v : Fin n`
satisfies `H.degree u ≤ H.degree v + n ^ (r - 2)`. -/
theorem degree_le_degree_add_pow_of_isFree_nonSubconstructionFamily {r m M n : ℕ}
    (hr : 2 ≤ r) (hm : 0 < m) {P : UniformPattern r m} {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M))
    (hcard : #H.edges = UniformHypergraph.turanNumber r (P.nonSubconstructionFamily M) n)
    (u v : Fin n) :
    H.degree u ≤ H.degree v + n ^ (r - 2) := by
  classical
  by_cases huv : u = v
  · subst huv; exact Nat.le_add_right _ _
  · let E₀ : Finset (Finset (Fin n)) := H.edges.filter (v ∉ ·)
    let Src : Finset (Finset (Fin n)) := H.edges.filter fun e ↦ u ∈ e ∧ v ∉ e
    let E₁ : Finset (Finset (Fin n)) := Src.image fun e ↦ insert v (e.erase u)
    have hE₁_card_each : ∀ e' ∈ E₁, #e' = r := by
      intro e' he'
      rcases mem_image.mp he' with ⟨e, he, rfl⟩
      rcases mem_filter.mp he with ⟨heH, hue, hve⟩
      have hv_ne : v ∉ e.erase u := fun hv ↦ hve (mem_of_mem_erase hv)
      rw [card_insert_of_notMem hv_ne, card_erase_of_mem hue, H.edge_card e heH]
      omega
    let H' : UniformHypergraph r (Fin n) :=
      { edges := E₀ ∪ E₁
        edge_card := fun e' he' ↦ by
          rcases mem_union.mp he' with h0 | h1
          · exact H.edge_card e' (mem_filter.mp h0).1
          · exact hE₁_card_each e' h1 }
    have hH'free : H'.IsFree (P.nonSubconstructionFamily M) := by
      rw [UniformHypergraph.isFree_iff]
      rintro ⟨s, F⟩ hF hemb
      rcases mem_nonSubconstructionFamily_iff.mp hF with ⟨hsM, hnot⟩
      rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      let U : Finset (Fin n) := insert u ((univ.image f).erase v)
      by_cases hv_img : v ∈ univ.image f
      · have hU_card : #U ≤ M := by
          calc #U ≤ #((univ.image f).erase v) + 1 := card_insert_le _ _
            _ = #(univ.image f) := card_erase_add_one hv_img
            _ = s := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
            _ ≤ M := hsM
        obtain ⟨c₀, hc₀⟩ :=
          exists_color_of_card_le_of_isFree_nonSubconstructionFamily hm hfree hU_card
        let c₁ : Fin n → Fin m := fun w ↦ if w = v then c₀ u else c₀ w
        refine hnot (isSubconstruction_iff.mpr ⟨c₁ ∘ f, fun a ha ↦ ?_⟩)
        rw [mem_edges_blowup_iff, ← profile_image hfinj c₁ a]
        have himg_sub : a.image f ⊆ univ.image f := image_subset_image (subset_univ a)
        have himg_H' : a.image f ∈ E₀ ∪ E₁ := (UniformHypergraph.isHom_iff.mp hfhom) a ha
        rcases mem_union.mp himg_H' with h0 | h1
        · rcases mem_filter.mp h0 with ⟨heH, hv_not⟩
          have hsubU : a.image f ⊆ U := fun x hx ↦
            mem_insert_of_mem (mem_erase.mpr ⟨fun hxv ↦ hv_not (hxv ▸ hx), himg_sub hx⟩)
          have hprof_eq : profile c₁ (a.image f) = profile c₀ (a.image f) := by
            rw [profile_def, profile_def]
            exact Multiset.map_congr rfl fun x hx ↦ by
              have hxv : x ≠ v := fun h ↦ hv_not (h ▸ hx)
              simp [c₁, hxv]
          rw [hprof_eq]
          exact hc₀ _ heH hsubU
        · rcases mem_image.mp h1 with ⟨e, heSrc, hEq⟩
          rcases mem_filter.mp heSrc with ⟨heH, hue, hve⟩
          have heU : e ⊆ U := fun x hx ↦ by
            by_cases hxu : x = u
            · exact hxu ▸ mem_insert_self _ _
            · refine mem_insert_of_mem (mem_erase.mpr ⟨fun hxv ↦ hve (hxv ▸ hx), ?_⟩)
              have hx_er : x ∈ e.erase u := mem_erase.mpr ⟨hxu, hx⟩
              have hx_ins : x ∈ insert v (e.erase u) := mem_insert_of_mem hx_er
              rw [hEq] at hx_ins
              exact himg_sub hx_ins
          have hu_not_er : u ∉ e.erase u := notMem_erase u e
          have hv_not_er : v ∉ e.erase u := fun hv ↦ hve (mem_of_mem_erase hv)
          have hprof_er : profile c₁ (e.erase u) = profile c₀ (e.erase u) := by
            rw [profile_def, profile_def]
            exact Multiset.map_congr rfl fun x hx ↦ by
              have hxv : x ≠ v := fun h ↦ hv_not_er (h ▸ hx)
              simp [c₁, hxv]
          rw [← hEq, profile_insert hv_not_er, hprof_er]
          have hc₁v : c₁ v = c₀ u := by simp [c₁]
          rw [hc₁v, ← profile_insert hu_not_er, insert_erase hue]
          exact hc₀ e heH heU
      · have hembH : F.Embeds H := by
          refine UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
            ⟨hfinj, UniformHypergraph.isHom_iff.mpr fun a ha ↦ ?_⟩⟩
          have himg_H' : a.image f ∈ E₀ ∪ E₁ := (UniformHypergraph.isHom_iff.mp hfhom) a ha
          have hv_not_a : v ∉ a.image f := by
            intro hva
            rcases mem_image.mp hva with ⟨x, _, rfl⟩
            exact hv_img (mem_image_of_mem f (mem_univ x))
          rcases mem_union.mp himg_H' with h0 | h1
          · exact (mem_filter.mp h0).1
          · rcases mem_image.mp h1 with ⟨e, _, hEq⟩
            exact absurd (hEq ▸ mem_insert_self v (e.erase u)) hv_not_a
        exact UniformHypergraph.isFree_iff.mp hfree ⟨s, F⟩
          (mem_nonSubconstructionFamily_iff.mpr ⟨hsM, hnot⟩) hembH
    have hdisj : Disjoint E₀ E₁ := by
      rw [Finset.disjoint_left]
      intro e' he₀ he₁
      rcases mem_image.mp he₁ with ⟨e, _, rfl⟩
      exact (mem_filter.mp he₀).2 (mem_insert_self v (e.erase u))
    have hcard_E₁ : #E₁ = #Src := by
      refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
      rcases mem_filter.mp he₁ with ⟨_, hu₁, hv₁⟩
      rcases mem_filter.mp he₂ with ⟨_, hu₂, hv₂⟩
      have hv_er₁ : v ∉ e₁.erase u := fun h ↦ hv₁ (mem_of_mem_erase h)
      have hv_er₂ : v ∉ e₂.erase u := fun h ↦ hv₂ (mem_of_mem_erase h)
      have her := congrArg (Finset.erase · v) hEq
      rw [erase_insert hv_er₁, erase_insert hv_er₂] at her
      rw [← insert_erase hu₁, ← insert_erase hu₂, her]
    have hH_split : #E₀ + H.degree v = #H.edges := by
      rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, add_comm]
      exact card_filter_add_not H.edges (v ∈ ·)
    have hdeg_u_split : #Src + H.codegree {u, v} = H.degree u := by
      rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def,
        UniformHypergraph.codegree_def]
      have h1 : Src = (H.edges.filter (u ∈ ·)).filter (v ∉ ·) := by
        ext e; simp [Src, and_assoc]
      have h2 : H.edges.filter ({u, v} ⊆ ·) = (H.edges.filter (u ∈ ·)).filter (v ∈ ·) := by
        ext e
        simp only [mem_filter, insert_subset_iff, singleton_subset_iff, and_assoc]
      rw [h1, h2, add_comm]
      exact card_filter_add_not (H.edges.filter (u ∈ ·)) (v ∈ ·)
    have hH'_le : #E₀ + #Src ≤ #H.edges := by
      have h1 : #H'.edges ≤ #H.edges := by
        rw [hcard]
        exact UniformHypergraph.card_edges_le_turanNumber hH'free
      rwa [show #H'.edges = #E₀ + #Src by rw [card_union_of_disjoint hdisj, hcard_E₁]] at h1
    have hcod_le : H.codegree {u, v} ≤ n ^ (r - 2) := by
      calc H.codegree {u, v}
          ≤ (Fintype.card (Fin n) - 2).choose (r - 2) := H.codegree_pair_le_choose hr huv
        _ ≤ (Fintype.card (Fin n) - 2).descFactorial (r - 2) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ ≤ (Fintype.card (Fin n) - 2) ^ (r - 2) := Nat.descFactorial_le_pow _ _
        _ ≤ n ^ (r - 2) := by
            rw [Fintype.card_fin]
            exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
    omega

private lemma isHereditaryClass_isSubconstruction {r m : ℕ} (P : UniformPattern r m) :
    UniformHypergraph.IsHereditaryClass r (fun _ H ↦ P.IsSubconstruction H) := by
  refine UniformHypergraph.isHereditaryClass_iff.mpr
    ⟨fun _ _ _ hiso h₁ ↦ IsSubconstruction.of_isIso h₁ hiso, ?_⟩
  intro k H U hH
  obtain ⟨c, hc⟩ := isSubconstruction_iff.mp hH
  have hsubU : P.IsSubconstruction (H.induceSubtype U) := by
    refine isSubconstruction_iff.mpr ⟨c ∘ Subtype.val, fun e he ↦ ?_⟩
    rw [UniformHypergraph.mem_edges_induceSubtype_iff] at he
    have hblow := mem_edges_blowup_iff.mp (hc he)
    rw [mem_edges_blowup_iff]
    change profile (c ∘ (Function.Embedding.subtype _)) e ∈ P.edges
    rwa [← profile_map (Function.Embedding.subtype _) c e]
  exact UniformHypergraph.inClass_iff.mpr ⟨Fintype.equivFin U, hsubU.mapEquiv _⟩

/-- **Edit-distance blowup stability**: for any `P : UniformPattern r m` (`2 ≤ r`, `0 < m`) and
`ε > 0`, there exists `M_rem ≥ r` such that for every `M ≥ M_rem`, every `n ≥ M_rem`, and every
maximum `(P.nonSubconstructionFamily M)`-free `r`-uniform hypergraph `H` on `Fin n`, some part
assignment `c : Fin n → Fin m` satisfies
`(H.editDist (P.blowup c) : ℝ) ≤ 2 * ε * (n.choose r : ℝ)`. -/
theorem exists_editDist_blowup_le_of_isFree_nonSubconstructionFamily {r m : ℕ}
    (hr : 2 ≤ r) (hm : 0 < m) (P : UniformPattern r m) {ε : ℝ} (hε : 0 < ε) :
    ∃ M_rem : ℕ, r ≤ M_rem ∧ ∀ {M n : ℕ}, M_rem ≤ M → M_rem ≤ n →
      ∀ H : UniformHypergraph r (Fin n),
        H.IsFree (P.nonSubconstructionFamily M) →
        #H.edges = UniformHypergraph.turanNumber r (P.nonSubconstructionFamily M) n →
        ∃ c : Fin n → Fin m,
          (H.editDist (P.blowup c) : ℝ) ≤ 2 * ε * (n.choose r : ℝ) := by
  obtain ⟨δ, hδ, M_rem, hrM, hrem⟩ :=
    UniformHypergraph.induced_hypergraph_removal.{0} hr (isHereditaryClass_isSubconstruction P) hε
  refine ⟨M_rem, hrM, fun {M n} hMM hMn H hfree hcard ↦ ?_⟩
  have hMV : M_rem ≤ Fintype.card (Fin n) := by simpa using hMn
  have hbad0 : H.nonMemberSubsets (fun _ G ↦ P.IsSubconstruction G) M_rem = 0 := by
    rw [UniformHypergraph.nonMemberSubsets_eq_zero]
    intro U hU
    have hUM : #U ≤ M := hU ▸ hMM
    obtain ⟨c', hc'⟩ := exists_color_of_card_le_of_isFree_nonSubconstructionFamily hm hfree hUM
    have hsubU : P.IsSubconstruction (H.induceSubtype U) := by
      refine isSubconstruction_iff.mpr ⟨c' ∘ Subtype.val, fun e he ↦ ?_⟩
      rw [UniformHypergraph.mem_edges_induceSubtype_iff] at he
      rw [mem_edges_blowup_iff]
      change profile (c' ∘ (Function.Embedding.subtype _)) e ∈ P.edges
      rw [← profile_map (Function.Embedding.subtype _) c' e]
      refine hc' _ he fun v hv ↦ ?_
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
      exact x.2
    exact UniformHypergraph.inClass_iff.mpr ⟨Fintype.equivFin U, hsubU.mapEquiv _⟩
  have hbad_le : (H.nonMemberSubsets (fun _ G ↦ P.IsSubconstruction G) M_rem : ℝ) ≤
      δ * ((Fintype.card (Fin n)).choose M_rem : ℝ) := by
    rw [hbad0, Nat.cast_zero]
    positivity
  obtain ⟨H', hIn, hedit⟩ := hrem H hMV hbad_le
  rw [Fintype.card_fin] at hedit
  obtain ⟨φ, hsub_map⟩ := UniformHypergraph.inClass_iff.mp hIn
  have hsub_H' : P.IsSubconstruction H' := by
    have h1 := hsub_map.mapEquiv φ.symm
    rwa [UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm,
      UniformHypergraph.mapEquiv_id] at h1
  obtain ⟨c, hc⟩ := isSubconstruction_iff.mp hsub_H'
  have hsdiff1 : #(H.edges \ (P.blowup c).edges) ≤ H.editDist H' := by
    rw [UniformHypergraph.editDist_def, Finset.symmDiff_def]
    refine card_le_card fun e he ↦ ?_
    rcases mem_sdiff.mp he with ⟨heH, henb⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨heH, fun heH' ↦ henb (hc heH')⟩)
  have hblow_le : #(P.blowup c).edges ≤ #H.edges := by
    rw [hcard]
    exact UniformHypergraph.card_edges_le_turanNumber
      (P.isFree_blowup_nonSubconstructionFamily M n c)
  have hsdiff2 : #((P.blowup c).edges \ H.edges) ≤ #(H.edges \ (P.blowup c).edges) := by
    have h1 : #(P.blowup c).edges =
        #((P.blowup c).edges ∩ H.edges) + #((P.blowup c).edges \ H.edges) :=
      (card_inter_add_card_sdiff _ _).symm
    have h2 : #H.edges =
        #(H.edges ∩ (P.blowup c).edges) + #(H.edges \ (P.blowup c).edges) :=
      (card_inter_add_card_sdiff _ _).symm
    rw [inter_comm] at h1
    omega
  have hedit_blow : H.editDist (P.blowup c) ≤ 2 * H.editDist H' := by
    rw [UniformHypergraph.editDist_def, Finset.symmDiff_def,
      card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  refine ⟨c, ?_⟩
  have hcast : (H.editDist (P.blowup c) : ℝ) ≤ 2 * (H.editDist H' : ℝ) := by
    exact_mod_cast hedit_blow
  linarith

end NonSubconstructionFamily

/-! ### 4. Clean-Template Coloring Rigidity and Product-Tuple Template Existence -/

section LocalBlowupRigidity

/-- **Clean-template coloring rigidity**: in any `(P.nonSubconstructionFamily M)`-free hypergraph
`H` on `Fin n` over a minimal pattern `P` (`1 ≤ r`), if `W : Fin m → Finset (Fin n)` consists of
subsets of size `m * (r - 1) + 1` in each `c`-fiber outside `S₀` (`#S₀ + m * (m * (r - 1) + 1) ≤ M`)
whose `P`-blowup edges inside `⋃ i, W i` and `P`-blowup link edges from `S₀' ⊆ S₀` all lie in
`H.edges`, then there exist a coloring `c' : Fin n → Fin m` of `H[S₀]` and a pattern automorphism
`π : Fin m → Fin m` of `P` with `c' u = π (c u)` for every `u ∈ S₀'`. -/
theorem exists_automorphism_of_clean_template {r m M n : ℕ} (hr : 1 ≤ r)
    {P : UniformPattern r m} (hP : P.IsMinimal) {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M)) (c : Fin n → Fin m)
    {S₀ S₀' : Finset (Fin n)} (hS₀' : S₀' ⊆ S₀)
    (W : Fin m → Finset (Fin n))
    (hW_card : ∀ i : Fin m, #(W i) = m * (r - 1) + 1)
    (hW_part : ∀ (i : Fin m) (w : Fin n), w ∈ W i → w ∉ S₀ ∧ c w = i)
    (hM : #S₀ + m * (m * (r - 1) + 1) ≤ M)
    (hclean_base : ∀ f : Finset (Fin n), f ⊆ univ.biUnion W →
      profile c f ∈ P.edges → f ∈ H.edges)
    (hclean_link : ∀ u ∈ S₀', ∀ f' : Finset (Fin n), f' ⊆ univ.biUnion W →
      c u ::ₘ profile c f' ∈ P.edges → insert u f' ∈ H.edges) :
    ∃ c' : Fin n → Fin m, ∃ π : Fin m → Fin m,
      Function.Bijective π ∧
      (∀ Y : Multiset (Fin m), Y ∈ P.edges ↔ Y.map π ∈ P.edges) ∧
      (∀ e ∈ H.edges, e ⊆ S₀ → profile c' e ∈ P.edges) ∧
      (∀ u ∈ S₀', c' u = π (c u)) := by
  classical
  have hm : 0 < m := (isMinimal_iff.mp hP).1
  let U : Finset (Fin n) := S₀ ∪ univ.biUnion W
  have hU_le : #U ≤ M := by
    calc #U ≤ #S₀ + #(univ.biUnion W) := card_union_le _ _
      _ ≤ #S₀ + ∑ i : Fin m, #(W i) := Nat.add_le_add_left card_biUnion_le _
      _ = #S₀ + m * (m * (r - 1) + 1) := by
          simp_rw [hW_card]
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ M := hM
  obtain ⟨c', hc'⟩ := exists_color_of_card_le_of_isFree_nonSubconstructionFamily hm hfree hU_le
  have hpig : ∀ i : Fin m, ∃ j : Fin m, r ≤ #((W i).filter (c' · = j)) := fun i ↦ by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ j : Fin m, #((W i).filter (c' · = j)) = #(W i) := by
      have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin m)) : Set (Fin m))
          (fun j : Fin m ↦ (W i).filter (c' · = j)) :=
        fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [← card_biUnion hdisj]
      congr 1; ext w; simp
    have hsum_le : ∑ j : Fin m, #((W i).filter (c' · = j)) ≤ m * (r - 1) := by
      calc ∑ j : Fin m, #((W i).filter (c' · = j))
          ≤ ∑ _j : Fin m, (r - 1) := sum_le_sum fun j _ ↦ by have := hall j; omega
        _ = m * (r - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hcard_i := hW_card i
    omega
  choose π hπ using hpig
  choose W' hW'_sub hW'_card using fun i : Fin m ↦ exists_subset_card_eq (hπ i)
  have hexists_sub : ∀ Z : Multiset (Fin m), Z.card ≤ r →
      ∃ f : Finset (Fin n), f ⊆ univ.biUnion W ∧
        profile c f = Z ∧ profile c' f = Z.map π := by
    intro Z hZ
    have hcnt_le : ∀ i : Fin m, Z.count i ≤ #(W' i) := fun i ↦ by
      rw [hW'_card i]
      exact (Multiset.count_le_card i Z).trans hZ
    choose A hA_sub hA_card using fun i : Fin m ↦ exists_subset_card_eq (hcnt_le i)
    let f : Finset (Fin n) := univ.biUnion A
    have hf_sub : f ⊆ univ.biUnion W := fun x hx ↦ by
      rcases mem_biUnion.mp hx with ⟨i, _, hxi⟩
      exact mem_biUnion.mpr ⟨i, mem_univ i, (filter_subset _ _ (hW'_sub i (hA_sub i hxi)))⟩
    have hf_filt : ∀ i : Fin m, f.filter (c · = i) = A i := fun i ↦ by
      ext x
      simp only [f, mem_filter, mem_biUnion, mem_univ, true_and]
      refine ⟨?_, fun hxi ↦ ⟨⟨i, hxi⟩,
        (hW_part i x (filter_subset _ _ (hW'_sub i (hA_sub i hxi)))).2⟩⟩
      rintro ⟨⟨j, hxj⟩, hcx⟩
      have hcj : c x = j := (hW_part j x (filter_subset _ _ (hW'_sub j (hA_sub j hxj)))).2
      rwa [hcj.symm.trans hcx] at hxj
    have hprof_c : profile c f = Z := by
      ext i
      rw [count_profile_eq_card_filter, hf_filt i, hA_card i]
    have hprof_c' : profile c' f = Z.map π := by
      rw [← hprof_c, profile_def, profile_def, Multiset.map_map]
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      have hx_mem : x ∈ f := hx
      rcases mem_biUnion.mp hx_mem with ⟨i, _, hxi⟩
      have hw' : x ∈ (W i).filter (c' · = π i) := hW'_sub i (hA_sub i hxi)
      have hci : c x = i := (hW_part i x (mem_filter.mp hw').1).2
      have hc'i : c' x = π i := (mem_filter.mp hw').2
      simp [hci, hc'i]
    exact ⟨f, hf_sub, hprof_c, hprof_c'⟩
  have hπ_map : ∀ Y ∈ P.edges, Y.map π ∈ P.edges := fun Y hY ↦ by
    obtain ⟨f, hfW, hfc, hfc'⟩ := hexists_sub Y (P.edge_card Y hY).le
    have hfH : f ∈ H.edges := hclean_base f hfW (hfc ▸ hY)
    have hfU : f ⊆ U := hfW.trans subset_union_right
    rw [← hfc']
    exact hc' f hfH hfU
  obtain ⟨hπ_bij, hπ_iff⟩ := hP.bijective_of_map_mem_edges hπ_map
  refine ⟨c', π, hπ_bij, hπ_iff,
    fun e he heS₀ ↦ hc' e he (heS₀.trans subset_union_left),
    fun u hu ↦ ?_⟩
  obtain ⟨i₁, hi₁⟩ := hπ_bij.2 (c' u)
  by_cases hne : c u = i₁
  · rw [hne, hi₁]
  · exfalso
    obtain ⟨L, hLcard, hLmem, hLnot⟩ := hP.exists_link_mem_and_notMem hr hne
    obtain ⟨f', hf'W, hf'c, hf'c'⟩ := hexists_sub L (hLcard ▸ Nat.sub_le r 1)
    have hu_not : u ∉ f' := fun huf' ↦ by
      rcases mem_biUnion.mp (hf'W huf') with ⟨i, _, hui⟩
      exact (hW_part i u hui).1 (hS₀' hu)
    have hinsH : insert u f' ∈ H.edges :=
      hclean_link u hu f' hf'W (hf'c ▸ hLmem)
    have hinsU : insert u f' ⊆ U :=
      insert_subset (mem_union_left _ (hS₀' hu)) (hf'W.trans subset_union_right)
    have hprof_ins : profile c' (insert u f') ∈ P.edges := hc' _ hinsH hinsU
    rw [profile_insert hu_not, ← hi₁, hf'c', ← Multiset.map_cons, ← hπ_iff] at hprof_ins
    exact hLnot hprof_ins

private lemma pow_mul_card_piFinset_pinned_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {S : ι → Finset α} {L : ℕ} (hS : ∀ z : ι, L ≤ #(S z))
    (Z : Finset ι) (val : ι → α) :
    L ^ (#Z) * #((Fintype.piFinset S).filter fun w ↦ ∀ z ∈ Z, w z = val z) ≤
      #(Fintype.piFinset S) := by
  let Ω := Fintype.piFinset S
  let R := Fintype.piFinset fun z : ↥(univ \ Z) ↦ S z.1
  let Φ : (ι → α) → (↥(univ \ Z) → α) := fun w z ↦ w z.1
  have hmap_sub : (Ω.filter fun w ↦ ∀ z ∈ Z, w z = val z).image Φ ⊆ R := by
    intro g hg
    rcases mem_image.mp hg with ⟨w, hw, rfl⟩
    exact Fintype.mem_piFinset.mpr fun z ↦ Fintype.mem_piFinset.mp (mem_filter.mp hw).1 z.1
  have hinj : Set.InjOn Φ ((Ω.filter fun w ↦ ∀ z ∈ Z, w z = val z) : Set (ι → α)) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    funext z
    by_cases hz : z ∈ Z
    · exact ((mem_filter.mp hw₁).2 z hz).trans ((mem_filter.mp hw₂).2 z hz).symm
    · exact congrFun hEq ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz⟩⟩
  have hR_card : #R = ∏ z ∈ univ \ Z, #(S z) := by
    rw [Fintype.card_piFinset, prod_coe_sort (univ \ Z) (fun z ↦ #(S z))]
  have hfilt_le : #(Ω.filter fun w ↦ ∀ z ∈ Z, w z = val z) ≤ ∏ z ∈ univ \ Z, #(S z) := by
    rw [← card_image_of_injOn hinj, ← hR_card]
    exact card_le_card hmap_sub
  have hL_pow : L ^ (#Z) ≤ ∏ z ∈ Z, #(S z) := by
    calc L ^ (#Z) = ∏ _z ∈ Z, L := by rw [prod_const]
      _ ≤ ∏ z ∈ Z, #(S z) := Finset.prod_le_prod fun z _ ↦ hS z
  have hΩ_split : (∏ z ∈ Z, #(S z)) * (∏ z ∈ univ \ Z, #(S z)) = #Ω := by
    rw [Fintype.card_piFinset, mul_comm, prod_sdiff (subset_univ Z)]
  rw [← hΩ_split]
  exact Nat.mul_le_mul hL_pow hfilt_le

private lemma mul_card_piFinset_eq_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {S : ι → Finset α} {L : ℕ} (hS : ∀ z : ι, L ≤ #(S z)) {z₁ z₂ : ι} (hne : z₁ ≠ z₂) :
    L * #((Fintype.piFinset S).filter fun w ↦ w z₁ = w z₂) ≤ #(Fintype.piFinset S) := by
  let Ω := Fintype.piFinset S
  let R := Fintype.piFinset fun z : ↥(univ.erase z₁) ↦ S z.1
  let Φ : (ι → α) → (↥(univ.erase z₁) → α) := fun w z ↦ w z.1
  have hmap_sub : (Ω.filter fun w ↦ w z₁ = w z₂).image Φ ⊆ R := by
    intro g hg
    rcases mem_image.mp hg with ⟨w, hw, rfl⟩
    exact Fintype.mem_piFinset.mpr fun z ↦ Fintype.mem_piFinset.mp (mem_filter.mp hw).1 z.1
  have hinj : Set.InjOn Φ ((Ω.filter fun w ↦ w z₁ = w z₂) : Set (ι → α)) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hz₂ : z₂ ∈ univ.erase z₁ := mem_erase.mpr ⟨hne.symm, mem_univ z₂⟩
    have hw₂_eq : w₁ z₂ = w₂ z₂ := congrFun hEq ⟨z₂, hz₂⟩
    funext z
    by_cases hz : z = z₁
    · subst hz
      exact ((mem_filter.mp hw₁).2.trans hw₂_eq).trans (mem_filter.mp hw₂).2.symm
    · exact congrFun hEq ⟨z, mem_erase.mpr ⟨hz, mem_univ z⟩⟩
  have hR_card : #R = ∏ z ∈ univ.erase z₁, #(S z) := by
    rw [Fintype.card_piFinset, prod_coe_sort (univ.erase z₁) (fun z ↦ #(S z))]
  have hfilt_le : #(Ω.filter fun w ↦ w z₁ = w z₂) ≤ ∏ z ∈ univ.erase z₁, #(S z) := by
    rw [← card_image_of_injOn hinj, ← hR_card]
    exact card_le_card hmap_sub
  have hΩ_split : #(S z₁) * (∏ z ∈ univ.erase z₁, #(S z)) = #Ω := by
    rw [Fintype.card_piFinset, mul_prod_erase univ (fun z ↦ #(S z)) (mem_univ z₁)]
  rw [← hΩ_split]
  exact Nat.mul_le_mul (hS z₁) hfilt_le

private def CleanBaseTuple {r m n B : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) (w : Fin m × Fin B → Fin n) : Prop :=
  ∀ f : Finset (Fin n), f ⊆ univ.image w → profile c f ∈ P.edges → f ∈ H.edges

private def CleanLinkTuple {r m n B : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) (S₀' : Finset (Fin n))
    (w : Fin m × Fin B → Fin n) : Prop :=
  ∀ u ∈ S₀', ∀ f' : Finset (Fin n), f' ⊆ univ.image w →
    c u ::ₘ profile c f' ∈ P.edges → insert u f' ∈ H.edges

/-- **Product-tuple clean-template existence**: given fiber subsets `(univ.filter (c · = i)) \ S₀`
each of size at least `L ≥ 1` (`0 < m`) and `S₀' ⊆ S₀`, if `3 * (m * B) ^ 2 < L`,
`3 * (m * B) ^ r * #((P.blowup c).edges \ H.edges) ≤ L ^ r`, and
`3 * (m * B) ^ (r - 1) * ∑ u ∈ S₀', #(((P.blowup c).edges \ H.edges).filter (u ∈ ·)) ≤ L ^ (r - 1)`
(where `B = m * (r - 1) + 1`), then a clean block family `W : Fin m → Finset (Fin n)` exists. -/
theorem exists_clean_template_of_bounds {r m n L : ℕ} (hm : 0 < m) (hL : 1 ≤ L)
    (P : UniformPattern r m) (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m)
    {S₀ S₀' : Finset (Fin n)} (hS₀' : S₀' ⊆ S₀)
    (hpart_ge : ∀ i : Fin m, L ≤ #((univ.filter (c · = i)) \ S₀))
    (hbound_coll : 3 * (m * (m * (r - 1) + 1)) ^ 2 < L)
    (hbound_base : 3 * (m * (m * (r - 1) + 1)) ^ r *
      #((P.blowup c).edges \ H.edges) ≤ L ^ r)
    (hbound_link : 3 * (m * (m * (r - 1) + 1)) ^ (r - 1) *
      (∑ u ∈ S₀', #(((P.blowup c).edges \ H.edges).filter (u ∈ ·))) ≤ L ^ (r - 1)) :
    ∃ W : Fin m → Finset (Fin n),
      (∀ i : Fin m, #(W i) = m * (r - 1) + 1) ∧
      (∀ (i : Fin m) (w : Fin n), w ∈ W i → w ∉ S₀ ∧ c w = i) ∧
      (∀ f : Finset (Fin n), f ⊆ univ.biUnion W →
        profile c f ∈ P.edges → f ∈ H.edges) ∧
      (∀ u ∈ S₀', ∀ f' : Finset (Fin n), f' ⊆ univ.biUnion W →
        c u ::ₘ profile c f' ∈ P.edges → insert u f' ∈ H.edges) := by
  classical
  let B := m * (r - 1) + 1
  let V' : Fin m → Finset (Fin n) := fun i ↦ (univ.filter (c · = i)) \ S₀
  let Ω : Finset ((Fin m × Fin B) → Fin n) := Fintype.piFinset fun z : Fin m × Fin B ↦ V' z.1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
    (hL.trans ((hpart_ge ⟨0, hm⟩).trans ((card_le_univ _).trans_eq (Fintype.card_fin n))))
  have hΩ_pos : 0 < #Ω := by
    rw [Fintype.card_piFinset]
    exact prod_pos fun z _ ↦ lt_of_lt_of_le Nat.zero_lt_one (hL.trans (hpart_ge z.1))
  have hIdx_card : Fintype.card (Fin m × Fin B) = m * B := by simp [B]
  let BadA := Ω.filter fun w ↦ ¬ Function.Injective w
  have hBadA_bound : 3 * #BadA < #Ω := by
    let P_neq := ((univ : Finset (Fin m × Fin B)) ×ˢ (univ : Finset (Fin m × Fin B))).filter
      fun p ↦ p.1 ≠ p.2
    have hsub : BadA ⊆ P_neq.biUnion (fun p ↦ Ω.filter fun w ↦ w p.1 = w p.2) := by
      intro w hw
      rcases mem_filter.mp hw with ⟨hwΩ, hninj⟩
      unfold Function.Injective at hninj
      push Not at hninj
      rcases hninj with ⟨z₁, z₂, hwEq, hne⟩
      exact mem_biUnion.mpr ⟨(z₁, z₂),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩,
        mem_filter.mpr ⟨hwΩ, hwEq⟩⟩
    have hP_card : #P_neq ≤ (m * B) ^ 2 := by
      calc #P_neq ≤ #(univ ×ˢ univ : Finset ((Fin m × Fin B) × (Fin m × Fin B))) :=
            card_filter_le _ _
        _ = (m * B) ^ 2 := by rw [card_product, card_univ, hIdx_card, sq]
    have hL_BadA : L * #BadA ≤ (m * B) ^ 2 * #Ω := by
      calc L * #BadA
          ≤ L * ∑ p ∈ P_neq, #(Ω.filter fun w ↦ w p.1 = w p.2) :=
            Nat.mul_le_mul_left L ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ p ∈ P_neq, L * #(Ω.filter fun w ↦ w p.1 = w p.2) := mul_sum _ _ _
        _ ≤ ∑ _p ∈ P_neq, #Ω := sum_le_sum fun p hp ↦
            mul_card_piFinset_eq_le (fun z : Fin m × Fin B ↦ hpart_ge z.1) (mem_filter.mp hp).2
        _ = #P_neq * #Ω := by rw [sum_const, smul_eq_mul]
        _ ≤ (m * B) ^ 2 * #Ω := Nat.mul_le_mul_right _ hP_card
    have h3 : 3 * (L * #BadA) < L * #Ω := by
      calc 3 * (L * #BadA) ≤ 3 * ((m * B) ^ 2 * #Ω) := Nat.mul_le_mul_left 3 hL_BadA
        _ = (3 * (m * B) ^ 2) * #Ω := by ring
        _ < L * #Ω := Nat.mul_lt_mul_of_pos_right hbound_coll hΩ_pos
    exact lt_of_mul_lt_mul_left (by simpa [mul_left_comm] using h3) (Nat.zero_le L)
  let Miss := (P.blowup c).edges \ H.edges
  let BadB := (Ω \ BadA).filter fun w ↦ ¬ CleanBaseTuple P H c w
  have hBadB_bound : 3 * #BadB ≤ #Ω := by
    let InjR : Finset (Fin r → Fin m × Fin B) := univ.filter Function.Injective
    have hInjR_le : #InjR ≤ (m * B) ^ r := by
      calc #InjR ≤ #(univ : Finset (Fin r → Fin m × Fin B)) := card_filter_le _ _
        _ = (m * B) ^ r := by rw [card_univ, Fintype.card_fun, hIdx_card, Fintype.card_fin]
    let qf : ∀ f : ↥Miss, Fin r ≃ ↥f.1 := fun f ↦
      (f.1.equivFinOfCardEq ((P.blowup c).edge_card f.1 (mem_sdiff.mp f.2).1)).symm
    let valB : ↥Miss → (Fin r → Fin m × Fin B) → (Fin m × Fin B) → Fin n := fun f p z ↦
      if h : ∃ t : Fin r, p t = z then (qf f h.choose).1 else ⟨0, hn_pos⟩
    have hsubB : BadB ⊆ Miss.attach.biUnion fun f ↦
        InjR.biUnion fun p ↦ Ω.filter (fun w ↦ ∀ z ∈ univ.image p, w z = valB f p z) := by
      intro w hw
      rcases mem_filter.mp hw with ⟨hw_sdiff, hnall⟩
      rcases mem_sdiff.mp hw_sdiff with ⟨hwΩ, _⟩
      unfold CleanBaseTuple at hnall
      push Not at hnall
      rcases hnall with ⟨f, hf_sub, hf_prof, hf_nH⟩
      have hf_miss : f ∈ Miss := mem_sdiff.mpr ⟨mem_edges_blowup_iff.mpr hf_prof, hf_nH⟩
      have hex_p : ∀ t : Fin r, ∃ z : Fin m × Fin B, w z = (qf ⟨f, hf_miss⟩ t).1 := fun t ↦ by
        rcases mem_image.mp (hf_sub (qf ⟨f, hf_miss⟩ t).2) with ⟨z, _, hz⟩
        exact ⟨z, hz⟩
      choose p hp using hex_p
      have hpinj : Function.Injective p := fun t₁ t₂ hEq ↦
        (qf ⟨f, hf_miss⟩).injective (Subtype.ext (by rw [← hp t₁, ← hp t₂, hEq]))
      refine mem_biUnion.mpr ⟨⟨f, hf_miss⟩, mem_attach _ _,
        mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hpinj⟩,
          mem_filter.mpr ⟨hwΩ, fun z hz ↦ ?_⟩⟩⟩
      rcases mem_image.mp hz with ⟨t, _, rfl⟩
      have hex_t : ∃ t' : Fin r, p t' = p t := ⟨t, rfl⟩
      simp only [valB, hex_t, ↓reduceDIte, hpinj hex_t.choose_spec, hp t]
    have hLr_BadB : L ^ r * #BadB ≤ #Miss * (m * B) ^ r * #Ω := by
      calc L ^ r * #BadB
          ≤ L ^ r * ∑ f ∈ Miss.attach, ∑ p ∈ InjR,
              #(Ω.filter fun w ↦ ∀ z ∈ univ.image p, w z = valB f p z) := by
            refine Nat.mul_le_mul_left _ ((card_le_card hsubB).trans (card_biUnion_le.trans ?_))
            exact sum_le_sum fun _ _ ↦ card_biUnion_le
        _ = ∑ f ∈ Miss.attach, ∑ p ∈ InjR,
              L ^ r * #(Ω.filter fun w ↦ ∀ z ∈ univ.image p, w z = valB f p z) := by
            simp_rw [mul_sum]
        _ ≤ ∑ _f ∈ Miss.attach, ∑ _p ∈ InjR, #Ω := by
            refine sum_le_sum fun f _ ↦ sum_le_sum fun p hp ↦ ?_
            have hcard_p : #(univ.image p) = r := by
              rw [card_image_of_injective _ (mem_filter.mp hp).2, card_univ, Fintype.card_fin]
            have hpin_p := pow_mul_card_piFinset_pinned_le
              (fun z : Fin m × Fin B ↦ hpart_ge z.1) (univ.image p) (valB f p)
            rwa [hcard_p] at hpin_p
        _ = #Miss * #InjR * #Ω := by simp only [sum_const, card_attach, smul_eq_mul, mul_assoc]
        _ ≤ #Miss * (m * B) ^ r * #Ω := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hInjR_le)
    have h3 : L ^ r * (3 * #BadB) ≤ L ^ r * #Ω := by
      calc L ^ r * (3 * #BadB) = 3 * (L ^ r * #BadB) := by ring
        _ ≤ 3 * (#Miss * (m * B) ^ r * #Ω) := Nat.mul_le_mul_left 3 hLr_BadB
        _ = (3 * (m * B) ^ r * #Miss) * #Ω := by ring
        _ ≤ L ^ r * #Ω := Nat.mul_le_mul_right _ hbound_base
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hL)
  let BadC := (Ω \ BadA).filter fun w ↦ ¬ CleanLinkTuple P H c S₀' w
  have hBadC_bound : 3 * #BadC ≤ #Ω := by
    let InjRm : Finset (Fin (r - 1) → Fin m × Fin B) := univ.filter Function.Injective
    have hInjRm_le : #InjRm ≤ (m * B) ^ (r - 1) := by
      calc #InjRm ≤ #(univ : Finset (Fin (r - 1) → Fin m × Fin B)) := card_filter_le _ _
        _ = (m * B) ^ (r - 1) := by rw [card_univ, Fintype.card_fun, hIdx_card, Fintype.card_fin]
    have hcard_er : ∀ (u : Fin n) (e : ↥(Miss.filter (u ∈ ·))), #(e.1.erase u) = r - 1 := by
      intro u e
      rcases mem_filter.mp e.2 with ⟨heM, hue⟩
      rw [card_erase_of_mem hue, (P.blowup c).edge_card e.1 (mem_sdiff.mp heM).1]
    let qe : ∀ (u : Fin n) (e : ↥(Miss.filter (u ∈ ·))), Fin (r - 1) ≃ ↥(e.1.erase u) :=
      fun u e ↦ ((e.1.erase u).equivFinOfCardEq (hcard_er u e)).symm
    let valC : ∀ (u : Fin n), ↥(Miss.filter (u ∈ ·)) →
        (Fin (r - 1) → Fin m × Fin B) → (Fin m × Fin B) → Fin n := fun u e p z ↦
      if h : ∃ t : Fin (r - 1), p t = z then (qe u e h.choose).1 else ⟨0, hn_pos⟩
    have hsubC : BadC ⊆ S₀'.biUnion fun u ↦ (Miss.filter (u ∈ ·)).attach.biUnion fun e ↦
        InjRm.biUnion fun p ↦ Ω.filter (fun w ↦ ∀ z ∈ univ.image p, w z = valC u e p z) := by
      intro w hw
      rcases mem_filter.mp hw with ⟨hw_sdiff, hnall⟩
      rcases mem_sdiff.mp hw_sdiff with ⟨hwΩ, _⟩
      unfold CleanLinkTuple at hnall
      push Not at hnall
      rcases hnall with ⟨u, huS, f', hf'_sub, hf'_prof, hins_nH⟩
      have hu_not_f' : u ∉ f' := fun huf' ↦ by
        rcases mem_image.mp (hf'_sub huf') with ⟨z, _, hzw⟩
        have hwV : w z ∈ V' z.1 := Fintype.mem_piFinset.mp hwΩ z
        exact (mem_sdiff.mp hwV).2 (hzw ▸ hS₀' huS)
      let e := insert u f'
      have he_miss : e ∈ Miss.filter (u ∈ ·) :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edges_blowup_iff.mpr (by
          rwa [profile_insert hu_not_f']), hins_nH⟩, mem_insert_self u f'⟩
      have her_eq : e.erase u = f' := erase_insert hu_not_f'
      have hex_p : ∀ t : Fin (r - 1), ∃ z : Fin m × Fin B, w z = (qe u ⟨e, he_miss⟩ t).1 :=
        fun t ↦ by
          have hmem_f' : (qe u ⟨e, he_miss⟩ t).1 ∈ f' := her_eq ▸ (qe u ⟨e, he_miss⟩ t).2
          rcases mem_image.mp (hf'_sub hmem_f') with ⟨z, _, hz⟩
          exact ⟨z, hz⟩
      choose p hp using hex_p
      have hpinj : Function.Injective p := fun t₁ t₂ hEq ↦
        (qe u ⟨e, he_miss⟩).injective (Subtype.ext (by rw [← hp t₁, ← hp t₂, hEq]))
      refine mem_biUnion.mpr ⟨u, huS, mem_biUnion.mpr ⟨⟨e, he_miss⟩, mem_attach _ _,
        mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hpinj⟩,
          mem_filter.mpr ⟨hwΩ, fun z hz ↦ ?_⟩⟩⟩⟩
      rcases mem_image.mp hz with ⟨t, _, rfl⟩
      have hex_t : ∃ t' : Fin (r - 1), p t' = p t := ⟨t, rfl⟩
      simp only [valC, hex_t, ↓reduceDIte, hpinj hex_t.choose_spec, hp t]
    have hLrm_BadC : L ^ (r - 1) * #BadC ≤
        (∑ u ∈ S₀', #(Miss.filter (u ∈ ·))) * (m * B) ^ (r - 1) * #Ω := by
      calc L ^ (r - 1) * #BadC
          ≤ L ^ (r - 1) * ∑ u ∈ S₀', ∑ e ∈ (Miss.filter (u ∈ ·)).attach, ∑ p ∈ InjRm,
              #(Ω.filter fun w ↦ ∀ z ∈ univ.image p, w z = valC u e p z) := by
            refine Nat.mul_le_mul_left _ ((card_le_card hsubC).trans (card_biUnion_le.trans ?_))
            refine sum_le_sum fun _ _ ↦ card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le)
        _ = ∑ u ∈ S₀', ∑ e ∈ (Miss.filter (u ∈ ·)).attach, ∑ p ∈ InjRm,
              L ^ (r - 1) * #(Ω.filter fun w ↦ ∀ z ∈ univ.image p, w z = valC u e p z) := by
            simp_rw [mul_sum]
        _ ≤ ∑ _u ∈ S₀', ∑ _e ∈ (Miss.filter (_u ∈ ·)).attach, ∑ _p ∈ InjRm, #Ω := by
            refine sum_le_sum fun u _ ↦ sum_le_sum fun e _ ↦ sum_le_sum fun p hp ↦ ?_
            have hcard_p : #(univ.image p) = r - 1 := by
              rw [card_image_of_injective _ (mem_filter.mp hp).2, card_univ, Fintype.card_fin]
            have hpin_p := pow_mul_card_piFinset_pinned_le
              (fun z : Fin m × Fin B ↦ hpart_ge z.1) (univ.image p) (valC u e p)
            rwa [hcard_p] at hpin_p
        _ = (∑ u ∈ S₀', #(Miss.filter (u ∈ ·))) * #InjRm * #Ω := by
            simp only [sum_const, card_attach, smul_eq_mul]
            simp_rw [← mul_assoc, ← sum_mul]
        _ ≤ (∑ u ∈ S₀', #(Miss.filter (u ∈ ·))) * (m * B) ^ (r - 1) * #Ω :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hInjRm_le)
    have h3 : L ^ (r - 1) * (3 * #BadC) ≤ L ^ (r - 1) * #Ω := by
      calc L ^ (r - 1) * (3 * #BadC) = 3 * (L ^ (r - 1) * #BadC) := by ring
        _ ≤ 3 * ((∑ u ∈ S₀', #(Miss.filter (u ∈ ·))) * (m * B) ^ (r - 1) * #Ω) :=
            Nat.mul_le_mul_left 3 hLrm_BadC
        _ = (3 * (m * B) ^ (r - 1) * (∑ u ∈ S₀', #(Miss.filter (u ∈ ·)))) * #Ω := by ring
        _ ≤ L ^ (r - 1) * #Ω := Nat.mul_le_mul_right _ hbound_link
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hL)
  have hcard_union_lt : #(BadA ∪ BadB ∪ BadC) < #Ω := by
    have hu1 : #(BadA ∪ BadB ∪ BadC) ≤ #BadA + #BadB + #BadC :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    omega
  have hgood_ne : (Ω \ (BadA ∪ BadB ∪ BadC)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact not_le_of_gt hcard_union_lt (card_le_card (sdiff_eq_empty_iff_subset.mp hemp))
  obtain ⟨w, hw⟩ := hgood_ne
  rcases mem_sdiff.mp hw with ⟨hwΩ, hw_not⟩
  simp only [mem_union, not_or] at hw_not
  rcases hw_not with ⟨⟨hnA, hnB⟩, hnC⟩
  have hwinj : Function.Injective w := by
    have hnA' := hnA; rw [mem_filter] at hnA'; push Not at hnA'; exact hnA' hwΩ
  have hgoodB : CleanBaseTuple P H c w := by
    rw [mem_filter] at hnB; push Not at hnB; exact hnB (mem_sdiff.mpr ⟨hwΩ, hnA⟩)
  have hgoodC : CleanLinkTuple P H c S₀' w := by
    rw [mem_filter] at hnC; push Not at hnC; exact hnC (mem_sdiff.mpr ⟨hwΩ, hnA⟩)
  let W : Fin m → Finset (Fin n) := fun i ↦ univ.image (fun b : Fin B ↦ w (i, b))
  have hbiU_eq : univ.biUnion W = univ.image w := by
    ext x
    simp only [W, mem_biUnion, mem_image, mem_univ, true_and, Prod.exists]
  refine ⟨W, fun i ↦ ?_, fun i x hx ↦ ?_, ?_, ?_⟩
  · have hinj_i : Function.Injective (fun b : Fin B ↦ w (i, b)) :=
      fun b₁ b₂ hEq ↦ (Prod.mk.inj (hwinj hEq)).2
    rw [card_image_of_injective _ hinj_i, card_univ, Fintype.card_fin]
  · rcases mem_image.mp hx with ⟨b, _, rfl⟩
    have hmem : w (i, b) ∈ V' i := Fintype.mem_piFinset.mp hwΩ (i, b)
    rcases mem_sdiff.mp hmem with ⟨hfilt, hnS⟩
    exact ⟨hnS, (mem_filter.mp hfilt).2⟩
  · rw [hbiU_eq]; exact hgoodB
  · rw [hbiU_eq]; exact hgoodC

/-- The **local edit defect** of a vertex `v : Fin n` between `H` and `P.blowup c`: the number of
symmetric-difference hyperedges `e ∈ H.edges ∆ (P.blowup c).edges` incident to `v`. -/
def localDefect {r m n : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) (v : Fin n) : ℕ :=
  #((H.edges ∆ (P.blowup c).edges).filter (v ∈ ·))

/-- Definitional unfolding of `TauCeti.UniformPattern.localDefect`. -/
lemma localDefect_def {r m n : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) (v : Fin n) :
    P.localDefect H c v = #((H.edges ∆ (P.blowup c).edges).filter (v ∈ ·)) := by rfl

/-- Summing `P.localDefect H c v` over all `v : Fin n` equals `r * H.editDist (P.blowup c)`. -/
theorem sum_localDefect_eq_mul_editDist {r m n : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) :
    ∑ v : Fin n, P.localDefect H c v = r * H.editDist (P.blowup c) := by
  have h1 : ∀ v : Fin n,
      P.localDefect H c v = ∑ e ∈ H.edges ∆ (P.blowup c).edges, if v ∈ e then 1 else 0 :=
    fun v ↦ by rw [localDefect_def, card_eq_sum_ones, sum_filter]
  simp_rw [h1]
  rw [sum_comm]
  have hcard : ∀ e ∈ H.edges ∆ (P.blowup c).edges,
      (∑ v : Fin n, if v ∈ e then 1 else 0) = r := fun e he ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]
    rcases mem_symmDiff.mp he with hH | hB
    · exact H.edge_card e hH.1
    · exact (P.blowup c).edge_card e hB.1
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm, UniformHypergraph.editDist_def]

/-- **Single-vertex recoloring defect inequality**: if recoloring `v₀` to `j₀` does not decrease
`H.editDist (P.blowup c)`, then `P.localDefect H c v₀ + H.degree v₀` is bounded by twice the stray
edges at `v₀` under `Function.update c v₀ j₀` plus `(P.blowup (Function.update c v₀ j₀)).degree v₀`.
-/
theorem localDefect_add_degree_le_of_editDist_le {r m n : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) (v₀ : Fin n) (j₀ : Fin m)
    (hedit : H.editDist (P.blowup c) ≤ H.editDist (P.blowup (Function.update c v₀ j₀))) :
    P.localDefect H c v₀ + H.degree v₀ ≤
      2 * #((H.edges \ (P.blowup (Function.update c v₀ j₀)).edges).filter (v₀ ∈ ·)) +
        (P.blowup (Function.update c v₀ j₀)).degree v₀ := by
  set c₁ := Function.update c v₀ j₀
  have hnot_eq : (H.edges ∆ (P.blowup c₁).edges).filter (v₀ ∉ ·) =
      (H.edges ∆ (P.blowup c).edges).filter (v₀ ∉ ·) := by
    ext e
    simp only [mem_filter, mem_symmDiff, mem_edges_blowup_iff]
    refine and_congr_left fun hv₀ ↦ ?_
    have hprof : profile c₁ e = profile c e := by
      rw [profile_def, profile_def]
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      have hne : x ≠ v₀ := fun hEq ↦ hv₀ (hEq ▸ hx)
      simp [c₁, hne]
    rw [hprof]
  have hsplit_c : P.localDefect H c v₀ + #((H.edges ∆ (P.blowup c).edges).filter (v₀ ∉ ·)) =
      H.editDist (P.blowup c) := by
    rw [localDefect_def, UniformHypergraph.editDist_def,
      ← card_union_of_disjoint (disjoint_filter_filter_not _ _ (v₀ ∈ ·)),
      filter_union_filter_not_eq]
  have hsplit_c₁ : P.localDefect H c₁ v₀ + #((H.edges ∆ (P.blowup c₁).edges).filter (v₀ ∉ ·)) =
      H.editDist (P.blowup c₁) := by
    rw [localDefect_def, UniformHypergraph.editDist_def,
      ← card_union_of_disjoint (disjoint_filter_filter_not _ _ (v₀ ∈ ·)),
      filter_union_filter_not_eq]
  have hdef_le : P.localDefect H c v₀ ≤ P.localDefect H c₁ v₀ := by
    rw [hnot_eq] at hsplit_c₁
    omega
  set A := H.edges.filter (v₀ ∈ ·)
  set B₁ := (P.blowup c₁).edges.filter (v₀ ∈ ·)
  have hsd : (H.edges ∆ (P.blowup c₁).edges).filter (v₀ ∈ ·) = A ∆ B₁ := by
    ext e; simp only [A, B₁, mem_filter, mem_symmDiff]; tauto
  have hsdiff : (H.edges \ (P.blowup c₁).edges).filter (v₀ ∈ ·) = A \ B₁ := by
    ext e; simp only [A, B₁, mem_filter, mem_sdiff]; tauto
  have hcard_sd : P.localDefect H c₁ v₀ = #(A \ B₁) + #(B₁ \ A) := by
    rw [localDefect_def, hsd, Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hcard_A : H.degree v₀ = #(A ∩ B₁) + #(A \ B₁) := by
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def]
    exact (card_inter_add_card_sdiff A B₁).symm
  have hcard_B : (P.blowup c₁).degree v₀ = #(A ∩ B₁) + #(B₁ \ A) := by
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, inter_comm]
    exact (card_inter_add_card_sdiff B₁ A).symm
  rw [hsdiff]
  omega

/-- **Recolored blowup degree polynomial upper bound**: recoloring `v₀` to `j₀` bounds
`((r - 1).factorial : ℝ) * ((P.blowup (Function.update c v₀ j₀)).degree v₀ : ℝ)` directly in terms
of `P.partialDeriv j₀` evaluated at the unperturbed `c`-fiber ratios. -/
theorem factorial_mul_degree_blowup_update_le {r m n : ℕ} (P : UniformPattern r m)
    (c : Fin n → Fin m) (v₀ : Fin n) (j₀ : Fin m) :
    ((r - 1).factorial : ℝ) * ((P.blowup (Function.update c v₀ j₀)).degree v₀ : ℝ) ≤
      (n : ℝ) ^ (r - 1) *
        P.partialDeriv j₀ (fun i ↦ (#(univ.filter (c · = i)) : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := Fin.pos v₀
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hupd_self : Function.update c v₀ j₀ v₀ = j₀ := by simp
  rw [degree_blowup, hupd_self, partialDeriv_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun Y hY ↦ ?_
  rcases mem_filter.mp hY with ⟨hYP, hj₀Y⟩
  let Z := Y.erase j₀
  have hZcard : Z.card = r - 1 := by
    rw [Multiset.card_erase_of_mem hj₀Y, P.edge_card Y hYP, Nat.pred_eq_sub_one]
  rw [Nat.cast_prod, ← hZcard]
  have hstep : ∀ i : Fin m,
      ((#((univ.erase v₀).filter (Function.update c v₀ j₀ · = i))).choose (Z.count i) : ℝ) ≤
        (n : ℝ) ^ (Z.count i) *
          (((#(univ.filter (c · = i)) : ℝ) / (n : ℝ)) ^ (Z.count i) /
            ((Z.count i).factorial : ℝ)) := fun i ↦ by
    have hsub : (univ.erase v₀).filter (Function.update c v₀ j₀ · = i) ⊆
        univ.filter (c · = i) := fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨hw_er, hw_eq⟩
      have hw_ne : w ≠ v₀ := (mem_erase.mp hw_er).1
      have hupd_w : Function.update c v₀ j₀ w = c w := by simp [hw_ne]
      rw [hupd_w] at hw_eq
      exact mem_filter.mpr ⟨mem_univ w, hw_eq⟩
    have hch : (#((univ.erase v₀).filter (Function.update c v₀ j₀ · = i))).choose (Z.count i) ≤
        (#(univ.filter (c · = i))).choose (Z.count i) :=
      Nat.choose_le_choose _ (card_le_card hsub)
    have hcast : ((#((univ.erase v₀).filter (Function.update c v₀ j₀ · = i))).choose
        (Z.count i) : ℝ) ≤ ((#(univ.filter (c · = i))).choose (Z.count i) : ℝ) := by
      exact_mod_cast hch
    have hdesc : ((#(univ.filter (c · = i))).choose (Z.count i) : ℝ) ≤
        (#(univ.filter (c · = i)) : ℝ) ^ (Z.count i) / ((Z.count i).factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (#(univ.filter (c · = i))).choose (Z.count i) * (Z.count i).factorial =
          (#(univ.filter (c · = i))).descFactorial (Z.count i) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast h1.le.trans (Nat.descFactorial_le_pow _ _)
    refine hcast.trans (hdesc.trans_eq ?_)
    rw [div_pow, mul_div_assoc', mul_div_cancel₀ _ (pow_ne_zero _ hn0)]
  calc ∏ i : Fin m,
        ((#((univ.erase v₀).filter (Function.update c v₀ j₀ · = i))).choose (Z.count i) : ℝ)
      ≤ ∏ i : Fin m, ((n : ℝ) ^ (Z.count i) *
          (((#(univ.filter (c · = i)) : ℝ) / (n : ℝ)) ^ (Z.count i) /
            ((Z.count i).factorial : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hstep i
    _ = (n : ℝ) ^ Z.card * ∏ i : Fin m,
          ((#(univ.filter (c · = i)) : ℝ) / (n : ℝ)) ^ (Z.count i) /
            ((Z.count i).factorial : ℝ) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_count_multiset]

end LocalBlowupRigidity

end TauCeti.UniformPattern
