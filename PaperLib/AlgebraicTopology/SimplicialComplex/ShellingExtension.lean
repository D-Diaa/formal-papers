module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ChordalShelling
public import PaperLib.AlgebraicTopology.SimplicialComplex.KDecomposable
public import PaperLib.AlgebraicTopology.SimplicialComplex.PureShelling

/-!
# Shelling Extension, Vertex-Decomposable Completion, and Small-Support Equivalence

Combinatorial shelling extension and completion theory for `PreAbstractSimplicialComplex` and
`AbstractSimplicialComplex` under standard Lean axioms:

1. **Bruno's Shelling Extension Lemma**:
   appending a `(d + 1)`-facet `F ∉ K` to a `d`-shelling order of `K` preserves shellability
   whenever `K ⊔ simplex F` is shellable of dimension `d`, together with a `Fin 2` sharpness
   counterexample showing `F ∉ K` cannot be dropped.
2. **`IsShellingCompletable` Extensions & Completion**:
   every shelling order of a shelling-completable complex extends to the full `d`-skeleton; pure
   vertex-decomposable, pure shifted, and pure `0`-vertex-decomposable complexes are shelling
   completable.
3. **Simon's Conjecture, CDGS Extendable Shellability, and Four-Way `List.TFAE`**:
   equivalence of Simon's Conjecture with shelling completability of all (or all nonvoid) pure
   shellable complexes, extendable shellability on `≤ d + 3` vertices via chordal edge erasure,
   and the four-way equivalence among shellability, vertex decomposability, shelling completability,
   and extendable shellability on `≤ d + 3` vertices.

## Main results

- `PreAbstractSimplicialComplex.IsShellingOrder.snoc_of_isShellable_sup_simplex`,
  `PreAbstractSimplicialComplex.IsShellable.extends_by_facet_of_notMem`,
  `PreAbstractSimplicialComplex.not_extends_by_facet_of_mem`.
- `PreAbstractSimplicialComplex.IsShellingCompletable.forall_isShellingOrder_extends`,
  `AbstractSimplicialComplex.IsShellingCompletable.forall_isShellingOrder_extends`,
  `PreAbstractSimplicialComplex.IsVertexDecomposable.isShellingCompletable_of_card_le`,
  `PreAbstractSimplicialComplex.IsVertexDecomposable.isShellingCompletable`,
  `AbstractSimplicialComplex.IsVertexDecomposable.isShellingCompletable`,
  `PreAbstractSimplicialComplex.IsShifted.isShellingCompletable`,
  `PreAbstractSimplicialComplex.IsKVertexDecomposable.isShellingCompletable_zero`.
- `PreAbstractSimplicialComplex.simonConjectureAt_iff_forall_isShellingCompletable`,
  `PreAbstractSimplicialComplex.simonConjecture_iff_forall_isShellingCompletable`,
  `PreAbstractSimplicialComplex.simonConjecture_iff_forall_ne_bot_isShellingCompletable`,
  `PreAbstractSimplicialComplex.IsShellable.isExtendablyShellable_of_ncard_le_add_three`,
  `AbstractSimplicialComplex.IsShellable.isExtendablyShellable_of_card_le_add_three`,
  `PreAbstractSimplicialComplex.simonConjectureAt_of_le_add_three`,
  `PreAbstractSimplicialComplex.isShellable_tfae_of_le_card_add_three`,
  `PreAbstractSimplicialComplex.isShellable_tfae_of_ne_bot_of_card_le_add_three`,
  `AbstractSimplicialComplex.isShellable_tfae_of_card_le_add_three`,
  `AbstractSimplicialComplex.isShellable_tfae_pathFiveComplementComplex`.

## References

* J. S. Provan and L. J. Billera, *Decompositions of Simplicial Complexes Related to Diameters of
  Convex Polyhedra*, Math. Oper. Res. 5 (1980), no. 4, 576–594, `doi:10.1287/moor.5.4.576`.
* R. S. Simon, *Combinatorial Properties of "Cleanness"*, J. Algebra 167 (1994), no. 2, 361–388,
  `doi:10.1006/jabr.1994.1191`.
* A. Björner and K. Eriksson, *Extendable shellability for rank 3 matroid complexes*, Discrete
  Math. 132 (1994), 373–376, `doi:10.1016/0012-365x(94)90246-1`.
* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Birkhäuser Boston, 1996,
  `doi:10.1007/b139094`.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21,
  Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5`.
* J. Culbertson, A. Dochtermann, D. P. Guralnik, and P. F. Stiller, *Extendable Shellability for
  `d`-Dimensional Complexes on `d + 3` Vertices*, Electron. J. Combin. 27 (2020), no. 3, P3.46,
  `doi:10.37236/9120`.

## Tags

simplicial complex, shelling extension, vertex decomposable, extendable shellability, Simon
conjecture
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### Private combinatorial helpers -/

private def concatFacetsSE {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (i : Fin (m₁ + m₂)) : Finset ι :=
  if h : i.val < m₁ then F₁ ⟨i.val, h⟩ else F₂ ⟨i.val - m₁, by omega⟩

private lemma concatFacetsSE_of_lt {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) {i : Fin (m₁ + m₂)} (hi : i.val < m₁) :
    concatFacetsSE F₁ F₂ i = F₁ ⟨i.val, hi⟩ := by rw [concatFacetsSE]; split_ifs; rfl

private lemma concatFacetsSE_of_not_lt {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) {i : Fin (m₁ + m₂)} (hi : ¬ i.val < m₁) :
    concatFacetsSE F₁ F₂ i = F₂ ⟨i.val - m₁, by omega⟩ := by rw [concatFacetsSE]; split_ifs; rfl

private lemma concatFacetsSE_castAdd {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (i : Fin m₁) :
    concatFacetsSE F₁ F₂ (Fin.castAdd m₂ i) = F₁ i := by simp [concatFacetsSE]

private lemma concatFacetsSE_natAdd {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (j : Fin m₂) :
    concatFacetsSE F₁ F₂ (Fin.natAdd m₁ j) = F₂ j := by simp [concatFacetsSE]

private lemma ofFacets_concatFacetsSE {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) :
    ofFacets (concatFacetsSE F₁ F₂) = ofFacets F₁ ⊔ ofFacets F₂ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_sup, mem_ofFacets_iff, mem_ofFacets_iff, mem_ofFacets_iff]
  constructor
  · rintro ⟨hne, i, hσi⟩
    by_cases hi : i.val < m₁
    · exact Or.inl ⟨hne, ⟨i.val, hi⟩, concatFacetsSE_of_lt F₁ F₂ hi ▸ hσi⟩
    · exact Or.inr ⟨hne, ⟨i.val - m₁, by omega⟩, concatFacetsSE_of_not_lt F₁ F₂ hi ▸ hσi⟩
  · rintro (⟨hne, i, hσi⟩ | ⟨hne, j, hσj⟩)
    · exact ⟨hne, Fin.castAdd m₂ i, by rwa [concatFacetsSE_castAdd]⟩
    · exact ⟨hne, Fin.natAdd m₁ j, by rwa [concatFacetsSE_natAdd]⟩

private lemma isShellingOrder_concatFacetsSE {ι : Type*} [DecidableEq ι] {d m₁ m₂ : ℕ}
    {F₁ : Fin m₁ → Finset ι} {F₂ : Fin m₂ → Finset ι}
    (hF₁ : IsShellingOrder d F₁) (hcard₂ : ∀ j : Fin m₂, (F₂ j).card = d + 1)
    (hstep : ∀ (i : Fin (m₁ + m₂)) (j : Fin m₂), i < Fin.natAdd m₁ j →
      ∃ (k : Fin (m₁ + m₂)) (x : ι), k < Fin.natAdd m₁ j ∧ x ∈ F₂ j ∧
        concatFacetsSE F₁ F₂ i ∩ F₂ j ⊆ concatFacetsSE F₁ F₂ k ∩ F₂ j ∧
        concatFacetsSE F₁ F₂ k ∩ F₂ j = (F₂ j).erase x) :
    IsShellingOrder d (concatFacetsSE F₁ F₂) := by
  have hF₁c := (isShellingOrder_iff.mp hF₁).1
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hj : j.val < m₁
    · rw [concatFacetsSE_of_lt _ _ hj]; exact hF₁c ⟨j.val, hj⟩
    · rw [concatFacetsSE_of_not_lt _ _ hj]; exact hcard₂ ⟨j.val - m₁, by omega⟩
  · by_cases hj : j.val < m₁
    · have hi : i.val < m₁ := Nat.lt_trans hij hj
      obtain ⟨k, x, hkj, hxj, hsub, hker⟩ :=
        (isShellingOrder_iff_finset.mp hF₁).2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      refine ⟨Fin.castAdd m₂ k, x, hkj, ?_, ?_, ?_⟩
      · rw [concatFacetsSE_of_lt _ _ hj]; exact hxj
      · rw [concatFacetsSE_of_lt _ _ hi, concatFacetsSE_of_lt _ _ hj, concatFacetsSE_castAdd]
        exact hsub
      · rw [concatFacetsSE_of_lt _ _ hj, concatFacetsSE_castAdd]; exact hker
    · let j' : Fin m₂ := ⟨j.val - m₁, by omega⟩
      have hj_eq : j = Fin.natAdd m₁ j' := Fin.ext (by dsimp [j']; omega)
      rw [hj_eq] at hij ⊢
      simpa only [concatFacetsSE_natAdd] using hstep i j' hij

private lemma ofFacets_finCast {ι : Type*} {m n : ℕ} (F : Fin m → Finset ι) (h : n = m) :
    ofFacets (fun i : Fin n ↦ F (Fin.cast h i)) = ofFacets F := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ofFacets_iff, mem_ofFacets_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast h i, hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨Fin.cast h.symm j, by simpa using hj⟩⟩

private lemma isShellingOrder_finCast {ι : Type*} {d m n : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) (h : n = m) :
    IsShellingOrder d (fun i : Fin n ↦ F (Fin.cast h i)) := by
  classical
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ (isShellingOrder_iff_finset.mp hF).1 _,
    fun i j hij ↦ ?_⟩
  obtain ⟨k₀, x, hk₀, hxj, hsub, hker⟩ :=
    (isShellingOrder_iff_finset.mp hF).2 (Fin.cast h i) (Fin.cast h j) hij
  exact ⟨Fin.cast h.symm k₀, x, hk₀, hxj, by simpa using hsub, by simpa using hker⟩

private lemma exists_shelling_castAdd_of_snoc {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d m m₂ : ℕ}
    {G : Fin m → Finset ι} {F : Finset ι} {Q : Fin ((m + 1) + m₂) → Finset ι}
    (hQ : IsShellingOrder d Q) (hKQ : K = ofFacets Q)
    (hQext : ∀ i : Fin (m + 1),
      Q (Fin.castAdd m₂ i) = (Fin.snoc (α := fun _ ↦ Finset ι) G F) i) :
    ∃ (m' : ℕ) (H : Fin (m + m') → Finset ι),
      IsShellingOrder d H ∧ K = ofFacets H ∧ ∀ i : Fin m, H (Fin.castAdd m' i) = G i := by
  refine ⟨1 + m₂, fun i ↦ Q (Fin.cast (Nat.add_assoc m 1 m₂).symm i),
    isShellingOrder_finCast hQ _, by rw [ofFacets_finCast, hKQ], fun i ↦ ?_⟩
  have hidx : Fin.cast (Nat.add_assoc m 1 m₂).symm (Fin.castAdd (1 + m₂) i) =
      Fin.castAdd m₂ i.castSucc := Fin.ext rfl
  dsimp only; rw [hidx, hQext i.castSucc, Fin.snoc_castSucc]

private lemma card_add_one_le_of_le_simplex {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ PreAbstractSimplicialComplex.simplex V) (hKne : K ≠ ⊥)
    (hKp : K.IsPure d) : d + 1 ≤ V.card := by
  obtain ⟨_, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hKne)
  obtain ⟨τ, hτK, -, hτc⟩ := isPure_iff.mp hKp _ hσ
  simpa [hτc] using Finset.card_le_card (mem_simplex.mp (hKV hτK)).2

private lemma isPure_sup_simplex_of_card {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {F : Finset ι} {d : ℕ} (hK : K.IsPure d) (hF : F.card = d + 1) :
    (K ⊔ simplex F).IsPure d :=
  isPure_iff.mpr fun σ hσ ↦ by
    rcases mem_sup.mp hσ with hσK | hσF
    · obtain ⟨τ, hτK, hστ, hτc⟩ := isPure_iff.mp hK σ hσK
      exact ⟨τ, mem_sup.mpr (Or.inl hτK), hστ, hτc⟩
    · exact ⟨F, mem_sup.mpr (Or.inr (self_mem_simplex.mpr (Finset.card_pos.mp (by omega)))),
        (mem_simplex.mp hσF).2, hF⟩

private lemma isShellingOrder_map_of_injective {ι κ : Type*} [DecidableEq κ]
    {d m : ℕ} {F : Fin m → Finset ι} (f : ι → κ) (hf : Function.Injective f)
    (hF : IsShellingOrder d F) : IsShellingOrder d (fun j ↦ (F j).image f) := by
  classical
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf, (isShellingOrder_iff.mp hF).1 j]
  · obtain ⟨k, x, hkj, hxF, hsub, hker⟩ := (isShellingOrder_iff_finset.mp hF).2 i j hij
    refine ⟨k, f x, hkj, Finset.mem_image_of_mem f hxF, ?_, ?_⟩
    · rw [← Finset.image_inter _ _ hf, ← Finset.image_inter _ _ hf]
      exact Finset.image_subset_image hsub
    · rw [← Finset.image_inter _ _ hf, ← Finset.image_erase hf, hker]

private lemma isShellingOrder_of_map_injective {ι κ : Type*} [DecidableEq κ]
    {d m : ℕ} {F : Fin m → Finset ι} (f : ι → κ) (hf : Function.Injective f)
    (hF : IsShellingOrder d (fun j ↦ (F j).image f)) : IsShellingOrder d F := by
  classical
  refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← Finset.card_image_of_injective _ hf]; exact (isShellingOrder_iff.mp hF).1 j
  · obtain ⟨k, y, hkj, hyF, hsub, hker⟩ := (isShellingOrder_iff_finset.mp hF).2 i j hij
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hyF
    refine ⟨k, x, hkj, hxF, ?_, ?_⟩
    · rw [← Finset.image_subset_image_iff hf, Finset.image_inter _ _ hf,
        Finset.image_inter _ _ hf]
      exact hsub
    · exact (Finset.image_inj hf).mp
        (by rw [Finset.image_inter _ _ hf, Finset.image_erase hf, hker])

private lemma ofFacets_map_eq {ι κ : Type*} [DecidableEq κ]
    {m : ℕ} (F : Fin m → Finset ι) (f : ι → κ) :
    ofFacets (fun j ↦ (F j).image f) = (ofFacets F).map f := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_ofFacets_iff, mem_map_iff]
  constructor
  · rintro ⟨hτne, j, hτj⟩
    obtain ⟨σ, hσF, rfl⟩ := Finset.subset_image_iff.mp hτj
    exact ⟨σ, mem_ofFacets_iff.mpr ⟨Finset.image_nonempty.mp hτne, j, hσF⟩, rfl⟩
  · rintro ⟨_, hσ, rfl⟩
    obtain ⟨hσne, j, hσj⟩ := mem_ofFacets_iff.mp hσ
    exact ⟨hσne.image f, j, Finset.image_subset_image hσj⟩

private lemma not_isConnected_sup_of_disjoint_vertices {ι : Type*} [DecidableEq ι]
    {A B : PreAbstractSimplicialComplex ι} (hAne : A ≠ ⊥) (hBne : B ≠ ⊥)
    (hdisj : Disjoint A.vertices B.vertices) : ¬ (A ⊔ B).IsConnected := by
  intro hconn
  obtain ⟨u, hu⟩ := vertices_nonempty_iff.mpr hAne
  obtain ⟨v, hv⟩ := vertices_nonempty_iff.mpr hBne
  have hrt : Relation.ReflTransGen (A ⊔ B).Adj u v :=
    (isConnected_iff.mp hconn).2 u (vertices_mono le_sup_left hu)
      v (vertices_mono le_sup_right hv)
  have huA : ∀ b : ι, Relation.ReflTransGen (A ⊔ B).Adj u b → b ∈ A.vertices := fun b hb ↦ by
    induction hb with
    | refl => exact hu
    | @tail a c _ hac iha =>
      rcases mem_sup.mp (adj_iff.mp hac) with haA | haB
      · exact mem_vertices_of_mem haA (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      · exact False.elim (Set.disjoint_left.mp hdisj iha
          (mem_vertices_of_mem haB (Finset.mem_insert_self a {c})))
  exact Set.disjoint_left.mp hdisj (huA v hrt) hv

private lemma link_sup_eq {ι : Type*} [DecidableEq ι]
    (A B : PreAbstractSimplicialComplex ι) (M : Finset ι) :
    link (A ⊔ B) M = link A M ⊔ link B M := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_sup, mem_link_nonempty, mem_link_nonempty, mem_link_nonempty, mem_sup]; tauto

/-! ### 1. Bruno's Shelling Extension Lemma -/

section BrunoExtension

private lemma ofFacets_snoc {ι : Type*} {m : ℕ} (G : Fin m → Finset ι) (F : Finset ι) :
    ofFacets G ⊔ simplex F = ofFacets (Fin.snoc G F) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_sup, mem_ofFacets_iff, mem_simplex, mem_ofFacets_iff]
  refine ⟨?_, fun ⟨hσne, j, hσj⟩ ↦ ?_⟩
  · rintro (⟨hσne, i, hσi⟩ | ⟨hσne, hσF⟩)
    · exact ⟨hσne, i.castSucc, by rwa [Fin.snoc_castSucc]⟩
    · exact ⟨hσne, Fin.last m, by rwa [Fin.snoc_last]⟩
  · cases j using Fin.lastCases with
    | cast i => rw [Fin.snoc_castSucc] at hσj; exact Or.inl ⟨hσne, i, hσj⟩
    | last => rw [Fin.snoc_last] at hσj; exact Or.inr ⟨hσne, hσj⟩

private lemma snoc_attachment_of_pos_dim {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d m : ℕ} {G : Fin m → Finset ι}
    (hd : 1 ≤ d) (hm : 0 < m) (hG : IsShellingOrder d G) (hK : K = ofFacets G)
    {F : Finset ι} (hFc : F.card = d + 1) (hFnot : F ∉ K)
    (hshell' : (K ⊔ simplex F).IsShellable d) (i₀ : Fin m) :
    ∃ (k : Fin m) (x : ι), x ∈ F ∧ G i₀ ∩ F ⊆ G k ∩ F ∧ G k ∩ F = F.erase x := by
  -- Step 1: Establish purity, finiteness, non-emptiness, and nonvoid intersection `H = K ⊓ Δ(F)`.
  have hGc := (isShellingOrder_iff.mp hG).1
  have hKpure : K.IsPure d := hK ▸ isPure_ofFacets hGc
  have hKfin : K.faces.Finite := hK ▸ finite_faces_ofFacets G
  have hKne : K ≠ ⊥ := fun hbot ↦ (hbot ▸ (hK ▸ mem_ofFacets_iff.mpr
    ⟨Finset.card_pos.mp (by rw [hGc ⟨0, hm⟩]; omega), ⟨0, hm⟩, Finset.Subset.rfl⟩)).elim
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hSFne : simplex F ≠ ⊥ := fun hbot ↦ (hbot ▸ self_mem_simplex.mpr hFne).elim
  let H := K ⊓ simplex F
  have hHne : H ≠ ⊥ := fun hHbot ↦ by
    have hdisj : Disjoint K.vertices (simplex F).vertices := Set.disjoint_iff.mpr fun w ⟨hwK, hwF⟩ ↦
      by dsimp only [H] at hHbot
         exact (hHbot ▸ mem_inf.mpr ⟨mem_vertices.mp hwK, mem_vertices.mp hwF⟩).elim
    exact not_isConnected_sup_of_disjoint_vertices hKne hSFne hdisj
      (hshell'.isConnected hd fun hbot ↦ hKne (le_antisymm (hbot ▸ le_sup_left) bot_le))
  -- Step 2: Show every inclusion-maximal face `M` of `H` has cardinality `d` via link connectivity.
  have hHmax_card : ∀ M : Finset ι, Maximal (· ∈ H) M → M.card = d := fun M hM ↦ by
    obtain ⟨hMK, hMF⟩ := mem_inf.mp hM.prop
    have hMFsub : M ⊆ F := (mem_simplex.mp hMF).2
    have hMle : M.card ≤ d := by
      have hle := (Finset.card_le_card hMFsub).trans_eq hFc
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · omega
      · exact absurd ((Finset.eq_of_subset_of_card_le hMFsub (by rw [heq, hFc])) ▸ hMK) hFnot
    by_contra hMne
    have hMlt : M.card < d := Nat.lt_of_le_of_ne hMle hMne
    obtain ⟨A, hAK, hMA, hAc⟩ := hKpure.exists_coface hMK
    have hFdiff_mem : F \ M ∈ link (simplex F) M := mem_link_nonempty.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hMFsub, hFc]; omega),
       Finset.sdiff_disjoint, mem_simplex.mpr
         ⟨by rw [Finset.sdiff_union_of_subset hMFsub]; exact hFne,
          by rw [Finset.sdiff_union_of_subset hMFsub]⟩⟩
    have hAdiff_mem : A \ M ∈ link K M := mem_link_nonempty.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hMA, hAc]; omega),
       Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hMA]⟩
    have hlinkK_ne : link K M ≠ ⊥ := fun hbot ↦ (hbot ▸ hAdiff_mem).elim
    have hlinkF_ne : link (simplex F) M ≠ ⊥ := fun hbot ↦ (hbot ▸ hFdiff_mem).elim
    have hlink_ne : link (K ⊔ simplex F) M ≠ ⊥ := fun hbot ↦ by
      rw [link_sup_eq] at hbot; exact hlinkF_ne (le_antisymm (le_sup_right.trans hbot.le) bot_le)
    have hdisj_lk : Disjoint (link K M).vertices (link (simplex F) M).vertices :=
      Set.disjoint_iff.mpr fun w ⟨hwK, hwF⟩ ↦ by
        obtain ⟨_, hdis, hwMK⟩ := mem_link_nonempty.mp (mem_vertices.mp hwK)
        obtain ⟨_, _, hwMF⟩ := mem_link_nonempty.mp (mem_vertices.mp hwF)
        have hinsH : insert w M ∈ H := mem_inf.mpr
          ⟨by simpa [Finset.singleton_union] using hwMK,
           by simpa [Finset.singleton_union] using hwMF⟩
        exact Finset.disjoint_singleton_left.mp hdis
          (hM.2 hinsH (Finset.subset_insert w M) (Finset.mem_insert_self w M))
    exact not_isConnected_sup_of_disjoint_vertices hlinkK_ne hlinkF_ne hdisj_lk
      (link_sup_eq K (simplex F) M ▸ (hshell'.link M).isConnected (by omega) hlink_ne)
  -- Step 3: Extend `G i₀ ∩ F` to a maximal face `M = F.erase x` of `H` and realize it in `G k`.
  have hGi₀K : G i₀ ∈ K := hK ▸ mem_ofFacets_iff.mpr
    ⟨Finset.card_pos.mp (by rw [hGc i₀]; omega), i₀, Finset.Subset.rfl⟩
  obtain ⟨τ, hτH, hsubτ⟩ : ∃ τ ∈ H, G i₀ ∩ F ⊆ τ := by
    rcases (G i₀ ∩ F).eq_empty_or_nonempty with hemp | hne
    · obtain ⟨τ, hτ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hHne)
      exact ⟨τ, hτ, hemp ▸ Finset.empty_subset τ⟩
    · exact ⟨G i₀ ∩ F, mem_inf.mpr ⟨(K.isRelLowerSet_faces hGi₀K).2
        Finset.inter_subset_left hne, mem_simplex.mpr ⟨hne, Finset.inter_subset_right⟩⟩,
        Finset.Subset.rfl⟩
  obtain ⟨M, hτM, hMmax⟩ := (hKfin.subset inf_le_left).exists_le_maximal hτH
  have hMc : M.card = d := hHmax_card M hMmax
  obtain ⟨hMK, hMF⟩ := mem_inf.mp hMmax.prop
  have hMFsub : M ⊆ F := (mem_simplex.mp hMF).2
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hMFsub, hFc, hMc]; omega : (F \ M).card = 1)
  have hxFM : x ∈ F \ M := hx_eq ▸ Finset.mem_singleton_self x
  have hxF : x ∈ F := (Finset.mem_sdiff.mp hxFM).1
  have hMeq : M = F.erase x := Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.mpr ⟨hMFsub, (Finset.mem_sdiff.mp hxFM).2⟩)
    (by rw [Finset.card_erase_of_mem hxF, hFc, hMc]; omega)
  rw [hK, mem_ofFacets_iff] at hMK
  obtain ⟨_, k, hMk⟩ := hMK
  have hxk : x ∉ G k := fun hxk ↦ hFnot <| hK ▸ mem_ofFacets_iff.mpr ⟨hFne, k, by
    rw [← Finset.insert_erase hxF, ← hMeq]; exact Finset.insert_subset hxk hMk⟩
  have hker : G k ∩ F = F.erase x := Finset.Subset.antisymm
    (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, fun h ↦ hxk (Finset.mem_inter.mp h).1⟩)
    (hMeq ▸ Finset.subset_inter hMk hMFsub)
  exact ⟨k, x, hxF, (hsubτ.trans hτM).trans (by rw [hMeq, hker]), hker⟩

/-- **Bruno's Shelling Extension Lemma**: if `K = ofFacets G` has shelling
order `G` of dimension `d`, `F` is a `(d + 1)`-element set with `F ∉ K`, and `K ⊔ simplex F` is
shellable of dimension `d`, then `Fin.snoc G F` is a shelling order of `K ⊔ simplex F`. -/
theorem IsShellingOrder.snoc_of_isShellable_sup_simplex {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d m : ℕ} {G : Fin m → Finset ι}
    (hG : IsShellingOrder d G) (hK : K = ofFacets G) {F : Finset ι}
    (hFc : F.card = d + 1) (hFnot : F ∉ K) (hshell' : (K ⊔ simplex F).IsShellable d) :
    IsShellingOrder d (Fin.snoc G F) ∧ K ⊔ simplex F = ofFacets (Fin.snoc G F) := by
  classical
  have hGc := (isShellingOrder_iff.mp hG).1
  refine ⟨isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩,
    hK ▸ ofFacets_snoc G F⟩
  · cases j using Fin.lastCases with
    | cast i => rw [Fin.snoc_castSucc]; exact hGc i
    | last => rw [Fin.snoc_last]; exact hFc
  · cases j using Fin.lastCases with
    | cast j₀ =>
      cases i using Fin.lastCases with
      | cast i₀ =>
        obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := (isShellingOrder_iff_finset.mp hG).2 i₀ j₀ hij
        refine ⟨k.castSucc, x, hkj, ?_, ?_, ?_⟩ <;> simp only [Fin.snoc_castSucc]
        · exact hxj
        · exact hsub
        · exact hker
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
    | last =>
      cases i using Fin.lastCases with
      | cast i₀ =>
        cases d with
        | zero =>
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hFc
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hGc i₀)
          have hyx : y ≠ x := fun heq ↦ hFnot <| hK ▸ mem_ofFacets_iff.mpr
            ⟨Finset.singleton_nonempty x, i₀, by rw [hy, heq]⟩
          refine ⟨i₀.castSucc, x, Fin.castSucc_lt_last i₀, ?_, Finset.Subset.rfl, ?_⟩
          · rw [Fin.snoc_last]; exact Finset.mem_singleton_self x
          · rw [Fin.snoc_castSucc, Fin.snoc_last, hy]
            ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨fun ⟨hzy, hzx⟩ ↦ absurd (hzy.symm.trans hzx) hyx,
              fun ⟨hzxne, hzx⟩ ↦ absurd hzx hzxne⟩
        | succ d' =>
          obtain ⟨k, x, hxF, hsub, hker⟩ :=
            snoc_attachment_of_pos_dim (Nat.le_add_left 1 d') i₀.pos hG hK hFc hFnot hshell' i₀
          refine ⟨k.castSucc, x, Fin.castSucc_lt_last k, ?_, ?_, ?_⟩ <;>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
          · exact hxF
          · exact hsub
          · exact hker
      | last => exact absurd hij (lt_irrefl _)

/-- Existential extension wrapper for Bruno's Shelling Extension Lemma matching
`IsExtendablyShellable`'s `Fin.castAdd 1` pattern. -/
theorem IsShellable.extends_by_facet_of_notMem {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d m : ℕ} {G : Fin m → Finset ι}
    (hG : IsShellingOrder d G) (hK : K = ofFacets G) {F : Finset ι}
    (hFc : F.card = d + 1) (hFnot : F ∉ K) (hshell' : (K ⊔ simplex F).IsShellable d) :
    ∃ G' : Fin (m + 1) → Finset ι,
      IsShellingOrder d G' ∧ K ⊔ simplex F = ofFacets G' ∧
      (∀ i : Fin m, G' (Fin.castAdd 1 i) = G i) ∧ G' ⟨m, Nat.lt_succ_self m⟩ = F := by
  obtain ⟨hsnoc, hof⟩ :=
    IsShellingOrder.snoc_of_isShellable_sup_simplex hG hK hFc hFnot hshell'
  exact ⟨Fin.snoc G F, hsnoc, hof,
    fun i ↦ by rw [show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl, Fin.snoc_castSucc],
    by rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl, Fin.snoc_last]⟩

/-- Sharpness witness for Bruno's shelling extension lemma: the hypothesis `F ∉ K` cannot be
dropped, since repeating an existing facet `F ∈ K` produces a non-injective tuple. -/
theorem not_extends_by_facet_of_mem :
    let K : PreAbstractSimplicialComplex (Fin 2) := simplex {0, 1}
    let F : Finset (Fin 2) := {0, 1}
    let G : Fin 1 → Finset (Fin 2) := fun _ ↦ {0, 1}
    K.IsShellable 1 ∧ IsShellingOrder 1 G ∧ K = ofFacets G ∧
      F.card = 2 ∧ F ∈ K ∧ (K ⊔ simplex F).IsShellable 1 ∧
      ¬ IsShellingOrder 1 (Fin.snoc G F) ∧
      ¬ ∃ G' : Fin 2 → Finset (Fin 2), IsShellingOrder 1 G' ∧
        (∀ i : Fin 1, G' (Fin.castAdd 1 i) = G i) ∧ G' ⟨1, Nat.lt_succ_self 1⟩ = F := by
  intro K F G
  have hKsh : K.IsShellable 1 := isShellable_simplex (by decide)
  have hG : IsShellingOrder 1 G :=
    isShellingOrder_iff.mpr ⟨fun _ ↦ by decide, fun i j hij ↦ by omega⟩
  have hno : ¬ ∃ G' : Fin 2 → Finset (Fin 2), IsShellingOrder 1 G' ∧
      (∀ i : Fin 1, G' (Fin.castAdd 1 i) = G i) ∧ G' ⟨1, Nat.lt_succ_self 1⟩ = F := by
    rintro ⟨G', hG', hcast, hlast⟩
    exact absurd (hG'.injective ((hcast 0).trans hlast.symm)) (by decide)
  exact ⟨hKsh, hG, (ofFacets_singleton {0, 1}).symm, by decide, self_mem_simplex.mpr (by decide),
    by simpa [K, F] using hKsh, fun h ↦ hno ⟨Fin.snoc G F, h,
      fun i ↦ by rw [show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl, Fin.snoc_castSucc],
      by rw [show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]⟩, hno⟩

end BrunoExtension

/-! ### 2. `IsShellingCompletable` Extensions and Completion -/

section ShellingCompletion

/-- If `K` is shelling completable on `V` in dimension `d`, then *every* `d`-shelling order `G` of
`K` can be extended to a `d`-shelling order of `(simplex V).skeleton d`. -/
theorem IsShellingCompletable.forall_isShellingOrder_extends {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hc : K.IsShellingCompletable V d) {m₁ : ℕ} {G : Fin m₁ → Finset ι}
    (hG : IsShellingOrder d G) (hKG : K = ofFacets G) :
    ∃ (m₂ : ℕ) (H : Fin (m₁ + m₂) → Finset ι),
      IsShellingOrder d H ∧ (simplex V).skeleton d = ofFacets H ∧
      ∀ i : Fin m₁, H (Fin.castAdd m₂ i) = G i := by
  classical
  -- Step 1: Extract a witnessing shelling `F = F₀ ++ F₂` of `(simplex V).skeleton d` extending `K`.
  obtain ⟨m₁', m₂', F, hF, hsk, hKF⟩ := isShellingCompletable_iff.mp hc
  let F₀ : Fin m₁' → Finset ι := fun i ↦ F (Fin.castAdd m₂' i)
  let F₂ : Fin m₂' → Finset ι := fun j ↦ F (Fin.natAdd m₁' j)
  have hFc := (isShellingOrder_iff.mp hF).1
  have hGc := (isShellingOrder_iff.mp hG).1
  have hofEq : ofFacets G = ofFacets F₀ := hKG.symm.trans hKF
  -- Step 2: Establish a facet bijection between `G` and the prefix `F₀`.
  have hG_to_F₀ : ∀ i : Fin m₁, ∃ i' : Fin m₁', G i = F₀ i' := fun i ↦ by
    obtain ⟨_, i', hi'⟩ := mem_ofFacets_iff.mp (hofEq ▸ mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hGc i]; omega), i, Finset.Subset.rfl⟩)
    exact ⟨i', Finset.eq_of_subset_of_card_le hi' (by rw [hFc (Fin.castAdd m₂' i'), hGc i])⟩
  have hF₀_to_G : ∀ k₀ : Fin m₁', ∃ k : Fin m₁, F₀ k₀ = G k := fun k₀ ↦ by
    obtain ⟨_, k, hk⟩ := mem_ofFacets_iff.mp (hofEq.symm ▸ mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hFc (Fin.castAdd m₂' k₀)]; omega), k₀, Finset.Subset.rfl⟩)
    exact ⟨k, Finset.eq_of_subset_of_card_le hk (by rw [hGc k, hFc (Fin.castAdd m₂' k₀)])⟩
  -- Step 3: Glue `G` and `F₂` and transfer suffix shelling attachments from `F`.
  let H : Fin (m₁ + m₂') → Finset ι := concatFacetsSE G F₂
  have hH_shell : IsShellingOrder d H := by
    refine isShellingOrder_concatFacetsSE hG (fun j ↦ hFc (Fin.natAdd m₁' j)) fun i j' hij ↦ ?_
    have hj_ge : m₁ ≤ (Fin.natAdd m₁ j').val := Nat.le_add_right m₁ j'.val
    have hstep : ∀ i₀ : Fin (m₁' + m₂'), i₀ < Fin.natAdd m₁' j' → F i₀ = H i →
        ∃ (k : Fin (m₁ + m₂')) (x : ι), k < Fin.natAdd m₁ j' ∧ x ∈ F₂ j' ∧
          H i ∩ F₂ j' ⊆ H k ∩ F₂ j' ∧ H k ∩ F₂ j' = (F₂ j').erase x := fun i₀ hi₀ hFi₀ ↦ by
      obtain ⟨k₀, x, hk₀, hxj, hsub, hker⟩ :=
        (isShellingOrder_iff_finset.mp hF).2 i₀ (Fin.natAdd m₁' j') hi₀
      by_cases hk : k₀.val < m₁'
      · obtain ⟨k, hk_eq⟩ := hF₀_to_G ⟨k₀.val, hk⟩
        have hFk : F k₀ = H (Fin.castAdd m₂' k) := by
          rw [show H (Fin.castAdd m₂' k) = G k from concatFacetsSE_castAdd G F₂ k, ← hk_eq]
          exact congrArg F (Fin.ext rfl)
        refine ⟨Fin.castAdd m₂' k, x, Nat.lt_of_lt_of_le k.isLt hj_ge, hxj, ?_, ?_⟩
        · rwa [← hFi₀, ← hFk]
        · rwa [← hFk]
      · let k' : Fin m₂' := ⟨k₀.val - m₁', by omega⟩
        have hFk : F k₀ = H (Fin.natAdd m₁ k') := by
          dsimp only [H]; rw [concatFacetsSE_natAdd]
          exact congrArg F (Fin.ext (by dsimp [k']; omega))
        have hlt_kj : Fin.natAdd m₁ k' < Fin.natAdd m₁ j' := by
          change m₁ + (k₀.val - m₁') < m₁ + j'.val
          have : k₀.val < m₁' + j'.val := hk₀; omega
        refine ⟨Fin.natAdd m₁ k', x, hlt_kj, hxj, ?_, ?_⟩
        · rwa [← hFi₀, ← hFk]
        · rwa [← hFk]
    by_cases hi : i.val < m₁
    · obtain ⟨i', hi'⟩ := hG_to_F₀ ⟨i.val, hi⟩
      exact hstep (Fin.castAdd m₂' i') (Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right m₁' j'.val))
        ((concatFacetsSE_of_lt G F₂ hi).trans hi').symm
    · let i' : Fin m₂' := ⟨i.val - m₁, by omega⟩
      exact hstep (Fin.natAdd m₁' i') (by
        change m₁' + (i.val - m₁) < m₁' + j'.val
        have hlt_ij : i.val < m₁ + j'.val := hij
        have := Nat.not_lt.mp hi; omega)
        (concatFacetsSE_of_not_lt G F₂ hi).symm
  -- Step 4: Verify `ofFacets H = (simplex V).skeleton d`.
  have hofH : (simplex V).skeleton d = ofFacets H := by
    have hF_eq : F = concatFacetsSE F₀ F₂ := funext fun t ↦ by
      by_cases ht : t.val < m₁'
      · rw [concatFacetsSE_of_lt _ _ ht]; exact congrArg F (Fin.ext rfl)
      · rw [concatFacetsSE_of_not_lt _ _ ht]
        exact congrArg F (Fin.ext (by dsimp [F₂]; omega))
    have hF_split : ofFacets F = ofFacets F₀ ⊔ ofFacets F₂ := by
      conv_lhs => rw [hF_eq]; exact ofFacets_concatFacetsSE F₀ F₂
    rw [hsk, hF_split, ← hofEq, ofFacets_concatFacetsSE]
  exact ⟨m₂', H, hH_shell, hofH, fun i ↦ concatFacetsSE_castAdd G F₂ i⟩

/-- **Vertex-decomposable shelling completion** with explicit ground-set
cardinality bound `d + 1 ≤ V.card` (allowing `K = ⊥`). -/
theorem IsVertexDecomposable.isShellingCompletable_of_card_le {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ PreAbstractSimplicialComplex.simplex V) (hV : d + 1 ≤ V.card)
    (hKp : K.IsPure d) (hvd : K.IsVertexDecomposable) : K.IsShellingCompletable V d := by
  classical
  -- Step 1: Handle the empty complex `K = ⊥` by extending with an empty prefix.
  by_cases hKne : K = ⊥
  · obtain ⟨m₁, m₂, F, hF, hsk, _⟩ := isShellingCompletable_iff.mp
      (isShellingCompletable_of_isFullOn
        (K := (PreAbstractSimplicialComplex.simplex V).skeleton d)
        (isFullOn_iff.mpr rfl) hV)
    exact isShellingCompletable_iff.mpr ⟨0, m₁ + m₂,
      fun i ↦ F (Fin.cast (Nat.zero_add (m₁ + m₂)) i),
      isShellingOrder_finCast hF (Nat.zero_add (m₁ + m₂)),
      by rw [ofFacets_finCast, hsk], by rw [hKne, ofFacets_zero]⟩
  -- Step 2: Induct strongly on the number of missing `(d + 1)`-subsets of `V`.
  · suffices h : ∀ (n : ℕ) (K : PreAbstractSimplicialComplex ι),
        K ≤ PreAbstractSimplicialComplex.simplex V → K ≠ ⊥ → K.IsPure d →
        K.IsVertexDecomposable → ((V.powersetCard (d + 1)).filter (· ∉ K)).card = n →
        K.IsShellingCompletable V d from
      h ((V.powersetCard (d + 1)).filter (· ∉ K)).card K hKV hKne hKp hvd rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K hKV hKne hKp hvd hn
      rcases hvd.isFullOn_or_exists_isRevlexMinMissing_sup_simplex hKV hKne hKp with
        hfull | ⟨ord, F, hF, hvd'⟩
      · exact isShellingCompletable_of_isFullOn hfull hV
      · obtain ⟨hFV, hFc, hFnot, _⟩ := (@isRevlexMinMissing_iff ι ord K V d F).mp hF
        have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
        let K' := K ⊔ PreAbstractSimplicialComplex.simplex F
        have hK'V : K' ≤ PreAbstractSimplicialComplex.simplex V := sup_le hKV
          (simplex_le_iff.mpr fun _ ↦ mem_simplex.mpr ⟨hFne, hFV⟩)
        have hK'ne : K' ≠ ⊥ := fun hbot ↦ hKne (le_antisymm (hbot ▸ le_sup_left) bot_le)
        have hK'p : K'.IsPure d := isPure_sup_simplex_of_card hKp hFc
        have hlt : ((V.powersetCard (d + 1)).filter (· ∉ K')).card < n := by
          rw [← hn]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun σ hσ ↦ ?_, fun heq ↦ ?_⟩)
          · obtain ⟨hσV, hσK'⟩ := Finset.mem_filter.mp hσ
            exact Finset.mem_filter.mpr ⟨hσV, fun hσK ↦ hσK' (mem_sup.mpr (Or.inl hσK))⟩
          · have hFin : F ∈ (V.powersetCard (d + 1)).filter (· ∉ K) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hFV, hFc⟩, hFnot⟩
            rw [← heq] at hFin
            exact (Finset.mem_filter.mp hFin).2 (mem_sup.mpr (Or.inr (self_mem_simplex.mpr hFne)))
        -- Step 3: Extend a shelling of `K` by `F` via Bruno's lemma and complete via `K'`.
        have hc' : K'.IsShellingCompletable V d := ih _ hlt K' hK'V hK'ne hK'p hvd' rfl
        obtain ⟨m, G, hG, hKG⟩ := isShellable_iff.mp (hvd.isShellable hKp)
        obtain ⟨hsnoc, hK'snoc⟩ :=
          IsShellingOrder.snoc_of_isShellable_sup_simplex hG hKG hFc hFnot (hvd'.isShellable hK'p)
        obtain ⟨m₂, H, hH, hsk, hHext⟩ :=
          IsShellingCompletable.forall_isShellingOrder_extends hc' hsnoc hK'snoc
        obtain ⟨m', H', hH', hsk', hH'ext⟩ :=
          exists_shelling_castAdd_of_snoc hH hsk hHext
        exact isShellingCompletable_iff.mpr
          ⟨m, m', H', hH', hsk', hKG.trans (congrArg ofFacets (funext hH'ext).symm)⟩

/-- Every nonvoid pure vertex-decomposable precomplex contained in `simplex V` is shelling
completable on `V`. -/
theorem IsVertexDecomposable.isShellingCompletable {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ PreAbstractSimplicialComplex.simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d)
    (hvd : K.IsVertexDecomposable) : K.IsShellingCompletable V d :=
  IsVertexDecomposable.isShellingCompletable_of_card_le hKV
    (card_add_one_le_of_le_simplex hKV hKne hKp) hKp hvd

/-- Every pure shifted precomplex on `V` with `d + 1 ≤ V.card` is shelling completable on `V`. -/
theorem IsShifted.isShellingCompletable {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hsh : K.IsShifted V) (hKV : K ≤ PreAbstractSimplicialComplex.simplex V)
    (hV : d + 1 ≤ V.card) (hKp : K.IsPure d) : K.IsShellingCompletable V d :=
  IsVertexDecomposable.isShellingCompletable_of_card_le hKV hV hKp (hsh.isVertexDecomposable hKp)

/-- Every pure `0`-vertex-decomposable precomplex on `V` with `d + 1 ≤ V.card` is shelling
completable on `V`. -/
theorem IsKVertexDecomposable.isShellingCompletable_zero {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ PreAbstractSimplicialComplex.simplex V) (hV : d + 1 ≤ V.card)
    (hKp : K.IsPure d) (hk : K.IsKVertexDecomposable 0) : K.IsShellingCompletable V d :=
  IsVertexDecomposable.isShellingCompletable_of_card_le hKV hV hKp
    (hKp.isKVertexDecomposable_zero_iff.mp hk)

end ShellingCompletion

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- If an abstract simplicial complex `K` is shelling completable in dimension `d`, then every
`d`-shelling order `G` of `K` extends to a `d`-shelling order of the full `d`-skeleton on `ι`. -/
theorem IsShellingCompletable.forall_isShellingOrder_extends {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hc : K.IsShellingCompletable d)
    {m₁ : ℕ} {G : Fin m₁ → Finset ι}
    (hG : PreAbstractSimplicialComplex.IsShellingOrder d G)
    (hKG : K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets G) :
    ∃ (m₂ : ℕ) (H : Fin (m₁ + m₂) → Finset ι),
      PreAbstractSimplicialComplex.IsShellingOrder d H ∧
      (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset ι)).skeleton d =
        PreAbstractSimplicialComplex.ofFacets H ∧
      ∀ i : Fin m₁, H (Fin.castAdd m₂ i) = G i :=
  PreAbstractSimplicialComplex.IsShellingCompletable.forall_isShellingOrder_extends
    ((isShellingCompletable_def K d).mp hc) hG hKG

/-- Every pure vertex-decomposable abstract simplicial complex on a finite vertex type is shelling
completable. -/
theorem IsVertexDecomposable.isShellingCompletable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hKp : K.toPreAbstractSimplicialComplex.IsPure d) (hvd : K.IsVertexDecomposable) :
    K.IsShellingCompletable d := by
  rw [isShellingCompletable_def]
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨v₀⟩⟩
  · have hbot : K.toPreAbstractSimplicialComplex = ⊥ :=
      eq_bot_iff.mpr fun σ hσ ↦ by
        obtain ⟨v, -⟩ := (K.isRelLowerSet_faces hσ).1; exact hEmpty.elim v
    have hsk :
        (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset ι)).skeleton d = ⊥ := by
      rw [Finset.univ_eq_empty, PreAbstractSimplicialComplex.simplex_empty]
      exact eq_bot_iff.mpr (PreAbstractSimplicialComplex.skeleton_le _ _)
    exact PreAbstractSimplicialComplex.isShellingCompletable_iff.mpr
      ⟨0, 0, Fin.elim0,
        PreAbstractSimplicialComplex.isShellingOrder_iff.mpr
          ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
        hsk.trans (PreAbstractSimplicialComplex.ofFacets_zero Fin.elim0).symm,
        hbot.trans (PreAbstractSimplicialComplex.ofFacets_zero _).symm⟩
  · have hKne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦
      (hbot ▸ (K.singleton_mem v₀)).elim
    have hKV : K.toPreAbstractSimplicialComplex ≤
        PreAbstractSimplicialComplex.simplex (Finset.univ : Finset ι) := by
      rw [PreAbstractSimplicialComplex.simplex_univ]; exact le_top
    exact PreAbstractSimplicialComplex.IsVertexDecomposable.isShellingCompletable
      hKV hKne hKp ((toPreAbstractSimplicialComplex_isVertexDecomposable K).mpr hvd)

end AbstractSimplicialComplex

/-! ### 3. Simon's Conjecture, Extendable Shellability on `≤ d + 3` Vertices, and TFAE -/

namespace PreAbstractSimplicialComplex

section SimonEquivalence

/-- `SimonConjectureAt n d` holds (for `d + 1 ≤ n`) iff every `d`-shellable precomplex on `Fin n`
is shelling completable. -/
theorem simonConjectureAt_iff_forall_isShellingCompletable {n d : ℕ} (hd : d + 1 ≤ n) :
    SimonConjectureAt n d ↔
      ∀ K : PreAbstractSimplicialComplex (Fin n),
        K.IsShellable d → K.IsShellingCompletable Finset.univ d := by
  constructor
  · intro hS K hK
    have hsub : K ≤ (simplex (Finset.univ : Finset (Fin n))).skeleton d := fun σ hσ ↦
      mem_skeleton.mpr ⟨mem_simplex.mpr ⟨(K.isRelLowerSet_faces hσ).1, Finset.subset_univ σ⟩,
        hK.isPure.card_le hσ⟩
    exact (simonConjectureAt_iff.mp hS).isShellingCompletable_of_le hsub hK
  · intro hall
    have hfull_shell : ((simplex (Finset.univ : Finset (Fin n))).skeleton d).IsShellable d :=
      (isShellingCompletable_of_isFullOn (isFullOn_iff.mpr rfl)
        (by simpa using hd)).isShellable
    refine simonConjectureAt_iff.mpr (isExtendablyShellable_iff.mpr
      ⟨hfull_shell, fun m₁ F hF _ ↦ ?_⟩)
    exact IsShellingCompletable.forall_isShellingOrder_extends
      (hall (ofFacets F) (isShellable_iff.mpr ⟨m₁, F, hF, rfl⟩)) hF rfl

/-- Simon's Conjecture holds iff every `d`-shellable precomplex on `Fin n` (`d + 1 ≤ n`) is
shelling completable. -/
theorem simonConjecture_iff_forall_isShellingCompletable :
    SimonConjecture ↔
      ∀ (n d : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
        d + 1 ≤ n → K.IsShellable d → K.IsShellingCompletable Finset.univ d := by
  rw [simonConjecture_def]
  exact ⟨fun h n d K hd hK ↦ (simonConjectureAt_iff_forall_isShellingCompletable hd).mp (h n d hd)
      K hK,
    fun h n d hd ↦ (simonConjectureAt_iff_forall_isShellingCompletable hd).mpr (h n d · hd)⟩

/-- Nonvoid variant of the shelling-completability equivalence for Simon's Conjecture. -/
theorem simonConjecture_iff_forall_ne_bot_isShellingCompletable :
    SimonConjecture ↔
      ∀ (n d : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
        d + 1 ≤ n → K ≠ ⊥ → K.IsShellable d → K.IsShellingCompletable Finset.univ d := by
  rw [simonConjecture_iff_forall_isShellingCompletable]
  refine ⟨fun h n d K hd _ hK ↦ h n d K hd hK, fun h n d K hd hK ↦ ?_⟩
  by_cases hKne : K = ⊥
  · subst hKne
    exact IsVertexDecomposable.isShellingCompletable_of_card_le bot_le
      (by simpa using hd) (isPure_iff.mpr fun _ hσ ↦ hσ.elim) isVertexDecomposable_bot
  · exact h n d K hd hKne hK

end SimonEquivalence

section ExtendableFewVertices

private lemma isExtendablyShellable_of_forall_erase {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hfin : K.faces.Finite)
    (hpure : K.IsPure d) (hshell : K.IsShellable d)
    (hadj : ∀ ⦃A B : Finset ι⦄, A ∈ K → B ∈ K → A.card = d + 1 → B.card = d + 1 → A ≠ B →
      ∃ x ∈ B, A ∩ B = B.erase x) :
    K.IsExtendablyShellable d := by
  refine isExtendablyShellable_iff.mpr ⟨hshell, fun m₁ F hF hsubK ↦ ?_⟩
  have hFc := (isShellingOrder_iff.mp hF).1
  let facets : Finset (Finset ι) := hfin.toFinset.filter fun τ ↦ τ.card = d + 1
  let missing : Finset (Finset ι) := facets.filter fun τ ↦ ∀ i : Fin m₁, F i ≠ τ
  let e : Fin missing.card ≃ missing := (Fintype.equivFinOfCardEq (Fintype.card_coe missing)).symm
  let F₂ : Fin missing.card → Finset ι := fun j ↦ (e j).val
  let G : Fin (m₁ + missing.card) → Finset ι := concatFacetsSE F F₂
  have hF₂card : ∀ j : Fin missing.card, (F₂ j).card = d + 1 := fun j ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (e j).prop).1).2
  have hF₂mem : ∀ j : Fin missing.card, F₂ j ∈ K := fun j ↦
    hfin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (e j).prop).1).1
  have hGmem : ∀ j : Fin (m₁ + missing.card), G j ∈ K := fun j ↦ by
    by_cases hj : j.val < m₁
    · dsimp only [G]; rw [concatFacetsSE_of_lt _ _ hj]
      exact hsubK (mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hFc ⟨j.val, hj⟩]; omega), ⟨j.val, hj⟩, Finset.Subset.rfl⟩)
    · dsimp only [G]; rw [concatFacetsSE_of_not_lt _ _ hj]
      exact hF₂mem ⟨j.val - m₁, by omega⟩
  have hG_shell : IsShellingOrder d G := by
    refine isShellingOrder_concatFacetsSE hF hF₂card fun i j hij ↦ ?_
    have hGi_mem : G i ∈ K := hGmem i
    have hGi_card : (G i).card = d + 1 := by
      by_cases hi : i.val < m₁
      · dsimp only [G]; rw [concatFacetsSE_of_lt _ _ hi]; exact hFc ⟨i.val, hi⟩
      · dsimp only [G]; rw [concatFacetsSE_of_not_lt _ _ hi]; exact hF₂card ⟨i.val - m₁, by omega⟩
    have hne : G i ≠ F₂ j := by
      dsimp only [G]
      by_cases hi : i.val < m₁
      · rw [concatFacetsSE_of_lt _ _ hi]
        exact (Finset.mem_filter.mp (e j).prop).2 ⟨i.val, hi⟩
      · rw [concatFacetsSE_of_not_lt _ _ hi]
        intro heq
        have heidx : i.val - m₁ = j.val := congrArg Fin.val (e.injective (Subtype.ext heq))
        have : i.val < m₁ + j.val := hij; have := Nat.not_lt.mp hi; omega
    obtain ⟨x, hx, hinter⟩ := hadj hGi_mem (hF₂mem j) hGi_card (hF₂card j) hne
    exact ⟨i, x, hij, hx, Finset.Subset.rfl, hinter⟩
  refine ⟨missing.card, G, hG_shell, SetLike.ext fun σ ↦ ?_,
    fun i ↦ concatFacetsSE_castAdd F _ i⟩
  rw [mem_ofFacets_iff]
  refine ⟨fun hσ ↦ ?_, fun ⟨hσne, j, hσj⟩ ↦ (K.isRelLowerSet_faces (hGmem j)).2 hσj hσne⟩
  obtain ⟨τ, hτK, hστ, hτc⟩ := hpure.exists_coface hσ
  have hτfac : τ ∈ facets := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hτK, hτc⟩
  refine ⟨(K.isRelLowerSet_faces hσ).1, ?_⟩
  by_cases hτF : ∃ i : Fin m₁, F i = τ
  · obtain ⟨i, hi⟩ := hτF
    exact ⟨Fin.castAdd missing.card i, by
      dsimp only [G]; rw [concatFacetsSE_castAdd, hi]; exact hστ⟩
  · push Not at hτF
    exact ⟨Fin.natAdd m₁ (e.symm ⟨τ, Finset.mem_filter.mpr ⟨hτfac, hτF⟩⟩), by
      simpa [G, F₂, concatFacetsSE_natAdd] using hστ⟩

private lemma pair_eq_of_erase_erase_subset {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (hcardV : Fintype.card V = d + 3) {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hsub : (Finset.univ.erase u).erase v ⊆ (Finset.univ.erase a).erase b) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hc1 : ((Finset.univ.erase u).erase v).card = d + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV]; omega
  have hc2 : ((Finset.univ.erase a).erase b).card = d + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
  have hu : u ∉ (Finset.univ.erase a).erase b :=
    heq ▸ Finset.notMem_mono (Finset.erase_subset v _) (Finset.notMem_erase u Finset.univ)
  have hv : v ∉ (Finset.univ.erase a).erase b := heq ▸ Finset.notMem_erase v _
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hu hv
  have hu' : u = a ∨ u = b := if h : u = b then Or.inr h else Or.inl (hu h)
  have hv' : v = a ∨ v = b := if h : v = b then Or.inr h else Or.inl (hv h)
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

private lemma isExtendablyShellable_complementFacetComplex_of_isChordal
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (hcardV : Fintype.card V = d + 3) {G : SimpleGraph V} (hG : G.IsChordal) :
    G.complementFacetComplex.IsExtendablyShellable d := by
  classical
  have h3 : 3 ≤ Fintype.card V := by omega
  have hshellK : G.complementFacetComplex.IsShellable d := by
    have h := (SimpleGraph.isChordal_iff_isShellable_complementFacetComplex h3).mp hG
    rwa [hcardV, show d + 3 - 3 = d by omega] at h
  refine isExtendablyShellable_iff.mpr ⟨hshellK, fun m₁ F₀ hF₀ hsub ↦ ?_⟩
  -- Step 1: Handle the empty prefix `m₁ = 0`.
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · obtain ⟨m₂, H, hH, hKH⟩ := isShellable_iff.mp hshellK
    exact ⟨m₂, fun i ↦ H (Fin.cast (Nat.zero_add m₂) i),
      isShellingOrder_finCast hH (Nat.zero_add m₂),
      by rw [ofFacets_finCast, hKH], fun i ↦ Fin.elim0 i⟩
  -- Step 2: Represent the nonempty prefix `ofFacets F₀` as `H₀.complementFacetComplex` with
  -- `H₀` chordal and `G ≤ H₀`.
  · have hLpure : (ofFacets F₀).IsPure d := isPure_ofFacets (isShellingOrder_iff.mp hF₀).1
    have hLshell : (ofFacets F₀).IsShellable d := isShellable_iff.mpr ⟨m₁, F₀, hF₀, rfl⟩
    obtain ⟨H₀, hH₀_adj, hLH₀⟩ :=
      exists_complementFacetComplex_of_isPure_of_card_eq_add_three hcardV hLpure
    have hH₀_chordal : H₀.IsChordal :=
      (SimpleGraph.isChordal_iff_isShellable_complementFacetComplex h3).mpr
        (by rw [← hLH₀, hcardV, show d + 3 - 3 = d by omega]; exact hLshell)
    have hGH₀ : G ≤ H₀ := fun u v hGuv ↦ (hH₀_adj u v).mpr ⟨G.ne_of_adj hGuv, fun hmem ↦ by
      obtain ⟨_, a, b, hab_ne, hnGab, hsub_er⟩ :=
        SimpleGraph.mem_complementFacetComplex_iff.mp (hsub hmem)
      have hsub' : (Finset.univ.erase u).erase v ⊆ (Finset.univ.erase a).erase b := fun x hx ↦ by
        apply hsub_er; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        simp [Finset.mem_sdiff, hx.1, hx.2]
      rcases pair_eq_of_erase_erase_subset hcardV (G.ne_of_adj hGuv) hab_ne hsub' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnGab hGuv
      · exact hnGab hGuv.symm⟩
    -- Step 3: Induct on `H.edgeSet.ncard`, deleting one chordal-safe edge at a time and extending
    -- the shelling via Bruno's extension lemma.
    suffices hind : ∀ (k m : ℕ) (F : Fin m → Finset V) (H : SimpleGraph V),
        IsShellingOrder d F → ofFacets F ≤ G.complementFacetComplex →
        ofFacets F = H.complementFacetComplex → H.IsChordal → G ≤ H → H.edgeSet.ncard = k →
        ∃ (m₂ : ℕ) (Q : Fin (m + m₂) → Finset V),
          IsShellingOrder d Q ∧ G.complementFacetComplex = ofFacets Q ∧
          ∀ i : Fin m, Q (Fin.castAdd m₂ i) = F i from
      hind H₀.edgeSet.ncard m₁ F₀ H₀ hF₀ hsub hLH₀ hH₀_chordal hGH₀ rfl
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m F H hF hFK hFH hHch hGH hk
      by_cases heqGH : G = H
      · exact ⟨0, F, hF, by rw [hFH, heqGH], fun _ ↦ rfl⟩
      · obtain ⟨u, v, hHuv, hnGuv, hH'ch⟩ :=
          SimpleGraph.IsChordal.exists_deleteEdge_isChordal_of_lt hG hHch (lt_of_le_of_ne hGH heqGH)
        let H' := H.deleteEdges {s(u, v)}
        let F_new : Finset V := (Finset.univ.erase u).erase v
        have huv_ne : u ≠ v := H.ne_of_adj hHuv
        have hF_card : F_new.card = d + 1 := by
          dsimp only [F_new]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV]; omega
        have hF_memK : F_new ∈ G.complementFacetComplex :=
          SimpleGraph.mem_complementFacetComplex_iff.mpr
            ⟨Finset.card_pos.mp (by omega), u, v, huv_ne, hnGuv, Finset.Subset.rfl⟩
        have hF_notMem : F_new ∉ ofFacets F := by
          rw [hFH, SimpleGraph.mem_complementFacetComplex_iff]
          rintro ⟨_, a, b, hab_ne, hnHab, hsub_ab⟩
          rcases pair_eq_of_erase_erase_subset hcardV huv_ne hab_ne hsub_ab with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnHab hHuv
          · exact hnHab hHuv.symm
        have hsup_eq : ofFacets F ⊔ simplex F_new = H'.complementFacetComplex := by
          refine SetLike.ext fun σ ↦ ?_
          rw [mem_sup, hFH, SimpleGraph.mem_complementFacetComplex_iff,
            SimpleGraph.mem_complementFacetComplex_iff, mem_simplex]
          refine ⟨?_, fun ⟨hσne, a, b, hab_ne, hnH'ab, hsub_ab⟩ ↦ ?_⟩
          · rintro (⟨hσne, a, b, hab_ne, hnHab, hsub_ab⟩ | ⟨hσne, hσF⟩)
            · exact ⟨hσne, a, b, hab_ne,
                fun hH'ab ↦ hnHab (SimpleGraph.deleteEdges_le {s(u, v)} hH'ab), hsub_ab⟩
            · exact ⟨hσne, u, v, huv_ne,
                fun hH'uv ↦ (SimpleGraph.deleteEdges_adj.mp hH'uv).2 rfl, hσF⟩
          · by_cases hnHab : H.Adj a b
            · have hsab : s(a, b) = s(u, v) := by
                by_contra hne; exact hnH'ab (SimpleGraph.deleteEdges_adj.mpr ⟨hnHab, hne⟩)
              right; refine ⟨hσne, hsub_ab.trans fun x hx ↦ ?_⟩
              rw [Sym2.eq_iff] at hsab
              simp only [F_new, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
              rcases hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
            · exact Or.inl ⟨hσne, a, b, hab_ne, hnHab, hsub_ab⟩
        have hshell' : (ofFacets F ⊔ simplex F_new).IsShellable d := by
          rw [hsup_eq]
          have h := (SimpleGraph.isChordal_iff_isShellable_complementFacetComplex h3).mp hH'ch
          rwa [hcardV, show d + 3 - 3 = d by omega] at h
        obtain ⟨hsnoc, hof_snoc⟩ :=
          IsShellingOrder.snoc_of_isShellable_sup_simplex hF rfl hF_card hF_notMem hshell'
        have hsnoc_le : ofFacets (Fin.snoc F F_new) ≤ G.complementFacetComplex := by
          rw [← hof_snoc]; exact sup_le hFK (simplex_le_iff.mpr fun _ ↦ hF_memK)
        have hGH' : G ≤ H' := fun a b hGab ↦ SimpleGraph.deleteEdges_adj.mpr ⟨hGH hGab, fun hs ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnGuv hGab
          · exact hnGuv hGab.symm⟩
        have hcard_lt : H'.edgeSet.ncard < k := by
          rw [← hk]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
            (Set.toFinite _)
          · induction e using Sym2.ind with | _ a b =>
            exact H.mem_edgeSet.mpr
              (SimpleGraph.deleteEdges_le {s(u, v)} (H'.mem_edgeSet.mp he))
          · have hmem_uv : s(u, v) ∈ H.edgeSet := H.mem_edgeSet.mpr hHuv
            rw [← heq] at hmem_uv
            exact (SimpleGraph.deleteEdges_adj.mp (H'.mem_edgeSet.mp hmem_uv)).2 rfl
        obtain ⟨m₂, Q, hQ, hQK, hQext⟩ := ih H'.edgeSet.ncard hcard_lt (m + 1)
          (Fin.snoc F F_new) H' hsnoc hsnoc_le (hof_snoc.symm.trans hsup_eq) hH'ch hGH' rfl
        exact exists_shelling_castAdd_of_snoc hQ hQK hQext

/-- Every `d`-dimensional shellable simplicial precomplex on at most `d + 3` active vertices is
extendably shellable (Culbertson–Dochtermann–Guralnik–Stiller). -/
theorem IsShellable.isExtendablyShellable_of_ncard_le_add_three {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) (hle : K.vertices.ncard ≤ d + 3) :
    K.IsExtendablyShellable d := by
  classical
  -- Step 1: Handle the empty complex `K = ⊥`.
  by_cases hbot : K = ⊥
  · subst hbot
    refine isExtendablyShellable_iff.mpr ⟨hK, fun m₁ F hF hsub ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · exact ⟨0, Fin.elim0, isShellingOrder_iff.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
        (ofFacets_zero _).symm, fun i ↦ i.elim0⟩
    · exact (hsub (mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp
        (by rw [(isShellingOrder_iff.mp hF).1 ⟨0, hm₁⟩]; omega),
        ⟨0, hm₁⟩, Finset.Subset.rfl⟩)).elim
  -- Step 2: Handle `d = 0` via pairwise singleton erasure.
  · cases d with
    | zero =>
      refine isExtendablyShellable_of_forall_erase hK.finite_faces hK.isPure hK
        fun A B _ _ hA hB hne ↦ ?_
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA
      refine ⟨b, hb ▸ Finset.mem_singleton_self b, ?_⟩
      rw [ha, hb]; ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun ⟨hza, hzb⟩ ↦ absurd (hza.symm.trans hzb) (fun h ↦ hne (by rw [ha, hb, h])),
        fun ⟨hzbne, hzb⟩ ↦ absurd hzb hzbne⟩
    -- Step 3: For `d ≥ 1`, split on `|W| ∈ {d + 1, d + 2, d + 3}` and reduce `|W| = d + 3` to
    -- the chordal complement-facet complex.
    | succ d' =>
      have hfin : K.faces.Finite := hK.finite_faces
      have hVfin : K.vertices.Finite := isFinite_iff_faces_finite.mpr hfin
      let W : Finset ι := hVfin.toFinset
      have hWcard : W.card = K.vertices.ncard := by rw [← Set.ncard_coe_finset, hVfin.coe_toFinset]
      have hsubW : ∀ σ ∈ K, σ ⊆ W := fun σ hσ x hx ↦
        hVfin.mem_toFinset.mpr (mem_vertices_of_mem hσ hx)
      obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
      obtain ⟨F₀, hF₀K, _, hF₀card⟩ := hK.isPure.exists_coface (mem_vertices.mp hv₀)
      have hF₀le : (d' + 1) + 1 ≤ W.card := by
        simpa [hF₀card] using Finset.card_le_card (hsubW F₀ hF₀K)
      rcases (by omega : W.card = (d' + 1) + 1 ∨ W.card = (d' + 1) + 2 ∨
          W.card = (d' + 1) + 3) with h1 | h2 | h3
      · have hFeq : F₀ = W := Finset.eq_of_subset_of_card_le (hsubW F₀ hF₀K) (by rw [h1, hF₀card])
        have hKsim : K = simplex W := SetLike.ext fun σ ↦ by
          rw [mem_simplex]
          exact ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, hsubW σ hσ⟩,
            fun ⟨hne, hsub⟩ ↦ (K.isRelLowerSet_faces (hFeq ▸ hF₀K)).2 hsub hne⟩
        rw [hKsim]; exact isExtendablyShellable_simplex h1
      · refine isExtendablyShellable_of_forall_erase hfin hK.isPure hK
          fun A B hAK hBK hAc hBc hne ↦ ?_
        have hAW := hsubW A hAK; have hBW := hsubW B hBK
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hAW, h2, hAc]; omega : (W \ A).card = 1)
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hBW, h2, hBc]; omega : (W \ B).card = 1)
        have hxsm := hx ▸ Finset.mem_singleton_self x
        have hysm := hy ▸ Finset.mem_singleton_self y
        have hAeq : A = W.erase x := Finset.eq_of_subset_of_card_le
          (Finset.subset_erase.mpr ⟨hAW, (Finset.mem_sdiff.mp hxsm).2⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hxsm).1, h2, hAc]; omega)
        have hBeq : B = W.erase y := Finset.eq_of_subset_of_card_le
          (Finset.subset_erase.mpr ⟨hBW, (Finset.mem_sdiff.mp hysm).2⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hysm).1, h2, hBc]; omega)
        have hxy : x ≠ y := fun h ↦ hne (by rw [hAeq, hBeq, h])
        refine ⟨x, hBeq ▸ Finset.mem_erase.mpr ⟨hxy, (Finset.mem_sdiff.mp hxsm).1⟩, ?_⟩
        ext z; simp only [Finset.mem_inter, Finset.mem_erase, hAeq, hBeq]; tauto
      · let V := K.vertices
        let _ : Fintype V := hVfin.fintype
        have hcardV : Fintype.card V = (d' + 1) + 3 := by
          rw [hWcard] at h3; simpa [Nat.card_eq_fintype_card] using h3
        let K₀ : PreAbstractSimplicialComplex V := K.comap Subtype.val
        have hK₀_map : K₀.map Subtype.val = K := by
          refine SetLike.ext fun σ ↦ ?_
          rw [mem_map_iff]
          refine ⟨fun ⟨_, hτ, h⟩ ↦ h ▸ hτ, fun hσ ↦ ?_⟩
          let τ : Finset V := σ.subtype (· ∈ V)
          have hτimg : τ.image Subtype.val = σ := by
            ext x; simp only [τ, Finset.mem_image, Finset.mem_subtype]
            exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, mem_vertices_of_mem hσ hx⟩, hx, rfl⟩⟩
          exact ⟨τ, by change τ.image Subtype.val ∈ K; rwa [hτimg], hτimg⟩
        have hK₀_shell : K₀.IsShellable (d' + 1) :=
          (isShellable_map_iff Subtype.val_injective).mp (hK₀_map ▸ hK)
        obtain ⟨G, -, hK₀G⟩ :=
          exists_complementFacetComplex_of_isPure_of_card_eq_add_three hcardV hK₀_shell.isPure
        have hG_chordal : G.IsChordal :=
          (SimpleGraph.isChordal_iff_isShellable_complementFacetComplex (by omega)).mpr
            (by rw [← hK₀G, hcardV, show (d' + 1) + 3 - 3 = d' + 1 by omega]; exact hK₀_shell)
        have hK₀_ext : K₀.IsExtendablyShellable (d' + 1) := by
          rw [hK₀G]
          exact isExtendablyShellable_complementFacetComplex_of_isChordal
            (Nat.le_add_left 1 d') hcardV hG_chordal
        refine isExtendablyShellable_iff.mpr ⟨hK, fun m₁ F hF hsub ↦ ?_⟩
        have hF_mem : ∀ i : Fin m₁, ∀ x ∈ F i, x ∈ V := fun i x hx ↦
          mem_vertices_of_mem (hsub (mem_ofFacets_iff.mpr
            ⟨Finset.card_pos.mp (by rw [(isShellingOrder_iff.mp hF).1 i]; omega),
              i, Finset.Subset.rfl⟩)) hx
        let F₀' : Fin m₁ → Finset V := fun i ↦ (F i).subtype (· ∈ V)
        have hF₀'_img : ∀ i : Fin m₁, (F₀' i).image Subtype.val = F i := fun i ↦ by
          ext x; simp only [F₀', Finset.mem_image, Finset.mem_subtype]
          exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hF_mem i x hx⟩, hx, rfl⟩⟩
        have hF₀' : IsShellingOrder (d' + 1) F₀' :=
          isShellingOrder_of_map_injective Subtype.val Subtype.val_injective
            (by simpa [hF₀'_img] using hF)
        have hsub₀ : ofFacets F₀' ≤ K₀ := fun σ hσ ↦ by
          obtain ⟨hσne, i, hσi⟩ := mem_ofFacets_iff.mp hσ
          exact mem_comap.mpr (hsub (mem_ofFacets_iff.mpr
            ⟨hσne.image _, i, hF₀'_img i ▸ Finset.image_subset_image hσi⟩))
        obtain ⟨m₂, Q, hQ, hK₀Q, hQext⟩ :=
          (isExtendablyShellable_iff.mp hK₀_ext).2 m₁ F₀' hF₀' hsub₀
        refine ⟨m₂, fun j ↦ (Q j).image Subtype.val,
          isShellingOrder_map_of_injective Subtype.val Subtype.val_injective hQ, ?_, fun i ↦ ?_⟩
        · rw [ofFacets_map_eq, ← hK₀Q, hK₀_map]
        · dsimp only; rw [hQext i, hF₀'_img i]

/-- Unconditional standard Lean axioms case of Simon's Conjecture for `n ≤ d + 3`. -/
theorem simonConjectureAt_of_le_add_three {n d : ℕ} (hd : d + 1 ≤ n) (hle : n ≤ d + 3) :
    SimonConjectureAt n d := by
  let K := (simplex (Finset.univ : Finset (Fin n))).skeleton d
  have hshell : K.IsShellable d :=
    (isShellingCompletable_of_isFullOn (isFullOn_iff.mpr rfl) (by simpa using hd)).isShellable
  have hncard : K.vertices.ncard ≤ d + 3 := by
    have hle1 : K.vertices.ncard ≤ Fintype.card (Fin n) := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard
        (Set.subset_univ K.vertices) Set.finite_univ
    exact hle1.trans (by simpa using hle)
  exact simonConjectureAt_iff.mpr
    (IsShellable.isExtendablyShellable_of_ncard_le_add_three hshell hncard)

/-- **Four-way small-support equivalence**: for a pure `d`-dimensional precomplex `K ≤ simplex V`
with `d + 1 ≤ V.card ≤ d + 3`, shellability, vertex decomposability, shelling completability on
`V`, and extendable shellability are all equivalent. -/
theorem isShellable_tfae_of_le_card_add_three {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ simplex V) (hV : d + 1 ≤ V.card) (hKp : K.IsPure d) (hle : V.card ≤ d + 3) :
    List.TFAE
      [K.IsShellable d, K.IsVertexDecomposable, K.IsShellingCompletable V d,
        K.IsExtendablyShellable d] := by
  have hKncard : K.vertices.ncard ≤ d + 3 := by
    have hsub : K.vertices ⊆ (V : Set ι) := fun v hv ↦
      (mem_simplex.mp (hKV (mem_vertices.mp hv))).2 (Finset.mem_singleton_self v)
    exact (Set.ncard_le_ncard hsub V.finite_toSet).trans
      (by simpa [Set.ncard_coe_finset] using hle)
  tfae_have 1 → 2 := fun h ↦ h.isVertexDecomposable_of_ncard_le_add_three hKncard
  tfae_have 2 → 3 := fun h ↦ IsVertexDecomposable.isShellingCompletable_of_card_le hKV hV hKp h
  tfae_have 3 → 1 := fun h ↦ h.isShellable
  tfae_have 1 → 4 := fun h ↦ IsShellable.isExtendablyShellable_of_ncard_le_add_three h hKncard
  tfae_have 4 → 1 := fun h ↦ h.isShellable
  tfae_finish

/-- Nonvoid variant of the four-way equivalence `isShellable_tfae_of_le_card_add_three` deriving
`d + 1 ≤ V.card` from `K ≠ ⊥`. -/
theorem isShellable_tfae_of_ne_bot_of_card_le_add_three {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : Finset ι} {d : ℕ}
    (hKV : K ≤ simplex V) (hKne : K ≠ ⊥) (hKp : K.IsPure d) (hle : V.card ≤ d + 3) :
    List.TFAE
      [K.IsShellable d, K.IsVertexDecomposable, K.IsShellingCompletable V d,
        K.IsExtendablyShellable d] :=
  isShellable_tfae_of_le_card_add_three hKV (card_add_one_le_of_le_simplex hKV hKne hKp) hKp hle

end ExtendableFewVertices

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Every `d`-dimensional shellable abstract simplicial complex on a finite vertex type `V` with
`Fintype.card V ≤ d + 3` is extendably shellable. -/
theorem IsShellable.isExtendablyShellable_of_card_le_add_three {V : Type*} [Fintype V]
    {K : AbstractSimplicialComplex V} {d : ℕ}
    (hK : K.IsShellable d) (hle : Fintype.card V ≤ d + 3) :
    K.IsExtendablyShellable d := by
  rw [isExtendablyShellable_def]
  have hncard : K.toPreAbstractSimplicialComplex.vertices.ncard ≤ d + 3 := by
    have hle1 : K.toPreAbstractSimplicialComplex.vertices.ncard ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard
        (Set.subset_univ K.toPreAbstractSimplicialComplex.vertices) Set.finite_univ
    exact hle1.trans hle
  exact PreAbstractSimplicialComplex.IsShellable.isExtendablyShellable_of_ncard_le_add_three
    ((toPreAbstractSimplicialComplex_isShellable K d).mpr hK) hncard

/-- **Four-way small-support equivalence** for abstract simplicial complexes: for a pure
`d`-dimensional abstract simplicial complex `K` on a finite vertex type `V` with
`Fintype.card V ≤ d + 3`, shellability, vertex decomposability, shelling completability, and
extendable shellability are all equivalent. -/
theorem isShellable_tfae_of_card_le_add_three {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {d : ℕ}
    (hKp : K.toPreAbstractSimplicialComplex.IsPure d) (hle : Fintype.card V ≤ d + 3) :
    List.TFAE
      [K.IsShellable d, K.IsVertexDecomposable, K.IsShellingCompletable d,
        K.IsExtendablyShellable d] := by
  tfae_have 1 → 2 := fun h ↦ h.isVertexDecomposable_of_card_le_add_three hle
  tfae_have 2 → 3 := fun h ↦ IsVertexDecomposable.isShellingCompletable hKp h
  tfae_have 3 → 1 := fun h ↦
    (toPreAbstractSimplicialComplex_isShellable K d).mp
      ((isShellingCompletable_def K d).mp h).isShellable
  tfae_have 1 → 4 := fun h ↦ IsShellable.isExtendablyShellable_of_card_le_add_three h hle
  tfae_have 4 → 1 := fun h ↦
    (toPreAbstractSimplicialComplex_isShellable K d).mp
      ((isExtendablyShellable_def K d).mp h).isShellable
  tfae_finish

/-- Positive intended-domain witness for `d = 2, n = 5`: all four equivalent properties
(shellability, vertex decomposability, shelling completability, and extendable shellability) hold
simultaneously on the non-simplex `pathFiveComplementComplex`. -/
theorem isShellable_tfae_pathFiveComplementComplex :
    pathFiveComplementComplex.IsShellable 2 ∧
      pathFiveComplementComplex.IsVertexDecomposable ∧
      pathFiveComplementComplex.IsShellingCompletable 2 ∧
      pathFiveComplementComplex.IsExtendablyShellable 2 := by
  have hshell : pathFiveComplementComplex.IsShellable 2 :=
    isVertexDecomposable_of_isShellable_fin_five.1
  have hpure : pathFiveComplementComplex.toPreAbstractSimplicialComplex.IsPure 2 :=
    ((toPreAbstractSimplicialComplex_isShellable pathFiveComplementComplex 2).mpr hshell).isPure
  have htfae :=
    isShellable_tfae_of_card_le_add_three hpure (by decide : Fintype.card (Fin 5) ≤ 2 + 3)
  exact ⟨hshell, (htfae.out 1 2).mp hshell, (htfae.out 1 3).mp hshell, (htfae.out 1 4).mp hshell⟩

end AbstractSimplicialComplex
