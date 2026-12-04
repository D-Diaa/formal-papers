module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed

import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced

/-!
# Topological Connectivity of Indexed Joins of Simplicial Complexes

For a family of nonempty types $A : \mathrm{Fin}\, n \to \mathrm{Type}\, u$, the geometric
realization $|\bigast_{i < n} A(i)|$ of `TauCeti.indexedJoin A` is $(n - 2)$-connected
(`IsConnBelow (n - 1)` when `1 ≤ n`, and `IsConnBelow n` for `A : Fin (n + 1) → Type u`),
path-connected when `2 ≤ n`, and simply connected when `3 ≤ n`.

## Main declarations

- `TopologicalSpace.pathConnectedSpace_indexedJoin_realization`: path-connectedness of
  `|(TauCeti.indexedJoin A)|` for `2 ≤ n` and nonempty fibers.
- `TopologicalSpace.isConnBelow_indexedJoin_realization_succ`,
  `TopologicalSpace.isConnBelow_indexedJoin_realization`,
  `TopologicalSpace.simplyConnectedSpace_indexedJoin_realization`: `(n - 2)`-connectivity
  (`IsConnBelow (n - 1)`) and simple connectivity for `3 ≤ n`.
- Sharpness and base witnesses (`not_isConnBelow_zero_indexedJoin_finZero`,
  `isConnBelow_zero_indexedJoin_finOne_bool`, `not_isConnBelow_one_indexedJoin_finOne_bool`,
  `isConnBelow_one_indexedJoin_finTwo_bool`, `not_isConnBelow_two_indexedJoin_finTwo_bool`,
  `isConnBelow_two_indexedJoin_finThree_bool`).
-/

public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory TauCeti
open scoped unitInterval Topology.Homotopy ContinuousMap

universe u

namespace TopologicalSpace

section Helpers

private lemma sigma_snd_eq {α : Type*} {β : α → Type*} {i : α} {a b : β i}
    (h : (⟨i, a⟩ : Σ x, β x) = ⟨i, b⟩) : a = b :=
  eq_of_heq (Sigma.ext_iff.mp h).2

private lemma continuous_coord_of_realization {ι : Type*} (K : AbstractSimplicialComplex ι)
    (v : ι) : Continuous (fun x : K.Realization ↦ x.1 v) :=
  (continuous_apply v).comp (continuous_realization_coe K)

private lemma continuous_iff_coord_of_finite {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) {Z : Type*} [TopologicalSpace Z]
    {g : Z → K.Realization} :
    Continuous g ↔ ∀ v : ι, Continuous (fun z ↦ (g z).1 v) := by
  have he : Topology.IsEmbedding (fun x : K.Realization ↦ (x.1 : ι → ℝ)) :=
    (K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).isEmbedding
  rw [he.isInducing.continuous_iff]
  exact continuous_pi_iff

private lemma continuous_subtype_iff_coord_of_finite {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) {P : K.Realization → Prop} {Z : Type*}
    [TopologicalSpace Z] {g : Z → Subtype P} :
    Continuous g ↔ ∀ v : ι, Continuous (fun z ↦ (g z).1.1 v) := by
  rw [continuous_induced_rng]
  exact continuous_iff_coord_of_finite K

private lemma mem_indexedJoin_convex {n : ℕ} {A : Fin n → Type u}
    (x y : (TauCeti.indexedJoin A).Realization) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsupp : ∀ v w : Σ i, A i, ((1 - t) • x.1 + t • y.1) v ≠ 0 →
      ((1 - t) • x.1 + t • y.1) w ≠ 0 → v.1 = w.1 → v = w) :
    (1 - t) • x.1 + t • y.1 ∈ (TauCeti.indexedJoin A).standardGeometricComplex.space := by
  classical
  rw [mem_indexedJoin_realization_iff]
  refine ⟨fun v ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (Realization.nonneg _ x v))
      (mul_nonneg ht0 (Realization.nonneg _ y v)), ?_, hsupp⟩
  rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
    Finsupp.sum_smul_index (fun _ ↦ rfl), Finsupp.sum_smul_index (fun _ ↦ rfl)]
  simp only [← Finsupp.mul_sum, Realization.sum_eq_one, mul_one]
  ring

private lemma mem_indexedJoin_line_of_support_subset {n : ℕ} {A : Fin n → Type u}
    (x y : (TauCeti.indexedJoin A).Realization)
    (hsub : ∀ u : Σ i, A i, y.1 u ≠ 0 → x.1 u ≠ 0) (t : I) :
    (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ∈
      (TauCeti.indexedJoin A).standardGeometricComplex.space := by
  refine mem_indexedJoin_convex x y t.2.1 t.2.2 fun v w hv hw hvw ↦ ?_
  have hx : ∀ u, ((1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1) u ≠ 0 → x.1 u ≠ 0 := fun u hu hz ↦ by
    have hy0 : y.1 u = 0 := by by_contra hnz; exact hsub u hnz hz
    exact hu (by simp [hz, hy0])
  exact realization_support_injOn_fst x
    (Finsupp.mem_support_iff.mpr (hx v hv)) (Finsupp.mem_support_iff.mpr (hx w hw)) hvw

private lemma mem_indexedJoin_line_vertex_of_eq {n : ℕ} {A : Fin n → Type u}
    {x : (TauCeti.indexedJoin A).Realization} (i : Fin n) (a₀ : A i)
    (hx : ∀ b : A i, x.1 ⟨i, b⟩ ≠ 0 → b = a₀) (t : I) :
    (1 - (t : ℝ)) • x.1 + (t : ℝ) • ((TauCeti.indexedJoin A).vertex ⟨i, a₀⟩).1 ∈
      (TauCeti.indexedJoin A).standardGeometricComplex.space := by
  classical
  let K := TauCeti.indexedJoin A
  refine mem_indexedJoin_convex x (K.vertex ⟨i, a₀⟩) t.2.1 t.2.2 fun v w hv hw hvw ↦ ?_
  have hsingle : ∀ u : Σ j, A j, (K.vertex ⟨i, a₀⟩).1 u ≠ 0 → u = ⟨i, a₀⟩ := fun u hu ↦ by
    rw [vertex_val] at hu; by_contra hne; exact hu (Finsupp.single_eq_of_ne hne)
  have hcomp : ∀ u : Σ j, A j, ((1 - (t : ℝ)) • x.1 + (t : ℝ) • (K.vertex ⟨i, a₀⟩).1) u ≠ 0 →
      u.1 = i → u = ⟨i, a₀⟩ := fun u hu hui ↦ by
    obtain ⟨iu, bu⟩ := u; dsimp at hui; cases hui
    by_cases hba : bu = a₀
    · rw [hba]
    · have h1 : (K.vertex ⟨i, a₀⟩).1 ⟨i, bu⟩ = 0 := by
        rw [vertex_val]; exact Finsupp.single_eq_of_ne fun h ↦ hba (sigma_snd_eq h)
      have h2 : x.1 ⟨i, bu⟩ = 0 := by by_contra hnz; exact hba (hx bu hnz)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h1, h2, mul_zero,
        add_zero] at hu
      exact (hu rfl).elim
  by_cases hvi : v.1 = i
  · exact (hcomp v hv hvi).trans (hcomp w hw (hvw.symm.trans hvi)).symm
  · have hkv : (K.vertex ⟨i, a₀⟩).1 v = 0 := by
      by_contra h; exact hvi (congrArg Sigma.fst (hsingle v h))
    have hkw : (K.vertex ⟨i, a₀⟩).1 w = 0 := by
      by_contra h; exact hvi (hvw.trans (congrArg Sigma.fst (hsingle w h)))
    have hxv : x.1 v ≠ 0 := fun hz ↦ by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hz, hkv, mul_zero,
        add_zero] at hv; exact hv rfl
    have hxw : x.1 w ≠ 0 := fun hz ↦ by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hz, hkw, mul_zero,
        add_zero] at hw; exact hw rfl
    exact realization_support_injOn_fst x
      (Finsupp.mem_support_iff.mpr hxv) (Finsupp.mem_support_iff.mpr hxw) hvw

private lemma continuous_line_of_finite {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) {Z : Type*} [TopologicalSpace Z]
    {f₁ f₂ : Z → K.Realization} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hmem : ∀ p : I × Z, (1 - (p.1 : ℝ)) • (f₁ p.2).1 + (p.1 : ℝ) • (f₂ p.2).1 ∈
      K.standardGeometricComplex.space) :
    Continuous (fun p : I × Z ↦ (⟨_, hmem p⟩ : K.Realization)) := by
  rw [continuous_iff_coord_of_finite K]
  intro v
  have hc1 : Continuous (fun p : I × Z ↦ (f₁ p.2).1 v) :=
    (continuous_coord_of_realization K v).comp (hf₁.comp continuous_snd)
  have hc2 : Continuous (fun p : I × Z ↦ (f₂ p.2).1 v) :=
    (continuous_coord_of_realization K v).comp (hf₂.comp continuous_snd)
  change Continuous fun p : I × Z ↦ (1 - (p.1 : ℝ)) * (f₁ p.2).1 v + (p.1 : ℝ) * (f₂ p.2).1 v
  fun_prop

private lemma contractibleSpace_of_star_vertex {n : ℕ} {A : Fin n → Type u}
    [Finite (Σ i, A i)] {S : Set (TauCeti.indexedJoin A).Realization}
    {i : Fin n} (a₀ : A i) (hSv : (TauCeti.indexedJoin A).vertex ⟨i, a₀⟩ ∈ S)
    (hS_only : ∀ x ∈ S, ∀ b : A i, x.1 ⟨i, b⟩ ≠ 0 → b = a₀)
    (hS_conv : ∀ x (hx : x ∈ S) (t : I),
      (⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • ((TauCeti.indexedJoin A).vertex ⟨i, a₀⟩).1,
        mem_indexedJoin_line_vertex_of_eq i a₀ (hS_only x hx) t⟩ :
        (TauCeti.indexedJoin A).Realization) ∈ S) :
    ContractibleSpace S :=
  (contractible_iff_id_nullhomotopic S).mpr ⟨⟨(TauCeti.indexedJoin A).vertex ⟨i, a₀⟩, hSv⟩, ⟨⟨⟨
    fun p ↦ ⟨⟨_, mem_indexedJoin_line_vertex_of_eq i a₀ (hS_only p.2.1 p.2.2) p.1⟩,
      hS_conv p.2.1 p.2.2 p.1⟩,
    (continuous_line_of_finite (TauCeti.indexedJoin A) continuous_subtype_val continuous_const
      fun p ↦ mem_indexedJoin_line_vertex_of_eq i a₀ (hS_only p.2.1 p.2.2) p.1).subtype_mk _⟩,
    fun _ ↦ Subtype.ext (Subtype.ext (by simp)),
    fun _ ↦ Subtype.ext (Subtype.ext (by simp))⟩⟩⟩

private lemma isConnBelow_succ_iff_isNConnected {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsConnBelow (n + 1) X ↔ IsNConnected n X := by
  rw [isConnBelow_iff, isNConnected_iff]
  exact and_congr Iff.rfl ⟨fun h k hk x ↦ h x k (Nat.lt_succ_of_le hk),
    fun h x k hk ↦ h k (Nat.lt_succ_iff.mp hk) x⟩

end Helpers

section PathAndReduction

private lemma joined_of_mem_face {ι : Type*} {K : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hτ : τ ∈ K) {x y : K.Realization}
    (hx : x.1.support ⊆ τ) (hy : y.1.support ⊆ τ) : Joined x y := by
  classical
  have hxS := mem_standardSimplex_iff.mpr ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩
  have hyS := mem_standardSimplex_iff.mpr ⟨Realization.nonneg K y, Realization.sum_eq_one K y, hy⟩
  rw [← Finset.coe_image] at hxS hyS
  let bx : StandardSimplex τ := ⟨x.1, hxS⟩
  let by_ : StandardSimplex τ := ⟨y.1, hyS⟩
  have hcont : Continuous (fun t : I ↦ StandardSimplex.lineMap bx by_ t) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun v ↦ ?_
    have heq : (fun t : I ↦ (StandardSimplex.lineMap bx by_ t : ι →₀ ℝ) v) =
        fun t : I ↦ (1 - (t : ℝ)) * x.1 v + (t : ℝ) * y.1 v := by
      ext t; simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module, bx, by_]
    change Continuous (fun t : I ↦ (StandardSimplex.lineMap bx by_ t : ι →₀ ℝ) v)
    rw [heq]; fun_prop
  refine ⟨⟨⟨fun t ↦ faceInclusion K ⟨τ, hτ⟩ (StandardSimplex.lineMap bx by_ t),
    (continuous_faceInclusion K ⟨τ, hτ⟩).comp hcont⟩,
    Subtype.ext (by simp [bx]), Subtype.ext (by simp [by_])⟩⟩

/-- For `2 ≤ n` and any family `A : Fin n → Type u` of nonempty types, the geometric realization
of `TauCeti.indexedJoin A` is path-connected. -/
theorem pathConnectedSpace_indexedJoin_realization {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → Type u) [∀ i, Nonempty (A i)] :
    PathConnectedSpace (TauCeti.indexedJoin A).Realization := by
  classical
  let K := TauCeti.indexedJoin A
  let v₀ : Σ i, A i := ⟨⟨0, by omega⟩, Classical.arbitrary (A ⟨0, by omega⟩)⟩
  let v₁ : Σ i, A i := ⟨⟨1, by omega⟩, Classical.arbitrary (A ⟨1, by omega⟩)⟩
  have hjoin_pair : ∀ u w : Σ i, A i, u.1 ≠ w.1 →
      Joined (K.vertex u) (K.vertex w) := fun u w huw ↦ by
    have hface : ({u, w} : Finset (Σ i, A i)) ∈ K := by
      rw [mem_indexedJoin_iff]
      refine ⟨Finset.insert_nonempty _ _, fun p hp q hq hpq ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · exact absurd hpq huw
      · exact absurd hpq.symm huw
      · rfl
    refine joined_of_mem_face hface ?_ ?_ <;>
      simp only [support_vertex, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, true_or, or_true]
  have hto₀ : ∀ x : K.Realization, Joined x (K.vertex v₀) := fun x ↦ by
    obtain ⟨v, hv⟩ := (mem_indexedJoin_iff.mp (support_mem K x)).1
    have hxv := joined_of_mem_face (support_mem K x) Finset.Subset.rfl
      (by rw [support_vertex]; exact Finset.singleton_subset_iff.mpr hv)
    by_cases hv0 : v.1 = v₀.1
    · have h01 : v.1 ≠ v₁.1 := fun heq ↦ by
        have hval := congrArg Fin.val (hv0.symm.trans heq); simp [v₀, v₁] at hval
      exact hxv.trans ((hjoin_pair v v₁ h01).trans
        (hjoin_pair v₁ v₀ fun heq ↦ h01 (hv0.trans heq.symm)))
    · exact hxv.trans (hjoin_pair v v₀ hv0)
  refine ⟨⟨K.vertex v₀⟩, fun x y ↦ (hto₀ x).trans (hto₀ y).symm⟩

private lemma isConnBelow_indexedJoin_of_finite {m : ℕ} (hm : 1 ≤ m)
    (hfin : ∀ (B : Fin (m + 1) → Type u), (∀ i, Finite (B i)) → (∀ i, Nonempty (B i)) →
      IsConnBelow m (TauCeti.indexedJoin B).Realization)
    (A : Fin (m + 1) → Type u) [∀ i, Nonempty (A i)] :
    IsConnBelow m (TauCeti.indexedJoin A).Realization := by
  classical
  let K := TauCeti.indexedJoin A
  have hpc := pathConnectedSpace_indexedJoin_realization (by omega : 2 ≤ m + 1) A
  rw [isConnBelow_iff]
  refine ⟨hpc.nonempty, fun x k hk ↦ ⟨fun a b ↦ ?_⟩⟩
  induction a using Quotient.inductionOn with | h p₁ =>
  induction b using Quotient.inductionOn with | h p₂ =>
  let S : Set K.Realization := {x} ∪ Set.range p₁.1 ∪ Set.range p₂.1
  have hS : IsCompact S := (isCompact_singleton.union (isCompact_range p₁.1.continuous)).union
    (isCompact_range p₂.1.continuous)
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hS
  let B : Fin (m + 1) → Type u := fun i ↦
    ↥((Sigma.mk i ⁻¹' (V : Set (Σ j, A j))) ∪ {Classical.arbitrary (A i)})
  have hB_fin : ∀ i, Finite (B i) := fun i ↦
    ((V.finite_toSet.preimage fun a _ b _ h ↦ sigma_snd_eq h).union
      (Set.finite_singleton _)).to_subtype
  have hconnB := hfin B hB_fin fun i ↦ ⟨⟨Classical.arbitrary (A i), Or.inr rfl⟩⟩
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.indexedJoin B).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := fun w ↦ ⟨w.1, w.2.1⟩
      map_face' := fun τ hτ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hτ ⊢
        rw [mem_indexedJoin_iff] at hτ ⊢
        refine ⟨hτ.1.image _, ?_⟩
        intro p hp q hq heq
        simp only [Finset.mem_coe, Finset.mem_image] at hp hq
        rcases hp with ⟨w₁, hw₁, rfl⟩
        rcases hq with ⟨w₂, hw₂, rfl⟩
        exact congrArg (fun w : Σ i, B i ↦ (⟨w.1, w.2.1⟩ : Σ i, A i)) (hτ.2 hw₁ hw₂ heq) }
  have hf_inj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    have hi : i₁ = i₂ := congrArg Sigma.fst h
    cases hi
    have hb : b₁ = b₂ := Subtype.ext (sigma_snd_eq h)
    cases hb
    rfl
  let liftPoint (y : K.Realization) (hy : y ∈ S) : (TauCeti.indexedJoin B).Realization := by
    refine ⟨Finsupp.comapDomain f y.1 hf_inj.injOn, mem_indexedJoin_realization_iff.mpr ?_⟩
    have hsub : (y.1.support : Set (Σ j, A j)) ⊆ Set.range f := fun v hv ↦
      ⟨⟨v.1, ⟨v.2, Or.inl (hV y hy (Finset.mem_coe.mp hv))⟩⟩, rfl⟩
    have hmap := Finsupp.mapDomain_comapDomain f hf_inj y.1 hsub
    refine ⟨fun w ↦ Realization.nonneg K y (f w), ?_, fun w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
    · have hsum : (Finsupp.mapDomain f (Finsupp.comapDomain f y.1 hf_inj.injOn)).sum
          (fun _ r ↦ r) = (Finsupp.comapDomain f y.1 hf_inj.injOn).sum (fun _ r ↦ r) :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [← hsum, hmap]; exact Realization.sum_eq_one K y
    · exact hf_inj (realization_support_injOn_fst y
        (Finsupp.mem_support_iff.mpr hw₁) (Finsupp.mem_support_iff.mpr hw₂) hw)
  have hlift_map : ∀ (y : K.Realization) (hy : y ∈ S),
      f.realizationMap (liftPoint y hy) = y := fun y hy ↦ Subtype.ext <| by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    exact Finsupp.mapDomain_comapDomain f hf_inj y.1 fun v hv ↦
      ⟨⟨v.1, ⟨v.2, Or.inl (hV y hy (Finset.mem_coe.mp hv))⟩⟩, rfl⟩
  let liftLoop (p : Ω^ (Fin k) K.Realization x) (hp : Set.range p.1 ⊆ S) :
      Ω^ (Fin k) (TauCeti.indexedJoin B).Realization (liftPoint x (Or.inl (Or.inl rfl))) := by
    refine ⟨⟨fun t ↦ liftPoint (p.1 t) (hp (Set.mem_range_self t)), ?_⟩, fun t ht ↦ ?_⟩
    · have : Finite (Σ i, B i) := inferInstance
      rw [continuous_iff_coord_of_finite]; intro w
      exact (continuous_coord_of_realization K (f w)).comp p.1.continuous
    · apply Subtype.ext; ext w; change (p.1 t).1 (f w) = x.1 (f w); rw [p.2 t ht]
  let q₁ := liftLoop p₁ fun _ hz ↦ Or.inl (Or.inr hz)
  let q₂ := liftLoop p₂ fun _ hz ↦ Or.inr hz
  have hx' : f.realizationMap (liftPoint x (Or.inl (Or.inl rfl))) = x :=
    hlift_map x (Or.inl (Or.inl rfl))
  have hq₁ : GenLoop.map f.realizationMap hx' q₁ = p₁ :=
    Subtype.ext ((GenLoop.coe_map f.realizationMap hx' q₁).trans
      (ContinuousMap.ext fun t ↦ hlift_map (p₁.1 t) (Or.inl (Or.inr ⟨t, rfl⟩))))
  have hq₂ : GenLoop.map f.realizationMap hx' q₂ = p₂ :=
    Subtype.ext ((GenLoop.coe_map f.realizationMap hx' q₂).trans
      (ContinuousMap.ext fun t ↦ hlift_map (p₂.1 t) (Or.inr ⟨t, rfl⟩)))
  have hsubB := ((isConnBelow_iff m _).mp hconnB).2 (liftPoint x (Or.inl (Or.inl rfl))) k hk
  have hmap_eq := congrArg (HomotopyGroup.map f.realizationMap hx') (hsubB.elim (⟦q₁⟧) (⟦q₂⟧))
  rwa [HomotopyGroup.map_mk, HomotopyGroup.map_mk, hq₁, hq₂] at hmap_eq

end PathAndReduction

section WhiteheadBridge

private lemma simplyConnected_and_homology_of_isConnBelow_succ {k : ℕ} {Z : Type u}
    [TopologicalSpace Z] (hZ : IsConnBelow (k + 1) Z) :
    PathConnectedSpace Z ∧ ∀ m ≤ k, Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) m).obj
        (TopCat.of Z)) := by
  let R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  have hZn : IsNConnected k Z := isConnBelow_succ_iff_isNConnected.mp hZ
  have hpc : PathConnectedSpace Z := hZn.pathConnectedSpace
  refine ⟨hpc, fun m hm ↦ ?_⟩
  cases m with
  | zero => exact TauCeti.isZero_reducedSingularHomologyFunctor_zero R (TopCat.of Z)
  | succ r =>
    have hscZ : SimplyConnectedSpace Z := hZn.simplyConnectedSpace (by omega)
    have hscP : SimplyConnectedSpace PUnit.{u + 1} :=
      (IsConnBelow.of_contractibleSpace 2).simplyConnectedSpace
    let c : C(Z, PUnit.{u + 1}) := ContinuousMap.const Z PUnit.unit
    have hc : c.IsNConnected (k + 1) := isNConnected_iff_const_punit_isNConnected.mp hZn
    have hiso : IsIso
        (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) (r + 1)).obj R).map
          (TopCat.ofHom c)) :=
      ((ContinuousMap.isNConnected_iff_singularHomology c (by omega)).mp hc).1 (r + 1) (by omega)
    have hpt := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R
      (TopCat.of PUnit.{u + 1}) (Nat.succ_ne_zero r)
    exact (hpt.of_iso (asIso (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} ℤ)
      (r + 1)).obj R).map (TopCat.ofHom c)))).of_iso
      ((TauCeti.reducedSingularHomologySuccIso R r).app (TopCat.of Z))

private lemma isConnBelow_succ_of_simplyConnected_and_homology {k : ℕ} {Z : Type u}
    [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (hHom : ∀ j ≤ k + 1, Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) j).obj
        (TopCat.of Z))) :
    IsConnBelow (k + 2) Z := by
  let R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  have hscP : SimplyConnectedSpace PUnit.{u + 1} :=
    (IsConnBelow.of_contractibleSpace 2).simplyConnectedSpace
  let c : C(Z, PUnit.{u + 1}) := ContinuousMap.const Z PUnit.unit
  have hc : c.IsNConnected (k + 2) := by
    rw [ContinuousMap.isNConnected_iff_singularHomology c (by omega)]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · cases j with
      | zero =>
        obtain ⟨z₀⟩ : Nonempty Z := PathConnectedSpace.nonempty
        let sX := TauCeti.singularHomology₀Section R (X := TopCat.of Z) z₀
        let sY := TauCeti.singularHomology₀Section R (X := TopCat.of PUnit.{u + 1}) (c z₀)
        have hsX : IsIso sX := ⟨(TopCat.of Z).singularHomology₀ε R,
          TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of Z) z₀,
          TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of Z) z₀⟩
        have hsY : IsIso sY := ⟨(TopCat.of PUnit.{u + 1}).singularHomology₀ε R,
          TauCeti.singularHomology₀Section_singularHomology₀ε R
            (X := TopCat.of PUnit.{u + 1}) (c z₀),
          TauCeti.singularHomology₀ε_singularHomology₀Section R
            (X := TopCat.of PUnit.{u + 1}) (c z₀)⟩
        have hnat : sX ≫ ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} ℤ)
            0).obj R).map (TopCat.ofHom c) = sY :=
          TauCeti.singularHomology₀Section_naturality R (TopCat.ofHom c) z₀
        have heq : ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) 0).obj
            R).map (TopCat.ofHom c) = inv sX ≫ sY := by
          rw [← hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        rw [heq]; infer_instance
      | succ r =>
        have hSrc := (hHom (r + 1) (by omega)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso R r).app (TopCat.of Z)).symm
        have hTgt := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R
          (TopCat.of PUnit.{u + 1}) (Nat.succ_ne_zero r)
        exact ⟨⟨0, hSrc.eq_of_src _ _, hTgt.eq_of_src _ _⟩⟩
    · have hTgt := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R
        (TopCat.of PUnit.{u + 1}) (Nat.succ_ne_zero (k + 1))
      exact ⟨fun g h _ ↦ hTgt.eq_of_src g h⟩
  exact isConnBelow_succ_iff_isNConnected.mpr (isNConnected_iff_const_punit_isNConnected.mpr hc)

end WhiteheadBridge

section FiniteInduction

private def joinSlice {k : ℕ} (A : Fin (k + 3) → Type u)
    (s : Finset (A (Fin.last (k + 2)))) : Set (TauCeti.indexedJoin A).Realization :=
  {x | ∀ b : A (Fin.last (k + 2)), x.1 ⟨Fin.last (k + 2), b⟩ ≠ 0 → b ∈ s}

private def joinSliceLeft {k : ℕ} (A : Fin (k + 3) → Type u)
    [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    Set (joinSlice A (insert a s)) :=
  {x | x.1.1 ⟨Fin.last (k + 2), a⟩ < 2 / 3}

private def joinSliceRight {k : ℕ} (A : Fin (k + 3) → Type u)
    [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    Set (joinSlice A (insert a s)) :=
  {x | 1 / 3 < x.1.1 ⟨Fin.last (k + 2), a⟩}

private lemma isOpen_joinSliceLeft {k : ℕ} (A : Fin (k + 3) → Type u)
    [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    IsOpen (joinSliceLeft A a s) :=
  isOpen_Iio.preimage ((continuous_coord_of_realization (TauCeti.indexedJoin A)
    ⟨Fin.last (k + 2), a⟩).comp continuous_subtype_val)

private lemma isOpen_joinSliceRight {k : ℕ} (A : Fin (k + 3) → Type u)
    [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    IsOpen (joinSliceRight A a s) :=
  isOpen_Ioi.preimage ((continuous_coord_of_realization (TauCeti.indexedJoin A)
    ⟨Fin.last (k + 2), a⟩).comp continuous_subtype_val)

private lemma joinSliceLeft_union_joinSliceRight {k : ℕ} (A : Fin (k + 3) → Type u)
    [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    joinSliceLeft A a s ∪ joinSliceRight A a s = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, joinSliceLeft, joinSliceRight,
    Set.mem_ofPred_eq]
  rcases lt_or_ge (x.1.1 ⟨Fin.last (k + 2), a⟩) (2 / 3) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

private lemma contractibleSpace_joinSlice_singleton {k : ℕ} (A : Fin (k + 3) → Type u)
    [Finite (Σ i, A i)] (a₀ : A (Fin.last (k + 2))) :
    ContractibleSpace (joinSlice A {a₀}) := by
  classical
  let K := TauCeti.indexedJoin A
  refine contractibleSpace_of_star_vertex (S := joinSlice A {a₀}) a₀ ?_ ?_ ?_
  · intro b hb
    rw [vertex_val] at hb
    have heq : (⟨Fin.last (k + 2), a₀⟩ : Σ i, A i) = ⟨Fin.last (k + 2), b⟩ := by
      by_contra hne; exact hb (Finsupp.single_eq_of_ne (Ne.symm hne))
    exact Finset.mem_singleton.mpr (sigma_snd_eq heq).symm
  · intro x hx b hb; exact Finset.mem_singleton.mp (hx b hb)
  · intro x hx t b hb
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hb
    by_cases hba : b = a₀
    · exact Finset.mem_singleton.mpr hba
    · have hx0 : x.1 ⟨Fin.last (k + 2), b⟩ = 0 :=
        not_ne_iff.mp fun hnz ↦ hba (Finset.mem_singleton.mp (hx b hnz))
      have hs0 : (K.vertex ⟨Fin.last (k + 2), a₀⟩).1 ⟨Fin.last (k + 2), b⟩ = 0 := by
        rw [vertex_val]; exact Finsupp.single_eq_of_ne fun h ↦ hba (sigma_snd_eq h)
      rw [hx0, hs0, mul_zero, mul_zero, add_zero] at hb
      exact (hb rfl).elim

private lemma contractibleSpace_joinSliceRight {k : ℕ} (A : Fin (k + 3) → Type u)
    [Finite (Σ i, A i)] [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    ContractibleSpace (joinSliceRight A a s) := by
  classical
  let K := TauCeti.indexedJoin A
  let S : Set K.Realization :=
    {x | x ∈ joinSlice A (insert a s) ∧ 1 / 3 < x.1 ⟨Fin.last (k + 2), a⟩}
  have hcS : ContractibleSpace S := by
    refine contractibleSpace_of_star_vertex (S := S) a ⟨fun b hb ↦ ?_, ?_⟩ ?_ ?_
    · rw [vertex_val] at hb
      have heq : (⟨Fin.last (k + 2), a⟩ : Σ i, A i) = ⟨Fin.last (k + 2), b⟩ := by
        by_contra hne; exact hb (Finsupp.single_eq_of_ne (Ne.symm hne))
      rw [← sigma_snd_eq heq]; exact Finset.mem_insert_self a s
    · simp only [vertex_val, Finsupp.single_eq_same]; norm_num
    · intro x hx b hb; by_contra hba
      have hne : (⟨Fin.last (k + 2), a⟩ : Σ i, A i) ≠ ⟨Fin.last (k + 2), b⟩ :=
        fun h ↦ hba (sigma_snd_eq h).symm
      exact absurd ((realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨Fin.last (k + 2), a⟩)
        (w := ⟨Fin.last (k + 2), b⟩) rfl hne).resolve_left (by linarith [hx.2])) hb
    · intro x hx t
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hb
        by_cases hba : b = a
        · rw [hba]; exact Finset.mem_insert_self a s
        · have hne : (⟨Fin.last (k + 2), a⟩ : Σ i, A i) ≠ ⟨Fin.last (k + 2), b⟩ :=
            fun h ↦ hba (sigma_snd_eq h).symm
          have hxb : x.1 ⟨Fin.last (k + 2), b⟩ = 0 :=
            (realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨Fin.last (k + 2), a⟩)
              (w := ⟨Fin.last (k + 2), b⟩) rfl hne).resolve_left (by linarith [hx.2])
          have hsb : (K.vertex ⟨Fin.last (k + 2), a⟩).1 ⟨Fin.last (k + 2), b⟩ = 0 := by
            rw [vertex_val]; exact Finsupp.single_eq_of_ne (Ne.symm hne)
          rw [hxb, hsb, mul_zero, mul_zero, add_zero] at hb
          exact (hb rfl).elim
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, vertex_val,
          Finsupp.single_eq_same, mul_one]
        have hxgt : 1 / 3 < x.1 ⟨Fin.last (k + 2), a⟩ := hx.2
        rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · have ht1' : (t : ℝ) = 1 := ht1
          rw [ht1']; norm_num
        · have hm := mul_lt_mul_of_pos_left hxgt (sub_pos.mpr ht1)
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          linarith
  let e : S ≃ₜ joinSliceRight A a s :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _,
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.symm.toHomotopyEquiv.contractibleSpace

private def joinSliceLeftHomotopyEquiv {k : ℕ} (A : Fin (k + 3) → Type u)
    [Finite (Σ i, A i)] [DecidableEq (A (Fin.last (k + 2)))]
    {a : A (Fin.last (k + 2))} {s : Finset (A (Fin.last (k + 2)))} (has : a ∉ s) :
    joinSliceLeft A a s ≃ₕ joinSlice A s := by
  classical
  let K := TauCeti.indexedJoin A
  let va : Σ i, A i := ⟨Fin.last (k + 2), a⟩
  have hdenom_pos : ∀ x : joinSliceLeft A a s, 0 < 1 - x.1.1.1 va := fun x ↦ by
    have hx : x.1.1.1 va < 2 / 3 := x.2; linarith
  have retract_mem (x : joinSliceLeft A a s) :
      (1 - x.1.1.1 va)⁻¹ • x.1.1.1.erase va ∈ K.standardGeometricComplex.space := by
    rw [mem_indexedJoin_realization_iff]
    have hd : 0 < 1 - x.1.1.1 va := hdenom_pos x
    refine ⟨fun v ↦ ?_, ?_, fun v w hv hw hvw ↦ ?_⟩
    · simp only [Finsupp.smul_apply, smul_eq_mul]
      by_cases hva : v = va
      · subst hva; simp
      · rw [Finsupp.erase_ne hva]
        exact mul_nonneg (inv_nonneg.mpr hd.le) (Realization.nonneg K x.1.1 v)
    · rw [Finsupp.sum_smul_index (fun _ ↦ rfl)]
      have hsum := Finsupp.add_sum_erase' x.1.1.1 va (fun _ r ↦ r) (fun _ ↦ rfl)
      rw [Realization.sum_eq_one] at hsum
      have her : (x.1.1.1.erase va).sum (fun _ r ↦ r) = 1 - x.1.1.1 va := by linarith
      simp only [← Finsupp.mul_sum, her, inv_mul_cancel₀ hd.ne']
    · simp only [Finsupp.smul_apply, smul_eq_mul] at hv hw
      by_cases hvv : v = va
      · subst hvv; simp at hv
      · by_cases hww : w = va
        · subst hww; simp at hw
        · rw [Finsupp.erase_ne hvv] at hv; rw [Finsupp.erase_ne hww] at hw
          exact realization_support_injOn_fst x.1.1
            (Finsupp.mem_support_iff.mpr fun hz ↦ hv (by simp [hz]))
            (Finsupp.mem_support_iff.mpr fun hz ↦ hw (by simp [hz])) hvw
  let rFun (x : joinSliceLeft A a s) : joinSlice A s := by
    refine ⟨⟨(1 - x.1.1.1 va)⁻¹ • x.1.1.1.erase va, retract_mem x⟩, fun b hb ↦ ?_⟩
    simp only [Finsupp.smul_apply, smul_eq_mul] at hb
    by_cases hba : b = a
    · have hvb : (⟨Fin.last (k + 2), b⟩ : Σ i, A i) = va := by rw [hba]
      rw [hvb, Finsupp.erase_same] at hb; simp at hb
    · have hne : (⟨Fin.last (k + 2), b⟩ : Σ i, A i) ≠ va := fun h ↦ hba (sigma_snd_eq h)
      rw [Finsupp.erase_ne hne] at hb
      exact (Finset.mem_insert.mp (x.1.2 b fun hz ↦ hb (by simp [hz]))).resolve_left hba
  have hrCont : Continuous rFun := by
    rw [continuous_subtype_iff_coord_of_finite K]
    intro v
    by_cases hv : v = va
    · subst hv; simpa [rFun] using continuous_const
    · have hcd : Continuous (fun x : joinSliceLeft A a s ↦ x.1.1.1 v) :=
        (continuous_coord_of_realization K v).comp
          (continuous_subtype_val.comp continuous_subtype_val)
      have hca : Continuous (fun x : joinSliceLeft A a s ↦ x.1.1.1 va) :=
        (continuous_coord_of_realization K va).comp
          (continuous_subtype_val.comp continuous_subtype_val)
      exact (((continuous_const.sub hca).inv₀ fun x ↦ (hdenom_pos x).ne').mul hcd).congr
        fun x ↦ by simp [rFun, Finsupp.erase_ne hv]
  let r : C(joinSliceLeft A a s, joinSlice A s) := ⟨rFun, hrCont⟩
  let iFun (y : joinSlice A s) : joinSliceLeft A a s :=
    ⟨⟨y.1, fun b hb ↦ Finset.mem_insert_of_mem (y.2 b hb)⟩, by
      have hya : y.1.1 va = 0 := not_ne_iff.mp fun hnz ↦ has (y.2 a hnz)
      change y.1.1 va < 2 / 3; rw [hya]; norm_num⟩
  let i : C(joinSlice A s, joinSliceLeft A a s) :=
    ⟨iFun, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext y v
    have hya : y.1.1 va = 0 := not_ne_iff.mp fun hnz ↦ has (y.2 a hnz)
    by_cases hv : v = va
    · subst hv
      change (1 - y.1.1 va)⁻¹ * (y.1.1.erase va) va = y.1.1 va
      rw [Finsupp.erase_same, mul_zero]
      exact hya.symm
    · change (1 - y.1.1 va)⁻¹ * (y.1.1.erase va) v = y.1.1 v
      rw [Finsupp.erase_ne hv, hya, sub_zero, inv_one, one_mul]
  have hir_mem (t : I) (x : joinSliceLeft A a s) :
      (1 - (t : ℝ)) • x.1.1.1 + (t : ℝ) • (r x).1.1 ∈ K.standardGeometricComplex.space := by
    refine mem_indexedJoin_line_of_support_subset x.1.1 (r x).1 (fun u hu hz ↦ ?_) t
    by_cases huva : u = va
    · subst huva; simp [r, rFun] at hu
    · simp [r, rFun, Finsupp.erase_ne huva, hz] at hu
  have hirCont : Continuous (fun p : I × joinSliceLeft A a s ↦
      (⟨⟨⟨_, hir_mem p.1 p.2⟩, fun b hb ↦ by
        by_cases hba : b = a
        · rw [hba]; exact Finset.mem_insert_self a s
        · have hr0 : (r p.2).1.1 ⟨Fin.last (k + 2), b⟩ =
              (1 - p.2.1.1.1 va)⁻¹ * p.2.1.1.1 ⟨Fin.last (k + 2), b⟩ := by
            have hne : (⟨Fin.last (k + 2), b⟩ : Σ i, A i) ≠ va := fun h ↦ hba (sigma_snd_eq h)
            simp [r, rFun, Finsupp.erase_ne hne]
          exact p.2.1.2 b fun hz ↦ by simp [hz, hr0] at hb⟩, by
        have hra : (r p.2).1.1 va = 0 := by simp [r, rFun]
        have hxlt : p.2.1.1.1 va < 2 / 3 := p.2.2
        change (1 - (p.1 : ℝ)) * p.2.1.1.1 va + (p.1 : ℝ) * (r p.2).1.1 va < 2 / 3
        rw [hra, mul_zero, add_zero]
        nlinarith [p.1.2.1, p.1.2.2, Realization.nonneg K p.2.1.1 va]⟩ : joinSliceLeft A a s)) :=
    ((continuous_line_of_finite K (continuous_subtype_val.comp continuous_subtype_val)
      (continuous_subtype_val.comp r.continuous) fun p ↦ hir_mem p.1 p.2).subtype_mk
      _).subtype_mk _
  let H : ContinuousMap.Homotopy (ContinuousMap.id _) (i.comp r) :=
    ⟨⟨_, hirCont⟩, fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by simp))),
      fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by simp [i, iFun])))⟩
  exact ⟨r, i, ⟨H.symm⟩, hri ▸ ContinuousMap.Homotopic.refl _⟩

private def joinSliceInterHomotopyEquiv {k : ℕ} (A : Fin (k + 3) → Type u)
    [Finite (Σ i, A i)] [DecidableEq (A (Fin.last (k + 2)))]
    (a : A (Fin.last (k + 2))) (s : Finset (A (Fin.last (k + 2)))) :
    ↥(joinSliceLeft A a s ∩ joinSliceRight A a s) ≃ₕ
      (TauCeti.indexedJoin (fun i : Fin (k + 2) ↦ A i.castSucc)).Realization := by
  classical
  let K := TauCeti.indexedJoin A
  let A_init : Fin (k + 2) → Type u := fun i ↦ A i.castSucc
  let K_init := TauCeti.indexedJoin A_init
  let va : Σ i, A i := ⟨Fin.last (k + 2), a⟩
  let U := joinSliceLeft A a s ∩ joinSliceRight A a s
  let rx (x : ↥U) : K.Realization := x.1.1
  have hrxCont : Continuous rx := continuous_subtype_val.comp continuous_subtype_val
  let ι_init : PreAbstractSimplicialComplex.SimplicialMap
      K_init.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := fun w ↦ ⟨w.1.castSucc, w.2⟩
      map_face' := fun τ hτ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hτ ⊢
        rw [mem_indexedJoin_iff] at hτ ⊢
        refine ⟨hτ.1.image _, ?_⟩
        intro p hp q hq heq
        simp only [Finset.mem_coe, Finset.mem_image] at hp hq
        rcases hp with ⟨w₁, hw₁, rfl⟩
        rcases hq with ⟨w₂, hw₂, rfl⟩
        have heqw := hτ.2 hw₁ hw₂ (Fin.castSucc_injective (k + 2) heq)
        exact congrArg (fun w : Σ i, A_init i ↦ (⟨w.1.castSucc, w.2⟩ : Σ i, A i)) heqw }
  have hι_inj : Function.Injective ι_init := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    have hi : i₁ = i₂ := Fin.castSucc_injective (k + 2) (congrArg Sigma.fst h)
    cases hi
    change (⟨i₁.castSucc, b₁⟩ : Σ i, A i) = ⟨i₁.castSucc, b₂⟩ at h
    have hb : b₁ = b₂ := sigma_snd_eq (β := A) h
    cases hb
    rfl
  have : Finite (Σ i : Fin (k + 2), A_init i) := Finite.of_injective ι_init hι_inj
  have hι_ne : ∀ w, ι_init w ≠ va := fun w h ↦ Fin.castSucc_ne_last w.1 (congrArg Sigma.fst h)
  have hι_last : ∀ (z : K_init.Realization) (b : A (Fin.last (k + 2))),
      (ι_init.realizationMap z).1 ⟨Fin.last (k + 2), b⟩ = 0 := fun z b ↦ by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ ↦
      Fin.castSucc_ne_last w.1 (congrArg Sigma.fst hw)
  have hdenom_pos : ∀ x : ↥U, 0 < 1 - (rx x).1 va := fun x ↦ by
    have hx : (rx x).1 va < 2 / 3 := x.2.1; linarith
  have hxa_pos : ∀ x : ↥U, 0 < (rx x).1 va := fun x ↦ by
    have hx : 1 / 3 < (rx x).1 va := x.2.2; linarith
  have hx_last_zero : ∀ (x : ↥U) (b : A (Fin.last (k + 2))),
      b ≠ a → (rx x).1 ⟨Fin.last (k + 2), b⟩ = 0 := fun x b hba ↦
    (realization_apply_eq_zero_of_fst_eq (x := rx x) (v := va) (w := ⟨Fin.last (k + 2), b⟩)
      rfl (fun h ↦ hba (sigma_snd_eq h).symm)).resolve_left (hxa_pos x).ne'
  have f_mem (x : ↥U) :
      (1 - (rx x).1 va)⁻¹ • Finsupp.comapDomain ι_init (rx x).1 hι_inj.injOn ∈
        K_init.standardGeometricComplex.space := by
    rw [mem_indexedJoin_realization_iff]
    have hd : 0 < 1 - (rx x).1 va := hdenom_pos x
    refine ⟨fun w ↦ mul_nonneg (inv_nonneg.mpr hd.le) (Realization.nonneg K (rx x) (ι_init w)),
      ?_, fun w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
    · have hcomap : Finsupp.comapDomain ι_init (rx x).1 hι_inj.injOn =
          Finsupp.comapDomain ι_init ((rx x).1.erase va) hι_inj.injOn := by
        ext w; simp [Finsupp.comapDomain_apply, Finsupp.erase_ne (hι_ne w)]
      have hsub : (((rx x).1.erase va).support : Set (Σ i, A i)) ⊆ Set.range ι_init := by
        intro v hv
        obtain ⟨hv_ne, hv_supp⟩ :=
          Finset.mem_erase.mp (Finsupp.support_erase.subset (Finset.mem_coe.mp hv))
        have hv_not_last : v.1 ≠ Fin.last (k + 2) := fun hlast ↦ by
          obtain ⟨i, b⟩ := v; dsimp at hlast; cases hlast
          exact Finsupp.mem_support_iff.mp hv_supp (hx_last_zero x b fun hba ↦ hv_ne (by rw [hba]))
        have hlt : v.1.1 < k + 2 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp v.1.2) (fun h ↦ hv_not_last (Fin.ext h))
        exact ⟨⟨⟨v.1.1, hlt⟩, v.2⟩, by obtain ⟨⟨_, _⟩, _⟩ := v; rfl⟩
      have hmap := Finsupp.mapDomain_comapDomain ι_init hι_inj _ hsub
      have hsum_er : (Finsupp.comapDomain ι_init (rx x).1 hι_inj.injOn).sum (fun _ r ↦ r) =
          1 - (rx x).1 va := by
        rw [hcomap]
        have hs1 : (Finsupp.mapDomain ι_init (Finsupp.comapDomain ι_init ((rx x).1.erase va)
            hι_inj.injOn)).sum (fun _ r ↦ r) =
            (Finsupp.comapDomain ι_init ((rx x).1.erase va) hι_inj.injOn).sum (fun _ r ↦ r) :=
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        have hadd := Finsupp.add_sum_erase' (rx x).1 va (fun _ r ↦ r) (fun _ ↦ rfl)
        rw [Realization.sum_eq_one] at hadd
        rw [← hs1, hmap]
        linarith
      rw [Finsupp.sum_smul_index (fun _ ↦ rfl)]
      simp only [← Finsupp.mul_sum, hsum_er, inv_mul_cancel₀ hd.ne']
    · simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.comapDomain_apply] at hw₁ hw₂
      exact hι_inj (realization_support_injOn_fst (rx x)
        (Finsupp.mem_support_iff.mpr fun hz ↦ hw₁ (by simp [hz]))
        (Finsupp.mem_support_iff.mpr fun hz ↦ hw₂ (by simp [hz])) (congrArg Fin.castSucc hw))
  let f : C(↥U, K_init.Realization) := ⟨fun x ↦ ⟨_, f_mem x⟩, by
    rw [continuous_iff_coord_of_finite K_init]; intro w
    have hc1 := (continuous_coord_of_realization K (ι_init w)).comp hrxCont
    have hca := (continuous_coord_of_realization K va).comp hrxCont
    change Continuous fun x ↦ (1 - (rx x).1 va)⁻¹ * (rx x).1 (ι_init w)
    exact ((continuous_const.sub hca).inv₀ fun x ↦ (hdenom_pos x).ne').mul hc1⟩
  have g_mem (z : K_init.Realization) :
      (1 - (1 / 2 : ℝ)) • (ι_init.realizationMap z).1 + (1 / 2 : ℝ) • (K.vertex va).1 ∈
        K.standardGeometricComplex.space := by
    refine mem_indexedJoin_convex (ι_init.realizationMap z) (K.vertex va) (by norm_num)
      (by norm_num) fun v w hv hw hvw ↦ ?_
    have hkv : ∀ u, (K.vertex va).1 u ≠ 0 → u = va := fun u hu ↦ by
      rw [vertex_val] at hu; by_contra hne; exact hu (Finsupp.single_eq_of_ne hne)
    by_cases hv_last : v.1 = Fin.last (k + 2)
    · obtain ⟨iv, bv⟩ := v; obtain ⟨iw, bw⟩ := w
      have hw_last : iw = Fin.last (k + 2) := hvw.symm.trans hv_last
      dsimp at hv_last hw_last; cases hv_last; cases hw_last
      exact (hkv _ fun hz ↦ hv (by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hι_last z bv,
          mul_zero, zero_add, hz])).trans
        (hkv _ fun hz ↦ hw (by
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hι_last z bw,
            mul_zero, zero_add, hz])).symm
    · have hw_nlast : w.1 ≠ Fin.last (k + 2) := fun h ↦ hv_last (hvw.trans h)
      have hv0 : (K.vertex va).1 v = 0 := by
        by_contra h; exact hv_last (congrArg Sigma.fst (hkv v h))
      have hw0 : (K.vertex va).1 w = 0 := by
        by_contra h; exact hw_nlast (congrArg Sigma.fst (hkv w h))
      exact realization_support_injOn_fst (ι_init.realizationMap z)
        (Finsupp.mem_support_iff.mpr fun hz ↦ hv (by
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hz, hv0,
            mul_zero, add_zero]))
        (Finsupp.mem_support_iff.mpr fun hz ↦ hw (by
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hz, hw0,
            mul_zero, add_zero])) hvw
  let gFun (z : K_init.Realization) : ↥U :=
    ⟨⟨⟨_, g_mem z⟩, fun b hb ↦ by
      by_cases hba : b = a
      · rw [hba]; exact Finset.mem_insert_self a s
      · have hv0 : (K.vertex va).1 ⟨Fin.last (k + 2), b⟩ = 0 := by
          rw [vertex_val]; exact Finsupp.single_eq_of_ne fun h ↦ hba (sigma_snd_eq h)
        change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap z).1 ⟨Fin.last (k + 2), b⟩ +
          (1 / 2 : ℝ) * (K.vertex va).1 ⟨Fin.last (k + 2), b⟩ ≠ 0 at hb
        rw [hι_last z b, hv0] at hb
        norm_num at hb⟩, by
      change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap z).1 va +
        (1 / 2 : ℝ) * (K.vertex va).1 va < 2 / 3
      rw [hι_last z a, vertex_val, Finsupp.single_eq_same]; norm_num, by
      change 1 / 3 < (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap z).1 va +
        (1 / 2 : ℝ) * (K.vertex va).1 va
      rw [hι_last z a, vertex_val, Finsupp.single_eq_same]; norm_num⟩
  let g : C(K_init.Realization, ↥U) := ⟨gFun, Continuous.subtype_mk (by
    rw [continuous_subtype_iff_coord_of_finite K]; intro v
    have hc1 := (continuous_coord_of_realization K v).comp ι_init.realizationMap.continuous
    change Continuous fun z : K_init.Realization ↦
      (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap z).1 v + (1 / 2 : ℝ) * (K.vertex va).1 v
    fun_prop) _⟩
  have hfg : f.comp g = ContinuousMap.id _ := by
    ext z w
    have hga : (rx (g z)).1 va = 1 / 2 := by
      change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap z).1 va +
        (1 / 2 : ℝ) * (K.vertex va).1 va = 1 / 2
      rw [hι_last z a, vertex_val, Finsupp.single_eq_same]; norm_num
    have hgw : (rx (g z)).1 (ι_init w) = (1 / 2 : ℝ) * z.1 w := by
      have hsing : (K.vertex va).1 (ι_init w) = 0 := by
        rw [vertex_val]; exact Finsupp.single_eq_of_ne (hι_ne w)
      have hmap : (ι_init.realizationMap z).1 (ι_init w) = z.1 w := by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
        exact Finsupp.mapDomain_apply_of_injective hι_inj z.1 w
      change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap z).1 (ι_init w) +
        (1 / 2 : ℝ) * (K.vertex va).1 (ι_init w) = _
      rw [hmap, hsing]; ring
    change (1 - (rx (g z)).1 va)⁻¹ * (rx (g z)).1 (ι_init w) = z.1 w
    rw [hga, hgw]; ring
  have hgf_mem (t : I) (x : ↥U) :
      (1 - (t : ℝ)) • (rx x).1 + (t : ℝ) • (rx (g (f x))).1 ∈
        K.standardGeometricComplex.space := by
    refine mem_indexedJoin_line_of_support_subset (rx x) (rx (g (f x))) (fun u hu hz ↦ ?_) t
    obtain ⟨iu, bu⟩ := u
    revert bu hu hz
    refine Fin.lastCases (fun b hu hz' ↦ ?_) (fun j b hu hz' ↦ ?_) iu
    · by_cases hba : b = a
      · rw [hba] at hz'; exact absurd hz' (hxa_pos x).ne'
      · have hv0 : (K.vertex va).1 ⟨Fin.last (k + 2), b⟩ = 0 := by
          rw [vertex_val]; exact Finsupp.single_eq_of_ne fun h ↦ hba (sigma_snd_eq h)
        change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap (f x)).1 ⟨Fin.last (k + 2), b⟩ +
          (1 / 2 : ℝ) * (K.vertex va).1 ⟨Fin.last (k + 2), b⟩ ≠ 0 at hu
        rw [hι_last (f x) b, hv0] at hu
        norm_num at hu
    · have hsing : (K.vertex va).1 ⟨j.castSucc, b⟩ = 0 := by
        rw [vertex_val]; exact Finsupp.single_eq_of_ne (hι_ne ⟨j, b⟩)
      have hmap : (ι_init.realizationMap (f x)).1 ⟨j.castSucc, b⟩ = (f x).1 ⟨j, b⟩ := by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
        exact Finsupp.mapDomain_apply_of_injective hι_inj (f x).1 ⟨j, b⟩
      change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap (f x)).1 ⟨j.castSucc, b⟩ +
        (1 / 2 : ℝ) * (K.vertex va).1 ⟨j.castSucc, b⟩ ≠ 0 at hu
      rw [hmap, hsing] at hu
      have hfx0 : (f x).1 ⟨j, b⟩ = 0 := by
        change (1 - (rx x).1 va)⁻¹ * Finsupp.comapDomain ι_init (rx x).1 hι_inj.injOn ⟨j, b⟩ = 0
        rw [Finsupp.comapDomain_apply]
        change (1 - (rx x).1 va)⁻¹ * (rx x).1 ⟨j.castSucc, b⟩ = 0
        rw [hz', mul_zero]
      rw [hfx0] at hu
      norm_num at hu
  have hgfCont : Continuous (fun p : I × ↥U ↦
      (⟨⟨⟨_, hgf_mem p.1 p.2⟩, fun b hb ↦ by
        by_cases hba : b = a
        · rw [hba]; exact Finset.mem_insert_self a s
        · have hx0 := hx_last_zero p.2 b hba
          have hv0 : (K.vertex va).1 ⟨Fin.last (k + 2), b⟩ = 0 := by
            rw [vertex_val]; exact Finsupp.single_eq_of_ne fun h ↦ hba (sigma_snd_eq h)
          change (1 - (p.1 : ℝ)) * (rx p.2).1 ⟨Fin.last (k + 2), b⟩ +
            (p.1 : ℝ) * ((1 - (1 / 2 : ℝ)) *
              (ι_init.realizationMap (f p.2)).1 ⟨Fin.last (k + 2), b⟩ +
              (1 / 2 : ℝ) * (K.vertex va).1 ⟨Fin.last (k + 2), b⟩) ≠ 0 at hb
          rw [hx0, hι_last (f p.2) b, hv0] at hb
          norm_num at hb⟩, by
        have hga : (rx (g (f p.2))).1 va = 1 / 2 := by
          change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap (f p.2)).1 va +
            (1 / 2 : ℝ) * (K.vertex va).1 va = 1 / 2
          rw [hι_last (f p.2) a, vertex_val, Finsupp.single_eq_same]; norm_num
        have hxlt : (rx p.2).1 va < 2 / 3 := p.2.2.1
        change (1 - (p.1 : ℝ)) * (rx p.2).1 va + (p.1 : ℝ) * (rx (g (f p.2))).1 va < 2 / 3
        rw [hga]
        by_cases hp0 : (p.1 : ℝ) = 0
        · rw [hp0, sub_zero, one_mul, zero_mul, add_zero]; exact hxlt
        · have hp_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
          have hm := mul_le_mul_of_nonneg_left hxlt.le (sub_nonneg.mpr p.1.2.2)
          linarith, by
        have hga : (rx (g (f p.2))).1 va = 1 / 2 := by
          change (1 - (1 / 2 : ℝ)) * (ι_init.realizationMap (f p.2)).1 va +
            (1 / 2 : ℝ) * (K.vertex va).1 va = 1 / 2
          rw [hι_last (f p.2) a, vertex_val, Finsupp.single_eq_same]; norm_num
        have hxgt : 1 / 3 < (rx p.2).1 va := p.2.2.2
        change 1 / 3 < (1 - (p.1 : ℝ)) * (rx p.2).1 va + (p.1 : ℝ) * (rx (g (f p.2))).1 va
        rw [hga]
        by_cases hp0 : (p.1 : ℝ) = 0
        · rw [hp0, sub_zero, one_mul, zero_mul, add_zero]; exact hxgt
        · have hp_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
          have hm := mul_le_mul_of_nonneg_left hxgt.le (sub_nonneg.mpr p.1.2.2)
          linarith⟩ : ↥U)) :=
    ((continuous_line_of_finite K hrxCont (hrxCont.comp (g.continuous.comp f.continuous))
      fun p ↦ hgf_mem p.1 p.2).subtype_mk _).subtype_mk _
  let H : ContinuousMap.Homotopy (ContinuousMap.id _) (g.comp f) :=
    ⟨⟨_, hgfCont⟩, fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by dsimp [rx]; simp))),
      fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by dsimp [rx]; simp)))⟩
  exact ⟨f, g, ⟨H.symm⟩, hfg ▸ ContinuousMap.Homotopic.refl _⟩

private lemma isConnBelow_indexedJoin_finite_succ :
    ∀ (n : ℕ) (A : Fin (n + 1) → Type u),
      (∀ i, Finite (A i)) → (∀ i, Nonempty (A i)) →
      IsConnBelow n (TauCeti.indexedJoin A).Realization
  | 0, A, _, _ => by
    rw [isConnBelow_zero]; exact ⟨(TauCeti.indexedJoin A).vertex ⟨0, Classical.arbitrary (A 0)⟩⟩
  | 1, A, _, _ => by
    have hpc := pathConnectedSpace_indexedJoin_realization (le_refl 2) A
    exact (isConnBelow_one_iff _).mpr ⟨hpc.nonempty, hpc⟩
  | k + 2, A, hfin, hne => by
    classical
    let K := TauCeti.indexedJoin A
    let last := Fin.last (k + 2)
    let A_init : Fin (k + 2) → Type u := fun i ↦ A i.castSucc
    have hIH := isConnBelow_indexedJoin_finite_succ (k + 1) A_init (fun i ↦ hfin i.castSucc)
      (fun i ↦ hne i.castSucc)
    obtain ⟨_, hHom_init⟩ := simplyConnected_and_homology_of_isConnBelow_succ hIH
    let R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
    have hslice : ∀ s : Finset (A last), s.Nonempty →
        SimplyConnectedSpace (joinSlice A s) ∧ ∀ j ≤ k + 1, Limits.IsZero
          ((TauCeti.reducedSingularHomologyFunctor R j).obj (TopCat.of (joinSlice A s))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s has ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨hsc_s, hHom_s⟩ := ih hs
          let U₁ := joinSliceLeft A a s
          let U₂ := joinSliceRight A a s
          have hU₁ : IsOpen U₁ := isOpen_joinSliceLeft A a s
          have hU₂ : IsOpen U₂ := isOpen_joinSliceRight A a s
          have hcov : U₁ ∪ U₂ = Set.univ := joinSliceLeft_union_joinSliceRight A a s
          let e₁ : U₁ ≃ₕ joinSlice A s := joinSliceLeftHomotopyEquiv A has
          have hcU₂ : ContractibleSpace U₂ := contractibleSpace_joinSliceRight A a s
          let e₁₂ : ↥(U₁ ∩ U₂) ≃ₕ (TauCeti.indexedJoin A_init).Realization :=
            joinSliceInterHomotopyEquiv A a s
          have hU₁_sc : SimplyConnectedSpace U₁ := e₁.simplyConnectedSpace
          have hU₂_sc : SimplyConnectedSpace U₂ :=
            (@IsConnBelow.of_contractibleSpace _ _ hcU₂ 2).simplyConnectedSpace
          have hsc_ins : SimplyConnectedSpace (joinSlice A (insert a s)) :=
            TauCeti.simplyConnectedSpace_of_interior_union (A := U₁) (B := U₂)
              (by rw [hU₁.interior_eq, hU₂.interior_eq, hcov])
              (isPathConnected_iff_pathConnectedSpace.mpr e₁₂.symm.pathConnectedSpace)
          refine ⟨hsc_ins, fun j hj ↦ ?_⟩
          cases j with
          | zero =>
            have hpc_ins : PathConnectedSpace (joinSlice A (insert a s)) := inferInstance
            exact TauCeti.isZero_reducedSingularHomologyFunctor_zero R
              (TopCat.of (joinSlice A (insert a s)))
          | succ m =>
            have hMV := TopCat.reducedMayerVietorisIsoOfIsZero
              (Y := TopCat.of (joinSlice A (insert a s))) R hU₁ hU₂ rfl hcov
              ((hHom_s (m + 1) (by omega)).of_iso (e₁.reducedSingularHomologyIso R (m + 1)))
              (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R
                (TopCat.of U₂) (m + 1))
              ((hHom_s m (by omega)).of_iso (e₁.reducedSingularHomologyIso R m))
              (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R
                (TopCat.of U₂) m)
            have hUniv := ((hHom_init m (by omega)).of_iso
              (e₁₂.reducedSingularHomologyIso R m)).of_iso hMV
            exact hUniv.of_iso
              ((Homeomorph.Set.univ _).toHomotopyEquiv.reducedSingularHomologyIso R (m + 1)).symm
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          have hc : ContractibleSpace (joinSlice A {a}) := contractibleSpace_joinSlice_singleton A a
          exact ⟨(@IsConnBelow.of_contractibleSpace _ _ hc 2).simplyConnectedSpace,
            fun j _ ↦ TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R
              (TopCat.of (joinSlice A {a})) j⟩
    let _ : Fintype (A last) := Fintype.ofFinite (A last)
    obtain ⟨hsc_univ, hHom_univ⟩ :=
      hslice Finset.univ ⟨Classical.arbitrary (A last), Finset.mem_univ _⟩
    have huniv_eq : joinSlice A (Finset.univ : Finset (A last)) = Set.univ :=
      Set.eq_univ_of_forall fun _ b _ ↦ Finset.mem_univ b
    let eUniv : joinSlice A (Finset.univ : Finset (A last)) ≃ₜ K.Realization :=
      (Homeomorph.setCongr huniv_eq).trans (Homeomorph.Set.univ K.Realization)
    have hscX : SimplyConnectedSpace K.Realization :=
      eUniv.symm.toHomotopyEquiv.simplyConnectedSpace
    exact isConnBelow_succ_of_simplyConnected_and_homology fun j hj ↦
      (hHom_univ j hj).of_iso (eUniv.toHomotopyEquiv.reducedSingularHomologyIso R j).symm

end FiniteInduction

section MainTheorems

/-- For any `n : ℕ` and family `A : Fin (n + 1) → Type u` of nonempty types, the geometric
realization of `TauCeti.indexedJoin A` is `(n - 1)`-connected (`IsConnBelow n`). -/
theorem isConnBelow_indexedJoin_realization_succ {n : ℕ} (A : Fin (n + 1) → Type u)
    [∀ i, Nonempty (A i)] :
    IsConnBelow n (TauCeti.indexedJoin A).Realization := by
  cases n with
  | zero =>
    rw [isConnBelow_zero]; exact ⟨(TauCeti.indexedJoin A).vertex ⟨0, Classical.arbitrary (A 0)⟩⟩
  | succ m =>
    exact isConnBelow_indexedJoin_of_finite (by omega)
      (fun B _ _ ↦ isConnBelow_indexedJoin_finite_succ (m + 1) B inferInstance inferInstance) A

/-- For `1 ≤ n` and any family `A : Fin n → Type u` of nonempty types, the geometric realization of
`TauCeti.indexedJoin A` is `(n - 2)`-connected (`IsConnBelow (n - 1)`). -/
theorem isConnBelow_indexedJoin_realization {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Type u)
    [∀ i, Nonempty (A i)] :
    IsConnBelow (n - 1) (TauCeti.indexedJoin A).Realization := by
  cases n with
  | zero => omega
  | succ m => simpa only [Nat.add_sub_cancel] using isConnBelow_indexedJoin_realization_succ A

/-- For `3 ≤ n` and any family `A : Fin n → Type u` of nonempty types, the geometric realization of
`TauCeti.indexedJoin A` is simply connected. -/
theorem simplyConnectedSpace_indexedJoin_realization {n : ℕ} (hn : 3 ≤ n) (A : Fin n → Type u)
    [∀ i, Nonempty (A i)] :
    SimplyConnectedSpace (TauCeti.indexedJoin A).Realization :=
  ((isConnBelow_indexedJoin_realization (by omega) A).mono
    (by omega : 2 ≤ n - 1)).simplyConnectedSpace

end MainTheorems

section Witnesses

/-- Sharpness for `n = 0`: the realization of the empty join over `Fin 0` is empty and hence not
`IsConnBelow 0`. -/
theorem not_isConnBelow_zero_indexedJoin_finZero (A : Fin 0 → Type u) :
    ¬ IsConnBelow 0 (TauCeti.indexedJoin A).Realization := by
  rw [isConnBelow_zero]; rintro ⟨x⟩
  obtain ⟨v, -⟩ := (mem_indexedJoin_iff.mp (support_mem _ x)).1
  exact Fin.elim0 v.1

/-- Positive base witness for `n = 1`: the `0`-sphere `S⁰` realized as the `Fin 1` join of `Bool`
is `IsConnBelow 0` (nonempty). -/
theorem isConnBelow_zero_indexedJoin_finOne_bool :
    IsConnBelow 0 (TauCeti.indexedJoin (fun _ : Fin 1 ↦ Bool)).Realization :=
  isConnBelow_indexedJoin_realization_succ (fun _ : Fin 1 ↦ Bool)

/-- Sharpness for `n = 1`: the `Fin 1` join of `Bool` is disconnected (`¬ IsConnBelow 1`). -/
theorem not_isConnBelow_one_indexedJoin_finOne_bool :
    ¬ IsConnBelow 1 (TauCeti.indexedJoin (fun _ : Fin 1 ↦ Bool)).Realization := by
  rw [isConnBelow_one_iff]; rintro ⟨_, hpc⟩
  let K := TauCeti.indexedJoin (fun _ : Fin 1 ↦ Bool)
  let φ : K.Realization → ℝ := fun x ↦ x.1 ⟨0, true⟩
  have hφ : Continuous φ := continuous_coord_of_realization K ⟨0, true⟩
  let U : Set K.Realization := {x | φ x < 1 / 2}
  let V : Set K.Realization := {x | 1 / 2 < φ x}
  have hUV : Disjoint U V := Set.disjoint_left.mpr fun x hxU hxV ↦ by
    change φ x < 1 / 2 at hxU; change 1 / 2 < φ x at hxV; linarith
  have hcov : ∀ x : K.Realization, x ∈ U ∪ V := fun x ↦ by
    by_cases ht : x.1 ⟨0, true⟩ = 0
    · exact Or.inl (by change x.1 ⟨0, true⟩ < 1 / 2; linarith)
    · have hf := (realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨0, true⟩)
          (w := ⟨0, false⟩) rfl (by decide)).resolve_left ht
      have hsum := Realization.sum_eq_one K x
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
      have huniv : (Finset.univ : Finset (Σ _ : Fin 1, Bool)) = {⟨0, false⟩, ⟨0, true⟩} := by
        decide
      rw [huniv, Finset.sum_pair (by decide), hf, zero_add] at hsum
      exact Or.inr (by change 1 / 2 < x.1 ⟨0, true⟩; linarith)
  obtain ⟨γ⟩ := hpc.joined (K.vertex ⟨0, false⟩) (K.vertex ⟨0, true⟩)
  have hsub : Set.range γ ⊆ U :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      (isOpen_Iio.preimage hφ) (isOpen_Ioi.preimage hφ) hUV (fun x _ ↦ hcov x)
      ⟨K.vertex ⟨0, false⟩, Set.mem_range.mpr ⟨0, γ.source⟩, by
        change (K.vertex ⟨0, false⟩).1 ⟨0, true⟩ < 1 / 2; simp⟩
  have hmem : K.vertex ⟨0, true⟩ ∈ U := hsub (Set.mem_range.mpr ⟨1, γ.target⟩)
  change (K.vertex ⟨0, true⟩).1 ⟨0, true⟩ < 1 / 2 at hmem; simp at hmem; norm_num at hmem

/-- Positive witness for `n = 2`: the join `S⁰ * S⁰` realized as the `Fin 2` join of `Bool` is
path-connected (`IsConnBelow 1`). -/
theorem isConnBelow_one_indexedJoin_finTwo_bool :
    IsConnBelow 1 (TauCeti.indexedJoin (fun _ : Fin 2 ↦ Bool)).Realization :=
  isConnBelow_indexedJoin_realization_succ (fun _ : Fin 2 ↦ Bool)

private def finTwoBoolHomeomorphSphereOne :
    (TauCeti.indexedJoin (fun _ : Fin 2 ↦ Bool)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let K := TauCeti.indexedJoin (fun _ : Fin 2 ↦ Bool)
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  let ux (x : K.Realization) : ℝ := x.1 ⟨0, false⟩ - x.1 ⟨0, true⟩
  let vx (x : K.Realization) : ℝ := x.1 ⟨1, false⟩ - x.1 ⟨1, true⟩
  have huv_abs : ∀ x : K.Realization, |ux x| + |vx x| = 1 := fun x ↦ by
    have hu : |ux x| = x.1 ⟨0, false⟩ + x.1 ⟨0, true⟩ := by
      rcases realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨0, false⟩) (w := ⟨0, true⟩)
          rfl (by decide) with h | h <;> simp [ux, h, abs_of_nonneg (Realization.nonneg K x _)]
    have hv : |vx x| = x.1 ⟨1, false⟩ + x.1 ⟨1, true⟩ := by
      rcases realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨1, false⟩) (w := ⟨1, true⟩)
          rfl (by decide) with h | h <;> simp [vx, h, abs_of_nonneg (Realization.nonneg K x _)]
    have hsum := Realization.sum_eq_one K x; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
    have huniv : (Finset.univ : Finset (Σ _ : Fin 2, Bool)) =
        {⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum; linarith
  let px (x : K.Realization) : EuclideanSpace ℝ (Fin 2) := E ![ux x, vx x]
  have hpx_ne : ∀ x : K.Realization, ‖px x‖ ≠ 0 := fun x h0 ↦ by
    rw [norm_eq_zero] at h0; have h0' := congrFun (congrArg E.symm h0)
    have hu0 : ux x = 0 := by simpa [px] using h0' 0
    have hv0 : vx x = 0 := by simpa [px] using h0' 1
    have h1 := huv_abs x; rw [hu0, hv0] at h1; norm_num at h1
  let fFun (x : K.Realization) : S1 := ⟨‖px x‖⁻¹ • px x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hpx_ne x)]⟩
  have hfCont : Continuous fFun := Continuous.subtype_mk (by
    have hpxCont : Continuous px := E.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_coord_of_realization K ⟨0, false⟩).sub
          (continuous_coord_of_realization K ⟨0, true⟩)
      · exact (continuous_coord_of_realization K ⟨1, false⟩).sub
          (continuous_coord_of_realization K ⟨1, true⟩))
    exact (hpxCont.norm.inv₀ hpx_ne).smul hpxCont) _
  let l1 (z : S1) : ℝ := |z.1 0| + |z.1 1|
  have hl1_pos : ∀ z : S1, 0 < l1 z := fun z ↦ by
    have hn : ‖z.1‖ = 1 := by
      have hz := z.2; rw [Metric.mem_sphere, dist_zero_right] at hz; exact hz
    have hnz : z.1 ≠ 0 := fun hz ↦ by simp [hz] at hn
    by_contra hle
    have h0 : l1 z = 0 := le_antisymm (not_lt.mp hle) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have h00 : z.1 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (z.1 0), abs_nonneg (z.1 1)])
    have h01 : z.1 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (z.1 0), abs_nonneg (z.1 1)])
    exact hnz (E.symm.injective (funext fun i ↦ by fin_cases i <;> assumption))
  let coord (z : S1) : (Σ _ : Fin 2, Bool) → ℝ
    | ⟨0, false⟩ => max (z.1 0) 0 / l1 z
    | ⟨0, true⟩ => max (-z.1 0) 0 / l1 z
    | ⟨1, false⟩ => max (z.1 1) 0 / l1 z
    | ⟨1, true⟩ => max (-z.1 1) 0 / l1 z
  have hmax_abs : ∀ r : ℝ, max r 0 + max (-r) 0 = |r| := fun r ↦ by
    rcases le_total 0 r with hr | hr <;> simp [abs_of_nonneg, abs_of_nonpos, hr]
  have hmax_pos_of_ne : ∀ r : ℝ, max r 0 ≠ 0 → 0 < r := fun r h ↦ by
    by_contra hle; exact h (max_eq_right (not_lt.mp hle))
  have g_mem (z : S1) : Finsupp.equivFunOnFinite.symm (coord z) ∈
      K.standardGeometricComplex.space := by
    rw [mem_indexedJoin_realization_iff]; have hl : 0 < l1 z := hl1_pos z
    refine ⟨fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> exact div_nonneg (le_max_right _ _) hl.le,
      ?_, fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hw₁ hw₂ hw ↦ ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have huniv : (Finset.univ : Finset (Σ _ : Fin 2, Bool)) =
          {⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩} := by decide
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [coord, ← add_div, ← add_assoc]
      rw [add_assoc (max (z.1 0) 0 + max (-z.1 0) 0), hmax_abs, hmax_abs]; exact div_self hl.ne'
    · have hi : i₁ = i₂ := hw; subst hi; fin_cases i₁ <;> cases b₁ <;> cases b₂ <;> try rfl
      all_goals
        simp only [Finsupp.coe_equivFunOnFinite_symm, coord] at hw₁ hw₂
        linarith [hmax_pos_of_ne _ (div_ne_zero_iff.mp hw₁).1,
          hmax_pos_of_ne _ (div_ne_zero_iff.mp hw₂).1]
  let gFun (z : S1) : K.Realization := ⟨_, g_mem z⟩
  have hgCont : Continuous gFun := by
    rw [continuous_iff_coord_of_finite K]; intro ⟨i, b⟩
    change Continuous (fun z : S1 ↦ coord z ⟨i, b⟩)
    have h0 : Continuous fun z : S1 ↦ z.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
    have h1 : Continuous fun z : S1 ↦ z.1 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val
    have hlCont : Continuous l1 := h0.abs.add h1.abs
    fin_cases i <;> cases b
    · exact (h0.max continuous_const).div hlCont (fun z ↦ (hl1_pos z).ne')
    · exact (h0.neg.max continuous_const).div hlCont (fun z ↦ (hl1_pos z).ne')
    · exact (h1.max continuous_const).div hlCont (fun z ↦ (hl1_pos z).ne')
    · exact (h1.neg.max continuous_const).div hlCont (fun z ↦ (hl1_pos z).ne')
  refine ⟨⟨fFun, gFun, fun x ↦ ?_, fun z ↦ ?_⟩, hfCont, hgCont⟩
  · apply Subtype.ext; ext ⟨i, b⟩
    have hnorm : 0 < ‖px x‖ := lt_of_le_of_ne (norm_nonneg _) (hpx_ne x).symm
    have hcoord0 : (fFun x).1 0 = ‖px x‖⁻¹ * ux x := by simp [fFun, px, E]
    have hcoord1 : (fFun x).1 1 = ‖px x‖⁻¹ * vx x := by simp [fFun, px, E]
    have hl : l1 (fFun x) = ‖px x‖⁻¹ := by
      simp only [l1, hcoord0, hcoord1, abs_mul, abs_of_pos (inv_pos.mpr hnorm), ← mul_add,
        huv_abs x, mul_one]
    have hmax_pos : ∀ (c r : ℝ), 0 < c → max (c * r) 0 / c = max r 0 := fun c r hc ↦ by
      by_cases hr : 0 ≤ r
      · simp [hr, mul_nonneg hc.le hr, mul_div_cancel_left₀ _ hc.ne']
      · simp [le_of_not_ge hr, mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_ge hr)]
    have hdiff : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a = 0 ∨ b = 0 →
        max (a - b) 0 = a ∧ max (-(a - b)) 0 = b :=
      fun a b ha hb h ↦ by rcases h with rfl | rfl <;> simp [ha, hb]
    have hu0 := hdiff _ _ (Realization.nonneg K x ⟨0, false⟩) (Realization.nonneg K x ⟨0, true⟩)
      (realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨0, false⟩) (w := ⟨0, true⟩)
        rfl (by decide))
    have hv0 := hdiff _ _ (Realization.nonneg K x ⟨1, false⟩) (Realization.nonneg K x ⟨1, true⟩)
      (realization_apply_eq_zero_of_fst_eq (x := x) (v := ⟨1, false⟩) (w := ⟨1, true⟩)
        rfl (by decide))
    fin_cases i <;> cases b <;>
      simp only [gFun, Finsupp.coe_equivFunOnFinite_symm, coord, hl, hcoord0, hcoord1]
    · rw [hmax_pos _ _ (inv_pos.mpr hnorm)]; exact hu0.1
    · rw [← mul_neg, hmax_pos _ _ (inv_pos.mpr hnorm)]; exact hu0.2
    · rw [hmax_pos _ _ (inv_pos.mpr hnorm)]; exact hv0.1
    · rw [← mul_neg, hmax_pos _ _ (inv_pos.mpr hnorm)]; exact hv0.2
  · apply Subtype.ext
    have hmax_sub : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r ↦ by
      rcases le_total 0 r with hr | hr <;> simp [hr]
    have hl := hl1_pos z
    have hux : ux (gFun z) = z.1 0 / l1 z := by simp [ux, gFun, coord, ← sub_div, hmax_sub]
    have hvx : vx (gFun z) = z.1 1 / l1 z := by simp [vx, gFun, coord, ← sub_div, hmax_sub]
    have hpx_eq : px (gFun z) = (l1 z)⁻¹ • z.1 := by
      apply E.symm.injective; ext i; fin_cases i <;> simp [px, E, hux, hvx, div_eq_inv_mul]
    have hnz : ‖z.1‖ = 1 := by
      have hz := z.2; rw [Metric.mem_sphere, dist_zero_right] at hz; exact hz
    simp only [fFun, hpx_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), hnz,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

/-- Sharpness for `n = 2`: `S⁰ * S⁰ ≃ₜ S¹` (`Fin 2` join of `Bool`) is not simply connected
(`¬ IsConnBelow 2`). -/
theorem not_isConnBelow_two_indexedJoin_finTwo_bool :
    ¬ IsConnBelow 2 (TauCeti.indexedJoin (fun _ : Fin 2 ↦ Bool)).Realization := by
  rw [IsConnBelow.homeomorph_iff finTwoBoolHomeomorphSphereOne 2,
    isConnBelow_succ_iff_isNConnected]
  exact not_isNConnected_succ_sphere 0

/-- Positive witness for `n = 3`: the octahedron `S⁰ * S⁰ * S⁰` (`Fin 3` join of `Bool`) is
simply connected (`IsConnBelow 2`). -/
theorem isConnBelow_two_indexedJoin_finThree_bool :
    IsConnBelow 2 (TauCeti.indexedJoin (fun _ : Fin 3 ↦ Bool)).Realization :=
  isConnBelow_indexedJoin_realization_succ (fun _ : Fin 3 ↦ Bool)

end Witnesses

end TopologicalSpace

end
