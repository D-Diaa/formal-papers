module

public import PaperLib.Topology.Algebra.Group.VectorSplitting
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Uniqueness and Invariance of the Euclidean Vector Rank

By the Pontryagin–van Kampen vector splitting theorem (`TopologicalAddGroup.exists_vectorSplitting`
and `TopologicalGroup.exists_vectorSplitting`), every locally compact Hausdorff abelian topological
group $A$ decomposes topologically as $\mathbb{R}^n \times H$, where $H \le A$ is a closed subgroup
possessing a compact open subgroup $K \le H$.

This file defines the canonical Euclidean vector rank $n(A) \in \mathbb{N}$ and proves, strictly
under standard Lean axioms, that the dimension $n$ is uniquely determined by the topological group
structure of $A$, invariant under topological group isomorphisms, additive under finite direct
products, equal to $n$ on $\mathbb{R}^n$, and equal to $0$ on any locally compact Hausdorff abelian
group possessing a compact open subgroup (in particular on every compact or discrete abelian group,
as well as on $\mathbb{Q}_p$). Both additive (`TopologicalAddGroup`) and multiplicative
(`TopologicalGroup`) formulations are provided.

## Main declarations

* `TopologicalAddGroup.vectorRank`, `TopologicalAddGroup.vectorRank_def`,
  `TopologicalAddGroup.exists_vectorSplitting_vectorRank`: the canonical Euclidean vector rank of a
  locally compact Hausdorff additive abelian topological group and its defining splitting.
* `TopologicalAddGroup.le_of_continuousAddEquiv_prod_openCompact`,
  `TopologicalAddGroup.eq_of_continuousAddEquiv_prod_openCompact`: uniqueness of the Euclidean
  dimension in any topological splitting $(\mathbb{R}^n \times H_1) \simeq
  (\mathbb{R}^m \times H_2)$ whose residual factors admit compact open subgroups.
* `TopologicalAddGroup.vectorRank_eq_of_continuousAddEquiv_prod`,
  `TopologicalAddGroup.vectorRank_congr`, `TopologicalAddGroup.vectorRank_fin_arrow_real`,
  `TopologicalAddGroup.vectorRank_real`, `TopologicalAddGroup.vectorRank_eq_zero_of_open_compact`,
  `TopologicalAddGroup.vectorRank_eq_zero_of_compactSpace`,
  `TopologicalAddGroup.vectorRank_eq_zero_of_discreteTopology`,
  `TopologicalAddGroup.vectorRank_prod`: core invariance, normalization, vanishing, and additivity
  theorems for `TopologicalAddGroup.vectorRank`.
* `TopologicalGroup.vectorRank`, `TopologicalGroup.vectorRank_def`,
  `TopologicalGroup.exists_vectorSplitting_vectorRank`,
  `TopologicalGroup.eq_of_continuousMulEquiv_prod_openCompact`,
  `TopologicalGroup.vectorRank_eq_of_continuousMulEquiv_prod`,
  `TopologicalGroup.vectorRank_congr`, `TopologicalGroup.vectorRank_eq_zero_of_open_compact`,
  `TopologicalGroup.vectorRank_eq_zero_of_compactSpace`,
  `TopologicalGroup.vectorRank_eq_zero_of_discreteTopology`,
  `TopologicalGroup.vectorRank_multiplicative_fin_arrow_real`,
  `TopologicalGroup.vectorRank_prod`, `TopologicalGroup.vectorRank_circle`: multiplicative
  counterparts in `TopologicalGroup`.
* `TopologicalAddGroup.vectorRank_int`, `TopologicalAddGroup.vectorRank_zmod`,
  `TopologicalAddGroup.vectorRank_unitAddCircle`, `TopologicalAddGroup.vectorRank_padic`,
  `TopologicalAddGroup.vectorRank_real_prod_int`,
  `TopologicalAddGroup.vectorRank_fin_two_prod_padic`: concrete witnesses across discrete, finite,
  compact connected, $p$-adic, and mixed-type locally compact abelian groups.
-/

public section

universe u v

namespace TopologicalAddGroup

/-! ### Uniqueness of the Euclidean Factor Dimension -/

/-- **One-sided dimension bound for vector splittings**: if
`((Fin n → ℝ) × H₁) ≃ₜ+ ((Fin m → ℝ) × H₂)` is a topological additive group isomorphism and `H₂`
possesses a compact open additive subgroup `K₂`, then `n ≤ m`. -/
theorem le_of_continuousAddEquiv_prod_openCompact {n m : ℕ} {H₁ : Type u} {H₂ : Type v}
    [AddGroup H₁] [TopologicalSpace H₁]
    [AddGroup H₂] [TopologicalSpace H₂] [IsTopologicalAddGroup H₂]
    (K₂ : OpenAddSubgroup H₂) [CompactSpace K₂]
    (e : ((Fin n → ℝ) × H₁) ≃ₜ+ ((Fin m → ℝ) × H₂)) :
    n ≤ m := by
  let f : (Fin n → ℝ) →+ (Fin m → ℝ) :=
    { toFun := fun x ↦ (e (x, 0)).1
      map_zero' := by
        change (e (0, (0 : H₁))).1 = 0
        rw [← Prod.zero_eq_mk, map_zero, Prod.fst_zero]
      map_add' := fun x y ↦ by
        rw [show ((x + y, (0 : H₁)) : (Fin n → ℝ) × H₁) = (x, 0) + (y, 0) by simp, map_add,
          Prod.fst_add] }
  have hf_cont : Continuous f :=
    continuous_fst.comp (e.continuous.comp (continuous_id.prodMk continuous_const))
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := f.toRealLinearMap hf_cont
  have hL_inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun x hx ↦ ?_
    have hK₂_set : IsCompact (K₂ : Set H₂) := isCompact_iff_compactSpace.mpr ‹CompactSpace K₂›
    let S : Set ((Fin m → ℝ) × H₂) := ({0} : Set (Fin m → ℝ)) ×ˢ (K₂ : Set H₂)
    have hS_comp : IsCompact S := isCompact_singleton.prod hK₂_set
    have hT_comp : IsCompact (Prod.fst '' (e.symm '' S)) :=
      (hS_comp.image e.symm.continuous).image continuous_fst
    have hmem_S : ∀ t : ℝ, e (t • x, 0) ∈ S := by
      intro t
      refine ⟨?_, ?_⟩
      · change (e (t • x, 0)).1 = 0
        calc
          (e (t • x, 0)).1 = L (t • x) := rfl
          _ = t • L x := map_smul L t x
          _ = 0 := by rw [hx, smul_zero]
      · let g : ℝ → H₂ := fun s ↦ (e (s • x, 0)).2
        have hg_cont : Continuous g :=
          continuous_snd.comp
            (e.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const))
        have hg_clopen : IsClopen (g ⁻¹' (K₂ : Set H₂)) := K₂.isClopen.preimage hg_cont
        have h0_mem : (0 : ℝ) ∈ g ⁻¹' (K₂ : Set H₂) := by
          change (e ((0 : ℝ) • x, (0 : H₁))).2 ∈ (K₂ : Set H₂)
          rw [zero_smul, ← Prod.zero_eq_mk, map_zero, Prod.snd_zero]
          exact K₂.zero_mem
        have h_univ : g ⁻¹' (K₂ : Set H₂) = Set.univ :=
          (isClopen_iff.mp hg_clopen).resolve_left fun h ↦ Set.notMem_empty (0 : ℝ) (h ▸ h0_mem)
        have ht : t ∈ g ⁻¹' (K₂ : Set H₂) := by rw [h_univ]; trivial
        exact ht
    have hmem_T : ∀ t : ℝ, t • x ∈ Prod.fst '' (e.symm '' S) := fun t ↦
      ⟨(t • x, 0), ⟨e (t • x, 0), hmem_S t, e.symm_apply_apply _⟩, rfl⟩
    by_contra hx_ne
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨R, hR⟩ :=
      (hT_comp.image (continuous_apply i)).isBounded.subset_closedBall 0
    let t : ℝ := (|R| + 1) / x i
    have ht_mem : (t • x) i ∈ Metric.closedBall (0 : ℝ) R :=
      hR ⟨t • x, hmem_T t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hi] at ht_mem
    linarith [le_abs_self R, le_abs_self (|R| + 1)]
  have hfin := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hL_inj
  simpa [Module.finrank_fin_fun] using hfin

/-- **Uniqueness of the Euclidean dimension in Pontryagin–van Kampen splittings**: if
`((Fin n → ℝ) × H₁) ≃ₜ+ ((Fin m → ℝ) × H₂)` where `H₁` and `H₂` possess compact open additive
subgroups `K₁` and `K₂`, then `n = m`. -/
theorem eq_of_continuousAddEquiv_prod_openCompact {n m : ℕ} {H₁ : Type u} {H₂ : Type v}
    [AddGroup H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁]
    [AddGroup H₂] [TopologicalSpace H₂] [IsTopologicalAddGroup H₂]
    (K₁ : OpenAddSubgroup H₁) [CompactSpace K₁]
    (K₂ : OpenAddSubgroup H₂) [CompactSpace K₂]
    (e : ((Fin n → ℝ) × H₁) ≃ₜ+ ((Fin m → ℝ) × H₂)) :
    n = m :=
  le_antisymm (le_of_continuousAddEquiv_prod_openCompact K₂ e)
    (le_of_continuousAddEquiv_prod_openCompact K₁ e.symm)

/-! ### Definition and Core Properties of `TopologicalAddGroup.vectorRank` -/

/-- The canonical **Euclidean vector rank** of a locally compact Hausdorff additive abelian
topological group `A`, defined as the unique `n : ℕ` such that `A ≃ₜ+ (Fin n → ℝ) × H` for a
closed additive subgroup `H ≤ A` possessing a compact open additive subgroup. -/
noncomputable def vectorRank (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] : ℕ :=
  (exists_vectorSplitting A).choose

/-- Definitional characterization of `TopologicalAddGroup.vectorRank`. -/
theorem vectorRank_def (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] :
    vectorRank A = (exists_vectorSplitting A).choose :=
  (rfl)

/-- Every locally compact Hausdorff additive abelian topological group `A` admits a Pontryagin–van
Kampen splitting `A ≃ₜ+ (Fin (vectorRank A) → ℝ) × H` with a closed subgroup `H ≤ A` containing a
compact open additive subgroup `K : OpenAddSubgroup H`. -/
theorem exists_vectorSplitting_vectorRank (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] :
    ∃ (H : AddSubgroup A) (K : OpenAddSubgroup H),
      IsClosed (H : Set A) ∧ CompactSpace K ∧
        Nonempty (A ≃ₜ+ (Fin (vectorRank A) → ℝ) × H) :=
  (exists_vectorSplitting A).choose_spec

/-- Any topological additive splitting `A ≃ₜ+ (Fin m → ℝ) × H` whose residual factor `H` has a
compact open additive subgroup determines `vectorRank A = m`. -/
theorem vectorRank_eq_of_continuousAddEquiv_prod {A : Type u} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]
    {H : Type v} [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    {m : ℕ} (K : OpenAddSubgroup H) [CompactSpace K]
    (e : A ≃ₜ+ (Fin m → ℝ) × H) :
    vectorRank A = m := by
  obtain ⟨H₀, K₀, _, _, ⟨e₀⟩⟩ := exists_vectorSplitting_vectorRank A
  exact eq_of_continuousAddEquiv_prod_openCompact K₀ K (e₀.symm.trans e)

/-- **Topological-isomorphism invariance of `vectorRank`**: topologically isomorphic locally compact
Hausdorff additive abelian groups have the same Euclidean vector rank. -/
theorem vectorRank_congr {A : Type u} {B : Type v}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [LocallyCompactSpace B] [T2Space B]
    (e : A ≃ₜ+ B) :
    vectorRank A = vectorRank B := by
  obtain ⟨H, K, _, _, ⟨eB⟩⟩ := exists_vectorSplitting_vectorRank B
  exact vectorRank_eq_of_continuousAddEquiv_prod K (e.trans eB)

/-- The Euclidean vector rank of `Fin n → ℝ` is `n`. -/
@[simp]
theorem vectorRank_fin_arrow_real (n : ℕ) : vectorRank (Fin n → ℝ) = n := by
  let e : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) × Unit :=
    { toFun := fun x ↦ (x, ())
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  exact vectorRank_eq_of_continuousAddEquiv_prod (⊤ : OpenAddSubgroup Unit) e

/-- The Euclidean vector rank of `ℝ` is `1`. -/
@[simp]
theorem vectorRank_real : vectorRank ℝ = 1 := by
  let e : ℝ ≃ₜ+ (Fin 1 → ℝ) :=
    { toFun := fun r _ ↦ r
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; rw [Fin.eq_zero i]
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply 0 }
  exact (vectorRank_congr e).trans (vectorRank_fin_arrow_real 1)

/-- Any locally compact Hausdorff additive abelian group possessing a compact open additive subgroup
has Euclidean vector rank `0`. -/
theorem vectorRank_eq_zero_of_open_compact {A : Type u} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]
    (K : OpenAddSubgroup A) [CompactSpace K] :
    vectorRank A = 0 := by
  let e : A ≃ₜ+ (Fin 0 → ℝ) × A :=
    { toFun := fun a ↦ (Fin.elim0, a)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }
  exact vectorRank_eq_of_continuousAddEquiv_prod K e

/-- Every compact Hausdorff additive abelian topological group has Euclidean vector rank `0`. -/
theorem vectorRank_eq_zero_of_compactSpace {A : Type u} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] :
    vectorRank A = 0 := by
  have _ : CompactSpace (⊤ : OpenAddSubgroup A) :=
    isCompact_iff_compactSpace.mp (by simpa using isCompact_univ (X := A))
  exact vectorRank_eq_zero_of_open_compact (⊤ : OpenAddSubgroup A)

/-- Every discrete additive abelian topological group has Euclidean vector rank `0`. -/
theorem vectorRank_eq_zero_of_discreteTopology {A : Type u} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DiscreteTopology A] :
    vectorRank A = 0 := by
  let K : OpenAddSubgroup A := ⟨⊥, isOpen_discrete _⟩
  have _ : Subsingleton K := ⟨fun a b ↦ Subtype.ext <|
    (AddSubgroup.mem_bot.mp a.2).trans (AddSubgroup.mem_bot.mp b.2).symm⟩
  exact vectorRank_eq_zero_of_open_compact K

private def continuousAddEquivFinSum (a b : ℕ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₜ+ (Fin (a + b) → ℝ) where
  toFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  invFun w := (fun i ↦ w (finSumFinEquiv (Sum.inl i)), fun j ↦ w (finSumFinEquiv (Sum.inr j)))
  left_inv p := Prod.ext
    (funext fun i ↦ by simp)
    (funext fun j ↦ by simp)
  right_inv w := funext fun k ↦ by
    dsimp only
    have hk' := finSumFinEquiv.apply_symm_apply k
    cases hk : finSumFinEquiv.symm k <;> rw [hk] at hk' <;> exact congrArg w hk'
  map_add' p q := funext fun k ↦ by
    cases hk : finSumFinEquiv.symm k <;> simp [hk]
  continuous_toFun := continuous_pi fun k ↦ by
    cases finSumFinEquiv.symm k with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply _).prodMk (continuous_pi fun j ↦ continuous_apply _)

/-- **Additivity of `vectorRank` under direct products**: for locally compact Hausdorff additive
abelian topological groups `A` and `B`, `vectorRank (A × B) = vectorRank A + vectorRank B`. -/
@[simp]
theorem vectorRank_prod (A : Type u) (B : Type v)
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [LocallyCompactSpace B] [T2Space B] :
    vectorRank (A × B) = vectorRank A + vectorRank B := by
  obtain ⟨HA, KA, _, _, ⟨eA⟩⟩ := exists_vectorSplitting_vectorRank A
  obtain ⟨HB, KB, _, _, ⟨eB⟩⟩ := exists_vectorSplitting_vectorRank B
  let eFin := continuousAddEquivFinSum (vectorRank A) (vectorRank B)
  let e : (A × B) ≃ₜ+ (Fin (vectorRank A + vectorRank B) → ℝ) × (HA × HB) :=
    { toFun := fun p ↦ (eFin ((eA p.1).1, (eB p.2).1), ((eA p.1).2, (eB p.2).2))
      invFun := fun q ↦
        (eA.symm ((eFin.symm q.1).1, q.2.1), eB.symm ((eFin.symm q.1).2, q.2.2))
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨w, ha, hb⟩ ↦ by simp
      map_add' := fun p q ↦ by
        refine Prod.ext ?_ ?_
        · change eFin ((eA (p.1 + q.1)).1, (eB (p.2 + q.2)).1) =
            eFin ((eA p.1).1, (eB p.2).1) + eFin ((eA q.1).1, (eB q.2).1)
          rw [map_add, map_add, Prod.fst_add, Prod.fst_add, ← map_add]
          rfl
        · simp [map_add]
      continuous_toFun :=
        (eFin.continuous.comp
          ((continuous_fst.comp (eA.continuous.comp continuous_fst)).prodMk
            (continuous_fst.comp (eB.continuous.comp continuous_snd)))).prodMk
          ((continuous_snd.comp (eA.continuous.comp continuous_fst)).prodMk
            (continuous_snd.comp (eB.continuous.comp continuous_snd)))
      continuous_invFun :=
        (eA.symm.continuous.comp
          ((continuous_fst.comp (eFin.symm.continuous.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_snd))).prodMk
          (eB.symm.continuous.comp
            ((continuous_snd.comp (eFin.symm.continuous.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))) }
  have hKA_set : IsCompact (KA : Set HA) := isCompact_iff_compactSpace.mpr ‹CompactSpace KA›
  have hKB_set : IsCompact (KB : Set HB) := isCompact_iff_compactSpace.mpr ‹CompactSpace KB›
  have _ : CompactSpace (KA.prod KB) := isCompact_iff_compactSpace.mp (hKA_set.prod hKB_set)
  exact vectorRank_eq_of_continuousAddEquiv_prod (KA.prod KB) e

/-! ### Concrete Witnesses -/

/-- The discrete integer group `ℤ` has Euclidean vector rank `0`. -/
@[simp]
theorem vectorRank_int : vectorRank ℤ = 0 :=
  vectorRank_eq_zero_of_discreteTopology

/-- Every finite cyclic group `ZMod n` (`n ≠ 0`) has Euclidean vector rank `0`. -/
@[simp]
theorem vectorRank_zmod (n : ℕ) [NeZero n] : vectorRank (ZMod n) = 0 :=
  vectorRank_eq_zero_of_compactSpace

/-- The compact connected additive circle `UnitAddCircle` has Euclidean vector rank `0`. -/
theorem vectorRank_unitAddCircle : vectorRank UnitAddCircle = 0 :=
  vectorRank_eq_zero_of_compactSpace

/-- The additive locally compact field `ℚ_[p]` has Euclidean vector rank `0`, witnessed by its
compact open additive subgroup `ℤ_[p]`. -/
@[simp]
theorem vectorRank_padic (p : ℕ) [Fact p.Prime] : vectorRank ℚ_[p] = 0 := by
  let K : OpenAddSubgroup ℚ_[p] :=
    { toAddSubgroup := (PadicInt.subring p).toAddSubgroup
      isOpen' := by
        simpa only [Subring.coe_toAddSubgroup, PadicInt.subring, Metric.closedBall,
          dist_eq_norm_sub, sub_zero] using
          IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero }
  have _ : CompactSpace K := by
    let f : ℤ_[p] → K := fun z ↦ ⟨(z : ℚ_[p]), z.2⟩
    have hf_cont : Continuous f := PadicInt.isOpenEmbedding_coe.continuous.subtype_mk _
    have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ ↦ ⟨Padic.lift x hx, rfl⟩
    exact hf_surj.compactSpace hf_cont
  exact vectorRank_eq_zero_of_open_compact K

/-- The mixed-type locally compact abelian group `ℝ × ℤ` has Euclidean vector rank `1`. -/
theorem vectorRank_real_prod_int : vectorRank (ℝ × ℤ) = 1 := by
  simp

/-- The mixed Archimedean / non-Archimedean product `(Fin 2 → ℝ) × ℚ_[p]` has Euclidean vector
rank `2`. -/
theorem vectorRank_fin_two_prod_padic (p : ℕ) [Fact p.Prime] :
    vectorRank ((Fin 2 → ℝ) × ℚ_[p]) = 2 := by
  simp

end TopologicalAddGroup

namespace TopologicalGroup

/-! ### Multiplicative Counterparts -/

private def openAddSubgroupOfOpenSubgroup {H : Type u} [Group H] [TopologicalSpace H]
    (K : OpenSubgroup H) : OpenAddSubgroup (Additive H) where
  carrier := Additive.toMul ⁻¹' (K : Set H)
  zero_mem' := K.one_mem
  add_mem' ha hb := K.mul_mem ha hb
  neg_mem' ha := K.inv_mem ha
  isOpen' := K.isOpen.preimage continuous_toMul

private lemma compactSpace_openAddSubgroupOfOpenSubgroup {H : Type u} [Group H]
    [TopologicalSpace H] (K : OpenSubgroup H) [CompactSpace K] :
    CompactSpace (openAddSubgroupOfOpenSubgroup K) := by
  let f : K → openAddSubgroupOfOpenSubgroup K := fun k ↦ ⟨Additive.ofMul k.1, k.2⟩
  have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ ↦ ⟨⟨Additive.toMul x, hx⟩, rfl⟩
  exact hf_surj.compactSpace ((continuous_ofMul.comp continuous_subtype_val).subtype_mk _)

private def continuousMulEquivFinSum (a b : ℕ) :
    (Multiplicative (Fin a → ℝ) × Multiplicative (Fin b → ℝ)) ≃ₜ*
      Multiplicative (Fin (a + b) → ℝ) where
  toFun p := Multiplicative.ofAdd fun k ↦
    Sum.elim (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2) (finSumFinEquiv.symm k)
  invFun w :=
    (Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd w (finSumFinEquiv (Sum.inl i)),
      Multiplicative.ofAdd fun j ↦ Multiplicative.toAdd w (finSumFinEquiv (Sum.inr j)))
  left_inv p := Prod.ext
    (by
      apply Multiplicative.toAdd.injective
      exact funext fun i ↦ by simp)
    (by
      apply Multiplicative.toAdd.injective
      exact funext fun j ↦ by simp)
  right_inv w := by
    apply Multiplicative.toAdd.injective
    refine funext fun k ↦ ?_
    simp only [toAdd_ofAdd]
    have hk' := finSumFinEquiv.apply_symm_apply k
    cases hk : finSumFinEquiv.symm k <;> rw [hk] at hk' <;>
      exact congrArg (Multiplicative.toAdd w) hk'
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    refine funext fun k ↦ ?_
    cases hk : finSumFinEquiv.symm k <;> simp [hk]
  continuous_toFun := continuous_ofAdd.comp <| continuous_pi fun k ↦ by
    cases finSumFinEquiv.symm k with
    | inl i => exact (continuous_apply i).comp (continuous_toAdd.comp continuous_fst)
    | inr j => exact (continuous_apply j).comp (continuous_toAdd.comp continuous_snd)
  continuous_invFun :=
    (continuous_ofAdd.comp (continuous_pi fun i ↦
      (continuous_apply _).comp continuous_toAdd)).prodMk
      (continuous_ofAdd.comp (continuous_pi fun j ↦
        (continuous_apply _).comp continuous_toAdd))

/-- The canonical **Euclidean vector rank** of a locally compact Hausdorff multiplicative abelian
topological group `G`, defined as the unique `n : ℕ` such that
`G ≃ₜ* Multiplicative (Fin n → ℝ) × H` for a closed subgroup `H ≤ G` possessing a compact open
subgroup. -/
noncomputable def vectorRank (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] : ℕ :=
  (exists_vectorSplitting G).choose

/-- Definitional characterization of `TopologicalGroup.vectorRank`. -/
theorem vectorRank_def (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    vectorRank G = (exists_vectorSplitting G).choose :=
  (rfl)

/-- Every locally compact Hausdorff multiplicative abelian topological group `G` admits a
Pontryagin–van Kampen splitting `G ≃ₜ* Multiplicative (Fin (vectorRank G) → ℝ) × H` with a closed
subgroup `H ≤ G` containing a compact open subgroup `K : OpenSubgroup H`. -/
theorem exists_vectorSplitting_vectorRank (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    ∃ (H : Subgroup G) (K : OpenSubgroup H),
      IsClosed (H : Set G) ∧ CompactSpace K ∧
        Nonempty (G ≃ₜ* Multiplicative (Fin (vectorRank G) → ℝ) × H) :=
  (exists_vectorSplitting G).choose_spec

/-- **Uniqueness of the Euclidean dimension in multiplicative vector splittings**: if
`(Multiplicative (Fin n → ℝ) × H₁) ≃ₜ* (Multiplicative (Fin m → ℝ) × H₂)` where `H₁` and `H₂`
possess compact open subgroups `K₁` and `K₂`, then `n = m`. -/
theorem eq_of_continuousMulEquiv_prod_openCompact {n m : ℕ} {H₁ : Type u} {H₂ : Type v}
    [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
    [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    (K₁ : OpenSubgroup H₁) [CompactSpace K₁]
    (K₂ : OpenSubgroup H₂) [CompactSpace K₂]
    (e : (Multiplicative (Fin n → ℝ) × H₁) ≃ₜ* (Multiplicative (Fin m → ℝ) × H₂)) :
    n = m := by
  have _ := compactSpace_openAddSubgroupOfOpenSubgroup K₁
  have _ := compactSpace_openAddSubgroupOfOpenSubgroup K₂
  let eAdd : ((Fin n → ℝ) × Additive H₁) ≃ₜ+ ((Fin m → ℝ) × Additive H₂) :=
    { toFun := fun p ↦
        let q := e (Multiplicative.ofAdd p.1, Additive.toMul p.2)
        (Multiplicative.toAdd q.1, Additive.ofMul q.2)
      invFun := fun q ↦
        let p := e.symm (Multiplicative.ofAdd q.1, Additive.toMul q.2)
        (Multiplicative.toAdd p.1, Additive.ofMul p.2)
      left_inv := fun ⟨x, h⟩ ↦ by simp
      right_inv := fun ⟨x, h⟩ ↦ by simp
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ofAdd_add, toMul_add, ← Prod.mk_mul_mk, map_mul,
          Prod.fst_mul, Prod.snd_mul, toAdd_mul, ofMul_mul]
        rfl
      continuous_toFun :=
        (continuous_toAdd.comp (continuous_fst.comp (e.continuous.comp
          ((continuous_ofAdd.comp continuous_fst).prodMk
            (continuous_toMul.comp continuous_snd))))).prodMk
          (continuous_ofMul.comp (continuous_snd.comp (e.continuous.comp
            ((continuous_ofAdd.comp continuous_fst).prodMk
              (continuous_toMul.comp continuous_snd)))))
      continuous_invFun :=
        (continuous_toAdd.comp (continuous_fst.comp (e.symm.continuous.comp
          ((continuous_ofAdd.comp continuous_fst).prodMk
            (continuous_toMul.comp continuous_snd))))).prodMk
          (continuous_ofMul.comp (continuous_snd.comp (e.symm.continuous.comp
            ((continuous_ofAdd.comp continuous_fst).prodMk
              (continuous_toMul.comp continuous_snd))))) }
  exact TopologicalAddGroup.eq_of_continuousAddEquiv_prod_openCompact
    (openAddSubgroupOfOpenSubgroup K₁) (openAddSubgroupOfOpenSubgroup K₂) eAdd

/-- Any multiplicative topological splitting `G ≃ₜ* Multiplicative (Fin m → ℝ) × H` whose residual
factor `H` has a compact open subgroup determines `vectorRank G = m`. -/
theorem vectorRank_eq_of_continuousMulEquiv_prod {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {m : ℕ} (K : OpenSubgroup H) [CompactSpace K]
    (e : G ≃ₜ* Multiplicative (Fin m → ℝ) × H) :
    vectorRank G = m := by
  obtain ⟨H₀, K₀, _, _, ⟨e₀⟩⟩ := exists_vectorSplitting_vectorRank G
  exact eq_of_continuousMulEquiv_prod_openCompact K₀ K (e₀.symm.trans e)

/-- **Topological-isomorphism invariance of multiplicative `vectorRank`**: topologically isomorphic
locally compact Hausdorff multiplicative abelian groups have the same Euclidean vector rank. -/
theorem vectorRank_congr {G : Type u} {G' : Type v}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    [CommGroup G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [LocallyCompactSpace G'] [T2Space G']
    (e : G ≃ₜ* G') :
    vectorRank G = vectorRank G' := by
  obtain ⟨H, K, _, _, ⟨eG'⟩⟩ := exists_vectorSplitting_vectorRank G'
  exact vectorRank_eq_of_continuousMulEquiv_prod K (e.trans eG')

/-- Any locally compact Hausdorff multiplicative abelian group possessing a compact open subgroup
has Euclidean vector rank `0`. -/
theorem vectorRank_eq_zero_of_open_compact {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (K : OpenSubgroup G) [CompactSpace K] :
    vectorRank G = 0 := by
  let e : G ≃ₜ* Multiplicative (Fin 0 → ℝ) × G :=
    { toFun := fun g ↦ (Multiplicative.ofAdd Fin.elim0, g)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_mul' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }
  exact vectorRank_eq_of_continuousMulEquiv_prod K e

/-- Every compact Hausdorff multiplicative abelian topological group has Euclidean vector rank
`0`. -/
theorem vectorRank_eq_zero_of_compactSpace {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    vectorRank G = 0 := by
  have _ : CompactSpace (⊤ : OpenSubgroup G) :=
    isCompact_iff_compactSpace.mp (by simpa using isCompact_univ (X := G))
  exact vectorRank_eq_zero_of_open_compact (⊤ : OpenSubgroup G)

/-- Every discrete multiplicative abelian topological group has Euclidean vector rank `0`. -/
theorem vectorRank_eq_zero_of_discreteTopology {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] :
    vectorRank G = 0 := by
  let K : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have _ : Subsingleton K := ⟨fun a b ↦ Subtype.ext <|
    (Subgroup.mem_bot.mp a.2).trans (Subgroup.mem_bot.mp b.2).symm⟩
  exact vectorRank_eq_zero_of_open_compact K

/-- The multiplicative Euclidean group `Multiplicative (Fin n → ℝ)` has vector rank `n`. -/
@[simp]
theorem vectorRank_multiplicative_fin_arrow_real (n : ℕ) :
    vectorRank (Multiplicative (Fin n → ℝ)) = n := by
  let e : Multiplicative (Fin n → ℝ) ≃ₜ* Multiplicative (Fin n → ℝ) × Unit :=
    { toFun := fun x ↦ (x, ())
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  exact vectorRank_eq_of_continuousMulEquiv_prod (⊤ : OpenSubgroup Unit) e

/-- **Additivity of multiplicative `vectorRank` under direct products**: for locally compact
Hausdorff multiplicative abelian topological groups `G` and `H`,
`vectorRank (G × H) = vectorRank G + vectorRank H`. -/
@[simp]
theorem vectorRank_prod (G : Type u) (H : Type v)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] :
    vectorRank (G × H) = vectorRank G + vectorRank H := by
  obtain ⟨HG, KG, _, _, ⟨eG⟩⟩ := exists_vectorSplitting_vectorRank G
  obtain ⟨HH, KH, _, _, ⟨eH⟩⟩ := exists_vectorSplitting_vectorRank H
  let eFin := continuousMulEquivFinSum (vectorRank G) (vectorRank H)
  let e : (G × H) ≃ₜ* Multiplicative (Fin (vectorRank G + vectorRank H) → ℝ) × (HG × HH) :=
    { toFun := fun p ↦ (eFin ((eG p.1).1, (eH p.2).1), ((eG p.1).2, (eH p.2).2))
      invFun := fun q ↦
        (eG.symm ((eFin.symm q.1).1, q.2.1), eH.symm ((eFin.symm q.1).2, q.2.2))
      left_inv := fun ⟨g, h⟩ ↦ by simp
      right_inv := fun ⟨w, hg, hh⟩ ↦ by simp
      map_mul' := fun p q ↦ by
        refine Prod.ext ?_ ?_
        · change eFin ((eG (p.1 * q.1)).1, (eH (p.2 * q.2)).1) =
            eFin ((eG p.1).1, (eH p.2).1) * eFin ((eG q.1).1, (eH q.2).1)
          rw [map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, ← map_mul]
          rfl
        · simp [map_mul]
      continuous_toFun :=
        (eFin.continuous.comp
          ((continuous_fst.comp (eG.continuous.comp continuous_fst)).prodMk
            (continuous_fst.comp (eH.continuous.comp continuous_snd)))).prodMk
          ((continuous_snd.comp (eG.continuous.comp continuous_fst)).prodMk
            (continuous_snd.comp (eH.continuous.comp continuous_snd)))
      continuous_invFun :=
        (eG.symm.continuous.comp
          ((continuous_fst.comp (eFin.symm.continuous.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_snd))).prodMk
          (eH.symm.continuous.comp
            ((continuous_snd.comp (eFin.symm.continuous.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))) }
  have hKG_set : IsCompact (KG : Set HG) := isCompact_iff_compactSpace.mpr ‹CompactSpace KG›
  have hKH_set : IsCompact (KH : Set HH) := isCompact_iff_compactSpace.mpr ‹CompactSpace KH›
  have _ : CompactSpace (KG.prod KH) := isCompact_iff_compactSpace.mp (hKG_set.prod hKH_set)
  exact vectorRank_eq_of_continuousMulEquiv_prod (KG.prod KH) e

/-- The compact connected multiplicative circle `Circle` has Euclidean vector rank `0`. -/
@[simp]
theorem vectorRank_circle : vectorRank Circle = 0 :=
  vectorRank_eq_zero_of_compactSpace

end TopologicalGroup

end
