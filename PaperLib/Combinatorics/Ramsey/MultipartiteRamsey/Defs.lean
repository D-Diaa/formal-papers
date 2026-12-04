module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Size Multipartite Ramsey Numbers, Basic Properties, and Chromatic Impossibility

This module introduces the multicolor and two-color size multipartite Ramsey numbers
`PaperLib.SimpleGraph.multipartiteRamseyNumber` and
`PaperLib.SimpleGraph.multipartiteRamseyNumber₂` valued in `ℕ∞` over balanced complete
equipartite host graphs `SimpleGraph.completeEquipartiteGraph j t`, together with host-graph
containment and colorability lemmas, threshold and exact-value characterizations, monotonicity
and isomorphism invariance, classical Ramsey collapse at unit part size, chromatic impossibility
when a target clique exceeds the number of parts, unit-clique boundary evaluations, and concrete
finite/infinite benchmark evaluations.

## Main definitions

- `PaperLib.SimpleGraph.multipartiteRamseyNumber`: multicolor size multipartite Ramsey number
  realized as `sInf` in `ℕ∞` over `completeEquipartiteGraph j t`.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`: two-color size multipartite Ramsey number
  realized as `sInf` in `ℕ∞` over `completeEquipartiteGraph j t`.
- `PaperLib.SimpleGraph.completeEquipartiteGraphOneIsoTop`: canonical graph isomorphism between
  `completeEquipartiteGraph j 1` and `⊤ : SimpleGraph (Fin j)`.

## Main results

- `PaperLib.SimpleGraph.completeEquipartiteGraph_isContained_mono`,
  `PaperLib.SimpleGraph.colorable_completeEquipartiteGraph`,
  `PaperLib.SimpleGraph.cliqueFree_completeEquipartiteGraph`,
  `PaperLib.SimpleGraph.not_top_isContained_completeEquipartiteGraph`: containment monotonicity,
  `j`-colorability, and clique-freeness of `completeEquipartiteGraph j t`.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber_le_coe_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_le_coe_iff`,
  `PaperLib.SimpleGraph.coe_lt_multipartiteRamseyNumber_iff`,
  `PaperLib.SimpleGraph.coe_lt_multipartiteRamseyNumber₂_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_top_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_top_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_coe_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_coe_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_coe_iff_sub_one`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_coe_iff_sub_one`: threshold, divergence,
  and exact finite-value equivalences in `ℕ∞`.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber_fin_two`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_comm`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_anti_parts`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_anti_parts`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_mono_target`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_mono_target`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_of_iso`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_of_iso`,
  `PaperLib.SimpleGraph.one_le_multipartiteRamseyNumber`,
  `PaperLib.SimpleGraph.one_le_multipartiteRamseyNumber₂`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_one_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_one_iff`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_one_of_edgeRamseyNumber_le`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_one_of_edgeRamseyNumber₂_le`: two-color
  specialization, symmetry, antitonicity in part count, target monotonicity, isomorphism
  invariance, positivity, and collapse to `1` when `j` reaches the classical graph Ramsey number.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber_eq_top_of_top_isContained`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber_top_cons_eq_top`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_eq_top_of_lt`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_right_eq_top_of_lt`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_one_left`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_top_one_right`: chromatic impossibility for
  `K_m` when `j < m` and unit-clique boundary evaluations for `1 ≤ j`.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_two_top_two_top_two`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_two_top_three_top_two`: concrete benchmark
  evaluations `m_2(K_2, K_2) = 1` and `m_2(K_3, K_2) = ⊤`.

## References

- Alewyn P. Burger and Jan H. van Vuuren, *Ramsey numbers in complete balanced multipartite
  graphs. Part II: Size numbers*, Discrete Mathematics 283 (2004), no. 1-3, 45–49.
  DOI: `10.1016/j.disc.2004.02.003`.
- P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp, *The size Ramsey number*, Periodica
  Mathematica Hungarica 9 (1978), no. 1-2, 145–161. DOI: `10.1007/bf02018930`.
- Yusheng Li and Qizhong Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022.
  DOI: `10.1007/978-3-031-12762-5`.
- Colton Magnant and Pouria Salehi Nowbandegani, *Topics in Gallai-Ramsey Theory*, Springer,
  2020. DOI: `10.1007/978-3-030-48897-0`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Size Multipartite Ramsey Numbers -/

section Defs

/-- The multicolor size multipartite Ramsey number `m_j(H)` of a `κ`-indexed family of target
graphs `H`, defined in `ℕ∞` as the infimum of `(t : ℕ∞)` over all `t : ℕ` for which the balanced
complete equipartite graph `completeEquipartiteGraph j t` is edge-Ramsey for `H` (taking value `⊤`
when no such `t` exists). -/
noncomputable def multipartiteRamseyNumber {κ : Type*} {W : κ → Type*} (j : ℕ)
    (H : ∀ i, SimpleGraph (W i)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (completeEquipartiteGraph j t).IsEdgeRamsey H})

/-- Definitional unfolding of `PaperLib.SimpleGraph.multipartiteRamseyNumber`. -/
lemma multipartiteRamseyNumber_def {κ : Type*} {W : κ → Type*} (j : ℕ)
    (H : ∀ i, SimpleGraph (W i)) :
    multipartiteRamseyNumber j H =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (completeEquipartiteGraph j t).IsEdgeRamsey H}) := by
  rfl

/-- The two-color size multipartite Ramsey number `m_j(H₀, H₁)` of target graphs `H₀` and `H₁`,
defined in `ℕ∞` as the infimum of `(t : ℕ∞)` over all `t : ℕ` for which
`completeEquipartiteGraph j t` satisfies `IsEdgeRamsey₂ H₀ H₁` (taking value `⊤` when no such `t`
exists). -/
noncomputable def multipartiteRamseyNumber₂ {W₀ W₁ : Type*} (j : ℕ) (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁})

/-- Definitional unfolding of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`. -/
lemma multipartiteRamseyNumber₂_def {W₀ W₁ : Type*} (j : ℕ) (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) :
    multipartiteRamseyNumber₂ j H₀ H₁ =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {t : ℕ | (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁}) := by
  rfl

end Defs

/-! ### 2. Host-Graph Containment, Isomorphism, and Colorability on Complete Equipartite Graphs -/

section HostGraph

/-- Monotonicity of `SimpleGraph.completeEquipartiteGraph` under graph containment in both the
number of parts and the part size. -/
theorem completeEquipartiteGraph_isContained_mono {j j' t t' : ℕ} (hj : j ≤ j') (ht : t ≤ t') :
    completeEquipartiteGraph j t ⊑ completeEquipartiteGraph j' t' := by
  refine ⟨⟨⟨fun p ↦ (Fin.castLE hj p.1, Fin.castLE ht p.2), fun {p q} hpq ↦ ?_⟩, ?_⟩⟩
  · rw [completeEquipartiteGraph_adj] at hpq ⊢
    exact (Fin.castLEEmb hj).injective.ne hpq
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    rw [Prod.mk.injEq] at hEq ⊢
    exact ⟨(Fin.castLEEmb hj).injective hEq.1, (Fin.castLEEmb ht).injective hEq.2⟩

/-- Canonical graph isomorphism between the unit-part complete equipartite graph
`completeEquipartiteGraph j 1` and the complete graph `⊤ : SimpleGraph (Fin j)`. -/
def completeEquipartiteGraphOneIsoTop (j : ℕ) :
    completeEquipartiteGraph j 1 ≃g (⊤ : SimpleGraph (Fin j)) where
  toFun p := p.1
  invFun a := (a, 0)
  left_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2)
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Evaluation of `PaperLib.SimpleGraph.completeEquipartiteGraphOneIsoTop` on a vertex `(a, b)`. -/
@[simp, grind =]
lemma completeEquipartiteGraphOneIsoTop_apply (j : ℕ) (p : Fin j × Fin 1) :
    completeEquipartiteGraphOneIsoTop j p = p.1 := by rfl

/-- Evaluation of the inverse of `PaperLib.SimpleGraph.completeEquipartiteGraphOneIsoTop` on
`a : Fin j`. -/
@[simp, grind =]
lemma completeEquipartiteGraphOneIsoTop_symm_apply (j : ℕ) (a : Fin j) :
    (completeEquipartiteGraphOneIsoTop j).symm a = (a, 0) := by rfl

/-- The complete equipartite graph `completeEquipartiteGraph j t` is properly `j`-colorable via
projection onto the part index. -/
theorem colorable_completeEquipartiteGraph (j t : ℕ) :
    (completeEquipartiteGraph j t).Colorable j :=
  ⟨Coloring.mk Prod.fst fun h ↦ h⟩

/-- For `j < m`, the complete equipartite graph `completeEquipartiteGraph j t` is `m`-clique-free.
-/
theorem cliqueFree_completeEquipartiteGraph {j t m : ℕ} (hjm : j < m) :
    (completeEquipartiteGraph j t).CliqueFree m :=
  (colorable_completeEquipartiteGraph j t).cliqueFree hjm

/-- For `j < m`, the complete graph `⊤ : SimpleGraph (Fin m)` is not contained in
`completeEquipartiteGraph j t`. -/
theorem not_top_isContained_completeEquipartiteGraph {j t m : ℕ} (hjm : j < m) :
    ¬ (⊤ : SimpleGraph (Fin m)) ⊑ completeEquipartiteGraph j t := by
  rw [← not_cliqueFree_iff_top_isContained, not_not]
  exact cliqueFree_completeEquipartiteGraph hjm

end HostGraph

/-! ### 3. Threshold, Finiteness, Monotonicity, Symmetry, and Unit-Part Characterizations -/

section BasicProperties

/-- Upper threshold characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber`: for any
`t : ℕ`, `multipartiteRamseyNumber j H ≤ (t : ℕ∞)` if and only if `completeEquipartiteGraph j t`
is edge-Ramsey for `H`. -/
@[simp, grind =]
theorem multipartiteRamseyNumber_le_coe_iff {κ : Type*} {W : κ → Type*} {j t : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H ≤ (t : ℕ∞) ↔ (completeEquipartiteGraph j t).IsEdgeRamsey H := by
  refine ⟨fun hle ↦ ?_, fun ht ↦ sInf_le ⟨t, ht, rfl⟩⟩
  have hlt : multipartiteRamseyNumber j H < ((t + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self t))
  rw [multipartiteRamseyNumber_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨t', ht', rfl⟩, hlt'⟩ := hlt
  exact (completeEquipartiteGraph_isContained_mono le_rfl
    (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt'))).isEdgeRamsey ht'

/-- Upper threshold characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`: for any
`t : ℕ`, `multipartiteRamseyNumber₂ j H₀ H₁ ≤ (t : ℕ∞)` if and only if
`completeEquipartiteGraph j t` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =]
theorem multipartiteRamseyNumber₂_le_coe_iff {W₀ W₁ : Type*} {j t : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ ≤ (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun hle ↦ ?_, fun ht ↦ sInf_le ⟨t, ht, rfl⟩⟩
  have hlt : multipartiteRamseyNumber₂ j H₀ H₁ < ((t + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self t))
  rw [multipartiteRamseyNumber₂_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨t', ht', rfl⟩, hlt'⟩ := hlt
  exact (completeEquipartiteGraph_isContained_mono le_rfl
    (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt'))).isEdgeRamsey₂ ht'

/-- Strict lower-bound characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber` against
`(t : ℕ∞)` via failure of the edge-Ramsey property on `completeEquipartiteGraph j t`. -/
@[simp, grind =]
theorem coe_lt_multipartiteRamseyNumber_iff {κ : Type*} {W : κ → Type*} {j t : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    (t : ℕ∞) < multipartiteRamseyNumber j H ↔
      ¬ (completeEquipartiteGraph j t).IsEdgeRamsey H := by
  rw [← not_le, multipartiteRamseyNumber_le_coe_iff]

/-- Strict lower-bound characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` against
`(t : ℕ∞)` via failure of `IsEdgeRamsey₂ H₀ H₁` on `completeEquipartiteGraph j t`. -/
@[simp, grind =]
theorem coe_lt_multipartiteRamseyNumber₂_iff {W₀ W₁ : Type*} {j t : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (t : ℕ∞) < multipartiteRamseyNumber₂ j H₀ H₁ ↔
      ¬ (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ := by
  rw [← not_le, multipartiteRamseyNumber₂_le_coe_iff]

/-- Characterization of infinite multicolor size multipartite Ramsey number:
`multipartiteRamseyNumber j H = ⊤` if and only if no `completeEquipartiteGraph j t` is edge-Ramsey
for `H`. -/
@[grind =]
theorem multipartiteRamseyNumber_eq_top_iff {κ : Type*} {W : κ → Type*} {j : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H = ⊤ ↔
      ∀ t : ℕ, ¬ (completeEquipartiteGraph j t).IsEdgeRamsey H := by
  refine ⟨fun htop t ↦ coe_lt_multipartiteRamseyNumber_iff.mp (htop ▸ WithTop.coe_lt_top t),
    fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  exact h t (multipartiteRamseyNumber_le_coe_iff.mp ht.symm.le)

/-- Characterization of infinite two-color size multipartite Ramsey number:
`multipartiteRamseyNumber₂ j H₀ H₁ = ⊤` if and only if no `completeEquipartiteGraph j t` satisfies
`IsEdgeRamsey₂ H₀ H₁`. -/
@[grind =]
theorem multipartiteRamseyNumber₂_eq_top_iff {W₀ W₁ : Type*} {j : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ = ⊤ ↔
      ∀ t : ℕ, ¬ (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun htop t ↦ coe_lt_multipartiteRamseyNumber₂_iff.mp (htop ▸ WithTop.coe_lt_top t),
    fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  exact h t (multipartiteRamseyNumber₂_le_coe_iff.mp ht.symm.le)

/-- Finiteness characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber`. -/
theorem multipartiteRamseyNumber_ne_top_iff {κ : Type*} {W : κ → Type*} {j : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H ≠ ⊤ ↔
      ∃ t : ℕ, (completeEquipartiteGraph j t).IsEdgeRamsey H := by
  rw [ne_eq, multipartiteRamseyNumber_eq_top_iff, not_forall_not]

/-- Finiteness characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`. -/
theorem multipartiteRamseyNumber₂_ne_top_iff {W₀ W₁ : Type*} {j : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ ≠ ⊤ ↔
      ∃ t : ℕ, (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ := by
  rw [ne_eq, multipartiteRamseyNumber₂_eq_top_iff, not_forall_not]

/-- Exact finite-value characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber`:
`multipartiteRamseyNumber j H = (t : ℕ∞)` if and only if `completeEquipartiteGraph j t` is
edge-Ramsey for `H` and no smaller part size `t' < t` has this property. -/
theorem multipartiteRamseyNumber_eq_coe_iff {κ : Type*} {W : κ → Type*} {j t : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H = (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey H ∧
        ∀ t' < t, ¬ (completeEquipartiteGraph j t').IsEdgeRamsey H := by
  refine ⟨fun h ↦ ⟨multipartiteRamseyNumber_le_coe_iff.mp h.le, fun t' ht' ↦
    coe_lt_multipartiteRamseyNumber_iff.mp (h ▸ Nat.cast_lt.mpr ht')⟩, fun ⟨ht, hlt⟩ ↦ ?_⟩
  refine le_antisymm (multipartiteRamseyNumber_le_coe_iff.mpr ht) ?_
  by_contra! hlt'
  have hne : multipartiteRamseyNumber j H ≠ ⊤ :=
    (lt_trans hlt' (WithTop.coe_lt_top t)).ne_top
  obtain ⟨t', ht'⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← ht'] at hlt'
  exact hlt t' (Nat.cast_lt.mp hlt') (multipartiteRamseyNumber_le_coe_iff.mp ht'.symm.le)

/-- Exact finite-value characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`:
`multipartiteRamseyNumber₂ j H₀ H₁ = (t : ℕ∞)` if and only if `completeEquipartiteGraph j t`
satisfies `IsEdgeRamsey₂ H₀ H₁` and no smaller part size `t' < t` has this property. -/
theorem multipartiteRamseyNumber₂_eq_coe_iff {W₀ W₁ : Type*} {j t : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ = (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ ∧
        ∀ t' < t, ¬ (completeEquipartiteGraph j t').IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun h ↦ ⟨multipartiteRamseyNumber₂_le_coe_iff.mp h.le, fun t' ht' ↦
    coe_lt_multipartiteRamseyNumber₂_iff.mp (h ▸ Nat.cast_lt.mpr ht')⟩, fun ⟨ht, hlt⟩ ↦ ?_⟩
  refine le_antisymm (multipartiteRamseyNumber₂_le_coe_iff.mpr ht) ?_
  by_contra! hlt'
  have hne : multipartiteRamseyNumber₂ j H₀ H₁ ≠ ⊤ :=
    (lt_trans hlt' (WithTop.coe_lt_top t)).ne_top
  obtain ⟨t', ht'⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← ht'] at hlt'
  exact hlt t' (Nat.cast_lt.mp hlt') (multipartiteRamseyNumber₂_le_coe_iff.mp ht'.symm.le)

/-- Single-predecessor exact finite-value characterization of
`PaperLib.SimpleGraph.multipartiteRamseyNumber`: checking `t - 1` (when `1 ≤ t`) suffices by
monotonicity in the part size. -/
theorem multipartiteRamseyNumber_eq_coe_iff_sub_one {κ : Type*} {W : κ → Type*} {j t : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H = (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey H ∧
        (1 ≤ t → ¬ (completeEquipartiteGraph j (t - 1)).IsEdgeRamsey H) := by
  rw [multipartiteRamseyNumber_eq_coe_iff]
  refine and_congr_right' ⟨fun h ht ↦ h (t - 1) (by omega), fun h t' ht' hR ↦ ?_⟩
  exact h (by omega)
    ((completeEquipartiteGraph_isContained_mono le_rfl (by omega)).isEdgeRamsey hR)

/-- Single-predecessor exact finite-value characterization of
`PaperLib.SimpleGraph.multipartiteRamseyNumber₂`: checking `t - 1` (when `1 ≤ t`) suffices by
monotonicity in the part size. -/
theorem multipartiteRamseyNumber₂_eq_coe_iff_sub_one {W₀ W₁ : Type*} {j t : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ = (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ ∧
        (1 ≤ t → ¬ (completeEquipartiteGraph j (t - 1)).IsEdgeRamsey₂ H₀ H₁) := by
  rw [multipartiteRamseyNumber₂_eq_coe_iff]
  refine and_congr_right' ⟨fun h ht ↦ h (t - 1) (by omega), fun h t' ht' hR ↦ ?_⟩
  exact h (by omega)
    ((completeEquipartiteGraph_isContained_mono le_rfl (by omega)).isEdgeRamsey₂ hR)

/-- Positive finite-value characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber` for
`1 ≤ t` via edge-Ramsey attainment at `t` and a witness coloring at `t - 1`. -/
theorem multipartiteRamseyNumber_eq_coe_iff_of_one_le {κ : Type*} {W : κ → Type*} {j t : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (ht : 1 ≤ t) :
    multipartiteRamseyNumber j H = (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey H ∧
        ¬ (completeEquipartiteGraph j (t - 1)).IsEdgeRamsey H := by
  rw [multipartiteRamseyNumber_eq_coe_iff_sub_one, imp_iff_right ht]

/-- Positive finite-value characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` for
`1 ≤ t` via two-color edge-Ramsey attainment at `t` and a witness coloring at `t - 1`. -/
theorem multipartiteRamseyNumber₂_eq_coe_iff_of_one_le {W₀ W₁ : Type*} {j t : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (ht : 1 ≤ t) :
    multipartiteRamseyNumber₂ j H₀ H₁ = (t : ℕ∞) ↔
      (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ ∧
        ¬ (completeEquipartiteGraph j (t - 1)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [multipartiteRamseyNumber₂_eq_coe_iff_sub_one, imp_iff_right ht]

/-- Consistency between `PaperLib.SimpleGraph.multipartiteRamseyNumber` over `Fin 2` via `Fin.cases`
and `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` for target vertex types in a common
universe. -/
theorem multipartiteRamseyNumber_fin_two {W₀ W₁ : Type u} (j : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    multipartiteRamseyNumber j
      (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) = multipartiteRamseyNumber₂ j H₀ H₁ := by
  simp_rw [multipartiteRamseyNumber_def, multipartiteRamseyNumber₂_def, isEdgeRamsey_fin_two_iff]

/-- Symmetry of the two-color size multipartite Ramsey number
`PaperLib.SimpleGraph.multipartiteRamseyNumber₂` under swapping the two target graphs. -/
theorem multipartiteRamseyNumber₂_comm {W₀ W₁ : Type*} (j : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    multipartiteRamseyNumber₂ j H₀ H₁ = multipartiteRamseyNumber₂ j H₁ H₀ := by
  have hiff : ∀ t : ℕ,
      (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ ↔
        (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₁ H₀ :=
    fun _ ↦ ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩
  simp_rw [multipartiteRamseyNumber₂_def, hiff]

/-- Antitonicity of `PaperLib.SimpleGraph.multipartiteRamseyNumber` in the number of parts: for
`j ≤ j'`, `multipartiteRamseyNumber j' H ≤ multipartiteRamseyNumber j H`. -/
theorem multipartiteRamseyNumber_anti_parts {κ : Type*} {W : κ → Type*} {j j' : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hj : j ≤ j') :
    multipartiteRamseyNumber j' H ≤ multipartiteRamseyNumber j H :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦
    (completeEquipartiteGraph_isContained_mono hj le_rfl).isEdgeRamsey ht)

/-- Antitonicity of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` in the number of parts: for
`j ≤ j'`, `multipartiteRamseyNumber₂ j' H₀ H₁ ≤ multipartiteRamseyNumber₂ j H₀ H₁`. -/
theorem multipartiteRamseyNumber₂_anti_parts {W₀ W₁ : Type*} {j j' : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hj : j ≤ j') :
    multipartiteRamseyNumber₂ j' H₀ H₁ ≤ multipartiteRamseyNumber₂ j H₀ H₁ :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦
    (completeEquipartiteGraph_isContained_mono hj le_rfl).isEdgeRamsey₂ ht)

/-- Monotonicity of `PaperLib.SimpleGraph.multipartiteRamseyNumber` in the target family under graph
containment `H i ⊑ H' i`. -/
theorem multipartiteRamseyNumber_mono_target {κ : Type*} {W W' : κ → Type*} {j : ℕ}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (hH : ∀ i, H i ⊑ H' i) :
    multipartiteRamseyNumber j H ≤ multipartiteRamseyNumber j H' :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦ ht.mono_target hH)

/-- Monotonicity of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` in both target graphs under
graph containment `H₀ ⊑ H₀'` and `H₁ ⊑ H₁'`. -/
theorem multipartiteRamseyNumber₂_mono_target {W₀ W₀' W₁ W₁' : Type*} {j : ℕ}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (h₀ : H₀ ⊑ H₀') (h₁ : H₁ ⊑ H₁') :
    multipartiteRamseyNumber₂ j H₀ H₁ ≤ multipartiteRamseyNumber₂ j H₀' H₁' :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦ ht.mono_target h₀ h₁)

/-- Invariance of `PaperLib.SimpleGraph.multipartiteRamseyNumber` under componentwise graph
isomorphisms of the target family. -/
theorem multipartiteRamseyNumber_eq_of_iso {κ : Type*} {W W' : κ → Type*} {j : ℕ}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, H i ≃g H' i) :
    multipartiteRamseyNumber j H = multipartiteRamseyNumber j H' :=
  le_antisymm
    (multipartiteRamseyNumber_mono_target fun i ↦ (e i).isContained)
    (multipartiteRamseyNumber_mono_target fun i ↦ (e i).isContained')

/-- Invariance of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` under graph isomorphisms of both
target graphs. -/
theorem multipartiteRamseyNumber₂_eq_of_iso {W₀ W₀' W₁ W₁' : Type*} {j : ℕ}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    multipartiteRamseyNumber₂ j H₀ H₁ = multipartiteRamseyNumber₂ j H₀' H₁' :=
  le_antisymm
    (multipartiteRamseyNumber₂_mono_target e₀.isContained e₁.isContained)
    (multipartiteRamseyNumber₂_mono_target e₀.isContained' e₁.isContained')

/-- Positivity of `PaperLib.SimpleGraph.multipartiteRamseyNumber`: when every target vertex type
`W i` is nonempty, `completeEquipartiteGraph j 0` has empty vertex set and therefore
`1 ≤ m_j(H)`. -/
theorem one_le_multipartiteRamseyNumber {κ : Type*} {W : κ → Type*} [∀ i, Nonempty (W i)]
    (j : ℕ) (H : ∀ i, SimpleGraph (W i)) :
    1 ≤ multipartiteRamseyNumber j H := by
  rw [Order.one_le_iff_ne_zero]
  intro h0
  have hR : (completeEquipartiteGraph j 0).IsEdgeRamsey H :=
    multipartiteRamseyNumber_le_coe_iff.mp (by rw [h0]; exact le_rfl)
  let C : (completeEquipartiteGraph j 0).EdgeLabeling κ :=
    EdgeLabeling.mk (fun p _ _ ↦ Fin.elim0 p.2) (fun p _ _ ↦ Fin.elim0 p.2)
  obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR C
  obtain ⟨w⟩ := ‹∀ i, Nonempty (W i)› i
  exact Fin.elim0 (f w).2

/-- Positivity of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`: when both target vertex types
`W₀` and `W₁` are nonempty, `1 ≤ multipartiteRamseyNumber₂ j H₀ H₁`. -/
theorem one_le_multipartiteRamseyNumber₂ {W₀ W₁ : Type*} [Nonempty W₀] [Nonempty W₁]
    (j : ℕ) (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    1 ≤ multipartiteRamseyNumber₂ j H₀ H₁ := by
  rw [Order.one_le_iff_ne_zero]
  intro h0
  have hR : (completeEquipartiteGraph j 0).IsEdgeRamsey₂ H₀ H₁ :=
    multipartiteRamseyNumber₂_le_coe_iff.mp (by rw [h0]; exact le_rfl)
  let C : (completeEquipartiteGraph j 0).EdgeLabeling (Fin 2) := fun _ ↦ 0
  rcases isEdgeRamsey₂_iff.mp hR C with h₀ | h₁
  · obtain ⟨f⟩ := h₀
    obtain ⟨w₀⟩ := ‹Nonempty W₀›
    exact Fin.elim0 (f w₀).2
  · obtain ⟨f⟩ := h₁
    obtain ⟨w₁⟩ := ‹Nonempty W₁›
    exact Fin.elim0 (f w₁).2

/-- Upper unit-threshold characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber` via the
complete graph `⊤ : SimpleGraph (Fin j)`. -/
theorem multipartiteRamseyNumber_le_one_iff {κ : Type*} {W : κ → Type*} {j : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H ≤ 1 ↔ (⊤ : SimpleGraph (Fin j)).IsEdgeRamsey H := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, multipartiteRamseyNumber_le_coe_iff,
    (completeEquipartiteGraphOneIsoTop j).isEdgeRamsey_iff]

/-- Upper unit-threshold characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` via
the complete graph `⊤ : SimpleGraph (Fin j)`. -/
theorem multipartiteRamseyNumber₂_le_one_iff {W₀ W₁ : Type*} {j : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ ≤ 1 ↔ (⊤ : SimpleGraph (Fin j)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, multipartiteRamseyNumber₂_le_coe_iff,
    (completeEquipartiteGraphOneIsoTop j).isEdgeRamsey₂_iff]

/-- Unit-value characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber`: when every
target vertex type `W i` is nonempty, `multipartiteRamseyNumber j H = 1` if and only if
`⊤ : SimpleGraph (Fin j)` is edge-Ramsey for `H`. -/
theorem multipartiteRamseyNumber_eq_one_iff {κ : Type*} {W : κ → Type*} [∀ i, Nonempty (W i)]
    {j : ℕ} {H : ∀ i, SimpleGraph (W i)} :
    multipartiteRamseyNumber j H = 1 ↔ (⊤ : SimpleGraph (Fin j)).IsEdgeRamsey H := by
  rw [← multipartiteRamseyNumber_le_one_iff]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (one_le_multipartiteRamseyNumber j H)⟩

/-- Unit-value characterization of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`: when `W₀` and
`W₁` are nonempty, `multipartiteRamseyNumber₂ j H₀ H₁ = 1` if and only if
`⊤ : SimpleGraph (Fin j)` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
theorem multipartiteRamseyNumber₂_eq_one_iff {W₀ W₁ : Type*} [Nonempty W₀] [Nonempty W₁]
    {j : ℕ} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    multipartiteRamseyNumber₂ j H₀ H₁ = 1 ↔ (⊤ : SimpleGraph (Fin j)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [← multipartiteRamseyNumber₂_le_one_iff]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (one_le_multipartiteRamseyNumber₂ j H₀ H₁)⟩

/-- Collapse of `PaperLib.SimpleGraph.multipartiteRamseyNumber` to `1` once the part count `j`
reaches the classical multicolor graph Ramsey number `edgeRamseyNumber H`. -/
theorem multipartiteRamseyNumber_eq_one_of_edgeRamseyNumber_le {κ : Type*} [Finite κ]
    {W : κ → Type*} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {j : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hj : edgeRamseyNumber H ≤ j) :
    multipartiteRamseyNumber j H = 1 :=
  multipartiteRamseyNumber_eq_one_iff.mpr (edgeRamseyNumber_le_iff.mp hj)

/-- Collapse of `PaperLib.SimpleGraph.multipartiteRamseyNumber₂` to `1` once the part count `j`
reaches the classical two-color graph Ramsey number `edgeRamseyNumber₂ H₀ H₁`. -/
theorem multipartiteRamseyNumber₂_eq_one_of_edgeRamseyNumber₂_le {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] [Nonempty W₀] [Nonempty W₁] {j : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hj : edgeRamseyNumber₂ H₀ H₁ ≤ j) :
    multipartiteRamseyNumber₂ j H₀ H₁ = 1 :=
  multipartiteRamseyNumber₂_eq_one_iff.mpr (edgeRamseyNumber₂_le_iff.mp hj)

end BasicProperties

/-! ### 4. Chromatic Impossibility and Unit-Clique Boundary Evaluations -/

section ChromaticAndBoundary

/-- Degenerate zero-part evaluation for `PaperLib.SimpleGraph.multipartiteRamseyNumber`: when every
target vertex type `W i` is nonempty, `multipartiteRamseyNumber 0 H = ⊤`. -/
theorem multipartiteRamseyNumber_zero_eq_top {κ : Type*} {W : κ → Type*} [∀ i, Nonempty (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    multipartiteRamseyNumber 0 H = ⊤ := by
  rw [multipartiteRamseyNumber_eq_top_iff]
  intro t hR
  let C : (completeEquipartiteGraph 0 t).EdgeLabeling κ :=
    EdgeLabeling.mk (fun p _ _ ↦ Fin.elim0 p.1) (fun p _ _ ↦ Fin.elim0 p.1)
  obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR C
  obtain ⟨w⟩ := ‹∀ i, Nonempty (W i)› i
  exact Fin.elim0 (f w).1

/-- Degenerate zero-part evaluation for `PaperLib.SimpleGraph.multipartiteRamseyNumber₂`: when `W₀`
and `W₁` are nonempty, `multipartiteRamseyNumber₂ 0 H₀ H₁ = ⊤`. -/
theorem multipartiteRamseyNumber₂_zero_eq_top {W₀ W₁ : Type*} [Nonempty W₀] [Nonempty W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    multipartiteRamseyNumber₂ 0 H₀ H₁ = ⊤ := by
  rw [multipartiteRamseyNumber₂_eq_top_iff]
  intro t hR
  let C : (completeEquipartiteGraph 0 t).EdgeLabeling (Fin 2) := fun _ ↦ 0
  rcases isEdgeRamsey₂_iff.mp hR C with h₀ | h₁
  · obtain ⟨f⟩ := h₀
    obtain ⟨w₀⟩ := ‹Nonempty W₀›
    exact Fin.elim0 (f w₀).1
  · obtain ⟨f⟩ := h₁
    obtain ⟨w₁⟩ := ‹Nonempty W₁›
    exact Fin.elim0 (f w₁).1

/-- General chromatic impossibility for `PaperLib.SimpleGraph.multipartiteRamseyNumber`: if some
color `i₀` has `⊤ : SimpleGraph (Fin m)` contained in `H i₀` with `j < m`, and every other color
`i ≠ i₀` has at least one edge in `H i`, then `multipartiteRamseyNumber j H = ⊤`. -/
theorem multipartiteRamseyNumber_eq_top_of_top_isContained {κ : Type*} {W : κ → Type*}
    {j m : ℕ} {H : ∀ i, SimpleGraph (W i)} (i₀ : κ) (hjm : j < m)
    (htop : (⊤ : SimpleGraph (Fin m)) ⊑ H i₀)
    (hedge : ∀ i, i ≠ i₀ → ∃ u v, (H i).Adj u v) :
    multipartiteRamseyNumber j H = ⊤ := by
  rw [multipartiteRamseyNumber_eq_top_iff]
  intro t hR
  let C : (completeEquipartiteGraph j t).EdgeLabeling κ := fun _ ↦ i₀
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp hR C
  by_cases hii₀ : i = i₀
  · subst hii₀
    exact not_top_isContained_completeEquipartiteGraph hjm
      ((htop.trans hi).mono_right C.labelGraph_le)
  · obtain ⟨u, v, huv⟩ := hedge i hii₀
    obtain ⟨f⟩ := hi
    obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_adj huv)
    exact hii₀ hC.symm

/-- Chromatic impossibility for `PaperLib.SimpleGraph.multipartiteRamseyNumber` over `Fin (i + 1)`:
when `j < m`, target `0` is `⊤ : SimpleGraph (Fin m)`, and each remaining target `H r` (`r : Fin i`)
has at least one edge, `multipartiteRamseyNumber j (Fin.cons ⊤ H) = ⊤`. -/
theorem multipartiteRamseyNumber_top_cons_eq_top {j m i : ℕ} {W : Fin i → Type}
    {H : ∀ r : Fin i, SimpleGraph (W r)} (hjm : j < m)
    (hedge : ∀ r : Fin i, ∃ u v, (H r).Adj u v) :
    multipartiteRamseyNumber j (W := Fin.cons (Fin m) W)
      (Fin.cons (⊤ : SimpleGraph (Fin m)) H) = ⊤ := by
  refine multipartiteRamseyNumber_eq_top_of_top_isContained (0 : Fin (i + 1)) hjm .rfl ?_
  intro k hk
  exact Fin.cases (fun h0 ↦ (h0 rfl).elim) (fun r _ ↦ hedge r) k hk

/-- Two-color chromatic impossibility on the left: if `j < m` and `H₁` has at least one edge, then
`multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) H₁ = ⊤`. -/
theorem multipartiteRamseyNumber₂_top_eq_top_of_lt {W₁ : Type*} {j m : ℕ}
    {H₁ : SimpleGraph W₁} (hjm : j < m) (hedge : ∃ u v, H₁.Adj u v) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin m)) H₁ = ⊤ := by
  rw [multipartiteRamseyNumber₂_eq_top_iff]
  intro t hR
  let C : (completeEquipartiteGraph j t).EdgeLabeling (Fin 2) := fun _ ↦ 0
  rcases isEdgeRamsey₂_iff.mp hR C with h₀ | h₁
  · exact not_top_isContained_completeEquipartiteGraph hjm (h₀.mono_right C.labelGraph_le)
  · obtain ⟨f⟩ := h₁
    obtain ⟨u, v, huv⟩ := hedge
    obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_adj huv)
    exact zero_ne_one hC

/-- Two-color chromatic impossibility on the right: if `j < m` and `H₀` has at least one edge, then
`multipartiteRamseyNumber₂ j H₀ (⊤ : SimpleGraph (Fin m)) = ⊤`. -/
theorem multipartiteRamseyNumber₂_top_right_eq_top_of_lt {W₀ : Type*} {j m : ℕ}
    {H₀ : SimpleGraph W₀} (hjm : j < m) (hedge : ∃ u v, H₀.Adj u v) :
    multipartiteRamseyNumber₂ j H₀ (⊤ : SimpleGraph (Fin m)) = ⊤ := by
  rw [multipartiteRamseyNumber₂_comm]
  exact multipartiteRamseyNumber₂_top_eq_top_of_lt hjm hedge

/-- Left unit-clique boundary evaluation: for `1 ≤ j` and any graph `H₁` on a nonempty vertex type
`W₁`, `multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin 1)) H₁ = 1`. -/
theorem multipartiteRamseyNumber₂_top_one_left {W₁ : Type*} {j : ℕ} (hj : 1 ≤ j) [Nonempty W₁]
    (H₁ : SimpleGraph W₁) :
    multipartiteRamseyNumber₂ j (⊤ : SimpleGraph (Fin 1)) H₁ = 1 := by
  rw [multipartiteRamseyNumber₂_eq_one_iff, isEdgeRamsey₂_iff]
  intro C
  exact Or.inl ⟨⟨⟨fun _ ↦ ⟨0, hj⟩, fun {x y} hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩,
    fun x y _ ↦ Subsingleton.elim x y⟩⟩

/-- Right unit-clique boundary evaluation: for `1 ≤ j` and any graph `H₀` on a nonempty vertex type
`W₀`, `multipartiteRamseyNumber₂ j H₀ (⊤ : SimpleGraph (Fin 1)) = 1`. -/
theorem multipartiteRamseyNumber₂_top_one_right {W₀ : Type*} {j : ℕ} (hj : 1 ≤ j) [Nonempty W₀]
    (H₀ : SimpleGraph W₀) :
    multipartiteRamseyNumber₂ j H₀ (⊤ : SimpleGraph (Fin 1)) = 1 := by
  rw [multipartiteRamseyNumber₂_comm]
  exact multipartiteRamseyNumber₂_top_one_left hj H₀

end ChromaticAndBoundary

/-! ### 5. Concrete Benchmark Evaluations -/

section Benchmarks

/-- Concrete finite benchmark evaluation: `m_2(K_2, K_2) = 1`. -/
theorem multipartiteRamseyNumber₂_two_top_two_top_two :
    multipartiteRamseyNumber₂ 2 (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 1 :=
  multipartiteRamseyNumber₂_eq_one_of_edgeRamseyNumber₂_le
    (edgeRamseyNumber₂_completeGraph_le_choose (by decide) (by decide))

/-- Concrete infinite benchmark evaluation: `m_2(K_3, K_2) = ⊤`. -/
theorem multipartiteRamseyNumber₂_two_top_three_top_two :
    multipartiteRamseyNumber₂ 2 (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)) = ⊤ :=
  multipartiteRamseyNumber₂_top_eq_top_of_lt (by decide) ⟨0, 1, by decide⟩

end Benchmarks

end PaperLib.SimpleGraph
