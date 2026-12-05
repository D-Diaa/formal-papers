module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Geometry.Group.WordMetric
public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.Basic
public import Mathlib.GroupTheory.GroupAction.Blocks

import PaperLib.GroupTheory.AsymptoticRigidity.GromovGrowth
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Cayley Graph Volume Bridges, Wolf Converse, and Imprimitivity Quotients

standard Lean axioms Cayley graph and quotient-graph bridges built on
`PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.Basic`:

1. **Canonical `SimpleGraph.mulCayley` bridge & Schreier finite-index QI**: injective
   left-translation homomorphism `SimpleGraph.mulCayleyLeftIsoHom`, exact ball identity
   $B_{\mathrm{Cay}(\Gamma, S)}(n, x) = x S^n$, equivalence with subset-level group growth,
   Schreier finite-index subgroup quasi-isometry, and `Group.prodIntSymmGenSet`.
2. **Wolf converse, Cayley quotient bridges & imprimitivity quotients**: pure-proof in Lean with
   standard axioms that
   `SimpleGraph.HasVirtuallyNilpotentQuotient` implies `SimpleGraph.HasPolynomialVolumeGrowth`,
   Cayley left-translation equivalence with `Group.IsVirtuallyNilpotent`, and the finite-orbit
   normal-subgroup block system (`MulAction.IsBlockSystem`) and quotient-graph quasi-isometry
   (`SimpleGraph.quotientGraph`).

## Main declarations

* `SimpleGraph.mulCayleyLeftIsoHom`, `SimpleGraph.hasBoundedDegree_mulCayley`,
  `SimpleGraph.locallyFiniteMulCayley`, `SimpleGraph.vertexMetricBall_mulCayley_eq`,
  `SimpleGraph.ncard_vertexMetricBall_mulCayley`,
  `Group.IsFiniteSymmGenSet.hasPolynomialVolumeGrowth_mulCayley_iff`,
  `Group.IsFiniteSymmGenSet.hasWeaklyPolynomialVolumeGrowth_mulCayley_iff`,
  `Group.IsFiniteSymmGenSet.isQuasiIsometry_mulCayley_of_finiteIndex_mulEquiv`,
  `Group.prodIntSymmGenSet`, `Group.isFiniteSymmGenSet_prodIntSymmGenSet`.
* `SimpleGraph.HasVirtuallyNilpotentQuotient.hasPolynomialVolumeGrowth`,
  `SimpleGraph.HasVirtuallyNilpotentQuotient.hasPolynomialVolumeGrowth_of_isPretransitive`,
  `Group.isVirtuallyNilpotent_congr`,
  `Group.isVirtuallyNilpotent_of_free_leftMul_quotient`,
  `Group.isVirtuallyNilpotent_of_hasVirtuallyNilpotentQuotient_leftMul`,
  `Group.hasVirtuallyNilpotentQuotient_leftMul_of_isVirtuallyNilpotent`,
  `SimpleGraph.isBlockSystem_orbit_of_normal`,
  `SimpleGraph.isQuasiIsometry_quotientGraph_orbitRel`.
-/

@[expose] public section

open Set
open scoped Pointwise

/-! ### Canonical `SimpleGraph.mulCayley` Bridge and Finite-Index Quasi-Isometry -/

namespace SimpleGraph

section MulCayleyBridge
variable {Γ : Type*} [Group Γ]

/-- Group homomorphism `Γ →* (mulCayley s ≃g mulCayley s)` sending `g` to left multiplication
`SimpleGraph.mulCayleyLeftIso s g`. -/
def mulCayleyLeftIsoHom (s : Set Γ) : Γ →* (mulCayley s ≃g mulCayley s) where
  toFun := mulCayleyLeftIso s
  map_one' := mulCayleyLeftIso_one s
  map_mul' := mulCayleyLeftIso_mul s

/-- Unfolding identity for `SimpleGraph.mulCayleyLeftIsoHom`. -/
theorem mulCayleyLeftIsoHom_def (s : Set Γ) :
    mulCayleyLeftIsoHom s =
      { toFun := mulCayleyLeftIso s
        map_one' := mulCayleyLeftIso_one s
        map_mul' := mulCayleyLeftIso_mul s } := rfl

/-- `SimpleGraph.mulCayleyLeftIsoHom s g` acts on vertices by left multiplication by `g`. -/
@[simp, grind =] theorem mulCayleyLeftIsoHom_apply (s : Set Γ) (g x : Γ) :
    mulCayleyLeftIsoHom s g x = g * x := rfl

/-- Left multiplication embeds `Γ` injectively into `Aut(mulCayley s)`. -/
theorem mulCayleyLeftIsoHom_injective (s : Set Γ) :
    Function.Injective (mulCayleyLeftIsoHom s) := fun g₁ g₂ h ↦ by
  simpa only [mulCayleyLeftIsoHom_apply, mul_one] using DFunLike.congr_fun h 1

/-- The left-multiplication subgroup `(mulCayleyLeftIsoHom s).range` acts transitively on `Γ`. -/
theorem isPretransitive_mulCayleyLeftIsoHom_range (s : Set Γ) :
    MulAction.IsPretransitive (mulCayleyLeftIsoHom s).range Γ :=
  ⟨fun u v ↦ ⟨⟨mulCayleyLeftIsoHom s (v * u⁻¹), v * u⁻¹, rfl⟩, inv_mul_cancel_right v u⟩⟩

/-- If `S ⊆ Γ` is finite and symmetric (`S⁻¹ = S`), then `SimpleGraph.mulCayley S` has bounded
degree `≤ S.ncard`. -/
theorem hasBoundedDegree_mulCayley {S : Set Γ} (hSymm : S⁻¹ = S) (hfin : S.Finite) :
    (mulCayley S).HasBoundedDegree S.ncard := by
  rw [hasBoundedDegree_iff_finite_ncard_le]
  intro x
  have hsub : (mulCayley S).neighborSet x ⊆ (x * ·) '' S := fun y hy ↦ by
    rcases (mulCayley_adj S x y).mp hy with ⟨-, h₁ | h₂⟩
    · exact ⟨x⁻¹ * y, h₁, mul_inv_cancel_left x y⟩
    · exact ⟨x⁻¹ * y, by rw [← hSymm, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂,
        mul_inv_cancel_left x y⟩
  have himg_fin : ((x * ·) '' S).Finite := hfin.image (x * ·)
  exact ⟨himg_fin.subset hsub, (Set.ncard_le_ncard hsub himg_fin).trans (Set.ncard_image_le hfin)⟩

/-- Local finiteness witness for `SimpleGraph.mulCayley S` whenever `S` is finite. -/
@[instance_reducible]
noncomputable def locallyFiniteMulCayley {S : Set Γ} (hfin : S.Finite) :
    (mulCayley S).LocallyFinite := fun x ↦ by
  have hsub : (mulCayley S).neighborSet x ⊆ (x * ·) '' (S ∪ S⁻¹) := fun y hy ↦ by
    rcases (mulCayley_adj S x y).mp hy with ⟨-, h₁ | h₂⟩
    · exact ⟨x⁻¹ * y, Or.inl h₁, mul_inv_cancel_left x y⟩
    · exact ⟨x⁻¹ * y, Or.inr (by rwa [Set.mem_inv, mul_inv_rev, inv_inv]), mul_inv_cancel_left x y⟩
  exact (((hfin.union hfin.inv).image (x * ·)).subset hsub).fintype

private lemma walk_inv_mul_mem_cayleyBall {S : Set Γ} (hSymm : S⁻¹ = S) {x y : Γ}
    (w : (mulCayley S).Walk x y) : x⁻¹ * y ∈ Group.cayleyBall S w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj _ ih =>
    rw [Walk.length_cons, Group.cayleyBall_def, pow_succ']
    have huv : u⁻¹ * v ∈ S := by
      rcases (mulCayley_adj S u v).mp hadj with ⟨-, h₁ | h₂⟩
      · exact h₁
      · rw [← hSymm, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂
    exact ⟨u⁻¹ * v, huv, v⁻¹ * z, ih, by group⟩

private lemma edist_mulCayley_le_of_inv_mul_mem {S : Set Γ} :
    ∀ (n : ℕ) {x y : Γ}, x⁻¹ * y ∈ Group.cayleyBall S n →
      (mulCayley S).edist x y ≤ (n : ℕ)
  | 0, x, y, hmem => by
    obtain rfl : x = y := inv_mul_eq_one.mp (by simpa [Group.cayleyBall_zero] using hmem); simp
  | n + 1, x, y, hmem => by
    rcases (Group.cayleyBall_succ S n ▸ hmem) with ⟨a, ha, s, hs, has⟩
    let z : Γ := x * a
    have hxz : (mulCayley S).edist x z ≤ (n : ℕ) :=
      edist_mulCayley_le_of_inv_mul_mem n (by simpa [z] using ha)
    have hzy_mem : z⁻¹ * y ∈ S := by
      have hcalc : z⁻¹ * y = s := by
        calc z⁻¹ * y = a⁻¹ * (x⁻¹ * y) := by dsimp [z]; group
          _ = a⁻¹ * (a * s) := by rw [← (has : a * s = x⁻¹ * y)]
          _ = s := inv_mul_cancel_left a s
      rwa [hcalc]
    have hzy : (mulCayley S).edist z y ≤ 1 := by
      by_cases hEq : z = y
      · subst hEq; simp
      · exact (Walk.cons ((mulCayley_adj S z y).mpr ⟨hEq, Or.inl hzy_mem⟩) .nil).edist_le
    calc (mulCayley S).edist x y
        ≤ (mulCayley S).edist x z + (mulCayley S).edist z y := (mulCayley S).edist_triangle
      _ ≤ (n : ℕ) + 1 := add_le_add hxz hzy
      _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- For a symmetric subset `S ⊆ Γ` containing `1`, the closed radius-`n` ball around `x` in
`SimpleGraph.mulCayley S` equals the left translate `x · S ^ n`. -/
theorem vertexMetricBall_mulCayley_eq {S : Set Γ} (hSymm : S⁻¹ = S) (h1 : (1 : Γ) ∈ S)
    (n : ℕ) (x : Γ) : (mulCayley S).vertexMetricBall n x = (x * ·) '' Group.cayleyBall S n := by
  ext y
  refine ⟨fun hy ↦ ?_, fun ⟨g, hg, hgx⟩ ↦ hgx ▸ ?_⟩
  · rw [mem_vertexMetricBall, edist_comm] at hy
    obtain ⟨w, hw⟩ := (edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hy)).exists_walk_length_eq_edist
    exact ⟨x⁻¹ * y,
      Group.cayleyBall_mono h1 (Nat.cast_le.mp (hw ▸ hy)) (walk_inv_mul_mem_cayleyBall hSymm w),
      mul_inv_cancel_left x y⟩
  · rw [mem_vertexMetricBall, edist_comm]
    exact edist_mulCayley_le_of_inv_mul_mem n (by simpa using hg)

/-- For a symmetric subset `S ⊆ Γ` containing `1`, every closed radius-`n` ball in
`SimpleGraph.mulCayley S` has cardinality `Group.cayleyGrowth S n`. -/
theorem ncard_vertexMetricBall_mulCayley {S : Set Γ} (hSymm : S⁻¹ = S) (h1 : (1 : Γ) ∈ S)
    (n : ℕ) (x : Γ) : ((mulCayley S).vertexMetricBall n x).ncard = Group.cayleyGrowth S n := by
  rw [vertexMetricBall_mulCayley_eq hSymm h1 n x,
    Set.ncard_image_of_injective _ (mul_right_injective x), Group.cayleyBall_def,
    Group.cayleyGrowth_def]

end MulCayleyBridge
end SimpleGraph

namespace Group
section MulCayleyGroupBridge

/-- Equivalence between `SimpleGraph.HasPolynomialVolumeGrowth` on `SimpleGraph.mulCayley S` and
`Group.HasPolynomialGrowthSet S`. -/
theorem IsFiniteSymmGenSet.hasPolynomialVolumeGrowth_mulCayley_iff {Γ : Type*} [Group Γ]
    {S : Set Γ} (hS : IsFiniteSymmGenSet S) :
    (SimpleGraph.mulCayley S).HasPolynomialVolumeGrowth ↔ HasPolynomialGrowthSet S := by
  rw [SimpleGraph.hasPolynomialVolumeGrowth_iff_exists_real]
  have hΔ := SimpleGraph.hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  refine ⟨fun ⟨C, hC, d, hd, hb⟩ ↦ ⟨C, hC, d, hd, fun n hn ↦ ?_⟩,
    fun ⟨C, hC, d, hd, hb⟩ ↦ ⟨C, hC, d, hd, fun x n hn ↦ ⟨hΔ.finite_vertexMetricBall n x, ?_⟩⟩⟩
  · rw [← SimpleGraph.ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem n 1]
    exact (hb 1 n hn).2
  · rw [SimpleGraph.ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem n x]; exact hb n hn

/-- Equivalence between `SimpleGraph.HasWeaklyPolynomialVolumeGrowth` on `SimpleGraph.mulCayley S`
and `Group.HasWeaklyPolynomialGrowthSet S`. -/
theorem IsFiniteSymmGenSet.hasWeaklyPolynomialVolumeGrowth_mulCayley_iff {Γ : Type*} [Group Γ]
    {S : Set Γ} (hS : IsFiniteSymmGenSet S) :
    (SimpleGraph.mulCayley S).HasWeaklyPolynomialVolumeGrowth ↔ HasWeaklyPolynomialGrowthSet S := by
  have hΔ := SimpleGraph.hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  refine ⟨fun ⟨C, hC, d, u, hu, hu0, hb⟩ ↦ ⟨C, hC, (d : ℝ), Nat.cast_nonneg d, u, hu, hu0, ?_⟩,
    fun ⟨C, hC, d, _, u, hu, hu0, hb⟩ ↦ ⟨C, hC, ⌈d⌉₊, u, hu, hu0, fun x k ↦
      ⟨hΔ.finite_vertexMetricBall (u k) x, ?_⟩⟩⟩
  · intro k; rw [Real.rpow_natCast,
      ← SimpleGraph.ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem (u k) 1]
    exact (hb 1 k).2
  · rw [SimpleGraph.ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem (u k) x]
    have huk1 : (1 : ℝ) ≤ (u k : ℝ) := by exact_mod_cast hu0.trans (hu.monotone (Nat.zero_le k))
    refine (hb k).trans ?_; rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le huk1 (Nat.le_ceil d)) hC.le

/-- **Schreier finite-index subgroup quasi-isometry**: if `H ≤ Γ` has finite index, `e : H ≃* Λ` is
a group isomorphism, and `S ⊆ Γ`, `T ⊆ Λ` are finite symmetric generating sets containing `1`, then
`y ↦ (e.symm y : Γ)` is a quasi-isometry from `SimpleGraph.mulCayley T` to
`SimpleGraph.mulCayley S`. -/
theorem IsFiniteSymmGenSet.isQuasiIsometry_mulCayley_of_finiteIndex_mulEquiv
    {Γ Λ : Type*} [Group Γ] [Group Λ] {S : Set Γ} (hS : IsFiniteSymmGenSet S)
    (H : Subgroup Γ) [H.FiniteIndex] (e : H ≃* Λ) {T : Set Λ} (hT : IsFiniteSymmGenSet T) :
    (SimpleGraph.mulCayley T).IsQuasiIsometry (SimpleGraph.mulCayley S)
      (fun y : Λ ↦ (e.symm y : Γ)) := by
  classical
  let G_T := SimpleGraph.mulCayley T
  let G_S := SimpleGraph.mulCayley S
  let ι : Λ → Γ := fun y ↦ (e.symm y : Γ)
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨R, _, hR_sub⟩ := hS.exists_subset_cayleyBall_of_finite
    (Set.finite_range (Quotient.out : Γ ⧸ H → Γ))
  obtain ⟨L₁, hL₁1, hL₁_sub⟩ := hS.exists_subset_cayleyBall_of_finite (hT.finite.image ι)
  let q₀ : Γ ⧸ H := QuotientGroup.mk 1
  let ρ : Γ ⧸ H → Γ := fun q ↦ if q = q₀ then 1 else (Quotient.out q)⁻¹
  let τ : Γ → Γ := fun x ↦ ρ (QuotientGroup.mk x⁻¹)
  have hτ_one : ∀ {x : Γ}, x ∈ H → τ x = 1 := fun {x} hx ↦ by
    have hq : (QuotientGroup.mk x⁻¹ : Γ ⧸ H) = q₀ := QuotientGroup.eq.mpr (by simpa using hx)
    simp [τ, ρ, hq]
  have hmul_τ : ∀ x : Γ, x * (τ x)⁻¹ ∈ H := fun x ↦ by
    by_cases hq : (QuotientGroup.mk x⁻¹ : Γ ⧸ H) = q₀
    · simpa [τ, ρ, hq] using QuotientGroup.eq.mp hq
    · let qx : Γ ⧸ H := QuotientGroup.mk x⁻¹
      have hrel : (Quotient.out qx)⁻¹ * x⁻¹ ∈ H := QuotientGroup.eq.mp (Quotient.out_eq qx)
      simpa [τ, ρ, qx, hq, mul_inv_rev] using H.inv_mem hrel
  have hτ_step : ∀ (x s : Γ), τ (x * s) = τ (τ x * s) := fun x s ↦ by
    apply congrArg ρ; apply QuotientGroup.eq.mpr
    have hcalc : ((x * s)⁻¹)⁻¹ * (τ x * s)⁻¹ = x * (τ x)⁻¹ := by group
    exact hcalc ▸ hmul_τ x
  let sch : (Γ ⧸ H) × Γ → Λ := fun p ↦
    e ⟨ρ p.1 * p.2 * (τ (ρ p.1 * p.2))⁻¹, hmul_τ (ρ p.1 * p.2)⟩
  obtain ⟨L₂, _, hL₂_sub⟩ := hT.exists_subset_cayleyBall_of_finite
    ((Set.finite_univ.prod hS.finite).image sch)
  have hsch_ind : ∀ (m : ℕ) {x : Γ}, x ∈ cayleyBall S m →
      e ⟨x * (τ x)⁻¹, hmul_τ x⟩ ∈ cayleyBall T (L₂ * m) := fun m ↦ by
    induction m with
    | zero =>
      intro x hx
      rcases Set.mem_singleton_iff.mp (cayleyBall_zero S ▸ hx) with rfl
      have he1 : e ⟨(1 : Γ) * (τ 1)⁻¹, hmul_τ 1⟩ = 1 := by simp [hτ_one H.one_mem]
      rw [he1, Nat.mul_zero, cayleyBall_zero]; rfl
    | succ m ih =>
      intro x hx
      rcases (cayleyBall_succ S m ▸ hx) with ⟨y, hy, s, hs, rfl⟩
      have hfactor : (⟨(y * s) * (τ (y * s))⁻¹, hmul_τ (y * s)⟩ : H) =
          ⟨y * (τ y)⁻¹, hmul_τ y⟩ * ⟨τ y * s * (τ (τ y * s))⁻¹, hmul_τ (τ y * s)⟩ := by
        ext; simp only [Subgroup.coe_mul, hτ_step y s]; group
      rw [hfactor, map_mul, Nat.mul_succ, cayleyBall_add]
      exact ⟨_, ih hy, _, hL₂_sub ⟨(QuotientGroup.mk y⁻¹, s), ⟨trivial, hs⟩, rfl⟩, rfl⟩
  let L : ℕ := max L₁ L₂
  rw [SimpleGraph.isQuasiIsometry_iff_exists_nat]
  refine ⟨L, 0, R, hL₁1.trans (Nat.le_max_left L₁ L₂), fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_,
    fun y₁ y₂ ↦ ?_, fun g ↦ ?_⟩
  · exact ⟨fun _ ↦ lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr
        (hS.connected_mulCayley (ι y₁) (ι y₂))),
      fun _ ↦ lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr
        (hT.connected_mulCayley y₁ y₂))⟩
  · obtain ⟨w, hw⟩ := (hS.connected_mulCayley (ι y₁) (ι y₂)).exists_walk_length_eq_edist
    have hτ_eq : τ ((ι y₁)⁻¹ * ι y₂) = 1 :=
      hτ_one (mul_mem (inv_mem (e.symm y₁).2) (e.symm y₂).2)
    have he_eq : e ⟨((ι y₁)⁻¹ * ι y₂) * (τ ((ι y₁)⁻¹ * ι y₂))⁻¹,
        hmul_τ ((ι y₁)⁻¹ * ι y₂)⟩ = y₁⁻¹ * y₂ := by
      have hsub : (⟨((ι y₁)⁻¹ * ι y₂) * (τ ((ι y₁)⁻¹ * ι y₂))⁻¹,
          hmul_τ ((ι y₁)⁻¹ * ι y₂)⟩ : H) = (e.symm y₁)⁻¹ * e.symm y₂ := by ext; simp [ι, hτ_eq]
      rw [hsub, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]
    have hmemT : y₁⁻¹ * y₂ ∈ cayleyBall T (L * w.length) :=
      cayleyBall_mono hT.one_mem (Nat.mul_le_mul_right w.length (Nat.le_max_right L₁ L₂))
        (he_eq ▸ hsch_ind w.length (SimpleGraph.walk_inv_mul_mem_cayleyBall hS.inv_eq_self w))
    calc G_T.edist y₁ y₂ ≤ ((L * w.length : ℕ) : ℕ∞) :=
          SimpleGraph.edist_mulCayley_le_of_inv_mul_mem _ hmemT
      _ = (L : ℕ∞) * G_S.edist (ι y₁) (ι y₂) + (0 : ℕ) := by
          rw [Nat.cast_zero, add_zero, Nat.cast_mul, hw]
  · obtain ⟨w, hw⟩ := (hT.connected_mulCayley y₁ y₂).exists_walk_length_eq_edist
    have hsub_pow : ∀ m : ℕ, ι '' cayleyBall T m ⊆ cayleyBall S (L₁ * m) := fun m ↦ by
      induction m with
      | zero =>
        rintro _ ⟨z, hz, rfl⟩
        rcases Set.mem_singleton_iff.mp (cayleyBall_zero T ▸ hz) with rfl; simp [ι]
      | succ m ih =>
        rintro _ ⟨z, hz, rfl⟩
        rcases (cayleyBall_succ T m ▸ hz) with ⟨a, ha, t, ht, rfl⟩
        rw [show ι (a * t) = ι a * ι t from by simp [ι], Nat.mul_succ, cayleyBall_add]
        exact ⟨ι a, ih ⟨a, ha, rfl⟩, ι t, hL₁_sub ⟨t, ht, rfl⟩, rfl⟩
    have hmemS : (ι y₁)⁻¹ * ι y₂ ∈ cayleyBall S (L * w.length) := by
      refine cayleyBall_mono hS.one_mem (Nat.mul_le_mul_right w.length (Nat.le_max_left L₁ L₂)) ?_
      rw [show (ι y₁)⁻¹ * ι y₂ = ι (y₁⁻¹ * y₂) from by simp [ι]]
      exact hsub_pow w.length
        ⟨y₁⁻¹ * y₂, SimpleGraph.walk_inv_mul_mem_cayleyBall hT.inv_eq_self w, rfl⟩
    calc G_S.edist (ι y₁) (ι y₂) ≤ ((L * w.length : ℕ) : ℕ∞) :=
          SimpleGraph.edist_mulCayley_le_of_inv_mul_mem _ hmemS
      _ = (L : ℕ∞) * G_T.edist y₁ y₂ + (0 : ℕ) := by
          rw [Nat.cast_zero, add_zero, Nat.cast_mul, hw]
  · let qg : Γ ⧸ H := QuotientGroup.mk g⁻¹
    let r : Γ := Quotient.out qg
    have hgr : g * r ∈ H := by
      simpa [mul_inv_rev] using H.inv_mem (QuotientGroup.eq.mp (Quotient.out_eq qg))
    refine ⟨e ⟨g * r, hgr⟩, ?_⟩
    rw [MulEquiv.symm_apply_apply]
    refine SimpleGraph.edist_mulCayley_le_of_inv_mul_mem R ?_
    rw [inv_mul_cancel_left]; exact hR_sub ⟨qg, rfl⟩

/-- Canonical five-element symmetric generating set `{(0, 0), (±1, 0), (0, ±1)}` of
`Multiplicative ℤ × Multiplicative ℤ` containing the identity. -/
def prodIntSymmGenSet : Set (Multiplicative ℤ × Multiplicative ℤ) :=
  ({(1, 1), (Multiplicative.ofAdd 1, 1), (Multiplicative.ofAdd (-1), 1),
    (1, Multiplicative.ofAdd 1), (1, Multiplicative.ofAdd (-1))} :
      Finset (Multiplicative ℤ × Multiplicative ℤ))

/-- Unfolding identity for `Group.prodIntSymmGenSet`. -/
theorem prodIntSymmGenSet_def :
    prodIntSymmGenSet =
      ({(1, 1), (Multiplicative.ofAdd 1, 1), (Multiplicative.ofAdd (-1), 1),
        (1, Multiplicative.ofAdd 1), (1, Multiplicative.ofAdd (-1))} :
          Finset (Multiplicative ℤ × Multiplicative ℤ)) := rfl

/-- Membership characterization for `Group.prodIntSymmGenSet`. -/
@[simp, grind =] theorem mem_prodIntSymmGenSet {p : Multiplicative ℤ × Multiplicative ℤ} :
    p ∈ prodIntSymmGenSet ↔
      p = (1, 1) ∨ p = (Multiplicative.ofAdd 1, 1) ∨ p = (Multiplicative.ofAdd (-1), 1) ∨
        p = (1, Multiplicative.ofAdd 1) ∨ p = (1, Multiplicative.ofAdd (-1)) := by
  simp [prodIntSymmGenSet]

/-- `Group.prodIntSymmGenSet` is a finite symmetric generating set containing `1` in
`Multiplicative ℤ × Multiplicative ℤ`. -/
theorem isFiniteSymmGenSet_prodIntSymmGenSet : IsFiniteSymmGenSet prodIntSymmGenSet := by
  refine ⟨Finset.finite_toSet _, by rw [← Prod.mk_one_one]; simp, ?_, top_unique fun ⟨a, b⟩ _ ↦ ?_⟩
  · have hsymm : ∀ q ∈ prodIntSymmGenSet, q⁻¹ ∈ prodIntSymmGenSet := fun q hq ↦ by
      rcases mem_prodIntSymmGenSet.mp hq with rfl | rfl | rfl | rfl | rfl <;> simp
    ext p; exact ⟨fun hp ↦ inv_inv p ▸ hsymm p⁻¹ hp, hsymm p⟩
  · let C := Subgroup.closure prodIntSymmGenSet
    have hzpow (x : Multiplicative ℤ) : Multiplicative.ofAdd 1 ^ Multiplicative.toAdd x = x := by
      rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
    have ha : (a, (1 : Multiplicative ℤ)) ∈ C := by
      rw [← hzpow a, ← MonoidHom.inl_apply, map_zpow]
      exact C.zpow_mem (Subgroup.subset_closure (by simp)) (Multiplicative.toAdd a)
    have hb : ((1 : Multiplicative ℤ), b) ∈ C := by
      rw [← hzpow b, ← MonoidHom.inr_apply, map_zpow]
      exact C.zpow_mem (Subgroup.subset_closure (by simp)) (Multiplicative.toAdd b)
    simpa using C.mul_mem ha hb

end MulCayleyGroupBridge
end Group

/-! ### Wolf Converse Direction, Cayley Quotient Bridges, and Block-System Quotients -/

section WolfConverseAndBridges

private lemma isVirtuallyNilpotent_of_mulEquiv {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (hA : Group.IsVirtuallyNilpotent A) : Group.IsVirtuallyNilpotent B := by
  rw [Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep] at hA ⊢
  obtain ⟨N, s, hNfi, hNnil⟩ := hA
  let N₂ : Subgroup B := N.comap f.symm.toMonoidHom
  have hN₂_fi : N₂.FiniteIndex :=
    ⟨by rw [Subgroup.index_comap_of_surjective N f.symm.surjective]; exact hNfi.index_ne_zero⟩
  let eN : N ≃* N₂ :=
    { toFun := fun x ↦ ⟨f x.1, by simp [N₂, x.2]⟩
      invFun := fun y ↦ ⟨f.symm y.1, y.2⟩
      left_inv := fun x ↦ by ext; exact f.symm_apply_apply x.1
      right_inv := fun y ↦ by ext; exact f.apply_symm_apply y.1
      map_mul' := fun x₁ x₂ ↦ by ext; exact map_mul f x₁.1 x₂.1 }
  exact ⟨N₂, s, hN₂_fi, (Group.isNilpotentOfStep_congr eN).mp hNnil⟩

/-- Virtual nilpotency is preserved under multiplicative group isomorphism. -/
theorem Group.isVirtuallyNilpotent_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsVirtuallyNilpotent G₁ ↔ Group.IsVirtuallyNilpotent G₂ :=
  ⟨isVirtuallyNilpotent_of_mulEquiv e, isVirtuallyNilpotent_of_mulEquiv e.symm⟩

/-- **Wolf converse direction (under standard Lean axioms)**: if `G` has bounded vertex degree and
admits a virtually
nilpotent quotient relative to `H ≤ (G ≃g G)`, then `G` has polynomial volume growth. -/
theorem SimpleGraph.HasVirtuallyNilpotentQuotient.hasPolynomialVolumeGrowth {V : Type*}
    {G : SimpleGraph V} {H : Subgroup (G ≃g G)} {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hq : G.HasVirtuallyNilpotentQuotient H) : G.HasPolynomialVolumeGrowth := by
  obtain ⟨_, _, _, hvn, _, hS, _, hQI⟩ := hq
  exact hQI.hasPolynomialVolumeGrowth_of_hasBoundedDegree hΔ
    (hS.hasPolynomialVolumeGrowth_mulCayley_iff.mpr (hvn.hasPolynomialGrowthSet hS))

/-- Locally finite pretransitive version of the Wolf converse direction: if `G` is locally finite
and `H ≤ (G ≃g G)` acts transitively on `V`, then `G.HasVirtuallyNilpotentQuotient H` implies
`G.HasPolynomialVolumeGrowth`. -/
theorem SimpleGraph.HasVirtuallyNilpotentQuotient.hasPolynomialVolumeGrowth_of_isPretransitive
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hq : G.HasVirtuallyNilpotentQuotient H) :
    G.HasPolynomialVolumeGrowth := by
  obtain ⟨Δ, hΔ⟩ := (SimpleGraph.isVertexTransitive_of_isPretransitive hpre).exists_hasBoundedDegree
  exact hq.hasPolynomialVolumeGrowth hΔ

/-- If `hom : Γ₀ →* (G ≃g G)` sends `1` to `g` (`∀ g, hom g 1 = g`) and `G` admits a virtually
nilpotent quotient relative to `hom.range`, then `Γ₀` is virtually nilpotent. -/
theorem Group.isVirtuallyNilpotent_of_free_leftMul_quotient {Γ₀ : Type*} [Group Γ₀]
    {G : SimpleGraph Γ₀} (hom : Γ₀ →* (G ≃g G)) (happly : ∀ g : Γ₀, hom g 1 = g)
    (hq : G.HasVirtuallyNilpotentQuotient hom.range) : Group.IsVirtuallyNilpotent Γ₀ := by
  have hinj : Function.Injective hom := fun g₁ g₂ h ↦ by
    have := DFunLike.congr_fun h 1; rwa [happly, happly] at this
  let H := hom.range
  obtain ⟨K, _, horb, hvnQ, -⟩ := hq
  let ev : H → Γ₀ := fun h ↦ h.1 1
  have hev_inj : Function.Injective ev := fun h₁ h₂ hEq ↦ by
    obtain ⟨g₁, hg₁⟩ := h₁.2; obtain ⟨g₂, hg₂⟩ := h₂.2
    apply Subtype.ext; rw [← hg₁, ← hg₂]; congr 1
    have h1 : hom g₁ 1 = hom g₂ 1 := hg₁.symm ▸ hg₂.symm ▸ hEq
    rwa [happly, happly] at h1
  have hK_fin : (K : Set H).Finite :=
    Set.Finite.of_finite_image
      ((horb 1).subset (by rintro _ ⟨h, hhK, rfl⟩; exact ⟨⟨h, hhK⟩, rfl⟩)) hev_inj.injOn
  obtain ⟨Q, s, hQfi, hQnil⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep (H ⧸ K)).mp hvnQ
  let π : H →* H ⧸ K := QuotientGroup.mk' K
  let H₀ : Subgroup H := Q.comap π
  have hH₀_fi : H₀.FiniteIndex :=
    ⟨Subgroup.index_comap_of_surjective Q (QuotientGroup.mk'_surjective K) ▸ hQfi.index_ne_zero⟩
  let K₀ : Subgroup H₀ := K.subgroupOf H₀
  have hK₀_fin : (K₀ : Set H₀).Finite :=
    Set.Finite.of_finite_image (hK_fin.subset fun _ ⟨_, hx, h⟩ ↦ h ▸ hx)
      H₀.subtype_injective.injOn
  let ψ : H₀ →* Q := (π.comp H₀.subtype).codRestrict Q (fun x ↦ x.2)
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective K q.1
    exact ⟨⟨h, Subgroup.mem_comap.mpr (hh.symm ▸ q.2)⟩, Subtype.ext hh⟩
  have hψ_ker : ψ.ker = K₀ := by
    ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one]
    exact (QuotientGroup.eq_one_iff (x : H)).trans Subgroup.mem_subgroupOf.symm
  let eQ : (H₀ ⧸ K₀) ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  obtain ⟨ΓH, hΓH_fi, hΓH_nil⟩ := Group.exists_finiteIndex_isNilpotentOfStep_of_quotient H₀ K₀
    hK₀_fin ((Group.isNilpotentOfStep_congr eQ).mpr hQnil)
  exact (Group.isVirtuallyNilpotent_congr (MonoidHom.ofInjective hinj)).mpr
    ((Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep H).mpr ⟨ΓH, s + 1, hΓH_fi, hΓH_nil⟩)

/-- If `SimpleGraph.mulCayley S₀` admits a virtually nilpotent quotient relative to the
left-translation subgroup `(SimpleGraph.mulCayleyLeftIsoHom S₀).range`, then `Γ₀` is virtually
nilpotent. -/
theorem Group.isVirtuallyNilpotent_of_hasVirtuallyNilpotentQuotient_leftMul {Γ₀ : Type*}
    [Group Γ₀] {S₀ : Set Γ₀}
    (hq : (SimpleGraph.mulCayley S₀).HasVirtuallyNilpotentQuotient
      (SimpleGraph.mulCayleyLeftIsoHom S₀).range) : Group.IsVirtuallyNilpotent Γ₀ :=
  Group.isVirtuallyNilpotent_of_free_leftMul_quotient
    (SimpleGraph.mulCayleyLeftIsoHom S₀) (fun g ↦ mul_one g) hq

/-- Conversely, if `Γ₀` is virtually nilpotent and generated by `S₀` (`Group.IsFiniteSymmGenSet`),
then `SimpleGraph.mulCayley S₀` admits a virtually nilpotent quotient relative to the
left-translation subgroup (with trivial kernel `K = ⊥`). -/
theorem Group.hasVirtuallyNilpotentQuotient_leftMul_of_isVirtuallyNilpotent {Γ₀ : Type*}
    [Group Γ₀] {S₀ : Set Γ₀} (hS₀ : Group.IsFiniteSymmGenSet S₀)
    (hvn : Group.IsVirtuallyNilpotent Γ₀) :
    (SimpleGraph.mulCayley S₀).HasVirtuallyNilpotentQuotient
      (SimpleGraph.mulCayleyLeftIsoHom S₀).range := by
  let e_tot := (MonoidHom.ofInjective (SimpleGraph.mulCayleyLeftIsoHom_injective S₀)).trans
    QuotientGroup.quotientBot.symm
  refine ⟨⊥, inferInstance, ?_, (Group.isVirtuallyNilpotent_congr e_tot).mp hvn, ?_⟩
  · intro x; refine (Set.finite_singleton x).subset ?_; rintro _ ⟨k, rfl⟩
    have hk : k = 1 := Subtype.ext (Subgroup.mem_bot.mp k.2)
    change k • x = x; rw [hk, one_smul]
  · let S := e_tot '' S₀
    have hS : Group.IsFiniteSymmGenSet S := by
      refine ⟨hS₀.finite.image e_tot, ⟨1, hS₀.one_mem, map_one e_tot⟩, ?_, top_unique fun q _ ↦ ?_⟩
      · ext q; simp only [S, Set.mem_inv, Set.mem_image]
        exact ⟨fun ⟨s, hs, hEq⟩ ↦ ⟨s⁻¹, hS₀.inv_eq_self ▸ Set.inv_mem_inv.mpr hs,
            by rw [map_inv, hEq, inv_inv]⟩,
          fun ⟨s, hs, hEq⟩ ↦ ⟨s⁻¹, hS₀.inv_eq_self ▸ Set.inv_mem_inv.mpr hs, hEq ▸ map_inv e_tot s⟩⟩
      · obtain ⟨g, rfl⟩ := e_tot.surjective q
        have hg : g ∈ Subgroup.closure S₀ := hS₀.closure_eq_top ▸ Subgroup.mem_top g
        exact Subgroup.closure_induction (fun s hs ↦ Subgroup.subset_closure ⟨s, hs, rfl⟩)
          (by simp) (fun _ _ _ _ ha hb ↦ by simpa only [map_mul] using mul_mem ha hb)
          (fun _ _ ha ↦ by simpa only [map_inv] using inv_mem ha) hg
    let φ_iso : SimpleGraph.mulCayley S₀ ≃g SimpleGraph.mulCayley S :=
      { toEquiv := e_tot.toEquiv
        map_rel_iff' := fun {x y} ↦ by
          rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj]
          have hmem : ∀ a b : Γ₀, (e_tot a)⁻¹ * e_tot b ∈ S ↔ a⁻¹ * b ∈ S₀ := fun a b ↦ by
            rw [← map_inv, ← map_mul]
            exact ⟨fun ⟨s, hs, hEq⟩ ↦ e_tot.injective hEq ▸ hs, fun h ↦ ⟨_, h, rfl⟩⟩
          exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg e_tot heq),
              h.imp (hmem x y).mp (hmem y x).mp⟩,
            fun ⟨hne, h⟩ ↦ ⟨e_tot.injective.ne hne, h.imp (hmem x y).mpr (hmem y x).mpr⟩⟩ }
    exact ⟨S, hS, e_tot, φ_iso.isQuasiIsometry⟩

namespace SimpleGraph

/-- A normal subgroup `K ◅ H` of automorphisms with finite orbits induces a finite-block
imprimitivity system `MulAction.IsBlockSystem H (Set.range fun x : V ↦ MulAction.orbit K x)`. -/
theorem isBlockSystem_orbit_of_normal {V : Type*} {G : SimpleGraph V}
    {H : Subgroup (G ≃g G)} (K : Subgroup H) [K.Normal]
    (horb : ∀ x : V, (MulAction.orbit K x).Finite) :
    MulAction.IsBlockSystem H (Set.range fun x : V ↦ MulAction.orbit K x) ∧
      ∀ B ∈ Set.range (fun x : V ↦ MulAction.orbit K x), B.Finite :=
  ⟨MulAction.IsBlockSystem.of_normal, by rintro _ ⟨x, rfl⟩; exact horb x⟩

private lemma edist_quotientGraph_le {V : Type*} (G : SimpleGraph V) (s : Setoid V) (x y : V) :
    (G.quotientGraph s).edist (Quotient.mk s x) (Quotient.mk s y) ≤ G.edist x y := by
  by_cases hr : G.Reachable x y
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
    rw [← hw]; clear hw hr
    induction w with
    | nil => simp
    | @cons u v z hadj q ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have huv : (G.quotientGraph s).edist (Quotient.mk s u) (Quotient.mk s v) ≤ 1 := by
        by_cases hEq : Quotient.mk s u = Quotient.mk s v
        · rw [hEq, edist_self]; exact zero_le
        · exact (Walk.cons (quotientGraph_adj_iff.mpr ⟨hEq, u, v, hadj, rfl, rfl⟩) .nil).edist_le
      calc (G.quotientGraph s).edist (Quotient.mk s u) (Quotient.mk s z)
          ≤ (G.quotientGraph s).edist (Quotient.mk s u) (Quotient.mk s v) +
              (G.quotientGraph s).edist (Quotient.mk s v) (Quotient.mk s z) :=
            (G.quotientGraph s).edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add huv ih
        _ = (q.length : ℕ∞) + 1 := add_comm _ _
  · rw [edist_eq_top_of_not_reachable hr]; exact le_top

/-- **Imprimitivity quotient-graph quasi-isometry**: if `G` is connected, `H ≤ (G ≃g G)` acts
transitively on `V`, and `K ◅ H` has finite orbits on `V`, then the orbit-quotient projection
`Quotient.mk (MulAction.orbitRel K V)` is a graph quasi-isometry
`G → G.quotientGraph (MulAction.orbitRel K V)`. -/
theorem isQuasiIsometry_quotientGraph_orbitRel {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (K : Subgroup H) [hK : K.Normal] (horb : ∀ x : V, (MulAction.orbit K x).Finite) :
    G.IsQuasiIsometry (G.quotientGraph (MulAction.orbitRel K V))
      (Quotient.mk (MulAction.orbitRel K V)) := by
  classical
  let s : Setoid V := MulAction.orbitRel K V
  let Q : SimpleGraph (Quotient s) := G.quotientGraph s
  let π : V → Quotient s := Quotient.mk s
  obtain ⟨x₀⟩ := hconn.nonempty
  let D₀ : ℕ := (horb x₀).toFinset.sup (fun y ↦ G.dist x₀ y)
  let D : ℕ := 2 * D₀
  have horb_diam₀ : ∀ u ∈ MulAction.orbit K x₀, ∀ v ∈ MulAction.orbit K x₀,
      G.edist u v ≤ (D : ℕ) := fun u hu v hv ↦ by
    have hu_le : G.edist u x₀ ≤ (D₀ : ℕ) := by
      rw [G.edist_comm, ← (hconn x₀ u).coe_dist_eq_edist, ENat.natCast_le_natCast]
      exact Finset.le_sup (f := fun y ↦ G.dist x₀ y) ((horb x₀).mem_toFinset.mpr hu)
    have hv_le : G.edist x₀ v ≤ (D₀ : ℕ) := by
      rw [← (hconn x₀ v).coe_dist_eq_edist, ENat.natCast_le_natCast]
      exact Finset.le_sup (f := fun y ↦ G.dist x₀ y) ((horb x₀).mem_toFinset.mpr hv)
    calc G.edist u v ≤ G.edist u x₀ + G.edist x₀ v := G.edist_triangle
      _ ≤ (D₀ : ℕ) + (D₀ : ℕ) := add_le_add hu_le hv_le
      _ = (D : ℕ) := by dsimp [D]; norm_cast; omega
  have hfiber_diam : ∀ {u v : V}, π u = π v → G.edist u v ≤ (D : ℕ) := fun {u v} huv ↦ by
    obtain ⟨h, hh⟩ := hpre.exists_smul_eq x₀ v
    have hconj : ∀ z ∈ MulAction.orbit K v, h⁻¹ • z ∈ MulAction.orbit K x₀ := by
      rintro z ⟨⟨k, hkK⟩, rfl⟩
      refine ⟨⟨h⁻¹ * k * h, by simpa [mul_assoc] using hK.conj_mem k hkK h⁻¹⟩, ?_⟩
      change (h⁻¹ * k * h) • x₀ = h⁻¹ • (k • v); rw [mul_smul, mul_smul, hh]
    exact (((h⁻¹ : H).1.edist_eq u v).symm) ▸
      horb_diam₀ _ (hconj u (Quotient.exact huv)) _ (hconj v (MulAction.mem_orbit_self v))
  have hwalk_bound : ∀ {c₁ c₂ : Quotient s} (p : Q.Walk c₁ c₂) {x y : V},
      π x = c₁ → π y = c₂ → G.edist x y ≤ (((D + 1) * p.length + D : ℕ) : ℕ∞) := fun p ↦ by
    induction p with
    | nil => intro x y hx hy; simpa using hfiber_diam (hx.trans hy.symm)
    | @cons c₁ c₂ c₃ hadj q ih =>
      intro x y hx hy
      obtain ⟨_, a, b, hab, ha, hb⟩ := quotientGraph_adj_iff.mp hadj
      calc G.edist x y ≤ G.edist x a + (G.edist a b + G.edist b y) :=
            G.edist_triangle.trans (add_le_add le_rfl G.edist_triangle)
        _ ≤ (D : ℕ) + (1 + (((D + 1) * q.length + D : ℕ) : ℕ∞)) :=
            add_le_add (hfiber_diam (hx.trans ha.symm))
              (add_le_add (Walk.cons hab .nil).edist_le (ih hb hy))
        _ = (((D + 1) * (Walk.cons hadj q).length + D : ℕ) : ℕ∞) := by
            rw [Walk.length_cons]; norm_cast; ring
  rw [isQuasiIsometry_iff_exists_isNatQuasiIsometryWith]
  refine ⟨D + 1, D, 0, Nat.succ_pos D, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun c ↦ ?_⟩
  · have hrQ : Q.Reachable (π x₁) (π x₂) :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top
        (edist_ne_top_iff_reachable.mpr (hconn x₁ x₂)) (edist_quotientGraph_le G s x₁ x₂))
    obtain ⟨p, hp⟩ := hrQ.exists_walk_length_eq_edist
    calc G.edist x₁ x₂ ≤ (((D + 1) * p.length + D : ℕ) : ℕ∞) := hwalk_bound p rfl rfl
      _ = ((D + 1 : ℕ) : ℕ∞) * Q.edist (π x₁) (π x₂) + (D : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_mul, hp]
  · calc Q.edist (π x₁) (π x₂) ≤ G.edist x₁ x₂ := edist_quotientGraph_le G s x₁ x₂
      _ = 1 * G.edist x₁ x₂ := (one_mul _).symm
      _ ≤ ((D + 1 : ℕ) : ℕ∞) * G.edist x₁ x₂ :=
          mul_le_mul_left (Nat.cast_le.mpr (Nat.succ_pos D)) _
      _ ≤ ((D + 1 : ℕ) : ℕ∞) * G.edist x₁ x₂ + (D : ℕ∞) := le_self_add
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact ⟨x, by simp⟩

end SimpleGraph
end WolfConverseAndBridges
