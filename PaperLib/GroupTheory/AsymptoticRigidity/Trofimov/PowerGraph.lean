module

public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.CayleyBridge
public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.SemidirectNilpotent

import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Orbit Power Graphs, Layer Degree Drop, and Quasi-Isometry Bridge

Under standard Lean axioms, geometric engine for the inductive descent of Trofimov's theorem:

1. **Quasi-isometry bridge**
   (`SimpleGraph.hasVirtuallyNilpotentQuotient_of_finite_orbit_and_stabilizer_image`):
   upgrades a finite-orbit normal subgroup `K ◁ H` with virtually nilpotent quotient `H ⧸ K` and
   finite stabilizer images `π(H_x)` to `G.HasVirtuallyNilpotentQuotient H`.
2. **Orbit power graphs** (`SimpleGraph.orbitPowGraph`, `SimpleGraph.orbitPowGraphIsoHom`):
   locally finite `R`-step graphs on invariant vertex subsets `A ⊆ V` with induced automorphism
   homomorphism and connectivity for finite-index orbits `V₀ = H₀ • x₀`.
3. **Layer degree drop** (`SimpleGraph.hasWeaklyPolynomialVolumeGrowth_ker_degree_drop`):
   disjoint `t^j`-translates of `V_N = ker(ψ) • x₀` lower the weakly polynomial volume growth
   exponent from `d + 1` to `d` on `orbitPowGraph G V_N R`.
4. **Power-graph connectivity stabilization** (`SimpleGraph.exists_connected_orbitPowGraph_ker`):
   weakly polynomial volume growth forces the ascending chain of reachability subgroups
   `N_R(R_m) ≤ ker(ψ)` to stabilize, yielding a connected orbit power graph on `V_N`.
-/

@[expose] public section

open Set Finset BigOperators
open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Quasi-Isometry Bridge to Virtually Nilpotent Quotients -/

section QuasiIsometryBridge

/-- Characterization of `mulCayley S` distances via `Group.cayleyBall`. -/
private lemma edist_mulCayley_le_iff {Γ : Type*} [Group Γ] {S : Set Γ}
    (hSymm : S⁻¹ = S) (h1 : (1 : Γ) ∈ S) {x y : Γ} {n : ℕ} :
    (mulCayley S).edist x y ≤ (n : ℕ) ↔ x⁻¹ * y ∈ Group.cayleyBall S n := by
  have hmem : y ∈ (mulCayley S).vertexMetricBall n x ↔ (mulCayley S).edist x y ≤ (n : ℕ) := by
    rw [mem_vertexMetricBall, edist_comm]
  rw [← hmem, vertexMetricBall_mulCayley_eq hSymm h1 n x]
  constructor
  · rintro ⟨g, hg, hgx⟩
    have : g = x⁻¹ * y := by rw [← hgx, inv_mul_cancel_left]
    rwa [← this]
  · intro h
    exact ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩

/-- **Quasi-isometry bridge**: if `K ◁ H` has finite vertex orbits on `V`, `H ⧸ K` is virtually
nilpotent, and every vertex stabilizer has finite image in `H ⧸ K`, then
`G.HasVirtuallyNilpotentQuotient H`. -/
theorem hasVirtuallyNilpotentQuotient_of_finite_orbit_and_stabilizer_image
    {V : Type*} [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (K : Subgroup H) [K.Normal]
    (horb : ∀ x : V, (MulAction.orbit K x).Finite)
    (hvn : Group.IsVirtuallyNilpotent (H ⧸ K))
    (hstab : ∀ x : V, ((QuotientGroup.mk' K) '' (MulAction.stabilizer H x : Set H)).Finite) :
    G.HasVirtuallyNilpotentQuotient H := by
  classical
  let x₀ : V := Classical.arbitrary V
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  let π : H →* H ⧸ K := QuotientGroup.mk' K
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective K
  obtain ⟨S₀, hS₀, -⟩ :=
    exists_isFiniteSymmGenSet_range_of_finite_stabilizer_image hΔ hconn hpre x₀ π (hstab x₀)
  let e : π.range ≃* H ⧸ K := MulEquiv.ofBijective π.range.subtype
    ⟨Subtype.val_injective, fun q ↦ let ⟨h, hh⟩ := hπ_surj q; ⟨⟨q, h, hh⟩, rfl⟩⟩
  let S : Set (H ⧸ K) := e '' S₀
  have hS : Group.IsFiniteSymmGenSet S := by
    refine ⟨hS₀.finite.image e, ⟨1, hS₀.one_mem, map_one e⟩, ?_, ?_⟩
    · ext q
      simp only [S, Set.mem_inv, Set.mem_image]
      constructor
      · rintro ⟨a, ha, haq⟩
        refine ⟨a⁻¹, hS₀.inv_eq_self ▸ Set.inv_mem_inv.mpr ha, ?_⟩
        rw [map_inv, haq, inv_inv]
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, hS₀.inv_eq_self ▸ Set.inv_mem_inv.mpr ha, map_inv e a⟩
    · have hmap : (Subgroup.closure S₀).map e.toMonoidHom = Subgroup.closure S := by
        simpa [S] using MonoidHom.map_closure e.toMonoidHom S₀
      rw [← hmap, hS₀.closure_eq_top]
      exact top_unique fun q _ ↦ ⟨e.symm q, trivial, e.apply_symm_apply q⟩
  choose hv hhv using fun v : V ↦ hpre.exists_smul_eq x₀ v
  let f : V → H ⧸ K := fun v ↦ π (hv v)
  let B1 : Set (H ⧸ K) := { q | ∃ h : H, π h = q ∧ G.dist x₀ (h • x₀) ≤ 1 }
  have hB1_fin : B1.Finite := by
    let P : Set (V × (H ⧸ K)) :=
      G.vertexMetricBall 1 x₀ ×ˢ (π '' (MulAction.stabilizer H x₀ : Set H))
    have hP_fin : P.Finite := (hΔ.finite_vertexMetricBall 1 x₀).prod (hstab x₀)
    have hsub : B1 ⊆ (fun p : V × (H ⧸ K) ↦ π (hv p.1) * p.2) '' P := by
      rintro q ⟨h, rfl, hdist⟩
      have hv_mem : h • x₀ ∈ G.vertexMetricBall 1 x₀ := by
        rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ (h • x₀)).coe_dist_eq_edist]
        exact Nat.cast_le.mpr hdist
      have hs_mem : (hv (h • x₀))⁻¹ * h ∈ MulAction.stabilizer H x₀ := by
        change ((hv (h • x₀))⁻¹ * h) • x₀ = x₀
        rw [mul_smul, inv_smul_eq_iff, hhv (h • x₀)]
      refine ⟨(h • x₀, π ((hv (h • x₀))⁻¹ * h)), ⟨hv_mem, ⟨_, hs_mem, rfl⟩⟩, ?_⟩
      dsimp only
      rw [← map_mul, mul_inv_cancel_left]
    exact (hP_fin.image _).subset hsub
  obtain ⟨L₁, hL₁_ge1, hB1_sub⟩ := hS.exists_subset_cayleyBall_of_finite hB1_fin
  have hstep_adj : ∀ {u v : V}, G.Adj u v → (mulCayley S).edist (f u) (f v) ≤ (L₁ : ℕ) := by
    intro u v hadj
    rw [edist_mulCayley_le_iff hS.inv_eq_self hS.one_mem]
    apply hB1_sub
    refine ⟨(hv u)⁻¹ * hv v, by simp [f, map_mul, map_inv], ?_⟩
    have heq : G.dist x₀ (((hv u)⁻¹ * hv v) • x₀) = G.dist u v := by
      have h1 := (hv u).1.dist_eq x₀ (((hv u)⁻¹ * hv v) • x₀)
      have h2 : (hv u).1 (((hv u)⁻¹ * hv v) • x₀) = v := by
        change (hv u) • (((hv u)⁻¹ * hv v) • x₀) = v
        rw [← mul_smul, mul_inv_cancel_left, hhv v]
      have h3 : (hv u).1 x₀ = u := hhv u
      rw [h2, h3] at h1
      exact h1.symm
    rw [heq]
    exact G.dist_le (Walk.cons hadj Walk.nil)
  have hupper : ∀ u v : V, (mulCayley S).edist (f u) (f v) ≤ (L₁ : ℕ∞) * G.edist u v := by
    have hwalk : ∀ {a b : V} (w : G.Walk a b),
        (mulCayley S).edist (f a) (f b) ≤ (L₁ : ℕ∞) * (w.length : ℕ∞) := by
      intro a b w
      induction w with
      | nil => simp
      | @cons a b c hab w' ih =>
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        calc (mulCayley S).edist (f a) (f c)
            ≤ (mulCayley S).edist (f a) (f b) + (mulCayley S).edist (f b) (f c) :=
              (mulCayley S).edist_triangle
          _ ≤ (L₁ : ℕ∞) + (L₁ : ℕ∞) * (w'.length : ℕ∞) := add_le_add (hstep_adj hab) ih
          _ = (L₁ : ℕ∞) * (w'.length : ℕ∞) + (L₁ : ℕ∞) := add_comm _ _
    intro u v
    obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_edist
    rw [← hw]
    exact hwalk w
  have hsurj_coarse : ∀ q : H ⧸ K, ∃ v : V, (mulCayley S).edist q (f v) ≤ (L₁ : ℕ) := by
    intro q
    obtain ⟨h, rfl⟩ := hπ_surj q
    refine ⟨h • x₀, ?_⟩
    rw [edist_comm, edist_mulCayley_le_iff hS.inv_eq_self hS.one_mem]
    apply hB1_sub
    refine ⟨(hv (h • x₀))⁻¹ * h, by simp [f, map_mul, map_inv], ?_⟩
    have hfix : ((hv (h • x₀))⁻¹ * h) • x₀ = x₀ := by
      rw [mul_smul, inv_smul_eq_iff, hhv (h • x₀)]
    rw [hfix]; simp
  let lift : H ⧸ K → H := Quotient.out
  have hπ_lift : ∀ q : H ⧸ K, π (lift q) = q := fun q ↦ Quotient.out_eq q
  let L₂ : ℕ := max 1 (hS.finite.toFinset.sup fun s ↦ G.dist x₀ (lift s • x₀))
  have hL₂_ge1 : 1 ≤ L₂ := le_max_left _ _
  let D_K : ℕ := (horb x₀).toFinset.sup fun y ↦ G.dist x₀ y
  have hlift_ball : ∀ (n : ℕ) {q : H ⧸ K}, q ∈ Group.cayleyBall S n →
      ∃ g : H, π g = q ∧ G.dist x₀ (g • x₀) ≤ L₂ * n := by
    intro n
    induction n with
    | zero =>
      intro q hq
      rcases Set.mem_singleton_iff.mp (Group.cayleyBall_zero S ▸ hq) with rfl
      exact ⟨1, map_one π, by simp⟩
    | succ n ih =>
      intro q hq
      rcases (Group.cayleyBall_succ S n ▸ hq) with ⟨a, ha, s, hs, rfl⟩
      obtain ⟨g₁, hg₁_eq, hg₁_dist⟩ := ih ha
      refine ⟨g₁ * lift s, by rw [map_mul, hg₁_eq, hπ_lift], ?_⟩
      have hstep_s : G.dist x₀ (lift s • x₀) ≤ L₂ :=
        le_trans (Finset.le_sup (f := fun s ↦ G.dist x₀ (lift s • x₀))
          (hS.finite.mem_toFinset.mpr hs)) (le_max_right _ _)
      have hshift : G.dist (g₁ • x₀) ((g₁ * lift s) • x₀) = G.dist x₀ (lift s • x₀) := by
        rw [mul_smul]; exact g₁.1.dist_eq x₀ (lift s • x₀)
      have htri := hconn.dist_triangle (u := x₀) (v := g₁ • x₀) (w := (g₁ * lift s) • x₀)
      rw [hshift] at htri
      have : L₂ * (n + 1) = L₂ * n + L₂ := by ring
      omega
  have hlower : ∀ u v : V,
      G.edist u v ≤ (L₂ : ℕ∞) * (mulCayley S).edist (f u) (f v) + (D_K : ℕ) := by
    intro u v
    let n : ℕ := (mulCayley S).dist (f u) (f v)
    have hn_edist : (mulCayley S).edist (f u) (f v) = (n : ℕ) :=
      ((hS.connected_mulCayley (f u) (f v)).coe_dist_eq_edist).symm
    have hmem : (f u)⁻¹ * f v ∈ Group.cayleyBall S n :=
      (edist_mulCayley_le_iff hS.inv_eq_self hS.one_mem).mp (hn_edist ▸ le_rfl)
    obtain ⟨g, hg_eq, hg_dist⟩ := hlift_ball n hmem
    let k : H := g⁻¹ * ((hv u)⁻¹ * hv v)
    have hk_mem : k ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      change π k = 1
      simp only [k, map_mul, map_inv, hg_eq, f]
      group
    have hk_dist : G.dist x₀ (k • x₀) ≤ D_K :=
      Finset.le_sup (f := fun y ↦ G.dist x₀ y)
        ((horb x₀).mem_toFinset.mpr ⟨⟨k, hk_mem⟩, rfl⟩)
    have hduv : G.dist u v ≤ L₂ * n + D_K := by
      have heq1 : G.dist u v = G.dist x₀ (((hv u)⁻¹ * hv v) • x₀) := by
        have h1 := (hv u).1.dist_eq x₀ (((hv u)⁻¹ * hv v) • x₀)
        have h2 : (hv u).1 (((hv u)⁻¹ * hv v) • x₀) = v := by
          change (hv u) • (((hv u)⁻¹ * hv v) • x₀) = v
          rw [← mul_smul, mul_inv_cancel_left, hhv v]
        rw [h2, show (hv u).1 x₀ = u from hhv u] at h1
        exact h1
      have heq2 : (hv u)⁻¹ * hv v = g * k := by dsimp only [k]; group
      rw [heq1, heq2]
      have hshift : G.dist (g • x₀) ((g * k) • x₀) = G.dist x₀ (k • x₀) := by
        rw [mul_smul]; exact g.1.dist_eq x₀ (k • x₀)
      have htri := hconn.dist_triangle (u := x₀) (v := g • x₀) (w := (g * k) • x₀)
      rw [hshift] at htri
      omega
    rw [hn_edist, ← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast hduv
  let L : ℕ := max L₁ L₂
  refine ⟨K, inferInstance, horb, hvn, S, hS, f, ?_⟩
  rw [SimpleGraph.isQuasiIsometry_iff_exists_nat]
  refine ⟨L, D_K, L₁, hL₁_ge1.trans (le_max_left _ _), fun u v ↦ ?_, fun u v ↦ ?_,
    fun u v ↦ ?_, hsurj_coarse⟩
  · exact ⟨fun _ ↦ lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr
        (hS.connected_mulCayley (f u) (f v))),
      fun _ ↦ lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hconn u v))⟩
  · calc G.edist u v ≤ (L₂ : ℕ∞) * (mulCayley S).edist (f u) (f v) + (D_K : ℕ) := hlower u v
      _ ≤ (L : ℕ∞) * (mulCayley S).edist (f u) (f v) + (D_K : ℕ) := by
        gcongr; exact_mod_cast le_max_right L₁ L₂
  · calc (mulCayley S).edist (f u) (f v) ≤ (L₁ : ℕ∞) * G.edist u v := hupper u v
      _ ≤ (L : ℕ∞) * G.edist u v := by gcongr; exact_mod_cast le_max_left L₁ L₂
      _ ≤ (L : ℕ∞) * G.edist u v + (D_K : ℕ) := le_self_add

end QuasiIsometryBridge

/-! ### 2. Orbit Power Graphs and Automorphism Actions -/

section OrbitPowerGraphs

/-- The `R`-step orbit power graph on a vertex subset `A ⊆ V`, joining distinct `u, v ∈ A` with
`G.dist u v ≤ R`. -/
def orbitPowGraph {V : Type*} (G : SimpleGraph V) (A : Set V) (R : ℕ) : SimpleGraph A where
  Adj u v := u ≠ v ∧ G.dist u.1 v.1 ≤ R
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [G.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.orbitPowGraph`. -/
@[simp, grind =]
theorem orbitPowGraph_adj {V : Type*} (G : SimpleGraph V) (A : Set V) (R : ℕ) (u v : A) :
    (orbitPowGraph G A R).Adj u v ↔ u ≠ v ∧ G.dist u.1 v.1 ≤ R := Iff.rfl

/-- Local finiteness of `orbitPowGraph G A R` inherited from bounded degree of `G`. -/
@[instance_reducible]
noncomputable def locallyFiniteOrbitPowGraph {V : Type*} {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (A : Set V) (R : ℕ) :
    (orbitPowGraph G A R).LocallyFinite := fun u ↦ by
  have hsub : (orbitPowGraph G A R).neighborSet u ⊆
      Subtype.val ⁻¹' G.vertexMetricBall R u.1 := fun v hv ↦ by
    rw [Set.mem_preimage, mem_vertexMetricBall, G.edist_comm,
      ← (hconn u.1 v.1).coe_dist_eq_edist]
    exact Nat.cast_le.mpr hv.2
  exact (((hΔ.finite_vertexMetricBall R u.1).preimage Subtype.val_injective.injOn).subset
    hsub).fintype

/-- A walk of length `n` in `orbitPowGraph G A R` moves by at most `R * n` in `G`. -/
theorem dist_le_mul_length_of_orbitPowGraph_walk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {A : Set V} {R : ℕ} {u v : A}
    (w : (orbitPowGraph G A R).Walk u v) : G.dist u.1 v.1 ≤ R * w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    rw [Walk.length_cons]
    have htri := hconn.dist_triangle (u := a.1) (v := b.1) (w := c.1)
    have h1 : G.dist a.1 b.1 ≤ R := hab.2
    have : R * (w'.length + 1) = R + R * w'.length := by ring
    omega

/-- Ball cardinality comparison between `orbitPowGraph G A R` and `A ∩ B_G(R * n, u)`. -/
theorem ncard_vertexMetricBall_orbitPowGraph_le {V : Type*} {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (A : Set V) (R n : ℕ) (u : A) :
    ((orbitPowGraph G A R).vertexMetricBall n u).ncard ≤
      (A ∩ G.vertexMetricBall (R * n) u.1).ncard := by
  have hsub : Subtype.val '' (orbitPowGraph G A R).vertexMetricBall n u ⊆
      A ∩ G.vertexMetricBall (R * n) u.1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.2, ?_⟩
    rw [mem_vertexMetricBall, edist_comm] at hv
    have hreach : (orbitPowGraph G A R).Reachable u v :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hv)
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
    have hlen : w.length ≤ n := Nat.cast_le.mp (hw ▸ hv)
    have hdist : G.dist u.1 v.1 ≤ R * n :=
      (dist_le_mul_length_of_orbitPowGraph_walk hconn w).trans (Nat.mul_le_mul_left R hlen)
    rw [mem_vertexMetricBall, G.edist_comm, ← (hconn u.1 v.1).coe_dist_eq_edist]
    exact Nat.cast_le.mpr hdist
  have hfin : (A ∩ G.vertexMetricBall (R * n) u.1).Finite :=
    (hΔ.finite_vertexMetricBall (R * n) u.1).subset Set.inter_subset_right
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard hsub hfin

/-- Automorphism action of a group `M` acting on `G` and preserving `A` on `orbitPowGraph G A R`. -/
def orbitPowGraphIsoHom {V : Type*} (G : SimpleGraph V) (A : Set V) (R : ℕ)
    {M : Type*} [Group M] (act : M →* (G ≃g G))
    (hinv : ∀ (m : M) (v : V), v ∈ A → act m v ∈ A) :
    M →* (orbitPowGraph G A R ≃g orbitPowGraph G A R) where
  toFun m :=
    { toFun := fun u ↦ ⟨act m u.1, hinv m u.1 u.2⟩
      invFun := fun u ↦ ⟨act m⁻¹ u.1, hinv m⁻¹ u.1 u.2⟩
      left_inv := fun u ↦ Subtype.ext (by
        change (act m⁻¹ * act m) u.1 = u.1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun u ↦ Subtype.ext (by
        change (act m * act m⁻¹) u.1 = u.1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl)
      map_rel_iff' := by
        intro u v
        simp only [orbitPowGraph_adj, Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq]
        rw [(act m).injective.eq_iff, (act m).dist_eq, Subtype.ext_iff] }
  map_one' := RelIso.ext fun u ↦ Subtype.ext (by simp)
  map_mul' a b := RelIso.ext fun u ↦ Subtype.ext (by simp [map_mul])

/-- Action formula for `SimpleGraph.orbitPowGraphIsoHom`. -/
@[simp, grind =]
theorem orbitPowGraphIsoHom_apply {V : Type*} (G : SimpleGraph V) (A : Set V) (R : ℕ)
    {M : Type*} [Group M] (act : M →* (G ≃g G))
    (hinv : ∀ (m : M) (v : V), v ∈ A → act m v ∈ A) (m : M) (u : A) :
    (orbitPowGraphIsoHom G A R act hinv m u).1 = act m u.1 := rfl

/-- The range of `orbitPowGraphIsoHom` acts transitively on any single `M`-orbit `A = M • x₀`. -/
theorem isPretransitive_orbitPowGraphIsoHom_range {V : Type*} (G : SimpleGraph V) (R : ℕ)
    {M : Type*} [Group M] (act : M →* (G ≃g G)) (x₀ : V)
    (A : Set V) (hA : A = { v : V | ∃ m : M, act m x₀ = v })
    (hinv : ∀ (m : M) (v : V), v ∈ A → act m v ∈ A) :
    MulAction.IsPretransitive (orbitPowGraphIsoHom G A R act hinv).range A := by
  refine ⟨fun u v ↦ ?_⟩
  have hu : u.1 ∈ { w : V | ∃ m : M, act m x₀ = w } := hA ▸ u.2
  have hv : v.1 ∈ { w : V | ∃ m : M, act m x₀ = w } := hA ▸ v.2
  obtain ⟨m₁, hm₁⟩ := hu
  obtain ⟨m₂, hm₂⟩ := hv
  refine ⟨⟨orbitPowGraphIsoHom G A R act hinv (m₂ * m₁⁻¹), ⟨m₂ * m₁⁻¹, rfl⟩⟩, Subtype.ext ?_⟩
  change act (m₂ * m₁⁻¹) u.1 = v.1
  rw [← hm₁, ← hm₂]
  change (act (m₂ * m₁⁻¹) * act m₁) x₀ = act m₂ x₀
  rw [← map_mul, inv_mul_cancel_right]

/-- Strictly monotone sequences on `ℕ` grow at least linearly: `u a + b ≤ u (a + b)`. -/
private lemma strictMono_add_le {u : ℕ → ℕ} (hu : StrictMono u) (a b : ℕ) :
    u a + b ≤ u (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hlt : u (a + b) < u (a + (b + 1)) := hu (by omega)
    omega

/-- Any vertex-transitive `orbitPowGraph G A R` (`R ≥ 1`) inherits weakly polynomial volume growth
from `G`. -/
theorem hasWeaklyPolynomialVolumeGrowth_orbitPowGraph {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hweak : G.HasWeaklyPolynomialVolumeGrowth)
    (A : Set V) (R : ℕ) (hR : 1 ≤ R) :
    (orbitPowGraph G A R).HasWeaklyPolynomialVolumeGrowth := by
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  let _ : (orbitPowGraph G A R).LocallyFinite := locallyFiniteOrbitPowGraph hΔ hconn A R
  obtain ⟨C, hC, d, u, hu_mono, hu_pos, hbound⟩ := hweak
  let w : ℕ → ℕ := fun k ↦ u (k * R + R) / R
  have hw_mono : StrictMono w := fun a b hab ↦ by
    have hstep : u (a * R + R) + R ≤ u (b * R + R) := by
      have hle : (a * R + R) + R ≤ b * R + R := by nlinarith
      calc u (a * R + R) + R ≤ u ((a * R + R) + R) := strictMono_add_le hu_mono _ _
        _ ≤ u (b * R + R) := hu_mono.monotone hle
    have hdiv : u (a * R + R) / R + 1 ≤ u (b * R + R) / R := by
      rw [← Nat.add_div_right _ (by omega : 0 < R)]
      exact Nat.div_le_div_right hstep
    exact Nat.lt_of_succ_le hdiv
  have hw_pos : 1 ≤ w 0 := by
    have h1 : R ≤ u R := by
      have h2 := strictMono_add_le hu_mono 0 R
      rw [zero_add] at h2
      omega
    simpa [w] using (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr (by simpa using h1)
  refine ⟨C * (2 * (R : ℝ)) ^ d, by positivity, d, w, hw_mono, hw_pos, fun x k ↦ ?_⟩
  have hfin_G : (G.vertexMetricBall (R * w k) x.1).Finite :=
    hΔ.finite_vertexMetricBall (R * w k) x.1
  have hfin_pow : ((orbitPowGraph G A R).vertexMetricBall (w k) x).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine hfin_G.subset fun y hy ↦ ?_
    rcases hy with ⟨v, hv, rfl⟩
    rw [mem_vertexMetricBall, edist_comm] at hv
    obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (w k)) hv)).exists_walk_length_eq_edist
    have hdist : G.dist x.1 v.1 ≤ R * w k :=
      (dist_le_mul_length_of_orbitPowGraph_walk hconn p).trans
        (Nat.mul_le_mul_left R (Nat.cast_le.mp (hp ▸ hv)))
    rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x.1 v.1).coe_dist_eq_edist]
    exact Nat.cast_le.mpr hdist
  refine ⟨hfin_pow, ?_⟩
  have hRw_le : R * w k ≤ u (k * R + R) := Nat.mul_div_le (u (k * R + R)) R
  have hball_le : ((orbitPowGraph G A R).vertexMetricBall (w k) x).ncard ≤
      (G.vertexMetricBall (u (k * R + R)) x.1).ncard := by
    calc ((orbitPowGraph G A R).vertexMetricBall (w k) x).ncard
        ≤ (A ∩ G.vertexMetricBall (R * w k) x.1).ncard :=
          ncard_vertexMetricBall_orbitPowGraph_le hΔ hconn A R (w k) x
      _ ≤ (G.vertexMetricBall (R * w k) x.1).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right hfin_G
      _ ≤ (G.vertexMetricBall (u (k * R + R)) x.1).ncard :=
          Set.ncard_le_ncard (fun y hy ↦ by
            rw [mem_vertexMetricBall] at hy ⊢
            exact hy.trans (Nat.cast_le.mpr hRw_le))
            (hΔ.finite_vertexMetricBall _ x.1)
  have hu_le : (u (k * R + R) : ℝ) ≤ 2 * (R : ℝ) * (w k : ℝ) := by
    have hwk1 : 1 ≤ w k := hw_pos.trans (hw_mono.monotone (Nat.zero_le k))
    have hlt : u (k * R + R) < R * (w k + 1) := by
      have := Nat.lt_mul_div_succ (u (k * R + R)) (by omega : 0 < R)
      simpa [w, mul_comm] using this
    have hnat : u (k * R + R) ≤ 2 * R * w k := by nlinarith
    exact_mod_cast hnat
  calc (((orbitPowGraph G A R).vertexMetricBall (w k) x).ncard : ℝ)
      ≤ ((G.vertexMetricBall (u (k * R + R)) x.1).ncard : ℝ) := by exact_mod_cast hball_le
    _ ≤ C * (u (k * R + R) : ℝ) ^ d := (hbound x.1 (k * R + R)).2
    _ ≤ C * (2 * (R : ℝ) * (w k : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu_le d) hC.le
    _ = C * (2 * (R : ℝ)) ^ d * (w k : ℝ) ^ d := by rw [mul_pow]; ring

/-- Connectivity of the orbit power graph `orbitPowGraph G V₀ R₀` for any normal finite-index
subgroup `H₀ ◁ H`, where `V₀ = H₀ • x₀`. -/
theorem exists_connected_orbitPowGraph_of_finiteIndex {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (H₀ : Subgroup H) [hH₀_norm : H₀.Normal] [hH₀_fi : H₀.FiniteIndex] (x₀ : V) :
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ (orbitPowGraph G { v : V | ∃ h : H₀, h.1 • x₀ = v } R₀).Connected := by
  classical
  let V₀ : Set V := { v : V | ∃ h : H₀, h.1 • x₀ = v }
  have : Nonempty V₀ := ⟨⟨x₀, ⟨1, one_smul _ _⟩⟩⟩
  have : Finite (H ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (H ⧸ H₀) := Fintype.ofFinite (H ⧸ H₀)
  let D₀ : ℕ := Finset.univ.sup fun q : H ⧸ H₀ ↦ G.dist x₀ (Quotient.out q • x₀)
  let R₀ : ℕ := 2 * D₀ + 1
  have hcover : ∀ w : V, ∃ v : V₀, G.dist w v.1 ≤ D₀ := fun w ↦ by
    obtain ⟨h, rfl⟩ := hpre.exists_smul_eq x₀ w
    let q : H ⧸ H₀ := QuotientGroup.mk h
    let r : H := Quotient.out q
    have hrel : r⁻¹ * h ∈ H₀ := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hhr : h * r⁻¹ ∈ H₀ := by
      have := hH₀_norm.conj_mem (r⁻¹ * h) hrel r
      simpa [mul_assoc] using this
    refine ⟨⟨(h * r⁻¹) • x₀, ⟨⟨h * r⁻¹, hhr⟩, rfl⟩⟩, ?_⟩
    have h1 : G.dist (h • x₀) ((h * r⁻¹) • x₀) = G.dist x₀ (r⁻¹ • x₀) := by
      rw [mul_smul]; exact h.1.dist_eq x₀ (r⁻¹ • x₀)
    have h2 : G.dist x₀ (r⁻¹ • x₀) = G.dist (r • x₀) x₀ := by
      have := r.1.dist_eq x₀ (r⁻¹ • x₀)
      have hrr : r.1 (r⁻¹ • x₀) = x₀ := by change r • (r⁻¹ • x₀) = x₀; rw [smul_inv_smul]
      rw [hrr] at this; exact this.symm
    rw [h1, h2, G.dist_comm]
    exact Finset.le_sup (f := fun q : H ⧸ H₀ ↦ G.dist x₀ (Quotient.out q • x₀)) (Finset.mem_univ q)
  refine ⟨R₀, by omega, ⟨fun u v ↦ ?_⟩⟩
  have hwalk : ∀ {a b : V} (p : G.Walk a b) (a' b' : V₀),
      G.dist a a'.1 ≤ D₀ → G.dist b b'.1 ≤ D₀ → (orbitPowGraph G V₀ R₀).Reachable a' b' := by
    intro a b p
    induction p with
    | @nil a =>
      intro a' b' ha' hb'
      by_cases hEq : a' = b'
      · subst hEq; exact Reachable.refl _
      · have htri := hconn.dist_triangle (u := a'.1) (v := a) (w := b'.1)
        rw [G.dist_comm (u := a'.1) (v := a)] at htri
        have hadj : (orbitPowGraph G V₀ R₀).Adj a' b' := ⟨hEq, by omega⟩
        exact hadj.reachable
    | @cons a b c hab p' ih =>
      intro a' c' ha' hc'
      obtain ⟨b', hb'⟩ := hcover b
      have hstep : (orbitPowGraph G V₀ R₀).Reachable a' b' := by
        by_cases hEq : a' = b'
        · subst hEq; exact Reachable.refl _
        · have ht1 := hconn.dist_triangle (u := a'.1) (v := a) (w := b'.1)
          have ht2 := hconn.dist_triangle (u := a) (v := b) (w := b'.1)
          have h1 : G.dist a b ≤ 1 := G.dist_le (Walk.cons hab Walk.nil)
          rw [G.dist_comm (u := a'.1) (v := a)] at ht1
          have hadj : (orbitPowGraph G V₀ R₀).Adj a' b' := ⟨hEq, by omega⟩
          exact hadj.reachable
      exact hstep.trans (ih b' c' hb' hc')
  obtain ⟨p⟩ := hconn u.1 v.1
  exact hwalk p u v (by simp) (by simp)

end OrbitPowerGraphs

/-! ### 3. Layer Degree Drop and Power-Graph Stabilization for `ker(ψ)` -/

section KernelPowerGraph

/-- Distance moved by a natural power of an automorphism `t` is at most `n * dist x₀ (t • x₀)`. -/
private lemma dist_pow_smul_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (t : H) (x₀ : V) (n : ℕ) :
    G.dist x₀ ((t ^ n) • x₀) ≤ n * G.dist x₀ (t • x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have htri := hconn.dist_triangle (u := x₀) (v := t • x₀) (w := (t * t ^ n) • x₀)
    have hshift : G.dist (t • x₀) ((t * t ^ n) • x₀) = G.dist x₀ ((t ^ n) • x₀) := by
      rw [mul_smul]; exact t.1.dist_eq x₀ ((t ^ n) • x₀)
    rw [hshift] at htri
    have : (n + 1) * G.dist x₀ (t • x₀) = G.dist x₀ (t • x₀) + n * G.dist x₀ (t • x₀) := by ring
    omega

/-- Distance moved by an integer power of `t` is at most `z.natAbs * dist x₀ (t • x₀)`. -/
private lemma dist_zpow_smul_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (t : H) (x₀ : V) (z : ℤ) :
    G.dist x₀ ((t ^ z) • x₀) ≤ z.natAbs * G.dist x₀ (t • x₀) := by
  cases z with
  | ofNat n =>
    simpa [Int.ofNat_eq_natCast, zpow_natCast] using dist_pow_smul_le hconn t x₀ n
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : G.dist x₀ (((t ^ (n + 1))⁻¹) • x₀) = G.dist x₀ ((t ^ (n + 1)) • x₀) := by
      have h1 := (t ^ (n + 1)).1.dist_eq x₀ (((t ^ (n + 1))⁻¹) • x₀)
      have h2 : (t ^ (n + 1)).1 (((t ^ (n + 1))⁻¹) • x₀) = x₀ := by
        change (t ^ (n + 1)) • (((t ^ (n + 1))⁻¹) • x₀) = x₀; rw [smul_inv_smul]
      rw [h2, G.dist_comm] at h1
      exact h1.symm
    rw [hinv]
    simpa [Int.natAbs_negSucc] using dist_pow_smul_le hconn t x₀ (n + 1)

/-- **Layer degree drop**: for `ψ : H₀ →* Multiplicative ℤ` vanishing on `H₀ ∩ stabilizer H x₀`
and `V_N = ker(ψ) • x₀`, degree-`(d + 1)` weakly polynomial volume growth of `G` descends to
degree-`d` weakly polynomial volume growth on `orbitPowGraph G V_N R` (`R ≥ 1`). -/
theorem hasWeaklyPolynomialVolumeGrowth_ker_degree_drop
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (x₀ : V) (H₀ : Subgroup H)
    (ψ : H₀ →* Multiplicative ℤ) (hψ_surj : Function.Surjective ψ)
    (hψ_stab : (MulAction.stabilizer H x₀).subgroupOf H₀ ≤ ψ.ker)
    (d : ℕ) (C : ℝ) (hC : 0 < C) (u : ℕ → ℕ) (hu_mono : StrictMono u) (hu_pos : 1 ≤ u 0)
    (hbound : ∀ (x : V) (k : ℕ), (G.vertexMetricBall (u k) x).Finite ∧
      ((G.vertexMetricBall (u k) x).ncard : ℝ) ≤ C * (u k : ℝ) ^ (d + 1))
    (R : ℕ) (hR : 1 ≤ R) :
    let V_N : Set V := { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v }
    let G_N := orbitPowGraph G V_N R
    ∃ C' : ℝ, 0 < C' ∧ ∃ w : ℕ → ℕ, StrictMono w ∧ 1 ≤ w 0 ∧
      ∀ (x : V_N) (k : ℕ), (G_N.vertexMetricBall (w k) x).Finite ∧
        ((G_N.vertexMetricBall (w k) x).ncard : ℝ) ≤ C' * (w k : ℝ) ^ d := by
  classical
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  let V_N : Set V := { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v }
  let G_N := orbitPowGraph G V_N R
  let actN : ψ.ker →* (G ≃g G) := (H.subtype.comp H₀.subtype).comp ψ.ker.subtype
  have hinvN : ∀ (n : ψ.ker) (v : V), v ∈ V_N → actN n v ∈ V_N := by
    rintro n _ ⟨m, rfl⟩
    exact ⟨n * m, by simp [actN, mul_smul]; rfl⟩
  have hpreN : MulAction.IsPretransitive (orbitPowGraphIsoHom G V_N R actN hinvN).range V_N :=
    isPretransitive_orbitPowGraphIsoHom_range G R actN x₀ V_N rfl hinvN
  have hvtN : G_N.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpreN
  let _ : G_N.LocallyFinite := locallyFiniteOrbitPowGraph hΔ hconn V_N R
  obtain ⟨ΔN, hΔN⟩ := hvtN.exists_hasBoundedDegree
  obtain ⟨t, ht⟩ := hψ_surj (Multiplicative.ofAdd 1)
  let L_t : ℕ := G.dist x₀ (t.1 • x₀)
  have hLt_pos : 1 ≤ L_t := by
    by_contra h0
    have hzero : G.dist x₀ (t.1 • x₀) = 0 := by omega
    have hfix : t.1 • x₀ = x₀ := (hconn.dist_eq_zero_iff.mp hzero).symm
    have hker : ψ t = 1 := hψ_stab hfix
    rw [ht] at hker
    exact (by decide : (1 : ℤ) ≠ 0) (Multiplicative.ofAdd.injective hker)
  have hdisj : ∀ (j₁ j₂ : ℤ) (y₁ y₂ : V_N),
      (t ^ j₁).1 • y₁.1 = (t ^ j₂).1 • y₂.1 → j₁ = j₂ := by
    rintro j₁ j₂ ⟨_, ⟨n₁, rfl⟩⟩ ⟨_, ⟨n₂, rfl⟩⟩ hEq
    have hfix : ((t ^ j₂ * n₂.1)⁻¹ * (t ^ j₁ * n₁.1)).1 • x₀ = x₀ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
      rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
      exact hEq
    have hker : ψ ((t ^ j₂ * n₂.1)⁻¹ * (t ^ j₁ * n₁.1)) = 1 := hψ_stab hfix
    have h1 : (ψ t ^ j₂)⁻¹ * (ψ t ^ j₁) = 1 := by
      simpa [map_mul, map_inv, map_zpow, MonoidHom.mem_ker.mp n₁.2,
        MonoidHom.mem_ker.mp n₂.2] using hker
    have h2 : ψ t ^ j₁ = ψ t ^ j₂ := (inv_mul_eq_one.mp h1).symm
    rw [ht] at h2
    have hadd := congrArg Multiplicative.toAdd h2
    simpa [toAdd_zpow] using hadd
  have hslice_le : ∀ m : ℕ, 1 ≤ m →
      (m / L_t + 1) * (V_N ∩ G.vertexMetricBall m x₀).ncard ≤
        (G.vertexMetricBall (2 * m) x₀).ncard := by
    intro m _
    let S_m : Set V := V_N ∩ G.vertexMetricBall m x₀
    have hSm_fin : S_m.Finite := (hΔ.finite_vertexMetricBall m x₀).subset Set.inter_subset_right
    let Φ : Fin (m / L_t + 1) × S_m → V := fun p ↦ (t ^ (p.1 : ℕ)).1 • p.2.1
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨j₁, ⟨y₁, hy₁⟩⟩ ⟨j₂, ⟨y₂, hy₂⟩⟩ hEq
      have hjz : (j₁ : ℤ) = (j₂ : ℤ) :=
        hdisj (j₁ : ℤ) (j₂ : ℤ) ⟨y₁, hy₁.1⟩ ⟨y₂, hy₂.1⟩ (by simpa [Φ, zpow_natCast] using hEq)
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      have hy : y₁ = y₂ := ((t ^ (j₁ : ℕ)).1.1).injective hEq
      exact Prod.ext rfl (Subtype.ext hy)
    have hΦ_range : Set.range Φ ⊆ G.vertexMetricBall (2 * m) x₀ := by
      rintro _ ⟨⟨j, ⟨y, hyN, hyB⟩⟩, rfl⟩
      rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ y).coe_dist_eq_edist] at hyB
      have hdy : G.dist x₀ y ≤ m := Nat.cast_le.mp hyB
      have hdt : G.dist x₀ ((t ^ (j : ℕ)).1 • x₀) ≤ m := by
        have h1 := dist_pow_smul_le hconn t.1 x₀ (j : ℕ)
        have h2 : (j : ℕ) ≤ m / L_t := Nat.lt_succ_iff.mp j.2
        calc G.dist x₀ ((t ^ (j : ℕ)).1 • x₀) ≤ (j : ℕ) * L_t := by simpa [L_t] using h1
          _ ≤ (m / L_t) * L_t := Nat.mul_le_mul_right L_t h2
          _ ≤ m := Nat.div_mul_le_self m L_t
      have hshift : G.dist ((t ^ (j : ℕ)).1 • x₀) ((t ^ (j : ℕ)).1 • y) = G.dist x₀ y :=
        (t ^ (j : ℕ)).1.1.dist_eq x₀ y
      have htri := hconn.dist_triangle (u := x₀) (v := (t ^ (j : ℕ)).1 • x₀)
        (w := (t ^ (j : ℕ)).1 • y)
      rw [hshift] at htri
      rw [mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ ((t ^ (j : ℕ)).1 • y)).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (by omega)
    have hfin_2m : (G.vertexMetricBall (2 * m) x₀).Finite :=
      hΔ.finite_vertexMetricBall (2 * m) x₀
    let _ : Finite S_m := hSm_fin.to_subtype
    have hSm_card : Nat.card S_m = S_m.ncard := (Set.ncard_def S_m).symm
    have hcard' := Set.ncard_le_ncard hΦ_range hfin_2m
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hΦ_inj, Set.ncard_univ,
      Nat.card_prod, Nat.card_fin, hSm_card] at hcard'
    exact hcard'
  let M_step : ℕ := 2 * R
  let w : ℕ → ℕ := fun k ↦ u (k * M_step + M_step) / M_step
  have hw_mono : StrictMono w := fun a b hab ↦ by
    have hstep : u (a * M_step + M_step) + M_step ≤ u (b * M_step + M_step) := by
      have hle : (a * M_step + M_step) + M_step ≤ b * M_step + M_step := by nlinarith
      calc u (a * M_step + M_step) + M_step ≤ u ((a * M_step + M_step) + M_step) :=
            strictMono_add_le hu_mono _ _
        _ ≤ u (b * M_step + M_step) := hu_mono.monotone hle
    have hdiv : u (a * M_step + M_step) / M_step + 1 ≤ u (b * M_step + M_step) / M_step := by
      rw [← Nat.add_div_right _ (by omega : 0 < M_step)]
      exact Nat.div_le_div_right hstep
    exact Nat.lt_of_succ_le hdiv
  have hw_pos : 1 ≤ w 0 := by
    have h1 : M_step ≤ u M_step := by
      have h2 := strictMono_add_le hu_mono 0 M_step
      rw [zero_add] at h2
      omega
    simpa [w] using (Nat.le_div_iff_mul_le (by omega : 0 < M_step)).mpr (by simpa using h1)
  let C' : ℝ := C * (L_t : ℝ) * (4 * (R : ℝ)) ^ (d + 1) / (R : ℝ)
  have hC'_pos : 0 < C' := by positivity
  let v₀ : V_N := ⟨x₀, ⟨1, one_smul _ _⟩⟩
  refine ⟨C', hC'_pos, w, hw_mono, hw_pos, fun x k ↦ ⟨hΔN.finite_vertexMetricBall (w k) x, ?_⟩⟩
  rw [hvtN.ncard_vertexMetricBall_eq (w k) x v₀]
  have hwk1 : 1 ≤ w k := hw_pos.trans (hw_mono.monotone (Nat.zero_le k))
  let m : ℕ := R * w k
  have hm_ge1 : 1 ≤ m := Nat.mul_le_mul hR hwk1
  have h2m_le : 2 * m ≤ u (k * M_step + M_step) := by
    have : 2 * m = M_step * w k := by dsimp only [m, M_step]; ring
    rw [this]; exact Nat.mul_div_le (u (k * M_step + M_step)) M_step
  have hu_le : (u (k * M_step + M_step) : ℝ) ≤ 4 * (R : ℝ) * (w k : ℝ) := by
    have hlt : u (k * M_step + M_step) < M_step * (w k + 1) := by
      have := Nat.lt_mul_div_succ (u (k * M_step + M_step)) (by omega : 0 < M_step)
      simpa [w, mul_comm] using this
    have hnat : u (k * M_step + M_step) ≤ 4 * R * w k := by dsimp only [M_step] at hlt; nlinarith
    exact_mod_cast hnat
  have h1 : (G_N.vertexMetricBall (w k) v₀).ncard ≤ (V_N ∩ G.vertexMetricBall m x₀).ncard :=
    ncard_vertexMetricBall_orbitPowGraph_le hΔ hconn V_N R (w k) v₀
  have h2 : (m / L_t + 1) * (V_N ∩ G.vertexMetricBall m x₀).ncard ≤
      (G.vertexMetricBall (u (k * M_step + M_step)) x₀).ncard := by
    refine (hslice_le m hm_ge1).trans (Set.ncard_le_ncard (fun y hy ↦ ?_)
      (hΔ.finite_vertexMetricBall _ x₀))
    rw [mem_vertexMetricBall] at hy ⊢
    exact hy.trans (Nat.cast_le.mpr h2m_le)
  have h3 : (m : ℝ) ≤ (L_t : ℝ) * ((m / L_t + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_mul_div_succ m (by omega : 0 < L_t)
    have hnat : m ≤ L_t * (m / L_t + 1) := by
      have : L_t * (m / L_t + 1) = L_t * (m / L_t) + L_t := by ring
      omega
    exact_mod_cast hnat
  have h4 : ((m / L_t + 1 : ℕ) : ℝ) * ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ) ≤
      C * (4 * (R : ℝ) * (w k : ℝ)) ^ (d + 1) := by
    have hnat : (m / L_t + 1) * (G_N.vertexMetricBall (w k) v₀).ncard ≤
        (G.vertexMetricBall (u (k * M_step + M_step)) x₀).ncard :=
      (Nat.mul_le_mul_left _ h1).trans h2
    have hreal : ((m / L_t + 1 : ℕ) : ℝ) * ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ) ≤
        ((G.vertexMetricBall (u (k * M_step + M_step)) x₀).ncard : ℝ) := by exact_mod_cast hnat
    exact hreal.trans ((hbound x₀ (k * M_step + M_step)).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu_le (d + 1)) hC.le))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hLt_posR : (0 : ℝ) < (L_t : ℝ) := by exact_mod_cast hLt_pos
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hprod : (m : ℝ) * ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ) ≤
      (L_t : ℝ) * (C * (4 * (R : ℝ) * (w k : ℝ)) ^ (d + 1)) := by
    calc (m : ℝ) * ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ)
        ≤ (L_t : ℝ) * ((m / L_t + 1 : ℕ) : ℝ) * ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
      _ = (L_t : ℝ) * (((m / L_t + 1 : ℕ) : ℝ) * ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ)) := by
          ring
      _ ≤ (L_t : ℝ) * (C * (4 * (R : ℝ) * (w k : ℝ)) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left h4 hLt_posR.le
  rw [show (m : ℝ) = (R : ℝ) * (w k : ℝ) by dsimp only [m]; push_cast; rfl] at hprod
  have hwk_posR : (0 : ℝ) < (w k : ℝ) := by exact_mod_cast hwk1
  have hRw_pos : (0 : ℝ) < (R : ℝ) * (w k : ℝ) := mul_pos hR_posR hwk_posR
  have hdiv : ((G_N.vertexMetricBall (w k) v₀).ncard : ℝ) ≤
      (L_t : ℝ) * (C * (4 * (R : ℝ) * (w k : ℝ)) ^ (d + 1)) / ((R : ℝ) * (w k : ℝ)) :=
    (le_div_iff₀' hRw_pos).mpr hprod
  refine hdiv.trans (le_of_eq ?_)
  dsimp only [C']
  rw [mul_pow, pow_succ]
  field_simp [hR_posR.ne', hwk_posR.ne']
  ring

/-- **Power-graph connectivity stabilization**: under weakly polynomial volume growth on `G`,
there exists `R ≥ 1` such that `orbitPowGraph G (ker(ψ) • x₀) R` is connected. -/
theorem exists_connected_orbitPowGraph_ker
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) (x₀ : V)
    (H₀ : Subgroup H) [hH₀_norm : H₀.Normal] [hH₀_fi : H₀.FiniteIndex]
    (ψ : H₀ →* Multiplicative ℤ) (hψ_surj : Function.Surjective ψ)
    (hψ_stab : (MulAction.stabilizer H x₀).subgroupOf H₀ ≤ ψ.ker) :
    ∃ R : ℕ, 1 ≤ R ∧ (orbitPowGraph G { v : V | ∃ n : ψ.ker, n.1.1 • x₀ = v } R).Connected := by
  classical
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  let V₀ : Set V := { v : V | ∃ h : H₀, h.1 • x₀ = v }
  let N : Subgroup H₀ := ψ.ker
  let V_N : Set V := { v : V | ∃ n : N, n.1.1 • x₀ = v }
  let v₀ : V_N := ⟨x₀, ⟨1, one_smul _ _⟩⟩
  obtain ⟨R₀, hR₀_ge1, hG₀_conn⟩ := exists_connected_orbitPowGraph_of_finiteIndex hconn hpre H₀ x₀
  obtain ⟨t, ht⟩ := hψ_surj (Multiplicative.ofAdd 1)
  let L_t : ℕ := G.dist x₀ (t.1 • x₀)
  let S_step0 : Set H₀ := { h : H₀ | G.dist x₀ (h.1 • x₀) ≤ R₀ }
  have hψS_fin : (ψ '' S_step0).Finite := by
    choose rep hrep using fun v : V₀ ↦ v.2
    let B : Set V₀ := Subtype.val ⁻¹' G.vertexMetricBall R₀ x₀
    have hB_fin : B.Finite :=
      (hΔ.finite_vertexMetricBall R₀ x₀).preimage Subtype.val_injective.injOn
    have hsub : ψ '' S_step0 ⊆ (fun v : V₀ ↦ ψ (rep v)) '' B := by
      rintro _ ⟨h, hh, rfl⟩
      let v : V₀ := ⟨h.1 • x₀, ⟨h, rfl⟩⟩
      have hvB : v ∈ B := by
        rw [Set.mem_preimage, mem_vertexMetricBall, G.edist_comm,
          ← (hconn x₀ (h.1 • x₀)).coe_dist_eq_edist]
        exact Nat.cast_le.mpr hh
      refine ⟨v, hvB, ?_⟩
      have hfix : ((rep v)⁻¹ * h).1 • x₀ = x₀ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_smul, inv_smul_eq_iff, hrep v]
      have hker : ψ ((rep v)⁻¹ * h) = 1 := hψ_stab hfix
      rw [map_mul, map_inv] at hker
      exact inv_mul_eq_one.mp hker
    exact (hB_fin.image _).subset hsub
  let Z_max : ℕ := hψS_fin.toFinset.sup fun q ↦ (Multiplicative.toAdd q).natAbs
  have hZ_bound : ∀ h : H₀, G.dist x₀ (h.1 • x₀) ≤ R₀ →
      (Multiplicative.toAdd (ψ h)).natAbs ≤ Z_max := fun h hh ↦
    Finset.le_sup (f := fun q ↦ (Multiplicative.toAdd q).natAbs)
      (hψS_fin.mem_toFinset.mpr ⟨h, hh, rfl⟩)
  let R_start : ℕ := max 1 (R₀ + Z_max * L_t)
  let R_seq : ℕ → ℕ := fun m ↦ R_start + 2 * L_t * m
  let actN : N →* (G ≃g G) := (H.subtype.comp H₀.subtype).comp N.subtype
  have hinvN : ∀ (n : N) (v : V), v ∈ V_N → actN n v ∈ V_N := by
    rintro n _ ⟨m, rfl⟩; exact ⟨n * m, by simp [actN, mul_smul]; rfl⟩
  let N_R : ℕ → Subgroup N := fun R ↦
    { carrier := { n : N | (orbitPowGraph G V_N R).Reachable v₀ ⟨n.1.1 • x₀, ⟨n, rfl⟩⟩ }
      one_mem' := Reachable.refl v₀
      mul_mem' := by
        intro a b ha hb
        let φ := orbitPowGraphIsoHom G V_N R actN hinvN a
        have hstep : (orbitPowGraph G V_N R).Reachable (φ v₀) (φ ⟨b.1.1 • x₀, ⟨b, rfl⟩⟩) :=
          hb.map φ.toHom
        have h1 : φ v₀ = ⟨a.1.1 • x₀, ⟨a, rfl⟩⟩ := Subtype.ext rfl
        have h2 : φ ⟨b.1.1 • x₀, ⟨b, rfl⟩⟩ = ⟨(a * b).1.1 • x₀, ⟨a * b, rfl⟩⟩ :=
          Subtype.ext (by simp [φ, actN, mul_smul]; rfl)
        rw [h1, h2] at hstep
        exact ha.trans hstep
      inv_mem' := by
        intro a ha
        let φ := orbitPowGraphIsoHom G V_N R actN hinvN a⁻¹
        have hstep : (orbitPowGraph G V_N R).Reachable (φ v₀) (φ ⟨a.1.1 • x₀, ⟨a, rfl⟩⟩) :=
          ha.map φ.toHom
        have h1 : φ v₀ = ⟨a⁻¹.1.1 • x₀, ⟨a⁻¹, rfl⟩⟩ := Subtype.ext rfl
        have h2 : φ ⟨a.1.1 • x₀, ⟨a, rfl⟩⟩ = v₀ := Subtype.ext (by
          change (actN a⁻¹ * actN a) x₀ = x₀
          rw [← map_mul, inv_mul_cancel, map_one]; rfl)
        rw [h1, h2] at hstep
        exact hstep.symm }
  have hN_R_mono : ∀ {R₁ R₂ : ℕ}, R₁ ≤ R₂ → N_R R₁ ≤ N_R R₂ := fun {R₁ R₂} hle n hn ↦ by
    let hmap : (orbitPowGraph G V_N R₁).Hom (orbitPowGraph G V_N R₂) :=
      { toFun := id, map_rel' := fun h ↦ ⟨h.1, h.2.trans hle⟩ }
    exact hn.map hmap
  have hN_R_dist : ∀ {R : ℕ} (n : N), G.dist x₀ (n.1.1 • x₀) ≤ R → n ∈ N_R R := fun {R} n hd ↦ by
    by_cases hEq : v₀ = ⟨n.1.1 • x₀, ⟨n, rfl⟩⟩
    · change (orbitPowGraph G V_N R).Reachable v₀ ⟨n.1.1 • x₀, ⟨n, rfl⟩⟩
      rw [← hEq]
    · have hadj : (orbitPowGraph G V_N R).Adj v₀ ⟨n.1.1 • x₀, ⟨n, rfl⟩⟩ := ⟨hEq, hd⟩
      exact hadj.reachable
  -- Conjugation shift by `t` and `t⁻¹` increases step size by `2 * L_t`.
  have hconj_shift : ∀ (R : ℕ) (s_t : H₀), G.dist x₀ (s_t.1 • x₀) ≤ L_t →
      ∀ n ∈ N_R R,
        (⟨s_t * n.1 * s_t⁻¹, (MonoidHom.normal_ker ψ).conj_mem n.1 n.2 s_t⟩ : N) ∈
          N_R (R + 2 * L_t) := by
    intro R s_t hst n hn
    have hdist_conj : ∀ a b : N,
        G.dist ((s_t * a.1 * s_t⁻¹).1 • x₀) ((s_t * b.1 * s_t⁻¹).1 • x₀) ≤
          G.dist (a.1.1 • x₀) (b.1.1 • x₀) + 2 * L_t := fun a b ↦ by
      have h1 : G.dist ((s_t * a.1 * s_t⁻¹).1 • x₀) ((s_t * b.1 * s_t⁻¹).1 • x₀) =
          G.dist (a.1.1 • (s_t⁻¹.1 • x₀)) (b.1.1 • (s_t⁻¹.1 • x₀)) := by
        simp only [Subgroup.coe_mul, mul_smul]
        exact s_t.1.1.dist_eq _ _
      have hst_inv : G.dist x₀ (s_t⁻¹.1 • x₀) ≤ L_t := by
        have hst1 := s_t.1.1.dist_eq x₀ (s_t⁻¹.1 • x₀)
        have hrr : s_t.1.1 (s_t⁻¹.1 • x₀) = x₀ := by
          change s_t.1 • (s_t⁻¹.1 • x₀) = x₀; rw [Subgroup.coe_inv, smul_inv_smul]
        rw [hrr, G.dist_comm] at hst1
        rw [← hst1]
        exact hst
      have ha_sh : G.dist (a.1.1 • (s_t⁻¹.1 • x₀)) (a.1.1 • x₀) = G.dist x₀ (s_t⁻¹.1 • x₀) := by
        rw [G.dist_comm]; exact a.1.1.1.dist_eq x₀ (s_t⁻¹.1 • x₀)
      have hb_sh : G.dist (b.1.1 • x₀) (b.1.1 • (s_t⁻¹.1 • x₀)) = G.dist x₀ (s_t⁻¹.1 • x₀) :=
        b.1.1.1.dist_eq x₀ (s_t⁻¹.1 • x₀)
      have ht1 := hconn.dist_triangle (u := a.1.1 • (s_t⁻¹.1 • x₀)) (v := a.1.1 • x₀)
        (w := b.1.1 • (s_t⁻¹.1 • x₀))
      have ht2 := hconn.dist_triangle (u := a.1.1 • x₀) (v := b.1.1 • x₀)
        (w := b.1.1 • (s_t⁻¹.1 • x₀))
      rw [h1]
      omega
    have hwalk_conj : ∀ {u v : V_N} (w : (orbitPowGraph G V_N R).Walk u v) (a b : N),
        a.1.1 • x₀ = u.1 → b.1.1 • x₀ = v.1 →
        (orbitPowGraph G V_N (R + 2 * L_t)).Reachable
          ⟨(s_t * a.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * a.1 * s_t⁻¹,
            (MonoidHom.normal_ker ψ).conj_mem a.1 a.2 s_t⟩, rfl⟩⟩
          ⟨(s_t * b.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * b.1 * s_t⁻¹,
            (MonoidHom.normal_ker ψ).conj_mem b.1 b.2 s_t⟩, rfl⟩⟩ := by
      intro u v w
      induction w with
      | nil =>
        intro a b ha hb
        by_cases hEq : (⟨(s_t * a.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * a.1 * s_t⁻¹,
            (MonoidHom.normal_ker ψ).conj_mem a.1 a.2 s_t⟩, rfl⟩⟩ : V_N) =
          ⟨(s_t * b.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * b.1 * s_t⁻¹,
            (MonoidHom.normal_ker ψ).conj_mem b.1 b.2 s_t⟩, rfl⟩⟩
        · rw [hEq]
        · have hd := hdist_conj a b
          rw [ha, hb, dist_self, zero_add] at hd
          have hadj : (orbitPowGraph G V_N (R + 2 * L_t)).Adj _ _ := ⟨hEq, by dsimp only; omega⟩
          exact hadj.reachable
      | @cons u₁ u₂ u₃ hadj w' ih =>
        intro a c ha hc
        obtain ⟨b, hb⟩ := u₂.2
        have hstep : (orbitPowGraph G V_N (R + 2 * L_t)).Reachable
            ⟨(s_t * a.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * a.1 * s_t⁻¹,
              (MonoidHom.normal_ker ψ).conj_mem a.1 a.2 s_t⟩, rfl⟩⟩
            ⟨(s_t * b.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * b.1 * s_t⁻¹,
              (MonoidHom.normal_ker ψ).conj_mem b.1 b.2 s_t⟩, rfl⟩⟩ := by
          by_cases hEq : (⟨(s_t * a.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * a.1 * s_t⁻¹,
              (MonoidHom.normal_ker ψ).conj_mem a.1 a.2 s_t⟩, rfl⟩⟩ : V_N) =
            ⟨(s_t * b.1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * b.1 * s_t⁻¹,
              (MonoidHom.normal_ker ψ).conj_mem b.1 b.2 s_t⟩, rfl⟩⟩
          · rw [hEq]
          · have hd := hdist_conj a b
            have hadj_le : G.dist u₁.1 u₂.1 ≤ R := hadj.2
            rw [ha, hb] at hd
            have hadj2 : (orbitPowGraph G V_N (R + 2 * L_t)).Adj _ _ :=
              ⟨hEq, by dsimp only; omega⟩
            exact hadj2.reachable
        exact hstep.trans (ih b c hb hc)
    obtain ⟨w⟩ := hn
    have hres := hwalk_conj w 1 n (one_smul _ _) rfl
    have h1 : (⟨(s_t * (1 : N).1 * s_t⁻¹).1 • x₀, ⟨⟨s_t * (1 : N).1 * s_t⁻¹,
        (MonoidHom.normal_ker ψ).conj_mem 1 (one_mem N) s_t⟩, rfl⟩⟩ : V_N) = v₀ := by
      apply Subtype.ext; change (s_t * 1 * s_t⁻¹).1 • x₀ = x₀; simp
    rw [h1] at hres
    exact hres
  -- Stabilization of the ascending chain `N_R (R_seq m)` via weakly polynomial growth.
  have hstab_idx : ∃ m₀ : ℕ, N_R (R_seq m₀) = N_R (R_seq (m₀ + 1)) := by
    by_contra! hne_all
    have hex_g : ∀ m : ℕ, ∃ g : N, g ∈ N_R (R_seq (m + 1)) ∧ g ∉ N_R (R_seq m) ∧
        G.dist x₀ (g.1.1 • x₀) ≤ R_seq (m + 1) := by
      intro m
      have hle : N_R (R_seq m) ≤ N_R (R_seq (m + 1)) :=
        hN_R_mono (by dsimp [R_seq]; nlinarith)
      have hnot_le : ¬ N_R (R_seq (m + 1)) ≤ N_R (R_seq m) := fun h ↦
        hne_all m (le_antisymm hle h)
      rw [IsConcreteLE.not_le_iff_exists] at hnot_le
      obtain ⟨x, hx1, hx0⟩ := hnot_le
      obtain ⟨w⟩ := hx1
      have hstep : ∀ {u v : V_N} (p : (orbitPowGraph G V_N (R_seq (m + 1))).Walk u v),
          (orbitPowGraph G V_N (R_seq m)).Reachable v₀ u →
          ¬ (orbitPowGraph G V_N (R_seq m)).Reachable v₀ v →
          ∃ a b : V_N, (orbitPowGraph G V_N (R_seq (m + 1))).Adj a b ∧
            (orbitPowGraph G V_N (R_seq m)).Reachable v₀ a ∧
            ¬ (orbitPowGraph G V_N (R_seq m)).Reachable v₀ b := by
        intro u v p
        induction p with
        | nil => intro h1 h2; exact False.elim (h2 h1)
        | @cons a b c hab p' ih =>
          intro ha hc
          by_cases hb : (orbitPowGraph G V_N (R_seq m)).Reachable v₀ b
          · exact ih hb hc
          · exact ⟨a, b, hab, ha, hb⟩
      obtain ⟨a, b, hab, ha, hb⟩ := hstep w (Reachable.refl v₀) hx0
      obtain ⟨na, hna⟩ := a.2
      obtain ⟨nb, hnb⟩ := b.2
      have hna_mem : na ∈ N_R (R_seq m) := by
        change (orbitPowGraph G V_N (R_seq m)).Reachable v₀ ⟨na.1.1 • x₀, ⟨na, rfl⟩⟩
        exact (show (⟨na.1.1 • x₀, ⟨na, rfl⟩⟩ : V_N) = a from Subtype.ext hna).symm ▸ ha
      have hnb_not : nb ∉ N_R (R_seq m) := by
        intro hmem
        exact hb ((show (⟨nb.1.1 • x₀, ⟨nb, rfl⟩⟩ : V_N) = b from Subtype.ext hnb) ▸ hmem)
      let g : N := na⁻¹ * nb
      have hg_not : g ∉ N_R (R_seq m) := fun hmem ↦
        hnb_not (by simpa [g] using mul_mem hna_mem hmem)
      have hg_dist : G.dist x₀ (g.1.1 • x₀) ≤ R_seq (m + 1) := by
        have h1 : G.dist x₀ (g.1.1 • x₀) = G.dist a.1 b.1 := by
          rw [← hna, ← hnb]
          have h2 := na.1.1.1.dist_eq x₀ (g.1.1 • x₀)
          have h3 : na.1.1.1 (g.1.1 • x₀) = nb.1.1 • x₀ := by
            change na.1.1 • ((na⁻¹ * nb).1.1 • x₀) = nb.1.1 • x₀
            simp only [Subgroup.coe_mul, Subgroup.coe_inv]
            rw [← mul_smul, mul_inv_cancel_left]
          rw [h3] at h2; exact h2.symm
        rw [h1]; exact hab.2
      exact ⟨g, hN_R_dist g hg_dist, hg_not, hg_dist⟩
    choose g hg_in hg_not hg_dist using hex_g
    let W : (M : ℕ) → (Fin M → Bool) → N :=
      Nat.rec (fun _ ↦ 1) fun M rec ε ↦
        (if ε (Fin.last M) then g M else 1) * rec (fun j ↦ ε j.castSucc)
    have hW_mem : ∀ (M : ℕ) (ε : Fin M → Bool), W M ε ∈ N_R (R_seq M) := by
      intro M
      induction M with
      | zero => intro _; exact one_mem _
      | succ M ih =>
        intro ε
        change (if ε (Fin.last M) then g M else 1) * W M (fun j ↦ ε j.castSucc) ∈
          N_R (R_seq (M + 1))
        have h1 : (if ε (Fin.last M) then g M else 1) ∈ N_R (R_seq (M + 1)) := by
          cases ε (Fin.last M)
          · exact one_mem _
          · exact hg_in M
        have h2 : W M (fun j ↦ ε j.castSucc) ∈ N_R (R_seq (M + 1)) :=
          hN_R_mono (by dsimp [R_seq]; nlinarith) (ih _)
        exact mul_mem h1 h2
    have hW_inj : ∀ M : ℕ, Function.Injective (fun ε : Fin M → Bool ↦ (W M ε).1.1 • x₀) := by
      intro M
      induction M with
      | zero => intro ε₁ ε₂ _; ext j; exact j.elim0
      | succ M ih =>
        intro ε₁ ε₂ hEq
        let a₁ : N := if ε₁ (Fin.last M) then g M else 1
        let a₂ : N := if ε₂ (Fin.last M) then g M else 1
        let L₁ : N := W M (fun j ↦ ε₁ j.castSucc)
        let L₂ : N := W M (fun j ↦ ε₂ j.castSucc)
        have hEq' : (a₁ * L₁).1.1 • x₀ = (a₂ * L₂).1.1 • x₀ := hEq
        by_cases hlast : ε₁ (Fin.last M) = ε₂ (Fin.last M)
        · have ha : a₁ = a₂ := by dsimp [a₁, a₂]; rw [hlast]
          rw [ha] at hEq'
          have hL : L₁.1.1 • x₀ = L₂.1.1 • x₀ := by
            simp only [Subgroup.coe_mul, mul_smul] at hEq'
            exact a₂.1.1.1.injective hEq'
          have hcast := ih hL
          ext j
          refine Fin.lastCases hlast (fun i ↦ congrFun hcast i) j
        · exfalso
          let s_fix : N := (a₂ * L₂)⁻¹ * (a₁ * L₁)
          have hs_fix : s_fix.1.1 • x₀ = x₀ := by
            simp only [s_fix, Subgroup.coe_mul, Subgroup.coe_inv]
            rw [mul_smul, inv_smul_eq_iff]
            exact hEq'
          have hs_mem : s_fix ∈ N_R (R_seq M) := hN_R_dist s_fix (by rw [hs_fix]; simp)
          have ha_mem : a₂⁻¹ * a₁ ∈ N_R (R_seq M) := by
            have hcalc : a₂⁻¹ * a₁ = L₂ * s_fix * L₁⁻¹ := by dsimp only [s_fix]; group
            rw [hcalc]
            exact mul_mem (mul_mem (hW_mem M _) hs_mem) (inv_mem (hW_mem M _))
          cases h1 : ε₁ (Fin.last M) <;> cases h2 : ε₂ (Fin.last M)
          · exact hlast (h1.trans h2.symm)
          · have : (g M)⁻¹ ∈ N_R (R_seq M) := by simpa [a₁, a₂, h1, h2] using ha_mem
            exact hg_not M (inv_mem_iff.mp this)
          · have : g M ∈ N_R (R_seq M) := by simpa [a₁, a₂, h1, h2] using ha_mem
            exact hg_not M this
          · exact hlast (h1.trans h2.symm)
    let B_const : ℕ := R_start + 2 * L_t
    have hB_ge1 : 1 ≤ B_const := by dsimp [B_const, R_start]; omega
    have hW_dist : ∀ (M : ℕ) (ε : Fin M → Bool),
        G.dist x₀ ((W M ε).1.1 • x₀) ≤ B_const * M ^ 2 := by
      intro M
      induction M with
      | zero => intro _; simp [W]
      | succ M ih =>
        intro ε
        let a : N := if ε (Fin.last M) then g M else 1
        let L_w : N := W M (fun j ↦ ε j.castSucc)
        change G.dist x₀ ((a * L_w).1.1 • x₀) ≤ B_const * (M + 1) ^ 2
        have ha_dist : G.dist x₀ (a.1.1 • x₀) ≤ R_seq (M + 1) := by
          cases h1 : ε (Fin.last M)
          · simp [a, h1]
          · simpa [a, h1] using hg_dist M
        have hshift : G.dist (a.1.1 • x₀) ((a * L_w).1.1 • x₀) = G.dist x₀ (L_w.1.1 • x₀) := by
          simp only [Subgroup.coe_mul, mul_smul]; exact a.1.1.1.dist_eq x₀ (L_w.1.1 • x₀)
        have htri := hconn.dist_triangle (u := x₀) (v := a.1.1 • x₀) (w := (a * L_w).1.1 • x₀)
        rw [hshift] at htri
        have hLw := ih (fun j ↦ ε j.castSucc)
        have hR_le : R_seq (M + 1) ≤ B_const * (M + 1) := by
          dsimp [R_seq, B_const]; nlinarith
        nlinarith
    obtain ⟨C, hC, d, u, hu_mono, hu_pos, hbound⟩ := hweak
    let M_seq : ℕ → ℕ := fun n ↦ Nat.sqrt (u n / B_const)
    have hM_tendsto : Filter.Tendsto M_seq Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro K
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (Filter.tendsto_atTop.mp hu_mono.tendsto_atTop (B_const * K ^ 2))
      refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      have hdiv : K ^ 2 ≤ u n / B_const :=
        (Nat.le_div_iff_mul_le (by omega : 0 < B_const)).mpr (by linarith [hN₀ n hn])
      exact Nat.le_sqrt.mpr (by simpa [sq] using hdiv)
    have hlim0 : Filter.Tendsto (fun n ↦ ((M_seq n : ℝ) ^ (2 * d) / (2 : ℝ) ^ (M_seq n)))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : (1 : ℝ) < 2)).comp
        hM_tendsto
    have hC_pos : 0 < C * (4 * (B_const : ℝ)) ^ d := by positivity
    obtain ⟨idx, hidx⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp hM_tendsto 1).and
        (hlim0.eventually (gt_mem_nhds (inv_pos.mpr hC_pos))))
    have hM1 : 1 ≤ M_seq idx := (hidx idx le_rfl).1
    have hratio_lt : ((M_seq idx : ℝ) ^ (2 * d) / (2 : ℝ) ^ (M_seq idx)) <
        (C * (4 * (B_const : ℝ)) ^ d)⁻¹ := (hidx idx le_rfl).2
    have hsub_u : Set.range (fun ε : Fin (M_seq idx) → Bool ↦ (W (M_seq idx) ε).1.1 • x₀) ⊆
        G.vertexMetricBall (u idx) x₀ := by
      rintro _ ⟨ε, rfl⟩
      rw [mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ ((W (M_seq idx) ε).1.1 • x₀)).coe_dist_eq_edist]
      have hsq : B_const * (M_seq idx) ^ 2 ≤ u idx := by
        have h1 : (M_seq idx) ^ 2 ≤ u idx / B_const := by
          simpa [sq] using Nat.sqrt_le (u idx / B_const)
        calc B_const * (M_seq idx) ^ 2 ≤ B_const * (u idx / B_const) :=
              Nat.mul_le_mul_left B_const h1
          _ ≤ u idx := Nat.mul_div_le (u idx) B_const
      exact Nat.cast_le.mpr ((hW_dist (M_seq idx) ε).trans hsq)
    have hcard_ge : 2 ^ (M_seq idx) ≤ (G.vertexMetricBall (u idx) x₀).ncard := by
      have h1 := Set.ncard_le_ncard hsub_u (hbound x₀ idx).1
      rw [← Set.image_univ, Set.ncard_image_of_injective _ (hW_inj (M_seq idx)),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at h1
      exact h1
    have hu_le : (u idx : ℝ) ≤ 4 * (B_const : ℝ) * ((M_seq idx : ℝ) ^ 2) := by
      have h1 : u idx / B_const < (M_seq idx + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (u idx / B_const)
      have h2 : u idx < B_const * (M_seq idx + 1) ^ 2 := by
        have hlt := Nat.lt_mul_div_succ (u idx) (by omega : 0 < B_const)
        have h3 : u idx / B_const + 1 ≤ (M_seq idx + 1) ^ 2 := h1
        have h4 : (u idx / B_const + 1) * B_const ≤ (M_seq idx + 1) ^ 2 * B_const :=
          Nat.mul_le_mul_right B_const h3
        nlinarith
      have hsq4 : (M_seq idx + 1) ^ 2 ≤ 4 * (M_seq idx) ^ 2 := by nlinarith
      have hnat : u idx ≤ 4 * B_const * (M_seq idx) ^ 2 := by
        calc u idx ≤ B_const * (M_seq idx + 1) ^ 2 := h2.le
          _ ≤ B_const * (4 * (M_seq idx) ^ 2) := Nat.mul_le_mul_left B_const hsq4
          _ = 4 * B_const * (M_seq idx) ^ 2 := by ring
      exact_mod_cast hnat
    have h2M_le : (2 : ℝ) ^ (M_seq idx) ≤
        C * (4 * (B_const : ℝ)) ^ d * (M_seq idx : ℝ) ^ (2 * d) := by
      have h1 : ((2 : ℝ) ^ (M_seq idx)) ≤ ((G.vertexMetricBall (u idx) x₀).ncard : ℝ) := by
        exact_mod_cast hcard_ge
      have h2 : ((G.vertexMetricBall (u idx) x₀).ncard : ℝ) ≤ C * (u idx : ℝ) ^ d :=
        (hbound x₀ idx).2
      have h3 : (u idx : ℝ) ^ d ≤ (4 * (B_const : ℝ) * (M_seq idx : ℝ) ^ 2) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hu_le d
      calc (2 : ℝ) ^ (M_seq idx) ≤ C * (u idx : ℝ) ^ d := h1.trans h2
        _ ≤ C * (4 * (B_const : ℝ) * (M_seq idx : ℝ) ^ 2) ^ d :=
            mul_le_mul_of_nonneg_left h3 hC.le
        _ = C * (4 * (B_const : ℝ)) ^ d * (M_seq idx : ℝ) ^ (2 * d) := by
            rw [mul_pow, ← pow_mul]; ring
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ (M_seq idx) := by positivity
    have h1_le : (C * (4 * (B_const : ℝ)) ^ d)⁻¹ ≤
        (M_seq idx : ℝ) ^ (2 * d) / (2 : ℝ) ^ (M_seq idx) := by
      rw [le_div_iff₀ h2M_pos, inv_mul_le_iff₀ hC_pos]
      linarith
    linarith
  -- At the stabilizing radius `R := R_seq m₀`, `N_R R` is `t`-invariant and equals `⊤`.
  obtain ⟨m₀, hm₀⟩ := hstab_idx
  let R : ℕ := R_seq m₀
  have hR_ge1 : 1 ≤ R := by dsimp [R, R_seq, R_start]; omega
  have hR_succ : R + 2 * L_t = R_seq (m₀ + 1) := by dsimp [R, R_seq]; ring
  have ht_inv_dist : G.dist x₀ (t⁻¹.1 • x₀) ≤ L_t := by
    have h1 := t.1.1.dist_eq x₀ (t⁻¹.1 • x₀)
    have h2 : t.1.1 (t⁻¹.1 • x₀) = x₀ := by
      change t.1 • (t⁻¹.1 • x₀) = x₀; rw [Subgroup.coe_inv, smul_inv_smul]
    rw [h2, G.dist_comm] at h1
    exact h1.symm.le
  have hconj_t : ∀ n ∈ N_R R,
      (⟨t * n.1 * t⁻¹, (MonoidHom.normal_ker ψ).conj_mem n.1 n.2 t⟩ : N) ∈ N_R R := fun n hn ↦ by
    rw [hm₀, ← hR_succ]
    exact hconj_shift R t le_rfl n hn
  have hconj_tinv : ∀ n ∈ N_R R,
      (⟨t⁻¹ * n.1 * t, by
        have h := (MonoidHom.normal_ker ψ).conj_mem n.1 n.2 t⁻¹
        rwa [inv_inv] at h⟩ : N) ∈ N_R R := fun n hn ↦ by
    rw [hm₀, ← hR_succ]
    have h := hconj_shift R t⁻¹ ht_inv_dist n hn
    simpa [inv_inv] using h
  have hconj_tzpow : ∀ (z : ℤ) (n : N), n ∈ N_R R →
      (⟨t ^ z * n.1 * (t ^ z)⁻¹, (MonoidHom.normal_ker ψ).conj_mem n.1 n.2 (t ^ z)⟩ : N) ∈
        N_R R := by
    intro z
    have hpos : ∀ (k : ℕ) (n : N), n ∈ N_R R →
        (⟨t ^ k * n.1 * (t ^ k)⁻¹, (MonoidHom.normal_ker ψ).conj_mem n.1 n.2 (t ^ k)⟩ : N) ∈
          N_R R := by
      intro k
      induction k with
      | zero => intro n hn; simpa using hn
      | succ k ih =>
        intro n hn
        convert hconj_t _ (ih n hn) using 1
        exact Subtype.ext (by
          change t ^ (k + 1) * n.1 * (t ^ (k + 1))⁻¹ = t * (t ^ k * n.1 * (t ^ k)⁻¹) * t⁻¹
          rw [pow_succ', _root_.mul_inv_rev]; group)
    have hneg : ∀ (k : ℕ) (n : N), n ∈ N_R R →
        (⟨(t ^ k)⁻¹ * n.1 * t ^ k, by
          have h := (MonoidHom.normal_ker ψ).conj_mem n.1 n.2 (t ^ k)⁻¹
          rwa [inv_inv] at h⟩ : N) ∈ N_R R := by
      intro k
      induction k with
      | zero => intro n hn; simpa using hn
      | succ k ih =>
        intro n hn
        convert hconj_tinv _ (ih n hn) using 1
        exact Subtype.ext (by
          change (t ^ (k + 1))⁻¹ * n.1 * t ^ (k + 1) = t⁻¹ * ((t ^ k)⁻¹ * n.1 * t ^ k) * t
          rw [pow_succ, _root_.mul_inv_rev]; group)
    cases z with
    | ofNat k =>
      intro n hn
      convert hpos k n hn using 1
      exact Subtype.ext (by simp [zpow_natCast])
    | negSucc k =>
      intro n hn
      convert hneg (k + 1) n hn using 1
      exact Subtype.ext (by simp [zpow_negSucc])
  let P_sub : Subgroup H₀ :=
    { carrier := { h : H₀ | ∃ a ∈ N_R R, ∃ z : ℤ, h = a.1 * t ^ z }
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, z₁, rfl⟩ ⟨a₂, ha₂, z₂, rfl⟩
        let a₂' : N := ⟨t ^ z₁ * a₂.1 * (t ^ z₁)⁻¹,
          (MonoidHom.normal_ker ψ).conj_mem a₂.1 a₂.2 (t ^ z₁)⟩
        refine ⟨a₁ * a₂', mul_mem ha₁ (hconj_tzpow z₁ a₂ ha₂), z₁ + z₂, ?_⟩
        rw [zpow_add]
        change a₁.1 * t ^ z₁ * (a₂.1 * t ^ z₂) =
          a₁.1 * (t ^ z₁ * a₂.1 * (t ^ z₁)⁻¹) * (t ^ z₁ * t ^ z₂)
        group
      inv_mem' := by
        rintro _ ⟨a, ha, z, rfl⟩
        let a' : N := ⟨t ^ (-z) * a⁻¹.1 * (t ^ (-z))⁻¹,
          (MonoidHom.normal_ker ψ).conj_mem a⁻¹.1 a⁻¹.2 (t ^ (-z))⟩
        refine ⟨a', hconj_tzpow (-z) a⁻¹ (inv_mem ha), -z, ?_⟩
        change (a.1 * t ^ z)⁻¹ = t ^ (-z) * a.1⁻¹ * (t ^ (-z))⁻¹ * t ^ (-z)
        rw [zpow_neg, inv_inv]
        group }
  have hwalk_P : ∀ {u v : V₀} (w : (orbitPowGraph G V₀ R₀).Walk u v) (h₁ h₂ : H₀),
      h₁.1 • x₀ = u.1 → h₂.1 • x₀ = v.1 → h₁⁻¹ * h₂ ∈ P_sub := by
    intro u v w
    induction w with
    | nil =>
      intro h₁ h₂ hh₁ hh₂
      have hfix : (h₁⁻¹ * h₂).1 • x₀ = x₀ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_smul, inv_smul_eq_iff, hh₁, hh₂]
      have hker : h₁⁻¹ * h₂ ∈ N := hψ_stab hfix
      exact ⟨⟨h₁⁻¹ * h₂, hker⟩, hN_R_dist _ (by rw [hfix]; simp), 0, by simp⟩
    | @cons u₁ u₂ u₃ hadj w' ih =>
      intro h₁ h₃ hh₁ hh₃
      obtain ⟨h₂, hh₂⟩ := u₂.2
      let s : H₀ := h₁⁻¹ * h₂
      have hs_dist : G.dist x₀ (s.1 • x₀) ≤ R₀ := by
        have h1 := h₁.1.1.dist_eq x₀ (s.1 • x₀)
        have h2 : h₁.1.1 (s.1 • x₀) = u₂.1 := by
          change h₁.1 • ((h₁⁻¹ * h₂).1 • x₀) = u₂.1
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [← mul_smul, mul_inv_cancel_left, hh₂]
        rw [h2, show h₁.1.1 x₀ = u₁.1 from hh₁] at h1
        rw [← h1]; exact hadj.2
      let z : ℤ := Multiplicative.toAdd (ψ s)
      have hz_le : z.natAbs ≤ Z_max := hZ_bound s hs_dist
      let n_s : H₀ := s * (t ^ z)⁻¹
      have hns_ker : n_s ∈ N := by
        change ψ (s * (t ^ z)⁻¹) = 1
        rw [map_mul, map_inv, map_zpow, ht]
        have : Multiplicative.ofAdd (1 : ℤ) ^ z = ψ s := by
          rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; exact ofAdd_toAdd (ψ s)
        rw [this, mul_inv_cancel]
      have hns_dist : G.dist x₀ (n_s.1 • x₀) ≤ R := by
        have hshift : G.dist (s.1 • x₀) (n_s.1 • x₀) = G.dist x₀ ((t ^ (-z)).1 • x₀) := by
          have : n_s = s * t ^ (-z) := by simp [n_s, zpow_neg]
          change G.dist (s.1 • x₀) (n_s.1 • x₀) = _
          rw [this]
          change G.dist (s.1 • x₀) ((s.1 * (t ^ (-z)).1) • x₀) = _
          rw [mul_smul]
          exact s.1.1.dist_eq x₀ ((t ^ (-z)).1 • x₀)
        have htri := hconn.dist_triangle (u := x₀) (v := s.1 • x₀) (w := n_s.1 • x₀)
        have htz : G.dist x₀ ((t ^ (-z)).1 • x₀) ≤ z.natAbs * L_t := by
          have := dist_zpow_smul_le hconn t.1 x₀ (-z)
          simpa [L_t, Int.natAbs_neg] using this
        have h1 : R₀ + z.natAbs * L_t ≤ R := by
          have h2 : z.natAbs * L_t ≤ Z_max * L_t := Nat.mul_le_mul_right L_t hz_le
          dsimp [R, R_seq, R_start]; omega
        omega
      have hs_P : s ∈ P_sub :=
        ⟨⟨n_s, hns_ker⟩, hN_R_dist _ hns_dist, z, by dsimp [n_s]; group⟩
      have hrest : h₂⁻¹ * h₃ ∈ P_sub := ih h₂ h₃ hh₂ hh₃
      have hEq : h₁⁻¹ * h₃ = s * (h₂⁻¹ * h₃) := by dsimp [s]; group
      rw [hEq]
      exact mul_mem hs_P hrest
  have : Nonempty V_N := ⟨v₀⟩
  refine ⟨R, hR_ge1, ⟨fun u v ↦ ?_⟩⟩
  have hreach_v0 : ∀ y : V_N, (orbitPowGraph G V_N R).Reachable v₀ y := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    obtain ⟨w⟩ := hG₀_conn ⟨x₀, ⟨1, one_smul _ _⟩⟩ ⟨n.1.1 • x₀, ⟨n.1, rfl⟩⟩
    have hn_P : n.1 ∈ P_sub := by
      simpa using hwalk_P w 1 n.1 (one_smul _ _) rfl
    rcases hn_P with ⟨a, ha, z, hEq⟩
    have hz0 : z = 0 := by
      have h1 : ψ n.1 = 1 := n.2
      rw [hEq, map_mul, MonoidHom.mem_ker.mp a.2, one_mul, map_zpow, ht] at h1
      have hadd := congrArg Multiplicative.toAdd h1
      simpa using hadd
    have hna : n = a := Subtype.ext (by simpa [hz0] using hEq)
    rw [hna]
    exact ha
  exact (hreach_v0 u).symm.trans (hreach_v0 v)

end KernelPowerGraph

end SimpleGraph
