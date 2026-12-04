module

public import PaperLib.AlgebraicTopology.Cohomology.CompactificationSkeleton
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsRetraction
import PaperLib.AlgebraicTopology.Cohomology.RipsCompactificationContraction
import PaperLib.AlgebraicTopology.Cohomology.BestvinaMessNontriviality

/-!
# Bestvina–Mess Compactification Contractibility and Boundary Cohomology

This module formalizes the canonical unified Bestvina–Mess theorem for infinite Gromov hyperbolic
graphs with proper cocompact group actions under standard Lean axioms, together with its standard
corollaries (including full-generality Rips compactification contractibility by handling finite
graphs unconditionally via simplicial cones, boundary cohomology, and the compactification
acyclicity engine for `(m - 1)`-connected `m`-dimensional `G`-complexes), and base cases and
hypothesis-sharpness counterexamples:

1. **Canonical Bestvina–Mess Theorem** (`namespace Metric`):
   - `Metric.bestvinaMess_ripsCompactification_and_boundaryCohomology` (Bestvina–Mess 1991,
     Theorem 1.2 & Corollary 1.4, together with Gromov 1987 / Ghys–de la Harpe 1990 finite
     covering dimension): for an infinite connected locally finite Gromov hyperbolic graph `X`
     with a proper cocompact isometric `G`-action, both contractibility of
     `Metric.GromovCompactification oR` on `X.ripsComplex d` for `d ≥ d₀ ≥ 1` and existence of `m`
     with `Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m` for every basepoint `oX`.
2. **Standard Corollaries**:
   - `Metric.bestvinaMess_ripsCompactification_contractible`: Rips compactification contractibility
     for all graphs `X` (combining the infinite-vertex theorem with an unconditional finite-cone
     proof when `V` is finite).
   - `Metric.bestvinaMess_exists_boundaryCohomology`: boundary cohomology existence when `V` is
     infinite.
   - `Metric.bestvinaMess_ripsCompactification_acyclic`: reduced Alexander–Spanier acyclicity in
     all degrees and `Metric.HasBestvinaMessCompactification` for `X.ripsComplex d` (`d ≥ d₀`).
   - `Metric.bestvinaMess_exists_boundaryCohomology_of_endCount_eq_one`: `2 ≤ m` boundary
     cohomology for one-ended hyperbolic graphs (`X.endCount = 1`).
   - `Metric.hasBestvinaMessBoundaryCohomology_of_coveringDim_eq` and
     `AbstractSimplicialComplex.hasBestvinaMessBoundaryCohomology_of_coveringDim_eq`: pinning
     the Bestvina–Mess degree `m` from `coveringDim (Metric.GromovBoundary o) = ↑(m - 1)`.
   - `AbstractSimplicialComplex.hasBestvinaMessCompactification_of_isConnBelow`: unconditional
     compactification acyclicity `Metric.HasBestvinaMessCompactification Y.SimplicialMetric oY m`
     for every proper cocompact `m`-dimensional `(m - 1)`-connected hyperbolic `G`-complex `Y`.
3. **Base Cases & Sharpness Counterexamples**:
   - `Metric.bestvinaMess_ripsCompactification_contractible_top_fin_three`: contractibility of
     `GromovCompactification oR` for `(⊤ : SimpleGraph (Fin 3)).ripsComplex d` (`d ≥ 1`).
   - `Metric.bestvinaMess_exists_boundaryCohomology_hasse_int`: boundary cohomology at `m = 1`
     for `SimpleGraph.hasse ℤ`.
   - `Metric.not_exists_hasBestvinaMessBoundaryCohomology_top_fin_two`: sharpness of
     `[Infinite V]` on `⊤ : SimpleGraph (Fin 2)`.
   - `Metric.not_contractibleSpace_gromovCompactification_int`: sharpness of `1 ≤ d₀` / `d ≥ d₀`
     on discrete `ℤ`.

## Main declarations

- `Metric.bestvinaMess_ripsCompactification_and_boundaryCohomology`.
- `Metric.bestvinaMess_ripsCompactification_contractible`,
  `Metric.bestvinaMess_exists_boundaryCohomology`,
  `Metric.bestvinaMess_ripsCompactification_acyclic`,
  `Metric.bestvinaMess_exists_boundaryCohomology_of_endCount_eq_one`,
  `Metric.hasBestvinaMessBoundaryCohomology_of_coveringDim_eq`,
  `AbstractSimplicialComplex.hasBestvinaMessBoundaryCohomology_of_coveringDim_eq`,
  `AbstractSimplicialComplex.hasBestvinaMessCompactification_of_isConnBelow`.
- `Metric.bestvinaMess_ripsCompactification_contractible_top_fin_three`,
  `Metric.bestvinaMess_exists_boundaryCohomology_hasse_int`,
  `Metric.not_exists_hasBestvinaMessBoundaryCohomology_top_fin_two`,
  `Metric.not_contractibleSpace_gromovCompactification_int`.
-/

public section

open Set Topology TauCeti

private lemma isRoughlyGeodesicFrom_of_isRoughlyGeodesic {X : Type*} [PseudoMetricSpace X]
    [Metric.IsRoughlyGeodesic X] (o : X) : Metric.IsRoughlyGeodesicFrom o := by
  obtain ⟨c, hc⟩ := Metric.IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  refine ⟨2 * (3 * c + 1), Metric.IsRoughlyGeodesicFromWith.of_rough_between
    (by linarith [hc.nonneg]) fun x r hr hrx ↦ ?_⟩
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hc.2 o x
  let k : ℕ := min ⌊r⌋₊ N; have hk_le : k ≤ N := min_le_right _ _
  have h0N := abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)
  rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h0N
  have h0k := abs_sub_le_iff.mp (hγ (Nat.zero_le k) hk_le)
  rw [hγ0, Nat.cast_zero, sub_zero] at h0k
  have hkN := abs_sub_le_iff.mp (hγ hk_le le_rfl); rw [hγN] at hkN
  have hk_hi : (k : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hk_lo : r - (c + 1) ≤ (k : ℝ) := by
    rcases le_total ⌊r⌋₊ N with hle | hle
    · rw [show k = ⌊r⌋₊ from min_eq_left hle]; linarith [Nat.lt_floor_add_one r, hc.nonneg]
    · rw [show k = N from min_eq_right hle]; linarith
  exact ⟨γ k, by linarith, by linarith [hc.nonneg], by linarith⟩

private lemma hasBestvinaMessBoundaryCohomology_of_homeomorph {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [Metric.IsGromovHyperbolic X₁] [Metric.IsGromovHyperbolic X₂]
    {o₁ : X₁} {o₂ : X₂} {m : ℕ}
    (e : Metric.GromovBoundary o₁ ≃ₜ Metric.GromovBoundary o₂)
    (h : Metric.HasBestvinaMessBoundaryCohomology X₂ o₂ m) :
    Metric.HasBestvinaMessBoundaryCohomology X₁ o₁ m := by
  refine ⟨h.1, e.coveringDim_congr.trans h.2.1, ?_, fun k hk ↦ ?_⟩
  · have _ := h.2.2.1
    exact (e.reducedASCohomologyEquiv (m - 1)).injective.nontrivial
  · have _ := h.2.2.2 k hk
    exact (e.reducedASCohomologyEquiv k).symm.injective.subsingleton

private lemma contractibleSpace_gromovCompactification_rips_of_dist_le
    {V : Type*} (X : SimpleGraph V) (hconn : X.Connected) [Finite V]
    {d : ℕ} (hd : 1 ≤ d) (hdist : ∀ u v : V, X.dist u v ≤ d) :
    have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
      ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn hd⟩
    have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
      have _ : Finite (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
          SimpleGraph.WithGraphDist.ext h
      have _ : BoundedSpace (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        ⟨(Set.toFinite _).isBounded⟩
      Metric.isGromovHyperbolic_of_boundedSpace
    ∀ oR : (X.ripsComplex d).SimplicialMetric,
      ContractibleSpace (Metric.GromovCompactification oR) := by
  classical
  intro _ _ oR
  let R := X.ripsComplex d
  let v₀ : V := hconn.nonempty.some
  have hreach_dist : ∀ u v : V, X.Reachable u v ∧ X.dist u v ≤ d :=
    fun u v ↦ ⟨hconn u v, hdist u v⟩
  have hcone : PreAbstractSimplicialComplex.IsCone R.toPreAbstractSimplicialComplex v₀ :=
    ⟨R.singleton_mem v₀, fun σ _ ↦ (SimpleGraph.mem_ripsComplex_iff X d (insert v₀ σ)).mpr
      ⟨Finset.insert_nonempty v₀ σ, fun u _ v _ ↦ hreach_dist u v⟩⟩
  have _ : ContractibleSpace R.Realization :=
    AbstractSimplicialComplex.contractibleSpace_realization_of_isCone hcone
  let _ : R.oneSkeleton.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let eWeak : R.Realization ≃ₜ R.SimplicialMetric :=
    R.simplicialMetricHomeomorph
      (AbstractSimplicialComplex.finite_faces_closedStar_of_locallyFinite R)
  have _ : BoundedSpace R.SimplicialMetric := by
    refine Metric.boundedSpace_iff.mpr ⟨3, fun x y ↦ ?_⟩
    obtain ⟨u, _, hxu⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one R x
    obtain ⟨v, _, hyv⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one R y
    have huv : R.oneSkeleton.dist u v ≤ 1 := by
      by_cases heq : u = v
      · subst heq; simp
      · have hpair : ({u, v} : Finset V) ∈ R :=
          (SimpleGraph.mem_ripsComplex_iff X d {u, v}).mpr
            ⟨Finset.insert_nonempty u {v}, fun a _ b _ ↦ hreach_dist a b⟩
        have hadj : R.oneSkeleton.Adj u v :=
          AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨heq, hpair⟩
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    have htri := dist_triangle4 x (AbstractSimplicialComplex.SimplicialMetric.vertex R u)
      (AbstractSimplicialComplex.SimplicialMetric.vertex R v) y
    rw [dist_comm (AbstractSimplicialComplex.SimplicialMetric.vertex R v) y,
      AbstractSimplicialComplex.dist_vertex] at htri
    have huvR : (R.oneSkeleton.dist u v : ℝ) ≤ 1 := by exact_mod_cast huv
    linarith
  have hEmpty : IsEmpty (Metric.GromovBoundary oR) :=
    Metric.isEmpty_gromovBoundary_of_boundedSpace oR
  have hsurj : Function.Surjective (Metric.GromovCompactification.inl oR) := fun z ↦ by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · exact ⟨x, rfl⟩
    · exact hEmpty.elim ξ
  let eInl : R.SimplicialMetric ≃ₜ Metric.GromovCompactification oR :=
    (Metric.isOpenEmbedding_inl oR).toHomeomorphOfSurjective hsurj
  exact (eWeak.trans eInl).symm.contractibleSpace

/-! ### 1. Canonical Bestvina–Mess Theorem -/

namespace Metric

section BestvinaMessMain

/-- **Bestvina–Mess Compactification Contractibility and Boundary Cohomology Theorem**
(Bestvina–Mess 1991, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* 4(3),
469–481, Theorem 1.2 and Corollary 1.4, together with Gromov 1987 / Ghys–de la Harpe 1990 finite
covering dimension of the Gromov boundary): for any infinite, connected, locally finite, Gromov
hyperbolic simple graph `X` admitting a proper cocompact isometric action of a group `G` (finite
vertex stabilizers and finitely many vertex orbits):
1. there exists a scale threshold `d₀ ≥ 1` such that for all `d ≥ d₀` and every basepoint `oR` in
   `(X.ripsComplex d).SimplicialMetric`, `Metric.GromovCompactification oR` is contractible;
2. for every basepoint `oX : X.WithGraphDist`, there exists `m : ℕ` satisfying
   `Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`. -/
theorem bestvinaMess_ripsCompactification_and_boundaryCohomology.{u, v}
    {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Infinite V]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) :
    (∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (d : ℕ) (hd : 1 ≤ d), d₀ ≤ d →
      have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
        ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
      have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
      ∀ oR : (X.ripsComplex d).SimplicialMetric,
        ContractibleSpace (Metric.GromovCompactification oR)) ∧
    (∀ oX : X.WithGraphDist,
      ∃ m : ℕ, Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m) :=
  let _ := hprop
  ⟨PaperLib.exists_contractibleSpace_gromovCompactification_ripsComplex X,
    PaperLib.exists_hasBestvinaMessBoundaryCohomology X hcoc⟩

end BestvinaMessMain

/-! ### 2. Standard Corollaries -/

section BestvinaMessCorollaries

/-- **Bestvina–Mess Rips Compactification Contractibility**: for any connected, locally finite,
Gromov hyperbolic simple graph `X` admitting a proper cocompact isometric action of `G`, there
exists `d₀ ≥ 1` such that for all `d ≥ d₀` and every basepoint
`oR : (X.ripsComplex d).SimplicialMetric`, `Metric.GromovCompactification oR` is contractible
(unconditional via simplicial cones when `V` is finite). -/
theorem bestvinaMess_ripsCompactification_contractible.{u, v}
    {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (d : ℕ) (hd : 1 ≤ d), d₀ ≤ d →
      have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
        ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
      have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
      ∀ oR : (X.ripsComplex d).SimplicialMetric,
        ContractibleSpace (Metric.GromovCompactification oR) := by
  classical
  by_cases hinf : Infinite V
  · have _ : Infinite V := hinf
    exact (bestvinaMess_ripsCompactification_and_boundaryCohomology X hprop hcoc).1
  · have hfin : Finite V := not_infinite_iff_finite.mp hinf
    let _ : Fintype V := Fintype.ofFinite V
    let d₀ : ℕ := max 1 (Finset.univ.sup fun u : V ↦ Finset.univ.sup fun v : V ↦ X.dist u v)
    refine ⟨d₀, le_max_left _ _, fun d hd hle oR ↦ ?_⟩
    have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
      ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
    have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
      SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
    have hdist : ∀ u v : V, X.dist u v ≤ d := fun u v ↦
      ((Finset.le_sup (Finset.mem_univ v)).trans
        (Finset.le_sup (f := fun u : V ↦ Finset.univ.sup fun v : V ↦ X.dist u v)
          (Finset.mem_univ u))).trans ((le_max_right _ _).trans hle)
    exact contractibleSpace_gromovCompactification_rips_of_dist_le X hconn.out hd hdist oR

/-- **Bestvina–Mess Boundary Cohomology Theorem**: for any infinite, connected, locally finite,
Gromov hyperbolic simple graph `X` admitting a proper cocompact isometric `G`-action and any
basepoint `oX : X.WithGraphDist`, there exists `m : ℕ` satisfying
`Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`. -/
theorem bestvinaMess_exists_boundaryCohomology.{u, v}
    {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite] [Infinite V]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (oX : X.WithGraphDist) :
    ∃ m : ℕ, Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m :=
  (bestvinaMess_ripsCompactification_and_boundaryCohomology X hprop hcoc).2 oX

/-- **Bestvina–Mess Rips Compactification Acyclicity**: under the hypotheses of
`Metric.bestvinaMess_ripsCompactification_contractible`, there exists `d₀ ≥ 1` such that for all
`d ≥ d₀` and every basepoint `oR : (X.ripsComplex d).SimplicialMetric`, the reduced
Alexander–Spanier cohomology of `Metric.GromovCompactification oR` vanishes in all degrees, and in
particular `Metric.HasBestvinaMessCompactification (X.ripsComplex d).SimplicialMetric oR m` holds
for all `1 ≤ m`. -/
theorem bestvinaMess_ripsCompactification_acyclic.{u, v}
    {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (d : ℕ) (hd : 1 ≤ d), d₀ ≤ d →
      have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
        ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
      have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
      ∀ oR : (X.ripsComplex d).SimplicialMetric,
        (∀ k : ℕ, Subsingleton (AlgebraicTopology.ReducedASCohomology
          (Metric.GromovCompactification oR) k)) ∧
        (∀ m : ℕ, 1 ≤ m →
          Metric.HasBestvinaMessCompactification (X.ripsComplex d).SimplicialMetric oR m) := by
  obtain ⟨d₀, hd₀, hcont⟩ := bestvinaMess_ripsCompactification_contractible X hprop hcoc
  refine ⟨d₀, hd₀, fun d hd hle oR ↦ ?_⟩
  have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
    SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
  have _ : ContractibleSpace (Metric.GromovCompactification oR) := hcont d hd hle oR
  let _ : (X.ripsComplex d).oneSkeleton.LocallyFinite :=
    SimpleGraph.locallyFiniteOneSkeletonRipsComplex X hconn.out d
  let _ : ProperSpace (X.ripsComplex d).SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite (X.ripsComplex d)
  let _ : Metric.IsRoughlyGeodesicFrom oR := isRoughlyGeodesicFrom_of_isRoughlyGeodesic oR
  have hsub : ∀ k : ℕ,
      Subsingleton (AlgebraicTopology.ReducedASCohomology (Metric.GromovCompactification oR) k) :=
    fun k ↦
      AlgebraicTopology.subsingleton_reducedASCohomology_of_contractibleSpace_of_compactSpace k
  exact ⟨hsub, fun m hm ↦ ⟨hm, hsub (m - 1)⟩⟩

/-- **One-Ended Bestvina–Mess Boundary Cohomology**: for a one-ended (`X.endCount = 1`),
connected, locally finite, Gromov hyperbolic simple graph `X` with a proper cocompact isometric
`G`-action, there exists `m ≥ 2` satisfying
`Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`. -/
theorem bestvinaMess_exists_boundaryCohomology_of_endCount_eq_one.{u, v}
    {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (hend : X.endCount = 1) (oX : X.WithGraphDist) :
    ∃ m : ℕ, 2 ≤ m ∧ Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m := by
  have _ : Infinite V := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h0 := X.endCount_eq_zero_of_finite
    rw [hend] at h0
    exact one_ne_zero h0
  obtain ⟨m, hm⟩ := bestvinaMess_exists_boundaryCohomology X hprop hcoc oX
  exact ⟨m, two_le_of_hasBestvinaMessBoundaryCohomology_of_endCount_eq_one X hend oX hm, hm⟩

/-- **Bestvina–Mess Boundary Cohomology at Fixed Covering Dimension**: for a connected, locally
finite, Gromov hyperbolic simple graph `X` with a proper cocompact isometric `G`-action, if
`coveringDim (GromovBoundary oX) = ↑(m - 1)` for `1 ≤ m`, then `X.WithGraphDist` satisfies
`Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`. -/
theorem hasBestvinaMessBoundaryCohomology_of_coveringDim_eq.{u, v}
    {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (oX : X.WithGraphDist) {m : ℕ} (hm : 1 ≤ m)
    (hdim : coveringDim (GromovBoundary oX) = ((m - 1 : ℕ) : WithBot ℕ∞)) :
    Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m := by
  have _ : Infinite V := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have _ : Finite X.WithGraphDist :=
      Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
        SimpleGraph.WithGraphDist.ext h
    have _ : BoundedSpace X.WithGraphDist := ⟨(Set.toFinite _).isBounded⟩
    have _ : IsEmpty (GromovBoundary oX) := isEmpty_gromovBoundary_of_boundedSpace oX
    rw [coveringDim_of_isEmpty] at hdim
    exact WithBot.bot_ne_coe hdim
  obtain ⟨m', hm'⟩ := bestvinaMess_exists_boundaryCohomology X hprop hcoc oX
  have hsub : m' - 1 = m - 1 := by
    have heq : ((m' - 1 : ℕ) : WithBot ℕ∞) = ((m - 1 : ℕ) : WithBot ℕ∞) :=
      hm'.2.1.symm.trans hdim
    exact Nat.cast_injective (WithBot.coe_injective heq)
  have hm_eq : m' = m := by have := hm'.1; omega
  exact hm_eq ▸ hm'

end BestvinaMessCorollaries

end Metric

namespace AbstractSimplicialComplex

section BestvinaMessSimplicialCorollaries

/-- **Simplicial Complex Bestvina–Mess Boundary Cohomology at Fixed Covering Dimension**: for a
simplicial complex `Y` with connected locally finite Gromov hyperbolic `1`-skeleton and a proper
cocompact simplicial `G`-action, if `coveringDim (Metric.GromovBoundary oY) = ↑(m - 1)` for
`1 ≤ m`, then `Metric.HasBestvinaMessBoundaryCohomology Y.SimplicialMetric oY m` holds. -/
theorem hasBestvinaMessBoundaryCohomology_of_coveringDim_eq.{u, v}
    {V : Type u} (Y : AbstractSimplicialComplex V)
    [Fact Y.oneSkeleton.Connected] [Y.oneSkeleton.LocallyFinite]
    [Metric.IsGromovHyperbolic Y.oneSkeleton.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [Y.IsSimplicialAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hcoc : Finite (MulAction.orbitRel.Quotient G V))
    (oY : Y.SimplicialMetric) {m : ℕ} (hm : 1 ≤ m)
    (hdim : coveringDim (Metric.GromovBoundary oY) = ((m - 1 : ℕ) : WithBot ℕ∞)) :
    Metric.HasBestvinaMessBoundaryCohomology Y.SimplicialMetric oY m := by
  let oX : Y.oneSkeleton.WithGraphDist := Y.toWithGraphDist oY
  let e : Metric.GromovBoundary oY ≃ₜ Metric.GromovBoundary oX :=
    Metric.gromovBoundaryHomeomorph (Y.isQuasiIsometry_toWithGraphDist) oY oX
  have hdimX : coveringDim (Metric.GromovBoundary oX) = ((m - 1 : ℕ) : WithBot ℕ∞) :=
    e.coveringDim_congr.symm.trans hdim
  exact hasBestvinaMessBoundaryCohomology_of_homeomorph e
    (Metric.hasBestvinaMessBoundaryCohomology_of_coveringDim_eq Y.oneSkeleton hprop hcoc oX hm
      hdimX)

/-- **Unconditional Bestvina–Mess Compactification Acyclicity for `(m - 1)`-Connected
`m`-Dimensional Hyperbolic `G`-Complexes**: for any `m`-dimensional (`m ≥ 1`), `(m - 1)`-connected
simplicial complex `Y` with connected locally finite Gromov hyperbolic `1`-skeleton and a proper
cocompact simplicial `G`-action (finite vertex stabilizers and finite quotient `(Y.quotient G)`),
`Metric.HasBestvinaMessCompactification Y.SimplicialMetric oY m` holds at every basepoint `oY`. -/
theorem hasBestvinaMessCompactification_of_isConnBelow.{u, v}
    {V : Type u} (Y : AbstractSimplicialComplex V)
    [hconnY1 : Fact Y.oneSkeleton.Connected] [Y.oneSkeleton.LocallyFinite]
    [Metric.IsGromovHyperbolic Y.oneSkeleton.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [Y.IsSimplicialAction G]
    (hprop : ∀ v : V, Finite (MulAction.stabilizer G v))
    (hfin : (Y.quotient G).faces.Finite)
    {m : ℕ} (hm : 1 ≤ m) (hdimY : Y.dimension ≤ (m : WithBot ℕ∞))
    (hconnY : TopologicalSpace.IsConnBelow m Y.Realization) (oY : Y.SimplicialMetric) :
    Metric.HasBestvinaMessCompactification Y.SimplicialMetric oY m := by
  classical
  have hcoc : Finite (MulAction.orbitRel.Quotient G V) :=
    finite_orbitRel_quotient_of_finite_quotient Y G hfin
  obtain ⟨d, hd, hacyc⟩ :=
    Metric.bestvinaMess_ripsCompactification_acyclic Y.oneSkeleton hprop hcoc
  let R := Y.oneSkeleton.ripsComplex d
  have _ : Fact R.oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected Y.oneSkeleton hconnY1.out hd⟩
  have _ : Metric.IsGromovHyperbolic R.oneSkeleton.WithGraphDist :=
    SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex Y.oneSkeleton hd
  let _ : R.oneSkeleton.LocallyFinite :=
    SimpleGraph.locallyFiniteOneSkeletonRipsComplex Y.oneSkeleton hconnY1.out d
  have hsk1 : (R.skeleton m).oneSkeleton = R.oneSkeleton := R.oneSkeleton_skeleton hm
  have _ : Fact (R.skeleton m).oneSkeleton.Connected := ⟨by rw [hsk1]; exact Fact.out⟩
  let eSk : (R.skeleton m).oneSkeleton.WithGraphDist ≃ᵢ R.oneSkeleton.WithGraphDist :=
    { toFun := fun w ↦ .ofVert w.toVert, invFun := fun w ↦ .ofVert w.toVert
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        simp [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hsk1] }
  have _ : Metric.IsGromovHyperbolic (R.skeleton m).oneSkeleton.WithGraphDist :=
    eSk.isometry.isGromovHyperbolic
  let _ : (R.skeleton m).oneSkeleton.LocallyFinite := by rwa [hsk1]
  let _ : ProperSpace R.SimplicialMetric := properSpace_simplicialMetric_of_locallyFinite R
  let _ : ProperSpace (R.skeleton m).SimplicialMetric :=
    properSpace_simplicialMetric_of_locallyFinite (R.skeleton m)
  have hYRm : Y ≤ R.skeleton m :=
    le_skeleton_of_dimension_le (Y.le_ripsComplex_oneSkeleton hd) hdimY
  let ιYRm : C(Y.SimplicialMetric, (R.skeleton m).SimplicialMetric) := simplicialMetricMap hYRm
  let ιRmR : C((R.skeleton m).SimplicialMetric, R.SimplicialMetric) :=
    simplicialMetricMap (R.skeleton_le m)
  let oRm : (R.skeleton m).SimplicialMetric := ιYRm oY
  let oR : R.SimplicialMetric := ιRmR oRm
  let _ : Metric.IsRoughlyGeodesicFrom oRm := isRoughlyGeodesicFrom_of_isRoughlyGeodesic oRm
  obtain ⟨L₀, C₀, r, hrQI, hret⟩ :=
    Y.exists_isQuasiIsometricEmbedding_retraction_ripsSkeleton hprop hfin hm hd hdimY hconnY
  have hιYRm_QI : Metric.IsQuasiIsometricEmbedding L₀ C₀ ιYRm := by
    refine ⟨hrQI.one_le, hrQI.nonneg, fun y₁ y₂ ↦ ?_⟩
    have hlip : dist (ιYRm y₁) (ιYRm y₂) ≤ dist y₁ y₂ := dist_simplicialMetricMap_le hYRm y₁ y₂
    have hlo_r : dist y₁ y₂ ≤ L₀ * dist (ιYRm y₁) (ιYRm y₂) + C₀ := by
      have h1 : r (ιYRm y₁) = y₁ := DFunLike.congr_fun hret y₁
      have h2 : r (ιYRm y₂) = y₂ := DFunLike.congr_fun hret y₂
      simpa only [h1, h2] using hrQI.dist_le (ιYRm y₁) (ιYRm y₂)
    have hinv_pos : 0 ≤ L₀⁻¹ := inv_nonneg.mpr hrQI.pos.le
    have hmul := mul_le_mul_of_nonneg_left hlo_r hinv_pos
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hrQI.pos.ne', one_mul] at hmul
    have hC_le : L₀⁻¹ * C₀ ≤ C₀ :=
      mul_le_of_le_one_left hrQI.nonneg (inv_le_one_of_one_le₀ hrQI.one_le)
    have hhi_le : dist y₁ y₂ ≤ L₀ * dist y₁ y₂ :=
      le_mul_of_one_le_left dist_nonneg hrQI.one_le
    exact ⟨by linarith, by linarith [hrQI.nonneg]⟩
  have hR_sub : Subsingleton (AlgebraicTopology.ReducedASCohomology
      (Metric.GromovCompactification oR) (m - 1)) := (hacyc d hd le_rfl oR).1 (m - 1)
  have hrel_sub : Subsingleton (AlgebraicTopology.RelASCohomology
      (Metric.GromovCompactification oR)
      (Set.range (Metric.gromovCompactificationMap ιRmR
        (isQuasiIsometry_simplicialMetricMap_skeleton_le (K := R) hm).isQuasiIsometricEmbedding
        oRm oR)) ((m - 1) + 1)) := by
    rw [Nat.sub_add_cancel hm]
    exact AlgebraicTopology.subsingleton_relASCohomology_gromovCompactification_skeleton
      R hm oRm oR
  let ιRmR_QI := isQuasiIsometry_simplicialMetricMap_skeleton_le (K := R) hm
  let ιRmR_bar : C(Metric.GromovCompactification oRm, Metric.GromovCompactification oR) :=
    Metric.gromovCompactificationMap ιRmR ιRmR_QI.isQuasiIsometricEmbedding oRm oR
  have hrange_closed : IsClosed (Set.range ιRmR_bar) :=
    (isCompact_range ιRmR_bar.continuous).isClosed
  have hrange_sub : Subsingleton (AlgebraicTopology.ReducedASCohomology
      (Set.range ιRmR_bar) (m - 1)) :=
    AlgebraicTopology.subsingleton_reducedASCohomology_of_closed_pair hrange_closed (m - 1)
      hR_sub hrel_sub
  have hιRmR_bar_inj : Function.Injective ιRmR_bar := fun z₁ z₂ h ↦ by
    rcases z₁.eq_inl_or_eq_inr with ⟨x₁, rfl⟩ | ⟨ξ₁, rfl⟩ <;>
    rcases z₂.eq_inl_or_eq_inr with ⟨x₂, rfl⟩ | ⟨ξ₂, rfl⟩
    · rw [Metric.gromovCompactificationMap_inl, Metric.gromovCompactificationMap_inl,
        Metric.GromovCompactification.inl_inj] at h
      have hval : x₁.toRealization.1 = x₂.toRealization.1 := by
        have hv := congrArg (fun z : R.SimplicialMetric ↦ z.toRealization.1) h
        simpa only [ιRmR, simplicialMetricMap_apply, realizationMap_val] using hv
      exact congrArg (Metric.GromovCompactification.inl oRm)
        (SimplicialMetric.ext (Subtype.ext hval))
    · rw [Metric.gromovCompactificationMap_inl, Metric.gromovCompactificationMap_inr] at h
      exact absurd h (Metric.GromovCompactification.inl_ne_inr _ _)
    · rw [Metric.gromovCompactificationMap_inr, Metric.gromovCompactificationMap_inl] at h
      exact absurd h (Metric.GromovCompactification.inr_ne_inl _ _)
    · rw [Metric.gromovCompactificationMap_inr, Metric.gromovCompactificationMap_inr,
        Metric.GromovCompactification.inr_inj] at h
      have h' : Metric.gromovBoundaryHomeomorph ιRmR_QI oRm oR ξ₁ =
          Metric.gromovBoundaryHomeomorph ιRmR_QI oRm oR ξ₂ := by
        simpa only [Metric.gromovBoundaryHomeomorph_apply] using h
      exact congrArg (Metric.GromovCompactification.inr oRm)
        ((Metric.gromovBoundaryHomeomorph ιRmR_QI oRm oR).injective h')
  let eRange : Metric.GromovCompactification oRm ≃ₜ Set.range ιRmR_bar :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ιRmR_bar hιRmR_bar_inj)
      (ιRmR_bar.continuous.subtype_mk _)
  have hRm_sub : Subsingleton (AlgebraicTopology.ReducedASCohomology
      (Metric.GromovCompactification oRm) (m - 1)) :=
    (eRange.reducedASCohomologyEquiv (m - 1)).symm.injective.subsingleton
  let ιYRm_bar : C(Metric.GromovCompactification oY, Metric.GromovCompactification oRm) :=
    Metric.gromovCompactificationMap ιYRm hιYRm_QI oY oRm
  let r_bar : C(Metric.GromovCompactification oRm, Metric.GromovCompactification oY) :=
    Metric.gromovCompactificationMap r hrQI oRm oY
  have hret_bar : r_bar.comp ιYRm_bar = ContinuousMap.id (Metric.GromovCompactification oY) := by
    ext z
    rcases z.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨ξ, rfl⟩
    · simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ιYRm_bar, r_bar,
        Metric.gromovCompactificationMap_inl]
      exact congrArg (Metric.GromovCompactification.inl oY) (DFunLike.congr_fun hret y)
    · simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, ιYRm_bar, r_bar,
        Metric.gromovCompactificationMap_inr]
      have hbd := Metric.gromovBoundaryMap_comp_eq_id hιYRm_QI hrQI oY oRm (K := 0) fun y ↦ by
        rw [show r (ιYRm y) = y from DFunLike.congr_fun hret y, dist_self]
      exact congrArg (Metric.GromovCompactification.inr oY) (congrFun hbd ξ)
  exact ⟨hm, (AlgebraicTopology.reducedASCohomologyMap_injective_of_retraction
    hret_bar (m - 1)).subsingleton⟩

end BestvinaMessSimplicialCorollaries

end AbstractSimplicialComplex

/-! ### 3. Unmarked Base Cases and Hypothesis-Sharpness Counterexamples -/

namespace Metric

section BaseAndSharpness

/-- **Base Case 1 (Finite Complete Graph Rips Compactification)**: on the complete graph
`X := (⊤ : SimpleGraph (Fin 3))`, for every scale `d ≥ 1` and every basepoint
`oR : (X.ripsComplex d).SimplicialMetric`, `Metric.GromovCompactification oR` is unconditionally
contractible under standard Lean axioms. -/
theorem bestvinaMess_ripsCompactification_contractible_top_fin_three :
    let X : SimpleGraph (Fin 3) := ⊤
    have hconn : Fact X.Connected := ⟨SimpleGraph.connected_top⟩
    ∀ (d : ℕ) (hd : 1 ≤ d),
      have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
        ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
      have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        have _ : Finite (X.ripsComplex d).oneSkeleton.WithGraphDist :=
          Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
            SimpleGraph.WithGraphDist.ext h
        have _ : BoundedSpace (X.ripsComplex d).oneSkeleton.WithGraphDist :=
          ⟨(Set.toFinite _).isBounded⟩
        Metric.isGromovHyperbolic_of_boundedSpace
      ∀ oR : (X.ripsComplex d).SimplicialMetric,
        ContractibleSpace (Metric.GromovCompactification oR) := by
  intro X hconn d hd _ _ oR
  have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
    have _ : Finite (X.ripsComplex d).oneSkeleton.WithGraphDist :=
      Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
        SimpleGraph.WithGraphDist.ext h
    have _ : BoundedSpace (X.ripsComplex d).oneSkeleton.WithGraphDist :=
      ⟨(Set.toFinite _).isBounded⟩
    Metric.isGromovHyperbolic_of_boundedSpace
  have hdist : ∀ u v : Fin 3, X.dist u v ≤ d := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · have hadj : X.Adj u v := by simpa [X] using huv
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; exact hd
  exact contractibleSpace_gromovCompactification_rips_of_dist_le X hconn.out hd hdist oR

/-- **Base Case 2 (Bi-Infinite Integer Line Graph)**: on the two-ended tree
`SimpleGraph.hasse ℤ`, `Metric.HasBestvinaMessBoundaryCohomology` holds unconditionally under
standard Lean axioms (witnessed at `m = 1` via isometry with `ℤ`). -/
theorem bestvinaMess_exists_boundaryCohomology_hasse_int :
    have _ : Fact (SimpleGraph.hasse ℤ).Connected := ⟨SimpleGraph.isTree_hasse_int.connected⟩
    have _ : Metric.IsGromovHyperbolic (SimpleGraph.hasse ℤ).WithGraphDist :=
      (Isometry.of_dist_eq (f := fun w : (SimpleGraph.hasse ℤ).WithGraphDist ↦ w.toVert)
        fun a b ↦ by
          rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, SimpleGraph.dist_hasse_int,
            Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl).isGromovHyperbolic
    ∃ m : ℕ, Metric.HasBestvinaMessBoundaryCohomology (SimpleGraph.hasse ℤ).WithGraphDist
      (.ofVert 0) m := by
  intro _ _
  let eIso : (SimpleGraph.hasse ℤ).WithGraphDist ≃ᵢ ℤ :=
    { toFun := fun w ↦ w.toVert, invFun := fun z ↦ .ofVert z
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, SimpleGraph.dist_hasse_int,
          Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl }
  have hQI : Metric.IsQuasiIsometry (1 : ℝ) 0 eIso :=
    ⟨⟨le_rfl, le_rfl, fun a b ↦ by simp [eIso.dist_eq]⟩,
      fun y ↦ ⟨eIso.symm y, by simp⟩⟩
  let eBdry : Metric.GromovBoundary (SimpleGraph.WithGraphDist.ofVert (Γ := SimpleGraph.hasse ℤ) 0)
      ≃ₜ Metric.GromovBoundary (0 : ℤ) :=
    Metric.gromovBoundaryHomeomorph hQI (.ofVert 0) (0 : ℤ)
  exact ⟨1, hasBestvinaMessBoundaryCohomology_of_homeomorph eBdry
    hasBestvinaMessBoundaryCohomology_int⟩

/-- **Sharpness Counterexample 1 (Necessity of `[Infinite V]`)**: on the finite complete
graph `⊤ : SimpleGraph (Fin 2)` (which satisfies all other hypotheses of
`Metric.bestvinaMess_exists_boundaryCohomology`), no `m : ℕ` satisfies
`Metric.HasBestvinaMessBoundaryCohomology`, because the Gromov boundary is empty
(`coveringDim = ⊥`). -/
theorem not_exists_hasBestvinaMessBoundaryCohomology_top_fin_two :
    have _ : Fact (⊤ : SimpleGraph (Fin 2)).Connected := ⟨SimpleGraph.connected_top⟩
    have _ : Metric.IsGromovHyperbolic (⊤ : SimpleGraph (Fin 2)).WithGraphDist :=
      have _ : Finite (⊤ : SimpleGraph (Fin 2)).WithGraphDist :=
        Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
          SimpleGraph.WithGraphDist.ext h
      have _ : BoundedSpace (⊤ : SimpleGraph (Fin 2)).WithGraphDist :=
        ⟨(Set.toFinite _).isBounded⟩
      Metric.isGromovHyperbolic_of_boundedSpace
    ¬ ∃ m : ℕ, Metric.HasBestvinaMessBoundaryCohomology
      (⊤ : SimpleGraph (Fin 2)).WithGraphDist (.ofVert 0) m := by
  intro _ _
  have _ : Finite (⊤ : SimpleGraph (Fin 2)).WithGraphDist :=
    Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
      SimpleGraph.WithGraphDist.ext h
  have _ : BoundedSpace (⊤ : SimpleGraph (Fin 2)).WithGraphDist := ⟨(Set.toFinite _).isBounded⟩
  rintro ⟨m, hm⟩
  have _ : IsEmpty (Metric.GromovBoundary
      (SimpleGraph.WithGraphDist.ofVert (Γ := (⊤ : SimpleGraph (Fin 2))) 0)) :=
    isEmpty_gromovBoundary_of_boundedSpace _
  have hdim := hm.2.1
  rw [coveringDim_of_isEmpty] at hdim
  exact WithBot.bot_ne_coe hdim

/-- **Sharpness Counterexample 2 (Necessity of the Rips Scale Threshold `1 ≤ d₀`)**:
on discrete `ℤ` (corresponding to the `0`-scale Rips complex `(SimpleGraph.hasse ℤ).ripsComplex 0`),
`Metric.GromovCompactification (0 : ℤ)` is not contractible, because its reduced `0`-th
Alexander–Spanier cohomology is nontrivial whereas every compact contractible space is acyclic. -/
theorem not_contractibleSpace_gromovCompactification_int :
    ¬ ContractibleSpace (Metric.GromovCompactification (0 : ℤ)) := fun hcont ↦ by
  have _ : ContractibleSpace (Metric.GromovCompactification (0 : ℤ)) := hcont
  have _ : Subsingleton (AlgebraicTopology.ReducedASCohomology
      (Metric.GromovCompactification (0 : ℤ)) 0) :=
    AlgebraicTopology.subsingleton_reducedASCohomology_of_contractibleSpace_of_compactSpace 0
  have _ : Nontrivial (AlgebraicTopology.ReducedASCohomology
      (Metric.GromovCompactification (0 : ℤ)) 0) :=
    nontrivial_reducedASCohomology_gromovCompactification_int
  exact false_of_nontrivial_of_subsingleton
    (AlgebraicTopology.ReducedASCohomology (Metric.GromovCompactification (0 : ℤ)) 0)

end BaseAndSharpness

end Metric
