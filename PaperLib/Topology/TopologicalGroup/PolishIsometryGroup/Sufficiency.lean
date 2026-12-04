module

public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic

import Mathlib.Topology.MetricSpace.Polish
import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.CosetMetric

/-!
# Sufficiency Direction of the Kwiatkowska–Solecki Characterization

This module proves the sufficiency direction (and arbitrary-universe transfer) of the
Kwiatkowska–Solecki characterization of Polish isometry groups of locally compact separable metric
spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

Given a Polish topological group $G$ satisfying Kwiatkowska–Solecki Property $(*)$, we assemble a
locally compact separable metric space $M_0$ from a countable spine of isolated anchor points
together with the homogeneous spaces $X_n = G / H_n$ (equipped with bounded left-invariant metrics
from `PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.CosetMetric`) and duplicated closed
diagonal orbit closures
$F_{n,m,k} = \overline{\{(g H_n, g d_k H_m) \mid g \in G\}} \subseteq X_n \times X_m$,
coupled by $1$-Lipschitz distance perturbations so that every surjective isometry of $M_0$ fixes
all anchors, stabilizes every piece, and is given by left translation by a unique $g \in G$
recovered via Raïkov completeness of $G$.

## Main declarations

* `PaperLib.TopologicalGroup.exists_locallyCompact_separable_isometryGroup_direct`

## References

* A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  *Ergodic Theory Dynam. Systems* **31** (2011), no. 2, 405–421, Theorem 1.2,
  DOI `10.1017/S0143385709001138`.
* S. Gao, *Invariant Descriptive Set Theory*, Chapman and Hall/CRC (2008),
  DOI `10.1201/9781584887942`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
-/

open Filter Set Topology Function TopologicalSpace
open scoped Uniformity

namespace PaperLib

/-! ### Rigidified Locally Compact Separable Metric Space Realization -/

section Realization

/-- Index type for the metric pieces of the rigidified Kwiatkowska–Solecki space:
`Sum.inl n` indexes the coset space $X_n = G / H_n$, while `Sum.inr (n, m, k, b)` indexes the
left (`b = false`) and right (`b = true`) copies of the closed diagonal orbit closure
$F_{n, m, k} = \overline{\{(g H_n, g d_k H_m) \mid g \in G\}} \subseteq X_n \times X_m$. -/
private abbrev PieceIdx : Type := ℕ ⊕ (ℕ × ℕ × ℕ × Bool)

private noncomputable def pieceToNat : PieceIdx ≃ ℕ :=
  let _ : Infinite PieceIdx := Infinite.of_injective Sum.inl Sum.inl_injective
  let _ : Denumerable PieceIdx := Denumerable.ofEncodableOfInfinite PieceIdx
  Denumerable.eqv PieceIdx

/-- Bundled data for the Kwiatkowska–Solecki realization of a Polish group `G` satisfying
Property $(*)$. -/
private structure RealizationData (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] where
  U : ℕ → Set G
  hU_basis : (𝓝 (1 : G)).HasAntitoneBasis U
  H : ℕ → Subgroup G
  hH_ks : ∀ n, PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup (H n)
  hH_sub : ∀ n, (H n : Set G) ⊆ U n
  mX : ∀ n, MetricSpace (G ⧸ H n)
  hmX_top : ∀ n, (mX n).toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace (G ⧸ H n))
  hmX_smul : ∀ n (g : G) (x y : G ⧸ H n),
    @dist _ (mX n).toDist (g • x) (g • y) = @dist _ (mX n).toDist x y
  hmX_le : ∀ n (x y : G ⧸ H n), @dist _ (mX n).toDist x y ≤ 1 / 10
  D : ℕ → G
  hD_zero : D 0 = 1
  hD_dense : Dense (range D)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

private noncomputable def mkRealizationData
    (hG : PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty G) :
    RealizationData G := by
  classical
  have hU_ex := Filter.exists_antitone_basis (𝓝 (1 : G))
  let U := hU_ex.choose
  have hU_basis : (𝓝 (1 : G)).HasAntitoneBasis U := hU_ex.choose_spec
  have hH_ex : ∀ n, ∃ H : Subgroup G,
      (H : Set G) ⊆ U n ∧ PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup H :=
    fun n ↦ hG (U n) (hU_basis.mem n)
  let H : ℕ → Subgroup G := fun n ↦ (hH_ex n).choose
  have hH_sub : ∀ n, (H n : Set G) ⊆ U n := fun n ↦ (hH_ex n).choose_spec.1
  have hH_ks : ∀ n, PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup (H n) :=
    fun n ↦ (hH_ex n).choose_spec.2
  have hm_ex : ∀ n, ∃ m : MetricSpace (G ⧸ H n),
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (G ⧸ H n)) ∧
      (∀ g : G, ∀ x y : G ⧸ H n, @dist _ m.toDist (g • x) (g • y) = @dist _ m.toDist x y) ∧
      (∀ x y : G ⧸ H n, @dist _ m.toDist x y ≤ 1 / 10) :=
    fun n ↦ PaperLib.TopologicalGroup.exists_leftInvariant_bounded_metricSpace_quotient (hH_ks n)
  let _ : Nonempty G := ⟨1⟩
  let seq := TopologicalSpace.denseSeq G
  let D : ℕ → G := fun k ↦ match k with
    | 0 => 1
    | k + 1 => seq k
  have hD_dense : Dense (range D) := by
    have hsub : range seq ⊆ range D := by
      rintro x ⟨k, rfl⟩
      exact ⟨k + 1, rfl⟩
    exact (TopologicalSpace.denseRange_denseSeq G).mono hsub
  exact
    { U := U
      hU_basis := hU_basis
      H := H
      hH_ks := hH_ks
      hH_sub := hH_sub
      mX := fun n ↦ (hm_ex n).choose
      hmX_top := fun n ↦ (hm_ex n).choose_spec.1
      hmX_smul := fun n ↦ (hm_ex n).choose_spec.2.1
      hmX_le := fun n ↦ (hm_ex n).choose_spec.2.2
      D := D
      hD_zero := rfl
      hD_dense := hD_dense }

namespace RealizationData

variable (R : RealizationData G)

/-- The closed diagonal orbit closure $F_{n,m,k} \subseteq (G / H_n) \times (G / H_m)$. -/
private def diagSet (n m k : ℕ) : Set ((G ⧸ R.H n) × (G ⧸ R.H m)) :=
  closure {p : (G ⧸ R.H n) × (G ⧸ R.H m) |
    ∃ g : G, p = ((g : G ⧸ R.H n), ((g * R.D k : G) : G ⧸ R.H m))}

private theorem isClosed_diagSet (n m k : ℕ) : IsClosed (R.diagSet n m k) :=
  isClosed_closure

private theorem mk_mem_diagSet (n m k : ℕ) (g : G) :
    ((g : G ⧸ R.H n), ((g * R.D k : G) : G ⧸ R.H m)) ∈ R.diagSet n m k :=
  subset_closure ⟨g, rfl⟩

private theorem smul_mem_diagSet (n m k : ℕ) (g : G)
    {p : (G ⧸ R.H n) × (G ⧸ R.H m)} (hp : p ∈ R.diagSet n m k) :
    (g • p.1, g • p.2) ∈ R.diagSet n m k := by
  let f : (G ⧸ R.H n) × (G ⧸ R.H m) → (G ⧸ R.H n) × (G ⧸ R.H m) :=
    fun q ↦ (g • q.1, g • q.2)
  have hf : Continuous f :=
    (continuous_const_smul g).comp continuous_fst |>.prodMk
      ((continuous_const_smul g).comp continuous_snd)
  have himg := image_closure_subset_closure_image hf (mem_image_of_mem f hp)
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨g * x, ?_⟩
  change (((g * x : G) : G ⧸ R.H n), (((g * (x * R.D k)) : G) : G ⧸ R.H m)) =
    (((g * x : G) : G ⧸ R.H n), (((g * x * R.D k : G) : G ⧸ R.H m)))
  rw [mul_assoc]

/-- Carrier type for each metric piece indexed by `PieceIdx`. -/
private abbrev PieceCarrier : PieceIdx → Type _
  | Sum.inl n => G ⧸ R.H n
  | Sum.inr (n, m, k, _) => R.diagSet n m k

/-- Distance on each metric piece (coset metric on `X n`, sum metric on `F_{n,m,k}`). -/
private noncomputable def pieceDist : ∀ p : PieceIdx, R.PieceCarrier p → R.PieceCarrier p → ℝ
  | Sum.inl n, x, y => @dist _ (R.mX n).toDist x y
  | Sum.inr (n, m, _, _), x, y =>
      @dist _ (R.mX n).toDist x.1.1 y.1.1 + @dist _ (R.mX m).toDist x.1.2 y.1.2

private theorem pieceDist_nonneg (p : PieceIdx) (x y : R.PieceCarrier p) :
    0 ≤ R.pieceDist p x y := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact @dist_nonneg _ (R.mX n).toPseudoMetricSpace x y
  · exact add_nonneg (@dist_nonneg _ (R.mX n).toPseudoMetricSpace x.1.1 y.1.1)
      (@dist_nonneg _ (R.mX m).toPseudoMetricSpace x.1.2 y.1.2)

private theorem pieceDist_le (p : PieceIdx) (x y : R.PieceCarrier p) :
    R.pieceDist p x y ≤ 1 / 5 := by
  rcases p with n | ⟨n, m, k, b⟩
  · dsimp [pieceDist]
    linarith [R.hmX_le n x y]
  · dsimp [pieceDist]
    linarith [R.hmX_le n x.1.1 y.1.1, R.hmX_le m x.1.2 y.1.2]

private theorem pieceDist_self (p : PieceIdx) (x : R.PieceCarrier p) :
    R.pieceDist p x x = 0 := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact @dist_self _ (R.mX n).toPseudoMetricSpace x
  · simp [pieceDist]

private theorem pieceDist_comm (p : PieceIdx) (x y : R.PieceCarrier p) :
    R.pieceDist p x y = R.pieceDist p y x := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact @dist_comm _ (R.mX n).toPseudoMetricSpace x y
  · simp [pieceDist, @dist_comm _ (R.mX n).toPseudoMetricSpace,
      @dist_comm _ (R.mX m).toPseudoMetricSpace]

private theorem pieceDist_triangle (p : PieceIdx) (x y z : R.PieceCarrier p) :
    R.pieceDist p x z ≤ R.pieceDist p x y + R.pieceDist p y z := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact @dist_triangle _ (R.mX n).toPseudoMetricSpace x y z
  · dsimp [pieceDist]
    linarith [@dist_triangle _ (R.mX n).toPseudoMetricSpace x.1.1 y.1.1 z.1.1,
      @dist_triangle _ (R.mX m).toPseudoMetricSpace x.1.2 y.1.2 z.1.2]

private theorem eq_of_pieceDist_eq_zero (p : PieceIdx) (x y : R.PieceCarrier p)
    (h : R.pieceDist p x y = 0) : x = y := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact @eq_of_dist_eq_zero _ (R.mX n) x y h
  · dsimp [pieceDist] at h
    have h1 := @dist_nonneg _ (R.mX n).toPseudoMetricSpace x.1.1 y.1.1
    have h2 := @dist_nonneg _ (R.mX m).toPseudoMetricSpace x.1.2 y.1.2
    have heq1 : x.1.1 = y.1.1 := @eq_of_dist_eq_zero _ (R.mX n) _ _ (by linarith)
    have heq2 : x.1.2 = y.1.2 := @eq_of_dist_eq_zero _ (R.mX m) _ _ (by linarith)
    exact Subtype.ext (Prod.ext heq1 heq2)

/-- Metric space structure on each piece `R.PieceCarrier p`. -/
@[instance_reducible]
private noncomputable def pieceMetricSpace (p : PieceIdx) : MetricSpace (R.PieceCarrier p) where
  dist := R.pieceDist p
  dist_self := R.pieceDist_self p
  dist_comm := R.pieceDist_comm p
  dist_triangle := R.pieceDist_triangle p
  eq_of_dist_eq_zero := R.eq_of_pieceDist_eq_zero p _ _

private theorem pieceMetricSpace_locallyCompact (p : PieceIdx) :
    @LocallyCompactSpace (R.PieceCarrier p)
      (R.pieceMetricSpace p).toUniformSpace.toTopologicalSpace := by
  rcases p with n | ⟨n, m, k, b⟩
  · have htop : (R.pieceMetricSpace (Sum.inl n)).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (G ⧸ R.H n)) := by
      have h1 : (R.pieceMetricSpace (Sum.inl n)).toUniformSpace.toTopologicalSpace =
          (R.mX n).toUniformSpace.toTopologicalSpace := by
        refine TopologicalSpace.ext_nhds fun x ↦ ?_
        ext s
        rw [@Metric.mem_nhds_iff _ (R.pieceMetricSpace (Sum.inl n)).toPseudoMetricSpace,
          @Metric.mem_nhds_iff _ (R.mX n).toPseudoMetricSpace]
        rfl
      exact h1.trans (R.hmX_top n)
    rw [htop]
    exact (PaperLib.Subgroup.NormalizerQuotient.locallyCompactSpace_iff
      (R.hH_ks n).isOpen_normalizer).mp (R.hH_ks n).locallyCompact_normalizerQuotient
  · let tP : TopologicalSpace ((G ⧸ R.H n) × (G ⧸ R.H m)) := inferInstance
    let _ : LocallyCompactSpace (G ⧸ R.H n) :=
      (PaperLib.Subgroup.NormalizerQuotient.locallyCompactSpace_iff
        (R.hH_ks n).isOpen_normalizer).mp (R.hH_ks n).locallyCompact_normalizerQuotient
    let _ : LocallyCompactSpace (G ⧸ R.H m) :=
      (PaperLib.Subgroup.NormalizerQuotient.locallyCompactSpace_iff
        (R.hH_ks m).isOpen_normalizer).mp (R.hH_ks m).locallyCompact_normalizerQuotient
    have hlc_sub : LocallyCompactSpace (R.diagSet n m k) :=
      (R.isClosed_diagSet n m k).isClosedEmbedding_subtypeVal.locallyCompactSpace
    have htop_n : QuotientGroup.instTopologicalSpace (R.H n) =
        (R.mX n).toUniformSpace.toTopologicalSpace := (R.hmX_top n).symm
    have htop_m : QuotientGroup.instTopologicalSpace (R.H m) =
        (R.mX m).toUniformSpace.toTopologicalSpace := (R.hmX_top m).symm
    have htop : (R.pieceMetricSpace (Sum.inr (n, m, k, b))).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (R.diagSet n m k)) := by
      refine TopologicalSpace.ext_nhds fun x ↦ ?_
      ext s
      rw [@Metric.mem_nhds_iff _
        (R.pieceMetricSpace (Sum.inr (n, m, k, b))).toPseudoMetricSpace,
        nhds_subtype_eq_comap, Filter.mem_comap]
      constructor
      · rintro ⟨ε, hε, hsub⟩
        have hU1 : {a : G ⧸ R.H n | @dist _ (R.mX n).toDist a x.1.1 < ε / 2} ∈ 𝓝 x.1.1 := by
          rw [htop_n]
          exact @Metric.ball_mem_nhds _ (R.mX n).toPseudoMetricSpace x.1.1 (ε / 2) (half_pos hε)
        have hU2 : {b : G ⧸ R.H m | @dist _ (R.mX m).toDist b x.1.2 < ε / 2} ∈ 𝓝 x.1.2 := by
          rw [htop_m]
          exact @Metric.ball_mem_nhds _ (R.mX m).toPseudoMetricSpace x.1.2 (ε / 2) (half_pos hε)
        refine ⟨{a | @dist _ (R.mX n).toDist a x.1.1 < ε / 2} ×ˢ
            {b | @dist _ (R.mX m).toDist b x.1.2 < ε / 2},
          by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU1 hU2, fun y hy ↦ hsub ?_⟩
        change @dist _ (R.mX n).toDist y.1.1 x.1.1 + @dist _ (R.mX m).toDist y.1.2 x.1.2 < ε
        have hy1 : @dist _ (R.mX n).toDist y.1.1 x.1.1 < ε / 2 := hy.1
        have hy2 : @dist _ (R.mX m).toDist y.1.2 x.1.2 < ε / 2 := hy.2
        linarith
      · rintro ⟨V, hV, hVs⟩
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hV
        obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := hV
        rw [htop_n, @Metric.mem_nhds_iff _ (R.mX n).toPseudoMetricSpace] at hV₁
        rw [htop_m, @Metric.mem_nhds_iff _ (R.mX m).toPseudoMetricSpace] at hV₂
        obtain ⟨ε₁, hε₁, hb₁⟩ := hV₁
        obtain ⟨ε₂, hε₂, hb₂⟩ := hV₂
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦ hVs (hV12 ⟨hb₁ ?_, hb₂ ?_⟩)⟩
        · change @dist _ (R.mX n).toDist y.1.1 x.1.1 < ε₁
          have hnn := @dist_nonneg _ (R.mX m).toPseudoMetricSpace y.1.2 x.1.2
          have hy' : @dist _ (R.mX n).toDist y.1.1 x.1.1 +
              @dist _ (R.mX m).toDist y.1.2 x.1.2 < min ε₁ ε₂ := hy
          linarith [min_le_left ε₁ ε₂]
        · change @dist _ (R.mX m).toDist y.1.2 x.1.2 < ε₂
          have hnn := @dist_nonneg _ (R.mX n).toPseudoMetricSpace y.1.1 x.1.1
          have hy' : @dist _ (R.mX n).toDist y.1.1 x.1.1 +
              @dist _ (R.mX m).toDist y.1.2 x.1.2 < min ε₁ ε₂ := hy
          linarith [min_le_right ε₁ ε₂]
    rw [htop]
    exact hlc_sub

private theorem pieceMetricSpace_separable (p : PieceIdx) :
    @SeparableSpace (R.PieceCarrier p)
      (R.pieceMetricSpace p).toUniformSpace.toTopologicalSpace := by
  have hsepX : ∀ n : ℕ, SeparableSpace (G ⧸ R.H n) := fun n ↦
    QuotientGroup.mk_surjective.denseRange.separableSpace QuotientGroup.continuous_mk
  have h2X : ∀ n : ℕ, SecondCountableTopology (G ⧸ R.H n) := fun n ↦ by
    have htop_n : QuotientGroup.instTopologicalSpace (R.H n) =
        (R.mX n).toUniformSpace.toTopologicalSpace := (R.hmX_top n).symm
    rw [htop_n]
    let _ : MetricSpace (G ⧸ R.H n) := R.mX n
    have _ : @SeparableSpace (G ⧸ R.H n) (R.mX n).toUniformSpace.toTopologicalSpace := by
      rw [← htop_n]; exact hsepX n
    infer_instance
  rcases p with n | ⟨n, m, k, b⟩
  · have htop : (R.pieceMetricSpace (Sum.inl n)).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (G ⧸ R.H n)) := by
      have h1 : (R.pieceMetricSpace (Sum.inl n)).toUniformSpace.toTopologicalSpace =
          (R.mX n).toUniformSpace.toTopologicalSpace := by
        refine TopologicalSpace.ext_nhds fun x ↦ ?_
        ext s
        rw [@Metric.mem_nhds_iff _ (R.pieceMetricSpace (Sum.inl n)).toPseudoMetricSpace,
          @Metric.mem_nhds_iff _ (R.mX n).toPseudoMetricSpace]
        rfl
      exact h1.trans (R.hmX_top n)
    rw [htop]
    exact hsepX n
  · have _ : SecondCountableTopology (G ⧸ R.H n) := h2X n
    have _ : SecondCountableTopology (G ⧸ R.H m) := h2X m
    have hsep_sub : SeparableSpace (R.diagSet n m k) := inferInstance
    have htop_n : QuotientGroup.instTopologicalSpace (R.H n) =
        (R.mX n).toUniformSpace.toTopologicalSpace := (R.hmX_top n).symm
    have htop_m : QuotientGroup.instTopologicalSpace (R.H m) =
        (R.mX m).toUniformSpace.toTopologicalSpace := (R.hmX_top m).symm
    have htop : (R.pieceMetricSpace (Sum.inr (n, m, k, b))).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (R.diagSet n m k)) := by
      refine TopologicalSpace.ext_nhds fun x ↦ ?_
      ext s
      rw [@Metric.mem_nhds_iff _
        (R.pieceMetricSpace (Sum.inr (n, m, k, b))).toPseudoMetricSpace,
        nhds_subtype_eq_comap, Filter.mem_comap]
      constructor
      · rintro ⟨ε, hε, hsub⟩
        have hU1 : {a : G ⧸ R.H n | @dist _ (R.mX n).toDist a x.1.1 < ε / 2} ∈ 𝓝 x.1.1 := by
          rw [htop_n]
          exact @Metric.ball_mem_nhds _ (R.mX n).toPseudoMetricSpace x.1.1 (ε / 2) (half_pos hε)
        have hU2 : {b : G ⧸ R.H m | @dist _ (R.mX m).toDist b x.1.2 < ε / 2} ∈ 𝓝 x.1.2 := by
          rw [htop_m]
          exact @Metric.ball_mem_nhds _ (R.mX m).toPseudoMetricSpace x.1.2 (ε / 2) (half_pos hε)
        refine ⟨{a | @dist _ (R.mX n).toDist a x.1.1 < ε / 2} ×ˢ
            {b | @dist _ (R.mX m).toDist b x.1.2 < ε / 2},
          by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU1 hU2, fun y hy ↦ hsub ?_⟩
        change @dist _ (R.mX n).toDist y.1.1 x.1.1 + @dist _ (R.mX m).toDist y.1.2 x.1.2 < ε
        have hy1 : @dist _ (R.mX n).toDist y.1.1 x.1.1 < ε / 2 := hy.1
        have hy2 : @dist _ (R.mX m).toDist y.1.2 x.1.2 < ε / 2 := hy.2
        linarith
      · rintro ⟨V, hV, hVs⟩
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hV
        obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := hV
        rw [htop_n, @Metric.mem_nhds_iff _ (R.mX n).toPseudoMetricSpace] at hV₁
        rw [htop_m, @Metric.mem_nhds_iff _ (R.mX m).toPseudoMetricSpace] at hV₂
        obtain ⟨ε₁, hε₁, hb₁⟩ := hV₁
        obtain ⟨ε₂, hε₂, hb₂⟩ := hV₂
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦ hVs (hV12 ⟨hb₁ ?_, hb₂ ?_⟩)⟩
        · change @dist _ (R.mX n).toDist y.1.1 x.1.1 < ε₁
          have hnn := @dist_nonneg _ (R.mX m).toPseudoMetricSpace y.1.2 x.1.2
          have hy' : @dist _ (R.mX n).toDist y.1.1 x.1.1 +
              @dist _ (R.mX m).toDist y.1.2 x.1.2 < min ε₁ ε₂ := hy
          linarith [min_le_left ε₁ ε₂]
        · change @dist _ (R.mX m).toDist y.1.2 x.1.2 < ε₂
          have hnn := @dist_nonneg _ (R.mX n).toPseudoMetricSpace y.1.1 x.1.1
          have hy' : @dist _ (R.mX n).toDist y.1.1 x.1.1 +
              @dist _ (R.mX m).toDist y.1.2 x.1.2 < min ε₁ ε₂ := hy
          linarith [min_le_right ε₁ ε₂]
    rw [htop]
    exact hsep_sub

/-- Symmetric $1$-Lipschitz coupling function $\delta_{p,q}(y, z) \in [0, 1/2]$ encoding the
identity between the left/right copies of $F_{n,m,k}$ and the two projections to $X_n$ and $X_m$. -/
private noncomputable def coupling :
    ∀ (p q : PieceIdx), R.PieceCarrier p → R.PieceCarrier q → ℝ
  | Sum.inr (n, m, k, false), Sum.inr (n', m', k', true), y, z =>
      if h : n = n' ∧ m = m' ∧ k = k' then
        1 / 2 - (@dist _ (R.mX n).toDist y.1.1 (h.1 ▸ z.1.1) +
          @dist _ (R.mX m).toDist y.1.2 (h.2.1 ▸ z.1.2))
      else 0
  | Sum.inr (n', m', k', true), Sum.inr (n, m, k, false), z, y =>
      if h : n = n' ∧ m = m' ∧ k = k' then
        1 / 2 - (@dist _ (R.mX n).toDist y.1.1 (h.1 ▸ z.1.1) +
          @dist _ (R.mX m).toDist y.1.2 (h.2.1 ▸ z.1.2))
      else 0
  | Sum.inr (n, _, _, false), Sum.inl n', y, z =>
      if h : n = n' then 1 / 2 - @dist _ (R.mX n).toDist y.1.1 (h ▸ z) else 0
  | Sum.inl n', Sum.inr (n, _, _, false), z, y =>
      if h : n = n' then 1 / 2 - @dist _ (R.mX n).toDist y.1.1 (h ▸ z) else 0
  | Sum.inr (_, m, _, true), Sum.inl m', y, z =>
      if h : m = m' then 1 / 2 - @dist _ (R.mX m).toDist y.1.2 (h ▸ z) else 0
  | Sum.inl m', Sum.inr (_, m, _, true), z, y =>
      if h : m = m' then 1 / 2 - @dist _ (R.mX m).toDist y.1.2 (h ▸ z) else 0
  | _, _, _, _ => 0

private theorem coupling_comm (p q : PieceIdx) (y : R.PieceCarrier p) (z : R.PieceCarrier q) :
    R.coupling p q y z = R.coupling q p z y := by
  rcases p with n | ⟨n, m, k, ⟨⟩⟩ <;> rcases q with n' | ⟨n', m', k', ⟨⟩⟩ <;> rfl

private theorem coupling_nonneg (p q : PieceIdx) (y : R.PieceCarrier p) (z : R.PieceCarrier q) :
    0 ≤ R.coupling p q y z := by
  rcases p with n | ⟨n, m, k, ⟨⟩⟩ <;> rcases q with n' | ⟨n', m', k', ⟨⟩⟩
  all_goals dsimp [coupling]
  all_goals try exact le_rfl
  all_goals split_ifs with h
  all_goals try exact le_rfl
  · linarith [R.hmX_le n' z.1.1 (h ▸ y)]
  · linarith [R.hmX_le m' z.1.2 (h ▸ y)]
  · linarith [R.hmX_le n y.1.1 (h ▸ z)]
  · linarith [R.hmX_le n y.1.1 (h.1 ▸ z.1.1), R.hmX_le m y.1.2 (h.2.1 ▸ z.1.2)]
  · linarith [R.hmX_le m y.1.2 (h ▸ z)]
  · linarith [R.hmX_le n' z.1.1 (h.1 ▸ y.1.1), R.hmX_le m' z.1.2 (h.2.1 ▸ y.1.2)]

private theorem coupling_le_half (p q : PieceIdx) (y : R.PieceCarrier p) (z : R.PieceCarrier q) :
    R.coupling p q y z ≤ 1 / 2 := by
  rcases p with n | ⟨n, m, k, ⟨⟩⟩ <;> rcases q with n' | ⟨n', m', k', ⟨⟩⟩
  all_goals dsimp [coupling]
  all_goals try exact (by norm_num : (0 : ℝ) ≤ 1 / 2)
  all_goals split_ifs with h
  all_goals try exact (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · linarith [@dist_nonneg _ (R.mX n').toPseudoMetricSpace z.1.1 (h ▸ y)]
  · linarith [@dist_nonneg _ (R.mX m').toPseudoMetricSpace z.1.2 (h ▸ y)]
  · linarith [@dist_nonneg _ (R.mX n).toPseudoMetricSpace y.1.1 (h ▸ z)]
  · linarith [@dist_nonneg _ (R.mX n).toPseudoMetricSpace y.1.1 (h.1 ▸ z.1.1),
      @dist_nonneg _ (R.mX m).toPseudoMetricSpace y.1.2 (h.2.1 ▸ z.1.2)]
  · linarith [@dist_nonneg _ (R.mX m).toPseudoMetricSpace y.1.2 (h ▸ z)]
  · linarith [@dist_nonneg _ (R.mX n').toPseudoMetricSpace z.1.1 (h.1 ▸ y.1.1),
      @dist_nonneg _ (R.mX m').toPseudoMetricSpace z.1.2 (h.2.1 ▸ y.1.2)]

private theorem coupling_sub_le (p q : PieceIdx) (y y' : R.PieceCarrier p) (z : R.PieceCarrier q) :
    R.coupling p q y' z - R.coupling p q y z ≤ R.pieceDist p y y' := by
  rcases p with n | ⟨n, m, k, ⟨⟩⟩ <;> rcases q with n' | ⟨n', m', k', ⟨⟩⟩
  all_goals dsimp [coupling, pieceDist]
  all_goals try split_ifs with h
  all_goals try (rw [sub_self]; exact @dist_nonneg _ (R.mX _).toPseudoMetricSpace _ _)
  all_goals try
    (rw [sub_self]
     exact add_nonneg (@dist_nonneg _ (R.mX _).toPseudoMetricSpace _ _)
       (@dist_nonneg _ (R.mX _).toPseudoMetricSpace _ _))
  · rcases h with rfl
    dsimp only
    linarith [@dist_triangle _ (R.mX _).toPseudoMetricSpace z.1.1 y' y,
      @dist_comm _ (R.mX _).toPseudoMetricSpace y' y]
  · rcases h with rfl
    dsimp only
    linarith [@dist_triangle _ (R.mX _).toPseudoMetricSpace z.1.2 y' y,
      @dist_comm _ (R.mX _).toPseudoMetricSpace y' y]
  · rcases h with rfl
    linarith [@dist_triangle _ (R.mX _).toPseudoMetricSpace y.1.1 y'.1.1 z,
      @dist_nonneg _ (R.mX _).toPseudoMetricSpace y.1.2 y'.1.2]
  · rcases h with ⟨rfl, rfl, rfl⟩
    linarith [@dist_triangle _ (R.mX _).toPseudoMetricSpace y.1.1 y'.1.1 z.1.1,
      @dist_triangle _ (R.mX _).toPseudoMetricSpace y.1.2 y'.1.2 z.1.2]
  · rcases h with rfl
    linarith [@dist_triangle _ (R.mX _).toPseudoMetricSpace y.1.2 y'.1.2 z,
      @dist_nonneg _ (R.mX _).toPseudoMetricSpace y.1.1 y'.1.1]
  · rcases h with ⟨rfl, rfl, rfl⟩
    linarith [@dist_triangle_right _ (R.mX _).toPseudoMetricSpace z.1.1 y.1.1 y'.1.1,
      @dist_triangle_right _ (R.mX _).toPseudoMetricSpace z.1.2 y.1.2 y'.1.2,
      @dist_comm _ (R.mX _).toPseudoMetricSpace y.1.1 y'.1.1,
      @dist_comm _ (R.mX _).toPseudoMetricSpace y.1.2 y'.1.2]

/-- Underlying carrier of the rigidified metric space $M_0 = \mathbb{N} \sqcup \bigsqcup_p Y_p$. -/
private abbrev Space : Type _ := ℕ ⊕ (Σ p : PieceIdx, R.PieceCarrier p)

/-- Level index in `ℕ` of a point in `R.Space`. -/
private noncomputable def level : R.Space → ℕ
  | Sum.inl i => i
  | Sum.inr ⟨p, _⟩ => pieceToNat p

/-- Explicit metric on `R.Space`. -/
private noncomputable def spaceDist : R.Space → R.Space → ℝ
  | Sum.inl i, Sum.inl j => 10 * |(i : ℝ) - (j : ℝ)|
  | Sum.inl i, Sum.inr ⟨p, _⟩ => 10 * |(i : ℝ) - (pieceToNat p : ℝ)| + 1
  | Sum.inr ⟨p, _⟩, Sum.inl j => 10 * |(pieceToNat p : ℝ) - (j : ℝ)| + 1
  | Sum.inr ⟨p, y⟩, Sum.inr ⟨q, z⟩ =>
      if h : p = q then R.pieceDist p y (h ▸ z)
      else 10 * |(pieceToNat p : ℝ) - (pieceToNat q : ℝ)| + 2 - R.coupling p q y z

private theorem spaceDist_self (u : R.Space) : R.spaceDist u u = 0 := by
  rcases u with i | ⟨p, y⟩
  · simp [spaceDist]
  · simp [spaceDist, R.pieceDist_self]

private theorem spaceDist_comm (u v : R.Space) : R.spaceDist u v = R.spaceDist v u := by
  rcases u with i | ⟨p, y⟩ <;> rcases v with j | ⟨q, z⟩
  · simp [spaceDist, abs_sub_comm]
  · simp [spaceDist, abs_sub_comm]
  · simp [spaceDist, abs_sub_comm]
  · dsimp [spaceDist]
    by_cases h : p = q
    · subst h
      simp [R.pieceDist_comm]
    · have h' : q ≠ p := Ne.symm h
      simp [dite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
        dite_eq_right_iff.mpr (fun heq ↦ absurd heq h'), abs_sub_comm, R.coupling_comm]

private theorem spaceDist_triangle (u v w : R.Space) :
    R.spaceDist u w ≤ R.spaceDist u v + R.spaceDist v w := by
  have habs : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c ↦ by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le (a - b) (b - c)
  have hstep : ∀ m n : ℕ, m ≠ n → (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := fun m n hmn ↦ by
    have hne : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
    have h1 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast h1
  rcases u with i | ⟨p, y⟩ <;> rcases v with j | ⟨q, z⟩ <;> rcases w with k | ⟨r, t⟩
  · dsimp [spaceDist]; linarith [habs i j k]
  · dsimp [spaceDist]; linarith [habs i j (pieceToNat r)]
  · dsimp [spaceDist]; linarith [habs i (pieceToNat q) k]
  · dsimp [spaceDist]
    by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceDIte]
      linarith [R.pieceDist_nonneg q z t]
    · simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hqr)]
      linarith [habs i (pieceToNat q) (pieceToNat r), R.coupling_le_half q r z t]
  · dsimp [spaceDist]; linarith [habs (pieceToNat p) j k]
  · dsimp [spaceDist]
    by_cases hpr : p = r
    · subst hpr
      simp only [↓reduceDIte]
      linarith [R.pieceDist_le p y t, abs_nonneg ((pieceToNat p : ℝ) - j),
        abs_nonneg ((j : ℝ) - pieceToNat p)]
    · simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hpr)]
      linarith [habs (pieceToNat p) j (pieceToNat r), R.coupling_nonneg p r y t]
  · dsimp [spaceDist]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceDIte]
      linarith [R.pieceDist_nonneg p y z]
    · simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
      linarith [habs (pieceToNat p) (pieceToNat q) k, R.coupling_le_half p q y z]
  · dsimp [spaceDist]
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : p = r
      · subst hpr
        simp only [↓reduceDIte]
        exact R.pieceDist_triangle p y z t
      · simp only [↓reduceDIte, dite_eq_right_iff.mpr (fun h ↦ absurd h hpr)]
        linarith [R.coupling_sub_le p r y z t]
    · by_cases hqr : q = r
      · subst hqr
        simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hpq), ↓reduceDIte]
        have hlip := R.coupling_sub_le q p t z y
        rw [R.coupling_comm q p t y, R.coupling_comm q p z y, R.pieceDist_comm q t z] at hlip
        linarith
      · by_cases hpr : p = r
        · subst hpr
          simp only [↓reduceDIte, dite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
            dite_eq_right_iff.mpr (fun h ↦ absurd h hqr)]
          have hne : pieceToNat p ≠ pieceToNat q := fun h ↦ hpq (pieceToNat.injective h)
          have h1 := hstep (pieceToNat p) (pieceToNat q) hne
          have h2 : |(pieceToNat q : ℝ) - (pieceToNat p : ℝ)| =
              |(pieceToNat p : ℝ) - (pieceToNat q : ℝ)| := abs_sub_comm _ _
          linarith [R.pieceDist_le p y t, R.coupling_le_half p q y z, R.coupling_le_half q p z t]
        · simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
            dite_eq_right_iff.mpr (fun h ↦ absurd h hqr),
            dite_eq_right_iff.mpr (fun h ↦ absurd h hpr)]
          linarith [habs (pieceToNat p) (pieceToNat q) (pieceToNat r),
            R.coupling_nonneg p r y t, R.coupling_le_half p q y z, R.coupling_le_half q r z t]

private theorem eq_of_spaceDist_eq_zero (u v : R.Space) (h : R.spaceDist u v = 0) : u = v := by
  have hstep : ∀ m n : ℕ, m ≠ n → (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := fun m n hmn ↦ by
    have hne : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  rcases u with i | ⟨p, y⟩ <;> rcases v with j | ⟨q, z⟩
  · dsimp [spaceDist] at h
    have habs0 : |(i : ℝ) - (j : ℝ)| = 0 := by linarith
    have hij : (i : ℝ) = (j : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp habs0)
    exact congrArg Sum.inl (Nat.cast_injective hij)
  · dsimp [spaceDist] at h
    linarith [abs_nonneg ((i : ℝ) - (pieceToNat q : ℝ))]
  · dsimp [spaceDist] at h
    linarith [abs_nonneg ((pieceToNat p : ℝ) - (j : ℝ))]
  · dsimp [spaceDist] at h
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceDIte] at h
      exact congrArg (fun a ↦ Sum.inr (⟨p, a⟩ : Σ p : PieceIdx, R.PieceCarrier p))
        (R.eq_of_pieceDist_eq_zero p y z h)
    · simp only [dite_eq_right_iff.mpr (fun heq ↦ absurd heq hpq)] at h
      have hne : pieceToNat p ≠ pieceToNat q := fun heq ↦ hpq (pieceToNat.injective heq)
      linarith [hstep (pieceToNat p) (pieceToNat q) hne, R.coupling_le_half p q y z]

/-- The `MetricSpace` instance on `R.Space`. -/
@[instance_reducible]
private noncomputable def spaceMetricSpace : MetricSpace R.Space where
  dist := R.spaceDist
  dist_self := R.spaceDist_self
  dist_comm := R.spaceDist_comm
  dist_triangle := R.spaceDist_triangle
  eq_of_dist_eq_zero := R.eq_of_spaceDist_eq_zero _ _

private theorem spaceMetricSpace_locallyCompact :
    @LocallyCompactSpace R.Space R.spaceMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have _ : WeaklyLocallyCompactSpace R.Space := ⟨fun x ↦ by
    rcases x with i | ⟨p, y⟩
    · refine ⟨{Sum.inl i}, isCompact_singleton, ?_⟩
      have hball : Metric.ball (Sum.inl i : R.Space) (1 / 2) = {Sum.inl i} := by
        ext u
        simp only [Metric.mem_ball, mem_singleton_iff]
        constructor
        · intro hu
          rcases u with j | ⟨q, z⟩
          · by_contra hij
            have hne : j ≠ i := fun h ↦ hij (congrArg Sum.inl h)
            have h1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
              exact_mod_cast Int.one_le_abs
                (sub_ne_zero.mpr (by exact_mod_cast hne : (j : ℤ) ≠ i))
            have hd : 10 * |(j : ℝ) - (i : ℝ)| < 1 / 2 := hu
            linarith
          · have hd : 10 * |(pieceToNat q : ℝ) - (i : ℝ)| + 1 < 1 / 2 := hu
            linarith [abs_nonneg ((pieceToNat q : ℝ) - (i : ℝ))]
        · rintro rfl; simp
      rw [← hball]
      exact Metric.ball_mem_nhds _ (by norm_num)
    · let _ : MetricSpace (R.PieceCarrier p) := R.pieceMetricSpace p
      have _ : LocallyCompactSpace (R.PieceCarrier p) := R.pieceMetricSpace_locallyCompact p
      obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds y
      obtain ⟨δ, hδ, hδK⟩ := (@Metric.mem_nhds_iff (R.PieceCarrier p)
        (R.pieceMetricSpace p).toPseudoMetricSpace y K).mp hK_nhds
      let ε := min (δ / 2) (1 / 2)
      have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
      let ι : R.PieceCarrier p → R.Space := fun z ↦ Sum.inr ⟨p, z⟩
      have hι_iso : Isometry ι := Isometry.of_dist_eq fun a b ↦ by
        change R.spaceDist (Sum.inr ⟨p, a⟩) (Sum.inr ⟨p, b⟩) = R.pieceDist p a b
        simp [spaceDist]
      have hball_sub : Metric.ball (Sum.inr ⟨p, y⟩ : R.Space) ε ⊆ ι '' K := by
        intro u hu
        rcases u with j | ⟨q, z⟩
        · have hd : 10 * |(j : ℝ) - (pieceToNat p : ℝ)| + 1 < ε := hu
          linarith [min_le_right (δ / 2) (1 / 2 : ℝ), abs_nonneg ((j : ℝ) - (pieceToNat p : ℝ))]
        · by_cases hqp : q = p
          · subst hqp
            change R.spaceDist (Sum.inr ⟨q, z⟩) (Sum.inr ⟨q, y⟩) < ε at hu
            have hd : R.pieceDist q z y < ε := by
              simpa [spaceDist] using hu
            refine ⟨z, hδK ?_, rfl⟩
            exact lt_trans hd (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
          · have hne : pieceToNat q ≠ pieceToNat p := fun h ↦ hqp (pieceToNat.injective h)
            have h1 : (1 : ℝ) ≤ |(pieceToNat q : ℝ) - (pieceToNat p : ℝ)| := by
              exact_mod_cast Int.one_le_abs
                (sub_ne_zero.mpr (by exact_mod_cast hne : (pieceToNat q : ℤ) ≠ pieceToNat p))
            change R.spaceDist (Sum.inr ⟨q, z⟩) (Sum.inr ⟨p, y⟩) < ε at hu
            have hd : 10 * |(pieceToNat q : ℝ) - (pieceToNat p : ℝ)| + 2 - R.coupling q p z y <
                ε := by
              simpa [spaceDist, dite_eq_right_iff.mpr (fun h ↦ absurd h hqp)] using hu
            linarith [min_le_right (δ / 2) (1 / 2 : ℝ), R.coupling_le_half q p z y]
      exact ⟨ι '' K, hK_comp.image hι_iso.continuous,
        Filter.mem_of_superset (Metric.ball_mem_nhds _ hε) hball_sub⟩⟩
  infer_instance

private theorem spaceMetricSpace_separable :
    @SeparableSpace R.Space R.spaceMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have hpiece : ∀ p : PieceIdx, ∃ s : Set (R.PieceCarrier p), s.Countable ∧
      @Dense _ (R.pieceMetricSpace p).toUniformSpace.toTopologicalSpace s := fun p ↦
    @TopologicalSpace.exists_countable_dense _
      (R.pieceMetricSpace p).toUniformSpace.toTopologicalSpace (R.pieceMetricSpace_separable p)
  let S : Set R.Space :=
    range Sum.inl ∪ ⋃ p : PieceIdx, (fun z ↦ Sum.inr ⟨p, z⟩) '' (hpiece p).choose
  refine ⟨⟨S, ?_, ?_⟩⟩
  · refine (countable_range Sum.inl).union (countable_iUnion fun p ↦ ?_)
    exact (hpiece p).choose_spec.1.image _
  · rw [Metric.dense_iff]
    intro u r hr
    rcases u with i | ⟨p, y⟩
    · exact ⟨Sum.inl i, Metric.mem_ball_self hr, Or.inl ⟨i, rfl⟩⟩
    · let _ : MetricSpace (R.PieceCarrier p) := R.pieceMetricSpace p
      obtain ⟨z, hzB, hzS⟩ := Metric.dense_iff.mp (hpiece p).choose_spec.2 y r hr
      refine ⟨Sum.inr ⟨p, z⟩, ?_, Or.inr (mem_iUnion.mpr ⟨p, z, hzS, rfl⟩)⟩
      change R.pieceDist p z y < r at hzB
      change R.spaceDist (Sum.inr ⟨p, z⟩) (Sum.inr ⟨p, y⟩) < r
      simpa [spaceDist] using hzB

/-! #### Left translation action of `G` on `R.Space` and characterization of `Iso(R.Space)` -/

/-- Left translation action of `g : G` on each piece `R.PieceCarrier p`. -/
private def actPiece (g : G) : ∀ p : PieceIdx, R.PieceCarrier p → R.PieceCarrier p
  | Sum.inl _, x => g • x
  | Sum.inr (n, m, k, _), y => ⟨(g • y.1.1, g • y.1.2), R.smul_mem_diagSet n m k g y.2⟩

private theorem actPiece_one (p : PieceIdx) (y : R.PieceCarrier p) :
    R.actPiece 1 p y = y := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact one_smul G y
  · ext <;> simp [actPiece]

private theorem actPiece_mul (g h : G) (p : PieceIdx) (y : R.PieceCarrier p) :
    R.actPiece (g * h) p y = R.actPiece g p (R.actPiece h p y) := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact mul_smul g h y
  · ext <;> simp [actPiece, mul_smul]

private theorem pieceDist_actPiece (g : G) (p : PieceIdx) (y z : R.PieceCarrier p) :
    R.pieceDist p (R.actPiece g p y) (R.actPiece g p z) = R.pieceDist p y z := by
  rcases p with n | ⟨n, m, k, b⟩
  · exact R.hmX_smul n g y z
  · dsimp [pieceDist, actPiece]
    rw [R.hmX_smul n g y.1.1 z.1.1, R.hmX_smul m g y.1.2 z.1.2]

private theorem coupling_actPiece (g : G) (p q : PieceIdx)
    (y : R.PieceCarrier p) (z : R.PieceCarrier q) :
    R.coupling p q (R.actPiece g p y) (R.actPiece g q z) = R.coupling p q y z := by
  rcases p with n | ⟨n, m, k, ⟨⟩⟩ <;> rcases q with n' | ⟨n', m', k', ⟨⟩⟩
  all_goals dsimp [coupling, actPiece]
  all_goals split_ifs with h
  all_goals try rfl
  · rcases h with rfl; rw [R.hmX_smul _ g z.1.1 y]
  · rcases h with rfl; rw [R.hmX_smul _ g z.1.2 y]
  · rcases h with rfl; rw [R.hmX_smul _ g y.1.1 z]
  · rcases h with ⟨rfl, rfl, rfl⟩; rw [R.hmX_smul _ g y.1.1 z.1.1, R.hmX_smul _ g y.1.2 z.1.2]
  · rcases h with rfl; rw [R.hmX_smul _ g y.1.2 z]
  · rcases h with ⟨rfl, rfl, rfl⟩; rw [R.hmX_smul _ g z.1.1 y.1.1, R.hmX_smul _ g z.1.2 y.1.2]

/-- Left translation action of `g : G` on `R.Space` fixing all anchor points. -/
private def actSpace (g : G) : R.Space → R.Space
  | Sum.inl i => Sum.inl i
  | Sum.inr ⟨p, y⟩ => Sum.inr ⟨p, R.actPiece g p y⟩

private noncomputable def toIso (g : G) :
    @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace :=
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  PaperLib.Metric.PointwiseIsometryGroup.ofIsometryEquiv
    { toFun := R.actSpace g
      invFun := R.actSpace g⁻¹
      left_inv := fun u ↦ by
        rcases u with i | ⟨p, y⟩
        · rfl
        · simp [actSpace, ← R.actPiece_mul, R.actPiece_one]
      right_inv := fun u ↦ by
        rcases u with i | ⟨p, y⟩
        · rfl
        · simp [actSpace, ← R.actPiece_mul, R.actPiece_one]
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
        rcases u with i | ⟨p, y⟩ <;> rcases v with j | ⟨q, z⟩
        · rfl
        · rfl
        · rfl
        · change R.spaceDist (Sum.inr ⟨p, R.actPiece g p y⟩)
              (Sum.inr ⟨q, R.actPiece g q z⟩) = R.spaceDist (Sum.inr ⟨p, y⟩) (Sum.inr ⟨q, z⟩)
          dsimp [spaceDist]
          by_cases h : p = q
          · subst h
            simp [R.pieceDist_actPiece]
          · simp [dite_eq_right_iff.mpr (fun heq ↦ absurd heq h), R.coupling_actPiece] }

private theorem toIso_apply (g : G) (u : R.Space) :
    @PaperLib.Metric.PointwiseIsometryGroup.toIsometryEquiv R.Space
      R.spaceMetricSpace.toPseudoMetricSpace (R.toIso g) u = R.actSpace g u := rfl

private theorem toIso_mul (g h : G) :
    R.toIso (g * h) = R.toIso g * R.toIso h := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  ext u
  rcases u with i | ⟨p, y⟩
  · rfl
  · change R.actSpace (g * h) (Sum.inr ⟨p, y⟩) = R.actSpace g (R.actSpace h (Sum.inr ⟨p, y⟩))
    simp [actSpace, R.actPiece_mul]

/-- Characterization of anchor points by existence of another point at distance `10`. -/
private theorem exists_dist_ten_iff (u : R.Space) :
    (∃ v : R.Space, R.spaceDist u v = 10) ↔ ∃ i : ℕ, u = Sum.inl i := by
  constructor
  · rintro ⟨v, huv⟩
    rcases u with i | ⟨p, y⟩
    · exact ⟨i, rfl⟩
    · exfalso
      rcases v with j | ⟨q, z⟩
      · dsimp [spaceDist] at huv
        have hnat : |(pieceToNat p : ℝ) - (j : ℝ)| = |(pieceToNat p : ℤ) - (j : ℤ)| := by
          push_cast; rfl
        rw [hnat] at huv
        have hint : 10 * |(pieceToNat p : ℤ) - (j : ℤ)| = 9 := by
          have : (10 * |(pieceToNat p : ℤ) - (j : ℤ)| : ℝ) = (9 : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · dsimp [spaceDist] at huv
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceDIte] at huv
          linarith [R.pieceDist_le p y z]
        · simp only [dite_eq_right_iff.mpr (fun heq ↦ absurd heq hpq)] at huv
          have hne : pieceToNat p ≠ pieceToNat q := fun h ↦ hpq (pieceToNat.injective h)
          have h1 : (1 : ℝ) ≤ |(pieceToNat p : ℝ) - (pieceToNat q : ℝ)| := by
            exact_mod_cast Int.one_le_abs
              (sub_ne_zero.mpr (by exact_mod_cast hne : (pieceToNat p : ℤ) ≠ pieceToNat q))
          linarith [R.coupling_le_half p q y z]
  · rintro ⟨i, rfl⟩
    refine ⟨Sum.inl (i + 1), ?_⟩
    dsimp [spaceDist]
    have : |(i : ℝ) - ((i + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    rw [this]; ring

/-- Every surjective isometry of `R.Space` fixes every anchor point `Sum.inl i`. -/
private theorem iso_fix_anchor
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace) :
    ∀ i : ℕ, φ (Sum.inl i) = Sum.inl i := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have hanchor : ∀ i : ℕ, ∃ j : ℕ, φ (Sum.inl i) = Sum.inl j := fun i ↦ by
    rw [← R.exists_dist_ten_iff]
    obtain ⟨v, hv⟩ := (R.exists_dist_ten_iff (Sum.inl i)).mpr ⟨i, rfl⟩
    have hd : R.spaceDist (φ (Sum.inl i)) (φ v) = R.spaceDist (Sum.inl i) v :=
      φ.dist_eq (Sum.inl i) v
    exact ⟨φ v, hd.trans hv⟩
  have hdist10 : ∀ i j : ℕ, R.spaceDist (Sum.inl i) (Sum.inl j) = 10 ↔
      j = i + 1 ∨ i = j + 1 := fun i j ↦ by
    dsimp [spaceDist]
    constructor
    · intro h
      have h1 : |(i : ℝ) - (j : ℝ)| = 1 := by linarith
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
      · right
        have : (i : ℤ) - (j : ℤ) = 1 := by exact_mod_cast hpos
        omega
      · left
        have : (i : ℤ) - (j : ℤ) = -1 := by exact_mod_cast hneg
        omega
    · rintro (rfl | rfl) <;> push_cast
      · rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one]; ring
      · rw [show ((j : ℝ) + 1) - (j : ℝ) = 1 by ring, abs_one]; ring
  have h0 : φ (Sum.inl 0) = Sum.inl 0 := by
    obtain ⟨j, hj⟩ := hanchor 0
    by_contra hj0
    have hjpos : 1 ≤ j := Nat.pos_of_ne_zero fun h ↦ hj0 (h ▸ hj)
    have hprev : R.spaceDist (φ (Sum.inl 0)) (Sum.inl (j - 1)) = 10 := by
      rw [hj, hdist10]; right; omega
    have hnext : R.spaceDist (φ (Sum.inl 0)) (Sum.inl (j + 1)) = 10 := by
      rw [hj, hdist10]; left; rfl
    have ha : R.spaceDist (Sum.inl 0) (φ⁻¹ (Sum.inl (j - 1))) = 10 := by
      have h1 : R.spaceDist (φ (Sum.inl 0)) (φ (φ⁻¹ (Sum.inl (j - 1)))) =
          R.spaceDist (Sum.inl 0) (φ⁻¹ (Sum.inl (j - 1))) :=
        φ.dist_eq (Sum.inl 0) (φ⁻¹ (Sum.inl (j - 1)))
      rw [φ.apply_inv_self] at h1
      exact h1.symm.trans hprev
    have hb : R.spaceDist (Sum.inl 0) (φ⁻¹ (Sum.inl (j + 1))) = 10 := by
      have h1 : R.spaceDist (φ (Sum.inl 0)) (φ (φ⁻¹ (Sum.inl (j + 1)))) =
          R.spaceDist (Sum.inl 0) (φ⁻¹ (Sum.inl (j + 1))) :=
        φ.dist_eq (Sum.inl 0) (φ⁻¹ (Sum.inl (j + 1)))
      rw [φ.apply_inv_self] at h1
      exact h1.symm.trans hnext
    obtain ⟨a, ha_eq⟩ := (R.exists_dist_ten_iff (φ⁻¹ (Sum.inl (j - 1)))).mp
      ⟨Sum.inl 0, (R.spaceDist_comm _ _).trans ha⟩
    obtain ⟨b, hb_eq⟩ := (R.exists_dist_ten_iff (φ⁻¹ (Sum.inl (j + 1)))).mp
      ⟨Sum.inl 0, (R.spaceDist_comm _ _).trans hb⟩
    rw [ha_eq, hdist10] at ha
    rw [hb_eq, hdist10] at hb
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have heq : φ⁻¹ (Sum.inl (j - 1)) = φ⁻¹ (Sum.inl (j + 1)) := by rw [ha_eq, hb_eq, ha1, hb1]
    have hjj : (Sum.inl (j - 1) : R.Space) = Sum.inl (j + 1) := by
      have := congrArg φ heq
      simp at this
    injection hjj with hnum
    omega
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    obtain ⟨j, hj⟩ := hanchor (i + 1)
    have h10 : R.spaceDist (Sum.inl i) (Sum.inl j) = 10 := by
      rw [← ih, ← hj]
      have hd : R.spaceDist (φ (Sum.inl i)) (φ (Sum.inl (i + 1))) =
          R.spaceDist (Sum.inl i) (Sum.inl (i + 1)) := φ.dist_eq (Sum.inl i) (Sum.inl (i + 1))
      exact hd.trans ((hdist10 i (i + 1)).mpr (Or.inl rfl))
    rcases (hdist10 i j).mp h10 with rfl | hi
    · exact hj
    · exfalso
      have h0d : R.spaceDist (φ (Sum.inl 0)) (φ (Sum.inl (i + 1))) =
          R.spaceDist (Sum.inl 0) (Sum.inl (i + 1)) := φ.dist_eq (Sum.inl 0) (Sum.inl (i + 1))
      rw [h0, hj] at h0d
      dsimp [spaceDist] at h0d
      push_cast at h0d
      have h1 : |(0 : ℝ) - (j : ℝ)| = j := by
        rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have h2 : |(0 : ℝ) - ((i : ℝ) + 1)| = (i : ℝ) + 1 := by
        rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      rw [h1, h2] at h0d
      have h3 : (j : ℝ) = ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h4 : j = i + 1 := Nat.cast_injective h3
      omega

/-- Every surjective isometry of `R.Space` stabilizes each piece `R.PieceCarrier p`. -/
private theorem iso_piece_mem
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace)
    (p : PieceIdx) (y : R.PieceCarrier p) :
    ∃ z : R.PieceCarrier p, φ (Sum.inr ⟨p, y⟩) = Sum.inr ⟨p, z⟩ := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have hd : R.spaceDist (Sum.inl (pieceToNat p)) (φ (Sum.inr ⟨p, y⟩)) = 1 := by
    rw [← R.iso_fix_anchor φ (pieceToNat p)]
    have h1 : R.spaceDist (φ (Sum.inl (pieceToNat p))) (φ (Sum.inr ⟨p, y⟩)) =
        R.spaceDist (Sum.inl (pieceToNat p)) (Sum.inr ⟨p, y⟩) :=
      φ.dist_eq (Sum.inl (pieceToNat p)) (Sum.inr ⟨p, y⟩)
    rw [h1]
    simp [spaceDist]
  rcases hφ : φ (Sum.inr ⟨p, y⟩) with j | ⟨q, z⟩
  · rw [hφ] at hd
    dsimp [spaceDist] at hd
    have hnat : |(pieceToNat p : ℝ) - (j : ℝ)| = |(pieceToNat p : ℤ) - (j : ℤ)| := by
      push_cast; rfl
    rw [hnat] at hd
    have hint : (10 * |(pieceToNat p : ℤ) - (j : ℤ)| : ℝ) = 1 := by push_cast; linarith
    have hint' : 10 * |(pieceToNat p : ℤ) - (j : ℤ)| = 1 := by exact_mod_cast hint
    omega
  · rw [hφ] at hd
    dsimp [spaceDist] at hd
    have h0 : |(pieceToNat p : ℝ) - (pieceToNat q : ℝ)| = 0 := by linarith
    have heq : (pieceToNat p : ℝ) = (pieceToNat q : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hpq : p = q := pieceToNat.injective (Nat.cast_injective heq)
    subst hpq
    exact ⟨z, rfl⟩

/-- Induced action of an isometry `φ` of `R.Space` on a single piece `p`. -/
private noncomputable def isoOnPiece
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace)
    (p : PieceIdx) (y : R.PieceCarrier p) : R.PieceCarrier p :=
  (R.iso_piece_mem φ p y).choose

private theorem isoOnPiece_spec
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace)
    (p : PieceIdx) (y : R.PieceCarrier p) :
    φ (Sum.inr ⟨p, y⟩) = Sum.inr ⟨p, R.isoOnPiece φ p y⟩ :=
  (R.iso_piece_mem φ p y).choose_spec

private theorem isoOnPiece_surjective
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace)
    (p : PieceIdx) : Surjective (R.isoOnPiece φ p) := fun z ↦ by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  refine ⟨R.isoOnPiece φ⁻¹ p z, ?_⟩
  have h1 : φ (Sum.inr ⟨p, R.isoOnPiece φ⁻¹ p z⟩) = Sum.inr ⟨p, z⟩ := by
    rw [← R.isoOnPiece_spec φ⁻¹ p z]
    exact φ.apply_inv_self _
  rw [R.isoOnPiece_spec φ p _] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2

private theorem isoOnPiece_preserves_coupling
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace)
    {p q : PieceIdx} (hpq : p ≠ q) (y : R.PieceCarrier p) (z : R.PieceCarrier q) :
    R.coupling p q (R.isoOnPiece φ p y) (R.isoOnPiece φ q z) = R.coupling p q y z := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have hd := φ.dist_eq (Sum.inr ⟨p, y⟩) (Sum.inr ⟨q, z⟩)
  rw [R.isoOnPiece_spec, R.isoOnPiece_spec] at hd
  change R.spaceDist (Sum.inr ⟨p, R.isoOnPiece φ p y⟩) (Sum.inr ⟨q, R.isoOnPiece φ q z⟩) =
    R.spaceDist (Sum.inr ⟨p, y⟩) (Sum.inr ⟨q, z⟩) at hd
  simp only [spaceDist, dite_eq_right_iff.mpr (fun h ↦ absurd h hpq)] at hd
  linarith

/-- Every isometry `φ` of `R.Space` preserves each closed diagonal orbit closure `R.diagSet n m k`
under its induced action on `X n` and `X m`. -/
private theorem isoOnPiece_mem_diagSet
    (φ : @PaperLib.Metric.PointwiseIsometryGroup R.Space R.spaceMetricSpace.toPseudoMetricSpace)
    (n m k : ℕ) {p : (G ⧸ R.H n) × (G ⧸ R.H m)} (hp : p ∈ R.diagSet n m k) :
    (R.isoOnPiece φ (Sum.inl n) p.1, R.isoOnPiece φ (Sum.inl m) p.2) ∈ R.diagSet n m k := by
  let pL : PieceIdx := Sum.inr (n, m, k, false)
  let pR : PieceIdx := Sum.inr (n, m, k, true)
  let yL : R.PieceCarrier pL := ⟨p, hp⟩
  let yR : R.PieceCarrier pR := ⟨p, hp⟩
  have hLR : R.coupling pL pR (R.isoOnPiece φ pL yL) (R.isoOnPiece φ pR yR) =
      R.coupling pL pR yL yR :=
    R.isoOnPiece_preserves_coupling φ (p := pL) (q := pR) (by simp [pL, pR]) yL yR
  have hL1 : R.coupling pL (Sum.inl n) (R.isoOnPiece φ pL yL) (R.isoOnPiece φ (Sum.inl n) p.1) =
      R.coupling pL (Sum.inl n) yL p.1 :=
    R.isoOnPiece_preserves_coupling φ (p := pL) (q := Sum.inl n) (by simp [pL]) yL p.1
  have hR2 : R.coupling pR (Sum.inl m) (R.isoOnPiece φ pR yR) (R.isoOnPiece φ (Sum.inl m) p.2) =
      R.coupling pR (Sum.inl m) yR p.2 :=
    R.isoOnPiece_preserves_coupling φ (p := pR) (q := Sum.inl m) (by simp [pR]) yR p.2
  dsimp [coupling, pL, pR, yL, yR] at hLR hL1 hR2
  simp only [and_self, ↓reduceIte,
    @dist_self _ (R.mX n).toPseudoMetricSpace,
    @dist_self _ (R.mX m).toPseudoMetricSpace, add_zero, sub_zero] at hLR hL1 hR2
  have h1nn := @dist_nonneg _ (R.mX n).toPseudoMetricSpace
    (R.isoOnPiece φ pL yL).1.1 (R.isoOnPiece φ pR yR).1.1
  have h2nn := @dist_nonneg _ (R.mX m).toPseudoMetricSpace
    (R.isoOnPiece φ pL yL).1.2 (R.isoOnPiece φ pR yR).1.2
  have heqLR2 : (R.isoOnPiece φ pL yL).1.2 = (R.isoOnPiece φ pR yR).1.2 :=
    @eq_of_dist_eq_zero _ (R.mX m) _ _ (by linarith)
  have heq1 : (R.isoOnPiece φ pL yL).1.1 = R.isoOnPiece φ (Sum.inl n) p.1 :=
    @eq_of_dist_eq_zero _ (R.mX n) _ _ (by linarith)
  have heq2 : (R.isoOnPiece φ pR yR).1.2 = R.isoOnPiece φ (Sum.inl m) p.2 :=
    @eq_of_dist_eq_zero _ (R.mX m) _ _ (by linarith)
  rw [← heq1, ← heq2, ← heqLR2]
  exact (R.isoOnPiece φ pL yL).2

/-- Surjectivity of `R.toIso : G → PointwiseIsometryGroup R.Space` via Raïkov completeness of
`G`. -/
private theorem toIso_surjective :
    Surjective R.toIso := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have _ : _root_.TopologicalGroup.IsRaikovComplete G :=
    PaperLib.TopologicalGroup.isRaikovComplete_of_polishSpace G
  intro φ
  have hex : ∀ n : ℕ, ∃ g : G,
      R.isoOnPiece φ (Sum.inl n) ((1 : G) : G ⧸ R.H n) = (g : G ⧸ R.H n) :=
    fun n ↦ (QuotientGroup.mk_surjective _).imp fun _ h ↦ h.symm
  let gseq : ℕ → G := fun n ↦ (hex n).choose
  have hgseq : ∀ n : ℕ, R.isoOnPiece φ (Sum.inl n) ((1 : G) : G ⧸ R.H n) =
      (gseq n : G ⧸ R.H n) := fun n ↦ (hex n).choose_spec
  -- Helper: picking a dense witness from `R.diagSet n m k`
  have hdiag_witness : ∀ (n m k : ℕ) (V₁ V₂ : Set G),
      IsOpen V₁ → IsOpen V₂ →
      (gseq n : G ⧸ R.H n) ∈ (QuotientGroup.mk : G → G ⧸ R.H n) '' V₁ →
      R.isoOnPiece φ (Sum.inl m) ((R.D k : G) : G ⧸ R.H m) ∈
        (QuotientGroup.mk : G → G ⧸ R.H m) '' V₂ →
      ∃ x : G, ∃ v₁ ∈ V₁, ∃ h₁ ∈ R.H n, ∃ v₂ ∈ V₂, ∃ h₂ ∈ R.H m,
        x = v₁ * h₁ ∧ x * R.D k = v₂ * h₂ := fun n m k V₁ V₂ hV₁ hV₂ hm1 hm2 ↦ by
    have hmem : ((gseq n : G ⧸ R.H n), R.isoOnPiece φ (Sum.inl m) ((R.D k : G) : G ⧸ R.H m)) ∈
        R.diagSet n m k := by
      rw [← hgseq n]
      have h1 : (((1 : G) : G ⧸ R.H n), ((R.D k : G) : G ⧸ R.H m)) ∈ R.diagSet n m k := by
        simpa using R.mk_mem_diagSet n m k 1
      exact R.isoOnPiece_mem_diagSet φ n m k h1
    have hO1 : IsOpen ((QuotientGroup.mk : G → G ⧸ R.H n) '' V₁) :=
      QuotientGroup.isOpenMap_coe (N := R.H n) V₁ hV₁
    have hO2 : IsOpen ((QuotientGroup.mk : G → G ⧸ R.H m) '' V₂) :=
      QuotientGroup.isOpenMap_coe (N := R.H m) V₂ hV₂
    obtain ⟨_, ⟨⟨v₁, hv₁, hq1⟩, ⟨v₂, hv₂, hq2⟩⟩, ⟨x, rfl⟩⟩ :=
      mem_closure_iff.mp hmem _ (hO1.prod hO2) ⟨hm1, hm2⟩
    have hh1 : v₁⁻¹ * x ∈ R.H n := QuotientGroup.eq.mp hq1
    have hh2 : v₂⁻¹ * (x * R.D k) ∈ R.H m := QuotientGroup.eq.mp hq2
    exact ⟨x, v₁, hv₁, v₁⁻¹ * x, hh1, v₂, hv₂, v₂⁻¹ * (x * R.D k), hh2,
      by group, by group⟩
  -- Auxiliary: shrinking open symmetric neighborhoods for 4-fold and 8-fold products
  have hsymm_pow4 : ∀ W ∈ 𝓝 (1 : G), ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (∀ a ∈ V, a⁻¹ ∈ V) ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a * b * c * d ∈ W := fun W hW ↦ by
    obtain ⟨V₁, hV₁, hV₁_mul⟩ := exists_nhds_one_split4 hW
    obtain ⟨V₂, hV₂V₁, hV₂o, h1V₂⟩ := mem_nhds_iff.mp hV₁
    let V := V₂ ∩ Inv.inv ⁻¹' V₂
    refine ⟨V, hV₂o.inter (hV₂o.preimage continuous_inv), ⟨h1V₂, by simpa using h1V₂⟩,
      fun a ha ↦ ⟨ha.2, by simpa using ha.1⟩, fun a ha b hb c hc d hd ↦ ?_⟩
    simpa [mul_assoc] using hV₁_mul (hV₂V₁ ha.1) (hV₂V₁ hb.1) (hV₂V₁ hc.1) (hV₂V₁ hd.1)
  have hsymm_pow8 : ∀ W ∈ 𝓝 (1 : G), ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (∀ a ∈ V, a⁻¹ ∈ V) ∧
      ∀ a₁ ∈ V, ∀ a₂ ∈ V, ∀ a₃ ∈ V, ∀ a₄ ∈ V, ∀ a₅ ∈ V, ∀ a₆ ∈ V, ∀ a₇ ∈ V, ∀ a₈ ∈ V,
        a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ ∈ W := fun W hW ↦ by
    obtain ⟨V₀, hV₀o, h1V₀, _, hV₀4⟩ := hsymm_pow4 W hW
    obtain ⟨V, hVo, h1V, hVinv, hV4⟩ := hsymm_pow4 V₀ (hV₀o.mem_nhds h1V₀)
    refine ⟨V, hVo, h1V, hVinv, fun a₁ h₁ a₂ h₂ a₃ h₃ a₄ h₄ a₅ h₅ a₆ h₆ a₇ h₇ a₈ h₈ ↦ ?_⟩
    have hp1 : a₁ * a₂ * a₃ * a₄ ∈ V₀ := hV4 a₁ h₁ a₂ h₂ a₃ h₃ a₄ h₄
    have hp2 : a₅ * a₆ * a₇ * a₈ ∈ V₀ := hV4 a₅ h₅ a₆ h₆ a₇ h₇ a₈ h₈
    have hres := hV₀4 (a₁ * a₂ * a₃ * a₄) hp1 (a₅ * a₆ * a₇ * a₈) hp2 1 h1V₀ 1 h1V₀
    simpa [mul_assoc] using hres
  -- Show `gseq` is two-sided Cauchy
  let uG : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  have hCauchy : @CauchySeq G ℕ uG _ gseq := by
    rw [@cauchySeq_iff G uG gseq]
    intro s hs
    obtain ⟨W, hW, hWs⟩ := (IsTopologicalGroup.mem_uniformity_twoSided_iff (G := G)).mp hs
    -- Left Cauchy index `N_L`
    obtain ⟨VL, hVLo, h1VL, hVL_inv, hVL4⟩ := hsymm_pow4 W hW
    obtain ⟨NL, hNL⟩ := R.hU_basis.mem_iff.mp (hVLo.mem_nhds h1VL)
    -- Right Cauchy index `N_R`
    obtain ⟨VR, hVRo, h1VR, hVR_inv, hVR8⟩ := hsymm_pow8 W hW
    obtain ⟨m, hmVR⟩ := R.hU_basis.mem_iff.mp (hVRo.mem_nhds h1VR)
    have hHm_sub : (R.H m : Set G) ⊆ VR := (R.hH_sub m).trans hmVR
    -- Pick `k` with `φ(D k H_m) ∈ q_m(VR)` using surjectivity of `φ` on `X_m` and density of `D`
    obtain ⟨x₀, hx₀⟩ := R.isoOnPiece_surjective φ (Sum.inl m) ((1 : G) : G ⧸ R.H m)
    have hO_VR : IsOpen ((QuotientGroup.mk : G → G ⧸ R.H m) '' VR) :=
      QuotientGroup.isOpenMap_coe (N := R.H m) VR hVRo
    have hφm_cont : @Continuous (G ⧸ R.H m) (G ⧸ R.H m)
        (inferInstance : TopologicalSpace (G ⧸ R.H m))
        (inferInstance : TopologicalSpace (G ⧸ R.H m)) (R.isoOnPiece φ (Sum.inl m)) := by
      have hc : @Continuous (G ⧸ R.H m) (G ⧸ R.H m)
          (R.mX m).toUniformSpace.toTopologicalSpace
          (R.mX m).toUniformSpace.toTopologicalSpace (R.isoOnPiece φ (Sum.inl m)) := by
        let _ : MetricSpace (G ⧸ R.H m) := R.mX m
        exact (Isometry.of_dist_eq fun a b ↦ by
          have hd : R.spaceDist (φ (Sum.inr ⟨Sum.inl m, a⟩)) (φ (Sum.inr ⟨Sum.inl m, b⟩)) =
              R.spaceDist (Sum.inr ⟨Sum.inl m, a⟩) (Sum.inr ⟨Sum.inl m, b⟩) :=
            φ.dist_eq (Sum.inr ⟨Sum.inl m, a⟩) (Sum.inr ⟨Sum.inl m, b⟩)
          rw [R.isoOnPiece_spec, R.isoOnPiece_spec] at hd
          simpa [spaceDist, pieceDist] using hd).continuous
      rwa [R.hmX_top m] at hc
    have hpre_open : IsOpen ((R.isoOnPiece φ (Sum.inl m) ∘ QuotientGroup.mk) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ R.H m) '' VR)) :=
      hO_VR.preimage (hφm_cont.comp QuotientGroup.continuous_mk)
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective x₀
    have hg₀_mem : g₀ ∈ (R.isoOnPiece φ (Sum.inl m) ∘ QuotientGroup.mk) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ R.H m) '' VR) := by
      change R.isoOnPiece φ (Sum.inl m) (g₀ : G ⧸ R.H m) ∈
        (QuotientGroup.mk : G → G ⧸ R.H m) '' VR
      rw [hg₀, hx₀]
      exact ⟨1, h1VR, rfl⟩
    obtain ⟨_, hk_mem, ⟨k, rfl⟩⟩ := R.hD_dense.inter_open_nonempty _ hpre_open ⟨g₀, hg₀_mem⟩
    -- Choose `NR` so `H n ⊆ D k * VR * (D k)⁻¹` for `n ≥ NR`
    have hconj_nhds : (fun x : G ↦ (R.D k)⁻¹ * x * R.D k) ⁻¹' VR ∈ 𝓝 (1 : G) :=
      (hVRo.preimage ((continuous_const_mul (R.D k)⁻¹).mul continuous_const)).mem_nhds
        (by simpa using h1VR)
    obtain ⟨NR, hNR⟩ := R.hU_basis.mem_iff.mp hconj_nhds
    refine ⟨max NL NR, fun i hi j hj ↦ hWs ⟨?_, ?_⟩⟩
    · -- Left Cauchy: `(gseq i)⁻¹ * gseq j ∈ W`
      have hHi : (R.H i : Set G) ⊆ VL :=
        (R.hH_sub i).trans ((R.hU_basis.antitone (le_trans (le_max_left _ _) hi)).trans hNL)
      have hHj : (R.H j : Set G) ⊆ VL :=
        (R.hH_sub j).trans ((R.hU_basis.antitone (le_trans (le_max_left _ _) hj)).trans hNL)
      have hVi : IsOpen ((fun x ↦ (gseq i)⁻¹ * x) ⁻¹' VL) :=
        hVLo.preimage (continuous_const_mul _)
      have hVj : IsOpen ((fun x ↦ (gseq j)⁻¹ * x) ⁻¹' VL) :=
        hVLo.preimage (continuous_const_mul _)
      have hm1 : (gseq i : G ⧸ R.H i) ∈ (QuotientGroup.mk : G → G ⧸ R.H i) ''
          ((fun x ↦ (gseq i)⁻¹ * x) ⁻¹' VL) := ⟨gseq i, by simpa using h1VL, rfl⟩
      have hm2 : R.isoOnPiece φ (Sum.inl j) ((R.D 0 : G) : G ⧸ R.H j) ∈
          (QuotientGroup.mk : G → G ⧸ R.H j) '' ((fun x ↦ (gseq j)⁻¹ * x) ⁻¹' VL) := by
        rw [R.hD_zero, hgseq j]
        exact ⟨gseq j, by simpa using h1VL, rfl⟩
      obtain ⟨x, v₁, hv₁, h₁, hh₁, v₂, hv₂, h₂, hh₂, hx1, hx2⟩ :=
        hdiag_witness i j 0 _ _ hVi hVj hm1 hm2
      rw [R.hD_zero, mul_one] at hx2
      have hprod : (gseq i)⁻¹ * gseq j =
          ((gseq i)⁻¹ * v₁) * h₁ * h₂⁻¹ * ((gseq j)⁻¹ * v₂)⁻¹ := by
        have hv : v₁ * h₁ = v₂ * h₂ := hx1.symm.trans hx2
        calc (gseq i)⁻¹ * gseq j
            = (gseq i)⁻¹ * (v₁ * h₁) * h₂⁻¹ * v₂⁻¹ * gseq j := by rw [hv]; group
          _ = ((gseq i)⁻¹ * v₁) * h₁ * h₂⁻¹ * ((gseq j)⁻¹ * v₂)⁻¹ := by group
      rw [hprod]
      exact hVL4 _ hv₁ _ (hHi hh₁) _ (hVL_inv _ (hHj hh₂)) _ (hVL_inv _ hv₂)
    · -- Right Cauchy: `gseq j * (gseq i)⁻¹ ∈ W`
      have hbound : ∀ n : ℕ, NR ≤ n → ∃ u₁ ∈ VR, ∃ u₂ ∈ VR, ∃ u₃ ∈ VR, ∃ u₄ ∈ VR,
          gseq n = u₁ * u₂ * u₃ * u₄ * (R.D k)⁻¹ := fun n hn ↦ by
        have hHn : (R.H n : Set G) ⊆ (fun x : G ↦ (R.D k)⁻¹ * x * R.D k) ⁻¹' VR :=
          (R.hH_sub n).trans ((R.hU_basis.antitone hn).trans hNR)
        have hVn : IsOpen ((fun x ↦ x * (gseq n)⁻¹) ⁻¹' VR) :=
          hVRo.preimage (continuous_mul_const _)
        have hm1 : (gseq n : G ⧸ R.H n) ∈ (QuotientGroup.mk : G → G ⧸ R.H n) ''
            ((fun x ↦ x * (gseq n)⁻¹) ⁻¹' VR) := ⟨gseq n, by simpa using h1VR, rfl⟩
        obtain ⟨x, v₁, hv₁, h₁, hh₁, v₂, hv₂, h₂, hh₂, hx1, hx2⟩ :=
          hdiag_witness n m k _ VR hVn hVRo hm1 hk_mem
        refine ⟨(v₁ * (gseq n)⁻¹)⁻¹, hVR_inv _ hv₁, v₂, hv₂, h₂, hHm_sub hh₂,
          ((R.D k)⁻¹ * h₁ * R.D k)⁻¹, hVR_inv _ (hHn hh₁), ?_⟩
        have hv : v₁ * h₁ * R.D k = v₂ * h₂ := by rw [← hx1, hx2]
        calc gseq n
            = (v₁ * (gseq n)⁻¹)⁻¹ * (v₁ * h₁ * R.D k) * ((R.D k)⁻¹ * h₁ * R.D k)⁻¹ * (R.D k)⁻¹ := by
              group
          _ = (v₁ * (gseq n)⁻¹)⁻¹ * (v₂ * h₂) * ((R.D k)⁻¹ * h₁ * R.D k)⁻¹ * (R.D k)⁻¹ := by
              rw [hv]
          _ = (v₁ * (gseq n)⁻¹)⁻¹ * v₂ * h₂ * ((R.D k)⁻¹ * h₁ * R.D k)⁻¹ * (R.D k)⁻¹ := by
              group
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hgj⟩ := hbound j (le_trans (le_max_right _ _) hj)
      obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, hgi⟩ := hbound i (le_trans (le_max_right _ _) hi)
      have hprod : gseq j * (gseq i)⁻¹ =
          a₁ * a₂ * a₃ * a₄ * b₄⁻¹ * b₃⁻¹ * b₂⁻¹ * b₁⁻¹ := by
        rw [hgj, hgi]; group
      rw [hprod]
      exact hVR8 _ ha₁ _ ha₂ _ ha₃ _ ha₄ _ (hVR_inv _ hb₄) _ (hVR_inv _ hb₃) _
        (hVR_inv _ hb₂) _ (hVR_inv _ hb₁)
  obtain ⟨g, hg_lim⟩ := @CompleteSpace.complete G uG
    _root_.TopologicalGroup.IsRaikovComplete.completeSpace_twoSided _ hCauchy
  have hg_tendsto : Tendsto gseq atTop (𝓝 g) := by
    have htop := IsTopologicalGroup.twoSidedUniformSpace_toTopologicalSpace_eq G
    exact htop ▸ hg_lim
  -- Identify `φ` with `R.toIso g` on all coset spaces `X m`
  have hX_eq : ∀ m : ℕ, ∀ x : G ⧸ R.H m, R.isoOnPiece φ (Sum.inl m) x = g • x := fun m ↦ by
    have htop_m : QuotientGroup.instTopologicalSpace (R.H m) =
        (R.mX m).toUniformSpace.toTopologicalSpace := (R.hmX_top m).symm
    have hD_eq : ∀ k : ℕ, R.isoOnPiece φ (Sum.inl m) ((R.D k : G) : G ⧸ R.H m) =
        ((g * R.D k : G) : G ⧸ R.H m) := fun k ↦ by
      have _ : T2Space (G ⧸ R.H m) := by
        rw [htop_m]
        let _ : MetricSpace (G ⧸ R.H m) := R.mX m
        infer_instance
      by_contra hne
      obtain ⟨O₁, O₂, hO₁, hO₂, hy1, hy2, hdisj⟩ := t2_separation hne
      have hpre2 : (fun x : G ↦ ((x * R.D k : G) : G ⧸ R.H m)) ⁻¹' O₂ ∈ 𝓝 g :=
        (hO₂.preimage (QuotientGroup.continuous_mk.comp
          (continuous_mul_const (R.D k)))).mem_nhds hy2
      have hpre2_one : (fun v : G ↦ ((v * g * R.D k : G) : G ⧸ R.H m)) ⁻¹' O₂ ∈ 𝓝 (1 : G) := by
        have h1 : (fun v : G ↦ v * g) ⁻¹'
            ((fun x : G ↦ ((x * R.D k : G) : G ⧸ R.H m)) ⁻¹' O₂) ∈ 𝓝 (1 : G) :=
          (continuous_mul_const g).continuousAt.preimage_mem_nhds (by simpa using hpre2)
        exact h1
      obtain ⟨V, hVo, h1V, _, hV4⟩ := hsymm_pow4 _ hpre2_one
      have hconj : (fun x : G ↦ g * x * g⁻¹) ⁻¹' V ∈ 𝓝 (1 : G) :=
        (hVo.preimage ((continuous_const_mul g).mul continuous_const)).mem_nhds (by simpa using h1V)
      obtain ⟨N₁, hN₁⟩ := R.hU_basis.mem_iff.mp hconj
      have hgn_ev : ∀ᶠ n in atTop, gseq n * g⁻¹ ∈ V := by
        have ht : Tendsto (fun n ↦ gseq n * g⁻¹) atTop (𝓝 (g * g⁻¹)) :=
          hg_tendsto.mul tendsto_const_nhds
        rw [mul_inv_cancel] at ht
        exact ht (hVo.mem_nhds h1V)
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hgn_ev
      let n := max N₁ N₂
      have hHn : (R.H n : Set G) ⊆ (fun x : G ↦ g * x * g⁻¹) ⁻¹' V :=
        (R.hH_sub n).trans ((R.hU_basis.antitone (le_max_left _ _)).trans hN₁)
      have hgnV : gseq n * g⁻¹ ∈ V := hN₂ n (le_max_right _ _)
      have hV1 : IsOpen ((fun x : G ↦ x * (gseq n)⁻¹) ⁻¹' V) :=
        hVo.preimage (continuous_mul_const _)
      have hV2 : IsOpen ((QuotientGroup.mk : G → G ⧸ R.H m) ⁻¹' O₁) :=
        hO₁.preimage QuotientGroup.continuous_mk
      have hm1 : (gseq n : G ⧸ R.H n) ∈ (QuotientGroup.mk : G → G ⧸ R.H n) ''
          ((fun x : G ↦ x * (gseq n)⁻¹) ⁻¹' V) := ⟨gseq n, by simpa using h1V, rfl⟩
      have hm2 : R.isoOnPiece φ (Sum.inl m) ((R.D k : G) : G ⧸ R.H m) ∈
          (QuotientGroup.mk : G → G ⧸ R.H m) '' ((QuotientGroup.mk : G → G ⧸ R.H m) ⁻¹' O₁) := by
        obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective
          (R.isoOnPiece φ (Sum.inl m) ((R.D k : G) : G ⧸ R.H m))
        exact ⟨y, by simpa [hy] using hy1, hy⟩
      obtain ⟨x, v₁, hv₁, h₁, hh₁, v₂, hv₂, h₂, hh₂, hx1, hx2⟩ :=
        hdiag_witness n m k _ _ hV1 hV2 hm1 hm2
      have hx_O1 : ((x * R.D k : G) : G ⧸ R.H m) ∈ O₁ := by
        have hq : ((x * R.D k : G) : G ⧸ R.H m) = (v₂ : G ⧸ R.H m) := by
          rw [hx2, QuotientGroup.eq]
          have : (v₂ * h₂)⁻¹ * v₂ = h₂⁻¹ := by group
          rw [this]
          exact (R.H m).inv_mem hh₂
        rw [hq]
        exact hv₂
      have hx_O2 : ((x * R.D k : G) : G ⧸ R.H m) ∈ O₂ := by
        have hx_eq : x = ((v₁ * (gseq n)⁻¹) * (gseq n * g⁻¹) * (g * h₁ * g⁻¹) * 1) * g := by
          rw [hx1]; group
        have hmem := hV4 _ hv₁ _ hgnV _ (hHn hh₁) _ h1V
        change (((v₁ * (gseq n)⁻¹) * (gseq n * g⁻¹) * (g * h₁ * g⁻¹) * 1 * g * R.D k : G) :
          G ⧸ R.H m) ∈ O₂ at hmem
        rwa [← hx_eq] at hmem
      exact Set.disjoint_left.mp hdisj hx_O1 hx_O2
    -- Extend from dense `D` to all of `G ⧸ R.H m` by continuity
    have hφm_cont : Continuous (R.isoOnPiece φ (Sum.inl m)) := by
      have hc : @Continuous (G ⧸ R.H m) (G ⧸ R.H m)
          (R.mX m).toUniformSpace.toTopologicalSpace
          (R.mX m).toUniformSpace.toTopologicalSpace (R.isoOnPiece φ (Sum.inl m)) := by
        let _ : MetricSpace (G ⧸ R.H m) := R.mX m
        exact (Isometry.of_dist_eq fun a b ↦ by
          have hd : R.spaceDist (φ (Sum.inr ⟨Sum.inl m, a⟩)) (φ (Sum.inr ⟨Sum.inl m, b⟩)) =
              R.spaceDist (Sum.inr ⟨Sum.inl m, a⟩) (Sum.inr ⟨Sum.inl m, b⟩) :=
            φ.dist_eq (Sum.inr ⟨Sum.inl m, a⟩) (Sum.inr ⟨Sum.inl m, b⟩)
          rw [R.isoOnPiece_spec, R.isoOnPiece_spec] at hd
          simpa [spaceDist, pieceDist] using hd).continuous
      rwa [R.hmX_top m] at hc
    have _ : T2Space (G ⧸ R.H m) := by
      rw [htop_m]
      let _ : MetricSpace (G ⧸ R.H m) := R.mX m
      infer_instance
    have hdense_q : DenseRange (fun k : ℕ ↦ ((R.D k : G) : G ⧸ R.H m)) :=
      QuotientGroup.mk_surjective.denseRange.comp R.hD_dense QuotientGroup.continuous_mk
    intro x
    have heq_fn : R.isoOnPiece φ (Sum.inl m) = (fun z : G ⧸ R.H m ↦ g • z) :=
      DenseRange.equalizer hdense_q hφm_cont (continuous_const_smul g) (funext hD_eq)
    exact congrFun heq_fn x
  -- Identify `φ` with `R.toIso g` on all of `R.Space`
  refine ⟨g, ?_⟩
  ext u
  change R.actSpace g u = φ u
  rcases u with i | ⟨p, y⟩
  · exact (R.iso_fix_anchor φ i).symm
  · rw [R.isoOnPiece_spec]
    dsimp [actSpace]
    congr 1
    rcases p with n | ⟨n, m, k, ⟨⟩⟩
    · exact congrArg (Sigma.mk (Sum.inl n)) (hX_eq n y).symm
    · have hL1 := R.isoOnPiece_preserves_coupling φ (p := Sum.inr (n, m, k, false))
        (q := Sum.inl n) (by simp) y y.1.1
      have hLR := R.isoOnPiece_preserves_coupling φ (p := Sum.inr (n, m, k, false))
        (q := Sum.inr (n, m, k, true)) (by simp) y y
      have hR2 := R.isoOnPiece_preserves_coupling φ (p := Sum.inr (n, m, k, true))
        (q := Sum.inl m) (by simp) y y.1.2
      dsimp [coupling] at hL1 hLR hR2
      simp only [and_self, ↓reduceIte,
        @dist_self _ (R.mX n).toPseudoMetricSpace,
        @dist_self _ (R.mX m).toPseudoMetricSpace, add_zero, sub_zero] at hL1 hLR hR2
      have h1nn := @dist_nonneg _ (R.mX n).toPseudoMetricSpace
        (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.1
        (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.1
      have h2nn := @dist_nonneg _ (R.mX m).toPseudoMetricSpace
        (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.2
        (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.2
      have heq1 : (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.1 =
          R.isoOnPiece φ (Sum.inl n) y.1.1 :=
        @eq_of_dist_eq_zero _ (R.mX n) _ _ (by linarith)
      have heqLR2 : (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.2 =
          (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.2 :=
        @eq_of_dist_eq_zero _ (R.mX m) _ _ (by linarith)
      have heq2 : (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.2 =
          R.isoOnPiece φ (Sum.inl m) y.1.2 :=
        @eq_of_dist_eq_zero _ (R.mX m) _ _ (by linarith)
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · rw [heq1, hX_eq n y.1.1]; rfl
      · rw [heqLR2, heq2, hX_eq m y.1.2]; rfl
    · have hL1 := R.isoOnPiece_preserves_coupling φ (p := Sum.inr (n, m, k, false))
        (q := Sum.inl n) (by simp) y y.1.1
      have hLR := R.isoOnPiece_preserves_coupling φ (p := Sum.inr (n, m, k, false))
        (q := Sum.inr (n, m, k, true)) (by simp) y y
      have hR2 := R.isoOnPiece_preserves_coupling φ (p := Sum.inr (n, m, k, true))
        (q := Sum.inl m) (by simp) y y.1.2
      dsimp [coupling] at hL1 hLR hR2
      simp only [and_self, ↓reduceIte,
        @dist_self _ (R.mX n).toPseudoMetricSpace,
        @dist_self _ (R.mX m).toPseudoMetricSpace, add_zero, sub_zero] at hL1 hLR hR2
      have h1nn := @dist_nonneg _ (R.mX n).toPseudoMetricSpace
        (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.1
        (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.1
      have h2nn := @dist_nonneg _ (R.mX m).toPseudoMetricSpace
        (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.2
        (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.2
      have heqLR1 : (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.1 =
          (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.1 :=
        @eq_of_dist_eq_zero _ (R.mX n) _ _ (by linarith)
      have heq1 : (R.isoOnPiece φ (Sum.inr (n, m, k, false)) y).1.1 =
          R.isoOnPiece φ (Sum.inl n) y.1.1 :=
        @eq_of_dist_eq_zero _ (R.mX n) _ _ (by linarith)
      have heq2 : (R.isoOnPiece φ (Sum.inr (n, m, k, true)) y).1.2 =
          R.isoOnPiece φ (Sum.inl m) y.1.2 :=
        @eq_of_dist_eq_zero _ (R.mX m) _ _ (by linarith)
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · rw [← heqLR1, heq1, hX_eq n y.1.1]; rfl
      · rw [heq2, hX_eq m y.1.2]; rfl

/-- Topological group isomorphism $G \simeq_{t*} \mathrm{Iso}(R.\mathrm{Space})$. -/
private noncomputable def continuousMulEquiv :
    G ≃ₜ* @PaperLib.Metric.PointwiseIsometryGroup R.Space
      R.spaceMetricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have hinj : Injective R.toIso := fun g₁ g₂ h12 ↦ by
    have hmem : ∀ n : ℕ, g₁⁻¹ * g₂ ∈ R.U n := fun n ↦ by
      have hpt := congrArg (fun f : PaperLib.Metric.PointwiseIsometryGroup R.Space ↦
        f.toIsometryEquiv (Sum.inr ⟨Sum.inl n, ((1 : G) : G ⧸ R.H n)⟩)) h12
      change R.actSpace g₁ (Sum.inr ⟨Sum.inl n, ((1 : G) : G ⧸ R.H n)⟩) =
        R.actSpace g₂ (Sum.inr ⟨Sum.inl n, ((1 : G) : G ⧸ R.H n)⟩) at hpt
      dsimp only [actSpace, actPiece] at hpt
      have hq : g₁ • ((1 : G) : G ⧸ R.H n) = g₂ • ((1 : G) : G ⧸ R.H n) :=
        eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hpt)).2
      have hq' : (g₁ : G ⧸ R.H n) = (g₂ : G ⧸ R.H n) := by simpa using hq
      exact R.hH_sub n (QuotientGroup.eq.mp hq')
    have h1 : g₁⁻¹ * g₂ = 1 := by
      by_contra hne
      obtain ⟨n, hn⟩ := R.hU_basis.mem_iff.mp
        ((isClosed_singleton (x := g₁⁻¹ * g₂)).isOpen_compl.mem_nhds (Ne.symm hne))
      exact hn (hmem n) rfl
    exact inv_mul_eq_one.mp h1
  have hcont : Continuous R.toIso := by
    rw [PaperLib.Metric.PointwiseIsometryGroup.continuous_iff]
    intro u
    rcases u with i | ⟨p, y⟩
    · exact continuous_const
    · let ι : R.PieceCarrier p → R.Space := fun z ↦ Sum.inr ⟨p, z⟩
      let _ : MetricSpace (R.PieceCarrier p) := R.pieceMetricSpace p
      have hι_iso : Isometry ι :=
        Isometry.of_dist_eq fun a b ↦ by
          change R.spaceDist (Sum.inr ⟨p, a⟩) (Sum.inr ⟨p, b⟩) = R.pieceDist p a b
          simp [spaceDist]
      refine hι_iso.continuous.comp ?_
      change @Continuous G (R.PieceCarrier p) _
        (R.pieceMetricSpace p).toUniformSpace.toTopologicalSpace (fun g ↦ R.actPiece g p y)
      rcases p with n | ⟨n, m, k, b⟩
      · have htop : (R.pieceMetricSpace (Sum.inl n)).toUniformSpace.toTopologicalSpace =
            (inferInstance : TopologicalSpace (G ⧸ R.H n)) := by
          have h1 : (R.pieceMetricSpace (Sum.inl n)).toUniformSpace.toTopologicalSpace =
              (R.mX n).toUniformSpace.toTopologicalSpace := by
            refine TopologicalSpace.ext_nhds fun x ↦ ?_
            ext s
            rw [@Metric.mem_nhds_iff _ (R.pieceMetricSpace (Sum.inl n)).toPseudoMetricSpace,
              @Metric.mem_nhds_iff _ (R.mX n).toPseudoMetricSpace]
            rfl
          exact h1.trans (R.hmX_top n)
        rw [htop]
        exact continuous_id.smul continuous_const
      · rw [@continuous_iff_continuousAt G (R.PieceCarrier (Sum.inr (n, m, k, b))) _
          (R.pieceMetricSpace (Sum.inr (n, m, k, b))).toUniformSpace.toTopologicalSpace]
        intro g₀
        dsimp only [ContinuousAt]
        rw [@Metric.tendsto_nhds (R.PieceCarrier (Sum.inr (n, m, k, b))) _
            (R.pieceMetricSpace (Sum.inr (n, m, k, b))).toPseudoMetricSpace]
        intro ε hε
        have hc1 : @Continuous G (G ⧸ R.H n) _ (R.mX n).toUniformSpace.toTopologicalSpace
            (fun g ↦ g • y.1.1) := by
          rw [R.hmX_top n]; exact continuous_id.smul continuous_const
        have hc2 : @Continuous G (G ⧸ R.H m) _ (R.mX m).toUniformSpace.toTopologicalSpace
            (fun g ↦ g • y.1.2) := by
          rw [R.hmX_top m]; exact continuous_id.smul continuous_const
        have h1 : ∀ᶠ g in 𝓝 g₀,
            @dist _ (R.mX n).toDist (g • y.1.1) (g₀ • y.1.1) < ε / 2 :=
          (@Metric.tendsto_nhds (G ⧸ R.H n) _ (R.mX n).toPseudoMetricSpace _ _ _).mp
            (@Continuous.continuousAt G (G ⧸ R.H n) _
              (R.mX n).toUniformSpace.toTopologicalSpace _ g₀ hc1) (ε / 2) (half_pos hε)
        have h2 : ∀ᶠ g in 𝓝 g₀,
            @dist _ (R.mX m).toDist (g • y.1.2) (g₀ • y.1.2) < ε / 2 :=
          (@Metric.tendsto_nhds (G ⧸ R.H m) _ (R.mX m).toPseudoMetricSpace _ _ _).mp
            (@Continuous.continuousAt G (G ⧸ R.H m) _
              (R.mX m).toUniformSpace.toTopologicalSpace _ g₀ hc2) (ε / 2) (half_pos hε)
        filter_upwards [h1, h2] with g hg1 hg2
        change @dist _ (R.mX n).toDist (g • y.1.1) (g₀ • y.1.1) +
          @dist _ (R.mX m).toDist (g • y.1.2) (g₀ • y.1.2) < ε
        linarith
  let eqv := Equiv.ofBijective R.toIso ⟨hinj, R.toIso_surjective⟩
  have hinv_cont : Continuous eqv.symm := by
    let φhom : PaperLib.Metric.PointwiseIsometryGroup R.Space →* G :=
      { toFun := eqv.symm
        map_one' := hinj (by
          change eqv (eqv.symm 1) = R.toIso 1
          rw [eqv.apply_symm_apply]
          ext u
          rcases u with i | ⟨p, y⟩
          · rfl
          · change Sum.inr ⟨p, y⟩ = R.actSpace 1 (Sum.inr ⟨p, y⟩)
            simp [actSpace, R.actPiece_one])
        map_mul' := fun a b ↦ hinj (by
          change eqv (eqv.symm (a * b)) = R.toIso (eqv.symm a * eqv.symm b)
          rw [R.toIso_mul]
          exact (eqv.apply_symm_apply (a * b)).trans
            (by
              change a * b = eqv (eqv.symm a) * eqv (eqv.symm b)
              rw [eqv.apply_symm_apply, eqv.apply_symm_apply])) }
    refine continuous_of_continuousAt_one φhom ?_
    rw [ContinuousAt, map_one, Filter.tendsto_iff_forall_eventually_mem]
    intro W hW
    obtain ⟨V, hV, hVmul⟩ := exists_nhds_one_split hW
    obtain ⟨V', hV'V, hV'o, h1V'⟩ := mem_nhds_iff.mp hV
    obtain ⟨n, hn⟩ := R.hU_basis.mem_iff.mp (hV'o.mem_nhds h1V')
    let u₀ : R.Space := Sum.inr ⟨Sum.inl n, ((1 : G) : G ⧸ R.H n)⟩
    let Oq : Set (G ⧸ R.H n) := (QuotientGroup.mk : G → G ⧸ R.H n) '' V'
    have hOq_open : IsOpen Oq := QuotientGroup.isOpenMap_coe (N := R.H n) V' hV'o
    have hOq_mem : ((1 : G) : G ⧸ R.H n) ∈ Oq := ⟨1, h1V', rfl⟩
    have htop_n : QuotientGroup.instTopologicalSpace (R.H n) =
        (R.mX n).toUniformSpace.toTopologicalSpace := (R.hmX_top n).symm
    rw [htop_n, @Metric.isOpen_iff _ (R.mX n).toPseudoMetricSpace] at hOq_open
    obtain ⟨ε, hε, hεsub⟩ := hOq_open ((1 : G) : G ⧸ R.H n) hOq_mem
    let δ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    have hnhds : {f : PaperLib.Metric.PointwiseIsometryGroup R.Space |
        dist (f u₀) u₀ < δ} ∈ 𝓝 (1 : PaperLib.Metric.PointwiseIsometryGroup R.Space) := by
      have hopen : IsOpen ((fun f : PaperLib.Metric.PointwiseIsometryGroup R.Space ↦ f u₀) ⁻¹'
          Metric.ball u₀ δ) :=
        Metric.isOpen_ball.preimage (PaperLib.Metric.PointwiseIsometryGroup.continuous_eval u₀)
      exact hopen.mem_nhds (by simp [hδ])
    filter_upwards [hnhds] with f hf
    let g : G := eqv.symm f
    have hfg : R.toIso g = f := eqv.apply_symm_apply f
    rw [← hfg] at hf
    change R.spaceDist (Sum.inr ⟨Sum.inl n, g • ((1 : G) : G ⧸ R.H n)⟩)
      (Sum.inr ⟨Sum.inl n, ((1 : G) : G ⧸ R.H n)⟩) < δ at hf
    simp only [spaceDist, ↓reduceDIte, pieceDist] at hf
    have hg_ball : @dist _ (R.mX n).toDist (g : G ⧸ R.H n) ((1 : G) : G ⧸ R.H n) < ε := by
      simpa using lt_of_lt_of_le hf (min_le_left _ _)
    obtain ⟨v, hv, hvg⟩ := hεsub hg_ball
    have hvh : v⁻¹ * g ∈ R.H n := QuotientGroup.eq.mp hvg
    have hg_eq : g = v * (v⁻¹ * g) := by group
    change g ∈ W
    rw [hg_eq]
    exact hVmul _ (hV'V hv) _ (hV'V (hn (R.hH_sub n hvh)))
  exact
    { toEquiv := eqv
      map_mul' := R.toIso_mul
      continuous_toFun := hcont
      continuous_invFun := hinv_cont }

end RealizationData

end Realization

public section

/-- **Kwiatkowska–Solecki sufficiency across arbitrary universes**: every Polish topological group
`G : Type u` satisfying Kwiatkowska–Solecki Property $(*)$ is topologically group-isomorphic to
`PaperLib.Metric.PointwiseIsometryGroup M` for some locally compact separable metric space
`M : Type v`. -/
theorem TopologicalGroup.exists_locallyCompact_separable_isometryGroup_direct.{u, v}
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hG : PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty G) :
    ∃ (M : Type v) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧
        Nonempty (G ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M) := by
  let R := mkRealizationData hG
  let _ : MetricSpace R.Space := R.spaceMetricSpace
  have _ : LocallyCompactSpace R.Space := R.spaceMetricSpace_locallyCompact
  have _ : SeparableSpace R.Space := R.spaceMetricSpace_separable
  obtain ⟨M, mM, ⟨ie⟩⟩ :=
    Metric.exists_isometryEquiv_in_universe_of_separableSpace.{u, v} R.Space
  let _ : MetricSpace M := mM
  have hLC : LocallyCompactSpace M := ie.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have hSep : SeparableSpace M := ie.surjective.denseRange.separableSpace ie.toHomeomorph.continuous
  exact ⟨M, mM, hLC, hSep,
    ⟨R.continuousMulEquiv.trans (PaperLib.Metric.PointwiseIsometryGroup.congr ie)⟩⟩

end

end PaperLib
