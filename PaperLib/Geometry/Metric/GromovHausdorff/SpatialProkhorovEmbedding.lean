module

public import PaperLib.Geometry.Metric.GromovHausdorff.SpatialProkhorov

/-!
# Universal Ambient Embeddings from Rooted GHPf Convergence

This module establishes the ambient realization theorem for sequences of compact
metric-measure-function spaces converging in the rooted Gromov–Hausdorff–Prokhorov–function
distance (`GromovHausdorff.rghpfDist`).

Given a sequence of nonempty compact Borel metric spaces `Kn n` equipped with finite Borel
measures `μn n`, maps `fn n : Kn n → Y` into a pseudometric space `Y`, and roots `ρn n : Kn n`,
converging in `rghpfDist` to a nonempty compact Borel metric-measure-function tuple `(K, μ, f, ρ)`,
there exist simultaneous isometric embeddings `ψ : K → UniversalAmbientSpace` and
`ψn n : Kn n → UniversalAmbientSpace` into `GromovHausdorff.UniversalAmbientSpace` (`ℓ^∞(ℕ, ℝ)`)
such that:
- `hausdorffDist (range (ψn n)) (range ψ) → 0`,
- `levyProkhorovDist ((μn n).map (ψn n)) (μ.map ψ) → 0`,
- `ambientFuncDist (ψn n) ψ (fn n) f → 0`, and
- `dist (ψn n (ρn n)) (ψ ρ) → 0`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.GromovHausdorff.exists_ambientSpace_embedding_of_rghpfDist_tendsto`: simultaneous
  isometric embeddings into `UniversalAmbientSpace` witnessing convergence of images, pushforward
  measures, ambient function discrepancies, and roots from `rghpfDist → 0`.

## References

- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer, 2009, Chapter 27.
- D. A. Croydon, *Scaling limits of stochastic processes associated with resistance forms*,
  Ann. Inst. Henri Poincaré Probab. Stat. (2018).
-/

public section

noncomputable section

open Filter GromovHausdorff MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.GromovHausdorff

/-! ### Section 1: Disjoint-Union Ambient Metric Gluing -/

section GluedAmbient

universe u v

private inductive GluedSpace (K : Type v) (Kn : ℕ → Type u) : Type (max u v)
  | base (x : K) : GluedSpace K Kn
  | seq (n : ℕ) (u : Kn n) : GluedSpace K Kn

section GluedDefs

variable {K : Type v} {Kn : ℕ → Type u} {Z : Type*} [MetricSpace Z]
  (α : ∀ n, Kn n → Z) (β : ℕ → K → Z) (δ : ℕ → ℝ)

private def crossDist (n : ℕ) (u : Kn n) (x : K) : ℝ :=
  dist (α n u) (β n x) + δ n

private def bridgeDist (n m : ℕ) (u : Kn n) (v : Kn m) : ℝ :=
  ⨅ x : K, (crossDist α β δ n u x + crossDist α β δ m v x)

private def gluedDist [MetricSpace K] : GluedSpace K Kn → GluedSpace K Kn → ℝ
  | .base x, .base x' => dist x x'
  | .base x, .seq n u => crossDist α β δ n u x
  | .seq n u, .base x => crossDist α β δ n u x
  | .seq n u, .seq m v =>
      if n = m then dist (α n u) (α m v) else bridgeDist α β δ n m u v

private lemma crossDist_nonneg (hδ : ∀ n, 0 < δ n) (n : ℕ) (u : Kn n) (x : K) :
    0 ≤ crossDist α β δ n u x :=
  add_nonneg dist_nonneg (hδ n).le

private lemma crossDist_pos (hδ : ∀ n, 0 < δ n) (n : ℕ) (u : Kn n) (x : K) :
    0 < crossDist α β δ n u x :=
  add_pos_of_nonneg_of_pos dist_nonneg (hδ n)

private lemma bridgeDist_bddBelow (hδ : ∀ n, 0 < δ n) (n m : ℕ) (u : Kn n) (v : Kn m) :
    BddBelow (range fun x : K ↦ crossDist α β δ n u x + crossDist α β δ m v x) :=
  ⟨0, by
    rintro _ ⟨x, rfl⟩
    exact add_nonneg (crossDist_nonneg α β δ hδ n u x) (crossDist_nonneg α β δ hδ m v x)⟩

private lemma bridgeDist_pos [Nonempty K] (hδ : ∀ n, 0 < δ n) (n m : ℕ) (u : Kn n) (v : Kn m) :
    0 < bridgeDist α β δ n m u v := by
  have hle : δ n + δ m ≤ bridgeDist α β δ n m u v :=
    le_ciInf fun _ ↦ add_le_add (le_add_of_nonneg_left dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg)
  linarith [hδ n, hδ m]

private lemma le_add_bridgeDist_of_forall [Nonempty K] {n m : ℕ} {u : Kn n} {v : Kn m} {a b : ℝ}
    (h : ∀ x : K, a ≤ b + (crossDist α β δ n u x + crossDist α β δ m v x)) :
    a ≤ b + bridgeDist α β δ n m u v := by
  rw [← sub_le_iff_le_add']; exact le_ciInf fun x ↦ (sub_le_iff_le_add').mpr (h x)

private lemma le_bridgeDist_add_of_forall [Nonempty K] {n m : ℕ} {u : Kn n} {v : Kn m} {a b : ℝ}
    (h : ∀ x : K, a ≤ (crossDist α β δ n u x + crossDist α β δ m v x) + b) :
    a ≤ bridgeDist α β δ n m u v + b := by
  rw [← sub_le_iff_le_add]; exact le_ciInf fun x ↦ (sub_le_iff_le_add).mpr (h x)

private lemma crossDist_le_dist_add_crossDist [MetricSpace K] (hβ : ∀ n, Isometry (β n))
    (n : ℕ) (u : Kn n) (x x' : K) :
    crossDist α β δ n u x ≤ dist x x' + crossDist α β δ n u x' := by
  simp only [crossDist]
  have h1 := dist_triangle (α n u) (β n x') (β n x)
  have h2 : dist (β n x') (β n x) = dist x x' := by rw [(hβ n).dist_eq, dist_comm]
  linarith

private lemma dist_le_crossDist_add_crossDist [MetricSpace K] (hβ : ∀ n, Isometry (β n))
    (hδ : ∀ n, 0 < δ n) (n : ℕ) (u : Kn n) (x x' : K) :
    dist x x' ≤ crossDist α β δ n u x + crossDist α β δ n u x' := by
  simp only [crossDist]
  have h1 : dist x x' = dist (β n x) (β n x') := ((hβ n).dist_eq x x').symm
  have h2 := dist_triangle (β n x) (α n u) (β n x')
  rw [dist_comm (β n x) (α n u)] at h2
  linarith [hδ n]

private lemma crossDist_le_dist_seq_add_crossDist (n : ℕ) (u u' : Kn n) (x : K) :
    crossDist α β δ n u x ≤ dist (α n u) (α n u') + crossDist α β δ n u' x := by
  simp only [crossDist]
  linarith [dist_triangle (α n u) (α n u') (β n x)]

private lemma dist_seq_le_crossDist_add_crossDist (hδ : ∀ n, 0 < δ n)
    (n : ℕ) (u u' : Kn n) (x : K) :
    dist (α n u) (α n u') ≤ crossDist α β δ n u x + crossDist α β δ n u' x := by
  simp only [crossDist]
  have h := dist_triangle (α n u) (β n x) (α n u')
  rw [dist_comm (β n x) (α n u')] at h
  linarith [hδ n]

private lemma bridgeDist_comm (n m : ℕ) (u : Kn n) (v : Kn m) :
    bridgeDist α β δ n m u v = bridgeDist α β δ m n v u := by
  simp only [bridgeDist]; congr 1; ext x; ring

private lemma gluedDist_self [MetricSpace K] (p : GluedSpace K Kn) : gluedDist α β δ p p = 0 := by
  cases p <;> simp [gluedDist]

private lemma gluedDist_comm [MetricSpace K] (p q : GluedSpace K Kn) :
    gluedDist α β δ p q = gluedDist α β δ q p := by
  cases p with
  | base x => cases q with
    | base y => simp [gluedDist, dist_comm]
    | seq m v => rfl
  | seq n u => cases q with
    | base y => rfl
    | seq m v =>
        simp only [gluedDist]
        split_ifs with h1 h2 h2
        · rw [dist_comm]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · exact bridgeDist_comm α β δ n m u v

private lemma eq_of_gluedDist_eq_zero [MetricSpace K] [Nonempty K] [∀ n, MetricSpace (Kn n)]
    (hα : ∀ n, Isometry (α n)) (hδ : ∀ n, 0 < δ n) {p q : GluedSpace K Kn}
    (h : gluedDist α β δ p q = 0) : p = q := by
  cases p with
  | base x => cases q with
    | base x' => simp only [gluedDist] at h; rw [eq_of_dist_eq_zero h]
    | seq n u => simp only [gluedDist] at h; exact absurd h (crossDist_pos α β δ hδ n u x).ne'
  | seq n u => cases q with
    | base x => simp only [gluedDist] at h; exact absurd h (crossDist_pos α β δ hδ n u x).ne'
    | seq m v =>
        simp only [gluedDist] at h
        split_ifs at h with hnm
        · subst hnm; rw [(hα n).dist_eq] at h; rw [eq_of_dist_eq_zero h]
        · exact absurd h (bridgeDist_pos α β δ hδ n m u v).ne'

private lemma gluedDist_triangle_seq_seq_seq [MetricSpace K] [Nonempty K]
    (hβ : ∀ n, Isometry (β n)) (hδ : ∀ n, 0 < δ n)
    {n k m : ℕ} (u : Kn n) (w : Kn k) (v : Kn m) :
    gluedDist α β δ (.seq n u) (.seq m v) ≤
      gluedDist α β δ (.seq n u) (.seq k w) + gluedDist α β δ (.seq k w) (.seq m v) := by
  simp only [gluedDist]
  by_cases hnk : n = k
  · subst hnk
    by_cases hnm : n = m
    · subst hnm; simp [dist_triangle]
    · simp only [↓reduceIte, hnm]
      refine le_add_bridgeDist_of_forall α β δ fun y ↦ ?_
      have hle : bridgeDist α β δ n m u v ≤ crossDist α β δ n u y + crossDist α β δ m v y :=
        ciInf_le (bridgeDist_bddBelow α β δ hδ n m u v) y
      have h1 := crossDist_le_dist_seq_add_crossDist α β δ n u w y
      linarith
  · by_cases hkm : k = m
    · subst hkm
      simp only [hnk, ↓reduceIte]
      refine le_bridgeDist_add_of_forall α β δ fun y ↦ ?_
      have hle : bridgeDist α β δ n k u v ≤ crossDist α β δ n u y + crossDist α β δ k v y :=
        ciInf_le (bridgeDist_bddBelow α β δ hδ n k u v) y
      have h1 := crossDist_le_dist_seq_add_crossDist α β δ k v w y
      rw [dist_comm (α k v) (α k w)] at h1
      linarith
    · by_cases hnm : n = m
      · subst hnm
        simp only [hnk, hkm, ↓reduceIte]
        refine le_bridgeDist_add_of_forall α β δ fun y ↦
          le_add_bridgeDist_of_forall α β δ fun x ↦ ?_
        have h1 := dist_seq_le_crossDist_add_crossDist α β δ hδ n u v y
        have h2 := crossDist_le_dist_add_crossDist α β δ hβ n v y x
        have h3 := dist_le_crossDist_add_crossDist α β δ hβ hδ k w y x
        linarith
      · simp only [hnk, hkm, hnm, ↓reduceIte]
        refine le_bridgeDist_add_of_forall α β δ fun y ↦
          le_add_bridgeDist_of_forall α β δ fun x ↦ ?_
        have h0 : bridgeDist α β δ n m u v ≤ crossDist α β δ n u x + crossDist α β δ m v x :=
          ciInf_le (bridgeDist_bddBelow α β δ hδ n m u v) x
        have h2 := crossDist_le_dist_add_crossDist α β δ hβ n u x y
        have h3 := dist_le_crossDist_add_crossDist α β δ hβ hδ k w x y
        linarith

private lemma gluedDist_triangle [MetricSpace K] [Nonempty K]
    (hβ : ∀ n, Isometry (β n)) (hδ : ∀ n, 0 < δ n) (a b c : GluedSpace K Kn) :
    gluedDist α β δ a c ≤ gluedDist α β δ a b + gluedDist α β δ b c := by
  cases a with
  | base x => cases b with
    | base y => cases c with
      | base z => exact dist_triangle x y z
      | seq m v => simp only [gluedDist]; exact crossDist_le_dist_add_crossDist α β δ hβ m v x y
    | seq n u => cases c with
      | base z => simp only [gluedDist]; exact dist_le_crossDist_add_crossDist α β δ hβ hδ n u x z
      | seq m v =>
          simp only [gluedDist]
          split_ifs with hnm
          · subst hnm
            have h := crossDist_le_dist_seq_add_crossDist α β δ n v u x
            rw [dist_comm (α n v) (α n u)] at h; linarith
          · refine le_add_bridgeDist_of_forall α β δ fun y ↦ ?_
            have h1 := crossDist_le_dist_add_crossDist α β δ hβ m v x y
            have h2 := dist_le_crossDist_add_crossDist α β δ hβ hδ n u x y
            linarith
  | seq n u => cases b with
    | base y => cases c with
      | base z =>
          simp only [gluedDist]
          have h := crossDist_le_dist_add_crossDist α β δ hβ n u z y
          rw [dist_comm z y] at h; linarith
      | seq m v =>
          simp only [gluedDist]
          split_ifs with hnm
          · subst hnm; exact dist_seq_le_crossDist_add_crossDist α β δ hδ n u v y
          · exact ciInf_le (bridgeDist_bddBelow α β δ hδ n m u v) y
    | seq k w => cases c with
      | base z =>
          simp only [gluedDist]
          split_ifs with hnk
          · subst hnk; exact crossDist_le_dist_seq_add_crossDist α β δ n u w z
          · refine le_bridgeDist_add_of_forall α β δ fun y ↦ ?_
            have h1 := crossDist_le_dist_add_crossDist α β δ hβ n u z y
            have h2 := dist_le_crossDist_add_crossDist α β δ hβ hδ k w z y
            linarith
      | seq m v => exact gluedDist_triangle_seq_seq_seq α β δ hβ hδ u w v

end GluedDefs

section GluedProps

variable {K : Type v} {Kn : ℕ → Type u} {Z : Type*}
  [MetricSpace K] [Nonempty K] [∀ n, MetricSpace (Kn n)] [MetricSpace Z]
  (α : ∀ n, Kn n → Z) (hα : ∀ n, Isometry (α n))
  (β : ℕ → K → Z) (hβ : ∀ n, Isometry (β n))
  (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)

@[instance_reducible]
private def gluedMetricSpace : MetricSpace (GluedSpace K Kn) where
  dist := gluedDist α β δ
  dist_self := gluedDist_self α β δ
  dist_comm := gluedDist_comm α β δ
  dist_triangle := gluedDist_triangle α β δ hβ hδ
  eq_of_dist_eq_zero := eq_of_gluedDist_eq_zero α β δ hα hδ

private lemma isometry_gluedBase :
    let _ := gluedMetricSpace α hα β hβ δ hδ
    Isometry (GluedSpace.base : K → GluedSpace K Kn) :=
  let _ := gluedMetricSpace α hα β hβ δ hδ
  Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma isometry_gluedSeq (n : ℕ) :
    let _ := gluedMetricSpace α hα β hβ δ hδ
    Isometry (GluedSpace.seq n : Kn n → GluedSpace K Kn) :=
  let _ := gluedMetricSpace α hα β hβ δ hδ
  Isometry.of_dist_eq fun u v ↦ by
    change gluedDist α β δ (.seq n u) (.seq n v) = dist u v
    simp [gluedDist, (hα n).dist_eq]

private lemma dist_gluedSeq_gluedBase (n : ℕ) (u : Kn n) (x : K) :
    let _ := gluedMetricSpace α hα β hβ δ hδ
    dist (GluedSpace.seq n u) (GluedSpace.base x) = dist (α n u) (β n x) + δ n :=
  rfl

private lemma compactSpace_gluedSpace [CompactSpace K] [∀ n, CompactSpace (Kn n)]
    (hδ0 : Tendsto δ atTop (𝓝 0)) (ε : ℕ → ℝ) (hε0 : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ n (u : Kn n), ∃ x : K, dist (α n u) (β n x) < ε n) :
    let _ := gluedMetricSpace α hα β hβ δ hδ
    CompactSpace (GluedSpace K Kn) := by
  let _ := gluedMetricSpace α hα β hβ δ hδ
  rw [compactSpace_iff_seqCompactSpace]
  refine ⟨fun s _ ↦ ?_⟩
  by_cases hbase : ∃ᶠ k in atTop, ∃ x : K, s k = .base x
  · obtain ⟨φ, hφ, hφ_base⟩ := Filter.extraction_of_frequently_atTop hbase
    choose x hx using hφ_base
    obtain ⟨x₀, ψ, hψ, hψ_lim⟩ := CompactSpace.tendsto_subseq x
    refine ⟨.base x₀, trivial, φ ∘ ψ, hφ.comp hψ, ?_⟩
    have hcomp : s ∘ (φ ∘ ψ) = fun j ↦ GluedSpace.base (x (ψ j)) := by ext j; exact hx (ψ j)
    rw [hcomp]
    exact (isometry_gluedBase α hα β hβ δ hδ).continuous.continuousAt.tendsto.comp hψ_lim
  · have hev_seq : ∀ᶠ k in atTop, ∃ n u, s k = .seq n u := by
      rw [Filter.not_frequently] at hbase
      refine hbase.mono fun k hk ↦ ?_
      cases hsk : s k with
      | base x => exact absurd ⟨x, hsk⟩ hk
      | seq n u => exact ⟨n, u, rfl⟩
    by_cases hconst : ∃ m : ℕ, ∃ᶠ k in atTop, ∃ u : Kn m, s k = .seq m u
    · obtain ⟨m, hm⟩ := hconst
      obtain ⟨φ, hφ, hφ_seq⟩ := Filter.extraction_of_frequently_atTop hm
      choose v hv using hφ_seq
      obtain ⟨v₀, ψ, hψ, hψ_lim⟩ := CompactSpace.tendsto_subseq v
      refine ⟨.seq m v₀, trivial, φ ∘ ψ, hφ.comp hψ, ?_⟩
      have hcomp : s ∘ (φ ∘ ψ) = fun j ↦ GluedSpace.seq m (v (ψ j)) := by ext j; exact hv (ψ j)
      rw [hcomp]
      exact (isometry_gluedSeq α hα β hβ δ hδ m).continuous.continuousAt.tendsto.comp hψ_lim
    · push Not at hconst
      rw [Filter.eventually_atTop] at hev_seq
      obtain ⟨N₀, hN₀⟩ := hev_seq
      let nk : ℕ → ℕ := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).choose
      let uk : ∀ k, Kn (nk k) := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).choose_spec.choose
      have hs_eq : ∀ k, s (k + N₀) = .seq (nk k) (uk k) := fun k ↦
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).choose_spec.choose_spec
      have hnk_tendsto : Tendsto nk atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro M
        have hfin : ∀ᶠ k in atTop, ∀ m < M, ∀ u : Kn m, s k ≠ .seq m u :=
          ((Filter.eventually_all_finset (Finset.range M)).mpr fun m _ ↦ hconst m).mono
            fun k hk m hm ↦ hk m (Finset.mem_range.mpr hm)
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hfin
        refine ⟨N₁, fun k hk ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        exact hN₁ (k + N₀) (hk.trans (Nat.le_add_right k N₀)) (nk k) hlt (uk k) (hs_eq k)
      choose x hx_dist using fun k ↦ happrox (nk k) (uk k)
      obtain ⟨x₀, ψ, hψ, hψ_lim⟩ := CompactSpace.tendsto_subseq x
      let φ : ℕ → ℕ := fun j ↦ ψ j + N₀
      refine ⟨.base x₀, trivial, φ, fun _ _ hij ↦ Nat.add_lt_add_right (hψ hij) N₀, ?_⟩
      have hbase_lim : Tendsto (fun j ↦ GluedSpace.base (Kn := Kn) (x (ψ j))) atTop
          (𝓝 (GluedSpace.base x₀)) :=
        (isometry_gluedBase α hα β hβ δ hδ).continuous.continuousAt.tendsto.comp hψ_lim
      have hdist_lim : Tendsto
          (fun j ↦ dist (s (φ j)) (GluedSpace.base (Kn := Kn) (x (ψ j)))) atTop (𝓝 0) := by
        have hbound0 : Tendsto (fun j ↦ ε (nk (ψ j)) + δ (nk (ψ j))) atTop (𝓝 0) :=
          (by simpa using hε0.add hδ0 : Tendsto (fun m ↦ ε m + δ m) atTop (𝓝 0)).comp
            (hnk_tendsto.comp hψ.tendsto_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound0
          (fun _ ↦ dist_nonneg) fun j ↦ ?_
        have h1 : s (φ j) = .seq (nk (ψ j)) (uk (ψ j)) := hs_eq (ψ j)
        rw [h1, dist_gluedSeq_gluedBase α hα β hβ δ hδ (nk (ψ j)) (uk (ψ j)) (x (ψ j))]
        linarith [hx_dist (ψ j)]
      rw [Metric.tendsto_atTop] at hbase_lim hdist_lim ⊢
      intro η hη
      obtain ⟨J₁, hJ₁⟩ := hdist_lim (η / 2) (half_pos hη)
      obtain ⟨J₂, hJ₂⟩ := hbase_lim (η / 2) (half_pos hη)
      refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
      have h1 := hJ₁ j (le_of_max_le_left hj)
      have h2 := hJ₂ j (le_of_max_le_right hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
      exact (dist_triangle (s (φ j)) (GluedSpace.base (Kn := Kn) (x (ψ j)))
        (GluedSpace.base x₀)).trans_lt (by linarith)

end GluedProps

end GluedAmbient

/-! ### Section 2: Main Ambient Embedding Theorem -/

section MainTheorem

universe u v w

private lemma hausdorffEDist_range_ne_top {X₁ : Type u} {X₂ : Type v} {Z : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    [MetricSpace Z] {ψ₁ : X₁ → Z} {ψ₂ : X₂ → Z} (hψ₁ : Isometry ψ₁) (hψ₂ : Isometry ψ₂) :
    hausdorffEDist (range ψ₁) (range ψ₂) ≠ ⊤ := by
  have hcomp : IsCompact (range ψ₁ ∪ range ψ₂) :=
    (isCompact_range hψ₁.continuous).union (isCompact_range hψ₂.continuous)
  exact ne_top_of_le_ne_top hcomp.isBounded.ediam_ne_top
    (hausdorffEDist_le_ediam (range_nonempty ψ₁) (range_nonempty ψ₂))

private lemma hausdorffDist_le_of_dist_eq_add {X₁ : Type u} {X₂ : Type v} {Z : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    [MetricSpace Z] {ψ₁ : X₁ → Z} {ψ₂ : X₂ → Z} {α : X₁ → Z} {β : X₂ → Z}
    (hα : Isometry α) (hβ : Isometry β) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdist : ∀ u x, dist (ψ₁ u) (ψ₂ x) = dist (α u) (β x) + δ) :
    hausdorffDist (range ψ₁) (range ψ₂) ≤ hausdorffDist (range α) (range β) + δ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfin := hausdorffEDist_range_ne_top hα hβ
  have hlt : hausdorffDist (range α) (range β) < hausdorffDist (range α) (range β) + ε :=
    lt_add_of_pos_right _ hε
  refine hausdorffDist_le_of_mem_dist
    (by linarith [hausdorffDist_nonneg (s := range α) (t := range β)]) ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self u) hlt hfin
    refine ⟨ψ₂ x, mem_range_self x, ?_⟩
    rw [hdist u x]; linarith
  · rintro _ ⟨x, rfl⟩
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self x) hlt hfin
    refine ⟨ψ₁ u, mem_range_self u, ?_⟩
    rw [dist_comm, hdist u x]; linarith

private lemma levyProkhorovDist_le_of_dist_eq_add {X₁ : Type u} {X₂ : Type v} {Z : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ₁ : Measure X₁) [IsFiniteMeasure μ₁] (μ₂ : Measure X₂) [IsFiniteMeasure μ₂]
    {ψ₁ : X₁ → Z} {ψ₂ : X₂ → Z} {α : X₁ → Z} {β : X₂ → Z}
    (hψ₁ : Isometry ψ₁) (hψ₂ : Isometry ψ₂) (hα : Isometry α) (hβ : Isometry β)
    {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ u x, dist (ψ₁ u) (ψ₂ x) = dist (α u) (β x) + δ) :
    levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) ≤
      levyProkhorovDist (μ₁.map α) (μ₂.map β) + δ := by
  have hmα := (hα.continuous.isClosedEmbedding hα.injective).measurableEmbedding
  have hmβ := (hβ.continuous.isClosedEmbedding hβ.injective).measurableEmbedding
  have hed : levyProkhorovEDist (μ₁.map ψ₁) (μ₂.map ψ₂) ≤
      levyProkhorovEDist (μ₁.map α) (μ₂.map β) + ENNReal.ofReal δ := by
    refine levyProkhorovEDist_le_of_forall (μ₁.map ψ₁) (μ₂.map ψ₂)
      (levyProkhorovEDist (μ₁.map α) (μ₂.map β) + ENNReal.ofReal δ) fun ε B hε hε_top hBm ↦ ?_
    let δE : ℝ≥0∞ := ENNReal.ofReal δ
    let ε' : ℝ≥0∞ := ε - δE
    have hδE_le : δE ≤ ε := (le_add_left le_rfl).trans hε.le
    have hε'_gt : levyProkhorovEDist (μ₁.map α) (μ₂.map β) < ε' := by
      rw [lt_tsub_iff_right]; exact hε
    have hε'_real : ε'.toReal + δ = ε.toReal := by
      rw [ENNReal.toReal_sub_of_le hδE_le hε_top.ne, ENNReal.toReal_ofReal hδ.le]; ring
    refine ⟨?_, ?_⟩
    · let A : Set X₁ := ψ₁ ⁻¹' B
      have hB'm : MeasurableSet (α '' A) :=
        hmα.measurableSet_image.mpr (hBm.preimage hψ₁.continuous.measurable)
      have hleft := left_measure_le_of_levyProkhorovEDist_lt hε'_gt hB'm
      rw [Measure.map_apply hα.continuous.measurable hB'm, preimage_image_eq A hα.injective,
        Measure.map_apply hβ.continuous.measurable isOpen_thickening.measurableSet] at hleft
      have hsub : β ⁻¹' thickening ε'.toReal (α '' A) ⊆ ψ₂ ⁻¹' thickening ε.toReal B := by
        intro x hx
        rw [mem_preimage, mem_thickening_iff] at hx ⊢
        obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := hx
        refine ⟨ψ₁ u, hu, ?_⟩
        rw [dist_comm, hdist u x, dist_comm (α u) (β x)]; linarith
      rw [Measure.map_apply hψ₁.continuous.measurable hBm,
        Measure.map_apply hψ₂.continuous.measurable isOpen_thickening.measurableSet]
      exact hleft.trans (add_le_add (measure_mono hsub) tsub_le_self)
    · let C : Set X₂ := ψ₂ ⁻¹' B
      have hB''m : MeasurableSet (β '' C) :=
        hmβ.measurableSet_image.mpr (hBm.preimage hψ₂.continuous.measurable)
      have hright := right_measure_le_of_levyProkhorovEDist_lt hε'_gt hB''m
      rw [Measure.map_apply hβ.continuous.measurable hB''m, preimage_image_eq C hβ.injective,
        Measure.map_apply hα.continuous.measurable isOpen_thickening.measurableSet] at hright
      have hsub : α ⁻¹' thickening ε'.toReal (β '' C) ⊆ ψ₁ ⁻¹' thickening ε.toReal B := by
        intro u hu
        rw [mem_preimage, mem_thickening_iff] at hu ⊢
        obtain ⟨_, ⟨x, hx, rfl⟩, hux⟩ := hu
        refine ⟨ψ₂ x, hx, ?_⟩
        rw [hdist u x]; linarith
      rw [Measure.map_apply hψ₂.continuous.measurable hBm,
        Measure.map_apply hψ₁.continuous.measurable isOpen_thickening.measurableSet]
      exact hright.trans (add_le_add (measure_mono hsub) tsub_le_self)
  have hfin2 := (levyProkhorovEDist_lt_top (μ₁.map α) (μ₂.map β)).ne
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin2, ENNReal.ofReal_ne_top⟩) hed
  rwa [ENNReal.toReal_add hfin2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at hreal

private lemma ambientFuncDist_le_of_dist_eq_add {X₁ : Type u} {X₂ : Type v} {Z : Type*}
    {Y : Type w} [MetricSpace X₁] [CompactSpace X₁] [MetricSpace X₂] [CompactSpace X₂]
    [MetricSpace Z] [PseudoMetricSpace Y] {ψ₁ : X₁ → Z} {ψ₂ : X₂ → Z} {α : X₁ → Z} {β : X₂ → Z}
    (hα : Isometry α) (hβ : Isometry β) (f₁ : X₁ → Y) (f₂ : X₂ → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdist : ∀ u x, dist (ψ₁ u) (ψ₂ x) = dist (α u) (β x) + δ) :
    ambientFuncDist ψ₁ ψ₂ f₁ f₂ ≤ ambientFuncDist α β f₁ f₂ + δ := by
  let S₁ : Set ℝ := {η : ℝ | IsAmbientFuncApprox α β f₁ f₂ η}
  by_cases hne : S₁.Nonempty
  · rw [ambientFuncDist_def (ψ₁ := α) (ψ₂ := β), ← sub_le_iff_le_add]
    refine le_csInf hne fun η hη ↦ ?_
    change IsAmbientFuncApprox α β f₁ f₂ η at hη
    rw [sub_le_iff_le_add]
    refine ambientFuncDist_le_of_isAmbientFuncApprox ?_
    rw [isAmbientFuncApprox_iff] at hη ⊢
    refine ⟨by linarith [hη.1], fun u ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, hw, hz⟩ := hη.2.1 u
      refine ⟨x, ?_, hz.trans (le_add_of_nonneg_right hδ)⟩
      rw [hdist u x]; linarith
    · obtain ⟨u, hw, hz⟩ := hη.2.2 x
      refine ⟨u, ?_, hz.trans (le_add_of_nonneg_right hδ)⟩
      rw [dist_comm] at hw; rw [dist_comm, hdist u x]; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hS₂ : {η : ℝ | IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ η} = ∅ := by
      ext η
      simp only [mem_empty_iff_false, iff_false]
      intro hη
      change IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ η at hη
      rw [isAmbientFuncApprox_iff] at hη
      have hbd : Bornology.IsBounded (range α ∪ range β) :=
        ((isCompact_range hα.continuous).union (isCompact_range hβ.continuous)).isBounded
      obtain ⟨CW, _, hCW⟩ := (Metric.isBounded_iff_exists_ge (0 : ℝ)).mp hbd
      have hmem : max η CW + 1 ∈ S₁ := by
        change IsAmbientFuncApprox α β f₁ f₂ (max η CW + 1)
        rw [isAmbientFuncApprox_iff]
        refine ⟨by linarith [hη.1, le_max_left η CW], fun u ↦ ?_, fun x ↦ ?_⟩
        · obtain ⟨x, _, hz⟩ := hη.2.1 u
          have hW := hCW (mem_union_left _ (mem_range_self u))
            (mem_union_right _ (mem_range_self x))
          exact ⟨x, hW.trans (by linarith [le_max_right η CW]),
            hz.trans (by linarith [le_max_left η CW])⟩
        · obtain ⟨u, _, hz⟩ := hη.2.2 x
          have hW := hCW (mem_union_right _ (mem_range_self x))
            (mem_union_left _ (mem_range_self u))
          exact ⟨u, hW.trans (by linarith [le_max_right η CW]),
            hz.trans (by linarith [le_max_left η CW])⟩
      rw [hne] at hmem; exact hmem
    rw [ambientFuncDist_def, hS₂, Real.sInf_empty]
    exact add_nonneg (ambientFuncDist_nonneg α β f₁ f₂) hδ

/-- **Simultaneous Universal Ambient Embeddings from `rghpfDist` Convergence**:
if a sequence of compact Borel metric-measure-function tuples `(Kn n, μn n, fn n, ρn n)`
converges in `GromovHausdorff.rghpfDist` to `(K, μ, f, ρ)`, then there exist isometric embeddings
`ψ : K → UniversalAmbientSpace` and `ψn n : Kn n → UniversalAmbientSpace` into the single
universal ambient space `ℓ^∞(ℕ, ℝ)` along which the images converge in Hausdorff distance, the
pushforward measures converge in Lévy–Prokhorov distance, the ambient function discrepancies tend
to `0`, and the embedded roots `ψn n (ρn n)` converge to `ψ ρ`. -/
theorem exists_ambientSpace_embedding_of_rghpfDist_tendsto
    {Kn : ℕ → Type u} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type v} {Y : Type w}
    [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    [PseudoMetricSpace Y]
    (μn : ∀ n, Measure (Kn n)) [∀ n, IsFiniteMeasure (μn n)]
    (μ : Measure K) [IsFiniteMeasure μ]
    (fn : ∀ n, Kn n → Y) (ρn : ∀ n, Kn n) (f : K → Y) (ρ : K)
    (hconv : Tendsto (fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ) atTop (𝓝 0)) :
    ∃ (ψ : K → UniversalAmbientSpace) (ψn : ∀ n, Kn n → UniversalAmbientSpace),
      Isometry ψ ∧ (∀ n, Isometry (ψn n)) ∧
      Tendsto (fun n ↦ hausdorffDist (range (ψn n)) (range ψ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ levyProkhorovDist ((μn n).map (ψn n)) (μ.map ψ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ambientFuncDist (ψn n) ψ (fn n) f) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (ψn n (ρn n)) (ψ ρ)) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpair : ∀ n : ℕ, ∃ (αn : Kn n → UniversalAmbientSpace) (βn : K → UniversalAmbientSpace),
      Isometry αn ∧ Isometry βn ∧
        hausdorffDist (range αn) (range βn) + levyProkhorovDist ((μn n).map αn) (μ.map βn) +
          ambientFuncDist αn βn (fn n) f + dist (αn (ρn n)) (βn ρ) <
          rghpfDist (μn n) (fn n) (ρn n) μ f ρ + δ n := by
    intro n
    have hne : {r : ℝ | ∃ (ψ₁ : Kn n → UniversalAmbientSpace) (ψ₂ : K → UniversalAmbientSpace),
        Isometry ψ₁ ∧ Isometry ψ₂ ∧
          hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist ((μn n).map ψ₁) (μ.map ψ₂) +
            ambientFuncDist ψ₁ ψ₂ (fn n) f + dist (ψ₁ (ρn n)) (ψ₂ ρ) = r}.Nonempty := by
      obtain ⟨ψ₁, hψ₁⟩ := exists_isometry_universalAmbientSpace (Kn n)
      obtain ⟨ψ₂, hψ₂⟩ := exists_isometry_universalAmbientSpace K
      exact ⟨_, ψ₁, ψ₂, hψ₁, hψ₂, rfl⟩
    have hlt : rghpfDist (μn n) (fn n) (ρn n) μ f ρ <
        rghpfDist (μn n) (fn n) (ρn n) μ f ρ + δ n := lt_add_of_pos_right _ (hδ n)
    nth_rw 1 [rghpfDist_def] at hlt
    obtain ⟨r, ⟨αn, βn, hαn, hβn, hr⟩, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨αn, βn, hαn, hβn, hr ▸ hrlt⟩
  choose α β hα hβ hcost using hpair
  let ε : ℕ → ℝ := fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ + δ n
  have hε0 : Tendsto ε atTop (𝓝 0) := by simpa using hconv.add hδ0
  have happrox : ∀ n (u : Kn n), ∃ x : K, dist (α n u) (β n x) < ε n := by
    intro n u
    have hH : hausdorffDist (range (α n)) (range (β n)) < ε n := by
      have h1 : 0 ≤ levyProkhorovDist ((μn n).map (α n)) (μ.map (β n)) := ENNReal.toReal_nonneg
      have h2 : 0 ≤ ambientFuncDist (α n) (β n) (fn n) f := ambientFuncDist_nonneg _ _ _ _
      have h3 : 0 ≤ dist (α n (ρn n)) (β n ρ) := dist_nonneg
      linarith [hcost n]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self u) hH
      (hausdorffEDist_range_ne_top (hα n) (hβ n))
    exact ⟨x, hx⟩
  let _instW : MetricSpace (GluedSpace K Kn) := gluedMetricSpace α hα β hβ δ hδ
  have _instCompW : CompactSpace (GluedSpace K Kn) :=
    compactSpace_gluedSpace α hα β hβ δ hδ hδ0 ε hε0 happrox
  obtain ⟨F, hF⟩ := exists_isometry_universalAmbientSpace (GluedSpace K Kn)
  let ψ : K → UniversalAmbientSpace := fun x ↦ F (.base x)
  let ψn : ∀ n, Kn n → UniversalAmbientSpace := fun n u ↦ F (.seq n u)
  have hψ : Isometry ψ := hF.comp (isometry_gluedBase α hα β hβ δ hδ)
  have hψn : ∀ n, Isometry (ψn n) := fun n ↦ hF.comp (isometry_gluedSeq α hα β hβ δ hδ n)
  have hdist : ∀ n (u : Kn n) (x : K), dist (ψn n u) (ψ x) = dist (α n u) (β n x) + δ n :=
    fun n u x ↦ (hF.dist_eq (.seq n u) (.base x)).trans
      (dist_gluedSeq_gluedBase α hα β hβ δ hδ n u x)
  have hupper : Tendsto (fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ + 2 * δ n) atTop (𝓝 0) := by
    simpa using hconv.add (hδ0.const_mul 2)
  have hnn : ∀ n, 0 ≤ hausdorffDist (range (α n)) (range (β n)) ∧
      0 ≤ levyProkhorovDist ((μn n).map (α n)) (μ.map (β n)) ∧
      0 ≤ ambientFuncDist (α n) (β n) (fn n) f ∧ 0 ≤ dist (α n (ρn n)) (β n ρ) := fun n ↦
    ⟨hausdorffDist_nonneg, ENNReal.toReal_nonneg, ambientFuncDist_nonneg _ _ _ _, dist_nonneg⟩
  refine ⟨ψ, ψn, hψ, hψn, ?_, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ hausdorffDist_nonneg) fun n ↦ ?_
    have hH := hausdorffDist_le_of_dist_eq_add (hα n) (hβ n) (hδ n).le (hdist n)
    linarith [hcost n, hnn n]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
    have hLP := levyProkhorovDist_le_of_dist_eq_add (μn n) μ (hψn n) hψ (hα n) (hβ n) (hδ n)
      (hdist n)
    linarith [hcost n, hnn n]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ ambientFuncDist_nonneg _ _ _ _) fun n ↦ ?_
    have hAmb := ambientFuncDist_le_of_dist_eq_add (hα n) (hβ n) (fn n) f (hδ n).le (hdist n)
    linarith [hcost n, hnn n]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    have hR := hdist n (ρn n) ρ
    linarith [hcost n, hnn n]

end MainTheorem

/-! ### Section 3: Non-Degenerate Witness -/

section Witness

private lemma levyProkhorovDist_dirac_le_dist {W : Type*} [MetricSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] (x y : W) :
    levyProkhorovDist (Measure.dirac x) (Measure.dirac y) ≤ dist x y := by
  refine levyProkhorovDist_le_of_forall_le (Measure.dirac x) (Measure.dirac y) dist_nonneg
    fun ε B hε hBm ↦ ?_
  by_cases hx : x ∈ B
  · have hy : y ∈ thickening ε B := mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩
    simp [Measure.dirac_apply' _ hBm, Measure.dirac_apply' _ isOpen_thickening.measurableSet,
      hx, hy]
  · simp [Measure.dirac_apply' _ hBm, hx]

/-- Non-degenerate witness for `exists_ambientSpace_embedding_of_rghpfDist_tendsto`: on the
two-point metric spaces `Kn n := ({0, 1 + 1 / (n + 2)} : Set ℝ)` and `K := ({0, 1} : Set ℝ)`
with nontrivial Dirac measures supported at the non-root points, inclusion maps into `ℝ`, and
roots at `0`, `rghpfDist` converges to `0`, yielding simultaneous isometric embeddings into
`UniversalAmbientSpace` along which images, pushforward measures, function discrepancies, and
roots all converge. -/
private theorem witness_spatialProkhorovEmbedding :
    let Kn : ℕ → Type := fun n ↦ ({0, 1 + 1 / ((n : ℝ) + 2)} : Set ℝ)
    let K : Type := ({0, (1 : ℝ)} : Set ℝ)
    let ρn : ∀ n, Kn n := fun _ ↦ ⟨0, mem_insert 0 _⟩
    let ρ : K := ⟨0, mem_insert 0 _⟩
    let pn : ∀ n, Kn n := fun n ↦ ⟨1 + 1 / ((n : ℝ) + 2), mem_insert_of_mem 0 rfl⟩
    let p : K := ⟨1, mem_insert_of_mem 0 rfl⟩
    let μn : ∀ n, Measure (Kn n) := fun n ↦ Measure.dirac (pn n)
    let μ : Measure K := Measure.dirac p
    let fn : ∀ n, Kn n → ℝ := fun _ x ↦ x.1
    let f : K → ℝ := fun x ↦ x.1
    (∀ n, 1 ≤ diam (univ : Set (Kn n))) ∧ 1 ≤ diam (univ : Set K) ∧
      Tendsto (fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ) atTop (𝓝 0) ∧
      ∃ (ψ : K → UniversalAmbientSpace) (ψn : ∀ n, Kn n → UniversalAmbientSpace),
        Isometry ψ ∧ (∀ n, Isometry (ψn n)) ∧
        Tendsto (fun n ↦ hausdorffDist (range (ψn n)) (range ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ levyProkhorovDist ((μn n).map (ψn n)) (μ.map ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ambientFuncDist (ψn n) ψ (fn n) f) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ dist (ψn n (ρn n)) (ψ ρ)) atTop (𝓝 0) := by
  intro Kn K ρn ρ pn p μn μ fn f
  have hKn_comp : ∀ n, CompactSpace (Kn n) := fun n ↦
    isCompact_iff_compactSpace.mp
      ((Set.finite_singleton (1 + 1 / ((n : ℝ) + 2))).insert 0 |>.isCompact)
  have hK_comp : CompactSpace K :=
    isCompact_iff_compactSpace.mp ((Set.finite_singleton (1 : ℝ)).insert 0 |>.isCompact)
  have hKn_diam : ∀ n, 1 ≤ diam (univ : Set (Kn n)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hd : 1 ≤ dist (ρn n) (pn n) := by
      change 1 ≤ dist (0 : ℝ) (1 + 1 / ((n : ℝ) + 2))
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
      linarith
    exact hd.trans (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
  have hK_diam : 1 ≤ diam (univ : Set K) := by
    have hd : (1 : ℝ) ≤ dist ρ p := by change (1 : ℝ) ≤ dist (0 : ℝ) 1; norm_num
    exact hd.trans (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
  have hconv : Tendsto (fun n ↦ rghpfDist (μn n) (fn n) (ρn n) μ f ρ) atTop (𝓝 0) := by
    let δn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hδn_pos : ∀ n, 0 < δn n := fun n ↦ by positivity
    have hδn0 : Tendsto δn atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [δn]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hδn0.const_mul 3)
      (fun n ↦ rghpfDist_nonneg (μn n) (fn n) (ρn n) μ f ρ) fun n ↦ ?_
    let _ := hKn_comp n
    let _ := hK_comp
    have hr := rghpfDist_le_of_isometry (W := ℝ)
      (Φ₁ := (Subtype.val : Kn n → ℝ)) (Φ₂ := (Subtype.val : K → ℝ))
      isometry_subtype_coe isometry_subtype_coe (μn n) (fn n) (ρn n) μ f ρ
    have hH : hausdorffDist (range (Subtype.val : Kn n → ℝ))
        (range (Subtype.val : K → ℝ)) ≤ δn n := by
      refine hausdorffDist_le_of_mem_dist (hδn_pos n).le ?_ ?_
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        rcases hx with rfl | hx1
        · exact ⟨0, ⟨ρ, rfl⟩, by simp [(hδn_pos n).le]⟩
        · rw [mem_singleton_iff] at hx1
          refine ⟨1, ⟨p, rfl⟩, ?_⟩
          change dist x 1 ≤ δn n
          rw [hx1, Real.dist_eq]
          have hsub : 1 + 1 / ((n : ℝ) + 2) - 1 = δn n := by simp [δn]
          rw [hsub, abs_of_pos (hδn_pos n)]
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        rcases hx with rfl | hx1
        · exact ⟨0, ⟨ρn n, rfl⟩, by simp [(hδn_pos n).le]⟩
        · rw [mem_singleton_iff] at hx1
          refine ⟨1 + δn n, ⟨pn n, rfl⟩, ?_⟩
          change dist x (1 + δn n) ≤ δn n
          rw [hx1, Real.dist_eq]
          have : 1 - (1 + δn n) = -δn n := by ring
          rw [this, abs_neg, abs_of_pos (hδn_pos n)]
    have hLP : levyProkhorovDist ((μn n).map (Subtype.val : Kn n → ℝ))
        (μ.map (Subtype.val : K → ℝ)) ≤ δn n := by
      rw [Measure.map_dirac' continuous_subtype_val.measurable (pn n),
        Measure.map_dirac' continuous_subtype_val.measurable p]
      refine (levyProkhorovDist_dirac_le_dist _ _).trans ?_
      change dist (1 + δn n) 1 ≤ δn n
      rw [Real.dist_eq]
      have : 1 + δn n - 1 = δn n := by ring
      rw [this, abs_of_pos (hδn_pos n)]
    have hAmb : ambientFuncDist (Subtype.val : Kn n → ℝ) (Subtype.val : K → ℝ) (fn n) f ≤
        δn n := by
      refine ambientFuncDist_le_of_isAmbientFuncApprox ?_
      rw [isAmbientFuncApprox_iff]
      refine ⟨hδn_pos n, fun u ↦ ?_, fun x ↦ ?_⟩
      · rcases u.2 with hu0 | hu1
        · refine ⟨ρ, ?_, ?_⟩ <;> simp [fn, f, ρ, hu0, (hδn_pos n).le]
        · rw [mem_singleton_iff] at hu1
          refine ⟨p, ?_, ?_⟩ <;>
            · simp only [fn, f, p, Real.dist_eq, hu1]
              have : 1 + δn n - 1 = δn n := by ring
              rw [this, abs_of_pos (hδn_pos n)]
      · rcases x.2 with hx0 | hx1
        · refine ⟨ρn n, ?_, ?_⟩ <;> simp [fn, f, ρn, hx0, (hδn_pos n).le]
        · rw [mem_singleton_iff] at hx1
          refine ⟨pn n, ?_, ?_⟩ <;>
            · simp only [fn, f, pn, Real.dist_eq, hx1]
              have : 1 - (1 + δn n) = -δn n := by ring
              rw [this, abs_neg, abs_of_pos (hδn_pos n)]
    have hRoot : dist ((Subtype.val : Kn n → ℝ) (ρn n)) ((Subtype.val : K → ℝ) ρ) = 0 := by
      simp [ρn, ρ]
    linarith
  exact ⟨hKn_diam, hK_diam, hconv,
    exists_ambientSpace_embedding_of_rghpfDist_tendsto μn μ fn ρn f ρ hconv⟩

end Witness

end PaperLib.GromovHausdorff
