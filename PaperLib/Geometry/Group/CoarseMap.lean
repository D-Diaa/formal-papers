module

public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Metric Coarse Geometry, Quasi-Isometry Bridges, and Length Spaces

This module develops the metric-specific bridges between `CoarseSpace.ofPseudoMetricSpace` (from
`PaperLib.Topology.Coarse.Maps`), quasi-isometric geometry
(`PaperLib.Topology.MetricSpace.QuasiIsometry`), and length spaces
(`TauCeti.Topology.MetricSpace.Length`) on arbitrary pseudometric spaces (empty or nonempty):

- **Coarse-closeness stability and Lipschitz/quasi-isometry bridges**: preservation of
  quasi-isometric embeddings and quasi-isometries under `CoarseSpace.IsCoarselyClose` (preserving
  the multiplicative constant $L$), bridges from `LipschitzWith`, `AntilipschitzWith`,
  `BiLipschitzWith`, `Isometry`, `IsometryEquiv`, `Metric.IsQuasiIsometricEmbedding`,
  `Metric.IsQuasiIsometry`, and `Metric.IsQuasiIsometric` to the metric coarse morphism hierarchy,
  and `BoundedSpace` invariance under metric coarse embeddings and coarse equivalences.
- **Length spaces**: affine upper growth of bornologous maps out of length spaces and collapse of
  coarse equivalence onto quasi-isometry between length spaces.
- **Concrete `[Nontrivial]` separation witness**: $n^3 \mapsto n^2$ on
  $\{n^3 \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$, which is a coarse embedding for
  `CoarseSpace.ofPseudoMetricSpace` yet not an $(L, C)$-quasi-isometric embedding for any
  $L, C \in \mathbb{R}$.

## Main declarations

- `CoarseSpace.IsCoarselyClose.exists_isQuasiIsometricEmbedding`,
  `CoarseSpace.IsCoarselyClose.exists_isQuasiIsometry`: stability of quasi-isometric embeddings and
  quasi-isometries under metric coarse closeness.
- `LipschitzWith.isBornologous`, `AntilipschitzWith.isCoarselyProper`,
  `BiLipschitzWith.isCoarseMap`, `Metric.IsQuasiIsometricEmbedding.isBornologous`,
  `Metric.IsQuasiIsometricEmbedding.isCoarseEmbedding`,
  `Metric.IsQuasiIsometricEmbedding.isCoarselyProper`,
  `Metric.IsQuasiIsometricEmbedding.isCoarseMap`, `Isometry.isCoarseEmbedding`,
  `Metric.IsQuasiIsometry.isCoarseEquiv`, `IsometryEquiv.isCoarseEquiv`,
  `Metric.IsQuasiIsometric.isCoarselyEquivalent`, `IsometryEquiv.isCoarselyEquivalent`: bridges
  from Lipschitz, isometric, and quasi-isometric maps into `CoarseSpace.ofPseudoMetricSpace`.
- `CoarseSpace.IsCoarseEmbedding.boundedSpace`, `CoarseSpace.IsCoarseEquiv.boundedSpace_iff`,
  `CoarseSpace.IsCoarselyEquivalent.boundedSpace_iff`: bounded-space permanence for metric coarse
  maps.
- `CoarseSpace.IsBornologous.exists_linear_bound_of_isLengthSpace`,
  `CoarseSpace.IsCoarseEquiv.exists_isQuasiIsometry_of_isLengthSpace`,
  `Metric.isCoarselyEquivalent_iff_isQuasiIsometric_of_isLengthSpace`: affine growth and equivalence
  with quasi-isometry on length spaces.
- `Metric.natCubeSet`, `Metric.natCubeToSq`, `Metric.isCoarseEmbedding_natCubeToSq`,
  `Metric.not_isQuasiIsometricEmbedding_natCubeToSq`: separation of coarse embeddings from
  quasi-isometric embeddings on $\{n^3 \mid n \in \mathbb{N}\}$.
-/

@[expose] public section

open Filter Set
open scoped NNReal

/-! ### Coarse-Closeness Stability, Lipschitz/QI Bridges, and Bounded-Space Permanence -/

namespace CoarseSpace

private lemma dist_le_add_two_mul_of_forall_dist_le {X Y : Type*} [PseudoMetricSpace Y]
    {f g : X → Y} {K : ℝ} (hfg : ∀ x : X, dist (f x) (g x) ≤ K) (x x' : X) :
    dist (g x) (g x') ≤ dist (f x) (f x') + 2 * K := by
  have hx : dist (g x) (f x) ≤ K := by rw [dist_comm]; exact hfg x
  linarith [dist_triangle4 (g x) (f x) (f x') (g x'), hfg x']

section MetricBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Stability of quasi-isometric embeddings under `CoarseSpace.IsCoarselyClose` for
`CoarseSpace.ofPseudoMetricSpace`, preserving the multiplicative constant $L$. -/
theorem IsCoarselyClose.exists_isQuasiIsometricEmbedding {L C : ℝ} {f g : X → Y}
    (hfg : @IsCoarselyClose X Y (ofPseudoMetricSpace Y) f g)
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    ∃ C', Metric.IsQuasiIsometricEmbedding L C' g := by
  obtain ⟨K, hK, hd⟩ := isCoarselyClose_ofPseudoMetricSpace_iff.mp hfg
  have hd_symm : ∀ x : X, dist (g x) (f x) ≤ K := fun x ↦ by rw [dist_comm]; exact hd x
  have hC : 0 ≤ C := hf.nonneg
  exact ⟨C + 2 * K, hf.one_le, by positivity, fun x x' ↦
    ⟨by linarith [hf.le_dist x x', dist_le_add_two_mul_of_forall_dist_le hd_symm x x'],
      by linarith [hf.dist_le x x', dist_le_add_two_mul_of_forall_dist_le hd x x']⟩⟩

/-- Stability of quasi-isometries under `CoarseSpace.IsCoarselyClose` for
`CoarseSpace.ofPseudoMetricSpace`, preserving the multiplicative constant $L$. -/
theorem IsCoarselyClose.exists_isQuasiIsometry {L C : ℝ} {f g : X → Y}
    (hfg : @IsCoarselyClose X Y (ofPseudoMetricSpace Y) f g)
    (hf : Metric.IsQuasiIsometry L C f) :
    ∃ C', Metric.IsQuasiIsometry L C' g := by
  obtain ⟨K, hK, hd⟩ := isCoarselyClose_ofPseudoMetricSpace_iff.mp hfg
  have hd_symm : ∀ x : X, dist (g x) (f x) ≤ K := fun x ↦ by rw [dist_comm]; exact hd x
  have hC : 0 ≤ C := hf.1.nonneg
  refine ⟨C + 2 * K, ⟨hf.1.one_le, by positivity, fun x x' ↦
    ⟨by linarith [hf.1.le_dist x x', dist_le_add_two_mul_of_forall_dist_le hd_symm x x'],
      by linarith [hf.1.dist_le x x', dist_le_add_two_mul_of_forall_dist_le hd x x']⟩⟩,
    fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  exact ⟨x, by linarith [dist_triangle (g x) (f x) y, hd_symm x]⟩

/-- Every $K$-Lipschitz map between pseudometric spaces is bornologous for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.LipschitzWith.isBornologous {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    @IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
    ⟨(K : ℝ) * R, mul_nonneg K.coe_nonneg hR, fun x x' hxx' ↦
      (hf.dist_le_mul x x').trans (mul_le_mul_of_nonneg_left hxx' K.coe_nonneg)⟩

/-- Every $K$-antilipschitz map between pseudometric spaces is coarsely proper for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.AntilipschitzWith.isCoarselyProper {K : ℝ≥0} {f : X → Y}
    (hf : AntilipschitzWith K f) :
    @IsCoarselyProper X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  isCoarselyProper_ofPseudoMetricSpace_iff.mpr fun _ hs ↦ hf.isBounded_preimage hs

/-- Every $(K_1, K_2)$-bi-Lipschitz map between pseudometric spaces is a coarse map for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.BiLipschitzWith.isCoarseMap {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) :
    @IsCoarseMap X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  ⟨hf.lipschitzWith.isBornologous, hf.antilipschitzWith.isCoarselyProper⟩

/-- A coarse embedding into a bounded pseudometric space forces the domain to be bounded. -/
theorem IsCoarseEmbedding.boundedSpace {f : X → Y}
    (hf : @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f)
    [BoundedSpace Y] : BoundedSpace X := by
  have huniv : @IsBounded Y (ofPseudoMetricSpace Y) Set.univ :=
    isBounded_ofPseudoMetricSpace_iff.mpr (Bornology.isBounded_univ.mpr ‹BoundedSpace Y›)
  exact Bornology.isBounded_univ.mp <| isBounded_ofPseudoMetricSpace_iff.mp <|
    @IsCoarseEmbedding.isCoarselyProper X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f hf
      Set.univ huniv

/-- A coarse equivalence between pseudometric spaces preserves `BoundedSpace` in both directions. -/
theorem IsCoarseEquiv.boundedSpace_iff {f : X → Y}
    (hf : @IsCoarseEquiv X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    BoundedSpace X ↔ BoundedSpace Y := by
  have hiff := @IsCoarseEquiv.isBounded_univ_iff X Y (ofPseudoMetricSpace X)
    (ofPseudoMetricSpace Y) f hf
  simpa only [isBounded_ofPseudoMetricSpace_iff, Bornology.isBounded_univ] using hiff

/-- Coarsely equivalent pseudometric spaces are simultaneously bounded or unbounded. -/
theorem IsCoarselyEquivalent.boundedSpace_iff
    (h : @IsCoarselyEquivalent X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y)) :
    BoundedSpace X ↔ BoundedSpace Y :=
  let ⟨_, hf⟩ := h; hf.boundedSpace_iff

end MetricBridges

end CoarseSpace

namespace Metric

section QuasiIsometryBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Every $(L, C)$-quasi-isometric embedding is bornologous for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsQuasiIsometricEmbedding.isBornologous {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) :
    @CoarseSpace.IsBornologous X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f := by
  have hL : 0 ≤ L := hf.pos.le; have hC : 0 ≤ C := hf.nonneg
  exact CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
    ⟨L * R + C, by positivity, fun x x' hxx' ↦ by
      linarith [hf.dist_le x x', mul_le_mul_of_nonneg_left hxx' hL]⟩

/-- Every $(L, C)$-quasi-isometric embedding is a coarse embedding for
`CoarseSpace.ofPseudoMetricSpace` with affine control pair $(L^{-1} t - C,\, L t + C)$. -/
theorem IsQuasiIsometricEmbedding.isCoarseEmbedding {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) :
    @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f := by
  have hLpos : 0 < L := hf.pos
  have hLinv_pos : 0 < L⁻¹ := inv_pos.mpr hLpos
  have hlin : Tendsto (fun t : ℝ ↦ L⁻¹ * t) atTop atTop := by
    simpa only [id_eq] using tendsto_id.const_mul_atTop hLinv_pos
  exact CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
    ⟨fun t ↦ L⁻¹ * t - C, fun t ↦ L * t + C,
      fun a b hab ↦ by linarith [mul_le_mul_of_nonneg_left hab hLinv_pos.le],
      fun a b hab ↦ by linarith [mul_le_mul_of_nonneg_left hab hLpos.le],
      by simpa only [sub_eq_add_neg] using Tendsto.atTop_add hlin tendsto_const_nhds,
      fun x x' ↦ ⟨hf.le_dist x x', hf.dist_le x x'⟩⟩

/-- Every $(L, C)$-quasi-isometric embedding is coarsely proper for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsQuasiIsometricEmbedding.isCoarselyProper {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) :
    @CoarseSpace.IsCoarselyProper X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f :=
  @CoarseSpace.IsCoarseEmbedding.isCoarselyProper X Y (CoarseSpace.ofPseudoMetricSpace X)
    (CoarseSpace.ofPseudoMetricSpace Y) f hf.isCoarseEmbedding

/-- Every $(L, C)$-quasi-isometric embedding is a coarse map for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsQuasiIsometricEmbedding.isCoarseMap {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) :
    @CoarseSpace.IsCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f :=
  @CoarseSpace.IsCoarseEmbedding.isCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
    (CoarseSpace.ofPseudoMetricSpace Y) f hf.isCoarseEmbedding

/-- Every isometry between pseudometric spaces is a coarse embedding for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.Isometry.isCoarseEmbedding {f : X → Y} (hf : Isometry f) :
    @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f :=
  hf.isQuasiIsometricEmbedding.isCoarseEmbedding

/-- Every $(L, C)$-quasi-isometry is a coarse equivalence for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsQuasiIsometry.isCoarseEquiv {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f := by
  obtain ⟨g, hg, hfg, hgf⟩ := hf.exists_quasiInverse
  have hL : 0 ≤ L := hf.1.pos.le; have hC : 0 ≤ C := hf.1.nonneg
  exact ⟨hf.1.isBornologous, g, hg.1.isBornologous,
    CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff.mpr ⟨2 * L * C, by positivity, hgf⟩,
    CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff.mpr ⟨C, hC, hfg⟩⟩

/-- Every isometric equivalence between pseudometric spaces is a coarse equivalence for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.IsometryEquiv.isCoarseEquiv (e : X ≃ᵢ Y) :
    @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) e :=
  e.isQuasiIsometry.isCoarseEquiv

/-- Quasi-isometric pseudometric spaces are coarsely equivalent for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsQuasiIsometric.isCoarselyEquivalent (h : IsQuasiIsometric X Y) :
    @CoarseSpace.IsCoarselyEquivalent X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) :=
  let ⟨_, _, f, hf⟩ := h; ⟨f, hf.isCoarseEquiv⟩

/-- Isometric pseudometric spaces are coarsely equivalent for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.IsometryEquiv.isCoarselyEquivalent (e : X ≃ᵢ Y) :
    @CoarseSpace.IsCoarselyEquivalent X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) :=
  e.isQuasiIsometric.isCoarselyEquivalent

end QuasiIsometryBridges

end Metric

/-! ### Coarse Linear Growth and Equivalence with Quasi-Isometry on Length Spaces -/

namespace CoarseSpace

section LengthSpaces

private lemma dist_sample_le_mul_of_step_le {Y : Type*} [PseudoMetricSpace Y]
    (u : ℕ → Y) {S : ℝ} (hS0 : 0 ≤ S) {m : ℕ}
    (hstep : ∀ k < m, dist (u k) (u (k + 1)) ≤ S) :
    ∀ j ≤ m, dist (u 0) (u j) ≤ (j : ℝ) * S
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := dist_sample_le_mul_of_step_le u hS0 hstep j (Nat.le_of_succ_le hj)
    have hlast := hstep j (Nat.lt_of_succ_le hj)
    have ht := dist_triangle (u 0) (u j) (u (j + 1))
    push_cast; linarith

/-- Every bornologous map $f : X \to Y$ out of a length pseudometric space $X$ (for
`CoarseSpace.ofPseudoMetricSpace`) satisfies an affine upper growth bound
$\mathrm{dist}(f(x), f(x')) \le A\,\mathrm{dist}(x, x') + B$ with $A, B \ge 0$. -/
theorem IsBornologous.exists_linear_bound_of_isLengthSpace {X Y : Type*}
    [PseudoMetricSpace X] [TauCeti.IsLengthSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : @IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ x x' : X, dist (f x) (f x') ≤ A * dist x x' + B := by
  classical
  obtain ⟨S, hS0, hS⟩ := isBornologous_ofPseudoMetricSpace_iff.mp hf 1 zero_le_one
  refine ⟨S, hS0, S, hS0, fun x x' ↦ ?_⟩
  let m : ℕ := ⌊dist x x'⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hd_lt_m : dist x x' < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (dist x x')
  have hm_le_d : (m : ℝ) ≤ dist x x' + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (dist_nonneg (x := x) (y := x'))]
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hd_lt_m
  have hBV : BoundedVariationOn γ (Icc 0 1) := (hlen.trans_le le_top).ne
  let L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLm : L ≤ m := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen.le).trans_eq
    (ENNReal.toReal_ofReal hm_pos_real.le)
  let v : ℝ → ℝ := variationOnFromTo γ (Icc 0 1) 0
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hv0 : v 0 = 0 := variationOnFromTo.self γ (Icc 0 1) 0
  have hv1 : v 1 = L := by simp [v, L, variationOnFromTo.eq_of_le γ (Icc 0 1) zero_le_one]
  have hv_cont : ContinuousOn v (Icc 0 1) := fun t ht ↦
    (hBV.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff h0I ht).mpr
      (hγ.continuousOn t ht)
  have hsub_img : Icc 0 L ⊆ v '' Icc 0 1 := by
    simpa only [hv0, hv1] using intermediate_value_Icc zero_le_one hv_cont
  have hval_mem : ∀ {k : ℕ}, k ≤ m → (k : ℝ) / m * L ∈ Icc 0 L := fun hk ↦
    ⟨by positivity,
      mul_le_of_le_one_left hL0 (div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm_pos_real.le)⟩
  let sampleTime : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if k = m then 1
    else if hk : k ≤ m then Classical.choose (hsub_img (hval_mem hk)) else 0
  have ht_mem : ∀ k ≤ m, sampleTime k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
    dsimp only [sampleTime]; split_ifs
    exacts [h0I, right_mem_Icc.mpr zero_le_one, (Classical.choose_spec (hsub_img (hval_mem hk))).1]
  have hv_eq : ∀ k ≤ m, v (sampleTime k) = (k : ℝ) / m * L := by
    intro k hk; dsimp only [sampleTime]; split_ifs with hk0 hkm
    · simp [hk0, hv0]
    · rw [hkm, hv1, div_self hm_pos_real.ne', one_mul]
    · exact (Classical.choose_spec (hsub_img (hval_mem hk))).2
  have hstep : ∀ k < m, dist (f (γ (sampleTime k))) (f (γ (sampleTime (k + 1)))) ≤ S := by
    intro k hk; apply hS
    have hd_var : dist (γ (sampleTime k)) (γ (sampleTime (k + 1))) ≤
        |v (sampleTime k) - v (sampleTime (k + 1))| :=
      hBV.locallyBoundedVariationOn.dist_le_abs_sub_variationOnFromTo
        h0I (ht_mem k hk.le) (ht_mem (k + 1) (Nat.succ_le_of_lt hk))
    rw [hv_eq k hk.le, hv_eq (k + 1) (Nat.succ_le_of_lt hk)] at hd_var
    have hdiff : (k : ℝ) / m * L - ((k + 1 : ℕ) : ℝ) / m * L = -(L / m) := by push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hL0 hm_pos_real.le)] at hd_var
    exact hd_var.trans (div_le_one_of_le₀ hLm hm_pos_real.le)
  have htot := dist_sample_le_mul_of_step_le (fun k ↦ f (γ (sampleTime k))) hS0 hstep m le_rfl
  simp only [sampleTime, ↓reduceIte, hγ.source, hm_pos.ne', hγ.target] at htot
  linarith [mul_le_mul_of_nonneg_right hm_le_d hS0]

/-- Between length pseudometric spaces, every coarse equivalence $f : X \to Y$ (for
`CoarseSpace.ofPseudoMetricSpace`) is an $(L, C)$-quasi-isometry for some $L, C \in \mathbb{R}$. -/
theorem IsCoarseEquiv.exists_isQuasiIsometry_of_isLengthSpace {X Y : Type*}
    [PseudoMetricSpace X] [TauCeti.IsLengthSpace X]
    [PseudoMetricSpace Y] [TauCeti.IsLengthSpace Y] {f : X → Y}
    (hf : @IsCoarseEquiv X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C f := by
  obtain ⟨hf_born, g, hg_born, hgf_close, hfg_close⟩ := hf
  obtain ⟨C₁, hC₁, hgf⟩ := isCoarselyClose_ofPseudoMetricSpace_iff.mp hgf_close
  obtain ⟨C₂, hC₂, hfg⟩ := isCoarselyClose_ofPseudoMetricSpace_iff.mp hfg_close
  obtain ⟨A₁, hA₁, B₁, hB₁, hf_lin⟩ := hf_born.exists_linear_bound_of_isLengthSpace
  obtain ⟨A₂, hA₂, B₂, hB₂, hg_lin⟩ := hg_born.exists_linear_bound_of_isLengthSpace
  let L : ℝ := max 1 (max A₁ A₂)
  let C : ℝ := max B₁ (max (B₂ + 2 * C₁) C₂)
  have hL1 : 1 ≤ L := le_max_left _ _; have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hA₁L : A₁ ≤ L := (le_max_left A₁ A₂).trans (le_max_right _ _)
  have hA₂L : A₂ ≤ L := (le_max_right A₁ A₂).trans (le_max_right _ _)
  have hB₁C : B₁ ≤ C := le_max_left _ _; have hC0 : 0 ≤ C := hB₁.trans hB₁C
  have hB₂C : B₂ + 2 * C₁ ≤ C := (le_max_left _ C₂).trans (le_max_right B₁ _)
  have hC₂C : C₂ ≤ C := (le_max_right (B₂ + 2 * C₁) C₂).trans (le_max_right B₁ _)
  refine ⟨L, C, ⟨hL1, hC0, fun x x' ↦ ⟨?_, ?_⟩⟩, fun y ↦ ⟨g y, ?_⟩⟩
  · have hx : dist x (g (f x)) ≤ C₁ := by
      rw [dist_comm]; simpa only [Function.comp_apply, id_eq] using hgf x
    have hx' : dist (g (f x')) x' ≤ C₁ := by
      simpa only [Function.comp_apply, id_eq] using hgf x'
    have hstep : dist x x' ≤ L * dist (f x) (f x') + C := by
      linarith [dist_triangle4 x (g (f x)) (g (f x')) x', hg_lin (f x) (f x'),
        mul_le_mul_of_nonneg_right hA₂L (dist_nonneg (x := f x) (y := f x'))]
    have hmul_inv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hLpos.le)
    have hLC_le : L⁻¹ * C ≤ C := mul_le_of_le_one_left hC0 (inv_le_one_of_one_le₀ hL1)
    rw [mul_add, inv_mul_cancel_left₀ hLpos.ne'] at hmul_inv
    linarith
  · linarith [hf_lin x x', mul_le_mul_of_nonneg_right hA₁L (dist_nonneg (x := x) (y := x'))]
  · have hy : dist (f (g y)) y ≤ C₂ := by simpa only [Function.comp_apply, id_eq] using hfg y
    exact hy.trans hC₂C

end LengthSpaces

end CoarseSpace

namespace Metric

/-- Two length pseudometric spaces are coarsely equivalent (for
`CoarseSpace.ofPseudoMetricSpace`) if and only if they are quasi-isometric. -/
theorem isCoarselyEquivalent_iff_isQuasiIsometric_of_isLengthSpace (X Y : Type*)
    [PseudoMetricSpace X] [TauCeti.IsLengthSpace X]
    [PseudoMetricSpace Y] [TauCeti.IsLengthSpace Y] :
    @CoarseSpace.IsCoarselyEquivalent X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) ↔ IsQuasiIsometric X Y :=
  ⟨fun ⟨f, hf⟩ ↦
    let ⟨L, C, hqi⟩ := hf.exists_isQuasiIsometry_of_isLengthSpace
    ⟨L, C, f, hqi⟩,
    fun h ↦ h.isCoarselyEquivalent⟩

/-! ### Concrete `[Nontrivial]` Separation Witness -/

section SeparationWitnesses

/-- The cubic subset $\{n^3 \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$. -/
def natCubeSet : Set ℝ := Set.range fun n : ℕ ↦ ((n ^ 3 : ℕ) : ℝ)

theorem natCubeSet_def : natCubeSet = Set.range fun n : ℕ ↦ ((n ^ 3 : ℕ) : ℝ) := rfl

@[grind =]
theorem mem_natCubeSet_iff {x : ℝ} : x ∈ natCubeSet ↔ ∃ n : ℕ, (n : ℝ) ^ 3 = x := by
  simp only [natCubeSet, mem_range, Nat.cast_pow]

/-- `Metric.natCubeSet` is nontrivial ($0 = 0^3$ and $1 = 1^3$ are distinct elements). -/
scoped instance instNontrivialNatCubeSet : Nontrivial natCubeSet :=
  ⟨⟨0, ⟨0, by norm_num⟩⟩, ⟨1, ⟨1, by norm_num⟩⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

private lemma nat_cube_injective : Function.Injective (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  have hstrict : StrictMono (fun n : ℕ ↦ n ^ 3) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_left hab (by decide)
  intro m n hmn
  have hcast : ((m ^ 3 : ℕ) : ℝ) = ((n ^ 3 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow] using hmn
  exact hstrict.injective (Nat.cast_injective hcast)

/-- The map $n^3 \mapsto n^2$ from `Metric.natCubeSet` to $\mathbb{R}$. -/
noncomputable def natCubeToSq (x : natCubeSet) : ℝ :=
  ((Classical.choose (mem_natCubeSet_iff.mp x.2) : ℕ) : ℝ) ^ 2

theorem natCubeToSq_def (x : natCubeSet) :
    natCubeToSq x = ((Classical.choose (mem_natCubeSet_iff.mp x.2) : ℕ) : ℝ) ^ 2 := rfl

/-- Evaluation of `Metric.natCubeToSq` on an element with value $(n : \mathbb{R})^3$. -/
theorem natCubeToSq_eq_of_coe_eq {x : natCubeSet} {n : ℕ} (hx : (x : ℝ) = (n : ℝ) ^ 3) :
    natCubeToSq x = (n : ℝ) ^ 2 := by
  have hspec : ((Classical.choose (mem_natCubeSet_iff.mp x.2) : ℕ) : ℝ) ^ 3 = (x : ℝ) :=
    Classical.choose_spec (mem_natCubeSet_iff.mp x.2)
  rw [natCubeToSq_def, nat_cube_injective (hspec.trans hx)]

@[simp, grind =]
theorem natCubeToSq_mk (n : ℕ) (hn : (n : ℝ) ^ 3 ∈ natCubeSet) :
    natCubeToSq ⟨(n : ℝ) ^ 3, hn⟩ = (n : ℝ) ^ 2 := natCubeToSq_eq_of_coe_eq rfl

private lemma cube_dist_abs_bounds (n m : ℕ) :
    |(m : ℝ) ^ 3 - (n : ℝ) ^ 3| ≤ (|(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) ^ 3 ∧
      |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤ 2 * |(m : ℝ) ^ 3 - (n : ℝ) ^ 3| := by
  wlog hnm : n ≤ m generalizing n m
  · simpa only [abs_sub_comm] using this m n (le_of_not_ge hnm)
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hn0 hnm' 3)),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hn0 hnm' 2))]
  have hm1_step : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hdiff : (1 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by linarith
  constructor
  · have hd3 : (1 : ℝ) ≤ ((m : ℝ) - (n : ℝ)) ^ 3 := one_le_pow₀ hdiff
    have hs3 : (m : ℝ) ^ 3 ≤ ((m : ℝ) + (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hm0 (by linarith) 3
    have hprod := (le_mul_of_one_le_left (by positivity) hd3).trans
      (mul_le_mul_of_nonneg_left hs3 (by positivity))
    linarith [show ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ^ 3 =
      ((m : ℝ) - (n : ℝ)) ^ 3 * ((m : ℝ) + (n : ℝ)) ^ 3 by ring,
      show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]
  · have hmq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
    have hquad :
        (m : ℝ) + (n : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hquad (by linarith : (0 : ℝ) ≤ (m : ℝ) - (n : ℝ))
    linarith [
      show ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ)) =
        (m : ℝ) ^ 2 - (n : ℝ) ^ 2 by ring,
      show ((m : ℝ) - (n : ℝ)) * (2 * ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2)) =
        2 * ((m : ℝ) ^ 3 - (n : ℝ) ^ 3) by ring]

/-- On `Metric.natCubeSet` ($\{n^3 \mid n \in \mathbb{N}\}$), the map $n^3 \mapsto n^2$ is a coarse
embedding into $\mathbb{R}$ for `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarseEmbedding_natCubeToSq :
    @CoarseSpace.IsCoarseEmbedding natCubeSet ℝ (CoarseSpace.ofPseudoMetricSpace natCubeSet)
      (CoarseSpace.ofPseudoMetricSpace ℝ) natCubeToSq := by
  classical
  have hex : ∀ t : ℝ, ∃ k : ℕ, t ≤ (k : ℝ) ^ 3 := fun t ↦
    ⟨⌈t⌉₊, (Nat.le_ceil t).trans
      (by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) ⌈t⌉₊)⟩
  let K : ℝ → ℕ := fun t ↦ Nat.find (hex t)
  let ρ₁ : ℝ → ℝ := fun t ↦ (K t : ℝ)
  have hρ₁_mono : Monotone ρ₁ := fun t₁ t₂ ht ↦
    Nat.cast_le.mpr (Nat.find_min' (hex t₁) (ht.trans (Nat.find_spec (hex t₂))))
  have hρ₁_top : Tendsto ρ₁ atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦
      eventually_atTop.mpr ⟨(⌈M⌉₊ : ℝ) ^ 3 + 1, fun t ht ↦ ?_⟩
    have hKt : t ≤ (K t : ℝ) ^ 3 := Nat.find_spec (hex t)
    have hlt : ⌈M⌉₊ < K t := by
      by_contra! hle
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (K t)) (Nat.cast_le.mpr hle) 3]
    exact (Nat.le_ceil M).trans (Nat.cast_le.mpr hlt.le)
  refine CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
    ⟨ρ₁, fun t ↦ 2 * t, hρ₁_mono, fun _ _ hab ↦ by linarith, hρ₁_top,
      fun u v ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_natCubeSet_iff.mp u.2; obtain ⟨m, hm⟩ := mem_natCubeSet_iff.mp v.2
  rw [show dist u v = |(m : ℝ) ^ 3 - (n : ℝ) ^ 3| by
      rw [Subtype.dist_eq, ← hn, ← hm, Real.dist_eq, abs_sub_comm],
    show dist (natCubeToSq u) (natCubeToSq v) = |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| by
      rw [natCubeToSq_eq_of_coe_eq hn.symm, natCubeToSq_eq_of_coe_eq hm.symm,
        Real.dist_eq, abs_sub_comm]]
  refine ⟨?_, (cube_dist_abs_bounds n m).2⟩
  let z : ℤ := (m : ℤ) ^ (2 : ℕ) - (n : ℤ) ^ (2 : ℕ)
  let d : ℕ := z.natAbs
  have hd_eq : (d : ℝ) = |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
    have hzr : ((d : ℤ) : ℝ) = |(z : ℝ)| := by rw [Int.natCast_natAbs z, Int.cast_abs]
    simpa only [z, Int.cast_natCast, Int.cast_sub, Int.cast_pow] using hzr
  simpa only [ρ₁, ← hd_eq] using
    Nat.cast_le.mpr (Nat.find_min' (hex _) (by rw [hd_eq]; exact (cube_dist_abs_bounds n m).1))

/-- On `Metric.natCubeSet` ($\{n^3 \mid n \in \mathbb{N}\}$), the coarse embedding
$n^3 \mapsto n^2$ is not an $(L, C)$-quasi-isometric embedding for any $L, C \in \mathbb{R}$. -/
theorem not_isQuasiIsometricEmbedding_natCubeToSq :
    ¬ ∃ L C : ℝ, IsQuasiIsometricEmbedding L C natCubeToSq := by
  rintro ⟨L, C, hf⟩
  have hL1 : 1 ≤ L := hf.one_le; have hLpos : 0 < L := hf.pos; have hC0 : 0 ≤ C := hf.nonneg
  let m : ℕ := ⌈L + L * C⌉₊ + 1
  have hm_ge : L + L * C + 1 ≤ (m : ℝ) := by
    have hceil : L + L * C ≤ (⌈L + L * C⌉₊ : ℝ) := Nat.le_ceil _
    simp only [m, Nat.cast_add, Nat.cast_one]; linarith
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by nlinarith : (1 : ℝ) ≤ m)
  have hm_mem : (m : ℝ) ^ 3 ∈ natCubeSet := mem_natCubeSet_iff.mpr ⟨m, rfl⟩
  have h0_mem : ((0 : ℕ) : ℝ) ^ 3 ∈ natCubeSet := mem_natCubeSet_iff.mpr ⟨0, rfl⟩
  let xm : natCubeSet := ⟨(m : ℝ) ^ 3, hm_mem⟩
  let x0 : natCubeSet := ⟨((0 : ℕ) : ℝ) ^ 3, h0_mem⟩
  have hlo := hf.le_dist xm x0
  have hdx : dist xm x0 = (m : ℝ) ^ 3 := by simp [xm, x0, Subtype.dist_eq]
  have hdfx : dist (natCubeToSq xm) (natCubeToSq x0) = (m : ℝ) ^ 2 := by
    rw [natCubeToSq_mk m hm_mem, natCubeToSq_mk 0 h0_mem]; simp
  rw [hdx, hdfx] at hlo
  have hmul : (m : ℝ) ^ 3 - L * C ≤ L * (m : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlo hLpos.le
    rwa [mul_sub, mul_inv_cancel_left₀ hLpos.ne'] at h
  have hm3 : (L + L * C + 1) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    simpa only [show (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 by ring] using
      mul_le_mul_of_nonneg_right hm_ge (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
  have hLC_le : L * C ≤ L * C * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hm_sq
  linarith [show (L + L * C + 1) * (m : ℝ) ^ 2 =
    L * (m : ℝ) ^ 2 + L * C * (m : ℝ) ^ 2 + (m : ℝ) ^ 2 by ring]

end SeparationWitnesses

end Metric

end
