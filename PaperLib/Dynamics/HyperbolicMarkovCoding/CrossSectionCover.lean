module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BracketAlgebra

/-!
# Cross-Section Cover for Uniformly Hyperbolic Flow Sets

Implements Bowen's Lemma 2.3 (1973, Amer. J. Math. 95, 429–460): every uniformly hyperbolic
compact invariant flow set `Λ` admits a finite family of pairwise-disjoint compact transverse
disks `D_k` with uniform minimum return separation time `τD > 0` and concentric inner cores
`coreOpen k ⊆ coreDisk k ⊆ midDisk k ⊆ outerDisk k` whose short flow tubes cover `Λ`.

The concentric radius factor `bracketFac B ≥ 4` ensures that for any `x, y ∈ midDisk k ∩ Λ`,
the local flow bracket `flowBracket P (chartIdx k) (center k) x y` lies strictly inside
`outerDisk k ∩ Λ` with Euclidean coordinate norm at most `rad k / 4`.
-/

namespace Dynamics

open Bundle Manifold
open scoped Topology Manifold ContDiff

section CrossSectionAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Uniform bracket-contraction radius scaling factor `≥ 4`, ensuring that brackets of points in
`midDisk k ∩ Λ` land inside `outerDisk k ∩ Λ` with coordinate norm at most `rad k / 4`. -/
@[expose] public noncomputable def bracketFac
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1}
    (B : FlowBracketParams P) : ℝ :=
  max (4 * B.CbrE * 𝒜.CNorm) (max (4 * B.Cbr) 4)

public lemma four_le_bracketFac
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1}
    (B : FlowBracketParams P) :
    4 ≤ bracketFac B :=
  (le_max_right _ _).trans (le_max_right _ _)

public lemma bracketFac_pos
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1}
    (B : FlowBracketParams P) :
    0 < bracketFac B :=
  lt_of_lt_of_le (by norm_num) (four_le_bracketFac B)

public lemma four_mul_CbrE_mul_CNorm_le_bracketFac
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1}
    (B : FlowBracketParams P) :
    4 * B.CbrE * 𝒜.CNorm ≤ bracketFac B :=
  le_max_left _ _

/-- A finite Bowen family of pairwise-disjoint compact transverse cross-sections covering `Λ`
under short flow tubes, with uniform positive separation time `τD`. -/
public structure CrossSectionFamily
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1}
    (B : FlowBracketParams P) where
  /-- Number of transverse disks in the family. -/
  count : ℕ
  /-- Atlas chart index for each disk center. -/
  chartIdx : Fin count → Fin 𝒜.L
  /-- Center point in `Λ` of each transverse disk. -/
  center : Fin count → M
  /-- Outer Euclidean radius of each transverse disk. -/
  rad : Fin count → ℝ
  /-- Flow-tube covering time scale. -/
  α : ℝ
  /-- Uniform positive minimum return and cross-disk separation time. -/
  τD : ℝ
  center_mem : ∀ k, center k ∈ Λ
  chart_cover : ∀ k, Metric.ball (center k) 𝒜.δAt ⊆ 𝒜.innerSet (chartIdx k)
  rad_pos : ∀ k, 0 < rad k
  rad_le_rBox : ∀ k, rad k ≤ P.rBox / (4 * max P.BCh 1)
  rad_le_br : ∀ k, 𝒜.CNorm * rad k ≤ min (B.ρBrInner / 4) (B.δProj / 4)
  α_pos : 0 < α
  α_le : α ≤ min (1 / 4) (min (B.τBr / 2) (P.rBox / (4 * max P.BCh 1 * max P.BCh 1)))
  τD_pos : 0 < τD
  τD_le : τD ≤ α / 8
  cover : Λ ⊆ ⋃ s ∈ Set.Ioo (-(α / 8)) (α / 8),
    (fun y ↦ φ s y) '' (⋃ k : Fin count,
      transDiskOpen h 𝒜 (chartIdx k) (center k) (rad k / (2 * bracketFac B)))
  return_sep : ∀ k l : Fin count,
    ∀ x ∈ transDisk h 𝒜 (chartIdx k) (center k) (rad k),
    ∀ s : ℝ, |s| ≤ τD →
    φ s x ∈ transDisk h 𝒜 (chartIdx l) (center l) (rad l) → k = l ∧ s = 0

section FamilyDefs

variable {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}

/-- Outer closed transverse disk `D_k` of radius `rad k`. -/
@[expose] public noncomputable def CrossSectionFamily.outerDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) : Set M :=
  transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k)

/-- Middle closed transverse disk of radius `rad k / bracketFac B`, closed under local brackets
into `outerDisk k`. -/
@[expose] public noncomputable def CrossSectionFamily.midDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) : Set M :=
  transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / bracketFac B)

/-- Core closed transverse disk of radius `rad k / (2 * bracketFac B)`. -/
@[expose] public noncomputable def CrossSectionFamily.coreDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) : Set M :=
  transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / (2 * bracketFac B))

/-- Core open transverse disk of radius `rad k / (2 * bracketFac B)`. -/
@[expose] public noncomputable def CrossSectionFamily.coreOpen
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) : Set M :=
  transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / (2 * bracketFac B))

/-- Union of all outer disks. -/
@[expose] public noncomputable def CrossSectionFamily.outerUnion
    (𝒟 : CrossSectionFamily B) : Set M :=
  ⋃ k : Fin 𝒟.count, 𝒟.outerDisk k

/-- Union of all middle disks. -/
@[expose] public noncomputable def CrossSectionFamily.midUnion
    (𝒟 : CrossSectionFamily B) : Set M :=
  ⋃ k : Fin 𝒟.count, 𝒟.midDisk k

/-- Union of all closed core disks. -/
@[expose] public noncomputable def CrossSectionFamily.coreUnion
    (𝒟 : CrossSectionFamily B) : Set M :=
  ⋃ k : Fin 𝒟.count, 𝒟.coreDisk k

/-- Union of all open core disks. -/
@[expose] public noncomputable def CrossSectionFamily.coreOpenUnion
    (𝒟 : CrossSectionFamily B) : Set M :=
  ⋃ k : Fin 𝒟.count, 𝒟.coreOpen k

@[simp] public lemma CrossSectionFamily.outerDisk_eq
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.outerDisk k = transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k) := rfl

@[simp] public lemma CrossSectionFamily.midDisk_eq
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.midDisk k =
      transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / bracketFac B) := rfl

@[simp] public lemma CrossSectionFamily.coreDisk_eq
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.coreDisk k =
      transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / (2 * bracketFac B)) := rfl

@[simp] public lemma CrossSectionFamily.coreOpen_eq
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.coreOpen k =
      transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k)
        (𝒟.rad k / (2 * bracketFac B)) := rfl

public lemma CrossSectionFamily.coreOpen_subset_coreDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.coreOpen k ⊆ 𝒟.coreDisk k :=
  transDiskOpen_subset_transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) _

public lemma CrossSectionFamily.coreDisk_subset_midDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.coreDisk k ⊆ 𝒟.midDisk k := by
  rintro _ ⟨v, ⟨hv0, hvn⟩, rfl⟩
  refine ⟨v, ⟨hv0, hvn.trans ?_⟩, rfl⟩
  have hbf : 0 < bracketFac B := bracketFac_pos B
  have hr : 0 < 𝒟.rad k := 𝒟.rad_pos k
  rw [div_le_div_iff₀ (by positivity) hbf]
  nlinarith

public lemma CrossSectionFamily.midDisk_subset_outerDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.midDisk k ⊆ 𝒟.outerDisk k := by
  rintro _ ⟨v, ⟨hv0, hvn⟩, rfl⟩
  refine ⟨v, ⟨hv0, hvn.trans ?_⟩, rfl⟩
  have hbf : 1 ≤ bracketFac B := le_trans (by norm_num) (four_le_bracketFac B)
  exact div_le_self (𝒟.rad_pos k).le hbf

public lemma CrossSectionFamily.coreOpenUnion_subset_coreUnion
    (𝒟 : CrossSectionFamily B) : 𝒟.coreOpenUnion ⊆ 𝒟.coreUnion :=
  Set.iUnion_mono 𝒟.coreOpen_subset_coreDisk

public lemma CrossSectionFamily.coreUnion_subset_midUnion
    (𝒟 : CrossSectionFamily B) : 𝒟.coreUnion ⊆ 𝒟.midUnion :=
  Set.iUnion_mono 𝒟.coreDisk_subset_midDisk

public lemma CrossSectionFamily.midUnion_subset_outerUnion
    (𝒟 : CrossSectionFamily B) : 𝒟.midUnion ⊆ 𝒟.outerUnion :=
  Set.iUnion_mono 𝒟.midDisk_subset_outerDisk

public lemma CrossSectionFamily.rad_le_rBox_quarter
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.rad k ≤ P.rBox / 4 := by
  have hB1 : 1 ≤ max P.BCh 1 := le_max_right _ _
  refine (𝒟.rad_le_rBox k).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [P.rBox_pos]

public lemma CrossSectionFamily.rad_le_rCh
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.rad k ≤ 𝒜.rCh :=
  (𝒟.rad_le_rBox_quarter k).trans (by linarith [P.rBox_pos, P.rBox_le_rCh])

public lemma CrossSectionFamily.outerDisk_subset_rBox
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.outerDisk k ⊆ transDisk h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (P.rBox / 4) := by
  rintro _ ⟨v, ⟨hv0, hvn⟩, rfl⟩
  exact ⟨v, ⟨hv0, hvn.trans (𝒟.rad_le_rBox_quarter k)⟩, rfl⟩

public lemma CrossSectionFamily.outerDisk_subset_closedBall
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.outerDisk k ⊆ Metric.closedBall (𝒟.center k) (𝒜.CNorm * 𝒟.rad k) :=
  transDisk_subset_closedBall h 𝒜 (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos))
    (𝒟.rad_le_rCh k)

public lemma CrossSectionFamily.dist_center_le_ρBrInner_quarter
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x : M} (hx : x ∈ 𝒟.outerDisk k) :
    dist x (𝒟.center k) ≤ B.ρBrInner / 4 :=
  (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall k hx)).trans
    ((𝒟.rad_le_br k).trans (min_le_left _ _))

public lemma CrossSectionFamily.dist_center_le_ρBrInner
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x : M} (hx : x ∈ 𝒟.outerDisk k) :
    dist x (𝒟.center k) ≤ B.ρBrInner :=
  (𝒟.dist_center_le_ρBrInner_quarter hx).trans (by linarith [B.ρBrInner_pos])

public lemma CrossSectionFamily.dist_center_le_ρBr
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x : M} (hx : x ∈ 𝒟.outerDisk k) :
    dist x (𝒟.center k) ≤ B.ρBr :=
  (𝒟.dist_center_le_ρBrInner hx).trans B.ρBrInner_le

public lemma CrossSectionFamily.mem_ball_δProj_of_mem_outerDisk
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x : M} (hx : x ∈ 𝒟.outerDisk k) :
    x ∈ Metric.ball (𝒟.center k) B.δProj := by
  rw [Metric.mem_ball]
  have h1 := (Metric.mem_closedBall.mp (𝒟.outerDisk_subset_closedBall k hx)).trans
    ((𝒟.rad_le_br k).trans (min_le_right _ _))
  linarith [B.δProj_pos]

public lemma CrossSectionFamily.isCompact_outerDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    IsCompact (𝒟.outerDisk k) :=
  isCompact_transDisk h 𝒜 (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos))
    (𝒟.rad_le_rCh k)

public lemma CrossSectionFamily.isCompact_midDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    IsCompact (𝒟.midDisk k) :=
  isCompact_transDisk h 𝒜 (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos))
    ((div_le_self (𝒟.rad_pos k).le (le_trans (by norm_num) (four_le_bracketFac B))).trans
      (𝒟.rad_le_rCh k))

public lemma CrossSectionFamily.isCompact_coreDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    IsCompact (𝒟.coreDisk k) :=
  isCompact_transDisk h 𝒜 (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos))
    ((div_le_self (𝒟.rad_pos k).le (by linarith [four_le_bracketFac B])).trans
      (𝒟.rad_le_rCh k))

public lemma CrossSectionFamily.isCompact_outerUnion (𝒟 : CrossSectionFamily B) :
    IsCompact 𝒟.outerUnion :=
  isCompact_iUnion 𝒟.isCompact_outerDisk

public lemma CrossSectionFamily.isCompact_midUnion (𝒟 : CrossSectionFamily B) :
    IsCompact 𝒟.midUnion :=
  isCompact_iUnion 𝒟.isCompact_midDisk

public lemma CrossSectionFamily.isCompact_coreUnion (𝒟 : CrossSectionFamily B) :
    IsCompact 𝒟.coreUnion :=
  isCompact_iUnion 𝒟.isCompact_coreDisk

public lemma CrossSectionFamily.pairwise_disjoint
    (𝒟 : CrossSectionFamily B) {k l : Fin 𝒟.count} (hkl : k ≠ l) :
    Disjoint (𝒟.outerDisk k) (𝒟.outerDisk l) := by
  rw [Set.disjoint_left]
  intro x hxk hxl
  have h0 : |0| ≤ 𝒟.τD := by rw [abs_zero]; exact 𝒟.τD_pos.le
  have hφ0 : φ 0 x ∈ 𝒟.outerDisk l := by rwa [h.1.zero_apply]
  exact hkl (𝒟.return_sep k l x hxk 0 h0 hφ0).1

public lemma CrossSectionFamily.eq_of_mem_outerDisk
    (𝒟 : CrossSectionFamily B) {k l : Fin 𝒟.count} {x : M}
    (hxk : x ∈ 𝒟.outerDisk k) (hxl : x ∈ 𝒟.outerDisk l) : k = l := by
  by_contra hkl
  exact Set.disjoint_left.mp (𝒟.pairwise_disjoint hkl) hxk hxl

public lemma CrossSectionFamily.tauD_lt_of_flow_mem_outerUnion
    (𝒟 : CrossSectionFamily B) {x : M} {s : ℝ}
    (hx : x ∈ 𝒟.outerUnion) (hφx : φ s x ∈ 𝒟.outerUnion) (hs : s ≠ 0) :
    𝒟.τD < |s| := by
  by_contra hle
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨l, hφxl⟩ := Set.mem_iUnion.mp hφx
  exact hs (𝒟.return_sep k l x hxk s (not_lt.mp hle) hφxl).2

public lemma CrossSectionFamily.flowBracket_mem_outerDisk_of_mem_midDisk
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x y : M}
    (hxΛ : x ∈ Λ) (hyΛ : y ∈ Λ)
    (hx : x ∈ 𝒟.midDisk k) (hy : y ∈ 𝒟.midDisk k) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ 𝒟.outerDisk k ∩ Λ ∧
    ‖flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y‖ ≤ 𝒟.rad k / 4 := by
  have hp_in : 𝒟.center k ∈ 𝒜.innerSet (𝒟.chartIdx k) :=
    𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _ hp_in)
  have hrad_mid : 𝒟.rad k / bracketFac B ≤ 𝒜.rCh :=
    (div_le_self (𝒟.rad_pos k).le (le_trans (by norm_num) (four_le_bracketFac B))).trans
      (𝒟.rad_le_rCh k)
  have hdx : dist x (𝒟.center k) ≤ 𝒜.CNorm * (𝒟.rad k / bracketFac B) :=
    Metric.mem_closedBall.mp (transDisk_subset_closedBall h 𝒜 hp_in hrad_mid hx)
  have hdy : dist y (𝒟.center k) ≤ 𝒜.CNorm * (𝒟.rad k / bracketFac B) :=
    Metric.mem_closedBall.mp (transDisk_subset_closedBall h 𝒜 hp_in hrad_mid hy)
  have hbm := B.bracket_mem (𝒟.center_mem k) (𝒟.chart_cover k) hxΛ hyΛ
    (𝒟.dist_center_le_ρBr (𝒟.midDisk_subset_outerDisk k hx))
    (𝒟.dist_center_le_ρBr (𝒟.midDisk_subset_outerDisk k hy))
  have hbf_pos : 0 < bracketFac B := bracketFac_pos B
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hnorm :
      ‖flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y‖ ≤ 𝒟.rad k / 4 := by
    calc ‖flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y‖
        ≤ B.CbrE * max (dist x (𝒟.center k)) (dist y (𝒟.center k)) := hbm.2.2.1
      _ ≤ B.CbrE * (𝒜.CNorm * (𝒟.rad k / bracketFac B)) :=
          mul_le_mul_of_nonneg_left (max_le hdx hdy) B.CbrE_pos.le
      _ = (4 * B.CbrE * 𝒜.CNorm / bracketFac B) * (𝒟.rad k / 4) := by ring
      _ ≤ 1 * (𝒟.rad k / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith [𝒟.rad_pos k])
          exact (div_le_one hbf_pos).mpr (four_mul_CbrE_mul_CNorm_le_bracketFac B)
      _ = 𝒟.rad k / 4 := one_mul _
  have htf0 : chartTimeForm h 𝒜 (𝒟.chartIdx k) (𝒟.center k)
      (flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y) = 0 := by
    have hmem := hbm.2.1
    rw [mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src] at hmem
    obtain ⟨v, hv0, hvn, hfv⟩ := hmem
    have hbc : ‖flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y‖ ≤ P.rBox / 4 :=
      hnorm.trans (by linarith [𝒟.rad_le_rBox_quarter k, 𝒟.rad_pos k])
    have hcb_bc : flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y ∈
        Metric.closedBall (0 : E) P.rBox := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [P.rBox_pos]
    have hcb_v : v ∈ Metric.closedBall (0 : E) P.rBox := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [P.rBox_pos]
    have hbox := P.flowBox_params (𝒟.chartIdx k) (𝒟.center k) (𝒟.center_mem k)
      (𝒜.innerSet_sub_midSet _ hp_in)
    have hfwd := (banach_forward_bounds (fun w hw ↦ (hbox w hw).2.1)
      (fun w hw ↦ (hbox w hw).2.2) hcb_bc hcb_v).2.1
    have hceq : flowBoxChart h 𝒜 (𝒟.chartIdx k) (𝒟.center k)
        (flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y) =
        flowBoxChart h 𝒜 (𝒟.chartIdx k) (𝒟.center k) v :=
      congrArg (𝒜.chart (𝒟.chartIdx k)) hfv.symm
    rw [hceq, sub_self, norm_zero] at hfwd
    have h1m : 0 < 1 - P.ηBox := by linarith [P.ηBox_le]
    have hzero : ‖flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y - v‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hfwd h1m) (norm_nonneg _)
    have heq_v : flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y = v :=
      sub_eq_zero.mp (norm_eq_zero.mp hzero)
    rwa [heq_v]
  refine ⟨⟨?_, hbm.1⟩, hnorm⟩
  rw [𝒟.outerDisk_eq, mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src]
  exact ⟨flowBracketCoord P (𝒟.chartIdx k) (𝒟.center k) x y, htf0,
    hnorm.trans (by linarith [𝒟.rad_pos k]), rfl⟩

public lemma CrossSectionFamily.exists_forward_hit_coreOpen
    (𝒟 : CrossSectionFamily B) {x : M} (hx : x ∈ Λ) :
    ∃ t ∈ Set.Ioo (𝒟.α / 8) (3 * 𝒟.α / 8), φ t x ∈ 𝒟.coreOpenUnion ∩ Λ := by
  have hmem := 𝒟.cover (h.mem_of_flow (𝒟.α / 4) hx)
  obtain ⟨s, hs, y, hy, hxy⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨𝒟.α / 4 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, h.mem_of_flow _ hx⟩
  have heq : φ (𝒟.α / 4 - s) x = y := by
    rw [sub_eq_add_neg, add_comm, h.1.add_apply, ← hxy, ← h.1.add_apply, neg_add_cancel,
      h.1.zero_apply]
  rw [heq]
  exact hy

public lemma CrossSectionFamily.exists_backward_hit_coreOpen
    (𝒟 : CrossSectionFamily B) {x : M} (hx : x ∈ Λ) :
    ∃ t ∈ Set.Ioo (𝒟.α / 8) (3 * 𝒟.α / 8), φ (-t) x ∈ 𝒟.coreOpenUnion ∩ Λ := by
  have hmem := 𝒟.cover (h.mem_of_flow (-(𝒟.α / 4)) hx)
  obtain ⟨s, hs, y, hy, hxy⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨𝒟.α / 4 + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_, h.mem_of_flow _ hx⟩
  have heq : φ (-(𝒟.α / 4 + s)) x = y := by
    rw [show -(𝒟.α / 4 + s) = -s + -(𝒟.α / 4) by ring, h.1.add_apply, ← hxy,
      ← h.1.add_apply,
      neg_add_cancel, h.1.zero_apply]
  rw [heq]
  exact hy

public lemma CrossSectionFamily.exists_disk_sep_dist (𝒟 : CrossSectionFamily B) :
    ∃ δDisk : ℝ, 0 < δDisk ∧ ∀ k l : Fin 𝒟.count, k ≠ l →
      ∀ x ∈ 𝒟.outerDisk k, ∀ y ∈ 𝒟.outerDisk l, δDisk ≤ dist x y := by
  classical
  let pairDist : Fin 𝒟.count × Fin 𝒟.count → ℝ := fun kl ↦
    if hkl : kl.1 ≠ kl.2 ∧ (𝒟.outerDisk kl.1 ×ˢ 𝒟.outerDisk kl.2).Nonempty then
      sInf ((fun p : M × M ↦ dist p.1 p.2) '' (𝒟.outerDisk kl.1 ×ˢ 𝒟.outerDisk kl.2))
    else 1
  have hpd_pos : ∀ kl : Fin 𝒟.count × Fin 𝒟.count, 0 < pairDist kl := by
    intro kl
    dsimp only [pairDist]
    split_ifs with hkl
    · have hcomp : IsCompact (𝒟.outerDisk kl.1 ×ˢ 𝒟.outerDisk kl.2) :=
        (𝒟.isCompact_outerDisk kl.1).prod (𝒟.isCompact_outerDisk kl.2)
      obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hkl.2 continuous_dist.continuousOn
      have hpos : 0 < dist p.1 p.2 := dist_pos.mpr fun heq ↦
        Set.disjoint_left.mp (𝒟.pairwise_disjoint hkl.1) hp.1 (heq ▸ hp.2)
      have hle : dist p.1 p.2 ≤
          sInf ((fun q : M × M ↦ dist q.1 q.2) ''
            (𝒟.outerDisk kl.1 ×ˢ 𝒟.outerDisk kl.2)) :=
        le_csInf (hkl.2.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)
      exact hpos.trans_le hle
    · exact zero_lt_one
  let S : Finset ℝ := insert 1 (Finset.univ.image pairDist)
  have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let δDisk : ℝ := S.min' hSne
  have hδ_pos : 0 < δDisk := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨kl, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hpd_pos kl
  refine ⟨δDisk, hδ_pos, fun k l hkl x hx y hy ↦ ?_⟩
  have hne : (𝒟.outerDisk k ×ˢ 𝒟.outerDisk l).Nonempty := ⟨(x, y), hx, hy⟩
  have hmem_S : pairDist (k, l) ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem pairDist (Finset.mem_univ _))
  have hδ_le : δDisk ≤ pairDist (k, l) := Finset.min'_le S _ hmem_S
  have hpd_eq : pairDist (k, l) =
      sInf ((fun q : M × M ↦ dist q.1 q.2) '' (𝒟.outerDisk k ×ˢ 𝒟.outerDisk l)) := by
    dsimp only [pairDist]
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hkl, hne⟩ hcond
  have hbd :
      BddBelow ((fun q : M × M ↦ dist q.1 q.2) '' (𝒟.outerDisk k ×ˢ 𝒟.outerDisk l)) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact dist_nonneg⟩
  exact hδ_le.trans (hpd_eq ▸ csInf_le hbd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

end FamilyDefs

end CrossSectionAPI

section CrossSectionExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Valid transverse disk specification used during iterative construction. -/
private structure DiskSpec
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (P : FlowShadowingParams h 𝒜 1 1)
    (B : FlowBracketParams P) where
  chartIdx : Fin 𝒜.L
  center : M
  rad : ℝ
  center_mem : center ∈ Λ
  chart_cover : Metric.ball center 𝒜.δAt ⊆ 𝒜.innerSet chartIdx
  rad_pos : 0 < rad
  rad_le_rBox : rad ≤ P.rBox / (4 * max P.BCh 1)
  rad_le_br : 𝒜.CNorm * rad ≤ min (B.ρBrInner / 4) (B.δProj / 4)

private noncomputable def DiskSpec.outer
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) : Set M :=
  transDisk h 𝒜 d.chartIdx d.center d.rad

private noncomputable def DiskSpec.coreOpen
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) : Set M :=
  transDiskOpen h 𝒜 d.chartIdx d.center (d.rad / (2 * bracketFac B))

private lemma DiskSpec.rad_le_rBox_quarter
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) : d.rad ≤ P.rBox / 4 := by
  have hB1 : 1 ≤ max P.BCh 1 := le_max_right _ _
  refine d.rad_le_rBox.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [P.rBox_pos]

private lemma DiskSpec.rad_le_rCh
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) : d.rad ≤ 𝒜.rCh :=
  d.rad_le_rBox_quarter.trans (by linarith [P.rBox_pos, P.rBox_le_rCh])

private lemma DiskSpec.outer_subset_rBox
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) :
    d.outer ⊆ transDisk h 𝒜 d.chartIdx d.center (P.rBox / 4) := by
  rintro _ ⟨v, ⟨hv0, hvn⟩, rfl⟩
  exact ⟨v, ⟨hv0, hvn.trans d.rad_le_rBox_quarter⟩, rfl⟩

private lemma DiskSpec.outer_subset_closedBall
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) :
    d.outer ⊆ Metric.closedBall d.center (𝒜.CNorm * d.rad) :=
  transDisk_subset_closedBall h 𝒜 (d.chart_cover (Metric.mem_ball_self 𝒜.δAt_pos))
    d.rad_le_rCh

private lemma DiskSpec.isCompact_outer
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (d : DiskSpec h 𝒜 P B) : IsCompact d.outer :=
  isCompact_transDisk h 𝒜 (d.chart_cover (Metric.mem_ball_self 𝒜.δAt_pos)) d.rad_le_rCh

/-- Local projection of a nearby point `y` along a flow shift `tz` into a disk's `coreOpen`. -/
private lemma mem_coreOpen_tube_of_close
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    {d : DiskSpec h 𝒜 P B} {y : M} {tz ε : ℝ}
    (htz : tz ∈ Set.Ico (0 : ℝ) (ε / 2))
    (hd_lt : dist (φ tz y) d.center < B.δProj)
    (hdc : (2 * P.BCh / 𝒜.cDist) * dist (φ tz y) d.center < d.rad / (2 * bracketFac B))
    (htm : (2 * P.BCh / 𝒜.cDist) * dist (φ tz y) d.center < ε / 4) :
    ∃ s ∈ Set.Ioo (-(3 * ε / 4)) (3 * ε / 4), ∃ w ∈ d.coreOpen, φ s w = y := by
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq_src : d.center ∈ (𝒜.chart d.chartIdx).source :=
    𝒜.midSet_sub_source d.chartIdx
      (𝒜.innerSet_sub_midSet d.chartIdx (d.chart_cover (Metric.mem_ball_self 𝒜.δAt_pos)))
  have hball_y : φ tz y ∈
      Metric.ball d.center (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq, Metric.mem_ball]; exact hd_lt
  have hball_q : d.center ∈
      Metric.ball d.center (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    rw [← B.δProj_eq]; exact Metric.mem_ball_self B.δProj_pos
  have hΩ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le d.chart_cover hball_y
  have hfp := (flowBoxDomain_props P d.center_mem d.chart_cover).1 _ hΩ
  have hlip := projToDisk_lipschitz_on_ball P d.center_mem d.chart_cover hball_y hball_q
  have hr4 : (0 : ℝ) ≤ P.rBox / 4 := div_nonneg P.rBox_pos.le (by norm_num)
  have hr4B : (0 : ℝ) ≤ P.rBox / (4 * max P.BCh 1) :=
    div_nonneg P.rBox_pos.le (mul_nonneg (by norm_num) hB1_pos.le)
  have h0 := projToDisk_flow_flowBox P d.center_mem d.chart_cover (v := 0) (by simp)
    (by simpa using hr4) (s := 0) (by simpa using hr4B)
  rw [h.1.zero_apply, flowBox_zero h 𝒜 hq_src] at h0
  rw [h0.1, sub_zero, h0.2.1, neg_zero, sub_zero] at hlip
  let τ := timeToDisk h 𝒜 P.rBox d.chartIdx d.center (φ tz y)
  let w := projToDisk h 𝒜 P.rBox d.chartIdx d.center (φ tz y)
  have htm_lt : |τ| < ε / 4 := hlip.2.1.trans_lt htm
  have h1 := abs_lt.mp htm_lt
  refine ⟨-(tz + τ), ⟨by linarith [htz.2, h1.2], by linarith [htz.1, h1.1]⟩, w, ?_, ?_⟩
  · dsimp only [DiskSpec.coreOpen]
    rw [mem_transDiskOpen_iff_flowBox h 𝒜 d.center_mem hq_src]
    exact ⟨diskCoord h 𝒜 P.rBox d.chartIdx d.center (φ tz y),
      hfp.1, hlip.1.trans_lt hdc, rfl⟩
  · dsimp only [w, τ]
    rw [← hfp.2.2.2, ← h.1.add_apply, ← h.1.add_apply,
      show -(tz + timeToDisk h 𝒜 P.rBox d.chartIdx d.center (φ tz y)) +
        timeToDisk h 𝒜 P.rBox d.chartIdx d.center (φ tz y) + tz = 0 by ring,
      h.1.zero_apply]

/-- Pigeonhole slot lemma: among `L.length + 1` time-separated shifts of `x ∈ Λ`, at least one
produces a small disk disjoint from every disk in `L`. -/
private lemma exists_disjoint_slot_of_list
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    (L : List (DiskSpec h 𝒜 P B))
    {ε Δt ηu rNew : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (1 / 4) (P.rBox / (4 * max P.BCh 1)))
    (hΔt_pos : 0 < Δt)
    (hηu : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Λ ∪ ⋃ d ∈ L, d.outer),
      ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Λ ∪ ⋃ d ∈ L, d.outer),
      dist p q < ηu → dist (φ p.1 p.2) (φ q.1 q.2) < Δt / (4 * (2 * P.BCh / 𝒜.cDist)))
    (hprior_rad : 𝒜.CNorm * rNew < min ηu (Δt / (4 * (2 * P.BCh / 𝒜.cDist))))
    (mkDisk : (y : M) → y ∈ Λ → DiskSpec h 𝒜 P B)
    (hmk_rad : ∀ y hy, (mkDisk y hy).center = y ∧ (mkDisk y hy).rad = rNew)
    (ts : Fin (L.length + 1) → ℝ)
    (hts_mem : ∀ s, ts s ∈ Set.Ico (0 : ℝ) (ε / 2))
    (hts_sep : ∀ s₁ s₂, s₁ ≠ s₂ → Δt ≤ |ts s₁ - ts s₂|)
    {x : M} (hx : x ∈ Λ) :
    ∃ slot : Fin (L.length + 1), ∀ dk ∈ L,
      Disjoint dk.outer (mkDisk (φ (ts slot) x) (h.mem_of_flow _ hx)).outer := by
  let Cproj : ℝ := 2 * P.BCh / 𝒜.cDist
  have hCproj_pos : 0 < Cproj := by positivity [P.BCh_pos, 𝒜.cDist_pos]
  let Kprior : Set M := Λ ∪ ⋃ d ∈ L, d.outer
  by_contra hall
  have hhit : ∀ slot : Fin (L.length + 1), ∃ j : Fin L.length,
      ¬Disjoint (L[j]).outer (mkDisk (φ (ts slot) x) (h.mem_of_flow _ hx)).outer := by
    intro slot
    have h1 : ∃ dk ∈ L, ¬Disjoint dk.outer
        (mkDisk (φ (ts slot) x) (h.mem_of_flow _ hx)).outer := by
      by_contra hnone
      exact hall ⟨slot, fun dk hdk ↦ by by_contra hnd; exact hnone ⟨dk, hdk, hnd⟩⟩
    obtain ⟨dk, hdk, hnd⟩ := h1
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hdk
    exact ⟨j, hnd⟩
  choose f hf using hhit
  have hcard : Fintype.card (Fin L.length) < Fintype.card (Fin (L.length + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨s₁, s₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let dk := L[f s₁]
  have hdk_mem : dk ∈ L := List.get_mem L (f s₁)
  have hnd₁ := hf s₁
  have hnd₂ := hfeq ▸ hf s₂
  rw [Set.not_disjoint_iff] at hnd₁ hnd₂
  obtain ⟨w₁, hw₁_dk, hw₁_new⟩ := hnd₁
  obtain ⟨w₂, hw₂_dk, hw₂_new⟩ := hnd₂
  let t₁ := ts s₁
  let t₂ := ts s₂
  have ht₁ := hts_mem s₁
  have ht₂ := hts_mem s₂
  have hΔ : Δt ≤ |t₂ - t₁| := hts_sep s₂ s₁ hne.symm
  have hts_abs : |t₂ - t₁| ≤ P.rBox / (4 * max P.BCh 1) := by
    have h1 : |t₂ - t₁| ≤ ε / 2 := abs_sub_le_iff.mpr ⟨by linarith [ht₁.1, ht₂.2],
      by linarith [ht₂.1, ht₁.2]⟩
    exact h1.trans ((half_le_self hε_pos.le).trans (hε_le.trans (min_le_right _ _)))
  have hts_icc : t₂ - t₁ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : |t₂ - t₁| ≤ ε / 2 := abs_sub_le_iff.mpr ⟨by linarith [ht₁.1, ht₂.2],
      by linarith [ht₂.1, ht₁.2]⟩
    exact abs_le.mp (h1.trans (by linarith [hε_le.trans (min_le_left _ _), hε_pos]))
  have hdw₁ : dist w₁ (φ t₁ x) < min ηu (Δt / (4 * Cproj)) := by
    have hcb := Metric.mem_closedBall.mp ((mkDisk _ _).outer_subset_closedBall hw₁_new)
    rw [(hmk_rad _ _).1, (hmk_rad _ _).2] at hcb
    exact hcb.trans_lt hprior_rad
  have hdw₂ : dist w₂ (φ t₂ x) < min ηu (Δt / (4 * Cproj)) := by
    have hcb := Metric.mem_closedBall.mp ((mkDisk _ _).outer_subset_closedBall hw₂_new)
    rw [(hmk_rad _ _).1, (hmk_rad _ _).2] at hcb
    exact hcb.trans_lt hprior_rad
  have hw₁_Kp : w₁ ∈ Kprior := Or.inr (Set.mem_iUnion₂.mpr ⟨dk, hdk_mem, hw₁_dk⟩)
  have hq₁_Kp : φ t₁ x ∈ Kprior := Or.inl (h.mem_of_flow t₁ hx)
  have hdist_pair : dist ((t₂ - t₁, w₁) : ℝ × M) (t₂ - t₁, φ t₁ x) < ηu := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hdw₁.trans_le (min_le_left _ _)
  have hφ_close : dist (φ (t₂ - t₁) w₁) (φ t₂ x) < Δt / (4 * Cproj) := by
    have h1 := hηu (t₂ - t₁, w₁) ⟨hts_icc, hw₁_Kp⟩ (t₂ - t₁, φ t₁ x)
      ⟨hts_icc, hq₁_Kp⟩ hdist_pair
    have h2 : φ (t₂ - t₁) (φ t₁ x) = φ t₂ x := by rw [← h.1.add_apply, sub_add_cancel]
    dsimp only at h1; rwa [h2] at h1
  have hdist_w : dist (φ (t₂ - t₁) w₁) w₂ < Δt / (2 * Cproj) := by
    calc dist (φ (t₂ - t₁) w₁) w₂
        ≤ dist (φ (t₂ - t₁) w₁) (φ t₂ x) + dist (φ t₂ x) w₂ := dist_triangle _ _ _
      _ < Δt / (4 * Cproj) + Δt / (4 * Cproj) := by
          rw [dist_comm (φ t₂ x) w₂]
          exact add_lt_add hφ_close (hdw₂.trans_le (min_le_right _ _))
      _ = Δt / (2 * Cproj) := by ring
  have hshift := (dist_on_transDisk_le_of_flow_shift P dk.center_mem dk.chart_cover
    (dk.outer_subset_rBox hw₂_dk) (dk.outer_subset_rBox hw₁_dk) hts_abs).1
  have hlt : |t₂ - t₁| < Δt / 2 := by
    calc |t₂ - t₁| ≤ Cproj * dist (φ (t₂ - t₁) w₁) w₂ := hshift
      _ < Cproj * (Δt / (2 * Cproj)) := mul_lt_mul_of_pos_left hdist_w hCproj_pos
      _ = (Cproj / Cproj) * (Δt / 2) := by ring
      _ = Δt / 2 := by rw [div_self hCproj_pos.ne', one_mul]
  linarith

/-- Inductive Bowen Lemma 2.3 extension step: given a pairwise-disjoint list `L` of valid disks
and a local slice `transDisk a₀ p₀ r₀ ∩ Λ`, append a finite list `Lnew` of valid disks
pairwise disjoint from each other and from `L`, whose `(-3ε/4, 3ε/4)` core-open flow tubes cover
`transDisk a₀ p₀ r₀ ∩ Λ`. -/
private lemma extend_diskList
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} (B : FlowBracketParams P)
    (L : List (DiskSpec h 𝒜 P B))
    (hL : L.Pairwise fun d₁ d₂ ↦ Disjoint d₁.outer d₂.outer)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (1 / 4) (P.rBox / (4 * max P.BCh 1)))
    {a₀ : Fin 𝒜.L} {p₀ : M} (hp₀ : p₀ ∈ Λ)
    (ha₀ : Metric.ball p₀ 𝒜.δAt ⊆ 𝒜.innerSet a₀)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_rBox : r₀ ≤ P.rBox / (4 * max P.BCh 1)) :
    ∃ Lnew : List (DiskSpec h 𝒜 P B),
      (L ++ Lnew).Pairwise (fun d₁ d₂ ↦ Disjoint d₁.outer d₂.outer) ∧
      transDisk h 𝒜 a₀ p₀ r₀ ∩ Λ ⊆
        ⋃ s ∈ Set.Ioo (-(3 * ε / 4)) (3 * ε / 4),
          (fun y ↦ φ s y) '' (⋃ d ∈ Lnew, d.coreOpen) := by
  classical
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hp₀_in : p₀ ∈ 𝒜.innerSet a₀ := ha₀ (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp₀_mid : p₀ ∈ 𝒜.midSet a₀ := 𝒜.innerSet_sub_midSet a₀ hp₀_in
  have hp₀_src : p₀ ∈ (𝒜.chart a₀).source := 𝒜.midSet_sub_source a₀ hp₀_mid
  have hr₀_q : r₀ ≤ P.rBox / 4 := by
    refine hr₀_rBox.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [P.rBox_pos, le_max_right P.BCh 1]
  have hr₀_rCh : r₀ ≤ 𝒜.rCh := hr₀_q.trans (by linarith [P.rBox_pos, P.rBox_le_rCh])
  -- Coordinate isomorphism on the transverse hyperplane `H`.
  let H : Submodule ℝ E := LinearMap.ker (chartTimeForm h 𝒜 a₀ p₀).toLinearMap
  let d : ℕ := Module.finrank ℝ H
  let e : H ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ H).equivFun.toContinuousLinearEquiv
  let Ke : ℝ := max ‖(e : H →L[ℝ] (Fin d → ℝ))‖ 1
  let Ks : ℝ := max ‖(e.symm : (Fin d → ℝ) →L[ℝ] H)‖ 1
  have hKe_pos : 0 < Ke := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKs_pos : 0 < Ks := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCproj_pos : 0 < 2 * P.BCh / 𝒜.cDist := by positivity [P.BCh_pos, 𝒜.cDist_pos]
  let Cproj : ℝ := 2 * P.BCh / 𝒜.cDist
  let Ccore : ℝ := 2 * Cproj * B.Lsp * 𝒜.CNorm * Ks + 1
  have hCcore_pos : 0 < Ccore := by positivity [Cproj, B.Lsp_pos, hCNorm_pos, hKs_pos]
  let Cnew : ℝ := 2 * bracketFac B * Ccore
  have hCnew_pos : 0 < Cnew := by positivity [bracketFac_pos B, hCcore_pos]
  -- Fixed lattice coloring modulus `Q ≥ 4`, independent of mesh size `h`.
  let Q : ℕ := max 4 (⌈2 * B.Lsp * 𝒜.CNorm * Cnew * Ke / 𝒜.cDist⌉₊ + 2)
  have hQ_ge4 : 4 ≤ Q := le_max_left _ _
  have hQ_pos : 0 < Q := by omega
  have hQ_sep : 2 * B.Lsp * 𝒜.CNorm * Cnew < (𝒜.cDist / Ke) * ((Q : ℝ) - 1) := by
    have h1 :
        (⌈2 * B.Lsp * 𝒜.CNorm * Cnew * Ke / 𝒜.cDist⌉₊ : ℝ) + 2 ≤ (Q : ℝ) := by
      exact_mod_cast le_max_right 4 _
    have h2 : 2 * B.Lsp * 𝒜.CNorm * Cnew * Ke / 𝒜.cDist ≤
        (⌈2 * B.Lsp * 𝒜.CNorm * Cnew * Ke / 𝒜.cDist⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : 2 * B.Lsp * 𝒜.CNorm * Cnew * Ke / 𝒜.cDist < (Q : ℝ) - 1 := by linarith
    have h4 : 0 < 𝒜.cDist / Ke := div_pos 𝒜.cDist_pos hKe_pos
    have h5 := mul_lt_mul_of_pos_left h3 h4
    have h6 : (𝒜.cDist / Ke) * (2 * B.Lsp * 𝒜.CNorm * Cnew * Ke / 𝒜.cDist) =
        2 * B.Lsp * 𝒜.CNorm * Cnew := by
      field_simp [𝒜.cDist_pos.ne', hKe_pos.ne']
    rwa [h6] at h5
  -- Candidate time grid for `(color, slot)` pairs.
  let m : ℕ := L.length
  let I := (Fin d → Fin Q) × Fin (m + 1)
  let Ktot : ℕ := Fintype.card I
  have hKtot_pos : 0 < Ktot :=
    Fintype.card_pos_iff.mpr ⟨⟨fun _ ↦ ⟨0, hQ_pos⟩, ⟨0, Nat.succ_pos m⟩⟩⟩
  let idx : I ≃ Fin Ktot := Fintype.equivFin I
  let Δt : ℝ := (ε / 2) / ((Ktot : ℝ) + 1)
  have hΔt_pos : 0 < Δt := by positivity
  let tCand : I → ℝ := fun cr ↦ ((idx cr : ℕ) : ℝ) * Δt
  have htCand_mem : ∀ cr : I, tCand cr ∈ Set.Ico (0 : ℝ) (ε / 2) := fun cr ↦ by
    refine ⟨by positivity, ?_⟩
    have hlt : ((idx cr : ℕ) : ℝ) < (Ktot : ℝ) + 1 := by
      have : (idx cr : ℕ) < Ktot := (idx cr).isLt
      exact_mod_cast Nat.lt_succ_of_lt this
    calc ((idx cr : ℕ) : ℝ) * Δt
        < ((Ktot : ℝ) + 1) * Δt := mul_lt_mul_of_pos_right hlt hΔt_pos
      _ = ε / 2 := by dsimp only [Δt]; field_simp [show (Ktot : ℝ) + 1 ≠ 0 by positivity]
  have htCand_sep : ∀ cr₁ cr₂ : I,
      cr₁ ≠ cr₂ → Δt ≤ |tCand cr₁ - tCand cr₂| := by
    intro cr₁ cr₂ hne
    have hne' : (idx cr₁ : ℕ) ≠ (idx cr₂ : ℕ) := fun heq ↦
      hne (idx.injective (Fin.ext heq))
    have hsub : tCand cr₁ - tCand cr₂ =
        (((idx cr₁ : ℕ) : ℝ) - ((idx cr₂ : ℕ) : ℝ)) * Δt := by
      dsimp only [tCand]; ring
    rw [hsub, abs_mul, abs_of_pos hΔt_pos]
    have h1 : (1 : ℝ) ≤ |((idx cr₁ : ℕ) : ℝ) - ((idx cr₂ : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : ((idx cr₁ : ℕ) : ℝ) + 1 ≤ ((idx cr₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((idx cr₂ : ℕ) : ℝ) + 1 ≤ ((idx cr₁ : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  -- Uniform continuity of `φ` on `[-1, 1] × Kprior` for prior-disk pigeonhole.
  let Kprior : Set M := Λ ∪ ⋃ d ∈ L, d.outer
  have hKprior_comp : IsCompact Kprior :=
    h.2.1.union (L.finite_toSet.isCompact_biUnion fun dk _ ↦ dk.isCompact_outer)
  have hcomp_prior : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Kprior) :=
    isCompact_Icc.prod hKprior_comp
  have huc := Metric.uniformContinuousOn_iff.mp
    (hcomp_prior.uniformContinuousOn_of_continuous h.1.contMDiff.continuous.continuousOn)
  obtain ⟨ηu, hηu_pos, hηu⟩ := huc (Δt / (4 * Cproj)) (by positivity)
  -- Choose grid mesh `hStep > 0` satisfying all smallness requirements simultaneously.
  obtain ⟨hStep, hhStep_pos, hh_lt1, hh_lt2, hh_lt3, hh_lt4, hh_lt5, hh_lt6⟩ :
      ∃ hStep : ℝ, 0 < hStep ∧
        hStep < (P.rBox / (4 * max P.BCh 1)) / Cnew ∧
        hStep < min (B.ρBrInner / 4) (B.δProj / 4) / (𝒜.CNorm * Cnew) ∧
        hStep < B.δProj / (B.Lsp * 𝒜.CNorm * Ks) ∧
        hStep < (ε / 4) / (Cproj * B.Lsp * 𝒜.CNorm * Ks) ∧
        hStep < Δt / (Cproj * (2 * B.Lsp * 𝒜.CNorm * Cnew)) ∧
        hStep < min ηu (Δt / (4 * Cproj)) / (𝒜.CNorm * Cnew) := by
    let h1 : ℝ := (P.rBox / (4 * max P.BCh 1)) / Cnew
    let h2 : ℝ := min (B.ρBrInner / 4) (B.δProj / 4) / (𝒜.CNorm * Cnew)
    let h3 : ℝ := B.δProj / (B.Lsp * 𝒜.CNorm * Ks)
    let h4 : ℝ := (ε / 4) / (Cproj * B.Lsp * 𝒜.CNorm * Ks)
    let h5 : ℝ := Δt / (Cproj * (2 * B.Lsp * 𝒜.CNorm * Cnew))
    let h6 : ℝ := min ηu (Δt / (4 * Cproj)) / (𝒜.CNorm * Cnew)
    have hh1 : 0 < h1 := by positivity [P.rBox_pos, hB1_pos, hCnew_pos]
    have hh2 : 0 < h2 :=
      div_pos (lt_min (by linarith [B.ρBrInner_pos]) (by linarith [B.δProj_pos]))
        (mul_pos hCNorm_pos hCnew_pos)
    have hh3 : 0 < h3 := by positivity [B.δProj_pos, B.Lsp_pos, hCNorm_pos, hKs_pos]
    have hh4 : 0 < h4 := by positivity [hε_pos, hCproj_pos, B.Lsp_pos, hCNorm_pos, hKs_pos]
    have hh5 : 0 < h5 := by positivity [hΔt_pos, hCproj_pos, B.Lsp_pos, hCNorm_pos, hCnew_pos]
    have hh6 : 0 < h6 := div_pos (lt_min hηu_pos (by positivity)) (mul_pos hCNorm_pos hCnew_pos)
    let hMin : ℝ := min (min h1 h2) (min (min h3 h4) (min h5 h6))
    have hhMin : 0 < hMin :=
      lt_min (lt_min hh1 hh2) (lt_min (lt_min hh3 hh4) (lt_min hh5 hh6))
    have hle1 : hMin ≤ h1 := (min_le_left _ _).trans (min_le_left _ _)
    have hle2 : hMin ≤ h2 := (min_le_left _ _).trans (min_le_right _ _)
    have hle3 : hMin ≤ h3 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hle4 : hMin ≤ h4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hle5 : hMin ≤ h5 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hle6 : hMin ≤ h6 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    exact ⟨hMin / 2, half_pos hhMin, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  let rNew : ℝ := Cnew * hStep
  have hrNew_pos : 0 < rNew := mul_pos hCnew_pos hhStep_pos
  have hrNew_rBox : rNew ≤ P.rBox / (4 * max P.BCh 1) := by
    have := (lt_div_iff₀ hCnew_pos).mp hh_lt1
    dsimp only [rNew]; linarith
  have hrNew_br : 𝒜.CNorm * rNew ≤ min (B.ρBrInner / 4) (B.δProj / 4) := by
    have := (lt_div_iff₀ (mul_pos hCNorm_pos hCnew_pos)).mp hh_lt2
    dsimp only [rNew]; linarith
  have hδcell_δProj : B.Lsp * (𝒜.CNorm * Ks * hStep) < B.δProj := by
    have := (lt_div_iff₀ (by positivity [B.Lsp_pos, hCNorm_pos, hKs_pos])).mp hh_lt3
    linarith
  have hδcell_ε4 : Cproj * B.Lsp * (𝒜.CNorm * Ks * hStep) < ε / 4 := by
    have := (lt_div_iff₀ (by positivity [hCproj_pos, B.Lsp_pos, hCNorm_pos, hKs_pos])).mp hh_lt4
    linarith
  have hdiff_sep : Cproj * (2 * B.Lsp * 𝒜.CNorm * rNew) < Δt := by
    have := (lt_div_iff₀ (by positivity [hCproj_pos, B.Lsp_pos, hCNorm_pos, hCnew_pos])).mp hh_lt5
    dsimp only [rNew]; linarith
  have hprior_rad : 𝒜.CNorm * rNew < min ηu (Δt / (4 * Cproj)) := by
    have := (lt_div_iff₀ (mul_pos hCNorm_pos hCnew_pos)).mp hh_lt6
    dsimp only [rNew]; linarith
  -- Lattice cells covering `C₀ := transDisk a₀ p₀ r₀ ∩ Λ`.
  let C₀ : Set M := transDisk h 𝒜 a₀ p₀ r₀ ∩ Λ
  let cellOf : H → (Fin d → ℤ) := fun v i ↦ ⌊e v i / hStep⌋
  let colorOf : (Fin d → ℤ) → (Fin d → Fin Q) := fun z i ↦
    ⟨(z i % (Q : ℤ)).toNat, by
      have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
      have hnn : 0 ≤ z i % (Q : ℤ) := Int.emod_nonneg _ hQ0.ne'
      have hlt : z i % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQ0
      omega⟩
  let Mbound : ℤ := ⌈Ke * r₀ / hStep⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-Mbound) Mbound
  let isActive : (Fin d → ℤ) → Prop := fun z ↦
    ∃ v : H, ‖(v : E)‖ ≤ r₀ ∧ flowBox h 𝒜 a₀ p₀ (v : E) ∈ Λ ∧ cellOf v = z
  let active : Finset (Fin d → ℤ) := box.filter isActive
  -- Construct a candidate disk of radius `rNew` at any `y ∈ Λ`.
  let mkDisk : (y : M) → y ∈ Λ → DiskSpec h 𝒜 P B := fun y hy ↦
    { chartIdx := atlasChartOf 𝒜 a₀ y
      center := y
      rad := rNew
      center_mem := hy
      chart_cover := atlasChartOf_spec 𝒜 a₀ hy
      rad_pos := hrNew_pos
      rad_le_rBox := hrNew_rBox
      rad_le_br := hrNew_br }
  -- Pigeonhole: for `x ∈ Λ` and color `c`, some slot `r : Fin (m + 1)` misses `L`.
  have hpigeon : ∀ (x : M) (hx : x ∈ Λ) (c : Fin d → Fin Q),
      ∃ slot : Fin (m + 1), ∀ dk ∈ L,
        Disjoint dk.outer (mkDisk (φ (tCand (c, slot)) x) (h.mem_of_flow _ hx)).outer :=
    fun x hx c ↦ exists_disjoint_slot_of_list B L hε_pos hε_le hΔt_pos hηu hprior_rad
      mkDisk (fun _ _ ↦ ⟨rfl, rfl⟩) (fun slot ↦ tCand (c, slot))
      (fun slot ↦ htCand_mem (c, slot))
      (fun s₁ s₂ hne ↦
        htCand_sep (c, s₁) (c, s₂) (fun heq ↦ hne (Prod.mk.inj heq).2)) hx
  -- Choose a representative `repV z : H` and slot `slotOf z : Fin (m + 1)` for each active `z`.
  let repV : (Fin d → ℤ) → H := fun z ↦
    if hz : isActive z then Classical.choose hz else 0
  have hrepV : ∀ z ∈ active,
      ‖(repV z : E)‖ ≤ r₀ ∧ flowBox h 𝒜 a₀ p₀ (repV z : E) ∈ Λ ∧
        cellOf (repV z) = z := by
    intro z hz
    have hact : isActive z := (Finset.mem_filter.mp hz).2
    simp only [repV, hact, ↓reduceDIte]
    exact Classical.choose_spec hact
  let repX : (Fin d → ℤ) → M := fun z ↦ flowBox h 𝒜 a₀ p₀ (repV z : E)
  let slotOf : (Fin d → ℤ) → Fin (m + 1) := fun z ↦
    if hz : z ∈ active then Classical.choose (hpigeon (repX z) (hrepV z hz).2.1 (colorOf z))
    else ⟨0, Nat.succ_pos m⟩
  have hslot_disj : ∀ z (hz : z ∈ active), ∀ dk ∈ L,
      Disjoint dk.outer
        (mkDisk (φ (tCand (colorOf z, slotOf z)) (repX z))
          (h.mem_of_flow _ (hrepV z hz).2.1)).outer := by
    intro z hz dk hdk
    simp only [slotOf, hz, ↓reduceDIte]
    exact Classical.choose_spec (hpigeon (repX z) (hrepV z hz).2.1 (colorOf z)) dk hdk
  let buildDisk : (Fin d → ℤ) → DiskSpec h 𝒜 P B := fun z ↦
    if hz : z ∈ active then
      mkDisk (φ (tCand (colorOf z, slotOf z)) (repX z)) (h.mem_of_flow _ (hrepV z hz).2.1)
    else mkDisk p₀ hp₀
  have hbuild_eq : ∀ z (hz : z ∈ active),
      buildDisk z =
        mkDisk (φ (tCand (colorOf z, slotOf z)) (repX z)) (h.mem_of_flow _ (hrepV z hz).2.1) := by
    intro z hz; simp only [buildDisk, hz, ↓reduceDIte]
  -- Pairwise disjointness among newly built disks.
  have hnew_disj : ∀ z₁ ∈ active, ∀ z₂ ∈ active, z₁ ≠ z₂ →
      Disjoint (buildDisk z₁).outer (buildDisk z₂).outer := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rw [hbuild_eq z₁ hz₁] at hw₁
    rw [hbuild_eq z₂ hz₂] at hw₂
    let cr₁ : I := (colorOf z₁, slotOf z₁)
    let cr₂ : I := (colorOf z₂, slotOf z₂)
    let t₁ := tCand cr₁
    let t₂ := tCand cr₂
    let q₁ := φ t₁ (repX z₁)
    let q₂ := φ t₂ (repX z₂)
    have hx₁_Λ : repX z₁ ∈ Λ := (hrepV z₁ hz₁).2.1
    have hx₂_Λ : repX z₂ ∈ Λ := (hrepV z₂ hz₂).2.1
    have hq₁_Λ : q₁ ∈ Λ := h.mem_of_flow t₁ hx₁_Λ
    have hq₂_Λ : q₂ ∈ Λ := h.mem_of_flow t₂ hx₂_Λ
    have hdw₁ : dist w q₁ ≤ 𝒜.CNorm * rNew :=
      Metric.mem_closedBall.mp ((mkDisk q₁ hq₁_Λ).outer_subset_closedBall hw₁)
    have hdw₂ : dist w q₂ ≤ 𝒜.CNorm * rNew :=
      Metric.mem_closedBall.mp ((mkDisk q₂ hq₂_Λ).outer_subset_closedBall hw₂)
    have hdq : dist q₁ q₂ ≤ 2 * 𝒜.CNorm * rNew := by
      calc dist q₁ q₂ ≤ dist q₁ w + dist w q₂ := dist_triangle _ _ _
        _ ≤ 𝒜.CNorm * rNew + 𝒜.CNorm * rNew := by rw [dist_comm q₁ w]; linarith
        _ = 2 * 𝒜.CNorm * rNew := by ring
    have ht₂_icc : -t₂ ∈ Set.Icc (-1 : ℝ) 1 := by
      have ht₂ := htCand_mem cr₂
      exact ⟨by linarith [ht₂.2, hε_le.trans (min_le_left _ _)], by linarith [ht₂.1]⟩
    have hφ_eq₁ : φ (-t₂) q₁ = φ (t₁ - t₂) (repX z₁) := by
      dsimp only [q₁]; rw [← h.1.add_apply, show -t₂ + t₁ = t₁ - t₂ by ring]
    have hφ_eq₂ : φ (-t₂) q₂ = repX z₂ := by
      dsimp only [q₂]; rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
    have hdx_shift :
        dist (φ (t₁ - t₂) (repX z₁)) (repX z₂) ≤ 2 * B.Lsp * 𝒜.CNorm * rNew := by
      rw [← hφ_eq₁, ← hφ_eq₂]
      calc dist (φ (-t₂) q₁) (φ (-t₂) q₂) ≤ B.Lsp * dist q₁ q₂ :=
            B.flow_space_lip (-t₂) ht₂_icc q₁ hq₁_Λ q₂ hq₂_Λ
        _ ≤ B.Lsp * (2 * 𝒜.CNorm * rNew) := mul_le_mul_of_nonneg_left hdq B.Lsp_pos.le
        _ = 2 * B.Lsp * 𝒜.CNorm * rNew := by ring
    by_cases hcr : cr₁ = cr₂
    · -- Same `(color, slot)`: equal shift times and spatial separation by `Q`.
      have ht_eq : t₁ = t₂ := congrArg tCand hcr
      have hc_eq : colorOf z₁ = colorOf z₂ := (Prod.mk.inj hcr).1
      rw [ht_eq, sub_self, h.1.zero_apply] at hdx_shift
      obtain ⟨i, hi⟩ : ∃ i : Fin d, z₁ i ≠ z₂ i := Function.ne_iff.mp hne
      have hmod : z₁ i % (Q : ℤ) = z₂ i % (Q : ℤ) := by
        have h1 : (colorOf z₁ i).val = (colorOf z₂ i).val :=
          congrArg (fun f ↦ (f i).val) hc_eq
        have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
        have hnn₁ : 0 ≤ z₁ i % (Q : ℤ) := Int.emod_nonneg _ hQ0.ne'
        have hnn₂ : 0 ≤ z₂ i % (Q : ℤ) := Int.emod_nonneg _ hQ0.ne'
        dsimp only [colorOf] at h1
        omega
      have hQ_le_int : (Q : ℤ) ≤ |z₁ i - z₂ i| := by
        have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
        have hd1 : z₁ i % (Q : ℤ) + (Q : ℤ) * (z₁ i / (Q : ℤ)) = z₁ i :=
          Int.emod_add_mul_ediv (z₁ i) (Q : ℤ)
        have hd2 : z₂ i % (Q : ℤ) + (Q : ℤ) * (z₂ i / (Q : ℤ)) = z₂ i :=
          Int.emod_add_mul_ediv (z₂ i) (Q : ℤ)
        let qdiff : ℤ := z₁ i / (Q : ℤ) - z₂ i / (Q : ℤ)
        have hmul : z₁ i - z₂ i = (Q : ℤ) * qdiff := by dsimp only [qdiff]; linarith
        have hqne : qdiff ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmul; exact hi (sub_eq_zero.mp hmul)
        have hqge : (1 : ℤ) ≤ |qdiff| := by
          rcases lt_or_gt_of_ne hqne with hlt | hgt
          · rw [abs_of_neg hlt]; linarith
          · rw [abs_of_pos hgt]; linarith
        rw [hmul, abs_mul, abs_of_pos hQ0]
        exact le_mul_of_one_le_right hQ0.le hqge
      have hQ_le_real : (Q : ℝ) ≤ |(z₁ i : ℝ) - (z₂ i : ℝ)| := by
        exact_mod_cast hQ_le_int
      have hc₁ : cellOf (repV z₁) i = z₁ i := congrFun (hrepV z₁ hz₁).2.2 i
      have hc₂ : cellOf (repV z₂) i = z₂ i := congrFun (hrepV z₂ hz₂).2.2 i
      have hfl₁_lo : (z₁ i : ℝ) ≤ e (repV z₁) i / hStep := by
        rw [← hc₁]; exact Int.floor_le _
      have hfl₁_hi : e (repV z₁) i / hStep < (z₁ i : ℝ) + 1 := by
        rw [← hc₁]; exact Int.lt_floor_add_one _
      have hfl₂_lo : (z₂ i : ℝ) ≤ e (repV z₂) i / hStep := by
        rw [← hc₂]; exact Int.floor_le _
      have hfl₂_hi : e (repV z₂) i / hStep < (z₂ i : ℝ) + 1 := by
        rw [← hc₂]; exact Int.lt_floor_add_one _
      have hcoord_sep : ((Q : ℝ) - 1) * hStep ≤ |e (repV z₁ - repV z₂) i| := by
        have hdiv : (Q : ℝ) - 1 ≤ |e (repV z₁) i / hStep - e (repV z₂) i / hStep| := by
          rcases le_or_gt (z₁ i : ℝ) (z₂ i : ℝ) with hle | hgt
          · have hq : (Q : ℝ) ≤ (z₂ i : ℝ) - (z₁ i : ℝ) := by
              rwa [abs_of_nonpos (by linarith), neg_sub] at hQ_le_real
            have : (Q : ℝ) - 1 ≤ e (repV z₂) i / hStep - e (repV z₁) i / hStep := by
              linarith
            exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
          · have hq : (Q : ℝ) ≤ (z₁ i : ℝ) - (z₂ i : ℝ) := by
              rwa [abs_of_pos (by linarith)] at hQ_le_real
            have : (Q : ℝ) - 1 ≤ e (repV z₁) i / hStep - e (repV z₂) i / hStep := by
              linarith
            exact this.trans (le_abs_self _)
        have hsub : e (repV z₁ - repV z₂) i =
            (e (repV z₁) i / hStep - e (repV z₂) i / hStep) * hStep := by
          rw [map_sub, Pi.sub_apply]; field_simp [hhStep_pos.ne']
        rw [hsub, abs_mul, abs_of_pos hhStep_pos]
        exact mul_le_mul_of_nonneg_right hdiv hhStep_pos.le
      have hnorm_e :
          |e (repV z₁ - repV z₂) i| ≤ Ke * ‖(repV z₁ : E) - (repV z₂ : E)‖ := by
        calc |e (repV z₁ - repV z₂) i|
            = ‖e (repV z₁ - repV z₂) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e (repV z₁ - repV z₂)‖ := norm_le_pi_norm _ i
          _ ≤ ‖(e : H →L[ℝ] (Fin d → ℝ))‖ * ‖repV z₁ - repV z₂‖ :=
              ContinuousLinearMap.le_opNorm (e : H →L[ℝ] (Fin d → ℝ)) _
          _ ≤ Ke * ‖(repV z₁ : E) - (repV z₂ : E)‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hx₁_td : repX z₁ ∈ transDisk h 𝒜 a₀ p₀ r₀ :=
        (mem_transDisk_iff_flowBox h 𝒜 hp₀ hp₀_src).mpr
          ⟨repV z₁, (repV z₁).2, (hrepV z₁ hz₁).1, rfl⟩
      have hx₂_td : repX z₂ ∈ transDisk h 𝒜 a₀ p₀ r₀ :=
        (mem_transDisk_iff_flowBox h 𝒜 hp₀ hp₀_src).mpr
          ⟨repV z₂, (repV z₂).2, (hrepV z₂ hz₂).1, rfl⟩
      have hch₁ : 𝒜.chart a₀ (repX z₁) = 𝒜.chart a₀ p₀ + (repV z₁ : E) := by
        dsimp only [repX]
        rw [flowBox_of_timeForm_zero h 𝒜 hp₀ hp₀_src (repV z₁).2]
        exact (𝒜.chart a₀).right_inv (𝒜.closedBall_two_sub_target a₀
          (𝒜.add_mem_mid_of_inner hp₀_in ((hrepV z₁ hz₁).1.trans hr₀_rCh)))
      have hch₂ : 𝒜.chart a₀ (repX z₂) = 𝒜.chart a₀ p₀ + (repV z₂ : E) := by
        dsimp only [repX]
        rw [flowBox_of_timeForm_zero h 𝒜 hp₀ hp₀_src (repV z₂).2]
        exact (𝒜.chart a₀).right_inv (𝒜.closedBall_two_sub_target a₀
          (𝒜.add_mem_mid_of_inner hp₀_in ((hrepV z₂ hz₂).1.trans hr₀_rCh)))
      have hdist_lo :
          𝒜.cDist * ‖(repV z₁ : E) - (repV z₂ : E)‖ ≤
            dist (repX z₁) (repX z₂) := by
        have h1 := (𝒜.dist_bounds_pts
          (transDisk_subset_midSet h 𝒜 hp₀_in hr₀_rCh hx₁_td)
          (transDisk_subset_midSet h 𝒜 hp₀_in hr₀_rCh hx₂_td)).1
        rwa [hch₁, hch₂, add_sub_add_left_eq_sub] at h1
      have hcomb :
          (𝒜.cDist / Ke) * ((Q : ℝ) - 1) * hStep ≤ 2 * B.Lsp * 𝒜.CNorm * rNew := by
        have h1 : ((Q : ℝ) - 1) * hStep / Ke ≤ ‖(repV z₁ : E) - (repV z₂ : E)‖ := by
          rw [div_le_iff₀ hKe_pos]; linarith
        calc (𝒜.cDist / Ke) * ((Q : ℝ) - 1) * hStep
            = 𝒜.cDist * (((Q : ℝ) - 1) * hStep / Ke) := by ring
          _ ≤ 𝒜.cDist * ‖(repV z₁ : E) - (repV z₂ : E)‖ :=
              mul_le_mul_of_nonneg_left h1 𝒜.cDist_pos.le
          _ ≤ dist (repX z₁) (repX z₂) := hdist_lo
          _ ≤ 2 * B.Lsp * 𝒜.CNorm * rNew := hdx_shift
      have hstrict :
          2 * B.Lsp * 𝒜.CNorm * rNew < (𝒜.cDist / Ke) * ((Q : ℝ) - 1) * hStep := by
        dsimp only [rNew]
        have := mul_lt_mul_of_pos_right hQ_sep hhStep_pos
        linarith
      linarith
    · -- Different `(color, slot)`: time separation `|t₁ - t₂| ≥ Δt`.
      have hΔ : Δt ≤ |t₁ - t₂| := htCand_sep cr₁ cr₂ hcr
      have hts_abs : |t₁ - t₂| ≤ P.rBox / (4 * max P.BCh 1) := by
        have ht₁ := htCand_mem cr₁
        have ht₂ := htCand_mem cr₂
        have h1 : |t₁ - t₂| ≤ ε / 2 := abs_sub_le_iff.mpr ⟨by linarith [ht₁.2, ht₂.1],
          by linarith [ht₂.2, ht₁.1]⟩
        exact h1.trans ((half_le_self hε_pos.le).trans (hε_le.trans (min_le_right _ _)))
      have hx₁_td : repX z₁ ∈ transDisk h 𝒜 a₀ p₀ (P.rBox / 4) :=
        (mem_transDisk_iff_flowBox h 𝒜 hp₀ hp₀_src).mpr
          ⟨repV z₁, (repV z₁).2, (hrepV z₁ hz₁).1.trans hr₀_q, rfl⟩
      have hx₂_td : repX z₂ ∈ transDisk h 𝒜 a₀ p₀ (P.rBox / 4) :=
        (mem_transDisk_iff_flowBox h 𝒜 hp₀ hp₀_src).mpr
          ⟨repV z₂, (repV z₂).2, (hrepV z₂ hz₂).1.trans hr₀_q, rfl⟩
      have hshift := (dist_on_transDisk_le_of_flow_shift P hp₀ ha₀ hx₂_td hx₁_td hts_abs).1
      have hle : |t₁ - t₂| ≤ Cproj * (2 * B.Lsp * 𝒜.CNorm * rNew) :=
        hshift.trans (mul_le_mul_of_nonneg_left hdx_shift hCproj_pos.le)
      linarith
  -- Assemble `Lnew := active.toList.map buildDisk`.
  let Lnew : List (DiskSpec h 𝒜 P B) := active.toList.map buildDisk
  refine ⟨Lnew, ?_, ?_⟩
  · -- Pairwise disjointness of `L ++ Lnew`.
    rw [List.pairwise_append]
    refine ⟨hL, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList active).imp_of_mem fun {z₁ z₂} hz₁ hz₂ hne ↦
        hnew_disj z₁ (Finset.mem_toList.mp hz₁) z₂ (Finset.mem_toList.mp hz₂) hne
    · intro dk hdk dnew hdnew
      obtain ⟨z, hz_list, rfl⟩ := List.mem_map.mp hdnew
      have hz : z ∈ active := Finset.mem_toList.mp hz_list
      rw [hbuild_eq z hz]
      exact hslot_disj z hz dk hdk
  · -- Flow-tube covering of `C₀ = transDisk a₀ p₀ r₀ ∩ Λ`.
    intro x ⟨hx_td, hx_Λ⟩
    obtain ⟨v, hv0, hvn, rfl⟩ := (mem_transDisk_iff_flowBox h 𝒜 hp₀ hp₀_src).mp hx_td
    let vH : H := ⟨v, hv0⟩
    let z : Fin d → ℤ := cellOf vH
    have hz_box : z ∈ box := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hbd : |e vH i| ≤ Ke * r₀ := by
        calc |e vH i| = ‖e vH i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e vH‖ := norm_le_pi_norm _ i
          _ ≤ ‖(e : H →L[ℝ] (Fin d → ℝ))‖ * ‖vH‖ :=
              ContinuousLinearMap.le_opNorm (e : H →L[ℝ] (Fin d → ℝ)) vH
          _ ≤ Ke * r₀ := mul_le_mul (le_max_left _ _) hvn (norm_nonneg _) hKe_pos.le
      have hdiv : |e vH i / hStep| ≤ Ke * r₀ / hStep := by
        rw [abs_div, abs_of_pos hhStep_pos]
        exact div_le_div_of_nonneg_right hbd hhStep_pos.le
      have hceil : Ke * r₀ / hStep ≤ (⌈Ke * r₀ / hStep⌉ : ℝ) := Int.le_ceil _
      have habs := abs_le.mp hdiv
      refine ⟨?_, ?_⟩
      · have h1 : (-(Mbound : ℝ)) ≤ e vH i / hStep - 1 := by
          dsimp only [Mbound]; push_cast; linarith
        have h2 : e vH i / hStep - 1 < (⌊e vH i / hStep⌋ : ℝ) := by
          linarith [Int.lt_floor_add_one (e vH i / hStep)]
        exact_mod_cast (h1.trans_lt h2).le
      · have h1 : (⌊e vH i / hStep⌋ : ℝ) ≤ (Mbound : ℝ) := by
          dsimp only [Mbound]; push_cast; linarith [Int.floor_le (e vH i / hStep)]
        exact_mod_cast h1
    have hz_act : z ∈ active :=
      Finset.mem_filter.mpr ⟨hz_box, ⟨vH, hvn, hx_Λ, rfl⟩⟩
    have hnorm_diff : ‖v - (repV z : E)‖ ≤ Ks * hStep := by
      have he_le : ‖e (vH - repV z)‖ ≤ hStep := by
        rw [pi_norm_le_iff_of_nonneg hhStep_pos.le]
        intro i
        rw [map_sub, Pi.sub_apply, Real.norm_eq_abs]
        have h1 : (z i : ℝ) ≤ e vH i / hStep := Int.floor_le _
        have h2 : e vH i / hStep < (z i : ℝ) + 1 := Int.lt_floor_add_one _
        have hc := congrFun (hrepV z hz_act).2.2 i
        have h3 : (z i : ℝ) ≤ e (repV z) i / hStep := by rw [← hc]; exact Int.floor_le _
        have h4 : e (repV z) i / hStep < (z i : ℝ) + 1 := by
          rw [← hc]; exact Int.lt_floor_add_one _
        have h5 : |e vH i / hStep - e (repV z) i / hStep| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have h6 : e vH i - e (repV z) i = (e vH i / hStep - e (repV z) i / hStep) * hStep := by
          field_simp [hhStep_pos.ne']
        rw [h6, abs_mul, abs_of_pos hhStep_pos]
        exact (mul_le_mul_of_nonneg_right h5 hhStep_pos.le).trans (by rw [one_mul])
      calc ‖v - (repV z : E)‖
          = ‖(e.symm (e (vH - repV z)) : E)‖ := by rw [e.symm_apply_apply]; rfl
        _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] H)‖ * ‖e (vH - repV z)‖ :=
            ContinuousLinearMap.le_opNorm (e.symm : (Fin d → ℝ) →L[ℝ] H) _
        _ ≤ Ks * hStep := mul_le_mul (le_max_left _ _) he_le (norm_nonneg _) hKs_pos.le
    have hdist_x : dist (flowBox h 𝒜 a₀ p₀ v) (repX z) ≤ 𝒜.CNorm * Ks * hStep := by
      have hx_mid : flowBox h 𝒜 a₀ p₀ v ∈ 𝒜.midSet a₀ :=
        transDisk_subset_midSet h 𝒜 hp₀_in hr₀_rCh hx_td
      have hrx_td : repX z ∈ transDisk h 𝒜 a₀ p₀ r₀ :=
        (mem_transDisk_iff_flowBox h 𝒜 hp₀ hp₀_src).mpr
          ⟨repV z, (repV z).2, (hrepV z hz_act).1, rfl⟩
      have hrx_mid : repX z ∈ 𝒜.midSet a₀ :=
        transDisk_subset_midSet h 𝒜 hp₀_in hr₀_rCh hrx_td
      have hch₁ : 𝒜.chart a₀ (flowBox h 𝒜 a₀ p₀ v) = 𝒜.chart a₀ p₀ + v := by
        rw [flowBox_of_timeForm_zero h 𝒜 hp₀ hp₀_src hv0]
        exact (𝒜.chart a₀).right_inv (𝒜.closedBall_two_sub_target a₀
          (𝒜.add_mem_mid_of_inner hp₀_in (hvn.trans hr₀_rCh)))
      have hch₂ : 𝒜.chart a₀ (repX z) = 𝒜.chart a₀ p₀ + (repV z : E) := by
        dsimp only [repX]
        rw [flowBox_of_timeForm_zero h 𝒜 hp₀ hp₀_src (repV z).2]
        exact (𝒜.chart a₀).right_inv (𝒜.closedBall_two_sub_target a₀
          (𝒜.add_mem_mid_of_inner hp₀_in ((hrepV z hz_act).1.trans hr₀_rCh)))
      have h1 := (𝒜.dist_bounds_pts hx_mid hrx_mid).2
      rw [hch₁, hch₂, add_sub_add_left_eq_sub] at h1
      calc dist (flowBox h 𝒜 a₀ p₀ v) (repX z)
          ≤ 𝒜.CNorm * ‖v - (repV z : E)‖ := h1
        _ ≤ 𝒜.CNorm * (Ks * hStep) := mul_le_mul_of_nonneg_left hnorm_diff hCNorm_pos.le
        _ = 𝒜.CNorm * Ks * hStep := by ring
    obtain ⟨tz, htz_eq, htz_mem⟩ :
        ∃ tz : ℝ, tz = tCand (colorOf z, slotOf z) ∧ tz ∈ Set.Ico (0 : ℝ) (ε / 2) :=
      ⟨tCand (colorOf z, slotOf z), rfl, htCand_mem (colorOf z, slotOf z)⟩
    have htz_icc : tz ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_trans (by norm_num) htz_mem.1,
        le_trans htz_mem.2.le
          (le_trans (half_le_self hε_pos.le)
            (le_trans (hε_le.trans (min_le_left _ _)) (by norm_num)))⟩
    have hctr_eq : (buildDisk z).center = φ tz (repX z) := by
      rw [hbuild_eq z hz_act, htz_eq]
    have hrad_eq : (buildDisk z).rad = rNew := by
      rw [hbuild_eq z hz_act]
    have hdist_φ :
        dist (φ tz (flowBox h 𝒜 a₀ p₀ v)) (buildDisk z).center ≤
          B.Lsp * (𝒜.CNorm * Ks * hStep) := by
      rw [hctr_eq]
      calc dist (φ tz (flowBox h 𝒜 a₀ p₀ v)) (φ tz (repX z))
          ≤ B.Lsp * dist (flowBox h 𝒜 a₀ p₀ v) (repX z) :=
            B.flow_space_lip tz htz_icc _ hx_Λ _ (hrepV z hz_act).2.1
        _ ≤ B.Lsp * (𝒜.CNorm * Ks * hStep) := mul_le_mul_of_nonneg_left hdist_x B.Lsp_pos.le
    have hcore_eq : (buildDisk z).rad / (2 * bracketFac B) = Ccore * hStep := by
      rw [hrad_eq]; dsimp only [rNew, Cnew]; field_simp [(bracketFac_pos B).ne']
    have hcoef : Cproj * B.Lsp * 𝒜.CNorm * Ks < Ccore := by
      have hpos : 0 < Cproj * B.Lsp * 𝒜.CNorm * Ks := by
        positivity [hCproj_pos, B.Lsp_pos, hCNorm_pos, hKs_pos]
      dsimp only [Ccore]; linarith
    have hdc_lt :
        (2 * P.BCh / 𝒜.cDist) * dist (φ tz (flowBox h 𝒜 a₀ p₀ v)) (buildDisk z).center <
          (buildDisk z).rad / (2 * bracketFac B) := by
      rw [hcore_eq]
      calc Cproj * dist (φ tz (flowBox h 𝒜 a₀ p₀ v)) (buildDisk z).center
          ≤ Cproj * (B.Lsp * (𝒜.CNorm * Ks * hStep)) :=
            mul_le_mul_of_nonneg_left hdist_φ hCproj_pos.le
        _ = (Cproj * B.Lsp * 𝒜.CNorm * Ks) * hStep := by ring
        _ < Ccore * hStep := mul_lt_mul_of_pos_right hcoef hhStep_pos
    have htm_lt :
        (2 * P.BCh / 𝒜.cDist) * dist (φ tz (flowBox h 𝒜 a₀ p₀ v)) (buildDisk z).center <
          ε / 4 := by
      calc Cproj * dist (φ tz (flowBox h 𝒜 a₀ p₀ v)) (buildDisk z).center
          ≤ Cproj * (B.Lsp * (𝒜.CNorm * Ks * hStep)) :=
            mul_le_mul_of_nonneg_left hdist_φ hCproj_pos.le
        _ = Cproj * B.Lsp * (𝒜.CNorm * Ks * hStep) := by ring
        _ < ε / 4 := hδcell_ε4
    obtain ⟨s, hs_mem, w, hw_open, hφ_w⟩ := mem_coreOpen_tube_of_close B htz_mem
      (hdist_φ.trans_lt hδcell_δProj) hdc_lt htm_lt
    refine Set.mem_iUnion₂.mpr ⟨s, hs_mem, w, ?_, hφ_w⟩
    exact Set.mem_iUnion₂.mpr ⟨buildDisk z, List.mem_map_of_mem (Finset.mem_toList.mpr hz_act),
      hw_open⟩

/-- Bowen's Lemma 2.3: every uniformly hyperbolic compact invariant flow set `Λ` admits a finite
`CrossSectionFamily B` of pairwise-disjoint compact transverse disks. -/
public theorem exists_crossSectionFamily
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1}
    (B : FlowBracketParams P) :
    Nonempty (CrossSectionFamily B) := by
  classical
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let α : ℝ := min (1 / 4) (min (B.τBr / 2) (P.rBox / (4 * max P.BCh 1 * max P.BCh 1)))
  have hα_pos : 0 < α :=
    lt_min (by norm_num) (lt_min (half_pos B.τBr_pos) (by positivity [P.rBox_pos]))
  by_cases hΛne : Λ.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hΛne
    obtain ⟨a₀, _⟩ := 𝒜.lebesgue x₀ hx₀
    have hα_q : α ≤ 1 / 4 := min_le_left _ _
    have hα_r : α ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    let ε : ℝ := α / 8
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ min (1 / 4) (P.rBox / (4 * max P.BCh 1)) := by
      refine le_min ?_ ?_
      · dsimp only [ε]; linarith
      · have h1 : P.rBox / (4 * max P.BCh 1 * max P.BCh 1) ≤ P.rBox / (4 * max P.BCh 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hge : 1 ≤ max P.BCh 1 := le_max_right _ _
          have hmul : 4 * max P.BCh 1 ≤ 4 * max P.BCh 1 * max P.BCh 1 := by
            nlinarith [hB1_pos]
          exact mul_le_mul_of_nonneg_left hmul P.rBox_pos.le
        dsimp only [ε]; linarith
    let r₀ : ℝ := P.rBox / (4 * max P.BCh 1)
    have hr₀_pos : 0 < r₀ := by positivity [P.rBox_pos]
    -- Step 1: Finite open flow-tube subcover of compact `Λ`.
    let U : M → Set M := fun p ↦
      if hp : p ∈ Λ then
        ⋃ s ∈ Set.Ioo (-(ε / 4)) (ε / 4),
          (fun y ↦ φ s y) '' transDiskOpen h 𝒜 (atlasChartOf 𝒜 a₀ p) p r₀
      else ∅
    have hU_open : ∀ p ∈ Λ, IsOpen (U p) := by
      intro p hp
      simp only [U, hp, ↓reduceDIte]
      have hε4 : ε / 4 ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) := by
        dsimp only [ε]; linarith
      exact (isOpen_flowTube_transDiskOpen P hp (atlasChartOf_spec 𝒜 a₀ hp) le_rfl hε4).2
    have hU_mem : ∀ p ∈ Λ, p ∈ U p := by
      intro p hp
      simp only [U, hp, ↓reduceDIte]
      have hp_src : p ∈ (𝒜.chart (atlasChartOf 𝒜 a₀ p)).source :=
        𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
          (atlasChartOf_spec 𝒜 a₀ hp (Metric.mem_ball_self 𝒜.δAt_pos)))
      refine Set.mem_iUnion₂.mpr ⟨0, ⟨by linarith, by linarith⟩, p, ?_, h.1.zero_apply p⟩
      rw [mem_transDiskOpen_iff_flowBox h 𝒜 hp hp_src]
      exact ⟨0, by simp, by simp [hr₀_pos], flowBox_zero h 𝒜 hp_src⟩
    obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := h.2.1.elim_finite_subcover_image hU_open
      (fun p hp ↦ Set.mem_biUnion hp (hU_mem p hp))
    let Sfin : Finset M := hS_fin.toFinset
    have hSfin_sub : (↑Sfin : Set M) ⊆ Λ := by
      intro p hp; exact hS_sub (hS_fin.mem_toFinset.mp hp)
    -- Step 2: Inductively build pairwise-disjoint disks covering each slice.
    have hind : ∀ (T : Finset M), (↑T : Set M) ⊆ Λ →
        ∃ L : List (DiskSpec h 𝒜 P B),
          L.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.outer d₂.outer) ∧
          ∀ p ∈ T, transDisk h 𝒜 (atlasChartOf 𝒜 a₀ p) p r₀ ∩ Λ ⊆
            ⋃ s ∈ Set.Ioo (-(3 * ε / 4)) (3 * ε / 4),
              (fun y ↦ φ s y) '' (⋃ d ∈ L, d.coreOpen) := by
      intro T
      induction T using Finset.induction with
      | empty =>
          intro _
          exact ⟨[], List.Pairwise.nil, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
      | @insert p T' hpT' ih =>
          intro hsub
          have hpΛ : p ∈ Λ := hsub (Finset.mem_insert_self p T')
          have hT'sub : (↑T' : Set M) ⊆ Λ := fun q hq ↦
            hsub (Finset.mem_insert_of_mem hq)
          obtain ⟨L, hL_pw, hL_cov⟩ := ih hT'sub
          obtain ⟨Lnew, hpw', hnew_cov⟩ := extend_diskList B L hL_pw hε_pos hε_le hpΛ
            (atlasChartOf_spec 𝒜 a₀ hpΛ) hr₀_pos le_rfl
          refine ⟨L ++ Lnew, hpw', fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hnew_cov.trans (Set.iUnion₂_mono fun _ _ ↦ Set.image_mono
              (Set.iUnion₂_mono' fun d hd ↦ ⟨d, List.mem_append_right L hd, subset_rfl⟩))
          · exact (hL_cov q hq').trans (Set.iUnion₂_mono fun _ _ ↦ Set.image_mono
              (Set.iUnion₂_mono' fun d hd ↦ ⟨d, List.mem_append_left Lnew hd, subset_rfl⟩))
    obtain ⟨L, hL_pw, hL_cov⟩ := hind Sfin hSfin_sub
    -- Step 3: Compute uniform return-separation time `τD ∈ (0, α / 8]`.
    let n : ℕ := L.length
    have hdisj : ∀ k l : Fin n, k ≠ l → Disjoint (L[k]).outer (L[l]).outer := by
      intro k l hkl
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
      · exact List.pairwise_iff_get.mp hL_pw k l hlt
      · exact (List.pairwise_iff_get.mp hL_pw l k hgt).symm
    let pairDist : Fin n × Fin n → ℝ := fun kl ↦
      if hkl : kl.1 ≠ kl.2 ∧ ((L[kl.1]).outer ×ˢ (L[kl.2]).outer).Nonempty then
        sInf ((fun q : M × M ↦ dist q.1 q.2) '' ((L[kl.1]).outer ×ˢ (L[kl.2]).outer))
      else 1
    have hpd_pos : ∀ kl : Fin n × Fin n, 0 < pairDist kl := by
      intro kl
      dsimp only [pairDist]
      split_ifs with hkl
      · have hcomp := (L[kl.1]).isCompact_outer.prod (L[kl.2]).isCompact_outer
        obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn hkl.2 continuous_dist.continuousOn
        have hpos : 0 < dist q.1 q.2 := dist_pos.mpr fun heq ↦
          Set.disjoint_left.mp (hdisj kl.1 kl.2 hkl.1) hq.1 (heq ▸ hq.2)
        have hle := le_csInf (hkl.2.image _) (by rintro _ ⟨q', hq', rfl⟩; exact hmin hq')
        exact hpos.trans_le hle
      · exact zero_lt_one
    let DS : Finset ℝ := insert 1 (Finset.univ.image pairDist)
    have hDSne : DS.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let δDisk : ℝ := DS.min' hDSne
    have hδDisk_pos : 0 < δDisk := by
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact zero_lt_one
      · obtain ⟨kl, _, rfl⟩ := Finset.mem_image.mp hv'
        exact hpd_pos kl
    have hδDisk_le : ∀ k l : Fin n, k ≠ l →
        ∀ x ∈ (L[k]).outer, ∀ y ∈ (L[l]).outer, δDisk ≤ dist x y := by
      intro k l hkl x hx y hy
      have hne : ((L[k]).outer ×ˢ (L[l]).outer).Nonempty := ⟨(x, y), hx, hy⟩
      have h1 : δDisk ≤ pairDist (k, l) := Finset.min'_le DS _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pairDist (Finset.mem_univ _)))
      have h2 : pairDist (k, l) =
          sInf ((fun q : M × M ↦ dist q.1 q.2) '' ((L[k]).outer ×ˢ (L[l]).outer)) := by
        dsimp only [pairDist]
        split_ifs with hcond
        · rfl
        · exact absurd ⟨hkl, hne⟩ hcond
      have hbd : BddBelow ((fun q : M × M ↦ dist q.1 q.2) '' ((L[k]).outer ×ˢ (L[l]).outer)) :=
        ⟨0, by rintro _ ⟨q, _, rfl⟩; exact dist_nonneg⟩
      exact h1.trans (h2 ▸ csInf_le hbd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    let Kout : Set M := ⋃ k : Fin n, (L[k]).outer
    have hKout_comp : IsCompact Kout := isCompact_iUnion fun k ↦ (L[k]).isCompact_outer
    have hcomp_out : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Kout) :=
      isCompact_Icc.prod hKout_comp
    have huc_out := Metric.uniformContinuousOn_iff.mp
      (hcomp_out.uniformContinuousOn_of_continuous h.1.contMDiff.continuous.continuousOn)
    obtain ⟨ηs, hηs_pos, hηs⟩ := huc_out δDisk hδDisk_pos
    let τD : ℝ := min (α / 8) (ηs / 2)
    have hτD_pos : 0 < τD := lt_min (by positivity) (half_pos hηs_pos)
    refine ⟨{
      count := n
      chartIdx := fun k ↦ (L[k]).chartIdx
      center := fun k ↦ (L[k]).center
      rad := fun k ↦ (L[k]).rad
      α := α
      τD := τD
      center_mem := fun k ↦ (L[k]).center_mem
      chart_cover := fun k ↦ (L[k]).chart_cover
      rad_pos := fun k ↦ (L[k]).rad_pos
      rad_le_rBox := fun k ↦ (L[k]).rad_le_rBox
      rad_le_br := fun k ↦ (L[k]).rad_le_br
      α_pos := hα_pos
      α_le := le_rfl
      τD_pos := hτD_pos
      τD_le := min_le_left _ _
      cover := fun x hx ↦ by
        obtain ⟨p, hpS, hxU⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
        have hpΛ : p ∈ Λ := hS_sub hpS
        simp only [U, hpΛ, ↓reduceDIte] at hxU
        obtain ⟨s₁, hs₁, y, hy_open, hyx⟩ := Set.mem_iUnion₂.mp hxU
        have hy_Λ : y ∈ Λ := by
          have : y = φ (-s₁) x := by
            rw [← hyx, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
          rw [this]; exact h.mem_of_flow (-s₁) hx
        have hy_td : y ∈ transDisk h 𝒜 (atlasChartOf 𝒜 a₀ p) p r₀ ∩ Λ :=
          ⟨transDiskOpen_subset_transDisk h 𝒜 _ _ _ hy_open, hy_Λ⟩
        have hpSfin : p ∈ Sfin := hS_fin.mem_toFinset.mpr hpS
        obtain ⟨s₂, hs₂, w, hw, hwy⟩ := Set.mem_iUnion₂.mp (hL_cov p hpSfin hy_td)
        obtain ⟨dk, hdk, hwk⟩ := Set.mem_iUnion₂.mp hw
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hdk
        refine Set.mem_iUnion₂.mpr ⟨s₁ + s₂,
          ⟨by dsimp only [ε] at hs₁ hs₂; linarith [hs₁.1, hs₂.1],
            by dsimp only [ε] at hs₁ hs₂; linarith [hs₁.2, hs₂.2]⟩,
          w, Set.mem_iUnion.mpr ⟨k, hwk⟩, ?_⟩
        dsimp only at hyx hwy ⊢
        rw [h.1.add_apply, hwy, hyx]
      return_sep := fun k l x hxk s hs hφxl ↦ by
        have hkl : k = l := by
          by_contra hne
          have hdist_ge : δDisk ≤ dist (φ s x) x := by
            rw [dist_comm]
            exact hδDisk_le k l hne x hxk (φ s x) hφxl
          have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := by
            have h1 : |s| ≤ α / 8 := hs.trans (min_le_left _ _)
            have h2 : |s| ≤ 1 := h1.trans (by linarith [hα_q, hα_pos])
            exact abs_le.mp h2
          have h0_icc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          have hx_K : x ∈ Kout := Set.mem_iUnion.mpr ⟨k, hxk⟩
          have hdp : dist ((s, x) : ℝ × M) (0, x) < ηs := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
            exact (hs.trans (min_le_right _ _)).trans_lt (half_lt_self hηs_pos)
          have hlt := hηs (s, x) ⟨hs_icc, hx_K⟩ (0, x) ⟨h0_icc, hx_K⟩ hdp
          dsimp only at hlt
          rw [h.1.zero_apply] at hlt
          linarith
        subst hkl
        have hs_rBox : |s| ≤ P.rBox / (4 * max P.BCh 1) :=
          (hs.trans (min_le_left _ _)).trans (hε_le.trans (min_le_right _ _))
        have hshift := (dist_on_transDisk_le_of_flow_shift P (L[k]).center_mem (L[k]).chart_cover
          ((L[k]).outer_subset_rBox hφxl) ((L[k]).outer_subset_rBox hxk) hs_rBox).1
        rw [dist_self, mul_zero] at hshift
        exact ⟨rfl, abs_eq_zero.mp (le_antisymm hshift (abs_nonneg s))⟩
    }⟩
  · -- Degenerate empty case `Λ = ∅`.
    refine ⟨{
      count := 0
      chartIdx := fun k ↦ Fin.elim0 k
      center := fun k ↦ Fin.elim0 k
      rad := fun k ↦ Fin.elim0 k
      α := α
      τD := α / 8
      center_mem := fun k ↦ Fin.elim0 k
      chart_cover := fun k ↦ Fin.elim0 k
      rad_pos := fun k ↦ Fin.elim0 k
      rad_le_rBox := fun k ↦ Fin.elim0 k
      rad_le_br := fun k ↦ Fin.elim0 k
      α_pos := hα_pos
      α_le := le_rfl
      τD_pos := by positivity
      τD_le := le_rfl
      cover := fun x hx ↦ (hΛne ⟨x, hx⟩).elim
      return_sep := fun k ↦ Fin.elim0 k
    }⟩

end CrossSectionExistence

end Dynamics
