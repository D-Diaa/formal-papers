module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous
public import TauCeti.MeasureTheory.Measure.Count.Topology
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Compactness.LocallyCompact

import PaperLib.GroupTheory.ArithmeticLattice.Lattice

/-!
# Quotient Haar Measures, Weil Integration, and Radon Lifts

Reusable infrastructure for discrete subgroups of topological groups, Borel measurable sections of
quotient projections, fundamental-domain quotient Haar measures on `G ⧸ H` without finite-measure
assumptions, Weil's integration formula, Bourbaki unfolding on fundamental domains, and invariant
Radon lifts of quotient measures. All declarations are proved unconditionally under standard Lean
axioms.

## Main declarations

* `MeasureTheory.DiagonalIndentation.haarMeasure_eq_count_of_singleton_one`,
  `MeasureTheory.DiagonalIndentation.addHaarMeasure_eq_count_of_singleton_zero`:
  normalized Haar measure on a discrete countable Borel group equals `Measure.count`.
* `MeasureTheory.DiagonalIndentation.finite_inter_mul_inv_of_isCompact`,
  `MeasureTheory.DiagonalIndentation.finite_inter_sub_of_isCompact`,
  `MeasureTheory.DiagonalIndentation.finite_mul_mem_of_isCompact`,
  `MeasureTheory.DiagonalIndentation.card_mul_mem_le_card_inter_mul_inv`:
  compactness finiteness and uniform cardinality bounds for discrete subgroup translates.
* `MeasureTheory.DiagonalIndentation.exists_isCompact_image_quotientGroup_mk_eq`,
  `MeasureTheory.DiagonalIndentation.exists_isCompact_image_quotientAddGroup_mk_eq`:
  compact subsets of `G ⧸ H` lift to compact subsets of `G`.
* `MeasureTheory.DiagonalIndentation.exists_measurable_section_quotientGroup`,
  `MeasureTheory.DiagonalIndentation.exists_measurable_section_quotientAddGroup`,
  `MeasureTheory.DiagonalIndentation.measurable_tsum_mul_out_ennreal`,
  `MeasureTheory.DiagonalIndentation.stronglyMeasurable_tsum_mul_out`,
  `MeasureTheory.DiagonalIndentation.aestronglyMeasurable_tsum_mul_out`:
  Borel measurable sections `s : G ⧸ H → G` of `QuotientGroup.mk` and measurability of coset sums
  `q ↦ ∑' h : H, f ((h : G) * q.out)`.
* `MeasureTheory.DiagonalIndentation.isFundamentalDomain_op_of_commGroup`,
  `MeasureTheory.DiagonalIndentation.isAddFundamentalDomain_op_of_addCommGroup`:
  conversion between left and right subgroup fundamental domains on commutative groups.
* `MeasureTheory.DiagonalIndentation.fundDomainQuotientHaar`,
  `MeasureTheory.DiagonalIndentation.addFundDomainQuotientHaar`,
  `MeasureTheory.DiagonalIndentation.fundDomainQuotientHaar_def`,
  `MeasureTheory.DiagonalIndentation.fundDomainQuotientHaar_apply`,
  `MeasureTheory.DiagonalIndentation.isHaarMeasure_fundDomainQuotientHaar`,
  `MeasureTheory.DiagonalIndentation.quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar`:
  fundamental-domain quotient Haar measure on `G ⧸ H` without finiteness assumptions.
* `MeasureTheory.DiagonalIndentation.quasiMeasurePreserving_quotientGroup_mk`,
  `MeasureTheory.DiagonalIndentation.quotient_measure_image_le`,
  `MeasureTheory.DiagonalIndentation.quotient_measure_image_open_le`,
  `MeasureTheory.DiagonalIndentation.quotient_measure_image_eq_of_subset_fundamentalDomain`,
  `MeasureTheory.DiagonalIndentation.quotient_measure_image_open_eq_of_subset_fundamentalDomain`,
  `MeasureTheory.DiagonalIndentation.map_restrict_quotientGroup_mk_eq_restrict_image`,
  `MeasureTheory.DiagonalIndentation.map_restrict_smul_quotientGroup_mk_eq_restrict_image`,
  `MeasureTheory.DiagonalIndentation.lintegral_eq_lintegral_tsum_quotientHaar`,
  `MeasureTheory.DiagonalIndentation.integrable_iff_integrable_tsum_norm_quotientHaar`,
  `MeasureTheory.DiagonalIndentation.integral_eq_integral_tsum_quotientHaar`,
  `MeasureTheory.DiagonalIndentation.lintegral_comp_quotientMk_restrict`,
  `MeasureTheory.DiagonalIndentation.integrableOn_comp_quotientMk_iff`,
  `MeasureTheory.DiagonalIndentation.integral_comp_quotientMk_restrict`,
  `MeasureTheory.DiagonalIndentation.eq_fundDomainQuotientHaar_of_lintegral_weil`,
  `MeasureTheory.DiagonalIndentation.quotientMeasureEqMeasurePreimage_of_lintegral_weil`,
  and their `C_c(G, ℝ)` counterparts:
  Weil integration, Bourbaki unfolding, and quotient Haar uniqueness.
* `MeasureTheory.DiagonalIndentation.radonLift`,
  `MeasureTheory.DiagonalIndentation.addRadonLift`,
  `MeasureTheory.DiagonalIndentation.radonLift_def`,
  `MeasureTheory.DiagonalIndentation.radonLift_lintegral`,
  `MeasureTheory.DiagonalIndentation.radonLift_isFiniteMeasureOnCompacts`,
  `MeasureTheory.DiagonalIndentation.radonLift_smulInvariant`,
  `MeasureTheory.DiagonalIndentation.radonLift_unique`,
  `MeasureTheory.DiagonalIndentation.radonLift_quotientMeasure`:
  invariant Radon lift of a locally finite quotient measure from `G ⧸ H` to `G`.
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace MeasureTheory.DiagonalIndentation

/-! ### 1. Discrete subgroups and counting Haar measure -/

/-- For compact sets `K₁, K₂` in a `T₂` topological group `G` and a discrete subgroup `H`, only
finitely many elements of `H` lie in `K₁ * K₂⁻¹`. -/
@[to_additive finite_inter_sub_of_isCompact /-- For compact sets `K₁, K₂` in a
`T₂` topological additive group `G` and a discrete additive subgroup `H`, only finitely many
elements of `H` lie in `K₁ - K₂`. -/]
theorem finite_inter_mul_inv_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [DiscreteTopology H]
    {K₁ K₂ : Set G} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {h : H | (h : G) ∈ K₁ * K₂⁻¹}.Finite := by
  have hKc : IsCompact (K₁ * K₂⁻¹) := hK₁.mul hK₂.inv
  have hH_closed : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have hpre_cpt : IsCompact ((Subtype.val : H → G) ⁻¹' (K₁ * K₂⁻¹)) :=
    hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
  exact hpre_cpt.finite_of_discrete

/-- For a compact set `K` in a `T₂` topological group `G` and a discrete subgroup `H`, only
finitely many `h : H` satisfy `(h : G) * x ∈ K`. -/
@[to_additive /-- For a compact set `K` in a `T₂` topological additive group `G` and a discrete
additive subgroup `H`, only finitely many `h : H` satisfy `(h : G) + x ∈ K`. -/]
theorem finite_mul_mem_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [DiscreteTopology H]
    {K : Set G} (hK : IsCompact K) (x : G) :
    {h : H | (h : G) * x ∈ K}.Finite := by
  have hsub : {h : H | (h : G) * x ∈ K} ⊆ {h : H | (h : G) ∈ K * ({x} : Set G)⁻¹} := by
    intro h hh
    exact ⟨(h : G) * x, hh, x⁻¹, inv_mem_inv.mpr (mem_singleton x), mul_inv_cancel_right _ _⟩
  exact (finite_inter_mul_inv_of_isCompact H hK isCompact_singleton).subset hsub

/-- Uniform bound on the number of `h : H` translating `x` into a compact set `K`:
`Nat.card {h : H | (h : G) * x ∈ K} ≤ Nat.card {h : H | (h : G) ∈ K * K⁻¹}`. -/
@[to_additive card_add_mem_le_card_inter_sub /-- Uniform bound on the number of
`h : H` translating `x` into a compact set `K`:
`Nat.card {h : H | (h : G) + x ∈ K} ≤ Nat.card {h : H | (h : G) ∈ K - K}`. -/]
theorem card_mul_mem_le_card_inter_mul_inv {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [DiscreteTopology H]
    {K : Set G} (hK : IsCompact K) (x : G) :
    Nat.card {h : H | (h : G) * x ∈ K} ≤ Nat.card {h : H | (h : G) ∈ K * K⁻¹} := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  rcases Set.eq_empty_or_nonempty {h : H | (h : G) * x ∈ K} with hemp | ⟨h₀, hh₀⟩
  · simp [hemp]
  · refine Set.ncard_le_ncard_of_injOn (fun h : H ↦ h * h₀⁻¹)
      (fun h hh ↦ ?_) (fun h₁ _ h₂ _ heq ↦ mul_right_cancel heq)
      (finite_inter_mul_inv_of_isCompact H hK hK)
    change ((h : G) * (h₀ : G)⁻¹) ∈ K * K⁻¹
    refine ⟨(h : G) * x, hh, ((h₀ : G) * x)⁻¹, inv_mem_inv.mpr hh₀, ?_⟩
    simp [mul_assoc]

/-- On a discrete countable Borel group `H`, any Haar measure `μH` normalized by `μH {1} = 1`
equals the counting measure `Measure.count`. -/
@[to_additive /-- On a discrete countable Borel additive group `H`, any additive Haar measure `μH`
normalized by `μH {0} = 1` equals the counting measure `Measure.count`. -/]
theorem haarMeasure_eq_count_of_singleton_one {H : Type*} [Group H] [Countable H]
    [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [IsHaarMeasure μH] (h1 : μH {(1 : H)} = 1) :
    μH = Measure.count := by
  have : ContinuousMul H := ⟨continuous_of_discreteTopology⟩
  refine Measure.ext_of_singleton fun h ↦ ?_
  rw [haar_singleton μH h, h1, Measure.count_singleton]

/-- Helper wrapper around `TauCeti.exists_seq_isOpen_disjoint_smul` for free left multiplication
by a discrete subgroup `H` on `G`, formulated so `@[to_additive]` translates cleanly. -/
private theorem exists_seq_isOpen_disjoint_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] :
    ∃ V : ℕ → Set G, (∀ n, IsOpen (V n)) ∧
      (∀ n (h : H), h ≠ 1 → Disjoint ((h : G) • V n) (V n)) ∧
      ∀ x : G, ∃ n, x ∈ V n := by
  obtain ⟨V, hVo, hVd, hVcov⟩ := TauCeti.exists_seq_isOpen_disjoint_smul (G := H) (X := G)
  refine ⟨V, hVo, fun n h hh ↦ hVd n h hh, fun x ↦ hVcov x ?_⟩
  change x ∈ TauCeti.freeLocus H G
  rw [TauCeti.mem_freeLocus, Subgroup.eq_bot_iff_forall]
  intro h hh
  rw [MulAction.mem_stabilizer_iff] at hh
  have hh0 : (h : G) * x = x := hh
  have hm : (h : G) * x = 1 * x := hh0.trans (one_mul x).symm
  exact Subtype.ext (mul_right_cancel hm)

/-- Additive counterpart of `exists_seq_isOpen_disjoint_mul`, transported via `Multiplicative G`. -/
private theorem exists_seq_isOpen_disjoint_add {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : AddSubgroup G) [DiscreteTopology H] :
    ∃ V : ℕ → Set G, (∀ n, IsOpen (V n)) ∧
      (∀ n (h : H), h ≠ 0 → Disjoint ((h : G) +ᵥ V n) (V n)) ∧
      ∀ x : G, ∃ n, x ∈ V n := by
  let HM : Subgroup (Multiplicative G) := AddSubgroup.toSubgroup H
  have : DiscreteTopology HM := ‹DiscreteTopology H›
  have : LocallyCompactSpace (Multiplicative G) := ‹LocallyCompactSpace G›
  have : T2Space (Multiplicative G) := ‹T2Space G›
  have : SecondCountableTopology (Multiplicative G) := ‹SecondCountableTopology G›
  obtain ⟨V, hVo, hVd, hVcov⟩ :=
    exists_seq_isOpen_disjoint_mul (G := Multiplicative G) HM
  refine ⟨V, hVo, fun n h hh ↦ ?_, fun x ↦ hVcov (Multiplicative.ofAdd x)⟩
  have hh' : (⟨Multiplicative.ofAdd (h : G), h.2⟩ : HM) ≠ 1 := fun heq ↦
    hh (Subtype.ext (Multiplicative.ofAdd.injective (Subtype.ext_iff.mp heq)))
  exact hVd n ⟨Multiplicative.ofAdd (h : G), h.2⟩ hh'

attribute [to_additive existing] exists_seq_isOpen_disjoint_mul

/-! ### 2. Compact lifting and Borel measurable sections of `QuotientGroup.mk` -/

/-- Every compact subset `K` of a quotient `G ⧸ H` of a locally compact topological group `G`
is the image `QuotientGroup.mk '' K₀` of some compact subset `K₀` of `G`. -/
@[to_additive /-- Every compact subset `K` of a quotient `G ⧸ H` of a locally compact additive
topological group `G` is the image `QuotientAddGroup.mk '' K₀` of some compact subset `K₀` of
`G`. -/]
theorem exists_isCompact_image_quotientGroup_mk_eq {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (H : Subgroup G) [DiscreteTopology H] {K : Set (G ⧸ H)} (hK : IsCompact K) :
    ∃ K₀ : Set G, IsCompact K₀ ∧ (QuotientGroup.mk : G → G ⧸ H) '' K₀ = K := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have hsurj : Surjective (QuotientGroup.mk : G → G ⧸ H) := QuotientGroup.mk_surjective
  obtain ⟨L, hL, hKL⟩ := (QuotientGroup.isOpenMap_coe (N := H)).exists_isCompact_subset_image hK
    (hsurj.range_eq.symm ▸ subset_univ K)
  refine ⟨L ∩ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' K,
    hL.inter_right (hK.isClosed.preimage QuotientGroup.continuous_mk), ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨_, hxK⟩, rfl⟩
    exact hxK
  · intro q hq
    obtain ⟨x, hxL, rfl⟩ := hKL hq
    exact ⟨x, ⟨hxL, hq⟩, rfl⟩

/-- For a discrete subgroup `H` of a second-countable locally compact `T₂` commutative topological
group `G`, there exists a Borel measurable section `s : G ⧸ H → G` of `QuotientGroup.mk`. -/
@[to_additive /-- For a discrete additive subgroup `H` of a second-countable locally compact `T₂`
commutative additive topological group `G`, there exists a Borel measurable section
`s : G ⧸ H → G` of `QuotientAddGroup.mk`. -/]
theorem exists_measurable_section_quotientGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (H : Subgroup G) [DiscreteTopology H] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    ∃ s : G ⧸ H → G, Measurable s ∧ ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q := by
  have : Countable H := H.countable_of_discreteTopology
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  obtain ⟨V, hVo, hVd, hVcov⟩ := exists_seq_isOpen_disjoint_mul H
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ_open : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hinj_V : ∀ n, Set.InjOn π (V n) := fun n x hx y hy hxy ↦ by
    have hrel : x⁻¹ * y ∈ H := QuotientGroup.eq.mp hxy
    have hrel' : y * x⁻¹ ∈ H := by simpa [mul_comm] using hrel
    let h₀ : H := ⟨y * x⁻¹, hrel'⟩
    have hyx : (h₀ : G) • x = y := by
      change y * x⁻¹ * x = y
      simp [mul_assoc]
    by_cases h1 : h₀ = 1
    · have hyx1 : y * x⁻¹ = 1 := Subtype.ext_iff.mp h1
      exact (mul_inv_eq_one.mp hyx1).symm
    · exfalso
      exact Set.disjoint_left.mp (hVd n h₀ h1) ⟨x, hx, hyx⟩ hy
  have hex : ∀ q : G ⧸ H, ∃ n, q ∈ π '' V n := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn⟩ := hVcov x
    exact ⟨n, x, hn, rfl⟩
  classical
  have hloc : ∀ n, ∃ σ : G ⧸ H → G, Measurable σ ∧ ∀ q ∈ π '' V n, π (σ q) = q := fun n ↦ by
    let fV : V n → G ⧸ H := π ∘ Subtype.val
    have hfV_open : IsOpenMap fV := hπ_open.comp (hVo n).isOpenEmbedding_subtypeVal.isOpenMap
    have hemb : IsOpenEmbedding fV := IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hπ_cont.comp continuous_subtype_val) (fun a b hab ↦ Subtype.ext (hinj_V n a.2 b.2 hab))
      hfV_open
    let e := hemb.isEmbedding.toHomeomorph
    let U : Set (G ⧸ H) := Set.range fV
    have hU_eq : U = π '' V n := by
      ext q
      simp [U, fV]
    have hU_meas : MeasurableSet U := hemb.isOpen_range.measurableSet
    let σ₀ : U → G := fun q ↦ (e.symm q).1
    have hσ₀_cont : Continuous σ₀ := continuous_subtype_val.comp e.symm.continuous
    let σ : G ⧸ H → G := fun q ↦ if hq : q ∈ U then σ₀ ⟨q, hq⟩ else 1
    have hσ_meas : Measurable σ := by
      refine measurable_of_restrict_of_restrict_compl hU_meas ?_ ?_
      · have h1 : U.domRestrict σ = σ₀ :=
          funext fun ⟨q, hq⟩ ↦ dite_eq_left_of_eq_true (eq_true hq)
        rw [h1]
        exact hσ₀_cont.measurable
      · have h2 : Uᶜ.domRestrict σ = fun _ ↦ (1 : G) :=
          funext fun ⟨q, hq⟩ ↦ dite_eq_right_of_eq_false (eq_false hq)
        rw [h2]
        exact measurable_const
    refine ⟨σ, hσ_meas, fun q hq ↦ ?_⟩
    have hqU : q ∈ U := hU_eq.symm ▸ hq
    have hσq : σ q = σ₀ ⟨q, hqU⟩ := dite_eq_left_of_eq_true (eq_true hqU)
    rw [hσq]
    change (e (e.symm ⟨q, hqU⟩)).1 = q
    simp
  choose σ hσ_meas hσ_sec using hloc
  refine ⟨fun q ↦ σ (Nat.find (hex q)) q, ?_, fun q ↦ hσ_sec (Nat.find (hex q)) q
    (Nat.find_spec (hex q))⟩
  exact Measurable.find hσ_meas (fun n ↦ (hπ_open (V n) (hVo n)).measurableSet) hex

/-! ### 3. Quotient Haar measure, Weil integration, and Bourbaki unfolding -/

/-- Invariance of the `H`-coset sum `∑' h : H, f ((h : G) * x)` when `QuotientGroup.mk x = q`. -/
@[to_additive]
private lemma tsum_mul_eq_tsum_mul_out {G : Type*} [CommGroup G] {H : Subgroup G}
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (f : G → M) {x : G} {q : G ⧸ H}
    (hx : QuotientGroup.mk x = q) :
    (∑' h : H, f ((h : G) * x)) = ∑' h : H, f ((h : G) * q.out) := by
  have hq : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
  have hrel : x⁻¹ * q.out ∈ H := QuotientGroup.eq.mp (hx.trans hq.symm)
  let h₀ : H := ⟨x⁻¹ * q.out, hrel⟩
  have heq : ∀ h : H, (h : G) * x = ((h * h₀⁻¹ : H) : G) * q.out := fun h ↦ by
    change (h : G) * x = (h : G) * (x⁻¹ * q.out)⁻¹ * q.out
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_comm x q.out, inv_mul_cancel_left]
  simp_rw [heq]
  exact (Equiv.mulRight h₀⁻¹).tsum_eq (fun k : H ↦ f ((k : G) * q.out))

/-- Measurability of the coset sum `q ↦ ∑' h : H, f ((h : G) * q.out)` for measurable
`f : G → ℝ≥0∞` on a commutative locally compact second-countable `T₂` Borel group modulo a discrete
subgroup. -/
@[to_additive /-- Measurability of the coset sum `q ↦ ∑' h : H, f ((h : G) + q.out)` for measurable
`f : G → ℝ≥0∞` on a commutative locally compact second-countable `T₂` Borel additive group modulo a
discrete additive subgroup. -/]
theorem measurable_tsum_mul_out_ennreal {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out) := by
  have : Countable H := H.countable_of_discreteTopology
  obtain ⟨s, hs_meas, hs_sec⟩ := exists_measurable_section_quotientGroup H
  have hcongr : (fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out)) =
      fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * s q) :=
    funext fun q ↦ (tsum_mul_eq_tsum_mul_out f (hs_sec q)).symm
  rw [hcongr]
  exact Measurable.tsum fun h : H ↦ hf.comp ((measurable_const_mul (h : G)).comp hs_meas)

/-- Strong measurability of `q ↦ ∑' h : H, f ((h : G) * q.out)` into a Banach space `E` for
strongly measurable `f : G → E`. -/
@[to_additive /-- Strong measurability of `q ↦ ∑' h : H, f ((h : G) + q.out)` into a Banach space
`E` for strongly measurable `f : G → E`. -/]
theorem stronglyMeasurable_tsum_mul_out {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : G → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out) := by
  have : Countable H := H.countable_of_discreteTopology
  obtain ⟨s, hs_meas, hs_sec⟩ := exists_measurable_section_quotientGroup H
  have hcongr : (fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out)) =
      fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * s q) :=
    funext fun q ↦ (tsum_mul_eq_tsum_mul_out f (hs_sec q)).symm
  rw [hcongr]
  exact StronglyMeasurable.tsum fun h : H ↦
    hf.comp_measurable ((measurable_const_mul (h : G)).comp hs_meas)

/-- On a commutative group `G`, any fundamental domain `D` for the left action of `H : Subgroup G`
is also a fundamental domain for the right action of `H.op`. -/
@[to_additive /-- On a commutative additive group `G`, any additive fundamental domain `D` for the
left action of `H : AddSubgroup G` is also an additive fundamental domain for the right action of
`H.op`. -/]
theorem isFundamentalDomain_op_of_commGroup {G : Type*} [CommGroup G] [MeasurableSpace G]
    {H : Subgroup G} {D : Set G} {μG : Measure G} (hD : IsFundamentalDomain H D μG) :
    IsFundamentalDomain H.op D μG where
  nullMeasurableSet := hD.nullMeasurableSet
  ae_covers := hD.ae_covers.mono fun x ⟨h, hx⟩ ↦
    ⟨⟨MulOpposite.op (h : G), Subgroup.mem_op.mpr h.2⟩, by
      change x * (h : G) ∈ D
      rw [mul_comm]
      exact hx⟩
  aedisjoint := by
    intro a b hab
    have hne : (⟨MulOpposite.unop a.1, Subgroup.mem_op.mp a.2⟩ : H) ≠
        ⟨MulOpposite.unop b.1, Subgroup.mem_op.mp b.2⟩ := fun h ↦
      hab (Subtype.ext (MulOpposite.unop_injective (Subtype.ext_iff.mp h)))
    have ha : (a • D : Set G) =
        (⟨MulOpposite.unop a.1, Subgroup.mem_op.mp a.2⟩ : H) • D := by
      ext y
      simp only [Set.mem_smul_set]
      constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, mul_comm _ _⟩
    have hb : (b • D : Set G) =
        (⟨MulOpposite.unop b.1, Subgroup.mem_op.mp b.2⟩ : H) • D := by
      ext y
      simp only [Set.mem_smul_set]
      constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, mul_comm _ _⟩
    simpa only [Function.onFun, ha, hb] using hD.aedisjoint hne

/-- The fundamental-domain quotient Haar measure `(μG.restrict D).map QuotientGroup.mk` on `G ⧸ H`
induced by a measure `μG` on `G` and a fundamental domain `D : Set G`. -/
@[to_additive addFundDomainQuotientHaar /-- The additive fundamental-domain quotient Haar measure
`(μG.restrict D).map QuotientAddGroup.mk` on `G ⧸ H` induced by a measure `μG` on `G` and a
fundamental domain `D : Set G`. -/]
def fundDomainQuotientHaar {G : Type*} [Group G] {H : Subgroup G} [MeasurableSpace G]
    [MeasurableSpace (G ⧸ H)] (μG : Measure G) (D : Set G) : Measure (G ⧸ H) :=
  (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H)

/-- Definitional unfolding of `MeasureTheory.DiagonalIndentation.fundDomainQuotientHaar`. -/
@[to_additive addFundDomainQuotientHaar_def /-- Definitional unfolding of
`MeasureTheory.DiagonalIndentation.addFundDomainQuotientHaar`. -/]
theorem fundDomainQuotientHaar_def {G : Type*} [Group G] {H : Subgroup G} [MeasurableSpace G]
    [MeasurableSpace (G ⧸ H)] (μG : Measure G) (D : Set G) :
    fundDomainQuotientHaar (H := H) μG D =
      (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) := by
  rfl

/-- Evaluation of `fundDomainQuotientHaar μG D` on a measurable set `A ⊆ G ⧸ H`. -/
@[to_additive (attr := simp) addFundDomainQuotientHaar_apply]
theorem fundDomainQuotientHaar_apply {G : Type*} [Group G] {H : Subgroup G} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) (D : Set G) {A : Set (G ⧸ H)} (hA : MeasurableSet A) :
    fundDomainQuotientHaar (H := H) μG D A = μG ((QuotientGroup.mk ⁻¹' A) ∩ D) := by
  have hπ : Measurable (QuotientGroup.mk : G → G ⧸ H) := QuotientGroup.continuous_mk.measurable
  rw [fundDomainQuotientHaar_def, Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA)]

/-- Every locally compact Hausdorff second-countable commutative topological group is a Polish
space. -/
@[to_additive]
private lemma polishSpace_of_locallyCompact_commGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : PolishSpace G := by
  let u : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have hu : IsUniformGroup G := isUniformGroup_of_commGroup
  have hc : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have hcg : (uniformity G).IsCountablyGenerated := IsUniformGroup.uniformity_countably_generated
  have hm : IsCompletelyMetrizableSpace G := IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact ⟨⟩

section QuotientHaar

/-- For a fundamental domain `D` of a discrete subgroup `H` in a second-countable commutative
Borel group `G`, `fundDomainQuotientHaar μG D` satisfies
`QuotientMeasureEqMeasurePreimage μG (fundDomainQuotientHaar μG D)`. -/
@[to_additive addQuotientMeasureEqMeasurePreimage_addFundDomainQuotientHaar
/-- For an additive fundamental domain `D` of a discrete additive subgroup `H` in a
second-countable commutative Borel additive group `G`, `addFundDomainQuotientHaar μG D` satisfies
`AddQuotientMeasureEqMeasurePreimage μG (addFundDomainQuotientHaar μG D)`. -/]
theorem quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    QuotientMeasureEqMeasurePreimage μG (fundDomainQuotientHaar (H := H) μG D) := by
  have : Countable H := H.countable_of_discreteTopology
  have : Countable H.op := (Subgroup.equivOp H).countable_iff.mp ‹_›
  exact (isFundamentalDomain_op_of_commGroup hD).quotientMeasureEqMeasurePreimage_quotientMeasure

/-- `fundDomainQuotientHaar μG D` is a Haar measure on `G ⧸ H` without any finite-measure or finite
covolume assumption. -/
@[to_additive isAddHaarMeasure_addFundDomainQuotientHaar
/-- `addFundDomainQuotientHaar μG D` is an additive Haar measure on `G ⧸ H` without any
finite-measure or finite covolume assumption. -/]
theorem isHaarMeasure_fundDomainQuotientHaar {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    IsHaarMeasure (fundDomainQuotientHaar (H := H) μG D) := by
  have : PolishSpace G := polishSpace_of_locallyCompact_commGroup
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : Countable H := H.countable_of_discreteTopology
  have hDop : IsFundamentalDomain H.op D μG := isFundamentalDomain_op_of_commGroup hD
  have : HasFundamentalDomain H.op G μG := ⟨⟨D, hDop⟩⟩
  have : QuotientMeasureEqMeasurePreimage μG (fundDomainQuotientHaar (H := H) μG D) :=
    quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar μG hD
  have hleft : (fundDomainQuotientHaar (H := H) μG D).IsMulLeftInvariant :=
    QuotientMeasureEqMeasurePreimage.mulInvariantMeasure_quotient μG
  have hfin : IsFiniteMeasureOnCompacts (fundDomainQuotientHaar (H := H) μG D) := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨K₀, hK₀, hK₀_eq⟩ := exists_isCompact_image_quotientGroup_mk_eq H hK
    rw [fundDomainQuotientHaar_apply μG D hK.measurableSet, ← hK₀_eq]
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (QuotientGroup.mk '' K₀) =
        ⋃ h : H, (h : G) • K₀ := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion, mem_smul_set]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hrel : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hyx
        refine ⟨⟨x * y⁻¹, by simpa [mul_comm] using hrel⟩, y, hy, ?_⟩
        change x * y⁻¹ * y = x
        simp [mul_assoc]
      · rintro ⟨h, y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        change QuotientGroup.mk y = QuotientGroup.mk (h.1 * y)
        rw [mul_comm, QuotientGroup.mk_mul_of_mem y h.2]
    rw [hpre, iUnion_inter]
    calc
      μG (⋃ h : H, (h : G) • K₀ ∩ D) ≤ ∑' h : H, μG ((h : G) • K₀ ∩ D) := measure_iUnion_le _
      _ = μG K₀ := (hD.measure_eq_tsum K₀).symm
      _ < ∞ := hK₀.measure_lt_top
  have hopen : (fundDomainQuotientHaar (H := H) μG D).IsOpenPosMeasure := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [fundDomainQuotientHaar_apply μG D hU.measurableSet]
    intro h0
    obtain ⟨q, hqU⟩ := hUne
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hpre_open : IsOpen ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' U) :=
      hU.preimage QuotientGroup.continuous_mk
    refine (hpre_open.measure_ne_zero μG ⟨x₀, hqU⟩) ?_
    refine hD.measure_zero_of_invariant _ (fun h ↦ ?_) h0
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage]
    change QuotientGroup.mk ((h⁻¹ : H).1 * y) ∈ U ↔ QuotientGroup.mk y ∈ U
    rw [mul_comm, QuotientGroup.mk_mul_of_mem y (h⁻¹).2]
  exact { toIsFiniteMeasureOnCompacts := hfin, toIsMulLeftInvariant := hleft,
          toIsOpenPosMeasure := hopen }

section WeilAndUnfolding

/-- Helper: `hDop.projection_respects_measure μGH` expressed using `QuotientGroup.mk`. -/
@[to_additive addProjection_eq_map_quotientAddGroup_mk]
private lemma projection_eq_map_quotientGroup_mk {G : Type*} [CommGroup G] [MeasurableSpace G]
    {H : Subgroup G} (μG : Measure G) (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    μGH = (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) :=
  (isFundamentalDomain_op_of_commGroup hD).projection_respects_measure μGH

/-- Helper: evaluation of `μGH` on a measurable set `A ⊆ G ⧸ H` via `QuotientGroup.mk`. -/
@[to_additive addProjection_apply_quotientAddGroup_mk]
private lemma projection_apply_quotientGroup_mk {G : Type*} [CommGroup G] [MeasurableSpace G]
    {H : Subgroup G} (μG : Measure G) (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {A : Set (G ⧸ H)} (hA : MeasurableSet A) :
    μGH A = μG ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ D) := by
  rw [projection_eq_map_quotientGroup_mk μG μGH hD,
    Measure.map_apply QuotientGroup.measurable_coe hA,
    Measure.restrict_apply (QuotientGroup.measurable_coe hA)]

/-- **Bourbaki fundamental domain unfolding (Lebesgue integral)**: for any `μGH`-a.e. measurable
`g : G ⧸ H → ℝ≥0∞`, `∫⁻ x in D, g (QuotientGroup.mk x) ∂μG = ∫⁻ q, g q ∂μGH`. -/
@[to_additive lintegral_comp_quotientAddMk_restrict
/-- **Bourbaki fundamental domain unfolding (Lebesgue integral, additive)**: for any `μGH`-a.e.
measurable `g : G ⧸ H → ℝ≥0∞`,
`∫⁻ x in D, g (QuotientAddGroup.mk x) ∂μG = ∫⁻ q, g q ∂μGH`. -/]
theorem lintegral_comp_quotientMk_restrict {G : Type*} [CommGroup G] [MeasurableSpace G]
    {H : Subgroup G} (μG : Measure G) (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {g : G ⧸ H → ℝ≥0∞} (hg : AEMeasurable g μGH) :
    ∫⁻ x in D, g (QuotientGroup.mk x) ∂μG = ∫⁻ q, g q ∂μGH := by
  have hmap : μGH = (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) :=
    projection_eq_map_quotientGroup_mk μG μGH hD
  rw [hmap] at hg ⊢
  exact (lintegral_map' hg QuotientGroup.measurable_coe.aemeasurable).symm

/-- The quotient projection `QuotientGroup.mk : G → G ⧸ H` is quasi-measure-preserving from `μG`
to any quotient measure `μGH` satisfying `QuotientMeasureEqMeasurePreimage μG μGH`. -/
@[to_additive /-- The additive quotient projection `QuotientAddGroup.mk : G → G ⧸ H` is
quasi-measure-preserving from `μG` to any quotient measure `μGH` satisfying
`AddQuotientMeasureEqMeasurePreimage μG μGH`. -/]
theorem quasiMeasurePreserving_quotientGroup_mk {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    QuasiMeasurePreserving (QuotientGroup.mk : G → G ⧸ H) μG μGH := by
  have : Countable H := H.countable_of_discreteTopology
  have : Countable H.op := (Subgroup.equivOp H).countable_iff.mp ‹_›
  have hDop : IsFundamentalDomain H.op D μG := isFundamentalDomain_op_of_commGroup hD
  refine ⟨QuotientGroup.measurable_coe.aemeasurable, ?_⟩
  rw [projection_eq_map_quotientGroup_mk μG μGH hD]
  exact hDop.absolutelyContinuous_map

@[to_additive]
private lemma measurableSet_image_quotientGroup_mk_of_isOpen {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
    [MeasurableSpace G] [BorelSpace G] {U : Set G} (hU : IsOpen U) :
    MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U) := by
  refine measurableSet_quotient.mpr ?_
  have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (QuotientGroup.mk '' U) =
      ⋃ h : H, ((h : G) * ·) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hrel : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hyx
      have hrel' : y * x⁻¹ ∈ H := by
        have hinv : (y⁻¹ * x)⁻¹ ∈ H := H.inv_mem hrel
        simpa [mul_inv_rev, inv_inv, mul_comm] using hinv
      refine ⟨⟨y * x⁻¹, hrel'⟩, ?_⟩
      change y * x⁻¹ * x ∈ U
      simpa [mul_assoc] using hy
    · rintro ⟨h, hh⟩
      refine ⟨(h : G) * x, hh, ?_⟩
      rw [mul_comm, QuotientGroup.mk_mul_of_mem x h.2]
  rw [hpre]
  exact (isOpen_iUnion fun h : H ↦ hU.preimage (continuous_const_mul (h : G))).measurableSet

section WeilAndUnfoldingBase

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G]

/-- Helper: if `f₁ =ᵐ[μG] f₂`, then for `μGH`-a.e. `q : G ⧸ H`, `f₁` and `f₂` agree along the
entire `H`-coset of `q.out`. -/
@[to_additive ae_addCoset_eq_of_ae_eq]
private lemma ae_coset_eq_of_ae_eq
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {α : Type*} {f₁ f₂ : G → α} (heq : f₁ =ᵐ[μG] f₂) :
    ∀ᵐ q : G ⧸ H ∂μGH, ∀ h : H, f₁ ((h : G) * q.out) = f₂ ((h : G) * q.out) := by
  have : Countable H := H.countable_of_discreteTopology
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ :=
    exists_measurable_superset_of_null (heq : μG {x : G | f₁ x ≠ f₂ x} = 0)
  let N : Set G := ⋃ h : H, ((h : G) * ·) ⁻¹' N₀
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun h : H ↦ hN₀_meas.preimage (measurable_const_mul (h : G))
  have hN_null : μG N = 0 :=
    measure_iUnion_null fun h : H ↦ by rw [measure_preimage_mul, hN₀_null]
  let B : Set (G ⧸ H) := (QuotientGroup.mk : G → G ⧸ H) '' N
  have hpreB : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' B = N := by
    ext x
    simp only [B, mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hyN, hyx⟩
      obtain ⟨h, hh⟩ := mem_iUnion.mp hyN
      have hrel : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hyx
      have hrel' : y * x⁻¹ ∈ H := by
        have hinv : (y⁻¹ * x)⁻¹ ∈ H := H.inv_mem hrel
        simpa [mul_inv_rev, inv_inv, mul_comm] using hinv
      refine mem_iUnion.mpr ⟨⟨(h : G) * (y * x⁻¹), H.mul_mem h.2 hrel'⟩, ?_⟩
      change (h : G) * (y * x⁻¹) * x ∈ N₀
      simpa [mul_assoc] using hh
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hB_null : μGH B = 0 := by
    rw [projection_apply_quotientGroup_mk μG μGH hD (measurableSet_quotient.mpr (hpreB ▸ hN_meas)),
      hpreB]
    exact measure_mono_null inter_subset_left hN_null
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) hB_null
  push Not at hq
  obtain ⟨h, hh⟩ := hq
  exact ⟨q.out, mem_iUnion.mpr ⟨h, hN₀_sub hh⟩, QuotientGroup.out_eq' q⟩

/-- Subadditivity of quotient measure on images: whenever `QuotientGroup.mk '' U` is measurable,
`μGH (QuotientGroup.mk '' U) ≤ μG U`. -/
@[to_additive addQuotient_measure_image_le
/-- Subadditivity of additive quotient measure on images: whenever `QuotientAddGroup.mk '' U` is
measurable, `μGH (QuotientAddGroup.mk '' U) ≤ μG U`. -/]
theorem quotient_measure_image_le
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : Set G} (hU_img : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U)) :
    μGH ((QuotientGroup.mk : G → G ⧸ H) '' U) ≤ μG U := by
  have : Countable H := H.countable_of_discreteTopology
  rw [projection_apply_quotientGroup_mk μG μGH hD hU_img]
  have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (QuotientGroup.mk '' U) =
      ⋃ h : H, (h : G) • U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, mem_smul_set]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hrel : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hyx
      refine ⟨⟨x * y⁻¹, by simpa [mul_comm] using hrel⟩, y, hy, ?_⟩
      change x * y⁻¹ * y = x
      simp [mul_assoc]
    · rintro ⟨h, y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      change QuotientGroup.mk y = QuotientGroup.mk (h.1 * y)
      rw [mul_comm, QuotientGroup.mk_mul_of_mem y h.2]
  rw [hpre, iUnion_inter]
  exact (measure_iUnion_le _).trans_eq (hD.measure_eq_tsum U).symm

/-- If `U ⊆ D` and `QuotientGroup.mk '' U` is measurable, then
`μGH (QuotientGroup.mk '' U) = μG U`. -/
@[to_additive addQuotient_measure_image_eq_of_subset_fundamentalDomain
/-- If `U ⊆ D` and `QuotientAddGroup.mk '' U` is measurable, then
`μGH (QuotientAddGroup.mk '' U) = μG U`. -/]
theorem quotient_measure_image_eq_of_subset_fundamentalDomain
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : Set G} (hUD : U ⊆ D) (hU_img : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U)) :
    μGH ((QuotientGroup.mk : G → G ⧸ H) '' U) = μG U := by
  refine le_antisymm (quotient_measure_image_le μG μGH hD hU_img) ?_
  rw [projection_apply_quotientGroup_mk μG μGH hD hU_img]
  exact measure_mono (subset_inter (subset_preimage_image _ U) hUD)

/-- Open-set specialization of `quotient_measure_image_le`: for any open `U : Set G`,
`μGH (QuotientGroup.mk '' U) ≤ μG U`. -/
@[to_additive addQuotient_measure_image_open_le
/-- Open-set specialization of `addQuotient_measure_image_le`: for any open `U : Set G`,
`μGH (QuotientAddGroup.mk '' U) ≤ μG U`. -/]
theorem quotient_measure_image_open_le
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : Set G} (hU : IsOpen U) :
    μGH ((QuotientGroup.mk : G → G ⧸ H) '' U) ≤ μG U :=
  quotient_measure_image_le μG μGH hD (measurableSet_image_quotientGroup_mk_of_isOpen hU)

/-- Open-set specialization of `quotient_measure_image_eq_of_subset_fundamentalDomain`: if `U ⊆ D`
is open, then `μGH (QuotientGroup.mk '' U) = μG U`. -/
@[to_additive addQuotient_measure_image_open_eq_of_subset_fundamentalDomain
/-- Open-set specialization of `addQuotient_measure_image_eq_of_subset_fundamentalDomain`: if
`U ⊆ D` is open, then `μGH (QuotientAddGroup.mk '' U) = μG U`. -/]
theorem quotient_measure_image_open_eq_of_subset_fundamentalDomain
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : Set G} (hUD : U ⊆ D) (hU : IsOpen U) :
    μGH ((QuotientGroup.mk : G → G ⧸ H) '' U) = μG U :=
  quotient_measure_image_eq_of_subset_fundamentalDomain μG μGH hD hUD
    (measurableSet_image_quotientGroup_mk_of_isOpen hU)

/-- For an open subset `U ⊆ D` of a fundamental domain `D`, the pushforward of `μG.restrict U`
along `QuotientGroup.mk` equals `μGH.restrict (QuotientGroup.mk '' U)`. -/
@[to_additive /-- For an open subset `U ⊆ D` of an additive fundamental domain `D`, the pushforward
of `μG.restrict U` along `QuotientAddGroup.mk` equals `μGH.restrict (QuotientAddGroup.mk '' U)`. -/]
theorem map_restrict_quotientGroup_mk_eq_restrict_image
    (μG : Measure G) (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : Set G} (hUD : U ⊆ D) (hU : IsOpen U) :
    (μG.restrict U).map (QuotientGroup.mk : G → G ⧸ H) =
      μGH.restrict ((QuotientGroup.mk : G → G ⧸ H) '' U) := by
  have : Countable H := H.countable_of_discreteTopology
  have hπU_meas : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' U) :=
    measurableSet_image_quotientGroup_mk_of_isOpen hU
  ext A hA
  rw [Measure.map_apply QuotientGroup.measurable_coe hA,
    Measure.restrict_apply (QuotientGroup.measurable_coe hA),
    Measure.restrict_apply hA,
    projection_apply_quotientGroup_mk μG μGH hD (hA.inter hπU_meas),
    preimage_inter, inter_assoc]
  refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · have hemp : ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ U) \
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩
          ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' U) ∩ D)) = ∅ := by
      ext z
      simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hzA, hzU⟩, hnot⟩
      exact hnot ⟨hzA, ⟨z, hzU, rfl⟩, hUD hzU⟩
    rw [hemp, measure_empty]
  · have hsub : ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' U) ∩ D)) \
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ U) ⊆
        ⋃ h : {h : H // h ≠ 1}, ((h.1 : H) • D) ∩ D := by
      rintro z ⟨⟨hzA, ⟨w, hwU, hwz⟩, hzD⟩, hnot⟩
      have hznotU : z ∉ U := fun hzU ↦ hnot ⟨hzA, hzU⟩
      have hrel : w⁻¹ * z ∈ H := QuotientGroup.eq.mp hwz
      have hrel' : z * w⁻¹ ∈ H := by simpa [mul_comm] using hrel
      let h : H := ⟨z * w⁻¹, hrel'⟩
      have hne : h ≠ 1 := by
        intro h1
        have hzw : z * w⁻¹ = 1 := Subtype.ext_iff.mp h1
        have hzeq : z = w := mul_inv_eq_one.mp hzw
        exact hznotU (hzeq ▸ hwU)
      refine mem_iUnion.mpr ⟨⟨h, hne⟩, ⟨w, hUD hwU, ?_⟩, hzD⟩
      change z * w⁻¹ * w = z
      simp [mul_assoc]
    refine measure_mono_null hsub (measure_iUnion_null fun h ↦ ?_)
    have hdisj : AEDisjoint μG (h.1 • D) ((1 : H) • D) := hD.aedisjoint h.2
    rw [one_smul] at hdisj
    exact hdisj

/-- Translated version of `map_restrict_quotientGroup_mk_eq_restrict_image`: for an open subset
`U ⊆ D` of a fundamental domain `D` and any `x : G`, the pushforward of `μG.restrict (x • U)`
along `QuotientGroup.mk` equals `μGH.restrict (QuotientGroup.mk x • QuotientGroup.mk '' U)`. -/
@[to_additive /-- Translated version of `map_restrict_quotientAddGroup_mk_eq_restrict_image`: for an
open subset `U ⊆ D` of an additive fundamental domain `D` and any `x : G`, the pushforward of
`μG.restrict (x +ᵥ U)` along `QuotientAddGroup.mk` equals
`μGH.restrict (QuotientAddGroup.mk x +ᵥ QuotientAddGroup.mk '' U)`. -/]
theorem map_restrict_smul_quotientGroup_mk_eq_restrict_image [BorelSpace (G ⧸ H)]
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H)) [μGH.IsMulLeftInvariant]
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : Set G} (hUD : U ⊆ D) (hU : IsOpen U) (x : G) :
    (μG.restrict (x • U)).map (QuotientGroup.mk : G → G ⧸ H) =
      μGH.restrict ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U)) := by
  have hmap := map_restrict_quotientGroup_mk_eq_restrict_image μG μGH hD hUD hU
  ext A hA
  rw [Measure.map_apply QuotientGroup.measurable_coe hA,
    Measure.restrict_apply (QuotientGroup.measurable_coe hA),
    Measure.restrict_apply hA]
  have hpreG : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ x • U =
      (fun y : G ↦ x⁻¹ * y) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((fun q : G ⧸ H ↦ (QuotientGroup.mk x)⁻¹ * q) '' A) ∩
          U) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_image]
    constructor
    · rintro ⟨hyA, hyU⟩
      refine ⟨⟨QuotientGroup.mk y, hyA, ?_⟩, hyU⟩
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    · rintro ⟨⟨q, hqA, hqy⟩, hyU⟩
      have hqy' : QuotientGroup.mk y = q := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hqy
        exact (mul_left_cancel hqy).symm
      exact ⟨hqy' ▸ hqA, hyU⟩
  have hpreGH : A ∩ (QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U) =
      (fun q : G ⧸ H ↦ (QuotientGroup.mk x)⁻¹ * q) ⁻¹'
        (((fun q : G ⧸ H ↦ (QuotientGroup.mk x)⁻¹ * q) '' A) ∩
          ((QuotientGroup.mk : G → G ⧸ H) '' U)) := by
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_image]
    constructor
    · rintro ⟨hqA, hqU⟩
      exact ⟨⟨q, hqA, rfl⟩, hqU⟩
    · rintro ⟨⟨r, hrA, hrq⟩, hqU⟩
      exact ⟨(mul_left_cancel hrq) ▸ hrA, hqU⟩
  have hA'_meas : MeasurableSet ((fun q : G ⧸ H ↦ (QuotientGroup.mk x)⁻¹ * q) '' A) := by
    have heq : (fun q : G ⧸ H ↦ (QuotientGroup.mk x)⁻¹ * q) '' A =
        (fun q : G ⧸ H ↦ QuotientGroup.mk x * q) ⁻¹' A := by
      ext q
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨r, hrA, rfl⟩
        simpa [mul_assoc] using hrA
      · intro hq
        exact ⟨QuotientGroup.mk x * q, hq, by simp⟩
    rw [heq]
    exact hA.preimage (measurable_const_mul _)
  rw [hpreG, measure_preimage_mul, hpreGH, measure_preimage_mul]
  have happly := congrArg (fun m : Measure (G ⧸ H) ↦
    m ((fun q : G ⧸ H ↦ (QuotientGroup.mk x)⁻¹ * q) '' A)) hmap
  rw [Measure.map_apply QuotientGroup.measurable_coe hA'_meas,
    Measure.restrict_apply (QuotientGroup.measurable_coe hA'_meas),
    Measure.restrict_apply hA'_meas] at happly
  exact happly

end WeilAndUnfoldingBase

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]

/-- Almost-everywhere strong measurability of `q ↦ ∑' h : H, f ((h : G) * q.out)` into a Banach
space `E` for `μG`-a.e. strongly measurable `f : G → E`. -/
@[to_additive /-- Almost-everywhere strong measurability of `q ↦ ∑' h : H, f ((h : G) + q.out)`
into a Banach space `E` for `μG`-a.e. strongly measurable `f : G → E`. -/]
theorem aestronglyMeasurable_tsum_mul_out
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : G → E} (hf : AEStronglyMeasurable f μG) :
    AEStronglyMeasurable (fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out)) μGH := by
  refine ⟨fun q : G ⧸ H ↦ ∑' h : H, hf.mk f ((h : G) * q.out),
    stronglyMeasurable_tsum_mul_out H hf.stronglyMeasurable_mk, ?_⟩
  filter_upwards [ae_coset_eq_of_ae_eq μG μGH hD hf.ae_eq_mk] with q hq
  exact tsum_congr hq

/-- **Weil's integration formula (Lebesgue integral)**: for any measurable `f : G → ℝ≥0∞` and any
quotient measure `μGH` satisfying `QuotientMeasureEqMeasurePreimage μG μGH`,
`∫⁻ x, f x ∂μG = ∫⁻ q, (∑' h : H, f ((h : G) * q.out)) ∂μGH`. -/
@[to_additive lintegral_eq_lintegral_tsum_addQuotientHaar
/-- **Weil's integration formula (Lebesgue integral, additive)**: for any measurable `f : G → ℝ≥0∞`
and any quotient measure `μGH` satisfying `AddQuotientMeasureEqMeasurePreimage μG μGH`,
`∫⁻ x, f x ∂μG = ∫⁻ q, (∑' h : H, f ((h : G) + q.out)) ∂μGH`. -/]
theorem lintegral_eq_lintegral_tsum_quotientHaar
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μG = ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH := by
  have : Countable H := H.countable_of_discreteTopology
  rw [projection_eq_map_quotientGroup_mk μG μGH hD,
    lintegral_map (measurable_tsum_mul_out_ennreal H hf) QuotientGroup.measurable_coe]
  have hcongr : ∀ x : G, (∑' h : H, f ((h : G) * (QuotientGroup.mk x : G ⧸ H).out)) =
      ∑' h : H, f ((h : G) * x) :=
    fun x ↦ (tsum_mul_eq_tsum_mul_out f rfl).symm
  simp_rw [hcongr]
  rw [lintegral_tsum (f := fun (h : H) (x : G) ↦ f ((h : G) * x))
      (fun h ↦ (hf.comp (measurable_const_mul (h : G))).aemeasurable),
    hD.lintegral_eq_tsum'' f]
  rfl

/-- **Weil's integrability characterization**: `f : G → E` is `μG`-integrable if and only if it is
`μG`-a.e. strongly measurable, `Summable fun h : H ↦ ‖f ((h : G) * q.out)‖` for `μGH`-a.e. `q`, and
`q ↦ ∑' h : H, ‖f ((h : G) * q.out)‖` is `μGH`-integrable. -/
@[to_additive integrable_iff_integrable_tsum_norm_addQuotientHaar
/-- **Weil's integrability characterization (additive)**: `f : G → E` is `μG`-integrable if and
only if it is `μG`-a.e. strongly measurable,
`Summable fun h : H ↦ ‖f ((h : G) + q.out)‖` for `μGH`-a.e. `q`, and
`q ↦ ∑' h : H, ‖f ((h : G) + q.out)‖` is `μGH`-integrable. -/]
theorem integrable_iff_integrable_tsum_norm_quotientHaar
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {E : Type*} [NormedAddCommGroup E] {f : G → E} :
    Integrable f μG ↔
      AEStronglyMeasurable f μG ∧
      (∀ᵐ q : G ⧸ H ∂μGH, Summable fun h : H ↦ ‖f ((h : G) * q.out)‖) ∧
      Integrable (fun q : G ⧸ H ↦ ∑' h : H, ‖f ((h : G) * q.out)‖) μGH := by
  have : Countable H := H.countable_of_discreteTopology
  constructor
  · intro hf
    let f₀ : G → E := hf.aestronglyMeasurable.mk f
    let fn : G → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ
    have hfn_meas : Measurable fn := hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
    have hae_coset : ∀ᵐ q : G ⧸ H ∂μGH, ∀ h : H, f ((h : G) * q.out) = f₀ ((h : G) * q.out) :=
      ae_coset_eq_of_ae_eq μG μGH hD hf.aestronglyMeasurable.ae_eq_mk
    have hlint : ∫⁻ q : G ⧸ H, (∑' h : H, fn ((h : G) * q.out)) ∂μGH < ∞ := by
      rw [← lintegral_eq_lintegral_tsum_quotientHaar μG μGH hD hfn_meas,
        lintegral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦
          congrArg (‖·‖ₑ) hx)]
      exact hf.hasFiniteIntegral
    have hae_fin : ∀ᵐ q : G ⧸ H ∂μGH, (∑' h : H, fn ((h : G) * q.out)) < ∞ :=
      ae_lt_top (measurable_tsum_mul_out_ennreal H hfn_meas) hlint.ne
    have hae_sum : ∀ᵐ q : G ⧸ H ∂μGH, Summable fun h : H ↦ ‖f ((h : G) * q.out)‖ := by
      filter_upwards [hae_fin, hae_coset] with q hq_fin hq_eq
      have hsum_nn : Summable fun h : H ↦ ‖f₀ ((h : G) * q.out)‖₊ :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [fn, eNorm_eq_nnNorm] using hq_fin.ne)
      exact (NNReal.summable_coe.mpr hsum_nn).congr fun h ↦ by
        change (‖f₀ ((h : G) * q.out)‖ : ℝ) = ‖f ((h : G) * q.out)‖
        rw [hq_eq h]
    have hae_meas_norm : AEStronglyMeasurable
        (fun q : G ⧸ H ↦ ∑' h : H, ‖f ((h : G) * q.out)‖) μGH :=
      aestronglyMeasurable_tsum_mul_out μG μGH hD hf.norm.aestronglyMeasurable
    refine ⟨hf.aestronglyMeasurable, hae_sum, hae_meas_norm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint
    filter_upwards [hae_sum, hae_coset] with q hq_sum hq_eq
    have hnonneg : 0 ≤ ∑' h : H, ‖f ((h : G) * q.out)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    rw [Real.eNorm_eq_ofReal hnonneg,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hq_sum]
    refine le_of_eq (tsum_congr fun h ↦ ?_)
    rw [hq_eq h, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  · rintro ⟨hf_meas, hae_sum, hf_int⟩
    refine ⟨hf_meas, ?_⟩
    let f₀ : G → E := hf_meas.mk f
    let fn : G → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ
    have hfn_meas : Measurable fn := hf_meas.stronglyMeasurable_mk.eNorm
    have hae_coset : ∀ᵐ q : G ⧸ H ∂μGH, ∀ h : H, f ((h : G) * q.out) = f₀ ((h : G) * q.out) :=
      ae_coset_eq_of_ae_eq μG μGH hD hf_meas.ae_eq_mk
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_congr_ae (hf_meas.ae_eq_mk.mono fun x hx ↦ congrArg (‖·‖ₑ) hx),
      lintegral_eq_lintegral_tsum_quotientHaar μG μGH hD hfn_meas]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf_int.hasFiniteIntegral
    filter_upwards [hae_sum, hae_coset] with q hq_sum hq_eq
    have hnonneg : 0 ≤ ∑' h : H, ‖f ((h : G) * q.out)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    rw [Real.eNorm_eq_ofReal hnonneg,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hq_sum]
    refine le_of_eq (tsum_congr fun h ↦ ?_)
    rw [hq_eq h, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]

/-- **Weil's integration formula (Bochner integral)**: for any `μG`-integrable `f : G → E` into a
normed `ℝ`-space `E` and any quotient measure `μGH` satisfying
`QuotientMeasureEqMeasurePreimage μG μGH`,
`∫ x, f x ∂μG = ∫ q, (∑' h : H, f ((h : G) * q.out)) ∂μGH`. -/
@[to_additive integral_eq_integral_tsum_addQuotientHaar
/-- **Weil's integration formula (Bochner integral, additive)**: for any `μG`-integrable
`f : G → E` into a normed `ℝ`-space `E` and any quotient measure `μGH` satisfying
`AddQuotientMeasureEqMeasurePreimage μG μGH`,
`∫ x, f x ∂μG = ∫ q, (∑' h : H, f ((h : G) + q.out)) ∂μGH`. -/]
theorem integral_eq_integral_tsum_quotientHaar
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μG) :
    ∫ x, f x ∂μG = ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  have : Countable H := H.countable_of_discreteTopology
  have hae_meas : AEStronglyMeasurable (fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out)) μGH :=
    aestronglyMeasurable_tsum_mul_out μG μGH hD hf.aestronglyMeasurable
  have hmap : μGH = (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) :=
    projection_eq_map_quotientGroup_mk μG μGH hD
  rw [hmap] at hae_meas ⊢
  rw [integral_map QuotientGroup.measurable_coe.aemeasurable hae_meas]
  have hcongr : ∀ x : G, (∑' h : H, f ((h : G) * (QuotientGroup.mk x : G ⧸ H).out)) =
      ∑' h : H, f (h • x) :=
    fun x ↦ (tsum_mul_eq_tsum_mul_out f rfl).symm
  simp_rw [hcongr]
  have hswap := integral_tsum (μ := μG.restrict D) (f := fun (h : H) (x : G) ↦ f (h • x))
    (fun h ↦ (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_smul h μG).quasiMeasurePreserving).restrict)
    (by
      rw [← hD.lintegral_eq_tsum'' (‖f ·‖ₑ)]
      exact hf.hasFiniteIntegral.ne)
  exact (hD.integral_eq_tsum'' f hf).trans hswap.symm

/-- Descent of `AEStronglyMeasurable` along `QuotientGroup.mk` from `μG.restrict D` to `μGH`. -/
@[to_additive aestronglyMeasurable_of_comp_quotientAddMk_restrict]
private lemma aestronglyMeasurable_of_comp_quotientMk_restrict
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {E : Type*} [NormedAddCommGroup E] {g : G ⧸ H → E}
    (hgD : AEStronglyMeasurable (fun x ↦ g (QuotientGroup.mk x)) (μG.restrict D)) :
    AEStronglyMeasurable g μGH := by
  have : Countable H := H.countable_of_discreteTopology
  obtain ⟨s, hs_meas, hs_sec⟩ := exists_measurable_section_quotientGroup H
  obtain ⟨D₀, hD₀_sub, hD₀_meas, hD₀_ae⟩ := hD.nullMeasurableSet.exists_measurable_subset_ae_eq
  obtain ⟨e, he⟩ := exists_surjective_nat H
  classical
  let p : ℕ → G ⧸ H → Prop := fun n q ↦ (e n : G) * s q ∈ D₀
  have hp_meas : ∀ n, MeasurableSet {q : G ⧸ H | p n q} := fun n ↦
    hD₀_meas.preimage ((measurable_const_mul (e n : G)).comp hs_meas)
  let hex_p : G ⧸ H → Prop := fun q ↦ ∃ n, p n q
  have hS_meas : MeasurableSet {q : G ⧸ H | hex_p q} := by
    have heq : {q : G ⧸ H | hex_p q} = ⋃ n, {q : G ⧸ H | p n q} := by
      ext q
      simp [hex_p]
    rw [heq]
    exact MeasurableSet.iUnion hp_meas
  let p' : ℕ → G ⧸ H → Prop := fun n q ↦ if hex_p q then p n q else True
  have hp'_ex : ∀ q, ∃ n, p' n q := fun q ↦ by
    by_cases hq : hex_p q
    · have ⟨n, hn⟩ := hq
      exact ⟨n, by simp [p', hq, hn]⟩
    · exact ⟨0, by simp [p', hq]⟩
  have hp'_meas : ∀ n, MeasurableSet {q : G ⧸ H | p' n q} := fun n ↦ by
    have heq : {q : G ⧸ H | p' n q} = ({q | hex_p q} ∩ {q | p n q}) ∪ {q | hex_p q}ᶜ := by
      ext q
      by_cases hq : hex_p q <;> simp [p', hq]
    rw [heq]
    exact (hS_meas.inter (hp_meas n)).union hS_meas.compl
  let σ : G ⧸ H → G := fun q ↦ (e (Nat.find (hp'_ex q)) : G) * s q
  have hσ_meas : Measurable σ :=
    Measurable.find (fun n ↦ (measurable_const_mul (e n : G)).comp hs_meas) hp'_meas hp'_ex
  have hσ_sec : ∀ q : G ⧸ H, QuotientGroup.mk (σ q) = q := fun q ↦ by
    change QuotientGroup.mk ((e (Nat.find (hp'_ex q)) : G) * s q) = q
    rw [mul_comm, QuotientGroup.mk_mul_of_mem (s q) (e _).2, hs_sec q]
  let k : G → E := hgD.mk (fun x ↦ g (QuotientGroup.mk x))
  refine ⟨fun q ↦ k (σ q), hgD.stronglyMeasurable_mk.comp_measurable hσ_meas, ?_⟩
  have hbad_D₀ : μG ({x : G | g (QuotientGroup.mk x) ≠ k x} ∩ D₀) = 0 := by
    have h0 : (μG.restrict D) {x : G | g (QuotientGroup.mk x) ≠ k x} = 0 := hgD.ae_eq_mk
    rw [Measure.restrict_apply₀' hD.nullMeasurableSet] at h0
    exact measure_mono_null (inter_subset_inter_right _ hD₀_sub) h0
  obtain ⟨M₀, hM₀_sub, hM₀_meas, hM₀_null⟩ := exists_measurable_superset_of_null hbad_D₀
  let M : Set G := ⋃ h : H, ((h : G) * ·) ⁻¹' M₀
  have hM_meas : MeasurableSet M :=
    MeasurableSet.iUnion fun h : H ↦ hM₀_meas.preimage (measurable_const_mul (h : G))
  have hM_null : μG M = 0 :=
    measure_iUnion_null fun h : H ↦ by rw [measure_preimage_mul, hM₀_null]
  have hπM_meas : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' M) := by
    refine measurableSet_quotient.mpr ?_
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (QuotientGroup.mk '' M) = M := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨y, hyM, hyx⟩
        obtain ⟨h, hh⟩ := mem_iUnion.mp hyM
        have hrel : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hyx
        have hrel' : y * x⁻¹ ∈ H := by
          have hinv : (y⁻¹ * x)⁻¹ ∈ H := H.inv_mem hrel
          simpa [mul_inv_rev, inv_inv, mul_comm] using hinv
        refine mem_iUnion.mpr ⟨⟨(h : G) * (y * x⁻¹), H.mul_mem h.2 hrel'⟩, ?_⟩
        change (h : G) * (y * x⁻¹) * x ∈ M₀
        simpa [mul_assoc] using hh
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    rw [hpre]
    exact hM_meas
  have hπM_null : μGH ((QuotientGroup.mk : G → G ⧸ H) '' M) = 0 :=
    nonpos_iff_eq_zero.mp ((quotient_measure_image_le μG μGH hD hπM_meas).trans_eq hM_null)
  have hπD₀_meas : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' D₀) := by
    refine measurableSet_quotient.mpr ?_
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (QuotientGroup.mk '' D₀) =
        ⋃ h : H, ((h : G) * ·) ⁻¹' D₀ := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hrel : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hyx
        have hrel' : y * x⁻¹ ∈ H := by
          have hinv : (y⁻¹ * x)⁻¹ ∈ H := H.inv_mem hrel
          simpa [mul_inv_rev, inv_inv, mul_comm] using hinv
        refine ⟨⟨y * x⁻¹, hrel'⟩, ?_⟩
        change y * x⁻¹ * x ∈ D₀
        simpa [mul_assoc] using hy
      · rintro ⟨h, hh⟩
        refine ⟨(h : G) * x, hh, ?_⟩
        rw [mul_comm, QuotientGroup.mk_mul_of_mem x h.2]
    rw [hpre]
    exact MeasurableSet.iUnion fun h : H ↦ hD₀_meas.preimage (measurable_const_mul (h : G))
  have hcov_null : μGH ((QuotientGroup.mk : G → G ⧸ H) '' D₀)ᶜ = 0 := by
    rw [projection_apply_quotientGroup_mk μG μGH hD hπD₀_meas.compl]
    have hsub : ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk '' D₀)ᶜ)) ∩ D ⊆ D \ D₀ := by
      rintro x ⟨hx_compl, hxD⟩
      exact ⟨hxD, fun hxD₀ ↦ hx_compl ⟨x, hxD₀, rfl⟩⟩
    rcases ae_eq_set.mp hD₀_ae.symm with ⟨hdiff_null, _⟩
    exact measure_mono_null hsub hdiff_null
  change ∀ᵐ q : G ⧸ H ∂μGH, g q = k (σ q)
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) (measure_union_null hcov_null hπM_null)
  by_cases hqD₀ : q ∈ (QuotientGroup.mk : G → G ⧸ H) '' D₀
  · refine Or.inr ?_
    obtain ⟨x, hxD₀, rfl⟩ := hqD₀
    have hex_x : hex_p (QuotientGroup.mk x) := by
      have hrel : (s (QuotientGroup.mk x))⁻¹ * x ∈ H :=
        QuotientGroup.eq.mp (hs_sec (QuotientGroup.mk x))
      have hrel' : x * (s (QuotientGroup.mk x))⁻¹ ∈ H := by simpa [mul_comm] using hrel
      obtain ⟨n, hn⟩ := he ⟨x * (s (QuotientGroup.mk x))⁻¹, hrel'⟩
      refine ⟨n, ?_⟩
      change (e n : G) * s (QuotientGroup.mk x) ∈ D₀
      rw [hn]
      change x * (s (QuotientGroup.mk x))⁻¹ * s (QuotientGroup.mk x) ∈ D₀
      simpa [mul_assoc] using hxD₀
    have hσ_mem : σ (QuotientGroup.mk x) ∈ D₀ := by
      have hspec := Nat.find_spec (hp'_ex (QuotientGroup.mk x))
      have hp_hold : p (Nat.find (hp'_ex (QuotientGroup.mk x))) (QuotientGroup.mk x) := by
        simpa only [p', hex_x, ↓reduceIte] using hspec
      exact hp_hold
    have hneq : g (QuotientGroup.mk (σ (QuotientGroup.mk x))) ≠ k (σ (QuotientGroup.mk x)) := by
      rwa [hσ_sec (QuotientGroup.mk x)]
    have hmem_M₀ : σ (QuotientGroup.mk x) ∈ M₀ := hM₀_sub ⟨hneq, hσ_mem⟩
    exact ⟨σ (QuotientGroup.mk x), mem_iUnion.mpr ⟨1, by simpa using hmem_M₀⟩,
      hσ_sec (QuotientGroup.mk x)⟩
  · exact Or.inl hqD₀

/-- **Bourbaki fundamental domain unfolding (integrability equivalence)**:
`IntegrableOn (fun x => g (QuotientGroup.mk x)) D μG ↔ Integrable g μGH`. -/
@[to_additive integrableOn_comp_quotientAddMk_iff
/-- **Bourbaki fundamental domain unfolding (integrability equivalence, additive)**:
`IntegrableOn (fun x => g (QuotientAddGroup.mk x)) D μG ↔ Integrable g μGH`. -/]
theorem integrableOn_comp_quotientMk_iff
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {E : Type*} [NormedAddCommGroup E] {g : G ⧸ H → E} :
    IntegrableOn (fun x ↦ g (QuotientGroup.mk x)) D μG ↔ Integrable g μGH := by
  have hmap : μGH = (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) :=
    projection_eq_map_quotientGroup_mk μG μGH hD
  constructor
  · intro hgD
    have hg_meas : AEStronglyMeasurable g μGH :=
      aestronglyMeasurable_of_comp_quotientMk_restrict μG μGH hD hgD.aestronglyMeasurable
    rw [hmap] at hg_meas ⊢
    exact (integrable_map_measure hg_meas QuotientGroup.measurable_coe.aemeasurable).mpr hgD
  · intro hg
    change Integrable (g ∘ (QuotientGroup.mk : G → G ⧸ H)) (μG.restrict D)
    rw [hmap] at hg
    exact (integrable_map_measure hg.aestronglyMeasurable
      QuotientGroup.measurable_coe.aemeasurable).mp hg

/-- **Bourbaki fundamental domain unfolding (Bochner integral)**: for any `g : G ⧸ H → E` into a
normed `ℝ`-space `E`, `∫ x in D, g (QuotientGroup.mk x) ∂μG = ∫ q, g q ∂μGH`. -/
@[to_additive integral_comp_quotientAddMk_restrict
/-- **Bourbaki fundamental domain unfolding (Bochner integral, additive)**: for any `g : G ⧸ H → E`
into a normed `ℝ`-space `E`, `∫ x in D, g (QuotientAddGroup.mk x) ∂μG = ∫ q, g q ∂μGH`. -/]
theorem integral_comp_quotientMk_restrict
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : G ⧸ H → E) :
    ∫ x in D, g (QuotientGroup.mk x) ∂μG = ∫ q, g q ∂μGH := by
  by_cases hg : Integrable g μGH
  · have hmap : μGH = (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) :=
      projection_eq_map_quotientGroup_mk μG μGH hD
    have hg_meas : AEStronglyMeasurable g μGH := hg.aestronglyMeasurable
    rw [hmap] at hg_meas ⊢
    exact (integral_map QuotientGroup.measurable_coe.aemeasurable hg_meas).symm
  · have hgD : ¬ IntegrableOn (fun x ↦ g (QuotientGroup.mk x)) D μG :=
      mt (integrableOn_comp_quotientMk_iff μG μGH hD).mp hg
    rw [integral_undef hgD, integral_undef hg]

/-- **Uniqueness of quotient Haar measure from Weil's `ℝ≥0∞` formula**: if `μGH'` is a Haar measure
on `G ⧸ H` satisfying `∫⁻ x, f x ∂μG = ∫⁻ q, (∑' h : H, f ((h : G) * q.out)) ∂μGH'` for all
measurable `f : G → ℝ≥0∞`, then `μGH' = fundDomainQuotientHaar μG D`. -/
@[to_additive eq_addFundDomainQuotientHaar_of_lintegral_weil
/-- **Uniqueness of additive quotient Haar measure from Weil's `ℝ≥0∞` formula**: if `μGH'` is an
additive Haar measure on `G ⧸ H` satisfying
`∫⁻ x, f x ∂μG = ∫⁻ q, (∑' h : H, f ((h : G) + q.out)) ∂μGH'` for all measurable `f : G → ℝ≥0∞`,
then `μGH' = addFundDomainQuotientHaar μG D`. -/]
theorem eq_fundDomainQuotientHaar_of_lintegral_weil
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μGH' : Measure (G ⧸ H)) [IsHaarMeasure μGH']
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH') :
    μGH' = fundDomainQuotientHaar (H := H) μG D := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let μ₀ : Measure (G ⧸ H) := fundDomainQuotientHaar (H := H) μG D
  have : IsHaarMeasure μ₀ := isHaarMeasure_fundDomainQuotientHaar μG hD
  have : QuotientMeasureEqMeasurePreimage μG μ₀ :=
    quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar μG hD
  have hsc : μGH' = (haarScalarFactor μGH' μ₀ : ℝ≥0∞) • μ₀ :=
    isMulLeftInvariant_eq_smul μGH' μ₀
  obtain ⟨U, hUo, _, hUcov⟩ := exists_seq_isOpen_disjoint_mul H
  obtain ⟨n₀, hn₀⟩ := hUcov (1 : G)
  obtain ⟨K, hK_cpt, h1_int, _⟩ := exists_compact_subset (hUo n₀) hn₀
  have hint_pos : 0 < μG (interior K) := isOpen_interior.measure_pos μG ⟨1, h1_int⟩
  have hK_lt_top : μG (interior K) < ∞ :=
    (measure_mono interior_subset).trans_lt hK_cpt.measure_lt_top
  let f : G → ℝ≥0∞ := (interior K).indicator 1
  have hf_meas : Measurable f := measurable_const.indicator isOpen_interior.measurableSet
  have h_eq : ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH' =
      ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ :=
    (hweil f hf_meas).symm.trans (lintegral_eq_lintegral_tsum_quotientHaar μG μ₀ hD hf_meas)
  have h_pos : ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ ≠ 0 := by
    rw [← lintegral_eq_lintegral_tsum_quotientHaar μG μ₀ hD hf_meas,
      lintegral_indicator_one isOpen_interior.measurableSet]
    exact hint_pos.ne'
  have h_fin : ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ ≠ ∞ := by
    rw [← lintegral_eq_lintegral_tsum_quotientHaar μG μ₀ hD hf_meas,
      lintegral_indicator_one isOpen_interior.measurableSet]
    exact hK_lt_top.ne
  rw [hsc, lintegral_smul_measure, smul_eq_mul] at h_eq
  have hc1 : (haarScalarFactor μGH' μ₀ : ℝ≥0∞) = 1 := by
    have hmul : (haarScalarFactor μGH' μ₀ : ℝ≥0∞) *
        ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ =
        1 * ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ := by
      rw [one_mul, h_eq]
    exact (ENNReal.mul_left_inj h_pos h_fin).mp hmul
  rw [hsc, hc1, one_smul]

/-- Corollary of `eq_fundDomainQuotientHaar_of_lintegral_weil`: any Haar measure `μGH'` satisfying
Weil's `ℝ≥0∞` formula satisfies `QuotientMeasureEqMeasurePreimage μG μGH'`. -/
@[to_additive /-- Corollary of `eq_addFundDomainQuotientHaar_of_lintegral_weil`: any additive Haar
measure `μGH'` satisfying Weil's `ℝ≥0∞` formula satisfies
`AddQuotientMeasureEqMeasurePreimage μG μGH'`. -/]
theorem quotientMeasureEqMeasurePreimage_of_lintegral_weil
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μGH' : Measure (G ⧸ H)) [IsHaarMeasure μGH']
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH') :
    QuotientMeasureEqMeasurePreimage μG μGH' := by
  rw [eq_fundDomainQuotientHaar_of_lintegral_weil μG hD μGH' hweil]
  exact quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar μG hD

/-- **Uniqueness of quotient Haar measure from Weil's `C_c(G, ℝ)` formula**: if `μGH'` is a Haar
measure on `G ⧸ H` satisfying `∫ x, f x ∂μG = ∫ q, (∑' h : H, f ((h : G) * q.out)) ∂μGH'` for all
`f : C_c(G, ℝ)`, then `μGH' = fundDomainQuotientHaar μG D`. -/
@[to_additive eq_addFundDomainQuotientHaar_of_integral_compactlySupported_weil
/-- **Uniqueness of additive quotient Haar measure from Weil's `C_c(G, ℝ)` formula**: if `μGH'` is
an additive Haar measure on `G ⧸ H` satisfying
`∫ x, f x ∂μG = ∫ q, (∑' h : H, f ((h : G) + q.out)) ∂μGH'` for all `f : C_c(G, ℝ)`, then
`μGH' = addFundDomainQuotientHaar μG D`. -/]
theorem eq_fundDomainQuotientHaar_of_integral_compactlySupported_weil
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μGH' : Measure (G ⧸ H)) [IsHaarMeasure μGH']
    (hweil : ∀ f : C_c(G, ℝ),
      ∫ x, f x ∂μG = ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH') :
    μGH' = fundDomainQuotientHaar (H := H) μG D := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let μ₀ : Measure (G ⧸ H) := fundDomainQuotientHaar (H := H) μG D
  have : IsHaarMeasure μ₀ := isHaarMeasure_fundDomainQuotientHaar μG hD
  have : QuotientMeasureEqMeasurePreimage μG μ₀ :=
    quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar μG hD
  have hsc : μGH' = (haarScalarFactor μGH' μ₀) • μ₀ :=
    isMulLeftInvariant_eq_smul μGH' μ₀
  obtain ⟨k, hk_cpt, hk_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨g₀, hg₀_one, _, hg₀_cpt, hg₀_icc⟩ :=
    exists_continuous_one_zero_of_isCompact hk_cpt isClosed_empty (disjoint_empty k)
  let f : C_c(G, ℝ) := ⟨g₀, hg₀_cpt⟩
  have hf_int : Integrable (f : G → ℝ) μG := f.continuous.integrable_of_hasCompactSupport hg₀_cpt
  have hf_pos : 0 < ∫ x, f x ∂μG := by
    refine f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : G)) hg₀_cpt
      (fun x ↦ (hg₀_icc x).1) ?_
    have h1 : f 1 = 1 := hg₀_one (mem_of_mem_nhds hk_nhds)
    rw [h1]
    exact one_ne_zero
  have h_eq : ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH' =
      ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ :=
    (hweil f).symm.trans (integral_eq_integral_tsum_quotientHaar μG μ₀ hD hf_int)
  have h_val : ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μ₀ = ∫ x, f x ∂μG :=
    (integral_eq_integral_tsum_quotientHaar μG μ₀ hD hf_int).symm
  rw [hsc, integral_smul_nnreal_measure, h_val, NNReal.smul_def, smul_eq_mul] at h_eq
  have hc1_real : (haarScalarFactor μGH' μ₀ : ℝ) = 1 :=
    mul_right_cancel₀ hf_pos.ne' (h_eq.trans (one_mul _).symm)
  have hc1 : haarScalarFactor μGH' μ₀ = 1 := NNReal.eq hc1_real
  rw [hsc, hc1, one_smul]

/-- Corollary of `eq_fundDomainQuotientHaar_of_integral_compactlySupported_weil`: any Haar measure
`μGH'` satisfying Weil's `C_c(G, ℝ)` formula satisfies
`QuotientMeasureEqMeasurePreimage μG μGH'`. -/
@[to_additive /-- Corollary of `eq_addFundDomainQuotientHaar_of_integral_compactlySupported_weil`:
any additive Haar measure `μGH'` satisfying Weil's `C_c(G, ℝ)` formula satisfies
`AddQuotientMeasureEqMeasurePreimage μG μGH'`. -/]
theorem quotientMeasureEqMeasurePreimage_of_integral_compactlySupported_weil
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μGH' : Measure (G ⧸ H)) [IsHaarMeasure μGH']
    (hweil : ∀ f : C_c(G, ℝ),
      ∫ x, f x ∂μG = ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂μGH') :
    QuotientMeasureEqMeasurePreimage μG μGH' := by
  rw [eq_fundDomainQuotientHaar_of_integral_compactlySupported_weil μG hD μGH' hweil]
  exact quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar μG hD

end WeilAndUnfolding

end QuotientHaar

/-! ### 4. Invariant Radon measure lift from `G ⧸ H` to `G` -/

section RadonLift

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- The `H`-invariant Radon lift of a Borel measure `lam : Measure (G ⧸ H)` to `G`, constructed by
summing left `H`-translates of the pushforward of `lam` along a Borel measurable section
`s : G ⧸ H → G` of `QuotientGroup.mk`. -/
@[to_additive addRadonLift /-- The `H`-invariant additive Radon lift of a Borel measure
`lam : Measure (G ⧸ H)` to `G`, constructed by summing left `H`-translates of the pushforward of
`lam` along a Borel measurable section `s : G ⧸ H → G` of `QuotientAddGroup.mk`. -/]
def radonLift (lam : Measure (G ⧸ H)) : Measure G :=
  Measure.sum fun h : H ↦
    lam.map ((fun x : G ↦ (h : G) * x) ∘ (exists_measurable_section_quotientGroup H).choose)

/-- Definitional unfolding of `radonLift H lam`. -/
@[to_additive addRadonLift_def /-- Definitional unfolding of `addRadonLift H lam`. -/]
theorem radonLift_def (lam : Measure (G ⧸ H)) :
    radonLift H lam = Measure.sum fun h : H ↦
      lam.map ((fun x : G ↦ (h : G) * x) ∘ (exists_measurable_section_quotientGroup H).choose) := by
  rfl

/-- Lebesgue integration formula for `radonLift H lam`: for any measurable `f : G → ℝ≥0∞`,
`∫⁻ x, f x ∂(radonLift H lam) = ∫⁻ q, (∑' h : H, f ((h : G) * q.out)) ∂lam`. -/
@[to_additive addRadonLift_lintegral /-- Lebesgue integration formula for `addRadonLift H lam`: for
any measurable `f : G → ℝ≥0∞`,
`∫⁻ x, f x ∂(addRadonLift H lam) = ∫⁻ q, (∑' h : H, f ((h : G) + q.out)) ∂lam`. -/]
theorem radonLift_lintegral (lam : Measure (G ⧸ H)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(radonLift H lam) = ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂lam := by
  have : Countable H := H.countable_of_discreteTopology
  let s := (exists_measurable_section_quotientGroup H).choose
  have hs_meas : Measurable s := (exists_measurable_section_quotientGroup H).choose_spec.1
  have hs_sec : ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q :=
    (exists_measurable_section_quotientGroup H).choose_spec.2
  calc
    ∫⁻ x, f x ∂(radonLift H lam)
      = ∑' h : H, ∫⁻ x, f x ∂(lam.map ((fun x : G ↦ (h : G) * x) ∘ s)) := by
          rw [radonLift, lintegral_sum_measure]
    _ = ∑' h : H, ∫⁻ q : G ⧸ H, f ((h : G) * s q) ∂lam :=
          tsum_congr fun h ↦ by
            rw [lintegral_map hf ((measurable_const_mul (h : G)).comp hs_meas)]
            rfl
    _ = ∫⁻ q : G ⧸ H, ∑' h : H, f ((h : G) * s q) ∂lam :=
          (lintegral_tsum (f := fun (h : H) (q : G ⧸ H) ↦ f ((h : G) * s q))
            (fun h ↦ (hf.comp ((measurable_const_mul (h : G)).comp hs_meas)).aemeasurable)).symm
    _ = ∫⁻ q : G ⧸ H, ∑' h : H, f ((h : G) * q.out) ∂lam :=
          lintegral_congr fun q ↦ tsum_mul_eq_tsum_mul_out f (hs_sec q)

/-- Evaluation of `radonLift H lam` on a measurable set `E ⊆ G`. -/
@[to_additive (attr := simp) addRadonLift_apply]
theorem radonLift_apply (lam : Measure (G ⧸ H)) {E : Set G} (hE : MeasurableSet E) :
    radonLift H lam E =
      ∫⁻ q : G ⧸ H, (∑' h : H, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) ∂lam := by
  rw [← lintegral_indicator_one hE, Pi.one_def,
    radonLift_lintegral H lam (measurable_const.indicator hE)]

/-- If `lam : Measure (G ⧸ H)` is finite on compact sets, then its lift `radonLift H lam` is finite
on compact subsets of `G` (hence a Radon/regular measure on `G`). -/
@[to_additive addRadonLift_isFiniteMeasureOnCompacts /-- If `lam : Measure (G ⧸ H)` is finite on
compact sets, then its lift `addRadonLift H lam` is finite on compact subsets of `G`. -/]
theorem radonLift_isFiniteMeasureOnCompacts (lam : Measure (G ⧸ H))
    [IsFiniteMeasureOnCompacts lam] :
    IsFiniteMeasureOnCompacts (radonLift H lam) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  refine ⟨fun K hK ↦ ?_⟩
  rw [radonLift_apply H lam hK.measurableSet]
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπK_cpt : IsCompact (π '' K) := hK.image QuotientGroup.continuous_mk
  let M : ℕ := Nat.card {h : H | (h : G) ∈ K * K⁻¹}
  have hbound : ∀ q : G ⧸ H,
      (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) ≤
        (π '' K).indicator (fun _ ↦ (M : ℝ≥0∞)) q := by
    intro q
    by_cases hq : q ∈ π '' K
    · rw [indicator_of_mem hq]
      have hfin : {h : H | (h : G) * q.out ∈ K}.Finite := finite_mul_mem_of_isCompact H hK q.out
      have hsum_eq : (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) =
          (Nat.card {h : H | (h : G) * q.out ∈ K} : ℝ≥0∞) := by
        have h1 : (fun h : H ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) =
            {h : H | (h : G) * q.out ∈ K}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext h
          by_cases hh : (h : G) * q.out ∈ K <;> simp [hh]
        rw [h1, ← tsum_subtype {h : H | (h : G) * q.out ∈ K} (fun _ : H ↦ (1 : ℝ≥0∞))]
        have : Fintype {h : H | (h : G) * q.out ∈ K} := hfin.fintype
        simp [Nat.card_eq_fintype_card]
      rw [hsum_eq]
      exact Nat.cast_le.mpr (card_mul_mem_le_card_inter_mul_inv H hK q.out)
    · rw [indicator_of_notMem hq]
      have hzero : ∀ h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out) = 0 := fun h ↦ by
        have hnot : (h : G) * q.out ∉ K := fun hmem ↦ hq ⟨(h : G) * q.out, hmem, by
          change QuotientGroup.mk ((h : G) * q.out) = q
          rw [mul_comm, QuotientGroup.mk_mul_of_mem q.out h.2, QuotientGroup.out_eq']⟩
        exact indicator_of_notMem hnot _
      simp_rw [hzero, tsum_zero, le_rfl]
  calc
    ∫⁻ q : G ⧸ H, (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) ∂lam
      ≤ ∫⁻ q : G ⧸ H, (π '' K).indicator (fun _ ↦ (M : ℝ≥0∞)) q ∂lam := lintegral_mono hbound
    _ = (M : ℝ≥0∞) * lam (π '' K) := lintegral_indicator_const hπK_cpt.measurableSet _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) hπK_cpt.measure_lt_top

/-- Left `H`-invariance of `radonLift H lam`. -/
@[to_additive addRadonLift_vaddInvariant /-- Left `H`-invariance of `addRadonLift H lam`. -/]
theorem radonLift_smulInvariant (lam : Measure (G ⧸ H)) :
    SMulInvariantMeasure H G (radonLift H lam) where
  measure_preimage_smul h₀ E hE := by
    have hpre_meas : MeasurableSet ((fun x : G ↦ h₀ • x) ⁻¹' E) :=
      hE.preimage (measurable_const_mul (h₀ : G))
    rw [radonLift_apply H lam hpre_meas, radonLift_apply H lam hE]
    refine lintegral_congr fun q ↦ ?_
    have heq : ∀ h : H,
        ((fun x : G ↦ h₀ • x) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out) =
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (((h₀ * h : H) : G) * q.out) := fun h ↦ by
      by_cases hm : (h₀ : G) * ((h : G) * q.out) ∈ E
      · have hm' : ((h₀ * h : H) : G) * q.out ∈ E := by simpa [mul_assoc] using hm
        have hm'' : (h : G) * q.out ∈ (fun x : G ↦ h₀ • x) ⁻¹' E := hm
        rw [indicator_of_mem hm'', indicator_of_mem hm']
      · have hm' : ((h₀ * h : H) : G) * q.out ∉ E := by simpa [mul_assoc] using hm
        have hm'' : (h : G) * q.out ∉ (fun x : G ↦ h₀ • x) ⁻¹' E := hm
        rw [indicator_of_notMem hm'', indicator_of_notMem hm']
    simp_rw [heq]
    exact (Equiv.mulLeft h₀).tsum_eq
      (fun k : H ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((k : G) * q.out))

/-- Uniqueness of the Radon lift: any measure `μ : Measure G` satisfying
`∫⁻ x, f x ∂μ = ∫⁻ q, (∑' h : H, f ((h : G) * q.out)) ∂lam` for all measurable `f : G → ℝ≥0∞`
equals `radonLift H lam`. -/
@[to_additive addRadonLift_unique /-- Uniqueness of the additive Radon lift: any measure
`μ : Measure G` satisfying `∫⁻ x, f x ∂μ = ∫⁻ q, (∑' h : H, f ((h : G) + q.out)) ∂lam` for all
measurable `f : G → ℝ≥0∞` equals `addRadonLift H lam`. -/]
theorem radonLift_unique (lam : Measure (G ⧸ H)) (μ : Measure G)
    (h : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μ = ∫⁻ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂lam) :
    μ = radonLift H lam := by
  ext E hE
  rw [← lintegral_indicator_one hE, Pi.one_def,
    h (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hE),
    ← radonLift_apply H lam hE]

end RadonLift

/-- Recovering the ambient Haar measure `μG` as the Radon lift `radonLift H μGH` of any quotient
measure `μGH` satisfying `QuotientMeasureEqMeasurePreimage μG μGH`. -/
@[to_additive addRadonLift_quotientMeasure /-- Recovering the ambient additive Haar measure `μG` as
the additive Radon lift `addRadonLift H μGH` of any quotient measure `μGH` satisfying
`AddQuotientMeasureEqMeasurePreimage μG μGH`. -/]
theorem radonLift_quotientMeasure {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    radonLift H μGH = μG :=
  (radonLift_unique H μGH μG fun _ hf ↦
    lintegral_eq_lintegral_tsum_quotientHaar μG μGH hD hf).symm

end MeasureTheory.DiagonalIndentation
