module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel

import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# Strictly Uniform Cantor Subshift Bridge

This module establishes the strictly uniform Cantor subshift bridge theorem
(`isStrictlyUniformModel_of_uniformCauchy_posFreq_sequence`) under standard Lean axioms: given an
invertible measure-preserving automorphism `e` of a standard Borel probability space `(X, μ)` and
a sequence of measurable binary observables `Q : ℕ → X → Bool` separating points on a full-measure
two-sided `e`-invariant measurable subset `X₀` such that finite-prefix word frequencies are
uniformly Cauchy on `X₀` and admit a uniform positive frequency lower bound whenever a word
appears on `X₀`, the topological support `K := (μ.map (cantorItinerary e Q)).support` carries a
strictly uniform Cantor subshift homeomorphism `S : K ≃ₜ K` forming a strictly uniform topological
model for `(X, μ, e)`.

## Main results

* `isStrictlyUniformModel_of_uniformCauchy_posFreq_sequence`: constructs a compact, totally
  disconnected, metrizable Borel strictly uniform Cantor subshift model from a separating binary
  coding sequence with uniformly Cauchy finite-prefix frequencies and uniform positive frequency
  on appearance.

## References

* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs, vol. 101,
  American Mathematical Society, Providence, RI, 2003. DOI: `10.1090/surv/101`.
* K. Petersen, *Ergodic Theory*, Cambridge Studies in Advanced Mathematics, vol. 2, Cambridge
  University Press, 1983. DOI: `10.1017/CBO9780511608728`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselUniformBridge

open Filter Function MeasureTheory Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord wordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
  (shiftMap shiftWord shiftCylinder shiftWordFreq isClopen_shiftCylinder
   shiftWordFreq_itinerary shiftMap_iterate)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel
  (cantorShiftHomeomorph cantorShiftHomeomorph_apply cantorShiftHomeomorph_symm_apply
   cantorSubshiftHomeomorph cantorItinerary measurable_cantorItinerary
   cantorItinerary_equivariant prefixPartition projPrefix continuous_projPrefix
   projPrefix_comp_cantorItinerary)

section CantorBridge

private lemma isProbabilityMeasure_map_meas {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma mapsTo_support_homeo {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {h : Ω ≃ₜ Ω} {ν : Measure Ω} (hmp : MeasurePreserving h ν ν) :
    MapsTo h ν.support ν.support := fun ω hω => by
  rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hω ⊢
  intro U hmem hU
  rw [← hmp.measure_preimage hU.measurableSet.nullMeasurableSet]
  exact hω (h ⁻¹' U) hmem (hU.preimage h.continuous)

private lemma map_comap_subtype_val_self {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {K : Set Ω} (hK : MeasurableSet K) (hnull : ν Kᶜ = 0) :
    (ν.comap (Subtype.val : K → Ω)).map Subtype.val = ν := by
  have hemb : MeasurableEmbedding (Subtype.val : K → Ω) := MeasurableEmbedding.subtype_coe hK
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, hemb.comap_apply, Set.image_preimage_eq_inter_range,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have hadd := measure_inter_add_sdiff s hK (μ := ν)
  rw [measure_mono_null (Set.sdiff_subset_compl s K) hnull, add_zero] at hadd
  exact hadd

private lemma shiftWordFreq_eq_of_prefix_agree {α : Type*} [DecidableEq α]
    {η₁ η₂ : ℤ → α} {L W : ℕ}
    (hagree : ∀ m : ℕ, m < W + L → η₁ (m : ℤ) = η₂ (m : ℤ)) (w : Fin L → α) :
    shiftWordFreq η₁ L w W = shiftWordFreq η₂ L w W := by
  have hfilt :
      (Finset.univ : Finset (Fin W)).filter (fun j => shiftWord ((shiftMap α)^[j.1] η₁) L = w) =
      (Finset.univ : Finset (Fin W)).filter (fun j => shiftWord ((shiftMap α)^[j.1] η₂) L = w) := by
    refine Finset.filter_congr fun j _ => ?_
    have hword : shiftWord ((shiftMap α)^[j.1] η₁) L = shiftWord ((shiftMap α)^[j.1] η₂) L := by
      funext i
      change ((shiftMap α)^[j.1] η₁) (i.1 : ℤ) = ((shiftMap α)^[j.1] η₂) (i.1 : ℤ)
      rw [shiftMap_iterate, shiftMap_iterate,
        show (i.1 : ℤ) + (j.1 : ℤ) = ((i.1 + j.1 : ℕ) : ℤ) by push_cast; rfl]
      exact hagree (i.1 + j.1) (by omega)
    rw [hword]
  exact congrArg (fun S : Finset (Fin W) => (S.card : ℝ) / (W : ℝ)) hfilt

private lemma cantorShift_iterate_apply :
    ∀ (m : ℕ) (ω : ℤ → ℕ → Bool) (t : ℤ),
      (cantorShiftHomeomorph : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[m] ω t = ω (t + (m : ℤ))
  | 0, _, _ => by simp
  | m + 1, ω, t => by
    rw [Function.iterate_succ_apply', cantorShiftHomeomorph_apply, cantorShift_iterate_apply]
    congr 1; push_cast; ring

private lemma cantorShift_symm_iterate_apply :
    ∀ (m : ℕ) (ω : ℤ → ℕ → Bool) (t : ℤ),
      (cantorShiftHomeomorph.symm : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[m] ω t = ω (t - (m : ℤ))
  | 0, _, _ => by simp
  | m + 1, ω, t => by
    rw [Function.iterate_succ_apply', cantorShiftHomeomorph_symm_apply,
      cantorShift_symm_iterate_apply]
    congr 1; push_cast; ring

private lemma projPrefix_iterate_cantorShift (k m : ℕ) (ω : ℤ → ℕ → Bool) :
    projPrefix k ((cantorShiftHomeomorph : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[m] ω) =
      (shiftMap (Fin (k + 1) → Bool))^[m] (projPrefix k ω) := by
  funext t i
  rw [shiftMap_iterate]
  change (cantorShiftHomeomorph^[m] ω) t i.1 = ω (t + (m : ℤ)) i.1
  rw [cantorShift_iterate_apply]

private lemma birkhoffAverage_indicator_shiftCylinder_eq_shiftWordFreq
    {K : Set (ℤ → ℕ → Bool)} (hK_fwd : MapsTo cantorShiftHomeomorph K K)
    (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K)
    (k L W : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (z : K) :
    let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
    let ind : K → ℝ := fun u => if shiftWord (projPrefix k u.1) L = w then 1 else 0
    birkhoffAverage ℝ (S : K → K) ind W z = shiftWordFreq (projPrefix k z.1) L w W := by
  classical
  intro S ind
  have hval : ∀ j : ℕ, ((S : K → K)^[j] z).1 = (cantorShiftHomeomorph^[j] z.1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change cantorShiftHomeomorph ((S : K → K)^[j] z).1 = _
      rw [ih]
  have hswf : shiftWordFreq (projPrefix k z.1) L w W =
      (((Finset.univ : Finset (Fin W)).filter fun j =>
        shiftWord ((shiftMap (Fin (k + 1) → Bool))^[j.1] (projPrefix k z.1)) L = w).card : ℝ) /
        (W : ℝ) := rfl
  rw [hswf]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => ind ((S : K → K)^[j] z)) W,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ind, hval j.1, projPrefix_iterate_cantorShift]
  split_ifs <;> simp

private lemma tendstoUniformly_of_uniformCauchy_real {α : Type*} (u : ℕ → α → ℝ)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : α, |u m x - u n x| < ε) :
    ∃ g : α → ℝ, TendstoUniformly u g atTop := by
  have hpt : ∀ x : α, ∃ l : ℝ, Tendsto (fun n => u n x) atTop (𝓝 l) := fun x =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn x⟩)
  choose g hg using hpt
  refine ⟨g, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hle : |u n x - g x| ≤ ε / 2 :=
    le_of_tendsto (Tendsto.abs (tendsto_const_nhds.sub (hg x)))
      (eventually_atTop.mpr ⟨N, fun m hm => (hN n hn m hm x).le⟩)
  linarith

private lemma birkhoffAverage_linear_bound {α : Type*} (T : α → α) (f₁ f₂ : α → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : ∀ x, |f₁ x - f₂ x| ≤ δ) (W : ℕ) (x : α) :
    |birkhoffAverage ℝ T f₁ W x - birkhoffAverage ℝ T f₂ W x| ≤ δ := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [birkhoffAverage, birkhoffSum, hδ]
  · have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hWpos), ← Finset.sum_sub_distrib]
    calc (W : ℝ)⁻¹ * |∑ k ∈ Finset.range W, (f₁ (T^[k] x) - f₂ (T^[k] x))|
        ≤ (W : ℝ)⁻¹ * ∑ k ∈ Finset.range W, |f₁ (T^[k] x) - f₂ (T^[k] x)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (W : ℝ)⁻¹ * ∑ _k ∈ Finset.range W, δ := by
          gcongr with k _; exact hclose (T^[k] x)
      _ = δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hWpos.ne']

private lemma birkhoffAverage_add {α : Type*} (T : α → α) (f₁ f₂ : α → ℝ) (W : ℕ) (x : α) :
    birkhoffAverage ℝ T (fun y => f₁ y + f₂ y) W x =
      birkhoffAverage ℝ T f₁ W x + birkhoffAverage ℝ T f₂ W x := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_add_distrib, mul_add]

private lemma birkhoffAverage_const_mul {α : Type*} (T : α → α) (c : ℝ) (f : α → ℝ)
    (W : ℕ) (x : α) :
    birkhoffAverage ℝ T (fun y => c * f y) W x = c * birkhoffAverage ℝ T f W x := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma birkhoffAverage_finset_sum {α ι : Type*} (T : α → α) (s : Finset ι)
    (f : ι → α → ℝ) (W : ℕ) (x : α) :
    birkhoffAverage ℝ T (fun y => ∑ i ∈ s, f i y) W x =
      ∑ i ∈ s, birkhoffAverage ℝ T (f i) W x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [birkhoffAverage, birkhoffSum]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [birkhoffAverage_add, ih]

private lemma birkhoffAverage_comp_equiv_symm {α : Type*} (S : α ≃ α) (f : α → ℝ)
    (m W : ℕ) (x : α) :
    birkhoffAverage ℝ (S : α → α) (fun y => f ((S.symm : α → α)^[m] y)) W x =
      birkhoffAverage ℝ (S : α → α) f W ((S.symm : α → α)^[m] x) := by
  have h1 : ∀ r : ℕ, ∀ z : α, (S.symm : α → α)^[r] (S z) = S ((S.symm : α → α)^[r] z) := by
    intro r
    induction r with
    | zero => intro z; rfl
    | succ r ihr =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr,
        S.symm_apply_apply, S.apply_symm_apply]
  have hcomm : ∀ k : ℕ, ∀ y : α,
      (S.symm : α → α)^[m] ((S : α → α)^[k] y) = (S : α → α)^[k] ((S.symm : α → α)^[m] y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, h1 m]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcomm k x]

private lemma continuous_birkhoffAverage_of_cont {Y : Type*} [TopologicalSpace Y] {S : Y → Y}
    (hS : Continuous S) (f : Y → ℝ) (hf : Continuous f) (W : ℕ) :
    Continuous (fun y : Y => birkhoffAverage ℝ S f W y) := by
  have hit : ∀ k : ℕ, Continuous (S^[k]) := fun k => by
    induction k with
    | zero => exact continuous_id
    | succ k ih => rw [Function.iterate_succ']; exact hS.comp ih
  have hsum : Continuous (fun y : Y => birkhoffSum S f W y) := by
    induction W with
    | zero => simp only [birkhoffSum_zero]; exact continuous_const
    | succ W ih =>
      simp only [birkhoffSum_succ]
      exact ih.add (hf.comp (hit W))
  exact (continuous_const : Continuous fun _ : Y => (W : ℝ)⁻¹).smul hsum

private lemma limit_birkhoffAverage_invariant {Y : Type*} {S : Y → Y} {f : Y → ℝ} {M : ℝ}
    (hbdd : ∀ y, |f y| ≤ M) {g : Y → ℝ}
    (htend : ∀ y, Tendsto (fun W => birkhoffAverage ℝ S f W y) atTop (𝓝 (g y))) (y : Y) :
    g (S y) = g y := by
  have hdiff : Tendsto (fun W => birkhoffAverage ℝ S f W (S y) - birkhoffAverage ℝ S f W y)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨W₀, hW₀⟩ := exists_nat_gt (2 * max M 0 / ε)
    refine ⟨max 1 W₀, fun W hW => ?_⟩
    have hW1 : 1 ≤ W := le_trans (le_max_left _ _) hW
    have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero]
    have htel : birkhoffSum S f W (S y) - birkhoffSum S f W y = f (S^[W] y) - f y := by
      clear * -
      induction W with
      | zero => simp [birkhoffSum]
      | succ n ih =>
        simp only [birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
        have hstep : S^[n] (S y) = S^[n + 1] y := (Function.iterate_succ_apply S n y).symm
        rw [hstep]
        linarith
    have hba : birkhoffAverage ℝ S f W (S y) - birkhoffAverage ℝ S f W y =
        (f (S^[W] y) - f y) / (W : ℝ) := by
      simp only [birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
      rw [← sub_div, htel]
    rw [hba, abs_div, abs_of_pos hWpos]
    have hnum : |f (S^[W] y) - f y| ≤ 2 * max M 0 := by
      calc |f (S^[W] y) - f y|
          ≤ |f (S^[W] y)| + |f y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbdd _) (hbdd _)
        _ ≤ 2 * max M 0 := by linarith [le_max_left M 0]
    have hWgt : 2 * max M 0 / ε < (W : ℝ) :=
      lt_of_lt_of_le hW₀ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hW))
    rw [div_lt_iff₀ hWpos]
    rw [div_lt_iff₀ hε] at hWgt
    linarith
  have h1 : Tendsto (fun W => birkhoffAverage ℝ S f W (S y) - birkhoffAverage ℝ S f W y)
      atTop (𝓝 (g (S y) - g y)) := (htend (S y)).sub (htend y)
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 hdiff)

private lemma exists_coord_modulus_of_continuous_on_compact_cantor
    {K : Set (ℤ → ℕ → Bool)} (hK : IsCompact K) (f : C(K, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m k : ℕ, ∀ z₁ z₂ : K,
      (∀ t : ℤ, -(m : ℤ) ≤ t → t ≤ (m : ℤ) → ∀ j ≤ k, z₁.1 t j = z₂.1 t j) →
      |f z₁ - f z₂| < ε := by
  classical
  have hloc : ∀ z : K, ∃ m k : ℕ, ∀ z' : K,
      (∀ t : ℤ, -(m : ℤ) ≤ t → t ≤ (m : ℤ) → ∀ j ≤ k, z'.1 t j = z.1 t j) →
      |f z' - f z| < ε / 2 := by
    intro z
    have hopen : IsOpen (f ⁻¹' Metric.ball (f z) (ε / 2)) :=
      Metric.isOpen_ball.preimage f.continuous
    have hmem : z ∈ f ⁻¹' Metric.ball (f z) (ε / 2) := Metric.mem_ball_self (half_pos hε)
    rcases isOpen_induced_iff.mp hopen with ⟨V, hVo, hVeq⟩
    have hzV : z.1 ∈ V := by
      rw [← Set.mem_preimage, hVeq]; exact hmem
    rw [isOpen_pi_iff] at hVo
    obtain ⟨I, u, hu, hIsub⟩ := hVo z.1 hzV
    have hcoord : ∀ t ∈ I, ∃ kt : ℕ, ∀ g : ℕ → Bool,
        (∀ j ≤ kt, g j = z.1 t j) → g ∈ u t := by
      intro t ht
      have hut := (hu t ht).1
      rw [isOpen_pi_iff] at hut
      obtain ⟨Jt, vt, hvt, hJtsub⟩ := hut (z.1 t) (hu t ht).2
      refine ⟨Jt.sup id, fun g hg => hJtsub fun j hj => ?_⟩
      rw [hg j (Finset.le_sup (f := id) hj)]
      exact (hvt j hj).2
    choose kt hkt using hcoord
    let m : ℕ := I.sup (fun t => t.natAbs)
    let k : ℕ := I.attach.sup (fun t => kt t.1 t.2)
    refine ⟨m, k, fun z' hz' => ?_⟩
    have hz'V : z'.1 ∈ V := hIsub fun t ht => by
      have htabs : t.natAbs ≤ m := Finset.le_sup (f := fun s : ℤ => s.natAbs) ht
      have hkt_le : kt t ht ≤ k := Finset.le_sup (f := fun s : {s // s ∈ I} => kt s.1 s.2)
        (Finset.mem_attach I ⟨t, ht⟩)
      exact hkt t ht (z'.1 t) fun j hj =>
        hz' t (by omega) (by omega) j (le_trans hj hkt_le)
    have hball : z' ∈ f ⁻¹' Metric.ball (f z) (ε / 2) := hVeq ▸ hz'V
    simpa [Metric.mem_ball, Real.dist_eq] using hball
  choose mz kz hloc_spec using hloc
  let U : K → Set (ℤ → ℕ → Bool) := fun z =>
    ⋂ t ∈ Finset.Icc (-(mz z : ℤ)) (mz z : ℤ),
      ⋂ j ∈ Finset.range (kz z + 1),
        (fun ω : ℤ → ℕ → Bool => ω t j) ⁻¹' {z.1 t j}
  have hU_open : ∀ z : K, IsOpen (U z) := fun z =>
    isOpen_biInter_finset fun t _ => isOpen_biInter_finset fun j _ =>
      (isOpen_discrete {z.1 t j}).preimage ((continuous_apply j).comp (continuous_apply t))
  have hcov : K ⊆ ⋃ z : K, U z := fun ω hω =>
    Set.mem_iUnion.mpr ⟨⟨ω, hω⟩, by simp [U]⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU_open hcov
  let m : ℕ := F.sup mz
  let k : ℕ := F.sup kz
  refine ⟨m, k, fun z₁ z₂ hagree => ?_⟩
  have hz₁ : z₁.1 ∈ ⋃ z ∈ F, U z := hF z₁.2
  simp only [Set.mem_iUnion, exists_prop] at hz₁
  obtain ⟨z, hzF, hz₁U⟩ := hz₁
  have hm_le : mz z ≤ m := Finset.le_sup (f := mz) hzF
  have hk_le : kz z ≤ k := Finset.le_sup (f := kz) hzF
  have h1 : ∀ t : ℤ, -(mz z : ℤ) ≤ t → t ≤ (mz z : ℤ) → ∀ j ≤ kz z, z₁.1 t j = z.1 t j := by
    intro t ht1 ht2 j hj
    exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hz₁U t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩))
      j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h2 : ∀ t : ℤ, -(mz z : ℤ) ≤ t → t ≤ (mz z : ℤ) → ∀ j ≤ kz z, z₂.1 t j = z.1 t j := by
    intro t ht1 ht2 j hj
    rw [(hagree t (by omega) (by omega) j (le_trans hj hk_le)).symm]
    exact h1 t ht1 ht2 j hj
  have hf1 : |f z₁ - f z| < ε / 2 := hloc_spec z z₁ h1
  have hf2 : |f z₂ - f z| < ε / 2 := hloc_spec z z₂ h2
  calc |f z₁ - f z₂|
      = |(f z₁ - f z) - (f z₂ - f z)| := by ring_nf
    _ ≤ |f z₁ - f z| + |f z₂ - f z| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hf1 hf2
    _ = ε := add_halves ε

/-- **Strictly Uniform Cantor Subshift Bridge Theorem**: given an invertible measure-preserving
automorphism `e` of a standard Borel probability space `(X, μ)` and a sequence of measurable binary
observables `Q : ℕ → X → Bool` separating points on a full-measure two-sided `e`-invariant
measurable subset `X₀` such that finite-prefix word frequencies are uniformly Cauchy on `X₀` and
admit a uniform positive frequency lower bound whenever a word appears on `X₀`, the support
`K := (μ.map (cantorItinerary e Q)).support` carries a strictly uniform Cantor subshift
homeomorphism `S : K ≃ₜ K` forming a strictly uniform model for `(X, μ, e)`. -/
theorem isStrictlyUniformModel_of_uniformCauchy_posFreq_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (Q : ℕ → X → Bool) (hQ : ∀ k, Measurable (Q k))
    (X₀ : Set X) (hX₀_meas : MeasurableSet X₀)
    (hX₀_fwd : MapsTo e X₀ X₀) (_hX₀_bwd : MapsTo e.symm X₀ X₀)
    (hX₀_null : μ X₀ᶜ = 0)
    (hcauchy : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
      ∃ W₀ : ℕ, ∀ W₁ ≥ W₀, ∀ W₂ ≥ W₀, ∀ x ∈ X₀,
        |wordFreq e (prefixPartition Q k) L w W₁ x -
          wordFreq e (prefixPartition Q k) L w W₂ x| < ε)
    (hpos : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)),
      ∃ η : ℝ, 0 < η ∧ ∃ W₀ : ℕ, ∀ x ∈ X₀,
        itineraryWord e (prefixPartition Q k) L x = w →
        ∀ W ≥ W₀, η ≤ wordFreq e (prefixPartition Q k) L w W x)
    (hinj : Set.InjOn (fun x k => Q k x) X₀) :
    let ν := μ.map (cantorItinerary e Q)
    let K := ν.support
    ∃ (_hK_ne : K.Nonempty) (_hK_closed : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyUniform (S : K → K) ∧
        MeasureTheory.IsFullMeasureIsomorphic (e : X → X) μ (S : K → K) (ν.comap Subtype.val) ∧
        MeasureTheory.IsStrictlyUniformModel (e : X → X) μ (S : K → K) := by
  classical
  let Φ : X → ℤ → ℕ → Bool := cantorItinerary e Q
  have hΦ_meas : Measurable Φ := measurable_cantorItinerary e hQ
  let ν : Measure (ℤ → ℕ → Bool) := μ.map Φ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_map_meas hΦ_meas
  let K : Set (ℤ → ℕ → Bool) := ν.support
  have hK_closed : IsClosed K := Measure.isClosed_support
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_null : ν Kᶜ = 0 := Measure.measure_compl_support
  have hK_ne : K.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hν_mp : MeasurePreserving cantorShiftHomeomorph ν ν :=
    ⟨cantorShiftHomeomorph.continuous.measurable, by
      rw [Measure.map_map cantorShiftHomeomorph.continuous.measurable hΦ_meas,
        show cantorShiftHomeomorph ∘ Φ = Φ ∘ e from
          funext fun x => (cantorItinerary_equivariant e Q x).symm,
        ← Measure.map_map hΦ_meas e.measurable, hmp.map_eq]⟩
  have hK_fwd : MapsTo cantorShiftHomeomorph K K := mapsTo_support_homeo hν_mp
  have hK_bwd : MapsTo cantorShiftHomeomorph.symm K K :=
    mapsTo_support_homeo (MeasurePreserving.symm cantorShiftHomeomorph.toMeasurableEquiv hν_mp)
  refine ⟨hK_ne, hK_closed, hK_fwd, hK_bwd, ?_⟩
  let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
  let νK : Measure K := ν.comap Subtype.val
  have hembK : MeasurableEmbedding (Subtype.val : K → ℤ → ℕ → Bool) :=
    MeasurableEmbedding.subtype_coe hK_meas
  have hνK_map : νK.map Subtype.val = ν := map_comap_subtype_val_self hK_meas hK_null
  have hνK_prob : IsProbabilityMeasure νK := ⟨by
    have h1 : νK (Subtype.val ⁻¹' Set.univ) = ν Set.univ := by
      rw [← Measure.map_apply hembK.measurable MeasurableSet.univ, hνK_map]
    simpa [Set.preimage_univ, measure_univ] using h1⟩
  have hS_mp : MeasurePreserving (S : K → K) νK νK :=
    ⟨S.continuous.measurable, by
      rw [← hembK.comap_map (νK.map S), Measure.map_map hembK.measurable S.continuous.measurable,
        show (Subtype.val : K → ℤ → ℕ → Bool) ∘ S = cantorShiftHomeomorph ∘ Subtype.val from rfl,
        ← Measure.map_map cantorShiftHomeomorph.continuous.measurable hembK.measurable,
        show (ν.comap Subtype.val).map Subtype.val = ν from hνK_map, hν_mp.map_eq]⟩
  have hSsymm_val : ∀ (r : ℕ) (u : K),
      ((S.symm : K → K)^[r] u).1 = (cantorShiftHomeomorph.symm^[r] u.1) := by
    intro r
    induction r with
    | zero => intro u; rfl
    | succ r ihr =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change cantorShiftHomeomorph.symm ((S.symm : K → K)^[r] u).1 = _
      rw [ihr]
  have hS_val : ∀ (r : ℕ) (u : K),
      ((S : K → K)^[r] u).1 = (cantorShiftHomeomorph^[r] u.1) := by
    intro r
    induction r with
    | zero => intro u; rfl
    | succ r ihr =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change cantorShiftHomeomorph ((S : K → K)^[r] u).1 = _
      rw [ihr]
  have hmatch : ∀ (k N : ℕ) (z : K), ∃ x ∈ X₀,
      ∀ m : ℕ, m < N → projPrefix k (Φ x) (m : ℤ) = projPrefix k z.1 (m : ℤ) := by
    intro k N z
    let u : Fin N → (Fin (k + 1) → Bool) := shiftWord (projPrefix k z.1) N
    let U : Set (ℤ → ℕ → Bool) := projPrefix k ⁻¹' shiftCylinder 0 u
    have hU_open : IsOpen U :=
      (isClopen_shiftCylinder 0 u).isOpen.preimage (continuous_projPrefix k)
    have hzK : z.1 ∈ ν.support := z.2
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hzK
    have hμU_ne : μ (Φ ⁻¹' U) ≠ 0 := by
      rw [← Measure.map_apply hΦ_meas hU_open.measurableSet]
      exact (hzK U (fun i => by rw [zero_add]; rfl) hU_open).ne'
    have hinter_ne : (X₀ ∩ Φ ⁻¹' U).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hμU_ne (measure_mono_null
        (show Φ ⁻¹' U ⊆ X₀ᶜ from fun x hx hx0 =>
          Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx0, hx⟩) hX₀_null)
    rcases hinter_ne with ⟨x, hx0, hxU⟩
    refine ⟨x, hx0, fun m hm => ?_⟩
    have hx' := hxU ⟨m, hm⟩
    rw [zero_add] at hx'
    exact hx'
  have hcyl_unif : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)),
      ∃ g : K → ℝ, TendstoUniformly
        (fun W (z : K) => shiftWordFreq (projPrefix k z.1) L w W) g atTop := by
    intro k L w
    refine tendstoUniformly_of_uniformCauchy_real _ fun ε hε => ?_
    obtain ⟨W₀, hW₀⟩ := hcauchy k L w ε hε
    refine ⟨W₀, fun W₁ hW₁ W₂ hW₂ z => ?_⟩
    obtain ⟨x, hx0, hx_agree⟩ := hmatch k (max W₁ W₂ + L) z
    have h1 : shiftWordFreq (projPrefix k z.1) L w W₁ =
        wordFreq e (prefixPartition Q k) L w W₁ x := by
      rw [shiftWordFreq_eq_of_prefix_agree (η₂ := projPrefix k (Φ x))
        (fun m hm => (hx_agree m (by omega)).symm) w,
        projPrefix_comp_cantorItinerary, shiftWordFreq_itinerary]
    have h2 : shiftWordFreq (projPrefix k z.1) L w W₂ =
        wordFreq e (prefixPartition Q k) L w W₂ x := by
      rw [shiftWordFreq_eq_of_prefix_agree (η₂ := projPrefix k (Φ x))
        (fun m hm => (hx_agree m (by omega)).symm) w,
        projPrefix_comp_cantorItinerary, shiftWordFreq_itinerary]
    rw [h1, h2]
    exact hW₀ W₁ hW₁ W₂ hW₂ x hx0
  choose gCyl hgCyl using hcyl_unif
  have hUnif : MeasureTheory.IsUniform (S : K → K) := by
    intro f
    refine tendstoUniformly_of_uniformCauchy_real _ fun ε hε => ?_
    obtain ⟨m, k, hmod⟩ := exists_coord_modulus_of_continuous_on_compact_cantor
      hK_closed.isCompact f (ε / 3) (by positivity)
    let L : ℕ := 2 * m + 1
    let cell : (Fin L → (Fin (k + 1) → Bool)) → Set K := fun w =>
      {z : K | shiftWord (projPrefix k ((S.symm : K → K)^[m] z).1) L = w}
    let coeff : (Fin L → (Fin (k + 1) → Bool)) → ℝ := fun w =>
      if h : (cell w).Nonempty then f h.some else 0
    let ind : (Fin L → (Fin (k + 1) → Bool)) → K → ℝ := fun w z =>
      if shiftWord (projPrefix k z.1) L = w then 1 else 0
    let fApprox : K → ℝ := fun z =>
      ∑ w : Fin L → (Fin (k + 1) → Bool), coeff w * ind w ((S.symm : K → K)^[m] z)
    have hclose : ∀ z : K, |f z - fApprox z| ≤ ε / 3 := by
      intro z
      let wz : Fin L → (Fin (k + 1) → Bool) :=
        shiftWord (projPrefix k ((S.symm : K → K)^[m] z).1) L
      have hfA : fApprox z = coeff wz := by
        simp only [fApprox]
        rw [Finset.sum_eq_single wz]
        · simp [ind, wz]
        · intro w _ hw; simp [ind, wz, hw.symm]
        · intro h; exact absurd (Finset.mem_univ wz) h
      have hne : (cell wz).Nonempty := ⟨z, rfl⟩
      rw [hfA]
      simp only [coeff, dite_eq_left, hne]
      have hagree : ∀ t : ℤ, -(m : ℤ) ≤ t → t ≤ (m : ℤ) → ∀ j ≤ k,
          z.1 t j = hne.some.1 t j := by
        intro t ht1 ht2 j hj
        have hidx : (t + (m : ℤ)).toNat < L := by omega
        have heq := congrFun (congrFun hne.some_mem ⟨(t + (m : ℤ)).toNat, hidx⟩)
          ⟨j, Nat.lt_succ_of_le hj⟩
        change ((S.symm : K → K)^[m] hne.some).1 (((t + (m : ℤ)).toNat : ℕ) : ℤ) j =
          ((S.symm : K → K)^[m] z).1 (((t + (m : ℤ)).toNat : ℕ) : ℤ) j at heq
        simp only [hSsymm_val, cantorShift_symm_iterate_apply] at heq
        have hsub : (((t + (m : ℤ)).toNat : ℕ) : ℤ) - (m : ℤ) = t := by omega
        rw [hsub] at heq
        exact heq.symm
      exact (hmod z hne.some hagree).le
    let gApprox : K → ℝ := fun z =>
      ∑ w : Fin L → (Fin (k + 1) → Bool), coeff w * gCyl k L w ((S.symm : K → K)^[m] z)
    have hA_unif : TendstoUniformly
        (fun W (z : K) => birkhoffAverage ℝ (S : K → K) fApprox W z) gApprox atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro δ hδ
      let Ncard : ℕ := Fintype.card (Fin L → (Fin (k + 1) → Bool))
      have hNpos : (0 : ℝ) < (Ncard : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hterm : ∀ w : Fin L → (Fin (k + 1) → Bool),
          ∃ Ww : ℕ, ∀ W ≥ Ww, ∀ z : K,
            |coeff w * birkhoffAverage ℝ (S : K → K) (ind w) W ((S.symm : K → K)^[m] z) -
              coeff w * gCyl k L w ((S.symm : K → K)^[m] z)| < δ / (Ncard : ℝ) := by
        intro w
        have hη : 0 < δ / ((Ncard : ℝ) * (|coeff w| + 1)) := by positivity
        obtain ⟨Ww, hWw⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp (hgCyl k L w) _ hη)
        refine ⟨Ww, fun W hW z => ?_⟩
        rw [← mul_sub, abs_mul, birkhoffAverage_indicator_shiftCylinder_eq_shiftWordFreq]
        have hlt := hWw W hW ((S.symm : K → K)^[m] z)
        rw [Real.dist_eq, abs_sub_comm] at hlt
        calc |coeff w| * |shiftWordFreq (projPrefix k ((S.symm : K → K)^[m] z).1) L w W -
              gCyl k L w ((S.symm : K → K)^[m] z)|
            ≤ |coeff w| * (δ / ((Ncard : ℝ) * (|coeff w| + 1))) :=
              mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
          _ < (|coeff w| + 1) * (δ / ((Ncard : ℝ) * (|coeff w| + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one _) hη
          _ = δ / (Ncard : ℝ) := by
              have hne : |coeff w| + 1 ≠ 0 := by positivity
              field_simp
      choose Ww hWw using hterm
      let W₀ : ℕ := Finset.univ.sup Ww
      refine eventually_atTop.mpr ⟨W₀, fun W hW z => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hba_eq : birkhoffAverage ℝ (S : K → K) fApprox W z =
          ∑ w : Fin L → (Fin (k + 1) → Bool),
            coeff w * birkhoffAverage ℝ (S : K → K) (ind w) W ((S.symm : K → K)^[m] z) := by
        simp only [fApprox]
        rw [birkhoffAverage_finset_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [birkhoffAverage_const_mul]
        congr 1
        exact birkhoffAverage_comp_equiv_symm S.toEquiv (ind w) m W z
      rw [hba_eq]
      simp only [gApprox, ← Finset.sum_sub_distrib]
      calc |∑ w : Fin L → (Fin (k + 1) → Bool),
              (coeff w * birkhoffAverage ℝ (S : K → K) (ind w) W ((S.symm : K → K)^[m] z) -
                coeff w * gCyl k L w ((S.symm : K → K)^[m] z))|
          ≤ ∑ w : Fin L → (Fin (k + 1) → Bool),
              |coeff w * birkhoffAverage ℝ (S : K → K) (ind w) W ((S.symm : K → K)^[m] z) -
                coeff w * gCyl k L w ((S.symm : K → K)^[m] z)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _w : Fin L → (Fin (k + 1) → Bool), (δ / (Ncard : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ =>
              hWw w W (le_trans (Finset.le_sup (f := Ww) (Finset.mem_univ w)) hW) z
        _ = δ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
    obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hA_unif (ε / 6) (by positivity))
    refine ⟨W₀, fun W₁ hW₁ W₂ hW₂ z => ?_⟩
    have h1 := birkhoffAverage_linear_bound (S : K → K) f fApprox (ε / 3) (by positivity)
      hclose W₁ z
    have h2 := birkhoffAverage_linear_bound (S : K → K) f fApprox (ε / 3) (by positivity)
      hclose W₂ z
    have h3 : |birkhoffAverage ℝ (S : K → K) fApprox W₁ z - gApprox z| < ε / 6 := by
      have h := hW₀ W₁ hW₁ z
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h
    have h4 : |birkhoffAverage ℝ (S : K → K) fApprox W₂ z - gApprox z| < ε / 6 := by
      have h := hW₀ W₂ hW₂ z
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h
    have htri : ∀ x₁ y₁ c y₂ x₂ : ℝ,
        |x₁ - y₁| ≤ ε / 3 → |x₂ - y₂| ≤ ε / 3 → |y₁ - c| < ε / 6 → |y₂ - c| < ε / 6 →
        |x₁ - x₂| < ε := fun x₁ y₁ c y₂ x₂ hx1 hx2 hy1 hy2 => by
      have ht1 : |x₁ - x₂| ≤ |x₁ - y₁| + |y₁ - x₂| := abs_sub_le x₁ y₁ x₂
      have ht2 : |y₁ - x₂| ≤ |y₁ - c| + |c - x₂| := abs_sub_le y₁ c x₂
      have ht3 : |c - x₂| ≤ |c - y₂| + |y₂ - x₂| := abs_sub_le c y₂ x₂
      rw [abs_sub_comm c y₂, abs_sub_comm y₂ x₂] at ht3
      linarith
    exact htri _ _ _ _ _ h1 h2 h3 h4
  have hgCyl_pos : ∀ (k L : ℕ) (z : K), 0 < gCyl k L (shiftWord (projPrefix k z.1) L) z := by
    intro k L z
    let w : Fin L → (Fin (k + 1) → Bool) := shiftWord (projPrefix k z.1) L
    obtain ⟨η, hη, Wpos, hWpos⟩ := hpos k L w
    obtain ⟨W₁, hW₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp (hgCyl k L w) (η / 4) (by positivity))
    obtain ⟨W₂, _⟩ := hcauchy k L w (η / 4) (by positivity)
    let W := max Wpos (max W₁ W₂)
    obtain ⟨x, hx0, hx_agree⟩ := hmatch k (W + L) z
    have hit_eq : itineraryWord e (prefixPartition Q k) L x = w := by
      funext i
      have h1 := hx_agree i.1 (by omega)
      rw [projPrefix_comp_cantorItinerary] at h1
      change prefixPartition Q k (e^[i.1] x) = projPrefix k z.1 (i.1 : ℤ)
      change prefixPartition Q k ((e.toEquiv ^ (i.1 : ℤ)) x) = projPrefix k z.1 (i.1 : ℤ) at h1
      simpa [zpow_natCast, Equiv.Perm.coe_pow] using h1
    have hge : η ≤ wordFreq e (prefixPartition Q k) L w W x :=
      hWpos x hx0 hit_eq W (le_max_left _ _)
    have hswf : shiftWordFreq (projPrefix k z.1) L w W =
        wordFreq e (prefixPartition Q k) L w W x := by
      rw [shiftWordFreq_eq_of_prefix_agree (η₂ := projPrefix k (Φ x))
        (fun m hm => (hx_agree m hm).symm) w,
        projPrefix_comp_cantorItinerary, shiftWordFreq_itinerary]
    have hdist : |gCyl k L w z - shiftWordFreq (projPrefix k z.1) L w W| < η / 4 := by
      simpa [Real.dist_eq] using hW₁ W (le_trans (le_max_left _ _) (le_max_right _ _)) z
    rw [hswf] at hdist
    linarith [abs_lt.mp hdist]
  have hgCyl_cont : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)), Continuous (gCyl k L w) := by
    intro k L w
    refine (hgCyl k L w).continuous (Frequently.of_forall fun W => ?_)
    have hfun : (fun z : K => shiftWordFreq (projPrefix k z.1) L w W) =
        fun z : K => birkhoffAverage ℝ (S : K → K)
          (fun u : K => if shiftWord (projPrefix k u.1) L = w then 1 else 0) W z := by
      funext z
      exact (birkhoffAverage_indicator_shiftCylinder_eq_shiftWordFreq hK_fwd hK_bwd k L W w z).symm
    rw [hfun]
    refine continuous_birkhoffAverage_of_cont S.continuous _ ?_ W
    have hcl : IsClopen {u : K | shiftWord (projPrefix k u.1) L = w} := by
      have heq : {u : K | shiftWord (projPrefix k u.1) L = w} =
          (projPrefix k ∘ (Subtype.val : K → ℤ → ℕ → Bool)) ⁻¹' shiftCylinder 0 w := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
          UniformBlockRefinement.shiftCylinder_zero]
      rw [heq]
      exact (isClopen_shiftCylinder 0 w).preimage
        ((continuous_projPrefix k).comp continuous_subtype_val)
    exact Continuous.if (fun a ha => by
      have hfr : frontier {u : K | shiftWord (projPrefix k u.1) L = w} = ∅ :=
        isClopen_iff_frontier_eq_empty.mp hcl
      rw [hfr] at ha; exact ha.elim) continuous_const continuous_const
  have hgCyl_inv : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (z : K),
      gCyl k L w (S z) = gCyl k L w z := by
    intro k L w z
    let ind : K → ℝ := fun u => if shiftWord (projPrefix k u.1) L = w then 1 else 0
    refine limit_birkhoffAverage_invariant (S := (S : K → K)) (f := ind) (M := 1)
      (fun u => by simp only [ind]; split_ifs <;> norm_num) (fun u => ?_) z
    have hfun : (fun W => birkhoffAverage ℝ (S : K → K) ind W u) =
        fun W => shiftWordFreq (projPrefix k u.1) L w W := funext fun W =>
      birkhoffAverage_indicator_shiftCylinder_eq_shiftWordFreq hK_fwd hK_bwd k L W w u
    rw [hfun]
    exact (hgCyl k L w).tendsto_at u
  have hSemi : Dynamics.IsSemiSimple (S : K → K) := by
    intro z
    let orb : Set K := Set.range (fun n : ℕ => (S : K → K)^[n] z)
    let M : Set K := closure orb
    have hzM : z ∈ M := subset_closure ⟨0, rfl⟩
    have hM_fwd : MapsTo (S : K → K) M M := by
      have horb : MapsTo (S : K → K) orb orb := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n + 1, Function.iterate_succ_apply' S n z⟩
      exact horb.closure S.continuous
    refine ⟨M, ?_, hzM⟩
    rw [Dynamics.isMinimalSubset_iff]
    refine ⟨⟨z, hzM⟩, isClosed_closure, hM_fwd, fun Lsub hLsub hLne hLcl hLfwd => ?_⟩
    rcases hLne with ⟨y, hyL⟩
    have hyM : y ∈ M := hLsub hyL
    have hzL : z ∈ Lsub := by
      rw [← hLcl.closure_eq, mem_closure_iff]
      intro U hUo hzU
      rcases isOpen_induced_iff.mp hUo with ⟨V, hVo, rfl⟩
      rw [isOpen_pi_iff] at hVo
      obtain ⟨I, u, hu, hIsub⟩ := hVo z.1 hzU
      have hcoord : ∀ t ∈ I, ∃ kt : ℕ, ∀ g : ℕ → Bool,
          (∀ j ≤ kt, g j = z.1 t j) → g ∈ u t := by
        intro t ht
        have hut := (hu t ht).1
        rw [isOpen_pi_iff] at hut
        obtain ⟨Jt, vt, hvt, hJtsub⟩ := hut (z.1 t) (hu t ht).2
        refine ⟨Jt.sup id, fun g hg => hJtsub fun j hj => ?_⟩
        rw [hg j (Finset.le_sup (f := id) hj)]
        exact (hvt j hj).2
      choose kt hkt using hcoord
      let m : ℕ := I.sup (fun t => t.natAbs)
      let k : ℕ := I.attach.sup (fun t => kt t.1 t.2)
      let z' : K := (S.symm : K → K)^[m] z
      let L : ℕ := 2 * m + 1
      let w : Fin L → (Fin (k + 1) → Bool) := shiftWord (projPrefix k z'.1) L
      have hg_pos : 0 < gCyl k L w z' := hgCyl_pos k L z'
      have hinv_iter : ∀ n : ℕ, ∀ q : K, gCyl k L w ((S : K → K)^[n] q) = gCyl k L w q := by
        intro n
        induction n with
        | zero => intro q; rfl
        | succ n ih => intro q; rw [Function.iterate_succ_apply', hgCyl_inv, ih]
      have hSz'_eq : (S : K → K)^[m] z' = z := by
        dsimp only [z']
        suffices ∀ q : K, (S : K → K)^[m] ((S.symm : K → K)^[m] q) = q from this z
        clear * -
        induction m with
        | zero => intro q; rfl
        | succ m ih =>
          intro q
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, S.apply_symm_apply]
      have hgz : gCyl k L w z = gCyl k L w z' := by rw [← hSz'_eq, hinv_iter]
      have hgy : gCyl k L w y = gCyl k L w z := by
        have hconst : EqOn (gCyl k L w) (fun _ => gCyl k L w z) orb := by
          rintro _ ⟨n, rfl⟩; exact hinv_iter n z
        exact hconst.closure (hgCyl_cont k L w) continuous_const hyM
      have hgy_pos : 0 < gCyl k L w y := by rw [hgy, hgz]; exact hg_pos
      have htend_y := (hgCyl k L w).tendsto_at y
      obtain ⟨W, hW⟩ := eventually_atTop.mp (htend_y.eventually (Ioi_mem_nhds hgy_pos))
      have hW_pos : 0 < shiftWordFreq (projPrefix k y.1) L w W := hW W le_rfl
      have hswf_y : shiftWordFreq (projPrefix k y.1) L w W =
          (((Finset.univ : Finset (Fin W)).filter fun j =>
            shiftWord ((shiftMap (Fin (k + 1) → Bool))^[j.1] (projPrefix k y.1)) L = w).card : ℝ) /
            (W : ℝ) := rfl
      rw [hswf_y] at hW_pos
      have hcard_pos : 0 < ((Finset.univ : Finset (Fin W)).filter fun j =>
          shiftWord ((shiftMap (Fin (k + 1) → Bool))^[j.1] (projPrefix k y.1)) L = w).card := by
        by_contra hc
        have h0 : ((Finset.univ : Finset (Fin W)).filter fun j =>
            shiftWord ((shiftMap (Fin (k + 1) → Bool))^[j.1] (projPrefix k y.1)) L = w).card = 0 :=
          by omega
        rw [h0, Nat.cast_zero, zero_div] at hW_pos
        exact lt_irrefl 0 hW_pos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
      have hj_eq : shiftWord ((shiftMap (Fin (k + 1) → Bool))^[j.1] (projPrefix k y.1)) L = w :=
        (Finset.mem_filter.mp hj).2
      let y' : K := (S : K → K)^[j.1 + m] y
      have hy'L : y' ∈ Lsub := by
        have hitL : ∀ r : ℕ, (S : K → K)^[r] y ∈ Lsub := fun r => by
          induction r with
          | zero => exact hyL
          | succ r ih => rw [Function.iterate_succ_apply']; exact hLfwd ih
        exact hitL (j.1 + m)
      have hy'V : y'.1 ∈ V := hIsub fun t ht => by
        have htabs : t.natAbs ≤ m := Finset.le_sup (f := fun s : ℤ => s.natAbs) ht
        have hkt_le : kt t ht ≤ k :=
          Finset.le_sup (f := fun s : {s // s ∈ I} => kt s.1 s.2) (Finset.mem_attach I ⟨t, ht⟩)
        refine hkt t ht (y'.1 t) fun i hi => ?_
        have hidx : (t + (m : ℤ)).toNat < L := by omega
        have heq := congrFun (congrFun hj_eq ⟨(t + (m : ℤ)).toNat, hidx⟩)
          ⟨i, Nat.lt_succ_of_le (le_trans hi hkt_le)⟩
        change ((shiftMap (Fin (k + 1) → Bool))^[j.1] (projPrefix k y.1))
            ((t + (m : ℤ)).toNat : ℤ) ⟨i, Nat.lt_succ_of_le (le_trans hi hkt_le)⟩ =
          z'.1 ((t + (m : ℤ)).toNat : ℤ) i at heq
        rw [shiftMap_iterate] at heq
        change y.1 (((t + (m : ℤ)).toNat : ℤ) + (j.1 : ℤ)) i =
          z'.1 ((t + (m : ℤ)).toNat : ℤ) i at heq
        simp only [y', hS_val, cantorShift_iterate_apply, z', hSsymm_val,
          cantorShift_symm_iterate_apply] at heq ⊢
        have h1 : t + ((j.1 + m : ℕ) : ℤ) = ((t + (m : ℤ)).toNat : ℤ) + (j.1 : ℤ) := by
          push_cast; omega
        have h2 : ((t + (m : ℤ)).toNat : ℤ) - (m : ℤ) = t := by omega
        rw [h1]
        rw [h2] at heq
        exact heq
      exact ⟨y', hy'V, hy'L⟩
    have horb_sub : orb ⊆ Lsub := by
      rintro _ ⟨n, rfl⟩
      dsimp only
      induction n with
      | zero => exact hzL
      | succ n ih => rw [Function.iterate_succ_apply']; exact hLfwd ih
    exact Subset.antisymm hLsub (closure_minimal horb_sub hLcl)
  have hIso : MeasureTheory.IsFullMeasureIsomorphic (e : X → X) μ (S : K → K) νK := by
    let X₁ : Set X := X₀ ∩ Φ ⁻¹' K
    have hX₁_meas : MeasurableSet X₁ := hX₀_meas.inter (hK_meas.preimage hΦ_meas)
    have hX₁_null : μ X₁ᶜ = 0 := by
      rw [show X₁ᶜ = X₀ᶜ ∪ Φ ⁻¹' Kᶜ by ext x; simp [X₁]]
      exact measure_union_null hX₀_null (by rwa [← Measure.map_apply hΦ_meas hK_meas.compl])
    have hX₁_fwd : MapsTo (e : X → X) X₁ X₁ := fun x ⟨hx0, hxK⟩ =>
      ⟨hX₀_fwd hx0, by change cantorItinerary e Q (e x) ∈ K; rw [cantorItinerary_equivariant]
                       exact hK_fwd hxK⟩
    let Φ₁ : X₁ → K := fun x => ⟨Φ x.1, x.2.2⟩
    have hΦ₁_meas : Measurable Φ₁ := (hΦ_meas.comp measurable_subtype_coe).subtype_mk
    have hΦ₁_inj : Function.Injective Φ₁ := fun x y hxy =>
      Subtype.ext (hinj x.2.1 y.2.1 (funext fun k => by
        have h0 := congrFun (congrFun (congrArg Subtype.val hxy) 0) k
        change Q k ((e.toEquiv ^ (0 : ℤ)) x.1) = Q k ((e.toEquiv ^ (0 : ℤ)) y.1) at h0
        simpa using h0))
    have : StandardBorelSpace X₁ :=
      MeasurableEmbedding.standardBorel (MeasurableEmbedding.subtype_coe hX₁_meas)
    have hΦ₁_emb : MeasurableEmbedding Φ₁ := hΦ₁_meas.measurableEmbedding hΦ₁_inj
    let Y₁ : Set K := Set.range Φ₁
    have hY₁_meas : MeasurableSet Y₁ := hΦ₁_emb.measurableSet_range
    have hY₁_fwd : MapsTo (S : K → K) Y₁ Y₁ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨hX₁_fwd.restrict e X₁ X₁ x, Subtype.ext (cantorItinerary_equivariant e Q x.1)⟩
    have hΦ₁_mp : MeasurePreserving Φ₁ (μ.comap Subtype.val) νK :=
      ⟨hΦ₁_meas, by
        rw [← hembK.comap_map ((μ.comap Subtype.val).map Φ₁), ← hembK.comap_map νK,
          Measure.map_map hembK.measurable hΦ₁_meas, hνK_map,
          show (Subtype.val : K → ℤ → ℕ → Bool) ∘ Φ₁ = Φ ∘ (Subtype.val : X₁ → X) from rfl,
          ← Measure.map_map hΦ_meas measurable_subtype_coe,
          map_comap_subtype_val_self hX₁_meas hX₁_null]⟩
    have hY₁_null : νK Y₁ᶜ = 0 := by
      rw [← hΦ₁_mp.map_eq, Measure.map_apply hΦ₁_meas hY₁_meas.compl,
        show Φ₁ ⁻¹' Y₁ᶜ = ∅ by ext x; simp [Y₁], measure_empty]
    let e₁ : X₁ ≃ᵐ Y₁ :=
      (hΦ₁_meas.subtype_mk : Measurable (Set.rangeFactorization Φ₁)).measurableEquivOfBijective
        ⟨fun _ _ h => hΦ₁_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have he₁_mp : MeasurePreserving e₁ (μ.comap Subtype.val) (νK.comap Subtype.val) :=
      ⟨e₁.measurable, by
        have hembY₁ : MeasurableEmbedding (Subtype.val : Y₁ → K) :=
          MeasurableEmbedding.subtype_coe hY₁_meas
        rw [← hembY₁.comap_map ((μ.comap Subtype.val).map e₁),
          Measure.map_map hembY₁.measurable e₁.measurable,
          show (Subtype.val : Y₁ → K) ∘ e₁ = Φ₁ from rfl, hΦ₁_mp.map_eq]⟩
    have hconj : ∀ x : X₁, e₁ (hX₁_fwd.restrict e X₁ X₁ x) = hY₁_fwd.restrict S Y₁ Y₁ (e₁ x) :=
      fun x => Subtype.ext (Subtype.ext (cantorItinerary_equivariant e Q x.1))
    exact ⟨X₁, Y₁, hX₁_meas, hY₁_meas, hX₁_null, hY₁_null, hX₁_fwd, hY₁_fwd, e₁, he₁_mp, hconj⟩
  exact ⟨⟨hUnif, hSemi⟩, hIso, ⟨⟨νK, hS_mp, hνK_prob, hIso⟩, ⟨hUnif, hSemi⟩⟩⟩

end CantorBridge

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselUniformBridge
