module

public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.RepresentationTheory.Compact.Haar

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Compact-Group Haar Randomization Tests, Exchangeability, and Orbit Independence

Monte Carlo randomization tests, full permutation exchangeability of orbit samples, Type-I error
super-uniformity, and the orbit-independence lemma for general measurable group actions and
normalized Haar probability measures on compact topological groups.

## Main declarations

- `ProbabilityTheory.measurable_monteCarloPValue_uncurry_of_measurableSMul₂`,
  `ProbabilityTheory.haarOrbitSample`, `ProbabilityTheory.haarOrbitSample_def`,
  `ProbabilityTheory.haarOrbitSample_zero`, `ProbabilityTheory.haarOrbitSample_succ`,
  `ProbabilityTheory.measurable_haarOrbitSample`: joint measurability of `monteCarloPValue`
  and the `(B + 1)`-tuple orbit sample `(x, g₀ • x, ..., g_{B-1} • x)` under
  `[MeasurableSMul₂ G 𝒳]`.
- `ProbabilityTheory.map_rightMul_inv_pi_eq`,
  `ProbabilityTheory.map_mcSwap_prod_eq_of_isMulRightInvariant`: right-translation invariance of
  product laws `Q^{\otimes B}` and measure preservation of the Monte Carlo swap map.
- `ProbabilityTheory.map_haarOrbitSample_eq_map_allSmul`,
  `ProbabilityTheory.map_perm_haarOrbitSample_eq`,
  `ProbabilityTheory.map_haarOrbitSample_haarProb_eq_map_allSmul`,
  `ProbabilityTheory.map_perm_haarOrbitSample_haarProb_eq`: full permutation exchangeability of
  `(X, G₁ • X, ..., G_B • X)` under right-invariant `Q` and `TauCeti.haarProb G`.
- `ProbabilityTheory.measureReal_prod_monteCarloPValue_le_div_natFloor_of_isMulRightInvariant`,
  `ProbabilityTheory.measureReal_prod_monteCarloPValue_le_of_isMulRightInvariant`,
  `ProbabilityTheory.measureReal_prod_monteCarloPValue_haarProb_le_div_natFloor`,
  `ProbabilityTheory.measureReal_prod_monteCarloPValue_haarProb_le`: finite-sample Type-I error
  bounds at level `α ≥ 0`.
- `ProbabilityTheory.map_pair_smul_prod_eq_of_isGroupInvariantLaw`,
  `ProbabilityTheory.map_smul_prod_eq_of_isGroupInvariantLaw`,
  `ProbabilityTheory.indepFun_fst_smul_of_isGroupInvariantLaw`,
  `ProbabilityTheory.map_comp_smul_prod_eq_of_isGroupInvariantLaw`,
  `ProbabilityTheory.map_smul_add_smul_prod_eq_of_isGroupInvariantLaw`: the orbit-independence
  lemma (`G` independent of `G • X`) for any probability measure `Q` on `G` and `G`-invariant `P`.
- Positive witnesses on `ℝ` (`G = ℤˣ`, `P = TauCeti.Probability.rademacherMeasure`,
  `Q = uniformOn (Set.univ : Set ℤˣ)`) and on `ℂ` (`G = Circle`, `P = stdGaussian ℂ`,
  `Q = TauCeti.haarProb Circle`), and sharpness counterexamples (`Measure.dirac (1 : ℝ)` under
  `ℤˣ`) showing that `IsGroupInvariantLaw` cannot be dropped.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

private lemma measurable_card_filter_univ {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    {P : α → ι → Prop} (hP : ∀ i, MeasurableSet {a : α | P a i}) :
    Measurable fun a : α ↦ (by classical exact (Finset.univ.filter fun i : ι ↦ P a i).card) := by
  classical
  rw [show (fun a : α ↦ (Finset.univ.filter fun i : ι ↦ P a i).card) =
      fun a ↦ ∑ i : ι, if P a i then 1 else 0 by ext a; simp [Finset.sum_boole]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

private lemma card_self_rank_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ((by classical exact (Finset.univ.filter fun i : ι ↦
        ((Finset.univ.filter fun j : ι ↦ f i ≤ f j).card : ℝ) ≤ c).card : ℕ) : ℝ) ≤ c := by
  classical
  let S := Finset.univ.filter fun i : ι ↦ ((Finset.univ.filter fun j : ι ↦ f i ≤ f j).card : ℝ) ≤ c
  change (S.card : ℝ) ≤ c
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hc
  · obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image f hS
    have hsub : S ⊆ Finset.univ.filter fun j : ι ↦ f i₀ ≤ f j := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀_min j hj
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (Finset.mem_filter.1 hi₀S).2

private lemma measureReal_le_of_orbit_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : ι → Ω → Ω}
    (hΦ_meas : ∀ i, Measurable (Φ i)) (hΦ_map : ∀ i, μ.map (Φ i) = μ) {E : Set Ω}
    (hE : MeasurableSet E) {K : ℝ} (hpt : ∀ ω : Ω,
      ((by classical exact (Finset.univ.filter fun i : ι ↦ Φ i ω ∈ E).card : ℕ) : ℝ) ≤ K) :
    μ.real E ≤ K / (Fintype.card ι : ℝ) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hΦ_real : ∀ i, μ.real (Φ i ⁻¹' E) = μ.real E := fun i ↦ by
    rw [Measure.real, ← Measure.map_apply (hΦ_meas i) hE, hΦ_map i, ← Measure.real]
  have hint : ∀ i : ι, Integrable ((Φ i ⁻¹' E).indicator (1 : Ω → ℝ)) μ :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hE.preimage (hΦ_meas i))
  have hsum : (Fintype.card ι : ℝ) * μ.real E =
      ∫ ω, (∑ i : ι, (Φ i ⁻¹' E).indicator (1 : Ω → ℝ) ω) ∂μ := by
    rw [show (Fintype.card ι : ℝ) * μ.real E = ∑ i : ι, μ.real (Φ i ⁻¹' E) by simp [hΦ_real],
      Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (hE.preimage (hΦ_meas i))).symm,
      ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hle : ∫ ω, (∑ i : ι, (Φ i ⁻¹' E).indicator (1 : Ω → ℝ) ω) ∂μ ≤ K := by
    simpa using integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
      (integrable_const K) fun ω ↦ by simpa [Set.indicator_apply, Finset.sum_boole] using hpt ω
  rw [le_div_iff₀ hpos, mul_comm]; linarith

/-! ### 1. Joint Measurability, Orbit Sample, and Swap Preservation -/

section MeasurabilityAndOrbitSample

variable {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]

/-- The `(B + 1)`-tuple orbit sample `(x, g₀ • x, ..., g_{B-1} • x)` formed from an observed
point `x : 𝒳` and `B` group draws `g : Fin B → G`. -/
def haarOrbitSample (x : 𝒳) (g : Fin B → G) : Fin (B + 1) → 𝒳 :=
  Fin.cons x (fun b ↦ g b • x)

/-- Definitional unfolding of `haarOrbitSample`. -/
theorem haarOrbitSample_def (x : 𝒳) (g : Fin B → G) :
    haarOrbitSample x g = Fin.cons x (fun b ↦ g b • x) := rfl

/-- Coordinate `0` of `haarOrbitSample x g` is `x`. -/
@[simp, grind =]
theorem haarOrbitSample_zero (x : 𝒳) (g : Fin B → G) : haarOrbitSample x g 0 = x := rfl

/-- Coordinate `b.succ` of `haarOrbitSample x g` is `g b • x`. -/
@[simp, grind =]
theorem haarOrbitSample_succ (x : 𝒳) (g : Fin B → G) (b : Fin B) :
    haarOrbitSample x g b.succ = g b • x := rfl

variable [MeasurableSpace G] [MeasurableSpace 𝒳] [MeasurableSMul₂ G 𝒳]

/-- Joint measurability of `(x, g) ↦ monteCarloPValue T x g` under jointly measurable group
actions `[MeasurableSMul₂ G 𝒳]` and measurable `T` (without countability of `G`). -/
theorem measurable_monteCarloPValue_uncurry_of_measurableSMul₂ {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable fun p : 𝒳 × (Fin B → G) ↦ monteCarloPValue T p.1 p.2 := by
  simp_rw [monteCarloPValue_def]
  exact ((measurable_from_top (f := fun k : ℕ ↦ ((1 + k : ℕ) : ℝ))).comp
    (measurable_card_filter_univ fun b ↦ measurableSet_le (hT.comp measurable_fst)
      (hT.comp (((measurable_pi_apply b).comp measurable_snd).smul measurable_fst)))).div_const _

/-- Joint measurability of `(x, g) ↦ haarOrbitSample x g` under `[MeasurableSMul₂ G 𝒳]`. -/
@[fun_prop]
theorem measurable_haarOrbitSample :
    Measurable fun p : 𝒳 × (Fin B → G) ↦ haarOrbitSample p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  induction i using Fin.cases with
  | zero => exact measurable_fst
  | succ b => exact ((measurable_pi_apply b).comp measurable_snd).smul measurable_fst

end MeasurabilityAndOrbitSample

section RightInvarianceAndSwap

/-- Right multiplication by `g₀⁻¹` preserves the `B`-fold product measure `Q^{\otimes B}` for any
right-invariant probability measure `Q`. -/
theorem map_rightMul_inv_pi_eq {G : Type*} {B : ℕ} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {Q : Measure G} [IsProbabilityMeasure Q] [Q.IsMulRightInvariant]
    (g₀ : G) :
    (Measure.pi fun _ : Fin B ↦ Q).map (fun g b ↦ g b * g₀⁻¹) =
      Measure.pi fun _ : Fin B ↦ Q := by
  have hq : Q.map (· * g₀⁻¹) = Q := map_mul_right_eq_self Q g₀⁻¹
  have : SigmaFinite (Q.map (· * g₀⁻¹)) := by rw [hq]; infer_instance
  rw [Measure.pi_map_pi fun _ ↦ (measurable_mul_const g₀⁻¹).aemeasurable]
  simp_rw [hq]

private lemma map_mcSwap_pi_eq_succ {G : Type*} {m : ℕ} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {Q : Measure G} [IsProbabilityMeasure Q]
    [Q.IsMulRightInvariant] [Q.IsInvInvariant] (b₀ : Fin (m + 1)) :
    (Measure.pi fun _ : Fin (m + 1) ↦ Q).map
      (fun g b ↦ if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹) =
      Measure.pi fun _ : Fin (m + 1) ↦ Q := by
  let e : (Fin (m + 1) → G) ≃ᵐ G × (Fin m → G) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ G) b₀
  let swapG : (Fin (m + 1) → G) → (Fin (m + 1) → G) :=
    fun g b ↦ if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹
  let φ : G × (Fin m → G) → G × (Fin m → G) := fun p ↦ (p.1⁻¹, fun j ↦ p.2 j * p.1⁻¹)
  have hswapG_meas : Measurable swapG := measurable_pi_iff.2 fun b ↦ by
    by_cases hb : b = b₀
    · simp only [swapG, hb, ↓reduceIte]
      exact (measurable_pi_apply b₀ : Measurable fun g : Fin (m + 1) → G ↦ g b₀).inv
    · simp only [swapG, hb, ↓reduceIte]
      exact (measurable_pi_apply b : Measurable fun g : Fin (m + 1) → G ↦ g b).mul
        (measurable_pi_apply b₀ : Measurable fun g : Fin (m + 1) → G ↦ g b₀).inv
  have hφ_meas : Measurable φ := measurable_fst.inv.prodMk
    (measurable_pi_iff.2 fun j ↦ ((measurable_pi_apply j).comp measurable_snd).mul
      measurable_fst.inv)
  have hcomm : swapG ∘ e.symm = e.symm ∘ φ := by
    funext p
    rcases p with ⟨g₀, g'⟩
    ext b
    change swapG (Fin.insertNth (α := fun _ ↦ G) b₀ g₀ g') b =
      Fin.insertNth (α := fun _ ↦ G) b₀ g₀⁻¹ (fun j ↦ g' j * g₀⁻¹) b
    refine b₀.succAboveCases ?_ ?_ b
    · simp [swapG]
    · intro j; simp [swapG, Fin.succAbove_ne]
  have hmap_φ : (Q.prod (Measure.pi fun _ : Fin m ↦ Q)).map φ =
      Q.prod (Measure.pi fun _ : Fin m ↦ Q) := by
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.prod_apply (hs.preimage hφ_meas),
      Measure.prod_apply hs]
    have hinner : ∀ g₀ : G,
        (Measure.pi fun _ : Fin m ↦ Q) ((fun g' ↦ φ (g₀, g')) ⁻¹' s) =
          (Measure.pi fun _ : Fin m ↦ Q) ((fun g' ↦ (g₀⁻¹, g')) ⁻¹' s) := fun g₀ ↦ by
      have hm_mul : Measurable (fun g' : Fin m → G ↦ fun j ↦ g' j * g₀⁻¹) :=
        measurable_pi_iff.2 fun j ↦
          (measurable_pi_apply j : Measurable fun g' : Fin m → G ↦ g' j).mul_const g₀⁻¹
      have hs_g₀ : MeasurableSet ((fun g' : Fin m → G ↦ (g₀⁻¹, g')) ⁻¹' s) :=
        hs.preimage (measurable_const.prodMk measurable_id)
      rw [show (fun g' ↦ φ (g₀, g')) ⁻¹' s =
            (fun g' j ↦ g' j * g₀⁻¹) ⁻¹' ((fun g' ↦ (g₀⁻¹, g')) ⁻¹' s) by rfl,
        ← Measure.map_apply hm_mul hs_g₀, map_rightMul_inv_pi_eq]
    simp_rw [show ∀ g₀ : G, Prod.mk g₀ ⁻¹' (φ ⁻¹' s) = (fun g' ↦ φ (g₀, g')) ⁻¹' s from
      fun _ ↦ rfl, hinner]
    have hmeas_int : Measurable fun g₀ : G ↦
        (Measure.pi fun _ : Fin m ↦ Q) (Prod.mk g₀ ⁻¹' s) :=
      measurable_measure_prodMk_left hs
    rw [← lintegral_map hmeas_int measurable_inv, Measure.map_inv_eq_self Q]
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Q) b₀).symm.map_eq
  change (Measure.pi fun _ : Fin (m + 1) ↦ Q).map swapG = Measure.pi fun _ : Fin (m + 1) ↦ Q
  rw [← he, Measure.map_map hswapG_meas e.symm.measurable, hcomm,
    ← Measure.map_map e.symm.measurable hφ_meas, hmap_φ]

private lemma map_mcSwap_pi_eq {G : Type*} {B : ℕ} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {Q : Measure G} [IsProbabilityMeasure Q]
    [Q.IsMulRightInvariant] [Q.IsInvInvariant] :
    ∀ b₀ : Fin B,
      (Measure.pi fun _ : Fin B ↦ Q).map
        (fun g b ↦ if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹) =
        Measure.pi fun _ : Fin B ↦ Q :=
  match B with
  | 0 => fun b₀ ↦ b₀.elim0
  | _ + 1 => map_mcSwap_pi_eq_succ

/-- Under a `G`-invariant probability law `P` and a right- and inversion-invariant probability
measure `Q`, the Monte Carlo swap map preserves `P.prod (Measure.pi fun _ : Fin B ↦ Q)`. -/
theorem map_mcSwap_prod_eq_of_isMulRightInvariant {G 𝒳 : Type*} {B : ℕ}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {Q : Measure G} [IsProbabilityMeasure Q] [Q.IsMulRightInvariant] [Q.IsInvInvariant]
    (b₀ : Fin B) :
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map
      (fun p ↦ (p.2 b₀ • p.1, fun b ↦ if b = b₀ then (p.2 b₀)⁻¹ else p.2 b * (p.2 b₀)⁻¹)) =
      P.prod (Measure.pi fun _ : Fin B ↦ Q) := by
  set piQ := Measure.pi fun _ : Fin B ↦ Q
  let swapG : (Fin B → G) → (Fin B → G) :=
    fun g b ↦ if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹
  let ψ : 𝒳 × (Fin B → G) → 𝒳 × (Fin B → G) := fun p ↦ (p.2 b₀ • p.1, swapG p.2)
  have hswapG_meas : Measurable swapG := measurable_pi_iff.2 fun b ↦ by
    by_cases hb : b = b₀
    · simp only [swapG, hb, ↓reduceIte]
      exact (measurable_pi_apply b₀ : Measurable fun g : Fin B → G ↦ g b₀).inv
    · simp only [swapG, hb, ↓reduceIte]
      exact (measurable_pi_apply b : Measurable fun g : Fin B → G ↦ g b).mul
        (measurable_pi_apply b₀ : Measurable fun g : Fin B → G ↦ g b₀).inv
  have hψ_meas : Measurable ψ :=
    (((measurable_pi_apply b₀).comp measurable_snd).smul measurable_fst).prodMk
      (hswapG_meas.comp measurable_snd)
  have : SMulInvariantMeasure G 𝒳 P := hP.smulInvariantMeasure
  ext s hs
  rw [Measure.map_apply hψ_meas hs, Measure.prod_apply_symm (hs.preimage hψ_meas),
    Measure.prod_apply_symm hs]
  have hmapQ : piQ.map swapG = piQ := map_mcSwap_pi_eq b₀
  conv_rhs => rw [← hmapQ]
  rw [lintegral_map (measurable_measure_prodMk_right hs) hswapG_meas]
  refine lintegral_congr fun g ↦ ?_
  change P ((fun x : 𝒳 ↦ g b₀ • x) ⁻¹' ((fun x : 𝒳 ↦ (x, swapG g)) ⁻¹' s)) = _
  rw [measure_preimage_smul]

end RightInvarianceAndSwap

/-! ### 2. Full Permutation Exchangeability of Orbit Samples -/

section Exchangeability

/-- Pushing `P ⊗ Q^{\otimes B}` forward along `haarOrbitSample` equals pushing
`P ⊗ Q^{\otimes(B + 1)}` forward along `(x, g) ↦ (fun i ↦ g i • x)`, assuming only right
invariance of `Q` and `G`-invariance of `P`. -/
theorem map_haarOrbitSample_eq_map_allSmul {G 𝒳 : Type*} {B : ℕ}
    [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {Q : Measure G} [IsProbabilityMeasure Q] [Q.IsMulRightInvariant] :
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map (fun p ↦ haarOrbitSample p.1 p.2) =
      (P.prod (Measure.pi fun _ : Fin (B + 1) ↦ Q)).map (fun p i ↦ p.2 i • p.1) := by
  symm
  set piB := Measure.pi fun _ : Fin B ↦ Q
  set piB1 := Measure.pi fun _ : Fin (B + 1) ↦ Q
  let e0 : (Fin (B + 1) → G) ≃ᵐ G × (Fin B → G) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B + 1) ↦ G) 0
  have he0_map : (Q.prod piB).map e0.symm = piB1 :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) ↦ Q) 0).symm.map_eq
  have hall_meas : Measurable fun p : 𝒳 × (Fin (B + 1) → G) ↦ (fun i ↦ p.2 i • p.1) :=
    measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp measurable_snd).smul measurable_fst
  ext s hs
  rw [Measure.map_apply hall_meas hs, Measure.prod_apply_symm (hs.preimage hall_meas), ← he0_map]
  let f_g : (Fin (B + 1) → G) → ℝ≥0∞ :=
    fun g ↦ P ((fun x : 𝒳 ↦ (x, g)) ⁻¹'
      ((fun p : 𝒳 × (Fin (B + 1) → G) ↦ fun i ↦ p.2 i • p.1) ⁻¹' s))
  have hmeas_g : Measurable f_g := measurable_measure_prodMk_right (hs.preimage hall_meas)
  change ∫⁻ g : Fin (B + 1) → G, f_g g ∂(Q.prod piB).map e0.symm = _
  rw [lintegral_map hmeas_g e0.symm.measurable,
    lintegral_prod (fun p : G × (Fin B → G) ↦ f_g (e0.symm p))
      (hmeas_g.comp e0.symm.measurable).aemeasurable]
  have hconst : ∀ g₀ : G,
      ∫⁻ g : Fin B → G, f_g (e0.symm (g₀, g)) ∂piB =
        ((P.prod piB).map (fun p ↦ haarOrbitSample p.1 p.2)) s := fun g₀ ↦ by
    let ψ : 𝒳 × (Fin B → G) → 𝒳 × (Fin B → G) :=
      Prod.map (fun x ↦ g₀ • x) (fun g b ↦ g b * g₀⁻¹)
    have hψ_meas : Measurable ψ :=
      (measurable_const_smul g₀).prodMap
        (measurable_pi_iff.2 fun b ↦
          (measurable_pi_apply b : Measurable fun g : Fin B → G ↦ g b).mul_const g₀⁻¹)
    have hψ_map : (P.prod piB).map ψ = P.prod piB := by
      rw [← Measure.map_prod_map P piB (measurable_const_smul g₀)
        (measurable_pi_iff.2 fun b ↦
          (measurable_pi_apply b : Measurable fun g : Fin B → G ↦ g b).mul_const g₀⁻¹),
        hP g₀, map_rightMul_inv_pi_eq g₀]
    have hcomp : (fun p : 𝒳 × (Fin B → G) ↦ fun i ↦ e0.symm (g₀, p.2) i • p.1) =
        (fun p ↦ haarOrbitSample p.1 p.2) ∘ ψ := by
      funext p
      ext i
      have he0_symm : e0.symm (g₀, p.2) = Fin.cons g₀ p.2 := Fin.insertNth_zero' g₀ p.2
      rw [he0_symm]
      induction i using Fin.cases with
      | zero => simp [ψ]
      | succ b => simp [ψ, mul_smul, inv_smul_smul]
    have hm_left : Measurable fun p : 𝒳 × (Fin B → G) ↦ fun i ↦ e0.symm (g₀, p.2) i • p.1 := by
      rw [hcomp]
      exact measurable_haarOrbitSample.comp hψ_meas
    change ∫⁻ g : Fin B → G, P ((fun x : 𝒳 ↦ (x, g)) ⁻¹'
      ((fun p : 𝒳 × (Fin B → G) ↦ fun i ↦ e0.symm (g₀, p.2) i • p.1) ⁻¹' s)) ∂piB = _
    rw [← Measure.prod_apply_symm (hs.preimage hm_left), ← Measure.map_apply hm_left hs,
      hcomp, ← Measure.map_map measurable_haarOrbitSample hψ_meas, hψ_map]
  simp_rw [hconst]
  simp

/-- Full permutation exchangeability of `(X, G₁ • X, ..., G_B • X)`: for every permutation
`σ : Equiv.Perm (Fin (B + 1))`, permuting the coordinates of `haarOrbitSample p.1 p.2`
preserves its law under `P.prod (Measure.pi fun _ : Fin B ↦ Q)`. -/
theorem map_perm_haarOrbitSample_eq {G 𝒳 : Type*} {B : ℕ}
    [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {Q : Measure G} [IsProbabilityMeasure Q] [Q.IsMulRightInvariant]
    (σ : Equiv.Perm (Fin (B + 1))) :
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map (fun p i ↦ haarOrbitSample p.1 p.2 (σ i)) =
      (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map (fun p ↦ haarOrbitSample p.1 p.2) := by
  let permX : (Fin (B + 1) → 𝒳) → (Fin (B + 1) → 𝒳) := fun z i ↦ z (σ i)
  let permG : (Fin (B + 1) → G) → (Fin (B + 1) → G) := fun g i ↦ g (σ i)
  have hpermX_meas : Measurable permX := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  have hpermG_meas : Measurable permG := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  have hall_meas : Measurable fun p : 𝒳 × (Fin (B + 1) → G) ↦ (fun i ↦ p.2 i • p.1) :=
    measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp measurable_snd).smul measurable_fst
  have hmap_permG : (Measure.pi fun _ : Fin (B + 1) ↦ Q).map permG =
      Measure.pi fun _ : Fin (B + 1) ↦ Q :=
    isGroupInvariantLaw_domMulAct_pi Q (DomMulAct.mk σ)
  calc
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map (fun p i ↦ haarOrbitSample p.1 p.2 (σ i))
        = ((P.prod (Measure.pi fun _ : Fin B ↦ Q)).map
            (fun p ↦ haarOrbitSample p.1 p.2)).map permX := by
          rw [Measure.map_map hpermX_meas measurable_haarOrbitSample]; rfl
    _ = ((P.prod (Measure.pi fun _ : Fin (B + 1) ↦ Q)).map
            (fun p i ↦ p.2 i • p.1)).map permX := by
          rw [map_haarOrbitSample_eq_map_allSmul hP]
    _ = (P.prod (Measure.pi fun _ : Fin (B + 1) ↦ Q)).map
            ((fun p : 𝒳 × (Fin (B + 1) → G) ↦ fun i ↦ p.2 i • p.1) ∘ Prod.map id permG) := by
          rw [Measure.map_map hpermX_meas hall_meas]; rfl
    _ = (P.prod (Measure.pi fun _ : Fin (B + 1) ↦ Q)).map (fun p i ↦ p.2 i • p.1) := by
          rw [← Measure.map_map hall_meas (measurable_id.prodMap hpermG_meas),
            ← Measure.map_prod_map P (Measure.pi fun _ : Fin (B + 1) ↦ Q) measurable_id hpermG_meas,
            Measure.map_id, hmap_permG]
    _ = (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map (fun p ↦ haarOrbitSample p.1 p.2) :=
          (map_haarOrbitSample_eq_map_allSmul hP).symm

/-- Specialization of `map_haarOrbitSample_eq_map_allSmul` to `TauCeti.haarProb G` on any compact
topological group. -/
theorem map_haarOrbitSample_haarProb_eq_map_allSmul {G 𝒳 : Type*} {B : ℕ}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P) :
    (P.prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb G)).map
        (fun p ↦ haarOrbitSample p.1 p.2) =
      (P.prod (Measure.pi fun _ : Fin (B + 1) ↦ TauCeti.haarProb G)).map
        (fun p i ↦ p.2 i • p.1) :=
  map_haarOrbitSample_eq_map_allSmul hP

/-- Specialization of `map_perm_haarOrbitSample_eq` to `TauCeti.haarProb G` on any compact
topological group. -/
theorem map_perm_haarOrbitSample_haarProb_eq {G 𝒳 : Type*} {B : ℕ}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    (σ : Equiv.Perm (Fin (B + 1))) :
    (P.prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb G)).map
        (fun p i ↦ haarOrbitSample p.1 p.2 (σ i)) =
      (P.prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb G)).map
        (fun p ↦ haarOrbitSample p.1 p.2) :=
  map_perm_haarOrbitSample_eq hP σ

end Exchangeability

/-! ### 3. Monte Carlo Type-I Error Validity for Right-Invariant and Haar Laws -/

section TypeIError

private lemma monteCarloPValue_eq_haarOrbitSample_rank {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) :
    monteCarloPValue T x g =
      (by classical exact ((Finset.univ.filter fun j : Fin (B + 1) ↦
        T (haarOrbitSample x g 0) ≤ T (haarOrbitSample x g j)).card : ℝ) / ((B + 1 : ℕ) : ℝ)) := by
  classical
  rw [monteCarloPValue_def]
  congr 2
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [haarOrbitSample_zero, haarOrbitSample_succ, le_refl, ↓reduceIte]
  congr 1

/-- Grid Type-I error bound for the $+1$-adjusted Monte Carlo randomization $p$-value under any
right-invariant probability measure `Q` on `G` and `G`-invariant law `P`:
`(P ⊗ Q^{\otimes B})(\widehat{p}_{G, B} ≤ α) ≤ ⌊α (B + 1)⌋ / (B + 1)` (`α ≥ 0`). -/
theorem measureReal_prod_monteCarloPValue_le_div_natFloor_of_isMulRightInvariant
    {G 𝒳 : Type*} {B : ℕ} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {Q : Measure G} [IsProbabilityMeasure Q] [Q.IsMulRightInvariant]
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} ≤
      (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((B + 1 : ℕ) : ℝ) := by
  classical
  set μ : Measure (Fin (B + 1) → 𝒳) :=
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).map (fun p ↦ haarOrbitSample p.1 p.2)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_haarOrbitSample.aemeasurable).2 inferInstance
  let R : Set (Fin (B + 1) → 𝒳) :=
    {z | ((Finset.univ.filter fun j : Fin (B + 1) ↦ T (z 0) ≤ T (z j)).card : ℝ) /
      ((B + 1 : ℕ) : ℝ) ≤ α}
  have hR_meas : MeasurableSet R := measurableSet_le
    (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_card_filter_univ fun j ↦
        measurableSet_le (hT.comp (measurable_pi_apply 0))
          (hT.comp (measurable_pi_apply j)))).div_const _)
    measurable_const
  have hpre : {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} =
      (fun p : 𝒳 × (Fin B → G) ↦ haarOrbitSample p.1 p.2) ⁻¹' R := by
    ext p
    simp [R, monteCarloPValue_eq_haarOrbitSample_rank]
  have hreal_eq :
      (P.prod (Measure.pi fun _ : Fin B ↦ Q)).real
        {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} = μ.real R := by
    rw [hpre, Measure.real, Measure.real, Measure.map_apply measurable_haarOrbitSample hR_meas]
  let Φ : Fin (B + 1) → (Fin (B + 1) → 𝒳) → (Fin (B + 1) → 𝒳) :=
    fun i z j ↦ z (Equiv.swap 0 i j)
  have hΦ_meas : ∀ i, Measurable (Φ i) := fun i ↦
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Equiv.swap 0 i j)
  have hΦ_map : ∀ i, μ.map (Φ i) = μ := fun i ↦ by
    dsimp [μ]
    rw [Measure.map_map (hΦ_meas i) measurable_haarOrbitSample]
    exact map_perm_haarOrbitSample_eq hP (Equiv.swap 0 i)
  have hpt : ∀ z : Fin (B + 1) → 𝒳,
      ((Finset.univ.filter fun i : Fin (B + 1) ↦ Φ i z ∈ R).card : ℝ) ≤
        (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) := fun z ↦ by
    have hmem : ∀ i : Fin (B + 1), Φ i z ∈ R ↔
        ((Finset.univ.filter fun j : Fin (B + 1) ↦ T (z i) ≤ T (z j)).card : ℝ) /
          ((B + 1 : ℕ) : ℝ) ≤ α := fun i ↦ by
      have hsum : (∑ j : Fin (B + 1), if T (z i) ≤ T (z (Equiv.swap 0 i j)) then 1 else 0) =
          ∑ j : Fin (B + 1), if T (z i) ≤ T (z j) then 1 else 0 :=
        Fintype.sum_equiv (Equiv.swap 0 i) _ _ fun _ ↦ rfl
      simp only [R, Set.mem_ofPred_eq, Φ, Equiv.swap_apply_left, Finset.card_filter, hsum]
    simp_rw [hmem]
    have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    simp_rw [div_le_iff₀ hpos]
    exact_mod_cast Nat.le_floor
      (card_self_rank_le (fun i : Fin (B + 1) ↦ T (z i)) (mul_nonneg hα hpos.le))
  rw [hreal_eq]
  simpa [Fintype.card_fin] using measureReal_le_of_orbit_bound hΦ_meas hΦ_map hR_meas hpt

/-- Monte Carlo Type-I error validity at level `α ≥ 0` under any right-invariant probability
measure `Q` on `G` and `G`-invariant law `P`. -/
theorem measureReal_prod_monteCarloPValue_le_of_isMulRightInvariant
    {G 𝒳 : Type*} {B : ℕ} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {Q : Measure G} [IsProbabilityMeasure Q] [Q.IsMulRightInvariant]
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ Q)).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} ≤ α := by
  have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  exact (measureReal_prod_monteCarloPValue_le_div_natFloor_of_isMulRightInvariant
    hP hT hα).trans ((div_le_iff₀ hpos).2 (Nat.floor_le (mul_nonneg hα hpos.le)))

/-- Grid Type-I error bound specialized to normalized Haar probability measure
`TauCeti.haarProb G` on a compact topological group `G`. -/
theorem measureReal_prod_monteCarloPValue_haarProb_le_div_natFloor
    {G 𝒳 : Type*} {B : ℕ} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb G)).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} ≤
      (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((B + 1 : ℕ) : ℝ) :=
  measureReal_prod_monteCarloPValue_le_div_natFloor_of_isMulRightInvariant hP hT hα

/-- Type-I error validity at level `α ≥ 0` specialized to normalized Haar probability measure
`TauCeti.haarProb G` on a compact topological group `G`. -/
theorem measureReal_prod_monteCarloPValue_haarProb_le
    {G 𝒳 : Type*} {B : ℕ} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableSMul₂ G 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb G)).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} ≤ α :=
  measureReal_prod_monteCarloPValue_le_of_isMulRightInvariant hP hT hα

end TypeIError

/-! ### 4. The Orbit-Independence Lemma -/

section OrbitIndependence

variable {G 𝒳 : Type*} [MeasurableSpace G] [MeasurableSpace 𝒳] [SMul G 𝒳] [MeasurableSMul₂ G 𝒳]

/-- **Orbit-Independence Pair Law**: for any `G`-invariant law `P` on `𝒳` and any `SFinite`
measure `Q` on `G` (in particular any probability measure), pushing `Q.prod P` forward along
`(g, x) ↦ (g, g • x)` leaves `Q.prod P` unchanged. -/
theorem map_pair_smul_prod_eq_of_isGroupInvariantLaw
    {P : Measure 𝒳} [SFinite P] (hP : IsGroupInvariantLaw G P) (Q : Measure G) :
    (Q.prod P).map (fun p : G × 𝒳 ↦ (p.1, p.1 • p.2)) = Q.prod P := by
  let φ : G × 𝒳 → G × 𝒳 := fun p ↦ (p.1, p.1 • p.2)
  have hφ : Measurable φ :=
    measurable_fst.prodMk (measurable_smul.comp (measurable_fst.prodMk measurable_snd))
  have : SMulInvariantMeasure G 𝒳 P := hP.smulInvariantMeasure
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hs.preimage hφ), Measure.prod_apply hs]
  refine lintegral_congr fun g ↦ ?_
  change P ((fun x : 𝒳 ↦ g • x) ⁻¹' (Prod.mk g ⁻¹' s)) = P (Prod.mk g ⁻¹' s)
  exact SMulInvariantMeasure.measure_preimage_smul g
    (hs.preimage (measurable_const.prodMk measurable_id))

/-- Marginal orbit invariance: for any `G`-invariant law `P` and any probability measure `Q` on
`G`, the transformed sample `g • x` under `Q.prod P` has law `P`. -/
theorem map_smul_prod_eq_of_isGroupInvariantLaw
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    (Q : Measure G) [IsProbabilityMeasure Q] :
    (Q.prod P).map (fun p : G × 𝒳 ↦ p.1 • p.2) = P := by
  have hφ : Measurable (fun p : G × 𝒳 ↦ (p.1, p.1 • p.2)) :=
    measurable_fst.prodMk (measurable_smul.comp (measurable_fst.prodMk measurable_snd))
  have h := congrArg (Measure.map Prod.snd) (map_pair_smul_prod_eq_of_isGroupInvariantLaw hP Q)
  rw [Measure.map_map measurable_snd hφ, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- **Orbit-Independence Lemma**: for any probability measure `Q` on `G` and any `G`-invariant
probability measure `P` on `𝒳`, the random group element `(g, x) ↦ g` and the transformed
variable `(g, x) ↦ g • x` are independent under `Q.prod P`. -/
theorem indepFun_fst_smul_of_isGroupInvariantLaw
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P)
    (Q : Measure G) [IsProbabilityMeasure Q] :
    IndepFun (Prod.fst : G × 𝒳 → G) (fun p : G × 𝒳 ↦ p.1 • p.2) (Q.prod P) := by
  have hsmul : Measurable (fun p : G × 𝒳 ↦ p.1 • p.2) :=
    measurable_smul.comp (measurable_fst.prodMk measurable_snd)
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    hsmul.aemeasurable).2 ?_
  change (Q.prod P).map (fun p : G × 𝒳 ↦ (p.1, p.1 • p.2)) =
    ((Q.prod P).map Prod.fst).prod ((Q.prod P).map (fun p : G × 𝒳 ↦ p.1 • p.2))
  rw [map_pair_smul_prod_eq_of_isGroupInvariantLaw hP Q, Measure.map_fst_prod, measure_univ,
    one_smul, map_smul_prod_eq_of_isGroupInvariantLaw hP Q]

/-- Pushforward invariance along any measurable functional `Φ : G × 𝒳 → 𝒴`: under `Q.prod P`,
`Φ (g, g • x)` has the same distribution as `Φ (g, x)`. -/
theorem map_comp_smul_prod_eq_of_isGroupInvariantLaw {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : Measure 𝒳} [SFinite P] (hP : IsGroupInvariantLaw G P) (Q : Measure G)
    {Φ : G × 𝒳 → 𝒴} (hΦ : Measurable Φ) :
    (Q.prod P).map (fun p : G × 𝒳 ↦ Φ (p.1, p.1 • p.2)) = (Q.prod P).map Φ := by
  have hφ : Measurable (fun p : G × 𝒳 ↦ (p.1, p.1 • p.2)) :=
    measurable_fst.prodMk (measurable_smul.comp (measurable_fst.prodMk measurable_snd))
  change (Q.prod P).map (Φ ∘ (fun p : G × 𝒳 ↦ (p.1, p.1 • p.2))) = (Q.prod P).map Φ
  rw [← Measure.map_map hΦ hφ, map_pair_smul_prod_eq_of_isGroupInvariantLaw hP Q]

/-- Signal-plus-noise decoupling under additive action: for any fixed signal `s : 𝒳`,
`g • s + g • x` has the same law under `Q.prod P` as `g • s + x`. -/
theorem map_smul_add_smul_prod_eq_of_isGroupInvariantLaw [Add 𝒳] [MeasurableAdd₂ 𝒳]
    {P : Measure 𝒳} [SFinite P] (hP : IsGroupInvariantLaw G P) (Q : Measure G) (s : 𝒳) :
    (Q.prod P).map (fun p : G × 𝒳 ↦ p.1 • s + p.1 • p.2) =
      (Q.prod P).map (fun p : G × 𝒳 ↦ p.1 • s + p.2) :=
  map_comp_smul_prod_eq_of_isGroupInvariantLaw hP Q
    (((measurable_smul_const s).comp measurable_fst).add measurable_snd)

end OrbitIndependence

/-! ### 5. Non-Vacuity and Sharpness Witnesses on Nontrivial Carriers -/

section Witnesses

private lemma intUnits_measurableSMul₂_real : MeasurableSMul₂ ℤˣ ℝ := by
  refine ⟨?_⟩
  suffices Measurable fun p : ℝ × ℤˣ ↦ p.2 • p.1 from this.comp measurable_swap
  exact measurable_from_prod_countable_left fun ε ↦ measurable_const_smul ε

private lemma intUnits_uniformOn_isMulRightInvariant :
    (uniformOn (Set.univ : Set ℤˣ)).IsMulRightInvariant :=
  ⟨fun ε ↦ (Equiv.mulRight ε).map_uniformOn_univ⟩

/-- Positive compact-discrete witness: under `TauCeti.Probability.rademacherMeasure` on `ℝ`
(`Nontrivial ℝ`) and uniform draws on `ℤˣ`, `(X, ε₁ • X, ..., ε_B • X)` is exchangeable under
every permutation `σ : Equiv.Perm (Fin (B + 1))`. -/
theorem map_perm_haarOrbitSample_rademacher {B : ℕ} (σ : Equiv.Perm (Fin (B + 1))) :
    (TauCeti.Probability.rademacherMeasure.prod
        (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set ℤˣ))).map
        (fun p i ↦ haarOrbitSample p.1 p.2 (σ i)) =
      (TauCeti.Probability.rademacherMeasure.prod
        (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set ℤˣ))).map
        (fun p ↦ haarOrbitSample p.1 p.2) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ℤˣ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : (uniformOn (Set.univ : Set ℤˣ)).IsMulRightInvariant :=
    intUnits_uniformOn_isMulRightInvariant
  have : MeasurableMul ℤˣ := ⟨fun _ ↦ .of_discrete, fun _ ↦ .of_discrete⟩
  have : MeasurableSMul₂ ℤˣ ℝ := intUnits_measurableSMul₂_real
  exact map_perm_haarOrbitSample_eq isGroupInvariantLaw_rademacherMeasure σ

/-- Positive compact-discrete witness for Type-I error control (`rademacherMeasure` on `ℝ` and
`uniformOn (Set.univ : Set ℤˣ)`). -/
theorem measureReal_prod_monteCarloPValue_rademacher_le {B : ℕ}
    {T : ℝ → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (TauCeti.Probability.rademacherMeasure.prod
        (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set ℤˣ))).real
        {p : ℝ × (Fin B → ℤˣ) | monteCarloPValue T p.1 p.2 ≤ α} ≤ α := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ℤˣ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : (uniformOn (Set.univ : Set ℤˣ)).IsMulRightInvariant :=
    intUnits_uniformOn_isMulRightInvariant
  have : MeasurableMul ℤˣ := ⟨fun _ ↦ .of_discrete, fun _ ↦ .of_discrete⟩
  have : MeasurableSMul₂ ℤˣ ℝ := intUnits_measurableSMul₂_real
  exact measureReal_prod_monteCarloPValue_le_of_isMulRightInvariant
    isGroupInvariantLaw_rademacherMeasure hT hα

/-- Positive compact-discrete witness for orbit independence (`rademacherMeasure` on `ℝ` and
`uniformOn (Set.univ : Set ℤˣ)`). -/
theorem indepFun_fst_smul_rademacher :
    IndepFun (Prod.fst : ℤˣ × ℝ → ℤˣ) (fun p : ℤˣ × ℝ ↦ p.1 • p.2)
      ((uniformOn (Set.univ : Set ℤˣ)).prod TauCeti.Probability.rademacherMeasure) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ℤˣ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : MeasurableSMul₂ ℤˣ ℝ := intUnits_measurableSMul₂_real
  exact indepFun_fst_smul_of_isGroupInvariantLaw
    isGroupInvariantLaw_rademacherMeasure (uniformOn (Set.univ : Set ℤˣ))

/-- The standard Gaussian measure `stdGaussian ℂ` on the nontrivial carrier `ℂ` is invariant
under the action of `Circle`. -/
theorem isGroupInvariantLaw_circle_stdGaussian :
    IsGroupInvariantLaw Circle (stdGaussian ℂ) := fun u ↦ by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u • z
      invFun := fun z ↦ u⁻¹ • z
      left_inv := fun z ↦ inv_smul_smul u z
      right_inv := fun z ↦ smul_inv_smul u z
      map_add' := fun z w ↦ smul_add u z w
      map_smul' := fun r z ↦ by
        simp only [Circle.smul_def, RingHom.id_apply, smul_eq_mul, Complex.real_smul]
        ring
      norm_map' := fun z ↦ u.norm_smul z }
  change (stdGaussian ℂ).map L = stdGaussian ℂ
  exact stdGaussian_map L

/-- Positive compact-Lie-group witness: under `stdGaussian ℂ` (`Nontrivial ℂ`) and
`TauCeti.haarProb Circle`, `(Z, U₁ • Z, ..., U_B • Z)` is permutation-exchangeable. -/
theorem map_perm_haarOrbitSample_haarProb_circle_stdGaussian {B : ℕ}
    (σ : Equiv.Perm (Fin (B + 1))) :
    ((stdGaussian ℂ).prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb Circle)).map
        (fun p i ↦ haarOrbitSample p.1 p.2 (σ i)) =
      ((stdGaussian ℂ).prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb Circle)).map
        (fun p ↦ haarOrbitSample p.1 p.2) :=
  map_perm_haarOrbitSample_haarProb_eq isGroupInvariantLaw_circle_stdGaussian σ

/-- Positive compact-Lie-group witness for Type-I error control (`stdGaussian ℂ` and
`TauCeti.haarProb Circle`). -/
theorem measureReal_prod_monteCarloPValue_haarProb_circle_stdGaussian_le {B : ℕ}
    {T : ℂ → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    ((stdGaussian ℂ).prod (Measure.pi fun _ : Fin B ↦ TauCeti.haarProb Circle)).real
      {p : ℂ × (Fin B → Circle) | monteCarloPValue T p.1 p.2 ≤ α} ≤ α :=
  measureReal_prod_monteCarloPValue_haarProb_le isGroupInvariantLaw_circle_stdGaussian hT hα

/-- Positive compact-Lie-group witness for orbit independence (`stdGaussian ℂ` and
`TauCeti.haarProb Circle`). -/
theorem indepFun_fst_smul_haarProb_circle_stdGaussian :
    IndepFun (Prod.fst : Circle × ℂ → Circle) (fun p : Circle × ℂ ↦ p.1 • p.2)
      ((TauCeti.haarProb Circle).prod (stdGaussian ℂ)) :=
  indepFun_fst_smul_of_isGroupInvariantLaw
    isGroupInvariantLaw_circle_stdGaussian (TauCeti.haarProb Circle)

private lemma uniformOn_intUnits_singleton (ε : ℤˣ) :
    uniformOn (Set.univ : Set ℤˣ) {ε} = (1 / 2 : ℝ≥0∞) := by
  have hmem : ε ∈ (Finset.univ : Finset ℤˣ) := Finset.mem_univ ε
  have hcard : (Finset.univ : Finset ℤˣ).card = 2 := by decide
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton, ite_eq_left hmem, hcard]
  norm_num

/-- Negative sharpness witness: when `IsGroupInvariantLaw` is dropped (`P = Measure.dirac (1 : ℝ)`
under `G = ℤˣ`), pushing `Q.prod P` along `(g, x) ↦ (g, g • x)` fails to preserve `Q.prod P`. -/
theorem not_map_pair_smul_prod_eq_dirac_one :
    ((uniformOn (Set.univ : Set ℤˣ)).prod (Measure.dirac (1 : ℝ))).map
      (fun p : ℤˣ × ℝ ↦ (p.1, p.1 • p.2)) ≠
      (uniformOn (Set.univ : Set ℤˣ)).prod (Measure.dirac (1 : ℝ)) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ℤˣ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : MeasurableSMul₂ ℤˣ ℝ := intUnits_measurableSMul₂_real
  intro heq
  have heval := congrArg (fun μ : Measure (ℤˣ × ℝ) ↦ μ ({(-1 : ℤˣ)} ×ˢ {(1 : ℝ)})) heq
  have hmeas_set : MeasurableSet ({(-1 : ℤˣ)} ×ˢ {(1 : ℝ)}) :=
    (measurableSet_singleton (-1 : ℤˣ)).prod (measurableSet_singleton (1 : ℝ))
  have hmeas_map : Measurable (fun p : ℤˣ × ℝ ↦ (p.1, p.1 • p.2)) :=
    measurable_fst.prodMk (measurable_smul.comp (measurable_fst.prodMk measurable_snd))
  have hpre : (fun p : ℤˣ × ℝ ↦ (p.1, p.1 • p.2)) ⁻¹' ({(-1 : ℤˣ)} ×ˢ {(1 : ℝ)}) =
      {(-1 : ℤˣ)} ×ˢ {(-1 : ℝ)} := by
    ext ⟨ε, x⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, and_congr_right_iff]
    rintro rfl
    simp [Units.smul_def, neg_eq_iff_eq_neg]
  rw [Measure.map_apply hmeas_map hmeas_set, hpre, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)),
    Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)),
    Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({(-1 : ℝ)} : Set ℝ)),
    mul_zero, mul_one, uniformOn_intUnits_singleton] at heval
  exact (ENNReal.div_pos one_ne_zero (by simp)).ne heval

/-- Negative sharpness witness: `IndepFun Prod.fst (fun p ↦ p.1 • p.2)` fails for
`P = Measure.dirac (1 : ℝ)` under `G = ℤˣ` and `Q = uniformOn (Set.univ : Set ℤˣ)`. -/
theorem not_indepFun_fst_smul_dirac_one :
    ¬ IndepFun (Prod.fst : ℤˣ × ℝ → ℤˣ) (fun p : ℤˣ × ℝ ↦ p.1 • p.2)
      ((uniformOn (Set.univ : Set ℤˣ)).prod (Measure.dirac (1 : ℝ))) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ℤˣ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  intro hind
  have hm := hind.measure_inter_preimage_eq_mul {(-1 : ℤˣ)} {(1 : ℝ)}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hinter : (Prod.fst : ℤˣ × ℝ → ℤˣ) ⁻¹' {(-1 : ℤˣ)} ∩
      (fun p : ℤˣ × ℝ ↦ p.1 • p.2) ⁻¹' {(1 : ℝ)} = {(-1 : ℤˣ)} ×ˢ {(-1 : ℝ)} := by
    ext ⟨ε, x⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      and_congr_right_iff]
    rintro rfl
    simp [Units.smul_def, neg_eq_iff_eq_neg]
  have hf : (Prod.fst : ℤˣ × ℝ → ℤˣ) ⁻¹' {(-1 : ℤˣ)} = {(-1 : ℤˣ)} ×ˢ Set.univ := by
    ext ⟨ε, x⟩; simp
  have hsub : {(1 : ℤˣ)} ×ˢ {(1 : ℝ)} ⊆
      (fun p : ℤˣ × ℝ ↦ p.1 • p.2) ⁻¹' {(1 : ℝ)} := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    simp only [Set.mem_singleton_iff] at hε hx
    simp [hε, hx]
  rw [hinter, hf, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)),
    Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({(-1 : ℝ)} : Set ℝ)),
    mul_zero, measure_univ, mul_one, uniformOn_intUnits_singleton] at hm
  have hle : (1 / 2 : ℝ≥0∞) ≤
      ((uniformOn (Set.univ : Set ℤˣ)).prod (Measure.dirac (1 : ℝ)))
        ((fun p : ℤˣ × ℝ ↦ p.1 • p.2) ⁻¹' {(1 : ℝ)}) := by
    calc (1 / 2 : ℝ≥0∞)
        = uniformOn (Set.univ : Set ℤˣ) {(1 : ℤˣ)} := (uniformOn_intUnits_singleton 1).symm
      _ = ((uniformOn (Set.univ : Set ℤˣ)).prod (Measure.dirac (1 : ℝ)))
            ({(1 : ℤˣ)} ×ˢ {(1 : ℝ)}) := by
          rw [Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)), mul_one]
      _ ≤ _ := measure_mono hsub
  have h0 : (1 / 2 : ℝ≥0∞) *
      ((uniformOn (Set.univ : Set ℤˣ)).prod (Measure.dirac (1 : ℝ)))
        ((fun p : ℤˣ × ℝ ↦ p.1 • p.2) ⁻¹' {(1 : ℝ)}) = 0 := hm.symm
  rcases mul_eq_zero.1 h0 with h12 | hrhs
  · norm_num at h12
  · rw [hrhs] at hle; norm_num at hle

end Witnesses

end ProbabilityTheory
