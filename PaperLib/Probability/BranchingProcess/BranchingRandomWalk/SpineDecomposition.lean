module

public import PaperLib.Probability.BranchingProcess.BranchingRandomWalk.SpineMeasures

import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Lyons' Spine Decomposition and Off-Spine Side-Tree Representation for BRW

Establishes Lyons' spine decomposition theorem, the size-biased prefix marginal identity, the
Gibbs–Boltzmann conditional distribution of the spine word given the generation-$n$ tree, and the
measure-preserving bridge to the spine-plus-side-trees product space for branching random walks on
the Ulam–Harris tree `List ℕ`, building on
`PaperLib.Probability.BranchingProcess.BranchingRandomWalk.SpineMeasures`.

## Main declarations

- `PaperLib.ProbabilityTheory.lyons_spine_decomposition`,
  `PaperLib.ProbabilityTheory.brwSizeBiasedMeasure_map_brwPrefixConfig`,
  `PaperLib.ProbabilityTheory.lintegral_spinePrefix_eq_eq_lintegral_brwMeasure`,
  `PaperLib.ProbabilityTheory.lintegral_spinePrefix_eq_eq_lintegral_brwSizeBiasedMeasure`.
- `PaperLib.ProbabilityTheory.brwSpineBranchAddressAux`,
  `PaperLib.ProbabilityTheory.brwSpineBranchAddress`,
  `PaperLib.ProbabilityTheory.brwSpineBranchToProduct`,
  `PaperLib.ProbabilityTheory.brwSpineBranchConfig`,
  `PaperLib.ProbabilityTheory.measurePreserving_brwSpineBranchToProduct`,
  `PaperLib.ProbabilityTheory.brwShift_brwSpineBranchConfig_offSpine`,
  `PaperLib.ProbabilityTheory.lyons_spine_decomposition_branch`,
  `PaperLib.ProbabilityTheory.brwSpineBranchLaw_map_brwSpineWalk`.
- `PaperLib.ProbabilityTheory.brwSpineStepLaw_map_step_binaryBRWLaw_zero`,
  `PaperLib.ProbabilityTheory.brwSpineStepLaw_binaryBRWLaw_tilted_strict`.

## References

- R. Lyons, "A simple path to Biggins' martingale convergence for branching random walk", in
  *Classical and Modern Branching Processes* (IMA Volumes in Mathematics and its Applications,
  vol. 84), Springer, 1997, pp. 217–221.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology PaperLib.WithBot

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lyons' spine decomposition theorem and conditional spine law -/

section LyonsSpineDecomposition

private lemma inv_pow_succ_ennreal (a : ℝ≥0∞) (n : ℕ) :
    (a ^ (n + 1))⁻¹ = a⁻¹ * (a ^ n)⁻¹ := by
  rw [pow_succ']
  refine ENNReal.mul_inv ?_ ?_
  · by_cases ha : a = 0
    · right; subst ha; cases n <;> simp
    · exact Or.inl ha
  · by_cases ha : a = ⊤
    · right; subst ha; cases n <;> simp
    · exact Or.inl ha

private def brwCons (z : ℕ → WithBot ℝ) (g : ℕ → List ℕ → ℕ → WithBot ℝ) :
    List ℕ → ℕ → WithBot ℝ
  | [] => z
  | i :: u => g i u

private lemma measurable_brwCons :
    Measurable (fun p : (ℕ → WithBot ℝ) × (ℕ → List ℕ → ℕ → WithBot ℝ) ↦ brwCons p.1 p.2) :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: u => (measurable_pi_apply u).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma brwPrefixConfig_succ_brwCons (n : ℕ) (z : ℕ → WithBot ℝ)
    (g : ℕ → List ℕ → ℕ → WithBot ℝ) :
    brwPrefixConfig (n + 1) (brwCons z g) = brwCons z (fun j ↦ brwPrefixConfig n (g j)) := by
  ext v k; cases v with
  | nil => simp [brwCons]
  | cons j u => simp [brwCons]

private lemma brwCons_root_shift (ω : List ℕ → ℕ → WithBot ℝ) :
    brwCons (ω []) (fun j ↦ brwShift [j] ω) = ω := by
  ext v k; cases v <;> simp [brwCons]

private lemma map_brwCons_prod_infinitePi (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ)).map (fun p ↦ brwCons p.1 p.2) =
      brwMeasure μ := by
  have hm : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], fun i : ℕ ↦ brwShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_brwShift [i])
  rw [← brwMeasure_map_root_shift μ, Measure.map_map measurable_brwCons hm,
    show (fun p ↦ brwCons p.1 p.2) ∘ (fun ω : List ℕ → ℕ → WithBot ℝ ↦
      (ω [], fun i : ℕ ↦ brwShift [i] ω)) = id from funext brwCons_root_shift, Measure.map_id]

private lemma measurable_update_prod {α : Type*} [MeasurableSpace α] (i : ℕ) :
    Measurable (fun p : α × (ℕ → α) ↦ Function.update p.2 i p.1) :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using measurable_fst
    · have heq : (fun p : α × (ℕ → α) ↦ Function.update p.2 i p.1 j) = fun p ↦ p.2 j := by
        ext p; simp [hj]
      rw [heq]
      change Measurable ((fun f : ℕ → α ↦ f j) ∘ Prod.snd)
      exact (measurable_pi_apply j).comp measurable_snd

private lemma map_update_prod_infinitePi {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] (i : ℕ) :
    (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ρ)).map
        (fun p : α × (ℕ → α) ↦ Function.update p.2 i p.1) =
      Measure.infinitePi fun _ : ℕ ↦ ρ := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  let Si : Set α := if i ∈ s then t i else univ
  have hpre : (fun p : α × (ℕ → α) ↦ Function.update p.2 i p.1) ⁻¹' Set.pi (s : Set ℕ) t =
      Si ×ˢ Set.pi (s.erase i : Set ℕ) t := by
    ext ⟨x, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_erase, Si]
    constructor
    · intro h
      refine ⟨by split_ifs with hi; exacts [by simpa using h i hi, trivial], fun j hj ↦ ?_⟩
      simpa [hj.1] using h j hj.2
    · rintro ⟨hx, hg⟩ j hj
      by_cases hji : j = i
      · subst hji; simpa [hj] using hx
      · simpa [hji] using hg j ⟨hji, hj⟩
  rw [Measure.map_apply (measurable_update_prod i)
      (MeasurableSet.pi s.countable_toSet fun j _ ↦ ht j),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ ↦ ht j]
  by_cases hi : i ∈ s
  · simpa [Si, hi] using Finset.mul_prod_erase s (fun j ↦ ρ (t j)) hi
  · simp [Si, hi]

private def natCons {α : Type*} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | k + 1 => s k

private lemma measurable_natCons {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × (ℕ → α) ↦ natCons p.1 p.2) :=
  measurable_pi_iff.mpr fun
    | 0 => measurable_fst
    | k + 1 => (measurable_pi_apply k).comp measurable_snd

private lemma map_natCons_prod_infinitePi {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ρ)).map (fun p : α × (ℕ → α) ↦ natCons p.1 p.2) =
      Measure.infinitePi fun _ : ℕ ↦ ρ := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  let s' : Finset ℕ := (s.erase 0).image Nat.pred
  have hs' : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k ↦ by
    simp only [s', Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun h ↦ ⟨k + 1, ⟨Nat.succ_ne_zero k, h⟩, rfl⟩⟩
    rintro ⟨m, ⟨hm0, hms⟩, rfl⟩
    have hmp : m.pred + 1 = m := by simp [Nat.pred_eq_sub_one]; omega
    rwa [hmp]
  let S₀ : Set α := if 0 ∈ s then t 0 else univ
  have hpre : (fun p : α × (ℕ → α) ↦ natCons p.1 p.2) ⁻¹' Set.pi (s : Set ℕ) t =
      S₀ ×ˢ Set.pi (s' : Set ℕ) (fun k ↦ t (k + 1)) := by
    ext ⟨x, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, hs', S₀]
    constructor
    · intro h
      exact ⟨by split_ifs with h0; exacts [h 0 h0, trivial], fun k hk ↦ h (k + 1) hk⟩
    · rintro ⟨hx, hg⟩ k hk
      cases k with
      | zero => simpa [hk, natCons] using hx
      | succ m => exact hg m hk
  rw [Measure.map_apply measurable_natCons (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht (k + 1)]
  have hprod : ∏ k ∈ s', ρ (t (k + 1)) = ∏ k ∈ s.erase 0, ρ (t k) := by
    have hinj : Set.InjOn (· + 1) (s' : Set ℕ) := fun _ _ _ _ h ↦ Nat.succ.inj h
    have himg : s'.image (· + 1) = s.erase 0 := by
      ext k; simp only [Finset.mem_image, Finset.mem_erase]
      refine ⟨?_, fun ⟨hk0, hks⟩ ↦
        ⟨k - 1, (hs' (k - 1)).mpr (by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]), by omega⟩⟩
      rintro ⟨m, hm, rfl⟩; exact ⟨Nat.succ_ne_zero m, (hs' m).mp hm⟩
    rw [← himg, Finset.prod_image hinj]
  rw [hprod]
  by_cases h0 : 0 ∈ s
  · simpa [S₀, h0] using Finset.mul_prod_erase s (fun k ↦ ρ (t k)) h0
  · simp [S₀, h0]

private lemma brwSpineSplicedConfig_natCons_brwCons (z₀ z : ℕ → WithBot ℝ) (i : ℕ)
    (s : ℕ → ((ℕ → WithBot ℝ) × ℕ)) (g : ℕ → List ℕ → ℕ → WithBot ℝ)
    (η : List ℕ → ℕ → WithBot ℝ) :
    brwSpineSplicedConfig (natCons (z, i) s, brwCons z₀ (Function.update g i η)) =
      brwCons z (Function.update g i (brwSpineSplicedConfig (s, η))) := by
  ext v k
  cases v with
  | nil => simp [brwSpineSplicedConfig_apply, natCons, brwCons]
  | cons j u =>
    have hpref : brwSpinePrefix (fun m ↦ (natCons (z, i) s m).2) (u.length + 1) =
        i :: brwSpinePrefix (fun m ↦ (s m).2) u.length := by
      rw [brwSpinePrefix_succ_cons]; rfl
    simp only [brwSpineSplicedConfig_apply, List.length_cons, hpref, List.cons.injEq, brwCons]
    by_cases hji : j = i
    · subst hji
      simp only [true_and, Function.update_self, brwSpineSplicedConfig_apply, natCons]
    · simp [hji]

/-- **Lyons' spine decomposition theorem**: for every horizon $n \in \mathbb{N}$, under
$0 < \widehat{\Lambda}_\mu(\theta) < \infty$, the size-biased generation-$n$ sum weighted by any
measurable functional $F$ of the generation-$n$ prefix truncation and particle word equals the
expectation along the canonical spine under `PaperLib.ProbabilityTheory.brwSpineProductLaw`. -/
theorem lyons_spine_decomposition (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) (n : ℕ)
    {F : (List ℕ → ℕ → WithBot ℝ) → (Fin n → ℕ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, ∑' u : Fin n → ℕ,
        WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) * F (brwPrefixConfig n ω) u
        ∂(brwMeasure μ) =
      ∫⁻ q, F (brwPrefixConfig n (brwSpineSplicedConfig q)) (fun i : Fin n ↦ (q.1 i).2)
        ∂(brwSpineProductLaw μ θ) := by
  have hprob_step : IsProbabilityMeasure (brwSpineStepLaw μ θ) :=
    isProbabilityMeasure_brwSpineStepLaw h0 htop
  have hprob_prod : IsProbabilityMeasure (brwSpineProductLaw μ θ) :=
    isProbabilityMeasure_brwSpineProductLaw h0 htop
  induction n with
  | zero =>
    have htsum : ∀ ω : List ℕ → ℕ → WithBot ℝ,
        (∑' u : Fin 0 → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ 0)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) * F (brwPrefixConfig 0 ω) u) =
          F (fun _ _ ↦ ⊥) Fin.elim0 := fun ω ↦ by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ)]
      · simp [List.ofFn_zero, ← WithBot.coe_zero]
      · intro u hu; exact (hu (Subsingleton.elim u Fin.elim0)).elim
    have hrhs : ∀ q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ),
        F (brwPrefixConfig 0 (brwSpineSplicedConfig q)) (fun i : Fin 0 ↦ (q.1 i).2) =
          F (fun _ _ ↦ ⊥) Fin.elim0 := fun q ↦ by
      rw [brwPrefixConfig_zero, Subsingleton.elim (fun i : Fin 0 ↦ (q.1 i).2) Fin.elim0]
    simp_rw [htsum, hrhs]
    simp
  | succ n ih =>
    let L := brwLaplace μ θ
    let ν := brwSpineStepLaw μ θ
    let νInf := Measure.infinitePi fun _ : ℕ ↦ ν
    let P := brwMeasure μ
    let PInf := Measure.infinitePi fun _ : ℕ ↦ P
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun u ↦ Fin.cons_self_tail u }
    let w₀ : (ℕ → WithBot ℝ) → ℕ → ℝ≥0∞ := fun z i ↦
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z i)
    let H : ℕ → (ℕ → WithBot ℝ) × (ℕ → List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞ := fun i p ↦
      ∑' v : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun y ↦ (L ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * y)))
        (brwPos (p.2 i) (List.ofFn v)) *
        F (brwPrefixConfig (n + 1) (brwCons p.1 p.2)) (Fin.cons i v)
    have hH_meas : ∀ i : ℕ, Measurable (H i) := fun i ↦ Measurable.tsum fun v ↦
      ((WithBot.measurable_recBotCoe (Measurable.const_mul
        ((measurable_const_mul θ).exp.ennreal_ofReal) _)).comp
        ((measurable_brwPos (List.ofFn v)).comp
          ((measurable_pi_apply i).comp measurable_snd))).mul
        (hF.comp (((measurable_brwPrefixConfig (n + 1)).comp measurable_brwCons).prodMk
          measurable_const))
    have hw₀_meas : ∀ i : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦ w₀ z i) := fun i ↦
      (WithBot.measurable_recBotCoe ((measurable_const_mul θ).exp.ennreal_ofReal)).comp
        (measurable_pi_apply i)
    have hsplit : ∀ ω : List ℕ → ℕ → WithBot ℝ,
        (∑' u : Fin (n + 1) → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ (L ^ (n + 1))⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) * F (brwPrefixConfig (n + 1) ω) u) =
          ∑' i : ℕ, L⁻¹ * w₀ (ω []) i * H i (ω [], fun j ↦ brwShift [j] ω) := fun ω ↦ by
      rw [← e.tsum_eq, tsum_prod']
      refine tsum_congr fun i ↦ ?_
      simp only [H, brwCons_root_shift]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun v ↦ ?_
      have hlist : List.ofFn (e (i, v)) = i :: List.ofFn v := by
        change List.ofFn (Fin.cons i v) = i :: List.ofFn v
        rw [List.ofFn_succ]; rfl
      rw [hlist, brwPos_cons]
      cases h0' : ω [] i using WithBot.recBotCoe with
      | bot => simp [w₀, h0']
      | coe x₀ =>
        cases h1' : brwPos (brwShift [i] ω) (List.ofFn v) using WithBot.recBotCoe with
        | bot => simp [w₀, h0']
        | coe y =>
          simp only [w₀, h0', ← WithBot.coe_add, WithBot.recBotCoe_coe, inv_pow_succ_ennreal,
            mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          change _ * F (brwPrefixConfig (n + 1) ω) (Fin.cons i v) = _
          ring
    have hm_pair : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
        (ω [], fun j : ℕ ↦ brwShift [j] ω)) :=
      (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_brwShift [j])
    have hm_term : ∀ i : ℕ, Measurable (fun p : (ℕ → WithBot ℝ) × (ℕ → List ℕ → ℕ → WithBot ℝ) ↦
        L⁻¹ * w₀ p.1 i * H i p) := fun i ↦
      (Measurable.const_mul ((hw₀_meas i).comp measurable_fst) _).mul (hH_meas i)
    have hm_term_ω : ∀ i : ℕ, Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
        L⁻¹ * w₀ (ω []) i * H i (ω [], fun j ↦ brwShift [j] ω)) := fun i ↦
      (hm_term i).comp hm_pair
    rw [lintegral_congr hsplit, lintegral_tsum fun i ↦ (hm_term_ω i).aemeasurable]
    let K : ((ℕ → WithBot ℝ) × ℕ) × ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) →
        ℝ≥0∞ := fun r ↦
      F (brwPrefixConfig (n + 1) (brwSpineSplicedConfig (natCons r.1 r.2.1, r.2.2)))
        (fun k : Fin (n + 1) ↦ (natCons r.1 r.2.1 k).2)
    have hm_spliced_natCons : Measurable (fun r : ((ℕ → WithBot ℝ) × ℕ) ×
        ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) ↦
        brwPrefixConfig (n + 1) (brwSpineSplicedConfig (natCons r.1 r.2.1, r.2.2))) :=
      (measurable_brwPrefixConfig (n + 1)).comp (measurable_brwSpineSplicedConfig.comp
        ((measurable_natCons.comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)))
    have hm_word_natCons : Measurable (fun r : ((ℕ → WithBot ℝ) × ℕ) ×
        ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) ↦
        (fun k : Fin (n + 1) ↦ (natCons r.1 r.2.1 k).2)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_snd.comp ((measurable_pi_apply k.val).comp
        (measurable_natCons.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    have hK_meas : Measurable K := hF.comp (hm_spliced_natCons.prodMk hm_word_natCons)
    let M : (ℕ → WithBot ℝ) × ℕ → ℝ≥0∞ := fun p ↦ ∫⁻ q, K (p, q) ∂(νInf.prod P)
    have hM_meas : Measurable M := hK_meas.lintegral_prod_right'
    have hinner : ∀ (i : ℕ) (z : ℕ → WithBot ℝ), ∫⁻ g, H i (z, g) ∂PInf = M (z, i) := fun i z ↦ by
      have hm_Hz : Measurable (fun g : ℕ → List ℕ → ℕ → WithBot ℝ ↦ H i (z, g)) :=
        (hH_meas i).comp (measurable_const.prodMk measurable_id)
      have hm_Hz_upd : Measurable (fun a : (List ℕ → ℕ → WithBot ℝ) ×
          (ℕ → List ℕ → ℕ → WithBot ℝ) ↦ H i (z, Function.update a.2 i a.1)) :=
        hm_Hz.comp (measurable_update_prod i)
      dsimp only [PInf]
      rw [← map_update_prod_infinitePi P i, lintegral_map hm_Hz (measurable_update_prod i),
        lintegral_prod_symm _ hm_Hz_upd.aemeasurable]
      have hsub : ∀ g : ℕ → List ℕ → ℕ → WithBot ℝ,
          ∫⁻ ω', H i (z, Function.update g i ω') ∂P =
            ∫⁻ q, F (brwPrefixConfig (n + 1)
                (brwCons z (Function.update g i (brwSpineSplicedConfig q))))
              (Fin.cons i (fun k : Fin n ↦ (q.1 k).2)) ∂(νInf.prod P) := fun g ↦ by
        let F' : (List ℕ → ℕ → WithBot ℝ) → (Fin n → ℕ) → ℝ≥0∞ := fun τ v ↦
          F (brwCons z (Function.update (fun j ↦ brwPrefixConfig n (g j)) i τ)) (Fin.cons i v)
        have hF'_meas : Measurable (Function.uncurry F') := by
          have hm1 : Measurable (fun τ : List ℕ → ℕ → WithBot ℝ ↦
              brwCons z (Function.update (fun j ↦ brwPrefixConfig n (g j)) i τ)) :=
            measurable_brwCons.comp (measurable_const.prodMk
              ((measurable_update_prod i).comp (measurable_id.prodMk measurable_const)))
          have hm2 : Measurable (fun v : Fin n → ℕ ↦ Fin.cons (α := fun _ ↦ ℕ) i v) :=
            measurable_of_countable _
          exact hF.comp ((hm1.comp measurable_fst).prodMk (hm2.comp measurable_snd))
        have hHeq : ∀ ω' : List ℕ → ℕ → WithBot ℝ, H i (z, Function.update g i ω') =
            ∑' v : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
              (fun y ↦ (L ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * y)))
              (brwPos ω' (List.ofFn v)) * F' (brwPrefixConfig n ω') v := fun ω' ↦ by
          refine tsum_congr fun v ↦ ?_
          simp only [Function.update_self, brwPrefixConfig_succ_brwCons, F']
          have hupd : (fun j ↦ brwPrefixConfig n (Function.update g i ω' j)) =
              Function.update (fun j ↦ brwPrefixConfig n (g j)) i (brwPrefixConfig n ω') := by
            ext j u k; by_cases hji : j = i <;> simp [hji]
          rw [hupd]
        simp_rw [hHeq]
        dsimp only [P, νInf, ν, L]
        rw [ih hF'_meas, ← brwSpineProductLaw_def]
        refine lintegral_congr fun q ↦ ?_
        simp only [F', brwPrefixConfig_succ_brwCons]
        have hupd : (fun j ↦ brwPrefixConfig n (Function.update g i (brwSpineSplicedConfig q) j)) =
            Function.update (fun j ↦ brwPrefixConfig n (g j)) i
              (brwPrefixConfig n (brwSpineSplicedConfig q)) := by
          ext j u k; by_cases hji : j = i <;> simp [hji]
        rw [hupd]
      simp_rw [hsub]
      have hword : ∀ s : ℕ → ((ℕ → WithBot ℝ) × ℕ),
          (Fin.cons (α := fun _ ↦ ℕ) i fun k : Fin n ↦ (s k).2) =
            fun k : Fin (n + 1) ↦ (natCons (z, i) s k).2 := fun s ↦ by
        ext k; induction k using Fin.cases <;> rfl
      have hconst_z0 : ∀ z₀ : ℕ → WithBot ℝ,
          ∫⁻ g, (∫⁻ q, F (brwPrefixConfig (n + 1)
              (brwCons z (Function.update g i (brwSpineSplicedConfig q))))
            (Fin.cons i (fun k : Fin n ↦ (q.1 k).2)) ∂(νInf.prod P)) ∂PInf =
          ∫⁻ g, (∫⁻ q, K ((z, i), (q.1, brwCons z₀ (Function.update g i q.2)))
            ∂(νInf.prod P)) ∂PInf := fun z₀ ↦
        lintegral_congr fun g ↦ lintegral_congr fun ⟨s, η⟩ ↦ by
          simp only [K, brwSpineSplicedConfig_natCons_brwCons, hword]
      have houter : ∫⁻ g, (∫⁻ q, F (brwPrefixConfig (n + 1)
            (brwCons z (Function.update g i (brwSpineSplicedConfig q))))
          (Fin.cons i (fun k : Fin n ↦ (q.1 k).2)) ∂(νInf.prod P)) ∂PInf =
          ∫⁻ z₀, (∫⁻ g, (∫⁻ q, K ((z, i), (q.1, brwCons z₀ (Function.update g i q.2)))
            ∂(νInf.prod P)) ∂PInf) ∂μ := by
        simp_rw [← hconst_z0]; simp
      dsimp only [PInf] at houter ⊢
      rw [houter]
      have hm_Kz : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦
          K ((z, i), q)) := hK_meas.comp (measurable_const.prodMk measurable_id)
      have hm_all : Measurable (fun r : (ℕ → WithBot ℝ) × ((ℕ → List ℕ → ℕ → WithBot ℝ) ×
          ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ))) ↦
          K ((z, i), (r.2.2.1, brwCons r.1 (Function.update r.2.1 i r.2.2.2)))) :=
        hm_Kz.comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_brwCons.comp (measurable_fst.prodMk ((measurable_update_prod i).comp
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
              (measurable_fst.comp measurable_snd))))))
      have hswap1 : ∀ z₀ : ℕ → WithBot ℝ,
          ∫⁻ g, (∫⁻ q, K ((z, i), (q.1, brwCons z₀ (Function.update g i q.2)))
            ∂(νInf.prod P)) ∂PInf =
          ∫⁻ s, (∫⁻ g', K ((z, i), (s, brwCons z₀ g')) ∂PInf) ∂νInf := fun z₀ ↦ by
        have hm1 : Measurable (fun p : (ℕ → List ℕ → ℕ → WithBot ℝ) ×
            ((ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ)) ↦
            K ((z, i), (p.2.1, brwCons z₀ (Function.update p.1 i p.2.2)))) :=
          hm_all.comp (measurable_const.prodMk measurable_id)
        have hstep1 : ∀ g : ℕ → List ℕ → ℕ → WithBot ℝ,
            ∫⁻ q, K ((z, i), (q.1, brwCons z₀ (Function.update g i q.2))) ∂(νInf.prod P) =
              ∫⁻ s, (∫⁻ η, K ((z, i), (s, brwCons z₀ (Function.update g i η))) ∂P) ∂νInf :=
          fun g ↦ by
            have hm1g : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) ×
                (List ℕ → ℕ → WithBot ℝ) ↦
                K ((z, i), (q.1, brwCons z₀ (Function.update g i q.2)))) :=
              hm1.comp (measurable_const.prodMk measurable_id)
            exact lintegral_prod _ hm1g.aemeasurable
        simp_rw [hstep1]
        have hm2 : Measurable (fun p : (ℕ → List ℕ → ℕ → WithBot ℝ) ×
            (ℕ → ((ℕ → WithBot ℝ) × ℕ)) ↦
            ∫⁻ η, K ((z, i), (p.2, brwCons z₀ (Function.update p.1 i η))) ∂P) := by
          have hm3 : Measurable (fun p : ((ℕ → List ℕ → ℕ → WithBot ℝ) ×
              (ℕ → ((ℕ → WithBot ℝ) × ℕ))) × (List ℕ → ℕ → WithBot ℝ) ↦
              K ((z, i), (p.1.2, brwCons z₀ (Function.update p.1.1 i p.2)))) :=
            hm_Kz.comp ((measurable_snd.comp measurable_fst).prodMk
              (measurable_brwCons.comp (measurable_const.prodMk ((measurable_update_prod i).comp
                (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))))
          exact hm3.lintegral_prod_right'
        rw [← lintegral_prod _ hm2.aemeasurable, lintegral_prod_symm _ hm2.aemeasurable]
        refine lintegral_congr fun s ↦ ?_
        have hm4 : Measurable (fun g' : ℕ → List ℕ → ℕ → WithBot ℝ ↦
            K ((z, i), (s, brwCons z₀ g'))) :=
          hm_Kz.comp (measurable_const.prodMk (measurable_brwCons.comp
            (measurable_const.prodMk measurable_id)))
        have hm4_upd : Measurable (fun a : (List ℕ → ℕ → WithBot ℝ) ×
            (ℕ → List ℕ → ℕ → WithBot ℝ) ↦
            K ((z, i), (s, brwCons z₀ (Function.update a.2 i a.1)))) :=
          hm4.comp (measurable_update_prod i)
        dsimp only [PInf]
        conv_rhs =>
          rw [← map_update_prod_infinitePi P i, lintegral_map hm4 (measurable_update_prod i),
            lintegral_prod_symm _ hm4_upd.aemeasurable]
      dsimp only [PInf] at hswap1
      simp_rw [hswap1]
      have hm_z0s : Measurable (fun p : (ℕ → WithBot ℝ) × (ℕ → ((ℕ → WithBot ℝ) × ℕ)) ↦
          ∫⁻ g', K ((z, i), (p.2, brwCons p.1 g')) ∂PInf) := by
        have hm3 : Measurable (fun p : ((ℕ → WithBot ℝ) × (ℕ → ((ℕ → WithBot ℝ) × ℕ))) ×
            (ℕ → List ℕ → ℕ → WithBot ℝ) ↦ K ((z, i), (p.1.2, brwCons p.1.1 p.2))) :=
          hm_Kz.comp ((measurable_snd.comp measurable_fst).prodMk
            (measurable_brwCons.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        exact hm3.lintegral_prod_right'
      rw [← lintegral_prod _ hm_z0s.aemeasurable, lintegral_prod_symm _ hm_z0s.aemeasurable]
      have hcollapse : ∀ s : ℕ → ((ℕ → WithBot ℝ) × ℕ),
          ∫⁻ z₀, (∫⁻ g', K ((z, i), (s, brwCons z₀ g')) ∂PInf) ∂μ =
            ∫⁻ η, K ((z, i), (s, η)) ∂P := fun s ↦ by
        have hm4 : Measurable (fun η : List ℕ → ℕ → WithBot ℝ ↦ K ((z, i), (s, η))) :=
          hm_Kz.comp (measurable_const.prodMk measurable_id)
        have hm4_cons : Measurable (fun a : (ℕ → WithBot ℝ) ×
            (ℕ → List ℕ → ℕ → WithBot ℝ) ↦ K ((z, i), (s, brwCons a.1 a.2))) :=
          hm4.comp measurable_brwCons
        dsimp only [P, PInf]
        conv_rhs =>
          rw [← map_brwCons_prod_infinitePi μ, lintegral_map hm4 measurable_brwCons,
            lintegral_prod _ hm4_cons.aemeasurable]
      simp_rw [hcollapse]
      exact (lintegral_prod _ hm_Kz.aemeasurable).symm
    have hterm_eval : ∀ i : ℕ,
        ∫⁻ ω, L⁻¹ * w₀ (ω []) i * H i (ω [], fun j ↦ brwShift [j] ω) ∂(brwMeasure μ) =
          L⁻¹ * ∫⁻ z, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
            (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * M (z, i)) (z i) ∂μ := fun i ↦ by
      rw [← lintegral_map (hm_term i) hm_pair, brwMeasure_map_root_shift μ,
        lintegral_prod _ (hm_term i).aemeasurable]
      have hpull : ∀ z : ℕ → WithBot ℝ,
          ∫⁻ g, L⁻¹ * w₀ z i * H i (z, g) ∂(Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ) =
            L⁻¹ * WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
              (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * M (z, i)) (z i) := fun z ↦ by
        have hm_Hz : Measurable (fun g : ℕ → List ℕ → ℕ → WithBot ℝ ↦ H i (z, g)) :=
          (hH_meas i).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hm_Hz]
        have hin : ∫⁻ g, H i (z, g) ∂(Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ) = M (z, i) :=
          hinner i z
        rw [hin, mul_assoc]
        congr 1; dsimp only [w₀]; cases z i using WithBot.recBotCoe <;> simp
      simp_rw [hpull]
      have hm_z : Measurable (fun z : ℕ → WithBot ℝ ↦
          WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
            (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * M (z, i)) (z i)) := by
        have heq : (fun z : ℕ → WithBot ℝ ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
              (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * M (z, i)) (z i)) =
            fun z ↦ w₀ z i * M (z, i) := by
          ext z; dsimp only [w₀]; cases z i using WithBot.recBotCoe <;> simp
        rw [heq]; exact (hw₀_meas i).mul (hM_meas.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_const_mul _ hm_z]
    simp_rw [hterm_eval]
    have hm_z' : ∀ i : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦
        WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * M (z, i)) (z i)) := fun i ↦ by
      have heq : (fun z : ℕ → WithBot ℝ ↦ WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
            (fun x ↦ ENNReal.ofReal (Real.exp (θ * x)) * M (z, i)) (z i)) =
          fun z ↦ w₀ z i * M (z, i) := by
        ext z; dsimp only [w₀]; cases z i using WithBot.recBotCoe <;> simp
      rw [heq]; exact (hw₀_meas i).mul (hM_meas.comp (measurable_id.prodMk measurable_const))
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun i ↦ (hm_z' i).aemeasurable,
      ← lintegral_brwSpineStepLaw μ θ hM_meas]
    have hK_split : ∀ p : (ℕ → WithBot ℝ) × ℕ,
        M p = ∫⁻ s, (∫⁻ η, K (p, (s, η)) ∂P) ∂νInf := fun p ↦ by
      have hm_Kp : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) ×
          (List ℕ → ℕ → WithBot ℝ) ↦ K (p, q)) :=
        hK_meas.comp (measurable_const.prodMk measurable_id)
      exact lintegral_prod _ hm_Kp.aemeasurable
    simp_rw [hK_split]
    have hm_ps : Measurable (fun r : ((ℕ → WithBot ℝ) × ℕ) × (ℕ → ((ℕ → WithBot ℝ) × ℕ)) ↦
        ∫⁻ η, K (r.1, (r.2, η)) ∂P) := by
      have hm3 : Measurable (fun r : (((ℕ → WithBot ℝ) × ℕ) × (ℕ → ((ℕ → WithBot ℝ) × ℕ))) ×
          (List ℕ → ℕ → WithBot ℝ) ↦ K (r.1.1, (r.1.2, r.2))) :=
        hK_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hm3.lintegral_prod_right'
    rw [← lintegral_prod _ hm_ps.aemeasurable]
    have hm_rhs : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦
        F (brwPrefixConfig (n + 1) (brwSpineSplicedConfig q)) (fun i : Fin (n + 1) ↦ (q.1 i).2)) :=
      hF.comp (((measurable_brwPrefixConfig (n + 1)).comp measurable_brwSpineSplicedConfig).prodMk
        (measurable_pi_iff.mpr fun i ↦
          measurable_snd.comp ((measurable_pi_apply i.val).comp measurable_fst)))
    have hm_s_int : Measurable (fun s : ℕ → ((ℕ → WithBot ℝ) × ℕ) ↦
        ∫⁻ η, F (brwPrefixConfig (n + 1) (brwSpineSplicedConfig (s, η)))
          (fun i : Fin (n + 1) ↦ (s i).2) ∂P) := hm_rhs.lintegral_prod_right'
    rw [brwSpineProductLaw_def, lintegral_prod _ hm_rhs.aemeasurable]
    conv_rhs =>
      rw [← map_natCons_prod_infinitePi (brwSpineStepLaw μ θ),
        lintegral_map hm_s_int measurable_natCons]

/-- Under $0 < \widehat{\Lambda}_\mu(\theta) < \infty$, the generation-$n$ prefix truncation has the
same distribution under `brwSizeBiasedMeasure μ θ n` and under the spliced spine configuration
`brwSpineSplicedConfig` with law `brwSpineProductLaw μ θ`. -/
theorem brwSizeBiasedMeasure_map_brwPrefixConfig (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    (n : ℕ) :
    (brwSizeBiasedMeasure μ θ n).map (brwPrefixConfig n) =
      (brwSpineProductLaw μ θ).map (fun q ↦ brwPrefixConfig n (brwSpineSplicedConfig q)) := by
  refine Measure.ext fun A hA ↦ ?_
  let oneCfg : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞ := 1
  have hF : Measurable (Function.uncurry
      (fun (τ : List ℕ → ℕ → WithBot ℝ) (_ : Fin n → ℕ) ↦ A.indicator oneCfg τ)) :=
    (measurable_one.indicator hA).comp measurable_fst
  have hlyons := lyons_spine_decomposition μ h0 htop n hF
  have hlhs : ∫⁻ ω, ∑' u : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
        (brwPos ω (List.ofFn u)) * A.indicator oneCfg (brwPrefixConfig n ω) ∂(brwMeasure μ) =
      (brwSizeBiasedMeasure μ θ n).map (brwPrefixConfig n) A := by
    rw [Measure.map_apply (measurable_brwPrefixConfig n) hA,
      ← lintegral_indicator_one (measurable_brwPrefixConfig n hA),
      lintegral_brwSizeBiasedMeasure _ _ _
        (measurable_one.indicator (measurable_brwPrefixConfig n hA))]
    refine lintegral_congr fun ω ↦ ?_
    have hind : (brwPrefixConfig n ⁻¹' A).indicator oneCfg ω =
        A.indicator oneCfg (brwPrefixConfig n ω) := by
      by_cases h : brwPrefixConfig n ω ∈ A <;> simp [oneCfg, h]
    rw [hind, ENNReal.tsum_mul_right, brwAdditiveMartingale_def, lintegral_brwCountMeasure,
      ← ENNReal.tsum_mul_left]
    congr 1; refine tsum_congr fun u ↦ ?_
    cases brwPos ω (List.ofFn u) using WithBot.recBotCoe <;> simp
  have hm_comp : Measurable
      (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦
        brwPrefixConfig n (brwSpineSplicedConfig q)) :=
    (measurable_brwPrefixConfig n).comp measurable_brwSpineSplicedConfig
  have hrhs : ∫⁻ q, A.indicator oneCfg (brwPrefixConfig n (brwSpineSplicedConfig q))
        ∂(brwSpineProductLaw μ θ) =
      (brwSpineProductLaw μ θ).map (fun q ↦ brwPrefixConfig n (brwSpineSplicedConfig q)) A := by
    rw [Measure.map_apply hm_comp hA, ← lintegral_indicator_one (hm_comp hA)]
    refine lintegral_congr fun q ↦ ?_
    by_cases h : brwPrefixConfig n (brwSpineSplicedConfig q) ∈ A <;> simp [oneCfg, h]
  exact hlhs.symm.trans (hlyons.trans hrhs)

/-- Fixed-word spine identity: for any $u : \mathrm{Fin}\;n \to \mathbb{N}$ and measurable
functional $G$ of the generation-$n$ prefix truncation, integrating $G$ on the event that the
spine follows $u$ equals the exponentially tilted `brwMeasure` integral along $u$. -/
theorem lintegral_spinePrefix_eq_eq_lintegral_brwMeasure (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    (n : ℕ) (u : Fin n → ℕ) {G : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, (if (fun i : Fin n ↦ (q.1 i).2) = u then
          G (brwPrefixConfig n (brwSpineSplicedConfig q)) else 0)
        ∂(brwSpineProductLaw μ θ) =
      ∫⁻ ω, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) * G (brwPrefixConfig n ω)
        ∂(brwMeasure μ) := by
  let F : (List ℕ → ℕ → WithBot ℝ) → (Fin n → ℕ) → ℝ≥0∞ := fun τ v ↦ if v = u then G τ else 0
  have hF : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : (List ℕ → ℕ → WithBot ℝ) × (Fin n → ℕ) | p.2 = u} :=
      measurable_snd (measurableSet_singleton u)
    exact Measurable.ite hset (hG.comp measurable_fst) measurable_const
  have hlyons := lyons_spine_decomposition μ h0 htop n hF
  rw [← hlyons]
  refine lintegral_congr fun ω ↦ ?_
  rw [tsum_eq_single u]
  · simp [F]
  · intro v hv; simp [F, hv]

/-- **Conditional spine distribution formula**: for any $u : \mathrm{Fin}\;n \to \mathbb{N}$ and
measurable test functional $G$ of the generation-$n$ prefix truncation,
$\widetilde{\mathbb{E}}\bigl[\mathbf{1}_{\{\xi_n = u\}} G(\omega|_{<n})\bigr] =
\mathbb{E}_{Q, n}\bigl[\frac{e^{\theta V(u)}}{\widehat{\Lambda}_\mu(\theta)^n W_n^\theta}
G(\omega|_{<n})\bigr]$. -/
theorem lintegral_spinePrefix_eq_eq_lintegral_brwSizeBiasedMeasure (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤)
    (n : ℕ) (u : Fin n → ℕ) {G : (List ℕ → ℕ → WithBot ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, (if (fun i : Fin n ↦ (q.1 i).2) = u then
          G (brwPrefixConfig n (brwSpineSplicedConfig q)) else 0)
        ∂(brwSpineProductLaw μ θ) =
      ∫⁻ ω, (WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
            (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
            (brwPos ω (List.ofFn u)) / brwAdditiveMartingale μ θ n ω) *
          G (brwPrefixConfig n ω)
        ∂(brwSizeBiasedMeasure μ θ n) := by
  have hm_num : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
        (brwPos ω (List.ofFn u))) :=
    (WithBot.measurable_recBotCoe (Measurable.const_mul
      ((measurable_const_mul θ).exp.ennreal_ofReal) _)).comp (measurable_brwPos (List.ofFn u))
  have hm_ratio : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
      (WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) / brwAdditiveMartingale μ θ n ω) *
        G (brwPrefixConfig n ω)) :=
    (hm_num.div (measurable_brwAdditiveMartingale μ θ n)).mul
      (hG.comp (measurable_brwPrefixConfig n))
  rw [lintegral_spinePrefix_eq_eq_lintegral_brwMeasure μ h0 htop n u hG,
    lintegral_brwSizeBiasedMeasure μ θ n hm_ratio]
  have hfin : ∀ᵐ ω ∂(brwMeasure μ), brwAdditiveMartingale μ θ n ω < ⊤ :=
    ae_lt_top (measurable_brwAdditiveMartingale μ θ n)
      (by rw [lintegral_brwAdditiveMartingale_eq_one μ h0 htop n]; exact ENNReal.one_ne_top)
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
  | bot => simp [hpos]
  | coe x =>
    have hW_pos : brwAdditiveMartingale μ θ n ω ≠ 0 := by
      have hterm_le : ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)) ≤
          brwAdditiveMartingale μ θ n ω := by
        rw [brwAdditiveMartingale_def, lintegral_brwCountMeasure, ← ENNReal.tsum_mul_left]
        have hle := le_tsum (fun v : Fin n → ℕ ↦ ((brwLaplace μ θ) ^ n)⁻¹ *
          WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
            (fun y ↦ ENNReal.ofReal (Real.exp (θ * y))) (brwPos ω (List.ofFn v))) u
        simpa [hpos] using hle
      have hterm_pos : 0 < ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)) :=
        ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top htop))
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      exact (lt_of_lt_of_le hterm_pos hterm_le).ne'
    simp only [hpos, WithBot.recBotCoe_coe, div_eq_mul_inv]
    rw [← mul_assoc, mul_left_comm (brwAdditiveMartingale μ θ n ω),
      ENNReal.mul_inv_cancel hW_pos hω.ne, mul_one]

end LyonsSpineDecomposition

/-! ### 2. Bridge from the spine-plus-side-trees space `brwSpineBranchLaw` -/

section SpineBranchBridge

/-- Auxiliary depth-shifted genealogical address `(depth, child, suffix)` of a Ulam–Harris word
`u` relative to a spine child sequence `w` starting at spine depth `k`. -/
def brwSpineBranchAddressAux (w : ℕ → ℕ) : ℕ → List ℕ → ℕ × ℕ × List ℕ
  | k, [] => (k, w k, [])
  | k, i :: rest => if i = w k then brwSpineBranchAddressAux w (k + 1) rest else (k, i, rest)

private lemma fst_brwSpineBranchAddressAux_ge (w : ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    k ≤ (brwSpineBranchAddressAux w k u).1 := by
  induction u generalizing k with
  | nil => simp [brwSpineBranchAddressAux]
  | cons i rest ih =>
    simp only [brwSpineBranchAddressAux]
    split_ifs
    · exact Nat.le_of_succ_le (ih (k + 1))
    · exact le_rfl

private lemma brwSpineBranchAddressAux_injective (w : ℕ → ℕ) (k : ℕ) :
    Function.Injective (brwSpineBranchAddressAux w k) := by
  intro u₁ u₂ h
  induction u₁ generalizing k u₂ with
  | nil =>
    cases u₂ with
    | nil => rfl
    | cons j r₂ =>
      simp only [brwSpineBranchAddressAux] at h
      split_ifs at h with hj
      · have hge := fst_brwSpineBranchAddressAux_ge w (k + 1) r₂
        have hfst := congrArg Prod.fst h
        simp only at hfst; omega
      · exact (hj (congrArg (fun t ↦ t.2.1) h).symm).elim
  | cons i r₁ ih =>
    cases u₂ with
    | nil =>
      simp only [brwSpineBranchAddressAux] at h
      split_ifs at h with hi
      · have hge := fst_brwSpineBranchAddressAux_ge w (k + 1) r₁
        have hfst := congrArg Prod.fst h
        simp only at hfst; omega
      · exact (hi (congrArg (fun t ↦ t.2.1) h)).elim
    | cons j r₂ =>
      simp only [brwSpineBranchAddressAux] at h
      split_ifs at h with hi hj hj
      · rw [hi, hj, ih (k + 1) h]
      · have hge := fst_brwSpineBranchAddressAux_ge w (k + 1) r₁
        have hfst := congrArg Prod.fst h
        simp only at hfst; omega
      · have hge := fst_brwSpineBranchAddressAux_ge w (k + 1) r₂
        have hfst := congrArg Prod.fst h
        simp only at hfst; omega
      · have hij : i = j := congrArg (fun t ↦ t.2.1) h
        have hr : r₁ = r₂ := congrArg (fun t ↦ t.2.2) h
        rw [hij, hr]

private lemma brwSpineBranchAddressAux_ofFn_append (w : ℕ → ℕ) (m n : ℕ) (tail : List ℕ) :
    brwSpineBranchAddressAux w m (List.ofFn (fun j : Fin n ↦ w (m + j.val)) ++ tail) =
      brwSpineBranchAddressAux w (m + n) tail := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, brwSpineBranchAddressAux, ite_true]
    have hshift : (fun j : Fin n ↦ w (m + (j.val + 1))) = fun j : Fin n ↦ w (m + 1 + j.val) := by
      ext j; ring_nf
    rw [hshift, ih (m + 1)]; ring_nf

private lemma measurable_brwSpineBranchAddressAux (k : ℕ) (u : List ℕ) :
    Measurable (fun w : ℕ → ℕ ↦ brwSpineBranchAddressAux w k u) := by
  induction u generalizing k with
  | nil =>
    exact measurable_const.prodMk ((measurable_pi_apply k).prodMk measurable_const)
  | cons i rest ih =>
    have hset : MeasurableSet {w : ℕ → ℕ | i = w k} := by
      have heq : {w : ℕ → ℕ | i = w k} = (fun w : ℕ → ℕ ↦ w k) ⁻¹' {i} := by
        ext w; simp [eq_comm]
      rw [heq]; exact (measurable_pi_apply k) (measurableSet_singleton i)
    exact Measurable.ite hset (ih (k + 1)) measurable_const

/-- Off-spine branching coordinates `(depth, child, suffix)` of a Ulam–Harris word `u` relative
to a spine child sequence `w`, mapping spine prefixes `brwSpinePrefix w n` to `(n, w n, [])` and
off-spine words `brwSpinePrefix w k ++ (i :: rest)` ($i \ne w_k$) to `(k, i, rest)`. -/
def brwSpineBranchAddress (w : ℕ → ℕ) (u : List ℕ) : ℕ × ℕ × List ℕ :=
  brwSpineBranchAddressAux w 0 u

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineBranchAddress`. -/
theorem brwSpineBranchAddress_def (w : ℕ → ℕ) (u : List ℕ) :
    brwSpineBranchAddress w u = brwSpineBranchAddressAux w 0 u := by rfl

/-- Injectivity of `PaperLib.ProbabilityTheory.brwSpineBranchAddress w` for every spine
sequence `w`. -/
theorem brwSpineBranchAddress_injective (w : ℕ → ℕ) :
    Function.Injective (brwSpineBranchAddress w) :=
  brwSpineBranchAddressAux_injective w 0

@[simp, grind =] theorem brwSpineBranchAddress_spinePrefix (w : ℕ → ℕ) (n : ℕ) :
    brwSpineBranchAddress w (brwSpinePrefix w n) = (n, w n, []) := by
  have h := brwSpineBranchAddressAux_ofFn_append w 0 n []
  simpa [brwSpineBranchAddress_def, brwSpinePrefix_def, brwSpineBranchAddressAux] using h

/-- Off-spine address evaluation at `brwSpinePrefix w k ++ (i :: rest)` when $i \ne w_k$. -/
theorem brwSpineBranchAddress_offSpine (w : ℕ → ℕ) (k : ℕ) {i : ℕ} (hi : i ≠ w k)
    (rest : List ℕ) :
    brwSpineBranchAddress w (brwSpinePrefix w k ++ (i :: rest)) = (k, i, rest) := by
  have h := brwSpineBranchAddressAux_ofFn_append w 0 k (i :: rest)
  simpa [brwSpineBranchAddress_def, brwSpinePrefix_def, brwSpineBranchAddressAux, hi] using h

/-- Canonical measure-preserving assembly from the spine-plus-side-trees space
`brwSpineBranchLaw` to the spine-plus-background space `brwSpineProductLaw`. -/
def brwSpineBranchToProduct
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) :
    (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) :=
  (q.1, fun u ↦ let t := brwSpineBranchAddress (fun k ↦ (q.1 k).2) u; q.2 t.1 t.2.1 t.2.2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineBranchToProduct`. -/
theorem brwSpineBranchToProduct_def
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) :
    brwSpineBranchToProduct q =
      (q.1, fun u ↦ let t := brwSpineBranchAddress (fun k ↦ (q.1 k).2) u; q.2 t.1 t.2.1 t.2.2) :=
  by rfl

@[simp, grind =] theorem brwSpineBranchToProduct_fst
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) :
    (brwSpineBranchToProduct q).1 = q.1 := by rfl

@[fun_prop] theorem measurable_brwSpineBranchToProduct : Measurable brwSpineBranchToProduct := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun u ↦ ?_)
  have haddr : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) ×
      (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) ↦
      brwSpineBranchAddress (fun k ↦ (q.1 k).2) u) := by
    change Measurable ((fun w : ℕ → ℕ ↦ brwSpineBranchAddressAux w 0 u) ∘
      fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) ↦
        fun k ↦ (q.1 k).2)
    exact (measurable_brwSpineBranchAddressAux 0 u).comp (measurable_pi_iff.mpr fun k ↦
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst))
  have heval : Measurable (fun p : (ℕ × ℕ × List ℕ) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) ↦
      p.2 p.1.1 p.1.2.1 p.1.2.2) :=
    measurable_from_prod_countable_right fun t ↦
      (measurable_pi_apply t.2.2).comp
        ((measurable_pi_apply t.2.1).comp (measurable_pi_apply t.1))
  exact heval.comp (haddr.prodMk measurable_snd)

private lemma map_brwSpineBranchAssemble (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (w : ℕ → ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ).map
        (fun V u ↦ let t := brwSpineBranchAddress w u; V t.1 t.2.1 t.2.2) =
      brwMeasure μ := by
  let P₃ : Measure (ℕ × (ℕ × List ℕ) → ℕ → WithBot ℝ) :=
    Measure.infinitePi fun _ : ℕ × (ℕ × List ℕ) ↦ μ
  let c₁ := MeasurableEquiv.curry ℕ (ℕ × List ℕ) (ℕ → WithBot ℝ)
  let c₂ := MeasurableEquiv.curry ℕ (List ℕ) (ℕ → WithBot ℝ)
  let toArray : (ℕ × (ℕ × List ℕ) → ℕ → WithBot ℝ) → (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) :=
    fun f k ↦ c₂ (c₁ f k)
  have hc₂_pi : Measurable
      (fun (g : ℕ → ℕ × List ℕ → ℕ → WithBot ℝ) (k : ℕ) ↦ c₂ (g k)) :=
    measurable_pi_iff.mpr fun k ↦ c₂.measurable.comp (measurable_pi_apply k)
  have htoArray_meas : Measurable toArray := hc₂_pi.comp c₁.measurable
  have htoArray_map : P₃.map toArray =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ brwMeasure μ := by
    rw [show toArray = (fun g k ↦ c₂ (g k)) ∘ c₁ from rfl,
      ← Measure.map_map hc₂_pi c₁.measurable,
      Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : ℕ × List ℕ) ↦ μ),
      Measure.infinitePi_map_pi _ fun _ : ℕ ↦ c₂.measurable]
    dsimp only [c₂]
    simp_rw [Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) ↦ μ), brwMeasure_def]
  have hasm_meas : Measurable (fun (V : ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) (u : List ℕ) ↦
      let t := brwSpineBranchAddress w u; V t.1 t.2.1 t.2.2) :=
    measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply (brwSpineBranchAddress w u).2.2).comp
        ((measurable_pi_apply (brwSpineBranchAddress w u).2.1).comp
          (measurable_pi_apply (brwSpineBranchAddress w u).1))
  rw [← htoArray_map, Measure.map_map hasm_meas htoArray_meas]
  have hcomp : (fun (V : ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) (u : List ℕ) ↦
        let t := brwSpineBranchAddress w u; V t.1 t.2.1 t.2.2) ∘ toArray =
      fun f u ↦ f (brwSpineBranchAddress w u) := by
    ext f u k; rfl
  rw [hcomp, brwMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (brwSpineBranchAddress_injective w)

/-- `PaperLib.ProbabilityTheory.brwSpineBranchToProduct` is measure-preserving from
`brwSpineBranchLaw μ θ`
to `brwSpineProductLaw μ θ`. -/
theorem measurePreserving_brwSpineBranchToProduct (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    MeasurePreserving brwSpineBranchToProduct (brwSpineBranchLaw μ θ) (brwSpineProductLaw μ θ) where
  measurable := measurable_brwSpineBranchToProduct
  map_eq := by
    have : IsProbabilityMeasure (brwSpineStepLaw μ θ) :=
      isProbabilityMeasure_brwSpineStepLaw h0 htop
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply measurable_brwSpineBranchToProduct hE, brwSpineBranchLaw_def,
      brwSpineProductLaw_def, Measure.prod_apply (measurable_brwSpineBranchToProduct hE),
      Measure.prod_apply hE]
    refine lintegral_congr fun s ↦ ?_
    let asm : (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ) → List ℕ → ℕ → WithBot ℝ :=
      fun V u ↦ let t := brwSpineBranchAddress (fun k ↦ (s k).2) u; V t.1 t.2.1 t.2.2
    have hasm : Measurable asm := measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply (brwSpineBranchAddress (fun k ↦ (s k).2) u).2.2).comp
        ((measurable_pi_apply (brwSpineBranchAddress (fun k ↦ (s k).2) u).2.1).comp
          (measurable_pi_apply (brwSpineBranchAddress (fun k ↦ (s k).2) u).1))
    have hpre : Prod.mk s ⁻¹' (brwSpineBranchToProduct ⁻¹' E) = asm ⁻¹' (Prod.mk s ⁻¹' E) := by
      ext V; rfl
    rw [hpre, ← Measure.map_apply hasm (measurable_prodMk_left hE),
      map_brwSpineBranchAssemble μ (fun k ↦ (s k).2)]

/-- BRW configuration assembled on the spine-plus-side-trees space `brwSpineBranchLaw`. -/
def brwSpineBranchConfig
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) :
    List ℕ → ℕ → WithBot ℝ :=
  brwSpineSplicedConfig (brwSpineBranchToProduct q)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwSpineBranchConfig`. -/
theorem brwSpineBranchConfig_def
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) :
    brwSpineBranchConfig q = brwSpineSplicedConfig (brwSpineBranchToProduct q) := by rfl

@[fun_prop] theorem measurable_brwSpineBranchConfig : Measurable brwSpineBranchConfig :=
  measurable_brwSpineSplicedConfig.comp measurable_brwSpineBranchToProduct

@[simp, grind =] theorem brwSpineBranchConfig_spinePrefix
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) (k : ℕ) :
    brwSpineBranchConfig q (brwSpinePrefix (fun j ↦ (q.1 j).2) k) = (q.1 k).1 := by
  rw [brwSpineBranchConfig_def]
  exact brwSpineSplicedConfig_spinePrefix (brwSpineBranchToProduct q) k

/-- Every off-spine child `(k, i)` ($i \ne (q.1\;k).2$) in `brwSpineBranchConfig q` carries the
exact independent side-tree `q.2 k i`. -/
theorem brwShift_brwSpineBranchConfig_offSpine
    (q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (ℕ → ℕ → List ℕ → ℕ → WithBot ℝ)) (k : ℕ) {i : ℕ}
    (hi : i ≠ (q.1 k).2) :
    brwShift (brwSpinePrefix (fun j ↦ (q.1 j).2) k ++ [i]) (brwSpineBranchConfig q) = q.2 k i := by
  ext v m
  rw [brwShift_apply, brwSpineBranchConfig_def, brwSpineSplicedConfig_apply, List.append_assoc,
    List.singleton_append]
  have hne : brwSpinePrefix (fun j ↦ (q.1 j).2) k ++ (i :: v) ≠
      brwSpinePrefix (fun j ↦ (q.1 j).2)
        (brwSpinePrefix (fun j ↦ (q.1 j).2) k ++ (i :: v)).length := by
    intro heq
    have haddr := congrArg (brwSpineBranchAddress (fun j ↦ (q.1 j).2)) heq
    rw [brwSpineBranchAddress_offSpine _ k hi v, brwSpineBranchAddress_spinePrefix] at haddr
    have hk : k = (brwSpinePrefix (fun j ↦ (q.1 j).2) k ++ (i :: v)).length :=
      congrArg Prod.fst haddr
    have hi_eq : i = (q.1 ((brwSpinePrefix (fun j ↦ (q.1 j).2) k ++ (i :: v)).length)).2 :=
      congrArg (fun t ↦ t.2.1) haddr
    exact hi (hk ▸ hi_eq)
  rw [brwSpineBranchToProduct_fst]
  simp only [hne, ↓reduceIte, brwSpineBranchToProduct_def]
  rw [brwSpineBranchAddress_offSpine (fun j ↦ (q.1 j).2) k hi v]

/-- **Lyons' spine decomposition theorem on `brwSpineBranchLaw`**: transports
`lyons_spine_decomposition` directly onto the spine-plus-side-trees space `brwSpineBranchLaw`. -/
theorem lyons_spine_decomposition_branch (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) (n : ℕ)
    {F : (List ℕ → ℕ → WithBot ℝ) → (Fin n → ℕ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, ∑' u : Fin n → ℕ,
        WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
          (fun x ↦ ((brwLaplace μ θ) ^ n)⁻¹ * ENNReal.ofReal (Real.exp (θ * x)))
          (brwPos ω (List.ofFn u)) * F (brwPrefixConfig n ω) u
        ∂(brwMeasure μ) =
      ∫⁻ q, F (brwPrefixConfig n (brwSpineBranchConfig q)) (fun i : Fin n ↦ (q.1 i).2)
        ∂(brwSpineBranchLaw μ θ) := by
  have hm_rhs : Measurable (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦
      F (brwPrefixConfig n (brwSpineSplicedConfig q)) (fun i : Fin n ↦ (q.1 i).2)) :=
    hF.comp (((measurable_brwPrefixConfig n).comp measurable_brwSpineSplicedConfig).prodMk
      (measurable_pi_iff.mpr fun i ↦
        measurable_snd.comp ((measurable_pi_apply i.val).comp measurable_fst)))
  rw [lyons_spine_decomposition μ h0 htop n hF,
    ← (measurePreserving_brwSpineBranchToProduct μ h0 htop).map_eq,
    lintegral_map hm_rhs measurable_brwSpineBranchToProduct]
  rfl

/-- Under `brwSpineBranchLaw μ θ`, the spine walk `brwSpineWalk q.1 n` has law
`(brwTiltedStepLaw μ θ).convolutionPower n`. -/
theorem brwSpineBranchLaw_map_brwSpineWalk {μ : Measure (ℕ → WithBot ℝ)} [IsProbabilityMeasure μ]
    {θ : ℝ} (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) (n : ℕ) :
    (brwSpineBranchLaw μ θ).map (fun q ↦ brwSpineWalk q.1 n) =
      (brwTiltedStepLaw μ θ).convolutionPower n := by
  have hmp := measurePreserving_brwSpineBranchToProduct μ h0 htop
  have hm_walk : Measurable
      (fun q : (ℕ → ((ℕ → WithBot ℝ) × ℕ)) × (List ℕ → ℕ → WithBot ℝ) ↦
        brwSpineWalk q.1 n) :=
    (measurable_brwSpineWalk n).comp measurable_fst
  rw [← brwSpineProductLaw_map_brwSpineWalk h0 htop n, ← hmp.map_eq,
    Measure.map_map hm_walk hmp.measurable]
  rfl

end SpineBranchBridge

/-! ### 3. Non-vacuity witnesses on `binaryBRWLaw 1 (-1)` -/

section Witnesses

private lemma brwLaplace_binaryBRWLaw_ne_zero (a b θ : ℝ) :
    brwLaplace (binaryBRWLaw a b) θ ≠ 0 := by
  rw [brwLaplace_binaryBRWLaw]
  exact (ENNReal.ofReal_pos.mpr (add_pos (Real.exp_pos _) (Real.exp_pos _))).ne'

private lemma brwLaplace_binaryBRWLaw_ne_top (a b θ : ℝ) :
    brwLaplace (binaryBRWLaw a b) θ ≠ ⊤ := by
  rw [brwLaplace_binaryBRWLaw]; exact ENNReal.ofReal_ne_top

/-- Non-vacuity witness: on `binaryBRWLaw 1 (-1)` for every $\theta \in \mathbb{R}$ and
$n \in \mathbb{N}$, the size-biased measure, spine step law, spine product law, and spine branch
law are all probability measures, and the additive martingale has mean $1$. -/
private theorem brwSpine_binaryBRWLaw_witness (θ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (brwSizeBiasedMeasure (binaryBRWLaw 1 (-1)) θ n) ∧
    IsProbabilityMeasure (brwSpineStepLaw (binaryBRWLaw 1 (-1)) θ) ∧
    IsProbabilityMeasure (brwSpineProductLaw (binaryBRWLaw 1 (-1)) θ) ∧
    IsProbabilityMeasure (brwSpineBranchLaw (binaryBRWLaw 1 (-1)) θ) ∧
    ∫⁻ ω, brwAdditiveMartingale (binaryBRWLaw 1 (-1)) θ n ω
      ∂(brwMeasure (binaryBRWLaw 1 (-1))) = 1 :=
  have h0 := brwLaplace_binaryBRWLaw_ne_zero 1 (-1) θ
  have htop := brwLaplace_binaryBRWLaw_ne_top 1 (-1) θ
  ⟨isProbabilityMeasure_brwSizeBiasedMeasure h0 htop n,
   isProbabilityMeasure_brwSpineStepLaw h0 htop,
   isProbabilityMeasure_brwSpineProductLaw h0 htop,
   isProbabilityMeasure_brwSpineBranchLaw h0 htop,
   lintegral_brwAdditiveMartingale_eq_one (binaryBRWLaw 1 (-1)) h0 htop n⟩

/-- Explicit spine-step marginal witness on `binaryBRWLaw 1 (-1)` at $\theta = 0$: the spine
increment follows the symmetric Rademacher law $\frac{1}{2}\delta_1 + \frac{1}{2}\delta_{-1}$. -/
theorem brwSpineStepLaw_map_step_binaryBRWLaw_zero :
    (brwSpineStepLaw (binaryBRWLaw 1 (-1)) 0).map (fun p ↦ WithBot.unbotD 0 (p.1 p.2)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) := by
  rw [brwSpineStepLaw_map_step, brwTiltedStepLaw_binaryBRWLaw_zero]

/-- Exponential tilting separation witness on `binaryBRWLaw 1 (-1)` at $\theta = 1$: the spine
step assigns strictly larger mass to $+1$ than to $-1$. -/
theorem brwSpineStepLaw_binaryBRWLaw_tilted_strict :
    (brwSpineStepLaw (binaryBRWLaw 1 (-1)) 1).map (fun p ↦ WithBot.unbotD 0 (p.1 p.2)) {-1} <
      (brwSpineStepLaw (binaryBRWLaw 1 (-1)) 1).map (fun p ↦ WithBot.unbotD 0 (p.1 p.2)) {1} := by
  rw [brwSpineStepLaw_map_step, brwTiltedStepLaw_def, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, withDensity_apply _ (measurableSet_singleton _),
    withDensity_apply _ (measurableSet_singleton _), brwIntensity_binaryBRWLaw]
  have hneg : ∫⁻ x in ({-1} : Set ℝ), ENNReal.ofReal (Real.exp (1 * x))
      ∂(Measure.dirac 1 + Measure.dirac (-1)) = ENNReal.ofReal (Real.exp (-1)) := by
    rw [← lintegral_indicator (measurableSet_singleton _), lintegral_add_measure,
      lintegral_dirac, lintegral_dirac, Set.indicator_of_notMem (by norm_num),
      Set.indicator_of_mem (Set.mem_singleton _)]
    simp
  have hpos : ∫⁻ x in ({1} : Set ℝ), ENNReal.ofReal (Real.exp (1 * x))
      ∂(Measure.dirac 1 + Measure.dirac (-1)) = ENNReal.ofReal (Real.exp 1) := by
    rw [← lintegral_indicator (measurableSet_singleton _), lintegral_add_measure,
      lintegral_dirac, lintegral_dirac, Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by norm_num)]
    simp
  rw [hneg, hpos, mul_comm _ (ENNReal.ofReal (Real.exp (-1))),
    mul_comm _ (ENNReal.ofReal (Real.exp 1))]
  have hinv_pos : 0 < (brwLaplace (binaryBRWLaw 1 (-1)) 1)⁻¹ :=
    ENNReal.inv_pos.mpr (brwLaplace_binaryBRWLaw_ne_top 1 (-1) 1)
  have hinv_top : (brwLaplace (binaryBRWLaw 1 (-1)) 1)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (brwLaplace_binaryBRWLaw_ne_zero 1 (-1) 1)
  exact ENNReal.mul_lt_mul_left hinv_pos.ne' hinv_top
    ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).mpr
      (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)))

end Witnesses

end PaperLib.ProbabilityTheory
