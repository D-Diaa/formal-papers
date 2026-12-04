module

public import PaperLib.InformationTheory.ChannelCapacity.CMACConfidential

import PaperLib.InformationTheory.ChannelCapacity.CMACInformationDensity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Confidential-Rate Common-Message Coding for the CMAC-CM

This module establishes zero-confidential-rate ($R_1 = 0$) achievability for finite discrete
memoryless Cognitive Multiple-Access Channels with Confidential Messages (CMAC-CM) directly from
joint likelihood-ratio threshold random coding and Chebyshev concentration, without depending on
`PaperLib.InformationTheory.ChannelCapacity.Defs` or `CodingTheorem` (preserving full
transitive compatibility with `PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity`).

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.InformationTheory.zero_confRate_mem_operationalCMACSecrecyRegion`: for every finite
  CMAC-CM `W` and single-letter auxiliary law `(pQX₂, pU, pX₁)`, any common rate
  `0 ≤ R₀ ≤ I(U, X₂, Q; Y)` yields `(R₀, 0) ∈ operationalCMACSecrecyRegion W`.

## References

- Y. Liang and H. V. Poor, *"Multiple-Access Channels With Confidential Messages"*,
  *IEEE Trans. Inf. Theory* 54(3), 976–1002, 2008, DOI: 10.1109/TIT.2007.915706.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  ISBN: 978-0-471-24195-9.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

private lemma pmf_bind_const' {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma sum_pi_eval_single {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) (i : ι) (f : α → ℝ) :
    (∑ c : ι → α, (PMF.pi μ c).toReal * f (c i)) = ∑ a : α, (μ i a).toReal * f a := by
  let e : α × ((k : {k // k ≠ i}) → α) ≃ (ι → α) := (Equiv.piSplitAt i fun _ : ι ↦ α).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ r : (k : {k // k ≠ i}) → α,
      (PMF.pi μ (e (a, r))).toReal * f (e (a, r) i) =
        (μ i a).toReal * f a * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) r).toReal := fun r ↦ by
    have hei : e (a, r) i = a := by simp [e]
    rw [hei, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hei]
    have hprod : (∏ j ∈ Finset.univ.erase i, (μ j (e (a, r) j)).toReal) =
        ∏ k : {k // k ≠ i}, (μ k.1 (r k)).toReal := by
      symm
      refine Finset.prod_bij (fun k _ ↦ k.1)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by simp [e, Equiv.piSplitAt, k.2])
    rw [hprod]; ring
  simp_rw [hterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

private lemma sum_pi_eval_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) {i j : ι} (hne : j ≠ i) (g : α → α → ℝ) :
    (∑ c : ι → α, (PMF.pi μ c).toReal * g (c i) (c j)) =
      ∑ a : α, ∑ b : α, (μ i a).toReal * (μ j b).toReal * g a b := by
  let e : α × ((k : {k // k ≠ i}) → α) ≃ (ι → α) := (Equiv.piSplitAt i fun _ : ι ↦ α).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ r : (k : {k // k ≠ i}) → α,
      (PMF.pi μ (e (a, r))).toReal * g (e (a, r) i) (e (a, r) j) =
        (μ i a).toReal * ((PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) r).toReal *
          g a (r ⟨j, hne⟩)) := fun r ↦ by
    have hei : e (a, r) i = a := by simp [e]
    have hej : e (a, r) j = r ⟨j, hne⟩ := by simp [e, Equiv.piSplitAt, hne]
    rw [hei, hej, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hei]
    have hprod : (∏ x ∈ Finset.univ.erase i, (μ x (e (a, r) x)).toReal) =
        ∏ k : {k // k ≠ i}, (μ k.1 (r k)).toReal := by
      symm
      refine Finset.prod_bij (fun k _ ↦ k.1)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by simp [e, Equiv.piSplitAt, k.2])
    rw [hprod]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_pi_eval_single (fun k : {k // k ≠ i} ↦ μ k.1) ⟨j, hne⟩ (g a), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_le_of_pmf_sum_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {B : ℝ}
    (hsum : ∑ a : α, (p a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra h
  push Not at h
  have hlt : B < ∑ a : α, (p a).toReal * f a := by
    calc B = ∑ a : α, (p a).toReal * B := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
      _ < ∑ a : α, (p a).toReal * f a := by
        obtain ⟨a₀, ha₀⟩ := p.support_nonempty
        have hp₀ : 0 < (p a₀).toReal := ENNReal.toReal_pos ha₀ (p.apply_ne_top a₀)
        exact Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (h a).le ENNReal.toReal_nonneg)
          ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (h a₀) hp₀⟩
  linarith

private lemma zeroConfCode_avgBlockError_eq
    {X₁ X₂ Y Y₂ Q U : Type*} [Finite X₁] [Fintype Y] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Y₂]
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    {n M₀ : ℕ} (hM₀ : 0 < M₀)
    (c : Fin M₀ → (Fin n → Q × X₂) × (Fin n → U)) (dec : (Fin n → Y) → Fin M₀) :
    let C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ 1 :=
      { enc₁ := fun w₀ _ ↦ PMF.pi fun i ↦ pX₁ ((c w₀).2 i)
        enc₂ := fun w₀ ↦ PMF.pure fun i ↦ ((c w₀).1 i).2
        dec := fun y ↦ (dec y, 0) }
    C.avgBlockError W hM₀ Nat.one_pos =
      (∑ w₀ : Fin M₀, ∑ y : Fin n → Y,
        if dec y ≠ w₀ then
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
        else 0) / (M₀ : ℝ) := by
  intro C; classical
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let proj : Fin M₀ × Fin 1 × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂) →
      Fin M₀ × (Fin n → Y) := fun ω ↦ (ω.1, ω.2.2.2.2.1)
  have hproj : Measurable proj := by fun_prop
  let ν : PMF (Fin M₀ × (Fin n → Y)) :=
    (PMF.uniformFintype (Fin M₀)).bind fun w₀ ↦
      (PMF.pi fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)).map fun y ↦ (w₀, y)
  have hmap_pmf : (C.jointPMF W hM₀ Nat.one_pos).map proj = ν := by
    rw [CMACBlockCode.jointPMF_def]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, proj, C, PMF.pure_bind,
      pmf_bind_const', ν]
    congr 1; funext w₀
    have hstep := pi_pX₁_bind_dest n pX₁ W (c w₀).2 (fun i ↦ ((c w₀).1 i).2)
    have hcomp : ((PMF.pi fun i ↦ pX₁ ((c w₀).2 i)).bind fun x₁ ↦
        (PMF.pi fun i ↦ W (x₁ i, ((c w₀).1 i).2)).map fun yy₂ ↦
          (w₀, fun i ↦ (yy₂ i).1)) =
        ((PMF.pi fun i ↦ pX₁ ((c w₀).2 i)).bind fun x₁ ↦
          (PMF.pi fun i ↦ W (x₁ i, ((c w₀).1 i).2)).map fun yy₂ i ↦ (yy₂ i).1).map
          fun y ↦ (w₀, y) := by
      rw [PMF.map_bind]; congr 1; funext x₁; rw [PMF.map_comp]; rfl
    rw [hcomp, hstep]
  let E : Set (Fin M₀ × (Fin n → Y)) := {p | dec p.2 ≠ p.1}
  have hE_meas : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  have hpre : {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} = proj ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, proj, C,
      Subsingleton.elim ω.2.1 (0 : Fin 1), ne_eq, Prod.mk.injEq, and_true]
  have hν_apply : ∀ (w₀ : Fin M₀) (y : Fin n → Y),
      ν (w₀, y) = (M₀ : ℝ≥0∞)⁻¹ *
        PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y := fun w₀ y ↦ by
    dsimp only [ν]
    rw [PMF.bind_apply, tsum_eq_single w₀]
    · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'; simp [hy'.symm]
    · intro w₀' hw₀'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hw₀'.symm], mul_zero]
  rw [CMACBlockCode.avgBlockError_def, hpre, CMACBlockCode.jointMeasure_def, Measure.real,
    ← Measure.map_apply hproj hE_meas, PMF.toMeasure_map _ _ hproj, hmap_pmf]
  change (ν.toMeasure E).toReal = _
  rw [PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun p _ ↦ by
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]; exact ν.apply_ne_top p
      · rw [Set.indicator_of_notMem hp]; exact ENNReal.zero_ne_top,
    Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hdec : dec y ≠ w₀
  · have hmem : (w₀, y) ∈ E := hdec
    rw [Set.indicator_of_mem hmem, hν_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ite_eq_left_iff.mpr fun h ↦ False.elim (h hdec)]
  · have hnot : (w₀, y) ∉ E := hdec
    rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hdec h), mul_zero]

private lemma lifted_cmacCode_secrecyLeakageRate_eq_zero
    {X₁ X₂ Y Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    {n M₀ : ℕ} (hM₀ : 0 < M₀) (C' : CMACBlockCode X₁ X₂ Y Y₂ n M₀ 1)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    C'.secrecyLeakageRate W hM₀ Nat.one_pos = 0 := by
  rw [CMACBlockCode.secrecyLeakageRate_def]
  have hmi : mutualInfoRV
      (fun ω : Fin M₀ × Fin 1 × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂) ↦
        ω.2.1)
      (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1))
      (C'.jointMeasure W hM₀ Nat.one_pos) = 0 := by
    rw [mutualInfoRV_eq_zero_iff_indepFun (by fun_prop) (by fun_prop),
      show (fun ω : Fin M₀ × Fin 1 × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂) ↦
        ω.2.1) = fun _ ↦ (0 : Fin 1) from funext fun ω ↦ Subsingleton.elim _ _]
    exact indepFun_const_left (0 : Fin 1) _
  rw [hmi]; simp

private lemma strict_lt_zero_confRate_mem_operationalCMACSecrecyRegion
    {X₁ X₂ Y Y₂ Q U : Type*}
    [Finite X₁] [Finite X₂] [Finite Y] [Finite Y₂] [Finite Q] [Finite U]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {r : ℝ}
    (hr₀ : 0 ≤ r)
    (hr_lt : r < (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
      (fun ω ↦ ω.2.2.2.2.1) (cmacSingleLetterMeasure pQX₂ pU pX₁ W)).toReal) :
    (r, (0 : ℝ)) ∈ operationalCMACSecrecyRegion W := by
  classical
  have := Fintype.ofFinite X₂; have := Fintype.ofFinite Y
  have := Fintype.ofFinite Q; have := Fintype.ofFinite U
  let I₀ : ℝ := ∑ z : (Q × X₂) × U × Y,
    (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestJointInfoDensity pQX₂ pU pX₁ W z
  let V₀ : ℝ := cmacDestJointInfoVariance pQX₂ pU pX₁ W
  have hI₀_eq : I₀ = (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
      (fun ω ↦ ω.2.2.2.2.1) (cmacSingleLetterMeasure pQX₂ pU pX₁ W)).toReal :=
    sum_cmacDestJointInfoDensity_eq pQX₂ pU pX₁ W
  let δ : ℝ := (I₀ - r) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let B : ℕ → ℝ := fun n ↦ (V₀ / δ ^ 2) / (n : ℝ) + 2 * Real.exp (-((n : ℝ) * (3 * δ)))
  have htend_B : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (V₀ / δ ^ 2) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) * (3 * δ)))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (3 * δ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const (by linarith : 0 < 3 * δ)
            (tendsto_natCast_atTop_atTop (R := ℝ))))
      simpa using hexp.const_mul (2 : ℝ)
    simpa [B] using h1.add h2
  rw [mem_operationalCMACSecrecyRegion_iff, isAchievableCMACRatePair_iff]
  refine ⟨hr₀, le_rfl, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend_B.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let M₀ : ℕ := ⌈Real.exp ((n : ℝ) * r)⌉₊
  have hM₀_pos : 0 < M₀ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hM₀_ge : Real.exp ((n : ℝ) * r) ≤ (M₀ : ℝ) := Nat.le_ceil _
  have hM₀_le : (M₀ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r) := by
    have h1 := Real.one_le_exp (mul_nonneg hn_pos.le hr₀)
    have h2 := Nat.ceil_lt_add_one (a := Real.exp ((n : ℝ) * r)) (Real.exp_pos _).le
    linarith
  let τ₀ : ℝ := (n : ℝ) * (I₀ - δ)
  let T₀ : Set ((Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :=
    cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀
  let μpair : PMF ((Fin n → Q × X₂) × (Fin n → U)) :=
    (PMF.pi fun _ : Fin n ↦ pQX₂).bind fun qx₂ ↦
      (PMF.pi fun i ↦ pU (qx₂ i).1).map fun u ↦ (qx₂, u)
  have hμpair : ∀ a : (Fin n → Q × X₂) × (Fin n → U),
      (μpair a).toReal = (PMF.pi (fun _ : Fin n ↦ pQX₂) a.1).toReal *
        (PMF.pi (fun i ↦ pU (a.1 i).1) a.2).toReal := fun ⟨qx₂, u⟩ ↦ by
    dsimp only [μpair]
    rw [PMF.bind_apply, tsum_eq_single qx₂]
    · rw [PMF.map_apply, tsum_eq_single u]
      · simp [ENNReal.toReal_mul]
      · intro u' hu'; simp [hu'.symm]
    · intro qx₂' hqx₂'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hqx₂'.symm], mul_zero]
  let decOf (c : Fin M₀ → (Fin n → Q × X₂) × (Fin n → U)) (y : Fin n → Y) : Fin M₀ :=
    if h : ∃ w₀ : Fin M₀, ((c w₀).1, (c w₀).2, y) ∈ T₀ then Classical.choose h else ⟨0, hM₀_pos⟩
  let codeOf (c : Fin M₀ → (Fin n → Q × X₂) × (Fin n → U)) : CMACBlockCode X₁ X₂ Y Y₂ n M₀ 1 :=
    { enc₁ := fun w₀ _ ↦ PMF.pi fun i ↦ pX₁ ((c w₀).2 i)
      enc₂ := fun w₀ ↦ PMF.pure fun i ↦ ((c w₀).1 i).2
      dec := fun y ↦ (decOf c y, 0) }
  have hpt : ∀ (c : Fin M₀ → (Fin n → Q × X₂) × (Fin n → U)) (w₀ : Fin M₀) (y : Fin n → Y),
      (if decOf c y ≠ w₀ then
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
      else 0) ≤
        T₀ᶜ.indicator
          (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
            y).toReal)
          ((c w₀).1, (c w₀).2, y) +
        ∑ w₀' ∈ Finset.univ.erase w₀,
          T₀.indicator
            (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
              y).toReal)
            ((c w₀').1, (c w₀').2, y) := fun c w₀ y ↦ by
    set val := (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
    have hval_nn : 0 ≤ val := ENNReal.toReal_nonneg
    by_cases hdec : decOf c y ≠ w₀
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hdec)]
      by_cases hmem : ((c w₀).1, (c w₀).2, y) ∈ T₀
      · have hex : ∃ w₀' ∈ Finset.univ.erase w₀, ((c w₀').1, (c w₀').2, y) ∈ T₀ := by
          have hex0 : ∃ w : Fin M₀, ((c w).1, (c w).2, y) ∈ T₀ := ⟨w₀, hmem⟩
          have hchoose : ((c (Classical.choose hex0)).1, (c (Classical.choose hex0)).2, y) ∈ T₀ :=
            Classical.choose_spec hex0
          have hne : Classical.choose hex0 ≠ w₀ := by
            intro heq; apply hdec; dsimp only [decOf]
            simp only [hex0, ↓reduceDIte, heq]
          exact ⟨Classical.choose hex0, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hchoose⟩
        obtain ⟨w₀', hw₀'_mem, hw₀'_T⟩ := hex
        have hsum_ge : val ≤ ∑ w' ∈ Finset.univ.erase w₀,
            T₀.indicator (fun _ ↦ val) ((c w').1, (c w').2, y) := by
          calc val = T₀.indicator (fun _ ↦ val) ((c w₀').1, (c w₀').2, y) :=
                (Set.indicator_of_mem hw₀'_T (fun _ ↦ val)).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun w' ↦ T₀.indicator (fun _ ↦ val) ((c w').1, (c w').2, y))
                (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hval_nn) _) hw₀'_mem
        have h1_nn : 0 ≤ T₀ᶜ.indicator (fun _ ↦ val) ((c w₀).1, (c w₀).2, y) :=
          Set.indicator_nonneg (fun _ _ ↦ hval_nn) _
        linarith
      · rw [Set.indicator_of_mem hmem]
        have h2_nn : 0 ≤ ∑ w' ∈ Finset.univ.erase w₀,
            T₀.indicator (fun _ ↦ val) ((c w').1, (c w').2, y) :=
          Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hval_nn) _
        linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hdec h)]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hval_nn) _)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hval_nn) _)
  let ens : PMF (Fin M₀ → (Fin n → Q × X₂) × (Fin n → U)) := PMF.pi fun _ : Fin M₀ ↦ μpair
  have hexp_w₀ : ∀ w₀ : Fin M₀,
      (∑ c : Fin M₀ → (Fin n → Q × X₂) × (Fin n → U),
        (ens c).toReal * ∑ y : Fin n → Y,
          if decOf c y ≠ w₀ then
            (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
          else 0) ≤
        V₀ / ((n : ℝ) * δ ^ 2) + (M₀ : ℝ) * Real.exp (-τ₀) := fun w₀ ↦ by
    have hsplit :
        (∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          if decOf c y ≠ w₀ then
            (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
          else 0) ≤
        (∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          T₀ᶜ.indicator
            (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
              y).toReal)
            ((c w₀).1, (c w₀).2, y)) +
        ∑ w₀' ∈ Finset.univ.erase w₀, ∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          T₀.indicator
            (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
              y).toReal)
            ((c w₀').1, (c w₀').2, y) := by
      calc _ ≤ ∑ c, (ens c).toReal *
            ((∑ y : Fin n → Y, T₀ᶜ.indicator
                (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
                  y).toReal) ((c w₀).1, (c w₀).2, y)) +
              ∑ w₀' ∈ Finset.univ.erase w₀, ∑ y : Fin n → Y, T₀.indicator
                (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
                  y).toReal) ((c w₀').1, (c w₀').2, y)) := by
            refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc _ ≤ ∑ y : Fin n → Y,
                  (T₀ᶜ.indicator (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W
                      ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal) ((c w₀).1, (c w₀).2, y) +
                    ∑ w₀' ∈ Finset.univ.erase w₀, T₀.indicator (fun _ ↦ (PMF.pi (fun i ↦
                      cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal)
                      ((c w₀').1, (c w₀').2, y)) := Finset.sum_le_sum fun y _ ↦ hpt c w₀ y
              _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_comm
    have hmiss :
        (∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          T₀ᶜ.indicator
            (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
              y).toReal)
            ((c w₀).1, (c w₀).2, y)) ≤ V₀ / ((n : ℝ) * δ ^ 2) := by
      have hsingle := sum_pi_eval_single (fun _ : Fin M₀ ↦ μpair) w₀
        (fun a ↦ ∑ y : Fin n → Y, T₀ᶜ.indicator
          (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal)
          (a.1, a.2, y))
      dsimp only [ens]
      rw [hsingle, Fintype.sum_prod_type]
      have heq :
          (∑ qx₂ : Fin n → Q × X₂, ∑ u : Fin n → U, (μpair (qx₂, u)).toReal *
            ∑ y : Fin n → Y, T₀ᶜ.indicator
              (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u i, (qx₂ i).2)) y).toReal)
              (qx₂, u, y)) =
          ∑ z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y),
            T₀ᶜ.indicator (fun z ↦ (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal) z := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun qx₂ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hm : (qx₂, u, y) ∈ T₀ᶜ
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hμpair,
            toReal_cmacBlockDestJointPMF]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
      rw [heq]
      exact chebyshev_not_cmacDestJointThresholdSet hn1 pQX₂ pU pX₁ W hδ_pos
    have hcoll_each : ∀ w₀' ∈ Finset.univ.erase w₀,
        (∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          T₀.indicator
            (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
              y).toReal)
            ((c w₀').1, (c w₀').2, y)) ≤ Real.exp (-τ₀) := fun w₀' hw₀' ↦ by
      have hne : w₀' ≠ w₀ := (Finset.mem_erase.mp hw₀').1
      have hpair := sum_pi_eval_pair (fun _ : Fin M₀ ↦ μpair) hne
        (fun a b ↦ ∑ y : Fin n → Y, T₀.indicator
          (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal)
          (b.1, b.2, y))
      dsimp only [ens]
      rw [hpair]
      have hmarg : ∀ y : Fin n → Y,
          (∑ a : (Fin n → Q × X₂) × (Fin n → U), (μpair a).toReal *
            (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal) =
          (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) y).toReal := fun y ↦ by
        rw [Fintype.sum_prod_type]
        simp_rw [hμpair, mul_assoc, ← Finset.mul_sum, sum_pi_cmacEffDestChannel_eq,
          sum_pi_cmacCondDestPMF_eq]
      have heq :
          (∑ a : (Fin n → Q × X₂) × (Fin n → U), ∑ b : (Fin n → Q × X₂) × (Fin n → U),
            (μpair a).toReal * (μpair b).toReal * ∑ y : Fin n → Y,
              T₀.indicator
                (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal)
                (b.1, b.2, y)) =
          ∑ qx₂ : Fin n → Q × X₂, ∑ u : Fin n → U, ∑ y : Fin n → Y,
            T₀.indicator
              (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ pQX₂) qx₂).toReal *
                (PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal *
                (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) y).toReal)
              (qx₂, u, y) := by
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun qx₂ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        have hstep :
            (∑ a : (Fin n → Q × X₂) × (Fin n → U),
              (μpair a).toReal * (μpair (qx₂, u)).toReal * ∑ y : Fin n → Y,
                T₀.indicator
                  (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal)
                  (qx₂, u, y)) =
            ∑ y : Fin n → Y, ∑ a : (Fin n → Q × X₂) × (Fin n → U),
              (μpair a).toReal * (μpair (qx₂, u)).toReal *
                T₀.indicator
                  (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal)
                  (qx₂, u, y) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hstep]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hm : (qx₂, u, y) ∈ T₀
        · simp_rw [Set.indicator_of_mem hm]
          have hfac :
              (∑ a : (Fin n → Q × X₂) × (Fin n → U),
                (μpair a).toReal * (μpair (qx₂, u)).toReal *
                  (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal) =
              (μpair (qx₂, u)).toReal *
                ∑ a : (Fin n → Q × X₂) × (Fin n → U), (μpair a).toReal *
                  (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (a.2 i, (a.1 i).2)) y).toReal := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hfac, hmarg y, hμpair]
        · simp_rw [Set.indicator_of_notMem hm]
          simp
      rw [heq]
      exact cmacDestJointThresholdSet_prob_le n pQX₂ pU pX₁ W τ₀
    have hcoll :
        (∑ w₀' ∈ Finset.univ.erase w₀, ∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          T₀.indicator
            (fun _ ↦ (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2))
              y).toReal)
            ((c w₀').1, (c w₀').2, y)) ≤ (M₀ : ℝ) * Real.exp (-τ₀) := by
      calc _ ≤ ∑ _w₀' ∈ Finset.univ.erase w₀, Real.exp (-τ₀) := Finset.sum_le_sum hcoll_each
        _ = ((Finset.univ.erase w₀).card : ℝ) * Real.exp (-τ₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₀ : ℝ) * Real.exp (-τ₀) := by
          gcongr
          exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp)
    linarith
  have hexp_total :
      (∑ c, (ens c).toReal * (codeOf c).avgBlockError W hM₀_pos Nat.one_pos) ≤
        V₀ / ((n : ℝ) * δ ^ 2) + (M₀ : ℝ) * Real.exp (-τ₀) := by
    have heq :
        (∑ c, (ens c).toReal * (codeOf c).avgBlockError W hM₀_pos Nat.one_pos) =
        (∑ w₀ : Fin M₀, ∑ c, (ens c).toReal * ∑ y : Fin n → Y,
          if decOf c y ≠ w₀ then
            (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
          else 0) / (M₀ : ℝ) := by
      have hterm : ∀ c, (ens c).toReal * (codeOf c).avgBlockError W hM₀_pos Nat.one_pos =
          (∑ w₀ : Fin M₀, (ens c).toReal * ∑ y : Fin n → Y,
            if decOf c y ≠ w₀ then
              (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((c w₀).2 i, ((c w₀).1 i).2)) y).toReal
            else 0) / (M₀ : ℝ) := fun c ↦ by
        rw [zeroConfCode_avgBlockError_eq pX₁ W hM₀_pos c (decOf c), ← mul_div_assoc,
          Finset.mul_sum]
      simp_rw [hterm, ← Finset.sum_div]
      rw [Finset.sum_comm]
    rw [heq]
    calc _ ≤ (∑ _w₀ : Fin M₀, (V₀ / ((n : ℝ) * δ ^ 2) + (M₀ : ℝ) * Real.exp (-τ₀))) / (M₀ : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₀ _ ↦ hexp_w₀ w₀) hM₀_posR.le
      _ = V₀ / ((n : ℝ) * δ ^ 2) + (M₀ : ℝ) * Real.exp (-τ₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hM₀_posR.ne']
  obtain ⟨c, hc_err⟩ := exists_le_of_pmf_sum_le ens
    (fun c ↦ (codeOf c).avgBlockError W hM₀_pos Nat.one_pos) hexp_total
  have hB_ge : V₀ / ((n : ℝ) * δ ^ 2) + (M₀ : ℝ) * Real.exp (-τ₀) ≤ B n := by
    have h1 : V₀ / ((n : ℝ) * δ ^ 2) = (V₀ / δ ^ 2) / (n : ℝ) := by
      rw [div_div, mul_comm (δ ^ 2) (n : ℝ)]
    have h2 : (M₀ : ℝ) * Real.exp (-τ₀) ≤ 2 * Real.exp (-((n : ℝ) * (3 * δ))) := by
      calc (M₀ : ℝ) * Real.exp (-τ₀)
          ≤ (2 * Real.exp ((n : ℝ) * r)) * Real.exp (-τ₀) := by gcongr
        _ = 2 * Real.exp ((n : ℝ) * r + -τ₀) := by rw [mul_assoc, ← Real.exp_add]
        _ = 2 * Real.exp (-((n : ℝ) * (3 * δ))) := by
            congr 2; dsimp only [τ₀, δ]; ring
    dsimp only [B]; linarith
  have hB_lt : B n < ε := hN₀ n (le_trans (le_max_left _ _) hn)
  have hrate : r - ε ≤ Real.log (M₀ : ℝ) / (n : ℝ) := by
    have hlog : (n : ℝ) * r ≤ Real.log (M₀ : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hM₀_ge
    linarith [(le_div_iff₀ hn_pos).mpr (by linarith : r * (n : ℝ) ≤ Real.log (M₀ : ℝ))]
  refine ⟨M₀, 1, hM₀_pos, Nat.one_pos, codeOf c, hrate, by simp [hε.le],
    hc_err.trans (hB_ge.trans hB_lt.le), ?_⟩
  rw [lifted_cmacCode_secrecyLeakageRate_eq_zero hM₀_pos (codeOf c) W]
  exact hε.le

/-- Zero-confidential-rate (`R₁ = 0`) achievability for the CMAC-CM: any common rate `0 ≤ R₀`
at most `I(U, X₂, Q; Y)` yields an operationally achievable rate pair `(R₀, 0)`. -/
theorem zero_confRate_mem_operationalCMACSecrecyRegion
    {X₁ X₂ Y Y₂ Q U : Type*}
    [Finite X₁] [Finite X₂] [Finite Y] [Finite Y₂] [Finite Q] [Finite U]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀)
    (hsum : R₀ ≤ (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
      (fun ω ↦ ω.2.2.2.2.1) (cmacSingleLetterMeasure pQX₂ pU pX₁ W)).toReal) :
    (R₀, (0 : ℝ)) ∈ operationalCMACSecrecyRegion W := by
  obtain ⟨⟨q₀, x₂₀⟩, _⟩ := pQX₂.support_nonempty
  obtain ⟨u₀, _⟩ := (pU q₀).support_nonempty
  obtain ⟨x₁₀, _⟩ := (pX₁ u₀).support_nonempty
  have : Nonempty X₁ := ⟨x₁₀⟩
  have : Nonempty X₂ := ⟨x₂₀⟩
  rcases eq_or_lt_of_le hR₀ with rfl | hR₀_pos
  · exact zero_mem_operationalCMACSecrecyRegion W
  · let seq : ℕ → ℝ × ℝ := fun k ↦ ((1 - 1 / ((k : ℝ) + 2)) * R₀, 0)
    have htend_fst : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * R₀) atTop (𝓝 R₀) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun k ↦ ?_
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      have h2 := h1.mul_const R₀
      simpa using h2
    have htend : Tendsto seq atTop (𝓝 (R₀, (0 : ℝ))) :=
      htend_fst.prodMk_nhds tendsto_const_nhds
    refine (isClosed_operationalCMACSecrecyRegion W).mem_of_tendsto htend
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk_pos
    have hfrac_le : 1 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hk_pos]; linarith
    have hr_nn : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * R₀ :=
      mul_nonneg (by linarith) hR₀_pos.le
    have hr_lt : (1 - 1 / ((k : ℝ) + 2)) * R₀ <
        (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
          (fun ω ↦ ω.2.2.2.2.1) (cmacSingleLetterMeasure pQX₂ pU pX₁ W)).toReal :=
      lt_of_lt_of_le (by nlinarith) hsum
    exact strict_lt_zero_confRate_mem_operationalCMACSecrecyRegion pQX₂ pU pX₁ W hr_nn hr_lt

end PaperLib.InformationTheory
