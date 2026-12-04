module

public import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Basic

import PaperLib.InformationTheory.Entropy.MarkovChain
import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heegard–Berger Single-Letterization Converse

Weak converse and single-letterization inequality for the discrete memoryless Heegard–Berger
rate-distortion problem when decoder side information may be absent, proved under standard Lean
axioms:

- for every positive blocklength `n`, positive codebook size `M`, joint source-side-information PMF
  `pXY : PMF (X × Y)`, distortion measures `d₁`, `d₂`, and `HBBlockCode X Y Xhat₁ Xhat₂ n M`, the
  single-letter information rate-distortion function evaluated at the block code's achieved
  expected per-symbol distortions `(hbBlockDistortion1 pXY d₁ C, hbBlockDistortion2 pXY d₂ C)` is
  bounded above by `Real.log M / n`;
- for every operationally achievable rate `R` at `(D₁, D₂)` (`IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R`)
  and every `ε > 0`, `hbInfoRateDistortion pXY d₁ d₂ (D₁ + ε) (D₂ + ε) ≤ R + ε`.

## Main declarations

- `InformationTheory.hbInfoRateDistortion_le_div_log_of_blockCode`
- `InformationTheory.hbInfoRateDistortion_add_le_of_isHBAchievableRate`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Measure, finite-singleton, and time-sharing helpers -/

section Helpers

private lemma top_measurableSingletonClass (α : Type*) :
    @MeasurableSingletonClass α (⊤ : MeasurableSpace α) :=
  @MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private def piSplitAtEquiv {n : ℕ} (i : Fin n) (α : Type*) :
    α × ({j : Fin n // j ≠ i} → α) ≃ (Fin n → α) where
  toFun p j := if hj : j = i then p.1 else p.2 ⟨j, hj⟩
  invFun z := (z i, fun j ↦ z j.1)
  left_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
  right_inv z := funext fun j ↦ by
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl

private lemma piSplitAtEquiv_apply_self {n : ℕ} (i : Fin n) {α : Type*} (a : α)
    (g : {j : Fin n // j ≠ i} → α) : piSplitAtEquiv i α (a, g) i = a := by
  simp [piSplitAtEquiv]

private lemma piSplitAtEquiv_apply_of_ne {n : ℕ} (i : Fin n) {α : Type*} (a : α)
    (g : {j : Fin n // j ≠ i} → α) {j : Fin n} (hj : j ≠ i) :
    piSplitAtEquiv i α (a, g) j = g ⟨j, hj⟩ := by
  simp [piSplitAtEquiv, hj]

private lemma prod_piSplitAtEquiv {n : ℕ} (i : Fin n) {α : Type*} (f : α → ℝ≥0∞)
    (a : α) (g : {j : Fin n // j ≠ i} → α) :
    (∏ j : Fin n, f (piSplitAtEquiv i α (a, g) j)) =
      f a * ∏ j : {j : Fin n // j ≠ i}, f (g j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ f (piSplitAtEquiv i α (a, g) j))
    (Finset.mem_univ i), piSplitAtEquiv_apply_self]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [piSplitAtEquiv_apply_of_ne, esub, j.2]

private lemma pmf_map_sum_toReal {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (p.map f b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hmap : ∀ b : β, (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  have hterm : ∀ a b, (if b = f a then (p a).toReal else 0) * g b =
      if b = f a then (p a).toReal * g b else 0 := fun a b ↦ by split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finset.sum_ite_eq']

private lemma pmf_toMeasure_pi_eq_measure_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  classical
  ext s _
  rw [← s.toFinite.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [(PMF.pi p).toMeasure_apply_singleton f (measurableSet_singleton f),
    Measure.pi_singleton, PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(p i).toMeasure_apply_singleton (f i) (measurableSet_singleton (f i))]

private lemma measurable_fin_prod {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (f : Fin n → Ω → α) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω : Fin n × Ω ↦ f ω.1 ω.2) := by
  intro s hs
  have hpre : (fun ω : Fin n × Ω ↦ f ω.1 ω.2) ⁻¹' s =
      ⋃ i : Fin n, ({i} : Set (Fin n)) ×ˢ (f i ⁻¹' s) := by
    ext ⟨i, z⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hf i hs)

private lemma condEntropyRVReal_prod_uniform
    {n : ℕ} [NeZero n] {Ω α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Fin n → Ω → α) (B : Fin n → Ω → β)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) :
    let Q := (PMF.uniformFintype (Fin n)).toMeasure.prod P
    condEntropyRVReal (fun ω : Fin n × Ω ↦ A ω.1 ω.2)
      (fun ω : Fin n × Ω ↦ (ω.1, B ω.1 ω.2)) Q =
      (n : ℝ)⁻¹ * ∑ i : Fin n, condEntropyRVReal (A i) (B i) P := by
  intro Q
  set fA : Fin n × Ω → α := fun ω ↦ A ω.1 ω.2
  set fB : Fin n × Ω → Fin n × β := fun ω ↦ (ω.1, B ω.1 ω.2)
  have hfA : Measurable fA := measurable_fin_prod A hA
  have hfB : Measurable fB := measurable_fst.prodMk (measurable_fin_prod B hB)
  set ρ := Q.map fun ω ↦ (fA ω, fB ω)
  set ρi : Fin n → Measure (α × β) := fun i ↦ P.map fun z ↦ (A i z, B i z)
  have hρ_sing : ∀ (a : α) (i : Fin n) (b : β),
      ρ.real {(a, (i, b))} = (n : ℝ)⁻¹ * (ρi i).real {(a, b)} := fun a i b ↦ by
    have hpre : (fun ω : Fin n × Ω ↦ (fA ω, fB ω)) ⁻¹' {(a, (i, b))} =
        ({i} : Set (Fin n)) ×ˢ ((fun z ↦ (A i z, B i z)) ⁻¹' {(a, b)}) := by
      ext ⟨j, z⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod, fA, fB]
      constructor
      · rintro ⟨ha, rfl, hb⟩; exact ⟨rfl, ha, hb⟩
      · rintro ⟨rfl, ha, hb⟩; exact ⟨ha, rfl, hb⟩
    rw [Measure.real, Measure.map_apply (hfA.prodMk hfB) (measurableSet_singleton _), hpre,
      Measure.prod_prod, ENNReal.toReal_mul,
      (PMF.uniformFintype (Fin n)).toMeasure_apply_singleton i (measurableSet_singleton i),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Measure.map_apply ((hA i).prodMk (hB i)) (measurableSet_singleton (a, b))]
    rfl
  have hρ_snd : ∀ (i : Fin n) (b : β),
      ρ.snd.real {(i, b)} = (n : ℝ)⁻¹ * (ρi i).snd.real {b} := fun i b ↦ by
    have hpre : fB ⁻¹' {(i, b)} = ({i} : Set (Fin n)) ×ˢ (B i ⁻¹' {b}) := by
      ext ⟨j, z⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod, fB]
      constructor
      · rintro ⟨rfl, hb⟩; exact ⟨rfl, hb⟩
      · rintro ⟨rfl, hb⟩; exact ⟨rfl, hb⟩
    rw [Measure.real, Measure.snd_map_prodMk hfA hfB,
      Measure.map_apply hfB (measurableSet_singleton _), hpre, Measure.prod_prod,
      ENNReal.toReal_mul,
      (PMF.uniformFintype (Fin n)).toMeasure_apply_singleton i (measurableSet_singleton i),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Measure.snd_map_prodMk (hA i) (hB i), ← Measure.map_apply (hB i) (measurableSet_singleton b)]
    rfl
  rw [condEntropyRVReal_def, condEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [condEntropyRVReal_def, condEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hρ_sing, hρ_snd]
  by_cases h0 : (ρi i).real {(a, b)} = 0
  · rw [h0, mul_zero, zero_mul, zero_mul, mul_zero]
  · have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
    rw [mul_div_mul_left _ _ hn0]
    ring

private lemma condEntropyRVReal_comp_mutual_det
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} (_hP : IsProbabilityMeasure P)
    {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    {φ : β → γ} {ψ : γ → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hVeq : φ ∘ V = W) (hWeq : ψ ∘ W = V) :
    condEntropyRVReal U V P = condEntropyRVReal U W P := by
  refine le_antisymm ?_ ?_
  · rw [← hVeq]
    exact condEntropyRVReal_le_comp_right (P := P) hU.aemeasurable hV.aemeasurable hφ
  · rw [← hWeq]
    exact condEntropyRVReal_le_comp_right (P := P) hU.aemeasurable hW.aemeasurable hψ

private lemma measurable_blockSigma_of_eqOn
    {ι β γ : Type*} [Finite ι] [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] (b₀ : β) {S : Set ι} {f : (ι → β) → γ}
    (hf : ∀ z₁ z₂ : ι → β, Set.EqOn z₁ z₂ S → f z₁ = f z₂) :
    Measurable[TauCeti.Probability.blockSigma (fun i (z : ι → β) ↦ z i) S] f := by
  classical
  let ψ : (S → β) → (ι → β) := fun g j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else b₀
  have hcomp : f = (f ∘ ψ) ∘ (fun z (j : S) ↦ z j.1) := by
    funext z
    exact hf z (ψ (fun j : S ↦ z j.1)) fun j hj ↦ by simp [ψ, hj]
  rw [hcomp]
  have hm : Measurable (f ∘ ψ) := measurable_of_finite_singleton (f ∘ ψ)
  have hblk : Measurable[TauCeti.Probability.blockSigma (fun i (z : ι → β) ↦ z i) S]
      (fun z (j : S) ↦ z j.1) := by
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact comap_measurable _
  exact hm.comp hblk

private lemma measurableSet_blockSigma_of_eqOn
    {ι β : Type*} [Finite ι] [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    (b₀ : β) {S : Set ι} {A : Set (ι → β)}
    (hA : ∀ z₁ z₂ : ι → β, Set.EqOn z₁ z₂ S → (z₁ ∈ A ↔ z₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun i (z : ι → β) ↦ z i) S] A := by
  classical
  let ind : (ι → β) → Bool := fun z ↦ decide (z ∈ A)
  have hind : Measurable[TauCeti.Probability.blockSigma (fun i (z : ι → β) ↦ z i) S] ind :=
    measurable_blockSigma_of_eqOn b₀ fun z₁ z₂ heq ↦ by simp [ind, hA z₁ z₂ heq]
  have hpre : ind ⁻¹' {true} = A := by ext z; simp [ind]
  rw [← hpre]
  exact hind (measurableSet_singleton true)

private lemma condMutualInfoRVReal_eq_zero_of_disjoint_blocks
    {n : ℕ} {β α₁ α₂ γ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype γ]
    [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace β]
    {P : Measure (Fin n → β)} (hP : IsProbabilityMeasure P)
    (hZ_indep : iIndepFun (fun j (z : Fin n → β) ↦ z j) P)
    {S₁ S₂ : Set (Fin n)} (hdisj : Disjoint S₁ S₂)
    {U : (Fin n → β) → α₁} {V : (Fin n → β) → α₂} {W : (Fin n → β) → γ}
    (hUm : Measurable[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₁] U)
    (hVm : Measurable[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₂] V)
    (hWm : Measurable W)
    (E₁ E₂ : γ → Set (Fin n → β))
    (hE₁ : ∀ w, MeasurableSet[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₁] (E₁ w))
    (hE₂ : ∀ w, MeasurableSet[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₂] (E₂ w))
    (hW : ∀ w, W ⁻¹' {w} = E₁ w ∩ E₂ w) :
    condMutualInfoRVReal U V W P = 0 := by
  let Z : Fin n → (Fin n → β) → β := fun j z ↦ z j
  have hZ_meas : ∀ j : Fin n, Measurable (Z j) := fun j ↦ measurable_pi_apply j
  have hm₁ : TauCeti.Probability.blockSigma Z S₁ ≤ (inferInstance : MeasurableSpace (Fin n → β)) :=
    TauCeti.Probability.blockSigma_le (Z := Z) S₁ fun j _ ↦ hZ_meas j
  have hm₂ : TauCeti.Probability.blockSigma Z S₂ ≤ (inferInstance : MeasurableSpace (Fin n → β)) :=
    TauCeti.Probability.blockSigma_le (Z := Z) S₂ fun j _ ↦ hZ_meas j
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep hZ_meas hdisj
  have hU : Measurable U := hUm.mono hm₁ le_rfl
  have hV : Measurable V := hVm.mono hm₂ le_rfl
  rw [condMutualInfoRVReal_eq_zero_iff hU.aemeasurable hV.aemeasurable hWm.aemeasurable]
  intro a b w
  have hind_real : ∀ s t, MeasurableSet[TauCeti.Probability.blockSigma Z S₁] s →
      MeasurableSet[TauCeti.Probability.blockSigma Z S₂] t →
      P.real (s ∩ t) = P.real s * P.real t := fun s t hs ht ↦ by
    rw [Measure.real, Measure.real, Measure.real,
      (Indep_iff _ _ P).mp hind s t hs ht, ENNReal.toReal_mul]
  have hUa : MeasurableSet[TauCeti.Probability.blockSigma Z S₁] (U ⁻¹' {a}) :=
    hUm (measurableSet_singleton a)
  have hVb : MeasurableSet[TauCeti.Probability.blockSigma Z S₂] (V ⁻¹' {b}) :=
    hVm (measurableSet_singleton b)
  have h1 : U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {w}) =
      (U ⁻¹' {a} ∩ E₁ w) ∩ (V ⁻¹' {b} ∩ E₂ w) := by
    rw [hW w]; ext z; simp only [Set.mem_inter_iff]; tauto
  have h2 : U ⁻¹' {a} ∩ W ⁻¹' {w} = (U ⁻¹' {a} ∩ E₁ w) ∩ E₂ w := by
    rw [hW w, Set.inter_assoc]
  have h3 : V ⁻¹' {b} ∩ W ⁻¹' {w} = E₁ w ∩ (V ⁻¹' {b} ∩ E₂ w) := by
    rw [hW w]; ext z; simp only [Set.mem_inter_iff]; tauto
  rw [h1, h2, h3, hW w,
    hind_real _ _ (hUa.inter (hE₁ w)) (hVb.inter (hE₂ w)),
    hind_real _ _ (hE₁ w) (hE₂ w),
    hind_real _ _ (hUa.inter (hE₁ w)) (hE₂ w),
    hind_real _ _ (hE₁ w) (hVb.inter (hE₂ w))]
  ring

end Helpers

/-! ### Block code single-letterization construction -/

section SingleLetterization

private def blockT {X Y Xhat₁ Xhat₂ : Type*} {n M : ℕ}
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) (z : Fin n → X × Y) : Fin M :=
  C.encoder fun j ↦ (z j).1

private def truncY {Y : Type*} {n : ℕ} (y₀ : Y) (k : ℕ) (y : Fin n → Y) : Fin n → Y :=
  fun j ↦ if j.val < k then y j else y₀

private def suffixY {Y : Type*} {n : ℕ} (y₀ : Y) (i : Fin n) (y : Fin n → Y) : Fin n → Y :=
  fun j ↦ if i.val < j.val then y j else y₀

private def recombineY {Y : Type*} {n : ℕ} (i : Fin n) (yp : Fin n → Y) (yi : Y)
    (ys : Fin n → Y) : Fin n → Y :=
  fun j ↦ if j.val < i.val then yp j else if j = i then yi else ys j

private lemma recombineY_truncY_suffixY {Y : Type*} {n : ℕ} (y₀ : Y) (i : Fin n)
    (y : Fin n → Y) :
    recombineY i (truncY y₀ i.val y) (y i) (suffixY y₀ i y) = y := by
  funext j
  dsimp only [recombineY, truncY, suffixY]
  split_ifs with h1 h2 _
  · rfl
  · subst h2; rfl
  · rfl
  · exact False.elim (h2 (Fin.ext (by omega)))

private def sufS (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ k ≤ j.val

private def coordZ {X Y : Type*} {n : ℕ} (j : Fin n) (z : Fin n → X × Y) : X × Y := z j

private def coordX {X Y : Type*} {n : ℕ} (j : Fin n) (z : Fin n → X × Y) : X := (z j).1

private def coordY {X Y : Type*} {n : ℕ} (j : Fin n) (z : Fin n → X × Y) : Y := (z j).2

private def xSuffix {X Y : Type*} (n k : ℕ) (z : Fin n → X × Y) : ↥(sufS n k) → X :=
  coordBlock coordX (sufS n k) z

private def wChan {X Y Xhat₁ Xhat₂ : Type*} {n M : ℕ} (y₀ : Y)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) (i : Fin n) (z : Fin n → X × Y) :
    Fin M × (Fin n → Y) :=
  (blockT C z, truncY y₀ i.val fun j ↦ (z j).2)

private def uChan {X Y : Type*} {n : ℕ} (y₀ : Y) (i : Fin n) (z : Fin n → X × Y) :
    Fin n → Y :=
  suffixY y₀ i fun j ↦ (z j).2

private def phiVal {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {n M : ℕ} (y₀ : Y) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    (P_n : Measure (Fin n → X × Y)) (k : ℕ) : ℝ :=
  condEntropyRVReal (xSuffix n k) (fun z ↦ (blockT C z, truncY y₀ k fun j ↦ (z j).2)) P_n

private lemma markovChain_cond_Y_i
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} (x₀ : X) (y₀ : Y)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    (P_n : Measure (Fin n → X × Y)) (hP : IsProbabilityMeasure P_n)
    (hZ_indep : iIndepFun (coordZ (X := X) (Y := Y) (n := n)) P_n) (i : Fin n) :
    condMutualInfoRVReal (xSuffix (X := X) (Y := Y) n (i.val + 1)) (coordY i)
      (fun z ↦ (coordX i z, wChan y₀ C i z)) P_n = 0 := by
  let S₁ : Set (Fin n) := {j : Fin n | j ≠ i}
  let S₂ : Set (Fin n) := {i}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_singleton_right.mpr fun h ↦ h rfl
  have hU_m : Measurable[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₁]
      (xSuffix (X := X) (Y := Y) n (i.val + 1)) :=
    measurable_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ by
      funext ⟨j, hj⟩
      have hj_lt : i.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hj_ne : j ≠ i := fun h ↦ by subst h; omega
      exact congrArg Prod.fst (heq hj_ne)
  have hV_m : Measurable[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₂]
      (coordY (X := X) (Y := Y) i) :=
    measurable_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ congrArg Prod.snd (heq rfl)
  let E₁ : X × (Fin M × (Fin n → Y)) → Set (Fin n → X × Y) := fun (x, (t, yp)) ↦
    {z | truncY y₀ i.val (fun j ↦ (z j).2) = yp ∧
      C.encoder (fun j ↦ if j = i then x else (z j).1) = t}
  let E₂ : X × (Fin M × (Fin n → Y)) → Set (Fin n → X × Y) := fun (x, _) ↦
    {z | (z i).1 = x}
  have hE₁ : ∀ w, MeasurableSet[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₁] (E₁ w) := by
    rintro ⟨x, t, yp⟩
    refine measurableSet_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ ?_
    have htr : truncY y₀ i.val (fun j ↦ (z₁ j).2) = truncY y₀ i.val (fun j ↦ (z₂ j).2) := by
      funext j
      dsimp only [truncY]
      split_ifs with hlt
      · have hne : j ≠ i := fun h ↦ by subst h; omega
        exact congrArg Prod.snd (heq hne)
      · rfl
    have henc : (fun j ↦ if j = i then x else (z₁ j).1) =
        (fun j ↦ if j = i then x else (z₂ j).1) := by
      funext j
      split_ifs with hji
      · rfl
      · exact congrArg Prod.fst (heq hji)
    simp only [E₁, Set.mem_ofPred_eq, htr, henc]
  have hE₂ : ∀ w, MeasurableSet[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₂] (E₂ w) := by
    rintro ⟨x, _⟩
    refine measurableSet_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ ?_
    simp only [E₂, Set.mem_ofPred_eq, congrArg Prod.fst (heq rfl)]
  have hW : ∀ w, (fun z ↦ (coordX i z, wChan y₀ C i z)) ⁻¹' {w} = E₁ w ∩ E₂ w := by
    rintro ⟨x, t, yp⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Prod.mk.injEq, coordX, wChan, blockT, E₁, E₂]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨⟨rfl, ?_⟩, rfl⟩
      congr 1; funext j; split_ifs with hji <;> simp [hji]
    · rintro ⟨⟨hyp, henc⟩, hx⟩
      have hfun : (fun j ↦ (z j).1) = (fun j ↦ if j = i then x else (z j).1) := by
        funext j; split_ifs with hji <;> [rw [hji, hx]; rfl]
      refine ⟨hx, ?_, hyp⟩
      rw [hfun, henc]
  exact condMutualInfoRVReal_eq_zero_of_disjoint_blocks hP hZ_indep hdisj hU_m hV_m
    (measurable_of_finite_singleton _) E₁ E₂ hE₁ hE₂ hW

private lemma markovChain_cond_X_i
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} (x₀ : X) (y₀ : Y)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    (P_n : Measure (Fin n → X × Y)) (hP : IsProbabilityMeasure P_n)
    (hZ_indep : iIndepFun (coordZ (X := X) (Y := Y) (n := n)) P_n) (i : Fin n) :
    condMutualInfoRVReal (coordX i) (uChan y₀ i)
      (fun z ↦ ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z)) P_n = 0 := by
  let S₁ : Set (Fin n) := {j : Fin n | j.val ≤ i.val}
  let S₂ : Set (Fin n) := {j : Fin n | i.val < j.val}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [S₁, S₂, Set.mem_ofPred_eq] at h1 h2; omega
  have hU_m : Measurable[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₁]
      (coordX (X := X) (Y := Y) i) :=
    measurable_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦
      congrArg Prod.fst (heq (le_refl i.val))
  have hV_m : Measurable[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₂]
      (uChan (X := X) (Y := Y) y₀ i) :=
    measurable_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ by
      funext j
      dsimp only [uChan, suffixY]
      split_ifs with hlt
      · exact congrArg Prod.snd (heq hlt)
      · rfl
  let E₁ : (Y × (Fin M × (Fin n → Y))) × (∀ j : ↥(sufS n (i.val + 1)), X) →
      Set (Fin n → X × Y) := fun ((y, (t, yp)), xgt) ↦
    {z | (z i).2 = y ∧ truncY y₀ i.val (fun j ↦ (z j).2) = yp ∧
      C.encoder (fun j ↦ if hle : j.val ≤ i.val then (z j).1 else
        xgt ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩) = t}
  let E₂ : (Y × (Fin M × (Fin n → Y))) × (∀ j : ↥(sufS n (i.val + 1)), X) →
      Set (Fin n → X × Y) := fun (_, xgt) ↦ {z | xSuffix n (i.val + 1) z = xgt}
  have hE₁ : ∀ w, MeasurableSet[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₁] (E₁ w) := by
    rintro ⟨⟨y, t, yp⟩, xgt⟩
    refine measurableSet_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ ?_
    have hy : (z₁ i).2 = y ↔ (z₂ i).2 = y := by
      rw [congrArg Prod.snd (heq (le_refl i.val))]
    have htr : truncY y₀ i.val (fun j ↦ (z₁ j).2) =
        truncY y₀ i.val (fun j ↦ (z₂ j).2) := by
      funext j
      dsimp only [truncY]
      split_ifs with hlt
      · exact congrArg Prod.snd (heq (Nat.le_of_lt hlt))
      · rfl
    have henc : (fun j : Fin n ↦ if hle : j.val ≤ i.val then (z₁ j).1 else
          xgt ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩) =
        (fun j : Fin n ↦ if hle : j.val ≤ i.val then (z₂ j).1 else
          xgt ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩) := by
      funext j
      split_ifs with hle
      · exact congrArg Prod.fst (heq hle)
      · rfl
    simp only [E₁, Set.mem_ofPred_eq, hy, htr, henc]
  have hE₂ : ∀ w, MeasurableSet[TauCeti.Probability.blockSigma (fun j z ↦ z j) S₂] (E₂ w) := by
    rintro ⟨⟨y, t, yp⟩, xgt⟩
    refine measurableSet_blockSigma_of_eqOn (x₀, y₀) fun z₁ z₂ heq ↦ ?_
    have hxgt : xSuffix n (i.val + 1) z₁ = xSuffix n (i.val + 1) z₂ := by
      funext ⟨j, hj⟩
      have hj_lt : i.val < j.val := by have := (Finset.mem_filter.mp hj).2; omega
      exact congrArg Prod.fst (heq hj_lt)
    simp only [E₂, Set.mem_ofPred_eq, hxgt]
  have hW : ∀ w, (fun z ↦ ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z)) ⁻¹' {w} =
      E₁ w ∩ E₂ w := by
    rintro ⟨⟨y, t, yp⟩, xgt⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Prod.mk.injEq, coordY, wChan, blockT, E₁, E₂]
    constructor
    · rintro ⟨⟨hy, rfl, rfl⟩, rfl⟩
      refine ⟨⟨hy, rfl, ?_⟩, rfl⟩
      congr 1; funext j; split_ifs with hle <;> rfl
    · rintro ⟨⟨hy, hyp, henc⟩, hxgt⟩
      have hfun : (fun j : Fin n ↦ (z j).1) = (fun j : Fin n ↦ if hle : j.val ≤ i.val then
          (z j).1 else xgt ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩) := by
        funext j
        split_ifs with hle
        · rfl
        · exact congrFun hxgt ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩
      refine ⟨⟨hy, ?_, hyp⟩, hxgt⟩
      rw [hfun, henc]
  exact condMutualInfoRVReal_eq_zero_of_disjoint_blocks hP hZ_indep hdisj hU_m hV_m
    (measurable_of_finite_singleton _) E₁ E₂ hE₁ hE₂ hW

private lemma phiVal_eq_add
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} (y₀ : Y) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    (P_n : Measure (Fin n → X × Y)) (_hP : IsProbabilityMeasure P_n) (i : Fin n) :
    phiVal y₀ C P_n i.val =
      condEntropyRVReal (coordX i) (wChan y₀ C i) P_n +
        condEntropyRVReal (xSuffix n (i.val + 1)) (fun z ↦ (coordX i z, wChan y₀ C i z)) P_n := by
  let eSplit : (∀ j : ↥(sufS n i.val), X) ≃ᵐ (X × ∀ j : ↥(sufS n (i.val + 1)), X) :=
    { toEquiv :=
        { toFun := fun f ↦
            (f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩,
             fun j ↦ f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1,
               Nat.le_of_succ_le (Finset.mem_filter.mp j.2).2⟩⟩)
          invFun := fun p j ↦
            if hj : j.1 = i then p.1
            else p.2 ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, by
              have hle := (Finset.mem_filter.mp j.2).2
              have hne : j.1.val ≠ i.val := fun h ↦ hj (Fin.ext h)
              omega⟩⟩
          left_inv := fun f ↦ by
            ext ⟨j, hj⟩
            dsimp only
            split_ifs with hji
            · subst hji; rfl
            · rfl
          right_inv := fun ⟨x, g⟩ ↦ by
            refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ ?_)
            have hj_le := (Finset.mem_filter.mp hj).2
            have hne : j ≠ i := fun h ↦ by subst h; omega
            simp [hne] }
      measurable_toFun := measurable_of_finite_singleton _
      measurable_invFun := measurable_of_finite_singleton _ }
  have hcomp : eSplit ∘ (xSuffix (X := X) (Y := Y) n i.val) =
      fun z ↦ (coordX i z, xSuffix n (i.val + 1) z) := rfl
  have hXi_m : Measurable (coordX (X := X) (Y := Y) i) := measurable_of_finite_singleton _
  have hXgt_succ_m : Measurable (xSuffix (X := X) (Y := Y) n (i.val + 1)) :=
    measurable_of_finite_singleton _
  have hWi_m : Measurable (wChan y₀ C i) := measurable_of_finite_singleton _
  have h1 : phiVal y₀ C P_n i.val =
      condEntropyRVReal (fun z ↦ (coordX i z, xSuffix n (i.val + 1) z)) (wChan y₀ C i) P_n := by
    dsimp only [phiVal]
    rw [← hcomp]
    exact (condEntropyRVReal_comp_equiv_left eSplit
      (measurable_of_finite_singleton _).aemeasurable hWi_m.aemeasurable).symm
  rw [h1, condEntropyRVReal_prod_left hXi_m.aemeasurable hXgt_succ_m.aemeasurable
    hWi_m.aemeasurable]
  have hassoc : shannonEntropyRVReal
        (fun z ↦ ((coordX i z, xSuffix n (i.val + 1) z), wChan y₀ C i z)) P_n =
      shannonEntropyRVReal
        (fun z ↦ ((xSuffix n (i.val + 1) z, coordX i z), wChan y₀ C i z)) P_n := by
    let eSw := (@MeasurableEquiv.prodComm X (↥(sufS n (i.val + 1)) → X) _ _).prodCongr
      (MeasurableEquiv.refl (Fin M × (Fin n → Y)))
    change _ = shannonEntropyRVReal
      (eSw ∘ fun z ↦ ((coordX i z, xSuffix n (i.val + 1) z), wChan y₀ C i z)) P_n
    exact (shannonEntropyRVReal_comp_equiv eSw
      ((hXi_m.prodMk hXgt_succ_m).prodMk hWi_m).aemeasurable).symm
  linarith [shannonEntropyRVReal_prod_eq_right (P := P_n) (hXi_m.prodMk hXgt_succ_m).aemeasurable
      hWi_m.aemeasurable,
    shannonEntropyRVReal_prod_eq_right (P := P_n) (hXgt_succ_m.prodMk hXi_m).aemeasurable
      hWi_m.aemeasurable,
    shannonEntropyRVReal_prod_eq_right (P := P_n) hXi_m.aemeasurable hWi_m.aemeasurable,
    shannonEntropyRVReal_prod_eq_right (P := P_n) hXgt_succ_m.aemeasurable hWi_m.aemeasurable,
    condEntropyRVReal_prod_left (P := P_n) hXi_m.aemeasurable hXgt_succ_m.aemeasurable
      hWi_m.aemeasurable,
    condEntropyRVReal_prod_left (P := P_n) hXgt_succ_m.aemeasurable hXi_m.aemeasurable
      hWi_m.aemeasurable]

private lemma phiVal_succ_eq
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} (y₀ : Y) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    (P_n : Measure (Fin n → X × Y)) (hP : IsProbabilityMeasure P_n) (i : Fin n) :
    phiVal y₀ C P_n (i.val + 1) =
      condEntropyRVReal (xSuffix n (i.val + 1)) (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n := by
  dsimp only [phiVal]
  let φ₁ : Fin M × (Fin n → Y) → Y × (Fin M × (Fin n → Y)) :=
    fun (t, y) ↦ (y i, (t, fun j ↦ if j.val < i.val then y j else y₀))
  let φ₂ : Y × (Fin M × (Fin n → Y)) → Fin M × (Fin n → Y) :=
    fun (yi, (t, yp)) ↦ (t, fun j ↦ if j = i then yi else yp j)
  have hφ₁_eq : φ₁ ∘ (fun z ↦ (blockT C z, truncY y₀ (i.val + 1) fun j ↦ (z j).2)) =
      fun z ↦ (coordY i z, wChan y₀ C i z) := by
    funext z
    simp only [Function.comp_apply, φ₁, coordY, wChan]
    refine Prod.ext (by simp [truncY]) (Prod.ext rfl (funext fun j ↦ ?_))
    dsimp only [truncY]
    by_cases h : j.val < i.val
    · simp [h, Nat.lt_succ_of_lt h]
    · simp [h]
  have hφ₂_eq : φ₂ ∘ (fun z ↦ (coordY i z, wChan y₀ C i z)) =
      fun z ↦ (blockT C z, truncY y₀ (i.val + 1) fun j ↦ (z j).2) := by
    funext z
    simp only [Function.comp_apply, φ₂, coordY, wChan]
    refine Prod.ext rfl (funext fun j ↦ ?_)
    dsimp only [truncY]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hji, hiff]
  exact condEntropyRVReal_comp_mutual_det hP (measurable_of_finite_singleton _)
    (measurable_of_finite_singleton _) (measurable_of_finite_singleton _)
    (measurable_of_finite_singleton φ₁) (measurable_of_finite_singleton φ₂) hφ₁_eq hφ₂_eq

private lemma single_letter_step_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} (x₀ : X) (y₀ : Y)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    (P_n : Measure (Fin n → X × Y)) (hP : IsProbabilityMeasure P_n)
    (hZ_indep : iIndepFun (coordZ (X := X) (Y := Y) (n := n)) P_n) (i : Fin n) :
    (mutualInfoRV (coordX i) (wChan y₀ C i) P_n).toReal +
        condMutualInfoRVReal (coordX i) (uChan y₀ i)
          (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n ≤
      shannonEntropyRVReal (coordX i) P_n + phiVal y₀ C P_n (i.val + 1) -
        phiVal y₀ C P_n i.val := by
  have hXi_m : Measurable (coordX (X := X) (Y := Y) i) := measurable_of_finite_singleton _
  have hYi_m : Measurable (coordY (X := X) (Y := Y) i) := measurable_of_finite_singleton _
  have hWi_m : Measurable (wChan y₀ C i) := measurable_of_finite_singleton _
  have hUi_m : Measurable (uChan (X := X) (Y := Y) y₀ i) := measurable_of_finite_singleton _
  have hYiWi_m : Measurable (fun z ↦ (coordY i z, wChan y₀ C i z)) := hYi_m.prodMk hWi_m
  have hXgt_succ_m : Measurable (xSuffix (X := X) (Y := Y) n (i.val + 1)) :=
    measurable_of_finite_singleton _
  have hMI : (mutualInfoRV (coordX i) (wChan y₀ C i) P_n).toReal =
      shannonEntropyRVReal (coordX i) P_n - condEntropyRVReal (coordX i) (wChan y₀ C i) P_n :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P_n) hXi_m.aemeasurable hWi_m.aemeasurable
  have hMC1 := markovChain_cond_Y_i x₀ y₀ C P_n hP hZ_indep i
  have hMC2 := markovChain_cond_X_i x₀ y₀ C P_n hP hZ_indep i
  have hΦ_i := phiVal_eq_add y₀ C P_n hP i
  have hΦ_succ := phiVal_succ_eq y₀ C P_n hP i
  have hdrop1 :
      condEntropyRVReal (xSuffix n (i.val + 1)) (fun z ↦ (coordX i z, wChan y₀ C i z)) P_n =
      condEntropyRVReal (xSuffix n (i.val + 1))
        (fun z ↦ (coordY i z, (coordX i z, wChan y₀ C i z))) P_n := by
    have hc := condMutualInfoRVReal_eq_cond_sub (P := P_n) hXgt_succ_m.aemeasurable
      hYi_m.aemeasurable (hXi_m.prodMk hWi_m).aemeasurable
    linarith [hMC1, hc]
  have hswap_cond :
      condEntropyRVReal (xSuffix n (i.val + 1))
          (fun z ↦ (coordY i z, (coordX i z, wChan y₀ C i z))) P_n =
        condEntropyRVReal (xSuffix n (i.val + 1))
          (fun z ↦ (coordX i z, (coordY i z, wChan y₀ C i z))) P_n := by
    let eC : Y × (X × (Fin M × (Fin n → Y))) ≃ᵐ X × (Y × (Fin M × (Fin n → Y))) :=
      { toEquiv :=
          { toFun := fun (y, x, w) ↦ (x, y, w)
            invFun := fun (x, y, w) ↦ (y, x, w)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        measurable_toFun := measurable_of_finite_singleton _
        measurable_invFun := measurable_of_finite_singleton _ }
    have heq : eC ∘ (fun z ↦ (coordY i z, (coordX i z, wChan y₀ C i z))) =
        fun z ↦ (coordX i z, (coordY i z, wChan y₀ C i z)) := rfl
    rw [← heq]
    exact (condEntropyRVReal_comp_equiv_right eC hXgt_succ_m.aemeasurable
      (hYi_m.prodMk (hXi_m.prodMk hWi_m)).aemeasurable).symm
  have hI_symm :
      condEntropyRVReal (xSuffix n (i.val + 1)) (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n -
        condEntropyRVReal (xSuffix n (i.val + 1))
          (fun z ↦ (coordX i z, (coordY i z, wChan y₀ C i z))) P_n =
      condEntropyRVReal (coordX i) (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n -
        condEntropyRVReal (coordX i)
          (fun z ↦ (xSuffix n (i.val + 1) z, (coordY i z, wChan y₀ C i z))) P_n := by
    have h1 := condMutualInfoRVReal_eq_cond_sub (P := P_n) hXgt_succ_m.aemeasurable
      hXi_m.aemeasurable hYiWi_m.aemeasurable
    have h2 := condMutualInfoRVReal_eq_cond_sub (P := P_n) hXi_m.aemeasurable
      hXgt_succ_m.aemeasurable hYiWi_m.aemeasurable
    have h3 := condMutualInfoRVReal_comm (P := P_n) hXgt_succ_m.aemeasurable
      hXi_m.aemeasurable hYiWi_m.aemeasurable
    linarith
  have hdrop2 :
      condEntropyRVReal (coordX i)
          (fun z ↦ (xSuffix n (i.val + 1) z, (coordY i z, wChan y₀ C i z))) P_n =
        condEntropyRVReal (coordX i)
          (fun z ↦ (uChan y₀ i z,
            ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z))) P_n := by
    let eR : (Y × (Fin M × (Fin n → Y))) × (↥(sufS n (i.val + 1)) → X) ≃ᵐ
        (↥(sufS n (i.val + 1)) → X) × (Y × (Fin M × (Fin n → Y))) :=
      MeasurableEquiv.prodComm
    have heq1 : condEntropyRVReal (coordX i)
          (fun z ↦ (xSuffix n (i.val + 1) z, (coordY i z, wChan y₀ C i z))) P_n =
        condEntropyRVReal (coordX i)
          (fun z ↦ ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z)) P_n := by
      have hcomp : eR ∘ (fun z ↦ ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z)) =
          fun z ↦ (xSuffix n (i.val + 1) z, (coordY i z, wChan y₀ C i z)) := rfl
      rw [← hcomp]
      exact condEntropyRVReal_comp_equiv_right eR hXi_m.aemeasurable
        (hYiWi_m.prodMk hXgt_succ_m).aemeasurable
    have hc := condMutualInfoRVReal_eq_cond_sub (P := P_n) hXi_m.aemeasurable hUi_m.aemeasurable
      (hYiWi_m.prodMk hXgt_succ_m).aemeasurable
    linarith [hMC2, hc, heq1]
  have hdri :
      condEntropyRVReal (coordX i)
          (fun z ↦ (uChan y₀ i z, ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z))) P_n ≤
        condEntropyRVReal (coordX i)
          (fun z ↦ (uChan y₀ i z, (coordY i z, wChan y₀ C i z))) P_n := by
    let π : (Fin n → Y) × ((Y × (Fin M × (Fin n → Y))) × (↥(sufS n (i.val + 1)) → X)) →
        (Fin n → Y) × (Y × (Fin M × (Fin n → Y))) := fun (u, (yw, _)) ↦ (u, yw)
    have hcomp : π ∘ (fun z ↦
        (uChan y₀ i z, ((coordY i z, wChan y₀ C i z), xSuffix n (i.val + 1) z))) =
        fun z ↦ (uChan y₀ i z, (coordY i z, wChan y₀ C i z)) := rfl
    rw [← hcomp]
    exact condEntropyRVReal_le_comp_right (P := P_n) hXi_m.aemeasurable
      (hUi_m.prodMk (hYiWi_m.prodMk hXgt_succ_m)).aemeasurable (measurable_of_finite_singleton π)
  have hCMI := condMutualInfoRVReal_eq_cond_sub (P := P_n) hXi_m.aemeasurable hUi_m.aemeasurable
    hYiWi_m.aemeasurable
  linarith

private lemma single_letter_rate_bound_measurable
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ}
    (pXY : PMF (X × Y)) (x₀ : X) (y₀ : Y)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    let P_n : Measure (Fin n → X × Y) := (PMF.pi fun _ : Fin n ↦ pXY).toMeasure
    ∑ i : Fin n,
      ((mutualInfoRV (coordX i) (wChan y₀ C i) P_n).toReal +
        condMutualInfoRVReal (coordX i) (uChan y₀ i)
          (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n) ≤
      Real.log (M : ℝ) := by
  intro P_n
  have hPn_eq : P_n = Measure.pi (fun _ : Fin n ↦ pXY.toMeasure) :=
    pmf_toMeasure_pi_eq_measure_pi (fun _ : Fin n ↦ pXY)
  have hZ_indep : iIndepFun (coordZ (X := X) (Y := Y) (n := n)) P_n := by
    rw [hPn_eq]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hsum_le :
      ∑ i : Fin n,
          ((mutualInfoRV (coordX i) (wChan y₀ C i) P_n).toReal +
            condMutualInfoRVReal (coordX i) (uChan y₀ i)
              (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n) ≤
        (∑ i : Fin n, shannonEntropyRVReal (coordX i) P_n) +
          (phiVal y₀ C P_n n - phiVal y₀ C P_n 0) := by
    calc
      ∑ i : Fin n,
          ((mutualInfoRV (coordX i) (wChan y₀ C i) P_n).toReal +
            condMutualInfoRVReal (coordX i) (uChan y₀ i)
              (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n)
        ≤ ∑ i : Fin n, (shannonEntropyRVReal (coordX i) P_n +
            phiVal y₀ C P_n (i.val + 1) - phiVal y₀ C P_n i.val) :=
            Finset.sum_le_sum fun i _ ↦ single_letter_step_le x₀ y₀ C P_n inferInstance hZ_indep i
      _ = (∑ i : Fin n, shannonEntropyRVReal (coordX i) P_n) +
            ∑ i : Fin n, (phiVal y₀ C P_n (i.val + 1) - phiVal y₀ C P_n i.val) := by
          simp_rw [add_sub_assoc, Finset.sum_add_distrib]
      _ = (∑ i : Fin n, shannonEntropyRVReal (coordX i) P_n) +
            (phiVal y₀ C P_n n - phiVal y₀ C P_n 0) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ phiVal y₀ C P_n (k + 1) - phiVal y₀ C P_n k) n,
            Finset.sum_range_sub (phiVal y₀ C P_n) n]
  have hΦn : phiVal y₀ C P_n n = 0 := by
    have hS : sufS n n = ∅ := by ext j; simp [sufS]
    have huniq : Subsingleton (∀ j : ↥(sufS n n), X) := by
      refine ⟨fun a b ↦ funext fun ⟨j, hj⟩ ↦ ?_⟩
      rw [hS] at hj
      exact False.elim (Finset.notMem_empty j hj)
    let c : ∀ j : ↥(sufS n n), X := fun ⟨j, hj⟩ ↦ False.elim (Finset.notMem_empty j (hS ▸ hj))
    have hconst : xSuffix (X := X) (Y := Y) n n = fun _ ↦ c :=
      funext fun _ ↦ Subsingleton.elim _ _
    dsimp only [phiVal]
    rw [hconst]
    exact condEntropyRVReal_const_left c (measurable_of_finite_singleton _).aemeasurable
  have hΦ0 : phiVal y₀ C P_n 0 =
      condEntropyRVReal (fun z j ↦ coordX j z) (blockT C) P_n := by
    let e0 : (∀ j : ↥(sufS n 0), X) ≃ᵐ (Fin n → X) :=
      { toEquiv :=
          { toFun := fun f j ↦ f ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.zero_le _⟩⟩
            invFun := fun g j ↦ g j.1
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        measurable_toFun := measurable_of_finite_singleton _
        measurable_invFun := measurable_of_finite_singleton _ }
    have hcompX : e0 ∘ (xSuffix (X := X) (Y := Y) n 0) = fun z j ↦ coordX j z := rfl
    dsimp only [phiVal]
    rw [← hcompX, condEntropyRVReal_comp_equiv_left e0
      (measurable_of_finite_singleton _).aemeasurable
      (measurable_of_finite_singleton _).aemeasurable]
    have htr0 : ∀ z : Fin n → X × Y, truncY y₀ 0 (fun j ↦ (z j).2) = fun _ ↦ y₀ := fun z ↦ by
      funext j; simp [truncY]
    simp_rw [htr0]
    exact condEntropyRVReal_comp_mutual_det inferInstance (measurable_of_finite_singleton _)
      (measurable_of_finite_singleton _) (measurable_of_finite_singleton _)
      (measurable_of_finite_singleton (Prod.fst : Fin M × (Fin n → Y) → Fin M))
      (measurable_of_finite_singleton (fun t : Fin M ↦ (t, fun _ : Fin n ↦ y₀)))
      rfl rfl
  have hsumX : ∑ i : Fin n, shannonEntropyRVReal (coordX i) P_n =
      shannonEntropyRVReal (fun z j ↦ coordX j z) P_n := by
    have hindX : iIndepFun (coordX (X := X) (Y := Y) (n := n)) P_n :=
      hZ_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
    let T : Fin n → Finset (Fin n) := fun r ↦ {r}
    have hind_blk : iIndepFun (fun r : Fin n ↦ coordBlock (coordX (X := X) (Y := Y)) (T r))
        P_n := by
      have hcomp : (fun r : Fin n ↦ coordBlock (coordX (X := X) (Y := Y)) (T r)) =
          fun r z (_ : T r) ↦ coordX r z := by
        funext r z ⟨j, hj⟩
        obtain rfl := Finset.mem_singleton.mp hj
        rfl
      rw [hcomp]
      exact hindX.comp (fun r x (_ : T r) ↦ x) fun _ ↦ measurable_of_finite_singleton _
    rw [shannonEntropyRVReal_eq_sum_of_iIndepFun (fun i ↦ measurable_of_finite_singleton _) T
      (fun i j hij ↦ Finset.disjoint_singleton.mpr hij) (by ext i; simp [T]) hind_blk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let eR : (∀ j : ↥({r} : Finset (Fin n)), X) ≃ᵐ X :=
      { toEquiv :=
          { toFun := fun f ↦ f ⟨r, Finset.mem_singleton_self r⟩
            invFun := fun x _ ↦ x
            left_inv := fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
            right_inv := fun _ ↦ rfl }
        measurable_toFun := measurable_of_finite_singleton _
        measurable_invFun := measurable_of_finite_singleton _ }
    have hcomp : eR ∘ coordBlock (coordX (X := X) (Y := Y)) (T r) = coordX r := rfl
    rw [← hcomp, shannonEntropyRVReal_comp_equiv eR (measurable_of_finite_singleton _).aemeasurable]
  have hX_m : Measurable (fun (z : Fin n → X × Y) (j : Fin n) ↦ coordX j z) :=
    measurable_of_finite_singleton _
  have hT_m : Measurable (blockT C) := measurable_of_finite_singleton _
  have hMI_T :
      shannonEntropyRVReal (fun z j ↦ coordX j z) P_n -
          condEntropyRVReal (fun z j ↦ coordX j z) (blockT C) P_n =
        shannonEntropyRVReal (blockT C) P_n := by
    have h1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P_n)
      hX_m.aemeasurable hT_m.aemeasurable
    have h2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P_n)
      hT_m.aemeasurable hX_m.aemeasurable
    have hcomm :
        (mutualInfoRV (fun z j ↦ coordX j z) (blockT C) P_n).toReal =
          (mutualInfoRV (blockT C) (fun z j ↦ coordX j z) P_n).toReal :=
      congrArg ENNReal.toReal (mutualInfoRV_comm hX_m.aemeasurable hT_m.aemeasurable)
    have hdet : condEntropyRVReal (blockT C) (fun z j ↦ coordX j z) P_n = 0 := by
      change condEntropyRVReal (C.encoder ∘ fun z j ↦ coordX j z) (fun z j ↦ coordX j z) P_n = 0
      exact condEntropyRVReal_comp_self (P := P_n)
        (measurable_of_finite_singleton _) hX_m.aemeasurable
    linarith
  have hT_le : shannonEntropyRVReal (blockT C) P_n ≤ Real.log (M : ℝ) := by
    rw [shannonEntropyRVReal_def]
    simpa [Fintype.card_fin] using shannonEntropyReal_le_log_card (P_n.map (blockT C))
  rw [hΦn, hΦ0, hsumX] at hsum_le
  linarith

private lemma hbJointPMF_timeSharing_eq
    {X Y Xhat₁ Xhat₂ : Type*} [Finite X] [Finite Y]
    {n M : ℕ} [NeZero n] (pXY : PMF (X × Y)) (y₀ : Y)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    let W' := Fin n × (Fin M × (Fin n → Y))
    let U' := Fin n → Y
    let pRest : (i : Fin n) → PMF ({j : Fin n // j ≠ i} → X × Y) :=
      fun _ ↦ PMF.pi fun _ ↦ pXY
    let κ : X → PMF (W' × U') := fun x ↦
      (PMF.uniformFintype (Fin n)).bind fun i ↦
        (pRest i).map fun zRest ↦
          let zx := piSplitAtEquiv i (X × Y) ((x, y₀), zRest)
          ((i, wChan y₀ C i zx), uChan y₀ i zx)
    let μ_prod : PMF (Fin n × (Fin n → X × Y)) :=
      (PMF.uniformFintype (Fin n)).prod (PMF.pi fun _ : Fin n ↦ pXY)
    let Φ : Fin n × (Fin n → X × Y) → (X × Y) × (W' × U') := fun (i, z) ↦
      (z i, ((i, wChan y₀ C i z), uChan y₀ i z))
    hbJointPMF pXY κ = μ_prod.map Φ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  intro W' U' pRest κ μ_prod Φ
  classical
  have hindep_y : ∀ (i : Fin n) (x : X) (y : Y) (zRest : {j : Fin n // j ≠ i} → X × Y),
      wChan y₀ C i (piSplitAtEquiv i (X × Y) ((x, y), zRest)) =
        wChan y₀ C i (piSplitAtEquiv i (X × Y) ((x, y₀), zRest)) ∧
      uChan y₀ i (piSplitAtEquiv i (X × Y) ((x, y), zRest)) =
        uChan y₀ i (piSplitAtEquiv i (X × Y) ((x, y₀), zRest)) := by
    intro i x y zRest
    constructor
    · dsimp only [wChan, blockT, truncY]
      congr 1
      · congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [piSplitAtEquiv_apply_self]
        · simp [piSplitAtEquiv_apply_of_ne, hj]
      · funext j
        dsimp only [truncY]
        split_ifs with hlt
        · have hj : j ≠ i := fun h ↦ by subst h; omega
          simp [piSplitAtEquiv_apply_of_ne, hj]
        · rfl
    · funext j
      dsimp only [uChan, suffixY]
      split_ifs with hlt
      · have hj : j ≠ i := fun h ↦ by subst h; omega
        simp [piSplitAtEquiv_apply_of_ne, hj]
      · rfl
  ext ⟨⟨x, y⟩, ⟨⟨i₀, w₀⟩, u₀⟩⟩
  symm
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₀]
  · rw [← (piSplitAtEquiv i₀ (X × Y)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x, y)]
    · rw [hbJointPMF_apply]
      dsimp only [κ]
      rw [PMF.bind_apply, tsum_eq_single i₀]
      · rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun zRest _ ↦ ?_
        have hfst : piSplitAtEquiv i₀ (X × Y) ((x, y), zRest) i₀ = (x, y) :=
          piSplitAtEquiv_apply_self i₀ (x, y) zRest
        obtain ⟨hWi_eq, hUi_eq⟩ := hindep_y i₀ x y zRest
        have hmass :
            μ_prod (i₀, piSplitAtEquiv i₀ (X × Y) ((x, y), zRest)) =
              pXY (x, y) * ((n : ℝ≥0∞)⁻¹ * pRest i₀ zRest) := by
          dsimp only [μ_prod, pRest]
          rw [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_fin, PMF.pi_apply,
            PMF.pi_apply, prod_piSplitAtEquiv i₀ pXY (x, y) zRest]
          ring
        by_cases h2 : ((i₀, w₀), u₀) =
            ((i₀, wChan y₀ C i₀ (piSplitAtEquiv i₀ (X × Y) ((x, y₀), zRest))),
             uChan y₀ i₀ (piSplitAtEquiv i₀ (X × Y) ((x, y₀), zRest)))
        · have h1 : ((x, y), ((i₀, w₀), u₀)) =
              Φ (i₀, piSplitAtEquiv i₀ (X × Y) ((x, y), zRest)) := by
            dsimp only [Φ]
            rw [hfst, hWi_eq, hUi_eq]
            exact congrArg ((x, y), ·) h2
          split_ifs <;> exact hmass
        · have h1 : ((x, y), ((i₀, w₀), u₀)) ≠
              Φ (i₀, piSplitAtEquiv i₀ (X × Y) ((x, y), zRest)) := by
            intro h
            apply h2
            dsimp only [Φ] at h
            rw [hfst, hWi_eq, hUi_eq] at h
            exact (Prod.mk.inj h).2
          split_ifs <;> first | contradiction | simp
      · intro i hi
        suffices ((pRest i).map fun zRest ↦
            let zx := piSplitAtEquiv i (X × Y) ((x, y₀), zRest)
            ((i, wChan y₀ C i zx), uChan y₀ i zx)) ((i₀, w₀), u₀) = 0 by simp [this]
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro zRest
        split_ifs with h
        · exact False.elim (hi (Prod.mk.inj (Prod.mk.inj h).1).1.symm)
        · rfl
    · intro xy' _ hxy'
      refine Finset.sum_eq_zero fun zRest _ ↦ ?_
      split_ifs with h
      · dsimp only [Φ] at h
        have h1 := (Prod.mk.inj h).1
        rw [piSplitAtEquiv_apply_self] at h1
        exact False.elim (hxy' h1.symm)
      · rfl
    · intro h
      exact False.elim (h (Finset.mem_univ (x, y)))
  · intro i _ hi
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs with h
    · dsimp only [Φ] at h
      exact False.elim (hi (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1.symm)
    · rfl
  · intro h
    exact False.elim (h (Finset.mem_univ i₀))

private lemma hbInfoRateDistortion_le_div_log_of_blockCode_le_measurable
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} [NeZero n] [NeZero M]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    {D₁ D₂ : ℝ} (hD₁ : hbBlockDistortion1 pXY d₁ C ≤ D₁)
    (hD₂ : hbBlockDistortion2 pXY d₂ C ≤ D₂) :
    hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ ≤ Real.log (M : ℝ) / (n : ℝ) := by
  let z₀ := pXY.support_nonempty.some
  let x₀ : X := z₀.1
  let y₀ : Y := z₀.2
  have hneY : Nonempty Y := ⟨y₀⟩
  let W₀ := Fin M × (Fin n → Y)
  let U₀ := Fin n → Y
  let W' := Fin n × W₀
  let U' := U₀
  let pRest : (i : Fin n) → PMF ({j : Fin n // j ≠ i} → X × Y) :=
    fun _ ↦ PMF.pi fun _ ↦ pXY
  let κ : X → PMF (W' × U') := fun x ↦
    (PMF.uniformFintype (Fin n)).bind fun i ↦
      (pRest i).map fun zRest ↦
        let zx := piSplitAtEquiv i (X × Y) ((x, y₀), zRest)
        ((i, wChan y₀ C i zx), uChan y₀ i zx)
  let g₁ : W' → Xhat₁ := fun (i, t, _) ↦ C.decoder1 t i
  let g₂ : W' → U' → Y → Xhat₂ := fun (i, t, yp) ys yi ↦
    C.decoder2 t (recombineY i yp yi ys) i
  let μ_prod : PMF (Fin n × (Fin n → X × Y)) :=
    (PMF.uniformFintype (Fin n)).prod (PMF.pi fun _ : Fin n ↦ pXY)
  let Φ : Fin n × (Fin n → X × Y) → (X × Y) × (W' × U') := fun (i, z) ↦
    (z i, ((i, wChan y₀ C i z), uChan y₀ i z))
  have hjoint : hbJointPMF pXY κ = μ_prod.map Φ := hbJointPMF_timeSharing_eq pXY y₀ C
  have hd1_eq : hbExpectedDistortion1 pXY κ d₁ g₁ = hbBlockDistortion1 pXY d₁ C := by
    rw [hbExpectedDistortion1_def, hjoint, pmf_map_sum_toReal, Fintype.sum_prod_type,
      Finset.sum_comm, hbBlockDistortion1_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hfactor : ∀ i : Fin n,
        (μ_prod (i, z)).toReal * d₁ (Φ (i, z)).1.1 (g₁ (Φ (i, z)).2.1) =
          ((PMF.pi fun _ : Fin n ↦ pXY) z).toReal *
            ((n : ℝ)⁻¹ * d₁ (z i).1 (C.decoder1 (C.encoder fun j ↦ (z j).1) i)) := fun i ↦ by
      dsimp only [μ_prod, Φ, g₁, wChan, blockT]
      rw [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
  have hd2_eq : hbExpectedDistortion2 pXY κ d₂ g₂ = hbBlockDistortion2 pXY d₂ C := by
    rw [hbExpectedDistortion2_def, hjoint, pmf_map_sum_toReal, Fintype.sum_prod_type,
      Finset.sum_comm, hbBlockDistortion2_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hfactor : ∀ i : Fin n,
        (μ_prod (i, z)).toReal * d₂ (Φ (i, z)).1.1
          (g₂ (Φ (i, z)).2.1 (Φ (i, z)).2.2 (Φ (i, z)).1.2) =
          ((PMF.pi fun _ : Fin n ↦ pXY) z).toReal *
            ((n : ℝ)⁻¹ * d₂ (z i).1
              (C.decoder2 (C.encoder fun j ↦ (z j).1) (fun j ↦ (z j).2) i)) := fun i ↦ by
      dsimp only [μ_prod, Φ, g₂, wChan, uChan, blockT]
      rw [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, recombineY_truncY_suffixY]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
  have hrate : hbChannelRateNat pXY κ ≤ Real.log (M : ℝ) / (n : ℝ) := by
    set P_n : Measure (Fin n → X × Y) := (PMF.pi fun _ : Fin n ↦ pXY).toMeasure
    set Q : Measure (Fin n × (Fin n → X × Y)) :=
      (PMF.uniformFintype (Fin n)).toMeasure.prod P_n
    have hμ_toMeasure : μ_prod.toMeasure = Q := by
      classical
      ext s _
      rw [← s.toFinite.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
      refine Finset.sum_congr rfl fun ⟨i, z⟩ _ ↦ ?_
      rw [μ_prod.toMeasure_apply_singleton _ (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Measure.prod_prod,
        (PMF.uniformFintype (Fin n)).toMeasure_apply_singleton i (measurableSet_singleton i),
        (PMF.pi fun _ : Fin n ↦ pXY).toMeasure_apply_singleton z (measurableSet_singleton z),
        PMF.prod_apply]
    have hΦ_m : Measurable Φ := measurable_of_finite_singleton Φ
    rw [hbChannelRateNat_eq_mutualInfoRV_add_condMutualInfoRVReal, hjoint,
      ← PMF.toMeasure_map _ _ hΦ_m, hμ_toMeasure]
    let X_Q : Fin n × (Fin n → X × Y) → X := fun ω ↦ (ω.2 ω.1).1
    let Y_Q : Fin n × (Fin n → X × Y) → Y := fun ω ↦ (ω.2 ω.1).2
    let W_Q : Fin n × (Fin n → X × Y) → Fin n × W₀ := fun ω ↦ (ω.1, wChan y₀ C ω.1 ω.2)
    let U_Q : Fin n × (Fin n → X × Y) → U₀ := fun ω ↦ uChan y₀ ω.1 ω.2
    have hXQ_m : Measurable X_Q := measurable_of_finite_singleton _
    have hYQ_m : Measurable Y_Q := measurable_of_finite_singleton _
    have hWQ_m : Measurable W_Q := measurable_of_finite_singleton _
    have hUQ_m : Measurable U_Q := measurable_of_finite_singleton _
    have hMI_map :
        (mutualInfoRV (fun z : (X × Y) × (W' × U') ↦ z.1.1) (fun z ↦ z.2.1) (Q.map Φ)).toReal =
          (mutualInfoRV X_Q W_Q Q).toReal := by
      congr 1
      rw [mutualInfoRV_def, mutualInfoRV_def,
        Measure.map_map (measurable_fst.fst.prodMk measurable_snd.fst) hΦ_m]
      rfl
    have hCMI_map :
        condMutualInfoRVReal (fun z : (X × Y) × (W' × U') ↦ z.1.1) (fun z ↦ z.2.2)
            (fun z ↦ (z.1.2, z.2.1)) (Q.map Φ) =
          condMutualInfoRVReal X_Q U_Q (fun ω ↦ (Y_Q ω, W_Q ω)) Q := by
      rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, condEntropyRVReal_def,
        condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
        condEntropyRVReal_def, condEntropyRVReal_def,
        Measure.map_map (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.fst))
          hΦ_m,
        Measure.map_map (measurable_snd.snd.prodMk (measurable_fst.snd.prodMk measurable_snd.fst))
          hΦ_m,
        Measure.map_map ((measurable_fst.fst.prodMk measurable_snd.snd).prodMk
          (measurable_fst.snd.prodMk measurable_snd.fst)) hΦ_m]
      rfl
    have hWi_m : ∀ i : Fin n, Measurable (wChan (X := X) (Y := Y) y₀ C i) :=
      fun _ ↦ measurable_of_finite_singleton _
    have hUi_m : ∀ i : Fin n, Measurable (uChan (X := X) (Y := Y) y₀ i) :=
      fun _ ↦ measurable_of_finite_singleton _
    have hXi_m : ∀ i : Fin n, Measurable (coordX (X := X) (Y := Y) i) :=
      fun _ ↦ measurable_of_finite_singleton _
    have hYi_m : ∀ i : Fin n, Measurable (coordY (X := X) (Y := Y) i) :=
      fun _ ↦ measurable_of_finite_singleton _
    have hH_XQ : shannonEntropyRVReal X_Q Q =
        (n : ℝ)⁻¹ * ∑ i : Fin n, shannonEntropyRVReal (coordX i) P_n := by
      have hPn_eq : P_n = Measure.pi (fun _ : Fin n ↦ pXY.toMeasure) :=
        pmf_toMeasure_pi_eq_measure_pi (fun _ : Fin n ↦ pXY)
      have hPi_marg : ∀ i : Fin n, P_n.map (coordX (X := X) (Y := Y) i) =
          (pXY.map Prod.fst).toMeasure := fun i ↦ by
        rw [hPn_eq, ← show (Prod.fst ∘ Function.eval i : (Fin n → X × Y) → X) = coordX i from rfl,
          ← Measure.map_map measurable_fst (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin n ↦ pXY.toMeasure) i).map_eq,
          PMF.toMeasure_map _ _ measurable_fst]
      have hQ_marg : Q.map X_Q = (pXY.map Prod.fst).toMeasure := by
        classical
        ext s _
        rw [← s.toFinite.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Measure.map_apply hXQ_m (measurableSet_singleton x)]
        have hpre : X_Q ⁻¹' {x} =
            ⋃ i : Fin n, ({i} : Set (Fin n)) ×ˢ {z : Fin n → X × Y | (z i).1 = x} := by
          ext ⟨j, z⟩; simp [X_Q]
        have hdisj : Pairwise fun i j : Fin n ↦
            Disjoint (({i} : Set (Fin n)) ×ˢ {z : Fin n → X × Y | (z i).1 = x})
              (({j} : Set (Fin n)) ×ˢ {z : Fin n → X × Y | (z j).1 = x}) :=
          fun _ _ hij ↦ Set.disjoint_left.mpr fun _ ⟨hk1, _⟩ ⟨hk2, _⟩ ↦
            hij (hk1.symm.trans hk2)
        rw [hpre, measure_iUnion hdisj fun i ↦
          (measurableSet_singleton i).prod ((hXi_m i) (measurableSet_singleton x))]
        have hterm : ∀ i : Fin n,
            Q (({i} : Set (Fin n)) ×ˢ {z : Fin n → X × Y | (z i).1 = x}) =
              (n : ℝ≥0∞)⁻¹ * (pXY.map Prod.fst).toMeasure {x} := fun i ↦ by
          dsimp only [Q]
          rw [Measure.prod_prod,
            (PMF.uniformFintype (Fin n)).toMeasure_apply_singleton i (measurableSet_singleton i),
            PMF.uniformFintype_apply, Fintype.card_fin, ← hPi_marg i,
            Measure.map_apply (hXi_m i) (measurableSet_singleton x)]
          rfl
        simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
            (ENNReal.natCast_ne_top n), one_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      simp_rw [shannonEntropyRVReal_def, hQ_marg, hPi_marg, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    have hH_X_WQ : condEntropyRVReal X_Q W_Q Q =
        (n : ℝ)⁻¹ * ∑ i : Fin n, condEntropyRVReal (coordX i) (wChan y₀ C i) P_n :=
      condEntropyRVReal_prod_uniform P_n coordX (wChan y₀ C) hXi_m hWi_m
    have hH_X_YWQ : condEntropyRVReal X_Q (fun ω ↦ (Y_Q ω, W_Q ω)) Q =
        (n : ℝ)⁻¹ * ∑ i : Fin n, condEntropyRVReal (coordX i)
          (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n := by
      let eYW : Y × (Fin n × W₀) ≃ᵐ Fin n × (Y × W₀) :=
        { toEquiv :=
            { toFun := fun (y, (i, w)) ↦ (i, (y, w))
              invFun := fun (i, (y, w)) ↦ (y, (i, w))
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          measurable_toFun := measurable_of_finite_singleton _
          measurable_invFun := measurable_of_finite_singleton _ }
      have hcomp : eYW ∘ (fun ω ↦ (Y_Q ω, W_Q ω)) =
          fun ω ↦ (ω.1, (coordY ω.1 ω.2, wChan y₀ C ω.1 ω.2)) := rfl
      rw [← condEntropyRVReal_comp_equiv_right eYW hXQ_m.aemeasurable
        (hYQ_m.prodMk hWQ_m).aemeasurable, hcomp]
      exact condEntropyRVReal_prod_uniform P_n coordX
        (fun i z ↦ (coordY i z, wChan y₀ C i z)) hXi_m fun i ↦ (hYi_m i).prodMk (hWi_m i)
    have hH_X_UYWQ : condEntropyRVReal X_Q (fun ω ↦ (U_Q ω, (Y_Q ω, W_Q ω))) Q =
        (n : ℝ)⁻¹ * ∑ i : Fin n, condEntropyRVReal (coordX i)
          (fun z ↦ (uChan y₀ i z, (coordY i z, wChan y₀ C i z))) P_n := by
      let eUYW : U₀ × (Y × (Fin n × W₀)) ≃ᵐ Fin n × (U₀ × (Y × W₀)) :=
        { toEquiv :=
            { toFun := fun (u, (y, (i, w))) ↦ (i, (u, (y, w)))
              invFun := fun (i, (u, (y, w))) ↦ (u, (y, (i, w)))
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          measurable_toFun := measurable_of_finite_singleton _
          measurable_invFun := measurable_of_finite_singleton _ }
      have hcomp : eUYW ∘ (fun ω ↦ (U_Q ω, (Y_Q ω, W_Q ω))) =
          fun ω ↦ (ω.1, (uChan y₀ ω.1 ω.2, (coordY ω.1 ω.2, wChan y₀ C ω.1 ω.2))) := rfl
      rw [← condEntropyRVReal_comp_equiv_right eUYW hXQ_m.aemeasurable
        (hUQ_m.prodMk (hYQ_m.prodMk hWQ_m)).aemeasurable, hcomp]
      exact condEntropyRVReal_prod_uniform P_n coordX
        (fun i z ↦ (uChan y₀ i z, (coordY i z, wChan y₀ C i z))) hXi_m
        fun i ↦ (hUi_m i).prodMk ((hYi_m i).prodMk (hWi_m i))
    have hrate_eq :
        (mutualInfoRV X_Q W_Q Q).toReal +
            condMutualInfoRVReal X_Q U_Q (fun ω ↦ (Y_Q ω, W_Q ω)) Q =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((mutualInfoRV (coordX i) (wChan y₀ C i) P_n).toReal +
              condMutualInfoRVReal (coordX i) (uChan y₀ i)
                (fun z ↦ (coordY i z, wChan y₀ C i z)) P_n) := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hXQ_m.aemeasurable hWQ_m.aemeasurable,
        condMutualInfoRVReal_eq_cond_sub hXQ_m.aemeasurable hUQ_m.aemeasurable
          (hYQ_m.prodMk hWQ_m).aemeasurable,
        hH_XQ, hH_X_WQ, hH_X_YWQ, hH_X_UYWQ]
      simp_rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hXi_m _).aemeasurable
          (hWi_m _).aemeasurable,
        condMutualInfoRVReal_eq_cond_sub (hXi_m _).aemeasurable (hUi_m _).aemeasurable
          ((hYi_m _).prodMk (hWi_m _)).aemeasurable,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hMI_map, hCMI_map, hrate_eq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (single_letter_rate_bound_measurable pXY x₀ y₀ C)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hadm : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ :=
    isHBAdmissible_iff.mpr ⟨hd1_eq.trans_le hD₁, hd2_eq.trans_le hD₂⟩
  exact (hbInfoRateDistortion_le_of_isHBAdmissible hadm).trans hrate

private lemma hbInfoRateDistortion_le_div_log_of_blockCode_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M)
    {D₁ D₂ : ℝ} (hD₁ : hbBlockDistortion1 pXY d₁ C ≤ D₁)
    (hD₂ : hbBlockDistortion2 pXY d₂ C ≤ D₂) :
    hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ ≤ Real.log (M : ℝ) / (n : ℝ) :=
  @hbInfoRateDistortion_le_div_log_of_blockCode_le_measurable X Y Xhat₁ Xhat₂ _ _
    ⊤ (top_measurableSingletonClass X) ⊤ (top_measurableSingletonClass Y)
    n M ⟨hn.ne'⟩ ⟨hM.ne'⟩ pXY d₁ d₂ C D₁ D₂ hD₁ hD₂

end SingleLetterization

/-! ### Main single-letterization converse theorems -/

section MainConverse

/-- **Heegard–Berger block-code single-letterization converse**: for every length-`n`, size-`M`
Heegard–Berger block code `C` (`0 < n`, `0 < M`), the single-letter information rate-distortion
function evaluated at the achieved expected per-symbol block distortions is bounded above by the
block code rate `Real.log M / n`. -/
theorem hbInfoRateDistortion_le_div_log_of_blockCode
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    hbInfoRateDistortion pXY d₁ d₂
      (hbBlockDistortion1 pXY d₁ C) (hbBlockDistortion2 pXY d₂ C) ≤
      Real.log (M : ℝ) / (n : ℝ) :=
  hbInfoRateDistortion_le_div_log_of_blockCode_le hn hM pXY d₁ d₂ C le_rfl le_rfl

/-- **Heegard–Berger operational-to-informational converse**: if a rate `R` is operationally
achievable at distortion thresholds `(D₁, D₂)`, then for every `ε > 0`,
`hbInfoRateDistortion pXY d₁ d₂ (D₁ + ε) (D₂ + ε) ≤ R + ε`. -/
theorem hbInfoRateDistortion_add_le_of_isHBAchievableRate
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ}
    {D₁ D₂ R : ℝ} (hR : IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R)
    {ε : ℝ} (hε : 0 < ε) :
    hbInfoRateDistortion pXY d₁ d₂ (D₁ + ε) (D₂ + ε) ≤ R + ε := by
  rw [isHBAchievableRate_def] at hR
  obtain ⟨n, M, hn, hM, C, hrate, hd1, hd2⟩ := hR ε hε
  exact (hbInfoRateDistortion_le_div_log_of_blockCode_le hn hM pXY d₁ d₂ C hd1 hd2).trans hrate

end MainConverse

end InformationTheory

end
