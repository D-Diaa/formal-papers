module

public import PaperLib.InformationTheory.RateDistortion.Operational

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dobrushin–Tsybakov Indirect-to-Direct Rate-Distortion Reduction

Single-letter and multi-letter operational reduction of indirect (remote/noisy) lossy source
coding for an i.i.d. joint source `p : PMF (X × Z)` with single-letter distortion
`d : X → Y → ℝ` to direct (noiseless) lossy source coding for the observation marginal
`p.map Prod.snd : PMF Z` under the conditional-expectation amended distortion
`indirectAmendedDist p d z y = ∑ x, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * d x y`.

## Main declarations

- `InformationTheory.indirectAmendedDist`, `InformationTheory.indirectAmendedDist_def`,
  `InformationTheory.indirectAmendedDist_nonneg`,
  `InformationTheory.indirectAmendedDist_le_const`,
  `InformationTheory.abs_indirectAmendedDist_le_const`,
  `InformationTheory.indirectAmendedDist_mono`,
  `InformationTheory.indirectAmendedDist_channelJointPMF`,
  `InformationTheory.indirectAmendedDist_diagPMF`.
- `InformationTheory.expectedDistortion_map_snd_indirectAmendedDist`,
  `InformationTheory.expectedDistortion_channelOutputPMF_indirectAmendedDist`,
  `InformationTheory.indirectAvgDistortion_separable_eq_directAvgDistortion`.
- `InformationTheory.sum_iidProdLaw_mul_separableBlockDistortion_sub_sq_le`,
  `InformationTheory.indirectExcessProb_le_directExcessProb_add`,
  `InformationTheory.directExcessProb_le_indirectExcessProb_add`.
- `InformationTheory.isIndirectAvgAchievable_separable_iff_directAvgAchievable_map_snd`,
  `InformationTheory.isIndirectExcessAchievable_separable_iff_directExcessAchievable_map_snd`,
  `InformationTheory.opIndirectRDF_separable_eq_opDirectRDF_map_snd`,
  `InformationTheory.opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set

namespace InformationTheory

/-! ### Amended single-letter distortion and single-letter expectation identity -/

section AmendedDistortion

variable {X Z Y : Type*} [Fintype X]

/-- Conditional-expectation amended single-letter distortion
$\tilde{d}(z, y) = \sum_{x \in X} p(x \mid z)\, d(x, y)$
associated with a discrete joint source `p : PMF (X × Z)` and distortion `d : X → Y → ℝ`. -/
def indirectAmendedDist (p : PMF (X × Z)) (d : X → Y → ℝ) (z : Z) (y : Y) : ℝ :=
  ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * d x y

/-- Definitional unfolding of `indirectAmendedDist`. -/
lemma indirectAmendedDist_def (p : PMF (X × Z)) (d : X → Y → ℝ) (z : Z) (y : Y) :
    indirectAmendedDist p d z y =
      ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * d x y := rfl

private lemma toReal_map_snd_apply (p : PMF (X × Z)) (z : Z) :
    ((p.map Prod.snd) z).toReal = ∑ x : X, (p (x, z)).toReal := by
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top (x, z)]

omit [Fintype X] in
private lemma toReal_eq_zero_of_map_snd_toReal_eq_zero [Finite X] (p : PMF (X × Z)) {z : Z}
    (hz : ((p.map Prod.snd) z).toReal = 0) (x : X) :
    (p (x, z)).toReal = 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  have hle : (p (x, z)).toReal ≤ ((p.map Prod.snd) z).toReal := by
    rw [toReal_map_snd_apply]
    exact Finset.single_le_sum (f := fun x' : X ↦ (p (x', z)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
  exact le_antisymm (hle.trans_eq hz) ENNReal.toReal_nonneg

omit [Fintype X] in
private lemma toReal_mul_div_map_snd [Finite X] (p : PMF (X × Z)) (x : X) (z : Z) :
    ((p.map Prod.snd) z).toReal * ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) =
      (p (x, z)).toReal := by
  by_cases hz : ((p.map Prod.snd) z).toReal = 0
  · have hpxz := toReal_eq_zero_of_map_snd_toReal_eq_zero p hz x
    rw [hz, hpxz, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ hz

private lemma sum_div_map_snd_of_ne_zero (p : PMF (X × Z)) {z : Z}
    (hz : (p.map Prod.snd) z ≠ 0) :
    ∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal = 1 := by
  have hz_pos : 0 < ((p.map Prod.snd) z).toReal :=
    ENNReal.toReal_pos hz ((p.map Prod.snd).apply_ne_top z)
  rw [← Finset.sum_div, ← toReal_map_snd_apply, div_self hz_pos.ne']

/-- Marginal-weighted row identity:
`((p.map Prod.snd) z).toReal * indirectAmendedDist p d z y = ∑ x, (p (x, z)).toReal * d x y`. -/
theorem toReal_map_snd_mul_indirectAmendedDist (p : PMF (X × Z)) (d : X → Y → ℝ)
    (z : Z) (y : Y) :
    ((p.map Prod.snd) z).toReal * indirectAmendedDist p d z y =
      ∑ x : X, (p (x, z)).toReal * d x y := by
  rw [indirectAmendedDist_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, toReal_mul_div_map_snd]

/-- Pointwise nonnegativity of `indirectAmendedDist` when `0 ≤ d`. -/
theorem indirectAmendedDist_nonneg (p : PMF (X × Z)) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (z : Z) (y : Y) :
    0 ≤ indirectAmendedDist p d z y :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)

/-- Pointwise monotonicity of `indirectAmendedDist` in `d`. -/
theorem indirectAmendedDist_mono (p : PMF (X × Z)) {d₁ d₂ : X → Y → ℝ}
    (hd : ∀ x y, d₁ x y ≤ d₂ x y) (z : Z) (y : Y) :
    indirectAmendedDist p d₁ z y ≤ indirectAmendedDist p d₂ z y :=
  Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hd x y) (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Pointwise upper bound `indirectAmendedDist p d z y ≤ Δ` when `d ≤ Δ` and `0 ≤ Δ`. -/
theorem indirectAmendedDist_le_const (p : PMF (X × Z)) {d : X → Y → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hd : ∀ x y, d x y ≤ Δ) (z : Z) (y : Y) :
    indirectAmendedDist p d z y ≤ Δ := by
  by_cases hz : (p.map Prod.snd) z = 0
  · have hpxz : ∀ x : X, (p (x, z)).toReal = 0 :=
      toReal_eq_zero_of_map_snd_toReal_eq_zero p (by simp [hz])
    simp [indirectAmendedDist_def, hpxz, hΔ]
  · calc indirectAmendedDist p d z y
        ≤ ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * Δ :=
          indirectAmendedDist_mono p (fun x _ ↦ hd x y) z y
      _ = (∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * Δ := by
          rw [← Finset.sum_mul]
      _ = Δ := by rw [sum_div_map_snd_of_ne_zero p hz, one_mul]

/-- Absolute bound `|indirectAmendedDist p d z y| ≤ B` whenever `0 ≤ B` and `|d x y| ≤ B`. -/
theorem abs_indirectAmendedDist_le_const (p : PMF (X × Z)) {d : X → Y → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hd : ∀ x y, |d x y| ≤ B) (z : Z) (y : Y) :
    |indirectAmendedDist p d z y| ≤ B := by
  rw [indirectAmendedDist_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have habs : ∀ x : X, |((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * d x y| ≤
      ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * B := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (hd x y)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  by_cases hz : (p.map Prod.snd) z = 0
  · have hpxz : ∀ x : X, (p (x, z)).toReal = 0 :=
      toReal_eq_zero_of_map_snd_toReal_eq_zero p (by simp [hz])
    refine (Finset.sum_le_sum fun x _ ↦ habs x).trans ?_
    simp [hpxz, hB]
  · calc ∑ x : X, |((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * d x y|
        ≤ ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * B :=
          Finset.sum_le_sum fun x _ ↦ habs x
      _ = (∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * B := by
          rw [← Finset.sum_mul]
      _ = B := by rw [sum_div_map_snd_of_ne_zero p hz, one_mul]

/-- Explicit Bayes-posterior formula for `indirectAmendedDist (channelJointPMF pX PZX) d`. -/
theorem indirectAmendedDist_channelJointPMF (pX : PMF X) (PZX : DiscreteChannel X Z)
    (d : X → Y → ℝ) (z : Z) (y : Y) :
    indirectAmendedDist (channelJointPMF pX PZX) d z y =
      ∑ x : X,
        ((pX x).toReal * (PZX x z).toReal / (channelOutputPMF pX PZX z).toReal) * d x y := by
  rw [indirectAmendedDist_def, map_snd_channelJointPMF]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

/-- On the noiseless diagonal joint source `diagPMF q`, `indirectAmendedDist (diagPMF q) d x y`
reduces to `d x y` at every supported symbol `q x ≠ 0`. -/
theorem indirectAmendedDist_diagPMF {q : PMF X} {x : X} (hq : q x ≠ 0) (d : X → Y → ℝ) (y : Y) :
    indirectAmendedDist (diagPMF q) d x y = d x y := by
  classical
  have hm : (diagPMF q).map Prod.snd x = q x := by
    rw [PMF.map_snd_apply_fintype, Finset.sum_eq_single x]
    · exact diagPMF_apply_diag q x
    · intro x' _ hx'; exact diagPMF_apply_ne q hx'
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  have hqx_pos : 0 < (q x).toReal := ENNReal.toReal_pos hq (q.apply_ne_top x)
  rw [indirectAmendedDist_def, hm, Finset.sum_eq_single x]
  · rw [diagPMF_apply_diag, div_self hqx_pos.ne', one_mul]
  · intro x' _ hx'
    rw [diagPMF_apply_ne q hx', ENNReal.toReal_zero, zero_div, zero_mul]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- **Dobrushin–Tsybakov single-letter expectation identity**: for any finite alphabets `X, Z, Y`,
joint source `p : PMF (X × Z)`, and test channel `W : DiscreteChannel Z Y`, the Markov-chain
expected distortion `∑ x, ∑ z, ∑ y, p(x, z) W(y | z) d(x, y)` equals
`expectedDistortion (p.map Prod.snd) W (indirectAmendedDist p d)`. -/
theorem expectedDistortion_map_snd_indirectAmendedDist [Fintype Z] [Fintype Y]
    (p : PMF (X × Z)) (W : DiscreteChannel Z Y) (d : X → Y → ℝ) :
    expectedDistortion (p.map Prod.snd) W (indirectAmendedDist p d) =
      ∑ x : X, ∑ z : Z, ∑ y : Y, (p (x, z)).toReal * (W z y).toReal * d x y := by
  rw [expectedDistortion_def]
  have hrow : ∀ z : Z,
      (∑ y : Y, ((p.map Prod.snd) z).toReal * (W z y).toReal * indirectAmendedDist p d z y) =
        ∑ x : X, ∑ y : Y, (p (x, z)).toReal * (W z y).toReal * d x y := fun z ↦ by
    have hy : ∀ y : Y,
        ((p.map Prod.snd) z).toReal * (W z y).toReal * indirectAmendedDist p d z y =
          ∑ x : X, (p (x, z)).toReal * (W z y).toReal * d x y := fun y ↦ by
      calc ((p.map Prod.snd) z).toReal * (W z y).toReal * indirectAmendedDist p d z y
          = (W z y).toReal * (((p.map Prod.snd) z).toReal * indirectAmendedDist p d z y) := by
            ring
        _ = (W z y).toReal * ∑ x : X, (p (x, z)).toReal * d x y := by
            rw [toReal_map_snd_mul_indirectAmendedDist]
        _ = ∑ x : X, (p (x, z)).toReal * (W z y).toReal * d x y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hy]
    exact Finset.sum_comm
  simp_rw [hrow]
  exact Finset.sum_comm

/-- Specialization of `expectedDistortion_map_snd_indirectAmendedDist` to
`channelJointPMF pX PZX`. -/
theorem expectedDistortion_channelOutputPMF_indirectAmendedDist [Fintype Z] [Fintype Y]
    (pX : PMF X) (PZX : DiscreteChannel X Z) (W : DiscreteChannel Z Y) (d : X → Y → ℝ) :
    expectedDistortion (channelOutputPMF pX PZX) W
        (indirectAmendedDist (channelJointPMF pX PZX) d) =
      ∑ x : X, ∑ z : Z, ∑ y : Y,
        (pX x).toReal * (PZX x z).toReal * (W z y).toReal * d x y := by
  rw [← map_snd_channelJointPMF, expectedDistortion_map_snd_indirectAmendedDist]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

end AmendedDistortion

/-! ### Multi-letter conditional variance and indirect-to-direct coupling -/

section MultiLetterHelpers

variable {X Z : Type*} [Fintype X]

private def funProdEquiv (n : ℕ) (X Z : Type*) :
    (Fin n → X × Z) ≃ ((Fin n → X) × (Fin n → Z)) where
  toFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  invFun xz i := (xz.1 i, xz.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_fst_iidProdLaw_eq_map_snd (n : ℕ) (p : PMF (X × Z)) (z : Fin n → Z) :
    (∑ x : Fin n → X, (iidProdLaw n p (fun i ↦ (x i, z i))).toReal) =
      (iidProdLaw n (p.map Prod.snd) z).toReal := by
  simp_rw [toReal_iidProdLaw_apply, ← Fintype.prod_sum fun (i : Fin n) (x_i : X) ↦
    (p (x_i, z i)).toReal, ← toReal_map_snd_apply]

private lemma sum_fst_iidProdLaw_coord (n : ℕ) (p : PMF (X × Z)) (z : Fin n → Z)
    (i : Fin n) (g : X → ℝ) :
    (∑ x : Fin n → X, (iidProdLaw n p (fun k ↦ (x k, z k))).toReal * g (x i)) =
      (∑ x_i : X, (p (x_i, z i)).toReal * g x_i) *
        ∏ k ∈ Finset.univ.erase i, ((p.map Prod.snd) (z k)).toReal := by
  classical
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ X)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : X) (rest : {k : Fin n // k ≠ i} → X),
      (iidProdLaw n p (fun k ↦ (eqv (a, rest) k, z k))).toReal * g (eqv (a, rest) i) =
        ((p (a, z i)).toReal * g a) *
          ∏ k : {k : Fin n // k ≠ i}, (p (rest k, z k.1)).toReal := fun a rest ↦ by
    rw [toReal_iidProdLaw_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, ← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {k : Fin n // k ≠ i} :=
      { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
        invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hprod_eq :
        (∏ k : ↥(Finset.univ.erase i), (p (eqv (a, rest) k.1, z k.1)).toReal) =
          ∏ k : {k : Fin n // k ≠ i}, (p (rest k, z k.1)).toReal := by
      rw [← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
      change (p (eqv (a, rest) k.1, z k.1)).toReal = (p (rest k, z k.1)).toReal
      rw [hk]
    rw [hprod_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum fun (k : {k : Fin n // k ≠ i}) (x_k : X) ↦ (p (x_k, z k.1)).toReal]
  simp_rw [← toReal_map_snd_apply]
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : Fin n // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  rfl

private lemma sum_fst_iidProdLaw_pair {n : ℕ} (p : PMF (X × Z)) (z : Fin n → Z)
    {i j : Fin n} (hne : j ≠ i) (g₁ g₂ : X → ℝ) :
    (∑ x : Fin n → X, (iidProdLaw n p (fun k ↦ (x k, z k))).toReal * (g₁ (x i) * g₂ (x j))) =
      (∑ a : X, (p (a, z i)).toReal * g₁ a) * (∑ b : X, (p (b, z j)).toReal * g₂ b) *
        ∏ k ∈ (Finset.univ.erase i).erase j, ((p.map Prod.snd) (z k)).toReal := by
  classical
  let eqv1 := (Equiv.piSplitAt i (fun _ : Fin n ↦ X)).symm
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : X) (rest : {k : Fin n // k ≠ i} → X),
      (iidProdLaw n p (fun k ↦ (eqv1 (a, rest) k, z k))).toReal *
          (g₁ (eqv1 (a, rest) i) * g₂ (eqv1 (a, rest) j)) =
        ((p (a, z i)).toReal * g₁ a) *
          ((∏ k : {k : Fin n // k ≠ i}, (p (rest k, z k.1)).toReal) * g₂ (rest j₀)) :=
    fun a rest ↦ by
      rw [toReal_iidProdLaw_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, ← Finset.prod_coe_sort (Finset.univ.erase i)]
      let esub : ↥(Finset.univ.erase i) ≃ {k : Fin n // k ≠ i} :=
        { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
          invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hp : (∏ k : ↥(Finset.univ.erase i), (p (eqv1 (a, rest) k.1, z k.1)).toReal) =
          ∏ k : {k : Fin n // k ≠ i}, (p (rest k, z k.1)).toReal := by
        rw [← esub.symm.prod_comp]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk : eqv1 (a, rest) k.1 = rest k := by simp [eqv1, k.2]
        change (p (eqv1 (a, rest) k.1, z k.1)).toReal = (p (rest k, z k.1)).toReal
        rw [hk]
      rw [hp]
      ring
  simp_rw [hs1, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_assoc]
  congr 1
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {k : Fin n // k ≠ i} ↦ X)).symm
  rw [← eqv2.sum_comp, Fintype.sum_prod_type]
  have hs2 : ∀ (b : X) (rest2 : {u // u ≠ j₀} → X),
      (∏ k : {k : Fin n // k ≠ i}, (p (eqv2 (b, rest2) k, z k.1)).toReal) *
          g₂ (eqv2 (b, rest2) j₀) =
        ((p (b, z j)).toReal * g₂ b) *
          ∏ u : {u // u ≠ j₀}, (p (rest2 u, z u.1.1)).toReal := fun b rest2 ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
    rw [hj0, ← Finset.prod_coe_sort (Finset.univ.erase j₀)]
    let esub2 : ↥(Finset.univ.erase j₀) ≃ {u // u ≠ j₀} :=
      { toFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        invFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hp2 : (∏ u : ↥(Finset.univ.erase j₀), (p (eqv2 (b, rest2) u.1, z u.1.1)).toReal) =
        ∏ u : {u // u ≠ j₀}, (p (rest2 u, z u.1.1)).toReal := by
      rw [← esub2.symm.prod_comp]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hu : eqv2 (b, rest2) u.1 = rest2 u := by simp [eqv2, u.2]
      change (p (eqv2 (b, rest2) u.1, z u.1.1)).toReal = (p (rest2 u, z u.1.1)).toReal
      rw [hu]
    rw [hp2]
    dsimp [j₀]
    ring
  simp_rw [hs2, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum fun (u : {u // u ≠ j₀}) (x_u : X) ↦ (p (x_u, z u.1.1)).toReal]
  simp_rw [← toReal_map_snd_apply]
  rw [← Finset.prod_coe_sort ((Finset.univ.erase i).erase j)]
  let esub3 : ↥((Finset.univ.erase i).erase j) ≃ {u : {k : Fin n // k ≠ i} // u ≠ j₀} :=
    { toFun := fun k ↦ ⟨⟨k.1, (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1⟩,
        fun h ↦ (Finset.mem_erase.mp k.2).1 (congrArg Subtype.val h)⟩
      invFun := fun u ↦ ⟨u.1.1, Finset.mem_erase.mpr
        ⟨fun h ↦ u.2 (Subtype.ext h), Finset.mem_erase.mpr ⟨u.1.2, Finset.mem_univ _⟩⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub3.symm.prod_comp]
  rfl

end MultiLetterHelpers

section MultiLetterCoupling

variable {X Z Y : Type*} [Fintype X] [Fintype Z]

/-- **Exact multi-letter separable expectation identity**: for every blocklength `n`, code `C`,
and single-letter distortion `d`, the indirect average separable distortion of `C` under `p`
equals the direct average separable distortion of `C` under `p.map Prod.snd` and
`indirectAmendedDist p d`. -/
theorem indirectAvgDistortion_separable_eq_directAvgDistortion {n M : ℕ}
    (p : PMF (X × Z)) (d : X → Y → ℝ) (C : LossySourceCode Z Y n M) :
    indirectAvgDistortion p (separableBlockDistortion n d) C =
      directAvgDistortion (p.map Prod.snd)
        (separableBlockDistortion n (indirectAmendedDist p d)) C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [indirectAvgDistortion_def, directAvgDistortion_def, separableBlockDistortion_zero]
  rw [indirectAvgDistortion_def, directAvgDistortion_def, ← (funProdEquiv n X Z).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let y := C.reconstruct z
  change (∑ x : Fin n → X,
      (iidProdLaw n p (fun i ↦ (x i, z i))).toReal * separableBlockDistortion n d x y) =
    (iidProdLaw n (p.map Prod.snd) z).toReal *
      separableBlockDistortion n (indirectAmendedDist p d) z y
  simp_rw [separableBlockDistortion_def, ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fst_iidProdLaw_coord n p z i (fun x_i ↦ d x_i (y i)),
    ← toReal_map_snd_mul_indirectAmendedDist, toReal_iidProdLaw_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  ring

/-- **Conditional-independence second-moment bound**: for any code `C`, `1 ≤ n`, and single-letter
distortion `d` bounded in absolute value by `B`, the mean-squared discrepancy between
`separableBlockDistortion n d X^n (C.reconstruct Z^n)` and
`separableBlockDistortion n (indirectAmendedDist p d) Z^n (C.reconstruct Z^n)` is at most
`4 * B ^ 2 / n`. -/
theorem sum_iidProdLaw_mul_separableBlockDistortion_sub_sq_le {n M : ℕ} (hn : 1 ≤ n)
    (p : PMF (X × Z)) {d : X → Y → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ x y, |d x y| ≤ B)
    (C : LossySourceCode Z Y n M) :
    (∑ w : Fin n → X × Z, (iidProdLaw n p w).toReal *
      (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
        separableBlockDistortion n (indirectAmendedDist p d)
          (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) ≤
      4 * B ^ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let td := indirectAmendedDist p d
  rw [← (funProdEquiv n X Z).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hz_bound : ∀ z : Fin n → Z,
      (∑ x : Fin n → X, (iidProdLaw n p (fun k ↦ (x k, z k))).toReal *
        (separableBlockDistortion n d x (C.reconstruct z) -
          separableBlockDistortion n td z (C.reconstruct z)) ^ 2) ≤
        (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2 / (n : ℝ)) := fun z ↦ by
    let y := C.reconstruct z
    let g : Fin n → X → ℝ := fun i x_i ↦ d x_i (y i) - td (z i) (y i)
    have hg_mean : ∀ i : Fin n, ∑ a : X, (p (a, z i)).toReal * g i a = 0 := fun i ↦ by
      dsimp [g, td]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← toReal_map_snd_apply, ← toReal_map_snd_mul_indirectAmendedDist, sub_self]
    have hg_sq : ∀ i : Fin n, ∀ a : X, (g i a) ^ 2 ≤ 4 * B ^ 2 := fun i a ↦ by
      have h1 : |g i a| ≤ 2 * B := by
        dsimp [g, td]
        have hd1 := hd a (y i)
        have hd2 := abs_indirectAmendedDist_le_const p hB hd (z i) (y i)
        linarith [abs_sub (d a (y i)) (indirectAmendedDist p d (z i) (y i))]
      have h2 : |g i a| ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      linarith
    have hdiff_eq : ∀ x : Fin n → X,
        (separableBlockDistortion n d x (C.reconstruct z) -
            separableBlockDistortion n td z (C.reconstruct z)) ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n, g i (x i) * g j (x j)) / (n : ℝ) ^ 2 := fun x ↦ by
      rw [separableBlockDistortion_def, separableBlockDistortion_def, ← sub_div,
        ← Finset.sum_sub_distrib, div_pow, sq (∑ i : Fin n, _), Finset.sum_mul_sum]
    simp_rw [hdiff_eq, ← mul_div_assoc]
    rw [← Finset.sum_div, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have hexp : ∀ x : Fin n → X,
        (iidProdLaw n p (fun k ↦ (x k, z k))).toReal *
            ∑ i : Fin n, ∑ j : Fin n, g i (x i) * g j (x j) =
          ∑ i : Fin n, ∑ j : Fin n,
            (iidProdLaw n p (fun k ↦ (x k, z k))).toReal * (g i (x i) * g j (x j)) := fun x ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have houter : ∀ i : Fin n,
        (∑ x : Fin n → X, ∑ j : Fin n,
            (iidProdLaw n p (fun k ↦ (x k, z k))).toReal * (g i (x i) * g j (x j))) ≤
          (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2) := fun i ↦ by
      rw [Finset.sum_comm]
      have hpair : ∀ j : Fin n,
          (∑ x : Fin n → X,
              (iidProdLaw n p (fun k ↦ (x k, z k))).toReal * (g i (x i) * g j (x j))) =
            if j = i then
              (∑ a : X, (p (a, z i)).toReal * (g i a) ^ 2) *
                ∏ k ∈ Finset.univ.erase i, ((p.map Prod.snd) (z k)).toReal
            else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, ← sq]
          exact sum_fst_iidProdLaw_coord n p z j fun a ↦ (g j a) ^ 2
        · simp only [hji, ↓reduceIte]
          rw [sum_fst_iidProdLaw_pair p z hji (g i) (g j), hg_mean i, zero_mul, zero_mul]
      simp_rw [hpair]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_le : ∑ a : X, (p (a, z i)).toReal * (g i a) ^ 2 ≤
          ((p.map Prod.snd) (z i)).toReal * (4 * B ^ 2) := by
        calc ∑ a : X, (p (a, z i)).toReal * (g i a) ^ 2
            ≤ ∑ a : X, (p (a, z i)).toReal * (4 * B ^ 2) :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hg_sq i a) ENNReal.toReal_nonneg
          _ = ((p.map Prod.snd) (z i)).toReal * (4 * B ^ 2) := by
              rw [← Finset.sum_mul, ← toReal_map_snd_apply]
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.univ.erase i, ((p.map Prod.snd) (z k)).toReal :=
        Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      calc (∑ a : X, (p (a, z i)).toReal * (g i a) ^ 2) *
              ∏ k ∈ Finset.univ.erase i, ((p.map Prod.snd) (z k)).toReal
          ≤ (((p.map Prod.snd) (z i)).toReal * (4 * B ^ 2)) *
              ∏ k ∈ Finset.univ.erase i, ((p.map Prod.snd) (z k)).toReal :=
            mul_le_mul_of_nonneg_right hsum_le hprod_nn
        _ = (((p.map Prod.snd) (z i)).toReal *
              ∏ k ∈ Finset.univ.erase i, ((p.map Prod.snd) (z k)).toReal) * (4 * B ^ 2) := by
            ring
        _ = (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2) := by
            rw [Finset.mul_prod_erase Finset.univ (fun k ↦ ((p.map Prod.snd) (z k)).toReal)
              (Finset.mem_univ i), toReal_iidProdLaw_apply]
    calc ∑ i : Fin n, ∑ x : Fin n → X, ∑ j : Fin n,
            (iidProdLaw n p (fun k ↦ (x k, z k))).toReal * (g i (x i) * g j (x j))
        ≤ ∑ _i : Fin n, (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ houter i
      _ = (n : ℝ) * ((iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2)) := by
          simp
      _ = (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2 / (n : ℝ)) * (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
      _ = (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2) / (n : ℝ) * (n : ℝ) ^ 2 := by
          ring
  calc ∑ z : Fin n → Z, ∑ x : Fin n → X,
          (iidProdLaw n p ((funProdEquiv n X Z).symm (x, z))).toReal *
            (separableBlockDistortion n d x (C.reconstruct z) -
              separableBlockDistortion n td z (C.reconstruct z)) ^ 2
      ≤ ∑ z : Fin n → Z, (iidProdLaw n (p.map Prod.snd) z).toReal * (4 * B ^ 2 / (n : ℝ)) :=
        Finset.sum_le_sum fun z _ ↦ hz_bound z
    _ = 4 * B ^ 2 / (n : ℝ) := by
        rw [← Finset.sum_mul, (iidProdLaw n (p.map Prod.snd)).sum_toReal_eq_one, one_mul]

/-- **Forward indirect-to-direct excess-probability coupling**: for `1 ≤ n`, `0 < δ`, and
`|d| ≤ B`, the indirect excess probability above `D + δ` is bounded by the direct excess
probability under `indirectAmendedDist p d` above `D` plus `4 * B ^ 2 / (n * δ ^ 2)`. -/
theorem indirectExcessProb_le_directExcessProb_add {n M : ℕ} (hn : 1 ≤ n)
    (p : PMF (X × Z)) {d : X → Y → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ x y, |d x y| ≤ B)
    (D : ℝ) {δ : ℝ} (hδ : 0 < δ) (C : LossySourceCode Z Y n M) :
    indirectExcessProb p (separableBlockDistortion n d) (D + δ) C ≤
      directExcessProb (p.map Prod.snd)
        (separableBlockDistortion n (indirectAmendedDist p d)) D C +
        4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
  let td := indirectAmendedDist p d
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hdir_lift : directExcessProb (p.map Prod.snd) (separableBlockDistortion n td) D C =
      ∑ w : Fin n → X × Z,
        if D < separableBlockDistortion n td (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) then
          (iidProdLaw n p w).toReal
        else 0 := by
    rw [directExcessProb_def, ← (funProdEquiv n X Z).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (if D < separableBlockDistortion n td z (C.reconstruct z) then
        (iidProdLaw n (p.map Prod.snd) z).toReal else 0) =
      ∑ x : Fin n → X,
        if D < separableBlockDistortion n td z (C.reconstruct z) then
          (iidProdLaw n p (fun i ↦ (x i, z i))).toReal else 0
    split_ifs with hgt
    · exact (sum_fst_iidProdLaw_eq_map_snd n p z).symm
    · simp
  have hpt : ∀ w : Fin n → X × Z,
      (if D + δ < separableBlockDistortion n d
            (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
          (iidProdLaw n p w).toReal else 0) ≤
        (if D < separableBlockDistortion n td
              (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) then
            (iidProdLaw n p w).toReal else 0) +
          ((iidProdLaw n p w).toReal *
            (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
              separableBlockDistortion n td
                (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2 := fun w ↦ by
    have hp_nn : 0 ≤ (iidProdLaw n p w).toReal := ENNReal.toReal_nonneg
    have hsq_nn : 0 ≤ ((iidProdLaw n p w).toReal *
        (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
          separableBlockDistortion n td
            (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2 :=
      div_nonneg (mul_nonneg hp_nn (sq_nonneg _)) hδ2_pos.le
    split_ifs with h1 h2 h2
    · linarith
    · rw [zero_add, le_div_iff₀ hδ2_pos]
      have hdiff : δ ≤ separableBlockDistortion n d
            (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
          separableBlockDistortion n td (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) := by
        linarith [not_lt.mp h2]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hδ.le hdiff]) hp_nn
    · linarith
    · simpa using hsq_nn
  calc indirectExcessProb p (separableBlockDistortion n d) (D + δ) C
      ≤ ∑ w : Fin n → X × Z,
          ((if D < separableBlockDistortion n td
                (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) then
              (iidProdLaw n p w).toReal else 0) +
            ((iidProdLaw n p w).toReal *
              (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
                separableBlockDistortion n td
                  (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2) :=
        Finset.sum_le_sum fun w _ ↦ hpt w
    _ = directExcessProb (p.map Prod.snd) (separableBlockDistortion n td) D C +
          (∑ w : Fin n → X × Z, (iidProdLaw n p w).toReal *
            (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
              separableBlockDistortion n td
                (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2 := by
        rw [Finset.sum_add_distrib, ← hdir_lift, ← Finset.sum_div]
    _ ≤ directExcessProb (p.map Prod.snd) (separableBlockDistortion n td) D C +
          (4 * B ^ 2 / (n : ℝ)) / δ ^ 2 :=
        add_le_add le_rfl
          (div_le_div_of_nonneg_right
            (sum_iidProdLaw_mul_separableBlockDistortion_sub_sq_le hn p hB hd C) hδ2_pos.le)
    _ = directExcessProb (p.map Prod.snd) (separableBlockDistortion n td) D C +
          4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
        rw [div_div]

/-- **Reverse direct-to-indirect excess-probability coupling**: for `1 ≤ n`, `0 < δ`, and
`|d| ≤ B`, the direct excess probability under `indirectAmendedDist p d` above `D + δ` is bounded
by the indirect excess probability above `D` plus `4 * B ^ 2 / (n * δ ^ 2)`. -/
theorem directExcessProb_le_indirectExcessProb_add {n M : ℕ} (hn : 1 ≤ n)
    (p : PMF (X × Z)) {d : X → Y → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ x y, |d x y| ≤ B)
    (D : ℝ) {δ : ℝ} (hδ : 0 < δ) (C : LossySourceCode Z Y n M) :
    directExcessProb (p.map Prod.snd)
        (separableBlockDistortion n (indirectAmendedDist p d)) (D + δ) C ≤
      indirectExcessProb p (separableBlockDistortion n d) D C +
        4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
  let td := indirectAmendedDist p d
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hdir_lift : directExcessProb (p.map Prod.snd) (separableBlockDistortion n td) (D + δ) C =
      ∑ w : Fin n → X × Z,
        if D + δ < separableBlockDistortion n td
            (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) then
          (iidProdLaw n p w).toReal
        else 0 := by
    rw [directExcessProb_def, ← (funProdEquiv n X Z).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (if D + δ < separableBlockDistortion n td z (C.reconstruct z) then
        (iidProdLaw n (p.map Prod.snd) z).toReal else 0) =
      ∑ x : Fin n → X,
        if D + δ < separableBlockDistortion n td z (C.reconstruct z) then
          (iidProdLaw n p (fun i ↦ (x i, z i))).toReal else 0
    split_ifs with hgt
    · exact (sum_fst_iidProdLaw_eq_map_snd n p z).symm
    · simp
  have hpt : ∀ w : Fin n → X × Z,
      (if D + δ < separableBlockDistortion n td
            (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) then
          (iidProdLaw n p w).toReal else 0) ≤
        (if D < separableBlockDistortion n d
              (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
            (iidProdLaw n p w).toReal else 0) +
          ((iidProdLaw n p w).toReal *
            (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
              separableBlockDistortion n td
                (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2 := fun w ↦ by
    have hp_nn : 0 ≤ (iidProdLaw n p w).toReal := ENNReal.toReal_nonneg
    have hsq_nn : 0 ≤ ((iidProdLaw n p w).toReal *
        (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
          separableBlockDistortion n td
            (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2 :=
      div_nonneg (mul_nonneg hp_nn (sq_nonneg _)) hδ2_pos.le
    split_ifs with h1 h2 h2
    · linarith
    · rw [zero_add, le_div_iff₀ hδ2_pos]
      have hdiff : δ ≤ -(separableBlockDistortion n d
            (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
          separableBlockDistortion n td (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) := by
        linarith [not_lt.mp h2]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hδ.le hdiff]) hp_nn
    · linarith
    · simpa using hsq_nn
  rw [hdir_lift]
  calc ∑ w : Fin n → X × Z,
          (if D + δ < separableBlockDistortion n td
              (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2) then
            (iidProdLaw n p w).toReal else 0)
      ≤ ∑ w : Fin n → X × Z,
          ((if D < separableBlockDistortion n d
                (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
              (iidProdLaw n p w).toReal else 0) +
            ((iidProdLaw n p w).toReal *
              (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
                separableBlockDistortion n td
                  (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2) :=
        Finset.sum_le_sum fun w _ ↦ hpt w
    _ = indirectExcessProb p (separableBlockDistortion n d) D C +
          (∑ w : Fin n → X × Z, (iidProdLaw n p w).toReal *
            (separableBlockDistortion n d (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) -
              separableBlockDistortion n td
                (fun i ↦ (w i).2) (C.reconstruct fun i ↦ (w i).2)) ^ 2) / δ ^ 2 := by
        rw [Finset.sum_add_distrib, indirectExcessProb_def, ← Finset.sum_div]
    _ ≤ indirectExcessProb p (separableBlockDistortion n d) D C +
          (4 * B ^ 2 / (n : ℝ)) / δ ^ 2 :=
        add_le_add le_rfl
          (div_le_div_of_nonneg_right
            (sum_iidProdLaw_mul_separableBlockDistortion_sub_sq_le hn p hB hd C) hδ2_pos.le)
    _ = indirectExcessProb p (separableBlockDistortion n d) D C +
          4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by
        rw [div_div]

/-- **Operational average-distortion indirect-to-direct equivalence**: under separable block
distortions, `(R, D)` is indirectly average-distortion achievable for `(p, d)` iff `(R, D)` is
directly average-distortion achievable for `(p.map Prod.snd, indirectAmendedDist p d)`. -/
theorem isIndirectAvgAchievable_separable_iff_directAvgAchievable_map_snd
    (p : PMF (X × Z)) (d : X → Y → ℝ) (R D : ℝ) :
    IsIndirectAvgAchievable p (fun n ↦ separableBlockDistortion n d) R D ↔
      IsDirectAvgAchievable (p.map Prod.snd)
        (fun n ↦ separableBlockDistortion n (indirectAmendedDist p d)) R D := by
  simp only [isIndirectAvgAchievable_def, isDirectAvgAchievable_def,
    indirectAvgDistortion_separable_eq_directAvgDistortion]

/-- **Operational excess-distortion indirect-to-direct equivalence** under uniformly bounded
single-letter distortion `|d| ≤ B`. -/
theorem isIndirectExcessAchievable_separable_iff_directExcessAchievable_map_snd
    (p : PMF (X × Z)) {d : X → Y → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ x y, |d x y| ≤ B)
    (R D : ℝ) :
    IsIndirectExcessAchievable p (fun n ↦ separableBlockDistortion n d) R D ↔
      IsDirectExcessAchievable (p.map Prod.snd)
        (fun n ↦ separableBlockDistortion n (indirectAmendedDist p d)) R D := by
  constructor
  · rintro ⟨hR0, hex⟩
    refine ⟨hR0, fun γ hγ ↦ ?_⟩
    obtain ⟨M, C, hM, hRlim, hprob⟩ := hex (γ / 2) (half_pos hγ)
    refine ⟨M, C, hM, hRlim, ?_⟩
    have htail : Tendsto (fun n : ℕ ↦ (4 * B ^ 2 / (γ / 2) ^ 2) * (1 / (n : ℝ)))
        atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 4 * B ^ 2 / (γ / 2) ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at h
      exact h
    have hsum := hprob.add htail
    rw [add_zero] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · exact Eventually.of_forall fun n ↦ directExcessProb_nonneg _ _ _ _
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hcup := directExcessProb_le_indirectExcessProb_add hn p hB hd
        (D + γ / 2) (half_pos hγ) (C n)
      have hD_eq : D + γ / 2 + γ / 2 = D + γ := by ring
      rw [hD_eq] at hcup
      refine hcup.trans_eq ?_
      rw [div_mul_div_comm, mul_one, mul_comm (n : ℝ)]
  · rintro ⟨hR0, hex⟩
    refine ⟨hR0, fun γ hγ ↦ ?_⟩
    obtain ⟨M, C, hM, hRlim, hprob⟩ := hex (γ / 2) (half_pos hγ)
    refine ⟨M, C, hM, hRlim, ?_⟩
    have htail : Tendsto (fun n : ℕ ↦ (4 * B ^ 2 / (γ / 2) ^ 2) * (1 / (n : ℝ)))
        atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 4 * B ^ 2 / (γ / 2) ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at h
      exact h
    have hsum := hprob.add htail
    rw [add_zero] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · exact Eventually.of_forall fun n ↦ indirectExcessProb_nonneg _ _ _ _
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hcup := indirectExcessProb_le_directExcessProb_add hn p hB hd
        (D + γ / 2) (half_pos hγ) (C n)
      have hD_eq : D + γ / 2 + γ / 2 = D + γ := by ring
      rw [hD_eq] at hcup
      refine hcup.trans_eq ?_
      rw [div_mul_div_comm, mul_one, mul_comm (n : ℝ)]

/-- **Dobrushin–Tsybakov operational average RDF reduction**:
`opIndirectRDF p d^n D = opDirectRDF (p.map Prod.snd) \tilde{d}^n D`. -/
theorem opIndirectRDF_separable_eq_opDirectRDF_map_snd
    (p : PMF (X × Z)) (d : X → Y → ℝ) (D : ℝ) :
    opIndirectRDF p (fun n ↦ separableBlockDistortion n d) D =
      opDirectRDF (p.map Prod.snd)
        (fun n ↦ separableBlockDistortion n (indirectAmendedDist p d)) D := by
  simp only [opIndirectRDF_def, opDirectRDF_def,
    isIndirectAvgAchievable_separable_iff_directAvgAchievable_map_snd]

/-- **Dobrushin–Tsybakov operational excess RDF reduction** under bounded single-letter
distortion `|d| ≤ B`:
`opIndirectExcessRDF p d^n D = opDirectExcessRDF (p.map Prod.snd) \tilde{d}^n D`. -/
theorem opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd
    (p : PMF (X × Z)) {d : X → Y → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ x y, |d x y| ≤ B)
    (D : ℝ) :
    opIndirectExcessRDF p (fun n ↦ separableBlockDistortion n d) D =
      opDirectExcessRDF (p.map Prod.snd)
        (fun n ↦ separableBlockDistortion n (indirectAmendedDist p d)) D := by
  simp only [opIndirectExcessRDF_def, opDirectExcessRDF_def,
    isIndirectExcessAchievable_separable_iff_directExcessAchievable_map_snd p hB hd]

end MultiLetterCoupling

end InformationTheory

end
