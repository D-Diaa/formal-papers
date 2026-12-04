module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusModel
public import PaperLib.Analysis.OperatorAlgebraClassification.BottLoop

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Commutative Torus Loop Isomorphism

Establishes the canonical $C^*$-isomorphism
`torusZeroSuccEquiv : TorusModel (n + 1) 0 ≃⋆ₐ[ℂ] UnitalLoop (TorusModel n 0)`
together with the fiberwise integral trace identity `torusTrace_eq_integral_torusZeroSuccEquiv`,
proved via finite Parseval on `HilbertZ` and Fejér approximation (`exists_laurentPoly_norm_sub_lt`).

## Main declarations

- **Circle phase loop unitary**: `CStarAlgebra.circlePhaseLoop_mem_unitary`,
  `CStarAlgebra.circlePhaseLoopUnitary`, `CStarAlgebra.coe_circlePhaseLoopUnitary`,
  `CStarAlgebra.circlePhaseLoopUnitary_zpow_apply`.
- **Loop homomorphism & isomorphism**: `CStarAlgebra.exists_torusZeroSuccHom`,
  `CStarAlgebra.torusZeroSuccHom`, `CStarAlgebra.torusZeroSuccHom_isometry`,
  `CStarAlgebra.torusZeroSuccHom_surjective`, `CStarAlgebra.torusZeroSuccEquiv`,
  `CStarAlgebra.torusTrace_eq_integral_torusZeroSuccEquiv`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology Matrix InnerProductSpace
open MeasureTheory

namespace CStarAlgebra

section TorusZeroLoop

private lemma intervalIntegral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      have h : IntervalIntegrable (∑ j ∈ s, f j) volume a b :=
        IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      exact h.congr fun t _ ↦ by simp [Finset.sum_apply]
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_circlePhase_zpow (k : ℤ) :
    Continuous fun t : ℝ ↦ circlePhase t ^ k := by
  have heq : (fun t : ℝ ↦ circlePhase t ^ k) = fun t : ℝ ↦ circlePhase ((k : ℝ) * t) :=
    funext (circlePhase_zpow k)
  rw [heq]
  exact continuous_circlePhase.comp (continuous_const.mul continuous_id)

/-- The circle phase loop `circlePhaseLoop R` is a unitary element of `UnitalLoop R`. -/
lemma circlePhaseLoop_mem_unitary (R : Type*) [CStarAlgebra R] :
    circlePhaseLoop R ∈ unitary (UnitalLoop R) := by
  have h1 : star (circlePhaseLoop R) * circlePhaseLoop R = 1 := UnitalLoop.ext fun t ↦ by
    change star (circlePhase (t : ℝ) • (1 : R)) * (circlePhase (t : ℝ) • (1 : R)) = 1
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, star_circlePhase, circlePhase_neg,
      inv_mul_cancel₀ (circlePhase_ne_zero _), one_smul]
  have h2 : circlePhaseLoop R * star (circlePhaseLoop R) = 1 := UnitalLoop.ext fun t ↦ by
    change (circlePhase (t : ℝ) • (1 : R)) * star (circlePhase (t : ℝ) • (1 : R)) = 1
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, star_circlePhase, circlePhase_neg,
      mul_inv_cancel₀ (circlePhase_ne_zero _), one_smul]
  exact Unitary.mem_iff.mpr ⟨h1, h2⟩

/-- Canonical unitary $t \mapsto e^{2\pi i t} \cdot 1$ in `unitary (UnitalLoop R)`. -/
noncomputable def circlePhaseLoopUnitary (R : Type*) [CStarAlgebra R] :
    unitary (UnitalLoop R) :=
  ⟨circlePhaseLoop R, circlePhaseLoop_mem_unitary R⟩

/-- Coercion of `circlePhaseLoopUnitary R` to `UnitalLoop R` is `circlePhaseLoop R`. -/
@[simp] lemma coe_circlePhaseLoopUnitary (R : Type*) [CStarAlgebra R] :
    (circlePhaseLoopUnitary R : UnitalLoop R) = circlePhaseLoop R := rfl

/-- Evaluation of integer powers of `circlePhaseLoopUnitary R` at $t \in [0, 1]$. -/
lemma circlePhaseLoopUnitary_zpow_apply {R : Type*} [CStarAlgebra R] (k : ℤ) (t : unitInterval) :
    (((circlePhaseLoopUnitary R ^ k : unitary (UnitalLoop R)) :
        UnitalLoop R).toContinuousMap t) = circlePhase (t : ℝ) ^ k • (1 : R) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Submonoid.coe_mul, UnitalLoop.toContinuousMap_mul,
      ContinuousMap.mul_apply, ih, coe_circlePhaseLoopUnitary]
    change (circlePhase (t : ℝ) ^ (m : ℤ) • (1 : R)) * (circlePhase (t : ℝ) • (1 : R)) = _
    rw [smul_mul_smul_comm, mul_one, zpow_add_one₀ (circlePhase_ne_zero _)]
  | pred m ih =>
    rw [zpow_sub_one, Submonoid.coe_mul, UnitalLoop.toContinuousMap_mul,
      ContinuousMap.mul_apply, ih]
    have hinv : (((circlePhaseLoopUnitary R)⁻¹ : unitary (UnitalLoop R)) :
        UnitalLoop R).toContinuousMap t = (circlePhase (t : ℝ))⁻¹ • (1 : R) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star, UnitalLoop.toContinuousMap_star,
        ContinuousMap.star_apply, coe_circlePhaseLoopUnitary]
      change star (circlePhase (t : ℝ) • (1 : R)) = _
      rw [star_smul, star_one, star_circlePhase, circlePhase_neg]
    rw [hinv, smul_mul_smul_comm, mul_one, zpow_sub_one₀ (circlePhase_ne_zero _)]

/-- Existence of a unital $*$-homomorphism `TorusModel (n + 1) 0 →⋆ₐ[ℂ] UnitalLoop (TorusModel n 0)`
sending the first $n$ generators to constant loops and the last generator to `circlePhaseLoop`. -/
lemma exists_torusZeroSuccHom (n : ℕ) :
    ∃ φ : TorusModel (n + 1) 0 →⋆ₐ[ℂ] UnitalLoop (TorusModel n 0),
      (∀ i : Fin n, φ (torusGen (n + 1) 0 i.castSucc : TorusModel (n + 1) 0) =
        UnitalLoop.const (TorusModel n 0) (torusGen n 0 i : TorusModel n 0)) ∧
      φ (torusGen (n + 1) 0 (Fin.last n) : TorusModel (n + 1) 0) =
        circlePhaseLoop (TorusModel n 0) := by
  let v : Fin (n + 1) → unitary (UnitalLoop (TorusModel n 0)) :=
    Fin.lastCases (circlePhaseLoopUnitary (TorusModel n 0))
      (fun i ↦ Unitary.mapStarAlgHom (UnitalLoop.const (TorusModel n 0)) (torusGen n 0 i))
  have hv_last : (v (Fin.last n) : UnitalLoop (TorusModel n 0)) =
      circlePhaseLoop (TorusModel n 0) := by
    simp [v]
  have hv_cast : ∀ i : Fin n, (v i.castSucc : UnitalLoop (TorusModel n 0)) =
      UnitalLoop.const (TorusModel n 0) (torusGen n 0 i : TorusModel n 0) := fun i ↦ by
    simp [v]
  have hv : ∀ j k : Fin (n + 1),
      (v j : UnitalLoop (TorusModel n 0)) * (v k : UnitalLoop (TorusModel n 0)) =
        torusPhase ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j k) •
          ((v k : UnitalLoop (TorusModel n 0)) * (v j : UnitalLoop (TorusModel n 0))) := by
    intro j k
    simp only [Matrix.zero_apply, torusPhase_zero, one_smul]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · refine Fin.lastCases rfl (fun l ↦ ?_) k
      rw [hv_last, hv_cast l]
      refine UnitalLoop.ext fun t ↦ ?_
      change (circlePhase (t : ℝ) • (1 : TorusModel n 0)) * (torusGen n 0 l : TorusModel n 0) =
        (torusGen n 0 l : TorusModel n 0) * (circlePhase (t : ℝ) • (1 : TorusModel n 0))
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · refine Fin.lastCases ?_ (fun l ↦ ?_) k
      · rw [hv_last, hv_cast i]
        refine UnitalLoop.ext fun t ↦ ?_
        change (torusGen n 0 i : TorusModel n 0) * (circlePhase (t : ℝ) • (1 : TorusModel n 0)) =
          (circlePhase (t : ℝ) • (1 : TorusModel n 0)) * (torusGen n 0 i : TorusModel n 0)
        rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      · rw [hv_cast i, hv_cast l]
        refine UnitalLoop.ext fun t ↦ ?_
        change (torusGen n 0 i : TorusModel n 0) * (torusGen n 0 l : TorusModel n 0) =
          (torusGen n 0 l : TorusModel n 0) * (torusGen n 0 i : TorusModel n 0)
        simpa [torusPhase_zero] using
          torusGen_twist (Matrix.isAlternating_zero (I := Fin n) (R := ℝ)) i l
  obtain ⟨φ, hφ⟩ := torusModel_exists_lift
    (Matrix.isAlternating_zero (I := Fin (n + 1)) (R := ℝ)) v hv
  refine ⟨φ, fun i ↦ (hφ i.castSucc).trans (hv_cast i), (hφ (Fin.last n)).trans hv_last⟩

/-- Canonical unital $*$-homomorphism `TorusModel (n + 1) 0 →⋆ₐ[ℂ] UnitalLoop (TorusModel n 0)`. -/
noncomputable def torusZeroSuccHom (n : ℕ) :
    TorusModel (n + 1) 0 →⋆ₐ[ℂ] UnitalLoop (TorusModel n 0) :=
  (exists_torusZeroSuccHom n).choose

/-- `torusZeroSuccHom n` sends each embedded generator `i.castSucc` to the constant loop. -/
lemma torusZeroSuccHom_gen_castSucc (n : ℕ) (i : Fin n) :
    torusZeroSuccHom n (torusGen (n + 1) 0 i.castSucc : TorusModel (n + 1) 0) =
      UnitalLoop.const (TorusModel n 0) (torusGen n 0 i : TorusModel n 0) :=
  (exists_torusZeroSuccHom n).choose_spec.1 i

/-- `torusZeroSuccHom n` sends the last generator `Fin.last n` to `circlePhaseLoop`. -/
lemma torusZeroSuccHom_gen_last (n : ℕ) :
    torusZeroSuccHom n (torusGen (n + 1) 0 (Fin.last n) : TorusModel (n + 1) 0) =
      circlePhaseLoop (TorusModel n 0) :=
  (exists_torusZeroSuccHom n).choose_spec.2

/-- `torusZeroSuccHom n` sends `torusStepIncl 0 a` to the constant loop at `a`. -/
lemma torusZeroSuccHom_stepIncl (n : ℕ) (a : TorusModel n 0) :
    torusZeroSuccHom n (torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a) =
      UnitalLoop.const (TorusModel n 0) a := by
  have hhom : (torusZeroSuccHom n).comp
      (torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      UnitalLoop.const (TorusModel n 0) :=
    torusModel_ext fun i ↦ by
      have hgen : torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          (torusGen n (torusSubMat (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i : _) =
          (torusGen (n + 1) 0 i.castSucc : TorusModel (n + 1) 0) :=
        (torusGen_castSucc (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i).symm
      change torusZeroSuccHom n
        (torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          (torusGen n (torusSubMat (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i : _)) = _
      rw [hgen]
      exact torusZeroSuccHom_gen_castSucc n i
  exact DFunLike.congr_fun hhom a

/-- `torusZeroSuccHom n` sends integer powers of the last generator to powers of the phase loop. -/
lemma torusZeroSuccHom_gen_last_zpow (n : ℕ) (k : ℤ) :
    torusZeroSuccHom n
        ((torusGen (n + 1) 0 (Fin.last n) ^ k : unitary (TorusModel (n + 1) 0)) :
          TorusModel (n + 1) 0) =
      ((circlePhaseLoopUnitary (TorusModel n 0) ^ k : unitary (UnitalLoop (TorusModel n 0))) :
        UnitalLoop (TorusModel n 0)) := by
  have hu : Unitary.mapStarAlgHom (torusZeroSuccHom n) (torusGen (n + 1) 0 (Fin.last n)) =
      circlePhaseLoopUnitary (TorusModel n 0) :=
    Subtype.ext (torusZeroSuccHom_gen_last n)
  have hz : Unitary.mapStarAlgHom (torusZeroSuccHom n)
      (torusGen (n + 1) 0 (Fin.last n) ^ k) =
      circlePhaseLoopUnitary (TorusModel n 0) ^ k := by
    rw [map_zpow, hu]
  exact congrArg Subtype.val hz

/-- Pointwise evaluation of `torusZeroSuccHom n` on a Laurent step polynomial. -/
lemma torusZeroSuccHom_stepPoly_apply (n : ℕ)
    (c : ℤ →₀ TorusModel n (torusSubMat (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)))
    (t : unitInterval) :
    (torusZeroSuccHom n
        (torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) c)).toContinuousMap t =
      c.sum fun k a ↦ circlePhase (t : ℝ) ^ k • (a : TorusModel n 0) := by
  rw [torusStepPoly_eq_sum, Finsupp.sum, Finsupp.sum, map_sum]
  have hsum : ∀ (s : Finset ℤ) (g : ℤ → UnitalLoop (TorusModel n 0)),
      (∑ k ∈ s, g k).toContinuousMap t = ∑ k ∈ s, (g k).toContinuousMap t := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, UnitalLoop.toContinuousMap_add,
        ContinuousMap.add_apply, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hincl : torusZeroSuccHom n (torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c k)) =
      UnitalLoop.const (TorusModel n 0) (c k : TorusModel n 0) :=
    torusZeroSuccHom_stepIncl n (c k)
  rw [map_mul, torusZeroSuccHom_gen_last_zpow, hincl,
    UnitalLoop.toContinuousMap_mul, ContinuousMap.mul_apply,
    circlePhaseLoopUnitary_zpow_apply]
  let ak : TorusModel n 0 := c k
  change (circlePhase (t : ℝ) ^ k • (1 : TorusModel n 0)) * ak = circlePhase (t : ℝ) ^ k • ak
  rw [smul_mul_assoc, one_mul]

private lemma parseval_finset_hilbertZ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset ℤ) (v : ℤ → H) :
    ∫ t in (0 : ℝ)..1, ‖∑ j ∈ S, circlePhase t ^ j • v j‖ ^ 2 =
      ∑ j ∈ S, ‖v j‖ ^ 2 := by
  have hre : ∀ x : H, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    change ‖x‖ ^ 2 = ((‖x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hre]
  have hint : ∀ (j l : ℤ), IntervalIntegrable
      (fun t : ℝ ↦ (circlePhase t ^ (l - j)) * ⟪v j, v l⟫_ℂ) volume 0 1 := fun j l ↦
    ((continuous_circlePhase_zpow (l - j)).mul continuous_const).intervalIntegrable 0 1
  have hexpand : ∀ t : ℝ,
      ⟪∑ j ∈ S, circlePhase t ^ j • v j, ∑ l ∈ S, circlePhase t ^ l • v l⟫_ℂ =
        ∑ j ∈ S, ∑ l ∈ S, circlePhase t ^ (l - j) * ⟪v j, v l⟫_ℂ := fun t ↦ by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_zpow₀, star_circlePhase, circlePhase_neg, inv_zpow',
      ← mul_assoc, mul_comm (circlePhase t ^ (-j)), ← zpow_add₀ (circlePhase_ne_zero t),
      ← sub_eq_add_neg]
  have hci : IntervalIntegrable
      (fun t : ℝ ↦ ⟪∑ j ∈ S, circlePhase t ^ j • v j, ∑ l ∈ S, circlePhase t ^ l • v l⟫_ℂ)
      volume 0 1 := by
    have hsum : IntervalIntegrable
        (∑ j ∈ S, ∑ l ∈ S, fun t : ℝ ↦ circlePhase t ^ (l - j) * ⟪v j, v l⟫_ℂ) volume 0 1 :=
      IntervalIntegrable.sum S fun j _ ↦ IntervalIntegrable.sum S fun l _ ↦ hint j l
    exact hsum.congr fun t _ ↦ by
      rw [hexpand t]
      simp [Finset.sum_apply]
  have hcomm : (∫ t in (0 : ℝ)..1,
        (⟪∑ j ∈ S, circlePhase t ^ j • v j, ∑ l ∈ S, circlePhase t ^ l • v l⟫_ℂ).re) =
      (∫ t in (0 : ℝ)..1,
        ⟪∑ j ∈ S, circlePhase t ^ j • v j, ∑ l ∈ S, circlePhase t ^ l • v l⟫_ℂ).re :=
    Complex.reCLM.intervalIntegral_comp_comm hci
  rw [hcomm]
  have hval : ∫ t in (0 : ℝ)..1,
      ⟪∑ j ∈ S, circlePhase t ^ j • v j, ∑ l ∈ S, circlePhase t ^ l • v l⟫_ℂ =
      ∑ j ∈ S, ⟪v j, v j⟫_ℂ := by
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum S _ fun j _ ↦ by
      have h : IntervalIntegrable (∑ l ∈ S, fun t : ℝ ↦ circlePhase t ^ (l - j) * ⟪v j, v l⟫_ℂ)
          volume 0 1 := IntervalIntegrable.sum S fun l _ ↦ hint j l
      exact h.congr fun t _ ↦ by simp [Finset.sum_apply]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral_finset_sum S _ fun l _ ↦ hint j l, Finset.sum_eq_single j]
    · simp only [sub_self, zpow_zero, one_mul, intervalIntegral.integral_const, sub_zero,
        one_smul]
    · intro l _ hlj
      rw [intervalIntegral.integral_mul_const, integral_circlePhase_zpow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (sub_ne_zero.mpr hlj)), zero_mul]
    · intro hnj; exact absurd hj hnj
  rw [hval, Complex.re_sum]

private lemma coordEvalZ_finset_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset ℤ) (v : ℤ → H) (m : ℤ) :
    coordEvalZ H m (∑ j ∈ S, coordInclZ H j (v j)) = if m ∈ S then v m else 0 := by
  rw [map_sum]
  have hterm : ∀ j : ℤ, coordEvalZ H m (coordInclZ H j (v j)) = if j = m then v j else 0 :=
    fun j ↦ by
      change (coordEvalZ H m).comp (coordInclZ H j) (v j) = _
      rw [coordEvalZ_comp_coordInclZ]
      by_cases h : j = m
      · subst h; simp
      · simp [h, Ne.symm h]
  simp_rw [hterm, Finset.sum_ite_eq']

private lemma norm_sq_finset_sum_coordInclZ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Finset ℤ) (v : ℤ → H) :
    ‖∑ j ∈ S, coordInclZ H j (v j)‖ ^ 2 = ∑ j ∈ S, ‖v j‖ ^ 2 := by
  have hsum := hasSum_norm_sq_hilbertZ (∑ j ∈ S, coordInclZ H j (v j))
  have hfin : HasSum (fun m : ℤ ↦ ‖(∑ j ∈ S, coordInclZ H j (v j)) m‖ ^ 2)
      (∑ j ∈ S, ‖v j‖ ^ 2) := by
    have h1 : HasSum (fun m : ℤ ↦ if m ∈ S then ‖v m‖ ^ 2 else 0) (∑ j ∈ S, ‖v j‖ ^ 2) := by
      have h0 : ∀ m : ℤ, m ∉ S → (if m ∈ S then ‖v m‖ ^ 2 else 0) = 0 := fun m hm ↦ by simp [hm]
      have h : HasSum (fun m : ℤ ↦ if m ∈ S then ‖v m‖ ^ 2 else 0)
          (∑ j ∈ S, if j ∈ S then ‖v j‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero h0
      have hseq : ∑ j ∈ S, (if j ∈ S then ‖v j‖ ^ 2 else 0) = ∑ j ∈ S, ‖v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rwa [hseq] at h
    refine h1.congr_fun fun m ↦ ?_
    have hm : (∑ j ∈ S, coordInclZ H j (v j)) m = if m ∈ S then v m else 0 :=
      coordEvalZ_finset_sum S v m
    rw [hm]
    split_ifs <;> simp
  exact hsum.unique hfin

private lemma torusZeroSuccHom_poly_norm_le (n : ℕ)
    (c : ℤ →₀ TorusModel n (torusSubMat (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))) :
    ‖torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) c‖ ≤
      ‖torusZeroSuccHom n (torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) c)‖ := by
  let θ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 0
  let H := TorusHilbert n
  let π := torusRep n (torusSubMat θ₀)
  let α := torusGauge n (torusSubMat θ₀) (torusLastRow θ₀)
  let p := torusStepPoly θ₀ c
  let T : HilbertZ H →L[ℂ] HilbertZ H := CrossedProductZ.val π α p
  have hT_eq : T = crossedPoly π α c := rfl
  have hα_step : ∀ a : TorusModel n (torusSubMat θ₀), α a = a := fun a ↦
    torusGauge_zero n (torusSubMat θ₀) a
  have hα_id : ∀ (k : ℤ) (a : TorusModel n (torusSubMat θ₀)), autZp α k a = a := fun k a ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [autPow_apply_succ, ih, hα_step]
    | pred m ih =>
      rw [autPow_apply_pred, ih]
      exact α.injective (by change α (α.symm a) = α a; rw [α.apply_symm_apply, hα_step])
  change ‖T‖ ≤ ‖torusZeroSuccHom n p‖
  refine T.opNorm_le_bound (norm_nonneg _) fun ξ ↦ ?_
  have hfin : ∀ (S : Finset ℤ) (v : ℤ → H),
      ‖T (∑ j ∈ S, coordInclZ H j (v j))‖ ≤
        ‖torusZeroSuccHom n p‖ * ‖∑ j ∈ S, coordInclZ H j (v j)‖ := fun S v ↦ by
    let η : HilbertZ H := ∑ j ∈ S, coordInclZ H j (v j)
    let S' : Finset ℤ := c.support.biUnion fun k ↦ S.image fun j ↦ k + j
    have hη_coord : ∀ m : ℤ, coordEvalZ H m η = if m ∈ S then v m else 0 := fun m ↦
      coordEvalZ_finset_sum S v m
    have hTη_coord : ∀ m : ℤ, coordEvalZ H m (T η) =
        ∑ k ∈ c.support, π (c k) (coordEvalZ H (m - k) η) := fun m ↦ by
      rw [hT_eq, crossedPoly_def, Finsupp.sum]
      change coordEvalZ H m ((∑ k ∈ c.support, bilatShiftPow H k * regularRep π α (c k)) η) = _
      rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (bilatShiftPow H k (regularRep π α (c k) η)) m = _
      rw [bilatShiftPow_apply, regularRep_apply, hα_id]
      rfl
    have hTη_supp : ∀ m : ℤ, m ∉ S' → coordEvalZ H m (T η) = 0 := fun m hm ↦ by
      rw [hTη_coord]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hmk : m - k ∉ S := fun hmem ↦ hm <| Finset.mem_biUnion.mpr
        ⟨k, hk, Finset.mem_image.mpr ⟨m - k, hmem, by abel⟩⟩
      rw [hη_coord (m - k), ite_eq_right_iff.mpr (fun h ↦ absurd h hmk), map_zero]
    have hTη_eq : T η = ∑ m ∈ S', coordInclZ H m (coordEvalZ H m (T η)) := by
      ext m
      change coordEvalZ H m (T η) = coordEvalZ H m (∑ r ∈ S', coordInclZ H r (coordEvalZ H r (T η)))
      rw [coordEvalZ_finset_sum]
      by_cases hm : m ∈ S'
      · simp [hm]
      · simp [hm, hTη_supp m hm]
    have hhat : ∀ t : unitInterval,
        (∑ m ∈ S', circlePhase (t : ℝ) ^ m • coordEvalZ H m (T η)) =
          π ((torusZeroSuccHom n p).toContinuousMap t)
            (∑ j ∈ S, circlePhase (t : ℝ) ^ j • v j) := fun t ↦ by
      have hval_t : (torusZeroSuccHom n p).toContinuousMap t =
          ∑ k ∈ c.support, circlePhase (t : ℝ) ^ k • (c k : TorusModel n (torusSubMat θ₀)) := by
        simpa [Finsupp.sum] using torusZeroSuccHom_stepPoly_apply n c t
      have hpi_sum : π ((torusZeroSuccHom n p).toContinuousMap t)
          (∑ j ∈ S, circlePhase (t : ℝ) ^ j • v j) =
          ∑ k ∈ c.support, (π (circlePhase (t : ℝ) ^ k • c k))
            (∑ j ∈ S, circlePhase (t : ℝ) ^ j • v j) := by
        rw [hval_t, map_sum π, FunLike.coe_sum, Finset.sum_apply]
      rw [hpi_sum]
      calc ∑ m ∈ S', circlePhase (t : ℝ) ^ m • coordEvalZ H m (T η)
          = ∑ m ∈ S', ∑ k ∈ c.support,
              circlePhase (t : ℝ) ^ m • π (c k) (coordEvalZ H (m - k) η) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hTη_coord, Finset.smul_sum]
        _ = ∑ k ∈ c.support, ∑ m ∈ S',
              circlePhase (t : ℝ) ^ m • π (c k) (coordEvalZ H (m - k) η) := Finset.sum_comm
        _ = ∑ k ∈ c.support, ∑ j ∈ S,
              circlePhase (t : ℝ) ^ (k + j) • π (c k) (v j) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hsub : S.image (fun j ↦ k + j) ⊆ S' :=
              Finset.subset_biUnion_of_mem (fun r ↦ S.image fun j ↦ r + j) hk
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab)]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [add_sub_cancel_left, hη_coord j, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
            · intro m _ hm_not
              have hmk : m - k ∉ S := fun hmem ↦
                hm_not (Finset.mem_image.mpr ⟨m - k, hmem, by abel⟩)
              rw [hη_coord (m - k), ite_eq_right_iff.mpr (fun h ↦ absurd h hmk),
                map_zero, smul_zero]
        _ = ∑ k ∈ c.support, (π (circlePhase (t : ℝ) ^ k • c k))
              (∑ j ∈ S, circlePhase (t : ℝ) ^ j • v j) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_smul, zpow_add₀ (circlePhase_ne_zero _)]
    have hhat' : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        ‖∑ m ∈ S', circlePhase t ^ m • coordEvalZ H m (T η)‖ ^ 2 ≤
          ‖torusZeroSuccHom n p‖ ^ 2 * ‖∑ j ∈ S, circlePhase t ^ j • v j‖ ^ 2 := fun t ht ↦ by
      let tI : unitInterval := ⟨t, ht⟩
      have h1 := hhat tI
      change (∑ m ∈ S', circlePhase t ^ m • coordEvalZ H m (T η)) =
        π ((torusZeroSuccHom n p).toContinuousMap tI)
          (∑ j ∈ S, circlePhase t ^ j • v j) at h1
      rw [h1]
      have hle1 : ‖π ((torusZeroSuccHom n p).toContinuousMap tI)
          (∑ j ∈ S, circlePhase t ^ j • v j)‖ ≤
          ‖torusZeroSuccHom n p‖ * ‖∑ j ∈ S, circlePhase t ^ j • v j‖ := by
        calc ‖π ((torusZeroSuccHom n p).toContinuousMap tI)
                (∑ j ∈ S, circlePhase t ^ j • v j)‖
            ≤ ‖π ((torusZeroSuccHom n p).toContinuousMap tI)‖ *
                ‖∑ j ∈ S, circlePhase t ^ j • v j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(torusZeroSuccHom n p).toContinuousMap tI‖ *
                ‖∑ j ∈ S, circlePhase t ^ j • v j‖ :=
              mul_le_mul_of_nonneg_right
                (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _) (norm_nonneg _)
          _ ≤ ‖torusZeroSuccHom n p‖ * ‖∑ j ∈ S, circlePhase t ^ j • v j‖ :=
              mul_le_mul_of_nonneg_right (UnitalLoop.norm_apply_le _ tI) (norm_nonneg _)
      have hsq := mul_self_le_mul_self (norm_nonneg _) hle1
      linarith [sq (‖π ((torusZeroSuccHom n p).toContinuousMap tI)
        (∑ j ∈ S, circlePhase t ^ j • v j)‖),
        sq (‖torusZeroSuccHom n p‖), sq (‖∑ j ∈ S, circlePhase t ^ j • v j‖)]
    have hcont_sum : ∀ (U : Finset ℤ) (w : ℤ → H),
        Continuous fun t : ℝ ↦ ‖∑ m ∈ U, circlePhase t ^ m • w m‖ ^ 2 := fun U w ↦ by
      have hc : Continuous fun t : ℝ ↦ ∑ m ∈ U, circlePhase t ^ m • w m := by
        induction U using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert m U hm ih =>
          simp_rw [Finset.sum_insert hm]
          exact ((continuous_circlePhase_zpow m).smul continuous_const).add ih
      exact (hc.norm).pow 2
    have hcontL := hcont_sum S' (fun m ↦ coordEvalZ H m (T η))
    have hcontR := hcont_sum S v
    have hsq_le : ‖T η‖ ^ 2 ≤ ‖torusZeroSuccHom n p‖ ^ 2 * ‖η‖ ^ 2 := by
      calc ‖T η‖ ^ 2
          = ∑ m ∈ S', ‖coordEvalZ H m (T η)‖ ^ 2 := by
            conv_lhs => rw [hTη_eq]
            exact norm_sq_finset_sum_coordInclZ S' fun m ↦ coordEvalZ H m (T η)
        _ = ∫ t in (0 : ℝ)..1, ‖∑ m ∈ S', circlePhase t ^ m • coordEvalZ H m (T η)‖ ^ 2 :=
            (parseval_finset_hilbertZ S' fun m ↦ coordEvalZ H m (T η)).symm
        _ ≤ ∫ t in (0 : ℝ)..1,
              ‖torusZeroSuccHom n p‖ ^ 2 * ‖∑ j ∈ S, circlePhase t ^ j • v j‖ ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one (hcontL.intervalIntegrable 0 1)
              ((continuous_const.mul hcontR).intervalIntegrable 0 1) hhat'
        _ = ‖torusZeroSuccHom n p‖ ^ 2 *
              ∫ t in (0 : ℝ)..1, ‖∑ j ∈ S, circlePhase t ^ j • v j‖ ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ = ‖torusZeroSuccHom n p‖ ^ 2 * ∑ j ∈ S, ‖v j‖ ^ 2 := by
            rw [parseval_finset_hilbertZ S v]
        _ = ‖torusZeroSuccHom n p‖ ^ 2 * ‖η‖ ^ 2 := by
            rw [norm_sq_finset_sum_coordInclZ S v]
    have hmul_sq : (‖T η‖) ^ 2 ≤ (‖torusZeroSuccHom n p‖ * ‖η‖) ^ 2 := by
      rwa [mul_pow]
    change ‖T η‖ ≤ ‖torusZeroSuccHom n p‖ * ‖η‖
    have hnonneg : 0 ≤ ‖torusZeroSuccHom n p‖ * ‖η‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (T η), hnonneg]
  have htend_trunc : Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), coordInclZ H j (ξ j))
      Filter.atTop (nhds ξ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum := hasSum_norm_sq_hilbertZ ξ
    have hlt : ‖ξ‖ ^ 2 - ε ^ 2 / 4 < ‖ξ‖ ^ 2 := by nlinarith
    have hev : ∀ᶠ s : Finset ℤ in Filter.atTop, ‖ξ‖ ^ 2 - ε ^ 2 / 4 < ∑ j ∈ s, ‖ξ j‖ ^ 2 :=
      hsum.eventually (Ioi_mem_nhds hlt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨F, hF⟩ := hev
    refine ⟨F.sup Int.natAbs, fun M hM ↦ ?_⟩
    let S := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hFS : F ⊆ S := fun j hj ↦ by
      have hle : j.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hj).trans hM
      have habs : |j| ≤ (M : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hle
      exact Finset.mem_Icc.mpr (abs_le.mp habs)
    let ζ : HilbertZ H := (∑ j ∈ S, coordInclZ H j (ξ j)) - ξ
    have hζ_coord : ∀ m : ℤ, ζ m = if m ∈ S then 0 else -(ξ m) := fun m ↦ by
      have hsub : ζ m = coordEvalZ H m (∑ j ∈ S, coordInclZ H j (ξ j)) - ξ m := rfl
      rw [hsub, coordEvalZ_finset_sum]
      split_ifs <;> simp
    have hS_hasSum : HasSum (fun m : ℤ ↦ if m ∈ S then ‖ξ m‖ ^ 2 else 0)
        (∑ j ∈ S, ‖ξ j‖ ^ 2) := by
      have h : HasSum (fun m : ℤ ↦ if m ∈ S then ‖ξ m‖ ^ 2 else 0)
          (∑ j ∈ S, if j ∈ S then ‖ξ j‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero (fun m hm ↦ by simp [hm])
      have hseq : ∑ j ∈ S, (if j ∈ S then ‖ξ j‖ ^ 2 else 0) = ∑ j ∈ S, ‖ξ j‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rwa [hseq] at h
    have hsub_sum : HasSum (fun m : ℤ ↦ ‖ζ m‖ ^ 2) (‖ξ‖ ^ 2 - ∑ j ∈ S, ‖ξ j‖ ^ 2) := by
      refine (hsum.sub hS_hasSum).congr_fun fun m ↦ ?_
      rw [hζ_coord m]
      split_ifs <;> simp
    have hnorm_sq : ‖ζ‖ ^ 2 = ‖ξ‖ ^ 2 - ∑ j ∈ S, ‖ξ j‖ ^ 2 :=
      (hasSum_norm_sq_hilbertZ ζ).unique hsub_sum
    have hS_gt : ‖ξ‖ ^ 2 - ε ^ 2 / 4 < ∑ j ∈ S, ‖ξ j‖ ^ 2 := hF S hFS
    have hζ_sq : ‖ζ‖ ^ 2 < ε ^ 2 / 4 := by linarith
    have hζ_lt : ‖ζ‖ < ε := by nlinarith [norm_nonneg ζ]
    simpa [dist_eq_norm, ζ] using hζ_lt
  have htL : Filter.Tendsto
      (fun M : ℕ ↦ ‖T (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), coordInclZ H j (ξ j))‖)
      Filter.atTop (nhds ‖T ξ‖) :=
    ((T.continuous.tendsto ξ).comp htend_trunc).norm
  have htR : Filter.Tendsto
      (fun M : ℕ ↦ ‖torusZeroSuccHom n p‖ *
        ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), coordInclZ H j (ξ j)‖)
      Filter.atTop (nhds (‖torusZeroSuccHom n p‖ * ‖ξ‖)) :=
    tendsto_const_nhds.mul htend_trunc.norm
  exact le_of_tendsto_of_tendsto htL htR
    (Filter.Eventually.of_forall fun M ↦ hfin (Finset.Icc (-(M : ℤ)) (M : ℤ)) fun j ↦ ξ j)

/-- `torusZeroSuccHom n` is an isometry from `TorusModel (n + 1) 0` into `UnitalLoop`. -/
theorem torusZeroSuccHom_isometry (n : ℕ) : Isometry (torusZeroSuccHom n) := by
  have hle : ∀ x : TorusModel (n + 1) 0, ‖x‖ ≤ ‖torusZeroSuccHom n x‖ := by
    have hclosed : IsClosed {x : TorusModel (n + 1) 0 | ‖x‖ ≤ ‖torusZeroSuccHom n x‖} :=
      isClosed_le continuous_norm ((map_continuous (torusZeroSuccHom n)).norm)
    have hsub : Set.range (torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ⊆
        {x : TorusModel (n + 1) 0 | ‖x‖ ≤ ‖torusZeroSuccHom n x‖} := by
      rintro _ ⟨c, rfl⟩
      exact torusZeroSuccHom_poly_norm_le n c
    have huniv : {x : TorusModel (n + 1) 0 | ‖x‖ ≤ ‖torusZeroSuccHom n x‖} = Set.univ :=
      Set.eq_univ_of_univ_subset
        ((dense_range_torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).closure_eq ▸
          closure_minimal hsub hclosed)
    intro x
    have hx : x ∈ {y : TorusModel (n + 1) 0 | ‖y‖ ≤ ‖torusZeroSuccHom n y‖} := by
      rw [huniv]; trivial
    exact hx
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact le_antisymm
    (NonUnitalStarAlgHom.norm_apply_le (torusZeroSuccHom n).toNonUnitalStarAlgHom (x - y))
    (hle (x - y))

/-- `torusZeroSuccHom n` is surjective onto `UnitalLoop (TorusModel n 0)`. -/
theorem torusZeroSuccHom_surjective (n : ℕ) : Function.Surjective (torusZeroSuccHom n) := by
  have hclosed : IsClosed (Set.range (torusZeroSuccHom n)) := by
    refine IsSeqClosed.isClosed fun seq y hseq htend ↦ ?_
    choose x hx using hseq
    have hcauchy_y : CauchySeq seq := htend.cauchySeq
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hcauchy_y ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_y ε hε
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      rw [← (torusZeroSuccHom_isometry n).dist_eq (x i) (x j), hx i, hx j]
      exact hN i hi j hj
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have hfx₀ : Filter.Tendsto seq Filter.atTop (nhds (torusZeroSuccHom n x₀)) := by
      have h := ((map_continuous (torusZeroSuccHom n)).tendsto x₀).comp hx₀
      exact h.congr fun i ↦ hx i
    exact ⟨x₀, tendsto_nhds_unique hfx₀ htend⟩
  have hdense : Dense (Set.range (torusZeroSuccHom n)) := by
    rw [Metric.dense_iff]
    intro f ε hε
    obtain ⟨N, c, hc⟩ := exists_laurentPoly_norm_sub_lt f (half_pos hε)
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let c' : ℤ →₀ TorusModel n (torusSubMat (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
      Finsupp.onFinset S (fun k ↦ if k ∈ S then c k else 0) fun k hk ↦ by
        by_contra hnot
        exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    let y : UnitalLoop (TorusModel n 0) :=
      torusZeroSuccHom n (torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) c')
    refine ⟨y, ?_, ⟨torusStepPoly 0 c', rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    have hy_apply : ∀ t : unitInterval,
        y.toContinuousMap t = ∑ k ∈ S, circlePhase (t : ℝ) ^ k • c k := fun t ↦ by
      rw [torusZeroSuccHom_stepPoly_apply, Finsupp.sum]
      have hsub : c'.support ⊆ S := Finsupp.support_onFinset_subset
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [c', Finsupp.onFinset_apply, hk, ↓reduceIte]
        rfl
      · intro k _ hk
        rw [Finsupp.notMem_support_iff.mp hk, smul_zero]
    have hnorm_le : ‖f - y‖ ≤ ε / 2 := by
      change ‖(f - y).toContinuousMap‖ ≤ ε / 2
      rw [ContinuousMap.norm_le _ (le_of_lt (half_pos hε))]
      intro t
      rw [UnitalLoop.toContinuousMap_sub, ContinuousMap.sub_apply, hy_apply t]
      exact le_of_lt (hc t)
    linarith
  have huniv : Set.range (torusZeroSuccHom n) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  intro f
  have hf : f ∈ Set.range (torusZeroSuccHom n) := by rw [huniv]; trivial
  exact hf

/-- Canonical $C^*$-isomorphism `TorusModel (n + 1) 0 ≃⋆ₐ[ℂ] UnitalLoop (TorusModel n 0)`. -/
noncomputable def torusZeroSuccEquiv (n : ℕ) :
    TorusModel (n + 1) 0 ≃⋆ₐ[ℂ] UnitalLoop (TorusModel n 0) :=
  StarAlgEquiv.ofBijective (torusZeroSuccHom n)
    ⟨(torusZeroSuccHom_isometry n).injective, torusZeroSuccHom_surjective n⟩

/-- Underlying $*$-algebra homomorphism of `torusZeroSuccEquiv n` is `torusZeroSuccHom n`. -/
@[simp] lemma torusZeroSuccEquiv_toStarAlgHom (n : ℕ) :
    (torusZeroSuccEquiv n).toStarAlgHom = torusZeroSuccHom n := rfl

/-- Evaluation of `torusZeroSuccEquiv n` agrees with `torusZeroSuccHom n`. -/
lemma torusZeroSuccEquiv_apply (n : ℕ) (x : TorusModel (n + 1) 0) :
    torusZeroSuccEquiv n x = torusZeroSuccHom n x := rfl

/-- `torusZeroSuccEquiv n` sends each embedded generator `i.castSucc` to the constant loop. -/
lemma torusZeroSuccEquiv_gen_castSucc (n : ℕ) (i : Fin n) :
    torusZeroSuccEquiv n (torusGen (n + 1) 0 i.castSucc : TorusModel (n + 1) 0) =
      UnitalLoop.const (TorusModel n 0) (torusGen n 0 i : TorusModel n 0) :=
  torusZeroSuccHom_gen_castSucc n i

/-- `torusZeroSuccEquiv n` sends the last generator `Fin.last n` to `circlePhaseLoop`. -/
lemma torusZeroSuccEquiv_gen_last (n : ℕ) :
    torusZeroSuccEquiv n (torusGen (n + 1) 0 (Fin.last n) : TorusModel (n + 1) 0) =
      circlePhaseLoop (TorusModel n 0) :=
  torusZeroSuccHom_gen_last n

/-- `torusZeroSuccEquiv n` sends `torusStepIncl 0 a` to the constant loop at `a`. -/
lemma torusZeroSuccEquiv_stepIncl (n : ℕ) (a : TorusModel n 0) :
    torusZeroSuccEquiv n (torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a) =
      UnitalLoop.const (TorusModel n 0) a :=
  torusZeroSuccHom_stepIncl n a

/-- The canonical trace on `TorusModel (n + 1) 0` equals the fiberwise integral of the trace on
`TorusModel n 0` along the loop isomorphism `torusZeroSuccEquiv n`. -/
theorem torusTrace_eq_integral_torusZeroSuccEquiv (n : ℕ) (x : TorusModel (n + 1) 0) :
    torusTrace (n + 1) 0 x =
      ∫ t in (0 : ℝ)..1, torusTrace n 0
        ((torusZeroSuccEquiv n x).toContinuousMap (Set.projIcc 0 1 zero_le_one t)) := by
  let I : TorusModel (n + 1) 0 → ℂ := fun y ↦
    ∫ t in (0 : ℝ)..1, torusTrace n 0
      ((torusZeroSuccEquiv n y).toContinuousMap (Set.projIcc 0 1 zero_le_one t))
  have hcont_f : ∀ y : TorusModel (n + 1) 0, Continuous fun t : ℝ ↦
      torusTrace n 0 ((torusZeroSuccEquiv n y).toContinuousMap (Set.projIcc 0 1 zero_le_one t)) :=
    fun y ↦ (continuous_torusTrace n 0).comp
      ((torusZeroSuccEquiv n y).toContinuousMap.continuous.comp continuous_projIcc)
  have hI_cont : Continuous I := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    have hsub : I z - I y = ∫ t in (0 : ℝ)..1, torusTrace n 0
        ((torusZeroSuccEquiv n (z - y)).toContinuousMap (Set.projIcc 0 1 zero_le_one t)) := by
      dsimp only [I]
      rw [← intervalIntegral.integral_sub ((hcont_f z).intervalIntegrable 0 1)
        ((hcont_f y).intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [map_sub, UnitalLoop.toContinuousMap_sub, ContinuousMap.sub_apply, map_sub]
    rw [hsub]
    have hle : ‖∫ t in (0 : ℝ)..1, torusTrace n 0
        ((torusZeroSuccEquiv n (z - y)).toContinuousMap (Set.projIcc 0 1 zero_le_one t))‖ ≤
        ‖z - y‖ * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
      calc ‖torusTrace n 0 ((torusZeroSuccEquiv n (z - y)).toContinuousMap
              (Set.projIcc 0 1 zero_le_one t))‖
          ≤ ‖(torusZeroSuccEquiv n (z - y)).toContinuousMap (Set.projIcc 0 1 zero_le_one t)‖ :=
            norm_torusTrace_le n 0 _
        _ ≤ ‖torusZeroSuccEquiv n (z - y)‖ := UnitalLoop.norm_apply_le _ _
        _ ≤ ‖z - y‖ :=
            NonUnitalStarAlgHom.norm_apply_le (torusZeroSuccHom n).toNonUnitalStarAlgHom (z - y)
    have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
    rw [h1, mul_one] at hle
    exact lt_of_le_of_lt hle hz
  have heq_set : IsClosed {y : TorusModel (n + 1) 0 | torusTrace (n + 1) 0 y = I y} :=
    isClosed_eq (continuous_torusTrace (n + 1) 0) hI_cont
  have hsub : Set.range (torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ⊆
      {y : TorusModel (n + 1) 0 | torusTrace (n + 1) 0 y = I y} := by
    rintro _ ⟨c, rfl⟩
    change torusTrace (n + 1) 0 (torusStepPoly 0 c) =
      ∫ t in (0 : ℝ)..1, torusTrace n 0
        ((torusZeroSuccHom n (torusStepPoly 0 c)).toContinuousMap (Set.projIcc 0 1 zero_le_one t))
    rw [torusTrace_succ_poly]
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        torusTrace n 0 ((torusZeroSuccHom n (torusStepPoly 0 c)).toContinuousMap
          (Set.projIcc 0 1 zero_le_one t)) =
        ∑ k ∈ c.support, circlePhase t ^ k * torusTrace n (torusSubMat 0) (c k) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hval_t : (torusZeroSuccHom n (torusStepPoly 0 c)).toContinuousMap
          (Set.projIcc 0 1 zero_le_one t) =
          ∑ k ∈ c.support, circlePhase t ^ k • (c k : TorusModel n 0) := by
        have hproj : ((Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
        simpa [Finsupp.sum, hproj] using
          torusZeroSuccHom_stepPoly_apply n c (Set.projIcc 0 1 zero_le_one t)
      rw [hval_t]
      change torusTrace n (torusSubMat 0) (∑ k ∈ c.support, circlePhase t ^ k • c k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_congr hcongr]
    have hint : ∀ k : ℤ, IntervalIntegrable
        (fun t : ℝ ↦ circlePhase t ^ k * torusTrace n (torusSubMat 0) (c k)) volume 0 1 := fun k ↦
      ((continuous_circlePhase_zpow k).mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral_finset_sum c.support _ fun k _ ↦ hint k]
    by_cases h0 : (0 : ℤ) ∈ c.support
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [intervalIntegral.integral_const]
      · intro k _ hk
        rw [intervalIntegral.integral_mul_const, integral_circlePhase_zpow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_mul]
      · intro hnot; exact absurd h0 hnot
    · rw [Finsupp.notMem_support_iff.mp h0, map_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ 0 := fun heq ↦ h0 (heq ▸ hk)
      rw [intervalIntegral.integral_mul_const, integral_circlePhase_zpow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  have huniv : {y : TorusModel (n + 1) 0 | torusTrace (n + 1) 0 y = I y} = Set.univ :=
    Set.eq_univ_of_univ_subset
      ((dense_range_torusStepPoly (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).closure_eq ▸
        closure_minimal hsub heq_set)
  have hx : x ∈ {y : TorusModel (n + 1) 0 | torusTrace (n + 1) 0 y = I y} := by
    rw [huniv]; trivial
  exact hx

end TorusZeroLoop

end CStarAlgebra
