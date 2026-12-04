module

public import PaperLib.Analysis.Approximation.ReluNetwork.HolderApproximation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ReLU Network Approximation of Composite Hölder Functions

Constructs explicit `1`-weight-bounded (`IsWeightBounded _ 1`) deep ReLU networks with uniform
architecture `(L, p, s)` depending only on `(q, d, t, β, K, δ)` approximating any hierarchical
composite Hölder function `g ∈ CompositeHolderClass q d t β a₀ b₀ K` uniformly on
`closedBox (d 0) a₀ b₀` within `δ ∈ (0, 1]`, with optimal intrinsic complexity bounds:

* Depth `L ≤ C * (log δ⁻¹ + 1)`
* Width `p_j ≤ C * δ⁻¹ ^ (t_* / β_*)`
* Hidden sparsity `s ≤ C * δ⁻¹ ^ (t_* / β_*) * (log δ⁻¹ + 1)`

where `t_* = intrinsicDim q t β` and `β_* = intrinsicSmoothness q t β`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped Topology

namespace ReluNetwork

/-! ### 1. Sequential Layer Composition -/

section SeqComp

/-- Total depth obtained by sequentially composing `k + 1` ReLU architectures of depths
`L 0, …, L k` via `compArch`. -/
def compPrefixDepth (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => L 0
  | k + 1 => compPrefixDepth L k + 1 + L (k + 1)

/-- Closed-form sum `k + ∑ i ∈ Finset.range (k + 1), L i` for `compPrefixDepth L k`. -/
theorem compPrefixDepth_eq (L : ℕ → ℕ) (k : ℕ) :
    compPrefixDepth L k = k + ∑ i ∈ Finset.range (k + 1), L i := by
  induction k with
  | zero => simp [compPrefixDepth]
  | succ k ih => rw [compPrefixDepth, ih, Finset.sum_range_succ (n := k + 1)]; omega

/-- Composed width profile for the first `k + 1` ReLU architectures `(L i, p i)`. -/
def compPrefixArch (L : ℕ → ℕ) (p : (i : ℕ) → Fin (L i + 2) → ℕ) :
    (k : ℕ) → Fin (compPrefixDepth L k + 2) → ℕ
  | 0 => p 0
  | k + 1 => compArch (compPrefixArch L p k) (p (k + 1))

/-- Input width of `compPrefixArch L p k` equals `p 0 0`. -/
@[simp, grind =] theorem compPrefixArch_zero (L : ℕ → ℕ)
    (p : (i : ℕ) → Fin (L i + 2) → ℕ) (k : ℕ) :
    compPrefixArch L p k 0 = p 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (compArch_zero _ _).trans ih

/-- Output width of `compPrefixArch L p k` equals `p k (Fin.last (L k + 1))`. -/
@[simp, grind =] theorem compPrefixArch_last (L : ℕ → ℕ)
    (p : (i : ℕ) → Fin (L i + 2) → ℕ) (k : ℕ) :
    compPrefixArch L p k (Fin.last (compPrefixDepth L k + 1)) = p k (Fin.last (L k + 1)) := by
  cases k with
  | zero => rfl
  | succ k => exact compArch_last _ _

/-- Uniform width bound for `compPrefixArch L p k`. -/
theorem compPrefixArch_le (L : ℕ → ℕ) (p : (i : ℕ) → Fin (L i + 2) → ℕ) (k B : ℕ)
    (hp : ∀ i ≤ k, ∀ j, p i j ≤ B) (hmid : ∀ i < k, p (i + 1) 0 + p (i + 1) 0 ≤ B)
    (j : Fin (compPrefixDepth L k + 2)) : compPrefixArch L p k j ≤ B := by
  induction k with
  | zero => exact hp 0 le_rfl j
  | succ k ih =>
    exact compArch_le_of_le
      (fun r ↦ ih (fun i hi ↦ hp i (Nat.le_succ_of_le hi))
        (fun i hi ↦ hmid i (Nat.lt_succ_of_lt hi)) r)
      (hmid k (Nat.lt_succ_self k)) (hp (k + 1) le_rfl) j

/-- Sequential composition of `k + 1` ReLU parameter tuples `θ 0, …, θ k`. -/
def compPrefixParams (L : ℕ → ℕ) (p : (i : ℕ) → Fin (L i + 2) → ℕ)
    (θ : (i : ℕ) → Params (L i) (p i))
    (hbr : ∀ i, p i (Fin.last (L i + 1)) = p (i + 1) 0) :
    (k : ℕ) → Params (compPrefixDepth L k) (compPrefixArch L p k)
  | 0 => θ 0
  | k + 1 => compParams (compPrefixParams L p θ hbr k) (θ (k + 1))
      ((compPrefixArch_last L p k).trans (hbr k))

/-- `compPrefixParams` preserves `IsWeightBounded _ B` whenever `0 ≤ B`. -/
theorem isWeightBounded_compPrefixParams {L : ℕ → ℕ} {p : (i : ℕ) → Fin (L i + 2) → ℕ}
    {θ : (i : ℕ) → Params (L i) (p i)}
    (hbr : ∀ i, p i (Fin.last (L i + 1)) = p (i + 1) 0) {B : ℝ} (hB : 0 ≤ B)
    (hθ : ∀ i, IsWeightBounded (θ i) B) (k : ℕ) :
    IsWeightBounded (compPrefixParams L p θ hbr k) B := by
  induction k with
  | zero => exact hθ 0
  | succ k ih => exact isWeightBounded_compParams _ hB ih (hθ (k + 1))

/-- Total sparsity upper bound for `compPrefixParams`:
`totalSparsity (compPrefixParams L p θ hbr k)` is bounded by
`2 ^ k * ∑ i ∈ Finset.range (k + 1), totalSparsity (θ i)`. -/
theorem totalSparsity_compPrefixParams_le {L : ℕ → ℕ} {p : (i : ℕ) → Fin (L i + 2) → ℕ}
    (θ : (i : ℕ) → Params (L i) (p i))
    (hbr : ∀ i, p i (Fin.last (L i + 1)) = p (i + 1) 0) (k : ℕ) :
    totalSparsity (compPrefixParams L p θ hbr k) ≤
      2 ^ k * ∑ i ∈ Finset.range (k + 1), totalSparsity (θ i) := by
  induction k with
  | zero => simp only [compPrefixParams, pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    calc totalSparsity (compPrefixParams L p θ hbr (k + 1))
        ≤ 2 * totalSparsity (compPrefixParams L p θ hbr k) + 2 * totalSparsity (θ (k + 1)) :=
          totalSparsity_compParams_le _ _ _
      _ ≤ 2 * (2 ^ k * ∑ i ∈ Finset.range (k + 1), totalSparsity (θ i)) +
            2 * totalSparsity (θ (k + 1)) := Nat.add_le_add (Nat.mul_le_mul_left 2 ih) le_rfl
      _ ≤ 2 ^ (k + 1) * ∑ i ∈ Finset.range (k + 1), totalSparsity (θ i) +
            2 ^ (k + 1) * totalSparsity (θ (k + 1)) :=
          Nat.add_le_add (le_of_eq (by rw [pow_succ', mul_assoc])) (Nat.mul_le_mul_right _ h2)
      _ = 2 ^ (k + 1) * ∑ i ∈ Finset.range (k + 2), totalSparsity (θ i) := by
          rw [Finset.sum_range_succ (n := k + 1), mul_add]

private def evalFunSeq (d_nat : ℕ → ℕ)
    (F : (i : ℕ) → (Fin (d_nat i) → ℝ) → (Fin (d_nat (i + 1)) → ℝ)) :
    (k : ℕ) → (Fin (d_nat 0) → ℝ) → (Fin (d_nat (k + 1)) → ℝ)
  | 0, z => F 0 z
  | k + 1, z => F (k + 1) (evalFunSeq d_nat F k z)

private lemma eval_compPrefixParams {L : ℕ → ℕ} {p : (i : ℕ) → Fin (L i + 2) → ℕ}
    (d_nat : ℕ → ℕ) (h0 : ∀ i, p i 0 = d_nat i)
    (hlast : ∀ i, p i (Fin.last (L i + 1)) = d_nat (i + 1))
    (θ : (i : ℕ) → Params (L i) (p i)) (k : ℕ) (z : Fin (d_nat 0) → ℝ) :
    castVec ((compPrefixArch_last L p k).trans (hlast k))
      (eval (compPrefixParams L p θ (fun i ↦ (hlast i).trans (h0 (i + 1)).symm) k)
        (castVec ((compPrefixArch_zero L p k).trans (h0 0)).symm z)) =
      evalFunSeq d_nat (fun i w ↦ castVec (hlast i) (eval (θ i) (castVec (h0 i).symm w))) k z := by
  let hbr := fun i ↦ (hlast i).trans (h0 (i + 1)).symm
  induction k with
  | zero =>
    ext j; simp only [compPrefixParams, evalFunSeq, castVec_apply]; rfl
  | succ k ih =>
    have he := eval_compParams (compPrefixParams L p θ hbr k) (θ (k + 1))
      ((compPrefixArch_last L p k).trans (hbr k))
      (castVec ((compPrefixArch_zero L p k).trans (h0 0)).symm z)
    have hmid :
        castVec ((compPrefixArch_last L p k).trans (hbr k))
          (eval (compPrefixParams L p θ hbr k)
            (castVec ((compPrefixArch_zero L p k).trans (h0 0)).symm z)) =
          castVec (h0 (k + 1)).symm
            (evalFunSeq d_nat (fun i w ↦ castVec (hlast i) (eval (θ i) (castVec (h0 i).symm w)))
              k z) := by
      rw [← ih]; ext r; simp only [castVec_apply]; rfl
    have heq : eval (compPrefixParams L p θ hbr (k + 1))
        (castVec ((compPrefixArch_zero L p (k + 1)).trans (h0 0)).symm z) =
        castVec (compArch_last (compPrefixArch L p k) (p (k + 1))).symm
          (eval (θ (k + 1)) (castVec ((compPrefixArch_last L p k).trans (hbr k))
            (eval (compPrefixParams L p θ hbr k)
              (castVec ((compPrefixArch_zero L p k).trans (h0 0)).symm z)))) :=
      he
    rw [heq, hmid]
    ext j; simp only [evalFunSeq, castVec_apply]; rfl

end SeqComp

/-! ### 2. Layerwise Precision Schedule and Uniform Architecture -/

section ScheduleAndArch

/-- Trailing Hölder exponent product `∏_{l > i} min (β l) 1`. -/
def tailSmoothProd (q : ℕ) (β : Fin (q + 1) → ℝ) (i : Fin (q + 1)) : ℝ :=
  ∏ l ∈ Finset.Ioi i, min (β l) 1

/-- Definitional expansion of `ReluNetwork.tailSmoothProd`. -/
theorem tailSmoothProd_def (q : ℕ) (β : Fin (q + 1) → ℝ) (i : Fin (q + 1)) :
    tailSmoothProd q β i = ∏ l ∈ Finset.Ioi i, min (β l) 1 := by rfl

/-- `0 < tailSmoothProd q β i` whenever all layer smoothnesses are positive. -/
theorem tailSmoothProd_pos {q : ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ l, 0 < β l)
    (i : Fin (q + 1)) : 0 < tailSmoothProd q β i :=
  Finset.prod_pos fun l _ ↦ lt_min (hβ l) zero_lt_one

/-- `tailSmoothProd q β i ≤ 1` whenever all layer smoothnesses are positive. -/
theorem tailSmoothProd_le_one {q : ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ l, 0 < β l)
    (i : Fin (q + 1)) : tailSmoothProd q β i ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ ↦ le_min (hβ l).le zero_le_one) fun _ _ ↦ min_le_right _ _

/-- At the final layer `Fin.last q`, `tailSmoothProd q β (Fin.last q) = 1`. -/
@[simp, grind =] theorem tailSmoothProd_last (q : ℕ) (β : Fin (q + 1) → ℝ) :
    tailSmoothProd q β (Fin.last q) = 1 := by
  rw [tailSmoothProd_def, show Finset.Ioi (Fin.last q) = ∅ from by
    ext l; simp [Fin.le_last]]
  simp

private lemma tailSmoothProd_step (q : ℕ) (β : Fin (q + 1) → ℝ) (k : ℕ) (hk : k + 1 ≤ q) :
    tailSmoothProd q β ⟨k, by omega⟩ =
      min (β ⟨k + 1, by omega⟩) 1 * tailSmoothProd q β ⟨k + 1, by omega⟩ := by
  have hmem : (⟨k + 1, by omega⟩ : Fin (q + 1)) ∉ Finset.Ioi (⟨k + 1, by omega⟩ : Fin (q + 1)) :=
    by simp
  have hioi : Finset.Ioi (⟨k, by omega⟩ : Fin (q + 1)) =
      insert ⟨k + 1, by omega⟩ (Finset.Ioi ⟨k + 1, by omega⟩) := by
    ext l; simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  rw [tailSmoothProd_def, tailSmoothProd_def, hioi, Finset.prod_insert hmem]

private lemma effectiveSmoothness_eq_mul_tailSmoothProd (q : ℕ) (β : Fin (q + 1) → ℝ)
    (i : Fin (q + 1)) : effectiveSmoothness q β i = β i * tailSmoothProd q β i := by
  rw [effectiveSmoothness_def, tailSmoothProd_def]

/-- Root error scale `δ / (1 + max K 0) ^ q` propagating across `q + 1` composition layers. -/
def compositeApproxEta (q : ℕ) (K δ : ℝ) : ℝ := δ / (1 + max K 0) ^ q

private lemma compositeApproxEta_pos {q : ℕ} {K δ : ℝ} (hδ : 0 < δ) :
    0 < compositeApproxEta q K δ :=
  div_pos hδ (pow_pos (by linarith [le_max_right K 0]) q)

private lemma compositeApproxEta_le_one {q : ℕ} {K δ : ℝ} (hδ1 : δ ≤ 1) :
    compositeApproxEta q K δ ≤ 1 :=
  div_le_one_of_le₀ (hδ1.trans (one_le_pow₀ (by linarith [le_max_right K 0])))
    (pow_nonneg (by linarith [le_max_right K 0]) q)

/-- Layer-`i` target approximation tolerance `eta ^ (1 / tailSmoothProd q β i)`. -/
def compositeLayerTarget (q : ℕ) (β : Fin (q + 1) → ℝ) (K δ : ℝ)
    (i : Fin (q + 1)) : ℝ :=
  compositeApproxEta q K δ ^ (1 / tailSmoothProd q β i)

private lemma compositeLayerTarget_pos {q : ℕ} {β : Fin (q + 1) → ℝ} {K δ : ℝ} (hδ : 0 < δ)
    (i : Fin (q + 1)) : 0 < compositeLayerTarget q β K δ i :=
  Real.rpow_pos_of_pos (compositeApproxEta_pos hδ) _

private def layerErrConst (d_t : ℕ) (β_i K : ℝ) : ℝ :=
  rescaledHolderRadius K (holderOrder β_i) * (((holderOrder β_i).factorial : ℝ)⁻¹ +
    (2 : ℝ) ^ d_t * ((holderOrder β_i + 1 : ℕ) : ℝ) *
      ((2 * d_t + 1 : ℕ) : ℝ) ^ holderOrder β_i * ((d_t + holderOrder β_i : ℕ) : ℝ))

private lemma layerErrConst_nonneg (d_t : ℕ) (β_i : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ layerErrConst d_t β_i K :=
  mul_nonneg (rescaledHolderRadius_nonneg hK _) (by positivity)

/-- Layer-`i` affine cutoff scale parameter `δ_scale,i`. -/
def compositeLayerDeltaScale (q : ℕ) (β : Fin (q + 1) → ℝ) (K δ : ℝ)
    (i : Fin (q + 1)) : ℝ :=
  (compositeLayerTarget q β K δ i / max 1 (3 * K)) ^ (1 / min (β i) 1)

/-- Layer-`i` grid size `M_i ≥ 1`. -/
def compositeLayerGridM (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ)
    (K δ : ℝ) (i : Fin (q + 1)) : ℕ :=
  max 1 (Nat.ceil ((max 1 (3 * layerErrConst (t i) (β i) K) /
    compositeLayerTarget q β K δ i) ^ (1 / β i)))

/-- Layer-`i` product precision parameter `m_i`. -/
def compositeLayerProdPrecision (q : ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : Fin (q + 1)) : ℕ :=
  Nat.clog 2 (Nat.ceil (max 1 (3 * layerErrConst (t i) (β i) K) /
    compositeLayerTarget q β K δ i) + 1)

private lemma one_le_compositeLayerGridM (q : ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : Fin (q + 1)) :
    1 ≤ compositeLayerGridM q t β K δ i :=
  le_max_left _ _

private lemma compositeLayerDeltaScale_pos {q : ℕ} {β : Fin (q + 1) → ℝ} {K δ : ℝ}
    (hδ : 0 < δ) (i : Fin (q + 1)) : 0 < compositeLayerDeltaScale q β K δ i :=
  Real.rpow_pos_of_pos (div_pos (compositeLayerTarget_pos hδ i)
    (zero_lt_one.trans_le (le_max_left _ _))) _

private lemma compositeLayerError_le {q : ℕ} {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ}
    {K δ : ℝ} (hβ : ∀ l, 0 < β l) (hK : 0 ≤ K) (hδ0 : 0 < δ) (i : Fin (q + 1)) :
    K * compositeLayerDeltaScale q β K δ i ^ min (β i) 1 +
      layerErrConst (t i) (β i) K *
        (((compositeLayerGridM q t β K δ i : ℝ) ^ (-β i)) +
          (4⁻¹ : ℝ) ^ (compositeLayerProdPrecision q t β K δ i + 1)) ≤
      compositeLayerTarget q β K δ i := by
  set targ := compositeLayerTarget q β K δ i
  have htarg : 0 < targ := compositeLayerTarget_pos hδ0 i
  set R₁ : ℝ := max 1 (3 * K)
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hα : 0 < min (β i) 1 := lt_min (hβ i) zero_lt_one
  have h1 : K * compositeLayerDeltaScale q β K δ i ^ min (β i) 1 ≤ targ / 3 := by
    rw [compositeLayerDeltaScale, ← Real.rpow_mul (div_pos htarg hR₁_pos).le,
      one_div_mul_cancel hα.ne', Real.rpow_one]
    calc K * (targ / R₁) = (K / R₁) * targ := by ring
      _ ≤ (1 / 3 : ℝ) * targ := by
          refine mul_le_mul_of_nonneg_right ?_ htarg.le
          rw [div_le_div_iff₀ hR₁_pos (by norm_num : (0 : ℝ) < 3)]
          linarith [le_max_right (1 : ℝ) (3 * K)]
      _ = targ / 3 := by ring
  set R₂ : ℝ := max 1 (3 * layerErrConst (t i) (β i) K)
  have hR₂_pos : 0 < R₂ := zero_lt_one.trans_le (le_max_left _ _)
  have hM_ge : (R₂ / targ) ^ (1 / β i) ≤ (compositeLayerGridM q t β K δ i : ℝ) :=
    calc (R₂ / targ) ^ (1 / β i)
        ≤ (Nat.ceil ((R₂ / targ) ^ (1 / β i)) : ℝ) := Nat.le_ceil _
      _ ≤ (compositeLayerGridM q t β K δ i : ℝ) := by exact_mod_cast le_max_right 1 _
  have h2 : layerErrConst (t i) (β i) K * (compositeLayerGridM q t β K δ i : ℝ) ^ (-β i) ≤
      targ / 3 := by
    have hpow : (compositeLayerGridM q t β K δ i : ℝ) ^ (-β i) ≤ targ / R₂ := by
      have hle := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos (div_pos hR₂_pos htarg) _) hM_ge (neg_nonpos.mpr (hβ i).le)
      rw [← Real.rpow_mul (div_pos hR₂_pos htarg).le, mul_neg,
        one_div_mul_cancel (hβ i).ne', Real.rpow_neg_one, inv_div] at hle
      exact hle
    calc layerErrConst (t i) (β i) K * (compositeLayerGridM q t β K δ i : ℝ) ^ (-β i)
        ≤ layerErrConst (t i) (β i) K * (targ / R₂) :=
          mul_le_mul_of_nonneg_left hpow (layerErrConst_nonneg _ _ hK)
      _ = (layerErrConst (t i) (β i) K / R₂) * targ := by ring
      _ ≤ (1 / 3 : ℝ) * targ := by
          refine mul_le_mul_of_nonneg_right ?_ htarg.le
          rw [div_le_div_iff₀ hR₂_pos (by norm_num : (0 : ℝ) < 3)]
          linarith [le_max_right (1 : ℝ) (3 * layerErrConst (t i) (β i) K)]
      _ = targ / 3 := by ring
  have h3 : layerErrConst (t i) (β i) K *
      (4⁻¹ : ℝ) ^ (compositeLayerProdPrecision q t β K δ i + 1) ≤ targ / 3 := by
    set m := compositeLayerProdPrecision q t β K δ i
    have hm_le : Nat.ceil (R₂ / targ) + 1 ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) _
    have h2m : R₂ / targ ≤ (2 : ℝ) ^ m := by
      have hc : R₂ / targ ≤ (Nat.ceil (R₂ / targ) + 1 : ℕ) := by
        push_cast; linarith [Nat.le_ceil (R₂ / targ)]
      exact hc.trans (by exact_mod_cast hm_le)
    have h4m : (4⁻¹ : ℝ) ^ (m + 1) ≤ targ / R₂ := by
      have h2_le_4 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) :=
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)).trans
          (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      have hpow : (R₂ / targ) ≤ (4 : ℝ) ^ (m + 1) := h2m.trans h2_le_4
      rw [inv_pow]
      simpa [inv_div] using inv_anti₀ (div_pos hR₂_pos htarg) hpow
    calc layerErrConst (t i) (β i) K * (4⁻¹ : ℝ) ^ (m + 1)
        ≤ layerErrConst (t i) (β i) K * (targ / R₂) :=
          mul_le_mul_of_nonneg_left h4m (layerErrConst_nonneg _ _ hK)
      _ = (layerErrConst (t i) (β i) K / R₂) * targ := by ring
      _ ≤ (1 / 3 : ℝ) * targ := by
          refine mul_le_mul_of_nonneg_right ?_ htarg.le
          rw [div_le_div_iff₀ hR₂_pos (by norm_num : (0 : ℝ) < 3)]
          linarith [le_max_right (1 : ℝ) (3 * layerErrConst (t i) (β i) K)]
      _ = targ / 3 := by ring
  linarith [mul_add (layerErrConst (t i) (β i) K)
    ((compositeLayerGridM q t β K δ i : ℝ) ^ (-β i))
    ((4⁻¹ : ℝ) ^ (compositeLayerProdPrecision q t β K δ i + 1))]

/-- Architecture of a single coordinate approximator at composition layer `i`. -/
def compositeLayerCoordArch (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : Fin (q + 1)) :
    Fin (0 + 1 + holderBoxDepth (t i) (holderOrder (β i)) K
      (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
      (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i) + 2) → ℕ :=
  compArch ![d i.castSucc, t i]
    (holderBoxArch (t i) (holderOrder (β i)) K
      (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
      (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i))

/-- Parallel architecture of composition layer `i` mapping `d i.castSucc` inputs to
`d i.succ` outputs. -/
def compositeLayerArch (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : Fin (q + 1)) :
    Fin (0 + 1 + holderBoxDepth (t i) (holderOrder (β i)) K
      (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
      (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i) + 2) → ℕ :=
  parallelFinArch (d i.castSucc) fun _ : Fin (d i.succ) ↦
    compositeLayerCoordArch q d t β K δ i

private def layerDepthNat (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ)
    (K δ : ℝ) (i : ℕ) : ℕ :=
  if h : i < q + 1 then
    0 + 1 + holderBoxDepth (t ⟨i, h⟩) (holderOrder (β ⟨i, h⟩)) K
      (holderBoxAffExp K (compositeLayerDeltaScale q β K δ ⟨i, h⟩))
      (compositeLayerGridM q t β K δ ⟨i, h⟩) (compositeLayerProdPrecision q t β K δ ⟨i, h⟩)
  else 0

private def dNat (q : ℕ) (d : Fin (q + 2) → ℕ) (i : ℕ) : ℕ :=
  d ⟨min i (q + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma dNat_eq {q : ℕ} (d : Fin (q + 2) → ℕ) {i : ℕ} (hi : i ≤ q + 1) :
    dNat q d i = d ⟨i, Nat.lt_succ_of_le hi⟩ :=
  congrArg d (Fin.ext (min_eq_left hi))

private def layerArchNat (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : ℕ) : Fin (layerDepthNat q t β K δ i + 2) → ℕ :=
  if h : i < q + 1 then
    castDepthArch (by simp [layerDepthNat, h]) (compositeLayerArch q d t β K δ ⟨i, h⟩)
  else fun r ↦ if r.val = 0 then dNat q d i else dNat q d (i + 1)

private lemma layerArchNat_zero (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : ℕ) :
    layerArchNat q d t β K δ i 0 = dNat q d i := by
  dsimp only [layerArchNat]; split_ifs with h
  · rw [castDepthArch_zero, compositeLayerArch, parallelFinArch_zero]
    exact (dNat_eq d (Nat.le_of_lt h)).symm
  · rfl

private lemma layerArchNat_last (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) (i : ℕ) :
    layerArchNat q d t β K δ i (Fin.last (layerDepthNat q t β K δ i + 1)) = dNat q d (i + 1) := by
  dsimp only [layerArchNat]; split_ifs with h
  · rw [castDepthArch_last, compositeLayerArch,
      show (Fin.last (0 + 1 + _ + 1) : Fin _) = (Fin.last _).succ from rfl,
      parallelFinArch_succ]
    dsimp only [compositeLayerCoordArch]
    rw [Finset.sum_congr (g := fun _ ↦ 1) rfl fun _ _ ↦ by
        rw [Fin.succ_last]; exact (compArch_last _ _).trans (holderBoxArch_last _ _ _ _ _ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact (dNat_eq d h).symm
  · simp [Fin.val_last]

/-- Total network depth of the uniform composite Hölder ReLU approximator. -/
def compositeApproxDepth (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ)
    (K δ : ℝ) : ℕ :=
  compPrefixDepth (layerDepthNat q t β K δ) q

/-- `1 ≤ compositeApproxDepth q t β K δ` for all parameters. -/
theorem one_le_compositeApproxDepth (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ)
    (K δ : ℝ) : 1 ≤ compositeApproxDepth q t β K δ := by
  rw [compositeApproxDepth, compPrefixDepth_eq]
  have h0 : 1 ≤ layerDepthNat q t β K δ 0 := by
    simp only [layerDepthNat, Nat.zero_lt_succ, ↓reduceDIte]; omega
  have hle : layerDepthNat q t β K δ 0 ≤
      ∑ i ∈ Finset.range (q + 1), layerDepthNat q t β K δ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ q))
  omega

/-- Uniform width profile of the composite Hölder ReLU approximator. -/
def compositeApproxArch (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) :
    Fin (compositeApproxDepth q t β K δ + 2) → ℕ :=
  compPrefixArch (layerDepthNat q t β K δ) (layerArchNat q d t β K δ) q

/-- Input dimension of `compositeApproxArch` equals `d 0`. -/
@[simp, grind =] theorem compositeApproxArch_zero (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K δ : ℝ) :
    compositeApproxArch q d t β K δ 0 = d 0 := by
  dsimp only [compositeApproxArch, compositeApproxDepth]
  exact (compPrefixArch_zero _ _ _).trans ((layerArchNat_zero q d t β K δ 0).trans rfl)

/-- Output dimension of `compositeApproxArch` equals `d (Fin.last (q + 1))`. -/
@[simp, grind =] theorem compositeApproxArch_last (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K δ : ℝ) :
    compositeApproxArch q d t β K δ (Fin.last (compositeApproxDepth q t β K δ + 1)) =
      d (Fin.last (q + 1)) := by
  dsimp only [compositeApproxArch, compositeApproxDepth]
  exact (compPrefixArch_last _ _ _).trans
    ((layerArchNat_last q d t β K δ q).trans (dNat_eq d le_rfl))

/-- Output width of `compositeApproxArch` is nonzero whenever `d (Fin.last (q + 1))` is nonzero. -/
instance instNeZeroCompositeApproxArchLast (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K δ : ℝ) [NeZero (d (Fin.last (q + 1)))] :
    NeZero (compositeApproxArch q d t β K δ (Fin.last (compositeApproxDepth q t β K δ + 1))) :=
  ⟨by rw [compositeApproxArch_last]; exact NeZero.ne _⟩

/-- Uniform hidden-sparsity bound for the composite Hölder ReLU approximator. -/
def compositeApproxSparsityBound (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K δ : ℝ) : ℕ :=
  2 ^ q * ∑ i : Fin (q + 1),
    d i.succ * (2 * t i + 2 * ((t i + 1) *
      holderBoxSparsityBound (t i) (holderOrder (β i)) K
        (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
        (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i)))

end ScheduleAndArch

/-! ### 3. Complexity Bounds and Composite Hölder Approximation -/

section ComplexityAndApprox

private lemma nat_clog_two_le_mul_log_add {n : ℕ} {A p δ : ℝ}
    (hA : 1 ≤ A) (hp : 0 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (n : ℝ) ≤ A * δ⁻¹ ^ p) :
    (Nat.clog 2 n : ℝ) ≤
      (Real.log A / Real.log 2 + p / Real.log 2 + 1) * (Real.log δ⁻¹ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogδ : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ0 |>.mpr hδ1)
  cases hc : Nat.clog 2 n with
  | zero =>
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (by linarith)
  | succ k =>
    have hpow : (2 : ℝ) ^ k < (n : ℝ) := by
      have hk : k < Nat.clog 2 n := by omega
      exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk
    have hlog_pow : (k : ℝ) * Real.log 2 ≤ Real.log (A * δ⁻¹ ^ p) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (hpow.le.trans hn)
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (inv_pos.mpr hδ0) p).ne',
      Real.log_rpow (inv_pos.mpr hδ0)] at hlog_pow
    have hk_le : (k : ℝ) ≤ Real.log A / Real.log 2 + p / Real.log 2 * Real.log δ⁻¹ := by
      rw [← mul_le_mul_iff_left₀ hlog2]
      calc (k : ℝ) * Real.log 2 ≤ Real.log A + p * Real.log δ⁻¹ := hlog_pow
        _ = (Real.log A / Real.log 2 + p / Real.log 2 * Real.log δ⁻¹) * Real.log 2 := by
            field_simp [hlog2.ne']
    push_cast
    have h1 : (Real.log A / Real.log 2 + 1) + (p / Real.log 2) * Real.log δ⁻¹ ≤
        (Real.log A / Real.log 2 + p / Real.log 2 + 1) * (Real.log δ⁻¹ + 1) := by
      have hp0 : 0 ≤ p / Real.log 2 := div_nonneg hp hlog2.le
      have hA0 : 0 ≤ Real.log A / Real.log 2 := div_nonneg hlogA hlog2.le
      nlinarith
    linarith

private lemma layer_gridM_rpow_le {q : ℕ} (t : Fin (q + 1) → ℕ) {β : Fin (q + 1) → ℝ}
    {K : ℝ} (hβ : ∀ l, 0 < β l) (hK : 0 ≤ K) (i : Fin (q + 1)) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (compositeLayerGridM q t β K δ i : ℝ) ≤ A₀ * δ⁻¹ ^ (1 / effectiveSmoothness q β i) ∧
      ((compositeLayerGridM q t β K δ i + 1 : ℕ) : ℝ) ^ (t i) ≤
        (3 * A₀) ^ (t i) * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := by
  have hK1 : 1 ≤ 1 + max K 0 := by linarith [le_max_right K 0]
  have heff : effectiveSmoothness q β i = β i * tailSmoothProd q β i :=
    effectiveSmoothness_eq_mul_tailSmoothProd q β i
  set R₂ := max 1 (3 * layerErrConst (t i) (β i) K)
  have hR₂ : 1 ≤ R₂ := le_max_left _ _
  set C₁ : ℝ := R₂ ^ (1 / β i) * ((1 + max K 0) ^ q) ^ (1 / effectiveSmoothness q β i)
  have hC₁ : 1 ≤ C₁ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR₂ (div_nonneg zero_le_one (hβ i).le))
      (Real.one_le_rpow (one_le_pow₀ hK1)
        (div_nonneg zero_le_one (effectiveSmoothness_pos hβ i).le))
  refine ⟨C₁ + 1, by linarith, fun δ hδ0 hδ1 ↦ ?_⟩
  have hη_pos : 0 < compositeApproxEta q K δ := compositeApproxEta_pos hδ0
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have htarg_inv : (compositeLayerTarget q β K δ i)⁻¹ =
      ((1 + max K 0) ^ q) ^ (1 / tailSmoothProd q β i) * δ⁻¹ ^ (1 / tailSmoothProd q β i) := by
    rw [compositeLayerTarget, ← Real.inv_rpow hη_pos.le, compositeApproxEta,
      inv_div, div_eq_mul_inv, Real.mul_rpow (pow_nonneg (by linarith) q)
        (inv_nonneg.mpr hδ0.le)]
  have hX_eq : (R₂ / compositeLayerTarget q β K δ i) ^ (1 / β i) =
      C₁ * δ⁻¹ ^ (1 / effectiveSmoothness q β i) := by
    rw [div_eq_mul_inv,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr (compositeLayerTarget_pos hδ0 i).le),
      htarg_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (inv_nonneg.mpr hδ0.le)]
    have hexp : 1 / tailSmoothProd q β i * (1 / β i) = 1 / effectiveSmoothness q β i := by
      rw [heff]; ring
    rw [hexp, mul_assoc]
  have hδ_pow : 1 ≤ δ⁻¹ ^ (1 / effectiveSmoothness q β i) :=
    Real.one_le_rpow hδinv (div_nonneg zero_le_one (effectiveSmoothness_pos hβ i).le)
  have hM_le : (compositeLayerGridM q t β K δ i : ℝ) ≤
      (C₁ + 1) * δ⁻¹ ^ (1 / effectiveSmoothness q β i) := by
    have hceil : (Nat.ceil ((R₂ / compositeLayerTarget q β K δ i) ^ (1 / β i)) : ℝ) ≤
        C₁ * δ⁻¹ ^ (1 / effectiveSmoothness q β i) + 1 := by
      rw [← hX_eq]
      exact (Nat.ceil_lt_add_one (Real.rpow_nonneg (div_nonneg (by positivity)
        (compositeLayerTarget_pos hδ0 i).le) _)).le
    have hmax : (compositeLayerGridM q t β K δ i : ℝ) ≤
        max 1 (C₁ * δ⁻¹ ^ (1 / effectiveSmoothness q β i) + 1) := by
      rw [compositeLayerGridM, Nat.cast_max]; push_cast
      exact max_le (le_max_left _ _) (hceil.trans (le_max_right _ _))
    exact hmax.trans (max_le (by nlinarith) (by nlinarith))
  refine ⟨hM_le, ?_⟩
  have hM1 : ((compositeLayerGridM q t β K δ i + 1 : ℕ) : ℝ) ≤
      3 * (C₁ + 1) * δ⁻¹ ^ (1 / effectiveSmoothness q β i) := by
    push_cast; nlinarith
  calc ((compositeLayerGridM q t β K δ i + 1 : ℕ) : ℝ) ^ (t i)
      ≤ (3 * (C₁ + 1) * δ⁻¹ ^ (1 / effectiveSmoothness q β i)) ^ (t i) :=
        pow_le_pow_left₀ (by positivity) hM1 _
    _ = (3 * (C₁ + 1)) ^ (t i) * (δ⁻¹ ^ (1 / effectiveSmoothness q β i)) ^ (t i) := mul_pow _ _ _
    _ = (3 * (C₁ + 1)) ^ (t i) * δ⁻¹ ^ ((t i : ℝ) / effectiveSmoothness q β i) := by
        congr 1; rw [← Real.rpow_natCast _ (t i), ← Real.rpow_mul (inv_nonneg.mpr hδ0.le)]
        congr 1; ring
    _ ≤ (3 * (C₁ + 1)) ^ (t i) * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hδinv
          (div_le_intrinsic_ratio q t β i)) (by positivity)

private lemma layer_kaff_and_prec_le {q : ℕ} (t : Fin (q + 1) → ℕ) {β : Fin (q + 1) → ℝ}
    {K : ℝ} (hβ : ∀ l, 0 < β l) (hK : 0 ≤ K) (i : Fin (q + 1)) :
    ∃ C_log : ℝ, 0 < C_log ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i) : ℝ) ≤
        C_log * (Real.log δ⁻¹ + 1) ∧
      (Nat.clog 2 (max (compositeLayerGridM q t β K δ i) 1) : ℝ) ≤
        C_log * (Real.log δ⁻¹ + 1) ∧
      (compositeLayerProdPrecision q t β K δ i : ℝ) ≤ C_log * (Real.log δ⁻¹ + 1) := by
  have hK1 : 1 ≤ 1 + max K 0 := by linarith [le_max_right K 0]
  have htail_pos : 0 < tailSmoothProd q β i := tailSmoothProd_pos hβ i
  have hmin_pos : 0 < min (β i) 1 := lt_min (hβ i) zero_lt_one
  set R₁ := max 1 (3 * K)
  set A_aff : ℝ := max 1 K * (R₁ ^ (1 / min (β i) 1) *
    ((1 + max K 0) ^ q) ^ (1 / (min (β i) 1 * tailSmoothProd q β i))) + 2
  have hA_aff : 1 ≤ A_aff := by
    have : 0 ≤ max 1 K * (R₁ ^ (1 / min (β i) 1) *
        ((1 + max K 0) ^ q) ^ (1 / (min (β i) 1 * tailSmoothProd q β i))) := by positivity
    dsimp only [A_aff]; linarith
  obtain ⟨A₀, hA₀, hM_delta⟩ := layer_gridM_rpow_le t hβ hK i
  set R₂ := max 1 (3 * layerErrConst (t i) (β i) K)
  set A_m : ℝ := R₂ * ((1 + max K 0) ^ q) ^ (1 / tailSmoothProd q β i) + 2
  have hA_m : 1 ≤ A_m := by
    have : 0 ≤ R₂ * ((1 + max K 0) ^ q) ^ (1 / tailSmoothProd q β i) := by positivity
    dsimp only [A_m]; linarith
  set C₁ := Real.log A_aff / Real.log 2 +
    (1 / (min (β i) 1 * tailSmoothProd q β i)) / Real.log 2 + 1
  set C₂ := Real.log A₀ / Real.log 2 + (1 / effectiveSmoothness q β i) / Real.log 2 + 1
  set C₃ := Real.log A_m / Real.log 2 + (1 / tailSmoothProd q β i) / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₁_pos : 0 < C₁ := by
    have := Real.log_nonneg hA_aff; positivity
  refine ⟨max C₁ (max C₂ C₃), lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun δ hδ0 hδ1 ↦ ?_⟩
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have hlogd : 0 ≤ Real.log δ⁻¹ + 1 := by linarith [Real.log_nonneg hδinv]
  have hη_pos : 0 < compositeApproxEta q K δ := compositeApproxEta_pos hδ0
  have htarg_inv : (compositeLayerTarget q β K δ i)⁻¹ =
      ((1 + max K 0) ^ q) ^ (1 / tailSmoothProd q β i) * δ⁻¹ ^ (1 / tailSmoothProd q β i) := by
    rw [compositeLayerTarget, ← Real.inv_rpow hη_pos.le, compositeApproxEta,
      inv_div, div_eq_mul_inv, Real.mul_rpow (pow_nonneg (by linarith) q)
        (inv_nonneg.mpr hδ0.le)]
  have haff_n : ((Nat.ceil (max (compositeLayerDeltaScale q β K δ i)⁻¹
      (K * (compositeLayerDeltaScale q β K δ i)⁻¹)) + 1 : ℕ) : ℝ) ≤
      A_aff * δ⁻¹ ^ (1 / (min (β i) 1 * tailSmoothProd q β i)) := by
    have hds_inv : (compositeLayerDeltaScale q β K δ i)⁻¹ =
        (R₁ ^ (1 / min (β i) 1) *
          ((1 + max K 0) ^ q) ^ (1 / (min (β i) 1 * tailSmoothProd q β i))) *
          δ⁻¹ ^ (1 / (min (β i) 1 * tailSmoothProd q β i)) := by
      rw [compositeLayerDeltaScale, ← Real.inv_rpow (div_pos (compositeLayerTarget_pos hδ0 i)
        (by positivity : 0 < R₁)).le, inv_div, div_eq_mul_inv,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr (compositeLayerTarget_pos hδ0 i).le),
        htarg_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (inv_nonneg.mpr hδ0.le)]
      have hexp : 1 / tailSmoothProd q β i * (1 / min (β i) 1) =
          1 / (min (β i) 1 * tailSmoothProd q β i) := by ring
      rw [hexp, mul_assoc]
    have hmax_le : max (compositeLayerDeltaScale q β K δ i)⁻¹
        (K * (compositeLayerDeltaScale q β K δ i)⁻¹) ≤
        max 1 K * (compositeLayerDeltaScale q β K δ i)⁻¹ := max_le
      (le_mul_of_one_le_left (inv_nonneg.mpr (compositeLayerDeltaScale_pos hδ0 i).le)
        (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (inv_nonneg.mpr (compositeLayerDeltaScale_pos hδ0 i).le))
    have hds_nn : 0 ≤ (compositeLayerDeltaScale q β K δ i)⁻¹ :=
      inv_nonneg.mpr (compositeLayerDeltaScale_pos hδ0 i).le
    have hceil : ((Nat.ceil (max (compositeLayerDeltaScale q β K δ i)⁻¹
          (K * (compositeLayerDeltaScale q β K δ i)⁻¹)) + 1 : ℕ) : ℝ) ≤
        max 1 K * (compositeLayerDeltaScale q β K δ i)⁻¹ + 2 := by
      push_cast
      have hcl := Nat.ceil_lt_add_one (le_max_of_le_left hds_nn :
        0 ≤ max (compositeLayerDeltaScale q β K δ i)⁻¹
          (K * (compositeLayerDeltaScale q β K δ i)⁻¹))
      linarith
    have hpow1 : 1 ≤ δ⁻¹ ^ (1 / (min (β i) 1 * tailSmoothProd q β i)) :=
      Real.one_le_rpow hδinv (div_nonneg zero_le_one (mul_pos hmin_pos htail_pos).le)
    refine hceil.trans ?_
    rw [hds_inv]
    dsimp only [A_aff]; nlinarith
  have hkaff := nat_clog_two_le_mul_log_add hA_aff
    (div_nonneg zero_le_one (mul_pos hmin_pos htail_pos).le) hδ0 hδ1 haff_n
  have hM_max : ((max (compositeLayerGridM q t β K δ i) 1 : ℕ) : ℝ) ≤
      A₀ * δ⁻¹ ^ (1 / effectiveSmoothness q β i) := by
    rw [max_eq_left (one_le_compositeLayerGridM q t β K δ i)]; exact (hM_delta δ hδ0 hδ1).1
  have hclogM := nat_clog_two_le_mul_log_add hA₀
    (div_nonneg zero_le_one (effectiveSmoothness_pos hβ i).le) hδ0 hδ1 hM_max
  have hm_n : ((Nat.ceil (R₂ / compositeLayerTarget q β K δ i) + 1 : ℕ) : ℝ) ≤
      A_m * δ⁻¹ ^ (1 / tailSmoothProd q β i) := by
    have hc : (Nat.ceil (R₂ / compositeLayerTarget q β K δ i) : ℝ) + 1 ≤
        R₂ * (compositeLayerTarget q β K δ i)⁻¹ + 2 := by
      have hcl := Nat.ceil_lt_add_one (a := R₂ / compositeLayerTarget q β K δ i)
        (div_nonneg (by positivity) (compositeLayerTarget_pos hδ0 i).le)
      rw [← div_eq_mul_inv]; linarith
    have hpow1 : 1 ≤ δ⁻¹ ^ (1 / tailSmoothProd q β i) :=
      Real.one_le_rpow hδinv (div_nonneg zero_le_one htail_pos.le)
    rw [htarg_inv] at hc; push_cast; dsimp only [A_m]; nlinarith
  have hm_le := nat_clog_two_le_mul_log_add hA_m
    (div_nonneg zero_le_one htail_pos.le) hδ0 hδ1 hm_n
  refine ⟨?_, ?_, ?_⟩
  · calc (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i) : ℝ)
        ≤ C₁ * (Real.log δ⁻¹ + 1) := hkaff
      _ ≤ max C₁ (max C₂ C₃) * (Real.log δ⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogd
  · calc (Nat.clog 2 (max (compositeLayerGridM q t β K δ i) 1) : ℝ)
        ≤ C₂ * (Real.log δ⁻¹ + 1) := hclogM
      _ ≤ max C₁ (max C₂ C₃) * (Real.log δ⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlogd
  · calc (compositeLayerProdPrecision q t β K δ i : ℝ)
        ≤ C₃ * (Real.log δ⁻¹ + 1) := hm_le
      _ ≤ max C₁ (max C₂ C₃) * (Real.log δ⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hlogd

private lemma layer_width_and_sparsity_const {q : ℕ} (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K : ℝ)
    (hβ : ∀ l, 0 < β l) (hK : 0 ≤ K) (i : Fin (q + 1)) :
    ∃ D_L D_W D_S : ℝ, 0 < D_L ∧ 0 < D_W ∧ 0 < D_S ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ((1 + holderBoxDepth (t i) (holderOrder (β i)) K
        (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
        (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i) : ℕ) : ℝ) ≤
        D_L * (Real.log δ⁻¹ + 1) ∧
      (∀ r, (compositeLayerArch q d t β K δ i r : ℝ) ≤
        D_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β)) ∧
      ((d i.succ * (2 * t i + 2 * ((t i + 1) *
        holderBoxSparsityBound (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i))) : ℕ) : ℝ) ≤
        D_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
  obtain ⟨A₀, hA₀, hM⟩ := layer_gridM_rpow_le t hβ hK i
  obtain ⟨C_log, hC_log_pos, hLog⟩ := layer_kaff_and_prec_le t hβ hK i
  let s_i := holderOrder (β i)
  let K'_i := rescaledHolderRadius K s_i
  let kK := holderApproxScaleExp K
  let kK' := holderApproxScaleExp K'_i
  let L_coef : ℝ := 7 * ((t i : ℝ) + s_i + 1) + 2 * kK' + 12
  let D_L : ℝ := L_coef * (2 * C_log + 1) + C_log + kK + 8
  let P_W : ℝ := 52 * ((t i : ℝ) + s_i + 1) * (s_i + 1) * (2 * t i + 1) ^ s_i * (3 * A₀) ^ (t i)
  let D_W : ℝ := max 1 ((d i.succ : ℝ) * (d i.castSucc + 2 * t i + P_W) + d i.castSucc)
  let A_box : ℝ := 4 * (205600 * ((t i : ℝ) + s_i + 1) ^ 4 + 192 * (kK' + 1)) * (s_i + 1) *
      (2 * t i + 1) ^ s_i + 4 * L_coef
  let P_S : ℝ := A_box * (3 * A₀) ^ (t i) * (2 * C_log + 1) +
    (264 * t i + 4) * (C_log + 1) + 132 * (kK + 1) + 28
  let D_S : ℝ := max 1 ((d i.succ : ℝ) * (2 * t i + 2 * (t i + 1) * P_S))
  have hL_coef : 0 ≤ L_coef := by dsimp only [L_coef]; positivity
  have hD_L : 0 < D_L := by dsimp only [D_L]; positivity
  have hD_W : 0 < D_W := zero_lt_one.trans_le (le_max_left _ _)
  have hD_S : 0 < D_S := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D_L, D_W, D_S, hD_L, hD_W, hD_S, fun δ hδ0 hδ1 ↦ ?_⟩
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have hlogd : 1 ≤ Real.log δ⁻¹ + 1 := by linarith [Real.log_nonneg hδinv]
  have hpowd : 1 ≤ δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) :=
    Real.one_le_rpow hδinv (div_nonneg (Nat.cast_nonneg _) (intrinsicSmoothness_pos t hβ).le)
  obtain ⟨hkaff, hclogM, hm_le⟩ := hLog δ hδ0 hδ1
  have hM_rpow := (hM δ hδ0 hδ1).2
  set k_aff := holderBoxAffExp K (compositeLayerDeltaScale q β K δ i)
  set M := compositeLayerGridM q t β K δ i
  set m := compositeLayerProdPrecision q t β K δ i
  have hcm : (Nat.clog 2 (max M 1) : ℝ) + m + 1 ≤ (2 * C_log + 1) * (Real.log δ⁻¹ + 1) :=
    calc (Nat.clog 2 (max M 1) : ℝ) + m + 1
        ≤ C_log * (Real.log δ⁻¹ + 1) + C_log * (Real.log δ⁻¹ + 1) + (Real.log δ⁻¹ + 1) :=
          add_le_add (add_le_add hclogM hm_le) hlogd
      _ = (2 * C_log + 1) * (Real.log δ⁻¹ + 1) := by ring
  have hka1 : (k_aff : ℝ) + 1 ≤ (C_log + 1) * (Real.log δ⁻¹ + 1) :=
    calc (k_aff : ℝ) + 1
        ≤ C_log * (Real.log δ⁻¹ + 1) + (Real.log δ⁻¹ + 1) := add_le_add hkaff hlogd
      _ = (C_log + 1) * (Real.log δ⁻¹ + 1) := by ring
  have hdepth : ((1 + holderBoxDepth (t i) s_i K k_aff M m : ℕ) : ℝ) ≤
      D_L * (Real.log δ⁻¹ + 1) := by
    have hdb : (holderBoxDepth (t i) s_i K k_aff M m : ℝ) ≤
        L_coef * ((Nat.clog 2 (max M 1) : ℝ) + m + 1) + k_aff + kK + 7 := by
      have hnat : (holderBoxDepth (t i) s_i K k_aff M m : ℝ) ≤ _ :=
        Nat.cast_le.mpr (holderBoxDepth_le_add (t i) s_i K k_aff M m)
      push_cast at hnat; exact hnat
    have hconst_bd : (kK : ℝ) + 8 ≤ (kK + 8) * (Real.log δ⁻¹ + 1) :=
      le_mul_of_one_le_right (by positivity) hlogd
    rw [Nat.cast_add, Nat.cast_one]
    calc (1 : ℝ) + (holderBoxDepth (t i) s_i K k_aff M m : ℝ)
        ≤ L_coef * ((Nat.clog 2 (max M 1) : ℝ) + m + 1) + (k_aff : ℝ) + ((kK : ℝ) + 8) := by
          linarith [hdb]
      _ ≤ L_coef * ((2 * C_log + 1) * (Real.log δ⁻¹ + 1)) +
            C_log * (Real.log δ⁻¹ + 1) + ((kK : ℝ) + 8) * (Real.log δ⁻¹ + 1) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcm hL_coef) hkaff) hconst_bd
      _ = D_L * (Real.log δ⁻¹ + 1) := by dsimp only [D_L]; ring
  have hwidth : ∀ r, (compositeLayerArch q d t β K δ i r : ℝ) ≤
      D_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := fun r ↦ by
    have hPW : 0 ≤ P_W := by dsimp only [P_W]; positivity
    have hcoord : ∀ u, (compositeLayerCoordArch q d t β K δ i u : ℝ) ≤
        (d i.castSucc + 2 * t i + P_W) *
          δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := fun u ↦ by
      have hbox_le : ∀ v, (holderBoxArch (t i) s_i K k_aff M m v : ℝ) ≤
          P_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := fun v ↦ by
        have hv : (holderBoxArch (t i) s_i K k_aff M m v : ℝ) ≤
            52 * ((t i : ℝ) + s_i + 1) * (s_i + 1) * (2 * t i + 1) ^ s_i *
              ((M + 1 : ℕ) : ℝ) ^ (t i) := by
          exact_mod_cast holderBoxArch_le (t i) s_i K k_aff M m v
        exact hv.trans ((mul_le_mul_of_nonneg_left hM_rpow (by positivity)).trans_eq (by
          dsimp only [P_W]; ring))
      have hmid : ((holderBoxArch (t i) s_i K k_aff M m 0 +
          holderBoxArch (t i) s_i K k_aff M m 0 : ℕ) : ℝ) ≤
          (d i.castSucc + 2 * t i + P_W) *
            δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := by
        rw [Nat.cast_add, holderBoxArch_zero]
        have : (t i + t i : ℝ) ≤ d i.castSucc + 2 * t i + P_W := by linarith
        exact this.trans (le_mul_of_one_le_right (by positivity) hpowd)
      cases u using Fin.cases with
      | zero =>
        change ((![d i.castSucc, t i] 0 : ℕ) : ℝ) ≤ _
        have : ((d i.castSucc : ℕ) : ℝ) ≤ d i.castSucc + 2 * t i + P_W := by linarith
        exact this.trans (le_mul_of_one_le_right (by positivity) hpowd)
      | succ r' =>
        dsimp only [compositeLayerCoordArch]
        obtain ⟨rv, hrv⟩ := r'
        rcases eq_or_ne rv 0 with rfl | hr0
        · rw [show (⟨0, hrv⟩ : Fin _).succ = ⟨1, by omega⟩ from Fin.ext rfl, compArch_mid]
          exact hmid
        · rw [show (⟨rv, hrv⟩ : Fin _).succ = ⟨0 + 1 + rv, by omega⟩ from
            Fin.ext (by simp; omega), compArch_right _ _ (by omega) (by omega)]
          refine (hbox_le _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          linarith
    cases r using Fin.cases with
    | zero =>
      rw [compositeLayerArch, parallelFinArch_zero]
      exact (le_add_of_nonneg_left (show (0 : ℝ) ≤ (d i.succ : ℝ) *
        (d i.castSucc + 2 * t i + P_W) by positivity)).trans
        ((le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity) hpowd))
    | succ r' =>
      rw [compositeLayerArch, parallelFinArch_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
      calc (d i.succ : ℝ) * (compositeLayerCoordArch q d t β K δ i r'.succ : ℝ)
          ≤ (d i.succ : ℝ) * ((d i.castSucc + 2 * t i + P_W) *
              δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β)) :=
            mul_le_mul_of_nonneg_left (hcoord _) (Nat.cast_nonneg _)
        _ ≤ D_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (le_add_of_nonneg_right (Nat.cast_nonneg (d i.castSucc))).trans
              (le_max_right (1 : ℝ)
                ((d i.succ : ℝ) * (d i.castSucc + 2 * t i + P_W) + d i.castSucc))
  have hsp : ((d i.succ * (2 * t i + 2 * ((t i + 1) *
      holderBoxSparsityBound (t i) s_i K k_aff M m)) : ℕ) : ℝ) ≤
      D_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
    have hsp_box : (holderBoxSparsityBound (t i) s_i K k_aff M m : ℝ) ≤
        P_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
      have hsb : (holderBoxSparsityBound (t i) s_i K k_aff M m : ℝ) ≤
          A_box * ((M + 1 : ℕ) : ℝ) ^ (t i) * ((Nat.clog 2 (max M 1) : ℝ) + m + 1) +
            (264 * (t i : ℝ) + 4) * ((k_aff : ℝ) + 1) + (132 * ((kK : ℝ) + 1) + 28) := by
        have hnat : (holderBoxSparsityBound (t i) s_i K k_aff M m : ℝ) ≤ _ :=
          Nat.cast_le.mpr (holderBoxSparsityBound_le_add (t i) s_i K k_aff M m)
        push_cast at hnat
        have hcast_m : ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast_m] at hnat
        exact hnat.trans_eq (by dsimp only [A_box, L_coef]; ring)
      have hc1 : 0 ≤ A_box := by dsimp only [A_box]; positivity
      have hm_part :
          A_box * ((M + 1 : ℕ) : ℝ) ^ (t i) * ((Nat.clog 2 (max M 1) : ℝ) + m + 1) ≤
            (A_box * (3 * A₀) ^ (t i) * (2 * C_log + 1)) *
              δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
        calc A_box * ((M + 1 : ℕ) : ℝ) ^ (t i) * ((Nat.clog 2 (max M 1) : ℝ) + m + 1)
            ≤ A_box * ((3 * A₀) ^ (t i) * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β)) *
                ((2 * C_log + 1) * (Real.log δ⁻¹ + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM_rpow hc1) hcm (by positivity) (by positivity)
          _ = (A_box * (3 * A₀) ^ (t i) * (2 * C_log + 1)) *
                δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
              ring
      have hk_part : (264 * (t i : ℝ) + 4) * ((k_aff : ℝ) + 1) ≤
          (264 * t i + 4) * (C_log + 1) * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) *
            (Real.log δ⁻¹ + 1) := by
        calc (264 * (t i : ℝ) + 4) * ((k_aff : ℝ) + 1)
            ≤ (264 * (t i : ℝ) + 4) * ((C_log + 1) * (Real.log δ⁻¹ + 1)) :=
              mul_le_mul_of_nonneg_left hka1 (by positivity)
          _ = (264 * t i + 4) * (C_log + 1) * 1 * (Real.log δ⁻¹ + 1) := by ring
          _ ≤ _ := by gcongr
      have hconst_part : (132 * (kK + 1 : ℝ) + 28) ≤
          (132 * (kK + 1) + 28) * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) *
            (Real.log δ⁻¹ + 1) := by
        calc (132 * (kK + 1 : ℝ) + 28) = (132 * (kK + 1 : ℝ) + 28) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      calc (holderBoxSparsityBound (t i) s_i K k_aff M m : ℝ)
          ≤ A_box * ((M + 1 : ℕ) : ℝ) ^ (t i) * ((Nat.clog 2 (max M 1) : ℝ) + m + 1) +
              (264 * (t i : ℝ) + 4) * ((k_aff : ℝ) + 1) + (132 * (kK + 1 : ℝ) + 28) := hsb
        _ ≤ (A_box * (3 * A₀) ^ (t i) * (2 * C_log + 1)) *
              δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) +
            (264 * t i + 4) * (C_log + 1) *
              δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) +
            (132 * (kK + 1) + 28) *
              δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) :=
            add_le_add (add_le_add hm_part hk_part) hconst_part
        _ = P_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
            simp only [P_S]; ring
    push_cast
    have h2t : 2 * (t i : ℝ) ≤ 2 * (t i : ℝ) *
        δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
      calc 2 * (t i : ℝ) = 2 * (t i : ℝ) * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    calc (d i.succ : ℝ) * (2 * (t i : ℝ) + 2 * ((t i + 1 : ℝ) *
            (holderBoxSparsityBound (t i) s_i K k_aff M m : ℝ)))
        ≤ (d i.succ : ℝ) * (2 * t i * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) *
              (Real.log δ⁻¹ + 1) +
            2 * ((t i + 1 : ℝ) * (P_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) *
              (Real.log δ⁻¹ + 1)))) := by gcongr
      _ = ((d i.succ : ℝ) * (2 * t i + 2 * (t i + 1) * P_S)) *
            δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by ring
      _ ≤ D_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
          gcongr; exact le_max_right 1 _
  exact ⟨hdepth, hwidth, hsp⟩

/-- Intrinsic complexity bounds for the uniform composite Hölder ReLU approximator:
for every `δ ∈ (0, 1]`, depth is `O(log δ⁻¹ + 1)`, every layer width is `O(δ⁻¹ ^ (t_* / β_*))`,
and sparsity is `O(δ⁻¹ ^ (t_* / β_*) * (log δ⁻¹ + 1))` with constant `C` independent of `δ`. -/
theorem compositeApproxComplexity_le (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K : ℝ)
    (hβ : ∀ i, 0 < β i) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (compositeApproxDepth q t β K δ : ℝ) ≤ C * (Real.log δ⁻¹ + 1) ∧
      (∀ j, (compositeApproxArch q d t β K δ j : ℝ) ≤
        C * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β)) ∧
      (compositeApproxSparsityBound q d t β K δ : ℝ) ≤
        C * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
  choose D_L D_W D_S hDL hDW hDS hLayer using
    fun i : Fin (q + 1) ↦ layer_width_and_sparsity_const d t β K hβ hK i
  let C_L : ℝ := (q : ℝ) + ∑ i : Fin (q + 1), D_L i
  let C_W : ℝ := max (2 * ∑ i : Fin (q + 2), (d i : ℝ))
    (Finset.univ.sup' Finset.univ_nonempty D_W)
  let C_S : ℝ := (2 : ℝ) ^ q * ∑ i : Fin (q + 1), D_S i
  let C : ℝ := max 1 (max C_L (max C_W C_S))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun δ hδ0 hδ1 ↦ ?_⟩
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have hlogd : 1 ≤ Real.log δ⁻¹ + 1 := by linarith [Real.log_nonneg hδinv]
  have hpowd : 1 ≤ δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) :=
    Real.one_le_rpow hδinv (div_nonneg (Nat.cast_nonneg _) (intrinsicSmoothness_pos t hβ).le)
  refine ⟨?_, ?_, ?_⟩
  · rw [compositeApproxDepth, compPrefixDepth_eq, Nat.cast_add, Nat.cast_sum]
    have hsum : (∑ i ∈ Finset.range (q + 1), (layerDepthNat q t β K δ i : ℝ)) ≤
        (∑ i : Fin (q + 1), D_L i) * (Real.log δ⁻¹ + 1) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [layerDepthNat, i.isLt, ↓reduceDIte]
      exact (hLayer i δ hδ0 hδ1).1
    have hq : (q : ℝ) ≤ (q : ℝ) * (Real.log δ⁻¹ + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg q) hlogd
    calc (q : ℝ) + ∑ i ∈ Finset.range (q + 1), (layerDepthNat q t β K δ i : ℝ)
        ≤ C_L * (Real.log δ⁻¹ + 1) := by dsimp only [C_L]; linarith
      _ ≤ C * (Real.log δ⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · intro j
    have hW_le : ∃ B : ℕ, (B : ℝ) ≤ C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) ∧
        (∀ i ≤ q, ∀ r, layerArchNat q d t β K δ i r ≤ B) ∧
        (∀ i < q, layerArchNat q d t β K δ (i + 1) 0 +
          layerArchNat q d t β K δ (i + 1) 0 ≤ B) := by
      let B := Nat.floor (C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β))
      have hCW_pos : 0 < C_W := lt_of_lt_of_le (hDW 0)
        ((Finset.le_sup' D_W (Finset.mem_univ 0)).trans (le_max_right _ _))
      have hCW_nn : 0 ≤ C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := by
        positivity
      have harch_bd : ∀ i (hi : i ≤ q) (r : Fin (layerDepthNat q t β K δ i + 2)),
          ((layerArchNat q d t β K δ i r : ℕ) : ℝ) ≤
            C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := fun i hi r ↦ by
        let i' : Fin (q + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
        have hlt : i < q + 1 := Nat.lt_succ_of_le hi
        simp only [layerArchNat, hlt, ↓reduceDIte, castDepthArch_eq_finCast]
        have hDW_le : D_W i' ≤ C_W :=
          (Finset.le_sup' D_W (Finset.mem_univ i')).trans (le_max_right _ _)
        exact (hLayer i' δ hδ0 hδ1).2.1 _ |>.trans
          (mul_le_mul_of_nonneg_right hDW_le (by positivity))
      have hmid_bd : ∀ i < q, ((layerArchNat q d t β K δ (i + 1) 0 +
          layerArchNat q d t β K δ (i + 1) 0 : ℕ) : ℝ) ≤
            C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := fun i hi ↦ by
        rw [layerArchNat_zero]; push_cast
        have hdn : (dNat q d (i + 1) : ℝ) ≤ ∑ l : Fin (q + 2), (d l : ℝ) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
            (Finset.mem_univ (⟨min (i + 1) (q + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
              Fin (q + 2)))
        calc (dNat q d (i + 1) : ℝ) + dNat q d (i + 1)
            ≤ 2 * ∑ l : Fin (q + 2), (d l : ℝ) := by linarith
          _ ≤ C_W := le_max_left _ _
          _ ≤ C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) :=
              le_mul_of_one_le_right hCW_pos.le hpowd
      have hB_le : ∀ (m : ℕ),
          (m : ℝ) ≤ C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) →
          m ≤ Nat.floor (C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β)) :=
        fun _ hm ↦ Nat.le_floor hm
      exact ⟨B, Nat.floor_le hCW_nn, fun i hi r ↦ hB_le _ (harch_bd i hi r),
        fun i hi ↦ hB_le _ (hmid_bd i hi)⟩
    obtain ⟨B, hB_le, hp_le, hmid_le⟩ := hW_le
    have harch_le : compositeApproxArch q d t β K δ j ≤ B := by
      rw [compositeApproxArch]
      exact compPrefixArch_le _ _ q B hp_le hmid_le j
    calc (compositeApproxArch q d t β K δ j : ℝ)
        ≤ (B : ℝ) := by exact_mod_cast harch_le
      _ ≤ C_W * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) := hB_le
      _ ≤ C * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
  · rw [compositeApproxSparsityBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    calc (2 : ℝ) ^ q * ∑ i : Fin (q + 1), _
        ≤ (2 : ℝ) ^ q * ∑ i : Fin (q + 1),
            D_S i * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) *
              (Real.log δ⁻¹ + 1) := by
          gcongr with i; exact (hLayer i δ hδ0 hδ1).2.2
      _ = C_S * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; dsimp only [C_S]; ring
      _ ≤ C * δ⁻¹ ^ (intrinsicDim q t β / intrinsicSmoothness q t β) * (Real.log δ⁻¹ + 1) := by
          gcongr; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma norm_sub_compVars_le {d_in d_t : ℕ} (vars : Fin d_t → Fin d_in)
    (x y : Fin d_in → ℝ) :
    ‖(fun k ↦ x (vars k)) - (fun k ↦ y (vars k))‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun k ↦
    norm_le_pi_norm (x - y) (vars k)

private lemma composite_error_propagation {q : ℕ} {d : Fin (q + 2) → ℕ}
    {β : Fin (q + 1) → ℝ} {a b : Fin (q + 2) → ℝ} {K δ : ℝ}
    (hβ : ∀ l, 0 < β l) (hK : 0 ≤ K) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (F G : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ))
    (hF_box : ∀ (i : Fin (q + 1)),
      ∀ x ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc),
      F i x ∈ closedBox (d i.succ) (a i.succ) (b i.succ))
    (hG_box : ∀ (i : Fin (q + 1)) x, G i x ∈ closedBox (d i.succ) (a i.succ) (b i.succ))
    (hF_mod : ∀ (i : Fin (q + 1)),
      ∀ x ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc),
      ∀ y ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc), ∀ j,
      |F i x j - F i y j| ≤ K * ‖x - y‖ ^ min (β i) 1)
    (hFG : ∀ (i : Fin (q + 1)),
      ∀ x ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc), ∀ j,
      |G i x j - F i x j| ≤ compositeLayerTarget q β K δ i) :
    let F_nat : (i : ℕ) → (Fin (dNat q d i) → ℝ) → (Fin (dNat q d (i + 1)) → ℝ) := fun i x ↦
      if h : i < q + 1 then
        castVec (dNat_eq d h).symm (F ⟨i, h⟩ (castVec (dNat_eq d (Nat.le_of_lt h)) x))
      else 0
    let G_nat : (i : ℕ) → (Fin (dNat q d i) → ℝ) → (Fin (dNat q d (i + 1)) → ℝ) := fun i x ↦
      if h : i < q + 1 then
        castVec (dNat_eq d h).symm (G ⟨i, h⟩ (castVec (dNat_eq d (Nat.le_of_lt h)) x))
      else 0
    ∀ (z : Fin (dNat q d 0) → ℝ),
      castVec (dNat_eq d (Nat.zero_le (q + 1))) z ∈ closedBox (d 0) (a 0) (b 0) →
      ∀ k (hk : k ≤ q),
        (evalFunSeq (dNat q d) F_nat k z ∈
            closedBox (dNat q d (k + 1)) (a ⟨k + 1, by omega⟩) (b ⟨k + 1, by omega⟩)) ∧
        (evalFunSeq (dNat q d) G_nat k z ∈
            closedBox (dNat q d (k + 1)) (a ⟨k + 1, by omega⟩) (b ⟨k + 1, by omega⟩)) ∧
        ‖evalFunSeq (dNat q d) G_nat k z - evalFunSeq (dNat q d) F_nat k z‖ ≤
          (1 + K) ^ k * compositeLayerTarget q β K δ ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro F_nat G_nat z hz k
  induction k with
  | zero =>
    intro hk
    have hz' : castVec (dNat_eq d (Nat.zero_le (q + 1))) z ∈
        closedBox (d (0 : Fin (q + 1)).castSucc) (a (0 : Fin (q + 1)).castSucc)
          (b (0 : Fin (q + 1)).castSucc) := hz
    have hF0 : evalFunSeq (dNat q d) F_nat 0 z ∈
        closedBox (dNat q d 1) (a ⟨1, by omega⟩) (b ⟨1, by omega⟩) := by
      simp only [evalFunSeq, F_nat, Nat.zero_lt_succ, ↓reduceDIte]
      exact mem_closedBox.mpr fun j ↦ by
        rw [castVec_apply]; exact mem_closedBox.mp (hF_box 0 _ hz') _
    have hG0 : evalFunSeq (dNat q d) G_nat 0 z ∈
        closedBox (dNat q d 1) (a ⟨1, by omega⟩) (b ⟨1, by omega⟩) := by
      simp only [evalFunSeq, G_nat, Nat.zero_lt_succ, ↓reduceDIte]
      exact mem_closedBox.mpr fun j ↦ by
        rw [castVec_apply]; exact mem_closedBox.mp (hG_box 0 _) _
    refine ⟨hF0, hG0, ?_⟩
    rw [pow_zero, one_mul]
    refine (pi_norm_le_iff_of_nonneg (compositeLayerTarget_pos hδ0 _).le).mpr fun j ↦ ?_
    simp only [evalFunSeq, F_nat, G_nat, Nat.zero_lt_succ, ↓reduceDIte, Pi.sub_apply,
      Real.norm_eq_abs]
    rw [castVec_apply, castVec_apply]
    exact hFG 0 _ hz' _
  | succ k ih =>
    intro hk
    obtain ⟨hFk, hGk, hdiff_k⟩ := ih (Nat.le_of_succ_le hk)
    let i : Fin (q + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hlt : k + 1 < q + 1 := i.isLt
    have hGx : castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) G_nat k z) ∈
        closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc) :=
      mem_closedBox.mpr fun j ↦ by rw [castVec_apply]; exact mem_closedBox.mp hGk _
    have hFx : castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) F_nat k z) ∈
        closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc) :=
      mem_closedBox.mpr fun j ↦ by rw [castVec_apply]; exact mem_closedBox.mp hFk _
    have hF_succ : evalFunSeq (dNat q d) F_nat (k + 1) z ∈
        closedBox (dNat q d (k + 2)) (a ⟨k + 2, by omega⟩) (b ⟨k + 2, by omega⟩) := by
      simp only [evalFunSeq, F_nat, hlt, ↓reduceDIte]
      exact mem_closedBox.mpr fun j ↦ by
        rw [castVec_apply]; exact mem_closedBox.mp (hF_box i _ hFx) _
    have hG_succ : evalFunSeq (dNat q d) G_nat (k + 1) z ∈
        closedBox (dNat q d (k + 2)) (a ⟨k + 2, by omega⟩) (b ⟨k + 2, by omega⟩) := by
      simp only [evalFunSeq, G_nat, hlt, ↓reduceDIte]
      exact mem_closedBox.mpr fun j ↦ by
        rw [castVec_apply]; exact mem_closedBox.mp (hG_box i _) _
    refine ⟨hF_succ, hG_succ, ?_⟩
    have hα_pos : 0 < min (β i) 1 := lt_min (hβ i) zero_lt_one
    have hα_le : min (β i) 1 ≤ 1 := min_le_right _ _
    have hη_pos : 0 < compositeApproxEta q K δ := compositeApproxEta_pos hδ0
    have hpow_eq : (compositeLayerTarget q β K δ ⟨k, by omega⟩) ^ min (β i) 1 =
        compositeLayerTarget q β K δ i := by
      rw [compositeLayerTarget, compositeLayerTarget, ← Real.rpow_mul hη_pos.le,
        tailSmoothProd_step q β k hk]
      congr 1; change 1 / (min (β i) 1 * tailSmoothProd q β i) * min (β i) 1 = _
      have htpos := (tailSmoothProd_pos hβ i).ne'
      field_simp [hα_pos.ne', htpos]
    have hnorm_cast :
        ‖castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) G_nat k z) -
          castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) F_nat k z)‖ ≤
          ‖evalFunSeq (dNat q d) G_nat k z - evalFunSeq (dNat q d) F_nat k z‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        rw [castVec_apply, castVec_apply]
        exact norm_le_pi_norm (evalFunSeq (dNat q d) G_nat k z -
          evalFunSeq (dNat q d) F_nat k z) _
    have hmod_le :
        K * ‖castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) G_nat k z) -
            castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) F_nat k z)‖ ^
            min (β i) 1 ≤
          K * ((1 + K) ^ k) ^ min (β i) 1 * compositeLayerTarget q β K δ i := by
      have hr1 := Real.rpow_le_rpow (norm_nonneg _) (hnorm_cast.trans hdiff_k) hα_pos.le
      rw [Real.mul_rpow (pow_nonneg (by linarith) k) (compositeLayerTarget_pos hδ0 _).le,
        hpow_eq] at hr1
      exact (mul_le_mul_of_nonneg_left hr1 hK).trans_eq (by ring)
    have hpow_k_le : ((1 + K) ^ k) ^ min (β i) 1 ≤ (1 + K) ^ k :=
      Real.rpow_le_self_of_one_le (one_le_pow₀ (by linarith)) hα_le
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (pow_nonneg (by linarith) _) (compositeLayerTarget_pos hδ0 _).le)).mpr fun j ↦ ?_
    simp only [evalFunSeq, G_nat, F_nat, hlt, ↓reduceDIte, Pi.sub_apply, Real.norm_eq_abs]
    rw [castVec_apply, castVec_apply]
    set g_k := castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) G_nat k z)
    set f_k := castVec (dNat_eq d (Nat.le_of_lt hlt)) (evalFunSeq (dNat q d) F_nat k z)
    set j' : Fin (d i.succ) := Fin.cast (dNat_eq d hlt) j
    calc |G i g_k j' - F i f_k j'|
        ≤ |G i g_k j' - F i g_k j'| + |F i g_k j' - F i f_k j'| := abs_sub_le _ _ _
      _ ≤ compositeLayerTarget q β K δ i + K * ‖g_k - f_k‖ ^ min (β i) 1 :=
          add_le_add (hFG i g_k hGx j') (hF_mod i g_k hGx f_k hFx j')
      _ ≤ compositeLayerTarget q β K δ i +
            K * ((1 + K) ^ k) ^ min (β i) 1 * compositeLayerTarget q β K δ i :=
          add_le_add le_rfl hmod_le
      _ ≤ (1 + K * (1 + K) ^ k) * compositeLayerTarget q β K δ i := by
          have hk_le := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_k_le hK)
            (compositeLayerTarget_pos (q := q) (β := β) (K := K) hδ0 i).le
          calc compositeLayerTarget q β K δ i +
                K * ((1 + K) ^ k) ^ min (β i) 1 * compositeLayerTarget q β K δ i
              ≤ compositeLayerTarget q β K δ i +
                  K * (1 + K) ^ k * compositeLayerTarget q β K δ i :=
                add_le_add le_rfl (hk_le.trans_eq (by ring))
            _ = (1 + K * (1 + K) ^ k) * compositeLayerTarget q β K δ i := by ring
      _ ≤ (1 + K) ^ (k + 1) * compositeLayerTarget q β K δ i := by
          refine mul_le_mul_of_nonneg_right ?_ (compositeLayerTarget_pos hδ0 i).le
          have h1k : 1 ≤ (1 + K) ^ k := one_le_pow₀ (by linarith)
          rw [pow_succ']; nlinarith

/-- Uniform `1`-weight-bounded deep ReLU network approximation for hierarchical composite
Hölder functions `g ∈ CompositeHolderClass q d t β a₀ b₀ K` on `closedBox (d 0) a₀ b₀`. -/
theorem exists_networkClass_approx_compositeHolderClass {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {a₀ b₀ K δ : ℝ}
    (hβ : ∀ i, 0 < β i) (hK : 0 ≤ K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {g : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hg : g ∈ CompositeHolderClass q d t β a₀ b₀ K) :
    ∃ g_hat ∈ networkClass (compositeApproxDepth q t β K δ)
        (compositeApproxArch q d t β K δ) (compositeApproxSparsityBound q d t β K δ) K,
      ∀ z ∈ closedBox (d 0) a₀ b₀, ∀ j,
        |castVec (compositeApproxArch_last q d t β K δ)
          (g_hat (castVec (compositeApproxArch_zero q d t β K δ).symm z)) j - g z j| ≤ δ := by
  obtain ⟨a, b, vars, hcomp, rfl, rfl, hab_bd, hh, himg, hge⟩ :=
    evalCompositeExt_eq_of_mem_compositeHolderClass hg
  have hcoord : ∀ (i : Fin (q + 1)) (j : Fin (d i.succ)),
      ∃ θ : Params (holderBoxDepth (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i))
        (holderBoxArch (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i)),
        IsWeightBounded θ 1 ∧
        totalSparsity θ ≤ (t i + 1) * holderBoxSparsityBound (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i) ∧
        (∀ u, eval θ u 0 ∈ Set.Icc (a i.succ) (b i.succ)) ∧
        ∀ u ∈ closedBox (t i) (a i.castSucc) (b i.castSucc),
          |eval θ u 0 - boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j) u| ≤
            compositeLayerTarget q β K δ i := fun i j ↦ by
    have hlo : -K ≤ a i.succ := (abs_le.mp (hab_bd i.succ).2.1).1
    have hhi : b i.succ ≤ K := (abs_le.mp (hab_bd i.succ).2.2).2
    have hsub := exists_networkClass_approx_holder_closedBox_mem_Icc
      (d := t i) (β := β i) (K := K) (δ_scale := compositeLayerDeltaScale q β K δ i)
      (lo := a i.succ) (hi := b i.succ) (hβ i) hK (compositeLayerDeltaScale_pos hδ0 i)
      hlo (hab_bd i.succ).1.le hhi
      (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i)
      (one_le_compositeLayerGridM q t β K δ i)
    obtain ⟨g_ij, hg_ij, hmem_ij, happ_ij⟩ := hsub.2.2.2.2 (a i.castSucc) (b i.castSucc)
      (hab_bd i.castSucc).1 (hab_bd i.castSucc).2.1 (hab_bd i.castSucc).2.2 (hcomp i j)
      (hh i j) (himg i j)
    rcases hg_ij with ⟨θ₀, rfl, hwb₀, hsp₀, _⟩
    obtain ⟨θ, hev, hwb, _, _, htot⟩ := exists_params_eq_eval_totalSparsity_le
      (one_le_holderBoxDepth _ _ _ _ _ _) zero_le_one hwb₀ hsp₀
    rw [holderBoxArch_zero] at htot
    refine ⟨θ, hwb, htot, fun u ↦ by rw [hev]; exact hmem_ij u, fun u hu ↦ ?_⟩
    rw [hev]
    exact (happ_ij u hu).trans (compositeLayerError_le hβ hK hδ0 i)
  choose θ_c hwb_c htot_c hmem_c happ_c using hcoord
  let layerP : (i : Fin (q + 1)) → Params _ (compositeLayerArch q d t β K δ i) := fun i ↦
    parallelFinParams (fun j ↦ compParams (coordParams (vars i j)) (θ_c i j)
        (holderBoxArch_zero (t i) _ _ _ _ _).symm)
      (fun _ ↦ rfl)
  let θ_nat : (i : ℕ) → Params (layerDepthNat q t β K δ i) (layerArchNat q d t β K δ i) :=
    fun i ↦
      if h : i < q + 1 then
        castArch (transportParams (by simp [layerDepthNat, h]) (layerP ⟨i, h⟩) (fun _ ↦ rfl))
          (fun r ↦ by dsimp only [layerArchNat]; simp only [h, ↓reduceDIte])
      else
        zeroParams (layerDepthNat q t β K δ i) (layerArchNat q d t β K δ i)
  let hbr := fun i ↦
    (layerArchNat_last q d t β K δ i).trans (layerArchNat_zero q d t β K δ (i + 1)).symm
  let θ_all : Params (compositeApproxDepth q t β K δ) (compositeApproxArch q d t β K δ) :=
    compPrefixParams (layerDepthNat q t β K δ) (layerArchNat q d t β K δ) θ_nat hbr q
  have hwb_all : IsWeightBounded θ_all 1 := by
    refine isWeightBounded_compPrefixParams hbr zero_le_one (fun i ↦ ?_) q
    dsimp only [θ_nat]; split_ifs with h
    · rw [isWeightBounded_castArch]
      refine isWeightBounded_transportParams _ _ (isWeightBounded_parallelFinParams zero_le_one _
        fun j ↦ isWeightBounded_compParams _ zero_le_one (isWeightBounded_coordParams _ le_rfl)
          (hwb_c ⟨i, h⟩ j))
    · exact isWeightBounded_zeroParams zero_le_one
  have hsp_i : ∀ i : Fin (q + 1), totalSparsity (θ_nat i.val) ≤
      d i.succ * (2 * t i + 2 * ((t i + 1) *
        holderBoxSparsityBound (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i)
          (compositeLayerProdPrecision q t β K δ i))) := fun i ↦ by
    dsimp only [θ_nat]
    simp only [i.isLt, ↓reduceDIte, Fin.eta, totalSparsity_castArch, totalSparsity_transportParams]
    refine (totalSparsity_parallelFinParams_eq _ (fun _ ↦ rfl)).trans_le ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 * t i + 2 * ((t i + 1) *
        holderBoxSparsityBound (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i)))
        fun j _ ↦ ?_).trans_eq (by simp)
    refine (totalSparsity_compParams_le _ _ _).trans ?_
    rw [totalSparsity_coordParams]; have := htot_c i j; omega
  have hsp_all : hiddenSparsity θ_all ≤ compositeApproxSparsityBound q d t β K δ := by
    refine (hiddenSparsity_le_totalSparsity _).trans
      ((totalSparsity_compPrefixParams_le θ_nat hbr q).trans ?_)
    rw [compositeApproxSparsityBound, ← Fin.sum_univ_eq_sum_range]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ ↦ hsp_i i)
  have hθ_nat_eval : ∀ (i : Fin (q + 1)) (w : Fin (dNat q d i.val) → ℝ),
      castVec (layerArchNat_last q d t β K δ i.val)
        (eval (θ_nat i.val) (castVec (layerArchNat_zero q d t β K δ i.val).symm w)) =
        castVec (dNat_eq d i.isLt).symm
          (fun j : Fin (d i.succ) ↦ eval (θ_c i j)
            (fun k ↦ castVec (dNat_eq d (Nat.le_of_lt i.isLt)) w (vars i j k)) 0) :=
    fun i w ↦ by
      ext j
      dsimp only [θ_nat]
      simp only [i.isLt, ↓reduceDIte, Fin.eta, castVec_apply, eval_castArch]
      have hlen : 0 + 1 + holderBoxDepth (t i) (holderOrder (β i)) K
          (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
          (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i) =
          layerDepthNat q t β K δ i.val := by simp [layerDepthNat, i.isLt]
      have h0_eq : castDepthArch hlen (compositeLayerArch q d t β K δ i) 0 =
          compositeLayerArch q d t β K δ i 0 := castDepthArch_zero _ _
      have hl_eq : castDepthArch hlen (compositeLayerArch q d t β K δ i)
          (Fin.last (layerDepthNat q t β K δ i.val + 1)) =
          compositeLayerArch q d t β K δ i (Fin.last _) := castDepthArch_last _ _
      rw [eval_transportParams _ (layerP i) (fun _ ↦ rfl) h0_eq hl_eq]
      let j' : Fin (d i.succ) := Fin.cast (dNat_eq d i.isLt) j
      have hlast_arch : compositeLayerArch q d t β K δ i (Fin.last _) = d i.succ := by
        rw [compositeLayerArch,
          show (Fin.last (0 + 1 + _ + 1) : Fin _) = (Fin.last _).succ from rfl,
          parallelFinArch_succ]
        dsimp only [compositeLayerCoordArch]
        rw [Finset.sum_congr (g := fun _ ↦ 1) rfl fun _ _ ↦ by
            rw [Fin.succ_last]; exact (compArch_last _ _).trans (holderBoxArch_last _ _ _ _ _ _),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      let z_in : Fin (compositeLayerArch q d t β K δ i 0) → ℝ :=
        castVec (by rw [compositeLayerArch, parallelFinArch_zero]; exact congrArg d (Fin.ext rfl))
          (castVec (dNat_eq d (Nat.le_of_lt i.isLt)) w)
      let θ_blk := fun j₁ : Fin (d i.succ) ↦
        compParams (coordParams (vars i j₁)) (θ_c i j₁) (holderBoxArch_zero (t i) _ _ _ _ _).symm
      have h1 : ∀ _ : Fin (d i.succ), compArch ![d i.castSucc, t i]
          (holderBoxArch (t i) (holderOrder (β i)) K
            (holderBoxAffExp K (compositeLayerDeltaScale q β K δ i))
            (compositeLayerGridM q t β K δ i) (compositeLayerProdPrecision q t β K δ i))
          (Fin.last _).succ = 1 := fun _ ↦ by
        rw [Fin.succ_last]; exact (compArch_last _ _).trans (holderBoxArch_last _ _ _ _ _ _)
      have hp := eval_parallelFinParams_unit θ_blk (fun _ ↦ rfl) h1 z_in j'
      have hz_in : castVec h0_eq (castVec (by simp [layerArchNat, i.isLt])
          (castVec (layerArchNat_zero q d t β K δ i.val).symm w)) = z_in := by
        ext r; simp only [castVec_apply, z_in]; rfl
      have hj_in : Fin.cast hl_eq (Fin.cast (by simp [layerArchNat, i.isLt])
          (Fin.cast (layerArchNat_last q d t β K δ i.val).symm j)) =
          Fin.cast hlast_arch.symm j' := by
        ext; simp only [Fin.val_cast, j']
      change eval (layerP i) _ _ = _
      rw [hz_in, hj_in]
      have hsub : eval (layerP i) z_in (Fin.cast hlast_arch.symm j') =
          eval (parallelFinParams θ_blk (fun _ ↦ rfl)) z_in
            (Fin.cast ((parallelFinArch_succ _ (Fin.last _)).trans (by
              rw [Finset.sum_congr (g := fun _ ↦ 1) rfl fun j₁ _ ↦ h1 j₁,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                mul_one])).symm j') := rfl
      rw [hsub, hp]; dsimp only [θ_blk]
      refine (eval_comp_apply _ _ _ _ _).trans ?_
      have hfin_j : Fin.cast (dNat_eq d i.isLt).symm.symm j = j' := rfl
      rw [hfin_j]
      congr 1
      ext k; exact (castVec_apply _ _ k).trans ((eval_coordParams (vars i j') _ _).trans rfl)
  let G : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ) := fun i x j ↦
    eval (θ_c i j) (fun k ↦ x (vars i j k)) 0
  let F : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → (Fin (d i.succ) → ℝ) := fun i x j ↦
    boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j) (fun k ↦ x (vars i j k))
  have hd_last : dNat q d (q + 1) = d (Fin.last (q + 1)) := dNat_eq d le_rfl
  have hd_zero : dNat q d 0 = d 0 := dNat_eq d (Nat.zero_le (q + 1))
  have hθ_box : ∀ z j, |eval θ_all z j| ≤ K := fun z j ↦ by
    let F_nat : (i : ℕ) → (Fin (dNat q d i) → ℝ) → (Fin (dNat q d (i + 1)) → ℝ) := fun i x ↦
      if h : i < q + 1 then
        castVec (dNat_eq d h).symm (G ⟨i, h⟩ (castVec (dNat_eq d (Nat.le_of_lt h)) x))
      else 0
    let z_nat : Fin (dNat q d 0) → ℝ :=
      castVec hd_zero.symm (castVec (compositeApproxArch_zero q d t β K δ) z)
    have hev := eval_compPrefixParams (dNat q d) (layerArchNat_zero q d t β K δ)
      (layerArchNat_last q d t β K δ) θ_nat q z_nat
    have hFun_eq : ∀ k (hk : k ≤ q) x,
        evalFunSeq (dNat q d) (fun i w ↦ castVec (layerArchNat_last q d t β K δ i)
          (eval (θ_nat i) (castVec (layerArchNat_zero q d t β K δ i).symm w))) k x =
          evalFunSeq (dNat q d) F_nat k x := fun k ↦ by
      induction k with
      | zero =>
        intro _ x; simp only [evalFunSeq, F_nat, Nat.zero_lt_succ, ↓reduceDIte]
        exact hθ_nat_eval 0 x
      | succ k ih =>
        intro hk x; simp only [evalFunSeq, F_nat, Nat.lt_succ_of_le hk, ↓reduceDIte]
        rw [ih (Nat.le_of_succ_le hk) x]; exact hθ_nat_eval ⟨k + 1, Nat.lt_succ_of_le hk⟩ _
    have hmem_last : evalFunSeq (dNat q d) F_nat q z_nat ∈
        closedBox (dNat q d (q + 1)) (a (Fin.last (q + 1))) (b (Fin.last (q + 1))) := by
      have hstep (k : ℕ) (hk : k ≤ q) : ∀ x,
          evalFunSeq (dNat q d) F_nat k x ∈
            closedBox (dNat q d (k + 1)) (a ⟨k + 1, by omega⟩) (b ⟨k + 1, by omega⟩) := by
        induction k with
        | zero =>
          intro x; simp only [evalFunSeq, F_nat, Nat.zero_lt_succ, ↓reduceDIte]
          exact mem_closedBox.mpr fun r ↦ by
            rw [castVec_apply]; exact hmem_c 0 _ _
        | succ k _ =>
          intro x; simp only [evalFunSeq, F_nat, Nat.lt_succ_of_le hk, ↓reduceDIte]
          exact mem_closedBox.mpr fun r ↦ by
            rw [castVec_apply]; exact hmem_c ⟨k + 1, Nat.lt_succ_of_le hk⟩ _ _
      exact hstep q le_rfl _
    rw [hFun_eq q le_rfl] at hev
    let j_nat : Fin (dNat q d (q + 1)) :=
      Fin.cast ((compositeApproxArch_last q d t β K δ).trans hd_last.symm) j
    have hmem_j := mem_closedBox.mp hmem_last j_nat
    have heval_j : eval θ_all z j = evalFunSeq (dNat q d) F_nat q z_nat j_nat := by
      have hz_cancel : castVec ((compPrefixArch_zero (layerDepthNat q t β K δ)
          (layerArchNat q d t β K δ) q).trans (layerArchNat_zero q d t β K δ 0)).symm
          z_nat = z := by
        ext r; simp only [castVec_apply, z_nat]; rfl
      rw [← hz_cancel]
      have hj_eq := congrFun hev j_nat
      rw [castVec_apply] at hj_eq
      rw [← hj_eq]
      congr 1
    rw [heval_j, abs_le]
    exact ⟨(abs_le.mp (hab_bd (Fin.last (q + 1))).2.1).1.trans hmem_j.1,
      hmem_j.2.trans (abs_le.mp (hab_bd (Fin.last (q + 1))).2.2).2⟩
  refine ⟨eval θ_all, ⟨θ_all, rfl, hwb_all, hsp_all, hθ_box⟩, fun z hz j ↦ ?_⟩
  have hF_box : ∀ (i : Fin (q + 1)),
      ∀ x ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc),
      F i x ∈ closedBox (d i.succ) (a i.succ) (b i.succ) := fun i x hx ↦
    mem_closedBox.mpr fun j' ↦ (hh i j').boxExtend_mem_Icc (hab_bd i.castSucc).1 (himg i j')
      (mem_closedBox.mpr fun k ↦ mem_closedBox.mp hx (vars i j' k))
  have hG_box : ∀ (i : Fin (q + 1)) x,
      G i x ∈ closedBox (d i.succ) (a i.succ) (b i.succ) := fun i x ↦
    mem_closedBox.mpr fun j' ↦ hmem_c i j' _
  have hF_mod : ∀ (i : Fin (q + 1)),
      ∀ x ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc),
      ∀ y ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc), ∀ j',
      |F i x j' - F i y j'| ≤ K * ‖x - y‖ ^ min (β i) 1 := fun i x hx y hy j' ↦ by
    have hx' : (fun k ↦ x (vars i j' k)) ∈ closedBox (t i) (a i.castSucc) (b i.castSucc) :=
      mem_closedBox.mpr fun k ↦ mem_closedBox.mp hx (vars i j' k)
    have hy' : (fun k ↦ y (vars i j' k)) ∈ closedBox (t i) (a i.castSucc) (b i.castSucc) :=
      mem_closedBox.mpr fun k ↦ mem_closedBox.mp hy (vars i j' k)
    have hmod := (hh i j').abs_boxExtend_sub_le (hab_bd i.castSucc).1 hx' hy'
    exact hmod.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (norm_sub_compVars_le (vars i j') x y) (lt_min (hβ i) zero_lt_one).le) hK)
  have hFG : ∀ (i : Fin (q + 1)),
      ∀ x ∈ closedBox (d i.castSucc) (a i.castSucc) (b i.castSucc), ∀ j',
      |G i x j' - F i x j'| ≤ compositeLayerTarget q β K δ i := fun i x hx j' ↦
    happ_c i j' _ (mem_closedBox.mpr fun k ↦ mem_closedBox.mp hx (vars i j' k))
  let z_nat : Fin (dNat q d 0) → ℝ := castVec hd_zero.symm z
  have hz_nat : castVec (dNat_eq d (Nat.zero_le (q + 1))) z_nat ∈ closedBox (d 0) (a 0) (b 0) :=
    mem_closedBox.mpr fun r ↦ by
      have hr : castVec (dNat_eq d (Nat.zero_le (q + 1))) z_nat r = z r := rfl
      rw [hr]
      exact mem_closedBox.mp hz r
  have hprop := composite_error_propagation hβ hK hδ0 hδ1 F G hF_box hG_box hF_mod hFG
    z_nat hz_nat q le_rfl
  let F_nat : (i : ℕ) → (Fin (dNat q d i) → ℝ) → (Fin (dNat q d (i + 1)) → ℝ) := fun i x ↦
    if h : i < q + 1 then
      castVec (dNat_eq d h).symm (F ⟨i, h⟩ (castVec (dNat_eq d (Nat.le_of_lt h)) x))
    else 0
  let G_nat : (i : ℕ) → (Fin (dNat q d i) → ℝ) → (Fin (dNat q d (i + 1)) → ℝ) := fun i x ↦
    if h : i < q + 1 then
      castVec (dNat_eq d h).symm (G ⟨i, h⟩ (castVec (dNat_eq d (Nat.le_of_lt h)) x))
    else 0
  have hev := eval_compPrefixParams (dNat q d) (layerArchNat_zero q d t β K δ)
    (layerArchNat_last q d t β K δ) θ_nat q z_nat
  have hG_eq : evalFunSeq (dNat q d) (fun i w ↦ castVec (layerArchNat_last q d t β K δ i)
      (eval (θ_nat i) (castVec (layerArchNat_zero q d t β K δ i).symm w))) q z_nat =
      evalFunSeq (dNat q d) G_nat q z_nat := by
    suffices h : ∀ k (hk : k ≤ q) x,
        evalFunSeq (dNat q d) (fun i w ↦ castVec (layerArchNat_last q d t β K δ i)
          (eval (θ_nat i) (castVec (layerArchNat_zero q d t β K δ i).symm w))) k x =
          evalFunSeq (dNat q d) G_nat k x from h q le_rfl z_nat
    intro k; induction k with
    | zero =>
      intro _ x; simp only [evalFunSeq, G_nat, Nat.zero_lt_succ, ↓reduceDIte]
      exact hθ_nat_eval 0 x
    | succ k ih =>
      intro hk x; simp only [evalFunSeq, G_nat, Nat.lt_succ_of_le hk, ↓reduceDIte]
      rw [ih (Nat.le_of_succ_le hk) x]; exact hθ_nat_eval ⟨k + 1, Nat.lt_succ_of_le hk⟩ _
  have hF_eq : ∀ k (hk : k ≤ q),
      evalFunSeq (dNat q d) F_nat k z_nat =
        castVec (dNat_eq d (Nat.lt_succ_of_le hk)).symm
          (evalCompositeUpTo d t (fun i j' ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc)
            (hcomp i j')) vars ⟨k + 1, by omega⟩ z) := by
    intro k; induction k with
    | zero =>
      intro _; ext r; simp only [evalFunSeq, F_nat, Nat.zero_lt_succ, ↓reduceDIte]
      rw [castVec_apply, castVec_apply]
      let g_ext := fun i j' ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j')
      let w₀ : Fin (d (0 : Fin (q + 1)).succ) :=
        Fin.cast (dNat_eq d (Nat.lt_succ_of_le (Nat.zero_le q))) r
      rw [show evalCompositeUpTo d t g_ext vars ⟨1, by omega⟩ z
            (Fin.cast (dNat_eq d (Nat.lt_succ_of_le (Nat.zero_le q))) r) =
            evalCompositeUpTo d t g_ext vars (0 : Fin (q + 1)).succ z w₀ from rfl,
        evalCompositeUpTo_succ]
      dsimp only [F, g_ext]
      have hz0 : evalCompositeUpTo d t g_ext vars (0 : Fin (q + 1)).castSucc z = z :=
        evalCompositeUpTo_zero d t g_ext vars z
      rw [hz0]; congr 1
    | succ k ih =>
      intro hk; ext r; simp only [evalFunSeq, F_nat, Nat.lt_succ_of_le hk, ↓reduceDIte]
      rw [castVec_apply, castVec_apply, ih (Nat.le_of_succ_le hk)]
      let g_ext := fun i j' ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j')
      let i' : Fin (q + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      let w : Fin (d i'.succ) := Fin.cast (dNat_eq d (Nat.lt_succ_of_le hk)) r
      rw [show evalCompositeUpTo d t g_ext vars ⟨k + 2, by omega⟩ z
            (Fin.cast (dNat_eq d (Nat.lt_succ_of_le hk)) r) =
            evalCompositeUpTo d t g_ext vars i'.succ z w from rfl,
        evalCompositeUpTo_succ]
      dsimp only [F, g_ext]; congr 1
  have heval_j : castVec (compositeApproxArch_last q d t β K δ)
        (eval θ_all (castVec (compositeApproxArch_zero q d t β K δ).symm z)) j =
      evalFunSeq (dNat q d) G_nat q z_nat (Fin.cast hd_last.symm j) := by
    rw [← hG_eq]
    have hz_cancel : castVec ((compPrefixArch_zero (layerDepthNat q t β K δ)
        (layerArchNat q d t β K δ) q).trans (layerArchNat_zero q d t β K δ 0)).symm z_nat =
        castVec (compositeApproxArch_zero q d t β K δ).symm z := by
      ext r; simp only [castVec_apply, z_nat]; rfl
    rw [castVec_apply, ← hev, hz_cancel, castVec_apply]; congr 1
  have hgz_j : g z j = evalFunSeq (dNat q d) F_nat q z_nat (Fin.cast hd_last.symm j) := by
    rw [hge z hz, evalCompositeExt_def, evalCompositeLayers_def, hF_eq q le_rfl, castVec_apply]
    congr 1
  have hdiff_j := norm_le_pi_norm
    (evalFunSeq (dNat q d) G_nat q z_nat - evalFunSeq (dNat q d) F_nat q z_nat)
    (Fin.cast hd_last.symm j)
  rw [Pi.sub_apply, Real.norm_eq_abs, ← heval_j, ← hgz_j] at hdiff_j
  have hrate : (1 + K) ^ q * compositeLayerTarget q β K δ ⟨q, Nat.lt_succ_self q⟩ ≤ δ := by
    rw [compositeLayerTarget, show (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q from rfl,
      tailSmoothProd_last, div_one, Real.rpow_one, compositeApproxEta, max_eq_left hK]
    exact (mul_div_cancel₀ _ (pow_pos (by linarith) q).ne').le
  exact hdiff_j.trans (hprop.2.2.trans hrate)

end ComplexityAndApprox

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness instantiating `compositeApproxComplexity_le` and
`exists_networkClass_approx_compositeHolderClass` on a two-layer composite Hölder function from
`exists_mem_compositeHolderClass_witness`, proving non-constancy of the approximating network. -/
theorem exists_compositeApprox_witness :
    ∃ (C δ : ℝ) (g_hat : _), 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      (compositeApproxDepth 1 ![1, 2] ![3 / 2, 3 / 2] 1 δ : ℝ) ≤ C * (Real.log δ⁻¹ + 1) ∧
      g_hat ∈ networkClass (compositeApproxDepth 1 ![1, 2] ![3 / 2, 3 / 2] 1 δ)
        (compositeApproxArch 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1 δ)
        (compositeApproxSparsityBound 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1 δ) 1 ∧
      ∃ z₁ z₂, g_hat z₁ ≠ g_hat z₂ := by
  obtain ⟨g, hg, x, hx, y, hy, hneq⟩ := exists_mem_compositeHolderClass_witness
  have hdiff : 0 < |g x 0 - g y 0| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hneq (by
    ext j; fin_cases j; exact heq))
  let δ : ℝ := min 1 (|g x 0 - g y 0| / 4)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hβ : ∀ i : Fin 2, (0 : ℝ) < ![3 / 2, 3 / 2] i := fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨C, hC, hcomp_bd⟩ := compositeApproxComplexity_le 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1
    hβ zero_le_one
  obtain ⟨g_hat, hg_hat, happ⟩ := exists_networkClass_approx_compositeHolderClass hβ zero_le_one
    hδ0 hδ1 hg
  let z₁ := castVec (compositeApproxArch_zero 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1 δ).symm x
  let z₂ := castVec (compositeApproxArch_zero 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1 δ).symm y
  refine ⟨C, δ, g_hat, hC, hδ0, hδ1, (hcomp_bd δ hδ0 hδ1).1, hg_hat, z₁, z₂, fun heq ↦ ?_⟩
  let j₀ : Fin (![2, 2, 1] (Fin.last (1 + 1))) := ⟨0, by decide⟩
  have hgx0 : g x j₀ = g x 0 := congrArg (g x) (Fin.ext rfl)
  have hgy0 : g y j₀ = g y 0 := congrArg (g y) (Fin.ext rfl)
  let y₁ := castVec (compositeApproxArch_last 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1 δ)
    (g_hat z₁) j₀
  let y₂ := castVec (compositeApproxArch_last 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 1 δ)
    (g_hat z₂) j₀
  have hax : |g x 0 - y₁| ≤ δ := by rw [abs_sub_comm, ← hgx0]; exact happ x hx j₀
  have hay : |y₂ - g y 0| ≤ δ := by rw [← hgy0]; exact happ y hy j₀
  have h0_eq : y₁ = y₂ := by dsimp only [y₁, y₂]; rw [heq]
  have hsum := abs_add_le (g x 0 - y₁) (y₂ - g y 0)
  rw [show (g x 0 - y₁) + (y₂ - g y 0) = g x 0 - g y 0 by rw [h0_eq]; ring] at hsum
  have h2δ : 2 * δ ≤ |g x 0 - g y 0| / 2 := by
    linarith [min_le_right (1 : ℝ) (|g x 0 - g y 0| / 4)]
  linarith

end Witness

end ReluNetwork
