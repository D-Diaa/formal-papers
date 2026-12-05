module

public import PaperLib.Analysis.Approximation.ReluNetwork.PartitionOfUnity

/-!
# Taylor Monomial Branches and Uniform-Depth Building Blocks for ReLU Networks

Provides the multivariate grid-based Taylor monomial framework and uniform-depth `1`-weight-bounded
ReLU branch networks underlying multivariate Hölder approximation:

1. **Interior grid base points and multilinear Taylor expansion**: `taylorGridPoint` in
   `openBox d 0 1` within `M⁻¹` of points supported by `a ∈ activePouSet d M z`, and
   monomial expansion of `iteratedFDeriv ℝ k f c (fun _ ↦ z - c)` over `TaylorTermIdx d s`.
2. **Depth-cast transport and width/evaluation combinator helpers**: `transportParams`,
   `compArch_le_of_le`, `padArch_le_of_le`, and coordinate-applied evaluation lemmas.
3. **Uniform-depth affine, clipping, and Taylor-branch networks**: `affine1DParamsUnif`,
   `clipIccParamsUnif`, and `taylorBranchParams d s M m a idx`.

All theorems are proved under standard Lean axioms.
-/

public section
noncomputable section
open Filter Topology
namespace ReluNetwork

/-! ### 1. Interior Grid Base Points and Multilinear Taylor Expansion -/
section GridAndTaylor

/-- Interior grid base point in `(0, 1)^d` associated with `a : Fin d → Fin (M + 1)`. -/
def taylorGridPoint (d M : ℕ) (a : Fin d → Fin (M + 1)) : Fin d → ℝ := fun j ↦
  if (a j).val = 0 then 1 / (2 * (M : ℝ))
  else if (a j).val = M then 1 - 1 / (2 * (M : ℝ)) else (a j : ℝ) / (M : ℝ)

/-- Definitional expansion of `ReluNetwork.taylorGridPoint`. -/
theorem taylorGridPoint_def (d M : ℕ) (a : Fin d → Fin (M + 1)) :
    taylorGridPoint d M a = fun j ↦ if (a j).val = 0 then 1 / (2 * (M : ℝ))
      else if (a j).val = M then 1 - 1 / (2 * (M : ℝ)) else (a j : ℝ) / (M : ℝ) := by rfl

/-- Coordinatewise formula for `ReluNetwork.taylorGridPoint`. -/
theorem taylorGridPoint_apply (d M : ℕ) (a : Fin d → Fin (M + 1)) (j : Fin d) :
    taylorGridPoint d M a j = if (a j).val = 0 then 1 / (2 * (M : ℝ))
      else if (a j).val = M then 1 - 1 / (2 * (M : ℝ)) else (a j : ℝ) / (M : ℝ) := by rfl

/-- For `M ≥ 1`, every `taylorGridPoint d M a` lies in `openBox d 0 1`. -/
theorem taylorGridPoint_mem_openBox {d M : ℕ} (hM : 1 ≤ M) (a : Fin d → Fin (M + 1)) :
    taylorGridPoint d M a ∈ openBox d 0 1 := by
  refine mem_openBox.mpr fun j ↦ ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hhalf : 1 / (2 * (M : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [taylorGridPoint_apply]; split_ifs with h0 _
  · exact ⟨by positivity, hhalf⟩
  · exact ⟨sub_pos.mpr hhalf, sub_lt_self _ (by positivity)⟩
  · have hlt : (a j).val < M := by have := (a j).isLt; omega
    have hpos : (1 : ℝ) ≤ (a j : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun hz ↦ h0 (by simpa using hz)
    exact ⟨div_pos (by linarith) hMpos, (div_lt_one hMpos).mpr (by exact_mod_cast hlt)⟩

/-- Whenever `z ∈ unitCubeSet d` and `a ∈ activePouSet d M z`,
`‖z - taylorGridPoint d M a‖ ≤ M⁻¹`. -/
theorem norm_sub_taylorGridPoint_le {d M : ℕ} (hM : 1 ≤ M) {z : Fin d → ℝ}
    (hz : z ∈ unitCubeSet d) {a : Fin d → Fin (M + 1)} (ha : a ∈ activePouSet d M z) :
    ‖z - taylorGridPoint d M a‖ ≤ (M : ℝ)⁻¹ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hMpos.le)).mpr fun j ↦ ?_
  have hzj := mem_unitCubeSet.mp hz j; have haj := mem_activePouSet.mp ha j
  rw [Real.norm_eq_abs, Pi.sub_apply, taylorGridPoint_apply]
  have habs : |z j - (a j : ℝ) / (M : ℝ)| < (M : ℝ)⁻¹ := by
    have h1 : (M : ℝ) * |z j - (a j : ℝ) / (M : ℝ)| < 1 := by
      rw [← abs_of_pos hMpos, ← abs_mul]
      simpa [mul_sub, mul_div_cancel₀ (a j : ℝ) hMpos.ne'] using haj
    rwa [← lt_div_iff₀' hMpos, one_div] at h1
  have hhp : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
  have hhl : 1 / (2 * (M : ℝ)) ≤ (M : ℝ)⁻¹ := by
    rw [one_div, inv_le_inv₀ (by positivity) hMpos]; linarith
  split_ifs with h0 hMeq
  · rw [show (a j : ℝ) = 0 from by exact_mod_cast h0, zero_div, sub_zero,
      abs_of_nonneg hzj.1] at habs
    rw [abs_le]; constructor <;> linarith [hzj.1, hhp, hhl, habs]
  · rw [show (a j : ℝ) = (M : ℝ) from by exact_mod_cast hMeq, div_self hMpos.ne'] at habs
    rw [abs_le]; constructor <;> linarith [(abs_lt.mp habs).1, hzj.2, hhp, hhl]
  · exact habs.le

/-- Index type `(k, ι, mask)` for monomials of total degree `k ≤ s` in `d` variables. -/
abbrev TaylorTermIdx (d s : ℕ) : Type :=
  Σ k : Fin (s + 1), (Fin k.val → Fin d) × (Fin k.val → Bool)

/-- Cardinality bound `Fintype.card (TaylorTermIdx d s) ≤ (s + 1) * (2 * d + 1) ^ s`. -/
theorem card_taylorTermIdx_le (d s : ℕ) :
    Fintype.card (TaylorTermIdx d s) ≤ (s + 1) * (2 * d + 1) ^ s := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ ↦ (2 * d + 1) ^ s) fun k _ ↦ ?_).trans_eq (by simp)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool, ← mul_pow, mul_comm d 2]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) k.val).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.mp k.isLt))

/-- Scalar coefficient of the `(ι, mask)` monomial in `(k!)⁻¹ * T (fun _ ↦ z - c)`. -/
def taylorMonomialCoeff {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ)
    (c : Fin d → ℝ) (ι : Fin k → Fin d) (mask : Fin k → Bool) : ℝ :=
  (k.factorial : ℝ)⁻¹ * T (fun r ↦ Pi.single (ι r) (1 : ℝ)) *
    ((-1 : ℝ) ^ (Finset.univ.filter fun r ↦ !mask r).card *
      ∏ r : Fin k, if mask r then 1 else c (ι r))

/-- Definitional expansion of `ReluNetwork.taylorMonomialCoeff`. -/
theorem taylorMonomialCoeff_def {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ)
    (c : Fin d → ℝ) (ι : Fin k → Fin d) (mask : Fin k → Bool) :
    taylorMonomialCoeff T c ι mask = (k.factorial : ℝ)⁻¹ * T (fun r ↦ Pi.single (ι r) (1 : ℝ)) *
      ((-1 : ℝ) ^ (Finset.univ.filter fun r ↦ !mask r).card *
        ∏ r : Fin k, if mask r then 1 else c (ι r)) := by rfl

/-- Monomial product `∏ r, (if mask r then z (ι r) else 1)` in `z : Fin d → ℝ`. -/
def taylorMonomialProd {d k : ℕ} (ι : Fin k → Fin d) (mask : Fin k → Bool)
    (z : Fin d → ℝ) : ℝ := ∏ r : Fin k, if mask r then z (ι r) else 1

/-- Definitional expansion of `ReluNetwork.taylorMonomialProd`. -/
theorem taylorMonomialProd_def {d k : ℕ} (ι : Fin k → Fin d) (mask : Fin k → Bool)
    (z : Fin d → ℝ) :
    taylorMonomialProd ι mask z = ∏ r : Fin k, if mask r then z (ι r) else 1 := by rfl

private lemma prod_sub_eq_sum_mask {d k : ℕ} (ι : Fin k → Fin d) (c z : Fin d → ℝ) :
    ∏ r : Fin k, (z (ι r) - c (ι r)) = ∑ mask : Fin k → Bool,
      ((-1 : ℝ) ^ (Finset.univ.filter fun r ↦ !mask r).card *
        ∏ r : Fin k, if mask r then 1 else c (ι r)) * taylorMonomialProd ι mask z := by
  have h1 : ∀ r : Fin k, z (ι r) - c (ι r) = ∑ b : Bool, if b then z (ι r) else -c (ι r) :=
    fun r ↦ by simp; ring
  simp_rw [h1, Fintype.prod_sum]; refine Finset.sum_congr rfl fun mask _ ↦ ?_
  have hfac : ∀ r : Fin k, (if mask r then z (ι r) else -c (ι r)) =
      (if mask r then (1 : ℝ) else -1) * (if mask r then (1 : ℝ) else c (ι r)) *
        (if mask r then z (ι r) else 1) := fun r ↦ by cases mask r <;> simp
  simp_rw [hfac, Finset.prod_mul_distrib, taylorMonomialProd_def]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; simp [Bool.not_eq_true]

/-- Multilinear monomial expansion of `(k!)⁻¹ * T (fun _ ↦ z - c)`. -/
theorem continuousMultilinear_eval_sub {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ) (c z : Fin d → ℝ) :
    (k.factorial : ℝ)⁻¹ * T (fun _ ↦ z - c) = ∑ ι : Fin k → Fin d, ∑ mask : Fin k → Bool,
      taylorMonomialCoeff T c ι mask * taylorMonomialProd ι mask z := by
  have hpi : z - c = ∑ j : Fin d, (z j - c j) • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [show (fun _ : Fin k ↦ z - c) = fun _ ↦ ∑ j : Fin d, (z j - c j) • Pi.single j (1 : ℝ)
      from funext fun _ ↦ hpi, T.map_sum]
  simp_rw [T.map_smul_univ, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [prod_sub_eq_sum_mask ι c z, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun mask _ ↦ by rw [taylorMonomialCoeff_def]; ring

/-- Coefficient bound `|taylorMonomialCoeff T c ι mask| ≤ K` for `‖T‖ ≤ K`, `c ∈ [0, 1]^d`. -/
theorem abs_taylorMonomialCoeff_le {d k : ℕ}
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ} {K : ℝ} (hT : ‖T‖ ≤ K)
    {c : Fin d → ℝ} (hc : c ∈ closedBox d 0 1) (ι : Fin k → Fin d) (mask : Fin k → Bool) :
    |taylorMonomialCoeff T c ι mask| ≤ K := by
  have hK0 : 0 ≤ K := (norm_nonneg T).trans hT
  have hsingle : ∀ r : Fin k, ‖(Pi.single (ι r) (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := fun r ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      rw [Pi.single_apply]; split_ifs <;> norm_num
  have hTval : |T (fun r ↦ (Pi.single (ι r) (1 : ℝ) : Fin d → ℝ))| ≤ K :=
    (Real.norm_eq_abs _).symm ▸ (T.le_opNorm _).trans (by
      simpa using mul_le_mul hT (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun r _ ↦ hsingle r) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hK0)
  have hfac : |(k.factorial : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
  have hprod : |∏ r : Fin k, if mask r then (1 : ℝ) else c (ι r)| ≤ 1 := by
    rw [Finset.abs_prod]; refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
    cases mask r
    · have hcr := mem_closedBox.mp hc (ι r); simp [abs_of_nonneg hcr.1, hcr.2]
    · simp
  rw [taylorMonomialCoeff_def, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  exact (mul_le_mul (mul_le_mul hfac hTval (abs_nonneg _) zero_le_one) hprod (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- Taylor monomial coefficient for `f` at `c` indexed by `idx : TaylorTermIdx d s`. -/
def taylorTermCoeff {d s : ℕ} (f : (Fin d → ℝ) → ℝ) (c : Fin d → ℝ)
    (idx : TaylorTermIdx d s) : ℝ :=
  taylorMonomialCoeff (iteratedFDeriv ℝ idx.1.val f c) c idx.2.1 idx.2.2

/-- Definitional expansion of `ReluNetwork.taylorTermCoeff`. -/
theorem taylorTermCoeff_def {d s : ℕ} (f : (Fin d → ℝ) → ℝ) (c : Fin d → ℝ)
    (idx : TaylorTermIdx d s) : taylorTermCoeff f c idx =
      taylorMonomialCoeff (iteratedFDeriv ℝ idx.1.val f c) c idx.2.1 idx.2.2 := by rfl

/-- Monomial expansion of the degree-`s` Taylor polynomial of `f` at `c` evaluated at `z`. -/
theorem sum_taylorTermCoeff_mul_prod {d s : ℕ} (f : (Fin d → ℝ) → ℝ) (c z : Fin d → ℝ) :
    ∑ k ∈ Finset.range (s + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ z - c) =
      ∑ idx : TaylorTermIdx d s,
        taylorTermCoeff f c idx * taylorMonomialProd idx.2.1 idx.2.2 z := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (k.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ k f c (fun _ ↦ z - c)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [continuousMultilinear_eval_sub (iteratedFDeriv ℝ k.val f c) c z, Fintype.sum_prod_type]; rfl

/-- For `f ∈ IsHolderBall d β K (openBox d 0 1)` and `c ∈ openBox d 0 1`, every Taylor monomial
coefficient satisfies `|taylorTermCoeff f c idx| ≤ K`. -/
theorem abs_taylorTermCoeff_le_of_isHolderBall {d : ℕ} {β K : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsHolderBall d β K (openBox d 0 1) f) {c : Fin d → ℝ} (hc : c ∈ openBox d 0 1)
    (idx : TaylorTermIdx d (holderOrder β)) : |taylorTermCoeff f c idx| ≤ K := by
  have hle : idx.1.val ≤ holderOrder β := Nat.lt_succ_iff.mp idx.1.isLt
  have hf' := (isHolderBall_iff d β K (openBox d 0 1) f).mp hf
  have hcd := hf'.2.1.contDiffAt ((isOpen_openBox d 0 1).mem_nhds hc)
  have heq := (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_openBox d 0 1)
    (hcd.of_le (by exact_mod_cast hle)) hc).symm
  rw [taylorTermCoeff_def]
  exact abs_taylorMonomialCoeff_le (by rw [heq]; exact hf'.2.2.1 idx.1.val hle c hc)
    (openBox_subset_closedBox d 0 1 hc) idx.2.1 idx.2.2

end GridAndTaylor

/-! ### 2. Depth-Cast Transport and Combinator Helpers -/
section CombinatorTransport

/-- Output scaling preserves the total sparsity upper bound. -/
theorem totalSparsity_scaleOutputParams_le {L : ℕ} {p : Fin (L + 2) → ℕ} (c : ℝ)
    (θ : Params L p) : totalSparsity (scaleOutputParams c θ) ≤ totalSparsity θ := by
  rw [totalSparsity_def, totalSparsity_def]; have := hiddenSparsity_scaleOutputParams_le c θ
  have : matrixSparsity ((scaleOutputParams c θ).weights 0) ≤ matrixSparsity (θ.weights 0) := by
    rw [scaleOutputParams_weights]; split_ifs <;> [exact matrixSparsity_smul_le c _; exact le_rfl]
  omega

/-- Uniform layer-width bound for `compArch p₁ p₂` given bounds on `p₁`, `p₂`, and `2 * p₂ 0`. -/
theorem compArch_le_of_le {L₁ L₂ B : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (h1 : ∀ j, p₁ j ≤ B) (hmid : p₂ 0 + p₂ 0 ≤ B) (h2 : ∀ j, p₂ j ≤ B)
    (j : Fin (L₁ + 1 + L₂ + 2)) : compArch p₁ p₂ j ≤ B := by
  obtain ⟨v, hv⟩ := j; rcases lt_trichotomy v (L₁ + 1) with _ | heq | _
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨v, by omega⟩ from rfl, compArch_lt _ _ (by omega)]; exact h1 _
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨L₁ + 1, by omega⟩ from Fin.ext heq, compArch_mid]; exact hmid
  · rw [show (⟨v, hv⟩ : Fin _) = ⟨L₁ + 1 + (v - (L₁ + 1)), by omega⟩ from
      Fin.ext (by simp; omega), compArch_right _ _ (by omega) (by omega)]; exact h2 _

/-- Input width of `compArch p₁ p₂` equals `p₁ 0`. -/
theorem compArch_zero {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 2) → ℕ) (p₂ : Fin (L₂ + 2) → ℕ) :
    compArch p₁ p₂ 0 = p₁ 0 := rfl

private lemma addLayerArch_zero {L : ℕ} (p : Fin (L + 2) → ℕ) : addLayerArch p 0 = p 0 := rfl

/-- Input width of `castDepthArch hL p` equals `p 0`. -/
theorem castDepthArch_zero {L₁ L₂ : ℕ} (hL : L₁ = L₂) (p : Fin (L₁ + 2) → ℕ) :
    castDepthArch hL p 0 = p 0 := by subst hL; rfl

/-- Output width of `castDepthArch hL p` equals `p (Fin.last (L₁ + 1))`. -/
theorem castDepthArch_last {L₁ L₂ : ℕ} (hL : L₁ = L₂) (p : Fin (L₁ + 2) → ℕ) :
    castDepthArch hL p (Fin.last (L₂ + 1)) = p (Fin.last (L₁ + 1)) := by subst hL; rfl

/-- Index formula for `castDepthArch hL p j`. -/
theorem castDepthArch_eq_finCast {L₁ L₂ : ℕ} (hL : L₁ = L₂) (p : Fin (L₁ + 2) → ℕ)
    (j : Fin (L₂ + 2)) : castDepthArch hL p j = p ⟨j.val, by omega⟩ := by subst hL; rfl

/-- Layer-width upper bound transfers along `castDepthArch`. -/
theorem le_of_castDepthArch {L₁ L₂ B : ℕ} (hL : L₁ = L₂) {p : Fin (L₁ + 2) → ℕ}
    (hp : ∀ j, p j ≤ B) (j : Fin (L₂ + 2)) : castDepthArch hL p j ≤ B := by subst hL; exact hp j

/-- Transport network parameters across a provable depth equality `hL : L₁ = L₂` and pointwise
width agreement `∀ j, castDepthArch hL p j = q j`. -/
def transportParams : ∀ {L₁ L₂ : ℕ} (hL : L₁ = L₂) {p : Fin (L₁ + 2) → ℕ}
    {q : Fin (L₂ + 2) → ℕ}, Params L₁ p → (∀ j, castDepthArch hL p j = q j) → Params L₂ q
  | _, _, rfl, _, _, θ, hq =>
    castArch θ fun j ↦ (castDepthArch_eq_finCast rfl _ j).symm.trans (hq j)

/-- Exact evaluation identity for `transportParams`. -/
theorem eval_transportParams {L₁ L₂ : ℕ} (hL : L₁ = L₂) {p : Fin (L₁ + 2) → ℕ}
    {q : Fin (L₂ + 2) → ℕ} (θ : Params L₁ p) (hq : ∀ j, castDepthArch hL p j = q j)
    (h0 : q 0 = p 0) (hl : q (Fin.last (L₂ + 1)) = p (Fin.last (L₁ + 1)))
    (z : Fin (q 0) → ℝ) (i : Fin (q (Fin.last (L₂ + 1)))) :
    eval (transportParams hL θ hq) z i = eval θ (castVec h0 z) (Fin.cast hl i) := by
  subst hL; exact (congrFun (eval_castArch θ _ z) i).trans (by rw [castVec_apply])

/-- Weight boundedness transfers along `transportParams`. -/
theorem isWeightBounded_transportParams {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    {p : Fin (L₁ + 2) → ℕ} {q : Fin (L₂ + 2) → ℕ} {θ : Params L₁ p}
    (hq : ∀ j, castDepthArch hL p j = q j) {B : ℝ} (hθ : IsWeightBounded θ B) :
    IsWeightBounded (transportParams hL θ hq) B := by
  subst hL; exact (isWeightBounded_castArch θ _ B).mpr hθ

/-- Total sparsity is preserved by `transportParams`. -/
theorem totalSparsity_transportParams {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    {p : Fin (L₁ + 2) → ℕ} {q : Fin (L₂ + 2) → ℕ} (θ : Params L₁ p)
    (hq : ∀ j, castDepthArch hL p j = q j) :
    totalSparsity (transportParams hL θ hq) = totalSparsity θ := by
  subst hL; exact totalSparsity_castArch θ _

/-- Coordinate-applied evaluation identity for `widenParams`. -/
theorem eval_widen_apply {L : ℕ} {p q : Fin (L + 2) → ℕ} (θ : Params L p)
    (hle : ∀ j, p j ≤ q j) (h0 : p 0 = q 0) (hl : p (Fin.last (L + 1)) = q (Fin.last (L + 1)))
    (z : Fin (q 0) → ℝ) (i : Fin (q (Fin.last (L + 1)))) :
    eval (widenParams θ hle) z i = eval θ (castVec h0.symm z) (Fin.cast hl.symm i) := by
  rw [eval_widenParams θ hle h0 hl z, castVec_apply]

/-- Coordinate-applied evaluation identity for `padDepth`. -/
theorem eval_pad_apply {L : ℕ} (k : ℕ) {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (z : Fin (padArch p k 0) → ℝ) (i : Fin (padArch p k (Fin.last (L + k + 1)))) :
    eval (padDepth θ k) z i =
      eval θ (castVec (padArch_zero_idx p k) z) (Fin.cast (padArch_last p k) i) := by
  rw [eval_padDepth θ k z, castVec_apply]

/-- Coordinate-applied evaluation identity for `compParams`. -/
theorem eval_comp_apply {L₁ L₂ : ℕ} {p₁ : Fin (L₁ + 2) → ℕ} {p₂ : Fin (L₂ + 2) → ℕ}
    (θ₁ : Params L₁ p₁) (θ₂ : Params L₂ p₂) (h : p₁ (Fin.last (L₁ + 1)) = p₂ 0)
    (z : Fin (compArch p₁ p₂ 0) → ℝ) (i : Fin (compArch p₁ p₂ (Fin.last (L₁ + 1 + L₂ + 1)))) :
    eval (compParams θ₁ θ₂ h) z i = eval θ₂ (castVec h (eval θ₁
      (castVec (compArch_zero p₁ p₂) z))) (Fin.cast (compArch_last p₁ p₂) i) :=
  (congrFun (eval_compParams θ₁ θ₂ h (castVec (compArch_zero p₁ p₂) z)) i).trans
    (castVec_apply (compArch_last p₁ p₂).symm _ i)

private lemma eval_addLayer_apply {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (z : Fin (addLayerArch p 0) → ℝ) (i : Fin (addLayerArch p (Fin.last (L + 2)))) :
    eval (addLayerParams θ) z i =
      eval θ (castVec (addLayerArch_zero p) z) (Fin.cast (addLayerArch_last p) i) :=
  (congrFun (eval_addLayerParams θ (castVec (addLayerArch_zero p) z)) i).trans
    (castVec_apply (addLayerArch_last p).symm _ i)

/-- Coordinate-applied evaluation identity for `scaleByTwoPowParams`. -/
theorem eval_scaleByTwoPowParams_apply (r k : ℕ) (z : Fin (scaleByTwoPowArch r k 0) → ℝ)
    (i : Fin (scaleByTwoPowArch r k (Fin.last (k + 1)))) :
    eval (scaleByTwoPowParams r k) z i = (2 : ℝ) ^ k * z (Fin.cast
      ((scaleByTwoPowArch_last r k).trans (scaleByTwoPowArch_zero r k).symm) i) :=
  (congrFun (eval_scaleByTwoPowParams r k (castVec (scaleByTwoPowArch_zero r k) z)) i).trans
    (by rw [castVec_apply]; rfl)

/-- Dividing a scalar with `|x| ≤ 2^k` by `2^k` gives a weight bounded by `1`. -/
theorem abs_mul_inv_two_pow_le_one {x : ℝ} {k : ℕ} (hx : |x| ≤ (2 : ℝ) ^ k) :
    |x * ((2 : ℝ) ^ k)⁻¹| ≤ 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_mul, abs_inv, abs_of_pos h2]; exact (div_le_one h2).mpr hx

/-- Total sparsity of a scalar constant network `constParams d fun _ ↦ c` is at most `2`. -/
theorem totalSparsity_const1_le {d : ℕ} (c : ℝ) :
    totalSparsity (constParams d fun _ : Fin 1 ↦ c) ≤ 2 := by
  rw [totalSparsity_constParams]; exact Nat.succ_le_succ (vecSparsity_le _)

private lemma addLayerArch_le_of_le {L B : ℕ} {p : Fin (L + 2) → ℕ} (hB : 2 ≤ B)
    (h1 : ∀ j, j.val ≠ 0 → p j ≤ B) (hlast : p (Fin.last (L + 1)) = 1)
    (j : Fin (L + 3)) (hj : j.val ≠ 0) : addLayerArch p j ≤ B := by
  rcases j with ⟨jv, hjv⟩; let m := p (Fin.last (L + 1))
  change compArch p ![m, m] ⟨jv, hjv⟩ ≤ B
  rcases lt_trichotomy jv (L + 1) with _ | heq | _
  · exact (compArch_lt p ![m, m] (by omega)).trans_le (h1 ⟨jv, by omega⟩ hj)
  · rw [show (⟨jv, hjv⟩ : Fin _) = ⟨L + 1, by omega⟩ from Fin.ext heq, compArch_mid]
    change m + m ≤ B; dsimp [m]; omega
  · rw [show (⟨jv, hjv⟩ : Fin _) = ⟨L + 1 + 1, by omega⟩ from Fin.ext (by simp; omega)]
    refine (compArch_right p ![m, m] le_rfl (by omega)).trans_le ?_
    have : ![m, m] ⟨1, by omega⟩ = m := rfl; rw [this]; dsimp [m]; omega

/-- Uniform non-input layer-width bound for `padArch p k` when `p (Fin.last (L + 1)) = 1`. -/
theorem padArch_le_of_le {L B : ℕ} {p : Fin (L + 2) → ℕ} (hB : 2 ≤ B)
    (h1 : ∀ j, j.val ≠ 0 → p j ≤ B) (hlast : p (Fin.last (L + 1)) = 1) :
    ∀ k (j : Fin (L + k + 2)), j.val ≠ 0 → padArch p k j ≤ B
  | 0, j, hj => h1 j hj
  | k + 1, j, hj => addLayerArch_le_of_le hB
      (padArch_le_of_le hB h1 hlast k) ((padArch_last p k).trans hlast) j hj

end CombinatorTransport

/-! ### 3. Uniform-Depth Affine, Clipping, and Taylor-Branch Networks -/
section UniformBlocks

private def scalar131 (w₀ v w₁ : Fin 3 → ℝ) : Params 1 ![1, 3, 1] where
  weights := Fin.cases (motive := fun j : Fin 2 ↦
    Matrix (Fin (![1, 3, 1] j.succ)) (Fin (![1, 3, 1] j.castSucc)) ℝ)
    (Matrix.of fun i _ ↦ w₀ i) (Fin.cases (Matrix.of fun _ i ↦ w₁ i) fun j ↦ j.elim0)
  shifts := Fin.cases (motive := fun j : Fin 1 ↦ Fin (![1, 3, 1] j.succ.castSucc) → ℝ)
    v fun j ↦ j.elim0

private lemma eval_scalar131 (w₀ v w₁ : Fin 3 → ℝ) (z : Fin 1 → ℝ) :
    eval (scalar131 w₀ v w₁) z = fun _ ↦ ∑ i : Fin 3, w₁ i * Real.relu (w₀ i * z 0 - v i) := by
  let z' : Fin (![1, 3, 1] 0) → ℝ := z
  have h1 := eval_succ (scalar131 w₀ v w₁) z'; rw [eval_zero, initParams_weights] at h1
  rw [h1]; ext _
  change (Matrix.of fun _ i ↦ w₁ i).mulVec
    (reluVec v ((Matrix.of fun i _ ↦ w₀ i).mulVec z)) 0 = _
  simp [Matrix.mulVec_apply_eq_sum, reluVec_apply]

private lemma isWeightBounded_scalar131 {w₀ v w₁ : Fin 3 → ℝ}
    (h0 : ∀ i, |w₀ i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (h1 : ∀ i, |w₁ i| ≤ 1) :
    IsWeightBounded (scalar131 w₀ v w₁) 1 :=
  ⟨fun j i k ↦ by fin_cases j <;> [exact h0 i; exact h1 k],
    fun j i ↦ by obtain rfl : j = 0 := Fin.eq_zero j; exact hv i⟩

private lemma totalSparsity_scalar131_le (w₀ v w₁ : Fin 3 → ℝ) :
    totalSparsity (scalar131 w₀ v w₁) ≤ 9 := by
  rw [totalSparsity_def, hiddenSparsity_def, Fin.sum_univ_one]
  have h0 : matrixSparsity ((scalar131 w₀ v w₁).weights 0) ≤ 3 * 1 := matrixSparsity_le _
  have h1 : matrixSparsity ((scalar131 w₀ v w₁).weights (0 : Fin 1).succ) ≤ 1 * 3 :=
    matrixSparsity_le _
  have hv : vecSparsity ((scalar131 w₀ v w₁).shifts 0) ≤ 3 := vecSparsity_le _; omega

/-- Uniform-depth (`1 + 1 + k`) architecture shared by `affine1DParamsUnif` and
`clipIccParamsUnif`, with input/output width `1` and all layer widths at most `4`. -/
@[expose] def affine1DUnifArch (k : ℕ) : Fin (1 + 1 + k + 2) → ℕ :=
  compArch ![1, 3, 1] (scaleByTwoPowArch 1 k)

/-- Input width of `affine1DUnifArch k` equals `1`. -/
@[simp, grind =] theorem affine1DUnifArch_zero (k : ℕ) : affine1DUnifArch k 0 = 1 := rfl

/-- Output width of `affine1DUnifArch k` equals `1`. -/
@[simp, grind =] theorem affine1DUnifArch_last (k : ℕ) :
    affine1DUnifArch k (Fin.last (1 + 1 + k + 1)) = 1 :=
  (compArch_last _ _).trans (scaleByTwoPowArch_last 1 k)

/-- Every layer width of `affine1DUnifArch k` is at most `4`. -/
theorem affine1DUnifArch_le (k : ℕ) (j : Fin (1 + 1 + k + 2)) : affine1DUnifArch k j ≤ 4 :=
  compArch_le_of_le (fun t ↦ by fin_cases t <;> decide) (by simp) (scaleByTwoPowArch_le 1 k) j

private lemma eval_scaled131_eq (θ : Params 1 ![1, 3, 1]) (k : ℕ) (f : ℝ → ℝ)
    (hf : ∀ v : Fin 1 → ℝ, eval θ v = fun _ ↦ f (v 0) * ((2 : ℝ) ^ k)⁻¹)
    (z : Fin (affine1DUnifArch k 0) → ℝ)
    (i : Fin (affine1DUnifArch k (Fin.last (1 + 1 + k + 1)))) :
    eval (compParams θ (scaleByTwoPowParams 1 k) rfl) z i =
      f (z (Fin.cast (affine1DUnifArch_zero k).symm (0 : Fin 1))) := by
  have h1 := eval_comp_apply θ (scaleByTwoPowParams 1 k)
    (rfl : ![1, 3, 1] (Fin.last 2) = scaleByTwoPowArch 1 k 0) z i
  have h2 : eval (scaleByTwoPowParams 1 k)
      (castVec (rfl : ![1, 3, 1] (Fin.last 2) = scaleByTwoPowArch 1 k 0)
        (eval θ (castVec (compArch_zero _ _) z))) (Fin.cast (compArch_last _ _) i) =
      (2 : ℝ) ^ k * eval θ (castVec (compArch_zero _ _) z) ⟨0, by decide⟩ :=
    (eval_scaleByTwoPowParams_apply 1 k _ _).trans (congrArg ((2 : ℝ) ^ k * ·)
      ((castVec_apply _ _ _).trans (congrArg _ (Fin.ext (Nat.lt_one_iff.mp
        (lt_of_lt_of_eq i.isLt (affine1DUnifArch_last k)))))))
  have h3 : eval θ (castVec (compArch_zero ![1, 3, 1] (scaleByTwoPowArch 1 k)) z)
      ⟨0, by decide⟩ = f (z (Fin.cast (affine1DUnifArch_zero k).symm 0)) * ((2 : ℝ) ^ k)⁻¹ :=
    (congrFun (hf (castVec (compArch_zero _ _) z)) ⟨0, by decide⟩).trans
      (congrArg (fun x ↦ f x * ((2 : ℝ) ^ k)⁻¹) ((castVec_apply _ _ _).trans rfl))
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  exact ((h1.trans h2).trans (congrArg ((2 : ℝ) ^ k * ·) h3)).trans (by field_simp [hpow])

private lemma totalSparsity_scaled131_le (θ : Params 1 ![1, 3, 1]) (hθ : totalSparsity θ ≤ 9)
    (k : ℕ) : totalSparsity (compParams θ (scaleByTwoPowParams 1 k) rfl) ≤ 32 * (k + 1) := by
  have := totalSparsity_compParams_le θ (scaleByTwoPowParams 1 k) rfl
  have := totalSparsity_scaleByTwoPowParams_le 1 k; omega

/-- Uniform-depth (`1 + 1 + k`) ReLU network realizing `z ↦ fun _ ↦ c * z 0 + b`. -/
def affine1DParamsUnif (k : ℕ) (c b : ℝ) : Params (1 + 1 + k) (affine1DUnifArch k) :=
  let s := ((2 : ℝ) ^ k)⁻¹
  compParams (scalar131 ![1, -1, 0] ![0, 0, -1] ![c * s, -(c * s), b * s])
    (scaleByTwoPowParams 1 k) rfl

/-- Exact evaluation formula for `affine1DParamsUnif k c b`. -/
theorem eval_affine1DParamsUnif (k : ℕ) (c b : ℝ) (z : Fin (affine1DUnifArch k 0) → ℝ)
    (i : Fin (affine1DUnifArch k (Fin.last (1 + 1 + k + 1)))) :
    eval (affine1DParamsUnif k c b) z i =
      c * z (Fin.cast (affine1DUnifArch_zero k).symm 0) + b := by
  refine eval_scaled131_eq _ k (fun x ↦ c * x + b) (fun v ↦ ?_) z i
  rw [eval_scalar131]; ext _; rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul,
    zero_mul, sub_zero, zero_sub, neg_neg, Real.relu_of_nonneg zero_le_one, mul_one]
  linear_combination (c * ((2 : ℝ) ^ k)⁻¹) * Real.relu_sub_relu_neg (v 0)

/-- `affine1DParamsUnif k c b` is `1`-weight-bounded when `|c|, |b| ≤ 2^k`. -/
theorem isWeightBounded_affine1DParamsUnif {k : ℕ} {c b : ℝ} (hc : |c| ≤ (2 : ℝ) ^ k)
    (hb : |b| ≤ (2 : ℝ) ^ k) : IsWeightBounded (affine1DParamsUnif k c b) 1 :=
  isWeightBounded_compParams _ zero_le_one (isWeightBounded_scalar131
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    fun i ↦ by fin_cases i <;> [exact abs_mul_inv_two_pow_le_one hc;
      (change |-(c * ((2 : ℝ) ^ k)⁻¹)| ≤ 1; rw [abs_neg]; exact abs_mul_inv_two_pow_le_one hc);
      exact abs_mul_inv_two_pow_le_one hb]) (isWeightBounded_scaleByTwoPowParams 1 k)

/-- Total sparsity bound for `affine1DParamsUnif k c b`. -/
theorem totalSparsity_affine1DParamsUnif_le (k : ℕ) (c b : ℝ) :
    totalSparsity (affine1DParamsUnif k c b) ≤ 32 * (k + 1) :=
  totalSparsity_scaled131_le _ (totalSparsity_scalar131_le _ _ _) k

/-- Hidden sparsity bound for `affine1DParamsUnif k c b`. -/
theorem hiddenSparsity_affine1DParamsUnif_le (k : ℕ) (c b : ℝ) :
    hiddenSparsity (affine1DParamsUnif k c b) ≤ 32 * (k + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_affine1DParamsUnif_le k c b)

private lemma relu_inv_two_pow_mul (k : ℕ) (t : ℝ) :
    Real.relu (((2 : ℝ) ^ k)⁻¹ * t) = ((2 : ℝ) ^ k)⁻¹ * Real.relu t := by
  have h : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  rcases le_total 0 t with ht | ht
  · rw [Real.relu_of_nonneg (mul_nonneg h ht), Real.relu_of_nonneg ht]
  · rw [Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h ht), Real.relu_of_nonpos ht, mul_zero]

private lemma clip_relu_eq_max_min {a b x : ℝ} (hab : a ≤ b) :
    a + Real.relu (x - a) - Real.relu (x - b) = max a (min b x) := by
  rcases le_total x a with hxa | hax <;> rcases le_total x b with hxb | hbx
  · rw [Real.relu_of_nonpos (sub_nonpos.mpr hxa), Real.relu_of_nonpos (sub_nonpos.mpr hxb),
      min_eq_right hxb, max_eq_left hxa]; ring
  · have hxa' : x = a := le_antisymm hxa (hab.trans hbx)
    have hxb' : x = b := le_antisymm (hxa.trans hab) hbx
    subst hxa'; rw [← hxb', sub_self, Real.relu_zero, sub_zero, add_zero, min_self, max_self]
  · rw [Real.relu_of_nonneg (sub_nonneg.mpr hax), Real.relu_of_nonpos (sub_nonpos.mpr hxb),
      min_eq_right hxb, max_eq_right hax]; ring
  · rw [Real.relu_of_nonneg (sub_nonneg.mpr hax), Real.relu_of_nonneg (sub_nonneg.mpr hbx),
      min_eq_left hbx, max_eq_right hab]; ring

/-- Uniform-depth (`1 + 1 + k`) ReLU network clipping `z 0` to `[lo, hi]`. -/
def clipIccParamsUnif (k : ℕ) (lo hi : ℝ) : Params (1 + 1 + k) (affine1DUnifArch k) :=
  let s := ((2 : ℝ) ^ k)⁻¹
  compParams (scalar131 ![s, s, 0] ![lo * s, hi * s, -1] ![1, -1, lo * s])
    (scaleByTwoPowParams 1 k) rfl

/-- Exact clipping identity for `clipIccParamsUnif k lo hi` when `lo ≤ hi`. -/
theorem eval_clipIccParamsUnif {k : ℕ} {lo hi : ℝ} (h : lo ≤ hi)
    (z : Fin (affine1DUnifArch k 0) → ℝ)
    (i : Fin (affine1DUnifArch k (Fin.last (1 + 1 + k + 1)))) :
    eval (clipIccParamsUnif k lo hi) z i =
      max lo (min hi (z (Fin.cast (affine1DUnifArch_zero k).symm 0))) := by
  refine (eval_scaled131_eq _ k (fun x ↦ lo + Real.relu (x - lo) - Real.relu (x - hi))
    (fun v ↦ ?_) z i).trans (clip_relu_eq_max_min h)
  rw [eval_scalar131]; ext _; rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul,
    zero_mul, zero_sub, neg_neg, Real.relu_of_nonneg zero_le_one, mul_one]
  rw [show ((2 : ℝ) ^ k)⁻¹ * v 0 - lo * ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ k)⁻¹ * (v 0 - lo) by ring,
    show ((2 : ℝ) ^ k)⁻¹ * v 0 - hi * ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ k)⁻¹ * (v 0 - hi) by ring,
    relu_inv_two_pow_mul, relu_inv_two_pow_mul]; ring

/-- Whenever `lo ≤ hi`, `eval (clipIccParamsUnif k lo hi) z i ∈ Set.Icc lo hi`. -/
theorem eval_clipIccParamsUnif_mem_Icc {k : ℕ} {lo hi : ℝ} (h : lo ≤ hi)
    (z : Fin (affine1DUnifArch k 0) → ℝ)
    (i : Fin (affine1DUnifArch k (Fin.last (1 + 1 + k + 1)))) :
    eval (clipIccParamsUnif k lo hi) z i ∈ Set.Icc lo hi := by
  rw [eval_clipIccParamsUnif h]; exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Clipping via `clipIccParamsUnif k lo hi` is contractive relative to `w ∈ Set.Icc lo hi`. -/
theorem abs_eval_clipIccParamsUnif_sub_le {k : ℕ} {lo hi w : ℝ} (h : lo ≤ hi)
    (hw : w ∈ Set.Icc lo hi) (z : Fin (affine1DUnifArch k 0) → ℝ)
    (i : Fin (affine1DUnifArch k (Fin.last (1 + 1 + k + 1)))) :
    |eval (clipIccParamsUnif k lo hi) z i - w| ≤
      |z (Fin.cast (affine1DUnifArch_zero k).symm 0) - w| := by
  rw [eval_clipIccParamsUnif h]; obtain ⟨_, _⟩ := hw
  simp only [abs, min_def, max_def]; split_ifs <;> linarith

/-- `clipIccParamsUnif k lo hi` is `1`-weight-bounded when `|lo|, |hi| ≤ 2^k`. -/
theorem isWeightBounded_clipIccParamsUnif {k : ℕ} {lo hi : ℝ} (hlo : |lo| ≤ (2 : ℝ) ^ k)
    (hhi : |hi| ≤ (2 : ℝ) ^ k) : IsWeightBounded (clipIccParamsUnif k lo hi) 1 := by
  have h1 : |((2 : ℝ) ^ k)⁻¹| ≤ 1 := by
    simpa using abs_mul_inv_two_pow_le_one (x := (1 : ℝ)) (k := k)
      (by rw [abs_one]; exact_mod_cast Nat.one_le_two_pow)
  exact isWeightBounded_compParams _ zero_le_one (isWeightBounded_scalar131
    (fun i ↦ by fin_cases i <;> [exact h1; exact h1; norm_num])
    (fun i ↦ by fin_cases i <;>
      [exact abs_mul_inv_two_pow_le_one hlo; exact abs_mul_inv_two_pow_le_one hhi; norm_num])
    fun i ↦ by fin_cases i <;> [norm_num; norm_num; exact abs_mul_inv_two_pow_le_one hlo])
    (isWeightBounded_scaleByTwoPowParams 1 k)

/-- Total sparsity bound for `clipIccParamsUnif k lo hi`. -/
theorem totalSparsity_clipIccParamsUnif_le (k : ℕ) (lo hi : ℝ) :
    totalSparsity (clipIccParamsUnif k lo hi) ≤ 32 * (k + 1) :=
  totalSparsity_scaled131_le _ (totalSparsity_scalar131_le _ _ _) k

/-- Hidden sparsity bound for `clipIccParamsUnif k lo hi`. -/
theorem hiddenSparsity_clipIccParamsUnif_le (k : ℕ) (lo hi : ℝ) :
    hiddenSparsity (clipIccParamsUnif k lo hi) ≤ 32 * (k + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_clipIccParamsUnif_le k lo hi)

/-- Uniform width-`4` branch architecture for a single factor in `taylorBranchParams`. -/
@[expose] def unitBranchArch (d M : ℕ) : Fin (0 + 1 + hatGridDepth M + 2) → ℕ :=
  fun l ↦ if l.val = 0 then d else if l.val = 0 + 1 + hatGridDepth M + 1 then 1 else 4

/-- Input width of `unitBranchArch d M` equals `d`. -/
@[simp, grind =] theorem unitBranchArch_zero (d M : ℕ) : unitBranchArch d M 0 = d := rfl

/-- Output width of `unitBranchArch d M` equals `1`. -/
@[simp, grind =] theorem unitBranchArch_last (d M : ℕ) :
    unitBranchArch d M (Fin.last (0 + 1 + hatGridDepth M + 1)) = 1 := by simp [unitBranchArch]

/-- Every layer width of `unitBranchArch d M` is at most `max d 4`. -/
theorem unitBranchArch_le (d M : ℕ) (l : Fin (0 + 1 + hatGridDepth M + 2)) :
    unitBranchArch d M l ≤ max d 4 := by dsimp only [unitBranchArch]; split_ifs <;> omega

private lemma le_unitBranchArch {d M : ℕ} {q : Fin (0 + 1 + hatGridDepth M + 2) → ℕ}
    (hq0 : q 0 = d) (hql : q (Fin.last (0 + 1 + hatGridDepth M + 1)) = 1)
    (hq4 : ∀ l : Fin (0 + 1 + hatGridDepth M + 2), l.val ≠ 0 → q l ≤ 4) :
    ∀ l, q l ≤ unitBranchArch d M l := fun ⟨lv, hlv⟩ ↦ by
  rcases eq_or_ne lv 0 with rfl | hl0
  · exact le_of_eq hq0
  · rcases eq_or_ne lv (0 + 1 + hatGridDepth M + 1) with rfl | hll
    · exact le_of_eq (hql.trans (unitBranchArch_last d M).symm)
    · have := hq4 ⟨lv, hlv⟩ hl0
      have : unitBranchArch d M ⟨lv, hlv⟩ = 4 := by dsimp only [unitBranchArch]; simp [hl0, hll]
      omega

private lemma coordHatBridge (d M : ℕ) : ![d, 1] (Fin.last (0 + 1)) = hatGridArch M 0 :=
  (hatGridArch_zero M).symm

private lemma coordHatBranch_le (d M : ℕ) :
    ∀ l, compArch ![d, 1] (hatGridArch M) l ≤ unitBranchArch d M l :=
  le_unitBranchArch rfl ((compArch_last _ _).trans (hatGridArch_last M)) fun ⟨lv, hlv⟩ hl0 ↦ by
    rcases lt_trichotomy lv 1 with _ | heq | _
    · simp only at hl0; omega
    · rw [show (⟨lv, hlv⟩ : Fin _) = ⟨1, by omega⟩ from Fin.ext heq, compArch_mid,
        hatGridArch_zero]; decide
    · rw [show (⟨lv, hlv⟩ : Fin _) = ⟨0 + 1 + (lv - 1), by omega⟩ from Fin.ext (by simp; omega),
        compArch_right _ _ (by omega) (by omega)]; exact hatGridArch_le M _

private def coordHatBranch (d M : ℕ) (j : Fin d) (b : Fin (M + 1)) :
    Params (0 + 1 + hatGridDepth M) (unitBranchArch d M) :=
  widenParams (compParams (coordParams fun _ : Fin 1 ↦ j) (hatGridParams M b)
    (coordHatBridge d M)) (coordHatBranch_le d M)

private lemma vec2_zero (d : ℕ) : d = ![d, 1] 0 := rfl

private lemma eval_coord1 {d : ℕ} (j : Fin d) (z : Fin (![d, 1] 0) → ℝ)
    (i : Fin (![d, 1] (Fin.last (0 + 1)))) :
    eval (coordParams fun _ : Fin 1 ↦ j) z i = z (Fin.cast (vec2_zero d) j) :=
  (eval_coordParams (fun _ : Fin 1 ↦ j) z i).trans rfl

private lemma eval_coordHatBranch (d M : ℕ) (j : Fin d) (b : Fin (M + 1))
    (z : Fin (unitBranchArch d M 0) → ℝ) :
    eval (coordHatBranch d M j b) z (Fin.cast (unitBranchArch_last d M).symm 0) =
      hatFun ((M : ℝ) * z (Fin.cast (unitBranchArch_zero d M).symm j) - (b : ℝ)) := by
  have h0 : compArch ![d, 1] (hatGridArch M) 0 = unitBranchArch d M 0 := rfl
  have hl : compArch ![d, 1] (hatGridArch M) (Fin.last (0 + 1 + hatGridDepth M + 1)) =
      unitBranchArch d M (Fin.last (0 + 1 + hatGridDepth M + 1)) :=
    ((compArch_last _ _).trans (hatGridArch_last M)).trans (unitBranchArch_last d M).symm
  rw [coordHatBranch, eval_widen_apply _ _ h0 hl, eval_comp_apply, eval_hatGridParams,
    castVec_apply, eval_coord1, castVec_apply, castVec_apply]; rfl

private lemma coordIdBranch_le (d M : ℕ) :
    ∀ l, padArch (addLayerArch ![d, 1]) (hatGridDepth M) l ≤ unitBranchArch d M l :=
  le_unitBranchArch (padArch_zero_idx _ _) ((padArch_last _ _).trans (addLayerArch_last _))
    (padArch_le_of_le (B := 4) (by decide)
      (addLayerArch_le_of_le (by decide) (fun t ht ↦ by fin_cases t <;> simp_all) rfl)
      (addLayerArch_last ![d, 1]) (hatGridDepth M))

private def coordIdBranch (d M : ℕ) (j : Fin d) :
    Params (0 + 1 + hatGridDepth M) (unitBranchArch d M) :=
  widenParams (padDepth (addLayerParams (coordParams fun _ : Fin 1 ↦ j)) (hatGridDepth M))
    (coordIdBranch_le d M)

private lemma eval_coordIdBranch (d M : ℕ) (j : Fin d) (z : Fin (unitBranchArch d M 0) → ℝ) :
    eval (coordIdBranch d M j) z (Fin.cast (unitBranchArch_last d M).symm 0) =
      z (Fin.cast (unitBranchArch_zero d M).symm j) := by
  have h0 : padArch (addLayerArch ![d, 1]) (hatGridDepth M) 0 = unitBranchArch d M 0 :=
    padArch_zero_idx _ _
  have hl : padArch (addLayerArch ![d, 1]) (hatGridDepth M)
      (Fin.last (0 + 1 + hatGridDepth M + 1)) =
      unitBranchArch d M (Fin.last (0 + 1 + hatGridDepth M + 1)) :=
    ((padArch_last _ _).trans (addLayerArch_last _)).trans (unitBranchArch_last d M).symm
  rw [coordIdBranch, eval_widen_apply _ _ h0 hl, eval_pad_apply, eval_addLayer_apply, eval_coord1,
    castVec_apply, castVec_apply, castVec_apply]; rfl

private lemma constOneBranch_le (d M : ℕ) :
    ∀ l, padArch ![d, 1, 1] (hatGridDepth M) l ≤ unitBranchArch d M l :=
  le_unitBranchArch (padArch_zero_idx _ _) (padArch_last _ _)
    (padArch_le_of_le (B := 4) (by decide) (fun t ht ↦ by fin_cases t <;> simp_all) rfl
      (hatGridDepth M))

private def constOneBranch (d M : ℕ) : Params (0 + 1 + hatGridDepth M) (unitBranchArch d M) :=
  widenParams (padDepth (constParams d fun _ : Fin 1 ↦ (1 : ℝ)) (hatGridDepth M))
    (constOneBranch_le d M)

private lemma eval_constOneBranch (d M : ℕ) (z : Fin (unitBranchArch d M 0) → ℝ) :
    eval (constOneBranch d M) z (Fin.cast (unitBranchArch_last d M).symm 0) = 1 := by
  have h0 : padArch ![d, 1, 1] (hatGridDepth M) 0 = unitBranchArch d M 0 := padArch_zero_idx _ _
  have hl : padArch ![d, 1, 1] (hatGridDepth M) (Fin.last (1 + hatGridDepth M + 1)) =
      unitBranchArch d M (Fin.last (0 + 1 + hatGridDepth M + 1)) :=
    (padArch_last _ _).trans (unitBranchArch_last d M).symm
  rw [constOneBranch, eval_widen_apply _ _ h0 hl, eval_pad_apply]
  exact congrFun (eval_constParams d (fun _ : Fin 1 ↦ (1 : ℝ)) _) _

private def taylorFactorFn (d s M : ℕ) (a : Fin d → Fin (M + 1)) (idx : TaylorTermIdx d s) :
    Fin (d + s) → Params (0 + 1 + hatGridDepth M) (unitBranchArch d M) :=
  Fin.addCases (fun j : Fin d ↦ coordHatBranch d M j (a j))
    (fun r : Fin s ↦ if hr : r.val < idx.1.val then
      if idx.2.2 ⟨r.val, hr⟩ then coordIdBranch d M (idx.2.1 ⟨r.val, hr⟩)
      else constOneBranch d M else constOneBranch d M)

private def taylorFactorBank (d s M : ℕ) (a : Fin d → Fin (M + 1)) (idx : TaylorTermIdx d s) :
    Params (0 + 1 + hatGridDepth M)
      (parallelFinArch d (fun _ : Fin (d + s) ↦ unitBranchArch d M)) :=
  parallelFinParams (taylorFactorFn d s M a idx) (fun _ ↦ unitBranchArch_zero d M)

private lemma taylorFactorBank_last (d s M m : ℕ) :
    parallelFinArch d (fun _ : Fin (d + s) ↦ unitBranchArch d M)
      (Fin.last (0 + 1 + hatGridDepth M + 1)) = prodUnitArch (d + s) m 0 := by
  rw [show (Fin.last (0 + 1 + hatGridDepth M + 1) : Fin (0 + 1 + hatGridDepth M + 2)) =
    (Fin.last (0 + 1 + hatGridDepth M)).succ from rfl, parallelFinArch_succ]
  simp_rw [show (Fin.last (0 + 1 + hatGridDepth M)).succ =
    (Fin.last (0 + 1 + hatGridDepth M + 1) : Fin (0 + 1 + hatGridDepth M + 2)) from rfl,
    unitBranchArch_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, prodUnitArch_zero]

/-- Uniform branch depth `taylorBranchDepth d s M m`. -/
@[expose] def taylorBranchDepth (d s M m : ℕ) : ℕ :=
  (0 + 1 + hatGridDepth M) + 1 + prodUnitDepth (d + s) m

/-- Definitional unfolding of `ReluNetwork.taylorBranchDepth`. -/
theorem taylorBranchDepth_def (d s M m : ℕ) :
    taylorBranchDepth d s M m = (0 + 1 + hatGridDepth M) + 1 + prodUnitDepth (d + s) m := rfl

/-- Closed-form formula for `ReluNetwork.taylorBranchDepth`. -/
theorem taylorBranchDepth_eq (d s M m : ℕ) :
    taylorBranchDepth d s M m = Nat.clog 2 (max M 1) + Nat.clog 2 (d + s) * (m + 7) + 7 := by
  have := hatGridDepth_eq M; have := prodUnitDepth_eq (d + s) m; rw [taylorBranchDepth_def]; omega

/-- Polynomial upper bound for `ReluNetwork.taylorBranchDepth`. -/
theorem taylorBranchDepth_le (d s M m : ℕ) :
    taylorBranchDepth d s M m ≤ Nat.clog 2 (max M 1) + (d + s + 1) * (m + 7) + 7 := by
  have := hatGridDepth_eq M; have := prodUnitDepth_le (d + s) m; rw [taylorBranchDepth_def]; omega

/-- Uniform-in-`(a, idx)` branch architecture for `taylorBranchParams d s M m a idx`. -/
@[expose] def taylorBranchArch (d s M m : ℕ) : Fin (taylorBranchDepth d s M m + 2) → ℕ :=
  compArch (parallelFinArch d (fun _ : Fin (d + s) ↦ unitBranchArch d M)) (prodUnitArch (d + s) m)

/-- Input width of `taylorBranchArch d s M m` equals `d`. -/
@[simp, grind =] theorem taylorBranchArch_zero (d s M m : ℕ) : taylorBranchArch d s M m 0 = d :=
  (compArch_lt _ _ (Nat.zero_le _)).trans (parallelFinArch_zero _)

/-- Output width of `taylorBranchArch d s M m` equals `1`. -/
@[simp, grind =] theorem taylorBranchArch_last (d s M m : ℕ) :
    taylorBranchArch d s M m (Fin.last (taylorBranchDepth d s M m + 1)) = 1 :=
  (compArch_last _ _).trans (prodUnitArch_last (d + s) m)

/-- Every layer width of `taylorBranchArch d s M m` is bounded uniformly by `52 * (d + s + 1)`. -/
theorem taylorBranchArch_le (d s M m : ℕ) (j : Fin (taylorBranchDepth d s M m + 2)) :
    taylorBranchArch d s M m j ≤ 52 * (d + s + 1) := by
  have hbank (k : Fin (0 + 1 + hatGridDepth M + 2)) :
      parallelFinArch d (fun _ : Fin (d + s) ↦ unitBranchArch d M) k ≤ 52 * (d + s + 1) := by
    cases k using Fin.cases with
    | zero => rw [parallelFinArch_zero]; omega
    | succ r =>
      rw [parallelFinArch_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hu4 : unitBranchArch d M r.succ ≤ 4 := by
        dsimp only [unitBranchArch]; split_ifs with h0
        · exact absurd h0 (by simp)
        · decide
        · decide
      exact (Nat.mul_le_mul_left (d + s) hu4).trans (by omega)
  exact compArch_le_of_le hbank (by rw [prodUnitArch_zero]; omega)
    (fun k ↦ (prodUnitArch_le (d + s) m k).trans
      (Nat.mul_le_mul_left 52 (max_le (by omega) (by omega)))) j

/-- Uniform-architecture, `1`-weight-bounded branch network approximating
`pouExact d M a z * taylorMonomialProd idx.2.1 idx.2.2 z` on `unitCubeSet d`. -/
def taylorBranchParams (d s M m : ℕ) (a : Fin d → Fin (M + 1)) (idx : TaylorTermIdx d s) :
    Params (taylorBranchDepth d s M m) (taylorBranchArch d s M m) :=
  compParams (taylorFactorBank d s M a idx) (prodUnitParams (d + s) m)
    (taylorFactorBank_last d s M m)

private def branchInputVec {d s M : ℕ} (a : Fin d → Fin (M + 1)) (idx : TaylorTermIdx d s)
    (z : Fin d → ℝ) : Fin (d + s) → ℝ :=
  Fin.addCases (fun j : Fin d ↦ hatFun ((M : ℝ) * z j - (a j : ℝ)))
    (fun r : Fin s ↦ if hr : r.val < idx.1.val then
      if idx.2.2 ⟨r.val, hr⟩ then z (idx.2.1 ⟨r.val, hr⟩) else 1 else 1)

private lemma prod_branchInputVec {d s M : ℕ} (a : Fin d → Fin (M + 1)) (idx : TaylorTermIdx d s)
    (z : Fin d → ℝ) : ∏ i : Fin (d + s), branchInputVec (M := M) a idx z i =
      pouExact d M a z * taylorMonomialProd idx.2.1 idx.2.2 z := by
  rw [Fin.prod_univ_add]; congr 1
  · simp [branchInputVec, pouExact_def]
  · simp only [branchInputVec, Fin.addCases_right]
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin s ↦ r.val < idx.1.val)
        (Finset.univ.filter fun r : Fin s ↦ ¬ r.val < idx.1.val) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.filter_union_filter_not_eq (fun r : Fin s ↦ r.val < idx.1.val) Finset.univ,
      Finset.prod_union hdisj, Finset.prod_eq_one (fun r hr ↦
        dite_eq_right (Finset.mem_filter.mp hr).2), mul_one, taylorMonomialProd_def]
    exact Finset.prod_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp idx.1.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]

private lemma eval_taylorBranchParams_eq_prodUnit (d s M m : ℕ) (a : Fin d → Fin (M + 1))
    (idx : TaylorTermIdx d s) (z : Fin (taylorBranchArch d s M m 0) → ℝ)
    (i : Fin (taylorBranchArch d s M m (Fin.last (taylorBranchDepth d s M m + 1)))) :
    eval (taylorBranchParams d s M m a idx) z i =
      eval (prodUnitParams (d + s) m) (castVec (prodUnitArch_zero (d + s) m).symm
          (branchInputVec (M := M) a idx (castVec (taylorBranchArch_zero d s M m) z)))
        (Fin.cast ((taylorBranchArch_last d s M m).trans (prodUnitArch_last (d + s) m).symm)
          i) := by
  let z0 : Fin (compArch (parallelFinArch d (fun _ : Fin (d + s) ↦ unitBranchArch d M))
    (prodUnitArch (d + s) m) 0) → ℝ := z
  let i0 : Fin (compArch (parallelFinArch d (fun _ : Fin (d + s) ↦ unitBranchArch d M))
    (prodUnitArch (d + s) m)
    (Fin.last (0 + 1 + hatGridDepth M + 1 + prodUnitDepth (d + s) m + 1))) := i
  change eval (compParams (taylorFactorBank d s M a idx) (prodUnitParams (d + s) m)
    (taylorFactorBank_last d s M m)) z0 i0 = _
  rw [eval_comp_apply]
  have hvec : castVec (taylorFactorBank_last d s M m)
      (eval (taylorFactorBank d s M a idx) (castVec (compArch_zero _ _) z0)) =
      castVec (prodUnitArch_zero (d + s) m).symm
        (branchInputVec (M := M) a idx (castVec (taylorBranchArch_zero d s M m) z)) := by
    ext k; let r : Fin (d + s) := Fin.cast (prodUnitArch_zero (d + s) m) k
    rw [castVec_apply, castVec_apply, show Fin.cast (prodUnitArch_zero (d + s) m) k = r from rfl]
    have hp := eval_parallelFinParams_unit (taylorFactorFn d s M a idx)
      (fun _ ↦ unitBranchArch_zero d M) (fun _ ↦ unitBranchArch_last d M)
      (castVec (compArch_zero _ _) z0) r
    refine ((congrArg (eval (taylorFactorBank d s M a idx) _) (Fin.ext rfl)).trans hp).trans ?_
    refine r.addCases (fun j ↦ ?_) (fun q ↦ ?_)
    · simp only [taylorFactorFn, branchInputVec, Fin.addCases_left]
      rw [eval_coordHatBranch]; simp only [castVec_apply]; rfl
    · simp only [taylorFactorFn, branchInputVec, Fin.addCases_right]
      split_ifs
      · rw [eval_coordIdBranch, castVec_apply, castVec_apply, castVec_apply]; rfl
      · exact eval_constOneBranch _ _ _
      · exact eval_constOneBranch _ _ _
  rw [hvec]; congr 1

/-- `taylorBranchParams d s M m a idx` is `1`-weight-bounded for all parameters. -/
theorem isWeightBounded_taylorBranchParams (d s M m : ℕ) (a : Fin d → Fin (M + 1))
    (idx : TaylorTermIdx d s) : IsWeightBounded (taylorBranchParams d s M m a idx) 1 := by
  refine isWeightBounded_compParams _ zero_le_one
    (isWeightBounded_parallelFinParams zero_le_one _ fun r ↦ ?_)
    (isWeightBounded_prodUnitParams _ _)
  refine r.addCases (fun j ↦ ?_) (fun q ↦ ?_)
  · simp only [taylorFactorFn, Fin.addCases_left, coordHatBranch]
    exact isWeightBounded_widenParams _ zero_le_one (isWeightBounded_compParams _ zero_le_one
      (isWeightBounded_coordParams _ le_rfl) (isWeightBounded_hatGridParams M _))
  · simp only [taylorFactorFn, Fin.addCases_right]; split_ifs
    · exact isWeightBounded_widenParams _ zero_le_one (isWeightBounded_padDepth _ le_rfl
        (isWeightBounded_addLayerParams le_rfl (isWeightBounded_coordParams _ le_rfl)))
    all_goals exact isWeightBounded_widenParams _ zero_le_one (isWeightBounded_padDepth _ le_rfl
      (isWeightBounded_constParams _ _ le_rfl fun _ ↦ by norm_num))

/-- Global range bound: `eval (taylorBranchParams d s M m a idx) z i ∈ Set.Icc 0 1`. -/
theorem eval_taylorBranchParams_mem_Icc (d s M m : ℕ) (a : Fin d → Fin (M + 1))
    (idx : TaylorTermIdx d s) (z : Fin (taylorBranchArch d s M m 0) → ℝ)
    (i : Fin (taylorBranchArch d s M m (Fin.last (taylorBranchDepth d s M m + 1)))) :
    eval (taylorBranchParams d s M m a idx) z i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval_taylorBranchParams_eq_prodUnit]; exact eval_prodUnitParams_mem_Icc (d + s) m _ _

/-- Exact vanishing for multi-indices outside `activePouSet d M z`, globally on `ℝ^d`. -/
theorem eval_taylorBranchParams_eq_zero_of_not_mem_activePouSet (d s M m : ℕ)
    {z : Fin d → ℝ} {a : Fin d → Fin (M + 1)} (ha : a ∉ activePouSet d M z)
    (idx : TaylorTermIdx d s)
    (i : Fin (taylorBranchArch d s M m (Fin.last (taylorBranchDepth d s M m + 1)))) :
    eval (taylorBranchParams d s M m a idx)
      (castVec (taylorBranchArch_zero d s M m).symm z) i = 0 := by
  rw [eval_taylorBranchParams_eq_prodUnit]
  refine eval_prodUnitParams_eq_zero_of_exists_zero (d + s) m ?_ _
  rw [mem_activePouSet, not_forall] at ha; rcases ha with ⟨j, hj⟩; refine ⟨Fin.castAdd s j, ?_⟩
  simp only [branchInputVec, Fin.addCases_left, castVec_castVec, castVec_rfl]
  exact hatFun_eq_zero_of_abs_ge_one (not_lt.mp hj)

/-- Approximation error of `taylorBranchParams d s M m a idx` on `unitCubeSet d`. -/
theorem abs_eval_taylorBranchParams_sub_le (d s M m : ℕ) (a : Fin d → Fin (M + 1))
    (idx : TaylorTermIdx d s) {z : Fin d → ℝ} (hz : z ∈ unitCubeSet d)
    (i : Fin (taylorBranchArch d s M m (Fin.last (taylorBranchDepth d s M m + 1)))) :
    |eval (taylorBranchParams d s M m a idx) (castVec (taylorBranchArch_zero d s M m).symm z) i -
        pouExact d M a z * taylorMonomialProd idx.2.1 idx.2.2 z| ≤
      ((d + s : ℕ) : ℝ) * (4⁻¹ : ℝ) ^ (m + 1) := by
  rw [eval_taylorBranchParams_eq_prodUnit, castVec_castVec, castVec_rfl,
    ← prod_branchInputVec (M := M) a idx z]
  refine abs_eval_prodUnitParams_sub_prod_le (d + s) m (fun r ↦ ?_) _
  exact r.addCases
    (fun j ↦ by simp only [branchInputVec, Fin.addCases_left]; exact hatFun_mem_Icc _)
    fun q ↦ by simp only [branchInputVec, Fin.addCases_right]; split_ifs <;>
      [exact mem_unitCubeSet.mp hz _; exact ⟨zero_le_one, le_rfl⟩; exact ⟨zero_le_one, le_rfl⟩]

/-- Total sparsity bound for `taylorBranchParams d s M m a idx`. -/
theorem totalSparsity_taylorBranchParams_le (d s M m : ℕ) (a : Fin d → Fin (M + 1))
    (idx : TaylorTermIdx d s) : totalSparsity (taylorBranchParams d s M m a idx) ≤
      102800 * (d + s + 1) ^ 4 * (Nat.clog 2 (max M 1) + m + 1) := by
  set k := Nat.clog 2 (max M 1)
  have hc := totalSparsity_compParams_le (taylorFactorBank d s M a idx) (prodUnitParams (d + s) m)
    (taylorFactorBank_last d s M m)
  have hbank : totalSparsity (taylorFactorBank d s M a idx) ≤ 178 * (d + s) * (k + 1) := by
    rw [taylorFactorBank, totalSparsity_parallelFinParams_eq]
    refine (Finset.sum_le_sum (g := fun _ ↦ 178 * (k + 1)) fun r _ ↦ ?_).trans_eq (by simp; ring)
    refine r.addCases (fun j ↦ ?_) (fun q ↦ ?_)
    · simp only [taylorFactorFn, Fin.addCases_left, coordHatBranch, totalSparsity_widenParams]
      have := totalSparsity_compParams_le (coordParams fun _ : Fin 1 ↦ j) (hatGridParams M (a j))
        (coordHatBridge d M)
      have := totalSparsity_coordParams (fun _ : Fin 1 ↦ j)
      have := totalSparsity_hatGridParams_le M (a j); omega
    · simp only [taylorFactorFn, Fin.addCases_right]; split_ifs with hlt _
      · dsimp only [coordIdBranch]; rw [totalSparsity_widenParams]
        have hp := totalSparsity_padDepth_le
          (addLayerParams (coordParams fun _ : Fin 1 ↦ idx.2.1 ⟨q.val, hlt⟩)) (hatGridDepth M)
        have ha := totalSparsity_addLayerParams_le
          (coordParams fun _ : Fin 1 ↦ idx.2.1 ⟨q.val, hlt⟩)
        have := totalSparsity_coordParams (fun _ : Fin 1 ↦ idx.2.1 ⟨q.val, hlt⟩)
        have hl1 : ![d, 1] (Fin.last 1) = 1 := rfl
        have hl2 : addLayerArch ![d, 1] (Fin.last 2) = 1 := addLayerArch_last _
        have := hatGridDepth_eq M; rw [hl1] at ha; rw [hl2, mul_one] at hp; omega
      all_goals
        dsimp only [constOneBranch]; rw [totalSparsity_widenParams]
        have hp := totalSparsity_padDepth_le
          (constParams d fun _ : Fin 1 ↦ (1 : ℝ)) (hatGridDepth M)
        have hlast : ![d, 1, 1] (Fin.last (1 + 1)) = 1 := rfl
        have := totalSparsity_const1_le (d := d) 1
        have := hatGridDepth_eq M; rw [hlast, mul_one] at hp; omega
  have hprod := totalSparsity_prodUnitParams_le (d + s) m
  have hds4 : d + s ≤ (d + s + 1) ^ 4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  change totalSparsity (compParams (taylorFactorBank d s M a idx) (prodUnitParams (d + s) m)
    (taylorFactorBank_last d s M m)) ≤ _
  nlinarith [show k + 1 ≤ k + m + 1 by omega, show m + 1 ≤ k + m + 1 by omega,
    Nat.mul_le_mul_right (k + 1) hds4]

/-- Hidden sparsity bound for `taylorBranchParams d s M m a idx`. -/
theorem hiddenSparsity_taylorBranchParams_le (d s M m : ℕ) (a : Fin d → Fin (M + 1))
    (idx : TaylorTermIdx d s) : hiddenSparsity (taylorBranchParams d s M m a idx) ≤
      102800 * (d + s + 1) ^ 4 * (Nat.clog 2 (max M 1) + m + 1) :=
  (hiddenSparsity_le_totalSparsity _).trans (totalSparsity_taylorBranchParams_le d s M m a idx)

end UniformBlocks

end ReluNetwork
