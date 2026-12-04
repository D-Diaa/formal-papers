module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticWedge
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyFwdLimit

/-!
# Deterministic Symplectic Raghunathan Oseledets Filtration

This module proves the deterministic forward Oseledets filtration theorem of Raghunathan (1979)
for symplectic matrix sequences `A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ` (`1 ≤ g`):

Given `A n ∈ Sp(2g, ℝ)` whose singular values satisfy
`n⁻¹ * log σ_i(A n) → θ i` for a strictly decreasing vector `θ : Fin (2 * g) → ℝ` and whose
one-step cocycle increment `B n := A (n + 1) * sympMatInv (A n)` satisfies subexponential growth
`n⁻¹ * log ‖B n‖ → 0`, the right-singular upper-tail orthogonal projections `Π n k` converge
exponentially fast in operator norm to self-adjoint idempotent projections `Π_∞ k` whose ranges
`F k := range (Π_∞ k)` form a strictly nested complete flag

`⊤ = F 0 > F 1 > ⋯ > F (2 * g) = ⊥`

with `Module.finrank ℝ (F k) = 2 * g - k` and exact Lyapunov exponent

`n⁻¹ * log ‖euclidOp g (A n) v‖ → θ i`

for every `v ∈ F i.castSucc \ F i.succ`. -/

@[expose] public section

open scoped BigOperators Matrix
open Filter Topology ContinuousLinearMap InnerProductSpace

namespace Dynamics

section SymplecticRaghunathan

private lemma geom_sum_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n t : ℕ) :
    (∑ k ∈ Finset.range t, r ^ (n + k)) ≤ r ^ n / (1 - r) := by
  have hmul : (1 - r) * (∑ k ∈ Finset.range t, r ^ (n + k)) = r ^ n - r ^ (n + t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, ← add_assoc, pow_succ]
      ring
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hle : (1 - r) * (∑ k ∈ Finset.range t, r ^ (n + k)) ≤ r ^ n := by
    rw [hmul]
    exact sub_le_self _ (pow_nonneg hr0 _)
  exact (le_div_iff₀' hpos).mpr hle

private lemma cauchySeq_of_norm_succ_sub_le_geom {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} {C r : ℝ} {N₀ : ℕ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ m ≥ N₀, ‖x (m + 1) - x m‖ ≤ C * r ^ m) :
    CauchySeq x := by
  have hdiff : ∀ n t : ℕ, N₀ ≤ n → ‖x (n + t) - x n‖ ≤ (C / (1 - r)) * r ^ n := by
    intro n t hn
    have htri : ‖x (n + t) - x n‖ ≤ ∑ k ∈ Finset.range t, ‖x (n + k + 1) - x (n + k)‖ := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ]
        have h1 : x (n + (t + 1)) - x n = (x (n + t + 1) - x (n + t)) + (x (n + t) - x n) := by
          abel_nf
        rw [h1]
        exact (norm_add_le _ _).trans (by linarith)
    calc ‖x (n + t) - x n‖
        ≤ ∑ k ∈ Finset.range t, ‖x (n + k + 1) - x (n + k)‖ := htri
      _ ≤ ∑ k ∈ Finset.range t, C * r ^ (n + k) :=
          Finset.sum_le_sum fun k _ ↦ hstep (n + k) (by omega)
      _ = C * ∑ k ∈ Finset.range t, r ^ (n + k) := by rw [← Finset.mul_sum]
      _ ≤ C * (r ^ n / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_le_div hr0 hr1 n t) hC
      _ = (C / (1 - r)) * r ^ n := by ring
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (C / (1 - r)) * r ^ n) atTop (𝓝 ((C / (1 - r)) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [mul_zero] at hpow
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  wlog hle : n ≤ m generalizing m n
  · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hle)
  have h1 := hdiff n (m - n) (le_trans (le_max_left _ _) hn)
  rw [Nat.add_sub_of_le hle] at h1
  have h2 := hN₁ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hC (sub_nonneg.mpr hr1.le))
    (pow_nonneg hr0 _))] at h2
  exact lt_of_le_of_lt h1 h2

private lemma le_geom_of_step_le {a : ℕ → ℝ} {C r : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hzero : Tendsto a atTop (𝓝 0))
    (hstep : ∀ m ≥ N₀, a m ≤ a (m + 1) + C * r ^ m) :
    ∀ n ≥ N₀, a n ≤ (C / (1 - r)) * r ^ n := by
  intro n hn
  have htel : ∀ t : ℕ, a n ≤ a (n + t) + (C / (1 - r)) * r ^ n := by
    intro t
    have hsum : a n ≤ a (n + t) + ∑ k ∈ Finset.range t, C * r ^ (n + k) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep (n + t) (by omega)
        have : n + (t + 1) = n + t + 1 := by omega
        rw [this]
        linarith
    have hbd : ∑ k ∈ Finset.range t, C * r ^ (n + k) ≤ (C / (1 - r)) * r ^ n := by
      rw [← Finset.mul_sum]
      calc C * ∑ k ∈ Finset.range t, r ^ (n + k)
          ≤ C * (r ^ n / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_le_div hr0 hr1 n t) hC
        _ = (C / (1 - r)) * r ^ n := by ring
    linarith
  have hzero' : Tendsto (fun t : ℕ ↦ a (n + t)) atTop (𝓝 0) :=
    (hzero.comp (tendsto_add_atTop_nat n)).congr fun t ↦ by simp [Nat.add_comm]
  have hlim : Tendsto (fun t : ℕ ↦ a (n + t) + (C / (1 - r)) * r ^ n)
      atTop (𝓝 (0 + (C / (1 - r)) * r ^ n)) :=
    hzero'.add tendsto_const_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall htel)

private lemma tendsto_div_shift {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ f (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hne]
  have hprod := hratio.mul (hf.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  dsimp only [Function.comp_apply]
  field_simp [hne1]

private lemma norm_sq_sum_smul_ortho {g : ℕ}
    {v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))}
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0)
    (S : Finset (Fin (2 * g))) (c : Fin (2 * g) → ℝ) :
    ‖∑ i ∈ S, c i • v i‖ ^ 2 = ∑ i ∈ S, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j ∈ S, ⟪c i • v i, c j • v j⟫_ℝ = if j = i then c i ^ 2 else 0 := by
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right, hv i j]
    by_cases hji : j = i
    · subst hji; simp [sq]
    · have hij : i ≠ j := Ne.symm hji
      simp [hij, hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S i]
  simp [hi]

private lemma euclidOp_inner_of_ortho {g : ℕ} {U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hU : Uᵀ * U = 1) (x y : EuclideanSpace ℝ (Fin (2 * g))) :
    ⟪euclidOp g U x, euclidOp g U y⟫_ℝ = ⟪x, y⟫_ℝ := by
  calc ⟪euclidOp g U x, euclidOp g U y⟫_ℝ
      = ⟪x, LinearMap.adjoint (euclidOp g U) (euclidOp g U y)⟫_ℝ :=
        (LinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪x, euclidOp g (Uᵀ * U) y⟫_ℝ := by
        rw [euclidOp_adjoint, ← LinearMap.comp_apply, ← euclidOp_mul]
    _ = ⟪x, y⟫_ℝ := by rw [hU, euclidOp_one, LinearMap.id_apply]

private lemma opNorm_comp_comm_of_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T₁ T₂ : E →L[ℝ] E}
    (h₁ : ∀ x y, ⟪T₁ x, y⟫_ℝ = ⟪x, T₁ y⟫_ℝ)
    (h₂ : ∀ x y, ⟪T₂ x, y⟫_ℝ = ⟪x, T₂ y⟫_ℝ) :
    ‖T₁ ∘L T₂‖ = ‖T₂ ∘L T₁‖ := by
  have hle : ∀ {S₁ S₂ : E →L[ℝ] E},
      (∀ x y, ⟪S₁ x, y⟫_ℝ = ⟪x, S₁ y⟫_ℝ) → (∀ x y, ⟪S₂ x, y⟫_ℝ = ⟪x, S₂ y⟫_ℝ) →
      ‖S₁ ∘L S₂‖ ≤ ‖S₂ ∘L S₁‖ := by
    intro S₁ S₂ hS₁ hS₂
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    by_cases h0 : ‖(S₁ ∘L S₂) x‖ = 0
    · rw [h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hpos : 0 < ‖(S₁ ∘L S₂) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖(S₁ ∘L S₂) x‖ ^ 2 ≤ ‖S₂ ∘L S₁‖ * ‖x‖ * ‖(S₁ ∘L S₂) x‖ := by
        calc ‖(S₁ ∘L S₂) x‖ ^ 2
            = ⟪S₁ (S₂ x), (S₁ ∘L S₂) x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪S₂ x, S₁ ((S₁ ∘L S₂) x)⟫_ℝ := hS₁ _ _
          _ = ⟪x, S₂ (S₁ ((S₁ ∘L S₂) x))⟫_ℝ := hS₂ _ _
          _ ≤ ‖x‖ * ‖(S₂ ∘L S₁) ((S₁ ∘L S₂) x)‖ := real_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖S₂ ∘L S₁‖ * ‖(S₁ ∘L S₂) x‖) :=
              mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
          _ = ‖S₂ ∘L S₁‖ * ‖x‖ * ‖(S₁ ∘L S₂) x‖ := by ring
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- Orthogonal projection onto the span of `{v i | i ∈ S}` for an orthonormal family `v`. -/
private noncomputable def projOfSet {g : ℕ}
    (v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)))
    (S : Finset (Fin (2 * g))) :
    EuclideanSpace ℝ (Fin (2 * g)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * g)) :=
  ∑ i ∈ S, (innerSL ℝ (v i)).smulRight (v i)

private lemma projOfSet_apply {g : ℕ}
    (v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)))
    (S : Finset (Fin (2 * g))) (x : EuclideanSpace ℝ (Fin (2 * g))) :
    projOfSet v S x = ∑ i ∈ S, ⟪v i, x⟫_ℝ • v i := by
  simp [projOfSet]

private lemma projOfSet_symm {g : ℕ}
    (v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)))
    (S : Finset (Fin (2 * g))) (x y : EuclideanSpace ℝ (Fin (2 * g))) :
    ⟪projOfSet v S x, y⟫_ℝ = ⟪x, projOfSet v S y⟫_ℝ := by
  rw [projOfSet_apply, projOfSet_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v i) x, mul_comm]

private lemma projOfSet_union {g : ℕ}
    (v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)))
    {S T : Finset (Fin (2 * g))} (hdisj : Disjoint S T) :
    projOfSet v (S ∪ T) = projOfSet v S + projOfSet v T := by
  simp [projOfSet, Finset.sum_union hdisj]

private lemma projOfSet_comp {g : ℕ}
    {v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))}
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0)
    (S T : Finset (Fin (2 * g))) :
    projOfSet v S ∘L projOfSet v T = projOfSet v (S ∩ T) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [comp_apply, projOfSet_apply]
  have hinner : ∀ i : Fin (2 * g),
      ⟪v i, ∑ j ∈ T, ⟪v j, x⟫_ℝ • v j⟫_ℝ = if i ∈ T then ⟪v i, x⟫_ℝ else 0 := by
    intro i
    rw [inner_sum]
    have ht : ∀ j ∈ T, ⟪v i, ⟪v j, x⟫_ℝ • v j⟫_ℝ = if j = i then ⟪v i, x⟫_ℝ else 0 := by
      intro j _
      rw [real_inner_smul_right, hv i j]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hij, hji]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' T i]
  have hsum : ∑ i ∈ S, ⟪v i, ∑ j ∈ T, ⟪v j, x⟫_ℝ • v j⟫_ℝ • v i =
      ∑ i ∈ S, (if i ∈ T then ⟪v i, x⟫_ℝ • v i else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinner i]
    split_ifs <;> simp
  rw [hsum]
  calc ∑ i ∈ S, (if i ∈ T then ⟪v i, x⟫_ℝ • v i else (0 : EuclideanSpace ℝ (Fin (2 * g))))
      = ∑ i ∈ S.filter (· ∈ T), ⟪v i, x⟫_ℝ • v i :=
        (Finset.sum_filter (s := S) (p := (· ∈ T)) (f := fun i ↦ ⟪v i, x⟫_ℝ • v i)).symm
    _ = ∑ i ∈ S ∩ T, ⟪v i, x⟫_ℝ • v i := Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

private lemma projOfSet_norm_sq {g : ℕ}
    {v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))}
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0)
    (S : Finset (Fin (2 * g))) (x : EuclideanSpace ℝ (Fin (2 * g))) :
    ‖projOfSet v S x‖ ^ 2 = ∑ i ∈ S, ⟪v i, x⟫_ℝ ^ 2 := by
  rw [projOfSet_apply]
  exact norm_sq_sum_smul_ortho hv S (fun i ↦ ⟪v i, x⟫_ℝ)

private lemma projOfSet_norm_le_of_subset {g : ℕ}
    {v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))}
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0)
    {S T : Finset (Fin (2 * g))} (hST : S ⊆ T) (x : EuclideanSpace ℝ (Fin (2 * g))) :
    ‖projOfSet v S x‖ ≤ ‖projOfSet v T x‖ := by
  have hsq : ‖projOfSet v S x‖ ^ 2 ≤ ‖projOfSet v T x‖ ^ 2 := by
    rw [projOfSet_norm_sq hv, projOfSet_norm_sq hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma projOfSet_trace {g : ℕ}
    {v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))}
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0)
    (S : Finset (Fin (2 * g))) :
    ∑ i : Fin (2 * g), ⟪euclidBasis g i, projOfSet v S (euclidBasis g i)⟫_ℝ = (S.card : ℝ) := by
  have h1 : ∀ i : Fin (2 * g),
      ⟪euclidBasis g i, projOfSet v S (euclidBasis g i)⟫_ℝ =
        ∑ j ∈ S, ⟪v j, euclidBasis g i⟫_ℝ * ⟪euclidBasis g i, v j⟫_ℝ := by
    intro i
    rw [projOfSet_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j ∈ S,
      ∑ i : Fin (2 * g), ⟪v j, euclidBasis g i⟫_ℝ * ⟪euclidBasis g i, v j⟫_ℝ = (1 : ℝ) := by
    intro j _
    have hsum := (euclidBasis g).sum_inner_mul_inner (v j) (v j)
    have hself : ⟪v j, v j⟫_ℝ = 1 := by rw [hv j j]; simp
    exact hsum.trans hself
  rw [Finset.sum_congr rfl h2]
  simp

private lemma trace_eq_finrank_range_of_symm_idem {g : ℕ}
    {T : EuclideanSpace ℝ (Fin (2 * g)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * g))}
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hidem : T ∘L T = T) :
    ∑ i : Fin (2 * g), ⟪euclidBasis g i, T (euclidBasis g i)⟫_ℝ =
      (Module.finrank ℝ (LinearMap.range T.toLinearMap) : ℝ) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g))) := LinearMap.range T.toLinearMap
  let bW := stdOrthonormalBasis ℝ W
  have hfix : ∀ w : W, T (w : EuclideanSpace ℝ (Fin (2 * g))) = w := by
    rintro ⟨u, ⟨x, rfl⟩⟩
    exact congrArg (fun f : _ →L[ℝ] _ ↦ f x) hidem
  have hexp : ∀ x : EuclideanSpace ℝ (Fin (2 * g)),
      T x = ∑ j : Fin (Module.finrank ℝ W),
        ⟪(bW j : EuclideanSpace ℝ (Fin (2 * g))), x⟫_ℝ •
          (bW j : EuclideanSpace ℝ (Fin (2 * g))) := by
    intro x
    let wx : W := ⟨T x, ⟨x, rfl⟩⟩
    have hr := (bW.sum_repr' wx).symm
    have hval := congrArg (W.subtype : W →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * g))) hr
    rw [map_sum] at hval
    change T x = ∑ j : Fin (Module.finrank ℝ W),
      ⟪bW j, wx⟫_ℝ • (bW j : EuclideanSpace ℝ (Fin (2 * g))) at hval
    rw [hval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change ⟪(bW j : EuclideanSpace ℝ (Fin (2 * g))), T x⟫_ℝ = _
    rw [← hsym, hfix (bW j)]
  have h1 : ∀ i : Fin (2 * g),
      ⟪euclidBasis g i, T (euclidBasis g i)⟫_ℝ =
        ∑ j : Fin (Module.finrank ℝ W),
          ⟪(bW j : EuclideanSpace ℝ (Fin (2 * g))), euclidBasis g i⟫_ℝ *
            ⟪euclidBasis g i, (bW j : EuclideanSpace ℝ (Fin (2 * g)))⟫_ℝ := by
    intro i
    rw [hexp (euclidBasis g i), inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j : Fin (Module.finrank ℝ W),
      ∑ i : Fin (2 * g),
        ⟪(bW j : EuclideanSpace ℝ (Fin (2 * g))), euclidBasis g i⟫_ℝ *
          ⟪euclidBasis g i, (bW j : EuclideanSpace ℝ (Fin (2 * g)))⟫_ℝ = (1 : ℝ) := by
    intro j
    have hsum := (euclidBasis g).sum_inner_mul_inner (bW j : EuclideanSpace ℝ (Fin (2 * g)))
      (bW j : EuclideanSpace ℝ (Fin (2 * g)))
    have hnorm : ⟪(bW j : EuclideanSpace ℝ (Fin (2 * g))),
        (bW j : EuclideanSpace ℝ (Fin (2 * g)))⟫_ℝ = 1 := by
      have h := bW.orthonormal.1 j
      rw [real_inner_self_eq_norm_sq]
      change ‖bW j‖ ^ 2 = 1
      rw [h, one_pow]
    exact hsum.trans hnorm
  simp_rw [h2]
  simp [W]

private def tailSet (g k : ℕ) : Finset (Fin (2 * g)) :=
  Finset.univ.filter fun i : Fin (2 * g) ↦ k ≤ i.1

private def headSet (g k : ℕ) : Finset (Fin (2 * g)) :=
  Finset.univ.filter fun i : Fin (2 * g) ↦ i.1 < k

private lemma card_tailSet (g k : ℕ) :
    (tailSet g k).card = 2 * g - k := by
  have himg : (tailSet g k).image Fin.val = Finset.Ico k (2 * g) := by
    ext x
    simp only [Finset.mem_image, tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
    · rintro ⟨hkx, hx⟩; exact ⟨⟨x, hx⟩, hkx, rfl⟩
  rw [← Finset.card_image_of_injective (tailSet g k) Fin.val_injective, himg, Nat.card_Ico]

private lemma disjoint_headSet_tailSet (g k : ℕ) :
    Disjoint (headSet g k) (tailSet g k) := by
  rw [Finset.disjoint_left]
  intro i hi ht
  simp only [headSet, tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ht
  omega

private lemma headSet_union_tailSet (g k : ℕ) :
    headSet g k ∪ tailSet g k = Finset.univ := by
  ext i
  simp only [headSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  omega

private lemma tailSet_subset_tailSet {g k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tailSet g k₂ ⊆ tailSet g k₁ := by
  intro i hi
  simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Packaged right/left singular orthonormal frames extracted from `exists_symplectic_svd`. -/
private structure SympFrame {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) where
  u : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))
  v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g))
  d : Fin (2 * g) → ℝ
  hu_ortho : ∀ i j, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0
  hv_ortho : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0
  hv_span : ∀ x, projOfSet v Finset.univ x = x
  hd_pos : ∀ i, 0 < d i
  hd_anti : Antitone d
  hd_sv : ∀ i, d i = (euclidOp g A).singularValues i
  hAv : ∀ i, euclidOp g A (v i) = d i • u i

private noncomputable def mkSympFrame {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) : SympFrame A := by
  let hex := exists_symplectic_svd hA
  let U := hex.choose
  let V := hex.choose_spec.choose
  let d := hex.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec
  have hU_orth : Uᵀ * U = 1 := hspec.2.1
  have hV_orth : Vᵀ * V = 1 := hspec.2.2.2.1
  have hV_mul : V * Vᵀ = 1 := mul_eq_one_comm.mp hV_orth
  have hVt_orth : (Vᵀ)ᵀ * Vᵀ = 1 := by simpa using hV_mul
  have hd_pos : ∀ i, 0 < d i := hspec.2.2.2.2.1
  have hd_anti : Antitone d := hspec.2.2.2.2.2.1
  have hA_eq : A = U * Matrix.diagonal d * V := hspec.2.2.2.2.2.2.2.1
  have hd_sv : ∀ i, d i = (euclidOp g A).singularValues i := hspec.2.2.2.2.2.2.2.2
  let u : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)) := fun i ↦ euclidOp g U (euclidBasis g i)
  let v : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)) := fun i ↦ euclidOp g Vᵀ (euclidBasis g i)
  refine ⟨u, v, d, ?_, ?_, ?_, hd_pos, hd_anti, hd_sv, ?_⟩
  · intro i j
    rw [euclidOp_inner_of_ortho hU_orth]
    exact orthonormal_iff_ite.mp (euclidBasis g).orthonormal i j
  · intro i j
    rw [euclidOp_inner_of_ortho hVt_orth]
    exact orthonormal_iff_ite.mp (euclidBasis g).orthonormal i j
  · intro x
    have hv_inner : ∀ i, ⟪v i, x⟫_ℝ = ⟪euclidBasis g i, euclidOp g V x⟫_ℝ := by
      intro i
      calc ⟪euclidOp g Vᵀ (euclidBasis g i), x⟫_ℝ
          = ⟪euclidBasis g i, LinearMap.adjoint (euclidOp g Vᵀ) x⟫_ℝ :=
            (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪euclidBasis g i, euclidOp g V x⟫_ℝ := by
            rw [euclidOp_adjoint, Matrix.transpose_transpose]
    have hVx : euclidOp g V x = ∑ i : Fin (2 * g), ⟪v i, x⟫_ℝ • euclidBasis g i := by
      have h := ((euclidBasis g).sum_repr' (euclidOp g V x)).symm
      refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hv_inner i]
    rw [projOfSet_apply]
    calc ∑ i : Fin (2 * g), ⟪v i, x⟫_ℝ • v i
        = euclidOp g Vᵀ (∑ i : Fin (2 * g), ⟪v i, x⟫_ℝ • euclidBasis g i) := by
          rw [map_sum]; simp [map_smul, v]
      _ = euclidOp g Vᵀ (euclidOp g V x) := by rw [← hVx]
      _ = euclidOp g (Vᵀ * V) x := by rw [← LinearMap.comp_apply, ← euclidOp_mul]
      _ = x := by rw [hV_orth, euclidOp_one, LinearMap.id_apply]
  · intro i
    have hdiag : euclidOp g (Matrix.diagonal d) (euclidBasis g i) = d i • euclidBasis g i := by
      rw [euclidOp_apply_basis, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Matrix.diagonal_apply_ne d hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    calc euclidOp g A (v i)
        = euclidOp g (U * Matrix.diagonal d * V) (euclidOp g Vᵀ (euclidBasis g i)) := by
          rw [hA_eq]
      _ = euclidOp g ((U * Matrix.diagonal d) * (V * Vᵀ)) (euclidBasis g i) := by
          rw [← LinearMap.comp_apply, ← euclidOp_mul, Matrix.mul_assoc]
      _ = euclidOp g U (euclidOp g (Matrix.diagonal d) (euclidBasis g i)) := by
          rw [hV_mul, Matrix.mul_one, euclidOp_mul, LinearMap.comp_apply]
      _ = d i • u i := by rw [hdiag, map_smul]

private lemma norm_sq_euclidOp_projOfSet {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (F : SympFrame A)
    (S : Finset (Fin (2 * g))) (x : EuclideanSpace ℝ (Fin (2 * g))) :
    ‖euclidOp g A (projOfSet F.v S x)‖ ^ 2 = ∑ i ∈ S, (F.d i * ⟪F.v i, x⟫_ℝ) ^ 2 := by
  have h1 : euclidOp g A (projOfSet F.v S x) =
      ∑ i ∈ S, (F.d i * ⟪F.v i, x⟫_ℝ) • F.u i := by
    rw [projOfSet_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, F.hAv i, smul_smul, mul_comm ⟪F.v i, x⟫_ℝ (F.d i)]
  rw [h1]
  exact norm_sq_sum_smul_ortho F.hu_ortho S _

private lemma norm_sq_euclidOp_eq_sum {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (F : SympFrame A)
    (x : EuclideanSpace ℝ (Fin (2 * g))) :
    ‖euclidOp g A x‖ ^ 2 = ∑ i : Fin (2 * g), (F.d i * ⟪F.v i, x⟫_ℝ) ^ 2 := by
  have h := norm_sq_euclidOp_projOfSet F Finset.univ x
  rwa [F.hv_span x] at h

private lemma projOfSet_norm_le_self {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (F : SympFrame A)
    (S : Finset (Fin (2 * g))) (x : EuclideanSpace ℝ (Fin (2 * g))) :
    ‖projOfSet F.v S x‖ ≤ ‖x‖ := by
  have h := projOfSet_norm_le_of_subset F.hv_ortho (Finset.subset_univ S) x
  rwa [F.hv_span x] at h

private lemma lower_bound_euclidOp_of_projOfSet {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (F : SympFrame A)
    {S : Finset (Fin (2 * g))} {c : ℝ} (hc : 0 ≤ c) (hcd : ∀ i ∈ S, c ≤ F.d i)
    (x : EuclideanSpace ℝ (Fin (2 * g))) :
    c * ‖projOfSet F.v S x‖ ≤ ‖euclidOp g A x‖ := by
  have hsq : (c * ‖projOfSet F.v S x‖) ^ 2 ≤ ‖euclidOp g A x‖ ^ 2 := by
    rw [mul_pow, projOfSet_norm_sq F.hv_ortho, Finset.mul_sum, norm_sq_euclidOp_eq_sum F]
    calc ∑ i ∈ S, c ^ 2 * ⟪F.v i, x⟫_ℝ ^ 2
        ≤ ∑ i ∈ S, (F.d i * ⟪F.v i, x⟫_ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ hc (F.hd_pos i).le).mpr (hcd i hi)) (sq_nonneg _)
      _ ≤ ∑ i : Fin (2 * g), (F.d i * ⟪F.v i, x⟫_ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp hsq

private lemma upper_bound_euclidOp_projOfSet {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (F : SympFrame A)
    {S : Finset (Fin (2 * g))} {C : ℝ} (hC : 0 ≤ C) (hdC : ∀ i ∈ S, F.d i ≤ C)
    (x : EuclideanSpace ℝ (Fin (2 * g))) :
    ‖euclidOp g A (projOfSet F.v S x)‖ ≤ C * ‖x‖ := by
  have hsq : ‖euclidOp g A (projOfSet F.v S x)‖ ^ 2 ≤ (C * ‖projOfSet F.v S x‖) ^ 2 := by
    rw [norm_sq_euclidOp_projOfSet F, mul_pow, projOfSet_norm_sq F.hv_ortho, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (F.hd_pos i).le hC).mpr (hdC i hi)) (sq_nonneg _)
  have h1 : ‖euclidOp g A (projOfSet F.v S x)‖ ≤ C * ‖projOfSet F.v S x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq
  exact h1.trans (mul_le_mul_of_nonneg_left (projOfSet_norm_le_self F S x) hC)

private lemma norm_projOfSet_comp_le_fwd {g : ℕ}
    {A₁ A₂ : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA₁ : IsSympMat g A₁) (hA₂ : IsSympMat g A₂)
    (F₁ : SympFrame A₁) (F₂ : SympFrame A₂)
    {S₁ S₂ : Finset (Fin (2 * g))} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (h1 : ∀ i ∈ S₁, c₁ ≤ F₁.d i) (h2 : ∀ i ∈ S₂, F₂.d i ≤ c₂) :
    ‖projOfSet F₁.v S₁ ∘L projOfSet F₂.v S₂‖ ≤
      ‖(euclidOp g (A₂ * sympMatInv A₁)).toContinuousLinearMap‖ * c₂ / c₁ := by
  let B := A₂ * sympMatInv A₁
  have hB : IsSympMat g B := isSympMat_mul hA₂ (isSympMat_sympMatInv hA₁)
  have hBA₁ : B * A₁ = A₂ := by
    simp only [B, Matrix.mul_assoc, sympMatInv_mul hA₁, Matrix.mul_one]
  have hA₁eq : A₁ = sympMatInv B * A₂ := by
    rw [← hBA₁, ← Matrix.mul_assoc, sympMatInv_mul hB, Matrix.one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg (norm_nonneg _) hc₂) hc₁.le) fun x ↦ ?_
  have hstep : c₁ * ‖projOfSet F₁.v S₁ (projOfSet F₂.v S₂ x)‖ ≤
      ‖(euclidOp g B).toContinuousLinearMap‖ * c₂ * ‖x‖ := by
    calc c₁ * ‖projOfSet F₁.v S₁ (projOfSet F₂.v S₂ x)‖
        ≤ ‖euclidOp g A₁ (projOfSet F₂.v S₂ x)‖ :=
          lower_bound_euclidOp_of_projOfSet F₁ hc₁.le h1 _
      _ = ‖euclidOp g (sympMatInv B) (euclidOp g A₂ (projOfSet F₂.v S₂ x))‖ := by
          rw [hA₁eq, euclidOp_mul, LinearMap.comp_apply]
      _ ≤ ‖(euclidOp g (sympMatInv B)).toContinuousLinearMap‖ *
            ‖euclidOp g A₂ (projOfSet F₂.v S₂ x)‖ :=
          le_opNorm (euclidOp g (sympMatInv B)).toContinuousLinearMap _
      _ = ‖(euclidOp g B).toContinuousLinearMap‖ *
            ‖euclidOp g A₂ (projOfSet F₂.v S₂ x)‖ := by
          rw [norm_euclidOp_sympMatInv hB]
      _ ≤ ‖(euclidOp g B).toContinuousLinearMap‖ * (c₂ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (upper_bound_euclidOp_projOfSet F₂ hc₂ h2 x) (norm_nonneg _)
      _ = ‖(euclidOp g B).toContinuousLinearMap‖ * c₂ * ‖x‖ := by ring
  rw [comp_apply]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm _ c₁]
  exact hstep

private lemma norm_projOfSet_comp_le_bwd {g : ℕ}
    {A₁ A₂ : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA₁ : IsSympMat g A₁)
    (F₁ : SympFrame A₁) (F₂ : SympFrame A₂)
    {S₁ S₂ : Finset (Fin (2 * g))} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ i ∈ S₁, F₁.d i ≤ c₁) (h2 : ∀ i ∈ S₂, c₂ ≤ F₂.d i) :
    ‖projOfSet F₂.v S₂ ∘L projOfSet F₁.v S₁‖ ≤
      ‖(euclidOp g (A₂ * sympMatInv A₁)).toContinuousLinearMap‖ * c₁ / c₂ := by
  let B := A₂ * sympMatInv A₁
  have hBA₁ : B * A₁ = A₂ := by
    simp only [B, Matrix.mul_assoc, sympMatInv_mul hA₁, Matrix.mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg (norm_nonneg _) hc₁) hc₂.le) fun x ↦ ?_
  have hstep : c₂ * ‖projOfSet F₂.v S₂ (projOfSet F₁.v S₁ x)‖ ≤
      ‖(euclidOp g B).toContinuousLinearMap‖ * c₁ * ‖x‖ := by
    calc c₂ * ‖projOfSet F₂.v S₂ (projOfSet F₁.v S₁ x)‖
        ≤ ‖euclidOp g A₂ (projOfSet F₁.v S₁ x)‖ :=
          lower_bound_euclidOp_of_projOfSet F₂ hc₂.le h2 _
      _ = ‖euclidOp g B (euclidOp g A₁ (projOfSet F₁.v S₁ x))‖ := by
          rw [← hBA₁, euclidOp_mul, LinearMap.comp_apply]
      _ ≤ ‖(euclidOp g B).toContinuousLinearMap‖ *
            ‖euclidOp g A₁ (projOfSet F₁.v S₁ x)‖ :=
          le_opNorm (euclidOp g B).toContinuousLinearMap _
      _ ≤ ‖(euclidOp g B).toContinuousLinearMap‖ * (c₁ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (upper_bound_euclidOp_projOfSet F₁ hc₁ h1 x) (norm_nonneg _)
      _ = ‖(euclidOp g B).toContinuousLinearMap‖ * c₁ * ‖x‖ := by ring
  rw [comp_apply, div_mul_eq_mul_div, le_div_iff₀ hc₂, mul_comm _ c₂]
  exact hstep

private lemma eventually_log_exp_bounds {g : ℕ}
    {A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : ∀ n, IsSympMat g (A n))
    (fr : ∀ n, SympFrame (A n))
    {θ : Fin (2 * g) → ℝ}
    (hsv : ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦ Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ))
        atTop (𝓝 (θ i)))
    (hstep : Tendsto (fun n : ℕ ↦
      Real.log ‖(euclidOp g (A (n + 1) * sympMatInv (A n))).toContinuousLinearMap‖ / (n : ℝ))
      atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m ≥ N₀,
      ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ ≤
        Real.exp (δ * (m : ℝ)) ∧
      (∀ a : Fin (2 * g),
        Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr m).d a ∧
        (fr m).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)) ∧
        Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr (m + 1)).d a ∧
        (fr (m + 1)).d a ≤ Real.exp ((θ a + δ) * (m : ℝ))) := by
  have hB_ev : ∀ᶠ m : ℕ in atTop,
      ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ ≤
        Real.exp (δ * (m : ℝ)) := by
    have hlt := (tendsto_order.mp hstep).2 δ hδ
    filter_upwards [hlt, eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases h0 : ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ = 0
    · rw [h0]; exact (Real.exp_pos _).le
    · have hpos : 0 < ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlog : Real.log ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ <
          δ * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hm
      exact (Real.exp_log hpos ▸ Real.exp_lt_exp.mpr hlog).le
  have hd_ev : ∀ a : Fin (2 * g), ∀ᶠ m : ℕ in atTop,
      Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr m).d a ∧
      (fr m).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)) ∧
      Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr (m + 1)).d a ∧
      (fr (m + 1)).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)) := by
    intro a
    have h1 := hsv a
    have h2 := tendsto_div_shift h1
    filter_upwards [(tendsto_order.mp h1).1 (θ a - δ) (by linarith),
      (tendsto_order.mp h1).2 (θ a + δ) (by linarith),
      (tendsto_order.mp h2).1 (θ a - δ) (by linarith),
      (tendsto_order.mp h2).2 (θ a + δ) (by linarith),
      eventually_ge_atTop 1] with m h1lo h1hi h2lo h2hi hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdm_eq : (fr m).d a = (euclidOp g (A m)).singularValues a := (fr m).hd_sv a
    have hdm1_eq : (fr (m + 1)).d a = (euclidOp g (A (m + 1))).singularValues a :=
      (fr (m + 1)).hd_sv a
    have hdm_pos : 0 < (fr m).d a := (fr m).hd_pos a
    have hdm1_pos : 0 < (fr (m + 1)).d a := (fr (m + 1)).hd_pos a
    rw [← hdm_eq] at h1lo h1hi
    rw [← hdm1_eq] at h2lo h2hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hl := (lt_div_iff₀ hm_pos).mp h1lo
      exact (Real.exp_log hdm_pos ▸ Real.exp_lt_exp.mpr hl).le
    · have hl := (div_lt_iff₀ hm_pos).mp h1hi
      exact (Real.exp_log hdm_pos ▸ Real.exp_lt_exp.mpr hl).le
    · have hl := (lt_div_iff₀ hm_pos).mp h2lo
      exact (Real.exp_log hdm1_pos ▸ Real.exp_lt_exp.mpr hl).le
    · have hl := (div_lt_iff₀ hm_pos).mp h2hi
      exact (Real.exp_log hdm1_pos ▸ Real.exp_lt_exp.mpr hl).le
  have hall : ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧
      ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ ≤
        Real.exp (δ * (m : ℝ)) ∧
      ∀ a : Fin (2 * g),
        Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr m).d a ∧
        (fr m).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)) ∧
        Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr (m + 1)).d a ∧
        (fr (m + 1)).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)) := by
    have _ := hA
    exact (eventually_ge_atTop 1).and (hB_ev.and (eventually_all.mpr hd_ev))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
  exact ⟨max N₀ 1, le_max_right _ _, fun m hm ↦ (hN₀ m (le_trans (le_max_left _ _) hm)).2⟩

private lemma exists_gap_of_strictAnti {g : ℕ} (hg : 1 ≤ g)
    {θ : Fin (2 * g) → ℝ} (hθ : StrictAnti θ) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ a b : Fin (2 * g), a < b → gap ≤ θ a - θ b := by
  let S : Finset (Fin (2 * g) × Fin (2 * g)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hne : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [S]
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p ↦ θ p.1 - θ p.2) hne
  have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  refine ⟨θ p.1 - θ p.2, sub_pos.mpr (hθ hplt), fun a b hab ↦ ?_⟩
  exact hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)

private lemma exp_ratio_bound {B d_num d_den δ θ_num θ_den : ℝ} {m : ℕ}
    (hB : B ≤ Real.exp (δ * (m : ℝ)))
    (hd_num_nn : 0 ≤ d_num) (hd_num : d_num ≤ Real.exp ((θ_num + δ) * (m : ℝ)))
    (hd_den : Real.exp ((θ_den - δ) * (m : ℝ)) ≤ d_den) :
    B * d_num / d_den ≤ Real.exp ((θ_num - θ_den + 3 * δ) * (m : ℝ)) := by
  have hnum : B * d_num ≤ Real.exp (δ * (m : ℝ)) * Real.exp ((θ_num + δ) * (m : ℝ)) :=
    mul_le_mul hB hd_num hd_num_nn (Real.exp_pos _).le
  have hdiv := div_le_div₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hnum
    (Real.exp_pos _) hd_den
  have hexp : Real.exp (δ * (m : ℝ)) * Real.exp ((θ_num + δ) * (m : ℝ)) /
      Real.exp ((θ_den - δ) * (m : ℝ)) = Real.exp ((θ_num - θ_den + 3 * δ) * (m : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  exact hdiv.trans (le_of_eq hexp)

private lemma projOfSet_head_add_tail {g : ℕ}
    {M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (F : SympFrame M) (k : ℕ) :
    projOfSet F.v (headSet g k) + projOfSet F.v (tailSet g k) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * g))) := by
  have hu : projOfSet F.v (headSet g k) + projOfSet F.v (tailSet g k) =
      projOfSet F.v Finset.univ := by
    rw [← projOfSet_union F.v (disjoint_headSet_tailSet g k), headSet_union_tailSet]
  rw [hu]
  exact ContinuousLinearMap.ext fun x ↦ F.hv_span x

private def HasLogExpBounds {g : ℕ}
    (A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (fr : ∀ n, SympFrame (A n)) (θ : Fin (2 * g) → ℝ) (δ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ m ≥ N₀,
    ‖(euclidOp g (A (m + 1) * sympMatInv (A m))).toContinuousLinearMap‖ ≤
      Real.exp (δ * (m : ℝ)) ∧
    (∀ a : Fin (2 * g),
      Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr m).d a ∧
      (fr m).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)) ∧
      Real.exp ((θ a - δ) * (m : ℝ)) ≤ (fr (m + 1)).d a ∧
      (fr (m + 1)).d a ≤ Real.exp ((θ a + δ) * (m : ℝ)))

private lemma cauchySeq_projTail {g : ℕ}
    {A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : ∀ n, IsSympMat g (A n)) (fr : ∀ n, SympFrame (A n))
    {θ : Fin (2 * g) → ℝ} {gap : ℝ} (hgap_pos : 0 < gap)
    (hgap_le : ∀ a b : Fin (2 * g), a < b → gap ≤ θ a - θ b)
    (hsv : ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦ Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ))
        atTop (𝓝 (θ i)))
    (hstep : Tendsto (fun n : ℕ ↦
      Real.log ‖(euclidOp g (A (n + 1) * sympMatInv (A n))).toContinuousLinearMap‖ / (n : ℝ))
      atTop (𝓝 0))
    (k : Fin (2 * g + 1)) :
    CauchySeq (fun n ↦ projOfSet (fr n).v (tailSet g k.1)) := by
  let E := EuclideanSpace ℝ (Fin (2 * g))
  let Ptail : ℕ → (E →L[ℝ] E) := fun n ↦ projOfSet (fr n).v (tailSet g k.1)
  let Q : ℕ → (E →L[ℝ] E) := fun n ↦ projOfSet (fr n).v (headSet g k.1)
  change CauchySeq Ptail
  by_cases hk0 : k.1 = 0
  · have hconst : ∀ n, Ptail n = ContinuousLinearMap.id ℝ E := by
      intro n
      have hts : tailSet g k.1 = Finset.univ := by ext i; simp [tailSet, hk0]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change projOfSet (fr n).v (tailSet g k.1) x = x
      rw [hts]; exact (fr n).hv_span x
    exact cauchySeq_of_norm_succ_sub_le_geom (C := 0) (r := 0) (N₀ := 0)
      le_rfl le_rfl (by norm_num) fun m _ ↦ by simp [hconst]
  · by_cases hk2g : k.1 = 2 * g
    · have hconst : ∀ n, Ptail n = 0 := by
        intro n
        have hts : tailSet g k.1 = ∅ := by ext i; simp [tailSet, hk2g]
        change projOfSet (fr n).v (tailSet g k.1) = 0
        rw [hts]; simp [projOfSet]
      exact cauchySeq_of_norm_succ_sub_le_geom (C := 0) (r := 0) (N₀ := 0)
        le_rfl le_rfl (by norm_num) fun m _ ↦ by simp [hconst]
    · have hklt : k.1 < 2 * g := by omega
      let i₀ : Fin (2 * g) := ⟨k.1 - 1, by omega⟩
      let i₁ : Fin (2 * g) := ⟨k.1, hklt⟩
      have hgap_k : gap ≤ θ i₀ - θ i₁ := hgap_le i₀ i₁ (by change k.1 - 1 < k.1; omega)
      let δ := gap / 6
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, _, hN₀⟩ := eventually_log_exp_bounds hA fr hsv hstep hδ
      refine cauchySeq_of_norm_succ_sub_le_geom (C := 2) (r := Real.exp (-gap / 2)) (N₀ := N₀)
        (by norm_num) (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) ?_
      intro m hm
      have hQ_eq : ∀ n, Q n = ContinuousLinearMap.id ℝ E - Ptail n := fun n ↦
        eq_sub_of_add_eq (projOfSet_head_add_tail (fr n) k.1)
      have hdiff_id : Ptail (m + 1) - Ptail m =
          Q m ∘L Ptail (m + 1) - Ptail m ∘L Q (m + 1) := by
        rw [hQ_eq m, hQ_eq (m + 1)]
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [sub_apply, comp_apply, id_apply, map_sub]
        abel_nf
      have hsym_norm : ‖Ptail m ∘L Q (m + 1)‖ = ‖Q (m + 1) ∘L Ptail m‖ :=
        opNorm_comp_comm_of_symm (projOfSet_symm _ _) (projOfSet_symm _ _)
      have htri : ‖Ptail (m + 1) - Ptail m‖ ≤
          ‖Q m ∘L Ptail (m + 1)‖ + ‖Q (m + 1) ∘L Ptail m‖ := by
        rw [hdiff_id]
        calc ‖Q m ∘L Ptail (m + 1) - Ptail m ∘L Q (m + 1)‖
            ≤ ‖Q m ∘L Ptail (m + 1)‖ + ‖Ptail m ∘L Q (m + 1)‖ := norm_sub_le _ _
          _ = ‖Q m ∘L Ptail (m + 1)‖ + ‖Q (m + 1) ∘L Ptail m‖ := by rw [hsym_norm]
      obtain ⟨hB, hd⟩ := hN₀ m hm
      have hexp_le : Real.exp ((θ i₁ - θ i₀ + 3 * δ) * (m : ℝ)) ≤ Real.exp (-gap / 2) ^ m := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hle_c : θ i₁ - θ i₀ + 3 * δ ≤ -gap / 2 := by dsimp only [δ]; linarith
        calc (θ i₁ - θ i₀ + 3 * δ) * (m : ℝ)
            ≤ (-gap / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hle_c (Nat.cast_nonneg m)
          _ = (m : ℝ) * (-gap / 2) := mul_comm _ _
      have hfwd : ‖Q m ∘L Ptail (m + 1)‖ ≤ Real.exp (-gap / 2) ^ m := by
        have h1 := norm_projOfSet_comp_le_fwd (hA m) (hA (m + 1)) (fr m) (fr (m + 1))
          (S₁ := headSet g k.1) (S₂ := tailSet g k.1)
          ((fr m).hd_pos i₀) ((fr (m + 1)).hd_pos i₁).le
          (fun j hj ↦ (fr m).hd_anti (show j ≤ i₀ by
            simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            change j.1 ≤ k.1 - 1; omega))
          (fun j hj ↦ (fr (m + 1)).hd_anti (show i₁ ≤ j by
            simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj))
        exact (h1.trans (exp_ratio_bound hB ((fr (m + 1)).hd_pos i₁).le
          (hd i₁).2.2.2 (hd i₀).1)).trans hexp_le
      have hbwd : ‖Q (m + 1) ∘L Ptail m‖ ≤ Real.exp (-gap / 2) ^ m := by
        have h1 := norm_projOfSet_comp_le_bwd (hA m) (fr m) (fr (m + 1))
          (S₁ := tailSet g k.1) (S₂ := headSet g k.1)
          ((fr m).hd_pos i₁).le ((fr (m + 1)).hd_pos i₀)
          (fun j hj ↦ (fr m).hd_anti (show i₁ ≤ j by
            simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj))
          (fun j hj ↦ (fr (m + 1)).hd_anti (show j ≤ i₀ by
            simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            change j.1 ≤ k.1 - 1; omega))
        exact (h1.trans (exp_ratio_bound hB ((fr m).hd_pos i₁).le
          (hd i₁).2.1 (hd i₀).2.2.1)).trans hexp_le
      linarith

private lemma lower_bound_oseledets {g : ℕ}
    {A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (fr : ∀ n, SympFrame (A n)) {θ : Fin (2 * g) → ℝ}
    (hsv : ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦ Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ))
        atTop (𝓝 (θ i)))
    (i : Fin (2 * g)) (v w : EuclideanSpace ℝ (Fin (2 * g)))
    (hw_ne : w ≠ 0)
    (hQ_lim : Tendsto (fun n ↦ projOfSet (fr n).v (headSet g i.succ.1) v) atTop (𝓝 w))
    {a : ℝ} (ha : a < θ i) :
    ∀ᶠ n : ℕ in atTop, a < Real.log ‖euclidOp g (A n) v‖ / (n : ℝ) := by
  let c := ‖w‖ / 2
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hc_pos : 0 < c := div_pos hnorm_pos two_pos
  have hQ_ev : ∀ᶠ n : ℕ in atTop, c ≤ ‖projOfSet (fr n).v (headSet g i.succ.1) v‖ :=
    ((tendsto_order.mp hQ_lim.norm).1 c (by dsimp [c]; linarith)).mono fun _ h ↦ h.le
  have hlog_sum : Tendsto (fun n : ℕ ↦
      Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ) + Real.log c / (n : ℝ))
      atTop (𝓝 (θ i + 0)) :=
    (hsv i).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlog_sum
  filter_upwards [hQ_ev, (tendsto_order.mp hlog_sum).1 a ha, eventually_ge_atTop 1]
    with n hQn hlt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlb : (fr n).d i * c ≤ ‖euclidOp g (A n) v‖ := by
    calc (fr n).d i * c
        ≤ (fr n).d i * ‖projOfSet (fr n).v (headSet g i.succ.1) v‖ :=
          mul_le_mul_of_nonneg_left hQn ((fr n).hd_pos i).le
      _ ≤ ‖euclidOp g (A n) v‖ :=
          lower_bound_euclidOp_of_projOfSet (fr n) ((fr n).hd_pos i).le
            (fun j hj ↦ (fr n).hd_anti (show j ≤ i by
              simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              change j.1 ≤ i.1; change j.1 < i.1 + 1 at hj; omega)) v
  have hlog_le := Real.log_le_log (mul_pos ((fr n).hd_pos i) hc_pos) hlb
  rw [Real.log_mul ((fr n).hd_pos i).ne' hc_pos.ne', (fr n).hd_sv i] at hlog_le
  have hdiv_le : Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ) +
      Real.log c / (n : ℝ) ≤ Real.log ‖euclidOp g (A n) v‖ / (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le hn_pos.le
  exact lt_of_lt_of_le hlt hdiv_le

private lemma upper_bound_Q_decay_step {g : ℕ}
    {A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : ∀ n, IsSympMat g (A n)) (fr : ∀ n, SympFrame (A n))
    {θ : Fin (2 * g) → ℝ} {gap δ : ℝ} {N₀ : ℕ}
    (hgap_pos : 0 < gap) (hδ_pos : 0 < δ)
    (hgap_le : ∀ a b : Fin (2 * g), a < b → gap ≤ θ a - θ b)
    (hδ_gap : ∀ t : ℕ, t ≤ 2 * g → 3 * ((t + 1 : ℕ) : ℝ) * δ ≤ gap / 2)
    (hN₀ : HasLogExpBounds A fr θ δ N₀)
    {i : Fin (2 * g)} {v : EuclideanSpace ℝ (Fin (2 * g))}
    {t : ℕ} (ht : t < i.1) {Cfun : Fin (2 * g) → ℝ}
    (hCfun_nn : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * g) ↦ i.1 - t ≤ r.1 ∧ r.1 < i.1),
      0 ≤ Cfun r)
    (hCfun_bd : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * g) ↦ i.1 - t ≤ r.1 ∧ r.1 < i.1),
      ∀ m ≥ N₀, ‖projOfSet (fr m).v (headSet g (r.1 + 1)) v‖ ≤
        Cfun r * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (m : ℝ))) :
    let midSet := Finset.univ.filter (fun r : Fin (2 * g) ↦ i.1 - t ≤ r.1 ∧ r.1 < i.1)
    let k := i.1 - t
    let a_k : Fin (2 * g) := ⟨k - 1, by omega⟩
    let β := θ i - θ a_k + 3 * ((t + 1 : ℕ) : ℝ) * δ
    ∀ m ≥ N₀, ‖projOfSet (fr m).v (headSet g k) v‖ ≤
      ‖projOfSet (fr (m + 1)).v (headSet g k) v‖ +
        ((∑ r ∈ midSet, Cfun r) + ‖v‖) * (Real.exp β) ^ m := by
  intro midSet k a_k β m hm
  have hv_split : v = projOfSet (fr (m + 1)).v (headSet g k) v +
      projOfSet (fr (m + 1)).v (tailSet g k) v := by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin (2 * g)) →L[ℝ] _ ↦ f v)
      (projOfSet_head_add_tail (fr (m + 1)) k)
    simpa only [add_apply, id_apply] using this.symm
  have htri1 : ‖projOfSet (fr m).v (headSet g k) v‖ ≤
      ‖projOfSet (fr (m + 1)).v (headSet g k) v‖ +
        ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g k) v)‖ := by
    conv_lhs => rw [hv_split]
    rw [map_add]
    exact (norm_add_le _ _).trans
      (add_le_add (projOfSet_norm_le_self (fr m) (headSet g k) _) le_rfl)
  have htail_split : tailSet g k = midSet ∪ tailSet g i.1 := by
    ext r
    simp only [tailSet, midSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have htail_disj : Disjoint midSet (tailSet g i.1) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [midSet, tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    omega
  have hP_split : projOfSet (fr (m + 1)).v (tailSet g k) v =
      (∑ r ∈ midSet, projOfSet (fr (m + 1)).v {r} v) +
        projOfSet (fr (m + 1)).v (tailSet g i.1) v := by
    rw [htail_split, projOfSet_union (fr (m + 1)).v htail_disj, add_apply]
    congr 1
    simp only [projOfSet_apply, Finset.sum_singleton]
  obtain ⟨hB, hd⟩ := hN₀ m hm
  have h_mid_bd : ∀ r ∈ midSet,
      ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v {r} v)‖ ≤
        Cfun r * Real.exp (β * (m : ℝ)) := by
    intro r hr
    have hr_mem := (Finset.mem_filter.mp hr).2
    have hidem_r : projOfSet (fr (m + 1)).v {r} (projOfSet (fr (m + 1)).v {r} v) =
        projOfSet (fr (m + 1)).v {r} v := by
      have hc := projOfSet_comp (fr (m + 1)).hv_ortho {r} {r}
      rw [Finset.inter_self] at hc
      exact congrArg (fun f : EuclideanSpace ℝ (Fin (2 * g)) →L[ℝ] _ ↦ f v) hc
    have hcomp_bd : ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v {r} v)‖ ≤
        ‖projOfSet (fr m).v (headSet g k) ∘L projOfSet (fr (m + 1)).v {r}‖ *
          ‖projOfSet (fr (m + 1)).v {r} v‖ := by
      conv_lhs => rw [← hidem_r]
      exact le_opNorm (projOfSet (fr m).v (headSet g k) ∘L projOfSet (fr (m + 1)).v {r}) _
    have hop : ‖projOfSet (fr m).v (headSet g k) ∘L projOfSet (fr (m + 1)).v {r}‖ ≤
        Real.exp ((θ r - θ a_k + 3 * δ) * (m : ℝ)) := by
      have h1 := norm_projOfSet_comp_le_fwd (hA m) (hA (m + 1)) (fr m) (fr (m + 1))
        (S₁ := headSet g k) (S₂ := {r})
        ((fr m).hd_pos a_k) ((fr (m + 1)).hd_pos r).le
        (fun j hj ↦ (fr m).hd_anti (show j ≤ a_k by
          simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          change j.1 ≤ k - 1; omega))
        (fun j hj ↦ by rw [Finset.mem_singleton.mp hj])
      exact h1.trans (exp_ratio_bound hB ((fr (m + 1)).hd_pos r).le (hd r).2.2.2 (hd a_k).1)
    have hPr_le : ‖projOfSet (fr (m + 1)).v {r} v‖ ≤
        ‖projOfSet (fr (m + 1)).v (headSet g (r.1 + 1)) v‖ :=
      projOfSet_norm_le_of_subset (fr (m + 1)).hv_ortho (by
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega) v
    have hQr_bd := hCfun_bd r hr (m + 1) (by omega)
    have hα_neg : θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ ≤ 0 := by
      have hgr : gap ≤ θ r - θ i := hgap_le r i (by change r.1 < i.1; omega)
      have hgd : 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ ≤ gap / 2 := by
        have := hδ_gap (i.1 - r.1 - 1) (by omega)
        have heq : i.1 - r.1 - 1 + 1 = i.1 - r.1 := by omega
        rwa [heq] at this
      linarith
    have hQr_m : ‖projOfSet (fr (m + 1)).v (headSet g (r.1 + 1)) v‖ ≤
        Cfun r * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (m : ℝ)) := by
      refine hQr_bd.trans (mul_le_mul_of_nonneg_left ?_ (hCfun_nn r hr))
      refine Real.exp_le_exp.mpr ?_
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact mul_le_mul_of_nonpos_left hm_le hα_neg
    have hprod := mul_le_mul hop (hPr_le.trans hQr_m) (norm_nonneg _) (Real.exp_pos _).le
    refine hcomp_bd.trans (hprod.trans ?_)
    have hmul_eq : Real.exp ((θ r - θ a_k + 3 * δ) * (m : ℝ)) *
        (Cfun r * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (m : ℝ))) =
        Cfun r * Real.exp ((θ i - θ a_k +
          3 * ((i.1 - r.1 + 1 : ℕ) : ℝ) * δ) * (m : ℝ)) := by
      rw [← mul_assoc, mul_comm _ (Cfun r), mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hmul_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hCfun_nn r hr)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg m)
    have hle_nat : ((i.1 - r.1 + 1 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i.1 - r.1 + 1 ≤ t + 1 by omega)
    dsimp only [β]
    have h3 : 3 * ((i.1 - r.1 + 1 : ℕ) : ℝ) * δ ≤ 3 * ((t + 1 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_nat (by norm_num)) hδ_pos.le
    linarith
  have h_tail_bd : ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g i.1) v)‖ ≤
      ‖v‖ * Real.exp (β * (m : ℝ)) := by
    have h1 := norm_projOfSet_comp_le_fwd (hA m) (hA (m + 1)) (fr m) (fr (m + 1))
      (S₁ := headSet g k) (S₂ := tailSet g i.1)
      ((fr m).hd_pos a_k) ((fr (m + 1)).hd_pos i).le
      (fun j hj ↦ (fr m).hd_anti (show j ≤ a_k by
        simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        change j.1 ≤ k - 1; omega))
      (fun j hj ↦ (fr (m + 1)).hd_anti (show i ≤ j by
        simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj))
    have hop : ‖projOfSet (fr m).v (headSet g k) ∘L projOfSet (fr (m + 1)).v (tailSet g i.1)‖ ≤
        Real.exp (β * (m : ℝ)) := by
      refine (h1.trans (exp_ratio_bound hB ((fr (m + 1)).hd_pos i).le
        (hd i).2.2.2 (hd a_k).1)).trans (Real.exp_le_exp.mpr ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg m)
      have h1t : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
      dsimp only [β]
      nlinarith
    calc ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g i.1) v)‖
        ≤ ‖projOfSet (fr m).v (headSet g k) ∘L projOfSet (fr (m + 1)).v (tailSet g i.1)‖ * ‖v‖ :=
          le_opNorm
            (projOfSet (fr m).v (headSet g k) ∘L projOfSet (fr (m + 1)).v (tailSet g i.1)) v
      _ ≤ Real.exp (β * (m : ℝ)) * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ = ‖v‖ * Real.exp (β * (m : ℝ)) := mul_comm _ _
  have hP_bd : ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g k) v)‖ ≤
      ((∑ r ∈ midSet, Cfun r) + ‖v‖) * Real.exp (β * (m : ℝ)) := by
    rw [hP_split, map_add, map_sum]
    calc ‖(∑ r ∈ midSet, projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v {r} v)) +
            projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g i.1) v)‖
        ≤ ‖∑ r ∈ midSet, projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v {r} v)‖ +
            ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g i.1) v)‖ :=
          norm_add_le _ _
      _ ≤ (∑ r ∈ midSet, ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v {r} v)‖) +
            ‖projOfSet (fr m).v (headSet g k) (projOfSet (fr (m + 1)).v (tailSet g i.1) v)‖ :=
          add_le_add (norm_sum_le _ _) le_rfl
      _ ≤ (∑ r ∈ midSet, Cfun r * Real.exp (β * (m : ℝ))) +
            ‖v‖ * Real.exp (β * (m : ℝ)) :=
          add_le_add (Finset.sum_le_sum h_mid_bd) h_tail_bd
      _ = ((∑ r ∈ midSet, Cfun r) + ‖v‖) * Real.exp (β * (m : ℝ)) := by
          rw [← Finset.sum_mul]; ring
  rw [← Real.exp_nat_mul, mul_comm (m : ℝ) β]
  exact htri1.trans (add_le_add le_rfl hP_bd)

private lemma upper_bound_Q_decay {g : ℕ}
    {A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : ∀ n, IsSympMat g (A n)) (fr : ∀ n, SympFrame (A n))
    {θ : Fin (2 * g) → ℝ} {gap δ : ℝ} {N₀ : ℕ}
    (hgap_pos : 0 < gap) (hδ_pos : 0 < δ)
    (hgap_le : ∀ a b : Fin (2 * g), a < b → gap ≤ θ a - θ b)
    (hδ_gap : ∀ t : ℕ, t ≤ 2 * g → 3 * ((t + 1 : ℕ) : ℝ) * δ ≤ gap / 2)
    (hN₀ : HasLogExpBounds A fr θ δ N₀)
    {i : Fin (2 * g)} {v : EuclideanSpace ℝ (Fin (2 * g))}
    (hQ_zero : ∀ k ≤ i.1, Tendsto (fun m : ℕ ↦ ‖projOfSet (fr m).v (headSet g k) v‖) atTop (𝓝 0)) :
    ∀ t : ℕ, t < i.1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ N₀,
        ‖projOfSet (fr n).v (headSet g (i.1 - t)) v‖ ≤
          C * Real.exp ((θ i - θ ⟨i.1 - t - 1, by omega⟩ +
            3 * ((t + 1 : ℕ) : ℝ) * δ) * (n : ℝ)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    let k : ℕ := i.1 - t
    let a_k : Fin (2 * g) := ⟨k - 1, by omega⟩
    let β : ℝ := θ i - θ a_k + 3 * ((t + 1 : ℕ) : ℝ) * δ
    have hβ_neg : β ≤ -gap / 2 := by
      have hg1 : gap ≤ θ a_k - θ i := hgap_le a_k i (by change k - 1 < i.1; omega)
      have hg2 : 3 * ((t + 1 : ℕ) : ℝ) * δ ≤ gap / 2 := hδ_gap t (by omega)
      dsimp only [β]; linarith
    let midSet : Finset (Fin (2 * g)) := Finset.univ.filter fun r ↦ k ≤ r.1 ∧ r.1 < i.1
    have hmid_ih : ∀ r ∈ midSet, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≥ N₀,
        ‖projOfSet (fr m).v (headSet g (r.1 + 1)) v‖ ≤
          C * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (m : ℝ)) := by
      intro r hr
      simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      let t' : ℕ := i.1 - (r.1 + 1)
      obtain ⟨C, hC0, hCbd⟩ := ih t' (by omega) (by omega)
      refine ⟨C, hC0, fun m hm ↦ ?_⟩
      have heq1 : i.1 - t' = r.1 + 1 := by omega
      have heq2 : (⟨i.1 - t' - 1, by omega⟩ : Fin (2 * g)) = r := by ext; dsimp; omega
      have heq3 : t' + 1 = i.1 - r.1 := by omega
      have h := hCbd m hm
      rw [heq2, heq1, heq3] at h
      exact h
    let Cfun : Fin (2 * g) → ℝ := fun r ↦
      if hr : r ∈ midSet then (hmid_ih r hr).choose else 0
    have hCfun_nn : ∀ r ∈ midSet, 0 ≤ Cfun r := fun r hr ↦ by
      simp only [Cfun, hr, ↓reduceDIte]; exact (hmid_ih r hr).choose_spec.1
    have hCfun_bd : ∀ r ∈ midSet, ∀ m ≥ N₀,
        ‖projOfSet (fr m).v (headSet g (r.1 + 1)) v‖ ≤
          Cfun r * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (m : ℝ)) := by
      intro r hr m hm
      simp only [Cfun, hr, ↓reduceDIte]
      exact (hmid_ih r hr).choose_spec.2 m hm
    let C_tot : ℝ := (∑ r ∈ midSet, Cfun r) + ‖v‖
    have hCtot_nn : 0 ≤ C_tot := add_nonneg (Finset.sum_nonneg hCfun_nn) (norm_nonneg _)
    have hstep_Q :=
      upper_bound_Q_decay_step hA fr hgap_pos hδ_pos hgap_le hδ_gap hN₀ ht hCfun_nn hCfun_bd
    have hres := le_geom_of_step_le hCtot_nn (Real.exp_pos β).le
      (Real.exp_lt_one_iff.mpr (by linarith)) (hQ_zero k (Nat.sub_le _ _)) hstep_Q
    refine ⟨C_tot / (1 - Real.exp β),
      div_nonneg hCtot_nn (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))), ?_⟩
    intro n hn
    have h := hres n hn
    rwa [← Real.exp_nat_mul, mul_comm (n : ℝ) β] at h

private lemma upper_bound_oseledets {g : ℕ}
    {A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : ∀ n, IsSympMat g (A n)) (fr : ∀ n, SympFrame (A n))
    {θ : Fin (2 * g) → ℝ} {gap : ℝ} (hgap_pos : 0 < gap)
    (hgap_le : ∀ a b : Fin (2 * g), a < b → gap ≤ θ a - θ b)
    (hsv : ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦ Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ))
        atTop (𝓝 (θ i)))
    (hstep : Tendsto (fun n : ℕ ↦
      Real.log ‖(euclidOp g (A (n + 1) * sympMatInv (A n))).toContinuousLinearMap‖ / (n : ℝ))
      atTop (𝓝 0))
    {i : Fin (2 * g)} {v : EuclideanSpace ℝ (Fin (2 * g))}
    (hAv_pos : ∀ n, 0 < ‖euclidOp g (A n) v‖)
    (hQ_zero : ∀ k ≤ i.1, Tendsto (fun m : ℕ ↦ ‖projOfSet (fr m).v (headSet g k) v‖) atTop (𝓝 0))
    {b : ℝ} (hb : θ i < b) :
    ∀ᶠ n : ℕ in atTop, Real.log ‖euclidOp g (A n) v‖ / (n : ℝ) < b := by
  let ε := b - θ i
  have hε : 0 < ε := sub_pos.mpr hb
  let δ := min (ε / (2 * (3 * (2 * g : ℝ) + 1))) (gap / (6 * ((2 * g + 1 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (div_pos hgap_pos (by positivity))
  have hδ_eps : (3 * (2 * g : ℝ) + 1) * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (3 * (2 * g : ℝ) + 1)) := min_le_left _ _
    have hpos : 0 < 3 * (2 * g : ℝ) + 1 := by positivity
    calc (3 * (2 * g : ℝ) + 1) * δ
        ≤ (3 * (2 * g : ℝ) + 1) * (ε / (2 * (3 * (2 * g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ε / 2 := by field_simp [hpos.ne']
  have hδ_gap : ∀ t : ℕ, t ≤ 2 * g → 3 * ((t + 1 : ℕ) : ℝ) * δ ≤ gap / 2 := by
    intro t ht
    have h1 : δ ≤ gap / (6 * ((2 * g + 1 : ℕ) : ℝ)) := min_le_right _ _
    have ht_le : ((t + 1 : ℕ) : ℝ) ≤ ((2 * g + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ ht
    have hpos : 0 < ((2 * g + 1 : ℕ) : ℝ) := by positivity
    calc 3 * ((t + 1 : ℕ) : ℝ) * δ
        ≤ 3 * ((2 * g + 1 : ℕ) : ℝ) * (gap / (6 * ((2 * g + 1 : ℕ) : ℝ))) :=
          mul_le_mul (by linarith) h1 hδ_pos.le (by positivity)
      _ = gap / 2 := by field_simp [hpos.ne']; ring
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := eventually_log_exp_bounds hA fr hsv hstep hδ_pos
  have hQ_decay := upper_bound_Q_decay hA fr hgap_pos hδ_pos hgap_le hδ_gap hN₀ hQ_zero
  let lowSet : Finset (Fin (2 * g)) := Finset.univ.filter fun r ↦ r.1 < i.1
  have hlow_ex : ∀ r ∈ lowSet, ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ N₀,
      ‖projOfSet (fr n).v (headSet g (r.1 + 1)) v‖ ≤
        C * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (n : ℝ)) := by
    intro r hr
    have hri : r.1 < i.1 := (Finset.mem_filter.mp hr).2
    let t : ℕ := i.1 - (r.1 + 1)
    obtain ⟨C, hC0, hCbd⟩ := hQ_decay t (by omega)
    refine ⟨C, hC0, fun n hn ↦ ?_⟩
    have heq1 : i.1 - t = r.1 + 1 := by omega
    have heq2 : (⟨i.1 - t - 1, by omega⟩ : Fin (2 * g)) = r := by ext; dsimp; omega
    have heq3 : t + 1 = i.1 - r.1 := by omega
    have h := hCbd n hn
    rw [heq2, heq1, heq3] at h
    exact h
  let Clow : Fin (2 * g) → ℝ := fun r ↦
    if hr : r ∈ lowSet then (hlow_ex r hr).choose else 0
  have hClow_nn : ∀ r ∈ lowSet, 0 ≤ Clow r := fun r hr ↦ by
    simp only [Clow, hr, ↓reduceDIte]; exact (hlow_ex r hr).choose_spec.1
  have hClow_bd : ∀ r ∈ lowSet, ∀ n ≥ N₀,
      ‖projOfSet (fr n).v (headSet g (r.1 + 1)) v‖ ≤
        Clow r * Real.exp ((θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (n : ℝ)) := by
    intro r hr n hn
    simp only [Clow, hr, ↓reduceDIte]; exact (hlow_ex r hr).choose_spec.2 n hn
  let rate : ℝ := θ i + (3 * (2 * g : ℝ) + 1) * δ
  let Msq : ℝ := (∑ r ∈ lowSet, Clow r ^ 2) + ‖v‖ ^ 2
  have hMsq_nn : 0 ≤ Msq := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  let M : ℝ := max 1 (Real.sqrt Msq)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_bd : ∀ n ≥ N₀, ‖euclidOp g (A n) v‖ ≤ M * Real.exp (rate * (n : ℝ)) := by
    intro n hn
    obtain ⟨_, hd⟩ := hN₀ n hn
    have hsq : ‖euclidOp g (A n) v‖ ^ 2 ≤ Msq * (Real.exp (rate * (n : ℝ))) ^ 2 := by
      rw [norm_sq_euclidOp_eq_sum (fr n)]
      have hpart : (Finset.univ : Finset (Fin (2 * g))) = lowSet ∪ tailSet g i.1 := by
        ext r; simp only [lowSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, true_iff]; omega
      have hdisj : Disjoint lowSet (tailSet g i.1) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [lowSet, tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        omega
      rw [hpart, Finset.sum_union hdisj]
      have h1 : ∑ r ∈ lowSet, ((fr n).d r * ⟪(fr n).v r, v⟫_ℝ) ^ 2 ≤
          (∑ r ∈ lowSet, Clow r ^ 2) * (Real.exp (rate * (n : ℝ))) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hri : r.1 < i.1 := (Finset.mem_filter.mp hr).2
        have habs : |⟪(fr n).v r, v⟫_ℝ| ≤ ‖projOfSet (fr n).v (headSet g (r.1 + 1)) v‖ := by
          have hnorm_r : ‖projOfSet (fr n).v {r} v‖ = |⟪(fr n).v r, v⟫_ℝ| := by
            have hsq_r := projOfSet_norm_sq (fr n).hv_ortho {r} v
            rw [Finset.sum_singleton] at hsq_r
            have : ‖projOfSet (fr n).v {r} v‖ ^ 2 = |⟪(fr n).v r, v⟫_ℝ| ^ 2 := by
              rw [hsq_r, sq_abs]
            exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp this
          rw [← hnorm_r]
          exact projOfSet_norm_le_of_subset (fr n).hv_ortho (by
            intro x hx; rw [Finset.mem_singleton.mp hx]
            simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega) v
        have hterm : (fr n).d r * |⟪(fr n).v r, v⟫_ℝ| ≤
            Clow r * Real.exp (rate * (n : ℝ)) := by
          have hprod := mul_le_mul (hd r).2.1 (habs.trans (hClow_bd r hr n hn))
            (abs_nonneg _) (Real.exp_pos _).le
          refine hprod.trans ?_
          rw [← mul_assoc, mul_comm (Real.exp _) (Clow r), mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hClow_nn r hr)
          have hle_c : ((i.1 - r.1 : ℕ) : ℝ) ≤ (2 * g : ℝ) := by
            exact_mod_cast (show i.1 - r.1 ≤ 2 * g by omega)
          calc (θ r + δ) * (n : ℝ) +
                (θ i - θ r + 3 * ((i.1 - r.1 : ℕ) : ℝ) * δ) * (n : ℝ)
              = (θ i + (3 * ((i.1 - r.1 : ℕ) : ℝ) + 1) * δ) * (n : ℝ) := by ring
            _ ≤ rate * (n : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
                dsimp only [rate]; nlinarith
        calc ((fr n).d r * ⟪(fr n).v r, v⟫_ℝ) ^ 2
            = ((fr n).d r * |⟪(fr n).v r, v⟫_ℝ|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
          _ ≤ (Clow r * Real.exp (rate * (n : ℝ))) ^ 2 :=
              (sq_le_sq₀ (mul_nonneg ((fr n).hd_pos r).le (abs_nonneg _))
                (mul_nonneg (hClow_nn r hr) (Real.exp_pos _).le)).mpr hterm
          _ = Clow r ^ 2 * (Real.exp (rate * (n : ℝ))) ^ 2 := mul_pow _ _ 2
      have h2 : ∑ r ∈ tailSet g i.1, ((fr n).d r * ⟪(fr n).v r, v⟫_ℝ) ^ 2 ≤
          ‖v‖ ^ 2 * (Real.exp (rate * (n : ℝ))) ^ 2 := by
        have hdi : (fr n).d i ≤ Real.exp (rate * (n : ℝ)) := by
          refine (hd i).2.1.trans (Real.exp_le_exp.mpr ?_)
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
          dsimp only [rate]; nlinarith
        have hsum_v : ∑ r ∈ tailSet g i.1, ⟪(fr n).v r, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [← projOfSet_norm_sq (fr n).hv_ortho]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
            (projOfSet_norm_le_self (fr n) (tailSet g i.1) v)
        calc ∑ r ∈ tailSet g i.1, ((fr n).d r * ⟪(fr n).v r, v⟫_ℝ) ^ 2
            ≤ ∑ r ∈ tailSet g i.1, ((fr n).d i) ^ 2 * ⟪(fr n).v r, v⟫_ℝ ^ 2 := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              rw [mul_pow]
              have hle : (fr n).d r ≤ (fr n).d i := (fr n).hd_anti (show i ≤ r by
                simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact hr)
              exact mul_le_mul_of_nonneg_right
                ((sq_le_sq₀ ((fr n).hd_pos r).le ((fr n).hd_pos i).le).mpr hle) (sq_nonneg _)
          _ = ((fr n).d i) ^ 2 * ∑ r ∈ tailSet g i.1, ⟪(fr n).v r, v⟫_ℝ ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ (Real.exp (rate * (n : ℝ))) ^ 2 * ‖v‖ ^ 2 :=
              mul_le_mul ((sq_le_sq₀ ((fr n).hd_pos i).le (Real.exp_pos _).le).mpr hdi)
                hsum_v (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
          _ = ‖v‖ ^ 2 * (Real.exp (rate * (n : ℝ))) ^ 2 := mul_comm _ _
      dsimp only [Msq]; linarith
    have hsq2 : ‖euclidOp g (A n) v‖ ≤ Real.sqrt Msq * Real.exp (rate * (n : ℝ)) := by
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hMsq_nn,
        Real.sqrt_sq (Real.exp_pos _).le] at this
      exact this
    exact hsq2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hrate_lt : rate < b := by dsimp only [rate, ε] at hδ_eps ⊢; linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦ Real.log M / (n : ℝ) + rate) atTop (𝓝 (0 + rate)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at hlim_rhs
  filter_upwards [eventually_ge_atTop N₀, (tendsto_order.mp hlim_rhs).2 b hrate_lt]
    with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log (hAv_pos n) (hnorm_bd n hn)
  rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv : Real.log ‖euclidOp g (A n) v‖ / (n : ℝ) ≤ Real.log M / (n : ℝ) + rate := by
    calc Real.log ‖euclidOp g (A n) v‖ / (n : ℝ)
        ≤ (Real.log M + rate * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = Real.log M / (n : ℝ) + rate := by
          rw [add_div, mul_div_cancel_right₀ rate hn_pos.ne']
  exact lt_of_le_of_lt hdiv hlt

/-- **Deterministic Symplectic Raghunathan Oseledets Filtration**:
for any symplectic sequence `A : ℕ → Sp(2g, ℝ)` (`1 ≤ g`) with strictly decreasing singular-value
growth rates `n⁻¹ * log σ_i(A n) → θ i` and subexponential one-step increments
`n⁻¹ * log ‖A (n + 1) * A n⁻¹‖ → 0`, there exists a complete decreasing flag
`F : Fin (2 * g + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g)))` with
`Module.finrank ℝ (F k) = 2 * g - k` and exact exponential growth rate `θ i` on every stratum
`F i.castSucc \ F i.succ`. -/
theorem exists_forward_oseledets_filtration {g : ℕ} (hg : 1 ≤ g)
    (A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (hA : ∀ n, IsSympMat g (A n))
    (θ : Fin (2 * g) → ℝ) (hθ_anti : StrictAnti θ)
    (hsv : ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦ Real.log ((euclidOp g (A n)).singularValues i) / (n : ℝ))
        atTop (𝓝 (θ i)))
    (hstep : Tendsto (fun n : ℕ ↦
      Real.log ‖(euclidOp g (A (n + 1) * sympMatInv (A n))).toContinuousLinearMap‖ / (n : ℝ))
      atTop (𝓝 0)) :
    ∃ F : Fin (2 * g + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g))),
      F 0 = ⊤ ∧ F (Fin.last (2 * g)) = ⊥ ∧ Antitone F ∧
      (∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1) ∧
      (∀ (i : Fin (2 * g)) (v : EuclideanSpace ℝ (Fin (2 * g))),
        v ∈ F i.castSucc → v ∉ F i.succ →
        Tendsto (fun n : ℕ ↦ Real.log ‖euclidOp g (A n) v‖ / (n : ℝ))
          atTop (𝓝 (θ i))) := by
  let E := EuclideanSpace ℝ (Fin (2 * g))
  let fr : ∀ n, SympFrame (A n) := fun n ↦ mkSympFrame (hA n)
  let Ptail : ℕ → ℕ → (E →L[ℝ] E) := fun n k ↦ projOfSet (fr n).v (tailSet g k)
  obtain ⟨gap, hgap_pos, hgap_le⟩ := exists_gap_of_strictAnti hg hθ_anti
  have hlim_ex : ∀ k : Fin (2 * g + 1),
      ∃ L : E →L[ℝ] E, Tendsto (fun n ↦ Ptail n k.1) atTop (𝓝 L) :=
    fun k ↦ cauchySeq_tendsto_of_complete
      (cauchySeq_projTail hA fr hgap_pos hgap_le hsv hstep k)
  let Pinf : Fin (2 * g + 1) → (E →L[ℝ] E) := fun k ↦ (hlim_ex k).choose
  have hP_tendsto : ∀ k : Fin (2 * g + 1), Tendsto (fun n ↦ Ptail n k.1) atTop (𝓝 (Pinf k)) :=
    fun k ↦ (hlim_ex k).choose_spec
  have hP_idem : ∀ k : Fin (2 * g + 1), Pinf k ∘L Pinf k = Pinf k := by
    intro k
    have hcomp : Tendsto (fun n ↦ Ptail n k.1 ∘L Ptail n k.1) atTop (𝓝 (Pinf k ∘L Pinf k)) :=
      (ContinuousLinearMap.compL ℝ E E E).continuous₂.tendsto (Pinf k, Pinf k) |>.comp
        ((hP_tendsto k).prodMk_nhds (hP_tendsto k))
    have heq : (fun n ↦ Ptail n k.1 ∘L Ptail n k.1) = (fun n ↦ Ptail n k.1) := by
      funext n; dsimp only [Ptail]; rw [projOfSet_comp (fr n).hv_ortho, Finset.inter_self]
    rw [heq] at hcomp; exact tendsto_nhds_unique hcomp (hP_tendsto k)
  have hP_sym : ∀ k : Fin (2 * g + 1), ∀ x y : E, ⟪Pinf k x, y⟫_ℝ = ⟪x, Pinf k y⟫_ℝ := by
    intro k x y
    have hL : Tendsto (fun n ↦ ⟪Ptail n k.1 x, y⟫_ℝ) atTop (𝓝 ⟪Pinf k x, y⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ E x).continuous.tendsto (Pinf k)).comp
        (hP_tendsto k)).inner tendsto_const_nhds
    have hR : Tendsto (fun n ↦ ⟪x, Ptail n k.1 y⟫_ℝ) atTop (𝓝 ⟪x, Pinf k y⟫_ℝ) :=
      tendsto_const_nhds.inner
        (((ContinuousLinearMap.apply ℝ E y).continuous.tendsto (Pinf k)).comp (hP_tendsto k))
    have heq : (fun n ↦ ⟪Ptail n k.1 x, y⟫_ℝ) = (fun n ↦ ⟪x, Ptail n k.1 y⟫_ℝ) :=
      funext fun n ↦ projOfSet_symm (fr n).v (tailSet g k.1) x y
    rw [heq] at hL; exact tendsto_nhds_unique hL hR
  have hP_nest : ∀ k₁ k₂ : Fin (2 * g + 1), k₁ ≤ k₂ → Pinf k₁ ∘L Pinf k₂ = Pinf k₂ := by
    intro k₁ k₂ hle
    have hcomp : Tendsto (fun n ↦ Ptail n k₁.1 ∘L Ptail n k₂.1) atTop (𝓝 (Pinf k₁ ∘L Pinf k₂)) :=
      (ContinuousLinearMap.compL ℝ E E E).continuous₂.tendsto (Pinf k₁, Pinf k₂) |>.comp
        ((hP_tendsto k₁).prodMk_nhds (hP_tendsto k₂))
    have heq : (fun n ↦ Ptail n k₁.1 ∘L Ptail n k₂.1) = (fun n ↦ Ptail n k₂.1) := by
      funext n; dsimp only [Ptail]
      rw [projOfSet_comp (fr n).hv_ortho, Finset.inter_eq_right.mpr (tailSet_subset_tailSet hle)]
    rw [heq] at hcomp; exact tendsto_nhds_unique hcomp (hP_tendsto k₂)
  have hP_zero : Pinf 0 = ContinuousLinearMap.id ℝ E := by
    have hconst : (fun n ↦ Ptail n (0 : Fin (2 * g + 1)).1) =
        fun _ ↦ ContinuousLinearMap.id ℝ E := by
      funext n; refine ContinuousLinearMap.ext fun x ↦ ?_
      have hts : tailSet g 0 = Finset.univ := by ext i; simp [tailSet]
      change projOfSet (fr n).v (tailSet g 0) x = x; rw [hts]; exact (fr n).hv_span x
    have h := hP_tendsto 0; rw [hconst] at h; exact tendsto_nhds_unique h tendsto_const_nhds
  have hP_last : Pinf (Fin.last (2 * g)) = 0 := by
    have hconst : (fun n ↦ Ptail n (Fin.last (2 * g)).1) = fun _ ↦ 0 := by
      funext n; have hts : tailSet g (2 * g) = ∅ := by ext i; simp [tailSet]
      change projOfSet (fr n).v (tailSet g (2 * g)) = 0; rw [hts]; simp [projOfSet]
    have h := hP_tendsto (Fin.last (2 * g)); rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let F : Fin (2 * g + 1) → Submodule ℝ E := fun k ↦ LinearMap.range (Pinf k).toLinearMap
  have hmem_F : ∀ (k : Fin (2 * g + 1)) (v : E), v ∈ F k ↔ Pinf k v = v := by
    intro k v; constructor
    · rintro ⟨x, rfl⟩; exact congrArg (fun f : E →L[ℝ] E ↦ f x) (hP_idem k)
    · intro hv; exact ⟨v, hv⟩
  have hF_anti : Antitone F := by
    intro k₁ k₂ hle v hv
    rw [hmem_F] at hv ⊢
    calc Pinf k₁ v = Pinf k₁ (Pinf k₂ v) := by rw [hv]
      _ = (Pinf k₁ ∘L Pinf k₂) v := rfl
      _ = Pinf k₂ v := by rw [hP_nest k₁ k₂ hle]
      _ = v := hv
  have hF_dim : ∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1 := by
    intro k
    have htr_lim : Tendsto
        (fun n ↦ ∑ i : Fin (2 * g), ⟪euclidBasis g i, Ptail n k.1 (euclidBasis g i)⟫_ℝ)
        atTop (𝓝 (∑ i : Fin (2 * g), ⟪euclidBasis g i, Pinf k (euclidBasis g i)⟫_ℝ)) := by
      let f : Fin (2 * g) → ℕ → ℝ := fun i n ↦ ⟪euclidBasis g i, Ptail n k.1 (euclidBasis g i)⟫_ℝ
      let c : Fin (2 * g) → ℝ := fun i ↦ ⟪euclidBasis g i, Pinf k (euclidBasis g i)⟫_ℝ
      have hf : ∀ i, Tendsto (f i) atTop (𝓝 (c i)) := fun i ↦
        tendsto_const_nhds.inner
          (((ContinuousLinearMap.apply ℝ E (euclidBasis g i)).continuous.tendsto (Pinf k)).comp
            (hP_tendsto k))
      suffices ∀ s : Finset (Fin (2 * g)),
          Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, c i)) from this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => simp only [Finset.sum_cons]; exact (hf a).add ih
    have htr_const : ∀ n,
        ∑ i : Fin (2 * g), ⟪euclidBasis g i, Ptail n k.1 (euclidBasis g i)⟫_ℝ =
          ((2 * g - k.1 : ℕ) : ℝ) := by
      intro n; rw [projOfSet_trace (fr n).hv_ortho, card_tailSet g k.1]
    have heq_tr : ∑ i : Fin (2 * g), ⟪euclidBasis g i, Pinf k (euclidBasis g i)⟫_ℝ =
        ((2 * g - k.1 : ℕ) : ℝ) := by
      simp_rw [htr_const] at htr_lim; exact tendsto_nhds_unique htr_lim tendsto_const_nhds
    rw [trace_eq_finrank_range_of_symm_idem (hP_sym k) (hP_idem k)] at heq_tr
    exact Nat.cast_injective heq_tr
  refine ⟨F, ?_, ?_, hF_anti, hF_dim, ?_⟩
  · ext v; simp [hmem_F, hP_zero]
  · ext v; simp only [hmem_F, hP_last, zero_apply, Submodule.mem_bot, eq_comm]
  intro i v hvin hvout
  have hv_ne : v ≠ 0 := fun h0 ↦ hvout (h0 ▸ Submodule.zero_mem _)
  have hQ_tendsto : ∀ (k : Fin (2 * g + 1)),
      Tendsto (fun n ↦ projOfSet (fr n).v (headSet g k.1) v) atTop (𝓝 (v - Pinf k v)) := by
    intro k
    have h1 := ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto (Pinf k)).comp (hP_tendsto k)
    refine (tendsto_const_nhds.sub h1).congr fun n ↦ ?_
    have hq := eq_sub_of_add_eq (projOfSet_head_add_tail (fr n) k.1)
    rw [hq]; simp [Ptail]
  have hAv_pos : ∀ n, 0 < ‖euclidOp g (A n) v‖ := by
    intro n
    refine norm_pos_iff.mpr fun h0 ↦ hv_ne ?_
    have h1 := congrArg (euclidOp g (sympMatInv (A n))) h0
    rw [map_zero, ← LinearMap.comp_apply, ← euclidOp_mul, sympMatInv_mul (hA n),
      euclidOp_one, LinearMap.id_apply] at h1
    exact h1
  have hsub_ne : v - Pinf i.succ v ≠ 0 := fun h0 ↦
    hvout ((hmem_F i.succ v).mpr (sub_eq_zero.mp h0).symm)
  have hQ_zero : ∀ k ≤ i.1,
      Tendsto (fun m : ℕ ↦ ‖projOfSet (fr m).v (headSet g k) v‖) atTop (𝓝 0) := by
    intro k hk
    let kFin : Fin (2 * g + 1) := ⟨k, by omega⟩
    have hfix : Pinf kFin v = v :=
      (hmem_F kFin v).mp (hF_anti (show kFin ≤ i.castSucc from hk) hvin)
    simpa [hfix] using (hQ_tendsto kFin).norm
  exact tendsto_order.mpr
    ⟨fun _ ha ↦ lower_bound_oseledets fr hsv i v _ hsub_ne (hQ_tendsto i.succ) ha,
     fun _ hb ↦ upper_bound_oseledets hA fr hgap_pos hgap_le hsv hstep hAv_pos hQ_zero hb⟩

end SymplecticRaghunathan

end Dynamics
