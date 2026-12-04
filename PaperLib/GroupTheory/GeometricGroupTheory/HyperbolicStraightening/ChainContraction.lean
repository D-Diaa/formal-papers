module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphOneChain

/-!
# Rational $0$-Chain Markov Operators, Doeblin $\ell^1$-Contraction, and $1$-Chain Expectations

This module develops finitely supported rational $0$-chain operators (`V →₀ ℚ`), uniform finite-set
probability $0$-chains (`SimpleGraph.unifZeroChain`), Markov kernel pushforwards on $0$-chains
(`SimpleGraph.pushZeroChain`) and $1$-chains (`SimpleGraph.pushOneChain`), graph-isomorphism
pushforwards (`SimpleGraph.Iso.mapZeroChain`), elementary finite geometric and
arithmetico-geometric series bounds (`SimpleGraph.sum_pow_le_inv_one_sub`,
`SimpleGraph.sum_succ_mul_pow_le_inv_sq_one_sub`), and the multivariate Doeblin $\ell^1$
contraction theorem (`SimpleGraph.zeroChainL1Norm_pushZeroChain_le_one_sub`) for augmentation-zero
rational $0$-chains sharing a common positive-weight target vertex.

## Main declarations

- `SimpleGraph.sum_pow_le_inv_one_sub`, `SimpleGraph.sum_succ_mul_pow_le_inv_sq_one_sub`:
  elementary finite partial-sum bounds $\sum_{k < n} r^k \le (1 - r)^{-1}$ and
  $\sum_{k < n} (k + 1) r^k \le (1 - r)^{-2}$ for $0 \le r < 1$.
- `SimpleGraph.zeroChainL1Norm_sub_le`, `SimpleGraph.zeroChainL1Norm_smul`,
  `SimpleGraph.zeroChainL1Norm_sum_le`, `SimpleGraph.zeroChainL1Norm_eq_augmentation_of_nonneg`:
  $\ell^1$ seminorm calculus on finitely supported rational $0$-chains.
- `SimpleGraph.Iso.mapZeroChain`, `SimpleGraph.RatOneChain.boundary_mapIso`:
  graph-isomorphism pushforward on rational $0$-chains and compatibility with
  `SimpleGraph.RatOneChain.boundary`.
- `SimpleGraph.unifZeroChain`: uniform rational probability $0$-chain on a finite vertex set, with
  augmentation $1$, $\ell^1$ norm $1$, and uniform point-mass lower bound.
- `SimpleGraph.pushZeroChain`, `SimpleGraph.zeroChainL1Norm_pushZeroChain_le_one_sub`:
  linear Markov kernel pushforward on $0$-chains and multivariate Doeblin $(1 - \eta)$ contraction
  on augmentation-zero $0$-chains.
- `SimpleGraph.pushOneChain`, `SimpleGraph.boundary_pushOneChain`,
  `SimpleGraph.l1Norm_pushOneChain_le`, `SimpleGraph.unorientedSupport_pushOneChain_subset`:
  linear expectation of rational $1$-chains against a rational $0$-chain, boundary commutation,
  $\ell^1$ bound, and support containment, together with concrete `Fin 2` non-vacuity witness
  `SimpleGraph.nonvacuity_zeroChainL1Norm_pushZeroChain_fin2`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Elementary Finite Geometric and Arithmetico-Geometric Bounds -/

section FiniteSeriesBounds

private lemma one_sub_mul_sum_pow_eq (r : ℝ) :
    ∀ n : ℕ, (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_sum_pow_eq r n, pow_succ]
    ring

/-- Finite geometric partial-sum upper bound: for `0 ≤ r < 1` and every `n : ℕ`,
`∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹`. -/
theorem sum_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  rw [← mul_le_mul_iff_right₀ hpos, one_sub_mul_sum_pow_eq, mul_inv_cancel₀ hpos.ne']
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

private lemma one_sub_sq_mul_sum_succ_pow_eq (r : ℝ) :
    ∀ n : ℕ,
      (1 - r) ^ 2 * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k =
        1 - r ^ n * (1 + (n : ℝ) * (1 - r))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_sq_mul_sum_succ_pow_eq r n, pow_succ]
    push_cast
    ring

/-- Finite arithmetico-geometric partial-sum upper bound: for `0 ≤ r < 1` and every `n : ℕ`,
`∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k ≤ ((1 - r) ^ 2)⁻¹`. -/
theorem sum_succ_mul_pow_le_inv_sq_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k ≤ ((1 - r) ^ 2)⁻¹ := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos hsub
  rw [← mul_le_mul_iff_right₀ hpos, one_sub_sq_mul_sum_succ_pow_eq, mul_inv_cancel₀ hpos.ne']
  have hrem : 0 ≤ r ^ n * (1 + (n : ℝ) * (1 - r)) := by positivity
  linarith

end FiniteSeriesBounds

/-! ### 2. Rational $0$-Chain $\ell^1$ Calculus and Graph Isomorphism Pushforward -/

section ZeroChainCalculus

variable {V W U : Type*}

/-- Subadditive difference bound for `SimpleGraph.zeroChainL1Norm`. -/
theorem zeroChainL1Norm_sub_le (b₁ b₂ : V →₀ ℚ) :
    zeroChainL1Norm (b₁ - b₂) ≤ zeroChainL1Norm b₁ + zeroChainL1Norm b₂ := by
  rw [sub_eq_add_neg, ← zeroChainL1Norm_neg b₂]
  exact zeroChainL1Norm_add_le b₁ (-b₂)

/-- Scalar homogeneity of `SimpleGraph.zeroChainL1Norm`. -/
@[simp] theorem zeroChainL1Norm_smul (r : ℚ) (b : V →₀ ℚ) :
    zeroChainL1Norm (r • b) = |(r : ℝ)| * zeroChainL1Norm b := by
  classical
  rw [zeroChainL1Norm_eq_sum_of_subset (r • b) Finsupp.support_smul, zeroChainL1Norm_def,
    Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [abs_mul]

/-- Finite-sum triangle inequality for `SimpleGraph.zeroChainL1Norm`. -/
theorem zeroChainL1Norm_sum_le {ι : Type*} (s : Finset ι) (g : ι → (V →₀ ℚ)) :
    zeroChainL1Norm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, zeroChainL1Norm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (zeroChainL1Norm_add_le _ _).trans (add_le_add_right ih _)

/-- On a nonnegative rational $0$-chain `b`, `zeroChainL1Norm b` equals
`(zeroChainAugmentation b : ℝ)`. -/
theorem zeroChainL1Norm_eq_augmentation_of_nonneg {b : V →₀ ℚ} (hb : ∀ v : V, 0 ≤ b v) :
    zeroChainL1Norm b = (zeroChainAugmentation b : ℝ) := by
  rw [zeroChainL1Norm_def, zeroChainAugmentation_apply, Finsupp.sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact abs_of_nonneg (Rat.cast_nonneg.mpr (hb v))

/-- Pointwise absolute-value bound `|(b v : ℝ)| ≤ zeroChainL1Norm b` on rational $0$-chains. -/
theorem abs_apply_le_zeroChainL1Norm (b : V →₀ ℚ) (v : V) :
    |(b v : ℝ)| ≤ zeroChainL1Norm b := by
  by_cases hv : v ∈ b.support
  · rw [zeroChainL1Norm_def, Finsupp.sum]
    exact Finset.single_le_sum (f := fun u ↦ |(b u : ℝ)|) (fun _ _ ↦ abs_nonneg _) hv
  · rw [Finsupp.notMem_support_iff.mp hv, Rat.cast_zero, abs_zero]
    exact zeroChainL1Norm_nonneg b

/-- Pushforward `f.mapZeroChain` of finitely supported rational $0$-chains along a graph
isomorphism `f : X ≃g Y`. -/
noncomputable def Iso.mapZeroChain {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y) :
    (V →₀ ℚ) →ₗ[ℚ] (W →₀ ℚ) where
  toFun μ := Finsupp.equivMapDomain f.toEquiv μ
  map_add' μ₁ μ₂ := by
    ext w
    simp [Finsupp.equivMapDomain_apply]
  map_smul' r μ := by
    ext w
    simp [Finsupp.equivMapDomain_apply]

lemma Iso.mapZeroChain_def {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y) (μ : V →₀ ℚ) :
    f.mapZeroChain μ = Finsupp.equivMapDomain f.toEquiv μ := rfl

@[simp] theorem Iso.mapZeroChain_apply {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y)
    (μ : V →₀ ℚ) (w : W) :
    f.mapZeroChain μ w = μ (f.symm w) := by
  rw [Iso.mapZeroChain_def, Finsupp.equivMapDomain_apply]
  rfl

theorem Iso.mapZeroChain_apply_apply {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y)
    (μ : V →₀ ℚ) (v : V) :
    f.mapZeroChain μ (f v) = μ v := by
  rw [Iso.mapZeroChain_apply, f.symm_apply_apply]

@[simp] theorem Iso.mapZeroChain_single {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y)
    (v : V) (q : ℚ) :
    f.mapZeroChain (Finsupp.single v q) = Finsupp.single (f v) q := by
  classical
  ext w
  rw [Iso.mapZeroChain_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hiff : v = f.symm w ↔ f v = w :=
    ⟨fun h ↦ by rw [h, f.apply_symm_apply], fun h ↦ by rw [← h, f.symm_apply_apply]⟩
  by_cases hw : f v = w
  · have hv : v = f.symm w := hiff.mpr hw
    simp [hv]
  · have hv : v ≠ f.symm w := fun h ↦ hw (hiff.mp h)
    simp [hw, hv]

/-- Support of `f.mapZeroChain μ` equals the embedded image of `μ.support` under `f`. -/
theorem Iso.support_mapZeroChain {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y)
    (μ : V →₀ ℚ) :
    (f.mapZeroChain μ).support = μ.support.map f.toEquiv.toEmbedding := by
  ext w
  simp only [Finsupp.mem_support_iff, Iso.mapZeroChain_apply, Finset.mem_map,
    Equiv.coe_toEmbedding]
  refine ⟨fun h ↦ ⟨f.symm w, h, f.apply_symm_apply w⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩
  change μ (f.symm (f v)) ≠ 0
  rwa [f.symm_apply_apply]

@[simp] theorem Iso.zeroChainAugmentation_mapZeroChain {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X ≃g Y) (μ : V →₀ ℚ) :
    zeroChainAugmentation (f.mapZeroChain μ) = zeroChainAugmentation μ := by
  rw [zeroChainAugmentation_apply, zeroChainAugmentation_apply, Iso.support_mapZeroChain,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact f.mapZeroChain_apply_apply μ v

@[simp] theorem Iso.zeroChainL1Norm_mapZeroChain {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X ≃g Y) (μ : V →₀ ℚ) :
    zeroChainL1Norm (f.mapZeroChain μ) = zeroChainL1Norm μ := by
  rw [zeroChainL1Norm_def, zeroChainL1Norm_def, Finsupp.sum, Finsupp.sum,
    Iso.support_mapZeroChain, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change |(f.mapZeroChain μ (f v) : ℝ)| = |(μ v : ℝ)|
  rw [Iso.mapZeroChain_apply_apply]

/-- Graph isomorphisms commute with the rational $1$-chain boundary operator. -/
theorem RatOneChain.boundary_mapIso {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y)
    (a : X.RatOneChain) :
    RatOneChain.boundary (a.mapIso f) = f.mapZeroChain (RatOneChain.boundary a) := by
  have hexp := RatOneChain.eq_sum_orientedSupport_singleDart a
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  rw [RatOneChain.mapIso_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [RatOneChain.mapIso_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    RatOneChain.mapIso_singleDart, RatOneChain.boundary_singleDart,
    RatOneChain.boundary_singleDart, map_sub, Iso.mapZeroChain_single, Iso.mapZeroChain_single]
  rfl

end ZeroChainCalculus

/-! ### 3. Uniform Rational Probability $0$-Chains on Finite Sets -/

section UniformZeroChain

variable {V W : Type*}

/-- Uniform rational probability $0$-chain `(s.card : ℚ)⁻¹ • ∑ v ∈ s, Finsupp.single v 1` on a
finite vertex set `s : Finset V` (equal to `0` when `s = ∅`). -/
noncomputable def unifZeroChain (s : Finset V) : V →₀ ℚ :=
  (s.card : ℚ)⁻¹ • ∑ v ∈ s, Finsupp.single v 1

lemma unifZeroChain_def (s : Finset V) :
    unifZeroChain s = (s.card : ℚ)⁻¹ • ∑ v ∈ s, Finsupp.single v 1 := rfl

@[simp] theorem unifZeroChain_empty : unifZeroChain (∅ : Finset V) = 0 := by
  simp [unifZeroChain_def]

/-- Pointwise evaluation formula for `SimpleGraph.unifZeroChain`. -/
theorem unifZeroChain_apply [DecidableEq V] (s : Finset V) (v : V) :
    unifZeroChain s v = if v ∈ s then (s.card : ℚ)⁻¹ else 0 := by
  let ev : (V →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply v
  change ev (unifZeroChain s) = if v ∈ s then (s.card : ℚ)⁻¹ else 0
  rw [unifZeroChain_def, LinearMap.map_smul, map_sum, smul_eq_mul]
  have hsum : ∑ u ∈ s, ev (Finsupp.single u (1 : ℚ)) = if v ∈ s then 1 else 0 := by
    by_cases hv : v ∈ s
    · simp only [hv, ↓reduceIte]
      rw [Finset.sum_eq_single v]
      · simp [ev]
      · intro u _ huv
        exact Finsupp.single_eq_of_ne huv.symm
      · intro hnot
        exact (hnot hv).elim
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huv : v ≠ u := fun h ↦ hv (h ▸ hu)
      exact Finsupp.single_eq_of_ne huv
  rw [hsum]
  by_cases hv : v ∈ s
  · simp [hv]
  · simp [hv]

/-- Nonnegativity of all coefficients of `SimpleGraph.unifZeroChain s`. -/
theorem unifZeroChain_nonneg (s : Finset V) (v : V) : 0 ≤ unifZeroChain s v := by
  classical
  rw [unifZeroChain_apply]
  by_cases hv : v ∈ s
  · simp only [hv, ↓reduceIte]
    positivity
  · simp [hv]

/-- Support of `unifZeroChain s` is contained in `s`. -/
theorem support_unifZeroChain_subset (s : Finset V) : (unifZeroChain s).support ⊆ s := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff, unifZeroChain_apply] at hv
  by_contra hnot
  simp [hnot] at hv

/-- When `s` is nonempty, `(unifZeroChain s).support = s`. -/
theorem support_unifZeroChain_of_nonempty {s : Finset V} (hs : s.Nonempty) :
    (unifZeroChain s).support = s := by
  classical
  ext v
  rw [Finsupp.mem_support_iff, unifZeroChain_apply]
  have hne : (s.card : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  by_cases hv : v ∈ s
  · simp [hv, hne]
  · simp [hv]

/-- When `s` is nonempty, `unifZeroChain s` has augmentation `1`. -/
theorem zeroChainAugmentation_unifZeroChain {s : Finset V} (hs : s.Nonempty) :
    zeroChainAugmentation (unifZeroChain s) = 1 := by
  have hne : (s.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [unifZeroChain_def, LinearMap.map_smul, map_sum]
  have hsum : ∑ v ∈ s, zeroChainAugmentation (Finsupp.single v 1) = (s.card : ℚ) := by
    simp
  rw [hsum, smul_eq_mul, inv_mul_cancel₀ hne]

/-- When `s` is nonempty, `unifZeroChain s` has $\ell^1$ norm `1`. -/
theorem zeroChainL1Norm_unifZeroChain {s : Finset V} (hs : s.Nonempty) :
    zeroChainL1Norm (unifZeroChain s) = 1 := by
  rw [zeroChainL1Norm_eq_augmentation_of_nonneg (unifZeroChain_nonneg s),
    zeroChainAugmentation_unifZeroChain hs, Rat.cast_one]

/-- Uniform lower bound `(M : ℚ)⁻¹ ≤ unifZeroChain s v` for `v ∈ s` when `s.card ≤ M`. -/
theorem inv_le_unifZeroChain_of_mem {s : Finset V} {v : V} {M : ℕ} (hv : v ∈ s)
    (hM : s.card ≤ M) :
    (M : ℚ)⁻¹ ≤ unifZeroChain s v := by
  classical
  rw [unifZeroChain_apply]
  simp only [hv, ↓reduceIte]
  have hpos : (0 : ℚ) < (s.card : ℚ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨v, hv⟩)
  exact inv_anti₀ hpos (Nat.cast_le.mpr hM)

/-- Graph isomorphisms transport `unifZeroChain` via `Finset.map`. -/
theorem Iso.mapZeroChain_unifZeroChain {X : SimpleGraph V} {Y : SimpleGraph W} (f : X ≃g Y)
    (s : Finset V) :
    f.mapZeroChain (unifZeroChain s) = unifZeroChain (s.map f.toEquiv.toEmbedding) := by
  rw [unifZeroChain_def, unifZeroChain_def, LinearMap.map_smul, map_sum, Finset.card_map,
    Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact f.mapZeroChain_single v 1

end UniformZeroChain

/-! ### 4. Markov Pushforward, Multivariate Doeblin Contraction, and $1$-Chain Expectations -/

section PushforwardAndDoeblin

variable {V W U : Type*}

/-- Linear pushforward `pushZeroChain K μ = ∑ u ∈ μ.support, μ u • K u` of a rational $0$-chain
`μ : V →₀ ℚ` along a transition kernel `K : V → (W →₀ ℚ)`. -/
noncomputable def pushZeroChain (K : V → (W →₀ ℚ)) : (V →₀ ℚ) →ₗ[ℚ] (W →₀ ℚ) :=
  Finsupp.lsum ℚ fun u ↦ LinearMap.toSpanSingleton ℚ (W →₀ ℚ) (K u)

theorem pushZeroChain_apply (K : V → (W →₀ ℚ)) (μ : V →₀ ℚ) :
    pushZeroChain K μ = ∑ u ∈ μ.support, μ u • K u := by
  rfl

@[simp] theorem pushZeroChain_single (K : V → (W →₀ ℚ)) (u : V) (r : ℚ) :
    pushZeroChain K (Finsupp.single u r) = r • K u := by
  simp [pushZeroChain]

/-- Nonnegativity preservation under `SimpleGraph.pushZeroChain`. -/
theorem pushZeroChain_nonneg {K : V → (W →₀ ℚ)} {μ : V →₀ ℚ}
    (hμ : ∀ u ∈ μ.support, 0 ≤ μ u) (hK : ∀ u ∈ μ.support, ∀ w : W, 0 ≤ K u w) (w : W) :
    0 ≤ pushZeroChain K μ w := by
  let ev : (W →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply w
  change 0 ≤ ev (pushZeroChain K μ)
  rw [pushZeroChain_apply, map_sum]
  refine Finset.sum_nonneg fun u hu ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul]
  exact mul_nonneg (hμ u hu) (hK u hu w)

/-- Every vertex in `(pushZeroChain K μ).support` lies in `(K u).support` for some
`u ∈ μ.support`. -/
theorem mem_support_pushZeroChain_imp {K : V → (W →₀ ℚ)} {μ : V →₀ ℚ} {w : W}
    (hw : w ∈ (pushZeroChain K μ).support) :
    ∃ u ∈ μ.support, w ∈ (K u).support := by
  let ev : (W →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply w
  have hw_ne : ev (pushZeroChain K μ) ≠ 0 := Finsupp.mem_support_iff.mp hw
  rw [pushZeroChain_apply, map_sum] at hw_ne
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw_ne
  rw [LinearMap.map_smul, smul_eq_mul] at hne
  exact ⟨u, hu, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩

/-- Markov kernels of unit augmentation preserve `zeroChainAugmentation`. -/
theorem zeroChainAugmentation_pushZeroChain {K : V → (W →₀ ℚ)} {μ : V →₀ ℚ}
    (hK : ∀ u ∈ μ.support, zeroChainAugmentation (K u) = 1) :
    zeroChainAugmentation (pushZeroChain K μ) = zeroChainAugmentation μ := by
  rw [pushZeroChain_apply, map_sum, zeroChainAugmentation_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [LinearMap.map_smul, hK u hu, smul_eq_mul, mul_one]

/-- Operator $\ell^1$ norm bound `‖pushZeroChain K μ‖₁ ≤ C * ‖μ‖₁` when `‖K u‖₁ ≤ C` on
`μ.support`. -/
theorem zeroChainL1Norm_pushZeroChain_le {K : V → (W →₀ ℚ)} {μ : V →₀ ℚ} {C : ℝ}
    (hK : ∀ u ∈ μ.support, zeroChainL1Norm (K u) ≤ C) :
    zeroChainL1Norm (pushZeroChain K μ) ≤ C * zeroChainL1Norm μ := by
  calc zeroChainL1Norm (pushZeroChain K μ)
    _ ≤ ∑ u ∈ μ.support, zeroChainL1Norm (μ u • K u) := by
        rw [pushZeroChain_apply]
        exact zeroChainL1Norm_sum_le μ.support fun u ↦ μ u • K u
    _ ≤ ∑ u ∈ μ.support, |(μ u : ℝ)| * C := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [zeroChainL1Norm_smul]
        exact mul_le_mul_of_nonneg_left (hK u hu) (abs_nonneg _)
    _ = C * zeroChainL1Norm μ := by
        rw [zeroChainL1Norm_def, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring

/-- Equivariance of `pushZeroChain` under a pair of graph isomorphisms. -/
theorem Iso.mapZeroChain_pushZeroChain {X₁ : SimpleGraph V} {Y₁ : SimpleGraph U}
    {X₂ : SimpleGraph W} {Y₂ : SimpleGraph U} (f₁ : X₁ ≃g Y₁) (f₂ : X₂ ≃g Y₂)
    (K : V → (W →₀ ℚ)) (K' : U → (U →₀ ℚ)) (μ : V →₀ ℚ)
    (hK : ∀ u ∈ μ.support, f₂.mapZeroChain (K u) = K' (f₁ u)) :
    f₂.mapZeroChain (pushZeroChain K μ) = pushZeroChain K' (f₁.mapZeroChain μ) := by
  rw [pushZeroChain_apply, pushZeroChain_apply, map_sum, Iso.support_mapZeroChain, Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  change f₂.mapZeroChain (μ u • K u) = (f₁.mapZeroChain μ (f₁ u)) • K' (f₁ u)
  rw [LinearMap.map_smul, Iso.mapZeroChain_apply_apply, hK u hu]

/-- **Multivariate Doeblin $\ell^1$-Contraction Theorem**: if `μ : V →₀ ℚ` has augmentation `0`
and `K : V → (W →₀ ℚ)` is a nonnegative unit-augmentation kernel assigning mass at least `η`
to a single common vertex `p₀ : W` for every `u ∈ μ.support`, then
`zeroChainL1Norm (pushZeroChain K μ) ≤ (1 - η) * zeroChainL1Norm μ`. -/
theorem zeroChainL1Norm_pushZeroChain_le_one_sub {K : V → (W →₀ ℚ)} {μ : V →₀ ℚ} {p₀ : W}
    {η : ℚ} (haug : zeroChainAugmentation μ = 0)
    (hK_nn : ∀ u ∈ μ.support, ∀ w : W, 0 ≤ K u w)
    (hK_aug : ∀ u ∈ μ.support, zeroChainAugmentation (K u) = 1)
    (hK_doeb : ∀ u ∈ μ.support, η ≤ K u p₀) :
    zeroChainL1Norm (pushZeroChain K μ) ≤ (1 - (η : ℝ)) * zeroChainL1Norm μ := by
  classical
  let R : V → (W →₀ ℚ) := fun u ↦ K u - Finsupp.single p₀ η
  have hpush_eq : pushZeroChain K μ = pushZeroChain R μ := by
    rw [pushZeroChain_apply, pushZeroChain_apply]
    have hsplit : ∑ u ∈ μ.support, μ u • K u =
        (∑ u ∈ μ.support, μ u • R u) + (∑ u ∈ μ.support, μ u) • Finsupp.single p₀ η := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [R]
      rw [← smul_add, sub_add_cancel]
    have hsum_zero : ∑ u ∈ μ.support, μ u = 0 := by
      rwa [← zeroChainAugmentation_apply]
    rw [hsplit, hsum_zero, zero_smul, add_zero]
  rw [hpush_eq]
  refine zeroChainL1Norm_pushZeroChain_le fun u hu ↦ ?_
  have hR_nn : ∀ w : W, 0 ≤ R u w := fun w ↦ by
    dsimp only [R]
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    by_cases hw : p₀ = w
    · subst hw
      simp only [↓reduceIte]
      exact sub_nonneg.mpr (hK_doeb u hu)
    · simp only [hw, ↓reduceIte, sub_zero]
      exact hK_nn u hu w
  rw [zeroChainL1Norm_eq_augmentation_of_nonneg hR_nn]
  dsimp only [R]
  rw [map_sub, hK_aug u hu, zeroChainAugmentation_single, Rat.cast_sub, Rat.cast_one]

/-- Linear expectation `pushOneChain F μ = ∑ u ∈ μ.support, μ u • F u` of a family of rational
$1$-chains `F : V → Y.RatOneChain` against a rational $0$-chain `μ : V →₀ ℚ`. -/
noncomputable def pushOneChain {Y : SimpleGraph W} (F : V → Y.RatOneChain) :
    (V →₀ ℚ) →ₗ[ℚ] Y.RatOneChain :=
  Finsupp.lsum ℚ fun u ↦ LinearMap.toSpanSingleton ℚ Y.RatOneChain (F u)

theorem pushOneChain_apply {Y : SimpleGraph W} (F : V → Y.RatOneChain) (μ : V →₀ ℚ) :
    pushOneChain F μ = ∑ u ∈ μ.support, μ u • F u := by
  rfl

@[simp] theorem pushOneChain_single {Y : SimpleGraph W} (F : V → Y.RatOneChain) (u : V) (r : ℚ) :
    pushOneChain F (Finsupp.single u r) = r • F u := by
  simp [pushOneChain]

/-- Commutation of `RatOneChain.boundary` with `SimpleGraph.pushOneChain`. -/
theorem boundary_pushOneChain {Y : SimpleGraph W} (F : V → Y.RatOneChain) (μ : V →₀ ℚ) :
    RatOneChain.boundary (pushOneChain F μ) =
      pushZeroChain (fun u ↦ RatOneChain.boundary (F u)) μ := by
  rw [pushOneChain_apply, pushZeroChain_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [LinearMap.map_smul]

/-- Operator $\ell^1$ bound `(pushOneChain F μ).l1Norm ≤ C * zeroChainL1Norm μ` when
`(F u).l1Norm ≤ C` for all `u ∈ μ.support`. -/
theorem l1Norm_pushOneChain_le {Y : SimpleGraph W} {F : V → Y.RatOneChain} {μ : V →₀ ℚ} {C : ℝ}
    (hF : ∀ u ∈ μ.support, (F u).l1Norm ≤ C) :
    (pushOneChain F μ).l1Norm ≤ C * zeroChainL1Norm μ := by
  calc (pushOneChain F μ).l1Norm
    _ ≤ ∑ u ∈ μ.support, (μ u • F u).l1Norm := by
        rw [pushOneChain_apply]
        exact RatOneChain.l1Norm_sum_le μ.support fun u ↦ μ u • F u
    _ ≤ ∑ u ∈ μ.support, |(μ u : ℝ)| * C := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [RatOneChain.l1Norm_smul]
        exact mul_le_mul_of_nonneg_left (hF u hu) (abs_nonneg _)
    _ = C * zeroChainL1Norm μ := by
        rw [zeroChainL1Norm_def, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring

/-- Unoriented support containment for `SimpleGraph.pushOneChain`. -/
theorem unorientedSupport_pushOneChain_subset {Y : SimpleGraph W} {F : V → Y.RatOneChain}
    {μ : V →₀ ℚ} {E : Set (Sym2 W)}
    (hF : ∀ u ∈ μ.support, ((F u).unorientedSupport : Set (Sym2 W)) ⊆ E) :
    ((pushOneChain F μ).unorientedSupport : Set (Sym2 W)) ⊆ E := by
  intro e he
  obtain ⟨d, rfl, hne⟩ := RatOneChain.mem_unorientedSupport_iff.mp (Finset.mem_coe.mp he)
  rw [pushOneChain_apply, RatOneChain.signedCoeff_sum] at hne
  obtain ⟨u, hu, hdu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [RatOneChain.signedCoeff_smul] at hdu
  have hFu_ne : (F u).signedCoeff d ≠ 0 := right_ne_zero_of_mul hdu
  exact hF u hu (RatOneChain.dart_edge_mem_unorientedSupport_iff.mpr hFu_ne)

/-- Equivariance of `pushOneChain` under graph isomorphisms. -/
theorem mapIso_pushOneChain {X₁ : SimpleGraph V} {Y₁ : SimpleGraph U}
    {X₂ : SimpleGraph W} {Y₂ : SimpleGraph U} (f₁ : X₁ ≃g Y₁) (f₂ : X₂ ≃g Y₂)
    (F : V → X₂.RatOneChain) (F' : U → Y₂.RatOneChain) (μ : V →₀ ℚ)
    (hF : ∀ u ∈ μ.support, (F u).mapIso f₂ = F' (f₁ u)) :
    (pushOneChain F μ).mapIso f₂ = pushOneChain F' (f₁.mapZeroChain μ) := by
  rw [pushOneChain_apply, pushOneChain_apply, RatOneChain.mapIso_sum, Iso.support_mapZeroChain,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  change (μ u • F u).mapIso f₂ = (f₁.mapZeroChain μ (f₁ u)) • F' (f₁ u)
  rw [RatOneChain.mapIso_smul, Iso.mapZeroChain_apply_apply, hF u hu]

/-- Support-local congruence for `SimpleGraph.pushZeroChain`. -/
theorem pushZeroChain_congr {K₁ K₂ : V → (W →₀ ℚ)} {μ : V →₀ ℚ}
    (h : ∀ u ∈ μ.support, K₁ u = K₂ u) :
    pushZeroChain K₁ μ = pushZeroChain K₂ μ := by
  rw [pushZeroChain_apply, pushZeroChain_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [h u hu]

/-- Associativity (Chapman--Kolmogorov composition) of `SimpleGraph.pushZeroChain`. -/
theorem pushZeroChain_pushZeroChain (K₂ : W → (U →₀ ℚ)) (K₁ : V → (W →₀ ℚ)) (μ : V →₀ ℚ) :
    pushZeroChain K₂ (pushZeroChain K₁ μ) =
      pushZeroChain (fun u ↦ pushZeroChain K₂ (K₁ u)) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ₁ μ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single u r => simp

/-- Support-local congruence for `SimpleGraph.pushOneChain`. -/
theorem pushOneChain_congr {Y : SimpleGraph W} {F₁ F₂ : V → Y.RatOneChain} {μ : V →₀ ℚ}
    (h : ∀ u ∈ μ.support, F₁ u = F₂ u) :
    pushOneChain F₁ μ = pushOneChain F₂ μ := by
  rw [pushOneChain_apply, pushOneChain_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [h u hu]

/-- Associativity of `SimpleGraph.pushOneChain` after `SimpleGraph.pushZeroChain`. -/
theorem pushOneChain_pushZeroChain {Y : SimpleGraph U} (F : W → Y.RatOneChain)
    (K : V → (W →₀ ℚ)) (μ : V →₀ ℚ) :
    pushOneChain F (pushZeroChain K μ) =
      pushOneChain (fun u ↦ pushOneChain F (K u)) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ₁ μ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single u r => simp

/-- Concrete non-vacuity witness on `Fin 2` demonstrating strict contraction in
`zeroChainL1Norm_pushZeroChain_le_one_sub` (`η = 1 / 2`, reducing `zeroChainL1Norm` from `2` to
`0 ≤ 1`). -/
theorem nonvacuity_zeroChainL1Norm_pushZeroChain_fin2 :
    ∃ (K : Fin 2 → (Fin 2 →₀ ℚ)) (μ : Fin 2 →₀ ℚ) (p₀ : Fin 2) (η : ℚ),
      0 < η ∧ η ≤ 1 ∧ zeroChainAugmentation μ = 0 ∧ zeroChainL1Norm μ = 2 ∧
      (∀ u ∈ μ.support, ∀ w : Fin 2, 0 ≤ K u w) ∧
      (∀ u ∈ μ.support, zeroChainAugmentation (K u) = 1) ∧
      (∀ u ∈ μ.support, η ≤ K u p₀) ∧
      zeroChainL1Norm (pushZeroChain K μ) ≤ (1 - (η : ℝ)) * zeroChainL1Norm μ := by
  let K : Fin 2 → (Fin 2 →₀ ℚ) := fun _ ↦ unifZeroChain (Finset.univ : Finset (Fin 2))
  let μ : Fin 2 →₀ ℚ := Finsupp.single 0 1 - Finsupp.single 1 1
  have huniv_ne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have haug_μ : zeroChainAugmentation μ = 0 := by
    simp [μ]
  have hnorm_μ : zeroChainL1Norm μ = 2 := by
    have hdisj : Disjoint (Finsupp.single (0 : Fin 2) (1 : ℚ)).support
        (Finsupp.single (1 : Fin 2) (1 : ℚ)).support := by
      refine Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset ?_
      rw [Finset.disjoint_singleton]
      decide
    rw [zeroChainL1Norm_sub_of_disjoint hdisj, zeroChainL1Norm_single, zeroChainL1Norm_single]
    norm_num
  have hK_nn : ∀ u ∈ μ.support, ∀ w : Fin 2, 0 ≤ K u w := fun _ _ w ↦
    unifZeroChain_nonneg Finset.univ w
  have hK_aug : ∀ u ∈ μ.support, zeroChainAugmentation (K u) = 1 := fun _ _ ↦
    zeroChainAugmentation_unifZeroChain huniv_ne
  have hK_doeb : ∀ u ∈ μ.support, (1 / 2 : ℚ) ≤ K u 0 := fun _ _ ↦ by
    have hle := inv_le_unifZeroChain_of_mem (Finset.mem_univ (0 : Fin 2)) (M := 2) (by simp)
    norm_num at hle ⊢
    exact hle
  refine ⟨K, μ, 0, 1 / 2, by norm_num, by norm_num, haug_μ, hnorm_μ, hK_nn, hK_aug, hK_doeb, ?_⟩
  exact zeroChainL1Norm_pushZeroChain_le_one_sub haug_μ hK_nn hK_aug hK_doeb

end PushforwardAndDoeblin

end SimpleGraph
