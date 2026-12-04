module

public import PaperLib.Dynamics.Semigroup.GlobalAttractor
public import PaperLib.Dynamics.Semigroup.PrecompactPseudometric

/-!
# Quasi-Stable Semigroups, Young-Scaled Reductions, and Compact Global Attractors

This module develops the Chueshov–Lasiecka quasi-stability property on subsets of pseudometric
spaces (`Dynamics.Semigroup.IsQuasiStableOn`), Young-scaled linear and squared reductions on real
seminormed spaces, the Chueshov–Lasiecka asymptotic smoothness theorem for continuous semigroups
possessing a (not necessarily closed) bounded quasi-stable absorbing set, the induced compact global
attractor $\omega(B)$, and concrete positive and negative witnesses on real normed spaces:
1. Definition and basic API for quasi-stability on a subset
   (`Dynamics.Semigroup.IsQuasiStableOn`, `Dynamics.Semigroup.isQuasiStableOn_def`,
   `Dynamics.Semigroup.isQuasiStableOn_iff`, `Dynamics.Semigroup.IsQuasiStableOn.mono`,
   `Dynamics.Semigroup.isQuasiStableOn_empty`,
   `Dynamics.Semigroup.isQuasiStableOn_id_of_isCompact_closure`).
2. Young-scaled linear and squared quasi-stability criteria
   (`Dynamics.Semigroup.isQuasiStableOn_of_sq_dist_le`,
   `Dynamics.Semigroup.isQuasiStableOn_of_dist_le`) on real seminormed spaces via rescaling the
   compact-range map, together with direct pseudometric versions for asymptotic smoothness.
3. The Chueshov–Lasiecka asymptotic smoothness and compact global attractor theorems without a
   closedness assumption on the absorbing set
   (`Dynamics.Semigroup.satisfiesPsiCriterion_of_isAbsorbingSet_of_precompactPseudometric`,
   `Dynamics.Semigroup.satisfiesPsiCriterion_of_isAbsorbingSet_of_isQuasiStableOn`,
   `Dynamics.Semigroup.isAsymptoticallySmooth_of_isAbsorbingSet_of_isQuasiStableOn`,
   `Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isQuasiStableOn`,
   `Dynamics.Semigroup.isConnected_omegaLimit_of_isQuasiStableOn`).
4. Concrete witnesses and counterexamples: quasi-stability and compact global attractor inhabitation
   for `PaperLib.Dynamics.Semigroup.expContractionFlow` with $\gamma > 0$, proper-space stationary
   quasi-stability on closed balls, and failure of quasi-stability for the stationary flow on the
   closed unit ball of $\ell^\infty(\mathbb{N}, \mathbb{R})$
   (`Dynamics.Semigroup.isQuasiStableOn_closedBall_expContractionFlow`,
   `Dynamics.Semigroup.not_isQuasiStableOn_id_of_not_totallyBounded`,
   `Dynamics.Semigroup.not_isQuasiStableOn_closedBall_id_lInfty`).

## Main declarations

- `Dynamics.Semigroup.IsQuasiStableOn`, `Dynamics.Semigroup.isQuasiStableOn_def`,
  `Dynamics.Semigroup.isQuasiStableOn_iff`, `Dynamics.Semigroup.IsQuasiStableOn.mono`,
  `Dynamics.Semigroup.isQuasiStableOn_empty`: Chueshov–Lasiecka quasi-stability on a subset and its
  basic order/empty-set API.
- `Dynamics.Semigroup.isQuasiStableOn_of_sq_dist_le`,
  `Dynamics.Semigroup.isQuasiStableOn_of_dist_le`: squared and Young-scaled linear quasi-stability
  criteria on real seminormed spaces.
- `Dynamics.Semigroup.isAsymptoticallySmooth_of_isAbsorbingSet_of_precompactPseudometric`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_of_isAbsorbingSet_of_dist_le`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_of_isAbsorbingSet_of_sq_dist_le`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_of_isAbsorbingSet_of_isQuasiStableOn`: asymptotic
  smoothness of continuous semigroups from a bounded (not necessarily closed) absorbing set
  satisfying a contractive-plus-precompact, Young-scaled, or quasi-stable estimate.
- `Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isQuasiStableOn`,
  `Dynamics.Semigroup.isConnected_omegaLimit_of_isQuasiStableOn`: existence and connectedness of
  the compact global attractor $\omega(B)$ from a bounded quasi-stable absorbing set $B$.
- `Dynamics.Semigroup.isQuasiStableOn_closedBall_expContractionFlow`,
  `Dynamics.Semigroup.not_isQuasiStableOn_id_of_not_totallyBounded`,
  `Dynamics.Semigroup.not_isQuasiStableOn_closedBall_id_lInfty`: concrete positive and negative
  quasi-stability witnesses on real normed spaces and $\ell^\infty(\mathbb{N}, \mathbb{R})$.
-/

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Quasi-stability on subsets of pseudometric spaces -/

section QuasiStableDefs

open Set

variable {E : Type*} [PseudoMetricSpace E]

/-- A family $S : \mathbb{R} \to E \to E$ on a pseudometric space $E$ is quasi-stable on a subset
$B \subseteq E$ if there exist a time $T > 0$, a contraction factor $q \in [0, 1)$, a relatively
compact subset $\mathcal{K} \subseteq E$, and a map $K_T : E \to E$ sending $B$ into
$\mathcal{K}$ such that
$d(S_T u_0, S_T v_0)^2 \le q^2 d(u_0, v_0)^2 + d(K_T u_0, K_T v_0)^2$ for all
$u_0, v_0 \in B$. -/
@[expose] public def IsQuasiStableOn (S : ℝ → E → E) (B : Set E) : Prop :=
  ∃ T > 0, ∃ q ∈ Ico (0 : ℝ) 1, ∃ 𝒦 : Set E, IsCompact (closure 𝒦) ∧
    ∃ K_T : E → E, MapsTo K_T B 𝒦 ∧
      ∀ u₀ ∈ B, ∀ v₀ ∈ B,
        dist (S T u₀) (S T v₀) ^ 2 ≤ q ^ 2 * dist u₀ v₀ ^ 2 + dist (K_T u₀) (K_T v₀) ^ 2

/-- Function-level definitional equality for `Dynamics.Semigroup.IsQuasiStableOn`. -/
public lemma isQuasiStableOn_def :
    IsQuasiStableOn (E := E) = fun S B ↦
      ∃ T > 0, ∃ q ∈ Ico (0 : ℝ) 1, ∃ 𝒦 : Set E, IsCompact (closure 𝒦) ∧
        ∃ K_T : E → E, MapsTo K_T B 𝒦 ∧
          ∀ u₀ ∈ B, ∀ v₀ ∈ B,
            dist (S T u₀) (S T v₀) ^ 2 ≤ q ^ 2 * dist u₀ v₀ ^ 2 + dist (K_T u₀) (K_T v₀) ^ 2 :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsQuasiStableOn`. -/
public lemma isQuasiStableOn_iff {S : ℝ → E → E} {B : Set E} :
    IsQuasiStableOn S B ↔
      ∃ T > 0, ∃ q ∈ Ico (0 : ℝ) 1, ∃ 𝒦 : Set E, IsCompact (closure 𝒦) ∧
        ∃ K_T : E → E, MapsTo K_T B 𝒦 ∧
          ∀ u₀ ∈ B, ∀ v₀ ∈ B,
            dist (S T u₀) (S T v₀) ^ 2 ≤ q ^ 2 * dist u₀ v₀ ^ 2 + dist (K_T u₀) (K_T v₀) ^ 2 :=
  Iff.rfl

/-- Antitonicity in the domain subset: if $S$ is quasi-stable on $B_2$ and $B_1 \subseteq B_2$,
then $S$ is quasi-stable on $B_1$. -/
public lemma IsQuasiStableOn.mono {S : ℝ → E → E} {B₁ B₂ : Set E}
    (h : IsQuasiStableOn S B₂) (hB : B₁ ⊆ B₂) : IsQuasiStableOn S B₁ := by
  rcases isQuasiStableOn_iff.mp h with ⟨T, hT, q, hq, 𝒦, h𝒦, K_T, hK_map, h_est⟩
  exact isQuasiStableOn_iff.mpr ⟨T, hT, q, hq, 𝒦, h𝒦, K_T, hK_map.mono_left hB,
    fun u₀ hu₀ v₀ hv₀ ↦ h_est u₀ (hB hu₀) v₀ (hB hv₀)⟩

/-- Any family $S : \mathbb{R} \to E \to E$ is vacuously quasi-stable on $\emptyset \subseteq E$. -/
public lemma isQuasiStableOn_empty (S : ℝ → E → E) : IsQuasiStableOn S (∅ : Set E) := by
  refine isQuasiStableOn_iff.mpr ⟨1, zero_lt_one, 0, left_mem_Ico.mpr zero_lt_one, ∅,
    by simp, id, mapsTo_empty id ∅, fun _ h ↦ h.elim⟩

/-- The stationary identity family $S_t = \mathrm{id}_E$ is quasi-stable on every relatively
compact subset $B \subseteq E$. -/
public lemma isQuasiStableOn_id_of_isCompact_closure {B : Set E} (hB : IsCompact (closure B)) :
    IsQuasiStableOn (fun _ : ℝ ↦ (id : E → E)) B :=
  isQuasiStableOn_iff.mpr ⟨1, zero_lt_one, 0, left_mem_Ico.mpr zero_lt_one, B, hB, id,
    mapsTo_id B, fun u₀ _ v₀ _ ↦ by simp⟩

end QuasiStableDefs

/-! ### Young-scaled quasi-stability criteria on real seminormed spaces -/

section NormedYoungQuasiStable

open Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A squared quasi-stability estimate with contraction coefficient $\eta \in [0, 1)$ and compact
term weight $C_K \ge 0$ on a real seminormed space yields `Dynamics.Semigroup.IsQuasiStableOn`
by rescaling the map $K_T$ by $\sqrt{C_K}$. -/
public theorem isQuasiStableOn_of_sq_dist_le {S : ℝ → E → E} {B : Set E}
    {T η : ℝ} (hT : 0 < T) (hη : η ∈ Ico (0 : ℝ) 1)
    {𝒦 : Set E} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → E} (hK_map : MapsTo K_T B 𝒦)
    {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ^ 2 ≤ η * dist u₀ v₀ ^ 2 + C_K * dist (K_T u₀) (K_T v₀) ^ 2) :
    IsQuasiStableOn S B := by
  let q : ℝ := Real.sqrt η
  have hq : q ∈ Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg η, by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hη.1 hη.2⟩
  let c : ℝ := Real.sqrt C_K
  have hc : 0 ≤ c := Real.sqrt_nonneg C_K
  let 𝒦' : Set E := (fun z : E ↦ c • z) '' 𝒦
  have h𝒦' : IsCompact (closure 𝒦') :=
    (h𝒦.image (continuous_const_smul c)).closure_of_subset (image_mono subset_closure)
  refine isQuasiStableOn_iff.mpr ⟨T, hT, q, hq, 𝒦', h𝒦', fun z ↦ c • K_T z,
    fun x hx ↦ ⟨K_T x, hK_map hx, rfl⟩, fun u₀ hu₀ v₀ hv₀ ↦ ?_⟩
  have h_dist_smul : dist (c • K_T u₀) (c • K_T v₀) = c * dist (K_T u₀) (K_T v₀) := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  rw [h_dist_smul, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hη.1]
  exact h_est u₀ hu₀ v₀ hv₀

/-- **Young-scaled quasi-stability criterion**: on a real seminormed space, a linear two-point
estimate $d(S_T u_0, S_T v_0) \le q_0 d(u_0, v_0) + C_K d(K_T u_0, K_T v_0)$ with $q_0 \in [0, 1)$,
$C_K \ge 0$, and $K_T(B) \subseteq \mathcal{K}$ relatively compact implies
`Dynamics.Semigroup.IsQuasiStableOn`. -/
public theorem isQuasiStableOn_of_dist_le {S : ℝ → E → E} {B : Set E}
    {T q₀ : ℝ} (hT : 0 < T) (hq₀ : q₀ ∈ Ico (0 : ℝ) 1)
    {𝒦 : Set E} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → E} (hK_map : MapsTo K_T B 𝒦)
    {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ≤ q₀ * dist u₀ v₀ + C_K * dist (K_T u₀) (K_T v₀)) :
    IsQuasiStableOn S B := by
  let q : ℝ := (1 + q₀) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [hq₀.1]
  have hq1 : q < 1 := by dsimp [q]; linarith [hq₀.2]
  have hq_gt : q₀ < q := by dsimp [q]; linarith [hq₀.2]
  let δ : ℝ := q ^ 2 - q₀ ^ 2
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith [hq₀.1, hq_gt]
  let C₂ : ℝ := (1 + q₀ ^ 2 / δ) * C_K ^ 2
  have hC₂ : 0 ≤ C₂ := by positivity
  refine isQuasiStableOn_of_sq_dist_le hT
    ⟨pow_nonneg hq0 2, pow_lt_one₀ hq0 hq1 (by norm_num)⟩ h𝒦 hK_map hC₂ fun u₀ hu₀ v₀ hv₀ ↦ ?_
  let a : ℝ := dist u₀ v₀
  let b : ℝ := C_K * dist (K_T u₀) (K_T v₀)
  have h_lin : dist (S T u₀) (S T v₀) ≤ q₀ * a + b := h_est u₀ hu₀ v₀ hv₀
  have h_sq_lin : dist (S T u₀) (S T v₀) ^ 2 ≤ (q₀ * a + b) ^ 2 := by
    have h_rhs_nn : 0 ≤ q₀ * a + b :=
      add_nonneg (mul_nonneg hq₀.1 dist_nonneg) (mul_nonneg hC dist_nonneg)
    simpa only [sq] using mul_le_mul h_lin h_lin dist_nonneg h_rhs_nn
  have h_young : (q₀ * a + b) ^ 2 ≤ q ^ 2 * a ^ 2 + (1 + q₀ ^ 2 / δ) * b ^ 2 := by
    have h_mul : δ * (q₀ * a + b) ^ 2 ≤ δ * (q ^ 2 * a ^ 2 + (1 + q₀ ^ 2 / δ) * b ^ 2) := by
      have h_id : δ * (q ^ 2 * a ^ 2 + (1 + q₀ ^ 2 / δ) * b ^ 2) - δ * (q₀ * a + b) ^ 2 =
          (δ * a - q₀ * b) ^ 2 := by
        have hq_sq : q ^ 2 = δ + q₀ ^ 2 := by dsimp [δ]; ring
        rw [hq_sq]
        field_simp [hδ.ne']
        ring
      dsimp [a, b]
      nlinarith [sq_nonneg (δ * a - q₀ * b)]
    exact le_of_mul_le_mul_left h_mul hδ
  refine h_sq_lin.trans (h_young.trans_eq ?_)
  dsimp [C₂, a, b]
  ring

end NormedYoungQuasiStable

/-! ### Chueshov–Lasiecka asymptotic smoothness without closedness of the absorbing set -/

section QuasiStablePsi

open Set Filter Topology Bornology Metric

variable {E : Type*} [PseudoMetricSpace E]

private lemma dist_add_nat_mul_le_of_mapsTo {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    {D B : Set E} {t_D T η : ℝ} (ht_D : 0 ≤ t_D) (hT : 0 ≤ T) (hη : 0 ≤ η)
    (h_mem : ∀ j : ℕ, MapsTo (S (t_D + (j : ℝ) * T)) D B) {d_T : E → E → ℝ}
    (h_est : ∀ u ∈ B, ∀ v ∈ B, dist (S T u) (S T v) ≤ η * dist u v + d_T u v)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (k : ℕ) :
    dist (S (t_D + (k : ℝ) * T) x) (S (t_D + (k : ℝ) * T) y) ≤
      η ^ k * dist (S t_D x) (S t_D y) +
        ∑ j ∈ Finset.range k,
          η ^ (k - 1 - j) * d_T (S (t_D + (j : ℝ) * T) x) (S (t_D + (j : ℝ) * T) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkT : 0 ≤ t_D + (k : ℝ) * T := add_nonneg ht_D (mul_nonneg (Nat.cast_nonneg k) hT)
    have hk_cast : t_D + ((k + 1 : ℕ) : ℝ) * T = T + (t_D + (k : ℝ) * T) := by
      push_cast
      ring
    rw [hk_cast, hS.map_add hT hkT x, hS.map_add hT hkT y]
    have h1 := h_est _ (h_mem k hx) _ (h_mem k hy)
    have h_mul := mul_le_mul_of_nonneg_left ih hη
    have h_sum_eq :
        η * ∑ j ∈ Finset.range k,
            η ^ (k - 1 - j) * d_T (S (t_D + (j : ℝ) * T) x) (S (t_D + (j : ℝ) * T) y) +
          d_T (S (t_D + (k : ℝ) * T) x) (S (t_D + (k : ℝ) * T) y) =
        ∑ j ∈ Finset.range (k + 1),
          η ^ (k - j) * d_T (S (t_D + (j : ℝ) * T) x) (S (t_D + (j : ℝ) * T) y) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
    calc
      dist (S T (S (t_D + (k : ℝ) * T) x)) (S T (S (t_D + (k : ℝ) * T) y))
          ≤ η * (η ^ k * dist (S t_D x) (S t_D y) + ∑ j ∈ Finset.range k,
              η ^ (k - 1 - j) * d_T (S (t_D + (j : ℝ) * T) x) (S (t_D + (j : ℝ) * T) y)) +
              d_T (S (t_D + (k : ℝ) * T) x) (S (t_D + (k : ℝ) * T) y) := by linarith
      _ = η ^ (k + 1) * dist (S t_D x) (S t_D y) + (η * ∑ j ∈ Finset.range k,
            η ^ (k - 1 - j) * d_T (S (t_D + (j : ℝ) * T) x) (S (t_D + (j : ℝ) * T) y) +
            d_T (S (t_D + (k : ℝ) * T) x) (S (t_D + (k : ℝ) * T) y)) := by ring
      _ = _ := by simp [h_sum_eq]

private lemma linear_est_of_sq_est {a b c η : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (h_sq : a ^ 2 ≤ η * b ^ 2 + c ^ 2) :
    a ≤ Real.sqrt η * b + c := by
  have h_rhs : 0 ≤ Real.sqrt η * b + c := by positivity
  have h_sq' : a ^ 2 ≤ (Real.sqrt η * b + c) ^ 2 := by
    nlinarith [Real.sq_sqrt hη, mul_nonneg (mul_nonneg (Real.sqrt_nonneg η) hb) hc]
  exact (le_abs_self a).trans ((sq_le_sq.mp h_sq').trans_eq (abs_of_nonneg h_rhs))

/-- If a continuous semigroup $S$ on a pseudometric space $E$ possesses a bounded (not necessarily
closed) absorbing set $B$ on which $S_T$ satisfies $d(S_T u_0, S_T v_0) \le \eta d(u_0, v_0) +
d_T(u_0, v_0)$ for some $T > 0$, $\eta \in [0, 1)$, and sequentially precompact pseudometric $d_T$
on $B$, then $S$ satisfies the $\Psi$-criterion. -/
public theorem satisfiesPsiCriterion_of_isAbsorbingSet_of_precompactPseudometric {S : ℝ → E → E}
    (hS : IsContinuousSemigroup S) {B : Set E} (hB_bdd : IsBounded B)
    (hB_abs : IsAbsorbingSet S B) {T η : ℝ} (hT : 0 < T) (hη : η ∈ Ico (0 : ℝ) 1)
    {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T B)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B, dist (S T u₀) (S T v₀) ≤ η * dist u₀ v₀ + d_T u₀ v₀) :
    SatisfiesPsiCriterion S := by
  rw [satisfiesPsiCriterion_iff]
  rintro D hD_bdd - ε hε
  rcases isAbsorbingSet_iff.mp hB_abs D hD_bdd with ⟨t_D, ht_D, h_abs_D⟩
  have h_mem : ∀ j : ℕ, MapsTo (S (t_D + (j : ℝ) * T)) D B := fun j x hx ↦
    h_abs_D (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hT.le)) ⟨x, hx, rfl⟩
  rcases Metric.isBounded_iff.mp hB_bdd with ⟨M, hM⟩
  have h_pow : Tendsto (fun k : ℕ ↦ η ^ k * max M 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1 hη.2).mul_const (max M 0)
  rcases ((Metric.tendsto_nhds.mp h_pow) ε hε).exists with ⟨k, hk⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hη.1 k) (le_max_right M 0))]
    at hk
  let Ψ : E → E → ℝ := fun x y ↦
    ∑ j ∈ Finset.range k, η ^ (k - 1 - j) * d_T (S (t_D + (j : ℝ) * T) x) (S (t_D + (j : ℝ) * T) y)
  have hΨ_prec : IsPrecompactPseudometricOn Ψ D :=
    isPrecompactPseudometricOn_sum_range k fun j _ ↦
      (hd_T.comp_mapsTo (h_mem j)).const_mul (pow_nonneg hη.1 _)
  refine ⟨t_D + (k : ℝ) * T, add_nonneg ht_D (mul_nonneg (Nat.cast_nonneg k) hT.le), Ψ,
    hΨ_prec.hasZeroIteratedLiminfOn, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have h_iter := dist_add_nat_mul_le_of_mapsTo hS ht_D hT.le hη.1 h_mem h_est hy₁ hy₂ k
  have hy₁_B : S t_D y₁ ∈ B := by simpa using h_mem 0 hy₁
  have hy₂_B : S t_D y₂ ∈ B := by simpa using h_mem 0 hy₂
  have h_contr : η ^ k * dist (S t_D y₁) (S t_D y₂) ≤ ε :=
    (mul_le_mul_of_nonneg_left ((hM hy₁_B hy₂_B).trans (le_max_left M 0))
      (pow_nonneg hη.1 k)).trans hk.le
  linarith

/-- If a continuous semigroup $S$ on a pseudometric space $E$ possesses a bounded (not necessarily
closed) absorbing set $B$ satisfying $d(S_T u_0, S_T v_0) \le q_0 d(u_0, v_0) +
C_K d_Y(K_T u_0, K_T v_0)$ with $T > 0$, $q_0 \in [0, 1)$, $C_K \ge 0$, and $K_T(B) \subseteq
\mathcal{K}$ relatively compact in a pseudometric space $Y$, then $S$ satisfies the
$\Psi$-criterion. -/
public theorem satisfiesPsiCriterion_of_isAbsorbingSet_of_dist_le {Y : Type*}
    [PseudoMetricSpace Y] {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {B : Set E}
    (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSet S B) {T q₀ : ℝ} (hT : 0 < T)
    (hq₀ : q₀ ∈ Ico (0 : ℝ) 1) {𝒦 : Set Y} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → Y}
    (hK_map : MapsTo K_T B 𝒦) {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ≤ q₀ * dist u₀ v₀ + C_K * dist (K_T u₀) (K_T v₀)) :
    SatisfiesPsiCriterion S := by
  have h_cl_comp : IsCompact (closure (K_T '' B)) :=
    h𝒦.of_isClosed_subset isClosed_closure (closure_mono hK_map.image_subset)
  exact satisfiesPsiCriterion_of_isAbsorbingSet_of_precompactPseudometric hS hB_bdd hB_abs hT hq₀
    (isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure h_cl_comp hC) h_est

/-- Squared pseudometric version of `satisfiesPsiCriterion_of_isAbsorbingSet_of_dist_le`. -/
public theorem satisfiesPsiCriterion_of_isAbsorbingSet_of_sq_dist_le {Y : Type*}
    [PseudoMetricSpace Y] {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {B : Set E}
    (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSet S B) {T η : ℝ} (hT : 0 < T)
    (hη : η ∈ Ico (0 : ℝ) 1) {𝒦 : Set Y} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → Y}
    (hK_map : MapsTo K_T B 𝒦) {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ^ 2 ≤ η * dist u₀ v₀ ^ 2 + C_K * dist (K_T u₀) (K_T v₀) ^ 2) :
    SatisfiesPsiCriterion S := by
  have hq : Real.sqrt η ∈ Ico (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg η, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hη.1 hη.2⟩
  refine satisfiesPsiCriterion_of_isAbsorbingSet_of_dist_le hS hB_bdd hB_abs hT hq h𝒦 hK_map
    (Real.sqrt_nonneg C_K) fun u₀ hu₀ v₀ hv₀ ↦ ?_
  have h_sq' : dist (S T u₀) (S T v₀) ^ 2 ≤
      η * dist u₀ v₀ ^ 2 + (Real.sqrt C_K * dist (K_T u₀) (K_T v₀)) ^ 2 := by
    simpa [mul_pow, Real.sq_sqrt hC] using h_est u₀ hu₀ v₀ hv₀
  exact linear_est_of_sq_est dist_nonneg (mul_nonneg (Real.sqrt_nonneg C_K) dist_nonneg) hη.1 h_sq'

/-- Any continuous semigroup $S$ on a pseudometric space $E$ possessing a bounded (not necessarily
closed) quasi-stable absorbing set $B$ satisfies the $\Psi$-criterion. -/
public theorem satisfiesPsiCriterion_of_isAbsorbingSet_of_isQuasiStableOn {S : ℝ → E → E}
    (hS : IsContinuousSemigroup S) {B : Set E} (hB_bdd : IsBounded B)
    (hB_abs : IsAbsorbingSet S B) (hB_qstab : IsQuasiStableOn S B) :
    SatisfiesPsiCriterion S := by
  rcases isQuasiStableOn_iff.mp hB_qstab with ⟨T, hT, q, hq, 𝒦, h𝒦, K_T, hK_map, h_est⟩
  exact satisfiesPsiCriterion_of_isAbsorbingSet_of_sq_dist_le hS hB_bdd hB_abs hT
    ⟨pow_nonneg hq.1 2, pow_lt_one₀ hq.1 hq.2 (by norm_num)⟩ h𝒦 hK_map zero_le_one
    fun u₀ hu₀ v₀ hv₀ ↦ by simpa using h_est u₀ hu₀ v₀ hv₀

end QuasiStablePsi

section CompleteQuasiStableSmoothness

open Set Bornology

variable {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]

/-- On a complete pseudometric space $E$, a continuous semigroup $S$ possessing a bounded (not
necessarily closed) absorbing set $B$ with a contractive-plus-precompact estimate at time $T > 0$
is asymptotically smooth. -/
public theorem isAsymptoticallySmooth_of_isAbsorbingSet_of_precompactPseudometric {S : ℝ → E → E}
    (hS : IsContinuousSemigroup S) {B : Set E} (hB_bdd : IsBounded B)
    (hB_abs : IsAbsorbingSet S B) {T η : ℝ} (hT : 0 < T) (hη : η ∈ Ico (0 : ℝ) 1)
    {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T B)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B, dist (S T u₀) (S T v₀) ≤ η * dist u₀ v₀ + d_T u₀ v₀) :
    IsAsymptoticallySmooth S :=
  isAsymptoticallySmooth_of_satisfiesPsiCriterion hS
    (satisfiesPsiCriterion_of_isAbsorbingSet_of_precompactPseudometric hS hB_bdd hB_abs hT hη hd_T
      h_est)

/-- On a complete pseudometric space $E$, a continuous semigroup $S$ possessing a bounded (not
necessarily closed) absorbing set $B$ satisfying a Young-scaled estimate
$d(S_T u_0, S_T v_0) \le q_0 d(u_0, v_0) + C_K d_Y(K_T u_0, K_T v_0)$ ($q_0 \in [0, 1)$,
$C_K \ge 0$, $K_T(B)$ relatively compact) is asymptotically smooth. -/
public theorem isAsymptoticallySmooth_of_isAbsorbingSet_of_dist_le {Y : Type*}
    [PseudoMetricSpace Y] {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {B : Set E}
    (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSet S B) {T q₀ : ℝ} (hT : 0 < T)
    (hq₀ : q₀ ∈ Ico (0 : ℝ) 1) {𝒦 : Set Y} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → Y}
    (hK_map : MapsTo K_T B 𝒦) {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ≤ q₀ * dist u₀ v₀ + C_K * dist (K_T u₀) (K_T v₀)) :
    IsAsymptoticallySmooth S :=
  isAsymptoticallySmooth_of_satisfiesPsiCriterion hS
    (satisfiesPsiCriterion_of_isAbsorbingSet_of_dist_le hS hB_bdd hB_abs hT hq₀ h𝒦 hK_map hC h_est)

/-- Squared pseudometric version of `isAsymptoticallySmooth_of_isAbsorbingSet_of_dist_le`. -/
public theorem isAsymptoticallySmooth_of_isAbsorbingSet_of_sq_dist_le {Y : Type*}
    [PseudoMetricSpace Y] {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {B : Set E}
    (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSet S B) {T η : ℝ} (hT : 0 < T)
    (hη : η ∈ Ico (0 : ℝ) 1) {𝒦 : Set Y} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → Y}
    (hK_map : MapsTo K_T B 𝒦) {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ^ 2 ≤ η * dist u₀ v₀ ^ 2 + C_K * dist (K_T u₀) (K_T v₀) ^ 2) :
    IsAsymptoticallySmooth S :=
  isAsymptoticallySmooth_of_satisfiesPsiCriterion hS
    (satisfiesPsiCriterion_of_isAbsorbingSet_of_sq_dist_le hS hB_bdd hB_abs hT hη h𝒦 hK_map hC
      h_est)

/-- **Chueshov–Lasiecka quasi-stability theorem for asymptotic smoothness**: on a complete
pseudometric space $E$, every continuous dynamical semigroup $S$ admitting a bounded (not
necessarily closed) quasi-stable absorbing set $B \subseteq E$ is asymptotically smooth. -/
public theorem isAsymptoticallySmooth_of_isAbsorbingSet_of_isQuasiStableOn {S : ℝ → E → E}
    (hS : IsContinuousSemigroup S) {B : Set E} (hB_bdd : IsBounded B)
    (hB_abs : IsAbsorbingSet S B) (hB_qstab : IsQuasiStableOn S B) :
    IsAsymptoticallySmooth S :=
  isAsymptoticallySmooth_of_satisfiesPsiCriterion hS
    (satisfiesPsiCriterion_of_isAbsorbingSet_of_isQuasiStableOn hS hB_bdd hB_abs hB_qstab)

end CompleteQuasiStableSmoothness

/-! ### Compact global attractors from quasi-stable absorbing sets -/

section CompactGlobalAttractor

open Set Filter Bornology

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

/-- On a complete metric space $E$, if a continuous semigroup $S$ admits a bounded (not necessarily
closed) quasi-stable absorbing set $B \subseteq E$, then $\omega(B)$ is the compact global
attractor of $S$. -/
public theorem isCompactGlobalAttractor_omegaLimit_of_isQuasiStableOn {S : ℝ → E → E}
    (hS : IsContinuousSemigroup S) {B : Set E} (hB_bdd : IsBounded B)
    (hB_abs : IsAbsorbingSet S B) (hB_qstab : IsQuasiStableOn S B) :
    IsCompactGlobalAttractor S (omegaLimit atTop S B) :=
  isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth hS hB_bdd hB_abs
    (isAsymptoticallySmooth_of_isAbsorbingSet_of_isQuasiStableOn hS hB_bdd hB_abs hB_qstab)

/-- On a complete metric space $E$, a bounded (not necessarily closed) absorbing set $B$ satisfying
a Young-scaled contraction-plus-compact estimate with values in a pseudometric space $Y$ yields that
$\omega(B)$ is the compact global attractor of $S$. -/
public theorem isCompactGlobalAttractor_omegaLimit_of_isAbsorbingSet_of_dist_le {Y : Type*}
    [PseudoMetricSpace Y] {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {B : Set E}
    (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSet S B) {T q₀ : ℝ} (hT : 0 < T)
    (hq₀ : q₀ ∈ Ico (0 : ℝ) 1) {𝒦 : Set Y} (h𝒦 : IsCompact (closure 𝒦)) {K_T : E → Y}
    (hK_map : MapsTo K_T B 𝒦) {C_K : ℝ} (hC : 0 ≤ C_K)
    (h_est : ∀ u₀ ∈ B, ∀ v₀ ∈ B,
      dist (S T u₀) (S T v₀) ≤ q₀ * dist u₀ v₀ + C_K * dist (K_T u₀) (K_T v₀)) :
    IsCompactGlobalAttractor S (omegaLimit atTop S B) :=
  isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth hS hB_bdd hB_abs
    (isAsymptoticallySmooth_of_isAbsorbingSet_of_dist_le hS hB_bdd hB_abs hT hq₀ h𝒦 hK_map hC h_est)

end CompactGlobalAttractor

section NormedConnectedAttractor

open Filter Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a real Banach space $E$, if a continuous semigroup $S$ admits a bounded (not necessarily
closed) quasi-stable absorbing set $B \subseteq E$, then its compact global attractor $\omega(B)$
is connected. -/
public theorem isConnected_omegaLimit_of_isQuasiStableOn {S : ℝ → E → E}
    (hS : IsContinuousSemigroup S) {B : Set E} (hB_bdd : IsBounded B)
    (hB_abs : IsAbsorbingSet S B) (hB_qstab : IsQuasiStableOn S B) :
    IsConnected (omegaLimit atTop S B) :=
  IsCompactGlobalAttractor.isConnected
    (isCompactGlobalAttractor_omegaLimit_of_isQuasiStableOn hS hB_bdd hB_abs hB_qstab) hS

end NormedConnectedAttractor

/-! ### Concrete quasi-stability witnesses and infinite-dimensional counterexamples -/

section ConcreteWitnesses

open Set Filter Metric Bornology

section NormedWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every $\gamma > 0$ on a real normed space $E$, the linear exponential contraction flow
$S_\gamma(t)(x) = e^{-\gamma t} x$ is quasi-stable on every subset $B \subseteq E$ (witnessed by
$T = 1$, $q = e^{-\gamma}$, $\mathcal{K} = \{0\}$, and $K_T \equiv 0$). -/
public theorem isQuasiStableOn_expContractionFlow {γ : ℝ} (hγ : 0 < γ) (B : Set E) :
    IsQuasiStableOn (expContractionFlow (E := E) γ) B := by
  refine isQuasiStableOn_iff.mpr ⟨1, zero_lt_one, Real.exp (-γ),
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)⟩,
    ({0} : Set E), isCompact_singleton.closure, fun _ ↦ 0, fun _ _ ↦ mem_singleton 0,
    fun u₀ _ v₀ _ ↦ ?_⟩
  rw [dist_expContractionFlow, mul_one, mul_pow, dist_self]
  simp

/-- For every $\gamma > 0$ and $R \in \mathbb{R}$ on a real normed space $E$, the linear
exponential contraction flow $S_\gamma(t)(x) = e^{-\gamma t} x$ is quasi-stable on the closed ball
$\overline{B}(0, R)$. -/
public theorem isQuasiStableOn_closedBall_expContractionFlow {γ : ℝ} (hγ : 0 < γ) (R : ℝ) :
    IsQuasiStableOn (expContractionFlow (E := E) γ) (closedBall (0 : E) R) :=
  isQuasiStableOn_expContractionFlow hγ (closedBall 0 R)

/-- On any proper real normed space $E$ (such as $\mathbb{R}^d$), the stationary flow
$S_0(t)(x) = x$ is quasi-stable on every closed ball $\overline{B}(0, R)$. -/
public theorem isQuasiStableOn_closedBall_expContractionFlow_zero_proper [ProperSpace E] (R : ℝ) :
    IsQuasiStableOn (expContractionFlow (E := E) 0) (closedBall (0 : E) R) := by
  have h_eq : expContractionFlow (E := E) 0 = fun _ : ℝ ↦ (id : E → E) := by
    ext t x
    simp [expContractionFlow_apply]
  rw [h_eq]
  exact isQuasiStableOn_id_of_isCompact_closure (isCompact_closedBall (0 : E) R).closure

end NormedWitnesses

section CompleteNormedWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On any real Banach space $E$ and for every $\gamma > 0$, the closed unit ball
$\overline{B}(0, 1)$ is a bounded quasi-stable absorbing set for `expContractionFlow γ`, so
$\omega(\overline{B}(0, 1))$ is its compact global attractor. -/
public theorem isCompactGlobalAttractor_omegaLimit_closedBall_expContractionFlow {γ : ℝ}
    (hγ : 0 < γ) :
    IsCompactGlobalAttractor (expContractionFlow (E := E) γ)
      (omegaLimit atTop (expContractionFlow (E := E) γ) (closedBall (0 : E) 1)) :=
  isCompactGlobalAttractor_omegaLimit_of_isQuasiStableOn
    (isContinuousSemigroup_expContractionFlow γ) isBounded_closedBall
    (isAbsorbingSet_closedBall_expContractionFlow hγ zero_lt_one)
    (isQuasiStableOn_closedBall_expContractionFlow hγ 1)

end CompleteNormedWitnesses

section Counterexamples

open scoped ENNReal

/-- On any pseudometric space $E$, the stationary identity family $S_t = \mathrm{id}_E$ is not
quasi-stable on any subset $D \subseteq E$ that fails to be totally bounded. -/
public theorem not_isQuasiStableOn_id_of_not_totallyBounded {E : Type*} [PseudoMetricSpace E]
    {D : Set E} (hD_ntb : ¬ TotallyBounded D) :
    ¬ IsQuasiStableOn (fun _ : ℝ ↦ (id : E → E)) D := by
  intro h_qs
  rcases isQuasiStableOn_iff.mp h_qs with ⟨T, _, q, hq, 𝒦, h𝒦, K_T, hK_map, h_est⟩
  refine hD_ntb (Metric.totallyBounded_iff.mpr fun r hr ↦ ?_)
  have h1q : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.1 hq.2 (by norm_num))
  have hε : 0 < Real.sqrt (1 - q ^ 2) * r := mul_pos (Real.sqrt_pos.mpr h1q) hr
  have hK_tb : TotallyBounded (K_T '' D) :=
    h𝒦.totallyBounded.subset (subset_closure.trans (closure_mono hK_map.image_subset))
  rcases Metric.totallyBounded_iff.mp hK_tb (Real.sqrt (1 - q ^ 2) * r / 2) (half_pos hε) with
    ⟨F, hF_fin, hF_cov⟩
  classical
  have h_ex : ∀ w ∈ F, (K_T '' D ∩ ball w (Real.sqrt (1 - q ^ 2) * r / 2)).Nonempty →
      ∃ x ∈ D, K_T x ∈ ball w (Real.sqrt (1 - q ^ 2) * r / 2) := by
    rintro w - ⟨_, ⟨x, hxD, rfl⟩, hx_ball⟩
    exact ⟨x, hxD, hx_ball⟩
  choose sel hsel_D hsel_ball using h_ex
  have hD_ne : D.Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty] at h_emp
    subst h_emp
    exact hD_ntb totallyBounded_empty
  rcases hD_ne with ⟨u₀, _⟩
  let F₀ : Finset E :=
    hF_fin.toFinset.attach.image fun w ↦
      if h : (K_T '' D ∩ ball w.1 (Real.sqrt (1 - q ^ 2) * r / 2)).Nonempty then sel w.1
        (hF_fin.mem_toFinset.mp w.2) h else u₀
  refine ⟨(F₀ : Set E) ∩ D, (F₀.finite_toSet.inter_of_left D), fun u hu ↦ ?_⟩
  have hKu : K_T u ∈ ⋃ w ∈ F, ball w (Real.sqrt (1 - q ^ 2) * r / 2) := hF_cov ⟨u, hu, rfl⟩
  rcases mem_iUnion₂.mp hKu with ⟨w, hwF, hwu⟩
  have hne : (K_T '' D ∩ ball w (Real.sqrt (1 - q ^ 2) * r / 2)).Nonempty :=
    ⟨K_T u, ⟨u, hu, rfl⟩, hwu⟩
  let x := sel w hwF hne
  have hxD : x ∈ D := hsel_D w hwF hne
  have hx_mem : x ∈ (F₀ : Set E) ∩ D := by
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨w, hF_fin.mem_toFinset.mpr hwF⟩, Finset.mem_attach _ _, ?_⟩), hxD⟩
    simp [x, hne]
  have h_dist_K : dist (K_T u) (K_T x) < Real.sqrt (1 - q ^ 2) * r := by
    calc
      dist (K_T u) (K_T x) ≤ dist (K_T u) w + dist w (K_T x) := dist_triangle _ _ _
      _ = dist (K_T u) w + dist (K_T x) w := by rw [dist_comm w (K_T x)]
      _ < Real.sqrt (1 - q ^ 2) * r / 2 + Real.sqrt (1 - q ^ 2) * r / 2 :=
        add_lt_add hwu (hsel_ball w hwF hne)
      _ = Real.sqrt (1 - q ^ 2) * r := add_halves _
  have h_sq_K : dist (K_T u) (K_T x) ^ 2 < (1 - q ^ 2) * r ^ 2 := by
    have h_lt := pow_lt_pow_left₀ h_dist_K dist_nonneg (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt h1q.le] at h_lt
  have h_est_ux := h_est u hu x hxD
  dsimp only [id_eq] at h_est_ux
  have h_mul_sq : (1 - q ^ 2) * dist u x ^ 2 < (1 - q ^ 2) * r ^ 2 := by
    linarith
  have h_dux_sq : dist u x ^ 2 < r ^ 2 := lt_of_mul_lt_mul_left h_mul_sq h1q.le
  have h_dux : dist u x < r := by
    by_contra hge
    push Not at hge
    exact h_dux_sq.not_ge (pow_le_pow_left₀ hr.le hge 2)
  exact mem_biUnion hx_mem h_dux

/-- Unconditional infinite-dimensional counterexample: on the Banach space
$\ell^\infty(\mathbb{N}, \mathbb{R})$, the stationary flow $S_0(t)(x) = x$ is not quasi-stable on
the closed unit ball $\overline{B}(0, 1)$. -/
public theorem not_isQuasiStableOn_closedBall_id_lInfty :
    ¬ IsQuasiStableOn (expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) 0)
      (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) := by
  intro h_qs
  rcases isQuasiStableOn_iff.mp h_qs with ⟨T, _, q, hq, 𝒦, h𝒦, K_T, hK_map, h_est⟩
  let B : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := closedBall 0 1
  have hK_cl : IsCompact (closure (K_T '' B)) :=
    h𝒦.of_isClosed_subset isClosed_closure (closure_mono hK_map.image_subset)
  have hd_prec : IsPrecompactPseudometricOn
      (fun x y : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ 1 * dist (K_T x) (K_T y)) B :=
    isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure hK_cl zero_le_one
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1
  have he_B : ∀ n, e n ∈ B := fun n ↦ mem_closedBall_zero_iff.mpr (norm_lp_single_top_le_one n)
  have h1q : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.1 hq.2 (by norm_num))
  have hδ : 0 < Real.sqrt (1 - q ^ 2) / 2 := half_pos (Real.sqrt_pos.mpr h1q)
  rcases exists_lt_of_hasZeroIteratedLiminfOn hd_prec.hasZeroIteratedLiminfOn he_B hδ with
    ⟨m, n, hmn, hK_lt⟩
  rw [one_mul] at hK_lt
  have hK_sq : dist (K_T (e m)) (K_T (e n)) ^ 2 < (1 - q ^ 2) / 4 := by
    have h_pow := pow_lt_pow_left₀ hK_lt dist_nonneg (by norm_num : 2 ≠ 0)
    rw [div_pow, Real.sq_sqrt h1q.le] at h_pow
    linarith
  have h_dist_ge : (1 : ℝ) ≤ dist (e m) (e n) := dist_lp_single_top_ge_one hmn
  have h_dist_sq : (1 : ℝ) ≤ dist (e m) (e n) ^ 2 := by nlinarith
  have h_ineq := h_est (e m) (he_B m) (e n) (he_B n)
  simp only [expContractionFlow_apply, neg_zero, zero_mul, Real.exp_zero, one_smul] at h_ineq
  have h_contra : (1 - q ^ 2) * dist (e m) (e n) ^ 2 < (1 - q ^ 2) / 4 := by
    linarith
  nlinarith

end Counterexamples

end ConcreteWitnesses

end Dynamics.Semigroup
