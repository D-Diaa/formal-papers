module

public import PaperLib.NumericalAnalysis.TimeIntegration.MultiderivativeMultistep.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Gear Stiff Stability and the Jeltsch–Meneguette Equivalence

Topological, asymptotic, and zero-location theory for the absolute stability region
$\mathcal{S}(\mathcal{M})$ of a $(K, L)$ multiderivative linear multistep method: openness of
$\mathcal{S}(\mathcal{M})$ in $\mathbb{C}$, stability near $\infty$ when all roots of $\sigma_L$
lie strictly inside the unit disk, sectorial $A(\alpha)$-stability and Gear stiff stability, the
Jeltsch–Meneguette equivalence between Gear stiff stability and $A_0$-stability plus strong
stability for consistent methods stable near $\infty$, and explicit positive and sharpness
witnesses. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MultiderivMultistep.stabilitySector`,
  `PaperLib.MultiderivMultistep.IsAAlphaStable`,
  `PaperLib.MultiderivMultistep.IsStifflyStable`: open left-half-plane sectors $S_\alpha$,
  $A(\alpha)$-stability, and Gear stiff stability.
- `PaperLib.MultiderivMultistep.backwardEuler`,
  `PaperLib.MultiderivMultistep.parasiticTwoStep`,
  `PaperLib.MultiderivMultistep.inconsistentSecondDeriv`: explicit $(1, 1)$, $(2, 1)$, and
  $(1, 2)$ multiderivative methods serving as positive and sharpness witnesses.

## Main results

- `PaperLib.MultiderivMultistep.isOpen_stabilityRegion`,
  `PaperLib.MultiderivMultistep.exists_pos_mem_stabilityRegion_of_norm_gt`, and
`PaperLib.MultiderivMultistep.IsForwardDerivativeStencil.exists_pos_mem_stabilityRegion_of_norm_gt`
  give openness of $\mathcal{S}(\mathcal{M})$ and stability outside a bounded disk.
- `PaperLib.MultiderivMultistep.IsAStable.isAAlphaStable`,
  `PaperLib.MultiderivMultistep.IsStifflyStable.isA0Stable`,
  `PaperLib.MultiderivMultistep.IsStifflyStable.isStronglyStable`,
  `PaperLib.MultiderivMultistep.IsStifflyStable.exists_isAAlphaStable`, and
  `PaperLib.MultiderivMultistep.isStifflyStable_iff_isA0Stable_and_isStronglyStable` (along with
  its `PaperLib.MultiderivMultistep.IsForwardDerivativeStencil` specialization) prove that
  $A$-stability implies $A(\alpha)$-stability and establish the Jeltsch–Meneguette
  stiff-stability implications and equivalence.
- `PaperLib.MultiderivMultistep.backwardEuler_isStifflyStable`,
  `PaperLib.MultiderivMultistep.not_isStifflyStable_parasiticTwoStep`,
  `PaperLib.MultiderivMultistep.not_isAAlphaStable_inconsistentSecondDeriv_of_mem_Ioo`,
  `PaperLib.MultiderivMultistep.exists_not_isAAlphaStable_inconsistentSecondDeriv`:
  positive stiff-stability witness and sharpness counterexamples.

## References

- R. Jeltsch, *Stiff Stability of Multistep Multiderivative Methods*, SIAM J. Numer. Anal. (1977),
  `doi:10.1137/0714052`.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, `doi:10.1007/978-3-642-05221-7`,
  ISBN `978-3-540-60452-5`.
-/

public section

open Filter Metric Polynomial Topology

namespace PaperLib.MultiderivMultistep

section PolynomialZeroCountHelpers

private lemma analyticOnNhd_eval_poly (P : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun ζ ↦ P.eval ζ) s :=
  (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ s)

private lemma analyticOrderNatAt_eval_poly {P : ℂ[X]} (hP : P ≠ 0) (ζ : ℂ) :
    analyticOrderNatAt (fun w ↦ P.eval w) ζ = P.rootMultiplicity ζ := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hP ζ, ENat.toNat_natCast]

private lemma finsum_eval_eq_sum_of_subset {P : ℂ[X]} (hP : P ≠ 0) {s : Set ℂ} {F : Finset ℂ}
    (hFs : (F : Set ℂ) ⊆ s) (hsupp : ∀ ζ ∈ s, P.eval ζ = 0 → ζ ∈ F) :
    (∑ᶠ ζ ∈ s, analyticOrderNatAt (fun w ↦ P.eval w) ζ) = ∑ ζ ∈ F, P.rootMultiplicity ζ := by
  rw [finsum_mem_congr rfl fun ζ _ ↦ analyticOrderNatAt_eval_poly hP ζ]
  refine finsum_mem_eq_sum_of_subset _ (fun ζ hζ ↦ ?_) hFs
  simp only [Set.mem_inter_iff, Function.mem_support, ne_eq] at hζ
  exact hsupp ζ hζ.1 ((rootMultiplicity_pos hP).mp (Nat.pos_of_ne_zero hζ.2))

private lemma finsum_eval_eq_natDegree_of_roots_mem {P : ℂ[X]} (hP : P ≠ 0) {s : Set ℂ}
    (hroots : ∀ ζ : ℂ, P.eval ζ = 0 → ζ ∈ s) :
    (∑ᶠ ζ ∈ s, analyticOrderNatAt (fun w ↦ P.eval w) ζ) = P.natDegree := by
  classical
  have hFs : (P.roots.toFinset : Set ℂ) ⊆ s := fun ζ hζ ↦
    hroots ζ ((mem_roots hP).mp (Multiset.mem_toFinset.mp hζ))
  rw [finsum_eval_eq_sum_of_subset hP hFs
    (fun ζ _ hζ0 ↦ Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hζ0))]
  calc ∑ ζ ∈ P.roots.toFinset, P.rootMultiplicity ζ
      = ∑ ζ ∈ P.roots.toFinset, P.roots.count ζ :=
          Finset.sum_congr rfl fun _ _ ↦ (count_roots P).symm
    _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
    _ = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

private lemma roots_mem_of_natDegree_le_finsum_eval {P : ℂ[X]} (hP : P ≠ 0) {s : Set ℂ}
    (hsum : P.natDegree ≤ ∑ᶠ ζ ∈ s, analyticOrderNatAt (fun w ↦ P.eval w) ζ)
    {ζ₀ : ℂ} (hζ₀ : P.eval ζ₀ = 0) : ζ₀ ∈ s := by
  classical
  let F : Finset ℂ := P.roots.toFinset.filter (· ∈ s)
  have hsum' : P.natDegree ≤ ∑ ζ ∈ F, P.rootMultiplicity ζ := by
    rwa [finsum_eval_eq_sum_of_subset (F := F) hP (fun ζ hζ ↦ (Finset.mem_filter.mp hζ).2)
      (fun ζ hζs h0 ↦ Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0), hζs⟩)] at hsum
  by_contra hnot
  have hnotF : ζ₀ ∉ F := fun hmem ↦ hnot (Finset.mem_filter.mp hmem).2
  have hpos : 0 < P.rootMultiplicity ζ₀ := (rootMultiplicity_pos hP).mpr hζ₀
  have hle := P.sum_rootMultiplicity_le_natDegree (insert ζ₀ F)
  rw [Finset.sum_insert hnotF] at hle; omega

private lemma rootMultiplicity_eq_one_of_eval_zero_of_deriv_ne_zero {P : ℂ[X]} {z : ℂ}
    (h0 : P.eval z = 0) (hd : P.derivative.eval z ≠ 0) : P.rootMultiplicity z = 1 := by
  have hP : P ≠ 0 := fun h ↦ by simp [h] at hd
  obtain ⟨Q, hPQ, _⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  have hpos : 1 ≤ P.rootMultiplicity z := (rootMultiplicity_pos hP).mpr h0
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, P.rootMultiplicity z = k + 2 := ⟨P.rootMultiplicity z - 2, by omega⟩
  have hpow : (X - C z) ^ (k + 2) * Q = (X - C z) * ((X - C z) * ((X - C z) ^ k * Q)) := by ring
  exact hd (by rw [hk, hpow] at hPQ; rw [hPQ, derivative_mul]; simp)

private lemma deriv_ne_zero_of_rootMultiplicity_eq_one {P : ℂ[X]} {z : ℂ} (hP : P ≠ 0)
    (hm : P.rootMultiplicity z = 1) : P.derivative.eval z ≠ 0 := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  rw [hm, pow_one] at hPQ
  have hderiv : P.derivative.eval z = Q.eval z := by rw [hPQ, derivative_mul]; simp
  exact hderiv ▸ fun h0 ↦ hQ (dvd_iff_isRoot.mpr h0)

private lemma existsUnique_root_of_finsum_eval_eq_one {P : ℂ[X]} (hP : P ≠ 0) {c : ℂ} {r : ℝ}
    (hsum : (∑ᶠ ζ ∈ ball c r, analyticOrderNatAt (fun w ↦ P.eval w) ζ) = 1) :
    (∃! ζ₁, ζ₁ ∈ ball c r ∧ P.eval ζ₁ = 0) ∧
      ∀ ζ₁ ∈ ball c r, P.eval ζ₁ = 0 → P.derivative.eval ζ₁ ≠ 0 := by
  classical
  let F : Finset ℂ := P.roots.toFinset.filter (· ∈ ball c r)
  have hsupp : ∀ ζ ∈ ball c r, P.eval ζ = 0 → ζ ∈ F := fun ζ hζs h0 ↦
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0), hζs⟩
  rw [finsum_eval_eq_sum_of_subset hP (fun ζ hζ ↦ (Finset.mem_filter.mp hζ).2) hsupp] at hsum
  obtain ⟨ζ₁, hζ₁F⟩ := Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hζ₁_ball : ζ₁ ∈ ball c r := (Finset.mem_filter.mp hζ₁F).2
  have hζ₁_root : P.eval ζ₁ = 0 :=
    (mem_roots hP).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hζ₁F).1)
  have huniq : ∀ ζ₂ ∈ ball c r, P.eval ζ₂ = 0 → ζ₂ = ζ₁ := fun ζ₂ hζ₂_ball hζ₂_root ↦ by
    by_contra hne'
    have hm1 : 1 ≤ P.rootMultiplicity ζ₁ := (rootMultiplicity_pos hP).mpr hζ₁_root
    have hm2 : 1 ≤ P.rootMultiplicity ζ₂ := (rootMultiplicity_pos hP).mpr hζ₂_root
    have hpair : ∑ ζ ∈ ({ζ₁, ζ₂} : Finset ℂ), P.rootMultiplicity ζ ≤
        ∑ ζ ∈ F, P.rootMultiplicity ζ := Finset.sum_le_sum_of_subset fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hζ₁F
      · rw [Finset.mem_singleton.mp hx']; exact hsupp ζ₂ hζ₂_ball hζ₂_root
    rw [Finset.sum_pair (Ne.symm hne'), hsum] at hpair; omega
  refine ⟨⟨ζ₁, ⟨hζ₁_ball, hζ₁_root⟩, fun ζ₂ h₂ ↦ huniq ζ₂ h₂.1 h₂.2⟩, fun ζ₂ hb hr0 ↦ ?_⟩
  have hm_le : P.rootMultiplicity ζ₂ ≤ 1 :=
    (Finset.single_le_sum (f := fun ζ ↦ P.rootMultiplicity ζ)
      (fun _ _ ↦ Nat.zero_le _) (hsupp ζ₂ hb hr0)).trans_eq hsum
  exact deriv_ne_zero_of_rootMultiplicity_eq_one hP
    (le_antisymm hm_le ((rootMultiplicity_pos hP).mpr hr0))

private lemma exists_min_norm_on_sphere {P : ℂ[X]} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hne : ∀ ζ ∈ sphere c r, P.eval ζ ≠ 0) :
    ∃ δ > 0, ∀ ζ ∈ sphere c r, δ ≤ ‖P.eval ζ‖ := by
  have hmem : c + (r : ℂ) ∈ sphere c r := by
    rw [mem_sphere_iff_norm]; simp [Complex.norm_real, abs_of_nonneg hr]
  obtain ⟨ζ₀, hζ₀, hmin⟩ :=
    (isCompact_sphere c r).exists_isMinOn ⟨c + r, hmem⟩ P.continuous.norm.continuousOn
  exact ⟨‖P.eval ζ₀‖, norm_pos_iff.mpr (hne ζ₀ hζ₀), fun ζ hζ ↦ hmin hζ⟩

private lemma exists_norm_eval_le_on_closedBall (P : ℂ[X]) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C_P > 0, ∀ ζ : ℂ, ‖ζ‖ ≤ B → ‖P.eval ζ‖ ≤ C_P := by
  obtain ⟨ζ₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) B).exists_isMaxOn
    ⟨0, mem_closedBall_self hB⟩ P.continuous.norm.continuousOn
  exact ⟨‖P.eval ζ₀‖ + 1, by positivity, fun ζ hζ ↦
    (hmax (by simpa using hζ)).trans (by linarith)⟩

private lemma norm_eval_sub_le_sum_range {P Q : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N)
    (hQ : Q.natDegree ≤ N) {B : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ B) :
    ‖P.eval ζ - Q.eval ζ‖ ≤ ∑ m ∈ Finset.range (N + 1), ‖P.coeff m - Q.coeff m‖ * B ^ m := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) ζ, eval_eq_sum_range' (Nat.lt_succ_of_le hQ) ζ,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [← sub_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζ m) (norm_nonneg _)

private lemma eventually_finsum_eval_ball_eq {F : ℂ → ℂ[X]} {N : ℕ} {u₀ c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hdeg : ∀ u, (F u).natDegree ≤ N)
    (hcont : ∀ m, Continuous (fun u ↦ (F u).coeff m))
    (hsphere : ∀ ζ ∈ sphere c r, (F u₀).eval ζ ≠ 0) :
    ∀ᶠ u in 𝓝 u₀,
      (∑ᶠ ζ ∈ ball c r, analyticOrderNatAt (fun w ↦ (F u).eval w) ζ) =
        ∑ᶠ ζ ∈ ball c r, analyticOrderNatAt (fun w ↦ (F u₀).eval w) ζ := by
  obtain ⟨δ, hδ, hδ_min⟩ := exists_min_norm_on_sphere hr hsphere
  let g : ℂ → ℝ := fun u ↦
    ∑ m ∈ Finset.range (N + 1), ‖(F u₀).coeff m - (F u).coeff m‖ * (‖c‖ + r) ^ m
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g u₀ = 0 := by simp [g]
  filter_upwards [hg_cont.continuousAt.eventually (gt_mem_nhds (hg0 ▸ hδ))] with u hu
  symm
  refine TauCeti.rouche (analyticOnNhd_eval_poly _ _) (analyticOnNhd_eval_poly _ _) fun ζ hζ ↦ ?_
  have hζB : ‖ζ‖ ≤ ‖c‖ + r := by
    have hd : ‖ζ - c‖ = r := mem_sphere_iff_norm.mp hζ
    linarith [norm_le_norm_sub_add ζ c]
  exact ((norm_eval_sub_le_sum_range (hdeg u₀) (hdeg u) hζB).trans_lt hu).trans_le (hδ_min ζ hζ)

end PolynomialZeroCountHelpers

section OpennessAndInfinity
variable {K L : ℕ}

private lemma continuous_stabilityLeadingCoeff (M : MultiderivMultistep K L) :
    Continuous M.stabilityLeadingCoeff := by
  rw [show M.stabilityLeadingCoeff = _ from funext M.stabilityLeadingCoeff_def]; fun_prop

private lemma continuous_coeff_stabilityPoly (M : MultiderivMultistep K L) (m : ℕ) :
    Continuous (fun q ↦ (M.stabilityPoly q).coeff m) := by
  have heq : (fun q ↦ (M.stabilityPoly q).coeff m) = fun q ↦
      (M.rhoPoly.map (algebraMap ℝ ℂ)).coeff m -
        ∑ i : Fin L, q ^ ((i : ℕ) + 1) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).coeff m := by
    ext q; rw [M.stabilityPoly_def q, coeff_sub, Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul]
  rw [heq]; fun_prop

private lemma stabilityPoly_ne_zero_of_stabilityLeadingCoeff_ne_zero
    {M : MultiderivMultistep K L} {q : ℂ} (hq : M.stabilityLeadingCoeff q ≠ 0) :
    M.stabilityPoly q ≠ 0 := fun h0 ↦
  hq (by simpa [h0] using (M.coeff_stabilityPoly_last q).symm)

/-- Openness of the stability region: $\mathcal{S}(\mathcal{M})$ is an open subset of
$\mathbb{C}$. -/
theorem isOpen_stabilityRegion (M : MultiderivMultistep K L) : IsOpen M.stabilityRegion := by
  rw [isOpen_iff_eventually]
  intro q₀ hq₀
  obtain ⟨hq₀_lead, hq₀_roots⟩ := mem_stabilityRegion_iff.mp hq₀
  have hP₀_ne := stabilityPoly_ne_zero_of_stabilityLeadingCoeff_ne_zero hq₀_lead
  have hP₀_deg := M.natDegree_stabilityPoly_eq_of_stabilityLeadingCoeff_ne_zero hq₀_lead
  have hP₀_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1, (M.stabilityPoly q₀).eval ζ ≠ 0 := fun ζ hζ h0 ↦ by
    linarith [hq₀_roots ζ h0, mem_sphere_zero_iff_norm.mp hζ]
  filter_upwards [(continuous_stabilityLeadingCoeff M).continuousAt.eventually_ne hq₀_lead,
    eventually_finsum_eval_ball_eq zero_le_one M.natDegree_stabilityPoly_le
      (continuous_coeff_stabilityPoly M) hP₀_sphere] with q hq_lead hcnt
  refine mem_stabilityRegion_iff.mpr ⟨hq_lead, fun ζ hζ0 ↦ ?_⟩
  have hPq_ne := stabilityPoly_ne_zero_of_stabilityLeadingCoeff_ne_zero hq_lead
  have hPq_deg := M.natDegree_stabilityPoly_eq_of_stabilityLeadingCoeff_ne_zero hq_lead
  have hcount₀ : (∑ᶠ w ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (fun z ↦ (M.stabilityPoly q₀).eval z) w) = K := by
    rw [finsum_eval_eq_natDegree_of_roots_mem hP₀_ne
      (fun z hz ↦ mem_ball_zero_iff.mpr (hq₀_roots z hz)), hP₀_deg]
  exact mem_ball_zero_iff.mp (roots_mem_of_natDegree_le_finsum_eval hPq_ne
    (by rw [hcnt, hcount₀, hPq_deg]) hζ0)

private noncomputable def reciprocalStabilityPoly (M : MultiderivMultistep K L) (u : ℂ) : ℂ[X] :=
  (∑ i : Fin L, C (u ^ (L - ((i : ℕ) + 1))) * (M.sigmaPoly i).map (algebraMap ℝ ℂ)) -
    C (u ^ L) * M.rhoPoly.map (algebraMap ℝ ℂ)

/-- Stability near $\infty$: if $L \ge 1$, the top-derivative leading coefficient
$\beta^{(L)}_K \ne 0$ (indexed at `⟨L - 1, _⟩ : Fin L`), and every complex root of $\sigma_L$
(`M.sigmaPoly ⟨L - 1, _⟩`) lies in the open unit disk $\{|\zeta| < 1\}$, then
$\{q \in \mathbb{C} : |q| > R\} \subseteq \mathcal{S}(\mathcal{M})$ for some $R > 0$. -/
theorem exists_pos_mem_stabilityRegion_of_norm_gt {M : MultiderivMultistep K L} (hL : 0 < L)
    (hβ : M.beta ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ (Fin.last K) ≠ 0)
    (hσ : ∀ ζ : ℂ, aeval ζ (M.sigmaPoly ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) = 0 → ‖ζ‖ < 1) :
    ∃ R > 0, ∀ q : ℂ, R < ‖q‖ → q ∈ M.stabilityRegion := by
  let iL : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
  have hrev_zero : reciprocalStabilityPoly M 0 = (M.sigmaPoly iL).map (algebraMap ℝ ℂ) := by
    rw [reciprocalStabilityPoly, zero_pow hL.ne', map_zero, zero_mul, sub_zero,
      Finset.sum_eq_single iL]
    · simp [show L - ((iL : ℕ) + 1) = 0 by simp [iL]; omega]
    · intro i _ hne
      have hval : (i : ℕ) ≠ L - 1 := fun h ↦ hne (Fin.ext h)
      simp [zero_pow (show L - ((i : ℕ) + 1) ≠ 0 by have := i.isLt; omega)]
    · intro h; exact False.elim (h (Finset.mem_univ iL))
  have hrev_inv : ∀ {q : ℂ}, q ≠ 0 →
      reciprocalStabilityPoly M q⁻¹ = C (-(q ^ L)⁻¹) * M.stabilityPoly q := fun {q} hq ↦ by
    have hsum_eq : ∑ i : Fin L,
        C (q⁻¹ ^ (L - ((i : ℕ) + 1))) * (M.sigmaPoly i).map (algebraMap ℝ ℂ) =
        C ((q ^ L)⁻¹) * ∑ i : Fin L, C (q ^ ((i : ℕ) + 1)) *
          (M.sigmaPoly i).map (algebraMap ℝ ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow_aux : ∀ {m : ℕ}, m ≤ L → q⁻¹ ^ (L - m) = (q ^ L)⁻¹ * q ^ m := fun {m} hm ↦ by
        have hadd : q ^ L = q ^ (L - m) * q ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
        rw [inv_pow, hadd, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero m hq), one_mul]
      rw [← mul_assoc, ← map_mul, hpow_aux i.isLt]
    rw [reciprocalStabilityPoly, M.stabilityPoly_def q, hsum_eq, inv_pow, map_neg]; ring
  have hrev_deg : ∀ u, (reciprocalStabilityPoly M u).natDegree ≤ K := fun u ↦
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦
        (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans (M.natDegree_sigmaPoly_le i))))
      ((natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans M.natDegree_rhoPoly_le)))
  have hrev_cont : ∀ m, Continuous (fun u ↦ (reciprocalStabilityPoly M u).coeff m) := fun m ↦ by
    have heq : (fun u ↦ (reciprocalStabilityPoly M u).coeff m) = fun u ↦
        (∑ i : Fin L, u ^ (L - ((i : ℕ) + 1)) *
          ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).coeff m) -
          u ^ L * (M.rhoPoly.map (algebraMap ℝ ℂ)).coeff m := by
      ext u; rw [reciprocalStabilityPoly, coeff_sub, Polynomial.finsetSum_coeff]
      simp only [coeff_C_mul]
    rw [heq]; fun_prop
  have hβC : (M.beta iL (Fin.last K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have h0_coeff : (reciprocalStabilityPoly M 0).coeff K = (M.beta iL (Fin.last K) : ℂ) := by
    have hck : (M.sigmaPoly iL).coeff K = M.beta iL (Fin.last K) := by
      simpa only [Fin.val_last] using M.coeff_sigmaPoly iL (Fin.last K)
    rw [hrev_zero, coeff_map, hck, Complex.coe_algebraMap]
  have h0_ne : reciprocalStabilityPoly M 0 ≠ 0 := fun h0 ↦ hβC (by simpa [h0] using h0_coeff.symm)
  have h0_deg : (reciprocalStabilityPoly M 0).natDegree = K :=
    le_antisymm (hrev_deg 0) (le_natDegree_of_ne_zero (h0_coeff.symm ▸ hβC))
  have h0_roots : ∀ ζ : ℂ, (reciprocalStabilityPoly M 0).eval ζ = 0 → ‖ζ‖ < 1 := by
    intro ζ hζ; rw [hrev_zero, eval_map_algebraMap] at hζ; exact hσ ζ hζ
  have h0_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1, (reciprocalStabilityPoly M 0).eval ζ ≠ 0 :=
    fun ζ hζ h0 ↦ by linarith [h0_roots ζ h0, mem_sphere_zero_iff_norm.mp hζ]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (((hrev_cont K).continuousAt.eventually_ne (h0_coeff.symm ▸ hβC)).and
      (eventually_finsum_eval_ball_eq zero_le_one hrev_deg hrev_cont h0_sphere))
  refine ⟨r⁻¹, inv_pos.mpr hr, fun q hqR ↦ ?_⟩
  have hq_ne : q ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hr).trans hqR)
  obtain ⟨hu_coeff, hu_count⟩ :=
    hball (by rw [dist_zero_right, norm_inv]; exact inv_lt_of_inv_lt₀ hr hqR)
  have hqL_ne : -(q ^ L)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero L hq_ne))
  have hq_lead : M.stabilityLeadingCoeff q ≠ 0 := by
    rw [hrev_inv hq_ne, coeff_C_mul, M.coeff_stabilityPoly_last q] at hu_coeff
    exact right_ne_zero_of_mul hu_coeff
  refine mem_stabilityRegion_iff.mpr ⟨hq_lead, fun ζ hζ0 ↦ ?_⟩
  have hrev_ne : reciprocalStabilityPoly M q⁻¹ ≠ 0 := fun h0 ↦ hu_coeff (by simp [h0])
  have hrev_q_deg : (reciprocalStabilityPoly M q⁻¹).natDegree = K := by
    rw [hrev_inv hq_ne, natDegree_C_mul hqL_ne,
      M.natDegree_stabilityPoly_eq_of_stabilityLeadingCoeff_ne_zero hq_lead]
  have hcount₀ : (∑ᶠ w ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (fun z ↦ (reciprocalStabilityPoly M 0).eval z) w) = K := by
    rw [finsum_eval_eq_natDegree_of_roots_mem h0_ne
      (fun z hz ↦ mem_ball_zero_iff.mpr (h0_roots z hz)), h0_deg]
  have hrev_root : (reciprocalStabilityPoly M q⁻¹).eval ζ = 0 := by
    rw [hrev_inv hq_ne, eval_mul, eval_C, hζ0, mul_zero]
  exact mem_ball_zero_iff.mp (roots_mem_of_natDegree_le_finsum_eval hrev_ne
    (by rw [hu_count, hcount₀, hrev_q_deg]) hrev_root)

/-- For a forward-derivative stencil method with $L \ge 1$ and top-derivative leading coefficient
$\beta^{(L)}_K \ne 0$ (indexed at `⟨L - 1, _⟩ : Fin L`), there exists $R > 0$ such that
$\{q \in \mathbb{C} : |q| > R\} \subseteq \mathcal{S}(\mathcal{M})$. -/
theorem IsForwardDerivativeStencil.exists_pos_mem_stabilityRegion_of_norm_gt
    {M : MultiderivMultistep K L} (hL : 0 < L) (hsten : M.IsForwardDerivativeStencil)
    (hβ : M.beta ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ (Fin.last K) ≠ 0) :
    ∃ R > 0, ∀ q : ℂ, R < ‖q‖ → q ∈ M.stabilityRegion := by
  refine M.exists_pos_mem_stabilityRegion_of_norm_gt hL hβ fun ζ hζ ↦ ?_
  rw [hsten.sigmaPoly_eq] at hζ
  simp only [map_mul, aeval_C, Complex.coe_algebraMap, map_pow, aeval_X, mul_eq_zero,
    Complex.ofReal_eq_zero] at hζ
  have hpow : ζ ^ K = 0 := hζ.resolve_left hβ
  rcases eq_or_ne K 0 with rfl | _
  · simp at hpow
  · simp [eq_zero_of_pow_eq_zero hpow]

end OpennessAndInfinity

section GearStiffStabilityDefs
variable {K L : ℕ}

/-- Open left-half-plane sector
$S_\alpha = \{q \in \mathbb{C} : \mathrm{Re}\,q < 0 \text{ and } |\mathrm{Im}\,q| <
(\tan \alpha)(-\mathrm{Re}\,q)\}$. -/
noncomputable def stabilitySector (α : ℝ) : Set ℂ :=
  {q : ℂ | q.re < 0 ∧ |q.im| < Real.tan α * (-q.re)}

/-- Definitional unfolding of `stabilitySector`. -/
lemma stabilitySector_def (α : ℝ) :
    stabilitySector α = {q : ℂ | q.re < 0 ∧ |q.im| < Real.tan α * (-q.re)} := by rfl

@[simp, grind =] lemma mem_stabilitySector_iff {α : ℝ} {q : ℂ} :
    q ∈ stabilitySector α ↔ q.re < 0 ∧ |q.im| < Real.tan α * (-q.re) := by exact Iff.rfl

/-- $A(\alpha)$-stability of a $(K, L)$ multiderivative linear multistep method: the open sector
`stabilitySector α` is contained in $\mathcal{S}(\mathcal{M})$. -/
def IsAAlphaStable (M : MultiderivMultistep K L) (α : ℝ) : Prop :=
  ∀ q ∈ stabilitySector α, q ∈ M.stabilityRegion

/-- Definitional unfolding of `IsAAlphaStable`. -/
lemma isAAlphaStable_def (M : MultiderivMultistep K L) (α : ℝ) :
    M.IsAAlphaStable α = (∀ q ∈ stabilitySector α, q ∈ M.stabilityRegion) := by rfl

@[grind =] lemma isAAlphaStable_iff {M : MultiderivMultistep K L} {α : ℝ} :
    M.IsAAlphaStable α ↔ ∀ q ∈ stabilitySector α, q ∈ M.stabilityRegion := by exact Iff.rfl

/-- Every $A$-stable method is $A(\alpha)$-stable for any angle $\alpha \in \mathbb{R}$. -/
theorem IsAStable.isAAlphaStable {M : MultiderivMultistep K L} (hM : M.IsAStable) (α : ℝ) :
    M.IsAAlphaStable α :=
  fun q hq ↦ isAStable_iff.mp hM q (mem_stabilitySector_iff.mp hq).1

/-- $A(\alpha)$-stability is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isAAlphaStable_smul_iff {M : MultiderivMultistep K L} {α : ℝ} {c : ℝ}
    (hc : c ≠ 0) : (c • M).IsAAlphaStable α ↔ M.IsAAlphaStable α := by
  simp [isAAlphaStable_iff, hc]

/-- Gear stiff stability of a $(K, L)$ multiderivative linear multistep method: existence of
parameters $D > 0$, $a \in (0, D)$, $\theta > 0$, and $\alpha \in (0, \pi / 2)$ ensuring stiff
half-plane stability ($\mathrm{Re}\,q < -D$), intermediate strip and origin-sector stability, and a
simple principal root map $\zeta_1$ with $\zeta_1(0) = 1$ strictly dominating all other roots on
the origin rectangle $\{|\mathrm{Re}\,q| < a,\; |\mathrm{Im}\,q| < \theta\}$. -/
def IsStifflyStable (M : MultiderivMultistep K L) : Prop :=
  ∃ D > 0, ∃ a ∈ Set.Ioo 0 D, ∃ θ > 0, ∃ α ∈ Set.Ioo 0 (Real.pi / 2),
    (∀ q : ℂ, q.re < -D → q ∈ M.stabilityRegion) ∧
    (∀ q : ℂ, -D ≤ q.re → q.re ≤ -a → |q.im| < θ → q ∈ M.stabilityRegion) ∧
    (∀ q : ℂ, -a ≤ q.re → q.re < 0 → |q.im| < Real.tan α * (-q.re) → q ∈ M.stabilityRegion) ∧
    (∀ q : ℂ, |q.re| < a → |q.im| < θ → M.stabilityLeadingCoeff q ≠ 0) ∧
    ∃ ζ₁ : ℂ → ℂ, ζ₁ 0 = 1 ∧ ∀ q : ℂ, |q.re| < a → |q.im| < θ →
      (M.stabilityPoly q).eval (ζ₁ q) = 0 ∧ (M.stabilityPoly q).derivative.eval (ζ₁ q) ≠ 0 ∧
      (∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ζ ≠ ζ₁ q → ‖ζ‖ < ‖ζ₁ q‖)

/-- Definitional unfolding of `IsStifflyStable`. -/
lemma isStifflyStable_def (M : MultiderivMultistep K L) :
    M.IsStifflyStable = (∃ D > 0, ∃ a ∈ Set.Ioo 0 D, ∃ θ > 0, ∃ α ∈ Set.Ioo 0 (Real.pi / 2),
      (∀ q : ℂ, q.re < -D → q ∈ M.stabilityRegion) ∧
      (∀ q : ℂ, -D ≤ q.re → q.re ≤ -a → |q.im| < θ → q ∈ M.stabilityRegion) ∧
      (∀ q : ℂ, -a ≤ q.re → q.re < 0 → |q.im| < Real.tan α * (-q.re) → q ∈ M.stabilityRegion) ∧
      (∀ q : ℂ, |q.re| < a → |q.im| < θ → M.stabilityLeadingCoeff q ≠ 0) ∧
      ∃ ζ₁ : ℂ → ℂ, ζ₁ 0 = 1 ∧ ∀ q : ℂ, |q.re| < a → |q.im| < θ →
        (M.stabilityPoly q).eval (ζ₁ q) = 0 ∧ (M.stabilityPoly q).derivative.eval (ζ₁ q) ≠ 0 ∧
        (∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ζ ≠ ζ₁ q → ‖ζ‖ < ‖ζ₁ q‖)) := by rfl

@[grind =] lemma isStifflyStable_iff {M : MultiderivMultistep K L} :
    M.IsStifflyStable ↔ ∃ D > 0, ∃ a ∈ Set.Ioo 0 D, ∃ θ > 0, ∃ α ∈ Set.Ioo 0 (Real.pi / 2),
      (∀ q : ℂ, q.re < -D → q ∈ M.stabilityRegion) ∧
      (∀ q : ℂ, -D ≤ q.re → q.re ≤ -a → |q.im| < θ → q ∈ M.stabilityRegion) ∧
      (∀ q : ℂ, -a ≤ q.re → q.re < 0 → |q.im| < Real.tan α * (-q.re) → q ∈ M.stabilityRegion) ∧
      (∀ q : ℂ, |q.re| < a → |q.im| < θ → M.stabilityLeadingCoeff q ≠ 0) ∧
      ∃ ζ₁ : ℂ → ℂ, ζ₁ 0 = 1 ∧ ∀ q : ℂ, |q.re| < a → |q.im| < θ →
        (M.stabilityPoly q).eval (ζ₁ q) = 0 ∧ (M.stabilityPoly q).derivative.eval (ζ₁ q) ≠ 0 ∧
        (∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ζ ≠ ζ₁ q → ‖ζ‖ < ‖ζ₁ q‖) := by
  exact Iff.rfl

private lemma IsStifflyStable.smul_of_ne_zero {M : MultiderivMultistep K L}
    (hM : M.IsStifflyStable) {c : ℝ} (hc : c ≠ 0) : (c • M).IsStifflyStable := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  obtain ⟨D, hD, a, ha, θ, hθ, α, hα, hhalf, hstrip, hsec, hlead, ζ₁, hζ₁0, hprin⟩ := hM
  refine ⟨D, hD, a, ha, θ, hθ, α, hα,
    fun q hq ↦ by rw [M.stabilityRegion_smul hc]; exact hhalf q hq,
    fun q h1 h2 h3 ↦ by rw [M.stabilityRegion_smul hc]; exact hstrip q h1 h2 h3,
    fun q h1 h2 h3 ↦ by rw [M.stabilityRegion_smul hc]; exact hsec q h1 h2 h3,
    fun q h1 h2 ↦ by rw [stabilityLeadingCoeff_smul]; exact mul_ne_zero hcC (hlead q h1 h2),
    ζ₁, hζ₁0, fun q h1 h2 ↦ ?_⟩
  obtain ⟨hr0, hrd, hrdom⟩ := hprin q h1 h2
  refine ⟨by rw [stabilityPoly_smul, eval_smul, smul_eq_mul, hr0, mul_zero],
    by rw [stabilityPoly_smul, derivative_smul, eval_smul, smul_eq_mul]; exact mul_ne_zero hcC hrd,
    fun ζ hζ hne ↦ ?_⟩
  rw [stabilityPoly_smul, eval_smul, smul_eq_mul, mul_eq_zero] at hζ
  exact hrdom ζ (hζ.resolve_left hcC) hne

/-- Gear stiff stability is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isStifflyStable_smul_iff {M : MultiderivMultistep K L} {c : ℝ} (hc : c ≠ 0) :
    (c • M).IsStifflyStable ↔ M.IsStifflyStable :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul_of_ne_zero (inv_ne_zero hc),
    fun h ↦ h.smul_of_ne_zero hc⟩

end GearStiffStabilityDefs

section JeltschMeneguette
variable {K L : ℕ}

/-- Every Gear stiffly stable method is $A_0$-stable. -/
theorem IsStifflyStable.isA0Stable {M : MultiderivMultistep K L} (hM : M.IsStifflyStable) :
    M.IsA0Stable := by
  obtain ⟨D, _, a, ⟨_, _⟩, θ, hθ, α, ⟨hα0, hαpi⟩, hhalf, hstrip, hsec, _, _⟩ := hM
  have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hαpi
  refine isA0Stable_iff.mpr fun x hx ↦ ?_
  rcases lt_or_ge x (-D) with hxD | hxD
  · exact hhalf (x : ℂ) (by simpa using hxD)
  · rcases le_or_gt x (-a) with hxa | hxa
    · exact hstrip (x : ℂ) (by simpa using hxD) (by simpa using hxa) (by simpa using hθ)
    · exact hsec (x : ℂ) (by simpa using hxa.le) (by simpa using hx)
        (by simpa using mul_pos htan (neg_pos.mpr hx))

/-- Every Gear stiffly stable method is strongly stable. -/
theorem IsStifflyStable.isStronglyStable {M : MultiderivMultistep K L} (hM : M.IsStifflyStable) :
    M.IsStronglyStable := by
  obtain ⟨_, _, a, ⟨ha0, _⟩, θ, hθ, _, _, _, _, _, hlead, ζ₁, hζ₁0, hprin⟩ := hM
  have h0a : |(0 : ℂ).re| < a := by simpa using ha0
  have h0θ : |(0 : ℂ).im| < θ := by simpa using hθ
  have hαK : M.alpha (Fin.last K) ≠ 0 := by
    have hl := hlead 0 h0a h0θ
    rwa [M.stabilityLeadingCoeff_zero, ne_eq, Complex.ofReal_eq_zero] at hl
  obtain ⟨hr0, hrd, hrdom⟩ := hprin 0 h0a h0θ
  rw [hζ₁0, M.stabilityPoly_zero] at hr0 hrd hrdom
  refine isStronglyStable_iff.mpr ⟨hαK, ?_, ?_, ?_⟩
  · rwa [← eval_map_algebraMap]
  · rw [derivative_map, eval_map_algebraMap] at hrd; exact hrd
  · intro ζ hζ hne; rw [← eval_map_algebraMap] at hζ; simpa using hrdom ζ hζ hne

/-- Every Gear stiffly stable method is $A(\alpha_0)$-stable for some
$\alpha_0 \in (0, \pi / 2)$. -/
theorem IsStifflyStable.exists_isAAlphaStable {M : MultiderivMultistep K L}
    (hM : M.IsStifflyStable) : ∃ α₀ ∈ Set.Ioo 0 (Real.pi / 2), M.IsAAlphaStable α₀ := by
  obtain ⟨D, hD, a, ⟨_, _⟩, θ, hθ, α, ⟨hα0, hαpi⟩, hhalf, hstrip, hsec, _, _⟩ := hM
  set m : ℝ := min (Real.tan α) (θ / D)
  have hm_pos : 0 < m := lt_min (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hαpi) (div_pos hθ hD)
  refine ⟨Real.arctan m, ⟨Real.arctan_pos.mpr hm_pos, Real.arctan_lt_pi_div_two m⟩,
    isAAlphaStable_iff.mpr fun q hq ↦ ?_⟩
  obtain ⟨hqre, hqim⟩ := mem_stabilitySector_iff.mp hq
  rw [Real.tan_arctan] at hqim
  rcases lt_or_ge q.re (-D) with hqD | hqD
  · exact hhalf q hqD
  · rcases le_or_gt q.re (-a) with hqa | hqa
    · refine hstrip q hqD hqa (hqim.trans_le ?_)
      calc m * (-q.re) ≤ (θ / D) * (-q.re) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ (θ / D) * D := mul_le_mul_of_nonneg_left (by linarith) (div_pos hθ hD).le
        _ = θ := div_mul_cancel₀ θ hD.ne'
    · exact hsec q hqa.le hqre
        (hqim.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))

private lemma exists_rho_separation_radii {M : MultiderivMultistep K L}
    (hstrong : M.IsStronglyStable) :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Set.Ioo (0 : ℝ) (1 - r₁),
      ∃ Q : ℂ[X], ∃ m_Q > (0 : ℝ),
        M.rhoPoly.map (algebraMap ℝ ℂ) = (X - 1) * Q ∧
        Q.eval 1 = (M.rhoPoly.map (algebraMap ℝ ℂ)).derivative.eval 1 ∧
        (∀ ζ ∈ closedBall (1 : ℂ) ε₁, m_Q ≤ ‖Q.eval ζ‖) ∧
        (∀ ζ ∈ sphere (0 : ℂ) r₁, (M.stabilityPoly 0).eval ζ ≠ 0) ∧
        (∀ ζ ∈ sphere (1 : ℂ) ε₁, (M.stabilityPoly 0).eval ζ ≠ 0) ∧
        (∑ᶠ ζ ∈ ball (0 : ℂ) r₁,
          analyticOrderNatAt (fun w ↦ (M.rhoPoly.map (algebraMap ℝ ℂ)).eval w) ζ) = K - 1 ∧
        (∑ᶠ ζ ∈ ball (1 : ℂ) ε₁,
          analyticOrderNatAt (fun w ↦ (M.rhoPoly.map (algebraMap ℝ ℂ)).eval w) ζ) = 1 := by
  classical
  obtain ⟨hαK, hρ1_aeval, hρ'1_aeval, hρ_other⟩ := isStronglyStable_iff.mp hstrong
  set ρC : ℂ[X] := M.rhoPoly.map (algebraMap ℝ ℂ) with hρC_def
  have hαKC : (M.alpha (Fin.last K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαK
  have hρC_coeff : ρC.coeff K = (M.alpha (Fin.last K) : ℂ) := by
    have hck : M.rhoPoly.coeff K = M.alpha (Fin.last K) := by
      simpa only [Fin.val_last] using M.coeff_rhoPoly (Fin.last K)
    rw [hρC_def, coeff_map, hck, Complex.coe_algebraMap]
  have hρC_ne : ρC ≠ 0 := fun h0 ↦ hαKC (by simpa [h0] using hρC_coeff.symm)
  have hρC_deg : ρC.natDegree = K :=
    le_antisymm ((natDegree_map_le).trans M.natDegree_rhoPoly_le)
      (le_natDegree_of_ne_zero (hρC_coeff.symm ▸ hαKC))
  have hρ1 : ρC.eval 1 = 0 := by rw [hρC_def, eval_map_algebraMap]; exact hρ1_aeval
  have hρ'1 : ρC.derivative.eval 1 ≠ 0 := by
    rw [hρC_def, derivative_map, eval_map_algebraMap]; exact hρ'1_aeval
  have hρ_mult1 : ρC.rootMultiplicity 1 = 1 :=
    rootMultiplicity_eq_one_of_eval_zero_of_deriv_ne_zero hρ1 hρ'1
  obtain ⟨Q, hρQ⟩ := dvd_iff_isRoot.mpr (by simpa using hρ1 : ρC.IsRoot 1)
  have hρQ' : ρC = (X - 1) * Q := by simpa using hρQ
  have hQ1 : Q.eval 1 = ρC.derivative.eval 1 := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval 1) hρQ'
    simp [derivative_mul] at hd; exact hd.symm
  have hQ1_ne : Q.eval 1 ≠ 0 := hQ1.symm ▸ hρ'1
  let Z : Finset ℂ := ρC.roots.toFinset.erase 1
  have hZ_lt : ∀ ζ ∈ Z, ‖ζ‖ < 1 := fun ζ hζ ↦ by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hζ
    have h0 : ρC.eval ζ = 0 := (mem_roots hρC_ne).mp (Multiset.mem_toFinset.mp hmem)
    exact hρ_other ζ (by rwa [← eval_map_algebraMap, ← hρC_def]) hne
  let r₀ : ℝ := if hZ : Z.Nonempty then (Z.sup' hZ (fun ζ ↦ ‖ζ‖) + 1) / 2 else 1 / 2
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [r₀]; split_ifs with hZ
    · obtain ⟨z₀, hz₀⟩ := hZ
      have h0 : 0 ≤ Z.sup' ⟨z₀, hz₀⟩ (fun ζ ↦ ‖ζ‖) :=
        (norm_nonneg z₀).trans (Finset.le_sup' (fun ζ ↦ ‖ζ‖) hz₀)
      have h1 : Z.sup' ⟨z₀, hz₀⟩ (fun ζ ↦ ‖ζ‖) < 1 := (Finset.sup'_lt_iff ⟨z₀, hz₀⟩).mpr hZ_lt
      exact ⟨by linarith, by linarith⟩
    · norm_num
  have hZ_r₀ : ∀ ζ : ℂ, ρC.eval ζ = 0 → ζ ≠ 1 → ‖ζ‖ < r₀ := fun ζ h0 hne ↦ by
    have hζZ : ζ ∈ Z :=
      Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr ((mem_roots hρC_ne).mpr h0)⟩
    have hZ_ne : Z.Nonempty := ⟨ζ, hζZ⟩
    have hle : ‖ζ‖ ≤ Z.sup' hZ_ne (fun w ↦ ‖w‖) := Finset.le_sup' (fun w ↦ ‖w‖) hζZ
    have hlt1 : Z.sup' hZ_ne (fun w ↦ ‖w‖) < 1 := (Finset.sup'_lt_iff hZ_ne).mpr hZ_lt
    have hr₀_eq : r₀ = (Z.sup' hZ_ne (fun w ↦ ‖w‖) + 1) / 2 := by simp [r₀, hZ_ne]
    linarith
  set r₁ : ℝ := (1 + 2 * r₀) / 3 with hr₁_def
  have hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀_mem.1], by linarith [hr₀_mem.2]⟩
  have hr₀_lt_r₁ : r₀ < r₁ := by linarith [hr₀_mem.2]
  set m_Q : ℝ := ‖Q.eval 1‖ / 2
  have hm_Q_pos : 0 < m_Q := half_pos (norm_pos_iff.mpr hQ1_ne)
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.eventually_nhds_iff.mp
    (Q.continuous.norm.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hQ1_ne))))
  set ε₁ : ℝ := min ((1 - r₀) / 3) (ε₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith [hr₀_mem.2]) (half_pos hε₀)
  have hε₁_lt : ε₁ < 1 - r₁ := by
    have hle : ε₁ ≤ (1 - r₀) / 3 := min_le_left _ _
    linarith [hr₀_mem.2]
  have hmQ_on : ∀ ζ ∈ closedBall (1 : ℂ) ε₁, m_Q ≤ ‖Q.eval ζ‖ := fun ζ hζ ↦
    (hε₀_ball ((mem_closedBall.mp hζ).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₀)))).le
  refine ⟨r₁, hr₁_mem, ε₁, ⟨hε₁_pos, hε₁_lt⟩, Q, m_Q, hm_Q_pos, hρQ', hQ1, hmQ_on, ?_, ?_, ?_, ?_⟩
  · rw [M.stabilityPoly_zero, ← hρC_def]
    intro ζ hζ h0
    by_cases h1 : ζ = 1
    · subst h1; linarith [mem_sphere_zero_iff_norm.mp hζ, norm_one (α := ℂ), hr₁_mem.2]
    · linarith [mem_sphere_zero_iff_norm.mp hζ, hZ_r₀ ζ h0 h1]
  · rw [M.stabilityPoly_zero, ← hρC_def]
    intro ζ hζ h0
    rw [hρQ', eval_mul, eval_sub, eval_X, eval_one, mul_eq_zero] at h0
    rcases h0 with hsub | hQ0
    · have hd := mem_sphere_iff_norm.mp hζ; rw [hsub, norm_zero] at hd; linarith
    · have hge := hmQ_on ζ (sphere_subset_closedBall hζ); rw [hQ0, norm_zero] at hge; linarith
  · have hZ_sub : ((ρC.roots.toFinset.erase 1 : Finset ℂ) : Set ℂ) ⊆ ball (0 : ℂ) r₁ :=
      fun ζ hζ ↦ by
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hζ
        simpa using (hZ_r₀ ζ ((mem_roots hρC_ne).mp (Multiset.mem_toFinset.mp hmem)) hne).trans
          hr₀_lt_r₁
    have hZ_supp : ∀ ζ ∈ ball (0 : ℂ) r₁, ρC.eval ζ = 0 → ζ ∈ ρC.roots.toFinset.erase 1 :=
      fun ζ hζ h0 ↦ Finset.mem_erase.mpr ⟨by
        rintro rfl; rw [mem_ball_zero_iff, norm_one] at hζ; linarith [hr₁_mem.2],
        Multiset.mem_toFinset.mpr ((mem_roots hρC_ne).mpr h0)⟩
    rw [finsum_eval_eq_sum_of_subset hρC_ne hZ_sub hZ_supp]
    have h1_mem : (1 : ℂ) ∈ ρC.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots hρC_ne).mpr hρ1)
    have htot : ∑ ζ ∈ ρC.roots.toFinset, ρC.rootMultiplicity ζ = K := by
      rw [← finsum_eval_eq_sum_of_subset hρC_ne (Set.subset_univ _)
          (fun ζ _ h0 ↦ Multiset.mem_toFinset.mpr ((mem_roots hρC_ne).mpr h0)),
        finsum_eval_eq_natDegree_of_roots_mem hρC_ne (fun _ _ ↦ Set.mem_univ _), hρC_deg]
    have hadd := Finset.sum_erase_add ρC.roots.toFinset (fun ζ ↦ ρC.rootMultiplicity ζ) h1_mem
    rw [htot, hρ_mult1] at hadd; omega
  · have h1_sub : (({1} : Finset ℂ) : Set ℂ) ⊆ ball (1 : ℂ) ε₁ := fun ζ hζ ↦ by
      rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hζ)]; exact mem_ball_self hε₁_pos
    have h1_supp : ∀ ζ ∈ ball (1 : ℂ) ε₁, ρC.eval ζ = 0 → ζ ∈ ({1} : Finset ℂ) :=
      fun ζ hζ h0 ↦ by
        rw [Finset.mem_singleton]; by_contra hne
        have hd : ‖ζ - 1‖ < ε₁ := mem_ball_iff_norm.mp hζ
        have htri : 1 - ‖ζ‖ ≤ ‖(1 : ℂ) - ζ‖ := by simpa using norm_sub_norm_le (1 : ℂ) ζ
        rw [norm_sub_rev] at hd; linarith [hZ_r₀ ζ h0 hne]
    rw [finsum_eval_eq_sum_of_subset hρC_ne h1_sub h1_supp, Finset.sum_singleton, hρ_mult1]

private lemma exists_principal_root_branch_of_isStronglyStable {M : MultiderivMultistep K L}
    (hK : 1 ≤ K) (hstrong : M.IsStronglyStable) {D : ℝ} (hD : 0 < D) :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Set.Ioo (0 : ℝ) (1 - r₁),
      ∃ Q : ℂ[X], ∃ m_Q > (0 : ℝ), ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (min 1 D),
      ∃ ζ₁ : ℂ → ℂ,
        M.rhoPoly.map (algebraMap ℝ ℂ) = (X - 1) * Q ∧
        Q.eval 1 = (M.rhoPoly.map (algebraMap ℝ ℂ)).derivative.eval 1 ∧
        (∀ ζ ∈ closedBall (1 : ℂ) ε₁, m_Q ≤ ‖Q.eval ζ‖) ∧
        ζ₁ 0 = 1 ∧
        (∀ q : ℂ, ‖q‖ < δ₀ →
          M.stabilityLeadingCoeff q ≠ 0 ∧ ζ₁ q ∈ ball (1 : ℂ) ε₁ ∧
          (M.stabilityPoly q).eval (ζ₁ q) = 0 ∧
          (M.stabilityPoly q).derivative.eval (ζ₁ q) ≠ 0 ∧
          (∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ζ ≠ ζ₁ q → ‖ζ‖ < r₁)) := by
  classical
  obtain ⟨r₁, hr₁_mem, ε₁, hε₁_mem, Q, m_Q, hm_Q_pos, hρQ, hQ1, hmQ_on,
    hsph_r₁, hsph_ε₁, hcnt_r₁, hcnt_ε₁⟩ := exists_rho_separation_radii hstrong
  have h0_lead : M.stabilityLeadingCoeff 0 ≠ 0 := by
    rw [M.stabilityLeadingCoeff_zero]
    exact Complex.ofReal_ne_zero.mpr (isStronglyStable_iff.mp hstrong).1
  obtain ⟨δ_raw, hδ_raw, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_stabilityLeadingCoeff M).continuousAt.eventually_ne h0_lead).and
      ((eventually_finsum_eval_ball_eq hr₁_mem.1.le M.natDegree_stabilityPoly_le
          (continuous_coeff_stabilityPoly M) hsph_r₁).and
        (eventually_finsum_eval_ball_eq hε₁_mem.1.le M.natDegree_stabilityPoly_le
          (continuous_coeff_stabilityPoly M) hsph_ε₁)))
  set δ₀ : ℝ := min (δ_raw / 2) (min 1 D / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_raw) (half_pos (lt_min zero_lt_one hD))
  have hδ₀_lt_min : δ₀ < min 1 D :=
    (min_le_right _ _).trans_lt (half_lt_self (lt_min zero_lt_one hD))
  have hδ₀_lt_raw : δ₀ < δ_raw := (min_le_left _ _).trans_lt (half_lt_self hδ_raw)
  let ζ₁ : ℂ → ℂ := fun q ↦
    if h : ∃ z ∈ ball (1 : ℂ) ε₁, (M.stabilityPoly q).eval z = 0 then h.choose else 1
  have hζ₁_zero : ζ₁ 0 = 1 := by
    have hP0_ne := stabilityPoly_ne_zero_of_stabilityLeadingCoeff_ne_zero h0_lead
    have h0_ε₁ : (∑ᶠ ζ ∈ ball (1 : ℂ) ε₁,
        analyticOrderNatAt (fun w ↦ (M.stabilityPoly 0).eval w) ζ) = 1 := by
      rwa [M.stabilityPoly_zero]
    obtain ⟨⟨z, ⟨hz_ball, hz_root⟩, hz_uniq⟩, _⟩ :=
      existsUnique_root_of_finsum_eval_eq_one hP0_ne h0_ε₁
    have hex : ∃ w ∈ ball (1 : ℂ) ε₁, (M.stabilityPoly 0).eval w = 0 := ⟨z, hz_ball, hz_root⟩
    have h1_root : (M.stabilityPoly 0).eval 1 = 0 := by
      rw [M.stabilityPoly_zero, eval_map_algebraMap]; exact (isStronglyStable_iff.mp hstrong).2.1
    have hchoose : ζ₁ 0 = hex.choose := by dsimp only [ζ₁]; split_ifs; rfl
    calc ζ₁ 0 = hex.choose := hchoose
      _ = z := hz_uniq hex.choose hex.choose_spec
      _ = 1 := (hz_uniq 1 ⟨mem_ball_self hε₁_mem.1, h1_root⟩).symm
  refine ⟨r₁, hr₁_mem, ε₁, hε₁_mem, Q, m_Q, hm_Q_pos, δ₀, ⟨hδ₀_pos, hδ₀_lt_min⟩, ζ₁,
    hρQ, hQ1, hmQ_on, hζ₁_zero, fun q hq ↦ ?_⟩
  obtain ⟨hq_lead, hq_r₁, hq_ε₁⟩ := hδ_ball (by simpa using hq.trans hδ₀_lt_raw)
  rw [M.stabilityPoly_zero, hcnt_r₁] at hq_r₁
  rw [M.stabilityPoly_zero, hcnt_ε₁] at hq_ε₁
  have hPq_ne := stabilityPoly_ne_zero_of_stabilityLeadingCoeff_ne_zero hq_lead
  have hPq_deg := M.natDegree_stabilityPoly_eq_of_stabilityLeadingCoeff_ne_zero hq_lead
  obtain ⟨⟨z, ⟨hz_ball, hz_root⟩, hz_uniq⟩, hz_simple⟩ :=
    existsUnique_root_of_finsum_eval_eq_one hPq_ne hq_ε₁
  have hex : ∃ w ∈ ball (1 : ℂ) ε₁, (M.stabilityPoly q).eval w = 0 := ⟨z, hz_ball, hz_root⟩
  have hζ₁_eq : ζ₁ q = z :=
    (by dsimp only [ζ₁]; split_ifs; rfl : ζ₁ q = hex.choose).trans
      (hz_uniq hex.choose hex.choose_spec)
  rw [hζ₁_eq]
  refine ⟨hq_lead, hz_ball, hz_root, hz_simple z hz_ball hz_root, fun ζ hζ_root hne ↦ ?_⟩
  let F₁ : Finset ℂ := (M.stabilityPoly q).roots.toFinset.filter (· ∈ ball (0 : ℂ) r₁)
  let F₂ : Finset ℂ := (M.stabilityPoly q).roots.toFinset.filter (· ∈ ball (1 : ℂ) ε₁)
  have hsum₁ : ∑ w ∈ F₁, (M.stabilityPoly q).rootMultiplicity w = K - 1 := by
    rw [← finsum_eval_eq_sum_of_subset hPq_ne (fun w hw ↦ (Finset.mem_filter.mp hw).2)
      (fun w hw h0 ↦ Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hPq_ne).mpr h0), hw⟩), hq_r₁]
  have hsum₂ : ∑ w ∈ F₂, (M.stabilityPoly q).rootMultiplicity w = 1 := by
    rw [← finsum_eval_eq_sum_of_subset hPq_ne (fun w hw ↦ (Finset.mem_filter.mp hw).2)
      (fun w hw h0 ↦ Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hPq_ne).mpr h0), hw⟩), hq_ε₁]
  have hdisj_balls : Disjoint (ball (0 : ℂ) r₁) (ball (1 : ℂ) ε₁) :=
    Metric.ball_disjoint_ball (by rw [dist_zero_left, norm_one]; linarith [hε₁_mem.2])
  have hdisjF : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    Set.disjoint_left.mp hdisj_balls (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
  have hmem_union : ζ ∈ F₁ ∪ F₂ := by
    by_contra hnot
    have hpos : 0 < (M.stabilityPoly q).rootMultiplicity ζ :=
      (rootMultiplicity_pos hPq_ne).mpr hζ_root
    have hle := (M.stabilityPoly q).sum_rootMultiplicity_le_natDegree (insert ζ (F₁ ∪ F₂))
    rw [Finset.sum_insert hnot, Finset.sum_union hdisjF, hsum₁, hsum₂, hPq_deg] at hle; omega
  rcases Finset.mem_union.mp hmem_union with h1 | h2
  · exact mem_ball_zero_iff.mp (Finset.mem_filter.mp h1).2
  · exact absurd (hz_uniq ζ ⟨(Finset.mem_filter.mp h2).2, hζ_root⟩) hne

private lemma eval_map_real_one (P : ℝ[X]) :
    (P.map (algebraMap ℝ ℂ)).eval (1 : ℂ) = Complex.ofReal (Polynomial.eval (1 : ℝ) P) :=
  P.induction_on (fun _ ↦ by simp) (fun _ _ hp hq ↦ by simp [hp, hq]) (fun _ _ _ ↦ by simp)

private lemma exists_principal_root_quad_bound {M : MultiderivMultistep K L}
    (hL : 0 < L) (hcons : M.IsConsistent) {r₁ ε₁ m_Q δ₀ : ℝ} {Q : ℂ[X]} {ζ₁ : ℂ → ℂ}
    (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hε₁ : ε₁ ∈ Set.Ioo (0 : ℝ) (1 - r₁))
    (hm_Q : 0 < m_Q) (hδ₀_lt1 : δ₀ < 1)
    (hρQ : M.rhoPoly.map (algebraMap ℝ ℂ) = (X - 1) * Q)
    (hQ1 : Q.eval 1 = (M.rhoPoly.map (algebraMap ℝ ℂ)).derivative.eval 1)
    (hmQ_on : ∀ ζ ∈ closedBall (1 : ℂ) ε₁, m_Q ≤ ‖Q.eval ζ‖)
    (hbranch : ∀ q : ℂ, ‖q‖ < δ₀ →
      M.stabilityLeadingCoeff q ≠ 0 ∧ ζ₁ q ∈ ball (1 : ℂ) ε₁ ∧
      (M.stabilityPoly q).eval (ζ₁ q) = 0 ∧
      (M.stabilityPoly q).derivative.eval (ζ₁ q) ≠ 0 ∧
      (∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ζ ≠ ζ₁ q → ‖ζ‖ < r₁)) :
    ∃ C₂ > (0 : ℝ), ∀ q : ℂ, ‖q‖ < δ₀ → ‖ζ₁ q - (1 + q)‖ ≤ C₂ * ‖q‖ ^ 2 := by
  classical
  set ρC : ℂ[X] := M.rhoPoly.map (algebraMap ℝ ℂ) with hρC_def
  let i₀ : Fin L := ⟨0, hL⟩
  set σ₀C : ℂ[X] := (M.sigmaPoly i₀).map (algebraMap ℝ ℂ)
  have hcons' := (M.isConsistent_iff hL).mp hcons
  have hσ₀_eq_ρ' : σ₀C.eval 1 = ρC.derivative.eval 1 := by
    rw [hρC_def, derivative_map, eval_map_real_one, eval_map_real_one, hcons'.2]
  have hQ1_ne : Q.eval 1 ≠ 0 := fun h0 ↦ by
    have hle := hmQ_on 1 (mem_closedBall_self hε₁.1.le); rw [h0, norm_zero] at hle; linarith
  have hd_ne : ρC.derivative.eval 1 ≠ 0 := hQ1 ▸ hQ1_ne
  obtain ⟨P₂, hP₂⟩ := dvd_iff_isRoot.mpr (show (Q - C (Q.eval 1)).IsRoot 1 by simp)
  have hQ_exp : Q = C (ρC.derivative.eval 1) + (X - 1) * P₂ := by
    rw [← hQ1]; exact eq_add_of_sub_eq' (by simpa using hP₂)
  obtain ⟨S₁, hS₁⟩ := dvd_iff_isRoot.mpr (show (σ₀C - C (σ₀C.eval 1)).IsRoot 1 by simp)
  have hσ₀_exp : σ₀C = C (ρC.derivative.eval 1) + (X - 1) * S₁ := by
    rw [← hσ₀_eq_ρ']; exact eq_add_of_sub_eq' (by simpa using hS₁)
  choose Bσ hBσ_pos hBσ using fun i : Fin L ↦
    exists_norm_eval_le_on_closedBall ((M.sigmaPoly i).map (algebraMap ℝ ℂ))
      (by norm_num : 0 ≤ (2 : ℝ))
  obtain ⟨BP₂, hBP₂_pos, hBP₂⟩ :=
    exists_norm_eval_le_on_closedBall P₂ (by norm_num : 0 ≤ (2 : ℝ))
  obtain ⟨BS₁, hBS₁_pos, hBS₁⟩ :=
    exists_norm_eval_le_on_closedBall S₁ (by norm_num : 0 ≤ (2 : ℝ))
  have hsumB_nonneg : 0 ≤ ∑ i : Fin L, Bσ i := Finset.sum_nonneg fun i _ ↦ (hBσ_pos i).le
  have hsumB'_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, Bσ i :=
    Finset.sum_nonneg fun i _ ↦ (hBσ_pos i).le
  set C₁ : ℝ := (1 + ∑ i : Fin L, Bσ i) / m_Q
  set C₂ : ℝ := (C₁ ^ 2 * BP₂ + C₁ * BS₁ + ∑ i ∈ Finset.univ.erase i₀, Bσ i + 1) /
    ‖ρC.derivative.eval 1‖
  refine ⟨C₂, div_pos (by positivity) (norm_pos_iff.mpr hd_ne), fun q hq ↦ ?_⟩
  obtain ⟨_, hz_ball, hz_root, _, _⟩ := hbranch q hq
  set z : ℂ := ζ₁ q
  have hq_le1 : ‖q‖ ≤ 1 := (hq.trans hδ₀_lt1).le
  have hz_le2 : ‖z‖ ≤ 2 := by
    have hd : ‖z - 1‖ < ε₁ := mem_ball_iff_norm.mp hz_ball
    have htri := norm_le_norm_sub_add z 1; simp only [norm_one] at htri
    linarith [hr₁.1, hε₁.2]
  have hroot_eq : ρC.eval z =
      ∑ i : Fin L, q ^ ((i : ℕ) + 1) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z := by
    have hev := M.eval_stabilityPoly q z; rw [hz_root] at hev
    simp only [hρC_def, eval_map_algebraMap]; exact sub_eq_zero.mp hev.symm
  have hz_lin : ‖z - 1‖ ≤ C₁ * ‖q‖ := by
    have hlhs : m_Q * ‖z - 1‖ ≤ ‖ρC.eval z‖ := by
      have hmul_eq : ρC.eval z = (z - 1) * Q.eval z := by rw [hρQ]; simp
      rw [hmul_eq, norm_mul, mul_comm ‖z - 1‖]
      exact mul_le_mul_of_nonneg_right (hmQ_on z (ball_subset_closedBall hz_ball)) (norm_nonneg _)
    have hrhs : ‖ρC.eval z‖ ≤ ‖q‖ * (1 + ∑ i : Fin L, Bσ i) := by
      rw [hroot_eq, show ∑ i : Fin L, q ^ ((i : ℕ) + 1) *
          ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z =
          q * ∑ i : Fin L, q ^ (i : ℕ) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_assoc],
        norm_mul]
      refine mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (by linarith)))
        (norm_nonneg q)
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq_le1) (hBσ i z hz_le2)
        (norm_nonneg _) zero_le_one).trans (by linarith)
    simpa only [C₁, div_mul_eq_mul_div] using (le_div_iff₀ hm_Q).mpr (by linarith)
  have hid : ρC.derivative.eval 1 * (z - (1 + q)) =
      -(z - 1) ^ 2 * P₂.eval z + q * (z - 1) * S₁.eval z +
        q ^ 2 * ∑ i ∈ Finset.univ.erase i₀,
          q ^ ((i : ℕ) - 1) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z := by
    have hρ_z : ρC.eval z = ρC.derivative.eval 1 * (z - 1) + (z - 1) ^ 2 * P₂.eval z := by
      have h1 : ρC = (X - 1) * (C (ρC.derivative.eval 1) + (X - 1) * P₂) := by
        rw [← hQ_exp]; exact hρQ
      rw [h1]; simp; ring
    have hσ₀_z : σ₀C.eval z = ρC.derivative.eval 1 + (z - 1) * S₁.eval z := by rw [hσ₀_exp]; simp
    have hsum_split : ∑ i : Fin L,
        q ^ ((i : ℕ) + 1) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z =
        q * σ₀C.eval z + q ^ 2 * ∑ i ∈ Finset.univ.erase i₀,
          q ^ ((i : ℕ) - 1) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.mul_sum]
      refine congrArg₂ _ (by simp [i₀, σ₀C]) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hne0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [show (i : ℕ) + 1 = 2 + ((i : ℕ) - 1) by omega, pow_add, mul_assoc]
    rw [hρ_z, hsum_split, hσ₀_z] at hroot_eq; linear_combination hroot_eq
  have hnorm_prod : ‖z - (1 + q)‖ * ‖ρC.derivative.eval 1‖ ≤
      (C₁ ^ 2 * BP₂ + C₁ * BS₁ + ∑ i ∈ Finset.univ.erase i₀, Bσ i + 1) * ‖q‖ ^ 2 := by
    rw [mul_comm, ← norm_mul, hid]
    have ht1 : ‖-(z - 1) ^ 2 * P₂.eval z‖ ≤ C₁ ^ 2 * BP₂ * ‖q‖ ^ 2 := by
      rw [norm_mul, norm_neg, norm_pow]
      calc ‖z - 1‖ ^ 2 * ‖P₂.eval z‖
          ≤ (C₁ * ‖q‖) ^ 2 * BP₂ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_lin 2)
              (hBP₂ z hz_le2) (norm_nonneg _) (by positivity)
        _ = C₁ ^ 2 * BP₂ * ‖q‖ ^ 2 := by ring
    have ht2 : ‖q * (z - 1) * S₁.eval z‖ ≤ C₁ * BS₁ * ‖q‖ ^ 2 := by
      rw [norm_mul, norm_mul]
      calc ‖q‖ * ‖z - 1‖ * ‖S₁.eval z‖
          ≤ ‖q‖ * (C₁ * ‖q‖) * BS₁ := mul_le_mul
              (mul_le_mul_of_nonneg_left hz_lin (norm_nonneg q))
              (hBS₁ z hz_le2) (norm_nonneg _) (by positivity)
        _ = C₁ * BS₁ * ‖q‖ ^ 2 := by ring
    have ht3 : ‖q ^ 2 * ∑ i ∈ Finset.univ.erase i₀,
        q ^ ((i : ℕ) - 1) * ((M.sigmaPoly i).map (algebraMap ℝ ℂ)).eval z‖ ≤
        (∑ i ∈ Finset.univ.erase i₀, Bσ i) * ‖q‖ ^ 2 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (sq_nonneg ‖q‖)
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq_le1) (hBσ i z hz_le2)
        (norm_nonneg _) zero_le_one).trans (by linarith)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    nlinarith [sq_nonneg ‖q‖]
  simpa only [C₂, div_mul_eq_mul_div] using
    (le_div_iff₀ (norm_pos_iff.mpr hd_ne)).mpr hnorm_prod

private lemma exists_origin_sector_of_quad_bound {M : MultiderivMultistep K L}
    {r₁ δ₀ C₂ : ℝ} {ζ₁ : ℂ → ℂ} (hr₁ : r₁ < 1) (hδ₀_pos : 0 < δ₀) (hC₂_pos : 0 < C₂)
    (hbranch : ∀ q : ℂ, ‖q‖ < δ₀ →
      M.stabilityLeadingCoeff q ≠ 0 ∧
      (∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ζ ≠ ζ₁ q → ‖ζ‖ < r₁))
    (hquad : ∀ q : ℂ, ‖q‖ < δ₀ → ‖ζ₁ q - (1 + q)‖ ≤ C₂ * ‖q‖ ^ 2) :
    ∃ δ₁ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ q : ℂ, -δ₁ ≤ q.re → q.re < 0 → |q.im| < Real.tan (Real.pi / 4) * (-q.re) →
        q ∈ M.stabilityRegion := by
  set δ₁ : ℝ := min (δ₀ / 2) (1 / (4 * (1 + 2 * C₂)))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) (by positivity)
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt_δ₀⟩, fun q hq_ge hq_lt hq_im ↦ ?_⟩
  rw [Real.tan_pi_div_four, one_mul] at hq_im
  set x : ℝ := q.re with hx_def
  have hx_le_δ₁ : -x ≤ δ₁ := by linarith
  have hx_le_quarter : -x ≤ 1 / 4 := hx_le_δ₁.trans
    ((min_le_right _ _).trans (one_div_le_one_div_of_le (by norm_num) (by linarith)))
  have hq_norm_sq : ‖q‖ ^ 2 = x ^ 2 + q.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← hx_def]; ring
  have him_sq_lt : q.im ^ 2 < x ^ 2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hq_im (abs_nonneg q.im) two_ne_zero
  have hq_lt_δ₀ : ‖q‖ < δ₀ := by
    have hx_half : -x ≤ δ₀ / 2 := hx_le_δ₁.trans (min_le_left _ _)
    have hx2 : x ^ 2 ≤ (δ₀ / 2) ^ 2 := by
      simpa using pow_le_pow_left₀ (by linarith : 0 ≤ -x) hx_half 2
    nlinarith [norm_nonneg q]
  obtain ⟨hq_lead, hz_other⟩ := hbranch q hq_lt_δ₀
  refine mem_stabilityRegion_iff.mpr ⟨hq_lead, fun ζ hζ0 ↦ ?_⟩
  by_cases hζ_eq : ζ = ζ₁ q
  · rw [hζ_eq]
    have h1q_sq : ‖1 + q‖ ^ 2 < (1 + x / 2) ^ 2 := by
      have h1q_eq : ‖1 + q‖ ^ 2 = (1 + x) ^ 2 + q.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hx_def]; ring
      nlinarith
    have h1q_lt : ‖1 + q‖ < 1 + x / 2 := by nlinarith [norm_nonneg (1 + q)]
    have hC₂_bound : C₂ * ‖q‖ ^ 2 < -x / 4 := by
      have hmul : (-x) * (4 * (1 + 2 * C₂)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hx_le_δ₁.trans (min_le_right _ _))
      nlinarith
    have htri : ‖ζ₁ q‖ ≤ ‖1 + q‖ + ‖ζ₁ q - (1 + q)‖ := by
      simpa [add_sub_cancel_left] using norm_add_le (1 + q) (ζ₁ q - (1 + q))
    linarith [hquad q hq_lt_δ₀]
  · exact (hz_other ζ hζ0 hζ_eq).trans hr₁

/-- **Jeltsch–Meneguette stiff-stability equivalence**: for $K \ge 1$, $L \ge 1$, and any
consistent $(K, L)$ multiderivative linear multistep method with $\beta^{(L)}_K \ne 0$ whose
top-derivative polynomial $\sigma_L$ (indexed at `⟨L - 1, _⟩ : Fin L`) has all complex roots
strictly inside the unit disk, Gear stiff stability holds if and only if the method is both
$A_0$-stable and strongly stable. -/
theorem isStifflyStable_iff_isA0Stable_and_isStronglyStable {M : MultiderivMultistep K L}
    (hK : 1 ≤ K) (hL : 0 < L) (hcons : M.IsConsistent)
    (hβ : M.beta ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ (Fin.last K) ≠ 0)
    (hσ : ∀ ζ : ℂ, aeval ζ (M.sigmaPoly ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) = 0 → ‖ζ‖ < 1) :
    M.IsStifflyStable ↔ M.IsA0Stable ∧ M.IsStronglyStable := by
  refine ⟨fun h ↦ ⟨h.isA0Stable, h.isStronglyStable⟩, fun ⟨hA0, hstrong⟩ ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_stab⟩ := M.exists_pos_mem_stabilityRegion_of_norm_gt hL hβ hσ
  set D : ℝ := R + 1
  have hD_pos : 0 < D := by positivity
  have hhalf : ∀ q : ℂ, q.re < -D → q ∈ M.stabilityRegion := fun q hq ↦
    hR_stab q ((by linarith : R < -q.re).trans_le
      ((neg_le_abs q.re).trans (Complex.abs_re_le_norm q)))
  obtain ⟨r₁, hr₁, ε₁, hε₁, Q, m_Q, hm_Q, δ₀, ⟨hδ₀_pos, hδ₀_lt_min⟩,
    ζ₁, hρQ, hQ1, hmQ_on, hζ₁0, hbranch⟩ :=
    exists_principal_root_branch_of_isStronglyStable hK hstrong hD_pos
  have hδ₀_lt1 : δ₀ < 1 := hδ₀_lt_min.trans_le (min_le_left _ _)
  have hδ₀_ltD : δ₀ < D := hδ₀_lt_min.trans_le (min_le_right _ _)
  obtain ⟨C₂, hC₂_pos, hquad⟩ := exists_principal_root_quad_bound hL hcons hr₁ hε₁ hm_Q hδ₀_lt1
    hρQ hQ1 hmQ_on hbranch
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt_δ₀⟩, hsec_δ₁⟩ := exists_origin_sector_of_quad_bound hr₁.2 hδ₀_pos
    hC₂_pos (fun q hq ↦ ⟨(hbranch q hq).1, (hbranch q hq).2.2.2.2⟩) hquad
  set a : ℝ := δ₁ / 2 with ha_def
  have ha_pos : 0 < a := half_pos hδ₁_pos
  have ha_lt_δ₁ : a < δ₁ := half_lt_self hδ₁_pos
  have ha_lt_D : a < D := (ha_lt_δ₁.trans hδ₁_lt_δ₀).trans hδ₀_ltD
  let K_seg : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-D) (-a)
  have hK_seg_sub : K_seg ⊆ M.stabilityRegion := by
    rintro _ ⟨x, ⟨_, hxa⟩, rfl⟩; exact isA0Stable_iff.mp hA0 x (by linarith)
  obtain ⟨θ₁, hθ₁_pos, hθ₁_thick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
      M.isOpen_stabilityRegion hK_seg_sub
  set θ : ℝ := min θ₁ (δ₀ / 2)
  have hθ_pos : 0 < θ := lt_min hθ₁_pos (half_pos hδ₀_pos)
  have hrect_norm : ∀ {q : ℂ}, |q.re| < a → |q.im| < θ → ‖q‖ < δ₀ := fun {q} hre him ↦ by
    have htri := Complex.norm_le_abs_re_add_abs_im q
    have hθ_le : θ ≤ δ₀ / 2 := min_le_right _ _
    linarith
  refine ⟨D, hD_pos, a, ⟨ha_pos, ha_lt_D⟩, θ, hθ_pos, Real.pi / 4,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, hhalf, ?_, ?_, ?_, ζ₁, hζ₁0, ?_⟩
  · intro q hre1 hre2 him
    refine hθ₁_thick (Metric.mem_thickening_iff.mpr ⟨(q.re : ℂ), ⟨q.re, ⟨hre1, hre2⟩, rfl⟩, ?_⟩)
    have hq_sub : q - (q.re : ℂ) = (q.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [dist_eq_norm, hq_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact him.trans_le (min_le_left _ _)
  · exact fun q hre1 hre2 him ↦ hsec_δ₁ q (by linarith) hre2 him
  · exact fun q hre him ↦ (hbranch q (hrect_norm hre him)).1
  · intro q hre him
    obtain ⟨_, hz_ball, hz_root, hz_der, hz_other⟩ := hbranch q (hrect_norm hre him)
    refine ⟨hz_root, hz_der, fun ζ hζ_root hne ↦ ?_⟩
    have hd : ‖ζ₁ q - 1‖ < ε₁ := mem_ball_iff_norm.mp hz_ball
    have htri : 1 - ‖ζ₁ q‖ ≤ ‖(1 : ℂ) - ζ₁ q‖ := by simpa using norm_sub_norm_le (1 : ℂ) (ζ₁ q)
    rw [norm_sub_rev] at hd
    linarith [hz_other ζ hζ_root hne, hε₁.2]

/-- Specialization of the Jeltsch–Meneguette stiff-stability equivalence to consistent
forward-derivative stencil methods with $K \ge 1$, $L \ge 1$, and $\beta_{L-1, K} \ne 0$. -/
theorem IsForwardDerivativeStencil.isStifflyStable_iff_isA0Stable_and_isStronglyStable
    {M : MultiderivMultistep K L} (hK : 1 ≤ K) (hL : 0 < L) (hcons : M.IsConsistent)
    (hsten : M.IsForwardDerivativeStencil)
    (hβ : M.beta ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ (Fin.last K) ≠ 0) :
    M.IsStifflyStable ↔ M.IsA0Stable ∧ M.IsStronglyStable := by
  refine M.isStifflyStable_iff_isA0Stable_and_isStronglyStable hK hL hcons hβ fun ζ hζ ↦ ?_
  rw [hsten.sigmaPoly_eq] at hζ
  simp only [map_mul, aeval_C, Complex.coe_algebraMap, map_pow, aeval_X, mul_eq_zero,
    Complex.ofReal_eq_zero] at hζ
  simp [eq_zero_of_pow_eq_zero (hζ.resolve_left hβ)]

end JeltschMeneguette

section Witnesses

/-- The $(1, 1)$ Backward Euler method $y_{n+1} - y_n = h y'_{n+1}$, with $\rho(\zeta) = \zeta - 1$
and $\sigma_0(\zeta) = \zeta$. -/
def backwardEuler : MultiderivMultistep 1 1 where
  alpha j := if (j : ℕ) = 0 then -1 else 1
  beta _ j := if (j : ℕ) = 0 then 0 else 1

/-- Definitional unfolding of `backwardEuler`. -/
lemma backwardEuler_def : backwardEuler =
    { alpha := fun j ↦ if (j : ℕ) = 0 then -1 else 1
      beta := fun _ j ↦ if (j : ℕ) = 0 then 0 else 1 } := by rfl

@[simp, grind =] lemma backwardEuler_alpha (j : Fin 2) :
    backwardEuler.alpha j = if (j : ℕ) = 0 then -1 else 1 := by rfl

@[simp, grind =] lemma backwardEuler_beta (i : Fin 1) (j : Fin 2) :
    backwardEuler.beta i j = if (j : ℕ) = 0 then 0 else 1 := by rfl

private lemma backwardEuler_rhoPoly : backwardEuler.rhoPoly = X - 1 := by
  rw [backwardEuler.rhoPoly_def, Fin.sum_univ_two]; simp; ring

private lemma backwardEuler_sigmaPoly (i : Fin 1) : backwardEuler.sigmaPoly i = X := by
  rw [backwardEuler.sigmaPoly_def, Fin.sum_univ_two]; simp

/-- Backward Euler has a forward-derivative stencil. -/
theorem backwardEuler_isForwardDerivativeStencil : backwardEuler.IsForwardDerivativeStencil := by
  rw [isForwardDerivativeStencil_iff]; intro _ j; fin_cases j; simp

/-- Backward Euler is consistent. -/
theorem backwardEuler_isConsistent : backwardEuler.IsConsistent := by
  rw [backwardEuler.isConsistent_iff zero_lt_one, backwardEuler_rhoPoly, backwardEuler_sigmaPoly]
  simp

/-- Backward Euler is $A$-stable. -/
theorem backwardEuler_isAStable : backwardEuler.IsAStable := by
  refine isAStable_iff.mpr fun q hq ↦ mem_stabilityRegion_iff.mpr ?_
  have h1q_gt1 : 1 < ‖1 - q‖ :=
    (by simp; linarith : 1 < (1 - q).re).trans_le
      ((le_abs_self _).trans (Complex.abs_re_le_norm (1 - q)))
  have h1q_ne : 1 - q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1q_gt1; linarith
  have hlead : backwardEuler.stabilityLeadingCoeff q = 1 - q := by
    rw [backwardEuler.stabilityLeadingCoeff_def q, Fin.sum_univ_one]; simp
  refine ⟨hlead ▸ h1q_ne, fun ζ hζ ↦ ?_⟩
  rw [backwardEuler.eval_stabilityPoly q ζ, Fin.sum_univ_one, backwardEuler_rhoPoly,
    backwardEuler_sigmaPoly] at hζ
  simp only [Fin.val_zero, zero_add, pow_one, map_sub, aeval_X, map_one] at hζ
  have hnorm : ‖1 - q‖ * ‖ζ‖ = 1 := by
    simpa [norm_mul] using congrArg norm (by linear_combination hζ : (1 - q) * ζ = 1)
  nlinarith [norm_nonneg ζ]

/-- Backward Euler is strongly stable. -/
theorem backwardEuler_isStronglyStable : backwardEuler.IsStronglyStable := by
  rw [isStronglyStable_iff, backwardEuler_rhoPoly]
  refine ⟨by simp, by simp, by simp, fun ζ hζ hne ↦ ?_⟩
  simp only [map_sub, aeval_X, map_one, sub_eq_zero] at hζ; exact absurd hζ hne

/-- Backward Euler is Gear stiffly stable (positive non-vacuity witness for
`isStifflyStable_iff_isA0Stable_and_isStronglyStable`). -/
theorem backwardEuler_isStifflyStable : backwardEuler.IsStifflyStable :=
  (backwardEuler_isForwardDerivativeStencil.isStifflyStable_iff_isA0Stable_and_isStronglyStable
    le_rfl zero_lt_one backwardEuler_isConsistent (by simp)).mpr
    ⟨backwardEuler_isAStable.isA0Stable, backwardEuler_isStronglyStable⟩

/-- The $(2, 1)$ forward-derivative method with $\rho(\zeta) = \zeta^2 - 1$ and
$\sigma_0(\zeta) = 2 \zeta^2$, which is consistent, zero-stable, and $A$-stable yet fails Gear
stiff stability due to the parasitic root $\zeta = -1$. -/
def parasiticTwoStep : MultiderivMultistep 2 1 where
  alpha j := if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 0 else 1
  beta _ j := if (j : ℕ) = 2 then 2 else 0

/-- Definitional unfolding of `parasiticTwoStep`. -/
lemma parasiticTwoStep_def : parasiticTwoStep =
    { alpha := fun j ↦ if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 0 else 1
      beta := fun _ j ↦ if (j : ℕ) = 2 then 2 else 0 } := by rfl

@[simp, grind =] lemma parasiticTwoStep_alpha (j : Fin 3) :
    parasiticTwoStep.alpha j =
      if (j : ℕ) = 0 then -1 else if (j : ℕ) = 1 then 0 else 1 := by rfl

@[simp, grind =] lemma parasiticTwoStep_beta (i : Fin 1) (j : Fin 3) :
    parasiticTwoStep.beta i j = if (j : ℕ) = 2 then 2 else 0 := by rfl

private lemma parasiticTwoStep_rhoPoly : parasiticTwoStep.rhoPoly = X ^ 2 - 1 := by
  rw [parasiticTwoStep.rhoPoly_def, Fin.sum_univ_three]; simp; ring

private lemma parasiticTwoStep_sigmaPoly (i : Fin 1) :
    parasiticTwoStep.sigmaPoly i = C 2 * X ^ 2 := by
  rw [parasiticTwoStep.sigmaPoly_def, Fin.sum_univ_three]; simp

/-- `parasiticTwoStep` has a forward-derivative stencil. -/
theorem parasiticTwoStep_isForwardDerivativeStencil :
    parasiticTwoStep.IsForwardDerivativeStencil := by
  rw [isForwardDerivativeStencil_iff]; intro _ j; fin_cases j <;> simp

/-- `parasiticTwoStep` is consistent. -/
theorem parasiticTwoStep_isConsistent : parasiticTwoStep.IsConsistent := by
  rw [parasiticTwoStep.isConsistent_iff zero_lt_one, parasiticTwoStep_rhoPoly,
    parasiticTwoStep_sigmaPoly]; norm_num

/-- `parasiticTwoStep` is zero-stable. -/
theorem parasiticTwoStep_isZeroStable : parasiticTwoStep.IsZeroStable := by
  rw [parasiticTwoStep.isZeroStable_iff_satisfiesDahlquistRootCondition (by omega)]
  refine ⟨by simp, ?_⟩
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff, parasiticTwoStep_rhoPoly]
  intro ζ hζ
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hζ
  have hder : (X ^ 2 - 1 : ℝ[X]).derivative = C 2 * X := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]; norm_num
  rw [hder]
  rcases mul_eq_zero.mp (by linear_combination hζ : (ζ - 1) * (ζ + 1) = 0) with h1 | hm1
  · rw [sub_eq_zero.mp h1]; simp
  · rw [add_eq_zero_iff_eq_neg.mp hm1]; simp

/-- `parasiticTwoStep` is $A$-stable. -/
theorem parasiticTwoStep_isAStable : parasiticTwoStep.IsAStable := by
  refine isAStable_iff.mpr fun q hq ↦ mem_stabilityRegion_iff.mpr ?_
  have h12q_gt1 : 1 < ‖1 - 2 * q‖ :=
    (by simp; linarith : 1 < (1 - 2 * q).re).trans_le
      ((le_abs_self _).trans (Complex.abs_re_le_norm (1 - 2 * q)))
  have h12q_ne : 1 - 2 * q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h12q_gt1; linarith
  have hlead : parasiticTwoStep.stabilityLeadingCoeff q = 1 - 2 * q := by
    rw [parasiticTwoStep.stabilityLeadingCoeff_def q, Fin.sum_univ_one]; simp [Fin.last]; ring
  refine ⟨hlead ▸ h12q_ne, fun ζ hζ ↦ ?_⟩
  rw [parasiticTwoStep.eval_stabilityPoly q ζ, Fin.sum_univ_one, parasiticTwoStep_rhoPoly,
    parasiticTwoStep_sigmaPoly] at hζ
  simp only [Fin.val_zero, zero_add, pow_one, map_sub, map_pow, aeval_X, map_one, map_mul, aeval_C,
    Complex.coe_algebraMap, Complex.ofReal_ofNat] at hζ
  have hnorm : ‖1 - 2 * q‖ * ‖ζ‖ ^ 2 = 1 := by
    simpa [norm_mul, norm_pow] using congrArg norm
      (by linear_combination hζ : (1 - 2 * q) * ζ ^ 2 = 1)
  have hsq_lt : ‖ζ‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖ζ‖]
  nlinarith [norm_nonneg ζ]

/-- `parasiticTwoStep` is not Gear stiffly stable, demonstrating that strong stability cannot be
weakened to zero-stability (even under consistency and $A$-stability) in
`isStifflyStable_iff_isA0Stable_and_isStronglyStable`. -/
theorem not_isStifflyStable_parasiticTwoStep : ¬ parasiticTwoStep.IsStifflyStable := by
  intro hstiff
  have hm1 : aeval (-1 : ℂ) parasiticTwoStep.rhoPoly = 0 := by rw [parasiticTwoStep_rhoPoly]; simp
  have hlt := (isStronglyStable_iff.mp hstiff.isStronglyStable).2.2.2 (-1) hm1 (by norm_num)
  simp at hlt

/-- The $(1, 2)$ forward-derivative method with $\rho(\zeta) = \zeta - 1$, $\sigma_0(\zeta) = 0$,
and $\sigma_1(\zeta) = -\zeta$, which is strongly stable and $A_0$-stable yet inconsistent and
fails $A(\alpha)$-stability for every $\alpha \in (\pi / 4, \pi / 2)$. -/
def inconsistentSecondDeriv : MultiderivMultistep 1 2 where
  alpha j := if (j : ℕ) = 0 then -1 else 1
  beta i j := if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -1 else 0

/-- Definitional unfolding of `inconsistentSecondDeriv`. -/
lemma inconsistentSecondDeriv_def : inconsistentSecondDeriv =
    { alpha := fun j ↦ if (j : ℕ) = 0 then -1 else 1
      beta := fun i j ↦ if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -1 else 0 } := by rfl

@[simp, grind =] lemma inconsistentSecondDeriv_alpha (j : Fin 2) :
    inconsistentSecondDeriv.alpha j = if (j : ℕ) = 0 then -1 else 1 := by rfl

@[simp, grind =] lemma inconsistentSecondDeriv_beta (i : Fin 2) (j : Fin 2) :
    inconsistentSecondDeriv.beta i j = if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -1 else 0 := by rfl

private lemma inconsistentSecondDeriv_rhoPoly : inconsistentSecondDeriv.rhoPoly = X - 1 := by
  rw [inconsistentSecondDeriv.rhoPoly_def, Fin.sum_univ_two]; simp; ring

private lemma inconsistentSecondDeriv_sigmaPoly_zero :
    inconsistentSecondDeriv.sigmaPoly 0 = 0 := by
  rw [inconsistentSecondDeriv.sigmaPoly_def, Fin.sum_univ_two]; simp

private lemma inconsistentSecondDeriv_sigmaPoly_one :
    inconsistentSecondDeriv.sigmaPoly 1 = -X := by
  rw [inconsistentSecondDeriv.sigmaPoly_def, Fin.sum_univ_two]; simp

/-- `inconsistentSecondDeriv` has a forward-derivative stencil. -/
theorem inconsistentSecondDeriv_isForwardDerivativeStencil :
    inconsistentSecondDeriv.IsForwardDerivativeStencil := by
  rw [isForwardDerivativeStencil_iff]; intro _ j; fin_cases j; simp

/-- `inconsistentSecondDeriv` is strongly stable. -/
theorem inconsistentSecondDeriv_isStronglyStable :
    inconsistentSecondDeriv.IsStronglyStable := by
  rw [isStronglyStable_iff, inconsistentSecondDeriv_rhoPoly]
  refine ⟨by simp, by simp, by simp, fun ζ hζ hne ↦ ?_⟩
  simp only [map_sub, aeval_X, map_one, sub_eq_zero] at hζ; exact absurd hζ hne

/-- `inconsistentSecondDeriv` is $A_0$-stable. -/
theorem inconsistentSecondDeriv_isA0Stable : inconsistentSecondDeriv.IsA0Stable := by
  refine isA0Stable_iff.mpr fun x hx ↦ mem_stabilityRegion_iff.mpr ?_
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_neg hx
  have hw_norm : ‖(1 : ℂ) + (x : ℂ) ^ 2‖ = 1 + x ^ 2 := by
    rw [show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw_ne : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; linarith
  have hlead : inconsistentSecondDeriv.stabilityLeadingCoeff (x : ℂ) = 1 + (x : ℂ) ^ 2 := by
    rw [inconsistentSecondDeriv.stabilityLeadingCoeff_def, Fin.sum_univ_two]; simp [Fin.last]
  refine ⟨hlead ▸ hw_ne, fun ζ hζ ↦ ?_⟩
  rw [inconsistentSecondDeriv.eval_stabilityPoly, Fin.sum_univ_two,
    inconsistentSecondDeriv_rhoPoly, inconsistentSecondDeriv_sigmaPoly_zero,
    inconsistentSecondDeriv_sigmaPoly_one] at hζ
  simp only [Fin.val_zero, zero_add, pow_one, map_zero, mul_zero, Fin.val_one, map_sub, aeval_X,
    map_one, map_neg] at hζ
  have hnorm : (1 + x ^ 2) * ‖ζ‖ = 1 := by
    have hn := congrArg norm (by linear_combination hζ : (1 + (x : ℂ) ^ 2) * ζ = 1)
    rwa [norm_mul, hw_norm, norm_one] at hn
  nlinarith [norm_nonneg ζ]

/-- `inconsistentSecondDeriv` is not consistent. -/
theorem not_isConsistent_inconsistentSecondDeriv : ¬ inconsistentSecondDeriv.IsConsistent := by
  rw [inconsistentSecondDeriv.isConsistent_iff (by omega), inconsistentSecondDeriv_rhoPoly,
    show (⟨0, _⟩ : Fin 2) = 0 from rfl, inconsistentSecondDeriv_sigmaPoly_zero]; simp

/-- `inconsistentSecondDeriv` fails $A(\alpha)$-stability for every angle
$\alpha \in (\pi / 4, \pi / 2)$, showing that consistency cannot be omitted from
`isStifflyStable_iff_isA0Stable_and_isStronglyStable`. -/
theorem not_isAAlphaStable_inconsistentSecondDeriv_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2)) :
    ¬ inconsistentSecondDeriv.IsAAlphaStable α := by
  intro hAα
  have htan_gt1 : 1 < Real.tan α := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩ hα.1
  set t : ℝ := (1 + Real.tan α) / 2 with ht_def
  have ht_gt1 : 1 < t := by linarith
  have ht_lt_tan : t < Real.tan α := by linarith
  have ht2_pos : 0 < t ^ 2 - 1 := by nlinarith
  set ε : ℝ := min 1 ((t ^ 2 - 1) / (1 + t ^ 2) ^ 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos ht2_pos (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_frac : ε ≤ (t ^ 2 - 1) / (1 + t ^ 2) ^ 2 := min_le_right _ _
  let q : ℂ := ((-ε : ℝ) : ℂ) + ((t * ε : ℝ) : ℂ) * Complex.I
  have hq_sec : q ∈ stabilitySector α := by
    rw [mem_stabilitySector_iff]
    simp only [q, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, neg_neg, abs_of_pos (mul_pos (zero_lt_one.trans ht_gt1) hε_pos)]
    exact ⟨by linarith, mul_lt_mul_of_pos_right ht_lt_tan hε_pos⟩
  obtain ⟨hq_lead, hq_roots⟩ := mem_stabilityRegion_iff.mp (isAAlphaStable_iff.mp hAα q hq_sec)
  set w : ℂ := 1 + q ^ 2
  have hlead_w : inconsistentSecondDeriv.stabilityLeadingCoeff q = w := by
    rw [inconsistentSecondDeriv.stabilityLeadingCoeff_def, Fin.sum_univ_two]; simp [Fin.last, w]
  have hw_ne : w ≠ 0 := hlead_w ▸ hq_lead
  have hw_root : (inconsistentSecondDeriv.stabilityPoly q).eval w⁻¹ = 0 := by
    rw [inconsistentSecondDeriv.eval_stabilityPoly, Fin.sum_univ_two,
      inconsistentSecondDeriv_rhoPoly, inconsistentSecondDeriv_sigmaPoly_zero,
      inconsistentSecondDeriv_sigmaPoly_one]
    simp only [Fin.val_zero, zero_add, pow_one, map_zero, mul_zero, Fin.val_one, map_sub, aeval_X,
      map_one, map_neg]
    rw [show w⁻¹ - 1 - q ^ (1 + 1) * -w⁻¹ = w * w⁻¹ - 1 by ring, mul_inv_cancel₀ hw_ne, sub_self]
  have hw_gt1 : 1 < ‖w‖ := by
    have hwinv := hq_roots w⁻¹ hw_root
    rw [norm_inv] at hwinv; exact (inv_lt_one₀ (norm_pos_iff.mpr hw_ne)).mp hwinv
  have hw_sq_lt1 : ‖w‖ ^ 2 < 1 := by
    have hw_eq : ‖w‖ ^ 2 = 1 - 2 * (t ^ 2 - 1) * ε ^ 2 + (1 + t ^ 2) ^ 2 * ε ^ 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show w.re = 1 + ε ^ 2 - t ^ 2 * ε ^ 2 by simp [w, q, sq]; ring,
        show w.im = -2 * t * ε ^ 2 by simp [w, q, sq]; ring]; ring
    have h1 : ε * (1 + t ^ 2) ^ 2 ≤ t ^ 2 - 1 := (le_div_iff₀ (by positivity)).mp hε_le_frac
    have hε2_le_ε : ε ^ 2 ≤ ε := by nlinarith
    have h2 : ε ^ 2 * (1 + t ^ 2) ^ 2 ≤ ε * (1 + t ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hε2_le_ε (by positivity)
    rw [hw_eq]; nlinarith [sq_pos_of_pos hε_pos]
  nlinarith

/-- Existence of an angle $\alpha \in (\pi / 4, \pi / 2)$ at which `inconsistentSecondDeriv` fails
$A(\alpha)$-stability. -/
theorem exists_not_isAAlphaStable_inconsistentSecondDeriv :
    ∃ α ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2), ¬ inconsistentSecondDeriv.IsAAlphaStable α :=
  ⟨3 * Real.pi / 8, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    not_isAAlphaStable_inconsistentSecondDeriv_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

end Witnesses

end PaperLib.MultiderivMultistep
