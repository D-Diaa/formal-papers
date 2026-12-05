module

public import PaperLib.AlgebraicGeometry.Arithmetic.IntegrableAdelicPicardCone.SemipositiveIntegrableMetrics
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Adelic Height Limits, Multilinear Extensions, and Dynamical Canonical Heights

Multilinear telescoping estimates and uniform-limit extensions of arithmetic intersection pairings
to Zhang semipositive adelic metrics, canonical multilinear extensions to difference-of-semipositive
(integrable) adelic cones with perturbation bounds, Tate's telescoping contraction for polarized
endomorphisms on `AdelicMetricSpace`, canonical dynamical heights, the adelic-to-dynamical height
bridge, preperiodic characterization under Northcott finiteness, and positive/negative sharpness
witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v w
open Filter TopologicalSpace
open scoped Topology BigOperators

namespace PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone

/-! ### Section 1: Multilinear Telescoping & Uniform-Limit Extension of Intersection Numbers -/

private lemma update_prefix_step {m : ℕ} {M : Fin m → Type u} (g g' : ∀ i : Fin m, M i)
    (k : Fin m) :
    (fun i : Fin m ↦ if i.val < k.val + 1 then g' i else g i) =
      Function.update (fun i : Fin m ↦ if i.val < k.val then g' i else g i) k (g' k) := by
  funext i; by_cases hi : i = k
  · subst hi; simp
  · have hne : i.val ≠ k.val := fun h ↦ hi (Fin.ext h)
    have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [Function.update, hi, hiff]

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section MultilinearTelescoping
variable {m : ℕ} {M : Fin m → Type u} [∀ i, PseudoMetricSpace (M i)]
/-- Uniform-limit extension of a multilinear pairing `I` to the product closure of `S`. -/
noncomputable def adelicInterLimit (S : ∀ i : Fin m, Set (M i)) (I : (∀ i, M i) → ℝ)
    (g : ∀ i, M i) : ℝ :=
  limUnder (Filter.pi fun i ↦ 𝓝[S i] (g i)) I

/-- Definitional unfolding of `adelicInterLimit`. -/
theorem adelicInterLimit_def (S : ∀ i : Fin m, Set (M i)) (I : (∀ i, M i) → ℝ) (g : ∀ i, M i) :
    adelicInterLimit S I g = limUnder (Filter.pi fun i ↦ 𝓝[S i] (g i)) I := by rfl

private lemma sum_deg_mul_dist_lt {deg d : Fin m → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hd0 : ∀ i, 0 ≤ d i)
    (hd : ∀ i, d i ≤ ε / ((∑ j : Fin m, (|deg j| + 1)) + 1)) :
    ∑ i : Fin m, deg i * d i < ε := by
  let C : ℝ := (∑ j : Fin m, (|deg j| + 1)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin m, (|deg j| + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hterm : ∀ i : Fin m, deg i * d i ≤ (|deg i| + 1) * (ε / C) := fun i ↦
    (mul_le_mul_of_nonneg_right ((le_abs_self (deg i)).trans (by linarith)) (hd0 i)).trans
      (mul_le_mul_of_nonneg_left (hd i) (by positivity))
  calc ∑ i : Fin m, deg i * d i
      ≤ ∑ i : Fin m, (|deg i| + 1) * (ε / C) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin m, (|deg i| + 1)) * (ε / C) := (Finset.sum_mul _ _ _).symm
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

section UpdateBound
variable {S : ∀ i : Fin m, Set (M i)} {I : (∀ i, M i) → ℝ} {deg : Fin m → ℝ}
  (hI : ∀ (g : ∀ i, M i) (i : Fin m) (y : M i),
    (∀ j, g j ∈ S j) → y ∈ S i → |I (Function.update g i y) - I g| ≤ deg i * dist y (g i))
include hI
/-- **Explicit Multilinear Telescoping Estimate**: if changing slot `i` of a tuple in `∏ i, S i`
varies `I` by at most `deg i * dist y (g i)`, then `|I g - I g'| ≤ ∑ i, deg i * dist (g i) (g' i)`.
-/
theorem abs_sub_le_sum_mul_dist_of_update_bound
    {g g' : ∀ i, M i} (hg : ∀ i, g i ∈ S i) (hg' : ∀ i, g' i ∈ S i) :
    |I g - I g'| ≤ ∑ i : Fin m, deg i * dist (g i) (g' i) := by
  let h : ℕ → ∀ i : Fin m, M i := fun k i ↦ if i.val < k then g' i else g i
  have htele : I g' - I g = ∑ k : Fin m, (I (h (k.val + 1)) - I (h k.val)) := by
    rw [← show h m = g' by funext i; simp [h, i.isLt], ← show h 0 = g by funext i; simp [h],
      Fin.sum_univ_eq_sum_range (fun k ↦ I (h (k + 1)) - I (h k))]
    exact (Finset.sum_range_sub (fun k ↦ I (h k)) m).symm
  rw [abs_sub_comm, htele]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hstep := hI (h k.val) k (g' k)
    (fun j ↦ by dsimp [h]; split_ifs <;> [exact hg' j; exact hg j]) (hg' k)
  rw [← update_prefix_step g g' k, show h k.val k = g k by simp [h], dist_comm] at hstep
  exact hstep

/-- **Cauchy Convergence** along approximating sequences in `∏ i, S i` under the update bound. -/
theorem cauchySeq_of_update_bound {gs : ∀ i, ℕ → M i} {g : ∀ i, M i}
    (hS : ∀ i k, gs i k ∈ S i) (htend : ∀ i, Tendsto (gs i) atTop (𝓝 (g i))) :
    CauchySeq (fun k ↦ I (fun i ↦ gs i k)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  let C : ℝ := (∑ j : Fin m, (|deg j| + 1)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin m, (|deg j| + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  choose N hN using fun i : Fin m ↦ Metric.tendsto_atTop.mp (htend i) (ε / (2 * C)) (by positivity)
  refine ⟨Finset.univ.sup N, fun k hk l hl ↦ ?_⟩; rw [Real.dist_eq]
  refine (abs_sub_le_sum_mul_dist_of_update_bound hI (fun i ↦ hS i k)
    (fun i ↦ hS i l)).trans_lt (sum_deg_mul_dist_lt hε (fun _ ↦ dist_nonneg) fun i ↦ ?_)
  have hk' := hN i k ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hk)
  have hl' := hN i l ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hl)
  calc dist (gs i k) (gs i l)
      ≤ dist (gs i k) (g i) + dist (g i) (gs i l) := dist_triangle _ _ _
    _ = dist (gs i k) (g i) + dist (gs i l) (g i) := by rw [dist_comm (g i)]
    _ ≤ ε / (2 * C) + ε / (2 * C) := add_le_add hk'.le hl'.le
    _ = ε / C := by field_simp [hC_pos.ne']; ring

private lemma tendsto_pi_nhdsWithin_adelicInterLimit {g : ∀ i, M i}
    (hg : ∀ i, g i ∈ closure (S i)) :
    Tendsto I (Filter.pi fun i ↦ 𝓝[S i] (g i)) (𝓝 (adelicInterLimit S I g)) := by
  choose gs hS htend using fun i : Fin m ↦ mem_closure_iff_seq_limit.mp (hg i)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_update_bound hI hS htend)
  have hF : Tendsto I (Filter.pi fun i ↦ 𝓝[S i] (g i)) (𝓝 L) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := (∑ j : Fin m, (|deg j| + 1)) + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ j : Fin m, (|deg j| + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hδ : 0 < ε / (4 * C) := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    choose N hN using fun i : Fin m ↦ Metric.tendsto_atTop.mp (htend i) (ε / (4 * C)) hδ
    let k₀ : ℕ := max N₀ (Finset.univ.sup N)
    have hk₀_L : |I (fun i ↦ gs i k₀) - L| < ε / 2 := by
      simpa only [Real.dist_eq] using hN₀ k₀ (le_max_left _ _)
    have hk₀_d : ∀ i : Fin m, dist (gs i k₀) (g i) < ε / (4 * C) := fun i ↦
      hN i k₀ ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans (le_max_right _ _))
    have hmem : Set.univ.pi (fun i ↦ Metric.ball (g i) (ε / (4 * C)) ∩ S i) ∈
        Filter.pi (fun i ↦ 𝓝[S i] (g i)) :=
      Filter.pi_mem_pi Set.finite_univ fun i _ ↦
        Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (g i) hδ)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun x hx ↦ ?_
    rw [Set.mem_univ_pi] at hx; change dist (I x) L < ε; rw [Real.dist_eq]
    have hbx : |I x - I (fun i ↦ gs i k₀)| < ε / 2 := by
      refine (abs_sub_le_sum_mul_dist_of_update_bound hI (fun i ↦ (hx i).2)
        (fun i ↦ hS i k₀)).trans_lt (sum_deg_mul_dist_lt (half_pos hε) (fun _ ↦ dist_nonneg)
          fun i ↦ ?_)
      calc dist (x i) (gs i k₀)
          ≤ dist (x i) (g i) + dist (g i) (gs i k₀) := dist_triangle _ _ _
        _ = dist (x i) (g i) + dist (gs i k₀) (g i) := by rw [dist_comm (g i)]
        _ ≤ ε / (4 * C) + ε / (4 * C) := add_le_add (Metric.mem_ball.mp (hx i).1).le (hk₀_d i).le
        _ = ε / 2 / C := by field_simp [hC_pos.ne']; ring
    calc |I x - L|
        = |(I x - I (fun i ↦ gs i k₀)) + (I (fun i ↦ gs i k₀) - L)| := by ring_nf
      _ ≤ |I x - I (fun i ↦ gs i k₀)| + |I (fun i ↦ gs i k₀) - L| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hbx hk₀_L
      _ = ε := add_halves ε
  rw [adelicInterLimit_def]; exact tendsto_nhds_limUnder ⟨L, hF⟩

/-- **Unique Continuous Extension Limit Theorem**: every approximating sequence `gs i k ∈ S i`
converging to `g i ∈ closure (S i)` satisfies `I (gs · k) → adelicInterLimit S I g`. -/
theorem tendsto_adelicInterLimit {gs : ∀ i, ℕ → M i} {g : ∀ i, M i}
    (hS : ∀ i k, gs i k ∈ S i) (htend : ∀ i, Tendsto (gs i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ I (fun i ↦ gs i k)) atTop (𝓝 (adelicInterLimit S I g)) := by
  have hg : ∀ i, g i ∈ closure (S i) := fun i ↦ mem_closure_iff_seq_limit.mpr ⟨gs i, hS i, htend i⟩
  exact (tendsto_pi_nhdsWithin_adelicInterLimit hI hg).comp (Filter.tendsto_pi.mpr fun i ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend i)
      (Filter.Eventually.of_forall (hS i)))

/-- On tuples already in `∏ i, S i`, `adelicInterLimit S I g` recovers `I g`. -/
theorem adelicInterLimit_eq_of_mem {g : ∀ i, M i} (hg : ∀ i, g i ∈ S i) :
    adelicInterLimit S I g = I g :=
  tendsto_nhds_unique
    (tendsto_adelicInterLimit hI (gs := fun i _ ↦ g i) (fun i _ ↦ hg i)
      (fun _ ↦ tendsto_const_nhds))
    tendsto_const_nhds

/-- **Lipschitz Stability of `adelicInterLimit`** on `∏ i, closure (S i)`. -/
theorem abs_adelicInterLimit_sub_le {g g' : ∀ i, M i}
    (hg : ∀ i, g i ∈ closure (S i)) (hg' : ∀ i, g' i ∈ closure (S i)) :
    |adelicInterLimit S I g - adelicInterLimit S I g'| ≤
      ∑ i : Fin m, deg i * dist (g i) (g' i) := by
  choose gs hS htend using fun i ↦ mem_closure_iff_seq_limit.mp (hg i)
  choose gs' hS' htend' using fun i ↦ mem_closure_iff_seq_limit.mp (hg' i)
  exact le_of_tendsto_of_tendsto
    ((tendsto_adelicInterLimit hI hS htend).sub (tendsto_adelicInterLimit hI hS' htend')).abs
    (tendsto_finset_sum_nat Finset.univ fun i _ ↦ ((htend i).dist (htend' i)).const_mul (deg i))
    (Filter.Eventually.of_forall fun k ↦
      abs_sub_le_sum_mul_dist_of_update_bound hI (fun i ↦ hS i k) (fun i ↦ hS' i k))
end UpdateBound

/-- **Permutation Symmetry** of `adelicInterLimit` when all slots share `(M₀, S₀)`. -/
theorem adelicInterLimit_comp_perm {M₀ : Type u} [PseudoMetricSpace M₀]
    {S₀ : Set M₀} {I : (Fin m → M₀) → ℝ} {deg : Fin m → ℝ}
    (hI : ∀ (g : Fin m → M₀) (i : Fin m) (y : M₀),
      (∀ j, g j ∈ S₀) → y ∈ S₀ → |I (Function.update g i y) - I g| ≤ deg i * dist y (g i))
    (σ : Equiv.Perm (Fin m))
    (hperm : ∀ g : Fin m → M₀, (∀ j, g j ∈ S₀) → I (g ∘ σ) = I g)
    {g : Fin m → M₀} (hg : ∀ i, g i ∈ closure S₀) :
    adelicInterLimit (fun _ ↦ S₀) I (g ∘ σ) = adelicInterLimit (fun _ ↦ S₀) I g := by
  choose gs hS htend using fun i ↦ mem_closure_iff_seq_limit.mp (hg i)
  have h1 := tendsto_adelicInterLimit (M := fun _ ↦ M₀) hI (gs := fun i k ↦ gs (σ i) k)
    (fun i k ↦ hS (σ i) k) (fun i ↦ htend (σ i))
  rw [show (fun k ↦ I (fun i ↦ gs (σ i) k)) = fun k ↦ I (fun i ↦ gs i k) from
    funext fun k ↦ hperm (fun i ↦ gs i k) (fun i ↦ hS i k)] at h1
  exact tendsto_nhds_unique h1 (tendsto_adelicInterLimit (M := fun _ ↦ M₀) hI hS htend)
end MultilinearTelescoping

section AdelicMetricInterLimit
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
  {m : ℕ} {g₀ : Fin m → ∀ v : Ω, PosContinuousWeight (Y v)}
  {M_mod : Fin m → ∀ v : Ω, Set (PosContinuousWeight (Y v))}
/-- **Zhang Semipositive Arithmetic Intersection Limit** on `AdelicMetricSpace`. -/
theorem adelicMetricInterLimit_tendsto
    {I : (∀ i : Fin m, AdelicMetricSpace w Y (g₀ i)) → ℝ} {deg : Fin m → ℝ}
    (hI : ∀ (g : ∀ i : Fin m, AdelicMetricSpace w Y (g₀ i)) (i : Fin m)
      (y : AdelicMetricSpace w Y (g₀ i)),
      (∀ j, IsModelAdelicMetric (g₀ j) (M_mod j) (g j).metric) →
      IsModelAdelicMetric (g₀ i) (M_mod i) y.metric →
      |I (Function.update g i y) - I g| ≤ deg i * dist y (g i))
    {gs : ∀ i : Fin m, ℕ → AdelicMetricSpace w Y (g₀ i)}
    {g : ∀ i : Fin m, AdelicMetricSpace w Y (g₀ i)}
    (hmod : ∀ i k, IsModelAdelicMetric (g₀ i) (M_mod i) (gs i k).metric)
    (htend : ∀ i, Tendsto (gs i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ I (fun i ↦ gs i k)) atTop
      (𝓝 (adelicInterLimit
        (fun i ↦ {x : AdelicMetricSpace w Y (g₀ i) |
          IsModelAdelicMetric (g₀ i) (M_mod i) x.metric}) I g)) :=
  tendsto_adelicInterLimit hI hmod htend

/-- **Lipschitz Stability of Semipositive Adelic Intersection Numbers** on `AdelicMetricSpace`. -/
theorem abs_adelicMetricInterLimit_sub_le
    {I : (∀ i : Fin m, AdelicMetricSpace w Y (g₀ i)) → ℝ} {deg : Fin m → ℝ}
    (hI : ∀ (g : ∀ i : Fin m, AdelicMetricSpace w Y (g₀ i)) (i : Fin m)
      (y : AdelicMetricSpace w Y (g₀ i)),
      (∀ j, IsModelAdelicMetric (g₀ j) (M_mod j) (g j).metric) →
      IsModelAdelicMetric (g₀ i) (M_mod i) y.metric →
      |I (Function.update g i y) - I g| ≤ deg i * dist y (g i))
    {g g' : ∀ i : Fin m, AdelicMetricSpace w Y (g₀ i)}
    (hg : ∀ i, IsSemipositiveAdelicMetric w (g₀ i) (M_mod i) (g i))
    (hg' : ∀ i, IsSemipositiveAdelicMetric w (g₀ i) (M_mod i) (g' i)) :
    |adelicInterLimit
        (fun i ↦ {x : AdelicMetricSpace w Y (g₀ i) |
          IsModelAdelicMetric (g₀ i) (M_mod i) x.metric}) I g -
      adelicInterLimit
        (fun i ↦ {x : AdelicMetricSpace w Y (g₀ i) |
          IsModelAdelicMetric (g₀ i) (M_mod i) x.metric}) I g'| ≤
      ∑ i : Fin m, deg i * dist (g i) (g' i) :=
  abs_adelicInterLimit_sub_le hI
    (fun i ↦ (isSemipositiveAdelicMetric_iff _ _ _ _).mp (hg i))
    (fun i ↦ (isSemipositiveAdelicMetric_iff _ _ _ _).mp (hg' i))
end AdelicMetricInterLimit

/-! ### Section 2: Multilinear Extension to Integrable (DSP) Adelic Line Bundles -/

section DSPMultilinearExtension
variable {G : Type u} {m : ℕ}
/-- Alternating `2^m`-term multilinear expansion of `I` on pairs `(p, q)` representing `p - q`. -/
def dspAltSum (I : (Fin m → G) → ℝ) (p q : Fin m → G) : ℝ :=
  ∑ ε : Fin m → Bool,
    (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
      I (fun i ↦ if ε i then q i else p i)

/-- Definitional unfolding of `dspAltSum`. -/
theorem dspAltSum_def (I : (Fin m → G) → ℝ) (p q : Fin m → G) :
    dspAltSum I p q =
      ∑ ε : Fin m → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
          I (fun i ↦ if ε i then q i else p i) := by rfl

private lemma update_bool_inv_false {ε : Fin m → Bool} {k : Fin m} (hk : ε k = false) :
    Function.update (Function.update ε k true) k false = ε := by
  funext i; by_cases hi : i = k <;> [ (subst hi; simp [hk]); simp [Function.update, hi] ]

private lemma update_bool_inv_true {ε : Fin m → Bool} {k : Fin m} (hk : ε k = true) :
    Function.update (Function.update ε k false) k true = ε := by
  funext i; by_cases hi : i = k <;> [ (subst hi; simp [hk]); simp [Function.update, hi] ]

private lemma bool_partition (k : Fin m) :
    Disjoint (Finset.univ.filter fun ε : Fin m → Bool ↦ ε k = false)
      (Finset.univ.filter fun ε : Fin m → Bool ↦ ε k = true) ∧
    (Finset.univ.filter fun ε : Fin m → Bool ↦ ε k = false) ∪
      (Finset.univ.filter fun ε : Fin m → Bool ↦ ε k = true) = Finset.univ := by
  refine ⟨Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1, ?_⟩
  ext ε; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  cases ε k <;> simp

private lemma dspAltSum_eq_sum_filter_false (I : (Fin m → G) → ℝ) (p q : Fin m → G) (k : Fin m) :
    dspAltSum I p q =
      ∑ ε ∈ Finset.univ.filter (fun ε : Fin m → Bool ↦ ε k = false),
        (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
          (I (Function.update (fun i ↦ if ε i then q i else p i) k (p k)) -
            I (Function.update (fun i ↦ if ε i then q i else p i) k (q k))) := by
  obtain ⟨hdisj, hunion⟩ := bool_partition k
  let F₀ := Finset.univ.filter (fun ε : Fin m → Bool ↦ ε k = false)
  let F₁ := Finset.univ.filter (fun ε : Fin m → Bool ↦ ε k = true)
  conv_lhs => rw [dspAltSum_def, ← hunion, Finset.sum_union hdisj]
  have hbij : ∑ ε ∈ F₁,
      (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
        I (fun i ↦ if ε i then q i else p i) =
      ∑ ε ∈ F₀,
        -((-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
          I (Function.update (fun i ↦ if ε i then q i else p i) k (q k))) := by
    refine Finset.sum_nbij' (fun ε ↦ Function.update ε k false)
      (fun ε ↦ Function.update ε k true) (fun _ _ ↦ by simp [F₀]) (fun _ _ ↦ by simp [F₁])
      (fun _ hε ↦ update_bool_inv_true (Finset.mem_filter.mp hε).2)
      (fun _ hε ↦ update_bool_inv_false (Finset.mem_filter.mp hε).2) fun ε hε ↦ ?_
    have hk : ε k = true := (Finset.mem_filter.mp hε).2
    let ε₀ := Function.update ε k false
    have hcard : (Finset.univ.filter fun i ↦ ε i = true).card =
        (Finset.univ.filter fun i ↦ ε₀ i = true).card + 1 := by
      have hset : (Finset.univ.filter fun i ↦ ε i = true) =
          insert k (Finset.univ.filter fun i ↦ ε₀ i = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ε₀]
        by_cases hi : i = k <;> [ (subst hi; simp [hk]); simp [Function.update, hi] ]
      rw [hset, Finset.card_insert_of_notMem (by simp [ε₀])]
    have harg : (fun i ↦ if ε i then q i else p i) =
        Function.update (fun i ↦ if ε₀ i then q i else p i) k (q k) := by
      funext i; by_cases hi : i = k <;> [ (subst hi; simp [hk]); simp [ε₀, Function.update, hi] ]
    rw [hcard, pow_succ, harg]; ring
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε hε ↦ ?_
  have hk : ε k = false := (Finset.mem_filter.mp hε).2
  rw [← show (fun i ↦ if ε i then q i else p i) =
      Function.update (fun i ↦ if ε i then q i else p i) k (p k) by
    funext i; by_cases hi : i = k <;> [ (subst hi; simp [hk]); simp [Function.update, hi] ]]; ring

section AddCommGroupDSP
variable [AddCommGroup G]
/-- An element `x : G` is **DSP-decomposable** relative to `P` if `x = p - q` with `p, q ∈ P`. -/
def IsDSPDecomposable (P : Set G) (x : G) : Prop := ∃ p ∈ P, ∃ q ∈ P, x = p - q

/-- Definitional unfolding of `IsDSPDecomposable`. -/
theorem isDSPDecomposable_def (P : Set G) (x : G) :
    IsDSPDecomposable P x = (∃ p ∈ P, ∃ q ∈ P, x = p - q) := by rfl

/-- Equivalence characterization of `IsDSPDecomposable`. -/
theorem isDSPDecomposable_iff (P : Set G) (x : G) :
    IsDSPDecomposable P x ↔ ∃ p ∈ P, ∃ q ∈ P, x = p - q := by rfl

/-- Every element of `P` is DSP-decomposable when `0 ∈ P`. -/
theorem isDSPDecomposable_of_mem {P : Set G} (hP0 : (0 : G) ∈ P) {x : G} (hx : x ∈ P) :
    IsDSPDecomposable P x := ⟨x, hx, 0, hP0, (sub_zero x).symm⟩

/-- DSP-decomposable elements are closed under addition when `P` is additively closed. -/
theorem isDSPDecomposable_add {P : Set G} (hPadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P)
    {x y : G} (hx : IsDSPDecomposable P x) (hy : IsDSPDecomposable P y) :
    IsDSPDecomposable P (x + y) := by
  obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := hy
  exact ⟨p₁ + p₂, hPadd _ hp₁ _ hp₂, q₁ + q₂, hPadd _ hq₁ _ hq₂, by abel⟩

/-- DSP-decomposable elements are closed under negation. -/
theorem isDSPDecomposable_neg {P : Set G} {x : G} (hx : IsDSPDecomposable P x) :
    IsDSPDecomposable P (-x) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hx; exact ⟨q, hq, p, hp, by abel⟩

/-- DSP-decomposable elements are closed under subtraction when `P` is additively closed. -/
theorem isDSPDecomposable_sub {P : Set G} (hPadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P)
    {x y : G} (hx : IsDSPDecomposable P x) (hy : IsDSPDecomposable P y) :
    IsDSPDecomposable P (x - y) := by
  rw [sub_eq_add_neg]; exact isDSPDecomposable_add hPadd hx (isDSPDecomposable_neg hy)

/-- Canonical multilinear extension of `I` from `P^m` to DSP-decomposable `m`-tuples (returning `0`
outside DSP tuples). -/
noncomputable def dspMultilinearExt (P : Set G) (I : (Fin m → G) → ℝ) (x : Fin m → G) : ℝ := by
  classical
  exact if hx : ∀ i, IsDSPDecomposable P (x i) then
    dspAltSum I (fun i ↦ (hx i).choose) (fun i ↦ (hx i).choose_spec.2.choose)
  else 0

section MultiadditiveDSP
variable {P : Set G} {I : (Fin m → G) → ℝ}
  (hI_add : ∀ (g : Fin m → G) (i : Fin m) (a b : G), (∀ j, g j ∈ P) → a ∈ P → b ∈ P →
    I (Function.update g i (a + b)) = I (Function.update g i a) + I (Function.update g i b))
include hI_add
private lemma map_update_zero_of_multiadditive (hP0 : (0 : G) ∈ P)
    {g : Fin m → G} (hg : ∀ j, g j ∈ P) (i : Fin m) : I (Function.update g i 0) = 0 := by
  have h := hI_add g i 0 0 hg hP0 hP0; rw [add_zero] at h; linarith

private lemma dspAltSum_replace_slot {p q : Fin m → G} (hp : ∀ i, p i ∈ P) (hq : ∀ i, q i ∈ P)
    (k : Fin m) {a b : G} (ha : a ∈ P) (hb : b ∈ P) (heq : p k + b = a + q k) :
    dspAltSum I p q = dspAltSum I (Function.update p k a) (Function.update q k b) := by
  rw [dspAltSum_eq_sum_filter_false I p q k,
    dspAltSum_eq_sum_filter_false I (Function.update p k a) (Function.update q k b) k]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  let gε : Fin m → G := fun i ↦ if ε i then q i else p i
  have hgε : ∀ j, gε j ∈ P := fun j ↦ by dsimp [gε]; split_ifs <;> [exact hq j; exact hp j]
  have hup : ∀ w : G, Function.update
      (fun i ↦ if ε i then Function.update q k b i else Function.update p k a i) k w =
      Function.update gε k w := fun _ ↦ by
    funext i; by_cases hi : i = k <;> [ (subst hi; simp); simp [gε, Function.update, hi] ]
  simp only [Function.update_self, hup]
  have hsum1 := hI_add gε k (p k) b hgε (hp k) hb; rw [heq] at hsum1
  have hsum2 := hI_add gε k a (q k) hgε ha (hq k)
  rw [show I (Function.update gε k (p k)) - I (Function.update gε k (q k)) =
    I (Function.update gε k a) - I (Function.update gε k b) by linarith]

/-- **Well-Definedness of `dspAltSum`**: if `p i + q' i = p' i + q i` for all `i : Fin m` with
`p, q, p', q'` in `P`, then `dspAltSum I p q = dspAltSum I p' q'`. -/
theorem dspAltSum_wellDefined {p q p' q' : Fin m → G}
    (hp : ∀ i, p i ∈ P) (hq : ∀ i, q i ∈ P) (hp' : ∀ i, p' i ∈ P) (hq' : ∀ i, q' i ∈ P)
    (heq : ∀ i, p i + q' i = p' i + q i) : dspAltSum I p q = dspAltSum I p' q' := by
  let hp_s : ℕ → Fin m → G := fun k i ↦ if i.val < k then p' i else p i
  let hq_s : ℕ → Fin m → G := fun k i ↦ if i.val < k then q' i else q i
  have hinv : ∀ k ≤ m, dspAltSum I (hp_s k) (hq_s k) = dspAltSum I p q := by
    intro k hk; induction k with
    | zero =>
      rw [show hp_s 0 = p by funext i; simp [hp_s], show hq_s 0 = q by funext i; simp [hq_s]]
    | succ k ih =>
      let kf : Fin m := ⟨k, hk⟩
      have hmp : ∀ i, hp_s k i ∈ P := fun i ↦ by
        dsimp [hp_s]; split_ifs <;> [exact hp' i; exact hp i]
      have hmq : ∀ i, hq_s k i ∈ P := fun i ↦ by
        dsimp [hq_s]; split_ifs <;> [exact hq' i; exact hq i]
      have hsp : hp_s (k + 1) = Function.update (hp_s k) kf (p' kf) :=
        update_prefix_step (M := fun _ ↦ G) p p' kf
      have hsq : hq_s (k + 1) = Function.update (hq_s k) kf (q' kf) :=
        update_prefix_step (M := fun _ ↦ G) q q' kf
      rw [hsp, hsq, ← dspAltSum_replace_slot hI_add hmp hmq kf (hp' kf) (hq' kf)
        (by rw [show hp_s k kf = p kf by simp [hp_s, kf],
          show hq_s k kf = q kf by simp [hq_s, kf]]; exact heq kf)]
      exact ih (Nat.le_of_succ_le hk)
  rw [← show hp_s m = p' by funext i; simp [hp_s, i.isLt],
    ← show hq_s m = q' by funext i; simp [hq_s, i.isLt]]
  exact (hinv m le_rfl).symm

/-- Evaluation of `dspMultilinearExt` via any DSP decomposition `x i = p i - q i`. -/
theorem dspMultilinearExt_eq_dspAltSum {x p q : Fin m → G}
    (hp : ∀ i, p i ∈ P) (hq : ∀ i, q i ∈ P) (hx : ∀ i, x i = p i - q i) :
    dspMultilinearExt P I x = dspAltSum I p q := by
  have hdsp : ∀ i, IsDSPDecomposable P (x i) := fun i ↦ ⟨p i, hp i, q i, hq i, hx i⟩
  rw [dspMultilinearExt]; split_ifs
  refine dspAltSum_wellDefined hI_add (fun i ↦ (hdsp i).choose_spec.1)
    (fun i ↦ (hdsp i).choose_spec.2.choose_spec.1) hp hq fun i ↦
    sub_eq_sub_iff_add_eq_add.mp ((hdsp i).choose_spec.2.choose_spec.2.symm.trans (hx i))

/-- On tuples in `P^m`, `dspMultilinearExt P I x` coincides with `I x`. -/
theorem dspMultilinearExt_eq_of_mem (hP0 : (0 : G) ∈ P) {x : Fin m → G} (hx : ∀ i, x i ∈ P) :
    dspMultilinearExt P I x = I x := by
  rw [dspMultilinearExt_eq_dspAltSum hI_add hx (fun _ ↦ hP0) (fun i ↦ (sub_zero (x i)).symm),
    dspAltSum_def, Finset.sum_eq_single (fun _ : Fin m ↦ false)]
  · simp
  · intro ε _ hne
    obtain ⟨k, hk⟩ : ∃ k : Fin m, ε k = true := by
      by_contra hall; push Not at hall
      exact hne (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    let gε : Fin m → G := fun i ↦ if ε i then 0 else x i
    have hgε : ∀ j, gε j ∈ P := fun j ↦ by dsimp [gε]; split_ifs <;> [exact hP0; exact hx j]
    rw [show (fun i ↦ if ε i then (0 : G) else x i) = Function.update gε k 0 by
      funext i; by_cases hi : i = k <;> [ (subst hi; simp [hk]); simp [gε, Function.update, hi] ],
      map_update_zero_of_multiadditive hI_add hP0 hgε k, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Slotwise additivity of `dspMultilinearExt` on DSP tuples. -/
theorem dspMultilinearExt_update_add (hPadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P)
    {x : Fin m → G} (hx : ∀ j, IsDSPDecomposable P (x j)) (k : Fin m)
    {a b : G} (ha : IsDSPDecomposable P a) (hb : IsDSPDecomposable P b) :
    dspMultilinearExt P I (Function.update x k (a + b)) =
      dspMultilinearExt P I (Function.update x k a) +
        dspMultilinearExt P I (Function.update x k b) := by
  choose p hp q hq hxpq using hx
  obtain ⟨pa, hpa, qa, hqa, rfl⟩ := ha; obtain ⟨pb, hpb, qb, hqb, rfl⟩ := hb
  have heval : ∀ {u v : G}, u ∈ P → v ∈ P →
      dspMultilinearExt P I (Function.update x k (u - v)) =
        dspAltSum I (Function.update p k u) (Function.update q k v) := fun hu hv ↦
    dspMultilinearExt_eq_dspAltSum hI_add
      (fun j ↦ by rcases eq_or_ne j k with rfl | hj <;> [simp [hu]; simp [hp, hj]])
      (fun j ↦ by rcases eq_or_ne j k with rfl | hj <;> [simp [hv]; simp [hq, hj]])
      (fun j ↦ by rcases eq_or_ne j k with rfl | hj <;> [simp; simp [hxpq, hj]])
  have h1 : dspMultilinearExt P I (Function.update x k (pa - qa + (pb - qb))) =
      dspAltSum I (Function.update p k (pa + pb)) (Function.update q k (qa + qb)) := by
    rw [show pa - qa + (pb - qb) = (pa + pb) - (qa + qb) by abel]
    exact heval (hPadd _ hpa _ hpb) (hPadd _ hqa _ hqb)
  rw [h1, heval hpa hqa, heval hpb hqb, dspAltSum_eq_sum_filter_false _ _ _ k,
    dspAltSum_eq_sum_filter_false _ _ _ k, dspAltSum_eq_sum_filter_false _ _ _ k,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  let gε : Fin m → G := fun i ↦ if ε i then q i else p i
  have hgε : ∀ j, gε j ∈ P := fun j ↦ by dsimp [gε]; split_ifs <;> [exact hq j; exact hp j]
  have hup : ∀ (u v w : G),
      Function.update (fun i ↦ if ε i then Function.update q k v i else Function.update p k u i)
        k w = Function.update gε k w := fun _ _ _ ↦ by
    funext i; by_cases hi : i = k <;> [ (subst hi; simp); simp [gε, Function.update, hi] ]
  simp only [Function.update_self, hup]
  rw [hI_add gε k pa pb hgε hpa hpb, hI_add gε k qa qb hgε hqa hqb]; ring

/-- Slotwise negation of `dspMultilinearExt` on DSP tuples. -/
theorem dspMultilinearExt_update_neg {x : Fin m → G} (hx : ∀ j, IsDSPDecomposable P (x j))
    (k : Fin m) :
    dspMultilinearExt P I (Function.update x k (-x k)) = -dspMultilinearExt P I x := by
  choose p hp q hq hxpq using hx
  have h1 : dspMultilinearExt P I (Function.update x k (-x k)) =
      dspAltSum I (Function.update p k (q k)) (Function.update q k (p k)) :=
    dspMultilinearExt_eq_dspAltSum hI_add
      (fun j ↦ by rcases eq_or_ne j k with rfl | hj <;> [simp [hq]; simp [hp, hj]])
      (fun j ↦ by rcases eq_or_ne j k with rfl | hj <;> [simp [hp]; simp [hq, hj]])
      (fun j ↦ by rcases eq_or_ne j k with rfl | hj <;> [simp [hxpq]; simp [hxpq, hj]])
  rw [h1, dspMultilinearExt_eq_dspAltSum hI_add hp hq hxpq,
    dspAltSum_eq_sum_filter_false _ _ _ k, dspAltSum_eq_sum_filter_false _ _ _ k,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  let gε : Fin m → G := fun i ↦ if ε i then q i else p i
  have hup : ∀ w : G,
      Function.update (fun i ↦ if ε i then Function.update q k (p k) i else
        Function.update p k (q k) i) k w = Function.update gε k w := fun _ ↦ by
    funext i; by_cases hi : i = k <;> [ (subst hi; simp); simp [gε, Function.update, hi] ]
  simp only [Function.update_self, hup]; ring

/-- Slotwise subtraction of `dspMultilinearExt` on DSP tuples. -/
theorem dspMultilinearExt_update_sub (hPadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P)
    {x : Fin m → G} (hx : ∀ j, IsDSPDecomposable P (x j)) (k : Fin m)
    {a b : G} (ha : IsDSPDecomposable P a) (hb : IsDSPDecomposable P b) :
    dspMultilinearExt P I (Function.update x k (a - b)) =
      dspMultilinearExt P I (Function.update x k a) -
        dspMultilinearExt P I (Function.update x k b) := by
  rw [sub_eq_add_neg, dspMultilinearExt_update_add hI_add hPadd hx k ha (isDSPDecomposable_neg hb)]
  have hx' : ∀ j, IsDSPDecomposable P (Function.update x k b j) := fun j ↦ by
    rcases eq_or_ne j k with rfl | hj <;> [simpa using hb; simpa [hj] using hx j]
  have hneg := dspMultilinearExt_update_neg hI_add hx' k
  simp only [Function.update_idem, Function.update_self] at hneg
  rw [hneg, sub_eq_add_neg]

/-- Permutation symmetry of `dspMultilinearExt` on DSP tuples. -/
theorem dspMultilinearExt_comp_perm (σ : Equiv.Perm (Fin m))
    (hperm : ∀ g : Fin m → G, (∀ j, g j ∈ P) → I (g ∘ σ) = I g)
    {x : Fin m → G} (hx : ∀ i, IsDSPDecomposable P (x i)) :
    dspMultilinearExt P I (x ∘ σ) = dspMultilinearExt P I x := by
  choose p hp q hq hxpq using hx
  rw [dspMultilinearExt_eq_dspAltSum (x := x ∘ σ) hI_add (fun i ↦ hp (σ i)) (fun i ↦ hq (σ i))
    (fun i ↦ hxpq (σ i)), dspMultilinearExt_eq_dspAltSum hI_add hp hq hxpq,
    dspAltSum_def, dspAltSum_def]
  refine Finset.sum_nbij' (fun ε ↦ ε ∘ σ.symm) (fun ε ↦ ε ∘ σ)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ by funext i; simp) (fun _ _ ↦ by funext i; simp) fun ε _ ↦ ?_
  have hcard : (Finset.univ.filter fun i ↦ ε i = true).card =
      (Finset.univ.filter fun i ↦ (ε ∘ σ.symm) i = true).card := by
    refine Finset.card_nbij' (fun i ↦ σ i) (fun i ↦ σ.symm i) ?_ ?_ (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp)
    · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa using hi.2⟩
    · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
  have hIeq : I (fun i ↦ if ε i then q (σ i) else p (σ i)) =
      I (fun i ↦ if (ε ∘ σ.symm) i then q i else p i) := by
    rw [show (fun i ↦ if ε i then q (σ i) else p (σ i)) =
      (fun i ↦ if (ε ∘ σ.symm) i then q i else p i) ∘ σ by funext i; simp]
    exact hperm _ fun j ↦ by dsimp; split_ifs <;> [exact hq j; exact hp j]
  rw [hcard, hIeq]
end MultiadditiveDSP
end AddCommGroupDSP

/-- **DSP Perturbation Estimate**: under the slotwise metric update bound on `P`,
`|dspAltSum I p q - dspAltSum I p' q'|` is bounded by
`(2 : ℝ) ^ (m - 1) * ∑ i, deg i * (dist (p i) (p' i) + dist (q i) (q' i))`. -/
theorem abs_dspAltSum_sub_le [PseudoMetricSpace G]
    {P : Set G} {I : (Fin m → G) → ℝ} {deg : Fin m → ℝ}
    (hI : ∀ (g : Fin m → G) (i : Fin m) (y : G),
      (∀ j, g j ∈ P) → y ∈ P → |I (Function.update g i y) - I g| ≤ deg i * dist y (g i))
    {p q p' q' : Fin m → G}
    (hp : ∀ i, p i ∈ P) (hq : ∀ i, q i ∈ P) (hp' : ∀ i, p' i ∈ P) (hq' : ∀ i, q' i ∈ P) :
    |dspAltSum I p q - dspAltSum I p' q'| ≤
      (2 : ℝ) ^ (m - 1) * ∑ i : Fin m, deg i * (dist (p i) (p' i) + dist (q i) (q' i)) := by
  cases m with
  | zero =>
    simp [show p = p' from funext fun i ↦ Fin.elim0 i, show q = q' from funext fun i ↦ Fin.elim0 i]
  | succ n =>
    simp only [Nat.add_sub_cancel]; rw [dspAltSum_def, dspAltSum_def, ← Finset.sum_sub_distrib]
    have h1 : |∑ ε : Fin (n + 1) → Bool,
        ((-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
            I (fun i ↦ if ε i then q i else p i) -
          (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ ε i = true).card *
            I (fun i ↦ if ε i then q' i else p' i))| ≤
        ∑ ε : Fin (n + 1) → Bool, ∑ i : Fin (n + 1),
          deg i * dist (if ε i then q i else p i) (if ε i then q' i else p' i) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_sub_le_sum_mul_dist_of_update_bound (M := fun _ ↦ G) hI
        (fun i ↦ by split_ifs <;> [exact hq i; exact hp i])
        (fun i ↦ by split_ifs <;> [exact hq' i; exact hp' i])
    refine h1.trans_eq ?_; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]
    obtain ⟨hdisj, hunion⟩ := bool_partition i
    let F₀ := Finset.univ.filter (fun ε : Fin (n + 1) → Bool ↦ ε i = false)
    let F₁ := Finset.univ.filter (fun ε : Fin (n + 1) → Bool ↦ ε i = true)
    have hcard_eq : F₀.card = F₁.card :=
      Finset.card_nbij' (fun ε ↦ Function.update ε i true)
        (fun ε ↦ Function.update ε i false) (fun _ _ ↦ by simp [F₁]) (fun _ _ ↦ by simp [F₀])
        (fun _ hε ↦ update_bool_inv_false (Finset.mem_filter.mp hε).2)
        (fun _ hε ↦ update_bool_inv_true (Finset.mem_filter.mp hε).2)
    have hcard_sum : F₀.card + F₁.card = 2 ^ (n + 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hcard0 : F₀.card = 2 ^ n := by omega
    have hcard1 : F₁.card = 2 ^ n := by omega
    have hslot : ∑ ε : Fin (n + 1) → Bool,
        dist (if ε i then q i else p i) (if ε i then q' i else p' i) =
        (2 : ℝ) ^ n * (dist (p i) (p' i) + dist (q i) (q' i)) := by
      rw [← hunion, Finset.sum_union hdisj,
        show ∑ ε ∈ F₀, dist (if ε i then q i else p i) (if ε i then q' i else p' i) =
            ∑ _ε ∈ F₀, dist (p i) (p' i) from
          Finset.sum_congr rfl fun ε hε ↦ by simp [(Finset.mem_filter.mp hε).2],
        show ∑ ε ∈ F₁, dist (if ε i then q i else p i) (if ε i then q' i else p' i) =
            ∑ _ε ∈ F₁, dist (q i) (q' i) from
          Finset.sum_congr rfl fun ε hε ↦ by simp [(Finset.mem_filter.mp hε).2],
        Finset.sum_const, Finset.sum_const, hcard0, hcard1, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hslot]; ring
end DSPMultilinearExtension

/-! ### Section 3: Tate's Telescoping Contraction for Polarized Endomorphisms -/

section TateContraction
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
private lemma localSupNorm_comp_le {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    (g : C(Z, ℝ)) (f : C(Z, Z)) : localSupNorm (g.comp f) ≤ localSupNorm g :=
  localSupNorm_le (localSupNorm_nonneg g) fun x ↦ abs_le_localSupNorm g (f x)

/-- Tate's renormalization operator on weighted `ℓ¹` adelic potentials:
`φ ↦ (1 / q) • (φ ∘ f + ψ₀)`. -/
noncomputable def tatePotentialOp (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ)
    (ψ₀ : AdelicPotential w Y) (φ : AdelicPotential w Y) : AdelicPotential w Y where
  toFun v := ((q : ℝ)⁻¹) • ((φ.toFun v).comp (f v) + ψ₀.toFun v)
  summable_weight_mul_norm := by
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    refine Summable.of_nonneg_of_le
      (fun v ↦ mul_nonneg (w.weight_nonneg v) (localSupNorm_nonneg _)) (fun v ↦ ?_)
      ((φ.summable_weight_mul_norm.add ψ₀.summable_weight_mul_norm).mul_left (q : ℝ)⁻¹)
    rw [localSupNorm_smul, abs_of_nonneg hq_nonneg]
    have hle := (localSupNorm_add_le ((φ.toFun v).comp (f v)) (ψ₀.toFun v)).trans
      (add_le_add (localSupNorm_comp_le (φ.toFun v) (f v)) le_rfl)
    linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (w.weight_nonneg v) hq_nonneg)]

/-- Placewise evaluation formula for `tatePotentialOp`. -/
@[simp, grind =] theorem tatePotentialOp_toFun (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ)
    (ψ₀ φ : AdelicPotential w Y) (v : Ω) :
    (tatePotentialOp f q ψ₀ φ).toFun v = ((q : ℝ)⁻¹) • ((φ.toFun v).comp (f v) + ψ₀.toFun v) := by
  rfl

private lemma dist_tatePotentialOp_le (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ)
    (ψ₀ φ₁ φ₂ : AdelicPotential w Y) :
    dist (tatePotentialOp f q ψ₀ φ₁) (tatePotentialOp f q ψ₀ φ₂) ≤ (q : ℝ)⁻¹ * dist φ₁ φ₂ := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  rw [AdelicPotential.dist_eq, AdelicPotential.dist_eq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun v ↦ ?_)
    (tatePotentialOp f q ψ₀ φ₁ - tatePotentialOp f q ψ₀ φ₂).summable_weight_mul_norm
    ((φ₁ - φ₂).summable_weight_mul_norm.mul_left (q : ℝ)⁻¹)
  have hdiff : (tatePotentialOp f q ψ₀ φ₁).toFun v - (tatePotentialOp f q ψ₀ φ₂).toFun v =
      ((q : ℝ)⁻¹) • ((φ₁.toFun v - φ₂.toFun v).comp (f v)) := by
    ext x; simp [tatePotentialOp_toFun]; ring
  rw [hdiff, localSupNorm_smul, abs_of_nonneg hq_nonneg]
  linarith [mul_le_mul_of_nonneg_left (localSupNorm_comp_le (φ₁.toFun v - φ₂.toFun v) (f v))
    (mul_nonneg (w.weight_nonneg v) hq_nonneg)]
variable {g₀ : ∀ v : Ω, PosContinuousWeight (Y v)}
local instance instNonemptyAdelicMetricSpace : Nonempty (AdelicMetricSpace w Y g₀) :=
  ⟨AdelicMetricSpace.refMetric⟩

/-- Tate's renormalization operator on `AdelicMetricSpace w Y g₀`. -/
noncomputable def tateMetricOp (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ) (ψ₀ : AdelicPotential w Y)
    (g : AdelicMetricSpace w Y g₀) : AdelicMetricSpace w Y g₀ :=
  (adelicMetricSpaceEquiv w Y g₀).symm (tatePotentialOp f q ψ₀ (adelicMetricSpaceEquiv w Y g₀ g))

/-- Definitional unfolding of `tateMetricOp`. -/
theorem tateMetricOp_def (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ) (ψ₀ : AdelicPotential w Y)
    (g : AdelicMetricSpace w Y g₀) :
    tateMetricOp f q ψ₀ g =
      (adelicMetricSpaceEquiv w Y g₀).symm
        (tatePotentialOp f q ψ₀ (adelicMetricSpaceEquiv w Y g₀ g)) := by rfl

/-- Relative potential of `tateMetricOp f q ψ₀ g` from the reference metric `g₀`. -/
@[simp, grind =] theorem tateMetricOp_relPotential (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ)
    (ψ₀ : AdelicPotential w Y) (g : AdelicMetricSpace w Y g₀) :
    AdelicMetricSpace.refMetric.relPotential (tateMetricOp f q ψ₀ g) =
      tatePotentialOp f q ψ₀ (AdelicMetricSpace.refMetric.relPotential g) := by
  simp [tateMetricOp_def]

/-- Pointwise metric evaluation formula for `tateMetricOp f q ψ₀ g`. -/
theorem tateMetricOp_metric_toFun (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ)
    (ψ₀ : AdelicPotential w Y) (g : AdelicMetricSpace w Y g₀) (v : Ω) (x : Y v) :
    ((tateMetricOp f q ψ₀ g).metric v).toFun x =
      (g₀ v).toFun x * Real.exp (-((q : ℝ)⁻¹ *
        (logRatio (g₀ v) (g.metric v) (f v x) + ψ₀.toFun v x))) := by
  simp only [tateMetricOp_def, adelicMetricSpaceEquiv_symm_apply, adelicMetricSpaceEquiv_apply,
    AdelicMetricSpace.twist_metric, AdelicMetricSpace.refMetric_metric,
    PosContinuousWeight.twist_toFun, tatePotentialOp_toFun, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.comp_apply, smul_eq_mul,
    AdelicMetricSpace.relPotential_toFun]

/-- Contraction bound `dist (T g₁) (T g₂) ≤ q⁻¹ * dist g₁ g₂` for `tateMetricOp`. -/
theorem dist_tateMetricOp_le (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ) (ψ₀ : AdelicPotential w Y)
    (g₁ g₂ : AdelicMetricSpace w Y g₀) :
    dist (tateMetricOp f q ψ₀ g₁) (tateMetricOp f q ψ₀ g₂) ≤ (q : ℝ)⁻¹ * dist g₁ g₂ := by
  rw [tateMetricOp_def, tateMetricOp_def, (adelicMetricSpaceEquiv w Y g₀).symm.isometry.dist_eq]
  simpa only [(adelicMetricSpaceEquiv w Y g₀).isometry.dist_eq] using
    dist_tatePotentialOp_le f q ψ₀ (adelicMetricSpaceEquiv w Y g₀ g₁)
      (adelicMetricSpaceEquiv w Y g₀ g₂)

/-- For degree `q ≥ 2`, `tateMetricOp f q ψ₀` is a `q⁻¹`-contraction on `AdelicMetricSpace`. -/
theorem contractingWith_tateMetricOp (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) :
    ContractingWith ⟨(q : ℝ)⁻¹, by positivity⟩ (tateMetricOp (g₀ := g₀) f q ψ₀) :=
  ⟨inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q)),
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ dist_tateMetricOp_le f q ψ₀ g₁ g₂⟩

/-- **Canonical Dynamical Adelic Metric** of `(f, q, ψ₀)` via Banach's fixed-point theorem. -/
noncomputable def tateCanonicalMetric (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) : AdelicMetricSpace w Y g₀ :=
  (contractingWith_tateMetricOp (g₀ := g₀) f hq ψ₀).fixedPoint (tateMetricOp f q ψ₀)

/-- Fixed-point equation for `tateCanonicalMetric`. -/
theorem tateCanonicalMetric_fixed (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) :
    tateMetricOp f q ψ₀ (tateCanonicalMetric (g₀ := g₀) f hq ψ₀) =
      tateCanonicalMetric (g₀ := g₀) f hq ψ₀ :=
  (contractingWith_tateMetricOp (g₀ := g₀) f hq ψ₀).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point `tateCanonicalMetric`. -/
theorem tateCanonicalMetric_unique (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) {g : AdelicMetricSpace w Y g₀}
    (hg : tateMetricOp f q ψ₀ g = g) :
    g = tateCanonicalMetric (g₀ := g₀) f hq ψ₀ :=
  (contractingWith_tateMetricOp (g₀ := g₀) f hq ψ₀).fixedPoint_unique hg

/-- Exact polarized invariance equation satisfied pointwise by `tateCanonicalMetric`. -/
theorem tateCanonicalMetric_metric_pow_eq (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) (v : Ω) (x : Y v) :
    ((tateCanonicalMetric (g₀ := g₀) f hq ψ₀).metric v).toFun x ^ q =
      (g₀ v).toFun x ^ q *
        (((tateCanonicalMetric (g₀ := g₀) f hq ψ₀).metric v).toFun (f v x) /
          (g₀ v).toFun (f v x)) * Real.exp (-ψ₀.toFun v x) := by
  let gcan := tateCanonicalMetric (g₀ := g₀) f hq ψ₀
  have hfix := (congrArg (fun m : AdelicMetricSpace w Y g₀ ↦ (m.metric v).toFun x)
    (tateCanonicalMetric_fixed (g₀ := g₀) f hq ψ₀).symm).trans
    (tateMetricOp_metric_toFun f q ψ₀ gcan v x)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (gcan.metric v).toFun x ^ q = _; rw [hfix, mul_pow, ← Real.exp_nat_mul]
  have hexp : (q : ℝ) * -((q : ℝ)⁻¹ * (logRatio (g₀ v) (gcan.metric v) (f v x) + ψ₀.toFun v x)) =
      -Real.log ((g₀ v).toFun (f v x) / (gcan.metric v).toFun (f v x)) + -ψ₀.toFun v x := by
    rw [logRatio_apply]; field_simp [hq0]; ring
  rw [hexp, Real.exp_add, Real.exp_neg,
    Real.exp_log (div_pos ((g₀ v).pos (f v x)) ((gcan.metric v).pos (f v x))), inv_div, mul_assoc]

/-- One-step geometric contraction estimate for iterates of `tateMetricOp`. -/
theorem dist_tateMetricOp_iterate_succ_le (f : ∀ v : Ω, C(Y v, Y v)) (q : ℕ)
    (ψ₀ : AdelicPotential w Y) (g : AdelicMetricSpace w Y g₀) (k : ℕ) :
    dist ((tateMetricOp f q ψ₀)^[k + 1] g) ((tateMetricOp f q ψ₀)^[k] g) ≤
      ((q : ℝ)⁻¹) ^ k * dist (tateMetricOp f q ψ₀ g) g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [congrArg₂ dist (Function.iterate_succ_apply' _ (k + 1) g)
      (Function.iterate_succ_apply' _ k g)]
    exact (dist_tateMetricOp_le f q ψ₀ _ _).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ']; ring))

/-- Quantitative geometric convergence rate of `tateMetricOp` iterates to `tateCanonicalMetric`. -/
theorem dist_tateMetricOp_iterate_canonical_le (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) (g : AdelicMetricSpace w Y g₀) (k : ℕ) :
    dist ((tateMetricOp f q ψ₀)^[k] g) (tateCanonicalMetric (g₀ := g₀) f hq ψ₀) ≤
      ((q : ℝ)⁻¹) ^ k / (1 - (q : ℝ)⁻¹) * dist (tateMetricOp f q ψ₀ g) g := by
  refine ((contractingWith_tateMetricOp (g₀ := g₀) f hq ψ₀).apriori_dist_iterate_fixedPoint_le
    g k).trans_eq ?_
  change dist g (tateMetricOp f q ψ₀ g) * ((q : ℝ)⁻¹) ^ k / (1 - (q : ℝ)⁻¹) = _
  rw [dist_comm g]; ring

/-- Convergence of `tateMetricOp` iterates to `tateCanonicalMetric` from any starting metric. -/
theorem tendsto_tateMetricOp_iterate (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y) (g : AdelicMetricSpace w Y g₀) :
    Tendsto (fun k ↦ (tateMetricOp f q ψ₀)^[k] g) atTop
      (𝓝 (tateCanonicalMetric (g₀ := g₀) f hq ψ₀)) :=
  (contractingWith_tateMetricOp (g₀ := g₀) f hq ψ₀).tendsto_iterate_fixedPoint g

/-- **Zhang Semipositivity of `tateCanonicalMetric`**: if `tateMetricOp` preserves Zhang
semipositivity and a semipositive starting metric exists, the canonical metric is semipositive. -/
theorem isSemipositive_tateCanonicalMetric {M : ∀ v : Ω, Set (PosContinuousWeight (Y v))}
    (f : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q) (ψ₀ : AdelicPotential w Y)
    {g : AdelicMetricSpace w Y g₀} (hg : IsSemipositiveAdelicMetric w g₀ M g)
    (hpres : ∀ m : AdelicMetricSpace w Y g₀, IsSemipositiveAdelicMetric w g₀ M m →
      IsSemipositiveAdelicMetric w g₀ M (tateMetricOp f q ψ₀ m)) :
    IsSemipositiveAdelicMetric w g₀ M (tateCanonicalMetric (g₀ := g₀) f hq ψ₀) :=
  isSemipositiveAdelicMetric_of_tendsto
    (fun k ↦ Nat.rec hg (fun _ ih ↦ by rw [Function.iterate_succ_apply']; exact hpres _ ih) k)
    (tendsto_tateMetricOp_iterate f hq ψ₀ g)
end TateContraction

/-! ### Section 4: Canonical Dynamical Height, Adelic Height Bridge & Preperiodic Points -/

section CanonicalDynamicalHeight
variable {α : Type u}
/-- A point `x` is **preperiodic** for `f : α → α` if two distinct forward iterates coincide. -/
def IsPreperiodic (f : α → α) (x : α) : Prop := ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x

/-- Definitional unfolding of `IsPreperiodic`. -/
theorem isPreperiodic_def (f : α → α) (x : α) :
    IsPreperiodic f x = (∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x) := by rfl

/-- Equivalence characterization of `IsPreperiodic`. -/
theorem isPreperiodic_iff (f : α → α) (x : α) :
    IsPreperiodic f x ↔ ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x := by rfl

/-- A point is preperiodic if and only if its forward orbit is finite. -/
theorem isPreperiodic_iff_finite_orbit (f : α → α) (x : α) :
    IsPreperiodic f x ↔ (Set.range fun k : ℕ ↦ f^[k] x).Finite := by
  classical
  constructor
  · rintro ⟨m, n, hmn, heq⟩
    have hmem : ∀ k : ℕ, ∃ j < n, f^[k] x = f^[j] x := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk : k < n
        · exact ⟨k, hk, rfl⟩
        · push Not at hk; obtain ⟨j, hj, hjeq⟩ := ih (k - (n - m)) (by omega)
          refine ⟨j, hj, ?_⟩
          rw [show k = (k - n) + n by omega, Function.iterate_add_apply, ← heq,
            ← Function.iterate_add_apply, ← show k - (n - m) = (k - n) + m by omega, hjeq]
    refine ((Finset.range n).image (fun j ↦ f^[j] x)).finite_toSet.subset ?_
    rintro y ⟨k, rfl⟩; obtain ⟨j, hj, hjeq⟩ := hmem k
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hjeq.symm⟩)
  · intro hfin
    have hnotinj : ¬ Function.Injective (fun k : ℕ ↦ f^[k] x) := fun hinj ↦ by
      have hpre : ((fun k : ℕ ↦ f^[k] x) ⁻¹' Set.range fun k : ℕ ↦ f^[k] x).Finite :=
        hfin.preimage fun a _ b _ h ↦ hinj h
      rw [Set.preimage_range] at hpre; exact Set.infinite_univ hpre
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, hab⟩
    · exact ⟨b, a, hgt, hab.symm⟩

/-- Preperiodicity is invariant under applying `f`. -/
theorem isPreperiodic_map (f : α → α) (x : α) : IsPreperiodic f (f x) ↔ IsPreperiodic f x := by
  constructor
  · rintro ⟨m, n, hmn, heq⟩
    exact ⟨m + 1, n + 1, by omega, by simpa only [Function.iterate_succ_apply] using heq⟩
  · rintro ⟨m, n, hmn, heq⟩
    exact ⟨m, n, hmn, by
      simpa only [← Function.iterate_succ_apply', Function.iterate_succ_apply] using congrArg f heq⟩

/-- Preperiodicity is invariant under arbitrary iterates `f^[k]`. -/
theorem isPreperiodic_iterate (f : α → α) (k : ℕ) (x : α) :
    IsPreperiodic f (f^[k] x) ↔ IsPreperiodic f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', isPreperiodic_map, ih]

/-- Call–Silverman–Tate **canonical dynamical height** `lim_{k → ∞} q^{-k} h(f^[k] x)`. -/
noncomputable def canonicalHeight (f : α → α) (q : ℝ) (h : α → ℝ) (x : α) : ℝ :=
  limUnder atTop (fun k : ℕ ↦ (q ^ k)⁻¹ * h (f^[k] x))

/-- Definitional unfolding of `canonicalHeight`. -/
theorem canonicalHeight_def (f : α → α) (q : ℝ) (h : α → ℝ) (x : α) :
    canonicalHeight f q h x = limUnder atTop (fun k : ℕ ↦ (q ^ k)⁻¹ * h (f^[k] x)) := by rfl
section TateHeight
variable {f : α → α} {q C : ℝ} {h : α → ℝ} (hq : 1 < q) (hbound : ∀ y, |h (f y) - q * h y| ≤ C)
include hq hbound
/-- Single-step telescoping bound in Tate's limit construction. -/
theorem tate_telescoping_step_le (x : α) (k : ℕ) :
    |(q ^ (k + 1))⁻¹ * h (f^[k + 1] x) - (q ^ k)⁻¹ * h (f^[k] x)| ≤ C * (q⁻¹) ^ (k + 1) := by
  have hq_pos : 0 < q := by linarith
  have hdiff : (q ^ (k + 1))⁻¹ * h (f^[k + 1] x) - (q ^ k)⁻¹ * h (f^[k] x) =
      (q⁻¹) ^ (k + 1) * (h (f (f^[k] x)) - q * h (f^[k] x)) := by
    rw [Function.iterate_succ_apply', inv_pow, pow_succ]; field_simp [hq_pos.ne']
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q⁻¹) ^ (k + 1)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound (f^[k] x)) (by positivity)

/-- Convergence of Tate's normalized sequence `k ↦ q^{-k} h(f^[k] x)` to `canonicalHeight`. -/
theorem tendsto_canonicalHeight (x : α) :
    Tendsto (fun k : ℕ ↦ (q ^ k)⁻¹ * h (f^[k] x)) atTop (𝓝 (canonicalHeight f q h x)) := by
  have hcauchy : CauchySeq (fun k : ℕ ↦ (q ^ k)⁻¹ * h (f^[k] x)) :=
    cauchySeq_of_le_geometric q⁻¹ (C * q⁻¹) (inv_lt_one_of_one_lt₀ hq) fun k ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (tate_telescoping_step_le hq hbound x k).trans_eq (by rw [pow_succ']; ring)
  rw [canonicalHeight_def]; exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

/-- Quantitative tail bound `|q^{-n} h(f^[n] x) - ĥ_f(x)| ≤ C * (q⁻¹)^n / (q - 1)`. -/
theorem abs_iterate_sub_canonicalHeight_le (x : α) (n : ℕ) :
    |(q ^ n)⁻¹ * h (f^[n] x) - canonicalHeight f q h x| ≤ C * (q⁻¹) ^ n / (q - 1) := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hdist := dist_le_of_le_geometric_of_tendsto q⁻¹ (C * q⁻¹) (inv_lt_one_of_one_lt₀ hq)
    (fun k ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (tate_telescoping_step_le hq hbound x k).trans_eq (by rw [pow_succ']; ring))
    (tendsto_canonicalHeight hq hbound x) n
  rw [Real.dist_eq] at hdist; refine hdist.trans_eq ?_
  rw [show 1 - q⁻¹ = (q - 1) / q by field_simp [hq_pos.ne']]; field_simp [hq_pos.ne', hq1.ne']

/-- Uniform discrepancy bound `|canonicalHeight f q h x - h x| ≤ C / (q - 1)`. -/
theorem abs_canonicalHeight_sub_le (x : α) :
    |canonicalHeight f q h x - h x| ≤ C / (q - 1) := by
  simpa only [pow_zero, inv_one, one_mul, Function.iterate_zero_apply, mul_one,
    abs_sub_comm] using abs_iterate_sub_canonicalHeight_le hq hbound x 0

/-- Functional equation `canonicalHeight f q h (f x) = q * canonicalHeight f q h x`. -/
theorem canonicalHeight_map (x : α) :
    canonicalHeight f q h (f x) = q * canonicalHeight f q h x := by
  have hq_pos : 0 < q := by linarith
  have h2 := ((tendsto_canonicalHeight hq hbound x).comp (tendsto_add_atTop_nat 1)).const_mul q
  dsimp only [Function.comp_def] at h2
  rw [show (fun k : ℕ ↦ q * ((q ^ (k + 1))⁻¹ * h (f^[k + 1] x))) =
      fun k : ℕ ↦ (q ^ k)⁻¹ * h (f^[k] (f x)) by
    funext k; rw [Function.iterate_succ_apply, pow_succ]; field_simp [hq_pos.ne']] at h2
  exact tendsto_nhds_unique (tendsto_canonicalHeight hq hbound (f x)) h2

/-- Iterated functional equation `canonicalHeight f q h (f^[k] x) = q^k * canonicalHeight f q h x`.
-/
theorem canonicalHeight_iterate (k : ℕ) (x : α) :
    canonicalHeight f q h (f^[k] x) = q ^ k * canonicalHeight f q h x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', canonicalHeight_map hq hbound, ih, pow_succ', mul_assoc]

/-- Nonnegativity of `canonicalHeight` when the base height `h` is nonnegative. -/
theorem canonicalHeight_nonneg (hnonneg : ∀ y, 0 ≤ h y) (x : α) :
    0 ≤ canonicalHeight f q h x := by
  have : 0 < q := by linarith
  exact ge_of_tendsto (tendsto_canonicalHeight hq hbound x)
    (Filter.Eventually.of_forall fun k ↦ mul_nonneg (by positivity) (hnonneg _))

/-- Every preperiodic point has vanishing canonical height (unconditionally, without Northcott). -/
theorem canonicalHeight_eq_zero_of_isPreperiodic {x : α} (hx : IsPreperiodic f x) :
    canonicalHeight f q h x = 0 := by
  obtain ⟨m, n, hmn, heq⟩ := hx
  have h1 := congrArg (canonicalHeight f q h) heq
  rw [canonicalHeight_iterate hq hbound m x, canonicalHeight_iterate hq hbound n x] at h1
  exact (mul_eq_zero.mp (by linarith : (q ^ n - q ^ m) * canonicalHeight f q h x = 0)).resolve_left
    (sub_ne_zero.mpr (pow_lt_pow_right₀ hq hmn).ne')

/-- **Preperiodic Characterization under Northcott Finiteness**: when every sublevel set
`{y | h y ≤ B}` is finite, `IsPreperiodic f x ↔ canonicalHeight f q h x = 0`. -/
theorem isPreperiodic_iff_canonicalHeight_eq_zero
    (hnorth : ∀ B : ℝ, {y : α | h y ≤ B}.Finite) (x : α) :
    IsPreperiodic f x ↔ canonicalHeight f q h x = 0 := by
  refine ⟨canonicalHeight_eq_zero_of_isPreperiodic hq hbound, fun hzero ↦ ?_⟩
  rw [isPreperiodic_iff_finite_orbit]
  refine (hnorth (C / (q - 1))).subset ?_
  rintro y ⟨k, rfl⟩
  have habs := abs_canonicalHeight_sub_le hq hbound (f^[k] x)
  rw [canonicalHeight_iterate hq hbound k x, hzero, mul_zero, zero_sub, abs_neg] at habs
  exact (le_abs_self _).trans habs
end TateHeight

/-- Uniqueness of the canonical height under `H (f y) = q * H y` and bounded distance from `h`. -/
theorem canonicalHeight_unique {f : α → α} {q B : ℝ} {h H : α → ℝ}
    (hq : 1 < q) (hH_map : ∀ y, H (f y) = q * H y) (hH_diff : ∀ y, |H y - h y| ≤ B) (x : α) :
    H x = canonicalHeight f q h x := by
  have hq_pos : 0 < q := by linarith
  have hH_iter : ∀ k : ℕ, H (f^[k] x) = q ^ k * H x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hH_map, ih, pow_succ', mul_assoc]
  have htend : Tendsto (fun k : ℕ ↦ (q ^ k)⁻¹ * h (f^[k] x)) atTop (𝓝 (H x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h0 : Tendsto (fun k : ℕ ↦ (q⁻¹) ^ k * max B 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hq)).mul_const (max B 0)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
    have hbk : |(q ^ k)⁻¹ * h (f^[k] x) - H x| ≤ (q⁻¹) ^ k * max B 0 := by
      rw [show (q ^ k)⁻¹ * h (f^[k] x) - H x = (q ^ k)⁻¹ * (h (f^[k] x) - H (f^[k] x)) by
        rw [hH_iter k]; field_simp [hq_pos.ne'], abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (q ^ k)⁻¹), inv_pow, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left ((hH_diff (f^[k] x)).trans (le_max_left B 0)) (by positivity)
    have hNk := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNk
    exact hbk.trans_lt hNk
  rw [canonicalHeight_def]; exact htend.limUnder_eq.symm
end CanonicalDynamicalHeight

section AdelicHeightBridge
variable {Ω : Type v} {w : PosPlaceWeights Ω} {Y : Ω → Type u}
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
  {g₀ : ∀ v : Ω, PosContinuousWeight (Y v)} {α : Type w}
/-- Adelic height attached to a reference height `h₀`, point specialization `pt`, and metric `g`. -/
noncomputable def adelicHeight (pt : α → ∀ v : Ω, Y v) (h₀ : α → ℝ)
    (g : AdelicMetricSpace w Y g₀) (x : α) : ℝ :=
  h₀ x + ∑' v : Ω, w.weight v * logRatio (g₀ v) (g.metric v) (pt x v)

/-- Definitional unfolding of `adelicHeight`. -/
theorem adelicHeight_def (pt : α → ∀ v : Ω, Y v) (h₀ : α → ℝ)
    (g : AdelicMetricSpace w Y g₀) (x : α) :
    adelicHeight pt h₀ g x =
      h₀ x + ∑' v : Ω, w.weight v * logRatio (g₀ v) (g.metric v) (pt x v) := by rfl

private lemma summable_adelicHeight_term (pt : α → ∀ v : Ω, Y v)
    (g : AdelicMetricSpace w Y g₀) (x : α) :
    Summable fun v : Ω ↦ w.weight v * logRatio (g₀ v) (g.metric v) (pt x v) :=
  Summable.of_norm_bounded g.summable_dist fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w.weight_nonneg v), localMetricDist_def]
    exact mul_le_mul_of_nonneg_left (abs_le_localSupNorm _ (pt x v)) (w.weight_nonneg v)

/-- **Uniform Metric Stability of Adelic Heights**: changing `g₁` to `g₂` shifts `adelicHeight` by
at most `dist g₁ g₂`, uniformly in `x`. -/
theorem abs_adelicHeight_sub_le (pt : α → ∀ v : Ω, Y v) (h₀ : α → ℝ)
    (g₁ g₂ : AdelicMetricSpace w Y g₀) (x : α) :
    |adelicHeight pt h₀ g₁ x - adelicHeight pt h₀ g₂ x| ≤ dist g₁ g₂ := by
  rw [adelicHeight_def, adelicHeight_def, add_sub_add_left_eq_sub,
    ← (summable_adelicHeight_term pt g₁ x).tsum_sub (summable_adelicHeight_term pt g₂ x)]
  have hsub : (fun v : Ω ↦ w.weight v * logRatio (g₀ v) (g₁.metric v) (pt x v) -
        w.weight v * logRatio (g₀ v) (g₂.metric v) (pt x v)) =
      fun v : Ω ↦ w.weight v * logRatio (g₂.metric v) (g₁.metric v) (pt x v) := by
    funext v
    have hc : logRatio (g₀ v) (g₁.metric v) - logRatio (g₀ v) (g₂.metric v) =
        logRatio (g₂.metric v) (g₁.metric v) := by
      rw [sub_eq_add_neg, ← logRatio_symm (g₂.metric v) (g₀ v), add_comm, logRatio_add]
    have hpt := DFunLike.congr_fun hc (pt x v)
    simp only [ContinuousMap.sub_apply] at hpt; rw [← mul_sub, hpt]
  rw [hsub]
  have hsum_dist :
      Summable fun v : Ω ↦ w.weight v * localMetricDist (g₁.metric v) (g₂.metric v) := by
    simpa only [AdelicMetricSpace.relPotential_toFun, ← localMetricDist_def] using
      (g₁.relPotential g₂).summable_weight_mul_norm
  have hnorm_le : ∀ v : Ω, ‖w.weight v * logRatio (g₂.metric v) (g₁.metric v) (pt x v)‖ ≤
      w.weight v * localMetricDist (g₁.metric v) (g₂.metric v) := fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w.weight_nonneg v), localMetricDist_symm,
      localMetricDist_def]
    exact mul_le_mul_of_nonneg_left (abs_le_localSupNorm _ (pt x v)) (w.weight_nonneg v)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsum_dist
  calc |∑' v : Ω, w.weight v * logRatio (g₂.metric v) (g₁.metric v) (pt x v)|
      = ‖∑' v : Ω, w.weight v * logRatio (g₂.metric v) (g₁.metric v) (pt x v)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' v : Ω, ‖w.weight v * logRatio (g₂.metric v) (g₁.metric v) (pt x v)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' v : Ω, w.weight v * localMetricDist (g₁.metric v) (g₂.metric v) :=
        Summable.tsum_le_tsum hnorm_le hsum_norm hsum_dist
    _ = dist g₁ g₂ := by rw [AdelicMetricSpace.dist_eq, adelicMetricDist_def]

/-- Convergence of adelic metrics in `AdelicMetricSpace` implies convergence of adelic heights. -/
theorem tendsto_adelicHeight_of_tendsto (pt : α → ∀ v : Ω, Y v) (h₀ : α → ℝ)
    {gs : ℕ → AdelicMetricSpace w Y g₀} {g : AdelicMetricSpace w Y g₀}
    (htend : Tendsto gs atTop (𝓝 g)) (x : α) :
    Tendsto (fun k ↦ adelicHeight pt h₀ (gs k) x) atTop (𝓝 (adelicHeight pt h₀ g x)) := by
  rw [Metric.tendsto_atTop] at htend ⊢; intro ε hε; obtain ⟨N, hN⟩ := htend ε hε
  exact ⟨N, fun k hk ↦ (abs_adelicHeight_sub_le pt h₀ (gs k) g x).trans_lt (hN k hk)⟩

/-- **Adelic-to-Dynamical Height Bridge**: under equivariant specialization `pt (f x) v =
f_v (pt x v)` and polarization `h₀ (f x) - q * h₀ x = ∑' v, w_v * ψ₀_v (pt x v)`, the adelic
height of `tateCanonicalMetric` coincides with `canonicalHeight f q (adelicHeight pt h₀ g)`. -/
theorem adelicHeight_tateCanonicalMetric_eq_canonicalHeight
    (pt : α → ∀ v : Ω, Y v) (h₀ : α → ℝ)
    (f : α → α) (f_loc : ∀ v : Ω, C(Y v, Y v)) {q : ℕ} (hq : 2 ≤ q)
    (ψ₀ : AdelicPotential w Y)
    (hpt : ∀ (x : α) (v : Ω), pt (f x) v = f_loc v (pt x v))
    (hpol : ∀ x : α, h₀ (f x) - (q : ℝ) * h₀ x = ∑' v : Ω, w.weight v * ψ₀.toFun v (pt x v))
    (g : AdelicMetricSpace w Y g₀) (x : α) :
    adelicHeight pt h₀ (tateCanonicalMetric (g₀ := g₀) f_loc hq ψ₀) x =
      canonicalHeight f (q : ℝ) (adelicHeight pt h₀ g) x := by
  let gcan := tateCanonicalMetric (g₀ := g₀) f_loc hq ψ₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hmap : ∀ y : α, adelicHeight pt h₀ gcan (f y) = (q : ℝ) * adelicHeight pt h₀ gcan y := by
    intro y
    have hsum_ψ : Summable fun v : Ω ↦ w.weight v * ψ₀.toFun v (pt y v) :=
      Summable.of_norm_bounded ψ₀.summable_weight_mul_norm fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w.weight_nonneg v)]
        exact mul_le_mul_of_nonneg_left (abs_le_localSupNorm _ (pt y v)) (w.weight_nonneg v)
    have hfix_rel := (congrArg AdelicMetricSpace.refMetric.relPotential
      (tateCanonicalMetric_fixed (g₀ := g₀) f_loc hq ψ₀).symm).trans
      (tateMetricOp_relPotential f_loc q ψ₀ gcan)
    have hterm : (fun v : Ω ↦ w.weight v * logRatio (g₀ v) (gcan.metric v) (pt y v)) =
        fun v : Ω ↦ (q : ℝ)⁻¹ * (w.weight v * logRatio (g₀ v) (gcan.metric v) (pt (f y) v) +
          w.weight v * ψ₀.toFun v (pt y v)) := by
      funext v
      have hv := DFunLike.congr_fun
        (congrArg (fun φ : AdelicPotential w Y ↦ φ.toFun v) hfix_rel) (pt y v)
      simp only [AdelicMetricSpace.relPotential_toFun, AdelicMetricSpace.refMetric_metric,
        tatePotentialOp_toFun, ContinuousMap.smul_apply, ContinuousMap.add_apply,
        ContinuousMap.comp_apply, smul_eq_mul, ← hpt y v] at hv
      rw [hv]; ring
    rw [adelicHeight_def, adelicHeight_def, hterm, tsum_mul_left,
      (summable_adelicHeight_term pt gcan (f y)).tsum_add hsum_ψ, ← hpol y]
    field_simp [hq_pos.ne']; ring
  exact canonicalHeight_unique hq_gt hmap (fun y ↦ abs_adelicHeight_sub_le pt h₀ gcan g y) x
end AdelicHeightBridge

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses
/-- **Positive Witness**: on `ℤ` with `f n = n^2`, `q = 2`, and `h n = log (max 1 |n|)`, the
canonical height equals `h`, Northcott finiteness holds, and
`canonicalHeight f 2 h n = 0 ↔ IsPreperiodic f n ↔ n = -1 ∨ n = 0 ∨ n = 1`. -/
theorem int_sq_canonicalHeight_eq_zero_iff :
    let f : ℤ → ℤ := fun n ↦ n ^ 2
    let h : ℤ → ℝ := fun n ↦ Real.log (max 1 |(n : ℝ)|)
    (∀ n : ℤ, canonicalHeight f 2 h n = h n) ∧
      (∀ B : ℝ, {n : ℤ | h n ≤ B}.Finite) ∧
      (∀ n : ℤ, (canonicalHeight f 2 h n = 0 ↔ IsPreperiodic f n) ∧
        (IsPreperiodic f n ↔ n = -1 ∨ n = 0 ∨ n = 1)) := by
  intro f h
  have hmul : ∀ n : ℤ, h (f n) = 2 * h n := fun n ↦ by
    dsimp [f, h]
    have hmax : max (1 : ℝ) |((n ^ 2 : ℤ) : ℝ)| = (max (1 : ℝ) |(n : ℝ)|) ^ 2 := by
      push_cast; rw [abs_pow]
      rcases le_total |(n : ℝ)| 1 with hle | hge
      · rw [max_eq_left (by nlinarith [abs_nonneg (n : ℝ)]), max_eq_left hle, one_pow]
      · rw [max_eq_right (by nlinarith), max_eq_right hge]
    rw [hmax, Real.log_pow]; norm_num
  have hbound : ∀ n : ℤ, |h (f n) - 2 * h n| ≤ 0 := fun n ↦ by rw [hmul n, sub_self, abs_zero]
  have hcan : ∀ n : ℤ, canonicalHeight f 2 h n = h n := fun n ↦
    (canonicalHeight_unique (by norm_num : (1 : ℝ) < 2) hmul
      (fun _ ↦ by rw [sub_self, abs_zero]) n).symm
  have hnorth : ∀ B : ℝ, {n : ℤ | h n ≤ B}.Finite := fun B ↦ by
    refine (Set.finite_Icc (-⌈Real.exp B⌉) ⌈Real.exp B⌉).subset fun n hn ↦ ?_
    have hpos : (0 : ℝ) < max 1 |(n : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hpair := abs_le.mp (((le_max_right 1 _).trans
      ((Real.log_le_iff_le_exp hpos).mp hn)).trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
  refine ⟨hcan, hnorth, fun n ↦ ?_⟩
  have hiff1 := (isPreperiodic_iff_canonicalHeight_eq_zero
    (by norm_num : (1 : ℝ) < 2) hbound hnorth n).symm
  refine ⟨hiff1, ?_⟩; rw [← hiff1, hcan n]; dsimp [h]
  have hpos : (0 : ℝ) < max 1 |(n : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Real.log_eq_zero]
  simp only [hpos.ne', (by linarith : max (1 : ℝ) |(n : ℝ)| ≠ -1), false_or, or_false,
    max_eq_left_iff]
  constructor
  · intro hle; have hpair := abs_le.mp hle
    have h1 : (-1 : ℤ) ≤ n := by exact_mod_cast hpair.1
    have h2 : n ≤ 1 := by exact_mod_cast hpair.2
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- **Negative Sharpness Witness**: without Northcott finiteness, `f n = n + 1` on `ℤ` with
`h ≡ 0` and `q = 2` satisfies `0 ≤ h`, `|h (f n) - 2 * h n| ≤ 0`, and `canonicalHeight f 2 h 0 = 0`,
yet `0` is not preperiodic. -/
theorem exists_zero_canonicalHeight_not_isPreperiodic_without_northcott :
    ∃ (f : ℤ → ℤ) (h : ℤ → ℝ),
      (∀ x : ℤ, 0 ≤ h x) ∧
      (∀ x : ℤ, |h (f x) - 2 * h x| ≤ 0) ∧
      canonicalHeight f 2 h 0 = 0 ∧
      ¬ IsPreperiodic f 0 := by
  let f : ℤ → ℤ := fun n ↦ n + 1; let h : ℤ → ℝ := fun _ ↦ 0
  refine ⟨f, h, fun _ ↦ le_rfl, fun _ ↦ by simp [h],
    (canonicalHeight_unique (f := f) (h := h) (H := h) (B := 0) (by norm_num : (1 : ℝ) < 2)
      (fun _ ↦ by simp [h]) (fun _ ↦ by simp [h]) 0).symm, ?_⟩
  rintro ⟨m, n, hmn, heq⟩
  have hiter : ∀ k : ℕ, f^[k] 0 = (k : ℤ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [f]
  rw [hiter m, hiter n] at heq; exact hmn.ne (Int.ofNat.inj heq)
end NonVacuityWitnesses

end PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone
