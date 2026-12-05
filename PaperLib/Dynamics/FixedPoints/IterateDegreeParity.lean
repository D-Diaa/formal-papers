module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Iterate Degree Parity and the Krasnoselskii–Zabreiko Index

This module develops modulo-`2` iterate Brouwer degree parity and the Krasnoselskii–Zabreiko nonzero
fixed-point index theorem for locally asymptotically stable equilibria under standard Lean axioms.

## Main declarations

- `Dynamics.isDiscreteLyapunovStable_zero_iff_norm`,
  `Dynamics.isDiscreteLyapunovStable_zero_iff_punctured_norm`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_zero_iff_norm`,
  `Dynamics.uniform_tendsto_iterate_closedBall_of_isDiscreteLocallyAsymptoticallyStable`.
- `Dynamics.exists_polynomialMap_norm_sub_lt`, `Dynamics.brouwerDegree_id_sub_iterate_two_modEq`,
  `Dynamics.brouwerDegree_id_sub_ne_zero_of_isDiscreteLocallyAsymptoticallyStable`.
- `Dynamics.isDiscreteLocallyAsymptoticallyStable_halfSmul`,
  `Dynamics.brouwerDegree_id_sub_halfSmul_ball`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_twoSmul`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology

namespace Dynamics

/-! ### Origin stability and uniform iterate convergence -/

section OriginStability
private lemma iterate_zero_eq_zero {E : Type*} [Zero E] {g : E → E} (h0 : g 0 = 0) (k : ℕ) :
    g^[k] 0 = 0 := Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, h0]) k

/-- Norm-ball characterization of `Dynamics.IsDiscreteLyapunovStable g 0` on a normed additive
commutative group. -/
theorem isDiscreteLyapunovStable_zero_iff_norm {E : Type*} [NormedAddCommGroup E] (g : E → E) :
    IsDiscreteLyapunovStable g 0 ↔
      g 0 = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x‖ < δ → ∀ k : ℕ, ‖g^[k] x‖ < ε := by
  rw [isDiscreteLyapunovStable_iff]
  refine ⟨fun h ↦ ⟨?_, fun ε hε ↦ ?_⟩, fun ⟨_, hnorm⟩ U hU ↦ ?_⟩
  · rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg (g 0))
    obtain ⟨V, hV, hUV⟩ := h (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    have h1 := hUV 0 (mem_of_mem_nhds hV) 1
    rw [Function.iterate_one, Metric.mem_ball, dist_zero_right] at h1; linarith
  · obtain ⟨V, hV, hUV⟩ := h (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV; refine ⟨δ, hδ, fun x hx k ↦ ?_⟩
    have hk := hUV x (hball (by simpa [Metric.mem_ball, dist_zero_right] using hx)) k
    rwa [Metric.mem_ball, dist_zero_right] at hk
  · obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.1 hU; obtain ⟨δ, hδ, hδspec⟩ := hnorm ε hε
    refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, fun x hx k ↦ hballU ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢; exact hδspec x hx k

/-- Punctured-ball characterization of `Dynamics.IsDiscreteLyapunovStable g 0`. -/
theorem isDiscreteLyapunovStable_zero_iff_punctured_norm {E : Type*} [NormedAddCommGroup E]
    (g : E → E) : IsDiscreteLyapunovStable g 0 ↔
      g 0 = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : E, 0 < ‖x‖ → ‖x‖ < δ → ∀ k : ℕ, ‖g^[k] x‖ < ε := by
  rw [isDiscreteLyapunovStable_zero_iff_norm]
  refine and_congr_right fun h0 ↦ ⟨fun h ε hε ↦ let ⟨δ, hδ, hx⟩ := h ε hε; ⟨δ, hδ, fun x _ ↦ hx x⟩,
    fun h ε hε ↦ let ⟨δ, hδ, hx⟩ := h ε hε; ⟨δ, hδ, fun x hlt k ↦ ?_⟩⟩
  rcases eq_or_ne x 0 with rfl | hne
  · simpa [iterate_zero_eq_zero h0 k] using hε
  · exact hx x (norm_pos_iff.2 hne) hlt k

/-- Norm-ball characterization of `Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0` on a
normed additive commutative group. -/
theorem isDiscreteLocallyAsymptoticallyStable_zero_iff_norm {E : Type*} [NormedAddCommGroup E]
    (g : E → E) : IsDiscreteLocallyAsymptoticallyStable g 0 ↔
      IsDiscreteLyapunovStable g 0 ∧
        ∃ r₀ > 0, ∀ x : E, ‖x‖ < r₀ → Tendsto (fun k ↦ g^[k] x) atTop (nhds 0) := by
  rw [isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨W, hW, hattr⟩; obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hW
    exact ⟨r₀, hr₀, fun x hx ↦
      hattr x (hball (by simpa [Metric.mem_ball, dist_zero_right] using hx))⟩
  · rintro ⟨r₀, hr₀, hattr⟩; refine ⟨Metric.ball 0 r₀, Metric.ball_mem_nhds 0 hr₀, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx; exact hattr x hx

/-- If `g` is continuous on an open neighborhood `D` of `0` in `EuclideanSpace ℝ (Fin n)` and
`0` is locally asymptotically stable under `g`, then there exists `δ > 0` such that
`Metric.closedBall 0 δ ⊆ D`, every iterate `g^[k]` is continuous on `Metric.closedBall 0 δ`, and
`g^[k] x → 0` uniformly for `x ∈ Metric.closedBall 0 δ`. -/
theorem uniform_tendsto_iterate_closedBall_of_isDiscreteLocallyAsymptoticallyStable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g D)
    (hstab : IsDiscreteLocallyAsymptoticallyStable g 0) :
    ∃ δ > 0, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D ∧
      (∀ k : ℕ, ContinuousOn (g^[k]) (Metric.closedBall 0 δ)) ∧
      ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Metric.closedBall 0 δ, ‖g^[k] x‖ < η := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hlyap_st, ⟨r₀, hr₀, hattr⟩⟩ :=
    (isDiscreteLocallyAsymptoticallyStable_zero_iff_norm g).1 hstab
  obtain ⟨_, hlyap⟩ := (isDiscreteLyapunovStable_zero_iff_norm g).1 hlyap_st
  obtain ⟨rD, hrD, hballD⟩ := Metric.mem_nhds_iff.1 (hD.mem_nhds h0)
  let r₁ : ℝ := min (rD / 2) (r₀ / 2); have hr₁ : 0 < r₁ := lt_min (half_pos hrD) (half_pos hr₀)
  have hcb_D : Metric.closedBall (0 : E) r₁ ⊆ D := fun y hy ↦ hballD (Metric.mem_ball.2 (by
    rw [dist_zero_right]
    linarith [mem_closedBall_zero_iff.1 hy, min_le_left (rD / 2) (r₀ / 2), half_lt_self hrD]))
  obtain ⟨δ', hδ', hδ'spec⟩ := hlyap r₁ hr₁
  let δ : ℝ := δ' / 2; have hδ : 0 < δ := half_pos hδ'
  have h_inv : ∀ x ∈ Metric.closedBall (0 : E) δ, ∀ k : ℕ, ‖g^[k] x‖ < r₁ := fun x hx k ↦ by
    have hx' : ‖x‖ ≤ δ := by simpa [E, dist_zero_right] using Metric.mem_closedBall.1 hx
    dsimp only [δ] at hx'; exact hδ'spec x (by linarith [half_lt_self hδ']) k
  have hsubD : Metric.closedBall (0 : E) δ ⊆ D := fun x hx ↦
    hcb_D (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact (h_inv x hx 0).le))
  have hcont : ∀ k : ℕ, ContinuousOn (g^[k]) (Metric.closedBall 0 δ) := fun k ↦
    Nat.rec continuousOn_id (fun k ih ↦ (Function.iterate_succ' g k).symm ▸ hg.comp ih fun x hx ↦
      hcb_D (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact (h_inv x hx k).le))) k
  refine ⟨δ, hδ, hsubD, hcont, fun η hη ↦ ?_⟩
  obtain ⟨δη, hδη, hδηspec⟩ := hlyap η hη
  have hx_conv : ∀ x : E, ∃ Kx : ℕ, x ∈ Metric.closedBall (0 : E) δ → ‖g^[Kx] x‖ < δη / 2 := by
    intro x; by_cases hx : x ∈ Metric.closedBall (0 : E) δ
    · have hxr₀ : ‖x‖ < r₀ := by
        have h1 : ‖x‖ < r₁ := h_inv x hx 0
        linarith [min_le_right (rD / 2) (r₀ / 2), half_lt_self hr₀]
      obtain ⟨Kx, hKx⟩ := Metric.tendsto_atTop.1 (hattr x hxr₀) (δη / 2) (half_pos hδη)
      exact ⟨Kx, fun _ ↦ by simpa [dist_zero_right] using hKx Kx le_rfl⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose Kx hKx using hx_conv
  have hx_ball : ∀ x : E, ∃ rx : ℝ, 0 < rx ∧ (x ∈ Metric.closedBall (0 : E) δ →
      ∀ y ∈ Metric.closedBall (0 : E) δ, y ∈ Metric.ball x rx → ‖g^[Kx x] y‖ < δη) := by
    intro x; by_cases hx : x ∈ Metric.closedBall (0 : E) δ
    · obtain ⟨rx, hrx, hry⟩ :=
        Metric.continuousOn_iff.1 (hcont (Kx x)) x hx (δη / 2) (half_pos hδη)
      refine ⟨rx, hrx, fun _ y hy hyb ↦ ?_⟩
      have h1 : ‖g^[Kx x] y - g^[Kx x] x‖ < δη / 2 := by
        simpa [dist_eq_norm] using hry y hy (by simpa [Metric.mem_ball] using hyb)
      have htri := norm_add_le (g^[Kx x] y - g^[Kx x] x) (g^[Kx x] x)
      rw [sub_add_cancel] at htri; linarith [hKx x hx]
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose rx hrx hry using hx_ball
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ :=
    (isCompact_closedBall (0 : E) δ).elim_finite_subcover_image
      (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self (hrx x)))
  refine ⟨hs_fin.toFinset.sup Kx, fun k hk y hy ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs_cov hy)
  rw [← Nat.sub_add_cancel ((Finset.le_sup (hs_fin.mem_toFinset.2 hxs)).trans hk),
    Function.iterate_add_apply]
  exact hδηspec _ (hry x (hs_sub hxs) y hy hyx) (k - Kx x)
end OriginStability

/-! ### Polynomial approximation on compact subsets -/
section PolynomialApproximation
private abbrev coordProj {n : ℕ} (i : Fin n) : C(EuclideanSpace ℝ (Fin n), ℝ) :=
  ⟨fun x ↦ x i, (EuclideanSpace.proj i).continuous⟩

private def polySubalgebra (n : ℕ) : Subalgebra ℝ C(EuclideanSpace ℝ (Fin n), ℝ) :=
  Algebra.adjoin ℝ (Set.range (coordProj (n := n)))

private lemma contDiff_of_mem_polySubalgebra {n : ℕ} {f : C(EuclideanSpace ℝ (Fin n), ℝ)}
    (hf : f ∈ polySubalgebra n) : ContDiff ℝ ⊤ (f : EuclideanSpace ℝ (Fin n) → ℝ) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  | algebraMap r => exact contDiff_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-- Every continuous map on a compact subset `K` of `EuclideanSpace ℝ (Fin n)` can be uniformly
approximated on `K` within any `ε > 0` by a smooth map `p : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)`. -/
theorem exists_polynomialMap_norm_sub_lt {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContinuousOn h K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ⊤ p ∧ ∀ x ∈ K, ‖p x - h x‖ < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  let restrictK : C(E, ℝ) →ₐ[ℝ] C(K, ℝ) :=
    (ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩).toAlgHom
  let AK : Subalgebra ℝ C(K, ℝ) := Subalgebra.map restrictK (polySubalgebra n)
  have hsep : AK.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (x : E) i ≠ (y : E) i := by
      by_contra! h_eq; exact Subtype.coe_ne_coe.2 hxy (PiLp.ext h_eq)
    exact ⟨restrictK (coordProj i), Set.mem_image_of_mem _
      ((Subalgebra.mem_map (f := restrictK) (S := polySubalgebra n)).2
        ⟨coordProj i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩), hi⟩
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let δ : ℝ := ε / ((n : ℝ) + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  have hcoord : ∀ i : Fin n, ∃ q : polySubalgebra n,
      ∀ x : K, |(q.1 : E → ℝ) x.1 - h x.1 i| < δ := fun i ↦ by
    have hc : Continuous (fun x : K ↦ h x.1 i) := (EuclideanSpace.proj i).continuous.comp
      (hh.comp_continuous continuous_subtype_val fun x ↦ x.2)
    obtain ⟨g_sub, hlt⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      AK hsep (fun x : K ↦ h x.1 i) hc δ hδ
    obtain ⟨q, hq, hgq⟩ := (Subalgebra.mem_map (f := restrictK) (S := polySubalgebra n)).1 g_sub.2
    rw [← hgq] at hlt; exact ⟨⟨q, hq⟩, fun x ↦ by simpa [restrictK, Real.norm_eq_abs] using hlt x⟩
  choose q hq using hcoord
  refine ⟨fun x ↦ ∑ i : Fin n, (q i).1 x • EuclideanSpace.single i (1 : ℝ), ?_, fun x hx ↦ ?_⟩
  · have hsum_cd : ContDiff ℝ ⊤ (∑ i : Fin n, fun x : E ↦
        (q i).1 x • EuclideanSpace.single i (1 : ℝ)) :=
      Finset.sum_induction _ (fun f ↦ ContDiff ℝ ⊤ f) (fun _ _ hf hg ↦ hf.add hg)
        (contDiff_const (c := (0 : E))) (fun i _ ↦ (contDiff_of_mem_polySubalgebra (q i).2).smul
          (contDiff_const (c := EuclideanSpace.single i (1 : ℝ))))
    convert hsum_cd using 1; funext x; simp
  · have hx_decomp : h x = ∑ i : Fin n, h x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsub : (∑ i : Fin n, (q i).1 x • EuclideanSpace.single i (1 : ℝ)) - h x =
        ∑ i : Fin n, ((q i).1 x - h x i) • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [hx_decomp]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    rw [hsub]
    calc ‖∑ i : Fin n, ((q i).1 x - h x i) • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin n, ‖((q i).1 x - h x i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |(q i).1 x - h x i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
            norm_one, mul_one]
      _ ≤ ∑ _ : Fin n, δ := Finset.sum_le_sum fun i _ ↦ (hq i ⟨x, hx⟩).le
      _ = (n : ℝ) * (ε / ((n : ℝ) + 1)) := by simp [δ]
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
end PolynomialApproximation

/-! ### Determinant, involution parity, and Sard regular-value helpers -/
section ParityAndSardHelpers
private lemma even_card_of_involution {α : Type*} (S : Finset α) (σ : α → α)
    (hmem : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x) (hne : ∀ x ∈ S, σ x ≠ x) :
    Even S.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let S' := (S.erase x).erase (σ x)
      have hx_mem : σ x ∈ S.erase x := Finset.mem_erase.2 ⟨hne x hx, hmem x hx⟩
      have hsub : S' ⊂ S := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx)
      have heven : Even S'.card := ih S' hsub
        (fun y hy ↦ let hyS := Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)
          Finset.mem_erase.2 ⟨fun h ↦ Finset.ne_of_mem_erase (Finset.erase_subset _ _ hy)
            (by rw [← hinv y hyS, h, hinv x hx]), Finset.mem_erase.2
              ⟨fun h ↦ Finset.ne_of_mem_erase hy (by rw [← hinv y hyS, h]), hmem y hyS⟩⟩)
        (fun y hy ↦ hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)))
        (fun y hy ↦ hne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)))
      rw [← Finset.card_erase_add_one hx, ← Finset.card_erase_add_one hx_mem]
      exact heven.add ⟨1, rfl⟩

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sign_det_int_modEq_one {r : ℝ} (hr : r ≠ 0) : ((SignType.sign r : ℤ) ≡ 1 [ZMOD 2]) :=
  (lt_trichotomy r 0).elim (fun h ↦ by rw [sign_neg h]; decide)
    (fun h ↦ h.elim (fun h0 ↦ absurd h0 hr) (fun h ↦ by rw [sign_pos h]; rfl))

private lemma isCompact_frontier_of_isBounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {U : Set E} (hU : Bornology.IsBounded U) : IsCompact (frontier U) :=
  hU.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

private lemma brouwerDegree_modEq_two_of_regular_zeros {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {f' : E → E →L[ℝ] E} {U : Set E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f (closure U)) (hf_fr : (0 : E) ∉ f '' frontier U)
    (hf_deriv : ∀ x ∈ U, f x = 0 → HasFDerivAt f (f' x) x)
    (hf_det : ∀ x ∈ U, f x = 0 → (f' x).det ≠ 0) :
    TauCeti.brouwerDegree f U 0 ≡ ((TauCeti.finite_zeros_of_hasFDerivAt
      hU_open hU_bdd hf_cont hf_fr hf_deriv hf_det).toFinset.card : ℤ) [ZMOD 2] := by
  let hfin := TauCeti.finite_zeros_of_hasFDerivAt hU_open hU_bdd hf_cont hf_fr hf_deriv hf_det
  rw [TauCeti.brouwerDegree_eq_sum_sign_det hU_open hU_bdd hf_cont hf_fr hf_deriv hf_det]
  simpa using int_modEq_sum hfin.toFinset _ _ 2 fun x hx ↦
    sign_det_int_modEq_one (hf_det x (hfin.mem_toFinset.1 hx).1 (hfin.mem_toFinset.1 hx).2)

private lemma continuous_clm_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (fun A : E →L[ℝ] E ↦ A.det) := by
  let b := Module.finBasis ℝ E
  have hprod : ∀ σ : Equiv.Perm (Fin (finrank ℝ E)),
      Continuous (∏ i : Fin (finrank ℝ E), fun A : E →L[ℝ] E ↦ (b.coord (σ i)) (A (b i))) :=
    fun σ ↦ Finset.prod_induction _ Continuous (fun _ _ hf hg ↦ hf.mul hg) continuous_const
      fun i _ ↦ (b.coord (σ i)).continuous_of_finiteDimensional.comp
        (ContinuousLinearMap.apply ℝ E (b i)).continuous
  have hcont_sum : Continuous (∑ σ : Equiv.Perm (Fin (finrank ℝ E)),
      (fun _ : E →L[ℝ] E ↦ (Equiv.Perm.sign σ : ℝ)) *
        ∏ i : Fin (finrank ℝ E), fun A : E →L[ℝ] E ↦ (b.coord (σ i)) (A (b i))) :=
    Finset.sum_induction _ Continuous (fun _ _ hf hg ↦ hf.add hg) continuous_const
      fun σ _ ↦ continuous_const.mul (hprod σ)
  convert hcont_sum using 1; ext A
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ congrArg _
    (Finset.prod_congr rfl fun i _ ↦ by simp [LinearMap.toMatrix_apply])

private lemma det_prod_lowerTriangular {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₁) (B : E₁ →L[ℝ] E₂) (C : E₂ →L[ℝ] E₂) :
    (ContinuousLinearMap.prod (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂))
      (C.comp (ContinuousLinearMap.snd ℝ E₁ E₂) -
        B.comp (ContinuousLinearMap.fst ℝ E₁ E₂))).det = A.det * C.det := by
  let b₁ := Module.finBasis ℝ E₁; let b₂ := Module.finBasis ℝ E₂; let b := b₁.prod b₂
  let M : E₁ × E₂ →L[ℝ] E₁ × E₂ :=
    ContinuousLinearMap.prod (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂))
      (C.comp (ContinuousLinearMap.snd ℝ E₁ E₂) - B.comp (ContinuousLinearMap.fst ℝ E₁ E₂))
  change M.det = A.det * C.det
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₂,
    show LinearMap.toMatrix b b M.toLinearMap = Matrix.fromBlocks
      (LinearMap.toMatrix b₁ b₁ A.toLinearMap) 0 (LinearMap.toMatrix b₁ b₂ (-B.toLinearMap))
      (LinearMap.toMatrix b₂ b₂ C.toLinearMap) by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [b, M, LinearMap.toMatrix_apply, Matrix.fromBlocks],
    Matrix.det_fromBlocks_zero₁₂]

private lemma exists_pos_forall_mem_compact_le_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContinuousOn f K) (hne : ∀ x ∈ K, f x ≠ 0) :
    ∃ m > 0, ∀ x ∈ K, m ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hf.norm
    exact ⟨‖f x₀‖, norm_pos_iff.2 (hne x₀ hx₀), fun x hx ↦ hmin hx⟩

private lemma exists_mem_open_notMem_image_det_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {W : Set F} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    {ι : Type*} [Finite ι] {g : ι → F → F} {s : ι → Set F}
    (hg : ∀ i, ∀ x ∈ s i, DifferentiableAt ℝ (g i) x)
    (hs : ∀ i, ∀ x ∈ s i, (fderiv ℝ (g i) x).det = 0) : ∃ y ∈ W, ∀ i, y ∉ g i '' s i := by
  let instM : MeasurableSpace F := borel F; let instB : BorelSpace F := ⟨rfl⟩
  have : Countable ι := Finite.to_countable; let μ : Measure F := (Module.finBasis ℝ F).addHaar
  have hnull : μ (⋃ i, g i '' s i) = 0 := measure_iUnion_null fun i ↦
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx ↦ (hg i x hx).hasFDerivAt.hasFDerivWithinAt) (hs i)
  by_contra! hsub
  have hle := (hW_open.measure_pos μ hW_ne).trans_le
    (measure_mono fun y hy ↦ mem_iUnion.2 (hsub y hy))
  rw [hnull] at hle; exact lt_irrefl 0 hle
end ParityAndSardHelpers

/-! ### Iterate degree parity modulo 2 -/
section IterateDegreeParity
private def symSwapCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) ≃L[ℝ] (E × E) where
  toFun p := ((1 / 2 : ℝ) • (p.1 + p.2), (1 / 2 : ℝ) • (p.1 - p.2))
  invFun q := (q.1 + q.2, q.1 - q.2)
  left_inv p := by ext <;> simp <;> module
  right_inv q := by ext <;> simp <;> module
  map_add' p q := by ext <;> simp <;> module
  map_smul' r p := by ext <;> simp <;> module
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] private lemma symSwapCLE_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : symSwapCLE E (x, y) = ((1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x - y)) := rfl

@[simp] private lemma symSwapCLE_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : (symSwapCLE E).symm (u, v) = (u + v, u - v) := rfl

private def coordSplitCLE (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin n) : (E × E × ({j : Fin n // j ≠ k} → E)) ≃L[ℝ] (E × (Fin n → E)) where
  toFun z := (z.1, fun j ↦ if hj : j = k then z.2.1 else z.2.2 ⟨j, hj⟩)
  invFun p := (p.1, p.2 k, fun j ↦ p.2 j.1)
  left_inv z := by
    rcases z with ⟨a, w, b'⟩; exact Prod.ext rfl (Prod.ext (by simp) (funext fun j ↦ by simp [j.2]))
  right_inv p := by
    rcases p with ⟨a, b⟩; refine Prod.ext rfl (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  map_add' z₁ z₂ := Prod.ext rfl (funext fun j ↦ by dsimp; split_ifs <;> rfl)
  map_smul' r z := Prod.ext rfl (funext fun j ↦ by dsimp; split_ifs <;> rfl)
  continuous_toFun := by
    refine continuous_fst.prodMk (continuous_pi fun j ↦ ?_); split_ifs
    · exact continuous_fst.comp continuous_snd
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_apply k).comp continuous_snd |>.prodMk
    (continuous_pi fun j ↦ (continuous_apply j.1).comp continuous_snd))

@[simp] private lemma coordSplitCLE_symm_apply (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : Fin n) (a : E) (b : Fin n → E) :
    (coordSplitCLE n E k).symm (a, b) = (a, b k, fun j ↦ b j.1) := rfl

private def coordInsert (n : ℕ) (E : Type*) (k : Fin n) (b' : {j : Fin n // j ≠ k} → E)
    (w : E) : Fin n → E := fun j ↦ if hj : j = k then w else b' ⟨j, hj⟩

@[simp] private lemma coordInsert_self (n : ℕ) (E : Type*) (k : Fin n)
    (b' : {j : Fin n // j ≠ k} → E) (w : E) : coordInsert n E k b' w k = w := by simp [coordInsert]

@[simp] private lemma coordInsert_ne (n : ℕ) (E : Type*) (k : Fin n)
    (b' : {j : Fin n // j ≠ k} → E) (w : E) {j : Fin n} (hj : j ≠ k) :
    coordInsert n E k b' w j = b' ⟨j, hj⟩ := by simp [coordInsert, hj]

private def symFplus {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u - (1 / 2 : ℝ) • (h (u + v) + h (u - v))

private def symFminus {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v + (1 / 2 : ℝ) • (h (u + v) - h (u - v))

private lemma half_smul_add_self {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    (1 / 2 : ℝ) • (x + x) = x := by rw [← two_smul ℝ x, smul_smul]; norm_num

@[simp] private lemma symFplus_zero {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    symFplus h u 0 = u - h u := by unfold symFplus; rw [add_zero, sub_zero, half_smul_add_self]

@[simp] private lemma symFminus_zero {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    symFminus h u 0 = 0 := by simp [symFminus]

private def equivPertQ {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c a : EuclideanSpace ℝ (Fin n)) (b : Fin n → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (symFplus h q.1 q.2 + c + ‖q.2‖ ^ 2 • a, symFminus h q.1 q.2 + ∑ j : Fin n, q.2 j • b j)

private def sardChartPhi {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (k : Fin n) (z : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × ({j : Fin n // j ≠ k} → EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × (Fin n → EuclideanSpace ℝ (Fin n)) :=
  (-(‖z.2.1‖ ^ 2)⁻¹ • (symFplus h z.1 z.2.1 + c),
    coordInsert n (EuclideanSpace ℝ (Fin n)) k z.2.2 (-(z.2.1 k)⁻¹ • (symFminus h z.1 z.2.1 +
      ∑ j : {j : Fin n // j ≠ k}, z.2.1 j.1 • z.2.2 j)))

private lemma contDiff_symFplus {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ ⊤ h) : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ symFplus h q.1 q.2) := by unfold symFplus; fun_prop

private lemma contDiff_symFminus {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ ⊤ h) : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ symFminus h q.1 q.2) := by unfold symFminus; fun_prop

private lemma contDiff_equivPertQ {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    (c a : EuclideanSpace ℝ (Fin n)) (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (equivPertQ h c a b) := by
  unfold equivPertQ
  have h1 := ((contDiff_symFplus hh).add (contDiff_const (c := c))).add
    ((contDiff_norm_sq ℝ).comp contDiff_snd |>.smul (contDiff_const (c := a)))
  have hsum : ContDiff ℝ ⊤ (∑ j : Fin n,
      fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ q.2 j • b j) :=
    Finset.sum_induction _ (fun f ↦ ContDiff ℝ ⊤ f) (fun _ _ hf hg ↦ hf.add hg)
      (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin n))))
      (fun j _ ↦ ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd).smul (contDiff_const (c := b j)))
  have h2 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin n, q.2 j • b j) := by convert hsum using 1; funext q; simp
  exact h1.prodMk ((contDiff_symFminus hh).add h2)

private lemma differentiableAt_sardChartPhi {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    (c : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      ({j : Fin n // j ≠ k} → EuclideanSpace ℝ (Fin n))}
    (hz : z.2.1 k ≠ 0) : DifferentiableAt ℝ (sardChartPhi h c k) z := by
  let E := EuclideanSpace ℝ (Fin n); let F1 := E × E × ({j : Fin n // j ≠ k} → E)
  let fst2 := ContinuousLinearMap.fst ℝ E ({j : Fin n // j ≠ k} → E)
  let snd1 := ContinuousLinearMap.snd ℝ E (E × ({j : Fin n // j ≠ k} → E))
  let snd2 := ContinuousLinearMap.snd ℝ E ({j : Fin n // j ≠ k} → E)
  have hh_diff : Differentiable ℝ h := hh.differentiable (by simp)
  have hnorm_sq : ‖z.2.1‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 fun h0 ↦ hz (by simp [h0]))
  have hFplus : DifferentiableAt ℝ (fun z' : F1 ↦ symFplus h z'.1 z'.2.1 + c) z := by
    dsimp [F1]; unfold symFplus; fun_prop
  have h1 : DifferentiableAt ℝ
      (fun z' : F1 ↦ -(‖z'.2.1‖ ^ 2)⁻¹ • (symFplus h z'.1 z'.2.1 + c)) z :=
    (((fst2.comp snd1).differentiableAt.norm_sq ℝ).inv hnorm_sq).neg.smul hFplus
  have hvk_inv : DifferentiableAt ℝ (fun z' : F1 ↦ -(z'.2.1 k)⁻¹) z :=
    (((EuclideanSpace.proj k).comp (fst2.comp snd1)).differentiableAt).inv hz |>.neg
  have hFminus : DifferentiableAt ℝ (fun z' : F1 ↦ symFminus h z'.1 z'.2.1) z := by
    dsimp [F1]; unfold symFminus; fun_prop
  have hsum : DifferentiableAt ℝ (fun z' : F1 ↦ symFminus h z'.1 z'.2.1 +
      ∑ j : {j : Fin n // j ≠ k}, z'.2.1 j.1 • z'.2.2 j) z :=
    hFminus.add (DifferentiableAt.fun_sum fun j _ ↦
      ((EuclideanSpace.proj j.1).comp (fst2.comp snd1)).differentiableAt.smul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin n // j ≠ k} ↦ E) j).comp
          (snd2.comp snd1)).differentiableAt)
  have hins : (fun z' : F1 ↦ coordInsert n E k z'.2.2
      (-(z'.2.1 k)⁻¹ • (symFminus h z'.1 z'.2.1 +
        ∑ j : {j : Fin n // j ≠ k}, z'.2.1 j.1 • z'.2.2 j))) =
      fun z' : F1 ↦ (coordSplitCLE n E k
        (0, -(z'.2.1 k)⁻¹ • (symFminus h z'.1 z'.2.1 +
          ∑ j : {j : Fin n // j ≠ k}, z'.2.1 j.1 • z'.2.2 j), z'.2.2)).2 := by ext z' j; rfl
  refine h1.prodMk ?_; rw [hins]
  exact (ContinuousLinearMap.snd ℝ E (Fin n → E)).differentiableAt.comp z
    ((coordSplitCLE n E k).differentiableAt.comp z ((differentiableAt_const (c := (0 : E))).prodMk
      ((hvk_inv.smul hsum).prodMk (snd2.comp snd1).differentiableAt)))

private lemma equivPertQ_sardChartPhi_eq_zero {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      ({j : Fin n // j ≠ k} → EuclideanSpace ℝ (Fin n)))
    (hv : z.2.1 k ≠ 0) :
    equivPertQ h c (sardChartPhi h c k z).1 (sardChartPhi h c k z).2 (z.1, z.2.1) = 0 := by
  rcases z with ⟨u, v, b'⟩; change v k ≠ 0 at hv
  have hnorm_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 fun h0 ↦ hv (by simp [h0]))
  apply Prod.ext
  · simp only [equivPertQ, sardChartPhi, Prod.fst_zero]
    rw [neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hnorm_sq, one_smul, add_neg_cancel]
  · simp only [equivPertQ, sardChartPhi, Prod.snd_zero]
    have hsplit : (∑ j : Fin n, v j • coordInsert n (EuclideanSpace ℝ (Fin n)) k b'
        (-(v k)⁻¹ • (symFminus h u v + ∑ j : {j // j ≠ k}, v j.1 • b' j)) j) =
        -(symFminus h u v + ∑ j : {j // j ≠ k}, v j.1 • b' j) +
          ∑ j : {j // j ≠ k}, v j.1 • b' j := by
      have h1 : v k • coordInsert n (EuclideanSpace ℝ (Fin n)) k b'
          (-(v k)⁻¹ • (symFminus h u v + ∑ j : {j // j ≠ k}, v j.1 • b' j)) k =
          -(symFminus h u v + ∑ j : {j // j ≠ k}, v j.1 • b' j) := by
        rw [coordInsert_self, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hv, one_smul]
      have h2 : (∑ j ∈ Finset.univ.erase k, v j • coordInsert n (EuclideanSpace ℝ (Fin n)) k b'
          (-(v k)⁻¹ • (symFminus h u v + ∑ j : {j // j ≠ k}, v j.1 • b' j)) j) =
          ∑ j : {j // j ≠ k}, v j.1 • b' j := by
        rw [Finset.sum_subtype (Finset.univ.erase k)
          (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [coordInsert, j.2, ↓reduceDIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), h1, h2]
    rw [hsplit]; abel

private lemma sardChart_critical_det_eq_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    (c : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    {p : EuclideanSpace ℝ (Fin n) × (Fin n → EuclideanSpace ℝ (Fin n))}
    (hp : ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p).2.1 k ≠ 0)
    (hdet : (fderiv ℝ (equivPertQ h c
        (sardChartPhi h c k ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p)).1
        (sardChartPhi h c k ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p)).2)
      (((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p).1,
        ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p).2.1)).det = 0) :
    (fderiv ℝ (fun q ↦ sardChartPhi h c k
      ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm q)) p).det = 0 := by
  let E := EuclideanSpace ℝ (Fin n); let F1 := E × E × ({j : Fin n // j ≠ k} → E)
  let ek := coordSplitCLE n E k
  let u : E := p.1; let v : E := p.2 k; let b' : {j : Fin n // j ≠ k} → E := fun j ↦ p.2 j.1
  have hvk : v k ≠ 0 := hp; have hh_diff : Differentiable ℝ h := hh.differentiable (by simp)
  let a := (sardChartPhi h c k (u, v, b')).1; let b := (sardChartPhi h c k (u, v, b')).2
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at hdet
  obtain ⟨⟨du, dv⟩, hdQ, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdet
  let dz : F1 := (du, dv, 0)
  have hdz_ne : dz ≠ 0 := fun h0 ↦ hd_ne
    (Prod.ext (congrArg (fun x : F1 ↦ x.1) h0) (congrArg (fun x : F1 ↦ x.2.1) h0))
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]; intro hbot
  have hker : (fderiv ℝ (fun q ↦ sardChartPhi h c k (ek.symm q)) p) (ek dz) = 0 := by
    have hderiv_g : HasFDerivAt (fun q ↦ sardChartPhi h c k (ek.symm q))
        ((fderiv ℝ (sardChartPhi h c k) (u, v, b')).comp ek.symm.toContinuousLinearMap) p :=
      HasFDerivAt.comp p (differentiableAt_sardChartPhi hh c k hp).hasFDerivAt ek.symm.hasFDerivAt
    rw [hderiv_g.fderiv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rcases h_dab : fderiv ℝ (sardChartPhi h c k) (u, v, b') dz with ⟨da, db⟩
    let γ : ℝ → F1 := fun t ↦ (u + t • du, v + t • dv, b')
    have hγ_deriv : HasDerivAt γ (du, dv, (0 : {j : Fin n // j ≠ k} → E)) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul
        (hasDerivAt_const (0 : ℝ) (du, dv, (0 : {j : Fin n // j ≠ k} → E)))).const_add (u, v, b')
    have hη : HasDerivAt (fun t ↦ sardChartPhi h c k (γ t)) (da, db) 0 := by
      have hγ0 : γ 0 = (u, v, b') := by simp [γ]
      have hvk0 : (γ 0).2.1 k ≠ 0 := by simpa [hγ0] using hvk
      have h1 := ((differentiableAt_sardChartPhi hh c k hvk0).hasFDerivAt).comp_hasDerivAt 0
        hγ_deriv
      rwa [hγ0, h_dab] at h1
    have hdb_ne : ∀ j : Fin n, j ≠ k → db j = 0 := by
      intro j hj
      have hj_deriv : HasDerivAt (fun t ↦ (sardChartPhi h c k (γ t)).2 j) (db j) 0 :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j).comp
          (ContinuousLinearMap.snd ℝ E (Fin n → E))).hasFDerivAt.comp_hasDerivAt 0 hη
      rw [show (fun t ↦ (sardChartPhi h c k (γ t)).2 j) = fun _ ↦ b' ⟨j, hj⟩ by
        ext t; simp [sardChartPhi, γ, hj]] at hj_deriv
      exact hj_deriv.unique (hasDerivAt_const 0 _)
    have hQ_curve : HasDerivAt (fun t : ℝ ↦ equivPertQ h c a b (u + t • du, v + t • dv)) 0 0 := by
      have huv_deriv : HasDerivAt (fun t : ℝ ↦ (u + t • du, v + t • dv)) (du, dv) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) (du, dv))).const_add
          (u, v)
      have hQ_base : HasFDerivAt (equivPertQ h c a b) (fderiv ℝ (equivPertQ h c a b) (u, v))
          (u + (0 : ℝ) • du, v + (0 : ℝ) • dv) :=
        (by simp : (u + (0 : ℝ) • du, v + (0 : ℝ) • dv) = (u, v)) ▸
          ((contDiff_equivPertQ hh c a b).differentiable (by simp) (u, v)).hasFDerivAt
      have hQ_c := hQ_base.comp_hasDerivAt 0 huv_deriv
      rw [show fderiv ℝ (equivPertQ h c a b) (u, v) (du, dv) = 0 from hdQ] at hQ_c; exact hQ_c
    have hev_mem : ∀ᶠ t : ℝ in nhds 0, (γ t).2.1 k ≠ 0 :=
      (by fun_prop : Continuous (fun t : ℝ ↦
        (EuclideanSpace.proj k : E →L[ℝ] ℝ) (v + t • dv))).continuousAt.eventually_ne
        (by simpa using hvk)
    have hda_eq : da = 0 := by
      let φ₁ : ℝ → E := fun t ↦ symFplus h (u + t • du) (v + t • dv) + c
      let ψ₁ : ℝ → ℝ := fun t ↦ ‖v + t • dv‖ ^ 2
      have hφ₁ : DifferentiableAt ℝ φ₁ 0 := by dsimp [φ₁]; unfold symFplus; fun_prop
      have hψ₁_eq : ψ₁ = fun t : ℝ ↦
          ‖v‖ ^ 2 + 2 * (t * inner ℝ v dv) + t ^ 2 * ‖dv‖ ^ 2 := by
        ext t; dsimp [ψ₁]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hψ₁ : DifferentiableAt ℝ ψ₁ 0 := by rw [hψ₁_eq]; fun_prop
      have hη₁ : HasDerivAt (fun t ↦ (sardChartPhi h c k (γ t)).1) da 0 :=
        (ContinuousLinearMap.fst ℝ E (Fin n → E)).hasFDerivAt.comp_hasDerivAt 0 hη
      have h_sum0 : deriv φ₁ 0 + deriv ψ₁ 0 • a = 0 := by
        simpa using (hφ₁.hasDerivAt.add (hψ₁.hasDerivAt.smul (hasDerivAt_const (0 : ℝ) a))).unique
          ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hQ_curve)
      have h_var_ev : (fun t ↦ φ₁ t + ψ₁ t • (sardChartPhi h c k (γ t)).1) =ᶠ[nhds 0]
          fun _ ↦ (0 : E) := by
        filter_upwards [hev_mem] with t ht
        exact congrArg Prod.fst (equivPertQ_sardChartPhi_eq_zero h c k (γ t) ht)
      have h_eq0 : deriv φ₁ 0 + (deriv ψ₁ 0 • a + ψ₁ 0 • da) = 0 := by
        have hη0 : (sardChartPhi h c k (γ 0)).1 = a := by simp [γ, a]
        have huq := (hφ₁.hasDerivAt.add (hψ₁.hasDerivAt.smul hη₁)).unique
          ((hasDerivAt_const 0 (0 : E)).congr_of_eventuallyEq h_var_ev)
        rw [hη0] at huq; simpa [add_comm] using huq
      have h_smul0 : ψ₁ 0 • da = 0 := by
        rw [show ψ₁ 0 • da = (deriv φ₁ 0 + (deriv ψ₁ 0 • a + ψ₁ 0 • da)) -
          (deriv φ₁ 0 + deriv ψ₁ 0 • a) by abel, h_eq0, h_sum0, sub_zero]
      exact (smul_eq_zero.1 h_smul0).resolve_left (by
        simpa [ψ₁] using pow_ne_zero 2 (norm_ne_zero_iff.2 fun h0 ↦ hvk (by simp [h0])))
    have hdbk_eq : db k = 0 := by
      let φ₂ : ℝ → E := fun t ↦ symFminus h (u + t • du) (v + t • dv)
      let cj : Fin n → ℝ → ℝ := fun j t ↦ v j + t * dv j
      have hφ₂ : DifferentiableAt ℝ φ₂ 0 := by dsimp [φ₂]; unfold symFminus; fun_prop
      have hcj : ∀ j : Fin n, HasDerivAt (cj j) (dv j) 0 := fun j ↦ by
        simpa [cj, mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul (dv j)).const_add (v j)
      have hηj : ∀ j : Fin n, HasDerivAt (fun t ↦ (sardChartPhi h c k (γ t)).2 j) (db j) 0 :=
        fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j).comp
          (ContinuousLinearMap.snd ℝ E (Fin n → E))).hasFDerivAt.comp_hasDerivAt 0 hη
      have h_fix_eq : (fun t ↦ φ₂ t + ∑ j : Fin n, cj j t • b j) =
          fun t ↦ (equivPertQ h c a b (u + t • du, v + t • dv)).2 := by
        funext t; dsimp [equivPertQ, φ₂]; congr 1
      have h_sum0 : deriv φ₂ 0 + ∑ j : Fin n, dv j • b j = 0 := by
        have hsum_d : HasDerivAt (fun t ↦ φ₂ t + ∑ j : Fin n, cj j t • b j)
            (deriv φ₂ 0 + ∑ j : Fin n, (cj j 0 • (0 : E) + dv j • b j)) 0 := by
          convert hφ₂.hasDerivAt.add (HasDerivAt.sum (u := Finset.univ) fun j _ ↦
            (hcj j).smul (hasDerivAt_const (0 : ℝ) (b j))) using 1
          funext t; simp
        simpa using hsum_d.unique
          (h_fix_eq ▸ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hQ_curve)
      have h_var_ev : (fun t ↦ φ₂ t + ∑ j : Fin n, cj j t • (sardChartPhi h c k (γ t)).2 j)
          =ᶠ[nhds 0] fun _ ↦ (0 : E) := by
        filter_upwards [hev_mem] with t ht
        have hpt := congrArg Prod.snd (equivPertQ_sardChartPhi_eq_zero h c k (γ t) ht)
        dsimp [equivPertQ, γ] at hpt
        have hsum_eq : ∑ j : Fin n, cj j t • (sardChartPhi h c k (γ t)).2 j =
            ∑ j : Fin n, (v + t • dv) j •
              (sardChartPhi h c k (u + t • du, v + t • dv, b')).2 j :=
          Finset.sum_congr rfl fun j _ ↦ by congr 1
        dsimp [φ₂]; rw [hsum_eq]; exact hpt
      have h_eq0 : deriv φ₂ 0 + ∑ j : Fin n, (dv j • b j + v j • db j) = 0 := by
        have hη0 : ∀ j, (sardChartPhi h c k (γ 0)).2 j = b j := fun j ↦ by simp [γ, b]
        have hcj0 : ∀ j, cj j 0 = v j := fun j ↦ by simp [cj]
        have hsum_d : HasDerivAt
            (fun t ↦ φ₂ t + ∑ j : Fin n, cj j t • (sardChartPhi h c k (γ t)).2 j)
            (deriv φ₂ 0 + ∑ j : Fin n,
              (cj j 0 • db j + dv j • (sardChartPhi h c k (γ 0)).2 j)) 0 := by
          convert hφ₂.hasDerivAt.add (HasDerivAt.sum (u := Finset.univ) fun j _ ↦
            (hcj j).smul (hηj j)) using 1
          funext t; simp
        simpa [hη0, hcj0, add_comm] using
          hsum_d.unique ((hasDerivAt_const 0 (0 : E)).congr_of_eventuallyEq h_var_ev)
      have h_vdb : ∑ j : Fin n, v j • db j = 0 := by
        rw [Finset.sum_add_distrib, ← add_assoc, h_sum0, zero_add] at h_eq0; exact h_eq0
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [hdb_ne j hj, smul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)] at h_vdb
      exact (smul_eq_zero.1 h_vdb).resolve_left hvk
    refine Prod.ext hda_eq (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj; exact hdbk_eq
    · exact hdb_ne j hj
  have hw_mem : ek dz ∈
      LinearMap.ker (fderiv ℝ (fun q ↦ sardChartPhi h c k (ek.symm q)) p).toLinearMap := hker
  rw [hbot, Submodule.mem_bot] at hw_mem; exact hdz_ne (ek.map_eq_zero_iff.1 hw_mem)

private lemma brouwerDegree_prod_shear_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    (horb : ∀ x ∈ closure U, h^[2] x = x → x ∈ U ∧ h x ∈ U) :
    TauCeti.brouwerDegree (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1 - h^[2] p.1, p.2 - h p.1)) (U ×ˢ U) 0 =
      TauCeti.brouwerDegree (fun x ↦ x - h^[2] x) U 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let fstE := ContinuousLinearMap.fst ℝ E E; let sndE := ContinuousLinearMap.snd ℝ E E
  let f₂ : E → E := fun x ↦ x - h^[2] x; let Ψ : E × E → E × E := fun p ↦ (f₂ p.1, p.2 - h p.1)
  have hf₂_cd : ContDiff ℝ ⊤ f₂ := contDiff_id.sub (hh.comp hh)
  have hΨ_cd : ContDiff ℝ ⊤ Ψ :=
    (hf₂_cd.comp contDiff_fst).prodMk (contDiff_snd.sub (hh.comp contDiff_fst))
  obtain ⟨m₁, hm₁, hm₁_le⟩ := exists_pos_forall_mem_compact_le_norm
    (isCompact_frontier_of_isBounded hU_bdd) hf₂_cd.continuous.continuousOn (fun x hx hfx ↦ by
      rw [hU_open.frontier_eq] at hx; exact hx.2 (horb x hx.1 (sub_eq_zero.1 hfx).symm).1)
  obtain ⟨m₂, hm₂, hm₂_le⟩ := exists_pos_forall_mem_compact_le_norm
    (isCompact_frontier_of_isBounded (hU_bdd.prod hU_bdd)) hΨ_cd.continuous.continuousOn (by
      rintro ⟨x, y⟩ hp hΨp; rw [(hU_open.prod hU_open).frontier_eq, closure_prod_eq] at hp
      have hyx : y = h x := sub_eq_zero.1 (congrArg Prod.snd hΨp)
      have horbx := horb x hp.1.1 (sub_eq_zero.1 (congrArg Prod.fst hΨp)).symm
      exact hp.2 ⟨horbx.1, hyx ▸ horbx.2⟩)
  have hA_comp : IsCompact {x ∈ closure U | h x ∉ U} := hU_bdd.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter (hU_open.isClosed_compl.preimage hh.continuous)) (sep_subset _ _)
  obtain ⟨mA, hmA, hmA_le⟩ := exists_pos_forall_mem_compact_le_norm hA_comp
    hf₂_cd.continuous.continuousOn (fun x hx hfx ↦ hx.2 (horb x hx.1 (sub_eq_zero.1 hfx).symm).2)
  let ε : ℝ := min m₁ (min m₂ mA); have hε : 0 < ε := lt_min hm₁ (lt_min hm₂ hmA)
  obtain ⟨c, hc_ball, hc_reg⟩ := exists_mem_open_notMem_image_det_eq_zero
    (W := Metric.ball (0 : E) ε) isOpen_ball ⟨0, mem_ball_self hε⟩ (ι := Unit) (g := fun _ ↦ f₂)
    (s := fun _ ↦ {x : E | (fderiv ℝ f₂ x).det = 0})
    (fun _ x _ ↦ hf₂_cd.differentiable (by simp) x) (fun _ _ hx ↦ hx)
  have hc_norm : ‖c‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hc_ball
  let f₂c : E → E := fun x ↦ f₂ x - c; let Ψc : E × E → E × E := fun p ↦ Ψ p - (c, 0)
  have hf₂c_cont : ContinuousOn f₂c (closure U) :=
    (hf₂_cd.continuous.sub continuous_const).continuousOn
  have hΨc_cont : ContinuousOn Ψc (closure (U ×ˢ U)) :=
    (hΨ_cd.continuous.sub continuous_const).continuousOn
  rw [TauCeti.brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd
      hf₂_cd.continuous.continuousOn hf₂c_cont (fun x hx ↦ by
        rw [show f₂c x - f₂ x = -c by simp [f₂c], norm_neg, sub_zero]
        exact hc_norm.trans_le ((min_le_left _ _).trans (hm₁_le x hx))),
    TauCeti.brouwerDegree_eq_of_norm_sub_lt (hU_open.prod hU_open) (hU_bdd.prod hU_bdd)
      hΨ_cd.continuous.continuousOn hΨc_cont (fun p hp ↦ by
        have hnp : ‖(c, (0 : E))‖ = ‖c‖ := by simp [Prod.norm_def]
        rw [show Ψc p - Ψ p = -(c, (0 : E)) by simp [Ψc], norm_neg, hnp, sub_zero]
        exact hc_norm.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (hm₂_le p hp)))]
  have hf₂c_fr : (0 : E) ∉ f₂c '' frontier U := by
    rintro ⟨x, hx, hfx⟩; have h2 : m₁ ≤ ‖c‖ := (sub_eq_zero.1 hfx) ▸ hm₁_le x hx
    linarith [hc_norm.trans_le (min_le_left m₁ (min m₂ mA))]
  have hΨc_fr : (0 : E × E) ∉ Ψc '' frontier (U ×ˢ U) := by
    rintro ⟨p, hp, hΨp⟩; have hnp : ‖(c, (0 : E))‖ = ‖c‖ := by simp [Prod.norm_def]
    have h2 : m₂ ≤ ‖c‖ := hnp ▸ ((sub_eq_zero.1 hΨp) ▸ hm₂_le p hp)
    linarith [hc_norm.trans_le ((min_le_right m₁ (min m₂ mA)).trans (min_le_left m₂ mA))]
  let f₂' : E → E →L[ℝ] E := fun x ↦ fderiv ℝ f₂ x
  let Ψ' : E × E → E × E →L[ℝ] E × E := fun p ↦
    ContinuousLinearMap.prod ((f₂' p.1).comp fstE) (sndE - (fderiv ℝ h p.1).comp fstE)
  have hΨ'_det : ∀ p : E × E, (Ψ' p).det = (f₂' p.1).det := fun p ↦ by
    have hdet := @det_prod_lowerTriangular E E _ _ _ _ _ _
      (f₂' p.1) (fderiv ℝ h p.1) (ContinuousLinearMap.id ℝ E)
    have hid : (ContinuousLinearMap.id ℝ E).det = 1 := by simp [ContinuousLinearMap.det]
    rw [ContinuousLinearMap.id_comp, hid, mul_one] at hdet; exact hdet
  rw [TauCeti.brouwerDegree_eq_sum_sign_det hU_open hU_bdd hf₂c_cont hf₂c_fr
      (fun x _ _ ↦ (hf₂_cd.differentiable (by simp) x).hasFDerivAt.sub_const c)
      (fun x _ hfx hdet ↦ hc_reg () ⟨x, hdet, sub_eq_zero.1 hfx⟩),
    TauCeti.brouwerDegree_eq_sum_sign_det (hU_open.prod hU_open) (hU_bdd.prod hU_bdd)
      hΨc_cont hΨc_fr (f' := Ψ') (by
        rintro ⟨x, y⟩ _ _
        have h1 : HasFDerivAt (fun p : E × E ↦ f₂ p.1 - c)
            ((f₂' x).comp fstE) (x, y) :=
          ((hf₂_cd.differentiable (by simp) (fstE (x, y))).hasFDerivAt.comp (x, y)
            fstE.hasFDerivAt).sub_const c
        have h2 : HasFDerivAt (fun p : E × E ↦ p.2 - h p.1)
            (sndE - (fderiv ℝ h x).comp fstE) (x, y) :=
          sndE.hasFDerivAt.sub
            ((hh.differentiable (by simp) (fstE (x, y))).hasFDerivAt.comp (x, y) fstE.hasFDerivAt)
        simpa [Ψc, Ψ, Ψ'] using h1.prodMk h2)
      (by rintro ⟨x, y⟩ _ hΨp hdet; rw [hΨ'_det (x, y)] at hdet
          exact hc_reg () ⟨x, hdet, sub_eq_zero.1 (congrArg Prod.fst hΨp)⟩)]
  refine (Finset.sum_bij (fun x _ ↦ (x, h x)) ?_ ?_ ?_ ?_).symm
  · intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢
    have hfx : f₂ x = c := sub_eq_zero.1 hx.2
    have hhxU : h x ∈ U := by
      by_contra hnot; have hmA' : mA ≤ ‖c‖ := hfx ▸ hmA_le x ⟨subset_closure hx.1, hnot⟩
      linarith [hc_norm.trans_le ((min_le_right m₁ (min m₂ mA)).trans (min_le_right m₂ mA))]
    refine ⟨⟨hx.1, hhxU⟩, ?_⟩; apply Prod.ext <;> simp [Ψc, Ψ, hfx]
  · intro x₁ _ x₂ _ h12; exact congrArg Prod.fst h12
  · rintro ⟨x, y⟩ hp; rw [Set.Finite.mem_toFinset] at hp
    have hfx : f₂ x = c := sub_eq_zero.1 (congrArg Prod.fst hp.2)
    have hyx : y = h x := sub_eq_zero.1 (by simpa [Ψc, Ψ] using congrArg Prod.snd hp.2)
    refine ⟨x, ?_, Prod.ext rfl hyx.symm⟩
    rw [Set.Finite.mem_toFinset]; exact ⟨hp.1.1, sub_eq_zero.2 hfx⟩
  · intro x _; rw [hΨ'_det (x, h x)]

private lemma exists_regular_b_near_zero {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E)
    {Z₀ : Finset E} (L : E → E →L[ℝ] E) (B : (Fin n → E) →L[ℝ] (E →L[ℝ] E))
    (hBe : ∀ t : ℝ, B (fun j ↦ t • e (EuclideanSpace.single j (1 : ℝ))) =
      t • ContinuousLinearMap.id ℝ E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Fin n → E, (∀ u ∈ Z₀, (L u + B b).det ≠ 0) ∧ ‖b‖ < δ := by
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map e.toLinearEquiv
  let M : E → Matrix (Fin n) (Fin n) ℝ := fun u ↦ LinearMap.toMatrix b₀ b₀ (L u).toLinearMap
  let R : Finset ℝ := Z₀.biUnion fun u ↦ (Matrix.charpoly (-M u)).roots.toFinset
  let v₀ : Fin n → E := fun j ↦ e (EuclideanSpace.single j (1 : ℝ))
  let rmax : ℝ := δ / (‖v₀‖ + 1)
  obtain ⟨t, ht_mem, ht_not⟩ :=
    (Set.Ioo_infinite (div_pos hδ (by positivity) : 0 < rmax)).exists_notMem_finset R
  refine ⟨t • v₀, fun u hu ↦ ?_, ?_⟩
  · have hBv : B (t • v₀) = t • ContinuousLinearMap.id ℝ E := hBe t
    rw [hBv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b₀,
      show LinearMap.toMatrix b₀ b₀ (L u + t • ContinuousLinearMap.id ℝ E).toLinearMap =
        t • (1 : Matrix (Fin n) (Fin n) ℝ) - (-M u) by simp [M, sub_eq_add_neg, add_comm],
      show (t • (1 : Matrix (Fin n) (Fin n) ℝ) - (-M u)).det =
        (Matrix.charpoly (-M u)).eval t from by
        have hmap := RingHom.map_det (Polynomial.evalRingHom t) (Matrix.charmatrix (-M u))
        rw [show (Polynomial.evalRingHom t).mapMatrix (Matrix.charmatrix (-M u)) =
          t • (1 : Matrix (Fin n) (Fin n) ℝ) - (-M u) by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Matrix.charmatrix, Matrix.scalar_apply]
          · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]] at hmap
        rw [← hmap]; simp [Matrix.charpoly]]
    intro heval; exact ht_not (Finset.mem_biUnion.2 ⟨u, hu, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (Matrix.charpoly_monic (-M u)).ne_zero).2 heval)⟩)
  · rw [norm_smul, Real.norm_of_nonneg ht_mem.1.le]
    have hrmax_eq : rmax * (‖v₀‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
    have h1 : t * (‖v₀‖ + 1) < rmax * (‖v₀‖ + 1) := mul_lt_mul_of_pos_right ht_mem.2 (by positivity)
    linarith [ht_mem.1]

private lemma equivPertQ_det_ne_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    {c a : EuclideanSpace ℝ (Fin n)} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (B : (Fin n → EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hB_apply : ∀ b' w, B b' w = ∑ j : Fin n, w j • b' j)
    (hZ₀_reg : ∀ u ∈ U, u - h u + c = 0 →
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - fderiv ℝ h u).det ≠ 0 ∧
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + fderiv ℝ h u + B b).det ≠ 0)
    (hsard : ∀ k : Fin n, (a, b) ∉ (fun p ↦ sardChartPhi h c k
      ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p)) ''
      {p | ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p).2.1 k ≠ 0 ∧
        (fderiv ℝ (equivPertQ h c
          (sardChartPhi h c k ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p)).1
          (sardChartPhi h c k ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p)).2)
          (((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p).1,
            ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p).2.1)).det = 0}) :
    ∀ q ∈ (symSwapCLE (EuclideanSpace ℝ (Fin n))) '' (U ×ˢ U),
      equivPertQ h c a b q = 0 → (fderiv ℝ (equivPertQ h c a b) q).det ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let fstE := ContinuousLinearMap.fst ℝ E E; let sndE := ContinuousLinearMap.snd ℝ E E
  rintro ⟨u, v⟩ hq hQq
  rcases eq_or_ne v 0 with rfl | hv_ne
  · have huU : u ∈ U := by
      rcases hq with ⟨⟨x, y⟩, ⟨hx, _⟩, hT⟩
      have hxy : (x, y) = (symSwapCLE E).symm (u, 0) := by
        rw [← hT, (symSwapCLE E).symm_apply_apply]
      rwa [← (by simpa using congrArg Prod.fst hxy : x = u)]
    have hfu : u - h u + c = 0 := by simpa [equivPertQ] using congrArg Prod.fst hQq
    let f₁' := ContinuousLinearMap.id ℝ E - fderiv ℝ h u
    let L_v := ContinuousLinearMap.id ℝ E + fderiv ℝ h u
    have hDh := (hh.differentiable (by simp) u).hasFDerivAt
    have h_add : HasFDerivAt (fun q : E × E ↦ h (q.1 + q.2))
        ((fderiv ℝ h u).comp (fstE + sndE)) (u, (0 : E)) :=
      (by simpa [fstE, sndE] using hDh :
        HasFDerivAt h (fderiv ℝ h u) ((fstE + sndE) (u, (0 : E)))).comp
        (u, (0 : E)) (fstE.hasFDerivAt.add sndE.hasFDerivAt)
    have h_sub : HasFDerivAt (fun q : E × E ↦ h (q.1 - q.2))
        ((fderiv ℝ h u).comp (fstE - sndE)) (u, (0 : E)) :=
      (by simpa [fstE, sndE] using hDh :
        HasFDerivAt h (fderiv ℝ h u) ((fstE - sndE) (u, (0 : E)))).comp
        (u, (0 : E)) (fstE.hasFDerivAt.sub sndE.hasFDerivAt)
    have h_nsq : HasFDerivAt (fun q : E × E ↦ ‖q.2‖ ^ 2 • a)
        (0 : E × E →L[ℝ] E) (u, (0 : E)) := by
      have h0 : HasFDerivAt (fun v' : E ↦ ‖v'‖ ^ 2) (0 : E →L[ℝ] ℝ) (sndE (u, (0 : E))) := by
        simpa [sndE] using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
      convert (h0.comp (u, (0 : E)) sndE.hasFDerivAt).smul_const a using 1
      · rfl
      · apply ContinuousLinearMap.ext; intro q; simp
    have h1 : HasFDerivAt (fun q : E × E ↦ (equivPertQ h c a b q).1)
        (f₁'.comp fstE) (u, (0 : E)) := by
      convert ((fstE.hasFDerivAt.sub ((h_add.add h_sub).const_smul (1 / 2 : ℝ))).add_const
        c).add h_nsq using 1
      · rfl
      · apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp [f₁', fstE, sndE]; module
    have h2 : HasFDerivAt (fun q : E × E ↦ (equivPertQ h c a b q).2)
        ((L_v + B b).comp sndE) (u, (0 : E)) := by
      have hB_clm : HasFDerivAt (fun q : E × E ↦ B b q.2) ((B b).comp sndE) (u, (0 : E)) :=
        (B b).hasFDerivAt.comp (u, (0 : E)) sndE.hasFDerivAt
      rw [show (fun q : E × E ↦ B b q.2) = fun q : E × E ↦ ∑ j : Fin n, q.2 j • b j from
        funext fun q ↦ hB_apply b q.2] at hB_clm
      convert (sndE.hasFDerivAt.add ((h_add.sub h_sub).const_smul (1 / 2 : ℝ))).add hB_clm using 1
      · rfl
      · apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp [L_v, fstE, sndE]; module
    rw [(h1.prodMk h2).fderiv]
    have hdet_eq := @det_prod_lowerTriangular E E _ _ _ _ _ _ f₁' (0 : E →L[ℝ] E) (L_v + B b)
    simp only [ContinuousLinearMap.zero_comp, sub_zero] at hdet_eq
    rw [hdet_eq]; exact mul_ne_zero (hZ₀_reg u huU hfu).1 (hZ₀_reg u huU hfu).2
  · obtain ⟨k, hvk⟩ : ∃ k : Fin n, v k ≠ 0 := by by_contra! h0; exact hv_ne (PiLp.ext h0)
    let b' : {j : Fin n // j ≠ k} → EuclideanSpace ℝ (Fin n) := fun j ↦ b j.1
    let z := (u, v, b')
    have hΦ_eq : sardChartPhi h c k z = (a, b) := by
      have h1 : symFplus h u v + c + ‖v‖ ^ 2 • a = 0 := congrArg Prod.fst hQq
      have h2 : symFminus h u v + ∑ j : Fin n, v j • b j = 0 := congrArg Prod.snd hQq
      have hnorm_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)
      apply Prod.ext
      · have ha_sol : a = -(‖v‖ ^ 2)⁻¹ • (symFplus h u v + c) := by
          have h1' : ‖v‖ ^ 2 • a = -(symFplus h u v + c) := eq_neg_of_add_eq_zero_right h1
          rw [← one_smul ℝ a, ← inv_mul_cancel₀ hnorm_sq, mul_smul, h1', smul_neg, neg_smul]
        exact ha_sol.symm
      · funext j; by_cases hj : j = k
        · subst hj
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            Finset.sum_subtype (Finset.univ.erase j)
              (fun i ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ i)))] at h2
          have hbj_sol : b j = -(v j)⁻¹ • (symFminus h u v +
              ∑ i : {i : Fin n // i ≠ j}, v i.1 • b' i) := by
            have h2' : v j • b j =
                -(symFminus h u v + ∑ i : {i : Fin n // i ≠ j}, v i.1 • b' i) := by
              rw [← sub_eq_zero]; convert h2 using 1; abel
            rw [← one_smul ℝ (b j), ← inv_mul_cancel₀ hvk, mul_smul, h2', smul_neg, neg_smul]
          simpa [sardChartPhi, z] using hbj_sol.symm
        · simp [sardChartPhi, z, hj, b']
    intro hdet0
    exact hsard k ⟨coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k z,
      ⟨by simpa [z] using hvk, by simpa [hΦ_eq, z] using hdet0⟩, by simpa using hΦ_eq⟩

private lemma equivPertQ_zero_card_modEq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c a : EuclideanSpace ℝ (Fin n)} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hZ₀_fin : {u ∈ U | u - h u + c = 0}.Finite)
    (hZ_fin : {q ∈ (symSwapCLE (EuclideanSpace ℝ (Fin n))) '' (U ×ˢ U) |
      equivPertQ h c a b q = 0}.Finite) :
    (hZ_fin.toFinset.card : ℤ) ≡ (hZ₀_fin.toFinset.card : ℤ) [ZMOD 2] := by
  let E := EuclideanSpace ℝ (Fin n)
  let Z_zero := hZ_fin.toFinset.filter (fun q : E × E ↦ q.2 = 0)
  let Z_pos := hZ_fin.toFinset.filter (fun q : E × E ↦ q.2 ≠ 0)
  have hcard_split : hZ_fin.toFinset.card = Z_zero.card + Z_pos.card :=
    (Finset.card_filter_add_card_filter_not (s := hZ_fin.toFinset) (fun q : E × E ↦ q.2 = 0)).symm
  have hcard_zero : Z_zero.card = hZ₀_fin.toFinset.card := by
    refine (Finset.card_bij (fun u _ ↦ (u, (0 : E))) ?_ ?_ ?_).symm
    · intro u hu; rw [Set.Finite.mem_toFinset] at hu
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨⟨(u, u), ⟨hu.1, hu.1⟩, by apply Prod.ext <;>
        simp only [symSwapCLE_apply, sub_self, smul_zero, half_smul_add_self]⟩,
        by apply Prod.ext <;> simp [equivPertQ, hu.2]⟩, rfl⟩
    · intro u₁ _ u₂ _ h12; exact congrArg Prod.fst h12
    · rintro ⟨u, v⟩ hq; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq
      rcases hq with ⟨⟨hqΩ, hQq⟩, rfl⟩; rcases hqΩ with ⟨⟨x, y⟩, ⟨hx, _⟩, hT⟩
      have hxy : (x, y) = (symSwapCLE E).symm (u, 0) := by
        rw [← hT, (symSwapCLE E).symm_apply_apply]
      have hxu : x = u := by simpa using congrArg Prod.fst hxy
      exact ⟨u, hZ₀_fin.mem_toFinset.2
        ⟨hxu ▸ hx, by simpa [equivPertQ] using congrArg Prod.fst hQq⟩, rfl⟩
  have hcard_pos_even : Even Z_pos.card := by
    refine even_card_of_involution Z_pos (fun q ↦ (q.1, -q.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hq; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq ⊢
      rcases hq with ⟨⟨hqΩ, hQq⟩, hv⟩; refine ⟨⟨?_, ?_⟩, neg_ne_zero.2 hv⟩
      · rcases hqΩ with ⟨⟨x, y⟩, ⟨hx, hy⟩, hT⟩; refine ⟨(y, x), ⟨hy, hx⟩, ?_⟩
        have h1 := congrArg Prod.fst hT; have h2 := congrArg Prod.snd hT
        apply Prod.ext
        · simp only [symSwapCLE_apply] at h1 ⊢; rw [← h1, add_comm]
        · simp only [symSwapCLE_apply] at h2 ⊢; rw [← h2, ← smul_neg, neg_sub]
      · have hF1 : symFplus h u (-v) = symFplus h u v := by
          simp [symFplus, add_comm, sub_eq_add_neg]
        have hF2 : symFminus h u (-v) = -symFminus h u v := by
          simp [symFminus, sub_eq_add_neg, add_comm]
        have h2 : symFminus h u v + ∑ j : Fin n, v j • b j = 0 := congrArg Prod.snd hQq
        have h2' : symFminus h u (-v) + ∑ j : Fin n, (-v) j • b j =
            -(symFminus h u v + ∑ j : Fin n, v j • b j) := by
          rw [hF2, show ∑ j : Fin n, (-v) j • b j = -∑ j : Fin n, v j • b j by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.neg_apply, neg_smul], neg_add]
        apply Prod.ext
        · simpa [equivPertQ, hF1] using congrArg Prod.fst hQq
        · dsimp [equivPertQ]; rw [h2', h2, neg_zero]
    · rintro ⟨u, v⟩ _; apply Prod.ext <;> simp
    · rintro ⟨u, v⟩ hq hfix; rw [Finset.mem_filter] at hq
      have hneg : -v = v := congrArg Prod.snd hfix
      have htwo : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [← hneg]; exact add_neg_cancel v
      exact hq.2 ((smul_eq_zero.1 htwo).resolve_left two_ne_zero)
  rcases hcard_pos_even with ⟨k_even, hk_even⟩
  calc (hZ_fin.toFinset.card : ℤ)
    _ = (hZ₀_fin.toFinset.card : ℤ) + 2 * (k_even : ℤ) := by
        rw [hcard_split, hcard_zero, hk_even]; push_cast; ring
    _ ≡ (hZ₀_fin.toFinset.card : ℤ) + 0 [ZMOD 2] :=
        Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.2 ⟨k_even, rfl⟩)
    _ = (hZ₀_fin.toFinset.card : ℤ) := add_zero _

private def symColCLM (n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  ∑ j : Fin n,
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.proj j)).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) j)

private lemma symColCLM_apply {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    symColCLM n b w = ∑ j : Fin n, w j • b j := by
  simp [symColCLM]

private def sardChartCompose {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × (Fin n → EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × (Fin n → EuclideanSpace ℝ (Fin n)) :=
  sardChartPhi h c k ((coordSplitCLE n (EuclideanSpace ℝ (Fin n)) k).symm p)

private lemma brouwerDegree_symSwap_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    (horb : ∀ x ∈ closure U, h^[2] x = x → x ∈ U ∧ h x ∈ U) :
    TauCeti.brouwerDegree (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (symFplus h q.1 q.2, symFminus h q.1 q.2))
      ((symSwapCLE (EuclideanSpace ℝ (Fin n))) '' (U ×ˢ U)) 0 =
      TauCeti.brouwerDegree (fun x ↦ x - h^[2] x) U 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E × E → E × E := fun p ↦ (p.1 - h p.2, p.2 - h p.1)
  let Ψ : E × E → E × E := fun p ↦ (p.1 - h^[2] p.1, p.2 - h p.1)
  have hΦ_eq_Ψ : TauCeti.brouwerDegree Φ (U ×ˢ U) 0 = TauCeti.brouwerDegree Ψ (U ×ˢ U) 0 := by
    let H : ℝ × (E × E) → E × E :=
      fun tp ↦ (tp.2.1 - h ((1 - tp.1) • tp.2.2 + tp.1 • h tp.2.1), tp.2.2 - h tp.2.1)
    have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier (U ×ˢ U), H (t, p) ≠ 0 := by
      rintro t _ ⟨x, y⟩ hp hHp; rw [(hU_open.prod hU_open).frontier_eq, closure_prod_eq] at hp
      have hyx : y = h x := sub_eq_zero.1 (congrArg Prod.snd hHp)
      have hconv : (1 - t) • y + t • h x = h x := by rw [hyx, ← add_smul]; simp
      have hfst : x - h ((1 - t) • y + t • h x) = 0 := congrArg Prod.fst hHp
      rw [hconv] at hfst; have horbx := horb x hp.1.1 (sub_eq_zero.1 hfst).symm
      exact hp.2 ⟨horbx.1, hyx ▸ horbx.2⟩
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn
      (hU_open.prod hU_open) (hU_bdd.prod hU_bdd) (by fun_prop : Continuous H).continuousOn hH_fr
    rw [show (fun p : E × E ↦ H (0, p)) = Φ by ext p <;> simp [H, Φ],
      show (fun p : E × E ↦ H (1, p)) = Ψ by ext p <;> simp [H, Ψ, Function.iterate_succ_apply']]
      at hhom
    exact hhom
  let T := symSwapCLE E
  let F : E × E → E × E := fun q ↦ (symFplus h q.1 q.2, symFminus h q.1 q.2)
  have hF_conj : T ∘ Φ ∘ T.symm = F := by
    funext ⟨u, v⟩; apply Prod.ext <;> simp [T, Φ, F, symFplus, symFminus] <;> module
  change TauCeti.brouwerDegree F (T '' (U ×ˢ U)) 0 = _
  rw [← hF_conj, ← T.map_zero,
    TauCeti.brouwerDegree_conj_continuousLinearEquiv T Φ (U ×ˢ U) 0,
    hΦ_eq_Ψ, brouwerDegree_prod_shear_eq hU_open hU_bdd hh horb]

private lemma brouwerDegree_id_sub_iterate_two_modEq_of_contDiff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ ⊤ h)
    (horb : ∀ x ∈ closure U, h^[2] x = x → x ∈ U ∧ h x ∈ U) :
    TauCeti.brouwerDegree (fun x ↦ x - h^[2] x) U 0 ≡
      TauCeti.brouwerDegree (fun x ↦ x - h x) U 0 [ZMOD 2] := by
  let E := EuclideanSpace ℝ (Fin n)
  let T := symSwapCLE E; let Ω : Set (E × E) := T '' (U ×ˢ U)
  have hΩ_open : IsOpen Ω := T.toHomeomorph.isOpen_image.2 (hU_open.prod hU_open)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    T.toContinuousLinearMap.lipschitzWith.isBounded_image (hU_bdd.prod hU_bdd)
  let F : E × E → E × E := fun q ↦ (symFplus h q.1 q.2, symFminus h q.1 q.2)
  have hF_cd : ContDiff ℝ ⊤ F := (contDiff_symFplus hh).prodMk (contDiff_symFminus hh)
  obtain ⟨m₁, hm₁, hm₁_le⟩ := exists_pos_forall_mem_compact_le_norm
    (isCompact_frontier_of_isBounded hU_bdd) (continuous_id.sub hh.continuous).continuousOn
    (fun u hu hfu ↦ by
      rw [hU_open.frontier_eq] at hu
      exact hu.2 (horb u hu.1 (by simp [Function.iterate_succ_apply', (sub_eq_zero.1 hfu).symm])).1)
  obtain ⟨m₂, hm₂, hm₂_le⟩ := exists_pos_forall_mem_compact_le_norm
    (isCompact_frontier_of_isBounded hΩ_bdd) hF_cd.continuous.continuousOn (by
      intro q hq hFq
      have h_fr_eq : frontier (T '' (U ×ˢ U)) = T '' frontier (U ×ˢ U) :=
        (T.toHomeomorph.image_frontier (U ×ˢ U)).symm
      rw [show Ω = T '' (U ×ˢ U) from rfl, h_fr_eq] at hq
      rcases hq with ⟨⟨x, y⟩, hxy, rfl⟩
      have hxy_id := T.symm_apply_apply (x, y)
      have hx_id : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x :=
        congrArg Prod.fst hxy_id
      have hy_id : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x - y) = y :=
        congrArg Prod.snd hxy_id
      have hΦxy : (x - h y, y - h x) = 0 := T.map_eq_zero_iff.1 (by
        rw [← hFq]; apply Prod.ext
        · simp only [T, F, symSwapCLE_apply, symFplus, hx_id, hy_id]; module
        · simp only [T, F, symSwapCLE_apply, symFminus, hx_id, hy_id]; module)
      rw [(hU_open.prod hU_open).frontier_eq, closure_prod_eq] at hxy
      have hxy1 : x = h y := sub_eq_zero.1 (congrArg Prod.fst hΦxy)
      have hxy2 : y = h x := sub_eq_zero.1 (congrArg Prod.snd hΦxy)
      have horbx := horb x hxy.1.1 (by simp [Function.iterate_succ_apply', ← hxy2, ← hxy1])
      exact hxy.2 ⟨horbx.1, hxy2 ▸ horbx.2⟩)
  let f₁_neg : E → E := fun u ↦ h u - u
  obtain ⟨c, hc_ball, hc_reg⟩ := exists_mem_open_notMem_image_det_eq_zero
    (W := Metric.ball (0 : E) (min m₁ (m₂ / 2))) isOpen_ball
    ⟨0, mem_ball_self (lt_min hm₁ (half_pos hm₂))⟩ (ι := Unit) (g := fun _ ↦ f₁_neg)
    (s := fun _ ↦ {u : E | (fderiv ℝ f₁_neg u).det = 0})
    (fun _ u _ ↦ (hh.differentiable (by simp) u).sub differentiableAt_id) (fun _ _ hu ↦ hu)
  have hc_norm : ‖c‖ < min m₁ (m₂ / 2) := by
    simpa [Metric.mem_ball, dist_zero_right] using hc_ball
  let f₁c : E → E := fun u ↦ u - h u + c
  have hf₁c_cont : ContinuousOn f₁c (closure U) :=
    ((continuous_id.sub hh.continuous).add continuous_const).continuousOn
  have hdeg_f₁ : TauCeti.brouwerDegree (fun u ↦ u - h u) U 0 = TauCeti.brouwerDegree f₁c U 0 := by
    refine TauCeti.brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd
      (continuous_id.sub hh.continuous).continuousOn hf₁c_cont fun u hu ↦ ?_
    rw [show f₁c u - (u - h u) = c by simp [f₁c], sub_zero]
    exact hc_norm.trans_le ((min_le_left _ _).trans (hm₁_le u hu))
  have hf₁c_fr : (0 : E) ∉ f₁c '' frontier U := by
    rintro ⟨u, hu, hfu⟩
    have h2 : m₁ ≤ ‖c‖ := by simpa [eq_neg_of_add_eq_zero_left hfu, norm_neg] using hm₁_le u hu
    linarith [hc_norm.trans_le (min_le_left m₁ (m₂ / 2))]
  let f₁' : E → E →L[ℝ] E := fun u ↦ ContinuousLinearMap.id ℝ E - fderiv ℝ h u
  have hf₁c_deriv : ∀ u ∈ U, f₁c u = 0 → HasFDerivAt f₁c (f₁' u) u := fun u _ _ ↦
    ((ContinuousLinearMap.id ℝ E).hasFDerivAt.sub
      (hh.differentiable (by simp) u).hasFDerivAt).add_const c
  have hf₁c_det : ∀ u ∈ U, f₁c u = 0 → (f₁' u).det ≠ 0 := by
    intro u _ hfu hdet
    have hd : HasFDerivAt f₁_neg (-f₁' u) u := by
      convert ((hh.differentiable (by simp) u).hasFDerivAt.sub
        (ContinuousLinearMap.id ℝ E).hasFDerivAt) using 1
      · rfl
      · apply ContinuousLinearMap.ext; intro v; simp [f₁']
    have hdet' : (fderiv ℝ f₁_neg u).det = 0 := by
      rw [hd.fderiv, ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
      rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at hdet
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdet
      intro hbot
      have hv_mem : v ∈ (⊥ : Submodule ℝ E) :=
        hbot ▸ (by change (-f₁' u) v = 0; simp [show f₁' u v = 0 from hv_ker])
      exact hv_ne ((Submodule.mem_bot ℝ).1 hv_mem)
    exact hc_reg () ⟨u, hdet', by
      dsimp [f₁_neg]; rw [← sub_eq_zero, ← neg_eq_zero]; convert hfu using 1; dsimp [f₁c]; abel⟩
  let hZ₀_fin := TauCeti.finite_zeros_of_hasFDerivAt hU_open hU_bdd
    hf₁c_cont hf₁c_fr hf₁c_deriv hf₁c_det
  have hdeg_f₁_mod : TauCeti.brouwerDegree (fun u ↦ u - h u) U 0 ≡
      (hZ₀_fin.toFinset.card : ℤ) [ZMOD 2] :=
    hdeg_f₁ ▸ brouwerDegree_modEq_two_of_regular_zeros
      hU_open hU_bdd hf₁c_cont hf₁c_fr hf₁c_deriv hf₁c_det
  let B := symColCLM n
  have hBe : ∀ t : ℝ, B (fun j ↦ t • EuclideanSpace.single j (1 : ℝ)) =
      t • ContinuousLinearMap.id ℝ E := by
    intro t; ext w; rw [symColCLM_apply]
    have h1 : (∑ j : Fin n, w j • t • EuclideanSpace.single j (1 : ℝ)) =
        t • ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_comm (w j) t _
    have h2 : (∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ)) = w := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, h2]; rfl
  let L_v : E → E →L[ℝ] E := fun u ↦ ContinuousLinearMap.id ℝ E + fderiv ℝ h u
  let U_reg : Set (Fin n → E) := {b : Fin n → E | ∀ u ∈ hZ₀_fin.toFinset, (L_v u + B b).det ≠ 0}
  have hU_reg_open : IsOpen U_reg := by
    rw [show U_reg = ⋂ u ∈ hZ₀_fin.toFinset, {b : Fin n → E | (L_v u + B b).det ≠ 0} by
      ext b; simp [U_reg]]
    exact isOpen_biInter_finset fun u _ ↦
      isOpen_ne.preimage (continuous_clm_det.comp (continuous_const.add B.continuous))
  obtain ⟨Rv, hRv_pos, hRv_le⟩ : ∃ Rv > (0 : ℝ), ∀ q ∈ frontier Ω, ‖q.2‖ ≤ Rv := by
    rcases (frontier Ω).eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hempty] at hq⟩
    · obtain ⟨q₀, _, hmax⟩ := (isCompact_frontier_of_isBounded hΩ_bdd).exists_isMaxOn
        hne continuous_snd.norm.continuousOn
      exact ⟨‖q₀.2‖ + 1, by positivity, fun q hq ↦ (hmax hq).trans (by linarith)⟩
  let εa : ℝ := m₂ / (4 * Rv ^ 2); let εb : ℝ := m₂ / (2 * ((n : ℝ) * Rv + 1))
  have hεa : 0 < εa := by positivity
  have hεb : 0 < εb := by positivity
  obtain ⟨b₀, hb₀_reg, hb₀_norm⟩ := exists_regular_b_near_zero
    (ContinuousLinearEquiv.refl ℝ E) L_v B hBe hεb
  let F2 := E × (Fin n → E)
  let s_k : Fin n → Set F2 := fun k ↦ {p | ((coordSplitCLE n E k).symm p).2.1 k ≠ 0 ∧
    (fderiv ℝ (equivPertQ h c (sardChartCompose h c k p).1 (sardChartCompose h c k p).2)
      (((coordSplitCLE n E k).symm p).1, ((coordSplitCLE n E k).symm p).2.1)).det = 0}
  let W_ab : Set F2 := Metric.ball (0 : E) εa ×ˢ (U_reg ∩ Metric.ball (0 : Fin n → E) εb)
  obtain ⟨⟨a, b⟩, hab_W, hab_sard⟩ := exists_mem_open_notMem_image_det_eq_zero (W := W_ab)
    (g := sardChartCompose h c) (s := s_k) (isOpen_ball.prod (hU_reg_open.inter isOpen_ball))
    ⟨(0, b₀), ⟨mem_ball_self hεa, hb₀_reg,
      Metric.mem_ball.2 (by simpa [dist_zero_right] using hb₀_norm)⟩⟩
    (fun k p hp ↦ (differentiableAt_sardChartPhi hh c k hp.1).comp p
      (coordSplitCLE n E k).symm.differentiableAt)
    (fun k p hp ↦ sardChart_critical_det_eq_zero hh c k hp.1 hp.2)
  have ha_norm : ‖a‖ < εa := by simpa [W_ab, Metric.mem_ball, dist_zero_right] using hab_W.1
  have hb_reg : b ∈ U_reg := hab_W.2.1
  have hb_norm : ‖b‖ < εb := by simpa [W_ab, Metric.mem_ball, dist_zero_right] using hab_W.2.2
  have hQ_cd : ContDiff ℝ ⊤ (equivPertQ h c a b) := contDiff_equivPertQ hh c a b
  have hQ_fr_lt : ∀ q ∈ frontier Ω, ‖equivPertQ h c a b q - F q‖ < ‖F q - 0‖ := by
    rintro ⟨u, v⟩ hq
    have hdiff : equivPertQ h c a b (u, v) - F (u, v) =
        (c + ‖v‖ ^ 2 • a, ∑ j : Fin n, v j • b j) := by
      apply Prod.ext
      · dsimp [equivPertQ, F]; abel
      · simp [equivPertQ, F]
    have hv_le : ‖v‖ ≤ Rv := hRv_le (u, v) hq
    have h1 : ‖c + ‖v‖ ^ 2 • a‖ < m₂ := by
      have hc1 : ‖c‖ < m₂ / 2 := hc_norm.trans_le (min_le_right m₁ (m₂ / 2))
      have ha1 : ‖‖v‖ ^ 2 • a‖ < m₂ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖v‖)]
        have hsq := mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg v]) hv_le) (norm_nonneg a)
        have hlt := mul_lt_mul_of_pos_left ha_norm (sq_pos_of_pos hRv_pos)
        rw [show Rv ^ 2 * εa = m₂ / 4 by dsimp [εa]; field_simp] at hlt; linarith
      exact (norm_add_le _ _).trans_lt (by linarith)
    have h2 : ‖∑ j : Fin n, v j • b j‖ < m₂ := by
      have hsum_le : ‖∑ j : Fin n, v j • b j‖ ≤ (n : ℝ) * Rv * ‖b‖ := calc
        ‖∑ j : Fin n, v j • b j‖ ≤ ∑ j : Fin n, ‖v j • b j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, |v j| * ‖b j‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _ : Fin n, Rv * ‖b‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
            ((PiLp.norm_apply_le v j).trans hv_le) (norm_le_pi_norm b j) (norm_nonneg _) hRv_pos.le
        _ = (n : ℝ) * Rv * ‖b‖ := by simp [mul_assoc]
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hm₂
      · have hpos : 0 < (n : ℝ) * Rv := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)) hRv_pos
        have hlt := mul_lt_mul_of_pos_left hb_norm hpos
        rw [show (n : ℝ) * Rv * εb = ((n : ℝ) * Rv) / (2 * ((n : ℝ) * Rv + 1)) * m₂ by
          dsimp [εb]; ring] at hlt
        have hdiv : ((n : ℝ) * Rv) / (2 * ((n : ℝ) * Rv + 1)) * m₂ < 1 * m₂ :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hm₂
        linarith
    rw [hdiff, sub_zero, Prod.norm_def, max_lt_iff]
    exact ⟨h1.trans_le (hm₂_le (u, v) hq), h2.trans_le (hm₂_le (u, v) hq)⟩
  have hQ_fr : (0 : E × E) ∉ equivPertQ h c a b '' frontier Ω := by
    rintro ⟨q, hq, hQq⟩; have hlt := hQ_fr_lt q hq
    rw [hQq, zero_sub, sub_zero, norm_neg] at hlt; exact lt_irrefl _ hlt
  have hQ_det : ∀ q ∈ Ω, equivPertQ h c a b q = 0 → (fderiv ℝ (equivPertQ h c a b) q).det ≠ 0 :=
    equivPertQ_det_ne_zero hh B symColCLM_apply
      (fun u hu hfu ↦ ⟨hf₁c_det u hu hfu, hb_reg u (hZ₀_fin.mem_toFinset.2 ⟨hu, hfu⟩)⟩) hab_sard
  rw [← brouwerDegree_symSwap_eq hU_open hU_bdd hh horb,
    TauCeti.brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd
      hF_cd.continuous.continuousOn hQ_cd.continuous.continuousOn hQ_fr_lt]
  exact (brouwerDegree_modEq_two_of_regular_zeros hΩ_open hΩ_bdd hQ_cd.continuous.continuousOn hQ_fr
    (fun q _ _ ↦ (hQ_cd.differentiable (by simp) q).hasFDerivAt) hQ_det).trans
    ((equivPertQ_zero_card_modEq hZ₀_fin _).trans hdeg_f₁_mod.symm)

/-- **Iterate degree parity modulo `2`**: if `U` is a bounded open subset of
`EuclideanSpace ℝ (Fin n)`, `h` is continuous on an open set `D` containing
`closure U ∪ h '' closure U`, and every `2`-periodic point `x ∈ closure U` of `h` satisfies
`x ∈ U` and `h x ∈ U`, then the Brouwer degrees of `x ↦ x - h^[2] x` and `x ↦ x - h x` on `U`
at `0` are congruent modulo `2`. -/
theorem brouwerDegree_id_sub_iterate_two_modEq {n : ℕ}
    {U D : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hD : IsOpen D) {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContinuousOn h D) (hsub : closure U ∪ h '' closure U ⊆ D)
    (horb : ∀ x ∈ closure U, h^[2] x = x → x ∈ U ∧ h x ∈ U) :
    TauCeti.brouwerDegree (fun x ↦ x - h^[2] x) U 0 ≡
      TauCeti.brouwerDegree (fun x ↦ x - h x) U 0 [ZMOD 2] := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp
  let E := EuclideanSpace ℝ (Fin n); let C : Set E := closure U ∪ h '' closure U
  have hK_cl : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hh_cl : ContinuousOn h (closure U) := hh.mono (subset_union_left.trans hsub)
  have hh_img : ContinuousOn h (h '' closure U) := hh.mono (subset_union_right.trans hsub)
  have hr_exist : ∀ x : E, ∃ rx : ℝ, 0 < rx ∧ (x ∈ C → Metric.closedBall x (2 * rx) ⊆ D) := by
    intro x; by_cases hx : x ∈ C
    · obtain ⟨rx, hrx, hball⟩ := Metric.mem_nhds_iff.1 (hD.mem_nhds (hsub hx))
      exact ⟨rx / 3, by positivity, fun _ y hy ↦ hball (Metric.mem_ball.2
        (by have hy' : dist y x ≤ 2 * (rx / 3) := Metric.mem_closedBall.1 hy; linarith))⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose rx hrx hr_sub using hr_exist
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ :=
    (hK_cl.union (hK_cl.image_of_continuousOn hh_cl)).elim_finite_subcover_image
      (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self (hrx x)))
  let s : Finset E := hs_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hU_ne
    obtain ⟨z, hzs, _⟩ := mem_iUnion₂.1 (hs_cov (subset_union_left (subset_closure hx₀)))
    exact ⟨z, hs_fin.mem_toFinset.2 hzs⟩
  let r₀ : ℝ := s.inf' hs_ne rx; have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ hrx z
  let K : Set E := ⋃ z ∈ s, Metric.closedBall z (2 * rx z)
  have hK_comp : IsCompact K := s.isCompact_biUnion fun z _ ↦ isCompact_closedBall z (2 * rx z)
  have hK_sub : K ⊆ D := iUnion₂_subset fun z hz ↦ hr_sub z (hs_sub (hs_fin.mem_toFinset.1 hz))
  have hK_thick : ∀ x ∈ C, ∀ y : E, ‖y - x‖ ≤ r₀ → y ∈ K := by
    intro x hx y hy; obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 (hs_cov hx)
    have hzs' : z ∈ s := hs_fin.mem_toFinset.2 hzs
    refine mem_iUnion₂.2 ⟨z, hzs', Metric.mem_closedBall.2 ?_⟩
    have hrz : r₀ ≤ rx z := Finset.inf'_le rx hzs'
    have hdist : dist y x ≤ r₀ := by simpa [dist_eq_norm] using hy
    linarith [dist_triangle y x z, Metric.mem_ball.1 hxz]
  have hh2_cl : ContinuousOn (h^[2]) (closure U) := hh_img.comp hh_cl (mapsTo_image h (closure U))
  obtain ⟨m₁, hm₁, hm₁_le⟩ := exists_pos_forall_mem_compact_le_norm
    (isCompact_frontier_of_isBounded hU_bdd)
    (continuousOn_id.sub (hh2_cl.mono frontier_subset_closure)) (fun x hx hfx ↦ by
      rw [hU_open.frontier_eq] at hx; exact hx.2 (horb x hx.1 (sub_eq_zero.1 hfx).symm).1)
  obtain ⟨m₂, hm₂, hm₂_le⟩ := exists_pos_forall_mem_compact_le_norm
    (isCompact_frontier_of_isBounded hU_bdd)
    (continuousOn_id.sub (hh_cl.mono frontier_subset_closure)) (fun x hx hfx ↦ by
      rw [hU_open.frontier_eq] at hx
      exact hx.2 (horb x hx.1 (by simp [Function.iterate_succ_apply', (sub_eq_zero.1 hfx).symm])).1)
  let Z : Set E := closure U ∩ (fun x ↦ x - h^[2] x) ⁻¹' {0}
  have hZ_comp : IsCompact Z := hK_cl.of_isClosed_subset
    ((continuousOn_id.sub hh2_cl).preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
    inter_subset_left
  have hZ_balls : ∀ z : E, ∃ rz ρz : ℝ, 0 < rz ∧ 0 < ρz ∧
      (z ∈ Z → Metric.ball z rz ⊆ U ∧ Metric.closedBall (h z) ρz ⊆ U ∧
        ∀ y ∈ closure U, ‖y - z‖ < rz → ‖h y - h z‖ < ρz / 2) := by
    intro z; by_cases hz : z ∈ Z
    · obtain ⟨hzU, hhzU⟩ := horb z hz.1 (sub_eq_zero.1 hz.2).symm
      obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hzU)
      obtain ⟨ρU, hρU, hball_hz⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hhzU)
      let ρz : ℝ := ρU / 2; have hρz : 0 < ρz := half_pos hρU
      obtain ⟨rh, hrh, hy_cont⟩ := Metric.continuousOn_iff.1 hh_cl z hz.1 (ρz / 2) (half_pos hρz)
      refine ⟨min rU rh, ρz, lt_min hrU hrh, hρz, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · exact fun y hy ↦
          hballU (Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le (min_le_left _ _)))
      · exact fun y hy ↦ hball_hz (Metric.mem_ball.2 (by
          have hy' : dist y (h z) ≤ ρU / 2 := Metric.mem_closedBall.1 hy
          linarith [half_lt_self hρU]))
      · intro y hy hyz
        have hyz' : dist y z < rh := by rw [dist_eq_norm]; exact hyz.trans_le (min_le_right _ _)
        simpa [dist_eq_norm] using hy_cont y hy hyz'
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h ↦ absurd h hz⟩
  choose rz ρz hrz hρz hz_spec using hZ_balls
  obtain ⟨sZ_set, hsZ_sub, hsZ_fin, hsZ_cov⟩ := hZ_comp.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball) (fun z hz ↦ mem_biUnion hz (mem_ball_self (hrz z)))
  let sZ : Finset E := hsZ_fin.toFinset; let W : Set E := ⋃ z ∈ sZ, Metric.ball z (rz z)
  have hW_open : IsOpen W := isOpen_biUnion fun z _ ↦ isOpen_ball
  let ρ : ℝ := if hsZ : sZ.Nonempty then sZ.inf' hsZ (fun z ↦ ρz z / 2) else 1
  have hρ : 0 < ρ := by
    dsimp [ρ]; split_ifs with hsZ
    · exact (Finset.lt_inf'_iff hsZ).2 fun z _ ↦ half_pos (hρz z)
    · exact zero_lt_one
  obtain ⟨m₃, hm₃, hm₃_le⟩ := exists_pos_forall_mem_compact_le_norm
    (hK_cl.of_isClosed_subset (isClosed_closure.sdiff hW_open) sdiff_subset)
    (continuousOn_id.sub (hh2_cl.mono sdiff_subset)) (fun x hx hfx ↦ hx.2 (by
      obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 (hsZ_cov ⟨hx.1, hfx⟩)
      exact mem_iUnion₂.2 ⟨z, hsZ_fin.mem_toFinset.2 hzs, hxz⟩))
  let η : ℝ := min m₁ (min m₂ m₃); have hη : 0 < η := lt_min hm₁ (lt_min hm₂ hm₃)
  obtain ⟨δ₁, hδ₁, hK_uc⟩ := Metric.uniformContinuousOn_iff.1
    (hK_comp.uniformContinuousOn_of_continuous (hh.mono hK_sub)) (η / 2) (half_pos hη)
  obtain ⟨p, hp_cd, hp_lt⟩ := exists_polynomialMap_norm_sub_lt hK_comp (hh.mono hK_sub)
    (lt_min hr₀ (lt_min (half_pos hη) (lt_min hδ₁ hρ)))
  have hx_in_K : ∀ x ∈ closure U, x ∈ K := fun x hx ↦
    hK_thick x (subset_union_left hx) x (by simpa using hr₀.le)
  have hp_cl : ∀ x ∈ closure U, ‖p x - h x‖ < min (η / 2) (min δ₁ ρ) := fun x hx ↦
    (hp_lt x (hx_in_K x hx)).trans_le (min_le_right _ _)
  have hp_in_K : ∀ x ∈ closure U, p x ∈ K := fun x hx ↦ hK_thick (h x)
    (subset_union_right ⟨x, hx, rfl⟩) (p x) ((hp_lt x (hx_in_K x hx)).le.trans (min_le_left _ _))
  have hp2_cl : ∀ x ∈ closure U, ‖p^[2] x - h^[2] x‖ < η := by
    intro x hx
    have h1 : ‖p (p x) - h (p x)‖ < η / 2 :=
      (hp_lt (p x) (hp_in_K x hx)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖h (p x) - h (h x)‖ < η / 2 := by
      rw [← dist_eq_norm]; exact hK_uc (p x) (hp_in_K x hx) (h x)
        (hK_thick (h x) (subset_union_right ⟨x, hx, rfl⟩) (h x) (by simpa using hr₀.le))
        (by rw [dist_eq_norm]
            exact (hp_cl x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have htri := norm_add_le (p (p x) - h (p x)) (h (p x) - h (h x))
    rw [sub_add_sub_cancel] at htri
    simpa [Function.iterate_succ_apply'] using htri.trans_lt (by linarith)
  have horb_p : ∀ x ∈ closure U, p^[2] x = x → x ∈ U ∧ p x ∈ U := by
    intro x hx hp2
    have hxW : x ∈ W := by
      by_contra hxW; have hm3' : m₃ ≤ ‖x - h^[2] x‖ := hm₃_le x ⟨hx, hxW⟩
      have hlt3 : ‖p^[2] x - h^[2] x‖ < m₃ :=
        (hp2_cl x hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [hp2] at hlt3; linarith
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 hxW
    obtain ⟨hballU, hcbU, hhy⟩ := hz_spec z (hsZ_sub (hsZ_fin.mem_toFinset.1 hzs))
    refine ⟨hballU hxz, hcbU (Metric.mem_closedBall.2 ?_)⟩; rw [dist_eq_norm]
    have hxz_norm : ‖x - z‖ < rz z := by simpa [Metric.mem_ball, dist_eq_norm] using hxz
    have h1 : ‖p x - h x‖ < ρz z / 2 := by
      have hρ_le : ρ ≤ ρz z / 2 := by
        dsimp [ρ]; split_ifs with hsZ_ne
        · exact Finset.inf'_le (fun w ↦ ρz w / 2) hzs
        · exact absurd ⟨z, hzs⟩ hsZ_ne
      exact ((hp_cl x hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_le hρ_le
    have htri := norm_add_le (p x - h x) (h x - h z); rw [sub_add_sub_cancel] at htri
    linarith [(hhy x hx hxz_norm).le]
  have hdeg2 : TauCeti.brouwerDegree (fun x ↦ x - h^[2] x) U 0 =
      TauCeti.brouwerDegree (fun x ↦ x - p^[2] x) U 0 := by
    refine TauCeti.brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd (continuousOn_id.sub hh2_cl)
      (continuous_id.sub (hp_cd.continuous.comp hp_cd.continuous)).continuousOn fun x hx ↦ ?_
    rw [show (x - p^[2] x) - (x - h^[2] x) = -(p^[2] x - h^[2] x) by abel, norm_neg, sub_zero]
    exact ((hp2_cl x (frontier_subset_closure hx)).trans_le (min_le_left _ _)).trans_le
      (hm₁_le x hx)
  have hdeg1 : TauCeti.brouwerDegree (fun x ↦ x - h x) U 0 =
      TauCeti.brouwerDegree (fun x ↦ x - p x) U 0 := by
    refine TauCeti.brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd (continuousOn_id.sub hh_cl)
      (continuous_id.sub hp_cd.continuous).continuousOn fun x hx ↦ ?_
    rw [show (x - p x) - (x - h x) = -(p x - h x) by abel, norm_neg, sub_zero]
    have h1 : ‖p x - h x‖ < η / 2 :=
      (hp_cl x (frontier_subset_closure hx)).trans_le (min_le_left _ _)
    have h2 : η / 2 < m₂ := by linarith [min_le_right m₁ (min m₂ m₃), min_le_left m₂ m₃]
    exact (h1.trans h2).trans_le (hm₂_le x hx)
  rw [hdeg2, hdeg1]
  exact brouwerDegree_id_sub_iterate_two_modEq_of_contDiff hU_open hU_bdd hp_cd horb_p

end IterateDegreeParity

/-! ### Krasnoselskii–Zabreiko nonzero fixed-point index theorem -/

section KrasnoselskiiZabreiko

private lemma iterate_mul_eq_self_of_iterate_eq_self {E : Type*} (g : E → E) (k : ℕ) {x : E}
    (hx : g^[k] x = x) (m : ℕ) : g^[m * k] x = x :=
  Nat.rec (by simp) (fun m ih ↦ by rw [Nat.succ_mul, Function.iterate_add_apply, hx, ih]) m

/-- **Krasnoselskii–Zabreiko nonzero index theorem**: if `D` is an open neighborhood of `0` in
`EuclideanSpace ℝ (Fin n)`, `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is
continuous on `D`, and `0` is locally asymptotically stable under `g`, then there exists `r > 0`
such that `Metric.closedBall 0 r ⊆ D`, `0` is the unique fixed point of `g` in
`Metric.closedBall 0 r`, and
`TauCeti.brouwerDegree (fun x ↦ x - g x) (Metric.ball 0 r) 0 ≠ 0`. -/
theorem brouwerDegree_id_sub_ne_zero_of_isDiscreteLocallyAsymptoticallyStable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g D)
    (hstab : IsDiscreteLocallyAsymptoticallyStable g 0) :
    ∃ r > 0, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ D ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, g x = x → x = 0) ∧
      TauCeti.brouwerDegree (fun x ↦ x - g x) (Metric.ball 0 r) 0 ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨δ, hδ, hsubD, hcont, hunif⟩ :=
    uniform_tendsto_iterate_closedBall_of_isDiscreteLocallyAsymptoticallyStable hD h0 hg hstab
  have hfix_unique : ∀ k : ℕ, 1 ≤ k →
      ∀ x ∈ Metric.closedBall (0 : E) δ, g^[k] x = x → x = 0 := by
    intro k hk x hx hgx; rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (norm_nonneg x)
    obtain ⟨K, hK⟩ := hunif η hη
    have hnorm : ‖g^[K * k] x‖ < η := hK (K * k) (Nat.le_mul_of_pos_right K hk) x hx
    rw [iterate_mul_eq_self_of_iterate_eq_self g k hgx K] at hnorm; linarith
  obtain ⟨hlyap_st, _⟩ := (isDiscreteLocallyAsymptoticallyStable_zero_iff_norm g).1 hstab
  obtain ⟨hg0, hlyap⟩ := (isDiscreteLyapunovStable_zero_iff_norm g).1 hlyap_st
  obtain ⟨δ₁, hδ₁, hδ₁spec⟩ := hlyap δ hδ
  let r : ℝ := min (δ / 2) (δ₁ / 2); have hr : 0 < r := lt_min (half_pos hδ) (half_pos hδ₁)
  have hcb_ball : Metric.closedBall (0 : E) r ⊆ Metric.ball (0 : E) δ := fun x hx ↦
    Metric.mem_ball.2 (by
      have hx' : ‖x‖ ≤ r := by simpa [dist_zero_right] using Metric.mem_closedBall.1 hx
      rw [dist_zero_right]; linarith [min_le_left (δ / 2) (δ₁ / 2), half_lt_self hδ])
  have hcb_cb : Metric.closedBall (0 : E) r ⊆ Metric.closedBall (0 : E) δ :=
    hcb_ball.trans Metric.ball_subset_closedBall
  have hmod : ∀ m : ℕ, TauCeti.brouwerDegree (fun x ↦ x - g^[2 ^ m] x) (Metric.ball 0 r) 0 ≡
      TauCeti.brouwerDegree (fun x ↦ x - g x) (Metric.ball 0 r) 0 [ZMOD 2] := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show g^[2 ^ (m + 1)] = (g^[2 ^ m])^[2] by rw [pow_succ, Function.iterate_mul]]
      have hsub_m : closure (Metric.ball (0 : E) r) ∪
          (g^[2 ^ m]) '' closure (Metric.ball (0 : E) r) ⊆ Metric.ball (0 : E) δ := by
        rintro y (hy | ⟨x, hx, rfl⟩)
        · exact hcb_ball (closure_ball_subset_closedBall hy)
        · rw [Metric.mem_ball, dist_zero_right]; apply hδ₁spec
          have hx' : ‖x‖ ≤ r := by
            simpa [dist_zero_right] using
              Metric.mem_closedBall.1 (closure_ball_subset_closedBall hx)
          linarith [min_le_right (δ / 2) (δ₁ / 2), half_lt_self hδ₁]
      have horb_m : ∀ x ∈ closure (Metric.ball (0 : E) r), (g^[2 ^ m])^[2] x = x →
          x ∈ Metric.ball (0 : E) r ∧ g^[2 ^ m] x ∈ Metric.ball (0 : E) r := by
        intro x hx hx2; rw [← Function.iterate_mul, ← pow_succ] at hx2
        have hx0 : x = 0 := hfix_unique (2 ^ (m + 1)) (Nat.one_le_pow _ 2 (by omega))
          x (hcb_cb (closure_ball_subset_closedBall hx)) hx2
        subst hx0; refine ⟨mem_ball_self hr, ?_⟩
        rw [iterate_zero_eq_zero hg0]; exact mem_ball_self hr
      exact (brouwerDegree_id_sub_iterate_two_modEq isOpen_ball isBounded_ball isOpen_ball
        ((hcont (2 ^ m)).mono Metric.ball_subset_closedBall) hsub_m horb_m).trans ih
  obtain ⟨K, hK⟩ := hunif r hr
  have hdeg_one : TauCeti.brouwerDegree (fun x ↦ x - g^[2 ^ K] x) (Metric.ball 0 r) 0 = 1 :=
    TauCeti.brouwerDegree_sub_eq_one_of_norm_lt hr ((hcont (2 ^ K)).mono hcb_cb) fun x hx ↦ by
      rw [sub_zero]
      exact hK (2 ^ K) (Nat.lt_pow_self one_lt_two).le x
        (hcb_cb (Metric.sphere_subset_closedBall hx))
  refine ⟨r, hr, hcb_cb.trans hsubD,
    fun x hx hgx ↦ hfix_unique 1 le_rfl x (hcb_cb hx) (by simpa using hgx), fun hdeg0 ↦ ?_⟩
  have hcong := hmod K; rw [hdeg_one, hdeg0] at hcong; exact absurd hcong (by decide)
end KrasnoselskiiZabreiko

/-! ### Concrete contraction and expansion witnesses -/
section ConcreteWitnesses
private lemma iterate_smul_euclidean {n : ℕ} (c : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y)^[k] x = (c ^ k) • x :=
  Nat.rec (by simp) (fun k ih ↦ by rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']) k

/-- The radial half-contraction `x ↦ (1 / 2 : ℝ) • x` on `EuclideanSpace ℝ (Fin n)` renders `0`
locally asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_halfSmul {n : ℕ} :
    IsDiscreteLocallyAsymptoticallyStable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • x) 0 := by
  rw [isDiscreteLocallyAsymptoticallyStable_zero_iff_norm, isDiscreteLyapunovStable_zero_iff_norm]
  refine ⟨⟨by simp, fun ε hε ↦ ⟨ε, hε, fun x hx k ↦ ?_⟩⟩, ⟨1, zero_lt_one, fun x _ ↦ ?_⟩⟩
  · rw [iterate_smul_euclidean, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [norm_nonneg x]
  · rw [tendsto_zero_iff_norm_tendsto_zero, show (fun k : ℕ ↦
      ‖(fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • y)^[k] x‖) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖x‖ by
        funext k; rw [iterate_smul_euclidean, norm_smul, Real.norm_of_nonneg (by positivity)]]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ‖x‖

/-- For every `n : ℕ` and every `r > 0`, the displacement `x ↦ x - (1 / 2 : ℝ) • x` has Brouwer
degree `1` on `Metric.ball 0 r` at `0`. -/
theorem brouwerDegree_id_sub_halfSmul_ball {n : ℕ} {r : ℝ} (hr : 0 < r) :
    TauCeti.brouwerDegree (fun x : EuclideanSpace ℝ (Fin n) ↦ x - (1 / 2 : ℝ) • x)
      (Metric.ball 0 r) 0 = 1 :=
  TauCeti.brouwerDegree_sub_eq_one_of_norm_lt hr ((continuous_const_smul (1 / 2 : ℝ)).continuousOn :
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • x) (Metric.closedBall 0 r))
    fun x hx ↦ by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.1 hx]
      linarith

/-- For every `n > 0`, the radial doubling map `x ↦ (2 : ℝ) • x` on `EuclideanSpace ℝ (Fin n)`
does not render `0` locally asymptotically stable. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_twoSmul {n : ℕ} (hn : 0 < n) :
    ¬ IsDiscreteLocallyAsymptoticallyStable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • x) 0 := by
  rw [isDiscreteLocallyAsymptoticallyStable_zero_iff_norm, isDiscreteLyapunovStable_zero_iff_norm]
  rintro ⟨⟨_, hlyap⟩, _⟩; obtain ⟨δ, hδ, hspec⟩ := hlyap 1 zero_lt_one
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have h1 : ‖(fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • y)^[k] ((δ / 2) • e₀)‖ < 1 :=
    hspec _ (by rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le, he₀, mul_one]; linarith) k
  rw [iterate_smul_euclidean, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_smul, Real.norm_of_nonneg (half_pos hδ).le, he₀, mul_one] at h1
  have hmul : 2 < (2 : ℝ) ^ k * δ :=
    (div_lt_iff₀ hδ).1 (hk.trans (by exact_mod_cast Nat.lt_pow_self one_lt_two))
  linarith
end ConcreteWitnesses
end Dynamics
