module

public import PaperLib.Combinatorics.SpectralGraph.GroundedSpectrum.CheegerInterlacing
public import PaperLib.Combinatorics.SpectralGraph.GroundedSpectrum.RandomRegularFiber
public import PaperLib.Probability.ConfigurationModel.Conductance

import PaperLib.Probability.ConfigurationModel.Erased
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# 1-Step Loop/Multi-Edge Switching and Uniform Random $d$-Regular Expansion

Building on `PaperLib.Combinatorics.SpectralGraph.GroundedSpectrum.RandomRegularFiber`, this module
proves a uniform positive lower bound on $\mathbb{P}_{\mathrm{CM}}(\mathrm{erasedEdgeLoss} = 0)$
via 1-step loop/multi-edge stub switching and transfers configuration-model conductance to uniform
random $d$-regular simple graphs:

1. **1-step loop/multi-edge switching and uniform simplicity probability**: 4-stub involution
   switch `PaperLib.SimpleGraph.switchFourStubs`, strict decrease of `erasedEdgeLoss` when
   switching a lost stub pair with a non-loop stub pair outside the distance-1 neighborhood,
   bounded backward multiplicity $d^2(d + 1) n$, and uniform lower bound
   $$\mathbb{P}_{\mathrm{CM}}(\mathrm{erasedEdgeLoss} = 0) \;\ge\;
     \frac{1}{2} \bigl(1 + 2 d(d + 1)\bigr)^{-6 d^2} \;>\; 0$$
   for all $d \ge 1$ and $n \ge 32 d + 10$ with $2 \mid d n$ (proving $\Omega_{\mathrm{Fin}\,n, d}$
   nonempty).
2. **Uniform a.a.s. edge-isoperimetric expansion of random $d$-regular graphs**: for every $d \ge 3$
   and $\varepsilon > 0$, eventually for all $n$ with $2 \mid d n$,
   $$1 - \varepsilon \;\le\;
     \mathbb{P}_{\mathrm{Fin}\,n, d}\bigl(\{G \in \Omega_{\mathrm{Fin}\,n, d} :
       G.\mathrm{Connected} \land (d : \mathbb{R}) / 100 \le i(G)\}\bigr).$$

## Main definitions

- `PaperLib.SimpleGraph.switchFourStubs`: 4-stub switching operation re-pairing two stub pairs in a
  configuration.

## Main results

- `PaperLib.SimpleGraph.switchFourStubs_def`
- `PaperLib.SimpleGraph.configProb_erasedEdgeLoss_le_six_sq`
- `PaperLib.SimpleGraph.configProb_erasedEdgeLoss_eq_zero_ge`
- `PaperLib.SimpleGraph.regularGraphFinset_nonempty_of_even`
- `PaperLib.SimpleGraph.edgeIsoperimetricNumber_ge_of_hasConductance_of_simple`
- `PaperLib.SimpleGraph.uniformRegularMeasure_edgeIsoperimetricNumber_tendsto_one`

## References

- Béla Bollobás, *A Probabilistic Proof of an Asymptotic Formula for the Number of Labelled Regular
  Graphs*, European Journal of Combinatorics 1 (1980), 311–316,
  DOI: `10.1016/s0195-6698(80)80030-8`.
- Brendan D. McKay and Nicholas C. Wormald, *Asymptotic enumeration by degree sequence of graphs
  with degrees $o(n^{1/2})$*, Combinatorica 11 (1991), 369–382, DOI: `10.1007/bf01275671`.
- Nicholas C. Wormald, *Models of Random Regular Graphs*, in *Surveys in Combinatorics, 1999*,
  Cambridge University Press (1999), DOI: `10.1017/cbo9780511721335.010`.
- Béla Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press (2001),
  DOI: `10.1017/cbo9780511814068`.
- Alan Frieze and Michał Karoński, *Introduction to Random Graphs*, Cambridge University Press
  (2015), DOI: `10.1017/cbo9781316339831`.
-/

public section

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.ConfigurationModel
  _root_.SimpleGraph
open scoped BigOperators ENNReal

namespace PaperLib.SimpleGraph

/-! ### 1. 1-Step Loop/Multi-Edge Switching and Uniform Simplicity Lower Bound -/


section SwitchingAndSimplicity

/-- Markov bound on `erasedEdgeLoss` in $\mathbb{CM}(\mathrm{constDeg}\;(\mathrm{Fin}\;n)\;d)$:
for $d \ge 1$, $n \ge 8$, and $2 \mid d n$,
$\frac{1}{2} \le \mathbb{P}_{\mathrm{CM}}(\mathrm{erasedEdgeLoss} \le 6 d^2)$. -/
theorem configProb_erasedEdgeLoss_le_six_sq {d n : ℕ} (hd : 1 ≤ d) (hn : 8 ≤ n)
    (heven : Even (d * n)) :
    (1 / 2 : ℝ) ≤
      configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss ≤ 6 * d ^ 2) := by
  classical
  let dv := constDeg (Fin n) d
  have hsum_eq : degreeSequenceSum dv = d * n := by simp [dv]
  have hev_dv : Even (degreeSequenceSum dv) := hsum_eq ▸ heven
  have hL8 : 8 ≤ degreeSequenceSum dv := by
    rw [hsum_eq]; nlinarith
  have _hneC : Nonempty (Configuration dv) := Configuration.nonempty_of_even hev_dv
  have hcardC_pos : (0 : ℝ) < Fintype.card (Configuration dv) := Nat.cast_pos.mpr Fintype.card_pos
  have hlost_each : ∀ x : Stub dv,
      configProb dv (fun C ↦ C.isLostStub x) ≤ (6 * (d : ℝ)) / (n : ℝ) := by
    intro x
    have hle := configProb_isLostStub_le hev_dv (by omega) x d
    have hhigh0 : ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u ≠ x.1 ∧ d < dv u),
        (dv u : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      exfalso
      exact Nat.lt_irrefl d (Finset.mem_filter.mp hu).2.2
    rw [hhigh0, zero_div, add_zero, hsum_eq] at hle
    have hdx : ((dv x.1 - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      simp only [dv, constDeg_def]
      exact Nat.cast_le.mpr (Nat.sub_le d 1)
    have hL_real : (8 : ℝ) ≤ (d : ℝ) * (n : ℝ) := by
      have h8 : 8 ≤ d * n := hsum_eq ▸ hL8
      exact_mod_cast h8
    have hL1 : (1 / 2 : ℝ) * ((d : ℝ) * (n : ℝ)) ≤ ((d * n : ℕ) : ℝ) - 1 := by
      push_cast; linarith
    have hL3 : (1 / 2 : ℝ) * ((d : ℝ) * (n : ℝ)) ≤ ((d * n : ℕ) : ℝ) - 3 := by
      push_cast; linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht1 : ((dv x.1 - 1 : ℕ) : ℝ) / (((d * n : ℕ) : ℝ) - 1) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hn_pos]
      have : ((dv x.1 - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hdx hn_pos.le
      linarith
    have ht2 : (d : ℝ) * ((dv x.1 - 1 : ℕ) : ℝ) * ((d * n : ℕ) : ℝ) /
        ((((d * n : ℕ) : ℝ) - 1) * (((d * n : ℕ) : ℝ) - 3)) ≤
        4 * (d : ℝ) / (n : ℝ) := by
      have hden_pos : 0 < (((d * n : ℕ) : ℝ) - 1) * (((d * n : ℕ) : ℝ) - 3) :=
        mul_pos (by linarith) (by linarith)
      rw [div_le_div_iff₀ hden_pos hn_pos]
      have hprod_den : (1 / 4 : ℝ) * ((d : ℝ) * (n : ℝ)) ^ 2 ≤
          (((d * n : ℕ) : ℝ) - 1) * (((d * n : ℕ) : ℝ) - 3) := by nlinarith
      have hnum_le : (d : ℝ) * ((dv x.1 - 1 : ℕ) : ℝ) * ((d * n : ℕ) : ℝ) * (n : ℝ) ≤
          (d : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
        push_cast
        have : ((dv x.1 - 1 : ℕ) : ℝ) ≤ d := hdx
        nlinarith
      nlinarith
    have h2_le : (2 : ℝ) / (n : ℝ) ≤ 2 * (d : ℝ) / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc configProb dv (fun C ↦ C.isLostStub x)
        ≤ 2 / (n : ℝ) + 4 * (d : ℝ) / (n : ℝ) := hle.trans (add_le_add ht1 ht2)
      _ ≤ 2 * (d : ℝ) / (n : ℝ) + 4 * (d : ℝ) / (n : ℝ) := add_le_add_left h2_le _
      _ = 6 * (d : ℝ) / (n : ℝ) := by ring
  have hexp_loss : (∑ C : Configuration dv, (C.erasedEdgeLoss : ℝ)) /
      (Fintype.card (Configuration dv) : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have h2 : 2 * ((∑ C : Configuration dv, (C.erasedEdgeLoss : ℝ)) /
        (Fintype.card (Configuration dv) : ℝ)) ≤ 6 * (d : ℝ) ^ 2 := by
      have hle_lost : (∑ C : Configuration dv, (2 * (C.erasedEdgeLoss : ℝ))) ≤
          ∑ C : Configuration dv, (#(Finset.univ.filter fun x ↦ C.isLostStub x) : ℝ) :=
        Finset.sum_le_sum fun C _ ↦ by exact_mod_cast C.two_mul_erasedEdgeLoss_le_card_isLostStub
      have hswap : (∑ C : Configuration dv,
          (#(Finset.univ.filter fun x ↦ C.isLostStub x) : ℝ)) /
          (Fintype.card (Configuration dv) : ℝ) =
          ∑ x : Stub dv, configProb dv (fun C ↦ C.isLostStub x) := by
        simp only [configProb_def, ← Finset.sum_div]
        congr 1
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      have hsum_stub : ∑ x : Stub dv, configProb dv (fun C ↦ C.isLostStub x) ≤
          6 * (d : ℝ) ^ 2 := by
        calc ∑ x : Stub dv, configProb dv (fun C ↦ C.isLostStub x)
            ≤ ∑ _x : Stub dv, (6 * (d : ℝ)) / (n : ℝ) :=
              Finset.sum_le_sum fun x _ ↦ hlost_each x
          _ = (Fintype.card (Stub dv) : ℝ) * ((6 * (d : ℝ)) / (n : ℝ)) := by simp
          _ = ((d * n : ℕ) : ℝ) * ((6 * (d : ℝ)) / (n : ℝ)) := by rw [card_stub, hsum_eq]
          _ = 6 * (d : ℝ) ^ 2 := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hn_ne]
      have hlhs : 2 * ((∑ C : Configuration dv, (C.erasedEdgeLoss : ℝ)) /
          (Fintype.card (Configuration dv) : ℝ)) =
          (∑ C : Configuration dv, (2 * (C.erasedEdgeLoss : ℝ))) /
            (Fintype.card (Configuration dv) : ℝ) := by
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hlhs]
      exact (div_le_div_of_nonneg_right hle_lost hcardC_pos.le).trans (hswap.trans_le hsum_stub)
    linarith
  have hbad_le : configProb dv (fun C ↦ 6 * d ^ 2 < C.erasedEdgeLoss) ≤ 1 / 2 := by
    rw [configProb_def, div_le_iff₀ hcardC_pos]
    let bad := (Finset.univ : Finset (Configuration dv)).filter
      fun C ↦ 6 * d ^ 2 < C.erasedEdgeLoss
    have hmarkov : (6 * (d : ℝ) ^ 2) * (bad.card : ℝ) ≤
        ∑ C : Configuration dv, (C.erasedEdgeLoss : ℝ) := by
      calc (6 * (d : ℝ) ^ 2) * (bad.card : ℝ)
          = ∑ _C ∈ bad, (6 * (d : ℝ) ^ 2) := by simp [mul_comm]
        _ ≤ ∑ C ∈ bad, (C.erasedEdgeLoss : ℝ) := Finset.sum_le_sum fun C hC ↦ by
            have hgt : 6 * d ^ 2 < C.erasedEdgeLoss := (Finset.mem_filter.mp hC).2
            exact_mod_cast hgt.le
        _ ≤ ∑ C : Configuration dv, (C.erasedEdgeLoss : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hexp' := (div_le_iff₀ hcardC_pos).mp hexp_loss
    have hd_sq_pos : 0 < (d : ℝ) ^ 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    nlinarith
  have hcomp : configProb dv (fun C ↦ C.erasedEdgeLoss ≤ 6 * d ^ 2) +
      configProb dv (fun C ↦ 6 * d ^ 2 < C.erasedEdgeLoss) = 1 := by
    simp only [configProb_def, ← add_div]
    have hfilt : #(Finset.univ.filter fun C : Configuration dv ↦ C.erasedEdgeLoss ≤ 6 * d ^ 2) +
        #(Finset.univ.filter fun C : Configuration dv ↦ 6 * d ^ 2 < C.erasedEdgeLoss) =
        Fintype.card (Configuration dv) := by
      rw [← Finset.card_univ]
      convert (Finset.univ : Finset (Configuration dv)).card_filter_add_card_filter_not
        (fun C : Configuration dv ↦ C.erasedEdgeLoss ≤ 6 * d ^ 2) using 2
      congr 1; ext C; simp
    rw [← Nat.cast_add, hfilt, div_self (ne_of_gt hcardC_pos)]
  linarith

/-- 4-stub switching operation on `Configuration δ`: when `x₂ ≠ x₁` and `x₂ ≠ C x₁`, re-pairs
`x₁ ↔ x₂` and `C x₁ ↔ C x₂` while leaving all other stubs unchanged; returns `C` in degenerate
cases so the function is total. -/
def switchFourStubs {V : Type*} [DecidableEq V] {δ : V → ℕ}
    (C : Configuration δ) (x₁ x₂ : Stub δ) : Configuration δ :=
  if h : x₂ ≠ x₁ ∧ x₂ ≠ C x₁ then
    FixedPointFreeInvolution.ofFun
      (fun z ↦
        if z = x₁ then x₂
        else if z = x₂ then x₁
        else if z = C x₁ then C x₂
        else if z = C x₂ then C x₁
        else C z)
      (fun z ↦ by
        obtain ⟨hne1, hnep1⟩ := h
        have hc1 : C x₁ ≠ x₁ := C.apply_ne_self x₁
        have hc2 : C x₂ ≠ x₂ := C.apply_ne_self x₂
        have hc12 : C x₂ ≠ C x₁ := fun heq ↦ hne1 (C.injective heq)
        have hc2_x1 : C x₂ ≠ x₁ := fun heq ↦ hnep1 (by rw [← heq, C.apply_apply])
        by_cases hz1 : z = x₁
        · subst hz1; simp [hne1]
        · by_cases hz2 : z = x₂
          · subst hz2; simp [hz1]
          · by_cases hzp1 : z = C x₁
            · subst hzp1; simp [hc1, hnep1.symm, hc2_x1, hc2, hc12]
            · by_cases hzp2 : z = C x₂
              · subst hzp2; simp [hc2_x1, hc2, hc12, hc1, hnep1.symm]
              · have hCz1 : C z ≠ x₁ := fun heq ↦ hzp1 (by rw [← heq, C.apply_apply])
                have hCz2 : C z ≠ x₂ := fun heq ↦ hzp2 (by rw [← heq, C.apply_apply])
                have hCzp1 : C z ≠ C x₁ := fun heq ↦ hz1 (C.injective heq)
                have hCzp2 : C z ≠ C x₂ := fun heq ↦ hz2 (C.injective heq)
                simp [hz1, hz2, hzp1, hzp2, hCz1, hCz2, hCzp1, hCzp2, C.apply_apply])
      (fun z ↦ by
        obtain ⟨hne1, hnep1⟩ := h
        have hc1 : C x₁ ≠ x₁ := C.apply_ne_self x₁
        have hc2 : C x₂ ≠ x₂ := C.apply_ne_self x₂
        have hc12 : C x₂ ≠ C x₁ := fun heq ↦ hne1 (C.injective heq)
        have hc2_x1 : C x₂ ≠ x₁ := fun heq ↦ hnep1 (by rw [← heq, C.apply_apply])
        by_cases hz1 : z = x₁
        · subst hz1; simp [hne1]
        · by_cases hz2 : z = x₂
          · subst hz2; simp [hz1, hne1.symm]
          · by_cases hzp1 : z = C x₁
            · subst hzp1; simp [hc1, hnep1.symm, hc12]
            · by_cases hzp2 : z = C x₂
              · subst hzp2; simp [hc2_x1, hc2, hc12, hc12.symm]
              · simp [hz1, hz2, hzp1, hzp2, C.apply_ne_self z])
  else C

/-- Definitional unfolding of `PaperLib.SimpleGraph.switchFourStubs` on valid stub pairs. -/
theorem switchFourStubs_def {V : Type*} [DecidableEq V] {δ : V → ℕ}
    (C : Configuration δ) {x₁ x₂ : Stub δ} (h : x₂ ≠ x₁ ∧ x₂ ≠ C x₁) (z : Stub δ) :
    switchFourStubs C x₁ x₂ z =
      if z = x₁ then x₂
      else if z = x₂ then x₁
      else if z = C x₁ then C x₂
      else if z = C x₂ then C x₁
      else C z := by
  simp [switchFourStubs, h]

private lemma switchFourStubs_involutive {V : Type*} [DecidableEq V] {δ : V → ℕ}
    (C : Configuration δ) {x₁ x₂ : Stub δ} (h : x₂ ≠ x₁ ∧ x₂ ≠ C x₁) :
    switchFourStubs (switchFourStubs C x₁ x₂) x₁ (C x₁) = C := by
  let C' := switchFourStubs C x₁ x₂
  have hC'x1 : C' x₁ = x₂ := by simp [C', switchFourStubs_def C h]
  have hc1 : C x₁ ≠ x₁ := C.apply_ne_self x₁
  have h' : C x₁ ≠ x₁ ∧ C x₁ ≠ C' x₁ := ⟨hc1, hC'x1 ▸ h.2.symm⟩
  have hC'cx1 : C' (C x₁) = C x₂ := by
    rw [switchFourStubs_def C h (C x₁)]
    simp [hc1, h.2.symm]
  apply FixedPointFreeInvolution.ext
  intro z
  rw [switchFourStubs_def C' h' z, hC'x1, hC'cx1]
  have hc2 : C x₂ ≠ x₂ := C.apply_ne_self x₂
  have hc12 : C x₁ ≠ C x₂ := fun heq ↦ h.1 (C.injective heq.symm)
  have hx1_c2 : x₁ ≠ C x₂ := fun heq ↦ h.2 (by rw [heq, C.apply_apply])
  by_cases hz1 : z = x₁
  · subst hz1; simp
  · by_cases hzp1 : z = C x₁
    · subst hzp1; simp [hc1, C.apply_apply]
    · by_cases hz2 : z = x₂
      · subst hz2; simp [h.1, h.2]
      · by_cases hzp2 : z = C x₂
        · subst hzp2; simp [hx1_c2.symm, hc12.symm, hc2]
        · simp [hz1, hzp1, hz2, hzp2, C', switchFourStubs_def C h z]

private def forbiddenVertices {V : Type*} [Fintype V] [DecidableEq V] {δ : V → ℕ}
    (C : Configuration δ) (x₁ : Stub δ) : Finset V :=
  ({x₁.1, (C x₁).1} : Finset V) ∪
    C.toSimpleGraph.neighborFinset x₁.1 ∪
    C.toSimpleGraph.neighborFinset (C x₁).1

private lemma switchFourStubs_edge_gain {V : Type*} [Fintype V] [DecidableEq V]
    {δ : V → ℕ} (C : Configuration δ) {x₁ x₂ : Stub δ}
    (hlost : C.isLostStub x₁) (hnloop : (C x₂).1 ≠ x₂.1)
    (hx₂_out : x₂.1 ∉ forbiddenVertices C x₁)
    (hy₂_out : (C x₂).1 ∉ forbiddenVertices C x₁) :
    (switchFourStubs C x₁ x₂).erasedEdgeLoss < C.erasedEdgeLoss ∧
      (x₂ ≠ x₁ ∧ x₂ ≠ C x₁) ∧
      (C x₁).1 ∈ insert x₁.1
        ((Finset.univ : Finset (Fin (δ x₁.1))).image
          fun s ↦ ((switchFourStubs C x₁ x₂) ⟨x₁.1, s⟩).1) := by
  let u₁ := x₁.1; let w₁ := (C x₁).1; let u₂ := x₂.1; let w₂ := (C x₂).1
  have hu₂_ne_u₁ : u₂ ≠ u₁ := fun h ↦ hx₂_out (by simp [forbiddenVertices, u₁, u₂, h])
  have hu₂_ne_w₁ : u₂ ≠ w₁ := fun h ↦ hx₂_out (by simp [forbiddenVertices, w₁, u₂, h])
  have hw₂_ne_u₁ : w₂ ≠ u₁ := fun h ↦ hy₂_out (by simp [forbiddenVertices, u₁, w₂, h])
  have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h ↦ hy₂_out (by simp [forbiddenVertices, w₁, w₂, h])
  have hvalid : x₂ ≠ x₁ ∧ x₂ ≠ C x₁ :=
    ⟨fun h ↦ hu₂_ne_u₁ (congrArg Sigma.fst h), fun h ↦ hu₂_ne_w₁ (congrArg Sigma.fst h)⟩
  let C' := switchFourStubs C x₁ x₂
  have hC'_x1 : C' x₁ = x₂ := by simp [C', switchFourStubs_def C hvalid]
  have hC'_y1 : C' (C x₁) = C x₂ := by
    rw [switchFourStubs_def C hvalid (C x₁)]
    simp [C.apply_ne_self x₁, hvalid.2.symm]
  have hpartner_and_u1w1 :
      w₁ ∈ insert u₁ ((Finset.univ : Finset (Fin (δ u₁))).image fun s ↦ (C' ⟨u₁, s⟩).1) ∧
      (u₁ ≠ w₁ → C'.toSimpleGraph.Adj u₁ w₁) := by
    by_cases hwu : w₁ = u₁
    · exact ⟨Finset.mem_insert.mpr (Or.inl hwu), fun hne ↦ absurd hwu.symm hne⟩
    · rcases (Configuration.isLostStub_iff C x₁).mp hlost with hloop | ⟨s', hs', hpar⟩
      · exact absurd hloop hwu
      · have hz1 : (⟨u₁, s'⟩ : Stub δ) ≠ x₁ := fun h ↦ hs' (eq_of_heq (Sigma.mk.inj h).2)
        have hz2 : (⟨u₁, s'⟩ : Stub δ) ≠ x₂ := fun h ↦ hu₂_ne_u₁ (congrArg Sigma.fst h).symm
        have hzp1 : (⟨u₁, s'⟩ : Stub δ) ≠ C x₁ := fun h ↦ hwu (congrArg Sigma.fst h).symm
        have hzp2 : (⟨u₁, s'⟩ : Stub δ) ≠ C x₂ := fun h ↦ hw₂_ne_u₁ (congrArg Sigma.fst h).symm
        have hkeep : C' ⟨u₁, s'⟩ = C ⟨u₁, s'⟩ := by
          rw [switchFourStubs_def C hvalid ⟨u₁, s'⟩]
          simp [hz1, hz2, hzp1, hzp2]
        have hf : (C' ⟨u₁, s'⟩).1 = w₁ := by rw [hkeep]; exact hpar
        exact ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨s', Finset.mem_univ s', hf⟩)),
          fun hne ↦ (Configuration.toSimpleGraph_adj C' u₁ w₁).mpr ⟨hne, s', hf⟩⟩
  have hadj_preserved : ∀ a b : V, C.toSimpleGraph.Adj a b → s(a, b) ≠ s(u₂, w₂) →
      C'.toSimpleGraph.Adj a b := by
    intro a b hab hne_e2
    by_cases he1 : s(a, b) = s(u₁, w₁)
    · rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpartner_and_u1w1.2 (C.toSimpleGraph.ne_of_adj hab)
      · exact (hpartner_and_u1w1.2 (C.toSimpleGraph.ne_of_adj hab).symm).symm
    · obtain ⟨hab_ne, s, hs⟩ := (Configuration.toSimpleGraph_adj C a b).mp hab
      let z : Stub δ := ⟨a, s⟩
      have hz1 : z ≠ x₁ := fun h ↦ he1 (by rw [show a = u₁ from congrArg Sigma.fst h,
        ← hs, show C z = C x₁ from congrArg C h])
      have hzp1 : z ≠ C x₁ := fun h ↦ he1 (by
        have ha : a = w₁ := congrArg Sigma.fst h
        have hb : b = u₁ := by rw [← hs, show C z = C (C x₁) from congrArg C h, C.apply_apply]
        rw [ha, hb, Sym2.eq_swap])
      have hz2 : z ≠ x₂ := fun h ↦ hne_e2 (by rw [show a = u₂ from congrArg Sigma.fst h,
        ← hs, show C z = C x₂ from congrArg C h])
      have hzp2 : z ≠ C x₂ := fun h ↦ hne_e2 (by
        have ha : a = w₂ := congrArg Sigma.fst h
        have hb : b = u₂ := by rw [← hs, show C z = C (C x₂) from congrArg C h, C.apply_apply]
        rw [ha, hb, Sym2.eq_swap])
      have hkeep : C' z = C z := by
        rw [switchFourStubs_def C hvalid z]
        simp [hz1, hz2, hzp1, hzp2]
      exact (Configuration.toSimpleGraph_adj C' a b).mpr ⟨hab_ne, s, by rw [hkeep]; exact hs⟩
  let e₀ : Sym2 V := s(u₂, w₂)
  let e₁ : Sym2 V := s(u₁, u₂)
  let e₂ : Sym2 V := s(w₁, w₂)
  have he₁_mem : e₁ ∈ C'.toSimpleGraph.edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    exact (Configuration.toSimpleGraph_adj C' u₁ u₂).mpr
      ⟨hu₂_ne_u₁.symm, x₁.2, by rw [Sigma.eta, hC'_x1]⟩
  have he₂_mem : e₂ ∈ C'.toSimpleGraph.edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    exact (Configuration.toSimpleGraph_adj C' w₁ w₂).mpr
      ⟨hw₂_ne_w₁.symm, (C x₁).2, by rw [Sigma.eta, hC'_y1]⟩
  have he₁_not_old : e₁ ∉ C.toSimpleGraph.edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    intro hadj
    exact hx₂_out (by
      simp only [forbiddenVertices, Finset.mem_union, C.toSimpleGraph.mem_neighborFinset]
      exact Or.inl (Or.inr hadj))
  have he₂_not_old : e₂ ∉ C.toSimpleGraph.edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    intro hadj
    exact hy₂_out (by
      simp only [forbiddenVertices, Finset.mem_union, C.toSimpleGraph.mem_neighborFinset]
      exact Or.inr hadj)
  have he₁_ne_e₂ : e₁ ≠ e₂ := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, huw2⟩ | ⟨hu1w2, _⟩
    · exact hnloop huw2.symm
    · exact hw₂_ne_u₁ hu1w2.symm
  have hsub_edges : insert e₁ (insert e₂ (C.toSimpleGraph.edgeFinset.erase e₀)) ⊆
      C'.toSimpleGraph.edgeFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact he₁_mem
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact he₂_mem
      · obtain ⟨hne0, hold⟩ := Finset.mem_erase.mp he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet] at hold ⊢
          exact hadj_preserved a b hold hne0
  have he₁_not_er : e₁ ∉ insert e₂ (C.toSimpleGraph.edgeFinset.erase e₀) := by
    rw [Finset.mem_insert]
    rintro (heq | hmem)
    · exact he₁_ne_e₂ heq
    · exact he₁_not_old (Finset.mem_of_mem_erase hmem)
  have he₂_not_er : e₂ ∉ C.toSimpleGraph.edgeFinset.erase e₀ :=
    fun hmem ↦ he₂_not_old (Finset.mem_of_mem_erase hmem)
  have hcard_gain : C.toSimpleGraph.edgeFinset.card + 1 ≤ C'.toSimpleGraph.edgeFinset.card := by
    have hc := Finset.card_le_card hsub_edges
    rw [Finset.card_insert_of_notMem he₁_not_er, Finset.card_insert_of_notMem he₂_not_er] at hc
    have her : C.toSimpleGraph.edgeFinset.card - 1 ≤ (C.toSimpleGraph.edgeFinset.erase e₀).card :=
      Nat.sub_le_of_le_add (by
        by_cases hmem : e₀ ∈ C.toSimpleGraph.edgeFinset
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega)
    have hpos_old_or : 1 ≤ C.toSimpleGraph.edgeFinset.card ∨
        C.toSimpleGraph.edgeFinset.card = 0 := by omega
    rcases hpos_old_or with h1 | hc0
    · omega
    · have hemp : C.toSimpleGraph.edgeFinset.erase e₀ = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.card_erase_le.trans (by omega)))
      rw [hemp, Finset.card_empty] at hc
      omega
  have hcard_ub : C'.toSimpleGraph.edgeFinset.card ≤ degreeSequenceSum δ / 2 := by
    have h2 := C'.card_edgeFinset_toSimpleGraph_le
    omega
  refine ⟨?_, hvalid, hpartner_and_u1w1.1⟩
  rw [Configuration.erasedEdgeLoss_def, Configuration.erasedEdgeLoss_def]
  change degreeSequenceSum δ / 2 - C'.toSimpleGraph.edgeFinset.card <
    degreeSequenceSum δ / 2 - C.toSimpleGraph.edgeFinset.card
  omega

private lemma card_selfLoop_stubs_le_two_mul_loss {V : Type*} [Fintype V] [DecidableEq V]
    {δ : V → ℕ} (C : Configuration δ) :
    #(Finset.univ.filter fun x : Stub δ ↦ (C x).1 = x.1) ≤ 2 * C.erasedEdgeLoss := by
  have heven : Even (degreeSequenceSum δ) := by
    rw [← card_stub]
    exact FixedPointFreeInvolution.even_card C
  obtain ⟨m, hm⟩ := heven
  have hm2 : degreeSequenceSum δ = 2 * m := by omega
  let loops := (Finset.univ : Finset (Stub δ)).filter fun x ↦ (C x).1 = x.1
  let nonloops := (Finset.univ : Finset (Stub δ)).filter fun x ↦ (C x).1 ≠ x.1
  have hpart : loops.card + nonloops.card = 2 * m := by
    have h := (Finset.univ : Finset (Stub δ)).card_filter_add_card_filter_not
      (fun x : Stub δ ↦ (C x).1 = x.1)
    rwa [Finset.card_univ, card_stub, hm2] at h
  have hnonloop_ge : 2 * C.toSimpleGraph.edgeFinset.card ≤ nonloops.card := by
    rw [← C.toSimpleGraph.sum_degrees_eq_twice_card_edges]
    have hfib : nonloops = Finset.univ.biUnion (fun v : V ↦
        (Finset.univ.filter fun s : Fin (δ v) ↦ (C ⟨v, s⟩).1 ≠ v).map
          ⟨fun s ↦ ⟨v, s⟩, fun _ _ h ↦ by cases h; rfl⟩) := by
      ext ⟨v, s⟩
      simp only [nonloops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro hne; exact ⟨v, s, hne, rfl⟩
      · rintro ⟨v', s', hne, heq⟩; cases heq; exact hne
    rw [hfib, Finset.card_biUnion]
    · refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [Finset.card_map, ← C.toSimpleGraph.card_neighborFinset_eq_degree]
      have hsub : C.toSimpleGraph.neighborFinset v ⊆
          (Finset.univ.filter fun s : Fin (δ v) ↦ (C ⟨v, s⟩).1 ≠ v).image
            (fun s ↦ (C ⟨v, s⟩).1) := by
        intro w hw
        obtain ⟨hvw, s, hs⟩ := (Configuration.toSimpleGraph_adj C v w).mp
          ((C.toSimpleGraph.mem_neighborFinset v w).mp hw)
        exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_univ s, hs.symm ▸ hvw.symm⟩, hs⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx₂
      exact (congrArg Sigma.fst heq).symm
  have hdiv : degreeSequenceSum δ / 2 = m := by omega
  dsimp only [loops, nonloops] at hpart hnonloop_ge
  rw [Configuration.erasedEdgeLoss_def, hdiv]
  omega

private def validSwitchPartners {d n : ℕ}
    (C : Configuration (constDeg (Fin n) d)) (x₁ : Stub (constDeg (Fin n) d)) :
    Finset (Stub (constDeg (Fin n) d)) :=
  Finset.univ.filter fun x₂ ↦
    (C x₂).1 ≠ x₂.1 ∧ x₂.1 ∉ forbiddenVertices C x₁ ∧ (C x₂).1 ∉ forbiddenVertices C x₁

private lemma exists_lostStub_validSwitchPartners_ge {d n ℓ : ℕ} (hd : 1 ≤ d)
    (hn : 32 * d + 10 ≤ n) (hℓ_pos : 1 ≤ ℓ) (hℓ_ub : ℓ ≤ 6 * d ^ 2)
    (C : Configuration (constDeg (Fin n) d)) (hC_eq : C.erasedEdgeLoss = ℓ) :
    ∃ x₁ : Stub (constDeg (Fin n) d),
      C.isLostStub x₁ ∧ d * n ≤ 2 * (validSwitchPartners C x₁).card := by
  let dv := constDeg (Fin n) d
  have hlost_ne : (Finset.univ.filter fun x : Stub dv ↦ C.isLostStub x).Nonempty := by
    have h2 : 2 * ℓ ≤ #(Finset.univ.filter fun x : Stub dv ↦ C.isLostStub x) := by
      rw [← hC_eq]; exact C.two_mul_erasedEdgeLoss_le_card_isLostStub
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := hlost_ne
  refine ⟨x₁, (Finset.mem_filter.mp hx₁).2, ?_⟩
  let F := forbiddenVertices C x₁
  have hF_card : F.card ≤ 2 * d + 2 := by
    have hc1 : ({x₁.1, (C x₁).1} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hc2 : (C.toSimpleGraph.neighborFinset x₁.1).card ≤ d := by
      rw [C.toSimpleGraph.card_neighborFinset_eq_degree]
      exact C.degree_toSimpleGraph_le x₁.1
    have hc3 : (C.toSimpleGraph.neighborFinset (C x₁).1).card ≤ d := by
      rw [C.toSimpleGraph.card_neighborFinset_eq_degree]
      exact C.degree_toSimpleGraph_le (C x₁).1
    calc F.card
        ≤ ({x₁.1, (C x₁).1} ∪ C.toSimpleGraph.neighborFinset x₁.1).card +
            (C.toSimpleGraph.neighborFinset (C x₁).1).card := Finset.card_union_le _ _
      _ ≤ ({x₁.1, (C x₁).1} : Finset (Fin n)).card +
            (C.toSimpleGraph.neighborFinset x₁.1).card +
            (C.toSimpleGraph.neighborFinset (C x₁).1).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + d + d := by omega
      _ = 2 * d + 2 := by omega
  let bad1 := (Finset.univ : Finset (Stub dv)).filter fun x ↦ (C x).1 = x.1
  let bad2 := (Finset.univ : Finset (Stub dv)).filter fun x ↦ x.1 ∈ F
  let bad3 := (Finset.univ : Finset (Stub dv)).filter fun x ↦ (C x).1 ∈ F
  have hbad1 : bad1.card ≤ 12 * d ^ 2 := by
    have hl := card_selfLoop_stubs_le_two_mul_loss C
    dsimp only [bad1]
    rw [hC_eq] at hl; omega
  have hbad2 : bad2.card ≤ d * (2 * d + 2) := by
    rw [card_filter_stub_fst_mem dv F]
    calc ∑ v ∈ F, dv v = F.card * d := by simp [dv, constDeg_def]
      _ ≤ (2 * d + 2) * d := Nat.mul_le_mul_right d hF_card
      _ = d * (2 * d + 2) := Nat.mul_comm _ _
  have hbad3 : bad3.card ≤ d * (2 * d + 2) := by
    have hbij : bad3.card = bad2.card :=
      Finset.card_bij (fun x _ ↦ C x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ C.injective h)
        (fun y hy ↦ ⟨C y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [C.apply_apply]; exact (Finset.mem_filter.mp hy).2⟩, C.apply_apply y⟩)
    rw [hbij]; exact hbad2
  have hcompl_sub : (validSwitchPartners C x₁)ᶜ ⊆ bad1 ∪ bad2 ∪ bad3 := by
    intro x hx
    simp only [validSwitchPartners, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, not_and_or, Classical.not_not] at hx
    simp only [bad1, bad2, bad3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have hbad_tot : (validSwitchPartners C x₁)ᶜ.card ≤ 16 * d ^ 2 + 4 * d := by
    calc (validSwitchPartners C x₁)ᶜ.card
        ≤ (bad1 ∪ bad2 ∪ bad3).card := Finset.card_le_card hcompl_sub
      _ ≤ (bad1 ∪ bad2).card + bad3.card := Finset.card_union_le _ _
      _ ≤ bad1.card + bad2.card + bad3.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 12 * d ^ 2 + d * (2 * d + 2) + d * (2 * d + 2) := by omega
      _ = 16 * d ^ 2 + 4 * d := by ring
  have htot_stub : (validSwitchPartners C x₁).card + (validSwitchPartners C x₁)ᶜ.card = d * n := by
    rw [Finset.card_add_card_compl, card_stub, degreeSequenceSum_constDeg, Fintype.card_fin]
  have hdn_ge : 32 * d ^ 2 + 10 * d ≤ d * n := by
    calc 32 * d ^ 2 + 10 * d = d * (32 * d + 10) := by ring
      _ ≤ d * n := Nat.mul_le_mul_left d hn
  omega

private lemma card_level_erasedEdgeLoss_le {d n ℓ : ℕ} (hd : 1 ≤ d)
    (hn : 32 * d + 10 ≤ n) (hℓ_pos : 1 ≤ ℓ) (hℓ_ub : ℓ ≤ 6 * d ^ 2) :
    #(Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦ C.erasedEdgeLoss = ℓ) ≤
      2 * d * (d + 1) *
        #(Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦
          C.erasedEdgeLoss < ℓ) := by
  let dv := constDeg (Fin n) d
  let B_eq := (Finset.univ : Finset (Configuration dv)).filter fun C ↦ C.erasedEdgeLoss = ℓ
  let B_lt := (Finset.univ : Finset (Configuration dv)).filter fun C ↦ C.erasedEdgeLoss < ℓ
  have hchoose_x1 : ∀ C ∈ B_eq,
      ∃ x₁ : Stub dv, C.isLostStub x₁ ∧ d * n ≤ 2 * (validSwitchPartners C x₁).card :=
    fun C hC ↦ exists_lostStub_validSwitchPartners_ge hd hn hℓ_pos hℓ_ub C
      (Finset.mem_filter.mp hC).2
  -- Canonical lost stub choice for each C ∈ B_eq:
  let pickX1 (C : Configuration dv) : Stub dv :=
    if h : C ∈ B_eq then (hchoose_x1 C h).choose else ⟨⟨0, by omega⟩, ⟨0, hd⟩⟩
  let pairsFwd : Finset (Configuration dv × Stub dv) :=
    B_eq.biUnion fun C ↦ (validSwitchPartners C (pickX1 C)).map
      ⟨fun x₂ ↦ (C, x₂), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hfwd_lb : d * n * B_eq.card ≤ 2 * pairsFwd.card := by
    have hcard_p : pairsFwd.card = ∑ C ∈ B_eq, (validSwitchPartners C (pickX1 C)).card := by
      rw [ Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun C _ ↦ Finset.card_map _
      · intro C₁ _ C₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁
        obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hp₂
        exact (Prod.mk.inj heq).1.symm
    rw [hcard_p, Finset.mul_sum]
    calc d * n * B_eq.card
        = ∑ _C ∈ B_eq, d * n := by simp [mul_comm]
      _ ≤ ∑ C ∈ B_eq, 2 * (validSwitchPartners C (pickX1 C)).card := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          have hp : pickX1 C = (hchoose_x1 C hC).choose := by simp [pickX1, hC]
          rw [hp]
          exact (hchoose_x1 C hC).choose_spec.2
  -- Map each (C, x₂) ∈ pairsFwd injectively into targets:
  let targetSet : Finset (Configuration dv × Stub dv × Stub dv) :=
    B_lt.biUnion fun C' ↦
      (Finset.univ : Finset (Stub dv)).biUnion fun x₁ ↦
        ((insert x₁.1 ((Finset.univ : Finset (Fin d)).image fun s ↦ (C' ⟨x₁.1, s⟩).1)).biUnion
          fun w ↦ (Finset.univ : Finset (Fin d)).map
            ⟨fun t ↦ (C', x₁, (⟨w, t⟩ : Stub dv)),
              fun t₁ t₂ h ↦ eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2⟩)
  have htarget_ub : targetSet.card ≤ B_lt.card * (d * n * (d * (d + 1))) := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ C' ∈ B_lt, _
        ≤ ∑ _C' ∈ B_lt, (d * n * (d * (d + 1))) := by
          refine Finset.sum_le_sum fun C' _ ↦ ?_
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ x₁ : Stub dv, _
              ≤ ∑ _x₁ : Stub dv, (d * (d + 1)) := by
                refine Finset.sum_le_sum fun x₁ _ ↦ ?_
                refine Finset.card_biUnion_le.trans ?_
                have hcand : (insert x₁.1 ((Finset.univ : Finset (Fin d)).image
                    fun s ↦ (C' ⟨x₁.1, s⟩).1)).card ≤ d + 1 :=
                  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                    (Finset.card_image_le.trans (by simp [dv])) 1)
                calc ∑ w ∈ _, ((Finset.univ : Finset (Fin d)).map _).card
                    = ∑ _w ∈ _, d := Finset.sum_congr rfl fun _ _ ↦ by simp
                  _ = _ * d := by simp
                  _ ≤ (d + 1) * d := Nat.mul_le_mul_right d hcand
                  _ = d * (d + 1) := Nat.mul_comm _ _
            _ = Fintype.card (Stub dv) * (d * (d + 1)) := by simp
            _ = d * n * (d * (d + 1)) := by
                rw [card_stub, degreeSequenceSum_constDeg, Fintype.card_fin]
      _ = B_lt.card * (d * n * (d * (d + 1))) := by simp
  have hfwd_le_target : pairsFwd.card ≤ targetSet.card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (switchFourStubs p.1 (pickX1 p.1) p.2, pickX1 p.1, p.1 (pickX1 p.1))) ?_ ?_
    · rintro ⟨C, x₂⟩ hp
      obtain ⟨C₀, hC₀, hmem_map⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨x₂', hx₂_val, heq_pair⟩ := Finset.mem_map.mp hmem_map
      obtain ⟨hC_eq0, hx2_eq0⟩ := Prod.mk.inj heq_pair
      subst hC_eq0; subst hx2_eq0
      have hpick : pickX1 C₀ = (hchoose_x1 C₀ hC₀).choose := by simp [pickX1, hC₀]
      have hlost : C₀.isLostStub (pickX1 C₀) := hpick ▸ (hchoose_x1 C₀ hC₀).choose_spec.1
      obtain ⟨hnloop, hx₂_out, hy₂_out⟩ := (Finset.mem_filter.mp hx₂_val).2
      obtain ⟨hloss_lt, _, hw_mem⟩ :=
        switchFourStubs_edge_gain C₀ hlost hnloop hx₂_out hy₂_out
      have hC_eq : C₀.erasedEdgeLoss = ℓ := (Finset.mem_filter.mp hC₀).2
      have hC'_mem : switchFourStubs C₀ (pickX1 C₀) x₂' ∈ B_lt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloss_lt.trans_eq hC_eq⟩
      refine Finset.mem_biUnion.mpr ⟨_, hC'_mem,
        Finset.mem_biUnion.mpr ⟨pickX1 C₀, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨(C₀ (pickX1 C₀)).1, hw_mem,
            Finset.mem_map.mpr ⟨(C₀ (pickX1 C₀)).2, Finset.mem_univ _, ?_⟩⟩⟩⟩
      rfl
    · rintro ⟨C₁, z₁⟩ hp₁ ⟨C₂, z₂⟩ hp₂ himg
      dsimp only at himg
      have hC'_eq := (Prod.mk.inj himg).1
      have hx1_eq := (Prod.mk.inj (Prod.mk.inj himg).2).1
      have hy1_eq := (Prod.mk.inj (Prod.mk.inj himg).2).2
      have hvalid_of : ∀ {C z}, (C, z) ∈ pairsFwd → z ≠ pickX1 C ∧ z ≠ C (pickX1 C) := by
        intro C z hp
        obtain ⟨C₀, hC₀, hmem_map⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨z', hz_val, heq_p⟩ := Finset.mem_map.mp hmem_map
        obtain ⟨hC_eq0, hz_eq0⟩ := Prod.mk.inj heq_p
        subst hC_eq0; subst hz_eq0
        have hpick : pickX1 C₀ = (hchoose_x1 C₀ hC₀).choose := by simp [pickX1, hC₀]
        have hlost : C₀.isLostStub (pickX1 C₀) := hpick ▸ (hchoose_x1 C₀ hC₀).choose_spec.1
        obtain ⟨hnloop, hz_out, hyz_out⟩ := (Finset.mem_filter.mp hz_val).2
        exact (switchFourStubs_edge_gain C₀ hlost hnloop hz_out hyz_out).2.1
      have hv1 := hvalid_of hp₁
      have hv2 := hvalid_of hp₂
      have hC_eq : C₁ = C₂ := by
        have inv1 := switchFourStubs_involutive C₁ hv1
        have inv2 := switchFourStubs_involutive C₂ hv2
        rw [← inv1, ← inv2, hC'_eq, hy1_eq, hx1_eq]
      subst hC_eq
      have hz_eq : z₁ = z₂ := by
        have h1 : switchFourStubs C₁ (pickX1 C₁) z₁ (pickX1 C₁) = z₁ := by
          simp [switchFourStubs_def C₁ hv1]
        have h2 : switchFourStubs C₁ (pickX1 C₁) z₂ (pickX1 C₁) = z₂ := by
          simp [switchFourStubs_def C₁ hv2]
        rw [← h1, ← h2, hC'_eq]
      exact Prod.ext rfl hz_eq
  have hdn_pos : 0 < d * n := Nat.mul_pos hd (by omega)
  have hcomb : d * n * B_eq.card ≤ d * n * (2 * d * (d + 1) * B_lt.card) := by
    calc d * n * B_eq.card
        ≤ 2 * pairsFwd.card := hfwd_lb
      _ ≤ 2 * targetSet.card := Nat.mul_le_mul_left 2 hfwd_le_target
      _ ≤ 2 * (B_lt.card * (d * n * (d * (d + 1)))) := Nat.mul_le_mul_left 2 htarget_ub
      _ = d * n * (2 * d * (d + 1) * B_lt.card) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb hdn_pos

/-- **Uniform Simplicity Probability Lower Bound**: for all $d \ge 1$ and $n \ge 32 d + 10$ with
$2 \mid d n$,
$$\frac{1}{2} \bigl(1 + 2 d(d + 1)\bigr)^{-6 d^2} \;\le\;
  \mathbb{P}_{\mathrm{CM}}(\mathrm{erasedEdgeLoss} = 0).$$ -/
theorem configProb_erasedEdgeLoss_eq_zero_ge {d n : ℕ} (hd : 1 ≤ d)
    (hn : 32 * d + 10 ≤ n) (heven : Even (d * n)) :
    (1 / 2 : ℝ) * (((1 + 2 * d * (d + 1) : ℕ) ^ (6 * d ^ 2) : ℕ) : ℝ)⁻¹ ≤
      configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss = 0) := by
  obtain ⟨c, hc_eq⟩ : ∃ c : ℕ → ℕ, ∀ k : ℕ,
      c k = #(Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦
        C.erasedEdgeLoss ≤ k) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e, he_eq⟩ : ∃ e : ℕ → ℕ, ∀ k : ℕ,
      e k = #(Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦
        C.erasedEdgeLoss = k) := ⟨_, fun _ ↦ rfl⟩
  have hc0 : c 0 = e 0 := by
    rw [hc_eq, he_eq]
    congr 1; ext C; simp
  have hc_succ : ∀ m : ℕ, c (m + 1) = c m + e (m + 1) := fun m ↦ by
    rw [hc_eq, hc_eq, he_eq, ← Finset.card_union_of_disjoint]
    · congr 1; ext C; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · exact Finset.disjoint_left.mpr fun C h₁ h₂ ↦ by
        have := (Finset.mem_filter.mp h₁).2
        have := (Finset.mem_filter.mp h₂).2
        omega
  have he_le : ∀ m : ℕ, m + 1 ≤ 6 * d ^ 2 → e (m + 1) ≤ 2 * d * (d + 1) * c m := fun m hm ↦ by
    rw [he_eq, hc_eq]
    have hlt_eq : (Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦
        C.erasedEdgeLoss < m + 1) =
        (Finset.univ.filter fun C ↦ C.erasedEdgeLoss ≤ m) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    simpa only [hlt_eq] using card_level_erasedEdgeLoss_le hd hn (Nat.succ_pos m) hm
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = 1 + 2 * d * (d + 1) := ⟨_, rfl⟩
  have hstep_sum : ∀ m : ℕ, m ≤ 6 * d ^ 2 → c m ≤ K ^ m * e 0 := by
    intro m
    induction m with
    | zero =>
      intro _; simp [hc0]
    | succ m ih =>
      intro hm
      have h1 := he_le m hm
      calc c (m + 1) = c m + e (m + 1) := hc_succ m
        _ ≤ c m + 2 * d * (d + 1) * c m := Nat.add_le_add_left h1 _
        _ = K * c m := by rw [hK_def]; ring
        _ ≤ K * (K ^ m * e 0) := Nat.mul_le_mul_left K (ih (by omega))
        _ = K ^ (m + 1) * e 0 := by rw [pow_succ', mul_assoc]
  have hprob_half := configProb_erasedEdgeLoss_le_six_sq hd (by omega) heven
  have hcard_le : configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss ≤ 6 * d ^ 2) ≤
      ((K ^ (6 * d ^ 2) : ℕ) : ℝ) *
        configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss = 0) := by
    simp only [configProb_def, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← hc_eq, ← he_eq, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (hstep_sum (6 * d ^ 2) le_rfl)
  have hK_pos : (0 : ℝ) < (K ^ (6 * d ^ 2) : ℕ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  rw [← hK_def, mul_inv_le_iff₀ hK_pos, mul_comm]
  exact hprob_half.trans hcard_le

/-- Nonemptiness of the $d$-regular simple graph space $\Omega_{\mathrm{Fin}\,n, d}$ for all
$d \ge 1$ and $n \ge 32 d + 10$ with $2 \mid d n$. -/
theorem regularGraphFinset_nonempty_of_even {d n : ℕ} (hd : 1 ≤ d)
    (hn : 32 * d + 10 ≤ n) (heven : Even (d * n)) :
    (regularGraphFinset (Fin n) d).Nonempty := by
  have hge := configProb_erasedEdgeLoss_eq_zero_ge hd hn heven
  have hpos_lhs : (0 : ℝ) < (1 / 2 : ℝ) *
      (((1 + 2 * d * (d + 1) : ℕ) ^ (6 * d ^ 2) : ℕ) : ℝ)⁻¹ := by
    have hk : (0 : ℝ) < ((1 + 2 * d * (d + 1) : ℕ) ^ (6 * d ^ 2) : ℕ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by omega))
    positivity
  have hprob_pos : 0 < configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss = 0) :=
    lt_of_lt_of_le hpos_lhs hge
  rw [configProb_def] at hprob_pos
  have hcard_pos : 0 < #(Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦
      C.erasedEdgeLoss = 0) := by
    by_contra h0
    push Not at h0
    have hz : #(Finset.univ.filter fun C : Configuration (constDeg (Fin n) d) ↦
        C.erasedEdgeLoss = 0) = 0 := Nat.eq_zero_of_le_zero h0
    simp [hz] at hprob_pos
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcard_pos
  have hreg := (erasedEdgeLoss_eq_zero_iff_isRegularOfDegree C).mp (Finset.mem_filter.mp hC).2
  exact ⟨C.toSimpleGraph, (mem_regularGraphFinset (Fin n) d).mpr hreg⟩

end SwitchingAndSimplicity

/-! ### 4. Uniform A.A.S. Edge-Isoperimetric Expansion -/

section RandomRegularExpansion

/-- Deterministic conductance-to-isoperimetry transfer on simple configurations: if
$C \in \mathbb{CM}(\mathrm{constDeg}\;V\;d)$ ($|V| \ge 2$) has `erasedEdgeLoss C = 0` and
`HasConductance C ϕ` ($\phi > 0$), then $C.\mathrm{toSimpleGraph}$ is connected and satisfies
$\phi \cdot d \le i(C.\mathrm{toSimpleGraph})$. -/
theorem edgeIsoperimetricNumber_ge_of_hasConductance_of_simple
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {d : ℕ}
    {C : Configuration (constDeg V d)} (hsimple : C.erasedEdgeLoss = 0)
    {ϕ : ℝ} (hϕ : 0 < ϕ) (hcond : HasConductance C ϕ) :
    C.toSimpleGraph.Connected ∧ ϕ * (d : ℝ) ≤ edgeIsoperimetricNumber C.toSimpleGraph := by
  have hconn : C.toSimpleGraph.Connected :=
    connected_of_hasConductance Fintype.one_lt_card hϕ.le hcond
  refine ⟨hconn, ?_⟩
  have hneH : (halfSets V).Nonempty := halfSets_nonempty
  rw [edgeIsoperimetricNumber_def]
  simp only [hneH, ↓reduceDIte]
  refine Finset.le_inf' hneH _ fun A hA ↦ ?_
  obtain ⟨hAne, hAcard⟩ := mem_halfSets.mp hA
  have hvol_eq : stubVolume (constDeg V d) A = d * A.card := by
    simp [stubVolume_def, constDeg_def, mul_comm]
  have h2vol : 2 * stubVolume (constDeg V d) A ≤ degreeSequenceSum (constDeg V d) := by
    rw [hvol_eq, degreeSequenceSum_constDeg]
    calc 2 * (d * A.card) = d * (2 * A.card) := by ring
      _ ≤ d * Fintype.card V := Nat.mul_le_mul_left d hAcard
  have hcut_gt := hcond A hAne h2vol
  have hcut_le := cutStubCount_le_simpleCutCount_add_erasedEdgeLoss C A
  rw [hsimple, add_zero] at hcut_le
  have hbnd_eq : simpleCutCount C.toSimpleGraph A = edgeBoundaryCard C.toSimpleGraph A := rfl
  rw [hbnd_eq] at hcut_le
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
  rw [le_div_iff₀ hApos]
  have hcut_real : (cutStubCount C A : ℝ) ≤ (edgeBoundaryCard C.toSimpleGraph A : ℝ) :=
    Nat.cast_le.mpr hcut_le
  rw [hvol_eq, Nat.cast_mul] at hcut_gt
  linarith

/-- **Uniform A.A.S. Edge-Isoperimetric Expansion of Random $d$-Regular Simple Graphs**:
for every $d \ge 3$ and every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for
all $n \ge N_0$ with $2 \mid d n$, $\Omega_{\mathrm{Fin}\,n, d}$ is nonempty and
$$1 - \varepsilon \;\le\;
  \mathbb{P}_{\mathrm{Fin}\,n, d}\bigl(\{G : G.\mathrm{Connected} \land
    (d : \mathbb{R}) / 100 \le i(G)\}\bigr).$$ -/
theorem uniformRegularMeasure_edgeIsoperimetricNumber_tendsto_one
    {d : ℕ} (hd : 3 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, Even (d * n) →
      (regularGraphFinset (Fin n) d).Nonempty ∧
        1 - ε ≤ (uniformRegularMeasure (Fin n) d).real
          {G : SimpleGraph (Fin n) |
            G.Connected ∧
              (d : ℝ) / 100 ≤ @edgeIsoperimetricNumber _ _ _ G (Classical.decRel G.Adj)} := by
  intro ε hε
  obtain ⟨c_d, hc_pos, hc_bound⟩ : ∃ c_d : ℝ, 0 < c_d ∧
      ∀ n ≥ 32 * d + 10, Even (d * n) →
        c_d ≤ configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss = 0) :=
    ⟨(1 / 2 : ℝ) * (((1 + 2 * d * (d + 1) : ℕ) ^ (6 * d ^ 2) : ℕ) : ℝ)⁻¹,
      by
        have hk : (0 : ℝ) < ((1 + 2 * d * (d + 1) : ℕ) ^ (6 * d ^ 2) : ℕ) :=
          Nat.cast_pos.mpr (Nat.pow_pos (by omega))
        positivity,
      fun n hn heven ↦ configProb_erasedEdgeLoss_eq_zero_ge (by omega) hn heven⟩
  obtain ⟨N₁, hN₁⟩ := configProb_hasConductance_tendsto_one (ε * c_d) (mul_pos hε hc_pos)
  refine ⟨max N₁ (32 * d + 10), fun n hn heven ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 32 * d + 10 ≤ n := (le_max_right _ _).trans hn
  have hΩ_ne : (regularGraphFinset (Fin n) d).Nonempty :=
    regularGraphFinset_nonempty_of_even (by omega) hn2 heven
  refine ⟨hΩ_ne, ?_⟩
  let _instProb : IsProbabilityMeasure (uniformRegularMeasure (Fin n) d) :=
    isProbabilityMeasure_uniformRegularMeasure (Fin n) d hΩ_ne
  let _instNt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let E : Set (SimpleGraph (Fin n)) :=
    {G | G.Connected ∧
      (d : ℝ) / 100 ≤ @edgeIsoperimetricNumber _ _ _ G (Classical.decRel G.Adj)}
  let _instDecEc : DecidablePred (· ∈ Eᶜ) := Classical.decPred _
  let _instDecHC : DecidablePred (fun C : Configuration (constDeg (Fin n) d) ↦
      HasConductance C (1 / 100 : ℝ)) := Classical.decPred _
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hc_le : c_d ≤ configProb (constDeg (Fin n) d) (fun C ↦ C.erasedEdgeLoss = 0) :=
    hc_bound n hn2 heven
  have hcond_ge0 := hN₁ n hn1 (constDeg (Fin n) d) (fun _ ↦ hd)
    (by rw [degreeSequenceSum_constDeg, Fintype.card_fin]; exact heven)
  have hcond_ge : 1 - ε * c_d ≤
      configProb (constDeg (Fin n) d) (fun C ↦ HasConductance C (1 / 100 : ℝ)) := by
    refine hcond_ge0.trans_eq ?_
    simp only [configProb_def, conductanceEps_def]
    congr 2
  have hbad_cm : configProb (constDeg (Fin n) d)
      (fun C ↦ C.erasedEdgeLoss = 0 ∧ C.toSimpleGraph ∈ Eᶜ) ≤ ε * c_d := by
    have hsub : configProb (constDeg (Fin n) d)
        (fun C ↦ C.erasedEdgeLoss = 0 ∧ C.toSimpleGraph ∈ Eᶜ) ≤
        configProb (constDeg (Fin n) d) (fun C ↦ ¬HasConductance C (1 / 100 : ℝ)) := by
      refine configProb_mono fun C ⟨hsimp, hnotE⟩ hhc ↦ hnotE ?_
      have ⟨hconn, hiso⟩ := edgeIsoperimetricNumber_ge_of_hasConductance_of_simple
        hsimp (by norm_num : (0 : ℝ) < 1 / 100) hhc
      refine ⟨hconn, ?_⟩
      convert (show (d : ℝ) / 100 ≤ edgeIsoperimetricNumber C.toSimpleGraph by linarith) using 2
    have hcomp_c : configProb (constDeg (Fin n) d) (fun C ↦ HasConductance C (1 / 100 : ℝ)) +
        configProb (constDeg (Fin n) d) (fun C ↦ ¬HasConductance C (1 / 100 : ℝ)) = 1 := by
      have _hneC : Nonempty (Configuration (constDeg (Fin n) d)) :=
        Configuration.nonempty_of_even
          (by rw [degreeSequenceSum_constDeg, Fintype.card_fin]; exact heven)
      have hcpos : (0 : ℝ) < Fintype.card (Configuration (constDeg (Fin n) d)) :=
        Nat.cast_pos.mpr Fintype.card_pos
      simp only [configProb_def, ← add_div]
      rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        div_self (ne_of_gt hcpos)]
    linarith
  have hmul_eq := uniformRegularMeasure_real_mul_configProb_eq d Eᶜ
  have hcompl_le : (uniformRegularMeasure (Fin n) d).real Eᶜ ≤ ε := by
    have h1 : (uniformRegularMeasure (Fin n) d).real Eᶜ * c_d ≤ ε * c_d :=
      (mul_le_mul_of_nonneg_left hc_le measureReal_nonneg).trans (hmul_eq.trans_le hbad_cm)
    exact le_of_mul_le_mul_right h1 hc_pos
  have hprob_add : (uniformRegularMeasure (Fin n) d).real E +
      (uniformRegularMeasure (Fin n) d).real Eᶜ = 1 := by
    rw [measureReal_compl hE_meas]
    have huniv1 : (uniformRegularMeasure (Fin n) d).real Set.univ = 1 := by simp [measureReal_def]
    rw [huniv1]
    ring
  linarith

end RandomRegularExpansion

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on `Fin 4` with $d = 3$: $K_4 \in \Omega_{\mathrm{Fin}\,4, 3}$,
so $\Omega_{\mathrm{Fin}\,4, 3}$ is nonempty and `uniformRegularMeasure (Fin 4) 3` is a probability
measure. -/
private theorem witness_randomRegular_switching_fin_four :
    (⊤ : SimpleGraph (Fin 4)) ∈ regularGraphFinset (Fin 4) 3 ∧
      (regularGraphFinset (Fin 4) 3).Nonempty := by
  have hmem : (⊤ : SimpleGraph (Fin 4)) ∈ regularGraphFinset (Fin 4) 3 := by
    rw [mem_regularGraphFinset]
    intro v
    fin_cases v <;> decide
  exact ⟨hmem, ⟨⊤, hmem⟩⟩

end Witness

end PaperLib.SimpleGraph
