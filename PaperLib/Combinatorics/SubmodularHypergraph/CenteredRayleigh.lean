/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SubmodularHypergraph.CheegerInequalities

/-!
# Centered Rayleigh Quotient, Second-Eigenvalue Variational Identity, and Threshold Rounding

This module develops the shift-invariant centered `ℓ_{p,μ}` norm-power functional
`Z_{p,μ}(x) = inf_{c ∈ ℝ} ‖x - c 1‖_{p,μ}^p`, the centered Rayleigh quotient
`R_p^c(x) = Q_p(x) / Z_{p,μ}(x)`, the exact variational characterization
`inf_{x nonconstant} R_p^c(x) = λ_2^{(p)}` (`1 ≤ p`) and `λ_2^{(1)} = h_2`, and the optimal
sweep-cut conductance rounding bound `c(x) ≤ p * τ ^ ((p - 1) / p) * R_p^c(x) ^ (1 / p)` for
every nonconstant vector `x : V → ℝ` (`1 ≤ p`).

## Main declarations

* `SubmodularHypergraph.centeredNormPowAt`: shifted norm power `Z_{p,μ}(x, c) = ‖x - c 1‖_{p,μ}^p`.
* `SubmodularHypergraph.centeredNormPow`: centered norm power
  `Z_{p,μ}(x) = inf_{c ∈ ℝ} Z_{p,μ}(x, c)`.
* `SubmodularHypergraph.centeredRayleigh`: centered Rayleigh quotient `Q_p(x) / Z_{p,μ}(x)`.
* `SubmodularHypergraph.exists_isMinOn_centeredNormPowAt`: attainment of `Z_{p,μ}(x)` by an optimal
  shift `c_* ∈ ℝ` for `0 < p` and `[Nonempty V]`.
* `SubmodularHypergraph.centeredRayleigh_smul_add_const`: scale and constant-shift invariance
  `G.centeredRayleigh p (fun v ↦ a * x v + b) = G.centeredRayleigh p x` (`a ≠ 0`, `0 < p`).
* `SubmodularHypergraph.balVol` and
  `SubmodularHypergraph.lovaszExtension_balVol_eq_centeredNormPow_one`: exact identity between
  `Z_{1,μ}(x)` and the Lovász extension of `S ↦ min (G.vol S) (G.vol Sᶜ)`.
* `SubmodularHypergraph.sInf_centeredRayleigh_eq_minimaxEigenvalue_two`: variational identity
  `sInf (G.centeredRayleigh p '' {x : V → ℝ | ¬∃ c : ℝ, x = fun _ ↦ c}) = G.minimaxEigenvalue p 2`
  for all `1 ≤ p` and `[Nontrivial V]`.
* `SubmodularHypergraph.minimaxEigenvalue_one_two_eq_cheegerConstant_two` and
  `SubmodularHypergraph.sInf_centeredRayleigh_one_eq_cheegerConstant_two`: exact `1`-Laplacian
  Cheeger identities `G.minimaxEigenvalue 1 2 = G.cheegerConstant 2` and
  `inf_{x nonconstant} R_1^c(x) = h_2`.
* `SubmodularHypergraph.thresholdSet` and `SubmodularHypergraph.optThresholdConductance`: sweep-cut
  threshold set `{v | θ < x v}` and optimal threshold conductance `c(x)`.
* `SubmodularHypergraph.optThresholdConductance_le_centeredRayleigh` and
  `SubmodularHypergraph.optThresholdConductance_le_of_isMinOn_zero`: sweep-cut conductance rounding
  theorem `c(x) ≤ p * G.maxDegRatio ^ ((p - 1) / p) * (G.centeredRayleigh p x) ^ (1 / p)` for
  all nonconstant `x : V → ℝ` and `1 ≤ p`.
-/

public section

open TauCeti
open scoped BigOperators Finset InnerProductSpace

namespace SubmodularHypergraph

section CenteredFunctional

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Shifted weighted `ℓ_{p,μ}^p` functional `Z_{p,μ}(x, c) = ‖x - c 1‖_{p,μ}^p`. -/
@[expose] noncomputable def centeredNormPowAt (p : ℝ) (x : V → ℝ) (c : ℝ) : ℝ :=
  G.lpMuNormPow p (fun v ↦ x v - c)

/-- Definitional unfolding of `centeredNormPowAt`. -/
theorem centeredNormPowAt_def (p : ℝ) (x : V → ℝ) (c : ℝ) :
    G.centeredNormPowAt p x c = G.lpMuNormPow p (fun v ↦ x v - c) := rfl

/-- Centered weighted `ℓ_{p,μ}^p` functional `Z_{p,μ}(x) = inf_{c ∈ ℝ} Z_{p,μ}(x, c)`. -/
@[expose] noncomputable def centeredNormPow (p : ℝ) (x : V → ℝ) : ℝ :=
  sInf (Set.range (G.centeredNormPowAt p x))

/-- Definitional unfolding of `centeredNormPow`. -/
theorem centeredNormPow_def (p : ℝ) (x : V → ℝ) :
    G.centeredNormPow p x = sInf (Set.range (G.centeredNormPowAt p x)) := rfl

/-- Centered Rayleigh quotient `R_p^c(x) = G.pDirichlet p x / G.centeredNormPow p x`. -/
@[expose] noncomputable def centeredRayleigh (p : ℝ) (x : V → ℝ) : ℝ :=
  G.pDirichlet p x / G.centeredNormPow p x

/-- Definitional unfolding of `centeredRayleigh`. -/
theorem centeredRayleigh_def (p : ℝ) (x : V → ℝ) :
    G.centeredRayleigh p x = G.pDirichlet p x / G.centeredNormPow p x := rfl

/-- Nonnegativity of `G.centeredNormPowAt p x c`. -/
theorem centeredNormPowAt_nonneg (p : ℝ) (x : V → ℝ) (c : ℝ) :
    0 ≤ G.centeredNormPowAt p x c :=
  G.lpMuNormPow_nonneg p _

/-- Pointwise upper bound `G.centeredNormPow p x ≤ G.centeredNormPowAt p x c` for all `c : ℝ`. -/
theorem centeredNormPow_le_at (p : ℝ) (x : V → ℝ) (c : ℝ) :
    G.centeredNormPow p x ≤ G.centeredNormPowAt p x c := by
  rw [centeredNormPow_def]
  exact csInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact G.centeredNormPowAt_nonneg p x d⟩ ⟨c, rfl⟩

/-- Nonnegativity of `G.centeredNormPow p x`. -/
theorem centeredNormPow_nonneg (p : ℝ) (x : V → ℝ) :
    0 ≤ G.centeredNormPow p x := by
  rw [centeredNormPow_def]
  exact le_csInf ⟨G.centeredNormPowAt p x 0, ⟨0, rfl⟩⟩ (by
    rintro _ ⟨c, rfl⟩; exact G.centeredNormPowAt_nonneg p x c)

/-- Nonnegativity of `G.centeredRayleigh p x`. -/
theorem centeredRayleigh_nonneg (p : ℝ) (x : V → ℝ) :
    0 ≤ G.centeredRayleigh p x :=
  div_nonneg (G.pDirichlet_nonneg p x) (G.centeredNormPow_nonneg p x)

/-- Upper bound `G.centeredNormPow p x ≤ G.lpMuNormPow p x` obtained from `c = 0`. -/
theorem centeredNormPow_le_lpMuNormPow (p : ℝ) (x : V → ℝ) :
    G.centeredNormPow p x ≤ G.lpMuNormPow p x := by
  simpa [centeredNormPowAt_def] using G.centeredNormPow_le_at p x 0

/-- Coercive attainment of `G.centeredNormPow p x` by a global minimizer `c_* : ℝ` (`0 < p`,
`[Nonempty V]`). -/
theorem exists_isMinOn_centeredNormPowAt [Nonempty V] {p : ℝ} (hp : 0 < p) (x : V → ℝ) :
    ∃ c : ℝ, IsMinOn (G.centeredNormPowAt p x) Set.univ c ∧
      G.centeredNormPowAt p x c = G.centeredNormPow p x := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₀ := x v₀
  let y₀ := G.centeredNormPowAt p x c₀
  have hy₀_nn : 0 ≤ y₀ := G.centeredNormPowAt_nonneg p x c₀
  have hmu_pos : 0 < G.mu v₀ := G.mu_pos v₀
  let B : ℝ := (y₀ / G.mu v₀ + 1) ^ (1 / p)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  let R : ℝ := |c₀| + B
  have hcont : Continuous (G.centeredNormPowAt p x) := by
    have hshift : Continuous (fun c : ℝ ↦ fun v : V ↦ x v - c) :=
      continuous_pi fun v ↦ continuous_const.sub continuous_id
    exact (G.continuous_lpMuNormPow hp).comp hshift
  have hc₀_mem : c₀ ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩ <;> dsimp [R] <;> linarith [neg_abs_le c₀, le_abs_self c₀]
  obtain ⟨c_star, hc_mem, hc_min_box⟩ :=
    isCompact_Icc.exists_isMinOn ⟨c₀, hc₀_mem⟩ hcont.continuousOn
  have hc_le_y₀ : G.centeredNormPowAt p x c_star ≤ y₀ := hc_min_box hc₀_mem
  have hc_min : IsMinOn (G.centeredNormPowAt p x) Set.univ c_star := by
    intro c _
    by_cases hc : c ∈ Set.Icc (-R) R
    · exact hc_min_box hc
    · have habs_gt : R < |c| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
        rcases hc with hlt | hgt
        · linarith [neg_le_abs c]
        · exact hgt.trans_le (le_abs_self c)
      have hdiff_gt : B < |x v₀ - c| := by
        have htri : |c| - |x v₀| ≤ |x v₀ - c| := by
          have := abs_sub_abs_le_abs_sub c (x v₀)
          rwa [abs_sub_comm] at this
        dsimp [R, c₀] at habs_gt
        linarith
      have hpow_gt : y₀ / G.mu v₀ + 1 < |x v₀ - c| ^ p := by
        have hr := Real.rpow_lt_rpow hB_pos.le hdiff_gt hp
        dsimp [B] at hr
        rwa [← Real.rpow_mul (by positivity : 0 ≤ y₀ / G.mu v₀ + 1),
          one_div_mul_cancel hp.ne', Real.rpow_one] at hr
      have hv₀_le : G.mu v₀ * |x v₀ - c| ^ p ≤ G.centeredNormPowAt p x c := by
        rw [centeredNormPowAt_def, lpMuNormPow_def]
        exact Finset.single_le_sum (f := fun v ↦ G.mu v * |x v - c| ^ p)
          (fun v _ ↦ mul_nonneg (G.mu_nonneg v) (Real.rpow_nonneg (abs_nonneg _) p))
          (Finset.mem_univ v₀)
      have hgt_y₀ : y₀ < G.mu v₀ * |x v₀ - c| ^ p := by
        have hm := mul_lt_mul_of_pos_left hpow_gt hmu_pos
        have heq : G.mu v₀ * (y₀ / G.mu v₀ + 1) = y₀ + G.mu v₀ := by field_simp
        linarith
      exact (hc_le_y₀.trans_lt (hgt_y₀.trans_le hv₀_le)).le
  refine ⟨c_star, hc_min, le_antisymm ?_ (G.centeredNormPow_le_at p x c_star)⟩
  rw [centeredNormPow_def]
  exact le_csInf ⟨G.centeredNormPowAt p x c_star, ⟨c_star, rfl⟩⟩ (by
    rintro _ ⟨c, rfl⟩; exact hc_min (Set.mem_univ c))

/-- If `IsMinOn (G.centeredNormPowAt p x) Set.univ c`, then
`G.centeredNormPowAt p x c = G.centeredNormPow p x`. -/
theorem centeredNormPowAt_eq_of_isMinOn {p : ℝ} {x : V → ℝ} {c : ℝ}
    (hmin : IsMinOn (G.centeredNormPowAt p x) Set.univ c) :
    G.centeredNormPowAt p x c = G.centeredNormPow p x := by
  apply le_antisymm _ (G.centeredNormPow_le_at p x c)
  rw [centeredNormPow_def]
  exact le_csInf ⟨G.centeredNormPowAt p x c, ⟨c, rfl⟩⟩ (by
    rintro _ ⟨d, rfl⟩; exact hmin (Set.mem_univ d))

/-- If `0 ∈ argmin_{c ∈ ℝ} Z_{p,μ}(x, c)`, then `G.centeredRayleigh p x = G.pRayleigh p x`. -/
theorem centeredRayleigh_eq_pRayleigh_of_isMinOn_zero {p : ℝ} {x : V → ℝ}
    (hmin : IsMinOn (G.centeredNormPowAt p x) Set.univ 0) :
    G.centeredRayleigh p x = G.pRayleigh p x := by
  rw [centeredRayleigh_def, pRayleigh_def, ← G.centeredNormPowAt_eq_of_isMinOn hmin,
    centeredNormPowAt_def]
  simp

/-- Characterization `G.centeredNormPow p x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c` (`0 < p`,
`[Nonempty V]`). -/
theorem centeredNormPow_eq_zero_iff_exists_const [Nonempty V] {p : ℝ} (hp : 0 < p) {x : V → ℝ} :
    G.centeredNormPow p x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  constructor
  · intro h0
    obtain ⟨c, _, hc_eq⟩ := G.exists_isMinOn_centeredNormPowAt hp x
    rw [h0, centeredNormPowAt_def, G.lpMuNormPow_eq_zero_iff hp] at hc_eq
    exact ⟨c, funext fun v ↦ sub_eq_zero.mp (congrFun hc_eq v)⟩
  · rintro ⟨c, rfl⟩
    apply le_antisymm _ (G.centeredNormPow_nonneg p _)
    refine (G.centeredNormPow_le_at p _ c).trans ?_
    simp [centeredNormPowAt_def, lpMuNormPow_def, Real.zero_rpow hp.ne']

/-- Strict positivity `0 < G.centeredNormPow p x` for every nonconstant vector `x : V → ℝ`
(`0 < p`). -/
theorem centeredNormPow_pos_of_not_const {p : ℝ} (hp : 0 < p) {x : V → ℝ}
    (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    0 < G.centeredNormPow p x := by
  have hne : Nonempty V := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    exact hnc ⟨0, funext fun v ↦ hem.elim v⟩
  exact lt_of_le_of_ne (G.centeredNormPow_nonneg p x) fun h0 ↦
    hnc ((G.centeredNormPow_eq_zero_iff_exists_const hp).mp h0.symm)

/-- Scale-and-shift identity
`G.centeredNormPow p (fun v ↦ a * x v + b) = |a| ^ p * G.centeredNormPow p x`
for `0 < p` and `[Nonempty V]`. -/
theorem centeredNormPow_smul_add_const [Nonempty V] {p : ℝ} (hp : 0 < p)
    (a b : ℝ) (x : V → ℝ) :
    G.centeredNormPow p (fun v ↦ a * x v + b) = |a| ^ p * G.centeredNormPow p x := by
  by_cases ha : a = 0
  · subst ha
    have hconst : ∃ c : ℝ, (fun v : V ↦ (0 : ℝ) * x v + b) = fun _ ↦ c :=
      ⟨b, funext fun _ ↦ by ring⟩
    rw [(G.centeredNormPow_eq_zero_iff_exists_const hp).mpr hconst, abs_zero,
      Real.zero_rpow hp.ne', zero_mul]
  · obtain ⟨c₁, _, hc₁⟩ := G.exists_isMinOn_centeredNormPowAt hp x
    obtain ⟨c₂, _, hc₂⟩ := G.exists_isMinOn_centeredNormPowAt hp (fun v ↦ a * x v + b)
    apply le_antisymm
    · refine (G.centeredNormPow_le_at p _ (a * c₁ + b)).trans ?_
      rw [← hc₁, centeredNormPowAt_def, centeredNormPowAt_def]
      have heq : (fun v ↦ a * x v + b - (a * c₁ + b)) = a • (fun v ↦ x v - c₁) := by
        ext v; simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, G.lpMuNormPow_smul]
    · have hle := G.centeredNormPow_le_at p x ((c₂ - b) / a)
      have hm := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (abs_nonneg a) p)
      refine hm.trans_eq ?_
      rw [← hc₂, centeredNormPowAt_def, centeredNormPowAt_def, ← G.lpMuNormPow_smul]
      congr 1; ext v; simp [Pi.smul_apply, smul_eq_mul]; field_simp; ring

/-- Scale and constant-shift invariance of `G.centeredRayleigh p` (`0 < p`, `a ≠ 0`). -/
theorem centeredRayleigh_smul_add_const {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) (x : V → ℝ) :
    G.centeredRayleigh p (fun v ↦ a * x v + b) = G.centeredRayleigh p x := by
  by_cases hne : Nonempty V
  · rw [centeredRayleigh_def, centeredRayleigh_def, G.centeredNormPow_smul_add_const hp a b x]
    have hpQ : G.pDirichlet p (fun v ↦ a * x v + b) = |a| ^ p * G.pDirichlet p x := by
      have heq : (fun v ↦ a * x v + b) = (a • x) + fun _ ↦ b := by
        ext v; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq, G.pDirichlet_add_const, G.pDirichlet_smul]
    rw [hpQ, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (abs_pos.mpr ha) p).ne']
  · rw [not_nonempty_iff] at hne
    have h0 : ∀ z : V → ℝ, G.pDirichlet p z = 0 := fun z ↦ by
      rw [pDirichlet_def]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨v, _⟩ := G.nonempty_of_mem_edges he
      exact hne.elim v
    simp [centeredRayleigh_def, h0]

end CenteredFunctional

section VariationalCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Balanced volume set function `G.balVol S = min (G.vol S) (G.vol Sᶜ)`. -/
@[expose] def balVol (S : Finset V) : ℝ :=
  min (G.vol S) (G.vol Sᶜ)

/-- Definitional unfolding of `balVol`. -/
theorem balVol_def (S : Finset V) : G.balVol S = min (G.vol S) (G.vol Sᶜ) := rfl

/-- Empty-set normalization `G.balVol ∅ = 0`. -/
theorem balVol_empty : G.balVol ∅ = 0 := by
  rw [balVol_def, G.vol_empty, min_eq_left (G.vol_nonneg _)]

/-- Full-set vanishing `G.balVol Finset.univ = 0`. -/
theorem balVol_univ : G.balVol Finset.univ = 0 := by
  rw [balVol_def, Finset.compl_univ, G.vol_empty, min_eq_right (G.vol_nonneg _)]

private theorem isMinOn_centeredNormPowAt_one_of_balanced {x : V → ℝ} {m : ℝ}
    (hpos_le : G.vol (posSupport (fun v ↦ x v - m)) ≤ G.vol Finset.univ / 2)
    (hneg_le : G.vol (posSupport (fun v ↦ m - x v)) ≤ G.vol Finset.univ / 2) :
    IsMinOn (G.centeredNormPowAt 1 x) Set.univ m := by
  intro c _
  change G.centeredNormPowAt 1 x m ≤ G.centeredNormPowAt 1 x c
  rw [centeredNormPowAt_def, centeredNormPowAt_def, lpMuNormPow_def, lpMuNormPow_def]
  simp only [Real.rpow_one]
  let d := c - m
  rcases le_or_gt 0 d with hd_nn | hd_neg
  · let P := posSupport (fun v ↦ x v - m)
    have hpt : ∀ v : V, G.mu v * |x v - m| +
        (if v ∈ P then -d * G.mu v else d * G.mu v) ≤ G.mu v * |x v - c| := fun v ↦ by
      have hmu := G.mu_pos v
      by_cases hv : v ∈ P
      · have hpos : 0 < x v - m := by simpa [P, mem_posSupport_iff] using hv
        simp only [hv, ↓reduceIte]
        have habs1 : |x v - m| = x v - m := abs_of_pos hpos
        have habs2 : x v - m - d ≤ |x v - c| := by
          have heq : x v - c = x v - m - d := by dsimp [d]; ring
          rw [heq]; exact le_abs_self _
        nlinarith
      · have hnp : x v - m ≤ 0 := by
          have h := mt (mem_posSupport_iff (fun u ↦ x u - m) v).mpr hv
          linarith
        simp only [hv, ↓reduceIte]
        have habs1 : |x v - m| = -(x v - m) := abs_of_nonpos hnp
        have habs2 : -(x v - m) + d = |x v - c| := by
          have heq : x v - c = x v - m - d := by dsimp [d]; ring
          rw [heq, abs_of_nonpos (by linarith)]; ring
        nlinarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hpt v
    rw [Finset.sum_add_distrib] at hsum_le
    have hbal : 0 ≤ ∑ v : V, (if v ∈ P then -d * G.mu v else d * G.mu v) := by
      rw [← Finset.sum_compl_add_sum P]
      have hs1 : ∑ v ∈ Pᶜ, (if v ∈ P then -d * G.mu v else d * G.mu v) = d * G.vol Pᶜ := by
        rw [vol_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Finset.mem_compl] at hv; simp [hv]
      have hs2 : ∑ v ∈ P, (if v ∈ P then -d * G.mu v else d * G.mu v) = -d * G.vol P := by
        rw [vol_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
      rw [hs1, hs2]
      have hvol_Pc : G.vol P ≤ G.vol Pᶜ := by
        dsimp [P] at *; linarith [G.vol_add_vol_compl P]
      nlinarith
    linarith
  · let N := posSupport (fun v ↦ m - x v)
    have hnd : 0 ≤ -d := by linarith
    have hpt : ∀ v : V, G.mu v * |x v - m| +
        (if v ∈ N then d * G.mu v else -d * G.mu v) ≤ G.mu v * |x v - c| := fun v ↦ by
      have hmu := G.mu_pos v
      by_cases hv : v ∈ N
      · have hneg : x v - m < 0 := by
          have h : 0 < m - x v := by simpa [N, mem_posSupport_iff] using hv
          linarith
        simp only [hv, ↓reduceIte]
        have habs1 : |x v - m| = -(x v - m) := abs_of_neg hneg
        have habs2 : -(x v - m) + d ≤ |x v - c| := by
          have heq : x v - c = x v - m - d := by dsimp [d]; ring
          rw [heq]; have hn := neg_le_abs (x v - m - d); linarith
        nlinarith
      · have hnn : 0 ≤ x v - m := by
          have h := mt (mem_posSupport_iff (fun u ↦ m - x u) v).mpr hv
          linarith
        simp only [hv, ↓reduceIte]
        have habs1 : |x v - m| = x v - m := abs_of_nonneg hnn
        have habs2 : x v - m - d = |x v - c| := by
          have heq : x v - c = x v - m - d := by dsimp [d]; ring
          rw [heq, abs_of_nonneg (by linarith)]
        nlinarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hpt v
    rw [Finset.sum_add_distrib] at hsum_le
    have hbal : 0 ≤ ∑ v : V, (if v ∈ N then d * G.mu v else -d * G.mu v) := by
      rw [← Finset.sum_compl_add_sum N]
      have hs1 : ∑ v ∈ Nᶜ, (if v ∈ N then d * G.mu v else -d * G.mu v) = -d * G.vol Nᶜ := by
        rw [vol_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Finset.mem_compl] at hv; simp [hv]
      have hs2 : ∑ v ∈ N, (if v ∈ N then d * G.mu v else -d * G.mu v) = d * G.vol N := by
        rw [vol_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
      rw [hs1, hs2]
      have hvol_Nc : G.vol N ≤ G.vol Nᶜ := by
        dsimp [N] at *; linarith [G.vol_add_vol_compl N]
      nlinarith
    linarith

private lemma exists_succ_equiv_antitone {W : Type*} [Fintype W] [Nonempty W] (x : W → ℝ) :
    ∃ (n : ℕ) (σ : Fin (n + 1) ≃ W), Fintype.card W = n + 1 ∧ Antitone (x ∘ σ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card W = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone x
  let σ : Fin (n + 1) ≃ W := (finCongr hn.symm).trans σ₀
  exact ⟨n, σ, hn, fun i j hij ↦ hσ₀ (by simpa [σ] using hij)⟩

/-- **Existence of a balanced `μ`-median (`[Nonempty V]`)**: for every `x : V → ℝ`, there exists
`m : ℝ` such that `G.vol (posSupport (fun v ↦ x v - m)) ≤ G.vol Finset.univ / 2`,
`G.vol (posSupport (fun v ↦ m - x v)) ≤ G.vol Finset.univ / 2`, and
`IsMinOn (G.centeredNormPowAt 1 x) Set.univ m`. -/
theorem exists_muMedian_balanced [Nonempty V] (x : V → ℝ) :
    ∃ m : ℝ, G.vol (posSupport (fun v ↦ x v - m)) ≤ G.vol Finset.univ / 2 ∧
      G.vol (posSupport (fun v ↦ m - x v)) ≤ G.vol Finset.univ / 2 ∧
      IsMinOn (G.centeredNormPowAt 1 x) Set.univ m := by
  obtain ⟨n, σ, _, hσ⟩ := exists_succ_equiv_antitone x
  let K : Finset (Fin (n + 1)) := Finset.univ.filter
    (fun k : Fin (n + 1) ↦ G.vol Finset.univ / 2 ≤ G.vol (chainPrefix σ k.succ))
  have hlast_univ : chainPrefix σ (Fin.last n).succ = Finset.univ := by
    ext v
    simp only [mem_chainPrefix_iff, Fin.val_succ, Fin.val_last, Finset.mem_univ, iff_true]
    exact (σ.symm v).isLt
  have hK_ne : K.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hlast_univ]; linarith [G.vol_pos_of_nonempty Finset.univ_nonempty]⟩⟩
  let k_star := K.min' hK_ne
  have hk_mem : k_star ∈ K := Finset.min'_mem K hK_ne
  have hk_vol : G.vol Finset.univ / 2 ≤ G.vol (chainPrefix σ k_star.succ) :=
    (Finset.mem_filter.mp hk_mem).2
  let m := x (σ k_star)
  have hpos_le : G.vol (posSupport (fun v ↦ x v - m)) ≤ G.vol Finset.univ / 2 := by
    by_cases hk0 : k_star.val = 0
    · have hem : posSupport (fun v ↦ x v - m) = ∅ := by
        ext v; simp only [mem_posSupport_iff, sub_pos, Finset.notMem_empty, iff_false, not_lt]
        have hle : k_star ≤ σ.symm v := Fin.le_def.mpr (by rw [hk0]; exact Nat.zero_le _)
        have h := hσ hle
        dsimp only [Function.comp_apply] at h
        rwa [σ.apply_symm_apply] at h
      rw [hem, G.vol_empty]
      exact div_nonneg (G.vol_nonneg _) (by norm_num)
    · let k_prev : Fin (n + 1) := ⟨k_star.val - 1, by omega⟩
      have hk_lt : k_prev < k_star := Fin.lt_def.mpr (by dsimp [k_prev]; omega)
      have hk_notMem : k_prev ∉ K := fun hmem ↦ not_le.mpr hk_lt (Finset.min'_le K k_prev hmem)
      have hprev_lt : G.vol (chainPrefix σ k_prev.succ) < G.vol Finset.univ / 2 := by
        by_contra hge
        exact hk_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
      have hsub : posSupport (fun v ↦ x v - m) ⊆ chainPrefix σ k_prev.succ := fun v hv ↦ by
        rw [mem_posSupport_iff, sub_pos] at hv
        rw [mem_chainPrefix_iff, Fin.val_succ]
        have hlt_idx : σ.symm v < k_star := by
          by_contra hge
          have h := hσ (not_lt.mp hge)
          dsimp only [Function.comp_apply] at h
          rw [σ.apply_symm_apply] at h
          dsimp [m] at hv; linarith
        have hv_lt := Fin.lt_def.mp hlt_idx
        dsimp [k_prev]; omega
      exact (G.vol_mono hsub).trans hprev_lt.le
  have hneg_le : G.vol (posSupport (fun v ↦ m - x v)) ≤ G.vol Finset.univ / 2 := by
    have hsub : posSupport (fun v ↦ m - x v) ⊆ (chainPrefix σ k_star.succ)ᶜ := fun v hv ↦ by
      rw [mem_posSupport_iff, sub_pos] at hv
      rw [Finset.mem_compl, mem_chainPrefix_iff, Fin.val_succ]
      have hgt_idx : k_star < σ.symm v := by
        by_contra hle
        have h := hσ (not_lt.mp hle)
        dsimp only [Function.comp_apply] at h
        rw [σ.apply_symm_apply] at h
        dsimp [m] at hv; linarith
      have hv_gt := Fin.lt_def.mp hgt_idx
      omega
    have hc_le : G.vol (chainPrefix σ k_star.succ)ᶜ ≤ G.vol Finset.univ / 2 := by
      linarith [G.vol_add_vol_compl (chainPrefix σ k_star.succ)]
    exact (G.vol_mono hsub).trans hc_le
  exact ⟨m, hpos_le, hneg_le, G.isMinOn_centeredNormPowAt_one_of_balanced hpos_le hneg_le⟩

private theorem lovaszExtension_vol_eq_sum (z : V → ℝ) :
    lovaszExtension G.vol z = ∑ v : V, G.mu v * z v := by
  have hvol_sub : TauCeti.IsSubmodular G.vol := (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
    simp only [vol_def]; rw [Finset.sum_union_inter]
  obtain ⟨g, hg⟩ := nonempty_lovaszSubdiff G.vol_empty hvol_sub z
  have hg_bp := (mem_lovaszSubdiff_iff_mem_basePolyhedron G.vol_empty hvol_sub).mp hg |>.1
  have hg_eq : ∀ v : V, g v = G.mu v := fun v ↦ by
    apply le_antisymm (by simpa [vol_def] using hg_bp.1 {v})
    have hcompl := hg_bp.1 ({v}ᶜ)
    have h1 : g v + ∑ b ∈ ({v}ᶜ : Finset V), g b = ∑ b : V, g b := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)]
      congr 2; ext b; simp [and_comm]
    have h2 : G.mu v + G.vol ({v}ᶜ) = G.vol Finset.univ := by
      simpa [vol_def] using G.vol_add_vol_compl {v}
    linarith [hg_bp.2]
  rw [← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hg]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hg_eq v, mul_comm]

private theorem fin_sum_succ_sub_castSucc :
    ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
      ∑ j : Fin k, (f j.succ - f j.castSucc) = f (Fin.last k) - f 0
  | 0, _ => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    let g : Fin (k + 1) → ℝ := fun i ↦ f i.castSucc
    have hsum : (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin k, (g i.succ - g i.castSucc) := rfl
    rw [hsum, fin_sum_succ_sub_castSucc k g]
    have h0 : g 0 = f 0 := rfl
    have hl1 : g (Fin.last k) = f (Fin.last k).castSucc := rfl
    have hl2 : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    rw [h0, hl1, hl2]; ring

/-- **Lovász extension identity for `Z_{1,μ}(x)`**: for every `x : V → ℝ`,
`lovaszExtension G.balVol x = G.centeredNormPow 1 x`. -/
theorem lovaszExtension_balVol_eq_centeredNormPow_one (x : V → ℝ) :
    lovaszExtension G.balVol x = G.centeredNormPow 1 x := by
  by_cases hne : Nonempty V
  · obtain ⟨m, hpos_vol, hneg_vol, hmin⟩ := G.exists_muMedian_balanced x
    rw [← G.centeredNormPowAt_eq_of_isMinOn hmin]
    obtain ⟨n, σ, _, hσ⟩ := exists_succ_equiv_antitone x
    let u : V → ℝ := fun v ↦ max (x v - m) 0
    let w : V → ℝ := fun v ↦ max (m - x v) 0
    have hσ_u : Antitone (u ∘ σ) := fun i j hij ↦ max_le_max_right 0 (sub_le_sub_right (hσ hij) m)
    have hσ_nw : Antitone ((-w) ∘ σ) := fun i j hij ↦ by
      dsimp [w, Function.comp_apply]
      exact neg_le_neg (max_le_max_right 0 (sub_le_sub_left (hσ hij) m))
    have hu_last : u (σ (Fin.last n)) = 0 := by
      apply le_antisymm _ (le_max_right _ _)
      by_contra hgt; push Not at hgt
      have hall : posSupport (fun v ↦ x v - m) = Finset.univ := by
        ext v; simp only [mem_posSupport_iff, Finset.mem_univ, iff_true]
        have hle : x (σ (Fin.last n)) ≤ x (σ (σ.symm v)) := hσ (Fin.le_last _)
        rw [σ.apply_symm_apply] at hle
        have hu_pos : 0 < x (σ (Fin.last n)) - m := by
          rcases lt_max_iff.mp hgt with h | h <;> linarith
        linarith
      rw [hall] at hpos_vol
      linarith [G.vol_pos_of_nonempty Finset.univ_nonempty]
    have hw_zero : w (σ 0) = 0 := by
      apply le_antisymm _ (le_max_right _ _)
      by_contra hgt; push Not at hgt
      have hall : posSupport (fun v ↦ m - x v) = Finset.univ := by
        ext v; simp only [mem_posSupport_iff, Finset.mem_univ, iff_true]
        have hle : x (σ (σ.symm v)) ≤ x (σ 0) := hσ (Fin.zero_le _)
        rw [σ.apply_symm_apply] at hle
        have hw_pos : 0 < m - x (σ 0) := by
          rcases lt_max_iff.mp hgt with h | h <;> linarith
        linarith
      rw [hall] at hneg_vol
      linarith [G.vol_pos_of_nonempty Finset.univ_nonempty]
    have hbal_step : ∀ j : Fin n,
        (x (σ j.castSucc) - x (σ j.succ)) * G.balVol (chainPrefix σ j.castSucc.succ) =
          (u (σ j.castSucc) - u (σ j.succ)) * G.vol (chainPrefix σ j.castSucc.succ) +
            (w (σ j.succ) - w (σ j.castSucc)) * G.vol (chainPrefix σ j.castSucc.succ)ᶜ := by
      intro j
      let S := chainPrefix σ j.castSucc.succ
      have hdiff : x (σ j.castSucc) - x (σ j.succ) =
          (u (σ j.castSucc) - u (σ j.succ)) + (w (σ j.succ) - w (σ j.castSucc)) := by
        dsimp [u, w]
        rcases le_total m (x (σ j.castSucc)) with h1 | h1 <;>
          rcases le_total m (x (σ j.succ)) with h2 | h2
        · simp [sub_nonneg.mpr h1, sub_nonneg.mpr h2, sub_nonpos.mpr h1, sub_nonpos.mpr h2]
        · simp [sub_nonneg.mpr h1, sub_nonpos.mpr h2, sub_nonpos.mpr h1, sub_nonneg.mpr h2]
        · have heq1 : x (σ j.castSucc) = m :=
            le_antisymm h1 (h2.trans (hσ (Fin.castSucc_le_succ j)))
          have heq2 : x (σ j.succ) = m :=
            le_antisymm ((hσ (Fin.castSucc_le_succ j)).trans h1) h2
          simp [heq1, heq2]
        · simp [sub_nonpos.mpr h1, sub_nonpos.mpr h2, sub_nonneg.mpr h1, sub_nonneg.mpr h2]
      rw [hdiff, add_mul]
      congr 1
      · rcases eq_or_lt_of_le (hσ_u (Fin.castSucc_le_succ j)) with heq | hlt
        · have heq' : u (σ j.succ) = u (σ j.castSucc) := heq
          simp [heq']
        · have hu_pos : 0 < u (σ j.castSucc) := lt_of_le_of_lt (le_max_right _ _) hlt
          have hxm : m < x (σ j.castSucc) := by
            dsimp [u] at hu_pos; rcases lt_max_iff.mp hu_pos with h | h <;> linarith
          have hS_sub : S ⊆ posSupport (fun v ↦ x v - m) := fun v hv ↦ by
            rw [mem_posSupport_iff, sub_pos]
            rw [mem_chainPrefix_iff, Fin.val_succ, Fin.val_castSucc] at hv
            have hle : x (σ j.castSucc) ≤ x (σ (σ.symm v)) := hσ (Fin.le_def.mpr (by simp; omega))
            rw [σ.apply_symm_apply] at hle; linarith
          have hvS : G.vol S ≤ G.vol Sᶜ := by
            have := (G.vol_mono hS_sub).trans hpos_vol
            linarith [G.vol_add_vol_compl S]
          rw [balVol_def, min_eq_left hvS]
      · have hw_le : w (σ j.castSucc) ≤ w (σ j.succ) := by
          have h := hσ_nw (Fin.castSucc_le_succ j)
          dsimp [Function.comp_apply] at h; linarith
        rcases eq_or_lt_of_le hw_le with heq | hlt
        · simp [heq]
        · have hw_pos : 0 < w (σ j.succ) := lt_of_le_of_lt (le_max_right _ _) hlt
          have hxm : x (σ j.succ) < m := by
            dsimp [w] at hw_pos; rcases lt_max_iff.mp hw_pos with h | h <;> linarith
          have hSc_sub : Sᶜ ⊆ posSupport (fun v ↦ m - x v) := fun v hv ↦ by
            rw [mem_posSupport_iff, sub_pos]
            rw [Finset.mem_compl, mem_chainPrefix_iff, Fin.val_succ, Fin.val_castSucc] at hv
            have hle : x (σ (σ.symm v)) ≤ x (σ j.succ) := hσ (Fin.le_def.mpr (by simp; omega))
            rw [σ.apply_symm_apply] at hle; linarith
          have hvSc : G.vol Sᶜ ≤ G.vol S := by
            have := (G.vol_mono hSc_sub).trans hneg_vol
            linarith [G.vol_add_vol_compl S]
          rw [balVol_def, min_eq_right hvSc]
    have hlov_vol := G.lovaszExtension_vol_eq_sum
    have hu_sum : ∑ j : Fin n, (u (σ j.castSucc) - u (σ j.succ)) *
        G.vol (chainPrefix σ j.castSucc.succ) = ∑ v : V, G.mu v * u v := by
      have h := lovaszExtension_eq_sum_chainPrefix G.vol_empty σ hσ_u
      rw [hlov_vol u, hu_last, zero_mul, add_zero] at h
      exact h.symm
    have hw_sum : ∑ j : Fin n, (w (σ j.succ) - w (σ j.castSucc)) *
        G.vol (chainPrefix σ j.castSucc.succ)ᶜ = ∑ v : V, G.mu v * w v := by
      have h := lovaszExtension_eq_sum_chainPrefix G.vol_empty σ hσ_nw
      rw [hlov_vol (-w)] at h
      have htel : ∑ j : Fin n, (w (σ j.succ) - w (σ j.castSucc)) * G.vol Finset.univ =
          w (σ (Fin.last n)) * G.vol Finset.univ := by
        rw [← Finset.sum_mul]
        have hf : ∑ j : Fin n, (w (σ j.succ) - w (σ j.castSucc)) =
            w (σ (Fin.last n)) - w (σ 0) := fin_sum_succ_sub_castSucc n (w ∘ σ)
        rw [hf, hw_zero, sub_zero]
      have hcomb : ∀ j : Fin n, (w (σ j.succ) - w (σ j.castSucc)) *
          G.vol (chainPrefix σ j.castSucc.succ)ᶜ =
          (w (σ j.succ) - w (σ j.castSucc)) * G.vol Finset.univ -
            ((-w) (σ j.castSucc) - (-w) (σ j.succ)) * G.vol (chainPrefix σ j.castSucc.succ) := by
        intro j
        have hv := G.vol_add_vol_compl (chainPrefix σ j.castSucc.succ)
        rw [← hv]; simp only [Pi.neg_apply]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hcomb j, Finset.sum_sub_distrib, htel]
      have hneg_sum : ∑ v : V, G.mu v * (-w) v = -(∑ v : V, G.mu v * w v) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [Pi.neg_apply]
      have h_last : (-w) (σ (Fin.last n)) = -w (σ (Fin.last n)) := rfl
      rw [hneg_sum, h_last] at h
      linarith
    rw [lovaszExtension_eq_sum_chainPrefix G.balVol_empty σ hσ, G.balVol_univ, mul_zero, add_zero,
      Finset.sum_congr rfl fun j _ ↦ hbal_step j, Finset.sum_add_distrib, hu_sum, hw_sum,
      ← Finset.sum_add_distrib, centeredNormPowAt_def, lpMuNormPow_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Real.rpow_one, ← mul_add]
    congr 1
    dsimp [u, w]
    rcases le_total m (x v) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
        abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [not_nonempty_iff] at hne
    have h1 : lovaszExtension G.balVol x = 0 := by
      have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
      obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone x
      rw [lovaszExtension_eq_sum_greedyVec G.balVol hσ₀]
      exact Finset.sum_eq_zero fun v _ ↦ hne.elim v
    have h2 : G.centeredNormPow 1 x = 0 := by
      apply le_antisymm _ (G.centeredNormPow_nonneg 1 x)
      refine (G.centeredNormPow_le_at 1 x 0).trans ?_
      rw [centeredNormPowAt_def, lpMuNormPow_def]
      exact (Finset.sum_eq_zero fun v _ ↦ hne.elim v).le
    rw [h1, h2]

private theorem nonempty_compl_of_ne_univ {W : Type*} [Fintype W] [DecidableEq W]
    {S : Finset W} (h : S ≠ Finset.univ) : Sᶜ.Nonempty := by
  by_contra hem
  apply h
  ext v
  simp only [Finset.mem_univ, iff_true]
  by_contra hnv
  exact hem ⟨v, Finset.mem_compl.mpr hnv⟩

/-- Pointwise lower bound `G.minimaxEigenvalue p 2 ≤ G.centeredRayleigh p x` for every nonconstant
vector `x : V → ℝ` and `1 ≤ p` (`[Nontrivial V]`). -/
theorem minimaxEigenvalue_two_le_centeredRayleigh [Nontrivial V] {p : ℝ} (hp : 1 ≤ p)
    {x : V → ℝ} (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    G.minimaxEigenvalue p 2 ≤ G.centeredRayleigh p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let oneE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let b : Fin 2 → EuclideanSpace ℝ V := ![xE, oneE]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ∀ v : V, g 0 * x v + g 1 = 0 := fun v ↦ by
      have hv := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp v) hg
      simpa [b, xE, oneE, Fin.sum_univ_two] using hv
    have hg0 : g 0 = 0 := by
      by_contra hne0
      exact hnc ⟨-g 1 / g 0, funext fun v ↦ by
        have := hsum v; field_simp; linarith⟩
    have hg1 : g 1 = 0 := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      have := hsum v₀
      rw [hg0, zero_mul, zero_add] at this
      exact this
    intro i; fin_cases i <;> assumption
  let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range b)
  have hfinW : Module.finrank ℝ W = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let A : Set (EuclideanSpace ℝ V) := (W : Set (EuclideanSpace ℝ V)) ∩ G.lpMuSphereEuc p
  have hA_mem : A ∈ G.sphereGenusFamily p 2 := by
    rw [← hfinW]
    exact G.subspace_inter_mem_sphereGenusFamily hp0 W
  refine (G.minimaxEigenvalue_le_sSup hp (by norm_num : 1 ≤ 2) hA_mem).trans ?_
  obtain ⟨z₀, hz₀⟩ := G.nonempty_of_mem_sphereGenusFamily (by norm_num : 1 ≤ 2) hA_mem
  refine csSup_le ⟨G.pDirichlet p z₀.ofLp, z₀, hz₀, rfl⟩ ?_
  rintro _ ⟨z, ⟨hzW, hzS⟩, rfl⟩
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzW
  have hz_eq : z.ofLp = (g 0 • x) + fun _ ↦ g 1 := by
    ext v
    have hv := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp v) hg.symm
    simpa [b, xE, oneE, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hv
  dsimp only
  by_cases hg0 : g 0 = 0
  · rw [hz_eq, hg0, zero_smul, zero_add, G.pDirichlet_const hp0]
    exact G.centeredRayleigh_nonneg p x
  · have hQ : G.pDirichlet p z.ofLp = |g 0| ^ p * G.pDirichlet p x := by
      rw [hz_eq, G.pDirichlet_add_const, G.pDirichlet_smul]
    have hz_sph : z.ofLp ∈ G.lpMuSphere p := by
      rw [lpMuSphereEuc_def, Set.mem_ofPred] at hzS
      rwa [lpMuSphere_def, Set.mem_ofPred]
    have hz_norm1 : G.lpMuNormPow p z.ofLp = 1 :=
      (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp0).mp hz_sph
    have hZ_le : |g 0| ^ p * G.centeredNormPow p x ≤ 1 := by
      have h1 : |g 0| ^ p * G.centeredNormPowAt p x (-g 1 / g 0) = 1 := by
        rw [← hz_norm1, hz_eq, centeredNormPowAt_def, ← G.lpMuNormPow_smul]
        congr 1; ext v; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
      exact (mul_le_mul_of_nonneg_left (G.centeredNormPow_le_at p x _)
        (Real.rpow_nonneg (abs_nonneg _) p)).trans_eq h1
    have hZ_pos : 0 < G.centeredNormPow p x := G.centeredNormPow_pos_of_not_const hp0 hnc
    rw [hQ, centeredRayleigh_def, le_div_iff₀ hZ_pos]
    calc
      |g 0| ^ p * G.pDirichlet p x * G.centeredNormPow p x
        = (|g 0| ^ p * G.centeredNormPow p x) * G.pDirichlet p x := by ring
      _ ≤ 1 * G.pDirichlet p x :=
        mul_le_mul_of_nonneg_right hZ_le (G.pDirichlet_nonneg p x)
      _ = G.pDirichlet p x := one_mul _

/-- **Centered Rayleigh variational characterization of `λ_2^{(p)}` (`1 ≤ p`, `[Nontrivial V]`)**:
`sInf (G.centeredRayleigh p '' {x : V → ℝ | ¬∃ c : ℝ, x = fun _ ↦ c}) = G.minimaxEigenvalue p 2`,
and the infimum is attained by a nonconstant vector. -/
theorem sInf_centeredRayleigh_eq_minimaxEigenvalue_two [Nontrivial V] {p : ℝ} (hp : 1 ≤ p) :
    sInf (G.centeredRayleigh p '' {x : V → ℝ | ¬∃ c : ℝ, x = fun _ ↦ c}) =
      G.minimaxEigenvalue p 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u₀, v₀, huv⟩ := exists_pair_ne V
  have hnc_ind : ∀ {S : Finset V}, S.Nonempty → S ≠ Finset.univ →
      ¬∃ c : ℝ, setIndicator S = fun _ ↦ c := by
    rintro S ⟨u, hu⟩ hS ⟨c, hc⟩
    obtain ⟨w, hw⟩ := nonempty_compl_of_ne_univ hS
    have h1 : setIndicator S u = c := congrFun hc u
    have h2 : setIndicator S w = c := congrFun hc w
    rw [setIndicator_of_mem hu] at h1
    rw [setIndicator_of_notMem (Finset.mem_compl.mp hw)] at h2
    linarith
  have hnonempty_nc : ({x : V → ℝ | ¬∃ c : ℝ, x = fun _ ↦ c}).Nonempty :=
    ⟨setIndicator {u₀}, hnc_ind ⟨u₀, Finset.mem_singleton_self u₀⟩ fun hall ↦
      huv (Finset.mem_singleton.mp (hall ▸ Finset.mem_univ v₀)).symm⟩
  apply le_antisymm
  · by_cases hconn : G.IsConnected
    · obtain ⟨xE, _, _, _, _, heig⟩ := G.exists_isEigenpair_minimaxEigenvalue hp
        (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt Fintype.one_lt_card)
      have hlam_pos := G.minimaxEigenvalue_two_pos_of_isConnected hconn hp
      have hnc_x : ¬∃ c : ℝ, xE.ofLp = fun _ ↦ c := by
        rintro ⟨c, hc⟩
        have hray := G.rayleigh_eq_of_isEigenpair hp heig
        rw [hc, pRayleigh_def, G.pDirichlet_const hp0 c, zero_div] at hray
        linarith
      have hmin0 : IsMinOn (G.centeredNormPowAt p xE.ofLp) Set.univ 0 :=
        G.isMinOn_lpMuNormPow_sub_const_zero hconn hp heig hnc_x
      have heq : G.centeredRayleigh p xE.ofLp = G.minimaxEigenvalue p 2 := by
        rw [G.centeredRayleigh_eq_pRayleigh_of_isMinOn_zero hmin0,
          ← G.rayleigh_eq_of_isEigenpair hp heig]
      rw [← heq]
      exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact G.centeredRayleigh_nonneg p z⟩
        ⟨xE.ofLp, hnc_x, rfl⟩
    · rw [G.isConnected_def] at hconn
      push Not at hconn
      obtain ⟨S, hSne, hSuniv, hcut_le⟩ := hconn
      have hcut0 : G.cutVol S = 0 := le_antisymm hcut_le (G.cutVol_nonneg S)
      have hQp0 : G.pDirichlet p (setIndicator S) = 0 :=
        le_antisymm ((G.pDirichlet_setIndicator_le_cutVol hp S).trans hcut0.le)
          (G.pDirichlet_nonneg p _)
      have hR0 : G.centeredRayleigh p (setIndicator S) = 0 := by
        rw [centeredRayleigh_def, hQp0, zero_div]
      have hle_inf : sInf (G.centeredRayleigh p '' {x : V → ℝ | ¬∃ c : ℝ, x = fun _ ↦ c}) ≤
          G.centeredRayleigh p (setIndicator S) :=
        csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact G.centeredRayleigh_nonneg p z⟩
          ⟨setIndicator S, hnc_ind hSne hSuniv, rfl⟩
      refine hle_inf.trans ?_
      rw [hR0]
      exact G.minimaxEigenvalue_nonneg hp (by norm_num) (Nat.succ_le_of_lt Fintype.one_lt_card)
  · obtain ⟨x₀, hx₀⟩ := hnonempty_nc
    exact le_csInf ⟨G.centeredRayleigh p x₀, ⟨x₀, hx₀, rfl⟩⟩ (by
      rintro _ ⟨x, hx, rfl⟩; exact G.minimaxEigenvalue_two_le_centeredRayleigh hp hx)

/-- **Infimum of `G.centeredRayleigh 1` equals `G.cheegerConstant 2` (`[Nontrivial V]`)**. -/
theorem sInf_centeredRayleigh_one_eq_cheegerConstant_two [Nontrivial V] :
    sInf (G.centeredRayleigh 1 '' {x : V → ℝ | ¬∃ c : ℝ, x = fun _ ↦ c}) =
      G.cheegerConstant 2 := by
  obtain ⟨u₀, v₀, huv⟩ := exists_pair_ne V
  have hnc_ind : ∀ {S : Finset V}, S.Nonempty → S ≠ Finset.univ →
      ¬∃ c : ℝ, setIndicator S = fun _ ↦ c := by
    rintro S ⟨u, hu⟩ hS ⟨c, hc⟩
    obtain ⟨w, hw⟩ := nonempty_compl_of_ne_univ hS
    have h1 := congrFun hc u; have h2 := congrFun hc w
    rw [setIndicator_of_mem hu] at h1
    rw [setIndicator_of_notMem (Finset.mem_compl.mp hw)] at h2
    linarith
  apply le_antisymm
  · rw [G.cheegerConstant_two_eq_sInf]
    have hS0 : ({u₀} : Finset V).Nonempty ∧ ({u₀} : Finset V) ≠ Finset.univ :=
      ⟨⟨u₀, Finset.mem_singleton_self u₀⟩,
        fun hall ↦ huv (Finset.mem_singleton.mp (hall ▸ Finset.mem_univ v₀)).symm⟩
    refine le_csInf ⟨G.conductance {u₀}, {u₀}, hS0, rfl⟩ ?_
    rintro _ ⟨S, ⟨hSne, hSuniv⟩, rfl⟩
    have hZ_ind : G.centeredNormPow 1 (setIndicator S) = G.balVol S := by
      rw [← G.lovaszExtension_balVol_eq_centeredNormPow_one,
        show setIndicator S = (fun v ↦ if v ∈ S then 1 else 0) from rfl,
        lovaszExtension_indicator_of_map_empty G.balVol_empty S]
    have hR_ind : G.centeredRayleigh 1 (setIndicator S) = G.conductance S := by
      rw [centeredRayleigh_def, G.pDirichlet_one_setIndicator, hZ_ind, conductance_def, balVol_def]
    rw [← hR_ind]
    exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact G.centeredRayleigh_nonneg 1 z⟩
      ⟨setIndicator S, hnc_ind hSne hSuniv, rfl⟩
  · have hx₀ : ¬∃ c : ℝ, setIndicator {u₀} = fun _ ↦ c :=
      hnc_ind ⟨u₀, Finset.mem_singleton_self u₀⟩
        (fun hall ↦ huv (Finset.mem_singleton.mp (hall ▸ Finset.mem_univ v₀)).symm)
    refine le_csInf ⟨G.centeredRayleigh 1 (setIndicator {u₀}), setIndicator {u₀}, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hnc, rfl⟩
    obtain ⟨n, σ, _, hσ⟩ := exists_succ_equiv_antitone x
    have hQ1 : G.pDirichlet 1 x =
        ∑ j : Fin n, (x (σ j.castSucc) - x (σ j.succ)) *
          G.cutVol (chainPrefix σ j.castSucc.succ) := by
      rw [pDirichlet_def]
      trans ∑ e ∈ G.edges, G.edgeScale e *
          ∑ j : Fin n, (x (σ j.castSucc) - x (σ j.succ)) *
            G.edgeCut e (chainPrefix σ j.castSucc.succ)
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Real.rpow_one, edgeLovasz_def,
          lovaszExtension_eq_sum_chainPrefix (G.edgeCut_empty e) σ hσ, G.edgeCut_univ, mul_zero,
          add_zero]
      · trans ∑ e ∈ G.edges, ∑ j : Fin n,
            (x (σ j.castSucc) - x (σ j.succ)) *
              (G.edgeScale e * G.edgeCut e (chainPrefix σ j.castSucc.succ))
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [cutVol_def, Finset.mul_sum]
    have hZ1 : G.centeredNormPow 1 x =
        ∑ j : Fin n, (x (σ j.castSucc) - x (σ j.succ)) *
          G.balVol (chainPrefix σ j.castSucc.succ) := by
      rw [← G.lovaszExtension_balVol_eq_centeredNormPow_one,
        lovaszExtension_eq_sum_chainPrefix G.balVol_empty σ hσ, G.balVol_univ, mul_zero, add_zero]
    have hZ_pos : 0 < G.centeredNormPow 1 x := G.centeredNormPow_pos_of_not_const zero_lt_one hnc
    rw [centeredRayleigh_def, le_div_iff₀ hZ_pos, hQ1, hZ1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let S := chainPrefix σ j.castSucc.succ
    have hS_ne : S.Nonempty := ⟨σ j.castSucc, by
      rw [mem_chainPrefix_iff, σ.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]; omega⟩
    have hS_univ : S ≠ Finset.univ := fun hall ↦ by
      have hmem : σ (Fin.last n) ∈ S := hall ▸ Finset.mem_univ _
      rw [mem_chainPrefix_iff, σ.symm_apply_apply, Fin.val_succ, Fin.val_castSucc,
        Fin.val_last] at hmem
      omega
    have hbal_pos : 0 < G.balVol S := lt_min (G.vol_pos_of_nonempty hS_ne)
      (G.vol_pos_of_nonempty (nonempty_compl_of_ne_univ hS_univ))
    have hh2_le : G.cheegerConstant 2 ≤ G.conductance S := by
      rw [G.cheegerConstant_two_eq_sInf]
      exact csInf_le ⟨0, by rintro _ ⟨T, _, rfl⟩; exact G.conductance_nonneg T⟩
        ⟨S, ⟨hS_ne, hS_univ⟩, rfl⟩
    have hcut_ge : G.cheegerConstant 2 * G.balVol S ≤ G.cutVol S := by
      rw [conductance_def, ← balVol_def, le_div_iff₀ hbal_pos] at hh2_le
      exact hh2_le
    calc
      G.cheegerConstant 2 * ((x (σ j.castSucc) - x (σ j.succ)) * G.balVol S)
        = (x (σ j.castSucc) - x (σ j.succ)) * (G.cheegerConstant 2 * G.balVol S) := by ring
      _ ≤ (x (σ j.castSucc) - x (σ j.succ)) * G.cutVol S :=
        mul_le_mul_of_nonneg_left hcut_ge (sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j)))

/-- **Exact `1`-Laplacian Cheeger equality `λ_2^{(1)} = h_2` (`[Nontrivial V]`)**. -/
theorem minimaxEigenvalue_one_two_eq_cheegerConstant_two [Nontrivial V] :
    G.minimaxEigenvalue 1 2 = G.cheegerConstant 2 := by
  rw [← G.sInf_centeredRayleigh_eq_minimaxEigenvalue_two le_rfl,
    G.sInf_centeredRayleigh_one_eq_cheegerConstant_two]

end VariationalCharacterization

section ThresholdRounding

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Strict upper-level threshold set `Θ(x, θ) = {v : V | θ < x v}`. -/
@[expose] noncomputable def thresholdSet {W : Type*} [Fintype W] (x : W → ℝ) (θ : ℝ) : Finset W :=
  posSupport (fun v ↦ x v - θ)

/-- Definitional unfolding of `thresholdSet`. -/
theorem thresholdSet_def {W : Type*} [Fintype W] (x : W → ℝ) (θ : ℝ) :
    thresholdSet x θ = posSupport (fun v ↦ x v - θ) := rfl

@[simp]
theorem mem_thresholdSet_iff {W : Type*} [Fintype W] (x : W → ℝ) (θ : ℝ) (v : W) :
    v ∈ thresholdSet x θ ↔ θ < x v := by
  rw [thresholdSet, mem_posSupport_iff, sub_pos]

/-- Optimal sweep-cut conductance `c(x)` over all proper nonempty threshold cuts of `x`. -/
@[expose] noncomputable def optThresholdConductance (x : V → ℝ) : ℝ :=
  sInf ((fun θ : ℝ ↦ G.conductance (thresholdSet x θ)) ''
    {θ : ℝ | (thresholdSet x θ).Nonempty ∧ thresholdSet x θ ≠ Finset.univ})

/-- Definitional unfolding of `optThresholdConductance`. -/
theorem optThresholdConductance_def (x : V → ℝ) :
    G.optThresholdConductance x =
      sInf ((fun θ : ℝ ↦ G.conductance (thresholdSet x θ)) ''
        {θ : ℝ | (thresholdSet x θ).Nonempty ∧ thresholdSet x θ ≠ Finset.univ}) := rfl

/-- Equivalence between the proper-nonempty threshold range and `[x_min, x_max)`
(`[Nonempty V]`). -/
theorem optThresholdConductance_eq_sInf_Ico [Nonempty V] (x : V → ℝ) :
    G.optThresholdConductance x =
      sInf ((fun θ : ℝ ↦ G.conductance (thresholdSet x θ)) ''
        Set.Ico (Finset.univ.inf' Finset.univ_nonempty x)
          (Finset.univ.sup' Finset.univ_nonempty x)) := by
  rw [optThresholdConductance_def]
  congr 2
  ext θ
  simp only [Set.mem_ofPred, Set.mem_Ico]
  constructor
  · rintro ⟨⟨u, hu⟩, hne_univ⟩
    obtain ⟨w, hw⟩ := nonempty_compl_of_ne_univ hne_univ
    rw [mem_thresholdSet_iff] at hu
    rw [Finset.mem_compl, mem_thresholdSet_iff, not_lt] at hw
    exact ⟨(Finset.inf'_le x (Finset.mem_univ w)).trans hw,
      hu.trans_le (Finset.le_sup' x (Finset.mem_univ u))⟩
  · rintro ⟨hmin_le, hlt_max⟩
    obtain ⟨w, _, hw_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    refine ⟨⟨u, (mem_thresholdSet_iff x θ u).mpr (by linarith)⟩, fun hall ↦ ?_⟩
    have hw_mem : w ∈ thresholdSet x θ := hall ▸ Finset.mem_univ w
    rw [mem_thresholdSet_iff] at hw_mem
    linarith

/-- Pointwise upper bound `G.optThresholdConductance x ≤ G.conductance (thresholdSet x θ)` for any
proper nonempty threshold cut `thresholdSet x θ`. -/
theorem optThresholdConductance_le_of_proper {x : V → ℝ} {θ : ℝ}
    (hne : (thresholdSet x θ).Nonempty) (huniv : thresholdSet x θ ≠ Finset.univ) :
    G.optThresholdConductance x ≤ G.conductance (thresholdSet x θ) := by
  rw [optThresholdConductance_def]
  exact csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact G.conductance_nonneg _⟩ ⟨θ, ⟨hne, huniv⟩, rfl⟩

private theorem pDirichlet_pos_neg_part_le {p : ℝ} (hp : 1 ≤ p) (y : V → ℝ) :
    G.pDirichlet p (fun v ↦ max (y v) 0) + G.pDirichlet p (fun v ↦ max (-y v) 0) ≤
      G.pDirichlet p y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let yp : V → ℝ := fun v ↦ max (y v) 0
  let yn : V → ℝ := fun v ↦ max (-y v) 0
  have hc_pos : CoordStrictCompatible yp y := by
    rw [coordStrictCompatible_def]; intro a b hlt
    dsimp [yp] at hlt
    have hya_pos : 0 < y a := by
      have h0 : 0 < max (y a) 0 := lt_of_le_of_lt (le_max_right _ _) hlt
      rcases lt_max_iff.mp h0 with h | h <;> linarith
    rw [max_eq_left hya_pos.le] at hlt
    exact (le_max_left (y b) 0).trans_lt hlt
  have hc_neg : CoordStrictCompatible (-yn) y := by
    rw [coordStrictCompatible_def]; intro a b hlt
    simp only [Pi.neg_apply, yn, neg_lt_neg_iff] at hlt
    have hyb_neg : y b < 0 := by
      have h0 : 0 < max (-y b) 0 := lt_of_le_of_lt (le_max_right _ _) hlt
      rcases lt_max_iff.mp h0 with h | h <;> linarith
    rw [max_eq_left (neg_pos.mpr hyb_neg).le] at hlt
    have hma := le_max_left (-y a) 0
    linarith
  rw [pDirichlet_def, pDirichlet_def, pDirichlet_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.edgeScale_nonneg e)
  obtain ⟨t_e, ht_e⟩ := nonempty_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) y
  have hf_yp := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.edgeCut_empty e)
    (G.isSubmodular_edgeCut e) hc_pos ht_e
  have hf_yn := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.edgeCut_empty e)
    (G.isSubmodular_edgeCut e) hc_neg ht_e
  have hf_y := sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff ht_e
  have hf_sum : G.edgeLovasz e y = G.edgeLovasz e yp + G.edgeLovasz e yn := by
    have hneg_yn : G.edgeLovasz e (-yn) = G.edgeLovasz e yn := G.edgeLovasz_neg e yn
    rw [edgeLovasz_def, edgeLovasz_def, ← hneg_yn, edgeLovasz_def, ← hf_y, ← hf_yp, ← hf_yn,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Pi.neg_apply, yp, yn]
    rcases le_total 0 (y v) with h | h
    · simp [h, neg_nonpos.mpr h]
    · have hn : 0 ≤ -y v := neg_nonneg.mpr h
      rw [max_eq_right h, max_eq_left hn]; ring
  rw [hf_sum]
  have ha := G.edgeLovasz_nonneg e yp
  have hb := G.edgeLovasz_nonneg e yn
  by_cases h0 : G.edgeLovasz e yp + G.edgeLovasz e yn = 0
  · have ha0 : G.edgeLovasz e yp = 0 := by linarith
    have hb0 : G.edgeLovasz e yn = 0 := by linarith
    change G.edgeLovasz e yp ^ p + G.edgeLovasz e yn ^ p ≤
      (G.edgeLovasz e yp + G.edgeLovasz e yn) ^ p
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have hpos : 0 < G.edgeLovasz e yp + G.edgeLovasz e yn :=
      lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    let u := G.edgeLovasz e yp / (G.edgeLovasz e yp + G.edgeLovasz e yn)
    let v := G.edgeLovasz e yn / (G.edgeLovasz e yp + G.edgeLovasz e yn)
    have hu0 : 0 ≤ u := div_nonneg ha hpos.le
    have hu1 : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hv0 : 0 ≤ v := div_nonneg hb hpos.le
    have hv1 : v ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have huv : u ^ p + v ^ p ≤ 1 :=
      (add_le_add (Real.rpow_le_self_of_le_one hu0 hu1 hp)
        (Real.rpow_le_self_of_le_one hv0 hv1 hp)).trans_eq (by dsimp [u, v]; field_simp)
    have hm := mul_le_mul_of_nonneg_right huv (Real.rpow_nonneg hpos.le p)
    rw [one_mul, add_mul, ← Real.mul_rpow hu0 hpos.le, ← Real.mul_rpow hv0 hpos.le] at hm
    dsimp [u, v] at hm
    rwa [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hm

/-- **Optimal sweep-cut conductance rounding bound (`1 ≤ p`)**: for every nonconstant vector
`x : V → ℝ`,
`G.optThresholdConductance x ≤
  p * G.maxDegRatio ^ ((p - 1) / p) * (G.centeredRayleigh p x) ^ (1 / p)`.
-/
theorem optThresholdConductance_le_centeredRayleigh {p : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (hnc : ¬∃ c : ℝ, x = fun _ ↦ c) :
    G.optThresholdConductance x ≤
      p * G.maxDegRatio ^ ((p - 1) / p) * (G.centeredRayleigh p x) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hexp_eq : 1 - 1 / p = (p - 1) / p := by field_simp
  have hneV : Nonempty V := by
    by_contra hem; rw [not_nonempty_iff] at hem
    exact hnc ⟨0, funext fun v ↦ hem.elim v⟩
  obtain ⟨m, hpos_vol, hneg_vol, _⟩ := G.exists_muMedian_balanced x
  let y : V → ℝ := fun v ↦ x v - m
  let yp : V → ℝ := fun v ↦ max (y v) 0
  let yn : V → ℝ := fun v ↦ max (-y v) 0
  have hy_ne : y ≠ 0 := fun hy0 ↦
    hnc ⟨m, funext fun v ↦ sub_eq_zero.mp (congrFun hy0 v)⟩
  have hnorm_split : G.lpMuNormPow p y = G.lpMuNormPow p yp + G.lpMuNormPow p yn := by
    rw [lpMuNormPow_def, lpMuNormPow_def, lpMuNormPow_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← mul_add]; congr 1
    dsimp [yp, yn]
    rcases le_total 0 (y v) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_zero, Real.zero_rpow hp0.ne',
        add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_zero, Real.zero_rpow hp0.ne',
        zero_add, abs_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]
  have hQp_y : G.pDirichlet p y = G.pDirichlet p x := by
    have heq : y = x + fun _ ↦ -m := by ext v; simp [y, sub_eq_add_neg]
    rw [heq, G.pDirichlet_add_const]
  have hZ_le_y : G.centeredNormPow p x ≤ G.lpMuNormPow p y :=
    G.centeredNormPow_le_at p x m
  have hZ_pos : 0 < G.centeredNormPow p x := G.centeredNormPow_pos_of_not_const hp0 hnc
  have hsum_Q_le : G.pDirichlet p yp + G.pDirichlet p yn ≤
      G.centeredRayleigh p x * (G.lpMuNormPow p yp + G.lpMuNormPow p yn) := by
    calc
      G.pDirichlet p yp + G.pDirichlet p yn
        ≤ G.pDirichlet p y := G.pDirichlet_pos_neg_part_le hp y
      _ = G.centeredRayleigh p x * G.centeredNormPow p x := by
        rw [hQp_y, centeredRayleigh_def, div_mul_cancel₀ _ hZ_pos.ne']
      _ ≤ G.centeredRayleigh p x * G.lpMuNormPow p y :=
        mul_le_mul_of_nonneg_left hZ_le_y (G.centeredRayleigh_nonneg p x)
      _ = G.centeredRayleigh p x * (G.lpMuNormPow p yp + G.lpMuNormPow p yn) := by
        rw [hnorm_split]
  have hgood_part : (yp ≠ 0 ∧ G.pRayleigh p yp ≤ G.centeredRayleigh p x) ∨
      (yn ≠ 0 ∧ G.pRayleigh p yn ≤ G.centeredRayleigh p x) := by
    by_cases hyp0 : yp = 0
    · right
      have hyn_ne : yn ≠ 0 := by
        intro hyn0
        have hy_pos : 0 < G.lpMuNormPow p y := G.lpMuNormPow_pos_of_ne_zero hp0 hy_ne
        rw [hnorm_split, (G.lpMuNormPow_eq_zero_iff hp0).mpr hyp0,
          (G.lpMuNormPow_eq_zero_iff hp0).mpr hyn0, add_zero] at hy_pos
        exact lt_irrefl 0 hy_pos
      refine ⟨hyn_ne, ?_⟩
      rw [pRayleigh_def, div_le_iff₀ (G.lpMuNormPow_pos_of_ne_zero hp0 hyn_ne)]
      have hQp0 : G.pDirichlet p yp = 0 := by
        have hc : yp = fun _ ↦ (0 : ℝ) := hyp0
        rw [hc, G.pDirichlet_const hp0 0]
      rw [hQp0, zero_add, (G.lpMuNormPow_eq_zero_iff hp0).mpr hyp0, zero_add] at hsum_Q_le
      exact hsum_Q_le
    · by_cases hray_p : G.pRayleigh p yp ≤ G.centeredRayleigh p x
      · exact Or.inl ⟨hyp0, hray_p⟩
      · right
        push Not at hray_p
        have hQp_gt : G.centeredRayleigh p x * G.lpMuNormPow p yp < G.pDirichlet p yp := by
          rwa [pRayleigh_def, lt_div_iff₀ (G.lpMuNormPow_pos_of_ne_zero hp0 hyp0)] at hray_p
        have hyn_ne : yn ≠ 0 := by
          intro hyn0
          have hQn0 : G.pDirichlet p yn = 0 := by
            have hc : yn = fun _ ↦ (0 : ℝ) := hyn0
            rw [hc, G.pDirichlet_const hp0 0]
          rw [hQn0, add_zero, (G.lpMuNormPow_eq_zero_iff hp0).mpr hyn0, add_zero] at hsum_Q_le
          linarith
        refine ⟨hyn_ne, ?_⟩
        rw [pRayleigh_def, div_le_iff₀ (G.lpMuNormPow_pos_of_ne_zero hp0 hyn_ne)]
        linarith
  rcases hgood_part with ⟨hyp_ne, hray_yp⟩ | ⟨hyn_ne, hray_yn⟩
  · have hsupp_yp : posSupport yp = posSupport (fun v ↦ x v - m) := by
      ext v; simp [yp, y, mem_posSupport_iff]
    obtain ⟨θ, hθ_nn, hS_ne, _, hS_univ, hcond, _⟩ :=
      G.exists_threshold_conductance_le_of_vol_support_le hp (fun v ↦ le_max_right _ _) hyp_ne
        (hsupp_yp ▸ hpos_vol)
    have hset_eq : posSupport (fun v ↦ yp v - θ) = thresholdSet x (m + θ) := by
      ext v
      simp only [mem_posSupport_iff, mem_thresholdSet_iff, yp, y, sub_pos]
      constructor
      · intro hgt
        have hmax := lt_max_iff.mp hgt
        rcases hmax with h1 | h2 <;> linarith
      · intro hgt
        exact lt_max_of_lt_left (by linarith)
    rw [hset_eq] at hS_ne hS_univ hcond
    refine (G.optThresholdConductance_le_of_proper hS_ne hS_univ).trans (hcond.trans ?_)
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (G.pRayleigh_nonneg p yp) hray_yp (div_nonneg zero_le_one hp0.le))
      (mul_nonneg hp0.le (Real.rpow_nonneg G.maxDegRatio_nonneg _))
  · have hsupp_yn : posSupport yn = posSupport (fun v ↦ m - x v) := by
      ext v; simp [yn, y, mem_posSupport_iff, neg_sub]
    obtain ⟨θ, hθ_nn, hS_ne, _, hS_univ, hcond, _⟩ :=
      G.exists_threshold_conductance_le_of_vol_support_le hp (fun v ↦ le_max_right _ _) hyn_ne
        (hsupp_yn ▸ hneg_vol)
    let S := posSupport (fun v ↦ yn v - θ)
    have hS_char : ∀ v : V, v ∈ S ↔ x v < m - θ := fun v ↦ by
      simp only [S, mem_posSupport_iff, yn, y, sub_pos, neg_sub]
      constructor
      · intro hgt
        rcases lt_max_iff.mp hgt with h1 | h2 <;> linarith
      · intro hlt
        exact lt_max_of_lt_left (by linarith)
    let M_S := S.sup' hS_ne x
    obtain ⟨u_max, hu_max_S, hu_max_eq⟩ := Finset.exists_mem_eq_sup' hS_ne x
    have hMS_lt : M_S < m - θ := by
      dsimp [M_S]; rw [hu_max_eq]; exact (hS_char u_max).mp hu_max_S
    let θ' := (M_S + (m - θ)) / 2
    have hset_compl : thresholdSet x θ' = Sᶜ := by
      ext v
      rw [mem_thresholdSet_iff, Finset.mem_compl, hS_char, not_lt]
      constructor
      · intro hgt
        by_contra hlt
        push Not at hlt
        have hvS : v ∈ S := (hS_char v).mpr hlt
        have hv_le : x v ≤ M_S := Finset.le_sup' x hvS
        dsimp [θ'] at hgt; linarith
      · intro hge
        dsimp [θ']; linarith
    have hSc_ne : Sᶜ.Nonempty := nonempty_compl_of_ne_univ hS_univ
    have hSc_univ : Sᶜ ≠ Finset.univ := fun hall ↦ by
      obtain ⟨w, hwS⟩ := hS_ne
      exact Finset.mem_compl.mp (hall ▸ Finset.mem_univ w) hwS
    refine (G.optThresholdConductance_le_of_proper
      (hset_compl.symm ▸ hSc_ne) (hset_compl.symm ▸ hSc_univ)).trans ?_
    rw [hset_compl, G.conductance_compl]
    refine hcond.trans ?_
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (G.pRayleigh_nonneg p yn) hray_yn (div_nonneg zero_le_one hp0.le))
      (mul_nonneg hp0.le (Real.rpow_nonneg G.maxDegRatio_nonneg _))

/-- **Centered-at-zero sweep-cut conductance corollary (`0 ∈ argmin_c Z_{p,μ}(x, c)`)**: for any
nonconstant vector `x : V → ℝ` satisfying `IsMinOn (G.centeredNormPowAt p x) Set.univ 0` and
`1 ≤ p`,
`G.optThresholdConductance x ≤
  p * G.maxDegRatio ^ ((p - 1) / p) * (G.centeredRayleigh p x) ^ (1 / p)`
and `G.centeredRayleigh p x = G.pRayleigh p x`. -/
theorem optThresholdConductance_le_of_isMinOn_zero {p : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (hnc : ¬∃ c : ℝ, x = fun _ ↦ c)
    (hmin0 : IsMinOn (G.centeredNormPowAt p x) Set.univ 0) :
    G.optThresholdConductance x ≤
      p * G.maxDegRatio ^ ((p - 1) / p) * (G.centeredRayleigh p x) ^ (1 / p) ∧
      G.centeredRayleigh p x = G.pRayleigh p x :=
  ⟨G.optThresholdConductance_le_centeredRayleigh hp hnc,
    G.centeredRayleigh_eq_pRayleigh_of_isMinOn_zero hmin0⟩

end ThresholdRounding

end SubmodularHypergraph
