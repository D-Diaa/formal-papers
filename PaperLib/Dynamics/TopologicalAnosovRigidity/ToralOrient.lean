/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralTriv

/-!
# Unstable Orientation Scalars and Orientation Double Cover

For bracket-intertwining homeomorphisms `ψ : ℝ^n ≃ₜ ℝ^n` between `ToralLocalBracket` structures:

1. Constructs the canonical induced unstable local homology isomorphism
   `inducedUnstableIso hψ x : D₁.uFiber x ≅ D₂.uFiber (ψ x)` and proves its functoriality and
   commutativity with `localTransport` and `globalTriv`.
2. Defines the multiplicative nonzero rational scalar `unstableScalar D hψ : ℚ` of any
   self-intertwining homeomorphism `ψ` and proves its conjugacy invariance (`unstableScalar_conj`).
3. Constructs the `A`-invariant orientation character `orientHom : (Fin n → ℤ) →+ ZMod 2` and
   proves that on the index-`≤ 2` orientation sublattice cover `fHat`, every deck translation acts
   with strictly positive unstable scalar.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Topology Metric Set TauCeti
open scoped Matrix

namespace Dynamics

section UnstableScalar

variable {n : ℕ} {f f₁ f₂ f₃ : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift fLift₁ fLift₂ fLift₃ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℤ}

/-- A homeomorphism `ψ : ℝ^n ≃ₜ ℝ^n` is *bracket-intertwining* from `D₁` to `D₂` if `ψ` and
`ψ.symm` are uniformly continuous and locally intertwine the brackets `D₁.br` and `D₂.br` on a
uniform radius `≤ min D₁.r₀ D₂.r₀`. -/
def IsBracketIntertwining (D₁ : ToralLocalBracket f₁ fLift₁ A₁)
    (D₂ : ToralLocalBracket f₂ fLift₂ A₂)
    (ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) : Prop :=
  UniformContinuous ψ ∧ UniformContinuous ψ.symm ∧
  ∃ r > 0, r ≤ D₁.r₀ ∧ r ≤ D₂.r₀ ∧
    (∀ a b, dist a b < r →
      dist (ψ a) (ψ b) < D₂.r₀ ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b)) ∧
    (∀ a b, dist a b < r →
      dist (ψ.symm a) (ψ.symm b) < D₁.r₀ ∧
        ψ.symm (D₂.br a b) = D₁.br (ψ.symm a) (ψ.symm b))

lemma IsBracketIntertwining.congr {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ₁) (heq : ψ₁ = ψ₂) :
    IsBracketIntertwining D₁ D₂ ψ₂ := by
  subst heq; exact hψ

lemma IsBracketIntertwining.refl (D : ToralLocalBracket f fLift A) :
    IsBracketIntertwining D D (Homeomorph.refl _) :=
  ⟨uniformContinuous_id, uniformContinuous_id, D.r₀, D.hr₀_pos, le_rfl, le_rfl,
    fun _ _ h ↦ ⟨h, rfl⟩, fun _ _ h ↦ ⟨h, rfl⟩⟩

lemma IsBracketIntertwining.symm {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) :
    IsBracketIntertwining D₂ D₁ ψ.symm := by
  obtain ⟨hu1, hu2, r, hr, hr1, hr2, hfwd, hbwd⟩ := hψ
  exact ⟨hu2, hu1, r, hr, hr2, hr1, hbwd, hfwd⟩

lemma IsBracketIntertwining.trans {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂} {D₃ : ToralLocalBracket f₃ fLift₃ A₃}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBracketIntertwining D₁ D₂ ψ₁) (h₂ : IsBracketIntertwining D₂ D₃ ψ₂) :
    IsBracketIntertwining D₁ D₃ (ψ₁.trans ψ₂) := by
  obtain ⟨hu1f, hu1b, r₁, hr₁, hr11, hr12, h1f, h1b⟩ := h₁
  obtain ⟨hu2f, hu2b, r₂, hr₂, hr22, hr23, h2f, h2b⟩ := h₂
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.uniformContinuous_iff.mp hu1f r₂ hr₂
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.uniformContinuous_iff.mp hu2b r₁ hr₁
  let r : ℝ := min (min r₁ r₂) (min d₁ d₂)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hd₁_pos hd₂_pos)
  refine ⟨hu2f.comp hu1f, hu1b.comp hu2b, r, hr,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hr11,
    ((min_le_left _ _).trans (min_le_right _ _)).trans hr23,
    fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · have hlt1 : dist a b < r₁ := hab.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_d1 : dist a b < d₁ := hab.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hψ1_lt : dist (ψ₁ a) (ψ₁ b) < r₂ := hd₁ hlt_d1
    have h1 := h1f a b hlt1
    have h2 := h2f (ψ₁ a) (ψ₁ b) hψ1_lt
    exact ⟨h2.1, by simp only [Homeomorph.trans_apply, h1.2, h2.2]⟩
  · have hlt2 : dist a b < r₂ := hab.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlt_d2 : dist a b < d₂ := hab.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hψ2_lt : dist (ψ₂.symm a) (ψ₂.symm b) < r₁ := hd₂ hlt_d2
    have h2 := h2b a b hlt2
    have h1 := h1b (ψ₂.symm a) (ψ₂.symm b) hψ2_lt
    exact ⟨h1.1, by simp only [Homeomorph.symm_trans_apply, h2.2, h1.2]⟩

lemma IsBracketIntertwining.zpow {D : ToralLocalBracket f fLift A}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) (m : ℤ) :
    IsBracketIntertwining D D (ψ ^ m) := by
  induction m with
  | zero =>
    exact (IsBracketIntertwining.refl D).congr (Homeomorph.ext fun x ↦ by simp)
  | succ k ih =>
    have heq : (ψ ^ (k : ℤ)).trans ψ = ψ ^ ((k + 1 : ℕ) : ℤ) := Homeomorph.ext fun x ↦ by
      rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega, homeomorph_zpow_add_apply, zpow_one]
      rfl
    exact (ih.trans hψ).congr heq
  | pred k ih =>
    have heq : (ψ ^ (-(k : ℤ))).trans ψ.symm = ψ ^ (-(k : ℤ) - 1) := Homeomorph.ext fun x ↦ by
      rw [show -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) by omega,
        homeomorph_zpow_add_apply, zpow_neg_one]
      rfl
    exact (ih.trans hψ.symm).congr heq

/-- Every lattice translation `x ↦ x + ι k` is bracket-intertwining for `D`. -/
theorem isBracketIntertwining_addRight (D : ToralLocalBracket f fLift A) (k : Fin n → ℤ) :
    IsBracketIntertwining D D (Homeomorph.addRight (euclideanIntCastHom n k)) := by
  have hu1 : UniformContinuous (Homeomorph.addRight (euclideanIntCastHom n k)) :=
    (isometry_add_right _).uniformContinuous
  have hu2 : UniformContinuous (Homeomorph.addRight (euclideanIntCastHom n k)).symm := by
    change UniformContinuous (fun x ↦ x + -(euclideanIntCastHom n k))
    exact (isometry_add_right _).uniformContinuous
  refine ⟨hu1, hu2, D.r₀, D.hr₀_pos, le_rfl, le_rfl, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · refine ⟨by change dist (a + _) (b + _) < D.r₀; rwa [dist_add_right], ?_⟩
    exact (D.hbr_lat a b k (hab.trans D.hr₀_lt_δ₀)).symm
  · refine ⟨by change dist (a + -_) (b + -_) < D.r₀; rwa [dist_add_right], ?_⟩
    have h1 := D.hbr_lat a b (-k) (hab.trans D.hr₀_lt_δ₀)
    change D.br a b + -(euclideanIntCastHom n k) =
      D.br (a + -(euclideanIntCastHom n k)) (b + -(euclideanIntCastHom n k))
    simpa [map_neg] using h1.symm

/-- The universal-cover lift `fLift` is bracket-intertwining for `D`. -/
theorem isBracketIntertwining_fLift (D : ToralLocalBracket f fLift A) :
    IsBracketIntertwining D D fLift := by
  have hu1 : UniformContinuous fLift :=
    toralLift_uniformContinuous ⟨fLift, fLift.continuous⟩ A D.heq
  have hu2 : UniformContinuous fLift.symm :=
    toralLift_uniformContinuous ⟨fLift.symm, fLift.symm.continuous⟩ (unimodularInvMatrix A)
      (toralLift_symm_equivariant D.hA D.heq)
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.uniformContinuous_iff.mp hu1 D.r₀ D.hr₀_pos
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.uniformContinuous_iff.mp hu2 D.r₀ D.hr₀_pos
  let r : ℝ := min (min D.δ₁ D.r₀) (min d₁ d₂)
  have hr : 0 < r := lt_min (lt_min D.hδ₁_pos D.hr₀_pos) (lt_min hd₁_pos hd₂_pos)
  refine ⟨hu1, hu2, r, hr, (min_le_left _ _).trans (min_le_right _ _),
    (min_le_left _ _).trans (min_le_right _ _), fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · have hδ1 : dist a b < D.δ₁ := hab.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact ⟨hd₁ (hab.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      (D.hbr_fLift a b hδ1).2.1⟩
  · have hδ1 : dist a b < D.δ₁ := hab.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact ⟨hd₂ (hab.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
      (D.hbr_fLift a b hδ1).2.2.2⟩

/-- Any conjugacy `eP : ℝ^n ≃L[ℝ] ℝ^n` satisfying `fLift₁ = eP⁻¹ ∘ fLift₂ ∘ eP` is
bracket-intertwining from `D₁` to `D₂`. -/
theorem isBracketIntertwining_of_linear_conj {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    (eP : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hconj : ∀ x, fLift₁ x = eP.symm (fLift₂ (eP x))) :
    IsBracketIntertwining D₁ D₂ eP.toHomeomorph := by
  have hconj_fwd : ∀ m : ℤ, ∀ x, eP ((fLift₁ ^ m) x) = (fLift₂ ^ m) (eP x) := by
    have hstep : ∀ x, eP (fLift₁ x) = fLift₂ (eP x) := fun x ↦ by
      rw [hconj, eP.apply_symm_apply]
    have hstep_symm : ∀ x, eP (fLift₁⁻¹ x) = fLift₂⁻¹ (eP x) := fun x ↦ by
      change eP (fLift₁.symm x) = fLift₂.symm (eP x)
      apply fLift₂.injective
      rw [← hstep, fLift₁.apply_symm_apply, fLift₂.apply_symm_apply]
    intro m
    induction m with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [add_comm (k : ℤ) 1, homeomorph_zpow_add_apply,
        homeomorph_zpow_add_apply, zpow_one, zpow_one, hstep, ih]
    | pred k ih =>
      intro x
      rw [show -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) by omega, homeomorph_zpow_add_apply,
        homeomorph_zpow_add_apply, zpow_neg_one, zpow_neg_one, hstep_symm, ih]
  have hconj_bwd : ∀ m : ℤ, ∀ x, eP.symm ((fLift₂ ^ m) x) = (fLift₁ ^ m) (eP.symm x) := by
    intro m x
    apply eP.injective
    rw [eP.apply_symm_apply, hconj_fwd m (eP.symm x), eP.apply_symm_apply]
  have hone : ∀ {fa fb : EuclideanTorus n ≃ₜ EuclideanTorus n}
      {faL fbL : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
      {Ma Mb : Matrix (Fin n) (Fin n) ℤ}
      (Da : ToralLocalBracket fa faL Ma) (Db : ToralLocalBracket fb fbL Mb)
      (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ m : ℤ, ∀ x, e ((faL ^ m) x) = (fbL ^ m) (e x)) →
      ∃ r > 0, r ≤ Da.r₀ ∧ ∀ a b, dist a b < r →
        dist (e a) (e b) < Db.r₀ ∧ e (Da.br a b) = Db.br (e a) (e b) := by
    intro fa fb faL fbL Ma Mb Da Db e he
    let L : ℝ := ‖e.toContinuousLinearMap‖ + 1
    have hL_pos : 0 < L := by positivity
    have hLip : ∀ u v, dist (e u) (e v) ≤ L * dist u v := fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc ‖e (u - v)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖u - v‖ :=
            e.toContinuousLinearMap.le_opNorm (u - v)
        _ ≤ L * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
    let η : ℝ := Db.c₀ / (2 * L)
    have hη_pos : 0 < η := div_pos Db.hc₀_pos (by positivity)
    obtain ⟨N, hN⟩ := Da.exists_uniform_plaque_contraction hη_pos
    have huc_zpow : ∀ m : ℤ, UniformContinuous (faL ^ m) := fun m ↦ by
      obtain ⟨Mm, hMm⟩ := toralLift_zpow_equivariant Da.hA Da.heq m
      exact toralLift_uniformContinuous ⟨faL ^ m, (faL ^ m).continuous⟩ Mm hMm
    have hfin : ∀ k : ℕ, ∃ ρ > 0, ∀ m < k, ∀ u v, dist u v < ρ →
        dist ((faL ^ (m : ℤ)) u) ((faL ^ (m : ℤ)) v) < η ∧
        dist ((faL ^ (-(m : ℤ))) u) ((faL ^ (-(m : ℤ))) v) < η := by
      intro k
      induction k with
      | zero => exact ⟨1, one_pos, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨ρ₁, hρ₁, h1⟩ := ih
        obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.uniformContinuous_iff.mp (huc_zpow (k : ℤ)) η hη_pos
        obtain ⟨ρ₃, hρ₃, h3⟩ := Metric.uniformContinuous_iff.mp (huc_zpow (-(k : ℤ))) η hη_pos
        refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun m hm u v huv ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact h1 m hlt u v (huv.trans_le (min_le_left _ _))
        · exact ⟨h2 (huv.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
            h3 (huv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
    obtain ⟨ρ, hρ_pos, hρ⟩ := hfin N
    obtain ⟨d', hd'_pos, hd'⟩ := Da.hbr_unif ρ hρ_pos
    let r : ℝ := min (min Da.r₀ (Db.r₀ / L)) (d' / 2)
    have hr_pos : 0 < r :=
      lt_min (lt_min Da.hr₀_pos (div_pos Db.hr₀_pos hL_pos)) (half_pos hd'_pos)
    refine ⟨r, hr_pos, (min_le_left _ _).trans (min_le_left _ _), fun a b hab ↦ ?_⟩
    have hab_r0 : dist a b < Da.r₀ := hab.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hab_d0 : dist a b < Da.δ₀ := hab_r0.trans Da.hr₀_lt_δ₀
    have heab_r0 : dist (e a) (e b) < Db.r₀ := by
      have h1 : dist a b < Db.r₀ / L :=
        hab.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc dist (e a) (e b) ≤ L * dist a b := hLip a b
        _ < L * (Db.r₀ / L) := mul_lt_mul_of_pos_left h1 hL_pos
        _ = Db.r₀ := mul_div_cancel₀ Db.r₀ hL_pos.ne'
    have hlt_d' : dist a b < d' :=
      lt_of_lt_of_le hab (by linarith [min_le_right (min Da.r₀ (Db.r₀ / L)) (d' / 2)])
    have hza : dist (Da.br a b) a < ρ := by
      simpa [Da.br_self] using hd' a a b a hab_d0 (by simpa using Da.hδ₀_pos)
        (by simpa using hd'_pos) (by rwa [dist_comm])
    have hzb : dist (Da.br a b) b < ρ := by
      simpa [Da.br_self] using hd' a b b b hab_d0 (by simpa using Da.hδ₀_pos)
        hlt_d' (by simpa using hd'_pos)
    have hmem := Da.hbr_mem a b hab_d0
    refine ⟨heab_r0, Db.hbr_uniq (e a) (e b) (e (Da.br a b))
      (heab_r0.trans Db.hr₀_lt_δ₀) ?_ ?_⟩
    · intro m
      rw [← he (m : ℤ) (Da.br a b), ← he (m : ℤ) a, dist_comm]
      have hlt : dist ((faL ^ (m : ℤ)) (Da.br a b)) ((faL ^ (m : ℤ)) a) < η := by
        by_cases hm : m < N
        · exact (hρ m hm _ _ hza).1
        · exact (hN m (not_lt.mp hm) a (Da.br a b)).1 hmem.1
      calc dist (e ((faL ^ (m : ℤ)) (Da.br a b))) (e ((faL ^ (m : ℤ)) a))
          ≤ L * dist ((faL ^ (m : ℤ)) (Da.br a b)) ((faL ^ (m : ℤ)) a) := hLip _ _
        _ ≤ L * η := mul_le_mul_of_nonneg_left hlt.le hL_pos.le
        _ = Db.c₀ / 2 := by simp only [η]; field_simp
    · intro m
      rw [← he (-(m : ℤ)) (Da.br a b), ← he (-(m : ℤ)) b, dist_comm]
      have hlt : dist ((faL ^ (-(m : ℤ))) (Da.br a b)) ((faL ^ (-(m : ℤ))) b) < η := by
        by_cases hm : m < N
        · exact (hρ m hm _ _ hzb).2
        · exact (hN m (not_lt.mp hm) b (Da.br a b)).2 hmem.2
      calc dist (e ((faL ^ (-(m : ℤ))) (Da.br a b))) (e ((faL ^ (-(m : ℤ))) b))
          ≤ L * dist ((faL ^ (-(m : ℤ))) (Da.br a b)) ((faL ^ (-(m : ℤ))) b) := hLip _ _
        _ ≤ L * η := mul_le_mul_of_nonneg_left hlt.le hL_pos.le
        _ = Db.c₀ / 2 := by simp only [η]; field_simp
  obtain ⟨r₁, hr₁, hr₁_le, h1⟩ := hone D₁ D₂ eP hconj_fwd
  obtain ⟨r₂, hr₂, hr₂_le, h2⟩ := hone D₂ D₁ eP.symm hconj_bwd
  refine ⟨eP.toContinuousLinearMap.uniformContinuous,
    eP.symm.toContinuousLinearMap.uniformContinuous, min r₁ r₂, lt_min hr₁ hr₂,
    (min_le_left _ _).trans hr₁_le, (min_le_right _ _).trans hr₂_le,
    fun a b hab ↦ h1 a b (hab.trans_le (min_le_left _ _)),
    fun a b hab ↦ h2 a b (hab.trans_le (min_le_right _ _))⟩

/-- A bracket-intertwining map `ψ` restricts to an open embedding
`plaqueU D₁ x r → plaqueU D₂ (ψ x) r₂` whenever `dist a b < r → dist (ψ a) (ψ b) < r₂` and
`ψ` preserves brackets on radius `r`. -/
lemma isOpenEmbedding_plaqueMap_of_br {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) {r r₂ : ℝ}
    (hmap : ∀ a b, dist a b < r →
      dist (ψ a) (ψ b) < r₂ ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b)) :
    IsOpenEmbedding (fun u : D₁.plaqueU x r ↦
      (⟨ψ u.1, (hmap u.1 x u.2.1).1, by rw [← (hmap u.1 x u.2.1).2, u.2.2]⟩ :
        D₂.plaqueU (ψ x) r₂)) := by
  let g : D₁.plaqueU x r → D₂.plaqueU (ψ x) r₂ :=
    fun u ↦ ⟨ψ u.1, (hmap u.1 x u.2.1).1, by rw [← (hmap u.1 x u.2.1).2, u.2.2]⟩
  let W : Set (D₂.plaqueU (ψ x) r₂) := {v | dist (ψ.symm v.1) x < r}
  have hW_open : IsOpen W :=
    isOpen_lt ((ψ.symm.continuous.comp continuous_subtype_val).dist continuous_const)
      continuous_const
  let e : D₁.plaqueU x r ≃ₜ W :=
    { toFun := fun u ↦ ⟨g u, by simpa [W, g] using u.2.1⟩
      invFun := fun v ↦ ⟨ψ.symm v.1.1, v.2, by
        apply ψ.injective
        rw [(hmap (ψ.symm v.1.1) x v.2).2, ψ.apply_symm_apply, v.1.2.2]⟩
      left_inv := fun u ↦ Subtype.ext (ψ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (Subtype.ext (ψ.apply_symm_apply v.1.1))
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk (ψ.continuous.comp continuous_subtype_val)
          (fun u ↦ ⟨(hmap u.1 x u.2.1).1, by
            dsimp only [Function.comp_apply]
            rw [← (hmap u.1 x u.2.1).2, u.2.2]⟩))
        (fun u ↦ by simpa [W, g] using u.2.1)
      continuous_invFun := Continuous.subtype_mk
        (ψ.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _ }
  exact hW_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private lemma iso_cancel_left {C : Type*} [Category C] {X Y Z W : C}
    (c : X ≅ Y) (a : Y ≅ Z) (b : Y ≅ W) {ca : X ≅ Z} {cb : X ≅ W}
    (h1 : c ≪≫ a = ca) (h2 : c ≪≫ b = cb) :
    a.symm ≪≫ b = ca.symm ≪≫ cb := by
  subst h1; subst h2; simp [Iso.trans_assoc]

private lemma iso_trans_cancel {C : Type*} [Category C] {X Y Z W U : C}
    (a : X ≅ Y) (b : X ≅ Z) (c : Z ≅ W) (d : Z ≅ U)
    {bc : X ≅ W} {bd : X ≅ U} (h1 : b ≪≫ c = bc) (h2 : b ≪≫ d = bd) :
    a.symm ≪≫ bd = (a.symm ≪≫ bc) ≪≫ (c.symm ≪≫ d) := by
  subst h1; subst h2; simp [Iso.trans_assoc]

private lemma iso_pieceB {C : Type*} [Category C]
    {X0 X1 X2 Y0 Y1 Y2 K0 K1 K2 : C}
    (i1x : X0 ≅ X1) (gxx : X0 ≅ X2) (i1y : Y0 ≅ Y1) (gxy : Y0 ≅ Y2)
    (mi1 : K0 ≅ K1) (mgx : K0 ≅ K2)
    (r0x : K0 ≅ X0) (r1x : K1 ≅ X1) (r2x : K2 ≅ X2)
    (r0y : K0 ⟶ Y0) (r1y : K1 ⟶ Y1) (r2y : K2 ⟶ Y2)
    (h1x : r0x.hom ≫ i1x.hom = mi1.hom ≫ r1x.hom)
    (h1y : r0y ≫ i1y.hom = mi1.hom ≫ r1y)
    (h2x : r0x.hom ≫ gxx.hom = mgx.hom ≫ r2x.hom)
    (h2y : r0y ≫ gxy.hom = mgx.hom ≫ r2y) :
    i1x.inv ≫ gxx.hom ≫ r2x.inv ≫ r2y =
      r1x.inv ≫ r1y ≫ i1y.inv ≫ gxy.hom := by
  rw [← cancel_epi i1x.hom, Iso.hom_inv_id_assoc, ← cancel_epi r0x.hom,
    ← Category.assoc r0x.hom gxx.hom, h2x, Category.assoc, Iso.hom_inv_id_assoc,
    ← h2y, ← Category.assoc r0x.hom i1x.hom, h1x, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc mi1.hom r1y, ← h1y, Category.assoc,
    Iso.hom_inv_id_assoc]

private lemma iso_pieceC {C : Type*} [Category C]
    {U0 Y0 Y1 Y2 Z1 Z2 W : C}
    (IU : U0 ≅ Y0) (I1y : Y0 ≅ Y1) (Gxy : Y0 ≅ Y2)
    (Hol1 : Y1 ≅ Z1) (Hol2 : Y2 ≅ Z2)
    (HU : U0 ≅ W) (InclY : W ≅ Z1) (PsiY : W ≅ Z2)
    (h1 : IU.hom ≫ I1y.hom ≫ Hol1.hom = HU.hom ≫ InclY.hom)
    (h2 : IU.hom ≫ Gxy.hom ≫ Hol2.hom = HU.hom ≫ PsiY.hom) :
    I1y.inv ≫ Gxy.hom ≫ Hol2.hom = Hol1.hom ≫ InclY.inv ≫ PsiY.hom := by
  rw [← cancel_epi I1y.hom, Iso.hom_inv_id_assoc, ← cancel_epi IU.hom, h2,
    ← Category.assoc IU.hom I1y.hom, ← Category.assoc (IU.hom ≫ I1y.hom) Hol1.hom,
    Category.assoc IU.hom I1y.hom Hol1.hom, h1, Category.assoc, Iso.hom_inv_id_assoc]

private lemma iso_glue_ABC {C : Type*} [Category C]
    {X0 X1 X2 X1M X2M K1 K2 Y0 Y1 Y2 Z1' Z2' Z1 Z2 W : C}
    (i1x : X0 ≅ X1) (incl1 : X1 ≅ X1M) (incl1_comp : X0 ≅ X1M)
    (gxx : X0 ≅ X2) (incl2 : X2 ≅ X2M) (gx_comp : X0 ≅ X2M)
    (r1x : K1 ≅ X1) (r1y : K1 ≅ Y1) (r2x : K2 ≅ X2) (r2y : K2 ≅ Y2)
    (I1y : Y0 ≅ Y1) (Gxy : Y0 ≅ Y2)
    (hol1 : Y1 ≅ Z1') (set1 : Z1' ≅ Z1) (hol2 : Y2 ≅ Z2') (set2 : Z2' ≅ Z2)
    (InclY : W ≅ Z1) (PsiY : W ≅ Z2)
    (hA1 : i1x ≪≫ incl1 = incl1_comp)
    (hA2 : gxx ≪≫ incl2 = gx_comp)
    (hB : i1x.inv ≫ gxx.hom ≫ r2x.inv ≫ r2y.hom = r1x.inv ≫ r1y.hom ≫ I1y.inv ≫ Gxy.hom)
    (hC : I1y.inv ≫ Gxy.hom ≫ (hol2 ≪≫ set2).hom =
      (hol1 ≪≫ set1).hom ≫ InclY.inv ≫ PsiY.hom) :
    (incl1_comp.symm ≪≫ gx_comp) ≪≫ (incl2.symm ≪≫ r2x.symm ≪≫ r2y ≪≫ hol2 ≪≫ set2) =
      (incl1.symm ≪≫ (r1x.symm ≪≫ r1y) ≪≫ hol1 ≪≫ set1) ≪≫ (InclY.symm ≪≫ PsiY) := by
  subst hA1; subst hA2
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]
  have hB' : (i1x.inv ≫ gxx.hom ≫ r2x.inv ≫ r2y.hom) ≫ hol2.hom ≫ set2.hom =
      (r1x.inv ≫ r1y.hom ≫ I1y.inv ≫ Gxy.hom) ≫ hol2.hom ≫ set2.hom :=
    congrArg (· ≫ hol2.hom ≫ set2.hom) hB
  have hC' : I1y.inv ≫ Gxy.hom ≫ hol2.hom ≫ set2.hom =
      hol1.hom ≫ set1.hom ≫ InclY.inv ≫ PsiY.hom := by
    simpa only [Iso.trans_hom, Category.assoc] using hC
  simp only [Category.assoc] at hB'
  rw [hB', hC']

/-- Graded local homology isomorphism
`H_k(plaqueU D₁ x rMax | x) ≅ H_k(plaqueU D₂ (ψ x) rMax | ψ x)` induced by a
bracket-intertwining map `ψ`. -/
def inducedUnstableIsoDeg {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    localHomology (ModuleCat.of ℚ ℚ)
        ({⟨x, D₁.mem_plaqueU_self x D₁.hrMax_pos⟩} : Set (D₁.plaqueU x D₁.rMax)) k ≅
      localHomology (ModuleCat.of ℚ ℚ)
        ({⟨ψ x, D₂.mem_plaqueU_self (ψ x) D₂.hrMax_pos⟩} :
          Set (D₂.plaqueU (ψ x) D₂.rMax)) k :=
  let r := hψ.2.2.choose
  have hr_spec := hψ.2.2.choose_spec
  have hr_pos : 0 < r := hr_spec.1
  have hr1_le : r ≤ D₁.rMax := hr_spec.2.1.trans
    (D₁.hr₀_le.trans (by linarith [D₁.hrHol_le, D₁.hrHol_pos, D₁.hrMax_pos]))
  have hr2_map : ∀ a b, dist a b < r →
      dist (ψ a) (ψ b) < D₂.rMax ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b) := fun a b hab ↦
    ⟨(hr_spec.2.2.2.1 a b hab).1.trans_le
      (D₂.hr₀_le.trans (by linarith [D₂.hrHol_le, D₂.hrHol_pos, D₂.hrMax_pos])),
      (hr_spec.2.2.2.1 a b hab).2⟩
  let ux : D₁.plaqueU x r := ⟨x, D₁.mem_plaqueU_self x hr_pos⟩
  (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
    (D₁.isOpenEmbedding_plaqueUIncl x hr1_le) ux k).symm ≪≫
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (isOpenEmbedding_plaqueMap_of_br x hr2_map) ux k

/-- Radius-independence of `inducedUnstableIsoDeg`: any smaller radius `0 < r ≤ D₁.rMax` on
which `ψ` maps `plaqueU D₁ x r` into `plaqueU D₂ (ψ x) D₂.rMax` yields the same isomorphism. -/
lemma inducedUnstableIsoDeg_eq_of_radius {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ D₁.rMax)
    (hmap : ∀ a b, dist a b < r →
      dist (ψ a) (ψ b) < D₂.rMax ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b)) :
    inducedUnstableIsoDeg hψ x k =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D₁.isOpenEmbedding_plaqueUIncl x hr1) ⟨x, D₁.mem_plaqueU_self x hr0⟩ k).symm ≪≫
      localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_plaqueMap_of_br x hmap) ⟨x, D₁.mem_plaqueU_self x hr0⟩ k := by
  let rc := hψ.2.2.choose
  have hrc := hψ.2.2.choose_spec
  let rm := min r rc
  have hrm_pos : 0 < rm := lt_min hr0 hrc.1
  have hrm_le_r : rm ≤ r := min_le_left _ _
  have hrm_le_rc : rm ≤ rc := min_le_right _ _
  have hcmp : ∀ {r' : ℝ} (hr'0 : 0 < r') (hr'1 : r' ≤ D₁.rMax) (hrm_le : rm ≤ r')
      (hm' : ∀ a b, dist a b < r' →
        dist (ψ a) (ψ b) < D₂.rMax ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b)),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D₁.isOpenEmbedding_plaqueUIncl x hr'1) ⟨x, D₁.mem_plaqueU_self x hr'0⟩ k).symm ≪≫
        localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (isOpenEmbedding_plaqueMap_of_br x hm') ⟨x, D₁.mem_plaqueU_self x hr'0⟩ k =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D₁.isOpenEmbedding_plaqueUIncl x (hrm_le.trans hr'1))
          ⟨x, D₁.mem_plaqueU_self x hrm_pos⟩ k).symm ≪≫
        localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (isOpenEmbedding_plaqueMap_of_br x (fun a b h ↦ hm' a b (h.trans_le hrm_le)))
          ⟨x, D₁.mem_plaqueU_self x hrm_pos⟩ k := by
    intro r' hr'0 hr'1 hrm_le hm'
    have h1 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ)
      (D₁.isOpenEmbedding_plaqueUIncl x hrm_le) (D₁.isOpenEmbedding_plaqueUIncl x hr'1)
      ⟨x, D₁.mem_plaqueU_self x hrm_pos⟩ k
    have h2 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ)
      (D₁.isOpenEmbedding_plaqueUIncl x hrm_le) (isOpenEmbedding_plaqueMap_of_br x hm')
      ⟨x, D₁.mem_plaqueU_self x hrm_pos⟩ k
    exact iso_cancel_left _ _ _ h1 h2
  exact (hcmp hrc.1 (hrc.2.1.trans (D₁.hr₀_le.trans
    (by linarith [D₁.hrHol_le, D₁.hrHol_pos, D₁.hrMax_pos]))) hrm_le_rc
    (fun a b hab ↦ ⟨(hrc.2.2.2.1 a b hab).1.trans_le
      (D₂.hr₀_le.trans (by linarith [D₂.hrHol_le, D₂.hrHol_pos, D₂.hrMax_pos])),
      (hrc.2.2.2.1 a b hab).2⟩)).trans (hcmp hr0 hr1 hrm_le_r hmap).symm

lemma IsBracketIntertwining.dimU_eq {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) : D₁.dimU = D₂.dimU := by
  have h1 := (D₁.uniform_plaque_dims 0 D₁.hrMax_pos le_rfl
    ⟨0, D₁.mem_plaqueU_self 0 D₁.hrMax_pos⟩ ⟨0, D₁.mem_plaqueS_self 0 D₁.hrMax_pos⟩).1
  have h2 := (D₂.uniform_plaque_dims (ψ 0) D₂.hrMax_pos le_rfl
    ⟨ψ 0, D₂.mem_plaqueU_self (ψ 0) D₂.hrMax_pos⟩
    ⟨ψ 0, D₂.mem_plaqueS_self (ψ 0) D₂.hrMax_pos⟩).2.2.1
  have hfin : Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ)
      ({⟨ψ 0, D₂.mem_plaqueU_self (ψ 0) D₂.hrMax_pos⟩} :
        Set (D₂.plaqueU (ψ 0) D₂.rMax)) D₁.dimU : ModuleCat.{0} ℚ) = 1 := by
    rw [← LinearEquiv.finrank_eq (inducedUnstableIsoDeg hψ 0 D₁.dimU).toLinearEquiv]
    exact h1
  by_contra hne
  have hsub := ModuleCat.subsingleton_of_isZero (h2 D₁.dimU hne)
  have h0 : Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ)
      ({⟨ψ 0, D₂.mem_plaqueU_self (ψ 0) D₂.hrMax_pos⟩} :
        Set (D₂.plaqueU (ψ 0) D₂.rMax)) D₁.dimU : ModuleCat.{0} ℚ) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/-- Canonical isomorphism `D₁.uFiber x ≅ D₂.uFiber (ψ x)` induced by a bracket-intertwining
map `ψ`. -/
def inducedUnstableIso {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) (x : EuclideanSpace ℝ (Fin n)) :
    D₁.uFiber x ≅ D₂.uFiber (ψ x) :=
  inducedUnstableIsoDeg hψ x D₁.dimU ≪≫
    eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) hψ.dimU_eq)

lemma inducedUnstableIsoDeg_refl (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    inducedUnstableIsoDeg (IsBracketIntertwining.refl D) x k = Iso.refl _ := by
  have hmap : ∀ a b : EuclideanSpace ℝ (Fin n), dist a b < D.rMax →
      dist ((Homeomorph.refl _) a) ((Homeomorph.refl _) b) < D.rMax ∧
        (Homeomorph.refl _) (D.br a b) = D.br ((Homeomorph.refl _) a) ((Homeomorph.refl _) b) :=
    fun _ _ h ↦ ⟨h, rfl⟩
  rw [inducedUnstableIsoDeg_eq_of_radius (IsBracketIntertwining.refl D) x k
    D.hrMax_pos le_rfl hmap]
  have heq :
      localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl x le_rfl) ⟨x, D.mem_plaqueU_self x D.hrMax_pos⟩ k =
      localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_plaqueMap_of_br x hmap) ⟨x, D.mem_plaqueU_self x D.hrMax_pos⟩ k := by
    ext : 1
    simp only [localHomologyIsoOfIsOpenEmbedding_hom]
    rfl
  rw [heq]
  exact Iso.symm_self_id _

@[simp]
lemma inducedUnstableIso_refl (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n)) :
    inducedUnstableIso (IsBracketIntertwining.refl D) x = Iso.refl (D.uFiber x) := by
  ext : 1
  change (inducedUnstableIsoDeg (IsBracketIntertwining.refl D) x D.dimU ≪≫
    eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _)
      (IsBracketIntertwining.refl D).dimU_eq)).hom = 𝟙 _
  rw [inducedUnstableIsoDeg_refl]
  exact Category.id_comp _

lemma inducedUnstableIsoDeg_trans {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂} {D₃ : ToralLocalBracket f₃ fLift₃ A₃}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBracketIntertwining D₁ D₂ ψ₁) (h₂ : IsBracketIntertwining D₂ D₃ ψ₂)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    inducedUnstableIsoDeg (h₁.trans h₂) x k =
      inducedUnstableIsoDeg h₁ x k ≪≫ inducedUnstableIsoDeg h₂ (ψ₁ x) k := by
  have ⟨hu1, _, r₁, hr₁, hr11, hr12, h1f, _⟩ := h₁
  have ⟨_, _, r₂, hr₂, hr22, hr23, h2f, _⟩ := h₂
  obtain ⟨d, hd_pos, hd⟩ := Metric.uniformContinuous_iff.mp hu1 r₂ hr₂
  let r : ℝ := min r₁ d
  have hr_pos : 0 < r := lt_min hr₁ hd_pos
  have hr_le1 : r ≤ D₁.rMax := (min_le_left _ _).trans
    (hr11.trans (D₁.hr₀_le.trans (by linarith [D₁.hrHol_le, D₁.hrHol_pos, D₁.hrMax_pos])))
  have hr2_le : r₂ ≤ D₂.rMax :=
    hr22.trans (D₂.hr₀_le.trans (by linarith [D₂.hrHol_le, D₂.hrHol_pos, D₂.hrMax_pos]))
  have hm1_r2 : ∀ a b, dist a b < r →
      dist (ψ₁ a) (ψ₁ b) < r₂ ∧ ψ₁ (D₁.br a b) = D₂.br (ψ₁ a) (ψ₁ b) := fun a b hab ↦
    ⟨hd (hab.trans_le (min_le_right _ _)), (h1f a b (hab.trans_le (min_le_left _ _))).2⟩
  have hm1_max : ∀ a b, dist a b < r →
      dist (ψ₁ a) (ψ₁ b) < D₂.rMax ∧ ψ₁ (D₁.br a b) = D₂.br (ψ₁ a) (ψ₁ b) := fun a b hab ↦
    ⟨(hm1_r2 a b hab).1.trans_le hr2_le, (hm1_r2 a b hab).2⟩
  have hm2_max : ∀ a b, dist a b < r₂ →
      dist (ψ₂ a) (ψ₂ b) < D₃.rMax ∧ ψ₂ (D₂.br a b) = D₃.br (ψ₂ a) (ψ₂ b) := fun a b hab ↦
    ⟨(h2f a b hab).1.trans_le
      (D₃.hr₀_le.trans (by linarith [D₃.hrHol_le, D₃.hrHol_pos, D₃.hrMax_pos])),
      (h2f a b hab).2⟩
  have hm12_max : ∀ a b, dist a b < r →
      dist ((ψ₁.trans ψ₂) a) ((ψ₁.trans ψ₂) b) < D₃.rMax ∧
        (ψ₁.trans ψ₂) (D₁.br a b) = D₃.br ((ψ₁.trans ψ₂) a) ((ψ₁.trans ψ₂) b) :=
    fun a b hab ↦ by
      have h1' := hm1_r2 a b hab
      have h2' := hm2_max (ψ₁ a) (ψ₁ b) h1'.1
      exact ⟨h2'.1, by simp only [Homeomorph.trans_apply, h1'.2, h2'.2]⟩
  rw [inducedUnstableIsoDeg_eq_of_radius (h₁.trans h₂) x k hr_pos hr_le1 hm12_max,
    inducedUnstableIsoDeg_eq_of_radius h₁ x k hr_pos hr_le1 hm1_max,
    inducedUnstableIsoDeg_eq_of_radius h₂ (ψ₁ x) k hr₂ hr2_le hm2_max]
  have hfac1 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ)
    (isOpenEmbedding_plaqueMap_of_br x hm1_r2)
    (D₂.isOpenEmbedding_plaqueUIncl (ψ₁ x) hr2_le) ⟨x, D₁.mem_plaqueU_self x hr_pos⟩ k
  have hfac2 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ)
    (isOpenEmbedding_plaqueMap_of_br x hm1_r2)
    (isOpenEmbedding_plaqueMap_of_br (ψ₁ x) hm2_max)
    ⟨x, D₁.mem_plaqueU_self x hr_pos⟩ k
  exact iso_trans_cancel _ _ _ _ hfac1 hfac2

private lemma inducedUnstableIsoDeg_eqToIso_comm {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {D₃ : ToralLocalBracket f₃ fLift₃ A₃}
    {ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₂ : IsBracketIntertwining D₂ D₃ ψ₂) (y : EuclideanSpace ℝ (Fin n))
    {k₁ k₂ k₃ : ℕ} (h12 : k₁ = k₂) (h23 : k₂ = k₃) :
    inducedUnstableIsoDeg h₂ y k₁ ≪≫
        eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) (h12.trans h23)) =
      eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) h12) ≪≫
        inducedUnstableIsoDeg h₂ y k₂ ≪≫
        eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) h23) := by
  subst h12; subst h23; simp

lemma inducedUnstableIso_trans {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂} {D₃ : ToralLocalBracket f₃ fLift₃ A₃}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBracketIntertwining D₁ D₂ ψ₁) (h₂ : IsBracketIntertwining D₂ D₃ ψ₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    inducedUnstableIso (h₁.trans h₂) x =
      inducedUnstableIso h₁ x ≪≫ inducedUnstableIso h₂ (ψ₁ x) := by
  have hcomm := inducedUnstableIsoDeg_eqToIso_comm h₂ (ψ₁ x) h₁.dimU_eq h₂.dimU_eq
  have hstep :
      (inducedUnstableIsoDeg h₁ x D₁.dimU ≪≫ inducedUnstableIsoDeg h₂ (ψ₁ x) D₁.dimU) ≪≫
        eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) (h₁.trans h₂).dimU_eq) =
      (inducedUnstableIsoDeg h₁ x D₁.dimU ≪≫
        eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) h₁.dimU_eq)) ≪≫
      (inducedUnstableIsoDeg h₂ (ψ₁ x) D₂.dimU ≪≫
        eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) h₂.dimU_eq)) := by
    calc _ = inducedUnstableIsoDeg h₁ x D₁.dimU ≪≫
            (inducedUnstableIsoDeg h₂ (ψ₁ x) D₁.dimU ≪≫
              eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _)
                (h₁.dimU_eq.trans h₂.dimU_eq))) := Iso.trans_assoc _ _ _
      _ = inducedUnstableIsoDeg h₁ x D₁.dimU ≪≫
            (eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) h₁.dimU_eq) ≪≫
              inducedUnstableIsoDeg h₂ (ψ₁ x) D₂.dimU ≪≫
              eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) h₂.dimU_eq)) :=
            congrArg (_ ≪≫ ·) hcomm
      _ = _ := by simp only [Iso.trans_assoc]
  change inducedUnstableIsoDeg (h₁.trans h₂) x D₁.dimU ≪≫ _ = _
  rw [inducedUnstableIsoDeg_trans h₁ h₂ x D₁.dimU]
  exact hstep

lemma inducedUnstableIso_congr {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBracketIntertwining D₁ D₂ ψ₁) (h₂ : IsBracketIntertwining D₁ D₂ ψ₂)
    (heq : ψ₁ = ψ₂) (x : EuclideanSpace ℝ (Fin n)) :
    inducedUnstableIso h₁ x =
      inducedUnstableIso h₂ x ≪≫ eqToIso (by rw [heq]) := by
  subst heq; simp

private lemma localTransport_conj_eqToIso (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀)
    {K : Set (D.plaqueU x D.rHol)} (hKc : IsCompact K) (hKconn : _root_.IsConnected K)
    (hux : (⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩ : D.plaqueU x D.rHol) ∈ K)
    (huy : D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos]) ∈ K)
    {k : ℕ} (hk : k = D.dimU) :
    eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) hk) ≪≫
      D.localTransport hxy ≪≫
      eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) hk.symm) =
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl x (D.hrHol_le.trans (by linarith [D.hrMax_pos])))
        ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩ k).symm ≪≫
      (@asIso (ModuleCat.{0} ℚ) _ _ _ (localHomologyRestriction (ModuleCat.of ℚ ℚ)
        (Set.singleton_subset_iff.2 hux) k)
        (hk ▸ D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos
          (D.hrHol_le.trans (by linarith [D.hrMax_pos])) hKc hKconn hux)).symm ≪≫
      @asIso (ModuleCat.{0} ℚ) _ _ _ (localHomologyRestriction (ModuleCat.of ℚ ℚ)
        (Set.singleton_subset_iff.2 huy) k)
        (hk ▸ D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos
          (D.hrHol_le.trans (by linarith [D.hrMax_pos])) hKc hKconn huy) ≪≫
      localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) (D.isOpenEmbedding_holU hxy)
        (D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])) k ≪≫
      localHomologySetEqIso (by
        have hhol_uy : D.holU hxy
            (D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])) =
            ⟨y, D.mem_plaqueU_self y D.hrMax_pos⟩ := by
          apply Subtype.ext
          have hyx0 : dist y x < D.δ₀ := by rw [dist_comm]; linarith [hxy, D.hr₀_lt_δ₀]
          have hbyy : dist (D.br y x) y < D.δ₀ := by
            have h1 := (D.hr₀_br y x (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])).1
            linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
          exact (D.br_left_absorb hyx0 (by simpa using D.hδ₀_pos) hbyy).trans (D.br_self y)
        rw [hhol_uy]) k := by
  subst hk
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos
    (D.hrHol_le.trans (by linarith [D.hrMax_pos])) hKc hKconn hux
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos
    (D.hrHol_le.trans (by linarith [D.hrMax_pos])) hKc hKconn huy
  simpa only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, D.plaqueCompareIso_def,
    Iso.trans_assoc] using D.localTransport_eq_of_isCompact_isConnected hxy hKc hKconn hux huy

/-- **Local transport naturality**: every bracket-intertwining map `ψ` intertwines
`localTransport` on a uniform small step radius `δ > 0`. -/
theorem inducedUnstableIso_natural_localTransport {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) :
    ∃ δ > 0, ∀ (x y : EuclideanSpace ℝ (Fin n)) (_ : dist x y ≤ δ),
        ∃ (h1 : dist x y ≤ D₁.r₀) (h2 : dist (ψ x) (ψ y) ≤ D₂.r₀),
          inducedUnstableIso hψ x ≪≫ D₂.localTransport h2 =
            D₁.localTransport h1 ≪≫ inducedUnstableIso hψ y := by
  have ⟨_, _, r_b, hr_b_pos, hr_b1, hr_b2, hfwd, _⟩ := hψ
  let r₁ : ℝ := r_b / 2
  have hr₁_pos : 0 < r₁ := half_pos hr_b_pos
  have hr₁_lt_rb : r₁ < r_b := half_lt_self hr_b_pos
  have hr₁_hol : r₁ ≤ D₁.rHol := by linarith [hr_b1, D₁.hr₀_le, D₁.hr₀_pos, D₁.hrHol_pos]
  have h1_hm : D₁.rHol ≤ D₁.rMax := D₁.hrHol_le.trans (by linarith [D₁.hrMax_pos])
  have h2_hm : D₂.rHol ≤ D₂.rMax := D₂.hrHol_le.trans (by linarith [D₂.hrMax_pos])
  have hr₁_max : r₁ ≤ D₁.rMax := hr₁_hol.trans h1_hm
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := D₁.hbr_unif r₁ hr₁_pos
  let ρ : ℝ := min r₁ d₁
  have hρ_pos : 0 < ρ := lt_min hr₁_pos hd₁_pos
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := D₁.hbr_unif ρ hρ_pos
  let δ : ℝ := min (r_b / 3) (min (d₁ / 2) (d₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (half_pos hd₁_pos) (half_pos hd₂_pos))
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  have hδ_rb : δ < r_b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 : dist x y ≤ D₁.r₀ := (hxy.trans_lt hδ_rb).le.trans hr_b1
  have h2 : dist (ψ x) (ψ y) ≤ D₂.r₀ := (hfwd x y (hxy.trans_lt hδ_rb)).1.le
  refine ⟨h1, h2, ?_⟩
  have hδ_d1 : δ < d₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_d2 : δ < d₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hδ_d0 : δ < D₁.δ₀ := hδ_rb.trans (hr_b1.trans_lt D₁.hr₀_lt_δ₀)
  have hmap_hol : ∀ a b, dist a b < r₁ →
      dist (ψ a) (ψ b) < D₂.rHol ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b) := fun a b hab ↦
    ⟨(hfwd a b (hab.trans hr₁_lt_rb)).1.trans
      (by linarith [D₂.hr₀_le, D₂.hr₀_pos, D₂.hrHol_pos]),
      (hfwd a b (hab.trans hr₁_lt_rb)).2⟩
  have hmap_max : ∀ a b, dist a b < r₁ →
      dist (ψ a) (ψ b) < D₂.rMax ∧ ψ (D₁.br a b) = D₂.br (ψ a) (ψ b) := fun a b hab ↦
    ⟨(hmap_hol a b hab).1.trans_le h2_hm, (hmap_hol a b hab).2⟩
  -- Build compact connected `K₀ ⊆ plaqueU D₁ x r₁` containing `x` and `[y, x]`.
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := closedBall x δ
  have hB₁_c : IsCompact B₁ := isCompact_closedBall x δ
  have hB₁_conn : _root_.IsConnected B₁ :=
    (convex_closedBall x δ).isConnected ⟨x, mem_closedBall_self hδ_pos.le⟩
  have hbr_in : ∀ w ∈ B₁, dist (D₁.br w x) x < r₁ := fun w hw ↦ by
    have hwx : dist w x ≤ δ := mem_closedBall.mp hw
    simpa [D₁.br_self] using hd₁ w x x x (hwx.trans_lt hδ_d0) (by simpa using D₁.hδ₀_pos)
      (hwx.trans_lt hδ_d1) (by simpa using hd₁_pos)
  let φ₁ : EuclideanSpace ℝ (Fin n) → D₁.plaqueU x r₁ := fun w ↦
    if h : dist w x ≤ δ then
      ⟨D₁.br w x, hbr_in w (mem_closedBall.mpr h), D₁.br_left_absorb (h.trans_lt hδ_d0)
        (h.trans_lt hδ_d0) ((hbr_in w (mem_closedBall.mpr h)).trans
          (hr₁_max.trans_lt D₁.hrMax_lt_δ₀))⟩
    else ⟨x, D₁.mem_plaqueU_self x hr₁_pos⟩
  have hφ₁_res : Continuous (B₁.domRestrict φ₁) := by
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘ B₁.domRestrict φ₁) = fun w : B₁ ↦ D₁.br w.1 x := by
      funext w
      have hw : dist w.1 x ≤ δ := mem_closedBall.mp w.2
      change (if h : dist w.1 x ≤ δ then
        (⟨D₁.br w.1 x, _⟩ : D₁.plaqueU x r₁)
        else ⟨x, D₁.mem_plaqueU_self x hr₁_pos⟩).1 = D₁.br w.1 x
      rw [dite_eq_left hw]
    rw [hval]
    exact (D₁.continuousOn_projPlaqueU x).comp_continuous continuous_subtype_val fun w ↦ by
      have hw : dist w.1 x ≤ δ := mem_closedBall.mp w.2
      change dist w.1 x ≤ 2 * D₁.r₀
      linarith [hw, hδ_rb, hr_b1, D₁.hr₀_pos]
  have hφ₁_contOn : ContinuousOn φ₁ B₁ := continuousOn_iff_continuous_domRestrict.mpr hφ₁_res
  let K₀ : Set (D₁.plaqueU x r₁) := φ₁ '' B₁
  have hK₀c : IsCompact K₀ := hB₁_c.image_of_continuousOn hφ₁_contOn
  have hK₀conn : _root_.IsConnected K₀ := hB₁_conn.image φ₁ hφ₁_contOn
  let u0x : D₁.plaqueU x r₁ := ⟨x, D₁.mem_plaqueU_self x hr₁_pos⟩
  have hyB₁ : y ∈ B₁ := by rw [mem_closedBall, dist_comm]; exact hxy
  let u0y : D₁.plaqueU x r₁ := φ₁ y
  have hu0y_val : u0y.1 = D₁.br y x := by
    have hyx : dist y x ≤ δ := by rw [dist_comm]; exact hxy
    simp [u0y, φ₁, hyx]
  have hu0x : u0x ∈ K₀ := ⟨x, mem_closedBall_self hδ_pos.le, by
    have h0 : dist x x ≤ δ := by rw [dist_self]; exact hδ_pos.le
    simp only [φ₁, h0, ↓reduceDIte]
    exact Subtype.ext (D₁.br_self x)⟩
  have hu0y : u0y ∈ K₀ := ⟨y, hyB₁, rfl⟩
  -- Open embeddings `i₁ : plaqueU D₁ x r₁ → plaqueU D₁ x rHol` and
  -- `g_x : plaqueU D₁ x r₁ → plaqueU D₂ (ψ x) rHol`.
  let i₁_fn : D₁.plaqueU x r₁ → D₁.plaqueU x D₁.rHol := D₁.plaqueUIncl x hr₁_hol
  have hi₁ : IsOpenEmbedding i₁_fn := D₁.isOpenEmbedding_plaqueUIncl x hr₁_hol
  let gx_fn : D₁.plaqueU x r₁ → D₂.plaqueU (ψ x) D₂.rHol := fun u ↦
    ⟨ψ u.1, (hmap_hol u.1 x u.2.1).1, by rw [← (hmap_hol u.1 x u.2.1).2, u.2.2]⟩
  have hgx : IsOpenEmbedding gx_fn := isOpenEmbedding_plaqueMap_of_br x hmap_hol
  let j_i1 : C(D₁.plaqueU x r₁, D₁.plaqueU x D₁.rHol) := ⟨i₁_fn, hi₁.continuous⟩
  let j_gx : C(D₁.plaqueU x r₁, D₂.plaqueU (ψ x) D₂.rHol) := ⟨gx_fn, hgx.continuous⟩
  let K₁ : Set (D₁.plaqueU x D₁.rHol) := j_i1 '' K₀
  let K₂ : Set (D₂.plaqueU (ψ x) D₂.rHol) := j_gx '' K₀
  have hK₁c : IsCompact K₁ := hK₀c.image j_i1.continuous
  have hK₁conn : _root_.IsConnected K₁ := hK₀conn.image j_i1 j_i1.continuous.continuousOn
  have hK₂c : IsCompact K₂ := hK₀c.image j_gx.continuous
  have hK₂conn : _root_.IsConnected K₂ := hK₀conn.image j_gx j_gx.continuous.continuousOn
  have hi1_x : i₁_fn u0x = ⟨x, D₁.mem_plaqueU_self x D₁.hrHol_pos⟩ := rfl
  have hi1_y : i₁_fn u0y = D₁.projPlaqueU x y (by rw [dist_comm]; linarith [h1, D₁.hr₀_pos]) :=
    Subtype.ext hu0y_val
  have hgx_x : gx_fn u0x = ⟨ψ x, D₂.mem_plaqueU_self (ψ x) D₂.hrHol_pos⟩ := rfl
  have hgx_y : gx_fn u0y =
      D₂.projPlaqueU (ψ x) (ψ y) (by rw [dist_comm]; linarith [h2, D₂.hr₀_pos]) := by
    apply Subtype.ext
    change ψ u0y.1 = D₂.br (ψ y) (ψ x)
    rw [hu0y_val]
    exact (hfwd y x (by rw [dist_comm]; exact hxy.trans_lt hδ_rb)).2
  have hu1x : (⟨x, D₁.mem_plaqueU_self x D₁.hrHol_pos⟩ : D₁.plaqueU x D₁.rHol) ∈ K₁ :=
    ⟨u0x, hu0x, hi1_x⟩
  have hu1y : D₁.projPlaqueU x y (by rw [dist_comm]; linarith [h1, D₁.hr₀_pos]) ∈ K₁ :=
    ⟨u0y, hu0y, hi1_y⟩
  have hu2x : (⟨ψ x, D₂.mem_plaqueU_self (ψ x) D₂.hrHol_pos⟩ : D₂.plaqueU (ψ x) D₂.rHol) ∈ K₂ :=
    ⟨u0x, hu0x, hgx_x⟩
  have hu2y : D₂.projPlaqueU (ψ x) (ψ y) (by rw [dist_comm]; linarith [h2, D₂.hr₀_pos]) ∈ K₂ :=
    ⟨u0y, hu0y, hgx_y⟩
  -- Reduce to degree `k := D₁.dimU` by cancelling the trailing `eqToIso`.
  let k : ℕ := D₁.dimU
  have hk : k = D₂.dimU := hψ.dimU_eq
  suffices hdeg :
      inducedUnstableIsoDeg hψ x k ≪≫
        (eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) hk) ≪≫
          D₂.localTransport h2 ≪≫
          eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) hk.symm)) =
      D₁.localTransport h1 ≪≫ inducedUnstableIsoDeg hψ y k by
    dsimp only [inducedUnstableIso]
    have := congrArg (· ≪≫ eqToIso (congrArg (localHomology (ModuleCat.of ℚ ℚ) _) hk)) hdeg
    simpa [Iso.trans_assoc] using this
  -- Rewrite `localTransport`s using `K₁`, `K₂` and `inducedUnstableIsoDeg` using radius `r₁`.
  rw [localTransport_conj_eqToIso D₂ h2 hK₂c hK₂conn hu2x hu2y hk,
    D₁.localTransport_eq_of_isCompact_isConnected h1 hK₁c hK₁conn hu1x hu1y,
    inducedUnstableIsoDeg_eq_of_radius hψ x k hr₁_pos hr₁_max hmap_max,
    inducedUnstableIsoDeg_eq_of_radius hψ y k hr₁_pos hr₁_max hmap_max]
  -- Piece A: factor `incl_{r₁→rMax}` through `i₁` and `ψ_map_x` through `gx`.
  have hfac_i1 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ) hi₁
    (D₁.isOpenEmbedding_plaqueUIncl x h1_hm) u0x k
  have hfac_gx := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ) hgx
    (D₂.isOpenEmbedding_plaqueUIncl (ψ x) h2_hm) u0x k
  -- Piece B: commute `i₁` and `gx` past the compact connected restriction maps via `K₀`.
  have hpre_i1 : j_i1 ⁻¹' K₁ = K₀ := hi₁.injective.preimage_image K₀
  have hpre_gx : j_gx ⁻¹' K₂ = K₀ := hgx.injective.preimage_image K₀
  have hiso_mi1 : IsIso (localHomologyMap (ModuleCat.of ℚ ℚ) j_i1 hpre_i1.subset k) :=
    isIso_localHomologyMap (ModuleCat.of ℚ ℚ) j_i1 hi₁ hpre_i1 hK₁c.isClosed
      (Set.image_subset_range _ _) k
  have hiso_mgx : IsIso (localHomologyMap (ModuleCat.of ℚ ℚ) j_gx hpre_gx.subset k) :=
    isIso_localHomologyMap (ModuleCat.of ℚ ℚ) j_gx hgx hpre_gx hK₂c.isClosed
      (Set.image_subset_range _ _) k
  have hiso_r1x : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu1x) k) :=
    D₁.isIso_localHomologyRestriction_plaqueU x D₁.hrHol_pos h1_hm hK₁c hK₁conn hu1x
  have hiso_r1y : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu1y) k) :=
    D₁.isIso_localHomologyRestriction_plaqueU x D₁.hrHol_pos h1_hm hK₁c hK₁conn hu1y
  have hiso_r2x : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu2x) k) := by
    rw [hk]
    exact D₂.isIso_localHomologyRestriction_plaqueU (ψ x) D₂.hrHol_pos h2_hm hK₂c hK₂conn hu2x
  have hiso_r2y : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu2y) k) := by
    rw [hk]
    exact D₂.isIso_localHomologyRestriction_plaqueU (ψ x) D₂.hrHol_pos h2_hm hK₂c hK₂conn hu2y
  have hsq1x :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu0x) k ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hi₁ u0x k).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) j_i1 hpre_i1.subset k ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu1x) k := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  let I1y := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hi₁ u0y k ≪≫
    localHomologySetEqIso (by rw [hi1_y]) k
  let Gxy := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgx u0y k ≪≫
    localHomologySetEqIso (by rw [hgx_y]) k
  have hsq1y :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu0y) k ≫ I1y.hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) j_i1 hpre_i1.subset k ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu1y) k := by
    simp only [I1y, Iso.trans_hom, localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hsq2x :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu0x) k ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgx u0x k).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) j_gx hpre_gx.subset k ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu2x) k := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hsq2y :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu0y) k ≫ Gxy.hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) j_gx hpre_gx.subset k ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu2y) k := by
    simp only [Gxy, Iso.trans_hom, localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hiso_r0x : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu0x) k) := by
    have hcomp_iso : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
        (Set.singleton_subset_iff.2 hu0x) k ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hi₁ u0x k).hom) := by
      rw [hsq1x]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_mi1 hiso_r1x
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _ hcomp_iso
  let r1x_iso := @asIso (ModuleCat.{0} ℚ) _ _ _
    (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu1x) k) hiso_r1x
  let r1y_iso := @asIso (ModuleCat.{0} ℚ) _ _ _
    (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu1y) k) hiso_r1y
  let r2x_iso := @asIso (ModuleCat.{0} ℚ) _ _ _
    (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu2x) k) hiso_r2x
  let r2y_iso := @asIso (ModuleCat.{0} ℚ) _ _ _
    (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu2y) k) hiso_r2y
  have hB := iso_pieceB
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hi₁ u0x k)
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgx u0x k)
    I1y Gxy
    (@asIso (ModuleCat.{0} ℚ) _ _ _ _ hiso_mi1)
    (@asIso (ModuleCat.{0} ℚ) _ _ _ _ hiso_mgx)
    (@asIso (ModuleCat.{0} ℚ) _ _ _ _ hiso_r0x)
    r1x_iso r2x_iso
    (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu0y) k)
    r1y_iso.hom r2y_iso.hom hsq1x hsq1y hsq2x hsq2y
  -- Piece C: compare holonomies on open neighborhood `U := {u | dist u.1 y < ρ} ⊆ plaqueU D₁ x r₁`.
  let U : Set (D₁.plaqueU x r₁) := {u | dist u.1 y < ρ}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  have hu0y_U : u0y ∈ U := by
    change dist u0y.1 y < ρ
    rw [hu0y_val]
    simpa [D₁.br_self] using hd₂ y y x y (by rw [dist_comm]; exact hxy.trans_lt hδ_d0)
      (by simpa using D₁.hδ₀_pos) (by simpa using hd₂_pos) (hxy.trans_lt hδ_d2)
  let uU : U := ⟨u0y, hu0y_U⟩
  let iU : U → D₁.plaqueU x r₁ := Subtype.val
  have hiU : IsOpenEmbedding iU := hU_open.isOpenEmbedding_subtypeVal
  have hU_br : ∀ u : U, dist (D₁.br u.1.1 y) y < r₁ := fun u ↦ by
    have huy : dist u.1.1 y < ρ := u.2
    have huy_d0 : dist u.1.1 y < D₁.δ₀ :=
      (huy.trans_le (min_le_left _ _)).trans (hr₁_max.trans_lt D₁.hrMax_lt_δ₀)
    simpa [D₁.br_self] using hd₁ u.1.1 y y y huy_d0 (by simpa using D₁.hδ₀_pos)
      (huy.trans_le (min_le_right _ _)) (by simpa using hd₁_pos)
  let hU : U → D₁.plaqueU y r₁ := fun u ↦
    ⟨D₁.br u.1.1 y, hU_br u, D₁.br_left_absorb
      ((u.2.trans_le (min_le_left _ _)).trans (hr₁_max.trans_lt D₁.hrMax_lt_δ₀))
      ((u.2.trans_le (min_le_left _ _)).trans (hr₁_max.trans_lt D₁.hrMax_lt_δ₀))
      ((hU_br u).trans (hr₁_max.trans_lt D₁.hrMax_lt_δ₀))⟩
  have hhU_comp : D₁.plaqueUIncl y hr₁_max ∘ hU = D₁.holU h1 ∘ i₁_fn ∘ iU := rfl
  have hhU : IsOpenEmbedding hU :=
    (IsOpenEmbedding.of_comp_iff hU (D₁.isOpenEmbedding_plaqueUIncl y hr₁_max)).mp
      (by rw [hhU_comp]; exact ((D₁.isOpenEmbedding_holU h1).comp hi₁).comp hiU)
  let ψy_fn : D₁.plaqueU y r₁ → D₂.plaqueU (ψ y) D₂.rMax := fun u ↦
    ⟨ψ u.1, (hmap_max u.1 y u.2.1).1, by rw [← (hmap_max u.1 y u.2.1).2, u.2.2]⟩
  have hψy : IsOpenEmbedding ψy_fn := isOpenEmbedding_plaqueMap_of_br y hmap_max
  have hψy_comp : ψy_fn ∘ hU = D₂.holU h2 ∘ gx_fn ∘ iU := by
    funext u
    apply Subtype.ext
    change ψ (D₁.br u.1.1 y) = D₂.br (ψ u.1.1) (ψ y)
    exact (hfwd u.1.1 y ((u.2.trans_le (min_le_left _ _)).trans hr₁_lt_rb)).2
  have hhU_uU : hU uU = ⟨y, D₁.mem_plaqueU_self y hr₁_pos⟩ := by
    apply Subtype.ext
    change D₁.br u0y.1 y = y
    rw [hu0y_val]
    have hyx0 : dist y x < D₁.δ₀ := by rw [dist_comm]; exact hxy.trans_lt hδ_d0
    have hbyy : dist (D₁.br y x) y < D₁.δ₀ := by
      rw [← hu0y_val]
      exact (hu0y_U.trans_le (min_le_left _ _)).trans (hr₁_max.trans_lt D₁.hrMax_lt_δ₀)
    exact (D₁.br_left_absorb hyx0 (by simpa using D₁.hδ₀_pos) hbyy).trans (D₁.br_self y)
  have hhol1 : D₁.holU h1
      (D₁.projPlaqueU x y (by rw [dist_comm]; linarith [h1, D₁.hr₀_pos])) =
      ⟨y, D₁.mem_plaqueU_self y D₁.hrMax_pos⟩ := by
    apply Subtype.ext
    have hyx0 : dist y x < D₁.δ₀ := by rw [dist_comm]; linarith [h1, D₁.hr₀_lt_δ₀]
    have hbyy : dist (D₁.br y x) y < D₁.δ₀ := by
      have h := (D₁.hr₀_br y x (by rw [dist_comm]; linarith [h1, D₁.hr₀_pos])).1
      linarith [h, D₁.hrHol_le, D₁.hrMax_lt_δ₀, D₁.hrMax_pos]
    exact (D₁.br_left_absorb hyx0 (by simpa using D₁.hδ₀_pos) hbyy).trans (D₁.br_self _)
  have hhol2 : D₂.holU h2
      (D₂.projPlaqueU (ψ x) (ψ y) (by rw [dist_comm]; linarith [h2, D₂.hr₀_pos])) =
      ⟨ψ y, D₂.mem_plaqueU_self (ψ y) D₂.hrMax_pos⟩ := by
    apply Subtype.ext
    have hyx0 : dist (ψ y) (ψ x) < D₂.δ₀ := by rw [dist_comm]; linarith [h2, D₂.hr₀_lt_δ₀]
    have hbyy : dist (D₂.br (ψ y) (ψ x)) (ψ y) < D₂.δ₀ := by
      have h := (D₂.hr₀_br (ψ y) (ψ x) (by rw [dist_comm]; linarith [h2, D₂.hr₀_pos])).1
      linarith [h, D₂.hrHol_le, D₂.hrMax_lt_δ₀, D₂.hrMax_pos]
    exact (D₂.br_left_absorb hyx0 (by simpa using D₂.hδ₀_pos) hbyy).trans (D₂.br_self _)
  let IU := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hiU uU k
  let HU := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hhU uU k ≪≫
    localHomologySetEqIso (by rw [hhU_uU]) k
  let hol1_iso := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) (D₁.isOpenEmbedding_holU h1)
    (D₁.projPlaqueU x y (by rw [dist_comm]; linarith [h1, D₁.hr₀_pos])) k
  let set1_iso := localHomologySetEqIso (congrArg (fun p ↦ ({p} : Set _)) hhol1) k
  let hol2_iso := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) (D₂.isOpenEmbedding_holU h2)
    (D₂.projPlaqueU (ψ x) (ψ y) (by rw [dist_comm]; linarith [h2, D₂.hr₀_pos])) k
  let set2_iso := localHomologySetEqIso (congrArg (fun p ↦ ({p} : Set _)) hhol2) k
  let InclY := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
    (D₁.isOpenEmbedding_plaqueUIncl y hr₁_max) ⟨y, D₁.mem_plaqueU_self y hr₁_pos⟩ k
  let PsiY := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hψy
    ⟨y, D₁.mem_plaqueU_self y hr₁_pos⟩ k
  have hsqC1 : IU.hom ≫ I1y.hom ≫ (hol1_iso ≪≫ set1_iso).hom = HU.hom ≫ InclY.hom := by
    simp only [IU, I1y, hol1_iso, set1_iso, HU, InclY, Iso.trans_hom,
      localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction, localHomologyMap_comp]
    exact localHomologyMap_congr (ModuleCat.of ℚ ℚ) (ContinuousMap.ext fun _ ↦ rfl) _ k
  have hsqC2 : IU.hom ≫ Gxy.hom ≫ (hol2_iso ≪≫ set2_iso).hom = HU.hom ≫ PsiY.hom := by
    simp only [IU, Gxy, hol2_iso, set2_iso, HU, PsiY, Iso.trans_hom,
      localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction, localHomologyMap_comp]
    exact localHomologyMap_congr (ModuleCat.of ℚ ℚ)
      (ContinuousMap.ext fun u ↦ (congrFun hψy_comp u).symm) _ k
  have hC := iso_pieceC IU I1y Gxy (hol1_iso ≪≫ set1_iso) (hol2_iso ≪≫ set2_iso) HU InclY PsiY
    hsqC1 hsqC2
  -- Assemble Pieces A, B, and C!
  rw [D₁.plaqueCompareIso_def]
  exact iso_glue_ABC
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hi₁ u0x k)
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) (D₁.isOpenEmbedding_plaqueUIncl x h1_hm)
      ⟨x, D₁.mem_plaqueU_self x D₁.hrHol_pos⟩ k)
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D₁.isOpenEmbedding_plaqueUIncl x hr₁_max) u0x k)
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgx u0x k)
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D₂.isOpenEmbedding_plaqueUIncl (ψ x) h2_hm) ⟨ψ x, D₂.mem_plaqueU_self (ψ x) D₂.hrHol_pos⟩ k)
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (isOpenEmbedding_plaqueMap_of_br x hmap_max) u0x k)
    r1x_iso r1y_iso r2x_iso r2y_iso I1y Gxy hol1_iso set1_iso hol2_iso set2_iso InclY PsiY
    hfac_i1 hfac_gx hB hC

/-- `inducedUnstableIso` commutes with the global flat trivialization `globalTriv` up to a single
basepoint isomorphism at `0`. -/
theorem inducedUnstableIso_natural_globalTriv {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D₁ D₂ ψ) (x : EuclideanSpace ℝ (Fin n)) :
    D₁.globalTriv x ≪≫ inducedUnstableIso hψ x ≪≫ (D₂.globalTriv (ψ x)).symm =
      inducedUnstableIso hψ 0 ≪≫ (D₂.globalTriv (ψ 0)).symm := by
  let F : EuclideanSpace ℝ (Fin n) → (D₁.uFiber 0 ≅ D₂.uFiber 0) :=
    fun z ↦ D₁.globalTriv z ≪≫ inducedUnstableIso hψ z ≪≫ (D₂.globalTriv (ψ z)).symm
  have hF0 : F 0 = inducedUnstableIso hψ 0 ≪≫ (D₂.globalTriv (ψ 0)).symm := by
    simp [F, D₁.globalTriv_zero]
  obtain ⟨δ, hδ_pos, hloc⟩ := inducedUnstableIso_natural_localTransport hψ
  have hconst : ∀ a b : EuclideanSpace ℝ (Fin n), dist a b ≤ δ → F a = F b := by
    intro a b hab
    obtain ⟨h1, h2, hcomm⟩ := hloc a b hab
    calc F a
        = D₁.globalTriv a ≪≫ (inducedUnstableIso hψ a ≪≫ D₂.localTransport h2) ≪≫
            (D₂.localTransport h2).symm ≪≫ (D₂.globalTriv (ψ a)).symm := by
          simp [F, Iso.trans_assoc]
      _ = (D₁.globalTriv a ≪≫ D₁.localTransport h1) ≪≫ inducedUnstableIso hψ b ≪≫
            (D₂.globalTriv (ψ a) ≪≫ D₂.localTransport h2).symm := by
          rw [hcomm]
          simp [Iso.trans_assoc, Iso.trans_symm]
      _ = F b := by
          rw [D₁.globalTriv_comp_localTransport h1, D₂.globalTriv_comp_localTransport h2]
  let S : Set (EuclideanSpace ℝ (Fin n)) := {z | F z = F 0}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
    have hzw : dist z w ≤ δ := by rw [dist_comm]; exact (mem_ball.mp hw).le
    exact (hconst z w hzw).symm.trans hz
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    refine ⟨δ, hδ_pos, fun w hw hwm ↦ ?_⟩
    have hzw : dist z w ≤ δ := by rw [dist_comm]; exact (mem_ball.mp hw).le
    exact hz ((hconst z w hzw).trans hwm)
  have hS_univ : S = Set.univ :=
    isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, rfl⟩)
  have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
  exact hx.trans hF0

private lemma eqToIso_trans_globalTriv_symm (D : ToralLocalBracket f fLift A)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (h : y₁ = y₂) :
    eqToIso (congrArg D.uFiber h) ≪≫ (D.globalTriv y₂).symm = (D.globalTriv y₁).symm := by
  subst h; simp

/-- The unique rational scalar by which a bracket-intertwining self-homeomorphism `ψ` acts on the
globally trivialized 1-dimensional unstable local homology `D.uFiber 0`. -/
def unstableScalar (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) : ℚ :=
  (existsUnique_scalar_of_finrank_one
    (D.uniform_plaque_dims 0 D.hrMax_pos le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
      ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).1
    (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).hom).choose

theorem unstableScalar_spec (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) :
    (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).hom =
      unstableScalar D hψ • 𝟙 (D.uFiber 0) :=
  (existsUnique_scalar_of_finrank_one
    (D.uniform_plaque_dims 0 D.hrMax_pos le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
      ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).1
    (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).hom).choose_spec.1

theorem unstableScalar_eq_iff (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) (c : ℚ) :
    unstableScalar D hψ = c ↔
      (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).hom = c • 𝟙 (D.uFiber 0) := by
  refine ⟨fun h ↦ h ▸ unstableScalar_spec D hψ, fun h ↦ ?_⟩
  have huniq := (existsUnique_scalar_of_finrank_one
    (D.uniform_plaque_dims 0 D.hrMax_pos le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
      ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).1
    (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).hom).choose_spec.2
  exact (huniq c h).symm

theorem unstableScalar_apply_at (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) (x : EuclideanSpace ℝ (Fin n)) :
    (D.globalTriv x ≪≫ inducedUnstableIso hψ x ≪≫ (D.globalTriv (ψ x)).symm).hom =
      unstableScalar D hψ • 𝟙 (D.uFiber 0) := by
  rw [inducedUnstableIso_natural_globalTriv hψ x, unstableScalar_spec]

/-- At any fixed point `ψ x = x`, the induced automorphism on the unstable local homology fiber
`D.uFiber x` is scalar multiplication by `unstableScalar D hψ`. -/
theorem inducedUnstableIso_hom_eq_unstableScalar_smul_of_fixed
    (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) {x : EuclideanSpace ℝ (Fin n)} (hfix : ψ x = x) :
    (inducedUnstableIso hψ x ≪≫ eqToIso (congrArg D.uFiber hfix)).hom =
      unstableScalar D hψ • 𝟙 (D.uFiber x) := by
  have h1 := unstableScalar_apply_at D hψ x
  rw [← eqToIso_trans_globalTriv_symm D hfix] at h1
  have h2 : (D.globalTriv x).hom ≫
      (inducedUnstableIso hψ x ≪≫ eqToIso (congrArg D.uFiber hfix)).hom ≫
      (D.globalTriv x).inv = unstableScalar D hψ • 𝟙 (D.uFiber 0) := by
    simpa [Iso.trans_assoc] using h1
  calc (inducedUnstableIso hψ x ≪≫ eqToIso (congrArg D.uFiber hfix)).hom
      = (D.globalTriv x).inv ≫
          ((D.globalTriv x).hom ≫
            (inducedUnstableIso hψ x ≪≫ eqToIso (congrArg D.uFiber hfix)).hom ≫
            (D.globalTriv x).inv) ≫
          (D.globalTriv x).hom := by simp [Category.assoc]
    _ = (D.globalTriv x).inv ≫ (unstableScalar D hψ • 𝟙 (D.uFiber 0)) ≫
          (D.globalTriv x).hom := by rw [h2]
    _ = unstableScalar D hψ • 𝟙 (D.uFiber x) := by simp

theorem unstableScalar_ne_zero (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) :
    unstableScalar D hψ ≠ 0 := by
  intro hz
  have h0 := unstableScalar_spec D hψ
  rw [hz, zero_smul] at h0
  have hid : 𝟙 (D.uFiber 0) = 0 := by
    calc 𝟙 (D.uFiber 0)
        = (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).hom ≫
            (inducedUnstableIso hψ 0 ≪≫ (D.globalTriv (ψ 0)).symm).inv :=
          (Iso.hom_inv_id _).symm
      _ = 0 := by rw [h0, zero_comp]
  have hfin := (D.uniform_plaque_dims 0 D.hrMax_pos le_rfl
    ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩ ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).1
  have hsub : Subsingleton (D.uFiber 0) := ⟨fun a b ↦ by
    have ha : (𝟙 (D.uFiber 0) : D.uFiber 0 ⟶ D.uFiber 0) a =
        (0 : D.uFiber 0 ⟶ D.uFiber 0) a := ConcreteCategory.congr_hom hid a
    have hb : (𝟙 (D.uFiber 0) : D.uFiber 0 ⟶ D.uFiber 0) b =
        (0 : D.uFiber 0 ⟶ D.uFiber 0) b := ConcreteCategory.congr_hom hid b
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    rw [ha0, hb0]⟩
  have h0f : Module.finrank ℚ (D.uFiber 0) = 0 := Module.finrank_zero_of_subsingleton
  change Module.finrank ℚ (D.uFiber 0) = 1 at hfin
  omega

@[simp]
theorem unstableScalar_refl (D : ToralLocalBracket f fLift A) :
    unstableScalar D (IsBracketIntertwining.refl D) = 1 := by
  rw [unstableScalar_eq_iff]
  change (inducedUnstableIso (IsBracketIntertwining.refl D) 0 ≪≫ (D.globalTriv 0).symm).hom =
    (1 : ℚ) • 𝟙 (D.uFiber 0)
  rw [inducedUnstableIso_refl, D.globalTriv_zero, one_smul]
  exact Category.id_comp _

theorem unstableScalar_congr (D : ToralLocalBracket f fLift A)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBracketIntertwining D D ψ₁) (h₂ : IsBracketIntertwining D D ψ₂)
    (heq : ψ₁ = ψ₂) :
    unstableScalar D h₁ = unstableScalar D h₂ := by
  subst heq; rfl

theorem unstableScalar_trans (D : ToralLocalBracket f fLift A)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBracketIntertwining D D ψ₁) (h₂ : IsBracketIntertwining D D ψ₂) :
    unstableScalar D (h₁.trans h₂) = unstableScalar D h₁ * unstableScalar D h₂ := by
  rw [unstableScalar_eq_iff]
  have hcomp :
      inducedUnstableIso (h₁.trans h₂) 0 ≪≫ (D.globalTriv (ψ₂ (ψ₁ 0))).symm =
        (inducedUnstableIso h₁ 0 ≪≫ (D.globalTriv (ψ₁ 0)).symm) ≪≫
          (D.globalTriv (ψ₁ 0) ≪≫ inducedUnstableIso h₂ (ψ₁ 0) ≪≫
            (D.globalTriv (ψ₂ (ψ₁ 0))).symm) := by
    rw [inducedUnstableIso_trans h₁ h₂ 0]
    simp [Iso.trans_assoc]
  change (inducedUnstableIso (h₁.trans h₂) 0 ≪≫ (D.globalTriv (ψ₂ (ψ₁ 0))).symm).hom = _
  rw [hcomp, Iso.trans_hom, unstableScalar_spec D h₁, unstableScalar_apply_at D h₂ (ψ₁ 0)]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]

theorem unstableScalar_symm (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) :
    unstableScalar D hψ.symm = (unstableScalar D hψ)⁻¹ := by
  have h1 : unstableScalar D hψ * unstableScalar D hψ.symm = 1 := by
    rw [← unstableScalar_trans]
    have htr : ψ.trans ψ.symm = Homeomorph.refl _ := Homeomorph.ext fun x ↦ by simp
    rw [unstableScalar_congr D (hψ.trans hψ.symm) (IsBracketIntertwining.refl D) htr,
      unstableScalar_refl]
  exact eq_inv_of_mul_eq_one_right h1

theorem unstableScalar_zpow (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) (m : ℤ) :
    unstableScalar D (hψ.zpow m) = (unstableScalar D hψ) ^ m := by
  have hne := unstableScalar_ne_zero D hψ
  induction m with
  | zero =>
    have h0 : ψ ^ (0 : ℤ) = Homeomorph.refl _ := Homeomorph.ext fun x ↦ by simp
    rw [unstableScalar_congr D (hψ.zpow 0) (IsBracketIntertwining.refl D) h0,
      unstableScalar_refl, zpow_zero]
  | succ k ih =>
    have heq : ψ ^ ((k : ℤ) + 1) = (ψ ^ (k : ℤ)).trans ψ := Homeomorph.ext fun x ↦ by
      rw [add_comm (k : ℤ) 1, homeomorph_zpow_add_apply, zpow_one]; rfl
    rw [unstableScalar_congr D (hψ.zpow ((k : ℤ) + 1)) ((hψ.zpow (k : ℤ)).trans hψ) heq,
      unstableScalar_trans D (hψ.zpow (k : ℤ)) hψ, ih, zpow_add_one₀ hne]
  | pred k ih =>
    have heq : ψ ^ (-(k : ℤ) - 1) = (ψ ^ (-(k : ℤ))).trans ψ.symm :=
      Homeomorph.ext fun x ↦ by
        rw [show -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) by omega,
          homeomorph_zpow_add_apply, zpow_neg_one]; rfl
    rw [unstableScalar_congr D (hψ.zpow (-(k : ℤ) - 1)) ((hψ.zpow (-(k : ℤ))).trans hψ.symm) heq,
      unstableScalar_trans D (hψ.zpow (-(k : ℤ))) hψ.symm, ih, unstableScalar_symm D hψ,
      zpow_sub_one₀ hne]

theorem unstableScalar_even_zpow_pos (D : ToralLocalBracket f fLift A)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) (m : ℤ) :
    0 < unstableScalar D (hψ.zpow (2 * m)) := by
  rw [unstableScalar_zpow D hψ (2 * m), zpow_mul]
  have hsq : (0 : ℚ) < (unstableScalar D hψ) ^ (2 : ℤ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact sq_pos_of_ne_zero (unstableScalar_ne_zero D hψ)
  exact zpow_pos hsq m

/-- **Conjugacy invariance of `unstableScalar`**: if `φ` is bracket-intertwining from `D₁` to `D₂`
and conjugates `ψ₁` to `ψ₂`, then `unstableScalar D₁ h₁ = unstableScalar D₂ h₂`. -/
theorem unstableScalar_conj {D₁ : ToralLocalBracket f₁ fLift₁ A₁}
    {D₂ : ToralLocalBracket f₂ fLift₂ A₂}
    {φ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hφ : IsBracketIntertwining D₁ D₂ φ)
    (h₁ : IsBracketIntertwining D₁ D₁ ψ₁)
    (h₂ : IsBracketIntertwining D₂ D₂ ψ₂)
    (hcomm : ∀ x, φ (ψ₁ x) = ψ₂ (φ x)) :
    unstableScalar D₁ h₁ = unstableScalar D₂ h₂ := by
  let C : D₁.uFiber 0 ≅ D₂.uFiber 0 := inducedUnstableIso hφ 0 ≪≫ (D₂.globalTriv (φ 0)).symm
  have heq : ψ₁.trans φ = φ.trans ψ₂ := Homeomorph.ext hcomm
  have hcongr := inducedUnstableIso_congr (h₁.trans hφ) (hφ.trans h₂) heq 0
  have hstep :
      (inducedUnstableIso h₁ 0 ≪≫ (D₁.globalTriv (ψ₁ 0)).symm) ≪≫ C =
        C ≪≫ (inducedUnstableIso h₂ 0 ≪≫ (D₂.globalTriv (ψ₂ 0)).symm) := by
    have hL :
        inducedUnstableIso (h₁.trans hφ) 0 ≪≫ (D₂.globalTriv (φ (ψ₁ 0))).symm =
          (inducedUnstableIso h₁ 0 ≪≫ (D₁.globalTriv (ψ₁ 0)).symm) ≪≫ C := by
      rw [inducedUnstableIso_trans h₁ hφ 0]
      calc (inducedUnstableIso h₁ 0 ≪≫ inducedUnstableIso hφ (ψ₁ 0)) ≪≫
              (D₂.globalTriv (φ (ψ₁ 0))).symm
          = (inducedUnstableIso h₁ 0 ≪≫ (D₁.globalTriv (ψ₁ 0)).symm) ≪≫
              (D₁.globalTriv (ψ₁ 0) ≪≫ inducedUnstableIso hφ (ψ₁ 0) ≪≫
                (D₂.globalTriv (φ (ψ₁ 0))).symm) := by simp [Iso.trans_assoc]
        _ = (inducedUnstableIso h₁ 0 ≪≫ (D₁.globalTriv (ψ₁ 0)).symm) ≪≫ C := by
            rw [inducedUnstableIso_natural_globalTriv hφ (ψ₁ 0)]
    have hcomm0 : (φ.trans ψ₂) 0 = φ (ψ₁ 0) := (hcomm 0).symm
    have hR :
        (inducedUnstableIso (hφ.trans h₂) 0 ≪≫ eqToIso (congrArg D₂.uFiber hcomm0)) ≪≫
            (D₂.globalTriv (φ (ψ₁ 0))).symm =
          C ≪≫ (inducedUnstableIso h₂ 0 ≪≫ (D₂.globalTriv (ψ₂ 0)).symm) := by
      have htriv : eqToIso (congrArg D₂.uFiber hcomm0) ≪≫
          (D₂.globalTriv (φ (ψ₁ 0))).symm = (D₂.globalTriv ((φ.trans ψ₂) 0)).symm :=
        eqToIso_trans_globalTriv_symm D₂ hcomm0
      rw [Iso.trans_assoc, htriv, inducedUnstableIso_trans hφ h₂ 0]
      calc (inducedUnstableIso hφ 0 ≪≫ inducedUnstableIso h₂ (φ 0)) ≪≫
              (D₂.globalTriv (ψ₂ (φ 0))).symm
          = C ≪≫ (D₂.globalTriv (φ 0) ≪≫ inducedUnstableIso h₂ (φ 0) ≪≫
              (D₂.globalTriv (ψ₂ (φ 0))).symm) := by simp [C, Iso.trans_assoc]
        _ = C ≪≫ (inducedUnstableIso h₂ 0 ≪≫ (D₂.globalTriv (ψ₂ 0)).symm) := by
            rw [inducedUnstableIso_natural_globalTriv h₂ (φ 0)]
    have hcongr' := congrArg (· ≪≫ (D₂.globalTriv (φ (ψ₁ 0))).symm) hcongr
    exact hL.symm.trans (hcongr'.trans hR)
  have hhom : (inducedUnstableIso h₁ 0 ≪≫ (D₁.globalTriv (ψ₁ 0)).symm).hom ≫ C.hom =
      C.hom ≫ (inducedUnstableIso h₂ 0 ≪≫ (D₂.globalTriv (ψ₂ 0)).symm).hom :=
    congrArg Iso.hom hstep
  rw [unstableScalar_spec D₁ h₁, unstableScalar_spec D₂ h₂] at hhom
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at hhom
  have h1 : unstableScalar D₁ h₁ • 𝟙 (D₁.uFiber 0) = unstableScalar D₂ h₂ • 𝟙 (D₁.uFiber 0) := by
    calc unstableScalar D₁ h₁ • 𝟙 (D₁.uFiber 0)
        = (unstableScalar D₁ h₁ • C.hom) ≫ C.inv := by simp
      _ = (unstableScalar D₂ h₂ • C.hom) ≫ C.inv := by rw [hhom]
      _ = unstableScalar D₂ h₂ • 𝟙 (D₁.uFiber 0) := by simp
  exact (unstableScalar_eq_iff D₁ h₁ (unstableScalar D₂ h₂)).mpr
    (by rw [unstableScalar_spec, h1])

/-- The unstable orientation character `orientHom : ℤ^n →+ ZMod 2` recording the sign of
`unstableScalar` on deck translations `x ↦ x + ι k`. -/
def ToralLocalBracket.orientHom (D : ToralLocalBracket f fLift A) : (Fin n → ℤ) →+ ZMod 2 where
  toFun k := if 0 < unstableScalar D (isBracketIntertwining_addRight D k) then 0 else 1
  map_zero' := by
    have h0 : Homeomorph.addRight (euclideanIntCastHom n (0 : Fin n → ℤ)) = Homeomorph.refl _ :=
      Homeomorph.ext fun x ↦ by simp
    have hs : unstableScalar D (isBracketIntertwining_addRight D 0) = 1 := by
      rw [unstableScalar_congr D _ (IsBracketIntertwining.refl D) h0, unstableScalar_refl]
    rw [hs]; norm_num
  map_add' k₁ k₂ := by
    have hadd : Homeomorph.addRight (euclideanIntCastHom n (k₁ + k₂)) =
        (Homeomorph.addRight (euclideanIntCastHom n k₁)).trans
          (Homeomorph.addRight (euclideanIntCastHom n k₂)) :=
      Homeomorph.ext fun x ↦ by simp [map_add, add_assoc]
    have hmul : unstableScalar D (isBracketIntertwining_addRight D (k₁ + k₂)) =
        unstableScalar D (isBracketIntertwining_addRight D k₁) *
          unstableScalar D (isBracketIntertwining_addRight D k₂) := by
      rw [unstableScalar_congr D _ ((isBracketIntertwining_addRight D k₁).trans
        (isBracketIntertwining_addRight D k₂)) hadd, unstableScalar_trans]
    have hne1 := unstableScalar_ne_zero D (isBracketIntertwining_addRight D k₁)
    have hne2 := unstableScalar_ne_zero D (isBracketIntertwining_addRight D k₂)
    rw [hmul]
    by_cases h1 : 0 < unstableScalar D (isBracketIntertwining_addRight D k₁) <;>
      by_cases h2 : 0 < unstableScalar D (isBracketIntertwining_addRight D k₂)
    · simp [h1, h2, mul_pos h1 h2]
    · have h2' : unstableScalar D (isBracketIntertwining_addRight D k₂) < 0 :=
        lt_of_le_of_ne (not_lt.mp h2) hne2
      have hm : ¬(0 < unstableScalar D (isBracketIntertwining_addRight D k₁) *
          unstableScalar D (isBracketIntertwining_addRight D k₂)) :=
        not_lt.mpr (mul_neg_of_pos_of_neg h1 h2').le
      simp [h1, h2, hm]
    · have h1' : unstableScalar D (isBracketIntertwining_addRight D k₁) < 0 :=
        lt_of_le_of_ne (not_lt.mp h1) hne1
      have hm : ¬(0 < unstableScalar D (isBracketIntertwining_addRight D k₁) *
          unstableScalar D (isBracketIntertwining_addRight D k₂)) :=
        not_lt.mpr (mul_neg_of_neg_of_pos h1' h2).le
      simp [h1, h2, hm]
    · have h1' : unstableScalar D (isBracketIntertwining_addRight D k₁) < 0 :=
        lt_of_le_of_ne (not_lt.mp h1) hne1
      have h2' : unstableScalar D (isBracketIntertwining_addRight D k₂) < 0 :=
        lt_of_le_of_ne (not_lt.mp h2) hne2
      have hm : 0 < unstableScalar D (isBracketIntertwining_addRight D k₁) *
          unstableScalar D (isBracketIntertwining_addRight D k₂) :=
        mul_pos_of_neg_of_neg h1' h2'
      simp only [h1, h2, hm, ↓reduceIte]
      decide

/-- The unstable orientation character `D.orientHom` is `A`-invariant. -/
theorem ToralLocalBracket.orientHom_mulVec (D : ToralLocalBracket f fLift A) (k : Fin n → ℤ) :
    D.orientHom (A *ᵥ k) = D.orientHom k := by
  have heq : unstableScalar D (isBracketIntertwining_addRight D k) =
      unstableScalar D (isBracketIntertwining_addRight D (A *ᵥ k)) :=
    unstableScalar_conj (isBracketIntertwining_fLift D)
      (isBracketIntertwining_addRight D k)
      (isBracketIntertwining_addRight D (A *ᵥ k))
      (fun x ↦ D.heq x k)
  change (if 0 < unstableScalar D (isBracketIntertwining_addRight D (A *ᵥ k)) then 0 else 1) =
    (if 0 < unstableScalar D (isBracketIntertwining_addRight D k) then 0 else 1)
  rw [heq]

/-- On the index-`≤ 2` orientation sublattice cover `fHat` associated to `D.orientHom`, every deck
translation acts with strictly positive unstable scalar. -/
theorem unstableScalar_pos_of_sublattice_cover {fHat : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fHatLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {P B : Matrix (Fin n) (Fin n) ℤ}
    (D : ToralLocalBracket f fLift A)
    (D_hat : ToralLocalBracket fHat fHatLift B)
    (eP : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : ∀ v : Fin n → ℤ, D.orientHom v = 0 ↔ ∃ k, P *ᵥ k = v)
    (heP : ∀ x, eP x = euclideanMatrixCLM P x)
    (hconj : ∀ x, fHatLift x = eP.symm (fLift (eP x)))
    (k : Fin n → ℤ) :
    0 < unstableScalar D_hat (isBracketIntertwining_addRight D_hat k) := by
  have hφ : IsBracketIntertwining D_hat D eP.toHomeomorph :=
    isBracketIntertwining_of_linear_conj eP hconj
  have hcomm : ∀ x, eP.toHomeomorph (Homeomorph.addRight (euclideanIntCastHom n k) x) =
      Homeomorph.addRight (euclideanIntCastHom n (P *ᵥ k)) (eP.toHomeomorph x) := by
    intro x
    change eP (x + euclideanIntCastHom n k) = eP x + euclideanIntCastHom n (P *ᵥ k)
    rw [map_add, heP, heP, euclideanMatrixCLM_euclideanIntCastHom]
  have hsc := unstableScalar_conj hφ (isBracketIntertwining_addRight D_hat k)
    (isBracketIntertwining_addRight D (P *ᵥ k)) hcomm
  rw [hsc]
  have h0 : D.orientHom (P *ᵥ k) = 0 := (hker (P *ᵥ k)).mpr ⟨k, rfl⟩
  change (if 0 < unstableScalar D (isBracketIntertwining_addRight D (P *ᵥ k)) then (0 : ZMod 2)
    else 1) = 0 at h0
  by_contra hnp
  simp only [hnp, ↓reduceIte] at h0
  exact one_ne_zero h0

end UnstableScalar

end Dynamics
