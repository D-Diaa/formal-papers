module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriRankExclusions

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial Cramer Hessians and Shifted-Origin Evaluation

Polynomial Cramer Hessian numerators and shifted-origin second fundamental form evaluation on
smooth nondegenerate $2$-secant defective surfaces in $\mathbb{P}^5_K$.

## Main definitions

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.hessCram`: polynomial Cramer Hessian numerator
  $\det J_w(f) \cdot D_i(\mathrm{cramerVec}_j(\mathrm{inr}\,c)) -
  D_i(\det J_w(f)) \cdot \mathrm{cramerVec}_j(\mathrm{inr}\,c)$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.hasMinDeg_hessCram_jetW`: second-order jet congruence
  for `hessCram`.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_shifted_frame_hessCram`: shifted-origin frame
  realizing $\delta^{-3} H^{\mathrm{Cram}}_{(i, j), c}(f)(u, w)$ as the origin Hessian of
  `quadJetW`.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section CramerHessian

/-- Polynomial Cramer Hessian numerator
$\det J_w(f) \cdot D_i(\mathrm{cramerVec}_j(\mathrm{inr}\,c)) -
D_i(\det J_w(f)) \cdot \mathrm{cramerVec}_j(\mathrm{inr}\,c)$. -/
@[expose]
noncomputable def hessCram {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (ij : Fin 2 × Fin 2) (c : Fin 3) :
    MvPolynomial (Fin 2 ⊕ Fin 3) K :=
  (jacW f).det * cramerDeriv f ij.1 (cramerVec f ij.2 (Sum.inr c)) -
    cramerDeriv f ij.1 (jacW f).det * cramerVec f ij.2 (Sum.inr c)

/-- `hessCram` vanishes identically on the zero frame. -/
@[simp]
theorem hessCram_zero {K : Type*} [CommRing K] (ij : Fin 2 × Fin 2) (c : Fin 3) :
    hessCram (0 : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) ij c = 0 := by
  have hj0 : jacW (0 : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) = 0 := by ext; simp [jacW_apply]
  simp [hessCram, hj0]

/-- Second-order jet congruence for `hessCram`:
$(\det J_w(f)(u, w^{(N)}))^3 \partial_{u_i} \partial_{u_j} w^{(N)}_c - H^{\mathrm{Cram}}_{(i, j), c}
(f)(u, w^{(N)})$ has minimal degree at least $N$. -/
theorem hasMinDeg_hessCram_jetW {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (N : ℕ) (i j : Fin 2) (c : Fin 3) :
    let φN : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval (Sum.elim MvPolynomial.X (jetW f N))
    HasMinDeg N
      (φN (jacW f).det ^ 3 * pderiv i (pderiv j (jetW f N c)) -
        φN (hessCram f (i, j) c)) := by
  intro φN
  let w := jetW f N
  let Δ := (jacW f).det
  let Δ_N := φN Δ
  let cv := cramerVec f j (Sum.inr c)
  let E₁ := Δ_N * pderiv j (w c) - φN cv
  let E₂ := Δ_N * pderiv i Δ_N - φN (cramerDeriv f i Δ)
  let E₃ := Δ_N * pderiv i (φN cv) - φN (cramerDeriv f i cv)
  have hE₁ : HasMinDeg (N + 1) E₁ := hasMinDeg_cramerVec_jetW hf N j c
  have hE₂ : HasMinDeg (N + 1) E₂ := hasMinDeg_cramerDeriv_jetW hf N i Δ
  have hE₃ : HasMinDeg (N + 1) E₃ := hasMinDeg_cramerDeriv_jetW hf N i cv
  have hpE₁ : HasMinDeg N (pderiv i E₁) := by
    simpa using hasMinDeg_pderiv i hE₁
  have hpE₁_eq : pderiv i E₁ =
      pderiv i Δ_N * pderiv j (w c) + Δ_N * pderiv i (pderiv j (w c)) - pderiv i (φN cv) := by
    dsimp only [E₁]; rw [(pderiv i).map_sub, pderiv_mul]
  have hid : Δ_N ^ 3 * pderiv i (pderiv j (w c)) - φN (hessCram f (i, j) c) =
      Δ_N ^ 2 * pderiv i E₁ + Δ_N * E₃ - φN (cramerDeriv f i Δ) * E₁ -
        E₂ * (Δ_N * pderiv j (w c)) := by
    rw [hpE₁_eq]
    dsimp only [hessCram, E₁, E₂, E₃, Δ_N]
    simp only [map_sub, map_mul]
    ring
  rw [hid]
  have ht1 : HasMinDeg N (Δ_N ^ 2 * pderiv i E₁) := by
    simpa using hasMinDeg_mul (hasMinDeg_zero_left (Δ_N ^ 2)) hpE₁
  have hm2 : HasMinDeg (N + 1) (Δ_N * E₃) := by
    simpa using hasMinDeg_mul (hasMinDeg_zero_left Δ_N) hE₃
  have ht2 : HasMinDeg N (Δ_N * E₃) := hasMinDeg_mono (by omega) hm2
  have hm3 : HasMinDeg (N + 1) (φN (cramerDeriv f i Δ) * E₁) := by
    simpa using hasMinDeg_mul (hasMinDeg_zero_left (φN (cramerDeriv f i Δ))) hE₁
  have ht3 : HasMinDeg N (φN (cramerDeriv f i Δ) * E₁) := hasMinDeg_mono (by omega) hm3
  have hm4 : HasMinDeg (N + 1) (E₂ * (Δ_N * pderiv j (w c))) := by
    simpa using hasMinDeg_mul hE₂ (hasMinDeg_zero_left (Δ_N * pderiv j (w c)))
  have ht4 : HasMinDeg N (E₂ * (Δ_N * pderiv j (w c))) := hasMinDeg_mono (by omega) hm4
  exact hasMinDeg_sub (hasMinDeg_sub (hasMinDeg_add ht1 ht2) ht3) ht4

private lemma cramerDeriv_mul {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (i : Fin 2)
    (P Q : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    cramerDeriv f i (P * Q) = cramerDeriv f i P * Q + P * cramerDeriv f i Q := by
  change (∑ k, cramerVec f i k * pderiv k (P * Q)) =
    (∑ k, cramerVec f i k * pderiv k P) * Q + P * ∑ k, cramerVec f i k * pderiv k Q
  simp_rw [pderiv_mul, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma cramerDeriv_frame_eq_zero {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (j : Fin 2) (a : Fin 3) :
    cramerDeriv f j (f a) = 0 := by
  change (∑ k : Fin 2 ⊕ Fin 3, cramerVec f j k * pderiv k (f a)) = 0
  rw [Fintype.sum_sum_type]
  have hinl : (∑ j' : Fin 2, cramerVec f j (Sum.inl j') * pderiv (Sum.inl j') (f a)) =
      (jacW f).det * pderiv (Sum.inl j) (f a) := by
    simp only [cramerVec_inl, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ j]; simp
  have hinr : (∑ d : Fin 3, cramerVec f j (Sum.inr d) * pderiv (Sum.inr d) (f a)) =
      -(jacW f).det * pderiv (Sum.inl j) (f a) := by
    simp only [cramerVec_inr, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmul_adj : ∀ b : Fin 3,
        (∑ d : Fin 3, (jacW f).adjugate d b * pderiv (Sum.inl j) (f b) *
          pderiv (Sum.inr d) (f a)) =
        if a = b then (jacW f).det * pderiv (Sum.inl j) (f b) else 0 := fun b ↦ by
      have hm := congrFun (congrFun (Matrix.mul_adjugate (jacW f)) a) b
      simp only [Matrix.mul_apply, jacW_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at hm
      calc (∑ d : Fin 3, (jacW f).adjugate d b * pderiv (Sum.inl j) (f b) *
            pderiv (Sum.inr d) (f a))
          = (∑ d : Fin 3, pderiv (Sum.inr d) (f a) * (jacW f).adjugate d b) *
              pderiv (Sum.inl j) (f b) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun d _ ↦ by ring
        _ = _ := by rw [hm]; split_ifs <;> ring
    simp_rw [hmul_adj]
    rw [Finset.sum_ite_eq Finset.univ a]; simp
  rw [hinl, hinr]; ring

private lemma hessCram_eq_neg_sum_adjugate_second {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (i j : Fin 2) (c : Fin 3) :
    hessCram f (i, j) c =
      -∑ a : Fin 3, (jacW f).adjugate c a *
        ∑ k₁ : Fin 2 ⊕ Fin 3, ∑ k₂ : Fin 2 ⊕ Fin 3,
          cramerVec f i k₁ * cramerVec f j k₂ * pderiv k₁ (pderiv k₂ (f a)) := by
  have ha_id : ∀ a : Fin 3,
      -(∑ k₁ : Fin 2 ⊕ Fin 3, ∑ k₂ : Fin 2 ⊕ Fin 3,
          cramerVec f i k₁ * cramerVec f j k₂ * pderiv k₁ (pderiv k₂ (f a))) =
        cramerDeriv f i (jacW f).det * pderiv (Sum.inl j) (f a) +
          ∑ d : Fin 3, cramerDeriv f i (cramerVec f j (Sum.inr d)) * (jacW f) a d := fun a ↦ by
    have h0 : cramerDeriv f i (cramerDeriv f j (f a)) = 0 := by
      rw [cramerDeriv_frame_eq_zero]
      change (∑ k, cramerVec f i k * pderiv k 0) = 0; simp
    change cramerDeriv f i (∑ k₂, cramerVec f j k₂ * pderiv k₂ (f a)) = 0 at h0
    have hsum_d : cramerDeriv f i (∑ k₂, cramerVec f j k₂ * pderiv k₂ (f a)) =
        ∑ k₂, cramerDeriv f i (cramerVec f j k₂ * pderiv k₂ (f a)) := by
      change (∑ k₁, cramerVec f i k₁ * pderiv k₁ (∑ k₂, _)) =
        ∑ k₂, ∑ k₁, cramerVec f i k₁ * pderiv k₁ _
      simp_rw [map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsum_d] at h0
    simp_rw [cramerDeriv_mul] at h0
    rw [Finset.sum_add_distrib] at h0
    have hfirst : (∑ k₂ : Fin 2 ⊕ Fin 3, cramerDeriv f i (cramerVec f j k₂) * pderiv k₂ (f a)) =
        cramerDeriv f i (jacW f).det * pderiv (Sum.inl j) (f a) +
          ∑ d : Fin 3, cramerDeriv f i (cramerVec f j (Sum.inr d)) * (jacW f) a d := by
      rw [Fintype.sum_sum_type]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hjj'
        have h0_cv : cramerVec f j (Sum.inl j') = 0 := by simp [hjj']
        rw [h0_cv]
        change (∑ k₁, cramerVec f i k₁ * pderiv k₁ 0) * _ = 0; simp
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hsecond : (∑ k₂ : Fin 2 ⊕ Fin 3, cramerVec f j k₂ * cramerDeriv f i (pderiv k₂ (f a))) =
        ∑ k₁ : Fin 2 ⊕ Fin 3, ∑ k₂ : Fin 2 ⊕ Fin 3,
          cramerVec f i k₁ * cramerVec f j k₂ * pderiv k₁ (pderiv k₂ (f a)) := by
      change (∑ k₂, cramerVec f j k₂ * ∑ k₁, cramerVec f i k₁ * pderiv k₁ (pderiv k₂ (f a))) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [hfirst, hsecond] at h0
    linear_combination -h0
  have hpull : -∑ a : Fin 3, (jacW f).adjugate c a *
        (∑ k₁ : Fin 2 ⊕ Fin 3, ∑ k₂ : Fin 2 ⊕ Fin 3,
          cramerVec f i k₁ * cramerVec f j k₂ * pderiv k₁ (pderiv k₂ (f a))) =
      ∑ a : Fin 3, (jacW f).adjugate c a *
        (cramerDeriv f i (jacW f).det * pderiv (Sum.inl j) (f a) +
          ∑ d : Fin 3, cramerDeriv f i (cramerVec f j (Sum.inr d)) * (jacW f) a d) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_neg, ha_id a]
  rw [hpull]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ a : Fin 3, (jacW f).adjugate c a *
      (cramerDeriv f i (jacW f).det * pderiv (Sum.inl j) (f a))) =
      -cramerDeriv f i (jacW f).det * cramerVec f j (Sum.inr c) := by
    rw [cramerVec_inr, mul_neg, neg_mul, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hs2 : (∑ a : Fin 3, (jacW f).adjugate c a *
      ∑ d : Fin 3, cramerDeriv f i (cramerVec f j (Sum.inr d)) * (jacW f) a d) =
      (jacW f).det * cramerDeriv f i (cramerVec f j (Sum.inr c)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hd_eq : ∀ d : Fin 3,
        (∑ a : Fin 3, (jacW f).adjugate c a *
          (cramerDeriv f i (cramerVec f j (Sum.inr d)) * (jacW f) a d)) =
        if c = d then (jacW f).det * cramerDeriv f i (cramerVec f j (Sum.inr d)) else 0 :=
      fun d ↦ by
        have hm := congrFun (congrFun (Matrix.adjugate_mul (jacW f)) c) d
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero] at hm
        calc (∑ a : Fin 3, (jacW f).adjugate c a *
              (cramerDeriv f i (cramerVec f j (Sum.inr d)) * (jacW f) a d))
            = (∑ a : Fin 3, (jacW f).adjugate c a * (jacW f) a d) *
                cramerDeriv f i (cramerVec f j (Sum.inr d)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = _ := by rw [hm]; split_ifs <;> ring
    simp_rw [hd_eq]
    rw [Finset.sum_ite_eq Finset.univ c]; simp
  rw [hs1, hs2, hessCram]; ring

private lemma fun_fin6_ext {α : Type*} {u w : Fin 6 → α}
    (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2)
    (h3 : u 3 = w 3) (h4 : u 4 = w 4) (h5 : u 5 = w 5) : u = w := by
  ext m; fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- **Shifted-Origin Frame and Cramer Hessian Evaluation**: at every $(u, w) \in X_{\mathrm{aff}}$
with $\delta = \det J_w(f)(u, w) \neq 0$, there exist $e_{(u, w)} \in \mathrm{GL}_6(K)$ sending
$e_0 \mapsto \mathrm{affLift}(u, w)$ and a local implicit frame $f_{(u, w)}$ on
$\mathbb{P}(e_{(u, w)}^{-1})(X)$ satisfying $(\partial_i \partial_j q_{f_{(u, w)}, c})(0) =
\delta^{-3} H^{\mathrm{Cram}}_{(i, j), c}(f)(u, w)$. -/
theorem exists_shifted_frame_hessCram {K : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    {uw : Fin 2 ⊕ Fin 3 → K} (huw : uw ∈ affChart X) (hδ : eval uw (jacW f).det ≠ 0) :
    ∃ (e_uw : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K))
      (f_uw : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
      e_uw (Pi.single 0 1) = affLift uw ∧
      let X_uw := Projectivization.map e_uw.symm.toLinearMap e_uw.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X_uw ∧ IsLocalImplicitFrame K X_uw f_uw ∧
      ∀ (i j : Fin 2) (c : Fin 3),
        eval 0 (pderiv i (pderiv j (quadJetW f_uw c))) =
          (eval uw (jacW f).det)⁻¹ ^ 3 * eval uw (hessCram f (i, j) c) := by
  have hδ_raw : eval uw (jacW f).det ≠ 0 := hδ
  generalize hδ_def : eval uw (jacW f).det = δ at hδ ⊢
  generalize hvstep_def :
    (fun (j : Fin 2) (k : Fin 2 ⊕ Fin 3) ↦ δ⁻¹ * eval uw (cramerVec f j k)) = vstep
  have hvstep_eq : ∀ j k, vstep j k = δ⁻¹ * eval uw (cramerVec f j k) :=
    fun j k ↦ congrFun (congrFun hvstep_def.symm j) k
  have hvstep_inl : ∀ i j : Fin 2, vstep j (Sum.inl i) = if i = j then 1 else 0 := fun i j ↦ by
    rw [hvstep_eq, cramerVec_inl]
    split_ifs <;> simp [hδ_def, inv_mul_cancel₀ hδ]
  let e_uw : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K) :=
    { toFun := fun z ↦
        ![z 0,
          z 0 * uw (Sum.inl 0) + z 1,
          z 0 * uw (Sum.inl 1) + z 2,
          z 0 * uw (Sum.inr 0) + z 3 + z 1 * vstep 0 (Sum.inr 0) + z 2 * vstep 1 (Sum.inr 0),
          z 0 * uw (Sum.inr 1) + z 4 + z 1 * vstep 0 (Sum.inr 1) + z 2 * vstep 1 (Sum.inr 1),
          z 0 * uw (Sum.inr 2) + z 5 + z 1 * vstep 0 (Sum.inr 2) + z 2 * vstep 1 (Sum.inr 2)]
      invFun := fun y ↦
        let z1 := y 1 - y 0 * uw (Sum.inl 0)
        let z2 := y 2 - y 0 * uw (Sum.inl 1)
        ![y 0, z1, z2,
          y 3 - y 0 * uw (Sum.inr 0) - z1 * vstep 0 (Sum.inr 0) - z2 * vstep 1 (Sum.inr 0),
          y 4 - y 0 * uw (Sum.inr 1) - z1 * vstep 0 (Sum.inr 1) - z2 * vstep 1 (Sum.inr 1),
          y 5 - y 0 * uw (Sum.inr 2) - z1 * vstep 0 (Sum.inr 2) - z2 * vstep 1 (Sum.inr 2)]
      map_add' := fun x y ↦ by refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
      map_smul' := fun r x ↦ by
        refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul] <;> ring
      left_inv := fun z ↦ by refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
      right_inv := fun y ↦ by refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring }
  have he_uw_apply : ∀ z : Fin 6 → K, e_uw z =
      ![z 0,
        z 0 * uw (Sum.inl 0) + z 1,
        z 0 * uw (Sum.inl 1) + z 2,
        z 0 * uw (Sum.inr 0) + z 3 + z 1 * vstep 0 (Sum.inr 0) + z 2 * vstep 1 (Sum.inr 0),
        z 0 * uw (Sum.inr 1) + z 4 + z 1 * vstep 0 (Sum.inr 1) + z 2 * vstep 1 (Sum.inr 1),
        z 0 * uw (Sum.inr 2) + z 5 + z 1 * vstep 0 (Sum.inr 2) + z 2 * vstep 1 (Sum.inr 2)] :=
    fun _ ↦ rfl
  have h_affLift : ∀ u : Fin 2 ⊕ Fin 3 → K,
      affLift u =
        ![1, u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0), u (Sum.inr 1), u (Sum.inr 2)] :=
    fun u ↦ fun_fin6_ext (affLift_zero_coord u)
      (affLift_liftIdx u (Sum.inl 0)) (affLift_liftIdx u (Sum.inl 1))
      (affLift_liftIdx u (Sum.inr 0)) (affLift_liftIdx u (Sum.inr 1))
      (affLift_liftIdx u (Sum.inr 2))
  have he0_eq : e_uw (Pi.single 0 1) = affLift uw := by
    rw [he_uw_apply, h_affLift]; refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  let X_uw := Projectivization.map e_uw.symm.toLinearMap e_uw.symm.injective '' X
  have hX_uw : IsNormalizedSeveriAtOrigin K X_uw := by
    refine ⟨isClosedSeveriSurface_image_map_linearEquiv e_uw.symm hX.1, ?_, fun he0 ↦ ?_⟩
    · rw [Projectivization.affineCone_image_map_linearEquiv]
      exact ⟨affLift uw, huw, by rw [← he0_eq, e_uw.symm_apply_apply]⟩
    · have hlift0 : affLift uw ≠ 0 := affLift_ne_zero uw
      have mk_congr : ∀ {u w : Fin 6 → K} (hu : u ≠ 0) (hw : w ≠ 0),
          u = w → Projectivization.mk K u hu = Projectivization.mk K w hw := by
        rintro _ _ _ _ rfl; rfl
      have hmk : Projectivization.mk K (Pi.single 0 (1 : K)) he0 =
          Projectivization.map e_uw.symm.toLinearMap e_uw.symm.injective
            (Projectivization.mk K (affLift uw) hlift0) := by
        rw [Projectivization.map_mk]
        exact mk_congr _ _ (e_uw.symm_apply_eq.mpr he0_eq.symm).symm
      let vtan : Fin 2 → Fin 6 → K := fun i ↦
        ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
          vstep i (Sum.inr 0), vstep i (Sum.inr 1), vstep i (Sum.inr 2)]
      have hspan_vtan :
          Projectivization.affineTangentSpace X (Projectivization.mk K (affLift uw) hlift0) =
            Submodule.span K {affLift uw, vtan 0, vtan 1} := by
        rw [affineTangentSpace_affLift_eq hX hf huw hδ_raw hlift0]
        congr 1; simp only [hδ_def, ← hvstep_eq]; rfl
      rw [hmk, Projectivization.affineTangentSpace_image_map_linearEquiv, hspan_vtan]
      have he_tan : ∀ z : Fin 6 → K, z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 →
          e_uw z = z 0 • affLift uw + z 1 • vtan 0 + z 2 • vtan 1 := fun z ⟨h3, h4, h5⟩ ↦ by
        rw [he_uw_apply, h_affLift]
        refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_
        · simp [vtan]
        · simp [vtan]
        · simp [vtan]
        · simp [vtan, h3]
        · simp [vtan, h4]
        · simp [vtan, h5]
      ext z; simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hsub : Submodule.span K {affLift uw, vtan 0, vtan 1} ≤
            Submodule.span K (Set.range ![affLift uw, vtan 0, vtan 1]) :=
          Submodule.span_mono fun x hx ↦ by
            rcases hx with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        have hm := hsub hw; rw [← Fintype.range_linearCombination] at hm
        obtain ⟨α, rfl⟩ := hm
        let z_α : Fin 6 → K := Pi.single 0 (α 0) + Pi.single 1 (α 1) + Pi.single 2 (α 2)
        have heq_α : e_uw z_α = Fintype.linearCombination K ![affLift uw, vtan 0, vtan 1] α := by
          rw [Fintype.linearCombination_apply, Fin.sum_univ_three,
            he_tan z_α (by simp [z_α])]
          have hz0 : z_α 0 = α 0 := by simp [z_α]
          have hz1 : z_α 1 = α 1 := by simp [z_α]
          have hz2 : z_α 2 = α 2 := by simp [z_α]
          rw [hz0, hz1, hz2]; rfl
        rw [← heq_α]; simp [z_α]
      · intro hz
        refine ⟨e_uw z, ?_, e_uw.symm_apply_apply z⟩
        rw [he_tan z hz]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
  let wPart : Fin 2 ⊕ Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K
    | Sum.inl _ => 0
    | Sum.inr c => MvPolynomial.X (Sum.inr c)
  let shearSubst : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2 ⊕ Fin 3) K :=
    aeval fun k ↦ C (uw k) + wPart k + C (vstep 0 k) * MvPolynomial.X (Sum.inl 0) +
      C (vstep 1 k) * MvPolynomial.X (Sum.inl 1)
  let f_uw : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K := fun b ↦
    ∑ a : Fin 3, C (δ⁻¹ * eval uw ((jacW f).adjugate b a)) * shearSubst (f a)
  have hev_shear : ∀ (z : Fin 2 ⊕ Fin 3 → K) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K),
      eval z (shearSubst H) =
        eval (fun k ↦ uw k + eval z (wPart k) + vstep 0 k * z (Sum.inl 0) +
          vstep 1 k * z (Sum.inl 1)) H := by
    intro z H
    let g_sh : Fin 2 ⊕ Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K := fun k ↦
      C (uw k) + wPart k + C (vstep 0 k) * MvPolynomial.X (Sum.inl 0) +
        C (vstep 1 k) * MvPolynomial.X (Sum.inl 1)
    have hc := AlgHom.congr_fun (comp_aeval g_sh (aeval z)) H
    simp only [AlgHom.comp_apply, aeval_eq_eval] at hc
    change eval z (aeval g_sh H) = _
    rw [hc]
    exact DFunLike.congr_fun
      (congrArg eval (funext fun k : Fin 2 ⊕ Fin 3 ↦ by simp [g_sh])) H
  have hev0_shear : ∀ H : MvPolynomial (Fin 2 ⊕ Fin 3) K, eval 0 (shearSubst H) = eval uw H := by
    intro H
    rw [hev_shear]
    exact DFunLike.congr_fun
      (congrArg eval (funext fun k : Fin 2 ⊕ Fin 3 ↦ by rcases k with _ | _ <;> simp [wPart])) H
  have hp_inl_shear : ∀ (j : Fin 2) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K),
      pderiv (Sum.inl j) (shearSubst H) =
        shearSubst (∑ k : Fin 2 ⊕ Fin 3, C (vstep j k) * pderiv k H) := fun j H ↦ by
    induction H using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add]; simp [hp, hq, mul_add, Finset.sum_add_distrib]
    | mul_X p k₀ hp =>
      rw [map_mul, pderiv_mul, hp]
      have hpXk : pderiv (Sum.inl j) (shearSubst (MvPolynomial.X k₀)) = C (vstep j k₀) := by
        dsimp only [shearSubst]; rw [aeval_X]
        rcases k₀ with i | d
        · fin_cases i <;> fin_cases j <;> simp [wPart, pderiv_X]
        · fin_cases j <;> simp [wPart, pderiv_X]
      rw [hpXk]
      simp_rw [pderiv_mul, mul_add]
      rw [Finset.sum_add_distrib, map_add, ← map_mul, Finset.sum_mul]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.sum_eq_single k₀ (fun k _ hkk ↦ by simp [pderiv_X, hkk])
          (by simp)]
        simp [pderiv_X, shearSubst]; ring
  have hp_inr_shear : ∀ (c : Fin 3) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K),
      pderiv (Sum.inr c) (shearSubst H) = shearSubst (pderiv (Sum.inr c) H) := fun c H ↦ by
    induction H using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add]; simp [hp, hq]
    | mul_X p k₀ hp =>
      rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
      congr 2
      dsimp only [shearSubst]; rw [aeval_X]
      rcases k₀ with i | d
      · simp [wPart, pderiv_X]
      · by_cases hdc : d = c
        · subst hdc; simp [wPart, pderiv_X]
        · have hne : (Sum.inr d : Fin 2 ⊕ Fin 3) ≠ Sum.inr c := fun h ↦ hdc (Sum.inr.inj h)
          simp [wPart, pderiv_X, hne]
  have hf_uw_mem : ∀ b : Fin 3, f_uw b ∈ affIdeal K X_uw := fun b ↦
    (affIdeal K X_uw).sum_mem fun a _ ↦ Ideal.mul_mem_left _ _ <|
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun z hz ↦ by
        rw [aeval_eq_eval, hev_shear]
        let uw' : Fin 2 ⊕ Fin 3 → K := fun k ↦
          uw k + eval z (wPart k) + vstep 0 k * z (Sum.inl 0) + vstep 1 k * z (Sum.inl 1)
        have he_lift : e_uw (affLift z) = affLift uw' := by
          rw [he_uw_apply, h_affLift z, h_affLift uw']
          refine fun_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_
          · simp
          · simp [uw', wPart, hvstep_inl]
          · simp [uw', wPart, hvstep_inl]
          · simp [uw', wPart]; ring
          · simp [uw', wPart]; ring
          · simp [uw', wPart]; ring
        have huw'_mem : uw' ∈ affChart X := by
          change affLift uw' ∈ Projectivization.affineCone X
          rw [← he_lift]
          have hc : affLift z ∈ Projectivization.affineCone X_uw := hz
          rw [Projectivization.affineCone_image_map_linearEquiv] at hc
          obtain ⟨v, hvC, hv_eq⟩ := hc
          have : e_uw (affLift z) = v := by rw [← hv_eq, e_uw.apply_symm_apply]
          exact this ▸ hvC
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp (hf.1 a) uw' huw'_mem
  have hf_uw : IsLocalImplicitFrame K X_uw f_uw := by
    refine ⟨hf_uw_mem, fun b ↦ ?_,
      fun b i ↦ eval_zero_pderiv_inl_of_mem_affIdeal hX_uw (hf_uw_mem b) i, fun b c ↦ ?_⟩
    · simpa [aeval_eq_eval] using
        MvPolynomial.mem_vanishingIdeal_iff.mp (hf_uw_mem b) 0 (zero_mem_affChart hX_uw)
    · dsimp only [f_uw]
      rw [map_sum, map_sum]
      have hterm : ∀ a : Fin 3,
          eval 0 (pderiv (Sum.inr c)
            (C (δ⁻¹ * eval uw ((jacW f).adjugate b a)) * shearSubst (f a))) =
            δ⁻¹ * eval uw ((jacW f).adjugate b a * (jacW f) a c) := fun a ↦ by
        rw [pderiv_mul, pderiv_C, zero_mul, zero_add, hp_inr_shear, eval_mul, eval_C,
          hev0_shear, map_mul, jacW_apply, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
      have hm := congrFun (congrFun (Matrix.adjugate_mul (jacW f)) b) c
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hm
      rw [hm]
      split_ifs <;> simp [hδ_def, inv_mul_cancel₀ hδ]
  refine ⟨e_uw, f_uw, he0_eq, hX_uw, hf_uw, fun i j c ↦ ?_⟩
  have hquad_eq : eval 0 (pderiv i (pderiv j (quadJetW f_uw c))) =
      -eval 0 (pderiv (Sum.inl i) (pderiv (Sum.inl j) (f_uw c))) := by
    let z0 : Fin 3 → MvPolynomial (Fin 2) K := 0
    let g0 := aeval (Sum.elim MvPolynomial.X z0) (f_uw c)
    have hg0_min : HasMinDeg 2 g0 := by
      have h := hasMinDeg_neg (hasMinDeg_jetW_two hf_uw 1 c)
      rw [jetW_succ, jetW_zero, show (0 : Fin 3 → MvPolynomial (Fin 2) K) c = 0 from rfl,
        zero_sub, neg_neg] at h
      exact h
    have hrem3 : HasMinDeg 3 (g0 - MvPolynomial.homogeneousComponent 2 g0) := by
      rw [hasMinDeg_iff_homogeneousComponent]
      intro d hd; rw [map_sub]
      by_cases hd2 : d = 2
      · subst hd2
        ext s; simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> simp
      · rw [(hasMinDeg_iff_homogeneousComponent 2 g0).mp hg0_min d (by omega), zero_sub,
          neg_eq_zero]
        ext s; have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
        rw [MvPolynomial.coeff_homogeneousComponent, hz0]
        split_ifs with hs
        · by_contra hc0
          have h2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 g0 hc0
          change (s.sum fun _ e ↦ e) = d at hs
          rw [Finsupp.weight_apply,
            show (s.sum fun l e ↦ e • (1 : Fin 2 → ℕ) l) = s.sum fun _ e ↦ e by simp] at h2
          omega
        · rfl
    have hp2_rem : eval 0 (pderiv i (pderiv j (g0 - MvPolynomial.homogeneousComponent 2 g0))) =
        0 := (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv i (hasMinDeg_pderiv j hrem3))
    rw [map_sub, map_sub, map_sub] at hp2_rem
    have hp2_eq := (sub_eq_zero.mp hp2_rem).symm
    change eval 0 (pderiv i (pderiv j (-MvPolynomial.homogeneousComponent 2 g0))) = _
    rw [map_neg, map_neg, map_neg, hp2_eq]
    have hp0 : ∀ (l : Fin 2) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K),
        pderiv l (aeval (Sum.elim MvPolynomial.X z0) H) =
          aeval (Sum.elim MvPolynomial.X z0) (pderiv (Sum.inl l) H) :=
      fun l H ↦ by simpa [z0] using pderiv_aeval_sum_elim z0 l H
    dsimp only [g0]; rw [hp0, hp0]
    have hfn := AlgHom.congr_fun
      (comp_aeval (Sum.elim MvPolynomial.X z0) (aeval (0 : Fin 2 → K)))
      (pderiv (Sum.inl i) (pderiv (Sum.inl j) (f_uw c)))
    simp only [AlgHom.comp_apply, aeval_eq_eval] at hfn
    have hz : (fun m : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
        (Sum.elim MvPolynomial.X z0 m)) = 0 := by
      ext (_ | _) <;> simp [z0]
    rw [hz] at hfn; rw [hfn]
  rw [hquad_eq]
  have hf_uw_c : f_uw c =
      ∑ a : Fin 3, C (δ⁻¹ * eval uw ((jacW f).adjugate c a)) * shearSubst (f a) := rfl
  rw [hf_uw_c, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  have hterm2 : ∀ (a : Fin 3) (r_ca : K),
      -eval 0 (pderiv (Sum.inl i) (pderiv (Sum.inl j)
        (C (δ⁻¹ * r_ca) * shearSubst (f a)))) =
      δ⁻¹ ^ 3 * -(r_ca * eval uw
        (∑ k₁ : Fin 2 ⊕ Fin 3, ∑ k₂ : Fin 2 ⊕ Fin 3,
          cramerVec f i k₁ * cramerVec f j k₂ * pderiv k₁ (pderiv k₂ (f a)))) := fun a r_ca ↦ by
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
      hp_inl_shear, hp_inl_shear, eval_mul, eval_C, hev0_shear]
    simp only [map_mul, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, eval_C]
    rw [mul_neg, neg_inj]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
      rw [hvstep_eq i k₁, hvstep_eq j k₂]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm2 a (eval uw ((jacW f).adjugate c a)),
    ← Finset.mul_sum, hessCram_eq_neg_sum_adjugate_second f i j c, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul]

end CramerHessian

end PaperLib.AlgebraicGeometry.ProjectiveSpace
