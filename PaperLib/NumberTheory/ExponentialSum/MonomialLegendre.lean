module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairClosure

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Legendre-Transform Transfer for Finite-Order Monomial Phases

Uniform finite-order Graham--Kolesnik monomial-scale transfer under Legendre transformation
(`CircleMethod.exists_delta_hasMonomialScaleOrder_legendreTransform`).

## Main declarations

- `CircleMethod.exists_delta_hasMonomialScaleOrder_legendreTransform`.
-/

namespace CircleMethod

section LegendreTransform

private def CloseAt (m : ℕ) (v w : ℝ → ℝ) (u η Bw : ℝ) : Prop :=
  ContDiffAt ℝ ⊤ v u ∧ ContDiffAt ℝ ⊤ w u ∧
    ∀ j ≤ m, |iteratedDeriv j v u - iteratedDeriv j w u| ≤ η ∧ |iteratedDeriv j w u| ≤ Bw

private lemma CloseAt.of_le {m₁ m₂ : ℕ} {v w : ℝ → ℝ} {u η Bw : ℝ} (h : m₁ ≤ m₂)
    (hc : CloseAt m₂ v w u η Bw) : CloseAt m₁ v w u η Bw :=
  ⟨hc.1, hc.2.1, fun j hj ↦ hc.2.2 j (hj.trans h)⟩

private lemma CloseAt.deriv {m : ℕ} {v w : ℝ → ℝ} {u η Bw : ℝ}
    (hc : CloseAt (m + 1) v w u η Bw) : CloseAt m (deriv v) (deriv w) u η Bw :=
  ⟨hc.1.derivWithin (by simp), hc.2.1.derivWithin (by simp),
    fun j hj ↦ by simpa only [iteratedDeriv_succ'] using hc.2.2 (j + 1) (Nat.succ_le_succ hj)⟩

private lemma iteratedDeriv_fun_mul {j : ℕ} {v₁ v₂ : ℝ → ℝ} {u : ℝ}
    (hv₁ : ContDiffAt ℝ ⊤ v₁ u) (hv₂ : ContDiffAt ℝ ⊤ v₂ u) :
    iteratedDeriv j (fun x ↦ v₁ x * v₂ x) u =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i v₁ u *
        iteratedDeriv (j - i) v₂ u :=
  iteratedDeriv_mul (hv₁.of_le (by exact_mod_cast le_top)) (hv₂.of_le (by exact_mod_cast le_top))

private lemma CloseAt.mul {m : ℕ} {v₁ w₁ v₂ w₂ : ℝ → ℝ} {u η₁ B₁ η₂ B₂ : ℝ}
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hc₁ : CloseAt m v₁ w₁ u η₁ B₁) (hc₂ : CloseAt m v₂ w₂ u η₂ B₂) :
    CloseAt m (fun x ↦ v₁ x * v₂ x) (fun x ↦ w₁ x * w₂ x) u
      ((2 : ℝ) ^ m * (η₁ * (B₂ + η₂) + B₁ * η₂)) ((2 : ℝ) ^ m * (B₁ * B₂)) := by
  refine ⟨hc₁.1.mul hc₂.1, hc₁.2.1.mul hc₂.2.1, fun j hj ↦ ?_⟩
  rw [iteratedDeriv_fun_mul hc₁.1 hc₂.1, iteratedDeriv_fun_mul hc₁.2.1 hc₂.2.1,
    ← Finset.sum_sub_distrib]
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hj
  have hsum_c : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans ?_, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  · calc ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i v₁ u * iteratedDeriv (j - i) v₂ u -
            (j.choose i : ℝ) * iteratedDeriv i w₁ u * iteratedDeriv (j - i) w₂ u|
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (η₁ * (B₂ + η₂) + B₁ * η₂) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have ha := hc₁.2.2 i (hij.trans hj)
          have hb := hc₂.2.2 (j - i) ((Nat.sub_le j i).trans hj)
          have hbv : |iteratedDeriv (j - i) v₂ u| ≤ B₂ + η₂ := by
            linarith [abs_sub_abs_le_abs_sub (iteratedDeriv (j - i) v₂ u)
              (iteratedDeriv (j - i) w₂ u)]
          rw [show (j.choose i : ℝ) * iteratedDeriv i v₁ u * iteratedDeriv (j - i) v₂ u -
              (j.choose i : ℝ) * iteratedDeriv i w₁ u * iteratedDeriv (j - i) w₂ u =
            (j.choose i : ℝ) * ((iteratedDeriv i v₁ u - iteratedDeriv i w₁ u) *
              iteratedDeriv (j - i) v₂ u + iteratedDeriv i w₁ u *
              (iteratedDeriv (j - i) v₂ u - iteratedDeriv (j - i) w₂ u)) by ring,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul ha.1 hbv (abs_nonneg _) hη₁)
            (mul_le_mul ha.2 hb.1 (abs_nonneg _) hB₁)
      _ = (2 : ℝ) ^ j * (η₁ * (B₂ + η₂) + B₁ * η₂) := by rw [← Finset.sum_mul, hsum_c]
      _ ≤ (2 : ℝ) ^ m * (η₁ * (B₂ + η₂) + B₁ * η₂) := by gcongr
  · calc ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i w₁ u * iteratedDeriv (j - i) w₂ u|
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B₁ * B₂) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hc₁.2.2 i (hij.trans hj)).2
            (hc₂.2.2 (j - i) ((Nat.sub_le j i).trans hj)).2 (abs_nonneg _) hB₁) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ j * (B₁ * B₂) := by rw [← Finset.sum_mul, hsum_c]
      _ ≤ (2 : ℝ) ^ m * (B₁ * B₂) := by gcongr

private lemma exists_closeAt_inv :
    ∀ (m : ℕ) {Bw clo : ℝ}, 0 ≤ Bw → 0 < clo →
      ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
        ∀ {v w : ℝ → ℝ} {u η : ℝ}, 0 ≤ η → η ≤ clo / 2 → clo ≤ |w u| →
          CloseAt m v w u η Bw →
          CloseAt m (fun x ↦ (v x)⁻¹) (fun x ↦ (w x)⁻¹) u (K * η) M
  | 0, _, clo, _, hclo => ⟨2 / clo ^ 2, clo⁻¹, by positivity, by positivity,
    fun {v w u η} hη0 _ hwu hc ↦ by
      have h0 := hc.2.2 0 le_rfl; simp only [iteratedDeriv_zero] at h0
      have hv_ge : clo / 2 ≤ |v u| := by
        linarith [abs_sub_abs_le_abs_sub (w u) (v u), abs_sub_comm (w u) (v u)]
      have hv_ne : v u ≠ 0 := abs_pos.mp (by linarith)
      have hw_ne : w u ≠ 0 := abs_pos.mp (by linarith)
      refine ⟨hc.1.inv hv_ne, hc.2.1.inv hw_ne, fun j hj ↦ ?_⟩
      obtain rfl := Nat.le_zero.mp hj; simp only [iteratedDeriv_zero]
      refine ⟨?_, ?_⟩
      · rw [inv_sub_inv hv_ne hw_ne, abs_div, abs_mul, abs_sub_comm (w u) (v u)]
        exact (div_le_div_of_nonneg_right h0.1 (by positivity)).trans
          ((div_le_div_of_nonneg_left hη0 (by positivity)
            (mul_le_mul hv_ge hwu hclo.le (abs_nonneg _))).trans_eq (by ring))
      · rw [abs_inv]; exact (inv_le_inv₀ (by linarith) hclo).mpr hwu⟩
  | m + 1, Bw, clo, hBw, hclo => by
    obtain ⟨Km, Mm, hKm, hMm, ih⟩ := exists_closeAt_inv m hBw hclo
    let Km2 : ℝ := (2 : ℝ) ^ m * (Km * (Mm + Km * (clo / 2)) + Mm * Km)
    let Mm2 : ℝ := (2 : ℝ) ^ m * (Mm * Mm)
    let Ktop : ℝ := (2 : ℝ) ^ m * ((Mm2 + Km2 * (clo / 2)) + Bw * Km2)
    let Mtop : ℝ := (2 : ℝ) ^ m * (Bw * Mm2)
    refine ⟨max Km Ktop, max Mm Mtop, by positivity, by positivity,
      fun {v w u η} hη0 hη_half hwu hc ↦ ?_⟩
    have h0 := hc.2.2 0 (Nat.zero_le _); simp only [iteratedDeriv_zero] at h0
    have hv_ge : clo / 2 ≤ |v u| := by
      linarith [abs_sub_abs_le_abs_sub (w u) (v u), abs_sub_comm (w u) (v u)]
    have hv_ne : v u ≠ 0 := abs_pos.mp (by linarith)
    have hw_ne : w u ≠ 0 := abs_pos.mp (by linarith)
    have hcm := ih hη0 hη_half hwu (hc.of_le (Nat.le_succ m))
    have hc_sq := CloseAt.mul (mul_nonneg hKm hη0) (mul_nonneg hKm hη0) hMm hMm hcm hcm
    have hKm_bnd : Km * η * (Mm + Km * η) + Mm * (Km * η) ≤
        (Km * (Mm + Km * (clo / 2)) + Mm * Km) * η := by
      have : Mm + Km * η ≤ Mm + Km * (clo / 2) := by gcongr
      nlinarith [mul_nonneg hKm hη0]
    have hsq' : CloseAt m (fun x ↦ (v x)⁻¹ * (v x)⁻¹) (fun x ↦ (w x)⁻¹ * (w x)⁻¹) u
        (Km2 * η) Mm2 :=
      ⟨hc_sq.1, hc_sq.2.1, fun j hj ↦ ⟨(hc_sq.2.2 j hj).1.trans (by
          dsimp [Km2]
          exact (mul_le_mul_of_nonneg_left hKm_bnd (by positivity)).trans_eq (by ring)),
        (hc_sq.2.2 j hj).2⟩⟩
    have hprod := CloseAt.mul hη0 (mul_nonneg (by positivity) hη0) hBw (by dsimp [Mm2]; positivity)
      hc.deriv hsq'
    have hderiv_inv_eq : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ ⊤ f u → f u ≠ 0 →
        iteratedDeriv (m + 1) (fun x ↦ (f x)⁻¹) u =
          -iteratedDeriv m (fun x ↦ deriv f x * ((f x)⁻¹ * (f x)⁻¹)) u := by
      intro f hf hf_ne
      have hev_eq : deriv (fun x ↦ (f x)⁻¹) =ᶠ[nhds u]
          fun x ↦ -(deriv f x * ((f x)⁻¹ * (f x)⁻¹)) := by
        filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne hf_ne] with x hx hne
        rw [((hx.differentiableAt (by simp)).hasDerivAt.fun_inv hne).deriv]; ring
      rw [iteratedDeriv_succ', hev_eq.iteratedDeriv_eq m, ← iteratedDeriv_fun_neg]
    refine ⟨hc.1.inv hv_ne, hc.2.1.inv hw_ne, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · have hmj := hcm.2.2 j (Nat.lt_succ_iff.mp hj_lt)
      exact ⟨hmj.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0),
        hmj.2.trans (le_max_left _ _)⟩
    · rw [hderiv_inv_eq hc.1 hv_ne, hderiv_inv_eq hc.2.1 hw_ne,
        show -iteratedDeriv m (fun x ↦ deriv v x * ((v x)⁻¹ * (v x)⁻¹)) u -
          -iteratedDeriv m (fun x ↦ deriv w x * ((w x)⁻¹ * (w x)⁻¹)) u =
          -(iteratedDeriv m (fun x ↦ deriv v x * ((v x)⁻¹ * (v x)⁻¹)) u -
            iteratedDeriv m (fun x ↦ deriv w x * ((w x)⁻¹ * (w x)⁻¹)) u) by ring, abs_neg, abs_neg]
      have hm_b := hprod.2.2 m le_rfl
      have hK_bnd : η * (Mm2 + Km2 * η) + Bw * (Km2 * η) ≤
          ((Mm2 + Km2 * (clo / 2)) + Bw * Km2) * η := by
        have : Mm2 + Km2 * η ≤ Mm2 + Km2 * (clo / 2) := by
          dsimp [Km2]; gcongr
        nlinarith
      refine ⟨hm_b.1.trans ((mul_le_mul_of_nonneg_left hK_bnd (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right Km Ktop) hη0).trans_eq' (by ring))),
        hm_b.2.trans (le_max_right _ _)⟩

private noncomputable def invDerivOp : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, x => x
  | k + 1, f, x => deriv (invDerivOp k f) x / deriv f x

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {y : ℝ} :
    ∀ k : ℕ, ContDiffAt ℝ ⊤ f y → ContDiffAt ℝ ⊤ (iteratedDeriv k f) y
  | 0, h => by simpa using h
  | k + 1, h => by
      rw [iteratedDeriv_succ]; exact (contDiffAt_iteratedDeriv k h).derivWithin (by simp)

private lemma invDerivOp_contDiff_and_iteratedDeriv {f : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hcd : ContDiffOn ℝ ⊤ f S) (hanti : StrictAntiOn f S)
    (hderiv : ∀ u ∈ S, deriv f u ≠ 0) :
    let ϕ := Function.invFunOn f S
    IsOpen (f '' S) ∧ ContDiffOn ℝ ⊤ ϕ (f '' S) ∧
      ∀ k : ℕ, ∀ u ∈ S, ContDiffAt ℝ ⊤ (invDerivOp k f) u ∧
        iteratedDeriv k ϕ (f u) = invDerivOp k f u := by
  intro ϕ
  have hbij : Set.BijOn f S (f '' S) := ⟨Set.mapsTo_image f S, hanti.injOn, Set.surjOn_image f S⟩
  have hloc : ∀ u ∈ S, (∃ V ∈ nhds (f u), V ⊆ f '' S) ∧ ContDiffAt ℝ ⊤ ϕ (f u) := fun u hu ↦ by
    have hf_at := hcd.contDiffAt (hS.mem_nhds hu)
    have hfe := ((hf_at.differentiableAt (by simp)).hasDerivAt).hasFDerivAt_equiv (hderiv u hu)
    let ψ := hf_at.toOpenPartialHomeomorph f hfe (by simp)
    have hψ_t := hf_at.image_mem_toOpenPartialHomeomorph_target hfe (by simp)
    have h2 : ψ.symm (f u) = u := hf_at.localInverse_apply_image hfe (by simp)
    have hmemS : ∀ᶠ y in nhds (f u), ψ.symm y ∈ S :=
      (ψ.continuousAt_symm hψ_t).eventually_mem (hS.mem_nhds (by rwa [h2]))
    have hT : ψ.target ∈ nhds (f u) := ψ.open_target.mem_nhds hψ_t
    have hsymm_eq : ϕ =ᶠ[nhds (f u)] ψ.symm := by
      filter_upwards [hmemS, hT] with y hyS hyT
      conv_lhs => rw [← ψ.right_inv hyT]
      exact hbij.injOn.leftInvOn_invFunOn hyS
    exact ⟨⟨ψ.target ∩ {y | ψ.symm y ∈ S}, Filter.inter_mem hT hmemS,
      fun y hy ↦ ⟨ψ.symm y, hy.2, ψ.right_inv hy.1⟩⟩,
      (hf_at.to_localInverse hfe (by simp)).congr_of_eventuallyEq hsymm_eq⟩
  refine ⟨isOpen_iff_mem_nhds.mpr (by
      rintro y ⟨u, hu, rfl⟩; obtain ⟨⟨V, hV, hsub⟩, _⟩ := hloc u hu
      exact Filter.mem_of_superset hV hsub),
    by rintro y ⟨u, hu, rfl⟩; exact (hloc u hu).2.contDiffWithinAt, ?_⟩
  intro k; induction k with
  | zero =>
    intro u hu
    exact ⟨contDiffAt_id, by simpa [invDerivOp, ϕ] using hbij.injOn.leftInvOn_invFunOn hu⟩
  | succ k ih =>
    intro u hu
    have hf_at := hcd.contDiffAt (hS.mem_nhds hu)
    have hcomp_eq : invDerivOp k f =ᶠ[nhds u] fun z ↦ iteratedDeriv k ϕ (f z) := by
      filter_upwards [hS.mem_nhds hu] with z hz; exact (ih z hz).2.symm
    have hϕu := (hloc u hu).2
    have hk_cd : ContDiffAt ℝ ⊤ (invDerivOp k f) u :=
      ((contDiffAt_iteratedDeriv k hϕu).comp u hf_at).congr_of_eventuallyEq hcomp_eq
    have hder_comp : HasDerivAt (fun z ↦ iteratedDeriv k ϕ (f z))
        (iteratedDeriv (k + 1) ϕ (f u) * deriv f u) u := by
      have h1 : HasDerivAt (iteratedDeriv k ϕ) (iteratedDeriv (k + 1) ϕ (f u)) (f u) := by
        rw [iteratedDeriv_succ]
        exact ((contDiffAt_iteratedDeriv k hϕu).differentiableAt (by simp)).hasDerivAt
      exact h1.comp u ((hf_at.differentiableAt (by simp)).hasDerivAt)
    refine ⟨(hk_cd.derivWithin (by simp)).div (hf_at.derivWithin (by simp)) (hderiv u hu), ?_⟩
    dsimp [invDerivOp]
    rw [(hder_comp.congr_of_eventuallyEq hcomp_eq).deriv, mul_div_cancel_right₀ _ (hderiv u hu)]

private lemma invDerivOp_rpow (s : ℝ) (hs : 0 < s) :
    ∀ (k : ℕ) {u : ℝ}, 0 < u →
      invDerivOp k (fun t : ℝ ↦ t ^ (-s)) u =
        (-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) * u ^ (1 + (k : ℝ) * s)
  | 0, _, _ => by simp [invDerivOp]
  | k + 1, u, hu => by
    have hev : invDerivOp k (fun t : ℝ ↦ t ^ (-s)) =ᶠ[nhds u]
        fun t ↦ (-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) *
          t ^ (1 + (k : ℝ) * s) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hu,
        fun t ht ↦ invDerivOp_rpow s hs k ht⟩
    have hnum : deriv (invDerivOp k (fun t : ℝ ↦ t ^ (-s))) u =
        (-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) * (1 + (k : ℝ) * s) *
          u ^ ((k : ℝ) * s) := by
      rw [hev.deriv_eq, (((Real.hasDerivAt_rpow_const (p := 1 + (k : ℝ) * s)
        (Or.inl hu.ne')).const_mul _)).deriv]; simp only [add_sub_cancel_left]; ring
    have hden : deriv (fun t : ℝ ↦ t ^ (-s)) u = -s * u ^ (-(s + 1)) := by
      rw [(Real.hasDerivAt_rpow_const (p := -s) (Or.inl hu.ne')).deriv]; ring_nf
    dsimp [invDerivOp]; rw [hnum, hden, Finset.prod_range_succ, pow_succ, Nat.cast_succ]
    have hpow : u ^ ((k : ℝ) * s) / u ^ (-(s + 1)) = u ^ (1 + ((k : ℝ) + 1) * s) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]; congr 1; ring
    rw [show (-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) * (1 + (k : ℝ) * s) *
        u ^ ((k : ℝ) * s) / (-s * u ^ (-(s + 1))) = (-1 : ℝ) ^ k *
        (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) * ((1 + (k : ℝ) * s) / (-s)) *
        (u ^ ((k : ℝ) * s) / u ^ (-(s + 1))) by ring, hpow,
      show (1 + (k : ℝ) * s) / (-s) = -(1 / s + (k : ℝ)) by field_simp [hs.ne']]
    ring

private lemma iteratedDeriv_rpow_neg (s : ℝ) :
    ∀ (j : ℕ) {z : ℝ}, 0 < z →
      iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z =
        (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * z ^ (-(s + (j : ℝ)))
  | 0, _, _ => by simp
  | j + 1, z, hz => by
    have hev : iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) =ᶠ[nhds z]
        fun t ↦ (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * t ^ (-(s + (j : ℝ))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hz,
        fun t ht ↦ iteratedDeriv_rpow_neg s j ht⟩
    rw [iteratedDeriv_succ, hev.deriv_eq, (((Real.hasDerivAt_rpow_const (p := -(s + (j : ℝ)))
      (Or.inl hz.ne')).const_mul _)).deriv, Finset.prod_range_succ, pow_succ, Nat.cast_succ]
    ring_nf

private lemma prod_range_max_mono (s : ℝ) : ∀ {a b : ℕ}, a ≤ b →
    ∏ i ∈ Finset.range a, max 1 (s + (i : ℝ)) ≤ ∏ i ∈ Finset.range b, max 1 (s + (i : ℝ))
  | _, 0, h => by obtain rfl := Nat.le_zero.mp h; exact le_rfl
  | a, b + 1, h => by
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · rw [Finset.prod_range_succ]
        calc ∏ i ∈ Finset.range a, max 1 (s + (i : ℝ))
            ≤ ∏ i ∈ Finset.range b, max 1 (s + (i : ℝ)) :=
              prod_range_max_mono s (Nat.lt_succ_iff.mp hlt)
          _ = (∏ i ∈ Finset.range b, max 1 (s + (i : ℝ))) * 1 := (mul_one _).symm
          _ ≤ (∏ i ∈ Finset.range b, max 1 (s + (i : ℝ))) * max 1 (s + (b : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _)
                (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma exists_closeAt_invDerivOp (s : ℝ) (hs : 0 < s) :
    ∀ (k m : ℕ), ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ {f : ℝ → ℝ} {I : Set ℝ} {u η : ℝ},
        IsOpen I → I ⊆ Set.Ioo 1 2 → u ∈ I → ContDiffOn ℝ ⊤ f I → 0 ≤ η → η ≤ η₀ →
        (∀ j ≤ k + m, ∀ z ∈ I, |iteratedDeriv j f z - iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z| ≤
          η * |iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z|) →
        CloseAt m (invDerivOp k f) (invDerivOp k (fun t : ℝ ↦ t ^ (-s))) u (K * η) M
  | 0, _ => ⟨0, 2, le_rfl, zero_le_two, 1 / 2, by norm_num, le_rfl,
    fun {_ _ u _} _ hI hu _ _ _ _ ↦ by
      have hu2 := hI hu
      refine ⟨contDiffAt_id, contDiffAt_id, fun j hj ↦ ?_⟩
      rcases j with _ | _ | j
      · simp only [invDerivOp, iteratedDeriv_zero, sub_self, abs_zero, zero_mul, le_refl, true_and]
        rw [abs_of_pos (lt_trans zero_lt_one hu2.1)]; exact hu2.2.le
      · simp [invDerivOp]
      · simp [invDerivOp, iteratedDeriv_succ', iteratedDeriv_const]⟩
  | k + 1, m => by
    obtain ⟨K₁, M₁, hK₁, hM₁, η₁, hη₁0, hη₁1, ih⟩ := exists_closeAt_invDerivOp s hs k (m + 1)
    let B_d : ℝ := ∏ i ∈ Finset.range (m + 1), max 1 (s + (i : ℝ))
    have hBd_pos : 0 < B_d := Finset.prod_pos fun i _ ↦ by positivity
    let clo : ℝ := s * (2 : ℝ) ^ (-(s + 1))
    have hclo_pos : 0 < clo := by positivity
    obtain ⟨Kinv, Minv, hKinv, hMinv, hinv⟩ := exists_closeAt_inv m hBd_pos.le hclo_pos
    let η₀ : ℝ := min η₁ (clo / (2 * B_d))
    let Kout : ℝ := (2 : ℝ) ^ m * (K₁ * (Minv + Kinv * (clo / 2)) + M₁ * (Kinv * B_d))
    let Mout : ℝ := (2 : ℝ) ^ m * (M₁ * Minv)
    refine ⟨Kout, Mout, by positivity, by positivity, η₀, lt_min hη₁0 (by positivity),
      (min_le_left _ _).trans hη₁1, fun {f I u η} hI hIsub hu hf hη0 hη_le hbd ↦ ?_⟩
    have hu2 := hIsub hu; have hu_pos : 0 < u := lt_trans zero_lt_one hu2.1
    have ih_c := ih hI hIsub hu hf hη0 (hη_le.trans (min_le_left _ _)) (fun j hj ↦ hbd j (by omega))
    have hderiv_close : CloseAt m (deriv f) (deriv (fun t : ℝ ↦ t ^ (-s))) u (B_d * η) B_d := by
      have hf_at := hf.contDiffAt (hI.mem_nhds hu)
      have hf0_at : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ (-s)) u :=
        Real.contDiffAt_rpow_const_of_ne hu_pos.ne'
      refine ⟨hf_at.derivWithin (by simp), hf0_at.derivWithin (by simp), fun j hj ↦ ?_⟩
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      have hw_bd : |iteratedDeriv (j + 1) (fun t : ℝ ↦ t ^ (-s)) u| ≤ B_d := by
        rw [iteratedDeriv_rpow_neg s (j + 1) hu_pos, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (Finset.prod_pos fun i _ ↦ by positivity),
          abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
        have hpow1 : u ^ (-(s + ((j + 1 : ℕ) : ℝ))) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hu2.1.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hpr1 : ∏ i ∈ Finset.range (j + 1), (s + (i : ℝ)) ≤
            ∏ i ∈ Finset.range (j + 1), max 1 (s + (i : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ le_max_right _ _
        have hpr2 : ∏ i ∈ Finset.range (j + 1), max 1 (s + (i : ℝ)) ≤ B_d :=
          prod_range_max_mono s (Nat.succ_le_succ hj)
        exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity) hpow1).trans
          (hpr1.trans hpr2)
      exact ⟨(hbd (j + 1) (by omega) u hu).trans
        ((mul_le_mul_of_nonneg_left hw_bd hη0).trans_eq (mul_comm _ _)), hw_bd⟩
    have hw_lo : clo ≤ |deriv (fun t : ℝ ↦ t ^ (-s)) u| := by
      rw [← iteratedDeriv_one, iteratedDeriv_rpow_neg s 1 hu_pos]
      simp only [pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero,
        Nat.cast_one, neg_mul, one_mul, abs_neg, abs_mul, abs_of_pos hs,
        abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu_pos hu2.2.le (by linarith)) hs.le
    have hBη_le : B_d * η ≤ clo / 2 := calc
      B_d * η ≤ B_d * (clo / (2 * B_d)) :=
        mul_le_mul_of_nonneg_left (hη_le.trans (min_le_right _ _)) hBd_pos.le
      _ = clo / 2 := by field_simp [hBd_pos.ne']
    have hmul_c := CloseAt.mul (mul_nonneg hK₁ hη0) (mul_nonneg hKinv (mul_nonneg hBd_pos.le hη0))
      hM₁ hMinv ih_c.deriv (hinv (mul_nonneg hBd_pos.le hη0) hBη_le hw_lo hderiv_close)
    have hK_bnd : K₁ * η * (Minv + Kinv * (B_d * η)) + M₁ * (Kinv * (B_d * η)) ≤
        (K₁ * (Minv + Kinv * (clo / 2)) + M₁ * (Kinv * B_d)) * η := by
      have : Minv + Kinv * (B_d * η) ≤ Minv + Kinv * (clo / 2) := by gcongr
      nlinarith [mul_nonneg hK₁ hη0]
    exact ⟨hmul_c.1, hmul_c.2.1, fun j hj ↦ ⟨(hmul_c.2.2 j hj).1.trans
      ((mul_le_mul_of_nonneg_left hK_bnd (by positivity)).trans_eq (by ring)),
      (hmul_c.2.2 j hj).2⟩⟩

private lemma abs_rpow_sub_one_le {t q δ : ℝ} (hq : 0 < q) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (ht_lo : 1 - δ ≤ t) (ht_hi : t ≤ 1 + δ) :
    |t ^ q - 1| ≤ q * max ((3 / 2 : ℝ) ^ q) 2 * δ := by
  have hdiff : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), DifferentiableAt ℝ (fun w : ℝ ↦ w ^ q) x :=
    fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1] : x ≠ 0))).differentiableAt
  have hbd : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      ‖deriv (fun w : ℝ ↦ w ^ q) x‖ ≤ q * max ((3 / 2 : ℝ) ^ q) 2 := fun x hx ↦ by
    rw [(Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1] : x ≠ 0))).deriv,
      Real.norm_eq_abs, abs_mul, abs_of_pos hq,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _)]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    rcases le_or_gt 1 q with hq1 | hq1
    · exact ((Real.rpow_le_rpow (by linarith [hx.1]) hx.2 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))).trans (le_max_left _ _)
    · have : x ^ (q - 1) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
      rw [Real.rpow_neg_one] at this; norm_num at this; exact this.trans (le_max_right _ _)
  have htI : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
  have hm := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (x := (1 : ℝ)) ⟨by norm_num, by norm_num⟩ htI
  rw [Real.one_rpow, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    (by positivity))

private lemma iteratedDeriv_const_mul_comp_const_mul {c₁ c₂ : ℝ} {ψ : ℝ → ℝ} :
    ∀ (p : ℕ) {y : ℝ}, ContDiffAt ℝ ⊤ ψ (c₂ * y) →
      iteratedDeriv p (fun z ↦ c₁ * ψ (c₂ * z)) y = c₁ * c₂ ^ p * iteratedDeriv p ψ (c₂ * y)
  | 0, _, _ => by simp
  | p + 1, y, hψ => by
    have hev : iteratedDeriv p (fun z ↦ c₁ * ψ (c₂ * z)) =ᶠ[nhds y]
        fun z ↦ c₁ * c₂ ^ p * iteratedDeriv p ψ (c₂ * z) :=
      ((continuous_const.mul continuous_id).continuousAt.eventually (hψ.eventually (by simp))).mono
        fun z hz ↦ iteratedDeriv_const_mul_comp_const_mul p hz
    have hder : HasDerivAt (fun z ↦ c₁ * c₂ ^ p * iteratedDeriv p ψ (c₂ * z))
        (c₁ * c₂ ^ p * (deriv (iteratedDeriv p ψ) (c₂ * y) * c₂)) y :=
      (((contDiffAt_iteratedDeriv p hψ).differentiableAt (by simp)).hasDerivAt.comp y
        (by simpa using (hasDerivAt_id y).const_mul c₂)).const_mul (c₁ * c₂ ^ p)
    rw [iteratedDeriv_succ, hev.deriv_eq, hder.deriv, ← iteratedDeriv_succ, pow_succ]; ring

private lemma exists_uniform_invDerivOp_close {s : ℝ} (hs : 0 < s) :
    ∀ P' : ℕ, ∃ Kmax η₀ : ℝ, 0 ≤ Kmax ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ p < P', ∀ {f : ℝ → ℝ} {I : Set ℝ} {u η : ℝ},
        IsOpen I → I ⊆ Set.Ioo 1 2 → u ∈ I → ContDiffOn ℝ ⊤ f I → 0 ≤ η → η ≤ η₀ →
        (∀ j ≤ p, ∀ z ∈ I, |iteratedDeriv j f z - iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z| ≤
          η * |iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z|) →
        |invDerivOp p f u - invDerivOp p (fun t : ℝ ↦ t ^ (-s)) u| ≤ Kmax * η
  | 0 => ⟨0, 1 / 2, le_rfl, by norm_num, le_rfl, fun p hp ↦ (Nat.not_lt_zero p hp).elim⟩
  | P' + 1 => by
      obtain ⟨K1, η1, hK1, hη1_pos, hη1_le, hih⟩ := exists_uniform_invDerivOp_close hs P'
      obtain ⟨Kp, _, hKp, _, ηp, hηp_pos, _, hcp⟩ := exists_closeAt_invDerivOp s hs P' 0
      refine ⟨max K1 Kp, min η1 ηp, by positivity, lt_min hη1_pos hηp_pos,
        (min_le_left _ _).trans hη1_le, fun p hp {f I u η} hI hIsub hu hf hη0 hη_le hbd ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp' | rfl
      · exact (hih p hp' hI hIsub hu hf hη0 (hη_le.trans (min_le_left _ _)) hbd).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0)
      · have h0 := (hcp hI hIsub hu hf hη0 (hη_le.trans (min_le_right _ _)) hbd).2.2 0 le_rfl
        simpa only [iteratedDeriv_zero] using
          h0.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0)

private lemma legendre_point_bound {P p : ℕ} (hp : p < P) {f : ℝ → ℝ}
    {s δ ε_out Kmax B A Y u y val : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hA : 0 < A) (hY : 0 < Y) (hy_pos : 0 < y)
    (hδ0 : 0 < δ) (hδ_qtr : δ ≤ 1 / 4) (hu1 : 1 < u) (_hu2 : u < 2)
    (hfu : f u = A⁻¹ * y) (hval : val = -(B * A⁻¹ ^ p * invDerivOp p f u))
    (hinv_bd : |invDerivOp p f u - invDerivOp p (fun t : ℝ ↦ t ^ (-s)) u| ≤ Kmax * δ)
    (h0_bd : |f u - u ^ (-s)| ≤ δ * u ^ (-s))
    (hCδ : ((max 1 s) ^ P * (5 / 4 : ℝ) ^ (1 / s + (P : ℝ)) * Kmax +
        (1 / s + (P : ℝ)) * max ((3 / 2 : ℝ) ^ (1 / s + (P : ℝ))) 2) * δ ≤ ε_out) :
    |val - (-1 : ℝ) * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (1 / s + (i : ℝ))) *
        (B * (A / Y) ^ (1 / s) * Y ^ (1 / s)) * y ^ (-(1 / s + (p : ℝ)))| ≤
      ε_out * (∏ i ∈ Finset.range p, (1 / s + (i : ℝ))) *
        (B * (A / Y) ^ (1 / s) * Y ^ (1 / s)) * y ^ (-(1 / s + (p : ℝ))) := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu1
  let P_inv : ℝ := ∏ i ∈ Finset.range p, (1 / s + (i : ℝ))
  have hPinv_pos : 0 < P_inv := Finset.prod_pos fun i _ ↦ by positivity
  let t : ℝ := (y / A) * u ^ s
  have ht_bd : 1 - δ ≤ t ∧ t ≤ 1 + δ := by
    have hus : u ^ (-s) * u ^ s = 1 := by
      rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
    rw [hfu] at h0_bd
    rw [show t = (A⁻¹ * y) * u ^ s by dsimp [t]; ring]
    have h0' := abs_le.mp h0_bd
    have hlo := mul_le_mul_of_nonneg_right h0'.1 (Real.rpow_nonneg hu_pos.le s)
    have hhi := mul_le_mul_of_nonneg_right h0'.2 (Real.rpow_nonneg hu_pos.le s)
    rw [sub_mul, hus] at hlo hhi
    rw [neg_mul, mul_assoc δ, hus, mul_one] at hlo
    rw [mul_assoc δ, hus, mul_one] at hhi
    exact ⟨by linarith, by linarith⟩
  have hyA_le : y / A ≤ 5 / 4 := by
    have hu_neg : u ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith)
    calc y / A = t * u ^ (-s) := by
          dsimp [t]; rw [mul_assoc, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (1 + δ) * 1 := mul_le_mul ht_bd.2 hu_neg (Real.rpow_nonneg hu_pos.le _) (by linarith)
      _ ≤ 5 / 4 := by linarith
  let q : ℝ := 1 / s + (p : ℝ); let qmax : ℝ := 1 / s + (P : ℝ)
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ qmax := by dsimp [q, qmax]; gcongr
  let M_y : ℝ := P_inv * (B * (A / Y) ^ (1 / s) * Y ^ (1 / s)) * y ^ (-q)
  have hMy_eq : M_y = P_inv * B * A ^ (1 / s) * y ^ (-q) := by
    dsimp [M_y]
    rw [Real.div_rpow hA.le hY.le, mul_assoc B, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hY _).ne']
    ring
  have hMy_pos : 0 < M_y := by positivity
  have hM_scale : B * A⁻¹ ^ p * P_inv * u ^ (1 + (p : ℝ) * s) = M_y * t ^ q := by
    rw [hMy_eq]; dsimp [t, q]
    have hAp : A ^ (1 / s) * A ^ (-(1 / s + (p : ℝ))) = A⁻¹ ^ p := by
      rw [← Real.rpow_add hA, show 1 / s + -(1 / s + (p : ℝ)) = -(p : ℝ) by ring,
        Real.rpow_neg hA.le, Real.rpow_natCast, inv_pow]
    have hyp : y ^ (-(1 / s + (p : ℝ))) * y ^ (1 / s + (p : ℝ)) = 1 := by
      rw [← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero]
    have hus : (u ^ s) ^ (1 / s + (p : ℝ)) = u ^ (1 + (p : ℝ) * s) := by
      rw [← Real.rpow_mul hu_pos.le, mul_add, mul_one_div_cancel hs.ne', mul_comm s]
    rw [Real.mul_rpow (div_nonneg hy_pos.le hA.le) (Real.rpow_nonneg hu_pos.le s),
      Real.div_rpow hy_pos.le hA.le, div_eq_mul_inv (y ^ _), ← Real.rpow_neg hA.le, hus]
    calc B * A⁻¹ ^ p * P_inv * u ^ (1 + (p : ℝ) * s)
        = B * (A ^ (1 / s) * A ^ (-(1 / s + (p : ℝ)))) * P_inv * u ^ (1 + (p : ℝ) * s) *
            (y ^ (-(1 / s + (p : ℝ))) * y ^ (1 / s + (p : ℝ))) := by rw [hAp, hyp, mul_one]
      _ = P_inv * B * A ^ (1 / s) * y ^ (-(1 / s + (p : ℝ))) *
            (y ^ (1 / s + (p : ℝ)) * A ^ (-(1 / s + (p : ℝ))) * u ^ (1 + (p : ℝ) * s)) := by ring
  have hPinv_inv : P_inv⁻¹ ≤ (max 1 s) ^ P := by
    have hmin_pos : 0 < min 1 (1 / s) := lt_min zero_lt_one (by positivity)
    have hprod_ge : (min 1 (1 / s)) ^ P ≤ P_inv := by
      refine (pow_le_pow_of_le_one hmin_pos.le (min_le_left _ _) hp.le).trans ?_
      rw [← Finset.card_range p, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hmin_pos.le) fun i _ ↦ ?_
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi0)
        exact le_trans (min_le_left _ _) (by linarith [div_pos one_pos hs])
    have hps : ((min 1 (1 / s)) ^ P)⁻¹ = (max 1 s) ^ P := by
      rw [← inv_pow]
      rcases le_or_gt s 1 with hs1 | hs1
      · rw [min_eq_left ((one_le_div hs).mpr hs1), inv_one, max_eq_left hs1]
      · rw [min_eq_right ((div_lt_one hs).mpr hs1).le, one_div, inv_inv, max_eq_right hs1.le]
    rw [← hps]; exact (inv_le_inv₀ hPinv_pos (by positivity)).mpr hprod_ge
  have hBAp_le : B * A⁻¹ ^ p ≤ (max 1 s) ^ P * (5 / 4 : ℝ) ^ qmax * M_y := by
    have h_eq : B * A⁻¹ ^ p = M_y * P_inv⁻¹ * (y / A) ^ q := by
      rw [hMy_eq, Real.div_rpow hy_pos.le hA.le, div_eq_mul_inv (y ^ q), ← Real.inv_rpow hA.le]
      have hyq : y ^ (-q) * y ^ q = 1 := by
        rw [← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero]
      have hAq : A ^ (1 / s) * A⁻¹ ^ q = A⁻¹ ^ p := by
        rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, ← Real.rpow_add hA,
          show 1 / s + -q = -(p : ℝ) by dsimp [q]; ring, Real.rpow_neg hA.le,
          Real.rpow_natCast, inv_pow]
      calc B * A⁻¹ ^ p = (P_inv * P_inv⁻¹) * B * (A ^ (1 / s) * A⁻¹ ^ q) * (y ^ (-q) * y ^ q) := by
            rw [mul_inv_cancel₀ hPinv_pos.ne', hAq, hyq]; ring
        _ = _ := by ring
    have hyAq_le : (y / A) ^ q ≤ (5 / 4 : ℝ) ^ qmax :=
      (Real.rpow_le_rpow (div_nonneg hy_pos.le hA.le) hyA_le hq_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le)
    rw [h_eq]
    calc M_y * P_inv⁻¹ * (y / A) ^ q
        ≤ M_y * (max 1 s) ^ P * (5 / 4 : ℝ) ^ qmax := by gcongr
      _ = (max 1 s) ^ P * (5 / 4 : ℝ) ^ qmax * M_y := by ring
  have hq_max_bd : q * max ((3 / 2 : ℝ) ^ q) 2 ≤ qmax * max ((3 / 2 : ℝ) ^ qmax) 2 := by
    have : (3 / 2 : ℝ) ^ q ≤ (3 / 2 : ℝ) ^ qmax :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
    gcongr
  have hdiff_split : val - (-1 : ℝ) * (-1 : ℝ) ^ p * M_y =
      -(B * A⁻¹ ^ p * (invDerivOp p f u - invDerivOp p (fun t : ℝ ↦ t ^ (-s)) u)) +
        (-1 : ℝ) * (-1 : ℝ) ^ p * M_y * (t ^ q - 1) := by
    rw [hval, invDerivOp_rpow s hs p hu_pos]
    linear_combination -((-1 : ℝ) ^ p) * hM_scale
  have hterm1 : |B * A⁻¹ ^ p * (invDerivOp p f u - invDerivOp p (fun t : ℝ ↦ t ^ (-s)) u)| ≤
      ((max 1 s) ^ P * (5 / 4 : ℝ) ^ qmax * Kmax * δ) * M_y := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * A⁻¹ ^ p)]
    exact (mul_le_mul hBAp_le hinv_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : |(-1 : ℝ) * (-1 : ℝ) ^ p * M_y * (t ^ q - 1)| ≤
      (qmax * max ((3 / 2 : ℝ) ^ qmax) 2 * δ) * M_y := by
    have hσp : |(-1 : ℝ) * (-1 : ℝ) ^ p| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rw [mul_assoc _ M_y, abs_mul, hσp, one_mul, abs_mul, abs_of_pos hMy_pos]
    exact ((mul_le_mul_of_nonneg_left (abs_rpow_sub_one_le hq_pos hδ0.le (by linarith)
      ht_bd.1 ht_bd.2) hMy_pos.le).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq_max_bd hδ0.le) hMy_pos.le)).trans_eq (by ring)
  rw [show (-1 : ℝ) * (-1 : ℝ) ^ p * P_inv * (B * (A / Y) ^ (1 / s) * Y ^ (1 / s)) * y ^ (-q) =
      (-1 : ℝ) * (-1 : ℝ) ^ p * M_y by dsimp [M_y]; ring,
    show ε_out * P_inv * (B * (A / Y) ^ (1 / s) * Y ^ (1 / s)) * y ^ (-q) =
      ε_out * M_y by dsimp [M_y]; ring]
  calc |val - (-1 : ℝ) * (-1 : ℝ) ^ p * M_y|
      ≤ |-(B * A⁻¹ ^ p * (invDerivOp p f u - invDerivOp p (fun t : ℝ ↦ t ^ (-s)) u))| +
          |(-1 : ℝ) * (-1 : ℝ) ^ p * M_y * (t ^ q - 1)| := by rw [hdiff_split]; exact abs_add_le _ _
    _ ≤ ((max 1 s) ^ P * (5 / 4 : ℝ) ^ qmax * Kmax +
          qmax * max ((3 / 2 : ℝ) ^ qmax) 2) * δ * M_y := by
        rw [abs_neg]; exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    _ ≤ ε_out * M_y := mul_le_mul_of_nonneg_right hCδ hMy_pos.le

/-- Uniform finite-order monomial-scale transfer for the Legendre transform. -/
public theorem exists_delta_hasMonomialScaleOrder_legendreTransform
    (P : ℕ) (hP : 2 ≤ P) {s ε_out : ℝ} (hs : 0 < s) (hε_out : 0 < ε_out) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ {B h A Y H : ℝ} {g : ℝ → ℝ},
        0 < B → 0 < h → h ≤ B → 0 < A → 0 < Y → 0 ≤ H →
        HasMonomialScaleOrder P g B h s A δ →
        (∀ x ∈ Set.Icc B (B + h), 0 < deriv g x) →
        Set.Icc Y (Y + H) ⊆ deriv g '' Set.Ioo B (B + h) →
        let ϕ := Function.invFunOn (deriv g) (Set.Ioo B (B + h))
        let gstar : ℝ → ℝ := fun y ↦ g (ϕ y) - y * ϕ y
        (∀ y ∈ Set.Icc Y (Y + H), HasDerivAt gstar (-ϕ y) y) ∧
          HasMonomialScaleOrder P gstar Y H (1 / s) (B * (A / Y) ^ (1 / s)) ε_out := by
  obtain ⟨Kmax, η₀, hKmax, hη₀_pos, _, hinv_close⟩ := exists_uniform_invDerivOp_close hs P
  let qmax : ℝ := 1 / s + (P : ℝ); let P_scale : ℝ := (max 1 s) ^ P
  let C_err : ℝ := P_scale * (5 / 4 : ℝ) ^ qmax * Kmax + qmax * max ((3 / 2 : ℝ) ^ qmax) 2
  have hC_err_pos : 0 < C_err := by
    have : 0 < qmax * max ((3 / 2 : ℝ) ^ qmax) 2 := by positivity
    have : 0 ≤ P_scale * (5 / 4 : ℝ) ^ qmax * Kmax := by positivity
    dsimp [C_err]; linarith
  let δ : ℝ := min η₀ (min (1 / 4) (ε_out / C_err))
  have hδ_pos : 0 < δ := lt_min hη₀_pos (lt_min (by norm_num) (div_pos hε_out hC_err_pos))
  have hδ_qtr : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_half : δ < 1 / 2 := hδ_qtr.trans_lt (by norm_num)
  refine ⟨δ, hδ_pos, hδ_half, fun {B h A Y H g} hB hh0 hhB hA hY hH hg hdg_pos hYsub ↦ ?_⟩
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨_, hcd, σ, hσ, hbd⟩
  have hσ1 : σ = 1 := by
    rcases hσ with rfl | rfl; · rfl
    have hp0 := hbd 0 (by omega) B ⟨le_rfl, by linarith⟩
    simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one,
      Nat.cast_zero, add_zero, iteratedDeriv_one] at hp0
    have hB_pow : B ^ s * B ^ (-s) = 1 := by rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero]
    have h1 : (-1 : ℝ) * (A * B ^ s) * B ^ (-s) = -A := by linear_combination -A * hB_pow
    have h2 : δ * (A * B ^ s) * B ^ (-s) = δ * A := by linear_combination δ * A * hB_pow
    rw [h1, h2, sub_neg_eq_add, abs_of_pos (by linarith [hdg_pos B ⟨le_rfl, by linarith⟩])] at hp0
    linarith [mul_lt_mul_of_pos_right hδ_half hA, hdg_pos B ⟨le_rfl, by linarith⟩]
  subst hσ1
  set S : Set ℝ := Set.Ioo B (B + h); have hS_open : IsOpen S := isOpen_Ioo
  have hcd_S : ContDiffOn ℝ ⊤ g S := hcd.mono Set.Ioo_subset_Icc_self
  have hdg_cd_S : ContDiffOn ℝ ⊤ (deriv g) S := hcd_S.deriv_of_isOpen hS_open (by simp)
  have hd2_neg : ∀ x ∈ S, deriv (deriv g) x < 0 := fun x hx ↦ by
    have hp1 := hbd 1 (by omega) x (Set.Ioo_subset_Icc_self hx)
    simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero, pow_one,
      Nat.cast_one, mul_neg, mul_one, iteratedDeriv_succ, iteratedDeriv_zero] at hp1
    have hM_pos : 0 < s * (A * B ^ s) * x ^ (-(s + 1)) := by
      have : 0 < x := lt_trans hB hx.1; positivity
    linarith [(abs_le.mp hp1).2, mul_lt_mul_of_pos_right hδ_half hM_pos]
  have hdg_anti : StrictAntiOn (deriv g) S :=
    strictAntiOn_of_deriv_neg (convex_Ioo B (B + h)) hdg_cd_S.continuousOn
      fun x hx ↦ by rw [interior_Ioo] at hx; exact hd2_neg x hx
  have hdg_ne : ∀ x ∈ S, deriv (deriv g) x ≠ 0 := fun x hx ↦ (hd2_neg x hx).ne
  obtain ⟨hU_open, hϕ_cd, _⟩ :=
    invDerivOp_contDiff_and_iteratedDeriv hS_open hdg_cd_S hdg_anti hdg_ne
  set ϕ := Function.invFunOn (deriv g) S
  set gstar : ℝ → ℝ := fun y ↦ g (ϕ y) - y * ϕ y
  have hbij_g : Set.BijOn (deriv g) S (deriv g '' S) :=
    ⟨Set.mapsTo_image _ _, hdg_anti.injOn, Set.surjOn_image _ _⟩
  have hgstar_deriv : ∀ y ∈ deriv g '' S, HasDerivAt gstar (-ϕ y) y := fun y hy ↦ by
    have hgx := hbij_g.surjOn.rightInvOn_invFunOn hy
    have hϕ_d := ((hϕ_cd.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    have hg_d := ((hcd_S.contDiffAt (hS_open.mem_nhds
      (hbij_g.surjOn.mapsTo_invFunOn hy))).differentiableAt (by simp)).hasDerivAt
    exact ((hg_d.comp y hϕ_d).sub ((hasDerivAt_id y).mul hϕ_d)).congr_deriv (by simp [hgx])
  refine ⟨fun y hy ↦ hgstar_deriv y (hYsub hy), ?_⟩
  have hcd_gstar : ContDiffOn ℝ ⊤ gstar (Set.Icc Y (Y + H)) := fun y hy ↦ by
    have hyU := hYsub hy
    have hϕ_at := hϕ_cd.contDiffAt (hU_open.mem_nhds hyU)
    have hg_at := hcd_S.contDiffAt (hS_open.mem_nhds (hbij_g.surjOn.mapsTo_invFunOn hyU))
    exact ((hg_at.comp y hϕ_at).sub (contDiffAt_id.mul hϕ_at)).contDiffWithinAt
  refine hasMonomialScaleOrder_iff.mpr
    ⟨by positivity, hcd_gstar, -1, Or.inr rfl, fun p hp y hy ↦ ?_⟩
  have hyU := hYsub hy; have hy_pos : 0 < y := lt_of_lt_of_le hY hy.1
  have hiter_gstar : iteratedDeriv (p + 1) gstar y = -iteratedDeriv p ϕ y := by
    have hev : deriv gstar =ᶠ[nhds y] fun z ↦ -ϕ z :=
      Filter.eventually_of_mem (hU_open.mem_nhds hyU) fun z hz ↦ (hgstar_deriv z hz).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq p, iteratedDeriv_fun_neg]
  set I : Set ℝ := Set.Ioo 1 (1 + h / B); have hI_open : IsOpen I := isOpen_Ioo
  have hI_sub : I ⊆ Set.Ioo 1 2 := Set.Ioo_subset_Ioo_right (by linarith [(div_le_one hB).mpr hhB])
  set f : ℝ → ℝ := fun z ↦ deriv g (B * z) / A
  have hB_end : B * (1 + h / B) = B + h := by field_simp [hB.ne']
  have hBz_mem : ∀ {z}, z ∈ I → B * z ∈ S := fun {z} hz ↦
    ⟨by nlinarith [hz.1], by rw [← hB_end]; exact mul_lt_mul_of_pos_left hz.2 hB⟩
  have hf_cd : ContDiffOn ℝ ⊤ f I := fun z hz ↦
    (((hdg_cd_S.contDiffAt (hS_open.mem_nhds (hBz_mem hz))).comp z
      (contDiffAt_const.mul contDiffAt_id)).div_const A).contDiffWithinAt
  have hf_anti : StrictAntiOn f I := fun z₁ hz₁ z₂ hz₂ hlt ↦
    div_lt_div_of_pos_right
      (hdg_anti (hBz_mem hz₁) (hBz_mem hz₂) (mul_lt_mul_of_pos_left hlt hB)) hA
  have hf_deriv_ne : ∀ z ∈ I, deriv f z ≠ 0 := fun z hz ↦ by
    have h1 : HasDerivAt (fun t ↦ deriv g (B * t)) (deriv (deriv g) (B * z) * B) z :=
      ((hdg_cd_S.contDiffAt (hS_open.mem_nhds (hBz_mem hz))).differentiableAt
        (by simp)).hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul B)
    rw [(h1.div_const A).deriv]
    exact div_ne_zero (mul_ne_zero (hdg_ne _ (hBz_mem hz)) hB.ne') hA.ne'
  obtain ⟨hfU_open, hϕf_cd, hϕf_inv⟩ :=
    invDerivOp_contDiff_and_iteratedDeriv hI_open hf_cd hf_anti hf_deriv_ne
  set ϕ_f := Function.invFunOn f I
  have hϕ_scale : ϕ =ᶠ[nhds y] fun z ↦ B * ϕ_f (A⁻¹ * z) := by
    have hinv_map : f '' I = (fun w ↦ w / A) '' (deriv g '' S) := by
      ext w; simp only [Set.mem_image]; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨deriv g (B * z), ⟨B * z, hBz_mem hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x / B, ⟨(lt_div_iff₀ hB).mpr (by linarith [hx.1]),
          (div_lt_iff₀ hB).mpr (by rw [mul_comm, hB_end]; exact hx.2)⟩,
          by simp only [f, mul_div_cancel₀ _ hB.ne']⟩
    filter_upwards [hU_open.mem_nhds hyU] with z hz
    have hzI : A⁻¹ * z ∈ f '' I := hinv_map ▸ ⟨z, hz, by ring⟩
    have hbij_f : Set.BijOn f I (f '' I) :=
      ⟨Set.mapsTo_image f I, hf_anti.injOn, Set.surjOn_image f I⟩
    have hdg_eq : deriv g (B * ϕ_f (A⁻¹ * z)) = z :=
      (div_left_inj₀ hA.ne').mp ((hbij_f.surjOn.rightInvOn_invFunOn hzI).trans (by ring))
    exact hdg_anti.injOn (hbij_g.surjOn.mapsTo_invFunOn hz)
      (hBz_mem (hbij_f.surjOn.mapsTo_invFunOn hzI))
      (by rw [hbij_g.surjOn.rightInvOn_invFunOn hz, hdg_eq])
  set u : ℝ := ϕ y / B
  have hu_mem : u ∈ I := by
    have hx := hbij_g.surjOn.mapsTo_invFunOn hyU
    exact ⟨(lt_div_iff₀ hB).mpr (by linarith [hx.1]),
      (div_lt_iff₀ hB).mpr (by rw [mul_comm, hB_end]; exact hx.2)⟩
  have hfu : f u = A⁻¹ * y := by
    dsimp [f, u]; rw [mul_div_cancel₀ _ hB.ne', hbij_g.surjOn.rightInvOn_invFunOn hyU]; ring
  have hϕ_iter_eq : iteratedDeriv p ϕ y = B * A⁻¹ ^ p * invDerivOp p f u := by
    have hϕf_at : ContDiffAt ℝ ⊤ ϕ_f (A⁻¹ * y) := by
      rw [← hfu]; exact hϕf_cd.contDiffAt (hfU_open.mem_nhds ⟨u, hu_mem, rfl⟩)
    rw [hϕ_scale.iteratedDeriv_eq p, iteratedDeriv_const_mul_comp_const_mul p hϕf_at,
      ← hfu, (hϕf_inv p u hu_mem).2]
  have hf_close : ∀ j ≤ p, ∀ z ∈ I,
      |iteratedDeriv j f z - iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z| ≤
        δ * |iteratedDeriv j (fun t : ℝ ↦ t ^ (-s)) z| := fun j hj z hz ↦ by
    have hz_pos : 0 < z := lt_trans zero_lt_one (hI_sub hz).1
    have hdg_at := hdg_cd_S.contDiffAt (hS_open.mem_nhds (hBz_mem hz))
    have hfj : iteratedDeriv j f z = B ^ j * A⁻¹ * iteratedDeriv (j + 1) g (B * z) := by
      have hdiv : f = fun t ↦ A⁻¹ * deriv g (B * t) := by ext t; dsimp [f]; ring
      rw [hdiv, iteratedDeriv_const_mul_comp_const_mul j hdg_at, iteratedDeriv_succ']; ring
    have hrhs_pow : B ^ j * A⁻¹ * ((A * B ^ s) * (B * z) ^ (-(s + (j : ℝ)))) =
        z ^ (-(s + (j : ℝ))) := by
      rw [Real.mul_rpow hB.le hz_pos.le, ← Real.rpow_natCast B j]
      have h1 : B ^ (j : ℝ) * (B ^ s * B ^ (-(s + (j : ℝ)))) = 1 := by
        rw [← Real.rpow_add hB, ← Real.rpow_add hB,
          show (j : ℝ) + (s + -(s + (j : ℝ))) = 0 by ring, Real.rpow_zero]
      calc B ^ (j : ℝ) * A⁻¹ * (A * B ^ s * (B ^ (-(s + (j : ℝ))) * z ^ (-(s + (j : ℝ)))))
          = (A⁻¹ * A) * (B ^ (j : ℝ) * (B ^ s * B ^ (-(s + (j : ℝ))))) *
              z ^ (-(s + (j : ℝ))) := by ring
        _ = z ^ (-(s + (j : ℝ))) := by rw [inv_mul_cancel₀ hA.ne', h1, one_mul, one_mul]
    have hscale_mul := mul_le_mul_of_nonneg_left
      (hbd j (by omega) (B * z) (Set.Ioo_subset_Icc_self (hBz_mem hz)))
      (by positivity : 0 ≤ B ^ j * A⁻¹)
    rw [← abs_of_nonneg (by positivity : 0 ≤ B ^ j * A⁻¹), ← abs_mul, mul_sub] at hscale_mul
    rw [hfj, iteratedDeriv_rpow_neg s j hz_pos]
    have h_l : B ^ j * A⁻¹ * (1 * (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) *
          (A * B ^ s) * (B * z) ^ (-(s + (j : ℝ)))) =
        (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * z ^ (-(s + (j : ℝ))) := by
      linear_combination (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * hrhs_pow
    have h_r : |B ^ j * A⁻¹| * (δ * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * (A * B ^ s) *
          (B * z) ^ (-(s + (j : ℝ)))) =
        δ * |(-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * z ^ (-(s + (j : ℝ)))| := by
      rw [abs_of_nonneg (by positivity : 0 ≤ B ^ j * A⁻¹), abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity),
        abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
      linear_combination δ * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * hrhs_pow
    rwa [h_l, h_r] at hscale_mul
  have hinv_bd := hinv_close p hp hI_open hI_sub hu_mem hf_cd hδ_pos.le (min_le_left _ _) hf_close
  have hu2 := hI_sub hu_mem; have hu_pos : 0 < u := lt_trans zero_lt_one hu2.1
  have h0_bd := hf_close 0 (Nat.zero_le p) u hu_mem
  simp only [iteratedDeriv_zero, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at h0_bd
  have hCδ : C_err * δ ≤ ε_out :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      hC_err_pos.le).trans_eq (mul_div_cancel₀ _ hC_err_pos.ne')
  exact legendre_point_bound hp hs hB hA hY hy_pos hδ_pos hδ_qtr hu2.1 hu2.2 hfu
    (by rw [hiter_gstar, hϕ_iter_eq]) hinv_bd h0_bd hCδ

end LegendreTransform

end CircleMethod
