module

public import PaperLib.Analysis.BanachLocalTheory.GaussianTail
public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-! # Block concentration for `(q, 1)`-summing spaces -/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

private lemma abs_units (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma rpow_inv_le {a b q : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 / q) ≤ b ↔ a ≤ b ^ q := by
  rw [one_div, rpow_inv_le_iff_of_pos ha hb hq]

private lemma expect_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    𝔼 p : α × β, f p = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  rw [← univ_product_univ, expect_product]

private lemma expect_lp_add {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} {q : ℝ} (hq : 1 ≤ q) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    (𝔼 a : α, (f a + g a) ^ q) ^ (1 / q) ≤
      (𝔼 a : α, f a ^ q) ^ (1 / q) + (𝔼 a : α, g a ^ q) ^ (1 / q) := by
  have hs (u : α → ℝ) (hu : ∀ a, 0 ≤ u a) : (𝔼 a : α, u a ^ q) ^ (1 / q) =
      (∑ a : α, u a ^ q) ^ (1 / q) / (Fintype.card α : ℝ) ^ (1 / q) := by
    rw [Fintype.expect_eq_sum_div_card,
      div_rpow (sum_nonneg fun a _ ↦ rpow_nonneg (hu a) _) (by positivity)]
  rw [hs _ (fun a ↦ add_nonneg (hf a) (hg a)), hs f hf, hs g hg, ← add_div]
  gcongr; exact Lp_add_le_of_nonneg univ hq (fun a _ ↦ hf a) (fun a _ ↦ hg a)

private lemma expect_ind {N M : ℕ} (hM : 0 < M) (j : Fin N) :
    𝔼 ξ : Fin N → Fin M, (if ξ j = ⟨0, hM⟩ then (1 : ℝ) else 0) = 1 / (M : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [Fintype.expect_equiv (Equiv.funSplitAt j (Fin M))
    (fun ξ ↦ if ξ j = ⟨0, hM⟩ then (1 : ℝ) else 0)
    (fun p ↦ if p.1 = ⟨0, hM⟩ then (1 : ℝ) else 0) (fun _ ↦ rfl), expect_prod]
  have h1 (a : Fin M) : 𝔼 _ : ({ i : Fin N // i ≠ j } → Fin M),
      (if a = ⟨0, hM⟩ then (1 : ℝ) else 0) = if a = ⟨0, hM⟩ then 1 else 0 :=
    Fintype.expect_const _
  simp [h1]

private abbrev signSup {X : Type*} [SeminormedAddCommGroup X] {n : ℕ} (v : Fin n → X) : ℝ :=
  univ.sup' univ_nonempty fun ε : Fin n → ℤˣ ↦ ‖∑ j, ε j • v j‖

private lemma signSup_nn {X : Type*} [SeminormedAddCommGroup X] {n : ℕ} (v : Fin n → X) :
    0 ≤ signSup v :=
  (norm_nonneg _).trans (le_sup' (f := fun ε : Fin n → ℤˣ ↦ ‖∑ j, ε j • v j‖) (mem_univ 1))

private lemma sum_abs_le {X : Type*} [SeminormedAddCommGroup X] {n : ℕ}
    (v : Fin n → X) (g : X →+ ℝ) (hg : ∀ z, g z ≤ ‖z‖) : ∑ j, |g (v j)| ≤ signSup v := by
  let ε : Fin n → ℤˣ := fun j ↦ if 0 ≤ g (v j) then 1 else -1
  have heq : ∑ j, |g (v j)| = g (∑ j, ε j • v j) := by
    rw [map_sum]; refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [ε]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  exact heq.le.trans ((hg _).trans
    (le_sup' (f := fun ε : Fin n → ℤˣ ↦ ‖∑ j, ε j • v j‖) (mem_univ ε)))

private lemma int_expect {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : α → Ω → ℝ} (hf : ∀ a, Integrable (f a) μ) : Integrable (fun ω ↦ 𝔼 a : α, f a ω) μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun a _ ↦ hf a).div_const _

private lemma ig_expect {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : α → Ω → ℝ} (hf : ∀ a, Integrable (f a) μ) :
    ∫ ω, 𝔼 a : α, f a ω ∂μ = 𝔼 a : α, ∫ ω, f a ω ∂μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun a _ ↦ hf a]

/-- Real sign-supremum `(r, 1)`-summing bound from `IsQPSumming r 1 id`. -/
theorem sign_sup_summing_of_isQPSumming_id {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r : ℝ≥0∞} (hr0 : 0 < r) (hr_top : r ≠ ∞)
    (hsum : IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 X)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x : Fin n → X),
      (∑ i : Fin n, ‖x i‖ ^ r.toReal) ^ (1 / r.toReal) ≤
        A * Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin n → ℤˣ ↦ ‖∑ i, ε i • x i‖) := by
  obtain ⟨C, hC0, hC⟩ := isQPSumming_iff.1 hsum
  refine ⟨2 * C, by positivity, fun n x ↦ ?_⟩
  have hw : weakLpNorm (𝕜 := 𝕜) 1 x ≤ 2 * signSup x := by
    rw [weakLpNorm_le_iff_unitBall 1 x]
    intro f hf; rw [PiLp.norm_eq_of_L1]
    have hp (L : 𝕜 →+ ℝ) (hL : ∀ z, L z ≤ ‖z‖) : ∑ i, |L (f (x i))| ≤ signSup x :=
      sum_abs_le x (L.comp f.toAddMonoidHom) fun z ↦
        (hL _).trans ((f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf))
    have hle : ∑ i, ‖f (x i)‖ ≤ ∑ i, |RCLike.re (f (x i))| + ∑ i, |RCLike.im (f (x i))| := by
      rw [← sum_add_distrib]; refine sum_le_sum fun i _ ↦ ?_
      have h := norm_add_le (RCLike.re (f (x i)) : 𝕜) ((RCLike.im (f (x i)) : 𝕜) * RCLike.I)
      rw [RCLike.re_add_im, RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal, RCLike.norm_I] at h
      split_ifs at h <;> linarith [abs_nonneg (RCLike.im (f (x i)))]
    exact (hle.trans (add_le_add (hp RCLike.reLm.toAddMonoidHom RCLike.re_le_norm)
      (hp RCLike.imLm.toAddMonoidHom RCLike.im_le_norm))).trans_eq (two_mul _).symm
  have h1 := hC n x
  rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hr0.ne' hr_top)] at h1
  simpa only [ContinuousLinearMap.id_apply] using h1.trans (by nlinarith)

private lemma expect_sup_abs_le {α : Type*} {T : Finset α} (hT : T.Nonempty)
    {F : ℝ → ℝ} (hF : Monotone F) :
    ∀ (N : ℕ) (b : α → ℝ) (v : α → Fin N → ℝ),
      (𝔼 σ : Fin N → ℤˣ, F (T.sup' hT fun t ↦ b t + ∑ j, (σ j : ℝ) * |v t j|)) ≤
        𝔼 σ : Fin N → ℤˣ, F (T.sup' hT fun t ↦ b t + ∑ j, (σ j : ℝ) * v t j)
  | 0, _, _ => by simp
  | m + 1, b, v => by
    let P (w : α → Fin (m + 1) → ℝ) (σ' : Fin m → ℤˣ) (t : α) :=
      b t + ∑ j : Fin m, (σ' j : ℝ) * w t j.succ
    have hsplit (w : α → Fin (m + 1) → ℝ) :
        𝔼 σ : Fin (m + 1) → ℤˣ, F (T.sup' hT fun t ↦ b t + ∑ j, (σ j : ℝ) * w t j) =
          (𝔼 σ', (F (T.sup' hT fun t ↦ P w σ' t + w t 0) +
            F (T.sup' hT fun t ↦ P w σ' t - w t 0))) / 2 := by
      rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ ℤˣ) _
        (fun σ ↦ F (T.sup' hT fun t ↦ b t + ∑ j, (σ j : ℝ) * w t j)) (fun _ ↦ rfl),
        expect_prod, expect_comm, expect_div]
      refine expect_congr rfl fun σ' _ ↦ ?_
      rw [Fintype.expect_eq_sum_div_card,
        show (univ : Finset ℤˣ) = {1, -1} by ext s; simp [Int.units_eq_one_or],
        sum_pair (by decide)]
      simp [P, Fin.sum_univ_succ, sub_eq_add_neg, add_comm, add_left_comm]
    rw [hsplit (fun t j ↦ |v t j|), hsplit v]; gcongr 1
    let Q := P (fun t j ↦ |v t j|)
    trans 𝔼 σ', (F (T.sup' hT fun t ↦ Q σ' t + v t 0) + F (T.sup' hT fun t ↦ Q σ' t - v t 0))
    · refine expect_le_expect fun σ' _ ↦ ?_
      set C := T.sup' hT fun t ↦ Q σ' t + v t 0
      set D := T.sup' hT fun t ↦ Q σ' t - v t 0
      have h1 (t : α) (ht : t ∈ T) :
          Q σ' t - |v t 0| ≤ min C D ∧ Q σ' t + |v t 0| ≤ max C D := by
        have := le_sup' (f := fun t ↦ Q σ' t + v t 0) ht
        have := le_sup' (f := fun t ↦ Q σ' t - v t 0) ht; grind
      have hB := sup'_le hT _ fun t ht ↦ (h1 t ht).1
      have hA := sup'_le hT _ fun t ht ↦ (h1 t ht).2
      rcases le_total C D with h | h
      · linarith [hF (hA.trans_eq (max_eq_right h)), hF (hB.trans (min_le_left _ _))]
      · linarith [hF (hA.trans_eq (max_eq_left h)), hF (hB.trans (min_le_right _ _))]
    · rw [expect_add_distrib, expect_add_distrib]
      refine add_le_add ?_ ?_
      · simpa [Q, P, add_assoc, add_comm, add_left_comm] using
          expect_sup_abs_le hT hF m (fun t ↦ b t + v t 0) (fun t j ↦ v t j.succ)
      · simpa [Q, P, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          expect_sup_abs_le hT hF m (fun t ↦ b t - v t 0) (fun t j ↦ v t j.succ)

private lemma thinning_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 1 ≤ q) (v : Fin N → X) :
    (𝔼 ξ : Fin N → Fin M, (signSup fun j ↦ if ξ j = ⟨0, hM⟩ then v j else 0) ^ q) ^ (1 / q) ≤
      (1 / (M : ℝ)) * signSup v +
      2 * (𝔼 ξ : Fin N → Fin M, 𝔼 σ : Fin N → ℤˣ,
        ‖∑ j : Fin N, σ j • (if ξ j = ⟨0, hM⟩ then v j else 0)‖ ^ q) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let δ (ξ : Fin N → Fin M) (j : Fin N) : ℝ := if ξ j = ⟨0, hM⟩ then 1 else 0
  have hδ0 (ξ j) : 0 ≤ δ ξ j := by dsimp only [δ]; split_ifs <;> norm_num
  have hδs (ξ j) : (if ξ j = ⟨0, hM⟩ then v j else 0) = δ ξ j • v j := by
    dsimp only [δ]; split_ifs <;> simp
  simp_rw [hδs]
  choose φ hφn hφe using fun p : (Fin N → Fin M) × (Fin N → ℤˣ) ↦
    exists_dual_vector'' ℝ (∑ j, p.2 j • (δ p.1 j • v j))
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hφe
  let Φ : Finset (StrongDual ℝ X) := univ.image φ
  have hΦ : Φ.Nonempty := (univ_nonempty (α := (Fin N → Fin M) × (Fin N → ℤˣ))).image φ
  let M0 (u : StrongDual ℝ X → ℝ) := max 0 (Φ.sup' hΦ u)
  have hM0 (u : StrongDual ℝ X → ℝ) {f} (hf : f ∈ Φ) : u f ≤ M0 u :=
    (le_sup' (f := u) hf).trans (le_max_right _ _)
  let uD (ξ : Fin N → Fin M) (f : StrongDual ℝ X) := ∑ j, (δ ξ j - 1 / (M : ℝ)) * |f (v j)|
  let uG (σ : Fin N → ℤˣ) (ξ ξ' : Fin N → Fin M) (f : StrongDual ℝ X) :=
    ∑ j, (σ j : ℝ) * (δ ξ j - δ ξ' j) * |f (v j)|
  let uH (ξ : Fin N → Fin M) (σ : Fin N → ℤˣ) (f : StrongDual ℝ X) :=
    ∑ j, (σ j : ℝ) * |δ ξ j * f (v j)|
  let D (ξ) := M0 (uD ξ)
  let G (σ ξ ξ') := M0 (uG σ ξ ξ')
  let H (ξ σ) := M0 (uH ξ σ)
  have hS (ξ) : signSup (fun j ↦ δ ξ j • v j) ≤ (1 / (M : ℝ)) * signSup v + D ξ :=
    sup'_le _ _ fun ε _ ↦ by
      have hm : φ (ξ, ε) ∈ Φ := mem_image_of_mem φ (mem_univ (ξ, ε))
      have h1 : ‖∑ j, ε j • (δ ξ j • v j)‖ ≤ ∑ j, δ ξ j * |φ (ξ, ε) (v j)| := by
        rw [← hφe (ξ, ε), map_sum]; refine sum_le_sum fun j _ ↦ ?_
        simp only [Units.smul_def, map_zsmul, zsmul_eq_mul, map_smul, smul_eq_mul]
        exact (le_abs_self _).trans_eq (by
          rw [abs_mul, abs_mul, abs_units, one_mul, abs_of_nonneg (hδ0 ξ j)])
      have h2 : ∑ j, |φ (ξ, ε) (v j)| ≤ signSup v :=
        sum_abs_le v (φ (ξ, ε)).toAddMonoidHom fun z ↦
          (le_abs_self _).trans (((φ (ξ, ε)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (hφn (ξ, ε))))
      have h3 : ∑ j, δ ξ j * |φ (ξ, ε) (v j)| =
          (1 / (M : ℝ)) * (∑ j, |φ (ξ, ε) (v j)|) + uD ξ (φ (ξ, ε)) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      exact h1.trans (h3.le.trans (add_le_add (by gcongr) (hM0 (uD ξ) hm)))
  have hmink : (𝔼 ξ, signSup (fun j ↦ δ ξ j • v j) ^ q) ^ (1 / q) ≤
      (1 / (M : ℝ)) * signSup v + (𝔼 ξ, D ξ ^ q) ^ (1 / q) := by
    have := signSup_nn v
    refine (rpow_le_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (signSup_nn _) _)
      (expect_le_expect fun ξ _ ↦ rpow_le_rpow (signSup_nn _) (hS ξ) hq0.le)
      (by positivity)).trans ((expect_lp_add hq (fun _ ↦ by positivity)
        fun _ ↦ le_max_left _ _).trans_eq ?_)
    rw [Fintype.expect_const, ← rpow_mul (by positivity), mul_one_div_cancel hq0.ne', rpow_one]
  have hJ (ξ) : D ξ ^ q ≤ 𝔼 ξ', G 1 ξ ξ' ^ q := by
    have hD_le : D ξ ≤ 𝔼 ξ', G 1 ξ ξ' :=
      max_le (expect_nonneg fun _ _ ↦ le_max_left _ _) <| sup'_le _ _ fun f hf ↦ by
        have hm : uD ξ f = 𝔼 ξ', uG 1 ξ ξ' f := by
          dsimp only [uD, uG]; rw [expect_sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
          simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_mul, ← expect_mul,
            expect_sub_distrib, Fintype.expect_const, δ, expect_ind hM j]
        rw [hm]; exact expect_le_expect fun ξ' _ ↦ hM0 (uG 1 ξ ξ') hf
    refine (rpow_le_rpow (le_max_left _ _) hD_le hq0.le).trans ?_
    have hc : (0 : ℝ) < Fintype.card (Fin N → Fin M) := Nat.cast_pos.2 Fintype.card_pos
    simpa [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, smul_eq_mul, ← mul_sum] using
      (convexOn_rpow hq).map_sum_le (t := univ)
        (w := fun _ ↦ (Fintype.card (Fin N → Fin M) : ℝ)⁻¹) (p := G 1 ξ)
        (fun _ _ ↦ inv_nonneg.2 hc.le)
        (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
        (fun _ _ ↦ le_max_left _ _)
  have hsym (σ) : 𝔼 ξ, 𝔼 ξ', G 1 ξ ξ' ^ q = 𝔼 ξ, 𝔼 ξ', G σ ξ ξ' ^ q := by
    let swf (p : (Fin N → Fin M) × (Fin N → Fin M)) :=
      (fun j ↦ if σ j = 1 then p.1 j else p.2 j, fun j ↦ if σ j = 1 then p.2 j else p.1 j)
    have hsw : Function.Involutive swf := fun _ ↦ by ext j <;> dsimp [swf] <;> split_ifs <;> rfl
    rw [← expect_prod (fun p ↦ G 1 p.1 p.2 ^ q), ← expect_prod (fun p ↦ G σ p.1 p.2 ^ q)]
    refine Fintype.expect_equiv hsw.toPerm _ _ fun ⟨ξ, ξ'⟩ ↦ ?_
    dsimp only [G, M0, uG]; congr 2
    refine sup'_congr hΦ rfl fun f _ ↦ sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (σ j) with h | h <;> simp [swf, δ, h]
  have h2 : (𝔼 ξ, D ξ ^ q) ^ (1 / q) ≤ 2 * (𝔼 ξ, 𝔼 σ, H ξ σ ^ q) ^ (1 / q) := by
    have hpt (ξ ξ' σ) : G σ ξ ξ' ≤ H ξ σ + H ξ' (-σ) :=
      max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) <| sup'_le _ _ fun f hf ↦ by
        have heq : uG σ ξ ξ' f = uH ξ σ f + uH ξ' (-σ) f := by
          dsimp only [uG, uH]; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hδ0 ξ j), abs_of_nonneg (hδ0 ξ' j)]
          simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg]; ring
        rw [heq]; exact add_le_add (hM0 (uH ξ σ) hf) (hM0 (uH ξ' (-σ)) hf)
    have hm3 := expect_lp_add
      (f := fun p : (Fin N → Fin M) × (Fin N → Fin M) × (Fin N → ℤˣ) ↦ H p.1 p.2.2)
      (g := fun p ↦ H p.2.1 (-p.2.2)) hq (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _)
    simp_rw [expect_prod] at hm3
    have hneg (ξ') : 𝔼 σ, H ξ' (-σ) ^ q = 𝔼 σ, H ξ' σ ^ q :=
      Fintype.expect_equiv (Equiv.neg _) _ _ fun _ ↦ rfl
    simp_rw [Fintype.expect_const, hneg, ← two_mul] at hm3
    refine (rpow_le_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (le_max_left _ _) _) ?_
      (by positivity)).trans hm3
    refine (expect_le_expect fun ξ _ ↦ hJ ξ).trans ?_
    calc 𝔼 ξ, 𝔼 ξ', G 1 ξ ξ' ^ q = 𝔼 σ, 𝔼 ξ, 𝔼 ξ', G σ ξ ξ' ^ q := by
          simp_rw [← hsym, Fintype.expect_const]
      _ = 𝔼 ξ, 𝔼 ξ', 𝔼 σ, G σ ξ ξ' ^ q := by
          rw [expect_comm]; exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _
      _ ≤ _ := expect_le_expect fun ξ _ ↦ expect_le_expect fun ξ' _ ↦
          expect_le_expect fun σ _ ↦ rpow_le_rpow (le_max_left _ _) (hpt ξ ξ' σ) hq0.le
  have hH : 𝔼 ξ, 𝔼 σ, H ξ σ ^ q ≤ 𝔼 ξ, 𝔼 σ : Fin N → ℤˣ, ‖∑ j, σ j • (δ ξ j • v j)‖ ^ q := by
    refine expect_le_expect fun ξ _ ↦ ?_
    have hcon := expect_sup_abs_le hΦ
      (fun _ _ h ↦ rpow_le_rpow (le_max_left _ _) (max_le_max_left _ h) hq0.le)
      N (fun _ ↦ 0) (fun f j ↦ δ ξ j * f (v j))
    simp only [zero_add] at hcon
    refine hcon.trans (expect_le_expect fun σ _ ↦
      rpow_le_rpow (le_max_left _ _) (max_le (norm_nonneg _) (sup'_le _ _ fun f hf ↦ ?_)) hq0.le)
    obtain ⟨p, _, rfl⟩ := mem_image.1 hf
    have heq : ∑ j, (σ j : ℝ) * (δ ξ j * φ p (v j)) = φ p (∑ j, σ j • (δ ξ j • v j)) := by
      simp [map_sum, Units.smul_def, map_zsmul, zsmul_eq_mul, map_smul, smul_eq_mul]
    exact heq.le.trans ((le_abs_self _).trans (((φ p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hφn p))))
  exact hmink.trans (add_le_add le_rfl (h2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ rpow_nonneg (le_max_left _ _) _)
      hH (by positivity)) (by norm_num))))

/-- Coordinate map `g ↦ ∑ i, g_i • y_i`. -/
def coordLinOp {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (y : Fin n → X) : EuclideanSpace ℝ (Fin n) →L[ℝ] X :=
  ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (y i)

@[simp]
theorem coordLinOp_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (y : Fin n → X) (g : EuclideanSpace ℝ (Fin n)) :
    coordLinOp y g = ∑ i : Fin n, g.ofLp i • y i := by
  simp [coordLinOp, EuclideanSpace.proj]

/-- Block-concentration exponent sequence. -/
def blockExp (q : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => blockExp q k / (2 * (1 - 1 / q + blockExp q k))

/-- Positivity of `blockExp`. -/
theorem blockExp_pos {q : ℝ} (hq : 2 < q) : ∀ k : ℕ, 0 < blockExp q k
  | 0 => by norm_num [blockExp]
  | k + 1 => by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt two_pos hq
    exact div_pos (blockExp_pos hq k) (by linarith [blockExp_pos hq k])

/-- `blockExp q k` drops below any `η > 0` for `q > 2`. -/
theorem exists_blockExp_le {q : ℝ} (hq : 2 < q) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, blockExp q k ≤ η := by
  have h1q : 1 / 2 < 1 - 1 / q := by linarith [one_div_lt_one_div_of_lt two_pos hq]
  set ρ : ℝ := 1 / (2 * (1 - 1 / q))
  have hgeom : ∀ k, blockExp q k ≤ ρ ^ k := by
    intro k; induction k with
    | zero => norm_num [blockExp]
    | succ k ih =>
      have hp := blockExp_pos hq k
      calc blockExp q (k + 1) ≤ blockExp q k / (2 * (1 - 1 / q)) := by
            dsimp [blockExp]; gcongr; linarith
        _ = ρ * blockExp q k := by dsimp [ρ]; ring
        _ ≤ ρ ^ (k + 1) := by rw [pow_succ']; gcongr
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ1).eventually
    (gt_mem_nhds hη)).exists
  exact ⟨k, (hgeom k).trans hk.le⟩

private abbrev blockOp {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n N : ℕ} (p : Fin n → Fin N) (y : Fin n → X) (j : Fin N) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] X :=
  coordLinOp fun i ↦ if p i = j then y i else 0

private def signDiag {n : ℕ} (s : Fin n → ℤˣ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ (s i : ℝ) * x.ofLp i
  invFun x := WithLp.toLp 2 fun i ↦ (s i : ℝ) * x.ofLp i
  left_inv x := by ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  right_inv x := by ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp; ring
  norm_map' x := by simp [EuclideanSpace.norm_eq, abs_units]

private lemma integral_signDiag {n : ℕ} (s : Fin n → ℤˣ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) :
    ∫ g, f (signDiag s g) ∂stdGaussian _ = ∫ g, f g ∂stdGaussian _ := by
  have h := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (φ := (signDiag s : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (by fun_prop) hf.aestronglyMeasurable
  rw [map_coisometry_stdGaussian _ fun z ↦ by
    rw [(signDiag s).adjoint_eq_symm]; exact (signDiag s).symm.norm_map z] at h
  exact h.symm

private lemma blockSum_eq {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n N : ℕ} (y : Fin n → X) (p : Fin n → Fin N) (ε : Fin N → ℤˣ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin N, ε j • blockOp p y j g = coordLinOp y (signDiag (fun i ↦ ε (p i)) g) := by
  simp only [coordLinOp_apply, smul_sum]; rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single (p i) (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
  rcases Int.units_eq_one_or (ε (p i)) with h | h <;> simp [signDiag, h]

private lemma signSup_gauss_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {n N : ℕ} (hN : 0 < N) (p : Fin n → Fin N) (y : Fin n → X)
    {q : ℝ} (hq : 1 ≤ q) :
    Continuous (fun g ↦ signSup fun j ↦ blockOp p y j g) ∧
    Integrable (fun g ↦ (signSup fun j ↦ blockOp p y j g) ^ q) (stdGaussian _) ∧
    (∫ g, (signSup fun j ↦ blockOp p y j g) ^ q ∂stdGaussian _) ^ (1 / q) ≤
      (∫ g, ‖coordLinOp y g‖ ^ q ∂stdGaussian _) ^ (1 / q) +
      2 * (q + 1) * π * (N : ℝ) ^ (1 / 2 : ℝ) * ‖coordLinOp y‖ := by
  have hq0 : 0 < q := by linarith
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let T := coordLinOp y
  let f (ε : Fin N → ℤˣ) (g : EuclideanSpace ℝ (Fin n)) : ℝ := ‖∑ j, ε j • blockOp p y j g‖
  have hf_eq (ε g) : f ε g = ‖T (signDiag (fun i ↦ ε (p i)) g)‖ := by
    dsimp only [f, T]; rw [blockSum_eq]
  have hf_lip : ∀ ε ∈ (univ : Finset (Fin N → ℤˣ)), LipschitzWith ‖T‖₊ (f ε) := fun ε _ ↦ by
    convert (lipschitzWith_one_norm.comp T.lipschitzWith).comp
      (signDiag fun i ↦ ε (p i)).isometry.lipschitzWith using 1
    · simp
    · ext g; exact hf_eq ε g
  have hf_mean (ε : Fin N → ℤˣ) : ∫ g, f ε g ∂γ = ∫ g, ‖T g‖ ∂γ := by
    simp_rw [hf_eq]; exact integral_signDiag _ T.continuous.norm
  have hm_le : ∫ g, ‖T g‖ ∂γ ≤ (∫ g, ‖T g‖ ^ q ∂γ) ^ (1 / q) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by positivity) (by positivity) hq0]
    exact ConvexOn.map_integral_le (convexOn_rpow hq)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
      (.of_forall fun _ ↦ norm_nonneg _)
      (by simpa [rpow_one] using integrable_norm_comp_rpow_stdGaussian T le_rfl)
      (integrable_norm_comp_rpow_stdGaussian T hq)
  have hsub := integral_max_pos_rpow_le_of_lipschitz univ_nonempty hf_lip hq
  simp only [coe_nnNorm] at hsub
  let m : ℝ := ∫ g, ‖T g‖ ∂γ
  let D (g) := max 0 (univ.sup' univ_nonempty fun ε : Fin N → ℤˣ ↦ f ε g - ∫ z, f ε z ∂γ)
  let S (g) := signSup fun j ↦ blockOp p y j g
  have hsup_c {u : (Fin N → ℤˣ) → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ ε, Continuous (u ε)) :
      Continuous fun g ↦ univ.sup' univ_nonempty (u · g) :=
    (funext fun g ↦ (Finset.sup'_apply (s := univ) (H := univ_nonempty) (f := u) (b := g)).symm) ▸
      Continuous.finset_sup' univ_nonempty fun ε _ ↦ hu ε
  have hD_c : Continuous D :=
    continuous_const.max (hsup_c fun ε ↦ (hf_lip ε (mem_univ _)).continuous.sub continuous_const)
  have hS_c : Continuous S := hsup_c fun ε ↦ (hf_lip ε (mem_univ _)).continuous
  have hS_le (g) : S g ≤ m + D g := sup'_le _ _ fun ε _ ↦ by
    have h1 := le_sup' (f := fun ε ↦ f ε g - ∫ z, f ε z ∂γ) (mem_univ ε)
    have h2 : _ ≤ D g := le_max_right _ _
    have h3 : f ε g = m + (f ε g - ∫ z, f ε z ∂γ) := by rw [hf_mean ε]; dsimp [m]; ring
    change f ε g ≤ m + D g; linarith
  have hmink := lp_integral_add_le hq (fun _ ↦ by positivity : ∀ _, 0 ≤ m) (fun _ ↦ le_max_left _ _)
    (by fun_prop) hD_c.aestronglyMeasurable (integrable_const _) hsub.1
  have hS_int : Integrable (fun g ↦ S g ^ q) γ :=
    hmink.1.mono' (by fun_prop (disch := positivity)) <| .of_forall fun g ↦ by
      rw [norm_of_nonneg (rpow_nonneg (signSup_nn _) _)]
      exact rpow_le_rpow (signSup_nn _) (hS_le g) hq0.le
  refine ⟨hS_c, hS_int, ?_⟩
  set c : ℝ := ((univ : Finset (Fin N → ℤˣ)).card : ℝ) + 1
  have hlog : √(log c) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hc : c ≤ exp (2 * N) := by
      calc c = (2 : ℝ) ^ N + 1 := by simp [c, Fintype.card_pi]
        _ ≤ (2 : ℝ) ^ (N + 1) := by
            rw [pow_succ]; linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := N)]
        _ ≤ (exp 1) ^ (N + 1) := by gcongr; linarith [add_one_le_exp (1 : ℝ)]
        _ = exp ((N + 1 : ℕ) : ℝ) := by rw [← exp_nat_mul, mul_one]
        _ ≤ exp (2 * N) := by gcongr; push_cast; linarith
    rw [← sqrt_eq_rpow, sqrt_le_iff]
    exact ⟨by positivity, by
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg N)]
      linarith [(log_le_log (by positivity) hc).trans_eq (log_exp _)]⟩
  have h2 := (rpow_le_rpow (integral_nonneg fun _ ↦ rpow_nonneg (signSup_nn _) _)
    (integral_mono hS_int hmink.1 fun g ↦ rpow_le_rpow (signSup_nn _) (hS_le g) hq0.le)
    (by positivity)).trans hmink.2
  rw [integral_const, probReal_univ, one_smul, ← rpow_mul (by positivity : 0 ≤ m),
    mul_one_div_cancel hq0.ne', rpow_one] at h2
  have h3 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (q + 1) * π * ‖T‖)
  dsimp only [S, T, γ] at h2 hm_le hsub h3; linarith

/-- Iterative Gaussian block concentration for `(q, 1)`-summing spaces. -/
theorem block_concentration_gaussian_rpow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X),
      (∑ i : Fin m, ‖x i‖ ^ q) ^ (1 / q) ≤
        A * Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ) (p : Fin n → Fin N) (y : Fin n → X),
      (∑ j : Fin N, ∫ g : EuclideanSpace ℝ (Fin n),
        ‖coordLinOp (fun i ↦ if p i = j then y i else 0) g‖ ^ q
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q) ≤
        C * ((∫ g : EuclideanSpace ℝ (Fin n), ‖coordLinOp y g‖ ^ q
            ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q) +
          (N : ℝ) ^ (blockExp q k) * ‖coordLinOp y‖) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  set K : ℝ := 2 * (q + 1) * π
  have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith [two_le_pi]
  have hlift {n N : ℕ} (p : Fin n → Fin N) (y : Fin n → X) {c : ℝ} (hc : 0 ≤ c)
      {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF0 : ∀ g, 0 ≤ F g)
      (hFi : Integrable (fun g ↦ F g ^ q) (stdGaussian _))
      (hpt : ∀ g, (∑ j, ‖blockOp p y j g‖ ^ q) ^ (1 / q) ≤ c * F g) :
      (∑ j, ∫ g, ‖blockOp p y j g‖ ^ q ∂stdGaussian _) ^ (1 / q) ≤
        c * (∫ g, F g ^ q ∂stdGaussian _) ^ (1 / q) := by
    have hj (j : Fin N) := integrable_norm_comp_rpow_stdGaussian (blockOp p y j) hq1
    have hFint : 0 ≤ ∫ g, F g ^ q ∂stdGaussian _ := integral_nonneg fun g ↦ rpow_nonneg (hF0 g) _
    rw [rpow_inv_le hq0 (by positivity) (by positivity), mul_rpow hc (by positivity),
      ← rpow_mul hFint, one_div_mul_cancel hq0.ne', rpow_one,
      ← integral_finsetSum _ fun j _ ↦ hj j, ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun j _ ↦ hj j) (hFi.const_mul _) fun g ↦ by
      rw [← mul_rpow hc (hF0 g), ← rpow_inv_le hq0 (by positivity) (mul_nonneg hc (hF0 g))]
      exact hpt g
  intro k
  induction k with
  | zero =>
    refine ⟨A * K, by positivity, fun n N p y ↦ ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [univ_eq_empty, sum_empty, zero_rpow (one_div_ne_zero hq0.ne')]; positivity
    have hbase := signSup_gauss_le hN p y hq1
    have hle := (hlift p y hA (fun _ ↦ signSup_nn _) hbase.2.1
      fun g ↦ hsum N _).trans (mul_le_mul_of_nonneg_left hbase.2.2 hA)
    exact hle.trans (by
      dsimp only [blockExp, K]
      nlinarith [hK1, mul_nonneg hA
        (by positivity : 0 ≤ (∫ g, ‖coordLinOp y g‖ ^ q ∂stdGaussian _) ^ (1 / q))])
  | succ k ih =>
    obtain ⟨Ck, hCk0, hPk⟩ := ih
    set α : ℝ := blockExp q k
    have hα0 : 0 < α := blockExp_pos hq k
    have h1q : 1 / 2 < 1 - 1 / q := by linarith [one_div_lt_one_div_of_lt two_pos hq]
    have hα1 : α ≤ 1 := by
      cases k with
      | zero => norm_num [α, blockExp]
      | succ m =>
        dsimp only [α, blockExp]
        rw [div_le_iff₀ (by linarith [blockExp_pos hq m])]; linarith [blockExp_pos hq m]
    have hden : 0 < 1 - 1 / q + α := by linarith
    set β : ℝ := (1 / 2 : ℝ) / (1 - 1 / q + α)
    have hβ0 : 0 < β := by positivity
    refine ⟨A * K + 4 * A * Ck, by positivity, fun n N p y ↦ ?_⟩
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let T := coordLinOp y
    set R : ℝ := (∫ g, ‖T g‖ ^ q ∂γ) ^ (1 / q)
    have hR0 : 0 ≤ R := by positivity
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [univ_eq_empty, sum_empty, zero_rpow (one_div_ne_zero hq0.ne')]; positivity
    set M : ℕ := ⌈(N : ℝ) ^ β⌉₊
    have hNβ1 : 1 ≤ (N : ℝ) ^ β := one_le_rpow (by exact_mod_cast hN) hβ0.le
    have hM1 : (1 : ℝ) ≤ M := hNβ1.trans (Nat.le_ceil _)
    have hM0 : (0 : ℝ) < M := by linarith
    have hMn : 0 < M := by exact_mod_cast hM0
    have hM_le : (M : ℝ) ≤ 2 * (N : ℝ) ^ β := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ β)]
    let z₀ : Fin M := ⟨0, hMn⟩
    have : Nonempty (Fin M) := ⟨z₀⟩
    let Z (j : Fin N) (g : EuclideanSpace ℝ (Fin n)) := blockOp p y j g
    let W (ξ : Fin N → Fin M) (r : Fin M) := blockOp (ξ ∘ p) y r
    let S (g) := signSup fun j ↦ Z j g
    let I (g) := 𝔼 ξ, 𝔼 σ : Fin N → ℤˣ, ‖W ξ z₀ (signDiag (fun i ↦ σ (p i)) g)‖ ^ q
    have hbt (ξ) (σ : Fin N → ℤˣ) (g) :
        ∑ j, σ j • (if ξ j = z₀ then Z j g else 0) = W ξ z₀ (signDiag (fun i ↦ σ (p i)) g) := by
      rw [← blockSum_eq _ p]
      refine sum_congr rfl fun j _ ↦ congrArg (σ j • ·) ?_
      simp only [Z, coordLinOp_apply]; split_ifs with h
      · exact sum_congr rfl fun i _ ↦ by by_cases hp : p i = j <;> simp [hp, h]
      · exact (sum_eq_zero fun i _ ↦ by by_cases hp : p i = j <;> simp [hp, h]).symm
    set d : ℝ := (M : ℝ) ^ (-(1 - 1 / q))
    let U (g) := 2 * (M : ℝ) * I g ^ (1 / q)
    have hMd : (M : ℝ) ^ (1 / q) / M = d := by
      rw [div_eq_mul_inv, ← rpow_neg_one, ← rpow_add hM0]; dsimp only [d]; congr 1; ring
    have hpt (g) : (∑ j, ‖Z j g‖ ^ q) ^ (1 / q) ≤ (A * d) * (S g + U g) := by
      let Sξ (ξ : Fin N → Fin M) := signSup fun j ↦ if ξ j = z₀ then Z j g else 0
      have hE0 : 0 ≤ 𝔼 ξ, Sξ ξ ^ q := expect_nonneg fun _ _ ↦ rpow_nonneg (signSup_nn _) _
      have havg : ∑ j, ‖Z j g‖ ^ q ≤ (M : ℝ) * (A ^ q * 𝔼 ξ, Sξ ξ ^ q) := by
        rw [← div_le_iff₀' hM0, div_eq_mul_inv, mul_comm, ← one_div, mul_sum, mul_expect]
        calc ∑ j, (1 / (M : ℝ)) * ‖Z j g‖ ^ q
            = 𝔼 ξ : Fin N → Fin M, ∑ j, (if ξ j = z₀ then (1 : ℝ) else 0) * ‖Z j g‖ ^ q := by
              rw [expect_sum_comm]
              exact sum_congr rfl fun j _ ↦ by rw [← expect_mul, expect_ind hMn j]
          _ ≤ _ := expect_le_expect fun ξ _ ↦ by
              have h1 : ∑ j, (if ξ j = z₀ then (1 : ℝ) else 0) * ‖Z j g‖ ^ q =
                  ∑ j, ‖if ξ j = z₀ then Z j g else 0‖ ^ q :=
                sum_congr rfl fun j _ ↦ by split_ifs <;> simp [zero_rpow hq0.ne']
              rw [h1, ← mul_rpow hA (signSup_nn _),
                ← rpow_inv_le hq0 (by positivity) (mul_nonneg hA (signSup_nn _))]
              exact hsum N _
      have hthin : (𝔼 ξ, Sξ ξ ^ q) ^ (1 / q) ≤ (1 / (M : ℝ)) * S g + 2 * I g ^ (1 / q) := by
        simpa only [Sξ, S, I, z₀, hbt] using thinning_le hMn hq1 (fun j ↦ Z j g)
      calc (∑ j, ‖Z j g‖ ^ q) ^ (1 / q)
          ≤ ((M : ℝ) * (A ^ q * 𝔼 ξ, Sξ ξ ^ q)) ^ (1 / q) := by gcongr
        _ = A * (M : ℝ) ^ (1 / q) * (𝔼 ξ, Sξ ξ ^ q) ^ (1 / q) := by
            rw [mul_rpow hM0.le (by positivity), mul_rpow (by positivity) hE0,
              ← rpow_mul hA, mul_one_div_cancel hq0.ne', rpow_one]; ring
        _ ≤ A * (M : ℝ) ^ (1 / q) * ((1 / (M : ℝ)) * S g + 2 * I g ^ (1 / q)) := by gcongr
        _ = A * d * (S g + U g) := by dsimp only [U]; rw [← hMd]; field_simp [hM0.ne']
    have hbase := signSup_gauss_le hN p y hq1
    have hint (ξ) (σ : Fin N → ℤˣ) :
        Integrable (fun g ↦ ‖W ξ z₀ (signDiag (fun i ↦ σ (p i)) g)‖ ^ q) γ :=
      integrable_norm_comp_rpow_stdGaussian
        ((W ξ z₀).comp (signDiag fun i ↦ σ (p i)).toContinuousLinearMap) hq1
    have hUc : Continuous U := by
      dsimp only [U, I]; simp_rw [Fintype.expect_eq_sum_div_card]; fun_prop (disch := positivity)
    have hUp (g) : U g ^ q = (2 * (M : ℝ)) ^ q * I g := by
      dsimp only [U]
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity : 0 ≤ I g),
        one_div_mul_cancel hq0.ne', rpow_one]
    have hUi : Integrable (fun g ↦ U g ^ q) γ := by
      simp_rw [hUp]; exact (int_expect fun ξ ↦ int_expect (hint ξ)).const_mul _
    have hUn : A * d * (∫ g, U g ^ q ∂γ) ^ (1 / q) ≤ 2 * A * Ck * (R + (M : ℝ) ^ α * ‖T‖) := by
      have hswap : ∫ g, I g ∂γ = 𝔼 ξ, ∫ g, ‖W ξ z₀ g‖ ^ q ∂γ := by
        dsimp only [I]
        rw [ig_expect fun ξ ↦ int_expect (hint ξ)]
        refine expect_congr rfl fun ξ _ ↦ ?_
        rw [ig_expect (hint ξ), expect_congr rfl fun σ _ ↦
          integral_signDiag (fun i ↦ σ (p i))
            ((W ξ z₀).continuous.norm.rpow_const fun _ ↦ Or.inr hq0.le),
          Fintype.expect_const]
      have hcol (r : Fin M) : 𝔼 ξ, ∫ g, ‖W ξ z₀ g‖ ^ q ∂γ = 𝔼 ξ, ∫ g, ‖W ξ r g‖ ^ q ∂γ :=
        Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl _) (Equiv.swap z₀ r)) _ _ fun ξ ↦
          congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] X ↦ ∫ g, ‖L g‖ ^ q ∂γ) <|
            congrArg coordLinOp <| funext fun i ↦ by
              have hiff : ξ (p i) = z₀ ↔ Equiv.swap z₀ r (ξ (p i)) = r := by
                simp [Equiv.swap_apply_def]; split_ifs <;> grind
              simp [hiff]
      have hI_le : (M : ℝ) * ∫ g, I g ∂γ ≤ (Ck * (R + (M : ℝ) ^ α * ‖T‖)) ^ q := by
        rw [hswap, show (𝔼 ξ, ∫ g, ‖W ξ z₀ g‖ ^ q ∂γ) = 𝔼 r, 𝔼 ξ, ∫ g, ‖W ξ r g‖ ^ q ∂γ by
          simp_rw [← hcol, Fintype.expect_const], expect_comm, mul_expect]
        refine (expect_le_expect fun ξ _ ↦ ?_).trans_eq (Fintype.expect_const _)
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← mul_div_assoc,
          mul_div_cancel_left₀ _ hM0.ne', ← rpow_inv_le hq0 (by positivity) (by positivity)]
        exact hPk n M (ξ ∘ p) y
      have hU_eq : A * d * (∫ g, U g ^ q ∂γ) ^ (1 / q) =
          2 * A * ((M : ℝ) * ∫ g, I g ∂γ) ^ (1 / q) := by
        simp_rw [hUp]
        rw [integral_const_mul, mul_rpow (by positivity) (by positivity),
          ← rpow_mul (by positivity), mul_one_div_cancel hq0.ne', rpow_one,
          mul_rpow hM0.le (by positivity), ← hMd]
        field_simp [hM0.ne']
      rw [hU_eq, mul_assoc (2 * A)]; gcongr
      rwa [rpow_inv_le hq0 (by positivity) (by positivity)]
    have hmink := lp_integral_add_le hq1 (f := S) (g := U)
      (fun _ ↦ signSup_nn _) (fun _ ↦ by positivity)
      hbase.1.aestronglyMeasurable (by fun_prop) hbase.2.1 hUi
    have hLHS := (hlift p y (by positivity) (fun _ ↦ add_nonneg (signSup_nn _) (by positivity))
      hmink.1 hpt).trans ((mul_le_mul_of_nonneg_left hmink.2 (by positivity)).trans_eq
      (mul_add _ _ _))
    set B : ℝ := (N : ℝ) ^ blockExp q (k + 1)
    have hB_def : blockExp q (k + 1) = β * α := by
      rw [blockExp]; dsimp only [α, β]; field_simp [hden.ne']
    have hd1 : d ≤ 1 := (rpow_le_rpow_of_exponent_le hM1 (by linarith)).trans_eq (rpow_zero _)
    have hN1b : d * (N : ℝ) ^ (1 / 2 : ℝ) ≤ B := by
      calc d * (N : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((N : ℝ) ^ β) ^ (-(1 - 1 / q)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            gcongr; exact rpow_le_rpow_of_nonpos (by positivity) (Nat.le_ceil _) (by linarith)
        _ = B := by
            rw [← rpow_mul (by positivity), ← rpow_add (by positivity)]
            congr 1; rw [hB_def]; dsimp only [β]; field_simp [hden.ne']; ring
    have hN2b : (M : ℝ) ^ α ≤ 2 * B := by
      calc (M : ℝ) ^ α ≤ (2 * (N : ℝ) ^ β) ^ α := by gcongr
        _ = (2 : ℝ) ^ α * B := by
            rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul (by positivity), ← hB_def]
        _ ≤ 2 * B := by
            gcongr; exact (rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (rpow_one 2)
    have h1 : A * d * (R + K * (N : ℝ) ^ (1 / 2 : ℝ) * ‖T‖) ≤ A * K * (R + B * ‖T‖) := by
      rw [mul_assoc A, mul_assoc A]; refine mul_le_mul_of_nonneg_left ?_ hA
      nlinarith [hd1, hK1, hR0, norm_nonneg T, mul_le_mul_of_nonneg_right hN1b (norm_nonneg T)]
    have h2 : 2 * A * Ck * (R + (M : ℝ) ^ α * ‖T‖) ≤ 4 * A * Ck * (R + B * ‖T‖) := by
      have : R + (M : ℝ) ^ α * ‖T‖ ≤ 2 * (R + B * ‖T‖) := by nlinarith [hR0, hN2b, norm_nonneg T]
      nlinarith [mul_nonneg hA hCk0]
    exact (hLHS.trans (add_le_add
      (mul_le_mul_of_nonneg_left hbase.2.2 (by positivity)) hUn)).trans (by linarith only [h1, h2])

end TauCeti

end
