module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerStep

import Mathlib.Data.ZMod.Basic

/-!
# Central-Corner Simultaneous Within-Block Paving

This module proves `exists_within_block_paving_central`: in any diffuse finite von Neumann
algebra `M` with a faithful ultraweak-norm-limit tracial state `τ`, any finite family of
self-adjoint elements can be simultaneously block-paved on an equal-trace mutually equivalent
partition of a nonzero central subprojection `c ≤ z₀`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section CornerPaving

private lemma sum_orth_central_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {R : ℕ} {c₁ : M} (hc₁ : StarProjection.IsCentralStarProjection c₁)
    {w : Fin R → M} (hw_cent : ∀ s, StarProjection.IsCentralStarProjection (w s))
    (hw_orth : ∀ s₁ s₂, s₁ ≠ s₂ → w s₁ * w s₂ = 0)
    (hw_le : ∀ s, StarProjection.ProjLe (w s) c₁)
    (x : M) (hcx : c₁ * x = x) :
    ∑ s : Fin R, ‖τ.toGNS (w s * x)‖ ^ 2 ≤ ‖τ.toGNS x‖ ^ 2 := by
  have hsq : ∑ s : Fin R, ‖τ.toGNS (w s * x)‖ ^ 2 =
      ‖τ.toGNS ((∑ s : Fin R, w s) * x)‖ ^ 2 := by
    rw [Finset.sum_mul, map_sum, norm_sum_sq_of_orth Finset.univ]
    intro s₁ _ s₂ _ hne
    rw [inner_toGNS_nu, star_mul, (hw_cent s₁).isStarProjection.isSelfAdjoint.star_eq,
      mul_assoc, ← mul_assoc (w s₁) (w s₂), hw_orth s₁ s₂ hne, zero_mul, mul_zero, map_zero]
  rw [hsq]
  have hsum_le : StarProjection.ProjLe (∑ s : Fin R, w s) c₁ := by
    rw [StarProjection.projLe_iff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ (hw_le s).mul_eq
  have hsum_cent : StarProjection.IsCentralStarProjection (∑ s : Fin R, w s) :=
    isCentralStarProjection_finset_sum' Finset.univ w (fun s _ ↦ hw_cent s)
      (fun s₁ _ s₂ _ hne ↦ hw_orth s₁ s₂ hne)
  have hsum_p : IsStarProjection (∑ s : Fin R, w s) := hsum_cent.isStarProjection
  have hdiff_cent := isCentralStarProjection_sub' hc₁ hsum_cent hsum_le
  have hdiff_p : IsStarProjection (c₁ - ∑ s : Fin R, w s) := hdiff_cent.isStarProjection
  rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu]
  have hdiff_nn : 0 ≤ (τ (star x * ((c₁ - ∑ s : Fin R, w s) * x))).re := by
    have hfac : star x * ((c₁ - ∑ s : Fin R, w s) * x) =
        star ((c₁ - ∑ s : Fin R, w s) * x) * ((c₁ - ∑ s : Fin R, w s) * x) := by
      calc star x * ((c₁ - ∑ s : Fin R, w s) * x)
          = star x * (((c₁ - ∑ s : Fin R, w s) * (c₁ - ∑ s : Fin R, w s)) * x) := by
              rw [hdiff_p.isIdempotentElem.eq]
        _ = (star x * (c₁ - ∑ s : Fin R, w s)) * ((c₁ - ∑ s : Fin R, w s) * x) := by
              simp only [mul_assoc]
        _ = star ((c₁ - ∑ s : Fin R, w s) * x) * ((c₁ - ∑ s : Fin R, w s) * x) := by
              rw [star_mul, hdiff_p.isSelfAdjoint.star_eq]
    rw [hfac]
    exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg _))).1
  have hsub_eq : star x * x - star ((∑ s : Fin R, w s) * x) * ((∑ s : Fin R, w s) * x) =
      star x * ((c₁ - ∑ s : Fin R, w s) * x) := by
    rw [star_mul, hsum_p.isSelfAdjoint.star_eq, mul_assoc (star x), ← mul_assoc (∑ s : Fin R, w s),
      hsum_p.isIdempotentElem.eq, sub_mul, hcx, mul_sub]
  linarith [show (τ (star x * x)).re -
      (τ (star ((∑ s : Fin R, w s) * x) * ((∑ s : Fin R, w s) * x))).re =
      (τ (star x * ((c₁ - ∑ s : Fin R, w s) * x))).re by
    rw [← Complex.sub_re, ← map_sub, hsub_eq]]

private lemma carved_block_remainder_pieces {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {N₁ : ℕ} [NeZero N₁] {c₁ c : M}
    (_hc₁ : StarProjection.IsCentralStarProjection c₁)
    (hc : StarProjection.IsCentralStarProjection c) (_hc_le_c₁ : StarProjection.ProjLe c c₁)
    {q₁ : ZMod N₁ → M} (hq₁p : ∀ a, IsStarProjection (q₁ a))
    (_hq₁eq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q₁ a) (q₁ b))
    (_hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (a : ZMod N₁) {ma La : ℕ} (hLa_pos : 0 < La)
    {ra : Fin ma → M} (hrap : ∀ j, IsStarProjection (ra j))
    (hrao : ∀ j₁ j₂, j₁ ≠ j₂ → ra j₁ * ra j₂ = 0) (hrasum : ∑ j : Fin ma, ra j = q₁ a)
    (u₀ : M) (hu₀_p : IsStarProjection u₀) (hu₀_le : StarProjection.ProjLe u₀ c)
    (hu₀_tr : ∀ w' : M, StarProjection.IsCentralStarProjection w' →
      StarProjection.ProjLe w' c → (τ (w' * u₀)).re = (τ (w' * q₁ a)).re / (La : ℝ))
    (n_j : Fin ma → ℕ) (hsum_n_le : ∑ j : Fin ma, n_j j ≤ La)
    (f_j : ∀ j : Fin ma, Fin (n_j j) → M)
    (hfp_j : ∀ j i, IsStarProjection (f_j j i))
    (hfo_j : ∀ j i₁ i₂, i₁ ≠ i₂ → f_j j i₁ * f_j j i₂ = 0)
    (hfle_j : ∀ j i, StarProjection.ProjLe (f_j j i) (c * ra j))
    (hfeq_j : ∀ j i, StarProjection.MurrayVonNeumannEquiv (f_j j i) u₀) :
    let rem_j : Fin ma → M := fun j ↦ c * ra j - ∑ i : Fin (n_j j), f_j j i
    let K_rem : ℕ := La - ∑ j : Fin ma, n_j j
    ∃ (pF : Fin La → M) (eqP : Fin La ≃ (Σ j : Fin ma, Fin (n_j j)) ⊕ Fin K_rem),
      (∀ idx, IsStarProjection (pF idx)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → pF i₁ * pF i₂ = 0) ∧
      (∀ i₁ i₂, StarProjection.MurrayVonNeumannEquiv (pF i₁) (pF i₂)) ∧
      (∑ idx : Fin La, pF idx = c * q₁ a) ∧
      ∀ μa : Fin ma → ℝ,
        (∑ idx : Fin La, (match eqP idx with
            | Sum.inl ⟨j, _⟩ => (μa j : ℂ)
            | Sum.inr _ => 0) • pF idx) =
          c * (∑ j : Fin ma, (μa j : ℂ) • ra j) - ∑ j : Fin ma, (μa j : ℂ) • rem_j j := by
  intro rem_j K_rem
  have hrem_sum_eq : ∀ j, (∑ i : Fin (n_j j), f_j j i) + rem_j j = c * ra j := fun j ↦ by
    dsimp only [rem_j]; abel
  have hrem_p : ∀ j, IsStarProjection (rem_j j) := fun j ↦ by
    have hSp := isStarProjection_finset_sum Finset.univ (f_j j) (fun i _ ↦ hfp_j j i)
      (fun i₁ _ i₂ _ hne ↦ hfo_j j i₁ i₂ hne)
    have hSle : StarProjection.ProjLe (∑ i : Fin (n_j j), f_j j i) (c * ra j) := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (hfle_j j i).mul_eq
    exact projLe_isStarProjection_sub (isStarProjection_mul_central' hc (hrap j)) hSp hSle
  have hrem_le : ∀ j, StarProjection.ProjLe (rem_j j) (c * ra j) := fun j ↦ by
    rw [StarProjection.projLe_iff]; dsimp only [rem_j]
    rw [sub_mul, (isStarProjection_mul_central' hc (hrap j)).isIdempotentElem.eq, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hfle_j j i).mul_eq
  have hrem_o : ∀ j₁ j₂, j₁ ≠ j₂ → rem_j j₁ * rem_j j₂ = 0 := fun j₁ j₂ hj ↦ by
    have hcr_o : (c * ra j₁) * (c * ra j₂) = 0 := by
      calc (c * ra j₁) * (c * ra j₂)
          = c * (ra j₁ * c) * ra j₂ := by simp only [mul_assoc]
        _ = c * (c * ra j₁) * ra j₂ := by rw [hc.mul_comm (ra j₁)]
        _ = (c * c) * (ra j₁ * ra j₂) := by simp only [mul_assoc]
        _ = 0 := by rw [hrao j₁ j₂ hj, mul_zero]
    calc rem_j j₁ * rem_j j₂
        = (rem_j j₁ * (c * ra j₁)) * ((c * ra j₂) * rem_j j₂) := by
          rw [(hrem_le j₁).mul_eq, (hrem_le j₂).mul_eq_right (hrem_p j₂)
            (isStarProjection_mul_central' hc (hrap j₂))]
      _ = rem_j j₁ * ((c * ra j₁) * (c * ra j₂)) * rem_j j₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hcr_o, mul_zero, zero_mul]
  let N_carved : ℕ := ∑ j : Fin ma, n_j j
  let R_rem : M := ∑ j : Fin ma, rem_j j
  have hR_rem_p : IsStarProjection R_rem :=
    isStarProjection_finset_sum Finset.univ rem_j (fun j _ ↦ hrem_p j)
      (fun j₁ _ j₂ _ hj ↦ hrem_o j₁ j₂ hj)
  have hR_rem_split : R_rem + ∑ j : Fin ma, ∑ i : Fin (n_j j), f_j j i = c * q₁ a := by
    dsimp only [R_rem]; rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin ma, (rem_j j + ∑ i : Fin (n_j j), f_j j i)
        = ∑ j : Fin ma, c * ra j := Finset.sum_congr rfl fun j _ ↦ by
          rw [add_comm, hrem_sum_eq j]
      _ = c * q₁ a := by rw [← Finset.mul_sum, hrasum]
  have hR_rem_tr : ∀ w' : M, StarProjection.IsCentralStarProjection w' →
      StarProjection.ProjLe w' c →
      (τ (w' * R_rem)).re = (K_rem : ℝ) * (τ (w' * u₀)).re := fun w' hw' hw'c ↦ by
    have htot : (τ (w' * (c * q₁ a))).re = (La : ℝ) * (τ (w' * u₀)).re := by
      have hweq : w' * (c * q₁ a) = w' * q₁ a := by rw [← mul_assoc, hw'c.mul_eq]
      rw [hweq, hu₀_tr w' hw' hw'c]
      have hLa_ne : (La : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLa_pos).ne'
      field_simp [hLa_ne]
    have hcarv : (τ (w' * ∑ j : Fin ma, ∑ i : Fin (n_j j), f_j j i)).re =
        (N_carved : ℝ) * (τ (w' * u₀)).re := by
      rw [Finset.mul_sum, map_sum, Complex.re_sum]
      have hterm_j : ∀ j : Fin ma,
          (τ (∑ i : Fin (n_j j), w' * f_j j i)).re = (n_j j : ℝ) * (τ (w' * u₀)).re :=
        fun j ↦ by
          rw [map_sum, Complex.re_sum]
          have hterm_i : ∀ i : Fin (n_j j), (τ (w' * f_j j i)).re = (τ (w' * u₀)).re :=
            fun i ↦ trace_central_mul_equiv hτ_tr hw' (hfeq_j j i)
          simp_rw [hterm_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [Finset.mul_sum, hterm_j, ← Finset.sum_mul]
      dsimp only [N_carved]; push_cast; rfl
    have hadd : (τ (w' * R_rem)).re +
        (τ (w' * ∑ j : Fin ma, ∑ i : Fin (n_j j), f_j j i)).re =
        (τ (w' * (c * q₁ a))).re := by
      rw [← Complex.add_re, ← map_add, ← mul_add, hR_rem_split]
    have hK_real : (K_rem : ℝ) = (La : ℝ) - (N_carved : ℝ) := by
      dsimp only [K_rem, N_carved]; rw [Nat.cast_sub hsum_n_le]
    rw [hK_real]; linarith
  have hR_le_ca : StarProjection.ProjLe R_rem (c * q₁ a) := by
    rw [StarProjection.projLe_iff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrq : StarProjection.ProjLe (ra j) (q₁ a) := by
      rw [← hrasum]
      exact projLe_finset_sum (fun b _ ↦ hrap b) (fun b _ d _ hbd ↦ hrao b d hbd)
        (Finset.mem_univ j)
    have hcrq : StarProjection.ProjLe (c * ra j) (c * q₁ a) := by
      rw [StarProjection.projLe_iff]
      calc (c * ra j) * (c * q₁ a) = ((c * ra j) * c) * q₁ a := (mul_assoc _ _ _).symm
        _ = (c * (c * ra j)) * q₁ a := by rw [mul_assoc c (ra j) c, ← hc.mul_comm (ra j)]
        _ = (c * c) * (ra j * q₁ a) := by simp only [mul_assoc]
        _ = c * ra j := by rw [hc.isStarProjection.isIdempotentElem.eq, hrq.mul_eq]
    exact (projLe_trans (hrem_le j) hcrq).mul_eq
  have hK_part : ∃ pb : Fin K_rem → M,
      (∀ i, IsStarProjection (pb i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → pb i₁ * pb i₂ = 0) ∧
      (∀ i, StarProjection.ProjLe (pb i) R_rem) ∧
      (∀ i, StarProjection.MurrayVonNeumannEquiv (pb i) u₀) ∧
      ∑ i : Fin K_rem, pb i = R_rem := by
    by_cases hK0 : K_rem = 0
    · have hEmpty : IsEmpty (Fin K_rem) := ⟨fun i ↦ by have := i.isLt; omega⟩
      have hR0 : R_rem = 0 := by
        have htr0 : (τ R_rem).re = 0 := by
          have h := hR_rem_tr c hc (StarProjection.projLe_refl hc.isStarProjection)
          have hcR : c * R_rem = R_rem :=
            (projLe_trans hR_le_ca (projLe_central_mul (hq₁p a) hc)).mul_eq_right
              hR_rem_p hc.isStarProjection
          rwa [hcR, hK0, Nat.cast_zero, zero_mul] at h
        exact (re_eq_of_projLe_trace hfaith
          ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩ hR_rem_p
          (StarProjection.projLe_zero_left R_rem) (by simpa using htr0.symm)).symm
      exact ⟨IsEmpty.elim hEmpty, fun i ↦ hEmpty.elim i, fun i ↦ hEmpty.elim i,
        fun i ↦ hEmpty.elim i, fun i ↦ hEmpty.elim i, by simp [hR0]⟩
    · have hK_pos : 0 < K_rem := Nat.pos_of_ne_zero hK0
      obtain ⟨pb, hpb_p, hpb_o, hpb_eq, hpb_sum⟩ :=
        exists_equal_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul hK_pos hR_rem_p
      have hpb_le : ∀ i, StarProjection.ProjLe (pb i) R_rem := fun i ↦ by
        rw [← hpb_sum]
        exact projLe_finset_sum (fun b _ ↦ hpb_p b) (fun b _ d _ hbd ↦ hpb_o b d hbd)
          (Finset.mem_univ i)
      have hpb_c : ∀ i, StarProjection.ProjLe (pb i) c := fun i ↦
        projLe_trans (hpb_le i) (projLe_trans hR_le_ca (projLe_central_mul (hq₁p a) hc))
      have hpb_u₀ : ∀ i, StarProjection.MurrayVonNeumannEquiv (pb i) u₀ := fun i ↦ by
        have heq := murrayVonNeumannEquiv_of_central_trace_eq hτ_tr hfaith hc (hpb_p i)
          hu₀_p fun w' hw' hw'c ↦ by
            have hK_ne : (K_rem : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK_pos).ne'
            have hsum_w' : (K_rem : ℝ) * (τ (w' * pb i)).re = (τ (w' * R_rem)).re := by
              have hweq : ∀ b : Fin K_rem, (τ (w' * pb b)).re = (τ (w' * pb i)).re := fun b ↦
                trace_central_mul_equiv hτ_tr hw' (hpb_eq b i)
              rw [← hpb_sum, Finset.mul_sum, map_sum, Complex.re_sum,
                Finset.sum_congr rfl fun b _ ↦ hweq b, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            rw [hR_rem_tr w' hw' hw'c] at hsum_w'
            exact mul_left_cancel₀ hK_ne hsum_w'
        rwa [(hpb_c i).mul_eq_right (hpb_p i) hc.isStarProjection,
          hu₀_le.mul_eq_right hu₀_p hc.isStarProjection] at heq
      exact ⟨pb, hpb_p, hpb_o, hpb_le, hpb_u₀, hpb_sum⟩
  obtain ⟨pb, hpb_p, hpb_o, hpb_le, hpb_u₀, hpb_sum⟩ := hK_part
  let PieceIdx := (Σ j : Fin ma, Fin (n_j j)) ⊕ Fin K_rem
  have hcard_piece : Fintype.card PieceIdx = La := by
    dsimp only [PieceIdx]; rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]; change N_carved + K_rem = La; dsimp only [K_rem]; omega
  let eqP : Fin La ≃ PieceIdx := (Fintype.equivFinOfCardEq hcard_piece).symm
  let pF_raw : PieceIdx → M := fun x ↦ match x with
    | Sum.inl ⟨j, i⟩ => f_j j i
    | Sum.inr b => pb b
  have hpFp_raw : ∀ x, IsStarProjection (pF_raw x) := fun x ↦ match x with
    | Sum.inl ⟨j, i⟩ => hfp_j j i
    | Sum.inr b => hpb_p b
  have hpFo_raw : ∀ x y, x ≠ y → pF_raw x * pF_raw y = 0 := by
    have hf_rem : ∀ (j : Fin ma) (i : Fin (n_j j)) (j' : Fin ma),
        f_j j i * rem_j j' = 0 := fun j i j' ↦ by
      by_cases hj : j = j'
      · subst hj; dsimp only [rem_j]
        rw [mul_sub, (hfle_j j i).mul_eq, Finset.mul_sum, Finset.sum_eq_single i]
        · rw [(hfp_j j i).isIdempotentElem.eq, sub_self]
        · intro i' _ hi'; exact hfo_j j i i' hi'.symm
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · calc f_j j i * rem_j j' = (f_j j i * (c * ra j)) * ((c * ra j') * rem_j j') := by
              rw [(hfle_j j i).mul_eq, (hrem_le j').mul_eq_right (hrem_p j')
                (isStarProjection_mul_central' hc (hrap j'))]
          _ = f_j j i * ((c * ra j) * (c * ra j')) * rem_j j' := by simp only [mul_assoc]
          _ = 0 := by
              rw [mul_assoc c (ra j), ← mul_assoc (ra j) c, hc.mul_comm (ra j)]
              simp only [← mul_assoc]
              rw [mul_assoc (f_j j i * c * c) (ra j) (ra j'), hrao j j' hj, mul_zero, zero_mul]
    intro x y hxy
    rcases x with ⟨j₁, i₁⟩ | b₁ <;> rcases y with ⟨j₂, i₂⟩ | b₂
    · by_cases hj : j₁ = j₂
      · subst hj; exact hfo_j j₁ i₁ i₂ (fun h ↦ hxy (by rw [h]))
      · calc f_j j₁ i₁ * f_j j₂ i₂
            = (f_j j₁ i₁ * (c * ra j₁)) * ((c * ra j₂) * f_j j₂ i₂) := by
              rw [(hfle_j j₁ i₁).mul_eq, (hfle_j j₂ i₂).mul_eq_right (hfp_j j₂ i₂)
                (isStarProjection_mul_central' hc (hrap j₂))]
          _ = f_j j₁ i₁ * ((c * ra j₁) * (c * ra j₂)) * f_j j₂ i₂ := by simp only [mul_assoc]
          _ = 0 := by
              rw [mul_assoc c (ra j₁), ← mul_assoc (ra j₁) c, hc.mul_comm (ra j₁)]
              simp only [← mul_assoc]
              rw [mul_assoc (f_j j₁ i₁ * c * c) (ra j₁) (ra j₂), hrao j₁ j₂ hj, mul_zero,
                zero_mul]
    · have hfR : f_j j₁ i₁ * R_rem = 0 := by
        dsimp only [R_rem]; rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j' _ ↦ hf_rem j₁ i₁ j'
      calc f_j j₁ i₁ * pb b₂ = f_j j₁ i₁ * (R_rem * pb b₂) := by
            rw [(hpb_le b₂).mul_eq_right (hpb_p b₂) hR_rem_p]
        _ = (f_j j₁ i₁ * R_rem) * pb b₂ := by rw [← mul_assoc]
        _ = 0 := by rw [hfR, zero_mul]
    · have hRf : R_rem * f_j j₂ i₂ = 0 := by
        have hfR : f_j j₂ i₂ * R_rem = 0 := by
          dsimp only [R_rem]; rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun j' _ ↦ hf_rem j₂ i₂ j'
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hfp_j j₂ i₂) hR_rem_p hfR
      calc pb b₁ * f_j j₂ i₂ = (pb b₁ * R_rem) * f_j j₂ i₂ := by rw [(hpb_le b₁).mul_eq]
        _ = pb b₁ * (R_rem * f_j j₂ i₂) := by rw [mul_assoc]
        _ = 0 := by rw [hRf, mul_zero]
    · exact hpb_o b₁ b₂ (fun h ↦ hxy (by rw [h]))
  have hpFeq_raw : ∀ x y, StarProjection.MurrayVonNeumannEquiv (pF_raw x) (pF_raw y) := by
    have h_to_u₀ : ∀ x, StarProjection.MurrayVonNeumannEquiv (pF_raw x) u₀ := fun x ↦ match x with
      | Sum.inl ⟨j, i⟩ => hfeq_j j i
      | Sum.inr b => hpb_u₀ b
    exact fun x y ↦ (h_to_u₀ x).trans (hpFp_raw x) hu₀_p (hpFp_raw y) (h_to_u₀ y).symm
  refine ⟨fun idx ↦ pF_raw (eqP idx), eqP, fun i ↦ hpFp_raw (eqP i),
    fun i₁ i₂ hne ↦ hpFo_raw (eqP i₁) (eqP i₂) (fun h ↦ hne (eqP.injective h)),
    fun i₁ i₂ ↦ hpFeq_raw (eqP i₁) (eqP i₂), ?_, fun μa ↦ ?_⟩
  · calc ∑ idx : Fin La, pF_raw (eqP idx) = ∑ x : PieceIdx, pF_raw x :=
          Equiv.sum_comp eqP pF_raw
      _ = (∑ j : Fin ma, ∑ i : Fin (n_j j), f_j j i) + ∑ b : Fin K_rem, pb b := by
          dsimp only [PieceIdx]; rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      _ = c * q₁ a := by rw [hpb_sum, add_comm, hR_rem_split]
  · refine Eq.trans (b := ∑ j : Fin ma, (μa j : ℂ) • ∑ i : Fin (n_j j), f_j j i) ?_ ?_
    · let g : PieceIdx → M := fun x ↦ match x with
        | Sum.inl ⟨j, i⟩ => (μa j : ℂ) • f_j j i
        | Sum.inr b => (0 : ℂ) • pb b
      calc ∑ idx : Fin La,
              (match eqP idx with | Sum.inl ⟨j, _⟩ => (μa j : ℂ) | Sum.inr _ => 0) •
                pF_raw (eqP idx)
          = ∑ idx : Fin La, g (eqP idx) := Finset.sum_congr rfl fun idx _ ↦ by
              dsimp only [g, pF_raw]; cases eqP idx <;> rfl
        _ = ∑ x : PieceIdx, g x := Equiv.sum_comp eqP g
        _ = (∑ j : Fin ma, ∑ i : Fin (n_j j), (μa j : ℂ) • f_j j i) +
              ∑ b : Fin K_rem, (0 : ℂ) • pb b := by
              dsimp only [PieceIdx]; rw [Fintype.sum_sum_type, Fintype.sum_sigma]
        _ = ∑ j : Fin ma, (μa j : ℂ) • ∑ i : Fin (n_j j), f_j j i := by
              simp only [zero_smul, Finset.sum_const_zero, add_zero]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
    have h2 : c * (∑ j : Fin ma, (μa j : ℂ) • ra j) =
        ∑ j : Fin ma, (μa j : ℂ) • (c * ra j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul_comm _ _ _
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, ← hrem_sum_eq j]; congr 1; abel

private lemma carved_fourier_paving_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    {c q₁_a : M} (hc : StarProjection.IsCentralStarProjection c)
    (hq₁p : IsStarProjection q₁_a) (hca_pos : 0 < (τ (c * q₁_a)).re)
    (x_last : M) (hx_last : IsSelfAdjoint x_last)
    {ma La : ℕ} [NeZero La]
    (pF : Fin La → M) (hpFp : ∀ i, IsStarProjection (pF i))
    (hpFo : ∀ i₁ i₂, i₁ ≠ i₂ → pF i₁ * pF i₂ = 0)
    (hpFeq : ∀ i₁ i₂, StarProjection.MurrayVonNeumannEquiv (pF i₁) (pF i₂))
    (hpFsum : ∑ idx : Fin La, pF idx = c * q₁_a)
    (coeff : Fin La → ℂ) (μa : Fin ma → ℝ) {Ca : ℝ} (hμa_bounds : ∀ j, 0 ≤ μa j ∧ μa j ≤ Ca)
    (rem_j : Fin ma → M) (hrem_p : ∀ j, IsStarProjection (rem_j j))
    (hrem_o : ∀ j₁ j₂, j₁ ≠ j₂ → rem_j j₁ * rem_j j₂ = 0)
    (hrem_j_tr : ∀ j, (τ (rem_j j)).re ≤ (2 / (La : ℝ)) * (τ (c * q₁_a)).re)
    (za : M) (hcoeff_sum : ∑ idx : Fin La, coeff idx • pF idx =
      c * za - ∑ j : Fin ma, (μa j : ℂ) • rem_j j) :
    let ya : M := q₁_a * x_last * q₁_a + ((‖q₁_a * x_last * q₁_a‖ : ℝ) : ℂ) • q₁_a
    ∃ qa : ZMod La → M,
      (∀ j, IsStarProjection (qa j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → qa j₁ * qa j₂ = 0) ∧
      (∀ j₁ j₂, StarProjection.MurrayVonNeumannEquiv (qa j₁) (qa j₂)) ∧
      (∑ j : ZMod La, qa j = c * q₁_a) ∧
      ∑ j : ZMod La,
        ‖τ.toGNS (qa j * x_last * qa j -
          (τ (qa j * x_last * qa j) / τ (qa j)) • qa j)‖ ^ 2 ≤
        4 * (2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 +
          2 * (Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁_a)).re) := by
  intro ya
  have hca : IsStarProjection (c * q₁_a) := isStarProjection_mul_central' hc hq₁p
  obtain ⟨qa, hqap, hqao, hqaeq, hqasum, hqa_z'⟩ :=
    fourier_proj_from_equiv_partition_tracial hτ_tr hca hca_pos hpFp hpFo hpFeq hpFsum coeff
  set z'_a : M := ∑ idx : Fin La, coeff idx • pF idx
  have hpF_le : ∀ idx, StarProjection.ProjLe (pF idx) (c * q₁_a) := fun idx ↦ by
    rw [← hpFsum]
    exact projLe_finset_sum (fun b _ ↦ hpFp b) (fun b _ d _ hbd ↦ hpFo b d hbd)
      (Finset.mem_univ idx)
  have hz'_left : (c * q₁_a) * z'_a = z'_a := by
    dsimp only [z'_a]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [mul_smul_comm, (hpF_le idx).mul_eq_right (hpFp idx) hca]
  have hz'_right : z'_a * (c * q₁_a) = z'_a := by
    dsimp only [z'_a]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [smul_mul_assoc, (hpF_le idx).mul_eq]
  have hy_left : (c * q₁_a) * (c * ya) = c * ya := by
    dsimp only [ya]
    have hq_c : (c * q₁_a) * c = c * q₁_a := by
      rw [mul_assoc, hc.mul_comm q₁_a, ← mul_assoc, hc.isStarProjection.isIdempotentElem.eq]
    have hccq : (c * q₁_a) * q₁_a = c * q₁_a := by rw [mul_assoc, hq₁p.isIdempotentElem.eq]
    rw [mul_add, mul_add]
    congr 1
    · calc (c * q₁_a) * (c * (q₁_a * x_last * q₁_a))
          = (((c * q₁_a) * c) * q₁_a) * x_last * q₁_a := by simp only [mul_assoc]
        _ = c * (q₁_a * x_last * q₁_a) := by rw [hq_c, hccq]; simp only [mul_assoc]
    · calc (c * q₁_a) * (c * (((‖q₁_a * x_last * q₁_a‖ : ℝ) : ℂ) • q₁_a))
          = ((‖q₁_a * x_last * q₁_a‖ : ℝ) : ℂ) • (((c * q₁_a) * c) * q₁_a) := by
              rw [mul_smul_comm, mul_smul_comm]; simp only [mul_assoc]
        _ = c * (((‖q₁_a * x_last * q₁_a‖ : ℝ) : ℂ) • q₁_a) := by
              rw [hq_c, hccq, mul_smul_comm]
  have hy_right : (c * ya) * (c * q₁_a) = c * ya := by
    have hsa : IsSelfAdjoint (c * ya) := by
      change star (c * ya) = c * ya
      rw [star_mul, hc.isStarProjection.isSelfAdjoint.star_eq, hc.mul_comm]; congr 1
      dsimp only [ya]
      rw [star_add, star_mul, star_mul, hq₁p.isSelfAdjoint.star_eq, hx_last.star_eq,
        star_smul, Complex.star_def, Complex.conj_ofReal, hq₁p.isSelfAdjoint.star_eq, mul_assoc]
    have h := congrArg star hy_left
    rwa [star_mul, hca.isSelfAdjoint.star_eq, hsa.star_eq] at h
  have hy_eq : c * ya = (c * q₁_a) * x_last * (c * q₁_a) +
      ((‖q₁_a * x_last * q₁_a‖ : ℝ) : ℂ) • (c * q₁_a) := by
    dsimp only [ya]; rw [mul_add, mul_smul_comm]; congr 1
    symm
    calc (c * q₁_a) * x_last * (c * q₁_a)
        = c * ((q₁_a * x_last * c) * q₁_a) := by simp only [mul_assoc]
      _ = c * ((c * (q₁_a * x_last)) * q₁_a) := by rw [hc.mul_comm (q₁_a * x_last)]
      _ = (c * c) * (q₁_a * x_last * q₁_a) := by simp only [mul_assoc]
      _ = c * (q₁_a * x_last * q₁_a) := by rw [hc.isStarProjection.isIdempotentElem.eq]
  have hτe_eq : τ (c * q₁_a) = ((τ (c * q₁_a)).re : ℂ) :=
    Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ hca).2
  have hpav := fourier_paving_of_step_approx_corner hτ_tr.map_mul_comm hca hca_pos hτe_eq
    ((‖q₁_a * x_last * q₁_a‖ : ℝ) : ℂ) hy_eq hy_left hy_right hz'_left hz'_right
    hqap hqao hqasum hqa_z'
  have hzz' : ‖τ.toGNS (c * za - z'_a)‖ ^ 2 ≤
      (Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁_a)).re := by
    have hsub : c * za - z'_a = ∑ j : Fin ma, (μa j : ℂ) • rem_j j := by
      rw [hcoeff_sum]; abel
    rw [hsub, norm_toGNS_sum_smul_proj_sq τ Finset.univ μa rem_j
      (fun j _ ↦ hrem_p j) (fun j₁ _ j₂ _ hj ↦ hrem_o j₁ j₂ hj)]
    calc ∑ j : Fin ma, (μa j) ^ 2 * (τ (rem_j j)).re
        ≤ ∑ j : Fin ma, Ca ^ 2 * ((2 / (La : ℝ)) * (τ (c * q₁_a)).re) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hμ := hμa_bounds j
          exact mul_le_mul (pow_le_pow_left₀ hμ.1 hμ.2 2) (hrem_j_tr j)
            (positiveLinearMap_map_proj_nonneg_im_zero τ (hrem_p j)).1 (sq_nonneg _)
      _ = (Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁_a)).re := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_vec : τ.toGNS (c * ya - z'_a) =
      τ.toGNS (c * (ya - za)) + τ.toGNS (c * za - z'_a) := by
    rw [← map_add]; congr 1; rw [mul_sub]; abel
  have htr : ‖τ.toGNS (c * ya - z'_a)‖ ≤
      ‖τ.toGNS (c * (ya - za))‖ + ‖τ.toGNS (c * za - z'_a)‖ := by
    rw [hsum_vec]; exact norm_add_le _ _
  have hsq2 : ‖τ.toGNS (c * ya - z'_a)‖ ^ 2 ≤
      2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 + 2 * ‖τ.toGNS (c * za - z'_a)‖ ^ 2 := by
    calc ‖τ.toGNS (c * ya - z'_a)‖ ^ 2
        ≤ (‖τ.toGNS (c * (ya - za))‖ + ‖τ.toGNS (c * za - z'_a)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htr 2
      _ ≤ 2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 + 2 * ‖τ.toGNS (c * za - z'_a)‖ ^ 2 := by
          linarith [sq_nonneg (‖τ.toGNS (c * (ya - za))‖ - ‖τ.toGNS (c * za - z'_a)‖)]
  have hqa_pos : ∀ j : ZMod La, 0 < (τ (qa j)).re := fun j ↦ by
    have hsum_tr : (La : ℝ) * (τ (qa j)).re = (τ (c * q₁_a)).re := by
      have heq_j : ∀ j', (τ (qa j')).re = (τ (qa j)).re := fun j' ↦
        re_eq_of_murrayVonNeumannEquiv hτ_tr (hqaeq j' j)
      have := congrArg Complex.re (congrArg τ hqasum)
      rw [map_sum, Complex.re_sum] at this
      simp_rw [heq_j, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
      exact this
    have hLa_posR : (0 : ℝ) < (La : ℝ) := Nat.cast_pos.mpr (NeZero.pos La)
    calc 0 < (τ (c * q₁_a)).re / (La : ℝ) := div_pos hca_pos hLa_posR
      _ = (τ (qa j)).re := by rw [← hsum_tr, mul_div_cancel_left₀ _ hLa_posR.ne']
  have hpav' : ∑ j : ZMod La,
      ‖τ.toGNS (qa j * x_last * qa j - (τ (qa j * x_last * qa j) / τ (qa j)) • qa j)‖ ^ 2 ≤
      4 * ‖τ.toGNS (c * ya - z'_a)‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hpav
    rw [norm_toGNS_sub_scalar_proj_sq τ (hqap j) (hqa_pos j) x_last
      (τ (c * q₁_a * x_last * (c * q₁_a)) / τ (c * q₁_a))]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hqa_pos j).le)
  have hfinal_bnd : 4 * ‖τ.toGNS (c * ya - z'_a)‖ ^ 2 ≤
      4 * (2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 +
        2 * (Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁_a)).re) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖τ.toGNS (c * ya - z'_a)‖ ^ 2
        ≤ 2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 + 2 * ‖τ.toGNS (c * za - z'_a)‖ ^ 2 := hsq2
      _ ≤ 2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 +
            2 * ((Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁_a)).re) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hzz' (by norm_num))
      _ = 2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 +
            2 * (Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁_a)).re := by ring
  exact ⟨qa, hqap, hqao, hqaeq, hqasum, hpav'.trans hfinal_bnd⟩

private lemma carved_fourier_subdivide_block {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {N₁ : ℕ} [NeZero N₁] {c₁ c : M}
    (hc₁ : StarProjection.IsCentralStarProjection c₁)
    (hc : StarProjection.IsCentralStarProjection c) (hc_le_c₁ : StarProjection.ProjLe c c₁)
    (hc_pos : 0 < (τ c).re)
    {q₁ : ZMod N₁ → M} (hq₁p : ∀ a, IsStarProjection (q₁ a))
    (_hq₁o : ∀ a b, a ≠ b → q₁ a * q₁ b = 0)
    (hq₁eq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q₁ a) (q₁ b))
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (x_last : M) (hx_last : IsSelfAdjoint x_last)
    (a : ZMod N₁) {ma La L m_sum : ℕ} [NeZero La] (hLa_pos : 0 < La) (hLa_le_L : La ≤ L)
    (hma_le_msum : ma ≤ m_sum)
    {ra : Fin ma → M} (hrap : ∀ j, IsStarProjection (ra j))
    (hrao : ∀ j₁ j₂, j₁ ≠ j₂ → ra j₁ * ra j₂ = 0) (hrasum : ∑ j : Fin ma, ra j = q₁ a)
    {μa : Fin ma → ℝ} {Ca δ_osc : ℝ} (hδ_osc_pos : 0 < δ_osc)
    (hδ_osc_def : δ_osc = (2 * (L : ℝ) * ((m_sum : ℝ) + 1))⁻¹)
    (hμa_bounds : ∀ j, 0 ≤ μa j ∧ μa j ≤ Ca)
    (v_a : Fin ma → ℝ) (hv_b : ∀ j, 0 ≤ v_a j ∧ v_a j ≤ 1)
    (hv_osc : ∀ (j : Fin ma) (w' : M), StarProjection.IsCentralStarProjection w' →
      StarProjection.ProjLe w' c →
      |(τ (w' * ra j)).re - (v_a j / (N₁ : ℝ)) * (τ w').re| ≤ (δ_osc / (N₁ : ℝ)) * (τ w').re) :
    let ya : M := q₁ a * x_last * q₁ a + ((‖q₁ a * x_last * q₁ a‖ : ℝ) : ℂ) • q₁ a
    let za : M := ∑ j : Fin ma, (μa j : ℂ) • ra j
    ∃ qa : ZMod La → M,
      (∀ j, IsStarProjection (qa j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → qa j₁ * qa j₂ = 0) ∧
      (∀ j₁ j₂, StarProjection.MurrayVonNeumannEquiv (qa j₁) (qa j₂)) ∧
      (∑ j : ZMod La, qa j = c * q₁ a) ∧
      ∑ j : ZMod La,
        ‖τ.toGNS (qa j * x_last * qa j -
          (τ (qa j * x_last * qa j) / τ (qa j)) • qa j)‖ ^ 2 ≤
        4 * (2 * ‖τ.toGNS (c * (ya - za))‖ ^ 2 +
          2 * (Ca ^ 2 * (2 * (ma : ℝ)) / (La : ℝ)) * (τ (c * q₁ a)).re) := by
  intro ya za
  have hN₁_posR : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hL_pos : 0 < L := lt_of_lt_of_le hLa_pos hLa_le_L
  have hca : IsStarProjection (c * q₁ a) := isStarProjection_mul_central' hc (hq₁p a)
  have hca_tr : (τ (c * q₁ a)).re = (N₁ : ℝ)⁻¹ * (τ c).re :=
    equiv_partition_central_trace hτ_tr hc₁ hq₁eq hq₁sum hc hc_le_c₁ a
  have hca_pos : 0 < (τ (c * q₁ a)).re := by rw [hca_tr]; positivity
  obtain ⟨u_part, hu_p, hu_o, hu_eq, hu_sum⟩ :=
    exists_equal_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul hLa_pos hca
  let u₀ : M := u_part ⟨0, hLa_pos⟩
  have hu₀_le : StarProjection.ProjLe u₀ c := by
    have h1 : StarProjection.ProjLe u₀ (c * q₁ a) := by
      rw [← hu_sum]
      exact projLe_finset_sum (fun b _ ↦ hu_p b) (fun b _ d _ hbd ↦ hu_o b d hbd)
        (Finset.mem_univ _)
    exact projLe_trans h1 (projLe_central_mul (hq₁p a) hc)
  have hu₀_tr : ∀ w' : M, StarProjection.IsCentralStarProjection w' →
      StarProjection.ProjLe w' c →
      (τ (w' * u₀)).re = (τ (w' * q₁ a)).re / (La : ℝ) := fun w' hw' hw'c ↦ by
    have hLa_ne : (La : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLa_pos).ne'
    have hweq : ∀ b : Fin La, (τ (w' * u_part b)).re = (τ (w' * u₀)).re := fun b ↦
      trace_central_mul_equiv hτ_tr hw' (hu_eq b ⟨0, hLa_pos⟩)
    have hsum : (τ (w' * (c * q₁ a))).re = (La : ℝ) * (τ (w' * u₀)).re := by
      rw [← hu_sum, Finset.mul_sum, map_sum, Complex.re_sum,
        Finset.sum_congr rfl fun b _ ↦ hweq b, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hwc : w' * (c * q₁ a) = w' * q₁ a := by rw [← mul_assoc, hw'c.mul_eq]
    rw [hwc] at hsum; rw [hsum, mul_div_cancel_left₀ _ hLa_ne]
  let n_j : Fin ma → ℕ := fun j ↦
    if v_a j ≤ 2 * δ_osc then 0 else Nat.floor ((v_a j - δ_osc) * (La : ℝ))
  have hn_le_low : ∀ j : Fin ma, (n_j j : ℝ) ≤ (v_a j - δ_osc) * (La : ℝ) ∨ n_j j = 0 :=
    fun j ↦ by
      dsimp only [n_j]
      split_ifs with h
      · exact Or.inr rfl
      · refine Or.inl (Nat.floor_le ?_)
        push Not at h
        nlinarith [hδ_osc_pos, (Nat.cast_nonneg La : (0 : ℝ) ≤ La)]
  have hn_le_val : ∀ j : Fin ma, (n_j j : ℝ) ≤ v_a j * (La : ℝ) := fun j ↦ by
    rcases hn_le_low j with h | h0
    · exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hδ_osc_pos]) (Nat.cast_nonneg _))
    · rw [h0, Nat.cast_zero]; exact mul_nonneg (hv_b j).1 (Nat.cast_nonneg _)
  have hn_carve : ∀ (j : Fin ma) (w' : M), StarProjection.IsCentralStarProjection w' →
      StarProjection.ProjLe w' c →
      (n_j j : ℝ) * (τ (w' * u₀)).re ≤ (τ (w' * (c * ra j))).re := fun j w' hw' hw'c ↦ by
    have hw'c_mul : w' * (c * ra j) = w' * ra j := by rw [← mul_assoc, hw'c.mul_eq]
    rw [hw'c_mul]
    rcases hn_le_low j with h | h0
    · have htr_u₀ := hu₀_tr w' hw' hw'c
      have hw'q : (τ (w' * q₁ a)).re = (N₁ : ℝ)⁻¹ * (τ w').re :=
        equiv_partition_central_trace hτ_tr hc₁ hq₁eq hq₁sum hw' (hw'c.trans hc_le_c₁) a
      have hu₀_nn : 0 ≤ (τ (w' * u₀)).re :=
        (positiveLinearMap_map_proj_nonneg_im_zero τ
          (isStarProjection_mul_central' hw' (hu_p ⟨0, hLa_pos⟩))).1
      have hosc_lo := (abs_le.mp (hv_osc j w' hw' hw'c)).1
      calc (n_j j : ℝ) * (τ (w' * u₀)).re
          ≤ ((v_a j - δ_osc) * (La : ℝ)) * ((N₁ : ℝ)⁻¹ * (τ w').re / (La : ℝ)) := by
            rw [htr_u₀, hw'q]
            exact mul_le_mul_of_nonneg_right h (by rw [htr_u₀, hw'q] at hu₀_nn; exact hu₀_nn)
        _ = (v_a j / (N₁ : ℝ)) * (τ w').re - (δ_osc / (N₁ : ℝ)) * (τ w').re := by
            have hLa_ne : (La : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLa_pos).ne'
            field_simp [hLa_ne, hN₁_posR.ne']
        _ ≤ (τ (w' * ra j)).re := by linarith
    · rw [h0, Nat.cast_zero, zero_mul]
      exact (positiveLinearMap_map_proj_nonneg_im_zero τ
        (isStarProjection_mul_central' hw' (hrap j))).1
  have hcarve_each : ∀ j : Fin ma,
      ∃ f : Fin (n_j j) → M, (∀ i, IsStarProjection (f i)) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → f i₁ * f i₂ = 0) ∧
        (∀ i, StarProjection.ProjLe (f i) (c * ra j)) ∧
        (∀ i, StarProjection.MurrayVonNeumannEquiv (f i) u₀) := fun j ↦
    carve_equiv_subproj_from_proj hτ_tr hfaith hc
      (isStarProjection_mul_central' hc (hrap j)) (hu_p ⟨0, hLa_pos⟩)
      (projLe_central_mul (hrap j) hc) hu₀_le (n_j j) (hn_carve j)
  choose f_j hfp_j hfo_j hfle_j hfeq_j using hcarve_each
  let rem_j : Fin ma → M := fun j ↦ c * ra j - ∑ i : Fin (n_j j), f_j j i
  have hsum_val_le : ∑ j : Fin ma, v_a j ≤ 1 + (ma : ℝ) * δ_osc := by
    have hsum_r : ∑ j : Fin ma, (τ (c * ra j)).re = (N₁ : ℝ)⁻¹ * (τ c).re := by
      rw [← Complex.re_sum, ← map_sum, ← Finset.mul_sum, hrasum]; exact hca_tr
    have hdiff_sum : |∑ j : Fin ma, (τ (c * ra j)).re -
        (∑ j : Fin ma, v_a j) / (N₁ : ℝ) * (τ c).re| ≤
        (ma : ℝ) * (δ_osc / (N₁ : ℝ)) * (τ c).re := by
      have hrew : ∑ j : Fin ma, (τ (c * ra j)).re -
          (∑ j : Fin ma, v_a j) / (N₁ : ℝ) * (τ c).re =
          ∑ j : Fin ma, ((τ (c * ra j)).re - (v_a j / (N₁ : ℝ)) * (τ c).re) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      rw [hrew]
      calc |∑ j : Fin ma, ((τ (c * ra j)).re - (v_a j / (N₁ : ℝ)) * (τ c).re)|
          ≤ ∑ j : Fin ma, |(τ (c * ra j)).re - (v_a j / (N₁ : ℝ)) * (τ c).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin ma, (δ_osc / (N₁ : ℝ)) * (τ c).re := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact hv_osc j c hc (StarProjection.projLe_refl hc.isStarProjection)
        _ = (ma : ℝ) * (δ_osc / (N₁ : ℝ)) * (τ c).re := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_r] at hdiff_sum
    have hup := (abs_le.mp hdiff_sum).1
    have hinv_eq : (N₁ : ℝ)⁻¹ * (τ c).re = (τ c).re / (N₁ : ℝ) := by ring
    have hdiv_eq : (∑ j : Fin ma, v_a j) / (N₁ : ℝ) * (τ c).re =
        (∑ j : Fin ma, v_a j) * ((τ c).re / (N₁ : ℝ)) := by ring
    have hδ_eq : (ma : ℝ) * (δ_osc / (N₁ : ℝ)) * (τ c).re =
        ((ma : ℝ) * δ_osc) * ((τ c).re / (N₁ : ℝ)) := by ring
    rw [hinv_eq, hdiv_eq, hδ_eq] at hup
    have hpos_fac : 0 < (τ c).re / (N₁ : ℝ) := div_pos hc_pos hN₁_posR
    nlinarith
  have hsum_n_le : ∑ j : Fin ma, n_j j ≤ La := by
    have hreal_lt : ((∑ j : Fin ma, n_j j : ℕ) : ℝ) < (La : ℝ) + 1 := by
      push_cast
      have hma_le : (ma : ℝ) ≤ (m_sum : ℝ) := by exact_mod_cast hma_le_msum
      have hLa_le_L' : (La : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLa_le_L
      have hδ_mul : (ma : ℝ) * δ_osc * (La : ℝ) < 1 := by
        rw [hδ_osc_def]
        have hden_pos : (0 : ℝ) < 2 * (L : ℝ) * ((m_sum : ℝ) + 1) := by positivity
        rw [inv_eq_one_div, mul_one_div, div_mul_eq_mul_div, div_lt_one hden_pos]
        nlinarith [hma_le, hLa_le_L', hδ_osc_pos]
      calc ∑ j : Fin ma, (n_j j : ℝ)
          ≤ ∑ j : Fin ma, v_a j * (La : ℝ) := Finset.sum_le_sum fun j _ ↦ hn_le_val j
        _ = (∑ j : Fin ma, v_a j) * (La : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + (ma : ℝ) * δ_osc) * (La : ℝ) :=
            mul_le_mul_of_nonneg_right hsum_val_le (Nat.cast_nonneg _)
        _ = (La : ℝ) + (ma : ℝ) * δ_osc * (La : ℝ) := by ring
        _ < (La : ℝ) + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hreal_lt)
  have hrem_j_tr : ∀ j : Fin ma,
      (τ (rem_j j)).re ≤ (2 / (La : ℝ)) * (τ (c * q₁ a)).re := fun j ↦ by
    have hcr_tr : (τ (c * ra j)).re ≤ ((v_a j + δ_osc) / (N₁ : ℝ)) * (τ c).re := by
      have h := (abs_le.mp (hv_osc j c hc (StarProjection.projLe_refl hc.isStarProjection))).2
      linarith [show (v_a j / (N₁ : ℝ)) * (τ c).re + (δ_osc / (N₁ : ℝ)) * (τ c).re =
        ((v_a j + δ_osc) / (N₁ : ℝ)) * (τ c).re by ring]
    have hsub_tr : (τ (rem_j j)).re + (n_j j : ℝ) * (τ (c * u₀)).re = (τ (c * ra j)).re := by
      have h1 : (τ (∑ i : Fin (n_j j), f_j j i)).re = (n_j j : ℝ) * (τ (c * u₀)).re := by
        rw [map_sum, Complex.re_sum]
        have hterm_i : ∀ i : Fin (n_j j), (τ (f_j j i)).re = (τ (c * u₀)).re := fun i ↦ by
          have hcf : c * f_j j i = f_j j i :=
            (projLe_trans (hfle_j j i) (projLe_central_mul (hrap j) hc)).mul_eq_right
              (hfp_j j i) hc.isStarProjection
          rw [← hcf]; exact trace_central_mul_equiv hτ_tr hc (hfeq_j j i)
        simp_rw [hterm_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_eq : (∑ i : Fin (n_j j), f_j j i) + rem_j j = c * ra j := by
        dsimp only [rem_j]; abel
      rw [← h1, ← Complex.add_re, ← map_add, add_comm, hsum_eq]
    have hu₀_c : (τ (c * u₀)).re = (τ (c * q₁ a)).re / (La : ℝ) :=
      hu₀_tr c hc (StarProjection.projLe_refl hc.isStarProjection)
    have hLa_ne : (La : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLa_pos).ne'
    have hlow_n : (v_a j + δ_osc - 2 / (La : ℝ)) * (La : ℝ) ≤ (n_j j : ℝ) := by
      have h2δ_le : 2 * δ_osc * (La : ℝ) ≤ 1 := by
        rw [hδ_osc_def]
        have hLa_le_L' : (La : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLa_le_L
        have hden_ne : 2 * (L : ℝ) * ((m_sum : ℝ) + 1) ≠ 0 := by positivity
        calc 2 * (2 * (L : ℝ) * ((m_sum : ℝ) + 1))⁻¹ * (La : ℝ)
            = (La : ℝ) / ((L : ℝ) * ((m_sum : ℝ) + 1)) := by
              rw [inv_eq_one_div]; field_simp [hden_ne]
          _ ≤ (L : ℝ) / ((L : ℝ) * 1) := by
              gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          _ = 1 := by simp [(Nat.cast_pos.mpr hL_pos).ne']
      have h_alg : (v_a j + δ_osc - 2 / (La : ℝ)) * (La : ℝ) =
          (v_a j - δ_osc) * (La : ℝ) + 2 * δ_osc * (La : ℝ) - 2 := by
        field_simp [hLa_ne]; ring
      rw [h_alg]
      dsimp only [n_j]
      split_ifs with h
      · rw [Nat.cast_zero]; have hLa_nn : (0 : ℝ) ≤ (La : ℝ) := Nat.cast_nonneg _; nlinarith
      · have hfl := Nat.lt_floor_add_one ((v_a j - δ_osc) * (La : ℝ)); linarith
    have hmul_sub : (τ (c * ra j)).re - (n_j j : ℝ) * ((τ (c * q₁ a)).re / (La : ℝ)) ≤
        (2 / (La : ℝ)) * (τ (c * q₁ a)).re := by
      have h1 : ((v_a j + δ_osc) / (N₁ : ℝ)) * (τ c).re =
          (v_a j + δ_osc) * (τ (c * q₁ a)).re := by rw [hca_tr]; ring
      have h2 : (v_a j + δ_osc - 2 / (La : ℝ)) * (τ (c * q₁ a)).re ≤
          (n_j j : ℝ) * ((τ (c * q₁ a)).re / (La : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hlow_n
          (div_nonneg hca_pos.le (Nat.cast_pos.mpr hLa_pos).le)
        calc (v_a j + δ_osc - 2 / (La : ℝ)) * (τ (c * q₁ a)).re
            = (v_a j + δ_osc - 2 / (La : ℝ)) * (La : ℝ) *
                ((τ (c * q₁ a)).re / (La : ℝ)) := by field_simp [hLa_ne]
          _ ≤ (n_j j : ℝ) * ((τ (c * q₁ a)).re / (La : ℝ)) := hmul
      linarith
    rw [hu₀_c] at hsub_tr
    linarith
  have hrem_p : ∀ j, IsStarProjection (rem_j j) := fun j ↦ by
    have hSp := isStarProjection_finset_sum Finset.univ (f_j j) (fun i _ ↦ hfp_j j i)
      (fun i₁ _ i₂ _ hne ↦ hfo_j j i₁ i₂ hne)
    have hSle : StarProjection.ProjLe (∑ i : Fin (n_j j), f_j j i) (c * ra j) := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (hfle_j j i).mul_eq
    exact projLe_isStarProjection_sub (isStarProjection_mul_central' hc (hrap j)) hSp hSle
  have hrem_le : ∀ j, StarProjection.ProjLe (rem_j j) (c * ra j) := fun j ↦ by
    rw [StarProjection.projLe_iff]; dsimp only [rem_j]
    rw [sub_mul, (isStarProjection_mul_central' hc (hrap j)).isIdempotentElem.eq, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hfle_j j i).mul_eq
  have hrem_o : ∀ j₁ j₂, j₁ ≠ j₂ → rem_j j₁ * rem_j j₂ = 0 := fun j₁ j₂ hj ↦ by
    have hcr_o : (c * ra j₁) * (c * ra j₂) = 0 := by
      calc (c * ra j₁) * (c * ra j₂)
          = c * (ra j₁ * c) * ra j₂ := by simp only [mul_assoc]
        _ = c * (c * ra j₁) * ra j₂ := by rw [hc.mul_comm (ra j₁)]
        _ = (c * c) * (ra j₁ * ra j₂) := by simp only [mul_assoc]
        _ = 0 := by rw [hrao j₁ j₂ hj, mul_zero]
    calc rem_j j₁ * rem_j j₂
        = (rem_j j₁ * (c * ra j₁)) * ((c * ra j₂) * rem_j j₂) := by
          rw [(hrem_le j₁).mul_eq, (hrem_le j₂).mul_eq_right (hrem_p j₂)
            (isStarProjection_mul_central' hc (hrap j₂))]
      _ = rem_j j₁ * ((c * ra j₁) * (c * ra j₂)) * rem_j j₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hcr_o, mul_zero, zero_mul]
  obtain ⟨pF, eqP, hpFp, hpFo, hpFeq, hpFsum, hcoeff_sum⟩ :=
    carved_block_remainder_pieces hno_ab hτ_tr hfaith hτ_ul hc₁ hc hc_le_c₁ hq₁p hq₁eq hq₁sum
      a hLa_pos hrap hrao hrasum u₀ (hu_p ⟨0, hLa_pos⟩) hu₀_le hu₀_tr n_j hsum_n_le
      f_j hfp_j hfo_j hfle_j hfeq_j
  exact carved_fourier_paving_bound hτ_tr hc (hq₁p a) hca_pos x_last hx_last
    pF hpFp hpFo hpFeq hpFsum _ μa hμa_bounds rem_j hrem_p hrem_o hrem_j_tr
    za (hcoeff_sum μa)

private lemma recombine_old_block_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    {La : ℕ} [NeZero La] {Ma : ℕ} (qb : ZMod La → Fin Ma → M) (qa : ZMod La → M)
    {c q₁ x : M} (hc : StarProjection.IsCentralStarProjection c)
    (hqbp : ∀ j m, IsStarProjection (qb j m))
    (hqbo : ∀ y₁ y₂ : ZMod La × Fin Ma, y₁ ≠ y₂ → qb y₁.1 y₁.2 * qb y₂.1 y₂.2 = 0)
    (hqb_pos : ∀ j m, 0 < (τ (qb j m)).re)
    (hsum : ∀ j, ∑ m : Fin Ma, qb j m = qa j)
    (hqasum : ∑ j : ZMod La, qa j = c * q₁) :
    ∑ j : ZMod La, ∑ m : Fin Ma,
      ‖τ.toGNS (qb j m * x * qb j m - (τ (qb j m * x * qb j m) / τ (qb j m)) • qb j m)‖ ^ 2 ≤
    ‖τ.toGNS (c * (q₁ * x * q₁ - (τ (q₁ * x * q₁) / τ q₁) • q₁))‖ ^ 2 := by
  have h := sum_norm_toGNS_sub_scalar_le hτ_tr Finset.univ
    (fun y : ZMod La × Fin Ma ↦ qb y.1 y.2)
    (fun y _ ↦ hqbp y.1 y.2)
    (fun y₁ _ y₂ _ hy ↦ hqbo y₁ y₂ hy)
    (fun y _ ↦ hqb_pos y.1 y.2)
    x (τ (q₁ * x * q₁) / τ q₁)
  have hsum_prod : ∑ y : ZMod La × Fin Ma, qb y.1 y.2 = c * q₁ := by
    rw [Fintype.sum_prod_type]
    simp_rw [hsum]
    exact hqasum
  have hmul_c : (c * q₁) * x * (c * q₁) - (τ (q₁ * x * q₁) / τ q₁) • (c * q₁) =
      c * (q₁ * x * q₁ - (τ (q₁ * x * q₁) / τ q₁) • q₁) := by
    rw [mul_sub, mul_smul_comm]
    congr 1
    calc (c * q₁) * x * (c * q₁)
        = c * (q₁ * x * c) * q₁ := by simp only [mul_assoc]
      _ = c * (c * (q₁ * x)) * q₁ := by rw [hc.mul_comm (q₁ * x)]
      _ = (c * c) * (q₁ * x * q₁) := by simp only [mul_assoc]
      _ = c * (q₁ * x * q₁) := by rw [hc.isStarProjection.isIdempotentElem.eq]
  rw [hsum_prod, hmul_c, Fintype.sum_prod_type] at h
  exact h

private lemma recombine_eq_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {N₁ : ℕ} [NeZero N₁] {c₁ c : M}
    (hc₁ : StarProjection.IsCentralStarProjection c₁)
    (hc : StarProjection.IsCentralStarProjection c) (hc_le_c₁ : StarProjection.ProjLe c c₁)
    {q₁ : ZMod N₁ → M}
    (hq₁eq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q₁ a) (q₁ b))
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (La Ma : ZMod N₁ → ℕ) [∀ a, NeZero (La a)]
    (hLa_pos : ∀ a, 0 < La a) (hMa_pos : ∀ a, 0 < Ma a)
    {L N : ℕ} (hN_eq : N = N₁ * L) (hMa_mul : ∀ a, La a * Ma a = L)
    (qa : ∀ a : ZMod N₁, ZMod (La a) → M)
    (qb : ∀ a : ZMod N₁, ZMod (La a) → Fin (Ma a) → M)
    (hqaeq : ∀ a j₁ j₂, StarProjection.MurrayVonNeumannEquiv (qa a j₁) (qa a j₂))
    (hqasum : ∀ a, ∑ j : ZMod (La a), qa a j = c * q₁ a)
    (hqbeq : ∀ a j m₁ m₂, StarProjection.MurrayVonNeumannEquiv (qb a j m₁) (qb a j m₂))
    (hqbsum : ∀ a j, ∑ m : Fin (Ma a), qb a j m = qa a j)
    (q : ZMod N → M)
    (hqp : ∀ b, IsStarProjection (q b))
    (hq_le_c : ∀ b, StarProjection.ProjLe (q b) c)
    (eqv : ZMod N ≃ Σ a : ZMod N₁, Σ _j : ZMod (La a), Fin (Ma a))
    (hq_def : ∀ b, q b = qb (eqv b).1 (eqv b).2.1 (eqv b).2.2) :
    ∀ b₁ b₂, StarProjection.MurrayVonNeumannEquiv (q b₁) (q b₂) := fun b₁ b₂ ↦ by
  have heq := murrayVonNeumannEquiv_of_central_trace_eq hτ_tr hfaith hc (hqp b₁) (hqp b₂)
      fun w' hw' hw'c ↦ by
    have htr_b : ∀ a j m, (τ (w' * qb a j m)).re = (N : ℝ)⁻¹ * (τ w').re := fun a j m ↦ by
      have hMa_ne : (Ma a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hMa_pos a)).ne'
      have hLa_ne : (La a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hLa_pos a)).ne'
      have hweq_m : ∀ m', (τ (w' * qb a j m')).re = (τ (w' * qb a j m)).re := fun m' ↦
        trace_central_mul_equiv hτ_tr hw' (hqbeq a j m' m)
      have hsum_m : (Ma a : ℝ) * (τ (w' * qb a j m)).re = (τ (w' * qa a j)).re := by
        rw [← hqbsum a j, Finset.mul_sum, map_sum, Complex.re_sum,
          Finset.sum_congr rfl fun m' _ ↦ hweq_m m', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hweq_j : ∀ j', (τ (w' * qa a j')).re = (τ (w' * qa a j)).re := fun j' ↦
        trace_central_mul_equiv hτ_tr hw' (hqaeq a j' j)
      have hsum_j : (La a : ℝ) * (τ (w' * qa a j)).re = (τ (w' * q₁ a)).re := by
        have hwc : w' * (c * q₁ a) = w' * q₁ a := by rw [← mul_assoc, hw'c.mul_eq]
        rw [← hwc, ← hqasum a, Finset.mul_sum, map_sum, Complex.re_sum,
          Finset.sum_congr rfl fun j' _ ↦ hweq_j j', Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul]
      have hw_q1 : (τ (w' * q₁ a)).re = (N₁ : ℝ)⁻¹ * (τ w').re :=
        equiv_partition_central_trace hτ_tr hc₁ hq₁eq hq₁sum hw' (hw'c.trans hc_le_c₁) a
      have hN_mul : (N : ℝ) = (N₁ : ℝ) * (La a : ℝ) * (Ma a : ℝ) := by
        have hnat : N = N₁ * La a * Ma a := by rw [hN_eq, mul_assoc, hMa_mul a]
        exact_mod_cast hnat
      rw [hN_mul]
      have h1 : (τ (w' * qb a j m)).re = (Ma a : ℝ)⁻¹ * (τ (w' * qa a j)).re := by
        rw [← hsum_m, ← mul_assoc, inv_mul_cancel₀ hMa_ne, one_mul]
      have h2 : (τ (w' * qa a j)).re = (La a : ℝ)⁻¹ * (τ (w' * q₁ a)).re := by
        rw [← hsum_j, ← mul_assoc, inv_mul_cancel₀ hLa_ne, one_mul]
      rw [h1, h2, hw_q1]; ring
    rw [hq_def b₁, hq_def b₂]
    exact (htr_b (eqv b₁).1 (eqv b₁).2.1 (eqv b₁).2.2).trans
      (htr_b (eqv b₂).1 (eqv b₂).2.1 (eqv b₂).2.2).symm
  rwa [(hq_le_c b₁).mul_eq_right (hqp b₁) hc.isStarProjection,
    (hq_le_c b₂).mul_eq_right (hqp b₂) hc.isStarProjection] at heq

private lemma recombine_last_arith {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε c_tr : ℝ} (hε : 0 < ε) (hc_pos : 0 < c_tr)
    (A B E W : ι → ℝ)
    (hA : ∀ a, A a ≤ 4 * (2 * B a + 2 * E a * W a))
    (hB : ∑ a, B a < (ε / 16) * c_tr)
    (hE : ∀ a, E a < ε / 64)
    (hW_pos : ∀ a, 0 < W a)
    (hW_sum : ∑ a, W a = c_tr) :
    ∑ a, A a < ε * c_tr := by
  have hEW : ∑ a, E a * W a < (ε / 64) * c_tr := by
    calc ∑ a, E a * W a < ∑ a, (ε / 64) * W a :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦
            mul_lt_mul_of_pos_right (hE a) (hW_pos a)
      _ = (ε / 64) * ∑ a, W a := (Finset.mul_sum _ _ _).symm
      _ = (ε / 64) * c_tr := by rw [hW_sum]
  calc ∑ a, A a ≤ ∑ a, (8 * B a + 8 * (E a * W a)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have := hA a; linarith
    _ = 8 * (∑ a, B a) + 8 * (∑ a, E a * W a) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ < 8 * ((ε / 16) * c_tr) + 8 * ((ε / 64) * c_tr) := by linarith
    _ = (5 * ε / 8) * c_tr := by ring
    _ < ε * c_tr := by linarith [mul_pos hε hc_pos]

private lemma recombine_carved_paving_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {z₀ : M} {k : ℕ} (S : Fin (k + 1) → M) {ε : ℝ} (hε : 0 < ε)
    {N₀ N₁ : ℕ} [NeZero N₁] {c₁ c : M}
    (hc₁ : StarProjection.IsCentralStarProjection c₁)
    (hc : StarProjection.IsCentralStarProjection c) (hc0 : c ≠ 0) (hc_pos : 0 < (τ c).re)
    (hc_le_c₁ : StarProjection.ProjLe c c₁) (hc_le : StarProjection.ProjLe c z₀)
    {q₁ : ZMod N₁ → M} (hN₁_odd : Odd N₁) (hN₁_ge : N₀ ≤ N₁)
    (hq₁p : ∀ a, IsStarProjection (q₁ a)) (hq₁o : ∀ a b, a ≠ b → q₁ a * q₁ b = 0)
    (hq₁eq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q₁ a) (q₁ b))
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (La : ZMod N₁ → ℕ) (hLa_pos : ∀ a, 0 < La a)
    [∀ a, NeZero (La a)] (L : ℕ) (hL_eq : L = ∏ a : ZMod N₁, La a)
    (hL_odd : Odd L) (hL_pos : 0 < L)
    (err_bound : ZMod N₁ → ℝ)
    (herr_lt : ∀ a, err_bound a < ε / 64)
    (yz_diff : ZMod N₁ → M)
    (hNew_c : ∑ a : ZMod N₁, ‖τ.toGNS (c * yz_diff a)‖ ^ 2 < (ε / 16) * (τ c).re)
    (hOld_c : ∑ l : Fin k, ∑ a : ZMod N₁,
      ‖τ.toGNS (c * (q₁ a * S l.castSucc * q₁ a -
        (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2 < ε * (τ c).re)
    (qa : ∀ a : ZMod N₁, ZMod (La a) → M)
    (hqap : ∀ a j, IsStarProjection (qa a j))
    (hqao : ∀ a j₁ j₂, j₁ ≠ j₂ → qa a j₁ * qa a j₂ = 0)
    (hqaeq : ∀ a j₁ j₂, StarProjection.MurrayVonNeumannEquiv (qa a j₁) (qa a j₂))
    (hqasum : ∀ a, ∑ j : ZMod (La a), qa a j = c * q₁ a)
    (hqabound : ∀ a, ∑ j : ZMod (La a),
      ‖τ.toGNS (qa a j * S (Fin.last k) * qa a j -
        (τ (qa a j * S (Fin.last k) * qa a j) / τ (qa a j)) • qa a j)‖ ^ 2 ≤
      4 * (2 * ‖τ.toGNS (c * yz_diff a)‖ ^ 2 +
        2 * err_bound a * (τ (c * q₁ a)).re)) :
    ∃ (c' : M) (N : ℕ) (_ : NeZero N) (q : ZMod N → M),
      StarProjection.IsCentralStarProjection c' ∧ c' ≠ 0 ∧ StarProjection.ProjLe c' z₀ ∧
      Odd N ∧ N₀ ≤ N ∧
      (∀ a, IsStarProjection (q a)) ∧
      (∀ a b, a ≠ b → q a * q b = 0) ∧
      (∀ a b, StarProjection.MurrayVonNeumannEquiv (q a) (q b)) ∧
      (∑ a : ZMod N, q a = c') ∧
      ∀ l : Fin (k + 1),
        ∑ a : ZMod N,
          ‖τ.toGNS (q a * S l * q a - (τ (q a * S l * q a) / τ (q a)) • q a)‖ ^ 2 <
          ε * (τ c').re := by
  have hN₁_posR : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hLa_dvd : ∀ a : ZMod N₁, La a ∣ L := fun a ↦
    hL_eq ▸ Finset.dvd_prod_of_mem La (Finset.mem_univ a)
  let Ma : ZMod N₁ → ℕ := fun a ↦ L / La a
  have hMa_mul : ∀ a : ZMod N₁, La a * Ma a = L := fun a ↦ Nat.mul_div_cancel' (hLa_dvd a)
  have hMa_pos : ∀ a : ZMod N₁, 0 < Ma a := fun a ↦ by
    have h := hMa_mul a
    by_contra h0
    have h0' : Ma a = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at h
    omega
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = N₁ * L := ⟨N₁ * L, rfl⟩
  have hN_odd : Odd N := hN_eq ▸ hN₁_odd.mul hL_odd
  have hN_pos : 0 < N := hN_eq ▸ Nat.mul_pos (NeZero.pos N₁) hL_pos
  have hN_ge : N₀ ≤ N := hN_eq ▸ hN₁_ge.trans (Nat.le_mul_of_pos_right N₁ hL_pos)
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  have hqa_sub : ∀ (a : ZMod N₁) (j : ZMod (La a)),
      ∃ qb : Fin (Ma a) → M,
        (∀ m, IsStarProjection (qb m)) ∧
        (∀ m₁ m₂, m₁ ≠ m₂ → qb m₁ * qb m₂ = 0) ∧
        (∀ m₁ m₂, StarProjection.MurrayVonNeumannEquiv (qb m₁) (qb m₂)) ∧
        ∑ m : Fin (Ma a), qb m = qa a j := fun a j ↦
    exists_equal_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul (hMa_pos a) (hqap a j)
  choose qb hqbp hqbo hqbeq hqbsum using hqa_sub
  let ι := Σ a : ZMod N₁, Σ _j : ZMod (La a), Fin (Ma a)
  have hcard : Fintype.card ι = N := by
    rw [hN_eq]
    simp only [ι, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul, hMa_mul]
  let eqv : ZMod N ≃ ι :=
    ((ZMod.finEquiv N).toEquiv.symm).trans (Fintype.equivFinOfCardEq hcard).symm
  let q : ZMod N → M := fun b ↦ qb (eqv b).1 (eqv b).2.1 (eqv b).2.2
  have hqp : ∀ b, IsStarProjection (q b) := fun b ↦ hqbp _ _ _
  have hqb_le_qa : ∀ a j m, StarProjection.ProjLe (qb a j m) (qa a j) := fun a j m ↦ by
    rw [← hqbsum a j]
    exact projLe_finset_sum (fun u _ ↦ hqbp a j u) (fun u _ v _ huv ↦ hqbo a j u v huv)
      (Finset.mem_univ m)
  have hqa_le_cq1 : ∀ a j, StarProjection.ProjLe (qa a j) (c * q₁ a) := fun a j ↦ by
    rw [← hqasum a]
    exact projLe_finset_sum (fun u _ ↦ hqap a u) (fun u _ v _ huv ↦ hqao a u v huv)
      (Finset.mem_univ j)
  have hq_orth_i : ∀ x y : ι, x ≠ y → qb x.1 x.2.1 x.2.2 * qb y.1 y.2.1 y.2.2 = 0 := by
    intro ⟨a₁, j₁, m₁⟩ ⟨a₂, j₂, m₂⟩ hne
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hj : j₁ = j₂
      · subst hj; exact hqbo a₁ j₁ m₁ m₂ (fun h ↦ hne (by rw [h]))
      · calc qb a₁ j₁ m₁ * qb a₁ j₂ m₂
            = (qb a₁ j₁ m₁ * qa a₁ j₁) * (qa a₁ j₂ * qb a₁ j₂ m₂) := by
              rw [(hqb_le_qa a₁ j₁ m₁).mul_eq,
                (hqb_le_qa a₁ j₂ m₂).mul_eq_right (hqbp a₁ j₂ m₂) (hqap a₁ j₂)]
          _ = qb a₁ j₁ m₁ * (qa a₁ j₁ * qa a₁ j₂) * qb a₁ j₂ m₂ := by simp only [mul_assoc]
          _ = 0 := by rw [hqao a₁ j₁ j₂ hj, mul_zero, zero_mul]
    · have hcqa_o : (c * q₁ a₁) * (c * q₁ a₂) = 0 := by
        calc (c * q₁ a₁) * (c * q₁ a₂) = c * (q₁ a₁ * c) * q₁ a₂ := by simp only [mul_assoc]
          _ = c * (c * q₁ a₁) * q₁ a₂ := by rw [hc.mul_comm (q₁ a₁)]
          _ = (c * c) * (q₁ a₁ * q₁ a₂) := by simp only [mul_assoc]
          _ = 0 := by rw [hq₁o a₁ a₂ ha, mul_zero]
      have hle₁ := projLe_trans (hqb_le_qa a₁ j₁ m₁) (hqa_le_cq1 a₁ j₁)
      have hle₂ := projLe_trans (hqb_le_qa a₂ j₂ m₂) (hqa_le_cq1 a₂ j₂)
      calc qb a₁ j₁ m₁ * qb a₂ j₂ m₂
          = (qb a₁ j₁ m₁ * (c * q₁ a₁)) * ((c * q₁ a₂) * qb a₂ j₂ m₂) := by
            rw [hle₁.mul_eq, hle₂.mul_eq_right (hqbp a₂ j₂ m₂)
              (isStarProjection_mul_central' hc (hq₁p a₂))]
        _ = qb a₁ j₁ m₁ * ((c * q₁ a₁) * (c * q₁ a₂)) * qb a₂ j₂ m₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hcqa_o, mul_zero, zero_mul]
  have hqo : ∀ b₁ b₂, b₁ ≠ b₂ → q b₁ * q b₂ = 0 := fun b₁ b₂ hb ↦
    hq_orth_i (eqv b₁) (eqv b₂) (fun h ↦ hb (eqv.injective h))
  have hqsum : ∑ b : ZMod N, q b = c := by
    calc ∑ b : ZMod N, q b = ∑ x : ι, qb x.1 x.2.1 x.2.2 :=
          Equiv.sum_comp eqv (fun x ↦ qb x.1 x.2.1 x.2.2)
      _ = ∑ a : ZMod N₁, ∑ j : ZMod (La a), ∑ m : Fin (Ma a), qb a j m := by
          simp only [ι, Fintype.sum_sigma]
      _ = ∑ a : ZMod N₁, c * q₁ a := by simp_rw [hqbsum, hqasum]
      _ = c * c₁ := by rw [← Finset.mul_sum, hq₁sum]
      _ = c := hc_le_c₁.mul_eq
  have hqeq : ∀ b₁ b₂, StarProjection.MurrayVonNeumannEquiv (q b₁) (q b₂) :=
    recombine_eq_trace hτ_tr hfaith hc₁ hc hc_le_c₁ hq₁eq hq₁sum La Ma hLa_pos hMa_pos
      hN_eq hMa_mul qa qb hqaeq hqasum hqbeq hqbsum q hqp
      (fun b ↦ projLe_trans (projLe_trans (hqb_le_qa _ _ _) (hqa_le_cq1 _ _))
        (projLe_central_mul (hq₁p _) hc))
      eqv (fun _ ↦ rfl)
  have hqb_pos : ∀ a j m, 0 < (τ (qb a j m)).re := fun a j m ↦
    re_pos_of_isStarProjection_ne_zero hfaith (hqbp a j m) fun h0 ↦ by
      have htr := equiv_partition_central_trace hτ_tr hc hqeq hqsum hc
        (StarProjection.projLe_refl hc.isStarProjection) (eqv.symm ⟨a, j, m⟩)
      have hq_eq : q (eqv.symm ⟨a, j, m⟩) = qb a j m := by
        dsimp only [q]; rw [eqv.apply_symm_apply]
      rw [hq_eq, h0, mul_zero, map_zero, Complex.zero_re] at htr
      have hN_inv_pos : (0 : ℝ) < (N : ℝ)⁻¹ * (τ c).re :=
        mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN_pos)) hc_pos
      linarith
  refine ⟨c, N, inferInstance, q, hc, hc0, hc_le, hN_odd, hN_ge, hqp, hqo, hqeq, hqsum, fun l ↦ ?_⟩
  let f : ι → ℝ := fun x ↦
    ‖τ.toGNS (qb x.1 x.2.1 x.2.2 * S l * qb x.1 x.2.1 x.2.2 -
      (τ (qb x.1 x.2.1 x.2.2 * S l * qb x.1 x.2.1 x.2.2) /
        τ (qb x.1 x.2.1 x.2.2)) • qb x.1 x.2.1 x.2.2)‖ ^ 2
  have hsum_eq : ∑ b : ZMod N,
        ‖τ.toGNS (q b * S l * q b - (τ (q b * S l * q b) / τ (q b)) • q b)‖ ^ 2 =
      ∑ a : ZMod N₁, ∑ j : ZMod (La a), ∑ m : Fin (Ma a), f ⟨a, j, m⟩ := by
    change ∑ b : ZMod N, f (eqv b) = _
    rw [Equiv.sum_comp eqv f]
    simp only [ι, Fintype.sum_sigma]
  rw [hsum_eq]; dsimp only [f]
  refine Fin.lastCases ?_ (fun l' ↦ ?_) l
  · have h1 : ∀ (a : ZMod N₁) (j : ZMod (La a)),
        ∑ m : Fin (Ma a),
          ‖τ.toGNS (qb a j m * S (Fin.last k) * qb a j m -
            (τ (qb a j m * S (Fin.last k) * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2 ≤
        ‖τ.toGNS (qa a j * S (Fin.last k) * qa a j -
          (τ (qa a j * S (Fin.last k) * qa a j) / τ (qa a j)) • qa a j)‖ ^ 2 := fun a j ↦ by
      have h := sum_norm_toGNS_sub_scalar_le hτ_tr Finset.univ (qb a j) (fun m _ ↦ hqbp a j m)
        (fun m₁ _ m₂ _ hm ↦ hqbo a j m₁ m₂ hm) (fun m _ ↦ hqb_pos a j m) (S (Fin.last k))
        (τ (qa a j * S (Fin.last k) * qa a j) / τ (qa a j))
      rwa [hqbsum a j] at h
    have hA_le : ∀ a : ZMod N₁,
        ∑ j : ZMod (La a), ∑ m : Fin (Ma a),
          ‖τ.toGNS (qb a j m * S (Fin.last k) * qb a j m -
            (τ (qb a j m * S (Fin.last k) * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2 ≤
        4 * (2 * ‖τ.toGNS (c * yz_diff a)‖ ^ 2 +
          2 * err_bound a * (τ (c * q₁ a)).re) := fun a ↦
      (Finset.sum_le_sum fun j _ ↦ h1 a j).trans (hqabound a)
    have hca_pos : ∀ a : ZMod N₁, 0 < (τ (c * q₁ a)).re := fun a ↦
      re_pos_of_isStarProjection_ne_zero hfaith
        (isStarProjection_mul_central' hc (hq₁p a)) fun h0 ↦ by
        have htr := equiv_partition_central_trace hτ_tr hc₁ hq₁eq hq₁sum hc hc_le_c₁ a
        rw [h0, map_zero, Complex.zero_re] at htr
        linarith [mul_pos (inv_pos.mpr hN₁_posR) hc_pos]
    have hca_sum : ∑ a : ZMod N₁, (τ (c * q₁ a)).re = (τ c).re := by
      rw [← Complex.re_sum, ← map_sum, ← Finset.mul_sum, hq₁sum, hc_le_c₁.mul_eq]
    exact recombine_last_arith hε hc_pos
      (fun a ↦ ∑ j : ZMod (La a), ∑ m : Fin (Ma a),
        ‖τ.toGNS (qb a j m * S (Fin.last k) * qb a j m -
          (τ (qb a j m * S (Fin.last k) * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2)
      (fun a ↦ ‖τ.toGNS (c * yz_diff a)‖ ^ 2) err_bound (fun a ↦ (τ (c * q₁ a)).re)
      hA_le hNew_c herr_lt hca_pos hca_sum
  · have h1 : ∀ a : ZMod N₁,
        ∑ j : ZMod (La a), ∑ m : Fin (Ma a),
          ‖τ.toGNS (qb a j m * S l'.castSucc * qb a j m -
            (τ (qb a j m * S l'.castSucc * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2 ≤
        ‖τ.toGNS (c * (q₁ a * S l'.castSucc * q₁ a -
          (τ (q₁ a * S l'.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2 := fun a ↦
      recombine_old_block_bound hτ_tr (qb a) (qa a) hc (hqbp a)
        (fun ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ hy ↦ by
          by_cases hj : j₁ = j₂
          · subst hj; exact hqbo a j₁ m₁ m₂ (fun hm ↦ hy (by subst hm; rfl))
          · have hle₁ := hqb_le_qa a j₁ m₁
            have hle₂ := hqb_le_qa a j₂ m₂
            calc qb a j₁ m₁ * qb a j₂ m₂
                = (qb a j₁ m₁ * qa a j₁) * (qa a j₂ * qb a j₂ m₂) := by
                  rw [hle₁.mul_eq, hle₂.mul_eq_right (hqbp a j₂ m₂) (hqap a j₂)]
              _ = qb a j₁ m₁ * (qa a j₁ * qa a j₂) * qb a j₂ m₂ := by simp only [mul_assoc]
              _ = 0 := by rw [hqao a j₁ j₂ hj, mul_zero, zero_mul])
        (hqb_pos a) (hqbsum a) (hqasum a)
    have h1_sum : ∑ a : ZMod N₁, ∑ j : ZMod (La a), ∑ m : Fin (Ma a),
          ‖τ.toGNS (qb a j m * S l'.castSucc * qb a j m -
            (τ (qb a j m * S l'.castSucc * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2 ≤
        ∑ a : ZMod N₁, ‖τ.toGNS (c * (q₁ a * S l'.castSucc * q₁ a -
          (τ (q₁ a * S l'.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2 :=
      Finset.sum_le_sum fun a _ ↦ h1 a
    have h2_le := Finset.single_le_sum (f := fun l₀ : Fin k ↦ ∑ a : ZMod N₁,
      ‖τ.toGNS (c * (q₁ a * S l₀.castSucc * q₁ a -
        (τ (q₁ a * S l₀.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2)
      (fun l₀ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l')
    exact lt_of_le_of_lt (h1_sum.trans h2_le) hOld_c

private lemma select_central_paving_slice {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (τ : M →ₚ[ℂ] ℂ)
    {k : ℕ} (S : Fin (k + 1) → M) {ε : ℝ} (hε : 0 < ε)
    {N₁ : ℕ} [NeZero N₁] {c₁ : M}
    (hc₁ : StarProjection.IsCentralStarProjection c₁)
    {q₁ : ZMod N₁ → M} (hq₁p : ∀ a, IsStarProjection (q₁ a))
    (hq₁_le_c₁ : ∀ a, StarProjection.ProjLe (q₁ a) c₁)
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (hq₁bound : ∀ l : Fin k,
      ∑ a : ZMod N₁,
        ‖τ.toGNS (q₁ a * S l.castSucc * q₁ a -
          (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a)‖ ^ 2 <
        (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (τ c₁).re)
    (yz_diff : ZMod N₁ → M)
    (hc₁_yz : ∀ a, c₁ * yz_diff a = yz_diff a)
    (hyz_bound : ∀ a, ‖τ.toGNS (yz_diff a)‖ ^ 2 < (ε / 64) * (τ (q₁ a)).re)
    {R : ℕ} (c_osc : Fin R → M)
    (hc_cent : ∀ s, StarProjection.IsCentralStarProjection (c_osc s))
    (hc_orth : ∀ s₁ s₂, s₁ ≠ s₂ → c_osc s₁ * c_osc s₂ = 0)
    (hrem_lt : (τ (1 - ∑ s : Fin R, c_osc s)).re < (τ c₁).re / 2) :
    ∃ s₀ : Fin R,
      StarProjection.IsCentralStarProjection (c₁ * c_osc s₀) ∧
      c₁ * c_osc s₀ ≠ 0 ∧
      0 < (τ (c₁ * c_osc s₀)).re ∧
      (∑ a : ZMod N₁, ‖τ.toGNS ((c₁ * c_osc s₀) * yz_diff a)‖ ^ 2 <
        (ε / 16) * (τ (c₁ * c_osc s₀)).re) ∧
      (∑ l : Fin k, ∑ a : ZMod N₁,
        ‖τ.toGNS ((c₁ * c_osc s₀) * (q₁ a * S l.castSucc * q₁ a -
          (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2 <
        ε * (τ (c₁ * c_osc s₀)).re) := by
  let w : Fin R → M := fun s ↦ c₁ * c_osc s
  have hw_cent : ∀ s, StarProjection.IsCentralStarProjection (w s) := fun s ↦
    isCentralStarProjection_mul' hc₁ (hc_cent s)
  have hw_orth : ∀ s₁ s₂, s₁ ≠ s₂ → w s₁ * w s₂ = 0 := fun s₁ s₂ hne ↦ by
    dsimp only [w]
    calc (c₁ * c_osc s₁) * (c₁ * c_osc s₂)
        = (c₁ * (c_osc s₁ * c₁)) * c_osc s₂ := by simp only [mul_assoc]
      _ = (c₁ * (c₁ * c_osc s₁)) * c_osc s₂ := by rw [hc₁.mul_comm (c_osc s₁)]
      _ = (c₁ * c₁) * (c_osc s₁ * c_osc s₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hc_orth s₁ s₂ hne, mul_zero]
  have hw_le_c₁ : ∀ s, StarProjection.ProjLe (w s) c₁ := fun s ↦
    projLe_central_mul (hc_cent s).isStarProjection hc₁
  have hsum_w_gt : (τ c₁).re / 2 < ∑ s : Fin R, (τ (w s)).re := by
    have hsub_eq : c₁ - ∑ s : Fin R, w s = c₁ * (1 - ∑ s : Fin R, c_osc s) := by
      dsimp only [w]; rw [mul_sub, mul_one, Finset.mul_sum]
    have hrem_p : IsStarProjection (1 - ∑ s : Fin R, c_osc s) :=
      (isCentralStarProjection_one_sub'
        (isCentralStarProjection_finset_sum' Finset.univ c_osc (fun s _ ↦ hc_cent s)
          (fun s₁ _ s₂ _ hne ↦ hc_orth s₁ s₂ hne))).isStarProjection
    have hle_rem : (τ (c₁ * (1 - ∑ s : Fin R, c_osc s))).re ≤
        (τ (1 - ∑ s : Fin R, c_osc s)).re :=
      positiveLinearMap_re_le_of_projLe τ (isStarProjection_mul_central' hc₁ hrem_p) hrem_p (by
        rw [StarProjection.projLe_iff, mul_assoc, hrem_p.isIdempotentElem.eq])
    have hdiff_lt : (τ c₁).re - ∑ s : Fin R, (τ (w s)).re < (τ c₁).re / 2 := by
      rw [← Complex.re_sum, ← Complex.sub_re, ← map_sum, ← map_sub, hsub_eq]
      exact hle_rem.trans_lt hrem_lt
    linarith
  have hc₁_old : ∀ (l : Fin k) (a : ZMod N₁),
      c₁ * (q₁ a * S l.castSucc * q₁ a -
        (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a) =
      q₁ a * S l.castSucc * q₁ a -
        (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a := fun l a ↦ by
    rw [mul_sub, ← mul_assoc, ← mul_assoc,
      (hq₁_le_c₁ a).mul_eq_right (hq₁p a) hc₁.isStarProjection, mul_smul_comm,
      (hq₁_le_c₁ a).mul_eq_right (hq₁p a) hc₁.isStarProjection]
  let OldErr : M → ℝ := fun u ↦ ∑ l : Fin k, ∑ a : ZMod N₁,
    ‖τ.toGNS (u * (q₁ a * S l.castSucc * q₁ a -
      (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2
  let NewErr : M → ℝ := fun u ↦ ∑ a : ZMod N₁, ‖τ.toGNS (u * yz_diff a)‖ ^ 2
  have hOld_sum : ∑ s : Fin R, OldErr (w s) ≤ OldErr c₁ := by
    dsimp only [OldErr]; rw [Finset.sum_comm]
    calc ∑ l : Fin k, ∑ s : Fin R, ∑ a : ZMod N₁, _
        = ∑ l : Fin k, ∑ a : ZMod N₁, ∑ s : Fin R, _ :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ ≤ ∑ l : Fin k, ∑ a : ZMod N₁,
            ‖τ.toGNS (c₁ * (q₁ a * S l.castSucc * q₁ a -
              (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          have hsum_le := sum_orth_central_sq_le (τ := τ) hc₁ hw_cent hw_orth hw_le_c₁ _
            (hc₁_old l a)
          exact le_of_le_of_eq hsum_le (congrArg (fun z ↦ ‖τ.toGNS z‖ ^ 2) (hc₁_old l a).symm)
  have hNew_sum : ∑ s : Fin R, NewErr (w s) ≤ NewErr c₁ := by
    dsimp only [NewErr]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hsum_le := sum_orth_central_sq_le (τ := τ) hc₁ hw_cent hw_orth hw_le_c₁ (yz_diff a)
      (hc₁_yz a)
    exact le_of_le_of_eq hsum_le (congrArg (fun z ↦ ‖τ.toGNS z‖ ^ 2) (hc₁_yz a).symm)
  have hOld_c₁ : OldErr c₁ ≤ (ε / 4) * (τ c₁).re := by
    have hterm : ∀ l : Fin k,
        ∑ a : ZMod N₁, ‖τ.toGNS (c₁ * (q₁ a * S l.castSucc * q₁ a -
          (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a))‖ ^ 2 <
        (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (τ c₁).re := fun l ↦ by
      simp_rw [hc₁_old l]; exact hq₁bound l
    have hc₁_nn : 0 ≤ (τ c₁).re :=
      (positiveLinearMap_map_proj_nonneg_im_zero τ hc₁.isStarProjection).1
    calc OldErr c₁ ≤ ∑ _l : Fin k, (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (τ c₁).re :=
          Finset.sum_le_sum fun l _ ↦ (hterm l).le
      _ = ((k : ℝ) / (k + 1 : ℝ)) * ((ε / 4) * (τ c₁).re) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp
      _ ≤ 1 * ((ε / 4) * (τ c₁).re) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
            (by positivity)
      _ = (ε / 4) * (τ c₁).re := one_mul _
  have hNew_c₁ : NewErr c₁ < (ε / 64) * (τ c₁).re := by
    have hterm : ∀ a : ZMod N₁, ‖τ.toGNS (c₁ * yz_diff a)‖ ^ 2 < (ε / 64) * (τ (q₁ a)).re :=
      fun a ↦ by rw [hc₁_yz a]; exact hyz_bound a
    calc NewErr c₁ < ∑ a : ZMod N₁, (ε / 64) * (τ (q₁ a)).re :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hterm a
      _ = (ε / 64) * ∑ a : ZMod N₁, (τ (q₁ a)).re := (Finset.mul_sum _ _ _).symm
      _ = (ε / 64) * (τ c₁).re := by rw [← Complex.re_sum, ← map_sum, hq₁sum]
  have hpig_sum : ∑ s : Fin R, (OldErr (w s) + 16 * NewErr (w s)) <
      ∑ s : Fin R, ε * (τ (w s)).re := by
    calc ∑ s : Fin R, (OldErr (w s) + 16 * NewErr (w s))
        = ∑ s : Fin R, OldErr (w s) + 16 * ∑ s : Fin R, NewErr (w s) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ OldErr c₁ + 16 * NewErr c₁ := by linarith
      _ < (ε / 4) * (τ c₁).re + 16 * ((ε / 64) * (τ c₁).re) := by linarith
      _ = ε * ((τ c₁).re / 2) := by ring
      _ < ε * ∑ s : Fin R, (τ (w s)).re := mul_lt_mul_of_pos_left hsum_w_gt hε
      _ = ∑ s : Fin R, ε * (τ (w s)).re := Finset.mul_sum _ _ _
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_lt_of_sum_lt hpig_sum
  have hc_pos : 0 < (τ (w s₀)).re := by
    have hOld_nn : 0 ≤ OldErr (w s₀) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hNew_nn : 0 ≤ NewErr (w s₀) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact pos_of_mul_pos_right (by linarith : 0 < ε * (τ (w s₀)).re) hε.le
  have hc0 : w s₀ ≠ 0 := fun h0 ↦ by simp [h0] at hc_pos
  have hNew_c : NewErr (w s₀) < (ε / 16) * (τ (w s₀)).re := by
    have hOld_nn : 0 ≤ OldErr (w s₀) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hOld_c : OldErr (w s₀) < ε * (τ (w s₀)).re := by
    have hNew_nn : 0 ≤ NewErr (w s₀) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact ⟨s₀, hw_cent s₀, hc0, hc_pos, hNew_c, hOld_c⟩

private lemma osc_partition_for_paving_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {N₁ : ℕ} [NeZero N₁] {c₁ : M}
    (hc₁ : StarProjection.IsCentralStarProjection c₁) (hc₁_pos : 0 < (τ c₁).re)
    {q₁ : ZMod N₁ → M} (hq₁p : ∀ a, IsStarProjection (q₁ a))
    (hq₁_le_c₁ : ∀ a, StarProjection.ProjLe (q₁ a) c₁)
    (hq₁eq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q₁ a) (q₁ b))
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (ma : ZMod N₁ → ℕ) (ra : ∀ a : ZMod N₁, Fin (ma a) → M)
    (hrap : ∀ a j, IsStarProjection (ra a j))
    (hrao : ∀ a j₁ j₂, j₁ ≠ j₂ → ra a j₁ * ra a j₂ = 0)
    (hrasum : ∀ a, ∑ j : Fin (ma a), ra a j = q₁ a)
    {δ_osc : ℝ} (hδ_osc_pos : 0 < δ_osc) :
    let Idx := Σ a : ZMod N₁, Fin (ma a)
    let M_tot : ℕ := Fintype.card Idx
    let eqIdx : Fin M_tot ≃ Idx := (Fintype.equivFin Idx).symm
    ∃ (R : ℕ) (c_osc : Fin R → M) (val : Fin R → Fin M_tot → ℝ),
      (∀ s, StarProjection.IsCentralStarProjection (c_osc s)) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → c_osc s₁ * c_osc s₂ = 0) ∧
      (∀ s i, 0 ≤ val s i ∧ val s i ≤ 1) ∧
      (∀ (s : Fin R) (i : Fin M_tot) (w : M),
        StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w (c_osc s) →
        |(τ (w * ((N₁ : ℂ) • ra (eqIdx i).1 (eqIdx i).2))).re - val s i * (τ w).re| ≤
          δ_osc * (τ w).re) ∧
      (τ (1 - ∑ s : Fin R, c_osc s)).re < (τ c₁).re / 2 := by
  intro Idx M_tot eqIdx
  have hN₁_posR : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  let r_fam : Fin M_tot → M := fun i ↦ (N₁ : ℂ) • ra (eqIdx i).1 (eqIdx i).2
  have hr_fam_bounds : ∀ (i : Fin M_tot) (w : M), StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * r_fam i)).re ∧ (τ (w * r_fam i)).re ≤ (τ w).re := fun i w hw ↦ by
    let a := (eqIdx i).1
    let j := (eqIdx i).2
    have hrp : IsStarProjection (ra a j) := hrap a j
    have hr_le_q : StarProjection.ProjLe (ra a j) (q₁ a) := by
      rw [← hrasum a]
      exact projLe_finset_sum (fun b _ ↦ hrap a b) (fun b _ c _ hbc ↦ hrao a b c hbc)
        (Finset.mem_univ j)
    have hmul_eq : w * r_fam i = (N₁ : ℂ) • (w * ra a j) := by
      dsimp only [r_fam, a, j]; rw [mul_smul_comm]
    rw [hmul_eq, map_smul, smul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    constructor
    · exact mul_nonneg hN₁_posR.le
        (positiveLinearMap_map_proj_nonneg_im_zero τ (isStarProjection_mul_central' hw hrp)).1
    · have h1 : (τ (w * ra a j)).re ≤ (τ (w * q₁ a)).re :=
        positiveLinearMap_re_le_of_projLe τ (isStarProjection_mul_central' hw hrp)
          (isStarProjection_mul_central' hw (hq₁p a)) (by
            rw [StarProjection.projLe_iff]
            calc (w * ra a j) * (w * q₁ a)
                = w * (ra a j * w) * q₁ a := by simp only [mul_assoc]
              _ = w * (w * ra a j) * q₁ a := by rw [hw.mul_comm (ra a j)]
              _ = (w * w) * (ra a j * q₁ a) := by simp only [mul_assoc]
              _ = w * ra a j := by rw [hw.isStarProjection.isIdempotentElem.eq, hr_le_q.mul_eq])
      have hwc : StarProjection.ProjLe (w * c₁) c₁ := by
        rw [← hw.mul_comm c₁]
        exact projLe_central_mul hw.isStarProjection hc₁
      have hw_mul : (w * c₁) * q₁ a = w * q₁ a := by
        rw [mul_assoc, (hq₁_le_c₁ a).mul_eq_right (hq₁p a) hc₁.isStarProjection]
      have htr : (τ (w * q₁ a)).re = (N₁ : ℝ)⁻¹ * (τ (w * c₁)).re := by
        rw [← hw_mul]
        exact equiv_partition_central_trace hτ_tr hc₁ hq₁eq hq₁sum
          (isCentralStarProjection_mul' hw hc₁) hwc a
      have hw_le : (τ (w * c₁)).re ≤ (τ w).re := by
        refine positiveLinearMap_re_le_of_projLe τ
          (isStarProjection_mul_central' hw hc₁.isStarProjection) hw.isStarProjection ?_
        rw [StarProjection.projLe_iff]
        calc (w * c₁) * w = w * (c₁ * w) := mul_assoc w c₁ w
          _ = w * (w * c₁) := by rw [hw.mul_comm c₁]
          _ = (w * w) * c₁ := (mul_assoc w w c₁).symm
          _ = w * c₁ := by rw [hw.isStarProjection.isIdempotentElem.eq]
      calc (N₁ : ℝ) * (τ (w * ra a j)).re ≤ (N₁ : ℝ) * (τ (w * q₁ a)).re :=
            mul_le_mul_of_nonneg_left h1 hN₁_posR.le
        _ = (N₁ : ℝ) * ((N₁ : ℝ)⁻¹ * (τ (w * c₁)).re) := by rw [htr]
        _ = (τ (w * c₁)).re := by rw [← mul_assoc, mul_inv_cancel₀ hN₁_posR.ne', one_mul]
        _ ≤ (τ w).re := hw_le
  obtain ⟨R, c_osc, val, hc_cent, _, hc_orth, hval_b, hosc, hrem_lt⟩ :=
    exists_central_partition_osc_le hτ_tr hfaith hτ_ul r_fam hr_fam_bounds
      (half_pos hc₁_pos) hδ_osc_pos
  exact ⟨R, c_osc, val, hc_cent, hc_orth, hval_b, hosc, hrem_lt⟩

private lemma exists_within_block_paving_central_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {z₀ : M} (_hz₀ : StarProjection.IsCentralStarProjection z₀)
    {k : ℕ} (S : Fin (k + 1) → M) (hS : ∀ l, IsSelfAdjoint (S l))
    {ε : ℝ} (hε : 0 < ε) {N₀ N₁ : ℕ} [NeZero N₁]
    {c₁ : M} (hc₁ : StarProjection.IsCentralStarProjection c₁) (hc₁0 : c₁ ≠ 0)
    (hc₁_le : StarProjection.ProjLe c₁ z₀)
    {q₁ : ZMod N₁ → M} (hN₁_odd : Odd N₁) (hN₁_ge : N₀ ≤ N₁)
    (hq₁p : ∀ a, IsStarProjection (q₁ a))
    (hq₁o : ∀ a b, a ≠ b → q₁ a * q₁ b = 0)
    (hq₁eq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q₁ a) (q₁ b))
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = c₁)
    (hq₁bound : ∀ l : Fin k,
      ∑ a : ZMod N₁,
        ‖τ.toGNS (q₁ a * S l.castSucc * q₁ a -
          (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a)‖ ^ 2 <
        (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (τ c₁).re) :
    ∃ (c : M) (N : ℕ) (_ : NeZero N) (q : ZMod N → M),
      StarProjection.IsCentralStarProjection c ∧ c ≠ 0 ∧ StarProjection.ProjLe c z₀ ∧
      Odd N ∧ N₀ ≤ N ∧
      (∀ a, IsStarProjection (q a)) ∧
      (∀ a b, a ≠ b → q a * q b = 0) ∧
      (∀ a b, StarProjection.MurrayVonNeumannEquiv (q a) (q b)) ∧
      (∑ a : ZMod N, q a = c) ∧
      ∀ l : Fin (k + 1),
        ∑ a : ZMod N,
          ‖τ.toGNS (q a * S l * q a - (τ (q a * S l * q a) / τ (q a)) • q a)‖ ^ 2 <
          ε * (τ c).re := by
  have hc₁_pos : 0 < (τ c₁).re :=
    re_pos_of_isStarProjection_ne_zero hfaith hc₁.isStarProjection hc₁0
  have hN₁_posR : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hq₁_le_c₁ : ∀ a : ZMod N₁, StarProjection.ProjLe (q₁ a) c₁ := fun a ↦ by
    rw [← hq₁sum]
    exact projLe_finset_sum (fun b _ ↦ hq₁p b) (fun b _ d _ hbd ↦ hq₁o b d hbd)
      (Finset.mem_univ a)
  have hq₁_pos : ∀ a : ZMod N₁, 0 < (τ (q₁ a)).re := fun a ↦ by
    have htr := equiv_partition_central_trace hτ_tr hc₁ hq₁eq hq₁sum hc₁
      (StarProjection.projLe_refl hc₁.isStarProjection) a
    rw [(hq₁_le_c₁ a).mul_eq_right (hq₁p a) hc₁.isStarProjection] at htr
    rw [htr]; positivity
  obtain ⟨η_spec, hη_spec_def⟩ : ∃ η : ℝ, η = Real.sqrt (ε / 64) := ⟨_, rfl⟩
  have hη_spec_pos : 0 < η_spec := hη_spec_def ▸ Real.sqrt_pos.mpr (by positivity)
  have hspec : ∀ a : ZMod N₁,
      ∃ (m : ℕ) (r : Fin m → M) (μ : Fin m → ℝ),
        0 < m ∧ (∀ j, IsStarProjection (r j)) ∧
        (∀ i j, i ≠ j → r i * r j = 0) ∧ (∑ j : Fin m, r j = q₁ a) ∧
        (∀ j, 0 ≤ μ j ∧ μ j ≤ 2 * ‖q₁ a * S (Fin.last k) * q₁ a‖ + 1) ∧
        ‖τ.toGNS ((q₁ a * S (Fin.last k) * q₁ a +
          ((‖q₁ a * S (Fin.last k) * q₁ a‖ : ℝ) : ℂ) • q₁ a) -
          ∑ j : Fin m, (μ j : ℂ) • r j)‖ < η_spec * Real.sqrt (τ (q₁ a)).re := fun a ↦
    exists_spectral_step_approx_corner (hq₁p a) (hq₁_pos a) (hS (Fin.last k)) hη_spec_pos
  choose ma ra μa hma_pos hrap hrao hrasum hμa_bounds hspec_norm using hspec
  let Ca : ZMod N₁ → ℝ := fun a ↦ 2 * ‖q₁ a * S (Fin.last k) * q₁ a‖ + 1
  let Ka : ZMod N₁ → ℕ := fun a ↦ Nat.floor (128 * (Ca a) ^ 2 * (ma a : ℝ) / ε) + 1
  let La : ZMod N₁ → ℕ := fun a ↦ 2 * Ka a + 1
  have hLa_odd : ∀ a, Odd (La a) := fun a ↦ ⟨Ka a, rfl⟩
  have hLa_pos : ∀ a, 0 < La a := fun a ↦ by dsimp only [La]; omega
  let _ : ∀ a, NeZero (La a) := fun a ↦ ⟨(hLa_pos a).ne'⟩
  have hLa_gt : ∀ a, (Ca a) ^ 2 * (2 * (ma a : ℝ)) / (La a : ℝ) < ε / 64 := fun a ↦ by
    have hfl : 128 * (Ca a) ^ 2 * (ma a : ℝ) / ε < (Ka a : ℝ) := by
      dsimp only [Ka]; push_cast; exact Nat.lt_floor_add_one _
    have hKa_lt : 2 * (Ka a : ℝ) < (La a : ℝ) := by dsimp only [La]; push_cast; linarith
    have hLa_posR : (0 : ℝ) < (La a : ℝ) := Nat.cast_pos.mpr (hLa_pos a)
    rw [div_lt_iff₀ hLa_posR]
    have h1 : 128 * (Ca a) ^ 2 * (ma a : ℝ) < (Ka a : ℝ) * ε := (div_lt_iff₀ hε).mp hfl
    nlinarith [hε]
  obtain ⟨L, hL_eq⟩ : ∃ L : ℕ, L = ∏ a : ZMod N₁, La a := ⟨_, rfl⟩
  have hL_odd : Odd L := by
    rw [hL_eq]
    have hprod : ∀ s : Finset (ZMod N₁), Odd (∏ a ∈ s, La a) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs => rw [Finset.prod_insert ha]; exact (hLa_odd a).mul ihs
    exact hprod Finset.univ
  have hL_pos : 0 < L := Odd.pos hL_odd
  let m_sum : ℕ := ∑ a : ZMod N₁, ma a
  obtain ⟨δ_osc, hδ_osc_def⟩ : ∃ δ : ℝ, δ = (2 * (L : ℝ) * ((m_sum : ℝ) + 1))⁻¹ := ⟨_, rfl⟩
  have hδ_osc_pos : 0 < δ_osc := by rw [hδ_osc_def]; positivity
  let Idx := Σ a : ZMod N₁, Fin (ma a)
  let M_tot : ℕ := Fintype.card Idx
  let eqIdx : Fin M_tot ≃ Idx := (Fintype.equivFin Idx).symm
  obtain ⟨R, c_osc, val, hc_cent, hc_orth, hval_b, hosc, hrem_lt⟩ :=
    osc_partition_for_paving_step hτ_tr hfaith hτ_ul hc₁ hc₁_pos hq₁p hq₁_le_c₁ hq₁eq hq₁sum
      ma ra hrap hrao hrasum hδ_osc_pos
  let ya : ZMod N₁ → M := fun a ↦
    q₁ a * S (Fin.last k) * q₁ a + ((‖q₁ a * S (Fin.last k) * q₁ a‖ : ℝ) : ℂ) • q₁ a
  let za : ZMod N₁ → M := fun a ↦ ∑ j : Fin (ma a), (μa a j : ℂ) • ra a j
  let yz_diff : ZMod N₁ → M := fun a ↦ ya a - za a
  have hc₁_yz : ∀ a : ZMod N₁, c₁ * yz_diff a = yz_diff a := fun a ↦ by
    have hza_le : c₁ * za a = za a := by
      dsimp only [za]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hr_le_q : StarProjection.ProjLe (ra a j) (q₁ a) := by
        rw [← hrasum a]
        exact projLe_finset_sum (fun b _ ↦ hrap a b) (fun b _ c _ hbc ↦ hrao a b c hbc)
          (Finset.mem_univ j)
      rw [mul_smul_comm, (projLe_trans hr_le_q (hq₁_le_c₁ a)).mul_eq_right (hrap a j)
        hc₁.isStarProjection]
    have hya_le : c₁ * ya a = ya a := by
      dsimp only [ya]
      rw [mul_add, ← mul_assoc, ← mul_assoc,
        (hq₁_le_c₁ a).mul_eq_right (hq₁p a) hc₁.isStarProjection, mul_smul_comm,
        (hq₁_le_c₁ a).mul_eq_right (hq₁p a) hc₁.isStarProjection]
    dsimp only [yz_diff]; rw [mul_sub, hya_le, hza_le]
  have hyz_bound : ∀ a : ZMod N₁, ‖τ.toGNS (yz_diff a)‖ ^ 2 < (ε / 64) * (τ (q₁ a)).re :=
    fun a ↦ by
      have h0 : ‖τ.toGNS (yz_diff a)‖ < η_spec * Real.sqrt (τ (q₁ a)).re := by
        dsimp only [yz_diff, ya, za]; exact hspec_norm a
      have h1 : ‖τ.toGNS (yz_diff a)‖ ^ 2 < (η_spec * Real.sqrt (τ (q₁ a)).re) ^ 2 :=
        pow_lt_pow_left₀ h0 (norm_nonneg _) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (hq₁_pos a).le, hη_spec_def, Real.sq_sqrt (by positivity)] at h1
      exact h1
  obtain ⟨s₀, hc, hc0, hc_pos, hNew_c, hOld_c⟩ :=
    select_central_paving_slice τ S hε hc₁ hq₁p hq₁_le_c₁ hq₁sum hq₁bound
      yz_diff hc₁_yz hyz_bound c_osc hc_cent hc_orth hrem_lt
  obtain ⟨c, hc_eq⟩ : ∃ c : M, c = c₁ * c_osc s₀ := ⟨_, rfl⟩
  rw [← hc_eq] at hc hc0 hc_pos hNew_c hOld_c
  have hw_le_c₁ : StarProjection.ProjLe c c₁ :=
    hc_eq ▸ projLe_central_mul (hc_cent s₀).isStarProjection hc₁
  have hw_le_osc : StarProjection.ProjLe c (c_osc s₀) := by
    rw [hc_eq, StarProjection.projLe_iff]
    rw [mul_assoc, (hc_cent s₀).isStarProjection.isIdempotentElem.eq]
  have hc_le : StarProjection.ProjLe c z₀ := hw_le_c₁.trans hc₁_le
  have hc_part_step : ∀ a : ZMod N₁,
      ∃ (qa : ZMod (La a) → M),
        (∀ j, IsStarProjection (qa j)) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → qa j₁ * qa j₂ = 0) ∧
        (∀ j₁ j₂, StarProjection.MurrayVonNeumannEquiv (qa j₁) (qa j₂)) ∧
        (∑ j : ZMod (La a), qa j = c * q₁ a) ∧
        ∑ j : ZMod (La a),
          ‖τ.toGNS (qa j * S (Fin.last k) * qa j -
            (τ (qa j * S (Fin.last k) * qa j) / τ (qa j)) • qa j)‖ ^ 2 ≤
          4 * (2 * ‖τ.toGNS (c * yz_diff a)‖ ^ 2 +
            2 * ((Ca a) ^ 2 * (2 * (ma a : ℝ)) / (La a : ℝ)) * (τ (c * q₁ a)).re) := fun a ↦ by
    have hLa_le_L : La a ≤ L :=
      Nat.le_of_dvd hL_pos (hL_eq ▸ Finset.dvd_prod_of_mem La (Finset.mem_univ a))
    have hma_le : ma a ≤ m_sum :=
      Finset.single_le_sum (fun b _ ↦ Nat.zero_le (ma b)) (Finset.mem_univ a)
    let v_a : Fin (ma a) → ℝ := fun j ↦ val s₀ (eqIdx.symm ⟨a, j⟩)
    have hv_osc : ∀ (j : Fin (ma a)) (w' : M), StarProjection.IsCentralStarProjection w' →
        StarProjection.ProjLe w' c →
        |(τ (w' * ra a j)).re - (v_a j / (N₁ : ℝ)) * (τ w').re| ≤
          (δ_osc / (N₁ : ℝ)) * (τ w').re := fun j w' hw' hw'c ↦ by
      have h1 := hosc s₀ (eqIdx.symm ⟨a, j⟩) w' hw' (hw'c.trans hw_le_osc)
      have hr_eq : ((N₁ : ℂ) • ra (eqIdx (eqIdx.symm ⟨a, j⟩)).1
          (eqIdx (eqIdx.symm ⟨a, j⟩)).2) = (N₁ : ℂ) • ra a j := by
        rw [eqIdx.apply_symm_apply]
      rw [hr_eq, mul_smul_comm, map_smul, smul_eq_mul, ← Complex.ofReal_natCast,
        Complex.re_ofReal_mul] at h1
      have hdiv := div_le_div_of_nonneg_right h1 hN₁_posR.le
      rw [← abs_of_pos hN₁_posR] at hdiv
      have hdiv' : |(N₁ : ℝ) * (τ (w' * ra a j)).re -
          val s₀ (eqIdx.symm ⟨a, j⟩) * (τ w').re| / |(N₁ : ℝ)| ≤
          δ_osc * (τ w').re / (N₁ : ℝ) := by
        simpa [abs_of_pos hN₁_posR] using hdiv
      rw [← abs_div, sub_div, mul_div_cancel_left₀ _ hN₁_posR.ne'] at hdiv'
      dsimp only [v_a]
      rwa [show val s₀ (eqIdx.symm ⟨a, j⟩) * (τ w').re / (N₁ : ℝ) =
        val s₀ (eqIdx.symm ⟨a, j⟩) / (N₁ : ℝ) * (τ w').re by ring,
        show δ_osc * (τ w').re / (N₁ : ℝ) = δ_osc / (N₁ : ℝ) * (τ w').re by ring] at hdiv'
    exact carved_fourier_subdivide_block hno_ab hτ_tr hfaith hτ_ul hc₁ hc hw_le_c₁ hc_pos
      hq₁p hq₁o hq₁eq hq₁sum (S (Fin.last k)) (hS (Fin.last k)) a (hLa_pos a) hLa_le_L hma_le
      (hrap a) (hrao a) (hrasum a) hδ_osc_pos hδ_osc_def (hμa_bounds a) v_a
      (fun j ↦ hval_b s₀ (eqIdx.symm ⟨a, j⟩)) hv_osc
  choose qa hqap hqao hqaeq hqasum hqabound using hc_part_step
  exact recombine_carved_paving_step hno_ab hτ_tr hfaith hτ_ul S hε hc₁ hc hc0 hc_pos
    hw_le_c₁ hc_le hN₁_odd hN₁_ge hq₁p hq₁o hq₁eq hq₁sum La hLa_pos L hL_eq
    hL_odd hL_pos (fun a ↦ (Ca a) ^ 2 * (2 * (ma a : ℝ)) / (La a : ℝ)) hLa_gt
    yz_diff hNew_c hOld_c qa hqap hqao hqaeq hqasum hqabound

/-- Simultaneous within-block equal-trace paving on a nonzero central subprojection `c ≤ z₀`
for any finite self-adjoint family in a diffuse finite von Neumann algebra. -/
theorem exists_within_block_paving_central {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {z₀ : M} (hz₀ : StarProjection.IsCentralStarProjection z₀) (hz₀0 : z₀ ≠ 0)
    {k : ℕ} (S : Fin k → M) (hS : ∀ l, IsSelfAdjoint (S l))
    {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (c : M) (N : ℕ) (_ : NeZero N) (q : ZMod N → M),
      StarProjection.IsCentralStarProjection c ∧ c ≠ 0 ∧ StarProjection.ProjLe c z₀ ∧
      Odd N ∧ N₀ ≤ N ∧
      (∀ a, IsStarProjection (q a)) ∧
      (∀ a b, a ≠ b → q a * q b = 0) ∧
      (∀ a b, StarProjection.MurrayVonNeumannEquiv (q a) (q b)) ∧
      (∑ a : ZMod N, q a = c) ∧
      ∀ l : Fin k,
        ∑ a : ZMod N,
          ‖τ.toGNS (q a * S l * q a - (τ (q a * S l * q a) / τ (q a)) • q a)‖ ^ 2 <
          ε * (τ c).re := by
  induction k generalizing ε N₀ with
  | zero =>
    obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 2 * N₀ + 1 := ⟨2 * N₀ + 1, rfl⟩
    have hN_odd : Odd N := ⟨N₀, hN_eq⟩
    have hN_pos : 0 < N := by omega
    let _ : NeZero N := ⟨hN_pos.ne'⟩
    obtain ⟨qF, hqFp, hqFo, hqFeq, hqFsum⟩ :=
      exists_equal_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul hN_pos hz₀.isStarProjection
    let eqZ : ZMod N ≃ Fin N := (ZMod.finEquiv N).toEquiv.symm
    refine ⟨z₀, N, inferInstance, fun a ↦ qF (eqZ a), hz₀, hz₀0,
      StarProjection.projLe_refl hz₀.isStarProjection, hN_odd, by omega,
      fun a ↦ hqFp (eqZ a), fun a b hab ↦ hqFo (eqZ a) (eqZ b) (fun h ↦ hab (eqZ.injective h)),
      fun a b ↦ hqFeq (eqZ a) (eqZ b), (Equiv.sum_comp eqZ qF).trans hqFsum, fun l ↦ l.elim0⟩
  | succ k ih =>
    have hε_sub : 0 < ε / (4 * ((k + 1 : ℕ) : ℝ)) := by positivity
    obtain ⟨c₁, N₁, hN₁_nz, q₁, hc₁, hc₁0, hc₁_le, hN₁_odd, hN₁_ge, hq₁p, hq₁o, hq₁eq, hq₁sum,
        hq₁bound⟩ :=
      ih (fun l ↦ S l.castSucc) (fun l ↦ hS l.castSucc) hε_sub N₀
    exact exists_within_block_paving_central_step hno_ab hτ_tr hfaith hτ_ul hz₀ S hS hε
      hc₁ hc₁0 hc₁_le hN₁_odd hN₁_ge hq₁p hq₁o hq₁eq hq₁sum hq₁bound

end CornerPaving

end VonNeumannAlgebra
