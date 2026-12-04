module

public import PaperLib.Analysis.BanachLocalTheory.GaussianChainingT
public import PaperLib.Analysis.BanachLocalTheory.GreedyCotype

/-!
# Talagrand's Full Gaussian Cotype `q` Theorem

Proves `TauCeti.full_gaussian_cotype_of_sign_sup_summing`.
-/

public section

noncomputable section

open scoped Real
open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti

private lemma sqrt_geom_le {M : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑ r : Fin M, √((r : ℝ) + 2) * ρ ^ (r : ℕ) ≤ 2 / (1 - ρ) ^ 2 := by
  have h1ρ := sub_pos.2 h1
  have hid : ∀ m, (∑ k ∈ range m, ((k : ℝ) + 1) * ρ ^ k) * (1 - ρ) ^ 2 =
      1 - (1 + m * (1 - ρ)) * ρ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul, ih, pow_succ]; push_cast; ring
  refine (le_div_iff₀ (sq_pos_of_pos h1ρ)).2 <| (mul_le_mul_of_nonneg_right
    (sum_le_sum fun (r : Fin M) _ ↦ mul_le_mul_of_nonneg_right
      (show √((r : ℝ) + 2) ≤ 2 * ((r : ℝ) + 1) from sqrt_le_iff.2
        ⟨by positivity, by nlinarith only [Nat.cast_nonneg (α := ℝ) r]⟩)
      (pow_nonneg h0 _)) (sq_nonneg _)).trans ?_
  simp_rw [mul_assoc]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range fun k ↦ ((k : ℝ) + 1) * ρ ^ k, mul_assoc, hid]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) h1ρ.le, pow_nonneg h0 M]

private lemma sum_int_le_chaining {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q A : ℝ} (hq1 : 1 ≤ q) (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X), (∑ i : Fin m, ‖x i‖ ^ q) ^ (1 / q) ≤
      A * univ.sup' univ_nonempty fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖)
    {n M : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] X)
    (K : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    ∑ r : Fin M, ∫ g, ‖L ((K r).starProjection g)‖ ^ q ∂stdGaussian _ ≤
      A ^ q * ((∫ g, ‖L g‖ ^ q ∂stdGaussian _) ^ (1 / q) +
        (q + 1) * π * ∑ r : Fin M, √((r : ℝ) + 2) * ‖L.comp (K r).subtypeL‖) ^ q := by
  have hq0 : 0 < q := by linarith
  have hpow {x y : ℝ} (hx : 0 ≤ x) (h : x ^ (1 / q) ≤ y) : x ≤ y ^ q := by
    simpa [← rpow_mul hx, inv_mul_cancel₀ hq0.ne'] using
      rpow_le_rpow (rpow_nonneg hx _) h hq0.le
  let Lε (ε : Fin M → ℤˣ) := ∑ r : Fin M, (ε r : ℝ) • L.comp (K r).starProjection
  have hLε (ε g) : Lε ε g = ∑ r, (ε r : ℝ) • L ((K r).starProjection g) := by simp [Lε]
  let S g := univ.sup' univ_nonempty fun ε ↦ ‖Lε ε g‖
  have hS_nn g : 0 ≤ S g := (le_sup'_iff _).2 ⟨1, mem_univ _, norm_nonneg _⟩
  refine le_trans (b := A ^ q * ∫ g, S g ^ q ∂stdGaussian _) ?_
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have hint (r : Fin M) (_ : r ∈ univ) :=
      integrable_norm_comp_rpow_stdGaussian (L.comp (K r).starProjection) hq1
    change ∑ r, ∫ g, ‖(L.comp (K r).starProjection) g‖ ^ q ∂stdGaussian _ ≤ _
    rw [← integral_finsetSum univ hint, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum univ hint) (Integrable.const_mul ?_ _) fun g ↦ ?_
    · refine (integrable_finsetSum univ fun ε _ ↦
          integrable_norm_comp_rpow_stdGaussian (Lε ε) hq1).mono'
        (Continuous.rpow_const ((show S = univ.sup' univ_nonempty fun ε g ↦ ‖Lε ε g‖ by
          ext; simp [S]) ▸ sup'_induction univ_nonempty _ (fun _ ha _ hb ↦ ha.sup hb) fun _ _ ↦ by
            fun_prop) fun _ ↦ Or.inr hq0.le).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_of_nonneg (rpow_nonneg (hS_nn g) _)]
      obtain ⟨ε₀, _, hε₀⟩ := exists_mem_eq_sup' univ_nonempty fun ε ↦ ‖Lε ε g‖
      simpa [S, hε₀] using single_le_sum (f := fun ε ↦ ‖Lε ε g‖ ^ q) (fun _ _ ↦ by positivity)
        (mem_univ ε₀)
    · rw [← mul_rpow hA (hS_nn g)]
      refine hpow (sum_nonneg fun _ _ ↦ by positivity)
        ((hsum M fun r ↦ L ((K r).starProjection g)).trans_eq ?_)
      simp [S, hLε, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  · refine hpow (integral_nonneg fun g ↦ rpow_nonneg (hS_nn g) _) ?_
    dsimp only [S]; simp_rw [hLε]
    refine (martingale_chaining_sup_sign_rpow_le K hK L hq1).trans
      (add_le_add (rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)) le_rfl)
    simp_rw [show ∀ g, ∑ r, L ((K r).starProjection g) = L ((⨆ r, K r).starProjection g) by
      intro g; rw [← map_sum]; congr 1
      refine (Submodule.eq_starProjection_of_mem_orthogonal
        (Submodule.sum_mem _ fun r _ ↦ le_iSup K r ((K r).starProjection_apply_mem _)) ?_).symm
      simp only [← Submodule.iInf_orthogonal, Submodule.mem_iInf, Submodule.mem_orthogonal]
      intro r w hw
      rw [inner_sub_right, inner_sum, ← add_sum_erase univ _ (mem_univ r),
        sum_eq_zero fun j hj ↦ hK (ne_of_mem_erase hj) ((K j).starProjection_apply_mem g) w hw,
        add_zero, ← inner_sub_right]
      exact (Submodule.mem_orthogonal _ _).1 ((K r).sub_starProjection_mem_orthogonal g) w hw]
    exact integral_norm_comp_starProjection_rpow_le L (⨆ r, K r) hq1

/-- Talagrand's full Gaussian cotype `q` theorem (`q > 2`) from sign-supremum summing. -/
theorem full_gaussian_cotype_of_sign_sup_summing {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X),
      (∑ i : Fin m, ‖x i‖ ^ q) ^ (1 / q) ≤
        A * Finset.univ.sup' Finset.univ_nonempty
          (fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
      (∑ i : Fin n, ‖x i‖ ^ q) ^ (1 / q) ≤
        C * (∫ g : EuclideanSpace ℝ (Fin n), ‖coordLinOp x g‖ ^ q
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨Cgr, hCg0, hCgr⟩ := exists_greedy_subspace_opNorm_le hq hA hsum
  obtain ⟨Ceq, hCe0, hCeq⟩ := equal_norm_gaussian_cotype hq hA hsum
  set ρ₁ := (2⁻¹ : ℝ) ^ ((q - 2) / 2)
  have hρ₁0 : 0 < ρ₁ := rpow_pos_of_pos (by norm_num) _
  have hρ₁1 : ρ₁ < 1 := rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set ρ₂ := ρ₁ ^ (1 / (2 * q))
  have hρ₂1 : ρ₂ < 1 := rpow_lt_one hρ₁0.le hρ₁1 (by positivity)
  set B := 32 * (1 / (1 - ρ₁)) +
    (4 * Ceq) ^ q * (A ^ q * (1 / 2 + (q + 1) * π * (Cgr * (2 / (1 - ρ₂) ^ 2))) ^ q)
  have hpi {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z) : (c ^ q * z) ^ (1 / q) = c * z ^ (1 / q) := by
    rw [mul_rpow (by positivity) hz, ← rpow_mul hc, mul_one_div_cancel hq0.ne', rpow_one]
  have hrc {z p : ℝ} {k : ℕ} (hz : 0 ≤ z) : (z ^ k) ^ p = (z ^ p) ^ k := by
    rw [← rpow_natCast, ← rpow_mul hz, mul_comm, rpow_mul hz, rpow_natCast]
  have hsm {c : ℝ} (hc : 0 ≤ c) (v : X) : ‖c • v‖ ^ q = c ^ q * ‖v‖ ^ q := by
    rw [norm_smul, Real.norm_of_nonneg hc, mul_rpow hc (norm_nonneg _)]
  refine ⟨2 * B ^ (1 / q), by have : 0 < 1 - ρ₁ := sub_pos.2 hρ₁1; positivity, fun n x ↦ ?_⟩
  set R := (∫ g : EuclideanSpace ℝ (Fin n), ‖coordLinOp x g‖ ^ q
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q)
  have hR : 0 ≤ R := rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  rcases eq_or_lt_of_le hR with hR0 | hR_pos
  · have h0 := opNorm_le_sqrt_pi_div_two_mul_gaussianMoment (coordLinOp x) hq1
    change _ ≤ _ * R at h0; rw [← hR0, mul_zero] at h0 ⊢
    simp [fun i ↦ le_antisymm ((norm_le_opNorm_coordLinOp x i).trans h0) (norm_nonneg _),
      zero_rpow hq0.ne', zero_rpow (inv_ne_zero hq0.ne')]
  · have h2R : 0 < 2 * R := by positivity
    let y i := (2 * R)⁻¹ • x i
    let L := coordLinOp y
    have hRy : (∫ g, ‖L g‖ ^ q ∂stdGaussian _) ^ (1 / q) = 1 / 2 := by
      simp_rw [show ∀ g, L g = (2 * R)⁻¹ • coordLinOp x g from fun g ↦ by
        simp only [L, coordLinOp_apply, y, smul_sum, smul_comm (g.ofLp _)],
        hsm (inv_nonneg.2 h2R.le), integral_const_mul]
      rw [hpi (by positivity) (integral_nonneg fun _ ↦ by positivity)]
      change (2 * R)⁻¹ * R = 1 / 2; field_simp
    have hop : ‖L‖ ≤ 1 := by
      linarith [hRy ▸ opNorm_le_sqrt_pi_div_two_mul_gaussianMoment L hq1, sqrt_pi_div_two_le_two]
    have hy1 i := (norm_le_opNorm_coordLinOp y i).trans hop
    classical
    let bk i := ⌊-log ‖y i‖ / log 2⌋₊
    let M := univ.sup bk + 1
    let I (r : Fin M) := univ.filter fun i ↦ y i ≠ 0 ∧ bk i = r
    have hId : Pairwise fun r₁ r₂ : Fin M ↦ Disjoint (I r₁) (I r₂) := fun _ _ h ↦
      disjoint_left.2 fun _ h₁ h₂ ↦
        h (Fin.ext ((mem_filter.1 h₁).2.2.symm.trans (mem_filter.1 h₂).2.2))
    have hys : ∑ i : Fin n, ‖y i‖ ^ q = ∑ r : Fin M, ∑ i ∈ I r, ‖y i‖ ^ q := by
      rw [← sum_biUnion fun _ _ _ _ h ↦ hId h]
      refine (sum_subset (subset_univ _) fun i _ hi ↦ ?_).symm
      by_cases h0 : y i = 0
      · simp [h0, zero_rpow hq0.ne']
      · exact (hi <| mem_biUnion.2 ⟨⟨bk i, Nat.lt_succ_of_le (le_sup (mem_univ i))⟩,
          mem_univ _, mem_filter.2 ⟨mem_univ _, h0, rfl⟩⟩).elim
    have hIr {r i} (hi : i ∈ I r) :
        (2⁻¹ : ℝ) ^ ((r : ℕ) + 1) < ‖y i‖ ∧ ‖y i‖ ≤ (2⁻¹ : ℝ) ^ (r : ℕ) := by
      obtain ⟨-, h0, hr⟩ := mem_filter.1 hi
      have hp := norm_pos_iff.2 h0
      have hl2 : 0 < log 2 := log_pos (by norm_num)
      have he : (bk i : ℝ) = r := by exact_mod_cast hr
      rw [← log_lt_log_iff (by positivity) hp, ← log_le_log_iff hp (by positivity),
        log_pow, log_pow, log_inv]
      have h1 := (le_div_iff₀ hl2).1 <| he ▸
        Nat.floor_le (div_nonneg (neg_nonneg.2 (log_nonpos hp.le (hy1 i))) hl2.le)
      have h2 := (div_lt_iff₀ hl2).1 <| he ▸ Nat.lt_floor_add_one (-log ‖y i‖ / log 2)
      exact ⟨by push_cast; linarith, by linarith⟩
    have hb (r : Fin M) : ∃ K : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        K ≤ LinearMap.range (subsetEmbed (I r) (I r).equivFin.symm).toLinearMap ∧
        ‖L.comp K.subtypeL‖ ≤ Cgr * ρ₂ ^ (r : ℕ) ∧
        ∑ i ∈ I r, ‖y i‖ ^ q ≤ 32 * ρ₁ ^ (r : ℕ) + (4 * Ceq) ^ q *
          ∫ g, ‖L (K.starProjection g)‖ ^ q ∂stdGaussian _ := by
      let Ir := I r
      set a := (2⁻¹ : ℝ) ^ (r : ℕ)
      have ha0 : 0 < a := by positivity
      have haq : a ^ q = a ^ 2 * (ρ₁ ^ (r : ℕ)) ^ 2 := by
        rw [← hrc (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← rpow_natCast a 2, ← rpow_natCast _ 2,
          ← rpow_mul ha0.le, ← rpow_add ha0]; congr 1; ring
      set t := (ρ₁ ^ (r : ℕ))⁻¹
      have ht1 : 1 ≤ t := (one_le_inv₀ (pow_pos hρ₁0 _)).2 (pow_le_one₀ hρ₁0.le hρ₁1.le)
      let Knum := ⌈t⌉₊
      let eI := Ir.equivFin.symm
      let ι := subsetEmbed Ir eI
      let ur := coordLinOp fun j ↦ y (eI j).1
      have hur : ur = L.comp ι.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun z ↦ (coordLinOp_subsetEmbed y Ir eI z).symm
      by_cases hsm : Ir.card < Knum
      · refine ⟨⊥, bot_le, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
            simp [(Submodule.mem_bot ℝ).1 z.2], le_add_of_le_of_nonneg ?_
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))⟩
        calc ∑ i ∈ Ir, ‖y i‖ ^ q ≤ ∑ _ ∈ Ir, a ^ q :=
              sum_le_sum fun _ hi ↦ rpow_le_rpow (norm_nonneg _) (hIr hi).2 hq0.le
          _ ≤ t * a ^ q := by rw [sum_const, nsmul_eq_mul]; gcongr; exact (Nat.lt_ceil.1 hsm).le
          _ = a ^ 2 * ρ₁ ^ (r : ℕ) := by rw [haq]; dsimp only [t]; field_simp [hρ₁0.ne']
          _ ≤ 32 * ρ₁ ^ (r : ℕ) := by
              gcongr; exact (pow_le_one₀ ha0.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
                (by norm_num)
      · push Not at hsm
        obtain ⟨Wr, hdim, hWop⟩ :=
          hCgr Ir.card Knum (Nat.one_le_cast.1 (ht1.trans (Nat.le_ceil t))) hsm ur
        let Kr := Wrᗮ.map ι.toLinearMap
        let e := EuclideanSpace.basisFun (Fin Ir.card) ℝ
        let Br := univ.filter fun j : Fin Ir.card ↦ a / 4 < ‖ur (Wr.starProjection (e j))‖
        let Gr := Brᶜ
        have hyu (s : Finset (Fin Ir.card)) : ∑ j ∈ s, ‖y (eI j).1‖ ^ q ≤ s.card * a ^ q := by
          simpa only [sum_const, nsmul_eq_mul] using sum_le_sum fun j (_ : j ∈ s) ↦
            rpow_le_rpow (norm_nonneg _) (hIr (eI j).2).2 hq0.le
        refine ⟨Kr, fun _ ⟨w, _, h⟩ ↦ ⟨w, h⟩, ?_, ?_⟩
        · rw [opNorm_map_linearIsometry_eq ι L Wrᗮ, ← hur]
          have hmom : (∫ g', ‖ur g'‖ ^ q ∂stdGaussian _) ^ (1 / q) ≤ 1 := by
            refine (rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)).trans
              (by rw [hRy]; norm_num)
            simpa [ur, L, coordLinOp_basisFun] using integral_coordLinOp_orthonormal_rpow_le L
              ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp _
                (Subtype.val_injective.comp eI.injective)) hq1
          have h1 : (Knum : ℝ) ^ (-(1 / (2 * q))) ≤ ρ₂ ^ (r : ℕ) :=
            (rpow_le_rpow_of_nonpos (by positivity) (Nat.le_ceil t)
              (neg_nonpos.2 (by positivity))).trans_eq <| by
              rw [rpow_neg (by positivity), inv_rpow (by positivity), inv_inv, hrc hρ₁0.le]
          rw [← mul_one (Cgr * ρ₂ ^ (r : ℕ))]; exact hWop.trans (by gcongr)
        · rw [← sum_coe_sort Ir (fun i ↦ ‖y i‖ ^ q),
            ← Equiv.sum_comp eI (fun i : Ir ↦ ‖y i.1‖ ^ q), ← sum_add_sum_compl Br]
          refine add_le_add ?_ ?_
          · have hcard : (Br.card : ℝ) * (a / 4) ^ 2 ≤ Knum := by
              calc (Br.card : ℝ) * (a / 4) ^ 2 = ∑ _ ∈ Br, (a / 4) ^ 2 := by simp
                _ ≤ ∑ j ∈ Br, ‖Wr.starProjection (e j)‖ ^ 2 := by
                    gcongr with j hj
                    exact (mem_filter.1 hj).2.le.trans <| by
                      rw [hur]; exact (L.le_opNorm _).trans
                        (by simpa [ι.norm_map] using mul_le_mul_of_nonneg_right hop (norm_nonneg _))
                _ ≤ Knum := by
                    rw [← hdim, ← sum_norm_starProjection_basis_sq]; gcongr; exact subset_univ _
            calc ∑ j ∈ Br, ‖y (eI j).1‖ ^ q ≤ Br.card * a ^ q := hyu Br
              _ = (Br.card * (a / 4) ^ 2) * (16 * (ρ₁ ^ (r : ℕ)) ^ 2) := by rw [haq]; ring
              _ ≤ (2 * t) * (16 * (ρ₁ ^ (r : ℕ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hcard.trans <| by
                    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ t)]) (by positivity)
              _ = 32 * ρ₁ ^ (r : ℕ) := by dsimp only [t]; field_simp [hρ₁0.ne']; ring
          · let eG := Gr.equivFin.symm
            let vG (l : Fin Gr.card) := ur (Wrᗮ.starProjection (e (eG l).1))
            have hvG l : a / 4 ≤ ‖vG l‖ := by
              let j := (eG l).1
              have h3 : y (eI j).1 = ur (Wr.starProjection (e j)) + vG l := by
                rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal]
                exact (coordLinOp_basisFun (fun k ↦ y (eI k).1) j).symm
              linarith [h3 ▸ norm_add_le (ur (Wr.starProjection (e j))) (vG l),
                show ‖ur (Wr.starProjection (e j))‖ ≤ a / 4 by
                  simpa [Br] using mem_compl.1 (eG l).2,
                show a / 2 < ‖y (eI j).1‖ by
                  simpa [a, pow_succ, div_eq_mul_inv] using (hIr (eI j).2).1]
            refine (hyu Gr).trans ?_
            rw [mul_comm]
            refine (rpow_le_rpow_iff (by positivity)
              (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
              (by positivity : 0 < 1 / q)).1 ?_
            rw [hpi ha0.le (Nat.cast_nonneg _),
              hpi (by positivity) (integral_nonneg fun _ ↦ by positivity),
              show a * (Gr.card : ℝ) ^ (1 / q) = 4 * (a / 4 * (Gr.card : ℝ) ^ (1 / q)) by ring,
              mul_assoc 4]
            refine mul_le_mul_of_nonneg_left ((hCeq Gr.card vG (a / 4) (by positivity) hvG).trans <|
              mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_
                (by positivity)) hCe0.le) (by norm_num)
            rw [integral_starProjection_map_linearIsometry_eq ι L Wrᗮ hq0.le]
            simpa [vG, hur] using integral_coordLinOp_orthonormal_rpow_le
              (ur.comp Wrᗮ.starProjection)
              (e.orthonormal.comp _ (Subtype.val_injective.comp eG.injective)) hq1
    choose K hKr hKo hKm using hb
    have hK : Pairwise fun r₁ r₂ : Fin M ↦ K r₁ ⟂ K r₂ := fun r₁ r₂ h _ h₁ _ h₂ ↦ by
      obtain ⟨z₁, rfl⟩ := hKr r₁ h₁; obtain ⟨z₂, rfl⟩ := hKr r₂ h₂
      exact subsetEmbed_inner_eq_zero_of_disjoint (hId h.symm) _ _ z₂ z₁
    simp_rw [show ∀ i, x i = (2 * R) • y i from fun i ↦ by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ h2R.ne', one_smul], hsm h2R.le, ← mul_sum]
    rw [hpi h2R.le (sum_nonneg fun _ _ ↦ by positivity), mul_right_comm 2]
    gcongr
    rw [hys]
    refine (sum_le_sum fun r _ ↦ hKm r).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]; dsimp only [B]; gcongr
    · exact (le_div_iff₀ (sub_pos.2 hρ₁1)).2 <| by
        rw [Fin.sum_univ_eq_sum_range (ρ₁ ^ ·), geom_sum_mul_neg]
        linarith [pow_nonneg hρ₁0.le M]
    · refine (hRy ▸ sum_int_le_chaining hq1 hA hsum L K hK).trans ?_
      gcongr
      refine (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hKo r) (sqrt_nonneg _)).trans ?_
      simp_rw [mul_left_comm, ← mul_sum]; gcongr
      exact sqrt_geom_le (rpow_nonneg hρ₁0.le _) hρ₂1

end TauCeti

end
