module

public import PaperLib.Analysis.QuantitativeRectifiability.ChristCubes

/-!
# Packing, Covering, and Global Reflection Symmetry

Packing and covering bounds for Ahlfors–David regular sets, together with the rigidity theorem
that a closed, globally reflection-symmetric subset of $\mathbb{R}^m$ satisfying $d$-dimensional
packing and covering bounds must be a $d$-dimensional linear subspace.

## Main results

* `MeasureTheory.card_cover_inter_closedBall_ge`: lower bound on the size of a finite cover by
  open $r$-balls of the intersection of a $(d, C)$-Ahlfors–David regular set with a closed ball.
* `MeasureTheory.exists_submodule_eq_of_reflectionSymmetric`: a closed subset of $\mathbb{R}^m$
  containing $0$, closed under point reflections $(x, y) \mapsto 2x - y$, and obeying
  $d$-dimensional packing and covering bounds equals a $d$-dimensional linear subspace.
-/

public section

namespace MeasureTheory

open Set Metric Measure Filter
open scoped Topology

variable {m : ℕ}

/-- Lower covering bound on a $(d, C)$-ADR set by open balls of radius $r$. -/
theorem card_cover_inter_closedBall_ge {d : ℕ} {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSetWith d C E) {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ E)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hR_diam : ENNReal.ofReal R ≤ Metric.ediam E)
    (h2r_diam : ENNReal.ofReal (2 * r) ≤ Metric.ediam E)
    {S : Finset (EuclideanSpace ℝ (Fin m))}
    (hcov : E ∩ Metric.closedBall x₀ R ⊆ ⋃ p ∈ S, Metric.ball p r) :
    C⁻¹ * C⁻¹ * (R / (2 * r)) ^ d ≤ (S.card : ℝ) := by
  have hC := hE.pos_constant
  rw [show C⁻¹ * C⁻¹ * (R / (2 * r)) ^ d = C⁻¹ * R ^ d / (C * (2 * r) ^ d) by
    rw [div_pow]; field_simp [hC.ne', hr.ne'], div_le_iff₀ (by positivity),
    ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (hE.lower_bound hx₀ hR hR_diam).trans ((measure_mono fun z hz ↦ ?_).trans
    ((measure_biUnion_finset_le S fun p ↦ E ∩ ball p r).trans (Finset.sum_le_sum fun p _ ↦ ?_)))
  · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hcov ⟨hz.1, ball_subset_closedBall hz.2⟩)
    exact mem_iUnion₂.mpr ⟨p, hp, hz.1, hzp⟩
  · rcases (E ∩ ball p r).eq_empty_or_nonempty with he | ⟨y, hyE, hyp⟩
    · simp [he]
    · have hsub : E ∩ ball p r ⊆ E ∩ ball y (2 * r) := fun z ⟨hzE, hzp⟩ ↦
        ⟨hzE, by rw [mem_ball] at hzp hyp ⊢; linarith [dist_triangle_right z y p]⟩
      exact (measure_mono hsub).trans (hE.upper_bound hyE (by positivity) h2r_diam)

private lemma lp_norm_lt {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} {a : ℝ}
    (ha : 0 < a) (hx : ∀ i, ‖x i‖ ≤ a) : ‖x‖ < ((k : ℝ) + 1) * a := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ i : Fin k, ‖x i‖ ^ 2 ≤ (k : ℝ) * a ^ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ a ^ 2) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq (by simp)
  nlinarith [sq_pos_of_pos ha]

private lemma not_le_of_pow_lt {a b : ℕ} {B N : ℝ} (hN : 1 ≤ N)
    (hab : a < b) (hB : B < N) (hle : N ^ b ≤ B * N ^ a) : False := by
  have h1 : N ^ (a + 1) ≤ N ^ b := pow_le_pow_right₀ hN hab
  nlinarith [pow_pos (by linarith : 0 < N) a, pow_succ' N a]

/-- Global reflection symmetry and $d$-regular packing/covering force $F$ to be a $d$-subspace. -/
theorem exists_submodule_eq_of_reflectionSymmetric {d : ℕ} {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) {F : Set (EuclideanSpace ℝ (Fin m))}
    (hF_closed : IsClosed F) (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ F)
    (hsym : ∀ x ∈ F, ∀ y ∈ F, (2 : ℝ) • x - y ∈ F)
    (hpack : ∀ R r : ℝ, 0 < r → r ≤ R →
      ∀ S : Finset (EuclideanSpace ℝ (Fin m)),
        (∀ s ∈ S, s ∈ F ∧ s ∈ Metric.ball 0 R) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → r ≤ dist s₁ s₂) →
        (S.card : ℝ) ≤ C₁ * (R / r) ^ d)
    (hcov : ∀ R r : ℝ, 0 < r → 4 * r ≤ R →
      ∀ S : Finset (EuclideanSpace ℝ (Fin m)),
        F ∩ Metric.closedBall 0 R ⊆ ⋃ p ∈ S, Metric.ball p r →
        c₁ * (R / r) ^ d ≤ (S.card : ℝ)) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
      Module.finrank ℝ V = d ∧ (V : Set (EuclideanSpace ℝ (Fin m))) = F := by
  classical
  have hneg : ∀ x ∈ F, -x ∈ F := fun x hx ↦ by simpa using hsym 0 h0 x hx
  let G : AddSubgroup (EuclideanSpace ℝ (Fin m)) := {
    carrier := {v | ∀ x ∈ F, x + v ∈ F}
    zero_mem' := fun x hx ↦ by simpa using hx
    add_mem' := fun hu hv x hx ↦ by rw [← add_assoc]; exact hv _ (hu x hx)
    neg_mem' := fun hv x hx ↦ by simpa [add_comm] using hneg _ (hv _ (hneg x hx))
  }
  have hGc : IsClosed (G : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [show (G : Set _) = ⋂ x ∈ F, (x + ·) ⁻¹' F by ext; simp [G]]
    exact isClosed_biInter fun _ _ ↦ hF_closed.preimage (continuous_const.add continuous_id)
  have hGF : (G : Set _) ⊆ F := fun _ hv ↦ by simpa using hv 0 h0
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := {
    carrier := {v | ∀ t : ℝ, t • v ∈ G}
    zero_mem' := fun _ ↦ by simp
    add_mem' := fun hu hv t ↦ by rw [smul_add]; exact G.add_mem (hu t) (hv t)
    smul_mem' := fun c _ hv t ↦ by rw [smul_smul]; exact hv (t * c)
  }
  have hVG : ∀ {v}, v ∈ V → v ∈ G := fun hv ↦ by simpa using hv 1
  obtain ⟨ρ, hρp, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ g ∈ G, g ∈ Vᗮ → ‖g‖ < ρ → g = 0 := by
    by_contra hnd; push Not at hnd
    choose g hgG hgO hgN hg0 using fun n : ℕ ↦ hnd ((n : ℝ) + 1)⁻¹ (by positivity)
    let u n := ‖g n‖⁻¹ • g n
    obtain ⟨u₀, hu₀s, φ, hφm, hφt⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
      ).tendsto_subseq (x := u) fun n ↦ by simp [u, norm_smul, hg0 n]
    have hu₀O : u₀ ∈ Vᗮ := (Submodule.isClosed_of_finiteDimensional Vᗮ).mem_of_tendsto hφt
      (Eventually.of_forall fun n ↦ Vᗮ.smul_mem _ (hgO (φ n)))
    have hu₀V : u₀ ∈ V := fun t ↦ by
      have hgp n : 0 < ‖g (φ n)‖ := norm_pos_iff.mpr (hg0 (φ n))
      have hc : Tendsto (fun n ↦ (⌊t / ‖g (φ n)‖⌋ : ℝ) * ‖g (φ n)‖) atTop (𝓝 t) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (by
          simpa using tendsto_const_nhds.sub (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ (hgN (φ n)).le) (tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop.comp hφm.tendsto_atTop).atTop_add tendsto_const_nhds))))
          tendsto_const_nhds
          (fun n ↦ by linarith [(div_lt_iff₀ (hgp n)).mp (Int.lt_floor_add_one (t / ‖g (φ n)‖))])
          (fun n ↦ (le_div_iff₀ (hgp n)).mp (Int.floor_le _))
      refine hGc.mem_of_tendsto (hc.smul hφt) (Eventually.of_forall fun n ↦ ?_)
      simpa [u, smul_smul, mul_assoc, mul_inv_cancel₀ (hgp n).ne', Int.cast_smul_eq_zsmul] using
        G.zsmul_mem (hgG (φ n)) ⌊t / ‖g (φ n)‖⌋
    simp [inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hu₀V hu₀O)] at hu₀s
  have hproj : ∀ a ∈ F, let h := Vᗮ.starProjection ((2 : ℝ) • a)
      h ∈ G ∧ (h = 0 → a ∈ V) ∧ ‖h‖ ≤ 2 * ‖a‖ := fun a haF ↦ by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := V) ((2 : ℝ) • a)
    refine ⟨?_, fun h0 ↦ ?_, ?_⟩
    · rw [eq_sub_of_add_eq' hsum]
      exact G.sub_mem (fun x hx ↦ by simpa [add_comm] using hsym a haF (-x) (hneg x hx))
        (hVG (V.starProjection_apply_mem _))
    · have hgV : (2 : ℝ) • a ∈ V := by rw [← hsum, h0, add_zero]; exact V.starProjection_apply_mem _
      simpa [smul_smul] using V.smul_mem (2 : ℝ)⁻¹ hgV
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection ((2 : ℝ) • a) V
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hpyth
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hpyth.symm
  let k := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  have hk_not_lt : ¬ k < d := fun hlt ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * ((k : ℝ) + 1)) (3 ^ k * ((k : ℝ) + 1) ^ d / c₁))
    have hN4 : 4 * ((k : ℝ) + 1) < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hNp : 0 < N := by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < N)
    let δ := ρ / 4 / N
    have hδ : 0 < δ := by positivity
    let q (f : Fin k → Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun i ↦ ((f i : ℝ) - N) * δ
    let pt f : EuclideanSpace ℝ (Fin m) := b.repr.symm (q f)
    have hlo := hcov (ρ / 4) (((k : ℝ) + 1) * δ) (by positivity) (by
      dsimp [δ]; rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith)
      (Finset.univ.image pt) (fun v ⟨hvF, hvb⟩ ↦ by
        rcases hproj v hvF with ⟨hG, hV, hn⟩
        have hvV : v ∈ V := hV (hρ _ hG (Vᗮ.starProjection_apply_mem _)
          (by linarith [mem_closedBall_zero_iff.mp hvb]))
        let c := b.repr ⟨v, hvV⟩
        have hbd i := abs_le.mp (show |c i / δ| ≤ N by
          rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ,
            show (N : ℝ) * δ = ρ / 4 by dsimp [δ]; rw [mul_div_cancel₀ _ (by positivity)]]
          exact (PiLp.norm_apply_le c i).trans (by simpa [c, mem_closedBall] using hvb))
        let f : Fin k → Fin (2 * N + 1) := fun i ↦
          ⟨⌊c i / δ + N⌋₊, (Nat.floor_lt (by linarith [hbd i])).mpr
            (by push_cast; linarith [hbd i])⟩
        refine mem_iUnion₂.mpr ⟨pt f, by simp, ?_⟩
        rw [mem_ball, dist_eq_norm,
          show v - pt f = (b.repr.symm (c - q f) : _) by simp [pt, c],
          Submodule.norm_coe, b.repr.symm.norm_map]
        refine lp_norm_lt hδ fun i ↦ ?_
        have h1 := Nat.floor_le (by linarith [hbd i] : 0 ≤ c i / δ + N)
        have h2 := Nat.lt_floor_add_one (c i / δ + N)
        have h3 := div_mul_cancel₀ (c i) hδ.ne'
        change |c i - ((⌊c i / δ + N⌋₊ : ℝ) - N) * δ| ≤ δ
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    rw [show ρ / 4 / (((k : ℝ) + 1) * δ) = N / ((k : ℝ) + 1) by dsimp [δ]; field_simp, div_pow,
      mul_div_assoc', div_le_iff₀ (by positivity)] at hlo
    have hSc : ((Finset.univ.image pt).card : ℝ) ≤ 3 ^ k * (N : ℝ) ^ k := by
      rw [← mul_pow]
      exact_mod_cast ((Finset.card_image_le (f := pt)).trans_eq (by simp)).trans
        (Nat.pow_le_pow_left (show 2 * N + 1 ≤ 3 * N by omega) k)
    exact not_le_of_pow_lt (Nat.one_le_cast.mpr hNp) hlt
      (lt_of_le_of_lt (le_max_right _ _) hN) (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) d])
  have hpack_bound : ∀ {h : EuclideanSpace ℝ (Fin m)}, h ∈ G → h ∈ Vᗮ →
      ∀ {r : ℝ}, 0 < r → ∀ {M : ℕ}, 0 < M → ∀ J : ℕ, J ≤ 1 ∨ r ≤ ‖h‖ →
        (M : ℝ) ^ k * J ≤ C₁ * ((((k : ℝ) + 1) * (r * M) + J * ‖h‖) / r) ^ d := by
    intro h hhG hhO r hr M hM J hJ
    let q (f : Fin k → Fin M) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ r * (f i : ℝ)
    let pt (p : (Fin k → Fin M) × Fin J) : EuclideanSpace ℝ (Fin m) :=
      (b.repr.symm (q p.1) : _) + (p.2 : ℝ) • h
    have hfin : ∀ {N : ℕ} {a b : Fin N}, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - b| := fun hab ↦ by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hab)))
    have hsep : ∀ p₁ p₂, p₁ ≠ p₂ → r ≤ dist (pt p₁) (pt p₂) := fun p₁ p₂ hne ↦ by
      rw [dist_eq_norm]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [show pt p₁ - pt p₂ = (b.repr.symm (q p₁.1 - q p₂.1) : _) + ((p₁.2 : ℝ) - p₂.2) • h by
        simp [pt, sub_smul]; abel, norm_add_sq_real, inner_smul_right,
        Submodule.inner_right_of_mem_orthogonal (b.repr.symm _).2 hhO, mul_zero, mul_zero, add_zero,
        Submodule.norm_coe, b.repr.symm.norm_map]
      by_cases hj : p₁.2 = p₂.2
      · obtain ⟨i, hi⟩ : ∃ i, p₁.1 i ≠ p₂.1 i :=
          not_forall.mp fun hall ↦ hne (Prod.ext (funext hall) hj)
        have h1 : r ≤ ‖q p₁.1 - q p₂.1‖ := le_trans (by
          change r ≤ |r * (p₁.1 i : ℝ) - r * (p₂.1 i : ℝ)|
          rw [← mul_sub, abs_mul, abs_of_pos hr]; nlinarith [hfin hi]) (PiLp.norm_apply_le _ i)
        exact le_add_of_le_of_nonneg (by nlinarith) (sq_nonneg _)
      · have hrh := hJ.resolve_left fun h1 ↦
          hj (Fin.ext (by have := p₁.2.isLt; have := p₂.2.isLt; omega))
        have h1 : r ≤ ‖((p₁.2 : ℝ) - p₂.2) • h‖ := by
          rw [norm_smul, Real.norm_eq_abs]; nlinarith [hfin hj]
        exact le_add_of_nonneg_of_le (sq_nonneg _) (by nlinarith)
    have hinj : Function.Injective pt := fun p₁ p₂ heq ↦ by
      by_contra hne; have := hsep p₁ p₂ hne; rw [heq, dist_self] at this; linarith
    have hR : r ≤ ((k : ℝ) + 1) * (r * M) + J * ‖h‖ := by
      have h1 : r ≤ r * M := le_mul_of_one_le_right hr.le (Nat.one_le_cast.mpr hM)
      linarith [show 0 ≤ (k : ℝ) * (r * M) + J * ‖h‖ by positivity]
    have hup := hpack _ r hr hR (Finset.univ.image pt) (fun v hv ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨hGF (G.add_mem (hVG (b.repr.symm _).2)
        (by rw [Nat.cast_smul_eq_nsmul]; exact G.nsmul_mem hhG _)), ?_⟩
      rw [mem_ball, dist_zero_right]
      refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ?_ ?_)
      · rw [Submodule.norm_coe, b.repr.symm.norm_map]
        refine lp_norm_lt (by positivity) fun i ↦ ?_
        dsimp [q]; rw [abs_of_nonneg (by positivity)]
        gcongr; exact_mod_cast (p.1 i).isLt.le
      · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        gcongr; exact_mod_cast p.2.isLt.le) (by
      rintro _ h₁ _ h₂ hne
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp h₂
      exact hsep p₁ p₂ (ne_of_apply_ne pt hne))
    simpa [Finset.card_image_of_injective _ hinj] using hup
  have hk_not_gt : ¬ d < k := fun hgt ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt (C₁ * ((k : ℝ) + 1) ^ d)
    have hMp : 0 < M := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < _).trans hM)
    exact not_le_of_pow_lt (Nat.one_le_cast.mpr hMp) hgt hM (by
      simpa [mul_pow, mul_assoc] using
        hpack_bound G.zero_mem Vᗮ.zero_mem zero_lt_one hMp 1 (Or.inl le_rfl))
  have hk_eq : Module.finrank ℝ V = d := by omega
  have hFV : F ⊆ (V : Set _) := fun w hwF ↦ by
    by_contra hwV
    rcases hproj w hwF with ⟨hhG, hhV, _⟩
    have hhp : 0 < ‖Vᗮ.starProjection ((2 : ℝ) • w)‖ := norm_pos_iff.mpr fun h0 ↦ hwV (hhV h0)
    obtain ⟨M, hM⟩ := exists_nat_gt (C₁ * ((d : ℝ) + 2) ^ d)
    have hMp : 0 < M := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < _).trans hM)
    have hup := hpack_bound hhG (Vᗮ.starProjection_apply_mem _) hhp hMp M (Or.inr le_rfl)
    rw [show (k : ℕ) = d from hk_eq, show (((d : ℝ) + 1) * (‖_‖ * M) + M * ‖_‖) / ‖_‖ =
      ((d : ℝ) + 2) * M by field_simp [hhp.ne']; ring, mul_pow] at hup
    exact not_le_of_pow_lt (Nat.one_le_cast.mpr hMp) (Nat.lt_succ_self d) hM
      (by rw [pow_succ]; linarith)
  exact ⟨V, hk_eq, Subset.antisymm (fun _ hv ↦ hGF (hVG hv)) hFV⟩

end MeasureTheory
