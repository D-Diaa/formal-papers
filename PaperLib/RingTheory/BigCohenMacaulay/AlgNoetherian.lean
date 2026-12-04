module

public import PaperLib.RingTheory.BigCohenMacaulay.AlgWeierstrass

/-!
# Noetherian Property of Algebraic Power Series

Using `AlgWeierstrass.weierstrassDiv_algPowSer`, we prove by induction on `d` that
`AlgPowSer k d` is a Noetherian ring whenever `CharZero k`.
-/

@[expose] public section

namespace BigCohenMacaulay

section Noetherian

/-- `AlgPowSer k d` is a Noetherian ring when `CharZero k`. -/
theorem isNoetherianRing_algPowSer (k : Type*) [Field k] [CharZero k] :
    ∀ d : ℕ, IsNoetherianRing (AlgPowSer k d)
  | 0 => by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hbot : I = ⊥
    · rw [hbot]; exact Submodule.fg_bot
    · obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hau : IsUnit a := by
        rw [← IsLocalRing.notMem_maximalIdeal, maximalIdeal_algPowSer_eq_span_X k 0,
          Ideal.span_eq_bot.mpr (by rintro _ ⟨i, rfl⟩; exact Fin.elim0 i), Ideal.mem_bot]
        exact ha0
      have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I haI hau
      rw [htop]
      exact ⟨{1}, by simp⟩
  | d + 1 => by
    classical
    have _ : IsNoetherianRing (AlgPowSer k d) := isNoetherianRing_algPowSer k d
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hbot : I = ⊥
    · rw [hbot]; exact Submodule.fg_bot
    obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hg_ps0 : (g : MvPowerSeries (Fin (d + 1)) k) ≠ 0 :=
      fun h0 ↦ hg0 (Subtype.ext h0)
    have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    obtain ⟨c, m, hm⟩ :=
      exists_shear_constantCoeff_finSuccEquiv_ne_zero (k := k) (d := d) hg_ps0
    let e := algShear k d c
    let g' := e g
    let I' := I.map e.toRingHom
    have hg'I' : g' ∈ I' := Ideal.mem_map_of_mem e.toRingHom hgI
    have hg'_reg : (MvPowerSeries.finSuccEquiv k d
        (g' : MvPowerSeries (Fin (d + 1)) k)).map
          (IsLocalRing.residue (MvPowerSeries (Fin d) k)) ≠ 0 := by
      intro h0
      have hcm := congrArg (PowerSeries.coeff m) h0
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
        MvPowerSeries.mem_maximalIdeal_iff_constantCoeff] at hcm
      exact hcm (Ne.isUnit (by
        dsimp only [g', e]
        rw [coe_algShear]
        exact hm))
    let n : ℕ := ((MvPowerSeries.finSuccEquiv k d
      (g' : MvPowerSeries (Fin (d + 1)) k)).map
        (IsLocalRing.residue (MvPowerSeries (Fin d) k))).order.toNat
    let Q := AlgPowSer k (d + 1) ⧸ Ideal.span {g'}
    let _ : Algebra (AlgPowSer k d) (AlgPowSer k (d + 1)) := (algShift k d).toAlgebra
    let _ : Algebra (AlgPowSer k d) Q :=
      Algebra.compHom Q (algShift k d)
    have hQ_fin : Module.Finite (AlgPowSer k d) Q := by
      rw [Module.finite_def]
      refine ⟨(Finset.range n).image
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {g'}) (algX k (d + 1) 0 ^ i)), ?_⟩
      rw [eq_top_iff]
      intro q _
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨qf, r, hr_deg, hf_eq⟩ := weierstrassDiv_algPowSer f g' hg'_reg
      have hmk_eq : Ideal.Quotient.mk (Ideal.span {g'}) f =
          Ideal.Quotient.mk (Ideal.span {g'}) (evalX0Alg k d r) := by
        rw [hf_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr ⟨qf, rfl⟩), zero_add]
      rw [hmk_eq]
      have hr_nat : ∀ i ∈ r.support, i < n := fun i hi ↦ by
        have hi0 : r.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
        have hr0 : r ≠ 0 := fun h0 ↦ hi0 (by simp [h0])
        have hle : i ≤ r.natDegree := Polynomial.le_natDegree_of_ne_zero hi0
        have hlt : (r.natDegree : WithBot ℕ) < n := by
          rwa [← Polynomial.degree_eq_natDegree hr0]
        exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mp hlt)
      have heval_sum : evalX0Alg k d r = ∑ i ∈ r.support,
          algShift k d (r.coeff i) * (algX k (d + 1) 0) ^ i :=
        evalX0Alg_eq_sum r
      rw [heval_sum, map_sum]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [map_mul]
      have hsmul : Ideal.Quotient.mk (Ideal.span {g'}) (algShift k d (r.coeff i)) *
          Ideal.Quotient.mk (Ideal.span {g'}) (algX k (d + 1) 0 ^ i) =
          r.coeff i • Ideal.Quotient.mk (Ideal.span {g'}) (algX k (d + 1) 0 ^ i) := by
        rw [Algebra.smul_def]
        rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hr_nat i hi), rfl⟩))
    have _ : IsNoetherian (AlgPowSer k d) Q := inferInstance
    let mkQ : AlgPowSer k (d + 1) →ₗ[AlgPowSer k d] Q :=
      (Ideal.Quotient.mkₐ (AlgPowSer k d) (Ideal.span {g'})).toLinearMap
    let I'_sub : Submodule (AlgPowSer k d) (AlgPowSer k (d + 1)) :=
      I'.restrictScalars (AlgPowSer k d)
    let I'_img : Submodule (AlgPowSer k d) Q := I'_sub.map mkQ
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian I'_img
    have hS_lift : ∀ s ∈ S, ∃ a ∈ I', mkQ a = s := by
      intro s hs
      have hs_mem : s ∈ I'_img := by rw [← hS]; exact Submodule.subset_span hs
      obtain ⟨a, ha, rfl⟩ := hs_mem
      exact ⟨a, ha, rfl⟩
    choose lift hlift_mem hlift_eq using fun s : S ↦ hS_lift s.1 s.2
    let T : Finset (AlgPowSer k (d + 1)) := insert g' (Finset.univ.image lift)
    have hI'_fg : I'.FG := by
      refine ⟨T, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hg'I'
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht'
          exact hlift_mem s
      · intro x hx
        have hmkx : mkQ x ∈ I'_img := ⟨x, hx, rfl⟩
        rw [← hS] at hmkx
        have hpre : ∀ y ∈ Submodule.span (AlgPowSer k d) (S : Set Q),
            ∃ t ∈ Ideal.span (T : Set (AlgPowSer k (d + 1))), mkQ t = y := by
          intro y hy
          refine Submodule.span_induction ?_ ⟨0, Ideal.zero_mem _, map_zero _⟩
            (fun _ _ _ _ ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩ ↦
              ⟨t₁ + t₂, Ideal.add_mem _ ht₁ ht₂, by rw [map_add, h1, h2]⟩)
            (fun c _ _ ⟨t, ht, h1⟩ ↦
              ⟨algShift k d c * t, Ideal.mul_mem_left _ _ ht, by
                have hsm : algShift k d c * t = c • t := rfl
                rw [hsm, map_smul, h1]⟩) hy
          intro s hs
          exact ⟨lift ⟨s, hs⟩, Ideal.subset_span (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hlift_eq ⟨s, hs⟩⟩
        obtain ⟨t, ht, hmt⟩ := hpre (mkQ x) hmkx
        have hsub : x - t ∈ Ideal.span {g'} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          have hx_mk : Ideal.Quotient.mk (Ideal.span {g'}) x = mkQ x := rfl
          have ht_mk : Ideal.Quotient.mk (Ideal.span {g'}) t = mkQ t := rfl
          rw [hx_mk, ht_mk, hmt, sub_self]
        have hsub_T : x - t ∈ Ideal.span (T : Set (AlgPowSer k (d + 1))) :=
          Ideal.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hsub
        have hadd : x = (x - t) + t := (sub_add_cancel x t).symm
        rw [hadd]
        exact Ideal.add_mem _ hsub_T ht
    have hI_eq : I = I'.map e.symm.toRingHom := by
      dsimp only [I']
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom = RingHom.id _ :=
        RingHom.ext fun x ↦ e.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    rw [hI_eq]
    exact hI'_fg.map _

end Noetherian

end BigCohenMacaulay
