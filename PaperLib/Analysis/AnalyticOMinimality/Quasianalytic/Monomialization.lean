/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.BlowupChart

/-!
# Local and Global Monomialization of Quasianalytic Functions

Completes the Bierstone–Milman / Rolin–Speissegger–Wilkie monomialization theorem for any
generalized quasianalytic class `C` with monomial division at the origin:

1. `monomialize_z_regular`: strong induction on the fiber-regularity order `d` combining the
   Tschirnhausen shift, simultaneous monomialization in `m` variables, toric comparability,
   signed power extraction, zero-fiber recentering, and `monomialize_chartAB_step`.
2. `localMonomialization`: induction on dimension `m` using the Noetherian fiber-ideal bound
   (`exists_noetherian_fiber_bound`) and `exists_noetherian_pullback_z_regular`.
3. `localMonomialization_fin`: simultaneous local monomialization of any finite family in `C m`
   (allowing identically-zero members).
4. `globalMonomialization_compact` and `globalMonomialization_subcube`: finite global
   monomialization covers over any compact `K ⊆ Real.unitCube m`, preserving `IsQuasianalyticMap`
   whenever `K` lies in the interior `(-1, 1)^m`.

## Main declarations

* `Real.IsQuasianalyticClass.monomialize_z_regular`
* `Real.IsQuasianalyticClass.localMonomialization`
* `Real.IsQuasianalyticClass.localMonomialization_fin`
* `Real.IsQuasianalyticClass.globalMonomialization_compact`
* `Real.IsQuasianalyticClass.globalMonomialization_subcube`

## Source correspondence

Corresponds to Theorem 2.5 (local and global monomialization) of Rolin–Speissegger–Wilkie (2003),
*J. Amer. Math. Soc.* 16(4), 751–777.
-/

@[expose] public section

namespace Real

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-! ### 1. Local monomialization of `z`-regular functions -/

private lemma mapDomain_castSucc_last {m : ℕ} (η : Fin m →₀ ℕ) :
    (η.mapDomain Fin.castSucc) (Fin.last m) = 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j).symm

private lemma equivFunOnFinite_symm_apply {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    (Finsupp.equivFunOnFinite.symm f) i = f i := rfl

private lemma prod_mapDomain_castSucc_add_last {m : ℕ} (β : Fin m →₀ ℕ) (d : ℕ)
    (w : Fin (m + 1) → ℝ) :
    (∏ j : Fin (m + 1),
        (w j) ^ ((β.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) d) j)) =
      (∏ j : Fin m, (w j.castSucc) ^ (β j)) * (w (Fin.last m)) ^ d := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
      Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, mapDomain_castSucc_last, zero_add]

private lemma zero_eq_snoc_zero (m : ℕ) :
    (0 : Fin (m + 1) → ℝ) = Fin.snoc (0 : Fin m → ℝ) 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma snoc_init_isQuasianalyticMap (hC : IsQuasianalyticClass C) {m : ℕ}
    {ψ : (Fin m → ℝ) → (Fin m → ℝ)} (hψ : IsQuasianalyticMap C ψ) :
    IsQuasianalyticMap C (fun w : Fin (m + 1) → ℝ ↦ Fin.snoc (ψ (Fin.init w)) (w (Fin.last m))) :=
  ⟨fun j ↦ Fin.lastCases
      (by simpa using hC.proj (Fin.last m))
      (fun i ↦ by simpa [Fin.init_def, Function.comp_def] using hC.comp_coord (hψ.1 i) Fin.castSucc)
      j,
    fun w hw ↦ Real.mem_unitCube_iff.mpr fun j ↦ Fin.lastCases
      (by simpa using Real.mem_unitCube_iff.mp hw (Fin.last m))
      (fun i ↦ by
        simp only [Fin.snoc_castSucc]
        have hw_init : Fin.init w ∈ Real.unitCube m :=
          Real.mem_unitCube_iff.mpr fun k ↦ Real.mem_unitCube_iff.mp hw k.castSucc
        exact Real.mem_unitCube_iff.mp (hψ.2 _ hw_init) i)
      j⟩

/-- **Strong induction on the fiber-regularity order `d`.** Given single-function local
monomialization on `Fin m`, every product `(∏ j, w_j^{β j}) * g w` with `g ∈ C (m + 1)` and
`((∂_{last})^d g) 0 ≠ 0` admits a local monomialization at `0`. -/
theorem monomialize_z_regular (hC : IsQuasianalyticClass C) (hdiv : HasMonomialDivisionAtOrigin C)
    {m : ℕ}
    (hsingle : ∀ g ∈ C m, (∃ x ∈ Real.unitCube m, g x ≠ 0) → HasLocalMonomialization C g) :
    ∀ (d : ℕ) (β : Fin m →₀ ℕ) (g : (Fin (m + 1) → ℝ) → ℝ),
      g ∈ C (m + 1) → ((Real.partialDeriv (Fin.last m))^[d] g) 0 ≠ 0 →
      HasLocalMonomialization C (fun w ↦ (∏ j : Fin m, (w j.castSucc) ^ (β j)) * g w) := by
  classical
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih_d =>
    intro β g hg hgd
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · -- d = 0: g 0 ≠ 0 directly.
      refine hasLocalMonomialization_of_monomial_mul_ne_zero hC
        (β.mapDomain Fin.castSucc) hg hgd fun w _ ↦ ?_
      rw [prod_mapDomain_castSucc]
    · -- d ≥ 1: check if a strictly smaller order is already nonzero at 0.
      by_cases hlt : ∃ r < d, ((Real.partialDeriv (Fin.last m))^[r] g) 0 ≠ 0
      · obtain ⟨r, hr_lt, hgr⟩ := hlt
        exact ih_d r hr_lt β g hg hgr
      · push Not at hlt
        have hsub0 : ((Real.partialDeriv (Fin.last m))^[d - 1] g) 0 = 0 :=
          hlt (d - 1) (by omega)
        obtain ⟨s₀, T, hs₀_pos, _, hT_map, _, hT_init, hT_cov, hsub_zero, htop_ne⟩ :=
          tschirnhausen_shift hC hd_pos hg hsub0 hgd
        refine hasLocalMonomialization_of_comp_ball hC hT_map hT_cov ?_
        let g₁ : (Fin (m + 1) → ℝ) → ℝ := fun w ↦ g (T w)
        have hg₁ : g₁ ∈ C (m + 1) := hT_map.pullback hC hg
        -- Pull constant s₀^{∑ β} out of the monomial factor via hasLocalMonomialization_mul_unit.
        have hpull : ∀ w : Fin (m + 1) → ℝ,
            (∏ j : Fin m, (T w j.castSucc) ^ (β j)) * g (T w) =
              ((∏ j : Fin m, (w j.castSucc) ^ (β j)) * g₁ w) * s₀ ^ (∑ j : Fin m, β j) := by
          intro w
          have hT_j : ∀ j : Fin m, T w j.castSucc = s₀ * w j.castSucc := fun j ↦ by
            have := congrArg (fun f : Fin m → ℝ ↦ f j) (hT_init w)
            simpa [Fin.init_def] using this
          have hprod : (∏ j : Fin m, (T w j.castSucc) ^ (β j)) =
              s₀ ^ (∑ j : Fin m, β j) * ∏ j : Fin m, (w j.castSucc) ^ (β j) := by
            rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ by rw [hT_j j, mul_pow]
          rw [hprod]
          dsimp only [g₁]
          ring
        refine hasLocalMonomialization_of_eqOn (fun w _ ↦ (hpull w).symm)
          (hasLocalMonomialization_mul_unit hC ?_ (hC.const _ _)
            (fun _ _ ↦ pow_ne_zero _ (ne_of_gt hs₀_pos)))
        -- Tschirnhausen expansion of g₁ up to order d.
        obtain ⟨c, b, hc, hb, hc_eq, hb0_eq, hg₁_eq⟩ :=
          hC.exists_tschirnhausen_expansion hdiv d hg₁
        have hb0 : b 0 ≠ 0 := by
          rw [hb0_eq]
          exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))) htop_ne
        have hc_sub_zero : ∀ x ∈ Real.unitCube m, c ⟨d - 1, by omega⟩ x = 0 := fun x hx ↦ by
          rw [hc_eq ⟨d - 1, by omega⟩ x, hsub_zero x hx, mul_zero]
        let act : Finset (Fin d) :=
          Finset.univ.filter fun k ↦ ∃ x ∈ Real.unitCube m, c k x ≠ 0
        by_cases hact : act.Nonempty
        · -- Active coefficients exist; since c_{d - 1} ≡ 0, necessarily 2 ≤ d.
          have hsub_notMem : (⟨d - 1, by omega⟩ : Fin d) ∉ act := by
            simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
            push Not
            exact hc_sub_zero
          have hd2 : 2 ≤ d := by
            obtain ⟨k_act, hk_act⟩ := hact
            have hne : k_act ≠ ⟨d - 1, by omega⟩ := fun h ↦ hsub_notMem (h ▸ hk_act)
            have hval_ne : (k_act : ℕ) ≠ d - 1 := fun h ↦ hne (Fin.ext h)
            have hk_lt := k_act.isLt
            omega
          let eAct : Fin act.card ≃ {k : Fin d // k ∈ act} := act.equivFin.symm
          let Pβ : (Fin m → ℝ) → ℝ := fun x ↦ ∏ j : Fin m, (x j) ^ (β j)
          let fam : Fin (act.card + 1) → (Fin m → ℝ) → ℝ :=
            Fin.cons Pβ (fun a ↦ c (eAct a).1)
          have hfam_mem : ∀ sIdx, fam sIdx ∈ C m := fun sIdx ↦
            Fin.cases (by simpa [fam, Pβ] using hC.monomial β)
              (fun a ↦ by simpa [fam] using hc (eAct a).1) sIdx
          have hfam_ne : ∀ sIdx, ∃ x ∈ Real.unitCube m, fam sIdx x ≠ 0 := fun sIdx ↦
            Fin.cases
              ⟨fun _ ↦ 1, Real.mem_unitCube_iff.mpr fun _ ↦ by norm_num, by simp [fam, Pβ]⟩
              (fun a ↦ by
                have ha := (Finset.mem_filter.mp (eAct a).2).2
                simpa [fam] using ha) sIdx
          obtain ⟨R₁, δ₁, Φ₁, γ₁, u₁, hδ₁, hΦ₁, hcov₁, hu₁, hu₁_ne, hmon₁⟩ :=
            localMonomialization_fin_of_single hC hdiv hsingle fam hfam_mem hfam_ne
          -- Weight for index a : Fin act.card is d! / (d - (eAct a).1).
          let wt : Fin act.card → ℕ := fun a ↦ d.factorial / (d - ((eAct a).1 : ℕ))
          have hwt_mul : ∀ a : Fin act.card, (d - ((eAct a).1 : ℕ)) * wt a = d.factorial := by
            intro a
            have hlt := (eAct a).1.isLt
            exact Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))
          have htor : ∀ r : Fin R₁,
              ∃ (S : ℕ) (ψ₂ : Fin S → (Fin m → ℝ) → (Fin m → ℝ))
                (L₂ : Fin S → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
                (∀ l, IsQuasianalyticMap C (ψ₂ l)) ∧ (∀ l, ψ₂ l 0 = 0) ∧
                (∀ l {η₁ η₂}, η₁ ≤ η₂ → L₂ l η₁ ≤ L₂ l η₂) ∧
                (∀ l (η : Fin m →₀ ℕ) x,
                  ∏ i : Fin m, (ψ₂ l x i) ^ (η i) = ∏ i : Fin m, (x i) ^ (L₂ l η i)) ∧
                (∀ x ∈ Real.unitCube m, ∃ l, ∃ y ∈ Real.unitCube m, ψ₂ l y = x) ∧
                (∀ l (a b : Fin act.card),
                  L₂ l (wt a • γ₁ r a.succ) ≤ L₂ l (wt b • γ₁ r b.succ) ∨
                  L₂ l (wt b • γ₁ r b.succ) ≤ L₂ l (wt a • γ₁ r a.succ)) := fun r ↦
            hC.exists_toric_cover_fin act.card (fun a ↦ wt a • γ₁ r a.succ)
          choose S ψ₂ L₂ hψ₂ _ _ hprod₂ hcov₂ hcmp₂ using htor
          let Idx := Σ (r : Fin R₁) (l : Fin (S r)), (Fin m → Bool)
          let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
          let ψ_all : Fin (Fintype.card Idx) → (Fin m → ℝ) → (Fin m → ℝ) := fun t y ↦
            Φ₁ (eIdx t).1 (ψ₂ (eIdx t).1 (eIdx t).2.1 (powerSignMap d.factorial (eIdx t).2.2 y))
          have hψ_all_map : ∀ t, IsQuasianalyticMap C (ψ_all t) := fun t ↦
            (hΦ₁ (eIdx t).1).comp hC
              ((hψ₂ (eIdx t).1 (eIdx t).2.1).comp hC (isQuasianalyticMap_powerSignMap hC _ _))
          have hψ_all_cov : Metric.ball (0 : Fin m → ℝ) δ₁ ⊆
              ⋃ t : Fin (Fintype.card Idx), ψ_all t '' Real.unitCube m := by
            intro x hx
            rcases Set.mem_iUnion.mp (hcov₁ hx) with ⟨r, z₁, hz₁, hz₁x⟩
            obtain ⟨l, z₂, hz₂, hz₂z₁⟩ := hcov₂ r z₁ hz₁
            obtain ⟨σ, y, hy, hyz₂⟩ := powerSignMap_cover (Nat.factorial_pos d) hz₂
            refine Set.mem_iUnion.mpr ⟨eIdx.symm ⟨r, l, σ⟩, y, hy, ?_⟩
            dsimp only [ψ_all]
            generalize h : eIdx (eIdx.symm ⟨r, l, σ⟩) = p
            rw [eIdx.apply_symm_apply] at h
            subst h
            rw [hyz₂, hz₂z₁, hz₁x]
          -- Apply zero-fiber recentering on the first m coordinates.
          refine hasLocalMonomialization_of_fiber_zero_init hC ψ_all hψ_all_map hδ₁ hψ_all_cov ?_
          intro t a₀ ha₀ hψa₀
          let r := (eIdx t).1
          let l := (eIdx t).2.1
          let σ := (eIdx t).2.2
          let γ_all : Fin (act.card + 1) → (Fin m →₀ ℕ) :=
            fun sIdx ↦ d.factorial • L₂ r l (γ₁ r sIdx)
          let u_all : Fin (act.card + 1) → (Fin m → ℝ) → ℝ := fun sIdx y ↦
            (∏ i : Fin m, (if σ i then (1 : ℝ) else -1) ^ (L₂ r l (γ₁ r sIdx) i)) *
              u₁ r sIdx (ψ₂ r l (powerSignMap d.factorial σ y))
          have hu_all_mem : ∀ sIdx, u_all sIdx ∈ C m := fun sIdx ↦
            hC.smul _ (((hψ₂ r l).comp hC (isQuasianalyticMap_powerSignMap hC _ _)).pullback
              hC (hu₁ r sIdx))
          have hu_all_ne : ∀ sIdx, ∀ y ∈ Real.unitCube m, u_all sIdx y ≠ 0 := fun sIdx y hy ↦
            mul_ne_zero (powerSignMap_sign_ne_zero σ _)
              (hu₁_ne r sIdx _ ((hψ₂ r l).2 _ ((isQuasianalyticMap_powerSignMap hC _ _).2 y hy)))
          have hmon_all : ∀ sIdx, ∀ y ∈ Real.unitCube m,
              fam sIdx (ψ_all t y) = (∏ i : Fin m, (y i) ^ (γ_all sIdx i)) * u_all sIdx y := by
            intro sIdx y hy
            have hz₁ : ψ₂ r l (powerSignMap d.factorial σ y) ∈ Real.unitCube m :=
              (hψ₂ r l).2 _ ((isQuasianalyticMap_powerSignMap hC _ _).2 y hy)
            dsimp only [ψ_all, γ_all, u_all]
            change fam sIdx (Φ₁ r (ψ₂ r l (powerSignMap d.factorial σ y))) = _
            rw [hmon₁ r sIdx _ hz₁, hprod₂ r l (γ₁ r sIdx), prod_pow_powerSignMap]
            ring
          obtain ⟨ε, v, hε_pos, _, hψ_a_map, hψ_a0, hv_mem, hv_ne, hmon_a⟩ :=
            exists_translate_scale_map_zero hC (hψ_all_map t) ha₀ hψa₀ fam hfam_mem γ_all u_all
              hu_all_mem hu_all_ne hmon_all
          let ψ_a : (Fin m → ℝ) → (Fin m → ℝ) := fun w ↦ ψ_all t (a₀ + ε • w)
          have hψ_a0' : ψ_a 0 = 0 := hψ_a0
          refine ⟨ε, hε_pos, hψ_a_map, ?_⟩
          let γ_red : Fin (act.card + 1) → (Fin m →₀ ℕ) := fun sIdx ↦
            Finsupp.equivFunOnFinite.symm fun i ↦ if a₀ i = 0 then γ_all sIdx i else 0
          let M : Fin act.card → (Fin m →₀ ℕ) := fun a ↦
            Finsupp.equivFunOnFinite.symm fun i ↦
              if a₀ i = 0 then (wt a • L₂ r l (γ₁ r a.succ)) i else 0
          have hM_tot : ∀ a b : Fin act.card, M a ≤ M b ∨ M b ≤ M a := fun a b ↦ by
            have hcmp := hcmp₂ r l a b
            rw [map_nsmul, map_nsmul] at hcmp
            rcases hcmp with hle | hle
            · left; intro i; simp only [M, equivFunOnFinite_symm_apply]
              split_ifs
              · exact hle i
              · exact le_rfl
            · right; intro i; simp only [M, equivFunOnFinite_symm_apply]
              split_ifs
              · exact hle i
              · exact le_rfl
          have hM_mul : ∀ a : Fin act.card,
              (d - ((eAct a).1 : ℕ)) • M a = γ_red a.succ := fun a ↦ by
            ext i
            simp only [M, γ_red, γ_all, Finsupp.smul_apply, smul_eq_mul,
              equivFunOnFinite_symm_apply]
            split_ifs
            · rw [← mul_assoc, hwt_mul a]
            · simp
          obtain ⟨a_min, ha_min⟩ := exists_min_of_total_le (Finset.card_pos.mpr hact) M hM_tot
          let α₃ : Fin m →₀ ℕ := M a_min
          let k₀ : Fin d := (eAct a_min).1
          -- Factor out the nonvanishing unit v 0 (Fin.init w).
          let G : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
            g₁ (Fin.snoc (ψ_a (Fin.init w)) (w (Fin.last m)))
          have hsnoc_map := snoc_init_isQuasianalyticMap hC hψ_a_map
          have hG_mem : G ∈ C (m + 1) := hsnoc_map.pullback hC hg₁
          have hfac_eq : ∀ w ∈ Real.unitCube (m + 1),
              (∏ j : Fin m,
                (Fin.snoc (α := fun _ ↦ ℝ) (ψ_a (Fin.init w)) (w (Fin.last m)) j.castSucc) ^
                  (β j)) *
                g₁ (Fin.snoc (ψ_a (Fin.init w)) (w (Fin.last m))) =
              ((∏ j : Fin m, (w j.castSucc) ^ (γ_red 0 j)) * G w) * v 0 (Fin.init w) := by
            intro w hw
            have hw_init : Fin.init w ∈ Real.unitCube m :=
              Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hw i.castSucc
            have hP := hmon_a 0 (Fin.init w) hw_init
            simp only [fam, Fin.cons_zero, Pβ] at hP
            simp only [Fin.snoc_castSucc, G]
            rw [hP]
            have hprod_eq : (∏ i : Fin m, (Fin.init w i) ^ (if a₀ i = 0 then γ_all 0 i else 0)) =
                ∏ j : Fin m, (w j.castSucc) ^ (γ_red 0 j) :=
              Finset.prod_congr rfl fun j _ ↦ by
                simp only [γ_red, equivFunOnFinite_symm_apply, Fin.init_def]
            rw [hprod_eq]
            ring
          refine hasLocalMonomialization_of_eqOn (fun w hw ↦ (hfac_eq w hw).symm)
            (hasLocalMonomialization_mul_unit hC ?_
              (hC.comp_coord (hv_mem 0) Fin.castSucc)
              (fun w hw ↦ hv_ne 0 (Fin.init w)
                (Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hw i.castSucc)))
          by_cases hα₃ : α₃ = 0
          · -- α₃ = 0: outer IH on k₀ < d!
            have hγ_min0 : γ_red a_min.succ = 0 := by
              rw [← hM_mul a_min]
              change (d - ((eAct a_min).1 : ℕ)) • α₃ = 0
              rw [hα₃, smul_zero]
            have hck₀_ne : c k₀ 0 ≠ 0 := by
              have h0 := hmon_a a_min.succ 0 (zero_mem_unitCube m)
              have h0' : c k₀ (ψ_a 0) =
                  (∏ i : Fin m, (0 : ℝ) ^ (γ_red a_min.succ i)) * v a_min.succ 0 := by
                simpa [fam, k₀, γ_red, ψ_a] using h0
              rw [hψ_a0', hγ_min0] at h0'
              simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
                one_mul] at h0'
              rw [h0']
              exact hv_ne a_min.succ 0 (zero_mem_unitCube m)
            have hG_der : ((Real.partialDeriv (Fin.last m))^[k₀] G) 0 ≠ 0 := by
              rw [zero_eq_snoc_zero m]
              have hder := iterate_partialDeriv_last_affine g₁ ψ_a (fun _ ↦ 0) 1 (k₀ : ℕ) 0 0
              have hG_eq_aff : G = fun w ↦ g₁ (Fin.snoc (ψ_a (Fin.init w))
                  ((fun _ ↦ (0 : ℝ)) (Fin.init w) + 1 * w (Fin.last m))) := by
                ext w; simp [G]
              rw [hG_eq_aff, hder, one_pow, one_mul, hψ_a0', mul_zero, add_zero]
              intro hzero
              have := hc_eq k₀ 0
              rw [hzero, mul_zero] at this
              exact hck₀_ne this
            exact ih_d k₀ k₀.isLt (γ_red 0) G hG_mem hG_der
          · -- α₃ ≠ 0: apply monomialize_chartAB_step!
            let b_a : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
              b (Fin.snoc (ψ_a (Fin.init w)) (w (Fin.last m)))
            have hb_a_mem : b_a ∈ C (m + 1) := hsnoc_map.pullback hC hb
            have hb_a0 : b_a 0 ≠ 0 := by
              have harg : Fin.snoc (α := fun _ ↦ ℝ) (ψ_a (Fin.init (0 : Fin (m + 1) → ℝ)))
                  ((0 : Fin (m + 1) → ℝ) (Fin.last m)) = 0 := by
                have hinit0 : Fin.init (0 : Fin (m + 1) → ℝ) = 0 := rfl
                rw [hinit0, hψ_a0', Pi.zero_apply, ← zero_eq_snoc_zero m]
              dsimp only [b_a]
              rw [harg]
              exact hb0
            let Γ : Fin d → (Fin m →₀ ℕ) := fun k ↦
              if hk : k ∈ act then γ_red (eAct.symm ⟨k, hk⟩).succ else (d - (k : ℕ)) • α₃
            let V : Fin d → (Fin m → ℝ) → ℝ := fun k ↦
              if hk : k ∈ act then v (eAct.symm ⟨k, hk⟩).succ else fun _ ↦ 0
            have hV_mem : ∀ k, V k ∈ C m := fun k ↦ by
              dsimp only [V]; split_ifs
              · exact hv_mem _
              · exact hC.const m 0
            have hV_sub : V ⟨d - 1, by omega⟩ 0 = 0 := by
              simp only [V, hsub_notMem, ↓reduceDIte]
            have hΓ_le : ∀ k : Fin d, (d - (k : ℕ)) • α₃ ≤ Γ k := fun k ↦ by
              dsimp only [Γ]
              split_ifs with hk
              · let a := eAct.symm ⟨k, hk⟩
                have ha_k : (eAct a).1 = k := congrArg Subtype.val (eAct.apply_symm_apply ⟨k, hk⟩)
                have hmul_a := hM_mul a
                rw [ha_k] at hmul_a
                change (d - (k : ℕ)) • α₃ ≤ γ_red a.succ
                rw [← hmul_a]
                exact smul_le_smul_of_nonneg_left (ha_min a) (Nat.zero_le _)
              · exact le_rfl
            have hk₀_spec : Γ k₀ = (d - (k₀ : ℕ)) • α₃ ∧ V k₀ 0 ≠ 0 := by
              have hk₀_mem : k₀ ∈ act := (eAct a_min).2
              have heq_symm : eAct.symm ⟨k₀, hk₀_mem⟩ = a_min := by
                have : (⟨k₀, hk₀_mem⟩ : {k : Fin d // k ∈ act}) = eAct a_min := rfl
                rw [this, eAct.symm_apply_apply]
              refine ⟨?_, ?_⟩
              · simp only [Γ, hk₀_mem, ↓reduceDIte, heq_symm, ← hM_mul a_min]; rfl
              · simp only [V, hk₀_mem, ↓reduceDIte, heq_symm]
                exact hv_ne a_min.succ 0 (zero_mem_unitCube m)
            have hstep := monomialize_chartAB_step hC hd2 ih_d α₃.degree α₃ rfl hα₃ (γ_red 0)
              b_a hb_a_mem hb_a0 Γ V hV_mem hV_sub hΓ_le ⟨k₀, hk₀_spec⟩
            refine hasLocalMonomialization_of_eqOn (fun w hw ↦ ?_) hstep
            have hw_init : Fin.init w ∈ Real.unitCube m :=
              Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hw i.castSucc
            dsimp only [G, b_a]
            have hsnoc_mem : Fin.snoc (ψ_a (Fin.init w)) (w (Fin.last m)) ∈ Real.unitCube (m + 1) :=
              hsnoc_map.2 w hw
            rw [hg₁_eq _ hsnoc_mem, Fin.init_snoc, Fin.snoc_last]
            congr 1
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : k ∈ act
            · simp only [Γ, V, hk, ↓reduceDIte]
              let a := eAct.symm ⟨k, hk⟩
              have ha_k : (eAct a).1 = k := congrArg Subtype.val (eAct.apply_symm_apply ⟨k, hk⟩)
              have hck := hmon_a a.succ (Fin.init w) hw_init
              simp only [fam, Fin.cons_succ, ha_k] at hck
              rw [hck]
              have hprod_eq : (∏ i : Fin m,
                  (Fin.init w i) ^ (if a₀ i = 0 then γ_all a.succ i else 0)) =
                  ∏ j : Fin m, (w j.castSucc) ^ (γ_red a.succ j) :=
                Finset.prod_congr rfl fun j _ ↦ by
                  simp only [γ_red, equivFunOnFinite_symm_apply, Fin.init_def]
              rw [hprod_eq]
            · simp only [V, hk, ↓reduceDIte, mul_zero, zero_mul]
              have hck0 : c k (ψ_a (Fin.init w)) = 0 := by
                have hall : ∀ x ∈ Real.unitCube m, c k x = 0 := by
                  simpa [act] using hk
                exact hall _ (hψ_a_map.2 _ hw_init)
              rw [hck0, zero_mul]
        · -- No active c_k: g₁ w = (w (Fin.last m))^d * b w on unitCube (m + 1).
          have hc_all0 : ∀ k : Fin d, ∀ x ∈ Real.unitCube m, c k x = 0 := by
            intro k x hx
            by_contra hne
            exact hact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, x, hx, hne⟩⟩
          let β_tot : Fin (m + 1) →₀ ℕ :=
            β.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) d
          refine hasLocalMonomialization_of_monomial_mul_ne_zero hC β_tot hb hb0 fun w hw ↦ ?_
          have hw_init : Fin.init w ∈ Real.unitCube m :=
            Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hw i.castSucc
          rw [hg₁_eq w hw]
          have hsum0 : ∑ k : Fin d, c k (Fin.init w) * (w (Fin.last m)) ^ (k : ℕ) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hc_all0 k _ hw_init, zero_mul]
          rw [hsum0, zero_add, prod_mapDomain_castSucc_add_last, mul_assoc]

/-! ### 2. Local monomialization by induction on dimension -/

/-- **Local monomialization of a nonzero quasianalytic function at `0`.** Every `f ∈ C m` not
identically zero on `Real.unitCube m` admits a local monomialization at `0`. -/
theorem localMonomialization (hC : IsQuasianalyticClass C) (hdiv : HasMonomialDivisionAtOrigin C) :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ}, f ∈ C m →
      (∃ x ∈ Real.unitCube m, f x ≠ 0) → HasLocalMonomialization C f
  | 0, f, hf, hne => by
    obtain ⟨x, _, hfx⟩ := hne
    have hf0 : f 0 ≠ 0 := by
      have hx0 : x = 0 := Subsingleton.elim x 0
      rwa [hx0] at hfx
    exact hasLocalMonomialization_of_monomial_mul_ne_zero hC 0 hf hf0 fun y _ ↦ by simp
  | m + 1, f, hf, hne => by
    classical
    have hsingle : ∀ g ∈ C m, (∃ x ∈ Real.unitCube m, g x ≠ 0) → HasLocalMonomialization C g :=
      fun _ hg hgn ↦ localMonomialization hC hdiv hg hgn
    let a : ℕ → (Fin m → ℝ) → ℝ := fun k x ↦
      ((k.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last m))^[k] f) (Fin.snoc x 0)
    have ha_mem : ∀ k : ℕ, a k ∈ C m := fun k ↦
      hC.smul _ (hC.restrict_last_zero (hC.iterate_partialDeriv (Fin.last m) k hf))
    obtain ⟨N, hN⟩ := exists_noetherian_fiber_bound f
    let act : Finset (Fin N) :=
      Finset.univ.filter fun j ↦ ∃ x ∈ Real.unitCube m, a j x ≠ 0
    have hact : act.Nonempty := by
      by_contra hempty
      have hall0 : ∀ j : Fin N, ∀ x ∈ Real.unitCube m, a j x = 0 := by
        intro j x hx
        by_contra hne_j
        exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, x, hx, hne_j⟩⟩
      have hspan0 : Ideal.span (Set.image (fun j : Fin N ↦ Real.formalTaylorAt 0 (a j))
          Set.univ) = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro _ ⟨j, _, rfl⟩
        exact (hC.formalTaylorAt_zero_eq_zero_iff (ha_mem j)).mpr (hall0 j)
      have haT0 : ∀ k : ℕ, Real.formalTaylorAt 0 (a k) = 0 := fun k ↦ by
        have hk := hN k
        rw [hspan0, Ideal.mem_bot] at hk
        exact hk
      obtain ⟨U, hU, hsub, hfU⟩ := hC.smooth hf
      have hfT0 : Real.formalTaylorAt 0 f = 0 := by
        ext α
        have hα : α = (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn).mapDomain
            Fin.castSucc + Finsupp.single (Fin.last m) (α (Fin.last m)) := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [mapDomain_castSucc_last]
          · simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]
        rw [hα, coeff_formalTaylorAt_fiber hU (hsub (zero_mem_unitCube (m + 1))) hfU]
        change MvPowerSeries.coeff _ (Real.formalTaylorAt 0 (a (α (Fin.last m)))) = 0
        rw [haT0, map_zero]
      obtain ⟨x, hx, hfx⟩ := hne
      exact hfx ((hC.formalTaylorAt_zero_eq_zero_iff hf).mp hfT0 x hx)
    let eAct : Fin act.card ≃ {j : Fin N // j ∈ act} := act.equivFin.symm
    obtain ⟨R₁, δ₁, Φ₁, γ₁, u₁, hδ₁, hΦ₁, hcov₁, hu₁, hu₁_ne, hmon₁⟩ :=
      localMonomialization_fin_of_single hC hdiv hsingle (fun p ↦ a (eAct p).1)
        (fun p ↦ ha_mem (eAct p).1)
        (fun p ↦ (Finset.mem_filter.mp (eAct p).2).2)
    have htor : ∀ r : Fin R₁,
        ∃ (S : ℕ) (ψ₂ : Fin S → (Fin m → ℝ) → (Fin m → ℝ))
          (L₂ : Fin S → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
          (∀ l, IsQuasianalyticMap C (ψ₂ l)) ∧ (∀ l, ψ₂ l 0 = 0) ∧
          (∀ l {η₁ η₂}, η₁ ≤ η₂ → L₂ l η₁ ≤ L₂ l η₂) ∧
          (∀ l (η : Fin m →₀ ℕ) x,
            ∏ i : Fin m, (ψ₂ l x i) ^ (η i) = ∏ i : Fin m, (x i) ^ (L₂ l η i)) ∧
          (∀ x ∈ Real.unitCube m, ∃ l, ∃ y ∈ Real.unitCube m, ψ₂ l y = x) ∧
          (∀ l (p q : Fin act.card),
            L₂ l (γ₁ r p) ≤ L₂ l (γ₁ r q) ∨ L₂ l (γ₁ r q) ≤ L₂ l (γ₁ r p)) := fun r ↦
      hC.exists_toric_cover_fin act.card (γ₁ r)
    choose S ψ₂ L₂ hψ₂ _ _ hprod₂ hcov₂ hcmp₂ using htor
    let Idx := Σ r : Fin R₁, Fin (S r)
    let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
    let ψ_all : Fin (Fintype.card Idx) → (Fin m → ℝ) → (Fin m → ℝ) := fun t y ↦
      Φ₁ (eIdx t).1 (ψ₂ (eIdx t).1 (eIdx t).2 y)
    have hψ_all_map : ∀ t, IsQuasianalyticMap C (ψ_all t) := fun t ↦
      (hΦ₁ (eIdx t).1).comp hC (hψ₂ (eIdx t).1 (eIdx t).2)
    have hψ_all_cov : Metric.ball (0 : Fin m → ℝ) δ₁ ⊆
        ⋃ t : Fin (Fintype.card Idx), ψ_all t '' Real.unitCube m := by
      intro x hx
      rcases Set.mem_iUnion.mp (hcov₁ hx) with ⟨r, z₁, hz₁, hz₁x⟩
      obtain ⟨l, y, hy, hyz₁⟩ := hcov₂ r z₁ hz₁
      refine Set.mem_iUnion.mpr ⟨eIdx.symm ⟨r, l⟩, y, hy, ?_⟩
      dsimp only [ψ_all]
      generalize h : eIdx (eIdx.symm ⟨r, l⟩) = p
      rw [eIdx.apply_symm_apply] at h
      subst h
      rw [hyz₁, hz₁x]
    refine hasLocalMonomialization_of_fiber_zero_init hC ψ_all hψ_all_map hδ₁ hψ_all_cov ?_
    intro t a₀ ha₀ hψa₀
    let r := (eIdx t).1
    let l := (eIdx t).2
    let γ_all : Fin act.card → (Fin m →₀ ℕ) := fun p ↦ L₂ r l (γ₁ r p)
    let u_all : Fin act.card → (Fin m → ℝ) → ℝ := fun p y ↦ u₁ r p (ψ₂ r l y)
    have hmon_all : ∀ p, ∀ y ∈ Real.unitCube m,
        a (eAct p).1 (ψ_all t y) = (∏ i : Fin m, (y i) ^ (γ_all p i)) * u_all p y := by
      intro p y hy
      dsimp only [ψ_all, γ_all, u_all]
      change a (eAct p).1 (Φ₁ r (ψ₂ r l y)) = _
      rw [hmon₁ r p _ ((hψ₂ r l).2 y hy), hprod₂ r l (γ₁ r p)]
    obtain ⟨ε, v, hε_pos, _, hψ_a_map, hψ_a0, hv_mem, hv_ne, hmon_a⟩ :=
      exists_translate_scale_map_zero hC (hψ_all_map t) ha₀ hψa₀ (fun p ↦ a (eAct p).1)
        (fun p ↦ ha_mem (eAct p).1) γ_all u_all
        (fun p ↦ (hψ₂ r l).pullback hC (hu₁ r p))
        (fun p y hy ↦ hu₁_ne r p _ ((hψ₂ r l).2 y hy)) hmon_all
    let ψ_a : (Fin m → ℝ) → (Fin m → ℝ) := fun w ↦ ψ_all t (a₀ + ε • w)
    refine ⟨ε, hε_pos, hψ_a_map, ?_⟩
    let γ_red : Fin act.card → (Fin m →₀ ℕ) := fun p ↦
      Finsupp.equivFunOnFinite.symm fun i ↦ if a₀ i = 0 then γ_all p i else 0
    have hγ_tot : ∀ p q : Fin act.card, γ_red p ≤ γ_red q ∨ γ_red q ≤ γ_red p := fun p q ↦ by
      rcases hcmp₂ r l p q with hle | hle
      · left; intro i; simp only [γ_red, γ_all, equivFunOnFinite_symm_apply]
        split_ifs
        · exact hle i
        · exact le_rfl
      · right; intro i; simp only [γ_red, γ_all, equivFunOnFinite_symm_apply]
        split_ifs
        · exact hle i
        · exact le_rfl
    obtain ⟨p₀, hp₀⟩ := exists_min_of_total_le (Finset.card_pos.mpr hact) γ_red hγ_tot
    let β : Fin m →₀ ℕ := γ_red p₀
    let k₀ : Fin N := (eAct p₀).1
    have hT_act : ∀ p : Fin act.card,
        Real.formalTaylorAt 0 (fun w ↦ a (eAct p).1 (ψ_a w)) =
          MvPowerSeries.monomial (γ_red p) (1 : ℝ) * Real.formalTaylorAt 0 (v p) := by
      intro p
      have h1 : (fun w ↦ a (eAct p).1 (ψ_a w)) ∈ C m := hψ_a_map.pullback hC (ha_mem (eAct p).1)
      have h2 : (fun w ↦ (∏ i : Fin m, (w i) ^ (γ_red p i)) * v p w) ∈ C m :=
        hC.mul (hC.monomial (γ_red p)) (hv_mem p)
      have heq : ∀ w ∈ Real.unitCube m,
          a (eAct p).1 (ψ_a w) = (∏ i : Fin m, (w i) ^ (γ_red p i)) * v p w := fun w hw ↦ by
        simpa [γ_red, ψ_a] using hmon_a p w hw
      rw [hC.formalTaylorAt_zero_congr_of_eqOn h1 h2 heq]
      obtain ⟨U₁, hU₁, hsub₁, hcd₁⟩ := hC.smooth (hC.monomial (γ_red p))
      obtain ⟨U₂, hU₂, hsub₂, hcd₂⟩ := hC.smooth (hv_mem p)
      rw [formalTaylorAt_mul (hU₁.inter hU₂)
          ⟨hsub₁ (zero_mem_unitCube m), hsub₂ (zero_mem_unitCube m)⟩
          (hcd₁.mono Set.inter_subset_left) (hcd₂.mono Set.inter_subset_right),
        formalTaylorAt_zero_monomial]
    have hdvd_j : ∀ j : Fin N, MvPowerSeries.monomial β (1 : ℝ) ∣
        Real.formalTaylorAt 0 (fun x : Fin m → ℝ ↦
          (((j : ℕ).factorial : ℝ))⁻¹ *
            ((Real.partialDeriv (Fin.last m))^[j] f) (Fin.snoc (ψ_a x) 0)) := by
      intro j
      change MvPowerSeries.monomial β (1 : ℝ) ∣ Real.formalTaylorAt 0 (fun x ↦ a j (ψ_a x))
      by_cases hj : j ∈ act
      · let p := eAct.symm ⟨j, hj⟩
        have hp_j : (eAct p).1 = j := congrArg Subtype.val (eAct.apply_symm_apply ⟨j, hj⟩)
        rw [← hp_j, hT_act p]
        have hsub_add : β + (γ_red p - β) = γ_red p := add_tsub_cancel_of_le (hp₀ p)
        refine ⟨MvPowerSeries.monomial (γ_red p - β) (1 : ℝ) * Real.formalTaylorAt 0 (v p), ?_⟩
        rw [← mul_assoc, MvPowerSeries.monomial_mul_monomial, mul_one, hsub_add]
      · have hj0 : ∀ x ∈ Real.unitCube m, a j (ψ_a x) = 0 := fun x hx ↦ by
          have hall : ∀ y ∈ Real.unitCube m, a j y = 0 := by simpa [act] using hj
          exact hall _ (hψ_a_map.2 x hx)
        have hT0 : Real.formalTaylorAt 0 (fun x ↦ a j (ψ_a x)) = 0 :=
          (hC.formalTaylorAt_zero_eq_zero_iff (hψ_a_map.pullback hC (ha_mem j))).mpr hj0
        rw [hT0]
        exact dvd_zero _
    have hne_k₀ : MvPowerSeries.coeff β (Real.formalTaylorAt 0 (fun x : Fin m → ℝ ↦
        (((k₀ : ℕ).factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last m))^[k₀] f) (Fin.snoc (ψ_a x) 0))) ≠ 0 := by
      change MvPowerSeries.coeff β (Real.formalTaylorAt 0 (fun x ↦ a (eAct p₀).1 (ψ_a x))) ≠ 0
      rw [hT_act p₀]
      simp only [β, MvPowerSeries.coeff_monomial_mul, le_refl, ↓reduceIte, tsub_self, one_mul]
      simpa [Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero] using
        hv_ne p₀ 0 (zero_mem_unitCube m)
    obtain ⟨g, hg, hfg, hg_der⟩ :=
      hC.exists_noetherian_pullback_z_regular hdiv hf hN hψ_a_map hψ_a0 β hdvd_j k₀ hne_k₀
    exact hasLocalMonomialization_of_eqOn (fun z hz ↦ (hfg z hz).symm)
      (monomialize_z_regular hC hdiv hsingle k₀ β g hg hg_der)

/-! ### 3. Simultaneous local and global monomialization -/

private lemma translate_scale_ne_zero (hC : IsQuasianalyticClass C) {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} (hf : f ∈ C m) (hne : ∃ x ∈ Real.unitCube m, f x ≠ 0)
    {a : Fin m → ℝ} (ha : a ∈ Real.unitCube m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x ∈ Real.unitCube m, f (fun i ↦ a i + ε * x i) ≠ 0 := by
  by_contra hall
  push Not at hall
  let b : Fin m → ℝ := fun i ↦ if a i ≤ 0 then a i + ε / 2 else a i - ε / 2
  have hb : b ∈ Real.unitCube m := Real.mem_unitCube_iff.mpr fun i ↦ by
    have hai := Real.mem_unitCube_iff.mp ha i
    dsimp only [b]; split_ifs <;> constructor <;> linarith
  have heq : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Metric.ball b (ε / 2)) := fun y hy ↦ by
    have hyb : ∀ i, |y i - b i| < ε / 2 := fun i ↦ by
      have := (dist_pi_lt_iff (half_pos hε0)).mp (Metric.mem_ball.mp hy) i
      rwa [Real.dist_eq] at this
    let x : Fin m → ℝ := fun i ↦ (y i - a i) / ε
    have hx : x ∈ Real.unitCube m := Real.mem_unitCube_iff.mpr fun i ↦ by
      have hbi : |b i - a i| = ε / 2 := by
        dsimp only [b]; split_ifs <;> simp [abs_of_pos (half_pos hε0)]
      have hya : |y i - a i| < ε := by
        have htri : |y i - a i| ≤ |y i - b i| + |b i - a i| := by
          simpa [sub_add_sub_cancel] using abs_add_le (y i - b i) (b i - a i)
        linarith [hyb i]
      refine abs_le.mp ?_
      rw [show x i = (y i - a i) / ε from rfl, abs_div, abs_of_pos hε0, div_le_one hε0]
      exact hya.le
    have hyx : (fun i ↦ a i + ε * x i) = y := funext fun i ↦ by
      dsimp only [x]; rw [mul_div_cancel₀ _ (ne_of_gt hε0), add_sub_cancel]
    rw [← hyx]; exact hall x hx
  have hT0 : Real.formalTaylorAt b f = 0 := by
    rw [formalTaylorAt_congr_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε0)) heq]
    exact formalTaylorAt_zero_fun b
  obtain ⟨x, hx, hfx⟩ := hne
  exact hfx (hC.quasianalytic hb hf hT0 x hx)

/-- **Simultaneous local monomialization of an arbitrary finite family in `C m`.**
Each member `f k` (possibly identically zero) is simultaneously monomialized on a common finite
chart cover of a neighborhood of `0`, with each factor `u r k ∈ C m` either identically zero or
everywhere nonvanishing on `Real.unitCube m`, and strictly nonvanishing whenever `f k` is not
identically zero on `Real.unitCube m`. -/
theorem localMonomialization_fin (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {m s : ℕ}
    (f : Fin s → (Fin m → ℝ) → ℝ) (hf : ∀ k, f k ∈ C m) :
    ∃ (R : ℕ) (δ : ℝ) (Φ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
      (γ : Fin R → Fin s → (Fin m →₀ ℕ)) (u : Fin R → Fin s → (Fin m → ℝ) → ℝ),
      0 < δ ∧
      (∀ r, IsQuasianalyticMap C (Φ r)) ∧
      Metric.ball (0 : Fin m → ℝ) δ ⊆ ⋃ r : Fin R, Φ r '' Real.unitCube m ∧
      (∀ r k, u r k ∈ C m) ∧
      (∀ r k, (∀ x ∈ Real.unitCube m, u r k x = 0) ∨ (∀ x ∈ Real.unitCube m, u r k x ≠ 0)) ∧
      (∀ k, (∃ x ∈ Real.unitCube m, f k x ≠ 0) → ∀ r, ∀ x ∈ Real.unitCube m, u r k x ≠ 0) ∧
      (∀ r k, ∀ x ∈ Real.unitCube m,
        f k (Φ r x) = (∏ i : Fin m, (x i) ^ (γ r k i)) * u r k x) := by
  classical
  let act : Finset (Fin s) :=
    Finset.univ.filter fun k ↦ ∃ x ∈ Real.unitCube m, f k x ≠ 0
  let eAct : Fin act.card ≃ {k : Fin s // k ∈ act} := act.equivFin.symm
  obtain ⟨R, δ, Φ, γ₀, u₀, hδ, hΦ, hcov, hu₀, hu₀_ne, hmon₀⟩ :=
    localMonomialization_fin_of_single hC hdiv (fun _ hg hgn ↦ localMonomialization hC hdiv hg hgn)
      (fun a ↦ f (eAct a).1) (fun a ↦ hf (eAct a).1)
      (fun a ↦ (Finset.mem_filter.mp (eAct a).2).2)
  let γ : Fin R → Fin s → (Fin m →₀ ℕ) := fun r k ↦
    if hk : k ∈ act then γ₀ r (eAct.symm ⟨k, hk⟩) else 0
  let u : Fin R → Fin s → (Fin m → ℝ) → ℝ := fun r k ↦
    if hk : k ∈ act then u₀ r (eAct.symm ⟨k, hk⟩) else fun _ ↦ 0
  refine ⟨R, δ, Φ, γ, u, hδ, hΦ, hcov, ?_, ?_, ?_, ?_⟩
  · intro r k; dsimp only [u]; split_ifs
    · exact hu₀ r _
    · exact hC.const m 0
  · intro r k; dsimp only [u]; split_ifs
    · exact Or.inr (hu₀_ne r _)
    · exact Or.inl fun _ _ ↦ rfl
  · intro k hne r x hx
    have hk : k ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    simp only [u, hk, ↓reduceDIte]
    exact hu₀_ne r _ x hx
  · intro r k x hx
    dsimp only [γ, u]
    split_ifs with hk
    · let a := eAct.symm ⟨k, hk⟩
      have ha_k : (eAct a).1 = k := congrArg Subtype.val (eAct.apply_symm_apply ⟨k, hk⟩)
      simpa [a, ha_k] using hmon₀ r a x hx
    · have hall : ∀ y ∈ Real.unitCube m, f k y = 0 := by simpa [act] using hk
      rw [hall _ ((hΦ r).2 x hx)]
      simp

/-- **Global monomialization over any compact subset `K ⊆ Real.unitCube m`.**
Covers `K` by finitely many quasianalytic maps `Φ r` (all components in `C m`) that
simultaneously monomialize every `f k` on `Real.unitCube m`, with each unit factor `u r k ∈ C m`
either identically zero or everywhere nonvanishing on `Real.unitCube m` (and strictly nonvanishing
whenever `f k` is not identically zero on `Real.unitCube m`). Moreover, if `K` lies in the open
cube `(-1, 1)^m`, every chart `Φ r` maps `Real.unitCube m` into `Real.unitCube m`
(i.e. `IsQuasianalyticMap C (Φ r)`). -/
theorem globalMonomialization_compact (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {m s : ℕ}
    {K : Set (Fin m → ℝ)} (hK_compact : IsCompact K) (hK_sub : K ⊆ Real.unitCube m)
    (f : Fin s → (Fin m → ℝ) → ℝ) (hf : ∀ k, f k ∈ C m) :
    ∃ (R : ℕ) (Φ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
      (γ : Fin R → Fin s → (Fin m →₀ ℕ)) (u : Fin R → Fin s → (Fin m → ℝ) → ℝ),
      (∀ r i, (fun x ↦ Φ r x i) ∈ C m) ∧
      ((∀ a ∈ K, ∀ i : Fin m, |a i| < 1) → ∀ r, IsQuasianalyticMap C (Φ r)) ∧
      K ⊆ ⋃ r : Fin R, Φ r '' Real.unitCube m ∧
      (∀ r k, u r k ∈ C m) ∧
      (∀ r k, (∀ x ∈ Real.unitCube m, u r k x = 0) ∨ (∀ x ∈ Real.unitCube m, u r k x ≠ 0)) ∧
      (∀ k, (∃ x ∈ Real.unitCube m, f k x ≠ 0) → ∀ r, ∀ x ∈ Real.unitCube m, u r k x ≠ 0) ∧
      (∀ r k, ∀ x ∈ Real.unitCube m,
        f k (Φ r x) = (∏ i : Fin m, (x i) ^ (γ r k i)) * u r k x) := by
  classical
  have hloc : ∀ a : {x // x ∈ K},
      ∃ (ε : ℝ) (Ra : ℕ) (δa : ℝ) (Φa : Fin Ra → (Fin m → ℝ) → (Fin m → ℝ))
        (γa : Fin Ra → Fin s → (Fin m →₀ ℕ)) (ua : Fin Ra → Fin s → (Fin m → ℝ) → ℝ),
        0 < ε ∧ ε ≤ 1 ∧ 0 < δa ∧
        ((∀ i : Fin m, |a.1 i| < 1) → ∀ i : Fin m, |a.1 i| + ε ≤ 1) ∧
        (∀ l, IsQuasianalyticMap C (Φa l)) ∧
        Metric.ball (0 : Fin m → ℝ) δa ⊆ ⋃ l : Fin Ra, Φa l '' Real.unitCube m ∧
        (∀ l k, ua l k ∈ C m) ∧
        (∀ l k, (∀ x ∈ Real.unitCube m, ua l k x = 0) ∨
          (∀ x ∈ Real.unitCube m, ua l k x ≠ 0)) ∧
        (∀ k, (∃ x ∈ Real.unitCube m, f k x ≠ 0) → ∀ l, ∀ x ∈ Real.unitCube m, ua l k x ≠ 0) ∧
        (∀ l k, ∀ x ∈ Real.unitCube m,
          f k (fun i ↦ a.1 i + ε * Φa l x i) =
            (∏ i : Fin m, (x i) ^ (γa l k i)) * ua l k x) := by
    intro a
    obtain ⟨ε₀, hε₀_pos, hε₀_le1, hfε₀⟩ := hC.exists_common_translate_scale hf (hK_sub a.2)
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
        ((∀ i : Fin m, |a.1 i| < 1) → ∀ i : Fin m, |a.1 i| + ε ≤ 1) := by
      by_cases hint : ∀ i : Fin m, |a.1 i| < 1
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · exact ⟨ε₀, hε₀_pos, le_rfl, fun _ i ↦ i.elim0⟩
        · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
            ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
          let margin : ℝ := Finset.univ.inf' hne fun i : Fin m ↦ (1 - |a.1 i|) / 2
          have hmargin_pos : 0 < margin :=
            (Finset.lt_inf'_iff hne).mpr fun i _ ↦ half_pos (sub_pos.mpr (hint i))
          refine ⟨min ε₀ margin, lt_min hε₀_pos hmargin_pos, min_le_left _ _, fun _ i ↦ ?_⟩
          have hle : min ε₀ margin ≤ (1 - |a.1 i|) / 2 :=
            le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
          linarith [hint i]
      · exact ⟨ε₀, hε₀_pos, le_rfl, fun h ↦ absurd h hint⟩
    obtain ⟨ε, hε_pos, hε_le0, hε_int⟩ := hε_ex
    have hε_le1 : ε ≤ 1 := le_trans hε_le0 hε₀_le1
    have hratio_abs : |ε / ε₀| ≤ 1 := by
      rw [abs_of_pos (div_pos hε_pos hε₀_pos)]
      exact (div_le_one hε₀_pos).mpr hε_le0
    have hfε : ∀ k : Fin s, (fun x : Fin m → ℝ ↦ f k (fun i ↦ a.1 i + ε * x i)) ∈ C m := by
      intro k
      have hsc := hC.comp_scale (hfε₀ k) hratio_abs
      have heq : (fun x : Fin m → ℝ ↦ f k (fun i ↦ a.1 i + ε₀ * (ε / ε₀ * x i))) =
          fun x : Fin m → ℝ ↦ f k (fun i ↦ a.1 i + ε * x i) := by
        ext x; congr 1; ext i; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hε₀_pos)]
      rwa [heq] at hsc
    obtain ⟨Ra, δa, Φa, γa, ua, hδa, hΦa, hcov_a, hua, hua_ne, hua_nz, hmon_a⟩ :=
      localMonomialization_fin hC hdiv (fun k x ↦ f k (fun i ↦ a.1 i + ε * x i)) hfε
    exact ⟨ε, Ra, δa, Φa, γa, ua, hε_pos, hε_le1, hδa, hε_int, hΦa, hcov_a, hua, hua_ne,
      fun k hne ↦ hua_nz k (translate_scale_ne_zero hC (hf k) hne (hK_sub a.2) hε_pos hε_le1),
      hmon_a⟩
  choose ε Ra δa Φa γa ua hε_pos _ hδa hε_int hΦa hcov_a hua hua_ne hua_nz hmon_a using hloc
  have hopen_cov : K ⊆ ⋃ a : {x // x ∈ K}, Metric.ball a.1 (ε a * δa a) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (mul_pos (hε_pos ⟨x, hx⟩) (hδa ⟨x, hx⟩))⟩
  obtain ⟨F, hF_cov⟩ := hK_compact.elim_finite_subcover
    (fun a : {x // x ∈ K} ↦ Metric.ball a.1 (ε a * δa a))
    (fun _ ↦ Metric.isOpen_ball) hopen_cov
  let Idx := Σ a : {x // x ∈ F}, Fin (Ra a.1)
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let Φ : Fin (Fintype.card Idx) → (Fin m → ℝ) → (Fin m → ℝ) := fun t x i ↦
    (e t).1.1.1 i + ε (e t).1.1 * Φa (e t).1.1 (e t).2 x i
  refine ⟨Fintype.card Idx, Φ,
    fun t ↦ γa (e t).1.1 (e t).2,
    fun t ↦ ua (e t).1.1 (e t).2,
    fun t i ↦ hC.add (hC.const m ((e t).1.1.1 i)) (hC.smul (ε (e t).1.1) ((hΦa _ _).1 i)),
    fun hint t ↦ ⟨fun i ↦ hC.add (hC.const m _) (hC.smul _ ((hΦa _ _).1 i)), fun x hx ↦ by
      rw [Real.mem_unitCube_iff]
      intro i
      refine abs_le.mp ?_
      have h1 : |Φa (e t).1.1 (e t).2 x i| ≤ 1 :=
        abs_le.mpr (Real.mem_unitCube_iff.mp ((hΦa _ _).2 x hx) i)
      have h2 : |(e t).1.1.1 i| + ε (e t).1.1 ≤ 1 := hε_int (e t).1.1 (hint _ (e t).1.1.2) i
      have hεp : 0 < ε (e t).1.1 := hε_pos (e t).1.1
      calc |(e t).1.1.1 i + ε (e t).1.1 * Φa (e t).1.1 (e t).2 x i|
          ≤ |(e t).1.1.1 i| + |ε (e t).1.1 * Φa (e t).1.1 (e t).2 x i| := abs_add_le _ _
        _ = |(e t).1.1.1 i| + ε (e t).1.1 * |Φa (e t).1.1 (e t).2 x i| := by
            rw [abs_mul, abs_of_pos hεp]
        _ ≤ |(e t).1.1.1 i| + ε (e t).1.1 := by nlinarith [abs_nonneg (Φa (e t).1.1 (e t).2 x i)]
        _ ≤ 1 := h2⟩,
    fun y hy ↦ ?_,
    fun t k ↦ hua (e t).1.1 (e t).2 k,
    fun t k ↦ hua_ne (e t).1.1 (e t).2 k,
    fun k hne t ↦ hua_nz (e t).1.1 k hne (e t).2,
    fun t k x hx ↦ hmon_a (e t).1.1 (e t).2 k x hx⟩
  rcases Set.mem_iUnion₂.mp (hF_cov hy) with ⟨a, haF, hy_ball⟩
  let z : Fin m → ℝ := (ε a)⁻¹ • (y - a.1)
  have hz_ball : z ∈ Metric.ball (0 : Fin m → ℝ) (δa a) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hε_pos a)]
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hmul := mul_lt_mul_of_pos_left hy_ball (inv_pos.mpr (hε_pos a))
    rwa [inv_mul_cancel_left₀ (ne_of_gt (hε_pos a))] at hmul
  rcases Set.mem_iUnion.mp (hcov_a a hz_ball) with ⟨l, x, hx, hxz⟩
  refine Set.mem_iUnion.mpr ⟨e.symm ⟨⟨a, haF⟩, l⟩, x, hx, ?_⟩
  dsimp only [Φ]
  generalize h : e (e.symm ⟨⟨a, haF⟩, l⟩) = p
  rw [e.apply_symm_apply] at h
  subst h
  ext i
  have hxi := congrArg (fun g : Fin m → ℝ ↦ g i) hxz
  dsimp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hxi
  rw [hxi, mul_inv_cancel_left₀ (ne_of_gt (hε_pos a)), add_sub_cancel]

/-- **Global monomialization on any strict subcube `[-r, r]^m` (`r < 1`)** by
`IsQuasianalyticMap C` charts. -/
theorem globalMonomialization_subcube (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {m s : ℕ} {r : ℝ} (hr1 : r < 1)
    (f : Fin s → (Fin m → ℝ) → ℝ) (hf : ∀ k, f k ∈ C m) :
    ∃ (R : ℕ) (Φ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
      (γ : Fin R → Fin s → (Fin m →₀ ℕ)) (u : Fin R → Fin s → (Fin m → ℝ) → ℝ),
      (∀ t, IsQuasianalyticMap C (Φ t)) ∧
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-r) r) ⊆ ⋃ t : Fin R, Φ t '' Real.unitCube m ∧
      (∀ t k, u t k ∈ C m) ∧
      (∀ t k, (∀ x ∈ Real.unitCube m, u t k x = 0) ∨ (∀ x ∈ Real.unitCube m, u t k x ≠ 0)) ∧
      (∀ k, (∃ x ∈ Real.unitCube m, f k x ≠ 0) → ∀ t, ∀ x ∈ Real.unitCube m, u t k x ≠ 0) ∧
      (∀ t k, ∀ x ∈ Real.unitCube m,
        f k (Φ t x) = (∏ i : Fin m, (x i) ^ (γ t k i)) * u t k x) := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-r) r)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_int : ∀ a ∈ K, ∀ i : Fin m, |a i| < 1 := fun a ha i ↦
    lt_of_le_of_lt (abs_le.mpr (ha i (Set.mem_univ i))) hr1
  have hK_sub : K ⊆ Real.unitCube m := fun a ha ↦
    Real.mem_unitCube_iff.mpr fun i ↦ abs_le.mp (le_of_lt (hK_int a ha i))
  obtain ⟨R, Φ, γ, u, _, hmap, hcov, hu, hu_ne, hu_nz, hmon⟩ :=
    globalMonomialization_compact hC hdiv hK_compact hK_sub f hf
  exact ⟨R, Φ, γ, u, hmap hK_int, hcov, hu, hu_ne, hu_nz, hmon⟩

end IsQuasianalyticClass

end Real
