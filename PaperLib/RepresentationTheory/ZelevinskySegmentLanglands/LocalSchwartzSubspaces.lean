module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LocalFieldHarmonic

import Mathlib.Algebra.Module.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-!
# Translation- and Dilation-Invariant Subspaces of $C_c^\infty(F)$

Under standard Lean axioms, this module proves two foundational harmonic-analysis results over any
non-Archimedean local field $F$:

1. `exists_isSmoothUnitaryChar`: unconditional existence of a smooth nontrivial unitary additive
   character $\psi : F \to \mathbb{C}^\times$ via Baer injectivity of $\mathbb{R}/\mathbb{Z}$ on
   $F / \mathcal{O}_F$.
2. `subspace_localSchwartz_trichotomy`: every $\mathbb{C}$-subspace of `schwartzSpace F` invariant
   under translations $x \mapsto x + b$ and nonzero dilations $x \mapsto t x$ is either $\{0\}$,
   the zero-integral subspace with respect to `haarMeasure F`, or the full Schwartz space
   $C_c^\infty(F)$.
-/

public section

open ValuativeRel TauCeti MeasureTheory Filter
open scoped NNReal ENNReal Topology Pointwise

namespace ZelevinskyLanglands

universe u

/-! ### Translation- and Dilation-Invariant Subspaces of $C_c^\infty(F)$ -/

section BorelSchwartzClassification

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma val_add_eq_of_lt {z d : F} (hz : z ≠ 0) {k : ℤ}
    (hk : (normalizedValuation F (Units.mk0 z hz)).toAdd < k) (hd : d ∈ valBall F k) :
    ∃ hzd : z + d ≠ 0,
      (normalizedValuation F (Units.mk0 (z + d) hzd)).toAdd =
        (normalizedValuation F (Units.mk0 z hz)).toAdd := by
  have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  set vz : ℤ := (normalizedValuation F (Units.mk0 z hz)).toAdd
  have hz_in : z ∈ valBall F vz := by
    rw [mem_valBall_iff_normalizedAbsoluteValue_le]
    change TauCeti.normalizedAbsoluteValue F (Units.mk0 z hz : F) ≤ _
    rw [normalizedAbsoluteValue_coe]
  have hz_not : z ∉ valBall F (vz + 1) := fun h ↦ by
    have hle := mem_valBall_iff_normalizedAbsoluteValue_le.mp h
    change TauCeti.normalizedAbsoluteValue F (Units.mk0 z hz : F) ≤ _ at hle
    rw [normalizedAbsoluteValue_coe] at hle
    exact not_lt_of_ge hle (zpow_lt_zpow_right₀ hq (by omega))
  have hzd_in : z + d ∈ valBall F vz :=
    add_mem_valBall hz_in (valBall_antitone (by omega) hd)
  have hzd_not : z + d ∉ valBall F (vz + 1) := fun h ↦
    hz_not (by simpa using sub_mem_valBall h (valBall_antitone (by omega) hd))
  have hzd : z + d ≠ 0 := fun h0 ↦ hzd_not (h0 ▸ zero_mem_valBall _)
  refine ⟨hzd, ?_⟩
  have h1 := mem_valBall_iff_normalizedAbsoluteValue_le.mp hzd_in
  change TauCeti.normalizedAbsoluteValue F (Units.mk0 (z + d) hzd : F) ≤ _ at h1
  rw [normalizedAbsoluteValue_coe] at h1
  have hge : vz ≤ (normalizedValuation F (Units.mk0 (z + d) hzd)).toAdd := by
    by_contra hlt; exact not_lt_of_ge h1 (zpow_lt_zpow_right₀ hq (by omega))
  have hle : (normalizedValuation F (Units.mk0 (z + d) hzd)).toAdd ≤ vz := by
    by_contra hgt
    apply hzd_not; rw [mem_valBall_iff_normalizedAbsoluteValue_le]
    change TauCeti.normalizedAbsoluteValue F (Units.mk0 (z + d) hzd : F) ≤ _
    rw [normalizedAbsoluteValue_coe]; exact zpow_le_zpow_right₀ hq.le (by omega)
  omega

/-- Unconditional existence of a smooth nontrivial unitary additive character on any
non-Archimedean local field $F$, via Baer injectivity of $\mathbb{R}/\mathbb{Z}$ on the discrete
quotient $F / \mathcal{O}_F$. -/
theorem exists_isSmoothUnitaryChar : ∃ ψ : AddChar F ℂ, IsSmoothUnitaryChar ψ := by
  have hbaer : Module.Baer ℤ (AddCircle (1 : ℝ)) := by
    intro I g
    obtain ⟨n, rfl⟩ := IsPrincipalIdealRing.principal I
    by_cases hn : n = 0
    · exact ⟨0, fun x hx ↦ by
        have hx0 : x = 0 := by simpa [hn, Ideal.span_singleton_eq_bot] using hx
        subst hx0; exact (map_zero g).symm⟩
    · obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (g ⟨n, Ideal.subset_span rfl⟩)
      let q : AddCircle (1 : ℝ) := ((r / (n : ℝ) : ℝ) : AddCircle (1 : ℝ))
      refine ⟨LinearMap.toSpanSingleton ℤ (AddCircle (1 : ℝ)) q, fun x hx ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
      have hmul : (n : ℤ) • q = g ⟨n, Ideal.subset_span rfl⟩ := by
        rw [← hr]
        change (QuotientAddGroup.mk ((n : ℤ) • (r / (n : ℝ))) : AddCircle (1 : ℝ)) = _
        rw [zsmul_eq_mul, mul_div_cancel₀ r (Int.cast_ne_zero.mpr hn)]
      have hkx : (⟨n * k, hx⟩ : Ideal.span ({n} : Set ℤ)) = k • ⟨n, Ideal.subset_span rfl⟩ :=
        Subtype.ext (by simp [mul_comm])
      rw [hkx, map_zsmul, ← hmul, ← mul_zsmul, mul_comm]; rfl
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  let N := F ⧸ valBallAddSubgroup F 0
  let a₀ : N := QuotientAddGroup.mk (ϖ⁻¹ : F)
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ by
    have hle := mem_valBall_iff_normalizedAbsoluteValue_le.mp
      (mem_valBallAddSubgroup_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0))
    have hval : (normalizedValuation F ϖ).toAdd = 1 := by
      rw [TauCeti.isUniformizer_def] at hϖ; rw [hϖ]; rfl
    have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
      exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
    rw [map_inv₀, normalizedAbsoluteValue_coe, hval, _root_.zpow_neg_one, inv_inv, neg_zero,
      zpow_zero] at hle
    exact not_lt_of_ge hle hq
  let m : ℕ := if addOrderOf a₀ = 0 then 2 else addOrderOf a₀
  have hm1 : 1 < m := by
    dsimp only [m]; split_ifs with h0
    · omega
    · have : addOrderOf a₀ ≠ 1 :=
        fun h1 ↦ ha₀ (by simpa [h1] using addOrderOf_nsmul_eq_zero a₀)
      omega
  have hm_dvd : ∀ k : ℤ, k • a₀ = 0 → (m : ℤ) ∣ k := fun k hk ↦ by
    dsimp only [m]; split_ifs with h0
    · have hdvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd; simp [hdvd]
    · exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwd : ∀ (k₁ k₂ : ℤ), k₁ • a₀ = k₂ • a₀ →
      (((k₁ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (((k₂ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := fun k₁ k₂ heq ↦ by
    change QuotientAddGroup.mk ((k₁ : ℝ) / (m : ℝ)) = QuotientAddGroup.mk ((k₂ : ℝ) / (m : ℝ))
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    obtain ⟨q, hq⟩ := hm_dvd (k₁ - k₂) (by rw [sub_zsmul, heq, add_neg_cancel])
    refine ⟨q, ?_⟩
    simp only [zsmul_eq_mul, mul_one, ← sub_div]
    rw [show (k₁ : ℝ) - (k₂ : ℝ) = (m : ℝ) * (q : ℝ) by exact_mod_cast hq,
      mul_div_cancel_left₀ _ hm_pos.ne']
  let M : AddSubgroup N := AddSubgroup.zmultiples a₀
  let idx : M → ℤ := fun x ↦ (AddSubgroup.mem_zmultiples_iff.mp x.2).choose
  have hidx : ∀ x : M, idx x • a₀ = x.1 :=
    fun x ↦ (AddSubgroup.mem_zmultiples_iff.mp x.2).choose_spec
  let g : M →+ AddCircle (1 : ℝ) :=
    { toFun := fun x ↦ (((idx x : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))
      map_zero' := by simpa using hwd (idx 0) 0 (by simpa using hidx 0)
      map_add' := fun x y ↦ by
        simpa [Int.cast_add, add_div] using hwd (idx (x + y)) (idx x + idx y)
          (by rw [add_zsmul, hidx x, hidx y]; exact hidx (x + y)) }
  have hg : g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ ≠ 0 := fun h0 ↦ by
    have h1 := hwd (idx ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩) 1
      (by simpa using hidx ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩)
    change (((idx _ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 at h0
    rw [h1, Int.cast_one, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0; simp only [zsmul_eq_mul, mul_one] at hk
    have hkm : k * (m : ℤ) = 1 := by
      exact_mod_cast (by field_simp [hm_pos.ne'] at hk; linarith : (k : ℝ) * (m : ℝ) = 1)
    have hle1 : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, by linarith⟩
    omega
  obtain ⟨h, hh⟩ := hbaer.extension_property_addMonoidHom M.subtype Subtype.val_injective g
  let circleToC : Circle →* ℂ := { toFun := Subtype.val, map_one' := rfl, map_mul' :=
    fun _ _ ↦ rfl }
  let ψ : AddChar F ℂ :=
    (circleToC.compAddChar AddCircle.toCircle_addChar).compAddMonoidHom
      (h.comp (QuotientAddGroup.mk' (valBallAddSubgroup F 0)))
  have htriv : ∀ x ∈ valBall F 0, ψ x = 1 := fun x hx ↦ by
    have hq0 : QuotientAddGroup.mk' (valBallAddSubgroup F 0) x = 0 :=
      (QuotientAddGroup.eq_zero_iff x).mpr (mem_valBallAddSubgroup_iff.mpr hx)
    simp [ψ, hq0]
  refine ⟨ψ, (isSmoothUnitaryChar_def ψ).mpr ⟨?_, fun x ↦ Circle.norm_coe _, (ϖ⁻¹ : F), ?_⟩⟩
  · refine IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    have hmem : (fun y : F ↦ y - x) ⁻¹' valBall F 0 ∈ 𝓝 x :=
      ((isOpen_valBall 0).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
    filter_upwards [hmem] with y hy
    rw [show y = x + (y - x) by ring, AddChar.map_add_eq_mul, htriv (y - x) hy, mul_one]
  · intro h1
    have hha : h a₀ ≠ 0 := by
      have := congrArg (fun f : M →+ AddCircle (1 : ℝ) ↦ f ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩) hh
      exact (by simpa using this : h a₀ = g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩).symm ▸ hg
    apply hha
    have hc : AddCircle.toCircle (h a₀) = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) :=
      Subtype.ext (by rw [AddCircle.toCircle_zero]; exact h1)
    exact AddCircle.injective_toCircle one_ne_zero hc

private lemma sum_addChar_eq_zero_of_ne_one {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (χ : AddChar Q ℂ) (hχ : ∃ q₀ : Q, χ q₀ ≠ 1) : ∑ q : Q, χ q = 0 := by
  obtain ⟨q₀, hq₀⟩ := hχ
  have hshift : χ q₀ * ∑ q : Q, χ q = ∑ q : Q, χ q := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft q₀) _ _ fun q ↦ by simp [AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (show (χ q₀ - 1) * ∑ q : Q, χ q =
    0 by linear_combination hshift)).resolve_left
    (sub_ne_zero.mpr hq₀)

private lemma indicator_mem_of_mod_invariant {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryChar ψ)
    {W : Submodule ℂ (F → ℂ)} (hW_sub : ∀ g ∈ W, g ∈ schwartzSpace F)
    (hMod : ∀ (b : F) {g : F → ℂ}, g ∈ W → (fun y ↦ ψ (b * y) * g y) ∈ W)
    {g : F → ℂ} (hg : g ∈ W) (y₀ : F) (n : ℤ) :
    (y₀ +ᵥ valBall F n).indicator g ∈ W := by
  classical
  obtain ⟨M₀, hsupp₀⟩ := schwartz_exists_support_bound (hW_sub g hg)
  let M : ℤ := max M₀ (-n)
  have hsupp : ∀ y : F, y ∉ valBall F (-M) → g y = 0 := fun y hy ↦
    hsupp₀ y fun h ↦ hy (valBall_antitone (by omega) h)
  by_cases hy₀ : y₀ ∈ valBall F (-M)
  · obtain ⟨c, hc_triv, x₀, hx₀_ball, hx₀_ne⟩ := exists_conductor hψ
    let H₁ : AddSubgroup F := valBallAddSubgroup F (c - n)
    let H₂ : AddSubgroup H₁ := (valBallAddSubgroup F (c + M)).addSubgroupOf H₁
    let Q := H₁ ⧸ H₂
    have hfinQ : Finite Q := by
      obtain ⟨s, hs⟩ := (isCompact_valBall (c - n)).elim_finite_subcover
        (fun a : H₁ ↦ a.1 +ᵥ valBall F (c + M)) (fun a ↦ (isOpen_valBall _).vadd a.1)
        fun a ha ↦ Set.mem_iUnion.mpr
          ⟨⟨a, mem_valBallAddSubgroup_iff.mpr ha⟩, ⟨0, zero_mem_valBall _, by simp⟩⟩
      refine Finite.of_surjective (fun a : s ↦ (QuotientAddGroup.mk a.1 : Q)) fun q ↦ ?_
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨a, ha, d, hd, hda⟩ := Set.mem_iUnion₂.mp (hs (mem_valBallAddSubgroup_iff.mp b.2))
      refine ⟨⟨a, ha⟩, QuotientAddGroup.eq.mpr ?_⟩
      simp only [H₂, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg,
        mem_valBallAddSubgroup_iff]
      rw [show -a.1 + b.1 = d by rw [← hda]; simp]; exact hd
    have : Fintype Q := Fintype.ofFinite Q
    let rep : Q → F := fun q ↦ (QuotientAddGroup.mk_surjective q).choose.1
    have hrep_mem : ∀ q : Q, rep q ∈ valBall F (c - n) := fun q ↦
      mem_valBallAddSubgroup_iff.mp (QuotientAddGroup.mk_surjective q).choose.2
    have hrep_mk : ∀ q : Q, QuotientAddGroup.mk (QuotientAddGroup.mk_surjective q).choose = q :=
      fun q ↦ (QuotientAddGroup.mk_surjective q).choose_spec
    let fn : F → ℂ := ((Fintype.card Q : ℂ)⁻¹) •
      ∑ q : Q, ψ (-(rep q * y₀)) • (fun y : F ↦ ψ (rep q * y) * g y)
    have hfn_mem : fn ∈ W := W.smul_mem _ (W.sum_mem fun q _ ↦ W.smul_mem _ (hMod (rep q) hg))
    have hfn_eq : fn = (y₀ +ᵥ valBall F n).indicator g := by
      funext y; simp only [fn, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      by_cases hyM : y ∈ valBall F (-M)
      · have hy_diff : y - y₀ ∈ valBall F (-M) := sub_mem_valBall hyM hy₀
        have hterm : ∀ q : Q, ψ (-(rep q * y₀)) * (ψ (rep q * y) * g y) =
            ψ (rep q * (y - y₀)) * g y := fun q ↦ by
          rw [← mul_assoc, ← AddChar.map_add_eq_mul, show -(rep q * y₀) + rep q * y =
            rep q * (y - y₀) by ring]
        simp_rw [hterm, ← Finset.sum_mul]
        by_cases hy_in : y ∈ y₀ +ᵥ valBall F n
        · rw [Set.indicator_of_mem hy_in]
          have hyn : y - y₀ ∈ valBall F n := by obtain ⟨d, hd, rfl⟩ := hy_in; simpa using hd
          have hall1 : ∀ q : Q, ψ (rep q * (y - y₀)) = 1 := fun q ↦
            hc_triv _ (by simpa [sub_add_cancel] using mul_mem_valBall (hrep_mem q) hyn)
          simp_rw [hall1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
        · rw [Set.indicator_of_notMem hy_in]
          have hyn_not : y - y₀ ∉ valBall F n := fun h ↦ hy_in ⟨y - y₀, h, by simp⟩
          let χy : AddChar Q ℂ :=
            { toFun := fun q ↦ Quotient.liftOn q (fun b : H₁ ↦ ψ (b.1 * (y - y₀))) fun a b hab ↦ by
                have hsub : b.1 - a.1 ∈ valBall F (c + M) := by
                  have h' := QuotientAddGroup.leftRel_apply.mp hab
                  simp only [H₂, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
                    AddSubgroup.coe_neg, mem_valBallAddSubgroup_iff] at h'
                  rwa [show -a.1 + b.1 = b.1 - a.1 by ring] at h'
                have htriv1 : ψ ((b.1 - a.1) * (y - y₀)) = 1 :=
                  hc_triv _ (by simpa using mul_mem_valBall hsub hy_diff)
                rw [show b.1 * (y - y₀) = a.1 * (y - y₀) + (b.1 - a.1) * (y - y₀) by ring,
                  AddChar.map_add_eq_mul, htriv1, mul_one]
              map_zero_eq_one' := by change ψ (0 * (y - y₀)) = 1; simp
              map_add_eq_mul' := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ by
                change ψ ((a.1 + b.1) * (y - y₀)) = ψ (a.1 * (y - y₀)) * ψ (b.1 * (y - y₀))
                rw [add_mul, AddChar.map_add_eq_mul] }
          have hχy_apply : ∀ q : Q, χy q = ψ (rep q * (y - y₀)) := fun q ↦ by
            simpa [χy, rep] using (congrArg χy (hrep_mk q)).symm
          have hχy_ne : ∃ q₀ : Q, χy q₀ ≠ 1 := by
            have hy_ne : y - y₀ ≠ 0 := fun h0 ↦ hyn_not (h0 ▸ zero_mem_valBall n)
            have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ hx₀_ne (h0 ▸ AddChar.map_zero_eq_one ψ)
            let uy : Fˣ := Units.mk0 (y - y₀) hy_ne
            let ux : Fˣ := Units.mk0 x₀ hx₀_ne0
            have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
              exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
            have hv_y : (normalizedValuation F uy).toAdd ≤ n - 1 := by
              by_contra hge; apply hyn_not; rw [mem_valBall_iff_normalizedAbsoluteValue_le]
              change TauCeti.normalizedAbsoluteValue F (uy : F) ≤ _
              rw [normalizedAbsoluteValue_coe]; exact zpow_le_zpow_right₀ hq.le (by omega)
            have hv_x : c - 1 ≤ (normalizedValuation F ux).toAdd := by
              have hle := mem_valBall_iff_normalizedAbsoluteValue_le.mp hx₀_ball
              change TauCeti.normalizedAbsoluteValue F (ux : F) ≤ _ at hle
              rw [normalizedAbsoluteValue_coe] at hle
              by_contra hlt; exact not_lt_of_ge hle (zpow_lt_zpow_right₀ hq (by omega))
            have hb₀ : x₀ * (y - y₀)⁻¹ ∈ valBall F (c - n) := by
              rw [mem_valBall_iff_normalizedAbsoluteValue_le]
              change TauCeti.normalizedAbsoluteValue F ((ux * uy⁻¹ : Fˣ) : F) ≤ _
              rw [normalizedAbsoluteValue_coe, map_mul, map_inv, toAdd_mul, toAdd_inv]
              exact zpow_le_zpow_right₀ hq.le (by omega)
            refine ⟨QuotientAddGroup.mk ⟨x₀ * (y - y₀)⁻¹, mem_valBallAddSubgroup_iff.mpr hb₀⟩, ?_⟩
            change ψ (x₀ * (y - y₀)⁻¹ * (y - y₀)) ≠ 1
            rwa [inv_mul_cancel_right₀ hy_ne]
          have hsum0 : ∑ q : Q, ψ (rep q * (y - y₀)) = 0 := by
            simp_rw [← hχy_apply]; exact sum_addChar_eq_zero_of_ne_one χy hχy_ne
          rw [hsum0, zero_mul, mul_zero]
      · have hdisj : y ∉ y₀ +ᵥ valBall F n := fun ⟨d, hd, hdy⟩ ↦
          hyM (hdy ▸ add_mem_valBall hy₀ (valBall_antitone (by omega) hd))
        rw [Set.indicator_of_notMem hdisj, hsupp y hyM]; simp
    exact hfn_eq ▸ hfn_mem
  · have hdisj : (y₀ +ᵥ valBall F n).indicator g = 0 := funext fun y ↦ by
      by_cases hy : y ∈ y₀ +ᵥ valBall F n
      · rw [Set.indicator_of_mem hy, hsupp y fun hyM ↦ by
          obtain ⟨d, hd, rfl⟩ := hy
          exact hy₀ ((show y₀ = (y₀ + d) - d by ring) ▸
            sub_mem_valBall hyM (valBall_antitone (by omega) hd))]; rfl
      · rw [Set.indicator_of_notMem hy]; rfl
    rw [hdisj]; exact W.zero_mem

/-- Classification of $B_2$-invariant subspaces of `schwartzSpace F`: any subspace closed under
translations and nonzero dilations is $\{0\}$, the zero-integral subspace with respect to
`haarMeasure F`, or the full Schwartz space. -/
theorem subspace_localSchwartz_trichotomy [MeasurableSpace F] [BorelSpace F]
    (U : Submodule ℂ (F → ℂ)) (hU_sub : ∀ φ ∈ U, φ ∈ schwartzSpace F)
    (hT : ∀ (b : F) {φ : F → ℂ}, φ ∈ U → (fun x ↦ φ (x + b)) ∈ U)
    (hD : ∀ (t : Fˣ) {φ : F → ℂ}, φ ∈ U → (fun x ↦ φ ((t : F) * x)) ∈ U) :
    U = ⊥ ∨ (∀ φ : F → ℂ, φ ∈ U ↔ φ ∈ schwartzSpace F ∧ ∫ x, φ x ∂(haarMeasure F) = 0) ∨
      ∀ φ : F → ℂ, φ ∈ schwartzSpace F → φ ∈ U := by
  obtain ⟨ψ, hψ⟩ := exists_isSmoothUnitaryChar (F := F)
  let W : Submodule ℂ (F → ℂ) :=
    { carrier := {h : F → ℂ | ∃ φ ∈ U, h = fourier1D ψ φ}
      zero_mem' := ⟨0, U.zero_mem, funext fun y ↦ (fourier1D_zero ψ y).symm⟩
      add_mem' := by
        rintro _ _ ⟨φ₁, h₁, rfl⟩ ⟨φ₂, h₂, rfl⟩
        exact ⟨φ₁ + φ₂, U.add_mem h₁ h₂, funext fun y ↦
          (fourier1D_add hψ (hU_sub _ h₁) (hU_sub _ h₂) y).symm⟩
      smul_mem' := by
        rintro c _ ⟨φ, hφ, rfl⟩
        exact ⟨c • φ, U.smul_mem c hφ, funext fun y ↦ (fourier1D_smul ψ c φ y).symm⟩ }
  have hW_sub : ∀ g ∈ W, g ∈ schwartzSpace F := by
    rintro _ ⟨φ, hφ, rfl⟩; exact fourier1D_mem_schwartz hψ (hU_sub _ hφ)
  have hW_mod : ∀ (b : F) {g : F → ℂ}, g ∈ W → (fun y ↦ ψ (b * y) * g y) ∈ W := by
    rintro b _ ⟨φ, hφ, rfl⟩
    refine ⟨fun x ↦ φ (x + (-b)), hT (-b) hφ, funext fun y ↦ ?_⟩
    rw [fourier1D_translate, show -(-b * y) = b * y by ring]
  have hW_dil : ∀ (t : Fˣ) {g : F → ℂ}, g ∈ W → (fun y ↦ g ((t : F) * y)) ∈ W := by
    rintro t _ ⟨φ, hφ, rfl⟩
    let c : ℂ := ((TauCeti.normalizedAbsoluteValue F ((t⁻¹ : Fˣ) : F) : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      have hq : TauCeti.normalizedAbsoluteValue F ((t⁻¹ : Fˣ) : F) ≠ 0 :=
        (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr t⁻¹.ne_zero
      exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast hq)
    refine ⟨c • (fun x ↦ φ (((t⁻¹ : Fˣ) : F) * x)), U.smul_mem c (hD t⁻¹ hφ), funext fun y ↦ ?_⟩
    rw [fourier1D_smul, fourier1D_dilate, inv_inv, ← mul_assoc]
    have hcc : c * ((TauCeti.normalizedAbsoluteValue F ((t⁻¹ : Fˣ) : F) : ℝ)⁻¹ : ℂ) = 1 := by
      simpa [c, Complex.ofReal_inv] using mul_inv_cancel₀ hc
    rw [hcc, one_mul]
  by_cases hWbot : W = ⊥
  · left; ext φ; simp only [Submodule.mem_bot]
    refine ⟨fun hφ ↦ fourier1D_injective hψ (hU_sub _ hφ) (schwartzSpace F).zero_mem ?_,
      fun h0 ↦ h0 ▸ U.zero_mem⟩
    have h0 : fourier1D ψ φ = 0 := (Submodule.mem_bot ℂ).mp (hWbot ▸ ⟨φ, hφ, rfl⟩)
    rw [h0]; funext y; exact (fourier1D_zero ψ y).symm
  have hW_nontriv : ∃ g ∈ W, ∃ y₀ : F, y₀ ≠ 0 ∧ g y₀ ≠ 0 := by
    obtain ⟨g, hgW, hg0⟩ : ∃ g ∈ W, g ≠ 0 := by
      by_contra h; push Not at h; exact hWbot ((Submodule.eq_bot_iff _).mpr h)
    by_cases hex : ∃ y₀ : F, y₀ ≠ 0 ∧ g y₀ ≠ 0
    · exact ⟨g, hgW, hex⟩
    · push Not at hex
      have h0 : g 0 = 0 := by
        obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
        obtain ⟨k, hk⟩ := exists_valBall_subset_of_mem_nhds_zero
          ((mem_schwartzSpace_iff.mp (hW_sub g hgW)).1.eventually_eq 0)
        have hϖ_val : normalizedValuation F ϖ = .ofAdd 1 := by
          rw [TauCeti.isUniformizer_def] at hϖ; exact hϖ
        have hx_mem : ((ϖ ^ k : Fˣ) : F) ∈ valBall F k := by
          rw [valBall_eq_smul_integer hϖ_val k]; exact ⟨1, one_mem _, by simp⟩
        rw [← (hk hx_mem : g ((ϖ ^ k : Fˣ) : F) = g 0)]
        exact hex _ (ϖ ^ k).ne_zero
      exfalso; apply hg0; funext y
      by_cases hy : y = 0
      · exact hy ▸ h0
      · exact hex y hy
  have hpunct_sub : ∀ f : F → ℂ, f ∈ puncturedSchwartzSpace F → f ∈ W := by
    obtain ⟨g, hgW, y₀, hy₀, hgy₀⟩ := hW_nontriv
    have hnhds_y₀ : (fun d : F ↦ y₀ + d) ⁻¹' {y : F | g y = g y₀} ∈ 𝓝 (0 : F) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa only [Pi.add_apply, id_eq, add_zero] using
          Filter.eventually_iff.mp ((mem_schwartzSpace_iff.mp (hW_sub g hgW)).1.eventually_eq y₀))
    obtain ⟨n₀, hn₀⟩ := exists_valBall_subset_of_mem_nhds_zero hnhds_y₀
    have hind_y₀ : ∀ n : ℤ, n₀ ≤ n → (y₀ +ᵥ valBall F n).indicator (fun _ ↦ (1 : ℂ)) ∈ W := by
      intro n hn
      have h1 := indicator_mem_of_mod_invariant hψ hW_sub hW_mod hgW y₀ n
      have hsc : (y₀ +ᵥ valBall F n).indicator (fun _ ↦ (1 : ℂ)) =
          (g y₀)⁻¹ • (y₀ +ᵥ valBall F n).indicator g := funext fun y ↦ by
        by_cases hy : y ∈ y₀ +ᵥ valBall F n
        · obtain ⟨d, hd, rfl⟩ := hy
          have hgd : g (y₀ + d) = g y₀ := hn₀ (valBall_antitone hn hd)
          change (y₀ +ᵥ valBall F n).indicator (fun _ ↦ (1 : ℂ)) (y₀ + d) =
            (g y₀)⁻¹ * (y₀ +ᵥ valBall F n).indicator g (y₀ + d)
          have hmem : y₀ + d ∈ y₀ +ᵥ valBall F n := ⟨d, hd, rfl⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hgd, inv_mul_cancel₀ hgy₀]
        · simp [Set.indicator_of_notMem hy]
      exact hsc ▸ W.smul_mem _ h1
    let uy : Fˣ := Units.mk0 y₀ hy₀
    have hind_ball : ∀ (z : F) (hz : z ≠ 0) (m : ℤ),
        n₀ - (normalizedValuation F (uy * (Units.mk0 z hz)⁻¹)).toAdd ≤ m →
        (z +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ)) ∈ W := by
      intro z hz m hm
      let ta : Fˣ := uy * (Units.mk0 z hz)⁻¹
      have hdil := hW_dil ta (hind_y₀ (m +
        (normalizedValuation F ta).toAdd) (by dsimp only [ta]; omega))
      have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
        exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
      have hta_z : (ta : F) * z = y₀ := by simp [ta, uy, inv_mul_cancel_right₀ hz]
      have hset : (fun x : F ↦
          (y₀ +ᵥ valBall F (m + (normalizedValuation F ta).toAdd)).indicator
            (fun _ ↦ (1 : ℂ)) ((ta : F) * x)) =
          (z +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ)) := funext fun x ↦ by
        have hiff : (ta : F) * x ∈ y₀ +ᵥ valBall F (m + (normalizedValuation F ta).toAdd) ↔
            x ∈ z +ᵥ valBall F m := by
          have hdiff : (ta : F) * x - y₀ = (ta : F) * (x - z) := by rw [← hta_z]; ring
          refine ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨x - z, ?_, add_sub_cancel z x⟩, fun ⟨w, hw, hwx⟩ ↦
            ⟨(ta : F) * w, ?_, by rw [← hwx]; change y₀ + (ta : F) * w =
              (ta : F) * (z + w); rw [mul_add, hta_z]⟩⟩
          · have h1 : (ta : F) * (x - z) ∈
                valBall F (m + (normalizedValuation F ta).toAdd) := by
              rw [← hdiff, ← hwx]; simpa using hw
            rw [mem_valBall_iff_normalizedAbsoluteValue_le] at h1 ⊢
            rw [map_mul, normalizedAbsoluteValue_coe] at h1
            have hle := mul_le_mul_of_nonneg_left h1
              (zero_le (a := (Nat.card 𝓀[F] : ℚ≥0) ^ (normalizedValuation F ta).toAdd))
            rw [← mul_assoc, ← zpow_add₀ (zero_lt_one.trans hq).ne', add_neg_cancel, zpow_zero,
              one_mul, ← zpow_add₀ (zero_lt_one.trans hq).ne'] at hle
            simpa [neg_add, add_assoc] using hle
          · rw [mem_valBall_iff_normalizedAbsoluteValue_le, map_mul,
              normalizedAbsoluteValue_coe]
            have hprod := mul_le_mul_of_nonneg_left
              (mem_valBall_iff_normalizedAbsoluteValue_le.mp hw)
              (zero_le (a := (Nat.card 𝓀[F] : ℚ≥0) ^ (-(normalizedValuation F ta).toAdd)))
            rw [← zpow_add₀ (zero_lt_one.trans hq).ne'] at hprod
            simpa [neg_add, add_comm] using hprod
        by_cases hx : x ∈ z +ᵥ valBall F m
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
      exact hset ▸ hdil
    intro f hf
    have hf_s : f ∈ schwartzSpace F := (mem_puncturedSchwartzSpace_iff.mp hf).1
    have hlc := (mem_schwartzSpace_iff.mp hf_s).1
    have hcs := (mem_schwartzSpace_iff.mp hf_s).2
    have hloc : ∀ x ∈ tsupport f, ∃ k : ℕ,
        (∃ hx : x ≠ 0, (normalizedValuation F (Units.mk0 x hx)).toAdd < (k : ℤ) ∧
          n₀ - (normalizedValuation F (uy * (Units.mk0 x hx)⁻¹)).toAdd ≤ (k : ℤ)) ∧
        ∀ y ∈ x +ᵥ valBall F (k : ℤ), f y = f x := fun x hx ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ (mem_puncturedSchwartzSpace_iff.mp hf).2 (h0 ▸ hx)
      have hnx : (fun d : F ↦ x + d) ⁻¹' {y : F | f y = f x} ∈ 𝓝 (0 : F) :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa only [Pi.add_apply, id_eq, add_zero] using
            Filter.eventually_iff.mp (hlc.eventually_eq x))
      obtain ⟨k₀, hk₀⟩ := exists_valBall_subset_of_mem_nhds_zero hnx
      let k : ℕ := (max (max k₀ ((normalizedValuation F (Units.mk0 x hx0)).toAdd + 1))
        (n₀ - (normalizedValuation F (uy * (Units.mk0 x hx0)⁻¹)).toAdd)).toNat
      refine ⟨k, ⟨hx0, by omega, by omega⟩, fun y ⟨d, hd, hdy⟩ ↦ ?_⟩
      simpa [← hdy] using hk₀ (valBall_antitone (by omega) hd)
    choose k hk_lt hk_eq using fun x : tsupport f ↦ hloc x.1 x.2
    obtain ⟨s, hs⟩ := hcs.elim_finite_subcover
      (fun x : tsupport f ↦ x.1 +ᵥ valBall F (k x : ℤ))
      (fun x ↦ (isOpen_valBall _).vadd x.1)
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨0, zero_mem_valBall _, by simp⟩⟩
    let m : ℤ := (s.sup k : ℕ)
    obtain ⟨t, ht_in, ht_disj, ht_cov⟩ := exists_coset_representatives_valBall hcs m
    have hf_sum : f = ∑ a ∈ t, f a • (a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ)) := by
      funext y; rw [Finset.sum_apply]
      by_cases hy : y ∈ tsupport f
      · obtain ⟨a, ha, hya⟩ := ht_cov y hy
        rw [Finset.sum_eq_single a]
        · rw [Pi.smul_apply, Set.indicator_of_mem hya, smul_eq_mul, mul_one]
          obtain ⟨x, hx_s, d₁, hd₁, hdy₁⟩ := Set.mem_iUnion₂.mp (hs hy)
          have hkm : (k x : ℤ) ≤ m := Int.ofNat_le.mpr (Finset.le_sup hx_s)
          have hax : a ∈ x.1 +ᵥ valBall F (k x : ℤ) :=
            ⟨d₁ - (y - a), sub_mem_valBall hd₁ (valBall_antitone hkm
              (by obtain ⟨d', hd', h⟩ := hya; rw [← h]; simpa using hd')),
              by rw [← hdy₁]; simp; ring⟩
          rw [hk_eq x y ⟨d₁, hd₁, hdy₁⟩, hk_eq x a hax]
        · intro b hb hba
          rw [Pi.smul_apply, Set.indicator_of_notMem
            (Set.disjoint_left.mp (ht_disj a ha b hb hba.symm) hya) _, smul_zero]
        · exact fun hna ↦ absurd ha hna
      · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [hfy]; symm; refine Finset.sum_eq_zero fun a ha ↦ ?_
        by_cases hya : y ∈ a +ᵥ valBall F m
        · obtain ⟨z, hz, hza⟩ := ht_in a ha
          obtain ⟨x, hx_s, d₁, hd₁, hdz₁⟩ := Set.mem_iUnion₂.mp (hs hz)
          have hkm : (k x : ℤ) ≤ m := Int.ofNat_le.mpr (Finset.le_sup hx_s)
          have hza_k : z - a ∈ valBall F (k x : ℤ) := valBall_antitone hkm hza
          have hax : a ∈ x.1 +ᵥ valBall F (k x : ℤ) :=
            ⟨d₁ - (z - a), sub_mem_valBall hd₁ hza_k, by rw [← hdz₁]; simp; ring⟩
          obtain ⟨d₂, hd₂, hdy₂⟩ := hya
          have hyx : y ∈ x.1 +ᵥ valBall F (k x : ℤ) :=
            ⟨d₁ - (z - a) + d₂, add_mem_valBall (sub_mem_valBall hd₁ hza_k)
              (valBall_antitone hkm hd₂), by rw [← hdy₂, ← hdz₁]; simp; ring⟩
          simp [hk_eq x a hax, ← hk_eq x y hyx, hfy]
        · simp [Set.indicator_of_notMem hya]
    rw [hf_sum]
    refine W.sum_mem fun a ha ↦ ?_
    by_cases hfa : f a = 0
    · simp [hfa, W.zero_mem]
    · obtain ⟨z, hz, hza⟩ := ht_in a ha
      obtain ⟨x, hx_s, d₁, hd₁, hdz₁⟩ := Set.mem_iUnion₂.mp (hs hz)
      have hkm : (k x : ℤ) ≤ m := Int.ofNat_le.mpr (Finset.le_sup hx_s)
      obtain ⟨hx0, hkx_lt, hkx_n0⟩ := hk_lt x
      have hdiff : a - x.1 ∈ valBall F (k x : ℤ) :=
        (show a - x.1 = d₁ - (z - a) by rw [← hdz₁]; simp; ring) ▸
          sub_mem_valBall hd₁ (valBall_antitone hkm hza)
      obtain ⟨ha0_ne, hv_a⟩ := val_add_eq_of_lt hx0 hkx_lt hdiff
      have ha_eq : x.1 + (a - x.1) = a := add_sub_cancel _ _
      have hval_eq : (normalizedValuation F (uy * (Units.mk0 a (ha_eq ▸ ha0_ne))⁻¹)).toAdd =
          (normalizedValuation F (uy * (Units.mk0 x.1 hx0)⁻¹)).toAdd := by
        have heq : Units.mk0 a (ha_eq ▸ ha0_ne) = Units.mk0 (x.1 + (a - x.1)) ha0_ne :=
          Units.ext ha_eq.symm
        simp [heq, map_mul, map_inv, hv_a]
      exact W.smul_mem _ (hind_ball a (ha_eq ▸ ha0_ne) m (by omega))
  by_cases hall0 : ∀ g ∈ W, g 0 = 0
  · right; left; intro φ
    refine ⟨fun hφ ↦ ⟨hU_sub _ hφ, ?_⟩, fun ⟨hφ_s, hφ_int⟩ ↦ ?_⟩
    · have h0 : fourier1D ψ φ 0 = 0 := hall0 _ ⟨φ, hφ, rfl⟩
      simpa [fourier1D_def] using h0
    · have hF_p : fourier1D ψ φ ∈ puncturedSchwartzSpace F := by
        rw [mem_puncturedSchwartzSpace_iff_apply_zero (fourier1D_mem_schwartz hψ hφ_s)]
        simpa [fourier1D_def] using hφ_int
      obtain ⟨φ', hφ'U, hEq⟩ := hpunct_sub _ hF_p
      exact (fourier1D_injective hψ hφ_s (hU_sub _ hφ'U) hEq) ▸ hφ'U
  · right; right; push Not at hall0
    obtain ⟨g₀, hg₀W, hg₀0⟩ := hall0
    intro φ hφ_s
    let g : F → ℂ := fourier1D ψ φ
    have hdiff_p : g - (g 0 / g₀ 0) • g₀ ∈ puncturedSchwartzSpace F := by
      rw [mem_puncturedSchwartzSpace_iff_apply_zero
        (sub_mem (fourier1D_mem_schwartz hψ hφ_s) (Submodule.smul_mem _ _ (hW_sub _ hg₀W)))]
      change g 0 - (g 0 / g₀ 0) * g₀ 0 = 0; rw [div_mul_cancel₀ _ hg₀0, sub_self]
    obtain ⟨φ', hφ'U, hEq⟩ : g ∈ W := by
      simpa [sub_add_cancel] using W.add_mem (hpunct_sub _ hdiff_p) (W.smul_mem (g 0 / g₀ 0) hg₀W)
    exact (fourier1D_injective hψ hφ_s (hU_sub _ hφ'U) hEq) ▸ hφ'U

end BorelSchwartzClassification

end ZelevinskyLanglands
