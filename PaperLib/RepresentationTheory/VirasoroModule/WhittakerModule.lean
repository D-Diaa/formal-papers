module

public import Mathlib.Data.Finsupp.Order
public import PaperLib.RepresentationTheory.VirasoroModule.WhittakerPBW

/-!
# Simplicity of Generalized, Lü–Guo–Zhao, and Ondrus–Wiesner Whittaker Modules

Building on the relative PBW basis `whittakerPosPBWEquiv` of `WhittakerPosModule K k S lam`, this
file proves top-mode injectivity and irreducibility for generalized positive-part Whittaker modules
and their induced Virasoro modules:

## Main declarations

* `lie_top_whittakerPosMonomial` and `injective_toEnd_top_whittakerPosModule`: under
  `IsWhittakerCharCompatible` and `IsWhittakerNonzeroTop`, `l_k` acts injectively on
  `WhittakerPosModule K k S lam`.
* `isIrreducible_whittakerPosModule` and `isIrreducible_inducedCentral_whittakerPosModule`: under
  `IsWhittakerCharCompatible`, `IsWhittakerNonzeroTop`, and `IsWhittakerPaired`, `Q_{S, lam}` is
  irreducible over `nonnegSubalgebra K` and `InducedCentral K θ Q_{S, lam}` is irreducible over
  `VirasoroAlgebra K`.
* `LGZWhittakerModule`, `OndrusWiesnerModule`, `isIrreducible_inducedCentral_whittaker_five_245`,
  and `isIrreducible_inducedCentral_whittaker_eight_34678`: half-interval, degree-2, and sparse
  paired Whittaker families.
-/

public section

namespace VirasoroAlgebra

section TopModeAndLemma10

private lemma end_sub_smul_one_pow_apply {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (c : K) (a : ℕ) (w : V) :
    ((f - c • (1 : Module.End K V)) ^ a) w =
      ∑ j ∈ Finset.range (a + 1),
        ((a.choose j : K) * (-c) ^ (a - j)) • (f ^ j) w := by
  have hcomm : Commute f ((-c) • (1 : Module.End K V)) :=
    (Commute.one_right f).smul_right (-c)
  rw [sub_eq_add_neg, ← neg_smul, hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, one_pow, mul_apply_eq_comp, mul_apply_eq_comp]
  change (f ^ j) (((-c) ^ (a - j) • (1 : Module.End K V))
    (((a.choose j : ℕ) • (1 : Module.End K V)) w)) = _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self,
    map_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]

private lemma lt_zeroFreeIdx_false {K : Type*} [Zero K] {k : ℕ} {S : Finset ℕ} {lam : ℕ → K}
    (hcompat : IsWhittakerCharCompatible k S lam)
    {q : FreeIdx k S} (hq : q < zeroFreeIdx hcompat) : False := by
  have hq0 : q.1 < (zeroFreeIdx hcompat).1 := hq
  rw [coe_zeroFreeIdx] at hq0
  exact Nat.not_lt_zero q.1 hq0

variable {K : Type*} [Field K] [CharZero K] {k : ℕ} {S : Finset ℕ} {lam : ℕ → K}

private lemma single_zeroFreeIdx_add_erase_eq_monomial
    (hcompat : IsWhittakerCharCompatible k S lam) (α : FreeExp k S) (j : ℕ) :
    (LieModule.toEnd K (nonnegSubalgebra K) (WhittakerPosModule K k S lam)
        (nonnegGen K 0) ^ j)
      (whittakerPosMonomial K k S lam (α.erase (zeroFreeIdx hcompat))) =
    whittakerPosMonomial K k S lam
      (Finsupp.single (zeroFreeIdx hcompat) j + α.erase (zeroFreeIdx hcompat)) := by
  let z₀ := zeroFreeIdx hcompat
  let γ := Finsupp.single z₀ j + α.erase z₀
  have hmin : ∀ q : FreeIdx k S, q < z₀ → γ q = 0 := fun _ hq ↦
    False.elim (lt_zeroFreeIdx_false hcompat hq)
  have hγ_z : γ z₀ = j := by simp [γ]
  have hγ_er : γ.erase z₀ = α.erase z₀ := by
    ext r
    by_cases hr : r = z₀
    · subst hr; simp
    · simp [γ, Finsupp.erase_ne hr]
  have hfac := whittakerPosMonomial_eq_pow_min_erase (K := K) (lam := lam) hmin
  rw [coe_zeroFreeIdx, hγ_z, hγ_er] at hfac
  exact hfac.symm

/-- Exact PBW expansion of `l_k` on `whittakerPosMonomial α` when `k ∈ S`:
`l_k (l_0^a u) = lam k • (l_0 - k)^a u`. -/
theorem lie_top_whittakerPosMonomial (hcompat : IsWhittakerCharCompatible k S lam)
    (hkS : k ∈ S) (α : FreeExp k S) :
    ⁅nonnegGen K k, whittakerPosMonomial K k S lam α⁆ =
      ∑ j ∈ Finset.range (α (zeroFreeIdx hcompat) + 1),
        (lam k * ((α (zeroFreeIdx hcompat)).choose j : K) *
            (-(k : K)) ^ (α (zeroFreeIdx hcompat) - j)) •
          whittakerPosMonomial K k S lam
            (Finsupp.single (zeroFreeIdx hcompat) j + α.erase (zeroFreeIdx hcompat)) := by
  let z₀ := zeroFreeIdx hcompat
  have hmin₀ : ∀ q : FreeIdx k S, q < z₀ → α q = 0 := fun _ hq ↦
    False.elim (lt_zeroFreeIdx_false hcompat hq)
  rw [whittakerPosMonomial_eq_pow_min_erase hmin₀, coe_zeroFreeIdx, lie_pow_toEnd_nonnegGen_zero]
  have herase_k : ⁅nonnegGen K k, whittakerPosMonomial K k S lam (α.erase z₀)⁆ =
      lam k • whittakerPosMonomial K k S lam (α.erase z₀) := by
    refine lie_whittakerPosMonomial_of_add_gt hkS fun r hr ↦ ?_
    have hr_ne : r ≠ z₀ := fun h ↦ by
      rw [h] at hr
      exact (Finsupp.mem_support_iff.mp hr) Finsupp.erase_same
    have hr1 : 1 ≤ r.1 := by
      by_contra h0
      exact hr_ne (Subtype.ext (by rw [coe_zeroFreeIdx]; omega))
    omega
  rw [herase_k, map_smul, end_sub_smul_one_pow_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_assoc, single_zeroFreeIdx_add_erase_eq_monomial hcompat α j]

private lemma single_add_erase_eq_iff (z₀ : FreeIdx k S) (α β : FreeExp k S) (j : ℕ) :
    Finsupp.single z₀ j + α.erase z₀ = β ↔ j = β z₀ ∧ α.erase z₀ = β.erase z₀ := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    ext r
    by_cases hr : r = z₀
    · subst hr; simp
    · simp [Finsupp.erase_ne hr]
  · rintro ⟨rfl, her⟩
    rw [her, Finsupp.single_add_erase]

private lemma sum_pbwEquiv_monomial (hcompat : IsWhittakerCharCompatible k S lam)
    (v : WhittakerPosModule K k S lam) :
    v = ∑ α ∈ (whittakerPosPBWEquiv hcompat v).support,
      (whittakerPosPBWEquiv hcompat v α) • whittakerPosMonomial K k S lam α := by
  apply (whittakerPosPBWEquiv hcompat).injective
  rw [map_sum]
  conv_lhs => rw [← Finsupp.sum_single (whittakerPosPBWEquiv hcompat v), Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, whittakerPosPBWEquiv_monomial, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma pbwEquiv_smul_monomial_apply (hcompat : IsWhittakerCharCompatible k S lam)
    (c : K) (α β : FreeExp k S) :
    whittakerPosPBWEquiv hcompat (c • whittakerPosMonomial K k S lam α) β =
      if α = β then c else 0 := by
  rw [map_smul, whittakerPosPBWEquiv_monomial, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]

/-- **Injectivity of `l_k` on `WhittakerPosModule K k S lam`**:
under Conditions `(I)` and `(II)`, `l_k` acts injectively on `WhittakerPosModule K k S lam`. -/
theorem injective_toEnd_top_whittakerPosModule
    (hcompat : IsWhittakerCharCompatible k S lam)
    (htop : IsWhittakerNonzeroTop k S lam) :
    Function.Injective
      (LieModule.toEnd K (nonnegSubalgebra K) (WhittakerPosModule K k S lam) (nonnegGen K k)) := by
  classical
  obtain ⟨hkS, hlamk⟩ := isWhittakerNonzeroTop_def.mp htop
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv_ker
  by_contra hv_ne
  rw [LinearMap.mem_ker] at hv_ker
  have hf_ne : (whittakerPosPBWEquiv hcompat v).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦
      hv_ne ((whittakerPosPBWEquiv hcompat).injective
        (h0.trans (map_zero (whittakerPosPBWEquiv hcompat)).symm))
  let z₀ := zeroFreeIdx hcompat
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ :=
    Finset.exists_max_image (whittakerPosPBWEquiv hcompat v).support (fun α ↦ α z₀) hf_ne
  have hcoord : whittakerPosPBWEquiv hcompat ⁅nonnegGen K k, v⁆ α₀ =
      (whittakerPosPBWEquiv hcompat v α₀) * lam k := by
    conv_lhs =>
      rw [sum_pbwEquiv_monomial hcompat v, lie_sum, map_sum,
        ← Finsupp.lapply_apply (R := K) α₀, map_sum]
    rw [Finset.sum_eq_single α₀]
    · rw [Finsupp.lapply_apply, lie_smul, lie_top_whittakerPosMonomial hcompat hkS α₀,
        Finset.smul_sum, map_sum, ← Finsupp.lapply_apply (R := K) α₀, map_sum,
        Finset.sum_eq_single (α₀ z₀)]
      · rw [Finsupp.lapply_apply, smul_smul, Finsupp.single_add_erase,
          pbwEquiv_smul_monomial_apply, ite_eq_left rfl, Nat.choose_self, Nat.cast_one, mul_one,
          tsub_self, pow_zero, mul_one]
      · intro j _ hj_ne
        rw [Finsupp.lapply_apply, smul_smul, pbwEquiv_smul_monomial_apply, ite_eq_right]
        intro heq
        exact hj_ne ((single_add_erase_eq_iff z₀ α₀ α₀ j).mp heq).1
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    · intro α hα hα_ne
      rw [Finsupp.lapply_apply, lie_smul, lie_top_whittakerPosMonomial hcompat hkS α,
        Finset.smul_sum, map_sum, ← Finsupp.lapply_apply (R := K) α₀, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finsupp.lapply_apply, smul_smul, pbwEquiv_smul_monomial_apply, ite_eq_right]
      intro heq
      obtain ⟨hj_eq, her_eq⟩ := (single_add_erase_eq_iff z₀ α α₀ j).mp heq
      have hj_le : j ≤ α z₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmax_le : α z₀ ≤ α₀ z₀ := hα₀_max α hα
      have hz_eq : α z₀ = α₀ z₀ := by omega
      apply hα_ne
      rw [← Finsupp.single_add_erase z₀ α, ← Finsupp.single_add_erase z₀ α₀, hz_eq, her_eq]
    · intro hnot; exact absurd hα₀_mem hnot
  have hzero : whittakerPosPBWEquiv hcompat ⁅nonnegGen K k, v⁆ α₀ = 0 := by
    change whittakerPosPBWEquiv hcompat
      ((LieModule.toEnd K (nonnegSubalgebra K) _ (nonnegGen K k)) v) α₀ = 0
    rw [hv_ker, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hα₀_mem) hlamk (hcoord.symm.trans hzero)

private lemma sub_top_whittakerPosMonomial (hcompat : IsWhittakerCharCompatible k S lam)
    (hkS : k ∈ S) (α : FreeExp k S) :
    ⁅nonnegGen K k, whittakerPosMonomial K k S lam α⁆ -
        lam k • whittakerPosMonomial K k S lam α =
      ∑ j ∈ Finset.range (α (zeroFreeIdx hcompat)),
        (lam k * ((α (zeroFreeIdx hcompat)).choose j : K) *
            (-(k : K)) ^ (α (zeroFreeIdx hcompat) - j)) •
          whittakerPosMonomial K k S lam
            (Finsupp.single (zeroFreeIdx hcompat) j + α.erase (zeroFreeIdx hcompat)) := by
  rw [lie_top_whittakerPosMonomial hcompat hkS α, Finset.sum_range_succ,
    Nat.choose_self, Nat.cast_one, mul_one, tsub_self, pow_zero, mul_one,
    Finsupp.single_add_erase, add_sub_cancel_right]

private lemma exists_zeroFree_eq_zero_in_submodule
    (hcompat : IsWhittakerCharCompatible k S lam)
    (htop : IsWhittakerNonzeroTop k S lam)
    {P : LieSubmodule K (nonnegSubalgebra K) (WhittakerPosModule K k S lam)}
    {v : WhittakerPosModule K k S lam} (hvP : v ∈ P) (hv_ne : v ≠ 0) :
    ∃ w ∈ P, w ≠ 0 ∧
      ∀ α ∈ (whittakerPosPBWEquiv hcompat w).support, α (zeroFreeIdx hcompat) = 0 := by
  classical
  obtain ⟨hkS, hlamk⟩ := isWhittakerNonzeroTop_def.mp htop
  have hk1 : 1 ≤ k := ((isWhittakerCharCompatible_def.mp hcompat).1 k hkS).1
  let z₀ := zeroFreeIdx hcompat
  suffices ∀ (M₀ : ℕ) (u : WhittakerPosModule K k S lam), u ∈ P → u ≠ 0 →
      (∀ α ∈ (whittakerPosPBWEquiv hcompat u).support, α z₀ ≤ M₀) →
      ∃ w ∈ P, w ≠ 0 ∧ ∀ α ∈ (whittakerPosPBWEquiv hcompat w).support, α z₀ = 0 by
    exact this ((whittakerPosPBWEquiv hcompat v).support.sup fun α ↦ α z₀) v hvP hv_ne
      fun α hα ↦ Finset.le_sup (f := fun β : FreeExp k S ↦ β z₀) hα
  intro M₀
  induction M₀ with
  | zero =>
    intro u huP hu_ne hle
    exact ⟨u, huP, hu_ne, fun α hα ↦ Nat.eq_zero_of_le_zero (hle α hα)⟩
  | succ M₀ ih =>
    intro u huP hu_ne hle
    by_cases hle' : ∀ α ∈ (whittakerPosPBWEquiv hcompat u).support, α z₀ ≤ M₀
    · exact ih u huP hu_ne hle'
    · push Not at hle'
      obtain ⟨α₀, hα₀_mem, hα₀_gt⟩ := hle'
      have hα₀_eq : α₀ z₀ = M₀ + 1 := le_antisymm (hle α₀ hα₀_mem) hα₀_gt
      let u' := ⁅nonnegGen K k, u⁆ - lam k • u
      have hu'P : u' ∈ P := P.sub_mem (P.lie_mem huP) (P.smul_mem _ huP)
      have hu'_exp : u' = ∑ α ∈ (whittakerPosPBWEquiv hcompat u).support,
          ∑ j ∈ Finset.range (α z₀),
            ((whittakerPosPBWEquiv hcompat u α) *
              (lam k * ((α z₀).choose j : K) * (-(k : K)) ^ (α z₀ - j))) •
              whittakerPosMonomial K k S lam (Finsupp.single z₀ j + α.erase z₀) := by
        dsimp [u']
        conv_lhs =>
          rw [sum_pbwEquiv_monomial hcompat u, lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [lie_smul, smul_comm (lam k), ← smul_sub, sub_top_whittakerPosMonomial hcompat hkS α,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      have hu'_bound : ∀ β ∈ (whittakerPosPBWEquiv hcompat u').support, β z₀ ≤ M₀ :=
        fun β hβ ↦ by
          by_contra hgt
          have hzero : whittakerPosPBWEquiv hcompat u' β = 0 := by
            rw [hu'_exp, map_sum, ← Finsupp.lapply_apply (R := K) β, map_sum]
            refine Finset.sum_eq_zero fun α hα ↦ ?_
            rw [Finsupp.lapply_apply, map_sum, ← Finsupp.lapply_apply (R := K) β, map_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_right]
            intro heq
            have hj_eq := ((single_add_erase_eq_iff z₀ α β j).mp heq).1
            have hj_lt := Finset.mem_range.mp hj
            have hα_le := hle α hα
            omega
          exact (Finsupp.mem_support_iff.mp hβ) hzero
      have hu'_ne : u' ≠ 0 := by
        let β₀ := Finsupp.single z₀ M₀ + α₀.erase z₀
        intro h0
        have hval : whittakerPosPBWEquiv hcompat u' β₀ = 0 := by
          rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [hu'_exp, map_sum, ← Finsupp.lapply_apply (R := K) β₀, map_sum,
          Finset.sum_eq_single α₀] at hval
        · rw [Finsupp.lapply_apply, map_sum, ← Finsupp.lapply_apply (R := K) β₀, map_sum,
            Finset.sum_eq_single M₀] at hval
          · rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_left rfl, hα₀_eq,
              Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one] at hval
            have hc1 : whittakerPosPBWEquiv hcompat u α₀ ≠ 0 :=
              Finsupp.mem_support_iff.mp hα₀_mem
            have hc2 : ((M₀ + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : M₀ + 1 ≠ 0)
            have hc3 : (-(k : K)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 0))
            exact mul_ne_zero hc1 (mul_ne_zero (mul_ne_zero hlamk hc2) hc3) hval
          · intro j _ hjM
            rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_right]
            intro heq
            have h1 := congrArg (fun g ↦ g z₀) heq
            simp only [β₀, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.erase_same,
              add_zero] at h1
            exact hjM h1
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro α hα hα_ne
          rw [Finsupp.lapply_apply, map_sum, ← Finsupp.lapply_apply (R := K) β₀, map_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_right]
          intro heq
          have hj_eq : j = M₀ := by
            have h1 := congrArg (fun g ↦ g z₀) heq; simpa [β₀] using h1
          have her_eq : α.erase z₀ = α₀.erase z₀ := by
            ext r
            by_cases hr : r = z₀
            · subst hr; simp
            · have h1 := congrArg (fun g ↦ g r) heq
              simpa [β₀, Finsupp.erase_ne hr, Finsupp.single_eq_of_ne hr] using h1
          have hj_lt := Finset.mem_range.mp hj
          have hα_le := hle α hα
          have hz_eq : α z₀ = α₀ z₀ := by omega
          apply hα_ne
          rw [← Finsupp.single_add_erase z₀ α, ← Finsupp.single_add_erase z₀ α₀, hz_eq, her_eq]
        · intro hnot; exact absurd hα₀_mem hnot
      exact ih u' hu'P hu'_ne hu'_bound

private lemma lie_paired_pow_pos_mode
    (hkS : k ∈ S) (hpair : IsWhittakerPaired k S)
    {p : FreeIdx k S} (hp1 : 1 ≤ p.1)
    {β : FreeExp k S} (hβ : ∀ r ∈ β.support, p < r) (c : ℕ) :
    ⁅nonnegGen K (k - p.1),
        (LieModule.toEnd K (nonnegSubalgebra K) (WhittakerPosModule K k S lam)
          (nonnegGen K p.1) ^ c) (whittakerPosMonomial K k S lam β)⁆ -
      lam (k - p.1) •
        ((LieModule.toEnd K (nonnegSubalgebra K) (WhittakerPosModule K k S lam)
          (nonnegGen K p.1) ^ c) (whittakerPosMonomial K k S lam β)) =
      if c = 0 then 0
      else ((c : K) * ((((2 * (p.1 : ℤ) - (k : ℤ)) : K)) * lam k)) •
        ((LieModule.toEnd K (nonnegSubalgebra K) (WhittakerPosModule K k S lam)
          (nonnegGen K p.1) ^ (c - 1)) (whittakerPosMonomial K k S lam β)) := by
  have hp_le : p.1 ≤ k := p.2.1
  have hsS : k - p.1 ∈ S := (isWhittakerPaired_def.mp hpair) p.1 hp1 hp_le p.2.2
  let Lp := LieModule.toEnd K (nonnegSubalgebra K) (WhittakerPosModule K k S lam) (nonnegGen K p.1)
  let w₀ := whittakerPosMonomial K k S lam β
  have hw₀_s : ⁅nonnegGen K (k - p.1), w₀⁆ = lam (k - p.1) • w₀ :=
    lie_whittakerPosMonomial_of_add_gt hsS fun r hr ↦ by
      have hpr : p.1 < r.1 := hβ r hr; omega
  have hpow_k : ∀ d : ℕ, ⁅nonnegGen K k, (Lp ^ d) w₀⁆ = lam k • ((Lp ^ d) w₀) := fun d ↦ by
    induction d with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      refine lie_whittakerPosMonomial_of_add_gt hkS fun r hr ↦ ?_
      have hpr : p.1 < r.1 := hβ r hr; omega
    | succ d ihd =>
      rw [pow_succ', mul_apply_eq_comp]
      change ⁅nonnegGen K k, ⁅nonnegGen K p.1, (Lp ^ d) w₀⁆⁆ = _
      rw [leibniz_lie, lie_nonnegGen, smul_lie,
        lie_nonnegGen_whittakerPosModule_of_gt (by omega), smul_zero, zero_add, ihd, lie_smul]
      rfl
  change ⁅nonnegGen K (k - p.1), (Lp ^ c) w₀⁆ - lam (k - p.1) • ((Lp ^ c) w₀) =
    if c = 0 then 0
    else ((c : K) * ((((2 * (p.1 : ℤ) - (k : ℤ)) : K)) * lam k)) • ((Lp ^ (c - 1)) w₀)
  induction c with
  | zero =>
    simp [one_apply_eq_self, hw₀_s]
  | succ c ih =>
    have hsp : k - p.1 + p.1 = k := by omega
    have hps_int : ((p.1 : ℤ) - ((k - p.1 : ℕ) : ℤ) : K) =
        ((2 * (p.1 : ℤ) - (k : ℤ) : ℤ) : K) := by
      rw [Nat.cast_sub hp_le]; push_cast; ring
    rw [pow_succ', mul_apply_eq_comp]
    change ⁅nonnegGen K (k - p.1), ⁅nonnegGen K p.1, (Lp ^ c) w₀⁆⁆ -
      lam (k - p.1) • ⁅nonnegGen K p.1, (Lp ^ c) w₀⁆ = _
    rw [leibniz_lie, ← lie_smul, add_sub_assoc, ← lie_sub, ih, lie_nonnegGen, hsp, hps_int,
      smul_lie, hpow_k c, smul_smul]
    rcases c with _ | c
    · simp [one_apply_eq_self]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, lie_smul]
      have hstep : ⁅nonnegGen K p.1, (Lp ^ c) w₀⁆ = (Lp ^ (c + 1)) w₀ := by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      rw [hstep, ← add_smul]
      congr 1; push_cast; ring

private lemma lie_sub_smul_whittakerPosMonomial_of_min
    (hkS : k ∈ S) (hpair : IsWhittakerPaired k S)
    {p : FreeIdx k S} (hp1 : 1 ≤ p.1) {α : FreeExp k S}
    (hmin : ∀ q : FreeIdx k S, q < p → α q = 0) :
    ⁅nonnegGen K (k - p.1), whittakerPosMonomial K k S lam α⁆ -
        lam (k - p.1) • whittakerPosMonomial K k S lam α =
      if α p = 0 then 0
      else ((α p : K) * ((((2 * (p.1 : ℤ) - (k : ℤ) : ℤ) : K)) * lam k)) •
        whittakerPosMonomial K k S lam (α - Finsupp.single p 1) := by
  have hfac := whittakerPosMonomial_eq_pow_min_erase (K := K) (lam := lam) hmin
  have her_gt : ∀ r ∈ (α.erase p).support, p < r := fun r hr ↦ by
    have hr_ne : r ≠ p := fun h ↦ by
      rw [h] at hr; exact (Finsupp.mem_support_iff.mp hr) Finsupp.erase_same
    have hnlt : ¬ r < p := fun hlt ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.erase_ne hr_ne] at hr
      exact hr (hmin r hlt)
    exact lt_of_le_of_ne (not_lt.mp hnlt) hr_ne.symm
  rw [hfac, lie_paired_pow_pos_mode hkS hpair hp1 her_gt (α p)]
  by_cases hαp0 : α p = 0
  · simp [hαp0]
  · simp only [hαp0, ↓reduceIte]
    let α' : FreeExp k S := α - Finsupp.single p 1
    have hsub_min : ∀ q : FreeIdx k S, q < p → α' q = 0 := fun q hq ↦ by
      change α q - (Finsupp.single p 1) q = 0
      rw [hmin q hq, Nat.zero_sub]
    have hsub_p : α' p = α p - 1 := by dsimp [α']; simp
    have hsub_er : α'.erase p = α.erase p := by
      dsimp [α']
      ext r; by_cases hr : r = p
      · subst hr; simp
      · rw [Finsupp.erase_ne hr, Finsupp.erase_ne hr, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hr, Nat.sub_zero]
    have hfac2 := whittakerPosMonomial_eq_pow_min_erase (K := K) (lam := lam) hsub_min
    rw [hsub_p, hsub_er] at hfac2
    rw [← hfac2]
    congr 1; push_cast; rfl

private lemma whittakerPosGen_mem_of_biUnion_empty
    (hcompat : IsWhittakerCharCompatible k S lam)
    {P : LieSubmodule K (nonnegSubalgebra K) (WhittakerPosModule K k S lam)}
    {u : WhittakerPosModule K k S lam} (huP : u ∈ P)
    (hsupp_ne : (whittakerPosPBWEquiv hcompat u).support.Nonempty)
    (hU : ¬ ((whittakerPosPBWEquiv hcompat u).support.biUnion Finsupp.support).Nonempty) :
    whittakerPosGen K k S lam ∈ P := by
  classical
  rw [Finset.not_nonempty_iff_eq_empty] at hU
  have hsupp_zero : ∀ α ∈ (whittakerPosPBWEquiv hcompat u).support, α = 0 := fun α hα ↦ by
    ext r; by_contra hr
    have hmemU : r ∈ (whittakerPosPBWEquiv hcompat u).support.biUnion Finsupp.support :=
      Finset.mem_biUnion.mpr ⟨α, hα, Finsupp.mem_support_iff.mpr hr⟩
    rw [hU] at hmemU; exact Finset.notMem_empty r hmemU
  obtain ⟨α₀, hα₀⟩ := hsupp_ne
  have hα₀_eq : α₀ = 0 := hsupp_zero α₀ hα₀
  let c₀ : K := whittakerPosPBWEquiv hcompat u 0
  have hu_eq : u = c₀ • whittakerPosGen K k S lam := by
    apply (whittakerPosPBWEquiv hcompat).injective
    rw [map_smul, whittakerPosPBWEquiv_gen, Finsupp.smul_single, smul_eq_mul, mul_one]
    ext α; by_cases hα0 : α = 0
    · subst hα0; simp [c₀]
    · rw [Finsupp.single_eq_of_ne hα0]
      exact Classical.not_not.mp fun hm ↦ hα0 (hsupp_zero α (Finsupp.mem_support_iff.mpr hm))
  have hc0_ne : c₀ ≠ 0 := by dsimp [c₀]; rw [← hα₀_eq]; exact Finsupp.mem_support_iff.mp hα₀
  have hsm := P.smul_mem c₀⁻¹ huP
  rwa [hu_eq, smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at hsm

/-- **Generalized Positive-Part Whittaker Irreducibility**:
under Conditions `(I)`, `(II)`, and `(III)` (`IsWhittakerNonzeroTop`, `IsWhittakerCharCompatible`,
and `IsWhittakerPaired`), `WhittakerPosModule K k S lam` (`Q_{S, lam}`) is an irreducible
`nonnegSubalgebra K`-module. -/
theorem isIrreducible_whittakerPosModule
    (hcompat : IsWhittakerCharCompatible k S lam)
    (htop : IsWhittakerNonzeroTop k S lam)
    (hpair : IsWhittakerPaired k S) :
    LieModule.IsIrreducible K (nonnegSubalgebra K) (WhittakerPosModule K k S lam) := by
  classical
  have _ : Nontrivial (WhittakerPosModule K k S lam) := nontrivial_whittakerPosModule hcompat
  obtain ⟨hkS, hlamk⟩ := isWhittakerNonzeroTop_def.mp htop
  let z₀ := zeroFreeIdx hcompat
  refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
  obtain ⟨v₀, hv₀P, hv₀_ne⟩ : ∃ v₀ ∈ P, v₀ ≠ 0 := by
    by_contra hall
    exact hP ((LieSubmodule.eq_bot_iff P).mpr fun w hw ↦ Classical.not_not.mp fun hne ↦
      hall ⟨w, hw, hne⟩)
  obtain ⟨w₁, hw₁P, hw₁_ne, hw₁_z0⟩ :=
    exists_zeroFree_eq_zero_in_submodule hcompat htop hv₀P hv₀_ne
  suffices ∀ (D : ℕ) (u : WhittakerPosModule K k S lam), u ∈ P → u ≠ 0 →
      (∀ α ∈ (whittakerPosPBWEquiv hcompat u).support, α z₀ = 0) →
      (∀ α ∈ (whittakerPosPBWEquiv hcompat u).support, α.degree ≤ D) →
      whittakerPosGen K k S lam ∈ P by
    have hgenP := this ((whittakerPosPBWEquiv hcompat w₁).support.sup Finsupp.degree) w₁ hw₁P
      hw₁_ne hw₁_z0 fun α hα ↦ Finset.le_sup hα
    rw [eq_top_iff, ← lieSpan_whittakerPosGen_eq_top K k S lam]
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hgenP)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ihD =>
    intro u huP hu_ne hu_z0 hu_deg
    have hsupp_ne : (whittakerPosPBWEquiv hcompat u).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦
        hu_ne ((whittakerPosPBWEquiv hcompat).injective
          (h0.trans (map_zero (whittakerPosPBWEquiv hcompat)).symm))
    let Umodes : Finset (FreeIdx k S) :=
      (whittakerPosPBWEquiv hcompat u).support.biUnion Finsupp.support
    by_cases hU : Umodes.Nonempty
    · let p : FreeIdx k S := Umodes.min' hU
      have hp_mem : p ∈ Umodes := Finset.min'_mem Umodes hU
      obtain ⟨α₁, hα₁_supp, hp_α₁⟩ := Finset.mem_biUnion.mp hp_mem
      have hp1 : 1 ≤ p.1 := by
        by_contra hp0
        have hpz : p = z₀ := Subtype.ext (by rw [coe_zeroFreeIdx]; omega)
        rw [hpz] at hp_α₁
        exact (Finsupp.mem_support_iff.mp hp_α₁) (hu_z0 α₁ hα₁_supp)
      have hmin_u : ∀ α ∈ (whittakerPosPBWEquiv hcompat u).support,
          ∀ q : FreeIdx k S, q < p → α q = 0 :=
        fun α hα q hq ↦ Classical.not_not.mp fun hne ↦
          not_le_of_gt hq (Finset.min'_le Umodes q
            (Finset.mem_biUnion.mpr ⟨α, hα, Finsupp.mem_support_iff.mpr hne⟩))
      let u' := ⁅nonnegGen K (k - p.1), u⁆ - lam (k - p.1) • u
      have hu'P : u' ∈ P := P.sub_mem (P.lie_mem huP) (P.smul_mem _ huP)
      let coeffP : K := (((2 * (p.1 : ℤ) - (k : ℤ) : ℤ) : K)) * lam k
      have hcoeffP_ne : coeffP ≠ 0 := by
        refine mul_ne_zero ?_ hlamk
        have h2pk : (2 * (p.1 : ℤ) - (k : ℤ) : ℤ) ≠ 0 := by
          intro h0
          have hk_eq : k - p.1 = p.1 := by omega
          have hsS : k - p.1 ∈ S := (isWhittakerPaired_def.mp hpair) p.1 hp1 p.2.1 p.2.2
          rw [hk_eq] at hsS; exact p.2.2 hsS
        exact_mod_cast h2pk
      have hmon_step : ∀ α ∈ (whittakerPosPBWEquiv hcompat u).support,
          ⁅nonnegGen K (k - p.1), whittakerPosMonomial K k S lam α⁆ -
              lam (k - p.1) • whittakerPosMonomial K k S lam α =
            if α p = 0 then 0
            else ((α p : K) * coeffP) •
              whittakerPosMonomial K k S lam (α - Finsupp.single p 1) :=
        fun α hα ↦ lie_sub_smul_whittakerPosMonomial_of_min hkS hpair hp1 (hmin_u α hα)
      have hu'_exp : u' = ∑ α ∈ (whittakerPosPBWEquiv hcompat u).support with α p ≠ 0,
          ((whittakerPosPBWEquiv hcompat u α) * ((α p : K) * coeffP)) •
            whittakerPosMonomial K k S lam (α - Finsupp.single p 1) := by
        dsimp [u']
        conv_lhs =>
          rw [sum_pbwEquiv_monomial hcompat u, lie_sum, Finset.smul_sum,
            ← Finset.sum_sub_distrib]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [lie_smul, smul_comm (lam (k - p.1)), ← smul_sub, hmon_step α hα]
        by_cases h0 : α p = 0 <;> simp [h0, smul_smul]
      have hα₁_deg_pos : 1 ≤ α₁.degree := by
        have hp_pos : 1 ≤ α₁ p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp_α₁)
        have hle_deg : α₁ p ≤ α₁.degree :=
          Finset.single_le_sum (f := α₁) (fun _ _ ↦ Nat.zero_le _) hp_α₁
        omega
      have hD_pos : 1 ≤ D := le_trans hα₁_deg_pos (hu_deg α₁ hα₁_supp)
      have hu'_supp_sub : ∀ β ∈ (whittakerPosPBWEquiv hcompat u').support,
          ∃ α ∈ (whittakerPosPBWEquiv hcompat u).support,
            α p ≠ 0 ∧ β = α - Finsupp.single p 1 := fun β hβ ↦ by
        by_contra hnone
        push Not at hnone
        have hzero : whittakerPosPBWEquiv hcompat u' β = 0 := by
          rw [hu'_exp, map_sum, ← Finsupp.lapply_apply (R := K) β, map_sum]
          refine Finset.sum_eq_zero fun α hαf ↦ ?_
          obtain ⟨hα, hαp⟩ := Finset.mem_filter.mp hαf
          rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_right]
          exact Ne.symm (hnone α hα hαp)
        exact (Finsupp.mem_support_iff.mp hβ) hzero
      have hu'_z0 : ∀ β ∈ (whittakerPosPBWEquiv hcompat u').support, β z₀ = 0 := fun β hβ ↦ by
        obtain ⟨α, hα, -, rfl⟩ := hu'_supp_sub β hβ
        rw [Finsupp.tsub_apply, hu_z0 α hα, Nat.zero_sub]
      have hu'_deg : ∀ β ∈ (whittakerPosPBWEquiv hcompat u').support, β.degree ≤ D - 1 :=
        fun β hβ ↦ by
          obtain ⟨α, hα, hαp, rfl⟩ := hu'_supp_sub β hβ
          have hadd : α - Finsupp.single p 1 + Finsupp.single p 1 = α := by
            ext r; by_cases hr : r = p
            · subst hr; simp; omega
            · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hr,
                Nat.sub_zero, add_zero]
          have hdeg_eq : (α - Finsupp.single p 1).degree + 1 = α.degree := by
            have := congrArg Finsupp.degree hadd
            rwa [map_add, Finsupp.degree_single] at this
          have hα_le := hu_deg α hα
          omega
      have hu'_ne : u' ≠ 0 := by
        let β₁ := α₁ - Finsupp.single p 1
        intro h0
        have hval : whittakerPosPBWEquiv hcompat u' β₁ = 0 := by
          rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [hu'_exp, map_sum, ← Finsupp.lapply_apply (R := K) β₁, map_sum,
          Finset.sum_eq_single α₁] at hval
        · rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_left rfl] at hval
          have hc1 : whittakerPosPBWEquiv hcompat u α₁ ≠ 0 :=
            Finsupp.mem_support_iff.mp hα₁_supp
          have hc2 : (α₁ p : K) ≠ 0 := by exact_mod_cast (Finsupp.mem_support_iff.mp hp_α₁)
          exact mul_ne_zero hc1 (mul_ne_zero hc2 hcoeffP_ne) hval
        · intro α hαf hα_ne
          obtain ⟨_, hαp⟩ := Finset.mem_filter.mp hαf
          rw [Finsupp.lapply_apply, pbwEquiv_smul_monomial_apply, ite_eq_right]
          intro heq
          apply hα_ne
          ext r
          have h1 := congrArg (fun g ↦ g r) heq
          by_cases hr : r = p
          · subst hr
            simp only [β₁, Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
            have hp1_pos := Finsupp.mem_support_iff.mp hp_α₁
            omega
          · simp only [β₁, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hr,
              Nat.sub_zero] at h1
            exact h1
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨hα₁_supp, Finsupp.mem_support_iff.mp hp_α₁⟩) hnot
      exact ihD (D - 1) (by omega) u' hu'P hu'_ne hu'_z0 hu'_deg
    · exact whittakerPosGen_mem_of_biUnion_empty hcompat huP hsupp_ne hU

/-- **Simple induced Virasoro Whittaker modules**:
under Conditions `(I)`, `(II)`, and `(III)`, `InducedCentral K θ (WhittakerPosModule K k S lam)` is
an irreducible `VirasoroAlgebra K`-module for every central charge `θ : K`. -/
theorem isIrreducible_inducedCentral_whittakerPosModule (θ : K)
    (hcompat : IsWhittakerCharCompatible k S lam)
    (htop : IsWhittakerNonzeroTop k S lam)
    (hpair : IsWhittakerPaired k S) :
    LieModule.IsIrreducible K (VirasoroAlgebra K)
      (InducedCentral K θ (WhittakerPosModule K k S lam)) := by
  have _ : LieModule.IsIrreducible K (nonnegSubalgebra K) (WhittakerPosModule K k S lam) :=
    isIrreducible_whittakerPosModule hcompat htop hpair
  have hkS : k ∈ S := (isWhittakerNonzeroTop_def.mp htop).1
  have hk1 : 1 ≤ k := ((isWhittakerCharCompatible_def.mp hcompat).1 k hkS).1
  exact isIrreducible_inducedCentral θ hk1
    (injective_toEnd_top_whittakerPosModule hcompat htop)
    (fun _ hi v ↦ lie_nonnegGen_whittakerPosModule_of_gt hi v)

end TopModeAndLemma10

section LGZAndOndrusWiesner

/-- **Half-interval Whittaker mode set `S = {⌈k/2⌉, ..., k}`**. -/
def lgzModeSet (k : ℕ) : Finset ℕ := Finset.Icc ((k + 1) / 2) k

/-- **Half-interval positive-part Whittaker module `K_lam`**. -/
abbrev LGZWhittakerModule (K : Type*) [Field K] [CharZero K] (k : ℕ) (lam : ℕ → K) :=
  WhittakerPosModule K k (lgzModeSet k) lam

/-- For `1 ≤ k` and `lam k ≠ 0`, `lgzModeSet k` satisfies Conditions `(I)`, `(II)`, and `(III)`. -/
theorem lgzModeSet_whittaker_conditions {K : Type*} [Zero K] {k : ℕ} (hk : 1 ≤ k)
    {lam : ℕ → K} (hlam : lam k ≠ 0) :
    IsWhittakerCharCompatible k (lgzModeSet k) lam ∧
      IsWhittakerNonzeroTop k (lgzModeSet k) lam ∧
      IsWhittakerPaired k (lgzModeSet k) := by
  refine ⟨isWhittakerCharCompatible_def.mpr ⟨fun s hs ↦ ?_, fun i hi j hj hij ↦ ?_⟩,
    isWhittakerNonzeroTop_def.mpr ⟨?_, hlam⟩,
    isWhittakerPaired_def.mpr fun j hj1 hjk hjnot ↦ ?_⟩
  · simp only [lgzModeSet, Finset.mem_Icc] at hs; omega
  · simp only [lgzModeSet, Finset.mem_Icc] at hi hj
    exact Or.inl (by omega)
  · simp only [lgzModeSet, Finset.mem_Icc]; omega
  · simp only [lgzModeSet, Finset.mem_Icc] at hjnot ⊢; omega

/-- **Half-Interval Whittaker Irreducibility**:
for `1 ≤ k` and `lam k ≠ 0`, the Lü–Guo–Zhao module `LGZWhittakerModule K k lam` is an irreducible
`nonnegSubalgebra K`-module. -/
theorem isIrreducible_lgzWhittakerModule {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) {lam : ℕ → K} (hlam : lam k ≠ 0) :
    LieModule.IsIrreducible K (nonnegSubalgebra K) (LGZWhittakerModule K k lam) := by
  obtain ⟨hc, ht, hp⟩ := lgzModeSet_whittaker_conditions hk hlam
  exact isIrreducible_whittakerPosModule hc ht hp

/-- For `1 ≤ k` and `lam k ≠ 0`, `InducedCentral K θ (LGZWhittakerModule K k lam)` is an
irreducible `VirasoroAlgebra K`-module. -/
theorem isIrreducible_inducedCentral_lgzWhittakerModule {K : Type*} [Field K] [CharZero K]
    (θ : K) {k : ℕ} (hk : 1 ≤ k) {lam : ℕ → K} (hlam : lam k ≠ 0) :
    LieModule.IsIrreducible K (VirasoroAlgebra K)
      (InducedCentral K θ (LGZWhittakerModule K k lam)) := by
  obtain ⟨hc, ht, hp⟩ := lgzModeSet_whittaker_conditions hk hlam
  exact isIrreducible_inducedCentral_whittakerPosModule θ hc ht hp

/-- Mode scalar function `i ↦ lam₁` (`i = 1`), `lam₂` (`i = 2`), `0` otherwise for Ondrus–Wiesner
Whittaker modules. -/
def owScalar {K : Type*} [Zero K] (lam₁ lam₂ : K) : ℕ → K
  | 1 => lam₁
  | 2 => lam₂
  | _ => 0

/-- `owScalar` at mode `1` evaluates to `lam₁`. -/
@[simp] theorem owScalar_one {K : Type*} [Zero K] (lam₁ lam₂ : K) :
    owScalar lam₁ lam₂ 1 = lam₁ := by rfl

/-- `owScalar` at mode `2` evaluates to `lam₂`. -/
@[simp] theorem owScalar_two {K : Type*} [Zero K] (lam₁ lam₂ : K) :
    owScalar lam₁ lam₂ 2 = lam₂ := by rfl

/-- **Degree-2 positive-part Whittaker module `N_{(lam₁, lam₂)}`**. -/
abbrev OndrusWiesnerModule (K : Type*) [Field K] [CharZero K] (lam₁ lam₂ : K) :=
  WhittakerPosModule K 2 ({1, 2} : Finset ℕ) (owScalar lam₁ lam₂)

/-- `OndrusWiesnerModule K lam₁ lam₂` satisfies `IsWhittakerCharCompatible` unconditionally for all
`lam₁, lam₂ : K`. -/
theorem isWhittakerCharCompatible_ondrusWiesner {K : Type*} [Zero K] (lam₁ lam₂ : K) :
    IsWhittakerCharCompatible 2 ({1, 2} : Finset ℕ) (owScalar lam₁ lam₂) := by
  rw [isWhittakerCharCompatible_def]
  refine ⟨fun s hs ↦ ?_, fun i hi j hj hij ↦ Or.inl ?_⟩
  · simp at hs; omega
  · simp at hi hj; omega

/-- When `lam₂ = 0`, `OndrusWiesnerModule K lam₁ 0` is isomorphic as a `nonnegSubalgebra K`-module
to `WhittakerPosModule K 1 {1} (owScalar lam₁ 0)`. -/
noncomputable def ondrusWiesnerZeroEquiv (K : Type*) [Field K] [CharZero K] (lam₁ : K) :
    OndrusWiesnerModule K lam₁ 0 ≃ₗ⁅K,nonnegSubalgebra K⁆
      WhittakerPosModule K 1 ({1} : Finset ℕ) (owScalar lam₁ 0) := by
  let fwd : OndrusWiesnerModule K lam₁ 0 →ₗ⁅K,nonnegSubalgebra K⁆
      WhittakerPosModule K 1 ({1} : Finset ℕ) (owScalar lam₁ 0) :=
    whittakerPosLift (whittakerPosGen K 1 ({1} : Finset ℕ) (owScalar lam₁ 0))
      (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | h2
        · exact lie_whittakerPosGen_of_mem (Finset.mem_singleton_self 1)
        · rw [Finset.mem_singleton.mp h2]
          change ⁅nonnegGen K 2, _⁆ = (0 : K) • _
          rw [zero_smul, lie_whittakerPosGen_of_gt (by omega)])
      (fun m hm ↦ lie_whittakerPosGen_of_gt (by omega))
  let inv : WhittakerPosModule K 1 ({1} : Finset ℕ) (owScalar lam₁ 0) →ₗ⁅K,nonnegSubalgebra K⁆
      OndrusWiesnerModule K lam₁ 0 :=
    whittakerPosLift (whittakerPosGen K 2 ({1, 2} : Finset ℕ) (owScalar lam₁ 0))
      (fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]
        exact lie_whittakerPosGen_of_mem (by simp))
      (fun m hm ↦ by
        by_cases hm2 : m = 2
        · subst hm2
          rw [lie_whittakerPosGen_of_mem (by simp)]
          change (0 : K) • _ = 0
          exact zero_smul K _
        · exact lie_whittakerPosGen_of_gt (by omega))
  have hcomp₁ : inv.comp fwd = LieModuleHom.id :=
    whittakerPosLift_unique (by simp [fwd, inv])
  have hcomp₂ : fwd.comp inv = LieModuleHom.id :=
    whittakerPosLift_unique (by simp [fwd, inv])
  exact
    { fwd.toLinearMap with
      invFun := inv
      left_inv v := LieModuleHom.congr_fun hcomp₁ v
      right_inv w := LieModuleHom.congr_fun hcomp₂ w
      map_lie' := fun {x v} ↦ fwd.map_lie x v }

/-- `ondrusWiesnerZeroEquiv` sends the canonical cyclic generator to the canonical cyclic
generator. -/
@[simp] theorem ondrusWiesnerZeroEquiv_gen (K : Type*) [Field K] [CharZero K] (lam₁ : K) :
    ondrusWiesnerZeroEquiv K lam₁ (whittakerPosGen K 2 ({1, 2} : Finset ℕ) (owScalar lam₁ 0)) =
      whittakerPosGen K 1 ({1} : Finset ℕ) (owScalar lam₁ 0) := by
  change whittakerPosLift _ _ _ (whittakerPosGen K 2 ({1, 2} : Finset ℕ) (owScalar lam₁ 0)) = _
  exact whittakerPosLift_gen _ _ _

/-- `(ondrusWiesnerZeroEquiv K lam₁).symm` sends the canonical cyclic generator to the canonical
cyclic generator. -/
@[simp] theorem ondrusWiesnerZeroEquiv_symm_gen (K : Type*) [Field K] [CharZero K] (lam₁ : K) :
    (ondrusWiesnerZeroEquiv K lam₁).symm
        (whittakerPosGen K 1 ({1} : Finset ℕ) (owScalar lam₁ 0)) =
      whittakerPosGen K 2 ({1, 2} : Finset ℕ) (owScalar lam₁ 0) := by
  exact (ondrusWiesnerZeroEquiv K lam₁).symm_apply_eq.mpr (ondrusWiesnerZeroEquiv_gen K lam₁).symm

/-- **Simplicity of Ondrus–Wiesner positive-part Whittaker modules**:
for `(lam₁, lam₂) ≠ (0, 0)`, `OndrusWiesnerModule K lam₁ lam₂` is an
irreducible `nonnegSubalgebra K`-module. -/
theorem isIrreducible_ondrusWiesnerModule {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ : K} (hne : lam₁ ≠ 0 ∨ lam₂ ≠ 0) :
    LieModule.IsIrreducible K (nonnegSubalgebra K) (OndrusWiesnerModule K lam₁ lam₂) := by
  by_cases h2 : lam₂ ≠ 0
  · refine isIrreducible_whittakerPosModule (isWhittakerCharCompatible_ondrusWiesner lam₁ lam₂)
      (isWhittakerNonzeroTop_def.mpr ⟨by simp, h2⟩)
      (isWhittakerPaired_def.mpr fun j hj1 hj2 hjnot ↦ ?_)
    exfalso; apply hjnot; simp; omega
  · push Not at h2; subst h2
    have h1 : owScalar lam₁ 0 1 ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    have hlgz1 := lgzModeSet_whittaker_conditions (k := 1) le_rfl h1
    have hset1 : lgzModeSet 1 = ({1} : Finset ℕ) := rfl
    rw [hset1] at hlgz1
    have _ : Nontrivial (OndrusWiesnerModule K lam₁ 0) :=
      nontrivial_whittakerPosModule (isWhittakerCharCompatible_ondrusWiesner lam₁ 0)
    have _ : LieModule.IsIrreducible K (nonnegSubalgebra K)
        (WhittakerPosModule K 1 ({1} : Finset ℕ) (owScalar lam₁ 0)) :=
      isIrreducible_whittakerPosModule hlgz1.1 hlgz1.2.1 hlgz1.2.2
    let eqv := ondrusWiesnerZeroEquiv K lam₁
    refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
    have hmap_ne : P.map eqv.toLieModuleHom ≠ ⊥ := fun hb ↦ by
      obtain ⟨z, hzP, hz_ne⟩ : ∃ z ∈ P, z ≠ 0 := by
        by_contra hall
        exact hP ((LieSubmodule.eq_bot_iff P).mpr fun w hw ↦ Classical.not_not.mp fun hne' ↦
          hall ⟨w, hw, hne'⟩)
      have hm : eqv z ∈ P.map eqv.toLieModuleHom := ⟨z, hzP, rfl⟩
      rw [hb, LieSubmodule.mem_bot] at hm
      exact hz_ne (eqv.injective (hm.trans (map_zero eqv).symm))
    have hmap_top : P.map eqv.toLieModuleHom = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne
    ext z; simp only [LieSubmodule.mem_top, iff_true]
    have hez : eqv z ∈ P.map eqv.toLieModuleHom := by rw [hmap_top]; trivial
    obtain ⟨w, hwP, hw_eq⟩ := hez
    change eqv w = eqv z at hw_eq
    exact (eqv.injective hw_eq) ▸ hwP

/-- **Simplicity of induced Ondrus–Wiesner Virasoro modules**:
for `(lam₁, lam₂) ≠ (0, 0)` and any `θ : K`, `InducedCentral K θ (OndrusWiesnerModule K lam₁ lam₂)`
is an irreducible `VirasoroAlgebra K`-module. -/
theorem isIrreducible_inducedCentral_ondrusWiesnerModule {K : Type*} [Field K] [CharZero K]
    (θ : K) {lam₁ lam₂ : K} (hne : lam₁ ≠ 0 ∨ lam₂ ≠ 0) :
    LieModule.IsIrreducible K (VirasoroAlgebra K)
      (InducedCentral K θ (OndrusWiesnerModule K lam₁ lam₂)) := by
  have _ : LieModule.IsIrreducible K (nonnegSubalgebra K) (OndrusWiesnerModule K lam₁ lam₂) :=
    isIrreducible_ondrusWiesnerModule hne
  by_cases h2 : lam₂ ≠ 0
  · exact isIrreducible_inducedCentral_whittakerPosModule θ
      (isWhittakerCharCompatible_ondrusWiesner lam₁ lam₂)
      (isWhittakerNonzeroTop_def.mpr ⟨by simp, h2⟩)
      (isWhittakerPaired_def.mpr fun j hj1 hj2 hjnot ↦ by exfalso; apply hjnot; simp; omega)
  · push Not at h2; subst h2
    have h1 : owScalar lam₁ 0 1 ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    have hlgz1 := lgzModeSet_whittaker_conditions (k := 1) le_rfl h1
    have hset1 : lgzModeSet 1 = ({1} : Finset ℕ) := rfl
    rw [hset1] at hlgz1
    have hinj₁ : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K)
        (OndrusWiesnerModule K lam₁ 0) (nonnegGen K 1)) := by
      have hinj_rhs := injective_toEnd_top_whittakerPosModule (K := K) hlgz1.1 hlgz1.2.1
      intro a b hab
      apply (ondrusWiesnerZeroEquiv K lam₁).injective
      apply hinj_rhs
      have ha1 : (ondrusWiesnerZeroEquiv K lam₁) ⁅nonnegGen K 1, a⁆ =
          ⁅nonnegGen K 1, ondrusWiesnerZeroEquiv K lam₁ a⁆ :=
        (ondrusWiesnerZeroEquiv K lam₁).toLieModuleHom.map_lie (nonnegGen K 1) a
      have hb1 : (ondrusWiesnerZeroEquiv K lam₁) ⁅nonnegGen K 1, b⁆ =
          ⁅nonnegGen K 1, ondrusWiesnerZeroEquiv K lam₁ b⁆ :=
        (ondrusWiesnerZeroEquiv K lam₁).toLieModuleHom.map_lie (nonnegGen K 1) b
      change ⁅nonnegGen K 1, ondrusWiesnerZeroEquiv K lam₁ a⁆ =
        ⁅nonnegGen K 1, ondrusWiesnerZeroEquiv K lam₁ b⁆
      rw [← ha1, ← hb1]
      exact congrArg (ondrusWiesnerZeroEquiv K lam₁) hab
    have hann₁ : ∀ i : ℕ, 1 < i → ∀ v : OndrusWiesnerModule K lam₁ 0, ⁅nonnegGen K i, v⁆ = 0 :=
      fun i hi v ↦ by
        apply (ondrusWiesnerZeroEquiv K lam₁).injective
        have hv1 : (ondrusWiesnerZeroEquiv K lam₁) ⁅nonnegGen K i, v⁆ =
            ⁅nonnegGen K i, ondrusWiesnerZeroEquiv K lam₁ v⁆ :=
          (ondrusWiesnerZeroEquiv K lam₁).toLieModuleHom.map_lie (nonnegGen K i) v
        rw [hv1, map_zero]
        exact lie_nonnegGen_whittakerPosModule_of_gt hi (ondrusWiesnerZeroEquiv K lam₁ v)
    exact isIrreducible_inducedCentral θ le_rfl hinj₁ hann₁

/-- **Sparse simple Virasoro Whittaker family `(k = 5, S = {2, 4, 5})`**:
for any `lam : ℕ → K` with `lam 5 ≠ 0` and any `θ : K`,
`InducedCentral K θ (WhittakerPosModule K 5 {2, 4, 5} lam)` is irreducible. -/
theorem isIrreducible_inducedCentral_whittaker_five_245 {K : Type*} [Field K] [CharZero K]
    (θ : K) {lam : ℕ → K} (hlam5 : lam 5 ≠ 0) :
    LieModule.IsIrreducible K (VirasoroAlgebra K)
      (InducedCentral K θ (WhittakerPosModule K 5 ({2, 4, 5} : Finset ℕ) lam)) := by
  refine isIrreducible_inducedCentral_whittakerPosModule θ
    (isWhittakerCharCompatible_def.mpr ⟨fun s hs ↦ ?_, fun i hi j hj hij ↦ Or.inl ?_⟩)
    (isWhittakerNonzeroTop_def.mpr ⟨by simp, hlam5⟩)
    (isWhittakerPaired_def.mpr fun j hj1 hj5 hjnot ↦ ?_)
  · simp at hs; omega
  · simp at hi hj; omega
  · simp at hjnot ⊢; omega

/-- **Sparse simple Virasoro Whittaker family `(k = 8, S = {3, 4, 6, 7, 8})`**:
for any `lam : ℕ → K` with `lam 8 ≠ 0` and `lam 7 = 0`, and any `θ : K`,
`InducedCentral K θ (WhittakerPosModule K 8 {3, 4, 6, 7, 8} lam)` is irreducible. -/
theorem isIrreducible_inducedCentral_whittaker_eight_34678 {K : Type*} [Field K] [CharZero K]
    (θ : K) {lam : ℕ → K} (hlam8 : lam 8 ≠ 0) (hlam7 : lam 7 = 0) :
    LieModule.IsIrreducible K (VirasoroAlgebra K)
      (InducedCentral K θ (WhittakerPosModule K 8 ({3, 4, 6, 7, 8} : Finset ℕ) lam)) := by
  refine isIrreducible_inducedCentral_whittakerPosModule θ
    (isWhittakerCharCompatible_def.mpr ⟨fun s hs ↦ ?_, fun i hi j hj hij ↦ ?_⟩)
    (isWhittakerNonzeroTop_def.mpr ⟨by simp, hlam8⟩)
    (isWhittakerPaired_def.mpr fun j hj1 hj8 hjnot ↦ ?_)
  · simp at hs; omega
  · simp at hi hj
    by_cases hsum : 8 < i + j
    · exact Or.inl hsum
    · have hij7 : i + j = 7 := by omega
      exact Or.inr ⟨by rw [hij7]; simp, by rw [hij7]; exact hlam7⟩
  · simp at hjnot ⊢; omega

end LGZAndOndrusWiesner

end VirasoroAlgebra
