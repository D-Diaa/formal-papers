module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Ambiguity Functions, Low-Ambiguity-Zone Sequence Sets, and Optimality Factors

Foundational theory of unimodular sequences, cyclic shifts, periodic and aperiodic
cross-ambiguity functions, rectangular low-ambiguity zones (LAZs), Ye--Zhou--Liu--Fan--Lei--Tang
lower bounds, and optimality factors, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.IsUnimodularSeq`, `PaperLib.InformationTheory.cyclicShiftFin`,
  `PaperLib.InformationTheory.cyclicShiftFinEquiv`: unimodular sequences and cyclic index shifts.
* `PaperLib.InformationTheory.periodicAF`, `PaperLib.InformationTheory.aperiodicAF`: periodic
  and aperiodic cross-ambiguity functions.
* `PaperLib.InformationTheory.lazRegion`, `PaperLib.InformationTheory.periodicAutoMax`,
  `PaperLib.InformationTheory.periodicCrossMax`, `PaperLib.InformationTheory.periodicMaxAF`,
  `PaperLib.InformationTheory.aperiodicAutoMax`, `PaperLib.InformationTheory.aperiodicCrossMax`,
  `PaperLib.InformationTheory.aperiodicMaxAF`, `PaperLib.InformationTheory.IsPeriodicLAZ`,
  `PaperLib.InformationTheory.IsAperiodicLAZ`: rectangular LAZ regions, sidelobe maxima, and
  LAZ sequence-set predicates.
* `PaperLib.InformationTheory.periodicYeBound`, `PaperLib.InformationTheory.aperiodicYeBound`,
  `PaperLib.InformationTheory.periodicOptimalityFactor`,
  `PaperLib.InformationTheory.aperiodicOptimalityFactor`: Ye--Zhou--Liu--Fan--Lei--Tang lower
  bounds and optimality factors.

## Main results

* `PaperLib.InformationTheory.periodicAF_add_fst`,
  `PaperLib.InformationTheory.periodicAF_add_snd`,
  `PaperLib.InformationTheory.periodicAF_neg_fst`,
  `PaperLib.InformationTheory.aperiodicAF_neg_fst`: bi-periodicity and adjoint-negation symmetries
  for periodic and aperiodic ambiguity functions.
* `PaperLib.InformationTheory.periodicAF_self_zero`,
  `PaperLib.InformationTheory.periodicAF_self_zero_fst_of_ne`,
  `PaperLib.InformationTheory.norm_periodicAF_le`,
  `PaperLib.InformationTheory.norm_aperiodicAF_le_sub`,
  `PaperLib.InformationTheory.norm_periodicAF_sub_aperiodicAF_le`: zero-delay evaluations and
  magnitude bounds.
* `PaperLib.InformationTheory.periodicYeBound_pos`,
  `PaperLib.InformationTheory.aperiodicYeBound_pos`,
  `PaperLib.InformationTheory.aperiodicYeBound_le_periodicYeBound`: strict positivity and
  comparison of the periodic and aperiodic Ye bounds.
* `PaperLib.InformationTheory.isPeriodicLAZ_twoSeqPairFinset`,
  `PaperLib.InformationTheory.isAperiodicLAZ_twoSeqPairFinset_one`,
  `PaperLib.InformationTheory.isAperiodicLAZ_twoSeqPairFinset_two`,
  `PaperLib.InformationTheory.not_isPeriodicLAZ_twoSeqPairFinset_two`: benchmark LAZ parameter
  separations.

## References

* Z. Ye, Z. Zhou, P. Fan, Z. Liu, X. Lei, and X. Tang, *Low Ambiguity Zone: Theoretical Bounds and
  Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems*, IEEE Journal
  on Selected Areas in Communications (2022), doi:10.1109/jsac.2022.3155510.
* J. J. Benedetto and J. J. Donatelli, *Ambiguity Function and Frame-Theoretic Properties of
  Periodic Zero-Autocorrelation Waveforms*, IEEE Journal of Selected Topics in Signal Processing
  (2007), doi:10.1109/jstsp.2007.897044.
-/

public section

open scoped ComplexConjugate NNReal

namespace PaperLib.InformationTheory

/-! ### Unimodular Sequences -/

section UnimodularSeq

/-- A finite complex sequence `a : Fin N → ℂ` is unimodular if every entry has norm `1`. -/
def IsUnimodularSeq {N : ℕ} (a : Fin N → ℂ) : Prop := ∀ t, ‖a t‖ = 1

theorem isUnimodularSeq_def {N : ℕ} (a : Fin N → ℂ) :
    IsUnimodularSeq a = (∀ t, ‖a t‖ = 1) := by rfl

theorem isUnimodularSeq_iff {N : ℕ} {a : Fin N → ℂ} :
    IsUnimodularSeq a ↔ ∀ t, ‖a t‖ = 1 := Iff.rfl

theorem IsUnimodularSeq.norm_apply {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodularSeq a) (t : Fin N) :
    ‖a t‖ = 1 := ha t

theorem IsUnimodularSeq.norm_sq_apply {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodularSeq a)
    (t : Fin N) : ‖a t‖ ^ 2 = 1 := by rw [ha.norm_apply t, one_pow]

theorem IsUnimodularSeq.mul_star_self {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodularSeq a)
    (t : Fin N) : a t * star (a t) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha.norm_sq_apply t,
    Complex.ofReal_one]

theorem IsUnimodularSeq.star_mul_self {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodularSeq a)
    (t : Fin N) : star (a t) * a t = 1 := by rw [mul_comm, ha.mul_star_self t]

theorem IsUnimodularSeq.ne_zero {N : ℕ} {a : Fin N → ℂ} (ha : IsUnimodularSeq a) (t : Fin N) :
    a t ≠ 0 := by intro h; have h1 := ha.norm_apply t; rw [h, norm_zero] at h1; exact zero_ne_one h1

theorem isUnimodularSeq_const_one {N : ℕ} : IsUnimodularSeq (fun _ : Fin N ↦ (1 : ℂ)) :=
  fun _ ↦ norm_one

theorem isUnimodularSeq_stdAddChar {N K : ℕ} [NeZero K] (f : Fin N → ZMod K) :
    IsUnimodularSeq (fun t ↦ (ZMod.stdAddChar (f t) : ℂ)) := fun t ↦ by
  dsimp only; rw [ZMod.stdAddChar_apply, Circle.norm_coe]
end UnimodularSeq

/-! ### Cyclic Shifts on `Fin N` -/

section CyclicShift

variable {N : ℕ} [NeZero N]

/-- Cyclic shift of index `t : Fin N` by integer offset `τ : ℤ` modulo `N`. -/
@[expose] def cyclicShiftFin (t : Fin N) (τ : ℤ) : Fin N :=
  ⟨((t.1 : ZMod N) + (τ : ZMod N)).val, ZMod.val_lt _⟩

theorem cyclicShiftFin_def (t : Fin N) (τ : ℤ) :
    cyclicShiftFin t τ = ⟨((t.1 : ZMod N) + (τ : ZMod N)).val, ZMod.val_lt _⟩ := rfl

@[simp, grind =] theorem val_cyclicShiftFin (t : Fin N) (τ : ℤ) :
    (cyclicShiftFin t τ).1 = ((t.1 : ZMod N) + (τ : ZMod N)).val := rfl

theorem natCast_cyclicShiftFin (t : Fin N) (τ : ℤ) :
    ((cyclicShiftFin t τ).1 : ZMod N) = (t.1 : ZMod N) + (τ : ZMod N) := ZMod.natCast_zmod_val _

theorem intCast_cyclicShiftFin (t : Fin N) (τ : ℤ) :
    (((cyclicShiftFin t τ).1 : ℤ) : ZMod N) = (t.1 : ZMod N) + (τ : ZMod N) := by
  rw [Int.cast_natCast, natCast_cyclicShiftFin]

@[simp] theorem cyclicShiftFin_zero (t : Fin N) : cyclicShiftFin t 0 = t :=
  Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt])

@[simp] theorem cyclicShiftFin_add (t : Fin N) (τ₁ τ₂ : ℤ) :
    cyclicShiftFin (cyclicShiftFin t τ₁) τ₂ = cyclicShiftFin t (τ₁ + τ₂) :=
  Fin.ext (by rw [val_cyclicShiftFin, natCast_cyclicShiftFin, val_cyclicShiftFin, Int.cast_add,
    add_assoc])

theorem cyclicShiftFin_neg_cancel (t : Fin N) (τ : ℤ) :
    cyclicShiftFin (cyclicShiftFin t τ) (-τ) = t := by
  rw [cyclicShiftFin_add, add_neg_cancel, cyclicShiftFin_zero]

theorem cyclicShiftFin_neg_add_cancel (t : Fin N) (τ : ℤ) :
    cyclicShiftFin (cyclicShiftFin t (-τ)) τ = t := by
  rw [cyclicShiftFin_add, neg_add_cancel, cyclicShiftFin_zero]

theorem cyclicShiftFin_congr (t : Fin N) {τ₁ τ₂ : ℤ} (h : (τ₁ : ZMod N) = (τ₂ : ZMod N)) :
    cyclicShiftFin t τ₁ = cyclicShiftFin t τ₂ := Fin.ext (by simp [val_cyclicShiftFin, h])

theorem cyclicShiftFin_add_mul (t : Fin N) (τ k : ℤ) :
    cyclicShiftFin t (τ + k * N) = cyclicShiftFin t τ := cyclicShiftFin_congr t (by simp)

/-- Cyclic shift by `τ` as an equivalence `Fin N ≃ Fin N`. -/
@[expose] def cyclicShiftFinEquiv (τ : ℤ) : Fin N ≃ Fin N where
  toFun t := cyclicShiftFin t τ
  invFun t := cyclicShiftFin t (-τ)
  left_inv t := cyclicShiftFin_neg_cancel t τ
  right_inv t := cyclicShiftFin_neg_add_cancel t τ

theorem cyclicShiftFinEquiv_def (τ : ℤ) :
    (cyclicShiftFinEquiv (N := N) τ : Fin N → Fin N) = fun t ↦ cyclicShiftFin t τ := rfl

@[simp, grind =] theorem cyclicShiftFinEquiv_apply (τ : ℤ) (t : Fin N) :
    cyclicShiftFinEquiv τ t = cyclicShiftFin t τ := rfl

@[simp, grind =] theorem cyclicShiftFinEquiv_symm_apply (τ : ℤ) (t : Fin N) :
    (cyclicShiftFinEquiv τ).symm t = cyclicShiftFin t (-τ) := rfl

@[simp] theorem cyclicShiftFinEquiv_zero :
    cyclicShiftFinEquiv (N := N) 0 = Equiv.refl (Fin N) := by ext t; simp

theorem cyclicShiftFin_injective (τ : ℤ) :
    Function.Injective (fun t : Fin N ↦ cyclicShiftFin t τ) := (cyclicShiftFinEquiv τ).injective

theorem cyclicShiftFin_eq_of_add_lt {t : Fin N} {τ : ℤ} (hτ : 0 ≤ τ)
    (hlt : t.1 + Int.natAbs τ < N) : cyclicShiftFin t τ = ⟨t.1 + Int.natAbs τ, hlt⟩ := by
  apply Fin.ext
  have hτeq : (τ : ZMod N) = ((Int.natAbs τ : ℕ) : ZMod N) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hτ]
  dsimp only; rw [val_cyclicShiftFin, hτeq, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem cyclicShiftFin_eq_sub_of_le_add {t : Fin N} {τ : ℤ} (hτ : 0 ≤ τ)
    (hle : N ≤ t.1 + Int.natAbs τ) (hlt : t.1 + Int.natAbs τ < 2 * N) :
    cyclicShiftFin t τ = ⟨t.1 + Int.natAbs τ - N, by omega⟩ := by
  apply Fin.ext
  have hτeq : (τ : ZMod N) = ((Int.natAbs τ : ℕ) : ZMod N) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hτ]
  dsimp only; rw [val_cyclicShiftFin, hτeq, ← Nat.cast_add, ZMod.val_natCast,
    Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

theorem cyclicShiftFin_eq_of_nonneg_and_lt {t : Fin N} {τ : ℤ}
    (h0 : 0 ≤ (t.1 : ℤ) + τ) (hlt : (t.1 : ℤ) + τ < N) :
    cyclicShiftFin t τ = ⟨Int.natAbs ((t.1 : ℤ) + τ), by omega⟩ := by
  apply Fin.ext
  have hcast : ((t.1 : ZMod N) + (τ : ZMod N)) = ((Int.natAbs ((t.1 : ℤ) + τ) : ℕ) : ZMod N) := by
    have hnat : ((Int.natAbs ((t.1 : ℤ) + τ) : ℕ) : ℤ) = (t.1 : ℤ) + τ := Int.natAbs_of_nonneg h0
    calc ((t.1 : ZMod N) + (τ : ZMod N)) = (((t.1 : ℤ) + τ : ℤ) : ZMod N) := by push_cast; rfl
      _ = (((Int.natAbs ((t.1 : ℤ) + τ) : ℕ) : ℤ) : ZMod N) := by rw [hnat]
      _ = ((Int.natAbs ((t.1 : ℤ) + τ) : ℕ) : ZMod N) := Int.cast_natCast _
  dsimp only; rw [val_cyclicShiftFin, hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
end CyclicShift

/-! ### Private Helpers -/

section PrivateHelpers

private lemma stdAddChar_norm (N : ℕ) [NeZero N] (x : ZMod N) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma star_stdAddChar (N : ℕ) [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  rw [Complex.star_def, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

private lemma sum_stdAddChar_mul_eq_zero {N : ℕ} [NeZero N] {v : ℤ} (hv : (v : ZMod N) ≠ 0) :
    ∑ t : Fin N, (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) = 0 := by
  let e : Fin N ≃ ZMod N :=
    { toFun t := (t.1 : ZMod N), invFun x := ⟨x.val, ZMod.val_lt x⟩,
      left_inv t := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt]),
      right_inv x := ZMod.natCast_zmod_val x }
  have hsum : ∑ t : Fin N, (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) =
      ∑ x : ZMod N, (ZMod.stdAddChar.mulShift (v : ZMod N)) x := Fintype.sum_equiv e _ _ fun t ↦ by
    simp only [e, Equiv.coe_fn_mk, AddChar.mulShift_apply, Int.cast_mul, Int.cast_natCast]
  rw [hsum]; exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hv)

private lemma zmod_intCast_ne_zero_of_abs_lt {N : ℕ} {v : ℤ} (hv0 : v ≠ 0)
    (hvN : |v| < N) : (v : ZMod N) ≠ 0 := by
  intro hvz; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hvz
  have hdvd : N ∣ Int.natAbs v := Int.natCast_dvd.mp hvz
  have habs : (Int.natAbs v : ℤ) = |v| := Int.natCast_natAbs v
  exact hv0 (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd (by omega)))

private lemma stdAddChar_phase_shift {N : ℕ} [NeZero N] (t : Fin N) (τ v : ℤ) :
    (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) =
      (ZMod.stdAddChar ((v * τ : ℤ) : ZMod N) : ℂ) *
        (ZMod.stdAddChar (-((-v * ((cyclicShiftFin t (-τ)).1 : ℤ) : ℤ) : ZMod N)) : ℂ) := by
  rw [← AddChar.map_add_eq_mul]; congr 1
  simp only [Int.cast_mul, intCast_cyclicShiftFin, Int.cast_neg, neg_mul, neg_neg]; push_cast; ring

private lemma fin_ofNat_val_lt {N : ℕ} [NeZero N] {n : ℕ} (hn : n < N) :
    Fin.ofNat N n = ⟨n, hn⟩ := Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hn])

private lemma norm_sum_af_terms_le {N : ℕ} [NeZero N] (s : Finset (Fin N)) (a b : Fin N → ℂ)
    (ha : IsUnimodularSeq a) (hb : IsUnimodularSeq b) (τ v : ℤ) :
    ‖∑ t ∈ s, a t * star (b (cyclicShiftFin t τ)) *
        (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _t ∈ s, (1 : ℝ)
  · exact le_of_eq (Finset.sum_congr rfl fun t _ ↦ by
      rw [norm_mul, norm_mul, norm_star, ha.norm_apply t, hb.norm_apply _,
        stdAddChar_norm, one_mul, one_mul])
  · simp

private lemma card_filter_attach_le {N b : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (s : Finset ℕ) (hs : ∀ n ∈ s, n < N) (hsub : ∀ t : Fin N, p t → t.1 ∈ s)
    (hc : s.card ≤ b) : (Finset.univ.filter p).card ≤ b := by
  have hle : Finset.univ.filter p ⊆ s.attachFin hs := fun t ht ↦ by
    rw [Finset.mem_attachFin]; exact hsub t (Finset.mem_filter.mp ht).2
  exact (Finset.card_le_card hle).trans (by rw [Finset.card_attachFin]; exact hc)
end PrivateHelpers

/-! ### Periodic Ambiguity Function -/

section PeriodicAF

variable {N : ℕ} [NeZero N]

/-- The periodic cross-ambiguity function `AF_{a, b}(τ, v)`. -/
noncomputable def periodicAF (a b : Fin N → ℂ) (τ v : ℤ) : ℂ :=
  ∑ t : Fin N, a t * star (b (cyclicShiftFin t τ)) *
    (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)

theorem periodicAF_def (a b : Fin N → ℂ) (τ v : ℤ) :
    periodicAF a b τ v =
      ∑ t : Fin N, a t * star (b (cyclicShiftFin t τ)) *
        (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) := by rfl

theorem periodicAF_congr_fst (a b : Fin N → ℂ) {τ₁ τ₂ : ℤ} (v : ℤ)
    (h : (τ₁ : ZMod N) = (τ₂ : ZMod N)) : periodicAF a b τ₁ v = periodicAF a b τ₂ v :=
  Finset.sum_congr rfl fun t _ ↦ by rw [cyclicShiftFin_congr t h]

/-- Periodicity of `periodicAF` in the delay shift `τ` modulo `N`. -/
theorem periodicAF_add_fst (a b : Fin N → ℂ) (τ k v : ℤ) :
    periodicAF a b (τ + k * N) v = periodicAF a b τ v := periodicAF_congr_fst a b v (by simp)

theorem periodicAF_congr_snd (a b : Fin N → ℂ) (τ : ℤ) {v₁ v₂ : ℤ}
    (h : (v₁ : ZMod N) = (v₂ : ZMod N)) : periodicAF a b τ v₁ = periodicAF a b τ v₂ :=
  Finset.sum_congr rfl fun t _ ↦ by simp only [Int.cast_mul, h]

/-- Periodicity of `periodicAF` in the Doppler shift `v` modulo `N`. -/
theorem periodicAF_add_snd (a b : Fin N → ℂ) (τ v k : ℤ) :
    periodicAF a b τ (v + k * N) = periodicAF a b τ v := periodicAF_congr_snd a b τ (by simp)

/-- Exact adjoint-negation identity:
`periodicAF a b (-τ) v = ω_N^{v τ} * star (periodicAF b a τ (-v))`. -/
theorem periodicAF_neg_fst (a b : Fin N → ℂ) (τ v : ℤ) :
    periodicAF a b (-τ) v =
      (ZMod.stdAddChar ((v * τ : ℤ) : ZMod N) : ℂ) * star (periodicAF b a τ (-v)) := by
  rw [periodicAF_def, periodicAF_def, star_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (cyclicShiftFinEquiv (-τ)) _ _ fun t ↦ ?_
  simp only [cyclicShiftFinEquiv_apply, cyclicShiftFin_neg_add_cancel, star_mul, star_star,
    star_stdAddChar]
  rw [stdAddChar_phase_shift t τ v]; ring

/-- Negating both delay and Doppler and swapping sequences preserves periodic ambiguity norm. -/
theorem norm_periodicAF_neg (a b : Fin N → ℂ) (τ v : ℤ) :
    ‖periodicAF a b (-τ) (-v)‖ = ‖periodicAF b a τ v‖ := by
  rw [periodicAF_neg_fst, norm_mul, stdAddChar_norm, one_mul, norm_star, neg_neg]

/-- Negating only delay swaps sequences and negates Doppler in periodic ambiguity norm. -/
theorem norm_periodicAF_neg_fst (a b : Fin N → ℂ) (τ v : ℤ) :
    ‖periodicAF a b (-τ) v‖ = ‖periodicAF b a τ (-v)‖ := by
  simpa only [neg_neg] using norm_periodicAF_neg a b τ (-v)

/-- At `(0, 0)`, the periodic auto-ambiguity function of a unimodular sequence equals `N`. -/
theorem periodicAF_self_zero {a : Fin N → ℂ} (ha : IsUnimodularSeq a) :
    periodicAF a a 0 0 = N := by
  simp only [periodicAF_def, cyclicShiftFin_zero, zero_mul, Int.cast_zero,
    AddChar.map_zero_eq_one, mul_one, ha.mul_star_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- At delay `0`, the periodic auto-AF vanishes whenever `(v : ZMod N) ≠ 0`. -/
theorem periodicAF_self_zero_fst_of_ne {a : Fin N → ℂ} (ha : IsUnimodularSeq a) {v : ℤ}
    (hv : (v : ZMod N) ≠ 0) : periodicAF a a 0 v = 0 := by
  simp only [periodicAF_def, cyclicShiftFin_zero]
  have hsum : ∑ t : Fin N, a t * star (a t) *
      (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) =
      ∑ t : Fin N, (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [ha.mul_star_self t, one_mul]
  rw [hsum]; exact sum_stdAddChar_mul_eq_zero hv

theorem periodicAF_self_zero_fst_of_abs_lt {a : Fin N → ℂ} (ha : IsUnimodularSeq a) {v : ℤ}
    (hv0 : v ≠ 0) (hvN : |v| < N) : periodicAF a a 0 v = 0 :=
  periodicAF_self_zero_fst_of_ne ha (zmod_intCast_ne_zero_of_abs_lt hv0 hvN)

/-- Magnitude upper bound `‖periodicAF a b τ v‖ ≤ N` for unimodular sequences. -/
theorem norm_periodicAF_le {a b : Fin N → ℂ} (ha : IsUnimodularSeq a) (hb : IsUnimodularSeq b)
    (τ v : ℤ) : ‖periodicAF a b τ v‖ ≤ N := by
  rw [periodicAF_def]; simpa using norm_sum_af_terms_le Finset.univ a b ha hb τ v
end PeriodicAF

/-! ### Aperiodic Ambiguity Function -/

section AperiodicAF

variable {N : ℕ} [NeZero N]

/-- The aperiodic cross-ambiguity function `AF̂_{a, b}(τ, v)`. -/
noncomputable def aperiodicAF (a b : Fin N → ℂ) (τ v : ℤ) : ℂ :=
  ∑ t : Fin N,
    if h : 0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N then
      a t * star (b ⟨Int.natAbs ((t.1 : ℤ) + τ), by omega⟩) *
        (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
    else 0

theorem aperiodicAF_def (a b : Fin N → ℂ) (τ v : ℤ) :
    aperiodicAF a b τ v =
      ∑ t : Fin N,
        if h : 0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N then
          a t * star (b ⟨Int.natAbs ((t.1 : ℤ) + τ), by omega⟩) *
            (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
        else 0 := by rfl

private lemma aperiodicAF_eq_sum_filter (a b : Fin N → ℂ) (τ v : ℤ) :
    aperiodicAF a b τ v =
      ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ 0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N),
        a t * star (b (cyclicShiftFin t τ)) *
          (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) := by
  rw [aperiodicAF_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · rw [cyclicShiftFin_eq_of_nonneg_and_lt h.1 h.2]
  · rfl

private lemma aperiodicAF_sum_nbij (a b : Fin N → ℂ) (τ v : ℤ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < N)
    (hiff : ∀ t : Fin N, (0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N) ↔ t.1 ∈ s)
    (g : ℕ → ℕ) (hg : ∀ t : Fin N, t.1 ∈ s → cyclicShiftFin t τ = Fin.ofNat N (g t.1)) :
    aperiodicAF a b τ v = ∑ t ∈ s, a (Fin.ofNat N t) * star (b (Fin.ofNat N (g t))) *
      (ZMod.stdAddChar ((v * (t : ℤ) : ℤ) : ZMod N) : ℂ) := by
  rw [aperiodicAF_eq_sum_filter]
  refine Finset.sum_nbij' (fun t : Fin N ↦ t.1) (Fin.ofNat N)
    (fun t ht ↦ (hiff t).mp (Finset.mem_filter.mp ht).2)
    (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr <| by
      simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hs n hn)] using hn⟩)
    (fun t _ ↦ fin_ofNat_val_lt t.isLt)
    (fun n hn ↦ by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hs n hn)])
    (fun t ht ↦ ?_)
  rw [fin_ofNat_val_lt t.isLt, hg t ((hiff t).mp (Finset.mem_filter.mp ht).2)]

/-- Explicit sum representation of `aperiodicAF` for `0 ≤ τ < N`. -/
theorem aperiodicAF_eq_sum_range (a b : Fin N → ℂ) {τ : ℤ} (h0 : 0 ≤ τ) (hlt : τ < N) (v : ℤ) :
    aperiodicAF a b τ v = ∑ t ∈ Finset.range (N - Int.natAbs τ),
      a (Fin.ofNat N t) * star (b (Fin.ofNat N (t + Int.natAbs τ))) *
        (ZMod.stdAddChar ((v * (t : ℤ) : ℤ) : ZMod N) : ℂ) := by
  have hτeq : (Int.natAbs τ : ℤ) = τ := Int.natAbs_of_nonneg h0
  refine aperiodicAF_sum_nbij a b τ v _ (fun n hn ↦ by rw [Finset.mem_range] at hn; omega)
    (fun t ↦ by rw [Finset.mem_range]; omega) (fun n ↦ n + Int.natAbs τ) (fun t ht ↦ ?_)
  rw [Finset.mem_range] at ht
  rw [cyclicShiftFin_eq_of_add_lt h0 (by omega),
    fin_ofNat_val_lt (by omega : t.1 + Int.natAbs τ < N)]

/-- Explicit sum representation of `aperiodicAF` for `τ < 0`. -/
theorem aperiodicAF_eq_sum_Ico (a b : Fin N → ℂ) {τ : ℤ} (hlt : τ < 0) (v : ℤ) :
    aperiodicAF a b τ v = ∑ t ∈ Finset.Ico (Int.natAbs τ) N,
      a (Fin.ofNat N t) * star (b (Fin.ofNat N (t - Int.natAbs τ))) *
        (ZMod.stdAddChar ((v * (t : ℤ) : ℤ) : ZMod N) : ℂ) := by
  have hτeq : (Int.natAbs τ : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos hlt.le
  refine aperiodicAF_sum_nbij a b τ v _ (fun _ hn ↦ (Finset.mem_Ico.mp hn).2)
    (fun t ↦ by rw [Finset.mem_Ico]; have := t.isLt; omega) (fun n ↦ n - Int.natAbs τ)
    (fun t ht ↦ ?_)
  rw [Finset.mem_Ico] at ht
  rw [cyclicShiftFin_eq_of_nonneg_and_lt (by omega) (by omega),
    fin_ofNat_val_lt ((Nat.sub_le _ _).trans_lt t.isLt)]
  exact Fin.ext (by dsimp only; omega)

/-- `aperiodicAF` vanishes whenever `|τ| ≥ N`. -/
theorem aperiodicAF_eq_zero_of_abs_ge (a b : Fin N → ℂ) {τ : ℤ} (hτ : (N : ℤ) ≤ |τ|) (v : ℤ) :
    aperiodicAF a b τ v = 0 := by
  rw [aperiodicAF_eq_sum_filter]
  have hempty :
      Finset.univ.filter (fun t : Fin N ↦ 0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro t _
    rcases le_or_gt 0 τ with h0 | hneg
    · have : τ = |τ| := (abs_of_nonneg h0).symm; omega
    · have : -τ = |τ| := (abs_of_neg hneg).symm; omega
  rw [hempty, Finset.sum_empty]

/-- At zero delay `τ = 0`, the aperiodic and periodic cross-ambiguity functions coincide. -/
theorem aperiodicAF_zero_fst_eq_periodicAF (a b : Fin N → ℂ) (v : ℤ) :
    aperiodicAF a b 0 v = periodicAF a b 0 v := by
  rw [aperiodicAF_eq_sum_filter, periodicAF_def]
  rw [Finset.filter_eq_self.mpr fun t _ ↦ by omega]

/-- Exact adjoint-negation identity:
`aperiodicAF a b (-τ) v = ω_N^{v τ} * star (aperiodicAF b a τ (-v))`. -/
theorem aperiodicAF_neg_fst (a b : Fin N → ℂ) (τ v : ℤ) :
    aperiodicAF a b (-τ) v =
      (ZMod.stdAddChar ((v * τ : ℤ) : ZMod N) : ℂ) * star (aperiodicAF b a τ (-v)) := by
  rw [aperiodicAF_eq_sum_filter, aperiodicAF_eq_sum_filter, star_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t ↦ cyclicShiftFin t (-τ)) (fun u ↦ cyclicShiftFin u τ)
    (fun t ht ↦ ?_) (fun u hu ↦ ?_) (fun t _ ↦ cyclicShiftFin_neg_add_cancel t τ)
    (fun u _ ↦ cyclicShiftFin_neg_cancel u τ) (fun t _ ↦ ?_)
  · rw [Finset.mem_filter] at ht ⊢
    have : ((cyclicShiftFin t (-τ)).1 : ℤ) = (t.1 : ℤ) + (-τ) := by
      rw [cyclicShiftFin_eq_of_nonneg_and_lt ht.2.1 ht.2.2]; simp only; omega
    exact ⟨Finset.mem_univ _, by omega⟩
  · rw [Finset.mem_filter] at hu ⊢
    have : ((cyclicShiftFin u τ).1 : ℤ) = (u.1 : ℤ) + τ := by
      rw [cyclicShiftFin_eq_of_nonneg_and_lt hu.2.1 hu.2.2]; simp only; omega
    exact ⟨Finset.mem_univ _, by omega⟩
  · simp only [cyclicShiftFin_neg_add_cancel, star_mul, star_star, star_stdAddChar]
    rw [stdAddChar_phase_shift t τ v]; ring

/-- Negating both delay and Doppler and swapping sequences preserves aperiodic ambiguity norm. -/
theorem norm_aperiodicAF_neg (a b : Fin N → ℂ) (τ v : ℤ) :
    ‖aperiodicAF a b (-τ) (-v)‖ = ‖aperiodicAF b a τ v‖ := by
  rw [aperiodicAF_neg_fst, norm_mul, stdAddChar_norm, one_mul, norm_star, neg_neg]

/-- Negating only delay swaps sequences and negates Doppler in aperiodic ambiguity norm. -/
theorem norm_aperiodicAF_neg_fst (a b : Fin N → ℂ) (τ v : ℤ) :
    ‖aperiodicAF a b (-τ) v‖ = ‖aperiodicAF b a τ (-v)‖ := by
  simpa only [neg_neg] using norm_aperiodicAF_neg a b τ (-v)

/-- At `(0, 0)`, the aperiodic auto-ambiguity function of a unimodular sequence equals `N`. -/
theorem aperiodicAF_self_zero {a : Fin N → ℂ} (ha : IsUnimodularSeq a) :
    aperiodicAF a a 0 0 = N := by
  rw [aperiodicAF_zero_fst_eq_periodicAF, periodicAF_self_zero ha]

/-- At delay `0`, the aperiodic auto-AF vanishes whenever `(v : ZMod N) ≠ 0`. -/
theorem aperiodicAF_self_zero_fst_of_ne {a : Fin N → ℂ} (ha : IsUnimodularSeq a) {v : ℤ}
    (hv : (v : ZMod N) ≠ 0) : aperiodicAF a a 0 v = 0 := by
  rw [aperiodicAF_zero_fst_eq_periodicAF, periodicAF_self_zero_fst_of_ne ha hv]

theorem aperiodicAF_self_zero_fst_of_abs_lt {a : Fin N → ℂ} (ha : IsUnimodularSeq a) {v : ℤ}
    (hv0 : v ≠ 0) (hvN : |v| < N) : aperiodicAF a a 0 v = 0 :=
  aperiodicAF_self_zero_fst_of_ne ha (zmod_intCast_ne_zero_of_abs_lt hv0 hvN)

private lemma card_filter_aperiodic_le {N : ℕ} (τ : ℤ) :
    (Finset.univ.filter (fun t : Fin N ↦ 0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N)).card ≤
      N - Int.natAbs τ := by
  have habs : (Int.natAbs τ : ℤ) = |τ| := Int.natCast_natAbs τ
  rcases le_or_gt (N : ℤ) |τ| with hge | hlt
  · exact card_filter_attach_le _ ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun t ht ↦ by
        rcases le_or_gt 0 τ with h0 | hn <;> [have := abs_of_nonneg h0; have := abs_of_neg hn] <;>
          omega)
      (by simp)
  · rcases le_or_gt 0 τ with h0 | hneg
    · have : (Int.natAbs τ : ℤ) = τ := Int.natAbs_of_nonneg h0
      exact card_filter_attach_le _ (Finset.range (N - Int.natAbs τ))
        (fun _ hm ↦ by rw [Finset.mem_range] at hm; omega)
        (fun _ ht ↦ by rw [Finset.mem_range]; omega) (by rw [Finset.card_range])
    · have : (Int.natAbs τ : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos hneg.le
      exact card_filter_attach_le _ (Finset.Ico (Int.natAbs τ) N)
        (fun _ hm ↦ (Finset.mem_Ico.mp hm).2) (fun _ ht ↦ by rw [Finset.mem_Ico]; omega)
        (by rw [Nat.card_Ico])

/-- Sharp magnitude bound `‖aperiodicAF a b τ v‖ ≤ (N - Int.natAbs τ : ℕ)`. -/
theorem norm_aperiodicAF_le_sub {a b : Fin N → ℂ} (ha : IsUnimodularSeq a)
    (hb : IsUnimodularSeq b) (τ v : ℤ) : ‖aperiodicAF a b τ v‖ ≤ (N - Int.natAbs τ : ℕ) := by
  rw [aperiodicAF_eq_sum_filter]
  exact (norm_sum_af_terms_le _ a b ha hb τ v).trans (Nat.cast_le.mpr (card_filter_aperiodic_le τ))

/-- Magnitude upper bound `‖aperiodicAF a b τ v‖ ≤ N` for unimodular sequences. -/
theorem norm_aperiodicAF_le {a b : Fin N → ℂ} (ha : IsUnimodularSeq a)
    (hb : IsUnimodularSeq b) (τ v : ℤ) : ‖aperiodicAF a b τ v‖ ≤ N :=
  (norm_aperiodicAF_le_sub ha hb τ v).trans (Nat.cast_le.mpr (Nat.sub_le N (Int.natAbs τ)))

private lemma card_filter_not_aperiodic_le {N : ℕ} {τ : ℤ} (hτ : |τ| ≤ N) :
    (Finset.univ.filter (fun t : Fin N ↦ ¬ (0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N))).card ≤
      Int.natAbs τ := by
  have habs : (Int.natAbs τ : ℤ) = |τ| := Int.natCast_natAbs τ
  rcases le_or_gt 0 τ with h0 | hneg
  · have : (Int.natAbs τ : ℤ) = τ := Int.natAbs_of_nonneg h0
    exact card_filter_attach_le _ (Finset.Ico (N - Int.natAbs τ) N)
      (fun _ hm ↦ (Finset.mem_Ico.mp hm).2)
      (fun t ht ↦ by rw [Finset.mem_Ico]; have := t.isLt; omega)
      (by rw [Nat.card_Ico]; omega)
  · have : (Int.natAbs τ : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos hneg.le
    exact card_filter_attach_le _ (Finset.range (Int.natAbs τ))
      (fun _ hm ↦ by rw [Finset.mem_range] at hm; omega)
      (fun t ht ↦ by rw [Finset.mem_range]; omega) (by rw [Finset.card_range])

/-- Difference between periodic and aperiodic AFs has magnitude at most `Int.natAbs τ` when
`|τ| ≤ N`. -/
theorem norm_periodicAF_sub_aperiodicAF_le {a b : Fin N → ℂ} (ha : IsUnimodularSeq a)
    (hb : IsUnimodularSeq b) {τ : ℤ} (hτ : |τ| ≤ N) (v : ℤ) :
    ‖periodicAF a b τ v - aperiodicAF a b τ v‖ ≤ Int.natAbs τ := by
  rw [periodicAF_def, aperiodicAF_def, ← Finset.sum_sub_distrib]
  have hsub :
      ∑ t : Fin N, (a t * star (b (cyclicShiftFin t τ)) *
          (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) -
        if h : 0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N then
          a t * star (b ⟨Int.natAbs ((t.1 : ℤ) + τ), by omega⟩) *
            (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ ¬ (0 ≤ (t.1 : ℤ) + τ ∧ (t.1 : ℤ) + τ < N)),
        a t * star (b (cyclicShiftFin t τ)) *
          (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [cyclicShiftFin_eq_of_nonneg_and_lt h.1 h.2, sub_self]
    · rw [sub_zero]
  rw [hsub]
  exact (norm_sum_af_terms_le _ a b ha hb τ v).trans
    (Nat.cast_le.mpr (card_filter_not_aperiodic_le hτ))
end AperiodicAF

/-! ### Low-Ambiguity Zone Region -/

section LAZRegion
/-- The rectangular low-ambiguity zone `(-Zx, Zx) × (-Zy, Zy)` in `ℤ × ℤ`. -/
@[expose] def lazRegion (Zx Zy : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ioo (-(Zx : ℤ)) Zx ×ˢ Finset.Ioo (-(Zy : ℤ)) Zy

theorem lazRegion_def (Zx Zy : ℕ) :
    lazRegion Zx Zy = Finset.Ioo (-(Zx : ℤ)) Zx ×ˢ Finset.Ioo (-(Zy : ℤ)) Zy := rfl

@[grind =] theorem mem_lazRegion_iff {Zx Zy : ℕ} {p : ℤ × ℤ} :
    p ∈ lazRegion Zx Zy ↔ -(Zx : ℤ) < p.1 ∧ p.1 < Zx ∧ -(Zy : ℤ) < p.2 ∧ p.2 < Zy := by
  simp [lazRegion, and_assoc]

theorem mem_lazRegion_iff_abs {Zx Zy : ℕ} {p : ℤ × ℤ} :
    p ∈ lazRegion Zx Zy ↔ |p.1| < Zx ∧ |p.2| < Zy := by
  rw [mem_lazRegion_iff, abs_lt, abs_lt, and_assoc]

theorem neg_mem_lazRegion_iff {Zx Zy : ℕ} {p : ℤ × ℤ} :
    (-p.1, -p.2) ∈ lazRegion Zx Zy ↔ p ∈ lazRegion Zx Zy := by simp only [mem_lazRegion_iff]; omega

theorem neg_fst_mem_lazRegion_iff {Zx Zy : ℕ} {p : ℤ × ℤ} :
    (-p.1, p.2) ∈ lazRegion Zx Zy ↔ p ∈ lazRegion Zx Zy := by simp only [mem_lazRegion_iff]; omega

theorem neg_snd_mem_lazRegion_iff {Zx Zy : ℕ} {p : ℤ × ℤ} :
    (p.1, -p.2) ∈ lazRegion Zx Zy ↔ p ∈ lazRegion Zx Zy := by simp only [mem_lazRegion_iff]; omega

theorem zero_mem_lazRegion_iff {Zx Zy : ℕ} :
    (0, 0) ∈ lazRegion Zx Zy ↔ 0 < Zx ∧ 0 < Zy := by simp only [mem_lazRegion_iff]; omega

theorem lazRegion_mono {Zx₁ Zx₂ Zy₁ Zy₂ : ℕ} (hx : Zx₁ ≤ Zx₂) (hy : Zy₁ ≤ Zy₂) :
    lazRegion Zx₁ Zy₁ ⊆ lazRegion Zx₂ Zy₂ := fun _ hp ↦ by
  rw [mem_lazRegion_iff] at hp ⊢; omega

theorem card_lazRegion {Zx Zy : ℕ} (hx : 0 < Zx) (hy : 0 < Zy) :
    (lazRegion Zx Zy).card = (2 * Zx - 1) * (2 * Zy - 1) := by
  rw [lazRegion, Finset.card_product, Int.card_Ioo, Int.card_Ioo]; congr 1 <;> omega
end LAZRegion

/-! ### Maximum Ambiguity Magnitudes and LAZ Predicates -/

section MaxAFAndLAZ

private lemma autoMax_le_iff_aux {N : ℕ} (K : (Fin N → ℂ) → (Fin N → ℂ) → ℤ → ℤ → ℂ)
    (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) (θ : ℝ) :
    (((S.sup fun a ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun p ↦ ‖K a a p.1 p.2‖₊) : ℝ≥0) : ℝ) ≤
      θ ↔ 0 ≤ θ ∧ ∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖K a a p.1 p.2‖ ≤ θ := by
  constructor
  · refine fun h ↦ ⟨le_trans (NNReal.coe_nonneg _) h, fun a ha p hp hp0 ↦ ?_⟩
    have h1 := Finset.le_sup (f := fun q ↦ ‖K a a q.1 q.2‖₊) (Finset.mem_erase.mpr ⟨hp0, hp⟩)
    have h2 := Finset.le_sup
      (f := fun b ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun q ↦ ‖K b b q.1 q.2‖₊) ha
    exact (NNReal.coe_le_coe.mpr (h1.trans h2)).trans h
  · rintro ⟨hθ, hall⟩
    have hnn : (S.sup fun a ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun p ↦ ‖K a a p.1 p.2‖₊) ≤
        ⟨θ, hθ⟩ := Finset.sup_le fun a ha ↦ Finset.sup_le fun p hp ↦
      NNReal.coe_le_coe.mp (hall a ha p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq rfl

private lemma crossMax_le_iff_aux {N : ℕ} (K : (Fin N → ℂ) → (Fin N → ℂ) → ℤ → ℤ → ℂ)
    (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) (θ : ℝ) :
    (((S.sup fun a ↦ S.sup fun b ↦ @ite _ (a = b) (Classical.propDecidable _) 0
      ((lazRegion Zx Zy).sup fun p ↦ ‖K a b p.1 p.2‖₊)) : ℝ≥0) : ℝ) ≤ θ ↔
      0 ≤ θ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖K a b p.1 p.2‖ ≤ θ := by
  constructor
  · refine fun h ↦ ⟨le_trans (NNReal.coe_nonneg _) h, fun a ha b hb hab p hp ↦ ?_⟩
    have h1 := Finset.le_sup (f := fun q ↦ ‖K a b q.1 q.2‖₊) hp
    have hite : ((lazRegion Zx Zy).sup fun q ↦ ‖K a b q.1 q.2‖₊) =
        @ite _ (a = b) (Classical.propDecidable _) 0
          ((lazRegion Zx Zy).sup fun q ↦ ‖K a b q.1 q.2‖₊) := by simp [hab]
    have h2 := (Finset.le_sup (f := fun d ↦ @ite _ (a = d) (Classical.propDecidable _) 0
        ((lazRegion Zx Zy).sup fun q ↦ ‖K a d q.1 q.2‖₊)) hb).trans
      (Finset.le_sup (f := fun c ↦ S.sup fun d ↦ @ite _ (c = d) (Classical.propDecidable _) 0
        ((lazRegion Zx Zy).sup fun q ↦ ‖K c d q.1 q.2‖₊)) ha)
    exact (NNReal.coe_le_coe.mpr (h1.trans (hite ▸ h2))).trans h
  · rintro ⟨hθ, hall⟩
    have hnn : (S.sup fun a ↦ S.sup fun b ↦ @ite _ (a = b) (Classical.propDecidable _) 0
        ((lazRegion Zx Zy).sup fun p ↦ ‖K a b p.1 p.2‖₊)) ≤ ⟨θ, hθ⟩ := by
      refine Finset.sup_le fun a ha ↦ Finset.sup_le fun b hb ↦ ?_
      split_ifs with hab
      · exact bot_le
      · exact Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.mp (hall a ha b hb hab p hp)
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq rfl

private lemma maxAF_mono_zone_aux {N : ℕ} (K : (Fin N → ℂ) → (Fin N → ℂ) → ℤ → ℤ → ℂ)
    (maxAF : Finset (Fin N → ℂ) → ℕ → ℕ → ℝ) (S : Finset (Fin N → ℂ)) {Zx₁ Zx₂ Zy₁ Zy₂ : ℕ}
    (hx : Zx₁ ≤ Zx₂) (hy : Zy₁ ≤ Zy₂)
    (hmax : ∀ {Zx Zy θ}, maxAF S Zx Zy ≤ θ ↔ 0 ≤ θ ∧
      (∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖K a a p.1 p.2‖ ≤ θ) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖K a b p.1 p.2‖ ≤ θ)) :
    maxAF S Zx₁ Zy₁ ≤ maxAF S Zx₂ Zy₂ := by
  rw [hmax]; have h2 := hmax.mp (le_rfl : maxAF S Zx₂ Zy₂ ≤ maxAF S Zx₂ Zy₂)
  exact ⟨h2.1, fun a ha p hp hp0 ↦ h2.2.1 a ha p (lazRegion_mono hx hy hp) hp0,
    fun a ha b hb hab p hp ↦ h2.2.2 a ha b hb hab p (lazRegion_mono hx hy hp)⟩

private lemma isLAZ_iff_of_mem {N M Zx Zy : ℕ} {θ : ℝ}
    {S : Finset (Fin N → ℂ)} {s : Fin M → Fin N → ℂ}
    (K : (Fin N → ℂ) → (Fin N → ℂ) → ℤ → ℤ → ℂ) (maxAF : Finset (Fin N → ℂ) → ℕ → ℕ → ℝ)
    (hs : Function.Injective s) (hS : ∀ a, a ∈ S ↔ ∃ i, s i = a)
    (hmax : ∀ {θ'}, maxAF S Zx Zy ≤ θ' ↔ 0 ≤ θ' ∧
      (∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖K a a p.1 p.2‖ ≤ θ') ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖K a b p.1 p.2‖ ≤ θ')) :
    (S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧ Zy ≤ N ∧
      maxAF S Zx Zy ≤ θ) ↔ (∀ i, IsUnimodularSeq (s i)) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧
        Zy ≤ N ∧ 0 ≤ θ ∧
        (∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖K (s i) (s i) p.1 p.2‖ ≤ θ) ∧
        (∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖K (s i) (s j) p.1 p.2‖ ≤ θ) := by
  have hcard : S.card = M := by
    have heq : S = Finset.univ.map ⟨s, hs⟩ := by ext a; rw [Finset.mem_map]; simpa using hS a
    rw [heq, Finset.card_map, Finset.card_fin]
  rw [hmax]; simp only [hcard, true_and, hS]
  constructor
  · rintro ⟨hunim, hx0, hxN, hy0, hyN, hθ, hauto, hcross⟩
    exact ⟨fun i ↦ hunim (s i) ⟨i, rfl⟩, hx0, hxN, hy0, hyN, hθ,
      fun i p hp hp0 ↦ hauto (s i) ⟨i, rfl⟩ p hp hp0,
      fun i j hij p hp ↦ hcross (s i) ⟨i, rfl⟩ (s j) ⟨j, rfl⟩ (fun heq ↦ hij (hs heq)) p hp⟩
  · rintro ⟨hunim, hx0, hxN, hy0, hyN, hθ, hauto, hcross⟩
    refine ⟨fun a ⟨i, hi⟩ ↦ hi ▸ hunim i, hx0, hxN, hy0, hyN, hθ,
      fun a ⟨i, hi⟩ p hp hp0 ↦ hi ▸ hauto i p hp hp0, ?_⟩
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab p hp; exact hcross i j (fun heq ↦ hab (congrArg s heq)) p hp

variable {N : ℕ} [NeZero N]

/-- Maximum periodic auto-ambiguity magnitude over nonzero shifts in `lazRegion Zx Zy`. -/
noncomputable def periodicAutoMax (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : ℝ :=
  ((S.sup fun a ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun p ↦ ‖periodicAF a a p.1 p.2‖₊ :
    ℝ≥0) : ℝ)

theorem periodicAutoMax_def (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : periodicAutoMax S Zx Zy =
    ((S.sup fun a ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun p ↦ ‖periodicAF a a p.1 p.2‖₊ :
      ℝ≥0) : ℝ) := by rfl

theorem periodicAutoMax_nonneg (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    0 ≤ periodicAutoMax S Zx Zy := NNReal.coe_nonneg _

theorem periodicAutoMax_le_iff {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ} {θ : ℝ} :
    periodicAutoMax S Zx Zy ≤ θ ↔
      0 ≤ θ ∧ ∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖periodicAF a a p.1 p.2‖ ≤ θ :=
  autoMax_le_iff_aux periodicAF S Zx Zy θ

theorem norm_periodicAF_self_le_periodicAutoMax {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ}
    {a : Fin N → ℂ} (ha : a ∈ S) {p : ℤ × ℤ} (hp : p ∈ lazRegion Zx Zy) (hp0 : p ≠ (0, 0)) :
    ‖periodicAF a a p.1 p.2‖ ≤ periodicAutoMax S Zx Zy :=
  (periodicAutoMax_le_iff.mp le_rfl).2 a ha p hp hp0

/-- Maximum periodic cross-ambiguity magnitude over distinct sequences in `S`. -/
noncomputable def periodicCrossMax (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : ℝ :=
  ((S.sup fun a ↦ S.sup fun b ↦ @ite _ (a = b) (Classical.propDecidable _) 0
    ((lazRegion Zx Zy).sup fun p ↦ ‖periodicAF a b p.1 p.2‖₊) : ℝ≥0) : ℝ)

theorem periodicCrossMax_def (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : periodicCrossMax S Zx Zy =
    ((S.sup fun a ↦ S.sup fun b ↦ @ite _ (a = b) (Classical.propDecidable _) 0
      ((lazRegion Zx Zy).sup fun p ↦ ‖periodicAF a b p.1 p.2‖₊) : ℝ≥0) : ℝ) := by rfl

theorem periodicCrossMax_nonneg (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    0 ≤ periodicCrossMax S Zx Zy := NNReal.coe_nonneg _

theorem periodicCrossMax_le_iff {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ} {θ : ℝ} :
    periodicCrossMax S Zx Zy ≤ θ ↔
      0 ≤ θ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖periodicAF a b p.1 p.2‖ ≤ θ :=
  crossMax_le_iff_aux periodicAF S Zx Zy θ

theorem norm_periodicAF_le_periodicCrossMax {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ}
    {a b : Fin N → ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {p : ℤ × ℤ}
    (hp : p ∈ lazRegion Zx Zy) : ‖periodicAF a b p.1 p.2‖ ≤ periodicCrossMax S Zx Zy :=
  (periodicCrossMax_le_iff.mp le_rfl).2 a ha b hb hab p hp

/-- Maximum periodic ambiguity magnitude over `lazRegion Zx Zy`. -/
noncomputable def periodicMaxAF (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : ℝ :=
  max (periodicAutoMax S Zx Zy) (periodicCrossMax S Zx Zy)

theorem periodicMaxAF_def (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    periodicMaxAF S Zx Zy = max (periodicAutoMax S Zx Zy) (periodicCrossMax S Zx Zy) := by rfl

theorem periodicMaxAF_nonneg (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    0 ≤ periodicMaxAF S Zx Zy := le_max_of_le_left (periodicAutoMax_nonneg S Zx Zy)

theorem periodicMaxAF_le_iff {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ} {θ : ℝ} :
    periodicMaxAF S Zx Zy ≤ θ ↔ 0 ≤ θ ∧
      (∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖periodicAF a a p.1 p.2‖ ≤ θ) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖periodicAF a b p.1 p.2‖ ≤ θ) := by
  rw [periodicMaxAF_def, max_le_iff, periodicAutoMax_le_iff, periodicCrossMax_le_iff]; tauto

theorem periodicMaxAF_mono_zone {S : Finset (Fin N → ℂ)} {Zx₁ Zx₂ Zy₁ Zy₂ : ℕ}
    (hx : Zx₁ ≤ Zx₂) (hy : Zy₁ ≤ Zy₂) : periodicMaxAF S Zx₁ Zy₁ ≤ periodicMaxAF S Zx₂ Zy₂ :=
  maxAF_mono_zone_aux periodicAF periodicMaxAF S hx hy periodicMaxAF_le_iff

/-- Maximum aperiodic auto-ambiguity magnitude over nonzero shifts in `lazRegion Zx Zy`. -/
noncomputable def aperiodicAutoMax (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : ℝ :=
  ((S.sup fun a ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun p ↦ ‖aperiodicAF a a p.1 p.2‖₊ :
    ℝ≥0) : ℝ)

theorem aperiodicAutoMax_def (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : aperiodicAutoMax S Zx Zy =
    ((S.sup fun a ↦ ((lazRegion Zx Zy).erase (0, 0)).sup fun p ↦ ‖aperiodicAF a a p.1 p.2‖₊ :
      ℝ≥0) : ℝ) := by rfl

theorem aperiodicAutoMax_nonneg (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    0 ≤ aperiodicAutoMax S Zx Zy := NNReal.coe_nonneg _

theorem aperiodicAutoMax_le_iff {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ} {θ : ℝ} :
    aperiodicAutoMax S Zx Zy ≤ θ ↔
      0 ≤ θ ∧ ∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖aperiodicAF a a p.1 p.2‖ ≤ θ :=
  autoMax_le_iff_aux aperiodicAF S Zx Zy θ

theorem norm_aperiodicAF_self_le_aperiodicAutoMax {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ}
    {a : Fin N → ℂ} (ha : a ∈ S) {p : ℤ × ℤ} (hp : p ∈ lazRegion Zx Zy) (hp0 : p ≠ (0, 0)) :
    ‖aperiodicAF a a p.1 p.2‖ ≤ aperiodicAutoMax S Zx Zy :=
  (aperiodicAutoMax_le_iff.mp le_rfl).2 a ha p hp hp0

/-- Maximum aperiodic cross-ambiguity magnitude over distinct sequences in `S`. -/
noncomputable def aperiodicCrossMax (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : ℝ :=
  ((S.sup fun a ↦ S.sup fun b ↦ @ite _ (a = b) (Classical.propDecidable _) 0
    ((lazRegion Zx Zy).sup fun p ↦ ‖aperiodicAF a b p.1 p.2‖₊) : ℝ≥0) : ℝ)

theorem aperiodicCrossMax_def (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : aperiodicCrossMax S Zx Zy =
    ((S.sup fun a ↦ S.sup fun b ↦ @ite _ (a = b) (Classical.propDecidable _) 0
      ((lazRegion Zx Zy).sup fun p ↦ ‖aperiodicAF a b p.1 p.2‖₊) : ℝ≥0) : ℝ) := by rfl

theorem aperiodicCrossMax_nonneg (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    0 ≤ aperiodicCrossMax S Zx Zy := NNReal.coe_nonneg _

theorem aperiodicCrossMax_le_iff {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ} {θ : ℝ} :
    aperiodicCrossMax S Zx Zy ≤ θ ↔
      0 ≤ θ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖aperiodicAF a b p.1 p.2‖ ≤ θ :=
  crossMax_le_iff_aux aperiodicAF S Zx Zy θ

theorem norm_aperiodicAF_le_aperiodicCrossMax {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ}
    {a b : Fin N → ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {p : ℤ × ℤ}
    (hp : p ∈ lazRegion Zx Zy) : ‖aperiodicAF a b p.1 p.2‖ ≤ aperiodicCrossMax S Zx Zy :=
  (aperiodicCrossMax_le_iff.mp le_rfl).2 a ha b hb hab p hp

/-- Maximum aperiodic ambiguity magnitude over `lazRegion Zx Zy`. -/
noncomputable def aperiodicMaxAF (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) : ℝ :=
  max (aperiodicAutoMax S Zx Zy) (aperiodicCrossMax S Zx Zy)

theorem aperiodicMaxAF_def (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    aperiodicMaxAF S Zx Zy = max (aperiodicAutoMax S Zx Zy) (aperiodicCrossMax S Zx Zy) := by rfl

theorem aperiodicMaxAF_nonneg (S : Finset (Fin N → ℂ)) (Zx Zy : ℕ) :
    0 ≤ aperiodicMaxAF S Zx Zy := le_max_of_le_left (aperiodicAutoMax_nonneg S Zx Zy)

theorem aperiodicMaxAF_le_iff {S : Finset (Fin N → ℂ)} {Zx Zy : ℕ} {θ : ℝ} :
    aperiodicMaxAF S Zx Zy ≤ θ ↔ 0 ≤ θ ∧
      (∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖aperiodicAF a a p.1 p.2‖ ≤ θ) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖aperiodicAF a b p.1 p.2‖ ≤ θ) := by
  rw [aperiodicMaxAF_def, max_le_iff, aperiodicAutoMax_le_iff, aperiodicCrossMax_le_iff]; tauto

theorem aperiodicMaxAF_mono_zone {S : Finset (Fin N → ℂ)} {Zx₁ Zx₂ Zy₁ Zy₂ : ℕ}
    (hx : Zx₁ ≤ Zx₂) (hy : Zy₁ ≤ Zy₂) : aperiodicMaxAF S Zx₁ Zy₁ ≤ aperiodicMaxAF S Zx₂ Zy₂ :=
  maxAF_mono_zone_aux aperiodicAF aperiodicMaxAF S hx hy aperiodicMaxAF_le_iff

/-- Predicate stating that `S` is a periodic `(M, N, (-Zx, Zx) × (-Zy, Zy), θ)`-LAZ set. -/
def IsPeriodicLAZ (S : Finset (Fin N → ℂ)) (M Zx Zy : ℕ) (θ : ℝ) : Prop :=
  S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧ Zy ≤ N ∧
    periodicMaxAF S Zx Zy ≤ θ

theorem isPeriodicLAZ_def (S : Finset (Fin N → ℂ)) (M Zx Zy : ℕ) (θ : ℝ) :
    IsPeriodicLAZ S M Zx Zy θ = (S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧
      0 < Zy ∧ Zy ≤ N ∧ periodicMaxAF S Zx Zy ≤ θ) := by rfl

theorem isPeriodicLAZ_iff {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ} :
    IsPeriodicLAZ S M Zx Zy θ ↔ S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧
      0 < Zy ∧ Zy ≤ N ∧ periodicMaxAF S Zx Zy ≤ θ := Iff.rfl

theorem IsPeriodicLAZ.mono_bound {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ₁ θ₂ : ℝ}
    (h : IsPeriodicLAZ S M Zx Zy θ₁) (hle : θ₁ ≤ θ₂) : IsPeriodicLAZ S M Zx Zy θ₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans hle⟩

theorem IsPeriodicLAZ.mono_zone {S : Finset (Fin N → ℂ)} {M Zx₁ Zx₂ Zy₁ Zy₂ : ℕ} {θ : ℝ}
    (h : IsPeriodicLAZ S M Zx₂ Zy₂ θ) (hx0 : 0 < Zx₁) (hx : Zx₁ ≤ Zx₂) (hy0 : 0 < Zy₁)
    (hy : Zy₁ ≤ Zy₂) : IsPeriodicLAZ S M Zx₁ Zy₁ θ :=
  ⟨h.1, h.2.1, hx0, hx.trans h.2.2.2.1, hy0, hy.trans h.2.2.2.2.2.1,
    (periodicMaxAF_mono_zone hx hy).trans h.2.2.2.2.2.2⟩

theorem IsPeriodicLAZ.theta_nonneg {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ}
    (h : IsPeriodicLAZ S M Zx Zy θ) : 0 ≤ θ := (periodicMaxAF_nonneg S Zx Zy).trans h.2.2.2.2.2.2

theorem IsPeriodicLAZ.norm_periodicAF_self_le {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ}
    (h : IsPeriodicLAZ S M Zx Zy θ) {a : Fin N → ℂ} (ha : a ∈ S) {p : ℤ × ℤ}
    (hp : p ∈ lazRegion Zx Zy) (hp0 : p ≠ (0, 0)) : ‖periodicAF a a p.1 p.2‖ ≤ θ :=
  (periodicMaxAF_le_iff.mp h.2.2.2.2.2.2).2.1 a ha p hp hp0

theorem IsPeriodicLAZ.norm_periodicAF_le {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ}
    (h : IsPeriodicLAZ S M Zx Zy θ) {a b : Fin N → ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {p : ℤ × ℤ} (hp : p ∈ lazRegion Zx Zy) : ‖periodicAF a b p.1 p.2‖ ≤ θ :=
  (periodicMaxAF_le_iff.mp h.2.2.2.2.2.2).2.2 a ha b hb hab p hp

theorem isPeriodicLAZ_iff_of_mem {M Zx Zy : ℕ} {θ : ℝ} {S : Finset (Fin N → ℂ)}
    {s : Fin M → Fin N → ℂ} (hs : Function.Injective s) (hS : ∀ a, a ∈ S ↔ ∃ i, s i = a) :
    IsPeriodicLAZ S M Zx Zy θ ↔ (∀ i, IsUnimodularSeq (s i)) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧
      Zy ≤ N ∧ 0 ≤ θ ∧
      (∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖periodicAF (s i) (s i) p.1 p.2‖ ≤ θ) ∧
      (∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖periodicAF (s i) (s j) p.1 p.2‖ ≤ θ) :=
  isLAZ_iff_of_mem periodicAF periodicMaxAF hs hS (fun {_} ↦ periodicMaxAF_le_iff)

theorem isPeriodicLAZ_map_iff {M Zx Zy : ℕ} {θ : ℝ} {s : Fin M → Fin N → ℂ}
    (hs : Function.Injective s) : IsPeriodicLAZ (Finset.univ.map ⟨s, hs⟩) M Zx Zy θ ↔
      (∀ i, IsUnimodularSeq (s i)) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧ Zy ≤ N ∧ 0 ≤ θ ∧
        (∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖periodicAF (s i) (s i) p.1 p.2‖ ≤ θ) ∧
        (∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖periodicAF (s i) (s j) p.1 p.2‖ ≤ θ) :=
  isPeriodicLAZ_iff_of_mem hs (fun a ↦ by simp)

theorem isPeriodicLAZ_of_injective {M Zx Zy : ℕ} {θ : ℝ} {s : Fin M → Fin N → ℂ}
    (hs : Function.Injective s) (hunim : ∀ i, IsUnimodularSeq (s i)) (hx0 : 0 < Zx) (hxN : Zx ≤ N)
    (hy0 : 0 < Zy) (hyN : Zy ≤ N) (hθ : 0 ≤ θ)
    (hauto : ∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖periodicAF (s i) (s i) p.1 p.2‖ ≤ θ)
    (hcross : ∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖periodicAF (s i) (s j) p.1 p.2‖ ≤ θ) :
    IsPeriodicLAZ (Finset.univ.map ⟨s, hs⟩) M Zx Zy θ :=
  (isPeriodicLAZ_map_iff hs).mpr ⟨hunim, hx0, hxN, hy0, hyN, hθ, hauto, hcross⟩

/-- Predicate stating that `S` is an aperiodic `(M, N, (-Zx, Zx) × (-Zy, Zy), θ)`-LAZ set. -/
def IsAperiodicLAZ (S : Finset (Fin N → ℂ)) (M Zx Zy : ℕ) (θ : ℝ) : Prop :=
  S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧ Zy ≤ N ∧
    aperiodicMaxAF S Zx Zy ≤ θ

theorem isAperiodicLAZ_def (S : Finset (Fin N → ℂ)) (M Zx Zy : ℕ) (θ : ℝ) :
    IsAperiodicLAZ S M Zx Zy θ = (S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧
      0 < Zy ∧ Zy ≤ N ∧ aperiodicMaxAF S Zx Zy ≤ θ) := by rfl

theorem isAperiodicLAZ_iff {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ} :
    IsAperiodicLAZ S M Zx Zy θ ↔ S.card = M ∧ (∀ a ∈ S, IsUnimodularSeq a) ∧ 0 < Zx ∧ Zx ≤ N ∧
      0 < Zy ∧ Zy ≤ N ∧ aperiodicMaxAF S Zx Zy ≤ θ := Iff.rfl

theorem IsAperiodicLAZ.mono_bound {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ₁ θ₂ : ℝ}
    (h : IsAperiodicLAZ S M Zx Zy θ₁) (hle : θ₁ ≤ θ₂) : IsAperiodicLAZ S M Zx Zy θ₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans hle⟩

theorem IsAperiodicLAZ.mono_zone {S : Finset (Fin N → ℂ)} {M Zx₁ Zx₂ Zy₁ Zy₂ : ℕ} {θ : ℝ}
    (h : IsAperiodicLAZ S M Zx₂ Zy₂ θ) (hx0 : 0 < Zx₁) (hx : Zx₁ ≤ Zx₂) (hy0 : 0 < Zy₁)
    (hy : Zy₁ ≤ Zy₂) : IsAperiodicLAZ S M Zx₁ Zy₁ θ :=
  ⟨h.1, h.2.1, hx0, hx.trans h.2.2.2.1, hy0, hy.trans h.2.2.2.2.2.1,
    (aperiodicMaxAF_mono_zone hx hy).trans h.2.2.2.2.2.2⟩

theorem IsAperiodicLAZ.theta_nonneg {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ}
    (h : IsAperiodicLAZ S M Zx Zy θ) : 0 ≤ θ :=
  (aperiodicMaxAF_nonneg S Zx Zy).trans h.2.2.2.2.2.2

theorem IsAperiodicLAZ.norm_aperiodicAF_self_le {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ}
    (h : IsAperiodicLAZ S M Zx Zy θ) {a : Fin N → ℂ} (ha : a ∈ S) {p : ℤ × ℤ}
    (hp : p ∈ lazRegion Zx Zy) (hp0 : p ≠ (0, 0)) : ‖aperiodicAF a a p.1 p.2‖ ≤ θ :=
  (aperiodicMaxAF_le_iff.mp h.2.2.2.2.2.2).2.1 a ha p hp hp0

theorem IsAperiodicLAZ.norm_aperiodicAF_le {S : Finset (Fin N → ℂ)} {M Zx Zy : ℕ} {θ : ℝ}
    (h : IsAperiodicLAZ S M Zx Zy θ) {a b : Fin N → ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {p : ℤ × ℤ} (hp : p ∈ lazRegion Zx Zy) : ‖aperiodicAF a b p.1 p.2‖ ≤ θ :=
  (aperiodicMaxAF_le_iff.mp h.2.2.2.2.2.2).2.2 a ha b hb hab p hp

theorem isAperiodicLAZ_iff_of_mem {M Zx Zy : ℕ} {θ : ℝ} {S : Finset (Fin N → ℂ)}
    {s : Fin M → Fin N → ℂ} (hs : Function.Injective s) (hS : ∀ a, a ∈ S ↔ ∃ i, s i = a) :
    IsAperiodicLAZ S M Zx Zy θ ↔ (∀ i, IsUnimodularSeq (s i)) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧
      Zy ≤ N ∧ 0 ≤ θ ∧
      (∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖aperiodicAF (s i) (s i) p.1 p.2‖ ≤ θ) ∧
      (∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖aperiodicAF (s i) (s j) p.1 p.2‖ ≤ θ) :=
  isLAZ_iff_of_mem aperiodicAF aperiodicMaxAF hs hS (fun {_} ↦ aperiodicMaxAF_le_iff)

theorem isAperiodicLAZ_map_iff {M Zx Zy : ℕ} {θ : ℝ} {s : Fin M → Fin N → ℂ}
    (hs : Function.Injective s) : IsAperiodicLAZ (Finset.univ.map ⟨s, hs⟩) M Zx Zy θ ↔
      (∀ i, IsUnimodularSeq (s i)) ∧ 0 < Zx ∧ Zx ≤ N ∧ 0 < Zy ∧ Zy ≤ N ∧ 0 ≤ θ ∧
        (∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖aperiodicAF (s i) (s i) p.1 p.2‖ ≤ θ) ∧
        (∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖aperiodicAF (s i) (s j) p.1 p.2‖ ≤ θ) :=
  isAperiodicLAZ_iff_of_mem hs (fun a ↦ by simp)

theorem isAperiodicLAZ_of_injective {M Zx Zy : ℕ} {θ : ℝ} {s : Fin M → Fin N → ℂ}
    (hs : Function.Injective s) (hunim : ∀ i, IsUnimodularSeq (s i)) (hx0 : 0 < Zx) (hxN : Zx ≤ N)
    (hy0 : 0 < Zy) (hyN : Zy ≤ N) (hθ : 0 ≤ θ)
    (hauto : ∀ i, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖aperiodicAF (s i) (s i) p.1 p.2‖ ≤ θ)
    (hcross : ∀ i j, i ≠ j → ∀ p ∈ lazRegion Zx Zy, ‖aperiodicAF (s i) (s j) p.1 p.2‖ ≤ θ) :
    IsAperiodicLAZ (Finset.univ.map ⟨s, hs⟩) M Zx Zy θ :=
  (isAperiodicLAZ_map_iff hs).mpr ⟨hunim, hx0, hxN, hy0, hyN, hθ, hauto, hcross⟩
end MaxAFAndLAZ

/-! ### Ye–Zhou–Liu–Fan–Lei–Tang Bounds and Optimality Factors -/

section YeBounds

/-- The periodic Ye--Zhou--Liu--Fan--Lei--Tang lower bound on `θ_max`. -/
noncomputable def periodicYeBound (M N Zx Zy : ℕ) : ℝ :=
  (N : ℝ) / Real.sqrt Zy * Real.sqrt (((M : ℝ) * Zx * Zy / N - 1) / ((M : ℝ) * Zx - 1))

theorem periodicYeBound_def (M N Zx Zy : ℕ) : periodicYeBound M N Zx Zy =
    (N : ℝ) / Real.sqrt Zy * Real.sqrt (((M : ℝ) * Zx * Zy / N - 1) / ((M : ℝ) * Zx - 1)) := by rfl

/-- The periodic Ye--Zhou--Liu--Fan--Lei--Tang lower bound is always nonnegative. -/
theorem periodicYeBound_nonneg (M N Zx Zy : ℕ) : 0 ≤ periodicYeBound M N Zx Zy := by
  rw [periodicYeBound_def]; positivity

/-- Sharp positivity of `periodicYeBound M N Zx Zy`. -/
theorem periodicYeBound_pos {M N Zx Zy : ℕ} (hN : 0 < N) (hMZ : 1 < M * Zx)
    (hgt : N < M * Zx * Zy) : 0 < periodicYeBound M N Zx Zy := by
  have hZy : 0 < Zy := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgt; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnum : (0 : ℝ) < (M : ℝ) * Zx * Zy / N - 1 := by
    rw [sub_pos, one_lt_div hN_pos]; exact_mod_cast hgt
  have hden : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hMZ
  rw [periodicYeBound_def]
  exact mul_pos (div_pos hN_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hZy)))
    (Real.sqrt_pos.mpr (div_pos hnum hden))

/-- The aperiodic Ye--Zhou--Liu--Fan--Lei--Tang lower bound on `θ̂_max`. -/
noncomputable def aperiodicYeBound (M N Zx Zy : ℕ) : ℝ := (N : ℝ) / Real.sqrt Zy *
  Real.sqrt (((M : ℝ) * Zx * Zy - N - Zx + 1) / (((N : ℝ) + Zx - 1) * ((M : ℝ) * Zx - 1)))

theorem aperiodicYeBound_def (M N Zx Zy : ℕ) : aperiodicYeBound M N Zx Zy = (N : ℝ) / Real.sqrt Zy *
    Real.sqrt (((M : ℝ) * Zx * Zy - N - Zx + 1) / (((N : ℝ) + Zx - 1) * ((M : ℝ) * Zx - 1))) :=
  by rfl

/-- The aperiodic Ye--Zhou--Liu--Fan--Lei--Tang lower bound is always nonnegative. -/
theorem aperiodicYeBound_nonneg (M N Zx Zy : ℕ) : 0 ≤ aperiodicYeBound M N Zx Zy := by
  rw [aperiodicYeBound_def]; positivity

/-- Sharp positivity of `aperiodicYeBound M N Zx Zy`. -/
theorem aperiodicYeBound_pos {M N Zx Zy : ℕ} (hN : 0 < N) (hZx : 0 < Zx) (hMZ : 1 < M * Zx)
    (hgt : N + Zx - 1 < M * Zx * Zy) : 0 < aperiodicYeBound M N Zx Zy := by
  have hZy : 0 < Zy := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgt; omega
  have hNZx_pos : (0 : ℝ) < (N : ℝ) + Zx - 1 := by
    have h1 : (1 : ℝ) ≤ (N + Zx - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + Zx - 1)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1; linarith
  have hnum : (0 : ℝ) < (M : ℝ) * Zx * Zy - N - Zx + 1 := by
    have hgt' : ((N + Zx - 1 : ℕ) : ℝ) < (M : ℝ) * Zx * Zy := by exact_mod_cast hgt
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hgt'; linarith
  have hden : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hMZ
  rw [aperiodicYeBound_def]
  exact mul_pos (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hZy)))
    (Real.sqrt_pos.mpr (div_pos hnum (mul_pos hNZx_pos hden)))

/-- The aperiodic Ye bound is bounded above by the periodic Ye bound whenever `0 < N` and
`0 < Zx`. -/
theorem aperiodicYeBound_le_periodicYeBound {M N Zx Zy : ℕ} (hN : 0 < N) (hZx : 0 < Zx) :
    aperiodicYeBound M N Zx Zy ≤ periodicYeBound M N Zx Zy := by
  rw [aperiodicYeBound_def, periodicYeBound_def]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hZx1 : (1 : ℝ) ≤ Zx := by exact_mod_cast hZx
  have hNZx_pos : (0 : ℝ) < (N : ℝ) + Zx - 1 := by linarith
  have hN_le : (N : ℝ) ≤ (N : ℝ) + Zx - 1 := by linarith
  rcases Nat.lt_trichotomy (M * Zx) 1 with hlt | heq | hgt
  · have hM0 : M = 0 := by nlinarith
    have h1 : ((M : ℝ) * Zx * Zy - N - Zx + 1) / (((N : ℝ) + Zx - 1) * ((M : ℝ) * Zx - 1)) =
        1 := by simp only [hM0, Nat.cast_zero, zero_mul, zero_sub]; field_simp [hNZx_pos.ne']; ring
    rw [h1, show ((M : ℝ) * Zx * Zy / N - 1) / ((M : ℝ) * Zx - 1) = 1 by simp [hM0]]
  · have hMZ1 : (M : ℝ) * Zx - 1 = 0 := by
      have : ((M * Zx : ℕ) : ℝ) = 1 := by exact_mod_cast heq
      push_cast at this; linarith
    simp [hMZ1]
  · have hMZ_pos : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hgt
    have hnum_le : ((M : ℝ) * Zx * Zy - N - Zx + 1) / ((N : ℝ) + Zx - 1) ≤
        (M : ℝ) * Zx * Zy / N - 1 := by
      have hrw : ((M : ℝ) * Zx * Zy - N - Zx + 1) / ((N : ℝ) + Zx - 1) =
          (M : ℝ) * Zx * Zy / ((N : ℝ) + Zx - 1) - 1 := by field_simp [hNZx_pos.ne']; ring
      rw [hrw]; gcongr
    rw [← div_div]; exact div_le_div_of_nonneg_right hnum_le hMZ_pos.le

/-- The periodic LAZ optimality factor `θ / periodicYeBound M N Zx Zy`. -/
noncomputable def periodicOptimalityFactor (M N Zx Zy : ℕ) (θ : ℝ) : ℝ :=
  θ / periodicYeBound M N Zx Zy

theorem periodicOptimalityFactor_def (M N Zx Zy : ℕ) (θ : ℝ) :
    periodicOptimalityFactor M N Zx Zy θ = θ / periodicYeBound M N Zx Zy := by rfl

theorem periodicOptimalityFactor_nonneg {M N Zx Zy : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ periodicOptimalityFactor M N Zx Zy θ := div_nonneg hθ (periodicYeBound_nonneg M N Zx Zy)

theorem one_le_periodicOptimalityFactor_iff {M N Zx Zy : ℕ} {θ : ℝ}
    (hb : 0 < periodicYeBound M N Zx Zy) :
    1 ≤ periodicOptimalityFactor M N Zx Zy θ ↔ periodicYeBound M N Zx Zy ≤ θ := one_le_div hb

/-- The aperiodic LAZ optimality factor `θ / aperiodicYeBound M N Zx Zy`. -/
noncomputable def aperiodicOptimalityFactor (M N Zx Zy : ℕ) (θ : ℝ) : ℝ :=
  θ / aperiodicYeBound M N Zx Zy

theorem aperiodicOptimalityFactor_def (M N Zx Zy : ℕ) (θ : ℝ) :
    aperiodicOptimalityFactor M N Zx Zy θ = θ / aperiodicYeBound M N Zx Zy := by rfl

theorem aperiodicOptimalityFactor_nonneg {M N Zx Zy : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ aperiodicOptimalityFactor M N Zx Zy θ := div_nonneg hθ (aperiodicYeBound_nonneg M N Zx Zy)

theorem one_le_aperiodicOptimalityFactor_iff {M N Zx Zy : ℕ} {θ : ℝ}
    (hb : 0 < aperiodicYeBound M N Zx Zy) :
    1 ≤ aperiodicOptimalityFactor M N Zx Zy θ ↔ aperiodicYeBound M N Zx Zy ≤ θ := one_le_div hb
end YeBounds

/-! ### Benchmark Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The all-ones constant sequence of length `N`. -/
@[expose] def constOneSeq (N : ℕ) : Fin N → ℂ := fun _ ↦ 1

theorem constOneSeq_def (N : ℕ) : constOneSeq N = fun _ ↦ 1 := rfl

/-- The alternating sequence `(1, -1)` of length `2`. -/
@[expose] def altTwoSeq : Fin 2 → ℂ := fun t ↦ if t.1 = 0 then 1 else -1

theorem altTwoSeq_def : altTwoSeq = fun t : Fin 2 ↦ if t.1 = 0 then 1 else -1 := rfl

theorem isUnimodularSeq_constOneSeq (N : ℕ) : IsUnimodularSeq (constOneSeq N) :=
  isUnimodularSeq_const_one

theorem isUnimodularSeq_altTwoSeq : IsUnimodularSeq altTwoSeq := fun t ↦ by
  fin_cases t <;> simp [altTwoSeq]

theorem not_isUnimodularSeq_zero_fin_two : ¬ IsUnimodularSeq (0 : Fin 2 → ℂ) := fun h ↦ by
  have h0 := h 0; simp at h0

/-- Indexed pair `(constOneSeq 2, altTwoSeq)` of orthogonal length-`2` sequences. -/
@[expose] def twoSeqPair : Fin 2 → Fin 2 → ℂ := fun i ↦ if i = 0 then constOneSeq 2 else altTwoSeq

theorem twoSeqPair_injective : Function.Injective twoSeqPair := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> try rfl
  · have h1 := congrFun hij 1; simp [twoSeqPair, constOneSeq, altTwoSeq] at h1; norm_num at h1
  · have h1 := congrFun hij 1; simp [twoSeqPair, constOneSeq, altTwoSeq] at h1; norm_num at h1

/-- The `Finset` `{constOneSeq 2, altTwoSeq}` of two orthogonal length-`2` sequences. -/
@[expose] def twoSeqPairFinset : Finset (Fin 2 → ℂ) :=
  Finset.univ.map ⟨twoSeqPair, twoSeqPair_injective⟩

private lemma stdAddChar_zmod_two_one : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
  have h1 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := rfl
  rw [h1, ZMod.stdAddChar_coe, show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
    ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma stdAddChar_zmod_four_one : (ZMod.stdAddChar (1 : ZMod 4) : ℂ) = Complex.I := by
  have h1 : (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) := rfl
  rw [h1, ZMod.stdAddChar_coe, show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
    ↑(Real.pi / 2) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private lemma stdAddChar_zmod_four_two : (ZMod.stdAddChar (2 : ZMod 4) : ℂ) = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 by norm_num, AddChar.map_add_eq_mul, stdAddChar_zmod_four_one,
    Complex.I_mul_I]

private lemma stdAddChar_zmod_four_three : (ZMod.stdAddChar (3 : ZMod 4) : ℂ) = -Complex.I := by
  rw [show (3 : ZMod 4) = 2 + 1 by norm_num, AddChar.map_add_eq_mul, stdAddChar_zmod_four_two,
    stdAddChar_zmod_four_one, neg_one_mul]

private def witnessFourSeqB : Fin 4 → ℂ :=
  fun t ↦ if t.1 = 0 then 1 else if t.1 = 1 then Complex.I else if t.1 = 2 then -1 else 1

private lemma isUnimodularSeq_witnessFourSeqB : IsUnimodularSeq witnessFourSeqB := fun t ↦ by
  fin_cases t <;> simp [witnessFourSeqB]

theorem periodicAF_constOneSeq_two_one_zero :
    periodicAF (constOneSeq 2) (constOneSeq 2) 1 0 = 2 := by simp [periodicAF_def, constOneSeq]

theorem aperiodicAF_constOneSeq_two_one_zero :
    aperiodicAF (constOneSeq 2) (constOneSeq 2) 1 0 = 1 := by
  rw [aperiodicAF_eq_sum_range _ _ (by norm_num) (by norm_num)]; simp [constOneSeq]

theorem periodicAF_constOneSeq_altTwoSeq_zero :
    periodicAF (constOneSeq 2) altTwoSeq 0 0 = 0 := by
  simp [periodicAF_def, constOneSeq, altTwoSeq, Fin.sum_univ_two]

theorem periodicAF_constOneSeq_altTwoSeq_zero_one :
    periodicAF (constOneSeq 2) altTwoSeq 0 1 = 2 := by
  rw [periodicAF_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, cyclicShiftFin_zero, constOneSeq, altTwoSeq, Nat.cast_zero,
    mul_zero, Int.cast_zero, AddChar.map_zero_eq_one, ↓reduceIte, star_one, one_mul, mul_one,
    Nat.cast_one, Int.cast_one]
  rw [show (if (1 : ℕ) = 0 then (1 : ℂ) else -1) = -1 by simp]
  simpa [stdAddChar_zmod_two_one] using (by norm_num : (1 : ℂ) + star (-1 : ℂ) * (-1) = 2)

private lemma twoSeqPair_unimodular (i : Fin 2) : IsUnimodularSeq (twoSeqPair i) := by
  fin_cases i <;> [exact isUnimodularSeq_constOneSeq 2; exact isUnimodularSeq_altTwoSeq]

private lemma norm_periodicAF_twoSeqPair_zero {i j : Fin 2} (hij : i ≠ j) :
    ‖periodicAF (twoSeqPair i) (twoSeqPair j) 0 0‖ ≤ 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [twoSeqPair, periodicAF_constOneSeq_altTwoSeq_zero]
  · simp [twoSeqPair, (norm_periodicAF_neg (constOneSeq 2) altTwoSeq 0 0).symm,
      periodicAF_constOneSeq_altTwoSeq_zero]
  · exact absurd rfl hij

/-- `twoSeqPairFinset` is a periodic `(2, 2, (-1, 1) × (-1, 1), 0)`-LAZ sequence set. -/
theorem isPeriodicLAZ_twoSeqPairFinset : IsPeriodicLAZ twoSeqPairFinset 2 1 1 0 := by
  rw [twoSeqPairFinset]
  refine isPeriodicLAZ_of_injective twoSeqPair_injective twoSeqPair_unimodular
    (by decide) (by decide) (by decide) (by decide) le_rfl ?_ ?_
  · intro i p hp hp0
    rw [mem_lazRegion_iff] at hp; exact absurd (Prod.ext (by omega) (by omega)) hp0
  · intro i j hij p hp; rw [mem_lazRegion_iff] at hp
    rw [show p = (0, 0) from Prod.ext (by omega) (by omega)]
    exact norm_periodicAF_twoSeqPair_zero hij

/-- `twoSeqPairFinset` is an aperiodic `(2, 2, (-1, 1) × (-1, 1), 0)`-LAZ sequence set. -/
theorem isAperiodicLAZ_twoSeqPairFinset_one : IsAperiodicLAZ twoSeqPairFinset 2 1 1 0 := by
  rw [twoSeqPairFinset]
  refine isAperiodicLAZ_of_injective twoSeqPair_injective twoSeqPair_unimodular
    (by decide) (by decide) (by decide) (by decide) le_rfl ?_ ?_
  · intro i p hp hp0
    rw [mem_lazRegion_iff] at hp; exact absurd (Prod.ext (by omega) (by omega)) hp0
  · intro i j hij p hp; rw [mem_lazRegion_iff] at hp
    rw [show p = (0, 0) from Prod.ext (by omega) (by omega), aperiodicAF_zero_fst_eq_periodicAF]
    exact norm_periodicAF_twoSeqPair_zero hij

/-- `twoSeqPairFinset` is an aperiodic `(2, 2, (-2, 2) × (-1, 1), 1)`-LAZ sequence set. -/
theorem isAperiodicLAZ_twoSeqPairFinset_two : IsAperiodicLAZ twoSeqPairFinset 2 2 1 1 := by
  rw [twoSeqPairFinset]
  refine isAperiodicLAZ_of_injective twoSeqPair_injective twoSeqPair_unimodular
    (by decide) (by decide) (by decide) (by decide) zero_le_one ?_ ?_
  · intro i p hp hp0; rw [mem_lazRegion_iff] at hp
    have habs : 1 ≤ Int.natAbs p.1 := Int.natAbs_pos.mpr fun h0 ↦ hp0 (Prod.ext h0 (by omega))
    exact (norm_aperiodicAF_le_sub (twoSeqPair_unimodular i) (twoSeqPair_unimodular i)
      p.1 p.2).trans (by exact_mod_cast (by omega : 2 - Int.natAbs p.1 ≤ 1))
  · intro i j hij p hp; rw [mem_lazRegion_iff] at hp
    by_cases hp1 : p.1 = 0
    · rw [show p = (0, 0) from Prod.ext hp1 (by omega), aperiodicAF_zero_fst_eq_periodicAF]
      exact (norm_periodicAF_twoSeqPair_zero hij).trans zero_le_one
    · have habs : 1 ≤ Int.natAbs p.1 := Int.natAbs_pos.mpr hp1
      exact (norm_aperiodicAF_le_sub (twoSeqPair_unimodular i) (twoSeqPair_unimodular j)
        p.1 p.2).trans (by exact_mod_cast (by omega : 2 - Int.natAbs p.1 ≤ 1))

/-- `twoSeqPairFinset` fails to be a periodic `(2, 2, (-2, 2) × (-2, 2), 1)`-LAZ sequence set. -/
theorem not_isPeriodicLAZ_twoSeqPairFinset_two : ¬ IsPeriodicLAZ twoSeqPairFinset 2 2 2 1 := by
  intro h
  have hmem : constOneSeq 2 ∈ twoSeqPairFinset := by
    rw [twoSeqPairFinset, Finset.mem_map]; exact ⟨0, Finset.mem_univ _, rfl⟩
  have hle := h.norm_periodicAF_self_le hmem (mem_lazRegion_iff (p := (1, 0)).mpr (by omega))
    (by decide)
  rw [periodicAF_constOneSeq_two_one_zero] at hle; norm_num at hle

/-- Exact value `aperiodicYeBound 2 2 2 1 = 2 / 3`. -/
theorem aperiodicYeBound_two_two_two_one : aperiodicYeBound 2 2 2 1 = 2 / 3 := by
  rw [aperiodicYeBound_def]; norm_num
  rw [show Real.sqrt 9 = 3 from by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- Strict separation witness showing `1 < periodicYeBound 2 2 2 1`. -/
theorem one_lt_periodicYeBound_two_two_two_one : 1 < periodicYeBound 2 2 2 1 := by
  rw [periodicYeBound_def]; norm_num
  have hlt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_mul_inv_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith

private lemma witnessFour_norm_sq_ne : ‖(1 : ℂ) + 3 * Complex.I‖ ≠ ‖(1 : ℂ) - Complex.I‖ := by
  intro hnorm
  have hsq : ‖(1 : ℂ) + 3 * Complex.I‖ ^ 2 = ‖(1 : ℂ) - Complex.I‖ ^ 2 := by rw [hnorm]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at hsq
  norm_num at hsq

/-- Length-`4` counterexample proving `‖periodicAF a b (-τ) v‖ ≠ ‖periodicAF b a τ v‖` in
general. -/
private theorem norm_periodicAF_neg_fst_ne_witness :
    ∃ (a b : Fin 4 → ℂ), IsUnimodularSeq a ∧ IsUnimodularSeq b ∧
      ‖periodicAF a b (-1) 1‖ ≠ ‖periodicAF b a 1 1‖ := by
  refine ⟨constOneSeq 4, witnessFourSeqB, isUnimodularSeq_constOneSeq 4,
    isUnimodularSeq_witnessFourSeqB, ?_⟩
  have hc : (((2 : Fin 4).1 : ℤ) : ZMod 4) = 2 ∧ (((3 : Fin 4).1 : ℤ) : ZMod 4) = 3 := ⟨rfl, rfl⟩
  have hleft : periodicAF (constOneSeq 4) witnessFourSeqB (-1) 1 = 1 + 3 * Complex.I := by
    rw [periodicAF_def, Fin.sum_univ_four]
    have hs : cyclicShiftFin (0 : Fin 4) (-1) = 3 ∧ cyclicShiftFin (1 : Fin 4) (-1) = 0 ∧
        cyclicShiftFin (2 : Fin 4) (-1) = 1 ∧ cyclicShiftFin (3 : Fin 4) (-1) = 2 := by decide
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, hs.1, hs.2.1, hs.2.2.1,
      hs.2.2.2]
    norm_num [constOneSeq, witnessFourSeqB, hc.1, hc.2, stdAddChar_zmod_four_one,
      stdAddChar_zmod_four_two, stdAddChar_zmod_four_three]; ring
  have hright : periodicAF witnessFourSeqB (constOneSeq 4) 1 1 = 1 - Complex.I := by
    rw [periodicAF_def, Fin.sum_univ_four]
    have hs : cyclicShiftFin (0 : Fin 4) 1 = 1 ∧ cyclicShiftFin (1 : Fin 4) 1 = 2 ∧
        cyclicShiftFin (2 : Fin 4) 1 = 3 ∧ cyclicShiftFin (3 : Fin 4) 1 = 0 := by decide
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, hs.1, hs.2.1, hs.2.2.1,
      hs.2.2.2]
    norm_num [constOneSeq, witnessFourSeqB, hc.1, hc.2, stdAddChar_zmod_four_one,
      stdAddChar_zmod_four_two, stdAddChar_zmod_four_three]; ring
  rw [hleft, hright]; exact witnessFour_norm_sq_ne

/-- Length-`4` counterexample proving `‖aperiodicAF a b (-τ) v‖ ≠ ‖aperiodicAF b a τ v‖` in
general. -/
private theorem norm_aperiodicAF_neg_fst_ne_witness :
    ∃ (a b : Fin 4 → ℂ), IsUnimodularSeq a ∧ IsUnimodularSeq b ∧
      ‖aperiodicAF a b (-1) 1‖ ≠ ‖aperiodicAF b a 1 1‖ := by
  refine ⟨constOneSeq 4, witnessFourSeqB, isUnimodularSeq_constOneSeq 4,
    isUnimodularSeq_witnessFourSeqB, ?_⟩
  have hf : Fin.ofNat 4 0 = 0 ∧ Fin.ofNat 4 1 = 1 ∧ Fin.ofNat 4 2 = 2 ∧
      Fin.ofNat 4 3 = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hz : (((0 : ℕ) : ℤ) : ZMod 4) = 0 ∧ (((1 : ℕ) : ℤ) : ZMod 4) = 1 ∧
      (((2 : ℕ) : ℤ) : ZMod 4) = 2 ∧ (((3 : ℕ) : ℤ) : ZMod 4) = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hleft : aperiodicAF (constOneSeq 4) witnessFourSeqB (-1) 1 = 3 * Complex.I := by
    rw [aperiodicAF_eq_sum_Ico _ _ (by norm_num),
      show Finset.Ico (Int.natAbs (-1 : ℤ)) 4 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [constOneSeq, witnessFourSeqB, hf.2.1, hf.2.2.1, hf.2.2.2, hz.2.1, hz.2.2.1,
      hz.2.2.2, stdAddChar_zmod_four_one, stdAddChar_zmod_four_two, stdAddChar_zmod_four_three]
    ring
  have hright : aperiodicAF witnessFourSeqB (constOneSeq 4) 1 1 = 1 := by
    rw [aperiodicAF_eq_sum_range _ _ (by norm_num) (by norm_num),
      show Finset.range (4 - Int.natAbs (1 : ℤ)) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true, OfNat.one_ne_ofNat, Finset.sum_singleton]
    norm_num [constOneSeq, witnessFourSeqB, hf.1, hf.2.1, hf.2.2.1, hz.1, hz.2.1, hz.2.2.1,
      stdAddChar_zmod_four_one, stdAddChar_zmod_four_two]
  rw [hleft, hright]; norm_num
end Witnesses

end PaperLib.InformationTheory
