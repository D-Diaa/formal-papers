module

public import PaperLib.InformationTheory.Coding.AmbiguitySequence.Basic

/-!
# Interleaved Sequences, DFT Submatrix Separation, and Cyclic Distinctness

Gong's row-major interleaving operator, periodic and aperiodic interleaved cross-ambiguity
identities, discrete Fourier transform (DFT) submatrix separation bounds, and the general notion of
cyclic distinctness for unimodular sequence pairs.

## Main definitions

* `PaperLib.InformationTheory.interleaveSeq`: row-major interleaving operator.
* `PaperLib.InformationTheory.dftSubmatrix`, `PaperLib.InformationTheory.stdDftSubmatrix`:
  square submatrices of the `(N + 1) × (N + 1)` DFT matrix.
* `PaperLib.InformationTheory.IsCyclicallyDistinct`: delay-Doppler distinctness predicate for
  sequences (strict periodic cross-ambiguity bound over all `(τ, v)`).

## Main results

* `PaperLib.InformationTheory.interleaveSeq_apply`,
  `PaperLib.InformationTheory.interleaveSeq_finProdFinEquiv`,
  `PaperLib.InformationTheory.interleaveSeq_apply_mul_add`,
  `PaperLib.InformationTheory.isUnimodularSeq_interleaveSeq`,
  `PaperLib.InformationTheory.interleaveSeq_injective_of_ne_zero`,
  `PaperLib.InformationTheory.interleaveSeq_injective_of_isUnimodularSeq`:
  evaluation, unimodularity, and injectivity of `interleaveSeq`.
* `PaperLib.InformationTheory.periodicAF_interleaveSeq_cross`,
  `PaperLib.InformationTheory.aperiodicAF_interleaveSeq_cross`,
  `PaperLib.InformationTheory.periodicAF_interleaveSeq_cross_zero`,
  `PaperLib.InformationTheory.aperiodicAF_interleaveSeq_cross_zero`,
  `PaperLib.InformationTheory.periodicAF_interleaveSeq_cross_mul`,
  `PaperLib.InformationTheory.aperiodicAF_interleaveSeq_cross_mul`,
  `PaperLib.InformationTheory.periodicAF_interleaveSeq`,
  `PaperLib.InformationTheory.aperiodicAF_interleaveSeq`,
  `PaperLib.InformationTheory.periodicAF_interleaveSeq_zero`,
  `PaperLib.InformationTheory.aperiodicAF_interleaveSeq_zero`,
  `PaperLib.InformationTheory.periodicAF_interleaveSeq_mul`,
  `PaperLib.InformationTheory.aperiodicAF_interleaveSeq_mul`:
  periodic and aperiodic interleaved cross-ambiguity identities.
* `PaperLib.InformationTheory.isUnimodularSeq_dftSubmatrix`,
  `PaperLib.InformationTheory.isUnimodularSeq_stdDftSubmatrix`,
  `PaperLib.InformationTheory.norm_sum_dftSubmatrix_mul_star_eq_one`,
  `PaperLib.InformationTheory.norm_sum_dftSubmatrix_mul_star_stdAddChar_lt`:
  unimodularity and DFT submatrix separation bounds.
* `PaperLib.InformationTheory.IsCyclicallyDistinct.symm`,
  `PaperLib.InformationTheory.IsCyclicallyDistinct.ne_of_isUnimodularSeq`,
  `PaperLib.InformationTheory.isCyclicallyDistinct_iff_not_exists_shift`:
  symmetry and shift characterization of delay-Doppler distinctness.

## References

* S. Jiang, Z. Dai, and G. Gong, *On interleaved sequences over finite fields*,
  Discrete Mathematics, 2002, doi:10.1016/s0012-365x(01)00292-8.
* X. Tang and W. H. Mow, *A New Systematic Construction of Zero Correlation Zone Sequences Based on
  Interleaved Perfect Sequences*, IEEE Transactions on Information Theory, 2008,
  doi:10.1109/tit.2008.2006574.
* Z. Ye, Z. Zhou, P. Fan, Z. Liu, X. Lei, and X. Tang, *Low Ambiguity Zone: Theoretical Bounds and
  Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems*, IEEE Journal
  on Selected Areas in Communications, 2022, doi:10.1109/jsac.2022.3155510.
-/

public section

namespace PaperLib.InformationTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma stdAddChar_norm (K : ℕ) [NeZero K] (x : ZMod K) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma star_stdAddChar (K : ℕ) [NeZero K] (x : ZMod K) :
    star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  rw [Complex.star_def, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

private lemma sum_stdAddChar_mul_eq_zero {K : ℕ} [NeZero K] {d : ZMod K} (hd : d ≠ 0) :
    ∑ t : Fin K, (ZMod.stdAddChar (d * (t.1 : ZMod K)) : ℂ) = 0 := by
  let e : Fin K ≃ ZMod K :=
    { toFun t := (t.1 : ZMod K)
      invFun x := ⟨x.val, ZMod.val_lt x⟩
      left_inv t := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt])
      right_inv x := ZMod.natCast_zmod_val x }
  have hsum : ∑ t : Fin K, (ZMod.stdAddChar (d * (t.1 : ZMod K)) : ℂ) =
      ∑ x : ZMod K, (ZMod.stdAddChar.mulShift d) x :=
    Fintype.sum_equiv e _ _ fun t ↦ by simp [e, AddChar.mulShift_apply]
  rw [hsum]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar K hd)

private lemma stdAddChar_mul_zmod_mul (M N : ℕ) [NeZero M] [NeZero N] (k : ℤ) :
    (ZMod.stdAddChar (((M : ℤ) * k : ℤ) : ZMod (N * M)) : ℂ) =
      (ZMod.stdAddChar (k : ZMod N) : ℂ) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  congr 1; push_cast; field_simp [hM]

private lemma norm_one_add_lt_two_of_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖1 + z‖ < 2 := by
  have hle : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
      _ = 2 := by rw [norm_one, hz]; norm_num
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsq1 : ‖1 + z‖ ^ 2 = 4 := by rw [heq]; norm_num
  have hsqz : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq1 hsqz
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at hsq1
  have hre : z.re = 1 := by linarith
  have him : z.im = 0 := mul_self_eq_zero.mp (by nlinarith)
  exact Complex.ext hre him

private lemma norm_sum_eq_card_iff {α : Type*} [Fintype α] [Nonempty α] (u : α → ℂ)
    (hu : ∀ x, ‖u x‖ = 1) :
    ‖∑ x : α, u x‖ = Fintype.card α ↔ ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ x, u x = d := by
  constructor
  · intro hnorm
    let S : ℂ := ∑ x : α, u x
    have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    let d : ℂ := S / (Fintype.card α : ℂ)
    have hd_norm : ‖d‖ = 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_eq_one_iff_eq hpos.ne').mpr hnorm
    have hre_le : ∀ x : α, (u x * star d).re ≤ 1 := fun x ↦
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hu x, hd_norm, mul_one])
    have hS_star : S * star d = (Fintype.card α : ℂ) := by
      rw [show d = S / (Fintype.card α : ℂ) from rfl, star_div₀, star_natCast,
        mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      have hne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      push_cast; field_simp [hne]
    have hsum_re : ∑ x : α, (u x * star d).re = ∑ _x : α, (1 : ℝ) := by
      have h1 : (∑ x : α, (u x * star d).re) = (S * star d).re := by
        rw [Finset.sum_mul]
        exact (map_sum Complex.reAddGroupHom (fun x ↦ u x * star d) Finset.univ).symm
      rw [h1, hS_star, Complex.natCast_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    have hre_eq : ∀ x ∈ (Finset.univ : Finset α), (u x * star d).re = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hre_le x).mp hsum_re
    refine ⟨d, hd_norm, fun x ↦ ?_⟩
    have hre1 : (u x * star d).re = 1 := hre_eq x (Finset.mem_univ x)
    have hnorm1 : ‖u x * star d‖ = 1 := by rw [norm_mul, norm_star, hu x, hd_norm, mul_one]
    have hsq : ‖u x * star d‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre1] at hsq
    have hmul1 : u x * star d = 1 := Complex.ext hre1 (mul_self_eq_zero.mp (by linarith))
    have hstar_mul : star d * d = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd_norm,
        one_pow, Complex.ofReal_one]
    calc u x = u x * (star d * d) := by rw [hstar_mul, mul_one]
      _ = (u x * star d) * d := by rw [mul_assoc]
      _ = d := by rw [hmul1, one_mul]
  · rintro ⟨d, hd, hconst⟩
    calc ‖∑ x : α, u x‖ = ‖∑ _x : α, d‖ := by congr 1; exact Finset.sum_congr rfl fun x _ ↦ hconst x
      _ = ‖(Fintype.card α : ℂ) * d‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Fintype.card α := by rw [norm_mul, Complex.norm_natCast, hd, mul_one]

end PrivateHelpers

/-! ### Interleaving Operator -/

section Interleave

/-- Gong's interleaving operator: forms the `N × M` matrix whose `n`-th column is `b n • a n`
and reads it row by row into a length-`N * M` sequence satisfying
`interleaveSeq a b (r * M + n) = b n * a n r`. -/
@[expose] def interleaveSeq {M N : ℕ} (a : Fin M → Fin N → ℂ) (b : Fin M → ℂ) : Fin (N * M) → ℂ :=
  fun t ↦ b (finProdFinEquiv.symm t).2 * a (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1

/-- Definitional expansion of `PaperLib.InformationTheory.interleaveSeq`. -/
theorem interleaveSeq_def {M N : ℕ} (a : Fin M → Fin N → ℂ) (b : Fin M → ℂ) :
    interleaveSeq a b =
      fun t ↦ b (finProdFinEquiv.symm t).2 *
        a (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1 := rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.interleaveSeq`. -/
theorem interleaveSeq_apply {M N : ℕ} (a : Fin M → Fin N → ℂ) (b : Fin M → ℂ)
    (t : Fin (N * M)) :
    interleaveSeq a b t =
      b (finProdFinEquiv.symm t).2 * a (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1 := rfl

/-- Evaluation of `interleaveSeq` at `finProdFinEquiv (r, n)`. -/
@[simp, grind =]
theorem interleaveSeq_finProdFinEquiv {M N : ℕ} (a : Fin M → Fin N → ℂ) (b : Fin M → ℂ)
    (r : Fin N) (n : Fin M) :
    interleaveSeq a b (finProdFinEquiv (r, n)) = b n * a n r := by
  simp [interleaveSeq_apply]

/-- Evaluation of `interleaveSeq` at row-major index `r * M + n`. -/
theorem interleaveSeq_apply_mul_add {M N : ℕ} (a : Fin M → Fin N → ℂ) (b : Fin M → ℂ)
    (r : Fin N) (n : Fin M) (h : r.1 * M + n.1 < N * M) :
    interleaveSeq a b ⟨r.1 * M + n.1, h⟩ = b n * a n r := by
  have heq : (⟨r.1 * M + n.1, h⟩ : Fin (N * M)) = finProdFinEquiv (r, n) :=
    Fin.ext (by dsimp only; rw [finProdFinEquiv_apply_val]; ring)
  rw [heq, interleaveSeq_finProdFinEquiv]

/-- Interleaving unimodular base sequences `a n` with a unimodular outer sequence `b` yields a
unimodular sequence of length `N * M`. -/
theorem isUnimodularSeq_interleaveSeq {M N : ℕ} {a : Fin M → Fin N → ℂ} {b : Fin M → ℂ}
    (ha : ∀ n, IsUnimodularSeq (a n)) (hb : IsUnimodularSeq b) :
    IsUnimodularSeq (interleaveSeq a b) := by
  rw [isUnimodularSeq_iff]; intro t
  rw [interleaveSeq_apply, norm_mul, hb.norm_apply, (ha _).norm_apply, mul_one]

/-- If every column `a n` has at least one nonzero entry, then `interleaveSeq a` is injective on
the outer scaling sequence `b`. -/
theorem interleaveSeq_injective_of_ne_zero {M N : ℕ} (a : Fin M → Fin N → ℂ)
    (ha : ∀ n : Fin M, ∃ r : Fin N, a n r ≠ 0) :
    Function.Injective (interleaveSeq a) := by
  intro b c hbc; ext n; obtain ⟨r, hr⟩ := ha n
  have hval := congrFun hbc (finProdFinEquiv (r, n))
  simp only [interleaveSeq_finProdFinEquiv] at hval
  exact mul_right_cancel₀ hr hval

/-- If every column `a n` is unimodular and `N ≠ 0`, then `interleaveSeq a` is injective on `b`. -/
theorem interleaveSeq_injective_of_isUnimodularSeq {M N : ℕ} [NeZero N] (a : Fin M → Fin N → ℂ)
    (ha : ∀ n : Fin M, IsUnimodularSeq (a n)) :
    Function.Injective (interleaveSeq a) :=
  interleaveSeq_injective_of_ne_zero a fun n ↦ ⟨0, (ha n).ne_zero 0⟩

end Interleave

/-! ### Interleaved Periodic and Aperiodic Ambiguity Identities -/

section InterleaveAF

private lemma mul_cyclicShiftFin_cast_zmod {M N : ℕ} [NeZero N] (r : Fin N) (τ : ℤ) :
    (M : ZMod (N * M)) * ((cyclicShiftFin r τ).1 : ZMod (N * M)) =
      (M : ZMod (N * M)) * ((r.1 : ZMod (N * M)) + (τ : ZMod (N * M))) := by
  have hdvd : (N : ℤ) ∣ (((cyclicShiftFin r τ).1 : ℤ) - ((r.1 : ℤ) + τ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, intCast_cyclicShiftFin, Int.cast_add,
      Int.cast_natCast, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hdvdNM : ((N * M : ℕ) : ℤ) ∣
      ((M : ℤ) * ((cyclicShiftFin r τ).1 : ℤ) - (M : ℤ) * ((r.1 : ℤ) + τ)) :=
    ⟨q, by push_cast; linear_combination (M : ℤ) * hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvdNM
  push_cast at hdvdNM
  exact sub_eq_zero.mp hdvdNM

private lemma cyclicShiftFin_finProdFinEquiv_of_lt {M N : ℕ} [NeZero M] [NeZero N]
    (r : Fin N) (n : Fin M) (τ₁ : ℤ) {τ₂ : ℕ} (h : n.1 + τ₂ < M) :
    cyclicShiftFin (finProdFinEquiv (r, n)) ((M : ℤ) * τ₁ + τ₂) =
      finProdFinEquiv (cyclicShiftFin r τ₁, ⟨n.1 + τ₂, h⟩) := by
  apply Fin.ext
  rw [← ZMod.val_natCast_of_lt (cyclicShiftFin _ _).isLt,
    ← ZMod.val_natCast_of_lt (finProdFinEquiv _).isLt]
  congr 1
  rw [natCast_cyclicShiftFin, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  push_cast; rw [mul_cyclicShiftFin_cast_zmod]; ring

private lemma cyclicShiftFin_finProdFinEquiv_of_le {M N : ℕ} [NeZero M] [NeZero N]
    (r : Fin N) (n : Fin M) (τ₁ : ℤ) {τ₂ : ℕ} (hle : M ≤ n.1 + τ₂) (hlt : n.1 + τ₂ - M < M) :
    cyclicShiftFin (finProdFinEquiv (r, n)) ((M : ℤ) * τ₁ + τ₂) =
      finProdFinEquiv (cyclicShiftFin r (τ₁ + 1), ⟨n.1 + τ₂ - M, hlt⟩) := by
  apply Fin.ext
  rw [← ZMod.val_natCast_of_lt (cyclicShiftFin _ _).isLt,
    ← ZMod.val_natCast_of_lt (finProdFinEquiv _).isLt]
  congr 1
  rw [natCast_cyclicShiftFin, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  push_cast [Nat.cast_sub hle]; rw [mul_cyclicShiftFin_cast_zmod]; push_cast; ring

private lemma stdAddChar_finProdFinEquiv {M N : ℕ} [NeZero M] [NeZero N]
    (r : Fin N) (n : Fin M) (v : ℤ) :
    (ZMod.stdAddChar ((v * ((finProdFinEquiv (r, n)).1 : ℤ) : ℤ) : ZMod (N * M)) : ℂ) =
      (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod (N * M)) : ℂ) *
        (ZMod.stdAddChar ((v * (r.1 : ℤ) : ℤ) : ZMod N) : ℂ) := by
  rw [← stdAddChar_mul_zmod_mul M N (v * (r.1 : ℤ)), ← AddChar.map_add_eq_mul]
  congr 1; rw [finProdFinEquiv_apply_val]; push_cast; ring

private lemma aperiodic_bounds_mul_add {M N : ℕ} (r : Fin N) (k : ℤ) {d : ℕ}
    (hd : d < M) :
    (0 ≤ (d : ℤ) + (M : ℤ) * ((r.1 : ℤ) + k) ∧
      (d : ℤ) + (M : ℤ) * ((r.1 : ℤ) + k) < ((N * M : ℕ) : ℤ)) ↔
      (0 ≤ (r.1 : ℤ) + k ∧ (r.1 : ℤ) + k < N) := by
  push_cast
  constructor
  · rintro ⟨h0, hlt⟩; constructor <;> by_contra hneg <;> push Not at hneg <;> nlinarith
  · rintro ⟨h0, hlt⟩; constructor <;> nlinarith

private lemma aperiodic_idx_finProdFinEquiv_of_lt {M N : ℕ} (r : Fin N) (n : Fin M) (τ₁ : ℤ)
    {τ₂ : ℕ} (hlt_M : n.1 + τ₂ < M)
    (h1 : 0 ≤ ((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
      ((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ))
    (h2 : 0 ≤ (r.1 : ℤ) + τ₁ ∧ (r.1 : ℤ) + τ₁ < N) :
    (⟨Int.natAbs (((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)), by omega⟩ :
        Fin (N * M)) =
      finProdFinEquiv (⟨Int.natAbs ((r.1 : ℤ) + τ₁), by omega⟩, ⟨n.1 + τ₂, hlt_M⟩) := by
  apply Fin.ext
  have ha1 : (Int.natAbs (((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)) : ℤ) =
      ((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) := Int.natAbs_of_nonneg h1.1
  have ha2 : (Int.natAbs ((r.1 : ℤ) + τ₁) : ℤ) = (r.1 : ℤ) + τ₁ := Int.natAbs_of_nonneg h2.1
  have hval : ((finProdFinEquiv (r, n)).1 : ℤ) = (n.1 : ℤ) + (M : ℤ) * (r.1 : ℤ) := by
    rw [finProdFinEquiv_apply_val]; push_cast; rfl
  refine Int.ofNat.inj ?_
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  rw [ha1, hval, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, ha2]
  push_cast
  ring

private lemma aperiodic_idx_finProdFinEquiv_of_le {M N : ℕ} (r : Fin N) (n : Fin M) (τ₁ : ℤ)
    {τ₂ : ℕ} (hle : M ≤ n.1 + τ₂) (hlt_M : n.1 + τ₂ - M < M)
    (h1 : 0 ≤ ((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
      ((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ))
    (h2 : 0 ≤ (r.1 : ℤ) + (τ₁ + 1) ∧ (r.1 : ℤ) + (τ₁ + 1) < N) :
    (⟨Int.natAbs (((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)), by omega⟩ :
        Fin (N * M)) =
      finProdFinEquiv (⟨Int.natAbs ((r.1 : ℤ) + (τ₁ + 1)), by omega⟩, ⟨n.1 + τ₂ - M, hlt_M⟩) := by
  apply Fin.ext
  have ha1 : (Int.natAbs (((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)) : ℤ) =
      ((finProdFinEquiv (r, n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) := Int.natAbs_of_nonneg h1.1
  have ha2 : (Int.natAbs ((r.1 : ℤ) + (τ₁ + 1)) : ℤ) = (r.1 : ℤ) + (τ₁ + 1) :=
    Int.natAbs_of_nonneg h2.1
  have hval : ((finProdFinEquiv (r, n)).1 : ℤ) = (n.1 : ℤ) + (M : ℤ) * (r.1 : ℤ) := by
    rw [finProdFinEquiv_apply_val]; push_cast; rfl
  refine Int.ofNat.inj ?_
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  rw [ha1, hval, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, ha2, Nat.cast_sub hle]
  push_cast
  ring

private lemma fin_ofNat_lt {M : ℕ} [NeZero M] {n : ℕ} (hn : n < M) :
    Fin.ofNat M n = ⟨n, hn⟩ :=
  Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hn])

private lemma sum_fin_prod_eq_sum_range {M N : ℕ} [NeZero M] (F : Fin (N * M) → ℂ) :
    ∑ t : Fin (N * M), F t =
      ∑ k ∈ Finset.range M, ∑ r : Fin N, F (finProdFinEquiv (r, Fin.ofNat M k)) := by
  have h1 : ∑ t : Fin (N * M), F t = ∑ p : Fin N × Fin M, F (finProdFinEquiv p) :=
    (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
  have h2 : ∑ p : Fin N × Fin M, F (finProdFinEquiv p) =
      ∑ n : Fin M, ∑ r : Fin N, F (finProdFinEquiv (r, n)) :=
    Fintype.sum_prod_type_right (fun p ↦ F (finProdFinEquiv p))
  have h3 : (∑ n : Fin M, ∑ r : Fin N, F (finProdFinEquiv (r, n))) =
      ∑ n : Fin M, ∑ r : Fin N, F (finProdFinEquiv (r, Fin.ofNat M n.1)) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [fin_ofNat_lt n.isLt]
  rw [h1, h2, h3]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ ∑ r : Fin N, F (finProdFinEquiv (r, Fin.ofNat M k))) M

/-- **Periodic interleaved ambiguity identity**: for `τ = M * τ₁ + τ₂` (`0 ≤ τ₂ < M`), the
periodic cross-ambiguity function of `interleaveSeq a b` and `interleaveSeq a c` decomposes into
two column sums at inner delays `τ₁` and `τ₁ + 1`. -/
theorem periodicAF_interleaveSeq {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) (τ₁ : ℤ) {τ₂ : ℕ} (hτ₂ : τ₂ < M) (v : ℤ) :
    periodicAF (interleaveSeq a b) (interleaveSeq a c) ((M : ℤ) * τ₁ + τ₂) v =
      (∑ n ∈ Finset.range (M - τ₂),
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          periodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂))) τ₁ v) +
      (∑ n ∈ Finset.Ico (M - τ₂) M,
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂ - M))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          periodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂ - M))) (τ₁ + 1) v) := by
  rw [periodicAF_def, sum_fin_prod_eq_sum_range,
    ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le M τ₂)]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnM : n < M := by rw [Finset.mem_range] at hn; omega
    have hnt : n + τ₂ < M := by rw [Finset.mem_range] at hn; omega
    have hn0 : Fin.ofNat M n = ⟨n, hnM⟩ := fin_ofNat_lt hnM
    have hn1 : Fin.ofNat M (n + τ₂) = ⟨n + τ₂, hnt⟩ := fin_ofNat_lt hnt
    rw [periodicAF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hn0, hn1, interleaveSeq_finProdFinEquiv,
      cyclicShiftFin_finProdFinEquiv_of_lt r ⟨n, hnM⟩ τ₁ hnt,
      interleaveSeq_finProdFinEquiv, stdAddChar_finProdFinEquiv]
    simp only [star_mul]; ring
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : M ≤ n + τ₂ := by rw [Finset.mem_Ico] at hn; omega
    have hnM : n < M := (Finset.mem_Ico.mp hn).2
    have hnt : n + τ₂ - M < M := by omega
    have hn0 : Fin.ofNat M n = ⟨n, hnM⟩ := fin_ofNat_lt hnM
    have hn1 : Fin.ofNat M (n + τ₂ - M) = ⟨n + τ₂ - M, hnt⟩ := fin_ofNat_lt hnt
    rw [periodicAF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hn0, hn1, interleaveSeq_finProdFinEquiv,
      cyclicShiftFin_finProdFinEquiv_of_le r ⟨n, hnM⟩ τ₁ hle hnt,
      interleaveSeq_finProdFinEquiv, stdAddChar_finProdFinEquiv]
    simp only [star_mul]; ring

private lemma aperiodicAF_interleave_term1 {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) (τ₁ : ℤ) {τ₂ : ℕ} (v : ℤ)
    {n : ℕ} (hnM : n < M) (hnt : n + τ₂ < M) :
    (∑ r : Fin N,
      let t := finProdFinEquiv (r, Fin.ofNat M n)
      if h : 0 ≤ (t.1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
          (t.1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ) then
        interleaveSeq a b t *
          star (interleaveSeq a c ⟨Int.natAbs ((t.1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)), by omega⟩) *
          (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod (N * M)) : ℂ)
      else 0) =
      b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂))) *
        (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
        aperiodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂))) τ₁ v := by
  have h0 : Fin.ofNat M n = ⟨n, hnM⟩ := fin_ofNat_lt hnM
  have h1 : Fin.ofNat M (n + τ₂) = ⟨n + τ₂, hnt⟩ := fin_ofNat_lt hnt
  dsimp only
  rw [aperiodicAF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcond : (0 ≤ ((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
      ((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ)) ↔
      (0 ≤ (r.1 : ℤ) + τ₁ ∧ (r.1 : ℤ) + τ₁ < N) := by
    have heq : ((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) =
        ((n + τ₂ : ℕ) : ℤ) + (M : ℤ) * ((r.1 : ℤ) + τ₁) := by
      rw [h0, finProdFinEquiv_apply_val]; push_cast; ring
    rw [heq]
    exact aperiodic_bounds_mul_add r τ₁ hnt
  split_ifs with ha hb hb
  · have hidx : (⟨Int.natAbs (((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) +
        ((M : ℤ) * τ₁ + τ₂)), by omega⟩ : Fin (N * M)) =
        finProdFinEquiv (⟨Int.natAbs ((r.1 : ℤ) + τ₁), by omega⟩, ⟨n + τ₂, hnt⟩) := by
      have ha' : 0 ≤ ((finProdFinEquiv (r, ⟨n, hnM⟩)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
          ((finProdFinEquiv (r, ⟨n, hnM⟩)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ) := by
        rwa [h0] at ha
      calc (⟨Int.natAbs (((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) +
              ((M : ℤ) * τ₁ + τ₂)), by omega⟩ : Fin (N * M)) =
            ⟨Int.natAbs (((finProdFinEquiv (r, ⟨n, hnM⟩)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)),
              by omega⟩ := Fin.ext (by dsimp only; rw [h0])
        _ = finProdFinEquiv (⟨Int.natAbs ((r.1 : ℤ) + τ₁), by omega⟩, ⟨n + τ₂, hnt⟩) :=
            aperiodic_idx_finProdFinEquiv_of_lt r ⟨n, hnM⟩ τ₁ hnt ha' hb
    rw [hidx, h0, h1, interleaveSeq_finProdFinEquiv, interleaveSeq_finProdFinEquiv,
      stdAddChar_finProdFinEquiv]
    simp only [star_mul]; ring
  · exact absurd (hcond.mp ha) hb
  · exact absurd (hcond.mpr hb) ha
  · rw [mul_zero]

private lemma aperiodicAF_interleave_term2 {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) (τ₁ : ℤ) {τ₂ : ℕ} (v : ℤ)
    {n : ℕ} (hle : M ≤ n + τ₂) (hnM : n < M) (hnt : n + τ₂ - M < M) :
    (∑ r : Fin N,
      let t := finProdFinEquiv (r, Fin.ofNat M n)
      if h : 0 ≤ (t.1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
          (t.1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ) then
        interleaveSeq a b t *
          star (interleaveSeq a c ⟨Int.natAbs ((t.1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)), by omega⟩) *
          (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod (N * M)) : ℂ)
      else 0) =
      b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂ - M))) *
        (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
        aperiodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂ - M))) (τ₁ + 1) v := by
  have h0 : Fin.ofNat M n = ⟨n, hnM⟩ := fin_ofNat_lt hnM
  have h1 : Fin.ofNat M (n + τ₂ - M) = ⟨n + τ₂ - M, hnt⟩ := fin_ofNat_lt hnt
  dsimp only
  rw [aperiodicAF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcond : (0 ≤ ((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
      ((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ)) ↔
      (0 ≤ (r.1 : ℤ) + (τ₁ + 1) ∧ (r.1 : ℤ) + (τ₁ + 1) < N) := by
    have heq : ((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) =
        ((n + τ₂ - M : ℕ) : ℤ) + (M : ℤ) * ((r.1 : ℤ) + (τ₁ + 1)) := by
      rw [h0, finProdFinEquiv_apply_val, Nat.cast_sub hle]; push_cast; ring
    rw [heq]
    exact aperiodic_bounds_mul_add r (τ₁ + 1) hnt
  split_ifs with ha hb hb
  · have hidx : (⟨Int.natAbs (((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) +
        ((M : ℤ) * τ₁ + τ₂)), by omega⟩ : Fin (N * M)) =
        finProdFinEquiv (⟨Int.natAbs ((r.1 : ℤ) + (τ₁ + 1)), by omega⟩, ⟨n + τ₂ - M, hnt⟩) := by
      have ha' : 0 ≤ ((finProdFinEquiv (r, ⟨n, hnM⟩)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) ∧
          ((finProdFinEquiv (r, ⟨n, hnM⟩)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂) < ((N * M : ℕ) : ℤ) := by
        rwa [h0] at ha
      calc (⟨Int.natAbs (((finProdFinEquiv (r, Fin.ofNat M n)).1 : ℤ) +
              ((M : ℤ) * τ₁ + τ₂)), by omega⟩ : Fin (N * M)) =
            ⟨Int.natAbs (((finProdFinEquiv (r, ⟨n, hnM⟩)).1 : ℤ) + ((M : ℤ) * τ₁ + τ₂)),
              by omega⟩ := Fin.ext (by dsimp only; rw [h0])
        _ = finProdFinEquiv (⟨Int.natAbs ((r.1 : ℤ) + (τ₁ + 1)), by omega⟩, ⟨n + τ₂ - M, hnt⟩) :=
            aperiodic_idx_finProdFinEquiv_of_le r ⟨n, hnM⟩ τ₁ hle hnt ha' hb
    rw [hidx, h0, h1, interleaveSeq_finProdFinEquiv, interleaveSeq_finProdFinEquiv,
      stdAddChar_finProdFinEquiv]
    simp only [star_mul]; ring
  · exact absurd (hcond.mp ha) hb
  · exact absurd (hcond.mpr hb) ha
  · rw [mul_zero]

/-- **Aperiodic interleaved ambiguity identity**: for `τ = M * τ₁ + τ₂` (`0 ≤ τ₂ < M`), the
aperiodic cross-ambiguity function of `interleaveSeq a b` and `interleaveSeq a c` decomposes into
two column sums at inner delays `τ₁` and `τ₁ + 1`. -/
theorem aperiodicAF_interleaveSeq {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) (τ₁ : ℤ) {τ₂ : ℕ} (hτ₂ : τ₂ < M) (v : ℤ) :
    aperiodicAF (interleaveSeq a b) (interleaveSeq a c) ((M : ℤ) * τ₁ + τ₂) v =
      (∑ n ∈ Finset.range (M - τ₂),
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          aperiodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂))) τ₁ v) +
      (∑ n ∈ Finset.Ico (M - τ₂) M,
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂ - M))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          aperiodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂ - M))) (τ₁ + 1) v) := by
  rw [aperiodicAF_def, sum_fin_prod_eq_sum_range,
    ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le M τ₂)]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnM : n < M := by rw [Finset.mem_range] at hn; omega
    have hnt : n + τ₂ < M := by rw [Finset.mem_range] at hn; omega
    exact aperiodicAF_interleave_term1 a b c τ₁ v hnM hnt
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : M ≤ n + τ₂ := by rw [Finset.mem_Ico] at hn; omega
    have hnM : n < M := (Finset.mem_Ico.mp hn).2
    exact aperiodicAF_interleave_term2 a b c τ₁ v hle hnM (by omega)

/-- Specialization of `periodicAF_interleaveSeq` to small delays `0 ≤ τ₂ < M` (`τ₁ = 0`). -/
theorem periodicAF_interleaveSeq_zero {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) {τ₂ : ℕ} (hτ₂ : τ₂ < M) (v : ℤ) :
    periodicAF (interleaveSeq a b) (interleaveSeq a c) (τ₂ : ℤ) v =
      (∑ n ∈ Finset.range (M - τ₂),
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          periodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂))) 0 v) +
      (∑ n ∈ Finset.Ico (M - τ₂) M,
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂ - M))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          periodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂ - M))) 1 v) := by
  simpa using periodicAF_interleaveSeq a b c 0 hτ₂ v

/-- Specialization of `aperiodicAF_interleaveSeq` to small delays `0 ≤ τ₂ < M` (`τ₁ = 0`). -/
theorem aperiodicAF_interleaveSeq_zero {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) {τ₂ : ℕ} (hτ₂ : τ₂ < M) (v : ℤ) :
    aperiodicAF (interleaveSeq a b) (interleaveSeq a c) (τ₂ : ℤ) v =
      (∑ n ∈ Finset.range (M - τ₂),
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          aperiodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂))) 0 v) +
      (∑ n ∈ Finset.Ico (M - τ₂) M,
        b (Fin.ofNat M n) * star (c (Fin.ofNat M (n + τ₂ - M))) *
          (ZMod.stdAddChar ((n * v : ℤ) : ZMod (N * M)) : ℂ) *
          aperiodicAF (a (Fin.ofNat M n)) (a (Fin.ofNat M (n + τ₂ - M))) 1 v) := by
  simpa using aperiodicAF_interleaveSeq a b c 0 hτ₂ v

/-- Specialization of `periodicAF_interleaveSeq` to multiples of `M` (`τ₂ = 0`). -/
theorem periodicAF_interleaveSeq_mul {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) (τ₁ v : ℤ) :
    periodicAF (interleaveSeq a b) (interleaveSeq a c) ((M : ℤ) * τ₁) v =
      ∑ n : Fin M,
        b n * star (c n) * (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod (N * M)) : ℂ) *
          periodicAF (a n) (a n) τ₁ v := by
  have h := periodicAF_interleaveSeq a b c τ₁ (NeZero.pos M) v
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty] at h
  rw [h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [fin_ofNat_lt n.isLt]

/-- Specialization of `aperiodicAF_interleaveSeq` to multiples of `M` (`τ₂ = 0`). -/
theorem aperiodicAF_interleaveSeq_mul {M N : ℕ} [NeZero M] [NeZero N]
    (a : Fin M → Fin N → ℂ) (b c : Fin M → ℂ) (τ₁ v : ℤ) :
    aperiodicAF (interleaveSeq a b) (interleaveSeq a c) ((M : ℤ) * τ₁) v =
      ∑ n : Fin M,
        b n * star (c n) * (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod (N * M)) : ℂ) *
          aperiodicAF (a n) (a n) τ₁ v := by
  have h := aperiodicAF_interleaveSeq a b c τ₁ (NeZero.pos M) v
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty] at h
  rw [h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [fin_ofNat_lt n.isLt]

end InterleaveAF

/-! ### DFT Submatrix Separation -/

section DFTSubmatrix

/-- The `N × N` submatrix of the `(N + 1) × (N + 1)` DFT matrix with row indices `r` and column
indices `c`: `(i, n) ↦ ω_{N+1}^{r i * c n}`. -/
@[expose] noncomputable def dftSubmatrix (N : ℕ) (r c : Fin N → Fin (N + 1)) :
    Fin N → Fin N → ℂ :=
  fun i n ↦ (ZMod.stdAddChar (((r i).1 * (c n).1 : ℤ) : ZMod (N + 1)) : ℂ)

/-- Definitional expansion of `PaperLib.InformationTheory.dftSubmatrix`. -/
theorem dftSubmatrix_def (N : ℕ) (r c : Fin N → Fin (N + 1)) : dftSubmatrix N r c =
    fun i n ↦ (ZMod.stdAddChar (((r i).1 * (c n).1 : ℤ) : ZMod (N + 1)) : ℂ) := rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.dftSubmatrix`. -/
@[simp, grind =]
theorem dftSubmatrix_apply (N : ℕ) (r c : Fin N → Fin (N + 1)) (i n : Fin N) :
    dftSubmatrix N r c i n =
      (ZMod.stdAddChar (((r i).1 * (c n).1 : ℤ) : ZMod (N + 1)) : ℂ) := rfl

/-- The leading `N × N` submatrix of the `(N + 1) × (N + 1)` DFT matrix (`r = c = Fin.castSucc`). -/
@[expose] noncomputable def stdDftSubmatrix (N : ℕ) : Fin N → Fin N → ℂ :=
  dftSubmatrix N Fin.castSucc Fin.castSucc

/-- Definitional expansion of `PaperLib.InformationTheory.stdDftSubmatrix`. -/
theorem stdDftSubmatrix_def (N : ℕ) :
    stdDftSubmatrix N = dftSubmatrix N Fin.castSucc Fin.castSucc := rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.stdDftSubmatrix`. -/
@[simp, grind =]
theorem stdDftSubmatrix_apply (N : ℕ) (i n : Fin N) :
    stdDftSubmatrix N i n = (ZMod.stdAddChar (((i.1 * n.1 : ℤ) : ZMod (N + 1))) : ℂ) := by
  simp [stdDftSubmatrix, Fin.val_castSucc]

/-- Every row of `dftSubmatrix N r c` is unimodular. -/
theorem isUnimodularSeq_dftSubmatrix (N : ℕ) (r c : Fin N → Fin (N + 1)) (i : Fin N) :
    IsUnimodularSeq (dftSubmatrix N r c i) :=
  isUnimodularSeq_stdAddChar _

/-- Every row of `stdDftSubmatrix N` is unimodular. -/
theorem isUnimodularSeq_stdDftSubmatrix (N : ℕ) (i : Fin N) :
    IsUnimodularSeq (stdDftSubmatrix N i) :=
  isUnimodularSeq_dftSubmatrix N Fin.castSucc Fin.castSucc i

private lemma dftSubmatrix_mul_star (N : ℕ) (r c : Fin N → Fin (N + 1)) (i j n : Fin N) :
    dftSubmatrix N r c i n * star (dftSubmatrix N r c j n) =
      (ZMod.stdAddChar ((((r i).1 : ZMod (N + 1)) - ((r j).1 : ZMod (N + 1))) *
        ((c n).1 : ZMod (N + 1))) : ℂ) := by
  rw [dftSubmatrix_apply, dftSubmatrix_apply, star_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1; push_cast; ring

private lemma sub_zmod_ne_zero_of_injective {N : ℕ} {r : Fin N → Fin (N + 1)}
    (hr : Function.Injective r) {i j : Fin N} (hij : i ≠ j) :
    ((r i).1 : ZMod (N + 1)) - ((r j).1 : ZMod (N + 1)) ≠ 0 := by
  intro h0
  have heq : ((r i).1 : ZMod (N + 1)) = ((r j).1 : ZMod (N + 1)) := sub_eq_zero.mp h0
  have hval : (r i).1 = (r j).1 := by
    rw [← ZMod.val_natCast_of_lt (r i).isLt, ← ZMod.val_natCast_of_lt (r j).isLt, heq]
  exact hij (hr (Fin.ext hval))

/-- **DFT submatrix separation**: for injective row and column maps `r, c : Fin N → Fin (N + 1)`
and distinct rows `i ≠ j`, the inner product of rows `i` and `j` has exact modulus `1`. -/
theorem norm_sum_dftSubmatrix_mul_star_eq_one {N : ℕ} {r c : Fin N → Fin (N + 1)}
    (hr : Function.Injective r) (hc : Function.Injective c) {i j : Fin N} (hij : i ≠ j) :
    ‖∑ n : Fin N, dftSubmatrix N r c i n * star (dftSubmatrix N r c j n)‖ = 1 := by
  let d : ZMod (N + 1) := ((r i).1 : ZMod (N + 1)) - ((r j).1 : ZMod (N + 1))
  have hd : d ≠ 0 := sub_zmod_ne_zero_of_injective hr hij
  let g : Fin (N + 1) → ℂ := fun x ↦ (ZMod.stdAddChar (d * (x.1 : ZMod (N + 1))) : ℂ)
  have hsum_img : ∑ n : Fin N, dftSubmatrix N r c i n * star (dftSubmatrix N r c j n) =
      ∑ x ∈ Finset.univ.image c, g x := by
    rw [Finset.sum_image fun a _ b _ hab ↦ hc hab]
    exact Finset.sum_congr rfl fun n _ ↦ dftSubmatrix_mul_star N r c i j n
  have hcard : (Finset.univ.image c).card < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_fin, Finset.card_fin]
    exact Nat.lt_succ_self N
  obtain ⟨cStar, _, hcStar⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have huniv : insert cStar (Finset.univ.image c) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem hcStar, Finset.card_image_of_injective _ hc, Finset.card_fin,
      Fintype.card_fin]
  have hzero : (∑ x ∈ Finset.univ.image c, g x) + g cStar = 0 := by
    rw [add_comm, ← Finset.sum_insert hcStar, huniv]
    exact sum_stdAddChar_mul_eq_zero hd
  rw [hsum_img, eq_neg_of_add_eq_zero_left hzero, norm_neg]
  exact stdAddChar_norm (N + 1) _

/-- **DFT submatrix Doppler separation**: for `2 ≤ N`, injective row and column maps
`r, c : Fin N → Fin (N + 1)`, distinct rows `i ≠ j`, and any `v : ℤ`, the `v`-modulated inner
product of rows `i` and `j` has modulus strictly less than `N`. -/
theorem norm_sum_dftSubmatrix_mul_star_stdAddChar_lt {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r c : Fin N → Fin (N + 1)} (hr : Function.Injective r) (hc : Function.Injective c)
    {i j : Fin N} (hij : i ≠ j) (v : ℤ) :
    ‖∑ n : Fin N, dftSubmatrix N r c i n * star (dftSubmatrix N r c j n) *
      (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod N) : ℂ)‖ < N := by
  by_cases hv : (v : ZMod N) = 0
  · have hzero : ∑ n : Fin N, dftSubmatrix N r c i n * star (dftSubmatrix N r c j n) *
        (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod N) : ℂ) =
        ∑ n : Fin N, dftSubmatrix N r c i n * star (dftSubmatrix N r c j n) :=
      Finset.sum_congr rfl fun n _ ↦ by simp [Int.cast_mul, Int.cast_natCast, hv]
    rw [hzero, norm_sum_dftSubmatrix_mul_star_eq_one hr hc hij]
    exact_mod_cast (by omega : 1 < N)
  · let d : ZMod (N + 1) := ((r i).1 : ZMod (N + 1)) - ((r j).1 : ZMod (N + 1))
    let u : Fin N → ℂ := fun n ↦ dftSubmatrix N r c i n * star (dftSubmatrix N r c j n) *
      (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod N) : ℂ)
    have hu_norm : ∀ n : Fin N, ‖u n‖ = 1 := fun n ↦ by simp [u]
    let n₀ : Fin N := ⟨0, by omega⟩
    let n₁ : Fin N := ⟨1, by omega⟩
    have hn10 : n₁ ≠ n₀ := fun h ↦ by simp [n₀, n₁, Fin.ext_iff] at h
    have hsplit : ∑ n : Fin N, u n =
        (u n₀ + u n₁) + ∑ n ∈ (Finset.univ.erase n₀).erase n₁, u n := by
      have h1 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ n₀)
      have h2 := Finset.add_sum_erase (Finset.univ.erase n₀) u
        (Finset.mem_erase.mpr ⟨hn10, Finset.mem_univ n₁⟩)
      rw [← h1, ← h2]; ring
    let z : ℂ :=
      (ZMod.stdAddChar (d * (((c n₁).1 : ZMod (N + 1)) - ((c n₀).1 : ZMod (N + 1)))) : ℂ) *
        (ZMod.stdAddChar (v : ZMod N) : ℂ)
    have huz : u n₀ * z = u n₁ := by
      dsimp only [u, z, d]
      rw [dftSubmatrix_mul_star, dftSubmatrix_mul_star]
      simp only [n₀, n₁, Nat.cast_zero, zero_mul, Int.cast_zero,
        AddChar.map_zero_eq_one, mul_one, Nat.cast_one, one_mul]
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2; ring
    have hz_norm : ‖z‖ = 1 := by simp only [z, norm_mul, stdAddChar_norm, mul_one]
    have hz_pow : z ^ (N + 1) = (ZMod.stdAddChar (v : ZMod N) : ℂ) := by
      dsimp only [z]
      rw [mul_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, one_mul, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, add_mul, ZMod.natCast_self, zero_mul, zero_add, one_mul]
    have hz_ne : z ≠ 1 := by
      intro hz1; rw [hz1, one_pow] at hz_pow
      exact hv (ZMod.injective_stdAddChar (hz_pow.symm.trans ZMod.stdAddChar.map_zero_eq_one.symm))
    have hlt2 : ‖u n₀ + u n₁‖ < 2 := by
      rw [← huz, ← mul_one_add (u n₀) z, norm_mul, hu_norm n₀, one_mul]
      exact norm_one_add_lt_two_of_ne_one hz_norm hz_ne
    have hcard : ((Finset.univ.erase n₀).erase n₁).card = N - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hn10, Finset.mem_univ n₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ n₀), Finset.card_fin]; omega
    have hrest : ‖∑ n ∈ (Finset.univ.erase n₀).erase n₁, u n‖ ≤ (N - 2 : ℕ) := by
      calc ‖∑ n ∈ (Finset.univ.erase n₀).erase n₁, u n‖
          ≤ ∑ _n ∈ (Finset.univ.erase n₀).erase n₁, (1 : ℝ) :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ hu_norm n)
        _ = (N - 2 : ℕ) := by simp [hcard]
    have hN_eq : (2 : ℝ) + ((N - 2 : ℕ) : ℝ) = (N : ℝ) := by rw [Nat.cast_sub hN]; ring
    calc ‖∑ n : Fin N, u n‖ = ‖(u n₀ + u n₁) + ∑ n ∈ (Finset.univ.erase n₀).erase n₁, u n‖ := by
          rw [hsplit]
      _ ≤ ‖u n₀ + u n₁‖ + ‖∑ n ∈ (Finset.univ.erase n₀).erase n₁, u n‖ := norm_add_le _ _
      _ < 2 + ((N - 2 : ℕ) : ℝ) := add_lt_add_of_lt_of_le hlt2 hrest
      _ = N := hN_eq

end DFTSubmatrix

/-! ### Cyclic Distinctness -/

section CyclicDistinct

/-- Two sequences `s₁, s₂ : Fin L → ℂ` are cyclically distinct if their periodic cross-ambiguity
magnitude is strictly less than `L` at every delay shift `τ` and Doppler shift `v`. -/
@[expose] def IsCyclicallyDistinct {L : ℕ} [NeZero L] (s₁ s₂ : Fin L → ℂ) : Prop :=
  ∀ τ v : ℤ, ‖periodicAF s₁ s₂ τ v‖ < L

/-- Definitional expansion of `PaperLib.InformationTheory.IsCyclicallyDistinct`. -/
theorem isCyclicallyDistinct_def {L : ℕ} [NeZero L] (s₁ s₂ : Fin L → ℂ) :
    IsCyclicallyDistinct s₁ s₂ = (∀ τ v : ℤ, ‖periodicAF s₁ s₂ τ v‖ < L) := rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsCyclicallyDistinct`. -/
@[grind =]
theorem isCyclicallyDistinct_iff {L : ℕ} [NeZero L] (s₁ s₂ : Fin L → ℂ) :
    IsCyclicallyDistinct s₁ s₂ ↔ ∀ τ v : ℤ, ‖periodicAF s₁ s₂ τ v‖ < L := Iff.rfl

/-- Cyclic distinctness is symmetric. -/
theorem IsCyclicallyDistinct.symm {L : ℕ} [NeZero L] {s₁ s₂ : Fin L → ℂ}
    (h : IsCyclicallyDistinct s₁ s₂) : IsCyclicallyDistinct s₂ s₁ := by
  intro τ v; rw [← norm_periodicAF_neg s₁ s₂ τ v]; exact h (-τ) (-v)

/-- Cyclically distinct sequences cannot be equal when the first sequence is unimodular. -/
theorem IsCyclicallyDistinct.ne_of_isUnimodularSeq {L : ℕ} [NeZero L] {s₁ s₂ : Fin L → ℂ}
    (h : IsCyclicallyDistinct s₁ s₂) (hs₁ : IsUnimodularSeq s₁) : s₁ ≠ s₂ := by
  intro heq; subst heq
  have h00 := h 0 0; rw [periodicAF_self_zero hs₁, Complex.norm_natCast] at h00
  exact lt_irrefl _ h00

/-- For unimodular sequences `s₁, s₂ : Fin L → ℂ`, cyclic distinctness holds if and only if no
cyclic shift, Doppler modulation, and unimodular global phase factor transforms `s₁` into `s₂`. -/
theorem isCyclicallyDistinct_iff_not_exists_shift {L : ℕ} [NeZero L]
    {s₁ s₂ : Fin L → ℂ} (hs₁ : IsUnimodularSeq s₁) (hs₂ : IsUnimodularSeq s₂) :
    IsCyclicallyDistinct s₁ s₂ ↔
      ¬ ∃ (τ v : ℤ) (c : ℂ), ‖c‖ = 1 ∧
        ∀ t : Fin L, s₂ (cyclicShiftFin t τ) =
          c * s₁ t * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) := by
  rw [isCyclicallyDistinct_iff]
  have hle : ∀ τ v : ℤ, ‖periodicAF s₁ s₂ τ v‖ < L ↔ ‖periodicAF s₁ s₂ τ v‖ ≠ L :=
    fun τ v ↦ ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (norm_periodicAF_le hs₁ hs₂ τ v) hne⟩
  simp_rw [hle]
  rw [show (∀ τ v : ℤ, ‖periodicAF s₁ s₂ τ v‖ ≠ (L : ℝ)) ↔
      ¬ ∃ τ v : ℤ, ‖periodicAF s₁ s₂ τ v‖ = L by push Not; rfl]
  refine not_congr (exists₂_congr fun τ v ↦ ?_)
  let u : Fin L → ℂ := fun t ↦
    s₁ t * star (s₂ (cyclicShiftFin t τ)) * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ)
  have hu : ∀ t : Fin L, ‖u t‖ = 1 := fun t ↦ by simp [u, hs₁.norm_apply, hs₂.norm_apply]
  have hsum_eq : periodicAF s₁ s₂ τ v = ∑ t : Fin L, u t := by rw [periodicAF_def]
  rw [hsum_eq, show (L : ℝ) = Fintype.card (Fin L) by simp, norm_sum_eq_card_iff u hu]
  have hω : ∀ t : Fin L, (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) *
      star (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) = 1 := fun t ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, stdAddChar_norm, one_pow,
      Complex.ofReal_one]
  constructor
  · rintro ⟨d, hd, hall⟩
    refine ⟨star d, by simpa using hd, fun t ↦ ?_⟩
    have ht := congrArg star (hall t); dsimp only [u] at ht; simp only [star_mul, star_star] at ht
    calc s₂ (cyclicShiftFin t τ) =
          (s₁ t * star (s₁ t)) * s₂ (cyclicShiftFin t τ) *
            ((ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) *
              star (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ)) := by
          rw [hs₁.mul_star_self, hω, one_mul, mul_one]
      _ = (star (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) *
            (s₂ (cyclicShiftFin t τ) * star (s₁ t))) *
            s₁ t * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) := by ring
      _ = star d * s₁ t * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) := by rw [ht]
  · rintro ⟨c, hc, hall⟩
    refine ⟨star c, by simpa using hc, fun t ↦ ?_⟩
    dsimp only [u]; rw [hall t]; simp only [star_mul]
    calc s₁ t * (star (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) *
            (star (s₁ t) * star c)) *
            (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) =
          star c * (s₁ t * star (s₁ t)) *
            ((ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ) *
              star (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod L) : ℂ)) := by ring
      _ = star c := by rw [hs₁.mul_star_self, hω, mul_one, mul_one]

end CyclicDistinct

/-! ### Unconditional Witnesses -/

section Witnesses

/-- Concrete length-`2` outer sequence `(1, 1)` interleaved with `twoSeqPair`. -/
@[expose] def interleaveTwoWitnessA : Fin 4 → ℂ := interleaveSeq twoSeqPair (constOneSeq 2)

/-- Concrete length-`2` outer sequence `(1, -1)` interleaved with `twoSeqPair`. -/
@[expose] def interleaveTwoWitnessB : Fin 4 → ℂ := interleaveSeq twoSeqPair altTwoSeq

/-- Both concrete interleaved witnesses are unimodular of length `4`. -/
theorem isUnimodularSeq_interleaveTwoWitness :
    IsUnimodularSeq interleaveTwoWitnessA ∧ IsUnimodularSeq interleaveTwoWitnessB := by
  have h2 : ∀ n : Fin 2, IsUnimodularSeq (twoSeqPair n) := fun n ↦ by
    fin_cases n <;> [exact isUnimodularSeq_constOneSeq 2; exact isUnimodularSeq_altTwoSeq]
  exact ⟨isUnimodularSeq_interleaveSeq h2 (isUnimodularSeq_constOneSeq 2),
    isUnimodularSeq_interleaveSeq h2 isUnimodularSeq_altTwoSeq⟩

/-- Concrete DFT submatrix separation witness for `stdDftSubmatrix 3`. -/
theorem norm_sum_stdDftSubmatrix_three_mul_star_eq_one {i j : Fin 3} (hij : i ≠ j) :
    ‖∑ n : Fin 3, stdDftSubmatrix 3 i n * star (stdDftSubmatrix 3 j n)‖ = 1 :=
  norm_sum_dftSubmatrix_mul_star_eq_one
    (Fin.castSucc_injective 3) (Fin.castSucc_injective 3) hij

/-- Concrete DFT submatrix Doppler separation witness for `stdDftSubmatrix 3`. -/
theorem norm_sum_stdDftSubmatrix_three_mul_star_stdAddChar_lt {i j : Fin 3} (hij : i ≠ j)
    (v : ℤ) :
    ‖∑ n : Fin 3, stdDftSubmatrix 3 i n * star (stdDftSubmatrix 3 j n) *
      (ZMod.stdAddChar ((n.1 * v : ℤ) : ZMod 3) : ℂ)‖ < 3 :=
  norm_sum_dftSubmatrix_mul_star_stdAddChar_lt (by decide)
    (Fin.castSucc_injective 3) (Fin.castSucc_injective 3) hij v

end Witnesses

end PaperLib.InformationTheory
