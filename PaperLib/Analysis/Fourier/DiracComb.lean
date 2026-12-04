module

public import PaperLib.Analysis.Fourier.CyclicPlancherel

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Fourier.ZMod

/-!
# Discrete Dirac Combs, Orthonormal Basis, and Donoho–Stark Rigidity on `ZMod L`

For any factorization $L = p \cdot q$ with $p, q \neq 0$, the unit-$\ell^2$ discrete Dirac comb
$\delta_{p,q} \colon \mathbb{Z}/(pq)\mathbb{Z} \to \mathbb{C}$ supported on the $q$ multiples of
$p$ has discrete Fourier transform supported on the $p$ multiples of $q$, and the normalized unitary
DFT maps $\delta_{p,q}$ to $\delta_{q,p}$. Applying cyclic translations $T_n$
($n \in \mathrm{Fin}\,p$) and frequency modulations $M_m$ ($m \in \mathrm{Fin}\,q$) produces a
family of $p \cdot q$ shifted-modulated Dirac combs forming an orthonormal basis of
`EuclideanSpace ℂ (ZMod (p * q))`.

Conversely, every non-zero signal $f \colon \mathbb{Z}/L\mathbb{Z} \to \mathbb{C}$ attaining
equality $|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)| = L$ in the cyclic Donoho–Stark
uncertainty inequality is a non-zero scalar multiple of such a shifted-modulated Dirac comb for a
unique factorization $p \cdot q = L$ with $q = |\mathrm{supp}(f)|$ and
$p = |\mathrm{supp}(\mathcal{F} f)|$.

## Main declarations

* `ZMod.discreteDiracComb`, `ZMod.dft_discreteDiracComb`, `ZMod.unitaryDFT_discreteDiracComb`:
  unit-$\ell^2$ discrete Dirac comb on `ZMod (p * q)` and its exact discrete and unitary Fourier
  transforms.
* `ZMod.shiftedModulatedDiracComb`, `ZMod.dft_shiftedModulatedDiracComb`: shifted and
  frequency-modulated discrete Dirac combs $T_n M_m \delta_{p,q}$ and their Fourier transforms.
* `ZMod.shiftedModulatedDiracCombLp`, `ZMod.orthonormal_shiftedModulatedDiracCombLp`,
  `ZMod.diracCombOrthonormalBasis`: orthonormal basis of `EuclideanSpace ℂ (ZMod (p * q))` formed
  by shifted-modulated Dirac combs.
* `ZMod.IsDonohoStarkExtremal`, `ZMod.isDonohoStarkExtremal_iff_exists_diracComb`: definition and
  full classification of Donoho–Stark extremizers on `ZMod L`.
* `ZMod.isDonohoStarkExtremal_zmodFourEvenIndicator`,
  `ZMod.not_isDonohoStarkExtremal_zmodThreeTwoPoint`,
  `ZMod.not_isDonohoStarkExtremal_zmodFourAdjacent`: concrete examples and non-examples on
  nontrivial cyclic groups.
-/

public section

open scoped BigOperators InnerProductSpace ZMod

namespace ZMod

/-! ### Private Arithmetic and Extremal Equality Helpers -/

section PrivateHelpers

private lemma stdAddChar_ne_zero {L : ℕ} [NeZero L] (x : ZMod L) : stdAddChar x ≠ 0 := by
  intro h0
  have hnorm := (stdAddChar (N := L)).norm_apply x
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma sqrt_natCast_ne_zero (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'

private lemma div_lt_of_val_lt {p q : ℕ} [NeZero p] [NeZero q] (t : ZMod (p * q)) :
    t.val / p < q := by
  refine (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr ?_
  calc t.val < p * q := ZMod.val_lt t
    _ = q * p := mul_comm p q

private lemma dvd_val_iff_castHom_eq_zero {p q : ℕ} [NeZero p] [NeZero q] (t : ZMod (p * q)) :
    p ∣ t.val ↔ ZMod.castHom (dvd_mul_right p q) (ZMod p) t = 0 := by
  have hcast : ZMod.castHom (dvd_mul_right p q) (ZMod p) t = (t.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    exact map_natCast (ZMod.castHom (dvd_mul_right p q) (ZMod p)) t.val
  rw [hcast, ZMod.natCast_eq_zero_iff]

private lemma val_natCast_mul_fin {p q : ℕ} [NeZero p] (r : Fin q) :
    (((p * r.val : ℕ) : ZMod (p * q))).val = p * r.val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left r.isLt (NeZero.pos p))

private lemma multiples_eq_range {p q : ℕ} [NeZero p] [NeZero q] :
    {t : ZMod (p * q) | p ∣ t.val} =
      Set.range (fun r : Fin q ↦ ((p * r.val : ℕ) : ZMod (p * q))) := by
  ext t
  constructor
  · intro ht
    refine ⟨⟨t.val / p, div_lt_of_val_lt t⟩, ?_⟩
    dsimp only
    rw [Nat.mul_div_cancel' ht, ZMod.natCast_zmod_val]
  · rintro ⟨r, rfl⟩
    simp only [Set.mem_ofPred_eq, val_natCast_mul_fin]
    exact dvd_mul_right p r.val

private lemma mul_fin_injective (p q : ℕ) [NeZero p] :
    Function.Injective (fun r : Fin q ↦ ((p * r.val : ℕ) : ZMod (p * q))) := by
  intro r₁ r₂ h
  have hval := congrArg ZMod.val h
  rw [val_natCast_mul_fin, val_natCast_mul_fin] at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hval)

private lemma ncard_multiples (p q : ℕ) [NeZero p] [NeZero q] :
    ({t : ZMod (p * q) | p ∣ t.val}).ncard = q := by
  rw [multiples_eq_range, Set.ncard_range_of_injective (mul_fin_injective p q),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma sum_ite_dvd_eq_sum_fin {p q : ℕ} [NeZero p] [NeZero q]
    {E : Type*} [AddCommMonoid E] (f : ZMod (p * q) → E) :
    ∑ t : ZMod (p * q), (if p ∣ t.val then f t else 0) =
      ∑ r : Fin q, f ((p * r.val : ℕ) : ZMod (p * q)) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (r : Fin q) _ ↦ ((p * r.val : ℕ) : ZMod (p * q)))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [val_natCast_mul_fin]; exact dvd_mul_right p r.val⟩)
    (fun r₁ _ r₂ _ h ↦ mul_fin_injective p q h)
    (fun t ht ↦ ⟨⟨t.val / p, div_lt_of_val_lt t⟩, Finset.mem_univ _, by
      dsimp only
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ht).2, ZMod.natCast_zmod_val]⟩)
    (fun _ _ ↦ rfl)).symm

private lemma stdAddChar_mul_left_eq {p q : ℕ} [NeZero p] [NeZero q] (x : ℤ) :
    stdAddChar (((p * x : ℤ) : ZMod (p * q))) = stdAddChar (x : ZMod q) := by
  have h1 : stdAddChar (((p * x : ℤ) : ZMod (p * q))) =
      stdAddChar (((p * x : ℤ) : ZMod (q * p))) := by
    rw [stdAddChar_coe, stdAddChar_coe]
    congr 1; push_cast; ring
  rw [h1]
  exact stdAddChar_intCast_natCast_mul (m := q) (n := p) x

private lemma sum_fin_stdAddChar_eq_ite {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ r : Fin q, stdAddChar ((r.val : ZMod q) * a) = if a = 0 then (q : ℂ) else 0 := by
  have hfin : (∑ r : Fin q, stdAddChar ((r.val : ZMod q) * a)) =
      ∑ r : ZMod q, stdAddChar (r * a) :=
    Fintype.sum_equiv
      ⟨fun r : Fin q ↦ (r.val : ZMod q), fun x : ZMod q ↦ ⟨x.val, ZMod.val_lt x⟩,
        fun r ↦ Fin.ext (ZMod.val_natCast_of_lt r.isLt), fun x ↦ ZMod.natCast_zmod_val x⟩
      _ _ fun _ ↦ rfl
  rw [hfin]
  split_ifs with ha
  · simp [ha, ZMod.card]
  · have hprim : stdAddChar.mulShift a ≠ 1 := by
      intro h1
      have hval := DFunLike.congr_fun h1 1
      simp only [AddChar.mulShift_apply, one_apply] at hval
      rw [mul_one, ← AddChar.map_zero_eq_one (stdAddChar (N := q))] at hval
      exact ha (injective_stdAddChar hval)
    simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one hprim

private lemma sq_sum_eq_card_mul_sum_sq_const {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (heq : (∑ i ∈ s, a i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, a i ^ 2) :
    ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  have hzero : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 = 0 := by
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
      have hterm (i j : ι) : (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hexp, heq, sub_self, mul_zero]
  intro i hi j hj
  have hinner : ∑ k ∈ s, (a i - a k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ sq_nonneg _).mp hzero i hi
  have hsq : (a i - a j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp hinner j hj
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma eq_one_of_norm_eq_one_of_re_eq_one {c : ℂ} (hnorm : ‖c‖ = 1) (hre : c.re = 1) :
    c = 1 := by
  have hsq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have hns : Complex.normSq c = ‖c‖ ^ 2 := Complex.normSq_eq_norm_sq c
    rw [Complex.normSq_apply, hnorm, one_pow] at hns
    linarith
  exact Complex.ext hre (by rw [hre] at hsq; rw [Complex.one_im]; nlinarith)

private lemma eq_one_of_norm_sum_eq_card {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hunit : ∀ i ∈ s, ‖z i‖ = 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hz₀ : z i₀ = 1)
    (hsum : ‖∑ i ∈ s, z i‖ = (s.card : ℝ)) :
    ∀ i ∈ s, z i = 1 := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hcard_ne : (s.card : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  set u : ℂ := (∑ i ∈ s, z i) / (s.card : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hsum, Complex.norm_natCast, div_self hcard_pos.ne']
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hu_norm, Complex.ofReal_one, one_pow]
  have hle : ∀ i ∈ s, (z i * star u).re ≤ 1 := fun i hi ↦ by
    calc (z i * star u).re ≤ ‖z i * star u‖ := Complex.re_le_norm _
      _ = ‖z i‖ * ‖star u‖ := norm_mul _ _
      _ = 1 := by rw [hunit i hi, norm_star, hu_norm, mul_one]
  have hre_sum : ∑ i ∈ s, (z i * star u).re = ∑ _i ∈ s, (1 : ℝ) := by
    have hdiv : ∑ i ∈ s, z i = (s.card : ℂ) * u := (mul_div_cancel₀ _ hcard_ne).symm
    have h1 : (∑ i ∈ s, z i * star u) = (s.card : ℂ) := by
      rw [← Finset.sum_mul, hdiv, mul_assoc, hu_mul, mul_one]
    rw [← Complex.re_sum, h1, Complex.natCast_re, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hre_eq : ∀ i ∈ s, (z i * star u).re = 1 := (Finset.sum_eq_sum_iff_of_le hle).mp hre_sum
  have hzu : ∀ i ∈ s, z i = u := fun i hi ↦ by
    have hnorm_w : ‖z i * star u‖ = 1 := by
      rw [norm_mul, hunit i hi, norm_star, hu_norm, mul_one]
    have hw1 : z i * star u = 1 := eq_one_of_norm_eq_one_of_re_eq_one hnorm_w (hre_eq i hi)
    calc z i = z i * (star u * u) := by rw [mul_comm (star u) u, hu_mul, mul_one]
      _ = (z i * star u) * u := by rw [mul_assoc]
      _ = u := by rw [hw1, one_mul]
  exact fun i hi ↦ (hzu i hi).trans ((hzu i₀ hi₀).symm.trans hz₀)

private lemma addSubgroup_eq_multiples_of_card {p q : ℕ} [NeZero p] [NeZero q]
    (H : AddSubgroup (ZMod (p * q))) (hcard : Nat.card H = q) :
    (H : Set (ZMod (p * q))) = {t : ZMod (p * q) | p ∣ t.val} := by
  classical
  have hsub : (H : Set (ZMod (p * q))) ⊆ {t : ZMod (p * q) | p ∣ t.val} := by
    intro t ht
    have hmul : q • (⟨t, ht⟩ : H) = 0 := by
      have hq : Fintype.card H = q := by rw [← Nat.card_eq_fintype_card, hcard]
      simpa [hq] using card_nsmul_eq_zero (x := (⟨t, ht⟩ : H))
    have hmul_val : q • t = 0 := congrArg Subtype.val hmul
    have hnat : ((q * t.val : ℕ) : ZMod (p * q)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hmul_val]
    have hdvd : p * q ∣ q * t.val := (ZMod.natCast_eq_zero_iff (q * t.val) (p * q)).mp hnat
    change p ∣ t.val
    generalize t.val = v at hdvd ⊢
    rw [mul_comm p q] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (NeZero.pos q) hdvd
  have hH_ncard : (H : Set (ZMod (p * q))).ncard = Nat.card H := Set.ncard_ofPred (· ∈ H)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [ncard_multiples, hH_ncard, hcard]

private lemma dft_comp_ringEquivCongr {L M : ℕ} [NeZero L] [NeZero M]
    (h : M = L) (f : ZMod L → ℂ) (k : ZMod M) :
    𝓕 (f ∘ ringEquivCongr h) k = 𝓕 f (ringEquivCongr h k) := by
  subst h
  simp [ringEquivCongr_refl]

private lemma support_comp_ringEquivCongr {L M : ℕ} (h : M = L) (f : ZMod L → ℂ) :
    (Function.support (f ∘ ringEquivCongr h)).ncard = (Function.support f).ncard := by
  have himg : (ringEquivCongr h) '' Function.support (f ∘ ringEquivCongr h) =
      Function.support f := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro ht
      refine ⟨(ringEquivCongr h).symm t, ?_, (ringEquivCongr h).apply_symm_apply t⟩
      simpa [Function.mem_support] using ht
  rw [← himg, Set.ncard_image_of_injective _ (ringEquivCongr h).injective]

private lemma support_dft_comp_ringEquivCongr {L M : ℕ} [NeZero L] [NeZero M]
    (h : M = L) (f : ZMod L → ℂ) :
    (Function.support (𝓕 (f ∘ ringEquivCongr h))).ncard = (Function.support (𝓕 f)).ncard := by
  have hfun : 𝓕 (f ∘ ringEquivCongr h) = (𝓕 f) ∘ ringEquivCongr h :=
    funext (dft_comp_ringEquivCongr h f)
  rw [hfun, support_comp_ringEquivCongr]

end PrivateHelpers

/-! ### Discrete Dirac Combs on `ZMod (p * q)` -/

section DiscreteDiracComb

/-- The unit-$\ell^2$ discrete Dirac comb on `ZMod (p * q)` with $q$ spikes spaced at step $p$,
defined by `discreteDiracComb p q t = (Real.sqrt q : ℂ)⁻¹` when `p ∣ t.val` and `0` otherwise. -/
noncomputable def discreteDiracComb (p q : ℕ) (t : ZMod (p * q)) : ℂ :=
  if p ∣ t.val then (Real.sqrt q : ℂ)⁻¹ else 0

/-- Function-level definitional formula for `ZMod.discreteDiracComb`. -/
theorem discreteDiracComb_def (p q : ℕ) :
    discreteDiracComb p q =
      fun t : ZMod (p * q) ↦ if p ∣ t.val then (Real.sqrt q : ℂ)⁻¹ else 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.discreteDiracComb`. -/
@[simp, grind =]
theorem discreteDiracComb_apply (p q : ℕ) (t : ZMod (p * q)) :
    discreteDiracComb p q t = if p ∣ t.val then (Real.sqrt q : ℂ)⁻¹ else 0 := by rfl

/-- Support of `ZMod.discreteDiracComb p q` is the subgroup of multiples of `p` in
`ZMod (p * q)`. -/
theorem support_discreteDiracComb (p q : ℕ) [NeZero q] :
    Function.support (discreteDiracComb p q) = {t : ZMod (p * q) | p ∣ t.val} := by
  have hsqrt : (Real.sqrt q : ℂ)⁻¹ ≠ 0 := inv_ne_zero (sqrt_natCast_ne_zero q)
  ext t
  by_cases ht : p ∣ t.val <;> simp [ht, hsqrt]

/-- Spatial support cardinality of `ZMod.discreteDiracComb p q` equals `q`. -/
theorem ncard_support_discreteDiracComb (p q : ℕ) [NeZero p] [NeZero q] :
    (Function.support (discreteDiracComb p q)).ncard = q := by
  rw [support_discreteDiracComb, ncard_multiples]

/-- `ZMod.discreteDiracComb p q` is non-zero. -/
theorem discreteDiracComb_ne_zero (p q : ℕ) [NeZero p] [NeZero q] :
    discreteDiracComb p q ≠ 0 := by
  intro h0
  have hq := ncard_support_discreteDiracComb p q
  rw [h0, Function.support_zero, Set.ncard_empty] at hq
  exact NeZero.ne q hq.symm

/-- `ZMod.discreteDiracComb p q` has unit $\ell^2$ norm:
$\sum_{t \in \mathbb{Z}/(pq)\mathbb{Z}} \|\delta_{p,q}(t)\|^2 = 1$. -/
theorem sum_norm_sq_discreteDiracComb (p q : ℕ) [NeZero p] [NeZero q] :
    ∑ t : ZMod (p * q), ‖discreteDiracComb p q t‖ ^ 2 = 1 := by
  have hterm (t : ZMod (p * q)) :
      ‖discreteDiracComb p q t‖ ^ 2 = if p ∣ t.val then (q : ℝ)⁻¹ else 0 := by
    rw [discreteDiracComb_apply]
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [hterm]
  rw [sum_ite_dvd_eq_sum_fin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

/-- Pointwise evaluation of the discrete Fourier transform of `ZMod.discreteDiracComb p q`:
$(\mathcal{F} \delta_{p,q})(k) = \sqrt{q}$ when $q \mid k.\mathrm{val}$ and $0$ otherwise. -/
theorem dft_discreteDiracComb_apply (p q : ℕ) [NeZero p] [NeZero q] (k : ZMod (p * q)) :
    𝓕 (discreteDiracComb p q) k = if q ∣ k.val then (Real.sqrt q : ℂ) else 0 := by
  rw [dft_apply]
  have hite (t : ZMod (p * q)) :
      stdAddChar (-(t * k)) • discreteDiracComb p q t =
        if p ∣ t.val then stdAddChar (-(t * k)) * (Real.sqrt q : ℂ)⁻¹ else 0 := by
    rw [discreteDiracComb_apply]
    split_ifs <;> simp
  simp_rw [hite]
  rw [sum_ite_dvd_eq_sum_fin, ← Finset.sum_mul]
  have hchar (r : Fin q) :
      stdAddChar (-(((p * r.val : ℕ) : ZMod (p * q)) * k)) =
        stdAddChar ((r.val : ZMod q) * (-(k.val : ZMod q))) := by
    have harg : -(((p * r.val : ℕ) : ZMod (p * q)) * k) =
        (((p * (-((r.val : ℤ) * (k.val : ℤ))) : ℤ)) : ZMod (p * q)) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [harg, stdAddChar_mul_left_eq]
    congr 1; push_cast; ring
  simp_rw [hchar]
  rw [sum_fin_stdAddChar_eq_ite]
  have hcond : (-(k.val : ZMod q) = 0) ↔ q ∣ k.val := by
    rw [neg_eq_zero, ZMod.natCast_eq_zero_iff]
  split_ifs with h1 h2 h2
  · have hq : (q : ℂ) = (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
    rw [hq, mul_assoc, mul_inv_cancel₀ (sqrt_natCast_ne_zero q), mul_one]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · simp

/-- Duality formula relating the discrete Fourier transform of `ZMod.discreteDiracComb p q` to the
dual Dirac comb `ZMod.discreteDiracComb q p`. -/
theorem dft_discreteDiracComb (p q : ℕ) [NeZero p] [NeZero q] (k : ZMod (p * q)) :
    𝓕 (discreteDiracComb p q) k =
      (Real.sqrt (p * q) : ℂ) * discreteDiracComb q p (ringEquivCongr (mul_comm p q) k) := by
  rw [dft_discreteDiracComb_apply, discreteDiracComb_apply, ringEquivCongr_val]
  split_ifs
  · have hprod : (Real.sqrt (p * q) : ℂ) = (Real.sqrt p : ℂ) * (Real.sqrt q : ℂ) := by
      exact_mod_cast Real.sqrt_mul (Nat.cast_nonneg p) (q : ℝ)
    rw [hprod, mul_comm (Real.sqrt p : ℂ), mul_assoc, mul_inv_cancel₀ (sqrt_natCast_ne_zero p),
      mul_one]
  · simp

/-- The unitary DFT on `EuclideanSpace ℂ (ZMod (p * q))` sends `ZMod.discreteDiracComb p q`
directly to the dual Dirac comb `ZMod.discreteDiracComb q p`. -/
theorem unitaryDFT_discreteDiracComb (p q : ℕ) [NeZero p] [NeZero q] (k : ZMod (p * q)) :
    unitaryDFT (p * q) (WithLp.toLp 2 (discreteDiracComb p q)) k =
      discreteDiracComb q p (ringEquivCongr (mul_comm p q) k) := by
  rw [unitaryDFT_apply, WithLp.ofLp_toLp, dft_discreteDiracComb]
  have hcast : (Real.sqrt ((p * q : ℕ) : ℝ) : ℂ) = (Real.sqrt (p * q) : ℂ) := by
    rw [Nat.cast_mul]
  rw [← hcast, ← mul_assoc, inv_mul_cancel₀ (sqrt_natCast_ne_zero (p * q)), one_mul]

/-- Frequency support cardinality of `ZMod.discreteDiracComb p q` under `ZMod.dft` equals `p`. -/
theorem ncard_support_dft_discreteDiracComb (p q : ℕ) [NeZero p] [NeZero q] :
    (Function.support (𝓕 (discreteDiracComb p q))).ncard = p := by
  have hsupp : Function.support (𝓕 (discreteDiracComb p q)) =
      (ringEquivCongr (mul_comm p q)).symm '' {k : ZMod (q * p) | q ∣ k.val} := by
    ext k
    constructor
    · intro hk
      rw [Function.mem_support, dft_discreteDiracComb_apply] at hk
      have hdvd : q ∣ k.val := by
        by_contra hnot
        simp [hnot] at hk
      refine ⟨ringEquivCongr (mul_comm p q) k, ?_,
        (ringEquivCongr (mul_comm p q)).symm_apply_apply k⟩
      simpa [ringEquivCongr_val] using hdvd
    · rintro ⟨k', hk', rfl⟩
      have hdvd : q ∣ k'.val := hk'
      rw [Function.mem_support, dft_discreteDiracComb_apply, ringEquivCongr_symm,
        ringEquivCongr_val]
      simp [hdvd, sqrt_natCast_ne_zero q]
  rw [hsupp, Set.ncard_image_of_injective _ (ringEquivCongr (mul_comm p q)).symm.injective,
    ncard_multiples]

end DiscreteDiracComb

/-! ### Shifted-Modulated Dirac Combs and Orthonormal Basis -/

section ShiftedModulatedDiracComb

/-- The shifted and frequency-modulated unit-$\ell^2$ discrete Dirac comb
$T_n M_m \delta_{p,q}$ on `ZMod (p * q)` for shift $n \in \mathrm{Fin}\,p$ and modulation
$m \in \mathrm{Fin}\,q$. -/
noncomputable def shiftedModulatedDiracComb (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) : ZMod (p * q) → ℂ :=
  cyclicTranslate (n.val : ZMod (p * q))
    (freqModulate (m.val : ZMod (p * q)) (discreteDiracComb p q))

/-- Function-level definitional formula for `ZMod.shiftedModulatedDiracComb`. -/
theorem shiftedModulatedDiracComb_def (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) :
    shiftedModulatedDiracComb p q n m =
      cyclicTranslate (n.val : ZMod (p * q))
        (freqModulate (m.val : ZMod (p * q)) (discreteDiracComb p q)) := by rfl

/-- Pointwise evaluation formula for `ZMod.shiftedModulatedDiracComb`. -/
@[simp, grind =]
theorem shiftedModulatedDiracComb_apply (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) (t : ZMod (p * q)) :
    shiftedModulatedDiracComb p q n m t =
      stdAddChar ((m.val : ZMod (p * q)) * (t - (n.val : ZMod (p * q)))) *
        discreteDiracComb p q (t - (n.val : ZMod (p * q))) := by
  rw [shiftedModulatedDiracComb_def, cyclicTranslate_apply, freqModulate_apply, smul_eq_mul]

/-- At zero shift and zero modulation, `ZMod.shiftedModulatedDiracComb` equals
`ZMod.discreteDiracComb`. -/
@[simp]
theorem shiftedModulatedDiracComb_zero_zero (p q : ℕ) [NeZero p] [NeZero q] :
    shiftedModulatedDiracComb p q (0 : Fin p) (0 : Fin q) = discreteDiracComb p q := by
  rw [shiftedModulatedDiracComb_def]
  simp

/-- Support of `ZMod.shiftedModulatedDiracComb p q n m` is the translated coset
$\{t \in \mathbb{Z}/(pq)\mathbb{Z} : p \mid (t - n).\mathrm{val}\}$. -/
theorem support_shiftedModulatedDiracComb (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) :
    Function.support (shiftedModulatedDiracComb p q n m) =
      {t : ZMod (p * q) | p ∣ (t - (n.val : ZMod (p * q))).val} := by
  ext t
  rw [Function.mem_support, shiftedModulatedDiracComb_apply, mul_ne_zero_iff,
    and_iff_right (stdAddChar_ne_zero _), ← Function.mem_support, support_discreteDiracComb]
  rfl

/-- Spatial support cardinality of `ZMod.shiftedModulatedDiracComb p q n m` equals `q`. -/
theorem ncard_support_shiftedModulatedDiracComb (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) :
    (Function.support (shiftedModulatedDiracComb p q n m)).ncard = q := by
  rw [shiftedModulatedDiracComb_def, ncard_support_cyclicTranslate, ncard_support_freqModulate,
    ncard_support_discreteDiracComb]

/-- Every shifted-modulated discrete Dirac comb is non-zero. -/
theorem shiftedModulatedDiracComb_ne_zero (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) :
    shiftedModulatedDiracComb p q n m ≠ 0 := by
  intro h0
  have hq := ncard_support_shiftedModulatedDiracComb p q n m
  rw [h0, Function.support_zero, Set.ncard_empty] at hq
  exact NeZero.ne q hq.symm

/-- Explicit closed form for the discrete Fourier transform of `ZMod.shiftedModulatedDiracComb`:
$(\mathcal{F}(T_n M_m \delta_{p,q}))(k) = e^{-2\pi i n k / (pq)} \sqrt{q}$ when
$q \mid (k - m).\mathrm{val}$ and $0$ otherwise. -/
theorem dft_shiftedModulatedDiracComb (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) (k : ZMod (p * q)) :
    𝓕 (shiftedModulatedDiracComb p q n m) k =
      if q ∣ (k - (m.val : ZMod (p * q))).val then
        stdAddChar (-((n.val : ZMod (p * q)) * k)) * (Real.sqrt q : ℂ)
      else 0 := by
  rw [shiftedModulatedDiracComb_def, dft_cyclicTranslate, dft_freqModulate, cyclicTranslate_apply,
    dft_discreteDiracComb_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Frequency support cardinality of `ZMod.shiftedModulatedDiracComb p q n m` equals `p`. -/
theorem ncard_support_dft_shiftedModulatedDiracComb (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) :
    (Function.support (𝓕 (shiftedModulatedDiracComb p q n m))).ncard = p := by
  have hdft : 𝓕 (shiftedModulatedDiracComb p q n m) =
      freqModulate (-(n.val : ZMod (p * q)))
        (cyclicTranslate (m.val : ZMod (p * q)) (𝓕 (discreteDiracComb p q))) := by
    ext k
    rw [shiftedModulatedDiracComb_def, dft_cyclicTranslate, dft_freqModulate, freqModulate_apply,
      neg_mul]
  rw [hdft, ncard_support_freqModulate, ncard_support_cyclicTranslate,
    ncard_support_dft_discreteDiracComb]

/-- The shifted-modulated discrete Dirac comb viewed as an element of
`EuclideanSpace ℂ (ZMod (p * q))`. -/
noncomputable def shiftedModulatedDiracCombLp (p q : ℕ) [NeZero p] [NeZero q]
    (nm : Fin p × Fin q) : EuclideanSpace ℂ (ZMod (p * q)) :=
  WithLp.toLp 2 (shiftedModulatedDiracComb p q nm.1 nm.2)

/-- Function-level definitional formula for `ZMod.shiftedModulatedDiracCombLp`. -/
theorem shiftedModulatedDiracCombLp_def (p q : ℕ) [NeZero p] [NeZero q] (nm : Fin p × Fin q) :
    shiftedModulatedDiracCombLp p q nm =
      WithLp.toLp 2 (shiftedModulatedDiracComb p q nm.1 nm.2) := by rfl

/-- Pointwise evaluation formula for `ZMod.shiftedModulatedDiracCombLp`. -/
@[simp, grind =]
theorem shiftedModulatedDiracCombLp_apply (p q : ℕ) [NeZero p] [NeZero q]
    (nm : Fin p × Fin q) (t : ZMod (p * q)) :
    shiftedModulatedDiracCombLp p q nm t = shiftedModulatedDiracComb p q nm.1 nm.2 t := by rfl

/-- The family of $p \cdot q$ shifted-modulated discrete Dirac combs
`ZMod.shiftedModulatedDiracCombLp p q` is orthonormal in `EuclideanSpace ℂ (ZMod (p * q))`. -/
theorem orthonormal_shiftedModulatedDiracCombLp (p q : ℕ) [NeZero p] [NeZero q] :
    Orthonormal ℂ (shiftedModulatedDiracCombLp p q) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩
  rw [PiLp.inner_apply]
  simp_rw [shiftedModulatedDiracCombLp_apply, RCLike.inner_apply, ← Complex.star_def]
  by_cases hn : n₁ = n₂
  · subst hn
    have hshift :
        ∑ t : ZMod (p * q),
            shiftedModulatedDiracComb p q n₁ m₂ t *
              star (shiftedModulatedDiracComb p q n₁ m₁ t) =
          ∑ t : ZMod (p * q),
            (if p ∣ t.val then
              stdAddChar ((((m₂.val : ℤ) - (m₁.val : ℤ)) : ZMod (p * q)) * t) * (q : ℂ)⁻¹
            else 0) := by
      refine Fintype.sum_equiv (Equiv.subRight (n₁.val : ZMod (p * q))) _ _ fun t ↦ ?_
      rw [Equiv.subRight_apply, shiftedModulatedDiracComb_apply, shiftedModulatedDiracComb_apply,
        discreteDiracComb_apply]
      split_ifs with ht
      · have hsqrt : (Real.sqrt q : ℂ)⁻¹ * star ((Real.sqrt q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
        have hchar :
            stdAddChar ((m₂.val : ZMod (p * q)) * (t - (n₁.val : ZMod (p * q)))) *
                star (stdAddChar ((m₁.val : ZMod (p * q)) * (t - (n₁.val : ZMod (p * q))))) =
              stdAddChar ((((m₂.val : ℤ) - (m₁.val : ℤ)) : ZMod (p * q)) *
                (t - (n₁.val : ZMod (p * q)))) := by
          rw [Complex.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
            ← AddChar.map_add_eq_mul]
          congr 1; push_cast; ring
        rw [star_mul']
        linear_combination (Real.sqrt q : ℂ)⁻¹ * star ((Real.sqrt q : ℂ)⁻¹) * hchar +
          stdAddChar ((((m₂.val : ℤ) - (m₁.val : ℤ)) : ZMod (p * q)) *
            (t - (n₁.val : ZMod (p * q)))) * hsqrt
      · simp
    rw [hshift, sum_ite_dvd_eq_sum_fin, ← Finset.sum_mul]
    have hterm (r : Fin q) :
        stdAddChar ((((m₂.val : ℤ) - (m₁.val : ℤ)) : ZMod (p * q)) *
            ((p * r.val : ℕ) : ZMod (p * q))) =
          stdAddChar ((r.val : ZMod q) * ((m₂.val : ZMod q) - (m₁.val : ZMod q))) := by
      have harg : ((((m₂.val : ℤ) - (m₁.val : ℤ)) : ZMod (p * q)) *
            ((p * r.val : ℕ) : ZMod (p * q))) =
          (((p * ((r.val : ℤ) * ((m₂.val : ℤ) - (m₁.val : ℤ))) : ℤ)) : ZMod (p * q)) := by
        push_cast; ring
      rw [harg, stdAddChar_mul_left_eq]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [sum_fin_stdAddChar_eq_ite]
    have hm_iff : ((m₂.val : ZMod q) - (m₁.val : ZMod q) = 0) ↔ m₁ = m₂ := by
      rw [sub_eq_zero]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt m₂.isLt, ZMod.val_natCast_of_lt m₁.isLt] at hv
      exact Fin.ext hv.symm
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    by_cases hm : m₁ = m₂
    · simp [hm, mul_inv_cancel₀ hq_ne]
    · simp [hm, mt hm_iff.mp hm]
  · have hpair : (n₁, m₁) ≠ (n₂, m₂) := fun h ↦ hn (Prod.mk.inj h).1
    simp only [hpair, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [shiftedModulatedDiracComb_apply, shiftedModulatedDiracComb_apply, discreteDiracComb_apply,
      discreteDiracComb_apply]
    by_cases h1 : p ∣ (t - (n₁.val : ZMod (p * q))).val
    · have h2 : ¬ p ∣ (t - (n₂.val : ZMod (p * q))).val := by
        intro h2
        have hc1 := (dvd_val_iff_castHom_eq_zero _).mp h1
        have hc2 := (dvd_val_iff_castHom_eq_zero _).mp h2
        rw [map_sub, sub_eq_zero, map_natCast] at hc1 hc2
        have hval := congrArg ZMod.val (hc1.symm.trans hc2)
        rw [ZMod.val_natCast_of_lt n₁.isLt, ZMod.val_natCast_of_lt n₂.isLt] at hval
        exact hn (Fin.ext hval)
      simp [h2]
    · simp [h1]

/-- The orthonormal basis of `EuclideanSpace ℂ (ZMod (p * q))` formed by the $p \cdot q$
shifted and frequency-modulated discrete Dirac combs `ZMod.shiftedModulatedDiracCombLp`. -/
noncomputable def diracCombOrthonormalBasis (p q : ℕ) [NeZero p] [NeZero q] :
    OrthonormalBasis (Fin p × Fin q) ℂ (EuclideanSpace ℂ (ZMod (p * q))) :=
  have : Nonempty (Fin p × Fin q) := ⟨(0, 0)⟩
  (basisOfOrthonormalOfCardEqFinrank
    (orthonormal_shiftedModulatedDiracCombLp p q)
    (by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        ZMod.card])).toOrthonormalBasis
    (by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact orthonormal_shiftedModulatedDiracCombLp p q)

/-- Function-level coercion formula for `ZMod.diracCombOrthonormalBasis`. -/
theorem diracCombOrthonormalBasis_coe (p q : ℕ) [NeZero p] [NeZero q] :
    (diracCombOrthonormalBasis p q : Fin p × Fin q → EuclideanSpace ℂ (ZMod (p * q))) =
      shiftedModulatedDiracCombLp p q := by
  dsimp only [diracCombOrthonormalBasis]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Pointwise evaluation formula for `ZMod.diracCombOrthonormalBasis`. -/
@[simp, grind =]
theorem diracCombOrthonormalBasis_apply (p q : ℕ) [NeZero p] [NeZero q] (nm : Fin p × Fin q) :
    diracCombOrthonormalBasis p q nm = shiftedModulatedDiracCombLp p q nm :=
  congrFun (diracCombOrthonormalBasis_coe p q) nm

end ShiftedModulatedDiracComb

/-! ### Donoho–Stark Equality Rigidity on `ZMod L` -/

section DonohoStarkRigidity

variable {L : ℕ} [NeZero L]

/-- A signal $f \colon \mathbb{Z}/L\mathbb{Z} \to \mathbb{C}$ is Donoho–Stark extremal if it is
non-zero and attains equality $|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F} f)| = L$ in the
cyclic Donoho–Stark support uncertainty inequality. -/
def IsDonohoStarkExtremal (f : ZMod L → ℂ) : Prop :=
  f ≠ 0 ∧ (Function.support f).ncard * (Function.support (𝓕 f)).ncard = L

/-- Definitional formula for `ZMod.IsDonohoStarkExtremal`. -/
theorem isDonohoStarkExtremal_def (f : ZMod L → ℂ) :
    IsDonohoStarkExtremal f =
      (f ≠ 0 ∧ (Function.support f).ncard * (Function.support (𝓕 f)).ncard = L) := by rfl

/-- Characterization of `ZMod.IsDonohoStarkExtremal`. -/
theorem isDonohoStarkExtremal_iff {f : ZMod L → ℂ} :
    IsDonohoStarkExtremal f ↔
      f ≠ 0 ∧ (Function.support f).ncard * (Function.support (𝓕 f)).ncard = L :=
  Iff.rfl

/-- Non-zero scalar multiplication preserves `ZMod.IsDonohoStarkExtremal`. -/
theorem isDonohoStarkExtremal_smul {c : ℂ} (hc : c ≠ 0) (f : ZMod L → ℂ) :
    IsDonohoStarkExtremal (c • f) ↔ IsDonohoStarkExtremal f := by
  have hsupp : Function.support (c • f) = Function.support f := by
    ext t; simp [Function.mem_support, hc]
  have hdft : Function.support (𝓕 (c • f)) = Function.support (𝓕 f) := by
    rw [dft.map_smul]; ext k; simp [Function.mem_support, hc]
  simp only [isDonohoStarkExtremal_iff, hsupp, hdft, ne_eq, smul_eq_zero, hc, false_or]

/-- Cyclic translation preserves `ZMod.IsDonohoStarkExtremal`. -/
theorem isDonohoStarkExtremal_cyclicTranslate (m : ZMod L) (f : ZMod L → ℂ) :
    IsDonohoStarkExtremal (cyclicTranslate m f) ↔ IsDonohoStarkExtremal f := by
  have hne : cyclicTranslate m f ≠ 0 ↔ f ≠ 0 := by
    refine ⟨fun h h0 ↦ h (by ext t; simp [h0]), fun h h0 ↦ h ?_⟩
    ext t; simpa using congrFun h0 (t + m)
  rw [isDonohoStarkExtremal_iff, isDonohoStarkExtremal_iff, hne, ncard_support_cyclicTranslate,
    dft_cyclicTranslate_eq_freqModulate, ncard_support_freqModulate]

/-- Frequency modulation preserves `ZMod.IsDonohoStarkExtremal`. -/
theorem isDonohoStarkExtremal_freqModulate (m : ZMod L) (f : ZMod L → ℂ) :
    IsDonohoStarkExtremal (freqModulate m f) ↔ IsDonohoStarkExtremal f := by
  have hne : freqModulate m f ≠ 0 ↔ f ≠ 0 := by
    refine ⟨fun h h0 ↦ h (by ext t; simp [h0]), fun h h0 ↦ h ?_⟩
    ext t
    have ht := congrFun h0 t
    rw [freqModulate_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at ht
    exact ht.resolve_left (stdAddChar_ne_zero _)
  have hdft : 𝓕 (freqModulate m f) = cyclicTranslate m (𝓕 f) :=
    funext (dft_freqModulate m f)
  rw [isDonohoStarkExtremal_iff, isDonohoStarkExtremal_iff, hne, ncard_support_freqModulate,
    hdft, ncard_support_cyclicTranslate]

/-- Every shifted-modulated discrete Dirac comb is Donoho–Stark extremal. -/
theorem isDonohoStarkExtremal_shiftedModulatedDiracComb (p q : ℕ) [NeZero p] [NeZero q]
    (n : Fin p) (m : Fin q) :
    IsDonohoStarkExtremal (shiftedModulatedDiracComb p q n m) := by
  refine ⟨shiftedModulatedDiracComb_ne_zero p q n m, ?_⟩
  rw [ncard_support_shiftedModulatedDiracComb, ncard_support_dft_shiftedModulatedDiracComb,
    mul_comm]

private lemma cyclicTranslate_freqModulate_discreteDiracComb_eq_smul
    (p q : ℕ) [NeZero p] [NeZero q] (t₀ k₀ : ZMod (p * q)) :
    ∃ (n : Fin p) (m : Fin q) (c : ℂ), c ≠ 0 ∧ ∀ t : ZMod (p * q),
      cyclicTranslate t₀ (freqModulate k₀ (discreteDiracComb p q)) t =
        c * shiftedModulatedDiracComb p q n m t := by
  let n : Fin p := ⟨t₀.val % p, Nat.mod_lt _ (NeZero.pos p)⟩
  let m : Fin q := ⟨k₀.val % q, Nat.mod_lt _ (NeZero.pos q)⟩
  let a : ℕ := t₀.val / p
  let b : ℕ := k₀.val / q
  have ht₀ : t₀ = ((p * a : ℕ) : ZMod (p * q)) + (n.val : ZMod (p * q)) := by
    have hcast := congrArg (fun x : ℕ ↦ (x : ZMod (p * q))) (Nat.div_add_mod t₀.val p)
    rw [ZMod.natCast_zmod_val, Nat.cast_add] at hcast
    exact hcast.symm
  have hk₀ : k₀ = ((q * b : ℕ) : ZMod (p * q)) + (m.val : ZMod (p * q)) := by
    have hcast := congrArg (fun x : ℕ ↦ (x : ZMod (p * q))) (Nat.div_add_mod k₀.val q)
    rw [ZMod.natCast_zmod_val, Nat.cast_add] at hcast
    exact hcast.symm
  have hmod_eq : freqModulate k₀ (discreteDiracComb p q) =
      freqModulate (m.val : ZMod (p * q)) (discreteDiracComb p q) := by
    ext x
    rw [freqModulate_apply, freqModulate_apply, discreteDiracComb_apply]
    split_ifs with hx
    · obtain ⟨r, hr⟩ := hx
      have hmul : ((q * b : ℕ) : ZMod (p * q)) * x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hr, ← Nat.cast_mul,
          show q * b * (p * r) = (p * q) * (b * r) by ring, Nat.cast_mul, ZMod.natCast_self,
          zero_mul]
      rw [hk₀, add_mul, hmul, zero_add]
    · simp
  let c : ℂ := stdAddChar (-((m.val : ZMod (p * q)) * ((p * a : ℕ) : ZMod (p * q))))
  refine ⟨n, m, c, stdAddChar_ne_zero _, fun t ↦ ?_⟩
  rw [hmod_eq, cyclicTranslate_apply, freqModulate_apply, shiftedModulatedDiracComb_apply,
    smul_eq_mul]
  have hsub : t - t₀ = (t - (n.val : ZMod (p * q))) - ((p * a : ℕ) : ZMod (p * q)) := by
    rw [ht₀]; ring
  have hcomb : discreteDiracComb p q (t - t₀) =
      discreteDiracComb p q (t - (n.val : ZMod (p * q))) := by
    rw [discreteDiracComb_apply, discreteDiracComb_apply]
    have hiff : p ∣ (t - t₀).val ↔ p ∣ (t - (n.val : ZMod (p * q))).val := by
      rw [dvd_val_iff_castHom_eq_zero, dvd_val_iff_castHom_eq_zero, hsub, map_sub,
        map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, sub_zero]
    simp [hiff]
  have hphase :
      stdAddChar ((m.val : ZMod (p * q)) * (t - t₀)) =
        c * stdAddChar ((m.val : ZMod (p * q)) * (t - (n.val : ZMod (p * q)))) := by
    rw [hsub, mul_sub, sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul]
  rw [hcomb, hphase, mul_assoc]

private lemma normalized_extremal_eq_comb
    (p q : ℕ) [NeZero p] [NeZero q] {g : ZMod (p * q) → ℂ}
    (hg0 : g 0 = 1) (hdftg0 : 𝓕 g 0 ≠ 0)
    (hS_card : (Function.support g).ncard = q)
    (hT_card : (Function.support (𝓕 g)).ncard = p) :
    g = (Real.sqrt q : ℂ) • discreteDiracComb p q := by
  classical
  set S : Finset (ZMod (p * q)) := Finset.univ.filter (fun t ↦ g t ≠ 0)
  set T : Finset (ZMod (p * q)) := Finset.univ.filter (fun k ↦ 𝓕 g k ≠ 0)
  have hS_eq : S.card = q := by
    have hcoe : (S : Set (ZMod (p * q))) = Function.support g := by ext t; simp [S]
    rw [← Set.ncard_coe_finset S, hcoe, hS_card]
  have hT_eq : T.card = p := by
    have hcoe : (T : Set (ZMod (p * q))) = Function.support (𝓕 g) := by ext k; simp [T]
    rw [← Set.ncard_coe_finset T, hcoe, hT_card]
  have h0S : (0 : ZMod (p * q)) ∈ S := by simp [S, hg0]
  have h0T : (0 : ZMod (p * q)) ∈ T := by simp [T, hdftg0]
  have hnotS : ∀ t ∉ S, g t = 0 := fun t ht ↦ by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using ht
  have hsum_S : ∑ t ∈ S, ‖g t‖ ^ 2 = ∑ t : ZMod (p * q), ‖g t‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by simp [hnotS t ht]
  have hsum_T : ∑ k ∈ T, ‖𝓕 g k‖ ^ 2 = ∑ k : ZMod (p * q), ‖𝓕 g k‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  have hnorm_le (k : ZMod (p * q)) : ‖𝓕 g k‖ ≤ ∑ t ∈ S, ‖g t‖ :=
    (norm_dft_le_sum_norm g k).trans_eq
      (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by simp [hnotS t ht]).symm
  have hcs_le : (∑ t ∈ S, ‖g t‖) ^ 2 ≤ (q : ℝ) * ∑ t ∈ S, ‖g t‖ ^ 2 := by
    simpa [hS_eq] using sq_sum_le_card_mul_sum_sq (s := S) (f := fun t ↦ ‖g t‖)
  have hpt (k : ZMod (p * q)) : ‖𝓕 g k‖ ^ 2 ≤ (q : ℝ) * ∑ t ∈ S, ‖g t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le k) 2).trans hcs_le
  have htot : ∑ k ∈ T, ‖𝓕 g k‖ ^ 2 = ∑ _k ∈ T, ((q : ℝ) * ∑ t ∈ S, ‖g t‖ ^ 2) := by
    rw [hsum_T, sum_norm_dft_sq_eq g, ← hsum_S, Finset.sum_const, hT_eq, nsmul_eq_mul,
      Nat.cast_mul, mul_assoc]
  have hpt_eq : ∀ k ∈ T, ‖𝓕 g k‖ ^ 2 = (q : ℝ) * ∑ t ∈ S, ‖g t‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hpt k).mp htot
  have hcs_eq : (∑ t ∈ S, ‖g t‖) ^ 2 = (S.card : ℝ) * ∑ t ∈ S, ‖g t‖ ^ 2 := by
    have hle1 : (q : ℝ) * ∑ t ∈ S, ‖g t‖ ^ 2 ≤ (∑ t ∈ S, ‖g t‖) ^ 2 := by
      rw [← hpt_eq 0 h0T]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le 0) 2
    simpa [hS_eq] using le_antisymm hcs_le hle1
  have hnorm_one : ∀ t ∈ S, ‖g t‖ = 1 := fun t ht ↦ by
    simpa [hg0] using sq_sum_eq_card_mul_sum_sq_const S (fun x ↦ ‖g x‖) hcs_eq t ht 0 h0S
  have hdft_norm (k : ZMod (p * q)) (hk : k ∈ T) :
      ‖∑ t ∈ S, stdAddChar (-(t * k)) * g t‖ = (S.card : ℝ) := by
    have hsum_dft : 𝓕 g k = ∑ t ∈ S, stdAddChar (-(t * k)) * g t := by
      rw [dft_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by simp [hnotS t ht]).symm
    have hs : ∑ t ∈ S, ‖g t‖ ^ 2 = (q : ℝ) := by
      calc ∑ t ∈ S, ‖g t‖ ^ 2 = ∑ _t ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun t ht ↦ by rw [hnorm_one t ht, one_pow]
        _ = (q : ℝ) := by rw [Finset.sum_const, hS_eq, nsmul_eq_mul, mul_one]
    have hsq : ‖𝓕 g k‖ ^ 2 = ((S.card : ℝ)) ^ 2 := by rw [hpt_eq k hk, hs, hS_eq, sq]
    rw [← hsum_dft]
    exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp hsq
  have hg_one : ∀ t ∈ S, g t = 1 := by
    have h0 := hdft_norm 0 h0T
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul] at h0
    exact eq_one_of_norm_sum_eq_card S g hnorm_one h0S hg0 h0
  have hmul_zero : ∀ t ∈ S, ∀ k ∈ T, t * k = 0 := fun t ht k hk ↦ by
    have hsum_k := hdft_norm k hk
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [hg_one x hx, mul_one]] at hsum_k
    have h1 := eq_one_of_norm_sum_eq_card S (fun x ↦ stdAddChar (-(x * k)))
      (fun x _ ↦ (stdAddChar (N := p * q)).norm_apply _) h0S (by simp) hsum_k t ht
    rw [← AddChar.map_zero_eq_one (stdAddChar (N := p * q))] at h1
    exact neg_eq_zero.mp (injective_stdAddChar h1)
  let H : AddSubgroup (ZMod (p * q)) :=
    { carrier := {t : ZMod (p * q) | ∀ k ∈ T, t * k = 0}
      zero_mem' := fun k _ ↦ zero_mul k
      add_mem' := fun {t₁ t₂} h₁ h₂ k hk ↦ by rw [add_mul, h₁ k hk, h₂ k hk, add_zero]
      neg_mem' := fun {t} ht k hk ↦ by rw [neg_mul, ht k hk, neg_zero] }
  have hS_sub_H : (S : Set (ZMod (p * q))) ⊆ (H : Set (ZMod (p * q))) := hmul_zero
  have hT_sub_ann : (stdAddCharEquiv (p * q)) '' (T : Set (ZMod (p * q))) ⊆
      (H.orthogonalAnnihilator : Set (AddChar (ZMod (p * q)) ℂ)) := by
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_orthogonalAnnihilator_iff]
    intro t ht
    rw [stdAddCharEquiv_apply, stdAddCharHom_apply, ht k hk, AddChar.map_zero_eq_one]
  have hq_le : q ≤ Nat.card H := by
    calc q = S.card := hS_eq.symm
      _ = (S : Set (ZMod (p * q))).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (H : Set (ZMod (p * q))).ncard := Set.ncard_le_ncard hS_sub_H (Set.toFinite _)
      _ = Nat.card H := Set.ncard_ofPred (· ∈ H)
  have hp_le : p ≤ Nat.card H.orthogonalAnnihilator := by
    calc p = T.card := hT_eq.symm
      _ = (T : Set (ZMod (p * q))).ncard := (Set.ncard_coe_finset T).symm
      _ = ((stdAddCharEquiv (p * q)) '' (T : Set (ZMod (p * q)))).ncard :=
          (Set.ncard_image_of_injective _ (stdAddCharEquiv (p * q)).injective).symm
      _ ≤ (H.orthogonalAnnihilator : Set (AddChar (ZMod (p * q)) ℂ)).ncard :=
          Set.ncard_le_ncard hT_sub_ann (Set.toFinite _)
      _ = Nat.card H.orthogonalAnnihilator := Set.ncard_ofPred (· ∈ H.orthogonalAnnihilator)
  have hH_card : Nat.card H = q := by
    have hle : Nat.card H * p ≤ q * p :=
      (Nat.mul_le_mul_left _ hp_le).trans_eq
        (by rw [H.card_mul_card_orthogonalAnnihilator, ZMod.card, mul_comm])
    exact le_antisymm (Nat.le_of_mul_le_mul_right hle (NeZero.pos p)) hq_le
  have hS_mult : (S : Set (ZMod (p * q))) = {t : ZMod (p * q) | p ∣ t.val} := by
    have hH_ncard : (H : Set (ZMod (p * q))).ncard = Nat.card H := Set.ncard_ofPred (· ∈ H)
    have hS_eq_H : (S : Set (ZMod (p * q))) = (H : Set (ZMod (p * q))) :=
      Set.eq_of_subset_of_ncard_le hS_sub_H
        (by rw [Set.ncard_coe_finset S, hS_eq, hH_ncard, hH_card]) (Set.toFinite _)
    exact hS_eq_H.trans (addSubgroup_eq_multiples_of_card H hH_card)
  ext t
  rw [Pi.smul_apply, smul_eq_mul, discreteDiracComb_apply]
  by_cases ht : p ∣ t.val
  · have htS : t ∈ S := (Set.ext_iff.mp hS_mult t).mpr ht
    simp [ht, mul_inv_cancel₀ (sqrt_natCast_ne_zero q), hg_one t htS]
  · simp [ht, hnotS t (fun hmem ↦ ht ((Set.ext_iff.mp hS_mult t).mp hmem))]

private lemma exists_diracComb_of_isDonohoStarkExtremal_mul
    (p q : ℕ) [NeZero p] [NeZero q] {f : ZMod (p * q) → ℂ}
    (hS_card : (Function.support f).ncard = q)
    (hT_card : (Function.support (𝓕 f)).ncard = p) :
    ∃ (n : Fin p) (m : Fin q) (c : ℂ), c ≠ 0 ∧
      ∀ t : ZMod (p * q), f t = c * shiftedModulatedDiracComb p q n m t := by
  obtain ⟨t₀, hft₀⟩ : (Function.support f).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hS_card]; exact NeZero.ne q)
  obtain ⟨k₀, hdftk₀⟩ : (Function.support (𝓕 f)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hT_card]; exact NeZero.ne p)
  set g : ZMod (p * q) → ℂ := (f t₀)⁻¹ • freqModulate (-k₀) (cyclicTranslate (-t₀) f)
  have hg0 : g 0 = 1 := by simp [g, inv_mul_cancel₀ hft₀]
  have hdftg0 : 𝓕 g 0 ≠ 0 := by
    have hval : 𝓕 g 0 = (f t₀)⁻¹ * stdAddChar (t₀ * k₀) * 𝓕 f k₀ := by
      simp only [g, dft.map_smul, Pi.smul_apply, smul_eq_mul, dft_freqModulate,
        cyclicTranslate_apply, dft_cyclicTranslate, zero_sub, neg_neg, neg_mul, mul_assoc]
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hft₀) (stdAddChar_ne_zero _)) hdftk₀
  have hS_g : (Function.support g).ncard = q := by
    have hsupp : Function.support g =
        Function.support (freqModulate (-k₀) (cyclicTranslate (-t₀) f)) := by
      ext t; simp [g, inv_ne_zero hft₀]
    rw [hsupp, ncard_support_freqModulate, ncard_support_cyclicTranslate, hS_card]
  have hT_g : (Function.support (𝓕 g)).ncard = p := by
    have hsupp : Function.support (𝓕 g) =
        Function.support (cyclicTranslate (-k₀) (𝓕 (cyclicTranslate (-t₀) f))) := by
      ext k
      have h1 : 𝓕 g k = (f t₀)⁻¹ * cyclicTranslate (-k₀) (𝓕 (cyclicTranslate (-t₀) f)) k := by
        simp [g, dft.map_smul, dft_freqModulate]
      simp [Function.mem_support, h1, inv_ne_zero hft₀]
    rw [hsupp, ncard_support_cyclicTranslate, dft_cyclicTranslate_eq_freqModulate,
      ncard_support_freqModulate, hT_card]
  have hg_comb := normalized_extremal_eq_comb p q hg0 hdftg0 hS_g hT_g
  have hf_rec : f = f t₀ • cyclicTranslate t₀ (freqModulate k₀ g) := by
    ext t
    simp only [g, Pi.smul_apply, cyclicTranslate_apply, freqModulate_apply, smul_eq_mul]
    have hphase : stdAddChar (k₀ * (t - t₀)) * stdAddChar (-k₀ * (t - t₀)) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [show t - t₀ - -t₀ = t by abel]
    linear_combination -f t * hphase -
      f t * (stdAddChar (k₀ * (t - t₀)) * stdAddChar (-k₀ * (t - t₀))) *
        (mul_inv_cancel₀ hft₀)
  obtain ⟨n, m, c₁, hc₁, hred⟩ := cyclicTranslate_freqModulate_discreteDiracComb_eq_smul p q t₀ k₀
  refine ⟨n, m, f t₀ * (Real.sqrt q : ℂ) * c₁,
    mul_ne_zero (mul_ne_zero hft₀ (sqrt_natCast_ne_zero q)) hc₁, fun t ↦ ?_⟩
  have hred_t := hred t
  rw [cyclicTranslate_apply, freqModulate_apply, smul_eq_mul] at hred_t
  conv_lhs => rw [hf_rec, hg_comb]
  simp only [Pi.smul_apply, cyclicTranslate_apply, freqModulate_apply, smul_eq_mul]
  linear_combination f t₀ * (Real.sqrt q : ℂ) * hred_t

/-- Full rigidity characterization of Donoho–Stark extremizers on `ZMod L`: a signal
$f \colon \mathbb{Z}/L\mathbb{Z} \to \mathbb{C}$ attains equality in the cyclic Donoho–Stark
uncertainty inequality if and only if it is a non-zero complex scalar multiple of a shifted and
frequency-modulated discrete Dirac comb for some factorization $p \cdot q = L$. -/
theorem isDonohoStarkExtremal_iff_exists_diracComb (f : ZMod L → ℂ) :
    IsDonohoStarkExtremal f ↔
      ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q) (hpq : p * q = L)
        (n : Fin p) (m : Fin q) (c : ℂ),
        c ≠ 0 ∧ ∀ t : ZMod L,
          f t = c * shiftedModulatedDiracComb p q n m ((ringEquivCongr hpq).symm t) := by
  constructor
  · intro hf
    set q : ℕ := (Function.support f).ncard
    set p : ℕ := (Function.support (𝓕 f)).ncard
    have hpq : p * q = L := by rw [mul_comm]; exact hf.2
    have : NeZero p := ⟨fun hp0 ↦ NeZero.ne L (by rw [← hpq, hp0, zero_mul])⟩
    have : NeZero q := ⟨fun hq0 ↦ NeZero.ne L (by rw [← hpq, hq0, mul_zero])⟩
    let f' : ZMod (p * q) → ℂ := f ∘ ringEquivCongr hpq
    have hS' : (Function.support f').ncard = q := support_comp_ringEquivCongr hpq f
    have hT' : (Function.support (𝓕 f')).ncard = p := support_dft_comp_ringEquivCongr hpq f
    obtain ⟨n, m, c, hc, hcomb⟩ := exists_diracComb_of_isDonohoStarkExtremal_mul p q hS' hT'
    refine ⟨p, q, inferInstance, inferInstance, hpq, n, m, c, hc, fun t ↦ ?_⟩
    simpa [f'] using hcomb ((ringEquivCongr hpq).symm t)
  · rintro ⟨p, q, _, _, hpq, n, m, c, hc, hf⟩
    have hcomp : f ∘ ringEquivCongr hpq = c • shiftedModulatedDiracComb p q n m := by
      ext u; simp [hf (ringEquivCongr hpq u)]
    have hf'_ext : IsDonohoStarkExtremal (f ∘ ringEquivCongr hpq) := by
      rw [hcomp, isDonohoStarkExtremal_smul hc]
      exact isDonohoStarkExtremal_shiftedModulatedDiracComb p q n m
    refine ⟨fun h0 ↦ hf'_ext.1 (by ext u; simp [h0]), ?_⟩
    rw [← support_comp_ringEquivCongr hpq f, ← support_dft_comp_ringEquivCongr hpq f,
      hf'_ext.2, hpq]

end DonohoStarkRigidity

/-! ### Concrete Examples and Non-Examples -/

section Examples

/-- Example on `ZMod 4`: `ZMod.zmodFourEvenIndicator` is Donoho–Stark extremal. -/
theorem isDonohoStarkExtremal_zmodFourEvenIndicator :
    IsDonohoStarkExtremal zmodFourEvenIndicator :=
  ⟨zmodFourEvenIndicator_ne_zero, ncard_support_mul_ncard_support_dft_zmodFourEvenIndicator⟩

/-- Non-example on `ZMod 3`: `AddChar.zmodThreeTwoPoint` is not Donoho–Stark extremal. -/
theorem not_isDonohoStarkExtremal_zmodThreeTwoPoint :
    ¬ IsDonohoStarkExtremal AddChar.zmodThreeTwoPoint := by
  intro h
  have hlt := lt_ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint
  have heq := h.2
  omega

/-- Non-example on composite `ZMod 4`: the adjacent two-point indicator
$\delta_0 + \delta_1$ is non-zero with support cardinality $2 \mid 4$, yet fails to be
Donoho–Stark extremal because its Fourier transform vanishes only at frequency $2$. -/
theorem not_isDonohoStarkExtremal_zmodFourAdjacent :
    ¬ IsDonohoStarkExtremal (Pi.single (0 : ZMod 4) (1 : ℂ) + Pi.single 1 1) := by
  set f : ZMod 4 → ℂ := Pi.single (0 : ZMod 4) (1 : ℂ) + Pi.single 1 1
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have hsupp_f : Function.support f = ({0, 1} : Set (ZMod 4)) := by
    ext t
    by_cases h0 : t = 0
    · subst h0; simp [f, h01]
    · by_cases h1 : t = 1
      · subst h1; simp [f, h01.symm]
      · simp [f, h0, h1]
  have hcard_f : (Function.support f).ncard = 2 := by rw [hsupp_f, Set.ncard_pair h01]
  have hdft_val (k : ZMod 4) : 𝓕 f k = 1 + stdAddChar (-k) := by
    rw [dft.map_add, Pi.add_apply, dft_delta, dft_delta, zero_mul, neg_zero,
      AddChar.map_zero_eq_one, one_mul]
  have hhalf : stdAddChar (2 : ZMod 4) = -1 := stdAddChar_half_period (h := 2) rfl
  have hdft_zero_iff (k : ZMod 4) : 𝓕 f k = 0 ↔ k = 2 := by
    rw [hdft_val]
    have hneg2 : -(2 : ZMod 4) = 2 := by decide
    constructor
    · intro h0
      have heq : stdAddChar (-k) = stdAddChar (2 : ZMod 4) := by
        rw [hhalf]; exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
      have hk := injective_stdAddChar heq
      rw [← hneg2, neg_inj] at hk
      exact hk
    · intro hk
      rw [hk, hneg2, hhalf]; ring
  have hsupp_dft : Function.support (𝓕 f) = ({2} : Set (ZMod 4))ᶜ := by
    ext k; simp [Function.mem_support, hdft_zero_iff]
  have hcard_dft : (Function.support (𝓕 f)).ncard = 3 := by
    have hadd := Set.ncard_add_ncard_compl ({2} : Set (ZMod 4))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, ZMod.card] at hadd
    rw [hsupp_dft]; omega
  intro h
  have heq := h.2
  rw [hcard_f, hcard_dft] at heq
  omega

end Examples

end ZMod
