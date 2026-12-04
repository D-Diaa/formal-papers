module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.CyclicIdempotent
public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent

import PaperLib.Analysis.HarmonicIdempotentConcentration.GreenKonyagin
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Convolution-Idempotent Characterizations and Green–Konyagin / Littlewood Corollaries

Characterizations of convolution idempotents on `ZMod q` and `AddCircle T`,
together with corollaries of `ZMod.greenKonyagin_polylog_bound` and
`AddCircle.mcGeheePignoSmith_l1_lower_bound`.

## Main declarations

- `ZMod.cyclicIdempotent_injective`, `ZMod.cyclicIdempotent_conv_eq_inter`,
  `ZMod.conv_self_eq_iff_exists_cyclicIdempotent`, `ZMod.im_dft_eq_zero_of_conj_neg`:
  cyclic convolution-idempotent characterizations and $\ell^1$ identities.
- `AddCircle.trigIdempotent_injective`, `AddCircle.taylorIdempotent_injective`,
  `AddCircle.trigIdempotent_conv_eq_inter`,
  `AddCircle.isIdempotentTrigPoly_iff_continuous_fourierCoeff`:
  torus convolution-idempotent characterizations.
- `ZMod.greenKonyagin_polylog_bound_of_lower_bound`,
  `ZMod.polylog_le_sum_norm_of_one_le_norm_dft`, `ZMod.exists_dft_lt_of_conj_neg`,
  `ZMod.cyclicIdempotent_l1_lower_bound`, `ZMod.cyclic_lp_conc_le_log_rpow_of_le_one`:
  corollaries of `ZMod.greenKonyagin_polylog_bound`.
- `AddCircle.mcGeheePignoSmith_l1_lower_bound_addCircle`,
  `AddCircle.littlewood_l1_norm_of_lower_bound`,
  `AddCircle.littlewood_l1_norm_of_isIdempotentTrigPoly`,
  `AddCircle.littlewood_lp_norm_trigIdempotent`:
  corollaries of `AddCircle.mcGeheePignoSmith_l1_lower_bound`.
-/

public section

namespace ZMod

section IdempotentCharacterizations

private lemma dft_conv {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (ξ : ZMod q) :
    ZMod.dft (fun x ↦ (q : ℂ)⁻¹ * ∑ y : ZMod q, f y * g (x - y)) ξ =
      (q : ℂ)⁻¹ * (ZMod.dft f ξ * ZMod.dft g ξ) := by
  rw [ZMod.dft_apply]
  have hpull : (∑ x : ZMod q, ZMod.stdAddChar (-(x * ξ)) •
      ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y * g (x - y))) =
      (q : ℂ)⁻¹ * ∑ x : ZMod q, ∑ y : ZMod q,
        ZMod.stdAddChar (-(x * ξ)) * (f y * g (x - y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [smul_eq_mul, ← mul_assoc, mul_comm (ZMod.stdAddChar _) ((q : ℂ)⁻¹), mul_assoc,
        Finset.mul_sum]
  rw [hpull]
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod q,
      (∑ x : ZMod q, ZMod.stdAddChar (-(x * ξ)) * (f y * g (x - y))) =
        (ZMod.stdAddChar (-(y * ξ)) * f y) * ZMod.dft g ξ := fun y ↦ by
    rw [ZMod.dft_apply, Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.addRight y) (fun z : ZMod q ↦
      ZMod.stdAddChar (-(z * ξ)) * (f y * g (z - y)))).symm.trans ?_
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change ZMod.stdAddChar (-((z + y) * ξ)) * (f y * g (z + y - y)) =
      ZMod.stdAddChar (-(y * ξ)) * f y * (ZMod.stdAddChar (-(z * ξ)) • g z)
    rw [add_sub_cancel_right, smul_eq_mul]
    have hch : ZMod.stdAddChar (-((z + y) * ξ)) =
        ZMod.stdAddChar (-(y * ξ)) * ZMod.stdAddChar (-(z * ξ)) := by
      rw [← ZMod.stdAddChar.map_add_eq_mul]; congr 1; ring
    rw [hch]; ring
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y, ← Finset.sum_mul, ZMod.dft_apply]
  congr 1

/-- The cyclic idempotent map $H \mapsto f_H$ on `ZMod q` ($q \neq 0$) is injective. -/
theorem cyclicIdempotent_injective {q : ℕ} [NeZero q] :
    Function.Injective (cyclicIdempotent q) := by
  intro H₁ H₂ h
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext ξ
  have hξ := congr_arg (fun f ↦ ZMod.dft f ξ) h
  simp only [dft_cyclicIdempotent] at hξ
  by_cases h1 : ξ ∈ H₁ <;> by_cases h2 : ξ ∈ H₂
  · exact iff_of_true h1 h2
  · simp only [h1, h2, ↓reduceIte] at hξ
    exact absurd hξ hq
  · simp only [h1, h2, ↓reduceIte] at hξ
    exact absurd hξ.symm hq
  · exact iff_of_false h1 h2

/-- Two cyclic idempotents `ZMod.cyclicIdempotent q H₁` and `ZMod.cyclicIdempotent q H₂` coincide
if and only if $H_1 = H_2$. -/
@[simp]
theorem cyclicIdempotent_eq_iff {q : ℕ} [NeZero q] {H₁ H₂ : Finset (ZMod q)} :
    cyclicIdempotent q H₁ = cyclicIdempotent q H₂ ↔ H₁ = H₂ :=
  cyclicIdempotent_injective.eq_iff

/-- Normalized cyclic convolution of two cyclic idempotents corresponds to intersecting their
frequency sets: $(f_{H_1} *_q f_{H_2})(x) = f_{H_1 \cap H_2}(x)$. -/
theorem cyclicIdempotent_conv_eq_inter {q : ℕ} [NeZero q] (H₁ H₂ : Finset (ZMod q)) (x : ZMod q) :
    (q : ℂ)⁻¹ * ∑ y : ZMod q, cyclicIdempotent q H₁ y * cyclicIdempotent q H₂ (x - y) =
      cyclicIdempotent q (H₁ ∩ H₂) x := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfn : (fun z : ZMod q ↦
      (q : ℂ)⁻¹ * ∑ y : ZMod q, cyclicIdempotent q H₁ y * cyclicIdempotent q H₂ (z - y)) =
      cyclicIdempotent q (H₁ ∩ H₂) := by
    refine ZMod.dft.injective (funext fun ξ ↦ ?_)
    rw [dft_conv, dft_cyclicIdempotent, dft_cyclicIdempotent, dft_cyclicIdempotent]
    by_cases h1 : ξ ∈ H₁ <;> by_cases h2 : ξ ∈ H₂
    · simp only [h1, h2, Finset.mem_inter, and_self, ↓reduceIte]
      rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    all_goals simp [h1, h2]
  exact congr_fun hfn x

/-- Every `ZMod.cyclicIdempotent` is idempotent under normalized cyclic convolution:
$(f_H *_q f_H)(x) = f_H(x)$. -/
theorem cyclicIdempotent_conv_self {q : ℕ} [NeZero q] (H : Finset (ZMod q)) (x : ZMod q) :
    (q : ℂ)⁻¹ * ∑ y : ZMod q, cyclicIdempotent q H y * cyclicIdempotent q H (x - y) =
      cyclicIdempotent q H x := by
  simpa only [Finset.inter_self] using cyclicIdempotent_conv_eq_inter H H x

/-- **Characterization of cyclic convolution idempotents**: a function
$f : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ ($q \neq 0$) satisfies $f *_q f = f$ if and only if
$f = f_H$ for some frequency subset $H \subseteq \mathbb{Z}/q\mathbb{Z}$. -/
theorem conv_self_eq_iff_exists_cyclicIdempotent {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∀ x : ZMod q, (q : ℂ)⁻¹ * ∑ y : ZMod q, f y * f (x - y) = f x) ↔
      ∃ H : Finset (ZMod q), f = cyclicIdempotent q H := by
  refine ⟨fun hconv ↦ ?_, fun ⟨H, hH⟩ x ↦ hH ▸ cyclicIdempotent_conv_self H x⟩
  classical
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let H : Finset (ZMod q) := Finset.univ.filter fun ξ ↦ ZMod.dft f ξ = (q : ℂ)
  refine ⟨H, ZMod.dft.injective (funext fun ξ ↦ ?_)⟩
  have hdft_eq : (q : ℂ)⁻¹ * (ZMod.dft f ξ * ZMod.dft f ξ) = ZMod.dft f ξ := by
    have h := congr_arg (fun g ↦ ZMod.dft g ξ) (funext hconv)
    rwa [dft_conv] at h
  have hmul : ZMod.dft f ξ * (ZMod.dft f ξ - (q : ℂ)) = 0 := by
    have h1 := congr_arg ((q : ℂ) * ·) hdft_eq
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul] at h1
    linear_combination h1
  rw [dft_cyclicIdempotent]
  rcases mul_eq_zero.mp hmul with h0 | hsub
  · have hmem : ξ ∉ H := by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, h0]
      exact hq.symm
    simp [h0, hmem]
  · simp [H, sub_eq_zero.mp hsub]

/-- Hermitian symmetry $g(-x) = \overline{g(x)}$ on `ZMod q` ($q \neq 0$) forces `ZMod.dft g` to
be real-valued everywhere. -/
theorem im_dft_eq_zero_of_conj_neg {q : ℕ} [NeZero q] {g : ZMod q → ℂ}
    (hg : ∀ x : ZMod q, g (-x) = starRingEnd ℂ (g x)) (ξ : ZMod q) :
    (ZMod.dft g ξ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [ZMod.dft_apply, map_sum]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.neg (ZMod q)) (fun x : ZMod q ↦ ZMod.stdAddChar (-(x * ξ)) • g x))
  have hch : starRingEnd ℂ (ZMod.stdAddChar (-(x * ξ))) = ZMod.stdAddChar (-((-x) * ξ)) := by
    rw [neg_mul, neg_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Equiv.neg_apply, smul_eq_mul, smul_eq_mul, map_mul, hch, hg x]

/-- Elementary $\ell^1$ cardinality lower bound for `ZMod.cyclicIdempotent`:
$|H| \le \sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|f_H(x)\|$. -/
theorem card_le_sum_norm_cyclicIdempotent (q : ℕ) [NeZero q] (H : Finset (ZMod q)) :
    (H.card : ℝ) ≤ ∑ x : ZMod q, ‖cyclicIdempotent q H x‖ := by
  have h0 := Finset.single_le_sum (fun x _ ↦ norm_nonneg (cyclicIdempotent q H x))
    (Finset.mem_univ (0 : ZMod q))
  rwa [cyclicIdempotent_zero, Complex.norm_natCast] at h0

/-- Exact $\ell^1$ norm of the full-spectrum cyclic idempotent:
$\sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|f_{\mathbb{Z}/q\mathbb{Z}}(x)\| = q$. -/
theorem sum_norm_cyclicIdempotent_univ (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, ‖cyclicIdempotent q Finset.univ x‖) = (q : ℝ) := by
  simp_rw [cyclicIdempotent_univ]
  have hterm : ∀ x : ZMod q, ‖if x = 0 then (q : ℂ) else 0‖ = if x = 0 then (q : ℝ) else 0 :=
    fun x ↦ by split_ifs <;> simp
  simp [hterm]

end IdempotentCharacterizations

end ZMod

namespace AddCircle

open MeasureTheory

section IdempotentCharacterizations

/-- The idempotent trigonometric polynomial map $S \mapsto P_S$ on `AddCircle T` ($T > 0$) is
injective. -/
theorem trigIdempotent_injective {T : ℝ} [Fact (0 < T)] :
    Function.Injective (trigIdempotent (T := T)) := by
  intro S₁ S₂ h
  ext n
  have hn := congr_arg (fun f ↦ fourierCoeff f n) h
  simp only [fourierCoeff_trigIdempotent] at hn
  by_cases h1 : n ∈ S₁ <;> by_cases h2 : n ∈ S₂ <;> simp_all

/-- Two idempotent trigonometric polynomials `AddCircle.trigIdempotent S₁` and
`AddCircle.trigIdempotent S₂` on `AddCircle T` ($T > 0$) coincide if and only if $S_1 = S_2$. -/
@[simp]
theorem trigIdempotent_eq_iff {T : ℝ} [Fact (0 < T)] {S₁ S₂ : Finset ℤ} :
    trigIdempotent (T := T) S₁ = trigIdempotent (T := T) S₂ ↔ S₁ = S₂ :=
  trigIdempotent_injective.eq_iff

/-- The one-sided Taylor idempotent map $H \mapsto T_H$ on `UnitAddCircle` is injective. -/
theorem taylorIdempotent_injective : Function.Injective taylorIdempotent := by
  intro H₁ H₂ h
  ext n
  have hn := congr_arg (fun f ↦ fourierCoeff f (n : ℤ)) h
  simp only [fourierCoeff_taylorIdempotent_natCast] at hn
  by_cases h1 : n ∈ H₁ <;> by_cases h2 : n ∈ H₂ <;> simp_all

/-- Two Taylor idempotents `AddCircle.taylorIdempotent H₁` and `AddCircle.taylorIdempotent H₂` on
`UnitAddCircle` coincide if and only if $H_1 = H_2$. -/
@[simp]
theorem taylorIdempotent_eq_iff {H₁ H₂ : Finset ℕ} :
    taylorIdempotent H₁ = taylorIdempotent H₂ ↔ H₁ = H₂ :=
  taylorIdempotent_injective.eq_iff

/-- Circle convolution of two idempotent trigonometric polynomials corresponds to intersecting their
frequency supports: $(P_{S_1} * P_{S_2})(x) = P_{S_1 \cap S_2}(x)$. -/
theorem trigIdempotent_conv_eq_inter {T : ℝ} [Fact (0 < T)] (S₁ S₂ : Finset ℤ) (x : AddCircle T) :
    (∫ y : AddCircle T, trigIdempotent S₁ y * trigIdempotent S₂ (x - y) ∂haarAddCircle) =
      trigIdempotent (S₁ ∩ S₂) x := by
  have hrew : (fun y : AddCircle T ↦ trigIdempotent S₁ y * trigIdempotent S₂ (x - y)) =
      fun y ↦ ∑ m ∈ S₂, fourier m x * (fourier (-m) y • trigIdempotent S₁ y) := by
    ext y
    rw [trigIdempotent_apply S₂ (x - y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfm : fourier m (x - y) = fourier m x * fourier (-m) y := by
      rw [fourier_apply, fourier_apply, fourier_apply, sub_eq_add_neg, smul_add, smul_neg,
        ← neg_smul, toCircle_add, Circle.coe_mul]
    rw [hfm, smul_eq_mul]; ring
  rw [hrew, integral_finsetSum]
  · have hterm : ∀ m ∈ S₂,
        (∫ y : AddCircle T, fourier m x * (fourier (-m) y • trigIdempotent S₁ y) ∂haarAddCircle) =
          if m ∈ S₁ then fourier m x else 0 := fun m _ ↦ by
      rw [integral_const_mul]
      change fourier m x * fourierCoeff (trigIdempotent S₁) m = _
      rw [fourierCoeff_trigIdempotent]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_comm, trigIdempotent_apply]
  · intro m _
    exact ((continuous_const.mul ((fourier (-m)).continuous.smul
      (continuous_trigIdempotent S₁)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-- Every `AddCircle.trigIdempotent` is idempotent under Haar circle convolution:
$(P_S * P_S)(x) = P_S(x)$. -/
theorem trigIdempotent_conv_self {T : ℝ} [Fact (0 < T)] (S : Finset ℤ) (x : AddCircle T) :
    (∫ y : AddCircle T, trigIdempotent S y * trigIdempotent S (x - y) ∂haarAddCircle) =
      trigIdempotent S x := by
  simpa only [Finset.inter_self] using trigIdempotent_conv_eq_inter S S x

/-- **Characterization of idempotent trigonometric polynomials on `AddCircle T`** ($T > 0$): a
function $f : \mathrm{AddCircle}\,T \to \mathbb{C}$ satisfies `AddCircle.IsIdempotentTrigPoly f`
if and only if $f$ is continuous, has finitely many nonzero Fourier coefficients, and satisfies
$\widehat{f}(n) \in \{0, 1\}$ for every $n \in \mathbb{Z}$. -/
theorem isIdempotentTrigPoly_iff_continuous_fourierCoeff {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) :
    IsIdempotentTrigPoly f ↔
      Continuous f ∧ {n : ℤ | fourierCoeff f n ≠ 0}.Finite ∧
        ∀ n : ℤ, fourierCoeff f n = 0 ∨ fourierCoeff f n = 1 := by
  rw [isIdempotentTrigPoly_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, rfl⟩
    refine ⟨continuous_trigIdempotent S, ?_, fun n ↦ ?_⟩
    · refine S.finite_toSet.subset fun n hn ↦ Finset.mem_coe.mpr ?_
      simp only [Set.mem_ofPred_eq, fourierCoeff_trigIdempotent] at hn
      by_contra hnot
      simp [hnot] at hn
    · rw [fourierCoeff_trigIdempotent]
      split_ifs <;> simp
  · rintro ⟨hf_cont, hfin, h01⟩
    let S : Finset ℤ := hfin.toFinset
    refine ⟨S, ?_⟩
    have hcoeff : ∀ n : ℤ, fourierCoeff f n = fourierCoeff (trigIdempotent (T := T) S) n :=
      fun n ↦ by
        rw [fourierCoeff_trigIdempotent]
        by_cases hn : n ∈ S
        · have hne : fourierCoeff f n ≠ 0 := by simpa [S] using hn
          simp [hn, (h01 n).resolve_left hne]
        · have hzero : fourierCoeff f n = 0 := by simpa [S] using hn
          simp [hn, hzero]
    have hf_int : Integrable f haarAddCircle :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae : f =ᵐ[haarAddCircle] trigIdempotent S :=
      hf_int.ae_eq_of_forall_fourierCoeff_eq (integrable_trigIdempotent S) hcoeff
    exact (Continuous.ae_eq_iff_eq haarAddCircle hf_cont (continuous_trigIdempotent S)).mp hae

end IdempotentCharacterizations

end AddCircle

namespace ZMod

section GreenKonyaginCorollaries

private lemma sum_norm_invDFT_const_mul {q : ℕ} [NeZero q] {r : ℝ} (hr : 0 ≤ r)
    (ψ : ZMod q → ℝ) :
    (∑ x : ZMod q,
      ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, ((r * ψ η : ℝ) : ℂ) * ZMod.stdAddChar (η * x)‖) =
      r * ∑ x : ZMod q,
        ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsum : (∑ η : ZMod q, ((r * ψ η : ℝ) : ℂ) * ZMod.stdAddChar (η * x)) =
      (r : ℂ) * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ by push_cast; ring
  rw [hsum, ← mul_assoc, mul_comm ((q : ℂ)⁻¹) (r : ℂ), mul_assoc, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr]

private lemma exists_unit_shift_eq_one {q : ℕ} [Fact q.Prime] (H : Finset (ZMod q))
    {a : ZMod q} (ha : a ≠ 0) :
    ∃ H' : Finset (ZMod q),
      H'.card = H.card ∧
      cyclicIdempotent q H' 1 = cyclicIdempotent q H a ∧
      ∀ p : ℝ, (∑ k : ZMod q, ‖cyclicIdempotent q H' k‖ ^ p) =
        ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p := by
  let u : (ZMod q)ˣ := (Units.mk0 a ha)⁻¹
  have hu_inv : (↑u⁻¹ : ZMod q) = a := by simp [u]
  refine ⟨H.map ⟨fun h ↦ (↑u⁻¹ : ZMod q) * h, fun x y hxy ↦ ?_⟩,
    Finset.card_map _, ?_, fun p ↦ sum_norm_rpow_cyclicIdempotent_mul_unit H u p⟩
  · have h := congr_arg (fun z : ZMod q ↦ (u : ZMod q) * z) hxy
    dsimp only at h
    rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h
  · rw [cyclicIdempotent_mul_unit_eval H u 1, hu_inv, mul_one]

/-- **Rescaled Green–Konyagin polylogarithmic lower bound**: for every $\alpha < 1/3$, there exist
$C > 0$ and $Q_0 \ge 3$ such that for every prime $q \ge Q_0$, every real $c \ge 0$, and every
real-valued mean-zero $\psi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$ with $|\psi(\xi)| \ge c$
everywhere, the normalized inverse DFT of $\psi$ has $\ell^1$ norm at least
$C c (\log q)^\alpha$. -/
theorem greenKonyagin_polylog_bound_of_lower_bound {α : ℝ} (hα : α < 1 / 3) :
    ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ {c : ℝ}, 0 ≤ c →
          ∀ ψ : ZMod q → ℝ,
            (∑ ξ : ZMod q, ψ ξ) = 0 →
            (∀ ξ : ZMod q, c ≤ |ψ ξ|) →
            C * c * (Real.log (q : ℝ)) ^ α ≤
              ∑ x : ZMod q,
                ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  obtain ⟨C, hC, Q₀, hQ₀, hGK⟩ := greenKonyagin_polylog_bound hα
  refine ⟨C, hC, Q₀, hQ₀, fun q _ hq c hc ψ hmean hge ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [mul_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  · let ψ' : ZMod q → ℝ := fun ξ ↦ c⁻¹ * ψ ξ
    have hmean' : (∑ ξ : ZMod q, ψ' ξ) = 0 := by
      simp only [ψ', ← Finset.mul_sum, hmean, mul_zero]
    have hge1 : ∀ ξ : ZMod q, 1 ≤ |ψ' ξ| := fun ξ ↦ by
      dsimp only [ψ']
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      exact (le_inv_mul_iff₀ hc_pos).mpr (by simpa using hge ξ)
    have hlow := hGK q hq ψ' hmean' hge1
    rw [sum_norm_invDFT_const_mul (inv_pos.mpr hc_pos).le ψ] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hc_pos.le
    rw [mul_inv_cancel_left₀ hc_pos.ne'] at hmul
    have hring : C * c * (Real.log (q : ℝ)) ^ α = c * (C * (Real.log (q : ℝ)) ^ α) := by ring
    rwa [hring]

/-- **DFT-dual Green–Konyagin polylogarithmic lower bound**: for every $\alpha < 1/3$, there exist
$C > 0$ and $Q_0 \ge 3$ such that for every prime $q \ge Q_0$ and every
$g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ with $g(0) = 0$, real-valued `ZMod.dft`, and
$\|\widehat{g}(\xi)\| \ge 1$ everywhere, $\sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|g(x)\| \ge
C (\log q)^\alpha$. -/
theorem polylog_le_sum_norm_of_one_le_norm_dft {α : ℝ} (hα : α < 1 / 3) :
    ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ g : ZMod q → ℂ,
          g 0 = 0 →
          (∀ ξ : ZMod q, (ZMod.dft g ξ).im = 0) →
          (∀ ξ : ZMod q, 1 ≤ ‖ZMod.dft g ξ‖) →
          C * (Real.log (q : ℝ)) ^ α ≤ ∑ x : ZMod q, ‖g x‖ := by
  obtain ⟨C, hC, Q₀, hQ₀, hGK⟩ := greenKonyagin_polylog_bound hα
  refine ⟨C, hC, Q₀, hQ₀, fun q _ hq g hg0 hreal hge1 ↦ ?_⟩
  let ψ : ZMod q → ℝ := fun ξ ↦ (ZMod.dft g ξ).re
  have hdft_eq : ∀ ξ : ZMod q, ZMod.dft g ξ = (ψ ξ : ℂ) := fun ξ ↦
    Complex.ext rfl ((hreal ξ).trans (Complex.ofReal_im _).symm)
  have hinv_eq : ∀ x : ZMod q,
      (q : ℂ)⁻¹ * (∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)) = g x := fun x ↦ by
    have hinvx := congr_fun (ZMod.dft.symm_apply_apply g) x
    rw [ZMod.invDFT_apply, smul_eq_mul] at hinvx
    rw [← hinvx]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ by rw [hdft_eq η, smul_eq_mul, mul_comm]
  have hmean : (∑ ξ : ZMod q, ψ ξ) = 0 := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have h0 := hinv_eq 0
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, hg0] at h0
    have hsumC : (∑ ξ : ZMod q, (ψ ξ : ℂ)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hq_ne)
    exact Complex.ofReal_injective (by rw [Complex.ofReal_sum, Complex.ofReal_zero]; exact hsumC)
  have habs : ∀ ξ : ZMod q, 1 ≤ |ψ ξ| := fun ξ ↦ by
    have h := hge1 ξ
    rwa [hdft_eq ξ, Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [hinv_eq] using hGK q hq ψ hmean habs

/-- **Small-DFT corollary for conjugate-symmetric functions on prime `ZMod q`**: for every
$M > 0$ and $\varepsilon > 0$, there exists $Q_0 \in \mathbb{N}$ such that for every prime
$q \ge Q_0$ and every $g : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ satisfying $g(0) = 0$,
$g(-x) = \overline{g(x)}$ for all $x$, and $\sum_x \|g(x)\| \le M$, there exists
$\xi \in \mathbb{Z}/q\mathbb{Z}$ with $\|\widehat{g}(\xi)\| < \varepsilon$. -/
theorem exists_dft_lt_of_conj_neg {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ g : ZMod q → ℂ,
        g 0 = 0 →
        (∀ x : ZMod q, g (-x) = starRingEnd ℂ (g x)) →
        (∑ x : ZMod q, ‖g x‖) ≤ M →
        ∃ ξ : ZMod q, ‖ZMod.dft g ξ‖ < ε := by
  obtain ⟨Q₀, hQ₀⟩ := exists_dft_lt_of_l1_le hM hε
  exact ⟨Q₀, fun q _ hq g hg0 hconj hsum ↦
    hQ₀ q hq g hg0 (im_dft_eq_zero_of_conj_neg hconj) hsum⟩

/-- **Cyclic idempotent $\ell^1$ polylogarithmic lower bound for half-size supports**: for every
$\alpha < 1/3$, there exist $C > 0$ and $Q_0 \ge 3$ such that for every prime $q \ge Q_0$ and
every $H \subseteq \mathbb{Z}/q\mathbb{Z}$ with $1 \le |H| \le q / 2$,
$(C (\log q)^\alpha + 1) |H| \le \sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|f_H(x)\|$. -/
theorem cyclicIdempotent_l1_lower_bound_of_card_le_half {α : ℝ} (hα : α < 1 / 3) :
    ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ H : Finset (ZMod q),
          1 ≤ H.card →
          H.card ≤ q / 2 →
          (C * (Real.log (q : ℝ)) ^ α + 1) * (H.card : ℝ) ≤
            ∑ x : ZMod q, ‖cyclicIdempotent q H x‖ := by
  obtain ⟨C, hC, Q₀, hQ₀, hGK⟩ := greenKonyagin_polylog_bound hα
  refine ⟨C, hC, Q₀, hQ₀, fun q _ hq H h1 hle ↦ ?_⟩
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  have hlow := hGK q hq (gkSpectrum q H) (sum_gkSpectrum hH) (one_le_abs_gkSpectrum h1 hle)
  simp_rw [invDFT_gkSpectrum_eq_gkTestFun hH] at hlow
  rw [sum_norm_gkTestFun hH] at hlow
  have hcard_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hstep : C * (Real.log (q : ℝ)) ^ α + 1 ≤
      ((H.card : ℝ))⁻¹ * ∑ x : ZMod q, ‖cyclicIdempotent q H x‖ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hstep hcard_pos.le
  rwa [mul_comm (((H.card : ℝ))⁻¹), mul_assoc, inv_mul_cancel₀ hcard_pos.ne', mul_one] at hmul

/-- **Cyclic idempotent $\ell^1$ polylogarithmic lower bound for arbitrary supports**: for every
$\alpha < 1/3$, there exist $C > 0$ and $Q_0 \ge 3$ such that for every prime $q \ge Q_0$ and
every $H \subseteq \mathbb{Z}/q\mathbb{Z}$,
$C (\log q)^\alpha \min(|H|, q - |H|) \le \sum_{x \in \mathbb{Z}/q\mathbb{Z}} \|f_H(x)\|$. -/
theorem cyclicIdempotent_l1_lower_bound {α : ℝ} (hα : α < 1 / 3) :
    ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ H : Finset (ZMod q),
          C * (Real.log (q : ℝ)) ^ α * ((min H.card (q - H.card) : ℕ) : ℝ) ≤
            ∑ x : ZMod q, ‖cyclicIdempotent q H x‖ := by
  obtain ⟨C, hC, Q₀, hQ₀, hhalf⟩ := cyclicIdempotent_l1_lower_bound_of_card_le_half hα
  refine ⟨C, hC, Q₀, hQ₀, fun q _ hq H ↦ ?_⟩
  by_cases h0 : H.card = 0
  · simp [h0, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
  · by_cases hq_card : H.card = q
    · simp [hq_card, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
    · have hlt_q : H.card < q := lt_of_le_of_ne
        (by simpa [ZMod.card] using Finset.card_le_univ H) hq_card
      by_cases hle : H.card ≤ q / 2
      · rw [min_eq_left (by omega)]
        have hb := hhalf q hq H (by omega) hle
        have hnn : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
        linarith
      · have hc_card : Hᶜ.card = q - H.card := by rw [Finset.card_compl, ZMod.card]
        rw [min_eq_right (by omega), ← hc_card]
        have hb := hhalf q hq Hᶜ (by omega) (by omega)
        have hsum_le : (∑ x : ZMod q, ‖cyclicIdempotent q Hᶜ x‖) ≤
            ∑ x : ZMod q, ‖cyclicIdempotent q H x‖ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
            Finset.sum_congr rfl fun x hx ↦
              norm_cyclicIdempotent_compl_of_ne_zero H (Finset.ne_of_mem_erase hx),
            cyclicIdempotent_compl_zero, cyclicIdempotent_zero,
            Complex.norm_natCast, Complex.norm_natCast]
          have hle_cast : ((q - H.card : ℕ) : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega)
          linarith
        have hnn : (0 : ℝ) ≤ (Hᶜ.card : ℝ) := Nat.cast_nonneg _
        linarith

/-- **Prime-threshold decay of cyclic $\ell^1$ idempotent concentration at any nonzero residue**:
for every $\gamma > 0$, there exists $Q_0 \in \mathbb{N}$ such that for every prime $q \ge Q_0$,
every nonempty $H \subseteq \mathbb{Z}/q\mathbb{Z}$, and every nonzero
$a \in \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(a)\| < \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$. -/
theorem exists_prime_threshold_l1_conc_of_ne_zero {γ : ℝ} (hγ : 0 < γ) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ (H : Finset (ZMod q)), H.Nonempty →
        ∀ a : ZMod q, a ≠ 0 →
          2 * ‖cyclicIdempotent q H a‖ <
            γ * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by
  obtain ⟨Q₀, hQ₀⟩ := exists_prime_threshold_l1_conc hγ
  refine ⟨Q₀, fun q _ hq H hH a ha ↦ ?_⟩
  obtain ⟨H', hcard, hval, hsum⟩ := exists_unit_shift_eq_one H ha
  have hlt := hQ₀ q hq H' (Finset.card_pos.mp (hcard ▸ hH.card_pos))
  have hsum1 : (∑ k : ZMod q, ‖cyclicIdempotent q H' k‖) =
      ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by simpa only [Real.rpow_one] using hsum 1
  rwa [hval, hsum1] at hlt

/-- **Prime-threshold decay of cyclic $\ell^p$ idempotent concentration for $0 < p \le 1$ at any
nonzero residue**: for every $0 < p \le 1$ and $\gamma > 0$, there exists $Q_0 \in \mathbb{N}$
such that for every prime $q \ge Q_0$, every nonempty $H \subseteq \mathbb{Z}/q\mathbb{Z}$, and
every nonzero $a \in \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(a)\|^p < \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$. -/
theorem exists_prime_threshold_lp_conc_of_le_one_of_ne_zero {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 0 < γ) :
    ∃ Q₀ : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
      ∀ (H : Finset (ZMod q)), H.Nonempty →
        ∀ a : ZMod q, a ≠ 0 →
          2 * ‖cyclicIdempotent q H a‖ ^ p <
            γ * ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p := by
  obtain ⟨Q₀, hQ₀⟩ := exists_prime_threshold_lp_conc_of_le_one hp0 hp1 hγ
  refine ⟨Q₀, fun q _ hq H hH a ha ↦ ?_⟩
  obtain ⟨H', hcard, hval, hsum⟩ := exists_unit_shift_eq_one H ha
  have hlt := hQ₀ q hq H' (Finset.card_pos.mp (hcard ▸ hH.card_pos))
  rwa [hval, hsum p] at hlt

/-- **Failure of prime-uniform $\ell^p$ concentration at any nonzero residue for $0 < p \le 1$**:
no constant $\gamma > 0$ allows, for every prime $q$, some nonempty
$H \subseteq \mathbb{Z}/q\mathbb{Z}$ and some nonzero $a \in \mathbb{Z}/q\mathbb{Z}$ satisfying
$2 \|f_H(a)\|^p \ge \gamma \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$. -/
theorem not_uniform_lp_conc_of_le_one_exists_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ ∃ γ > 0, ∀ (q : ℕ) [Fact q.Prime],
        ∃ H : Finset (ZMod q), H.Nonempty ∧
          ∃ a : ZMod q, a ≠ 0 ∧
            γ * (∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p) ≤
              2 * ‖cyclicIdempotent q H a‖ ^ p := by
  rintro ⟨γ, hγ, hunif⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_prime_threshold_lp_conc_of_le_one_of_ne_zero hp0 hp1 hγ
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Q₀
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨H, hH, a, ha, hconc⟩ := hunif q
  have hlt := hQ₀ q hq_ge H hH a ha
  linarith

/-- **Quantitative polylogarithmic upper bound on cyclic $\ell^1$ concentration at any nonzero
residue**: for every $\alpha < 1/3$, there exist $K > 0$ and $Q_0 \ge 3$ such that for every
prime $q \ge Q_0$, every $H \subseteq \mathbb{Z}/q\mathbb{Z}$, and every nonzero
$a \in \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(a)\| \le K (\log q)^{-\alpha} \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|$. -/
theorem cyclic_l1_conc_le_log_rpow_of_ne_zero {α : ℝ} (hα : α < 1 / 3) :
    ∃ K > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ (H : Finset (ZMod q)) (a : ZMod q), a ≠ 0 →
          2 * ‖cyclicIdempotent q H a‖ ≤
            K * (Real.log (q : ℝ)) ^ (-α) *
              ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by
  obtain ⟨K, hK, Q₀, hQ₀, hbound⟩ := cyclic_l1_conc_le_log_rpow hα
  refine ⟨K, hK, Q₀, hQ₀, fun q _ hq H a ha ↦ ?_⟩
  obtain ⟨H', _, hval, hsum⟩ := exists_unit_shift_eq_one H ha
  have hb := hbound q hq H'
  have hsum1 : (∑ k : ZMod q, ‖cyclicIdempotent q H' k‖) =
      ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ := by simpa only [Real.rpow_one] using hsum 1
  rwa [hval, hsum1] at hb

/-- **Quantitative polylogarithmic upper bound on cyclic $\ell^p$ concentration for $0 < p \le 1$
at any nonzero residue**: for every $0 < p \le 1$ and $\alpha < 1/3$, there exist $K > 0$ and
$Q_0 \ge 3$ such that for every prime $q \ge Q_0$, every $H \subseteq \mathbb{Z}/q\mathbb{Z}$,
and every nonzero $a \in \mathbb{Z}/q\mathbb{Z}$,
$2 \|f_H(a)\|^p \le K (\log q)^{-\alpha p} \sum_{k \in \mathbb{Z}/q\mathbb{Z}} \|f_H(k)\|^p$. -/
theorem cyclic_lp_conc_le_log_rpow_of_le_one {p α : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα : α < 1 / 3) :
    ∃ K > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ (H : Finset (ZMod q)) (a : ZMod q), a ≠ 0 →
          2 * ‖cyclicIdempotent q H a‖ ^ p ≤
            K * (Real.log (q : ℝ)) ^ (-(α * p)) *
              ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p := by
  obtain ⟨K₁, hK₁, Q₀, hQ₀, hbound⟩ := cyclic_l1_conc_le_log_rpow_of_ne_zero hα
  let K : ℝ := 2 * (K₁ / 2) ^ p
  have hK : 0 < K := mul_pos zero_lt_two (Real.rpow_pos_of_pos (half_pos hK₁) p)
  refine ⟨K, hK, Q₀, hQ₀, fun q _ hq H a ha ↦ ?_⟩
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  by_cases hfa : ‖cyclicIdempotent q H a‖ = 0
  · rw [hfa, Real.zero_rpow hp0.ne', mul_zero]
    exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hlog_pos.le _))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  · have hfa_pos : 0 < ‖cyclicIdempotent q H a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfa)
    set Sp : ℝ := ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ ^ p
    have hSp_pos : 0 < Sp :=
      Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        ⟨a, Finset.mem_univ a, Real.rpow_pos_of_pos hfa_pos p⟩
    have hS1_pos : 0 < ∑ k : ZMod q, ‖cyclicIdempotent q H k‖ :=
      Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨a, Finset.mem_univ a, hfa_pos⟩
    set γ : ℝ := 2 * ‖cyclicIdempotent q H a‖ ^ p / Sp
    have hγ_pos : 0 < γ := div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hfa_pos p)) hSp_pos
    have hconc : γ * Sp ≤ 2 * ‖cyclicIdempotent q H a‖ ^ p := by
      dsimp only [γ]; rw [div_mul_cancel₀ _ hSp_pos.ne']
    have hle1 : 2 * (γ / 2) ^ (1 / p) ≤ K₁ * (Real.log (q : ℝ)) ^ (-α) :=
      le_of_mul_le_mul_right ((cyclic_conc_one_of_le_one hp0 hp1 hγ_pos H a hconc).trans
        (hbound q hq H a ha)) hS1_pos
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (half_pos hγ_pos).le (1 / p))
      (by linarith : (γ / 2) ^ (1 / p) ≤ (K₁ / 2) * (Real.log (q : ℝ)) ^ (-α)) hp0.le
    rw [← Real.rpow_mul (half_pos hγ_pos).le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (half_pos hK₁).le (Real.rpow_nonneg hlog_pos.le (-α)),
      ← Real.rpow_mul hlog_pos.le, neg_mul] at hpow
    have hfin := mul_le_mul_of_nonneg_right
      (by dsimp only [K]; linarith : γ ≤ K * (Real.log (q : ℝ)) ^ (-(α * p))) hSp_pos.le
    dsimp only [γ] at hfin
    rwa [div_mul_cancel₀ _ hSp_pos.ne'] at hfin

end GreenKonyaginCorollaries

end ZMod

namespace AddCircle

open MeasureTheory

section McGeheePignoSmithCorollaries

private lemma fourier_coe_mul_period {T : ℝ} [Fact (0 < T)] (k : ℤ) (t : ℝ) :
    fourier (T := T) k ((T * t : ℝ) : AddCircle T) = fourier (T := 1) k (t : UnitAddCircle) := by
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : (0 : ℝ) < T).ne'
  rw [fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  field_simp [hTC]

private lemma integral_haarAddCircle_eq_unit {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℝ) (g : UnitAddCircle → ℝ)
    (hfg : ∀ t : ℝ, f ((T * t : ℝ) : AddCircle T) = g (t : UnitAddCircle)) :
    (∫ u : AddCircle T, f u ∂haarAddCircle) = ∫ u : UnitAddCircle, g u := by
  have hTpos : (0 : ℝ) < T := Fact.out
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T (0 : ℝ) f, zero_add]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ f (x : AddCircle T)) (a := (0 : ℝ)) (b := 1) hTpos.ne'
  simp only [mul_zero, mul_one, hfg] at hcomp
  rw [← hcomp]
  simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage (0 : ℝ) g

private lemma integral_le_rpow_integral_of_continuous_nonneg {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ u, 0 ≤ f u)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ u : AddCircle T, f u ∂haarAddCircle) ≤
      (∫ u : AddCircle T, (f u) ^ p ∂haarAddCircle) ^ (1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [Real.rpow_one, div_one, le_rfl]
  · have hp0 : 0 < p := lt_trans zero_lt_one hp1
    have hfp_int : Integrable (fun u : AddCircle T ↦ (f u) ^ p) haarAddCircle :=
      (hf_cont.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hf_int : Integrable f haarAddCircle :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set I : ℝ := ∫ u : AddCircle T, (f u) ^ p ∂haarAddCircle
    have hI_nn : 0 ≤ I := integral_nonneg fun u ↦ Real.rpow_nonneg (hf_nn u) p
    rcases hI_nn.eq_or_lt with hI0 | hI_pos
    · have hae_p := (integral_eq_zero_iff_of_nonneg
        (fun u ↦ Real.rpow_nonneg (hf_nn u) p) hfp_int).mp hI0.symm
      have hae_f : f =ᵐ[haarAddCircle] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_p] with u hu
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf_nn u) (Ne.symm hne)) p).ne' hu
      rw [integral_congr_ae hae_f, integral_zero]
      exact Real.rpow_nonneg hI_nn _
    · set M : ℝ := I ^ (1 / p)
      have hM_pos : 0 < M := Real.rpow_pos_of_pos hI_pos (1 / p)
      have hMp : M ^ p = I := by
        rw [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      let q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp1, ?_⟩
        have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
        dsimp only [q]; field_simp [hp0.ne', hp1']; ring
      have hpt : ∀ u : AddCircle T, f u / M ≤ (f u) ^ p / (I * p) + 1 / q := fun u ↦ by
        have hy := Real.young_inequality_of_nonneg (div_nonneg (hf_nn u) hM_pos.le) zero_le_one hpq
        rwa [mul_one, Real.one_rpow, Real.div_rpow (hf_nn u) hM_pos.le p, hMp, div_div] at hy
      have hint_le := integral_mono (hf_int.div_const M)
        ((hfp_int.div_const (I * p)).add (integrable_const (1 / q))) hpt
      simp only [Pi.add_apply] at hint_le
      rw [integral_div, integral_add (hfp_int.div_const (I * p)) (integrable_const (1 / q)),
        integral_div, integral_const, smul_eq_mul] at hint_le
      have hvol : haarAddCircle.real (Set.univ : Set (AddCircle T)) = 1 := by simp [Measure.real]
      have hI_div : I / (I * p) = 1 / p := by field_simp [hI_pos.ne', hp0.ne']
      rw [hvol, one_mul, hI_div, one_div, one_div, hpq.inv_add_inv_eq_one] at hint_le
      exact (div_le_one hM_pos).mp hint_le

/-- **McGehee–Pigno–Smith / Konyagin $L^1$ lower bound on general-period `AddCircle T`**:
there exists a period-independent constant $C > 0$ such that for every $T > 0$, $N \in \mathbb{N}$,
strictly increasing $n : \mathrm{Fin}\,N \to \mathbb{Z}$, and $c : \mathrm{Fin}\,N \to \mathbb{C}$,
$C \sum_{j = 0}^{N - 1} \|c_j\| / (j + 1) \le
\int_{\mathrm{AddCircle}\,T} \|\sum_{j = 0}^{N - 1} c_j e_{n_j}(u)\|\,d\mu_{\mathrm{Haar}}$. -/
theorem mcGeheePignoSmith_l1_lower_bound_addCircle :
    ∃ C > 0, ∀ (T : ℝ) [Fact (0 < T)] (N : ℕ) (n : Fin N → ℤ) (c : Fin N → ℂ), StrictMono n →
      C * ∑ j : Fin N, ‖c j‖ / ((j : ℕ) + 1 : ℝ) ≤
        ∫ u : AddCircle T, ‖∑ j : Fin N, c j * fourier (n j) u‖ ∂haarAddCircle := by
  obtain ⟨C, hC, hMPS⟩ := mcGeheePignoSmith_l1_lower_bound
  refine ⟨C, hC, fun T _ N n c hmono ↦ ?_⟩
  rw [integral_haarAddCircle_eq_unit (fun u : AddCircle T ↦ ‖∑ j : Fin N, c j * fourier (n j) u‖)
    (fun u : UnitAddCircle ↦ ‖∑ j : Fin N, c j * fourier (n j) u‖)
    (fun t ↦ by simp_rw [fourier_coe_mul_period])]
  exact hMPS N n c hmono

/-- **Littlewood's $L^1$ norm bound for unit-lower-bounded coefficients on `AddCircle T`**:
there exists a period-independent constant $C > 0$ such that for every $T > 0$, finite
$S \subset \mathbb{Z}$, and $c : \mathbb{Z} \to \mathbb{C}$ with $\|c_k\| \ge 1$ on $S$,
$C \log(|S| + 1) \le
\int_{\mathrm{AddCircle}\,T} \|\sum_{k \in S} c_k e_k(u)\|\,d\mu_{\mathrm{Haar}}$. -/
theorem littlewood_l1_norm_of_one_le_norm_addCircle :
    ∃ C > 0, ∀ (T : ℝ) [Fact (0 < T)] (S : Finset ℤ) (c : ℤ → ℂ), (∀ k ∈ S, 1 ≤ ‖c k‖) →
      C * Real.log ((S.card : ℝ) + 1) ≤
        ∫ u : AddCircle T, ‖∑ k ∈ S, c k * fourier k u‖ ∂haarAddCircle := by
  obtain ⟨C, hC, hL⟩ := littlewood_l1_norm_of_one_le_norm
  refine ⟨C, hC, fun T _ S c hc ↦ ?_⟩
  rw [integral_haarAddCircle_eq_unit (fun u : AddCircle T ↦ ‖∑ k ∈ S, c k * fourier k u‖)
    (fun u : UnitAddCircle ↦ ‖∑ k ∈ S, c k * fourier k u‖)
    (fun t ↦ by simp_rw [fourier_coe_mul_period])]
  exact hL S c hc

/-- **Rescaled Littlewood $L^1$ norm bound on `AddCircle T`**: there exists a period-independent
constant $C > 0$ such that for every $T > 0$, finite $S \subset \mathbb{Z}$, real $m \ge 0$, and
$c : \mathbb{Z} \to \mathbb{C}$ with $\|c_k\| \ge m$ on $S$,
$C m \log(|S| + 1) \le
\int_{\mathrm{AddCircle}\,T} \|\sum_{k \in S} c_k e_k(u)\|\,d\mu_{\mathrm{Haar}}$. -/
theorem littlewood_l1_norm_of_lower_bound :
    ∃ C > 0, ∀ (T : ℝ) [Fact (0 < T)] (S : Finset ℤ) (c : ℤ → ℂ) {m : ℝ}, 0 ≤ m →
      (∀ k ∈ S, m ≤ ‖c k‖) →
      C * m * Real.log ((S.card : ℝ) + 1) ≤
        ∫ u : AddCircle T, ‖∑ k ∈ S, c k * fourier k u‖ ∂haarAddCircle := by
  obtain ⟨C, hC, hL⟩ := littlewood_l1_norm_of_one_le_norm_addCircle
  refine ⟨C, hC, fun T _ S c m hm hc ↦ ?_⟩
  rcases hm.eq_or_lt with rfl | hm_pos
  · rw [mul_zero, zero_mul]; exact integral_nonneg fun _ ↦ norm_nonneg _
  · let c' : ℤ → ℂ := fun k ↦ ((m⁻¹ : ℝ) : ℂ) * c k
    have hc' : ∀ k ∈ S, 1 ≤ ‖c' k‖ := fun k hk ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hm_pos).le]
      exact (le_inv_mul_iff₀ hm_pos).mpr (by simpa using hc k hk)
    have hlow := hL T S c' hc'
    have hscale : (∫ u : AddCircle T, ‖∑ k ∈ S, c' k * fourier k u‖ ∂haarAddCircle) =
        m⁻¹ * ∫ u : AddCircle T, ‖∑ k ∈ S, c k * fourier k u‖ ∂haarAddCircle := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      have hsum : (∑ k ∈ S, c' k * fourier k u) = ((m⁻¹ : ℝ) : ℂ) * ∑ k ∈ S, c k * fourier k u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [c']; ring
      dsimp only
      rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hm_pos).le]
    rw [hscale] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hm_pos.le
    rw [mul_inv_cancel_left₀ hm_pos.ne'] at hmul
    rwa [show C * m * Real.log ((S.card : ℝ) + 1) = m * (C * Real.log ((S.card : ℝ) + 1)) by ring]

/-- **Parseval-expressed Littlewood $L^1$ lower bound for `AddCircle.IsIdempotentTrigPoly`**:
there exists a period-independent constant $C > 0$ such that every idempotent trigonometric
polynomial $f$ on `AddCircle T` ($T > 0$) satisfies
$C \log(\|f\|_{L^2}^2 + 1) \le \|f\|_{L^1}$. -/
theorem littlewood_l1_norm_of_isIdempotentTrigPoly :
    ∃ C > 0, ∀ (T : ℝ) [Fact (0 < T)] {f : AddCircle T → ℂ}, IsIdempotentTrigPoly f →
      C * Real.log ((∫ u : AddCircle T, ‖f u‖ ^ 2 ∂haarAddCircle) + 1) ≤
        ∫ u : AddCircle T, ‖f u‖ ∂haarAddCircle := by
  obtain ⟨C, hC, hT⟩ := littlewood_l1_norm_trigIdempotent_addCircle
  refine ⟨C, hC, fun T _ f hf ↦ ?_⟩
  obtain ⟨S, rfl⟩ := (isIdempotentTrigPoly_iff f).mp hf
  rw [integral_norm_sq_trigIdempotent]
  exact hT T S

/-- **Uniform support-size bound from an $L^1$ bound on `AddCircle.trigIdempotent`**: for every
$M \in \mathbb{R}$, there exists $K \in \mathbb{N}$ such that for every $T > 0$ and finite
$S \subset \mathbb{Z}$, $\|P_S\|_{L^1(\mathrm{AddCircle}\,T)} \le M$ implies $|S| \le K$. -/
theorem littlewood_card_le_of_integral_norm_trigIdempotent_le (M : ℝ) :
    ∃ K : ℕ, ∀ (T : ℝ) [Fact (0 < T)] (S : Finset ℤ),
      (∫ u : AddCircle T, ‖trigIdempotent S u‖ ∂haarAddCircle) ≤ M →
      S.card ≤ K := by
  obtain ⟨C, hC, hT⟩ := littlewood_l1_norm_trigIdempotent_addCircle
  refine ⟨Nat.ceil (Real.exp (M / C)), fun T _ S hle ↦ ?_⟩
  have hlog : Real.log ((S.card : ℝ) + 1) ≤ M / C :=
    (le_div_iff₀' hC).mpr ((hT T S).trans hle)
  have hexp : (S.card : ℝ) + 1 ≤ Real.exp (M / C) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (S.card : ℝ) + 1)]
    exact Real.exp_le_exp.mpr hlog
  have hceil : (S.card : ℝ) ≤ (Nat.ceil (Real.exp (M / C)) : ℝ) :=
    (by linarith : (S.card : ℝ) ≤ Real.exp (M / C)).trans (Nat.le_ceil _)
  exact_mod_cast hceil

/-- **Uniform divergence of $L^1$ norms of `AddCircle.trigIdempotent` with support cardinality**:
for every $M \in \mathbb{R}$, there exists $N_0 \in \mathbb{N}$ such that for every $T > 0$ and
every finite $S \subset \mathbb{Z}$ with $|S| \ge N_0$,
$M < \int_{\mathrm{AddCircle}\,T} \|P_S(u)\|\,d\mu_{\mathrm{Haar}}$. -/
theorem littlewood_l1_norm_trigIdempotent_gt_of_card_ge (M : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : ℝ) [Fact (0 < T)] (S : Finset ℤ),
      N₀ ≤ S.card →
      M < ∫ u : AddCircle T, ‖trigIdempotent S u‖ ∂haarAddCircle := by
  obtain ⟨K, hK⟩ := littlewood_card_le_of_integral_norm_trigIdempotent_le M
  refine ⟨K + 1, fun T _ S hcard ↦ ?_⟩
  by_contra hle
  have := hK T S (not_lt.mp hle)
  omega

/-- **Littlewood $L^p$ norm logarithmic lower bound ($p \ge 1$) for `AddCircle.trigIdempotent`**:
there exists an absolute constant $C > 0$ such that for every $T > 0$, every $p \ge 1$, and every
finite $S \subset \mathbb{Z}$,
$C \log(|S| + 1) \le
\bigl(\int_{\mathrm{AddCircle}\,T} \|P_S(u)\|^p\,d\mu_{\mathrm{Haar}}\bigr)^{1/p}$. -/
theorem littlewood_lp_norm_trigIdempotent :
    ∃ C > 0, ∀ (T : ℝ) [Fact (0 < T)] {p : ℝ}, 1 ≤ p → ∀ S : Finset ℤ,
      C * Real.log ((S.card : ℝ) + 1) ≤
        (∫ u : AddCircle T, ‖trigIdempotent S u‖ ^ p ∂haarAddCircle) ^ (1 / p) := by
  obtain ⟨C, hC, hT⟩ := littlewood_l1_norm_trigIdempotent_addCircle
  refine ⟨C, hC, fun T _ p hp S ↦ ?_⟩
  exact (hT T S).trans
    (integral_le_rpow_integral_of_continuous_nonneg (continuous_trigIdempotent S).norm
      (fun _ ↦ norm_nonneg _) hp)

end McGeheePignoSmithCorollaries

end AddCircle
