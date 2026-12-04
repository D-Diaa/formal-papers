module

public import PaperLib.NumberTheory.ModularForms.MaassForm.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Weight-Zero Hecke Operators on Maass Forms

Layer 3 theory of weight-`0` Hecke operators `T_n` acting on functions on `ℍ`:
commutation with `Δ_hyp`, preservation of smoothness, polynomial growth, rapid decay,
vanishing constant term, and `Γ₀(N)`-invariance (endomorphism closure on `IsMaassForm` and
`IsMaassCuspForm` for `Nat.Coprime n N`), and the full commutative Hecke composition algebra
`T_m T_n = ∑_{d ∣ gcd(m, n)} T_{m * n / d²}`.

## Main declarations

- `ModularForm.maassHeckeOp`, `ModularForm.hyperbolicLaplacian_maassHeckeOp`,
  `ModularForm.isGroupInvariant_gamma0_maassHeckeOp`
- `ModularForm.IsSmoothOnUpperHalfPlane.maassHeckeOp`,
  `ModularForm.HasPolynomialGrowthAtInfty.maassHeckeOp`,
  `ModularForm.HasRapidDecayAtInfty.maassHeckeOp`,
  `ModularForm.HasZeroConstantTermAtInfty.maassHeckeOp`,
  `ModularForm.IsMaassForm.maassHeckeOp`, `ModularForm.IsMaassCuspForm.maassHeckeOp`
- `ModularForm.maassHeckeOp_vadd_one`, `ModularForm.maassHeckeOp_mul_of_coprime`,
  `ModularForm.maassHeckeOp_comp`, `ModularForm.maassHeckeOp_comm`
-/

public section

open Complex Filter MeasureTheory Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped ContDiff MatrixGroups Topology UpperHalfPlane

namespace ModularForm

/-! ### Weight-Zero Hecke Operators and Commutation with `Δ_hyp` -/

private noncomputable abbrev hArg (a b d : ℕ) (z : ℍ) : ℂ :=
  ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)

private noncomputable abbrev fH (f : ℍ → ℂ) (a b d : ℕ) (z : ℍ) : ℂ :=
  (f ∘ UpperHalfPlane.ofComplex) (hArg a b d z)

/-- The weight-`0` Hecke operator `T_n` on `f : ℍ → ℂ`, defined by
`(T_n f)(z) = n^(-1/2) * ∑_{d ∣ n} ∑_{0 ≤ b < d} f(((n / d) * z + b) / d)` (and `0` for `n = 0`). -/
noncomputable def maassHeckeOp (n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
    ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d,
      (f ∘ UpperHalfPlane.ofComplex) ((((n / d : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ))

theorem maassHeckeOp_def (n : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    maassHeckeOp n f z =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
        ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d,
          (f ∘ UpperHalfPlane.ofComplex)
            ((((n / d : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)) := by rfl

@[simp] theorem maassHeckeOp_zero (f : ℍ → ℂ) (z : ℍ) : maassHeckeOp 0 f z = 0 := by
  simp [maassHeckeOp_def]

@[simp] theorem maassHeckeOp_one (f : ℍ → ℂ) (z : ℍ) : maassHeckeOp 1 f z = f z := by
  simp [maassHeckeOp_def]

theorem maassHeckeOp_add (n : ℕ) (f g : ℍ → ℂ) (z : ℍ) :
    maassHeckeOp n (f + g) z = maassHeckeOp n f z + maassHeckeOp n g z := by
  simp only [maassHeckeOp_def, Function.comp_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem maassHeckeOp_smul (n : ℕ) (c : ℂ) (f : ℍ → ℂ) (z : ℍ) :
    maassHeckeOp n (c • f) z = c * maassHeckeOp n f z := by
  simp only [maassHeckeOp_def, Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma div_pos_of_mem_divisors {n d : ℕ} (hd : d ∈ n.divisors) : 0 < n / d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
    (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)

private lemma im_hArg_pos {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℕ) (z : ℍ) :
    0 < (hArg a b d z).im := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [show hArg a b d z = (((a : ℝ) / (d : ℝ) : ℝ) : ℂ) * (z : ℂ) + (((b : ℝ) / (d : ℝ) : ℝ) : ℂ)
    by unfold hArg; push_cast; field_simp [hd0]]
  exact im_affine_pos (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)) _ z

private lemma fH_eq_affine (f : ℍ → ℂ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℕ) :
    fH f a b d = fun w : ℍ ↦ f ⟨(((a : ℝ) / d : ℝ) : ℂ) * w + ((b : ℝ) / d : ℝ),
      im_affine_pos (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)) _ w⟩ := by
  ext w
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [fH, Function.comp_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos (im_hArg_pos ha hd b w)]
  congr 1; apply UpperHalfPlane.ext; unfold hArg; push_cast; field_simp [hd0]

private lemma isC2_affine_comp {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    IsC2OnUpperHalfPlane (fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) := by
  rw [isC2OnUpperHalfPlane_iff] at hf ⊢
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (a : ℂ) * w + (b : ℂ))
      {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun w hw ↦ by
    change 0 < ((a : ℂ) * w + (b : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]; exact mul_pos ha hw
  refine (hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hmaps).congr
    fun w hw ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, id_eq]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hmaps hw)]

private lemma isC2_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsC2OnUpperHalfPlane (F i)) : IsC2OnUpperHalfPlane (fun w ↦ ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isC2OnUpperHalfPlane_iff _).mpr contDiffOn_const
  | @insert i s hi ih =>
    rw [isC2OnUpperHalfPlane_iff,
      show (fun w ↦ ∑ j ∈ insert i s, F j w) = F i + (fun w ↦ ∑ j ∈ s, F j w) by
        ext w; simp [Finset.sum_insert hi]]
    exact ContDiffOn.add ((isC2OnUpperHalfPlane_iff _).mp (hF i (Finset.mem_insert_self i s)))
      ((isC2OnUpperHalfPlane_iff _).mp (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

private lemma hyperbolicLaplacian_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsC2OnUpperHalfPlane (F i)) (z : ℍ) :
    hyperbolicLaplacian (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, hyperbolicLaplacian (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsub : ∀ j ∈ s, IsC2OnUpperHalfPlane (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [show (fun w ↦ ∑ j ∈ insert i s, F j w) = F i + (fun w ↦ ∑ j ∈ s, F j w) by
      ext w; simp [Finset.sum_insert hi],
      hyperbolicLaplacian_add (hF i (Finset.mem_insert_self i s)) (isC2_finset_sum s F hsub) z,
      Finset.sum_insert hi, ih hsub]

/-- The weight-`0` Hecke operators commute with `hyperbolicLaplacian` on `C²` functions. -/
theorem hyperbolicLaplacian_maassHeckeOp (n : ℕ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (z : ℍ) :
    hyperbolicLaplacian (maassHeckeOp n f) z = maassHeckeOp n (hyperbolicLaplacian f) z := by
  by_cases hn : n = 0
  · subst hn; rw [show maassHeckeOp 0 f = 0 by ext w; simp]; simp
  have hC2_t : ∀ d ∈ n.divisors, ∀ b : ℕ, IsC2OnUpperHalfPlane (fH f (n / d) b d) := fun d hd b ↦ by
    rw [fH_eq_affine f (div_pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) b]
    exact isC2_affine_comp hf (div_pos (Nat.cast_pos.mpr (div_pos_of_mem_divisors hd))
      (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))) _
  have hC2_i : ∀ d ∈ n.divisors,
      IsC2OnUpperHalfPlane (fun w ↦ ∑ b ∈ Finset.range d, fH f (n / d) b d w) :=
    fun d hd ↦ isC2_finset_sum (Finset.range d) (fun b ↦ fH f (n / d) b d) fun b _ ↦ hC2_t d hd b
  have hfun : maassHeckeOp n f = ((Real.sqrt n : ℝ) : ℂ)⁻¹ •
      (fun w ↦ ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d w) := by ext w; rfl
  rw [hfun, hyperbolicLaplacian_smul _ (isC2_finset_sum n.divisors _ hC2_i) z,
    hyperbolicLaplacian_finset_sum n.divisors _ hC2_i z, maassHeckeOp_def]
  congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hyperbolicLaplacian_finset_sum (Finset.range d) (fun b ↦ fH f (n / d) b d)
    (fun b _ ↦ hC2_t d hd b) z]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hd_pos := Nat.pos_of_mem_divisors hd; have ha_pos := div_pos_of_mem_divisors hd
  rw [fH_eq_affine f ha_pos hd_pos b,
    hyperbolicLaplacian_affine hf (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hd_pos)) _ z]
  exact (congrFun (fH_eq_affine (hyperbolicLaplacian f) ha_pos hd_pos b) z).symm

/-! ### `Γ₀(N)`-Invariance of `maassHeckeOp` -/

private def heckeIntMat (n d b : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => (n / d : ℕ) | 0, 1 => (b : ℕ) | 1, 0 => 0 | 1, 1 => (d : ℕ)

private lemma heckeIntMat_det {n d : ℕ} (hd : d ∈ n.divisors) (b : ℕ) :
    (heckeIntMat n d b).det = (n : ℤ) := by
  simp only [heckeIntMat, Matrix.det_fin_two, Matrix.of_apply, mul_zero, sub_zero]
  exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)

private lemma heckeIntMat_unique {n d₁ d₂ b₁ b₂ : ℕ} (hd₁ : d₁ ∈ n.divisors)
    (hd₂ : d₂ ∈ n.divisors) (hb₁ : b₁ < d₁) (hb₂ : b₂ < d₂) {σ : SL(2, ℤ)}
    (h : (σ : Matrix (Fin 2) (Fin 2) ℤ) * heckeIntMat n d₁ b₁ = heckeIntMat n d₂ b₂) :
    d₁ = d₂ ∧ b₁ = b₂ := by
  have ha₁ := div_pos_of_mem_divisors hd₁; have ha₂ := div_pos_of_mem_divisors hd₂
  have h00 : σ 0 0 * ((n / d₁ : ℕ) : ℤ) = ((n / d₂ : ℕ) : ℤ) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, heckeIntMat] using congrFun (congrFun h 0) 0
  have h10 : σ 1 0 * ((n / d₁ : ℕ) : ℤ) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, heckeIntMat] using congrFun (congrFun h 1) 0
  have h01 : σ 0 0 * (b₁ : ℤ) + σ 0 1 * (d₁ : ℤ) = (b₂ : ℤ) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, heckeIntMat] using congrFun (congrFun h 0) 1
  have hσ10 : σ 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right (by omega)
  have hdet : σ 0 0 * σ 1 1 = 1 := by
    have := σ.prop; rwa [Matrix.det_fin_two, hσ10, mul_zero, sub_zero] at this
  have hσ00 : σ 0 0 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · nlinarith [show (0 : ℤ) < (n / d₁ : ℕ) by omega, show (0 : ℤ) < (n / d₂ : ℕ) by omega]
  rw [hσ00, one_mul] at h00 h01
  have ha_eq : n / d₁ = n / d₂ := Int.ofNat.inj h00
  have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left ha₂ <| by
    calc n / d₂ * d₁ = n / d₁ * d₁ := by rw [ha_eq]
      _ = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁)
      _ = n / d₂ * d₂ := (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)).symm
  subst hd_eq
  have hσ01 : σ 0 1 = 0 := by nlinarith [show (b₁ : ℤ) < d₁ by omega, show (b₂ : ℤ) < d₁ by omega]
  rw [hσ01, zero_mul, add_zero] at h01
  exact ⟨rfl, Int.ofNat.inj h01⟩

private lemma exists_gamma0_hecke_factor {n N d b : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n N)
    (hd : d ∈ n.divisors) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) :
    ∃ (γ' : SL(2, ℤ)) (d' b' : ℕ), γ' ∈ Gamma0 N ∧ d' ∈ n.divisors ∧ b' < d' ∧
      heckeIntMat n d b * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) * heckeIntMat n d' b' := by
  set M := heckeIntMat n d b * (γ : Matrix (Fin 2) (Fin 2) ℤ)
  have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (n : ℤ) := by
    have h : M.det = (n : ℤ) := by rw [Matrix.det_mul, heckeIntMat_det hd b, γ.prop, mul_one]
    rwa [Matrix.det_fin_two] at h
  have hN_w : (N : ℤ) ∣ M 1 0 := by
    have hγ10 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp (Gamma0_mem.mp hγ)
    rw [show M 1 0 = (d : ℤ) * γ 1 0 by simp [M, Matrix.mul_apply, Fin.sum_univ_two, heckeIntMat]]
    exact dvd_mul_of_dvd_right hγ10 _
  set a' : ℕ := Int.gcd (M 0 0) (M 1 0)
  have ha'_u := Int.gcd_dvd_left (M 0 0) (M 1 0); have ha'_w := Int.gcd_dvd_right (M 0 0) (M 1 0)
  have ha'_n : a' ∣ n := Int.ofNat_dvd.mp <| hdet_eq ▸
    dvd_sub (dvd_mul_of_dvd_left ha'_u _) (dvd_mul_of_dvd_right ha'_w _)
  have ha'_pos := Nat.pos_of_dvd_of_pos ha'_n hn
  set d' : ℕ := n / a'
  have hd'_mem : d' ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ha'_n, hn.ne'⟩
  have hd'_pos := Nat.pos_of_mem_divisors hd'_mem
  have ha'_eq : n / d' = a' := Nat.div_div_self ha'_n hn.ne'
  obtain ⟨α, hα⟩ := ha'_u; obtain ⟨β, hβ⟩ := ha'_w
  have hgcd_ab : Int.gcd α β = 1 := Nat.eq_of_mul_eq_mul_left ha'_pos <| by
    have h1 : a' * Int.gcd α β = a' := by
      calc a' * Int.gcd α β = (a' : ℤ).natAbs * Int.gcd α β := by rw [Int.natAbs_natCast]
        _ = Int.gcd ((a' : ℤ) * α) ((a' : ℤ) * β) := (Int.gcd_mul_left _ _ _).symm
        _ = a' := by rw [← hα, ← hβ]
    simpa using h1
  set δ : ℤ := Int.gcdA α β; set η : ℤ := -Int.gcdB α β
  have hdet1 : α * δ - η * β = 1 := by
    have h := Int.gcd_eq_gcd_ab α β; rw [hgcd_ab, Nat.cast_one] at h; dsimp [δ, η]; linarith
  have hN_β : (N : ℤ) ∣ β :=
    (hcop.coprime_dvd_left ha'_n).isCoprime.symm.dvd_of_dvd_mul_left (hβ ▸ hN_w)
  set b0 : ℤ := δ * M 0 1 - η * M 1 1; set q' : ℤ := b0 / (d' : ℤ)
  set b' : ℕ := (b0 % (d' : ℤ)).toNat
  have hb'_cast : (b' : ℤ) = b0 % (d' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b0 (by omega))
  have hb'_lt : b' < d' := by have := Int.emod_lt_of_pos b0 (show (0 : ℤ) < d' by omega); omega
  have hb0_eq : b0 = (d' : ℤ) * q' + (b' : ℤ) := by
    rw [hb'_cast]; exact (Int.mul_ediv_add_emod b0 (d' : ℤ)).symm
  have hd'_eq_t : -β * M 0 1 + α * M 1 1 = (d' : ℤ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha'_pos.ne') <| by
      calc (a' : ℤ) * (-β * M 0 1 + α * M 1 1)
          = ((a' : ℤ) * α) * M 1 1 - M 0 1 * ((a' : ℤ) * β) := by ring
        _ = (n : ℤ) := by rw [← hα, ← hβ, hdet_eq]
        _ = (a' : ℤ) * (d' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' ha'_n).symm
  let γ1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => α | 0, 1 => η + α * q' | 1, 0 => β | 1, 1 => δ + β * q'
  refine ⟨⟨γ1, by simp only [γ1, Matrix.det_fin_two, Matrix.of_apply]; linear_combination hdet1⟩,
    d', b', Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd β N).mpr hN_β), hd'_mem, hb'_lt, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, heckeIntMat, Matrix.of_apply, γ1, ha'_eq,
      mul_zero, add_zero]
  · exact hα.trans (mul_comm _ _)
  · change M 0 1 = α * (b' : ℤ) + (η + α * q') * (d' : ℤ)
    have h1 : α * b0 + η * (-β * M 0 1 + α * M 1 1) = (α * δ - η * β) * M 0 1 := by dsimp [b0]; ring
    rw [hdet1, one_mul, hb0_eq, hd'_eq_t] at h1; linarith
  · exact hβ.trans (mul_comm _ _)
  · change M 1 1 = β * (b' : ℤ) + (δ + β * q') * (d' : ℤ)
    have h1 : β * b0 + δ * (-β * M 0 1 + α * M 1 1) = (α * δ - η * β) * M 1 1 := by dsimp [b0]; ring
    rw [hdet1, one_mul, hb0_eq, hd'_eq_t] at h1; linarith

private lemma heckeIntMat_map_det {n d : ℕ} (hd : d ∈ n.divisors) (b : ℕ) :
    ((heckeIntMat n d b).map (Int.cast : ℤ → ℝ)).det = (n : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) (heckeIntMat n d b)
  rw [heckeIntMat_det hd b] at h; simpa [RingHom.mapMatrix_apply] using h.symm

private noncomputable def heckeGL {n d : ℕ} (hd : d ∈ n.divisors) (b : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((heckeIntMat n d b).map (Int.cast : ℤ → ℝ)) (by
    rw [heckeIntMat_map_det hd b]; exact Nat.cast_ne_zero.mpr (Nat.ne_zero_of_mem_divisors hd))

private lemma coe_heckeGL_smul {n d : ℕ} (hd : d ∈ n.divisors) (b : ℕ) (z : ℍ) :
    ((heckeGL hd b • z : ℍ) : ℂ) = hArg (n / d) b d z := by
  have hdet : 0 < (heckeGL hd b).det.val := by
    change 0 < ((heckeIntMat n d b).map (Int.cast : ℤ → ℝ)).det
    rw [heckeIntMat_map_det hd b]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.num, UpperHalfPlane.denom, hArg]
  have h00 : ((heckeGL hd b) 0 0 : ℂ) = ((n / d : ℕ) : ℂ) := by
    change ((((n / d : ℕ) : ℤ) : ℝ) : ℂ) = _; push_cast; rfl
  have h01 : ((heckeGL hd b) 0 1 : ℂ) = (b : ℂ) := by change (((b : ℤ) : ℝ) : ℂ) = _; push_cast; rfl
  have h10 : ((heckeGL hd b) 1 0 : ℂ) = 0 := by change (((0 : ℤ) : ℝ) : ℂ) = _; norm_num
  have h11 : ((heckeGL hd b) 1 1 : ℂ) = (d : ℂ) := by change (((d : ℤ) : ℝ) : ℂ) = _; push_cast; rfl
  rw [h00, h01, h10, h11, zero_mul, zero_add]

/-- For `0 < n` with `Nat.Coprime n N`, `maassHeckeOp n` preserves `Γ₀(N)`-invariance. -/
theorem isGroupInvariant_gamma0_maassHeckeOp {n N : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n N)
    {f : ℍ → ℂ} (hf : IsGroupInvariant ((Gamma0 N).map (mapGL ℝ)) f) :
    IsGroupInvariant ((Gamma0 N).map (mapGL ℝ)) (maassHeckeOp n f) := by
  classical
  rw [isGroupInvariant_def] at hf ⊢
  rintro _ ⟨γ, hγ, rfl⟩ z
  let S : Finset (Sigma fun _ : ℕ ↦ ℕ) := n.divisors.sigma Finset.range
  have hsum_s : ∀ w : ℍ, maassHeckeOp n f w = ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
      ∑ p ∈ S, fH f (n / p.1) p.2 p.1 w := fun w ↦ by rw [maassHeckeOp_def, Finset.sum_sigma]
  rw [hsum_s, hsum_s]; congr 1
  have hch : ∀ p ∈ S, ∃ (γ' : SL(2, ℤ)) (q : Sigma fun _ : ℕ ↦ ℕ), γ' ∈ Gamma0 N ∧ q ∈ S ∧
      heckeIntMat n p.1 p.2 * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) * heckeIntMat n q.1 q.2 := fun p hp ↦ by
    obtain ⟨γ', d', b', hγ', hd', hb', heq⟩ :=
      exists_gamma0_hecke_factor hn hcop (Finset.mem_sigma.mp hp).1 γ hγ
    exact ⟨γ', ⟨d', b'⟩, hγ', Finset.mem_sigma.mpr ⟨hd', Finset.mem_range.mpr hb'⟩, heq⟩
  let Φ : (p : Sigma fun _ : ℕ ↦ ℕ) → p ∈ S → Sigma fun _ : ℕ ↦ ℕ :=
    fun p hp ↦ (hch p hp).choose_spec.choose
  have hΦ_mem : ∀ p (hp : p ∈ S), Φ p hp ∈ S := fun p hp ↦ (hch p hp).choose_spec.choose_spec.2.1
  have hΦ_inj : ∀ p₁ (hp₁ : p₁ ∈ S) p₂ (hp₂ : p₂ ∈ S), Φ p₁ hp₁ = Φ p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    set γ₁ := (hch p₁ hp₁).choose; set γ₂ := (hch p₂ hp₂).choose
    have hm₁ := (hch p₁ hp₁).choose_spec.choose_spec.2.2
    have hm₂ := (hch p₂ hp₂).choose_spec.choose_spec.2.2
    change heckeIntMat n p₁.1 p₁.2 * _ = (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) *
      heckeIntMat n (Φ p₁ hp₁).1 (Φ p₁ hp₁).2 at hm₁
    change heckeIntMat n p₂.1 p₂.2 * _ = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) *
      heckeIntMat n (Φ p₂ hp₂).1 (Φ p₂ hp₂).2 at hm₂
    rw [heq] at hm₁
    have hmul : ((γ₂ * γ₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * heckeIntMat n p₁.1 p₁.2 =
        heckeIntMat n p₂.1 p₂.2 := by
      have h1 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ).adjugate *
          (heckeIntMat n p₁.1 p₁.2 * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
          heckeIntMat n (Φ p₂ hp₂).1 (Φ p₂ hp₂).2 := by
        rw [hm₁, ← Matrix.mul_assoc, Matrix.adjugate_mul, γ₁.prop, one_smul, Matrix.one_mul]
      simpa only [← hm₂, Matrix.mul_assoc, Matrix.mul_adjugate, γ.prop, one_smul, Matrix.mul_one,
        SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv] using congrArg
          (fun X ↦ (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) * X * (γ : Matrix (Fin 2) (Fin 2) ℤ).adjugate) h1
    have ⟨hd, hb⟩ := heckeIntMat_unique (Finset.mem_sigma.mp hp₁).1 (Finset.mem_sigma.mp hp₂).1
      (Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2)
      (Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2) hmul
    cases p₁; cases p₂; simp only at hd hb; subst hd; subst hb; rfl
  have hΦ_surj : ∀ q ∈ S, ∃ p, ∃ hp : p ∈ S, Φ p hp = q := by
    let φ : (Sigma fun _ : ℕ ↦ ℕ) → Sigma fun _ : ℕ ↦ ℕ := fun p ↦ if hp : p ∈ S then Φ p hp else p
    have hsurj := Finset.surjOn_of_injOn_of_card_le φ
      (fun p hp ↦ by
        have hp' : p ∈ S := Finset.mem_coe.mp hp
        simpa only [φ, hp', ↓reduceDIte] using Finset.mem_coe.mpr (hΦ_mem p hp'))
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have hp₁' : p₁ ∈ S := Finset.mem_coe.mp hp₁; have hp₂' : p₂ ∈ S := Finset.mem_coe.mp hp₂
        simp only [φ, hp₁', hp₂', ↓reduceDIte] at h; exact hΦ_inj p₁ hp₁' p₂ hp₂' h) le_rfl
    intro q hq; obtain ⟨p, hp, hpeq⟩ := hsurj (Finset.mem_coe.mpr hq)
    have hp' : p ∈ S := Finset.mem_coe.mp hp
    exact ⟨p, hp', by simpa only [φ, hp', ↓reduceDIte] using hpeq⟩
  refine Finset.sum_bij Φ hΦ_mem hΦ_inj hΦ_surj fun p hp ↦ ?_
  set γ' := (hch p hp).choose
  have hγ' : γ' ∈ Gamma0 N := (hch p hp).choose_spec.choose_spec.1
  have hm := (hch p hp).choose_spec.choose_spec.2.2
  change heckeIntMat n p.1 p.2 * _ = (γ' : Matrix (Fin 2) (Fin 2) ℤ) *
    heckeIntMat n (Φ p hp).1 (Φ p hp).2 at hm
  have hpS := (Finset.mem_sigma.mp hp).1; have hqS := (Finset.mem_sigma.mp (hΦ_mem p hp)).1
  have hg_eq : heckeGL hpS p.2 * mapGL ℝ γ = mapGL ℝ γ' * heckeGL hqS (Φ p hp).2 := by
    ext i j
    have hmR := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ (M.map (Int.castRingHom ℝ)) i j) hm
    rw [Matrix.map_mul, Matrix.map_mul] at hmR
    simpa [heckeGL, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmR
  rw [fH, fH, Function.comp_apply, Function.comp_apply,
    ← coe_heckeGL_smul hpS p.2 (mapGL ℝ γ • z), UpperHalfPlane.ofComplex_apply,
    ← coe_heckeGL_smul hqS (Φ p hp).2 z, UpperHalfPlane.ofComplex_apply,
    ← mul_smul, hg_eq, mul_smul]
  exact hf (mapGL ℝ γ') ⟨γ', hγ', rfl⟩ (heckeGL hqS (Φ p hp).2 • z)

/-! ### Hecke Composition Algebra -/

private lemma vadd_int_periodic {f : ℍ → ℂ} (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z)
    (k : ℤ) (z : ℍ) : f ((k : ℝ) +ᵥ z) = f z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (((n + 1 : ℤ) : ℝ) +ᵥ z) = (1 : ℝ) +ᵥ (((n : ℤ) : ℝ) +ᵥ z) by
      ext; simp [add_assoc, add_comm], hf, ih]
  | pred n ih =>
    rw [← hf, show (1 : ℝ) +ᵥ (((-n - 1 : ℤ) : ℝ) +ᵥ z) = ((-n : ℤ) : ℝ) +ᵥ z by
      ext; push_cast; simp; ring, ih]

private lemma fH_mod {f : ℍ → ℂ} (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℕ) (z : ℍ) :
    fH f a b d z = fH f a (b % d) d z := by
  have him1 := im_hArg_pos ha hd b z; have him2 := im_hArg_pos ha hd (b % d) z
  simp only [fH, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him1,
    UpperHalfPlane.ofComplex_apply_of_im_pos him2]
  have hshift : (⟨hArg a b d z, him1⟩ : ℍ) =
      (((b / d : ℕ) : ℤ) : ℝ) +ᵥ ⟨hArg a (b % d) d z, him2⟩ := by
    apply UpperHalfPlane.ext
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmod : (b : ℂ) = (d : ℂ) * (b / d : ℕ) + (b % d : ℕ) := by
      exact_mod_cast (Nat.div_add_mod b d).symm
    change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ) =
      (((b / d : ℕ) : ℤ) : ℂ) + ((a : ℂ) * (z : ℂ) + ((b % d : ℕ) : ℂ)) / (d : ℂ)
    rw [Int.cast_natCast, hmod]; field_simp [hd0]; ring
  rw [hshift, vadd_int_periodic hf]

private lemma sum_range_mod_add {d : ℕ} (hd : 0 < d) (c : ℕ) (g : ℕ → ℂ) :
    ∑ b ∈ Finset.range d, g ((b + c) % d) = ∑ b ∈ Finset.range d, g b :=
  Finset.sum_bij (fun b _ ↦ (b + c) % d)
    (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd))
    (fun b₁ hb₁ b₂ hb₂ h ↦ (Nat.ModEq.add_right_cancel' c h).eq_of_lt_of_lt
      (Finset.mem_range.mp hb₁) (Finset.mem_range.mp hb₂))
    (fun r hr ↦ by
      have hrlt := Finset.mem_range.mp hr; have hcm := Nat.mod_lt c hd
      refine ⟨(r + d - c % d) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
      calc ((r + d - c % d) % d + c) % d
          = ((r + d - c % d) % d + c % d) % d := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (r + d - c % d + c % d) % d := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = r := by rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hrlt])
    (fun _ _ ↦ rfl)

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (g : ℕ → ℂ) :
    ∑ p ∈ a.divisors ×ˢ b.divisors, g (p.1 * p.2) = ∑ d ∈ (a * b).divisors, g d :=
  Finset.sum_bij (fun p _ ↦ p.1 * p.2)
    (fun p hp ↦ by
      rw [Finset.mem_product] at hp
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1)
        (Nat.dvd_of_mem_divisors hp.2), mul_ne_zero ha hb⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [Finset.mem_product] at hp₁ hp₂
      have hc1 := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hp₁.1)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hp₂.2)
      have hc2 := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hp₂.1)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hp₁.2)
      have heq1 : p₁.1 = p₂.1 :=
        Nat.dvd_antisymm (hc1.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩)
          (hc2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩)
      rw [heq1] at heq
      exact Prod.ext heq1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hp₂.1) heq))
    (fun d hd ↦ ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hb⟩⟩,
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr (Nat.dvd_of_mem_divisors hd)⟩)
    (fun _ _ ↦ rfl)

/-- If `f` is `1`-periodic on `ℍ`, then `maassHeckeOp n f` is also `1`-periodic. -/
theorem maassHeckeOp_vadd_one (n : ℕ) {f : ℍ → ℂ} (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z)
    (z : ℍ) : maassHeckeOp n f ((1 : ℝ) +ᵥ z) = maassHeckeOp n f z := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [maassHeckeOp_def, maassHeckeOp_def]; congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos := Nat.pos_of_mem_divisors hd; have ha_pos := div_pos_of_mem_divisors hd
  have hstep : ∀ b : ℕ, fH f (n / d) b d ((1 : ℝ) +ᵥ z) = fH f (n / d) ((b + n / d) % d) d z :=
    fun b ↦ by
      rw [fH, show hArg (n / d) b d ((1 : ℝ) +ᵥ z) = hArg (n / d) (b + n / d) d z by
        simp only [hArg, UpperHalfPlane.coe_vadd, Complex.ofReal_one, Nat.cast_add]; ring]
      exact fH_mod hf ha_pos hd_pos (b + n / d) z
  change ∑ b ∈ Finset.range d, fH f (n / d) b d ((1 : ℝ) +ᵥ z) =
    ∑ b ∈ Finset.range d, fH f (n / d) b d z
  simp_rw [hstep]; exact sum_range_mod_add hd_pos (n / d) (fun b ↦ fH f (n / d) b d z)

private lemma hArg_comp {a₁ d₁ a₂ d₂ : ℕ} (ha₁ : 0 < a₁) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (b₁ b₂ : ℕ) (z : ℍ) :
    hArg a₂ b₂ d₂ (UpperHalfPlane.ofComplex (hArg a₁ b₁ d₁ z)) =
      hArg (a₁ * a₂) (a₂ * b₁ + d₁ * b₂) (d₁ * d₂) z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_hArg_pos ha₁ hd₁ b₁ z)]
  have hd₁0 : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have hd₂0 : (d₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
  change ((a₂ : ℂ) * (((a₁ : ℂ) * (z : ℂ) + (b₁ : ℂ)) / (d₁ : ℂ)) + (b₂ : ℂ)) / (d₂ : ℂ) = _
  unfold hArg; push_cast; field_simp [hd₁0, hd₂0]; ring

/-- Multiplicativity of weight-`0` Hecke operators for coprime indices on `1`-periodic functions. -/
theorem maassHeckeOp_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z) (z : ℍ) :
    maassHeckeOp m (maassHeckeOp n f) z = maassHeckeOp (m * n) f z := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp [maassHeckeOp_def]
  have hsqrt : ((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (m * n : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul, mul_inv]
  rw [maassHeckeOp_def, maassHeckeOp_def]
  simp only [Function.comp_apply, maassHeckeOp_def, ← Finset.mul_sum, ← mul_assoc, hsqrt]
  congr 1; rw [← sum_divisors_mul_of_coprime hm hn hcop, Finset.sum_product]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hd₁_pos := Nat.pos_of_mem_divisors hd₁; have hd₂_pos := Nat.pos_of_mem_divisors hd₂
  have ha₁_pos := div_pos_of_mem_divisors hd₁; have ha₂_pos := div_pos_of_mem_divisors hd₂
  have hdiv_eq : m / d₁ * (n / d₂) = (m * n) / (d₁ * d₂) :=
    (Nat.div_eq_of_eq_mul_left (Nat.mul_pos hd₁_pos hd₂_pos) <| by
      calc m * n = (m / d₁ * d₁) * (n / d₂ * d₂) := by
            rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁),
              Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)]
        _ = m / d₁ * (n / d₂) * (d₁ * d₂) := by ring).symm
  have hcop_a₂d₁ : Nat.Coprime (n / d₂) d₁ :=
    (hcop.symm.coprime_dvd_left
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd₂))).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hd₁)
  let φ : ℕ × ℕ → ℕ := fun q ↦ ((n / d₂) * q.1 + d₁ * q.2) % (d₁ * d₂)
  have hinj : ∀ q₁ ∈ Finset.range d₁ ×ˢ Finset.range d₂, ∀ q₂ ∈ Finset.range d₁ ×ˢ Finset.range d₂,
      φ q₁ = φ q₂ → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq₁ hq₂
    have hmod : (n / d₂) * q₁.1 + d₁ * q₁.2 ≡ (n / d₂) * q₂.1 + d₁ * q₂.2 [MOD d₁ * d₂] := heq
    have hmod1 : (n / d₂) * q₁.1 ≡ (n / d₂) * q₂.1 [MOD d₁] := by
      simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using hmod.of_dvd (dvd_mul_right d₁ d₂)
    have hq1 := (Nat.ModEq.cancel_left_of_coprime hcop_a₂d₁.symm hmod1).eq_of_lt_of_lt hq₁.1 hq₂.1
    rw [hq1] at hmod
    have h : (d₁ * q₁.2) % (d₁ * d₂) = (d₁ * q₂.2) % (d₁ * d₂) :=
      Nat.ModEq.add_left_cancel' ((n / d₂) * q₂.1) hmod
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
    exact Prod.ext hq1 (Nat.ModEq.eq_of_lt_of_lt (Nat.eq_of_mul_eq_mul_left hd₁_pos h) hq₁.2 hq₂.2)
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun q _ ↦ φ q)
    (fun q _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd₁_pos hd₂_pos))) hinj
    (fun r hr ↦ by
      obtain ⟨q, hq, hqe⟩ := Finset.surjOn_of_injOn_of_card_le φ
        (fun q _ ↦ Finset.mem_coe.mpr
          (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd₁_pos hd₂_pos))))
        (fun q₁ hq₁ q₂ hq₂ h ↦ hinj q₁ (Finset.mem_coe.mp hq₁) q₂ (Finset.mem_coe.mp hq₂) h)
        (by simp) (Finset.mem_coe.mpr hr)
      exact ⟨q, Finset.mem_coe.mp hq, hqe⟩)
    (fun q _ ↦ by
      change fH f (n / d₂) q.2 d₂ (UpperHalfPlane.ofComplex (hArg (m / d₁) q.1 d₁ z)) =
        fH f ((m * n) / (d₁ * d₂)) (φ q) (d₁ * d₂) z
      rw [fH, Function.comp_apply, hArg_comp ha₁_pos hd₁_pos hd₂_pos, hdiv_eq]
      exact fH_mod hf (hdiv_eq ▸ Nat.mul_pos ha₁_pos ha₂_pos) (Nat.mul_pos hd₁_pos hd₂_pos) _ z)

private lemma maassHeckeOp_prime_pow_sum {p : ℕ} (hp : p.Prime) (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    maassHeckeOp (p ^ k) f z = ((Real.sqrt (p ^ k : ℕ) : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (p ^ j), fH f (p ^ (k - j)) b (p ^ j) z := by
  rw [maassHeckeOp_def, Nat.divisors_prime_pow hp, Finset.sum_map]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Function.Embedding.coeFn_mk,
    Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos]

private lemma maassHeckeOp_prime_comp_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z) (z : ℍ) :
    maassHeckeOp p (maassHeckeOp (p ^ (k + 1)) f) z =
      maassHeckeOp (p ^ (k + 2)) f z + maassHeckeOp (p ^ k) f z := by
  have hp_pos := hp.pos; have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsqrt1 : ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt (p ^ (k + 1) : ℕ) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (p ^ (k + 2) : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p), Complex.ofReal_mul, mul_inv]
  have hsqrt2 : ((Real.sqrt (p ^ (k + 2) : ℕ) : ℝ) : ℂ)⁻¹ * (p : ℂ) =
      ((Real.sqrt (p ^ k : ℕ) : ℝ) : ℂ)⁻¹ := by
    have hpk : Real.sqrt (p ^ (k + 2) : ℕ) = (p : ℝ) * Real.sqrt (p ^ k : ℕ) := by
      rw [show p ^ (k + 2) = (p * p) * p ^ k by ring, Nat.cast_mul, Nat.cast_mul,
        Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg p)),
        Real.sqrt_mul_self (Nat.cast_nonneg p)]
    rw [hpk, Complex.ofReal_mul, mul_inv, Complex.ofReal_natCast]; field_simp [hp0]
  rw [maassHeckeOp_def, Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm, Finset.range_one,
    Finset.sum_singleton, Nat.div_one, Nat.div_self hp_pos]
  simp only [Function.comp_apply, maassHeckeOp_prime_pow_sum hp (k + 1) f, ← Finset.mul_sum,
    ← mul_add, ← mul_assoc, hsqrt1]
  have hterm1 :
      ∑ j ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (p ^ j),
          fH f (p ^ (k + 1 - j)) b (p ^ j) (UpperHalfPlane.ofComplex (hArg p 0 1 z)) =
        ∑ j ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (p ^ j),
          fH f (p ^ (k + 2 - j)) b (p ^ j) z := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [fH, fH, Function.comp_apply, Function.comp_apply,
      hArg_comp hp_pos one_pos (pow_pos hp_pos j),
      show p * p ^ (k + 1 - j) = p ^ (k + 2 - j) by
        rw [show k + 2 - j = (k + 1 - j) + 1 by omega, pow_succ']]
    simp only [mul_zero, zero_add, one_mul]
  have hterm2 :
      ∑ b₁ ∈ Finset.range p, ∑ j ∈ Finset.range (k + 2), ∑ b₂ ∈ Finset.range (p ^ j),
          fH f (p ^ (k + 1 - j)) b₂ (p ^ j) (UpperHalfPlane.ofComplex (hArg 1 b₁ p z)) =
        ∑ b ∈ Finset.range (p ^ (k + 2)), fH f 1 b (p ^ (k + 2)) z +
        (p : ℂ) * ∑ j ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (p ^ j),
          fH f (p ^ (k - j)) b (p ^ j) z := by
    rw [Finset.sum_comm, Finset.sum_range_succ (n := k + 1), add_comm]; congr 1
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun q _ ↦ q.1 + p * q.2)
        (fun q hq ↦ by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
          rw [Finset.mem_range, pow_succ']; nlinarith [hq.1, hq.2])
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq₁ hq₂
          have h1 : q₁.1 = q₂.1 := by
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq₁.1, Nat.mod_eq_of_lt hq₂.1]
              using congrArg (· % p) heq
          rw [h1] at heq
          exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hp_pos (Nat.add_left_cancel heq)))
        (fun r hr ↦ by
          rw [Finset.mem_range, pow_succ'] at hr
          exact ⟨(r % p, r / p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hp_pos),
            Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hr)⟩, Nat.mod_add_div r p⟩)
        (fun q _ ↦ by
          rw [Nat.sub_self, pow_zero, fH, fH, Function.comp_apply, Function.comp_apply,
            hArg_comp one_pos hp_pos (pow_pos hp_pos _), one_mul, one_mul, ← pow_succ'])
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hconst : ∀ b₁ ∈ Finset.range p,
          ∑ b₂ ∈ Finset.range (p ^ j),
              fH f (p ^ (k + 1 - j)) b₂ (p ^ j) (UpperHalfPlane.ofComplex (hArg 1 b₁ p z)) =
            ∑ b ∈ Finset.range (p ^ j), fH f (p ^ (k - j)) b (p ^ j) z := fun b₁ _ ↦ by
        have hstep : ∀ b₂ : ℕ,
            fH f (p ^ (k + 1 - j)) b₂ (p ^ j) (UpperHalfPlane.ofComplex (hArg 1 b₁ p z)) =
              fH f (p ^ (k - j)) ((b₂ + p ^ (k - j) * b₁) % p ^ j) (p ^ j) z := fun b₂ ↦ by
          rw [fH, Function.comp_apply, hArg_comp one_pos hp_pos (pow_pos hp_pos j)]
          have harg : hArg (1 * p ^ (k + 1 - j)) (p ^ (k + 1 - j) * b₁ + p * b₂) (p * p ^ j) z =
              hArg (p ^ (k - j)) (b₂ + p ^ (k - j) * b₁) (p ^ j) z := by
            unfold hArg; rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
            push_cast; field_simp [hp0]; ring
          change (f ∘ UpperHalfPlane.ofComplex) _ = _; rw [harg]
          exact fH_mod hf (pow_pos hp_pos _) (pow_pos hp_pos j) _ z
        simp_rw [hstep]
        exact sum_range_mod_add (pow_pos hp_pos j) (p ^ (k - j) * b₁)
          (fun b ↦ fH f (p ^ (k - j)) b (p ^ j) z)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ((Real.sqrt (p ^ (k + 2) : ℕ) : ℝ) : ℂ)⁻¹ *
      (∑ j ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (p ^ j),
          fH f (p ^ (k + 1 - j)) b (p ^ j) (UpperHalfPlane.ofComplex (hArg p 0 1 z)) +
        ∑ b₁ ∈ Finset.range p, ∑ j ∈ Finset.range (k + 2), ∑ b₂ ∈ Finset.range (p ^ j),
          fH f (p ^ (k + 1 - j)) b₂ (p ^ j) (UpperHalfPlane.ofComplex (hArg 1 b₁ p z))) = _
  rw [hterm1, hterm2, maassHeckeOp_prime_pow_sum hp (k + 2) f z,
    maassHeckeOp_prime_pow_sum hp k f z, Finset.sum_range_succ (n := k + 2)]
  simp only [Nat.sub_self, pow_zero]
  rw [← add_assoc, mul_add, ← mul_assoc, hsqrt2]

private lemma maassHeckeOp_finset_sum {ι : Type*} (n : ℕ) (s : Finset ι) (g : ι → ℍ → ℂ) (z : ℍ) :
    maassHeckeOp n (fun w ↦ ∑ i ∈ s, g i w) z = ∑ i ∈ s, maassHeckeOp n (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maassHeckeOp_def]
  | @insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, g i w) = g a + (fun w ↦ ∑ i ∈ s, g i w) by
      ext w; simp [Finset.sum_insert ha], maassHeckeOp_add, Finset.sum_insert ha, ih]

private lemma maassHeckeOp_prime_pow_comp {p : ℕ} (hp : p.Prime) (r s : ℕ) {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z) (z : ℍ) :
    maassHeckeOp (p ^ r) (maassHeckeOp (p ^ s) f) z =
      ∑ d ∈ (Nat.gcd (p ^ r) (p ^ s)).divisors, maassHeckeOp (p ^ r * p ^ s / d ^ 2) f z := by
  have h1f : maassHeckeOp 1 f = f := funext (maassHeckeOp_one f)
  suffices h : maassHeckeOp (p ^ r) (maassHeckeOp (p ^ s) f) z =
      ∑ i ∈ Finset.range (min r s + 1), maassHeckeOp (p ^ (r + s - 2 * i)) f z by
    have hgcd : Nat.gcd (p ^ r) (p ^ s) = p ^ min r s := by
      rcases le_total r s with hle | hle
      · rw [min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)]
      · rw [min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)]
    rw [h, hgcd, Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hile : i ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Function.Embedding.coeFn_mk]
    rw [← pow_add, ← pow_mul, mul_comm i 2, Nat.pow_div (by omega) hp.pos]
  induction r using Nat.strong_induction_on generalizing s z with
  | ind r ih =>
    match r with
    | 0 => simp
    | 1 =>
      match s with
      | 0 => simp [h1f]
      | s + 1 =>
        rw [pow_one, maassHeckeOp_prime_comp_prime_pow hp s hf z,
          min_eq_left (Nat.succ_le_succ (Nat.zero_le s)), Finset.sum_range_succ,
          Finset.sum_range_one, show 1 + (s + 1) = s + 2 by omega,
          show s + 2 - 2 * 0 = s + 2 by omega, show s + 2 - 2 * 1 = s by omega]
    | r + 2 =>
      match s with
      | 0 => simp [h1f]
      | s + 1 =>
        have hrec : maassHeckeOp (p ^ (r + 2)) (maassHeckeOp (p ^ (s + 1)) f) z =
            maassHeckeOp p (maassHeckeOp (p ^ (r + 1)) (maassHeckeOp (p ^ (s + 1)) f)) z -
              maassHeckeOp (p ^ r) (maassHeckeOp (p ^ (s + 1)) f) z := by
          rw [maassHeckeOp_prime_comp_prime_pow hp r (maassHeckeOp_vadd_one (p ^ (s + 1)) hf) z]
          ring
        have hfun1 : maassHeckeOp (p ^ (r + 1)) (maassHeckeOp (p ^ (s + 1)) f) =
            fun w ↦ ∑ i ∈ Finset.range (min (r + 1) (s + 1) + 1),
              maassHeckeOp (p ^ (r + 1 + (s + 1) - 2 * i)) f w := by
          ext w; exact ih (r + 1) (by omega) (s + 1) w
        have hstep : ∀ i : ℕ, 2 * i < r + 1 + (s + 1) →
            maassHeckeOp p (maassHeckeOp (p ^ (r + 1 + (s + 1) - 2 * i)) f) z =
              maassHeckeOp (p ^ (r + 2 + (s + 1) - 2 * i)) f z +
                maassHeckeOp (p ^ (r + (s + 1) - 2 * i)) f z := fun i hi ↦ by
          set m := r + 1 + (s + 1) - 2 * i - 1
          rw [show r + 1 + (s + 1) - 2 * i = m + 1 by omega,
            show r + 2 + (s + 1) - 2 * i = m + 2 by omega,
            show r + (s + 1) - 2 * i = m by omega]
          exact maassHeckeOp_prime_comp_prime_pow hp m hf z
        rw [hrec, hfun1, maassHeckeOp_finset_sum, ih r (by omega) (s + 1) z]
        rcases lt_trichotomy (r + 1) (s + 1) with hlt | heq | hgt
        · rw [Nat.min_eq_left hlt.le, Nat.min_eq_left (by omega), Nat.min_eq_left hlt,
            Finset.sum_congr rfl fun i hi ↦ hstep i (by have := Finset.mem_range.mp hi; omega),
            Finset.sum_add_distrib,
            Finset.sum_range_succ (f := fun x ↦ maassHeckeOp (p ^ (r + (s + 1) - 2 * x)) f z)
              (n := r + 1),
            Finset.sum_range_succ (f := fun x ↦ maassHeckeOp (p ^ (r + 2 + (s + 1) - 2 * x)) f z)
              (n := r + 2),
            show r + (s + 1) - 2 * (r + 1) = r + 2 + (s + 1) - 2 * (r + 2) by omega]; ring
        · have hsr : s = r := by omega
          subst hsr
          rw [min_self, Nat.min_eq_left (Nat.le_succ s), Nat.min_eq_right (Nat.le_succ _),
            Finset.sum_range_succ (n := s + 1), show s + 1 + (s + 1) - 2 * (s + 1) = 0 by omega,
            pow_zero, h1f,
            Finset.sum_congr rfl fun i hi ↦ hstep i (by have := Finset.mem_range.mp hi; omega),
            Finset.sum_add_distrib, Finset.sum_range_succ (n := s + 1),
            show s + 2 + (s + 1) - 2 * (s + 1) = 1 by omega, pow_one]; ring
        · rw [Nat.min_eq_right hgt.le, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
            Finset.sum_congr rfl fun i hi ↦ hstep i (by have := Finset.mem_range.mp hi; omega),
            Finset.sum_add_distrib]; ring

/-- Full composition law for weight-`0` Hecke operators on `1`-periodic functions:
`T_m (T_n f) z = ∑_{d ∣ gcd(m, n)} T_{m * n / d²} f z`. -/
theorem maassHeckeOp_comp {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z) (z : ℍ) :
    maassHeckeOp m (maassHeckeOp n f) z =
      ∑ d ∈ (Nat.gcd m n).divisors, maassHeckeOp (m * n / d ^ 2) f z := by
  induction hprod : m * n using Nat.strong_induction_on generalizing m n z with
  | ind k ih =>
    by_cases hk1 : k = 1
    · have hm1 := Nat.eq_one_of_mul_eq_one_right (hprod.trans hk1)
      have hn1 := Nat.eq_one_of_mul_eq_one_left (hprod.trans hk1)
      subst hm1 hn1 hk1; simp
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    set r := m.factorization p; set s := n.factorization p
    set m' := m / p ^ r; set n' := n / p ^ s
    have hm_eq : m = p ^ r * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
    have hn_eq : n = p ^ s * n' := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
    have hm'_pos := Nat.div_pos (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) (pow_pos hp.pos r)
    have hn'_pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) (pow_pos hp.pos s)
    have hnot_m' := Nat.not_dvd_ordCompl hp hm.ne'
    have hnot_n' := Nat.not_dvd_ordCompl hp hn.ne'
    have hcop_rm' := (hp.coprime_iff_not_dvd.mpr hnot_m').pow_left r
    have hcop_sn' := (hp.coprime_iff_not_dvd.mpr hnot_n').pow_left s
    have hcop_m's := (hp.coprime_iff_not_dvd.mpr hnot_m').symm.pow_right s
    have hcop_rn' := (hp.coprime_iff_not_dvd.mpr hnot_n').pow_left r
    have hcop_pq : Nat.Coprime (p ^ (r + s)) (m' * n') :=
      ((hp.coprime_iff_not_dvd.mpr hnot_m').mul_right
        (hp.coprime_iff_not_dvd.mpr hnot_n')).pow_left _
    have hrs_pos : 0 < r + s := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      have hpmn : p ∣ m' * n' := by
        rw [hm_eq, hn_eq, hr0, hs0, pow_zero, one_mul, one_mul] at hprod; exact hprod ▸ hpk
      exact (hp.dvd_mul.mp hpmn).elim hnot_m' hnot_n'
    have hlt : m' * n' < k := by
      rw [← hprod, hm_eq, hn_eq]
      calc m' * n' = 1 * (m' * n') := (one_mul _).symm
        _ < p ^ (r + s) * (m' * n') :=
            Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt hrs_pos.ne')
              (Nat.mul_pos hm'_pos hn'_pos)
        _ = p ^ r * m' * (p ^ s * n') := by rw [pow_add]; ring
    have h1 : maassHeckeOp m (maassHeckeOp n f) z =
        maassHeckeOp (p ^ r) (maassHeckeOp (p ^ s) (maassHeckeOp m' (maassHeckeOp n' f))) z := by
      have hTn : maassHeckeOp n f = maassHeckeOp (p ^ s) (maassHeckeOp n' f) := by
        ext w; rw [hn_eq, ← maassHeckeOp_mul_of_coprime hcop_sn' hf w]
      have hTc : maassHeckeOp m' (maassHeckeOp (p ^ s) (maassHeckeOp n' f)) =
          maassHeckeOp (p ^ s) (maassHeckeOp m' (maassHeckeOp n' f)) := by
        ext w
        rw [maassHeckeOp_mul_of_coprime hcop_m's (maassHeckeOp_vadd_one n' hf) w,
          mul_comm m' (p ^ s),
          ← maassHeckeOp_mul_of_coprime hcop_m's.symm (maassHeckeOp_vadd_one n' hf) w]
      rw [hm_eq, ← maassHeckeOp_mul_of_coprime hcop_rm' (maassHeckeOp_vadd_one n hf) z, hTn, hTc]
    have h2 : maassHeckeOp m' (maassHeckeOp n' f) =
        fun w ↦ ∑ d₂ ∈ (Nat.gcd m' n').divisors, maassHeckeOp (m' * n' / d₂ ^ 2) f w := by
      ext w; exact ih (m' * n') hlt hm'_pos hn'_pos w rfl
    rw [h1, maassHeckeOp_prime_pow_comp hp r s
      (maassHeckeOp_vadd_one m' (maassHeckeOp_vadd_one n' hf)) z, h2]
    have hstep : ∀ d₁ ∈ (Nat.gcd (p ^ r) (p ^ s)).divisors,
        maassHeckeOp (p ^ r * p ^ s / d₁ ^ 2)
            (fun w ↦ ∑ d₂ ∈ (Nat.gcd m' n').divisors, maassHeckeOp (m' * n' / d₂ ^ 2) f w) z =
          ∑ d₂ ∈ (Nat.gcd m' n').divisors, maassHeckeOp (m * n / (d₁ * d₂) ^ 2) f z := by
      intro d₁ hd₁; rw [maassHeckeOp_finset_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hd₁_dvd : d₁ ^ 2 ∣ p ^ r * p ^ s := pow_two d₁ ▸ mul_dvd_mul
        ((Nat.dvd_of_mem_divisors hd₁).trans (Nat.gcd_dvd_left _ _))
        ((Nat.dvd_of_mem_divisors hd₁).trans (Nat.gcd_dvd_right _ _))
      have hd₂_dvd : d₂ ^ 2 ∣ m' * n' := pow_two d₂ ▸ mul_dvd_mul
        ((Nat.dvd_of_mem_divisors hd₂).trans (Nat.gcd_dvd_left _ _))
        ((Nat.dvd_of_mem_divisors hd₂).trans (Nat.gcd_dvd_right _ _))
      have hd₁_dvd' : p ^ r * p ^ s / d₁ ^ 2 ∣ p ^ (r + s) := by
        rw [pow_add]; exact Nat.div_dvd_of_dvd hd₁_dvd
      have hcop_sub : Nat.Coprime (p ^ r * p ^ s / d₁ ^ 2) (m' * n' / d₂ ^ 2) :=
        (hcop_pq.coprime_dvd_left hd₁_dvd').coprime_dvd_right (Nat.div_dvd_of_dvd hd₂_dvd)
      rw [maassHeckeOp_mul_of_coprime hcop_sub hf z]; congr 1
      have hd12 : 0 < (d₁ * d₂) ^ 2 :=
        pow_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂)) 2
      refine (Nat.div_eq_of_eq_mul_left hd12 ?_).symm
      calc m * n = (p ^ r * p ^ s) * (m' * n') := by rw [hm_eq, hn_eq]; ring
        _ = (p ^ r * p ^ s / d₁ ^ 2 * d₁ ^ 2) * (m' * n' / d₂ ^ 2 * d₂ ^ 2) := by
            rw [Nat.div_mul_cancel hd₁_dvd, Nat.div_mul_cancel hd₂_dvd]
        _ = (p ^ r * p ^ s / d₁ ^ 2) * (m' * n' / d₂ ^ 2) * (d₁ * d₂) ^ 2 := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
    have hcop_gcd : Nat.Coprime (Nat.gcd (p ^ r) (p ^ s)) (Nat.gcd m' n') :=
      (hcop_rm'.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
    have hgcd_eq : Nat.gcd m n = Nat.gcd (p ^ r) (p ^ s) * Nat.gcd m' n' := by
      refine Nat.dvd_antisymm ?_ (hcop_gcd.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_gcd (hm_eq ▸ (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
          (hn_eq ▸ (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)))
        (Nat.dvd_gcd (hm_eq ▸ (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))
          (hn_eq ▸ (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))))
      have hgm : Nat.gcd m n ∣ p ^ r * m' := hm_eq ▸ Nat.gcd_dvd_left m n
      have hgn : Nat.gcd m n ∣ p ^ s * n' := hn_eq ▸ Nat.gcd_dvd_right m n
      rw [← (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop_rm').mpr hgm]
      exact mul_dvd_mul
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
          ((hcop_rn'.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
            ((Nat.gcd_dvd_left _ _).trans hgn)))
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
          ((hcop_m's.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_left
            ((Nat.gcd_dvd_left _ _).trans hgn)))
    rw [← hprod, hgcd_eq]
    exact sum_divisors_mul_of_coprime (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos r)).ne'
      (Nat.gcd_pos_of_pos_left _ hm'_pos).ne' hcop_gcd (fun d ↦ maassHeckeOp (m * n / d ^ 2) f z)

/-- Commutativity of weight-`0` Hecke operators on `1`-periodic functions. -/
theorem maassHeckeOp_comm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z) (z : ℍ) :
    maassHeckeOp m (maassHeckeOp n f) z = maassHeckeOp n (maassHeckeOp m f) z := by
  rw [maassHeckeOp_comp hm hn hf z, maassHeckeOp_comp hn hm hf z, Nat.gcd_comm, mul_comm m n]

/-! ### Endomorphism Closure on Maass Forms and Maass Cusp Forms -/

private lemma isSmooth_affine_comp {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    IsSmoothOnUpperHalfPlane
      (fun w : ℍ ↦ f ⟨(a : ℂ) * (w : ℂ) + (b : ℂ), im_affine_pos ha b w⟩) := by
  rw [isSmoothOnUpperHalfPlane_iff] at hf ⊢
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (a : ℂ) * w + (b : ℂ))
      {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun w hw ↦ by
    change 0 < ((a : ℂ) * w + (b : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]; exact mul_pos ha hw
  refine (hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hmaps).congr
    fun w hw ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, id_eq]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hmaps hw)]

private lemma isSmooth_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsSmoothOnUpperHalfPlane (F i)) :
    IsSmoothOnUpperHalfPlane (fun w ↦ ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isSmoothOnUpperHalfPlane_iff _).mpr contDiffOn_const
  | @insert i s hi ih =>
    rw [isSmoothOnUpperHalfPlane_iff,
      show (fun w ↦ ∑ j ∈ insert i s, F j w) = F i + (fun w ↦ ∑ j ∈ s, F j w) by
        ext w; simp [Finset.sum_insert hi]]
    exact ContDiffOn.add ((isSmoothOnUpperHalfPlane_iff _).mp (hF i (Finset.mem_insert_self i s)))
      ((isSmoothOnUpperHalfPlane_iff _).mp (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

/-- Weight-`0` Hecke operators preserve smoothness (`C^∞`) on `ℍ`. -/
theorem IsSmoothOnUpperHalfPlane.maassHeckeOp (n : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.maassHeckeOp n f) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : ModularForm.maassHeckeOp 0 f = fun _ ↦ 0 := by ext w; simp
    rw [h0, isSmoothOnUpperHalfPlane_iff]; exact contDiffOn_const
  have hS_t : ∀ d ∈ n.divisors, ∀ b : ℕ, IsSmoothOnUpperHalfPlane (fH f (n / d) b d) :=
    fun d hd b ↦ by
      rw [fH_eq_affine f (div_pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) b]
      exact isSmooth_affine_comp hf (div_pos (Nat.cast_pos.mpr (div_pos_of_mem_divisors hd))
        (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))) _
  have hS_i : ∀ d ∈ n.divisors,
      IsSmoothOnUpperHalfPlane (fun w ↦ ∑ b ∈ Finset.range d, fH f (n / d) b d w) :=
    fun d hd ↦ isSmooth_finset_sum (Finset.range d) (fun b ↦ fH f (n / d) b d)
      fun b _ ↦ hS_t d hd b
  have hfun : ModularForm.maassHeckeOp n f = ((Real.sqrt n : ℝ) : ℂ)⁻¹ •
      (fun w ↦ ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d w) := by ext w; rfl
  rw [hfun, isSmoothOnUpperHalfPlane_iff]
  exact contDiffOn_const.smul
    ((isSmoothOnUpperHalfPlane_iff _).mp (isSmooth_finset_sum n.divisors _ hS_i))

private lemma im_hArg_bounds {n d : ℕ} (hd : d ∈ n.divisors) (b : ℕ) (z : ℍ) :
    z.im / (n : ℝ) ≤ (hArg (n / d) b d z).im ∧ (hArg (n / d) b d z).im ≤ (n : ℝ) * z.im := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have ha_pos : 0 < n / d := div_pos_of_mem_divisors hd
  have hd_le : (d : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors hd)
  have ha_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n d
  have ha_ge1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast ha_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have him : (hArg (n / d) b d z).im = (((n / d : ℕ) : ℝ) / (d : ℝ)) * z.im := by
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [show hArg (n / d) b d z =
        ((((n / d : ℕ) : ℝ) / (d : ℝ) : ℝ) : ℂ) * (z : ℂ) + (((b : ℝ) / (d : ℝ) : ℝ) : ℂ)
      by unfold hArg; push_cast; field_simp [hd0],
      Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]; rfl
  rw [him]
  refine ⟨?_, ?_⟩
  · rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ z.im_pos.le
    rw [inv_eq_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hd_pos)]
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ z.im_pos.le
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
    nlinarith

/-- Weight-`0` Hecke operators preserve polynomial growth at `i∞`. -/
theorem HasPolynomialGrowthAtInfty.maassHeckeOp (n : ℕ) {f : ℍ → ℂ}
    (hf : HasPolynomialGrowthAtInfty f) :
    HasPolynomialGrowthAtInfty (ModularForm.maassHeckeOp n f) := by
  rw [hasPolynomialGrowthAtInfty_def] at hf ⊢
  by_cases hn : n = 0
  · subst hn; exact ⟨0, 0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨C, N, Y, hC, hY, hle⟩ := hf
  set K : ℝ := ((∑ d ∈ n.divisors, d : ℕ) : ℝ)
  refine ⟨(Real.sqrt n)⁻¹ * K * C * (n : ℝ) ^ N, N, (n : ℝ) * Y, by positivity, by positivity,
    fun z hz ↦ ?_⟩
  have hnorm_pref : ‖((Real.sqrt n : ℝ) : ℂ)⁻¹‖ = (Real.sqrt n)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [maassHeckeOp_def, norm_mul, hnorm_pref]
  have hsum : ‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖ ≤
      K * (C * ((n : ℝ) * z.im) ^ N) := by
    calc ‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖
        ≤ ∑ d ∈ n.divisors, ‖∑ b ∈ Finset.range d, fH f (n / d) b d z‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, ‖fH f (n / d) b d z‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ d ∈ n.divisors, ∑ _ ∈ Finset.range d, (C * ((n : ℝ) * z.im) ^ N) := by
          refine Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have him := im_hArg_pos (div_pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) b z
          set w : ℍ := ⟨hArg (n / d) b d z, him⟩
          have hw_im : w.im = (hArg (n / d) b d z).im := rfl
          have ⟨hlo, hhi⟩ := im_hArg_bounds hd b z
          have hwY : Y ≤ w.im := by
            rw [hw_im]
            have h1 : Y ≤ z.im / (n : ℝ) :=
              (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
            exact h1.trans hlo
          rw [fH, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
          exact (hle w hwY).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ w.im_pos.le (hw_im ▸ hhi) N) hC)
      _ = K * (C * ((n : ℝ) * z.im) ^ N) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, K,
            Nat.cast_sum]
  calc (Real.sqrt n)⁻¹ * ‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖
      ≤ (Real.sqrt n)⁻¹ * (K * (C * ((n : ℝ) * z.im) ^ N)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Real.sqrt n)⁻¹ * K * C * (n : ℝ) ^ N * z.im ^ N := by rw [mul_pow]; ring

/-- Weight-`0` Hecke operators preserve rapid decay at `i∞`. -/
theorem HasRapidDecayAtInfty.maassHeckeOp (n : ℕ) {f : ℍ → ℂ}
    (hf : HasRapidDecayAtInfty f) : HasRapidDecayAtInfty (ModularForm.maassHeckeOp n f) := by
  rw [hasRapidDecayAtInfty_def] at hf ⊢
  by_cases hn : n = 0
  · subst hn; intro N; exact ⟨0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  intro N
  obtain ⟨C, Y, hC, hY, hle⟩ := hf N
  set K : ℝ := ((∑ d ∈ n.divisors, d : ℕ) : ℝ)
  refine ⟨(Real.sqrt n)⁻¹ * K * (n : ℝ) ^ N * C, (n : ℝ) * Y, by positivity, by positivity,
    fun z hz ↦ ?_⟩
  have hnorm_pref : ‖((Real.sqrt n : ℝ) : ℂ)⁻¹‖ = (Real.sqrt n)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [maassHeckeOp_def, norm_mul, hnorm_pref]
  have hsum : ‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖ * z.im ^ N ≤
      K * ((n : ℝ) ^ N * C) := by
    calc ‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖ * z.im ^ N
        ≤ (∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, ‖fH f (n / d) b d z‖) * z.im ^ N :=
          mul_le_mul_of_nonneg_right
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
            (pow_nonneg z.im_pos.le N)
      _ = ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, ‖fH f (n / d) b d z‖ * z.im ^ N := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ d ∈ n.divisors, ∑ _ ∈ Finset.range d, ((n : ℝ) ^ N * C) := by
          refine Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have him := im_hArg_pos (div_pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) b z
          set w : ℍ := ⟨hArg (n / d) b d z, him⟩
          have hw_im : w.im = (hArg (n / d) b d z).im := rfl
          have ⟨hlo, _⟩ := im_hArg_bounds hd b z
          have hwY : Y ≤ w.im := by
            rw [hw_im]
            have h1 : Y ≤ z.im / (n : ℝ) :=
              (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
            exact h1.trans hlo
          have hzim_le : z.im ≤ (n : ℝ) * w.im := by
            rw [hw_im]
            exact ((div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hlo).trans_eq (mul_comm _ _)
          rw [fH, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
          calc ‖f w‖ * z.im ^ N
              ≤ ‖f w‖ * ((n : ℝ) * w.im) ^ N :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z.im_pos.le hzim_le N) (norm_nonneg _)
            _ = (n : ℝ) ^ N * (‖f w‖ * w.im ^ N) := by rw [mul_pow]; ring
            _ ≤ (n : ℝ) ^ N * C := mul_le_mul_of_nonneg_left (hle w hwY) (by positivity)
      _ = K * ((n : ℝ) ^ N * C) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, K,
            Nat.cast_sum]
  calc (Real.sqrt n)⁻¹ * ‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖ * z.im ^ N
      = (Real.sqrt n)⁻¹ *
          (‖∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, fH f (n / d) b d z‖ * z.im ^ N) :=
        by ring
    _ ≤ (Real.sqrt n)⁻¹ * (K * ((n : ℝ) ^ N * C)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Real.sqrt n)⁻¹ * K * (n : ℝ) ^ N * C := by ring

private lemma intervalIntegrable_of_periodic_one {g : ℝ → ℂ} (hper : Function.Periodic g 1)
    (h01 : IntervalIntegrable g volume 0 1) (u v : ℝ) : IntervalIntegrable g volume u v := by
  have hint_unit (k : ℤ) : IntervalIntegrable g volume (k : ℝ) ((k : ℝ) + 1) := by
    have hshift := h01.comp_add_right (-(k : ℝ))
    have heq : (fun x : ℝ ↦ g (x + -(k : ℝ))) = g := by
      ext x; simpa [mul_one, sub_eq_add_neg] using hper.int_mul (-k) x
    rw [heq, sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm (1 : ℝ)] at hshift
    exact hshift
  have hint_nat (k : ℤ) (m : ℕ) : IntervalIntegrable g volume (k : ℝ) ((k : ℝ) + (m : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      have hk := hint_unit (k + (m : ℤ))
      push_cast at hk ⊢
      simpa [add_assoc] using hk
  set k : ℤ := ⌊min u v⌋
  set m : ℕ := (⌈max u v⌉ - k).toNat
  have hk_le : (k : ℝ) ≤ min u v := Int.floor_le (min u v)
  have hle_km : max u v ≤ (k : ℝ) + (m : ℝ) := by
    have hle_ceil : max u v ≤ (⌈max u v⌉ : ℝ) := Int.le_ceil (max u v)
    have hsub_nonneg : (0 : ℤ) ≤ ⌈max u v⌉ - k := by
      have : (k : ℝ) ≤ (⌈max u v⌉ : ℝ) :=
        hk_le.trans ((min_le_max).trans hle_ceil)
      exact sub_nonneg.mpr (by exact_mod_cast this)
    have hm_eq : (m : ℝ) = ((⌈max u v⌉ - k : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hsub_nonneg
    rw [hm_eq]; push_cast; linarith
  refine (hint_nat k m).mono_set ?_
  rw [Set.uIcc_of_le (show (k : ℝ) ≤ (k : ℝ) + (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])]
  exact Set.uIcc_subset_Icc
    ⟨hk_le.trans (min_le_left _ _), (le_max_left _ _).trans hle_km⟩
    ⟨hk_le.trans (min_le_right _ _), (le_max_right _ _).trans hle_km⟩

/-- Weight-`0` Hecke operators preserve vanishing zeroth Fourier mode on `1`-periodic functions. -/
theorem HasZeroConstantTermAtInfty.maassHeckeOp (n : ℕ) {f : ℍ → ℂ}
    (hf_per : ∀ z : ℍ, f ((1 : ℝ) +ᵥ z) = f z) (hf0 : HasZeroConstantTermAtInfty f) :
    HasZeroConstantTermAtInfty (ModularForm.maassHeckeOp n f) := by
  rw [hasZeroConstantTermAtInfty_def] at hf0 ⊢
  by_cases hn : n = 0
  · subst hn; intro y _; refine ⟨?_, ?_⟩
    · have h0 : (fun x : ℝ ↦
          (ModularForm.maassHeckeOp 0 f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) =
          fun _ ↦ 0 := by ext x; simp
      rw [h0]; exact intervalIntegrable_const
    · have h0 : (fun x : ℝ ↦
          (ModularForm.maassHeckeOp 0 f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) =
          fun _ ↦ 0 := by ext x; simp
      rw [h0]; simp
  intro y hy
  have hpiece : ∀ d ∈ n.divisors,
      (∀ b ∈ Finset.range d, IntervalIntegrable
        (fun x : ℝ ↦ (fH f (n / d) b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I))
        volume 0 1) ∧
      ∑ b ∈ Finset.range d, ∫ x in (0 : ℝ)..1,
        (fH f (n / d) b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have ha_pos : 0 < n / d := div_pos_of_mem_divisors hd
    set a : ℕ := n / d
    set c : ℝ := (a : ℝ) / (d : ℝ)
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hd_pos)
    have hy' : 0 < c * y := mul_pos hc_pos hy
    set g : ℝ → ℂ := fun u ↦ (f ∘ UpperHalfPlane.ofComplex) ((u : ℂ) + ((c * y : ℝ) : ℂ) * I)
    have hg_per : Function.Periodic g 1 := fun u ↦ by
      dsimp only [g, Function.comp_apply]
      have h1 : 0 < (((u + 1 : ℝ) : ℂ) + ((c * y : ℝ) : ℂ) * I).im := by simp [hy']
      have h2 : 0 < ((u : ℂ) + ((c * y : ℝ) : ℂ) * I).im := by simp [hy']
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h1, UpperHalfPlane.ofComplex_apply_of_im_pos h2]
      have hshift : (⟨((u + 1 : ℝ) : ℂ) + ((c * y : ℝ) : ℂ) * I, h1⟩ : ℍ) =
          (1 : ℝ) +ᵥ ⟨(u : ℂ) + ((c * y : ℝ) : ℂ) * I, h2⟩ := by
        apply UpperHalfPlane.ext; push_cast; simp; ring
      rw [hshift, hf_per]
    obtain ⟨hg01, hg_zero⟩ := hf0 (c * y) hy'
    have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v :=
      intervalIntegrable_of_periodic_one hg_per hg01
    have hrew (b : ℕ) (x : ℝ) :
        (fH f a b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) =
          g (c * x + (b : ℝ) / (d : ℝ)) := by
      have hxy : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      simp only [Function.comp_apply, fH, UpperHalfPlane.ofComplex_apply_of_im_pos hxy, g]
      congr 2; unfold hArg
      change ((a : ℂ) * ((x : ℂ) + (y : ℂ) * I) + (b : ℂ)) / (d : ℂ) =
        ((c * x + (b : ℝ) / (d : ℝ) : ℝ) : ℂ) + ((c * y : ℝ) : ℂ) * I
      simp only [c]; push_cast; field_simp [hd0]; ring
    refine ⟨fun b _ ↦ ?_, ?_⟩
    · simp_rw [hrew b]
      have h1 : IntervalIntegrable (fun u : ℝ ↦ g (u + (b : ℝ) / (d : ℝ)))
          volume (c * 0) (c * 1) := by
        simpa [add_sub_cancel_right] using
          (hg_int (c * 0 + (b : ℝ) / (d : ℝ)) (c * 1 + (b : ℝ) / (d : ℝ))).comp_add_right
            ((b : ℝ) / (d : ℝ))
      simpa [hc_pos.ne'] using h1.comp_mul_left (c := c)
    · have hterm (b : ℕ) : ∫ x in (0 : ℝ)..1,
          (fH f a b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) =
          (c⁻¹ : ℝ) • ∑ j ∈ Finset.range a,
            ∫ u in (((b + j : ℕ) : ℝ) / (d : ℝ))..(((b + j + 1 : ℕ) : ℝ) / (d : ℝ)), g u := by
        simp_rw [hrew b]
        rw [intervalIntegral.integral_comp_mul_add (f := g) hc_pos.ne' ((b : ℝ) / (d : ℝ))]
        congr 1
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun j : ℕ ↦ ((b + j : ℕ) : ℝ) / (d : ℝ)) (n := a) (f := g)
          (fun k _ ↦ hg_int _ _)
        have hsum' : ∑ j ∈ Finset.range a,
            ∫ u in (((b + j : ℕ) : ℝ) / (d : ℝ))..(((b + j + 1 : ℕ) : ℝ) / (d : ℝ)), g u =
            ∫ u in (((b + 0 : ℕ) : ℝ) / (d : ℝ))..(((b + a : ℕ) : ℝ) / (d : ℝ)), g u := by
          simpa only [Nat.add_assoc] using hsum
        rw [hsum']; congr 1
        · simp
        · simp only [c]; push_cast; ring
      simp_rw [hterm, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner (j : ℕ) : ∑ b ∈ Finset.range d,
          ∫ u in (((b + j : ℕ) : ℝ) / (d : ℝ))..(((b + j + 1 : ℕ) : ℝ) / (d : ℝ)), g u = 0 := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun b : ℕ ↦ ((j + b : ℕ) : ℝ) / (d : ℝ)) (n := d) (f := g)
          (fun k _ ↦ hg_int _ _)
        have hcongr : ∑ b ∈ Finset.range d,
            ∫ u in (((b + j : ℕ) : ℝ) / (d : ℝ))..(((b + j + 1 : ℕ) : ℝ) / (d : ℝ)), g u =
            ∑ b ∈ Finset.range d,
              ∫ u in (((j + b : ℕ) : ℝ) / (d : ℝ))..(((j + (b + 1) : ℕ) : ℝ) / (d : ℝ)), g u :=
          Finset.sum_congr rfl fun b _ ↦ by
            congr 1 <;> [rw [Nat.add_comm b j]; rw [show b + j + 1 = j + (b + 1) by omega]]
        rw [hcongr, hsum]
        have heq_end : ((j + d : ℕ) : ℝ) / (d : ℝ) = ((j + 0 : ℕ) : ℝ) / (d : ℝ) + 1 := by
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          push_cast; field_simp [hd0]; ring
        rw [heq_end, hg_per.intervalIntegral_add_eq _ 0, zero_add]
        exact hg_zero
      rw [Finset.sum_eq_zero fun j _ ↦ hinner j, smul_zero]
  have hfun_eq : (fun x : ℝ ↦
      (ModularForm.maassHeckeOp n f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) =
      fun x : ℝ ↦ ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
        ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d,
          (fH f (n / d) b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) := by
    ext x; rfl
  have hint_sum : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (F i) volume 0 1) →
      IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, F i x) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, ∑ i ∈ s, F i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, F i x := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hsub := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
      have hi_int := hF i (Finset.mem_insert_self i s)
      have hrew_s : (fun x : ℝ ↦ ∑ j ∈ insert i s, F j x) =
          fun x : ℝ ↦ F i x + ∑ j ∈ s, F j x := by ext x; simp [Finset.sum_insert hi]
      refine ⟨hrew_s ▸ hi_int.add hsub.1, ?_⟩
      rw [hrew_s, intervalIntegral.integral_add hi_int hsub.1, Finset.sum_insert hi, hsub.2]
  have hint_inner (d : ℕ) (hd : d ∈ n.divisors) :
      IntervalIntegrable (fun x : ℝ ↦ ∑ b ∈ Finset.range d,
        (fH f (n / d) b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) volume 0 1 :=
    (hint_sum (Finset.range d) _ (hpiece d hd).1).1
  have houter := hint_sum n.divisors
    (fun d x ↦ ∑ b ∈ Finset.range d,
      (fH f (n / d) b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I)) hint_inner
  refine ⟨?_, ?_⟩
  · rw [hfun_eq]; exact houter.1.const_mul _
  · rw [hfun_eq, intervalIntegral.integral_const_mul, houter.2]
    have hzero_d : ∀ d ∈ n.divisors,
        ∫ x in (0 : ℝ)..1, ∑ b ∈ Finset.range d,
          (fH f (n / d) b d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (y : ℂ) * I) = 0 := fun d hd ↦ by
      rw [(hint_sum (Finset.range d) _ (hpiece d hd).1).2]
      exact (hpiece d hd).2
    rw [Finset.sum_eq_zero hzero_d, mul_zero]

private lemma isPeriodic_one_of_gamma0_inv {N : ℕ} {f : ℍ → ℂ}
    (hf : IsGroupInvariant ((Gamma0 N).map (mapGL ℝ)) f) (z : ℍ) : f ((1 : ℝ) +ᵥ z) = f z := by
  have hsmul : mapGL ℝ ModularGroup.T • z = (1 : ℝ) +ᵥ z := by
    apply UpperHalfPlane.ext
    have hM (i j : Fin 2) : (mapGL ℝ ModularGroup.T : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (ModularGroup.T i j : ℝ) := by simp [mapGL_coe_matrix]
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.num, UpperHalfPlane.denom,
      UpperHalfPlane.coe_vadd, hM, hM, hM, hM]; simp [ModularGroup.T, add_comm]
  rw [← hsmul]
  exact (isGroupInvariant_def _ _).mp hf _ (Subgroup.mem_map.mpr
    ⟨ModularGroup.T, CongruenceSubgroup.Gamma0_mem.mpr (by simp [ModularGroup.T]), rfl⟩) z

/-- For `0 < n` with `Nat.Coprime n N`, `maassHeckeOp n` is an endomorphism of the space of
Maass forms of eigenvalue `lam` on `Γ₀(N)`. -/
theorem IsMaassForm.maassHeckeOp {n N : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n N) {lam : ℂ}
    {f : ℍ → ℂ} (hf : IsMaassForm ((Gamma0 N).map (mapGL ℝ)) lam f) :
    IsMaassForm ((Gamma0 N).map (mapGL ℝ)) lam (ModularForm.maassHeckeOp n f) := by
  rw [isMaassForm_def] at hf ⊢
  refine ⟨hf.1.maassHeckeOp n, isGroupInvariant_gamma0_maassHeckeOp hn hcop hf.2.1, fun z ↦ ?_,
    hf.2.2.2.maassHeckeOp n⟩
  rw [hyperbolicLaplacian_maassHeckeOp n hf.1.isC2 z]
  have hlap : hyperbolicLaplacian f = lam • f := funext fun w ↦ hf.2.2.1 w
  rw [hlap, maassHeckeOp_smul]

/-- For `0 < n` with `Nat.Coprime n N`, `maassHeckeOp n` is an endomorphism of the space of
Maass cusp forms of eigenvalue `lam` on `Γ₀(N)`. -/
theorem IsMaassCuspForm.maassHeckeOp {n N : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n N) {lam : ℂ}
    {f : ℍ → ℂ} (hf : IsMaassCuspForm ((Gamma0 N).map (mapGL ℝ)) lam f) :
    IsMaassCuspForm ((Gamma0 N).map (mapGL ℝ)) lam (ModularForm.maassHeckeOp n f) := by
  rw [isMaassCuspForm_def] at hf ⊢
  exact ⟨hf.1.maassHeckeOp hn hcop, hf.2.1.maassHeckeOp n,
    hf.2.2.maassHeckeOp n (isPeriodic_one_of_gamma0_inv ((isMaassForm_def _ _ _).mp hf.1).2.1)⟩

end ModularForm

end
