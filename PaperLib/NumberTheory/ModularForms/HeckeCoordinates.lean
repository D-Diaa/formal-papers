module

public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Explicit Coordinates of Hecke, Fricke, and Elliptic Actions

This module records explicit coordinate formulas on the Poincaré upper half-plane $\mathbb{H}$ for
the Möbius actions, weight-$k$ slash operators, prime Hecke operators $T_p$ (at arbitrary level
$\Gamma_1(N)$ with nebentypus $\chi$, trivial nebentypus $\chi = 1$, bad primes $p \mid N$, and
level one $\mathrm{SL}_2(\mathbb{Z})$), eigenform and newform eigenvalue quotients, $\mathrm{S}$
inversion on level-one modular forms, and the normalized Fricke operator $\mathcal{W}_N$.

## Main declarations

- `PaperLib.ModularForm.im_add_intCast_div_pos`, `PaperLib.ModularForm.im_add_natCast_div_pos`,
  `PaperLib.ModularForm.im_natCast_mul_pos`: positivity of imaginary parts for the affine
  coordinate shifts $(z + b) / p$ and dilations $p z$ on $\mathbb{H}$
- `PaperLib.ModularForm.coe_scaleRep_smul`: explicit complex coordinates of the scaling Hecke
  representative acting on $\mathbb{H}$
- `PaperLib.ModularForm.im_SL_smul_eq`, `PaperLib.ModularForm.im_S_smul`: imaginary-part
  coordinate formula for $\mathrm{SL}_2(\mathbb{R})$ and the elliptic inversion
  $S \cdot z = -z^{-1}$
- `PaperLib.ModularForm.slash_upperTriRep_coord_apply`,
  `PaperLib.ModularForm.slash_scaleRep_apply`,
  `PaperLib.ModularForm.heckeSlashUpperTri_apply_eq_inv_mul_sum`: explicit coordinate formulas for
  the elementary rational Hecke slashes and upper-triangular sum
- `PaperLib.ModularForm.coe_heckeTNat_prime_of_mem_modFormCharSpace`,
  `PaperLib.ModularForm.coe_heckeTCuspNat_prime_of_mem_cuspFormCharSpace`,
  `PaperLib.ModularForm.coe_heckeTNat_prime_of_χ_one`,
  `PaperLib.ModularForm.coe_heckeTCuspNat_prime_of_χ_one`,
  `PaperLib.ModularForm.coe_heckeTNat_prime_of_dvd`,
  `PaperLib.ModularForm.coe_heckeTCuspNat_prime_of_dvd`: explicit coordinate formulas for $T_p$ at
  level $\Gamma_1(N)$ on nebentypus spaces, trivial-character spaces, and bad primes $p \mid N$
- `PaperLib.ModularForm.coe_heckeTLevelOne_prime_apply`,
  `PaperLib.ModularForm.coe_heckeTCuspLevelOne_prime_apply`: explicit coordinate formulas for $T_p$
  on level-one modular and cusp forms
- `PaperLib.ModularForm.Eigenform.eigenvalue_eq_heckeTCuspNat_div`,
  `PaperLib.ModularForm.Newform.qExpansion_coeff_eq_heckeTCuspNat_div`: quotient recovery of prime
  Hecke eigenvalues and newform Fourier coefficients at any nonvanishing point $z_0 \in \mathbb{H}$
- `PaperLib.ModularForm.apply_eq_zpow_neg_mul_apply_S_smul`: level-one inversion identity
  $f(z) = z^{-k} f(S \cdot z)$
- `PaperLib.ModularForm.coe_frickeGL_smul`,
  `PaperLib.ModularForm.coe_normalizedFrickeOperator_apply`,
  `PaperLib.ModularForm.coe_normalizedFrickeOperatorCusp_apply`: explicit coordinates of the Fricke
  Möbius action and the normalized Fricke operator $\mathcal{W}_N$
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane
open HeckeRing.GL2 TauCeti
open scoped MatrixGroups ModularForm

namespace PaperLib.ModularForm

/-! ### Upper Half-Plane Coordinate Helpers -/

/-- Adding an integer shift `b` and dividing by a positive natural number `p` preserves positive
imaginary part. -/
theorem im_add_intCast_div_pos (z : ℍ) (b : ℤ) {p : ℕ} (hp : 0 < p) :
    0 < (((z : ℂ) + b) / p).im := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.add_im,
    Complex.intCast_im, add_zero]
  exact div_pos z.im_pos hpR

/-- Adding a natural shift `b` and dividing by a positive natural number `p` preserves positive
imaginary part. -/
theorem im_add_natCast_div_pos (z : ℍ) (b : ℕ) {p : ℕ} (hp : 0 < p) :
    0 < (((z : ℂ) + b) / p).im := by
  simpa using im_add_intCast_div_pos z (b : ℤ) hp

/-- Multiplying a point of `ℍ` by a positive natural number `p` preserves positive imaginary
part. -/
theorem im_natCast_mul_pos {p : ℕ} (hp : 0 < p) (z : ℍ) :
    0 < ((p : ℂ) * z).im := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  exact mul_pos hpR z.im_pos

/-- The scaling Hecke representative `!![p, 0; 0, 1]` acts on `ℍ` as `z ↦ p * z` for `0 < p`. -/
theorem coe_scaleRep_smul {p : ℕ} (hp : 0 < p) (z : ℍ) :
    ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep p) • z : ℍ) : ℂ) =
      (p : ℂ) * z := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [scaleRep_def, map_natDiagGL_d_one_eq_scaleGL, coe_scaleGL_smul]

/-- Explicit real-coordinate formula for the imaginary part of an `SL(2, ℝ)` Möbius action on
`ℍ`. -/
theorem im_SL_smul_eq (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).im = z.im / ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  rw [← Matrix.SpecialLinearGroup.mapGL_smul, im_smul_eq_div_normSq]
  have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ) = 1 :=
    congrArg Units.val (Matrix.SpecialLinearGroup.det_mapGL g)
  rw [hdet, abs_one, one_mul]
  congr 1
  simp only [UpperHalfPlane.denom, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
    add_zero, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply, coe_re, coe_im]
  ring

/-- The imaginary part of `S • z` is `z.im / Complex.normSq z`. -/
theorem im_S_smul (z : ℍ) : (ModularGroup.S • z).im = z.im / Complex.normSq (z : ℂ) := by
  rw [← coe_im, ModularGroup.coe_S_smul, neg_div, Complex.neg_im, one_div, Complex.inv_im,
    neg_div, neg_neg, coe_im]

/-! ### Explicit Slash and Hecke Coordinate Formulas -/

/-- Explicit coordinate formula for slashing by the upper-triangular representative
`!![1, b; 0, p]`: `(f ∣[k] upperTriRep p b) z = p⁻¹ * f ((z + b) / p)`. -/
theorem slash_upperTriRep_coord_apply (k : ℤ) {p : ℕ} (hp : 0 < p) (b : Fin p) (f : ℍ → ℂ)
    (z : ℍ) :
    (f ∣[k] upperTriRep p b) z =
      (p : ℂ)⁻¹ * f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp⟩ := by
  rw [HeckeRing.GL2.slash_upperTriRep_apply]
  congr 2
  exact UpperHalfPlane.ext (HeckeRing.GL2.coe_upperTriRep_smul p b z)

/-- Explicit coordinate formula for slashing by the scaling representative `!![p, 0; 0, 1]`:
`(f ∣[k] scaleRep p) z = p ^ (k - 1) * f (p * z)`. -/
theorem slash_scaleRep_apply (k : ℤ) {p : ℕ} (hp : 0 < p) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] scaleRep p) z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp z⟩ := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [scaleRep_def, slash_natDiagGL_d_one_apply]
  congr 2
  exact UpperHalfPlane.ext (coe_scaleGL_smul z)

/-- Explicit coordinate formula for the upper-triangular Hecke sum `heckeSlashUpperTri k p f z`. -/
theorem heckeSlashUpperTri_apply_eq_inv_mul_sum (k : ℤ) {p : ℕ} (hp : 0 < p) (f : ℍ → ℂ)
    (z : ℍ) :
    heckeSlashUpperTri k p f z =
      (p : ℂ)⁻¹ *
        ∑ b : Fin p, f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp⟩ := by
  rw [heckeSlashUpperTri_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ slash_upperTriRep_coord_apply k hp b f z

/-- Explicit coordinate formula for the prime Hecke operator `T_p` on a modular form of weight `k`,
level `N`, and nebentypus `χ` at a prime `p` coprime to `N`. -/
theorem coe_heckeTNat_prime_of_mem_modFormCharSpace {N p : ℕ} [NeZero N] (k : ℤ) (hp : p.Prime)
    (hpN : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    (z : ℍ) :
    heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f z =
      (χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1) *
          f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := congrFun
    (coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp hpN χ hf) z
  rw [heckeTNat_def]
  change (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f : ℍ → ℂ) z = _
  rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm,
    heckeSlashUpperTri_apply_eq_inv_mul_sum k hp.pos (⇑f) z,
    slash_scaleRep_apply k hp.pos (⇑f) z, mul_assoc]

/-- Explicit coordinate formula for the prime Hecke operator `T_p` on a cusp form of weight `k`,
level `N`, and nebentypus `χ` at a prime `p` coprime to `N`. -/
theorem coe_heckeTCuspNat_prime_of_mem_cuspFormCharSpace {N p : ℕ} [NeZero N] (k : ℤ)
    (hp : p.Prime) (hpN : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (z : ℍ) :
    heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f z =
      (χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1) *
          f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := congrFun
    (coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace k hp hpN χ hf) z
  rw [heckeTCuspNat_def]
  change (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f : ℍ → ℂ) z = _
  rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm,
    heckeSlashUpperTri_apply_eq_inv_mul_sum k hp.pos (⇑f) z,
    slash_scaleRep_apply k hp.pos (⇑f) z, mul_assoc]

/-- Explicit coordinate formula for `T_p` on a modular form of trivial nebentypus `χ = 1` at a
prime `p` coprime to `N`. -/
theorem coe_heckeTNat_prime_of_χ_one {N p : ℕ} [NeZero N] (k : ℤ) (hp : p.Prime)
    (hpN : Nat.Coprime p N) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) (z : ℍ) :
    heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  simpa using coe_heckeTNat_prime_of_mem_modFormCharSpace k hp hpN 1 hf z

/-- Explicit coordinate formula for `T_p` on a cusp form of trivial nebentypus `χ = 1` at a prime
`p` coprime to `N`. -/
theorem coe_heckeTCuspNat_prime_of_χ_one {N p : ℕ} [NeZero N] (k : ℤ) (hp : p.Prime)
    (hpN : Nat.Coprime p N) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) (z : ℍ) :
    heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  simpa using coe_heckeTCuspNat_prime_of_mem_cuspFormCharSpace k hp hpN 1 hf z

/-- Explicit coordinate formula for `T_p = U_p` on a modular form of level `N` at a prime
`p ∣ N`. -/
theorem coe_heckeTNat_prime_of_dvd {N p : ℕ} [NeZero N] (k : ℤ) (hp : p.Prime) (hpN : p ∣ N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (z : ℍ) :
    heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f z =
      (p : ℂ)⁻¹ *
        ∑ b : Fin p,
          f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hnot : ¬Nat.Coprime p N := fun hcop ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpN)
  have h := congrFun (coe_heckeTNat_prime (N := N) k hp f) z
  change (heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f : ℍ → ℂ) z = _
  rw [h, Pi.add_apply, diamondOpNat_of_not_coprime k hnot, LinearMap.zero_apply,
    FunLike.coe_zero, SlashAction.zero_slash, Pi.zero_apply, add_zero,
    heckeSlashUpperTri_apply_eq_inv_mul_sum k hp.pos (⇑f) z]

/-- Explicit coordinate formula for `T_p = U_p` on a cusp form of level `N` at a prime `p ∣ N`. -/
theorem coe_heckeTCuspNat_prime_of_dvd {N p : ℕ} [NeZero N] (k : ℤ) (hp : p.Prime) (hpN : p ∣ N)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (z : ℍ) :
    heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f z =
      (p : ℂ)⁻¹ *
        ∑ b : Fin p,
          f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hnot : ¬Nat.Coprime p N := fun hcop ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpN)
  have h := congrFun (coe_heckeTCuspNat_prime (N := N) k hp f) z
  change (heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f : ℍ → ℂ) z = _
  rw [h, Pi.add_apply, diamondOpCuspNat_of_not_coprime k hnot, LinearMap.zero_apply,
    FunLike.coe_zero, SlashAction.zero_slash, Pi.zero_apply, add_zero,
    heckeSlashUpperTri_apply_eq_inv_mul_sum k hp.pos (⇑f) z]

/-! ### Eigenform and Newform Eigenvalue Quotients -/

/-- The prime Hecke eigenvalue of a full eigenform is recovered as the quotient
`T_p f (z₀) / f (z₀)` at any point `z₀ ∈ ℍ` where `f (z₀) ≠ 0`. -/
theorem Eigenform.eigenvalue_eq_heckeTCuspNat_div {N p : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (hp : p.Prime) {z₀ : ℍ} (hz : f.toCuspForm z₀ ≠ 0) :
    f.eigenvalue ⟨p, hp.pos⟩ =
      heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f.toCuspForm z₀ / f.toCuspForm z₀ := by
  have h := DFunLike.congr_fun (f.heckeTCuspNat_eq_eigenvalue_smul hp) z₀
  rw [smul_apply, smul_eq_mul] at h
  exact (eq_div_iff hz).mpr h.symm

/-- The `p`-th Fourier coefficient of a newform is recovered as the quotient
`T_p f (z₀) / f (z₀)` at any point `z₀ ∈ ℍ` where `f (z₀) ≠ 0`. -/
theorem Newform.qExpansion_coeff_eq_heckeTCuspNat_div {N p : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hp : p.Prime) {z₀ : ℍ} (hz : f.toCuspForm z₀ ≠ 0) :
    (qExpansion 1 f.toCuspForm).coeff p =
      heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f.toCuspForm z₀ / f.toCuspForm z₀ := by
  have h := DFunLike.congr_fun (f.heckeTCuspNat_eq_qExpansion_coeff_smul hp) z₀
  rw [smul_apply, smul_eq_mul] at h
  exact (eq_div_iff hz).mpr h.symm

/-! ### Level-One Prime Hecke Coordinates and Fricke Coordinates -/

/-- Explicit coordinate formula for the level-one prime Hecke slash sum `heckeSlashLevelOne`. -/
private theorem heckeSlashLevelOne_prime_apply (k : ℤ) {p : ℕ} (hp : p.Prime) (f : ℍ → ℂ)
    (z : ℍ) :
    @heckeSlashLevelOne k p ⟨hp.ne_zero⟩ f z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hne : (1, p) ≠ (p, 1) := fun h ↦ hp.ne_one (congrArg Prod.fst h).symm
  have hdiv : p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, -⟩
      rcases (Nat.dvd_prime hp).mp ⟨b, hab.symm⟩ with rfl | rfl
      · left
        exact ⟨rfl, by simpa using hab⟩
      · right
        exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hab)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hp.ne_zero]
  rw [heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash, Finset.sum_apply,
    hdiv, Finset.sum_pair hne, add_comm]
  have h1 : (heckeSlashUpperTri k 1 f ∣[k]
      (HeckeRing.GLn.natDiagGL 2 ![p, 1] : GL (Fin 2) ℚ)) z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ := by
    rw [heckeSlashUpperTri_one, ← scaleRep_def, slash_scaleRep_apply k hp.pos f z]
  have h2 : (heckeSlashUpperTri k p f ∣[k]
      (HeckeRing.GLn.natDiagGL 2 ![1, 1] : GL (Fin 2) ℚ)) z =
      (p : ℂ)⁻¹ *
        ∑ b : Fin p, f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
    rw [ModularForm.rat_slash_natDiagGL_const, Nat.cast_one, _root_.one_zpow, one_smul,
      heckeSlashUpperTri_apply_eq_inv_mul_sum k hp.pos f z]
  rw [h1, h2]

/-- Explicit coordinate formula for the prime Hecke operator `T_p` on level-one modular forms
`M_k(SL(2, ℤ))`. -/
theorem coe_heckeTLevelOne_prime_apply (k : ℤ) {p : ℕ} (hp : p.Prime)
    (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    @heckeTLevelOne k p ⟨hp.ne_zero⟩ f z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact (congrFun (coe_heckeTLevelOne k p f) z).trans (heckeSlashLevelOne_prime_apply k hp (⇑f) z)

/-- Explicit coordinate formula for the prime Hecke operator `T_p` on level-one cusp forms
`S_k(SL(2, ℤ))`. -/
theorem coe_heckeTCuspLevelOne_prime_apply (k : ℤ) {p : ℕ} (hp : p.Prime)
    (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    @heckeTCuspLevelOne k p ⟨hp.ne_zero⟩ f z =
      (p : ℂ) ^ (k - 1) * f ⟨(p : ℂ) * z, im_natCast_mul_pos hp.pos z⟩ +
        (p : ℂ)⁻¹ *
          ∑ b : Fin p,
            f ⟨((z : ℂ) + b) / p, im_add_natCast_div_pos z b hp.pos⟩ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact (congrFun (coe_heckeTCuspLevelOne k p f) z).trans
    (heckeSlashLevelOne_prime_apply k hp (⇑f) z)

/-- Explicit complex coordinate of the Fricke matrix `frickeGL ℝ N` acting on `ℍ`:
`(frickeGL ℝ N • z : ℂ) = -1 / (N * z)`. -/
theorem coe_frickeGL_smul {N : ℕ} [NeZero N] (z : ℍ) :
    ((frickeGL ℝ N • z : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by
  rw [coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

/-- The raw slash by `frickeGL ℝ N` scaled by `atkinLehnerNormalizer N k` in coordinates. -/
private theorem atkinLehnerNormalizer_mul_slash_frickeGL {N : ℕ} [NeZero N] (k : ℤ)
    (f : ℍ → ℂ) (z : ℍ) :
    atkinLehnerNormalizer N k * (f ∣[k] frickeGL ℝ N) z =
      ((Real.sqrt N : ℝ) : ℂ) ^ (-k) * (z : ℂ) ^ (-k) * f (frickeGL ℝ N • z) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq0 : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
    simpa [Real.sqrt_eq_zero'] using NeZero.ne N
  have hdet_pos : 0 < ((frickeGL ℝ N : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact val_det_frickeGL_pos
  have hden : UpperHalfPlane.denom (frickeGL ℝ N) z = (N : ℂ) * z := by
    simp [UpperHalfPlane.denom]
  rw [ModularForm.slash_apply_of_det_pos k hdet_pos, val_det_frickeGL,
    abs_of_nonneg (Nat.cast_nonneg N), Complex.ofReal_natCast, hden, mul_zpow,
    atkinLehnerNormalizer_def]
  have hpow : ((Real.sqrt N : ℝ) : ℂ) ^ (2 - k) * ((N : ℂ) ^ (k - 1) * (N : ℂ) ^ (-k)) =
      ((Real.sqrt N : ℝ) : ℂ) ^ (-k) := by
    rw [← zpow_add₀ hN0, show k - 1 + -k = (-1 : ℤ) by omega,
      natCast_eq_ofReal_sqrt_zpow_two N, ← _root_.zpow_mul, ← zpow_add₀ hsq0]
    congr 1
    omega
  calc
    ((Real.sqrt N : ℝ) : ℂ) ^ (2 - k) *
        (f (frickeGL ℝ N • z) * (N : ℂ) ^ (k - 1) * ((N : ℂ) ^ (-k) * (z : ℂ) ^ (-k)))
      = (((Real.sqrt N : ℝ) : ℂ) ^ (2 - k) * ((N : ℂ) ^ (k - 1) * (N : ℂ) ^ (-k))) *
          (z : ℂ) ^ (-k) * f (frickeGL ℝ N • z) := by ring
    _ = ((Real.sqrt N : ℝ) : ℂ) ^ (-k) * (z : ℂ) ^ (-k) * f (frickeGL ℝ N • z) := by rw [hpow]

/-- Explicit coordinate formula for the normalized Fricke operator `𝒲_N` on `M_k(Γ₁(N))`:
`(𝒲_N f)(z) = (√N)^(-k) * z^(-k) * f (-1 / (N * z))`. -/
theorem coe_normalizedFrickeOperator_apply {N : ℕ} [NeZero N] (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (z : ℍ) :
    normalizedFrickeOperator (N := N) k f z =
      ((Real.sqrt N : ℝ) : ℂ) ^ (-k) * (z : ℂ) ^ (-k) *
        f ⟨-1 / ((N : ℂ) * z),
          im_neg_one_div_pos (im_natCast_mul_pos (NeZero.pos N) z)⟩ := by
  have h := congrFun (coe_normalizedFrickeOperator (N := N) k f) z
  change (normalizedFrickeOperator (N := N) k f : ℍ → ℂ) z = _
  rw [h, Pi.smul_apply, smul_eq_mul, atkinLehnerNormalizer_mul_slash_frickeGL]
  congr 2
  exact UpperHalfPlane.ext (coe_frickeGL_smul z)

/-- Explicit coordinate formula for the normalized Fricke operator `𝒲_N` on `S_k(Γ₁(N))`:
`(𝒲_N f)(z) = (√N)^(-k) * z^(-k) * f (-1 / (N * z))`. -/
theorem coe_normalizedFrickeOperatorCusp_apply {N : ℕ} [NeZero N] (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (z : ℍ) :
    normalizedFrickeOperatorCusp (N := N) k f z =
      ((Real.sqrt N : ℝ) : ℂ) ^ (-k) * (z : ℂ) ^ (-k) *
        f ⟨-1 / ((N : ℂ) * z),
          im_neg_one_div_pos (im_natCast_mul_pos (NeZero.pos N) z)⟩ := by
  have h := congrFun (coe_normalizedFrickeOperatorCusp (N := N) k f) z
  change (normalizedFrickeOperatorCusp (N := N) k f : ℍ → ℂ) z = _
  rw [h, Pi.smul_apply, smul_eq_mul, atkinLehnerNormalizer_mul_slash_frickeGL]
  congr 2
  exact UpperHalfPlane.ext (coe_frickeGL_smul z)

/-! ### Level-One `S`-Inversion Identity -/

/-- For a level-one modular form `f` of weight `k`, `f z = z ^ (-k) * f (S • z)`. -/
theorem apply_eq_zpow_neg_mul_apply_S_smul {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    f z = (z : ℂ) ^ (-k) * f (ModularGroup.S • z) := by
  have hS : mapGL ℝ ModularGroup.S ∈ 𝒮ℒ := MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩
  have h := congrFun (SlashInvariantForm.slash_action_eqn f (mapGL ℝ ModularGroup.S) hS) z
  change ((⇑f ∣[k] ModularGroup.S) z) = f z at h
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S] at h
  rw [← h, mul_comm]

end PaperLib.ModularForm

end
