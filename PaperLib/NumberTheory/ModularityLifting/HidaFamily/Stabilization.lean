module

public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.HeckeAlgebra
public import PaperLib.NumberTheory.GaloisDeformation.ModularGaloisRep
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform

import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
import TauCeti.NumberTheory.ModularForms.QExpansion.Graded

/-!
# Classical $p$-Ordinary Eigenforms, $p$-Stabilization, and Level-One Witnesses

This module (under standard Lean axioms) develops the classical side of Hida's control theorem:

1. **Algebraic integrality and $p$-adic norm bridges**:
   `exists_algebraicClosure_eq_of_isIntegral` lifts any algebraic integer $z \in \mathbb{C}$ along a
   fixed field embedding $i_\infty : \overline{\mathbb{Q}} \to \mathbb{C}$, and
   `norm_padicAlgCl_le_one_of_isIntegral` shows that every algebraic integer in `PadicAlgCl p` has
   $p$-adic spectral norm at most $1$.
2. **Bundled classical $p$-ordinary eigenforms (`HidaFamily.OrdinaryEigenform`)**:
   normalized classical cuspidal Hecke eigenforms of weight $k \ge 2$ and level $\Gamma_1(N p^r)$
   ($r \ge 1$) whose $U_p$-eigenvalue is a $p$-adic unit under $(i_\infty, i_p)$, together with
   standard Lean axioms $q$-expansion extensionality (`OrdinaryEigenform.ext`, determining both
   `weight` and
   `fourierCoeff` via graded $q$-expansion injectivity), canonical $\overline{\mathbb{Q}}$ and
   $\overline{\mathbb{Q}_p}$ Fourier coefficients (`algCoeff`, `padicCoeff`), and Galois
   representation / Ramanujan / Coleman–Edixhoven interfaces.
3. **$p$-stabilization (`HidaFamily.pStabilize`) (under standard Lean axioms)**:
   for any normalized eigenform $g \in S_k(\Gamma_1(N), \chi)$ ($k \ge 2$, $p \nmid N$) whose $p$-th
   Fourier coefficient is a $p$-adic unit, the Hecke polynomial
   $X^2 - a_p(g) X + \chi(p) p^{k-1}$ splits uniquely into a $p$-adic unit root $\alpha$ and a
   topologically nilpotent root $\beta$, and $g_\alpha(\tau) = g(\tau) - \beta g(p\tau)$ is a
   normalized $p$-ordinary full Hecke eigenform of level $\Gamma_1(N p)$ with $U_p$-eigenvalue
   $\alpha$ and prime-to-$p$ Fourier coefficients identical to those of $g$.
4. **Concrete $(N = 1, p = 11)$ level-one witness and $p = 2, 3$ elliptic torsion sharpness**:
   computation of Ramanujan's $\tau(11) = 534612 \equiv 1 \pmod{11}$, construction of the $11$-adic
   stabilization `discriminantOrdinaryEigenform` of $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$,
   and explicit $2$-power and $3$-torsion matrices in $\Gamma_1(1) = \mathrm{SL}_2(\mathbb{Z})$.

## Main declarations

- `HidaFamily.exists_algebraicClosure_eq_of_isIntegral`,
  `HidaFamily.norm_padicAlgCl_le_one_of_isIntegral`,
  `HidaFamily.exists_unit_and_lt_one_roots_of_norm_eq_one`.
- `HidaFamily.OrdinaryEigenform`, `HidaFamily.OrdinaryEigenform.ext`,
  `HidaFamily.OrdinaryEigenform.algCoeff`, `HidaFamily.OrdinaryEigenform.padicCoeff`,
  `HidaFamily.OrdinaryEigenform.IsPadicGaloisRep`.
- `HidaFamily.IsPOrdinaryEigenform`, `HidaFamily.exists_pStabilized_eigenform`,
  `HidaFamily.pStabilize`, `HidaFamily.pStabilize_weight`,
  `HidaFamily.pStabilize_fourierCoeff_of_not_dvd`.
- `HidaFamily.discriminant_qExpansion_coeff_eleven`,
  `HidaFamily.norm_fiveHundredThirtyFourThousandSixHundredTwelve_padicAlgCl_eleven`,
  `HidaFamily.isPOrdinaryEigenform_discriminant_eleven`,
  `HidaFamily.discriminantOrdinaryEigenform`.
- `HidaFamily.modularGroup_S_torsion_gamma1_one`,
  `HidaFamily.modularGroup_ST_sq_torsion_gamma1_one`.
-/

@[expose] public section

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup ModularForm TauCeti
open UpperHalfPlane
open scoped ArithmeticFunction.sigma DirectSum MatrixGroups ModularForm

namespace HidaFamily

/-! ### Algebraic integrality and $p$-adic spectral norm bridges -/

section IntegralityAndNorms

private noncomputable def algClosureEquivComplex (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
  let mkHom : AlgebraicClosure ℚ →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    { toFun := fun x ↦ ⟨i_inf x, (Algebra.IsIntegral.isIntegral (R := ℚ) x).map i_inf.toRatAlgHom⟩
      map_one' := Subtype.ext i_inf.map_one
      map_mul' := fun x y ↦ Subtype.ext (i_inf.map_mul x y)
      map_zero' := Subtype.ext i_inf.map_zero
      map_add' := fun x y ↦ Subtype.ext (i_inf.map_add x y)
      commutes' := fun q ↦ Subtype.ext (i_inf.toRatAlgHom.commutes q) }
  let g : algebraicClosure ℚ ℂ →ₐ[ℚ] AlgebraicClosure ℚ :=
    (IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)).symm.toAlgHom
  AlgEquiv.ofBijective mkHom (IsAlgClosure.isAlgebraic.algHom_bijective₂ mkHom g).1

/-- Every algebraic integer $z \in \mathbb{C}$ lies in the image of
$\overline{\mathbb{Z}} \subseteq \overline{\mathbb{Q}}$ under any field embedding
$i_\infty : \overline{\mathbb{Q}} \to \mathbb{C}$. -/
theorem exists_algebraicClosure_eq_of_isIntegral (i_inf : AlgebraicClosure ℚ →+* ℂ)
    {z : ℂ} (hz : IsIntegral ℤ z) :
    ∃ a : AlgebraicClosure ℚ, IsIntegral ℤ a ∧ i_inf a = z := by
  obtain ⟨P, hPm, hPe⟩ := hz
  have hzQ : IsIntegral ℚ z := ⟨P.map (Int.castRingHom ℚ), hPm.map _, by
    rw [Polynomial.eval₂_map,
      Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℂ)]
    exact hPe⟩
  let a : AlgebraicClosure ℚ := (algClosureEquivComplex i_inf).symm ⟨z, hzQ⟩
  have ha_inf : i_inf a = z :=
    congrArg Subtype.val ((algClosureEquivComplex i_inf).apply_symm_apply ⟨z, hzQ⟩)
  refine ⟨a, ⟨P, hPm, ?_⟩, ha_inf⟩
  apply i_inf.injective
  rw [map_zero, Polynomial.hom_eval₂,
    Subsingleton.elim (i_inf.comp (algebraMap ℤ (AlgebraicClosure ℚ))) (algebraMap ℤ ℂ), ha_inf]
  exact hPe

private lemma norm_finset_sum_le_of_nonarchimedean {α β : Type*} [SeminormedAddCommGroup β]
    (hna : IsNonarchimedean (norm : β → ℝ)) (s : Finset α) (f : α → β) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Every element of `PadicAlgCl p` integral over $\mathbb{Z}$ has $p$-adic spectral norm at most
$1$. -/
theorem norm_padicAlgCl_le_one_of_isIntegral (p : ℕ) [Fact p.Prime] {x : PadicAlgCl p}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  by_contra! hgt
  obtain ⟨P, hPm, hPe⟩ := hx
  set d := P.natDegree
  rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd_pos
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hPm hd0.symm, Polynomial.eval₂_one] at hPe
    exact one_ne_zero hPe
  · have hsum0 : ∑ i ∈ Finset.range (d + 1), (P.coeff i : PadicAlgCl p) * x ^ i = 0 := by
      simpa [Polynomial.eval₂_eq_sum_range, d] using hPe
    rw [Finset.sum_range_succ, add_comm] at hsum0
    have hlead : (P.coeff d : PadicAlgCl p) = 1 := by
      have hm : P.coeff d = 1 := hPm
      simp [hm]
    rw [hlead, one_mul] at hsum0
    have hxd : x ^ d = -∑ i ∈ Finset.range d, (P.coeff i : PadicAlgCl p) * x ^ i :=
      eq_neg_of_add_eq_zero_left hsum0
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hgt
    have hpow_pos : 0 < ‖x‖ ^ (d - 1) := pow_pos hx_pos _
    have hterm : ∀ i ∈ Finset.range d,
        ‖(P.coeff i : PadicAlgCl p) * x ^ i‖ ≤ ‖x‖ ^ (d - 1) := by
      intro i hi
      rw [norm_mul, norm_pow]
      have hint : ‖(P.coeff i : PadicAlgCl p)‖ ≤ 1 := by
        have hc : (P.coeff i : PadicAlgCl p) = ((P.coeff i : ℚ_[p]) : PadicAlgCl p) := by simp
        rw [hc, PadicAlgCl.norm_extends]
        exact Padic.norm_int_le_one _
      have hpow_le : ‖x‖ ^ i ≤ ‖x‖ ^ (d - 1) :=
        pow_le_pow_right₀ hgt.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
      calc
        ‖(P.coeff i : PadicAlgCl p)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (d - 1) :=
          mul_le_mul hint hpow_le (pow_nonneg hx_pos.le i) zero_le_one
        _ = ‖x‖ ^ (d - 1) := one_mul _
    have hnorm_xd : ‖x‖ ^ d ≤ ‖x‖ ^ (d - 1) := by
      rw [← norm_pow, hxd, norm_neg]
      exact norm_finset_sum_le_of_nonarchimedean (PadicAlgCl.isNonarchimedean p)
        (Finset.range d) _ hpow_pos.le hterm
    have hsplit : ‖x‖ ^ d = ‖x‖ ^ (d - 1) * ‖x‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    linarith [mul_lt_mul_of_pos_left hgt hpow_pos]

/-- **Ultrametric quadratic unit-root lemma**: for $a, b \in \overline{\mathbb{Q}}$ with
$\|i_p(a)\| = 1$ and $\|i_p(b)\| < 1$ in `PadicAlgCl p`, the quadratic polynomial
$X^2 - a X + b$ factors over $\overline{\mathbb{Q}}$ as $(X - \alpha)(X - \beta)$ with
$\|i_p(\alpha)\| = 1$ and $\|i_p(\beta)\| < 1$. -/
theorem exists_unit_and_lt_one_roots_of_norm_eq_one (p : ℕ) [Fact p.Prime]
    (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p) {a b : AlgebraicClosure ℚ}
    (ha : ‖i_p a‖ = 1) (hb : ‖i_p b‖ < 1) :
    ∃ α β : AlgebraicClosure ℚ,
      α + β = a ∧ α * β = b ∧ ‖i_p α‖ = 1 ∧ ‖i_p β‖ < 1 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (a ^ 2 - 4 * b)
  have hδ_sq : δ ^ 2 = a ^ 2 - 4 * b := by rw [sq, ← hδ]
  let r₁ : AlgebraicClosure ℚ := (a + δ) / 2
  let r₂ : AlgebraicClosure ℚ := (a - δ) / 2
  have h2 : (2 : AlgebraicClosure ℚ) ≠ 0 := two_ne_zero
  have hsum : r₁ + r₂ = a := by
    dsimp [r₁, r₂]
    field_simp
    ring
  have hprod : r₁ * r₂ = b := by
    dsimp [r₁, r₂]
    field_simp
    linear_combination -hδ_sq
  have hbound : ∀ u v : AlgebraicClosure ℚ, u + v = a → u * v = b → ‖i_p u‖ ≤ 1 := by
    intro u v huv hpuv
    by_contra! hu1
    have hu_eq : i_p u = i_p a + -i_p v := by
      rw [← huv, map_add]
      ring
    have huv_le : ‖i_p u‖ ≤ max ‖i_p a‖ ‖i_p v‖ := by
      rw [hu_eq, ← norm_neg (i_p v)]
      exact PadicAlgCl.isNonarchimedean p (i_p a) (-i_p v)
    have hmax : max ‖i_p a‖ ‖i_p v‖ = ‖i_p v‖ := by
      rcases le_total ‖i_p a‖ ‖i_p v‖ with hle | hle
      · exact max_eq_right hle
      · exfalso
        rw [max_eq_left hle, ha] at huv_le
        linarith
    rw [hmax] at huv_le
    have hprod_norm : ‖i_p b‖ = ‖i_p u‖ * ‖i_p v‖ := by
      rw [← hpuv, map_mul, norm_mul]
    have hgt1 : 1 < ‖i_p u‖ * ‖i_p v‖ := by
      calc
        1 < ‖i_p u‖ * 1 := by linarith
        _ ≤ ‖i_p u‖ * ‖i_p v‖ := mul_le_mul_of_nonneg_left (hu1.le.trans huv_le) (norm_nonneg _)
    linarith [hb, hprod_norm]
  have hr₁_le : ‖i_p r₁‖ ≤ 1 := hbound r₁ r₂ hsum hprod
  have hr₂_le : ‖i_p r₂‖ ≤ 1 := hbound r₂ r₁ (by rw [add_comm, hsum]) (by rw [mul_comm, hprod])
  rcases lt_or_eq_of_le hr₁_le with hr₁_lt | hr₁_eq
  · have hr₂_eq : ‖i_p r₂‖ = 1 := by
      refine le_antisymm hr₂_le ?_
      by_contra! hr₂_lt
      have hna : ‖i_p a‖ ≤ max ‖i_p r₁‖ ‖i_p r₂‖ := by
        rw [← hsum, map_add]
        exact PadicAlgCl.isNonarchimedean p _ _
      rw [ha] at hna
      linarith [max_lt hr₁_lt hr₂_lt]
    exact ⟨r₂, r₁, by rw [add_comm, hsum], by rw [mul_comm, hprod], hr₂_eq, hr₁_lt⟩
  · have hr₂_lt : ‖i_p r₂‖ < 1 := by
      rw [← hprod, map_mul, norm_mul, hr₁_eq, one_mul] at hb
      exact hb
    exact ⟨r₁, r₂, hsum, hprod, hr₁_eq, hr₂_lt⟩

end IntegralityAndNorms

/-! ### Classical $p$-ordinary normalized Hecke eigenforms -/

section OrdinaryEigenforms

/-- **Bundled classical $p$-ordinary Hecke eigenform** of tame level $N \ge 1$ relative to fixed
field embeddings $i_\infty : \overline{\mathbb{Q}} \to \mathbb{C}$ and
$i_p : \overline{\mathbb{Q}} \to \overline{\mathbb{Q}_p}$: a weight $k \ge 2$ and normalized
Fourier coefficient sequence $n \mapsto a_n \in \mathbb{C}$ realized by a full Hecke eigenform
$F \in S_k(\Gamma_1(N p^{r'+1}), \chi_F)$ ($r' \ge 0$) whose $U_p$-eigenvalue $a_p$ has $p$-adic
unit norm $\|i_p(a_p)\| = 1$. -/
structure OrdinaryEigenform (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (N : ℕ) [NeZero N] where
  /-- Classical weight $k \ge 2$. -/
  weight : ℕ
  /-- Classical weight lower bound $k \ge 2$. -/
  two_le_weight : 2 ≤ weight
  /-- Complex Fourier coefficients $n \mapsto a_n(f)$ at the cusp $\infty$. -/
  fourierCoeff : ℕ → ℂ
  /-- Normalization $a_1(f) = 1$. -/
  fourierCoeff_one : fourierCoeff 1 = 1
  /-- Realization by a classical full Hecke eigenform of level $N p^{r'+1}$ with $p$-adic unit
  $U_p$-eigenvalue. -/
  exists_eigenform :
    ∃ (r' : ℕ), ∃ _: NeZero (N * p ^ (r' + 1)),
      ∃ F : Eigenform (N * p ^ (r' + 1)) (weight : ℤ),
        (∀ n : ℕ, (qExpansion 1 F.toCuspForm).coeff n = fourierCoeff n) ∧
        ∃ a_p : AlgebraicClosure ℚ, i_inf a_p = fourierCoeff p ∧ ‖i_p a_p‖ = 1

namespace OrdinaryEigenform

/-- **Extensionality of classical $p$-ordinary eigenforms**: two `OrdinaryEigenform`s with the same
Fourier coefficients are equal (in particular, graded $q$-expansion injectivity forces their
weights to coincide). -/
@[ext]
theorem ext {p : ℕ} [hp : Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f₁ f₂ : OrdinaryEigenform p i_inf i_p N}
    (h : ∀ n : ℕ, f₁.fourierCoeff n = f₂.fourierCoeff n) : f₁ = f₂ := by
  have hfun : f₁.fourierCoeff = f₂.fourierCoeff := funext h
  have hw : f₁.weight = f₂.weight := by
    obtain ⟨r₁, _, F₁, hF₁, -⟩ := f₁.exists_eigenform
    obtain ⟨r₂, _, F₂, hF₂, -⟩ := f₂.exists_eigenform
    let M := N * p ^ (max r₁ r₂ + 1)
    have hM : NeZero M := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hp.out.ne_zero)⟩
    have hd₁ : 1 * (N * p ^ (r₁ + 1)) ∣ M := by
      refine ⟨p ^ (max r₁ r₂ - r₁), ?_⟩
      dsimp [M]
      rw [one_mul, mul_assoc, ← pow_add]
      congr 2
      omega
    have hd₂ : 1 * (N * p ^ (r₂ + 1)) ∣ M := by
      refine ⟨p ^ (max r₁ r₂ - r₂), ?_⟩
      dsimp [M]
      rw [one_mul, mul_assoc, ← pow_add]
      congr 2
      omega
    let G₁ := CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd hd₁) F₁.toCuspForm
    let G₂ := CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd hd₂) F₂.toCuspForm
    let fam : ℤ → Type := fun k ↦ ModularForm ((Gamma1 M).map (mapGL ℝ)) k
    let g₁M : fam (f₁.weight : ℤ) := ModularFormClass.modularForm G₁
    let g₂M : fam (f₂.weight : ℤ) := ModularFormClass.modularForm G₂
    have hqG₁ : ∀ n, (qExpansion 1 g₁M).coeff n = f₁.fourierCoeff n := fun n ↦ by
      have hc := CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)
        (Gamma1_map_le_conjAct_scaleGL_of_dvd hd₁) F₁.toCuspForm n
      rw [ite_eq_left (one_dvd n), Nat.div_one] at hc
      exact hc.trans (hF₁ n)
    have hqG₂ : ∀ n, (qExpansion 1 g₂M).coeff n = f₂.fourierCoeff n := fun n ↦ by
      have hc := CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)
        (Gamma1_map_le_conjAct_scaleGL_of_dvd hd₂) F₂.toCuspForm n
      rw [ite_eq_left (one_dvd n), Nat.div_one] at hc
      exact hc.trans (hF₂ n)
    have hq_eq : qExpansion 1 g₁M = qExpansion 1 g₂M :=
      PowerSeries.ext fun n ↦ (hqG₁ n).trans ((h n).trans (hqG₂ n).symm)
    have hΓM := one_mem_strictPeriods_Gamma1_map M
    have hds : DirectSum.of fam (f₁.weight : ℤ) g₁M = DirectSum.of fam (f₂.weight : ℤ) g₂M := by
      apply TauCeti.ModularForm.qExpansionRingHom_injective one_pos hΓM
      rw [ModularForm.qExpansionRingHom_apply, ModularForm.qExpansionRingHom_apply, hq_eq]
    by_contra hne
    have hneZ : (f₁.weight : ℤ) ≠ (f₂.weight : ℤ) := by exact_mod_cast hne
    let proj : (⨁ k : ℤ, fam k) →+ (ℍ → ℂ) :=
      DirectSum.toAddMonoid fun k ↦
        if k = (f₁.weight : ℤ) then FunLike.coeAddMonoidHom (fam k) ℍ ℂ else 0
    have hproj := congrArg proj hds
    rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, ite_eq_left rfl,
      ite_eq_right hneZ.symm] at hproj
    have hg₁0 : g₁M = 0 := DFunLike.coe_injective hproj
    have h1 : f₁.fourierCoeff 1 = 0 := by
      rw [← hqG₁ 1, hg₁0, FunLike.coe_zero, qExpansion_zero, map_zero]
    exact one_ne_zero (f₁.fourierCoeff_one.symm.trans h1)
  cases f₁
  cases f₂
  simp only [mk.injEq] at hw hfun ⊢
  exact ⟨hw, hfun⟩

@[simp, grind =]
theorem fourierCoeff_zero {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) :
    f.fourierCoeff 0 = 0 := by
  obtain ⟨r', _, F, hF, -⟩ := f.exists_eigenform
  rw [← hF 0]
  exact CuspFormClass.qExpansion_coeff_zero F.toCuspForm one_pos
    (one_mem_strictPeriods_Gamma1_map _)

/-- Every Fourier coefficient of an `OrdinaryEigenform` is an algebraic integer over
$\mathbb{Z}$. -/
theorem isIntegral_fourierCoeff {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    IsIntegral ℤ (f.fourierCoeff n) := by
  obtain ⟨r', _, F, hF, -⟩ := f.exists_eigenform
  have h1 : (qExpansion 1 F.toCuspForm).coeff 1 = 1 := (hF 1).trans f.fourierCoeff_one
  rw [← hF n]
  exact isIntegral_qExpansion_coeff f.two_le_weight F h1 n

/-- Canonical $\overline{\mathbb{Q}}$-valued $n$-th Fourier coefficient of an `OrdinaryEigenform`
determined via $i_\infty$. -/
noncomputable def algCoeff {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    AlgebraicClosure ℚ :=
  (exists_algebraicClosure_eq_of_isIntegral i_inf (f.isIntegral_fourierCoeff n)).choose

@[simp, grind =]
theorem map_algCoeff_inf {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    i_inf (f.algCoeff n) = f.fourierCoeff n :=
  (exists_algebraicClosure_eq_of_isIntegral i_inf (f.isIntegral_fourierCoeff n)).choose_spec.2

theorem isIntegral_algCoeff {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    IsIntegral ℤ (f.algCoeff n) :=
  (exists_algebraicClosure_eq_of_isIntegral i_inf (f.isIntegral_fourierCoeff n)).choose_spec.1

/-- Canonical `PadicAlgCl p`-valued $n$-th Fourier coefficient $i_p(a_n(f))$ of an
`OrdinaryEigenform`. -/
noncomputable def padicCoeff {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    PadicAlgCl p :=
  i_p (f.algCoeff n)

/-- Definitional unfolding of `OrdinaryEigenform.padicCoeff`. -/
theorem padicCoeff_def {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    f.padicCoeff n = i_p (f.algCoeff n) := rfl

@[simp, grind =]
theorem padicCoeff_one {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) :
    f.padicCoeff 1 = 1 := by
  have h1 : f.algCoeff 1 = 1 :=
    i_inf.injective ((f.map_algCoeff_inf 1).trans (f.fourierCoeff_one.trans i_inf.map_one.symm))
  rw [padicCoeff_def, h1, map_one]

/-- Every $p$-adic Fourier coefficient of an `OrdinaryEigenform` has spectral norm at most $1$. -/
theorem norm_padicCoeff_le_one {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (n : ℕ) :
    ‖f.padicCoeff n‖ ≤ 1 := by
  refine norm_padicAlgCl_le_one_of_isIntegral p ?_
  obtain ⟨P, hPm, hPe⟩ := f.isIntegral_algCoeff n
  refine ⟨P, hPm, ?_⟩
  have hmap := congrArg i_p hPe
  rwa [map_zero, Polynomial.hom_eval₂,
    Subsingleton.elim (i_p.comp (algebraMap ℤ (AlgebraicClosure ℚ)))
      (algebraMap ℤ (PadicAlgCl p))] at hmap

/-- The $p$-th Fourier coefficient of an `OrdinaryEigenform` has $p$-adic norm equal to $1$. -/
@[simp, grind =]
theorem norm_padicCoeff_prime {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) :
    ‖f.padicCoeff p‖ = 1 := by
  obtain ⟨_, _, _, _, a_p, ha_inf, ha_norm⟩ := f.exists_eigenform
  have heq : f.algCoeff p = a_p :=
    i_inf.injective ((f.map_algCoeff_inf p).trans ha_inf.symm)
  rw [padicCoeff_def, heq, ha_norm]

/-- Two `OrdinaryEigenform`s whose `PadicAlgCl p`-valued positive-index Fourier coefficients agree
are equal. -/
theorem eq_of_forall_pnat_padicCoeff_eq {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f₁ f₂ : OrdinaryEigenform p i_inf i_p N}
    (h : ∀ n : ℕ+, f₁.padicCoeff n = f₂.padicCoeff n) : f₁ = f₂ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [f₁.fourierCoeff_zero, f₂.fourierCoeff_zero]
  · have halg : f₁.algCoeff n = f₂.algCoeff n :=
      i_p.injective (h ⟨n, Nat.pos_of_ne_zero hn⟩)
    rw [← f₁.map_algCoeff_inf n, ← f₂.map_algCoeff_inf n, halg]

/-- Predicate asserting that $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(\overline{\mathbb{Q}_p})$ is a continuous, totally odd, absolutely irreducible
$p$-adic Galois representation attached to an `OrdinaryEigenform` $f$ of tame level $N$: realized
via `PaperLib.HeckeRing.GL2.Eigenform.IsPadicGaloisRep` on a classical eigenform $F \in
S_k(\Gamma_1(N p^{r'+1}), \chi_F)$ representing $f$ (matching both Frobenius trace and determinant
outside $N p$). -/
def IsPadicGaloisRep {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)) : Prop :=
  ∃ (r' : ℕ), ∃ _ : NeZero (N * p ^ (r' + 1)),
    ∃ F : Eigenform (N * p ^ (r' + 1)) (f.weight : ℤ),
      (∀ n : ℕ, (qExpansion 1 F.toCuspForm).coeff n = f.fourierCoeff n) ∧
      PaperLib.HeckeRing.GL2.Eigenform.IsPadicGaloisRep p i_inf i_p F ρ

/-- Definitional unfolding of `OrdinaryEigenform.IsPadicGaloisRep`. -/
theorem isPadicGaloisRep_def {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)) :
    f.IsPadicGaloisRep ρ =
      ∃ (r' : ℕ), ∃ _ : NeZero (N * p ^ (r' + 1)),
        ∃ F : Eigenform (N * p ^ (r' + 1)) (f.weight : ℤ),
          (∀ n : ℕ, (qExpansion 1 F.toCuspForm).coeff n = f.fourierCoeff n) ∧
          PaperLib.HeckeRing.GL2.Eigenform.IsPadicGaloisRep p i_inf i_p F ρ := rfl

/-- Unramifiedness and Frobenius trace identity for any Galois representation satisfying
`OrdinaryEigenform.IsPadicGaloisRep`. -/
theorem IsPadicGaloisRep.inertia_and_trace {p : ℕ} [hp : Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f : OrdinaryEigenform p i_inf i_p N}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓNp : ¬ ℓ ∣ N * p)
    (Q : Ideal (NumberField.RingOfIntegers (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
    ∀ frob : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ frob Q →
      Matrix.trace (ρ frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) = f.padicCoeff ℓ := by
  obtain ⟨r', _, F, hF, -, -, -, hfrob⟩ := hρ
  have hℓMp : ¬ ℓ ∣ (N * p ^ (r' + 1)) * p := fun hd ↦ hℓNp <| by
    rcases hℓ.dvd_mul.mp hd with h₁ | h₂
    · rcases hℓ.dvd_mul.mp h₁ with hN | hp_pow
      · exact dvd_mul_of_dvd_left hN p
      · exact dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hp_pow) N
    · exact dvd_mul_of_dvd_right h₂ N
  obtain ⟨a, _, ha, _, hQ⟩ := hfrob ℓ hℓ hℓMp
  obtain ⟨hinert, htrdet⟩ := hQ Q
  have ha_eq : a = f.algCoeff ℓ :=
    i_inf.injective (ha.trans ((hF ℓ).trans (f.map_algCoeff_inf ℓ).symm))
  exact ⟨hinert, fun frob hfrobQ ↦ (htrdet frob hfrobQ).1.trans (by rw [ha_eq, f.padicCoeff_def])⟩

end OrdinaryEigenform

end OrdinaryEigenforms

/-! ### $p$-stabilization of $p$-ordinary eigenforms (under standard Lean axioms)-/

section PStabilization

/-- Predicate asserting that a classical full Hecke eigenform $g \in S_k(\Gamma_1(N), \chi_g)$ is
$p$-ordinary relative to $(i_\infty, i_p)$, i.e., its $p$-th Fourier coefficient corresponds under
$i_\infty$ to an element of $\overline{\mathbb{Q}}$ of $p$-adic norm $1$ under $i_p$. -/
def IsPOrdinaryEigenform (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] {k : ℤ} (g : Eigenform N k) : Prop :=
  ∃ a_p : AlgebraicClosure ℚ,
    i_inf a_p = (qExpansion 1 g.toCuspForm).coeff p ∧ ‖i_p a_p‖ = 1

/-- Definitional unfolding of `IsPOrdinaryEigenform`. -/
theorem isPOrdinaryEigenform_def (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] {k : ℤ} (g : Eigenform N k) :
    IsPOrdinaryEigenform p i_inf i_p g =
      (∃ a_p : AlgebraicClosure ℚ,
        i_inf a_p = (qExpansion 1 g.toCuspForm).coeff p ∧ ‖i_p a_p‖ = 1) := rfl

/-- **$p$-stabilization of a normalized $p$-ordinary eigenform (under standard Lean axioms)**: for
  any prime $p \nmid N$
and normalized full Hecke eigenform $g \in S_k(\Gamma_1(N), \chi_g)$ of weight $k \ge 2$ satisfying
`IsPOrdinaryEigenform p i_inf i_p g`, there exist a $p$-adic unit root $\alpha \in
\overline{\mathbb{Q}}$ ($\|i_p(\alpha)\| = 1$) of $X^2 - a_p(g) X + \chi_g(p) p^{k-1}$ and a
normalized full Hecke eigenform $G \in S_k(\Gamma_1(N p))$ with $(q\text{-coeff})_p(G) =
i_\infty(\alpha)$ and $(q\text{-coeff})_n(G) = a_n(g)$ for every $n$ not divisible by $p$. -/
theorem exists_pStabilized_eigenform (p : ℕ) [hp : Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] (hpN : ¬ p ∣ N) {k : ℕ} (hk : 2 ≤ k)
    (g : Eigenform N (k : ℤ)) (hnorm : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hord : IsPOrdinaryEigenform p i_inf i_p g) :
    have _ : NeZero (N * p ^ (0 + 1)) :=
      ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hp.out.ne_zero)⟩
    ∃ (G : Eigenform (N * p ^ (0 + 1)) (k : ℤ)) (α : AlgebraicClosure ℚ),
      ‖i_p α‖ = 1 ∧
      (qExpansion 1 G.toCuspForm).coeff 1 = 1 ∧
      (qExpansion 1 G.toCuspForm).coeff p = i_inf α ∧
      ∀ n : ℕ, ¬ p ∣ n →
        (qExpansion 1 G.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n := by
  let M := N * p ^ (0 + 1)
  have _ : NeZero M := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hp.out.ne_zero)⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a_p, ha_p_inf, ha_p_norm⟩ := hord
  have hpN_cop : p.Coprime N := hp.out.coprime_iff_not_dvd.mpr hpN
  let u_p : (ZMod N)ˣ := ZMod.unitOfCoprime p hpN_cop
  have hχ_int : IsIntegral ℤ (g.χ u_p : ℂ) := by
    refine ⟨Polynomial.X ^ Fintype.card (ZMod N)ˣ - 1,
      Polynomial.monic_X_pow_sub_C _ (Fintype.card_pos.ne'), ?_⟩
    have hpow : (g.χ u_p : ℂ) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hpow, sub_self]
  obtain ⟨c_p, hc_p_int, hc_p_inf⟩ := exists_algebraicClosure_eq_of_isIntegral i_inf hχ_int
  have hc_p_norm : ‖i_p c_p‖ ≤ 1 := by
    refine norm_padicAlgCl_le_one_of_isIntegral p ?_
    obtain ⟨P, hPm, hPe⟩ := hc_p_int
    refine ⟨P, hPm, ?_⟩
    have hmap := congrArg i_p hPe
    rwa [map_zero, Polynomial.hom_eval₂,
      Subsingleton.elim (i_p.comp (algebraMap ℤ (AlgebraicClosure ℚ)))
        (algebraMap ℤ (PadicAlgCl p))] at hmap
  have hp_norm : ‖(p : PadicAlgCl p)‖ < 1 := by
    have hp_eq : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
    rw [hp_eq, PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hpk_norm : ‖(p : PadicAlgCl p) ^ (k - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp_norm (by omega)
  have hb_norm : ‖i_p (c_p * (p : AlgebraicClosure ℚ) ^ (k - 1))‖ < 1 := by
    rw [map_mul, map_pow, map_natCast, norm_mul]
    calc
      ‖i_p c_p‖ * ‖(p : PadicAlgCl p) ^ (k - 1)‖ ≤ 1 * ‖(p : PadicAlgCl p) ^ (k - 1)‖ :=
        mul_le_mul_of_nonneg_right hc_p_norm (norm_nonneg _)
      _ < 1 := by simpa using hpk_norm
  obtain ⟨α, β, hsum, hprod, hα_norm, _⟩ :=
    exists_unit_and_lt_one_roots_of_norm_eq_one p i_p ha_p_norm hb_norm
  have hd1 : 1 * N ∣ M := ⟨p, by dsimp [M]; ring⟩
  have hdp : p * N ∣ M := ⟨1, by dsimp [M]; ring⟩
  let V1g : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) :=
    CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd hd1) g.toCuspForm
  let Vpg : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) :=
    CuspForm.levelRaise p (Gamma1_map_le_conjAct_scaleGL_of_dvd hdp) g.toCuspForm
  let Gc : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) := V1g - (i_inf β) • Vpg
  let χ' : (ZMod M)ˣ →* ℂˣ := g.χ.comp (ZMod.unitsMap (dvd_mul_right N (p ^ (0 + 1))))
  have hV1χ : V1g ∈ cuspFormCharSpace (k : ℤ) χ' :=
    CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hd1 g.χ g.mem_charSpace
  have hVpχ : Vpg ∈ cuspFormCharSpace (k : ℤ) χ' :=
    CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hdp g.χ g.mem_charSpace
  have hGχ : Gc ∈ cuspFormCharSpace (k : ℤ) χ' :=
    Submodule.sub_mem _ hV1χ (Submodule.smul_mem _ _ hVpχ)
  have hqGc : ∀ n : ℕ, (qExpansion 1 Gc).coeff n =
      (qExpansion 1 g.toCuspForm).coeff n -
        i_inf β * (if p ∣ n then (qExpansion 1 g.toCuspForm).coeff (n / p) else 0) := by
    intro n
    have hΓM := one_mem_strictPeriods_Gamma1_map M
    have hΓN := one_mem_strictPeriods_Gamma1_map N
    dsimp [Gc, V1g, Vpg]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hΓM, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos hΓM, map_sub, map_smul, smul_eq_mul,
      CuspForm.qExpansion_levelRaise_coeff hΓN, CuspForm.qExpansion_levelRaise_coeff hΓN]
    simp
  have hGc_one : (qExpansion 1 Gc).coeff 1 = 1 := by
    rw [hqGc 1, ite_eq_right hp.out.not_dvd_one, mul_zero, sub_zero, hnorm]
  have hGc_ne : Gc ≠ 0 := by
    intro h0
    have hc0 : (qExpansion 1 Gc).coeff 1 = 0 := by
      rw [h0, FunLike.coe_zero, qExpansion_zero, map_zero]
    exact one_ne_zero (hGc_one.symm.trans hc0)
  have hGc_p : (qExpansion 1 Gc).coeff p = i_inf α := by
    rw [hqGc p, ite_eq_left dvd_rfl, Nat.div_self hp.out.pos, hnorm, mul_one, ← ha_p_inf, ← hsum,
      map_add, add_sub_cancel_right]
  have hGc_not_dvd : ∀ n : ℕ, ¬ p ∣ n →
      (qExpansion 1 Gc).coeff n = (qExpansion 1 g.toCuspForm).coeff n := by
    intro n hpn
    rw [hqGc n, ite_eq_right hpn, mul_zero, sub_zero]
  have heigen : ∀ q : ℕ, q.Prime → ∃ c : ℂ,
      heckeRingHomCuspCharSpace (k : ℤ) χ' (heckeTGeneratorGamma0 M q) ⟨Gc, hGχ⟩ =
        c • ⟨Gc, hGχ⟩ := by
    intro q hq
    have _ : NeZero q := ⟨hq.ne_zero⟩
    by_cases hqp : q = p
    · subst hqp
      refine ⟨i_inf α, Subtype.ext ?_⟩
      rw [Submodule.coe_smul, coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (k : ℤ) χ' hq]
      change heckeTCuspNat (k : ℤ) q Gc = (i_inf α) • Gc
      dsimp only [Gc]
      rw [map_sub, map_smul]
      have hd_mul : q * 1 * N ∣ M := ⟨1, by dsimp [M]; ring⟩
      have hVp_eq : Vpg = CuspForm.levelRaise (q * 1)
          (Gamma1_map_le_conjAct_scaleGL_of_dvd hd_mul) g.toCuspForm := by
        ext τ
        simp [Vpg]
      have hU_Vp : heckeTCuspNat (k : ℤ) q Vpg = V1g := by
        rw [hVp_eq, heckeTCuspNat_levelRaise_mul (k : ℤ) hd_mul]
      have hd_sub : 1 * q * N ∣ M := ⟨1, by dsimp [M]; ring⟩
      have hV1_eq : V1g = CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd
          ((mul_dvd_mul_right (dvd_mul_right 1 q) N).trans hd_sub)) g.toCuspForm := rfl
      have hU_V1 : heckeTCuspNat (k : ℤ) q V1g =
          (i_inf a_p) • V1g - ((q : ℂ) ^ ((k : ℤ) - 1) * i_inf c_p) • Vpg := by
        rw [hV1_eq, heckeTCuspNat_levelRaise_eq_sub (k : ℤ) hq (Nat.coprime_one_right q) hd_sub,
          g.heckeTCuspNat_eq_eigenvalue_smul hq, diamondOpCuspNat_of_coprime (k : ℤ) hpN_cop,
          diamondOpCusp_apply_of_mem_cuspFormCharSpace (k : ℤ) g.χ u_p g.mem_charSpace]
        have heig_q : g.eigenvalue ⟨q, hq.pos⟩ = i_inf a_p := by
          have h1 := g.qExpansion_coeff_eq_eigenvalue_mul_coeff_one ⟨q, hq.pos⟩
          rw [hnorm, mul_one] at h1
          exact h1.symm.trans ha_p_inf.symm
        have hlin1 : CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd
            ((mul_dvd_mul_right (dvd_mul_right 1 q) N).trans hd_sub))
              (g.eigenvalue ⟨q, hq.pos⟩ • g.toCuspForm) = (i_inf a_p) • V1g := by
          rw [heig_q, ← CuspForm.levelRaiseₗ_apply, map_smul, CuspForm.levelRaiseₗ_apply]
        have hlinp : CuspForm.levelRaise (1 * q)
            (Gamma1_map_le_conjAct_scaleGL_of_dvd hd_sub) ((g.χ u_p : ℂ) • g.toCuspForm) =
            (i_inf c_p) • Vpg := by
          rw [← hc_p_inf, ← CuspForm.levelRaiseₗ_apply, map_smul, CuspForm.levelRaiseₗ_apply]
          congr 1
          ext τ
          simp [Vpg]
        rw [hlin1, hlinp, smul_smul]
      rw [hU_V1, hU_Vp]
      have hpowC : (q : ℂ) ^ ((k : ℤ) - 1) = (q : ℂ) ^ (k - 1) := by
        have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
        rw [hsub, zpow_natCast]
      have hprodC : (q : ℂ) ^ ((k : ℤ) - 1) * i_inf c_p = i_inf α * i_inf β := by
        rw [hpowC, mul_comm, ← map_natCast i_inf q, ← map_pow, ← map_mul, ← hprod, map_mul]
      have hsumC : i_inf a_p = i_inf α + i_inf β := by
        rw [← hsum, map_add]
      rw [hprodC, hsumC]
      ext τ
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · refine ⟨g.eigenvalue ⟨q, hq.pos⟩, Subtype.ext ?_⟩
      rw [Submodule.coe_smul, coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (k : ℤ) χ' hq]
      change heckeTCuspNat (k : ℤ) q Gc = g.eigenvalue ⟨q, hq.pos⟩ • Gc
      dsimp only [Gc]
      rw [map_sub, map_smul]
      have hqp_cop : q.Coprime p :=
        hq.coprime_iff_not_dvd.mpr fun hdvd ↦
          hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hdvd)
      have hV1_smul : CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd hd1)
          (g.eigenvalue ⟨q, hq.pos⟩ • g.toCuspForm) = g.eigenvalue ⟨q, hq.pos⟩ • V1g := by
        rw [← CuspForm.levelRaiseₗ_apply, map_smul, CuspForm.levelRaiseₗ_apply]
      have hVp_smul : CuspForm.levelRaise p (Gamma1_map_le_conjAct_scaleGL_of_dvd hdp)
          (g.eigenvalue ⟨q, hq.pos⟩ • g.toCuspForm) = g.eigenvalue ⟨q, hq.pos⟩ • Vpg := by
        rw [← CuspForm.levelRaiseₗ_apply, map_smul, CuspForm.levelRaiseₗ_apply]
      by_cases hqN : q ∣ N
      · have hpf : q.primeFactors ⊆ N.primeFactors :=
          Nat.primeFactors_mono hqN (NeZero.ne N)
        have hT1 : heckeTCuspNat (k : ℤ) q V1g = g.eigenvalue ⟨q, hq.pos⟩ • V1g := by
          dsimp [V1g]
          rw [heckeTCuspNat_levelRaise_of_primeFactors_subset (k : ℤ) hd1 hpf
            (Nat.coprime_one_right q), g.heckeTCuspNat_eq_eigenvalue_smul hq, hV1_smul]
        have hTp : heckeTCuspNat (k : ℤ) q Vpg = g.eigenvalue ⟨q, hq.pos⟩ • Vpg := by
          dsimp [Vpg]
          rw [heckeTCuspNat_levelRaise_of_primeFactors_subset (k : ℤ) hdp hpf hqp_cop,
            g.heckeTCuspNat_eq_eigenvalue_smul hq, hVp_smul]
        rw [hT1, hTp, smul_sub, smul_comm]
      · have hqM_cop : q.Coprime M := by
          refine Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.mpr hqN) ?_
          simpa using hqp_cop
        have hT1 : heckeTCuspNat (k : ℤ) q V1g = g.eigenvalue ⟨q, hq.pos⟩ • V1g := by
          dsimp [V1g]
          rw [heckeTCuspNat_levelRaise (k : ℤ) hd1 hq hqM_cop,
            g.heckeTCuspNat_eq_eigenvalue_smul hq, hV1_smul]
        have hTp : heckeTCuspNat (k : ℤ) q Vpg = g.eigenvalue ⟨q, hq.pos⟩ • Vpg := by
          dsimp [Vpg]
          rw [heckeTCuspNat_levelRaise (k : ℤ) hdp hq hqM_cop,
            g.heckeTCuspNat_eq_eigenvalue_smul hq, hVp_smul]
        rw [hT1, hTp, smul_sub, smul_comm]
  refine ⟨Eigenform.ofForallPrime hGχ hGc_ne heigen, α, hα_norm, ?_, ?_, ?_⟩
  · simpa only [Eigenform.ofForallPrime_toCuspForm] using hGc_one
  · simpa only [Eigenform.ofForallPrime_toCuspForm] using hGc_p
  · intro n hpn
    simpa only [Eigenform.ofForallPrime_toCuspForm] using hGc_not_dvd n hpn

/-- **Canonical $p$-stabilization** of a normalized $p$-ordinary classical eigenform
$g \in S_k(\Gamma_1(N), \chi_g)$ ($p \nmid N$, $k \ge 2$) as a bundled
`OrdinaryEigenform p i_inf i_p N`. -/
noncomputable def pStabilize (p : ℕ) [hp : Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] (hpN : ¬ p ∣ N) {k : ℕ} (hk : 2 ≤ k)
    (g : Eigenform N (k : ℤ)) (hnorm : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hord : IsPOrdinaryEigenform p i_inf i_p g) :
    OrdinaryEigenform p i_inf i_p N :=
  let hst := exists_pStabilized_eigenform p i_inf i_p hpN hk g hnorm hord
  let G := hst.choose
  { weight := k
    two_le_weight := hk
    fourierCoeff := fun n ↦ (qExpansion 1 G.toCuspForm).coeff n
    fourierCoeff_one := hst.choose_spec.choose_spec.2.1
    exists_eigenform :=
      ⟨0, ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hp.out.ne_zero)⟩, G, fun _ ↦ rfl,
        hst.choose_spec.choose, hst.choose_spec.choose_spec.2.2.1.symm,
        hst.choose_spec.choose_spec.1⟩ }

@[simp, grind =]
theorem pStabilize_weight (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] (hpN : ¬ p ∣ N) {k : ℕ} (hk : 2 ≤ k)
    (g : Eigenform N (k : ℤ)) (hnorm : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hord : IsPOrdinaryEigenform p i_inf i_p g) :
    (pStabilize p i_inf i_p hpN hk g hnorm hord).weight = k := rfl

/-- At every index $n$ not divisible by $p$, the $n$-th Fourier coefficient of the $p$-stabilization
`pStabilize` coincides with the $n$-th Fourier coefficient of $g$. -/
@[simp, grind =]
theorem pStabilize_fourierCoeff_of_not_dvd (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] (hpN : ¬ p ∣ N) {k : ℕ} (hk : 2 ≤ k)
    (g : Eigenform N (k : ℤ)) (hnorm : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hord : IsPOrdinaryEigenform p i_inf i_p g) {n : ℕ} (hpn : ¬ p ∣ n) :
    (pStabilize p i_inf i_p hpN hk g hnorm hord).fourierCoeff n =
      (qExpansion 1 g.toCuspForm).coeff n :=
  (exists_pStabilized_eigenform p i_inf i_p hpN hk g hnorm hord).choose_spec.choose_spec.2.2.2
    n hpn

end PStabilization

/-! ### Level-one $(N = 1, p = 11)$ witness and $p = 2, 3$ elliptic torsion sharpness -/

section ConcreteWitnessesAndSharpness

private def e4IntCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, (d : ℤ) ^ 3

private def e6IntCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else -504 * ∑ d ∈ n.divisors, (d : ℤ) ^ 5

private def mulIntCoeff (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2

private lemma coeff_e4IntSeries (n : ℕ) :
    ((1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3 : PowerSeries ℤ)).coeff n = e4IntCoeff n := by
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [e4IntCoeff]
  · simp [e4IntCoeff, hn, ArithmeticFunction.sigma_apply]

private lemma coeff_e6IntSeries (n : ℕ) :
    ((1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5 : PowerSeries ℤ)).coeff n = e6IntCoeff n := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [e6IntCoeff]
  · simp [e6IntCoeff, hn, ArithmeticFunction.sigma_apply, sub_eq_add_neg]

private lemma e4_cube_sub_e6_sq_coeff_eleven :
    mulIntCoeff e4IntCoeff (mulIntCoeff e4IntCoeff e4IntCoeff) 11 -
      mulIntCoeff e6IntCoeff e6IntCoeff 11 = 1728 * 534612 := by
  decide

/-- **Ramanujan's $\tau(11) = 534612$**: the $q^{11}$-coefficient of the modular discriminant
$\Delta = (E_4^3 - E_6^2) / 1728 \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$ equals $534612$. -/
theorem discriminant_qExpansion_coeff_eleven :
    (qExpansion 1 ModularForm.discriminant).coeff 11 = 534612 := by
  let A : PowerSeries ℤ := 1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3
  let B : PowerSeries ℤ := 1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5
  have hAB : (A ^ 3 - B ^ 2).coeff 11 = 1728 * 534612 := by
    have hA3 : (A ^ 3).coeff 11 =
        mulIntCoeff e4IntCoeff (mulIntCoeff e4IntCoeff e4IntCoeff) 11 := by
      rw [show A ^ 3 = A * (A * A) by ring, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [coeff_e4IntSeries, PowerSeries.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      rw [coeff_e4IntSeries, coeff_e4IntSeries]
    have hB2 : (B ^ 2).coeff 11 = mulIntCoeff e6IntCoeff e6IntCoeff 11 := by
      rw [sq, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [coeff_e6IntSeries, coeff_e6IntSeries]
    rw [map_sub, hA3, hB2, e4_cube_sub_e6_sq_coeff_eleven]
  rw [TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    TauCeti.ModularForm.qExpansion_E₄_eq, TauCeti.ModularForm.qExpansion_E₆_eq]
  change ((1728 : ℂ)⁻¹ • ((A.map (Int.castRingHom ℂ)) ^ 3 -
      (B.map (Int.castRingHom ℂ)) ^ 2)).coeff 11 = 534612
  rw [← map_pow, ← map_pow, ← map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_map, hAB]
  norm_num

/-- Canonical `Fact (Nat.Prime 11)` instance for the intended-domain level-one witness. -/
instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Lehmer's $11$-adic unit property of $\tau(11)$**: since $534612 = 1 + 11 \cdot 48601$, its
$11$-adic spectral norm in `PadicAlgCl 11` equals $1$. -/
theorem norm_fiveHundredThirtyFourThousandSixHundredTwelve_padicAlgCl_eleven :
    ‖(534612 : PadicAlgCl 11)‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[11] (PadicAlgCl 11)) 534612, PadicAlgCl.norm_extends]
  have hsplit : (534612 : ℚ_[11]) = 1 + (11 : ℚ_[11]) * ((48601 : ℤ) : ℚ_[11]) := by norm_num
  have hlt : ‖(11 : ℚ_[11]) * ((48601 : ℤ) : ℚ_[11])‖ < ‖(1 : ℚ_[11])‖ := by
    have h11 : ‖(11 : ℚ_[11])‖ = (11 : ℝ)⁻¹ := Padic.norm_p
    have h48 : ‖((48601 : ℤ) : ℚ_[11])‖ ≤ 1 := Padic.norm_int_le_one 48601
    rw [norm_mul, h11, norm_one]
    calc
      (11 : ℝ)⁻¹ * ‖((48601 : ℤ) : ℚ_[11])‖ ≤ (11 : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h48 (by positivity)
      _ < 1 := by norm_num
  have hle : ‖(11 : ℚ_[11]) * ((48601 : ℤ) : ℚ_[11])‖ ≤ 1 := by simpa using hlt.le
  rw [hsplit, Padic.add_eq_max_of_ne hlt.ne', norm_one, max_eq_left hle]

/-- **$11$-ordinarity of the Ramanujan discriminant eigenform $\Delta$ (under standard Lean
  axioms)**:
`TauCeti.discriminantEigenform` of level $1$ and weight $12$ is $11$-ordinary under any embeddings
$(i_\infty, i_{11})$. -/
theorem isPOrdinaryEigenform_discriminant_eleven
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11) :
    IsPOrdinaryEigenform 11 i_inf i_11 TauCeti.discriminantEigenform := by
  refine ⟨(534612 : AlgebraicClosure ℚ), ?_, ?_⟩
  · rw [map_ofNat, TauCeti.coe_discriminantEigenform]
    exact discriminant_qExpansion_coeff_eleven.symm
  · rw [map_ofNat]
    exact norm_fiveHundredThirtyFourThousandSixHundredTwelve_padicAlgCl_eleven

/-- **Concrete intended-domain $(N = 1, p = 11)$ classical $11$-ordinary eigenform**: the
$11$-stabilization of $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$. -/
noncomputable def discriminantOrdinaryEigenform
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11) :
    OrdinaryEigenform 11 i_inf i_11 1 :=
  pStabilize 11 i_inf i_11 (by decide : ¬ 11 ∣ 1) (by decide : 2 ≤ 12)
    TauCeti.discriminantEigenform
    (by simpa using ModularForm.discriminant_qExpansion_coeff_one)
    (isPOrdinaryEigenform_discriminant_eleven i_inf i_11)

@[simp, grind =]
theorem discriminantOrdinaryEigenform_weight
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11) :
    (discriminantOrdinaryEigenform i_inf i_11).weight = 12 := rfl

@[simp, grind =]
theorem discriminantOrdinaryEigenform_fourierCoeff_two
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11) :
    (discriminantOrdinaryEigenform i_inf i_11).fourierCoeff 2 = -24 := by
  rw [discriminantOrdinaryEigenform,
    pStabilize_fourierCoeff_of_not_dvd 11 i_inf i_11 _ _ _ _ _ (by decide : ¬ 11 ∣ 2),
    TauCeti.coe_discriminantEigenform]
  exact TauCeti.ModularForm.discriminant_qExpansion_coeff_two

/-- **Hypothesis-sharpness witness at $p = 2$**: $\Gamma_1(1) = \mathrm{SL}_2(\mathbb{Z})$ contains
the elliptic matrix $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ of exact order $4$, and
$\Gamma_1(2)$ contains $-I = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$ of exact order $2$
($2$-power torsion obstructing the $p \ge 5$ smoothness hypothesis of Hida's freeness theorem at
$N = 1$). -/
theorem modularGroup_S_torsion_gamma1_one :
    ModularGroup.S ∈ CongruenceSubgroup.Gamma1 1 ∧
      ModularGroup.S ≠ 1 ∧ ModularGroup.S ^ 2 ≠ 1 ∧ ModularGroup.S ^ 4 = 1 ∧
      (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma1 2 ∧
      (-1 : SL(2, ℤ)) ≠ 1 ∧ (-1 : SL(2, ℤ)) ^ 2 = 1 := by
  refine ⟨(CongruenceSubgroup.Gamma1_mem 1 ModularGroup.S).mpr
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, ?_, ?_,
    (CongruenceSubgroup.Gamma1_mem 2 (-1)).mpr (by decide), ?_, by simp⟩
  · intro h
    have h00 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp [ModularGroup.coe_S] at h00
  · intro h
    have h00 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp [sq, ModularGroup.coe_S] at h00
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, ModularGroup.coe_S]
  · intro h
    have h00 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp at h00

/-- **Hypothesis-sharpness witness at $p = 3$**: $\Gamma_1(1) = \mathrm{SL}_2(\mathbb{Z})$ contains
$(S T)^2 = \begin{pmatrix} -1 & -1 \\ 1 & 0 \end{pmatrix}$ of exact order $3$, and $\Gamma_1(3)$
contains $\gamma_3 = \begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix}$ of exact order $3$
($3$-torsion obstructing the $p \ge 5$ smoothness hypothesis of Hida's freeness theorem at
$N = 1$). -/
theorem modularGroup_ST_sq_torsion_gamma1_one :
    (ModularGroup.S * ModularGroup.T) ^ 2 ∈ CongruenceSubgroup.Gamma1 1 ∧
      (ModularGroup.S * ModularGroup.T) ^ 2 ≠ 1 ∧
      ((ModularGroup.S * ModularGroup.T) ^ 2) ^ 3 = 1 ∧
      ∃ γ₃ : SL(2, ℤ), γ₃ ∈ CongruenceSubgroup.Gamma1 3 ∧ γ₃ ≠ 1 ∧ γ₃ ^ 3 = 1 := by
  refine ⟨(CongruenceSubgroup.Gamma1_mem 1 ((ModularGroup.S * ModularGroup.T) ^ 2)).mpr
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp [sq, ModularGroup.coe_S, ModularGroup.coe_T] at h00
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, ModularGroup.coe_S, ModularGroup.coe_T]
  · let γ₃ : SL(2, ℤ) :=
      ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 3 else -2), by decide⟩
    refine ⟨γ₃, (CongruenceSubgroup.Gamma1_mem 3 γ₃).mpr (by decide), ?_, ?_⟩
    · intro h
      have h01 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
      simp [γ₃] at h01
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> decide

end ConcreteWitnessesAndSharpness

end HidaFamily

