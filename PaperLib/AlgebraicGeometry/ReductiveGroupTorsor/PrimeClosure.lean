module

public import PaperLib.FieldTheory.Galois.PClosedField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.RingTheory.Norm.Units

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# $p$-Closed Fields, Prime-to-$p$ Closures, and Bivariate Artin--Schreier Norm Obstructions

Develops $p$-closed field characterizations (`Field.isPClosed_tfae`), bivariate maximal
prime-to-$p$ closures (`Field.BivarPClosure`) on top of
`PaperLib.FieldTheory.Galois.PClosedField` (`Field.IsPClosed`, `Field.pClosure`), polynomial
left-multiplication matrix determinant degrees (`Algebra.polyLeftMulMatrix`), and characteristic-$p$
Artin--Schreier norm obstructions.

## Main declarations
- `Real.not_isPClosed_three`, `Rat.not_isPClosed`, `Field.IsPClosed.of_forall_finrank_not_dvd`,
  `Field.isPClosed_tfae`, `Field.BivarPClosure`, `Field.BivarPClosure.ringEquivPClosure`,
  `Field.BivarPClosure.isPClosed`.
- `Algebra.polyLeftMulMatrix`, `Algebra.det_polyLeftMulMatrix_ne_zero`,
  `Algebra.natDegree_det_polyLeftMulMatrix`, `RatFunc.dvd_of_norm_eq_X_zpow`,
  `RatFunc.dvd_of_norm_eq_X_pow`, `RatFunc.pow_sub_ne_X`,
  `Field.BivarPClosure.exists_cyclic_galois_notMem_range_normUnits`.
-/

public section
noncomputable section
open Polynomial IntermediateField
universe u v
namespace Field
section IsPClosed
/-- The field $\mathbb{R}$ is not $3$-closed. -/
theorem _root_.Real.not_isPClosed_three : ¬ IsPClosed 3 ℝ :=
  Real.not_isPClosed_of_ne_two (by decide)

/-- For every prime $p$, the field $\mathbb{Q}$ of rational numbers is not $p$-closed. -/
theorem _root_.Rat.not_isPClosed (p : ℕ) [Fact p.Prime] : ¬ IsPClosed p ℚ := fun h ↦ by
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hno_root : ∀ b : ℚ, b ^ q ≠ 2 := fun b hb ↦ by
    have hden_ne : (b.den : ℚ) ^ q ≠ 0 := pow_ne_zero q (Nat.cast_ne_zero.mpr b.den_nz)
    have hq_eq : (b.num : ℚ) ^ q = 2 * (b.den : ℚ) ^ q :=
      (div_eq_iff hden_ne).mp (by rw [← div_pow, Rat.num_div_den, hb])
    have hnum_den : b.num ^ q = 2 * (b.den : ℤ) ^ q := by exact_mod_cast hq_eq
    have hnat : b.num.natAbs ^ q = 2 * b.den ^ q := by
      simpa [Int.natAbs_pow, Int.natAbs_mul] using congr_arg Int.natAbs hnum_den
    obtain ⟨m, hm⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨b.den ^ q, hnat⟩
    have h2q : 2 ^ (q - 2 + 2) = 2 * (2 * 2 ^ (q - 2)) := by rw [pow_add]; ring
    rw [Nat.sub_add_cancel hq.two_le] at h2q
    have h2 : 2 * b.den ^ q = 2 * (2 * (2 ^ (q - 2) * m ^ q)) := by
      rw [← hnat, hm, mul_pow, h2q]; ring
    have hdvd_den : 2 ∣ b.den := Nat.prime_two.dvd_of_dvd_pow
      ⟨2 ^ (q - 2) * m ^ q, Nat.mul_left_cancel Nat.zero_lt_two h2⟩
    exact absurd (Nat.dvd_gcd ⟨m, hm⟩ hdvd_den) (by rw [b.reduced.gcd_eq_one]; decide)
  obtain ⟨_ | k, hk⟩ :=
    h.exists_natDegree_eq_pow_of_irreducible (irreducible_X_pow_sub_C_of_prime hq hno_root)
  · exact hq.ne_one (by rwa [natDegree_X_pow_sub_C] at hk)
  · rw [natDegree_X_pow_sub_C] at hk
    rcases hq.eq_one_or_self_of_dvd p ⟨p ^ k, by rw [hk, pow_succ']⟩ with hp1 | hpq
    · exact (Fact.out : p.Prime).ne_one hp1
    · omega

/-- If $p$ is prime and every finite intermediate field $M$ of $\overline{K} / K$ of degree not
divisible by $p$ has degree $1$, then $K$ is $p$-closed. -/
theorem IsPClosed.of_forall_finrank_not_dvd {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]
    (h : ∀ (M : IntermediateField K (AlgebraicClosure K)),
      FiniteDimensional K M → ¬ p ∣ Module.finrank K M → Module.finrank K M = 1) : IsPClosed p K :=
  isPClosed_of_forall_adjoin_simple_not_dvd fun γ hndvd ↦ by
    have hfin : FiniteDimensional K K⟮γ⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral γ)
    have hfin1 : Module.finrank K K⟮γ⟯ = 1 := h K⟮γ⟯ hfin hndvd
    have hinj : Function.Injective (Algebra.linearMap K K⟮γ⟯) := (algebraMap K K⟮γ⟯).injective
    have htop : LinearMap.range (Algebra.linearMap K K⟮γ⟯) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hinj).trans ((Module.finrank_self K).trans hfin1.symm))
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp
      (htop.symm ▸ Submodule.mem_top : (⟨γ, mem_adjoin_simple_self K γ⟩ : K⟮γ⟯) ∈ _)
    exact IntermediateField.mem_bot.mpr ⟨c, congr_arg Subtype.val hc⟩

/-- Three-way characterization of $p$-closed fields ($p$ prime): `Field.IsPClosed p K`, prime-power
degrees of finite extensions, and triviality of finite extensions of degree coprime to $p$. -/
theorem isPClosed_tfae (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] : List.TFAE [IsPClosed p K,
    ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      ∃ k : ℕ, Module.finrank K L = p ^ k,
    ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      ¬ p ∣ Module.finrank K L → Module.finrank K L = 1] := by
  tfae_have 1 → 2 := fun h L _ _ _ ↦ h.exists_finrank_eq_pow L
  tfae_have 2 → 3 := fun h L _ _ _ hndvd ↦ by
    obtain ⟨_ | k, hk⟩ := h L
    · simpa using hk
    · exact absurd ⟨p ^ k, by rw [hk, pow_succ']⟩ hndvd
  tfae_have 3 → 1 := fun h ↦ IsPClosed.of_forall_finrank_not_dvd fun M _ ↦ h M
  tfae_finish
end IsPClosed
section PClosure
private lemma lift_poly_of_coeff_mem {K₀ K : Type u} [Field K₀] [Field K] (ι : K₀ →+* K) (Q : K[X])
    (hQ : ∀ n ∈ Q.support, Q.coeff n ∈ Set.range ι) : ∃ Q₀ : K₀[X], Q₀.map ι = Q := by
  classical
  have hQ' : ∀ n, ∃ c : K₀, ι c = Q.coeff n := fun n ↦ if hn : n ∈ Q.support then hQ n hn
    else ⟨0, by rw [map_zero, Polynomial.notMem_support_iff.mp hn]⟩
  choose c hc using hQ'; refine ⟨∑ n ∈ Q.support, monomial n (c n), by
    ext n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n
        (fun m _ hmn ↦ ite_eq_right_iff.mpr fun hnm ↦ absurd hnm hmn) (fun h ↦ absurd hn h)]
      simp [hc n]
    · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ n from fun h ↦ hn (h ▸ hm)],
        Polynomial.notMem_support_iff.mp hn, map_zero]⟩

/-- The $p$-closure of $F(x)(y)$ (`RatFunc (RatFunc F)`), defined as a dedicated carrier so its
canonical $F$-algebra structure is synthesized without instance diamonds. -/
@[expose] def BivarPClosure (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : Type u :=
  pClosure p (RatFunc (RatFunc F))

/-- Definitional unfolding of `Field.BivarPClosure F p`. -/
theorem BivarPClosure_def (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : BivarPClosure F p =
    pClosure p (RatFunc (RatFunc F)) := rfl

namespace BivarPClosure
/-- Field structure on `Field.BivarPClosure F p`. -/
instance instField (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : Field (BivarPClosure F p) :=
  inferInstanceAs (Field (pClosure p (RatFunc (RatFunc F))))

/-- Ring equivalence `Field.BivarPClosure F p ≃+* Field.pClosure p (RatFunc (RatFunc F))`. -/
@[expose] def ringEquivPClosure (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : BivarPClosure F p
    ≃+* pClosure p (RatFunc (RatFunc F)) :=
  RingEquiv.refl (pClosure p (RatFunc (RatFunc F)))

/-- Definitional unfolding of `Field.BivarPClosure.ringEquivPClosure`. -/
theorem ringEquivPClosure_def (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : ringEquivPClosure F p
    = RingEquiv.refl (pClosure p (RatFunc (RatFunc F))) := rfl

/-- Evaluation of `Field.BivarPClosure.ringEquivPClosure` on elements. -/
@[simp, grind =] theorem ringEquivPClosure_apply (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    (x : BivarPClosure F p) : (ringEquivPClosure F p x : pClosure p (RatFunc (RatFunc F))) = x :=
    rfl

/-- Evaluation of the inverse of `Field.BivarPClosure.ringEquivPClosure` on elements. -/
@[simp, grind =] theorem ringEquivPClosure_symm_apply (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    (x : pClosure p (RatFunc (RatFunc F))) : ((ringEquivPClosure F p).symm x : BivarPClosure F p) =
    x := rfl

/-- Canonical $F$-algebra structure on `Field.BivarPClosure F p`. -/
instance instAlgebra (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] : Algebra F (BivarPClosure F p)
    := ((ringEquivPClosure F p).symm.toRingHom.comp
    ((algebraMap (RatFunc (RatFunc F)) (pClosure p (RatFunc (RatFunc F)))).comp
      ((algebraMap (RatFunc F) (RatFunc (RatFunc F))).comp (algebraMap F (RatFunc F))))).toAlgebra

/-- `Field.BivarPClosure F p` is $p$-closed. -/
theorem isPClosed (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] :
    IsPClosed p (BivarPClosure F p) :=
  (ringEquivPClosure F p).symm.isPClosed (isPClosed_pClosure p (RatFunc (RatFunc F)))
end BivarPClosure
end PClosure
end Field

section PolynomialMatrixDeterminantDegree
namespace Algebra
private lemma prod_coeff_eq_zero_and_lead {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (Q : ι → R[X]) (d : ℕ) (hdeg : ∀ a ∈ s, ∀ k : ℕ, d < k → (Q a).coeff k = 0) :
    (∀ m : ℕ, s.card * d < m → (∏ a ∈ s, Q a).coeff m = 0) ∧ (∏ a ∈ s, Q a).coeff (s.card * d) = ∏ a
    ∈ s, (Q a).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    simp only [Finset.card_empty, zero_mul] at hm; simp [Polynomial.coeff_one, hm.ne']
  | insert a s ha ih =>
    have h_a : ∀ k : ℕ, d < k → (Q a).coeff k = 0 := hdeg a (Finset.mem_insert_self a s)
    obtain ⟨ih_gt, ih_eq⟩ := ih fun b hb ↦ hdeg b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]; refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [add_one_mul] at hm; rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
      have hsum : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
      by_cases h1 : d < uv.1
      · rw [h_a uv.1 h1, zero_mul]
      · rw [ih_gt uv.2 (by omega), mul_zero]
    · have hcard_mul : (s.card + 1) * d = d + s.card * d := by ring
      rw [hcard_mul, Polynomial.coeff_mul, Finset.prod_insert ha, ← ih_eq]
      have hmem_anti : (d, s.card * d) ∈ Finset.antidiagonal (d + s.card * d) :=
        Finset.mem_antidiagonal.mpr rfl
      refine Finset.sum_eq_single (d, s.card * d) (fun uv huv hne ↦ ?_) fun h ↦ absurd hmem_anti h
      have hsum : uv.1 + uv.2 = d + s.card * d := Finset.mem_antidiagonal.mp huv
      by_cases h1 : d < uv.1
      · rw [h_a uv.1 h1, zero_mul]
      · have hne1 : uv.1 ≠ d := fun he1 ↦ hne (Prod.ext he1 (by omega))
        rw [ih_gt uv.2 (by omega), mul_zero]

/-- Given `b : Module.Basis (Fin n) F L` and `P : L[X]`, `Algebra.polyLeftMulMatrix b P` is the $n
\times n$ matrix over `F[X]` with degree-$k$ coefficient matrix `Algebra.leftMulMatrix b (P.coeff
k)`. -/
@[expose] def polyLeftMulMatrix {F L : Type*} [CommRing F] [Ring L] [Algebra F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (P : L[X]) : Matrix (Fin n) (Fin n) F[X] :=
  Matrix.of fun i j ↦ ∑ k ∈ P.support, monomial k (Algebra.leftMulMatrix b (P.coeff k) i j)

/-- Definitional formula for `Algebra.polyLeftMulMatrix`. -/
theorem polyLeftMulMatrix_def {F L : Type*} [CommRing F] [Ring L] [Algebra F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (P : L[X]) : polyLeftMulMatrix b P = Matrix.of fun i j ↦ ∑ k ∈
    P.support, monomial k (Algebra.leftMulMatrix b (P.coeff k) i j) := rfl

/-- Entrywise formula for `Algebra.polyLeftMulMatrix b P`. -/
theorem polyLeftMulMatrix_apply {F L : Type*} [CommRing F] [Ring L] [Algebra F L]
    {n : ℕ} (b : Module.Basis (Fin n) F L) (P : L[X]) (i j : Fin n) : polyLeftMulMatrix b P i j = ∑
    k ∈ P.support, monomial k (Algebra.leftMulMatrix b (P.coeff k) i j) := rfl

/-- The degree-$k$ coefficient of entry `(i, j)` of `Algebra.polyLeftMulMatrix b P` is the `(i, j)`
entry of `Algebra.leftMulMatrix b (P.coeff k)`. -/
@[simp, grind =] theorem coeff_polyLeftMulMatrix {F L : Type*} [CommRing F] [Ring L] [Algebra F L]
    {n : ℕ} (b : Module.Basis (Fin n) F L) (P : L[X]) (i j : Fin n) (k : ℕ) :
    (polyLeftMulMatrix b P i j).coeff k = Algebra.leftMulMatrix b (P.coeff k) i j := by
  classical
  rw [polyLeftMulMatrix_apply, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ ite_eq_right_iff.mpr fun hkm ↦ absurd hkm hmk)
      (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)],
      Polynomial.notMem_support_iff.mp hk, map_zero, Matrix.zero_apply]

private lemma det_polyLeftMulMatrix_aux {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) {P : L[X]} (hP : P ≠ 0) : (polyLeftMulMatrix b P).det ≠ 0 ∧
    (polyLeftMulMatrix b P).det.natDegree = n * P.natDegree := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis b; let d := P.natDegree
  have hentry_gt : ∀ (i j : Fin n) (k : ℕ), d < k → (polyLeftMulMatrix b P i j).coeff k = 0 :=
    fun i j k hk ↦ by
      rw [coeff_polyLeftMulMatrix, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero,
        Matrix.zero_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∀ m : ℕ, n * d < m → (∏ i : Fin n, polyLeftMulMatrix b P (σ i) i).coeff m = 0) ∧
        (∏ i : Fin n, polyLeftMulMatrix b P (σ i) i).coeff (n * d) =
          ∏ i : Fin n, Algebra.leftMulMatrix b P.leadingCoeff (σ i) i := fun σ ↦ by
    have h := prod_coeff_eq_zero_and_lead (Finset.univ : Finset (Fin n))
      (fun i ↦ polyLeftMulMatrix b P (σ i) i) d fun i _ k hk ↦ hentry_gt (σ i) i k hk
    simp only [Finset.card_univ, Fintype.card_fin, coeff_polyLeftMulMatrix] at h
    exact ⟨h.1, h.2.trans (Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.coeff_natDegree])⟩
  have hdet_gt : ∀ m : ℕ, n * d < m → (polyLeftMulMatrix b P).det.coeff m = 0 := fun m hm ↦ by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, (hprod σ).1 m hm, smul_zero]
  have hdet_lead : (polyLeftMulMatrix b P).det.coeff (n * d) = Algebra.norm F P.leadingCoeff := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Algebra.norm_eq_matrix_det b,
      Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, (hprod σ).2]
  have hlead_ne : (polyLeftMulMatrix b P).det.coeff (n * d) ≠ 0 :=
    hdet_lead ▸ (Algebra.norm_ne_zero_iff (R := F)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  exact ⟨fun h0 ↦ hlead_ne (by rw [h0, Polynomial.coeff_zero]),
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdet_gt)
      (Polynomial.le_natDegree_of_ne_zero hlead_ne)⟩

/-- For a field extension $L / F$ with `F`-basis `b : Module.Basis (Fin n) F L` and any nonzero
polynomial $P \in L[X]$, `(Algebra.polyLeftMulMatrix b P).det ≠ 0`. -/
theorem det_polyLeftMulMatrix_ne_zero {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) {P : L[X]} (hP : P ≠ 0) : (polyLeftMulMatrix b P).det ≠ 0 :=
    (det_polyLeftMulMatrix_aux b hP).1

/-- For a field extension $L / F$ with `F`-basis `b : Module.Basis (Fin n) F L` and any nonzero
polynomial $P \in L[X]$, `(Algebra.polyLeftMulMatrix b P).det.natDegree = n * P.natDegree`. -/
theorem natDegree_det_polyLeftMulMatrix {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) {P : L[X]} (hP : P ≠ 0) : (polyLeftMulMatrix b P).det.natDegree =
    n * P.natDegree := (det_polyLeftMulMatrix_aux b hP).2
end Algebra
namespace RatFunc
private lemma num_pow_sub_eq_of_pow_sub_eq_algebraMap {F : Type*} [Field F] {p : ℕ} (hp : 1 ≤ p)
    {z : RatFunc F} {R : F[X]} (hz : z ^ p - z = algebraMap F[X] (RatFunc F) R) : z.num ^ p - z.num
    * z.denom ^ (p - 1) = R * z.denom ^ p := by
  have hden_ne : algebraMap F[X] (RatFunc F) z.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
  have hpow_split : z.denom ^ p = z.denom * z.denom ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
  apply RatFunc.algebraMap_injective F
  let ι := algebraMap F[X] (RatFunc F)
  calc
    ι (z.num ^ p - z.num * z.denom ^ (p - 1)) =
        (ι z.num / ι z.denom) ^ p * ι z.denom ^ p - (ι z.num / ι z.denom) * ι z.denom ^ p := by
      rw [map_sub, map_pow, map_mul, map_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero p hden_ne)]
      congr 1
      conv_rhs => rw [← map_pow, hpow_split, map_mul, ← mul_assoc, div_mul_cancel₀ _ hden_ne]
      rw [map_pow]
    _ = (z ^ p - z) * ι z.denom ^ p := by dsimp [ι]; rw [RatFunc.num_div_denom, sub_mul]
    _ = ι (R * z.denom ^ p) := by rw [hz, map_mul, map_pow]

/-- If $f_1 \in F_1[X]$ is monic and irreducible of natural degree $p$, and an element $w \in
\mathrm{AdjoinRoot}(f_1.\mathrm{map}(\mathrm{algebraMap}\,F_1\,F_1(X)))$ has norm equal to $X^m$ ($m
\in \mathbb{Z}$) over $F_1(X)$, then $(p : \mathbb{Z}) \mid m$. -/
theorem dvd_of_norm_eq_X_zpow {F₁ : Type*} [Field F₁] {p : ℕ} {f₁ : F₁[X]} (hf₁_monic : f₁.Monic)
    (hf₁_irr : Irreducible f₁) (hf₁_deg : f₁.natDegree = p) {m : ℤ}
    {w : AdjoinRoot (f₁.map (algebraMap F₁ (RatFunc F₁)))}
    (hw : Algebra.norm (RatFunc F₁) w = (RatFunc.X : RatFunc F₁) ^ m) : (p : ℤ) ∣ m := by
  classical
  let E := RatFunc F₁; let fE : E[X] := f₁.map (algebraMap F₁ E)
  have hp_pos : 0 < p := hf₁_deg ▸ hf₁_irr.natDegree_pos
  have hfE_monic : fE.Monic := hf₁_monic.map (algebraMap F₁ E)
  have hfE_deg : fE.natDegree = p := (hf₁_monic.natDegree_map (algebraMap F₁ E)).trans hf₁_deg
  have : Fact (Irreducible f₁) := ⟨hf₁_irr⟩; let L₀ := AdjoinRoot f₁; let AE := AdjoinRoot fE
  let pb₀ := AdjoinRoot.powerBasis hf₁_irr.ne_zero
  let pbE := AdjoinRoot.powerBasis hfE_monic.ne_zero
  let b₀ : Module.Basis (Fin p) F₁ L₀ :=
    pb₀.basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim hf₁_irr.ne_zero).trans hf₁_deg))
  let bE : Module.Basis (Fin p) E AE :=
    pbE.basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim hfE_monic.ne_zero).trans hfE_deg))
  let ι₀ : L₀ →+* AE := AdjoinRoot.lift ((algebraMap E AE).comp (algebraMap F₁ E))
    (AdjoinRoot.root fE) (by rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root fE)
  have hι₀_b : ∀ j : Fin p, ι₀ (b₀ j) = bE j := fun j ↦ by
    rw [show b₀ j = AdjoinRoot.root f₁ ^ (j : ℕ) by
        simp [b₀, pb₀, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow],
      show bE j = AdjoinRoot.root fE ^ (j : ℕ) by
        simp [bE, pbE, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow],
      map_pow, AdjoinRoot.lift_root]
  let Ψ := Polynomial.eval₂RingHom ι₀ (algebraMap E AE (RatFunc.X : E)); have hΨ_map : ∀ Q : F₁[X],
      Ψ (Q.map (algebraMap F₁ L₀)) = algebraMap E AE (algebraMap F₁[X] E Q) := fun Q ↦ by
    refine Polynomial.induction_on' Q
      (fun p₁ p₂ h₁ h₂ ↦ by rw [Polynomial.map_add, map_add, h₁, h₂, map_add, map_add]) fun k c ↦ ?_
    have hι₀_alg : ι₀ (algebraMap F₁ L₀ c) = algebraMap E AE (algebraMap F₁ E c) :=
      AdjoinRoot.lift_of _
    rw [Polynomial.map_monomial]
    change eval₂ ι₀ (algebraMap E AE (RatFunc.X : E)) (monomial k (algebraMap F₁ L₀ c)) =
      algebraMap E AE (algebraMap F₁[X] E (monomial k c))
    rw [Polynomial.eval₂_monomial, hι₀_alg, ← map_pow, ← map_mul,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1; dsimp [E]; rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let r : Fin p → E := fun j ↦ bE.repr w j; let D : F₁[X] := ∏ j : Fin p, (r j).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (r j)
  let Q : Fin p → F₁[X] := fun j ↦ (r j).num * ∏ k ∈ Finset.univ.erase j, (r k).denom
  have hQ_eq : ∀ j : Fin p, algebraMap F₁[X] E (Q j) = algebraMap F₁[X] E D * r j := fun j ↦ by
    have hD_split : D = (r j).denom * ∏ k ∈ Finset.univ.erase j, (r k).denom :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ (r k).denom) (Finset.mem_univ j)).symm
    have hden_ne : algebraMap F₁[X] E (r j).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (r j))
    calc algebraMap F₁[X] E (Q j) = (algebraMap F₁[X] E (r j).num / algebraMap F₁[X] E (r j).denom)
          * (algebraMap F₁[X] E (r j).denom *
              algebraMap F₁[X] E (∏ k ∈ Finset.univ.erase j, (r k).denom)) := by
            rw [map_mul, ← mul_assoc, div_mul_cancel₀ _ hden_ne]
      _ = algebraMap F₁[X] E D * r j := by
            rw [RatFunc.num_div_denom, ← map_mul, ← hD_split, mul_comm]
  let P : L₀[X] := ∑ j : Fin p, (Q j).map (algebraMap F₁ L₀) * Polynomial.C (b₀ j)
  have hΨP : Ψ P = algebraMap E AE (algebraMap F₁[X] E D) * w := by
    have hw_sum : algebraMap E AE (algebraMap F₁[X] E D) * w =
        ∑ j : Fin p, algebraMap E AE (algebraMap F₁[X] E D) * (algebraMap E AE (r j) * bE j) := by
      conv_lhs => rw [← bE.sum_repr w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]
    rw [show P = ∑ j : Fin p, (Q j).map (algebraMap F₁ L₀) * Polynomial.C (b₀ j) from rfl,
      map_sum, hw_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hΨ_map, hQ_eq, map_mul, mul_assoc]; congr 1; simp [Ψ, hι₀_b j]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
    have h0norm : Algebra.norm E (0 : AE) = 0 := by
      rw [Algebra.norm_eq_matrix_det bE, map_zero, Matrix.det_zero]
    exact zpow_ne_zero m RatFunc.X_ne_zero (h0norm.symm.trans (hw0 ▸ hw)).symm
  have hDE_ne : algebraMap F₁[X] E D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
  have hP_ne : P ≠ 0 := fun hP0 ↦ hw_ne <| by
    have h0 : algebraMap E AE (algebraMap F₁[X] E D) * w = 0 := by rw [← hΨP, hP0, map_zero]
    calc w = algebraMap E AE (algebraMap F₁[X] E D)⁻¹ *
          (algebraMap E AE (algebraMap F₁[X] E D) * w) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDE_ne, map_one, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hmat_eq : Algebra.leftMulMatrix bE (Ψ P) =
      (algebraMap F₁[X] E).mapMatrix (Algebra.polyLeftMulMatrix b₀ P) := by
    ext i j; have hmul_eq : P * Polynomial.C (b₀ j) = ∑ x : Fin p,
        (Algebra.polyLeftMulMatrix b₀ P x j).map (algebraMap F₁ L₀) * Polynomial.C (b₀ x) := by
      ext k; simp only [Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff, Polynomial.coeff_map,
        Algebra.coeff_polyLeftMulMatrix, Algebra.leftMulMatrix_eq_repr_mul]
      conv_lhs => rw [← b₀.sum_repr (P.coeff k * b₀ j)]
      simp [Algebra.smul_def]
    have happly := congr_arg Ψ hmul_eq
    have hlhs : Ψ (P * Polynomial.C (b₀ j)) = Ψ P * bE j := by
      rw [map_mul]; congr 1; simp [Ψ, hι₀_b j]
    have hrhs : Ψ (∑ x : Fin p,
          (Algebra.polyLeftMulMatrix b₀ P x j).map (algebraMap F₁ L₀) * Polynomial.C (b₀ x)) =
        ∑ x : Fin p, algebraMap F₁[X] E (Algebra.polyLeftMulMatrix b₀ P x j) • bE x := by
      rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hΨ_map, show Ψ (Polynomial.C (b₀ x)) = bE x by simp [Ψ, hι₀_b x],
        Algebra.smul_def]
    rw [hlhs, hrhs] at happly; rw [Algebra.leftMulMatrix_eq_repr_mul, happly, bE.repr_sum_self]; rfl
  have hnorm_ΨP : algebraMap F₁[X] E (Algebra.polyLeftMulMatrix b₀ P).det =
      algebraMap F₁[X] E D ^ p * (RatFunc.X : E) ^ m := by
    rw [RingHom.map_det, ← hmat_eq, ← Algebra.norm_eq_matrix_det bE, hΨP, map_mul,
      Algebra.norm_algebraMap, Module.finrank_eq_card_basis bE, Fintype.card_fin, hw]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have hpoly_eq : (Algebra.polyLeftMulMatrix b₀ P).det = D ^ p * Polynomial.X ^ k :=
      RatFunc.algebraMap_injective F₁ (by
        rw [hnorm_ΨP, zpow_natCast, map_mul, map_pow, map_pow, RatFunc.algebraMap_X])
    have hdeg_eq := congr_arg Polynomial.natDegree hpoly_eq
    rw [Algebra.natDegree_det_polyLeftMulMatrix b₀ hP_ne,
      Polynomial.natDegree_mul (pow_ne_zero p hD_ne) (pow_ne_zero k Polynomial.X_ne_zero),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
      at hdeg_eq
    exact Int.natCast_dvd_natCast.mpr
      ((Nat.dvd_add_right (dvd_mul_right p D.natDegree)).mp ⟨P.natDegree, hdeg_eq.symm⟩)
  · have hpoly_eq : (Algebra.polyLeftMulMatrix b₀ P).det * Polynomial.X ^ k = D ^ p :=
      RatFunc.algebraMap_injective F₁ (by
        rw [map_mul, map_pow, RatFunc.algebraMap_X, hnorm_ΨP, zpow_neg, zpow_natCast,
          inv_mul_cancel_right₀ (pow_ne_zero k RatFunc.X_ne_zero), map_pow])
    have hdeg_eq := congr_arg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_mul (Algebra.det_polyLeftMulMatrix_ne_zero b₀ hP_ne)
        (pow_ne_zero k Polynomial.X_ne_zero),
      Algebra.natDegree_det_polyLeftMulMatrix b₀ hP_ne, Polynomial.natDegree_pow,
      Polynomial.natDegree_X, mul_one, Polynomial.natDegree_pow] at hdeg_eq
    exact Int.dvd_neg.mpr <| Int.natCast_dvd_natCast.mpr <|
      (Nat.dvd_add_right (dvd_mul_right p P.natDegree)).mp ⟨D.natDegree, hdeg_eq⟩

/-- If $f_1 \in F_1[X]$ is monic and irreducible of natural degree $p$, and an element $w \in
\mathrm{AdjoinRoot}(f_1.\mathrm{map}(\mathrm{algebraMap}\,F_1\,F_1(X)))$ has norm equal to $X^m$ ($m
\in \mathbb{N}$) over $F_1(X)$, then $p \mid m$. -/
theorem dvd_of_norm_eq_X_pow {F₁ : Type*} [Field F₁] {p : ℕ} {f₁ : F₁[X]} (hf₁_monic : f₁.Monic)
    (hf₁_irr : Irreducible f₁) (hf₁_deg : f₁.natDegree = p) {m : ℕ}
    {w : AdjoinRoot (f₁.map (algebraMap F₁ (RatFunc F₁)))}
    (hw : Algebra.norm (RatFunc F₁) w = (RatFunc.X : RatFunc F₁) ^ m) : p ∣ m :=
  Int.natCast_dvd_natCast.mp
    (dvd_of_norm_eq_X_zpow hf₁_monic hf₁_irr hf₁_deg (m := m) (by simpa using hw))

/-- Over any field $F$ and for every nonzero exponent $p \ne 0$, `RatFunc.X : RatFunc F` is never of
the form $w^p - w$; in particular, in prime characteristic $p$ it has no Artin--Schreier root in
$F(X)$. -/
theorem pow_sub_ne_X {F : Type*} [Field F] {p : ℕ} (hp : p ≠ 0) (w : RatFunc F) : w ^ p - w ≠
    RatFunc.X := fun hw ↦ by
  rcases eq_or_ne p 1 with rfl | hp1
  · rw [pow_one, sub_self] at hw; exact RatFunc.X_ne_zero hw.symm
  · have hpoly := num_pow_sub_eq_of_pow_sub_eq_algebraMap (by omega : 1 ≤ p)
      (R := (Polynomial.X : F[X])) (by rwa [RatFunc.algebraMap_X])
    have hrhs_ne : Polynomial.X * w.denom ^ p ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero p (RatFunc.denom_ne_zero w))
    have hwnum_ne : w.num ≠ 0 := fun h0 ↦ hrhs_ne (by simpa [h0, zero_pow hp] using hpoly.symm)
    have hrhs_deg : (Polynomial.X * w.denom ^ p).natDegree = 1 + p * w.denom.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero p (RatFunc.denom_ne_zero w)),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]
    have hp_eq : 1 + (p - 1) = p := by omega
    by_cases hle : w.num.natDegree ≤ w.denom.natDegree
    · have hlhs_le : (w.num ^ p - w.num * w.denom ^ (p - 1)).natDegree ≤ p * w.denom.natDegree := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_pow]; exact Nat.mul_le_mul_left p hle
        · rw [Polynomial.natDegree_mul hwnum_ne (pow_ne_zero _ (RatFunc.denom_ne_zero w)),
            Polynomial.natDegree_pow]
          calc w.num.natDegree + (p - 1) * w.denom.natDegree ≤
              1 * w.denom.natDegree + (p - 1) * w.denom.natDegree := by linarith
            _ = p * w.denom.natDegree := by rw [← add_mul, hp_eq]
      have heq_deg := congr_arg Polynomial.natDegree hpoly; omega
    · push Not at hle
      have hlt_deg : (w.num * w.denom ^ (p - 1)).natDegree < (w.num ^ p).natDegree := by
        rw [Polynomial.natDegree_mul hwnum_ne (pow_ne_zero _ (RatFunc.denom_ne_zero w)),
          Polynomial.natDegree_pow, Polynomial.natDegree_pow]
        have := Nat.mul_lt_mul_of_pos_left hle (by omega : 0 < p - 1)
        calc w.num.natDegree + (p - 1) * w.denom.natDegree <
            (1 + (p - 1)) * w.num.natDegree := by rw [add_mul, one_mul]; omega
          _ = p * w.num.natDegree := by rw [hp_eq]
      have heq_deg := congr_arg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, Polynomial.natDegree_pow,
        hrhs_deg] at heq_deg
      have hdvd1 : p ∣ 1 := ⟨w.num.natDegree - w.denom.natDegree, by
        rw [Nat.mul_sub_left_distrib]; have := Nat.mul_le_mul_left p hle.le; omega⟩
      have := Nat.le_of_dvd (by decide) hdvd1; omega
end RatFunc
end PolynomialMatrixDeterminantDegree

section BivarArtinSchreierObstruction
namespace Field
private lemma monic_X_pow_sub_X_sub_C {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (u : K) :
    (X ^ p - X - C u : K[X]).Monic := by
  have h : (X + C u : K[X]).degree < p := by
    rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
  convert monic_X_pow_sub h using 1; ring

private lemma natDegree_X_pow_sub_X_sub_C {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (u : K) :
    (X ^ p - X - C u : K[X]).natDegree = p := by
  rw [natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]

private lemma isIntegral_of_pow_sub_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ}
    [Fact p.Prime] {a : K} {θ : Ω} (hθ : θ ^ p - θ = algebraMap K Ω a) : IsIntegral K θ :=
  ⟨X ^ p - X - C a, monic_X_pow_sub_X_sub_C a, by simp [hθ]⟩

private lemma minpoly_eq_X_pow_sub_X_sub_C {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ}
    [Fact p.Prime] [CharP K p] {a : K} {θ : Ω} (ha : ∀ w : K, w ^ p - w ≠ a)
    (hθ : θ ^ p - θ = algebraMap K Ω a) : minpoly K θ = X ^ p - X - C a :=
  (minpoly.eq_of_irreducible_of_monic (TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p ha)
    (by simp [hθ]) (monic_X_pow_sub_X_sub_C a)).symm

private lemma forall_pow_sub_ne_C_ratFunc {F₁ : Type u} [Field F₁] [Infinite F₁] {p : ℕ}
    (hp1 : 1 ≤ p) (c : F₁) (hc : ∀ x : F₁, x ^ p - x ≠ c) (z : RatFunc F₁) : z ^ p - z ≠ algebraMap
    F₁ (RatFunc F₁) c := fun hz ↦ by
  classical
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset z.denom.roots.toFinset
  have hq0 : z.denom.eval t₀ ≠ 0 := fun hev0 ↦
    ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero z)).mpr hev0))
  have hpoly := RatFunc.num_pow_sub_eq_of_pow_sub_eq_algebraMap hp1 (R := C c)
    (by rwa [RatFunc.algebraMap_C])
  have heval := congr_arg (Polynomial.eval t₀) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C]
    at heval
  have hqp : z.denom.eval t₀ ^ p = z.denom.eval t₀ * z.denom.eval t₀ ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
  refine hc (z.num.eval t₀ / z.denom.eval t₀) (mul_right_cancel₀ (pow_ne_zero p hq0) ?_)
  rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero p hq0)]
  have hmid : z.num.eval t₀ / z.denom.eval t₀ * z.denom.eval t₀ ^ p =
      z.num.eval t₀ * z.denom.eval t₀ ^ (p - 1) := by rw [hqp]; field_simp [hq0]
  rw [hmid, heval]

private lemma aeval_mem_adjoin_simple {M Ω : Type u} [Field M] [Field Ω] [Algebra M Ω] {θ : Ω}
    (hint : IsIntegral M θ) (P : M[X]) : aeval θ P ∈ M⟮θ⟯ := by
  change aeval θ P ∈ (M⟮θ⟯).toSubalgebra
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨P, rfl⟩

private lemma pow_sub_ne_pClosure {E : Type u} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] {xE : E}
    (hxE : ∀ z : E, z ^ p - z ≠ xE) (w : pClosure p E) : w ^ p - w ≠ algebraMap E (pClosure p E) xE
    := fun hw ↦ by
  have hintw : IsIntegral E w := isIntegral_of_pow_sub_eq hw
  have : FiniteDimensional E E⟮w⟯ := IntermediateField.adjoin.finiteDimensional hintw
  have hdegM : Module.finrank E E⟮w⟯ = p := by
    rw [IntermediateField.adjoin.finrank hintw, minpoly_eq_X_pow_sub_X_sub_C hxE hw,
      natDegree_X_pow_sub_X_sub_C]
  exact not_dvd_finrank_of_le_pClosure p E⟮w⟯ ⟨1, by rw [hdegM, mul_one]⟩

private lemma norm_adjoin_artinSchreier_eq {p : ℕ} [Fact p.Prime] {M K Ω : Type u} [Field M]
    [Field K] [Field Ω] [CharP M p] [Algebra M K] [Algebra M Ω] [Algebra K Ω] [IsScalarTower M K Ω]
    {a : M} {θ : Ω} (hθM : θ ^ p - θ = algebraMap M Ω a)
    (huK : ∀ w : K, w ^ p - w ≠ algebraMap M K a) (zM : M⟮θ⟯) (zK : K⟮θ⟯) (hz : zM.1 = zK.1) :
    algebraMap M K (Algebra.norm M zM) = Algebra.norm K zK := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap M K).injective p
  have huM : ∀ w : M, w ^ p - w ≠ a :=
    fun w hw ↦ huK (algebraMap M K w) (by rw [← map_pow, ← map_sub, hw])
  have hθK : θ ^ p - θ = algebraMap K Ω (algebraMap M K a) := by
    rwa [← IsScalarTower.algebraMap_apply]
  have hintM : IsIntegral M θ := isIntegral_of_pow_sub_eq hθM
  have hintK : IsIntegral K θ := isIntegral_of_pow_sub_eq hθK
  let pbM := adjoin.powerBasis hintM; let pbK := adjoin.powerBasis hintK
  have hdimM : pbM.dim = p := by
    rw [adjoin.powerBasis_dim, minpoly_eq_X_pow_sub_X_sub_C huM hθM, natDegree_X_pow_sub_X_sub_C]
  have hdimK : pbK.dim = p := by
    rw [adjoin.powerBasis_dim, minpoly_eq_X_pow_sub_X_sub_C huK hθK, natDegree_X_pow_sub_X_sub_C]
  let bM := pbM.basis.reindex (finCongr hdimM); let bK := pbK.basis.reindex (finCongr hdimK)
  let ιMK : M⟮θ⟯ →+* K⟮θ⟯ :=
    { toFun u := ⟨u.1, by
        have hu : u.1 ∈ (M⟮θ⟯).toSubalgebra := u.2
        rw [adjoin_simple_toSubalgebra_of_isAlgebraic hintM.isAlgebraic,
          Algebra.adjoin_singleton_eq_range_aeval] at hu; rcases hu with ⟨Q, hQ⟩
        exact (by rw [aeval_map_algebraMap]; exact hQ : aeval θ (Q.map (algebraMap M K)) = u.1) ▸
          aeval_mem_adjoin_simple hintK (Q.map (algebraMap M K))⟩
      map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  have hι_alg : ∀ m : M, ιMK (algebraMap M M⟮θ⟯ m) = algebraMap K K⟮θ⟯ (algebraMap M K m) :=
    fun m ↦ Subtype.ext (IsScalarTower.algebraMap_apply M K Ω m)
  have hι_b : ∀ j : Fin p, ιMK (bM j) = bK j := fun j ↦ Subtype.ext <| by
    change (bM j : Ω) = (bK j : Ω)
    simp [bM, bK, pbM, pbK, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rw [← (Subtype.ext hz : ιMK zM = zK), Algebra.norm_eq_matrix_det bM,
    Algebra.norm_eq_matrix_det bK, RingHom.map_det]; congr 1; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  have hmul : ιMK (zM * bM j) =
      ∑ r_idx : Fin p, algebraMap M K (bM.repr (zM * bM j) r_idx) • bK r_idx := by
    conv_lhs => rw [← bM.sum_repr (zM * bM j), map_sum]
    refine Finset.sum_congr rfl fun r_idx _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hι_alg, hι_b, ← Algebra.smul_def]
  rw [show ιMK zM * bK j = ιMK (zM * bM j) by rw [map_mul, hι_b], hmul, bK.repr_sum_self]
namespace BivarPClosure
/-- Over any field $F$ of prime characteristic $p$, there exists a cyclic Galois field extension $L$
of degree $p$ over `Field.BivarPClosure F p` (with Galois group `Multiplicative (ZMod p)` commuting
with the $F$-algebra structure) and a unit $u \in (\mathrm{BivarPClosure}\,F\,p)^\times$ not lying
in the image of `TauCeti.Algebra.normUnits`. -/
theorem exists_cyclic_galois_notMem_range_normUnits (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] : ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Algebra (BivarPClosure F p) L)
    (_ : IsScalarTower F (BivarPClosure F p) L) (_ : MulSemiringAction (Multiplicative (ZMod p)) L)
    (_ : SMulCommClass (Multiplicative (ZMod p)) F L)
    (_ : IsGaloisGroup (Multiplicative (ZMod p)) (BivarPClosure F p) L) (u : (BivarPClosure F p)ˣ),
    u ∉ (TauCeti.Algebra.normUnits (BivarPClosure F p) : Lˣ →* (BivarPClosure F p)ˣ).range := by
  let F₁ := RatFunc F; let x₁ : F₁ := RatFunc.X
  have : CharP F₁ p := charP_of_injective_algebraMap (algebraMap F F₁).injective p
  have : Infinite F₁ := Infinite.of_injective (fun n : ℕ ↦ (RatFunc.X : F₁) ^ n) fun m n h ↦ by
    have hpoly : (Polynomial.X : F[X]) ^ m = (Polynomial.X : F[X]) ^ n :=
      RatFunc.algebraMap_injective F (by simpa [map_pow, RatFunc.algebraMap_X] using h)
    simpa using congr_arg Polynomial.natDegree hpoly
  have hx₁ : ∀ w : F₁, w ^ p - w ≠ x₁ := RatFunc.pow_sub_ne_X (Fact.out : p.Prime).ne_zero
  let E := RatFunc F₁; let aE : E := algebraMap F₁ E x₁; let K_if := pClosure p E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F₁ E).injective p
  have hxE : ∀ z : E, z ^ p - z ≠ aE :=
    forall_pow_sub_ne_C_ratFunc (Fact.out : p.Prime).one_lt.le x₁ hx₁
  have : CharP (BivarPClosure F p) p :=
    charP_of_injective_algebraMap (algebraMap F (BivarPClosure F p)).injective p
  have : CharP K_if p := charP_of_injective_algebraMap (algebraMap E K_if).injective p
  let uK_if : K_if := algebraMap E K_if aE
  have huK_if : ∀ w : K_if, w ^ p - w ≠ uK_if := pow_sub_ne_pClosure hxE
  let uK : BivarPClosure F p := (ringEquivPClosure F p).symm uK_if
  have huK : ∀ w : BivarPClosure F p, w ^ p - w ≠ uK := huK_if
  let g : (BivarPClosure F p)[X] := X ^ p - X - C uK
  have : Fact (Irreducible g) := ⟨TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p huK⟩
  let L : Type u := AdjoinRoot g
  have hyL : AdjoinRoot.root g ^ p - AdjoinRoot.root g = algebraMap (BivarPClosure F p) L uK :=
    TauCeti.ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgenL : (BivarPClosure F p)⟮AdjoinRoot.root g⟯ = ⊤ := IntermediateField.adjoin_root_eq_top g
  have : IsGalois (BivarPClosure F p) L := TauCeti.ArtinSchreier.isGalois hyL hgenL
  let eAut := TauCeti.ArtinSchreier.autEquivZmod hyL hgenL huK
  let act := MulSemiringAction.compHom L eAut.symm.toMonoidHom
  have hGal : IsGaloisGroup (Multiplicative (ZMod p)) (BivarPClosure F p) L :=
    IsGaloisGroup.of_mulEquiv (G := Gal(L / BivarPClosure F p)) eAut.symm fun _ _ ↦ rfl
  have : SMulCommClass (Multiplicative (ZMod p)) (BivarPClosure F p) L := hGal.commutes
  have hCommF : SMulCommClass (Multiplicative (ZMod p)) F L := ⟨fun m c x ↦ by
    rw [← IsScalarTower.algebraMap_smul (BivarPClosure F p) c x,
      smul_comm m (algebraMap F (BivarPClosure F p) c) x, IsScalarTower.algebraMap_smul]⟩
  let u := Units.map (ringEquivPClosure F p).symm.toMonoidHom
    (Units.map (algebraMap E K_if).toMonoidHom (Units.mk0 (RatFunc.X : E) RatFunc.X_ne_zero))
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, act, hCommF, hGal, u, ?_⟩
  rintro ⟨w, hw⟩
  let w_if : AdjoinRoot (X ^ p - X - C uK_if) := (w : L)
  let pbK := AdjoinRoot.powerBasis (monic_X_pow_sub_X_sub_C (p := p) uK).ne_zero
  let pb_if := AdjoinRoot.powerBasis (monic_X_pow_sub_X_sub_C (p := p) uK_if).ne_zero
  have hnorm_eq_if : ringEquivPClosure F p (Algebra.norm (BivarPClosure F p) (w : L)) =
      Algebra.norm K_if w_if := by
    rw [Algebra.norm_eq_matrix_det pbK.basis, Algebra.norm_eq_matrix_det pb_if.basis]
    change (ringEquivPClosure F p).toRingHom _ = _; rw [RingHom.map_det]; congr 1
  have hval : Algebra.norm (BivarPClosure F p) (w : L) = (u : BivarPClosure F p) := by
    simpa [TauCeti.Algebra.coe_normUnits] using congr_arg Units.val hw
  have hval_if : Algebra.norm K_if w_if = algebraMap E K_if RatFunc.X := by
    rw [← hnorm_eq_if, hval]; rfl
  classical
  have hpoly_deg : (X ^ p - X - C aE : E[X]).degree ≠ 0 := by
    rw [degree_eq_natDegree (monic_X_pow_sub_X_sub_C aE).ne_zero, natDegree_X_pow_sub_X_sub_C]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨θ, hθ_aeval⟩ :=
    IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure E) (X ^ p - X - C aE) hpoly_deg
  have hθE : θ ^ p - θ = algebraMap E (AlgebraicClosure E) aE := by
    simpa [sub_eq_zero] using hθ_aeval
  have hintK : IsIntegral K_if θ := isIntegral_of_pow_sub_eq (a := uK_if) hθE
  have hminK : minpoly K_if θ = X ^ p - X - C uK_if := minpoly_eq_X_pow_sub_X_sub_C huK_if hθE
  let eL := (AdjoinRoot.algEquivOfEq K_if _ _ hminK.symm).trans
      (IntermediateField.adjoinRootEquivAdjoin K_if hintK)
  let wL : K_if⟮θ⟯ := eL w_if; have hnormK : Algebra.norm K_if wL = algebraMap E K_if RatFunc.X :=
    (Algebra.norm_eq_of_algEquiv eL w_if).trans hval_if
  have hw_mem : wL.1 ∈ (K_if⟮θ⟯).toSubalgebra := wL.2
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hintK.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hw_mem; rcases hw_mem with ⟨PK, hPK⟩
  let M : IntermediateField E K_if := adjoin E ((PK.support.image PK.coeff : Finset K_if) : Set _)
  have : FiniteDimensional E M :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  obtain ⟨P₀, hP₀⟩ := lift_poly_of_coeff_mem (algebraMap M K_if) PK fun n hn ↦
    ⟨⟨PK.coeff n, subset_adjoin E _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, hn, rfl⟩))⟩, rfl⟩
  let M' := IntermediateField.lift M; have hM'_le : M' ≤ K_if := IntermediateField.lift_le M
  let eMM' := IntermediateField.liftAlgEquiv M
  have : FiniteDimensional E M' := Module.Finite.equiv eMM'.toLinearEquiv
  have : CharP M' p := charP_of_injective_algebraMap (algebraMap E M').injective p
  let P₀' := P₀.map eMM'.toRingHom
  have hmapK : P₀'.map (IntermediateField.inclusion hM'_le).toRingHom = PK := by
    rw [← hP₀, Polynomial.map_map]; rfl
  have haev_eq : aeval θ P₀' = wL.1 := (by
    rw [← hmapK, aeval_def, aeval_def, Polynomial.eval₂_map]; rfl : aeval θ PK = _).symm.trans hPK
  have hintM' : IsIntegral M' θ := isIntegral_of_pow_sub_eq (a := algebraMap E M' aE) hθE
  let _ : Algebra M' K_if := (IntermediateField.inclusion hM'_le).toRingHom.toAlgebra
  have : IsScalarTower M' K_if (AlgebraicClosure E) := IsScalarTower.of_algebraMap_eq' rfl
  let zM' : M'⟮θ⟯ := ⟨aeval θ P₀', aeval_mem_adjoin_simple hintM' P₀'⟩
  have hnorm_desc : algebraMap M' K_if (Algebra.norm M' zM') = Algebra.norm K_if wL :=
    norm_adjoin_artinSchreier_eq (M := M') (K := K_if) (a := algebraMap E M' aE) hθE huK_if zM' wL
      haev_eq
  rw [hnormK] at hnorm_desc; have hnormM' : Algebra.norm M' zM' = algebraMap E M' (RatFunc.X : E) :=
    (IntermediateField.inclusion hM'_le).injective hnorm_desc
  have : FiniteDimensional M' M'⟮θ⟯ := IntermediateField.adjoin.finiteDimensional hintM'
  let LM' := (M'⟮θ⟯).restrictScalars E
  have : FiniteDimensional E LM' := FiniteDimensional.trans E M' M'⟮θ⟯
  let eM'E : M'⟮θ⟯ ≃ₐ[E] LM' := AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) fun _ ↦ rfl
  have hnorm_tower1 : Algebra.norm E (eM'E zM') = (RatFunc.X : E) ^ Module.finrank E M := by
    rw [Algebra.norm_eq_of_algEquiv eM'E, ← Algebra.norm_norm (R := E) (S := M') (a := zM'),
      hnormM', Algebra.norm_algebraMap, eMM'.toLinearEquiv.finrank_eq]
  have hEθ_le : E⟮θ⟯ ≤ LM' :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self M' θ))
  let _ : Algebra E⟮θ⟯ LM' := (IntermediateField.inclusion hEθ_le).toRingHom.toAlgebra
  have : IsScalarTower E E⟮θ⟯ LM' := IsScalarTower.of_algebraMap_eq' rfl
  let wEθ : E⟮θ⟯ := Algebra.norm E⟮θ⟯ (eM'E zM')
  have hwEθ_norm : Algebra.norm E wEθ = (RatFunc.X : E) ^ Module.finrank E M :=
    (Algebra.norm_norm (R := E) (S := E⟮θ⟯) (a := eM'E zM')).trans hnorm_tower1
  have hminE : minpoly E θ = (X ^ p - X - C x₁).map (algebraMap F₁ E) := by
    rw [minpoly_eq_X_pow_sub_X_sub_C hxE hθE]; simp [aE]
  let eTot := (AdjoinRoot.algEquivOfEq E _ _ hminE.symm).trans
      (IntermediateField.adjoinRootEquivAdjoin E (isIntegral_of_pow_sub_eq hθE))
  exact not_dvd_finrank_of_le_pClosure p M
    (RatFunc.dvd_of_norm_eq_X_pow (monic_X_pow_sub_X_sub_C x₁)
      (TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx₁) (natDegree_X_pow_sub_X_sub_C x₁)
      (w := eTot.symm wEθ) (by rw [Algebra.norm_eq_of_algEquiv eTot.symm, hwEθ_norm]))

end BivarPClosure
end Field
end BivarArtinSchreierObstruction
end
