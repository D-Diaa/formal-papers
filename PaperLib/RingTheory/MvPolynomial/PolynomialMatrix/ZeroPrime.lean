module

public import PaperLib.RingTheory.MvPolynomial.PolynomialMatrix.ReducedMinor

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenSuslin.Theorem
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.LocalProperties.Projective

/-!
# Zero-Prime Polynomial Matrix Factorizations and Left Annihilators

This module develops the zero-prime factorization theory for multivariate polynomial matrices over
`MvPolynomial σ K` (with `K` a field and `σ` finite) whose top non-vanishing reduced minor ideal is
the unit ideal:

1. **Wang–Feng (2004) decomposition** (`PaperLib.Matrix.exists_zeroLeftPrime_right_factor`,
   `PaperLib.Matrix.exists_zeroRightPrime_left_factor`,
   `PaperLib.Matrix.exists_gl_mul_eq_rectDiagonal_mul`):
   every `l × m` polynomial matrix `F` of normal rank `r` with `reducedMinorIdeal F r = ⊤` factors
   as `F = G * F₁` with `F₁ : Matrix (Fin r) (Fin m) (MvPolynomial σ K)` zero-left-prime,
   `reducedMinorIdeal G r = ⊤`, and identical `r × r` minor GCDs, proved directly via local
   splitting of the saturated row submodule at maximal ideals, local-to-global projectivity, and
   the Quillen–Suslin theorem; dually `F = G' * F₁'` with `G'ᵀ` zero-left-prime (and unimodular
   row reduction `U * F = rectDiagonal l r 1 * F₁'`).
2. **Liu–Li–Zheng (2014) zero-prime factorization**
   (`PaperLib.Matrix.exists_zeroPrime_factorization`,
   `PaperLib.Matrix.exists_zeroPrime_factorization_of_isMinorGCD`,
   `PaperLib.Matrix.exists_zeroPrime_factorization_iff`,
   `PaperLib.Matrix.isMinorGCD_det_of_mul_zeroLeftPrime`):
   a full-row-rank `l × m` (`l ≤ m`) polynomial matrix `F` factors as `F = G * F₁` with square
   `G` and zero-left-prime `F₁` if and only if `reducedMinorIdeal F l = ⊤`, with `G.det`
   necessarily an `l × l` minor GCD of `F`, and for `0 < l` any prescribed minor GCD `d` is
   realized as `G.det = d` on the nose.
3. **Zero-left-prime left-kernel extraction** (`PaperLib.Matrix.exists_zlp_left_annihilator_eq_ker`,
   `PaperLib.Matrix.exists_zlp_left_annihilator`): every `l × m` polynomial matrix `F` of normal
   rank `r` with `reducedMinorIdeal F r = ⊤` admits a zero-left-prime `(l - r) × l` polynomial
   matrix `H` satisfying `H * F = 0` whose rows form a free basis of the left kernel of `F`.
4. **Concrete witnesses**: rank-`1` `2 × 2` Wang–Feng and ZLP left-annihilator witness with
   nontrivial minor GCD `X 0 + X 1`, full-row-rank `2 × 3` Liu–Li–Zheng ZPF witness, and a
   rank-`1` `2 × 2` separation witness failing `reducedMinorIdeal 1 = ⊤` that admits neither a
   ZLP/ZRP factorization nor a ZLP left annihilator.

## Main declarations

* `PaperLib.Matrix.normalRank_eq_cols_of_reducedMinorIdeal_eq_top`,
  `PaperLib.Matrix.normalRank_eq_rows_of_reducedMinorIdeal_eq_top`,
  `PaperLib.Matrix.exists_zeroLeftPrime_right_factor`,
  `PaperLib.Matrix.exists_zeroRightPrime_left_factor`,
  `PaperLib.Matrix.exists_gl_mul_eq_rectDiagonal_mul`.
* `PaperLib.Matrix.isMinorGCD_det_self`,
  `PaperLib.Matrix.isMinorGCD_det_of_mul_zeroLeftPrime`,
  `PaperLib.Matrix.exists_zeroPrime_factorization_iff`,
  `PaperLib.Matrix.exists_zeroPrime_factorization`,
  `PaperLib.Matrix.exists_zeroPrime_factorization_of_isMinorGCD`.
* `PaperLib.Matrix.exists_zlp_left_annihilator_eq_ker`,
  `PaperLib.Matrix.exists_zlp_left_annihilator`.

## References

* Wang–Feng (2004), zero-left-prime decomposition for multivariate polynomial matrices.
* Liu–Li–Zheng (2014), zero-prime factorization for full-row-rank multivariate polynomial matrices.
* N. K. Bose, *Applied Multidimensional Systems Theory*, Springer, 2016,
  `doi:10.1007/978-3-319-46825-9`.
* D. C. Youla and G. Gnavi, *Notes on n-Dimensional System Theory*, IEEE Transactions on
  Circuits and Systems (1979), `doi:10.1109/tcs.1979.1084614`.
* T. Y. Lam, *Serre's Problem on Projective Modules*, Springer, 2006,
  `doi:10.1007/978-3-540-34575-6`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Normal rank recovery and Wang–Feng (2004) decomposition -/

section WangFeng

/-- Over an integral domain `R`, if an `l × r` matrix `G` satisfies `reducedMinorIdeal G r = ⊤`,
then its normal rank equals `r`. -/
theorem normalRank_eq_cols_of_reducedMinorIdeal_eq_top {R : Type*} [CommRing R] [IsDomain R]
    {l r : ℕ} {G : Matrix (Fin l) (Fin r) R} (hred : reducedMinorIdeal G r = ⊤) :
    normalRank G = r := by
  refine le_antisymm (by simpa using normalRank_le_card_cols G) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hbot : reducedMinorIdeal G r = ⊥ := reducedMinorIdeal_eq_bot_of_normalRank_lt hlt
  exact bot_ne_top (hbot.symm.trans hred)

/-- Over an integral domain `R`, if an `r × m` matrix `F₁` satisfies `reducedMinorIdeal F₁ r = ⊤`,
then its normal rank equals `r`. -/
theorem normalRank_eq_rows_of_reducedMinorIdeal_eq_top {R : Type*} [CommRing R] [IsDomain R]
    {r m : ℕ} {F₁ : Matrix (Fin r) (Fin m) R} (hred : reducedMinorIdeal F₁ r = ⊤) :
    normalRank F₁ = r := by
  rw [← normalRank_transpose]
  exact normalRank_eq_cols_of_reducedMinorIdeal_eq_top
    (by simpa [reducedMinorIdeal_transpose] using hred)

private def saturatedRowSubmodule {R : Type*} [CommRing R] [IsDomain R] {l m : ℕ}
    (F : Matrix (Fin l) (Fin m) R) : Submodule R (Fin m → R) where
  carrier := { v : Fin m → R | ∃ a : R, a ≠ 0 ∧ a • v ∈ LinearMap.range F.vecMulLinear }
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' {u v} hu hv := by
    obtain ⟨a, ha0, hau⟩ := hu
    obtain ⟨b, hb0, hbv⟩ := hv
    refine ⟨a * b, mul_ne_zero ha0 hb0, ?_⟩
    have heq : (a * b) • (u + v) = b • (a • u) + a • (b • v) := by
      ext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ b hau) (Submodule.smul_mem _ a hbv)
  smul_mem' c {v} hv := by
    obtain ⟨a, ha0, hav⟩ := hv
    refine ⟨a, ha0, ?_⟩
    rw [smul_comm]
    exact Submodule.smul_mem _ c hav

private lemma row_mem_saturatedRowSubmodule {R : Type*} [CommRing R] [IsDomain R] {l m : ℕ}
    (F : Matrix (Fin l) (Fin m) R) (i : Fin l) :
    F i ∈ saturatedRowSubmodule F := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  refine ⟨Pi.single i 1, ?_⟩
  refine funext fun j ↦ ?_
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma mem_range_map_vecMulLinear_of_sat {R : Type*} [CommRing R] [IsDomain R] {l m : ℕ}
    {F : Matrix (Fin l) (Fin m) R} {w : Fin m → R} (hw : w ∈ saturatedRowSubmodule F) :
    ((algebraMap R (FractionRing R)) ∘ w) ∈
      LinearMap.range (F.map (algebraMap R (FractionRing R))).vecMulLinear := by
  let Kfrac := FractionRing R
  let φ : R →+* Kfrac := algebraMap R Kfrac
  have hinj : Function.Injective φ := IsFractionRing.injective R Kfrac
  obtain ⟨a, ha0, y, hy⟩ := hw
  have haφ : φ a ≠ 0 := fun h ↦ ha0 (hinj (h.trans (map_zero φ).symm))
  refine ⟨(φ a)⁻¹ • (φ ∘ y), funext fun j ↦ ?_⟩
  have hyj := congrFun hy j
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.smul_apply,
    smul_eq_mul] at hyj
  calc
    ((F.map φ).vecMulLinear ((φ a)⁻¹ • (φ ∘ y))) j
        = (φ a)⁻¹ * ∑ i : Fin l, φ (y i) * φ (F i j) := by
          simp [Matrix.vecMul, dotProduct]
    _ = (φ a)⁻¹ * φ (∑ i : Fin l, y i * F i j) := by
          rw [map_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ _ _).symm
    _ = (φ a)⁻¹ * φ (a * w j) := by rw [hyj]
    _ = (φ ∘ w) j := by
          rw [map_mul, ← mul_assoc, inv_mul_cancel₀ haφ, one_mul]; rfl

private lemma adjugate_submatrix_mul_submatrix_apply {R : Type*} [CommRing R] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) R) (row : Fin r → Fin l) (col : Fin r → Fin m)
    (k : Fin r) (j : Fin m) :
    ((F.submatrix row col).adjugate * F.submatrix row id) k j =
      (F.submatrix row (Function.update col k j)).det := by
  classical
  have hmul : ((F.submatrix row col).adjugate * F.submatrix row id) k j =
      ((F.submatrix row col).adjugate *ᵥ fun s ↦ F (row s) j) k := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmul, ← cramer_eq_adjugate_mulVec, cramer_apply]
  congr 1
  ext s t
  by_cases htk : t = k
  · subst htk; simp
  · simp [htk]

private lemma exists_local_retract_data {R : Type*} [CommRing R] [IsDomain R] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) R) (hrank : normalRank F = r)
    (hred : reducedMinorIdeal F r = ⊤) {d : R} (hd : F.IsMinorGCD r d) (hd0 : d ≠ 0)
    (I : Ideal R) [hI : I.IsMaximal] :
    ∃ (b : R) (col : Fin r → Fin m) (C₀ : Matrix (Fin r) (Fin m) R),
      b ∉ I ∧ (∀ k, C₀ k ∈ saturatedRowSubmodule F) ∧ C₀.submatrix id col = b • 1 ∧
        ∀ v ∈ saturatedRowSubmodule F, b • v = ∑ k : Fin r, v (col k) • C₀ k := by
  classical
  choose q hq using hd.1
  have hspan : Ideal.span (Set.range q) = ⊤ := by
    rw [← reducedMinorIdeal_eq_span_of_isMinorGCD hd hd0 fun rc ↦ (hq rc).symm, hred]
  have hnot_sub : ¬ (Set.range q ⊆ (I : Set R)) := fun hsub ↦
    hI.ne_top (top_unique (hspan ▸ Ideal.span_le.mpr hsub))
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨⟨row, col⟩, rfl⟩, hbI⟩ := hnot_sub
  let b : R := q (row, col)
  have hb0 : b ≠ 0 := fun hb_zero ↦ hbI (show q (row, col) ∈ I by
    rw [show q (row, col) = b from rfl, hb_zero]
    exact I.zero_mem)
  let B : Matrix (Fin r) (Fin r) R := F.submatrix row col
  have hBdet : B.det = d * b := hq (row, col)
  have hC_entry : ∀ k : Fin r, ∀ j : Fin m,
      ∃ c : R, ((B.adjugate * F.submatrix row id) k j) = d * c := fun k j ↦ by
    rw [adjugate_submatrix_mul_submatrix_apply]
    exact hd.1 (row, Function.update col k j)
  choose c hc using hC_entry
  let C₀ : Matrix (Fin r) (Fin m) R := Matrix.of c
  have hC₀_mul : B.adjugate * F.submatrix row id = d • C₀ := by
    ext k j; simp [C₀, hc k j]
  have hC₀_mem : ∀ k : Fin r, C₀ k ∈ saturatedRowSubmodule F := fun k ↦ by
    refine ⟨d, hd0, ?_⟩
    rw [range_vecMulLinear]
    have hrow_k : d • C₀ k = ∑ s : Fin r, B.adjugate k s • F (row s) := by
      refine funext fun j ↦ ?_
      have hk := congrFun (congrFun hC₀_mul k) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hk
      rw [Pi.smul_apply, smul_eq_mul, ← hk, Matrix.mul_apply]
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hrow_k]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨row s, rfl⟩)
  have hC₀_sub : C₀.submatrix id col = b • 1 := by
    ext i j
    have hmul_sub : (d • C₀).submatrix id col = (d * b) • (1 : Matrix (Fin r) (Fin r) R) := by
      rw [← hC₀_mul]
      have hsub_eq : (B.adjugate * F.submatrix row id).submatrix id col = B.adjugate * B := by
        ext a c'; simp [B, Matrix.mul_apply]
      rw [hsub_eq, adjugate_mul, hBdet]
    have hij := congrFun (congrFun hmul_sub i) j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at hij ⊢
    rw [mul_assoc] at hij
    exact mul_left_cancel₀ hd0 hij
  refine ⟨b, col, C₀, hbI, hC₀_mem, hC₀_sub, fun v hv ↦ ?_⟩
  let Kfrac := FractionRing R
  let φ : R →+* Kfrac := algebraMap R Kfrac
  have hinj : Function.Injective φ := IsFractionRing.injective R Kfrac
  let F_K : Matrix (Fin l) (Fin m) Kfrac := F.map φ
  let C_K : Matrix (Fin r) (Fin m) Kfrac := C₀.map φ
  let v_K : Fin m → Kfrac := φ ∘ v
  let W_K : Submodule Kfrac (Fin m → Kfrac) := LinearMap.range F_K.vecMulLinear
  have hv_mem_W : v_K ∈ W_K := mem_range_map_vecMulLinear_of_sat hv
  have hC_mem_W : ∀ k : Fin r, C_K k ∈ W_K := fun k ↦
    mem_range_map_vecMulLinear_of_sat (hC₀_mem k)
  have hbφ : φ b ≠ 0 := fun h ↦ hb0 (hinj (h.trans (map_zero φ).symm))
  have hsum_col : ∀ (g : Fin r → Kfrac) (k : Fin r),
      ∑ t : Fin r, g t * C_K t (col k) = g k * φ b := fun g k ↦ by
    rw [Finset.sum_eq_single k]
    · have hkk := congrFun (congrFun hC₀_sub k) k
      simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at hkk
      simp [C_K, hkk]
    · intro t _ htk
      have htk_eq := congrFun (congrFun hC₀_sub t) k
      simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
        Matrix.one_apply_ne htk, smul_eq_mul, mul_zero] at htk_eq
      simp [C_K, htk_eq]
    · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
  have hC_li : LinearIndependent Kfrac (fun k : Fin r ↦ C_K k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hcol := congrFun hg (col k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
    rw [hsum_col g k] at hcol
    exact (mul_eq_zero.mp hcol).resolve_right hbφ
  have hfin_W : Module.finrank Kfrac W_K = r := by
    have hW_eq : W_K = Submodule.span Kfrac (Set.range F_Kᵀ.col) := by
      change LinearMap.range F_K.vecMulLinear = _
      rw [range_vecMulLinear, Matrix.col_transpose]
    rw [hW_eq, ← rank_eq_finrank_span_cols, Matrix.rank_transpose]
    exact hrank
  have hspan_le : Submodule.span Kfrac (Set.range fun k : Fin r ↦ C_K k) ≤ W_K :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hC_mem_W k)
  have hfin_span : Module.finrank Kfrac (Submodule.span Kfrac (Set.range fun k : Fin r ↦ C_K k)) =
      r := by
    rw [finrank_span_eq_card hC_li, Fintype.card_fin]
  have hspan_eq : Submodule.span Kfrac (Set.range fun k : Fin r ↦ C_K k) = W_K :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hfin_span.trans hfin_W.symm)
  rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hv_mem_W
  obtain ⟨coeff, hcoeff⟩ := hv_mem_W
  have hcoeff_val : ∀ k : Fin r, φ b * coeff k = φ (v (col k)) := fun k ↦ by
    have hck := congrFun hcoeff (col k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v_K, Function.comp_apply] at hck
    rw [hsum_col coeff k, mul_comm] at hck
    exact hck
  refine funext fun j ↦ ?_
  have hfj := congrFun hcoeff j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v_K, Function.comp_apply] at hfj
  apply hinj
  calc
    φ ((b • v) j) = φ b * φ (v j) := by simp
    _ = φ b * ∑ k : Fin r, coeff k * C_K k j := by rw [hfj]
    _ = ∑ k : Fin r, (φ b * coeff k) * C_K k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin r, φ (v (col k)) * φ (C₀ k j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff_val k]; rfl
    _ = φ ((∑ k : Fin r, v (col k) • C₀ k) j) := by
        simp [Finset.sum_apply, smul_eq_mul, map_sum, map_mul]

private lemma projective_quotient_saturatedRowSubmodule {K σ : Type*} [Field K] [Finite σ]
    {l m r : ℕ} (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K)) (hrank : normalRank F = r)
    (hred : reducedMinorIdeal F r = ⊤) {d : MvPolynomial σ K} (hd : F.IsMinorGCD r d)
    (hd0 : d ≠ 0) :
    Module.Projective (MvPolynomial σ K)
      ((Fin m → MvPolynomial σ K) ⧸ saturatedRowSubmodule F) := by
  let R := MvPolynomial σ K
  let M_sat := saturatedRowSubmodule F
  let Q := (Fin m → R) ⧸ M_sat
  have instQFin : Module.Finite R Q := Module.Finite.quotient R M_sat
  have instQFP : Module.FinitePresentation R Q := Module.finitePresentation_of_finite R Q
  refine Module.projective_of_localization_maximal fun I hI ↦ ?_
  have instIPrime : I.IsPrime := hI.isPrime
  obtain ⟨b, col, C₀, hbI, hC₀_mem, _, hretract⟩ :=
    exists_local_retract_data F hrank hred hd hd0 I
  let π_R : (Fin m → R) →ₗ[R] (Fin m → R) :=
    { toFun := fun x ↦ ∑ k : Fin r, x (col k) • C₀ k
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul] }
  have hπ_mem : ∀ x : Fin m → R, π_R x ∈ M_sat := fun x ↦ by
    change ∑ k : Fin r, x (col k) • C₀ k ∈ saturatedRowSubmodule F
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hC₀_mem k)
  let ψ_R : (Fin m → R) →ₗ[R] (Fin m → R) := b • LinearMap.id - π_R
  have hker_le : M_sat ≤ LinearMap.ker ψ_R := fun v hv ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr (hretract v hv)
  let ψ_bar : Q →ₗ[R] (Fin m → R) := M_sat.liftQ ψ_R hker_le
  have hcomp_bar : M_sat.mkQ.comp ψ_bar = b • LinearMap.id := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := M_sat.mkQ_surjective y
    change M_sat.mkQ (ψ_R x) = b • M_sat.mkQ x
    have h0 : M_sat.mkQ (π_R x) = 0 := (Submodule.Quotient.mk_eq_zero M_sat).mpr (hπ_mem x)
    simp [ψ_R, map_sub, h0]
  let R_I := Localization.AtPrime I
  let u := IsLocalization.map_units R_I (⟨b, hbI⟩ : I.primeCompl)
  let q_I := LocalizedModule.map I.primeCompl M_sat.mkQ
  let σ_I : LocalizedModule I.primeCompl Q →ₗ[R_I] LocalizedModule I.primeCompl (Fin m → R) :=
    ((u.unit⁻¹ : R_Iˣ) : R_I) • LocalizedModule.map I.primeCompl ψ_bar
  refine Module.Projective.of_split σ_I q_I ?_
  refine LinearMap.ext fun z ↦ ?_
  induction z using LocalizedModule.induction_on with
  | h y s =>
    obtain ⟨x, rfl⟩ := M_sat.mkQ_surjective y
    have hsplit_x : M_sat.mkQ (ψ_bar (M_sat.mkQ x)) = b • M_sat.mkQ x :=
      LinearMap.congr_fun hcomp_bar (M_sat.mkQ x)
    have hu_inv : ((u.unit⁻¹ : R_Iˣ) : R_I) * algebraMap R R_I b = 1 := IsUnit.val_inv_mul u
    change q_I (((u.unit⁻¹ : R_Iˣ) : R_I) • LocalizedModule.map I.primeCompl ψ_bar
      (LocalizedModule.mk (M_sat.mkQ x) s)) = LocalizedModule.mk (M_sat.mkQ x) s
    rw [map_smul, LocalizedModule.map_mk]
    change ((u.unit⁻¹ : R_Iˣ) : R_I) • q_I (LocalizedModule.mk (ψ_bar (M_sat.mkQ x)) s) = _
    rw [show q_I (LocalizedModule.mk (ψ_bar (M_sat.mkQ x)) s) =
        LocalizedModule.mk (M_sat.mkQ (ψ_bar (M_sat.mkQ x))) s from
          LocalizedModule.map_mk I.primeCompl M_sat.mkQ (ψ_bar (M_sat.mkQ x)) s,
      hsplit_x, ← LocalizedModule.smul'_mk, ← algebraMap_smul R_I b, ← smul_assoc, smul_eq_mul,
      hu_inv, one_smul]

private lemma exists_saturated_equiv_and_retract {K σ : Type*} [Field K] [Finite σ] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K)) (hrank : normalRank F = r)
    (hred : reducedMinorIdeal F r = ⊤) {d : MvPolynomial σ K} (hd : F.IsMinorGCD r d)
    (hd0 : d ≠ 0) :
    Nonempty (saturatedRowSubmodule F ≃ₗ[MvPolynomial σ K] (Fin r → MvPolynomial σ K)) ∧
      ∃ retract : (Fin m → MvPolynomial σ K) →ₗ[MvPolynomial σ K] saturatedRowSubmodule F,
        retract.comp (saturatedRowSubmodule F).subtype = LinearMap.id := by
  classical
  let R := MvPolynomial σ K
  let M_sat := saturatedRowSubmodule F
  let Q := (Fin m → R) ⧸ M_sat
  have instQProj : Module.Projective R Q :=
    projective_quotient_saturatedRowSubmodule F hrank hred hd hd0
  obtain ⟨σQ, hσQ⟩ := Module.projective_lifting_property M_sat.mkQ LinearMap.id M_sat.mkQ_surjective
  let retract : (Fin m → R) →ₗ[R] M_sat :=
    (LinearMap.id - σQ.comp M_sat.mkQ).codRestrict M_sat fun x ↦ by
      change x - σQ (M_sat.mkQ x) ∈ M_sat
      have hqx : M_sat.mkQ (σQ (M_sat.mkQ x)) = M_sat.mkQ x :=
        LinearMap.congr_fun hσQ (M_sat.mkQ x)
      rw [← Submodule.Quotient.mk_eq_zero M_sat, ← M_sat.mkQ_apply, map_sub, hqx, sub_self]
  have hretract : retract.comp M_sat.subtype = LinearMap.id := by
    ext ⟨v, hv⟩ j
    have hv0 : M_sat.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero M_sat).mpr hv
    simp [retract, hv0]
  have instMSatProj : Module.Projective R M_sat :=
    Module.Projective.of_split M_sat.subtype retract hretract
  have instMSatFin : Module.Finite R M_sat :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M_sat)
  obtain ⟨r', ⟨e'⟩⟩ :=
    MvPolynomial.exists_linearEquiv_fin_of_projective_mvPolynomial (R := K) (σ := σ) (M := M_sat)
  have hr' : r' = r := by
    let Kfrac := FractionRing R
    let φ : R →+* Kfrac := algebraMap R Kfrac
    have hinj : Function.Injective φ := IsFractionRing.injective R Kfrac
    let v : Fin r' → Fin m → R := fun k ↦ (e'.symm (Pi.single k 1)).1
    let v_K : Fin r' → Fin m → Kfrac := fun k j ↦ φ (v k j)
    let F_K : Matrix (Fin l) (Fin m) Kfrac := F.map φ
    let W_K : Submodule Kfrac (Fin m → Kfrac) := LinearMap.range F_K.vecMulLinear
    have hv_li_R : LinearIndependent R v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hM : ∑ t : Fin r', c t • e'.symm (Pi.single t 1) = 0 := by
        apply Subtype.ext
        simpa [v] using hc
      have he := congrArg e' hM
      rw [map_sum, map_zero] at he
      simp only [map_smul, LinearEquiv.apply_symm_apply] at he
      have hek := congrFun he k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] using hek
    have hv_li_K : LinearIndependent Kfrac v_K := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      choose p hp using fun t : Fin r' ↦
        IsLocalization.mk'_surjective (nonZeroDivisors R) (c t)
      let num : Fin r' → R := fun t ↦ (p t).1
      let den : Fin r' → nonZeroDivisors R := fun t ↦ (p t).2
      let D : R := ∏ t : Fin r', (den t : R)
      have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦
        mem_nonZeroDivisors_iff_ne_zero.mp (den t).2
      let a : Fin r' → R := fun t ↦ num t * ∏ s ∈ Finset.univ.erase t, (den s : R)
      have hca : ∀ t : Fin r', φ D * c t = φ (a t) := fun t ↦ by
        have hct : c t = IsLocalization.mk' Kfrac (num t) (den t) := (hp t).symm
        rw [hct, show D = (den t : R) * ∏ s ∈ Finset.univ.erase t, (den s : R) from
          (Finset.mul_prod_erase Finset.univ (fun s ↦ (den s : R)) (Finset.mem_univ t)).symm,
          map_mul, mul_right_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left, ← map_mul]
      have hsum_R : ∑ t : Fin r', a t • v t = 0 := by
        refine funext fun j ↦ ?_
        apply hinj
        have hj := congrArg (φ D * ·) (congrFun hc j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
          Finset.mul_sum] at hj
        have hterm : ∑ t : Fin r', φ D * (c t * v_K t j) = φ ((∑ t : Fin r', a t • v t) j) := by
          rw [Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← mul_assoc, hca t, Pi.smul_apply, smul_eq_mul]
          exact (map_mul φ (a t) (v t j)).symm
        rw [hterm] at hj
        simpa [map_zero] using hj
      have hat0 : a k = 0 := Fintype.linearIndependent_iff.mp hv_li_R a hsum_R k
      have hck_eq := hca k
      rw [hat0, map_zero, mul_eq_zero] at hck_eq
      exact hck_eq.resolve_left fun h ↦ hD0 (hinj (h.trans (map_zero φ).symm))
    have hV_eq_W : Submodule.span Kfrac (Set.range v_K) = W_K := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨k, rfl⟩
        exact mem_range_map_vecMulLinear_of_sat (e'.symm (Pi.single k 1)).2
      · dsimp only [W_K]
        rw [range_vecMulLinear, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        let fi : M_sat := ⟨F i, row_mem_saturatedRowSubmodule F i⟩
        have hfi : F i = ∑ k : Fin r', (e' fi k) • v k := by
          have hrep : fi = ∑ k : Fin r', (e' fi k) • e'.symm (Pi.single k 1) := by
            apply e'.injective
            rw [map_sum]
            refine funext fun t ↦ ?_
            simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          simpa [fi, v, Finset.sum_apply] using congrArg Subtype.val hrep
        have hrow_eq : F_K i = ∑ k : Fin r', φ (e' fi k) • v_K k := by
          refine funext fun j ↦ ?_
          have hj := congrArg φ (congrFun hfi j)
          simpa [F_K, v_K, Finset.sum_apply, smul_eq_mul, map_sum, map_mul] using hj
        change F_K i ∈ Submodule.span Kfrac (Set.range v_K)
        rw [hrow_eq]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hfin_V : Module.finrank Kfrac (Submodule.span Kfrac (Set.range v_K)) = r' := by
      rw [finrank_span_eq_card hv_li_K, Fintype.card_fin]
    have hfin_W : Module.finrank Kfrac W_K = r := by
      have hW_eq : W_K = Submodule.span Kfrac (Set.range F_Kᵀ.col) := by
        dsimp only [W_K]
        rw [range_vecMulLinear, Matrix.col_transpose]
      rw [hW_eq, ← rank_eq_finrank_span_cols, Matrix.rank_transpose]
      exact hrank
    rw [hV_eq_W, hfin_W] at hfin_V
    exact hfin_V.symm
  exact ⟨⟨e'.trans (LinearEquiv.funCongrLeft R R (finCongr hr'.symm))⟩, retract, hretract⟩

/-- **Wang–Feng (2004) zero-left-prime decomposition.** Every `l × m` polynomial matrix `F` over
`MvPolynomial σ K` (`K` a field, `σ` finite) of normal rank `r` with unit `r × r` reduced minor
ideal (`reducedMinorIdeal F r = ⊤`) factors as `F = G * F₁` with `F₁ : Matrix (Fin r) (Fin m) _`
zero-left-prime, `reducedMinorIdeal G r = ⊤`, and `∀ d, F.IsMinorGCD r d ↔ G.IsMinorGCD r d`. -/
theorem exists_zeroLeftPrime_right_factor {K σ : Type*} [Field K] [Finite σ] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K))
    (hrank : normalRank F = r) (hred : reducedMinorIdeal F r = ⊤) :
    ∃ (G : Matrix (Fin l) (Fin r) (MvPolynomial σ K))
      (F₁ : Matrix (Fin r) (Fin m) (MvPolynomial σ K)),
      F = G * F₁ ∧ IsZeroLeftPrime F₁ ∧ reducedMinorIdeal G r = ⊤ ∧
        (∀ d, F.IsMinorGCD r d ↔ G.IsMinorGCD r d) := by
  let R := MvPolynomial σ K
  rcases Nat.eq_zero_or_pos r with rfl | _hr0
  · have hbot : F.minorIdeal 1 = ⊥ := (minorIdeal_eq_bot_iff_normalRank_lt F 1).mpr (by omega)
    have hF0 : F = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      have hmem : F i j ∈ F.minorIdeal 1 := by
        simpa [Matrix.det_unique] using
          F.det_submatrix_mem_minorIdeal (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    refine ⟨0, 0, by simp [hF0], ⟨Nat.zero_le m, minorIdeal_zero _⟩, reducedMinorIdeal_zero _,
      fun d ↦ isMinorGCD_iff_of_minorIdeal_eq (by rw [minorIdeal_zero, minorIdeal_zero]) d⟩
  · obtain ⟨d, hd⟩ := F.exists_isMinorGCD r
    have hminor_ne_bot : F.minorIdeal r ≠ ⊥ := by
      rw [ne_eq, minorIdeal_eq_bot_iff_normalRank_lt]
      omega
    have hd0 : d ≠ 0 := by
      intro hd_zero
      subst hd_zero
      apply hminor_ne_bot
      rw [eq_bot_iff, minorIdeal_le_iff]
      intro r' c'
      simpa using hd.1 (r', c')
    obtain ⟨⟨e⟩, retract, hretract⟩ := exists_saturated_equiv_and_retract F hrank hred hd hd0
    let F₁ : Matrix (Fin r) (Fin m) R := Matrix.of fun k j ↦ (e.symm (Pi.single k 1)).1 j
    let π_r : (Fin m → R) →ₗ[R] (Fin r → R) := e.toLinearMap.comp retract
    let S : Matrix (Fin m) (Fin r) R := Matrix.of fun j k ↦ π_r (Pi.single j 1) k
    have hF₁S : F₁ * S = 1 := by
      ext k t
      rw [Matrix.mul_apply]
      have hvec : (e.symm (Pi.single k 1)).1 = ∑ j : Fin m, F₁ k j • Pi.single j (1 : R) := by
        ext j
        simp [F₁, Finset.sum_apply, Pi.single_apply]
      have hπ_val : π_r (e.symm (Pi.single k 1)).1 = Pi.single k 1 := by
        have hcomp := LinearMap.congr_fun hretract (e.symm (Pi.single k 1))
        have he := congrArg e hcomp
        simpa [π_r] using he
      have hsum : ∑ j : Fin m, F₁ k j * S j t = (π_r (e.symm (Pi.single k 1)).1) t := by
        conv_rhs => rw [hvec, map_sum]
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [hsum, hπ_val, Pi.single_apply, Matrix.one_apply]
      simp [eq_comm]
    have hF₁_zlp : IsZeroLeftPrime F₁ := isZeroLeftPrime_of_mul_eq_one hF₁S
    let G : Matrix (Fin l) (Fin r) R :=
      Matrix.of fun i k ↦ e ⟨F i, row_mem_saturatedRowSubmodule F i⟩ k
    have hFG : F = G * F₁ := by
      refine Matrix.ext fun i j ↦ ?_
      let fi : saturatedRowSubmodule F := ⟨F i, row_mem_saturatedRowSubmodule F i⟩
      have hrep : fi = ∑ k : Fin r, (e fi k) • e.symm (Pi.single k 1) := by
        apply e.injective
        rw [map_sum]
        ext t
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have hj := congrFun (congrArg Subtype.val hrep) j
      simpa [fi, G, F₁, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul] using hj
    have hG_eq : G = F * S := by
      calc
        G = G * (1 : Matrix (Fin r) (Fin r) R) := (Matrix.mul_one G).symm
        _ = G * (F₁ * S) := by rw [hF₁S]
        _ = (G * F₁) * S := (Matrix.mul_assoc G F₁ S).symm
        _ = F * S := by rw [hFG]
    have hminor_eq : F.minorIdeal r = G.minorIdeal r :=
      le_antisymm (minorIdeal_le_of_mul_eq_left hFG r) (minorIdeal_le_of_mul_eq_left hG_eq r)
    have hgcd_iff : ∀ d', F.IsMinorGCD r d' ↔ G.IsMinorGCD r d' :=
      isMinorGCD_iff_of_minorIdeal_eq hminor_eq
    have hG_gcd : G.IsMinorGCD r d := (hgcd_iff d).mp hd
    have hG_red : reducedMinorIdeal G r = ⊤ :=
      (reducedMinorIdeal_eq_top_of_mul_eq_of_isMinorGCD hFG hG_gcd hd hd0 hred).1
    exact ⟨G, F₁, hFG, hF₁_zlp, hG_red, hgcd_iff⟩

/-- **Dual Wang–Feng decomposition (zero-right-prime left factor).** Every `l × m` polynomial
matrix `F` over `MvPolynomial σ K` (`K` a field, `σ` finite) of normal rank `r` with
`reducedMinorIdeal F r = ⊤` factors as `F = G' * F₁'` with `IsZeroLeftPrime G'ᵀ`,
`reducedMinorIdeal F₁' r = ⊤`, and `∀ d, F.IsMinorGCD r d ↔ F₁'.IsMinorGCD r d`. -/
theorem exists_zeroRightPrime_left_factor {K σ : Type*} [Field K] [Finite σ] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K))
    (hrank : normalRank F = r) (hred : reducedMinorIdeal F r = ⊤) :
    ∃ (G' : Matrix (Fin l) (Fin r) (MvPolynomial σ K))
      (F₁' : Matrix (Fin r) (Fin m) (MvPolynomial σ K)),
      F = G' * F₁' ∧ IsZeroLeftPrime G'ᵀ ∧ reducedMinorIdeal F₁' r = ⊤ ∧
        (∀ d, F.IsMinorGCD r d ↔ F₁'.IsMinorGCD r d) := by
  have hrankT : normalRank Fᵀ = r := by simpa [normalRank_transpose] using hrank
  have hredT : reducedMinorIdeal Fᵀ r = ⊤ := by simpa [reducedMinorIdeal_transpose] using hred
  obtain ⟨Gt, F₁t, hFT, hF₁t_zlp, hGt_red, hgcdT⟩ :=
    exists_zeroLeftPrime_right_factor Fᵀ hrankT hredT
  refine ⟨F₁tᵀ, Gtᵀ, ?_, by simpa using hF₁t_zlp, by simpa using hGt_red, fun d ↦ ?_⟩
  · calc
      F = (Fᵀ)ᵀ := (Matrix.transpose_transpose F).symm
      _ = (Gt * F₁t)ᵀ := by rw [hFT]
      _ = F₁tᵀ * Gtᵀ := Matrix.transpose_mul Gt F₁t
  · exact (isMinorGCD_iff_of_minorIdeal_eq (minorIdeal_transpose F r) d).symm.trans
      ((hgcdT d).trans (isMinorGCD_iff_of_minorIdeal_eq (minorIdeal_transpose Gt r) d).symm)

/-- **Unimodular row-reduction form of Wang–Feng decomposition.** Every `l × m` polynomial matrix
`F` over `MvPolynomial σ K` (`K` a field, `σ` finite) of normal rank `r` with
`reducedMinorIdeal F r = ⊤` can be left-multiplied by an invertible `U ∈ GL_l(K[σ])` to obtain
`rectDiagonal l r (fun _ ↦ 1) * F₁'`, where `F₁'` has normal rank `r`,
`reducedMinorIdeal F₁' r = ⊤`, and the exact same `r × r` minor GCDs as `F`. -/
theorem exists_gl_mul_eq_rectDiagonal_mul {K σ : Type*} [Field K] [Finite σ] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K))
    (hrank : normalRank F = r) (hred : reducedMinorIdeal F r = ⊤) :
    ∃ (U : Matrix.GeneralLinearGroup (Fin l) (MvPolynomial σ K))
      (F₁' : Matrix (Fin r) (Fin m) (MvPolynomial σ K)),
      (U : Matrix (Fin l) (Fin l) (MvPolynomial σ K)) * F =
        Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : MvPolynomial σ K)) * F₁' ∧
        normalRank F₁' = r ∧ reducedMinorIdeal F₁' r = ⊤ ∧
        (∀ d, F.IsMinorGCD r d ↔ F₁'.IsMinorGCD r d) := by
  let R := MvPolynomial σ K
  obtain ⟨G', F₁', hF, hG'T_zlp, hF₁'_red, hgcd⟩ :=
    exists_zeroRightPrime_left_factor F hrank hred
  obtain ⟨V, hV⟩ := hG'T_zlp.exists_gl_mul_eq_rectDiagonal_one
  let U : Matrix.GeneralLinearGroup (Fin l) R :=
    ⟨(V : Matrix (Fin l) (Fin l) R)ᵀ, (↑V⁻¹ : Matrix (Fin l) (Fin l) R)ᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hUG' : (U : Matrix (Fin l) (Fin l) R) * G' =
      Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : R)) := by
    calc
      (U : Matrix (Fin l) (Fin l) R) * G' = (G'ᵀ * (V : Matrix (Fin l) (Fin l) R))ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Matrix.rectDiagonal r l (fun _ : Fin r ↦ (1 : R)))ᵀ := by rw [hV]
      _ = Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : R)) :=
        Matrix.rectDiagonal_transpose r l _
  refine ⟨U, F₁', ?_, normalRank_eq_rows_of_reducedMinorIdeal_eq_top hF₁'_red, hF₁'_red, hgcd⟩
  calc
    (U : Matrix (Fin l) (Fin l) R) * F = (U : Matrix (Fin l) (Fin l) R) * (G' * F₁') := by
      rw [hF]
    _ = ((U : Matrix (Fin l) (Fin l) R) * G') * F₁' := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : R)) * F₁' := by rw [hUG']

end WangFeng

/-! ### Liu–Li–Zheng (2014) zero-prime factorization -/

section LiuLiZheng

/-- Over any commutative ring `R`, the determinant `G.det` of a square `l × l` matrix `G` is an
`l × l` minor greatest common divisor of `G`. -/
theorem isMinorGCD_det_self {R : Type*} [CommRing R] {l : ℕ} (G : Matrix (Fin l) (Fin l) R) :
    G.IsMinorGCD l G.det := by
  classical
  refine ⟨fun ⟨r, c⟩ ↦ ?_, fun d hd ↦ ?_⟩
  · by_cases hr : Function.Injective r
    · by_cases hc : Function.Injective c
      · let σ₁ : Equiv.Perm (Fin l) :=
          Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
        let σ₂ : Equiv.Perm (Fin l) :=
          Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)
        have hsub : G.submatrix r c = (G.submatrix σ₁ id).submatrix id σ₂ := by
          ext i j; rfl
        rw [hsub, ← det_transpose ((G.submatrix σ₁ id).submatrix id σ₂), transpose_submatrix,
          det_permute, det_transpose, det_permute, ← mul_assoc]
        exact dvd_mul_left G.det _
      · obtain ⟨j₁, j₂, hj, hne⟩ := Function.not_injective_iff.mp hc
        rw [Matrix.det_zero_of_column_eq (M := G.submatrix r c) hne fun i ↦ congrArg (G (r i)) hj]
        exact dvd_zero G.det
    · obtain ⟨i₁, i₂, hi, hne⟩ := Function.not_injective_iff.mp hr
      rw [Matrix.det_zero_of_row_eq (M := G.submatrix r c) hne
        (funext fun j ↦ congrArg (fun x ↦ G x (c j)) hi)]
      exact dvd_zero G.det
  · simpa using hd (id, id)

private lemma minorIdeal_eq_span_submatrix_id {R : Type*} [CommRing R] {l m : ℕ}
    (F₁ : Matrix (Fin l) (Fin m) R) :
    F₁.minorIdeal l = Ideal.span (Set.range fun c : Fin l → Fin m ↦ (F₁.submatrix id c).det) := by
  classical
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [minorIdeal_le_iff]
    intro r c
    by_cases hr : Function.Injective r
    · let σ : Equiv.Perm (Fin l) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
      have hsub : F₁.submatrix r c = (F₁.submatrix id c).submatrix σ id := by ext i j; rfl
      rw [hsub, Matrix.det_permute]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, rfl⟩)
    · obtain ⟨i₁, i₂, hi, hne⟩ := Function.not_injective_iff.mp hr
      rw [Matrix.det_zero_of_row_eq (M := F₁.submatrix r c) hne
        (funext fun j ↦ congrArg (fun x ↦ F₁ x (c j)) hi)]
      exact Ideal.zero_mem _
  · rintro _ ⟨c, rfl⟩
    exact F₁.det_submatrix_mem_minorIdeal id c

/-- **Uniqueness and necessity in Liu–Li–Zheng ZPF.** Over an integral domain `R`, if `F = G * F₁`
where `G` is `l × l`, `F₁` is `l × m` zero-left-prime, and `normalRank F = l`, then `F.IsMinorGCD l
G.det`, `reducedMinorIdeal G l = ⊤`, and `reducedMinorIdeal F l = ⊤`. -/
theorem isMinorGCD_det_of_mul_zeroLeftPrime {R : Type*} [CommRing R] [IsDomain R] {l m : ℕ}
    {F : Matrix (Fin l) (Fin m) R} {G : Matrix (Fin l) (Fin l) R} {F₁ : Matrix (Fin l) (Fin m) R}
    (hF : F = G * F₁) (hF₁ : IsZeroLeftPrime F₁) (hrank : normalRank F = l) :
    F.IsMinorGCD l G.det ∧ reducedMinorIdeal G l = ⊤ ∧ reducedMinorIdeal F l = ⊤ := by
  obtain ⟨S, hF₁S⟩ := hF₁.exists_mul_eq_one
  have hG_eq : G = F * S := by
    calc
      G = G * 1 := (Matrix.mul_one G).symm
      _ = G * (F₁ * S) := by rw [hF₁S]
      _ = (G * F₁) * S := (Matrix.mul_assoc G F₁ S).symm
      _ = F * S := by rw [hF]
  have hminor_eq : F.minorIdeal l = G.minorIdeal l :=
    le_antisymm (minorIdeal_le_of_mul_eq_left hF l) (minorIdeal_le_of_mul_eq_left hG_eq l)
  have hFgcd : F.IsMinorGCD l G.det :=
    (isMinorGCD_iff_of_minorIdeal_eq hminor_eq G.det).mpr (isMinorGCD_det_self G)
  rcases Nat.eq_zero_or_pos l with rfl | _hl0
  · exact ⟨hFgcd, reducedMinorIdeal_zero G, reducedMinorIdeal_zero F⟩
  · have hminor_ne_bot : F.minorIdeal l ≠ ⊥ := by
      rw [ne_eq, minorIdeal_eq_bot_iff_normalRank_lt]
      omega
    have hdet0 : G.det ≠ 0 := by
      intro hdet_zero
      apply hminor_ne_bot
      rw [eq_bot_iff, minorIdeal_le_iff]
      intro r' c'
      have hdvd := hFgcd.1 (r', c')
      rw [hdet_zero] at hdvd
      exact zero_dvd_iff.mp hdvd
    have hF_red : reducedMinorIdeal F l = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : R) ∈ F₁.minorIdeal l := hF₁.minorIdeal_eq_top ▸ Submodule.mem_top
      rw [minorIdeal_eq_span_submatrix_id F₁, Ideal.mem_span_range_iff_exists_fun] at h1
      obtain ⟨coeff, hcoeff⟩ := h1
      rw [← hcoeff]
      refine Submodule.sum_mem _ fun c _ ↦ Ideal.mul_mem_left _ _ ?_
      refine mem_reducedMinorIdeal_of_mul_eq hFgcd hdet0 id c ?_
      have hsub : F.submatrix id c = G * F₁.submatrix id c := by
        rw [hF]
        ext i j; simp [Matrix.mul_apply]
      rw [hsub, Matrix.det_mul]
    have hG_red : reducedMinorIdeal G l = ⊤ :=
      (reducedMinorIdeal_eq_top_of_mul_eq_of_isMinorGCD hF (isMinorGCD_det_self G) hFgcd hdet0
        hF_red).1
    exact ⟨hFgcd, hG_red, hF_red⟩

/-- **Liu–Li–Zheng (2014) zero-prime factorization.** Every full-row-rank `l × m` (`l ≤ m`)
polynomial matrix `F` over `MvPolynomial σ K` (`K` a field, `σ` finite) with
`reducedMinorIdeal F l = ⊤` factors as `F = G * F₁` where `G` is `l × l` of normal rank `l` with
`F.IsMinorGCD l G.det` and `F₁` is `l × m` zero-left-prime. -/
theorem exists_zeroPrime_factorization {K σ : Type*} [Field K] [Finite σ] {l m : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K)) (hlm : l ≤ m)
    (hrank : normalRank F = l) (hred : reducedMinorIdeal F l = ⊤) :
    ∃ (G : Matrix (Fin l) (Fin l) (MvPolynomial σ K))
      (F₁ : Matrix (Fin l) (Fin m) (MvPolynomial σ K)),
      F = G * F₁ ∧ IsZeroLeftPrime F₁ ∧ F.IsMinorGCD l G.det ∧ normalRank G = l := by
  obtain ⟨G, F₁, hF, hF₁, hG_red, hgcd⟩ := exists_zeroLeftPrime_right_factor F hrank hred
  refine ⟨G, F₁, hF, ⟨hlm, hF₁.minorIdeal_eq_top⟩, (hgcd G.det).mpr (isMinorGCD_det_self G),
    normalRank_eq_cols_of_reducedMinorIdeal_eq_top hG_red⟩

/-- **Liu–Li–Zheng (2014) zero-prime factorization equivalence.** Over `MvPolynomial σ K` (`K` a
field, `σ` finite), a full-row-rank `l × m` (`l ≤ m`) matrix `F` admits a zero-prime factorization
`F = G * F₁` with square `G` and zero-left-prime `F₁` if and only if `reducedMinorIdeal F l = ⊤`.
-/
theorem exists_zeroPrime_factorization_iff {K σ : Type*} [Field K] [Finite σ] {l m : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K)) (hlm : l ≤ m) (hrank : normalRank F = l) :
    (∃ (G : Matrix (Fin l) (Fin l) (MvPolynomial σ K))
        (F₁ : Matrix (Fin l) (Fin m) (MvPolynomial σ K)), F = G * F₁ ∧ IsZeroLeftPrime F₁) ↔
      reducedMinorIdeal F l = ⊤ := by
  refine ⟨fun ⟨G, F₁, hF, hF₁⟩ ↦
      (isMinorGCD_det_of_mul_zeroLeftPrime hF hF₁ hrank).2.2,
    fun hred ↦ ?_⟩
  obtain ⟨G, F₁, hF, hF₁, _⟩ := exists_zeroPrime_factorization F hlm hrank hred
  exact ⟨G, F₁, hF, hF₁⟩

/-- **Exact-determinant Liu–Li–Zheng zero-prime factorization.** For `0 < l ≤ m`, any full-row-rank
polynomial matrix `F : Matrix (Fin l) (Fin m) (MvPolynomial σ K)` with `reducedMinorIdeal F l = ⊤`
and prescribed `l × l` minor GCD `d` factors as `F = G * F₁` with `F₁` zero-left-prime,
`G.det = d`, and `normalRank G = l`. -/
theorem exists_zeroPrime_factorization_of_isMinorGCD {K σ : Type*} [Field K] [Finite σ] {l m : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K)) (hl : 0 < l) (hlm : l ≤ m)
    (hrank : normalRank F = l) (hred : reducedMinorIdeal F l = ⊤)
    {d : MvPolynomial σ K} (hd : F.IsMinorGCD l d) :
    ∃ (G : Matrix (Fin l) (Fin l) (MvPolynomial σ K))
      (F₁ : Matrix (Fin l) (Fin m) (MvPolynomial σ K)),
      F = G * F₁ ∧ IsZeroLeftPrime F₁ ∧ G.det = d ∧ normalRank G = l := by
  classical
  let R := MvPolynomial σ K
  obtain ⟨G₀, F₀, hF₀, hF₀_zlp, hG₀_gcd, hG₀_rank⟩ :=
    exists_zeroPrime_factorization F hlm hrank hred
  obtain ⟨u, hu⟩ := hG₀_gcd.associated_of_isMinorGCD hd
  let idx0 : Fin l := ⟨0, hl⟩
  let D : Matrix (Fin l) (Fin l) R := Matrix.diagonal fun k ↦ if k = idx0 then (u : R) else 1
  let Dinv : Matrix (Fin l) (Fin l) R :=
    Matrix.diagonal fun k ↦ if k = idx0 then (↑u⁻¹ : R) else 1
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    split_ifs <;> simp
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    split_ifs <;> simp
  let DinvGL : Matrix.GeneralLinearGroup (Fin l) R := ⟨Dinv, D, hDinvD, hDDinv⟩
  let DGL : Matrix.GeneralLinearGroup (Fin l) R := ⟨D, Dinv, hDDinv, hDinvD⟩
  let G : Matrix (Fin l) (Fin l) R := G₀ * D
  let F₁ : Matrix (Fin l) (Fin m) R := Dinv * F₀
  refine ⟨G, F₁, ?_, hF₀_zlp.mul_left DinvGL, ?_, ?_⟩
  · calc
      F = G₀ * F₀ := hF₀
      _ = G₀ * ((1 : Matrix (Fin l) (Fin l) R) * F₀) := by rw [Matrix.one_mul]
      _ = G₀ * ((D * Dinv) * F₀) := by rw [hDDinv]
      _ = (G₀ * D) * (Dinv * F₀) := by simp only [Matrix.mul_assoc]
  · have hDdet : D.det = (u : R) := by
      rw [Matrix.det_diagonal]
      simp
    rw [Matrix.det_mul, hDdet, hu]
  · exact (UnimodularEquiv.mul_right G₀ DGL).normalRank_eq.symm.trans hG₀_rank

end LiuLiZheng

/-! ### Zero-left-prime left-kernel extraction -/

section LeftAnnihilator

/-- **Full ZLP left-kernel extraction.** Every `l × m` polynomial matrix `F` over
`MvPolynomial σ K` (`K` a field, `σ` finite) of normal rank `r` with `reducedMinorIdeal F r = ⊤`
admits a zero-left-prime `(l - r) × l` polynomial matrix `H` (witnessed by a right inverse
`H * W = 1`) such that `H * F = 0` and the rows of `H` form a free basis of the left kernel
`{y | y ᵥ* F = 0}`. -/
theorem exists_zlp_left_annihilator_eq_ker {K σ : Type*} [Field K] [Finite σ] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K))
    (hrank : normalRank F = r) (hred : reducedMinorIdeal F r = ⊤) :
    ∃ (H : Matrix (Fin (l - r)) (Fin l) (MvPolynomial σ K))
      (W : Matrix (Fin l) (Fin (l - r)) (MvPolynomial σ K)),
      IsZeroLeftPrime H ∧ H * W = 1 ∧ H * F = 0 ∧
        Function.Injective H.vecMulLinear ∧
        ∀ y : Fin l → MvPolynomial σ K,
          y ᵥ* F = 0 ↔ ∃ z : Fin (l - r) → MvPolynomial σ K, y = z ᵥ* H := by
  let R := MvPolynomial σ K
  obtain ⟨G', F₁', hF, hG'T_zlp, hF₁'_red, _⟩ :=
    exists_zeroRightPrime_left_factor F hrank hred
  have hrl : r ≤ l := hG'T_zlp.row_le_col
  obtain ⟨V, hV⟩ := hG'T_zlp.exists_gl_mul_eq_rectDiagonal_one
  let H : Matrix (Fin (l - r)) (Fin l) R :=
    Matrix.of fun i j ↦ (V : Matrix (Fin l) (Fin l) R) j ⟨r + i, by omega⟩
  let W : Matrix (Fin l) (Fin (l - r)) R :=
    Matrix.of fun j k ↦ (↑V⁻¹ : Matrix (Fin l) (Fin l) R) ⟨r + k, by omega⟩ j
  have hHW : H * W = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    have hinvV : ((↑V⁻¹ : Matrix (Fin l) (Fin l) R) *
        (V : Matrix (Fin l) (Fin l) R)) ⟨r + k, by omega⟩ ⟨r + i, by omega⟩ =
        (1 : Matrix (Fin l) (Fin l) R) ⟨r + k, by omega⟩ ⟨r + i, by omega⟩ := by
      simp
    rw [Matrix.mul_apply] at hinvV
    have hsum : (∑ j : Fin l, H i j * W j k) =
        ∑ j : Fin l, (↑V⁻¹ : Matrix (Fin l) (Fin l) R) ⟨r + k, by omega⟩ j *
          (V : Matrix (Fin l) (Fin l) R) j ⟨r + i, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [H, W, mul_comm]
    rw [hsum, hinvV, Matrix.one_apply, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : (⟨r + k, by omega⟩ : Fin l) ≠ ⟨r + i, by omega⟩ := by
        intro heq
        have heq' : r + (k : ℕ) = r + (i : ℕ) := Fin.mk.inj heq
        exact hik (Fin.ext (by omega))
      simp [hik, hne]
  have hH_zlp : IsZeroLeftPrime H := isZeroLeftPrime_of_mul_eq_one hHW
  have hHG' : H * G' = 0 := by
    have hG'TH : G'ᵀ * Hᵀ = 0 := by
      refine Matrix.ext fun s i ↦ ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hVi : (G'ᵀ * (V : Matrix (Fin l) (Fin l) R)) s ⟨r + i, by omega⟩ =
          (Matrix.rectDiagonal r l (fun _ : Fin r ↦ (1 : R))) s ⟨r + i, by omega⟩ :=
        congrFun (congrFun hV s) ⟨r + i, by omega⟩
      have hne : (s : ℕ) ≠ r + (i : ℕ) := by omega
      rw [Matrix.rectDiagonal_apply_ne r l _ hne, Matrix.mul_apply] at hVi
      exact hVi
    have htrans := congrArg Matrix.transpose hG'TH
    simpa [Matrix.transpose_mul] using htrans
  have hHF : H * F = 0 := by
    rw [hF, ← Matrix.mul_assoc, hHG', Matrix.zero_mul]
  have hH_inj : Function.Injective H.vecMulLinear := fun z₁ z₂ hz ↦ by
    have h1 : (z₁ ᵥ* H) ᵥ* W = z₁ := by
      rw [Matrix.vecMul_vecMul, hHW, Matrix.vecMul_one]
    have h2 : (z₂ ᵥ* H) ᵥ* W = z₂ := by
      rw [Matrix.vecMul_vecMul, hHW, Matrix.vecMul_one]
    rw [← h1, ← h2]
    exact congrArg (fun v ↦ v ᵥ* W) hz
  have hF₁'_li : LinearIndependent R F₁'.row := by
    rw [← normalRank_eq_card_iff_linearIndependent_row, Fintype.card_fin]
    exact normalRank_eq_rows_of_reducedMinorIdeal_eq_top hF₁'_red
  refine ⟨H, W, hH_zlp, hHW, hHF, hH_inj, fun y ↦ ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩⟩
  · have hyG' : y ᵥ* G' = 0 := by
      have hyGF : (y ᵥ* G') ᵥ* F₁' = 0 := by
        rwa [Matrix.vecMul_vecMul, ← hF]
      have hli_inj : Function.Injective F₁'.vecMul := Matrix.vecMul_injective_iff.mpr hF₁'_li
      exact hli_inj (hyGF.trans (Matrix.zero_vecMul F₁').symm)
    let c : Fin l → R := y ᵥ* (↑V⁻¹ : Matrix (Fin l) (Fin l) R)ᵀ
    have hc_eq : c ᵥ* (V : Matrix (Fin l) (Fin l) R)ᵀ = y := by
      dsimp only [c]
      rw [Matrix.vecMul_vecMul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
        Matrix.vecMul_one]
    have hc_lt : ∀ s : Fin r, c ⟨s, by omega⟩ = 0 := fun s ↦ by
      have hVG' : (V : Matrix (Fin l) (Fin l) R)ᵀ * G' =
          Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : R)) := by
        calc
          (V : Matrix (Fin l) (Fin l) R)ᵀ * G' = (G'ᵀ * (V : Matrix (Fin l) (Fin l) R))ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = (Matrix.rectDiagonal r l (fun _ : Fin r ↦ (1 : R)))ᵀ := by rw [hV]
          _ = Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : R)) :=
            Matrix.rectDiagonal_transpose r l _
      have hcG' : c ᵥ* Matrix.rectDiagonal l r (fun _ : Fin r ↦ (1 : R)) = 0 := by
        rw [← hVG', ← Matrix.vecMul_vecMul, hc_eq, hyG']
      have hcs := congrFun hcG' s
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨s, by omega⟩] at hcs
      · rw [Matrix.rectDiagonal_apply_same l r _ ⟨s, by omega⟩ s rfl s.isLt, mul_one] at hcs
        exact hcs
      · intro j _ hj
        have hne : (j : ℕ) ≠ (s : ℕ) := fun heq ↦ hj (Fin.ext heq)
        rw [Matrix.rectDiagonal_apply_ne l r _ hne, mul_zero]
      · intro hs_mem; exact False.elim (hs_mem (Finset.mem_univ _))
    let z : Fin (l - r) → R := fun i ↦ c ⟨r + i, by omega⟩
    refine ⟨z, funext fun t ↦ ?_⟩
    rw [← hc_eq, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct]
    have hsplit : (∑ j : Fin l, c j * (V : Matrix (Fin l) (Fin l) R) t j) =
        (∑ s : Fin r, c ⟨s, by omega⟩ * (V : Matrix (Fin l) (Fin l) R) t ⟨s, by omega⟩) +
        ∑ i : Fin (l - r), z i * H i t := by
      let hadd : r + (l - r) = l := Nat.add_sub_of_le hrl
      let eIdx : Fin r ⊕ Fin (l - r) ≃ Fin l := finSumFinEquiv.trans (finCongr hadd)
      rw [← eIdx.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : eIdx (Sum.inl s) = ⟨s, by omega⟩ := by ext; simp [eIdx]
        rw [hs]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : eIdx (Sum.inr i) = ⟨r + i, by omega⟩ := by ext; simp [eIdx]
        rw [hi]
        rfl
    have hzero : (∑ s : Fin r, c ⟨s, by omega⟩ *
        (V : Matrix (Fin l) (Fin l) R) t ⟨s, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hc_lt s, zero_mul]
    calc
      ∑ j : Fin l, c j * (V : Matrix (Fin l) (Fin l) R)ᵀ j t
          = ∑ j : Fin l, c j * (V : Matrix (Fin l) (Fin l) R) t j := rfl
      _ = ∑ i : Fin (l - r), z i * H i t := by rw [hsplit, hzero, zero_add]
  · rw [hz, Matrix.vecMul_vecMul, hHF, Matrix.vecMul_zero]

/-- **ZLP left-annihilator theorem.** Every `l × m` polynomial matrix `F` over `MvPolynomial σ K`
(`K` a field, `σ` finite) of normal rank `r` with `reducedMinorIdeal F r = ⊤` admits a
zero-left-prime `(l - r) × l` polynomial matrix `H` satisfying `H * F = 0`. -/
theorem exists_zlp_left_annihilator {K σ : Type*} [Field K] [Finite σ] {l m r : ℕ}
    (F : Matrix (Fin l) (Fin m) (MvPolynomial σ K))
    (hrank : normalRank F = r) (hred : reducedMinorIdeal F r = ⊤) :
    ∃ H : Matrix (Fin (l - r)) (Fin l) (MvPolynomial σ K), IsZeroLeftPrime H ∧ H * F = 0 := by
  obtain ⟨H, _, hH_zlp, _, hHF, _⟩ := exists_zlp_left_annihilator_eq_ker F hrank hred
  exact ⟨H, hH_zlp, hHF⟩

end LeftAnnihilator

/-! ### Concrete positive and negative separation witnesses -/

section Witnesses

private lemma two_by_two_normalRank_eq_one {F : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)}
    (hdet : F.det = 0) (hne : F 0 1 ≠ 0) : normalRank F = 1 := by
  refine le_antisymm ?_ ?_
  · rw [normalRank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    by_cases hr : Function.Injective r
    · by_cases hc : Function.Injective c
      · let σ₁ : Equiv.Perm (Fin 2) :=
          Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
        let σ₂ : Equiv.Perm (Fin 2) :=
          Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)
        have hsub : F.submatrix r c = (F.submatrix σ₁ id).submatrix id σ₂ := by ext i j; rfl
        rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
          Matrix.det_transpose, Matrix.det_permute, hdet, mul_zero, mul_zero]
      · obtain ⟨j₁, j₂, hj, hne'⟩ := Function.not_injective_iff.mp hc
        exact Matrix.det_zero_of_column_eq hne' fun i ↦ congrArg (F (r i)) hj
    · obtain ⟨i₁, i₂, hi, hne'⟩ := Function.not_injective_iff.mp hr
      exact Matrix.det_zero_of_row_eq hne' (funext fun j ↦ congrArg (fun x ↦ F x (c j)) hi)
  · rw [le_normalRank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    rw [Matrix.det_unique]
    exact hne

private lemma eval_zero_mem_minorIdeal_one {F : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)}
    (h0 : ∀ i j, MvPolynomial.eval (0 : Fin 2 → ℚ) (F i j) = 0)
    {p : MvPolynomial (Fin 2) ℚ} (hp : p ∈ F.minorIdeal 1) :
    MvPolynomial.eval (0 : Fin 2 → ℚ) p = 0 := by
  have hle : F.minorIdeal 1 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
    rw [minorIdeal_le_iff]
    intro r c
    rw [RingHom.mem_ker, Matrix.det_unique, Matrix.submatrix_apply]
    exact h0 (r 0) (c 0)
  exact RingHom.mem_ker.mp (hle hp)

/-- Positive rank-`1` `2 × 2` Wang–Feng and ZLP left-annihilator witness over `ℚ[X₀, X₁]`:
`F = (X₀ + X₁) • ![![X₀ * X₁, X₀ * (X₁ + 1)], ![(X₀ + 1) * X₁, (X₀ + 1) * (X₁ + 1)]]` has
normal rank `1`, nontrivial `1 × 1` minor GCD `X₀ + X₁`, unit reduced minor ideal
`reducedMinorIdeal F 1 = ⊤`, explicit right-ZLP factorization `F = G * F₁`, dual left-ZRP
factorization `F = G' * F₁'`, and ZLP left annihilator `H = !![-(X₀ + 1), X₀]` with `H * F = 0`.
-/
private theorem wang_feng_witness_two_two_rat :
    let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let d : MvPolynomial (Fin 2) ℚ := x0 + x1
    let F : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      d • Matrix.of ![![x0 * x1, x0 * (x1 + 1)], ![(x0 + 1) * x1, (x0 + 1) * (x1 + 1)]]
    let G : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ) :=
      d • Matrix.of ![![x0], ![x0 + 1]]
    let F₁ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) := Matrix.of ![![x1, x1 + 1]]
    let G' : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ) := Matrix.of ![![x0], ![x0 + 1]]
    let F₁' : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      d • Matrix.of ![![x1, x1 + 1]]
    let H : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) := Matrix.of ![![-(x0 + 1), x0]]
    normalRank F = 1 ∧ F.IsMinorGCD 1 d ∧ reducedMinorIdeal F 1 = ⊤ ∧
      F = G * F₁ ∧ IsZeroLeftPrime F₁ ∧
      F = G' * F₁' ∧ IsZeroLeftPrime G'ᵀ ∧
      IsZeroLeftPrime H ∧ H * F = 0 := by
  intro x0 x1 d F G F₁ G' F₁' H
  have hFdet : F.det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [F, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hF01 : F 0 1 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, (1 : ℚ)]) h0
    simp [F, d, x0, x1] at hev
  have hrank : normalRank F = 1 := two_by_two_normalRank_eq_one hFdet hF01
  have hd0 : d ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, (0 : ℚ)]) h0
    simp [d, x0, x1] at hev
  have hgcd : F.IsMinorGCD 1 d := by
    refine ⟨fun ⟨r, c⟩ ↦ ?_, fun g hg ↦ ?_⟩
    · rw [Matrix.det_unique, Matrix.submatrix_apply]
      exact ⟨(Matrix.of ![![x0 * x1, x0 * (x1 + 1)],
        ![(x0 + 1) * x1, (x0 + 1) * (x1 + 1)]]) (r 0) (c 0), rfl⟩
    · have h00 : g ∣ F 0 0 := by simpa [F] using hg (fun _ ↦ 0, fun _ ↦ 0)
      have h01 : g ∣ F 0 1 := by simpa [F] using hg (fun _ ↦ 0, fun _ ↦ 1)
      have h10 : g ∣ F 1 0 := by simpa [F] using hg (fun _ ↦ 1, fun _ ↦ 0)
      have h11 : g ∣ F 1 1 := by simpa [F] using hg (fun _ ↦ 1, fun _ ↦ 1)
      have hdiff0 : g ∣ F 0 1 - F 0 0 := dvd_sub h01 h00
      have hdiff1 : g ∣ F 1 1 - F 1 0 := dvd_sub h11 h10
      have hcomb : (F 1 1 - F 1 0) - (F 0 1 - F 0 0) = d := by
        simp only [F, d, x0, x1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [← hcomb]
      exact dvd_sub hdiff1 hdiff0
  have hred : reducedMinorIdeal F 1 = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hm00 : x0 * x1 ∈ reducedMinorIdeal F 1 :=
      mem_reducedMinorIdeal_of_mul_eq hgcd hd0 (fun _ ↦ 0) (fun _ ↦ 0) (by
        rw [Matrix.det_unique, Matrix.submatrix_apply]; simp [F, d, x0, x1])
    have hm01 : x0 * (x1 + 1) ∈ reducedMinorIdeal F 1 :=
      mem_reducedMinorIdeal_of_mul_eq hgcd hd0 (fun _ ↦ 0) (fun _ ↦ 1) (by
        rw [Matrix.det_unique, Matrix.submatrix_apply]; simp [F, d, x0, x1])
    have hm10 : (x0 + 1) * x1 ∈ reducedMinorIdeal F 1 :=
      mem_reducedMinorIdeal_of_mul_eq hgcd hd0 (fun _ ↦ 1) (fun _ ↦ 0) (by
        rw [Matrix.det_unique, Matrix.submatrix_apply]; simp [F, d, x0, x1])
    have hm11 : (x0 + 1) * (x1 + 1) ∈ reducedMinorIdeal F 1 :=
      mem_reducedMinorIdeal_of_mul_eq hgcd hd0 (fun _ ↦ 1) (fun _ ↦ 1) (by
        rw [Matrix.det_unique, Matrix.submatrix_apply]; simp [F, d, x0, x1])
    have h1eq : (1 : MvPolynomial (Fin 2) ℚ) =
        ((x0 + 1) * (x1 + 1) - (x0 + 1) * x1) - (x0 * (x1 + 1) - x0 * x1) := by ring
    rw [h1eq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hm11 hm10) (Submodule.sub_mem _ hm01 hm00)
  have hFG : F = G * F₁ := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
    · simp [F, G, F₁, Matrix.mul_apply]
      ring
  have hF₁_zlp : IsZeroLeftPrime F₁ := by
    refine isZeroLeftPrime_of_mul_eq_one (B := Matrix.of ![![-1], ![1]]) ?_
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [F₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hFG' : F = G' * F₁' := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
    · simp [F, G', F₁', Matrix.mul_apply]
      ring
  have hG'T_zlp : IsZeroLeftPrime G'ᵀ := by
    refine isZeroLeftPrime_of_mul_eq_one (B := Matrix.of ![![-1], ![1]]) ?_
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [G', Matrix.mul_apply, Fin.sum_univ_two]
  have hH_zlp : IsZeroLeftPrime H := by
    refine isZeroLeftPrime_of_mul_eq_one (B := Matrix.of ![![-1], ![-1]]) ?_
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hHF : H * F = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j <;>
    · simp [H, F, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  exact ⟨hrank, hgcd, hred, hFG, hF₁_zlp, hFG', hG'T_zlp, hH_zlp, hHF⟩

/-- Full-row-rank `2 × 3` Liu–Li–Zheng zero-prime factorization witness over `ℚ[X₀, X₁]`:
`F₀ = ![![X₀, X₀ * X₁, 0], ![0, X₀, X₀^2]]` has normal rank `2`, minor GCD `X₀^2`, unit reduced
minor ideal `reducedMinorIdeal F₀ 2 = ⊤`, and factors as `F₀ = G₀ * F₀₁` with `G₀.det = X₀^2` and
`F₀₁` zero-left-prime. -/
private theorem liu_zpf_witness_two_three_rat :
    let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let F₀ : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![x0, x0 * x1, 0], ![0, x0, x0 ^ 2]]
    let G₀ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![x0, 0], ![0, x0]]
    let F₀₁ : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![1, x1, 0], ![0, 1, x0]]
    normalRank F₀ = 2 ∧ reducedMinorIdeal F₀ 2 = ⊤ ∧ F₀ = G₀ * F₀₁ ∧
      IsZeroLeftPrime F₀₁ ∧ F₀.IsMinorGCD 2 G₀.det ∧ G₀.det = x0 ^ 2 := by
  intro x0 x1 F₀ G₀ F₀₁
  have hfac : F₀ = G₀ * F₀₁ := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
    · simp [F₀, G₀, F₀₁, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hF₀₁_zlp : IsZeroLeftPrime F₀₁ := by
    refine isZeroLeftPrime_of_mul_eq_one
      (B := Matrix.of ![![1, -x1], ![0, 1], ![0, 0]]) ?_
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
    · simp [F₀₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hG₀_det : G₀.det = x0 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [G₀]
    ring
  have hdet_ne : G₀.det ≠ 0 := by
    rw [hG₀_det]
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
  have hrank : normalRank F₀ = 2 := by
    refine le_antisymm (by simpa using normalRank_le_card_rows F₀) ?_
    rw [le_normalRank_iff_exists_det_submatrix_ne_zero]
    let eCol : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
    refine ⟨Function.Embedding.refl _, eCol, ?_⟩
    have hsub : F₀.submatrix (Function.Embedding.refl _) eCol =
        G₀ * Matrix.of ![![1, x1], ![0, 1]] := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
      · simp [F₀, G₀, eCol, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hsub, Matrix.det_mul]
    have hunit_det : (Matrix.of ![![1, x1], ![0, 1]]).det = 1 := by
      rw [Matrix.det_fin_two]
      simp
    rw [hunit_det, mul_one]
    exact hdet_ne
  obtain ⟨hgcd, _, hred⟩ := isMinorGCD_det_of_mul_zeroLeftPrime hfac hF₀₁_zlp hrank
  exact ⟨hrank, hred, hfac, hF₀₁_zlp, hgcd, hG₀_det⟩

private lemma not_x0_dvd_x1_rat :
    ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 1 :=
  fun ⟨_, hq⟩ ↦ by
    have h01 := congrArg (MvPolynomial.eval ![0, (1 : ℚ)]) hq
    simp at h01

private lemma not_x1_dvd_x0_rat :
    ¬ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 0 :=
  fun ⟨_, hq⟩ ↦ by
    have h01 := congrArg (MvPolynomial.eval ![1, (0 : ℚ)]) hq
    simp at h01

private lemma not_zlp_right_factor_witness :
    let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let F' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![x0 * x1, x0 ^ 2], ![x1 ^ 2, x0 * x1]]
    ¬ ∃ (G₁ : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ))
        (F₂ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ)),
      F' = G₁ * F₂ ∧ IsZeroLeftPrime F₂ := by
  intro x0 x1 F' ⟨G₁, F₂, hfac, hF₂⟩
  obtain ⟨S, hS⟩ := hF₂.exists_mul_eq_one
  let g₁ := G₁ 0 0
  let f₁ := F₂ 0 0
  let f₂ := F₂ 0 1
  let s₁ := S 0 0
  let s₂ := S 1 0
  have hbez : f₁ * s₁ + f₂ * s₂ = 1 := by
    have h00 := congrFun (congrFun hS 0) 0
    simpa [f₁, f₂, s₁, s₂, Matrix.mul_apply, Fin.sum_univ_two] using h00
  have h00 : g₁ * f₁ = x0 * x1 := by
    have h := congrFun (congrFun hfac 0) 0
    simpa [F', g₁, f₁, Matrix.mul_apply, Fin.sum_univ_one] using h.symm
  have h01 : g₁ * f₂ = x0 ^ 2 := by
    have h := congrFun (congrFun hfac 0) 1
    simpa [F', g₁, f₂, Matrix.mul_apply, Fin.sum_univ_one] using h.symm
  let u₁ := x1 * s₁ + x0 * s₂
  have hg₁ : g₁ = x0 * u₁ := by
    calc
      g₁ = g₁ * (f₁ * s₁ + f₂ * s₂) := by rw [hbez, mul_one]
      _ = (g₁ * f₁) * s₁ + (g₁ * f₂) * s₂ := by ring
      _ = (x0 * x1) * s₁ + x0 ^ 2 * s₂ := by rw [h00, h01]
      _ = x0 * u₁ := by dsimp [u₁]; ring
  have hu₁f₁ : u₁ * f₁ = x1 := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) <| by
    calc
      x0 * (u₁ * f₁) = g₁ * f₁ := by rw [hg₁]; ring
      _ = x0 * x1 := h00
  have hu₁f₂ : u₁ * f₂ = x0 := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) <| by
    calc
      x0 * (u₁ * f₂) = g₁ * f₂ := by rw [hg₁]; ring
      _ = x0 * x0 := by rw [h01, sq]
  obtain ⟨c, hc_unit, hcu | hcu⟩ :=
      (MvPolynomial.dvd_X_iff_exists (i := 0) (p := u₁)).mp
        ⟨f₂, by simpa [x0, eq_comm] using hu₁f₂⟩
  · have hf₁0 : MvPolynomial.eval (0 : Fin 2 → ℚ) f₁ = 0 := by
      have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hu₁f₁
      rw [map_mul, hcu] at hev
      simp only [MvPolynomial.eval_C, x1, MvPolynomial.eval_X, Pi.zero_apply] at hev
      exact (mul_eq_zero.mp hev).resolve_left hc_unit.ne_zero
    have hf₂0 : MvPolynomial.eval (0 : Fin 2 → ℚ) f₂ = 0 := by
      have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hu₁f₂
      rw [map_mul, hcu] at hev
      simp only [MvPolynomial.eval_C, x0, MvPolynomial.eval_X, Pi.zero_apply] at hev
      exact (mul_eq_zero.mp hev).resolve_left hc_unit.ne_zero
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hbez
    rw [map_add, map_mul, map_mul, hf₁0, hf₂0] at hev
    simp at hev
  · have hdvd : x0 ∣ x1 := by
      refine ⟨MvPolynomial.C c * f₁, ?_⟩
      rw [← hu₁f₁, hcu, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      ring
    exact not_x0_dvd_x1_rat hdvd

private lemma not_zrp_left_factor_witness :
    let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let F' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![x0 * x1, x0 ^ 2], ![x1 ^ 2, x0 * x1]]
    ¬ ∃ (G₁ : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ))
        (F₂ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ)),
      F' = G₁ * F₂ ∧ IsZeroLeftPrime G₁ᵀ := by
  intro x0 x1 F' ⟨G₁, F₂, hfac, hG₁⟩
  obtain ⟨S, hS⟩ := hG₁.exists_mul_eq_one
  let g₁ := G₁ 0 0
  let g₂ := G₁ 1 0
  let f₂ := F₂ 0 1
  let s₁ := S 0 0
  let s₂ := S 1 0
  have hbez : g₁ * s₁ + g₂ * s₂ = 1 := by
    have h00 := congrFun (congrFun hS 0) 0
    simpa [g₁, g₂, s₁, s₂, Matrix.mul_apply, Fin.sum_univ_two] using h00
  have h01 : g₁ * f₂ = x0 ^ 2 := by
    have h := congrFun (congrFun hfac 0) 1
    simpa [F', g₁, f₂, Matrix.mul_apply, Fin.sum_univ_one] using h.symm
  have h11 : g₂ * f₂ = x0 * x1 := by
    have h := congrFun (congrFun hfac 1) 1
    simpa [F', g₂, f₂, Matrix.mul_apply, Fin.sum_univ_one] using h.symm
  let v₁ := x0 * s₁ + x1 * s₂
  have hf₂ : f₂ = x0 * v₁ := by
    calc
      f₂ = (g₁ * s₁ + g₂ * s₂) * f₂ := by rw [hbez, one_mul]
      _ = (g₁ * f₂) * s₁ + (g₂ * f₂) * s₂ := by ring
      _ = x0 ^ 2 * s₁ + (x0 * x1) * s₂ := by rw [h01, h11]
      _ = x0 * v₁ := by dsimp [v₁]; ring
  have hg₁v₁ : g₁ * v₁ = x0 := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) <| by
    calc
      x0 * (g₁ * v₁) = g₁ * f₂ := by rw [hf₂]; ring
      _ = x0 * x0 := by rw [h01, sq]
  have hg₂v₁ : g₂ * v₁ = x1 := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) <| by
    calc
      x0 * (g₂ * v₁) = g₂ * f₂ := by rw [hf₂]; ring
      _ = x0 * x1 := h11
  obtain ⟨c, hc_unit, hcv | hcv⟩ :=
      (MvPolynomial.dvd_X_iff_exists (i := 0) (p := v₁)).mp ⟨g₁, by rw [mul_comm, hg₁v₁]⟩
  · have hg₁0 : MvPolynomial.eval (0 : Fin 2 → ℚ) g₁ = 0 := by
      have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hg₁v₁
      rw [map_mul, hcv] at hev
      simp only [MvPolynomial.eval_C, x0, MvPolynomial.eval_X, Pi.zero_apply] at hev
      exact (mul_eq_zero.mp hev).resolve_right hc_unit.ne_zero
    have hg₂0 : MvPolynomial.eval (0 : Fin 2 → ℚ) g₂ = 0 := by
      have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hg₂v₁
      rw [map_mul, hcv] at hev
      simp only [MvPolynomial.eval_C, x1, MvPolynomial.eval_X, Pi.zero_apply] at hev
      exact (mul_eq_zero.mp hev).resolve_right hc_unit.ne_zero
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hbez
    rw [map_add, map_mul, map_mul, hg₁0, hg₂0] at hev
    simp at hev
  · have hdvd : x0 ∣ x1 := by
      refine ⟨MvPolynomial.C c * g₂, ?_⟩
      rw [← hg₂v₁, hcv, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      ring
    exact not_x0_dvd_x1_rat hdvd

private lemma not_zlp_left_annihilator_witness :
    let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let F' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![x0 * x1, x0 ^ 2], ![x1 ^ 2, x0 * x1]]
    ¬ ∃ H' : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ),
      IsZeroLeftPrime H' ∧ H' * F' = 0 := by
  intro x0 x1 F' ⟨H', hH', hH'F⟩
  obtain ⟨S, hS⟩ := hH'.exists_mul_eq_one
  let h₁ := H' 0 0
  let h₂ := H' 0 1
  have hbez : h₁ * S 0 0 + h₂ * S 1 0 = 1 := by
    have h00 := congrFun (congrFun hS 0) 0
    simpa [h₁, h₂, Matrix.mul_apply, Fin.sum_univ_two] using h00
  have hcol1 : h₁ * x0 ^ 2 + h₂ * (x0 * x1) = 0 := by
    have h01 := congrFun (congrFun hH'F 0) 1
    simpa [h₁, h₂, F', Matrix.mul_apply, Fin.sum_univ_two] using h01
  have hrel : h₁ * x0 = -(h₂ * x1) := by
    have hmul : x0 * (h₁ * x0 + h₂ * x1) = 0 := by
      calc
        x0 * (h₁ * x0 + h₂ * x1) = h₁ * x0 ^ 2 + h₂ * (x0 * x1) := by ring
        _ = 0 := hcol1
    have hsum0 : h₁ * x0 + h₂ * x1 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero 0)
    exact eq_neg_of_add_eq_zero_left hsum0
  have hx0_dvd_h2 : x0 ∣ h₂ := by
    have hdvd : x0 ∣ h₂ * x1 := by
      refine ⟨-h₁, ?_⟩
      calc
        h₂ * x1 = -(-(h₂ * x1)) := by ring
        _ = -(h₁ * x0) := by rw [← hrel]
        _ = x0 * -h₁ := by ring
    exact (MvPolynomial.prime_X.dvd_or_dvd hdvd).resolve_right not_x0_dvd_x1_rat
  have hx1_dvd_h1 : x1 ∣ h₁ := by
    have hdvd : x1 ∣ h₁ * x0 := ⟨-h₂, by rw [hrel]; ring⟩
    exact (MvPolynomial.prime_X.dvd_or_dvd hdvd).resolve_right not_x1_dvd_x0_rat
  obtain ⟨q₁, hq₁⟩ := hx1_dvd_h1
  obtain ⟨q₂, hq₂⟩ := hx0_dvd_h2
  rw [hq₁, hq₂] at hbez
  have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hbez
  simp [x0, x1] at hev

/-- Negative separation witness over `ℚ[X₀, X₁]`: the rank-`1` matrix
`F' = ![![X₀ * X₁, X₀^2], ![X₁^2, X₀ * X₁]]` satisfies `normalRank F' = 1` and `F'.IsMinorGCD 1 1`,
yet `reducedMinorIdeal F' 1 ≠ ⊤` (contained in `(X₀, X₁)`). Consequently `F'` admits no
factorization `F' = G₁ * F₂` with `F₂` zero-left-prime (nor with `G₁ᵀ` zero-left-prime) and admits
no zero-left-prime left annihilator `H' * F' = 0`. -/
private theorem not_factorable_witness_two_two_rat :
    let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let F' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![x0 * x1, x0 ^ 2], ![x1 ^ 2, x0 * x1]]
    normalRank F' = 1 ∧ F'.IsMinorGCD 1 1 ∧ reducedMinorIdeal F' 1 ≠ ⊤ ∧
      (¬ ∃ (G₁ : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ))
          (F₂ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ)),
        F' = G₁ * F₂ ∧ IsZeroLeftPrime F₂) ∧
      (¬ ∃ (G₁ : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ))
          (F₂ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ)),
        F' = G₁ * F₂ ∧ IsZeroLeftPrime G₁ᵀ) ∧
      (¬ ∃ H' : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ),
        IsZeroLeftPrime H' ∧ H' * F' = 0) := by
  intro x0 x1 F'
  have hF'det : F'.det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [F', Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hF'01 : F' 0 1 ≠ 0 := by simp [F', x0]
  have hrank : normalRank F' = 1 := two_by_two_normalRank_eq_one hF'det hF'01
  have hx0_prime : Prime x0 := MvPolynomial.prime_X
  have hgcd : F'.IsMinorGCD 1 1 := by
    refine ⟨fun _ ↦ one_dvd _, fun d hd ↦ ?_⟩
    have hd01 : d ∣ x0 ^ 2 := by simpa [F'] using hd (fun _ ↦ 0, fun _ ↦ 1)
    have hd10 : d ∣ x1 ^ 2 := by simpa [F'] using hd (fun _ ↦ 1, fun _ ↦ 0)
    have hx0_ndvd_d : ¬ x0 ∣ d := fun h ↦
      not_x0_dvd_x1_rat (hx0_prime.dvd_of_dvd_pow (h.trans hd10))
    rcases (dvd_prime_pow hx0_prime 2).mp hd01 with ⟨k, _, u, hu⟩
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
      have hx0_dvd_du : x0 ∣ d * (u : MvPolynomial (Fin 2) ℚ) := by
        rw [hu]
        exact dvd_trans (by simp) (pow_dvd_pow x0 hk1)
      exact hx0_ndvd_d ((IsUnit.dvd_mul_right u.isUnit).mp hx0_dvd_du)
    rw [hk0, pow_zero] at hu
    exact ⟨(u : MvPolynomial (Fin 2) ℚ), hu.symm⟩
  have hred_ne : reducedMinorIdeal F' 1 ≠ ⊤ := by
    rw [reducedMinorIdeal_eq_minorIdeal_of_isMinorGCD_one hgcd]
    intro htop
    have h0 : ∀ i j : Fin 2, MvPolynomial.eval (0 : Fin 2 → ℚ) (F' i j) = 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [F', x0, x1]
    have hev := eval_zero_mem_minorIdeal_one h0 (p := 1) (htop ▸ Submodule.mem_top)
    simp at hev
  exact ⟨hrank, hgcd, hred_ne, not_zlp_right_factor_witness,
    not_zrp_left_factor_witness, not_zlp_left_annihilator_witness⟩

end Witnesses

end PaperLib.Matrix
