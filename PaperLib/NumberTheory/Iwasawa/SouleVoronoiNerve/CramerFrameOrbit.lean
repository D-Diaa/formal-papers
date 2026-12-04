module

public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Norm-Bounded Algebraic Integers, Hermite–Cramer Frames, and $\ell$-Adic Chain Torsion

Following Hermite (*J. Reine Angew. Math.* **40**, 1850), Voronoï (*J. Reine Angew. Math.* **133**,
1908), Gabber–Soulé (*Duke Math. J.* **97**, 1999, §1.2), and Ash (*Math. Ann.* **225**, 1977),
this module proves three ingredients for Voronoï nerve complexes over $\mathcal{O}_F$:
1. `#(normBddInts F K) ≤ (6 K)^{3 [F : ℚ]^2}` ($K \ge 1$) and
   $a \mid \mathrm{N}_{F / \mathbb{Q}}(a)$.
2. `1 ≤ frameNorm F M ≤ frameDetCap F N`, `cramerNum` conjugate bounds, and row-span orbits.
3. Smith normal form comparison `Nat.card (padicHomology ℓ P) ≤ cokerCard P.inBdry` under
   `IsRatExact`.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.CramerFrameOrbit

open Finset Function Matrix Module NumberField Submodule
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open scoped Matrix Pointwise nonZeroDivisors ComplexOrder

universe u

/-! ### 1. Norm-Bounded Algebraic Integers and Norm Self-Divisibility -/

/-- Set of algebraic integers $a \in \mathcal{O}_F$ whose complex embeddings satisfy
$\|\sigma(a)\| \le B$ for every $\sigma : F \to+* \mathbb{C}$. -/
@[expose]
def normBddInts (F : Type u) [Field F] (B : ℝ) : Set (𝓞 F) :=
  {a : 𝓞 F | ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F a)‖ ≤ B}

/-- Membership characterization of `normBddInts F B`. -/
theorem mem_normBddInts_iff (F : Type u) [Field F] (B : ℝ) (a : 𝓞 F) :
    a ∈ normBddInts F B ↔ ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F a)‖ ≤ B :=
  Iff.rfl

/-- Zero belongs to `normBddInts F B` whenever $0 \le B$. -/
theorem zero_mem_normBddInts (F : Type u) [Field F] {B : ℝ} (hB : 0 ≤ B) :
    (0 : 𝓞 F) ∈ normBddInts F B :=
  fun _ ↦ by simpa using hB

/-- Unity belongs to `normBddInts F B` whenever $1 \le B$. -/
theorem one_mem_normBddInts (F : Type u) [Field F] {B : ℝ} (hB : 1 ≤ B) :
    (1 : 𝓞 F) ∈ normBddInts F B :=
  fun _ ↦ by simpa using hB

/-- When $B < 0$, `normBddInts F B` is empty. -/
theorem not_mem_normBddInts_neg (F : Type u) [Field F] [NumberField F] {B : ℝ} (hB : B < 0)
    (a : 𝓞 F) :
    a ∉ normBddInts F B := by
  intro ha
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  linarith [ha σ₀, norm_nonneg (σ₀ (algebraMap (𝓞 F) F a))]

/-- **Basis-Independent Cardinality Bound for Norm-Bounded Algebraic Integers**: for every number
field $F$ of degree $d = [F : \mathbb{Q}]$ and every integer $K \ge 1$, `normBddInts F (K : ℝ)` is
finite and has cardinality at most $(6 K)^{3 d^2}$. -/
theorem ncard_normBddInts_nat_le (F : Type u) [Field F] [NumberField F] {K : ℕ} (hK : 1 ≤ K) :
    (normBddInts F (K : ℝ)).Finite ∧
      (normBddInts F (K : ℝ)).ncard ≤ (6 * K) ^ (3 * (Module.finrank ℚ F) ^ 2) := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let M : ℕ := (2 * K) ^ d
  have hM_pos : 1 ≤ M := Nat.one_le_pow d (2 * K) (by omega)
  let box : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let coeffSpace := Fin (d + 1) → box
  let polyOf : coeffSpace → Polynomial ℤ := fun c ↦
    ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c i).1
  let rootsOf : coeffSpace → Finset F := fun c ↦
    if polyOf c = 0 then ∅
    else ((polyOf c).map (algebraMap ℤ F)).roots.toFinset
  let allRoots : Finset F := Finset.univ.biUnion rootsOf
  have himg_sub : (algebraMap (𝓞 F) F) '' normBddInts F (K : ℝ) ⊆ (allRoots : Set F) := by
    rintro _ ⟨a, ha, rfl⟩
    let x : F := algebraMap (𝓞 F) F a
    have hx_int : IsIntegral ℤ x := IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral a)
    let pZ : Polynomial ℤ := minpoly ℤ x
    have hpQ : minpoly ℚ x = pZ.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx_int
    have hdegQ : (minpoly ℚ x).natDegree ≤ d := minpoly.natDegree_le x
    have hdegZ : pZ.natDegree ≤ d := by
      rwa [hpQ, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
        at hdegQ
    have hcoeff_le : ∀ i : ℕ, pZ.coeff i ∈ box := by
      intro i
      have hbnd := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) ha i
      have hcoeff_eq : ‖(minpoly ℚ x).coeff i‖ = |(pZ.coeff i : ℝ)| := by
        rw [hpQ, Polynomial.coeff_map, eq_intCast, ← Rat.norm_cast_real, Rat.cast_intCast,
          Real.norm_eq_abs]
      rw [hcoeff_eq, max_eq_left (by exact_mod_cast hK : (1 : ℝ) ≤ (K : ℝ))] at hbnd
      have hchoose : (d.choose (d / 2) : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.choose_le_two_pow d (d / 2)
      have hM_real : (K : ℝ) ^ d * (d.choose (d / 2) : ℝ) ≤ (M : ℝ) := by
        calc (K : ℝ) ^ d * (d.choose (d / 2) : ℝ)
            ≤ (K : ℝ) ^ d * (2 : ℝ) ^ d :=
              mul_le_mul_of_nonneg_left hchoose (by positivity)
          _ = ((2 * K : ℕ) : ℝ) ^ d := by
              push_cast
              ring
          _ = (M : ℝ) := by simp [M]
      have habsR : |(pZ.coeff i : ℝ)| ≤ (M : ℝ) := hbnd.trans hM_real
      have habsZ : |pZ.coeff i| ≤ (M : ℤ) := by exact_mod_cast habsR
      exact Finset.mem_Icc.mpr (abs_le.mp habsZ)
    let c₀ : coeffSpace := fun i ↦ ⟨pZ.coeff i, hcoeff_le i⟩
    have hpoly_eq : polyOf c₀ = pZ := by
      ext n
      change (Polynomial.lcoeff ℤ n) (∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c₀ i).1) =
        pZ.coeff n
      rw [map_sum]
      by_cases hn : n < d + 1
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [c₀]
        · intro j _ hjn
          have hne : (j : ℕ) ≠ n := fun h ↦ hjn (Fin.ext h)
          simp [Polynomial.coeff_monomial, hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        · symm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j _
          have hne : (j : ℕ) ≠ n := by omega
          simp [Polynomial.coeff_monomial, hne]
    have hpZ_ne : pZ ≠ 0 := (minpoly.monic hx_int).ne_zero
    have hpF_ne : pZ.map (algebraMap ℤ F) ≠ 0 :=
      Polynomial.map_monic_ne_zero (minpoly.monic hx_int)
    have hroot : x ∈ (pZ.map (algebraMap ℤ F)).roots := by
      rw [Polynomial.mem_roots hpF_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def, minpoly.aeval ℤ x]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨c₀, Finset.mem_univ c₀, ?_⟩
    simp only [rootsOf, hpoly_eq, hpZ_ne, ite_false, Multiset.mem_toFinset]
    exact hroot
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hfin_img : ((algebraMap (𝓞 F) F) '' normBddInts F (K : ℝ)).Finite :=
    allRoots.finite_toSet.subset himg_sub
  have hfin : (normBddInts F (K : ℝ)).Finite := hfin_img.of_finite_image hinj.injOn
  refine ⟨hfin, ?_⟩
  have hncard_img : (normBddInts F (K : ℝ)).ncard =
      ((algebraMap (𝓞 F) F) '' normBddInts F (K : ℝ)).ncard :=
    (Set.ncard_image_of_injective _ hinj).symm
  have hle_all : ((algebraMap (𝓞 F) F) '' normBddInts F (K : ℝ)).ncard ≤ allRoots.card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard himg_sub allRoots.finite_toSet
  have hall_le : allRoots.card ≤ Fintype.card coeffSpace * d := by
    calc allRoots.card
        ≤ ∑ c : coeffSpace, (rootsOf c).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : coeffSpace, d := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          dsimp only [rootsOf]
          split_ifs with hc
          · simp
          · calc ((polyOf c).map (algebraMap ℤ F)).roots.toFinset.card
                ≤ ((polyOf c).map (algebraMap ℤ F)).roots.card := Multiset.toFinset_card_le _
              _ ≤ ((polyOf c).map (algebraMap ℤ F)).natDegree := Polynomial.card_roots' _
              _ ≤ (polyOf c).natDegree := Polynomial.natDegree_map_le
              _ ≤ d := by
                  dsimp only [polyOf]
                  refine (Polynomial.natDegree_sum_le _ _).trans ?_
                  simp only [Finset.fold_max_le]
                  refine ⟨Nat.zero_le d, fun i _ ↦ ?_⟩
                  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)
      _ = Fintype.card coeffSpace * d := by simp
  have hbox_card : box.card = 2 * M + 1 := by
    simp [box]
    omega
  have hcs_card : Fintype.card coeffSpace = (2 * M + 1) ^ (d + 1) := by
    simp [coeffSpace, hbox_card]
  have h2M1 : 2 * M + 1 ≤ (6 * K) ^ d := by
    have h3 : 2 * M + 1 ≤ 3 * M := by omega
    have h3pow : 3 ≤ 3 ^ d := le_self_pow₀ (by norm_num) (by omega)
    calc 2 * M + 1
        ≤ 3 * M := h3
      _ ≤ 3 ^ d * (2 * K) ^ d := Nat.mul_le_mul h3pow le_rfl
      _ = (6 * K) ^ d := by
          rw [← mul_pow]
          ring_nf
  have hd_le : d ≤ (6 * K) ^ d := by
    have hlt : d ≤ 2 ^ d := d.lt_two_pow_self.le
    exact hlt.trans (Nat.pow_le_pow_left (by omega) d)
  calc (normBddInts F (K : ℝ)).ncard
      ≤ Fintype.card coeffSpace * d := hncard_img.trans_le (hle_all.trans hall_le)
    _ = (2 * M + 1) ^ (d + 1) * d := by rw [hcs_card]
    _ ≤ ((6 * K) ^ d) ^ (d + 1) * (6 * K) ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h2M1 (d + 1)) hd_le
    _ = (6 * K) ^ (d * (d + 1) + d) := by rw [← pow_mul, ← pow_add]
    _ ≤ (6 * K) ^ (3 * d ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        nlinarith

/-- Unconditional finiteness of `normBddInts F B` for every real threshold $B \in \mathbb{R}$. -/
theorem finite_normBddInts (F : Type u) [Field F] [NumberField F] (B : ℝ) :
    (normBddInts F B).Finite := by
  let K : ℕ := max 1 ⌈B⌉₊
  have hK : 1 ≤ K := le_max_left 1 _
  have hsub : normBddInts F B ⊆ normBddInts F (K : ℝ) := by
    intro a ha σ
    have hB_le : B ≤ (K : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
    exact (ha σ).trans hB_le
  exact (ncard_normBddInts_nat_le F hK).1.subset hsub

/-- **Adjugate Norm Self-Divisibility**: every algebraic integer $a \in \mathcal{O}_F$ divides its
integer norm $(\mathrm{N}_{F / \mathbb{Q}}(a) : \mathcal{O}_F)$ inside $\mathcal{O}_F$. -/
theorem self_dvd_int_norm (F : Type u) [Field F] [NumberField F] (a : 𝓞 F) :
    a ∣ (Algebra.norm ℤ a : 𝓞 F) := by
  let b := intBasis F
  let L := Algebra.leftMulMatrix b a
  let LO : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) (𝓞 F) :=
    Lᵀ.map (algebraMap ℤ (𝓞 F))
  have hmul_b : LO *ᵥ b = fun k ↦ a * b k := by
    funext k
    change (∑ l, (L l k : 𝓞 F) * b l) = a * b k
    have hrepr := b.sum_repr (a * b k)
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hrepr
    have hL : L l k = b.repr (a * b k) l := Algebra.leftMulMatrix_eq_repr_mul b a l k
    rw [hL, zsmul_eq_mul]
  have hadj := congrArg (fun v ↦ LO.adjugate *ᵥ v) hmul_b
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at hadj
  have hdet_eq : LO.det = (Algebra.norm ℤ a : 𝓞 F) := by
    have hm : LO = (algebraMap ℤ (𝓞 F)).mapMatrix Lᵀ := Matrix.ext fun _ _ ↦ rfl
    rw [hm, ← RingHom.map_det, det_transpose, ← Algebra.norm_eq_matrix_det b a]
    rfl
  rw [hdet_eq] at hadj
  have hdvd_b : ∀ k : Fin (Module.finrank ℚ F), a ∣ (Algebra.norm ℤ a : 𝓞 F) * b k := by
    intro k
    have hk := congrFun hadj k
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hk
    refine ⟨∑ l, LO.adjugate k l * b l, ?_⟩
    rw [hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hone := b.sum_repr (1 : 𝓞 F)
  have hnorm_eq : (Algebra.norm ℤ a : 𝓞 F) =
      ∑ k : Fin (Module.finrank ℚ F),
        (b.repr (1 : 𝓞 F) k : 𝓞 F) * ((Algebra.norm ℤ a : 𝓞 F) * b k) := by
    calc (Algebra.norm ℤ a : 𝓞 F)
        = (Algebra.norm ℤ a : 𝓞 F) * 1 := (mul_one _).symm
      _ = (Algebra.norm ℤ a : 𝓞 F) * ∑ k, b.repr (1 : 𝓞 F) k • b k := by
          conv_lhs => rw [← hone]
      _ = ∑ k, (b.repr (1 : 𝓞 F) k : 𝓞 F) * ((Algebra.norm ℤ a : 𝓞 F) * b k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [zsmul_eq_mul]
          ring
  rw [hnorm_eq]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hdvd_b k) _

/-- Every algebraic integer $a \in \mathcal{O}_F$ divides $(|\mathrm{N}_{F / \mathbb{Q}}(a)| :
\mathcal{O}_F)$ inside $\mathcal{O}_F$. -/
theorem self_dvd_natAbs_norm (F : Type u) [Field F] [NumberField F] (a : 𝓞 F) :
    a ∣ ((Algebra.norm ℤ a).natAbs : 𝓞 F) := by
  obtain ⟨q, hq⟩ := self_dvd_int_norm F a
  rcases Int.natAbs_eq (Algebra.norm ℤ a) with hpos | hneg
  · refine ⟨q, ?_⟩
    have hc : ((Algebra.norm ℤ a).natAbs : 𝓞 F) = (Algebra.norm ℤ a : 𝓞 F) := by
      rw [← Int.cast_natCast, ← hpos]
    exact hc.trans hq
  · refine ⟨-q, ?_⟩
    have hc : ((Algebra.norm ℤ a).natAbs : 𝓞 F) = -(Algebra.norm ℤ a : 𝓞 F) := by
      have hz : ((Algebra.norm ℤ a).natAbs : ℤ) = -Algebra.norm ℤ a := by omega
      rw [← Int.cast_natCast, hz, Int.cast_neg]
    rw [hc, hq, mul_neg]

/-! ### 2. Minimal-Frame Determinant Caps, Cramer Numerators, and Left $\mathrm{GL}_N$-Orbits -/

/-- Absolute integer norm $|\mathrm{N}_{F / \mathbb{Q}}(\det M)| \in \mathbb{N}$ of a square matrix
$M \in M_N(\mathcal{O}_F)$. -/
@[expose]
noncomputable def frameNorm (F : Type u) [Field F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) : ℕ :=
  (Algebra.norm ℤ M.det).natAbs

/-- Hermite–Hadamard minimal-frame determinant bound
$(d N)^{d N} |D_F|^N \in \mathbb{N}$ ($d = [F : \mathbb{Q}]$). -/
@[expose]
noncomputable def frameDetCap (F : Type u) [Field F] [NumberField F] (N : ℕ) : ℕ :=
  (Module.finrank ℚ F * N) ^ (Module.finrank ℚ F * N) * (NumberField.discr F).natAbs ^ N

private theorem mul_choose_self_dvd_norm (F : Type u) [Field F] [NumberField F] (a : 𝓞 F) :
    a * (self_dvd_natAbs_norm F a).choose = ((Algebra.norm ℤ a).natAbs : 𝓞 F) :=
  (self_dvd_natAbs_norm F a).choose_spec.symm

/-- Canonical $\mathrm{GL}_N(\mathcal{O}_F)$-invariant Cramer numerator
$u \in \mathcal{O}_F^N$ satisfying $M u = \mathrm{frameNorm}(F, M) \cdot v$. -/
@[expose]
noncomputable def cramerNum (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (v : Fin N → 𝓞 F) : Fin N → 𝓞 F :=
  (self_dvd_natAbs_norm F M.det).choose • (M.adjugate *ᵥ v)

/-- Strict positivity `1 ≤ frameDetCap F N` for every rank $N \in \mathbb{N}$. -/
theorem one_le_frameDetCap (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    1 ≤ frameDetCap F N := by
  unfold frameDetCap
  have hd : 1 ≤ (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  by_cases hN : N = 0
  · subst hN
    simp
  · have hm : 1 ≤ Module.finrank ℚ F * N :=
      Nat.mul_pos Module.finrank_pos (Nat.pos_of_ne_zero hN)
    exact Nat.mul_pos (Nat.one_le_pow _ _ hm) (Nat.one_le_pow _ _ hd)

/-- Natural-number power absorption `6 * frameDetCap F N ≤ (2 * |D_F|) ^ (5 * (d * N) ^ 2)` for
$1 \le N$. -/
theorem six_frameDetCap_le_pow (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    6 * frameDetCap F N ≤
      (2 * (NumberField.discr F).natAbs) ^ (5 * (Module.finrank ℚ F * N) ^ 2) := by
  let d : ℕ := Module.finrank ℚ F
  let m : ℕ := d * N
  let D : ℕ := (NumberField.discr F).natAbs
  let T : ℕ := 2 * D
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : 1 ≤ m := Nat.mul_pos hd hN
  have hD : 1 ≤ D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hT : 2 ≤ T := by omega
  have h6 : 6 ≤ T ^ 3 := by
    have h8 : 6 ≤ 2 ^ 3 := by norm_num
    exact h8.trans (Nat.pow_le_pow_left hT 3)
  have hm_pow : m ^ m ≤ T ^ (m ^ 2) := by
    have hm_le : m ≤ T ^ m := m.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hT m)
    calc m ^ m
        ≤ (T ^ m) ^ m := Nat.pow_le_pow_left hm_le m
      _ = T ^ (m ^ 2) := by rw [← pow_mul, sq]
  have hDN : D ^ N ≤ T ^ m := by
    have hDT : D ^ N ≤ T ^ N := Nat.pow_le_pow_left (by omega) N
    have hNm : N ≤ m := Nat.le_mul_of_pos_left N hd
    exact hDT.trans (Nat.pow_le_pow_right (by omega) hNm)
  calc 6 * frameDetCap F N
      = 6 * (m ^ m * D ^ N) := rfl
    _ = 6 * m ^ m * D ^ N := by ring
    _ ≤ T ^ 3 * T ^ (m ^ 2) * T ^ m :=
        Nat.mul_le_mul (Nat.mul_le_mul h6 hm_pow) hDN
    _ = T ^ (3 + m ^ 2 + m) := by rw [← pow_add, ← pow_add]
    _ ≤ T ^ (5 * m ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        nlinarith

/-- Nonzero determinant implies `1 ≤ frameNorm F M`. -/
theorem frameNorm_pos (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hdet : M.det ≠ 0) :
    1 ≤ frameNorm F M :=
  Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hdet)

/-- Left $\mathrm{GL}_N(\mathcal{O}_F)$-invariance of `frameNorm F M`. -/
@[scoped simp]
theorem frameNorm_gl_mul (F : Type u) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (M : Matrix (Fin N) (Fin N) (𝓞 F)) :
    frameNorm F (g.val * M) = frameNorm F M := by
  unfold frameNorm
  rw [det_mul, map_mul, Int.natAbs_mul]
  have hunit : IsUnit g.val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit g.det
  have hnorm_unit : IsUnit (Algebra.norm ℤ g.val.det) := hunit.map (Algebra.norm ℤ)
  have habs_one : (Algebra.norm ℤ g.val.det).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hnorm_unit
  rw [habs_one, one_mul]

private theorem posDef_det_re_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    0 ≤ (A.det).re := by
  have hpos := hA.det_pos
  rw [Complex.lt_def] at hpos
  simpa using hpos.1.le

private theorem normSq_det_embed_mul_le (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hcols : ∀ j : Fin N, M.col j ∈ archMinVecs F H)
    (σ : F →+* ℂ) :
    Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) * ((H σ).det).re ≤ (archMin F H) ^ N := by
  let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
  have hdet_map : (M.map φ).det = σ (algebraMap (𝓞 F) F M.det) := by
    have hm : M.map φ = φ.mapMatrix M := Matrix.ext fun _ _ ↦ rfl
    rw [hm, ← RingHom.map_det]
    rfl
  rw [← hdet_map]
  refine (normSq_det_mul_le_prod (hH.1 σ) (M.map φ)).trans ?_
  have hcol_le : ∀ j : Fin N,
      0 ≤ (star ((M.map φ).col j) ⬝ᵥ (H σ *ᵥ (M.map φ).col j)).re ∧
        (star ((M.map φ).col j) ⬝ᵥ (H σ *ᵥ (M.map φ).col j)).re ≤ archMin F H := by
    intro j
    have hsingle := single_re_le_archTraceEval F hH σ (M.col j)
    have hmin_eq : archTraceEval F H (M.col j) = archMin F H :=
      ((mem_archMinVecs_iff F H (M.col j)).mp (hcols j)).2
    have hcol_eq : (M.map φ).col j = fun i ↦ σ (algebraMap (𝓞 F) F (M.col j i)) :=
      funext fun _ ↦ rfl
    rw [hcol_eq]
    exact ⟨hsingle.1, hsingle.2.trans_eq hmin_eq⟩
  calc (∏ j : Fin N, (star ((M.map φ).col j) ⬝ᵥ (H σ *ᵥ (M.map φ).col j)).re)
      ≤ ∏ _ : Fin N, archMin F H := by
          gcongr with j
          · intro k _
            exact (hcol_le k).1
          · exact (hcol_le j).2
    _ = (archMin F H) ^ N := by simp

private theorem prod_normSq_det_eq_frameNorm_sq (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) :
    (∏ σ : F →+* ℂ, Complex.normSq (σ (algebraMap (𝓞 F) F M.det))) =
      ((frameNorm F M : ℝ) ^ 2) := by
  let e := RingHom.equivRatAlgHom F ℂ
  have hprod_emb : (∏ σ : F →+* ℂ, σ (algebraMap (𝓞 F) F M.det)) =
      algebraMap ℚ ℂ (Algebra.norm ℚ (algebraMap (𝓞 F) F M.det)) := by
    rw [← Equiv.prod_comp e.symm (fun σ : F →+* ℂ ↦ σ (algebraMap (𝓞 F) F M.det))]
    exact (Algebra.norm_eq_prod_embeddings ℚ ℂ (algebraMap (𝓞 F) F M.det)).symm
  rw [← map_prod Complex.normSq, hprod_emb]
  have hcoe_norm : Algebra.norm ℚ (algebraMap (𝓞 F) F M.det) =
      ((Algebra.norm ℤ M.det : ℤ) : ℚ) :=
    (Algebra.coe_norm_int M.det).symm
  rw [hcoe_norm]
  have hcast_c : (algebraMap ℚ ℂ ((Algebra.norm ℤ M.det : ℤ) : ℚ)) =
      ((Algebra.norm ℤ M.det : ℤ) : ℂ) := by simp
  rw [hcast_c, Complex.normSq_intCast]
  unfold frameNorm
  rcases Int.natAbs_eq (Algebra.norm ℤ M.det) with hpos | hneg
  · have hc : ((Algebra.norm ℤ M.det : ℤ) : ℝ) = ((Algebra.norm ℤ M.det).natAbs : ℝ) := by
      conv_lhs => rw [hpos, Int.cast_natCast]
    rw [hc]
    ring
  · have hc : ((Algebra.norm ℤ M.det : ℤ) : ℝ) = -((Algebra.norm ℤ M.det).natAbs : ℝ) := by
      conv_lhs => rw [hneg, Int.cast_neg, Int.cast_natCast]
    rw [hc]
    ring

/-- **Hermite–Hadamard Minimal-Frame Determinant Theorem**: for $1 \le N$, any archimedean metric
$H$, and any nonsingular matrix $M \in M_N(\mathcal{O}_F)$ with columns in `archMinVecs F H`,
`1 ≤ frameNorm F M ≤ frameDetCap F N`. -/
theorem frameNorm_le_cap (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N)
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hcols : ∀ j : Fin N, M.col j ∈ archMinVecs F H)
    (hdet : M.det ≠ 0) :
    1 ≤ frameNorm F M ∧ frameNorm F M ≤ frameDetCap F N := by
  have hpos := frameNorm_pos F hdet
  refine ⟨hpos, ?_⟩
  have hdet_pos := archDetProd_pos F hH
  have hprod_le : ((frameNorm F M : ℝ) ^ 2) * archDetProd F H ≤
      (archMin F H) ^ (Module.finrank ℚ F * N) := by
    rw [← prod_normSq_det_eq_frameNorm_sq]
    change (∏ σ : F →+* ℂ, Complex.normSq (σ (algebraMap (𝓞 F) F M.det))) *
        (∏ σ : F →+* ℂ, ((H σ).det).re) ≤ _
    rw [← Finset.prod_mul_distrib]
    calc (∏ σ : F →+* ℂ, Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) * ((H σ).det).re)
        ≤ ∏ _ : F →+* ℂ, (archMin F H) ^ N := by
            gcongr with σ
            · intro τ _
              exact mul_nonneg (Complex.normSq_nonneg _) (posDef_det_re_nonneg (hH.1 τ))
            · exact normSq_det_embed_mul_le F hH hcols σ
      _ = (archMin F H) ^ (Module.finrank ℚ F * N) := by
            rw [Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card F ℂ, ← pow_mul,
              mul_comm]
  have hherm := archMin_pow_le_discr_mul_det F hN hH
  have hcomb : ((frameNorm F M : ℝ) ^ 2) * archDetProd F H ≤
      (frameDetCap F N : ℝ) * archDetProd F H := by
    refine hprod_le.trans (hherm.trans_eq ?_)
    unfold frameDetCap
    push_cast
    ring
  have hsq_le : (frameNorm F M : ℝ) ^ 2 ≤ (frameDetCap F N : ℝ) :=
    le_of_mul_le_mul_right hcomb hdet_pos
  have hsq_nat : (frameNorm F M) ^ 2 ≤ frameDetCap F N := by exact_mod_cast hsq_le
  have hself_le_sq : frameNorm F M ≤ (frameNorm F M) ^ 2 := by nlinarith
  exact hself_le_sq.trans hsq_nat

/-- Defining linear equation `M *ᵥ cramerNum F M v = (frameNorm F M : 𝓞 F) • v`. -/
theorem mulVec_cramerNum (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (v : Fin N → 𝓞 F) :
    M *ᵥ cramerNum F M v = (frameNorm F M : 𝓞 F) • v := by
  unfold cramerNum frameNorm
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
    mul_comm (self_dvd_natAbs_norm F M.det).choose M.det, mul_choose_self_dvd_norm]

/-- Uniqueness of `cramerNum F M v` whenever $\det M \ne 0$. -/
theorem cramerNum_unique (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hdet : M.det ≠ 0) {v u : Fin N → 𝓞 F}
    (hu : M *ᵥ u = (frameNorm F M : 𝓞 F) • v) :
    u = cramerNum F M v := by
  have hdiff : M *ᵥ (u - cramerNum F M v) = 0 := by
    rw [mulVec_sub, hu, mulVec_cramerNum, sub_self]
  have hadj := congrArg (fun w ↦ M.adjugate *ᵥ w) hdiff
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at hadj
  funext r
  have hr := congrFun hadj r
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, mul_eq_zero] at hr
  exact sub_eq_zero.mp (hr.resolve_left hdet)

/-- Exact $\mathrm{GL}_N(\mathcal{O}_F)$-invariance of `cramerNum`:
`cramerNum F (g.val * M) (g.val *ᵥ v) = cramerNum F M v` when $\det M \ne 0$. -/
@[scoped simp]
theorem cramerNum_gl_mul (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hdet : M.det ≠ 0)
    (v : Fin N → 𝓞 F) :
    cramerNum F (g.val * M) (g.val *ᵥ v) = cramerNum F M v := by
  have hgdet : (g.val * M).det ≠ 0 := by
    rw [det_mul]
    have hunit : IsUnit g.val.det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit g.det
    exact mul_ne_zero hunit.ne_zero hdet
  symm
  apply cramerNum_unique F hgdet
  rw [← mulVec_mulVec, mulVec_cramerNum, frameNorm_gl_mul, mulVec_smul]

/-- Injectivity of `cramerNum F M` in the vector argument $v$ whenever $\det M \ne 0$. -/
theorem cramerNum_injective (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hdet : M.det ≠ 0) :
    Function.Injective (cramerNum F M) := by
  intro v₁ v₂ h
  have hm := congrArg (fun u ↦ M *ᵥ u) h
  rw [mulVec_cramerNum, mulVec_cramerNum] at hm
  have hpos := frameNorm_pos F hdet
  have hne : (frameNorm F M : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext r
  have hr := congrFun hm r
  simp only [Pi.smul_apply, smul_eq_mul] at hr
  exact mul_left_cancel₀ hne hr

/-- **Conjugate Norm Bound for Minimal Cramer Numerators**: if $1 \le N$, $M \in M_N(\mathcal{O}_F)$
has $\det M \ne 0$ and columns in `archMinVecs F H`, and $v \in \mathrm{archMinVecs}(F, H)$, then
every coordinate `cramerNum F M v r` belongs to `normBddInts F (frameDetCap F N : ℝ)`. -/
theorem cramerNum_mem_normBddInts (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N)
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    {M : Matrix (Fin N) (Fin N) (𝓞 F)} (hcols : ∀ j : Fin N, M.col j ∈ archMinVecs F H)
    (hdet : M.det ≠ 0) {v : Fin N → 𝓞 F} (hv : v ∈ archMinVecs F H) (r : Fin N) :
    cramerNum F M v r ∈ normBddInts F (frameDetCap F N : ℝ) := by
  classical
  intro σ₀
  let M' : Matrix (Fin N) (Fin N) (𝓞 F) := M.updateCol r v
  have hM'_cols : ∀ j : Fin N, M'.col j ∈ archMinVecs F H := by
    intro j
    by_cases hjr : j = r
    · subst hjr
      have hcol_eq : M'.col j = v := funext fun i ↦ by simp [M']
      rwa [hcol_eq]
    · have hcol_eq : M'.col j = M.col j := funext fun i ↦ by simp [M', hjr]
      rw [hcol_eq]
      exact hcols j
  have hcramer_id : M.det * cramerNum F M v r = (frameNorm F M : 𝓞 F) * M'.det := by
    have hadj := congrArg (fun w ↦ (M.adjugate *ᵥ w) r) (mulVec_cramerNum F M v)
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul,
      ← cramer_eq_adjugate_mulVec] at hadj
    simpa [M', cramer_apply, smul_eq_mul] using hadj
  have hnormSq_id : Complex.normSq (σ₀ (algebraMap (𝓞 F) F M.det)) *
      Complex.normSq (σ₀ (algebraMap (𝓞 F) F (cramerNum F M v r))) =
      ((frameNorm F M : ℝ) ^ 2) * Complex.normSq (σ₀ (algebraMap (𝓞 F) F M'.det)) := by
    have hmap := congrArg (fun x : 𝓞 F ↦ Complex.normSq (σ₀ (algebraMap (𝓞 F) F x))) hcramer_id
    simpa [map_mul, sq] using hmap
  have hsplit_norm : ((frameNorm F M : ℝ) ^ 2) =
      Complex.normSq (σ₀ (algebraMap (𝓞 F) F M.det)) *
        ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
          Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) := by
    rw [← prod_normSq_det_eq_frameNorm_sq,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀)]
  have hdet_c_ne : σ₀ (algebraMap (𝓞 F) F M.det) ≠ 0 := by
    intro h0
    have hinj : Function.Injective (σ₀.comp (algebraMap (𝓞 F) F)) :=
      σ₀.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)
    exact hdet (hinj (by simpa using h0))
  have hns_pos : 0 < Complex.normSq (σ₀ (algebraMap (𝓞 F) F M.det)) :=
    Complex.normSq_pos.mpr hdet_c_ne
  have hns_u_eq : Complex.normSq (σ₀ (algebraMap (𝓞 F) F (cramerNum F M v r))) =
      Complex.normSq (σ₀ (algebraMap (𝓞 F) F M'.det)) *
        ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
          Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) := by
    apply mul_left_cancel₀ hns_pos.ne'
    rw [hnormSq_id, hsplit_norm]
    ring
  have hdet_prod_split : archDetProd F H =
      ((H σ₀).det).re *
        ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀, ((H σ).det).re :=
    (Finset.mul_prod_erase Finset.univ (fun σ : F →+* ℂ ↦ ((H σ).det).re)
      (Finset.mem_univ σ₀)).symm
  have hmul_det : Complex.normSq (σ₀ (algebraMap (𝓞 F) F (cramerNum F M v r))) *
      archDetProd F H ≤ (archMin F H) ^ (Module.finrank ℚ F * N) := by
    rw [hns_u_eq, hdet_prod_split]
    have hrearr :
        (Complex.normSq (σ₀ (algebraMap (𝓞 F) F M'.det)) *
          ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
            Complex.normSq (σ (algebraMap (𝓞 F) F M.det))) *
        (((H σ₀).det).re *
          ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀, ((H σ).det).re) =
        (Complex.normSq (σ₀ (algebraMap (𝓞 F) F M'.det)) * ((H σ₀).det).re) *
          ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
            (Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) * ((H σ).det).re) := by
      rw [Finset.prod_mul_distrib]
      ring
    rw [hrearr]
    have h0 := normSq_det_embed_mul_le F hH hM'_cols σ₀
    have hrest : (∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
        (Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) * ((H σ).det).re)) ≤
        ∏ _ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀, (archMin F H) ^ N := by
      gcongr with σ
      · intro τ _
        exact mul_nonneg (Complex.normSq_nonneg _) (posDef_det_re_nonneg (hH.1 τ))
      · exact normSq_det_embed_mul_le F hH hcols σ
    have hmin_nn : 0 ≤ (archMin F H) ^ N :=
      pow_nonneg (archMin_pos_and_finite F hN hH).1.le N
    have hprod_nn : 0 ≤ ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
        (Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) * ((H σ).det).re) :=
      Finset.prod_nonneg fun τ _ ↦
        mul_nonneg (Complex.normSq_nonneg _) (posDef_det_re_nonneg (hH.1 τ))
    calc (Complex.normSq (σ₀ (algebraMap (𝓞 F) F M'.det)) * ((H σ₀).det).re) *
          ∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀,
            (Complex.normSq (σ (algebraMap (𝓞 F) F M.det)) * ((H σ).det).re)
        ≤ (archMin F H) ^ N *
            ∏ _ ∈ (Finset.univ : Finset (F →+* ℂ)).erase σ₀, (archMin F H) ^ N :=
          mul_le_mul h0 hrest hprod_nn hmin_nn
      _ = ∏ _ ∈ (Finset.univ : Finset (F →+* ℂ)), (archMin F H) ^ N :=
          Finset.mul_prod_erase Finset.univ (fun _ : F →+* ℂ ↦ (archMin F H) ^ N)
            (Finset.mem_univ σ₀)
      _ = (archMin F H) ^ (Module.finrank ℚ F * N) := by
          rw [Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card F ℂ, ← pow_mul,
            mul_comm]
  have hherm := archMin_pow_le_discr_mul_det F hN hH
  have hcomb : Complex.normSq (σ₀ (algebraMap (𝓞 F) F (cramerNum F M v r))) * archDetProd F H ≤
      (frameDetCap F N : ℝ) * archDetProd F H := by
    refine hmul_det.trans (hherm.trans_eq ?_)
    unfold frameDetCap
    push_cast
    ring
  have hns_le : Complex.normSq (σ₀ (algebraMap (𝓞 F) F (cramerNum F M v r))) ≤
      (frameDetCap F N : ℝ) :=
    le_of_mul_le_mul_right hcomb (archDetProd_pos F hH)
  rw [Complex.normSq_eq_norm_sq] at hns_le
  have hcap1 : (1 : ℝ) ≤ (frameDetCap F N : ℝ) := by exact_mod_cast one_le_frameDetCap F N
  have hsq_cap : (frameDetCap F N : ℝ) ≤ (frameDetCap F N : ℝ) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (σ₀ (algebraMap (𝓞 F) F (cramerNum F M v r)))]

/-- **Row-Span Characterization of Left $\mathrm{GL}_N(\mathcal{O}_F)$-Equivalence**: for
nonsingular matrices $M_1, M_2 \in M_N(\mathcal{O}_F)$, there exists
$g \in \mathrm{GL}_N(\mathcal{O}_F)$ with $M_2 = g M_1$ if and only if $M_1$ and $M_2$ span the
same row submodule of $\mathcal{O}_F^N$. -/
theorem exists_gl_mul_iff_rowSpan (F : Type u) [Field F] {N : ℕ}
    {M₁ M₂ : Matrix (Fin N) (Fin N) (𝓞 F)} (hdet₁ : M₁.det ≠ 0) (hdet₂ : M₂.det ≠ 0) :
    (∃ g : GL (Fin N) (𝓞 F), M₂ = g.val * M₁) ↔
      LinearMap.range M₁ᵀ.mulVecLin = LinearMap.range M₂ᵀ.mulVecLin := by
  constructor
  · rintro ⟨g, rfl⟩
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨g⁻¹.valᵀ *ᵥ x, ?_⟩
      change (g.val * M₁)ᵀ *ᵥ (g⁻¹.valᵀ *ᵥ x) = M₁ᵀ *ᵥ x
      rw [transpose_mul, mulVec_mulVec, Matrix.mul_assoc, ← transpose_mul, Units.inv_mul,
        transpose_one, Matrix.mul_one]
    · rintro _ ⟨x, rfl⟩
      refine ⟨g.valᵀ *ᵥ x, ?_⟩
      change M₁ᵀ *ᵥ (g.valᵀ *ᵥ x) = (g.val * M₁)ᵀ *ᵥ x
      rw [transpose_mul, mulVec_mulVec]
  · intro hspan
    have hexA : ∀ r : Fin N, ∃ a : Fin N → 𝓞 F, M₁ᵀ *ᵥ a = M₂ᵀ *ᵥ Pi.single r (1 : 𝓞 F) := by
      intro r
      have hmem : M₂ᵀ.mulVecLin (Pi.single r (1 : 𝓞 F)) ∈ LinearMap.range M₂ᵀ.mulVecLin :=
        ⟨_, rfl⟩
      rw [← hspan] at hmem
      exact hmem
    have hexB : ∀ r : Fin N, ∃ b : Fin N → 𝓞 F, M₂ᵀ *ᵥ b = M₁ᵀ *ᵥ Pi.single r (1 : 𝓞 F) := by
      intro r
      have hmem : M₁ᵀ.mulVecLin (Pi.single r (1 : 𝓞 F)) ∈ LinearMap.range M₁ᵀ.mulVecLin :=
        ⟨_, rfl⟩
      rw [hspan] at hmem
      exact hmem
    choose aOf haOf using hexA
    choose bOf hbOf using hexB
    let A : Matrix (Fin N) (Fin N) (𝓞 F) := Matrix.of fun r c ↦ aOf r c
    let B : Matrix (Fin N) (Fin N) (𝓞 F) := Matrix.of fun r c ↦ bOf r c
    have hAM₁ : A * M₁ = M₂ := Matrix.ext fun r j ↦ by
      have hr := congrFun (haOf r) j
      simp only [mulVec, dotProduct, transpose_apply] at hr
      have hr_rhs : (∑ i : Fin N, M₂ i j * (Pi.single r (1 : 𝓞 F) : Fin N → 𝓞 F) i) = M₂ r j := by
        rw [Finset.sum_eq_single r (fun c _ hcr ↦ by rw [Pi.single_eq_of_ne hcr, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ r) h), Pi.single_eq_same, mul_one]
      rw [hr_rhs] at hr
      simpa [A, Matrix.mul_apply, mul_comm] using hr
    have hBM₂ : B * M₂ = M₁ := Matrix.ext fun r j ↦ by
      have hr := congrFun (hbOf r) j
      simp only [mulVec, dotProduct, transpose_apply] at hr
      have hr_rhs : (∑ i : Fin N, M₁ i j * (Pi.single r (1 : 𝓞 F) : Fin N → 𝓞 F) i) = M₁ r j := by
        rw [Finset.sum_eq_single r (fun c _ hcr ↦ by rw [Pi.single_eq_of_ne hcr, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ r) h), Pi.single_eq_same, mul_one]
      rw [hr_rhs] at hr
      simpa [B, Matrix.mul_apply, mul_comm] using hr
    have hAB : A * B = 1 := Matrix.ext fun i j ↦ by
      have hdiff : (A * B - 1) * M₂ = 0 := by
        rw [sub_mul, one_mul, Matrix.mul_assoc, hBM₂, hAM₁, sub_self]
      have hadj := congrArg (fun X ↦ (X * M₂.adjugate) i j) hdiff
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, zero_mul] at hadj
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
        mul_eq_zero] at hadj
      exact sub_eq_zero.mp (hadj.resolve_left hdet₂)
    have hBA : B * A = 1 := Matrix.ext fun i j ↦ by
      have hdiff : (B * A - 1) * M₁ = 0 := by
        rw [sub_mul, one_mul, Matrix.mul_assoc, hAM₁, hBM₂, sub_self]
      have hadj := congrArg (fun X ↦ (X * M₁.adjugate) i j) hdiff
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, zero_mul] at hadj
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
        mul_eq_zero] at hadj
      exact sub_eq_zero.mp (hadj.resolve_left hdet₁)
    exact ⟨⟨A, B, hAB, hBA⟩, hAM₁.symm⟩

/-- **Mod-`frameNorm` Left-Orbit Criterion**: if $M_1, M_2 \in M_N(\mathcal{O}_F)$ are nonsingular,
have equal `frameNorm`, and have congruent `intBasis F` coordinates modulo `frameNorm F M₁`, then
$M_2 = g M_1$ for some $g \in \mathrm{GL}_N(\mathcal{O}_F)$. -/
theorem exists_gl_mul_of_mod_frameNorm (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {M₁ M₂ : Matrix (Fin N) (Fin N) (𝓞 F)} (hdet₁ : M₁.det ≠ 0) (hdet₂ : M₂.det ≠ 0)
    (hnorm : frameNorm F M₁ = frameNorm F M₂)
    (hmod : ∀ (i j : Fin N) (k : Fin (Module.finrank ℚ F)),
      (frameNorm F M₁ : ℤ) ∣
        ((intBasis F).repr (M₂ i j) k - (intBasis F).repr (M₁ i j) k)) :
    ∃ g : GL (Fin N) (𝓞 F), M₂ = g.val * M₁ := by
  rw [exists_gl_mul_iff_rowSpan F hdet₁ hdet₂]
  let Δ : ℕ := frameNorm F M₁
  have hscale_mem : ∀ M : Matrix (Fin N) (Fin N) (𝓞 F), frameNorm F M = Δ →
      ∀ w : Fin N → 𝓞 F, (Δ : 𝓞 F) • w ∈ LinearMap.range Mᵀ.mulVecLin := by
    intro M hM w
    refine ⟨cramerNum F Mᵀ w, ?_⟩
    change Mᵀ *ᵥ cramerNum F Mᵀ w = (Δ : 𝓞 F) • w
    rw [mulVec_cramerNum]
    have hM' : frameNorm F Mᵀ = Δ := by
      unfold frameNorm at hM ⊢
      rwa [det_transpose]
    rw [hM']
  have hentry_dvd : ∀ i j : Fin N, ∃ q : 𝓞 F, M₂ i j - M₁ i j = (Δ : 𝓞 F) * q := by
    intro i j
    have hk_dvd : ∀ k : Fin (Module.finrank ℚ F),
        (Δ : ℤ) ∣ ((intBasis F).repr (M₂ i j - M₁ i j) k) := by
      intro k
      rw [map_sub, Finsupp.sub_apply]
      exact hmod i j k
    choose qk hqk using hk_dvd
    refine ⟨∑ k : Fin (Module.finrank ℚ F), qk k • intBasis F k, ?_⟩
    conv_lhs => rw [← (intBasis F).sum_repr (M₂ i j - M₁ i j)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hqk k, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
  choose Q hQ using hentry_dvd
  let E : Matrix (Fin N) (Fin N) (𝓞 F) := Matrix.of Q
  have hM₂_eq : M₂ = M₁ + (Δ : 𝓞 F) • E := Matrix.ext fun i j ↦ by
    have hij := hQ i j
    simp only [E, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact eq_add_of_sub_eq' hij
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx₁ : M₁ᵀ *ᵥ x = M₂ᵀ *ᵥ x - (Δ : 𝓞 F) • (Eᵀ *ᵥ x) := by
      rw [hM₂_eq, transpose_add, transpose_smul, add_mulVec, smul_mulVec, add_sub_cancel_right]
    change M₁ᵀ *ᵥ x ∈ LinearMap.range M₂ᵀ.mulVecLin
    rw [hx₁]
    exact (LinearMap.range M₂ᵀ.mulVecLin).sub_mem ⟨x, rfl⟩ (hscale_mem M₂ hnorm.symm (Eᵀ *ᵥ x))
  · rintro _ ⟨x, rfl⟩
    have hx₂ : M₂ᵀ *ᵥ x = M₁ᵀ *ᵥ x + (Δ : 𝓞 F) • (Eᵀ *ᵥ x) := by
      rw [hM₂_eq, transpose_add, transpose_smul, add_mulVec, smul_mulVec]
    change M₂ᵀ *ᵥ x ∈ LinearMap.range M₁ᵀ.mulVecLin
    rw [hx₂]
    exact (LinearMap.range M₁ᵀ.mulVecLin).add_mem ⟨x, rfl⟩ (hscale_mem M₁ rfl (Eᵀ *ᵥ x))

/-! ### 3. Rational Exactness and $\ell$-Adic Cellular Homology Comparison via Smith Normal Form -/

/-- Rational homology vanishing predicate on an integer `ChainStep`: every integral cycle lies in
the $\mathbb{Z}$-saturation `satSubmod P.inBdry` of incoming boundaries. -/
@[expose]
def IsRatExact {A B C : ℕ} (P : ChainStep A B C) : Prop :=
  satSubmod P.inBdry = cycleSubmod P

/-- Unfolding characterization of `IsRatExact`. -/
@[scoped simp]
theorem isRatExact_iff {A B C : ℕ} (P : ChainStep A B C) :
    IsRatExact P ↔ satSubmod P.inBdry = cycleSubmod P :=
  Iff.rfl

/-- Concrete `1 × 1` identity `ChainStep` (`inBdry = 1`, `outBdry = 0`). -/
@[expose]
def unitExactStep : ChainStep 1 1 1 where
  inBdry := 1
  outBdry := 0

/-- Concrete `1 × 1` mod-$3$ torsion `ChainStep` (`inBdry = 3`, `outBdry = 0`). -/
@[expose]
def threeTorsStep : ChainStep 1 1 1 where
  inBdry := (3 : Matrix (Fin 1) (Fin 1) ℤ)
  outBdry := 0

/-- Concrete `1 × 1` non-exact free-cycle `ChainStep` (`inBdry = 0`, `outBdry = 0`). -/
@[expose]
def freeCycleStep : ChainStep 1 1 1 where
  inBdry := 0
  outBdry := 0

/-- Closed `0`-binder positive witness #1 for `IsRatExact`. -/
theorem isRatExact_unitExactStep : IsRatExact unitExactStep := by
  rw [isRatExact_iff]
  apply le_antisymm (satSubmod_le_cycles (by rw [isChainStep_iff]; exact zero_mul _))
  intro y _
  rw [mem_satSubmod_iff]
  exact ⟨1, le_rfl, ⟨y, by simp [unitExactStep]⟩⟩

/-- Closed `0`-binder positive witness #2 for `IsRatExact`. -/
theorem isRatExact_threeTorsStep : IsRatExact threeTorsStep := by
  rw [isRatExact_iff]
  apply le_antisymm (satSubmod_le_cycles (by rw [isChainStep_iff]; exact zero_mul _))
  intro y _
  rw [mem_satSubmod_iff]
  refine ⟨3, by omega, ⟨y, ?_⟩⟩
  ext i
  simp [threeTorsStep]

/-- Closed `0`-binder negative witness for `IsRatExact`. -/
theorem not_isRatExact_freeCycleStep : ¬ IsRatExact freeCycleStep := by
  rw [isRatExact_iff]
  intro heq
  have h1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ cycleSubmod freeCycleStep := by
    change (0 : Matrix (Fin 1) (Fin 1) ℤ).mulVecLin _ = 0
    simp
  rw [← heq] at h1
  rw [show freeCycleStep.inBdry = 0 from rfl, satSubmod_zero, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

private theorem clear_rat_denominators {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D_den : ℕ) (y : ι → ℤ), 1 ≤ D_den ∧ ∀ i : ι, (D_den : ℚ) * q i = (y i : ℚ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let D_den : ℕ := ∏ i : ι, (q i).den
  have hD_pos : 1 ≤ D_den := Finset.one_le_prod fun i _ ↦ Rat.den_pos (q i)
  have hint_i : ∀ i : ι, ∃ z : ℤ, (D_den : ℚ) * q i = (z : ℚ) := by
    intro i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k : ι ↦ (q k).den) (Finset.mem_univ i)
    refine ⟨(q i).num * (c : ℤ), ?_⟩
    have hmul_den := Rat.mul_den_eq_num (q i)
    calc (D_den : ℚ) * q i
        = ((q i).den * c : ℕ) * q i := by dsimp [D_den]; rw [hc]
      _ = (c : ℚ) * (q i * (q i).den) := by push_cast; ring
      _ = ((q i).num * (c : ℤ) : ℤ) := by rw [hmul_den]; push_cast; ring
  choose y hy using hint_i
  exact ⟨D_den, y, hD_pos, hy⟩

/-- Equivalence between `IsRatExact P` (for `IsChainStep P`) and rational cycle-boundary equality
over $\mathbb{Q}$. -/
theorem isRatExact_iff_ratRange_eq_ker {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    IsRatExact P ↔
      LinearMap.range (P.inBdry.map (Int.castRingHom ℚ)).mulVecLin =
        LinearMap.ker (P.outBdry.map (Int.castRingHom ℚ)).mulVecLin := by
  constructor
  · intro hrat
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hmul : P.outBdry.map (Int.castRingHom ℚ) * P.inBdry.map (Int.castRingHom ℚ) = 0 := by
        have hmulZ := (isChainStep_iff P).mp hP
        ext i k
        have hik := congrArg (fun X : Matrix (Fin C) (Fin A) ℤ ↦ (X i k : ℚ)) hmulZ
        simpa [Matrix.mul_apply] using hik
      change (P.outBdry.map (Int.castRingHom ℚ)).mulVecLin
        ((P.inBdry.map (Int.castRingHom ℚ)).mulVecLin x) = 0
      rw [← LinearMap.comp_apply, ← mulVecLin_mul, hmul, mulVecLin_zero, LinearMap.zero_apply]
    · intro q hq
      obtain ⟨D_den, y, hD_pos, hy⟩ := clear_rat_denominators q
      have hy_cyc : y ∈ cycleSubmod P := by
        change P.outBdry *ᵥ y = 0
        ext i
        have hqi := congrFun hq i
        have hmul_q : (D_den : ℚ) * ((P.outBdry.map (Int.castRingHom ℚ) *ᵥ q) i) = 0 := by
          change (D_den : ℚ) * ((P.outBdry.map (Int.castRingHom ℚ)).mulVecLin q i) = 0
          rw [hqi, Pi.zero_apply, mul_zero]
        have hlhs : (D_den : ℚ) * ((P.outBdry.map (Int.castRingHom ℚ) *ᵥ q) i) =
            (((P.outBdry *ᵥ y) i : ℤ) : ℚ) := by
          simp only [mulVec, dotProduct, Matrix.map_apply, eq_intCast, Finset.mul_sum,
            Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc (D_den : ℚ) * ((P.outBdry i j : ℚ) * q j)
              = (P.outBdry i j : ℚ) * ((D_den : ℚ) * q j) := by ring
            _ = (P.outBdry i j : ℚ) * (y j : ℚ) := by rw [hy j]
        rw [hlhs] at hmul_q
        exact_mod_cast hmul_q
      rw [← (isRatExact_iff P).mp hrat, mem_satSubmod_iff] at hy_cyc
      obtain ⟨n, hn, ⟨x, hx⟩⟩ := hy_cyc
      have hD_ne : (D_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨fun a ↦ (x a : ℚ) / ((n * D_den : ℕ) : ℚ), ?_⟩
      ext j
      change (∑ a : Fin A, (P.inBdry j a : ℚ) * ((x a : ℚ) / ((n * D_den : ℕ) : ℚ))) = q j
      have hxj := congrFun hx j
      change (∑ a : Fin A, P.inBdry j a * x a) = (n : ℤ) * y j at hxj
      have hxj_Q : (∑ a : Fin A, (P.inBdry j a : ℚ) * (x a : ℚ)) =
          (n : ℚ) * (D_den : ℚ) * q j := by
        have hc : (∑ a : Fin A, (P.inBdry j a : ℚ) * (x a : ℚ)) = ((n : ℤ) * y j : ℤ) := by
          exact_mod_cast hxj
        rw [hc]
        push_cast
        rw [← hy j, mul_assoc]
      calc (∑ a : Fin A, (P.inBdry j a : ℚ) * ((x a : ℚ) / ((n * D_den : ℕ) : ℚ)))
          = (∑ a : Fin A, (P.inBdry j a : ℚ) * (x a : ℚ)) / ((n : ℚ) * (D_den : ℚ)) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              push_cast
              ring
        _ = ((n : ℚ) * (D_den : ℚ) * q j) / ((n : ℚ) * (D_den : ℚ)) := by rw [hxj_Q]
        _ = q j := mul_div_cancel_left₀ (q j) (mul_ne_zero hn_ne hD_ne)
  · intro hratQ
    rw [isRatExact_iff]
    apply le_antisymm (satSubmod_le_cycles hP)
    intro y hy
    have hyQ : (fun j ↦ (y j : ℚ)) ∈
        LinearMap.ker (P.outBdry.map (Int.castRingHom ℚ)).mulVecLin := by
      ext i
      have hyi := congrFun hy i
      change (∑ j : Fin B, P.outBdry i j * y j) = 0 at hyi
      change (∑ j : Fin B, (P.outBdry i j : ℚ) * (y j : ℚ)) = 0
      exact_mod_cast hyi
    rw [← hratQ] at hyQ
    obtain ⟨w, hw⟩ := hyQ
    obtain ⟨D_den, x, hD_pos, hx⟩ := clear_rat_denominators w
    rw [mem_satSubmod_iff]
    refine ⟨D_den, hD_pos, ⟨x, ?_⟩⟩
    ext j
    have hwj := congrFun hw j
    change (∑ a : Fin A, (P.inBdry j a : ℚ) * w a) = (y j : ℚ) at hwj
    have hmul_Q : (∑ a : Fin A, (P.inBdry j a : ℚ) * (x a : ℚ)) = (D_den : ℚ) * (y j : ℚ) := by
      calc (∑ a : Fin A, (P.inBdry j a : ℚ) * (x a : ℚ))
          = ∑ a : Fin A, (P.inBdry j a : ℚ) * ((D_den : ℚ) * w a) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hx a]
        _ = (D_den : ℚ) * ∑ a : Fin A, (P.inBdry j a : ℚ) * w a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (D_den : ℚ) * (y j : ℚ) := by rw [hwj]
    change (∑ a : Fin A, P.inBdry j a * x a) = (D_den : ℤ) * y j
    exact_mod_cast hmul_Q

/-- Submodule of $\mathbb{Z}_\ell$-cycles $\ker(D_{\mathrm{out}} \otimes \mathbb{Z}_\ell) \le
\mathbb{Z}_\ell^B$. -/
@[expose]
noncomputable def padicCycles (ℓ : ℕ) [Fact ℓ.Prime] {A B C : ℕ} (P : ChainStep A B C) :
    Submodule ℤ_[ℓ] (Fin B → ℤ_[ℓ]) :=
  LinearMap.ker (P.outBdry.map (Int.castRingHom ℤ_[ℓ])).mulVecLin

/-- Submodule of $\mathbb{Z}_\ell$-boundaries $\mathrm{im}(D_{\mathrm{in}} \otimes \mathbb{Z}_\ell)
\le \mathbb{Z}_\ell^B$. -/
@[expose]
noncomputable def padicBdrys (ℓ : ℕ) [Fact ℓ.Prime] {A B C : ℕ} (P : ChainStep A B C) :
    Submodule ℤ_[ℓ] (Fin B → ℤ_[ℓ]) :=
  LinearMap.range (P.inBdry.map (Int.castRingHom ℤ_[ℓ])).mulVecLin

/-- $\mathbb{Z}_\ell$-cellular homology module $Z_q(P; \mathbb{Z}_\ell) /
(B_q(P; \mathbb{Z}_\ell) \cap Z_q(P; \mathbb{Z}_\ell))$ of an integer `ChainStep`. -/
noncomputable abbrev padicHomology (ℓ : ℕ) [Fact ℓ.Prime] {A B C : ℕ} (P : ChainStep A B C) :
    Type :=
  padicCycles ℓ P ⧸ (padicBdrys ℓ P).comap (padicCycles ℓ P).subtype

private theorem padic_homology_le_of_smith_basis (ℓ : ℕ) [Fact ℓ.Prime] {A B C : ℕ}
    {P : ChainStep A B C} (r : ℕ) (bM : Module.Basis (Fin B) ℤ (Fin B → ℤ))
    (f : Fin r ↪ Fin B) (a : Fin r → ℤ) (ha_ne : ∀ i : Fin r, a i ≠ 0)
    (hmem_cyc : ∀ y : Fin B → ℤ,
      y ∈ cycleSubmod P ↔ ∀ j : Fin B, j ∉ Set.range f → bM.repr y j = 0)
    (hsnf_bdry_Z : ∀ i : Fin r, a i • bM (f i) ∈ bdryRange P.inBdry) :
    Finite (padicHomology ℓ P) ∧
      Nat.card (padicHomology ℓ P) ≤ ∏ i : Fin r, (a i).natAbs := by
  classical
  have hprime : ℓ.Prime := Fact.out
  let UZ : Matrix (Fin B) (Fin B) ℤ := Matrix.of fun l j ↦ bM j l
  let VZ : Matrix (Fin B) (Fin B) ℤ := Matrix.of fun j l ↦ bM.repr (Pi.single l 1) j
  have hUV : UZ * VZ = 1 := by
    ext l₁ l₂
    simp only [UZ, VZ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum := congrFun (bM.sum_repr (Pi.single l₂ (1 : ℤ))) l₁
    rw [Finset.sum_apply] at hsum
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hsum.trans ?_)
    · simp [mul_comm]
    · simp [Pi.single_apply]
  let J := {j : Fin B // j ∉ Set.range f}
  let GJ : Matrix (Fin C) J ℤ := Matrix.of fun c j ↦ (P.outBdry *ᵥ bM j.1) c
  let QJ : Matrix J J ℤ := GJᵀ * GJ
  have hGJ_ker_zero : ∀ w : J → ℤ, GJ *ᵥ w = 0 → w = 0 := by
    intro w hw
    let y : Fin B → ℤ := ∑ j : J, w j • bM j.1
    have hy_cyc : y ∈ cycleSubmod P := by
      change P.outBdry *ᵥ ∑ j : J, w j • bM j.1 = 0
      rw [mulVec_sum]
      ext c
      rw [Finset.sum_apply]
      have hwc := congrFun hw c
      simp only [GJ, mulVec, dotProduct, Matrix.of_apply] at hwc
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hwc
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hvan := (hmem_cyc y).mp hy_cyc
    funext j₀
    have happ : (Finsupp.lapply (R := ℤ) j₀.1) (bM.repr y) = 0 := hvan j₀.1 j₀.2
    simp only [y, map_sum, map_smul, bM.repr_self, Finsupp.lapply_apply, smul_eq_mul] at happ
    rw [Finset.sum_eq_single j₀] at happ
    · simpa using happ
    · intro j _ hne
      have hne_val : j₀.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [Finsupp.single_eq_of_ne hne_val]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hQJ_det_ne : QJ.det ≠ 0 := by
    have hQ_rat_inj : Function.Injective (QJ.map (Int.castRingHom ℚ)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨D_den, w, hD_pos, hw⟩ := clear_rat_denominators q
      have hQJw : QJ *ᵥ w = 0 := by
        ext j₁
        have hqj₁ := congrFun hq j₁
        have hmul0 : (D_den : ℚ) * ((QJ.map (Int.castRingHom ℚ) *ᵥ q) j₁) = 0 := by
          change (D_den : ℚ) * ((QJ.map (Int.castRingHom ℚ)).mulVecLin q j₁) = 0
          rw [hqj₁, Pi.zero_apply, mul_zero]
        have hlhs : (D_den : ℚ) * ((QJ.map (Int.castRingHom ℚ) *ᵥ q) j₁) =
            (((QJ *ᵥ w) j₁ : ℤ) : ℚ) := by
          simp only [mulVec, dotProduct, Matrix.map_apply, eq_intCast, Finset.mul_sum,
            Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          calc (D_den : ℚ) * ((QJ j₁ j₂ : ℚ) * q j₂)
              = (QJ j₁ j₂ : ℚ) * ((D_den : ℚ) * q j₂) := by ring
            _ = (QJ j₁ j₂ : ℚ) * (w j₂ : ℚ) := by rw [hw j₂]
        rw [hlhs] at hmul0
        exact_mod_cast hmul0
      have hnorm0 : (GJ *ᵥ w) ⬝ᵥ (GJ *ᵥ w) = 0 := by
        have htr : (GJ *ᵥ w) ⬝ᵥ (GJ *ᵥ w) = w ⬝ᵥ (QJ *ᵥ w) := by
          simp only [QJ, dotProduct, mulVec, Matrix.mul_apply, transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          conv_lhs =>
            arg 2
            ext c
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        rw [htr, hQJw, dotProduct_zero]
      have hGJw : GJ *ᵥ w = 0 := by
        ext c₀
        have hnn : ∀ c ∈ (Finset.univ : Finset (Fin C)), 0 ≤ (GJ *ᵥ w) c * (GJ *ᵥ w) c :=
          fun c _ ↦ mul_self_nonneg _
        have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hnorm0
        exact mul_self_eq_zero.mp (hzero_all c₀ (Finset.mem_univ c₀))
      have hw0 : w = 0 := hGJ_ker_zero w hGJw
      have hD_ne : (D_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      funext j
      have hwj := hw j
      rw [hw0, Pi.zero_apply, Int.cast_zero] at hwj
      exact (mul_eq_zero.mp hwj).resolve_left hD_ne
    intro hdet0
    have hdetQ : (QJ.map (Int.castRingHom ℚ)).det = 0 := by
      have hm : QJ.map (Int.castRingHom ℚ) = (Int.castRingHom ℚ).mapMatrix QJ :=
        Matrix.ext fun _ _ ↦ rfl
      rw [hm, ← RingHom.map_det, hdet0, map_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ |> fun ⟨v, hv_ne, hv0⟩ ↦
      hv_ne (hQ_rat_inj (hv0.trans (LinearMap.map_zero _).symm))
  let UL : Matrix (Fin B) (Fin B) ℤ_[ℓ] := UZ.map (Int.castRingHom ℤ_[ℓ])
  let VL : Matrix (Fin B) (Fin B) ℤ_[ℓ] := VZ.map (Int.castRingHom ℤ_[ℓ])
  have hUVL : UL * VL = 1 := Matrix.ext fun l₁ l₂ ↦ by
    have hl := congrArg (fun X : Matrix (Fin B) (Fin B) ℤ ↦ (X l₁ l₂ : ℤ_[ℓ])) hUV
    simpa [UL, VL, Matrix.mul_apply, Matrix.one_apply] using hl
  have hcol_cyc : ∀ i : Fin r, UL.col (f i) ∈ padicCycles ℓ P := by
    intro i
    have hZ : bM (f i) ∈ cycleSubmod P :=
      (hmem_cyc _).mpr fun j hj ↦ by
        have hne : f i ≠ j := fun heq ↦ hj ⟨i, heq⟩
        rw [bM.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
    funext c
    have hcZ := congrFun hZ c
    change (∑ l : Fin B, P.outBdry c l * bM (f i) l) = 0 at hcZ
    change (∑ l : Fin B, (P.outBdry c l : ℤ_[ℓ]) * (bM (f i) l : ℤ_[ℓ])) = 0
    exact_mod_cast hcZ
  let cycMap : (Fin r → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] padicCycles ℓ P :=
    { toFun := fun d_vec ↦
        ⟨∑ i : Fin r, d_vec i • UL.col (f i),
          (padicCycles ℓ P).sum_mem fun i _ ↦ (padicCycles ℓ P).smul_mem (d_vec i) (hcol_cyc i)⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        simp [Finset.smul_sum, smul_smul] }
  have hcycMap_surj : Function.Surjective cycMap := by
    rintro ⟨z, hz⟩
    let coord : Fin B → ℤ_[ℓ] := VL *ᵥ z
    have hUL_coord : UL *ᵥ coord = z := by
      rw [mulVec_mulVec, hUVL, one_mulVec]
    have hz_decomp : z = ∑ j : Fin B, coord j • UL.col j := by
      funext l
      have hl := congrFun hUL_coord l
      simp only [mulVec, dotProduct] at hl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply]
      exact hl.symm.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    let wJ : J → ℤ_[ℓ] := fun j ↦ coord j.1
    have hGJ_wJ : (GJ.map (Int.castRingHom ℤ_[ℓ])) *ᵥ wJ = 0 := by
      have hz_out : (P.outBdry.map (Int.castRingHom ℤ_[ℓ])) *ᵥ z = 0 := hz
      rw [hz_decomp] at hz_out
      have hsplit : (∑ j : Fin B, coord j • UL.col j) =
          (∑ j ∈ Finset.univ.image f, coord j • UL.col j) +
            ∑ j ∈ (Finset.univ : Finset (Fin B)) \ Finset.univ.image f,
              coord j • UL.col j :=
        ((Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image f))).symm).trans (add_comm _ _)
      rw [hsplit, mulVec_add] at hz_out
      have hfirst0 : (P.outBdry.map (Int.castRingHom ℤ_[ℓ])) *ᵥ
          (∑ j ∈ Finset.univ.image f, coord j • UL.col j) = 0 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
        change (P.outBdry.map (Int.castRingHom ℤ_[ℓ])).mulVecLin
          (∑ i : Fin r, coord (f i) • UL.col (f i)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : (P.outBdry.map (Int.castRingHom ℤ_[ℓ])).mulVecLin (UL.col (f i)) = 0 :=
          hcol_cyc i
        rw [map_smul, h0, smul_zero]
      rw [hfirst0, zero_add] at hz_out
      funext c
      have hc := congrFun hz_out c
      change (∑ j : J, ((GJ c j : ℤ) : ℤ_[ℓ]) * coord j.1) = 0
      have hsdiff_eq : (∑ j : J, ((GJ c j : ℤ) : ℤ_[ℓ]) * coord j.1) =
          ((P.outBdry.map (Int.castRingHom ℤ_[ℓ])) *ᵥ
            ∑ j ∈ (Finset.univ : Finset (Fin B)) \ Finset.univ.image f,
              coord j • UL.col j) c := by
        let embJ : J ↪ Fin B := ⟨Subtype.val, Subtype.val_injective⟩
        have himgJ : Finset.univ.map embJ =
            (Finset.univ : Finset (Fin B)) \ Finset.univ.image f := by
          ext j
          simp only [Finset.mem_map, Finset.mem_univ, true_and, embJ, Function.Embedding.coeFn_mk,
            Finset.mem_sdiff, Finset.mem_image]
          exact ⟨fun ⟨⟨_, hj⟩, h⟩ ⟨x, hx⟩ ↦ hj ⟨x, hx.trans h.symm⟩,
            fun hj ↦ ⟨⟨j, fun ⟨x, hx⟩ ↦ hj ⟨x, hx⟩⟩, rfl⟩⟩
        rw [← himgJ, Finset.sum_map]
        simp only [embJ, Function.Embedding.coeFn_mk, mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Matrix.map_apply, eq_intCast, UL, UZ,
          Matrix.of_apply, col_apply, GJ, Int.cast_sum, Int.cast_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      exact hsdiff_eq.trans hc
    have hwJ_zero : wJ = 0 := by
      let QJL : Matrix J J ℤ_[ℓ] := QJ.map (Int.castRingHom ℤ_[ℓ])
      have hQJL : QJL = (GJ.map (Int.castRingHom ℤ_[ℓ]))ᵀ * GJ.map (Int.castRingHom ℤ_[ℓ]) :=
        Matrix.ext fun j₁ j₂ ↦ by simp [QJL, QJ, Matrix.mul_apply]
      have hadj := congrArg (fun u ↦ QJL.adjugate *ᵥ ((GJ.map (Int.castRingHom ℤ_[ℓ]))ᵀ *ᵥ u))
        hGJ_wJ
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← hQJL, adjugate_mul, smul_mulVec,
        one_mulVec, mulVec_zero, mulVec_zero] at hadj
      have hdetL : QJL.det = (QJ.det : ℤ_[ℓ]) := by
        have hm : QJL = (Int.castRingHom ℤ_[ℓ]).mapMatrix QJ := Matrix.ext fun _ _ ↦ rfl
        rw [hm, ← RingHom.map_det]
        rfl
      rw [hdetL] at hadj
      have hneL : (QJ.det : ℤ_[ℓ]) ≠ 0 := Int.cast_ne_zero.mpr hQJ_det_ne
      funext j
      have hj := congrFun hadj j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
      exact hj.resolve_left hneL
    refine ⟨fun i ↦ coord (f i), ?_⟩
    apply Subtype.ext
    change (∑ i : Fin r, coord (f i) • UL.col (f i)) = z
    rw [hz_decomp]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · exact Finset.sum_image fun _ _ _ _ h ↦ f.injective h
    · intro j _ hj
      have hj_not : j ∉ Set.range f := fun ⟨i, hi⟩ ↦
        hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hc0 : coord j = 0 := congrFun hwJ_zero ⟨j, hj_not⟩
      rw [hc0, zero_smul]
  let Φ : (Fin r → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] padicHomology ℓ P :=
    (Submodule.mkQ ((padicBdrys ℓ P).comap (padicCycles ℓ P).subtype)).comp cycMap
  have hΦ_surj : Function.Surjective Φ := (Submodule.mkQ_surjective _).comp hcycMap_surj
  let eOf : Fin r → ℕ := fun i ↦ (a i).natAbs.factorization ℓ
  have hann_single : ∀ i : Fin r,
      (((ℓ : ℤ_[ℓ]) ^ eOf i) • Pi.single i (1 : ℤ_[ℓ])) ∈ LinearMap.ker Φ := by
    intro i
    let ai : ℕ := (a i).natAbs
    have hai_ne : ai ≠ 0 := Int.natAbs_ne_zero.mpr (ha_ne i)
    let mi : ℕ := ai / ℓ ^ eOf i
    have hmul_ai : mi * ℓ ^ eOf i = ai :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self ai ℓ)
    have hndvd_mi : ¬ ℓ ∣ mi := Nat.not_dvd_ordCompl hprime hai_ne
    have hndvdZ : ¬ (ℓ : ℤ) ∣ (mi : ℤ) := Int.natCast_dvd_natCast.not.mpr hndvd_mi
    have hnot_lt : ¬ ‖((mi : ℤ) : ℤ_[ℓ])‖ < 1 :=
      (PadicInt.norm_int_lt_one_iff_dvd (mi : ℤ)).not.mpr hndvdZ
    have hnorm1 : ‖(mi : ℤ_[ℓ])‖ = 1 := by
      simpa using le_antisymm (PadicInt.norm_le_one ((mi : ℤ) : ℤ_[ℓ])) (le_of_not_gt hnot_lt)
    obtain ⟨u_mi, hu_mi⟩ := PadicInt.isUnit_iff.mpr hnorm1
    have hsnf_bdry : (ai : ℤ_[ℓ]) • UL.col (f i) ∈ padicBdrys ℓ P := by
      obtain ⟨xZ, hsnf_eq⟩ := hsnf_bdry_Z i
      have hvecL : (P.inBdry.map (Int.castRingHom ℤ_[ℓ])) *ᵥ
          (fun k ↦ (xZ k : ℤ_[ℓ])) = (a i : ℤ_[ℓ]) • UL.col (f i) := by
        funext l
        have hl := congrFun hsnf_eq l
        change (∑ k : Fin A, P.inBdry l k * xZ k) = a i * bM (f i) l at hl
        change (∑ k : Fin A, (P.inBdry l k : ℤ_[ℓ]) * (xZ k : ℤ_[ℓ])) =
          (a i : ℤ_[ℓ]) * (bM (f i) l : ℤ_[ℓ])
        exact_mod_cast hl
      rcases Int.natAbs_eq (a i) with hpos | hneg
      · refine ⟨fun k ↦ (xZ k : ℤ_[ℓ]), ?_⟩
        have hc : (ai : ℤ_[ℓ]) = (a i : ℤ_[ℓ]) := by
          dsimp [ai]
          rw [← Int.cast_natCast, ← hpos]
        rw [hc]
        exact hvecL
      · refine ⟨-(fun k ↦ (xZ k : ℤ_[ℓ])), ?_⟩
        have hc : (ai : ℤ_[ℓ]) = -(a i : ℤ_[ℓ]) := by
          have hz : (ai : ℤ) = -a i := by omega
          rw [← Int.cast_natCast, hz, Int.cast_neg]
        change (P.inBdry.map (Int.castRingHom ℤ_[ℓ])) *ᵥ (-(fun k ↦ (xZ k : ℤ_[ℓ]))) = _
        rw [mulVec_neg, hvecL, hc, neg_smul]
    have hpow_bdry : ((ℓ : ℤ_[ℓ]) ^ eOf i) • UL.col (f i) ∈ padicBdrys ℓ P := by
      have hai_cast : (ai : ℤ_[ℓ]) = (u_mi : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ eOf i) := by
        rw [hu_mi, ← hmul_ai, Nat.cast_mul, Nat.cast_pow]
      rw [hai_cast, mul_smul] at hsnf_bdry
      have hsm := (padicBdrys ℓ P).smul_mem (↑u_mi⁻¹ : ℤ_[ℓ]) hsnf_bdry
      rwa [smul_smul, Units.inv_mul, one_smul] at hsm
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (cycMap (((ℓ : ℤ_[ℓ]) ^ eOf i) • Pi.single i 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change (cycMap (((ℓ : ℤ_[ℓ]) ^ eOf i) • Pi.single i 1)).1 ∈ padicBdrys ℓ P
    have hcyc_eq : (cycMap (((ℓ : ℤ_[ℓ]) ^ eOf i) • Pi.single i 1)).1 =
        ((ℓ : ℤ_[ℓ]) ^ eOf i) • UL.col (f i) := by
      change (∑ k : Fin r, (((ℓ : ℤ_[ℓ]) ^ eOf i) • Pi.single i (1 : ℤ_[ℓ])) k •
          UL.col (f k)) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    rwa [hcyc_eq]
  let ZModProd := ∀ i : Fin r, ZMod (ℓ ^ eOf i)
  have _ : ∀ i : Fin r, NeZero (ℓ ^ eOf i) :=
    fun i ↦ ⟨pow_ne_zero (eOf i) hprime.ne_zero⟩
  let toZModProd : (Fin r → ℤ_[ℓ]) → ZModProd := fun c i ↦ PadicInt.toZModPow (eOf i) (c i)
  let injHom : padicHomology ℓ P → ZModProd := fun q ↦ toZModProd (Function.surjInv hΦ_surj q)
  have hinj : Function.Injective injHom := by
    intro q₁ q₂ hq
    let c₁ := Function.surjInv hΦ_surj q₁
    let c₂ := Function.surjInv hΦ_surj q₂
    have hdiff_ker : c₁ - c₂ ∈ LinearMap.ker Φ := by
      have hsum_diff : c₁ - c₂ = ∑ i : Fin r, (c₁ i - c₂ i) • Pi.single i (1 : ℤ_[ℓ]) := by
        funext i₀
        rw [Finset.sum_apply, Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          simp [Pi.single_eq_of_ne hne.symm]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hsum_diff]
      refine (LinearMap.ker Φ).sum_mem fun i _ ↦ ?_
      have hi_eq : PadicInt.toZModPow (eOf i) (c₁ i - c₂ i) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrFun hq i
      have hi_mem : c₁ i - c₂ i ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ eOf i} := by
        rwa [← PadicInt.ker_toZModPow (eOf i), RingHom.mem_ker]
      obtain ⟨d_i, hd_i⟩ := Ideal.mem_span_singleton.mp hi_mem
      rw [hd_i, mul_comm, mul_smul]
      exact (LinearMap.ker Φ).smul_mem d_i (hann_single i)
    have hΦ_eq : Φ c₁ = Φ c₂ := sub_eq_zero.mp (by rw [← map_sub]; exact hdiff_ker)
    calc q₁ = Φ c₁ := (Function.surjInv_eq hΦ_surj q₁).symm
      _ = Φ c₂ := hΦ_eq
      _ = q₂ := Function.surjInv_eq hΦ_surj q₂
  refine ⟨Finite.of_injective injHom hinj, ?_⟩
  have hpow_le_ai : ∀ i : Fin r, ℓ ^ eOf i ≤ (a i).natAbs := fun i ↦
    Nat.le_of_dvd (Int.natAbs_pos.mpr (ha_ne i)) (Nat.ordProj_dvd (a i).natAbs ℓ)
  calc Nat.card (padicHomology ℓ P)
      ≤ Nat.card ZModProd := Nat.card_le_card_of_injective injHom hinj
    _ = ∏ i : Fin r, ℓ ^ eOf i := by
        rw [Nat.card_eq_fintype_card]
        simp [ZModProd]
    _ ≤ ∏ i : Fin r, (a i).natAbs :=
        Finset.prod_le_prod fun i _ ↦ hpow_le_ai i

/-- **$\ell$-Adic Cellular Homology Finiteness and Hadamard–Smith Torsion Comparison**: for every
prime $\ell$ and every integer `ChainStep` $P$ satisfying `IsChainStep P` and `IsRatExact P`,
`padicHomology ℓ P` is finite and satisfies `Nat.card (padicHomology ℓ P) ≤ cokerCard P.inBdry`. -/
theorem finite_and_card_padicHomology (ℓ : ℕ) [Fact ℓ.Prime] {A B C : ℕ}
    {P : ChainStep A B C} (_hP : IsChainStep P) (hrat : IsRatExact P) :
    Finite (padicHomology ℓ P) ∧
      Nat.card (padicHomology ℓ P) ≤ cokerCard P.inBdry := by
  classical
  let NsubZ := bdryRange P.inBdry
  let snfPkg := NsubZ.smithNormalForm (Pi.basisFun ℤ (Fin B))
  let r : ℕ := snfPkg.1
  let snf := snfPkg.2
  have ha_ne : ∀ i : Fin r, snf.a i ≠ 0 := by
    intro i h0
    apply snf.bN.ne_zero i
    apply Subtype.ext
    change (snf.bN i : Fin B → ℤ) = 0
    rw [snf.snf i, h0, zero_smul]
  have hmem_sat : ∀ y : Fin B → ℤ,
      y ∈ satSubmod P.inBdry ↔ ∀ j : Fin B, j ∉ Set.range snf.f → snf.bM.repr y j = 0 := by
    intro y
    constructor
    · rw [mem_satSubmod_iff]
      rintro ⟨n, hn, hny⟩ j hj
      have h0 := snf.repr_eq_zero_of_notMem_range ⟨(n : ℤ) • y, hny⟩ hj
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with hn0 | hy0
      · exact absurd (Int.natCast_eq_zero.mp hn0) (by omega)
      · exact hy0
    · intro hvan
      rw [mem_satSubmod_iff]
      let M_prod : ℕ := ∏ i : Fin r, (snf.a i).natAbs
      refine ⟨M_prod, Finset.one_le_prod fun i _ ↦ Int.natAbs_pos.mpr (ha_ne i), ?_⟩
      have hsum_y : y = ∑ i : Fin r, snf.bM.repr y (snf.f i) • snf.bM (snf.f i) := by
        refine (snf.bM.sum_repr y).symm.trans ?_
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image snf.f))]
        · exact Finset.sum_image fun _ _ _ _ h ↦ snf.f.injective h
        · intro j _ hj
          have hj_not : j ∉ Set.range snf.f := fun ⟨i, hi⟩ ↦
            hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          rw [hvan j hj_not, zero_smul]
      rw [hsum_y, Finset.smul_sum]
      refine NsubZ.sum_mem fun i _ ↦ ?_
      have hdvd_nat : (snf.a i).natAbs ∣ M_prod :=
        Finset.dvd_prod_of_mem (fun k ↦ (snf.a k).natAbs) (Finset.mem_univ i)
      have hdvd_abs : ((snf.a i).natAbs : ℤ) ∣ (M_prod : ℤ) :=
        Int.natCast_dvd_natCast.mpr hdvd_nat
      have hdvd_self : snf.a i ∣ ((snf.a i).natAbs : ℤ) := by
        rcases Int.natAbs_eq (snf.a i) with hpos | hneg
        · exact ⟨1, by linarith⟩
        · exact ⟨-1, by linarith⟩
      obtain ⟨q, hq⟩ := dvd_trans hdvd_self hdvd_abs
      have hterm : (M_prod : ℤ) • (snf.bM.repr y (snf.f i) • snf.bM (snf.f i)) =
          (q * snf.bM.repr y (snf.f i)) • (snf.bN i : Fin B → ℤ) := by
        rw [snf.snf i, hq, smul_smul, smul_smul]
        congr 1
        ring
      rw [hterm]
      exact NsubZ.smul_mem _ (snf.bN i).2
  have hcoker_eq : cokerCard P.inBdry = ∏ i : Fin r, (snf.a i).natAbs := by
    let uSat : Fin r → satSubmod P.inBdry := fun i ↦
      ⟨snf.bM (snf.f i), (hmem_sat _).mpr fun j hj ↦ by
        have hne : snf.f i ≠ j := fun heq ↦ hj ⟨i, heq⟩
        rw [snf.bM.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]⟩
    have hu_li : LinearIndependent ℤ uSat := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i₀
      have hcB : ∑ i : Fin r, c i • snf.bM (snf.f i) = 0 := by
        simpa [uSat] using congrArg Subtype.val hc
      have hcoord := congrArg (Finsupp.lapply (R := ℤ) (snf.f i₀)) (congrArg snf.bM.repr hcB)
      simp only [map_sum, map_smul, snf.bM.repr_self, Finsupp.lapply_apply, smul_eq_mul,
        map_zero] at hcoord
      have hsingle : (∑ i : Fin r, c i * (Finsupp.single (snf.f i) (1 : ℤ)) (snf.f i₀)) =
          c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          have hne_f : snf.f i₀ ≠ snf.f i := fun h ↦ hne (snf.f.injective h.symm)
          simp [Finsupp.single_eq_of_ne hne_f]
        · simp
      rwa [hsingle] at hcoord
    have hu_span : ⊤ ≤ Submodule.span ℤ (Set.range uSat) := by
      rintro ⟨y, hy⟩ _
      have hvan := (hmem_sat y).mp hy
      have hsum_u : (⟨y, hy⟩ : satSubmod P.inBdry) =
          ∑ i : Fin r, snf.bM.repr y (snf.f i) • uSat i := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, uSat]
        refine (snf.bM.sum_repr y).symm.trans ?_
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image snf.f))]
        · exact Finset.sum_image fun _ _ _ _ h ↦ snf.f.injective h
        · intro j _ hj
          have hj_not : j ∉ Set.range snf.f := fun ⟨i, hi⟩ ↦
            hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          rw [hvan j hj_not, zero_smul]
      rw [hsum_u]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let bSat : Module.Basis (Fin r) ℤ (satSubmod P.inBdry) := Module.Basis.mk hu_li hu_span
    let Nsub : Submodule ℤ (satSubmod P.inBdry) := NsubZ.comap (satSubmod P.inBdry).subtype
    let bN' : Module.Basis (Fin r) ℤ Nsub :=
      snf.bN.map (Submodule.comapSubtypeEquivOfLe (le_satSubmod P.inBdry)).symm
    have hdet_mat : bSat.toMatrix ((↑) ∘ bN') = Matrix.diagonal snf.a := by
      ext i j
      rw [Module.Basis.toMatrix_apply]
      have hvec : (((↑) ∘ bN') j : satSubmod P.inBdry) = snf.a j • bSat j := by
        apply Subtype.ext
        simp only [bSat, Module.Basis.mk_apply, uSat]
        exact snf.snf j
      rw [hvec, map_smul, bSat.repr_self, Finsupp.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij, mul_zero]
    have hcard_quot : Nat.card (satSubmod P.inBdry ⧸ Nsub) = ∏ i : Fin r, (snf.a i).natAbs := by
      rw [← Submodule.natAbs_det_basis_change bSat Nsub bN', Module.Basis.det_apply, hdet_mat,
        Matrix.det_diagonal]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.prod_insert hx, Int.natAbs_mul, ih]
    exact (Nat.card_congr (torsionEquivSat P.inBdry).toEquiv).trans hcard_quot
  have hmem_cyc : ∀ y : Fin B → ℤ,
      y ∈ cycleSubmod P ↔ ∀ j : Fin B, j ∉ Set.range snf.f → snf.bM.repr y j = 0 := by
    intro y
    rw [← (isRatExact_iff P).mp hrat]
    exact hmem_sat y
  have hsnf_bdry_Z : ∀ i : Fin r, snf.a i • snf.bM (snf.f i) ∈ bdryRange P.inBdry :=
    fun i ↦ snf.snf i ▸ (snf.bN i).2
  obtain ⟨hfin, hcard⟩ :=
    padic_homology_le_of_smith_basis ℓ r snf.bM snf.f snf.a ha_ne hmem_cyc hsnf_bdry_Z
  exact ⟨hfin, hcard.trans_eq hcoker_eq.symm⟩

/-- Logarithmic comparison `log |padicHomology ℓ P| ≤ logTorsion P.inBdry` under `IsChainStep P`
and `IsRatExact P`. -/
theorem log_padicHomology_le_logTorsion (ℓ : ℕ) [Fact ℓ.Prime] {A B C : ℕ}
    {P : ChainStep A B C} (hP : IsChainStep P) (hrat : IsRatExact P) :
    Real.log (Nat.card (padicHomology ℓ P) : ℝ) ≤ logTorsion P.inBdry := by
  obtain ⟨hfin, hcard⟩ := finite_and_card_padicHomology ℓ hP hrat
  have hpos : (0 : ℝ) < (Nat.card (padicHomology ℓ P) : ℝ) := by exact_mod_cast Nat.card_pos
  exact Real.log_le_log hpos (by exact_mod_cast hcard)

/-- Sharpness counterexample when `IsRatExact` fails: `padicHomology ℓ freeCycleStep` is infinite
for every prime $\ell$. -/
theorem not_finite_padicHomology_freeCycle (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ Finite (padicHomology ℓ freeCycleStep) := by
  intro hfin
  let fromNat : ℕ → padicHomology ℓ freeCycleStep := fun n ↦
    Submodule.Quotient.mk ⟨fun _ ↦ (n : ℤ_[ℓ]), by
      change (0 : Matrix (Fin 1) (Fin 1) ℤ_[ℓ]).mulVecLin _ = 0
      simp⟩
  have hinj : Function.Injective fromNat := by
    intro n₁ n₂ hq
    have hmem : (fun _ : Fin 1 ↦ (n₁ : ℤ_[ℓ]) - (n₂ : ℤ_[ℓ])) ∈ padicBdrys ℓ freeCycleStep := by
      have hsub := (Submodule.Quotient.eq _).mp hq
      exact hsub
    obtain ⟨w, hw⟩ := hmem
    have h0 := congrFun hw 0
    have hlhs : ((freeCycleStep.inBdry.map (Int.castRingHom ℤ_[ℓ])).mulVecLin w) 0 = 0 := by
      simp [freeCycleStep]
    rw [hlhs] at h0
    have heq : (n₁ : ℤ_[ℓ]) = (n₂ : ℤ_[ℓ]) := sub_eq_zero.mp h0.symm
    exact Nat.cast_injective heq
  exact @Infinite.not_finite _ (Infinite.of_injective fromNat hinj) hfin

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.CramerFrameOrbit
