module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Korányi–Wolf Shilov Boundary Orbits and Siegel–Weil Support Filtrations

Korányi–Wolf orbit stratification of the unitary Shilov boundary $S_r = U(r)$ under the real
Siegel parabolic $P_r = \mathrm{GL}_r(\mathbb{C}) \ltimes \mathrm{Herm}_r(\mathbb{C})$ and its
archimedean Siegel–Weil support and vanishing filtrations (Korányi–Wolf, Ann. of Math. (2) 81
(1965), 265–288, Thm. 4.6 & Sec. 6, and Shimura, *Arithmeticity in the Theory of Automorphic
Forms*, AMS, 2000, Ch. I, Sec. 3–4).
-/

@[expose] public section

open Filter Function Matrix Module Set Topology
open scoped ComplexConjugate Matrix
namespace RepresentationTheory.RealReductive.ShilovBoundaryOrbit

/-! ### Private linear-algebraic and Hilbert-projection helpers -/

private lemma re_star_dot_self_eq_zero {r : ℕ} {v : Fin r → ℂ} (hv : (star v ⬝ᵥ v).re = 0) :
    v = 0 := by
  have hsum : ∑ i : Fin r, Complex.normSq (v i) = 0 := by
    rw [← hv]
    simp [dotProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ext i
  have hle := Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp
    (le_antisymm (hle.trans (le_of_eq hsum)) (Complex.normSq_nonneg (v i)))

private lemma eq_zero_of_star_dot_self {r : ℕ} {v : Fin r → ℂ} (hv : star v ⬝ᵥ v = 0) : v = 0 :=
  re_star_dot_self_eq_zero (by rw [hv, Complex.zero_re])

private lemma eq_of_two_smul {r : ℕ} {M₁ M₂ : Matrix (Fin r) (Fin r) ℂ}
    (h : (2 : ℂ) • M₁ = (2 : ℂ) • M₂) : M₁ = M₂ := by
  rw [← one_smul ℂ M₁, ← inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), mul_smul, h, ← mul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma isUnit_det_conj {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : IsUnit A.det) :
    IsUnit Aᴴ.det := by simpa [Matrix.det_conjTranspose] using hA.star

private lemma isUnit_det_of_unitary {r : ℕ} {V : Matrix (Fin r) (Fin r) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ) : IsUnit V.det := by
  have hd := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hV)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact IsUnit.of_mul_eq_one (star V).det hd

private lemma inv_eq_of_mul_eq_one {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ} (hAB : A * B = 1) :
    A⁻¹ = B := by
  have hd := congrArg Matrix.det hAB
  rw [Matrix.det_mul, Matrix.det_one] at hd
  rw [← Matrix.mul_one A⁻¹, ← hAB, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A (IsUnit.of_mul_eq_one B.det hd), Matrix.one_mul]

private lemma mul_inv_rev_det {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) : (A * B)⁻¹ = B⁻¹ * A⁻¹ :=
  inv_eq_of_mul_eq_one (by
    calc (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp [Matrix.mul_assoc]
         _ = 1 := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one, Matrix.mul_nonsing_inv A hA])

private lemma unitary_conj_mem {r : ℕ} {V U : Matrix (Fin r) (Fin r) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    Vᴴ * U * V ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  calc (Vᴴ * U * V)ᴴ * (Vᴴ * U * V) = Vᴴ * Uᴴ * (V * Vᴴ) * U * V := by
         simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
       _ = 1 := by rw [hVVh, Matrix.mul_one, Matrix.mul_assoc Vᴴ Uᴴ U, hUU, Matrix.mul_one, hVhV]

private lemma conj_add_sq_sub {r : ℕ} (P Q : Matrix (Fin r) (Fin r) ℂ) :
    (P + Q)ᴴ * (P + Q) - (P - Q)ᴴ * (P - Q) = (2 : ℂ) • (Pᴴ * Q + Qᴴ * P) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, two_smul]
  noncomm_ring

private lemma isUnit_det_hermitian_shift {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) : IsUnit (X + Complex.I • 1).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  set w : Fin r → ℂ := u - v
  have hdot : star w ⬝ᵥ ((X + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) *ᵥ w) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hdot
  have hself : star (star w ⬝ᵥ (X *ᵥ w)) = star w ⬝ᵥ (X *ᵥ w) := by
    conv_lhs =>
      rw [Matrix.star_dotProduct, Matrix.star_mulVec, hX.eq, ← Matrix.dotProduct_mulVec, star_star]
  have him0 : (star w ⬝ᵥ (X *ᵥ w)).im = 0 := Complex.conj_eq_iff_im.mp hself
  have him : (star w ⬝ᵥ w).re = 0 := by
    simpa [Complex.add_im, Complex.mul_im, him0] using congrArg Complex.im hdot
  exact sub_eq_zero.mp (re_star_dot_self_eq_zero him)

private lemma isUnit_det_hermitian_sub {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) : IsUnit (X - Complex.I • 1).det := by
  have heq : X - Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
      -(-X + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) := by module
  rw [heq, Matrix.det_neg, Fintype.card_fin]
  exact IsUnit.mul (isUnit_neg_one.pow r) (isUnit_det_hermitian_shift hX.neg)

private lemma exists_col_submatrix_rank {m : ℕ} {n : Type*} [Fintype n]
    (M : Matrix (Fin m) n ℂ) {s : ℕ} (hs : s ≤ M.rank) :
    ∃ q : Fin s → n, (M.submatrix id q).rank = s := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℂ (Set.range M.col)
  let ftypeB : Fintype b := ((Set.finite_range M.col).subset hb_sub).fintype
  let bBasis : Module.Basis b ℂ ↥(Submodule.span ℂ (Set.range (Subtype.val : b → (Fin m → ℂ)))) :=
    Module.Basis.span hb_li
  have hcard : s ≤ Fintype.card b := by
    have hfr := Module.finrank_eq_card_basis bBasis
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, ← Matrix.range_mulVecLin] at hfr
    change s ≤ Module.finrank ℂ ↥M.mulVecLin.range at hs
    omega
  let emb : Fin s ↪ b := (Fin.castLEEmb hcard).trans (Fintype.equivFin b).symm.toEmbedding
  choose q hq using (fun j : Fin s ↦ hb_sub (emb j).prop)
  have hli : LinearIndependent ℂ (fun j : Fin s ↦ (M.submatrix id q).col j) :=
    (funext fun j ↦ funext fun i ↦ congrFun (hq j) i :
      (fun j : Fin s ↦ (M.submatrix id q).col j) = Subtype.val ∘ emb) ▸
      hb_li.comp emb emb.injective
  have hinj : Function.Injective (M.submatrix id q).mulVecLin := fun u v huv ↦ by
    have h0 : (M.submatrix id q).mulVecLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsum : ∑ j : Fin s, (u - v) j • (M.submatrix id q).col j = 0 := funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
        mul_comm] using congrFun h0 i
    exact funext fun j ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (u - v) hsum j)
  refine ⟨q, ?_⟩
  change Module.finrank ℂ ↥(M.submatrix id q).mulVecLin.range = s
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private lemma rank_le_iff_minor_zero {r k : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    A.rank ≤ k ↔ ∀ (p q : Fin (k + 1) → Fin r), (A.submatrix p q).det = 0 := by
  refine ⟨fun hle p q ↦ by_contra fun hne ↦ ?_, fun hall ↦ by_contra fun hlt ↦ ?_⟩
  · let L : Matrix (Fin (k + 1)) (Fin r) ℂ := fun i a ↦ if p i = a then 1 else 0
    let R : Matrix (Fin r) (Fin (k + 1)) ℂ := fun b j ↦ if b = q j then 1 else 0
    have hfac : A.submatrix p q = L * A * R := Matrix.ext fun i j ↦ by
      change A (p i) (q j) = ∑ c : Fin r, (∑ d : Fin r, L i d * A d c) * R c j
      simp [L, R]
    have hrk1 : (A.submatrix p q).rank ≤ A.rank :=
      hfac ▸ (Matrix.rank_mul_le_left (L * A) R).trans (Matrix.rank_mul_le_right L A)
    have hle1 := Matrix.rank_mul_le_left (A.submatrix p q) (A.submatrix p q)⁻¹
    rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hne), Matrix.rank_one, Fintype.card_fin] at hle1
    omega
  · obtain ⟨q, hq⟩ := exists_col_submatrix_rank A (by omega : k + 1 ≤ A.rank)
    have htr : ((A.submatrix id q)ᵀ).rank = k + 1 := by rw [Matrix.rank_transpose, hq]
    obtain ⟨p, hp⟩ := exists_col_submatrix_rank (A.submatrix id q)ᵀ (le_of_eq htr.symm)
    change ((A.submatrix p q)ᵀ).rank = k + 1 at hp
    rw [Matrix.rank_transpose] at hp
    have hnotinj : ¬ Function.Injective (A.submatrix p q).mulVecLin := by
      change ¬ Function.Injective (A.submatrix p q).mulVec
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
      simp [hall p q]
    have hrn := LinearMap.finrank_range_add_finrank_ker (A.submatrix p q).mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    change (A.submatrix p q).rank + Module.finrank ℂ ↥(A.submatrix p q).mulVecLin.ker = k + 1 at hrn
    have hkz : Module.finrank ℂ ↥(A.submatrix p q).mulVecLin.ker = 0 := by omega
    exact hnotinj (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hkz))

private lemma rank_eq_self_iff_isUnit {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    A.rank = r ↔ IsUnit A.det := by
  refine ⟨fun hr ↦ ?_, fun hu ↦ ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    change A.rank + Module.finrank ℂ ↥A.mulVecLin.ker = r at hrn
    have hkz : Module.finrank ℂ ↥A.mulVecLin.ker = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hkz)
  · have hle1 := Matrix.rank_mul_le_left A A⁻¹
    rw [Matrix.mul_nonsing_inv A hu, Matrix.rank_one, Fintype.card_fin] at hle1
    have hle2 : A.rank ≤ r := Matrix.rank_le_width A
    omega

/-! ### 1. Unitary Shilov boundary and boundary defect rank-nullity -/

/-- Bergman boundary defect $I_r - Z^* Z$ measuring deviation from $U(r)$. -/
def bergmanDefect (r : ℕ) (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := 1 - Zᴴ * Z

/-- Cayley boundary defect operator $D(U) = I_r - U$ on $M_r(\mathbb{C})$. -/
def defectOp (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := 1 - U

/-- Complex matrix rank $\mathrm{rank}(I_r - U)$ of the boundary defect operator. -/
noncomputable def defectRank (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) : ℕ := (defectOp r U).rank

/-- Complex nullity $\dim_{\mathbb{C}} \ker(I_r - U)$ of the boundary defect operator. -/
noncomputable def defectNullity (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) : ℕ :=
  Module.finrank ℂ ↥(Matrix.toLin' (defectOp r U)).ker

/-- Membership in $U(r)$ holds if and only if the Bergman defect $I_r - U^* U$ vanishes. -/
@[scoped simp]
theorem mem_unitary_iff_bergmanDefect_zero (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) :
    U ∈ Matrix.unitaryGroup (Fin r) ℂ ↔ bergmanDefect r U = 0 := by
  rw [Matrix.mem_unitaryGroup_iff', bergmanDefect, Matrix.star_eq_conjTranspose, sub_eq_zero]
  exact eq_comm

/-- Radial contractions $t U$ ($0 < t < 1$) have invertible Bergman defect and tend to $U$. -/
theorem bergmanDefect_radial_tendsto (r : ℕ) {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    (∀ t : ℝ, t ∈ Set.Ioo 0 1 → IsUnit (bergmanDefect r ((t : ℂ) • U)).det) ∧
      Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) • U) (nhdsWithin 1 (Set.Iio 1)) (nhds U) := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hdef : bergmanDefect r ((t : ℂ) • U) = ((1 - (t : ℂ) ^ 2) : ℂ) • 1 := by
      rw [bergmanDefect, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hUU, sub_smul, one_smul]
    rw [hdef, Matrix.det_smul, Matrix.det_one, mul_one]
    have hne : (1 - (t : ℂ) ^ 2) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      nlinarith [ht.1, ht.2]
    exact (Ne.isUnit hne).pow (Fintype.card (Fin r))
  · have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • U) :=
      Complex.continuous_ofReal.smul continuous_const
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Complex rank-nullity for $I_r - U$: defect rank and nullity sum to $r$. -/
theorem defectRank_add_defectNullity (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) :
    defectRank r U + defectNullity r U = r ∧
      defectRank r U ≤ r ∧ defectNullity r U = r - defectRank r U := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (defectOp r U).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hsum : defectRank r U + defectNullity r U = r := hrn
  exact ⟨hsum, by omega, by omega⟩

/-- At the base Shilov boundary point $I_r \in U(r)$, the defect rank vanishes. -/
@[scoped simp]
theorem defectRank_one (r : ℕ) : defectRank r 1 = 0 := by simp [defectRank, defectOp]

/-- Full defect rank $\mathrm{rank}(I_r - U) = r$ is equivalent to `IsUnit (I_r - U).det`. -/
theorem defectRank_eq_self_iff_isUnit_det (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) :
    defectRank r U = r ↔ IsUnit (defectOp r U).det :=
  rank_eq_self_iff_isUnit (defectOp r U)

/-! ### 2. Real Siegel parabolic action and the open dense Cayley cell -/

/-- Tube Siegel parabolic action $X \mapsto A X A^* + B$ on $\mathrm{Herm}_r(\mathbb{C})$. -/
def siegelTubeAct (r : ℕ) (A B X : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  A * X * Aᴴ + B

/-- Forward Cayley boundary chart $X \mapsto (X - i I_r)(X + i I_r)^{-1}$. -/
noncomputable def cayleyToUnit (r : ℕ) (X : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (X - Complex.I • 1) * (X + Complex.I • 1)⁻¹

/-- Inverse Cayley boundary chart $U \mapsto i (I_r + U)(I_r - U)^{-1}$. -/
noncomputable def unitToCayley (r : ℕ) (U : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Complex.I • ((1 + U) * (1 - U)⁻¹)

/-- Global fractional-linear action of $P_r^{\mathrm{ball}} \subset U(r, r)$ on $U(r)$. -/
noncomputable def siegelBallAct (r : ℕ) (A B U : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (A * (1 + U) - (1 + Complex.I • B) * (Aᴴ)⁻¹ * (1 - U)) *
    (A * (1 + U) + (1 - Complex.I • B) * (Aᴴ)⁻¹ * (1 - U))⁻¹

private noncomputable def siegelNum (r : ℕ) (A B U : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := A * (1 + U) - (1 + Complex.I • B) * (Aᴴ)⁻¹ * (1 - U)

private noncomputable def siegelDen (r : ℕ) (A B U : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := A * (1 + U) + (1 - Complex.I • B) * (Aᴴ)⁻¹ * (1 - U)

private lemma siegelDen_sub_siegelNum {r : ℕ} (A B U : Matrix (Fin r) (Fin r) ℂ) :
    siegelDen r A B U - siegelNum r A B U = (2 : ℂ) • ((Aᴴ)⁻¹ * (1 - U)) := by
  rw [siegelDen, siegelNum]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  module

private lemma siegelDen_add_siegelNum {r : ℕ} (A B U : Matrix (Fin r) (Fin r) ℂ) :
    siegelDen r A B U + siegelNum r A B U =
      (2 : ℂ) • (A * (1 + U) - Complex.I • (B * (Aᴴ)⁻¹ * (1 - U))) := by
  rw [siegelDen, siegelNum]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  module

private lemma siegelDen_conj_mul_self {r : ℕ} {A B U : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hB : B.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    (siegelDen r A B U)ᴴ * siegelDen r A B U = (siegelNum r A B U)ᴴ * siegelNum r A B U := by
  set D := siegelDen r A B U
  set N := siegelNum r A B U
  set X := A * (1 + U) - Complex.I • (B * (Aᴴ)⁻¹ * (1 - U))
  set Y := (Aᴴ)⁻¹ * (1 - U)
  have hAh : IsUnit Aᴴ.det := isUnit_det_conj hA
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hXY : Xᴴ * Y + Yᴴ * X = 0 := by
    have h1 : (A * (1 + U))ᴴ * Y = Uᴴ - U := by
      calc (A * (1 + U))ᴴ * Y = (1 + Uᴴ) * (Aᴴ * (Aᴴ)⁻¹) * (1 - U) := by
             simp [Y, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.mul_assoc]
           _ = Uᴴ - U := by
             rw [Matrix.mul_nonsing_inv Aᴴ hAh, Matrix.mul_one]
             noncomm_ring [hUU]
    let M : Matrix (Fin r) (Fin r) ℂ := (1 - U)ᴴ * A⁻¹ * B * (Aᴴ)⁻¹ * (1 - U)
    have hM : Mᴴ = M := by
      simp [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hB.eq, Matrix.mul_assoc]
    have hXhY : Xᴴ * Y = (Uᴴ - U) - (-Complex.I) • M := by
      change (A * (1 + U) - Complex.I • (B * (Aᴴ)⁻¹ * (1 - U)))ᴴ * Y = _
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, h1]
      congr 1
      simp [Y, M, Matrix.conjTranspose_smul, RCLike.star_def, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_nonsing_inv, hB.eq, Matrix.mul_assoc]
    have hYhX : Yᴴ * X = (Xᴴ * Y)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [hYhX, hXhY, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, RCLike.star_def, map_neg,
      Complex.conj_I, neg_neg, hM]
    module
  have hsum : D + N = (2 : ℂ) • X := siegelDen_add_siegelNum A B U
  have hdiff : D - N = (2 : ℂ) • Y := siegelDen_sub_siegelNum A B U
  have hD : D = X + Y := eq_of_two_smul (by
    rw [smul_add, ← hsum, ← hdiff]
    module)
  have hN : N = X - Y := eq_of_two_smul (by
    rw [smul_sub, ← hsum, ← hdiff]
    module)
  rw [hD, hN]
  exact sub_eq_zero.mp (by rw [conj_add_sq_sub X Y, hXY, smul_zero])

private lemma isUnit_det_siegelDen {r : ℕ} {A B U : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hB : B.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    IsUnit (siegelDen r A B U).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  set w : Fin r → ℂ := u - v
  have hDw : siegelDen r A B U *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hNw : siegelNum r A B U *ᵥ w = 0 := eq_zero_of_star_dot_self (by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← siegelDen_conj_mul_self hA hB hU, ← Matrix.mulVec_mulVec, hDw, Matrix.mulVec_zero,
      dotProduct_zero])
  have hsub : ((2 : ℂ) • ((Aᴴ)⁻¹ * (1 - U))) *ᵥ w = 0 := by
    rw [← siegelDen_sub_siegelNum A B U, Matrix.sub_mulVec, hDw, hNw, sub_self]
  rw [Matrix.smul_mulVec] at hsub
  have h1Uw : (1 - U) *ᵥ w = 0 := by
    have hm := congrArg (Aᴴ *ᵥ ·) ((smul_eq_zero.mp hsub).resolve_left two_ne_zero)
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Aᴴ (isUnit_det_conj hA)] using hm
  have hUw : U *ᵥ w = w := (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using h1Uw)).symm
  have hadd : ((2 : ℂ) • (A * (1 + U) - Complex.I • (B * (Aᴴ)⁻¹ * (1 - U)))) *ᵥ w = 0 := by
    rw [← siegelDen_add_siegelNum A B U, Matrix.add_mulVec, hDw, hNw, add_zero]
  rw [Matrix.smul_mulVec] at hadd
  have hadd2 := (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hterm2 : (B * (Aᴴ)⁻¹ * (1 - U)) *ᵥ w = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1Uw, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hterm2, smul_zero, sub_zero, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, hUw, ← two_smul ℂ w, Matrix.mulVec_smul] at hadd2
  have hm := congrArg (A⁻¹ *ᵥ ·) ((smul_eq_zero.mp hadd2).resolve_left two_ne_zero)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hm
  exact sub_eq_zero.mp hm

private lemma cayleyToUnit_add_sub {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) :
    1 + cayleyToUnit r X = ((2 : ℂ) • X) * (X + Complex.I • 1)⁻¹ ∧
      1 - cayleyToUnit r X = ((2 * Complex.I) : ℂ) • (X + Complex.I • 1)⁻¹ := by
  set P := X + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)
  have hu : IsUnit P.det := isUnit_det_hermitian_shift hX
  have hadd : P + (X - Complex.I • 1) = (2 : ℂ) • X := by
    dsimp [P]
    module
  have hsub : P - (X - Complex.I • 1) = ((2 * Complex.I) : ℂ) • 1 := by
    dsimp [P]
    module
  have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) = P * P⁻¹ := (Matrix.mul_nonsing_inv P hu).symm
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h1]
    change P * P⁻¹ + (X - Complex.I • 1) * P⁻¹ = _
    rw [← Matrix.add_mul, hadd]
  · conv_lhs => rw [h1]
    change P * P⁻¹ - (X - Complex.I • 1) * P⁻¹ = _
    rw [← Matrix.sub_mul, hsub, Matrix.smul_mul, Matrix.one_mul]

/-- `siegelTubeAct` preserves Hermitian matrices and acts transitively on $\mathrm{Herm}_r$. -/
theorem isHermitian_siegelTubeAct (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ)
    {B X : Matrix (Fin r) (Fin r) ℂ} (hB : B.IsHermitian) (hX : X.IsHermitian) :
    (siegelTubeAct r A B X).IsHermitian ∧ siegelTubeAct r 1 (B - X) X = B := by
  refine ⟨?_, by simp [siegelTubeAct]⟩
  change (A * X * Aᴴ + B)ᴴ = A * X * Aᴴ + B
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.eq, hB.eq, Matrix.mul_assoc]

/-- Pure Levi congruence $X \mapsto A X A^*$ preserves rank and is non-transitive ($r \ge 2$). -/
theorem rank_siegelTubeAct_zero (r : ℕ) (hr : 2 ≤ r) {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (X : Matrix (Fin r) (Fin r) ℂ) :
    (siegelTubeAct r A 0 X).rank = X.rank ∧
      ∃ H : Matrix (Fin r) (Fin r) ℂ, H.IsHermitian ∧ ∀ G : Matrix (Fin r) (Fin r) ℂ,
        IsUnit G.det → siegelTubeAct r G 0 0 ≠ H := by
  refine ⟨?_, ⟨1, Matrix.isHermitian_one, fun G _ hG ↦ ?_⟩⟩
  · simp only [siegelTubeAct, add_zero]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Aᴴ (A * X) (isUnit_det_conj hA),
      Matrix.rank_mul_eq_right_of_isUnit_det A X hA]
  · simp only [siegelTubeAct, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hG
    have hrk := congrArg Matrix.rank hG
    simp only [Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin] at hrk
    omega

/-- Every Hermitian $X \in \mathrm{Herm}_r(\mathbb{C})$ has invertible $\det(X \pm i I_r)$. -/
theorem isUnit_det_add_complexI (r : ℕ) {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) :
    IsUnit (X + Complex.I • 1).det ∧ IsUnit (X - Complex.I • 1).det :=
  ⟨isUnit_det_hermitian_shift hX, isUnit_det_hermitian_sub hX⟩

/-- `cayleyToUnit` sends Hermitian matrices to $\mathcal{O}_r(r)$, inverted by `unitToCayley`. -/
theorem cayleyToUnit_mem_openCell (r : ℕ) {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) :
    cayleyToUnit r X ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      defectRank r (cayleyToUnit r X) = r ∧ unitToCayley r (cayleyToUnit r X) = X := by
  set A := X + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)
  set B := X - Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)
  have hu : IsUnit A.det := isUnit_det_hermitian_shift hX
  have huB : IsUnit B.det := isUnit_det_hermitian_sub hX
  have hcomm : B * A = A * B := by
    change (X - Complex.I • 1) * (X + Complex.I • 1) = (X + Complex.I • 1) * (X - Complex.I • 1)
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have hAh : Aᴴ = B := by
    simp [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq, sub_eq_add_neg]
  have hBh : Bᴴ = A := by simp [A, B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hX.eq]
  have hunit : cayleyToUnit r X ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change (B * A⁻¹) * (B * A⁻¹)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hAh, hBh]
    calc B * A⁻¹ * (B⁻¹ * A) = B * (B * A)⁻¹ * A := by
           rw [mul_inv_rev_det huB hu]
           simp [Matrix.mul_assoc]
         _ = 1 := by
           rw [hcomm, mul_inv_rev_det hu huB]
           simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.mul_nonsing_inv B huB]
  have hpm := cayleyToUnit_add_sub hX
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hisu_def : IsUnit (defectOp r (cayleyToUnit r X)).det := by
    rw [defectOp, hpm.2, Matrix.det_smul, Matrix.det_nonsing_inv]
    exact IsUnit.mul ((Ne.isUnit h2i).pow _) (IsUnit.ringInverse hu)
  have hinv_def : (1 - cayleyToUnit r X)⁻¹ = ((2 * Complex.I) : ℂ)⁻¹ • A :=
    inv_eq_of_mul_eq_one (by
      rw [hpm.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2i, one_smul,
        Matrix.nonsing_inv_mul A hu])
  refine ⟨hunit, (defectRank_eq_self_iff_isUnit_det r _).mpr hisu_def, ?_⟩
  rw [unitToCayley, hpm.1, hinv_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.mul_one, smul_smul, smul_smul]
  have hsc : Complex.I * (2 * Complex.I : ℂ)⁻¹ * 2 = (2 * Complex.I) * (2 * Complex.I)⁻¹ := by ring
  rw [hsc, mul_inv_cancel₀ h2i, one_smul]

/-- `unitToCayley` sends $\mathcal{O}_r(r)$ to Hermitian matrices inverted by `cayleyToUnit`. -/
theorem unitToCayley_isHermitian_inv (r : ℕ) {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (hr : defectRank r U = r) :
    (unitToCayley r U).IsHermitian ∧ cayleyToUnit r (unitToCayley r U) = U := by
  have hu : IsUnit (1 - U).det := (defectRank_eq_self_iff_isUnit_det r U).mp hr
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hcomm_inv : U * (1 - U)⁻¹ = (1 - U)⁻¹ * U := by
    have hc : (1 - U) * U = U * (1 - U) := by noncomm_ring
    calc U * (1 - U)⁻¹ = ((1 - U)⁻¹ * (1 - U)) * U * (1 - U)⁻¹ := by
           rw [Matrix.nonsing_inv_mul (1 - U) hu, Matrix.one_mul]
         _ = (1 - U)⁻¹ * U * ((1 - U) * (1 - U)⁻¹) := by
           simp only [Matrix.mul_assoc]
           rw [← Matrix.mul_assoc (1 - U) U, hc, Matrix.mul_assoc]
         _ = (1 - U)⁻¹ * U := by rw [Matrix.mul_nonsing_inv (1 - U) hu, Matrix.mul_one]
  have hherm : (unitToCayley r U).IsHermitian := by
    change (Complex.I • ((1 + U) * (1 - U)⁻¹))ᴴ = Complex.I • ((1 + U) * (1 - U)⁻¹)
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    have hinv_conj : (1 - Uᴴ)⁻¹ = -(1 - U)⁻¹ * U := inv_eq_of_mul_eq_one (by
      calc (1 - Uᴴ) * (-(1 - U)⁻¹ * U) = (1 - Uᴴ) * (-(U * (1 - U)⁻¹)) := by
             rw [Matrix.neg_mul, hcomm_inv]
           _ = (Uᴴ * U - U) * (1 - U)⁻¹ := by noncomm_ring
           _ = 1 := by rw [hUhU, Matrix.mul_nonsing_inv (1 - U) hu])
    have hprod : (-(1 - U)⁻¹ * U) * (1 + Uᴴ) = -((1 + U) * (1 - U)⁻¹) := by
      calc (-(1 - U)⁻¹ * U) * (1 + Uᴴ) = -((1 - U)⁻¹ * (U + U * Uᴴ)) := by noncomm_ring
           _ = -((1 - U)⁻¹ * (1 + U)) := by rw [hUUh, add_comm]
           _ = -((1 + U) * (1 - U)⁻¹) := by
             rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hcomm_inv]
    rw [hinv_conj, hprod, neg_smul, smul_neg, neg_neg]
  refine ⟨hherm, ?_⟩
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h1eq : Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) = (Complex.I • (1 - U)) * (1 - U)⁻¹ := by
    rw [Matrix.smul_mul, Matrix.mul_nonsing_inv (1 - U) hu]
  have hsum : Complex.I • (1 + U) + Complex.I • (1 - U) = ((2 * Complex.I) : ℂ) • 1 := by module
  have hdiff : Complex.I • (1 + U) - Complex.I • (1 - U) = ((2 * Complex.I) : ℂ) • U := by module
  have hXplus : unitToCayley r U + Complex.I • 1 = ((2 * Complex.I) : ℂ) • (1 - U)⁻¹ := by
    rw [unitToCayley, h1eq, ← Matrix.smul_mul, ← Matrix.add_mul, hsum, Matrix.smul_mul,
      Matrix.one_mul]
  have hXminus : unitToCayley r U - Complex.I • 1 = (((2 * Complex.I) : ℂ) • U) * (1 - U)⁻¹ := by
    rw [unitToCayley, h1eq, ← Matrix.smul_mul, ← Matrix.sub_mul, hdiff]
  have hinvX : (unitToCayley r U + Complex.I • 1)⁻¹ = ((2 * Complex.I) : ℂ)⁻¹ • (1 - U) :=
    inv_eq_of_mul_eq_one (by
      rw [hXplus, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2i, one_smul,
        Matrix.nonsing_inv_mul (1 - U) hu])
  rw [cayleyToUnit, hXminus, hinvX, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 - U) hu, Matrix.mul_one, smul_smul,
    inv_mul_cancel₀ h2i, one_smul]

/-- Unipotent Hermitian translations act transitively on $\mathcal{O}_r(r)$ via Cayley charts. -/
theorem exists_siegelTube_cayley_trans (r : ℕ) {U₁ U₂ : Matrix (Fin r) (Fin r) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin r) ℂ) (hr₁ : defectRank r U₁ = r)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin r) ℂ) (hr₂ : defectRank r U₂ = r) :
    ∃ B : Matrix (Fin r) (Fin r) ℂ,
      B.IsHermitian ∧ cayleyToUnit r (siegelTubeAct r 1 B (unitToCayley r U₁)) = U₂ := by
  have h₁ := unitToCayley_isHermitian_inv r hU₁ hr₁
  have h₂ := unitToCayley_isHermitian_inv r hU₂ hr₂
  exact ⟨unitToCayley r U₂ - unitToCayley r U₁, h₂.1.sub h₁.1, by
    rw [(isHermitian_siegelTubeAct r 1 h₂.1 h₁.1).2, h₂.2]⟩

/-- `siegelBallAct` preserves $U(r)$, `defectRank`, and `defectNullity`. -/
theorem siegelBallAct_mem_and_defectRank (r : ℕ) {A B U : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hB : B.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    siegelBallAct r A B U ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      defectRank r (siegelBallAct r A B U) = defectRank r U ∧
      defectNullity r (siegelBallAct r A B U) = defectNullity r U := by
  have hact_eq : siegelBallAct r A B U = siegelNum r A B U * (siegelDen r A B U)⁻¹ := rfl
  have huD : IsUnit (siegelDen r A B U).det := isUnit_det_siegelDen hA hB hU
  have huDh : IsUnit (siegelDen r A B U)ᴴ.det := isUnit_det_conj huD
  have hAh_inv : IsUnit ((2 : ℂ) • (Aᴴ)⁻¹).det := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Fintype.card_fin]
    exact IsUnit.mul ((Ne.isUnit two_ne_zero).pow r) (isUnit_det_conj hA).ringInverse
  have huD_inv : IsUnit (siegelDen r A B U)⁻¹.det := by
    simpa [Matrix.det_nonsing_inv] using huD.ringInverse
  have hunit : siegelBallAct r A B U ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hact_eq,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (siegelNum r A B U)ᴴ, ← siegelDen_conj_mul_self hA hB hU,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huD, Matrix.mul_one, Matrix.nonsing_inv_mul _ huDh]
  have hdef_fac : defectOp r (siegelBallAct r A B U) =
      ((2 : ℂ) • (Aᴴ)⁻¹) * defectOp r U * (siegelDen r A B U)⁻¹ := by
    simp only [defectOp, hact_eq]
    conv_lhs => rw [← Matrix.mul_nonsing_inv (siegelDen r A B U) huD]
    rw [← Matrix.sub_mul, siegelDen_sub_siegelNum A B U, ← Matrix.smul_mul]
  have hrk : defectRank r (siegelBallAct r A B U) = defectRank r U := by
    simp only [defectRank, hdef_fac]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ huD_inv,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hAh_inv]
  exact ⟨hunit, hrk, (defectRank_add_defectNullity r _).2.2.trans
    (by rw [hrk, (defectRank_add_defectNullity r U).2.2])⟩

/-- Cayley equivariance: `siegelBallAct` intertwines `siegelTubeAct` on $\mathcal{O}_r(r)$. -/
theorem siegelBallAct_cayleyToUnit (r : ℕ) {A B X : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hB : B.IsHermitian) (hX : X.IsHermitian) :
    siegelBallAct r A B (cayleyToUnit r X) = cayleyToUnit r (siegelTubeAct r A B X) := by
  set P := X + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)
  have huX : IsUnit P.det := isUnit_det_hermitian_shift hX
  have hAh : IsUnit Aᴴ.det := isUnit_det_conj hA
  have huTX : IsUnit (siegelTubeAct r A B X + Complex.I • 1).det :=
    isUnit_det_hermitian_shift (isHermitian_siegelTubeAct r A hB hX).1
  obtain ⟨h1pU, h1mU⟩ := cayleyToUnit_add_sub hX
  have hAX_eq : A * (X * P⁻¹) = (A * X * Aᴴ) * ((Aᴴ)⁻¹ * P⁻¹) := by
    calc A * (X * P⁻¹) = (A * X) * (Aᴴ * (Aᴴ)⁻¹) * P⁻¹ := by
           rw [Matrix.mul_nonsing_inv Aᴴ hAh, Matrix.mul_one, Matrix.mul_assoc]
         _ = (A * X * Aᴴ) * ((Aᴴ)⁻¹ * P⁻¹) := by simp [Matrix.mul_assoc]
  have h2i : (2 * Complex.I) * Complex.I = (-2 : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
  have hB1 : ((2 * Complex.I) : ℂ) • (1 - Complex.I • B) = (2 : ℂ) • (B + Complex.I • 1) := by
    rw [smul_sub, smul_smul, h2i]
    module
  have hB2 : ((2 * Complex.I) : ℂ) • (1 + Complex.I • B) = (2 : ℂ) • (Complex.I • 1 - B) := by
    rw [smul_add, smul_smul, h2i]
    module
  set Q := (2 : ℂ) • ((Aᴴ)⁻¹ * P⁻¹)
  have hDen : siegelDen r A B (cayleyToUnit r X) = (siegelTubeAct r A B X + Complex.I • 1) * Q := by
    rw [siegelDen, h1pU, h1mU, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hAX_eq,
      Matrix.mul_assoc (1 - Complex.I • B), ← smul_mul_assoc (2 * Complex.I), hB1,
      smul_mul_assoc (2 : ℂ) (B + Complex.I • 1), ← smul_add, ← Matrix.add_mul, ← Matrix.mul_smul]
    congr 1
    simp [siegelTubeAct, add_assoc]
  have hNum : siegelNum r A B (cayleyToUnit r X) = (siegelTubeAct r A B X - Complex.I • 1) * Q := by
    rw [siegelNum, h1pU, h1mU, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hAX_eq,
      Matrix.mul_assoc (1 + Complex.I • B), ← smul_mul_assoc (2 * Complex.I), hB2,
      smul_mul_assoc (2 : ℂ) (Complex.I • 1 - B), ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_smul]
    congr 1
    simp only [siegelTubeAct]
    module
  have huQ : IsUnit Q.det := by
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
    exact IsUnit.mul ((Ne.isUnit two_ne_zero).pow _)
      (IsUnit.mul (IsUnit.ringInverse hAh) (IsUnit.ringInverse huX))
  change siegelNum r A B _ * (siegelDen r A B _)⁻¹ = cayleyToUnit r (siegelTubeAct r A B X)
  rw [hNum, hDen, mul_inv_rev_det huTX huQ, ← Matrix.mul_assoc, Matrix.mul_assoc _ Q Q⁻¹,
    Matrix.mul_nonsing_inv Q huQ, Matrix.mul_one]
  rfl

/-- For $V \in U(r)$, `siegelBallAct r V 0 U` equals $V U V^*$ and preserves `defectRank`. -/
theorem siegelBallAct_unitary_conj (r : ℕ) {V U : Matrix (Fin r) (Fin r) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    siegelBallAct r V 0 U = V * U * star V ∧ defectRank r (V * U * star V) = defectRank r U := by
  have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVh_inv : (Vᴴ)⁻¹ = V := inv_eq_of_mul_eq_one (Matrix.mem_unitaryGroup_iff'.mp hV)
  have h2V_inv : ((2 : ℂ) • V)⁻¹ = (2 : ℂ)⁻¹ • Vᴴ := inv_eq_of_mul_eq_one (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, hVVh])
  have hDen : siegelDen r V 0 U = (2 : ℂ) • V := by
    rw [siegelDen, smul_zero, sub_zero, Matrix.one_mul, hVh_inv, two_smul]
    noncomm_ring
  have hNum : siegelNum r V 0 U = (2 : ℂ) • (V * U) := by
    rw [siegelNum, smul_zero, add_zero, Matrix.one_mul, hVh_inv, two_smul]
    noncomm_ring
  have heq : siegelBallAct r V 0 U = V * U * star V := by
    change siegelNum r V 0 U * (siegelDen r V 0 U)⁻¹ = V * U * star V
    rw [hNum, hDen, h2V_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul, Matrix.star_eq_conjTranspose]
  exact ⟨heq, heq ▸ (siegelBallAct_mem_and_defectRank r (isUnit_det_of_unitary hV)
    Matrix.isHermitian_zero hU).2.1⟩

/-! ### 3. Exact $(r + 1)$-orbit partition and partial-Cayley stratification -/

/-- Rank-$k$ Korányi–Wolf Shilov boundary stratum $\mathcal{O}_k(r)$. -/
def shilovCell (r k : ℕ) : Set (Matrix (Fin r) (Fin r) ℂ) :=
  {U ∈ Matrix.unitaryGroup (Fin r) ℂ | defectRank r U = k}

/-- Canonical diagonal unitary representative $u_{r, k} \in \mathcal{O}_k(r)$. -/
def diagOrbitRep (r k : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun i : Fin r ↦ if i.val < k then -1 else 1)

/-- Orthogonal projection $P_{r, k}$ onto the first $k$ coordinates of $\mathbb{C}^r$. -/
def projFirst (r k : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun i : Fin r ↦ if i.val < k then 1 else 0)

/-- Partial Cayley boundary transform on the first $k$ coordinates of $\mathbb{C}^r$. -/
noncomputable def partialCayley (r k : ℕ) (X : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  ((projFirst r k * X * projFirst r k) - Complex.I • projFirst r k +
      Complex.I • (1 - projFirst r k)) *
    (projFirst r k * X * projFirst r k + Complex.I • 1)⁻¹

private lemma projFirst_props (r k : ℕ) :
    (projFirst r k).IsHermitian ∧ projFirst r k * projFirst r k = projFirst r k ∧
      projFirst r k * (1 - projFirst r k) = 0 ∧ (1 - projFirst r k) * projFirst r k = 0 := by
  have hh : (projFirst r k).IsHermitian := by
    rw [Matrix.IsHermitian, projFirst, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp [apply_ite]
  have hidem : projFirst r k * projFirst r k = projFirst r k := by
    rw [projFirst, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hik : i.val < k
    · simp [hik]
    · simp [hik]
  exact ⟨hh, hidem, by rw [Matrix.mul_sub, Matrix.mul_one, hidem, sub_self],
    by rw [Matrix.sub_mul, Matrix.one_mul, hidem, sub_self]⟩

private lemma diagOrbitRep_eq_projFirst (r k : ℕ) :
    diagOrbitRep r k = (1 - projFirst r k) - projFirst r k ∧
      1 + diagOrbitRep r k = (2 : ℂ) • (1 - projFirst r k) ∧
      1 - diagOrbitRep r k = (2 : ℂ) • projFirst r k := by
  have heq : diagOrbitRep r k = (1 - projFirst r k) - projFirst r k := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      by_cases hik : i.val < k
      · simp only [diagOrbitRep, projFirst, Matrix.sub_apply, Matrix.one_apply,
          Matrix.diagonal_apply, hik, ↓reduceIte]
        norm_num
      · simp [diagOrbitRep, projFirst, hik]
    · simp [diagOrbitRep, projFirst, hij]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    module
  · rw [heq]
    module

private lemma projFirst_rank (r : ℕ) {k : ℕ} (hk : k ≤ r) : (projFirst r k).rank = k := by
  classical
  rw [projFirst, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin r // (if i.val < k then (1 : ℂ) else 0) ≠ 0} =
      Fintype.card (Fin k) := Fintype.card_congr
    { toFun := fun x ↦ ⟨x.val.val, by
        by_contra hge
        exact x.prop (by simp [hge])⟩
      invFun := fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [hcard, Fintype.card_fin]

private lemma partialCayley_eq_of_mul {r k : ℕ} {X U₀ : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian)
    (hmul : U₀ * (projFirst r k * X * projFirst r k + Complex.I • 1) =
      (projFirst r k * X * projFirst r k) - Complex.I • projFirst r k +
        Complex.I • (1 - projFirst r k)) : partialCayley r k X = U₀ := by
  have hP := (projFirst_props r k).1
  have hXP : (projFirst r k * X * projFirst r k).IsHermitian := by
    change (projFirst r k * X * projFirst r k)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hX.eq, Matrix.mul_assoc]
  rw [partialCayley, ← hmul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_hermitian_shift hXP), Matrix.mul_one]

/-- For $r \ge 2$, `Fin (r + 1)` has exact cardinality $r + 1 \ge 3$. -/
theorem natCard_orbitIndex (r : ℕ) (hr : 2 ≤ r) :
    Nat.card (Fin (r + 1)) = r + 1 ∧ Fintype.card (Fin (r + 1)) = r + 1 ∧
      3 ≤ Nat.card (Fin (r + 1)) := by
  rw [Nat.card_fin, Fintype.card_fin]
  exact ⟨rfl, rfl, by omega⟩

/-- For $k \le r$, $u_{r, k} \in \mathcal{O}_k(r)$ and has defect nullity $r - k$. -/
theorem diagOrbitRep_mem_shilovCell (r : ℕ) {k : ℕ} (hk : k ≤ r) :
    diagOrbitRep r k ∈ shilovCell r k ∧ defectNullity r (diagOrbitRep r k) = r - k := by
  have hP := projFirst_props r k
  have hd := diagOrbitRep_eq_projFirst r k
  have hunit : diagOrbitRep r k ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hd.1, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq]
    calc ((1 - projFirst r k) - projFirst r k) * ((1 - projFirst r k) - projFirst r k)
           = 1 - (4 : ℂ) • (projFirst r k - projFirst r k * projFirst r k) := by
             rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
             simp only [add_smul, one_smul]
             noncomm_ring
         _ = 1 := by rw [hP.2.1, sub_self, smul_zero, sub_zero]
  have hu2 : IsUnit (((2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (Ne.isUnit two_ne_zero).pow _
  have hrk : defectRank r (diagOrbitRep r k) = k := by
    rw [defectRank, defectOp, hd.2.2, ← Matrix.one_mul (projFirst r k), ← Matrix.smul_mul,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu2, projFirst_rank r hk]
  exact ⟨⟨hunit, hrk⟩, (defectRank_add_defectNullity r _).2.2.trans (by rw [hrk])⟩

/-- All $r + 1$ strata $\mathcal{O}_k(r)$ are nonempty and pairwise disjoint. -/
theorem shilovCell_nonempty_and_disjoint (r : ℕ) :
    (∀ k : Fin (r + 1), (shilovCell r k.val).Nonempty) ∧
      Pairwise (fun k₁ k₂ : Fin (r + 1) ↦ Disjoint (shilovCell r k₁.val) (shilovCell r k₂.val)) :=
  ⟨fun k ↦ ⟨diagOrbitRep r k.val, (diagOrbitRep_mem_shilovCell r (Nat.lt_succ_iff.mp k.isLt)).1⟩,
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Fin.ext (h₁.2.symm.trans h₂.2))⟩

/-- Exhaustive $(r + 1)$-stratum partition of $U(r)$. -/
theorem iUnion_shilovCell_eq_unitary (r : ℕ) : (⋃ k : Fin (r + 1), shilovCell r k.val) =
      (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) := by
  ext U
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨_, hk⟩ ↦ hk.1, fun hU ↦
    ⟨⟨defectRank r U, Nat.lt_succ_of_le (defectRank_add_defectNullity r U).2.1⟩, hU, rfl⟩⟩

/-- For $k \le r$ and Hermitian $X$, `partialCayley r k X` lies in $\mathcal{O}_k(r)$. -/
theorem partialCayley_mem_shilovCell (r : ℕ) {k : ℕ} (hk : k ≤ r)
    {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) :
    partialCayley r k X ∈ shilovCell r k ∧
      siegelBallAct r 1 (projFirst r k * X * projFirst r k) (diagOrbitRep r k) =
        partialCayley r k X := by
  set P := projFirst r k
  have hP := projFirst_props r k
  have hd := diagOrbitRep_eq_projFirst r k
  set XP := P * X * P
  have hXP_herm : XP.IsHermitian := by
    change (P * X * P)ᴴ = P * X * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.1.eq, hX.eq, Matrix.mul_assoc]
  have hXP_P : XP * P = XP := by rw [Matrix.mul_assoc (P * X) P P, hP.2.1]
  have h2i : (-2 * Complex.I) * Complex.I = (2 : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
  have hDen : siegelDen r 1 XP (diagOrbitRep r k) =
      ((-2 * Complex.I) : ℂ) • (XP + Complex.I • 1) := by
    rw [siegelDen, Matrix.conjTranspose_one, inv_one, Matrix.one_mul, Matrix.mul_one, hd.2.1,
      hd.2.2, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hXP_P, smul_add,
      smul_smul, h2i]
    module
  have hNrhs : ((-2 * Complex.I) : ℂ) • (XP - Complex.I • P + Complex.I • (1 - P)) =
      (-2 * Complex.I) • XP - (2 : ℂ) • P + (2 : ℂ) • (1 - P) := by
    rw [smul_add, smul_sub, smul_smul, smul_smul, h2i]
  have hNum : siegelNum r 1 XP (diagOrbitRep r k) =
      ((-2 * Complex.I) : ℂ) • (XP - Complex.I • P + Complex.I • (1 - P)) := by
    rw [siegelNum, Matrix.conjTranspose_one, inv_one, Matrix.one_mul, Matrix.mul_one, hd.2.1,
      hd.2.2, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hXP_P, hNrhs]
    dsimp [P]
    module
  have huA : IsUnit (XP + Complex.I • 1).det := isUnit_det_hermitian_shift hXP_herm
  have hm2i : (-2 * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  have hinvDen : (((-2 * Complex.I) : ℂ) • (XP + Complex.I • 1))⁻¹ =
      ((-2 * Complex.I) : ℂ)⁻¹ • (XP + Complex.I • 1)⁻¹ :=
    inv_eq_of_mul_eq_one (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hm2i, one_smul,
        Matrix.mul_nonsing_inv _ huA])
  have hsiegel : siegelBallAct r 1 XP (diagOrbitRep r k) = partialCayley r k X := by
    change siegelNum r 1 XP (diagOrbitRep r k) * (siegelDen r 1 XP (diagOrbitRep r k))⁻¹ = _
    rw [hNum, hDen, hinvDen, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hm2i,
      one_smul]
    rfl
  have hrep := (diagOrbitRep_mem_shilovCell r hk).1
  have hact := siegelBallAct_mem_and_defectRank r
    (isUnit_det_of_unitary (Matrix.unitaryGroup (Fin r) ℂ).one_mem) hXP_herm hrep.1
  exact ⟨⟨hsiegel ▸ hact.1, (hsiegel ▸ hact.2.1).trans hrep.2⟩, hsiegel⟩

/-- At $X = 0$, `partialCayley` recovers $u_{r, k}$, and at $k = r$ it equals `cayleyToUnit`. -/
theorem partialCayley_zero_and_top (r k : ℕ) (X : Matrix (Fin r) (Fin r) ℂ) :
    partialCayley r k 0 = diagOrbitRep r k ∧ partialCayley r r X = cayleyToUnit r X := by
  refine ⟨partialCayley_eq_of_mul Matrix.isHermitian_zero ?_, ?_⟩
  · rw [(diagOrbitRep_eq_projFirst r k).1, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_sub,
      Matrix.mul_smul, Matrix.mul_one]
    module
  · have hPr : projFirst r r = 1 := by
      rw [projFirst, ← Matrix.diagonal_one]
      congr 1
      ext i
      simp [i.isLt]
    simp [partialCayley, cayleyToUnit, hPr]

private lemma exists_unitary_block_frame {r k : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (hrk : defectRank r U = k) :
    ∃ V : Matrix (Fin r) (Fin r) ℂ, V ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      (Vᴴ * U * V) * (1 - projFirst r k) = 1 - projFirst r k ∧
      (1 - projFirst r k) * (Vᴴ * U * V) = 1 - projFirst r k ∧
      IsUnit (((1 - Vᴴ * U * V) + (1 - projFirst r k)).det) := by
  have hkle : k ≤ r := hrk ▸ (defectRank_add_defectNullity r U).2.1
  let eLp := (EuclideanSpace.equiv (Fin r) ℂ).symm.toLinearEquiv
  let f := Matrix.toEuclideanLin (1 - U)
  have hfr_range : Module.finrank ℂ ↥f.range = k := by
    have hr_eq : f.range = (1 - U).mulVecLin.range.map eLp.toLinearMap :=
      Submodule.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨(1 - U) *ᵥ x.ofLp, ⟨x.ofLp, rfl⟩, hx⟩,
        fun ⟨_, ⟨v, rfl⟩, hy⟩ ↦ ⟨eLp v, hy⟩⟩
    exact (hr_eq ▸ LinearEquiv.finrank_map_eq eLp _).trans hrk
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := f.ker
  have hfr_W : Module.finrank ℂ ↥W = r - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [finrank_euclideanSpace_fin, hfr_range] at hrn
    change k + Module.finrank ℂ ↥W = r at hrn
    omega
  have hfr_Wo : Module.finrank ℂ ↥Wᗮ = k := by
    have ho := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hfr_W] at ho
    omega
  let bO := stdOrthonormalBasis ℂ ↥Wᗮ
  let bW := stdOrthonormalBasis ℂ ↥W
  let colVec : Fin r → EuclideanSpace ℂ (Fin r) := fun j ↦
    if hj : j.val < k then (bO ⟨j.val, by omega⟩).val else (bW ⟨j.val - k, by omega⟩).val
  have hon : Orthonormal ℂ colVec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val < k
    · by_cases hj : j.val < k
      · simp only [colVec, hi, hj, ↓reduceDIte]
        have horth := orthonormal_iff_ite.mp bO.orthonormal ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        simpa [show (⟨i.val, by omega⟩ : Fin (Module.finrank ℂ ↥Wᗮ)) = ⟨j.val, by omega⟩ ↔
          i = j by simp [Fin.ext_iff]] using horth
      · simp only [colVec, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
        exact Submodule.inner_left_of_mem_orthogonal
          (bW ⟨j.val - k, by omega⟩).prop (bO ⟨i.val, by omega⟩).prop
    · by_cases hj : j.val < k
      · simp only [colVec, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal
          (bW ⟨i.val - k, by omega⟩).prop (bO ⟨j.val, by omega⟩).prop
      · simp only [colVec, hi, hj, ↓reduceDIte]
        have horth := orthonormal_iff_ite.mp bW.orthonormal
          ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩
        have heq : (⟨i.val - k, by omega⟩ : Fin (Module.finrank ℂ ↥W)) =
            ⟨j.val - k, by omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]
          omega
        simpa [heq] using horth
  let V : Matrix (Fin r) (Fin r) ℂ := fun a j ↦ (colVec j).ofLp a
  have hVhV : Vᴴ * V = 1 := Matrix.ext fun i j ↦ by
    have hinner := orthonormal_iff_ite.mp hon i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
    change ∑ x : Fin r, star ((colVec i).ofLp x) * (colVec j).ofLp x = _
    simpa [dotProduct, Matrix.one_apply] using hinner
  have hVunit : V ∈ Matrix.unitaryGroup (Fin r) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hVhV
  have hU_fix : ∀ j : Fin r, ¬ j.val < k → U *ᵥ (colVec j).ofLp = (colVec j).ofLp := fun j hj ↦ by
    have hker : eLp ((1 - U) *ᵥ (colVec j).ofLp) = 0 := by
      change f (colVec j) = 0
      simp only [colVec, hj, ↓reduceDIte]
      exact (bW ⟨j.val - k, by omega⟩).prop
    have h0 : (1 - U) *ᵥ (colVec j).ofLp = 0 := eLp.injective (hker.trans eLp.map_zero.symm)
    exact (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using h0)).symm
  set Q := 1 - projFirst r k
  have hQ_diag : Q = Matrix.diagonal (fun m : Fin r ↦ if m.val < k then 0 else 1) :=
    Matrix.ext fun m n ↦ by
      by_cases hmn : m = n
      · subst hmn
        simp [Q, projFirst, apply_ite]
      · simp [Q, projFirst, hmn]
  set U' := Vᴴ * U * V
  have hU'_col : ∀ (a j : Fin r), ¬ j.val < k → U' a j = (1 : Matrix (Fin r) (Fin r) ℂ) a j :=
    fun a j hj ↦ by
      have hUV : ∀ b : Fin r, (U * V) b j = V b j := fun b ↦ congrFun (hU_fix j hj) b
      have heq : (Vᴴ * (U * V)) a j = (Vᴴ * V) a j := by simp [Matrix.mul_apply, hUV]
      change ((Vᴴ * U) * V) a j = (1 : Matrix (Fin r) (Fin r) ℂ) a j
      rw [Matrix.mul_assoc, heq, hVhV]
  have hUQ : U' * Q = Q := Matrix.ext fun a j ↦ by
    rw [hQ_diag, Matrix.mul_diagonal]
    by_cases hj : j.val < k
    · by_cases haj : a = j
      · subst haj
        simp [hj]
      · simp [hj, haj]
    · by_cases haj : a = j
      · subst haj
        simp [hU'_col a a hj, hj]
      · simp [hU'_col a j hj, haj]
  have hU'hU' : U'ᴴ * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp (unitary_conj_mem hVunit hU)
  have hQh : Qᴴ = Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (projFirst_props r k).1.eq]
  have hQU : Q * U' = Q := by
    have h1 : U'ᴴ * (U' * Q) = U'ᴴ * Q := congrArg (U'ᴴ * ·) hUQ
    rw [← Matrix.mul_assoc, hU'hU', Matrix.one_mul] at h1
    simpa [Matrix.conjTranspose_mul, hQh] using (congrArg Matrix.conjTranspose h1).symm
  have hQQ : Q * Q = Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (projFirst_props r k).2.1]
    abel
  refine ⟨V, hVunit, hUQ, hQU, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  set w : Fin r → ℂ := u - v
  have hMw : ((1 - U') + Q) *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hQw : Q *ᵥ w = 0 := by
    have hm := congrArg (Q *ᵥ ·) hMw
    rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hQU, sub_self,
      zero_add, hQQ, Matrix.mulVec_zero] at hm
    exact hm
  have h1U'w : (1 - U') *ᵥ w = 0 := by simpa [Matrix.add_mulVec, hQw] using hMw
  have hQ_range_le : Q.mulVecLin.range ≤ (1 - U').mulVecLin.ker := by
    rintro y ⟨z, rfl⟩
    change (1 - U') *ᵥ (Q *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hUQ, sub_self, Matrix.zero_mulVec]
  have hQ_kerP : Q.mulVecLin.range = (projFirst r k).mulVecLin.ker := Submodule.ext fun y ↦
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ (by
        change projFirst r k *ᵥ (Q *ᵥ z) = 0
        rw [Matrix.mulVec_mulVec, (projFirst_props r k).2.2.1, Matrix.zero_mulVec]),
      fun hy ↦ ⟨y, by
        change projFirst r k *ᵥ y = 0 at hy
        change (1 - projFirst r k) *ᵥ y = y
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hy, sub_zero]⟩⟩
  have hQ_rk : Module.finrank ℂ ↥Q.mulVecLin.range = r - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (projFirst r k).mulVecLin
    rw [Module.finrank_fin_fun, ← hQ_kerP] at hrn
    have hpr : Module.finrank ℂ ↥(projFirst r k).mulVecLin.range = k := projFirst_rank r hkle
    omega
  have hVstar : Vᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hVhV
  have hrkU' : defectRank r U' = k := by
    have heqU' : U' = Vᴴ * U * star Vᴴ := by simp [U', Matrix.star_eq_conjTranspose]
    rw [heqU', (siegelBallAct_unitary_conj r hVstar hU).2, hrk]
  have hker_rk : Module.finrank ℂ ↥(1 - U').mulVecLin.ker = r - k :=
    (defectRank_add_defectNullity r U').2.2.trans (by rw [hrkU'])
  have hker_eq : Q.mulVecLin.range = (1 - U').mulVecLin.ker :=
    Submodule.eq_of_le_of_finrank_eq hQ_range_le (hQ_rk.trans hker_rk.symm)
  obtain ⟨z, hz⟩ := (hker_eq ▸ h1U'w : w ∈ Q.mulVecLin.range)
  change Q *ᵥ z = w at hz
  rw [← hz, Matrix.mulVec_mulVec, hQQ, hz] at hQw
  exact sub_eq_zero.mp hQw

/-- Every $U \in \mathcal{O}_k(r)$ conjugates to `partialCayley r k X` by some $V \in U(r)$. -/
theorem exists_partialCayley_conj (r k : ℕ) {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ shilovCell r k) :
    ∃ V X : Matrix (Fin r) (Fin r) ℂ, V ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      X.IsHermitian ∧ projFirst r k * X * projFirst r k = X ∧
      U = V * partialCayley r k X * star V := by
  obtain ⟨V, hV, hUQ, hQU, huM⟩ := exists_unitary_block_frame hU.1 hU.2
  set P := projFirst r k
  set Q := 1 - P
  set U' := Vᴴ * U * V
  set M := (1 - U') + Q
  have hP := projFirst_props r k
  have hPh : Pᴴ = P := hP.1.eq
  have hQh : Qᴴ = Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hPQ1 : P + Q = 1 := by simp [Q]
  have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hQQ : Q * Q = Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.2.1]
    abel
  have hU'P_comm : U' * P = P * U' := by
    have h1 : U' - U' * P = 1 - P := by simpa [Q, Matrix.mul_sub] using hUQ
    have h2 : U' - P * U' = 1 - P := by simpa [Q, Matrix.sub_mul] using hQU
    simpa [sub_sub_cancel] using congrArg (U' - ·) (h1.trans h2.symm)
  set W := U' * P - Q
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hU'U' : U'ᴴ * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp (unitary_conj_mem hV hU.1)
    have hPU'h : P * U'ᴴ = U'ᴴ * P := by
      simpa [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hU'P_comm
    have hmid1 : (P * U'ᴴ) * Q = 0 := by rw [hPU'h, Matrix.mul_assoc, hP.2.2.1, Matrix.mul_zero]
    have hmid2 : Q * (U' * P) = 0 := by rw [hU'P_comm, ← Matrix.mul_assoc, hP.2.2.2, zero_mul]
    change (U' * P - Q)ᴴ * (U' * P - Q) = 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPh, hQh]
    calc (P * U'ᴴ - Q) * (U' * P - Q)
           = P * (U'ᴴ * U') * P - (P * U'ᴴ) * Q - Q * (U' * P) + Q * Q := by noncomm_ring
         _ = 1 := by rw [hU'U', Matrix.mul_one, hP.2.1, hmid1, hmid2, hQQ, sub_zero, sub_zero, hPQ1]
  have h1mW : 1 - W = ((1 - U') * P) + (2 : ℂ) • Q := by
    simp only [W, Q, two_smul]
    noncomm_ring
  have hu1mW : IsUnit (1 - W).det := by
    have hMP : M * P = (1 - U') * P := by
      simp only [M, Q]
      rw [Matrix.add_mul, hP.2.2.2, add_zero]
    have hMQ : M * Q = Q := by
      simp only [M]
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hUQ, sub_self, zero_add, hQQ]
    have hfac : 1 - W = M * (P + (2 : ℂ) • Q) := by
      rw [Matrix.mul_add, hMP, Matrix.mul_smul, hMQ, h1mW]
    have hinv_diag : (P + (2 : ℂ) • Q) * (P + (2 : ℂ)⁻¹ • Q) = 1 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP.2.1, hP.2.2.1, hP.2.2.2, hQQ, smul_zero,
        smul_zero, mul_inv_cancel₀ two_ne_zero, one_smul]
      simp only [add_zero, zero_add]
      exact hPQ1
    have hd := congrArg Matrix.det hinv_diag
    rw [Matrix.det_mul, Matrix.det_one] at hd
    rw [hfac, Matrix.det_mul]
    exact IsUnit.mul huM (IsUnit.of_mul_eq_one _ hd)
  have hWinv := unitToCayley_isHermitian_inv r hW_unit
    ((defectRank_eq_self_iff_isUnit_det r W).mpr hu1mW)
  set X := unitToCayley r W
  have h1pW_Q : (1 + W) * Q = 0 := by
    have h1pW : 1 + W = (1 + U') * P := by
      simp only [W, Q]
      noncomm_ring
    rw [h1pW, Matrix.mul_assoc, hP.2.2.1, Matrix.mul_zero]
  have h1mW_Q : (1 - W) * Q = (2 : ℂ) • Q := by
    rw [h1mW, Matrix.add_mul, Matrix.mul_assoc, hP.2.2.1, Matrix.mul_zero, zero_add,
      Matrix.smul_mul, hQQ]
  have h1mWinv_Q : (1 - W)⁻¹ * Q = (2 : ℂ)⁻¹ • Q := by
    calc (1 - W)⁻¹ * Q = (2 : ℂ)⁻¹ • ((1 - W)⁻¹ * ((2 : ℂ) • Q)) := by
           rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
         _ = (2 : ℂ)⁻¹ • Q := by
           rw [← h1mW_Q, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 - W) hu1mW, Matrix.one_mul]
  have hXQ : X * Q = 0 := by
    change (Complex.I • ((1 + W) * (1 - W)⁻¹)) * Q = 0
    rw [Matrix.smul_mul, Matrix.mul_assoc, h1mWinv_Q, Matrix.mul_smul, h1pW_Q, smul_zero, smul_zero]
  have hQX : Q * X = 0 := by
    simpa [Matrix.conjTranspose_mul, hWinv.1.eq, hQh] using congrArg Matrix.conjTranspose hXQ
  have hPXP : P * X * P = X := by
    rw [show P = 1 - Q by simp [Q], Matrix.sub_mul, Matrix.one_mul, hQX, sub_zero, Matrix.mul_sub,
      Matrix.mul_one, hXQ, sub_zero]
  have hPC_eq_U' : partialCayley r k X = U' := partialCayley_eq_of_mul hWinv.1 (by
    have hW_mul : W * (X + Complex.I • 1) = X - Complex.I • 1 := by
      rw [← hWinv.2, cayleyToUnit, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_det_hermitian_shift hWinv.1), Matrix.mul_one]
    have hU'_eq : U' = W + (2 : ℂ) • Q := by
      calc U' = U' * P + Q := by rw [← hUQ, ← Matrix.mul_add, hPQ1, Matrix.mul_one]
           _ = W + (2 : ℂ) • Q := by
             dsimp [W]
             module
    rw [hPXP, hU'_eq, Matrix.add_mul, hW_mul, Matrix.smul_mul, Matrix.mul_add, hQX, zero_add,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
    dsimp [Q]
    module)
  refine ⟨V, X, hV, hWinv.1, hPXP, ?_⟩
  rw [hPC_eq_U', Matrix.star_eq_conjTranspose]
  calc U = (V * Vᴴ) * U * (V * Vᴴ) := by simp [hVVh]
       _ = V * (Vᴴ * U * V) * Vᴴ := by simp [Matrix.mul_assoc]

/-- **Korányi–Wolf Orbit Theorem**: $\mathcal{O}_k(r) = P_r \cdot u_{r, k}$ for $k \le r$. -/
theorem shilovCell_eq_siegelOrbit (r : ℕ) {k : ℕ} (hk : k ≤ r) (U : Matrix (Fin r) (Fin r) ℂ) :
    U ∈ shilovCell r k ↔ ∃ A B : Matrix (Fin r) (Fin r) ℂ,
      IsUnit A.det ∧ B.IsHermitian ∧ siegelBallAct r A B (diagOrbitRep r k) = U := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨V, X, hV, hX, hPXP, rfl⟩ := exists_partialCayley_conj r k hU
    have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have huV : IsUnit V.det := isUnit_det_of_unitary hV
    have hVh_inv : (Vᴴ)⁻¹ = V := inv_eq_of_mul_eq_one hVhV
    set B := V * X * Vᴴ
    have hB : B.IsHermitian := by
      change (V * X * Vᴴ)ᴴ = V * X * Vᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hX.eq, Matrix.mul_assoc]
    have hpc := (partialCayley_mem_shilovCell r hk hX).2
    rw [hPXP] at hpc
    have hBV : B * V = V * X := by simp [B, Matrix.mul_assoc, hVhV]
    have hDen : siegelDen r V B (diagOrbitRep r k) = V * siegelDen r 1 X (diagOrbitRep r k) := by
      simp only [siegelDen, hVh_inv, Matrix.conjTranspose_one, inv_one, Matrix.one_mul,
        Matrix.sub_mul, Matrix.smul_mul, hBV, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_assoc]
    have hNum : siegelNum r V B (diagOrbitRep r k) = V * siegelNum r 1 X (diagOrbitRep r k) := by
      simp only [siegelNum, hVh_inv, Matrix.conjTranspose_one, inv_one, Matrix.one_mul,
        Matrix.add_mul, Matrix.smul_mul, hBV, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_assoc]
    have huD1 : IsUnit (siegelDen r 1 X (diagOrbitRep r k)).det :=
      isUnit_det_siegelDen (isUnit_det_of_unitary (Matrix.unitaryGroup (Fin r) ℂ).one_mem)
        hX (diagOrbitRep_mem_shilovCell r hk).1.1
    refine ⟨V, B, huV, hB, ?_⟩
    change siegelNum r V B (diagOrbitRep r k) * (siegelDen r V B (diagOrbitRep r k))⁻¹ = _
    rw [hNum, hDen, mul_inv_rev_det huV huD1, inv_eq_of_mul_eq_one hVVh,
      ← Matrix.star_eq_conjTranspose, ← hpc]
    simp [siegelBallAct, siegelNum, siegelDen, Matrix.mul_assoc]
  · rintro ⟨A, B, hA, hB, rfl⟩
    have hu_rep := (diagOrbitRep_mem_shilovCell r hk).1
    have hact := siegelBallAct_mem_and_defectRank r hA hB hu_rep.1
    exact ⟨hact.1, hact.2.1.trans hu_rep.2⟩

/-- Singular Cayley obstruction: $\det(I_r - U) = 0$ for $k < r$ and $U \in \mathcal{O}_k(r)$. -/
theorem not_isUnit_det_defect_of_lt (r : ℕ) {k : ℕ} (hk : k < r)
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ shilovCell r k) :
    ¬ IsUnit (defectOp r U).det ∧ (defectOp r U).det = 0 := by
  have hnu : ¬ IsUnit (defectOp r U).det := by
    rw [← defectRank_eq_self_iff_isUnit_det, hU.2]
    omega
  exact ⟨hnu, by_contra fun hne ↦ hnu (Ne.isUnit hne)⟩

/-! ### 4. Closure order and archimedean Siegel–Weil support filtrations -/

/-- Closed Siegel–Weil boundary support stage $F_k(r)$. -/
def closedStage (r k : ℕ) : Set (Matrix (Fin r) (Fin r) ℂ) :=
  {U ∈ Matrix.unitaryGroup (Fin r) ℂ | defectRank r U ≤ k}

/-- Continuous boundary degeneration curve $t \mapsto u_{r, j, k}(t)$. -/
noncomputable def degenCurve (r j k : ℕ) (t : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun i : Fin r ↦
    if i.val < j then -1
    else if i.val < k then (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ))⁻¹ else 1)

/-- Siegel–Weil vanishing submodule $V_k(r) \subseteq C(U(r), \mathbb{C})$. -/
def vanishSubmod (r k : ℕ) : Submodule ℂ C(Matrix.unitaryGroup (Fin r) ℂ, ℂ) where
  carrier := {f | ∀ U : Matrix.unitaryGroup (Fin r) ℂ, defectRank r U.val ≤ k → f U = 0}
  add_mem' hf hg U hU := by simp [hf U hU, hg U hU]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hf U hU := by simp [hf U hU]

/-- Principal $(k + 1) \times (k + 1)$ defect-minor test function on $U(r)$. -/
def minorTest (r k : ℕ) (hk : k < r) : C(Matrix.unitaryGroup (Fin r) ℂ, ℂ) where
  toFun U := ((defectOp r U.val).submatrix (Fin.castLE hk) (Fin.castLE hk)).det
  continuous_toFun := by
    refine (continuous_matrix fun i j ↦ ?_).matrix_det
    change Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ ↦
      (1 : Matrix (Fin r) (Fin r) ℂ) (Fin.castLE hk i) (Fin.castLE hk j) -
        U.val (Fin.castLE hk i) (Fin.castLE hk j))
    exact continuous_const.sub ((continuous_apply (Fin.castLE hk j)).comp
      ((continuous_apply (Fin.castLE hk i)).comp continuous_subtype_val))

/-- Stage-support predicate $V_k(r) \subseteq \ker \mu$ for boundary linear functionals. -/
def IsStageSupported (r k : ℕ) (μ : C(Matrix.unitaryGroup (Fin r) ℂ, ℂ) →ₗ[ℂ] ℂ) : Prop :=
  vanishSubmod r k ≤ LinearMap.ker μ

/-- $U \in U(r)$ lies in $F_k(r)$ iff all $(k + 1) \times (k + 1)$ minors of $I_r - U$ vanish. -/
theorem mem_closedStage_iff_minors (r k : ℕ) {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    U ∈ closedStage r k ↔
      ∀ p q : Fin (k + 1) → Fin r, ((defectOp r U).submatrix p q).det = 0 := by
  change U ∈ Matrix.unitaryGroup (Fin r) ℂ ∧ (defectOp r U).rank ≤ k ↔ _
  simp only [hU, true_and]
  exact rank_le_iff_minor_zero (defectOp r U)

/-- Every stage $F_k(r)$ is closed and equals $\bigcup_{j=0}^k \mathcal{O}_j(r)$. -/
theorem isClosed_closedStage (r k : ℕ) :
    IsClosed (closedStage r k) ∧ closedStage r k = ⋃ j : Fin (k + 1), shilovCell r j.val := by
  refine ⟨?_, ?_⟩
  · have hcont_conj : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ ↦ Uᴴ) :=
      continuous_matrix fun i j ↦
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have hunit_closed : IsClosed (Matrix.unitaryGroup (Fin r) ℂ :
        Set (Matrix (Fin r) (Fin r) ℂ)) := by
      have heq : (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) =
          {U | Uᴴ * U = 1} := Set.ext fun _ ↦ Matrix.mem_unitaryGroup_iff'
      exact heq ▸ isClosed_eq (hcont_conj.mul continuous_id) continuous_const
    have heq : {U : Matrix (Fin r) (Fin r) ℂ | defectRank r U ≤ k} =
        ⋂ (p : Fin (k + 1) → Fin r) (q : Fin (k + 1) → Fin r),
          {U | ((defectOp r U).submatrix p q).det = 0} := by
      ext U
      simp only [Set.mem_iInter]
      exact rank_le_iff_minor_zero (defectOp r U)
    refine hunit_closed.inter (heq ▸ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
      isClosed_eq ((continuous_matrix fun a b ↦ ?_).matrix_det) continuous_const)
    change Continuous (fun U : Matrix (Fin r) (Fin r) ℂ ↦
      (1 : Matrix (Fin r) (Fin r) ℂ) (p a) (q b) - U (p a) (q b))
    exact continuous_const.sub ((continuous_apply (q b)).comp (continuous_apply (p a)))
  · ext U
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨hU, hle⟩ ↦ ⟨⟨defectRank r U, Nat.lt_succ_of_le hle⟩, hU, rfl⟩,
      fun ⟨j, hU, hrk⟩ ↦ ⟨hU, hrk ▸ Nat.lt_succ_iff.mp j.isLt⟩⟩

/-- For $j \le k \le r$, `degenCurve r j k` ($t > 0$) tends in $\mathcal{O}_k(r)$ to $u_{r, j}$. -/
theorem degenCurve_tendsto_and_mem (r : ℕ) {j k : ℕ} (hjk : j ≤ k) (hkr : k ≤ r) :
    (∀ t : ℝ, t ∈ Set.Ioi 0 → degenCurve r j k t ∈ shilovCell r k) ∧
      Filter.Tendsto (degenCurve r j k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (diagOrbitRep r j)) ∧
      diagOrbitRep r j ∈ closure (shilovCell r k) := by
  have hden_ne : ∀ t : ℝ, (1 + Complex.I * (t : ℂ)) ≠ 0 := fun t h0 ↦ by
    simpa using congrArg Complex.re h0
  have hmem : ∀ t : ℝ, t ∈ Set.Ioi 0 → degenCurve r j k t ∈ shilovCell r k := fun t ht ↦ by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    let Xt : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.diagonal (fun i : Fin r ↦ if i.val < j then 0 else ((t⁻¹ : ℝ) : ℂ))
    have hXt : Xt.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1
      ext i
      by_cases hij : i.val < j
      · simp [hij]
      · simp [hij]
    have hPXP : projFirst r k * Xt * projFirst r k = Matrix.diagonal (fun a : Fin r ↦
        if a.val < j then 0 else if a.val < k then (t : ℂ)⁻¹ else 0) := by
      rw [projFirst, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      ext a
      by_cases haj : a.val < j
      · simp [haj, lt_of_lt_of_le haj hjk]
      · by_cases hak : a.val < k
        · simp [haj, hak]
        · simp [haj, hak]
    have heq : partialCayley r k Xt = degenCurve r j k t := partialCayley_eq_of_mul hXt (by
      rw [hPXP]
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases haj : a.val < j
        · simp [degenCurve, projFirst, haj, lt_of_lt_of_le haj hjk]
        · by_cases hak : a.val < k
          · simp only [degenCurve, projFirst, Matrix.diagonal_mul, Matrix.add_apply,
              Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, haj,
              hak, ↓reduceIte, smul_eq_mul]
            have hne := hden_ne t
            field_simp [hne, ht_ne]
            ring_nf
          · simp [degenCurve, projFirst, haj, hak]
      · simp [degenCurve, projFirst, Matrix.diagonal_mul, hab])
    exact heq ▸ (partialCayley_mem_shilovCell r hkr hXt).1
  have hcont : Continuous (degenCurve r j k) := continuous_matrix fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp only [degenCurve, Matrix.diagonal_apply_eq]
      by_cases haj : a.val < j
      · simp only [haj, ↓reduceIte]
        exact continuous_const
      · by_cases hak : a.val < k
        · simp only [haj, hak, ↓reduceIte]
          exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).mul
            ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).inv₀ hden_ne)
        · simp only [haj, hak, ↓reduceIte]
          exact continuous_const
    · simp only [degenCurve, Matrix.diagonal_apply_ne _ hab]
      exact continuous_const
  have h0 : degenCurve r j k 0 = diagOrbitRep r j := by
    rw [degenCurve, diagOrbitRep]
    congr 1
    ext a
    by_cases haj : a.val < j
    · simp [haj]
    · simp [haj]
  have htend : Filter.Tendsto (degenCurve r j k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (diagOrbitRep r j)) := h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnb : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine ⟨hmem, htend, mem_closure_of_tendsto htend ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hmem t ht

/-- **Korányi–Wolf Orbit Closure Theorem**: $\overline{\mathcal{O}_k(r)} = F_k(r)$ for $k \le r$. -/
theorem closure_shilovCell_eq_closedStage (r : ℕ) {k : ℕ} (hk : k ≤ r) :
    closure (shilovCell r k) = closedStage r k := by
  apply Subset.antisymm
  · exact (isClosed_closedStage r k).1.closure_subset_iff.mpr fun U hU ↦ ⟨hU.1, le_of_eq hU.2⟩
  · intro U ⟨hUu, hle⟩
    set j := defectRank r U
    have hjr : j ≤ r := hle.trans hk
    obtain ⟨A, B, hA, hB, hAB⟩ := (shilovCell_eq_siegelOrbit r hjr U).mp ⟨hUu, rfl⟩
    have hdeg := degenCurve_tendsto_and_mem r hle hk
    have hu_den : IsUnit (siegelDen r A B (diagOrbitRep r j)).det :=
      isUnit_det_siegelDen hA hB (diagOrbitRep_mem_shilovCell r hjr).1.1
    have hcont_num : Continuous (siegelNum r A B) := by
      unfold siegelNum
      fun_prop
    have hcont_den : Continuous (siegelDen r A B) := by
      unfold siegelDen
      fun_prop
    have hci : ContinuousAt Ring.inverse (siegelDen r A B (diagOrbitRep r j)).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hu_den.ne_zero
    have hcont_at : ContinuousAt (siegelBallAct r A B) (diagOrbitRep r j) :=
      hcont_num.continuousAt.mul ((continuousAt_matrix_inv _ hci).comp hcont_den.continuousAt)
    have htend : Filter.Tendsto (fun t : ℝ ↦ siegelBallAct r A B (degenCurve r j k t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds U) := hAB ▸ hcont_at.tendsto.comp hdeg.2.1
    have hnb : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hdt : degenCurve r j k t ∈ shilovCell r k := hdeg.1 t ht
    have hact := siegelBallAct_mem_and_defectRank r hA hB hdt.1
    exact ⟨hact.1, hact.2.1.trans hdt.2⟩

/-- Strictly increasing filtration $F_0(r) = \{I_r\} \subsetneq \dots \subsetneq F_r(r) = U(r)$. -/
theorem closedStage_strict_filtration (r : ℕ) :
    closedStage r 0 = {1} ∧
      closedStage r r = (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) ∧
      ∀ k : ℕ, k < r → closedStage r k ⊂ closedStage r (k + 1) := by
  refine ⟨?_, Set.ext fun U ↦ ⟨fun h ↦ h.1, fun hU ↦ ⟨hU, (defectRank_add_defectNullity r U).2.1⟩⟩,
    fun k hk ↦ ?_⟩
  · ext U
    simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hr0⟩ ↦ ?_, ?_⟩
    · have hbot : (1 - U).mulVecLin.range = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr0)
      have hz : 1 - U = 0 := Matrix.ext fun i j ↦ by
        have hmem : (1 - U) *ᵥ Pi.single j 1 ∈ (⊥ : Submodule ℂ (Fin r → ℂ)) :=
          hbot ▸ LinearMap.mem_range_self _ (Pi.single j 1)
        rw [Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
      exact (sub_eq_zero.mp hz).symm
    · rintro rfl
      exact ⟨(Matrix.unitaryGroup (Fin r) ℂ).one_mem, le_of_eq (defectRank_one r)⟩
  · rw [Set.ssubset_def]
    refine ⟨fun U hU ↦ ⟨hU.1, Nat.le_succ_of_le hU.2⟩, fun hsub ↦ ?_⟩
    have hmem := (diagOrbitRep_mem_shilovCell r (Nat.succ_le_of_lt hk)).1
    have hle : defectRank r (diagOrbitRep r (k + 1)) ≤ k := (hsub ⟨hmem.1, le_of_eq hmem.2⟩).2
    rw [hmem.2] at hle
    omega

private lemma minorTest_eval_diagOrbitRep (r : ℕ) {k : ℕ} (hk : k < r) :
    minorTest r k hk ⟨diagOrbitRep r (k + 1),
      (diagOrbitRep_mem_shilovCell r (Nat.succ_le_of_lt hk)).1.1⟩ = (2 : ℂ) ^ (k + 1) := by
  have hsub_eq : (defectOp r (diagOrbitRep r (k + 1))).submatrix (Fin.castLE hk) (Fin.castLE hk) =
        Matrix.diagonal (fun _ : Fin (k + 1) ↦ (2 : ℂ)) := Matrix.ext fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp only [defectOp, diagOrbitRep, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.diagonal_apply, ↓reduceIte, show (Fin.castLE hk a).val < k + 1 from a.isLt]
      norm_num
    · simp [defectOp, diagOrbitRep, hab,
        show Fin.castLE hk a ≠ Fin.castLE hk b from fun h ↦ hab (Fin.castLE_inj.mp h)]
  change ((defectOp r (diagOrbitRep r (k + 1))).submatrix (Fin.castLE hk) (Fin.castLE hk)).det = _
  rw [hsub_eq, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Strictly decreasing vanishing filtration separated by principal minors `minorTest`. -/
theorem vanishSubmod_strict_antitone (r : ℕ) :
    vanishSubmod r r = ⊥ ∧ (∀ j k : ℕ, j ≤ k → vanishSubmod r k ≤ vanishSubmod r j) ∧
      ∀ (k : ℕ) (hk : k < r),
        minorTest r k hk ∈ vanishSubmod r k ∧ minorTest r k hk ∉ vanishSubmod r (k + 1) := by
  refine ⟨?_, fun j k hjk f hf U hU ↦ hf U (hU.trans hjk), fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [Submodule.eq_bot_iff]
    exact fun f hf ↦ ContinuousMap.ext fun U ↦ hf U (defectRank_add_defectNullity r U.val).2.1
  · exact fun U hU ↦
      (mem_closedStage_iff_minors r k U.prop).mp ⟨U.prop, hU⟩ (Fin.castLE hk) (Fin.castLE hk)
  · intro hmem
    have hrep := (diagOrbitRep_mem_shilovCell r (Nat.succ_le_of_lt hk)).1
    have h0 := hmem ⟨diagOrbitRep r (k + 1), hrep.1⟩ (le_of_eq hrep.2)
    rw [minorTest_eval_diagOrbitRep r hk] at h0
    exact pow_ne_zero (k + 1) two_ne_zero h0

/-- For $k < r$, evaluation at $u_{r, k + 1}$ separates $F_{k + 1}(r)$-support from $F_k(r)$. -/
theorem exists_isStageSupported_strict (r : ℕ) {k : ℕ} (hk : k < r) :
    ∃ μ : C(Matrix.unitaryGroup (Fin r) ℂ, ℂ) →ₗ[ℂ] ℂ,
      IsStageSupported r (k + 1) μ ∧ ¬ IsStageSupported r k μ := by
  have hrep := (diagOrbitRep_mem_shilovCell r (Nat.succ_le_of_lt hk)).1
  let Urep : Matrix.unitaryGroup (Fin r) ℂ := ⟨diagOrbitRep r (k + 1), hrep.1⟩
  let μ : C(Matrix.unitaryGroup (Fin r) ℂ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f Urep
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨μ, fun f hf ↦ hf Urep (le_of_eq hrep.2), fun hsup ↦ ?_⟩
  have h0 : μ (minorTest r k hk) = 0 := hsup ((vanishSubmod_strict_antitone r).2.2 k hk).1
  change minorTest r k hk Urep = 0 at h0
  rw [minorTest_eval_diagOrbitRep r hk] at h0
  exact pow_ne_zero (k + 1) two_ne_zero h0

/-! ### 5. Structured boundary charts and concrete ground realizations ($r = 2, 3, 4$) -/

/-- Parameterized partial-Cayley boundary chart tuple on $U(r)$. -/
structure ShilovStratum (r : ℕ) where
  /-- Defect rank index $k = \mathrm{rank}(I_r - U)$. -/
  defectIdx : ℕ
  /-- Hermitian Cayley coordinate matrix $X$. -/
  hermParam : Matrix (Fin r) (Fin r) ℂ
  /-- Unitary Levi frame $V \in U(r)$. -/
  leviFrame : Matrix (Fin r) (Fin r) ℂ
  /-- Unitary boundary point $U = V \, \mathrm{partialCayley}(r, k, X) \, V^*$. -/
  orbitPt : Matrix (Fin r) (Fin r) ℂ

/-- Structural validity predicate for `S : ShilovStratum r`. -/
def IsShilovStratum {r : ℕ} (S : ShilovStratum r) : Prop :=
  S.defectIdx ≤ r ∧ S.hermParam.IsHermitian ∧
    S.leviFrame ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
    S.orbitPt = S.leviFrame * partialCayley r S.defectIdx S.hermParam * star S.leviFrame

/-- Every valid `ShilovStratum r` places `S.orbitPt` in $\mathcal{O}_k(r)$ with nullity $r - k$. -/
theorem IsShilovStratum.mem_and_rank {r : ℕ} {S : ShilovStratum r} (hS : IsShilovStratum S) :
    S.defectIdx ≤ r ∧ S.orbitPt ∈ shilovCell r S.defectIdx ∧
      defectNullity r S.orbitPt = r - S.defectIdx := by
  obtain ⟨hkle, hX, hV, hpt⟩ := hS
  have hpc := (partialCayley_mem_shilovCell r hkle hX).1
  have hconj := siegelBallAct_unitary_conj r hV hpc.1
  have hVunit : S.orbitPt ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [hpt, ← hconj.1]
    exact (siegelBallAct_mem_and_defectRank r (isUnit_det_of_unitary hV)
      Matrix.isHermitian_zero hpc.1).1
  have hrk : defectRank r S.orbitPt = S.defectIdx := by rw [hpt, hconj.2, hpc.2]
  exact ⟨hkle, ⟨hVunit, hrk⟩, (defectRank_add_defectNullity r S.orbitPt).2.2.trans (by rw [hrk])⟩

/-- Explicit rank-$2$ singular Shilov boundary chart realization ($r = 2, k = 1$). -/
def stratumTwo : ShilovStratum 2 where
  defectIdx := 1
  hermParam := Matrix.of ![![(1 : ℂ), 0], ![0, 2]]
  leviFrame := Matrix.of ![![(0 : ℂ), Complex.I], ![1, 0]]
  orbitPt := Matrix.of ![![(1 : ℂ), 0], ![0, -Complex.I]]

/-- Explicit rank-$3$ singular Shilov boundary chart realization ($r = 3, k = 2$). -/
def stratumThree : ShilovStratum 3 where
  defectIdx := 2
  hermParam := Matrix.of ![![(1 : ℂ), 0, 0], ![0, -1, 0], ![0, 0, 3]]
  leviFrame := Matrix.of ![![(0 : ℂ), 1, 0], ![0, 0, Complex.I], ![1, 0, 0]]
  orbitPt := Matrix.of ![![Complex.I, 0, 0], ![0, (1 : ℂ), 0], ![0, 0, -Complex.I]]

/-- Explicit rank-$4$ singular Shilov boundary chart realization ($r = 4, k = 3$). -/
def stratumFour : ShilovStratum 4 where
  defectIdx := 3
  hermParam :=
    Matrix.of ![![(0 : ℂ), -Complex.I, 0, 0], ![Complex.I, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 2]]
  leviFrame := Matrix.of ![![(0 : ℂ), 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, Complex.I], ![1, 0, 0, 0]]
  orbitPt := Matrix.of ![![(0 : ℂ), 0, 0, 1], ![0, -Complex.I, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0]]

/-- Concrete verification of `stratumTwo` ($r = 2, k = 1$). -/
theorem isShilovStratum_stratumTwo : IsShilovStratum stratumTwo := by
  have hX : stratumTwo.hermParam.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, map_ofNat, stratumTwo]
  have hpc : partialCayley 2 1 stratumTwo.hermParam =
      Matrix.of ![![-Complex.I, 0], ![0, (1 : ℂ)]] := partialCayley_eq_of_mul hX (by
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, projFirst,
      stratumTwo, Complex.ext_iff])
  refine ⟨by simp [stratumTwo], hX, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_two, Matrix.mul_apply, stratumTwo]
  · rw [show stratumTwo.defectIdx = 1 from rfl, hpc, Matrix.star_eq_conjTranspose, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_two, Matrix.mul_apply, stratumTwo]

/-- Concrete verification of `stratumThree` ($r = 3, k = 2$). -/
theorem isShilovStratum_stratumThree : IsShilovStratum stratumThree := by
  have hX : stratumThree.hermParam.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, map_ofNat, stratumThree]
  have hpc : partialCayley 3 2 stratumThree.hermParam =
      Matrix.of ![![-Complex.I, 0, 0], ![0, Complex.I, 0], ![0, 0, (1 : ℂ)]] :=
    partialCayley_eq_of_mul hX (by
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_succ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply, projFirst,
        stratumThree, Complex.ext_iff])
  refine ⟨by simp [stratumThree], hX, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_three, Matrix.mul_apply, stratumThree]
  · rw [show stratumThree.defectIdx = 2 from rfl, hpc, Matrix.star_eq_conjTranspose,
      ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_three, Matrix.mul_apply, stratumThree]

/-- Concrete verification of `stratumFour` ($r = 4, k = 3$). -/
theorem isShilovStratum_stratumFour : IsShilovStratum stratumFour := by
  have hX : stratumFour.hermParam.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, map_ofNat, stratumFour]
  have hpc : partialCayley 4 3 stratumFour.hermParam = Matrix.of
      ![![(0 : ℂ), -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -Complex.I, 0], ![0, 0, 0, 1]] :=
    partialCayley_eq_of_mul hX (by
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_succ, Fin.sum_univ_four, Matrix.mul_apply, Matrix.one_apply, projFirst,
        stratumFour, Complex.ext_iff])
  refine ⟨by simp [stratumFour], hX, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_four, Matrix.mul_apply, stratumFour]
  · rw [show stratumFour.defectIdx = 3 from rfl, hpc, Matrix.star_eq_conjTranspose,
      ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_four, Matrix.mul_apply, stratumFour]

/-- Singular defect ranks and determinant obstructions for `stratumTwo`..`stratumFour`. -/
theorem stratum_defectRank_singular :
    defectRank 2 stratumTwo.orbitPt = 1 ∧ defectRank 3 stratumThree.orbitPt = 2 ∧
      defectRank 4 stratumFour.orbitPt = 3 ∧ ¬ IsUnit (defectOp 2 stratumTwo.orbitPt).det := by
  have m₂ := isShilovStratum_stratumTwo.mem_and_rank.2.1
  have m₃ := isShilovStratum_stratumThree.mem_and_rank.2.1
  have m₄ := isShilovStratum_stratumFour.mem_and_rank.2.1
  exact ⟨m₂.2, m₃.2, m₄.2, (not_isUnit_det_defect_of_lt 2 (by simp [stratumTwo]) m₂).1⟩

/-- Every stage $F_k(r)$ is $P_r$-invariant and retains singular defect for $k < r$. -/
theorem closedStage_siegelBallAct (r k : ℕ) {A B U : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsUnit A.det) (hB : B.IsHermitian) (hU : U ∈ closedStage r k) :
    siegelBallAct r A B U ∈ closedStage r k ∧
      (k < r → ¬ IsUnit (defectOp r (siegelBallAct r A B U)).det) := by
  have hact := siegelBallAct_mem_and_defectRank r hA hB hU.1
  have hmem : siegelBallAct r A B U ∈ closedStage r k := ⟨hact.1, hact.2.1.le.trans hU.2⟩
  refine ⟨hmem, fun hkr ↦ ?_⟩
  rw [← defectRank_eq_self_iff_isUnit_det]
  have hle := hmem.2
  omega

/-- Point-evaluation functional at $u_{2, 2}$ on $U(2)$ realizing `IsStageSupported`. -/
def diracRepTwo : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := f ⟨diagOrbitRep 2 2, (diagOrbitRep_mem_shilovCell 2 (by omega)).1.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Ground verification that `diracRepTwo` is supported on the full stage $F_2(2)$. -/
theorem isStageSupported_diracRepTwo : IsStageSupported 2 2 diracRepTwo := by
  have hrep := (diagOrbitRep_mem_shilovCell 2 (by omega : 2 ≤ 2)).1
  exact fun f hf ↦ hf ⟨diagOrbitRep 2 2, hrep.1⟩ (le_of_eq hrep.2)

/-- Ground verification that `diracRepTwo` is not supported on the singular stage $F_1(2)$. -/
theorem not_isStageSupported_diracRepTwo : ¬ IsStageSupported 2 1 diracRepTwo := fun hsup ↦ by
  have hk : 1 < 2 := by omega
  have h0 : diracRepTwo (minorTest 2 1 hk) = 0 := hsup ((vanishSubmod_strict_antitone 2).2.2 1 hk).1
  change minorTest 2 1 hk ⟨diagOrbitRep 2 2, _⟩ = 0 at h0
  rw [minorTest_eval_diagOrbitRep 2 hk] at h0
  norm_num at h0

end RepresentationTheory.RealReductive.ShilovBoundaryOrbit
