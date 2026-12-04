module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import PaperLib.GroupTheory.SpecialLinearTwo.SubgroupConjugacy

import PaperLib.GroupTheory.SpecialLinearTwo.Polyhedral
import Mathlib.Algebra.CharP.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Icosahedral Conjugacy and Beauville's Subgroup Conjugacy Theorem in $\mathrm{PGL}_2(K)$

Over an algebraically closed field $K$, any two subgroups of $\mathrm{PGL}_2(K)$ isomorphic to the
icosahedral group $A_5$ (`alternatingGroup (Fin 5)`) are conjugate whenever $(5 : K) \ne 0$.
Combining this with the Klein–Faber–Beauville classification (`Polyhedral`) and the cyclic,
dihedral, tetrahedral ($A_4$), and octahedral ($S_4$) conjugacy theorems (`SubgroupConjugacy`)
yields Beauville's theorem (Beauville, 2010, Proposition 4.1): any two isomorphic finite subgroups
$G_1, G_2 \le \mathrm{PGL}_2(K)$ whose order is coprime to $\mathrm{char}(K)$ are conjugate in
$\mathrm{PGL}_2(K)$.

## Main declarations

- `Matrix.ProjGenLinGroup.exists_conj_of_mulEquiv_alternating_five`:
  conjugacy of icosahedral ($A_5$) subgroups of `PGL(2, K)` when `(5 : K) ≠ 0`.
- `Matrix.ProjGenLinGroup.exists_conj_of_coprime_finite_mulEquiv`,
  `Matrix.ProjGenLinGroup.exists_conj_of_charZero_finite_mulEquiv`:
  Beauville's conjugacy theorem for all finite coprime-order (and characteristic-zero) subgroups of
  `PGL(2, K)`.
-/

public section

open scoped MatrixGroups
open Equiv Polynomial

namespace Matrix.ProjGenLinGroup

/-! ### 1. Icosahedral ($A_5$) conjugacy -/

section Icosahedral

private def pglDiag5 {K : Type*} [Field K] : Kˣ →* PGL(2, K) where
  toFun ω := mk (TauCeti.diagGL ![ω, 1])
  map_one' := by
    have h1 : (![(1 : Kˣ), 1] : Fin 2 → Kˣ) = 1 := by ext i; fin_cases i <;> rfl
    rw [h1, map_one, map_one]
  map_mul' a b := by
    rw [← map_mul, ← map_mul]
    congr 2
    ext i; fin_cases i <;> simp

private lemma pglDiag5_apply {K : Type*} [Field K] (ω : Kˣ) :
    pglDiag5 ω = mk (TauCeti.diagGL ![ω, 1]) := rfl

private lemma pglDiag5_injective {K : Type*} [Field K] :
    Function.Injective (pglDiag5 (K := K)) := by
  rw [injective_iff_map_eq_one]
  intro ω hω
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp (hω.trans mk_one.symm)
  have h00 : (ω : K) * (u : K) = 1 := by
    have := congrArg (fun M : GL (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K) 0 0) hu
    simpa [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : (1 : K) * (u : K) = 1 := by
    have := congrArg (fun M : GL (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K) 1 1) hu
    simpa [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two] using this
  have hu1 : (u : K) = 1 := by linear_combination h11
  apply Units.ext
  rw [Units.val_one]
  rw [hu1, mul_one] at h00
  exact h00

private def pglSwap5 (K : Type*) [Field K] : PGL(2, K) :=
  mk (TauCeti.permutationGL (k := K) (Equiv.swap (0 : Fin 2) 1))

private lemma pglSwap5_conj_pglDiag5 {K : Type*} [Field K] (ω : Kˣ) :
    pglSwap5 K * pglDiag5 ω * (pglSwap5 K)⁻¹ = pglDiag5 ω⁻¹ := by
  let u : Kˣ := Units.mk0 (ω : K)⁻¹ (inv_ne_zero ω.ne_zero)
  rw [mul_inv_eq_iff_eq_mul, pglSwap5, pglDiag5_apply, pglDiag5_apply, ← map_mul, ← map_mul,
    mk_eq_mk_iff]
  refine ⟨u, Units.ext ?_⟩
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [u, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private lemma map_conj_trans5 {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x; simp [MulAut.conj_apply, mul_assoc]

private lemma map_conj_symm5 {G : Type*} [Group G] {H₁ H₂ : Subgroup G} {c : G}
    (h : H₁.map (MulAut.conj c).toMonoidHom = H₂) :
    H₂.map (MulAut.conj c⁻¹).toMonoidHom = H₁ := by
  rw [← h, map_conj_trans5, inv_mul_cancel, map_one]
  exact Subgroup.map_id H₁

private def alt5Gen5 : alternatingGroup (Fin 5) :=
  ⟨c[0, 1, 2, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def alt5Gen2 : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma orderOf_alt5Gen5 : orderOf alt5Gen5 = 5 :=
  @orderOf_eq_prime _ _ alt5Gen5 5 ⟨by decide⟩ (by decide) (by decide)

private lemma orderOf_alt5Gen2 : orderOf alt5Gen2 = 2 :=
  orderOf_eq_prime (by decide) (by decide)

private lemma orderOf_alt5Gen5_mul_alt5Gen2 : orderOf (alt5Gen5 * alt5Gen2) = 3 :=
  @orderOf_eq_prime _ _ (alt5Gen5 * alt5Gen2) 3 ⟨by decide⟩ (by decide) (by decide)

private lemma closure_alt5Gen5_alt5Gen2 :
    Subgroup.closure ({alt5Gen5, alt5Gen2} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  classical
  let S := Subgroup.closure ({alt5Gen5, alt5Gen2} : Set (alternatingGroup (Fin 5)))
  have h5_mem : alt5Gen5 ∈ S := Subgroup.subset_closure (by simp)
  have h2_mem : alt5Gen2 ∈ S := Subgroup.subset_closure (by simp)
  have h3_mem : alt5Gen5 * alt5Gen2 ∈ S := S.mul_mem h5_mem h2_mem
  have hdvd5 : 5 ∣ Nat.card S := by
    have h := orderOf_dvd_natCard (⟨alt5Gen5, h5_mem⟩ : S)
    rwa [Subgroup.orderOf_mk, orderOf_alt5Gen5] at h
  have hdvd2 : 2 ∣ Nat.card S := by
    have h := orderOf_dvd_natCard (⟨alt5Gen2, h2_mem⟩ : S)
    rwa [Subgroup.orderOf_mk, orderOf_alt5Gen2] at h
  have hdvd3 : 3 ∣ Nat.card S := by
    have h := orderOf_dvd_natCard (⟨alt5Gen5 * alt5Gen2, h3_mem⟩ : S)
    rwa [Subgroup.orderOf_mk, orderOf_alt5Gen5_mul_alt5Gen2] at h
  have hdvd30 : 30 ∣ Nat.card S := by
    have hdvd6 : 6 ∣ Nat.card S := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd2 hdvd3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd6 hdvd5
  have hmul := S.card_mul_index
  have htop_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [htop_card] at hmul
  have hcard_ge30 : 30 ≤ Nat.card S :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega) hdvd30
  have hidx_pos : 0 < S.index :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hidx_le2 : S.index ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ S.index := by omega
    have hle := Nat.mul_le_mul_left (Nat.card S) hge3
    omega
  have hidx_cases : S.index = 1 ∨ S.index = 2 := by omega
  rcases hidx_cases with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have hnorm : S.Normal := Subgroup.normal_of_index_eq_two h2
    have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
    rcases hnorm.eq_bot_or_eq_top with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hcard_ge30; omega
    · rw [htop, Subgroup.index_top] at h2; omega

private def alt5Outer : alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 5) :=
  let τ : Equiv.Perm (Fin 5) := c[1, 2, 4, 3]
  { toFun := fun x ↦ ⟨τ * x.1 * τ⁻¹, Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
        Equiv.Perm.mem_alternatingGroup.mp x.2, mul_one]
      exact Int.units_mul_self _)⟩
    invFun := fun x ↦ ⟨τ⁻¹ * x.1 * τ, Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
        Equiv.Perm.mem_alternatingGroup.mp x.2, mul_one]
      exact Int.units_mul_self _)⟩
    left_inv := fun x ↦ Subtype.ext (by group)
    right_inv := fun x ↦ Subtype.ext (by group)
    map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }

private lemma alt5Outer_gen5 : alt5Outer alt5Gen5 = alt5Gen5 ^ 2 := by decide

private lemma alt5Outer_cube_gen5 :
    alt5Outer (alt5Outer (alt5Outer alt5Gen5)) = alt5Gen5 ^ 3 := by decide

private lemma exists_order_five_unit {K : Type*} [Field K] [IsAlgClosed K] (h5 : (5 : K) ≠ 0) :
    ∃ ζ₀ : Kˣ, orderOf ζ₀ = 5 := by
  let P : K[X] := X ^ 4 + (X ^ 3 + X ^ 2 + X + 1)
  have hdeg : P.degree ≠ 0 := by
    have hlt : (X ^ 3 + X ^ 2 + X + 1 : K[X]).degree < (X ^ 4 : K[X]).degree := by
      rw [Polynomial.degree_X_pow]
      calc (X ^ 3 + X ^ 2 + X + 1 : K[X]).degree
          ≤ max (X ^ 3 + X ^ 2 + X : K[X]).degree (1 : K[X]).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ max (max (X ^ 3 + X ^ 2 : K[X]).degree (X : K[X]).degree) 0 :=
            max_le_max (Polynomial.degree_add_le _ _) Polynomial.degree_one_le
        _ ≤ max (max (max (X ^ 3 : K[X]).degree (X ^ 2 : K[X]).degree) 1) 0 :=
            max_le_max (max_le_max (Polynomial.degree_add_le _ _) Polynomial.degree_X_le) le_rfl
        _ ≤ 3 := by simp only [Polynomial.degree_X_pow]; decide
        _ < 4 := by norm_num
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hdeg
  have hz_sum : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    have : z ^ 4 + (z ^ 3 + z ^ 2 + z + 1) = 0 := by simpa [P] using hz
    linear_combination this
  have hz5 : z ^ 5 = 1 := by
    have : z ^ 5 - 1 = 0 := by linear_combination (z - 1) * hz_sum
    exact sub_eq_zero.mp this
  have hz0 : z ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hz5, h0, zero_pow (by decide)])
  have hz1 : z ≠ 1 := fun h1 ↦ h5 (by rw [h1] at hz_sum; norm_num at hz_sum; exact hz_sum)
  let ζ₀ : Kˣ := Units.mk0 z hz0
  have hζ₀_5 : ζ₀ ^ 5 = 1 := Units.ext (by simp [ζ₀, hz5])
  have hζ₀_ne1 : ζ₀ ≠ 1 := fun h ↦ hz1 (congrArg Units.val h)
  exact ⟨ζ₀, @orderOf_eq_prime _ _ ζ₀ 5 ⟨by decide⟩ hζ₀_5 hζ₀_ne1⟩

private def stdIcosaInvolution {K : Type*} [Field K] (ζ₀ : Kˣ) (hζ₀ : orderOf ζ₀ = 5) :
    GL (Fin 2) K :=
  let z : K := ζ₀
  let w₀ : K := -((z ^ 2 - z + 1) * z⁻¹)
  have hz0 : z ≠ 0 := ζ₀.ne_zero
  have hz1 : z ≠ 1 := fun h1 ↦ by
    have : ζ₀ = 1 := Units.ext h1
    rw [this, orderOf_one] at hζ₀; omega
  have hdet : -1 - w₀ ≠ 0 := by
    intro h0
    have hmul : z * (-1 - w₀) = 0 := by rw [h0, mul_zero]
    have hsq : (z - 1) ^ 2 = 0 := by
      dsimp [w₀] at hmul
      have hzz : (z ^ 2 - z + 1) * z⁻¹ * z = z ^ 2 - z + 1 := inv_mul_cancel_right₀ hz0 _
      linear_combination hmul - hzz
    exact hz1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, 1], ![w₀, -1]])
    (by simpa [Matrix.det_fin_two] using hdet)

private lemma conj_to_stdIcosa_of_mulEquiv {K : Type*} [Field K] [IsAlgClosed K]
    (h5 : (5 : K) ≠ 0) {ζ₀ : Kˣ} (hζ₀ : orderOf ζ₀ = 5)
    (G : Subgroup PGL(2, K)) (e : alternatingGroup (Fin 5) ≃* G) :
    ∃ c : PGL(2, K),
      G.map (MulAut.conj c).toMonoidHom =
        Subgroup.closure {pglDiag5 ζ₀, mk (stdIcosaInvolution ζ₀ hζ₀)} := by
  classical
  let g₅ : PGL(2, K) := (e alt5Gen5 : PGL(2, K))
  have hg₅_ord : orderOf g₅ = 5 := by
    rw [Subgroup.orderOf_coe, e.orderOf_eq, orderOf_alt5Gen5]
  have hg₅_ne1 : g₅ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hg₅_ord; omega
  have hdiag_ord : orderOf (pglDiag5 ζ₀) = 5 := by
    rw [orderOf_injective pglDiag5 pglDiag5_injective, hζ₀]
  let C : Subgroup PGL(2, K) := Subgroup.zpowers g₅
  let C₀ : Subgroup PGL(2, K) := Subgroup.zpowers (pglDiag5 ζ₀)
  have hcardC : Nat.card C = 5 := by rw [Nat.card_zpowers, hg₅_ord]
  have hcardC₀ : Nat.card C₀ = 5 := by rw [Nat.card_zpowers, hdiag_ord]
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hcardC]; decide)
  have hcopC : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card C := by
    rw [hcardC]
    exact Or.inr (mt (ringChar.spec K 5).mpr (by exact_mod_cast h5))
  obtain ⟨c₀, hc₀⟩ := exists_conj_of_isCyclic_card_eq C C₀ (hcardC.trans hcardC₀.symm) hcopC
  have hcg_mem : c₀ * g₅ * c₀⁻¹ ∈ C₀ := by
    rw [hc₀]
    exact ⟨g₅, Subgroup.mem_zpowers g₅, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcg_mem
  have hζ₀_pow : ζ₀ ^ 5 = 1 := hζ₀ ▸ pow_orderOf_eq_one ζ₀
  let r : ℕ := (k % 5).toNat
  have hr_lt : r < 5 := by
    have hnonneg : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
    have hlt5 : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
    omega
  have hr_eq : (r : ℤ) = k % 5 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hk_pow : c₀ * g₅ * c₀⁻¹ = pglDiag5 (ζ₀ ^ r) := by
    rw [← hk, ← map_zpow]
    congr 1
    have hdiv : k = 5 * (k / 5) + k % 5 := by omega
    conv_lhs => rw [hdiv]
    rw [_root_.zpow_add, _root_.zpow_mul]
    change (ζ₀ ^ ((5 : ℕ) : ℤ)) ^ (k / 5) * ζ₀ ^ (k % 5) = ζ₀ ^ r
    rw [_root_.zpow_natCast, hζ₀_pow, _root_.one_zpow, one_mul, ← hr_eq, _root_.zpow_natCast]
  have hr_ne0 : r ≠ 0 := fun hr0 ↦ by
    rw [hr0, pow_zero, map_one] at hk_pow
    exact hg₅_ne1 (by
      calc g₅ = c₀⁻¹ * (c₀ * g₅ * c₀⁻¹) * c₀ := by group
        _ = 1 := by rw [hk_pow]; group)
  have hpow_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have hnorm5 : ∃ (e' : alternatingGroup (Fin 5) ≃* G) (c₁ : PGL(2, K)),
      c₁ * (e' alt5Gen5 : PGL(2, K)) * c₁⁻¹ = pglDiag5 ζ₀ := by
    rcases hpow_cases with hr | hr | hr | hr <;> rw [hr] at hk_pow
    · exact ⟨e, c₀, by simpa using hk_pow⟩
    · refine ⟨(alt5Outer.trans (alt5Outer.trans alt5Outer)).trans e, c₀, ?_⟩
      change c₀ * (e (alt5Outer (alt5Outer (alt5Outer alt5Gen5))) : PGL(2, K)) * c₀⁻¹ =
        pglDiag5 ζ₀
      rw [alt5Outer_cube_gen5, map_pow, Subgroup.coe_pow]
      calc c₀ * g₅ ^ 3 * c₀⁻¹ = (c₀ * g₅ * c₀⁻¹) ^ 3 := by
            simp [pow_succ, mul_assoc]
        _ = pglDiag5 ((ζ₀ ^ 2) ^ 3) := by rw [hk_pow, ← map_pow]
        _ = pglDiag5 ζ₀ := by
          congr 1
          calc (ζ₀ ^ 2) ^ 3 = ζ₀ ^ 5 * ζ₀ := by group
            _ = ζ₀ := by rw [hζ₀_pow, one_mul]
    · refine ⟨alt5Outer.trans e, c₀, ?_⟩
      change c₀ * (e (alt5Outer alt5Gen5) : PGL(2, K)) * c₀⁻¹ = pglDiag5 ζ₀
      rw [alt5Outer_gen5, map_pow, Subgroup.coe_pow]
      calc c₀ * g₅ ^ 2 * c₀⁻¹ = (c₀ * g₅ * c₀⁻¹) ^ 2 := by simp [sq, mul_assoc]
        _ = pglDiag5 ((ζ₀ ^ 3) ^ 2) := by rw [hk_pow, ← map_pow]
        _ = pglDiag5 ζ₀ := by
          congr 1
          calc (ζ₀ ^ 3) ^ 2 = ζ₀ ^ 5 * ζ₀ := by group
            _ = ζ₀ := by rw [hζ₀_pow, one_mul]
    · refine ⟨e, pglSwap5 K * c₀, ?_⟩
      calc (pglSwap5 K * c₀) * g₅ * (pglSwap5 K * c₀)⁻¹
          = pglSwap5 K * (c₀ * g₅ * c₀⁻¹) * (pglSwap5 K)⁻¹ := by group
        _ = pglSwap5 K * pglDiag5 (ζ₀ ^ 4) * (pglSwap5 K)⁻¹ := by rw [hk_pow]
        _ = pglDiag5 ((ζ₀ ^ 4)⁻¹) := pglSwap5_conj_pglDiag5 (ζ₀ ^ 4)
        _ = pglDiag5 ζ₀ := by
          congr 1
          exact inv_eq_of_mul_eq_one_right (by simpa [pow_succ] using hζ₀_pow)
  obtain ⟨e', c₁, ha_eq⟩ := hnorm5
  let φ : alternatingGroup (Fin 5) →* PGL(2, K) :=
    (MulAut.conj c₁).toMonoidHom.comp (G.subtype.comp e'.toMonoidHom)
  have hφ_inj : Function.Injective φ :=
    (MulAut.conj c₁).injective.comp (G.subtype_injective.comp e'.injective)
  have hφ_gen5 : φ alt5Gen5 = pglDiag5 ζ₀ := ha_eq
  let b : PGL(2, K) := φ alt5Gen2
  have hb_ord : orderOf b = 2 := by
    rw [orderOf_injective φ hφ_inj alt5Gen2, orderOf_alt5Gen2]
  have hab_ord : orderOf (pglDiag5 ζ₀ * b) = 3 := by
    rw [← hφ_gen5, ← map_mul, orderOf_injective φ hφ_inj, orderOf_alt5Gen5_mul_alt5Gen2]
  have hb_ne1 : b ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hb_ord; omega
  have hab_ne1 : pglDiag5 ζ₀ * b ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hab_ord; omega
  have hb_sq : b ^ 2 = 1 := by
    have hp := pow_orderOf_eq_one b
    rwa [hb_ord] at hp
  have hab_cube : (pglDiag5 ζ₀ * b) ^ 3 = 1 := by
    have hp := pow_orderOf_eq_one (pglDiag5 ζ₀ * b)
    rwa [hab_ord] at hp
  obtain ⟨B, hB_eq⟩ := mk_surjective b
  have hB_sq_one : mk (B ^ 2) = 1 := by rw [map_pow, hB_eq, hb_sq]
  rw [mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at hB_sq_one
  obtain ⟨dB, hdB⟩ := hB_sq_one
  have hB_cayley : (B.1 * B.1 : Matrix (Fin 2) (Fin 2) K) =
      (B.1 0 0 + B.1 1 1) • B.1 - (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hB_tr0 : B.1 0 0 + B.1 1 1 = 0 := by
    by_contra htr
    have hB_sq_mat : (B.1 * B.1 : Matrix (Fin 2) (Fin 2) K) = (dB : K) • 1 := by
      have h1 := congrArg (fun X : GL (Fin 2) K ↦ (X : Matrix (Fin 2) (Fin 2) K)) hdB.symm
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j) h1
      fin_cases i <;> fin_cases j <;>
        simpa [sq, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hij
    let s : K := (B.1 0 0 + B.1 1 1)⁻¹ * ((dB : K) + (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0))
    have hB_sc_mat : B.1 = s • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      have hent := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j)
        (hB_cayley.symm.trans hB_sq_mat)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hent
      have hmul : (B.1 0 0 + B.1 1 1) * B.1 i j =
          ((dB : K) + (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0)) *
            (1 : Matrix (Fin 2) (Fin 2) K) i j := by linear_combination hent
      calc B.1 i j = (B.1 0 0 + B.1 1 1)⁻¹ * ((B.1 0 0 + B.1 1 1) * B.1 i j) :=
            (inv_mul_cancel_left₀ htr _).symm
        _ = (s • (1 : Matrix (Fin 2) (Fin 2) K)) i j := by
            rw [hmul]; simp [s, mul_assoc]
    have hs0 : s ≠ 0 := fun hs ↦ B.det.ne_zero (by
      have hd : B.1.det = 0 := by rw [Matrix.det_fin_two]; simp [hB_sc_mat, hs]
      exact hd)
    have hB_sc : B = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 s hs0) := by
      apply Units.ext
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j) hB_sc_mat
      fin_cases i <;> fin_cases j <;>
        simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hij
    exact hb_ne1 (by rw [← hB_eq, hB_sc, mk_scalar])
  have hB11 : B.1 1 1 = -B.1 0 0 := eq_neg_of_add_eq_zero_right hB_tr0
  have hB00_ne : B.1 0 0 ≠ 0 := fun h00 ↦ by
    have h11 : B.1 1 1 = 0 := by rw [hB11, h00, neg_zero]
    let M : GL (Fin 2) K := TauCeti.diagGL ![ζ₀, 1] * B
    have hM_mk : mk M = pglDiag5 ζ₀ * b := by rw [← hB_eq, pglDiag5_apply]; simp [M]
    have hM_sq_mat : (M.1 * M.1 : Matrix (Fin 2) (Fin 2) K) =
        ((ζ₀ : K) * B.1 0 1 * B.1 1 0) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
      ring
    have hdM : (ζ₀ : K) * B.1 0 1 * B.1 1 0 ≠ 0 := fun hd0 ↦ (M ^ 2).det.ne_zero (by
      have hval : (M ^ 2 : GL (Fin 2) K).1 = M.1 * M.1 := by simp [sq]
      have hd : (M ^ 2 : GL (Fin 2) K).1.det = 0 := by
        rw [Matrix.det_fin_two]; simp [hval, hM_sq_mat, hd0]
      exact hd)
    have hM_sq_sc : M ^ 2 = GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 ((ζ₀ : K) * B.1 0 1 * B.1 1 0) hdM) := by
      apply Units.ext
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j) hM_sq_mat
      fin_cases i <;> fin_cases j <;>
        simpa [sq, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hij
    have hab_sq : (pglDiag5 ζ₀ * b) ^ 2 = 1 := by rw [← hM_mk, ← map_pow, hM_sq_sc, mk_scalar]
    have hab1 : pglDiag5 ζ₀ * b = 1 := by
      have h3 : (pglDiag5 ζ₀ * b) ^ 2 * (pglDiag5 ζ₀ * b) = 1 := by
        simpa [pow_succ] using hab_cube
      rwa [hab_sq, one_mul] at h3
    exact hab_ne1 hab1
  let y : K := B.1 0 1 * (B.1 0 0)⁻¹
  let z : K := B.1 1 0 * (B.1 0 0)⁻¹
  let uB00inv : Kˣ := Units.mk0 (B.1 0 0)⁻¹ (inv_ne_zero hB00_ne)
  let B' : GL (Fin 2) K := B * GeneralLinearGroup.scalar (Fin 2) uB00inv
  have hB'_mk : mk B' = b := by rw [map_mul, mk_scalar, mul_one, hB_eq]
  have hB'_val : B'.1 = Matrix.of ![![1, y], ![z, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B', uB00inv, y, z, hB11, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two, hB00_ne]
  let M : GL (Fin 2) K := TauCeti.diagGL ![ζ₀, 1] * B'
  have hM_mk : mk M = pglDiag5 ζ₀ * b := by rw [← hB'_mk, pglDiag5_apply]; simp [M]
  have hM_cube_one : mk (M ^ 3) = 1 := by rw [map_pow, hM_mk, hab_cube]
  rw [mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at hM_cube_one
  obtain ⟨sM, hsM⟩ := hM_cube_one
  set ζK : K := (ζ₀ : K)
  let tM : K := ζK - 1
  let dM : K := -ζK * (1 + y * z)
  have hM_cube_cayley : (M.1 ^ 3 : Matrix (Fin 2) (Fin 2) K) =
      (tM ^ 2 - dM) • M.1 - (tM * dM) • 1 := by
    have hM_val : M.1 = Matrix.of ![![ζK, ζK * y], ![z, -1]] := by
      rw [Units.val_mul, hB'_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ζK, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hM_val, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tM, dM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have ht2_sub_d : tM ^ 2 - dM = 0 := by
    by_contra hne
    have hM_cube_sc : (M.1 ^ 3 : Matrix (Fin 2) (Fin 2) K) = (sM : K) • 1 := by
      have h1 := congrArg (fun X : GL (Fin 2) K ↦ (X : Matrix (Fin 2) (Fin 2) K)) hsM.symm
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j) h1
      fin_cases i <;> fin_cases j <;>
        simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hij
    let r0 : K := (tM ^ 2 - dM)⁻¹ * ((sM : K) + tM * dM)
    have hM_sc_mat : M.1 = r0 • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      have hent := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j)
        (hM_cube_cayley.symm.trans hM_cube_sc)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hent
      have hmul : (tM ^ 2 - dM) * M.1 i j =
          ((sM : K) + tM * dM) * (1 : Matrix (Fin 2) (Fin 2) K) i j := by linear_combination hent
      calc M.1 i j = (tM ^ 2 - dM)⁻¹ * ((tM ^ 2 - dM) * M.1 i j) :=
            (inv_mul_cancel_left₀ hne _).symm
        _ = (r0 • (1 : Matrix (Fin 2) (Fin 2) K)) i j := by rw [hmul]; simp [r0, mul_assoc]
    have hr0 : r0 ≠ 0 := fun hr ↦ M.det.ne_zero (by
      have hd : M.1.det = 0 := by rw [Matrix.det_fin_two]; simp [hM_sc_mat, hr]
      exact hd)
    have hM_sc : M = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r0 hr0) := by
      apply Units.ext
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X i j) hM_sc_mat
      fin_cases i <;> fin_cases j <;>
        simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hij
    exact hab_ne1 (by rw [← hM_mk, hM_sc, mk_scalar])
  have hyz_rel : (ζK ^ 2 - ζK + 1) + ζK * (y * z) = 0 := by
    dsimp [tM, dM] at ht2_sub_d
    linear_combination ht2_sub_d
  let w₀ : K := -((ζK ^ 2 - ζK + 1) * ζK⁻¹)
  have hyz_eq : y * z = w₀ := by
    have h1 : ζK * (y * z) = -(ζK ^ 2 - ζK + 1) := eq_neg_of_add_eq_zero_right hyz_rel
    calc y * z = ζK⁻¹ * (ζK * (y * z)) := (inv_mul_cancel_left₀ ζ₀.ne_zero _).symm
      _ = w₀ := by rw [h1]; dsimp [w₀]; ring
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    have hquad : ζK ^ 2 - ζK + 1 = 0 := by
      have := mul_eq_zero.mp (neg_eq_zero.mp hw0)
      exact this.resolve_right (inv_ne_zero ζ₀.ne_zero)
    have hζK5 : ζK ^ 5 = 1 := by simpa [ζK] using congrArg Units.val hζ₀_pow
    have hζK0 : ζK = 0 := by
      linear_combination (ζK ^ 3 + ζK ^ 2 - 1) * hquad - hζK5
    exact ζ₀.ne_zero hζK0
  have hy_ne : y ≠ 0 := left_ne_zero_of_mul (hyz_eq.trans_ne hw₀_ne)
  let d : PGL(2, K) := pglDiag5 (Units.mk0 y hy_ne)⁻¹
  have hd_a : d * pglDiag5 ζ₀ * d⁻¹ = pglDiag5 ζ₀ := by
    dsimp [d]
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1; rw [mul_right_comm, mul_inv_cancel, one_mul]
  have hd_b : d * b * d⁻¹ = mk (stdIcosaInvolution ζ₀ hζ₀) := by
    rw [← hB'_mk, show d = pglDiag5 (Units.mk0 y hy_ne)⁻¹ from rfl, ← map_inv,
      pglDiag5_apply, pglDiag5_apply, ← map_mul, ← map_mul]
    congr 1
    apply Units.ext
    have hz_eq : z = w₀ * y⁻¹ := by
      calc z = y⁻¹ * (y * z) := (inv_mul_cancel_left₀ hy_ne z).symm
        _ = w₀ * y⁻¹ := by rw [hyz_eq, mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdIcosaInvolution, hB'_val, hz_eq, ζK, w₀, Matrix.mul_apply, Fin.sum_univ_two, hy_ne]
  have hG_map1 : G.map (MulAut.conj c₁).toMonoidHom = Subgroup.closure {pglDiag5 ζ₀, b} := by
    have hG_top : (⊤ : Subgroup (alternatingGroup (Fin 5))).map (G.subtype.comp e'.toMonoidHom) =
        G := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_top, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, true_and]
      exact ⟨by rintro ⟨u, rfl⟩; exact (e' u).2, fun hx ↦ ⟨e'.symm ⟨x, hx⟩,
        congrArg Subtype.val (e'.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rw [← hG_top, Subgroup.map_map, ← closure_alt5Gen5_alt5Gen2, MonoidHom.map_closure,
      Set.image_pair]
    change Subgroup.closure {φ alt5Gen5, φ alt5Gen2} = _
    rw [hφ_gen5]
  refine ⟨d * c₁, ?_⟩
  rw [← map_conj_trans5, hG_map1, MonoidHom.map_closure, Set.image_pair]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hd_a, hd_b]

/-- Over an algebraically closed field $K$ with $(5 : K) \ne 0$, any two subgroups
$G_1, G_2 \le \mathrm{PGL}_2(K)$ isomorphic to $A_5$ (`alternatingGroup (Fin 5)`) are conjugate in
$\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_mulEquiv_alternating_five {K : Type*} [Field K] [IsAlgClosed K]
    (h5 : (5 : K) ≠ 0) (G₁ G₂ : Subgroup PGL(2, K))
    (h₁ : Nonempty (G₁ ≃* alternatingGroup (Fin 5)))
    (h₂ : Nonempty (G₂ ≃* alternatingGroup (Fin 5))) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨ζ₀, hζ₀⟩ := exists_order_five_unit h5
  obtain ⟨c₁, hc₁⟩ := conj_to_stdIcosa_of_mulEquiv h5 hζ₀ G₁ e₁.symm
  obtain ⟨c₂, hc₂⟩ := conj_to_stdIcosa_of_mulEquiv h5 hζ₀ G₂ e₂.symm
  refine ⟨c₂⁻¹ * c₁, ?_⟩
  rw [← map_conj_trans5, hc₁, ← hc₂]
  exact (map_conj_symm5 rfl).symm

end Icosahedral

/-! ### 2. Beauville's conjugacy theorem for finite coprime-order subgroups -/

section Beauville

private lemma prime_ne_zero_of_coprime_dvd {K : Type*} [Field K] {p m : ℕ} (hp : p.Prime)
    (hdvd : p ∣ m) (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ m) : (p : K) ≠ 0 := by
  intro hp0
  have hp_dvd : ringChar K ∣ p := (ringChar.spec K p).mp hp0
  rcases hcop with h0 | hnd
  · rw [h0, zero_dvd_iff] at hp_dvd
    exact hp.ne_zero hp_dvd
  · exact hnd (hp_dvd.trans hdvd)

/-- **Beauville's conjugacy theorem** (Beauville, 2010, Proposition 4.1): over an algebraically
closed field $K$, any two isomorphic finite subgroups $G_1, G_2 \le \mathrm{PGL}_2(K)$ whose order
is coprime to $\mathrm{char}(K)$ (`ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G₁`) are conjugate in
$\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_coprime_finite_mulEquiv {K : Type*} [Field K] [IsAlgClosed K]
    (G₁ G₂ : Subgroup PGL(2, K)) [Finite G₁]
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G₁)
    (heq : Nonempty (G₁ ≃* G₂)) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom := by
  obtain ⟨e⟩ := heq
  have hcard : Nat.card G₁ = Nat.card G₂ := Nat.card_congr e.toEquiv
  rcases coprime_finite_subgroup_classification G₁ hcop with
    hcyc | ⟨n, hn, hd⟩ | ha4 | hs4 | ha5
  · have : IsCyclic G₂ := isCyclic_of_surjective e.toMonoidHom e.surjective
    exact exists_conj_of_isCyclic_card_eq G₁ G₂ hcard hcop
  · obtain ⟨ed⟩ := hd
    have hc_eq : Nat.card G₁ = 2 * n := by
      rw [Nat.card_congr ed.toEquiv, DihedralGroup.nat_card]
    exact exists_conj_of_mulEquiv_dihedralGroup hn G₁ G₂ (hc_eq ▸ hcop) ⟨ed⟩ ⟨e.symm.trans ed⟩
  · obtain ⟨ea4⟩ := ha4
    have hc_eq : Nat.card G₁ = 12 := by
      rw [Nat.card_congr ea4.toEquiv, Nat.card_eq_fintype_card]; decide
    have h2 : (2 : K) ≠ 0 :=
      prime_ne_zero_of_coprime_dvd Nat.prime_two (by decide) (hc_eq ▸ hcop)
    exact exists_conj_of_mulEquiv_alternating_four h2 G₁ G₂ ⟨ea4⟩ ⟨e.symm.trans ea4⟩
  · obtain ⟨es4⟩ := hs4
    have hc_eq : Nat.card G₁ = 24 := by
      rw [Nat.card_congr es4.toEquiv, Nat.card_perm, Nat.card_fin]; decide
    have h2 : (2 : K) ≠ 0 :=
      prime_ne_zero_of_coprime_dvd Nat.prime_two (by decide) (hc_eq ▸ hcop)
    exact exists_conj_of_mulEquiv_perm_four h2 G₁ G₂ ⟨es4⟩ ⟨e.symm.trans es4⟩
  · obtain ⟨ea5⟩ := ha5
    have hc_eq : Nat.card G₁ = 60 := by
      rw [Nat.card_congr ea5.toEquiv, Nat.card_eq_fintype_card]; decide
    have h5 : (5 : K) ≠ 0 :=
      prime_ne_zero_of_coprime_dvd (by decide) (by decide) (hc_eq ▸ hcop)
    exact exists_conj_of_mulEquiv_alternating_five h5 G₁ G₂ ⟨ea5⟩ ⟨e.symm.trans ea5⟩

/-- In characteristic zero over an algebraically closed field $K$, any two isomorphic finite
subgroups $G_1, G_2 \le \mathrm{PGL}_2(K)$ are conjugate in $\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_charZero_finite_mulEquiv {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (G₁ G₂ : Subgroup PGL(2, K)) [Finite G₁] (heq : Nonempty (G₁ ≃* G₂)) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom :=
  exists_conj_of_coprime_finite_mulEquiv G₁ G₂ (Or.inl ringChar.eq_zero) heq

end Beauville

end Matrix.ProjGenLinGroup
