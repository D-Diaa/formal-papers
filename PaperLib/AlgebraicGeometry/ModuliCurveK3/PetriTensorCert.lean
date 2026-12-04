module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LowGenusPetri
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.NullstellensatzSpec
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Petri Tensor Characterization and Nullstellensatz Certificates

This file provides the characteristic-free algebraic bridges needed to transfer Gieseker--Petri
generality from an algebraically closed extension `Ω / k` down to an algebraically closed base
field `k`:

* `AlgebraicGeometry.exists_separating_uniformizer`: every one-variable function field `F / Ω`
  over an algebraically closed field admits a place `P` and uniformizer `t` such that both `t`
  and `t⁻¹` are transcendental and separating.
* `AlgebraicGeometry.exists_cols_det_ne_zero_of_linearIndependent` and
  `AlgebraicGeometry.exists_rank_and_kernel_submatrices`: invertible minor extraction for
  linearly independent row families and arbitrary matrices over a field.
* `AlgebraicGeometry.petri_forall_iff_canonical_tensor` and
  `AlgebraicGeometry.petri_forall_iff_tensor_coords`: divisor-free canonical-space and
  multiplication-tensor characterizations of Gieseker--Petri injectivity.
* `AlgebraicGeometry.exists_petriTensor_nullstellensatz_certs`: Weak Nullstellensatz Bezout
  certificates transferring the non-existence of Petri failure tuples under any ring
  specialization `σ : A →+* k`.
-/

@[expose] public section

universe u

open MvPolynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix

namespace AlgebraicGeometry

section PetriTensorCert

/-- **Separating uniformizer in arbitrary characteristic**: every one-variable function field
`F / Ω` over an algebraically closed field admits a place `P` and uniformizer `t` (`P.ord t = 1`)
such that both `t` and `t⁻¹` are transcendental over `Ω` with `F / Ω(t)` and `F / Ω(t⁻¹)`
separable. -/
theorem exists_separating_uniformizer {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] (hF : IsFunctionField Ω F) :
    ∃ (P : Place Ω F) (t : F),
      P.ord t = 1 ∧ Transcendental Ω t ∧ Algebra.IsSeparable Ω⟮t⟯ F ∧
        Transcendental Ω t⁻¹ ∧ Algebra.IsSeparable Ω⟮t⁻¹⟯ F := by
  obtain ⟨P⟩ := Place.nonempty hF
  obtain ⟨t, ht_unif⟩ := P.exists_isUniformizer
  have ht : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht_unif
  obtain ⟨ht_tr, ht_sep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  have htinv_ord : P.ord t⁻¹ = -1 := by rw [P.ord_inv, ht]
  have hnot_dvd : ¬ ((ringChar F : ℤ) ∣ P.ord t⁻¹) := by
    rw [htinv_ord, dvd_neg, ← Nat.cast_one, Int.natCast_dvd_natCast, Nat.dvd_one]
    exact CharP.ringChar_ne_one
  obtain ⟨htinv_tr, htinv_sep⟩ :=
    P.transcendental_and_isSeparable_adjoin_of_not_dvd_ord hF hnot_dvd
  exact ⟨P, t, ht, ht_tr, ht_sep, htinv_tr, htinv_sep⟩

/-- **Invertible square submatrix of a full-row-rank matrix**: if `u : Fin r → Fin n → K` is
linearly independent over a field `K`, then there exist column indices `cols : Fin r → Fin n`
such that the `r × r` submatrix `(u i (cols j))` has nonzero determinant. -/
theorem exists_cols_det_ne_zero_of_linearIndependent {K : Type*} [Field K] {r n : ℕ}
    (u : Fin r → Fin n → K) (hu : LinearIndependent K u) :
    ∃ cols : Fin r → Fin n, (Matrix.of fun i j ↦ u i (cols j)).det ≠ 0 := by
  classical
  let M : Matrix (Fin r) (Fin n) K := Matrix.of u
  have hMT_rank : Mᵀ.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcols : Mᵀ.col = u := by
      ext i j; rfl
    rw [hcols, finrank_span_eq_card hu, Fintype.card_fin]
  have hM_rank : M.rank = r := by rw [← Matrix.rank_transpose, hMT_rank]
  have hspan_top : Submodule.span K (Set.range fun j : Fin n ↦ fun i : Fin r ↦ u i j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    have h1 : (fun j : Fin n ↦ fun i : Fin r ↦ u i j) = fun j : Fin n ↦ M.col j := by
      ext j i; rfl
    rw [h1, ← Matrix.rank_eq_finrank_span_cols, hM_rank]
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ :=
    exists_linearIndependent K (Set.range fun j : Fin n ↦ fun i : Fin r ↦ u i j)
  rw [hspan_top] at hspan_s
  let _ : Finite s := hli_s.finite
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = r := by
    have hfr := finrank_span_eq_card hli_s
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s, finrank_top,
      Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hex_col : ∀ j : Fin r, ∃ c : Fin n, (fun i : Fin r ↦ u i c) = (e j).1 := fun j ↦
    hs_sub (e j).2
  choose cols hcols using hex_col
  refine ⟨cols, ?_⟩
  let A : Matrix (Fin r) (Fin r) K := Matrix.of fun i j ↦ u i (cols j)
  have hA_li : LinearIndependent K (fun j : Fin r ↦ fun i : Fin r ↦ A i j) := by
    have hcomp : (fun j : Fin r ↦ fun i : Fin r ↦ A i j) = (fun x : s ↦ (x : Fin r → K)) ∘ e := by
      ext j i
      exact congrFun (hcols j) i
    rw [hcomp]
    exact hli_s.comp e e.injective
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ j : Fin r, v j • (fun i : Fin r ↦ A i j) = 0 := by
      ext i
      have hi := congrFun hv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hi
    ext j
    exact Fintype.linearIndependent_iff.mp hA_li v hsum j
  let eA : (Fin r → K) ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofBijective A.mulVecLin ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let B : Matrix (Fin r) (Fin r) K := Matrix.of fun i j ↦ eA.symm (Pi.single j 1) i
  have hAB : A * B = 1 := by
    ext i j
    have h := congrFun (eA.apply_symm_apply (Pi.single j 1)) i
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ k : Fin r, A i k * eA.symm (Pi.single j 1) k = if i = j then 1 else 0
    have h1 : (eA (eA.symm (Pi.single j 1))) i = ∑ k : Fin r, A i k * eA.symm (Pi.single j 1) k :=
      rfl
    rw [← h1, h, Pi.single_apply]
  have hdet_mul := congrArg Matrix.det hAB
  rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
  exact left_ne_zero_of_mul (hdet_mul.symm ▸ one_ne_zero)

/-- **Rank and kernel minor extraction**: for any `p × q` matrix `M` over a field `K` with
rank `r = finrank K (range M.mulVecLin)`, there exist an invertible `r × r` submatrix of `M`
and `q - r` kernel vectors of `M` admitting an invertible `(q - r) × (q - r)` minor. -/
theorem exists_rank_and_kernel_submatrices {K : Type*} [Field K] {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) K) :
    let r : ℕ := Module.finrank K (LinearMap.range M.mulVecLin)
    r ≤ q ∧
    ∃ (rowsR : Fin r → Fin p) (colsR : Fin r → Fin q)
      (V : Fin (q - r) → Fin q → K) (colsK : Fin (q - r) → Fin q),
      (M.submatrix rowsR colsR).det ≠ 0 ∧
      (∀ j : Fin (q - r), M.mulVec (V j) = 0) ∧
      (Matrix.of fun j i : Fin (q - r) ↦ V j (colsK i)).det ≠ 0 := by
  classical
  intro r
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrq : r ≤ q := by omega
  have hker_dim : Module.finrank K (LinearMap.ker M.mulVecLin) = q - r := by omega
  refine ⟨hrq, ?_⟩
  have hspan_range : Submodule.span K (Set.range fun j : Fin q ↦ M.col j) =
      LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ :=
    exists_linearIndependent K (Set.range fun j : Fin q ↦ M.col j)
  rw [hspan_range] at hspan_s
  let _ : Finite s := hli_s.finite
  let _ : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = r := by
    have hfr := finrank_span_eq_card hli_s
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s] at hfr
    exact hfr.symm
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hex_col : ∀ j : Fin r, ∃ c : Fin q, M.col c = (e j).1 := fun j ↦ hs_sub (e j).2
  choose colsR hcolsR using hex_col
  have hu_li : LinearIndependent K (fun j : Fin r ↦ fun i : Fin p ↦ M i (colsR j)) := by
    have hcomp : (fun j : Fin r ↦ fun i : Fin p ↦ M i (colsR j)) =
        (fun x : s ↦ (x : Fin p → K)) ∘ e := by
      ext j i
      exact congrFun (hcolsR j) i
    rw [hcomp]
    exact hli_s.comp e e.injective
  obtain ⟨rowsR, hdet_tr⟩ := exists_cols_det_ne_zero_of_linearIndependent _ hu_li
  have hdetR : (M.submatrix rowsR colsR).det ≠ 0 := by
    have htr : (M.submatrix rowsR colsR)ᵀ = Matrix.of fun j i ↦ M (rowsR i) (colsR j) := by
      ext j i; rfl
    rw [← Matrix.det_transpose, htr]
    exact hdet_tr
  let bK : Module.Basis (Fin (q - r)) K (LinearMap.ker M.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker M.mulVecLin)).reindex (finCongr hker_dim)
  let V : Fin (q - r) → Fin q → K := fun j ↦ (bK j).1
  have hV_li : LinearIndependent K V :=
    bK.linearIndependent.map' (LinearMap.ker M.mulVecLin).subtype (Submodule.ker_subtype _)
  obtain ⟨colsK, hdetK⟩ := exists_cols_det_ne_zero_of_linearIndependent V hV_li
  exact ⟨rowsR, colsR, V, colsK, hdetR, fun j ↦ LinearMap.mem_ker.mp (bK j).2, hdetK⟩

/-- **Canonical-space tensor characterization of Gieseker--Petri**: on a function field `F / k`
with exact constants and canonical divisor `K` (`K.IsRiemannRochDivisor g`), the Petri map
`petriMap D K` is injective for every divisor `D` if and only if `L(K)` contains no failure
tuple `(t, ω₀, u, v, w)` with `2 ≤ t ≤ g`, `u, v` linearly independent, `u 0 = v 0 = ω₀`,
`∑ i, u i * v i = 0`, and `u i * v j = ω₀ * w i j`. -/
theorem petri_forall_iff_canonical_tensor {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {g : ℕ} {K : Divisor k F} (hK : K.IsRiemannRochDivisor g) :
    (∀ D : Divisor k F, Function.Injective (Divisor.petriMap D K)) ↔
      ¬ ∃ (t : ℕ) (_ : 2 ≤ t) (_ : t ≤ g) (ω₀ : ↥(riemannRochSpace K))
        (u v : Fin t → ↥(riemannRochSpace K)) (w : Fin t → Fin t → ↥(riemannRochSpace K)),
        LinearIndependent k u ∧ LinearIndependent k v ∧
        u ⟨0, by omega⟩ = ω₀ ∧ v ⟨0, by omega⟩ = ω₀ ∧
        (∑ i : Fin t, (u i : F) * (v i : F) = 0) ∧
        (∀ i j : Fin t, (u i : F) * (v j : F) = (ω₀ : F) * (w i j : F)) := by
  have hiff := exists_not_injective_petriMap_iff hF hex hK
  constructor
  · intro hall ⟨t, ht2, htg, ω₀, u, v, w, hu, hv, hu0, hv0, hsum0, hmul⟩
    have hnot : ∃ D : Divisor k F, ¬ Function.Injective (Divisor.petriMap D K) :=
      hiff.mpr ⟨t, ht2, htg, u, v, hu, hv, hu0.trans hv0.symm, hsum0,
        fun i j ↦ ⟨w i j, by rw [hv0]; exact hmul i j⟩⟩
    obtain ⟨D, hD⟩ := hnot
    exact hD (hall D)
  · intro hno D
    by_contra hnot
    obtain ⟨t, ht2, htg, u, v, hu, hv, h0eq, hsum0, hprod⟩ := hiff.mp ⟨D, hnot⟩
    choose w hw using hprod
    exact hno ⟨t, ht2, htg, v ⟨0, by omega⟩, u, v, w, hu, hv, h0eq, rfl, hsum0, hw⟩

/-- **Coordinate multiplication-tensor characterization of Gieseker--Petri**: given a `k`-basis
`ω` of `L(K)` and a multiplication tensor `T : Fin g → Fin g → Fin M → k` encoding linear
relations among the products `ω a * ω b`, Gieseker--Petri holds for `K` if and only if no
coordinate failure tuple `(t, u, v, w)` exists over `k`. -/
theorem petri_forall_iff_tensor_coords {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {g M : ℕ} {K : Divisor k F} (hK : K.IsRiemannRochDivisor g)
    (ω : Module.Basis (Fin g) k ↥(riemannRochSpace K))
    (T : Fin g → Fin g → Fin M → k)
    (hT : ∀ c : Fin g → Fin g → k,
      (∑ a : Fin g, ∑ b : Fin g, algebraMap k F (c a b) * ((ω a : F) * (ω b : F)) = 0) ↔
        (∀ ν : Fin M, ∑ a : Fin g, ∑ b : Fin g, c a b * T a b ν = 0)) :
    (∀ D : Divisor k F, Function.Injective (Divisor.petriMap D K)) ↔
      ∀ (t : ℕ) (_ : 2 ≤ t) (_ : t ≤ g)
        (u v : Fin t → Fin g → k) (w : Fin t → Fin t → Fin g → k),
        LinearIndependent k u → LinearIndependent k v →
        u ⟨0, by omega⟩ = v ⟨0, by omega⟩ →
        (∀ ν : Fin M, ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T a b ν = 0) →
        (∀ (i j : Fin t) (ν : Fin M),
          ∑ a : Fin g, ∑ b : Fin g,
            (u i a * v j b - v ⟨0, by omega⟩ a * w i j b) * T a b ν = 0) →
        False := by
  rw [petri_forall_iff_canonical_tensor hF hex hK]
  have hmul_expand : ∀ (p q : ↥(riemannRochSpace K)),
      (p : F) * (q : F) = ∑ a : Fin g, ∑ b : Fin g,
        algebraMap k F (ω.repr p a * ω.repr q b) * ((ω a : F) * (ω b : F)) := by
    intro p q
    have hp : (p : F) = ∑ a : Fin g, algebraMap k F (ω.repr p a) * (ω a : F) := by
      have h := congrArg Subtype.val (ω.sum_repr p).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] using h
    have hq : (q : F) = ∑ b : Fin g, algebraMap k F (ω.repr q b) * (ω b : F) := by
      have h := congrArg Subtype.val (ω.sum_repr q).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] using h
    rw [hp, hq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul]; ring
  constructor
  · intro hno t ht2 htg u v w hu hv h0eq hsum0 hmul
    let uSec : Fin t → ↥(riemannRochSpace K) := fun i ↦ ∑ a : Fin g, u i a • ω a
    let vSec : Fin t → ↥(riemannRochSpace K) := fun j ↦ ∑ a : Fin g, v j a • ω a
    let wSec : Fin t → Fin t → ↥(riemannRochSpace K) :=
      fun i j ↦ ∑ a : Fin g, w i j a • ω a
    have hrepr_u : ∀ i a, ω.repr (uSec i) a = u i a := fun i a ↦ by
      simp [uSec, Finsupp.single_apply]
    have hrepr_v : ∀ j a, ω.repr (vSec j) a = v j a := fun j a ↦ by
      simp [vSec, Finsupp.single_apply]
    have hrepr_w : ∀ i j a, ω.repr (wSec i j) a = w i j a := fun i j a ↦ by
      simp [wSec, Finsupp.single_apply]
    have huSec_li : LinearIndependent k uSec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hu c
      ext a
      have h := congrArg (fun z ↦ (Finsupp.applyAddHom a) (ω.repr z)) hc
      simp only [map_sum, LinearEquiv.map_smul, map_zero, Finsupp.applyAddHom_apply,
        Finsupp.smul_apply, smul_eq_mul, hrepr_u] at h
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hvSec_li : LinearIndependent k vSec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hv c
      ext a
      have h := congrArg (fun z ↦ (Finsupp.applyAddHom a) (ω.repr z)) hc
      simp only [map_sum, LinearEquiv.map_smul, map_zero, Finsupp.applyAddHom_apply,
        Finsupp.smul_apply, smul_eq_mul, hrepr_v] at h
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hu0 : uSec ⟨0, by omega⟩ = vSec ⟨0, by omega⟩ := by
      simp only [uSec, vSec, h0eq]
    have hsum_sec : ∑ i : Fin t, (uSec i : F) * (vSec i : F) = 0 := by
      have hrew : (∑ i : Fin t, (uSec i : F) * (vSec i : F)) =
          ∑ a : Fin g, ∑ b : Fin g,
            algebraMap k F (∑ i : Fin t, u i a * v i b) * ((ω a : F) * (ω b : F)) := by
        calc ∑ i : Fin t, (uSec i : F) * (vSec i : F)
            = ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g,
                algebraMap k F (u i a * v i b) * ((ω a : F) * (ω b : F)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [hmul_expand (uSec i) (vSec i)]
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                rw [hrepr_u, hrepr_v]
          _ = ∑ a : Fin g, ∑ i : Fin t, ∑ b : Fin g,
                algebraMap k F (u i a * v i b) * ((ω a : F) * (ω b : F)) := Finset.sum_comm
          _ = ∑ a : Fin g, ∑ b : Fin g,
                algebraMap k F (∑ i : Fin t, u i a * v i b) * ((ω a : F) * (ω b : F)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [map_sum, Finset.sum_mul]
      rw [hrew, hT]
      intro ν
      have h := hsum0 ν
      rw [← h]
      calc ∑ a : Fin g, ∑ b : Fin g, (∑ i : Fin t, u i a * v i b) * T a b ν
          = ∑ a : Fin g, ∑ i : Fin t, ∑ b : Fin g, u i a * v i b * T a b ν := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T a b ν := Finset.sum_comm
    have hmul_sec : ∀ i j : Fin t,
        (uSec i : F) * (vSec j : F) = (vSec ⟨0, by omega⟩ : F) * (wSec i j : F) := by
      intro i j
      apply sub_eq_zero.mp
      have hrew : (uSec i : F) * (vSec j : F) - (vSec ⟨0, by omega⟩ : F) * (wSec i j : F) =
          ∑ a : Fin g, ∑ b : Fin g,
            algebraMap k F (u i a * v j b - v ⟨0, by omega⟩ a * w i j b) *
              ((ω a : F) * (ω b : F)) := by
        rw [hmul_expand (uSec i) (vSec j), hmul_expand (vSec ⟨0, by omega⟩) (wSec i j)]
        simp_rw [hrepr_u, hrepr_v, hrepr_w, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hrew, hT]
      exact hmul i j
    exact hno ⟨t, ht2, htg, vSec ⟨0, by omega⟩, uSec, vSec, wSec,
      huSec_li, hvSec_li, hu0, rfl, hsum_sec, hmul_sec⟩
  · intro hno ⟨t, ht2, htg, ω₀, uSec, vSec, wSec, huSec, hvSec, hu0, hv0, hsum0, hmul⟩
    let u : Fin t → Fin g → k := fun i a ↦ ω.repr (uSec i) a
    let v : Fin t → Fin g → k := fun j a ↦ ω.repr (vSec j) a
    let w : Fin t → Fin t → Fin g → k := fun i j a ↦ ω.repr (wSec i j) a
    have hu_li : LinearIndependent k u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp huSec c
      apply ω.repr.injective
      ext a
      have h := congrFun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
      rw [map_zero]
      change (Finsupp.applyAddHom a) (ω.repr (∑ i, c i • uSec i)) = 0
      simpa only [map_sum, LinearEquiv.map_smul, Finsupp.applyAddHom_apply,
        Finsupp.smul_apply, smul_eq_mul] using h
    have hv_li : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hvSec c
      apply ω.repr.injective
      ext a
      have h := congrFun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h
      rw [map_zero]
      change (Finsupp.applyAddHom a) (ω.repr (∑ i, c i • vSec i)) = 0
      simpa only [map_sum, LinearEquiv.map_smul, Finsupp.applyAddHom_apply,
        Finsupp.smul_apply, smul_eq_mul] using h
    have h0eq : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      ext a; dsimp only [u, v]; rw [hu0, hv0]
    have hsum_coord : ∀ ν : Fin M,
        ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T a b ν = 0 := by
      have hrew : ∑ a : Fin g, ∑ b : Fin g,
          algebraMap k F (∑ i : Fin t, u i a * v i b) * ((ω a : F) * (ω b : F)) = 0 := by
        rw [← hsum0]
        symm
        calc ∑ i : Fin t, (uSec i : F) * (vSec i : F)
            = ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g,
                algebraMap k F (u i a * v i b) * ((ω a : F) * (ω b : F)) :=
              Finset.sum_congr rfl fun i _ ↦ hmul_expand (uSec i) (vSec i)
          _ = ∑ a : Fin g, ∑ i : Fin t, ∑ b : Fin g,
                algebraMap k F (u i a * v i b) * ((ω a : F) * (ω b : F)) := Finset.sum_comm
          _ = ∑ a : Fin g, ∑ b : Fin g,
                algebraMap k F (∑ i : Fin t, u i a * v i b) * ((ω a : F) * (ω b : F)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [map_sum, Finset.sum_mul]
      have hall := (hT _).mp hrew
      intro ν
      rw [← hall ν]
      calc ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T a b ν
          = ∑ a : Fin g, ∑ i : Fin t, ∑ b : Fin g, u i a * v i b * T a b ν := Finset.sum_comm
        _ = ∑ a : Fin g, ∑ b : Fin g, (∑ i : Fin t, u i a * v i b) * T a b ν := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
    have hmul_coord : ∀ (i j : Fin t) (ν : Fin M),
        ∑ a : Fin g, ∑ b : Fin g,
          (u i a * v j b - v ⟨0, by omega⟩ a * w i j b) * T a b ν = 0 := by
      intro i j
      refine (hT _).mp ?_
      have h0 : (uSec i : F) * (vSec j : F) - (vSec ⟨0, by omega⟩ : F) * (wSec i j : F) = 0 := by
        rw [hv0, hmul i j, sub_self]
      rw [← h0, hmul_expand (uSec i) (vSec j), hmul_expand (vSec ⟨0, by omega⟩) (wSec i j)]
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]; rfl
    exact hno t ht2 htg u v w hu_li hv_li h0eq hsum_coord hmul_coord

/-- Private helper: lift a multivariate polynomial over `Ω` whose coefficients lie in a subring
`A ⊆ Ω` to a multivariate polynomial over `A`. -/
private theorem exists_mvPolynomial_lift_subring {Ω : Type u} [CommRing Ω] {N : ℕ}
    (A : Subring Ω) (f : MvPolynomial (Fin N) Ω) (hf : ∀ m ∈ f.support, f.coeff m ∈ A) :
    ∃ fA : MvPolynomial (Fin N) A, MvPolynomial.map A.subtype fA = f := by
  classical
  let fA : MvPolynomial (Fin N) A :=
    ∑ m ∈ f.support.attach, MvPolynomial.monomial m.1 ⟨f.coeff m.1, hf m.1 m.2⟩
  refine ⟨fA, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map]
  dsimp only [fA]
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single ⟨m, hm⟩
      (fun j _ hne ↦ by
        rw [MvPolynomial.coeff_monomial]
        have : j.1 ≠ m := fun h ↦ hne (Subtype.ext h)
        simp [this])
      (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
    simp
  · rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [MvPolynomial.coeff_monomial]
      have : j.1 ≠ m := fun h ↦ hm (h ▸ j.2)
      simp [this], map_zero]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

/-- **Weak Nullstellensatz transfer for Petri multiplication tensors**: if a multiplication tensor
`T : Fin g → Fin g → Fin M → Ω` over an algebraically closed field `Ω` admits no Petri failure
tuple `(t, u, v, w)` (`2 ≤ t ≤ g`), then there exists a finite subset `S_petri ⊆ Ω` such that for
any subring `A ⊆ Ω` containing `S_petri` and all entries of `T`, and any ring homomorphism
`σ : A →+* k` into a field `k`, the specialized tensor `σ ∘ T` admits no Petri failure tuple
over `k`. -/
theorem exists_petriTensor_nullstellensatz_certs {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {g M : ℕ} (T : Fin g → Fin g → Fin M → Ω)
    (hno : ∀ (t : ℕ) (_ : 2 ≤ t) (_ : t ≤ g)
      (u v : Fin t → Fin g → Ω) (w : Fin t → Fin t → Fin g → Ω),
      LinearIndependent Ω u → LinearIndependent Ω v →
      u ⟨0, by omega⟩ = v ⟨0, by omega⟩ →
      (∀ ν : Fin M, ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T a b ν = 0) →
      (∀ (i j : Fin t) (ν : Fin M),
        ∑ a : Fin g, ∑ b : Fin g,
          (u i a * v j b - v ⟨0, by omega⟩ a * w i j b) * T a b ν = 0) →
      False) :
    ∃ S_petri : Finset Ω,
      ∀ {k : Type u} [Field k] {A : Subring Ω}
        (_ : ∀ c ∈ S_petri, c ∈ A)
        (hT_mem : ∀ a b ν, T a b ν ∈ A)
        (σ : A →+* k),
        let T_k : Fin g → Fin g → Fin M → k := fun a b ν ↦ σ ⟨T a b ν, hT_mem a b ν⟩
        ∀ (t : ℕ) (_ : 2 ≤ t) (_ : t ≤ g)
          (u v : Fin t → Fin g → k) (w : Fin t → Fin t → Fin g → k),
          LinearIndependent k u → LinearIndependent k v →
          u ⟨0, by omega⟩ = v ⟨0, by omega⟩ →
          (∀ ν : Fin M, ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T_k a b ν = 0) →
          (∀ (i j : Fin t) (ν : Fin M),
            ∑ a : Fin g, ∑ b : Fin g,
              (u i a * v j b - v ⟨0, by omega⟩ a * w i j b) * T_k a b ν = 0) →
          False := by
  classical
  let VarT : ℕ → Type := fun t ↦
    ((Fin t × Fin g) ⊕ (Fin t × Fin g)) ⊕ ((Fin t × Fin t × Fin g) ⊕ Fin 2)
  let EqT : ℕ → Type := fun t ↦
    (Fin g ⊕ Fin M) ⊕ ((Fin t × Fin t × Fin M) ⊕ Fin 2)
  let eVar : ∀ t : ℕ, VarT t ≃ Fin (Fintype.card (VarT t)) := fun t ↦ Fintype.equivFin (VarT t)
  let eEq : ∀ t : ℕ, EqT t ≃ Fin (Fintype.card (EqT t)) := fun t ↦ Fintype.equivFin (EqT t)
  let mkSys : ∀ {R : Type u} [CommRing R] (TR : Fin g → Fin g → Fin M → R)
      (t : ℕ) (ht : 2 ≤ t) (I J : Fin t → Fin g),
      Fin (Fintype.card (EqT t)) → MvPolynomial (Fin (Fintype.card (VarT t))) R :=
    fun {R} _ TR t ht I J idx ↦
      let uX : Fin t → Fin g → MvPolynomial (Fin (Fintype.card (VarT t))) R :=
        fun i a ↦ MvPolynomial.X (eVar t (Sum.inl (Sum.inl (i, a))))
      let vX : Fin t → Fin g → MvPolynomial (Fin (Fintype.card (VarT t))) R :=
        fun i a ↦ MvPolynomial.X (eVar t (Sum.inl (Sum.inr (i, a))))
      let wX : Fin t → Fin t → Fin g → MvPolynomial (Fin (Fintype.card (VarT t))) R :=
        fun i j a ↦ MvPolynomial.X (eVar t (Sum.inr (Sum.inl (i, j, a))))
      let zX : Fin 2 → MvPolynomial (Fin (Fintype.card (VarT t))) R :=
        fun s ↦ MvPolynomial.X (eVar t (Sum.inr (Sum.inr s)))
      match (eEq t).symm idx with
      | Sum.inl (Sum.inl a) => uX ⟨0, by omega⟩ a - vX ⟨0, by omega⟩ a
      | Sum.inl (Sum.inr ν) =>
          ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, uX i a * vX i b * MvPolynomial.C (TR a b ν)
      | Sum.inr (Sum.inl (i, j, ν)) =>
          ∑ a : Fin g, ∑ b : Fin g,
            (uX i a * vX j b - vX ⟨0, by omega⟩ a * wX i j b) * MvPolynomial.C (TR a b ν)
      | Sum.inr (Sum.inr s) =>
          if s = 0 then zX 0 * (Matrix.of fun i j ↦ uX i (I j)).det - 1
          else zX 1 * (Matrix.of fun i j ↦ vX i (J j)).det - 1
  have hno_sol : ∀ (tf : Fin (g - 1)) (I J : Fin (tf.1 + 2) → Fin g),
      ∀ x : Fin (Fintype.card (VarT (tf.1 + 2))) → Ω,
        ¬ ∀ idx : Fin (Fintype.card (EqT (tf.1 + 2))),
          MvPolynomial.aeval x (mkSys T (tf.1 + 2) (by omega) I J idx) = 0 := by
    intro tf I J x hx
    let t := tf.1 + 2
    have ht2 : 2 ≤ t := by omega
    have htg : t ≤ g := by omega
    let u : Fin t → Fin g → Ω := fun i a ↦ x (eVar t (Sum.inl (Sum.inl (i, a))))
    let v : Fin t → Fin g → Ω := fun i a ↦ x (eVar t (Sum.inl (Sum.inr (i, a))))
    let w : Fin t → Fin t → Fin g → Ω := fun i j a ↦ x (eVar t (Sum.inr (Sum.inl (i, j, a))))
    have hdet_u : (Matrix.of fun i j ↦ u i (I j)).det ≠ 0 := by
      have h0 := hx (eEq t (Sum.inr (Sum.inr 0)))
      dsimp only [mkSys] at h0
      rw [Equiv.symm_apply_apply] at h0
      simp only [↓reduceIte, map_sub, map_mul, map_one, MvPolynomial.aeval_X, sub_eq_zero] at h0
      have hdet_map : MvPolynomial.aeval x
          (Matrix.of fun i j ↦
            (MvPolynomial.X (eVar t (Sum.inl (Sum.inl (i, I j)))) :
              MvPolynomial (Fin (Fintype.card (VarT t))) Ω)).det =
          (Matrix.of fun i j ↦ u i (I j)).det := by
        change (MvPolynomial.aeval x).toRingHom _ = _
        rw [RingHom.map_det]
        congr 1; ext i j; simp [u]
      rw [hdet_map] at h0
      exact right_ne_zero_of_mul (h0.symm ▸ one_ne_zero)
    have hdet_v : (Matrix.of fun i j ↦ v i (J j)).det ≠ 0 := by
      have h0 := hx (eEq t (Sum.inr (Sum.inr 1)))
      dsimp only [mkSys] at h0
      rw [Equiv.symm_apply_apply] at h0
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
        sub_eq_zero] at h0
      have hdet_map : MvPolynomial.aeval x
          (Matrix.of fun i j ↦
            (MvPolynomial.X (eVar t (Sum.inl (Sum.inr (i, J j)))) :
              MvPolynomial (Fin (Fintype.card (VarT t))) Ω)).det =
          (Matrix.of fun i j ↦ v i (J j)).det := by
        change (MvPolynomial.aeval x).toRingHom _ = _
        rw [RingHom.map_det]
        congr 1; ext i j; simp [v]
      rw [hdet_map] at h0
      exact right_ne_zero_of_mul (h0.symm ▸ one_ne_zero)
    have hli_of_det : ∀ (f : Fin t → Fin g → Ω) (cols : Fin t → Fin g),
        (Matrix.of fun i j ↦ f i (cols j)).det ≠ 0 → LinearIndependent Ω f := by
      intro f cols hdet
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let A : Matrix (Fin t) (Fin t) Ω := (Matrix.of fun i j ↦ f i (cols j))ᵀ
      have hAdet : A.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
      have hmul : A.mulVec c = 0 := by
        ext j
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hcj := congrFun hc (cols j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
        simpa only [A, Matrix.transpose_apply, Matrix.of_apply, mul_comm] using hcj
      have hc0 : c = 0 := by
        have h := congrArg (A⁻¹.mulVec) hmul
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
      intro i; exact congrFun hc0 i
    have h0eq : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      ext a
      have h0 := hx (eEq t (Sum.inl (Sum.inl a)))
      dsimp only [mkSys] at h0
      rw [Equiv.symm_apply_apply, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        sub_eq_zero] at h0
      exact h0
    have hsum0 : ∀ ν : Fin M,
        ∑ i : Fin t, ∑ a : Fin g, ∑ b : Fin g, u i a * v i b * T a b ν = 0 := by
      intro ν
      have h0 := hx (eEq t (Sum.inl (Sum.inr ν)))
      dsimp only [mkSys] at h0
      rw [Equiv.symm_apply_apply] at h0
      simpa only [map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, u, v] using h0
    have hmul0 : ∀ (i j : Fin t) (ν : Fin M),
        ∑ a : Fin g, ∑ b : Fin g,
          (u i a * v j b - v ⟨0, by omega⟩ a * w i j b) * T a b ν = 0 := by
      intro i j ν
      have h0 := hx (eEq t (Sum.inr (Sum.inl (i, j, ν))))
      dsimp only [mkSys] at h0
      rw [Equiv.symm_apply_apply] at h0
      simpa only [map_sum, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, u, v, w] using h0
    exact hno t ht2 htg u v w (hli_of_det u I hdet_u) (hli_of_det v J hdet_v) h0eq hsum0 hmul0
  choose Qcert hQcert using fun (tf : Fin (g - 1)) (I J : Fin (tf.1 + 2) → Fin g) ↦
    exists_nullstellensatz_cert (mkSys T (tf.1 + 2) (by omega) I J) (hno_sol tf I J)
  let S_petri : Finset Ω :=
    Finset.univ.biUnion fun tf : Fin (g - 1) ↦
      Finset.univ.biUnion fun I : Fin (tf.1 + 2) → Fin g ↦
        Finset.univ.biUnion fun J : Fin (tf.1 + 2) → Fin g ↦
          Finset.univ.biUnion fun idx : Fin (Fintype.card (EqT (tf.1 + 2))) ↦
            (Qcert tf I J idx).support.image (Qcert tf I J idx).coeff
  refine ⟨S_petri, ?_⟩
  intro k _ A hS hT_mem σ T_k t ht2 htg u v w hu hv h0eq hsum0 hmul0
  obtain ⟨t0, rfl⟩ : ∃ t0 : ℕ, t0 + 2 = t := ⟨t - 2, by omega⟩
  let tf : Fin (g - 1) := ⟨t0, by omega⟩
  obtain ⟨I, hdetI⟩ := exists_cols_det_ne_zero_of_linearIndependent u hu
  obtain ⟨J, hdetJ⟩ := exists_cols_det_ne_zero_of_linearIndependent v hv
  let TA : Fin g → Fin g → Fin M → A := fun a b ν ↦ ⟨T a b ν, hT_mem a b ν⟩
  choose QcertA hQcertA using fun idx : Fin (Fintype.card (EqT (tf.1 + 2))) ↦
    exists_mvPolynomial_lift_subring A (Qcert tf I J idx) fun m hm ↦
      hS _ (Finset.mem_biUnion.mpr ⟨tf, Finset.mem_univ tf,
        Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I,
          Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ J,
            Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_image_of_mem _ hm⟩⟩⟩⟩)
  have hmk_map : ∀ idx : Fin (Fintype.card (EqT (tf.1 + 2))),
      MvPolynomial.map A.subtype (mkSys TA (tf.1 + 2) (by omega) I J idx) =
        mkSys T (tf.1 + 2) (by omega) I J idx := by
    intro idx
    dsimp only [mkSys]
    cases h : (eEq (tf.1 + 2)).symm idx with
    | inl p =>
      cases p with
      | inl a => simp
      | inr ν => simp [TA]
    | inr p =>
      cases p with
      | inl ijv => rcases ijv with ⟨i, j, ν⟩; simp [TA]
      | inr s =>
        dsimp only
        split_ifs
        · rw [map_sub, map_mul, map_one, MvPolynomial.map_X, RingHom.map_det]
          congr 2; exact congrArg Matrix.det (by ext i j; simp)
        · rw [map_sub, map_mul, map_one, MvPolynomial.map_X, RingHom.map_det]
          congr 2; exact congrArg Matrix.det (by ext i j; simp)
  have hcertA : ∑ idx : Fin (Fintype.card (EqT (tf.1 + 2))),
      QcertA idx * mkSys TA (tf.1 + 2) (by omega) I J idx = 1 := by
    apply MvPolynomial.map_injective A.subtype Subtype.val_injective
    rw [map_sum, map_one]
    refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans (hQcert tf I J)
    rw [map_mul, hQcertA idx, hmk_map idx]
  let pt : Fin (Fintype.card (VarT (tf.1 + 2))) → k := fun idx ↦
    match (eVar (tf.1 + 2)).symm idx with
    | Sum.inl (Sum.inl (i, a)) => u i a
    | Sum.inl (Sum.inr (i, a)) => v i a
    | Sum.inr (Sum.inl (i, j, a)) => w i j a
    | Sum.inr (Sum.inr s) =>
        if s = 0 then (Matrix.of fun i j ↦ u i (I j)).det⁻¹
        else (Matrix.of fun i j ↦ v i (J j)).det⁻¹
  have hpt_u : ∀ i a, pt (eVar (tf.1 + 2) (Sum.inl (Sum.inl (i, a)))) = u i a := fun i a ↦ by
    simp [pt]
  have hpt_v : ∀ i a, pt (eVar (tf.1 + 2) (Sum.inl (Sum.inr (i, a)))) = v i a := fun i a ↦ by
    simp [pt]
  have hpt_w : ∀ i j a, pt (eVar (tf.1 + 2) (Sum.inr (Sum.inl (i, j, a)))) = w i j a :=
    fun i j a ↦ by simp [pt]
  have hpt_z0 : pt (eVar (tf.1 + 2) (Sum.inr (Sum.inr 0))) =
      (Matrix.of fun i j ↦ u i (I j)).det⁻¹ := by simp [pt]
  have hpt_z1 : pt (eVar (tf.1 + 2) (Sum.inr (Sum.inr 1))) =
      (Matrix.of fun i j ↦ v i (J j)).det⁻¹ := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [pt, h10]
  have heval0 : ∀ idx : Fin (Fintype.card (EqT (tf.1 + 2))),
      MvPolynomial.eval₂Hom σ pt (mkSys TA (tf.1 + 2) (by omega) I J idx) = 0 := by
    intro idx
    dsimp only [mkSys]
    cases h : (eEq (tf.1 + 2)).symm idx with
    | inl p =>
      cases p with
      | inl a =>
        simp only [map_sub, MvPolynomial.eval₂Hom_X', hpt_u, hpt_v, sub_eq_zero]
        exact congrFun h0eq a
      | inr ν =>
        simpa only [map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
          hpt_u, hpt_v, TA] using hsum0 ν
    | inr p =>
      cases p with
      | inl ijv =>
        rcases ijv with ⟨i, j, ν⟩
        simpa only [map_sum, map_mul, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
          hpt_u, hpt_v, hpt_w, TA] using hmul0 i j ν
      | inr s =>
        dsimp only
        split_ifs
        · rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', hpt_z0, RingHom.map_det]
          have hm : (MvPolynomial.eval₂Hom σ pt).mapMatrix
              (Matrix.of fun i j ↦
                MvPolynomial.X (eVar (tf.1 + 2) (Sum.inl (Sum.inl (i, I j))))) =
              Matrix.of fun i j ↦ u i (I j) := by
            ext i j; simp [hpt_u]
          rw [hm, inv_mul_cancel₀ hdetI, sub_self]
        · rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', hpt_z1, RingHom.map_det]
          have hm : (MvPolynomial.eval₂Hom σ pt).mapMatrix
              (Matrix.of fun i j ↦
                MvPolynomial.X (eVar (tf.1 + 2) (Sum.inl (Sum.inr (i, J j))))) =
              Matrix.of fun i j ↦ v i (J j) := by
            ext i j; simp [hpt_v]
          rw [hm, inv_mul_cancel₀ hdetJ, sub_self]
  have h10 := congrArg (MvPolynomial.eval₂Hom σ pt) hcertA
  rw [map_sum, map_one] at h10
  have hzero : ∑ idx : Fin (Fintype.card (EqT (tf.1 + 2))),
      MvPolynomial.eval₂Hom σ pt (QcertA idx * mkSys TA (tf.1 + 2) (by omega) I J idx) = 0 :=
    Finset.sum_eq_zero fun idx _ ↦ by rw [map_mul, heval0 idx, mul_zero]
  exact zero_ne_one (hzero.symm.trans h10)

end PetriTensorCert

end AlgebraicGeometry
