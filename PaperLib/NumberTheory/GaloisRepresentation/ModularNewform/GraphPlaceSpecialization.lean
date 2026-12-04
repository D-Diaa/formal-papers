module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpanDivisorAction

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Cofinite Specialization of Principal Divisors Along Constant Extensions

Let `k` be an algebraically closed field of characteristic zero, `F / k` an algebraic function
field, and `K / F` an algebraically closed extension. Given a nonzero rational function
`H ∈ (FractionRing (K ⊗[k] F))ˣ`, this module proves `exists_finset_cofinite_spec_principal`:
there exists a finite set `S : Finset K` such that for every finite intermediate field
`L : IntermediateField F K` containing `S`, every graph place in `(div H).support` factors through
`L` and for cofinitely many places `P_L : Place k L`, the specialized divisor
`specDiv hF hFK L P_L P_base (Divisor.principal hFK H)` is a principal divisor of `F / k`.

We also export the local constant-place ratio lemma
`exists_ratio_evalP_ne_zero_of_mem_integers_constPlace`, which represents any function integral at
`constPlace P` as a quotient in `K ⊗[k] P.integers` whose denominator has nonzero residue at `P`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Chapters I and III.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension
open PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction
open scoped BigOperators IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceSpecialization

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### 1. Constant-Place Local Ratio Representation -/

/-- Any function `z ∈ FractionRing (K ⊗[k] F)` integral at `constPlace P` can be written as a
ratio `u / v` of elements `u = ∑ cU i ⊗ aU i`, `v = ∑ cV j ⊗ aV j` with `aU i, aV j ∈ P.integers`
and nonvanishing constant-place residue `∑ cV j * placeVal hF P (aV j) ≠ 0`. -/
theorem exists_ratio_evalP_ne_zero_of_mem_integers_constPlace {k F : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (P : Place k F)
    {z : FractionRing (K ⊗[k] F)} (hz : z ∈ (constPlace hF K hFK P).integers) :
    ∃ (nU nV : ℕ) (cU : Fin nU → K) (aU : Fin nU → P.integers)
      (cV : Fin nV → K) (aV : Fin nV → P.integers),
      (∑ j, cV j * algebraMap k K (placeVal hF P (aV j).1)) ≠ 0 ∧
      z * algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ j, cV j ⊗ₜ[k] (aV j).1) =
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ i, cU i ⊗ₜ[k] (aU i).1) := by
  classical
  let F_K := FractionRing (K ⊗[k] F)
  rcases eq_or_ne z 0 with rfl | hz0
  · refine ⟨0, 1, Fin.elim0, Fin.elim0, fun _ ↦ 1, fun _ ↦ 1, ?_, by simp⟩
    simp [placeVal_one]
  obtain ⟨tP, htP, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have htP_tr : Transcendental k tP := P.transcendental_of_ord_ne_zero (by omega)
  have htP_int : tP ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have htP_ev : placeVal hF P tP = 0 := placeVal_eq_zero_of_ord_pos hF P htP_int (by omega)
  let Dz := Divisor.principal hFK (Units.mk0 z hz0)
  let S_graph : Finset (F →ₐ[k] K) :=
    Dz.support.biUnion fun Q ↦
      if h : ∃ σ : F →ₐ[k] K, Q = graphPlace hF K hFK σ then {h.choose} else ∅
  let evalP : K ⊗[k] P.integers →ₐ[K] K :=
    { __ := Algebra.TensorProduct.lift (AlgHom.id k K)
        ((Algebra.ofId k K).comp (placeEval hF P)) (fun _ _ ↦ Commute.all _ _)
      commutes' := fun c ↦ by
        change Algebra.TensorProduct.lift (AlgHom.id k K) _ _ (c ⊗ₜ[k] 1) = c
        simp }
  let inclP : K ⊗[k] P.integers →ₐ[k] K ⊗[k] F :=
    Algebra.TensorProduct.map (AlgHom.id k K) (IsScalarTower.toAlgHom k P.integers F)
  let v_int : K ⊗[k] P.integers := ∏ σ ∈ S_graph,
    ((1 : K) ⊗ₜ[k] (⟨tP, htP_int⟩ : P.integers) - σ tP ⊗ₜ[k] (1 : P.integers)) ^
      (-(graphPlace hF K hFK σ).ord z).toNat
  have hv_evP : evalP v_int ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun σ _ ↦ by
      rw [map_pow]; refine pow_ne_zero _ ?_; rw [map_sub]
      have h1 : evalP ((1 : K) ⊗ₜ[k] (⟨tP, htP_int⟩ : P.integers)) = 0 := by
        change 1 * algebraMap k K (placeEval hF P ⟨tP, htP_int⟩) = 0
        rw [← placeVal_of_mem hF P htP_int, htP_ev, map_zero, mul_zero]
      have h2 : evalP (σ tP ⊗ₜ[k] (1 : P.integers)) = σ tP := by
        change σ tP * algebraMap k K (placeEval hF P 1) = σ tP
        rw [map_one, map_one, mul_one]
      rw [h1, h2, zero_sub, neg_ne_zero]
      exact (transcendental_map_algHom σ htP_tr).ne_zero
  have hlin_incl (σ : F →ₐ[k] K) :
      algebraMap (K ⊗[k] F) F_K (inclP ((1 : K) ⊗ₜ[k] ⟨tP, htP_int⟩)) -
        algebraMap (K ⊗[k] F) F_K (inclP (σ tP ⊗ₜ[k] 1)) =
        tensorRightMap k K F tP - algebraMap K F_K (σ tP) := by
    rw [tensorRightMap_apply]
    simp only [inclP, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    rfl
  have hv_ne : algebraMap (K ⊗[k] F) F_K (inclP v_int) ≠ 0 := by
    dsimp only [v_int]; rw [map_prod, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun σ _ ↦ by
      rw [map_pow, map_pow]; refine pow_ne_zero _ ?_; rw [map_sub, map_sub, hlin_incl σ]
      intro h0
      have := graphPlace_ord_sub_eq_one hF K hFK σ htP_tr
      rw [h0, Place.ord_zero] at this; norm_num at this
  let u0 := z * algebraMap (K ⊗[k] F) F_K (inclP v_int)
  have hu0_ne : u0 ≠ 0 := mul_ne_zero hz0 hv_ne
  have hu0_graph : ∀ σ : F →ₐ[k] K, 0 ≤ (graphPlace hF K hFK σ).ord u0 := by
    intro σ
    rw [(graphPlace hF K hFK σ).ord_mul hz0 hv_ne]
    by_cases hneg : (graphPlace hF K hFK σ).ord z < 0
    · have hσ : σ ∈ S_graph := by
        refine Finset.mem_biUnion.mpr ⟨graphPlace hF K hFK σ,
          WeilDivisor.mem_support_iff.mpr (by rw [Divisor.coeff_principal, Units.val_mk0]; omega),
          ?_⟩
        split_ifs with hexσ
        · rw [Finset.mem_singleton]
          exact graphPlace_injective hF K hFK hexσ.choose_spec
        · exact absurd ⟨σ, rfl⟩ hexσ
      dsimp only [v_int]; rw [map_prod, map_prod]
      have hfac : ∀ ρ ∈ S_graph, algebraMap (K ⊗[k] F) F_K (inclP
          (((1 : K) ⊗ₜ[k] ⟨tP, htP_int⟩ - ρ tP ⊗ₜ[k] 1) ^
            (-(graphPlace hF K hFK ρ).ord z).toNat)) ≠ 0 := fun ρ _ ↦ by
        rw [map_pow, map_pow, map_sub, map_sub, hlin_incl ρ]
        refine pow_ne_zero _ fun h0 ↦ ?_
        have := graphPlace_ord_sub_eq_one hF K hFK ρ htP_tr
        rw [h0, Place.ord_zero] at this; norm_num at this
      rw [(graphPlace hF K hFK σ).ord_prod S_graph hfac]
      have hterm_nn : ∀ ρ ∈ S_graph, 0 ≤ (graphPlace hF K hFK σ).ord
          (algebraMap (K ⊗[k] F) F_K (inclP (((1 : K) ⊗ₜ[k] ⟨tP, htP_int⟩ - ρ tP ⊗ₜ[k] 1) ^
            (-(graphPlace hF K hFK ρ).ord z).toNat))) := fun ρ _ ↦
        (graphPlace hF K hFK σ).mem_integers_iff_ord_nonneg.mp
          (algebraMap_mem_integers_graphPlace hF K hFK σ _)
      have hle := Finset.single_le_sum hterm_nn hσ
      rw [map_pow, map_pow, (graphPlace hF K hFK σ).ord_pow, map_sub, map_sub, hlin_incl σ,
        graphPlace_ord_sub_eq_one hF K hFK σ htP_tr, mul_one, Int.toNat_of_nonneg (by omega)] at hle
      omega
    · have hv_nn : 0 ≤ (graphPlace hF K hFK σ).ord (algebraMap (K ⊗[k] F) F_K (inclP v_int)) :=
        (graphPlace hF K hFK σ).mem_integers_iff_ord_nonneg.mp
          (algebraMap_mem_integers_graphPlace hF K hFK σ _)
      omega
  have hu0_P : 0 ≤ (constPlace hF K hFK P).ord u0 := by
    have hv_P : algebraMap (K ⊗[k] F) F_K (inclP v_int) ∈ (constPlace hF K hFK P).integers := by
      dsimp only [v_int]; rw [map_prod, map_prod]
      refine prod_mem fun σ _ ↦ by
        rw [map_pow, map_pow]; refine pow_mem ?_ _; rw [map_sub, map_sub, hlin_incl σ]
        exact sub_mem (by
          rw [Place.mem_integers_iff_ord_nonneg, constPlace_ord_tensorRightMap]; omega)
          ((constPlace hF K hFK P).algebraMap_mem_integers _)
    exact (constPlace hF K hFK P).mem_integers_iff_ord_nonneg.mp (mul_mem hz hv_P)
  let Du0 := Divisor.principal hFK (Units.mk0 u0 hu0_ne)
  let S_const : Finset (Place k F) :=
    (Du0.support.biUnion fun Q ↦
      if h : ∃ P' : Place k F, Q = constPlace hF K hFK P' then {h.choose} else ∅).erase P
  let B_u : Divisor k F :=
    ∑ P' ∈ S_const, ((-(constPlace hF K hFK P').ord u0) ⊔ 0) • WeilDivisor.ofPoint P'
  have hBu_P : B_u.coeff P = 0 := by
    dsimp only [B_u]; rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun P' hP' ↦ by
      change (((-(constPlace hF K hFK P').ord u0) ⊔ 0) • WeilDivisor.ofPoint P').coeff P = 0
      rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (Finset.ne_of_mem_erase hP').symm, mul_zero]
  have hu0_mem : u0 ∈ riemannRochSpace (constDiv hF K hFK B_u) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hu0_ne]
    intro Q
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P', rfl⟩ | ⟨σ, rfl⟩
    · rw [coeff_constDiv_constPlace]
      rcases eq_or_ne P' P with rfl | hne
      · rw [hBu_P, neg_zero]; exact hu0_P
      · by_cases hneg : (constPlace hF K hFK P').ord u0 < 0
        · have hP'_mem : P' ∈ S_const := by
            refine Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr
              ⟨constPlace hF K hFK P',
                WeilDivisor.mem_support_iff.mpr
                  (by rw [Divisor.coeff_principal, Units.val_mk0]; omega), ?_⟩⟩
            split_ifs with hexP
            · rw [Finset.mem_singleton]
              exact constPlace_injective hF K hFK hexP.choose_spec
            · exact absurd ⟨P', rfl⟩ hexP
          have hcoeff : B_u.coeff P' = (-(constPlace hF K hFK P').ord u0) ⊔ 0 := by
            dsimp only [B_u]
            rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single P']
            · change (((-(constPlace hF K hFK P').ord u0) ⊔ 0) • WeilDivisor.ofPoint P').coeff P' =
                _
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
            · intro P'' _ hne'
              change (((-(constPlace hF K hFK P'').ord u0) ⊔ 0) •
                WeilDivisor.ofPoint P'').coeff P' = 0
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne'.symm, mul_zero]
            · intro h; exact absurd hP'_mem h
          rw [hcoeff]; omega
        · have hBnn : 0 ≤ B_u.coeff P' := by
            dsimp only [B_u]; rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
            refine Finset.sum_nonneg fun P'' _ ↦ ?_
            change 0 ≤
              (((-(constPlace hF K hFK P'').ord u0) ⊔ 0) • WeilDivisor.ofPoint P'').coeff P'
            rw [WeilDivisor.coeff_zsmul]
            exact mul_nonneg le_sup_right
              (WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg P'') P')
          omega
    · rw [coeff_constDiv_of_not_range hF K hFK B_u
        (fun P' ↦ (constPlace_ne_graphPlace hF K hFK P' σ).symm), neg_zero]
      exact hu0_graph σ
  rw [riemannRochSpace_constDiv_eq_span hF K hFK B_u] at hu0_mem
  have hu0_span : ∃ (nU : ℕ) (cU : Fin nU → K) (aU : Fin nU → P.integers),
      u0 = algebraMap (K ⊗[k] F) F_K (∑ i, cU i ⊗ₜ[k] (aU i).1) :=
    Submodule.span_induction
      (p := fun w _ ↦ ∃ (nU : ℕ) (cU : Fin nU → K) (aU : Fin nU → P.integers),
        w = algebraMap (K ⊗[k] F) F_K (∑ i, cU i ⊗ₜ[k] (aU i).1))
      (fun w hw ↦ by
        obtain ⟨f, hf, rfl⟩ := hw
        have hf_int : f ∈ P.integers := by
          rcases eq_or_ne f 0 with rfl | hf0
          · exact P.integers.zero_mem
          · have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
            rw [hBu_P, neg_zero] at hord
            exact P.mem_integers_iff_ord_nonneg.mpr hord
        exact ⟨1, fun _ ↦ 1, fun _ ↦ ⟨f, hf_int⟩, by simp [tensorRightMap_apply]; rfl⟩)
      ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      (fun _ _ _ _ ⟨n₁, c₁, a₁, hw₁⟩ ⟨n₂, c₂, a₂, hw₂⟩ ↦
        ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append a₁ a₂, by
          rw [hw₁, hw₂, ← map_add, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩)
      (fun c _ _ ⟨n₁, c₁, a₁, heq⟩ ↦ ⟨n₁, fun i ↦ c * c₁ i, a₁, by
        rw [heq, Algebra.smul_def, IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K, ← map_mul,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.algebraMap_self, RingHom.id_apply, one_mul]⟩)
      hu0_mem
  obtain ⟨nU, cU, aU, hu0_eq⟩ := hu0_span
  have hv_sum : ∃ (nV : ℕ) (cV : Fin nV → K) (aV : Fin nV → P.integers),
      v_int = ∑ j, cV j ⊗ₜ[k] aV j := by
    induction v_int using TensorProduct.inductionOn with
    | tmul c a => exact ⟨1, fun _ ↦ c, fun _ ↦ a, by simp⟩
    | add v₁ v₂ h₁ h₂ =>
      obtain ⟨n₁, c₁, a₁, hv₁⟩ := h₁; obtain ⟨n₂, c₂, a₂, hv₂⟩ := h₂
      exact ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append a₁ a₂, by
        rw [hv₁, hv₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
  obtain ⟨nV, cV, aV, hv_eq⟩ := hv_sum
  refine ⟨nU, nV, cU, aU, cV, aV, ?_, ?_⟩
  · rw [hv_eq, map_sum] at hv_evP
    have hsum_eq : ∑ j, evalP (cV j ⊗ₜ[k] aV j) =
        ∑ j, cV j * algebraMap k K (placeVal hF P (aV j).1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        change cV j * algebraMap k K (placeEval hF P (aV j)) = _
        rw [← placeVal_of_mem hF P (aV j).2]
    rwa [← hsum_eq]
  · have hinc : inclP v_int = ∑ j, cV j ⊗ₜ[k] (aV j).1 := by
      rw [hv_eq, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [inclP]
    rw [← hinc]; exact hu0_eq

/-! ### 2. Tensor-Specialization Utilities and Modular Local Helpers -/

section Helpers

private theorem eq_of_le_of_degree_eq {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {D₁ D₂ : Divisor k F} (hle : D₁ ≤ D₂)
    (hdeg : Divisor.degree D₁ = Divisor.degree D₂) : D₁ = D₂ := by
  have hdiff_nn : 0 ≤ D₂ - D₁ := sub_nonneg.mpr hle
  have hdiff_deg : Divisor.degree (D₂ - D₁) = 0 := by rw [Divisor.degree_sub, hdeg, sub_self]
  have hdiff0 : D₂ - D₁ = 0 := by
    refine WeilDivisor.ext fun P ↦ ?_
    have hnn := (WeilDivisor.nonneg_iff _).mp hdiff_nn P
    by_contra hne
    rw [WeilDivisor.coeff_zero] at hne
    have hpos : 0 < (D₂ - D₁).coeff P := by omega
    have hPpos : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
    have hdeg_pos : 0 < Divisor.degree (D₂ - D₁) := by
      rw [Divisor.degree_eq_sum_support]
      have hterm_nn : ∀ Q ∈ (D₂ - D₁).support, 0 ≤ (D₂ - D₁).coeff Q * (Q.degree : ℤ) :=
        fun Q _ ↦ mul_nonneg ((WeilDivisor.nonneg_iff _).mp hdiff_nn Q) (Nat.cast_nonneg _)
      have hP_mem : P ∈ (D₂ - D₁).support := WeilDivisor.mem_support_iff.mpr (by omega)
      have hle_sum := Finset.single_le_sum hterm_nn hP_mem
      have hprod_pos : 0 < (D₂ - D₁).coeff P * (P.degree : ℤ) := by nlinarith
      exact hprod_pos.trans_le hle_sum
    omega
  exact (sub_eq_zero.mp hdiff0).symm

private structure LocalConstRatio {k F K : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (H : (FractionRing (K ⊗[k] F))ˣ)
    (P : Place k F) where
  tP : F
  nU : ℕ
  nV : ℕ
  cU : Fin nU → K
  aU : Fin nU → P.integers
  cV : Fin nV → K
  aV : Fin nV → P.integers
  htP : P.ord tP = 1
  hv_ne : (∑ j, cV j * algebraMap k K (placeVal hF P (aV j).1)) ≠ 0
  heq : (H : FractionRing (K ⊗[k] F)) *
      tensorRightMap k K F (tP ^ (-(Divisor.principal hFK H).coeff (constPlace hF K hFK P))) *
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ j, cV j ⊗ₜ[k] (aV j).1) =
    algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ i, cU i ⊗ₜ[k] (aU i).1)

private noncomputable def localConstRatio {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) (P : Place k F) : LocalConstRatio hF hFK H P := by
  classical
  have hex : Nonempty (LocalConstRatio hF hFK H P) := by
    obtain ⟨tP, htP, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    have ht0 : tP ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at htP; norm_num at htP
    set m := (Divisor.principal hFK H).coeff (constPlace hF K hFK P)
    have htn : tensorRightMap k K F (tP ^ (-m)) ≠ 0 := fun h0 ↦
      zpow_ne_zero (-m) ht0 ((tensorRightMap k K F).injective (h0.trans (map_zero _).symm))
    have hz_mem : (H : FractionRing (K ⊗[k] F)) * tensorRightMap k K F (tP ^ (-m)) ∈
        (constPlace hF K hFK P).integers := by
      rw [Place.mem_integers_iff_ord_nonneg, (constPlace hF K hFK P).ord_mul H.ne_zero htn,
        constPlace_ord_tensorRightMap, P.ord_zpow, htP, mul_one]
      have hm : m = (constPlace hF K hFK P).ord (H : FractionRing (K ⊗[k] F)) :=
        Divisor.coeff_principal hFK H _
      omega
    obtain ⟨nU, nV, cU, aU, cV, aV, hv_ne, huv⟩ :=
      exists_ratio_evalP_ne_zero_of_mem_integers_constPlace hF K hFK P hz_mem
    exact ⟨⟨tP, nU, nV, cU, aU, cV, aV, htP, hv_ne, huv⟩⟩
  exact Classical.choice hex

private structure LocalGraphRatio {k F K : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) (x : F) (τ : F →ₐ[k] K) where
  nU : ℕ
  nV : ℕ
  cU : Fin nU → K
  fU : Fin nU → F
  cV : Fin nV → K
  fV : Fin nV → F
  hv_ne : evalMap τ (∑ j, cV j ⊗ₜ[k] fV j) ≠ 0
  heq : (H : FractionRing (K ⊗[k] F)) *
      (tensorRightMap k K F x - algebraMap K (FractionRing (K ⊗[k] F)) (τ x)) ^
        (-(Divisor.principal hFK H).coeff (graphPlace hF K hFK τ)) *
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ j, cV j ⊗ₜ[k] fV j) =
    algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ i, cU i ⊗ₜ[k] fU i)

private noncomputable def localGraphRatio {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) {x : F} (hx : Transcendental k x) (τ : F →ₐ[k] K) :
    LocalGraphRatio hF hFK H x τ := by
  classical
  have hex : Nonempty (LocalGraphRatio hF hFK H x τ) := by
    set m := (Divisor.principal hFK H).coeff (graphPlace hF K hFK τ)
    have h1ne : tensorRightMap k K F x - algebraMap K (FractionRing (K ⊗[k] F)) (τ x) ≠ 0 := by
      intro h0
      have := graphPlace_ord_sub_eq_one hF K hFK τ hx
      rw [h0, Place.ord_zero] at this; norm_num at this
    have hz_mem : (H : FractionRing (K ⊗[k] F)) *
        (tensorRightMap k K F x - algebraMap K (FractionRing (K ⊗[k] F)) (τ x)) ^ (-m) ∈
        (graphPlace hF K hFK τ).integers := by
      rw [Place.mem_integers_iff_ord_nonneg,
        (graphPlace hF K hFK τ).ord_mul H.ne_zero (zpow_ne_zero (-m) h1ne),
        (graphPlace hF K hFK τ).ord_zpow, graphPlace_ord_sub_eq_one hF K hFK τ hx, mul_one]
      have hm : m = (graphPlace hF K hFK τ).ord (H : FractionRing (K ⊗[k] F)) :=
        Divisor.coeff_principal hFK H _
      omega
    obtain ⟨uτ, vτ, hvτ, huvτ⟩ :=
      exists_ratio_evalMap_ne_zero_of_mem_integers_graphPlace hF K hFK τ hz_mem
    obtain ⟨nU, cU, fU, huτ⟩ := exists_finset_coeffs_tensor uτ
    obtain ⟨nV, cV, fV, hvτ_eq⟩ := exists_finset_coeffs_tensor vτ
    exact ⟨⟨nU, nV, cU, fU, cV, fV, hvτ_eq ▸ hvτ, huτ ▸ hvτ_eq ▸ huvτ⟩⟩
  exact Classical.choice hex

private theorem exists_global_pole_clearing {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) {x : F} (hx : Transcendental k x)
    (S_const : Finset (Place k F)) (T_graph : Finset (F →ₐ[k] K))
    (hS_cov : ∀ P : Place k F, constPlace hF K hFK P ∈ (Divisor.principal hFK H).support →
      P ∈ S_const)
    (hT_cov : ∀ τ : F →ₐ[k] K, graphPlace hF K hFK τ ∈ (Divisor.principal hFK H).support →
      τ ∈ T_graph) :
    let DH := Divisor.principal hFK H
    let Mx : K ⊗[k] F := ∏ τ ∈ T_graph,
      (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^ (-DH.coeff (graphPlace hF K hFK τ)).toNat
    let M_deg : ℕ := ∑ τ ∈ T_graph, (-DH.coeff (graphPlace hF K hFK τ)).toNat
    let C_H : Divisor k F :=
      ∑ P ∈ S_const, DH.coeff (constPlace hF K hFK P) • WeilDivisor.ofPoint P
    let x_poles : Divisor k F := Divisor.poles hF (Units.mk0 x hx.ne_zero)
    ∃ (nG : ℕ) (aG : Fin nG → K) (gG : Fin nG → F),
      (∀ i, gG i ∈ riemannRochSpace (-C_H + M_deg • x_poles)) ∧
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) Mx * (H : FractionRing (K ⊗[k] F)) =
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ i, aG i ⊗ₜ[k] gG i) := by
  classical
  intro DH Mx M_deg C_H x_poles
  let F_K := FractionRing (K ⊗[k] F)
  have hlin (τ : F →ₐ[k] K) : algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) =
      tensorRightMap k K F x - algebraMap K F_K (τ x) := by
    rw [map_sub, tensorRightMap_apply]; congr 1
  have h1ne (τ : F →ₐ[k] K) : algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ≠ 0 := by
    intro h0; rw [hlin τ] at h0
    have := graphPlace_ord_sub_eq_one hF K hFK τ hx
    rw [h0, Place.ord_zero] at this; norm_num at this
  have hfac (τ : F →ₐ[k] K) (_ : τ ∈ T_graph) : algebraMap (K ⊗[k] F) F_K
      ((1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^ (-DH.coeff (graphPlace hF K hFK τ)).toNat) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (h1ne τ)
  have hMx_ne : algebraMap (K ⊗[k] F) F_K Mx ≠ 0 := by
    dsimp only [Mx]; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr hfac
  have hG_mem : algebraMap (K ⊗[k] F) F_K Mx * (H : F_K) ∈
      riemannRochSpace (constDiv hF K hFK (-C_H + M_deg • x_poles)) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hMx_ne H.ne_zero)]
    intro Q
    rw [Q.ord_mul hMx_ne H.ne_zero]
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨σ, rfl⟩
    · rw [coeff_constDiv_constPlace, WeilDivisor.coeff_add, WeilDivisor.coeff_neg,
        WeilDivisor.coeff_nsmul]
      have hCH_P : C_H.coeff P = DH.coeff (constPlace hF K hFK P) := by
        dsimp only [C_H]; rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
        by_cases hP : P ∈ S_const
        · rw [Finset.sum_eq_single P]
          · change (DH.coeff (constPlace hF K hFK P) • WeilDivisor.ofPoint P).coeff P = _
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
          · intro P' _ hne
            change (DH.coeff (constPlace hF K hFK P') • WeilDivisor.ofPoint P').coeff P = 0
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
          · intro h; exact absurd hP h
        · rw [Finset.sum_eq_zero]
          · symm; by_contra hne
            exact hP (hS_cov P (WeilDivisor.mem_support_iff.mpr hne))
          · intro P' hP'
            change (DH.coeff (constPlace hF K hFK P') • WeilDivisor.ofPoint P').coeff P = 0
            rw [WeilDivisor.coeff_zsmul,
              WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hP (by rw [heq]; exact hP')), mul_zero]
      have hMx_ord : -(M_deg : ℤ) * x_poles.coeff P ≤
          (constPlace hF K hFK P).ord (algebraMap (K ⊗[k] F) F_K Mx) := by
        dsimp only [Mx]; rw [map_prod, (constPlace hF K hFK P).ord_prod T_graph hfac]
        have hsum_deg : -(M_deg : ℤ) * x_poles.coeff P =
            ∑ τ ∈ T_graph,
              ((-DH.coeff (graphPlace hF K hFK τ)).toNat : ℤ) * (-x_poles.coeff P) := by
          dsimp only [M_deg]; rw [Nat.cast_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_deg]
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        rw [map_pow, (constPlace hF K hFK P).ord_pow]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [hlin τ, sub_eq_add_neg]
        have hx_le : -x_poles.coeff P ≤ (constPlace hF K hFK P).ord (tensorRightMap k K F x) := by
          rw [constPlace_ord_tensorRightMap, Divisor.coeff_poles, Units.val_mk0]; omega
        have hc_le : -x_poles.coeff P ≤
            (constPlace hF K hFK P).ord (-(algebraMap K F_K (τ x))) := by
          rw [(constPlace hF K hFK P).ord_neg]
          have hnn : 0 ≤ x_poles.coeff P := by
            rw [Divisor.coeff_poles]; exact le_max_right _ _
          have hc_ord : 0 ≤ (constPlace hF K hFK P).ord (algebraMap K F_K (τ x)) :=
            (constPlace hF K hFK P).mem_integers_iff_ord_nonneg.mp
              ((constPlace hF K hFK P).algebraMap_mem_integers _)
          omega
        exact (le_min hx_le hc_le).trans
          ((constPlace hF K hFK P).min_ord_le_ord_add
            (by rw [← sub_eq_add_neg, ← hlin τ]; exact h1ne τ))
      rw [hCH_P, Divisor.coeff_principal] at *; linarith
    · rw [coeff_constDiv_of_not_range hF K hFK _
        (fun P ↦ (constPlace_ne_graphPlace hF K hFK P σ).symm), neg_zero]
      by_cases hσ : σ ∈ T_graph
      · dsimp only [Mx]; rw [map_prod, (graphPlace hF K hFK σ).ord_prod T_graph hfac]
        have hterm_nn : ∀ τ ∈ T_graph, 0 ≤ (graphPlace hF K hFK σ).ord
            (algebraMap (K ⊗[k] F) F_K
              ((1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^ (-DH.coeff (graphPlace hF K hFK τ)).toNat)) :=
          fun τ _ ↦ (graphPlace hF K hFK σ).mem_integers_iff_ord_nonneg.mp
            (algebraMap_mem_integers_graphPlace hF K hFK σ _)
        have hle := Finset.single_le_sum hterm_nn hσ
        rw [map_pow, (graphPlace hF K hFK σ).ord_pow, hlin σ,
          graphPlace_ord_sub_eq_one hF K hFK σ hx, mul_one, Divisor.coeff_principal] at hle
        omega
      · have hord0 : (graphPlace hF K hFK σ).ord (H : F_K) = 0 := by
          by_contra hne
          exact hσ (hT_cov σ (WeilDivisor.mem_support_iff.mpr (by rwa [Divisor.coeff_principal])))
        have hMx_nn : 0 ≤ (graphPlace hF K hFK σ).ord (algebraMap (K ⊗[k] F) F_K Mx) :=
          (graphPlace hF K hFK σ).mem_integers_iff_ord_nonneg.mp
            (algebraMap_mem_integers_graphPlace hF K hFK σ Mx)
        omega
  rw [riemannRochSpace_constDiv_eq_span hF K hFK] at hG_mem
  exact Submodule.span_induction
    (p := fun w _ ↦ ∃ (nG : ℕ) (aG : Fin nG → K) (gG : Fin nG → F),
      (∀ i, gG i ∈ riemannRochSpace (-C_H + M_deg • x_poles)) ∧
      w = algebraMap (K ⊗[k] F) F_K (∑ i, aG i ⊗ₜ[k] gG i))
    (fun w hw ↦ by
      obtain ⟨g, hg, rfl⟩ := hw
      exact ⟨1, fun _ ↦ 1, fun _ ↦ g, fun _ ↦ hg, by simp [tensorRightMap_apply]; rfl⟩)
    ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
    (fun _ _ _ _ h₁ h₂ ↦ by
      obtain ⟨n₁, a₁, g₁, hg₁, hw₁⟩ := h₁
      obtain ⟨n₂, a₂, g₂, hg₂, hw₂⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append g₁ g₂, fun i ↦
        Fin.addCases (motive := fun j ↦ Fin.append g₁ g₂ j ∈ _)
          (fun j ↦ by simpa [Fin.append_left] using hg₁ j)
          (fun j ↦ by simpa [Fin.append_right] using hg₂ j) i, ?_⟩
      rw [hw₁, hw₂, ← map_add, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right])
    (fun c _ _ hw ↦ by
      obtain ⟨n₁, a₁, g₁, hg₁, heq⟩ := hw
      refine ⟨n₁, fun i ↦ c * a₁ i, g₁, hg₁, ?_⟩
      rw [heq, Algebra.smul_def, IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K, ← map_mul,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.algebraMap_self, RingHom.id_apply, one_mul])
    hG_mem

/-- At a good place `P_L : Place k L`, the `[F : k⟮x⟯]` conjugates of `τ` over `k⟮x⟯` pull back
`P_L` to ALL zeros of `x - placeVal hL P_L (τ x)`, each with multiplicity `1`. -/
private theorem specPrincipal_zeros_x {k F K : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] {x : F} (hx : Transcendental k x)
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L)
    (Tτ : Finset (F →ₐ[k] K)) (a : k)
    (hcard : Tτ.card = Module.finrank k⟮x⟯ F)
    (hmemL : ∀ τ' ∈ Tτ, ∀ f : F, τ' f ∈ L)
    (hfin : ∀ τ' (hτ' : τ' ∈ Tτ),
      FiniteDimensional (algHomToIntermediateField L τ' (hmemL τ' hτ')).fieldRange L)
    (hx_int : ∀ τ' (hτ' : τ' ∈ Tτ), (⟨τ' x, hmemL τ' hτ' x⟩ : L) ∈ P_L.integers)
    (hx_ev : ∀ τ' (hτ' : τ' ∈ Tτ),
      placeVal hF.finite_extension P_L ⟨τ' x, hmemL τ' hτ' x⟩ = a)
    (hinj : ∀ τ₁ (h₁ : τ₁ ∈ Tτ) τ₂ (h₂ : τ₂ ∈ Tτ),
      let _ := hfin τ₁ h₁; let _ := hfin τ₂ h₂
      placePullback (algHomToIntermediateField L τ₁ (hmemL τ₁ h₁)) P_L =
        placePullback (algHomToIntermediateField L τ₂ (hmemL τ₂ h₂)) P_L → τ₁ = τ₂) :
    (∀ τ' (hτ' : τ' ∈ Tτ),
      let _ := hfin τ' hτ'
      (placePullback (algHomToIntermediateField L τ' (hmemL τ' hτ')) P_L).ord
        (x - algebraMap k F a) = 1) ∧
    ∀ P : Place k F, 0 < P.ord (x - algebraMap k F a) →
      ∃ τ' : F →ₐ[k] K, ∃ hτ' : τ' ∈ Tτ,
        let _ := hfin τ' hτ'
        P = placePullback (algHomToIntermediateField L τ' (hmemL τ' hτ')) P_L := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have _ : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  have hfin_rk : Module.finrank (RatFunc k) F = Module.finrank k⟮x⟯ F := by
    have hsub : (IsScalarTower.toAlgHom k (RatFunc k) F).fieldRange = k⟮x⟯ := by
      apply le_antisymm
      · rintro _ ⟨q, rfl⟩
        induction q using RatFunc.induction_on with
        | f p r _ =>
          rw [map_div₀]
          have hpoly (s : Polynomial k) : algebraMap (RatFunc k) F
              (algebraMap (Polynomial k) (RatFunc k) s) ∈ k⟮x⟯ := by
            induction s using Polynomial.induction_on' with
            | add s₁ s₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                Polynomial.C_eq_algebraMap,
                ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
                RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k (RatFunc k) F,
                algebraMap_ratFuncAlgebraOfTranscendental_X]
              exact mul_mem (IntermediateField.algebraMap_mem _ c)
                (pow_mem (IntermediateField.mem_adjoin_simple_self k x) n)
          exact div_mem (hpoly p) (hpoly r)
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨RatFunc.X, algebraMap_ratFuncAlgebraOfTranscendental_X hx⟩
    let eRk : RatFunc k ≃ₐ[k] k⟮x⟯ :=
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k (RatFunc k) F)).trans
        (IntermediateField.equivOfEq hsub)
    exact Algebra.finrank_eq_of_equiv_equiv eRk.toRingEquiv (RingEquiv.refl F)
      (RingHom.ext fun _ ↦ rfl)
  set qa := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hqa_unif : qa.ord (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
    have h1 : RatFunc.X - algebraMap k (RatFunc k) a =
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C a) := by
      rw [map_sub, RatFunc.algebraMap_X, Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]
    rw [h1]
    exact (Place.isUniformizer_iff_ord_eq_one qa).mp
      (Place.isUniformizer_adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
  let fib := (Place.finite_setOf_restrict_eq (k' := k) (F' := F) k (RatFunc k) qa).toFinset
  have hfib_mem : ∀ P : Place k F, P ∈ fib ↔ P.restrict k (RatFunc k) = qa := fun P ↦
    Set.Finite.mem_toFinset _
  have hsub_eq : x - algebraMap k F a =
      algebraMap (RatFunc k) F (RatFunc.X - algebraMap k (RatFunc k) a) := by
    rw [map_sub, algebraMap_ratFuncAlgebraOfTranscendental_X hx,
      ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
  have hzero_iff (P : Place k F) : 0 < P.ord (x - algebraMap k F a) ↔ P ∈ fib := by
    rw [hfib_mem]
    constructor
    · intro hpos
      rw [hsub_eq, Place.ord_algebraMap_restrict k (RatFunc k) P] at hpos
      have _he_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos _ P)
      exact place_ratFunc_eq_adic_X_sub_C_of_ord_pos (P.restrict k (RatFunc k)) a (by nlinarith)
    · intro hres
      rw [hsub_eq, Place.ord_algebraMap_restrict k (RatFunc k) P, hres, hqa_unif, mul_one]
      exact Nat.cast_pos.mpr (Place.ramificationIdx_pos _ P)
  let pOf : {τ' // τ' ∈ Tτ} → Place k F := fun ⟨τ', hτ'⟩ ↦
    let _ := hfin τ' hτ'
    placePullback (algHomToIntermediateField L τ' (hmemL τ' hτ')) P_L
  have hpOf_mem : ∀ u : {τ' // τ' ∈ Tτ}, pOf u ∈ fib := fun ⟨τ', hτ'⟩ ↦ by
    rw [← hzero_iff]
    have := hfin τ' hτ'
    have hsub_ne : x - algebraMap k F a ≠ 0 := fun h0 ↦
      hx (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    have hsub_int : x - algebraMap k F a ∈ (pOf ⟨τ', hτ'⟩).integers :=
      sub_mem ((mem_integers_placePullback_iff _ P_L x).mpr (hx_int τ' hτ'))
        ((pOf ⟨τ', hτ'⟩).algebraMap_mem_integers a)
    refine ord_pos_of_placeVal_eq_zero hF _ hsub_int hsub_ne ?_
    rw [placeVal_sub hF _ ((mem_integers_placePullback_iff _ P_L x).mpr (hx_int τ' hτ'))
      ((pOf ⟨τ', hτ'⟩).algebraMap_mem_integers a),
      placeVal_placePullback hF hL _ P_L (hx_int τ' hτ'), placeVal_algebraMap]
    change placeVal hL P_L ⟨τ' x, hmemL τ' hτ' x⟩ - a = 0
    rw [hx_ev τ' hτ', sub_self]
  have hpOf_inj : Function.Injective pOf := fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ h ↦
    Subtype.ext (hinj τ₁ h₁ τ₂ h₂ h)
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    k (RatFunc k) (IsFunctionField.ratFunc k) qa hfib_mem
  have hsum_e : ∑ P ∈ fib, Place.ramificationIdx (RatFunc k) P = Module.finrank k⟮x⟯ F := by
    rw [← hfin_rk, ← hfund]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [relativeDegree_eq_one_of_isAlgClosed hF P, mul_one]
  have hsub_img : Finset.univ.image pOf ⊆ fib := fun _ h ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h; exact hpOf_mem u
  have hcard_img : (Finset.univ.image pOf).card = Module.finrank k⟮x⟯ F := by
    rw [Finset.card_image_of_injective _ hpOf_inj, Finset.card_univ, Fintype.card_coe, hcard]
  have hcard_ge : fib.card ≤ ∑ P ∈ fib, Place.ramificationIdx (RatFunc k) P := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun P _ ↦ Place.ramificationIdx_pos _ P
  have hcard_le := Finset.card_le_card hsub_img
  have hfib_eq : Finset.univ.image pOf = fib := Finset.eq_of_subset_of_card_le hsub_img (by omega)
  have he_one : ∀ P ∈ fib, Place.ramificationIdx (RatFunc k) P = 1 := by
    intro P hP; by_contra hne
    have hge2 : 2 ≤ Place.ramificationIdx (RatFunc k) P := by
      have := Place.ramificationIdx_pos (RatFunc k) P; omega
    have hlt : fib.card < ∑ P' ∈ fib, Place.ramificationIdx (RatFunc k) P' := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun P' _ ↦ Place.ramificationIdx_pos _ P') ⟨P, hP, hge2⟩
    omega
  refine ⟨fun τ' hτ' ↦ ?_, fun P hPpos ↦ ?_⟩
  · have hP_mem := hpOf_mem ⟨τ', hτ'⟩
    change (pOf ⟨τ', hτ'⟩).ord (x - algebraMap k F a) = 1
    rw [hsub_eq, Place.ord_algebraMap_restrict k (RatFunc k), (hfib_mem _).mp hP_mem,
      he_one _ hP_mem, hqa_unif, Nat.cast_one, one_mul]
  · have hP_mem : P ∈ Finset.univ.image pOf := hfib_eq ▸ (hzero_iff P).mp hPpos
    obtain ⟨⟨τ', hτ'⟩, -, rfl⟩ := Finset.mem_image.mp hP_mem
    exact ⟨τ', hτ', rfl⟩

/-- Case B bound: at `P ∈ S_const`, `(div H)(constPlace P) ≤ P.ord (N_bar / D_bar)`. -/
private theorem specPrincipal_caseB {k F K : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) (L : IntermediateField F K) [FiniteDimensional F L]
    (P_L : Place k L) (P : Place k F) (N_L D_L : P_L.integers ⊗[k] F)
    (hND : (H : FractionRing (K ⊗[k] F)) *
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (embTensorMap L P_L D_L) =
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (embTensorMap L P_L N_L))
    (hN_bar_ne : specTensorMap hF.finite_extension P_L N_L ≠ 0)
    (hD_bar_ne : specTensorMap hF.finite_extension P_L D_L ≠ 0)
    (B : LocalConstRatio hF hFK H P)
    (hcU : ∀ i, ∃ h : B.cU i ∈ L, (⟨B.cU i, h⟩ : L) ∈ P_L.integers)
    (hcV : ∀ j, ∃ h : B.cV j ∈ L, (⟨B.cV j, h⟩ : L) ∈ P_L.integers)
    (hsum_ne : ∃ hmem : (∑ j, B.cV j * algebraMap k K (placeVal hF P (B.aV j).1)) ∈ L,
      placeVal hF.finite_extension P_L ⟨_, hmem⟩ ≠ 0) :
    (Divisor.principal hFK H).coeff (constPlace hF K hFK P) ≤
      P.ord (specTensorMap hF.finite_extension P_L N_L /
        specTensorMap hF.finite_extension P_L D_L) := by
  have hL : IsFunctionField k L := hF.finite_extension
  let F_K := FractionRing (K ⊗[k] F)
  set m := (Divisor.principal hFK H).coeff (constPlace hF K hFK P)
  let U_L : P_L.integers ⊗[k] F := ∑ i, (⟨⟨B.cU i, (hcU i).1⟩, (hcU i).2⟩ : P_L.integers) ⊗ₜ[k]
    (B.aU i).1
  let V_L : P_L.integers ⊗[k] F := ∑ j, (⟨⟨B.cV j, (hcV j).1⟩, (hcV j).2⟩ : P_L.integers) ⊗ₜ[k]
    (B.aV j).1
  have hrel_L : N_L * (1 ⊗ₜ[k] (B.tP ^ (-m))) * V_L = D_L * U_L := by
    apply embTensorMap_injective L P_L; apply IsFractionRing.injective (K ⊗[k] F) F_K
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    have h1 : algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L (1 ⊗ₜ[k] (B.tP ^ (-m)))) =
        tensorRightMap k K F (B.tP ^ (-m)) := by rw [embTensorMap_tmul, tensorRightMap_apply]; rfl
    have h2 : embTensorMap L P_L U_L = ∑ i, B.cU i ⊗ₜ[k] (B.aU i).1 := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    have h3 : embTensorMap L P_L V_L = ∑ j, B.cV j ⊗ₜ[k] (B.aV j).1 := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [h1, h2, h3, ← hND]
    calc (H : F_K) * algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
          tensorRightMap k K F (B.tP ^ (-m)) *
          algebraMap (K ⊗[k] F) F_K (∑ j, B.cV j ⊗ₜ[k] (B.aV j).1)
        = algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
            ((H : F_K) * tensorRightMap k K F (B.tP ^ (-m)) *
              algebraMap (K ⊗[k] F) F_K (∑ j, B.cV j ⊗ₜ[k] (B.aV j).1)) := by ring
      _ = _ := by rw [B.heq]
  have hspec := congrArg (specTensorMap hL P_L) hrel_L
  simp only [map_mul, specTensorMap_tmul, OneMemClass.coe_one, placeVal_one, one_smul] at hspec
  have hU_int : specTensorMap hL P_L U_L ∈ P.integers := by
    rw [map_sum]
    exact sum_mem fun i _ ↦ by
      rw [specTensorMap_tmul, Algebra.smul_def]
      exact mul_mem (P.algebraMap_mem_integers _) (B.aU i).2
  have hV_int : specTensorMap hL P_L V_L ∈ P.integers := by
    rw [map_sum]
    exact sum_mem fun j _ ↦ by
      rw [specTensorMap_tmul, Algebra.smul_def]
      exact mul_mem (P.algebraMap_mem_integers _) (B.aV j).2
  have hV_ev : placeVal hF P (specTensorMap hL P_L V_L) ≠ 0 := by
    obtain ⟨hmem_sum, hne_sum⟩ := hsum_ne
    have heq_ev : placeVal hF P (specTensorMap hL P_L V_L) = placeVal hL P_L ⟨_, hmem_sum⟩ := by
      rw [map_sum, placeVal_sum hF P Finset.univ _ (fun j _ ↦ by
        rw [specTensorMap_tmul, Algebra.smul_def]
        exact mul_mem (P.algebraMap_mem_integers _) (B.aV j).2)]
      have hL_sum : (⟨_, hmem_sum⟩ : L) =
          ∑ j, (⟨B.cV j, (hcV j).1⟩ : L) * algebraMap k L (placeVal hF P (B.aV j).1) :=
        Subtype.ext (by simp [IsScalarTower.algebraMap_apply k L K])
      rw [hL_sum, placeVal_sum hL P_L Finset.univ _ (fun j _ ↦
        mul_mem (hcV j).2 (P_L.algebraMap_mem_integers _))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [specTensorMap_tmul, Algebra.smul_def,
        placeVal_mul hF P (P.algebraMap_mem_integers _) (B.aV j).2, placeVal_algebraMap,
        placeVal_mul hL P_L (hcV j).2 (P_L.algebraMap_mem_integers _), placeVal_algebraMap]
    rw [heq_ev]; exact hne_sum
  have hV_ne : specTensorMap hL P_L V_L ≠ 0 := fun h0 ↦ hV_ev (by rw [h0, placeVal_zero])
  have hV_ord : P.ord (specTensorMap hL P_L V_L) = 0 := by
    have hnn := P.mem_integers_iff_ord_nonneg.mp hV_int
    by_contra hne
    exact hV_ev (placeVal_eq_zero_of_ord_pos hF P hV_int (by omega))
  have ht0 : B.tP ≠ 0 := by
    have htP := B.htP; intro h0; rw [h0, Place.ord_zero] at htP; norm_num at htP
  have hdiv_eq : (specTensorMap hL P_L N_L / specTensorMap hL P_L D_L) * B.tP ^ (-m) =
      specTensorMap hL P_L U_L / specTensorMap hL P_L V_L := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hD_bar_ne hV_ne]; exact hspec.trans (mul_comm _ _)
  have hdiv_int : (specTensorMap hL P_L N_L / specTensorMap hL P_L D_L) * B.tP ^ (-m) ∈
      P.integers := by
    rw [hdiv_eq, div_eq_mul_inv]
    exact mul_mem hU_int (P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hV_ord]; simp))
  have hnn := P.mem_integers_iff_ord_nonneg.mp hdiv_int
  rw [P.ord_mul (div_ne_zero hN_bar_ne hD_bar_ne) (zpow_ne_zero (-m) ht0), P.ord_zpow, B.htP,
    mul_one] at hnn
  omega

/-- Case C bound: at `P = placePullback τ0_L P_L`,
`(div H)(graphPlace τ0) ≤ P.ord (N_bar / D_bar)`. -/
private theorem specPrincipal_caseC {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) {x : F} (hx : Transcendental k x)
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L)
    (τ0 : F →ₐ[k] K) (hτ0_L : ∀ f : F, τ0 f ∈ L)
    [FiniteDimensional (algHomToIntermediateField L τ0 hτ0_L).fieldRange L]
    (N_L D_L : P_L.integers ⊗[k] F)
    (hND : (H : FractionRing (K ⊗[k] F)) *
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (embTensorMap L P_L D_L) =
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (embTensorMap L P_L N_L))
    (hN_bar_ne : specTensorMap hF.finite_extension P_L N_L ≠ 0)
    (hD_bar_ne : specTensorMap hF.finite_extension P_L D_L ≠ 0)
    (hx0_int : (⟨τ0 x, hτ0_L x⟩ : L) ∈ P_L.integers)
    (hord_x0 : (placePullback (algHomToIntermediateField L τ0 hτ0_L) P_L).ord
      (x - algebraMap k F (placeVal hF.finite_extension P_L ⟨τ0 x, hτ0_L x⟩)) = 1)
    (C : LocalGraphRatio hF hFK H x τ0)
    (hcU : ∀ i, ∃ h : C.cU i ∈ L, (⟨C.cU i, h⟩ : L) ∈ P_L.integers)
    (hcV : ∀ j, ∃ h : C.cV j ∈ L, (⟨C.cV j, h⟩ : L) ∈ P_L.integers)
    (hfU_int : ∀ i, (⟨τ0 (C.fU i), hτ0_L (C.fU i)⟩ : L) ∈ P_L.integers)
    (hfV_int : ∀ j, (⟨τ0 (C.fV j), hτ0_L (C.fV j)⟩ : L) ∈ P_L.integers)
    (hV_unit : ∃ hmem : evalMap τ0 (∑ j, C.cV j ⊗ₜ[k] C.fV j) ∈ L,
      placeVal hF.finite_extension P_L ⟨_, hmem⟩ ≠ 0) :
    (Divisor.principal hFK H).coeff (graphPlace hF K hFK τ0) ≤
      (placePullback (algHomToIntermediateField L τ0 hτ0_L) P_L).ord
        (specTensorMap hF.finite_extension P_L N_L /
          specTensorMap hF.finite_extension P_L D_L) := by
  have hL : IsFunctionField k L := hF.finite_extension
  let F_K := FractionRing (K ⊗[k] F)
  let τ0_L := algHomToIntermediateField L τ0 hτ0_L
  let P := placePullback τ0_L P_L
  set m := (Divisor.principal hFK H).coeff (graphPlace hF K hFK τ0)
  set a0 := placeVal hL P_L ⟨τ0 x, hτ0_L x⟩
  let N_bar := specTensorMap hL P_L N_L
  let D_bar := specTensorMap hL P_L D_L
  let U_L : P_L.integers ⊗[k] F := ∑ i, (⟨⟨C.cU i, (hcU i).1⟩, (hcU i).2⟩ : P_L.integers) ⊗ₜ[k]
    C.fU i
  let V_L : P_L.integers ⊗[k] F := ∑ j, (⟨⟨C.cV j, (hcV j).1⟩, (hcV j).2⟩ : P_L.integers) ⊗ₜ[k]
    C.fV j
  let lin_L : P_L.integers ⊗[k] F := 1 ⊗ₜ[k] x - (⟨⟨τ0 x, hτ0_L x⟩, hx0_int⟩ : P_L.integers) ⊗ₜ[k] 1
  have hlin_spec : specTensorMap hL P_L lin_L = x - algebraMap k F a0 := by
    dsimp only [lin_L]; rw [map_sub, specTensorMap_tmul, specTensorMap_tmul, OneMemClass.coe_one,
      placeVal_one, one_smul, Algebra.smul_def, mul_one]
  have hlin_emb : algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L lin_L) =
      tensorRightMap k K F x - algebraMap K F_K (τ0 x) := by
    dsimp only [lin_L]; rw [map_sub, map_sub]; congr 1
    · rw [embTensorMap_tmul, tensorRightMap_apply]; rfl
    · simp only [embTensorMap_tmul]
      exact (IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K (τ0 x)).symm
  have hU_emb : embTensorMap L P_L U_L = ∑ i, C.cU i ⊗ₜ[k] C.fU i := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hV_emb : embTensorMap L P_L V_L = ∑ j, C.cV j ⊗ₜ[k] C.fV j := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hx0_ne : x - algebraMap k F a0 ≠ 0 := fun h0 ↦ by
    rw [h0, Place.ord_zero] at hord_x0; norm_num at hord_x0
  have hspec_eq : (N_bar / D_bar) * (x - algebraMap k F a0) ^ (-m) *
      specTensorMap hL P_L V_L = specTensorMap hL P_L U_L := by
    by_cases hm : 0 ≤ m
    · have hrel_L : N_L * V_L = D_L * lin_L ^ m.toNat * U_L := by
        apply embTensorMap_injective L P_L; apply IsFractionRing.injective (K ⊗[k] F) F_K
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
          hlin_emb, hU_emb, hV_emb, ← hND]
        have hpow : (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ m.toNat *
            (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ (-m) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by
            intro h0; have := graphPlace_ord_sub_eq_one hF K hFK τ0 hx
            rw [h0, Place.ord_zero] at this; norm_num at this),
            Int.toNat_of_nonneg hm, add_neg_cancel, zpow_zero]
        calc (H : F_K) * algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
              algebraMap (K ⊗[k] F) F_K (∑ j, C.cV j ⊗ₜ[k] C.fV j)
            = algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
                ((tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ m.toNat *
                  (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ (-m)) *
                ((H : F_K) * algebraMap (K ⊗[k] F) F_K (∑ j, C.cV j ⊗ₜ[k] C.fV j)) := by
              rw [hpow, mul_one]; ring
          _ = algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
                (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ m.toNat *
                ((H : F_K) * (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ (-m) *
                  algebraMap (K ⊗[k] F) F_K (∑ j, C.cV j ⊗ₜ[k] C.fV j)) := by ring
          _ = _ := by rw [C.heq]
      have hs := congrArg (specTensorMap hL P_L) hrel_L
      simp only [map_mul, map_pow, hlin_spec] at hs
      have hpow' : (x - algebraMap k F a0) ^ m.toNat * (x - algebraMap k F a0) ^ (-m) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hx0_ne, Int.toNat_of_nonneg hm, add_neg_cancel, zpow_zero]
      calc (N_bar / D_bar) * (x - algebraMap k F a0) ^ (-m) * specTensorMap hL P_L V_L
          = (N_bar * specTensorMap hL P_L V_L) * (x - algebraMap k F a0) ^ (-m) / D_bar := by ring
        _ = (D_bar * (x - algebraMap k F a0) ^ m.toNat * specTensorMap hL P_L U_L) *
              (x - algebraMap k F a0) ^ (-m) / D_bar := by rw [hs]
        _ = D_bar / D_bar * ((x - algebraMap k F a0) ^ m.toNat * (x - algebraMap k F a0) ^ (-m)) *
              specTensorMap hL P_L U_L := by ring
        _ = specTensorMap hL P_L U_L := by rw [div_self hD_bar_ne, hpow', one_mul, one_mul]
    · have hrel_L : N_L * lin_L ^ (-m).toNat * V_L = D_L * U_L := by
        apply embTensorMap_injective L P_L; apply IsFractionRing.injective (K ⊗[k] F) F_K
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
          hlin_emb, hU_emb, hV_emb, ← hND, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        calc (H : F_K) * algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
              (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ (-m) *
              algebraMap (K ⊗[k] F) F_K (∑ j, C.cV j ⊗ₜ[k] C.fV j)
            = algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
                ((H : F_K) * (tensorRightMap k K F x - algebraMap K F_K (τ0 x)) ^ (-m) *
                  algebraMap (K ⊗[k] F) F_K (∑ j, C.cV j ⊗ₜ[k] C.fV j)) := by ring
          _ = _ := by rw [C.heq]
      have hs := congrArg (specTensorMap hL P_L) hrel_L
      simp only [map_mul, map_pow, hlin_spec] at hs
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at hs
      calc (N_bar / D_bar) * (x - algebraMap k F a0) ^ (-m) * specTensorMap hL P_L V_L
          = (N_bar * (x - algebraMap k F a0) ^ (-m) * specTensorMap hL P_L V_L) / D_bar := by ring
        _ = (D_bar * specTensorMap hL P_L U_L) / D_bar := by rw [hs]
        _ = specTensorMap hL P_L U_L := mul_div_cancel_left₀ _ hD_bar_ne
  have hU_int : specTensorMap hL P_L U_L ∈ P.integers := by
    rw [map_sum]
    exact sum_mem fun i _ ↦ by
      rw [specTensorMap_tmul, Algebra.smul_def]
      exact mul_mem (P.algebraMap_mem_integers _)
        ((mem_integers_placePullback_iff τ0_L P_L (C.fU i)).mpr (hfU_int i))
  have hV_int : specTensorMap hL P_L V_L ∈ P.integers := by
    rw [map_sum]
    exact sum_mem fun j _ ↦ by
      rw [specTensorMap_tmul, Algebra.smul_def]
      exact mul_mem (P.algebraMap_mem_integers _)
        ((mem_integers_placePullback_iff τ0_L P_L (C.fV j)).mpr (hfV_int j))
  have hV_ev : placeVal hF P (specTensorMap hL P_L V_L) ≠ 0 := by
    obtain ⟨hmemV, hneV⟩ := hV_unit
    have heq_ev : placeVal hF P (specTensorMap hL P_L V_L) = placeVal hL P_L ⟨_, hmemV⟩ := by
      rw [map_sum, placeVal_sum hF P Finset.univ _ (fun j _ ↦ by
        rw [specTensorMap_tmul, Algebra.smul_def]
        exact mul_mem (P.algebraMap_mem_integers _)
          ((mem_integers_placePullback_iff τ0_L P_L (C.fV j)).mpr (hfV_int j)))]
      have hL_sum : (⟨_, hmemV⟩ : L) =
          ∑ j, (⟨C.cV j, (hcV j).1⟩ : L) * ⟨τ0 (C.fV j), hτ0_L (C.fV j)⟩ :=
        Subtype.ext (by simp [map_sum])
      rw [hL_sum, placeVal_sum hL P_L Finset.univ _ (fun j _ ↦ mul_mem (hcV j).2 (hfV_int j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [specTensorMap_tmul, Algebra.smul_def,
        placeVal_mul hF P (P.algebraMap_mem_integers _)
          ((mem_integers_placePullback_iff τ0_L P_L (C.fV j)).mpr (hfV_int j)),
        placeVal_algebraMap, placeVal_placePullback hF hL τ0_L P_L (hfV_int j),
        placeVal_mul hL P_L (hcV j).2 (hfV_int j)]; rfl
    rw [heq_ev]; exact hneV
  have hV_ne : specTensorMap hL P_L V_L ≠ 0 := fun h0 ↦ hV_ev (by rw [h0, placeVal_zero])
  have hV_ord : P.ord (specTensorMap hL P_L V_L) = 0 := by
    have hnn := P.mem_integers_iff_ord_nonneg.mp hV_int
    by_contra hne
    exact hV_ev (placeVal_eq_zero_of_ord_pos hF P hV_int (by omega))
  have hdiv_int : (N_bar / D_bar) * (x - algebraMap k F a0) ^ (-m) ∈ P.integers := by
    rw [eq_div_of_mul_eq hV_ne hspec_eq, div_eq_mul_inv]
    exact mul_mem hU_int (P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hV_ord]; simp))
  have hnn := P.mem_integers_iff_ord_nonneg.mp hdiv_int
  rw [P.ord_mul (div_ne_zero hN_bar_ne hD_bar_ne) (zpow_ne_zero (-m) hx0_ne), P.ord_zpow, hord_x0,
    mul_one] at hnn
  exact Int.le_of_sub_nonneg (by simpa [sub_eq_add_neg] using hnn)

/-- Case A bound: at any `P` outside `S_const` and outside the pullback graph locus,
`0 ≤ P.ord (N_bar / D_bar)`. -/
private theorem specPrincipal_caseA {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) {x : F} (hx : Transcendental k x)
    (S_const : Finset (Place k F)) (T_graph : Finset (F →ₐ[k] K))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P : Place k F)
    (hP_notS : P ∉ S_const) (hx_ord0 : P.ord x = 0)
    (N_L D_L : P_L.integers ⊗[k] F)
    (hND : (H : FractionRing (K ⊗[k] F)) *
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (embTensorMap L P_L D_L) =
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (embTensorMap L P_L N_L))
    (hD_bar_ne : specTensorMap hF.finite_extension P_L D_L ≠ 0)
    {nG : ℕ} {aG : Fin nG → K} {gG : Fin nG → F}
    (hgG : ∀ i, gG i ∈ riemannRochSpace
      (-(∑ P' ∈ S_const, (Divisor.principal hFK H).coeff (constPlace hF K hFK P') •
          WeilDivisor.ofPoint P') +
        (∑ τ ∈ T_graph, (-(Divisor.principal hFK H).coeff (graphPlace hF K hFK τ)).toNat) •
          Divisor.poles hF (Units.mk0 x hx.ne_zero)))
    (hG_eq : algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F))
        (∏ τ ∈ T_graph, (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^
          (-(Divisor.principal hFK H).coeff (graphPlace hF K hFK τ)).toNat) *
        (H : FractionRing (K ⊗[k] F)) =
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (∑ i, aG i ⊗ₜ[k] gG i))
    (haG_int : ∀ i, ∃ h : aG i ∈ L, (⟨aG i, h⟩ : L) ∈ P_L.integers)
    (hτx_int : ∀ τ ∈ T_graph, ∃ h : τ x ∈ L, (⟨τ x, h⟩ : L) ∈ P_L.integers)
    (hP_not_zero : ∀ τ (hτ : τ ∈ T_graph),
      P.ord (x - algebraMap k F (placeVal hF.finite_extension P_L ⟨τ x, (hτx_int τ hτ).1⟩)) = 0) :
    0 ≤ P.ord (specTensorMap hF.finite_extension P_L N_L /
      specTensorMap hF.finite_extension P_L D_L) := by
  have hL : IsFunctionField k L := hF.finite_extension
  let F_K := FractionRing (K ⊗[k] F)
  let DH := Divisor.principal hFK H
  let C_H : Divisor k F :=
    ∑ P' ∈ S_const, DH.coeff (constPlace hF K hFK P') • WeilDivisor.ofPoint P'
  let M_deg : ℕ := ∑ τ ∈ T_graph, (-DH.coeff (graphPlace hF K hFK τ)).toNat
  let x_poles : Divisor k F := Divisor.poles hF (Units.mk0 x hx.ne_zero)
  let Mx_L : P_L.integers ⊗[k] F := ∏ τ ∈ T_graph.attach,
    (1 ⊗ₜ[k] x - (⟨⟨τ.1 x, (hτx_int τ.1 τ.2).1⟩, (hτx_int τ.1 τ.2).2⟩ : P_L.integers) ⊗ₜ[k] 1) ^
      (-DH.coeff (graphPlace hF K hFK τ.1)).toNat
  let G_L : P_L.integers ⊗[k] F := ∑ i,
    (⟨⟨aG i, (haG_int i).1⟩, (haG_int i).2⟩ : P_L.integers) ⊗ₜ[k] gG i
  have hrel_G : Mx_L * N_L = D_L * G_L := by
    apply embTensorMap_injective L P_L; apply IsFractionRing.injective (K ⊗[k] F) F_K
    rw [map_mul, map_mul, map_mul, map_mul]
    have hMx_emb : embTensorMap L P_L Mx_L = ∏ τ ∈ T_graph,
        (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^ (-DH.coeff (graphPlace hF K hFK τ)).toNat := by
      dsimp only [Mx_L]; rw [map_prod, ← Finset.prod_attach T_graph]
      exact Finset.prod_congr rfl fun τ _ ↦ by rw [map_pow, map_sub]; simp
    have hG_emb : embTensorMap L P_L G_L = ∑ i, aG i ⊗ₜ[k] gG i := by
      dsimp only [G_L]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hMx_emb, hG_emb, ← hND]
    calc algebraMap (K ⊗[k] F) F_K (∏ τ ∈ T_graph, (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^
            (-DH.coeff (graphPlace hF K hFK τ)).toNat) *
          ((H : F_K) * algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L))
        = algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) *
            (algebraMap (K ⊗[k] F) F_K (∏ τ ∈ T_graph, (1 ⊗ₜ[k] x - τ x ⊗ₜ[k] 1) ^
              (-DH.coeff (graphPlace hF K hFK τ)).toNat) * (H : F_K)) := by ring
      _ = _ := by rw [hG_eq]
  have hs := congrArg (specTensorMap hL P_L) hrel_G
  rw [map_mul, map_mul] at hs
  have hG_bar_mem : specTensorMap hL P_L G_L ∈ riemannRochSpace (-C_H + M_deg • x_poles) := by
    dsimp only [G_L]; rw [map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [specTensorMap_tmul]; exact Submodule.smul_mem _ _ (hgG i)
  have hG_bar_int : specTensorMap hL P_L G_L ∈ P.integers := by
    rcases eq_or_ne (specTensorMap hL P_L G_L) 0 with h0 | hne
    · rw [h0]; exact P.integers.zero_mem
    · have hord := (mem_riemannRochSpace_iff_neg_le_ord hne).mp hG_bar_mem P
      have hCH0 : C_H.coeff P = 0 := by
        dsimp only [C_H]; rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun P' hP' ↦ by
          change (DH.coeff (constPlace hF K hFK P') • WeilDivisor.ofPoint P').coeff P = 0
          rw [WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hP_notS (by rw [heq]; exact hP')), mul_zero]
      have hxp0 : x_poles.coeff P = 0 := by
        rw [Divisor.coeff_poles, Units.val_mk0, hx_ord0]; simp
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul,
        hCH0, hxp0] at hord
      exact P.mem_integers_iff_ord_nonneg.mpr (by simpa using hord)
  have hfac_ne : ∀ τ ∈ T_graph.attach, specTensorMap hL P_L
      ((1 ⊗ₜ[k] x - (⟨⟨τ.1 x, (hτx_int τ.1 τ.2).1⟩, (hτx_int τ.1 τ.2).2⟩ : P_L.integers) ⊗ₜ[k] 1) ^
        (-DH.coeff (graphPlace hF K hFK τ.1)).toNat) ≠ 0 := fun τ _ ↦ by
    rw [map_pow, map_sub, specTensorMap_tmul, specTensorMap_tmul, OneMemClass.coe_one,
      placeVal_one, one_smul, Algebra.smul_def, mul_one]
    exact pow_ne_zero _ (fun h0 ↦ hx (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap _))
  have hMx_ne : specTensorMap hL P_L Mx_L ≠ 0 := by
    dsimp only [Mx_L]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hfac_ne
  have hMx_ord : P.ord (specTensorMap hL P_L Mx_L) = 0 := by
    dsimp only [Mx_L]; rw [map_prod, P.ord_prod T_graph.attach hfac_ne]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [map_pow, map_sub, specTensorMap_tmul, specTensorMap_tmul, OneMemClass.coe_one,
      placeVal_one, one_smul, Algebra.smul_def, mul_one, P.ord_pow, hP_not_zero τ.1 τ.2, mul_zero]
  have hH_bar_eq : specTensorMap hL P_L N_L / specTensorMap hL P_L D_L =
      specTensorMap hL P_L G_L / specTensorMap hL P_L Mx_L := by
    rw [div_eq_div_iff hD_bar_ne hMx_ne]
    calc specTensorMap hL P_L N_L * specTensorMap hL P_L Mx_L
        = specTensorMap hL P_L Mx_L * specTensorMap hL P_L N_L := mul_comm _ _
      _ = specTensorMap hL P_L D_L * specTensorMap hL P_L G_L := hs
      _ = specTensorMap hL P_L G_L * specTensorMap hL P_L D_L := mul_comm _ _
  have hH_bar_int : specTensorMap hL P_L N_L / specTensorMap hL P_L D_L ∈ P.integers := by
    rw [hH_bar_eq, div_eq_mul_inv]
    exact mul_mem hG_bar_int (P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hMx_ord]; simp))
  exact P.mem_integers_iff_ord_nonneg.mp hH_bar_int

private theorem exists_finset_algHom_eq_at {k F K : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    {x : F} (hx : Transcendental k x) (τ : F →ₐ[k] K) :
    ∃ Tτ : Finset (F →ₐ[k] K),
      Tτ.card = Module.finrank k⟮x⟯ F ∧ ∀ τ' : F →ₐ[k] K, τ' ∈ Tτ ↔ τ' x = τ x := by
  classical
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮x⟯).injective
  let _ : Algebra k⟮x⟯ K :=
    (τ.comp (IsScalarTower.toAlgHom k k⟮x⟯ F)).toRingHom.toAlgebra
  have _ : IsScalarTower k k⟮x⟯ K :=
    { smul_assoc := fun r s z ↦ by
        change τ ((r • s).1) * z = r • (τ s.1 * z)
        rw [show (r • s).1 = r • s.1 from rfl, map_smul, smul_mul_assoc] }
  let Tτ := Finset.univ.image (fun σ : F →ₐ[k⟮x⟯] K ↦ σ.restrictScalars k)
  refine ⟨Tτ, ?_, fun τ' ↦ ?_⟩
  · have hinj : Function.Injective (fun σ : F →ₐ[k⟮x⟯] K ↦ σ.restrictScalars k) :=
      fun _ _ h ↦ AlgHom.ext fun f ↦ congrArg (fun g : F →ₐ[k] K ↦ g f) h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact AlgHom.card k⟮x⟯ F K
  · simp only [Tτ, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      change σ (algebraMap k⟮x⟯ F ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩) = τ x
      rw [σ.commutes]; rfl
    · intro hEq
      have hcomm : ∀ a : k⟮x⟯, τ' a.1 = τ a.1 := fun ⟨a, ha⟩ ↦ by
        let Eeq : IntermediateField k F :=
          { carrier := {w : F | τ' w = τ w}
            add_mem' := fun {u v} h₁ h₂ ↦ by
              change τ' (u + v) = τ (u + v); rw [map_add, map_add, h₁, h₂]
            zero_mem' := by change τ' 0 = τ 0; simp
            mul_mem' := fun {u v} h₁ h₂ ↦ by
              change τ' (u * v) = τ (u * v); rw [map_mul, map_mul, h₁, h₂]
            one_mem' := by change τ' 1 = τ 1; simp
            inv_mem' := fun {u} h₁ ↦ by change τ' u⁻¹ = τ u⁻¹; rw [map_inv₀, map_inv₀, h₁]
            algebraMap_mem' := fun c ↦ by
              change τ' (algebraMap k F c) = τ (algebraMap k F c); simp }
        exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hEq) :
          k⟮x⟯ ≤ Eeq) ha
      exact ⟨{ __ := τ', commutes' := hcomm }, rfl⟩

end Helpers

/-! ### 3. Main Theorem: Cofinite Specialization of Principal Divisors -/

/-- **Cofinite Specialization of Principal Divisors**: for any `H ∈ (FractionRing (K ⊗[k] F))ˣ`
over an algebraically closed extension `K / F`, there exists a finite set `S : Finset K` such that
for every finite intermediate field `L : IntermediateField F K` containing `S`:
1. every graph place in `(Divisor.principal hFK H).support` factors through `L`;
2. for cofinitely many places `P_L : Place k L`,
   `specDiv hF hFK L P_L P_base (Divisor.principal hFK H)` is a principal divisor of `F / k`. -/
theorem exists_finset_cofinite_spec_principal {k F K : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    [Field K] [IsAlgClosed K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (H : (FractionRing (K ⊗[k] F))ˣ) (P_base : Place k F) :
    ∃ S : Finset K,
      (∀ (L : IntermediateField F K), (S : Set K) ⊆ L →
        ∀ τ : F →ₐ[k] K, graphPlace hF K hFK τ ∈ (Divisor.principal hFK H).support →
          ∀ f : F, τ f ∈ L) ∧
      ∀ (L : IntermediateField F K) [FiniteDimensional F L], (S : Set K) ⊆ L →
        ∀ᶠ P_L : Place k L in Filter.cofinite,
          ∃ H_bar : Fˣ,
            Divisor.principal hF H_bar =
              specDiv hF hFK L P_L P_base (Divisor.principal hFK H) := by
  classical
  let F_K := FractionRing (K ⊗[k] F)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮x⟯).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element k⟮x⟯ F
  have hxy_gen (L : IntermediateField F K) (τ : F →ₐ[k] K) (hxL : τ x ∈ L) (hyL : τ y ∈ L) :
      ∀ f : F, τ f ∈ L := by
    let Esub : IntermediateField k F :=
      { carrier := {a : F | τ a ∈ L}
        add_mem' := fun {a b} ha hb ↦ by
          change τ (a + b) ∈ L; rw [map_add]; exact L.add_mem ha hb
        zero_mem' := by change τ 0 ∈ L; rw [map_zero]; exact L.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by
          change τ (a * b) ∈ L; rw [map_mul]; exact L.mul_mem ha hb
        one_mem' := by change τ 1 ∈ L; rw [map_one]; exact L.one_mem
        inv_mem' := fun {a} ha ↦ by change τ a⁻¹ ∈ L; rw [map_inv₀]; exact L.inv_mem ha
        algebraMap_mem' := fun c ↦ by
          change τ (algebraMap k F c) ∈ L
          rw [τ.commutes, IsScalarTower.algebraMap_apply k F K]; exact L.algebraMap_mem _ }
    have hle : IntermediateField.adjoin k ({x, y} : Set F) ≤ Esub :=
      IntermediateField.adjoin_le_iff.mpr (by rintro a (rfl | rfl) <;> assumption)
    have htop := adjoin_pair_eq_top_of_primitive hy
    exact fun f ↦ hle (htop ▸ trivial)
  obtain ⟨⟨N, D_sub⟩, hND⟩ := IsLocalization.surj (nonZeroDivisors (K ⊗[k] F)) (H : F_K)
  let D : K ⊗[k] F := D_sub.1
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero D_sub.2
  have hN0 : N ≠ 0 := fun h0 ↦ H.ne_zero (by
    have h1 := hND; rw [h0, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[k] F) F_K)).mpr hD0))
  obtain ⟨nN, cN, fN, hfN_ind, hN_eq⟩ := exists_finset_coeffs_tensor_indep N
  obtain ⟨nD, cD, fD, hfD_ind, hD_eq⟩ := exists_finset_coeffs_tensor_indep D
  let DH := Divisor.principal hFK H
  let S_const : Finset (Place k F) :=
    (DH.support.biUnion fun Q ↦
      if h : ∃ P : Place k F, Q = constPlace hF K hFK P then {h.choose} else ∅) ∪
      (Divisor.principal hF (Units.mk0 x hx.ne_zero)).support
  let T_graph : Finset (F →ₐ[k] K) :=
    DH.support.biUnion fun Q ↦
      if h : ∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ then {h.choose} else ∅
  have hS_cov : ∀ P : Place k F, constPlace hF K hFK P ∈ DH.support → P ∈ S_const := fun P hP ↦ by
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨constPlace hF K hFK P, hP, ?_⟩)
    split_ifs with h
    · rw [Finset.mem_singleton]; exact constPlace_injective hF K hFK h.choose_spec
    · exact absurd ⟨P, rfl⟩ h
  have hT_cov : ∀ τ : F →ₐ[k] K, graphPlace hF K hFK τ ∈ DH.support → τ ∈ T_graph := fun τ hτ ↦ by
    refine Finset.mem_biUnion.mpr ⟨graphPlace hF K hFK τ, hτ, ?_⟩
    split_ifs with h
    · rw [Finset.mem_singleton]; exact graphPlace_injective hF K hFK h.choose_spec
    · exact absurd ⟨τ, rfl⟩ h
  have hex_conj (τ : F →ₐ[k] K) : ∃ Tτ : Finset (F →ₐ[k] K),
      Tτ.card = Module.finrank k⟮x⟯ F ∧ ∀ τ' : F →ₐ[k] K, τ' ∈ Tτ ↔ τ' x = τ x :=
    exists_finset_algHom_eq_at hF hx τ
  let T_all : Finset (F →ₐ[k] K) := T_graph.biUnion fun τ ↦ (hex_conj τ).choose
  obtain ⟨nG, aG, gG, hgG, hG_eq⟩ :=
    exists_global_pole_clearing hF hFK H hx S_const T_graph hS_cov hT_cov
  let B_loc : ∀ P : Place k F, LocalConstRatio hF hFK H P := localConstRatio hF hFK H
  let C_loc : ∀ τ : F →ₐ[k] K, LocalGraphRatio hF hFK H x τ := localGraphRatio hF hFK H hx
  let S0 : Finset K :=
    (Finset.univ.image cN) ∪ (Finset.univ.image cD) ∪ (Finset.univ.image aG)
  let S1 : Finset K := T_all.biUnion fun τ ↦ {τ x, τ y}
  let S2 : Finset K := S_const.biUnion fun P ↦
    (Finset.univ.image (B_loc P).cU) ∪ (Finset.univ.image (B_loc P).cV)
  let S3 : Finset K := T_all.biUnion fun τ ↦
    (Finset.univ.image (C_loc τ).cU) ∪ (Finset.univ.image (C_loc τ).cV)
  let S : Finset K := S0 ∪ S1 ∪ S2 ∪ S3
  have hcN_S (i : Fin nN) : cN i ∈ S := Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_image_of_mem cN (Finset.mem_univ i)
  have hcD_S (i : Fin nD) : cD i ∈ S := Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_image_of_mem cD (Finset.mem_univ i)
  have haG_S (i : Fin nG) : aG i ∈ S := Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_image_of_mem aG (Finset.mem_univ i)
  have hτx_S {τ} (hτ : τ ∈ T_all) : τ x ∈ S := Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨τ, hτ, by simp⟩
  have hτy_S {τ} (hτ : τ ∈ T_all) : τ y ∈ S := Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨τ, hτ, by simp⟩
  have hBU_S {P} (hP : P ∈ S_const) (i) : (B_loc P).cU i ∈ S := Finset.mem_union_left _ <|
    Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_union_left _ <|
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hBV_S {P} (hP : P ∈ S_const) (j) : (B_loc P).cV j ∈ S := Finset.mem_union_left _ <|
    Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_union_right _ <|
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hCU_S {τ} (hτ : τ ∈ T_all) (i) : (C_loc τ).cU i ∈ S := Finset.mem_union_right _ <|
    Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_union_left _ <|
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hCV_S {τ} (hτ : τ ∈ T_all) (j) : (C_loc τ).cV j ∈ S := Finset.mem_union_right _ <|
    Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_union_right _ <|
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hT_sub : T_graph ⊆ T_all := fun τ hτ ↦
    Finset.mem_biUnion.mpr ⟨τ, hτ, ((hex_conj τ).choose_spec.2 τ).mpr rfl⟩
  refine ⟨S, fun L hSL τ hτ_supp ↦
    hxy_gen L τ (hSL (Finset.mem_coe.mpr (hτx_S (hT_sub (hT_cov τ hτ_supp)))))
      (hSL (Finset.mem_coe.mpr (hτy_S (hT_sub (hT_cov τ hτ_supp))))),
    fun L _ hSL ↦ ?_⟩
  have hL : IsFunctionField k L := hF.finite_extension
  have hmemL : ∀ c ∈ S, c ∈ L := fun c hc ↦ hSL (Finset.mem_coe.mpr hc)
  have hτ_memL (τ : F →ₐ[k] K) (hτ : τ ∈ T_all) : ∀ f : F, τ f ∈ L :=
    hxy_gen L τ (hmemL _ (hτx_S hτ)) (hmemL _ (hτy_S hτ))
  have hfin_τL (τ : F →ₐ[k] K) (hτ : τ ∈ T_all) :
      FiniteDimensional (algHomToIntermediateField L τ (hτ_memL τ hτ)).fieldRange L :=
    finiteDimensional_fieldRange_of_transcendental hL
      (algHomToIntermediateField L τ (hτ_memL τ hτ)) hx
  have hfin_pole (a : L) : ∀ᶠ P_L : Place k L in Filter.cofinite, a ∈ P_L.integers := by
    rw [Filter.eventually_cofinite]
    refine (Place.finite_setOf_ord_ne_zero hL a).subset fun P_L h ↦ ?_
    change P_L.ord a ≠ 0; intro h0; exact h (P_L.mem_integers_iff_ord_nonneg.mpr (by omega))
  have hfin_unit (a : L) (ha : a ≠ 0) :
      ∀ᶠ P_L : Place k L in Filter.cofinite, a ∈ P_L.integers ∧ placeVal hL P_L a ≠ 0 := by
    rw [Filter.eventually_cofinite]
    refine (Place.finite_setOf_ord_ne_zero hL a).subset fun P_L h ↦ ?_
    change P_L.ord a ≠ 0; intro h0
    have hint : a ∈ P_L.integers := P_L.mem_integers_iff_ord_nonneg.mpr (le_of_eq h0.symm)
    exact h ⟨hint, fun hev ↦ by have := ord_pos_of_placeVal_eq_zero hL P_L hint ha hev; omega⟩
  obtain ⟨iN, hiN⟩ : ∃ iN : Fin nN, cN iN ≠ 0 := by
    by_contra hall; push Not at hall
    exact hN0 (by
      rw [hN_eq]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, TensorProduct.zero_tmul])
  obtain ⟨iD, hiD⟩ : ∃ iD : Fin nD, cD iD ≠ 0 := by
    by_contra hall; push Not at hall
    exact hD0 (by
      rw [hD_eq]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, TensorProduct.zero_tmul])
  have hc1 : ∀ᶠ P_L : Place k L in Filter.cofinite,
      (∀ c (hc : c ∈ S), (⟨c, hmemL c hc⟩ : L) ∈ P_L.integers) ∧
      placeVal hL P_L ⟨cN iN, hmemL _ (hcN_S iN)⟩ ≠ 0 ∧
      placeVal hL P_L ⟨cD iD, hmemL _ (hcD_S iD)⟩ ≠ 0 := by
    have hS_int : ∀ᶠ P_L : Place k L in Filter.cofinite,
        ∀ c ∈ S, ∃ hc : c ∈ L, (⟨c, hc⟩ : L) ∈ P_L.integers := by
      rw [Filter.eventually_all_finset]; intro c hc
      exact (hfin_pole ⟨c, hmemL c hc⟩).mono fun P_L h ↦ ⟨hmemL c hc, h⟩
    filter_upwards [hS_int,
      hfin_unit ⟨cN iN, hmemL _ (hcN_S iN)⟩ (fun h0 ↦ hiN (congrArg Subtype.val h0)),
      hfin_unit ⟨cD iD, hmemL _ (hcD_S iD)⟩ (fun h0 ↦ hiD (congrArg Subtype.val h0))] with
      P_L hS hN hD
    exact ⟨fun c hc ↦ (hS c hc).2, hN.2, hD.2⟩
  have hc2 : ∀ᶠ P_L : Place k L in Filter.cofinite, ∀ P ∈ S_const,
      ∃ hmem : (∑ j, (B_loc P).cV j * algebraMap k K (placeVal hF P ((B_loc P).aV j).1)) ∈ L,
        placeVal hL P_L ⟨_, hmem⟩ ≠ 0 := by
    rw [Filter.eventually_all_finset]; intro P hP
    have hmem : (∑ j, (B_loc P).cV j * algebraMap k K (placeVal hF P ((B_loc P).aV j).1)) ∈ L :=
      L.sum_mem fun j _ ↦ L.mul_mem (hmemL _ (hBV_S hP j))
        (by rw [IsScalarTower.algebraMap_apply k F K]; exact L.algebraMap_mem _)
    have hne0 : (⟨_, hmem⟩ : L) ≠ 0 := fun h0 ↦ (B_loc P).hv_ne (congrArg Subtype.val h0)
    exact (hfin_unit ⟨_, hmem⟩ hne0).mono fun P_L h ↦ ⟨hmem, h.2⟩
  have hc3 : ∀ᶠ P_L : Place k L in Filter.cofinite, ∀ τ (hτ : τ ∈ T_all),
      (∀ i, (⟨τ ((C_loc τ).fU i), hτ_memL τ hτ ((C_loc τ).fU i)⟩ : L) ∈ P_L.integers) ∧
      (∀ j, (⟨τ ((C_loc τ).fV j), hτ_memL τ hτ ((C_loc τ).fV j)⟩ : L) ∈ P_L.integers) ∧
      (∃ hmem : evalMap τ (∑ j, (C_loc τ).cV j ⊗ₜ[k] (C_loc τ).fV j) ∈ L,
        placeVal hL P_L ⟨_, hmem⟩ ≠ 0) ∧
      (let _ := hfin_τL τ hτ
       placePullback (algHomToIntermediateField L τ (hτ_memL τ hτ)) P_L ∉ S_const) := by
    have hall : ∀ᶠ P_L : Place k L in Filter.cofinite, ∀ u : {τ // τ ∈ T_all},
        (∀ i, (⟨u.1 ((C_loc u.1).fU i), hτ_memL u.1 u.2 _⟩ : L) ∈ P_L.integers) ∧
        (∀ j, (⟨u.1 ((C_loc u.1).fV j), hτ_memL u.1 u.2 _⟩ : L) ∈ P_L.integers) ∧
        (∃ hmem : evalMap u.1 (∑ j, (C_loc u.1).cV j ⊗ₜ[k] (C_loc u.1).fV j) ∈ L,
          placeVal hL P_L ⟨_, hmem⟩ ≠ 0) ∧
        (let _ := hfin_τL u.1 u.2
         placePullback (algHomToIntermediateField L u.1 (hτ_memL u.1 u.2)) P_L ∉ S_const) := by
      rw [Filter.eventually_all]; rintro ⟨τ, hτ⟩
      have hfU : ∀ᶠ P_L : Place k L in Filter.cofinite,
          ∀ i, (⟨τ ((C_loc τ).fU i), hτ_memL τ hτ _⟩ : L) ∈ P_L.integers :=
        Filter.eventually_all.mpr fun _ ↦ hfin_pole _
      have hfV : ∀ᶠ P_L : Place k L in Filter.cofinite,
          ∀ j, (⟨τ ((C_loc τ).fV j), hτ_memL τ hτ _⟩ : L) ∈ P_L.integers :=
        Filter.eventually_all.mpr fun _ ↦ hfin_pole _
      have hmemV : evalMap τ (∑ j, (C_loc τ).cV j ⊗ₜ[k] (C_loc τ).fV j) ∈ L := by
        rw [map_sum]; refine L.sum_mem fun j _ ↦ ?_; rw [evalMap_tmul]
        exact L.mul_mem (hmemL _ (hCV_S hτ j)) (hτ_memL τ hτ _)
      have hv_ne0 : (⟨_, hmemV⟩ : L) ≠ 0 := fun h0 ↦ (C_loc τ).hv_ne (congrArg Subtype.val h0)
      have hnotS : ∀ᶠ P_L : Place k L in Filter.cofinite,
          let _ := hfin_τL τ hτ
          placePullback (algHomToIntermediateField L τ (hτ_memL τ hτ)) P_L ∉ S_const := by
        have := hfin_τL τ hτ
        rw [Filter.eventually_cofinite]
        refine (S_const.finite_toSet.biUnion fun P _ ↦
          finite_preimage_placePullback (algHomToIntermediateField L τ (hτ_memL τ hτ)) P).subset
          fun P_L hP_L ↦ by
            simp only [Set.mem_ofPred_eq, not_not] at hP_L; exact Set.mem_biUnion hP_L rfl
      filter_upwards [hfU, hfV, hfin_unit ⟨_, hmemV⟩ hv_ne0, hnotS] with P_L h1 h2 h3 h4
      exact ⟨h1, h2, ⟨hmemV, h3.2⟩, h4⟩
    exact hall.mono fun P_L hP τ hτ ↦ hP ⟨τ, hτ⟩
  have hc4 : ∀ᶠ P_L : Place k L in Filter.cofinite,
      ∀ τ₁ (h₁ : τ₁ ∈ T_all) τ₂ (h₂ : τ₂ ∈ T_all),
        (τ₁ x ≠ τ₂ x → placeVal hL P_L ⟨τ₁ x, hτ_memL τ₁ h₁ x⟩ ≠
          placeVal hL P_L ⟨τ₂ x, hτ_memL τ₂ h₂ x⟩) ∧
        (τ₁ y ≠ τ₂ y → placeVal hL P_L ⟨τ₁ y, hτ_memL τ₁ h₁ y⟩ ≠
          placeVal hL P_L ⟨τ₂ y, hτ_memL τ₂ h₂ y⟩) := by
    have hall : ∀ᶠ P_L : Place k L in Filter.cofinite,
        ∀ u₁ u₂ : {τ // τ ∈ T_all},
          (u₁.1 x ≠ u₂.1 x → placeVal hL P_L ⟨u₁.1 x, hτ_memL u₁.1 u₁.2 x⟩ ≠
            placeVal hL P_L ⟨u₂.1 x, hτ_memL u₂.1 u₂.2 x⟩) ∧
          (u₁.1 y ≠ u₂.1 y → placeVal hL P_L ⟨u₁.1 y, hτ_memL u₁.1 u₁.2 y⟩ ≠
            placeVal hL P_L ⟨u₂.1 y, hτ_memL u₂.1 u₂.2 y⟩) := by
      rw [Filter.eventually_all]; rintro ⟨τ₁, h₁⟩
      rw [Filter.eventually_all]; rintro ⟨τ₂, h₂⟩
      have hsep_el (w : F) (hw1 : τ₁ w ∈ L) (hw2 : τ₂ w ∈ L) :
          ∀ᶠ P_L : Place k L in Filter.cofinite,
            τ₁ w ≠ τ₂ w → placeVal hL P_L ⟨τ₁ w, hw1⟩ ≠ placeVal hL P_L ⟨τ₂ w, hw2⟩ := by
        by_cases hne : τ₁ w ≠ τ₂ w
        · have hsub0 : (⟨τ₁ w, hw1⟩ - ⟨τ₂ w, hw2⟩ : L) ≠ 0 :=
            fun h0 ↦ hne (sub_eq_zero.mp (congrArg Subtype.val h0))
          filter_upwards [hfin_pole ⟨τ₁ w, hw1⟩, hfin_pole ⟨τ₂ w, hw2⟩,
            hfin_unit _ hsub0] with P_L hp1 hp2 hu _
          intro heq; apply hu.2; rw [placeVal_sub hL P_L hp1 hp2, heq, sub_self]
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hne
      filter_upwards [hsep_el x (hτ_memL τ₁ h₁ x) (hτ_memL τ₂ h₂ x),
        hsep_el y (hτ_memL τ₁ h₁ y) (hτ_memL τ₂ h₂ y)] with P_L h1 h2
      exact ⟨h1, h2⟩
    exact hall.mono fun P_L hP τ₁ h₁ τ₂ h₂ ↦ hP ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
  filter_upwards [hc1, hc2, hc3, hc4] with P_L ⟨hS_int, hcN_ne, hcD_ne⟩ hB_u hC_u hSep
  let N_L : P_L.integers ⊗[k] F :=
    ∑ i, (⟨⟨cN i, hmemL _ (hcN_S i)⟩, hS_int _ (hcN_S i)⟩ : P_L.integers) ⊗ₜ[k] fN i
  let D_L : P_L.integers ⊗[k] F :=
    ∑ i, (⟨⟨cD i, hmemL _ (hcD_S i)⟩, hS_int _ (hcD_S i)⟩ : P_L.integers) ⊗ₜ[k] fD i
  have hNL_emb : embTensorMap L P_L N_L = N := by
    rw [hN_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hDL_emb : embTensorMap L P_L D_L = D := by
    rw [hD_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hND' : (H : F_K) * algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L D_L) =
      algebraMap (K ⊗[k] F) F_K (embTensorMap L P_L N_L) := by rw [hNL_emb, hDL_emb]; exact hND
  have hN_bar_ne : specTensorMap hL P_L N_L ≠ 0 := fun h0 ↦ by
    rw [map_sum] at h0
    have h1 : ∑ i : Fin nN, placeVal hL P_L ⟨cN i, hmemL _ (hcN_S i)⟩ • fN i = 0 := by
      simpa only [specTensorMap_tmul] using h0
    exact hcN_ne (linearIndependent_iff'.mp hfN_ind Finset.univ _ h1 iN (Finset.mem_univ iN))
  have hD_bar_ne : specTensorMap hL P_L D_L ≠ 0 := fun h0 ↦ by
    rw [map_sum] at h0
    have h1 : ∑ i : Fin nD, placeVal hL P_L ⟨cD i, hmemL _ (hcD_S i)⟩ • fD i = 0 := by
      simpa only [specTensorMap_tmul] using h0
    exact hcD_ne (linearIndependent_iff'.mp hfD_ind Finset.univ _ h1 iD (Finset.mem_univ iD))
  refine ⟨Units.mk0 (specTensorMap hL P_L N_L / specTensorMap hL P_L D_L)
    (div_ne_zero hN_bar_ne hD_bar_ne), ?_⟩
  symm
  refine eq_of_le_of_degree_eq hF ?_ (by
    rw [degree_specDiv, Divisor.degree_principal, Divisor.degree_principal])
  have hτ_pull_inj : ∀ τ₁ (h₁ : τ₁ ∈ T_all) τ₂ (h₂ : τ₂ ∈ T_all),
      let _ := hfin_τL τ₁ h₁; let _ := hfin_τL τ₂ h₂
      placePullback (algHomToIntermediateField L τ₁ (hτ_memL τ₁ h₁)) P_L =
        placePullback (algHomToIntermediateField L τ₂ (hτ_memL τ₂ h₂)) P_L → τ₁ = τ₂ := by
    intro τ₁ h₁ τ₂ h₂ _ _ heq
    let τ₁_L := algHomToIntermediateField L τ₁ (hτ_memL τ₁ h₁)
    let τ₂_L := algHomToIntermediateField L τ₂ (hτ_memL τ₂ h₂)
    have hevx : placeVal hL P_L ⟨τ₁ x, hτ_memL τ₁ h₁ x⟩ =
        placeVal hL P_L ⟨τ₂ x, hτ_memL τ₂ h₂ x⟩ := by
      change placeVal hL P_L (τ₁_L x) = placeVal hL P_L (τ₂_L x)
      rw [← placeVal_placePullback hF hL τ₁_L P_L (hS_int _ (hτx_S h₁)),
        show placePullback τ₁_L P_L = placePullback τ₂_L P_L from heq,
        placeVal_placePullback hF hL τ₂_L P_L (hS_int _ (hτx_S h₂))]
    have hevy : placeVal hL P_L ⟨τ₁ y, hτ_memL τ₁ h₁ y⟩ =
        placeVal hL P_L ⟨τ₂ y, hτ_memL τ₂ h₂ y⟩ := by
      change placeVal hL P_L (τ₁_L y) = placeVal hL P_L (τ₂_L y)
      rw [← placeVal_placePullback hF hL τ₁_L P_L (hS_int _ (hτy_S h₁)),
        show placePullback τ₁_L P_L = placePullback τ₂_L P_L from heq,
        placeVal_placePullback hF hL τ₂_L P_L (hS_int _ (hτy_S h₂))]
    have hxeq : τ₁ x = τ₂ x := by by_contra hne; exact (hSep τ₁ h₁ τ₂ h₂).1 hne hevx
    have hyeq : τ₁ y = τ₂ y := by by_contra hne; exact (hSep τ₁ h₁ τ₂ h₂).2 hne hevy
    exact algHom_eq_of_primitive hy hxeq hyeq
  have hzeros (τ : F →ₐ[k] K) (hτ : τ ∈ T_graph) :=
    specPrincipal_zeros_x hF hx L P_L (hex_conj τ).choose
      (placeVal hL P_L ⟨τ x, hτ_memL τ (hT_sub hτ) x⟩) (hex_conj τ).choose_spec.1
      (fun τ' hτ' ↦ hτ_memL τ' (Finset.mem_biUnion.mpr ⟨τ, hτ, hτ'⟩))
      (fun τ' hτ' ↦ hfin_τL τ' (Finset.mem_biUnion.mpr ⟨τ, hτ, hτ'⟩))
      (fun τ' hτ' ↦ hS_int _ (hτx_S (Finset.mem_biUnion.mpr ⟨τ, hτ, hτ'⟩)))
      (fun τ' hτ' ↦ congrArg (placeVal hL P_L)
        (Subtype.ext ((hex_conj τ).choose_spec.2 τ' |>.mp hτ')))
      (fun τ₁ h₁ τ₂ h₂ ↦ hτ_pull_inj τ₁ (Finset.mem_biUnion.mpr ⟨τ, hτ, h₁⟩)
        τ₂ (Finset.mem_biUnion.mpr ⟨τ, hτ, h₂⟩))
  rw [WeilDivisor.le_iff]; intro P
  rw [Divisor.coeff_principal, Units.val_mk0]
  have hDH_sum : DH = ∑ Q ∈ DH.support, DH.coeff Q • WeilDivisor.ofPoint Q := by
    refine WeilDivisor.ext fun Q₀ ↦ ?_
    let evQ : Divisor K F_K →+ ℤ := AddMonoidHom.mk' (fun C ↦ C.coeff Q₀) fun _ _ ↦ rfl
    change evQ DH = evQ (∑ Q ∈ DH.support, DH.coeff Q • WeilDivisor.ofPoint Q)
    rw [map_sum]
    by_cases hQ₀ : Q₀ ∈ DH.support
    · rw [Finset.sum_eq_single Q₀]
      · change DH.coeff Q₀ = (DH.coeff Q₀ • WeilDivisor.ofPoint Q₀).coeff Q₀
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro Q _ hne; change (DH.coeff Q • WeilDivisor.ofPoint Q).coeff Q₀ = 0
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
      · intro h; exact absurd hQ₀ h
    · rw [Finset.sum_eq_zero]
      · exact WeilDivisor.mem_support_iff.not_left.mp hQ₀
      · intro Q hQ; change (DH.coeff Q • WeilDivisor.ofPoint Q).coeff Q₀ = 0
        rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hQ₀ (by rw [heq]; exact hQ)), mul_zero]
  have hcoeff_spec : (specDiv hF hFK L P_L P_base DH).coeff P =
      if P ∈ S_const then DH.coeff (constPlace hF K hFK P)
      else if h : ∃ τ : F →ₐ[k] K, ∃ hτ : τ ∈ T_all,
        let _ := hfin_τL τ hτ
        P = placePullback (algHomToIntermediateField L τ (hτ_memL τ hτ)) P_L then
        DH.coeff (graphPlace hF K hFK h.choose)
      else 0 := by
    have hsp_eq : (specDiv hF hFK L P_L P_base DH).coeff P =
        ∑ Q ∈ DH.support, if specPlace hF hFK L P_L P_base Q = P then DH.coeff Q else 0 := by
      let evP : Divisor k F →+ ℤ := AddMonoidHom.mk' (fun C ↦ C.coeff P) fun _ _ ↦ rfl
      change evP (specDiv hF hFK L P_L P_base DH) = _
      conv_lhs => rw [hDH_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      change (specDiv hF hFK L P_L P_base (DH.coeff Q • WeilDivisor.ofPoint Q)).coeff P = _
      rw [map_zsmul, specDiv_ofPoint, WeilDivisor.coeff_zsmul]
      split_ifs with hsp
      · rw [hsp, WeilDivisor.coeff_ofPoint_self, mul_one]
      · rw [WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hsp), mul_zero]
    rw [hsp_eq]
    have hsum_unique (Q₀ : Place K F_K) (hQ₀ : specPlace hF hFK L P_L P_base Q₀ = P)
        (huniq : ∀ Q ∈ DH.support, specPlace hF hFK L P_L P_base Q = P → Q = Q₀) :
        ∑ Q ∈ DH.support, (if specPlace hF hFK L P_L P_base Q = P then DH.coeff Q else 0) =
          DH.coeff Q₀ := by
      by_cases hm : Q₀ ∈ DH.support
      · rw [Finset.sum_eq_single Q₀
          (fun Q hQ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (huniq Q hQ h) hne)
          (fun h ↦ absurd hm h)]
        exact ite_eq_left_iff.mpr fun hne ↦ absurd hQ₀ hne
      · rw [Finset.sum_eq_zero fun Q hQ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (huniq Q hQ h ▸ hQ) hm]
        exact (WeilDivisor.mem_support_iff.not_left.mp hm).symm
    split_ifs with hP_S hP_T
    · refine hsum_unique (constPlace hF K hFK P)
        (specPlace_constPlace _ _ _ _ _ _) fun Q hQ hsp ↦ ?_
      rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P', rfl⟩ | ⟨τ, rfl⟩
      · rw [specPlace_constPlace] at hsp; rw [hsp]
      · have hτ_T := hT_sub (hT_cov τ hQ); have := hfin_τL τ hτ_T
        rw [specPlace_graphPlace hF hFK L P_L P_base τ (hτ_memL τ hτ_T)] at hsp
        exact absurd (hsp.symm ▸ hP_S) (hC_u τ hτ_T).2.2.2
    · set τ0 := hP_T.choose
      have hτ0_all : τ0 ∈ T_all := hP_T.choose_spec.choose
      have hP_eq := hP_T.choose_spec.choose_spec
      refine hsum_unique (graphPlace hF K hFK τ0) (by
        have := hfin_τL τ0 hτ0_all
        rw [specPlace_graphPlace hF hFK L P_L P_base τ0 (hτ_memL τ0 hτ0_all)]; exact hP_eq.symm)
        fun Q hQ hsp ↦ ?_
      rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P', rfl⟩ | ⟨τ, rfl⟩
      · rw [specPlace_constPlace] at hsp; exact absurd (hsp ▸ hS_cov P' hQ) hP_S
      · have hτ_T := hT_sub (hT_cov τ hQ)
        have := hfin_τL τ hτ_T; have := hfin_τL τ0 hτ0_all
        rw [specPlace_graphPlace hF hFK L P_L P_base τ (hτ_memL τ hτ_T)] at hsp
        exact congrArg (graphPlace hF K hFK) (hτ_pull_inj τ hτ_T τ0 hτ0_all (hsp.trans hP_eq))
    · rw [Finset.sum_eq_zero]; intro Q hQ
      refine ite_eq_right_iff.mpr fun hsp ↦ False.elim ?_
      rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P', rfl⟩ | ⟨τ, rfl⟩
      · rw [specPlace_constPlace] at hsp; exact hP_S (hsp ▸ hS_cov P' hQ)
      · have hτ_T := hT_sub (hT_cov τ hQ); have := hfin_τL τ hτ_T
        rw [specPlace_graphPlace hF hFK L P_L P_base τ (hτ_memL τ hτ_T)] at hsp
        exact hP_T ⟨τ, hτ_T, hsp.symm⟩
  rw [hcoeff_spec]
  split_ifs with hP_S hP_T
  · exact specPrincipal_caseB hF hFK H L P_L P N_L D_L hND' hN_bar_ne hD_bar_ne (B_loc P)
      (fun i ↦ ⟨hmemL _ (hBU_S hP_S i), hS_int _ (hBU_S hP_S i)⟩)
      (fun j ↦ ⟨hmemL _ (hBV_S hP_S j), hS_int _ (hBV_S hP_S j)⟩) (hB_u P hP_S)
  · set τ0 := hP_T.choose
    have hτ0_all : τ0 ∈ T_all := hP_T.choose_spec.choose
    have hP_eq := hP_T.choose_spec.choose_spec
    have := hfin_τL τ0 hτ0_all
    obtain ⟨τ_root, hτ_root, hτ0_in⟩ := Finset.mem_biUnion.mp hτ0_all
    have hxeq : τ0 x = τ_root x := ((hex_conj τ_root).choose_spec.2 τ0).mp hτ0_in
    have ha0 : placeVal hL P_L ⟨τ0 x, hτ_memL τ0 hτ0_all x⟩ =
        placeVal hL P_L ⟨τ_root x, hτ_memL τ_root (hT_sub hτ_root) x⟩ :=
      congrArg (placeVal hL P_L) (Subtype.ext hxeq)
    have hord_x0 : (placePullback (algHomToIntermediateField L τ0 (hτ_memL τ0 hτ0_all))
        P_L).ord (x - algebraMap k F (placeVal hL P_L ⟨τ0 x, hτ_memL τ0 hτ0_all x⟩)) = 1 := by
      rw [ha0]; exact (hzeros τ_root hτ_root).1 τ0 hτ0_in
    rw [hP_eq]
    exact specPrincipal_caseC hF hFK H hx L P_L τ0 (hτ_memL τ0 hτ0_all) N_L D_L hND'
      hN_bar_ne hD_bar_ne (hS_int _ (hτx_S hτ0_all)) hord_x0 (C_loc τ0)
      (fun i ↦ ⟨hmemL _ (hCU_S hτ0_all i), hS_int _ (hCU_S hτ0_all i)⟩)
      (fun j ↦ ⟨hmemL _ (hCV_S hτ0_all j), hS_int _ (hCV_S hτ0_all j)⟩)
      (hC_u τ0 hτ0_all).1 (hC_u τ0 hτ0_all).2.1 (hC_u τ0 hτ0_all).2.2.1
  · have hx_ord0 : P.ord x = 0 := by
      by_contra hne
      exact hP_S (Finset.mem_union_right _ (WeilDivisor.mem_support_iff.mpr
        (by rwa [Divisor.coeff_principal, Units.val_mk0])))
    refine specPrincipal_caseA hF hFK H hx S_const T_graph L P_L P hP_S hx_ord0 N_L D_L hND'
      hD_bar_ne hgG hG_eq
      (fun i ↦ ⟨hmemL _ (haG_S i), hS_int _ (haG_S i)⟩)
      (fun τ hτ ↦ ⟨hmemL _ (hτx_S (hT_sub hτ)), hS_int _ (hτx_S (hT_sub hτ))⟩)
      (fun τ hτ ↦ ?_)
    have hx_int : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hnn := P.mem_integers_iff_ord_nonneg.mp (sub_mem hx_int
      (P.algebraMap_mem_integers (placeVal hL P_L ⟨τ x, hmemL _ (hτx_S (hT_sub hτ))⟩)))
    by_contra hne
    obtain ⟨τ', hτ'_in, hPeq⟩ := (hzeros τ hτ).2 P (by omega)
    exact hP_T ⟨τ', Finset.mem_biUnion.mpr ⟨τ, hτ, hτ'_in⟩, hPeq⟩

end PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceSpecialization
