module

public import PaperLib.LinearAlgebra.CliffordAlgebra.BivectorExponential
public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration

import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.SelfDual
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# Cartan Pure Spinors: Isotropic Grassmannian Bijection, Weyl Parity, and Low-Rank Purity

Given an even polarization `P : TauCeti.SpinPolarizationData Q` (`P.line = ⊥`), this module proves
the isotropic dimension bound `finrank ≤ finrank K P.W` for nonzero spinors, the maximal isotropic
Grassmannian spinor line bijection (`finrank (spinorAnnihilator L) = 1`) and Cartan–Weyl parity
theorem (`IsPureSpinor → ∈ spinPlus ∨ ∈ spinMinus`), and automatic purity of all nonzero even and
odd Weyl half-spinors when `Module.finrank K P.W ≤ 3` (ranks `2, 4, 6`).

## Main declarations

- `TauCeti.SpinPolarizationData.finrank_le_finrank_W_of_isTotallyIsotropic`,
  `TauCeti.SpinPolarizationData.finrank_spinorNullSpace_le`
- `TauCeti.SpinPolarizationData.exists_pureSpinor_of_isTotallyIsotropic`,
  `TauCeti.SpinPolarizationData.finrank_spinorAnnihilator_eq_one`,
  `TauCeti.SpinPolarizationData.IsPureSpinor.mem_spinPlus_or_mem_spinMinus`
- `TauCeti.SpinPolarizationData.isPureSpinor_basis_mul_bivectorExp`,
  `TauCeti.SpinPolarizationData.isPureSpinor_ι`,
  `TauCeti.SpinPolarizationData.isPureSpinor_ι_mul_ι`,
  `TauCeti.SpinPolarizationData.isPureSpinor_of_mem_spinPlus_of_finrank_le_three`,
  `TauCeti.SpinPolarizationData.isPureSpinor_of_mem_spinMinus_of_finrank_le_three`
-/

@[expose] public section

open CliffordAlgebra

/-! ### 1. Isotropic Dimension Bound, Spinor Annihilator Line, and Weyl Parity -/

namespace TauCeti.SpinPolarizationData

section GrassmannianAndParity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- Every totally `Q`-isotropic subspace `L ≤ V` of an even polarization (`P.line = ⊥`) has
dimension at most `Module.finrank K P.W`. -/
theorem finrank_le_finrank_W_of_isTotallyIsotropic (hline : P.line = ⊥)
    {L : Submodule K V} (hL : Q.IsTotallyIsotropic L) :
    Module.finrank K L ≤ Module.finrank K P.W := by
  let resPair : P.W' →ₗ[K] Module.Dual K ↥(L ⊓ P.W) :=
    ((Submodule.inclusion (inf_le_right : L ⊓ P.W ≤ P.W)).dualMap).comp P.pairingEquiv.toLinearMap
  have hsurj : Function.Surjective resPair :=
    (LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective _)).comp
      P.pairingEquiv.surjective
  have hrange_le : LinearMap.range (P.subProjW' L) ≤ LinearMap.ker resPair := by
    rintro _ ⟨x, rfl⟩
    ext ⟨u, huL, huW⟩
    obtain ⟨w, y, hx_eq⟩ := decompose_of_line_eq_bot P hline (x : V)
    simp only [resPair, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply,
      Submodule.inclusion_apply, P.subProjW'_apply_of_add_coe hx_eq, P.pairingEquiv_apply,
      LinearMap.zero_apply]
    have hpol := hL.polar_eq_zero huL x.2
    rwa [hx_eq, QuadraticMap.polar_add_right, P.polar_W_eq_zero ⟨u, huW⟩ w, zero_add] at hpol
  have h1 := LinearMap.finrank_range_add_finrank_ker (P.subProjW' L)
  have h2 := Submodule.finrank_mono hrange_le
  have h3 := LinearMap.finrank_range_add_finrank_ker resPair
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    P.finrank_W'_eq_finrank_W] at h3
  have hker_dim : Module.finrank K (LinearMap.ker (P.subProjW' L)) =
      Module.finrank K ↥(L ⊓ P.W) := by
    rw [P.ker_subProjW' hline L]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : L ⊓ P.W ≤ L)).finrank_eq
  omega

/-- **Isotropic dimension bound for nonzero spinors**: for every nonzero spinor
`ψ : ExteriorAlgebra K P.W` (`P.line = ⊥`),
`Module.finrank K (P.spinorNullSpace ψ) ≤ Module.finrank K P.W`. -/
theorem finrank_spinorNullSpace_le (hline : P.line = ⊥) {ψ : ExteriorAlgebra K P.W} (hψ : ψ ≠ 0) :
    Module.finrank K (P.spinorNullSpace ψ) ≤ Module.finrank K P.W :=
  P.finrank_le_finrank_W_of_isTotallyIsotropic hline (P.isTotallyIsotropic_spinorNullSpace hψ)

private lemma eq_repr_smul_basis_of_occupation {W I : Type*} [AddCommGroup W] [Module K W]
    [LinearOrder I] (b : Module.Basis I K W) (s₀ : Finset I) (η : ExteriorAlgebra K W)
    (h_in : ∀ i ∈ s₀, ExteriorAlgebra.ι K (b i) * η = 0)
    (h_out : ∀ j ∉ s₀, contractLeft (Q := 0) (b.coord j) η = 0) :
    η = b.ExteriorAlgebra.repr η s₀ • b.ExteriorAlgebra s₀ := by
  classical
  apply b.ExteriorAlgebra.repr.injective
  ext s
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  by_cases hs : s = s₀
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    have hdiff : (∃ i ∈ s₀, i ∉ s) ∨ (∃ j ∈ s, j ∉ s₀) := by
      by_contra! h; exact hs (Finset.ext fun x ↦ ⟨fun hxs ↦ h.2 x hxs, fun hx0 ↦ h.1 x hx0⟩)
    rcases hdiff with ⟨i, hi0, his⟩ | ⟨j, hjs, hj0⟩
    · have hproj (t : Finset I) :
          contractLeft (Q := 0) (b.coord i) (ExteriorAlgebra.ι K (b i) * b.ExteriorAlgebra t) =
            if i ∈ t then 0 else b.ExteriorAlgebra t := by
        change contractLeft (Q := 0) (b.coord i)
          (CliffordAlgebra.ι 0 (b i) * b.ExteriorAlgebra t) = _
        rw [contractLeft_ι_mul, show (b.coord i) (b i) = 1 by simp, one_smul]
        change b.ExteriorAlgebra t - ExteriorAlgebra.ι K (b i) *
          contractLeft (Q := 0) (b.coord i) (b.ExteriorAlgebra t) = _
        rw [TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis]; split_ifs <;> simp
      have hcoord : (b.ExteriorAlgebra.coord s ∘ₗ contractLeft (Q := 0) (b.coord i) ∘ₗ
          LinearMap.mulLeft K (ExteriorAlgebra.ι K (b i))) η = b.ExteriorAlgebra.coord s η :=
        LinearMap.congr_fun (b.ExteriorAlgebra.ext fun t ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hproj]
          by_cases hit : i ∈ t
          · rw [ite_eq_left hit, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (fun hts : s = t ↦ his (hts ▸ hit))]
          · rw [ite_eq_right hit]) η
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hcoord
      rw [← Module.Basis.coord_apply, ← hcoord, h_in i hi0, map_zero, map_zero]
    · have hcoord : (b.ExteriorAlgebra.coord s ∘ₗ
          LinearMap.mulLeft K (ExteriorAlgebra.ι K (b j)) ∘ₗ
            contractLeft (Q := 0) (b.coord j)) η = b.ExteriorAlgebra.coord s η :=
        LinearMap.congr_fun (b.ExteriorAlgebra.ext fun t ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
            TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis]
          by_cases hjt : j ∈ t
          · rw [ite_eq_left hjt]
          · rw [ite_eq_right hjt, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (fun hts : s = t ↦ hjt (hts ▸ hjs))]) η
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hcoord
      rw [← Module.Basis.coord_apply, ← hcoord, h_out j hj0, mul_zero, map_zero]

/-- Every basis wedge `b.ExteriorAlgebra s` belongs to `⋀[R']^s.card W`. -/
theorem basis_mem_exteriorPower_card {R' W I : Type*} [CommRing R'] [AddCommGroup W]
    [Module R' W] [LinearOrder I] (b : Module.Basis I R' W) (s : Finset I) :
    b.ExteriorAlgebra s ∈ ⋀[R']^s.card W := by
  let sc : Set.powersetCard I s.card := Set.powersetCard.ofCard rfl
  rw [show s = (sc : Finset I) from rfl, _root_.ExteriorAlgebra.basis_eq_coe_basis b sc]
  exact (b.exteriorPower s.card sc).2

/-- Every basis wedge `b.ExteriorAlgebra s` has `ℤ/2ℤ`-parity `if Even s.card then 0 else 1`. -/
theorem basis_mem_evenOdd_parity {R' W I : Type*} [CommRing R'] [AddCommGroup W] [Module R' W]
    [LinearOrder I] (b : Module.Basis I R' W) (s : Finset I) :
    b.ExteriorAlgebra s ∈ evenOdd (0 : QuadraticForm R' W) (if Even s.card then 0 else 1) := by
  have h : (s.card : ZMod 2) = if Even s.card then 0 else 1 := by
    rw [← ZMod.natCast_mod s.card 2]
    split_ifs with he
    · rw [Nat.even_iff.mp he, Nat.cast_zero]
    · rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he), Nat.cast_one]
  exact h ▸ b.exteriorAlgebra_mem_evenOdd_card s

/-- **Maximal isotropic Grassmannian spinor line theorem and Weyl parity**: over any field `K`
(`P.line = ⊥`), for every totally `Q`-isotropic subspace `L ≤ V` with
`Module.finrank K L = Module.finrank K P.W`, there exists a pure spinor `ψ : ExteriorAlgebra K P.W`
such that `P.spinorNullSpace ψ = L`, `P.spinorAnnihilator L = K ∙ ψ`, and `ψ ∈ spinPlus Q P` when
`Even (Module.finrank K ↥(L ⊓ P.W))` whereas `ψ ∈ spinMinus Q P` when
`Odd (Module.finrank K ↥(L ⊓ P.W))`. -/
theorem exists_pureSpinor_of_isTotallyIsotropic (hline : P.line = ⊥)
    {L : Submodule K V} (hL : Q.IsTotallyIsotropic L)
    (hdim : Module.finrank K L = Module.finrank K P.W) :
    ∃ ψ : ExteriorAlgebra K P.W,
      P.IsPureSpinor ψ ∧ P.spinorNullSpace ψ = L ∧ P.spinorAnnihilator L = K ∙ ψ ∧
        (Even (Module.finrank K ↥(L ⊓ P.W)) → ψ ∈ spinPlus Q P) ∧
        (Odd (Module.finrank K ↥(L ⊓ P.W)) → ψ ∈ spinMinus Q P) := by
  classical
  let U₀ : Submodule K P.W := (L ⊓ P.W).comap P.W.subtype
  have hU₀_dim : Module.finrank K U₀ = Module.finrank K ↥(L ⊓ P.W) :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_right : L ⊓ P.W ≤ P.W)).finrank_eq
  obtain ⟨U₁, hU⟩ := Submodule.exists_isCompl U₀
  let r := Module.finrank K U₀; let m := Module.finrank K U₁
  let b₀ : Module.Basis (Fin r) K U₀ := Module.finBasis K U₀
  let b₁ : Module.Basis (Fin m) K U₁ := Module.finBasis K U₁
  let b : Module.Basis (Fin (r + m)) K P.W :=
    ((b₀.prod b₁).map (U₀.prodEquivOfIsCompl U₁ hU)).reindex finSumFinEquiv
  have hb_eq (i : Fin r) : b (Fin.castAdd m i) = (b₀ i : P.W) := by
    simp [b, Module.Basis.prod_apply]
  have hb_in (i : Fin r) : (b (Fin.castAdd m i) : V) ∈ L := hb_eq i ▸ (b₀ i).2.1
  let projW' := P.subProjW' L
  let Y₁ : Submodule K P.W' :=
    Submodule.span K (Set.range fun j : Fin m ↦ P.dualVector b (Fin.natAdd r j))
  have hrange_Y₁ : LinearMap.range projW' = Y₁ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      obtain ⟨w, y, hx_eq⟩ := decompose_of_line_eq_bot P hline (x : V)
      rw [P.subProjW'_apply_of_add_coe hx_eq, ← (P.dualBasis b).sum_repr y,
        ← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        P.dualBasis_apply]
      have hzero_left : ∑ i : Fin r, (P.dualBasis b).repr y (Fin.castAdd m i) •
          P.dualVector b (Fin.castAdd m i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hpol := hL.polar_eq_zero (hb_in i) x.2
        rw [hx_eq, QuadraticMap.polar_add_right, P.polar_W_eq_zero _ w, zero_add,
          ← P.pairingEquiv_apply] at hpol
        have hrepr : (P.dualBasis b).repr y (Fin.castAdd m i) =
            P.pairingEquiv y (b (Fin.castAdd m i)) := by
          conv_rhs => rw [← (P.dualBasis b).sum_repr y]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            P.dualBasis_apply, P.pairingEquiv_dualVector, smul_eq_mul]
          rw [Finset.sum_eq_single (Fin.castAdd m i)]; · simp
          · intro _ _ htt; simp [Module.Basis.coord_apply, htt.symm]
          · simp
        rw [hrepr, hpol, zero_smul]
      rw [hzero_left, zero_add]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · have h1 := LinearMap.finrank_range_add_finrank_ker projW'
      have hker_dim : Module.finrank K (LinearMap.ker projW') = r := by
        rw [P.ker_subProjW' hline L,
          (Submodule.comapSubtypeEquivOfLe (inf_le_left : L ⊓ P.W ≤ L)).finrank_eq, ← hU₀_dim]
      have hli : LinearIndependent K (fun j : Fin m ↦ P.dualVector b (Fin.natAdd r j)) := by
        rw [show (fun j : Fin m ↦ P.dualVector b (Fin.natAdd r j)) =
          ⇑(P.dualBasis b) ∘ Fin.natAdd r from funext fun j ↦ (P.dualBasis_apply b _).symm]
        exact (P.dualBasis b).linearIndependent.comp _ (Fin.natAdd_injective m r)
      have hY₁_dim : Module.finrank K Y₁ = m := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hW_dim : Module.finrank K P.W = r + m := by
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      omega
  have hex_u : ∀ j : Fin m, ∃ u : P.W,
      ((u : V) + (P.dualVector b (Fin.natAdd r j) : V)) ∈ L ∧
      ∀ i : Fin r, b.coord (Fin.castAdd m i) u = 0 := fun j ↦ by
    obtain ⟨x, hx⟩ : P.dualVector b (Fin.natAdd r j) ∈ LinearMap.range projW' :=
      hrange_Y₁ ▸ Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨w, y, hx_eq⟩ := decompose_of_line_eq_bot P hline (x : V)
    have hy : y = P.dualVector b (Fin.natAdd r j) :=
      (P.subProjW'_apply_of_add_coe hx_eq).symm.trans hx
    let u : P.W := w - ∑ i : Fin r, b.coord (Fin.castAdd m i) w • b (Fin.castAdd m i)
    refine ⟨u, ?_, fun i ↦ ?_⟩
    · have hwL : (w : V) + (P.dualVector b (Fin.natAdd r j) : V) ∈ L := hy ▸ hx_eq ▸ x.2
      have hsubL : (∑ i : Fin r, b.coord (Fin.castAdd m i) w • (b (Fin.castAdd m i) : V)) ∈ L :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hb_in i)
      simpa [u, sub_add_eq_add_sub] using sub_mem hwL hsubL
    · rw [map_sub, map_sum, Finset.sum_eq_single i]; · simp
      · intro i' _ hi'
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply b (Fin.castAdd m i) (b _),
          Module.Basis.repr_self, Finsupp.single_eq_of_ne
            fun hc ↦ hi' (Fin.castAdd_injective r m hc.symm), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  choose u hu_mem hu_coord using hex_u
  have hu_diag (j : Fin m) : b.coord (Fin.natAdd r j) (u j) = 0 := by
    have hQ := hL.apply_eq_zero (hu_mem j)
    rwa [show ((u j : V) + (P.dualVector b (Fin.natAdd r j) : V)) =
      (u j : V) + (P.dualVector b (Fin.natAdd r j) : V) + (0 : P.line) by simp,
      P.quadraticForm_coe_add_coe_add_coe, ZeroMemClass.coe_zero, map_zero, add_zero,
      ← P.pairingEquiv_apply, P.pairingEquiv_dualVector] at hQ
  have hu_skew (j k : Fin m) :
      b.coord (Fin.natAdd r k) (u j) + b.coord (Fin.natAdd r j) (u k) = 0 := by
    have hpol := hL.polar_eq_zero (hu_mem j) (hu_mem k)
    rwa [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
      P.polar_W_eq_zero, P.polar_W'_eq_zero, zero_add, add_zero,
      QuadraticMap.polar_comm Q (P.dualVector b (Fin.natAdd r j) : V) (u k : V),
      ← P.pairingEquiv_apply, ← P.pairingEquiv_apply,
      P.pairingEquiv_dualVector, P.pairingEquiv_dualVector] at hpol
  let F : Module.Dual K P.W →ₗ[K] P.W :=
    -∑ j : Fin m, (LinearMap.toSpanSingleton K P.W (u j)).comp
      (LinearMap.applyₗ (b (Fin.natAdd r j)))
  have hF (ξ : Module.Dual K P.W) : ξ (F ξ) = 0 := by
    have hξ_apply (w : P.W) : ξ w =
        ∑ i : Fin r, ξ (b (Fin.castAdd m i)) * b.coord (Fin.castAdd m i) w +
          ∑ k : Fin m, ξ (b (Fin.natAdd r k)) * b.coord (Fin.natAdd r k) w := by
      have hw1 : ξ w = ∑ t : Fin (r + m), ξ (b t) * b.coord t w := by
        conv_lhs => rw [← b.sum_repr w, map_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [map_smul, smul_eq_mul, mul_comm, Module.Basis.coord_apply]
      rw [hw1, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; rfl
    rw [show F ξ = -∑ j : Fin m, ξ (b (Fin.natAdd r j)) • u j by simp [F, LinearMap.sum_apply],
      map_neg, neg_eq_zero, map_sum]
    have hterm (j : Fin m) : ξ (ξ (b (Fin.natAdd r j)) • u j) =
        ∑ k : Fin m, ξ (b (Fin.natAdd r j)) * ξ (b (Fin.natAdd r k)) *
          b.coord (Fin.natAdd r k) (u j) := by
      rw [map_smul, smul_eq_mul, hξ_apply (u j)]
      simp only [hu_coord, mul_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum, mul_assoc]
    simp_rw [hterm]
    exact Finset.sum_sum_eq_zero_of_diag Finset.univ
      (fun j _ ↦ by rw [hu_diag j, mul_zero])
      (fun j _ k _ _ ↦ by
        have h := hu_skew j k
        linear_combination ξ (b (Fin.natAdd r j)) * ξ (b (Fin.natAdd r k)) * h)
  obtain ⟨β, hβ⟩ := exists_bivector_of_alternating_dual P F hF
  have hβ_natAdd (j : Fin m) :
      contractLeft (Q := 0) (b.coord (Fin.natAdd r j)) (β : ExteriorAlgebra K P.W) =
        -ExteriorAlgebra.ι K (u j) := by
    rw [← hβ, show F (b.coord (Fin.natAdd r j)) = -u j from by
      simp only [F, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.applyₗ_apply_apply]
      rw [Finset.sum_eq_single j]; · simp
      · intro k _ hkj
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne
          fun hc ↦ hkj (Fin.natAdd_injective m r hc.symm), zero_smul]
      · simp, map_neg]
  let S : Set V := (Set.range fun i : Fin r ↦ (b (Fin.castAdd m i) : V)) ∪
    Set.range fun j : Fin m ↦ (u j : V) + (P.dualVector b (Fin.natAdd r j) : V)
  have hL_span : L = Submodule.span K S := by
    refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
        (hrange_Y₁ ▸ ⟨⟨v, hv⟩, rfl⟩ : projW' ⟨v, hv⟩ ∈ Y₁)
      obtain ⟨w, y, hv_eq⟩ := decompose_of_line_eq_bot P hline v
      have hy : y = projW' ⟨v, hv⟩ := (P.subProjW'_apply_of_add_coe hv_eq).symm
      let g : V := ∑ j : Fin m, c j • ((u j : V) + (P.dualVector b (Fin.natAdd r j) : V))
      have hg_span : g ∈ Submodule.span K S := Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      have hgL : g ∈ L := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hu_mem j)
      have hdiffW : v - g = ((w - ∑ j : Fin m, c j • u j : P.W) : V) := by
        have hy_coe : (y : V) = ∑ j : Fin m, c j • (P.dualVector b (Fin.natAdd r j) : V) := by
          simpa [hy] using congrArg (Subtype.val : P.W' → V) hc.symm
        simp only [g, hv_eq, hy_coe, smul_add, Finset.sum_add_distrib, Submodule.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul_of_tower]; abel
      let w₀ : U₀ := ⟨w - ∑ j : Fin m, c j • u j, ⟨by
        change ((w - ∑ j : Fin m, c j • u j : P.W) : V) ∈ L
        exact hdiffW ▸ sub_mem hv hgL, (w - ∑ j : Fin m, c j • u j).2⟩⟩
      have hw₀ : v - g = ∑ i : Fin r, (b₀.repr w₀ i) • (b (Fin.castAdd m i) : V) := by
        have hw₀_coe : (w₀ : P.W) = ∑ i : Fin r, (b₀.repr w₀ i) • b (Fin.castAdd m i) := by
          rw [congrArg (Subtype.val : U₀ → P.W) (b₀.sum_repr w₀).symm, Submodule.coe_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul_of_tower, hb_eq]
        rw [hdiffW, show (w - ∑ j : Fin m, c j • u j : P.W) = (w₀ : P.W) from rfl, hw₀_coe,
          Submodule.coe_sum]; simp
      have hw₀_span : v - g ∈ Submodule.span K S := hw₀ ▸ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      simpa using add_mem hw₀_span hg_span
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hb_in i
      · exact hu_mem j
  let s₀ : Finset (Fin (r + m)) := Finset.univ.map ⟨Fin.castAdd m, Fin.castAdd_injective r m⟩
  let ψ : ExteriorAlgebra K P.W := b.ExteriorAlgebra s₀ * ExteriorAlgebra.bivectorExp β
  have hAnn_iff (η : ExteriorAlgebra K P.W) :
      η * ExteriorAlgebra.bivectorExp β ∈ P.spinorAnnihilator L ↔
        (∀ i ∈ s₀, ExteriorAlgebra.ι K (b i) * η = 0) ∧
        (∀ j ∉ s₀, contractLeft (Q := 0) (b.coord j) η = 0) := by
    rw [← P.le_spinorNullSpace_iff_mem_spinorAnnihilator, hL_span, Submodule.span_le]
    have hS_iff : S ⊆ (P.spinorNullSpace (η * ExteriorAlgebra.bivectorExp β) : Set V) ↔
        (∀ i : Fin r, spinAction Q P (ι Q (b (Fin.castAdd m i) : V))
          (η * ExteriorAlgebra.bivectorExp β) = 0) ∧
        (∀ j : Fin m, spinAction Q P (ι Q ((u j : V) + (P.dualVector b (Fin.natAdd r j) : V)))
          (η * ExteriorAlgebra.bivectorExp β) = 0) :=
      ⟨fun h ↦ ⟨fun i ↦ (P.mem_spinorNullSpace_iff).mp (h (Or.inl ⟨i, rfl⟩)),
          fun j ↦ (P.mem_spinorNullSpace_iff).mp (h (Or.inr ⟨j, rfl⟩))⟩,
        fun ⟨h₁, h₂⟩ ↦ by
          rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact (P.mem_spinorNullSpace_iff).mpr (h₁ i)
          · exact (P.mem_spinorNullSpace_iff).mpr (h₂ j)⟩
    rw [hS_iff]
    apply and_congr
    · refine ⟨fun h _ hi ↦ ?_, fun h i ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
        have hi' := h i
        rw [spinAction_ι_wedge, ← mul_assoc] at hi'
        have := congrArg (· * ExteriorAlgebra.bivectorExp (-β)) hi'
        rwa [mul_assoc, ExteriorAlgebra.bivectorExp_mul_neg, mul_one, zero_mul] at this
      · have hi_mem : Fin.castAdd m i ∈ s₀ := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        rw [spinAction_ι_wedge, ← mul_assoc, h (Fin.castAdd m i) hi_mem, zero_mul]
    · have hact_j (j : Fin m) :
          spinAction Q P (ι Q ((u j : V) + (P.dualVector b (Fin.natAdd r j) : V)))
            (η * ExteriorAlgebra.bivectorExp β) =
          contractLeft (Q := 0) (b.coord (Fin.natAdd r j)) η * ExteriorAlgebra.bivectorExp β := by
        rw [spinAction_ι_add_coe, P.pairingEquiv_dualVector, contractLeft_mul,
          ExteriorAlgebra.contractLeft_bivectorExp, hβ_natAdd j, neg_mul, mul_neg,
          ← mul_assoc (involute η), ← ExteriorAlgebra.ι_mul_eq_involute_mul, ← mul_assoc]; abel
      refine ⟨fun h t ht ↦ ?_, fun h j ↦ ?_⟩
      · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective t
        · exact absurd (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) ht
        · rw [finSumFinEquiv_apply_right]
          have := congrArg (· * ExteriorAlgebra.bivectorExp (-β)) ((hact_j j).symm.trans (h j))
          rwa [mul_assoc, ExteriorAlgebra.bivectorExp_mul_neg, mul_one, zero_mul] at this
      · rw [hact_j, h (Fin.natAdd r j) fun hm ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
          have hval := congrArg Fin.val hi
          simp only [Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
          have := i.isLt; omega, zero_mul]
  have hψ_ann : ψ ∈ P.spinorAnnihilator L := (hAnn_iff (b.ExteriorAlgebra s₀)).mpr
    ⟨fun i hi ↦ by rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_left hi],
      fun j hj ↦ by rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis, ite_eq_right hj]⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ b.ExteriorAlgebra.ne_zero s₀ <| by
    have := congrArg (· * ExteriorAlgebra.bivectorExp (-β)) h0
    rwa [zero_mul, mul_assoc, ExteriorAlgebra.bivectorExp_mul_neg, mul_one] at this
  have hL_eq : P.spinorNullSpace ψ = L :=
    (Submodule.eq_of_le_of_finrank_le (P.le_spinorNullSpace_iff_mem_spinorAnnihilator.mpr hψ_ann)
      ((P.finrank_spinorNullSpace_le hline hψ_ne).trans_eq hdim.symm)).symm
  have hpure : P.IsPureSpinor ψ :=
    P.isPureSpinor_iff.mpr ⟨hψ_ne, inferInstance, by rw [hL_eq, hdim]⟩
  have hAnn_span : P.spinorAnnihilator L = K ∙ ψ := by
    refine le_antisymm (fun φ hφ ↦ ?_) (by rw [Submodule.span_singleton_le_iff_mem]; exact hψ_ann)
    let η := φ * ExteriorAlgebra.bivectorExp (-β)
    have hφ_eq : φ = η * ExteriorAlgebra.bivectorExp β := by simp [η, mul_assoc]
    obtain ⟨h_in, h_out⟩ := (hAnn_iff η).mp (hφ_eq ▸ hφ)
    rw [hφ_eq, eq_repr_smul_basis_of_occupation b s₀ η h_in h_out, smul_mul_assoc]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hpar := basis_mem_evenOdd_parity b s₀
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hpar
  change b.ExteriorAlgebra s₀ ∈ evenOdd 0 (if Even (Module.finrank K ↥U₀) then 0 else 1) at hpar
  rw [hU₀_dim] at hpar
  refine ⟨ψ, hpure, hL_eq, hAnn_span, fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · rw [ite_eq_left hev] at hpar; rw [mem_spinPlus]
    simpa using SetLike.mul_mem_graded hpar (ExteriorAlgebra.bivectorExp_mem_evenOdd_zero β)
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)] at hpar; rw [mem_spinMinus]
    simpa using SetLike.mul_mem_graded hpar (ExteriorAlgebra.bivectorExp_mem_evenOdd_zero β)

/-- **Spinor annihilator line dimension**: for every maximal (`finrank = finrank K P.W`) totally
`Q`-isotropic subspace `L ≤ V` (`P.line = ⊥`), `Module.finrank K (P.spinorAnnihilator L) = 1`. -/
theorem finrank_spinorAnnihilator_eq_one (hline : P.line = ⊥)
    {L : Submodule K V} (hL : Q.IsTotallyIsotropic L)
    (hdim : Module.finrank K L = Module.finrank K P.W) :
    Module.finrank K (P.spinorAnnihilator L) = 1 := by
  obtain ⟨ψ, hpure, -, hspan, -, -⟩ := P.exists_pureSpinor_of_isTotallyIsotropic hline hL hdim
  rw [hspan, finrank_span_singleton hpure.ne_zero]

/-- **Cartan–Weyl parity theorem**: over *any* field `K` (`P.line = ⊥`), every Cartan pure spinor
belongs to `spinPlus Q P` or `spinMinus Q P`. -/
theorem IsPureSpinor.mem_spinPlus_or_mem_spinMinus {P : SpinPolarizationData Q}
    {ψ : ExteriorAlgebra K P.W} (hpure : P.IsPureSpinor ψ) (hline : P.line = ⊥) :
    ψ ∈ spinPlus Q P ∨ ψ ∈ spinMinus Q P := by
  obtain ⟨ψ_L, -, -, hspan, hplus, hminus⟩ := P.exists_pureSpinor_of_isTotallyIsotropic hline
    (P.isTotallyIsotropic_spinorNullSpace hpure.ne_zero) hpure.finrank_spinorNullSpace
  have hmem : ψ ∈ P.spinorAnnihilator (P.spinorNullSpace ψ) :=
    P.le_spinorNullSpace_iff_mem_spinorAnnihilator.mp le_rfl
  rw [hspan, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rcases Nat.even_or_odd (Module.finrank K ↥(P.spinorNullSpace ψ ⊓ P.W)) with hev | hodd
  · exact Or.inl (hc ▸ Submodule.smul_mem _ c (hplus hev))
  · exact Or.inr (hc ▸ Submodule.smul_mem _ c (hminus hodd))

end GrassmannianAndParity

/-! ### 2. Automatic Low-Rank Purity in Ranks `2, 4, 6` -/

section LowRankPurity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- **Universal purity of `b.ExteriorAlgebra s₀ * bivectorExp β`**: for any finite linearly ordered
basis `b : Module.Basis κ K P.W`, any index subset `s₀ : Finset κ`, and any bivector
`β : ⋀[K]^2 P.W` (`P.line = ⊥`), `b.ExteriorAlgebra s₀ * ExteriorAlgebra.bivectorExp β` is pure. -/
theorem isPureSpinor_basis_mul_bivectorExp {κ : Type*} [Finite κ] [LinearOrder κ]
    (hline : P.line = ⊥) (b : Module.Basis κ K P.W) (s₀ : Finset κ) (β : ⋀[K]^2 P.W) :
    P.IsPureSpinor (b.ExteriorAlgebra s₀ * ExteriorAlgebra.bivectorExp β) := by
  classical
  let _ := Fintype.ofFinite κ
  set ψ := b.ExteriorAlgebra s₀ * ExteriorAlgebra.bivectorExp β
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ b.ExteriorAlgebra.ne_zero s₀ <| by
    have := congrArg (· * ExteriorAlgebra.bivectorExp (-β)) h0
    rwa [zero_mul, mul_assoc, ExteriorAlgebra.bivectorExp_mul_neg, mul_one] at this
  let u (k : κ) : P.W :=
    ExteriorAlgebra.ιInv (contractLeft (Q := 0) (b.coord k) (β : ExteriorAlgebra K P.W))
  let v (k : κ) : V :=
    if k ∈ s₀ then (b k : V) else -((u k : P.W) : V) + (P.dualVector b k : V)
  have hv_mem (k : κ) : v k ∈ P.spinorNullSpace ψ := by
    rw [mem_spinorNullSpace_iff]
    by_cases hk : k ∈ s₀
    · simp only [v, hk, ↓reduceIte, ψ, spinAction_ι_wedge, ← mul_assoc,
        TauCeti.ExteriorAlgebra.ι_mul_basis, zero_mul]
    · simp only [v, hk, ↓reduceIte, ψ]
      have huk : ExteriorAlgebra.ι K (u k) =
          contractLeft (Q := 0) (b.coord k) (β : ExteriorAlgebra K P.W) :=
        TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
          (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (b.coord k) β.2)
      rw [show -((u k : P.W) : V) + (P.dualVector b k : V) =
          ((-u k : P.W) : V) + (P.dualVector b k : V) by simp,
        spinAction_ι_add_coe, P.pairingEquiv_dualVector, map_neg, neg_mul,
        contractLeft_mul, TauCeti.ExteriorAlgebra.contractLeft_coord_basis, ite_eq_right hk,
        zero_mul, zero_add, ExteriorAlgebra.contractLeft_bivectorExp, ← huk,
        ← mul_assoc (involute _), ← ExteriorAlgebra.ι_mul_eq_involute_mul, ← mul_assoc,
        neg_add_cancel]
  have hv_li : LinearIndependent K (fun k : κ ↦ (⟨v k, hv_mem k⟩ : P.spinorNullSpace ψ)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hcV : ∑ k : κ, c k • v k = 0 := by
      simpa using congrArg (Subtype.val : P.spinorNullSpace ψ → V) hc
    have hc_out : ∀ k ∉ s₀, c k = 0 := by
      let pW' : V →ₗ[K] P.W' :=
        LinearMap.snd K P.W P.W' ∘ₗ LinearMap.fst K (P.W × P.W') P.line ∘ₗ
          P.decompositionEquiv.symm.toLinearMap
      have hprojW' : ∑ k : κ, c k • pW' (v k) = 0 := by
        simpa [map_sum, map_smul] using congrArg pW' hcV
      have hval (k : κ) : pW' (v k) = if k ∈ s₀ then 0 else P.dualBasis b k := by
        by_cases hk : k ∈ s₀
        · simp [v, hk, pW']
        · have h := P.decompositionEquiv_symm_apply (-u k) (P.dualVector b k) 0
          rw [ZeroMemClass.coe_zero, add_zero, NegMemClass.coe_neg] at h
          simp [v, hk, pW', h]
      simp_rw [hval] at hprojW'
      have hlin := Fintype.linearIndependent_iff.mp (P.dualBasis b).linearIndependent
        (fun k ↦ if k ∈ s₀ then 0 else c k) (by simpa [ite_smul] using hprojW')
      intro k hk; simpa [hk] using hlin k
    have hcW : ∑ k : κ, (if k ∈ s₀ then c k else 0) • b k = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcV
      by_cases hk : k ∈ s₀
      · simp [v, hk]
      · simp [hk, hc_out k hk]
    intro k
    by_cases hk : k ∈ s₀
    · simpa [hk] using Fintype.linearIndependent_iff.mp b.linearIndependent _ hcW k
    · exact hc_out k hk
  exact P.isPureSpinor_iff.mpr ⟨hψ_ne, inferInstance,
    le_antisymm (P.finrank_spinorNullSpace_le hline hψ_ne)
      (Module.finrank_eq_card_basis b ▸ hv_li.fintype_card_le_finrank)⟩

private noncomputable def extendFinBasis {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {m : ℕ} {u : Fin m → W} (hli : LinearIndependent K u) :
    Module.Basis (Fin (m + Module.finrank K ↥(Submodule.exists_isCompl
      (Submodule.span K (Set.range u))).choose)) K W :=
  let U₀ := Submodule.span K (Set.range u)
  let hU := (Submodule.exists_isCompl U₀).choose_spec
  (((Module.Basis.span hli).prod (Module.finBasis K _)).map
    (U₀.prodEquivOfIsCompl _ hU)).reindex finSumFinEquiv

private lemma extendFinBasis_castAdd {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {m : ℕ} {u : Fin m → W} (hli : LinearIndependent K u) (i : Fin m) :
    extendFinBasis hli (Fin.castAdd _ i) = u i := by
  simp [extendFinBasis, Module.Basis.prod_apply]

/-- Every nonzero vector `w ∈ P.W` (`w ≠ 0`) defines a pure spinor `ι K w ∈ spinMinus Q P` when
`P.line = ⊥`. -/
theorem isPureSpinor_ι (hline : P.line = ⊥) {w : P.W} (hw : w ≠ 0) :
    P.IsPureSpinor (ExteriorAlgebra.ι K w) := by
  have hli : LinearIndependent K ![w] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hw
  let b := extendFinBasis hli
  have hψ : ExteriorAlgebra.ι K w =
      b.ExteriorAlgebra {Fin.castAdd _ 0} * ExteriorAlgebra.bivectorExp 0 := by
    rw [ExteriorAlgebra.bivectorExp_zero, mul_one, TauCeti.ExteriorAlgebra.basis_singleton,
      extendFinBasis_castAdd]; rfl
  rw [hψ]; exact P.isPureSpinor_basis_mul_bivectorExp hline b {Fin.castAdd _ 0} 0

/-- Every nonzero decomposable wedge `ι K u * ι K v` (`u, v : P.W`) is a pure spinor when
`P.line = ⊥`. -/
theorem isPureSpinor_ι_mul_ι (hline : P.line = ⊥) {u v : P.W}
    (huv : ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v ≠ 0) :
    P.IsPureSpinor (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) := by
  have hli : LinearIndependent K ![u, v] :=
    (_root_.exteriorPower.ιMulti_ne_zero_iff ![u, v]).mp fun h0 ↦ huv <| by
      simpa [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail] using
        congrArg (Subtype.val : ⋀[K]^2 P.W → ExteriorAlgebra K P.W) h0
  let m := Module.finrank K ↥(Submodule.exists_isCompl
    (Submodule.span K (Set.range ![u, v]))).choose
  let b : Module.Basis (Fin (2 + m)) K P.W := extendFinBasis hli
  let i₀ : Fin (2 + m) := Fin.castAdd m 0
  let i₁ : Fin (2 + m) := Fin.castAdd m 1
  have hlt : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
  have hb0 : b i₀ = u := extendFinBasis_castAdd hli 0
  have hb1 : b i₁ = v := extendFinBasis_castAdd hli 1
  have hψ : ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v =
      b.ExteriorAlgebra {i₀, i₁} * ExteriorAlgebra.bivectorExp 0 := by
    rw [ExteriorAlgebra.bivectorExp_zero, mul_one, TauCeti.ExteriorAlgebra.basis_pair b hlt,
      hb0, hb1]
  rw [hψ]; exact P.isPureSpinor_basis_mul_bivectorExp hline b {i₀, i₁} 0

/-- Degree-`d` projection of an element of `evenOdd 0 i` vanishes when `(d : ZMod 2) ≠ i`. -/
theorem proj_eq_zero_of_mem_evenOdd {R' W : Type*} [CommRing R'] [AddCommGroup W]
    [Module R' W] {i : ZMod 2} {x : ExteriorAlgebra R' W}
    (hx : x ∈ evenOdd (0 : QuadraticForm R' W) i) :
    ∀ {d : ℕ}, (d : ZMod 2) ≠ i → TauCeti.exteriorPower.proj R' W d x = 0 := by
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    intro d hd
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i with rfl | rfl
    · have hv0 : v ∈ ⋀[R']^0 W := by
        change v ∈ LinearMap.range (CliffordAlgebra.ι 0) ^ 0 at hv; simpa using hv
      exact Subtype.ext ((TauCeti.exteriorPower.coe_proj_of_mem hv0).trans
        (ite_eq_right fun h ↦ hd (by subst h; rfl)))
    · exact Subtype.ext ((TauCeti.exteriorPower.coe_proj_of_mem (hv : v ∈ ⋀[R']^1 W)).trans
        (ite_eq_right fun h ↦ hd (by subst h; rfl)))
  | add a b _ _ iha ihb => intro d hd; simp [iha hd, ihb hd]
  | ι_mul_ι_mul m₁ m₂ z _ ih =>
    intro d hd
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, show CliffordAlgebra.ι 0 m₁ * CliffordAlgebra.ι 0 m₂ * z =
      ExteriorAlgebra.ι R' m₁ * (ExteriorAlgebra.ι R' m₂ * z) from mul_assoc _ _ _,
      ExteriorAlgebra.coe_proj_ι_mul]
    rcases d with _ | d₁
    · simp
    · rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, ExteriorAlgebra.coe_proj_ι_mul]
      rcases d₁ with _ | d₂
      · simp
      · rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
        have hd2 : ((d₂ : ℕ) : ZMod 2) ≠ i := fun hc ↦ hd <| by
          have h2 : ((d₂ + 1 + 1 : ℕ) : ZMod 2) = (d₂ : ZMod 2) := by
            push_cast; generalize (d₂ : ZMod 2) = c; revert c; decide
          exact h2.trans hc
        rw [ih hd2, ZeroMemClass.coe_zero, mul_zero, mul_zero]

/-- When `finrank R' W ≤ n`, `x : ExteriorAlgebra R' W` equals the sum of its projections `≤ n`. -/
theorem eq_sum_proj_of_finrank_le {R' W : Type*} [CommRing R']
    [AddCommGroup W] [Module R' W] [Module.Free R' W] [Module.Finite R' W]
    {n : ℕ} (hn : Module.finrank R' W ≤ n) (x : ExteriorAlgebra R' W) :
    x = ∑ d ∈ Finset.range (n + 1),
      (TauCeti.exteriorPower.proj R' W d x : ExteriorAlgebra R' W) := by
  induction x using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[R']^i W) with
  | zero => simp
  | add a b iha ihb =>
    conv_lhs => rw [iha, ihb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [map_add, Submodule.coe_add]
  | homogeneous hx =>
    rename_i i
    by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single i]
      · rw [TauCeti.exteriorPower.coe_proj_of_mem hx.2, ite_eq_left rfl]
      · intro d _ hdi; rw [TauCeti.exteriorPower.coe_proj_of_mem hx.2, ite_eq_right hdi.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · have hx0 : hx.1 = 0 := ZeroMemClass.coe_eq_zero.mpr
        (_root_.exteriorPower.eq_zero_of_finrank_lt i (by omega) hx)
      rw [hx0]; simp

/-- Top-degree element `z : ⋀[R']^l W` equals `b.topIntegral z • b.ExteriorAlgebra Finset.univ`. -/
theorem coe_eq_topIntegral_smul_basis_univ {R' W : Type*} [CommRing R'] [AddCommGroup W]
    [Module R' W] {l : ℕ} (b : Module.Basis (Fin l) R' W) (z : ⋀[R']^l W) :
    (z : ExteriorAlgebra R' W) =
      b.topIntegral (z : ExteriorAlgebra R' W) • b.ExteriorAlgebra Finset.univ := by
  let s_univ : Set.powersetCard (Fin l) l :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (Fintype.card_fin l)⟩
  have hz : (z : ExteriorAlgebra R' W) =
      (b.exteriorPower l).repr z s_univ • b.ExteriorAlgebra Finset.univ := by
    conv_lhs => rw [← (b.exteriorPower l).sum_repr z]
    rw [Submodule.coe_sum, Finset.sum_eq_single s_univ]
    · rw [Submodule.coe_smul_of_tower, ← _root_.ExteriorAlgebra.basis_eq_coe_basis b s_univ]
    · intro t _ hne
      have ht_card : t.1.card = Fintype.card (Fin l) := by
        simp [Set.powersetCard.mem_iff.mp t.2]
      exact absurd (Subtype.ext (Finset.eq_univ_of_card t.1 ht_card)) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htop : b.topIntegral (z : ExteriorAlgebra R' W) = (b.exteriorPower l).repr z s_univ := by
    rw [hz, map_smul, b.topIntegral_basis_univ, smul_eq_mul, mul_one]
  rw [htop, ← hz]

private lemma exists_ιMulti_two_of_finrank_le_three {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hW : Module.finrank K W ≤ 3) (β : ⋀[K]^2 W) :
    ∃ u v : W, _root_.exteriorPower.ιMulti K 2 ![u, v] = β := by
  let b := Module.finBasis K W
  let b4 : Module.Basis (Fin 4) K (Fin 4 → K) := Pi.basisFun K (Fin 4)
  let emb : Fin (Module.finrank K W) ↪ Fin 4 :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hW)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let f : W →ₗ[K] (Fin 4 → K) := b.constr K fun i ↦ b4 (emb i)
  let g : (Fin 4 → K) →ₗ[K] W :=
    b4.constr K fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ emb i = j), b i
  have hgf : g.comp f = LinearMap.id := b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, f, g, Module.Basis.constr_basis, LinearMap.id_apply]
    rw [Finset.sum_eq_single i]
    · intro i' hi' hne; exact absurd (emb.injective (Finset.mem_filter.mp hi').2) hne
    · intro hi
      have hmem : i ∈ Finset.univ.filter (fun i' ↦ emb i' = emb i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      exact absurd hmem hi
  have hcoord3 (x : W) : b4.coord 3 (f x) = 0 := by
    change (b4.coord 3 ∘ₗ f) x = (0 : W →ₗ[K] K) x
    exact LinearMap.congr_fun (b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, f, Module.Basis.constr_basis, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, LinearMap.zero_apply]
      exact ite_eq_right fun hc ↦ by
        have hval : i.val = 3 := congrArg Fin.val hc
        have := i.isLt; omega) x
  have hc3 (i : Fin 4) (h : i < 3) :
      b4.bivectorCoord i 3 h (_root_.exteriorPower.map 2 f β) = 0 := by
    change (b4.bivectorCoord i 3 h ∘ₗ _root_.exteriorPower.map 2 f) β = (0 : ⋀[K]^2 W →ₗ[K] K) β
    exact LinearMap.congr_fun (_root_.exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
      simp [b4.bivectorCoord_ιMulti, _root_.exteriorPower.map_apply_ιMulti, hcoord3]) β
  have hPf : b4.pluckerQuadraticForm (_root_.exteriorPower.map 2 f β) = 0 := by
    rw [b4.pluckerQuadraticForm_apply, hc3 2 (by decide), hc3 1 (by decide), hc3 0 (by decide)]
    ring
  obtain ⟨u', v', huv⟩ := (b4.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero _).mpr hPf
  refine ⟨g u', g v', ?_⟩
  have hg_uv := congrArg (_root_.exteriorPower.map 2 g) huv
  have hgf_map : _root_.exteriorPower.map 2 g (_root_.exteriorPower.map 2 f β) = β := by
    change (_root_.exteriorPower.map 2 g ∘ₗ _root_.exteriorPower.map 2 f) β = β
    rw [← _root_.exteriorPower.map_comp (g := g) (f := f), hgf, _root_.exteriorPower.map_id,
      LinearMap.id_apply]
  rw [_root_.exteriorPower.map_apply_ιMulti, hgf_map] at hg_uv
  convert hg_uv using 2; ext i; fin_cases i <;> rfl

private lemma bivectorExp_of_finrank_le_three (hW : Module.finrank K P.W ≤ 3) (β : ⋀[K]^2 P.W) :
    ExteriorAlgebra.bivectorExp β = 1 + (β : ExteriorAlgebra K P.W) := by
  have he := eq_sum_proj_of_finrank_le hW (ExteriorAlgebra.bivectorExp β)
  have h3 := proj_eq_zero_of_mem_evenOdd (ExteriorAlgebra.bivectorExp_mem_evenOdd_zero β)
    (d := 3) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ExteriorAlgebra.coe_proj_zero, ExteriorAlgebra.algebraMapInv_bivectorExp, map_one,
    ExteriorAlgebra.proj_one_bivectorExp, ExteriorAlgebra.proj_two_bivectorExp, h3] at he
  simpa using he

/-- **Automatic even half-spinor purity in ranks `2, 4, 6` (`finrank K P.W ≤ 3`)**: over *any* field
`K` (`P.line = ⊥`), if `Module.finrank K P.W ≤ 3`, then *every* nonzero even half-spinor
`ψ ∈ spinPlus Q P` is a Cartan pure spinor. -/
theorem isPureSpinor_of_mem_spinPlus_of_finrank_le_three (hline : P.line = ⊥)
    (hW : Module.finrank K P.W ≤ 3) {ψ : ExteriorAlgebra K P.W}
    (hψ : ψ ∈ spinPlus Q P) (hne : ψ ≠ 0) : P.IsPureSpinor ψ := by
  have hev := (mem_spinPlus P).mp hψ
  have hdec := eq_sum_proj_of_finrank_le hW ψ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ExteriorAlgebra.coe_proj_zero, proj_eq_zero_of_mem_evenOdd hev (d := 1) (by decide),
    proj_eq_zero_of_mem_evenOdd hev (d := 3) (by decide)] at hdec
  simp only [ZeroMemClass.coe_zero, add_zero] at hdec
  set c₀ := ExteriorAlgebra.algebraMapInv ψ
  set β := TauCeti.exteriorPower.proj K P.W 2 ψ
  by_cases hc₀ : c₀ ≠ 0
  · have hψ_eq : ψ = c₀ • ExteriorAlgebra.bivectorExp (c₀⁻¹ • β) := by
      rw [bivectorExp_of_finrank_le_three P hW, smul_add, ← Algebra.algebraMap_eq_smul_one,
        Submodule.coe_smul_of_tower, smul_inv_smul₀ hc₀]
      exact hdec
    rw [hψ_eq]; exact (P.isPureSpinor_bivectorExp hline (c₀⁻¹ • β)).smul hc₀
  · push Not at hc₀; rw [hc₀, map_zero, zero_add] at hdec
    obtain ⟨u, v, huv⟩ := exists_ιMulti_two_of_finrank_le_three hW β
    have hψ_uv : ψ = ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v := by
      simpa [← hdec, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail] using
        congrArg (Subtype.val : ⋀[K]^2 P.W → ExteriorAlgebra K P.W) huv.symm
    rw [hψ_uv] at hne ⊢; exact P.isPureSpinor_ι_mul_ι hline hne

/-- **Automatic odd half-spinor purity in ranks `2, 4, 6` (`finrank K P.W ≤ 3`)**: over *any* field
`K` (`P.line = ⊥`), if `Module.finrank K P.W ≤ 3`, then *every* nonzero odd half-spinor
`ψ ∈ spinMinus Q P` is a Cartan pure spinor. -/
theorem isPureSpinor_of_mem_spinMinus_of_finrank_le_three (hline : P.line = ⊥)
    (hW : Module.finrank K P.W ≤ 3) {ψ : ExteriorAlgebra K P.W}
    (hψ : ψ ∈ spinMinus Q P) (hne : ψ ≠ 0) : P.IsPureSpinor ψ := by
  have hodd := (mem_spinMinus P).mp hψ
  have hdec := eq_sum_proj_of_finrank_le hW ψ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    proj_eq_zero_of_mem_evenOdd hodd (d := 0) (by decide),
    proj_eq_zero_of_mem_evenOdd hodd (d := 2) (by decide)] at hdec
  simp only [ZeroMemClass.coe_zero, zero_add, add_zero] at hdec
  set ω₁ := TauCeti.exteriorPower.proj K P.W 1 ψ
  set ω₃ := TauCeti.exteriorPower.proj K P.W 3 ψ
  rw [← TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one ω₁.2] at hdec
  set w : P.W := ExteriorAlgebra.ιInv (ω₁ : ExteriorAlgebra K P.W)
  by_cases hω₃ : ω₃ = 0
  · rw [hω₃, ZeroMemClass.coe_zero, add_zero] at hdec
    rw [hdec]; exact P.isPureSpinor_ι hline fun hw0 ↦ hne (by simp [hdec, hw0])
  · have hdim3 : Module.finrank K P.W = 3 := by
      by_contra hne3; exact hω₃ (_root_.exteriorPower.eq_zero_of_finrank_lt 3 (by omega) ω₃)
    by_cases hw0 : w = 0
    · rw [hw0, map_zero, zero_add] at hdec
      let b : Module.Basis (Fin 3) K P.W := Module.finBasisOfFinrankEq K P.W hdim3
      rw [coe_eq_topIntegral_smul_basis_univ b ω₃] at hdec
      rw [hdec]
      exact (P.isPureSpinor_basis_univ hline b).smul fun hc0 ↦ hne (by simp [hdec, hc0])
    · have hli : LinearIndependent K ![w] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hw0
      let b0 := extendFinBasis hli
      have hm2 : 1 + Module.finrank K ↥(Submodule.exists_isCompl
          (Submodule.span K (Set.range ![w]))).choose = 3 := by
        simpa [hdim3] using (Module.finrank_eq_card_basis b0).symm
      let b : Module.Basis (Fin 3) K P.W := b0.reindex (finCongr hm2)
      have hb0 : b 0 = w := by
        rw [Module.Basis.reindex_apply,
          show (finCongr hm2).symm 0 = Fin.castAdd _ 0 by ext; rfl, extendFinBasis_castAdd]
        rfl
      let c := b.topIntegral (ω₃ : ExteriorAlgebra K P.W)
      have huniv : b.ExteriorAlgebra Finset.univ =
          ExteriorAlgebra.ι K (b 0) * (ExteriorAlgebra.ι K (b 1) * ExteriorAlgebra.ι K (b 2)) := by
        have h2 := TauCeti.ExteriorAlgebra.ι_mul_basis b 0 {1, 2}
        have hnot : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
        have hins : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = Finset.univ := by decide
        have hsgn : TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 3) Finset.univ = 1 := by
          rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]; decide
        rw [ite_eq_right hnot, hins, hsgn, one_smul,
          TauCeti.ExteriorAlgebra.basis_pair b (by decide)] at h2
        exact h2.symm
      let β' : ⋀[K]^2 P.W := c • _root_.exteriorPower.ιMulti K 2 ![b 1, b 2]
      have hexp : ExteriorAlgebra.bivectorExp β' =
          1 + c • (ExteriorAlgebra.ι K (b 1) * ExteriorAlgebra.ι K (b 2)) := by
        simpa [β', ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail] using
          bivectorExp_of_finrank_le_three P hW β'
      have hψ_prod : ψ = b.ExteriorAlgebra {0} * ExteriorAlgebra.bivectorExp β' := by
        rw [TauCeti.ExteriorAlgebra.basis_singleton, hexp, mul_add, mul_one, mul_smul_comm,
          hdec, coe_eq_topIntegral_smul_basis_univ b ω₃, huniv, hb0]
      rw [hψ_prod]; exact P.isPureSpinor_basis_mul_bivectorExp hline b {0} β'

end LowRankPurity

end TauCeti.SpinPolarizationData
