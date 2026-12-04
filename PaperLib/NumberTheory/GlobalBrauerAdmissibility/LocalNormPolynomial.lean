module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherLocal
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Maximal-Subfield Embeddings and Weil's Local Irreducible Polynomial Lemma

This module establishes three foundational local and algebraic ingredients for reduced norms in
central simple algebras:

1. **Maximal-subfield embedding into arbitrary central simple algebras**:
   `Algebra.nonempty_algHom_of_finrank_eq_deg_of_isSplittingField` and
   `Algebra.exists_algHom_and_finrank_eq_deg_iff` prove that a field extension `L / K` of degree
   `deg K A` embeds `K`-linearly into a finite-dimensional central simple `K`-algebra `A` if and
   only if `L` splits `A`.
2. **Weil's local irreducible polynomial lemma**:
   `Algebra.exists_monic_irreducible_natDegree_eq_and_coeff_zero_eq` constructs, over any
   nonarchimedean local field `E`, a monic polynomial `f : 𝒪[E][X]` of any prescribed degree
   `n ≥ 1` and any prescribed nonzero constant coefficient `c : 𝒪[E]` whose image in `E[X]` is
   irreducible.
3. **Local irreducibility stability under `v`-adic perturbation**:
   `Algebra.exists_irreducible_perturbation_bound` proves that irreducibility of a monic integral
   polynomial over a characteristic-zero nonarchimedean local field `E` is preserved under
   sufficiently small `𝓂[E]`-adic perturbations of its coefficients.

## Main declarations

* `Algebra.nonempty_algHom_of_finrank_eq_deg_of_isSplittingField`,
  `Algebra.exists_algHom_and_finrank_eq_deg_iff`
* `Algebra.exists_monic_irreducible_natDegree_eq_and_coeff_zero_eq`
* `Algebra.exists_irreducible_perturbation_bound`

## Source correspondence

* A. Weil, *Basic Number Theory*, 3rd ed., Springer, 1974, Chapter IX, §1 and Chapter XI, §3,
  Lemma 2.
* I. Reiner, *Maximal Orders*, Academic Press, 1975, Chapter 1, §7 and Chapter 7, §33.
-/

public section

open Module Polynomial IsDedekindDomain
open TauCeti TauCeti.Algebra
open scoped TensorProduct ValuativeRel IsLocalRing IntermediateField

namespace Algebra

/-! ### Part 1: Maximal-Subfield Embedding into Arbitrary Central Simple Algebras -/

section MaximalSubfieldEmbedding

private lemma smul_includeRight_matrix_col
    {K L R E : Type*} [Field K] [Field L] [_root_.Algebra K L]
    [Ring R] [_root_.Algebra K R] [DivisionRing E] [_root_.Algebra L E]
    [_root_.Algebra K E] [IsScalarTower K L E]
    {r : ℕ} (e : L ⊗[K] R ≃ₐ[L] Matrix (Fin r) (Fin r) E)
    (k : K) (v : Fin r → E) :
    (e ((Algebra.TensorProduct.includeRight : R →ₐ[K] L ⊗[K] R) (algebraMap K R k))) • v =
      k • v := by
  have hinc : (Algebra.TensorProduct.includeRight : R →ₐ[K] L ⊗[K] R) (algebraMap K R k) =
      algebraMap L (L ⊗[K] R) (algebraMap K L k) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (L ⊗[K] R)]
  rw [hinc, AlgEquiv.commutes, algebraMap_smul]
  ext i
  simp only [Pi.smul_apply]
  rw [← IsScalarTower.algebraMap_smul L k (v i)]

/-- **Maximal-subfield embedding into a central simple algebra**: if `L / K` is a field extension
of degree `deg K A` that splits a finite-dimensional central simple `K`-algebra `A`, then `L`
embeds into `A` as a `K`-subalgebra. -/
theorem nonempty_algHom_of_finrank_eq_deg_of_isSplittingField
    (K L A : Type*) [Field K] [Field L] [_root_.Algebra K L]
    [Ring A] [_root_.Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hdeg : finrank K L = deg K A) (hsplit : TauCeti.Algebra.IsSplittingField K A L) :
    Nonempty (L →ₐ[K] A) := by
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (hdeg.symm ▸ deg_pos K A)
  obtain ⟨k, hk, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨eA⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  have hdegA : deg K A = k * deg K D := deg_eq_mul_deg_of_algEquiv_matrix eA
  have hsplitD : TauCeti.Algebra.IsSplittingField K D L := by
    have hsplitMat : TauCeti.Algebra.IsSplittingField K (Matrix (Fin k) (Fin k) D) L :=
      TauCeti.Algebra.IsSplittingField.of_algEquiv K A L eA hsplit
    have h1 : TauCeti.Algebra.index L (L ⊗[K] D) = 1 := by
      have h1Mat : TauCeti.Algebra.index L (L ⊗[K] Matrix (Fin k) (Fin k) D) = 1 :=
        (isSplittingField_self_iff_index_eq_one L _).mp
          ((isSplittingField_baseChange_self_iff K _ L).mpr hsplitMat)
      let eMat : L ⊗[K] Matrix (Fin k) (Fin k) D ≃ₐ[L] Matrix (Fin k) (Fin k) (L ⊗[K] D) :=
        matrixCoeffBaseChangeAlgEquiv K L (Fin k) D
      rwa [index_eq_of_algEquiv eMat, index_matrix] at h1Mat
    exact (isSplittingField_baseChange_self_iff K D L).mp
      ((isSplittingField_self_iff_index_eq_one L (L ⊗[K] D)).mpr h1)
  have hsplitDop : TauCeti.Algebra.IsSplittingField K Dᵐᵒᵖ L := by
    have h1 : TauCeti.Algebra.index L (L ⊗[K] D) = 1 :=
      (isSplittingField_self_iff_index_eq_one L (L ⊗[K] D)).mp
        ((isSplittingField_baseChange_self_iff K D L).mpr hsplitD)
    have h1op : TauCeti.Algebra.index L (L ⊗[K] Dᵐᵒᵖ) = 1 := by
      rw [index_eq_of_algEquiv (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv K L D),
        PaperLib.Algebra.index_mulOpposite, h1]
    exact (isSplittingField_baseChange_self_iff K Dᵐᵒᵖ L).mp
      ((isSplittingField_self_iff_index_eq_one L (L ⊗[K] Dᵐᵒᵖ)).mpr h1op)
  obtain ⟨eLDop⟩ := (isSplittingField_iff_deg K Dᵐᵒᵖ L).mp hsplitDop
  set d := deg K Dᵐᵒᵖ
  have hd_eq : d = deg K D :=
    deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K).finrank_eq.symm
  let V := Fin d → L
  let φDop : Dᵐᵒᵖ →+* Matrix (Fin d) (Fin d) L :=
    eLDop.toRingHom.comp (Algebra.TensorProduct.includeRight : Dᵐᵒᵖ →ₐ[K] L ⊗[K] Dᵐᵒᵖ).toRingHom
  let _ : Module Dᵐᵒᵖ V := Module.compHom V φDop
  have hsmulK (c : K) (v : V) : (algebraMap K Dᵐᵒᵖ c) • v = c • v :=
    smul_includeRight_matrix_col eLDop c v
  have _ : IsScalarTower K Dᵐᵒᵖ V := ⟨fun c x v ↦ by
    change φDop (c • x) • v = c • (φDop x • v)
    rw [_root_.Algebra.smul_def, map_mul, mul_smul]
    exact hsmulK c (φDop x • v)⟩
  have _ : SMulCommClass Dᵐᵒᵖ K V := SMulCommClass.symm K Dᵐᵒᵖ V
  have _ : FiniteDimensional K V := inferInstance
  have hfinDopV : finrank Dᵐᵒᵖ V = k := by
    have h1 : finrank K Dᵐᵒᵖ * finrank Dᵐᵒᵖ V = finrank K V := finrank_mul_finrank K Dᵐᵒᵖ V
    have h2 : finrank K V = finrank K Dᵐᵒᵖ * k := by
      calc finrank K (Fin d → L)
          = d * finrank K L := by
              rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
        _ = deg K D * (k * deg K D) := by rw [hd_eq, hdeg, hdegA]
        _ = (deg K D ^ 2) * k := by ring
        _ = finrank K D * k := by rw [deg_sq K D]
        _ = finrank K Dᵐᵒᵖ * k := by rw [(MulOpposite.opLinearEquiv K).finrank_eq]
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1
  have _ : Module.Finite Dᵐᵒᵖ V :=
    Module.finite_of_finrank_pos (hfinDopV ▸ Nat.pos_of_ne_zero hk.ne)
  let bV : Module.Basis (Fin k) Dᵐᵒᵖ V := Module.finBasisOfFinrankEq Dᵐᵒᵖ V hfinDopV
  let lAct (l : L) : V →ₗ[Dᵐᵒᵖ] V :=
    { toFun := fun v ↦ l • v
      map_add' := fun u v ↦ smul_add l u v
      map_smul' := fun x v ↦ by
        change l • (φDop x • v) = φDop x • (l • v)
        exact smul_comm l (φDop x) v }
  let lToEnd : L →ₐ[K] Module.End Dᵐᵒᵖ V :=
    { toFun := lAct
      map_one' := LinearMap.ext fun v ↦ one_smul L v
      map_mul' := fun x y ↦ LinearMap.ext fun v ↦ mul_smul x y v
      map_zero' := LinearMap.ext fun v ↦ zero_smul L v
      map_add' := fun x y ↦ LinearMap.ext fun v ↦ add_smul x y v
      commutes' := fun c ↦ LinearMap.ext fun v ↦ funext fun i ↦
        IsScalarTower.algebraMap_smul L c (v i) }
  let endToMat : Module.End Dᵐᵒᵖ V →ₐ[K] Matrix (Fin k) (Fin k) D :=
    { toFun := fun T i j ↦ (bV.repr (T (bV j)) i).unop
      map_one' := by
        ext i j
        change (bV.repr (bV j) i).unop = (1 : Matrix (Fin k) (Fin k) D) i j
        rw [bV.repr_self, Finsupp.single_apply, Matrix.one_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      map_mul' := fun T₁ T₂ ↦ by
        ext i j
        have hT₂ : T₂ (bV j) = ∑ m : Fin k, bV.repr (T₂ (bV j)) m • bV m :=
          (bV.sum_repr (T₂ (bV j))).symm
        change (bV.repr (T₁ (T₂ (bV j))) i).unop =
          (∑ m : Fin k, (bV.repr (T₁ (bV m)) i).unop * (bV.repr (T₂ (bV j)) m).unop)
        conv_lhs => rw [hT₂]
        rw [map_sum, map_sum, ← Finsupp.lapply_apply (R := Dᵐᵒᵖ), map_sum,
          show ∀ s : Dᵐᵒᵖ, s.unop = MulOpposite.opAddEquiv.symm s from fun _ ↦ rfl, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change (bV.repr (T₁ ((bV.repr (T₂ (bV j)) m) • bV m)) i).unop =
          (bV.repr (T₁ (bV m)) i).unop * (bV.repr (T₂ (bV j)) m).unop
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, MulOpposite.unop_mul]
      map_zero' := by
        ext i j
        change (bV.repr (0 : V) i).unop = 0
        have h0 : bV.repr (0 : V) = 0 := LinearEquiv.map_zero bV.repr
        rw [h0, Finsupp.zero_apply, MulOpposite.unop_zero]
      map_add' := fun T₁ T₂ ↦ by
        ext i j
        change (bV.repr (T₁ (bV j) + T₂ (bV j)) i).unop =
          (bV.repr (T₁ (bV j)) i).unop + (bV.repr (T₂ (bV j)) i).unop
        rw [map_add, Finsupp.add_apply, MulOpposite.unop_add]
      commutes' := fun c ↦ by
        ext i j
        change (bV.repr (c • bV j) i).unop = algebraMap K (Matrix (Fin k) (Fin k) D) c i j
        rw [← hsmulK c (bV j), map_smul, bV.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
        by_cases hij : j = i
        · subst hij; simp [MulOpposite.algebraMap_apply]
        · simp [hij, Ne.symm hij] }
  exact ⟨(eA.symm.toAlgHom.comp endToMat).comp lToEnd⟩

/-- **Maximal-subfield embedding characterization for central simple algebras**: a field extension
`L / K` embeds into `A` with `[L : K] = deg K A` if and only if `[L : K] = deg K A` and `L` splits
`A`. -/
theorem exists_algHom_and_finrank_eq_deg_iff
    (K L A : Type*) [Field K] [Field L] [_root_.Algebra K L]
    [Ring A] [_root_.Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    (∃ _ : L →ₐ[K] A, finrank K L = deg K A) ↔
      finrank K L = deg K A ∧ TauCeti.Algebra.IsSplittingField K A L :=
  ⟨fun ⟨f, hdeg⟩ ↦ ⟨hdeg, isSplittingField_of_finrank_eq_deg f hdeg⟩,
   fun ⟨hdeg, hsplit⟩ ↦
     ⟨(nonempty_algHom_of_finrank_eq_deg_of_isSplittingField K L A hdeg hsplit).some, hdeg⟩⟩

end MaximalSubfieldEmbedding

/-! ### Part 2: Weil's Local Irreducible Polynomial Lemma and Perturbation Stability -/

section WeilLocalLemma

private lemma sum_pow_proper_divisors_lt {q d : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) :
    ∑ m ∈ (Finset.Ico 1 d).filter (· ∣ d), q ^ m < (q ^ d - 1) / (q - 1) := by
  have hsub : (Finset.Ico 1 d).filter (· ∣ d) ⊆ Finset.Ico 1 (d / 2 + 1) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_Ico]
    obtain ⟨⟨hm1, hmd⟩, k, hmk⟩ := hm
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    exact ⟨hm1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith))⟩
  have hle1 : ∑ m ∈ (Finset.Ico 1 d).filter (· ∣ d), q ^ m ≤
      ∑ m ∈ Finset.range (d / 2 + 1), q ^ m - 1 := by
    have hmono : ∑ m ∈ (Finset.Ico 1 d).filter (· ∣ d), q ^ m ≤
        ∑ m ∈ Finset.Ico 1 (d / 2 + 1), q ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    have hsplit : ∑ m ∈ Finset.range (d / 2 + 1), q ^ m =
        1 + ∑ m ∈ Finset.Ico 1 (d / 2 + 1), q ^ m := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), pow_zero]
    omega
  have hgeom1 : ∑ m ∈ Finset.range (d / 2 + 1), q ^ m = (q ^ (d / 2 + 1) - 1) / (q - 1) :=
    Nat.geomSum_eq hq (d / 2 + 1)
  have hgeom2 : ∑ m ∈ Finset.range d, q ^ m = (q ^ d - 1) / (q - 1) :=
    Nat.geomSum_eq hq d
  have hexp : d / 2 + 1 ≤ d - 1 := by omega
  have hstrict : ∑ m ∈ Finset.range (d / 2 + 1), q ^ m ≤ ∑ m ∈ Finset.range (d - 1), q ^ m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hexp) fun _ _ _ ↦ Nat.zero_le _
  have hlast : ∑ m ∈ Finset.range d, q ^ m =
      ∑ m ∈ Finset.range (d - 1), q ^ m + q ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ]
  have hpow_pos : 2 ≤ q ^ (d - 1) := by
    calc 2 ≤ q ^ 1 := by simpa using hq
      _ ≤ q ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Over finite fields `K' / k` of degree `d`, every unit `u : kˣ` is the norm of a primitive
element generating `K'` over `k`. -/
private lemma exists_primitive_norm_eq_finiteField
    (k K' : Type*) [Field k] [Field K'] [Finite k] [Finite K'] [_root_.Algebra k K'] (u : kˣ) :
    ∃ w : K'ˣ, _root_.Algebra.norm k (w : K') = (u : k) ∧ k⟮(w : K')⟯ = ⊤ := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype K' := Fintype.ofFinite K'
  set d := finrank k K' with hd_def
  have hd_pos : 0 < d := Module.finrank_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
  · have hd1' : finrank k K' = 1 := hd_def.symm.trans hd1.symm
    let w₁ : K'ˣ := Units.map (algebraMap k K').toMonoidHom u
    refine ⟨w₁, ?_, ?_⟩
    · change _root_.Algebra.norm k (algebraMap k K' (u : k)) = (u : k)
      rw [_root_.Algebra.norm_algebraMap, hd1', pow_one]
    · apply IntermediateField.eq_of_le_of_finrank_eq le_top
      rw [IntermediateField.finrank_top', hd1']
      exact le_antisymm (hd1' ▸ Submodule.finrank_le k⟮(w₁ : K')⟯.toSubmodule) Module.finrank_pos
  set q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcardK' : Fintype.card K' = q ^ d := Module.card_eq_pow_finrank
  let normHom : K'ˣ →* kˣ := Units.map (_root_.Algebra.norm k (S := K'))
  have hsurj : Function.Surjective normHom := FiniteField.unitsMap_norm_surjective k K'
  have hcard_ker : Nat.card normHom.ker = (q ^ d - 1) / (q - 1) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup normHom.ker
    have hquot : Nat.card (K'ˣ ⧸ normHom.ker) = q - 1 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective normHom hsurj).toEquiv,
        Nat.card_units, Nat.card_eq_fintype_card]
    have htot : Nat.card K'ˣ = q ^ d - 1 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hcardK']
    rw [htot, hquot] at hmul
    exact (Nat.div_eq_of_eq_mul_right (by omega) hmul).symm
  obtain ⟨w₀, hw₀⟩ := hsurj u
  let fiber : Set K' := (fun z : normHom.ker ↦ ((w₀ * z.1 : K'ˣ) : K')) '' Set.univ
  have hfiber_card : fiber.ncard = (q ^ d - 1) / (q - 1) := by
    have hinj : Function.Injective (fun z : normHom.ker ↦ ((w₀ * z.1 : K'ˣ) : K')) :=
      fun a b hab ↦ Subtype.ext (mul_left_cancel (Units.ext hab))
    rw [Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, hcard_ker]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2) with hd_eq2 | hd3
  · have hd2' : finrank k K' = 2 := hd_def.symm.trans hd_eq2.symm
    have hfib2 : fiber.ncard = q + 1 := by
      rw [hfiber_card, ← hd_eq2]
      have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        obtain ⟨q₀, hq₀⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
        rw [hq₀, Nat.add_sub_cancel]
        have h1 : (q₀ + 1) ^ 2 = (q₀ + 1 + 1) * q₀ + 1 := by ring
        omega
      rw [hsq, Nat.mul_div_cancel _ (by omega)]
    let bad : Set K' := algebraMap k K' '' ((X ^ 2 - C (u : k) : k[X]).rootSet k)
    have hbad_card : bad.ncard ≤ 2 := by
      refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
      refine (Polynomial.ncard_rootSet_le (X ^ 2 - C (u : k) : k[X]) k).trans ?_
      rw [natDegree_X_pow_sub_C]
    have hlt : bad.ncard < fiber.ncard := by omega
    obtain ⟨y, hy_fib, hy_not_bad⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    obtain ⟨z, -, rfl⟩ := hy_fib
    have hnorm_wz : _root_.Algebra.norm k ((w₀ * z.1 : K'ˣ) : K') = (u : k) := by
      have hz1 : normHom z.1 = 1 := z.2
      have h1 : normHom (w₀ * z.1) = u := by rw [map_mul, hw₀, hz1, mul_one]
      exact congrArg Units.val h1
    refine ⟨w₀ * z.1, hnorm_wz, ?_⟩
    by_contra hnot_top
    have hlt_deg : finrank k k⟮((w₀ * z.1 : K'ˣ) : K')⟯ < 2 := by
      have hle : finrank k k⟮((w₀ * z.1 : K'ˣ) : K')⟯ ≤ finrank k K' :=
        Submodule.finrank_le k⟮((w₀ * z.1 : K'ˣ) : K')⟯.toSubmodule
      have hne : finrank k k⟮((w₀ * z.1 : K'ˣ) : K')⟯ ≠ finrank k K' := fun heq ↦
        hnot_top (IntermediateField.eq_of_le_of_finrank_eq le_top
          (heq.trans IntermediateField.finrank_top'.symm))
      omega
    have hdeg1 : finrank k k⟮((w₀ * z.1 : K'ˣ) : K')⟯ = 1 := by
      have hpos : 0 < finrank k k⟮((w₀ * z.1 : K'ˣ) : K')⟯ := Module.finrank_pos
      omega
    have hbot : k⟮((w₀ * z.1 : K'ˣ) : K')⟯ = ⊥ :=
      (IntermediateField.eq_of_le_of_finrank_eq bot_le
        (IntermediateField.finrank_bot.trans hdeg1.symm)).symm
    have hmem_bot : ((w₀ * z.1 : K'ˣ) : K') ∈ (⊥ : IntermediateField k K') :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self k _
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_bot
    apply hy_not_bad
    refine ⟨c, ?_, hc⟩
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero two_pos _)]
    have hnorm_c : _root_.Algebra.norm k (algebraMap k K' c) = c ^ 2 := by
      rw [_root_.Algebra.norm_algebraMap, hd2']
    rw [hc, hnorm_wz] at hnorm_c
    simp [← hnorm_c]
  · let bad : Set K' :=
      ⋃ m ∈ (Finset.Ico 1 d).filter (· ∣ d), (X ^ (q ^ m) - X : K'[X]).rootSet K'
    have hbad_card : bad.ncard ≤ ∑ m ∈ (Finset.Ico 1 d).filter (· ∣ d), q ^ m := by
      refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      have h1lt : 1 < q ^ m := Nat.one_lt_pow (by omega) (by omega)
      exact (Polynomial.ncard_rootSet_le _ K').trans (natDegree_X_pow_sub_X h1lt).le
    have hlt : bad.ncard < fiber.ncard := by
      rw [hfiber_card]
      exact hbad_card.trans_lt (sum_pow_proper_divisors_lt hq2 hd3)
    obtain ⟨y, hy_fib, hy_not_bad⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    obtain ⟨z, -, rfl⟩ := hy_fib
    have hnorm_wz : _root_.Algebra.norm k ((w₀ * z.1 : K'ˣ) : K') = (u : k) := by
      have hz1 : normHom z.1 = 1 := z.2
      have h1 : normHom (w₀ * z.1) = u := by rw [map_mul, hw₀, hz1, mul_one]
      exact congrArg Units.val h1
    refine ⟨w₀ * z.1, hnorm_wz, ?_⟩
    by_contra hnot_top
    set M := k⟮((w₀ * z.1 : K'ˣ) : K')⟯
    set m := finrank k M
    have hm_dvd : m ∣ d := ⟨finrank M K', (finrank_mul_finrank k M K').symm⟩
    have hm_pos : 0 < m := Module.finrank_pos
    have hm_lt : m < d := by
      have hle : m ≤ d := Nat.le_of_dvd hd_pos hm_dvd
      refine lt_of_le_of_ne hle fun heq ↦ hnot_top ?_
      exact IntermediateField.eq_of_le_of_finrank_eq le_top
        (heq.trans IntermediateField.finrank_top'.symm)
    apply hy_not_bad
    rw [Set.mem_iUnion₂]
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩, hm_dvd⟩, ?_⟩
    have h1lt : 1 < q ^ m := Nat.one_lt_pow hm_pos.ne' (by omega)
    rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero h1lt), map_sub, map_pow, aeval_X]
    let genM : M := ⟨((w₀ * z.1 : K'ˣ) : K'), IntermediateField.mem_adjoin_simple_self k _⟩
    have hpowM : genM ^ Fintype.card M = genM := FiniteField.pow_card genM
    have hcardM : Fintype.card M = q ^ m := Module.card_eq_pow_finrank
    rw [hcardM] at hpowM
    have hpowK' : ((w₀ * z.1 : K'ˣ) : K') ^ (q ^ m) = ((w₀ * z.1 : K'ˣ) : K') :=
      congrArg Subtype.val hpowM
    exact sub_eq_zero.mpr hpowK'

private lemma residue_norm_eq_of_isUnramified
    (E F : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [_root_.Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    {w₀_int : 𝒪[F]} {bar_w : 𝓀[F]} (hw₀_res : IsLocalRing.residue 𝒪[F] w₀_int = bar_w) :
    IsLocalRing.residue 𝒪[E] (_root_.Algebra.norm 𝒪[E] w₀_int) =
      _root_.Algebra.norm 𝓀[E] bar_w := by
  let bRes := Module.finBasis 𝓀[E] 𝓀[F]
  obtain ⟨B, hB⟩ := IsUnramified.exists_basis_residue_eq (K := E) (L := F) bRes
  have hb_eq : IsUnramified.residueBasis B = bRes := by
    ext i; rw [IsUnramified.coe_residueBasis, Function.comp_apply, hB]
  have hmat : (IsLocalRing.residue 𝒪[E]).mapMatrix (_root_.Algebra.leftMulMatrix B w₀_int) =
      _root_.Algebra.leftMulMatrix bRes bar_w := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, _root_.Algebra.leftMulMatrix_eq_repr_mul,
      _root_.Algebra.leftMulMatrix_eq_repr_mul, ← IsUnramified.residueBasis_repr B,
      map_mul, hw₀_res, hB j, hb_eq]
  rw [_root_.Algebra.norm_eq_matrix_det B, RingHom.map_det, hmat,
    ← _root_.Algebra.norm_eq_matrix_det bRes]

private lemma adjoin_eq_top_of_residue_adjoin_eq_top_of_isUnramified
    (E F : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [_root_.Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    {w_int : 𝒪[F]} {bar_w : 𝓀[F]} (hw_res : IsLocalRing.residue 𝒪[F] w_int = bar_w)
    (hbar_gen : 𝓀[E]⟮bar_w⟯ = ⊤) :
    E⟮(w_int : F)⟯ = ⊤ := by
  let Ssub : Subalgebra 𝒪[E] 𝒪[F] := _root_.Algebra.adjoin 𝒪[E] {w_int}
  let Mspan := Submodule.span 𝓀[E] (IsLocalRing.residue 𝒪[F] '' (Ssub.toSubmodule : Set 𝒪[F]))
  have hspan_res : Mspan = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : z ∈ (𝓀[E]⟮bar_w⟯).toSubalgebra := by rw [hbar_gen]; trivial
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      fun y _ ↦ (Algebra.IsAlgebraic.of_finite 𝓀[E] 𝓀[F]).isAlgebraic y] at hz
    have hsub_set : ((_root_.Algebra.adjoin 𝓀[E] {bar_w} : Subalgebra 𝓀[E] 𝓀[F]) :
        Set 𝓀[F]) ⊆ IsLocalRing.residue 𝒪[F] '' (Ssub.toSubmodule : Set 𝒪[F]) := by
      intro t ht
      refine _root_.Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ ?_)
        (fun a b _ _ ⟨ya, hya, hya_eq⟩ ⟨yb, hyb, hyb_eq⟩ ↦
          ⟨ya + yb, Ssub.add_mem hya hyb, by rw [map_add, hya_eq, hyb_eq]⟩)
        (fun a b _ _ ⟨ya, hya, hya_eq⟩ ⟨yb, hyb, hyb_eq⟩ ↦
          ⟨ya * yb, Ssub.mul_mem hya hyb, by rw [map_mul, hya_eq, hyb_eq]⟩) ht
      · rw [Set.mem_singleton_iff] at hy; subst hy
        exact ⟨w_int, _root_.Algebra.self_mem_adjoin_singleton 𝒪[E] _, hw_res⟩
      · obtain ⟨r₀, rfl⟩ := IsLocalRing.residue_surjective r
        exact ⟨algebraMap 𝒪[E] 𝒪[F] r₀, Ssub.algebraMap_mem r₀,
          (IsLocalRing.ResidueField.algebraMap_residue r₀).symm⟩
    exact Submodule.subset_span (hsub_set hz)
  have hS_span : Submodule.span 𝒪[E] (Ssub.toSubmodule : Set 𝒪[F]) = ⊤ :=
    (TauCeti.IsLocalRing.span_residue_image_eq_top_iff_span_eq_top
      (IsUnramified.map_maximalIdeal (K := E) (L := F))).mp hspan_res
  rw [Submodule.span_eq] at hS_span
  let _ : IsScalarTower 𝒪[E] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower 𝒪[E] 𝒪[F] F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change E⟮algebraMap 𝒪[F] F w_int⟯ = ⊤
  exact TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top (K := E) (L := F)
    (Subalgebra.toSubmodule_injective hS_span)

/-- In an unramified extension `F / E` of nonarchimedean local fields, every unit `u : 𝒪[E]ˣ` is
the norm of a unit `w : 𝒪[F]ˣ` whose residue generates `𝓀[F]` over `𝓀[E]` (hence `E⟮(w : F)⟯ = ⊤`).
-/
private lemma exists_unit_norm_eq_and_adjoin_eq_top_of_isUnramified
    (E F : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [_root_.Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    (u : 𝒪[E]ˣ) :
    ∃ w : 𝒪[F]ˣ, _root_.Algebra.norm 𝒪[E] (w : 𝒪[F]) = (u : 𝒪[E]) ∧ E⟮((w : 𝒪[F]) : F)⟯ = ⊤ := by
  let bar_u : 𝓀[E]ˣ := Units.map (IsLocalRing.residue 𝒪[E]).toMonoidHom u
  obtain ⟨bar_w, hbar_norm, hbar_gen⟩ := exists_primitive_norm_eq_finiteField 𝓀[E] 𝓀[F] bar_u
  obtain ⟨w₀_int, hw₀_res⟩ := IsLocalRing.residue_surjective (bar_w : 𝓀[F])
  have hw₀_unit : IsUnit w₀_int :=
    (IsLocalRing.residue_ne_zero_iff_isUnit w₀_int).mp (by rw [hw₀_res]; exact bar_w.ne_zero)
  let w₀ : 𝒪[F]ˣ := hw₀_unit.unit
  have hw₀_val : (w₀ : 𝒪[F]) = w₀_int := hw₀_unit.unit_spec
  have hnorm_res : IsLocalRing.residue 𝒪[E] (_root_.Algebra.norm 𝒪[E] (w₀ : 𝒪[F])) = bar_u := by
    rw [hw₀_val, residue_norm_eq_of_isUnramified E F hw₀_res, hbar_norm]
  let nw₀_unit : 𝒪[E]ˣ := Units.map (_root_.Algebra.norm 𝒪[E]) w₀
  have hnw₀_coe : (nw₀_unit : 𝒪[E]) = _root_.Algebra.norm 𝒪[E] (w₀ : 𝒪[F]) := rfl
  let diff_int : 𝒪[E]ˣ := u * nw₀_unit⁻¹
  have hdiff_res : IsLocalRing.residue 𝒪[E] (diff_int : 𝒪[E]) = 1 := by
    change IsLocalRing.residue 𝒪[E] ((u : 𝒪[E]) * (nw₀_unit⁻¹ : 𝒪[E]ˣ)) = 1
    rw [map_mul]
    have hinv : IsLocalRing.residue 𝒪[E] (nw₀_unit⁻¹ : 𝒪[E]ˣ) = (bar_u⁻¹ : 𝓀[E]ˣ) := by
      apply mul_left_cancel₀ bar_u.ne_zero
      rw [Units.mul_inv, ← hnorm_res, ← hnw₀_coe, ← map_mul, Units.mul_inv, map_one]
    rw [hinv]
    exact Units.mul_inv bar_u
  let diffK : Eˣ := Units.map (Subring.subtype 𝒪[E] : 𝒪[E] →* E) diff_int
  have hdiff_mem : diffK ∈ unitFiltration E 1 :=
    (mem_unitFiltration_one_iff_residue_eq_one diff_int).mpr hdiff_res
  rw [← TauCeti.map_normUnits_unitFiltration (K := E) (L := F) 1] at hdiff_mem
  obtain ⟨ηF, hηF_mem, hηF_norm⟩ := Subgroup.mem_map.mp hdiff_mem
  obtain ⟨η, hη_sub, hη_coe⟩ := mem_unitFiltration_iff_exists.mp hηF_mem
  let w : 𝒪[F]ˣ := w₀ * η
  have hw_norm : _root_.Algebra.norm 𝒪[E] (w : 𝒪[F]) = (u : 𝒪[E]) := by
    apply Subtype.val_injective
    rw [coe_norm_integerRing]
    change _root_.Algebra.norm E (((w₀ : 𝒪[F]) : F) * ((η : 𝒪[F]) : F)) = ((u : 𝒪[E]) : E)
    rw [map_mul, hη_coe]
    have hη_val : _root_.Algebra.norm E (ηF : F) = (diffK : E) := by
      simpa using congrArg Units.val hηF_norm
    have hw₀_norm : _root_.Algebra.norm E ((w₀ : 𝒪[F]) : F) = ((nw₀_unit : 𝒪[E]) : E) := by
      rw [hnw₀_coe, coe_norm_integerRing]
    rw [hw₀_norm, hη_val]
    have hmul_u : nw₀_unit * (u * nw₀_unit⁻¹) = u := by
      rw [mul_comm u, mul_inv_cancel_left]
    have hmul_val : ((nw₀_unit : 𝒪[E]) : E) * ((diff_int : 𝒪[E]) : E) = ((u : 𝒪[E]) : E) := by
      rw [← Subring.coe_mul, ← Units.val_mul, hmul_u]
    exact hmul_val
  have hw_res : IsLocalRing.residue 𝒪[F] (w : 𝒪[F]) = (bar_w : 𝓀[F]) := by
    have hη_res : IsLocalRing.residue 𝒪[F] (η : 𝒪[F]) = 1 := by
      rw [pow_one] at hη_sub
      have h0 : IsLocalRing.residue 𝒪[F] ((η : 𝒪[F]) - 1) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hη_sub
      rwa [map_sub, map_one, sub_eq_zero] at h0
    change IsLocalRing.residue 𝒪[F] ((w₀ : 𝒪[F]) * (η : 𝒪[F])) = (bar_w : 𝓀[F])
    rw [map_mul, hw₀_val, hw₀_res, hη_res, mul_one]
  exact ⟨w, hw_norm,
    adjoin_eq_top_of_residue_adjoin_eq_top_of_isUnramified E F hw_res hbar_gen⟩

private lemma exists_monic_irreducible_ramified_aux
    (E F : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [_root_.Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    {n d e k k' : ℕ} (he2 : 2 ≤ e) (hn_de : d * e = n) (hk_dk' : d * k' = k)
    (hcop : Nat.Coprime e k') (hfinF : finrank E F = d)
    {c π : 𝒪[E]} (hπ : Irreducible π) (u : 𝒪[E]ˣ)
    (hc_u : ((-1 : 𝒪[E]) ^ n) * ((u : 𝒪[E]) * π ^ k) = c)
    (w : 𝒪[F]ˣ) (hw_norm : _root_.Algebra.norm 𝒪[E] (w : 𝒪[F]) = (u : 𝒪[E]))
    (hw_gen : E⟮((w : 𝒪[F]) : F)⟯ = ⊤) :
    ∃ f : 𝒪[E][X], f.Monic ∧ f.natDegree = n ∧ f.coeff 0 = c ∧
      Irreducible (f.map (algebraMap 𝒪[E] E)) := by
  have hk'_pos : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with hk'0 | hk'p
    · rw [hk'0, Nat.coprime_zero_right] at hcop; omega
    · exact hk'p
  let r : ℤ := Nat.gcdA e k'
  let s : ℤ := Nat.gcdB e k'
  have hbez : (e : ℤ) * r + (k' : ℤ) * s = 1 := by
    have h := Nat.gcd_eq_gcd_ab e k'
    rwa [hcop.gcd_eq_one, Nat.cast_one, eq_comm] at h
  let πF : 𝒪[F] := algebraMap 𝒪[E] 𝒪[F] π
  have hπF_irr : Irreducible πF := IsUnramified.irreducible_algebraMap (K := E) (L := F) hπ
  let u_eis : 𝒪[F]ˣ := (-1 : 𝒪[F]ˣ) ^ (e + 1) * w ^ s
  let ϖ₀ : 𝒪[F] := (u_eis : 𝒪[F]) * πF
  have hϖ₀_irr : Irreducible ϖ₀ := (irreducible_units_mul u_eis).mpr hπF_irr
  have hϖ₀_mem : ϖ₀ ∈ 𝓂[F] :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hϖ₀_irr.not_isUnit)
  have hϖ₀_not_sq : ϖ₀ ∉ 𝓂[F] ^ 2 := by
    rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hϖ₀_irr]
    norm_num
  let g : 𝒪[F][X] := X ^ e - C ϖ₀
  have hg_mon : g.Monic := monic_X_pow_sub_C ϖ₀ (by omega)
  have hg_eis : g.IsEisensteinAt 𝓂[F] :=
    isEisensteinAt_X_pow_sub_C hϖ₀_mem hϖ₀_not_sq (by omega)
  let gF : F[X] := g.map (algebraMap 𝒪[F] F)
  have hgF_irr : Irreducible gF :=
    (hg_mon.irreducible_iff_irreducible_map_fraction_map (K := F)).mp
      (hg_eis.irreducible inferInstance hg_mon.isPrimitive
        (by rw [natDegree_X_pow_sub_C]; omega))
  let _ : Fact (Irreducible gF) := ⟨hgF_irr⟩
  let L := AdjoinRoot gF
  have hfinFL : finrank F L = e := by
    rw [(AdjoinRoot.powerBasis hgF_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      hg_mon.natDegree_map, natDegree_X_pow_sub_C]
  have _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hgF_irr.ne_zero).finite
  have _ : FiniteDimensional E L := Module.Finite.trans F L
  have hfinEL : finrank E L = n := by
    rw [← finrank_mul_finrank E F L, hfinF, hfinFL, hn_de]
  let _ : ValuativeRel L := algebraicExtensionValuativeRel E L
  let _ : TopologicalSpace L := algebraicExtensionNormedFieldTopology E L
  have _ : ValuativeExtension E L := algebraicExtension_valuativeExtension E L
  have _ : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField E L
  have _ : ValuativeExtension F L := algebraicExtension_valuativeExtension_tower E F L
  let _ : IsScalarTower 𝒪[E] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower 𝒪[F] F F := IsScalarTower.right
  let ϖL : L := AdjoinRoot.root gF
  have hϖL_pow : ϖL ^ e = algebraMap 𝒪[F] L ϖ₀ := by
    have hgF_def : gF = X ^ e - C (algebraMap 𝒪[F] F ϖ₀) := by simp [gF, g]
    have hroot : aeval ϖL (X ^ e - C (algebraMap 𝒪[F] F ϖ₀) : F[X]) = 0 := by
      rw [← hgF_def, aeval_def]
      exact AdjoinRoot.eval₂_root gF
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hroot
    exact hroot
  have hϖL_intF : IsIntegral 𝒪[F] ϖL := by
    refine ⟨g, hg_mon, ?_⟩
    rw [eval₂_eq_eval_map]
    have hmap : g.map (algebraMap 𝒪[F] L) = gF.map (algebraMap F L) := by
      simp [gF, Polynomial.map_map]; rfl
    rw [hmap, ← eval₂_eq_eval_map]
    exact AdjoinRoot.eval₂_root gF
  have hϖL_mem : ϖL ∈ 𝒪[L] := by
    rw [integerRing_eq_integralClosure F L, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact hϖL_intF
  let ϖ : 𝒪[L] := ⟨ϖL, hϖL_mem⟩
  have hϖ_root : (g.map (algebraMap 𝒪[F] 𝒪[L])).IsRoot ϖ := by
    apply Subtype.val_injective
    change algebraMap 𝒪[L] L ((g.map (algebraMap 𝒪[F] 𝒪[L])).eval ϖ) = 0
    rw [← Polynomial.eval₂_hom, Polynomial.eval₂_map]
    have hcomp : (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[F] 𝒪[L]) =
        (algebraMap F L).comp (algebraMap 𝒪[F] F) := by ext x; rfl
    rw [hcomp, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root gF
  have hϖ_genF : F⟮(ϖ : L)⟯ = ⊤ :=
    adjoin_eq_top_of_eisenstein_of_natDegree_eq_finrank hg_eis
      (by rw [natDegree_X_pow_sub_C, hfinFL]) hϖ_root
  have hϖ_irr : Irreducible ϖ :=
    irreducible_of_eisenstein_adjoin_eq_top g hg_eis ϖ hϖ_root hϖ_genF
  have hϖ_norm : _root_.Algebra.norm F ϖL = ((-1 : F) ^ (e + 1)) * algebraMap 𝒪[F] F ϖ₀ := by
    let pb := AdjoinRoot.powerBasis hgF_irr.ne_zero
    have hgen : pb.gen = ϖL := AdjoinRoot.powerBasis_gen hgF_irr.ne_zero
    have hdim : pb.dim = e := by
      rw [AdjoinRoot.powerBasis_dim, hg_mon.natDegree_map, natDegree_X_pow_sub_C]
    have hroot_gF : aeval ϖL gF = 0 := by
      rw [aeval_def]; exact AdjoinRoot.eval₂_root gF
    have hmin : minpoly F ϖL = gF :=
      (minpoly.eq_of_irreducible_of_monic hgF_irr hroot_gF (hg_mon.map _)).symm
    have hn0 := _root_.Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hgen, hdim, hmin] at hn0
    have hc0 : gF.coeff 0 = -(algebraMap 𝒪[F] F ϖ₀) := by simp [gF, g, show 0 ≠ e by omega]
    rw [hn0, hc0, pow_succ]; ring
  have hϖ_norm_clean : _root_.Algebra.norm F ϖL =
      ((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) * algebraMap E F (π : E) := by
    rw [hϖ_norm]
    have hϖ₀_val : algebraMap 𝒪[F] F ϖ₀ =
        (-1 : F) ^ (e + 1) * (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) * algebraMap E F (π : E) := by
      have hu_val : ((u_eis : 𝒪[F]) : F) =
          (-1 : F) ^ (e + 1) * (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) := by simp [u_eis]
      change ((u_eis : 𝒪[F]) : F) * (πF : F) = _
      rw [hu_val, Valuation.HasExtension.val_algebraMap]
    rw [hϖ₀_val]
    have hsign : (-1 : F) ^ (e + 1) * (-1 : F) ^ (e + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) * algebraMap E F (π : E) * hsign
  let wr : 𝒪[F]ˣ := w ^ r
  let x_int : 𝒪[L] := algebraMap 𝒪[F] 𝒪[L] (wr : 𝒪[F]) * ϖ ^ k'
  have hx_val : (x_int : L) = algebraMap F L ((wr : 𝒪[F]) : F) * ϖL ^ k' := by
    change (algebraMap 𝒪[F] 𝒪[L] (wr : 𝒪[F]) : L) * ((ϖ : L) ^ k') = _
    rw [Valuation.HasExtension.val_algebraMap]
  have hx_normF : _root_.Algebra.norm F (x_int : L) =
      ((w : 𝒪[F]) : F) * (algebraMap E F (π : E)) ^ k' := by
    rw [hx_val, map_mul, map_pow, _root_.Algebra.norm_algebraMap, hfinFL, hϖ_norm_clean, mul_pow]
    have hw_pow : (((wr : 𝒪[F]) : F) ^ e) * ((((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) ^ k') =
        ((w : 𝒪[F]) : F) := by
      let ιF : 𝒪[F]ˣ →* Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F)
      have h1 : ιF (wr ^ e * (w ^ s) ^ k') = ιF w := by
        congr 1
        rw [← zpow_natCast wr e, ← zpow_natCast (w ^ s) k', ← zpow_mul, ← zpow_mul, ← zpow_add,
          mul_comm r (e : ℤ), mul_comm s (k' : ℤ), hbez, zpow_one]
      have h2 := congrArg Units.val h1
      simpa only [ιF, Units.coe_map, MonoidHom.coe_ofClass, Subring.coe_subtype, Units.val_mul,
        Units.val_pow_eq_pow_val, Subring.coe_mul, Subring.coe_pow] using h2
    rw [← mul_assoc, hw_pow]
  have hx_normE : _root_.Algebra.norm E (x_int : L) = ((u : 𝒪[E]) : E) * (π : E) ^ k := by
    rw [← _root_.Algebra.norm_norm (R := E) (S := F), hx_normF, map_mul, map_pow,
      _root_.Algebra.norm_algebraMap, hfinF, ← pow_mul, hk_dk']
    have hwn : _root_.Algebra.norm E ((w : 𝒪[F]) : F) = ((u : 𝒪[E]) : E) := by
      rw [← coe_norm_integerRing, hw_norm]
    rw [hwn]
  have hx_gen : E⟮(x_int : L)⟯ = ⊤ := by
    set M := E⟮(x_int : L)⟯
    have hπ_ne : (π : E) ≠ 0 := fun h0 ↦ hπ.ne_zero (Subtype.ext h0)
    have hxe : (x_int : L) ^ e =
        (-1 : L) ^ ((e + 1) * k') * algebraMap F L ((w : 𝒪[F]) : F) *
          (algebraMap E L (π : E)) ^ k' := by
      rw [hx_val, mul_pow, ← pow_mul, mul_comm k' e, pow_mul, hϖL_pow]
      have hϖ₀L : algebraMap 𝒪[F] L ϖ₀ =
          (-1 : L) ^ (e + 1) * algebraMap F L (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) *
            algebraMap E L (π : E) := by
        have h1 : algebraMap 𝒪[F] L ϖ₀ = algebraMap F L (algebraMap 𝒪[F] F ϖ₀) := rfl
        rw [h1]
        have h2 : algebraMap 𝒪[F] F ϖ₀ =
            (-1 : F) ^ (e + 1) * (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) * algebraMap E F (π : E) := by
          have hu_val : ((u_eis : 𝒪[F]) : F) =
              (-1 : F) ^ (e + 1) * (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F) := by simp [u_eis]
          change ((u_eis : 𝒪[F]) : F) * (πF : F) = _
          rw [hu_val, Valuation.HasExtension.val_algebraMap]
        rw [h2, map_mul, map_mul, map_pow, map_neg, map_one,
          ← IsScalarTower.algebraMap_apply E F L]
      rw [hϖ₀L, mul_pow, mul_pow, ← pow_mul]
      have hw_comb : (algebraMap F L ((wr : 𝒪[F]) : F)) ^ e *
          (algebraMap F L (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F)) ^ k' =
          algebraMap F L ((w : 𝒪[F]) : F) := by
        rw [← map_pow, ← map_pow, ← map_mul]
        congr 1
        let ιF : 𝒪[F]ˣ →* Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F)
        have h1 : ιF (wr ^ e * (w ^ s) ^ k') = ιF w := by
          congr 1
          rw [← zpow_natCast wr e, ← zpow_natCast (w ^ s) k', ← zpow_mul, ← zpow_mul,
            ← zpow_add, mul_comm r (e : ℤ), mul_comm s (k' : ℤ), hbez, zpow_one]
        have h2 := congrArg Units.val h1
        simpa only [ιF, Units.coe_map, MonoidHom.coe_ofClass, Subring.coe_subtype, Units.val_mul,
          Units.val_pow_eq_pow_val, Subring.coe_mul, Subring.coe_pow] using h2
      calc (algebraMap F L ((wr : 𝒪[F]) : F)) ^ e *
            ((-1 : L) ^ ((e + 1) * k') *
              (algebraMap F L (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F)) ^ k' *
              (algebraMap E L (π : E)) ^ k')
          = (-1 : L) ^ ((e + 1) * k') *
              ((algebraMap F L ((wr : 𝒪[F]) : F)) ^ e *
                (algebraMap F L (((w ^ s : 𝒪[F]ˣ) : 𝒪[F]) : F)) ^ k') *
              (algebraMap E L (π : E)) ^ k' := by ring
        _ = (-1 : L) ^ ((e + 1) * k') * algebraMap F L ((w : 𝒪[F]) : F) *
              (algebraMap E L (π : E)) ^ k' := by rw [hw_comb]
    have hw_in_M : algebraMap F L ((w : 𝒪[F]) : F) ∈ M := by
      have hx_in_M : (x_int : L) ∈ M := IntermediateField.mem_adjoin_simple_self E _
      have hπinv_in_M : (algebraMap E L ((π : E)⁻¹)) ^ k' ∈ M :=
        pow_mem (IntermediateField.algebraMap_mem M ((π : E)⁻¹)) k'
      have hsign_in_M : (-1 : L) ^ ((e + 1) * k') ∈ M := pow_mem (neg_mem (one_mem M)) _
      have hprod_in_M : (-1 : L) ^ ((e + 1) * k') *
          ((x_int : L) ^ e * (algebraMap E L ((π : E)⁻¹)) ^ k') ∈ M :=
        mul_mem hsign_in_M (mul_mem (pow_mem hx_in_M e) hπinv_in_M)
      have hprod_eq : (-1 : L) ^ ((e + 1) * k') *
          ((x_int : L) ^ e * (algebraMap E L ((π : E)⁻¹)) ^ k') =
          algebraMap F L ((w : 𝒪[F]) : F) := by
        rw [hxe]
        have hπ_cancel : (algebraMap E L (π : E)) ^ k' * (algebraMap E L ((π : E)⁻¹)) ^ k' = 1 :=
          by rw [← mul_pow, ← map_mul, mul_inv_cancel₀ hπ_ne, map_one, one_pow]
        have hsign_cancel : (-1 : L) ^ ((e + 1) * k') * (-1 : L) ^ ((e + 1) * k') = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        calc (-1 : L) ^ ((e + 1) * k') *
              ((-1 : L) ^ ((e + 1) * k') * algebraMap F L ((w : 𝒪[F]) : F) *
                (algebraMap E L (π : E)) ^ k' * (algebraMap E L ((π : E)⁻¹)) ^ k')
            = ((-1 : L) ^ ((e + 1) * k') * (-1 : L) ^ ((e + 1) * k')) *
                algebraMap F L ((w : 𝒪[F]) : F) *
                ((algebraMap E L (π : E)) ^ k' * (algebraMap E L ((π : E)⁻¹)) ^ k') := by ring
          _ = algebraMap F L ((w : 𝒪[F]) : F) := by rw [hsign_cancel, hπ_cancel]; ring
      rwa [hprod_eq] at hprod_in_M
    have hF_le_M : (IsScalarTower.toAlgHom E F L).fieldRange ≤ M := by
      rw [← IntermediateField.adjoin_self E (IsScalarTower.toAlgHom E F L).fieldRange,
        AlgHom.coe_fieldRange, (IsScalarTower.toAlgHom E F L).adjoin_range_eq_adjoin_image hw_gen,
        Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
      exact hw_in_M
    let _ := finiteIntermediateFieldValuativeRel E L M
    let _ := finiteIntermediateFieldTopology E L M
    have _ := finiteIntermediateField_isNonarchimedeanLocalField E L M
    have _ := finiteIntermediateField_valuativeExtension E L M
    have _ : ValuativeExtension M L :=
      IntermediateField.valuativeExtension_of_isNonarchimedeanLocalField (K := E) (Ω := L) M
    let ιFM : F →ₐ[E] M :=
      (IsScalarTower.toAlgHom E F L).codRestrict M.toSubalgebra fun y ↦ hF_le_M ⟨y, rfl⟩
    let _ : _root_.Algebra F M := ιFM.toRingHom.toAlgebra
    have _ : IsScalarTower E F M := IsScalarTower.of_algebraMap_eq fun c ↦ (ιFM.commutes c).symm
    have _ : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : ValuativeExtension F M := ιFM.valuativeExtension
    let xM : M := ⟨(x_int : L), IntermediateField.mem_adjoin_simple_self E _⟩
    have hxL_int : IsIntegral 𝒪[E] x_int := Algebra.IsIntegral.isIntegral x_int
    have hxM_mem : xM ∈ 𝒪[M] := by
      rw [integerRing_eq_integralClosure E M, Subalgebra.mem_toSubring, mem_integralClosure_iff]
      refine ⟨minpoly 𝒪[E] x_int, minpoly.monic hxL_int, ?_⟩
      have hinj : Function.Injective M.val.toRingHom := M.val.injective
      apply hinj
      rw [map_zero, Polynomial.hom_eval₂]
      refine Eq.trans ?_
        ((Polynomial.hom_eval₂ (minpoly 𝒪[E] x_int) (algebraMap 𝒪[E] 𝒪[L])
          (algebraMap 𝒪[L] L) x_int).symm.trans
          (by rw [← aeval_def, minpoly.aeval, map_zero]))
      congr 1
    let xM_int : 𝒪[M] := ⟨xM, hxM_mem⟩
    have hxM_map : algebraMap 𝒪[M] 𝒪[L] xM_int = x_int := Subtype.val_injective rfl
    have haddVal_x : IsDiscreteValuationRing.addVal 𝒪[L] x_int = (k' : ℕ∞) := by
      change IsDiscreteValuationRing.addVal 𝒪[L]
        (algebraMap 𝒪[F] 𝒪[L] (wr : 𝒪[F]) * ϖ ^ k') = (k' : ℕ∞)
      have hwr_unit : IsUnit (algebraMap 𝒪[F] 𝒪[L] (wr : 𝒪[F])) :=
        wr.isUnit.map (algebraMap 𝒪[F] 𝒪[L])
      rw [IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hwr_unit, zero_add,
        IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ_irr,
        nsmul_one]
    have hxM_ne : xM_int ≠ 0 := fun h0 ↦ by
      have hx0 : x_int = 0 := by rw [← hxM_map, h0, map_zero]
      rw [hx0, IsDiscreteValuationRing.addVal_zero] at haddVal_x
      exact ENat.natCast_ne_top k' haddVal_x.symm
    have hval_rel := TauCeti.addVal_algebraMap (K := M) (L := L) xM_int
    rw [hxM_map, haddVal_x] at hval_rel
    obtain ⟨vM, hvM⟩ : ∃ vM : ℕ, IsDiscreteValuationRing.addVal 𝒪[M] xM_int = vM :=
      ⟨(IsDiscreteValuationRing.addVal 𝒪[M] xM_int).toNat,
        (ENat.natCast_toNat ((IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hxM_ne)).symm⟩
    rw [hvM, nsmul_eq_mul] at hval_rel
    have hdvd_k' : ramificationIndex M L ∣ k' := ⟨vM, mod_cast hval_rel⟩
    have hramFL : ramificationIndex F L = e := by
      have h := ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top g hg_eis ϖ hϖ_root
        hϖ_genF
      rwa [natDegree_X_pow_sub_C] at h
    have hdvd_e : ramificationIndex M L ∣ e := by
      have htow := TauCeti.ramificationIndex_tower (K := F) (L := M) L
      exact ⟨ramificationIndex F M, by rw [← hramFL, htow, mul_comm]⟩
    have hramML_one : ramificationIndex M L = 1 :=
      Nat.dvd_one.mp (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd hdvd_k' hdvd_e)
    have hramFM_eq : ramificationIndex F M = e := by
      have htow := TauCeti.ramificationIndex_tower (K := F) (L := M) L
      rw [hramML_one, mul_one] at htow
      exact htow.symm.trans hramFL
    have hfinFM_ge : e ≤ finrank F M := by
      have hef := TauCeti.ramificationIndex_mul_inertiaDegree (K := F) (L := M)
      have hf_pos : 0 < inertiaDegree F M := inertiaDegree_pos
      rw [hramFM_eq] at hef; nlinarith
    have hfinEM_eq : finrank E M = n := le_antisymm
      (hfinEL ▸ Submodule.finrank_le M.toSubmodule)
      (by rw [← hn_de, ← hfinF, ← finrank_mul_finrank E F M]; exact Nat.mul_le_mul_left _ hfinFM_ge)
    exact IntermediateField.eq_of_le_of_finrank_eq le_top
      (hfinEM_eq.trans (hfinEL.symm.trans IntermediateField.finrank_top'.symm))
  have hx_intE : IsIntegral 𝒪[E] x_int := Algebra.IsIntegral.isIntegral x_int
  let _ : IsScalarTower 𝒪[E] 𝒪[L] L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : 𝒪[E][X] := minpoly 𝒪[E] x_int
  have hf_mon : f.Monic := minpoly.monic hx_intE
  have hf_map : f.map (algebraMap 𝒪[E] E) = minpoly E (algebraMap 𝒪[L] L x_int) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions E L hx_intE).symm
  have hf_irr : Irreducible (f.map (algebraMap 𝒪[E] E)) := by
    rw [hf_map]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (x_int : L))
  have hf_deg : f.natDegree = n := by
    have hdegE : (minpoly E (x_int : L)).natDegree = n := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (x_int : L)),
        hx_gen, IntermediateField.finrank_top', hfinEL]
    rw [← hf_mon.natDegree_map (algebraMap 𝒪[E] E), hf_map]; exact hdegE
  have hf_c0 : f.coeff 0 = c := by
    apply Subtype.val_injective
    let pb : PowerBasis E L :=
      PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (x_int : L)) hx_gen
    have hpb_gen : pb.gen = (x_int : L) := PowerBasis.ofAdjoinSimpleEqTop_gen _ hx_gen
    have hpb_dim : pb.dim = n := by rw [← PowerBasis.finrank pb, hfinEL]
    have hnorm_pb := _root_.Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    have hf_map' : minpoly E (x_int : L) = f.map (algebraMap 𝒪[E] E) := hf_map.symm
    rw [hpb_gen, hpb_dim, hf_map', Polynomial.coeff_map] at hnorm_pb
    have hsign : ((-1 : E) ^ n) * ((-1 : E) ^ n * algebraMap 𝒪[E] E (f.coeff 0)) =
        algebraMap 𝒪[E] E (f.coeff 0) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    calc (f.coeff 0 : E)
        = algebraMap 𝒪[E] E (f.coeff 0) := rfl
      _ = (-1 : E) ^ n * _root_.Algebra.norm E (x_int : L) := by rw [hnorm_pb, hsign]
      _ = (c : E) := by rw [hx_normE, ← hc_u]; simp
  exact ⟨f, hf_mon, hf_deg, hf_c0, hf_irr⟩

/-- **Weil's local irreducible polynomial lemma**: over any nonarchimedean local field `E`, for
every `n ≥ 1` and every nonzero integer `c : 𝒪[E]` (`c ≠ 0`), there exists a monic polynomial
`f : 𝒪[E][X]` of degree `n` with constant coefficient `f.coeff 0 = c` such that
`f.map (algebraMap 𝒪[E] E)` is irreducible in `E[X]`. -/
theorem exists_monic_irreducible_natDegree_eq_and_coeff_zero_eq
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {n : ℕ} (hn : 0 < n) {c : 𝒪[E]} (hc : c ≠ 0) :
    ∃ f : 𝒪[E][X], f.Monic ∧ f.natDegree = n ∧ f.coeff 0 = c ∧
      Irreducible (f.map (algebraMap 𝒪[E] E)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨k, u₀, hc_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hπ
  set u : 𝒪[E]ˣ := (-1 : 𝒪[E]ˣ) ^ n * u₀
  have hc_u : ((-1 : 𝒪[E]) ^ n) * ((u : 𝒪[E]) * π ^ k) = c := by
    rw [hc_eq]
    change (-1 : 𝒪[E]) ^ n * (((-1 : 𝒪[E]) ^ n * (u₀ : 𝒪[E])) * π ^ k) = (u₀ : 𝒪[E]) * π ^ k
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn
  set e := n / d
  set k' := k / d
  have hn_de : d * e = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_dk' : d * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have he_pos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with he0 | hep
    · rw [he0, mul_zero] at hn_de; omega
    · exact hep
  have hcop : Nat.Coprime e k' := Nat.coprime_div_gcd_div_gcd hd_pos
  let F := unramifiedExtension E (SeparableClosure E) d
  let _ := finiteIntermediateFieldValuativeRel E (SeparableClosure E) F
  let _ := finiteIntermediateFieldTopology E (SeparableClosure E) F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField E (SeparableClosure E) F
  have _ := finiteIntermediateField_valuativeExtension E (SeparableClosure E) F
  have _ : IsUnramified E F := isUnramified_unramifiedExtension
  have hfinF : finrank E F = d := finrank_unramifiedExtension hd_pos.ne'
  obtain ⟨w, hw_norm, hw_gen⟩ := exists_unit_norm_eq_and_adjoin_eq_top_of_isUnramified E F u
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with he1 | he2
  · have he1' : e = 1 := he1.symm
    have hd_eq_n : d = n := by rw [he1', mul_one] at hn_de; exact hn_de
    let x_int : 𝒪[F] := (w : 𝒪[F]) * algebraMap 𝒪[E] 𝒪[F] (π ^ k')
    have hx_gen : E⟮(x_int : F)⟯ = ⊤ := by
      have hπ_ne : (π : E) ≠ 0 := fun h0 ↦ hπ.ne_zero (Subtype.ext h0)
      have hpow_ne : ((π : E) ^ k') ≠ 0 := pow_ne_zero k' hπ_ne
      have hw_mem : ((w : 𝒪[F]) : F) ∈ E⟮(x_int : F)⟯ := by
        have hx_mem : (x_int : F) ∈ E⟮(x_int : F)⟯ := IntermediateField.mem_adjoin_simple_self E _
        have hinv_mem : algebraMap E F (((π : E) ^ k')⁻¹) ∈ E⟮(x_int : F)⟯ :=
          IntermediateField.algebraMap_mem _ _
        have hmul_eq : (x_int : F) * algebraMap E F (((π : E) ^ k')⁻¹) = ((w : 𝒪[F]) : F) := by
          change ((w : 𝒪[F]) : F) * (algebraMap 𝒪[E] 𝒪[F] (π ^ k') : F) *
            algebraMap E F (((π : E) ^ k')⁻¹) = ((w : 𝒪[F]) : F)
          have halg : (algebraMap 𝒪[E] 𝒪[F] (π ^ k') : F) = algebraMap E F ((π : E) ^ k') := by
            rw [Valuation.HasExtension.val_algebraMap, Subring.coe_pow]
          rw [halg, mul_assoc, ← map_mul, mul_inv_cancel₀ hpow_ne, map_one, mul_one]
        exact hmul_eq ▸ mul_mem hx_mem hinv_mem
      rw [← top_le_iff, ← hw_gen, IntermediateField.adjoin_simple_le_iff]; exact hw_mem
    have hx_int : IsIntegral 𝒪[E] x_int := Algebra.IsIntegral.isIntegral x_int
    let _ : IsScalarTower 𝒪[E] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower 𝒪[E] 𝒪[F] F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let f : 𝒪[E][X] := minpoly 𝒪[E] x_int
    have hf_mon : f.Monic := minpoly.monic hx_int
    have hf_map : f.map (algebraMap 𝒪[E] E) = minpoly E (algebraMap 𝒪[F] F x_int) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions E F hx_int).symm
    have hf_irr : Irreducible (f.map (algebraMap 𝒪[E] E)) := by
      rw [hf_map]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (x_int : F))
    have hf_deg : f.natDegree = n := by
      have hdegE : (minpoly E (x_int : F)).natDegree = n := by
        rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (x_int : F)),
          hx_gen, IntermediateField.finrank_top', hfinF, hd_eq_n]
      rw [← hf_mon.natDegree_map (algebraMap 𝒪[E] E), hf_map]; exact hdegE
    have hf_c0 : f.coeff 0 = c := by
      apply Subtype.val_injective
      let pb : PowerBasis E F :=
        PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (x_int : F)) hx_gen
      have hpb_gen : pb.gen = (x_int : F) := PowerBasis.ofAdjoinSimpleEqTop_gen _ hx_gen
      have hpb_dim : pb.dim = n := by rw [← PowerBasis.finrank pb, hfinF, hd_eq_n]
      have hnorm_pb := _root_.Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
      have hf_map' : minpoly E (x_int : F) = f.map (algebraMap 𝒪[E] E) := hf_map.symm
      rw [hpb_gen, hpb_dim, hf_map', Polynomial.coeff_map] at hnorm_pb
      have hnorm_x : _root_.Algebra.norm E (x_int : F) = (((u : 𝒪[E]) * π ^ k : 𝒪[E]) : E) := by
        rw [← coe_norm_integerRing]; congr 1
        change _root_.Algebra.norm 𝒪[E] ((w : 𝒪[F]) * algebraMap 𝒪[E] 𝒪[F] (π ^ k')) = _
        have hrank_int : finrank 𝒪[E] 𝒪[F] = n := by rw [finrank_integerRing, hfinF, hd_eq_n]
        rw [map_mul, hw_norm, _root_.Algebra.norm_algebraMap, hrank_int, ← pow_mul, mul_comm k' n,
          ← hd_eq_n, hk_dk']
      have hsign : ((-1 : E) ^ n) * ((-1 : E) ^ n * algebraMap 𝒪[E] E (f.coeff 0)) =
          algebraMap 𝒪[E] E (f.coeff 0) := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      calc (f.coeff 0 : E)
          = algebraMap 𝒪[E] E (f.coeff 0) := rfl
        _ = (-1 : E) ^ n * _root_.Algebra.norm E (x_int : F) := by rw [hnorm_pb, hsign]
        _ = (c : E) := by rw [hnorm_x, ← hc_u]; simp
    exact ⟨f, hf_mon, hf_deg, hf_c0, hf_irr⟩
  · exact exists_monic_irreducible_ramified_aux E F he2 hn_de hk_dk' hcop hfinF hπ u hc_u
      w hw_norm hw_gen

/-- **Local irreducibility stability under coefficient perturbation**: if `f : 𝒪[E][X]` is monic of
degree `n ≥ 1` over a characteristic-zero nonarchimedean local field `E` and `f` is irreducible
over `E`, then there exists a precision `T : ℕ` such that every monic `g : 𝒪[E][X]` of degree `n`
with `g.coeff i - f.coeff i ∈ 𝓂[E] ^ T` for all `i` is also irreducible over `E`. -/
theorem exists_irreducible_perturbation_bound
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E]
    (f : 𝒪[E][X]) (hf_mon : f.Monic) (hf_irr : Irreducible (f.map (algebraMap 𝒪[E] E))) :
    ∃ T : ℕ, ∀ g : 𝒪[E][X], g.Monic → g.natDegree = f.natDegree →
      (∀ i : ℕ, g.coeff i - f.coeff i ∈ 𝓂[E] ^ T) →
      Irreducible (g.map (algebraMap 𝒪[E] E)) := by
  classical
  let fE : E[X] := f.map (algebraMap 𝒪[E] E)
  have hf_sep : fE.Separable := hf_irr.separable
  let M := fE.SplittingField
  have _ : IsGalois E M := IsGalois.of_separable_splitting_field hf_sep
  obtain ⟨T, hT⟩ := exists_local_perturbation_bound E M f hf_mon hf_sep
    (Polynomial.IsSplittingField.splittingField fE)
  refine ⟨T, fun g hg_mon hg_deg hg_close ↦ ?_⟩
  obtain ⟨hg_sep, hg_split, φ, hφ_equiv⟩ := hT g hg_mon hg_deg hg_close
  let gE : E[X] := g.map (algebraMap 𝒪[E] E)
  have hcard_f : Fintype.card (fE.rootSet M) = fE.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hf_sep (Polynomial.SplittingField.splits fE)
  have hnonempty : Nonempty (fE.rootSet M) :=
    Fintype.card_pos_iff.mp (hcard_f ▸ hf_irr.natDegree_pos)
  let r₀ : fE.rootSet M := Classical.choice hnonempty
  let β₀ : gE.rootSet M := φ r₀
  let b : M := β₀.1
  have hfix_le : E⟮b⟯.fixingSubgroup ≤ E⟮(r₀ : M)⟯.fixingSubgroup := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    have hσb : σ b = b := hσ b (IntermediateField.mem_adjoin_simple_self E b)
    have hσr_mem : σ (r₀ : M) ∈ fE.rootSet M := by
      rw [mem_rootSet_of_ne hf_irr.ne_zero]
      have hr : aeval (r₀ : M) fE = 0 := aeval_eq_zero_of_mem_rootSet r₀.2
      have h1 := congrArg σ hr
      rwa [← Polynomial.aeval_algHom_apply, map_zero] at h1
    let r' : fE.rootSet M := ⟨σ (r₀ : M), hσr_mem⟩
    have heq_φ : (φ r' : M) = (φ r₀ : M) := (hφ_equiv σ r₀ r' rfl).trans hσb
    have hr'_eq : r' = r₀ := φ.injective (Subtype.ext heq_φ)
    have hσr : σ (r₀ : M) = (r₀ : M) := congrArg Subtype.val hr'_eq
    intro y hy
    have hy' : y ∈ (E⟮(r₀ : M)⟯).toSubalgebra := hy
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      fun z _ ↦ (Algebra.IsIntegral.isIntegral z).isAlgebraic] at hy'
    refine _root_.Algebra.adjoin_induction (fun z hz ↦ ?_) (fun c ↦ σ.commutes c)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv])
      (fun u v _ _ hu hv ↦ by rw [map_mul, hu, hv]) hy'
    rw [Set.mem_singleton_iff] at hz; subst hz; exact hσr
  have hdeg_r₀ : finrank E E⟮(r₀ : M)⟯ = fE.natDegree := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (r₀ : M))]
    have hmin_r₀ : minpoly E (r₀ : M) = fE :=
      (minpoly.eq_of_irreducible_of_monic hf_irr (aeval_eq_zero_of_mem_rootSet r₀.2)
        (hf_mon.map _)).symm
    rw [hmin_r₀]
  have hdeg_le : finrank E E⟮(r₀ : M)⟯ ≤ finrank E E⟮b⟯ := by
    have h1 := IntermediateField.finrank_fixedField_eq_card E⟮(r₀ : M)⟯.fixingSubgroup
    have h2 := IntermediateField.finrank_fixedField_eq_card E⟮b⟯.fixingSubgroup
    rw [IsGalois.fixedField_fixingSubgroup] at h1 h2
    have hmul1 := finrank_mul_finrank E E⟮(r₀ : M)⟯ M
    have hmul2 := finrank_mul_finrank E E⟮b⟯ M
    have hcard_le : Nat.card E⟮b⟯.fixingSubgroup ≤ Nat.card E⟮(r₀ : M)⟯.fixingSubgroup :=
      Subgroup.card_le_of_le hfix_le
    rw [h1] at hmul1; rw [h2] at hmul2
    have hpos : 0 < Nat.card E⟮(r₀ : M)⟯.fixingSubgroup := Nat.card_pos
    nlinarith
  have hdvd : minpoly E b ∣ gE := minpoly.dvd E b (aeval_eq_zero_of_mem_rootSet β₀.2)
  have hmin_deg_ge : gE.natDegree ≤ (minpoly E b).natDegree := by
    have hg_eq_f : gE.natDegree = fE.natDegree := by
      rw [hg_mon.natDegree_map, hg_deg, hf_mon.natDegree_map]
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral b), hg_eq_f,
      ← hdeg_r₀]
    exact hdeg_le
  have hmin_eq : minpoly E b = gE := by
    obtain ⟨q, hq⟩ := hdvd
    have hp_mon : (minpoly E b).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b)
    have hmul_mon : (minpoly E b * q).Monic := hq ▸ hg_mon.map (algebraMap 𝒪[E] E)
    have hq_mon : q.Monic := hp_mon.of_mul_monic_left hmul_mon
    have hdeg_add : gE.natDegree = (minpoly E b).natDegree + q.natDegree := by
      rw [hq, hp_mon.natDegree_mul hq_mon]
    have hq_deg0 : q.natDegree = 0 := by omega
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg0, mul_one]
  change Irreducible gE
  rw [← hmin_eq]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral b)

end WeilLocalLemma

end Algebra
