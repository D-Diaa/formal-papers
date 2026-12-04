module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.FormalInverse
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.WeylReflections
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertSeries
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Prime
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Coinvariant.HilbertSeries
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Free
public import TauCeti.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Chevalley--Shephard--Todd, Determinant Identity, and Frobenius Property of `C`

For a finite-dimensional semisimple Lie algebra `L` with non-degenerate Killing form over an
algebraically closed field `K` of characteristic zero, a Cartan subalgebra `H`, and a base `b` of
`RS := LieAlgebra.IsKilling.rootSystem H` with Weyl group `W := RS.weylGroup`, let
`R := SymmetricAlgebra K H`, `RW := TauCeti.linearInvariants H`, and `C := weylCoinvariant H`.

This module establishes:
1. **Chevalley--Shephard--Todd consequences**: `finrank_weylCoinvariant` (`dim_K C = |W|`),
   `free_symmetricAlgebra_over_linearInvariants`, `exists_basicInvariants_and_jacobian`
   (`jacobian B f = c * Δ` with `c ≠ 0`), and `exists_homogeneous_basis_weylCoinvariant`
   (`2 * ∑ j, deg j = |W| * |Φ⁺|`).
2. **Determinant identity**: `exists_det_weylAct_basis_eq` proves
   `det (weylAct H w (e j)) = c * Δ^(|W|/2)` for a nonzero scalar `c : K`.
3. **Frobenius property of `C`**: `weylCoinvariantFrobeniusEquiv : C ≃ₗ[K] Module.Dual K C`
   with `Φ x y = tr (x * y)`, implying
   `finrank_hom_weylCoinvariant : finrank K (V →ₗ[C] C) = finrank K V` for every
   finite-dimensional `C`-module `V`.
-/

public section

open LieAlgebra Module Representation SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra
open TauCeti.GradedAlgebra
open scoped Matrix

namespace LieModule

variable {K : Type} {L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-! ### 1. Chevalley--Shephard--Todd, Basic Invariants, and Homogeneous `RW`-Basis -/

section HomogeneousBasis

private lemma symEvalEquiv_smul_invariants (a : linearInvariants H) (p : SymmetricAlgebra K H) :
    symEvalEquiv H (a • p) = linearInvariantsEvalEquiv H a • symEvalEquiv H p := by
  rw [Subalgebra.smul_def, smul_eq_mul, map_mul, Subalgebra.smul_def, smul_eq_mul,
    coe_linearInvariantsEvalEquiv]

private lemma symEvalEquiv_symm_smul_invariants
    (a : (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraInvariants)
    (q : SymmetricAlgebra K (Dual K (Dual K H))) :
    (symEvalEquiv H).symm (a • q) =
      (linearInvariantsEvalEquiv H).symm a • (symEvalEquiv H).symm q := by
  apply (symEvalEquiv H).injective
  rw [AlgEquiv.apply_symm_apply, symEvalEquiv_smul_invariants,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Transporting a basis of `S(H**)` over `A'` to a basis of `S(H)` over `linearInvariants H`. -/
noncomputable def pullBasisFromEval {ι : Type*}
    (b' : Module.Basis ι
      (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraInvariants
      (SymmetricAlgebra K (Dual K (Dual K H)))) :
    Module.Basis ι (linearInvariants H) (SymmetricAlgebra K H) :=
  let v : ι → SymmetricAlgebra K H := fun i ↦ (symEvalEquiv H).symm (b' i)
  have hli : LinearIndependent (linearInvariants H) v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hmap := congrArg (symEvalEquiv H) hsum
    rw [map_sum, map_zero] at hmap
    have hsum' : ∑ j ∈ s, linearInvariantsEvalEquiv H (g j) • b' j = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hmap
      rw [symEvalEquiv_smul_invariants, AlgEquiv.apply_symm_apply]
    have h0 := linearIndependent_iff'.mp b'.linearIndependent s
      (fun j ↦ linearInvariantsEvalEquiv H (g j)) hsum' i hi
    exact (linearInvariantsEvalEquiv H).injective
      (h0.trans (map_zero (linearInvariantsEvalEquiv H)).symm)
  have hspan : ⊤ ≤ Submodule.span (linearInvariants H) (Set.range v) := by
    intro p _
    let c := b'.repr (symEvalEquiv H p)
    have hp : p = ∑ i ∈ c.support, (linearInvariantsEvalEquiv H).symm (c i) • v i := by
      have h1 := congrArg (symEvalEquiv H).symm (b'.linearCombination_repr (symEvalEquiv H p))
      rw [AlgEquiv.symm_apply_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ ↦ symEvalEquiv_symm_smul_invariants (c i) (b' i)
    rw [hp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  Module.Basis.mk hli hspan

theorem pullBasisFromEval_apply {ι : Type*}
    (b' : Module.Basis ι
      (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraInvariants
      (SymmetricAlgebra K (Dual K (Dual K H)))) (i : ι) :
    pullBasisFromEval b' i = (symEvalEquiv H).symm (b' i) := by
  rw [pullBasisFromEval, Module.Basis.mk_apply]

@[instance_reducible]
private noncomputable def weylGroupCardInvertible
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [Fintype (IsKilling.rootSystem H).weylGroup] :
    Invertible (Fintype.card (IsKilling.rootSystem H).weylGroup : K) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem finite_weylGroup (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    Finite (IsKilling.rootSystem H).weylGroup :=
  Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective

/-- `weylCoinvariant H` has dimension `|W|` over `K`. -/
theorem finrank_weylCoinvariant :
    Module.finrank K (weylCoinvariant H) =
      Nat.card (IsKilling.rootSystem H).weylGroup := by
  have _ := finite_weylGroup H
  let _ : Fintype (IsKilling.rootSystem H).weylGroup := Fintype.ofFinite _
  let _ := weylGroupCardInvertible (K := K) H
  rw [(weylCoinvariantEvalEquiv H).toLinearEquiv.finrank_eq]
  exact (IsKilling.rootSystem H).weylGroupRootRep
    |>.finrank_quotient_symmetricAlgebraHilbertIdeal_dual_of_pseudoreflectionSubgroup_eq_top
      (pseudoreflectionSubgroup_weylGroupRootRep_eq_top (H := H))
      (weylGroupRootRep_injective (H := H))

/-- `SymmetricAlgebra K H` is a free module over `linearInvariants H`. -/
theorem free_symmetricAlgebra_over_linearInvariants :
    Module.Free (linearInvariants H) (SymmetricAlgebra K H) := by
  have _ := finite_weylGroup H
  let _ : Fintype (IsKilling.rootSystem H).weylGroup := Fintype.ofFinite _
  let _ := weylGroupCardInvertible (K := K) H
  have _ := (IsKilling.rootSystem H).weylGroupRootRep
    |>.faithfullyFlat_symmetricAlgebra_dual_of_pseudoreflectionSubgroup_eq_top
      (pseudoreflectionSubgroup_weylGroupRootRep_eq_top (H := H))
  obtain ⟨_, b', _⟩ :=
    (IsKilling.rootSystem H).weylGroupRootRep.dual.exists_basis_quotient_mk_eq_of_flat
  exact Module.Free.of_basis (pullBasisFromEval b')

private lemma weylGroupRootRep_dual_injective :
    Function.Injective (IsKilling.rootSystem H).weylGroupRootRep.dual := by
  intro u v huv
  have hinv : u⁻¹ = v⁻¹ := weylGroupRootRep_injective <| LinearMap.ext fun μ ↦ by
    apply sub_eq_zero.mp
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro ψ
    have hψ := congrArg (fun g : Module.End K (Dual K (Dual K H)) ↦ g ψ μ) huv
    rw [map_sub, sub_eq_zero]; exact hψ
  exact inv_injective hinv

/-- **Existence of homogeneous basic invariants** for `linearInvariants H` together with their
exact Jacobian formula `jacobian B f = c * Δ` (`c ≠ 0`). -/
theorem exists_basicInvariants_and_jacobian (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    ∃ (f : Fin (Module.finrank K H) → linearInvariants H) (d : Fin (Module.finrank K H) → ℕ),
      (∀ i, 0 < d i ∧ (f i : SymmetricAlgebra K H) ∈ homogeneousSubmodule K H (d i)) ∧
      Function.Bijective (MvPolynomial.aeval (R := K) f) ∧
      (∑ i, (d i - 1) = (posRootsFinset (IsKilling.rootSystem H) b).card) ∧
      (∏ i, d i = Nat.card (IsKilling.rootSystem H).weylGroup) ∧
      ∃ c : K, c ≠ 0 ∧
        jacobian B (fun i ↦ (f i : SymmetricAlgebra K H)) =
          algebraMap K _ c * weylDiscriminant b := by
  classical
  have _ := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite _
  let _ := weylGroupCardInvertible (K := K) H
  have hG := pseudoreflectionSubgroup_weylGroupRootRep_eq_top (H := H)
  have hρ := weylGroupRootRep_injective (H := H)
  have hdim : Module.finrank K (Dual K H) = Module.finrank K H := Subspace.dual_finrank_eq
  obtain ⟨f₀, hf₀, hbij₀⟩ :=
    RS.weylGroupRootRep
      |>.exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top
        hG
  let eIdx : Fin (Module.finrank K H) ≃ Fin (Module.finrank K (Dual K H)) := finCongr hdim.symm
  let f' := f₀ ∘ eIdx
  choose d₀ hd₀_pos hd₀_mem using hf₀
  let d := d₀ ∘ eIdx
  have hbij' : Function.Bijective (MvPolynomial.aeval (R := K) f') := by
    have hcomp : MvPolynomial.aeval (R := K) f' =
        (MvPolynomial.aeval (R := K) f₀).comp (MvPolynomial.rename eIdx) := by ext i; simp [f']
    rw [hcomp]
    exact hbij₀.comp (MvPolynomial.renameEquiv K eIdx).bijective
  let f : Fin (Module.finrank K H) → linearInvariants H :=
    fun i ↦ (linearInvariantsEvalEquiv H).symm (f' i)
  have hbij : Function.Bijective (MvPolynomial.aeval (R := K) f) := by
    have hcomp : MvPolynomial.aeval (R := K) f =
        (linearInvariantsEvalEquiv H).symm.toAlgHom.comp (MvPolynomial.aeval (R := K) f') := by
      ext i; simp [f]
    rw [hcomp]
    exact (linearInvariantsEvalEquiv H).symm.bijective.comp hbij'
  have hf_mem : ∀ i, 0 < d i ∧ (f i : SymmetricAlgebra K H) ∈ homogeneousSubmodule K H (d i) := by
    intro i
    refine ⟨hd₀_pos (eIdx i), ?_⟩
    have heq : (f i : SymmetricAlgebra K H) = (symEvalEquiv H).symm (f' i : _) := by
      apply (symEvalEquiv H).injective
      rw [← coe_linearInvariantsEvalEquiv, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [heq, symEvalEquiv_symm_def]
    exact map_mem_homogeneousSubmodule (Module.evalEquiv K H).symm.toLinearMap (hd₀_mem (eIdx i))
  have hsum : ∑ i, (d i - 1) = (posRootsFinset RS b).card := by
    change ∑ i, (d₀ (eIdx i) - 1) = (posRootsFinset RS b).card
    rw [RS.weylGroupRootRep.sum_sub_one_eq_card_of_bijective_aeval_symmetricAlgebraInvariants_dual
      hρ (fun i ↦ hd₀_mem (eIdx i)) hbij']
    exact card_pseudoreflections_weylGroupRootRep b
  have hprod : ∏ i, d i = Nat.card RS.weylGroup := by
    change ∏ i, d₀ (eIdx i) = Nat.card RS.weylGroup
    rw [Nat.card_eq_fintype_card]
    exact RS.weylGroupRootRep.dual.prod_eq_card_of_bijective_aeval_symmetricAlgebraInvariants
      (weylGroupRootRep_dual_injective (H := H)) (fun i ↦ hd₀_mem (eIdx i)) hbij'
  let B' := B.map (Module.evalEquiv K H)
  have hex (U : RS.weylGroupRootRep.reflectingHyperplanes) :
      ∃ α ∈ posRootsFinset RS b, LinearMap.ker (RS.coroot' α) = U.1 :=
    Finset.mem_image.mp (reflectingHyperplanes_weylGroupRootRep b ▸ U.2)
  choose α_of hα_mem hα_ker using hex
  let ℓ : RS.weylGroupRootRep.reflectingHyperplanes → Dual K (Dual K H) :=
    fun U ↦ RS.coroot' (α_of U)
  obtain ⟨c, hc0, hJ'⟩ :=
    RS.weylGroupRootRep.exists_jacobian_eq_algebraMap_mul_prod_dual_inertia_sub_one
      hρ B' ℓ hα_ker (fun i ↦ hd₀_mem (eIdx i)) hbij'
  have hprod_eq :
      (∏ U : RS.weylGroupRootRep.reflectingHyperplanes,
        ι K (Dual K (Dual K H)) (ℓ U) ^
          (let _ := RS.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
           Nat.card ((Ideal.span {ι K (Dual K (Dual K H)) (ℓ U)}).inertia RS.weylGroup) - 1)) =
      symEvalEquiv H (weylDiscriminant b) := by
    rw [weylDiscriminant_def, map_prod]
    have hexp (U : RS.weylGroupRootRep.reflectingHyperplanes) :
        (let _ := RS.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
         Nat.card ((Ideal.span {ι K (Dual K (Dual K H)) (ℓ U)}).inertia RS.weylGroup) - 1) = 1 :=
      Nat.sub_eq_of_eq_add (card_inertia_coroot_eq_two (H := H) (α_of U))
    simp_rw [hexp, pow_one]
    refine Finset.prod_bij (fun U _ ↦ α_of U) (fun U _ ↦ hα_mem U) ?_ ?_ ?_
    · intro U₁ _ U₂ _ heq; exact Subtype.ext (by rw [← hα_ker U₁, ← hα_ker U₂, heq])
    · intro α hα
      have hU : LinearMap.ker (RS.coroot' α) ∈ RS.weylGroupRootRep.reflectingHyperplanes := by
        rw [reflectingHyperplanes_weylGroupRootRep b]; exact Finset.mem_image_of_mem _ hα
      exact ⟨⟨LinearMap.ker (RS.coroot' α), hU⟩, Finset.mem_univ _,
        ker_coroot'_injOn_posRoots b (hα_mem _) hα (hα_ker _)⟩
    · intro U _
      rw [symEvalEquiv_ι]
      congr 1
  have hJmap : symEvalEquiv H (jacobian B (fun i ↦ (f i : SymmetricAlgebra K H))) =
      jacobian B' (fun i ↦ (f₀ (eIdx i) : SymmetricAlgebra K (Dual K (Dual K H)))) := by
    have hderiv (i j : Fin (Module.finrank K H)) :
        symEvalEquiv H (pderiv (B.coord j) (f i : SymmetricAlgebra K H)) =
          pderiv (B'.coord j) (f₀ (eIdx i) : SymmetricAlgebra K (Dual K (Dual K H))) := by
      have hf_eq : symEvalEquiv H (f i : SymmetricAlgebra K H) = (f₀ (eIdx i) : _) := by
        rw [← coe_linearInvariantsEvalEquiv]; simp [f, f']
      rw [← hf_eq]
      generalize (f i : SymmetricAlgebra K H) = p
      induction p using SymmetricAlgebra.induction with
      | algebraMap r => simp
      | ι h =>
        rw [pderiv_ι, symEvalEquiv_ι, pderiv_ι, AlgEquiv.commutes]
        congr 1
        simp only [B', Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]
        exact congrArg (fun x ↦ B.repr x j) ((Module.evalEquiv K H).symm_apply_apply h).symm
      | mul p q hp hq => simp [map_mul, hp, hq]
      | add p q hp hq => simp [map_add, hp, hq]
    rw [jacobian_def, jacobian_def]
    change (symEvalEquiv H).toAlgHom.toRingHom (jacobianMatrix B _).det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, jacobianMatrix_apply, jacobianMatrix_apply]
    exact hderiv i j
  refine ⟨f, d, hf_mem, hbij, hsum, hprod, c, hc0, ?_⟩
  apply (symEvalEquiv H).injective
  rw [hJmap, hJ', hprod_eq, map_mul, AlgEquiv.commutes]

omit [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [FiniteDimensional K L] in
/-- For an internally `ℕ`-graded `K`-vector space with a finite homogeneous basis `wB` of degrees
`deg`, the number of basis vectors of degree `n` equals `finrank K (P n)`. -/
private lemma card_filter_deg_eq_finrank_piece {A ι : Type*} [AddCommGroup A] [Module K A]
    [Fintype ι] (P : ℕ → Submodule K A) (hdecomp : DirectSum.IsInternal P)
    (wB : Module.Basis ι K A) (deg : ι → ℕ) (hw : ∀ j, wB j ∈ P (deg j)) (n : ℕ) :
    (Finset.univ.filter fun j : ι ↦ deg j = n).card = Module.finrank K (P n) := by
  classical
  let S_n := Finset.univ.filter fun j : ι ↦ deg j = n
  let fam : S_n → P n := fun j ↦ ⟨wB j.1, (Finset.mem_filter.mp j.2).2 ▸ hw j.1⟩
  have hli : LinearIndependent K fam :=
    LinearIndependent.of_comp (P n).subtype
      (wB.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hspan : Submodule.span K (Set.range fam) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_exp : x = ∑ j : ι, wB.repr x j • wB j := (wB.sum_repr x).symm
    have hzero : ∀ j : ι, deg j ≠ n → wB.repr x j = 0 := by
      intro j hjne
      let _ := hdecomp.chooseDecomposition
      have hdec_x : (DirectSum.decompose P x (deg j) : A) = 0 := by
        rw [DirectSum.decompose_of_mem_ne P hx hjne.symm]
      have hdec_sum_fn : ∀ (s : Finset ι) (f : ι → A),
          (DirectSum.decompose P (∑ k ∈ s, f k) (deg j) : A) =
            ∑ k ∈ s, (DirectSum.decompose P (f k) (deg j) : A) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have hadd : DirectSum.decompose P (f a + ∑ k ∈ s, f k) =
              DirectSum.decompose P (f a) + DirectSum.decompose P (∑ k ∈ s, f k) :=
            map_add (DirectSum.decomposeAddEquiv P) _ _
          rw [hadd, DirectSum.add_apply, Submodule.coe_add]
      have hdec_sum : (DirectSum.decompose P x (deg j) : A) =
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ deg k = deg j), wB.repr x k • wB k := by
        conv_lhs => rw [hx_exp]
        rw [hdec_sum_fn,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ deg k = deg j)]
        have h1 : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ deg k = deg j),
            (DirectSum.decompose P (wB.repr x k • wB k) (deg j) : A) =
            ∑ k ∈ Finset.univ.filter (fun k : ι ↦ deg k = deg j), wB.repr x k • wB k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hmem : wB.repr x k • wB k ∈ P (deg j) :=
            Submodule.smul_mem _ _ ((Finset.mem_filter.mp hk).2 ▸ hw k)
          rw [DirectSum.decompose_of_mem_same P hmem]
        have h2 : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ ¬ deg k = deg j),
            (DirectSum.decompose P (wB.repr x k • wB k) (deg j) : A) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hmem : wB.repr x k • wB k ∈ P (deg k) := Submodule.smul_mem _ _ (hw k)
          rw [DirectSum.decompose_of_mem_ne P hmem (Finset.mem_filter.mp hk).2]
        rw [h1, h2, add_zero]
      rw [hdec_x] at hdec_sum
      have hcoeff := Fintype.linearIndependent_iff.mp wB.linearIndependent
        (fun k ↦ if deg k = deg j then wB.repr x k else 0) (by
          simpa [Finset.sum_ite] using hdec_sum.symm)
      simpa using hcoeff j
    have hx_in : x = ∑ j : S_n, wB.repr x j.1 • (fam j : A) := by
      conv_lhs => rw [hx_exp]
      rw [← Finset.sum_filter_of_ne (p := fun j ↦ deg j = n) (fun j _ hne ↦ by
        by_contra h; exact hne (by rw [hzero j h, zero_smul]))]
      exact (Finset.sum_coe_sort S_n (fun j ↦ wB.repr x j • wB j)).symm
    have hx_sub : (⟨x, hx⟩ : P n) = ∑ j : S_n, wB.repr x j.1 • fam j :=
      Subtype.ext (by simpa [Submodule.coe_sum] using hx_in)
    rw [hx_sub]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge), Fintype.card_coe]

/-- Derivative of a product of polynomials evaluated at `1`:
`2 * (∏ Q_i)'(1) = (∏ d_i) * ∑ (d_i - 1)`. -/
private lemma two_mul_derivative_prod_eval_one {ι : Type*} (s : Finset ι)
    (Q : ι → Polynomial ℤ) (d : ι → ℤ)
    (hQ_eval : ∀ i ∈ s, (Q i).eval 1 = d i)
    (hQ_deriv : ∀ i ∈ s, 2 * (Polynomial.derivative (Q i)).eval 1 = d i * (d i - 1)) :
    2 * (Polynomial.derivative (∏ i ∈ s, Q i)).eval 1 =
      (∏ i ∈ s, d i) * ∑ i ∈ s, (d i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod_eval : (∏ i ∈ s, Q i).eval 1 = ∏ i ∈ s, d i := by
      change Polynomial.evalRingHom (1 : ℤ) (∏ i ∈ s, Q i) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun i hi ↦ hQ_eval i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      mul_add, ← mul_assoc, hQ_deriv a (Finset.mem_insert_self a s), hprod_eval,
      hQ_eval a (Finset.mem_insert_self a s), mul_left_comm 2 (d a),
      ih (fun i hi ↦ hQ_eval i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hQ_deriv i (Finset.mem_insert_of_mem hi))]
    ring

/-- If a polynomial `P : Polynomial ℤ` has `P.coeff n = #{j | deg j = n}` for all `n`, then
`∑ j, deg j = (derivative P).eval 1`. -/
private lemma sum_deg_eq_derivative_eval_one {ι : Type*} [Fintype ι]
    (deg : ι → ℕ) (P : Polynomial ℤ)
    (hcoeff : ∀ n : ℕ, ((Finset.univ.filter fun j : ι ↦ deg j = n).card : ℤ) = P.coeff n) :
    (∑ j : ι, (deg j : ℤ)) = (Polynomial.derivative P).eval 1 := by
  classical
  have hbound : ∀ j : ι, deg j ∈ P.support := fun j ↦ by
    rw [Polynomial.mem_support_iff, ← hcoeff (deg j)]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j, by simp⟩).ne'
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn))
  have htop0 : (Polynomial.derivative P).coeff P.natDegree = 0 := by
    rw [Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
  have heval := Polynomial.eval_eq_sum_range' (p := Polynomial.derivative P)
    (n := P.natDegree + 1) (x := (1 : ℤ))
    (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)))
  calc ∑ j : ι, (deg j : ℤ)
      = ∑ n ∈ P.support, ∑ j ∈ Finset.univ.filter (fun j ↦ deg j = n), (deg j : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hbound j)]
    _ = ∑ n ∈ P.support, (Finset.univ.filter (fun j : ι ↦ deg j = n)).card * (n : ℤ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]]; simp
    _ = ∑ n ∈ P.support, (n : ℤ) * P.coeff n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hcoeff n, mul_comm]
    _ = ∑ n ∈ Finset.range (P.natDegree + 1), (n : ℤ) * P.coeff n :=
        Finset.sum_subset hsub fun n _ hn ↦ by
          rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    _ = ∑ k ∈ Finset.range P.natDegree, ((k + 1 : ℕ) : ℤ) * P.coeff (k + 1) := by
        rw [Finset.sum_range_succ']; simp
    _ = ∑ k ∈ Finset.range (P.natDegree + 1),
          (Polynomial.derivative P).coeff k * (1 : ℤ) ^ k := by
        rw [Finset.sum_range_succ, htop0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_derivative, one_pow, mul_one, mul_comm]; push_cast; rfl
    _ = (Polynomial.derivative P).eval 1 := heval.symm

/-- Hilbert-series cancellation: if `F = S * ∏ (1 - X^{d_i})` and `S * (1 - X)^r = 1`, then
`F = ∏ (∑_{k < d_i} X^k)` as formal power series over `ℤ`. -/
private lemma powerSeries_eq_prod_geom {r : ℕ} (d₀ : Fin r → ℕ) (F S : PowerSeries ℤ)
    (hhilb : F = S * ∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ) ^ d₀ i))
    (hsym : S * (1 - PowerSeries.X) ^ r = 1) :
    F = ((∏ i : Fin r, (∑ k ∈ Finset.range (d₀ i), (Polynomial.X : Polynomial ℤ) ^ k) :
      Polynomial ℤ) : PowerSeries ℤ) := by
  let Q (i : Fin r) : Polynomial ℤ := ∑ k ∈ Finset.range (d₀ i), Polynomial.X ^ k
  have hfactor : (∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ) ^ d₀ i)) =
      ((∏ i : Fin r, Q i : Polynomial ℤ) : PowerSeries ℤ) * (1 - PowerSeries.X) ^ r := by
    have hPcoe : ((∏ i : Fin r, Q i : Polynomial ℤ) : PowerSeries ℤ) =
        ∏ i : Fin r, (Q i : PowerSeries ℤ) :=
      map_prod Polynomial.coeToPowerSeries.ringHom Q Finset.univ
    have hpow_r : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ r =
        ∏ _ : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hPcoe, hpow_r, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hQcoe : (Q i : PowerSeries ℤ) =
        ∑ k ∈ Finset.range (d₀ i), (PowerSeries.X : PowerSeries ℤ) ^ k := by
      change Polynomial.coeToPowerSeries.ringHom (∑ k ∈ Finset.range (d₀ i), Polynomial.X ^ k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_pow]; simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [hQcoe]
    simpa [mul_comm] using (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (d₀ i)).symm
  have hcancel : F * (1 - PowerSeries.X) ^ r =
      ((∏ i : Fin r, Q i : Polynomial ℤ) : PowerSeries ℤ) * (1 - PowerSeries.X) ^ r := by
    rw [hhilb, mul_right_comm, hsym, one_mul, hfactor]
  have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ r) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow r
  exact hunit.mul_right_cancel hcancel

private lemma two_mul_derivative_geom_eval_one (n : ℕ) :
    2 * (Polynomial.derivative (∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ k)).eval 1 =
      (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, map_add, Polynomial.eval_add, mul_add, ih,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    push_cast; ring

/-- Hilbert-series degree-sum formula for any `W`-indexed degree function whose counts match the
graded pieces of the coinvariant algebra of `H**`. -/
private lemma two_mul_sum_deg_eq_of_hilbert (b : (IsKilling.rootSystem H).Base)
    [Fintype (IsKilling.rootSystem H).weylGroup]
    (deg : (IsKilling.rootSystem H).weylGroup → ℕ)
    (hcount : ∀ n : ℕ,
      (let _ := Classical.decEq (IsKilling.rootSystem H).weylGroup
       (Finset.univ.filter fun j : (IsKilling.rootSystem H).weylGroup ↦ deg j = n).card) =
        Module.finrank K (quotientPiece (homogeneousSubmodule K (Dual K (Dual K H)))
          (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal n)) :
    2 * ∑ j : (IsKilling.rootSystem H).weylGroup, deg j =
      Nat.card (IsKilling.rootSystem H).weylGroup *
        (posRootsFinset (IsKilling.rootSystem H) b).card := by
  classical
  let RS := IsKilling.rootSystem H
  let _ := weylGroupCardInvertible (K := K) H
  have hG := pseudoreflectionSubgroup_weylGroupRootRep_eq_top (H := H)
  have hρ := weylGroupRootRep_injective (H := H)
  let I' := RS.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal
  let P_piece (n : ℕ) := quotientPiece (homogeneousSubmodule K (Dual K (Dual K H))) I' n
  obtain ⟨f₀, hf₀, hbij₀⟩ :=
    RS.weylGroupRootRep
      |>.exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top
        hG
  choose d₀ hd₀_pos hd₀_mem using hf₀
  have hhilb :=
    mk_finrank_quotientPiece_symmetricAlgebraHilbertIdeal_dual_of_pseudoreflectionSubgroup_eq_top
      (S := ℤ) RS.weylGroupRootRep hG f₀ d₀ hd₀_pos hd₀_mem hbij₀
  let r := Module.finrank K (Dual K H)
  have hr_eq : Module.finrank K (Dual K (Dual K H)) = r := Subspace.dual_finrank_eq
  let Q (i : Fin r) : Polynomial ℤ := ∑ k ∈ Finset.range (d₀ i), Polynomial.X ^ k
  let P : Polynomial ℤ := ∏ i : Fin r, Q i
  have hpoly : PowerSeries.mk (fun n ↦ (Module.finrank K (P_piece n) : ℤ)) =
      (P : PowerSeries ℤ) := by
    have hsym := TauCeti.SymmetricAlgebra.mk_finrank_mul_one_sub_X_pow K (Dual K (Dual K H)) ℤ
    rw [hr_eq] at hsym
    exact powerSeries_eq_prod_geom d₀ _ _ hhilb hsym
  have hcoeff_P (n : ℕ) : (Module.finrank K (P_piece n) : ℤ) = P.coeff n := by
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hpoly
  have hsum_deg_int : (∑ j : RS.weylGroup, (deg j : ℤ)) = (Polynomial.derivative P).eval 1 :=
    sum_deg_eq_derivative_eval_one deg P (fun n ↦ by
      have hc := hcount n; rw [← hcoeff_P n]; exact_mod_cast hc)
  have hQ_eval (i : Fin r) : (Q i).eval 1 = (d₀ i : ℤ) := by
    change Polynomial.evalRingHom (1 : ℤ) (Q i) = (d₀ i : ℤ)
    simp [Q, map_sum]
  have hP_deriv : 2 * (Polynomial.derivative P).eval 1 =
      (∏ i : Fin r, (d₀ i : ℤ)) * ∑ i : Fin r, ((d₀ i : ℤ) - 1) :=
    two_mul_derivative_prod_eval_one Finset.univ Q (fun i ↦ (d₀ i : ℤ))
      (fun i _ ↦ hQ_eval i) (fun i _ ↦ two_mul_derivative_geom_eval_one (d₀ i))
  have hsum_d0 : ∑ i : Fin r, (d₀ i - 1) = (posRootsFinset RS b).card := by
    rw [RS.weylGroupRootRep.sum_sub_one_eq_card_of_bijective_aeval_symmetricAlgebraInvariants_dual
      hρ hd₀_mem hbij₀]
    convert card_pseudoreflections_weylGroupRootRep b
  have hprod_d0 : ∏ i : Fin r, d₀ i = Nat.card RS.weylGroup := by
    rw [Nat.card_eq_fintype_card]
    exact RS.weylGroupRootRep.dual.prod_eq_card_of_bijective_aeval_symmetricAlgebraInvariants
      (weylGroupRootRep_dual_injective (H := H)) hd₀_mem hbij₀
  have hZ : (2 * ∑ j : RS.weylGroup, deg j : ℤ) =
      (Nat.card RS.weylGroup * (posRootsFinset RS b).card : ℤ) := by
    push_cast
    rw [hsum_deg_int, hP_deriv, ← hprod_d0, ← hsum_d0]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (hd₀_pos i), Nat.cast_one]
  exact_mod_cast hZ

/-- **Existence of a homogeneous `RW`-basis `(e_j)_{j : W}` of `S(H)` lifting a `K`-basis of
`weylCoinvariant H`**, with degree sum `2 * ∑ j, deg j = |W| * |Φ⁺|`. -/
theorem exists_homogeneous_basis_weylCoinvariant (b : (IsKilling.rootSystem H).Base)
    [Fintype (IsKilling.rootSystem H).weylGroup] :
    ∃ (e : Module.Basis (IsKilling.rootSystem H).weylGroup (linearInvariants H)
        (SymmetricAlgebra K H))
      (v : Module.Basis (IsKilling.rootSystem H).weylGroup K (weylCoinvariant H))
      (deg : (IsKilling.rootSystem H).weylGroup → ℕ),
      (∀ j, e j ∈ homogeneousSubmodule K H (deg j)) ∧
      (∀ j, Ideal.Quotient.mk (weylHilbertIdeal H) (e j) = v j) ∧
      2 * ∑ j : (IsKilling.rootSystem H).weylGroup, deg j =
        Nat.card (IsKilling.rootSystem H).weylGroup *
          (posRootsFinset (IsKilling.rootSystem H) b).card := by
  classical
  let RS := IsKilling.rootSystem H
  let _ := weylGroupCardInvertible (K := K) H
  have hG := pseudoreflectionSubgroup_weylGroupRootRep_eq_top (H := H)
  have hρ := weylGroupRootRep_injective (H := H)
  have _ := RS.weylGroupRootRep
    |>.faithfullyFlat_symmetricAlgebra_dual_of_pseudoreflectionSubgroup_eq_top hG
  obtain ⟨t, b', v', hbh', hmk'⟩ := RS.weylGroupRootRep.dual.exists_basis_quotient_mk_eq_of_flat
  have hcard_t : Nat.card t = Nat.card RS.weylGroup := by
    rw [← Module.finrank_eq_nat_card_basis v',
      RS.weylGroupRootRep
        |>.finrank_quotient_symmetricAlgebraHilbertIdeal_dual_of_pseudoreflectionSubgroup_eq_top
          hG hρ]
  have _ : Finite t := Nat.finite_of_card_ne_zero (by rw [hcard_t]; exact Nat.card_pos.ne')
  let _ : Fintype t := Fintype.ofFinite t
  let eW : RS.weylGroup ≃ t :=
    (Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard_t)).symm
  let e : Module.Basis RS.weylGroup (linearInvariants H) (SymmetricAlgebra K H) :=
    (pullBasisFromEval b').reindex eW.symm
  let v : Module.Basis RS.weylGroup K (weylCoinvariant H) :=
    (v'.map (weylCoinvariantEvalEquiv H).symm.toLinearEquiv).reindex eW.symm
  choose deg' hdeg' using hbh'
  let deg : RS.weylGroup → ℕ := fun j ↦ deg' (eW j)
  have he_hom : ∀ j, e j ∈ homogeneousSubmodule K H (deg j) := by
    intro j
    rw [show e j = pullBasisFromEval b' (eW j) from by simp [e],
      pullBasisFromEval_apply, symEvalEquiv_symm_def]
    exact map_mem_homogeneousSubmodule (Module.evalEquiv K H).symm.toLinearMap (hdeg' (eW j))
  have he_mk : ∀ j, Ideal.Quotient.mk (weylHilbertIdeal H) (e j) = v j := by
    intro j
    apply (weylCoinvariantEvalEquiv H).injective
    rw [show e j = pullBasisFromEval b' (eW j) from by simp [e],
      show v j = (weylCoinvariantEvalEquiv H).symm (v' (eW j)) from by simp [v],
      weylCoinvariantEvalEquiv_mk, pullBasisFromEval_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, hmk' (eW j)]
  let I' := RS.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal
  let P_piece (n : ℕ) := quotientPiece (homogeneousSubmodule K (Dual K (Dual K H))) I' n
  have hdecomp : DirectSum.IsInternal P_piece :=
    isInternal_quotientPiece _ I' (Representation.isHomogeneous_symmetricAlgebraHilbertIdeal _)
  have hcount (n : ℕ) :
      (Finset.univ.filter fun j : RS.weylGroup ↦ deg j = n).card = Module.finrank K (P_piece n) :=
    card_filter_deg_eq_finrank_piece P_piece hdecomp (v'.reindex eW.symm) deg
      (fun j ↦ by
        simp only [Module.Basis.reindex_apply, Equiv.symm_symm, ← hmk' (eW j)]
        exact mk_mem_quotientPiece _ I' (hdeg' (eW j))) n
  exact ⟨e, v, deg, he_hom, he_mk, two_mul_sum_deg_eq_of_hilbert b deg hcount⟩

end HomogeneousBasis

/-! ### 2. Determinant Identity and Frobenius Property of `C` -/

section Frobenius

/-- For any root `α`, `ι (coroot α)` divides `p - weylAct (ofIdx α) p` in `SymmetricAlgebra K H`. -/
theorem ι_coroot_dvd_sub_weylAct_ofIdx (α : H.root) (p : SymmetricAlgebra K H) :
    ι K H ((IsKilling.rootSystem H).coroot α) ∣
      p - weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) p := by
  have hσ : ∀ h : H, h - weylCorootRep H
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) h ∈
      K ∙ (IsKilling.rootSystem H).coroot α := fun h ↦ by
    rw [weylCorootRep_ofIdx, RootPairing.coreflection_apply, sub_sub_cancel]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  rw [weylAct_def]
  exact SymmetricAlgebra.ι_dvd_sub_map hσ p

/-- When `H.root` is nonempty, `2 ∣ Nat.card W`. -/
theorem two_dvd_card_weylGroup_of_nonempty (hne : Nonempty H.root) :
    2 ∣ Nat.card (IsKilling.rootSystem H).weylGroup := by
  have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
  obtain ⟨α⟩ := hne
  let s := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α
  have hsq : s ^ 2 = 1 := by
    rw [sq]; exact RootPairing.weylGroup.ofIdx_mul_self _ α
  have hord : orderOf s = 2 :=
    orderOf_eq_prime hsq (weylGroup_ofIdx_ne_one α)
  rw [← hord]
  exact orderOf_dvd_natCard s

/-- **Row-operation divisibility lemma**: for any `W × W` matrix `M` over a commutative ring `S`,
any involution `s ≠ 1` in `W`, and any element `ℓ : S`, if `ℓ ∣ M u j - M (s * u) j` for all
`u, j : W`, then `ℓ ^ (Nat.card W / 2) ∣ M.det`. -/
theorem pow_card_div_two_dvd_det_of_involution {W S : Type*} [Group W] [Fintype W] [DecidableEq W]
    [CommRing S] (M : Matrix W W S) {s : W} (hs_sq : s * s = 1) (hs_ne : s ≠ 1) {ℓ : S}
    (hdvd : ∀ u j : W, ℓ ∣ M u j - M (s * u) j) :
    ℓ ^ (Nat.card W / 2) ∣ M.det := by
  classical
  let r_rel : W → W → Prop := fun u v ↦ u = v ∨ u = s * v
  have hr_eq : Equivalence r_rel :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
       (fun h ↦ Or.inr (by rw [h, ← mul_assoc, hs_sq, one_mul])),
     fun h1 h2 ↦ by
       rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
       · exact Or.inr rfl
       · exact Or.inl (by rw [← mul_assoc, hs_sq, one_mul])⟩
  let setoidW : Setoid W := ⟨r_rel, hr_eq⟩
  let T' : Finset W := Finset.univ.image (fun q : Quotient setoidW ↦ Quotient.out q)
  have hT_swap (u : W) : u ∈ T' ↔ s * u ∉ T' := by
    have hsu_ne : s * u ≠ u := fun h ↦ hs_ne (mul_right_cancel (h.trans (one_mul u).symm))
    have hqeq : Quotient.mk setoidW u = Quotient.mk setoidW (s * u) :=
      Quotient.sound (Or.inr (by rw [← mul_assoc, hs_sq, one_mul]))
    have hmem_iff (x : W) : x ∈ T' ↔ Quotient.out (Quotient.mk setoidW x) = x := by
      simp only [T', Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q, hq⟩ ↦ by subst hq; rw [Quotient.out_eq], fun h ↦ ⟨Quotient.mk setoidW x, h⟩⟩
    have hout : Quotient.out (Quotient.mk setoidW u) = u ∨
        Quotient.out (Quotient.mk setoidW u) = s * u :=
      Quotient.exact (Quotient.out_eq (Quotient.mk setoidW u))
    rw [hmem_iff u, hmem_iff (s * u), ← hqeq]
    rcases hout with h | h <;> simp [h, hsu_ne, hsu_ne.symm]
  have hcard_compl : (Finset.univ.filter fun u : W ↦ u ∉ T').card = Nat.card W / 2 := by
    have hbij : (Finset.univ.filter fun u : W ↦ u ∈ T').card =
        (Finset.univ.filter fun u : W ↦ u ∉ T').card := by
      refine Finset.card_bij (fun u _ ↦ s * u) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_swap u).mp (Finset.mem_filter.mp hu).2⟩
      · intro v hv
        refine ⟨s * v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by rw [← mul_assoc, hs_sq, one_mul]⟩
        rw [hT_swap (s * v), ← mul_assoc, hs_sq, one_mul]
        exact (Finset.mem_filter.mp hv).2
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u : W ↦ u ∈ T')
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hbij] at hsum
    omega
  let U : Matrix W W S := Matrix.of fun u v ↦
    if v = u then 1 else if u ∉ T' ∧ v = s * u then -1 else 0
  have hUdet : U.det = 1 := by
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm W)]
    · simp [U]
    · intro σ _ hσ
      have hprod : ∏ u : W, U (σ u) u = 0 := by
        by_contra hne
        apply hσ
        have hfix_not : ∀ u : W, u ∉ T' → σ u = u := by
          intro u hu
          have h0 : U (σ u) u ≠ 0 := fun hz ↦ hne (Finset.prod_eq_zero (Finset.mem_univ u) hz)
          simp only [U, Matrix.of_apply] at h0
          by_cases heq : u = σ u
          · exact heq.symm
          · simp only [heq, ↓reduceIte] at h0
            by_cases hcond : σ u ∉ T' ∧ u = s * σ u
            · exfalso
              have hsu : s * u ∈ T' := by
                have := (hT_swap (s * u)).mpr
                rw [← mul_assoc, hs_sq, one_mul] at this
                exact this hu
              have hσeq : σ u = s * u := by
                have h1 : s * u = σ u := by
                  calc s * u = s * (s * σ u) := congrArg (s * ·) hcond.2
                    _ = (s * s) * σ u := (mul_assoc s s (σ u)).symm
                    _ = σ u := by rw [hs_sq, one_mul]
                exact h1.symm
              exact hcond.1 (hσeq ▸ hsu)
            · simp [hcond] at h0
        ext u
        simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hu : u ∉ T'
        · exact hfix_not u hu
        · push Not at hu
          have hσu_in : σ u ∈ T' := by
            by_contra hnot
            exact hnot (by rw [σ.injective (hfix_not (σ u) hnot)]; exact hu)
          have h0 : U (σ u) u ≠ 0 := fun hz ↦ hne (Finset.prod_eq_zero (Finset.mem_univ u) hz)
          simp only [U, Matrix.of_apply, hσu_in, not_true_eq_false, false_and, ↓reduceIte] at h0
          by_contra hne'
          have hne'' : u ≠ σ u := Ne.symm hne'
          simp [hne''] at h0
      rw [hprod, smul_zero]
    · simp
  have hUM (u j : W) : (U * M) u j = if u ∈ T' then M u j else M u j - M (s * u) j := by
    rw [Matrix.mul_apply]
    have hsu_ne : s * u ≠ u := fun h ↦ hs_ne (mul_right_cancel (h.trans (one_mul u).symm))
    by_cases hu : u ∈ T'
    · simp only [hu, ↓reduceIte]
      rw [Finset.sum_eq_single u]
      · simp [U]
      · intro v _ hvu; simp [U, hvu, hu]
      · simp
    · simp only [hu, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsu_ne, Finset.mem_univ _⟩)]
      have hrest : ∑ v ∈ (Finset.univ.erase u).erase (s * u), U u v * M v j = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hv1 : v ≠ s * u := (Finset.mem_erase.mp hv).1
          have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [U, hv1, hv2]
      rw [hrest, add_zero]
      simp [U, hu, hsu_ne, sub_eq_add_neg]
  choose q hq using hdvd
  let Q : Matrix W W S := Matrix.of fun u j ↦ if u ∈ T' then M u j else q u j
  have hfac : U * M = Matrix.diagonal (fun u ↦ if u ∈ T' then (1 : S) else ℓ) * Q := by
    ext u j
    rw [hUM, Matrix.diagonal_mul]
    by_cases hu : u ∈ T' <;> simp [Q, hu, hq u j]
  refine ⟨Q.det, ?_⟩
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hUdet, one_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hprod_diag : (∏ u : W, if u ∈ T' then (1 : S) else ℓ) = ℓ ^ (Nat.card W / 2) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard_compl]
  rw [hprod_diag] at hdet
  exact hdet

/-- **Determinant identity**: for a homogeneous `RW`-basis `(e_j)_{j : W}` of `S(H)` with degree
sum `2 * ∑ j, deg j = |W| * |Φ⁺|`, the matrix `M_{w, j} = weylAct w (e j)` has determinant
`c * Δ^(|W|/2)` for a nonzero scalar `c : K`. -/
theorem exists_det_weylAct_basis_eq (b : (IsKilling.rootSystem H).Base)
    [Fintype (IsKilling.rootSystem H).weylGroup]
    [DecidableEq (IsKilling.rootSystem H).weylGroup]
    (e : Module.Basis (IsKilling.rootSystem H).weylGroup (linearInvariants H)
      (SymmetricAlgebra K H))
    (deg : (IsKilling.rootSystem H).weylGroup → ℕ)
    (he_hom : ∀ j, e j ∈ homogeneousSubmodule K H (deg j))
    (hdeg_sum : 2 * ∑ j : (IsKilling.rootSystem H).weylGroup, deg j =
      Nat.card (IsKilling.rootSystem H).weylGroup *
        (posRootsFinset (IsKilling.rootSystem H) b).card) :
    ∃ c : K, c ≠ 0 ∧
      (Matrix.of fun w j : (IsKilling.rootSystem H).weylGroup ↦ weylAct H w (e j)).det =
        algebraMap K _ c * weylDiscriminant b ^
          (Nat.card (IsKilling.rootSystem H).weylGroup / 2) := by
  let RS := IsKilling.rootSystem H
  let R := SymmetricAlgebra K H
  let RW := linearInvariants H
  let M : Matrix RS.weylGroup RS.weylGroup R := Matrix.of fun w j ↦ weylAct H w (e j)
  have hMdet_ne : M.det ≠ 0 := by
    intro hdet0
    let F := FractionRing R
    let incF : R →+* F := algebraMap R F
    have hinc_inj : Function.Injective incF := IsFractionRing.injective R F
    let MF : Matrix RS.weylGroup RS.weylGroup F := incF.mapMatrix M
    have hMF_det : MF.det = 0 := by
      have h := RingHom.map_det incF M
      rw [hdet0, map_zero] at h
      exact h.symm
    obtain ⟨v, hv_ne, hv_eq⟩ : ∃ v : RS.weylGroup → F, v ≠ 0 ∧ MFᵀ *ᵥ v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [Matrix.det_transpose, hMF_det])
    let liftW (w : RS.weylGroup) : F →+* F :=
      IsFractionRing.lift (g := incF.comp (weylAct H w).toRingHom)
        (hinc_inj.comp (weylAct H w).injective)
    let σ (w : RS.weylGroup) : F →* F := (liftW w).toMonoidHom
    have hσ_inc (w : RS.weylGroup) (r : R) : σ w (incF r) = incF (weylAct H w r) :=
      IsFractionRing.lift_algebraMap _ r
    have hsum_R (r : R) : ∑ w : RS.weylGroup, v w * σ w (incF r) = 0 := by
      have hexp : r = ∑ j : RS.weylGroup, ((e.repr r j : RW) : R) * e j := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Subalgebra.smul_def] using
          (e.sum_repr r).symm
      rw [hexp, map_sum]
      have hlin (j : RS.weylGroup) :
          ∑ w : RS.weylGroup, v w * σ w (incF (((e.repr r j : RW) : R) * e j)) = 0 := by
        have hstep (w : RS.weylGroup) :
            σ w (incF (((e.repr r j : RW) : R) * e j)) =
              incF ((e.repr r j : RW) : R) * incF (weylAct H w (e j)) := by
          rw [hσ_inc, map_mul, weylAct_of_mem_linearInvariants (e.repr r j).2 w, map_mul]
        simp_rw [hstep, ← mul_assoc, mul_comm (v _) (incF _), mul_assoc, ← Finset.mul_sum]
        have hj0 : ∑ w : RS.weylGroup, v w * incF (weylAct H w (e j)) = 0 := by
          simpa [MF, M, Matrix.mulVec, dotProduct, mul_comm] using congrFun hv_eq j
        rw [hj0, mul_zero]
      have hadd (w : RS.weylGroup) :
          σ w (∑ j : RS.weylGroup, incF (((e.repr r j : RW) : R) * e j)) =
            ∑ j : RS.weylGroup, σ w (incF (((e.repr r j : RW) : R) * e j)) :=
        map_sum (liftW w) _ _
      simp_rw [hadd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ hlin j
    have hsum_F (x : F) : ∑ w : RS.weylGroup, v w * σ w x = 0 := by
      obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) x
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      let N : R := ∏ u : RS.weylGroup, weylAct H u d
      have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦
        (map_ne_zero_iff (weylAct H u) (weylAct H u).injective).mpr hd0
      have hN_inv : N ∈ RW := by
        change N ∈ linearInvariants H
        rw [← symmetricAlgebraInvariants_weylCorootRep_eq,
          Representation.mem_symmetricAlgebraInvariants]
        intro w
        rw [← weylAct_eq_symmetricAlgebra]
        change weylAct H w (∏ u : RS.weylGroup, weylAct H u d) = _
        rw [map_prod]
        refine Finset.prod_bij (fun u _ ↦ w * u) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ mul_left_cancel h) (fun u _ ↦ ⟨w⁻¹ * u, Finset.mem_univ _, by simp⟩)
          (fun u _ ↦ (weylAct_mul w u d).symm)
      obtain ⟨d', hd'⟩ : d ∣ N := by
        rw [← weylAct_one d]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (1 : RS.weylGroup))
      have hN_ne : incF N ≠ 0 := (map_ne_zero_iff incF hinc_inj).mpr hN0
      have hd_ne : incF d ≠ 0 := (map_ne_zero_iff incF hinc_inj).mpr hd0
      have hx_eq : incF a / incF d = incF (a * d') / incF N := by
        rw [div_eq_div_iff hd_ne hN_ne, ← map_mul, ← map_mul, hd']
        congr 1; ring
      rw [hx_eq]
      have hσ_div (w : RS.weylGroup) :
          σ w (incF (a * d') / incF N) = σ w (incF (a * d')) / incF N := by
        have hmul := map_mul (σ w) (incF (a * d') / incF N) (incF N)
        rw [div_mul_cancel₀ _ hN_ne, hσ_inc w N, weylAct_of_mem_linearInvariants hN_inv w] at hmul
        exact eq_div_of_mul_eq hN_ne hmul.symm
      simp_rw [hσ_div, div_eq_mul_inv, ← mul_assoc]
      rw [← Finset.sum_mul, hsum_R (a * d'), zero_mul]
    have hσ_inj : Function.Injective σ := fun u v huv ↦ inv_injective <|
      RootPairing.weylGroup.ext fun μ ↦ LinearMap.ext fun h ↦ by
        have hact : weylAct H u (ι K H h) = weylAct H v (ι K H h) :=
          hinc_inj (by rw [← hσ_inc, ← hσ_inc, huv])
        simpa using congrArg (SymmetricAlgebra.lift μ) hact
    have hli : LinearIndependent F (fun w : RS.weylGroup ↦ (σ w : F → F)) :=
      (linearIndependent_monoidHom F F).comp σ hσ_inj
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v (funext fun x ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum_F x)))
  have hdvd_each : ∀ α ∈ posRootsFinset RS b,
      ι K H (RS.coroot α) ^ (Nat.card RS.weylGroup / 2) ∣ M.det := by
    intro α _
    refine pow_card_div_two_dvd_det_of_involution M
      (RootPairing.weylGroup.ofIdx_mul_self RS α) (weylGroup_ofIdx_ne_one α) fun u j ↦ ?_
    change ι K H (RS.coroot α) ∣ weylAct H u (e j) -
      weylAct H (RootPairing.weylGroup.ofIdx RS α * u) (e j)
    rw [weylAct_mul]
    exact ι_coroot_dvd_sub_weylAct_ofIdx α (weylAct H u (e j))
  have hdvd_all : weylDiscriminant b ^ (Nat.card RS.weylGroup / 2) ∣ M.det := by
    rw [weylDiscriminant_def, ← Finset.prod_pow]
    refine MvPowerSeries.prod_prime_pow_dvd (posRootsFinset RS b)
      (fun α ↦ ι K H (RS.coroot α)) (fun _ ↦ Nat.card RS.weylGroup / 2) M.det
      (fun α _ ↦ SymmetricAlgebra.prime_ι (coroot_ne_zero α))
      (fun α hα β hβ hne hdvd ↦ ?_) hdvd_each
    rw [SymmetricAlgebra.ι_dvd_ι_iff] at hdvd
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdvd
    exact coroot_not_smul_of_ne_posRoots b hα hβ hne c hc.symm
  have hMdet_hom : M.det ∈ homogeneousSubmodule K H (∑ j : RS.weylGroup, deg j) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ ↦ zsmul_mem ?_ _
    refine SetLike.prod_mem_graded (homogeneousSubmodule K H) (F := Finset.univ) deg
      (fun j ↦ M (σ j) j) fun j _ ↦ ?_
    change weylAct H (σ j) (e j) ∈ _
    rw [weylAct_def]
    exact map_mem_homogeneousSubmodule (weylCorootRep H (σ j)) (he_hom j)
  have hdeg_match : (Nat.card RS.weylGroup / 2) * (posRootsFinset RS b).card =
      ∑ j : RS.weylGroup, deg j := by
    have hds : 2 * ∑ j : RS.weylGroup, deg j =
        Nat.card RS.weylGroup * (posRootsFinset RS b).card := hdeg_sum
    by_cases hne : Nonempty H.root
    · obtain ⟨k, hk⟩ := two_dvd_card_weylGroup_of_nonempty (H := H) hne
      rw [hk] at hds ⊢
      have hdiv : 2 * k / 2 = k := Nat.mul_div_right k two_pos
      rw [hdiv]
      have hds' : 2 * ∑ j : RS.weylGroup, deg j = 2 * (k * (posRootsFinset RS b).card) := by
        simpa [mul_assoc] using hds
      exact (Nat.mul_left_cancel two_pos hds').symm
    · have hempty : posRootsFinset RS b = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun α _ ↦ hne ⟨α⟩
      rw [hempty, Finset.card_empty, mul_zero] at hds ⊢; omega
  have hΔ_hom : weylDiscriminant b ^ (Nat.card RS.weylGroup / 2) ∈
      homogeneousSubmodule K H (∑ j : RS.weylGroup, deg j) := by
    rw [← hdeg_match, ← smul_eq_mul]
    exact SetLike.pow_mem_graded _ (weylDiscriminant_mem_homogeneousSubmodule b)
  obtain ⟨q, hq⟩ := hdvd_all
  have hq_hom : q ∈ homogeneousSubmodule K H 0 := by
    refine TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_isLeftRegular (homogeneousSubmodule K H)
      hΔ_hom (isRegular_iff_ne_zero.mpr (pow_ne_zero _ (weylDiscriminant_ne_zero b))).left ?_
    rw [add_zero, ← hq]; exact hMdet_hom
  let c := homogeneousSubmoduleZeroEquiv K H ⟨q, hq_hom⟩
  have hc : algebraMap K R c = q := algebraMap_homogeneousSubmoduleZeroEquiv_apply K H ⟨q, hq_hom⟩
  refine ⟨c, fun hc0 ↦ hMdet_ne (by rw [hq, ← hc, hc0, map_zero, mul_zero]),
    by rw [hq, ← hc, mul_comm]⟩

/-- The skew-symmetrizer `A p = ∑ w, sgn(w) • weylAct w p` on `SymmetricAlgebra K H`. -/
noncomputable def weylSkewSymmetrizer (b : (IsKilling.rootSystem H).Base) :
    SymmetricAlgebra K H →ₗ[linearInvariants H] SymmetricAlgebra K H :=
  let _ : Finite (IsKilling.rootSystem H).weylGroup :=
    Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
  let _ : Fintype (IsKilling.rootSystem H).weylGroup :=
    Fintype.ofFinite (IsKilling.rootSystem H).weylGroup
  { toFun p := ∑ w : (IsKilling.rootSystem H).weylGroup,
      (weylSign (IsKilling.rootSystem H) b w : ℤ) • weylAct H w p
    map_add' p q := by simp [map_add, smul_add, Finset.sum_add_distrib]
    map_smul' a p := by
      simp only [RingHom.id_apply]
      rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_mul, weylAct_of_mem_linearInvariants a.2, mul_smul_comm] }

/-- `weylSkewSymmetrizer` transforms by `weylSign` under the Weyl group action. -/
theorem weylSkewSymmetrizer_weylAct (b : (IsKilling.rootSystem H).Base)
    (u : (IsKilling.rootSystem H).weylGroup) (p : SymmetricAlgebra K H) :
    weylSkewSymmetrizer b (weylAct H u p) =
      (weylSign (IsKilling.rootSystem H) b u : ℤ) • weylSkewSymmetrizer b p := by
  classical
  have _ := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite _
  change ∑ w : RS.weylGroup, (weylSign RS b w : ℤ) • weylAct H w (weylAct H u p) =
    (weylSign RS b u : ℤ) • ∑ w : RS.weylGroup, (weylSign RS b w : ℤ) • weylAct H w p
  rw [Finset.smul_sum]
  refine Finset.sum_bij (fun w _ ↦ w * u) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun v _ ↦ ⟨v * u⁻¹, Finset.mem_univ _, by simp⟩) fun w _ ↦ ?_
  rw [← weylAct_mul, smul_smul, map_mul, Units.val_mul]
  rcases Int.units_eq_one_or (weylSign RS b u) with h | h <;> simp [h]

/-- `weylDiscriminant b` divides `weylSkewSymmetrizer b p` for every `p`. -/
theorem weylDiscriminant_dvd_weylSkewSymmetrizer (b : (IsKilling.rootSystem H).Base)
    (p : SymmetricAlgebra K H) :
    weylDiscriminant b ∣ weylSkewSymmetrizer b p := by
  classical
  have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite RS.weylGroup
  rw [weylDiscriminant_def, show ∏ α ∈ posRootsFinset RS b, ι K H (RS.coroot α) =
      ∏ α ∈ posRootsFinset RS b, ι K H (RS.coroot α) ^ 1 by simp]
  refine MvPowerSeries.prod_prime_pow_dvd (posRootsFinset RS b)
    (fun α ↦ ι K H (RS.coroot α)) (fun _ ↦ 1) (weylSkewSymmetrizer b p)
    (fun α _ ↦ SymmetricAlgebra.prime_ι (coroot_ne_zero α))
    (fun α hα β hβ hne hdvd ↦ by
      rw [SymmetricAlgebra.ι_dvd_ι_iff] at hdvd
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdvd
      exact coroot_not_smul_of_ne_posRoots b hα hβ hne c hc.symm)
    (fun α _ ↦ ?_)
  rw [pow_one]
  let s := RootPairing.weylGroup.ofIdx RS α
  have hneg : weylAct H s (weylSkewSymmetrizer b p) = -weylSkewSymmetrizer b p := by
    simp only [weylSkewSymmetrizer, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul,
      ← weylAct_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun w _ ↦ s * w) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun u _ ↦ ⟨s * u, Finset.mem_univ _, by
        rw [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]⟩) fun w _ ↦ ?_
    have hsign : (weylSign RS b (s * w) : ℤ) = -(weylSign RS b w : ℤ) := by
      rw [map_mul, weylSign_ofIdx]; simp
    rw [hsign, neg_smul, neg_neg]
  obtain ⟨q, hq⟩ := by
    have h := ι_coroot_dvd_sub_weylAct_ofIdx α (weylSkewSymmetrizer b p)
    rwa [hneg, sub_neg_eq_add, ← two_smul K] at h
  exact ⟨(2 : K)⁻¹ • q, by rw [mul_smul_comm, ← hq, inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]⟩

/-- The Weyl-discriminant quotient operator `D : S(H) →ₗ[RW] RW` characterized by
`weylDiscriminant b * (D p : S(H)) = weylSkewSymmetrizer b p`. -/
noncomputable def weylDiscriminantDiv (b : (IsKilling.rootSystem H).Base) :
    SymmetricAlgebra K H →ₗ[linearInvariants H] linearInvariants H :=
  let raw (p : SymmetricAlgebra K H) : SymmetricAlgebra K H :=
    (weylDiscriminant_dvd_weylSkewSymmetrizer b p).choose
  have hspec (p : SymmetricAlgebra K H) :
      weylDiscriminant b * raw p = weylSkewSymmetrizer b p :=
    (weylDiscriminant_dvd_weylSkewSymmetrizer b p).choose_spec.symm
  have hmem (p : SymmetricAlgebra K H) : raw p ∈ linearInvariants H := by
    classical
    have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
    let RS := IsKilling.rootSystem H
    let _ : Fintype RS.weylGroup := Fintype.ofFinite RS.weylGroup
    rw [← symmetricAlgebraInvariants_weylCorootRep_eq,
      Representation.mem_symmetricAlgebraInvariants]
    intro w
    rw [← weylAct_eq_symmetricAlgebra]
    have hact_A : weylAct H w (weylSkewSymmetrizer b p) =
        (weylSign RS b w : ℤ) • weylSkewSymmetrizer b p := by
      simp only [weylSkewSymmetrizer, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul,
        ← weylAct_mul, Finset.smul_sum]
      refine Finset.sum_bij (fun u _ ↦ w * u) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun u _ ↦ ⟨w⁻¹ * u, Finset.mem_univ _, by simp⟩) fun u _ ↦ ?_
      rw [smul_smul, map_mul]
      have hsq : (weylSign RS b w : ℤ) * (weylSign RS b w : ℤ) = 1 := by
        rcases Int.units_eq_one_or (weylSign RS b w) with h | h <;> simp [h]
      rw [Units.val_mul, ← mul_assoc, hsq, one_mul]
    have hmul : weylAct H w (weylDiscriminant b * raw p) =
        (weylSign RS b w : ℤ) • (weylDiscriminant b * raw p) := by rw [hspec, hact_A]
    rw [map_mul, weylAct_weylDiscriminant b w, ← smul_mul_assoc] at hmul
    have hreg : ((weylSign RS b w : ℤ) • weylDiscriminant b) ≠ 0 := by
      rcases Int.units_eq_one_or (weylSign RS b w) with h | h <;>
        simp [h, weylDiscriminant_ne_zero b]
    exact mul_left_cancel₀ hreg hmul
  { toFun p := ⟨raw p, hmem p⟩
    map_add' p q := Subtype.ext <| mul_left_cancel₀ (weylDiscriminant_ne_zero b) <| by
      change weylDiscriminant b * raw (p + q) = weylDiscriminant b * (raw p + raw q)
      rw [mul_add, hspec, hspec, hspec, map_add]
    map_smul' a p := Subtype.ext <| mul_left_cancel₀ (weylDiscriminant_ne_zero b) <| by
      change weylDiscriminant b * raw (a • p) =
        weylDiscriminant b * ((a : SymmetricAlgebra K H) * raw p)
      rw [mul_left_comm, hspec, hspec, map_smul, Subalgebra.smul_def, smul_eq_mul] }

@[simp]
theorem weylDiscriminant_mul_weylDiscriminantDiv (b : (IsKilling.rootSystem H).Base)
    (p : SymmetricAlgebra K H) :
    weylDiscriminant b * (weylDiscriminantDiv b p : SymmetricAlgebra K H) =
      weylSkewSymmetrizer b p :=
  (weylDiscriminant_dvd_weylSkewSymmetrizer b p).choose_spec.symm

/-- The canonical Frobenius trace `tr : weylCoinvariant H →ₗ[K] K`, descending
`p ↦ algebraMapInv (weylDiscriminantDiv b p)`. -/
noncomputable def weylCoinvariantTrace (b : (IsKilling.rootSystem H).Base) :
    weylCoinvariant H →ₗ[K] K :=
  Submodule.liftQ ((weylHilbertIdeal H).restrictScalars K)
    ((SymmetricAlgebra.algebraMapInv (R := K) (M := H)).toLinearMap.comp
      ((Subalgebra.val (linearInvariants H)).toLinearMap.comp
        ((weylDiscriminantDiv b).restrictScalars K)))
    (by
      let J : Ideal (SymmetricAlgebra K H) :=
        { carrier := {p | ∀ q : SymmetricAlgebra K H,
            SymmetricAlgebra.algebraMapInv (weylDiscriminantDiv b (q * p) : SymmetricAlgebra K H) =
              0}
          add_mem' {x y} hx hy q := by
            rw [mul_add, map_add, Subalgebra.coe_add, map_add, hx, hy, add_zero]
          zero_mem' q := by rw [mul_zero, map_zero, Subalgebra.coe_zero, map_zero]
          smul_mem' r {x} hx q := by
            change SymmetricAlgebra.algebraMapInv
              ((weylDiscriminantDiv b (q * (r * x)) : linearInvariants H) :
                SymmetricAlgebra K H) = 0
            rw [← mul_assoc]; exact hx (q * r) }
      have hle : weylHilbertIdeal H ≤ J := by
        rw [weylHilbertIdeal_def, Representation.symmetricAlgebraHilbertIdeal_le_iff]
        intro a ha hairr q
        have ha' : a ∈ linearInvariants H :=
          symmetricAlgebraInvariants_weylCorootRep_eq (H := H) ▸ ha
        have hmul : q * a = (⟨a, ha'⟩ : linearInvariants H) • q := by
          rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
        rw [hmul, map_smul]
        change SymmetricAlgebra.algebraMapInv
          (a * (weylDiscriminantDiv b q : SymmetricAlgebra K H)) = 0
        rw [map_mul, mem_irrelevant_iff_algebraMapInv_eq_zero.mp hairr, zero_mul]
      intro p hp
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply]
      simpa [one_mul] using hle hp 1)

@[simp]
theorem weylCoinvariantTrace_mk (b : (IsKilling.rootSystem H).Base)
    (p : SymmetricAlgebra K H) :
    weylCoinvariantTrace b (Ideal.Quotient.mk (weylHilbertIdeal H) p) =
      SymmetricAlgebra.algebraMapInv (weylDiscriminantDiv b p : SymmetricAlgebra K H) :=
  (rfl)

/-- Non-degeneracy of the Frobenius pairing `x ↦ (y ↦ tr (x * y))` on `weylCoinvariant H`. -/
private lemma weylCoinvariantFrobenius_injective (b : (IsKilling.rootSystem H).Base) :
    Function.Injective (fun x : weylCoinvariant H ↦
      (weylCoinvariantTrace b).comp (LinearMap.mulLeft K x)) := by
  classical
  have _ := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite _
  obtain ⟨e, v, deg, he_hom, he_mk, hdeg_sum⟩ := exists_homogeneous_basis_weylCoinvariant b
  obtain ⟨c, hc0, hMdet⟩ := exists_det_weylAct_basis_eq b e deg he_hom hdeg_sum
  let M : Matrix RS.weylGroup RS.weylGroup (SymmetricAlgebra K H) :=
    Matrix.of fun w j ↦ weylAct H w (e j)
  let Dmat : Matrix RS.weylGroup RS.weylGroup (SymmetricAlgebra K H) :=
    Matrix.of fun i j ↦ (weylDiscriminantDiv b (e i * e j) : SymmetricAlgebra K H)
  let Sdiag : Matrix RS.weylGroup RS.weylGroup (SymmetricAlgebra K H) :=
    Matrix.diagonal fun w ↦ (weylSign RS b w : ℤ) • (1 : SymmetricAlgebra K H)
  have hprod_mat : weylDiscriminant b • Dmat = Mᵀ * Sdiag * M := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    change weylDiscriminant b * (weylDiscriminantDiv b (e i * e j) : SymmetricAlgebra K H) =
      ((Mᵀ * Sdiag) * M) i j
    rw [weylDiscriminant_mul_weylDiscriminantDiv, Matrix.mul_apply]
    change ∑ w : RS.weylGroup, (weylSign RS b w : ℤ) • weylAct H w (e i * e j) =
      ∑ w : RS.weylGroup, (Mᵀ * Sdiag) i w * M w j
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Matrix.mul_diagonal]
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, map_mul, zsmul_eq_mul, mul_one]
    ring
  have hdet_eq : weylDiscriminant b ^ Fintype.card RS.weylGroup * Dmat.det =
      (∏ w : RS.weylGroup, ((weylSign RS b w : ℤ) • (1 : SymmetricAlgebra K H))) *
        M.det * M.det := by
    have h := congrArg Matrix.det hprod_mat
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal] at h
    calc weylDiscriminant b ^ Fintype.card RS.weylGroup * Dmat.det
        = M.det * (∏ w : RS.weylGroup,
            ((weylSign RS b w : ℤ) • (1 : SymmetricAlgebra K H))) * M.det := h
      _ = _ := by ring
  have hΔ_pow : (weylDiscriminant b ^ (Nat.card RS.weylGroup / 2)) *
      (weylDiscriminant b ^ (Nat.card RS.weylGroup / 2)) =
      weylDiscriminant b ^ Fintype.card RS.weylGroup := by
    rw [← pow_add, ← two_mul, ← Nat.card_eq_fintype_card]
    by_cases hne : Nonempty H.root
    · obtain ⟨k, hk⟩ := two_dvd_card_weylGroup_of_nonempty (H := H) hne
      rw [hk, Nat.mul_div_right k two_pos]
    · have hempty : posRootsFinset RS b = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun α _ ↦ hne ⟨α⟩
      have hΔ1 : weylDiscriminant b = 1 := by rw [weylDiscriminant_def, hempty]; simp
      rw [hΔ1, one_pow, one_pow]
  have hDdet : Dmat.det =
      (∏ w : RS.weylGroup, ((weylSign RS b w : ℤ) • (1 : SymmetricAlgebra K H))) *
        algebraMap K _ (c * c) := by
    have hcancel : ∀ {Δpow Δhalf sgn cR Ddet : SymmetricAlgebra K H},
        IsLeftRegular Δpow → Δhalf * Δhalf = Δpow →
        Δpow * Ddet = sgn * (cR * Δhalf) * (cR * Δhalf) →
        Ddet = sgn * (cR * cR) := fun hreg hpow heq ↦
      hreg (by dsimp only; rw [heq, ← hpow]; ring)
    have hres := hcancel
      (isRegular_iff_ne_zero.mpr (pow_ne_zero _ (weylDiscriminant_ne_zero b))).left
      hΔ_pow (by rw [hdet_eq, hMdet])
    simpa only [map_mul] using hres
  let fInv : SymmetricAlgebra K H →+* K :=
    (SymmetricAlgebra.algebraMapInv (R := K) (M := H)).toRingHom
  let G : Matrix RS.weylGroup RS.weylGroup K := fInv.mapMatrix Dmat
  have hG_apply (i j : RS.weylGroup) : G i j = weylCoinvariantTrace b (v i * v j) := by
    change fInv.mapMatrix Dmat i j = weylCoinvariantTrace b (v i * v j)
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← he_mk i, ← he_mk j, ← map_mul,
      weylCoinvariantTrace_mk]
    rfl
  have hGdet_ne : G.det ≠ 0 := by
    rw [← RingHom.map_det fInv Dmat, hDdet, map_mul, map_prod]
    have hcc : fInv (algebraMap K (SymmetricAlgebra K H) (c * c)) = c * c :=
      (SymmetricAlgebra.algebraMapInv (R := K) (M := H)).commutes (c * c)
    rw [hcc]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_) (mul_ne_zero hc0 hc0)
    rcases Int.units_eq_one_or (weylSign RS b w) with h | h <;> simp [h]
  intro x y hxy
  apply sub_eq_zero.mp
  have hv0 : Gᵀ *ᵥ (v.repr (x - y)) = 0 := by
    ext j
    have h0 : weylCoinvariantTrace b ((x - y) * v j) = 0 := by
      have := LinearMap.congr_fun hxy (v j)
      simpa [sub_mul, map_sub, sub_eq_zero] using this
    have hexp : x - y = ∑ i : RS.weylGroup, v.repr (x - y) i • v i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using (v.sum_repr (x - y)).symm
    rw [hexp, Finset.sum_mul, map_sum] at h0
    simp only [smul_mul_assoc, map_smul, smul_eq_mul] at h0
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    rw [Matrix.transpose_apply, hG_apply, mul_comm]
  have hunit : IsUnit Gᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hGdet_ne
  have hrep0 : (v.repr (x - y) : RS.weylGroup → K) = 0 := by
    have hmul := congrArg (Gᵀ⁻¹ *ᵥ ·) hv0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Gᵀ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  exact v.repr.injective (Finsupp.ext fun i ↦ by simpa using congrFun hrep0 i)

/-- **Frobenius pairing on the coinvariant algebra `C`**: `x ↦ (y ↦ tr (x * y))` is a
`K`-linear isomorphism `C ≃ₗ[K] Module.Dual K C`. -/
noncomputable def weylCoinvariantFrobeniusEquiv (b : (IsKilling.rootSystem H).Base) :
    weylCoinvariant H ≃ₗ[K] Module.Dual K (weylCoinvariant H) := by
  let C := weylCoinvariant H
  let Φ : C →ₗ[K] Module.Dual K C :=
    { toFun x := (weylCoinvariantTrace b).comp (LinearMap.mulLeft K x)
      map_add' x y := by ext z; simp [add_mul]
      map_smul' r x := by ext z; simp }
  have hΦ_inj : Function.Injective Φ := weylCoinvariantFrobenius_injective b
  have _ : FiniteDimensional K C := by
    have _ := finite_weylGroup H
    have hfin := finrank_weylCoinvariant (H := H)
    have hpos : 0 < Module.finrank K C := by rw [hfin]; exact Nat.card_pos
    exact Module.finite_of_finrank_pos hpos
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := C)).symm).mp hΦ_inj
  exact LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

@[simp]
theorem weylCoinvariantFrobeniusEquiv_apply (b : (IsKilling.rootSystem H).Base)
    (x y : weylCoinvariant H) :
    weylCoinvariantFrobeniusEquiv b x y = weylCoinvariantTrace b (x * y) :=
  (rfl)

end Frobenius

end LieModule
