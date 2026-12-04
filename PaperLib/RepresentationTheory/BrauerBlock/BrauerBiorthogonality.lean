module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerCharacter
public import PaperLib.RepresentationTheory.BrauerBlock.SchurGroupAlgebra

import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian

/-!
# Brauer Character Biorthogonality, Cartan Inner Products, and Brauer--Nesbitt Injectivity

Over an $\mathfrak{m}_R$-adically complete discrete valuation ring $R$ with characteristic-zero
fraction field $K$ and residue field $F \simeq R / \mathfrak{m}_R$ of prime characteristic $p$, this
module establishes the inner-product, biorthogonality, linear-independence, and isomorphism
detection theorems linking modular Brauer characters $\varphi_i : G^0 \to K$ and projective
characters $\Phi_i : G \to K$:

1. **Ordinary and modular expansions of projective characters**: $\Phi_i = \sum_r E_{r, i}\,\chi_r$
   over arbitrary fields, $\Phi_i = \sum_r d_{r, i}\,\chi_r$ when $K[G]$ and $F[G]$ are Schur-split,
   and $\Phi_j|_{G^0} = \sum_i C_{i, j}\,\varphi_i$.
2. **Cartan inner products and $G^0$-biorthogonality**: both general endomorphism-scaled identities
   $(\Phi_i, \Phi_j)_G = (\Phi_i, \Phi_j)_{G^0} = (\dim_F \mathrm{End}_{F[G]}(S_i))\,C_{i, j}$ and
   $(\varphi_i, \Phi_j)_{G^0} = \delta_{i, j}\,\dim_F \mathrm{End}_{F[G]}(S_i)$ without splitting
   assumptions, and their Schur-split specializations $(\Phi_i, \Phi_j)_G = (\Phi_i, \Phi_j)_{G^0} =
   C_{i, j}$ and $(\varphi_i, \Phi_j)_{G^0} = \delta_{i, j}$.
3. **Unconditional linear independence and Brauer--Nesbitt simple-module injectivity**: without any
   Schur-splitting assumption on $K[G]$ or $F[G]$, pairwise nonisomorphic simple $F[G]$-modules have
   $K$-linearly independent Brauer characters on $G^0$, `TauCeti.brauerCharacterK0` is injective on
   $G_0(F[G])$, and any two simple $F[G]$-modules are $F[G]$-linearly isomorphic if and only if
   their Brauer characters agree on $G^0$.

## Main declarations

- `TauCeti.projectiveModuleCharacter_eq_sum_brauerLiftMatrix_mul_character`,
  `TauCeti.brauerLiftMatrix_eq_decompositionMatrix_of_isSchurSplit`,
  `TauCeti.projectiveModuleCharacter_eq_sum_decompositionMatrix_mul_character`,
  `TauCeti.projectiveModuleCharacter_apply_pRegular_eq_sum_cartanMatrix_mul_brauerCharacter`
- `TauCeti.sum_projectiveModuleCharacter_mul_inv_eq_finrank_end_mul_cartanMatrix`,
  `TauCeti.pRegularPairing_projectiveModuleCharacter_eq_finrank_end_mul_cartanMatrix`,
  `TauCeti.sum_projectiveModuleCharacter_mul_inv_eq_cartanMatrix`,
  `TauCeti.pRegularPairing_projectiveModuleCharacter_eq_cartanMatrix`
- `TauCeti.pRegularPairing_brauerCharacter_projectiveModuleCharacter_eq_ite_finrank_end`,
  `TauCeti.pRegularPairing_brauerCharacter_projectiveModuleCharacter`,
  `TauCeti.pRegularPairing_projectiveModuleCharacter_brauerCharacter`
- `TauCeti.linearIndependent_brauerCharacter`, `TauCeti.brauerCharacterK0_injective`,
  `TauCeti.brauerCharacter_congr`, `TauCeti.nonempty_linearEquiv_iff_brauerCharacter_eq`
- `TauCeti.dyadic_cyclicTwo_biorthogonality_witness`
-/

public section

open CategoryTheory _root_.MonoidAlgebra
open scoped MonoidAlgebra Matrix ModuleCat.Algebra

namespace TauCeti

universe u

/-! ### 1. Ordinary and Modular Character Expansions of Projective Characters -/

section CharacterExpansions

private lemma finrank_end_eq_one_of_isSchurSplit {k G : Type u} [Field k] [Group G]
    [Algebra.IsSchurSplit k k[G]] (S : FGModuleCat.{u} k[G]) [IsSimpleModule k[G] S] :
    Module.finrank k (Module.End k[G] S) = 1 := by
  let _ : Module k S.obj := Module.restrictScalars k k[G] S.obj
  have : IsScalarTower k k[G] S.obj := IsScalarTower.restrictScalars k k[G] S.obj
  exact ((IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := k) (A := k[G])
    (V := S.obj)).mp (Algebra.IsSchurSplit.isSchurSplit S.obj)).2

private lemma character_ofModule'_eq_groupAlgebraCharacterK0 {K G : Type u} [Field K] [Group G]
    [Finite G] (M : FGModuleCat.{u} K[G]) :
    (let _ : Module K M.obj := Module.restrictScalars K K[G] M.obj
    have _ : IsScalarTower K K[G] M.obj := IsScalarTower.restrictScalars K K[G] M.obj
    (_root_.Representation.ofModule' (k := K) (G := G) M.obj).character) =
      groupAlgebraCharacterK0 K G (ExactK0.of M) := by
  let _ : Module K M.obj := Module.restrictScalars K K[G] M.obj
  have : IsScalarTower K K[G] M.obj := IsScalarTower.restrictScalars K K[G] M.obj
  have : Module.Finite K[G] M.obj := M.2
  have : Module.Finite K M.obj := .trans K[G] M.obj
  let W : FDRep K G := FDRep.of (_root_.Representation.ofModule' (k := K) (G := G) M.obj)
  let _ : Module.Finite K[G] (_root_.Representation.asModule W.ρ) :=
    Module.Finite.of_restrictScalars_finite K K[G] _
  have hW : fdRepK0RingEquiv K G (ExactK0.of W) = ExactK0.of M := by
    rw [fdRepK0RingEquiv_of]
    exact ExactK0.of_congr (TauCeti.Representation.ofModule'AsModuleEquiv M.obj).toFGModuleCatIso
  rw [← hW, groupAlgebraCharacterK0_fdRepK0RingEquiv_of]
  rfl

variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K]
  [Field F] [Algebra R F] [Group G] [Finite G]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)

/-- **Ordinary character expansion of projective characters** $\Phi_i = \sum_r E_{r, i}\,\chi_r$
over general coefficient fields in terms of `TauCeti.brauerLiftMatrix`. -/
theorem projectiveModuleCharacter_eq_sum_brauerLiftMatrix_mul_character {J I : Type*} [Fintype J]
    (V : J → FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)]
    (hVnoniso : Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s))
    (hVexhaustive : IsExhaustiveSimpleFamily V)
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory) (i : I) (g : G) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) g =
      ∑ r, (brauerLiftMatrix V P hπ_surj hπ_ker r i : K) *
        groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  let bV := simpleClassBasis V hVnoniso hVexhaustive
  have hexp : brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P i)) =
      ∑ r, brauerLiftMatrix V P hπ_surj hπ_ker r i • ExactK0.of (V r) := by
    refine (bV.sum_repr _).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [simpleClassBasis_repr_apply, simpleClassBasis_apply, brauerLiftMatrix_apply]
  rw [projectiveModuleCharacter_def, projectiveModuleCharacterK0_apply, hexp, map_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]

/-- When $K[G]$ and $F[G]$ are Schur-split and $P_i \twoheadrightarrow S_i$ are projective covers,
the Brauer lift matrix equals the decomposition matrix: $E = D$. -/
theorem brauerLiftMatrix_eq_decompositionMatrix_of_isSchurSplit [IsFractionRing R K] [CharZero K]
    [Algebra.IsSchurSplit K K[G]] [Algebra.IsSchurSplit F F[G]] {J I : Type*}
    (V : J → FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) :
    brauerLiftMatrix V P hπ_surj hπ_ker = decompositionMatrix V S hπ_surj hπ_ker := by
  ext r i
  have hrec := brauerLiftMatrix_mul_finrank_end_eq V P S hf hπ_surj hπ_ker r i
  simpa only [finrank_end_eq_one_of_isSchurSplit (V r), finrank_end_eq_one_of_isSchurSplit (S i),
    Nat.cast_one, mul_one] using hrec

/-- **Split ordinary expansion of projective characters**: when $K[G]$ and $F[G]$ are Schur-split
and $P_i \twoheadrightarrow S_i$ are projective covers, $\Phi_i = \sum_r d_{r, i}\,\chi_r$. -/
theorem projectiveModuleCharacter_eq_sum_decompositionMatrix_mul_character [IsFractionRing R K]
    [CharZero K] [Algebra.IsSchurSplit K K[G]] [Algebra.IsSchurSplit F F[G]]
    {J I : Type*} [Fintype J]
    (V : J → FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)]
    (hVnoniso : Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s))
    (hVexhaustive : IsExhaustiveSimpleFamily V)
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i : I) (g : G) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) g =
      ∑ r, (decompositionMatrix V S hπ_surj hπ_ker r i : K) *
        groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g := by
  rw [projectiveModuleCharacter_eq_sum_brauerLiftMatrix_mul_character hπ_surj hπ_ker V hVnoniso
    hVexhaustive P i g,
    brauerLiftMatrix_eq_decompositionMatrix_of_isSchurSplit hπ_surj hπ_ker V P S hf]

/-- **Cartan expansion of projective characters on $G^0$**: for every $g \in G^0$,
$\Phi_j(g) = \sum_{i \in I} C_{i, j}\,\varphi_i(g)$. -/
theorem projectiveModuleCharacter_apply_pRegular_eq_sum_cartanMatrix_mul_brauerCharacter
    [IsFractionRing R K] [Fact p.Prime] [CharP F p] [IsArtinianRing F[G]]
    {I : Type*} [Fintype I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (j : I) (g : pRegularSet p G) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) g.1 =
      ∑ i, (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : K) *
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i) g := by
  rw [projectiveModuleCharacter_def, projectiveModuleCharacterK0_apply_pRegular (p := p),
    cartanMap_of_eq_sum P S hSnoniso hSexhaustive j, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cartanMatrix_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul, brauerCharacter_def]

end CharacterExpansions

/-! ### 2. Cartan Inner Products and Biorthogonality on $G^0$ -/

section CartanInnerProductsAndBiorthogonality

private lemma sum_simple_character_mul_inv_eq {K G : Type u} [Field K] [CharZero K] [Group G]
    [Fintype G] {J : Type*} [DecidableEq J] (V : J → FGModuleCat.{u} K[G])
    [∀ r, IsSimpleModule K[G] (V r)]
    (hVnoniso : Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s)) (r s : J) :
    (Nat.card G : K)⁻¹ * ∑ g : G,
        groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
          groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹ =
      if r = s then (Module.finrank K (Module.End K[G] (V r)) : K) else 0 := by
  let _ : ∀ q, Module K (V q).obj := fun q ↦ Module.restrictScalars K K[G] (V q).obj
  have : ∀ q, IsScalarTower K K[G] (V q).obj := fun q ↦
    IsScalarTower.restrictScalars K K[G] (V q).obj
  have : ∀ q, FiniteDimensional K (V q).obj := fun q ↦ by
    have : Module.Finite K[G] (V q).obj := (V q).2
    exact Module.Finite.trans K[G] (V q).obj
  let ρ : ∀ q, _root_.Representation K G (V q).obj := fun q ↦
    _root_.Representation.ofModule' (k := K) (G := G) (V q).obj
  have : ∀ q, (ρ q).IsIrreducible := fun q ↦
    (TauCeti.Representation.isIrreducible_ofModule'_iff (V q).obj).mpr inferInstance
  have hch : ∀ q, groupAlgebraCharacterK0 K G (ExactK0.of (V q)) = (ρ q).character := fun q ↦
    (character_ofModule'_eq_groupAlgebraCharacterK0 (V q)).symm
  simp only [hch]
  rw [← ClassFunction.characterPairing_ofCharacter (ρ r) (ρ s)]
  split_ifs with hrs
  · subst hrs
    let _ : Invertible (Nat.card G : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [ClassFunction.characterPairing_ofCharacter_eq_finrank (ρ r) (ρ r)]
    let eEnd : (ρ r).IntertwiningMap (ρ r) ≃ₗ[K] Module.End K[G] (V r) :=
      { toFun := fun φ ↦
          { toFun := φ.toLinearMap, map_add' := map_add φ.toLinearMap,
            map_smul' := fun a v ↦ by
              induction a using MonoidAlgebra.induction_linear with
              | zero => simp
              | add x y hx hy => simp only [RingHom.id_apply, add_smul, map_add, hx, hy]
              | single g c =>
                rw [RingHom.id_apply, ← mul_one c, ← smul_single', smul_assoc,
                  φ.toLinearMap.map_smul]
                have hg : φ.toLinearMap (MonoidAlgebra.single g (1 : K) • v) =
                    MonoidAlgebra.single g (1 : K) • φ.toLinearMap v :=
                  LinearMap.congr_fun (φ.isIntertwining' g) v
                rw [hg, ← smul_assoc, smul_single', mul_one] }
        invFun := fun ψ ↦
          { toLinearMap := ψ.restrictScalars K
            isIntertwining' := fun g ↦ LinearMap.ext fun v ↦
              ψ.map_smul (MonoidAlgebra.single g (1 : K)) v }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact congrArg Nat.cast eEnd.finrank_eq
  · refine ClassFunction.characterPairing_ofCharacter_eq_zero (ρ r) (ρ s) ⟨fun e ↦ ?_⟩
    exact (hVnoniso (Ne.symm hrs)).false
      ((TauCeti.Representation.ofModule'AsModuleEquiv (V s).obj).symm.trans
        ((TauCeti.Representation.asModuleLinearEquivOfEquiv e).trans
          (TauCeti.Representation.ofModule'AsModuleEquiv (V r).obj)))

variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CharZero K] [Field F] [Algebra R F] [Group G] [Fintype G]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)

/-- **General-field Cartan inner product of projective characters on $G$**: without assuming
Schur splitting of $K[G]$ or $F[G]$,
$(\Phi_i, \Phi_j)_G = (\dim_F \mathrm{End}_{F[G]}(S_i))\,C_{i, j}$. -/
theorem sum_projectiveModuleCharacter_mul_inv_eq_finrank_end_mul_cartanMatrix [IsArtinianRing F[G]]
    {I : Type*} [Fintype I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    (Nat.card G : K)⁻¹ * ∑ g : G,
        projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) g *
          projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) g⁻¹ =
      (Module.finrank F (Module.End F[G] (S i)) : K) *
        (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : K) := by
  classical
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  obtain ⟨n, V, hV, hVnoniso, hVexhaustive⟩ := exists_isExhaustiveSimpleFamily K[G]
  let _ : ∀ r, IsSimpleModule K[G] (V r) := hV
  let E : Fin n → I → ℤ := fun r c ↦ brauerLiftMatrix V P hπ_surj hπ_ker r c
  have hsumG : ∑ g : G,
      projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) g *
        projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) g⁻¹ =
      ∑ r : Fin n, ∑ s : Fin n, (E r i : K) * (E s j : K) *
        ∑ g : G, groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
          groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹ := by
    have hexp (g : G) :
        projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) g *
          projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) g⁻¹ =
        ∑ r : Fin n, ∑ s : Fin n, (E r i : K) * (E s j : K) *
          (groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
            groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹) := by
      rw [projectiveModuleCharacter_eq_sum_brauerLiftMatrix_mul_character hπ_surj hπ_ker V hVnoniso
        hVexhaustive P i g,
        projectiveModuleCharacter_eq_sum_brauerLiftMatrix_mul_character hπ_surj hπ_ker V hVnoniso
          hVexhaustive P j g⁻¹, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp [E]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsumG, Finset.mul_sum]
  have hrow (r : Fin n) :
      (Nat.card G : K)⁻¹ * ∑ s : Fin n, (E r i : K) * (E s j : K) *
          ∑ g : G, groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
            groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹ =
        (E r i : K) * (Module.finrank K (Module.End K[G] (V r)) : K) * (E r j : K) := by
    rw [Finset.mul_sum]
    have hterm (s : Fin n) :
        (Nat.card G : K)⁻¹ * ((E r i : K) * (E s j : K) *
          ∑ g : G, groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
            groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹) =
        if r = s then
          (E r i : K) * (Module.finrank K (Module.End K[G] (V r)) : K) * (E r j : K)
        else 0 := by
      rw [show (Nat.card G : K)⁻¹ * ((E r i : K) * (E s j : K) *
            ∑ g : G, groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
              groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹) =
          (E r i : K) * (E s j : K) * ((Nat.card G : K)⁻¹ *
            ∑ g : G, groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g *
              groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹) by ring,
        sum_simple_character_mul_inv_eq V hVnoniso r s]
      split_ifs with hrs
      · subst hrs; ring
      · simp
    simp_rw [hterm]
    simp
  simp_rw [hrow]
  have hgramZ := congrArg (fun M : Matrix I I ℤ ↦ M i j)
    (diagonal_mul_cartanMatrix_eq_brauerLiftMatrix_transpose_mul V P S hVnoniso hVexhaustive
      hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker)
  rw [Matrix.diagonal_mul, Matrix.mul_apply] at hgramZ
  have hgram : (Module.finrank F (Module.End F[G] (S i)) : K) *
      (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : K) =
      ∑ r : Fin n, (((brauerLiftMatrix V P hπ_surj hπ_ker)ᵀ *
        Matrix.diagonal fun q ↦ (Module.finrank K (Module.End K[G] (V q)) : ℤ)) i r : K) *
        (E r j : K) := by
    simpa [E, Int.cast_mul, Int.cast_natCast, Int.cast_sum] using
      congrArg (Int.cast : ℤ → K) hgramZ
  refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hgram.symm
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [E, Int.cast_mul, Int.cast_natCast]

/-- **General-field $G^0$-pairing of projective characters**:
$(\Phi_i, \Phi_j)_{G^0} = (\dim_F \mathrm{End}_{F[G]}(S_i))\,C_{i, j}$. -/
theorem pRegularPairing_projectiveModuleCharacter_eq_finrank_end_mul_cartanMatrix [Fact p.Prime]
    [CharP F p] [IsArtinianRing F[G]] {I : Type*} [Fintype I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    pRegularPairing p K G (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) ∘ Subtype.val)
        (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) ∘ Subtype.val) =
      (Module.finrank F (Module.End F[G] (S i)) : K) *
        (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : K) := by
  rw [projectiveModuleCharacter_def,
    ← sum_projectiveModuleCharacter_mul_inv_eq_pRegularPairing (p := p) hπ_surj hπ_ker
      (ExactK0.of.{u} (P i)),
    ← projectiveModuleCharacter_def,
    sum_projectiveModuleCharacter_mul_inv_eq_finrank_end_mul_cartanMatrix hπ_surj hπ_ker P S hind
      hPnoniso hPexhaustive hSnoniso hSexhaustive hf i j]

/-- **Split Cartan inner product on $G$**: when $F[G]$ is Schur-split over $F$,
$(\Phi_i, \Phi_j)_G = C_{i, j}$. -/
theorem sum_projectiveModuleCharacter_mul_inv_eq_cartanMatrix [Algebra.IsSchurSplit F F[G]]
    [IsArtinianRing F[G]] {I : Type*} [Fintype I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    (Nat.card G : K)⁻¹ * ∑ g : G,
        projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) g *
          projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) g⁻¹ =
      (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : K) := by
  rw [sum_projectiveModuleCharacter_mul_inv_eq_finrank_end_mul_cartanMatrix hπ_surj hπ_ker P S hind
    hPnoniso hPexhaustive hSnoniso hSexhaustive hf i j,
    finrank_end_eq_one_of_isSchurSplit (S i), Nat.cast_one, one_mul]

/-- **Split Cartan inner product on $G^0$**: when $F[G]$ is Schur-split over $F$,
$(\Phi_i, \Phi_j)_{G^0} = C_{i, j}$. -/
theorem pRegularPairing_projectiveModuleCharacter_eq_cartanMatrix [Fact p.Prime] [CharP F p]
    [Algebra.IsSchurSplit F F[G]] [IsArtinianRing F[G]] {I : Type*} [Fintype I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    pRegularPairing p K G (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) ∘ Subtype.val)
        (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) ∘ Subtype.val) =
      (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : K) := by
  rw [pRegularPairing_projectiveModuleCharacter_eq_finrank_end_mul_cartanMatrix hπ_surj hπ_ker
    P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf i j,
    finrank_end_eq_one_of_isSchurSplit (S i), Nat.cast_one, one_mul]

/-- **General-field $G^0$-biorthogonality of Brauer and projective characters**: without assuming
Schur splitting of $K[G]$ or $F[G]$,
$(\varphi_i, \Phi_j)_{G^0} = \delta_{i, j}\,\dim_F \mathrm{End}_{F[G]}(S_i)$. -/
theorem pRegularPairing_brauerCharacter_projectiveModuleCharacter_eq_ite_finrank_end [Fact p.Prime]
    [CharP F p] [IsArtinianRing F[G]] {I : Type*} [Finite I] [DecidableEq I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    pRegularPairing p K G (brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i))
        (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) ∘ Subtype.val) =
      if i = j then (Module.finrank F (Module.End F[G] (S i)) : K) else 0 := by
  let _ := Fintype.ofFinite I
  set C := cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  let CK : Matrix I I K := C.map (Int.castRingHom K)
  let M : Matrix I I K := Matrix.of fun a b ↦
    pRegularPairing p K G (brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S a))
      (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P b) ∘ Subtype.val)
  let D : Matrix I I K := Matrix.diagonal fun a ↦ (Module.finrank F (Module.End F[G] (S a)) : K)
  have hsymm :
      (Matrix.diagonal (fun a ↦ (Module.finrank F (Module.End F[G] (S a)) : ℤ)) * C).IsSymm :=
    isSymm_diagonal_mul_cartanMatrix (K := K) P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive hf hπ_surj hπ_ker
  have hCTM : CKᵀ * M = CKᵀ * D := by
    ext k b
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hexp : projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P k) ∘ Subtype.val =
        ∑ a, (C a k : K) • brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S a) := by
      ext g
      rw [Function.comp_apply, Finset.sum_apply,
        projectiveModuleCharacter_apply_pRegular_eq_sum_cartanMatrix_mul_brauerCharacter (K := K)
          hπ_surj hπ_ker P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive k g]
      exact Finset.sum_congr rfl fun a _ ↦ (smul_eq_mul _ _).symm
    have hlhs : ∑ a : I, CKᵀ k a * M a b =
        pRegularPairing p K G
          (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P k) ∘ Subtype.val)
          (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P b) ∘ Subtype.val) := by
      rw [hexp, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [LinearMap.map_smul₂, smul_eq_mul]
      rfl
    rw [hlhs, pRegularPairing_projectiveModuleCharacter_eq_finrank_end_mul_cartanMatrix hπ_surj
      hπ_ker P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf k b]
    have hentry := congrArg (fun X : Matrix I I ℤ ↦ (X b k : K)) hsymm.eq
    rw [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, Int.cast_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hentry
    change (Module.finrank F (Module.End F[G] (S k)) : K) * (C k b : K) =
      (C b k : K) * (Module.finrank F (Module.End F[G] (S b)) : K)
    rw [hentry, mul_comm]
  have hdetZ : 0 < C.det := det_cartanMatrix_pos (K := K) P S hind hPnoniso hPexhaustive
    hSnoniso hSexhaustive hf hπ_surj hπ_ker
  have hdetK : CKᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    change ((Int.castRingHom K).mapMatrix C).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ.ne'
  have hMD : M = D := by
    refine smul_right_injective (Matrix I I K) hdetK ?_
    calc CKᵀ.det • M = (CKᵀ.adjugate * CKᵀ) * M := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = CKᵀ.adjugate * (CKᵀ * D) := by rw [Matrix.mul_assoc, hCTM]
      _ = CKᵀ.det • D := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
          Matrix.one_mul]
  simpa [M, D, Matrix.diagonal_apply] using congrArg (fun X : Matrix I I K ↦ X i j) hMD

/-- **Split $G^0$-biorthogonality of Brauer and projective characters**: when $F[G]$ is Schur-split
over $F$ and $P_j \twoheadrightarrow S_j$ are projective covers,
$(\varphi_i, \Phi_j)_{G^0} = \delta_{i, j}$. -/
theorem pRegularPairing_brauerCharacter_projectiveModuleCharacter [Fact p.Prime] [CharP F p]
    [Algebra.IsSchurSplit F F[G]] [IsArtinianRing F[G]] {I : Type*} [Finite I] [DecidableEq I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    pRegularPairing p K G (brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i))
        (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P j) ∘ Subtype.val) =
      if i = j then 1 else 0 := by
  rw [pRegularPairing_brauerCharacter_projectiveModuleCharacter_eq_ite_finrank_end hπ_surj hπ_ker
    P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf i j,
    finrank_end_eq_one_of_isSchurSplit (S i), Nat.cast_one]

/-- Symmetric orientation $(\Phi_i, \varphi_j)_{G^0} = \delta_{i, j}$ when $F[G]$ is Schur-split. -/
theorem pRegularPairing_projectiveModuleCharacter_brauerCharacter [Fact p.Prime] [CharP F p]
    [Algebra.IsSchurSplit F F[G]] [IsArtinianRing F[G]] {I : Type*} [Finite I] [DecidableEq I]
    (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[F[G]] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    pRegularPairing p K G (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P i) ∘ Subtype.val)
        (brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S j)) =
      if i = j then 1 else 0 := by
  rw [pRegularPairing_symm, pRegularPairing_brauerCharacter_projectiveModuleCharacter hπ_surj
    hπ_ker P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf j i]
  simp only [eq_comm]

end CartanInnerProductsAndBiorthogonality

/-! ### 3. Unconditional Linear Independence and Brauer--Nesbitt Character Injectivity -/

section LinearIndependenceAndBrauerNesbitt

private lemma exists_projectiveCoverFamily_of_exhaustiveSimple {F G : Type u} [Field F] [Group G]
    [Finite G] {I : Type*} (S : I → FGModuleCat.{u} F[G])
    [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    ∃ (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
      (f : ∀ i, (P i).obj →ₗ[F[G]] (S i).obj),
      (∀ i, IsIndecomposableModule F[G] (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj)) ∧
      IsExhaustiveIndecomposableProjectiveFamily P ∧
      (∀ i, IsProjectiveCover (f i)) := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let _ : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  choose Psub hcov using fun i : I ↦ exists_isProjectiveCover_of_finite F F[G] (S i).obj
  let P : I → (finiteProjectiveModules F[G]).FullSubcategory := fun i ↦
    have : Module.Finite F[G] (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
    ⟨ModuleCat.of F[G] ↥(Psub i),
      finiteProjectiveModules_iff.mpr ⟨(hcov i).finite, (hcov i).projective⟩⟩
  let π : ∀ i, (P i).obj ⟶ (S i).obj := fun i ↦
    ModuleCat.ofHom (Finsupp.linearCombination F[G] id ∘ₗ (Psub i).subtype)
  have hcov' : ∀ i, IsProjectiveCover (π i).hom := fun i ↦
    ⟨(finiteProjectiveModules_iff.mp (P i).property).2, (hcov i).surjective,
      (hcov i).isSuperfluous_ker⟩
  have hind : ∀ i, IsIndecomposableModule F[G] (P i).obj := fun i ↦ (hcov' i).isIndecomposableModule
  have hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj) := fun i j hij ↦
    ⟨fun e ↦ by
      have : Module.Finite F[G] ↥(P i).obj := (finiteProjectiveModules_iff.mp (P i).property).1
      have : Module.Projective F[G] ↥(P i).obj := (finiteProjectiveModules_iff.mp (P i).property).2
      have hfin : IsFiniteLength F[G] ↥(P i).obj :=
        isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
      have : IsSimpleModule F[G]
          (↥(P i).obj ⧸ Ring.jacobson F[G] • (⊤ : Submodule F[G] ↥(P i).obj)) :=
        (hind i).isSimpleModule_quotient_jacobson_smul_top hfin
      have : IsSimpleModule F[G] ↥(S i).obj := inferInstance
      have : IsSimpleModule F[G] ↥(S j).obj := inferInstance
      have : Nontrivial ↥(S i).obj := IsSimpleModule.nontrivial F[G] ↥(S i).obj
      have : Nontrivial ↥(S j).obj := IsSimpleModule.nontrivial F[G] ↥(S j).obj
      let g : ↥(P i).obj →ₗ[F[G]] ↥(S j).obj := (π j).hom ∘ₗ e.toLinearMap
      have hgsurj : Function.Surjective g := (hcov' j).surjective.comp e.surjective
      have hk1 : LinearMap.ker (π i).hom = Ring.jacobson F[G] • (⊤ : Submodule F[G] ↥(P i).obj) :=
        ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective (hcov' i).surjective)
      have hk2 : LinearMap.ker g = Ring.jacobson F[G] • (⊤ : Submodule F[G] ↥(P i).obj) :=
        ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hgsurj)
      exact (hSnoniso hij).false
        (((π i).hom.quotKerEquivOfSurjective (hcov' i).surjective).symm.trans
          ((Submodule.quotEquivOfEq _ _ (hk1.trans hk2.symm)).trans
            (g.quotKerEquivOfSurjective hgsurj)))⟩
  have hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P := by
    rw [isExhaustiveIndecomposableProjectiveFamily_iff]
    intro X hX
    have hfin : IsFiniteLength F[G] X.obj :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hhead : IsSimpleModule F[G] (X.obj ⧸ Ring.jacobson F[G] • (⊤ : Submodule F[G] X.obj)) :=
      hX.isSimpleModule_quotient_jacobson_smul_top hfin
    obtain ⟨i, ⟨eS⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      (FGModuleCat.of F[G] (X.obj ⧸ Ring.jacobson F[G] • (⊤ : Submodule F[G] X.obj))) hhead
    have hmkQ : IsProjectiveCover (Ring.jacobson F[G] • (⊤ : Submodule F[G] X.obj)).mkQ :=
      isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
    have heS_ker : IsSuperfluous (LinearMap.ker eS.toLinearMap) := by
      rw [LinearEquiv.ker]; exact isSuperfluous_bot
    obtain ⟨eP, -⟩ := (hmkQ.comp eS.surjective heS_ker).exists_linearEquiv (hcov' i)
    exact ⟨i, ⟨eP⟩⟩
  exact ⟨P, fun i ↦ (π i).hom, hind, hPnoniso, hPexhaustive, hcov'⟩

variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Finite G]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)

/-- Isomorphic finitely generated $F[G]$-modules have identical Brauer characters on $G^0$. -/
theorem brauerCharacter_congr {M₁ M₂ : FGModuleCat.{u} F[G]} (e : (M₁ : Type u) ≃ₗ[F[G]] M₂) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M₁ =
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M₂ := by
  rw [brauerCharacter_def, brauerCharacter_def, ExactK0.of_congr e.toFGModuleCatIso]

variable [CharZero K]

/-- **Unconditional $K$-linear independence of irreducible Brauer characters on $G^0$**: for any
pairwise nonisomorphic family $S : I \to \mathrm{FGModuleCat}\,F[G]$ of simple $F[G]$-modules
(without assuming Schur splitting, exhaustiveness, or finiteness of $I$), the Brauer characters
$\{\varphi_{S_i}\}_{i \in I}$ are $K$-linearly independent. -/
theorem linearIndependent_brauerCharacter {I : Type*}
    (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j)) :
    LinearIndependent K
      (fun i : I ↦ brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i)) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let _ : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  obtain ⟨n, S₀, hS₀, hS₀noniso, hS₀exhaustive⟩ := exists_isExhaustiveSimpleFamily F[G]
  let _ : ∀ k, IsSimpleModule F[G] (S₀ k) := hS₀
  obtain ⟨P₀, f₀, hind₀, hP₀noniso, hP₀exhaustive, hf₀⟩ :=
    exists_projectiveCoverFamily_of_exhaustiveSimple S₀ hS₀noniso hS₀exhaustive
  have hli₀ : LinearIndependent K
      (fun k : Fin n ↦ brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S₀ k)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
    have hpair := congrArg
      (fun φ ↦ pRegularPairing p K G φ
        (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P₀ k) ∘ Subtype.val)) hc
    rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at hpair
    have hterm : ∀ m : Fin n,
        pRegularPairing p K G
          (c m • brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S₀ m))
          (projectiveModuleCharacter (K := K) hπ_surj hπ_ker (P₀ k) ∘ Subtype.val) =
          if m = k then c k * (Module.finrank F (Module.End F[G] (S₀ k)) : K) else 0 := fun m ↦ by
      rw [LinearMap.map_smul₂, smul_eq_mul,
        pRegularPairing_brauerCharacter_projectiveModuleCharacter_eq_ite_finrank_end hπ_surj hπ_ker
          P₀ S₀ hind₀ hP₀noniso hP₀exhaustive hS₀noniso hS₀exhaustive hf₀ m k]
      split_ifs with hmk
      · subst hmk; rfl
      · simp
    simp_rw [hterm] at hpair
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
    have hd_pos : 0 < Module.finrank F (Module.End F[G] (S₀ k)) := by
      let _ : Module F (S₀ k).obj := Module.restrictScalars F F[G] (S₀ k).obj
      have : IsScalarTower F F[G] (S₀ k).obj := IsScalarTower.restrictScalars F F[G] (S₀ k).obj
      have : Module.Finite F[G] (S₀ k).obj := (S₀ k).2
      have : Module.Finite F (S₀ k).obj := .trans F[G] (S₀ k).obj
      exact finrank_end_pos (k := F) (A := F[G]) (S := S₀ k)
    exact (mul_eq_zero.mp hpair).resolve_right (Nat.cast_ne_zero.mpr hd_pos.ne')
  choose idx hidx using fun i : I ↦
    (isExhaustiveSimpleFamily_iff S₀).mp hS₀exhaustive (S i) inferInstance
  have hinj : Function.Injective idx := fun i₁ i₂ heq ↦ by
    by_contra hne
    obtain ⟨e₁⟩ := hidx i₁
    obtain ⟨e₂⟩ := hidx i₂
    exact (hSnoniso hne).false (e₁.trans (heq ▸ e₂.symm))
  have hfun : (fun i : I ↦ brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i)) =
      (fun k : Fin n ↦ brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S₀ k)) ∘ idx :=
    funext fun i ↦ brauerCharacter_congr hπ_surj hπ_ker (hidx i).some
  rw [hfun]
  exact hli₀.comp idx hinj

/-- **Injectivity of `TauCeti.brauerCharacterK0`**: over any characteristic-zero complete discrete
valuation ring $p$-modular system, virtual $F[G]$-modules are uniquely determined in $G_0(F[G])$ by
their Brauer characters on $G^0$. -/
theorem brauerCharacterK0_injective :
    Function.Injective (brauerCharacterK0 (p := p) (K := K) (G := G) hπ_surj hπ_ker) := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let _ : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily F[G]
  let _ : ∀ i, IsSimpleModule F[G] (S i) := hS
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_brauerCharacter (K := K) hπ_surj hπ_ker S hSnoniso)
  intro y z hyz
  refine sub_eq_zero.mp (bS.repr.injective (Finsupp.ext fun i ↦ ?_))
  have hx : brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker (y - z) = 0 := by
    rw [map_sub, hyz, sub_self]
  have hexp := congrArg (brauerCharacterK0 (p := p) (K := K) hπ_surj hπ_ker)
    (bS.sum_repr (y - z)).symm
  rw [hx, map_sum] at hexp
  have h0 : ∑ j : Fin n, (bS.repr (y - z) j : K) •
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S j) = 0 := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hexp.symm
    rw [simpleClassBasis_apply, map_zsmul, ← brauerCharacter_def, Int.cast_smul_eq_zsmul]
  simpa using Int.cast_eq_zero.mp (hli (fun j ↦ (bS.repr (y - z) j : K)) h0 i)

/-- **Brauer--Nesbitt simple-module character injectivity**: without assuming Schur splitting of
$K[G]$ or $F[G]$, two simple finitely generated left $F[G]$-modules are $F[G]$-linearly isomorphic
if and only if their Brauer characters agree on $G^0$. -/
theorem nonempty_linearEquiv_iff_brauerCharacter_eq (S₁ S₂ : FGModuleCat.{u} F[G])
    [IsSimpleModule F[G] S₁] [IsSimpleModule F[G] S₂] :
    Nonempty ((S₁ : Type u) ≃ₗ[F[G]] S₂) ↔
      brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S₁ =
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S₂ := by
  refine ⟨fun ⟨e⟩ ↦ brauerCharacter_congr hπ_surj hπ_ker e, fun hEq ↦ ?_⟩
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  let fam : Bool → FGModuleCat.{u} F[G] := fun b ↦ if b then S₂ else S₁
  have : ∀ b, IsSimpleModule F[G] ↥(fam b) := fun b ↦ by
    cases b
    · exact ‹IsSimpleModule F[G] S₁›
    · exact ‹IsSimpleModule F[G] S₂›
  have hNoniso : Pairwise fun b₁ b₂ ↦ IsEmpty ((fam b₁ : Type u) ≃ₗ[F[G]] fam b₂) := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · exact hEmpty
    · exact ⟨fun e ↦ hEmpty.false e.symm⟩
    · exact absurd rfl hb
  have hinj := (linearIndependent_brauerCharacter (K := K) hπ_surj hπ_ker fam hNoniso).injective
  exact Bool.false_ne_true (hinj hEq)

end LinearIndependenceAndBrauerNesbitt

/-! ### 4. Concrete $(\mathbb{Q}_2, \mathbb{Z}_2, \mathbb{F}_2)[C_2]$ Biorthogonality Witness -/

section DyadicBiorthogonalityWitness

/-- Canonical `ℤ_[2]`-algebra structure on `ZMod 2` via `PadicInt.toZMod`. -/
noncomputable local instance instAlgebraPadicIntTwoZModTwoBiorth : Algebra ℤ_[2] (ZMod 2) :=
  (PadicInt.toZMod (p := 2)).toAlgebra

private lemma isSchurSplit_cyclicTwo_zmodTwo :
    Algebra.IsSchurSplit (ZMod 2) ((ZMod 2)[Multiplicative (ZMod 2)]) := by
  let G := Multiplicative (ZMod 2)
  let A := (ZMod 2)[G]
  let ρT := _root_.Representation.trivial (ZMod 2) G (ZMod 2)
  let _ : Module.Finite A ρT.asModule := Module.Finite.of_restrictScalars_finite (ZMod 2) A _
  let T : FGModuleCat A := FGModuleCat.of A ρT.asModule
  have hTsimple : IsSimpleModule A T := by
    rw [← _root_.Representation.irreducible_iff_isSimpleModule_asModule]
    simpa using _root_.Representation.isIrreducible_ofLinearCharacter (1 : G →* (ZMod 2)ˣ)
  obtain ⟨⟨⟩, ⟨eTS⟩⟩ := (isExhaustiveSimpleFamily_iff cyclicTwoZModTwoSimple).mp
    isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple T hTsimple
  refine ⟨fun 𝔪 h𝔪 ↦ ?_⟩
  have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
  have : Module.Finite A (A ⧸ 𝔪) :=
    Module.Finite.of_surjective (Submodule.mkQ 𝔪) (Submodule.mkQ_surjective 𝔪)
  obtain ⟨⟨⟩, ⟨eQS⟩⟩ := (isExhaustiveSimpleFamily_iff cyclicTwoZModTwoSimple).mp
    isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple (FGModuleCat.of A (A ⧸ 𝔪)) h𝔪
  classical
  have hcard : Nat.card (A ⧸ 𝔪) = 2 := by
    simpa using Nat.card_congr ((eQS.trans eTS.symm).toEquiv.trans
      (_root_.Representation.asModuleEquiv ρT).toEquiv)
  have : Finite (A ⧸ 𝔪) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (A ⧸ 𝔪)
  let q₁ : A ⧸ 𝔪 := Submodule.Quotient.mk 1
  have hmk (a : A) : (Submodule.Quotient.mk a : A ⧸ 𝔪) = a • q₁ := by
    change Submodule.Quotient.mk a = Submodule.Quotient.mk (a * 1)
    rw [mul_one]
  have hq₁ : q₁ ≠ 0 := by
    intro h0
    have := IsSimpleModule.nontrivial A (A ⧸ 𝔪)
    obtain ⟨x, hx⟩ := exists_ne (0 : A ⧸ 𝔪)
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 x
    exact hx (by rw [hmk a, h0, smul_zero])
  have huniv : ({0, q₁} : Finset (A ⧸ 𝔪)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair hq₁.symm, ← Nat.card_eq_fintype_card, hcard])
  refine Module.isSchurSplit_iff_forall_exists_smul.mpr ⟨h𝔪, fun g ↦ ?_⟩
  have hmem : g q₁ ∈ ({0, q₁} : Finset (A ⧸ 𝔪)) := huniv ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with hg0 | hg1
  · refine ⟨0, fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 x
    rw [hmk a, g.map_smul, hg0, smul_zero, zero_smul]
  · refine ⟨1, fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 x
    rw [hmk a, g.map_smul, Finset.mem_singleton.mp hg1, one_smul]

/-- **Active dyadic $C_2$ biorthogonality and Cartan-pairing witness**: on the `[Nontrivial]`
group $C_2 = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$ over $(\mathbb{Q}_2, \mathbb{Z}_2,
\mathbb{F}_2)$, $\mathbb{F}_2[C_2]$ is Schur-split, $(\Phi_P, \Phi_P)_{C_2^0} = 2$, and
$(\varphi_S, \Phi_P)_{C_2^0} = 1$. -/
theorem dyadic_cyclicTwo_biorthogonality_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Algebra.IsSchurSplit (ZMod 2) ((ZMod 2)[Multiplicative (ZMod 2)]) ∧
      pRegularPairing 2 ℚ_[2] (Multiplicative (ZMod 2))
        (projectiveModuleCharacter (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
          (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
          (cyclicTwoZModTwoProj ()) ∘ Subtype.val)
        (projectiveModuleCharacter (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
          (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
          (cyclicTwoZModTwoProj ()) ∘ Subtype.val) = 2 ∧
      pRegularPairing 2 ℚ_[2] (Multiplicative (ZMod 2))
        (brauerCharacter (p := 2) (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
          (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
          (cyclicTwoZModTwoSimple ()))
        (projectiveModuleCharacter (R := ℤ_[2]) (K := ℚ_[2]) (F := ZMod 2)
          (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
          (cyclicTwoZModTwoProj ()) ∘ Subtype.val) = 1 := by
  let G := Multiplicative (ZMod 2)
  let A := (ZMod 2)[G]
  let _ : IsArtinianRing A := IsArtinianRing.of_finite (ZMod 2) A
  have : Algebra.IsSchurSplit (ZMod 2) A := isSchurSplit_cyclicTwo_zmodTwo
  have hsurj : Function.Surjective (algebraMap ℤ_[2] (ZMod 2)) :=
    ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))
  have hker : RingHom.ker (algebraMap ℤ_[2] (ZMod 2)) = IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.ker_toZMod
  obtain ⟨S₀, f₀, _, _, _, hf₀⟩ :=
    exists_projectiveCoverFamily_of_exhaustiveSimple cyclicTwoZModTwoSimple
      pairwise_noniso_cyclicTwoZModTwoSimple isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple
  obtain ⟨⟨⟩, ⟨eP⟩⟩ := (isExhaustiveIndecomposableProjectiveFamily_iff cyclicTwoZModTwoProj).mp
    isExhaustive_cyclicTwoZModTwoProj (S₀ ()) (hf₀ ()).isIndecomposableModule
  have hcov : ∀ u : Unit, IsProjectiveCover (f₀ u ∘ₗ eP.symm.toLinearMap) := fun ⟨⟩ ↦
    ⟨(finiteProjectiveModules_iff.mp (cyclicTwoZModTwoProj ()).property).2,
      (hf₀ ()).surjective.comp eP.symm.surjective,
      by
        rw [LinearMap.ker_comp]
        exact TauCeti.isSuperfluous_iff.mpr fun U hU ↦ by
          have hmap : LinearMap.ker (f₀ ()) ⊔ U.map eP.symm.toLinearMap = ⊤ := by
            apply Submodule.comap_injective_of_surjective eP.symm.surjective
            rw [Submodule.comap_top, ← hU]
            ext x
            simp only [Submodule.mem_comap, Submodule.mem_sup, Submodule.mem_map]
            refine ⟨?_, ?_⟩
            · rintro ⟨a, ha, b, ⟨u, hu, rfl⟩, hab⟩
              refine ⟨eP a, by simpa using ha, u, hu, ?_⟩
              apply eP.symm.injective
              simpa [map_add] using hab
            · rintro ⟨y, hy, u, hu, rfl⟩
              exact ⟨eP.symm y, hy, eP.symm u, ⟨u, hu, rfl⟩, (map_add eP.symm y u).symm⟩
          have htop := (hf₀ ()).isSuperfluous_ker.eq_top_of_sup_eq_top hmap
          exact Submodule.map_injective_of_injective eP.symm.injective
            (htop.trans ((Submodule.map_top eP.symm.toLinearMap).trans
              (LinearMap.range_eq_top.mpr eP.symm.surjective)).symm)⟩
  refine ⟨⟨⟨1, Multiplicative.ofAdd 1, one_ne_ofAdd_one⟩⟩, isSchurSplit_cyclicTwo_zmodTwo, ?_, ?_⟩
  · rw [pRegularPairing_projectiveModuleCharacter_eq_cartanMatrix hsurj hker cyclicTwoZModTwoProj
      cyclicTwoZModTwoSimple isIndecomposable_cyclicTwoZModTwoProj
      pairwise_noniso_cyclicTwoZModTwoProj isExhaustive_cyclicTwoZModTwoProj
      pairwise_noniso_cyclicTwoZModTwoSimple isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple
      hcov () (), cartanMatrix_cyclicTwo_zmodTwo, Matrix.of_apply]
    norm_num
  · rw [pRegularPairing_brauerCharacter_projectiveModuleCharacter (K := ℚ_[2]) hsurj hker
      cyclicTwoZModTwoProj cyclicTwoZModTwoSimple isIndecomposable_cyclicTwoZModTwoProj
      pairwise_noniso_cyclicTwoZModTwoProj isExhaustive_cyclicTwoZModTwoProj
      pairwise_noniso_cyclicTwoZModTwoSimple isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple
      hcov () ()]
    simp

end DyadicBiorthogonalityWitness

end TauCeti

end
