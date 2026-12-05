module

public import PaperLib.Algebra.QuantumGroup.DrinfeldElement
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

/-!
# Braided, Balanced, Ribbon, and Spherical Module Categories over Quasitriangular Bialgebras

For a universal $R$-matrix `𝓡 : Bialgebra.UniversalRMatrix R H` on an `R`-bialgebra `H`, we
construct the module-level braiding equivalence `TauCeti.BialgebraModule.braidEquiv` on coproduct
tensor products `TauCeti.BialgebraModule.Tensor R H M N` and prove its naturality, forward and
reverse hexagon identities, and monodromy double-braiding formula. Over a field `k`, this equips
both `TauCeti.HopfModuleCat k H` and `TauCeti.FiniteHopfModuleCat k H` with
`CategoryTheory.BraidedCategory` structures whose symmetry is equivalent to `𝓡.IsTriangular`.

Over a `k`-Hopf algebra `H`, we prove the braided evaluation formula on contragredient right duals,
identify `TauCeti.drinfeldIso` with `TauCeti.FiniteHopfModuleCat.unitEvalIso` at a Drinfeld unit
`u : Hˣ`, construct `TauCeti.BalancedCategory` structures from a central balancing unit `ν : Hˣ`,
prove `TauCeti.RibbonCategory` when `S(ν) = ν`, and identify `TauCeti.pivotalOfBalanced` and its
spherical left and right traces with the charmed group-like pivot `g = u * ν⁻¹`.

## Main declarations

- `TauCeti.BialgebraModule.braidEquiv`, `TauCeti.BialgebraModule.braidEquiv_hexagon_forward`,
  `TauCeti.BialgebraModule.braidEquiv_hexagon_reverse`, `TauCeti.BialgebraModule.centralTwistEquiv`.
- `TauCeti.HopfModuleCat.braidedCategory`, `TauCeti.FiniteHopfModuleCat.braidedCategory`,
  `TauCeti.FiniteHopfModuleCat.toHopfModuleCatBraided`,
  `TauCeti.HopfModuleCat.symmetricCategory_iff_isTriangular`,
  `TauCeti.FiniteHopfModuleCat.symmetricCategory_iff_isTriangular`.
- `TauCeti.FiniteHopfModuleCat.evaluation_braiding_tmul`,
  `TauCeti.FiniteHopfModuleCat.drinfeldIso_eq_unitEvalIso`,
  `TauCeti.FiniteHopfModuleCat.dualEquiv_drinfeldIso_hom_apply`.
- `TauCeti.HopfModuleCat.balancedCategory`, `TauCeti.HopfModuleCat.ribbonBalancedCategory`,
  `TauCeti.FiniteHopfModuleCat.balancedCategory`,
  `TauCeti.FiniteHopfModuleCat.ribbonBalancedCategory`,
  `TauCeti.FiniteHopfModuleCat.ribbonCategory`,
  `TauCeti.FiniteHopfModuleCat.ribbonCategoryOfRibbonElement`,
  `TauCeti.FiniteHopfModuleCat.sphericalCategory`,
  `TauCeti.FiniteHopfModuleCat.sphericalCategoryOfRibbonElement`,
  `TauCeti.FiniteHopfModuleCat.pivotalOfBalanced_eq_pivotalCategory`,
  `TauCeti.FiniteHopfModuleCat.leftTrace_eq_rightTrace_eq_trace_smul`,
  `TauCeti.FiniteHopfModuleCat.trace_eq_smul`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing
open scoped TensorProduct
namespace TauCeti.BialgebraModule
section BraidEquiv
variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
variable (𝓡 : Bialgebra.UniversalRMatrix R H) (M N P : Type*)
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
  [AddCommMonoid P] [Module R P] [Module H P] [IsScalarTower R H P]

private lemma comm_tensorPairAction {A B : Type*} [Semiring A] [Algebra R A] [Semiring B]
    [Algebra R B] {V W : Type*} [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V]
    [AddCommMonoid W] [Module R W] [Module B W] [IsScalarTower R B W] (t : A ⊗[R] B)
    (z : V ⊗[R] W) :
    _root_.TensorProduct.comm R V W (tensorPairAction R V W t z) =
      tensorPairAction R W V (_root_.TensorProduct.comm R A B t)
        (_root_.TensorProduct.comm R V W z) := by
  induction t using _root_.TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]
  | tmul a b =>
    induction z using _root_.TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    | tmul v w => simp

private def braidEquivAux : Tensor R H M N ≃ₗ[R] Tensor R H N M :=
  LinearEquiv.ofLinearMap
    ((tensorEquiv R H N M).symm.toLinearMap ∘ₗ (_root_.TensorProduct.comm R M N).toLinearMap ∘ₗ
      tensorPairAction R M N 𝓡.rElem ∘ₗ (tensorEquiv R H M N).toLinearMap)
    ((tensorEquiv R H M N).symm.toLinearMap ∘ₗ tensorPairAction R M N 𝓡.invElem ∘ₗ
      (_root_.TensorProduct.comm R N M).toLinearMap ∘ₗ (tensorEquiv R H N M).toLinearMap)
    (by
      ext z; apply (tensorEquiv R H N M).injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.id_apply]
      rw [← mul_apply_eq_comp, ← map_mul, 𝓡.rElem_mul_invElem, map_one, one_apply_eq_self,
        _root_.TensorProduct.comm_comm])
    (by
      ext z; apply (tensorEquiv R H M N).injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.id_apply]
      rw [_root_.TensorProduct.comm_comm, ← mul_apply_eq_comp, ← map_mul, 𝓡.invElem_mul_rElem,
        map_one, one_apply_eq_self])

/-- Module-level `H`-linear braiding equivalence `β_{M, N} = τ_{M, N} ∘ ρ_{M, N}(ℛ)` on
`BialgebraModule.Tensor R H M N` induced by a universal $R$-matrix `𝓡` on `H`. -/
def braidEquiv : Tensor R H M N ≃ₗ[H] Tensor R H N M where
  __ := braidEquivAux 𝓡 M N
  map_smul' h z := by
    apply (tensorEquiv R H N M).injective
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe, braidEquivAux,
      LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply, LinearEquiv.apply_symm_apply,
      tensorEquiv_smul, tensorAction_apply, RingHom.id_apply]
    rw [← mul_apply_eq_comp, ← map_mul, ← 𝓡.comulOp_mul_rElem h, map_mul, mul_apply_eq_comp,
      comm_tensorPairAction, _root_.TensorProduct.comm_comm]

/-- Equational formula for `BialgebraModule.braidEquiv 𝓡 M N`. -/
theorem braidEquiv_def (z : Tensor R H M N) :
    braidEquiv 𝓡 M N z = (tensorEquiv R H N M).symm
      (_root_.TensorProduct.comm R M N (tensorPairAction R M N 𝓡.rElem (tensorEquiv R H M N z))) :=
  by simp [braidEquiv, braidEquivAux]

/-- Action of `braidEquiv 𝓡 M N` on underlying `R`-tensor products. -/
@[simp, grind =] theorem tensorEquiv_braidEquiv_apply (z : Tensor R H M N) :
    tensorEquiv R H N M (braidEquiv 𝓡 M N z) =
      _root_.TensorProduct.comm R M N (tensorPairAction R M N 𝓡.rElem (tensorEquiv R H M N z)) := by
  simp [braidEquiv, braidEquivAux]

/-- Action of `(braidEquiv 𝓡 M N).symm` on underlying `R`-tensor products. -/
@[simp, grind =] theorem tensorEquiv_braidEquiv_symm_apply (z : Tensor R H N M) :
    tensorEquiv R H M N ((braidEquiv 𝓡 M N).symm z) =
      tensorPairAction R M N 𝓡.invElem (_root_.TensorProduct.comm R N M (tensorEquiv R H N M z)) :=
  by simp [braidEquiv, braidEquivAux]

/-- Flipped-inverse form of `(braidEquiv 𝓡 M N).symm`: `τ_{N, M} ∘ ρ_{N, M}(ℛ₂₁⁻¹)`. -/
theorem tensorEquiv_braidEquiv_symm_apply_comm (z : Tensor R H N M) :
    tensorEquiv R H M N ((braidEquiv 𝓡 M N).symm z) = _root_.TensorProduct.comm R N M
      (tensorPairAction R N M (_root_.TensorProduct.comm R H H 𝓡.invElem)
        (tensorEquiv R H N M z)) := by
  rw [tensorEquiv_braidEquiv_symm_apply, comm_tensorPairAction, _root_.TensorProduct.comm_comm]

/-- On `M ⊗_R N`, the double braiding `β_{N, M} ∘ β_{M, N}` acts as the monodromy `ℛ₂₁ * ℛ`. -/
theorem tensorEquiv_braidEquiv_braidEquiv_apply (z : Tensor R H M N) :
    tensorEquiv R H M N (braidEquiv 𝓡 N M (braidEquiv 𝓡 M N z)) =
      tensorPairAction R M N (𝓡.monodromyUnit : H ⊗[R] H) (tensorEquiv R H M N z) := by
  rw [tensorEquiv_braidEquiv_apply, tensorEquiv_braidEquiv_apply, comm_tensorPairAction,
    _root_.TensorProduct.comm_comm, ← mul_apply_eq_comp, ← map_mul,
    Bialgebra.UniversalRMatrix.coe_monodromyUnit]
section Naturality
variable {M N} {M' N' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module H M'] [IsScalarTower R H M']
  [AddCommMonoid N'] [Module R N'] [Module H N'] [IsScalarTower R H N']

/-- Naturality of `braidEquiv` with respect to `H`-linear intertwiners `f : M →ₗ[H] M'` and
`g : N →ₗ[H] N'`. -/
theorem braidEquiv_natural (f : M →ₗ[H] M') (g : N →ₗ[H] N') :
    (braidEquiv 𝓡 M' N').toLinearMap ∘ₗ tensorMap R H f g =
      tensorMap R H g f ∘ₗ (braidEquiv 𝓡 M N).toLinearMap := by
  refine Tensor.ext fun m n ↦ (tensorEquiv R H N' M').injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorMap_tmul,
    tensorEquiv_braidEquiv_apply, tensorEquiv_tensorMap, tensorEquiv_tmul]
  have hfg : f m ⊗ₜ[R] g n = _root_.TensorProduct.map (f.restrictScalars R)
      (g.restrictScalars R) (m ⊗ₜ[R] n) := rfl
  rw [hfg, ← tensorPairAction_natural R f g 𝓡.rElem (m ⊗ₜ[R] n)]
  exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
    (_root_.TensorProduct.comm R M' N').toLinearMap ∘ₗ
      _root_.TensorProduct.map (f.restrictScalars R) (g.restrictScalars R) =
      _root_.TensorProduct.map (g.restrictScalars R) (f.restrictScalars R) ∘ₗ
        (_root_.TensorProduct.comm R M N).toLinearMap) (tensorPairAction R M N 𝓡.rElem (m ⊗ₜ[R] n))

/-- Pointwise naturality of `braidEquiv` on `tensorMap R H f g z`. -/
theorem braidEquiv_tensorMap (f : M →ₗ[H] M') (g : N →ₗ[H] N') (z : Tensor R H M N) :
    braidEquiv 𝓡 M' N' (tensorMap R H f g z) = tensorMap R H g f (braidEquiv 𝓡 M N z) :=
  LinearMap.congr_fun (braidEquiv_natural 𝓡 f g) z
end Naturality

private def tripleAction : H ⊗[R] (H ⊗[R] H) →ₐ[R] Module.End R (M ⊗[R] (N ⊗[R] P)) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul R R M) (tensorPairAction R N P))

private lemma tripleAction_tmul (a b c : H) (m : M) (n : N) (p : P) :
    tripleAction (R := R) M N P (a ⊗ₜ[R] (b ⊗ₜ[R] c)) (m ⊗ₜ[R] (n ⊗ₜ[R] p)) =
      (a • m) ⊗ₜ[R] ((b • n) ⊗ₜ[R] (c • p)) := by
  simp [tripleAction, Module.endTensorEndAlgHom_apply]

private def toTripleEquiv : Tensor R H M (Tensor R H N P) ≃ₗ[R] M ⊗[R] (N ⊗[R] P) :=
  (tensorEquiv R H M (Tensor R H N P)).trans
    (_root_.TensorProduct.congr (LinearEquiv.refl R M) (tensorEquiv R H N P))

private lemma braidEquiv_restrictScalars :
    (braidEquiv 𝓡 M P).toLinearMap.restrictScalars R =
      (tensorEquiv R H P M).symm.toLinearMap ∘ₗ (_root_.TensorProduct.comm R M P).toLinearMap ∘ₗ
        tensorPairAction R M P 𝓡.rElem ∘ₗ (tensorEquiv R H M P).toLinearMap := by
  ext z; apply (tensorEquiv R H P M).injective; simp

private lemma smul_tmul_eq_symm (b : H) (m : M) (n : N) :
    b • tmul R H m n =
      (tensorEquiv R H M N).symm (tensorPairAction R M N (Coalgebra.comul b) (m ⊗ₜ[R] n)) :=
  (tensorEquiv R H M N).injective (by simp [tensorAction_apply])

/-- Forward hexagon identity for `braidEquiv` on `BialgebraModule.Tensor`. -/
theorem braidEquiv_hexagon_forward :
    ((assoc R H M N P).trans (braidEquiv 𝓡 M (Tensor R H N P))).trans (assoc R H N P M) =
      ((tensorCongr R H (braidEquiv 𝓡 M N) (LinearEquiv.refl H P)).trans
        (assoc R H N M P)).trans (tensorCongr R H (LinearEquiv.refl H N) (braidEquiv 𝓡 M P)) := by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun xy p ↦ ?_)
  induction xy using Tensor.inductionOn with
  | hadd x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | htmul m n =>
    apply (toTripleEquiv (R := R) (H := H) N P M).injective
    let rot := (_root_.TensorProduct.assoc R N P M).toLinearMap ∘ₗ
      (_root_.TensorProduct.comm R M (N ⊗[R] P)).toLinearMap
    have hL (t : H ⊗[R] H) :
        toTripleEquiv N P M (assoc R H N P M ((tensorEquiv R H (Tensor R H N P) M).symm
          (_root_.TensorProduct.comm R M (Tensor R H N P)
            (tensorPairAction R M (Tensor R H N P) t (m ⊗ₜ[R] tmul R H n p))))) =
          rot (tripleAction M N P
            ((Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)) t)
            (m ⊗ₜ[R] (n ⊗ₜ[R] p))) := by
      induction t using _root_.TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      | tmul a b =>
        simp only [tensorPairAction_tmul, _root_.TensorProduct.comm_tmul, tensorEquiv_symm_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
          smul_tmul_eq_symm]
        induction Coalgebra.comul (R := R) b using _root_.TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [map_add, LinearMap.add_apply, add_tmul, _root_.TensorProduct.tmul_add, hu, hv]
        | tmul c d => simp [toTripleEquiv, rot, tripleAction_tmul]
    have hR (u v : H ⊗[R] H) :
        toTripleEquiv N P M ((tensorEquiv R H N (Tensor R H P M)).symm
          (_root_.TensorProduct.map LinearMap.id
            ((tensorEquiv R H P M).symm.toLinearMap ∘ₗ (_root_.TensorProduct.comm R M P).toLinearMap
              ∘ₗ tensorPairAction R M P u ∘ₗ (tensorEquiv R H M P).toLinearMap)
            (tensorEquiv R H N (Tensor R H M P) (assoc R H N M P (tmul R H
              ((tensorEquiv R H N M).symm
                (_root_.TensorProduct.comm R M N (tensorPairAction R M N v (m ⊗ₜ[R] n)))) p))))) =
          rot (tripleAction M N P
            (PaperLib.Algebra.TensorProduct.include13 H u *
              PaperLib.Algebra.TensorProduct.include12 H v)
            (m ⊗ₜ[R] (n ⊗ₜ[R] p))) := by
      induction v using _root_.TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, add_tmul, mul_add, hv₁, hv₂]
      | tmul c d =>
        induction u using _root_.TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ =>
          simp only [map_add, LinearMap.add_comp, LinearMap.comp_add,
            _root_.TensorProduct.map_add_right, LinearMap.add_apply, add_mul, hu₁, hu₂]
        | tmul a b => simp [toTripleEquiv, rot, tripleAction_tmul, mul_smul]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, assoc_tmul, tensorCongr_apply,
      LinearEquiv.refl_toLinearMap, tensorMap_tmul, LinearMap.id_apply]
    rw [braidEquiv_def 𝓡 M (Tensor R H N P), tensorEquiv_tmul, hL 𝓡.rElem,
      ← LinearEquiv.symm_apply_apply (tensorEquiv R H N (Tensor R H P M))
        (tensorMap R H LinearMap.id (braidEquiv 𝓡 M P).toLinearMap _),
      tensorEquiv_tensorMap, LinearMap.restrictScalars_id, braidEquiv_restrictScalars 𝓡 M P,
      braidEquiv_def 𝓡 M N, tensorEquiv_tmul, hR 𝓡.rElem 𝓡.rElem, 𝓡.comul_right_rElem]

/-- Pointwise form of the forward hexagon identity for `braidEquiv`. -/
theorem braidEquiv_hexagon_forward_apply (z : Tensor R H (Tensor R H M N) P) :
    assoc R H N P M (braidEquiv 𝓡 M (Tensor R H N P) (assoc R H M N P z)) =
      tensorMap R H LinearMap.id (braidEquiv 𝓡 M P).toLinearMap
        (assoc R H N M P (tensorMap R H (braidEquiv 𝓡 M N).toLinearMap LinearMap.id z)) := by
  simpa only [LinearEquiv.trans_apply, tensorCongr_apply, LinearEquiv.refl_toLinearMap] using
    LinearEquiv.congr_fun (braidEquiv_hexagon_forward 𝓡 M N P) z

/-- Reverse hexagon identity for `braidEquiv` on `BialgebraModule.Tensor`. -/
theorem braidEquiv_hexagon_reverse :
    ((assoc R H M N P).symm.trans (braidEquiv 𝓡 (Tensor R H M N) P)).trans (assoc R H P M N).symm =
      ((tensorCongr R H (LinearEquiv.refl H M) (braidEquiv 𝓡 N P)).trans
        (assoc R H M P N).symm).trans (tensorCongr R H (braidEquiv 𝓡 M P) (LinearEquiv.refl H N)) :=
  by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun m np ↦ ?_)
  induction np using Tensor.inductionOn with
  | hadd x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | htmul n p =>
    apply (assoc R H P M N).injective; apply (toTripleEquiv (R := R) (H := H) P M N).injective
    let rotL := (_root_.TensorProduct.comm R (M ⊗[R] N) P).toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc R M N P).symm.toLinearMap
    have hL (t : H ⊗[R] H) :
        toTripleEquiv P M N ((tensorEquiv R H P (Tensor R H M N)).symm
          (_root_.TensorProduct.comm R (Tensor R H M N) P
            (tensorPairAction R (Tensor R H M N) P t (tmul R H m n ⊗ₜ[R] p)))) =
          rotL (tripleAction M N P (Algebra.TensorProduct.assoc R R R H H H
            ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) t))
            (m ⊗ₜ[R] (n ⊗ₜ[R] p))) := by
      induction t using _root_.TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      | tmul a b =>
        simp only [tensorPairAction_tmul, _root_.TensorProduct.comm_tmul, tensorEquiv_symm_tmul,
          Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.id_apply,
          smul_tmul_eq_symm]
        induction Coalgebra.comul (R := R) a using _root_.TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [map_add, LinearMap.add_apply, tmul_add, _root_.TensorProduct.add_tmul, hu, hv]
        | tmul c d => simp [toTripleEquiv, rotL, tripleAction_tmul]
    have hR (u v : H ⊗[R] H) :
        toTripleEquiv P M N (assoc R H P M N ((tensorEquiv R H (Tensor R H P M) N).symm
          (_root_.TensorProduct.map
            ((tensorEquiv R H P M).symm.toLinearMap ∘ₗ (_root_.TensorProduct.comm R M P).toLinearMap
              ∘ₗ tensorPairAction R M P u ∘ₗ (tensorEquiv R H M P).toLinearMap) LinearMap.id
            (tensorEquiv R H (Tensor R H M P) N ((assoc R H M P N).symm (tmul R H m
              ((tensorEquiv R H P N).symm
                (_root_.TensorProduct.comm R N P (tensorPairAction R N P v (n ⊗ₜ[R] p)))))))))) =
          rotL (tripleAction M N P
            (PaperLib.Algebra.TensorProduct.include13 H u *
              PaperLib.Algebra.TensorProduct.include23 H v)
            (m ⊗ₜ[R] (n ⊗ₜ[R] p))) := by
      induction v using _root_.TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, tmul_add, mul_add, hv₁, hv₂]
      | tmul c d =>
        induction u using _root_.TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ =>
          simp only [map_add, LinearMap.add_comp, LinearMap.comp_add,
            _root_.TensorProduct.map_add_left, LinearMap.add_apply, add_mul, hu₁, hu₂]
        | tmul a b => simp [toTripleEquiv, rotL, tripleAction_tmul, mul_smul]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, assoc_symm_tmul,
      LinearEquiv.apply_symm_apply, tensorCongr_apply, LinearEquiv.refl_toLinearMap,
      tensorMap_tmul, LinearMap.id_apply]
    rw [braidEquiv_def 𝓡 (Tensor R H M N) P, tensorEquiv_tmul, hL 𝓡.rElem,
      ← LinearEquiv.symm_apply_apply (tensorEquiv R H (Tensor R H P M) N)
        (tensorMap R H (braidEquiv 𝓡 M P).toLinearMap LinearMap.id _),
      tensorEquiv_tensorMap, LinearMap.restrictScalars_id, braidEquiv_restrictScalars 𝓡 M P,
      braidEquiv_def 𝓡 N P, tensorEquiv_tmul, hR 𝓡.rElem 𝓡.rElem, 𝓡.comul_left_rElem]

/-- Pointwise form of the reverse hexagon identity for `braidEquiv`. -/
theorem braidEquiv_hexagon_reverse_apply (z : Tensor R H M (Tensor R H N P)) :
    (assoc R H P M N).symm (braidEquiv 𝓡 (Tensor R H M N) P ((assoc R H M N P).symm z)) =
      tensorMap R H (braidEquiv 𝓡 M P).toLinearMap LinearMap.id
        ((assoc R H M P N).symm (tensorMap R H LinearMap.id (braidEquiv 𝓡 N P).toLinearMap z)) := by
  simpa only [LinearEquiv.trans_apply, tensorCongr_apply, LinearEquiv.refl_toLinearMap] using
    LinearEquiv.congr_fun (braidEquiv_hexagon_reverse 𝓡 M N P) z
end BraidEquiv
section CentralTwistSemiring
variable {H : Type*} [Semiring H]

/-- Central-unit balancing twist `H`-linear equivalence `m ↦ ν⁻¹ • m` (with inverse `m ↦ ν • m`)
induced by a central unit `ν : Hˣ`. -/
def centralTwistEquiv (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (M : Type*) [AddCommMonoid M] [Module H M] : M ≃ₗ[H] M :=
  LinearEquiv.ofLinearMap
    { toFun := fun m ↦ ((ν⁻¹ : Hˣ) : H) • m, map_add' := fun x y ↦ smul_add _ x y,
      map_smul' := fun a m ↦ by
        simp only [RingHom.id_apply, ← mul_smul, (Commute.units_inv_left (hν_cent a)).eq] }
    { toFun := fun m ↦ (ν : H) • m, map_add' := fun x y ↦ smul_add _ x y,
      map_smul' := fun a m ↦ by simp only [RingHom.id_apply, ← mul_smul, hν_cent a] }
    (by ext m; simp [← mul_smul]) (by ext m; simp [← mul_smul])

/-- Evaluation formula `centralTwistEquiv ν hν_cent M m = ν⁻¹ • m`. -/
@[simp, grind =] theorem centralTwistEquiv_apply (ν : Hˣ)
    (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H)) (M : Type*) [AddCommMonoid M] [Module H M]
    (m : M) : centralTwistEquiv ν hν_cent M m = ((ν⁻¹ : Hˣ) : H) • m := by simp [centralTwistEquiv]

/-- Inverse evaluation formula `(centralTwistEquiv ν hν_cent M).symm m = ν • m`. -/
@[simp, grind =] theorem centralTwistEquiv_symm_apply (ν : Hˣ)
    (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H)) (M : Type*) [AddCommMonoid M] [Module H M]
    (m : M) : (centralTwistEquiv ν hν_cent M).symm m = (ν : H) • m := by simp [centralTwistEquiv]
end CentralTwistSemiring
end TauCeti.BialgebraModule
namespace TauCeti
open BialgebraModule
universe u v
namespace HopfModuleCat
section RingLevel
variable {k : Type u} {H : Type v} [Ring H]

/-- Natural automorphism `θ_M(m) = ν⁻¹ • m` of `𝟭 (HopfModuleCat k H)` defined by a central unit
`ν : Hˣ`. -/
def twistNatIso (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H)) :
    𝟭 (HopfModuleCat k H) ≅ 𝟭 (HopfModuleCat k H) :=
  NatIso.ofComponents (fun M ↦ (centralTwistEquiv ν hν_cent M).toModuleIso)
    fun {_ _} f ↦ hom_ext (LinearMap.ext fun m ↦ by
      rw [Functor.id_map, hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      exact (f.hom.map_smul ((ν⁻¹ : Hˣ) : H) m).symm)

/-- Component evaluation of `(twistNatIso ν hν_cent).hom` on `HopfModuleCat k H`. -/
@[simp] theorem twistNatIso_hom_app_apply (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (M : HopfModuleCat k H) (m : M) :
    DFunLike.coe (F := ↑M →ₗ[H] ↑M) ((twistNatIso (k := k) ν hν_cent).hom.app M).hom m =
      ((ν⁻¹ : Hˣ) : H) • m := by
  change centralTwistEquiv ν hν_cent M m = _; exact centralTwistEquiv_apply ν hν_cent M m

/-- Component evaluation of `(twistNatIso ν hν_cent).inv` on `HopfModuleCat k H`. -/
@[simp] theorem twistNatIso_inv_app_apply (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (M : HopfModuleCat k H) (m : M) :
    DFunLike.coe (F := ↑M →ₗ[H] ↑M) ((twistNatIso (k := k) ν hν_cent).inv.app M).hom m =
      (ν : H) • m := by
  change (centralTwistEquiv ν hν_cent M).symm m = _
  exact centralTwistEquiv_symm_apply ν hν_cent M m
end RingLevel
section BraidedAndBalanced
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- Braided monoidal category structure on `HopfModuleCat k H` induced by `𝓡`. -/
@[expose, instance_reducible] def braidedCategory (𝓡 : Bialgebra.UniversalRMatrix k H) :
    BraidedCategory (HopfModuleCat k H) where
  braiding M N := (braidEquiv 𝓡 M N).toModuleIso
  braiding_naturality_right M {_ _} g := hom_ext (LinearMap.ext fun z ↦ by
    rw [hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, whiskerLeft_hom,
      whiskerRight_hom]
    exact braidEquiv_tensorMap 𝓡 (LinearMap.id : carrier k H M →ₗ[H] carrier k H M) g.hom z)
  braiding_naturality_left {_ _} f N := hom_ext (LinearMap.ext fun z ↦ by
    rw [hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, whiskerRight_hom,
      whiskerLeft_hom]
    exact braidEquiv_tensorMap 𝓡 f.hom (LinearMap.id : carrier k H N →ₗ[H] carrier k H N) z)
  hexagon_forward M N P := hom_ext (LinearMap.ext fun z ↦ by
    rw [hom_comp, hom_comp, hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, whiskerRight_hom, whiskerLeft_hom,
      associator_hom_hom, associator_hom_hom, associator_hom_hom]
    exact braidEquiv_hexagon_forward_apply 𝓡 M N P z)
  hexagon_reverse M N P := hom_ext (LinearMap.ext fun z ↦ by
    rw [hom_comp, hom_comp, hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, whiskerLeft_hom, whiskerRight_hom,
      associator_inv_hom, associator_inv_hom, associator_inv_hom]
    exact braidEquiv_hexagon_reverse_apply 𝓡 M N P z)

/-- Underlying `H`-linear map of `(β_ M N).hom` in `HopfModuleCat k H`. -/
theorem braidedCategory_braiding_hom_hom (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : HopfModuleCat k H) :
    let _ := braidedCategory 𝓡; (β_ M N).hom.hom = (braidEquiv 𝓡 M N).toLinearMap := rfl

/-- Underlying `H`-linear map of `(β_ M N).inv` in `HopfModuleCat k H`. -/
theorem braidedCategory_braiding_inv_hom (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : HopfModuleCat k H) :
    let _ := braidedCategory 𝓡; (β_ M N).inv.hom = (braidEquiv 𝓡 M N).symm.toLinearMap := rfl

/-- Action of `(β_ M N).hom` on underlying `k`-tensor products in `HopfModuleCat k H`. -/
@[simp] theorem tensorEquiv_braiding_hom_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : HopfModuleCat k H) (z : ↑(M ⊗ N)) :
    let _ := braidedCategory 𝓡
    tensorEquiv k H N M ((β_ M N).hom.hom z) =
      _root_.TensorProduct.comm k M N (tensorPairAction k M N 𝓡.rElem (tensorEquiv k H M N z)) :=
  (congrArg (tensorEquiv k H N M)
    (LinearMap.congr_fun (braidedCategory_braiding_hom_hom 𝓡 M N) z)).trans
    (tensorEquiv_braidEquiv_apply 𝓡 M N z)

/-- Action of `(β_ M N).inv` on underlying `k`-tensor products in `HopfModuleCat k H`. -/
@[simp] theorem tensorEquiv_braiding_inv_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : HopfModuleCat k H) (z : ↑(N ⊗ M)) :
    let _ := braidedCategory 𝓡
    tensorEquiv k H M N ((β_ M N).inv.hom z) =
      tensorPairAction k M N 𝓡.invElem (_root_.TensorProduct.comm k N M (tensorEquiv k H N M z)) :=
  (congrArg (tensorEquiv k H M N)
    (LinearMap.congr_fun (braidedCategory_braiding_inv_hom 𝓡 M N) z)).trans
    (tensorEquiv_braidEquiv_symm_apply 𝓡 M N z)

/-- On `HopfModuleCat k H`, `(β_ M N).hom ≫ (β_ N M).hom` acts as the monodromy `ℛ₂₁ * ℛ`. -/
theorem braiding_hom_comp_braiding_hom_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : HopfModuleCat k H) (z : ↑(M ⊗ N)) :
    let _ := braidedCategory 𝓡
    tensorEquiv k H M N (((β_ M N).hom ≫ (β_ N M).hom).hom z) =
      tensorPairAction k M N (𝓡.monodromyUnit : H ⊗[k] H) (tensorEquiv k H M N z) := by
  let _ := braidedCategory 𝓡
  have h1 : (((β_ M N).hom ≫ (β_ N M).hom).hom z) = braidEquiv 𝓡 N M (braidEquiv 𝓡 M N z) := by
    rw [hom_comp, LinearMap.comp_apply, braidedCategory_braiding_hom_hom,
      braidedCategory_braiding_hom_hom]; rfl
  exact (congrArg (tensorEquiv k H M N) h1).trans (tensorEquiv_braidEquiv_braidEquiv_apply 𝓡 M N z)

/-- A triangular universal $R$-matrix equips `HopfModuleCat k H` with a symmetric braiding. -/
@[instance_reducible] def symmetricCategoryOfIsTriangular (𝓡 : Bialgebra.UniversalRMatrix k H)
    (h𝓡 : 𝓡.IsTriangular) : SymmetricCategory (HopfModuleCat k H) where
  toBraidedCategory := braidedCategory 𝓡
  symmetry M N := by
    let _ := braidedCategory 𝓡
    refine hom_ext (LinearMap.ext fun z ↦ (tensorEquiv k H M N).injective ?_)
    have h1 : (𝓡.monodromyUnit : H ⊗[k] H) = 1 := by
      rwa [Bialgebra.UniversalRMatrix.coe_monodromyUnit,
        ← Bialgebra.UniversalRMatrix.isTriangular_iff_comm_rElem_mul_rElem]
    rw [braiding_hom_comp_braiding_hom_apply 𝓡 M N z, h1, map_one, one_apply_eq_self, hom_id,
      LinearMap.id_apply]

/-- Balanced category structure on `HopfModuleCat k H` induced by a central unit `ν : Hˣ`
satisfying `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν`. -/
@[instance_reducible] def balancedCategory (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : Hˣ)
    (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (hν_comul : (𝓡.monodromyUnit : H ⊗[k] H) * Coalgebra.comul (R := k) (ν : H) =
      (ν : H) ⊗ₜ[k] (ν : H)) :
    let _ := braidedCategory 𝓡; BalancedCategory (HopfModuleCat k H) :=
  let _ := braidedCategory 𝓡
  { twist := twistNatIso ν hν_cent
    twist_tensor M N := by
      refine tensor_ext fun m n ↦ (tensorEquiv k H M N).injective ?_
      have hLHS : tensorEquiv k H M N
          (((twistNatIso (k := k) ν hν_cent).hom.app (M ⊗ N)).hom (tmul k H m n)) =
          tensorPairAction k M N (Coalgebra.comul (R := k) ((ν⁻¹ : Hˣ) : H)) (m ⊗ₜ[k] n) :=
        (congrArg (tensorEquiv k H M N)
          (twistNatIso_hom_app_apply (k := k) ν hν_cent (M ⊗ N) (tmul k H m n))).trans
          (by rw [tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply])
      rw [hLHS, 𝓡.comul_inv_eq_monodromy_mul ν hν_comul, map_mul, mul_apply_eq_comp,
        tensorPairAction_tmul]
      simp only [Functor.id_obj, hom_comp, LinearMap.comp_apply, tensorHom_tmul,
        twistNatIso_hom_app_apply]
      have hRHS := braiding_hom_comp_braiding_hom_apply 𝓡 M N
        (tmul k H (((ν⁻¹ : Hˣ) : H) • m) (((ν⁻¹ : Hˣ) : H) • n))
      rw [tensorEquiv_tmul] at hRHS; exact hRHS.symm }
end BraidedAndBalanced
section SymmetricIff
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
private def regObj : HopfModuleCat k H := of H

private def regEquivH : regObj (k := k) (H := H) ≃ₗ[H] H := LinearEquiv.refl H H

private def regLinearMap : regObj (k := k) (H := H) →ₗ[k] H :=
  (regEquivH (k := k)).toLinearMap.restrictScalars k

/-- Over `k, H : Type u`, all double braidings of `braidedCategory 𝓡` on `HopfModuleCat k H` equal
the identity if and only if `𝓡` is triangular (`ℛ₂₁ * ℛ = 1`). -/
theorem braiding_comp_braiding_eq_id_iff_isTriangular (𝓡 : Bialgebra.UniversalRMatrix k H) :
    (let _ := braidedCategory 𝓡
      ∀ M N : HopfModuleCat k H, (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N)) ↔ 𝓡.IsTriangular := by
  refine ⟨fun hsymm ↦ ?_, fun h𝓡 M N ↦ (symmetricCategoryOfIsTriangular 𝓡 h𝓡).symmetry M N⟩
  let R₀ : HopfModuleCat k H := regObj (k := k) (H := H)
  let u1 : R₀ := (regEquivH (k := k)).symm 1
  let f₂ : R₀ ⊗[k] R₀ →ₗ[k] H ⊗[k] H :=
    _root_.TensorProduct.map (regLinearMap (k := k) (H := H)) (regLinearMap (k := k) (H := H))
  have hz : tensorEquiv k H R₀ R₀ ((((braidedCategory 𝓡).braiding R₀ R₀).hom ≫
        ((braidedCategory 𝓡).braiding R₀ R₀).hom).hom (tmul k H u1 u1)) =
      tensorPairAction k R₀ R₀ (𝓡.monodromyUnit : H ⊗[k] H)
        (tensorEquiv k H R₀ R₀ (tmul k H u1 u1)) :=
    braiding_hom_comp_braiding_hom_apply 𝓡 R₀ R₀ (tmul k H u1 u1)
  rw [hsymm R₀ R₀, hom_id, LinearMap.id_apply, tensorEquiv_tmul] at hz
  have hsmul (a : H) : regLinearMap (k := k) (H := H) (a • u1) = a := by
    change regEquivH (k := k) (a • (regEquivH (k := k)).symm 1) = a
    rw [(regEquivH (k := k)).map_smul, (regEquivH (k := k)).apply_symm_apply, smul_eq_mul, mul_one]
  have hact (t : H ⊗[k] H) : f₂ (tensorPairAction k R₀ R₀ t (u1 ⊗ₜ[k] u1)) = t := by
    induction t using _root_.TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]
    | tmul a b => simp [f₂, hsmul]
  have heq := congrArg f₂ hz.symm
  have hu1 : regLinearMap (k := k) (H := H) u1 = 1 := (regEquivH (k := k)).apply_symm_apply 1
  have h1 : f₂ (u1 ⊗ₜ[k] u1) = 1 := by
    change regLinearMap (k := k) (H := H) u1 ⊗ₜ[k] regLinearMap (k := k) (H := H) u1 = 1
    rw [hu1, Algebra.TensorProduct.one_def]
  rw [hact, h1] at heq
  rwa [Bialgebra.UniversalRMatrix.isTriangular_iff_comm_rElem_mul_rElem,
    ← Bialgebra.UniversalRMatrix.coe_monodromyUnit]

/-- Over `k, H : Type u`, `braidedCategory 𝓡` on `HopfModuleCat k H` extends to a
`SymmetricCategory` if and only if `𝓡` is triangular. -/
theorem symmetricCategory_iff_isTriangular (𝓡 : Bialgebra.UniversalRMatrix k H) :
    (∃ S : SymmetricCategory (HopfModuleCat k H), S.toBraidedCategory = braidedCategory 𝓡) ↔
      𝓡.IsTriangular := by
  rw [← braiding_comp_braiding_eq_id_iff_isTriangular]
  exact ⟨fun ⟨S, hS⟩ M N ↦ by let _ := S; have h := S.symmetry M N; rwa [hS] at h,
    fun h ↦ ⟨{ toBraidedCategory := braidedCategory 𝓡, symmetry := h }, rfl⟩⟩
end SymmetricIff
end HopfModuleCat
namespace FiniteHopfModuleCat
section RingTwist
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]

/-- Natural automorphism `θ_M(m) = ν⁻¹ • m` of `𝟭 (FiniteHopfModuleCat k H)` defined by a central
unit `ν : Hˣ`. -/
def twistNatIso (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H)) :
    𝟭 (FiniteHopfModuleCat k H) ≅ 𝟭 (FiniteHopfModuleCat k H) :=
  NatIso.ofComponents (fun M ↦ (centralTwistEquiv ν hν_cent M).toFiniteHopfModuleCatIso)
    fun {_ _} f ↦ hom_ext (LinearMap.ext fun m ↦ by
      simp only [Functor.id_obj, Functor.id_map, hom_hom_comp, LinearMap.comp_apply,
        LinearEquiv.toFiniteHopfModuleCatIso_hom_hom, LinearEquiv.coe_coe, centralTwistEquiv_apply]
      exact (f.hom.hom.map_smul ((ν⁻¹ : Hˣ) : H) m).symm)

/-- Component evaluation of `(twistNatIso ν hν_cent).hom` on `FiniteHopfModuleCat k H`. -/
@[simp] theorem twistNatIso_hom_app_apply (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (M : FiniteHopfModuleCat k H) (m : M) :
    DFunLike.coe (F := ↑M.obj →ₗ[H] ↑M.obj)
      ((twistNatIso (k := k) ν hν_cent).hom.app M).hom.hom m = ((ν⁻¹ : Hˣ) : H) • m := by
  simp [twistNatIso]

/-- Component evaluation of `(twistNatIso ν hν_cent).inv` on `FiniteHopfModuleCat k H`. -/
@[simp] theorem twistNatIso_inv_app_apply (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (M : FiniteHopfModuleCat k H) (m : M) :
    DFunLike.coe (F := ↑M.obj →ₗ[H] ↑M.obj)
      ((twistNatIso (k := k) ν hν_cent).inv.app M).hom.hom m = (ν : H) • m := by
  simp [twistNatIso]
end RingTwist
section BraidedAndBalanced
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- Braided monoidal category structure on `FiniteHopfModuleCat k H` as a full braided subcategory
of `HopfModuleCat k H`. -/
@[expose, instance_reducible] def braidedCategory (𝓡 : Bialgebra.UniversalRMatrix k H) :
    BraidedCategory (FiniteHopfModuleCat k H) :=
  let _ := HopfModuleCat.braidedCategory 𝓡
  ObjectProperty.fullBraidedSubcategory (HopfModuleCat.isFinite k H)

/-- With `braidedCategory 𝓡` on both categories, `toHopfModuleCat k H` is a braided functor. -/
@[instance_reducible] def toHopfModuleCatBraided (𝓡 : Bialgebra.UniversalRMatrix k H) :
    let _ := HopfModuleCat.braidedCategory 𝓡; let _ := braidedCategory 𝓡
    (toHopfModuleCat k H).Braided :=
  let _ := HopfModuleCat.braidedCategory 𝓡; let _ := braidedCategory 𝓡
  inferInstanceAs (ObjectProperty.ι (HopfModuleCat.isFinite k H)).Braided

/-- Underlying `H`-linear map of `(β_ M N).hom` in `FiniteHopfModuleCat k H`. -/
theorem braidedCategory_braiding_hom_hom (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : FiniteHopfModuleCat k H) :
    let _ := braidedCategory 𝓡; (β_ M N).hom.hom.hom = (braidEquiv 𝓡 M N).toLinearMap :=
  HopfModuleCat.braidedCategory_braiding_hom_hom 𝓡 M.obj N.obj

/-- Underlying `H`-linear map of `(β_ M N).inv` in `FiniteHopfModuleCat k H`. -/
theorem braidedCategory_braiding_inv_hom (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : FiniteHopfModuleCat k H) :
    let _ := braidedCategory 𝓡; (β_ M N).inv.hom.hom = (braidEquiv 𝓡 M N).symm.toLinearMap :=
  HopfModuleCat.braidedCategory_braiding_inv_hom 𝓡 M.obj N.obj

/-- Action of `(β_ M N).hom` on underlying `k`-tensor products in `FiniteHopfModuleCat k H`. -/
@[simp] theorem tensorEquiv_braiding_hom_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : FiniteHopfModuleCat k H) (z : ↑(M ⊗ N)) :
    let _ := braidedCategory 𝓡
    tensorEquiv k H N M ((β_ M N).hom.hom.hom z) =
      _root_.TensorProduct.comm k M N (tensorPairAction k M N 𝓡.rElem (tensorEquiv k H M N z)) :=
  HopfModuleCat.tensorEquiv_braiding_hom_apply 𝓡 M.obj N.obj z

/-- Action of `(β_ M N).inv` on underlying `k`-tensor products in `FiniteHopfModuleCat k H`. -/
@[simp] theorem tensorEquiv_braiding_inv_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : FiniteHopfModuleCat k H) (z : ↑(N ⊗ M)) :
    let _ := braidedCategory 𝓡
    tensorEquiv k H M N ((β_ M N).inv.hom.hom z) =
      tensorPairAction k M N 𝓡.invElem (_root_.TensorProduct.comm k N M (tensorEquiv k H N M z)) :=
  HopfModuleCat.tensorEquiv_braiding_inv_apply 𝓡 M.obj N.obj z

/-- On `FiniteHopfModuleCat k H`, `(β_ M N).hom ≫ (β_ N M).hom` acts as `ℛ₂₁ * ℛ`. -/
theorem braiding_hom_comp_braiding_hom_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M N : FiniteHopfModuleCat k H) (z : ↑(M ⊗ N)) :
    let _ := braidedCategory 𝓡
    tensorEquiv k H M N (((β_ M N).hom ≫ (β_ N M).hom).hom.hom z) =
      tensorPairAction k M N (𝓡.monodromyUnit : H ⊗[k] H) (tensorEquiv k H M N z) :=
  HopfModuleCat.braiding_hom_comp_braiding_hom_apply 𝓡 M.obj N.obj z

/-- A triangular universal $R$-matrix equips `FiniteHopfModuleCat k H` with a symmetric braiding. -/
@[instance_reducible] def symmetricCategoryOfIsTriangular (𝓡 : Bialgebra.UniversalRMatrix k H)
    (h𝓡 : 𝓡.IsTriangular) : SymmetricCategory (FiniteHopfModuleCat k H) :=
  let _ := toHopfModuleCatBraided 𝓡; let _ := HopfModuleCat.symmetricCategoryOfIsTriangular 𝓡 h𝓡
  @SymmetricCategory.ofFaithful _ _ _ _ _ _ (braidedCategory 𝓡) _ (toHopfModuleCat k H) _ _

/-- When `H` is finite-dimensional over `k`, all double braidings of `braidedCategory 𝓡` on
`FiniteHopfModuleCat k H` equal the identity if and only if `𝓡` is triangular (`ℛ₂₁ * ℛ = 1`). -/
theorem braiding_comp_braiding_eq_id_iff_isTriangular [Module.Finite k H]
    (𝓡 : Bialgebra.UniversalRMatrix k H) :
    (let _ := braidedCategory 𝓡
      ∀ M N : FiniteHopfModuleCat k H, (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N)) ↔
      𝓡.IsTriangular := by
  refine ⟨fun hsymm ↦ ?_, fun h𝓡 M N ↦ (symmetricCategoryOfIsTriangular 𝓡 h𝓡).symmetry M N⟩
  let M : FiniteHopfModuleCat k H := ofShrink k H H
  let e : M ≃ₗ[H] H := ofShrinkEquiv k H H
  let ek : M ≃ₗ[k] H := ofShrinkLinearEquiv k H H
  let e₂ : M ⊗[k] M ≃ₗ[k] H ⊗[k] H := _root_.TensorProduct.congr ek ek
  have hz := braiding_hom_comp_braiding_hom_apply 𝓡 M M (tmul k H (e.symm 1) (e.symm 1))
  change tensorEquiv k H M M ((((braidedCategory 𝓡).braiding M M).hom ≫
      ((braidedCategory 𝓡).braiding M M).hom).hom.hom (tmul k H (e.symm 1) (e.symm 1))) = _ at hz
  rw [hsymm M M, hom_hom_id, LinearMap.id_apply, tensorEquiv_tmul] at hz
  have hact (t : H ⊗[k] H) : e₂ (tensorPairAction k M M t (e.symm 1 ⊗ₜ[k] e.symm 1)) = t := by
    induction t using _root_.TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]
    | tmul a b =>
      simp only [tensorPairAction_tmul, e₂, _root_.TensorProduct.congr_tmul]
      have hs (x : H) : ek (x • e.symm 1) = x :=
        (ofShrinkLinearEquiv_apply k H H _).trans ((e.map_smul x (e.symm 1)).trans (by simp))
      rw [hs a, hs b]
  have heq := congrArg e₂ hz.symm
  have h1' : ek (e.symm 1) = 1 := (ofShrinkLinearEquiv_apply k H H (e.symm 1)).trans (by simp [e])
  have h1 : e₂ (e.symm 1 ⊗ₜ[k] e.symm 1) = 1 := by
    simp only [e₂, _root_.TensorProduct.congr_tmul, h1', Algebra.TensorProduct.one_def]
  rw [hact, h1] at heq
  rwa [Bialgebra.UniversalRMatrix.isTriangular_iff_comm_rElem_mul_rElem,
    ← Bialgebra.UniversalRMatrix.coe_monodromyUnit]

/-- When `H` is finite-dimensional over `k`, `braidedCategory 𝓡` on `FiniteHopfModuleCat k H`
extends to a `SymmetricCategory` if and only if `𝓡` is triangular. -/
theorem symmetricCategory_iff_isTriangular [Module.Finite k H]
    (𝓡 : Bialgebra.UniversalRMatrix k H) :
    (∃ S : SymmetricCategory (FiniteHopfModuleCat k H),
        S.toBraidedCategory = braidedCategory 𝓡) ↔ 𝓡.IsTriangular := by
  rw [← braiding_comp_braiding_eq_id_iff_isTriangular]
  exact ⟨fun ⟨S, hS⟩ M N ↦ by let _ := S; have h := S.symmetry M N; rwa [hS] at h,
    fun h ↦ ⟨{ toBraidedCategory := braidedCategory 𝓡, symmetry := h }, rfl⟩⟩

/-- Balanced category structure on `FiniteHopfModuleCat k H` induced by a central unit `ν : Hˣ`
satisfying `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν`. -/
@[expose, instance_reducible] def balancedCategory (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : Hˣ)
    (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (hν_comul : (𝓡.monodromyUnit : H ⊗[k] H) * Coalgebra.comul (R := k) (ν : H) =
      (ν : H) ⊗ₜ[k] (ν : H)) :
    let _ := braidedCategory 𝓡; BalancedCategory (FiniteHopfModuleCat k H) :=
  let _ := braidedCategory 𝓡
  { twist := twistNatIso ν hν_cent
    twist_tensor M N := by
      refine tensor_ext fun m n ↦ (tensorEquiv k H M N).injective ?_
      have hLHS : tensorEquiv k H M N
          (((twistNatIso (k := k) ν hν_cent).hom.app (M ⊗ N)).hom.hom (tmul k H m n)) =
          tensorPairAction k M N (Coalgebra.comul (R := k) ((ν⁻¹ : Hˣ) : H)) (m ⊗ₜ[k] n) :=
        (congrArg (tensorEquiv k H M N)
          (twistNatIso_hom_app_apply (k := k) ν hν_cent (M ⊗ N) (tmul k H m n))).trans
          (by rw [tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply])
      rw [hLHS, 𝓡.comul_inv_eq_monodromy_mul ν hν_comul, map_mul, mul_apply_eq_comp,
        tensorPairAction_tmul]
      simp only [Functor.id_obj, hom_hom_comp, LinearMap.comp_apply, tensorHom_tmul,
        twistNatIso_hom_app_apply]
      have hRHS := braiding_hom_comp_braiding_hom_apply 𝓡 M N
        (tmul k H (((ν⁻¹ : Hˣ) : H) • m) (((ν⁻¹ : Hˣ) : H) • n))
      rw [tensorEquiv_tmul] at hRHS; exact hRHS.symm }
end BraidedAndBalanced
end FiniteHopfModuleCat

namespace HopfModuleCat
section RibbonBalanced
variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- Balanced category structure on `HopfModuleCat k H` induced by a bundled ribbon element
`ν : 𝓡.RibbonElement`. -/
@[instance_reducible] def ribbonBalancedCategory (𝓡 : Bialgebra.UniversalRMatrix k H)
    (ν : 𝓡.RibbonElement) :
    let _ := braidedCategory 𝓡; BalancedCategory (HopfModuleCat k H) :=
  balancedCategory 𝓡 ν.ribbonUnit ν.mul_comm ν.monodromy_mul_comul_eq
end RibbonBalanced
end HopfModuleCat

namespace FiniteHopfModuleCat
section DrinfeldAndRibbon
variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- Balanced category structure on `FiniteHopfModuleCat k H` induced by a bundled ribbon element
`ν : 𝓡.RibbonElement`. -/
@[expose, instance_reducible] def ribbonBalancedCategory (𝓡 : Bialgebra.UniversalRMatrix k H)
    (ν : 𝓡.RibbonElement) :
    let _ := braidedCategory 𝓡; BalancedCategory (FiniteHopfModuleCat k H) :=
  balancedCategory 𝓡 ν.ribbonUnit ν.mul_comm ν.monodromy_mul_comul_eq

/-- Braided evaluation identity on `FiniteHopfModuleCat k H`:
`ev_M(β_{M, M*}(m ⊗ φ)) = φ(𝓡.drinfeldElem • m)`. -/
theorem evaluation_braiding_tmul (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M : FiniteHopfModuleCat k H) (m : M) (φ : (Mᘁ : FiniteHopfModuleCat k H)) :
    let _ := braidedCategory 𝓡
    (ε_ M Mᘁ).hom.hom ((β_ M Mᘁ).hom.hom.hom (tmul k H m φ)) =
      (trivialEquiv k H).symm (dualEquiv k H M φ (𝓡.drinfeldElem • m)) := by
  let _ := braidedCategory 𝓡
  rw [𝓡.drinfeldElem_def]
  have h1 := tensorEquiv_braiding_hom_apply 𝓡 M Mᘁ (tmul k H m φ)
  rw [tensorEquiv_tmul] at h1
  have h2 := congrArg (tensorEquiv k H (Mᘁ : FiniteHopfModuleCat k H) M).symm h1
  rw [LinearEquiv.symm_apply_apply] at h2
  refine (congrArg (ε_ M Mᘁ).hom.hom h2).trans ?_
  induction 𝓡.rElem using _root_.TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, add_smul, ht₁, ht₂]
  | tmul a b =>
    simp only [tensorPairAction_tmul, _root_.TensorProduct.comm_tmul, tensorEquiv_symm_tmul,
      evaluation_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    congr 1; exact (dualEquiv_smul_apply k H M b φ (a • m)).trans (by rw [mul_smul])

/-- The categorical Drinfeld isomorphism `drinfeldIso M` on `FiniteHopfModuleCat k H` coincides
with double-dual evaluation `unitEvalIso 𝓡.drinfeldUnit 𝓡.antipode_antipode_eq_conj M`. -/
theorem drinfeldIso_eq_unitEvalIso (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M : FiniteHopfModuleCat k H) :
    let _ := braidedCategory 𝓡
    drinfeldIso M = unitEvalIso 𝓡.drinfeldUnit 𝓡.antipode_antipode_eq_conj M := by
  let _ := braidedCategory 𝓡
  refine Iso.ext (rightHom_ext (X := Mᘁ) ?_)
  rw [drinfeldIso_hom_comp_evaluation]; ext m φ
  simp only [hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul, evaluation_tmul,
    dualEquiv_unitEvalIso_hom_apply, Bialgebra.UniversalRMatrix.coe_drinfeldUnit]
  exact evaluation_braiding_tmul 𝓡 M m φ

/-- Element formula for `drinfeldIso M`: `(drinfeldIso M m)(φ) = φ(𝓡.drinfeldElem • m)`. -/
theorem dualEquiv_drinfeldIso_hom_apply (𝓡 : Bialgebra.UniversalRMatrix k H)
    (M : FiniteHopfModuleCat k H) (m : M) (φ : (Mᘁ : FiniteHopfModuleCat k H)) :
    let _ := braidedCategory 𝓡
    dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) ((drinfeldIso M).hom.hom.hom m) φ =
      dualEquiv k H M φ (𝓡.drinfeldElem • m) := by
  let _ := braidedCategory 𝓡
  exact (congrArg (fun e : M ≅ ((Mᘁ : FiniteHopfModuleCat k H)ᘁ : FiniteHopfModuleCat k H) ↦
    dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) (e.hom.hom.hom m) φ)
    (drinfeldIso_eq_unitEvalIso 𝓡 M)).trans
    (dualEquiv_unitEvalIso_hom_apply 𝓡.drinfeldUnit 𝓡.antipode_antipode_eq_conj M m φ)

/-- When `S(ν) = ν`, the central-unit twist commutes with contragredient right duality:
`θ_{Mᘁ} = (θ_M)ᘁ`. -/
theorem twist_rightDual_eq (ν : Hˣ) (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (hSν : HopfAlgebra.antipode k (ν : H) = (ν : H)) (M : FiniteHopfModuleCat k H) :
    (twistNatIso (k := k) ν hν_cent).hom.app (Mᘁ : FiniteHopfModuleCat k H) =
      ((twistNatIso (k := k) ν hν_cent).hom.app M)ᘁ := by
  have hS_inv : HopfAlgebra.antipode k ((ν⁻¹ : Hˣ) : H) = ((ν⁻¹ : Hˣ) : H) :=
    (Units.mul_left_inj ν).mp <| by
      rw [← hSν, ← HopfAlgebra.antipode_mul_antidistrib, Units.mul_inv, HopfAlgebra.antipode_one,
        hSν, Units.inv_mul]
  refine hom_ext (LinearMap.ext fun (φ : (Mᘁ : FiniteHopfModuleCat k H)) ↦ ?_)
  apply (dualEquiv k H M).injective; ext m
  have hL := twistNatIso_hom_app_apply (k := k) ν hν_cent (Mᘁ) φ
  exact (congrArg (fun ψ ↦ dualEquiv k H M ψ m) hL).trans
    ((dualEquiv_smul_apply k H M ((ν⁻¹ : Hˣ) : H) φ m).trans
      ((congrArg (fun x ↦ dualEquiv k H M φ (x • m)) hS_inv).trans
        ((congrArg (dualEquiv k H M φ) (twistNatIso_hom_app_apply ν hν_cent M m).symm).trans
          (dualEquiv_rightAdjointMate_apply
            ((twistNatIso (k := k) ν hν_cent).hom.app M) φ m).symm)))

/-- Ribbon category structure on `FiniteHopfModuleCat k H` induced by a central unit `ν : Hˣ`
satisfying `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν` and `S(ν) = ν`. -/
theorem ribbonCategory (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : Hˣ)
    (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (hν_comul : (𝓡.monodromyUnit : H ⊗[k] H) * Coalgebra.comul (R := k) (ν : H) =
      (ν : H) ⊗ₜ[k] (ν : H))
    (hSν : HopfAlgebra.antipode k (ν : H) = (ν : H)) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := balancedCategory 𝓡 ν hν_cent hν_comul
    RibbonCategory (FiniteHopfModuleCat k H) :=
  let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
  let _ := balancedCategory 𝓡 ν hν_cent hν_comul
  { twist_rightDual := twist_rightDual_eq ν hν_cent hSν }

/-- Ribbon category structure on `FiniteHopfModuleCat k H` induced by any ribbon element
`ν : 𝓡.RibbonElement`. -/
theorem ribbonCategoryOfRibbonElement (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : 𝓡.RibbonElement) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := ribbonBalancedCategory 𝓡 ν
    RibbonCategory (FiniteHopfModuleCat k H) :=
  ribbonCategory 𝓡 ν.ribbonUnit ν.mul_comm ν.monodromy_mul_comul_eq ν.antipode_eq_self

/-- Spherical category structure on `FiniteHopfModuleCat k H` for the pivotal structure associated
to a central ribbon twist (`S(ν) = ν`). -/
theorem sphericalCategory (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : Hˣ)
    (hν_cent : ∀ a : H, (ν : H) * a = a * (ν : H))
    (hν_comul : (𝓡.monodromyUnit : H ⊗[k] H) * Coalgebra.comul (R := k) (ν : H) =
      (ν : H) ⊗ₜ[k] (ν : H))
    (hSν : HopfAlgebra.antipode k (ν : H) = (ν : H)) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := balancedCategory 𝓡 ν hν_cent hν_comul
    let _ := pivotalOfBalanced (FiniteHopfModuleCat k H)
    SphericalCategory (FiniteHopfModuleCat k H) :=
  let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
  let _ := balancedCategory 𝓡 ν hν_cent hν_comul
  let _ := ribbonCategory 𝓡 ν hν_cent hν_comul hSν
  sphericalCategory_pivotalOfBalanced

/-- Spherical category structure on `FiniteHopfModuleCat k H` induced by any ribbon element
`ν : 𝓡.RibbonElement`. -/
theorem sphericalCategoryOfRibbonElement (𝓡 : Bialgebra.UniversalRMatrix k H)
    (ν : 𝓡.RibbonElement) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := ribbonBalancedCategory 𝓡 ν
    let _ := pivotalOfBalanced (FiniteHopfModuleCat k H)
    SphericalCategory (FiniteHopfModuleCat k H) :=
  sphericalCategory 𝓡 ν.ribbonUnit ν.mul_comm ν.monodromy_mul_comul_eq ν.antipode_eq_self

/-- For a ribbon element `ν : 𝓡.RibbonElement`, `pivotalOfBalanced` coincides with
`pivotalCategory` of the charmed group-like pivot `ν.charmedUnit = u * ν⁻¹`. -/
theorem pivotalOfBalanced_eq_pivotalCategory (𝓡 : Bialgebra.UniversalRMatrix k H)
    (ν : 𝓡.RibbonElement) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := ribbonBalancedCategory 𝓡 ν
    pivotalOfBalanced (FiniteHopfModuleCat k H) =
      pivotalCategory ν.antipode_antipode_eq_charmedUnit_conj ν.isGroupLikeElem_charmedUnit := by
  let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
  let _ := ribbonBalancedCategory 𝓡 ν
  apply PivotalCategory.ext; ext M : 3
  have hp1 : (pivotalOfBalanced (FiniteHopfModuleCat k H)).pivotalIso.hom.app M =
      BalancedCategory.twist.hom.app M ≫ (drinfeldIso M).hom :=
    (@pivotalIso_hom_app (FiniteHopfModuleCat k H) _ _ _
      (pivotalOfBalanced (FiniteHopfModuleCat k H)) M).trans (pivotalOfBalanced_pivotalIsoApp_hom M)
  have hp2 :
      (pivotalCategory ν.antipode_antipode_eq_charmedUnit_conj
        ν.isGroupLikeElem_charmedUnit).pivotalIso.hom.app M =
      (unitEvalIso ν.charmedUnit ν.antipode_antipode_eq_charmedUnit_conj M).hom :=
    (@pivotalIso_hom_app (FiniteHopfModuleCat k H) _ _ _
      (pivotalCategory ν.antipode_antipode_eq_charmedUnit_conj
        ν.isGroupLikeElem_charmedUnit) M).trans
      (congrArg Iso.hom
        (pivotalIsoApp_pivotalCategory ν.antipode_antipode_eq_charmedUnit_conj
          ν.isGroupLikeElem_charmedUnit M))
  refine hp1.trans (Eq.trans ?_ hp2.symm)
  rw [drinfeldIso_eq_unitEvalIso 𝓡 M]
  refine hom_ext (LinearMap.ext fun (m : M) ↦ ?_)
  apply (dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H)).injective; ext φ
  have hcomp : ((BalancedCategory.twist.hom.app M ≫
      (unitEvalIso 𝓡.drinfeldUnit 𝓡.antipode_antipode_eq_conj M).hom).hom.hom m) =
      (unitEvalIso 𝓡.drinfeldUnit 𝓡.antipode_antipode_eq_conj M).hom.hom.hom
        (((ν.ribbonUnit⁻¹ : Hˣ) : H) • m) :=
    congrArg (unitEvalIso 𝓡.drinfeldUnit 𝓡.antipode_antipode_eq_conj M).hom.hom.hom
      (twistNatIso_hom_app_apply ν.ribbonUnit ν.mul_comm M m)
  refine (congrArg (fun w ↦ dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) w φ) hcomp).trans ?_
  rw [dualEquiv_unitEvalIso_hom_apply, smul_smul, Bialgebra.UniversalRMatrix.coe_drinfeldUnit,
    ← Bialgebra.UniversalRMatrix.RibbonElement.coe_charmedUnit]
  exact (dualEquiv_unitEvalIso_hom_apply ν.charmedUnit
    ν.antipode_antipode_eq_charmedUnit_conj M m φ).symm

/-- For any ribbon element `ν : 𝓡.RibbonElement`, both left and right categorical traces of any
`f : M ⟶ M` coincide and equal `tr_M(ν.charmedUnit ∘ f) • 𝟙 _`. -/
theorem leftTrace_eq_rightTrace_eq_trace_smul (𝓡 : Bialgebra.UniversalRMatrix k H)
    (ν : 𝓡.RibbonElement) {M : FiniteHopfModuleCat k H} (f : M ⟶ M) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := ribbonBalancedCategory 𝓡 ν
    let _ := pivotalOfBalanced (FiniteHopfModuleCat k H)
    leftTrace f = rightTrace f ∧ rightTrace f = LinearMap.trace k M
      (Algebra.lsmul k k M (ν.charmedUnit : H) ∘ₗ f.hom.hom.restrictScalars k) •
        𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
  let _ := ribbonBalancedCategory 𝓡 ν
  let _ := ribbonCategoryOfRibbonElement 𝓡 ν
  refine ⟨leftTrace_eq_rightTrace_pivotalOfBalanced f, ?_⟩
  exact (congrArg (fun P ↦ @rightTrace (FiniteHopfModuleCat k H) _ _ _ P M f)
    (pivotalOfBalanced_eq_pivotalCategory 𝓡 ν)).trans
    (rightTrace_eq_smul ν.antipode_antipode_eq_charmedUnit_conj ν.isGroupLikeElem_charmedUnit f)

/-- Spherical categorical trace formula `trace f = tr_M(ν.charmedUnit ∘ f) • 𝟙 _` on
`FiniteHopfModuleCat k H` for any ribbon element `ν : 𝓡.RibbonElement`. -/
theorem trace_eq_smul (𝓡 : Bialgebra.UniversalRMatrix k H) (ν : 𝓡.RibbonElement)
    {M : FiniteHopfModuleCat k H} (f : M ⟶ M) :
    let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
    let _ := ribbonBalancedCategory 𝓡 ν
    let _ := pivotalOfBalanced (FiniteHopfModuleCat k H)
    let _ := sphericalCategoryOfRibbonElement 𝓡 ν
    trace f = LinearMap.trace k M
      (Algebra.lsmul k k M (ν.charmedUnit : H) ∘ₗ f.hom.hom.restrictScalars k) •
        𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  let _ := braidedCategory 𝓡; let _ := rigidCategory 𝓡.antipode_bijective
  let _ := ribbonBalancedCategory 𝓡 ν
  let _ := pivotalOfBalanced (FiniteHopfModuleCat k H)
  let _ := sphericalCategoryOfRibbonElement 𝓡 ν
  exact (trace_eq_rightTrace f).trans (leftTrace_eq_rightTrace_eq_trace_smul 𝓡 ν f).2
end DrinfeldAndRibbon
section Witnesses
open Bialgebra
private instance instModuleFiniteKleinFourRat :
    Module.Finite ℚ (MonoidAlgebra ℚ KleinFourGroup) := by
  let _ : Fintype KleinFourGroup := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
  exact Module.Finite.of_basis (MonoidAlgebra.basis KleinFourGroup ℚ)

/-- Positive `[Nontrivial]` witness: `trivialOfCocomm ℚ (MonoidAlgebra ℚ KleinFourGroup)` induces a
symmetric braiding on `HopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)`. -/
theorem exists_symmetric_braidedCategory_hopfModuleCat_kleinFour :
    ∃ 𝓡 : UniversalRMatrix ℚ (MonoidAlgebra ℚ KleinFourGroup),
      ∃ S : SymmetricCategory (HopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)),
        S.toBraidedCategory = HopfModuleCat.braidedCategory 𝓡 :=
  ⟨UniversalRMatrix.trivialOfCocomm ℚ _,
    HopfModuleCat.symmetricCategoryOfIsTriangular _ UniversalRMatrix.isTriangular_trivialOfCocomm,
    rfl⟩

/-- Negative `[Nontrivial]` witness: `kleinFourRMatrix ℚ` induces a genuine non-symmetric braiding
on `HopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)`. -/
theorem exists_not_symmetric_braidedCategory_hopfModuleCat_kleinFour :
    ∃ 𝓡 : UniversalRMatrix ℚ (MonoidAlgebra ℚ KleinFourGroup),
      ¬ ∃ S : SymmetricCategory (HopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)),
        S.toBraidedCategory = HopfModuleCat.braidedCategory 𝓡 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨UniversalRMatrix.kleinFourRMatrix ℚ, ?_⟩
  rw [HopfModuleCat.symmetricCategory_iff_isTriangular]
  exact UniversalRMatrix.not_isTriangular_kleinFourRMatrix

/-- Positive `[Nontrivial]` witness on `FiniteHopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)`. -/
theorem exists_symmetric_braidedCategory_finiteHopfModuleCat_kleinFour :
    ∃ 𝓡 : UniversalRMatrix ℚ (MonoidAlgebra ℚ KleinFourGroup),
      ∃ S : SymmetricCategory (FiniteHopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)),
        S.toBraidedCategory = FiniteHopfModuleCat.braidedCategory 𝓡 :=
  ⟨UniversalRMatrix.trivialOfCocomm ℚ _,
    FiniteHopfModuleCat.symmetricCategoryOfIsTriangular _
      UniversalRMatrix.isTriangular_trivialOfCocomm,
    rfl⟩

/-- Negative `[Nontrivial]` witness on `FiniteHopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)`:
`kleinFourRMatrix ℚ` makes `FiniteHopfModuleCat` braided but not symmetric. -/
theorem exists_not_symmetric_braidedCategory_finiteHopfModuleCat_kleinFour :
    ∃ 𝓡 : UniversalRMatrix ℚ (MonoidAlgebra ℚ KleinFourGroup),
      ¬ ∃ S : SymmetricCategory (FiniteHopfModuleCat ℚ (MonoidAlgebra ℚ KleinFourGroup)),
        S.toBraidedCategory = FiniteHopfModuleCat.braidedCategory 𝓡 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨UniversalRMatrix.kleinFourRMatrix ℚ, ?_⟩
  rw [FiniteHopfModuleCat.symmetricCategory_iff_isTriangular]
  exact UniversalRMatrix.not_isTriangular_kleinFourRMatrix
end Witnesses
end FiniteHopfModuleCat
end TauCeti
end
