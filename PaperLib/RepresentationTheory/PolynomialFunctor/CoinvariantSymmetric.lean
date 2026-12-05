module

public import PaperLib.RepresentationTheory.Rep.CoinvariantSplitting
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

import TauCeti.LinearAlgebra.SymmetricPower.Lift

/-!
# Divided-Power Invariants, Coinvariant Symmetric Powers, and Diagonal Plethysm Actions

Every $R$-linear map $f : V \to W$ acts diagonally on $V^{\otimes \iota}$ via
$\mathrm{map}(\lambda i, f)$, commuting with $\mathfrak{S}_\iota = \mathrm{Perm}(\iota)$
(`PiTensorProduct.reindexRepresentation`). Over a commutative ring $k$, invariants define
$\Gamma^\iota_k(V) = (V^{\otimes \iota})^{\mathfrak{S}_\iota}$ and coinvariants define
$S^\iota_k(V) = (V^{\otimes \iota})_{\mathfrak{S}_\iota}$, equipped with functoriality,
degree-$\lvert\iota\rvert$ homogeneity, $\mathrm{End}_k(V)$ and $\mathrm{GL}_k(V)$ plethysm actions,
$S^\iota_k(V) \simeq_k \mathrm{Sym}^\iota_k(V)$, and Reynolds splitting $\Gamma^\iota_k(V) \simeq_k
S^\iota_k(V)$ when $\lvert\iota\rvert! \in k^\times$.

## Main declarations

* `PiTensorProduct.diagEndMonoidHom`, `PiTensorProduct.diagIntertwiningMap`: diagonal endomorphism
  monoid homomorphism and bundled $\mathfrak{S}_\iota$-intertwining map.
* `Representation.DividedPowerSubmodule`, `Representation.dividedPowerSubmoduleEquivHomogeneous`:
  $\mathfrak{S}_\iota$-invariant submodule $\Gamma^\iota_k(V)$ and bridge to `DividedPowerAlgebra`.
* `Representation.CoinvariantSymPower`, `Representation.CoinvariantSymPower.glRepresentation`:
  coinvariant symmetric power $S^\iota_k(V)$, universal API, and plethysm actions.
* `Representation.CoinvariantSymPower.equivSymmetricPower`,
  `Representation.dividedPowerEquivCoinvariantSymPower`,
  `Representation.dividedPowerEquivSymmetricPower`: symmetric-power and Reynolds equivalences.
-/

public section

open scoped TensorProduct

/-! ### Diagonal tensor operators and permutation intertwiners -/
namespace PiTensorProduct
section CommSemiring
universe u v v₁ v₂ w
variable {R : Type u} {V : Type v} {W : Type v₁} {U : Type v₂} {ι : Type w}
  [CommSemiring R] [AddCommMonoid V] [Module R V]

variable (R V ι) in
/-- Diagonal tensor-power monoid homomorphism into `Module.End R (⨂[R] _ : ι, V)`. -/
noncomputable def diagEndMonoidHom : Module.End R V →* Module.End R (⨂[R] _ : ι, V) where
  toFun f := map (fun _ : ι ↦ f)
  map_one' := map_id
  map_mul' f g := map_comp (fun _ : ι ↦ f) (fun _ : ι ↦ g)

@[simp, grind =] theorem diagEndMonoidHom_apply (f : Module.End R V) :
    diagEndMonoidHom R V ι f = map (fun _ : ι ↦ f) := (rfl)

@[grind =] theorem diagEndMonoidHom_apply_tprod (f : Module.End R V) (m : ι → V) :
    diagEndMonoidHom R V ι f (tprod R m) = tprod R fun i ↦ f (m i) := map_tprod (fun _ : ι ↦ f) m
section TwoModules
variable [AddCommMonoid W] [Module R W]

/-- Permuting tensor slots by `σ : Equiv.Perm ι` commutes with `PiTensorProduct.map (fun _ ↦ f)`. -/
theorem reindex_comp_map_const (σ : Equiv.Perm ι) (f : V →ₗ[R] W) :
    (reindex R (fun _ : ι ↦ W) σ).toLinearMap ∘ₗ map (fun _ : ι ↦ f) =
      map (fun _ : ι ↦ f) ∘ₗ (reindex R (fun _ : ι ↦ V) σ).toLinearMap :=
  (map_comp_reindex_eq (fun _ : ι ↦ f) σ).symm

/-- Pointwise commutation of `PiTensorProduct.reindex` with a constant factorwise map. -/
theorem reindex_map_const (σ : Equiv.Perm ι) (f : V →ₗ[R] W) (x : ⨂[R] _ : ι, V) :
    reindex R (fun _ : ι ↦ W) σ (map (fun _ : ι ↦ f) x) =
      map (fun _ : ι ↦ f) (reindex R (fun _ : ι ↦ V) σ x) := (map_reindex (fun _ : ι ↦ f) σ x).symm

/-- Over finite `ι`, the diagonal tensor operator is homogeneous of degree `Fintype.card ι`. -/
theorem map_const_smul [Fintype ι] (c : R) (f : V →ₗ[R] W) :
    map (fun _ : ι ↦ c • f) = c ^ Fintype.card ι • map (fun _ : ι ↦ f) := by
  ext m; simp [(tprod R).map_smul_univ]

variable (ι) in
/-- The diagonal tensor operator of `f : V →ₗ[R] W` bundled as an `Equiv.Perm ι`-intertwiner. -/
noncomputable def diagIntertwiningMap (f : V →ₗ[R] W) :
    (reindexRepresentation R V ι).IntertwiningMap (reindexRepresentation R W ι) where
  toLinearMap := map (fun _ : ι ↦ f)
  isIntertwining' σ := by
    rw [reindexRepresentation_apply, reindexRepresentation_apply]
    exact map_comp_reindex_eq (fun _ : ι ↦ f) σ

@[simp, grind =] theorem diagIntertwiningMap_toLinearMap (ι : Type w) (f : V →ₗ[R] W) :
    (diagIntertwiningMap ι f).toLinearMap = map (fun _ : ι ↦ f) := (rfl)

@[simp, grind =] theorem diagIntertwiningMap_apply (ι : Type w) (f : V →ₗ[R] W)
    (x : ⨂[R] _ : ι, V) : diagIntertwiningMap ι f x = map (fun _ : ι ↦ f) x := (rfl)

/-- Over finite `ι`, `diagIntertwiningMap` scales homogeneously of degree `Fintype.card ι`. -/
theorem diagIntertwiningMap_smul [Fintype ι] (c : R) (f : V →ₗ[R] W) :
    diagIntertwiningMap ι (c • f) = c ^ Fintype.card ι • diagIntertwiningMap ι f :=
  Representation.IntertwiningMap.ext (map_const_smul c f)
end TwoModules

/-- The diagonal intertwiner of `LinearMap.id` is the identity intertwining map. -/
@[simp, grind =] theorem diagIntertwiningMap_id (ι : Type w) :
    diagIntertwiningMap ι (LinearMap.id : V →ₗ[R] V) =
      Representation.IntertwiningMap.id (reindexRepresentation R V ι) :=
  Representation.IntertwiningMap.ext map_id

/-- Diagonal `Equiv.Perm ι`-intertwiners compose covariantly. -/
@[simp, grind =] theorem diagIntertwiningMap_comp [AddCommMonoid W] [Module R W]
    [AddCommMonoid U] [Module R U] (ι : Type w) (g : W →ₗ[R] U) (f : V →ₗ[R] W) :
    diagIntertwiningMap ι (g ∘ₗ f) = (diagIntertwiningMap ι g).comp (diagIntertwiningMap ι f) :=
  Representation.IntertwiningMap.ext (map_comp (fun _ : ι ↦ g) (fun _ : ι ↦ f))
end CommSemiring
end PiTensorProduct

/-! ### Divided-power invariants and coinvariant symmetric powers -/
namespace Representation
section DividedPower
universe u v v₁ v₂ w
variable {k : Type u} {ι : Type w} {V : Type v} {W : Type v₁} {U : Type v₂} {d : ℕ}
  [CommRing k] [AddCommGroup V] [Module k V]

variable (k ι V) in
/-- The `ι`-indexed divided-power submodule of `Equiv.Perm ι`-invariant tensors. -/
noncomputable abbrev DividedPowerSubmodule : Submodule k (⨂[k] _ : ι, V) :=
  (PiTensorProduct.reindexRepresentation k V ι).invariants

theorem dividedPowerSubmodule_def :
    DividedPowerSubmodule k ι V = (PiTensorProduct.reindexRepresentation k V ι).invariants := (rfl)

@[grind =] theorem mem_dividedPowerSubmodule_iff {v : ⨂[k] _ : ι, V} :
    v ∈ DividedPowerSubmodule k ι V ↔
      ∀ σ : Equiv.Perm ι, PiTensorProduct.reindex k (fun _ : ι ↦ V) σ v = v := by
  simp [DividedPowerSubmodule]

variable (k V d) in
/-- At `ι = Fin d`, `DividedPowerSubmodule k (Fin d) V` equals `TensorPower.symmetricTensors`. -/
theorem dividedPowerSubmodule_fin_eq_symmetricTensors :
    DividedPowerSubmodule k (Fin d) V = TensorPower.symmetricTensors k V d := by
  ext t; rw [mem_dividedPowerSubmodule_iff, TensorPower.mem_symmetricTensors]

variable (k V d) in
/-- For free `V`, Roby's symmetric-tensor isomorphism identifies the degree-`d` homogeneous
component of `DividedPowerAlgebra k V` with `DividedPowerSubmodule k (Fin d) V`. -/
noncomputable def dividedPowerSubmoduleEquivHomogeneous [Module.Free k V] :
    DividedPowerAlgebra.homogeneousSubmodule (R := k) (M := V) d ≃ₗ[k]
      DividedPowerSubmodule k (Fin d) V :=
  (DividedPowerAlgebra.symmetricTensorEquiv k V d).trans
    (LinearEquiv.ofEq _ _ (dividedPowerSubmodule_fin_eq_symmetricTensors k V d).symm)

theorem dividedPowerSubmoduleEquivHomogeneous_def [Module.Free k V] (d : ℕ) :
    dividedPowerSubmoduleEquivHomogeneous k V d =
      (DividedPowerAlgebra.symmetricTensorEquiv k V d).trans
        (LinearEquiv.ofEq _ _ (dividedPowerSubmodule_fin_eq_symmetricTensors k V d).symm) := (rfl)

@[simp, grind =] theorem coe_dividedPowerSubmoduleEquivHomogeneous_apply [Module.Free k V] (d : ℕ)
    (x : DividedPowerAlgebra.homogeneousSubmodule (R := k) (M := V) d) :
    (dividedPowerSubmoduleEquivHomogeneous k V d x : ⨂[k]^d V) =
      DividedPowerAlgebra.toTensorPower d x := by simp [dividedPowerSubmoduleEquivHomogeneous_def]
namespace DividedPowerSubmodule
section Map
variable [AddCommGroup W] [Module k W]

/-- Covariant functorial map on `DividedPowerSubmodule` induced by `f : V →ₗ[k] W`. -/
noncomputable def map (ι : Type w) (f : V →ₗ[k] W) :
    DividedPowerSubmodule k ι V →ₗ[k] DividedPowerSubmodule k ι W :=
  (PiTensorProduct.diagIntertwiningMap ι f).toLinearMap.restrict
    fun _ hv ↦ (PiTensorProduct.diagIntertwiningMap ι f).apply_mem_invariants hv

theorem map_def (ι : Type w) (f : V →ₗ[k] W) :
    map ι f = (PiTensorProduct.diagIntertwiningMap ι f).toLinearMap.restrict
      fun _ hv ↦ (PiTensorProduct.diagIntertwiningMap ι f).apply_mem_invariants hv := (rfl)

@[simp, grind =] theorem coe_map_apply (ι : Type w) (f : V →ₗ[k] W)
    (x : DividedPowerSubmodule k ι V) :
    (map ι f x : ⨂[k] _ : ι, W) = PiTensorProduct.map (fun _ : ι ↦ f) x.1 := (rfl)

/-- Over finite `ι`, `DividedPowerSubmodule.map` is homogeneous of degree `Fintype.card ι`. -/
theorem map_smul_linearMap [Fintype ι] (c : k) (f : V →ₗ[k] W) :
    map ι (c • f) = c ^ Fintype.card ι • map ι f := by ext x; simp [PiTensorProduct.map_const_smul]
end Map

/-- `DividedPowerSubmodule.map` sends `LinearMap.id` to `LinearMap.id`. -/
@[simp] theorem map_id (ι : Type w) : map ι (LinearMap.id : V →ₗ[k] V) = LinearMap.id := by
  ext x; simp

/-- `DividedPowerSubmodule.map` preserves composition of `k`-linear maps. -/
theorem map_comp [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] (ι : Type w)
    (g : W →ₗ[k] U) (f : V →ₗ[k] W) : map ι (g ∘ₗ f) = map ι g ∘ₗ map ι f := by
  ext x; simp [PiTensorProduct.map_comp]
end DividedPowerSubmodule
end DividedPower

/-! ### Universe-polymorphic coinvariant symmetric power and plethysm actions -/
section CoinvariantSymPower
universe u v v₁ v₂ w
variable {k : Type u} {ι : Type w} {V : Type v} {W : Type v₁} {U : Type v₂}
  [CommRing k] [AddCommGroup V] [Module k V]

variable (k ι V) in
/-- The universe-polymorphic `ι`-indexed coinvariant symmetric power $S^\iota_k(V)$. -/
abbrev CoinvariantSymPower : Type (max u v w) :=
  Coinvariants (PiTensorProduct.reindexRepresentation k V ι)

theorem coinvariantSymPower_def :
    CoinvariantSymPower k ι V = Coinvariants (PiTensorProduct.reindexRepresentation k V ι) := (rfl)
namespace CoinvariantSymPower
/-- The canonical coinvariant quotient projection out of `⨂[k] _ : ι, V`. -/
noncomputable def mk : (⨂[k] _ : ι, V) →ₗ[k] CoinvariantSymPower k ι V :=
  Coinvariants.mk (PiTensorProduct.reindexRepresentation k V ι)

theorem mk_def : (mk : (⨂[k] _ : ι, V) →ₗ[k] CoinvariantSymPower k ι V) =
    Coinvariants.mk (PiTensorProduct.reindexRepresentation k V ι) := (rfl)

/-- `CoinvariantSymPower.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (k := k) (ι := ι) (V := V)) :=
  Coinvariants.mk_surjective (PiTensorProduct.reindexRepresentation k V ι)

/-- Reindexing tensor factors by `σ : Equiv.Perm ι` fixes classes in `CoinvariantSymPower k ι V`. -/
@[simp, grind =] theorem mk_reindex (σ : Equiv.Perm ι) (x : ⨂[k] _ : ι, V) :
    mk (PiTensorProduct.reindex k (fun _ : ι ↦ V) σ x) = mk x := by
  simpa [mk_def, PiTensorProduct.reindexRepresentation_apply] using
    Coinvariants.mk_self_apply (PiTensorProduct.reindexRepresentation k V ι) σ x

/-- Permuting pure-tensor coordinates preserves the class under `CoinvariantSymPower.mk`. -/
@[simp] theorem mk_tprod_equiv (σ : Equiv.Perm ι) (m : ι → V) :
    mk (⨂ₜ[k] i, m (σ i)) = mk (⨂ₜ[k] i, m i) := by
  have h : (⨂ₜ[k] i, m (σ i)) =
      PiTensorProduct.reindex k (fun _ : ι ↦ V) σ.symm (⨂ₜ[k] i, m i) := by simp
  rw [h, mk_reindex]

/-- Quotient induction principle for `CoinvariantSymPower k ι V`. -/
@[elab_as_elim] theorem induction_on {motive : CoinvariantSymPower k ι V → Prop}
    (x : CoinvariantSymPower k ι V) (h : ∀ v : ⨂[k] _ : ι, V, motive (mk v)) : motive x :=
  Coinvariants.induction_on x h
section LiftAndMap
variable [AddCommGroup W] [Module k W]

/-- Universal descent out of `CoinvariantSymPower k ι V` for `Equiv.Perm ι`-invariant maps. -/
noncomputable def lift (f : (⨂[k] _ : ι, V) →ₗ[k] W)
    (hf : ∀ σ : Equiv.Perm ι, f ∘ₗ (PiTensorProduct.reindex k (fun _ : ι ↦ V) σ).toLinearMap = f) :
    CoinvariantSymPower k ι V →ₗ[k] W :=
  Coinvariants.lift (PiTensorProduct.reindexRepresentation k V ι) f fun σ ↦ by
    rw [PiTensorProduct.reindexRepresentation_apply]; exact hf σ

@[simp] theorem lift_comp_mk (f : (⨂[k] _ : ι, V) →ₗ[k] W)
    (hf : ∀ σ : Equiv.Perm ι, f ∘ₗ (PiTensorProduct.reindex k (fun _ : ι ↦ V) σ).toLinearMap = f) :
    lift f hf ∘ₗ mk = f := (rfl)

@[simp, grind =] theorem lift_mk (f : (⨂[k] _ : ι, V) →ₗ[k] W)
    (hf : ∀ σ : Equiv.Perm ι, f ∘ₗ (PiTensorProduct.reindex k (fun _ : ι ↦ V) σ).toLinearMap = f)
    (x : ⨂[k] _ : ι, V) : lift f hf (mk x) = f x := (rfl)

/-- Linear maps out of `CoinvariantSymPower k ι V` are determined on `CoinvariantSymPower.mk`. -/
@[ext high] theorem hom_ext {f g : CoinvariantSymPower k ι V →ₗ[k] W}
    (h : f ∘ₗ mk = g ∘ₗ mk) : f = g := Coinvariants.hom_ext h

/-- Linear maps out of `CoinvariantSymPower k ι V` are determined on pure tensors. -/
theorem hom_ext_tprod {f g : CoinvariantSymPower k ι V →ₗ[k] W}
    (h : ∀ m : ι → V, f (mk (⨂ₜ[k] i, m i)) = g (mk (⨂ₜ[k] i, m i))) : f = g :=
  hom_ext (PiTensorProduct.ext (MultilinearMap.ext h))

/-- Covariant functorial map $S^\iota_k(f) : S^\iota_k(V) \to S^\iota_k(W)$ on coinvariants. -/
noncomputable def map (ι : Type w) (f : V →ₗ[k] W) :
    CoinvariantSymPower k ι V →ₗ[k] CoinvariantSymPower k ι W :=
  Coinvariants.map (PiTensorProduct.reindexRepresentation k V ι)
    (PiTensorProduct.reindexRepresentation k W ι) (PiTensorProduct.diagIntertwiningMap ι f)

theorem map_def (ι : Type w) (f : V →ₗ[k] W) :
    map ι f = Coinvariants.map (PiTensorProduct.reindexRepresentation k V ι)
      (PiTensorProduct.reindexRepresentation k W ι) (PiTensorProduct.diagIntertwiningMap ι f) :=
  (rfl)

@[simp] theorem map_comp_mk (ι : Type w) (f : V →ₗ[k] W) :
    map ι f ∘ₗ mk = mk ∘ₗ PiTensorProduct.map (fun _ : ι ↦ f) := (rfl)

@[simp, grind =] theorem map_mk (ι : Type w) (f : V →ₗ[k] W) (x : ⨂[k] _ : ι, V) :
    map ι f (mk x) = mk (PiTensorProduct.map (fun _ : ι ↦ f) x) := (rfl)

/-- Over finite `ι`, `CoinvariantSymPower.map` is homogeneous of degree `Fintype.card ι`. -/
theorem map_smul_linearMap [Fintype ι] (c : k) (f : V →ₗ[k] W) :
    map ι (c • f) = c ^ Fintype.card ι • map ι f :=
  hom_ext <| LinearMap.ext fun x ↦ by simp [PiTensorProduct.map_const_smul]
end LiftAndMap

/-- `CoinvariantSymPower.map` sends `LinearMap.id` to `LinearMap.id`. -/
@[simp] theorem map_id (ι : Type w) : map ι (LinearMap.id : V →ₗ[k] V) = LinearMap.id := by
  rw [map_def, PiTensorProduct.diagIntertwiningMap_id, Coinvariants.map_id]

/-- `CoinvariantSymPower.map` preserves composition of `k`-linear maps. -/
theorem map_comp [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
    (ι : Type w) (g : W →ₗ[k] U) (f : V →ₗ[k] W) : map ι (g ∘ₗ f) = map ι g ∘ₗ map ι f := by
  rw [map_def, map_def, map_def, PiTensorProduct.diagIntertwiningMap_comp, Coinvariants.map_comp]
section Congr
variable [AddCommGroup W] [Module k W]

/-- Functorial `k`-linear equivalence $S^\iota_k(V) \simeq_k S^\iota_k(W)$ from `e : V ≃ₗ[k] W`. -/
noncomputable def congr (ι : Type w) (e : V ≃ₗ[k] W) :
    CoinvariantSymPower k ι V ≃ₗ[k] CoinvariantSymPower k ι W :=
  LinearEquiv.ofLinearMap (map ι e.toLinearMap) (map ι e.symm.toLinearMap)
    (by rw [← map_comp, e.comp_symm, map_id]) (by rw [← map_comp, e.symm_comp, map_id])

theorem congr_def (ι : Type w) (e : V ≃ₗ[k] W) :
    (congr ι e).toLinearMap = map ι e.toLinearMap := (rfl)

@[simp, grind =] theorem congr_mk (ι : Type w) (e : V ≃ₗ[k] W) (x : ⨂[k] _ : ι, V) :
    congr ι e (mk x) = mk (PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap) x) := (rfl)

@[simp, grind =] theorem congr_symm (ι : Type w) (e : V ≃ₗ[k] W) :
    (congr ι e).symm = congr ι e.symm := (rfl)
end Congr

@[simp, grind =] theorem congr_refl (ι : Type w) :
    congr ι (LinearEquiv.refl k V) = LinearEquiv.refl k (CoinvariantSymPower k ι V) :=
  LinearEquiv.toLinearMap_injective (map_id ι)

@[simp, grind =] theorem congr_trans [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
    (ι : Type w) (e₁ : V ≃ₗ[k] W) (e₂ : W ≃ₗ[k] U) :
    congr ι (e₁.trans e₂) = (congr ι e₁).trans (congr ι e₂) :=
  LinearEquiv.toLinearMap_injective (map_comp ι e₂.toLinearMap e₁.toLinearMap)
section PlethysmActions
variable (k ι V) in
/-- Multiplicative plethysm monoid homomorphism into `Module.End k (CoinvariantSymPower k ι V)`. -/
noncomputable def endMonoidHom : Module.End k V →* Module.End k (CoinvariantSymPower k ι V) where
  toFun f := map ι f
  map_one' := map_id ι
  map_mul' f g := map_comp ι f g

@[simp, grind =] theorem endMonoidHom_apply (f : Module.End k V) :
    endMonoidHom k ι V f = map ι f := (rfl)

variable (k ι V) in
/-- Induced group homomorphism $\mathrm{GL}_k(V) \to \mathrm{GL}_k(S^\iota_k(V))$ on unit groups. -/
noncomputable def glGroupHom : (Module.End k V)ˣ →* (Module.End k (CoinvariantSymPower k ι V))ˣ :=
  Units.map (endMonoidHom k ι V)

theorem glGroupHom_def : glGroupHom k ι V = Units.map (endMonoidHom k ι V) := (rfl)

@[simp, grind =] theorem coe_glGroupHom_apply (g : (Module.End k V)ˣ) :
    ((glGroupHom k ι V g : (Module.End k (CoinvariantSymPower k ι V))ˣ) :
        Module.End k (CoinvariantSymPower k ι V)) = map ι (g : Module.End k V) := (rfl)

@[simp, grind =] theorem coe_glGroupHom_inv_apply (g : (Module.End k V)ˣ) :
    (((glGroupHom k ι V g)⁻¹ : (Module.End k (CoinvariantSymPower k ι V))ˣ) :
        Module.End k (CoinvariantSymPower k ι V)) =
      map ι ((g⁻¹ : (Module.End k V)ˣ) : Module.End k V) := (rfl)

variable (k ι V) in
/-- Canonical `k`-linear representation of `(Module.End k V)ˣ` on `CoinvariantSymPower k ι V`. -/
noncomputable def glRepresentation :
    Representation k (Module.End k V)ˣ (CoinvariantSymPower k ι V) :=
  (Units.coeHom (Module.End k (CoinvariantSymPower k ι V))).comp (glGroupHom k ι V)

theorem glRepresentation_def : glRepresentation k ι V =
    (Units.coeHom (Module.End k (CoinvariantSymPower k ι V))).comp (glGroupHom k ι V) := (rfl)

@[simp, grind =] theorem glRepresentation_apply (g : (Module.End k V)ˣ) :
    glRepresentation k ι V g = map ι (g : Module.End k V) := (rfl)
end PlethysmActions
end CoinvariantSymPower
end CoinvariantSymPower

/-! ### Canonical isomorphisms between divided powers, coinvariants, and `SymmetricPower` -/
namespace CoinvariantSymPower
section EquivSymmetricPower
universe u v v₁
variable {k ι : Type u} {V : Type v} {W : Type v₁} [CommRing k] [AddCommGroup V] [Module k V]

private theorem lift_symmetricPower_tprod_comp_reindex (σ : Equiv.Perm ι) :
    PiTensorProduct.lift (SymmetricPower.tprod k (ι := ι) (M := V)) ∘ₗ
        (PiTensorProduct.reindex k (fun _ : ι ↦ V) σ).toLinearMap =
      PiTensorProduct.lift (SymmetricPower.tprod k (ι := ι) (M := V)) := by ext m; simp

private theorem domDomCongr_mk_compMultilinearMap_tprod (e : Equiv.Perm ι) :
    ((mk (k := k) (ι := ι) (V := V)).compMultilinearMap (PiTensorProduct.tprod k)).domDomCongr e =
      (mk (k := k) (ι := ι) (V := V)).compMultilinearMap (PiTensorProduct.tprod k) := by
  ext m; exact mk_tprod_equiv e m

variable (k ι V) in
/-- Canonical `k`-linear isomorphism `CoinvariantSymPower k ι V ≃ₗ[k] Sym[k] ι V`. -/
noncomputable def equivSymmetricPower : CoinvariantSymPower k ι V ≃ₗ[k] Sym[k] ι V :=
  LinearEquiv.ofLinearMap
    (lift (PiTensorProduct.lift (SymmetricPower.tprod k (ι := ι) (M := V)))
      lift_symmetricPower_tprod_comp_reindex)
    (SymmetricPower.lift
      ((mk (k := k) (ι := ι) (V := V)).compMultilinearMap (PiTensorProduct.tprod k))
      domDomCongr_mk_compMultilinearMap_tprod)
    (SymmetricPower.ext fun m ↦ by simp) (hom_ext_tprod fun m ↦ by simp)

theorem equivSymmetricPower_def (x : ⨂[k] _ : ι, V) :
    equivSymmetricPower k ι V (mk x) =
      PiTensorProduct.lift (SymmetricPower.tprod k (ι := ι) (M := V)) x := (rfl)

@[simp, grind =] theorem equivSymmetricPower_mk_tprod (m : ι → V) :
    equivSymmetricPower k ι V (mk (⨂ₜ[k] i, m i)) = ⨂ₛ[k] i, m i := by
  rw [equivSymmetricPower_def, PiTensorProduct.lift.tprod]

@[simp, grind =] theorem equivSymmetricPower_symm_tprod (m : ι → V) :
    (equivSymmetricPower k ι V).symm (⨂ₛ[k] i, m i) = mk (⨂ₜ[k] i, m i) :=
  SymmetricPower.lift_tprod _ _ m

/-- `CoinvariantSymPower.equivSymmetricPower` sends `mk x` to `SymmetricPower.mk k ι V x`. -/
theorem equivSymmetricPower_mk (x : ⨂[k] _ : ι, V) :
    equivSymmetricPower k ι V (mk x) = SymmetricPower.mk k ι V x := by
  suffices h : (equivSymmetricPower k ι V).toLinearMap ∘ₗ mk = SymmetricPower.mk k ι V from
    LinearMap.congr_fun h x
  ext m; exact equivSymmetricPower_mk_tprod m

/-- Naturality of `CoinvariantSymPower.equivSymmetricPower` with `SymmetricPower.map`. -/
theorem equivSymmetricPower_map [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (x : CoinvariantSymPower k ι V) :
    equivSymmetricPower k ι W (map ι f x) = SymmetricPower.map f (equivSymmetricPower k ι V x) := by
  suffices h : (equivSymmetricPower k ι W).toLinearMap ∘ₗ map ι f =
      SymmetricPower.map f ∘ₗ (equivSymmetricPower k ι V).toLinearMap from LinearMap.congr_fun h x
  exact hom_ext_tprod fun m ↦ by simp
end EquivSymmetricPower
section FinEquivSymmetricPower
universe v v₁
variable {k : Type} {d : ℕ} {V : Type v} {W : Type v₁} [CommRing k] [AddCommGroup V] [Module k V]

variable (k d V) in
/-- Degree-`d` specialization `CoinvariantSymPower k (Fin d) V ≃ₗ[k] Sym[k]^d V` for `k : Type`. -/
noncomputable def finEquivSymmetricPower : CoinvariantSymPower k (Fin d) V ≃ₗ[k] Sym[k]^d V :=
  equivSymmetricPower k (Fin d) V

theorem finEquivSymmetricPower_def :
    finEquivSymmetricPower k d V = equivSymmetricPower k (Fin d) V := (rfl)

@[simp, grind =] theorem finEquivSymmetricPower_mk_tprod (m : Fin d → V) :
    finEquivSymmetricPower k d V (mk (⨂ₜ[k] i, m i)) = ⨂ₛ[k] i, m i :=
  equivSymmetricPower_mk_tprod m

@[simp, grind =] theorem finEquivSymmetricPower_symm_tprod (m : Fin d → V) :
    (finEquivSymmetricPower k d V).symm (⨂ₛ[k] i, m i) = mk (⨂ₜ[k] i, m i) :=
  equivSymmetricPower_symm_tprod m

/-- Naturality of `CoinvariantSymPower.finEquivSymmetricPower` under `f : V →ₗ[k] W`. -/
theorem finEquivSymmetricPower_map [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (x : CoinvariantSymPower k (Fin d) V) :
    finEquivSymmetricPower k d W (map (Fin d) f x) =
      SymmetricPower.map f (finEquivSymmetricPower k d V x) := equivSymmetricPower_map f x
end FinEquivSymmetricPower
end CoinvariantSymPower

/-! ### Reynolds group-average splitting between divided powers and symmetric powers -/
section ReynoldsSplitting
universe u v v₁ w
variable {k : Type u} {ι : Type w} {d : ℕ} {V : Type v} {W : Type v₁}
  [CommRing k] [AddCommGroup V] [Module k V]

/-- When `ι` is finite and `(Fintype.card ι)! ∈ kˣ`, the comparison map
`DividedPowerSubmodule k ι V → CoinvariantSymPower k ι V` is a natural `k`-linear isomorphism. -/
noncomputable def dividedPowerEquivCoinvariantSymPower [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) :
    DividedPowerSubmodule k ι V ≃ₗ[k] CoinvariantSymPower k ι V := by
  classical
  exact (PiTensorProduct.reindexRepresentation k V ι).invariantsEquivCoinvariants
    (by rwa [Fintype.card_perm])

theorem dividedPowerEquivCoinvariantSymPower_def [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) :
    (dividedPowerEquivCoinvariantSymPower (V := V) h).toLinearMap =
      (PiTensorProduct.reindexRepresentation k V ι).invariantsToCoinvariants := by
  classical exact toLinearMap_invariantsEquivCoinvariants _ _

@[simp, grind =] theorem dividedPowerEquivCoinvariantSymPower_apply [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) (x : DividedPowerSubmodule k ι V) :
    dividedPowerEquivCoinvariantSymPower h x = CoinvariantSymPower.mk x.1 := by
  classical exact invariantsEquivCoinvariants_apply _ _ x

/-- Explicit Reynolds group-average inverse formula for `dividedPowerEquivCoinvariantSymPower`. -/
@[simp, grind =] theorem coe_dividedPowerEquivCoinvariantSymPower_symm_mk [Fintype ι]
    [DecidableEq ι] (h : IsUnit ((Fintype.card ι).factorial : k)) (x : ⨂[k] _ : ι, V) :
    ((dividedPowerEquivCoinvariantSymPower h).symm (CoinvariantSymPower.mk x) : ⨂[k] _ : ι, V) =
      (h.unit⁻¹ : kˣ) • ∑ σ : Equiv.Perm ι, (PiTensorProduct.reindexRepresentation k V ι σ) x := by
  classical
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim _ _
  have hG : IsUnit (Fintype.card (Equiv.Perm ι) : k) := by rwa [Fintype.card_perm]
  have hunit : hG.unit = h.unit := Units.ext (by simp [Fintype.card_perm])
  change (((((PiTensorProduct.reindexRepresentation k V ι).invariantsEquivCoinvariants hG).symm
    (Coinvariants.mk _ x)) : DividedPowerSubmodule k ι V) : ⨂[k] _ : ι, V) = _
  rw [invariantsEquivCoinvariants_symm_mk, SetLike.val_smul, coe_normInvariants_apply,
    Representation.norm, LinearMap.sum_apply, hunit, Units.smul_def]

/-- Naturality of `dividedPowerEquivCoinvariantSymPower` under `f : V →ₗ[k] W`. -/
theorem map_dividedPowerEquivCoinvariantSymPower [AddCommGroup W] [Module k W] [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) (f : V →ₗ[k] W)
    (x : DividedPowerSubmodule k ι V) :
    CoinvariantSymPower.map ι f (dividedPowerEquivCoinvariantSymPower h x) =
      dividedPowerEquivCoinvariantSymPower h (DividedPowerSubmodule.map ι f x) := by
  classical
  exact LinearMap.congr_fun (coinvariantsMap_comp_invariantsEquivCoinvariants
    (by rwa [Fintype.card_perm]) (PiTensorProduct.diagIntertwiningMap ι f)) x

/-- Degree-`d` specialization of `dividedPowerEquivCoinvariantSymPower` when `d! ∈ kˣ`. -/
noncomputable def finDividedPowerEquivCoinvariantSymPower (h : IsUnit (d.factorial : k)) :
    DividedPowerSubmodule k (Fin d) V ≃ₗ[k] CoinvariantSymPower k (Fin d) V :=
  dividedPowerEquivCoinvariantSymPower (by rwa [Fintype.card_fin])

theorem finDividedPowerEquivCoinvariantSymPower_def (h : IsUnit (d.factorial : k)) :
    finDividedPowerEquivCoinvariantSymPower (V := V) h =
      dividedPowerEquivCoinvariantSymPower (by rwa [Fintype.card_fin]) := (rfl)

@[simp, grind =] theorem finDividedPowerEquivCoinvariantSymPower_apply
    (h : IsUnit (d.factorial : k)) (x : DividedPowerSubmodule k (Fin d) V) :
    finDividedPowerEquivCoinvariantSymPower h x = CoinvariantSymPower.mk x.1 :=
  dividedPowerEquivCoinvariantSymPower_apply _ x

@[simp, grind =] theorem coe_finDividedPowerEquivCoinvariantSymPower_symm_mk
    (h : IsUnit (d.factorial : k)) (x : ⨂[k]^d V) :
    ((finDividedPowerEquivCoinvariantSymPower h).symm (CoinvariantSymPower.mk x) : ⨂[k]^d V) =
      (h.unit⁻¹ : kˣ) •
        ∑ σ : Equiv.Perm (Fin d), (PiTensorProduct.reindexRepresentation k V (Fin d) σ) x := by
  have hd : IsUnit ((Fintype.card (Fin d)).factorial : k) := by rwa [Fintype.card_fin]
  have hunit : hd.unit = h.unit := Units.ext (by simp [Fintype.card_fin])
  rw [finDividedPowerEquivCoinvariantSymPower_def,
    coe_dividedPowerEquivCoinvariantSymPower_symm_mk, hunit]
section OfInvertible
variable [Invertible (d.factorial : k)]

variable (k d V) in
/-- Degree-`d` Reynolds splitting for `[Invertible (d.factorial : k)]`. -/
noncomputable def finDividedPowerEquivCoinvariantSymPowerOfInvertible :
    DividedPowerSubmodule k (Fin d) V ≃ₗ[k] CoinvariantSymPower k (Fin d) V :=
  finDividedPowerEquivCoinvariantSymPower (isUnit_of_invertible (d.factorial : k))

theorem finDividedPowerEquivCoinvariantSymPowerOfInvertible_def :
    finDividedPowerEquivCoinvariantSymPowerOfInvertible k d V =
      finDividedPowerEquivCoinvariantSymPower (isUnit_of_invertible (d.factorial : k)) := (rfl)

@[simp, grind =] theorem finDividedPowerEquivCoinvariantSymPowerOfInvertible_apply
    (x : DividedPowerSubmodule k (Fin d) V) :
    finDividedPowerEquivCoinvariantSymPowerOfInvertible k d V x = CoinvariantSymPower.mk x.1 :=
  finDividedPowerEquivCoinvariantSymPower_apply _ x

@[simp, grind =] theorem coe_finDividedPowerEquivCoinvariantSymPowerOfInvertible_symm_mk
    (x : ⨂[k]^d V) :
    ((finDividedPowerEquivCoinvariantSymPowerOfInvertible k d V).symm
        (CoinvariantSymPower.mk x) : ⨂[k]^d V) =
      ⅟(d.factorial : k) •
        ∑ σ : Equiv.Perm (Fin d), (PiTensorProduct.reindexRepresentation k V (Fin d) σ) x := by
  let h : IsUnit (d.factorial : k) := isUnit_of_invertible (d.factorial : k)
  have hinv : ((h.unit⁻¹ : kˣ) : k) = ⅟(d.factorial : k) := by
    have h1 : (((h.unit⁻¹ : kˣ) : k) * (d.factorial : k)) * ⅟(d.factorial : k) =
        ((h.unit⁻¹ : kˣ) : k) := by rw [mul_assoc, mul_invOf_self, mul_one]
    rw [← h1, h.val_inv_mul, one_mul]
  rw [finDividedPowerEquivCoinvariantSymPowerOfInvertible_def,
    coe_finDividedPowerEquivCoinvariantSymPower_symm_mk, Units.smul_def, hinv]
end OfInvertible
end ReynoldsSplitting
section DividedPowerEquivSymmetricPower
universe u v v₁
variable {k ι : Type u} {V : Type v} {W : Type v₁} [CommRing k] [AddCommGroup V] [Module k V]

/-- Composite `k`-linear isomorphism $\Gamma^\iota_k(V) \simeq_k \mathrm{Sym}^\iota_k(V)$ when `ι`
is finite and `(Fintype.card ι)! ∈ kˣ`. -/
noncomputable def dividedPowerEquivSymmetricPower [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) :
    DividedPowerSubmodule k ι V ≃ₗ[k] Sym[k] ι V :=
  (dividedPowerEquivCoinvariantSymPower h).trans (CoinvariantSymPower.equivSymmetricPower k ι V)

theorem dividedPowerEquivSymmetricPower_def [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) :
    dividedPowerEquivSymmetricPower (V := V) h = (dividedPowerEquivCoinvariantSymPower h).trans
      (CoinvariantSymPower.equivSymmetricPower k ι V) := (rfl)

@[simp, grind =] theorem dividedPowerEquivSymmetricPower_apply [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) (x : DividedPowerSubmodule k ι V) :
    dividedPowerEquivSymmetricPower h x = SymmetricPower.mk k ι V x.1 := by
  rw [dividedPowerEquivSymmetricPower_def, LinearEquiv.trans_apply,
    dividedPowerEquivCoinvariantSymPower_apply, CoinvariantSymPower.equivSymmetricPower_mk]

@[simp, grind =] theorem coe_dividedPowerEquivSymmetricPower_symm_tprod [Fintype ι] [DecidableEq ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) (m : ι → V) :
    ((dividedPowerEquivSymmetricPower h).symm (⨂ₛ[k] i, m i) : ⨂[k] _ : ι, V) =
      (h.unit⁻¹ : kˣ) • ∑ σ : Equiv.Perm ι,
        (PiTensorProduct.reindexRepresentation k V ι σ) (⨂ₜ[k] i, m i) := by
  rw [dividedPowerEquivSymmetricPower_def, LinearEquiv.symm_trans_apply,
    CoinvariantSymPower.equivSymmetricPower_symm_tprod,
    coe_dividedPowerEquivCoinvariantSymPower_symm_mk]

/-- Naturality of `dividedPowerEquivSymmetricPower` under `f : V →ₗ[k] W`. -/
theorem dividedPowerEquivSymmetricPower_map [AddCommGroup W] [Module k W] [Fintype ι]
    (h : IsUnit ((Fintype.card ι).factorial : k)) (f : V →ₗ[k] W)
    (x : DividedPowerSubmodule k ι V) :
    dividedPowerEquivSymmetricPower h (DividedPowerSubmodule.map ι f x) =
      SymmetricPower.map f (dividedPowerEquivSymmetricPower h x) := by
  rw [dividedPowerEquivSymmetricPower_def, LinearEquiv.trans_apply,
    ← map_dividedPowerEquivCoinvariantSymPower, CoinvariantSymPower.equivSymmetricPower_map,
    ← LinearEquiv.trans_apply, ← dividedPowerEquivSymmetricPower_def]
end DividedPowerEquivSymmetricPower
section FinDividedPowerEquivSymmetricPower
universe v v₁
variable {k : Type} {V : Type v} {W : Type v₁} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]

/-- Degree-`d` isomorphism `DividedPowerSubmodule k (Fin d) V ≃ₗ[k] Sym[k]^d V` when `d! ∈ kˣ`. -/
noncomputable def finDividedPowerEquivSymmetricPower (h : IsUnit (d.factorial : k)) :
    DividedPowerSubmodule k (Fin d) V ≃ₗ[k] Sym[k]^d V :=
  dividedPowerEquivSymmetricPower (by rwa [Fintype.card_fin])

theorem finDividedPowerEquivSymmetricPower_def (h : IsUnit (d.factorial : k)) :
    finDividedPowerEquivSymmetricPower (V := V) h =
      dividedPowerEquivSymmetricPower (by rwa [Fintype.card_fin]) := (rfl)

@[simp, grind =] theorem finDividedPowerEquivSymmetricPower_apply (h : IsUnit (d.factorial : k))
    (x : DividedPowerSubmodule k (Fin d) V) :
    finDividedPowerEquivSymmetricPower h x = SymmetricPower.mk k (Fin d) V x.1 :=
  dividedPowerEquivSymmetricPower_apply _ x

@[simp, grind =] theorem coe_finDividedPowerEquivSymmetricPower_symm_tprod
    (h : IsUnit (d.factorial : k)) (m : Fin d → V) :
    ((finDividedPowerEquivSymmetricPower h).symm (⨂ₛ[k] i, m i) : ⨂[k]^d V) =
      (h.unit⁻¹ : kˣ) • ∑ σ : Equiv.Perm (Fin d),
        (PiTensorProduct.reindexRepresentation k V (Fin d) σ) (⨂ₜ[k] i, m i) := by
  have hd : IsUnit ((Fintype.card (Fin d)).factorial : k) := by rwa [Fintype.card_fin]
  have hunit : hd.unit = h.unit := Units.ext (by simp [Fintype.card_fin])
  rw [finDividedPowerEquivSymmetricPower_def, coe_dividedPowerEquivSymmetricPower_symm_tprod, hunit]

/-- Naturality of `finDividedPowerEquivSymmetricPower` under `f : V →ₗ[k] W`. -/
theorem finDividedPowerEquivSymmetricPower_map [AddCommGroup W] [Module k W]
    (h : IsUnit (d.factorial : k)) (f : V →ₗ[k] W) (x : DividedPowerSubmodule k (Fin d) V) :
    finDividedPowerEquivSymmetricPower h (DividedPowerSubmodule.map (Fin d) f x) =
      SymmetricPower.map f (finDividedPowerEquivSymmetricPower h x) :=
  dividedPowerEquivSymmetricPower_map (by rwa [Fintype.card_fin]) f x
end FinDividedPowerEquivSymmetricPower
end Representation
