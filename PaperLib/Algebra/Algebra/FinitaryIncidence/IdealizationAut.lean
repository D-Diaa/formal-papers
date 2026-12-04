module

public import PaperLib.Algebra.Algebra.FinitaryIncidence.Automorphism
public import PaperLib.Algebra.Algebra.FinitaryIncidence.Derivation

/-!
# Idealization Automorphism and Anti-Automorphism Decompositions

Let $(X, \le)$ and $(Y, \le)$ be partially ordered sets and let $K$ be a field. Following
Dugas--Wagner and Fornaroli--Khripchenko--Santulo, this file establishes the canonical three-factor
decompositions for $K$-algebra isomorphisms, automorphisms, anti-isomorphisms, and
anti-automorphisms of the Nagata square-zero idealization
$D(X, K) = FI(X, K) \oplus I(X, K)$ (`TrivSqZeroExt (FinitaryIncidenceAlgebra K X)
(IncidenceAlgebra K X)`):

1. **Base functoriality and involution descent**: over any reduced commutative ring $R$,
   `idealizationBaseAlgEquiv` respects identities, composition, derivation automorphisms, and
   central fiber scalings, while `idealizationBaseAntiAlgEquiv` carries algebra involutions of
   $D(X, R)$ to algebra involutions of $FI(X, R)$ (`isInvolution_idealizationBaseAntiAlgEquiv`).
2. **Dugas--Wagner idealization automorphism decomposition**: over any field $K$, every $K$-algebra
   isomorphism $\Psi : D(X, K) \simeq_K D(Y, K)$ (and in particular every automorphism
   $\Phi : D(X, K) \simeq_K D(X, K)$) factors uniquely as
   $\widetilde{\eta} \circ \widetilde{z} \circ \widetilde{D}$
   (`eq_derivationAut_trans_scaleUnitAut_trans_liftAut`, `exists_idealizationAut_decomposition`,
   `idealizationAut_decomposition_unique`), where $\eta$ is `idealizationBaseAlgEquiv`, $z$ is a
   central unit of $FI(X, K)$, and $D \in \mathrm{Der}_K(FI(X, K), I(X, K))$. When $X$ is connected
   (`[Order.IsConnected X]`), $z$ reduces to a ground scalar $k \in K^\times$
   (`exists_idealizationAut_decomposition_connected`).
3. **All-comparable rigid poset specialization**: when $X$ has an element comparable to every vertex
   and $\mathrm{Aut}(X) = \{\mathrm{id}_X\}$, every $K$-algebra automorphism of $FI(X, K)$ is inner
   (`isInner_of_exists_comparable_of_rigid`, `innerSubgroup_eq_top_of_exists_comparable_of_rigid`),
   and every $K$-algebra automorphism of $D(X, K)$ factors both as
   $\widetilde{k\delta} \circ \Psi_u$ and as $\Psi_{u'} \circ \widetilde{k\delta}$
   (`exists_conj_trans_scaleScalarAut_of_exists_comparable_of_rigid`).
4. **Dual idealization anti-isomorphism and anti-automorphism decompositions**: every $K$-algebra
   anti-isomorphism $\Phi : D(X, K) \simeq_K D(Y, K)^{\mathrm{op}}$ (and every anti-automorphism on
   $D(X, K)$) factors uniquely as $\widetilde{\rho} \circ \widetilde{z} \circ \widetilde{D}$
   (`eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut`,
   `exists_idealizationAntiAut_decomposition`, `idealizationAntiAut_decomposition_unique`),
   specializing to a scalar $k \in K^\times$ when $X$ is connected
   (`exists_idealizationAntiAut_decomposition_connected`).

## Main declarations

- Base functoriality and involution descent:
  `FinitaryIncidenceAlgebra.idealizationBaseAlgEquiv_trans`,
  `FinitaryIncidenceAlgebra.isInvolution_idealizationBaseAntiAlgEquiv`.
- Idealization isomorphism and automorphism decomposition:
  `FinitaryIncidenceAlgebra.idealizationScaleUnit`,
  `FinitaryIncidenceAlgebra.idealizationDerivation`,
  `FinitaryIncidenceAlgebra.eq_derivationAut_trans_scaleUnitAut_trans_liftAut`,
  `FinitaryIncidenceAlgebra.exists_idealizationAut_decomposition`,
  `FinitaryIncidenceAlgebra.idealizationAut_decomposition_unique`,
  `FinitaryIncidenceAlgebra.exists_idealizationAut_decomposition_connected`.
- All-comparable rigid poset specialization:
  `FinitaryIncidenceAlgebra.isInner_of_exists_comparable_of_rigid`,
  `FinitaryIncidenceAlgebra.innerSubgroup_eq_top_of_exists_comparable_of_rigid`,
  `FinitaryIncidenceAlgebra.exists_conj_trans_scaleScalarAut_of_exists_comparable_of_rigid`.
- Dual anti-isomorphism and anti-automorphism decomposition:
  `FinitaryIncidenceAlgebra.idealizationAntiScaleUnit`,
  `FinitaryIncidenceAlgebra.idealizationAntiDerivation`,
  `FinitaryIncidenceAlgebra.eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut`,
  `FinitaryIncidenceAlgebra.exists_idealizationAntiAut_decomposition`,
  `FinitaryIncidenceAlgebra.idealizationAntiAut_decomposition_unique`,
  `FinitaryIncidenceAlgebra.exists_idealizationAntiAut_decomposition_connected`.
- Non-locally-finite rigid intended-domain witness:
  `FinitaryIncidenceAlgebra.exists_nonLocallyFinite_rigid_idealizationAut_witness`.
-/

public section

open Function Set

namespace PaperLib

namespace FinitaryIncidenceAlgebra

/-! ### 1. Base Functoriality and Involution Descent -/

section ReducedCommRing
variable {R X Y Z : Type*} [CommRing R] [IsReduced R] [PartialOrder X] [PartialOrder Y]
  [PartialOrder Z]

@[simp] theorem idealizationBaseAlgEquiv_refl :
    idealizationBaseAlgEquiv
      (AlgEquiv.refl :
        TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
          TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) =
      AlgEquiv.refl := by
  ext f; simp

/-- `idealizationBaseAlgEquiv` is covariant under composition of `R`-algebra isomorphisms. -/
theorem idealizationBaseAlgEquiv_trans
    (Ψ₁ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
      TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y))
    (Ψ₂ : TrivSqZeroExt (FinitaryIncidenceAlgebra R Y) (IncidenceAlgebra R Y) ≃ₐ[R]
      TrivSqZeroExt (FinitaryIncidenceAlgebra R Z) (IncidenceAlgebra R Z)) :
    idealizationBaseAlgEquiv (Ψ₁.trans Ψ₂) =
      (idealizationBaseAlgEquiv Ψ₁).trans (idealizationBaseAlgEquiv Ψ₂) := by
  refine AlgEquiv.ext fun f ↦ ?_
  rw [idealizationBaseAlgEquiv_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    idealizationBaseAlgEquiv_apply, idealizationBaseAlgEquiv_apply]
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (Ψ₁ (TrivSqZeroExt.inl f))]
  rw [map_add, TrivSqZeroExt.fst_add, fst_map_inr_eq_zero Ψ₂, add_zero]

@[simp] theorem idealizationBaseAlgEquiv_derivationAut
    (D : TauCeti.BimoduleDerivation R (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X)) :
    idealizationBaseAlgEquiv (TrivSqZeroExt.derivationAut D) = AlgEquiv.refl := by
  ext f; simp

@[simp] theorem idealizationBaseAlgEquiv_scaleUnitAut
    (z : (FinitaryIncidenceAlgebra R X)ˣ)
    (hz_comm : ∀ m : IncidenceAlgebra R X,
      (z : FinitaryIncidenceAlgebra R X) • m =
        MulOpposite.op (z : FinitaryIncidenceAlgebra R X) • m) :
    idealizationBaseAlgEquiv (TrivSqZeroExt.scaleUnitAut (K := R) z hz_comm) = AlgEquiv.refl := by
  ext f; simp

@[simp] theorem idealizationBaseAlgEquiv_scaleScalarAut (k : Rˣ) :
    idealizationBaseAlgEquiv
      (TrivSqZeroExt.scaleScalarAut (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) k) =
      AlgEquiv.refl := by
  ext f; simp

/-- Every involutive `R`-algebra anti-automorphism `Φ` of `D(X, R)` over a reduced commutative ring
`R` descends to an involutive `R`-algebra anti-automorphism `idealizationBaseAntiAlgEquiv Φ` of
`FI(X, R)`. -/
theorem isInvolution_idealizationBaseAntiAlgEquiv
    {Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X) ≃ₐ[R]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra R X))ᵐᵒᵖ}
    (hΦ : AlgEquiv.IsInvolution Φ) :
    AlgEquiv.IsInvolution (idealizationBaseAntiAlgEquiv Φ) := by
  rw [AlgEquiv.isInvolution_iff]; intro f
  have h := congrArg TrivSqZeroExt.fst (hΦ.apply_apply (TrivSqZeroExt.inl f))
  have hsplit : (Φ (TrivSqZeroExt.inl f)).unop =
      TrivSqZeroExt.inl (Φ (TrivSqZeroExt.inl f)).unop.fst +
        TrivSqZeroExt.inr (Φ (TrivSqZeroExt.inl f)).unop.snd :=
    (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
  rw [unop_idealizationBaseAntiAlgEquiv_apply, unop_idealizationBaseAntiAlgEquiv_apply]
  rwa [hsplit, map_add, MulOpposite.unop_add, TrivSqZeroExt.fst_add,
    fst_unop_map_inr_eq_zero Φ, add_zero] at h

end ReducedCommRing

/-! ### 2. Dugas--Wagner Idealization Automorphism Decomposition
(`\label{thm:alg-fi-idealization-aut-decomp}`(c)) -/

section IsoDecomposition
variable {K X Y : Type*} [Field K] [PartialOrder X] [PartialOrder Y]

@[simp] theorem idealizationBaseAlgEquiv_liftAut
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) :
    idealizationBaseAlgEquiv (liftAut η) = η := by
  ext f; simp

@[simp] theorem idealizationBaseAntiAlgEquiv_liftAntiAut
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) :
    idealizationBaseAntiAlgEquiv (liftAntiAut ρ) = ρ :=
  AlgEquiv.ext fun f ↦ MulOpposite.unop_injective (by simp)

section GivenIso
variable (Ψ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
  TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))

private noncomputable def isoResidualLinearEquiv :
    IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X :=
  (TrivSqZeroExt.sndLinearEquiv Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ)).trans
    (extendBimoduleEquiv (idealizationBaseAlgEquiv Ψ)).symm

private theorem isSemilinear_isoResidualLinearEquiv :
    Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X))
      (isoResidualLinearEquiv Ψ).toAddMonoidHom := by
  have hcomp := (isSemilinear_extendBimoduleEquiv (idealizationBaseAlgEquiv Ψ)).symm_alg.comp
    (TrivSqZeroExt.isSemilinear_sndLinearEquiv Ψ (fst_map_inr_eq_zero Ψ)
      (fst_symm_map_inr_eq_zero Ψ))
  have hid : (idealizationBaseAlgEquiv Ψ).symm.toRingHom.comp
      (TrivSqZeroExt.fstAlgEquiv Ψ (fst_map_inr_eq_zero Ψ)
        (fst_symm_map_inr_eq_zero Ψ)).toRingHom =
      RingHom.id (FinitaryIncidenceAlgebra K X) := by
    rw [← idealizationBaseAlgEquiv_def]
    exact RingHom.ext fun f ↦ (idealizationBaseAlgEquiv Ψ).symm_apply_apply f
  rwa [hid] at hcomp

/-- Canonical central unit $z \in U(Z(FI(X, K)))$ extracted from the fiber action of a $K$-algebra
isomorphism $\Psi : D(X, K) \simeq_K D(Y, K)$ relative to `extendBimoduleEquiv`. -/
noncomputable def idealizationScaleUnit : (FinitaryIncidenceAlgebra K X)ˣ :=
  bimoduleAutUnit (isoResidualLinearEquiv Ψ) (isSemilinear_isoResidualLinearEquiv Ψ)

@[simp, grind =] theorem val_idealizationScaleUnit_apply_self (x : X) :
    (idealizationScaleUnit Ψ : FinitaryIncidenceAlgebra K X) x x =
      (extendBimoduleEquiv (idealizationBaseAlgEquiv Ψ)).symm
        (Ψ (TrivSqZeroExt.inr (IncidenceAlgebra.delta K X))).snd x x := by
  rw [idealizationScaleUnit, val_bimoduleAutUnit_apply_self]
  simp [isoResidualLinearEquiv]

/-- `idealizationScaleUnit Ψ` lies in `Subalgebra.center K (FinitaryIncidenceAlgebra K X)`. -/
theorem idealizationScaleUnit_mem_center :
    (idealizationScaleUnit Ψ : FinitaryIncidenceAlgebra K X) ∈
      Subalgebra.center K (FinitaryIncidenceAlgebra K X) :=
  bimoduleAutUnit_mem_center (isoResidualLinearEquiv Ψ) (isSemilinear_isoResidualLinearEquiv Ψ)

/-- Left and right convolution actions of `idealizationScaleUnit Ψ` on `IncidenceAlgebra K X`
coincide. -/
theorem idealizationScaleUnit_smul_eq_op_smul (m : IncidenceAlgebra K X) :
    (idealizationScaleUnit Ψ : FinitaryIncidenceAlgebra K X) • m =
      MulOpposite.op (idealizationScaleUnit Ψ : FinitaryIncidenceAlgebra K X) • m :=
  bimoduleAutUnit_smul_eq_op_smul (isoResidualLinearEquiv Ψ)
    (isSemilinear_isoResidualLinearEquiv Ψ) m

/-- Canonical $K$-bimodule derivation $D \in \mathrm{Der}_K(FI(X, K), I(X, K))$ extracted from a
$K$-algebra isomorphism $\Psi : D(X, K) \simeq_K D(Y, K)$. -/
noncomputable def idealizationDerivation :
    TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) :=
  TrivSqZeroExt.sndDerivation Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ)

theorem idealizationDerivation_def :
    idealizationDerivation Ψ =
      TrivSqZeroExt.sndDerivation Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ) := (rfl)

/-- **Canonical three-factor decomposition for $K$-algebra isomorphisms
$D(X, K) \simeq_K D(Y, K)$**: every $\Psi$ factors as `derivationAut (idealizationDerivation Ψ)`
followed by `scaleUnitAut (idealizationScaleUnit Ψ)` followed by
`liftAut (idealizationBaseAlgEquiv Ψ)`. -/
theorem eq_derivationAut_trans_scaleUnitAut_trans_liftAut :
    Ψ = (TrivSqZeroExt.derivationAut (idealizationDerivation Ψ)).trans
      ((TrivSqZeroExt.scaleUnitAut (idealizationScaleUnit Ψ)
        (idealizationScaleUnit_smul_eq_op_smul Ψ)).trans
        (liftAut (idealizationBaseAlgEquiv Ψ))) := by
  have hblock := TrivSqZeroExt.eq_derivationAut_trans_algEquivOfSemilinear Ψ
    (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ)
  have hfib : TrivSqZeroExt.algEquivOfSemilinear
      (TrivSqZeroExt.fstAlgEquiv Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ))
      (TrivSqZeroExt.sndLinearEquiv Ψ (fst_map_inr_eq_zero Ψ) (fst_symm_map_inr_eq_zero Ψ))
      (TrivSqZeroExt.isSemilinear_sndLinearEquiv Ψ (fst_map_inr_eq_zero Ψ)
        (fst_symm_map_inr_eq_zero Ψ)) =
      (TrivSqZeroExt.scaleUnitAut (idealizationScaleUnit Ψ)
        (idealizationScaleUnit_smul_eq_op_smul Ψ)).trans
        (liftAut (idealizationBaseAlgEquiv Ψ)) := by
    ext x
    · simp [idealizationBaseAlgEquiv_def]
    · simp only [TrivSqZeroExt.snd_algEquivOfSemilinear, AlgEquiv.trans_apply, snd_liftAut,
        TrivSqZeroExt.snd_scaleUnitAut]
      have hact := apply_eq_bimoduleAutUnit_smul (isoResidualLinearEquiv Ψ)
        (isSemilinear_isoResidualLinearEquiv Ψ) x.snd
      change (extendBimoduleEquiv (idealizationBaseAlgEquiv Ψ)).symm
        (TrivSqZeroExt.sndLinearEquiv Ψ _ _ x.snd) =
          (idealizationScaleUnit Ψ : FinitaryIncidenceAlgebra K X) • x.snd at hact
      rw [← hact, LinearEquiv.apply_symm_apply]
  exact hblock.trans (congrArg (AlgEquiv.trans _) hfib)

/-- **Uniqueness of the three-factor decomposition**: if $\Psi$ is written as
`(derivationAut D).trans ((scaleUnitAut z hz_comm).trans (liftAut η))`, then
$\eta$, $z$, and $D$ coincide with `idealizationBaseAlgEquiv Ψ`, `idealizationScaleUnit Ψ`, and
`idealizationDerivation Ψ`. -/
theorem idealizationAut_decomposition_unique
    {η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y}
    {z : (FinitaryIncidenceAlgebra K X)ˣ}
    {hz_comm : ∀ m : IncidenceAlgebra K X,
      (z : FinitaryIncidenceAlgebra K X) • m =
        MulOpposite.op (z : FinitaryIncidenceAlgebra K X) • m}
    {D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)}
    (hΨ : Ψ = (TrivSqZeroExt.derivationAut D).trans
      ((TrivSqZeroExt.scaleUnitAut z hz_comm).trans (liftAut η))) :
    η = idealizationBaseAlgEquiv Ψ ∧ z = idealizationScaleUnit Ψ ∧
      D = idealizationDerivation Ψ := by
  have hη : η = idealizationBaseAlgEquiv Ψ := by
    refine AlgEquiv.ext fun f ↦ ?_
    rw [idealizationBaseAlgEquiv_apply, hΨ]
    simp
  subst hη
  have hz : z = idealizationScaleUnit Ψ := by
    have hsnd := congrArg (fun φ : TrivSqZeroExt _ _ ≃ₐ[K] TrivSqZeroExt _ _ ↦
        (φ (TrivSqZeroExt.inr (IncidenceAlgebra.delta K X))).snd)
      (hΨ.symm.trans (eq_derivationAut_trans_scaleUnitAut_trans_liftAut Ψ))
    simp only [AlgEquiv.trans_apply, TrivSqZeroExt.derivationAut_inr,
      TrivSqZeroExt.scaleUnitAut_inr, liftAut_inr, TrivSqZeroExt.snd_inr, smul_delta] at hsnd
    exact Units.ext (toIncidenceAlgebra_injective
      ((extendBimoduleEquiv (idealizationBaseAlgEquiv Ψ)).injective hsnd))
  subst hz
  refine ⟨rfl, rfl, TauCeti.BimoduleDerivation.ext fun f ↦ ?_⟩
  have hD : TrivSqZeroExt.derivationAut D =
      TrivSqZeroExt.derivationAut (idealizationDerivation Ψ) := by
    refine AlgEquiv.ext fun x ↦ ((TrivSqZeroExt.scaleUnitAut (idealizationScaleUnit Ψ)
      hz_comm).trans (liftAut (idealizationBaseAlgEquiv Ψ))).injective ?_
    exact DFunLike.congr_fun
      (hΨ.symm.trans (eq_derivationAut_trans_scaleUnitAut_trans_liftAut Ψ)) x
  simpa using congrArg (fun φ : TrivSqZeroExt _ _ ≃ₐ[K] TrivSqZeroExt _ _ ↦
    (φ (TrivSqZeroExt.inl f)).snd) hD

end GivenIso

/-- **Dugas--Wagner Idealization Automorphism Decomposition**: over any field $K$ and any partially
ordered set $X$, every $K$-algebra automorphism $\Phi$ of $D(X, K) = FI(X, K) \oplus I(X, K)$
factors as $\widetilde{\eta} \circ \widetilde{z} \circ \widetilde{D}$ for
$\eta = \mathrm{idealizationBaseAlgEquiv}(\Phi) \in \mathrm{Aut}_K(FI(X, K))$, a central unit
$z \in U(Z(FI(X, K)))$, and a $K$-bimodule derivation $D \in \mathrm{Der}_K(FI(X, K), I(X, K))$. -/
theorem exists_idealizationAut_decomposition
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    ∃ (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X)
      (z : (FinitaryIncidenceAlgebra K X)ˣ)
      (hz_comm : ∀ m : IncidenceAlgebra K X,
        (z : FinitaryIncidenceAlgebra K X) • m =
          MulOpposite.op (z : FinitaryIncidenceAlgebra K X) • m)
      (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)),
      η = idealizationBaseAlgEquiv Φ ∧
        (z : FinitaryIncidenceAlgebra K X) ∈ Subalgebra.center K (FinitaryIncidenceAlgebra K X) ∧
        Φ = (TrivSqZeroExt.derivationAut D).trans
          ((TrivSqZeroExt.scaleUnitAut z hz_comm).trans (liftAut η)) :=
  ⟨idealizationBaseAlgEquiv Φ, idealizationScaleUnit Φ, idealizationScaleUnit_smul_eq_op_smul Φ,
    idealizationDerivation Φ, rfl, idealizationScaleUnit_mem_center Φ,
    eq_derivationAut_trans_scaleUnitAut_trans_liftAut Φ⟩

/-- **Connected Dugas--Wagner Idealization Automorphism Decomposition**: when $(X, \le)$ is
connected, the central unit in `exists_idealizationAut_decomposition` reduces to a nonzero ground
scalar $k \in K^\times$ acting via `TrivSqZeroExt.scaleScalarAut`. -/
theorem exists_idealizationAut_decomposition_connected [Order.IsConnected X]
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    ∃ (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X)
      (k : Kˣ)
      (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)),
      η = idealizationBaseAlgEquiv Φ ∧
        Φ = (TrivSqZeroExt.derivationAut D).trans
          ((TrivSqZeroExt.scaleScalarAut
            (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k).trans
            (liftAut η)) := by
  obtain ⟨k, hk_unit, -⟩ := exists_unit_scalar_of_isSemilinear_id
    (isoResidualLinearEquiv Φ) (isSemilinear_isoResidualLinearEquiv Φ)
  have hscale : TrivSqZeroExt.scaleUnitAut (K := K) (idealizationScaleUnit Φ)
      (idealizationScaleUnit_smul_eq_op_smul Φ) =
      TrivSqZeroExt.scaleScalarAut (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k := by
    have hval : (idealizationScaleUnit Φ : FinitaryIncidenceAlgebra K X) =
        algebraMap K (FinitaryIncidenceAlgebra K X) (k : K) :=
      congrArg Units.val hk_unit
    ext x
    · simp
    · simp [hval]
  refine ⟨idealizationBaseAlgEquiv Φ, k, idealizationDerivation Φ, rfl, ?_⟩
  rw [← hscale]
  exact eq_derivationAut_trans_scaleUnitAut_trans_liftAut Φ

end IsoDecomposition

/-! ### 3. All-Comparable Rigid Poset Specialization -/

section AllComparableRigid
variable {K X : Type*} [Field K] [PartialOrder X]

private def inrAddOneUnit {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M] (m : M) : (TrivSqZeroExt R M)ˣ where
  val := 1 + TrivSqZeroExt.inr m
  inv := 1 + TrivSqZeroExt.inr (-m)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- If $(X, \le)$ has an element comparable to every vertex and every order automorphism of $X$ is
the identity, then every $K$-algebra automorphism of `FinitaryIncidenceAlgebra K X` is inner. -/
theorem isInner_of_exists_comparable_of_rigid
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x)
    (hrigid : ∀ α : X ≃o X, α = OrderIso.refl X)
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X) :
    AlgEquiv.IsInner η := by
  obtain ⟨σ, hσ, u₁, hη⟩ := exists_factorization_algEquiv η
  obtain ⟨c, hc⟩ := exists_diagUnits_conj_eq_multAut_of_exists_comparable hx₀ σ hσ
  rw [hrigid (inducedOrderIso η), mapOrderAlgEquiv_refl, hc] at hη
  refine AlgEquiv.isInner_iff.mpr ⟨u₁ * diagUnits c, ?_⟩
  rw [hη, AlgEquiv.conj_mul]
  ext f; rfl

/-- Subgroup formulation of `isInner_of_exists_comparable_of_rigid`: when $X$ has an all-comparable
element and trivial order-automorphism group, `AlgEquiv.innerSubgroup K (FI(X, K)) = ⊤`. -/
theorem innerSubgroup_eq_top_of_exists_comparable_of_rigid
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x)
    (hrigid : ∀ α : X ≃o X, α = OrderIso.refl X) :
    AlgEquiv.innerSubgroup K (FinitaryIncidenceAlgebra K X) = ⊤ :=
  eq_top_iff.mpr fun η _ ↦ by
    obtain ⟨u, rfl⟩ := AlgEquiv.isInner_iff.mp (isInner_of_exists_comparable_of_rigid hx₀ hrigid η)
    exact AlgEquiv.mem_innerSubgroup_iff.mpr ⟨u, rfl⟩

/-- **All-comparable rigid idealization automorphism structure**: if $(X, \le)$ possesses an element
comparable to every vertex and every poset automorphism of $X$ is the identity, then every
$K$-algebra automorphism $\Phi$ of $D(X, K)$ factors as
`(AlgEquiv.conj u).trans (scaleScalarAut _ _ k)` (i.e.\ $\widetilde{k\delta} \circ \Psi_u$) and
equivalently as `(scaleScalarAut _ _ k).trans (AlgEquiv.conj u')` for a scalar $k \in K^\times$ and
units $u, u' \in U(D(X, K))$. -/
theorem exists_conj_trans_scaleScalarAut_of_exists_comparable_of_rigid
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x)
    (hrigid : ∀ α : X ≃o X, α = OrderIso.refl X)
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    ∃ (k : Kˣ)
      (u u' : (TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))ˣ),
      Φ = (AlgEquiv.conj u).trans
        (TrivSqZeroExt.scaleScalarAut
          (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k) ∧
      Φ = (TrivSqZeroExt.scaleScalarAut
          (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k).trans
        (AlgEquiv.conj u') := by
  let DX := TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)
  obtain ⟨η, k, D, -, hΦ⟩ :=
    @exists_idealizationAut_decomposition_connected K X _ _
      (Order.IsConnected.of_exists_comparable hx₀) Φ
  obtain ⟨w, rfl⟩ := AlgEquiv.isInner_iff.mp (isInner_of_exists_comparable_of_rigid hx₀ hrigid η)
  obtain ⟨i, rfl⟩ := exists_inner_eq_of_exists_comparable hx₀ D
  let wLift : DXˣ := Units.map
    (TrivSqZeroExt.inlAlgHom K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)).toMonoidHom w
  let u : DXˣ := wLift * inrAddOneUnit (R := FinitaryIncidenceAlgebra K X) (-i)
  have hu_fst : Units.map
      (TrivSqZeroExt.fstHom K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)).toMonoidHom
      u = w := by
    ext; simp [u, wLift, inrAddOneUnit]
  have hu_snd : -(↑w⁻¹ : FinitaryIncidenceAlgebra K X) • (u : DX).snd = i := by
    have hsnd : (u : DX).snd = -((w : FinitaryIncidenceAlgebra K X) • i) := by
      dsimp only [u]
      rw [Units.val_mul, TrivSqZeroExt.snd_mul]
      simp [wLift, inrAddOneUnit]
    rw [hsnd, smul_neg, neg_smul, neg_neg, ← mul_smul, w.inv_mul, one_smul]
  have hconj : AlgEquiv.conj (K := K) u =
      (TrivSqZeroExt.derivationAut (BimoduleDerivation.inner K i)).trans
        (liftAut (AlgEquiv.conj (K := K) w)) := by
    have h := TrivSqZeroExt.conj_eq_derivationAut_trans_algEquivOfSemilinear (K := K) u
    dsimp only at h
    rw [hu_fst, hu_snd] at h
    refine h.trans (congrArg (AlgEquiv.trans _) ?_)
    ext x
    · simp
    · simp [extendBimoduleEquiv_conj]
  have hcomm_scale :
      (TrivSqZeroExt.scaleScalarAut
          (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k).trans
        (liftAut (AlgEquiv.conj (K := K) w)) =
      (liftAut (AlgEquiv.conj (K := K) w)).trans
        (TrivSqZeroExt.scaleScalarAut
          (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k) := by
    rw [liftAut_def]
    exact TrivSqZeroExt.scaleScalarAut_trans_algEquivOfSemilinear _ _ _ k
  let S := TrivSqZeroExt.scaleScalarAut (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k
  have hΦ₁ : Φ = (AlgEquiv.conj u).trans S := by
    rw [hΦ, hcomm_scale]
    refine AlgEquiv.ext fun x ↦ ?_
    simp only [AlgEquiv.trans_apply]
    exact congrArg S (DFunLike.congr_fun hconj.symm x)
  let u' : DXˣ := Units.map S.toAlgHom.toMonoidHom u
  have hΦ₂ : Φ = S.trans (AlgEquiv.conj u') := by
    rw [hΦ₁]
    refine AlgEquiv.ext fun x ↦ ?_
    simp [S, u', map_mul]
  exact ⟨k, u, u', hΦ₁, hΦ₂⟩

end AllComparableRigid

/-! ### 4. Dual Idealization Anti-Isomorphism and Anti-Automorphism Decompositions -/

section AntiIsoDecomposition
variable {K X Y : Type*} [Field K] [PartialOrder X] [PartialOrder Y]

section GivenAntiIso
variable (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
  (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ᵐᵒᵖ)

private noncomputable def antiResidualLinearEquiv :
    IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X :=
  (TrivSqZeroExt.sndAntiLinearEquiv Φ (fst_unop_map_inr_eq_zero Φ)
    (fst_symm_op_inr_eq_zero Φ)).trans
    (extendAntiBimoduleEquiv (idealizationBaseAntiAlgEquiv Φ)).symm

private theorem isSemilinear_antiResidualLinearEquiv :
    Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X))
      (antiResidualLinearEquiv Φ).toAddMonoidHom := by
  have hcomp := (isAntiSemilinear_extendAntiBimoduleEquiv
      (idealizationBaseAntiAlgEquiv Φ)).symm_alg.comp
    (TrivSqZeroExt.isAntiSemilinear_sndAntiLinearEquiv Φ (fst_unop_map_inr_eq_zero Φ)
      (fst_symm_op_inr_eq_zero Φ))
  have hid : (RingEquiv.opOp (FinitaryIncidenceAlgebra K X)).symm.toRingHom.comp
      ((RingHom.op (AlgEquiv.antiSymm (idealizationBaseAntiAlgEquiv Φ)).toRingHom).comp
        (TrivSqZeroExt.fstAntiAlgEquiv Φ (fst_unop_map_inr_eq_zero Φ)
          (fst_symm_op_inr_eq_zero Φ)).toRingHom) =
      RingHom.id (FinitaryIncidenceAlgebra K X) := by
    rw [← idealizationBaseAntiAlgEquiv_def]
    refine RingHom.ext fun f ↦ ?_
    change (AlgEquiv.antiSymm (idealizationBaseAntiAlgEquiv Φ)
      (idealizationBaseAntiAlgEquiv Φ f).unop).unop = f
    rw [AlgEquiv.antiSymm_apply, MulOpposite.unop_op, MulOpposite.op_unop,
      AlgEquiv.symm_apply_apply]
  rwa [hid] at hcomp

/-- Canonical central unit $z \in U(Z(FI(X, K)))$ extracted from the fiber action of a $K$-algebra
anti-isomorphism $\Phi : D(X, K) \simeq_K D(Y, K)^{\mathrm{op}}$ relative to
`extendAntiBimoduleEquiv`. -/
noncomputable def idealizationAntiScaleUnit : (FinitaryIncidenceAlgebra K X)ˣ :=
  bimoduleAutUnit (antiResidualLinearEquiv Φ) (isSemilinear_antiResidualLinearEquiv Φ)

@[simp, grind =] theorem val_idealizationAntiScaleUnit_apply_self (x : X) :
    (idealizationAntiScaleUnit Φ : FinitaryIncidenceAlgebra K X) x x =
      (extendAntiBimoduleEquiv (idealizationBaseAntiAlgEquiv Φ)).symm
        (Φ (TrivSqZeroExt.inr (IncidenceAlgebra.delta K X))).unop.snd x x := by
  rw [idealizationAntiScaleUnit, val_bimoduleAutUnit_apply_self]
  simp [antiResidualLinearEquiv]

/-- `idealizationAntiScaleUnit Φ` lies in `Subalgebra.center K (FinitaryIncidenceAlgebra K X)`. -/
theorem idealizationAntiScaleUnit_mem_center :
    (idealizationAntiScaleUnit Φ : FinitaryIncidenceAlgebra K X) ∈
      Subalgebra.center K (FinitaryIncidenceAlgebra K X) :=
  bimoduleAutUnit_mem_center (antiResidualLinearEquiv Φ) (isSemilinear_antiResidualLinearEquiv Φ)

/-- Left and right convolution actions of `idealizationAntiScaleUnit Φ` on `IncidenceAlgebra K X`
coincide. -/
theorem idealizationAntiScaleUnit_smul_eq_op_smul (m : IncidenceAlgebra K X) :
    (idealizationAntiScaleUnit Φ : FinitaryIncidenceAlgebra K X) • m =
      MulOpposite.op (idealizationAntiScaleUnit Φ : FinitaryIncidenceAlgebra K X) • m :=
  bimoduleAutUnit_smul_eq_op_smul (antiResidualLinearEquiv Φ)
    (isSemilinear_antiResidualLinearEquiv Φ) m

/-- Canonical $K$-bimodule derivation $D \in \mathrm{Der}_K(FI(X, K), I(X, K))$ extracted from a
$K$-algebra anti-isomorphism $\Phi : D(X, K) \simeq_K D(Y, K)^{\mathrm{op}}$. -/
noncomputable def idealizationAntiDerivation :
    TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) :=
  TrivSqZeroExt.sndAntiDerivation Φ (fst_unop_map_inr_eq_zero Φ) (fst_symm_op_inr_eq_zero Φ)

theorem idealizationAntiDerivation_def :
    idealizationAntiDerivation Φ =
      TrivSqZeroExt.sndAntiDerivation Φ (fst_unop_map_inr_eq_zero Φ)
        (fst_symm_op_inr_eq_zero Φ) := (rfl)

/-- **Canonical three-factor decomposition for $K$-algebra anti-isomorphisms
$D(X, K) \simeq_K D(Y, K)^{\mathrm{op}}$**: every $\Phi$ factors as
`derivationAut (idealizationAntiDerivation Φ)` followed by
`scaleUnitAut (idealizationAntiScaleUnit Φ)` followed by
`liftAntiAut (idealizationBaseAntiAlgEquiv Φ)`. -/
theorem eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut :
    Φ = (TrivSqZeroExt.derivationAut (idealizationAntiDerivation Φ)).trans
      ((TrivSqZeroExt.scaleUnitAut (idealizationAntiScaleUnit Φ)
        (idealizationAntiScaleUnit_smul_eq_op_smul Φ)).trans
        (liftAntiAut (idealizationBaseAntiAlgEquiv Φ))) := by
  have hblock := TrivSqZeroExt.eq_derivationAut_trans_antiAlgEquivOfAntiSemilinear Φ
    (fst_unop_map_inr_eq_zero Φ) (fst_symm_op_inr_eq_zero Φ)
  have hfib : TrivSqZeroExt.antiAlgEquivOfAntiSemilinear
      (TrivSqZeroExt.fstAntiAlgEquiv Φ (fst_unop_map_inr_eq_zero Φ) (fst_symm_op_inr_eq_zero Φ))
      (TrivSqZeroExt.sndAntiLinearEquiv Φ (fst_unop_map_inr_eq_zero Φ)
        (fst_symm_op_inr_eq_zero Φ))
      (TrivSqZeroExt.isAntiSemilinear_sndAntiLinearEquiv Φ (fst_unop_map_inr_eq_zero Φ)
        (fst_symm_op_inr_eq_zero Φ)) =
      (TrivSqZeroExt.scaleUnitAut (idealizationAntiScaleUnit Φ)
        (idealizationAntiScaleUnit_smul_eq_op_smul Φ)).trans
        (liftAntiAut (idealizationBaseAntiAlgEquiv Φ)) := by
    ext x; apply MulOpposite.unop_injective; ext
    · simp [idealizationBaseAntiAlgEquiv_def]
    · simp only [TrivSqZeroExt.snd_unop_antiAlgEquivOfAntiSemilinear, AlgEquiv.trans_apply,
        snd_unop_liftAntiAut, TrivSqZeroExt.snd_scaleUnitAut]
      have hact := apply_eq_bimoduleAutUnit_smul (antiResidualLinearEquiv Φ)
        (isSemilinear_antiResidualLinearEquiv Φ) x.snd
      change (extendAntiBimoduleEquiv (idealizationBaseAntiAlgEquiv Φ)).symm
        (TrivSqZeroExt.sndAntiLinearEquiv Φ _ _ x.snd) =
          (idealizationAntiScaleUnit Φ : FinitaryIncidenceAlgebra K X) • x.snd at hact
      rw [← hact, LinearEquiv.apply_symm_apply]
  exact hblock.trans (congrArg (AlgEquiv.trans _) hfib)

/-- **Uniqueness of the anti-isomorphism three-factor decomposition**: if $\Phi$ is written as
`(derivationAut D).trans ((scaleUnitAut z hz_comm).trans (liftAntiAut ρ))`, then $\rho$, $z$, and
$D$ coincide with `idealizationBaseAntiAlgEquiv Φ`, `idealizationAntiScaleUnit Φ`, and
`idealizationAntiDerivation Φ`. -/
theorem idealizationAntiAut_decomposition_unique
    {ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ}
    {z : (FinitaryIncidenceAlgebra K X)ˣ}
    {hz_comm : ∀ m : IncidenceAlgebra K X,
      (z : FinitaryIncidenceAlgebra K X) • m =
        MulOpposite.op (z : FinitaryIncidenceAlgebra K X) • m}
    {D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)}
    (hΦ : Φ = (TrivSqZeroExt.derivationAut D).trans
      ((TrivSqZeroExt.scaleUnitAut z hz_comm).trans (liftAntiAut ρ))) :
    ρ = idealizationBaseAntiAlgEquiv Φ ∧ z = idealizationAntiScaleUnit Φ ∧
      D = idealizationAntiDerivation Φ := by
  have hρ : ρ = idealizationBaseAntiAlgEquiv Φ := by
    refine AlgEquiv.ext fun f ↦ MulOpposite.unop_injective ?_
    rw [unop_idealizationBaseAntiAlgEquiv_apply, hΦ]
    simp
  subst hρ
  have hz : z = idealizationAntiScaleUnit Φ := by
    have hsnd := congrArg (fun ψ : TrivSqZeroExt _ _ ≃ₐ[K] (TrivSqZeroExt _ _)ᵐᵒᵖ ↦
        (ψ (TrivSqZeroExt.inr (IncidenceAlgebra.delta K X))).unop.snd)
      (hΦ.symm.trans (eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut Φ))
    simp only [AlgEquiv.trans_apply, TrivSqZeroExt.derivationAut_inr,
      TrivSqZeroExt.scaleUnitAut_inr, liftAntiAut_inr, MulOpposite.unop_op,
      TrivSqZeroExt.snd_inr, smul_delta] at hsnd
    exact Units.ext (toIncidenceAlgebra_injective
      ((extendAntiBimoduleEquiv (idealizationBaseAntiAlgEquiv Φ)).injective hsnd))
  subst hz
  refine ⟨rfl, rfl, TauCeti.BimoduleDerivation.ext fun f ↦ ?_⟩
  have hD : TrivSqZeroExt.derivationAut D =
      TrivSqZeroExt.derivationAut (idealizationAntiDerivation Φ) := by
    refine AlgEquiv.ext fun x ↦ ((TrivSqZeroExt.scaleUnitAut (idealizationAntiScaleUnit Φ)
      hz_comm).trans (liftAntiAut (idealizationBaseAntiAlgEquiv Φ))).injective ?_
    exact DFunLike.congr_fun
      (hΦ.symm.trans (eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut Φ)) x
  simpa using congrArg (fun ψ : TrivSqZeroExt _ _ ≃ₐ[K] TrivSqZeroExt _ _ ↦
    (ψ (TrivSqZeroExt.inl f)).snd) hD

end GivenAntiIso

/-- **Dual Idealization Anti-Automorphism Decomposition**: over any field $K$ and any partially
ordered set $X$, every $K$-algebra anti-automorphism $\Phi$ of $D(X, K) = FI(X, K) \oplus I(X, K)$
factors as $\widetilde{\rho} \circ \widetilde{z} \circ \widetilde{D}$ for
$\rho = \mathrm{idealizationBaseAntiAlgEquiv}(\Phi) : FI(X, K) \simeq_K FI(X, K)^{\mathrm{op}}$, a
central unit $z \in U(Z(FI(X, K)))$, and a $K$-bimodule derivation
$D \in \mathrm{Der}_K(FI(X, K), I(X, K))$. -/
theorem exists_idealizationAntiAut_decomposition
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))ᵐᵒᵖ) :
    ∃ (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ)
      (z : (FinitaryIncidenceAlgebra K X)ˣ)
      (hz_comm : ∀ m : IncidenceAlgebra K X,
        (z : FinitaryIncidenceAlgebra K X) • m =
          MulOpposite.op (z : FinitaryIncidenceAlgebra K X) • m)
      (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)),
      ρ = idealizationBaseAntiAlgEquiv Φ ∧
        (z : FinitaryIncidenceAlgebra K X) ∈ Subalgebra.center K (FinitaryIncidenceAlgebra K X) ∧
        Φ = (TrivSqZeroExt.derivationAut D).trans
          ((TrivSqZeroExt.scaleUnitAut z hz_comm).trans (liftAntiAut ρ)) :=
  ⟨idealizationBaseAntiAlgEquiv Φ, idealizationAntiScaleUnit Φ,
    idealizationAntiScaleUnit_smul_eq_op_smul Φ, idealizationAntiDerivation Φ, rfl,
    idealizationAntiScaleUnit_mem_center Φ,
    eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut Φ⟩

/-- **Connected Dual Idealization Anti-Automorphism Decomposition**: when $(X, \le)$ is connected,
the central unit in `exists_idealizationAntiAut_decomposition` reduces to a nonzero ground scalar
$k \in K^\times$ acting via `TrivSqZeroExt.scaleScalarAut`. -/
theorem exists_idealizationAntiAut_decomposition_connected [Order.IsConnected X]
    (Φ : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))ᵐᵒᵖ) :
    ∃ (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ)
      (k : Kˣ)
      (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)),
      ρ = idealizationBaseAntiAlgEquiv Φ ∧
        Φ = (TrivSqZeroExt.derivationAut D).trans
          ((TrivSqZeroExt.scaleScalarAut
            (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k).trans
            (liftAntiAut ρ)) := by
  obtain ⟨k, hk_unit, -⟩ := exists_unit_scalar_of_isSemilinear_id
    (antiResidualLinearEquiv Φ) (isSemilinear_antiResidualLinearEquiv Φ)
  have hscale : TrivSqZeroExt.scaleUnitAut (K := K) (idealizationAntiScaleUnit Φ)
      (idealizationAntiScaleUnit_smul_eq_op_smul Φ) =
      TrivSqZeroExt.scaleScalarAut (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k := by
    have hval : (idealizationAntiScaleUnit Φ : FinitaryIncidenceAlgebra K X) =
        algebraMap K (FinitaryIncidenceAlgebra K X) (k : K) :=
      congrArg Units.val hk_unit
    ext x
    · simp
    · simp [hval]
  refine ⟨idealizationBaseAntiAlgEquiv Φ, k, idealizationAntiDerivation Φ, rfl, ?_⟩
  rw [← hscale]
  exact eq_derivationAut_trans_scaleUnitAut_trans_liftAntiAut Φ

end AntiIsoDecomposition

/-! ### 5. Non-Locally-Finite Rigid Intended-Domain Witness (`WithTop ℕ`) -/

section NonLocallyFiniteRigidWitness

private theorem coe_le_orderIso_withTop_nat (β : WithTop ℕ ≃o WithTop ℕ) :
    ∀ n : ℕ, (n : WithTop ℕ) ≤ β (n : WithTop ℕ)
  | 0 => by
    cases β ((0 : ℕ) : WithTop ℕ) with
    | top => exact le_top
    | coe m => exact WithTop.coe_le_coe.mpr (Nat.zero_le m)
  | n + 1 => by
    have hlt : (n : WithTop ℕ) < β ((n + 1 : ℕ) : WithTop ℕ) :=
      (coe_le_orderIso_withTop_nat β n).trans_lt
        (β.lt_iff_lt.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    cases hβ : β ((n + 1 : ℕ) : WithTop ℕ) with
    | top => exact le_top
    | coe m =>
      rw [hβ] at hlt
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))

private theorem orderIso_withTop_nat_eq_refl (α : WithTop ℕ ≃o WithTop ℕ) :
    α = OrderIso.refl (WithTop ℕ) := by
  ext x
  cases x with
  | top =>
    exact top_unique (α.symm_apply_le.mp le_top)
  | coe n =>
    exact le_antisymm
      (α.le_symm_apply.mp (coe_le_orderIso_withTop_nat α.symm n))
      (coe_le_orderIso_withTop_nat α n)

/-- Intended-domain and sharpness witness on the non-locally-finite ordinal `WithTop ℕ` over `ℚ`:
`WithTop ℕ` is not locally finite, has an all-comparable element (`⊤`), and is order-rigid
(`∀ α : WithTop ℕ ≃o WithTop ℕ, α = OrderIso.refl _`), so every `ℚ`-algebra automorphism of
`FI(WithTop ℕ, ℚ)` is inner while `scaleScalarAut _ _ 2` is a non-inner `ℚ`-algebra automorphism of
`D(WithTop ℕ, ℚ)`. -/
private theorem exists_nonLocallyFinite_rigid_idealizationAut_witness :
    IsEmpty (LocallyFiniteOrder (WithTop ℕ)) ∧
      (∃ x₀ : WithTop ℕ, ∀ x : WithTop ℕ, x ≤ x₀ ∨ x₀ ≤ x) ∧
      (∀ α : WithTop ℕ ≃o WithTop ℕ, α = OrderIso.refl (WithTop ℕ)) ∧
      AlgEquiv.innerSubgroup ℚ (FinitaryIncidenceAlgebra ℚ (WithTop ℕ)) = ⊤ ∧
      ¬ AlgEquiv.IsInner (TrivSqZeroExt.scaleScalarAut
          (FinitaryIncidenceAlgebra ℚ (WithTop ℕ)) (IncidenceAlgebra ℚ (WithTop ℕ))
          (Units.mk0 (2 : ℚ) two_ne_zero)) := by
  have hnot_lf : IsEmpty (LocallyFiniteOrder (WithTop ℕ)) := ⟨fun _ ↦ by
    have hinf : (Set.Icc ((0 : ℕ) : WithTop ℕ) ⊤).Infinite :=
      (Set.infinite_range_of_injective (fun _ _ h ↦ WithTop.coe_inj.mp h)).mono
        (by rintro _ ⟨n, rfl⟩; exact ⟨WithTop.coe_le_coe.mpr (Nat.zero_le n), le_top⟩)
    exact hinf (Set.finite_Icc ((0 : ℕ) : WithTop ℕ) ⊤)⟩
  have hall : ∃ x₀ : WithTop ℕ, ∀ x : WithTop ℕ, x ≤ x₀ ∨ x₀ ≤ x := ⟨⊤, fun _ ↦ Or.inl le_top⟩
  refine ⟨hnot_lf, hall, orderIso_withTop_nat_eq_refl,
    innerSubgroup_eq_top_of_exists_comparable_of_rigid hall orderIso_withTop_nat_eq_refl, ?_⟩
  rw [AlgEquiv.isInner_iff]
  rintro ⟨θ, hθ⟩
  have hz0_cent := Subalgebra.mem_center_iff.mp
    (inr_delta_mem_subalgebra_center ℚ (WithTop ℕ)) (θ : _)
  have hfix : AlgEquiv.conj (K := ℚ) θ
      (TrivSqZeroExt.inr (IncidenceAlgebra.delta ℚ (WithTop ℕ))) =
      TrivSqZeroExt.inr (IncidenceAlgebra.delta ℚ (WithTop ℕ)) := by
    rw [AlgEquiv.conj_apply, hz0_cent, mul_assoc, θ.mul_inv, mul_one]
  have hval := congrArg
    (fun w : TrivSqZeroExt (FinitaryIncidenceAlgebra ℚ (WithTop ℕ))
        (IncidenceAlgebra ℚ (WithTop ℕ)) ↦
      w.snd ((0 : ℕ) : WithTop ℕ) ((0 : ℕ) : WithTop ℕ))
    ((DFunLike.congr_fun hθ
      (TrivSqZeroExt.inr (IncidenceAlgebra.delta ℚ (WithTop ℕ)))).trans hfix)
  simp only [TrivSqZeroExt.scaleScalarAut_inr, TrivSqZeroExt.snd_inr,
    IncidenceAlgebra.constSMul_apply, Units.val_mk0, IncidenceAlgebra.delta_apply_self,
    smul_eq_mul, mul_one] at hval
  norm_num at hval

end NonLocallyFiniteRigidWitness

end FinitaryIncidenceAlgebra

end PaperLib
